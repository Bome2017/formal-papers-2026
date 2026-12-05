module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Waldemar Barrera, Juan
   Pablo Navarrete, "Unimodular Zeros of Selmer's Harmonic Trinomials", arXiv:2610.22132,
   https://arxiv.org/abs/2610.22132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22132.GeometryAndRoots
public import Papers.arxiv_2610_22132.Reduction

/-!
# Classification and Explicit Formulas for Unimodular Zeros

This module establishes the coprime reduced-equation characterizations, the full four-case
classification of unimodular zeros for Selmer's harmonic trinomials
$H_{\varepsilon,\delta}(z) = z^n + \varepsilon \overline{z}^k + \delta$ (`ε, δ ∈ {-1, 1}`),
the explicit parameterization of all $2\gcd(n, k)$ unimodular zeros, and concrete intended-domain
satisfiability and emptiness witnesses.

## Main declarations

- **Coprime reduced-equation characterizations**:
  `HarmonicTrinomial.mem_reducedZeros_one_one_iff`,
  `HarmonicTrinomial.mem_reducedZeros_one_neg_one_iff`,
  `HarmonicTrinomial.mem_reducedZeros_neg_one_one_iff`,
  `HarmonicTrinomial.mem_reducedZeros_neg_one_neg_one_iff`,
  `HarmonicTrinomial.mem_reducedZeros_iff_of_coprime`.
- **Classification of unimodular zeros**:
  `HarmonicTrinomial.unimodularZeros_eq_pow_preimage_of_congruence`,
  `HarmonicTrinomial.unimodularZeros_eq_empty_of_not_congruence`,
  `HarmonicTrinomial.unimodular_zeros_classification`,
  `HarmonicTrinomial.unimodularZeros_one_one`,
  `HarmonicTrinomial.unimodularZeros_one_neg_one`,
  `HarmonicTrinomial.unimodularZeros_neg_one_one`,
  `HarmonicTrinomial.unimodularZeros_neg_one_neg_one`,
  `HarmonicTrinomial.unimodularZeros_neg_one_neg_one_nat`.
- **Explicit characterization**:
  `HarmonicTrinomial.unimodular_zeros_explicit`,
  `HarmonicTrinomial.mem_unimodularZeros_explicit_iff`.
- **Intended-domain witnesses**:
  `HarmonicTrinomial.witness_one_one`,
  `HarmonicTrinomial.witness_one_neg_one`,
  `HarmonicTrinomial.witness_neg_one_one`,
  `HarmonicTrinomial.witness_neg_one_neg_one`,
  `HarmonicTrinomial.witness_empty_one_one`.

## Source correspondence

Corresponds to `Unimodular_harmonic_trinomials.tex`:
- `thm:main`: `HarmonicTrinomial.unimodular_zeros_classification`,
  `HarmonicTrinomial.unimodularZeros_one_one`,
  `HarmonicTrinomial.unimodularZeros_one_neg_one`,
  `HarmonicTrinomial.unimodularZeros_neg_one_one`,
  `HarmonicTrinomial.unimodularZeros_neg_one_neg_one`,
  `HarmonicTrinomial.unimodularZeros_neg_one_neg_one_nat`,
  `HarmonicTrinomial.mem_reducedZeros_one_one_iff`,
  `HarmonicTrinomial.mem_reducedZeros_one_neg_one_iff`,
  `HarmonicTrinomial.mem_reducedZeros_neg_one_one_iff`,
  `HarmonicTrinomial.mem_reducedZeros_neg_one_neg_one_iff`,
  `HarmonicTrinomial.mem_reducedZeros_iff_of_coprime`.
- `cor:explicit` and `eq:explicit-roots`:
  `HarmonicTrinomial.unimodular_zeros_explicit`,
  `HarmonicTrinomial.mem_unimodularZeros_explicit_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HarmonicTrinomial

/-! ### Private Algebraic and Congruence Helpers -/

private lemma norm_ne_zero_of_eq_one {w : ℂ} (hw : ‖w‖ = 1) : w ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hw
  exact zero_ne_one hw

private lemma pow_eq_one_of_coprime {n₀ k₀ : ℕ} (hcop : Nat.Coprime n₀ k₀)
    {w : ℂ} (hw0 : w ≠ 0) {m : ℕ}
    (hn : (w ^ n₀) ^ m = 1) (hk : (w ^ (-(k₀ : ℤ))) ^ m = 1) :
    w ^ m = 1 := by
  let x : ℂ := w ^ m
  have hx0 : x ≠ 0 := pow_ne_zero m hw0
  have hxn : x ^ (n₀ : ℤ) = 1 := by
    rw [zpow_natCast]
    calc
      (w ^ m) ^ n₀ = w ^ (m * n₀) := by rw [← pow_mul]
      _ = w ^ (n₀ * m) := by rw [mul_comm]
      _ = (w ^ n₀) ^ m := by rw [pow_mul]
      _ = 1 := hn
  have hxk_neg : x ^ (-(k₀ : ℤ)) = 1 := by
    calc
      (w ^ m) ^ (-(k₀ : ℤ)) = (w ^ (m : ℤ)) ^ (-(k₀ : ℤ)) := by rw [zpow_natCast]
      _ = w ^ ((m : ℤ) * -(k₀ : ℤ)) := by rw [← zpow_mul]
      _ = w ^ (-(k₀ : ℤ) * (m : ℤ)) := by rw [mul_comm]
      _ = (w ^ (-(k₀ : ℤ))) ^ (m : ℤ) := by rw [zpow_mul]
      _ = (w ^ (-(k₀ : ℤ))) ^ m := by rw [zpow_natCast]
      _ = 1 := hk
  have hxk : x ^ (k₀ : ℤ) = 1 := by
    have hinv := congrArg Inv.inv hxk_neg
    rw [← zpow_neg, neg_neg, inv_one] at hinv
    exact hinv
  have hbez : (1 : ℤ) = (n₀ : ℤ) * Nat.gcdA n₀ k₀ + (k₀ : ℤ) * Nat.gcdB n₀ k₀ := by
    have hgcd := Nat.gcd_eq_gcd_ab n₀ k₀
    rw [hcop.gcd_eq_one] at hgcd
    exact_mod_cast hgcd
  calc
    x = x ^ (1 : ℤ) := (zpow_one x).symm
    _ = x ^ ((n₀ : ℤ) * Nat.gcdA n₀ k₀ + (k₀ : ℤ) * Nat.gcdB n₀ k₀) := by rw [← hbez]
    _ = x ^ ((n₀ : ℤ) * Nat.gcdA n₀ k₀) * x ^ ((k₀ : ℤ) * Nat.gcdB n₀ k₀) :=
      zpow_add₀ hx0 _ _
    _ = (x ^ (n₀ : ℤ)) ^ Nat.gcdA n₀ k₀ * (x ^ (k₀ : ℤ)) ^ Nat.gcdB n₀ k₀ := by
      rw [zpow_mul, zpow_mul]
    _ = 1 := by rw [hxn, hxk, one_zpow, one_zpow, mul_one]

private lemma zpow_pow_eq_one_of_pow_eq_one {w : ℂ} {d : ℕ} (hd : w ^ d = 1) (m : ℤ) :
    (w ^ m) ^ d = 1 := by
  calc
    (w ^ m) ^ d = (w ^ m) ^ (d : ℤ) := (zpow_natCast _ d).symm
    _ = w ^ (m * (d : ℤ)) := (zpow_mul w m d).symm
    _ = w ^ ((d : ℤ) * m) := by rw [mul_comm]
    _ = (w ^ (d : ℤ)) ^ m := zpow_mul w d m
    _ = (w ^ d) ^ m := by rw [zpow_natCast]
    _ = 1 := by rw [hd, one_zpow]

private lemma zeta_sq_pow_three : (zeta ^ 2) ^ 3 = 1 := by
  calc
    (zeta ^ 2) ^ 3 = (zeta ^ 3) ^ 2 := by ring
    _ = 1 := by rw [zeta_pow_three, one_pow]

private lemma zeta_pow_six : zeta ^ 6 = 1 := by
  calc
    zeta ^ 6 = (zeta ^ 3) ^ 2 := by ring
    _ = 1 := by rw [zeta_pow_three, one_pow]

private lemma zeta_sq_pow_six : (zeta ^ 2) ^ 6 = 1 := by
  calc
    (zeta ^ 2) ^ 6 = (zeta ^ 3) ^ 4 := by ring
    _ = 1 := by rw [zeta_pow_three, one_pow]

private lemma neg_zeta_sq_sq_ne_one : (-zeta ^ 2) ^ 2 ≠ 1 := by
  have hsq : (-zeta ^ 2) ^ 2 = zeta := by
    calc
      (-zeta ^ 2) ^ 2 = zeta ^ 3 * zeta := by ring
      _ = zeta := by rw [zeta_pow_three, one_mul]
  rw [hsq]
  exact zeta_ne_one

private lemma neg_zeta_sq_cube_ne_one : (-zeta ^ 2) ^ 3 ≠ 1 := by
  have hcube : (-zeta ^ 2) ^ 3 = -1 := by
    calc
      (-zeta ^ 2) ^ 3 = -(zeta ^ 3) ^ 2 := by ring
      _ = -1 := by rw [zeta_pow_three, one_pow]
  rw [hcube]
  norm_num

private lemma neg_zeta_sq_ne_one : (-zeta) ^ 2 ≠ 1 := by
  rw [neg_sq]
  exact zeta_sq_ne_one

private lemma neg_zeta_cube_ne_one : (-zeta) ^ 3 ≠ 1 := by
  have hcube : (-zeta) ^ 3 = -1 := by
    calc
      (-zeta) ^ 3 = -(zeta ^ 3) := by ring
      _ = -1 := by rw [zeta_pow_three]
  rw [hcube]
  norm_num

private lemma neg_zeta_sq_zpow_two : (-zeta ^ 2) ^ (2 : ℤ) = zeta := by
  rw [zpow_ofNat]
  calc
    (-zeta ^ 2) ^ 2 = zeta ^ 3 * zeta := by ring
    _ = zeta := by rw [zeta_pow_three, one_mul]

private lemma neg_zeta_sq_zpow_neg_two : (-zeta ^ 2) ^ (-2 : ℤ) = zeta ^ 2 := by
  rw [zpow_neg, neg_zeta_sq_zpow_two, zeta_inv]

private lemma neg_zeta_sq_zpow_neg_one : (-zeta ^ 2) ^ (-1 : ℤ) = -zeta := by
  rw [zpow_neg_one, ← neg_zeta_eq_neg_zeta_sq_inv]

private lemma zeta_zpow_neg_one : zeta ^ (-1 : ℤ) = zeta ^ 2 := by
  rw [zpow_neg_one, zeta_inv]

private lemma zeta_zpow_eq_one_mod {a : ℤ} (h : zeta ^ a = zeta) : a ≡ 1 [ZMOD 3] :=
  (zeta_zpow_eq_zeta_zpow_iff a 1).mp (h.trans (zpow_one zeta).symm)

private lemma zeta_zpow_eq_sq_mod {a : ℤ} (h : zeta ^ a = zeta ^ 2) : a ≡ -1 [ZMOD 3] :=
  (zeta_zpow_eq_zeta_zpow_iff a (-1)).mp (h.trans zeta_zpow_neg_one.symm)

private lemma neg_zeta_sq_zpow_eq_self_mod {a : ℤ} (h : (-zeta ^ 2) ^ a = -zeta ^ 2) :
    a ≡ 1 [ZMOD 6] :=
  (neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff a 1).mp (h.trans (zpow_one (-zeta ^ 2)).symm)

private lemma neg_zeta_sq_zpow_eq_neg_zeta_mod {a : ℤ} (h : (-zeta ^ 2) ^ a = -zeta) :
    a ≡ -1 [ZMOD 6] :=
  (neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff a (-1)).mp (h.trans neg_zeta_sq_zpow_neg_one.symm)

private lemma neg_zeta_sq_zpow_eq_zeta_mod {a : ℤ} (h : (-zeta ^ 2) ^ a = zeta) :
    a ≡ 2 [ZMOD 6] :=
  (neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff a 2).mp (h.trans neg_zeta_sq_zpow_two.symm)

private lemma neg_zeta_sq_zpow_eq_zeta_sq_mod {a : ℤ} (h : (-zeta ^ 2) ^ a = zeta ^ 2) :
    a ≡ -2 [ZMOD 6] :=
  (neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff a (-2)).mp (h.trans neg_zeta_sq_zpow_neg_two.symm)

private lemma exists_sign_neg_zeta_sq {w : ℂ} (hw : w = -zeta ^ 2 ∨ w = -zeta) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w = (-zeta ^ 2) ^ s := by
  rcases hw with rfl | rfl
  · exact ⟨1, Or.inl rfl, (zpow_one (-zeta ^ 2)).symm⟩
  · exact ⟨-1, Or.inr rfl, neg_zeta_sq_zpow_neg_one.symm⟩

private lemma norm_neg_zeta_sq_zpow (s : ℤ) : ‖(-zeta ^ 2) ^ s‖ = 1 := by
  have hα : ‖(-zeta ^ 2 : ℂ)‖ = 1 := by simp [norm_zeta]
  rw [norm_zpow, hα, one_zpow]

private lemma eq_neg_zeta_sq_or_neg_zeta_of_pow_six {w : ℂ}
    (hw6 : w ^ 6 = 1) (hw2 : w ^ 2 ≠ 1) (hw3 : w ^ 3 ≠ 1) :
    w = -zeta ^ 2 ∨ w = -zeta := by
  rcases pow_six_eq_one_iff.mp hw6 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hw2 (by norm_num))
  · exact Or.inl rfl
  · exact False.elim (hw3 zeta_pow_three)
  · exact False.elim (hw2 (by norm_num))
  · exact False.elim (hw3 zeta_sq_pow_three)
  · exact Or.inr rfl

private lemma mem_neg_zeta_pair_of_coprime {n₀ k₀ : ℕ} (hcop : Nat.Coprime n₀ k₀)
    {w : ℂ} (hw : ‖w‖ = 1)
    (hn6 : (w ^ n₀) ^ 6 = 1) (hk6 : (w ^ (-(k₀ : ℤ))) ^ 6 = 1)
    (m : ℤ) (hm : w ^ m = -zeta ^ 2 ∨ w ^ m = -zeta) :
    w = -zeta ^ 2 ∨ w = -zeta := by
  have hw6 : w ^ 6 = 1 := pow_eq_one_of_coprime hcop (norm_ne_zero_of_eq_one hw) hn6 hk6
  have hm2 : (w ^ m) ^ 2 ≠ 1 := by
    rcases hm with h | h <;> rw [h]
    · exact neg_zeta_sq_sq_ne_one
    · exact neg_zeta_sq_ne_one
  have hm3 : (w ^ m) ^ 3 ≠ 1 := by
    rcases hm with h | h <;> rw [h]
    · exact neg_zeta_sq_cube_ne_one
    · exact neg_zeta_cube_ne_one
  have hw2 : w ^ 2 ≠ 1 := fun h2 ↦ hm2 (zpow_pow_eq_one_of_pow_eq_one h2 m)
  have hw3 : w ^ 3 ≠ 1 := fun h3 ↦ hm3 (zpow_pow_eq_one_of_pow_eq_one h3 m)
  exact eq_neg_zeta_sq_or_neg_zeta_of_pow_six hw6 hw2 hw3

private lemma intModEq_mul_pm_one_iff {d s a b : ℤ} (hs : s = 1 ∨ s = -1) :
    s * a ≡ s * b [ZMOD d] ↔ a ≡ b [ZMOD d] := by
  rcases hs with rfl | rfl
  · simp
  · exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

private lemma intModEq_mul_pm_one_zero_iff {d s a : ℤ} (hs : s = 1 ∨ s = -1) :
    s * a ≡ 0 [ZMOD d] ↔ a ≡ 0 [ZMOD d] := by
  simpa using intModEq_mul_pm_one_iff (d := d) (a := a) (b := 0) hs

private lemma zpow_unit_exponents (α : ℂ) (s : ℤ) (n₀ k₀ : ℕ) :
    (α ^ s) ^ n₀ = α ^ (s * (n₀ : ℤ)) ∧
      (α ^ s) ^ (-(k₀ : ℤ)) = α ^ (-(s * (k₀ : ℤ))) := by
  constructor
  · rw [← zpow_natCast (α ^ s) n₀, ← zpow_mul]
  · rw [← zpow_mul, mul_neg]

private lemma not_dvd_both_of_coprime {a b d : ℕ} (hd : 1 < d) (hcop : Nat.Coprime a b)
    (ha : a % d = 0) (hb : b % d = 0) : False := by
  have hd_dvd : d ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hd_dvd
  omega

private lemma norm_exp_theta_mul_I (ε δ : ℤ) :
    ‖Complex.exp ((unimodularTheta ε δ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_neg_theta_mul_I (ε δ : ℤ) :
    ‖Complex.exp ((-unimodularTheta ε δ : ℂ) * Complex.I)‖ = 1 := by
  simpa using Complex.norm_exp_ofReal_mul_I (-unimodularTheta ε δ)

private lemma neg_zeta_sq_reduced_eval {w : ℂ} (hw : w = -zeta ^ 2 ∨ w = -zeta)
    {n₀ k₀ : ℕ} {t c₁ c₂ : ℤ} (ht : t = 1 ∨ t = -1)
    (hnt : (n₀ : ℤ) ≡ t * c₁ [ZMOD 6]) (hkt : (k₀ : ℤ) ≡ t * c₂ [ZMOD 6]) :
    ∃ u : ℤ, (u = 1 ∨ u = -1) ∧
      w ^ n₀ = (-zeta ^ 2) ^ (u * c₁) ∧
      w ^ (-(k₀ : ℤ)) = (-zeta ^ 2) ^ (-(u * c₂)) := by
  obtain ⟨s, hs, rfl⟩ := exists_sign_neg_zeta_sq hw
  obtain ⟨hzn, hzk⟩ := zpow_unit_exponents (-zeta ^ 2) s n₀ k₀
  have hu : s * t = 1 ∨ s * t = -1 := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  refine ⟨s * t, hu, ?_, ?_⟩
  · rw [hzn, neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff]
    simpa [mul_assoc] using (intModEq_mul_pm_one_iff hs).mpr hnt
  · rw [hzk, neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff]
    simpa [mul_assoc] using ((intModEq_mul_pm_one_iff hs).mpr hkt).neg

/-! ### Coprime Reduced-Equation Characterizations -/

/-- For coprime exponents `n₀, k₀`, a complex number `w` solves the reduced `(1, 1)` equation
if and only if `n₀ ≡ k₀ [MOD 3]` and `w ∈ {zeta, zeta ^ 2}`. -/
theorem mem_reducedZeros_one_one_iff {n₀ k₀ : ℕ} (hcop : Nat.Coprime n₀ k₀) {w : ℂ} :
    w ∈ reducedZeros n₀ k₀ 1 1 ↔ n₀ ≡ k₀ [MOD 3] ∧ (w = zeta ∨ w = zeta ^ 2) := by
  rw [mem_reducedZeros]
  constructor
  · rintro ⟨hw, heq⟩
    have heq' : w ^ n₀ + w ^ (-(k₀ : ℤ)) + 1 = 0 := by simpa using heq
    have hnorm_n : ‖w ^ n₀‖ = 1 := by rw [norm_pow, hw, one_pow]
    have hnorm_k : ‖w ^ (-(k₀ : ℤ))‖ = 1 := by rw [norm_zpow, hw, one_zpow]
    have huv := (unit_add_add_one_eq_zero_iff hnorm_n hnorm_k).mp heq'
    have hn3 : (w ^ n₀) ^ 3 = 1 := by
      rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · exact zeta_pow_three
      · exact zeta_sq_pow_three
    have hk3 : (w ^ (-(k₀ : ℤ))) ^ 3 = 1 := by
      rcases huv with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
      · exact zeta_sq_pow_three
      · exact zeta_pow_three
    have hw3 : w ^ 3 = 1 := pow_eq_one_of_coprime hcop (norm_ne_zero_of_eq_one hw) hn3 hk3
    have hw_mem : w = zeta ∨ w = zeta ^ 2 := by
      rcases pow_three_eq_one_iff.mp hw3 with rfl | rfl | rfl
      · rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (zeta_ne_one (by simpa using h1.symm))
        · exact False.elim (zeta_sq_ne_one (by simpa using h1.symm))
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hws : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w = zeta ^ s := by
      rcases hw_mem with rfl | rfl
      · exact ⟨1, Or.inl rfl, (zpow_one zeta).symm⟩
      · exact ⟨-1, Or.inr rfl, zeta_zpow_neg_one.symm⟩
    obtain ⟨s, hs, rfl⟩ := hws
    obtain ⟨hzn, hzk⟩ := zpow_unit_exponents zeta s n₀ k₀
    rw [hzn, hzk] at huv
    have hzmod : s * (n₀ : ℤ) ≡ s * (k₀ : ℤ) [ZMOD 3] := by
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hn_mod := zeta_zpow_eq_one_mod h1
        have hk_mod : s * (k₀ : ℤ) ≡ 1 [ZMOD 3] := by
          simpa using (zeta_zpow_eq_sq_mod h2).neg
        exact hn_mod.trans hk_mod.symm
      · have hn_mod := zeta_zpow_eq_sq_mod h1
        have hk_mod : s * (k₀ : ℤ) ≡ -1 [ZMOD 3] := by
          simpa using (zeta_zpow_eq_one_mod h2).neg
        exact hn_mod.trans hk_mod.symm
    have hmod_nat : n₀ ≡ k₀ [MOD 3] :=
      Int.natCast_modEq_iff.mp ((intModEq_mul_pm_one_iff hs).mp hzmod)
    exact ⟨hmod_nat, hw_mem⟩
  · rintro ⟨hmod, hw_mem⟩
    have hrem : n₀ % 3 = k₀ % 3 := hmod
    have hne0 : n₀ % 3 ≠ 0 := fun hn0 ↦
      not_dvd_both_of_coprime (by decide) hcop hn0 (by omega)
    have hcases : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
        (n₀ : ℤ) ≡ t [ZMOD 3] ∧ (k₀ : ℤ) ≡ t [ZMOD 3] := by
      have h12 : n₀ % 3 = 1 ∨ n₀ % 3 = 2 := by omega
      rcases h12 with h1 | h2
      · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> rw [Int.modEq_iff_dvd] <;> omega
      · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> rw [Int.modEq_iff_dvd] <;> omega
    obtain ⟨t, ht, hnt, hkt⟩ := hcases
    have hws : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w = zeta ^ s := by
      rcases hw_mem with rfl | rfl
      · exact ⟨1, Or.inl rfl, (zpow_one zeta).symm⟩
      · exact ⟨-1, Or.inr rfl, zeta_zpow_neg_one.symm⟩
    obtain ⟨s, hs, rfl⟩ := hws
    have hnorm : ‖zeta ^ s‖ = 1 := by rw [norm_zpow, norm_zeta, one_zpow]
    refine ⟨hnorm, ?_⟩
    obtain ⟨hzn, hzk⟩ := zpow_unit_exponents zeta s n₀ k₀
    have hsn : s * (n₀ : ℤ) ≡ s * t [ZMOD 3] := (intModEq_mul_pm_one_iff hs).mpr hnt
    have hsk : -(s * (k₀ : ℤ)) ≡ -(s * t) [ZMOD 3] :=
      ((intModEq_mul_pm_one_iff hs).mpr hkt).neg
    have hst : s * t = 1 ∨ s * t = -1 := by
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    have hpow_n : (zeta ^ s) ^ n₀ = zeta ^ (s * t) := by
      rw [hzn, zeta_zpow_eq_zeta_zpow_iff]
      exact hsn
    have hpow_k : (zeta ^ s) ^ (-(k₀ : ℤ)) = zeta ^ (-(s * t)) := by
      rw [hzk, zeta_zpow_eq_zeta_zpow_iff]
      exact hsk
    have hsum : (zeta ^ s) ^ n₀ + (zeta ^ s) ^ (-(k₀ : ℤ)) + 1 = 0 := by
      rw [hpow_n, hpow_k]
      rcases hst with h1 | h1 <;> rw [h1]
      · rw [zpow_one, zeta_zpow_neg_one]
        linear_combination one_add_zeta_add_zeta_sq
      · rw [zeta_zpow_neg_one, neg_neg, zpow_one]
        linear_combination one_add_zeta_add_zeta_sq
    simpa using hsum

/-- For coprime exponents `n₀, k₀`, a complex number `w` solves the reduced `(1, -1)` equation
if and only if `n₀ ≡ k₀ [MOD 6]` and `w ∈ {-zeta ^ 2, -zeta}`. -/
theorem mem_reducedZeros_one_neg_one_iff {n₀ k₀ : ℕ} (hcop : Nat.Coprime n₀ k₀) {w : ℂ} :
    w ∈ reducedZeros n₀ k₀ 1 (-1) ↔
      n₀ ≡ k₀ [MOD 6] ∧ (w = -zeta ^ 2 ∨ w = -zeta) := by
  rw [mem_reducedZeros]
  constructor
  · rintro ⟨hw, heq⟩
    have heq' : w ^ n₀ + w ^ (-(k₀ : ℤ)) - 1 = 0 := by
      linear_combination heq
    have hnorm_n : ‖w ^ n₀‖ = 1 := by rw [norm_pow, hw, one_pow]
    have hnorm_k : ‖w ^ (-(k₀ : ℤ))‖ = 1 := by rw [norm_zpow, hw, one_zpow]
    have huv := (unit_add_sub_one_eq_zero_iff hnorm_n hnorm_k).mp heq'
    have hn6 : (w ^ n₀) ^ 6 = 1 := by
      rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · exact neg_zeta_pow_six
      · exact neg_zeta_sq_pow_six
    have hk6 : (w ^ (-(k₀ : ℤ))) ^ 6 = 1 := by
      rcases huv with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
      · exact neg_zeta_sq_pow_six
      · exact neg_zeta_pow_six
    have hm : w ^ (n₀ : ℤ) = -zeta ^ 2 ∨ w ^ (n₀ : ℤ) = -zeta := by
      rw [zpow_natCast]
      rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr h1
      · exact Or.inl h1
    have hw_mem := mem_neg_zeta_pair_of_coprime hcop hw hn6 hk6 n₀ hm
    obtain ⟨s, hs, rfl⟩ := exists_sign_neg_zeta_sq hw_mem
    obtain ⟨hzn, hzk⟩ := zpow_unit_exponents (-zeta ^ 2) s n₀ k₀
    rw [hzn, hzk] at huv
    have hzmod : s * (n₀ : ℤ) ≡ s * (k₀ : ℤ) [ZMOD 6] := by
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hn_mod := neg_zeta_sq_zpow_eq_neg_zeta_mod h1
        have hk_mod : s * (k₀ : ℤ) ≡ -1 [ZMOD 6] := by
          simpa using (neg_zeta_sq_zpow_eq_self_mod h2).neg
        exact hn_mod.trans hk_mod.symm
      · have hn_mod := neg_zeta_sq_zpow_eq_self_mod h1
        have hk_mod : s * (k₀ : ℤ) ≡ 1 [ZMOD 6] := by
          simpa using (neg_zeta_sq_zpow_eq_neg_zeta_mod h2).neg
        exact hn_mod.trans hk_mod.symm
    have hmod_nat : n₀ ≡ k₀ [MOD 6] :=
      Int.natCast_modEq_iff.mp ((intModEq_mul_pm_one_iff hs).mp hzmod)
    exact ⟨hmod_nat, hw_mem⟩
  · rintro ⟨hmod, hw_mem⟩
    have hrem : n₀ % 6 = k₀ % 6 := hmod
    have hne2 : n₀ % 2 ≠ 0 := fun h0 ↦
      not_dvd_both_of_coprime (by decide) hcop h0 (by omega)
    have hne3 : n₀ % 3 ≠ 0 := fun h0 ↦
      not_dvd_both_of_coprime (by decide) hcop h0 (by omega)
    have hcases : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
        (n₀ : ℤ) ≡ t * 1 [ZMOD 6] ∧ (k₀ : ℤ) ≡ t * 1 [ZMOD 6] := by
      rcases (show n₀ % 6 = 1 ∨ n₀ % 6 = 5 by omega) with h1 | h5
      · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> rw [Int.modEq_iff_dvd] <;> omega
      · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> rw [Int.modEq_iff_dvd] <;> omega
    obtain ⟨t, ht, hnt, hkt⟩ := hcases
    obtain ⟨u, hu, hpow_n, hpow_k⟩ := neg_zeta_sq_reduced_eval hw_mem ht hnt hkt
    obtain ⟨s, _, rfl⟩ := exists_sign_neg_zeta_sq hw_mem
    refine ⟨norm_neg_zeta_sq_zpow s, ?_⟩
    have hsum : ((-zeta ^ 2) ^ s) ^ n₀ + (1 : ℂ) * ((-zeta ^ 2) ^ s) ^ (-(k₀ : ℤ)) +
        (-1 : ℂ) = 0 := by
      rw [hpow_n, hpow_k]
      rcases hu with rfl | rfl
      · rw [one_mul, zpow_one, neg_zeta_sq_zpow_neg_one]
        linear_combination -one_add_zeta_add_zeta_sq
      · rw [neg_one_mul, neg_zeta_sq_zpow_neg_one, neg_neg, zpow_one]
        linear_combination -one_add_zeta_add_zeta_sq
    simpa using hsum

/-- For coprime exponents `n₀, k₀`, a complex number `w` solves the reduced `(-1, 1)` equation
if and only if `n₀ + 2 * k₀ ≡ 0 [MOD 6]` and `w ∈ {-zeta ^ 2, -zeta}`. -/
theorem mem_reducedZeros_neg_one_one_iff {n₀ k₀ : ℕ} (hcop : Nat.Coprime n₀ k₀) {w : ℂ} :
    w ∈ reducedZeros n₀ k₀ (-1) 1 ↔
      n₀ + 2 * k₀ ≡ 0 [MOD 6] ∧ (w = -zeta ^ 2 ∨ w = -zeta) := by
  rw [mem_reducedZeros]
  constructor
  · rintro ⟨hw, heq⟩
    have heq' : w ^ n₀ - w ^ (-(k₀ : ℤ)) + 1 = 0 := by
      linear_combination heq
    have hnorm_n : ‖w ^ n₀‖ = 1 := by rw [norm_pow, hw, one_pow]
    have hnorm_k : ‖w ^ (-(k₀ : ℤ))‖ = 1 := by rw [norm_zpow, hw, one_zpow]
    have huv := (unit_sub_add_one_eq_zero_iff hnorm_n hnorm_k).mp heq'
    have hn6 : (w ^ n₀) ^ 6 = 1 := by
      rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · exact zeta_pow_six
      · exact zeta_sq_pow_six
    have hk6 : (w ^ (-(k₀ : ℤ))) ^ 6 = 1 := by
      rcases huv with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
      · exact neg_zeta_sq_pow_six
      · exact neg_zeta_pow_six
    have hm : w ^ (-(k₀ : ℤ)) = -zeta ^ 2 ∨ w ^ (-(k₀ : ℤ)) = -zeta := by
      rcases huv with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inl h2
      · exact Or.inr h2
    have hw_mem := mem_neg_zeta_pair_of_coprime hcop hw hn6 hk6 (-(k₀ : ℤ)) hm
    obtain ⟨s, hs, rfl⟩ := exists_sign_neg_zeta_sq hw_mem
    obtain ⟨hzn, hzk⟩ := zpow_unit_exponents (-zeta ^ 2) s n₀ k₀
    rw [hzn, hzk] at huv
    have hzmod : s * ((n₀ : ℤ) + 2 * (k₀ : ℤ)) ≡ 0 [ZMOD 6] := by
      rw [show s * ((n₀ : ℤ) + 2 * (k₀ : ℤ)) = s * (n₀ : ℤ) + 2 * (s * (k₀ : ℤ)) by ring]
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hn_mod := neg_zeta_sq_zpow_eq_zeta_mod h1
        have hk_mod : s * (k₀ : ℤ) ≡ -1 [ZMOD 6] := by
          simpa using (neg_zeta_sq_zpow_eq_self_mod h2).neg
        simpa using hn_mod.add (hk_mod.mul_left 2)
      · have hn_mod := neg_zeta_sq_zpow_eq_zeta_sq_mod h1
        have hk_mod : s * (k₀ : ℤ) ≡ 1 [ZMOD 6] := by
          simpa using (neg_zeta_sq_zpow_eq_neg_zeta_mod h2).neg
        simpa using hn_mod.add (hk_mod.mul_left 2)
    have hzmod0 : ((n₀ + 2 * k₀ : ℕ) : ℤ) ≡ ((0 : ℕ) : ℤ) [ZMOD 6] := by
      push_cast
      exact (intModEq_mul_pm_one_zero_iff hs).mp hzmod
    exact ⟨Int.natCast_modEq_iff.mp hzmod0, hw_mem⟩
  · rintro ⟨hmod, hw_mem⟩
    have hrem : (n₀ + 2 * k₀) % 6 = 0 := hmod
    have hne2 : k₀ % 2 ≠ 0 := fun h0 ↦
      not_dvd_both_of_coprime (by decide) hcop (by omega) h0
    have hne3 : k₀ % 3 ≠ 0 := fun h0 ↦
      not_dvd_both_of_coprime (by decide) hcop (by omega) h0
    have hcases : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
        (n₀ : ℤ) ≡ t * 2 [ZMOD 6] ∧ (k₀ : ℤ) ≡ t * (-1) [ZMOD 6] := by
      rcases (show k₀ % 6 = 1 ∨ k₀ % 6 = 5 by omega) with h1 | h5
      · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> rw [Int.modEq_iff_dvd] <;> omega
      · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> rw [Int.modEq_iff_dvd] <;> omega
    obtain ⟨t, ht, hnt, hkt⟩ := hcases
    obtain ⟨u, hu, hpow_n, hpow_k⟩ := neg_zeta_sq_reduced_eval hw_mem ht hnt hkt
    obtain ⟨s, _, rfl⟩ := exists_sign_neg_zeta_sq hw_mem
    refine ⟨norm_neg_zeta_sq_zpow s, ?_⟩
    have hsum : ((-zeta ^ 2) ^ s) ^ n₀ + (-1 : ℂ) * ((-zeta ^ 2) ^ s) ^ (-(k₀ : ℤ)) +
        (1 : ℂ) = 0 := by
      rw [hpow_n, hpow_k]
      rcases hu with rfl | rfl
      · rw [one_mul, show -((1 : ℤ) * -1) = 1 by norm_num, zpow_one, neg_zeta_sq_zpow_two]
        linear_combination one_add_zeta_add_zeta_sq
      · rw [show (-1 : ℤ) * 2 = -2 by norm_num, show -((-1 : ℤ) * -1) = -1 by norm_num,
          neg_zeta_sq_zpow_neg_two, neg_zeta_sq_zpow_neg_one]
        linear_combination one_add_zeta_add_zeta_sq
    simpa using hsum

/-- For coprime exponents `n₀, k₀`, a complex number `w` solves the reduced `(-1, -1)` equation
if and only if `(4 * (n₀ : ℤ) - (k₀ : ℤ)) ≡ 0 [ZMOD 6]` and `w ∈ {-zeta ^ 2, -zeta}`. -/
theorem mem_reducedZeros_neg_one_neg_one_iff {n₀ k₀ : ℕ} (hcop : Nat.Coprime n₀ k₀) {w : ℂ} :
    w ∈ reducedZeros n₀ k₀ (-1) (-1) ↔
      ((4 * (n₀ : ℤ) - (k₀ : ℤ)) ≡ 0 [ZMOD 6]) ∧ (w = -zeta ^ 2 ∨ w = -zeta) := by
  rw [mem_reducedZeros]
  constructor
  · rintro ⟨hw, heq⟩
    have heq' : w ^ n₀ - w ^ (-(k₀ : ℤ)) - 1 = 0 := by
      linear_combination heq
    have hnorm_n : ‖w ^ n₀‖ = 1 := by rw [norm_pow, hw, one_pow]
    have hnorm_k : ‖w ^ (-(k₀ : ℤ))‖ = 1 := by rw [norm_zpow, hw, one_zpow]
    have huv := (unit_sub_sub_one_eq_zero_iff hnorm_n hnorm_k).mp heq'
    have hn6 : (w ^ n₀) ^ 6 = 1 := by
      rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · exact neg_zeta_pow_six
      · exact neg_zeta_sq_pow_six
    have hk6 : (w ^ (-(k₀ : ℤ))) ^ 6 = 1 := by
      rcases huv with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
      · exact zeta_sq_pow_six
      · exact zeta_pow_six
    have hm : w ^ (n₀ : ℤ) = -zeta ^ 2 ∨ w ^ (n₀ : ℤ) = -zeta := by
      rw [zpow_natCast]
      rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr h1
      · exact Or.inl h1
    have hw_mem := mem_neg_zeta_pair_of_coprime hcop hw hn6 hk6 n₀ hm
    obtain ⟨s, hs, rfl⟩ := exists_sign_neg_zeta_sq hw_mem
    obtain ⟨hzn, hzk⟩ := zpow_unit_exponents (-zeta ^ 2) s n₀ k₀
    rw [hzn, hzk] at huv
    have hzmod : s * (4 * (n₀ : ℤ) - (k₀ : ℤ)) ≡ 0 [ZMOD 6] := by
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hn_mod := neg_zeta_sq_zpow_eq_neg_zeta_mod h1
        have hk_mod := neg_zeta_sq_zpow_eq_zeta_sq_mod h2
        have hcomb := (hn_mod.mul_left 4).add hk_mod
        rw [show 4 * (s * (n₀ : ℤ)) + -(s * (k₀ : ℤ)) = s * (4 * (n₀ : ℤ) - (k₀ : ℤ)) by ring,
          show 4 * (-1 : ℤ) + -2 = (-1 : ℤ) * 6 by norm_num] at hcomb
        exact hcomb.trans (Int.modEq_zero_iff_dvd.mpr ⟨-1, by ring⟩)
      · have hn_mod := neg_zeta_sq_zpow_eq_self_mod h1
        have hk_mod := neg_zeta_sq_zpow_eq_zeta_mod h2
        have hcomb := (hn_mod.mul_left 4).add hk_mod
        rw [show 4 * (s * (n₀ : ℤ)) + -(s * (k₀ : ℤ)) = s * (4 * (n₀ : ℤ) - (k₀ : ℤ)) by ring,
          show 4 * (1 : ℤ) + 2 = (1 : ℤ) * 6 by norm_num] at hcomb
        exact hcomb.trans (Int.modEq_zero_iff_dvd.mpr ⟨1, by ring⟩)
    exact ⟨(intModEq_mul_pm_one_zero_iff hs).mp hzmod, hw_mem⟩
  · rintro ⟨hmod, hw_mem⟩
    rw [Int.modEq_iff_dvd] at hmod
    obtain ⟨q, hq⟩ := hmod
    have hne2 : n₀ % 2 ≠ 0 := fun h0 ↦
      not_dvd_both_of_coprime (by decide) hcop h0 (by omega)
    have hne3 : n₀ % 3 ≠ 0 := fun h0 ↦
      not_dvd_both_of_coprime (by decide) hcop h0 (by omega)
    have hcases : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
        (n₀ : ℤ) ≡ t * 1 [ZMOD 6] ∧ (k₀ : ℤ) ≡ t * (-2) [ZMOD 6] := by
      rcases (show n₀ % 6 = 1 ∨ n₀ % 6 = 5 by omega) with h1 | h5
      · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> rw [Int.modEq_iff_dvd] <;> omega
      · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> rw [Int.modEq_iff_dvd] <;> omega
    obtain ⟨t, ht, hnt, hkt⟩ := hcases
    obtain ⟨u, hu, hpow_n, hpow_k⟩ := neg_zeta_sq_reduced_eval hw_mem ht hnt hkt
    obtain ⟨s, _, rfl⟩ := exists_sign_neg_zeta_sq hw_mem
    refine ⟨norm_neg_zeta_sq_zpow s, ?_⟩
    have hsum : ((-zeta ^ 2) ^ s) ^ n₀ + (-1 : ℂ) * ((-zeta ^ 2) ^ s) ^ (-(k₀ : ℤ)) +
        (-1 : ℂ) = 0 := by
      rw [hpow_n, hpow_k]
      rcases hu with rfl | rfl
      · rw [one_mul, show -((1 : ℤ) * -2) = 2 by norm_num, zpow_one, neg_zeta_sq_zpow_two]
        linear_combination -one_add_zeta_add_zeta_sq
      · rw [neg_one_mul, neg_zeta_sq_zpow_neg_one, show -((-1 : ℤ) * -2) = -2 by norm_num,
          neg_zeta_sq_zpow_neg_two]
        linear_combination -one_add_zeta_add_zeta_sq
    simpa using hsum

/-- Unified characterization of solutions to the coprime reduced equation in terms of the four
sign-dependent arithmetic congruences and `HarmonicTrinomial.unimodularTheta`. -/
theorem mem_reducedZeros_iff_of_coprime {n₀ k₀ : ℕ} (hcop : Nat.Coprime n₀ k₀)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) {w : ℂ} :
    w ∈ reducedZeros n₀ k₀ ε δ ↔
      ((ε = 1 ∧ δ = 1 ∧ n₀ ≡ k₀ [MOD 3]) ∨
       (ε = 1 ∧ δ = -1 ∧ n₀ ≡ k₀ [MOD 6]) ∨
       (ε = -1 ∧ δ = 1 ∧ n₀ + 2 * k₀ ≡ 0 [MOD 6]) ∨
       (ε = -1 ∧ δ = -1 ∧ ((4 * (n₀ : ℤ) - (k₀ : ℤ)) ≡ 0 [ZMOD 6]))) ∧
        (w = Complex.exp ((unimodularTheta ε δ : ℂ) * Complex.I) ∨
          w = Complex.exp ((-unimodularTheta ε δ : ℂ) * Complex.I)) := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
  · rw [mem_reducedZeros_one_one_iff hcop, unimodularTheta_one_one]
    push_cast
    rw [exp_two_pi_div_three_mul_I, exp_neg_two_pi_div_three_mul_I]
    simp
  · rw [mem_reducedZeros_one_neg_one_iff hcop, unimodularTheta_one_neg_one]
    push_cast
    rw [exp_pi_div_three_mul_I, exp_neg_pi_div_three_mul_I]
    simp
  · rw [mem_reducedZeros_neg_one_one_iff hcop, unimodularTheta_neg_one_one]
    push_cast
    rw [exp_pi_div_three_mul_I, exp_neg_pi_div_three_mul_I]
    simp
  · rw [mem_reducedZeros_neg_one_neg_one_iff hcop, unimodularTheta_neg_one_neg_one]
    push_cast
    rw [exp_pi_div_three_mul_I, exp_neg_pi_div_three_mul_I]
    simp

/-! ### Classification of Unimodular Zeros -/

/-- When `1 ≤ k`, `ε, δ ∈ {-1, 1}`, and `HarmonicTrinomial.unimodularCongruence n k ε δ` holds,
`HarmonicTrinomial.unimodularZeros n k ε δ` equals the unit-circle `Nat.gcd n k`-th root
preimage of `{exp(iθ), exp(-iθ)}`. -/
theorem unimodularZeros_eq_pow_preimage_of_congruence {n k : ℕ} (hk : 1 ≤ k)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hcong : unimodularCongruence n k ε δ) :
    unimodularZeros n k ε δ =
      {z : ℂ | ‖z‖ = 1 ∧
        (z ^ Nat.gcd n k = Complex.exp ((unimodularTheta ε δ : ℂ) * Complex.I) ∨
          z ^ Nat.gcd n k = Complex.exp ((-unimodularTheta ε δ : ℂ) * Complex.I))} := by
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk
  have hcop : Nat.Coprime (n / Nat.gcd n k) (k / Nat.gcd n k) :=
    Nat.coprime_div_gcd_div_gcd hg
  rw [unimodularCongruence_def] at hcong
  ext z
  rw [mem_unimodularZeros_iff_pow_gcd_mem_reducedZeros,
    mem_reducedZeros_iff_of_coprime hcop hε hδ]
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hcong, h⟩⟩

/-- When `1 ≤ k`, `ε, δ ∈ {-1, 1}`, and `HarmonicTrinomial.unimodularCongruence n k ε δ` fails,
`HarmonicTrinomial.unimodularZeros n k ε δ` is empty. -/
theorem unimodularZeros_eq_empty_of_not_congruence {n k : ℕ} (hk : 1 ≤ k)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hnot : ¬unimodularCongruence n k ε δ) :
    unimodularZeros n k ε δ = ∅ := by
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk
  have hcop : Nat.Coprime (n / Nat.gcd n k) (k / Nat.gcd n k) :=
    Nat.coprime_div_gcd_div_gcd hg
  rw [unimodularCongruence_def] at hnot
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  rw [mem_unimodularZeros_iff_pow_gcd_mem_reducedZeros,
    mem_reducedZeros_iff_of_coprime hcop hε hδ] at hz
  exact hnot hz.2.1

/-- Classification of unimodular zeros of `HarmonicTrinomial.harmonicTrinomial n k ε δ` for
`1 ≤ k` and `ε, δ ∈ {-1, 1}`: nonemptiness is equivalent to
`HarmonicTrinomial.unimodularCongruence n k ε δ`; every unimodular zero `z` has `z ^ gcd(n, k)`
equal to `exp(±iθ)`; when the congruence holds, both values are attained and there are
finitely many, specifically `2 * Nat.gcd n k`, unimodular zeros. -/
theorem unimodular_zeros_classification {n k : ℕ} (hk : 1 ≤ k)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    ((unimodularZeros n k ε δ).Nonempty ↔ unimodularCongruence n k ε δ) ∧
    (∀ z ∈ unimodularZeros n k ε δ,
      z ^ Nat.gcd n k = Complex.exp ((unimodularTheta ε δ : ℂ) * Complex.I) ∨
        z ^ Nat.gcd n k = Complex.exp ((-unimodularTheta ε δ : ℂ) * Complex.I)) ∧
    (unimodularCongruence n k ε δ →
      (fun z : ℂ ↦ z ^ Nat.gcd n k) '' unimodularZeros n k ε δ =
        {Complex.exp ((unimodularTheta ε δ : ℂ) * Complex.I),
          Complex.exp ((-unimodularTheta ε δ : ℂ) * Complex.I)}) ∧
    (unimodularCongruence n k ε δ →
      (unimodularZeros n k ε δ).Finite ∧
        (unimodularZeros n k ε δ).ncard = 2 * Nat.gcd n k) := by
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk
  have hcop : Nat.Coprime (n / Nat.gcd n k) (k / Nat.gcd n k) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hmem_pow : ∀ z ∈ unimodularZeros n k ε δ,
      z ^ Nat.gcd n k = Complex.exp ((unimodularTheta ε δ : ℂ) * Complex.I) ∨
        z ^ Nat.gcd n k = Complex.exp ((-unimodularTheta ε δ : ℂ) * Complex.I) := by
    intro z hz
    rw [mem_unimodularZeros_iff_pow_gcd_mem_reducedZeros,
      mem_reducedZeros_iff_of_coprime hcop hε hδ] at hz
    exact hz.2.2
  have hmem_of_cong : ∀ hcong : unimodularCongruence n k ε δ,
      explicitZeroPos n k ε δ 0 ∈ unimodularZeros n k ε δ ∧
        explicitZeroNeg n k ε δ 0 ∈ unimodularZeros n k ε δ := by
    intro hcong
    rw [unimodularZeros_eq_pow_preimage_of_congruence hk hε hδ hcong]
    exact ⟨⟨norm_explicitZeroPos n k ε δ 0, Or.inl (explicitZeroPos_pow_gcd hk ε δ 0)⟩,
      ⟨norm_explicitZeroNeg n k ε δ 0, Or.inr (explicitZeroNeg_pow_gcd hk ε δ 0)⟩⟩
  refine ⟨⟨?_, ?_⟩, hmem_pow, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    rw [mem_unimodularZeros_iff_pow_gcd_mem_reducedZeros,
      mem_reducedZeros_iff_of_coprime hcop hε hδ] at hz
    rw [unimodularCongruence_def]
    exact hz.2.1
  · intro hcong
    exact ⟨explicitZeroPos n k ε δ 0, (hmem_of_cong hcong).1⟩
  · intro hcong
    ext w
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hmem_pow z hz
    · rintro (rfl | rfl)
      · exact ⟨explicitZeroPos n k ε δ 0, (hmem_of_cong hcong).1,
          explicitZeroPos_pow_gcd hk ε δ 0⟩
      · exact ⟨explicitZeroNeg n k ε δ 0, (hmem_of_cong hcong).2,
          explicitZeroNeg_pow_gcd hk ε δ 0⟩
  · intro hcong
    rw [unimodularZeros_eq_pow_preimage_of_congruence hk hε hδ hcong]
    exact ⟨unitCircle_pow_preimage_union_finite hg (norm_exp_theta_mul_I ε δ)
        (norm_exp_neg_theta_mul_I ε δ),
      unitCircle_pow_preimage_union_ncard hg (norm_exp_theta_mul_I ε δ)
        (norm_exp_neg_theta_mul_I ε δ) (exp_unimodularTheta_ne_exp_neg ε δ)⟩

private lemma unimodularZeros_row_helper {n k : ℕ} (hk : 1 ≤ k)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    {P : Prop} (hP : unimodularCongruence n k ε δ ↔ P)
    {w₁ w₂ : ℂ}
    (hw₁ : Complex.exp ((unimodularTheta ε δ : ℂ) * Complex.I) = w₁)
    (hw₂ : Complex.exp ((-unimodularTheta ε δ : ℂ) * Complex.I) = w₂) :
    ((unimodularZeros n k ε δ).Nonempty ↔ P) ∧
    (∀ z ∈ unimodularZeros n k ε δ, z ^ Nat.gcd n k = w₁ ∨ z ^ Nat.gcd n k = w₂) ∧
    (P → (unimodularZeros n k ε δ).Finite ∧ (unimodularZeros n k ε δ).ncard = 2 * Nat.gcd n k) :=
  by
  have hcls := unimodular_zeros_classification (n := n) hk hε hδ
  refine ⟨hcls.1.trans hP, ?_, fun h ↦ hcls.2.2.2 (hP.mpr h)⟩
  intro z hz
  have hpow := hcls.2.1 z hz
  rwa [hw₁, hw₂] at hpow

/-- Unimodular zero classification in the `(ε, δ) = (1, 1)` case: existence of unimodular zeros
is equivalent to `n / gcd(n, k) ≡ k / gcd(n, k) [MOD 3]`, every unimodular zero satisfies
`z ^ gcd(n, k) ∈ {zeta, zeta ^ 2}`, and when the congruence holds there are `2 * gcd(n, k)`
distinct unimodular zeros. -/
theorem unimodularZeros_one_one {n k : ℕ} (hk : 1 ≤ k) :
    ((unimodularZeros n k 1 1).Nonempty ↔
      n / Nat.gcd n k ≡ k / Nat.gcd n k [MOD 3]) ∧
    (∀ z ∈ unimodularZeros n k 1 1,
      z ^ Nat.gcd n k = zeta ∨ z ^ Nat.gcd n k = zeta ^ 2) ∧
    (n / Nat.gcd n k ≡ k / Nat.gcd n k [MOD 3] →
      (unimodularZeros n k 1 1).Finite ∧
        (unimodularZeros n k 1 1).ncard = 2 * Nat.gcd n k) :=
  unimodularZeros_row_helper hk (Or.inl rfl) (Or.inl rfl) (unimodularCongruence_one_one n k)
    (by rw [unimodularTheta_one_one]; push_cast; exact exp_two_pi_div_three_mul_I)
    (by rw [unimodularTheta_one_one]; push_cast; exact exp_neg_two_pi_div_three_mul_I)

/-- Unimodular zero classification in the `(ε, δ) = (1, -1)` case: existence of unimodular zeros
is equivalent to `n / gcd(n, k) ≡ k / gcd(n, k) [MOD 6]`, every unimodular zero satisfies
`z ^ gcd(n, k) ∈ {-zeta ^ 2, -zeta}`, and when the congruence holds there are `2 * gcd(n, k)`
distinct unimodular zeros. -/
theorem unimodularZeros_one_neg_one {n k : ℕ} (hk : 1 ≤ k) :
    ((unimodularZeros n k 1 (-1)).Nonempty ↔
      n / Nat.gcd n k ≡ k / Nat.gcd n k [MOD 6]) ∧
    (∀ z ∈ unimodularZeros n k 1 (-1),
      z ^ Nat.gcd n k = -zeta ^ 2 ∨ z ^ Nat.gcd n k = -zeta) ∧
    (n / Nat.gcd n k ≡ k / Nat.gcd n k [MOD 6] →
      (unimodularZeros n k 1 (-1)).Finite ∧
        (unimodularZeros n k 1 (-1)).ncard = 2 * Nat.gcd n k) :=
  unimodularZeros_row_helper hk (Or.inl rfl) (Or.inr rfl) (unimodularCongruence_one_neg_one n k)
    (by rw [unimodularTheta_one_neg_one]; push_cast; exact exp_pi_div_three_mul_I)
    (by rw [unimodularTheta_one_neg_one]; push_cast; exact exp_neg_pi_div_three_mul_I)

/-- Unimodular zero classification in the `(ε, δ) = (-1, 1)` case: existence of unimodular zeros
is equivalent to `n / gcd(n, k) + 2 * (k / gcd(n, k)) ≡ 0 [MOD 6]`, every unimodular zero
satisfies `z ^ gcd(n, k) ∈ {-zeta ^ 2, -zeta}`, and when the congruence holds there are
`2 * gcd(n, k)` distinct unimodular zeros. -/
theorem unimodularZeros_neg_one_one {n k : ℕ} (hk : 1 ≤ k) :
    ((unimodularZeros n k (-1) 1).Nonempty ↔
      n / Nat.gcd n k + 2 * (k / Nat.gcd n k) ≡ 0 [MOD 6]) ∧
    (∀ z ∈ unimodularZeros n k (-1) 1,
      z ^ Nat.gcd n k = -zeta ^ 2 ∨ z ^ Nat.gcd n k = -zeta) ∧
    (n / Nat.gcd n k + 2 * (k / Nat.gcd n k) ≡ 0 [MOD 6] →
      (unimodularZeros n k (-1) 1).Finite ∧
        (unimodularZeros n k (-1) 1).ncard = 2 * Nat.gcd n k) :=
  unimodularZeros_row_helper hk (Or.inr rfl) (Or.inl rfl) (unimodularCongruence_neg_one_one n k)
    (by rw [unimodularTheta_neg_one_one]; push_cast; exact exp_pi_div_three_mul_I)
    (by rw [unimodularTheta_neg_one_one]; push_cast; exact exp_neg_pi_div_three_mul_I)

/-- Unimodular zero classification in the `(ε, δ) = (-1, -1)` case: existence of unimodular zeros
is equivalent to `4 * (n / gcd(n, k)) - k / gcd(n, k) ≡ 0 [ZMOD 6]`, every unimodular zero
satisfies `z ^ gcd(n, k) ∈ {-zeta ^ 2, -zeta}`, and when the congruence holds there are
`2 * gcd(n, k)` distinct unimodular zeros. -/
theorem unimodularZeros_neg_one_neg_one {n k : ℕ} (hk : 1 ≤ k) :
    ((unimodularZeros n k (-1) (-1)).Nonempty ↔
      ((4 * ((n / Nat.gcd n k : ℕ) : ℤ) - ((k / Nat.gcd n k : ℕ) : ℤ)) ≡ 0 [ZMOD 6])) ∧
    (∀ z ∈ unimodularZeros n k (-1) (-1),
      z ^ Nat.gcd n k = -zeta ^ 2 ∨ z ^ Nat.gcd n k = -zeta) ∧
    (((4 * ((n / Nat.gcd n k : ℕ) : ℤ) - ((k / Nat.gcd n k : ℕ) : ℤ)) ≡ 0 [ZMOD 6]) →
      (unimodularZeros n k (-1) (-1)).Finite ∧
        (unimodularZeros n k (-1) (-1)).ncard = 2 * Nat.gcd n k) :=
  unimodularZeros_row_helper hk (Or.inr rfl) (Or.inr rfl) (unimodularCongruence_neg_one_neg_one n k)
    (by rw [unimodularTheta_neg_one_neg_one]; push_cast; exact exp_pi_div_three_mul_I)
    (by rw [unimodularTheta_neg_one_neg_one]; push_cast; exact exp_neg_pi_div_three_mul_I)

/-- Natural-number congruence specialization of `HarmonicTrinomial.unimodularZeros_neg_one_neg_one`
under `1 ≤ k` and `k < n`, using truncated natural subtraction
`4 * (n / gcd(n, k)) - k / gcd(n, k)`. -/
theorem unimodularZeros_neg_one_neg_one_nat {n k : ℕ} (hk : 1 ≤ k) (hnk : k < n) :
    ((unimodularZeros n k (-1) (-1)).Nonempty ↔
      4 * (n / Nat.gcd n k) - k / Nat.gcd n k ≡ 0 [MOD 6]) ∧
    (∀ z ∈ unimodularZeros n k (-1) (-1),
      z ^ Nat.gcd n k = -zeta ^ 2 ∨ z ^ Nat.gcd n k = -zeta) ∧
    (4 * (n / Nat.gcd n k) - k / Nat.gcd n k ≡ 0 [MOD 6] →
      (unimodularZeros n k (-1) (-1)).Finite ∧
        (unimodularZeros n k (-1) (-1)).ncard = 2 * Nat.gcd n k) := by
  have hle : k / Nat.gcd n k ≤ 4 * (n / Nat.gcd n k) :=
    (Nat.div_le_div_right hnk.le).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hiff := intModEq_four_sub_zero_iff_natModEq hle
  have hbase := unimodularZeros_neg_one_neg_one hk (n := n)
  exact ⟨hbase.1.trans hiff, hbase.2.1, fun h ↦ hbase.2.2 (hiff.mpr h)⟩

/-! ### Explicit Characterization of Unimodular Zeros -/

/-- Under `1 ≤ k`, `ε, δ ∈ {-1, 1}`, and `HarmonicTrinomial.unimodularCongruence n k ε δ`, the
unimodular zero set equals the disjoint union of the two explicit `Nat.gcd n k`-element branches
`HarmonicTrinomial.explicitZeroPos` and `HarmonicTrinomial.explicitZeroNeg` over
`Finset.range (Nat.gcd n k)`, yielding `2 * Nat.gcd n k` distinct unimodular zeros. -/
theorem unimodular_zeros_explicit {n k : ℕ} (hk : 1 ≤ k)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hcong : unimodularCongruence n k ε δ) :
    unimodularZeros n k ε δ =
        explicitZeroPos n k ε δ '' (Finset.range (Nat.gcd n k) : Set ℕ) ∪
          explicitZeroNeg n k ε δ '' (Finset.range (Nat.gcd n k) : Set ℕ) ∧
      Set.InjOn (explicitZeroPos n k ε δ) (Finset.range (Nat.gcd n k) : Set ℕ) ∧
      Set.InjOn (explicitZeroNeg n k ε δ) (Finset.range (Nat.gcd n k) : Set ℕ) ∧
      Disjoint (explicitZeroPos n k ε δ '' (Finset.range (Nat.gcd n k) : Set ℕ))
        (explicitZeroNeg n k ε δ '' (Finset.range (Nat.gcd n k) : Set ℕ)) ∧
      ((unimodularZeros n k ε δ).Finite ∧
        (unimodularZeros n k ε δ).ncard = 2 * Nat.gcd n k) := by
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk
  have hset : unimodularZeros n k ε δ =
      explicitZeroPos n k ε δ '' (Finset.range (Nat.gcd n k) : Set ℕ) ∪
        explicitZeroNeg n k ε δ '' (Finset.range (Nat.gcd n k) : Set ℕ) := by
    rw [unimodularZeros_eq_pow_preimage_of_congruence hk hε hδ hcong,
      unitCircle_pow_preimage_union_eq hg (t₂ := -unimodularTheta ε δ) rfl (by push_cast; rfl)]
    have hpos : anglePreimage (Nat.gcd n k) (unimodularTheta ε δ) = explicitZeroPos n k ε δ :=
      funext fun j ↦ (explicitZeroPos_eq_anglePreimage n k ε δ j).symm
    have hneg : anglePreimage (Nat.gcd n k) (-unimodularTheta ε δ) = explicitZeroNeg n k ε δ :=
      funext fun j ↦ (explicitZeroNeg_eq_anglePreimage n k ε δ j).symm
    rw [hpos, hneg]
  have hdisj :
      Disjoint (explicitZeroPos n k ε δ '' (Finset.range (Nat.gcd n k) : Set ℕ))
        (explicitZeroNeg n k ε δ '' (Finset.range (Nat.gcd n k) : Set ℕ)) := by
    rw [Set.disjoint_left]
    rintro z ⟨j₁, _, rfl⟩ ⟨j₂, _, heq⟩
    exact explicitZeroPos_ne_explicitZeroNeg (n := n) hk ε δ j₁ j₂ heq.symm
  exact ⟨hset, explicitZeroPos_injOn hk ε δ, explicitZeroNeg_injOn hk ε δ, hdisj,
    (unimodular_zeros_classification (n := n) hk hε hδ).2.2.2 hcong⟩

/-- Under `1 ≤ k`, `ε, δ ∈ {-1, 1}`, and `HarmonicTrinomial.unimodularCongruence n k ε δ`, a
complex number `z` is a unimodular zero of `HarmonicTrinomial.harmonicTrinomial n k ε δ` if and
only if `z = explicitZeroPos n k ε δ j` or `z = explicitZeroNeg n k ε δ j` for some
`j < Nat.gcd n k`. -/
theorem mem_unimodularZeros_explicit_iff {n k : ℕ} (hk : 1 ≤ k)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hcong : unimodularCongruence n k ε δ) :
    ∀ z : ℂ, z ∈ unimodularZeros n k ε δ ↔
      ∃ j < Nat.gcd n k, z = explicitZeroPos n k ε δ j ∨ z = explicitZeroNeg n k ε δ j := by
  intro z
  rw [(unimodular_zeros_explicit hk hε hδ hcong).1]
  simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, hj, Or.inl rfl⟩
    · exact ⟨j, hj, Or.inr rfl⟩
  · rintro ⟨j, hj, rfl | rfl⟩
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩

/-! ### Concrete Intended-Domain Witnesses -/

private lemma witness_helper (n k : ℕ) (hk : 1 ≤ k)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hcong : unimodularCongruence n k ε δ) (m : ℕ) (hm : 2 * Nat.gcd n k = m)
    (j : ℕ) (hj : j < Nat.gcd n k) :
    unimodularCongruence n k ε δ ∧ (unimodularZeros n k ε δ).Nonempty ∧
      (unimodularZeros n k ε δ).ncard = m ∧
      explicitZeroPos n k ε δ j ∈ unimodularZeros n k ε δ ∧
      explicitZeroNeg n k ε δ j ∈ unimodularZeros n k ε δ := by
  have hcls := unimodular_zeros_classification (n := n) hk hε hδ
  have hexp := mem_unimodularZeros_explicit_iff (n := n) hk hε hδ hcong
  refine ⟨hcong, hcls.1.mpr hcong, (hcls.2.2.2 hcong).2.trans hm, ?_, ?_⟩
  · exact (hexp _).mpr ⟨j, hj, Or.inl rfl⟩
  · exact (hexp _).mpr ⟨j, hj, Or.inr rfl⟩

/-- Concrete intended-domain witness for `(ε, δ) = (1, 1)` at `n = 8`, `k = 2` (`gcd = 2`). -/
theorem witness_one_one :
    unimodularCongruence 8 2 1 1 ∧
      (unimodularZeros 8 2 1 1).Nonempty ∧
      (unimodularZeros 8 2 1 1).ncard = 4 ∧
      explicitZeroPos 8 2 1 1 0 ∈ unimodularZeros 8 2 1 1 := by
  have hw := witness_helper 8 2 (by decide) (Or.inl rfl) (Or.inl rfl)
    ((unimodularCongruence_one_one 8 2).mpr (by decide)) 4 (by decide) 0 (by decide)
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩

/-- Concrete intended-domain witness for `(ε, δ) = (1, -1)` at `n = 21`, `k = 3` (`gcd = 3`). -/
theorem witness_one_neg_one :
    unimodularCongruence 21 3 1 (-1) ∧
      (unimodularZeros 21 3 1 (-1)).ncard = 6 ∧
      explicitZeroNeg 21 3 1 (-1) 2 ∈ unimodularZeros 21 3 1 (-1) := by
  have hw := witness_helper 21 3 (by decide) (Or.inl rfl) (Or.inr rfl)
    ((unimodularCongruence_one_neg_one 21 3).mpr (by decide)) 6 (by decide) 2 (by decide)
  exact ⟨hw.1, hw.2.2.1, hw.2.2.2.2⟩

/-- Concrete intended-domain witness for `(ε, δ) = (-1, 1)` at `n = 8`, `k = 2` (`gcd = 2`). -/
theorem witness_neg_one_one :
    unimodularCongruence 8 2 (-1) 1 ∧
      (unimodularZeros 8 2 (-1) 1).ncard = 4 ∧
      explicitZeroPos 8 2 (-1) 1 1 ∈ unimodularZeros 8 2 (-1) 1 := by
  have hw := witness_helper 8 2 (by decide) (Or.inr rfl) (Or.inl rfl)
    ((unimodularCongruence_neg_one_one 8 2).mpr (by decide)) 4 (by decide) 1 (by decide)
  exact ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩

/-- Concrete intended-domain witness for `(ε, δ) = (-1, -1)` at `n = 10`, `k = 4` (`gcd = 2`). -/
theorem witness_neg_one_neg_one :
    unimodularCongruence 10 4 (-1) (-1) ∧
      (unimodularZeros 10 4 (-1) (-1)).ncard = 4 ∧
      explicitZeroNeg 10 4 (-1) (-1) 0 ∈ unimodularZeros 10 4 (-1) (-1) := by
  have hcong : unimodularCongruence 10 4 (-1) (-1) := by
    rw [unimodularCongruence_neg_one_neg_one, Int.modEq_iff_dvd]
    decide
  have hw := witness_helper 10 4 (by decide) (Or.inr rfl) (Or.inr rfl) hcong 4 (by decide) 0
    (by decide)
  exact ⟨hw.1, hw.2.2.1, hw.2.2.2.2⟩

/-- Concrete emptiness witness for `(ε, δ) = (1, 1)` at `n = 4`, `k = 2` (`2 ≢ 1 [MOD 3]`). -/
theorem witness_empty_one_one : unimodularZeros 4 2 1 1 = ∅ := by
  apply unimodularZeros_eq_empty_of_not_congruence (by decide) (Or.inl rfl) (Or.inl rfl)
  rw [unimodularCongruence_one_one]
  decide

end HarmonicTrinomial
