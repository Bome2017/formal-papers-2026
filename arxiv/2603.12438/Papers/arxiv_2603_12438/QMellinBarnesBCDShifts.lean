module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.QMellinBarnes

/-!
# Theta-Product Shift Identities for Classical Types $B_n, C_n, D_n$

This module formalizes the theta-product shift identities (Eqs. (4.23a)–(4.23c)) of Section 4.2
of Taro Kimura, "Determinantal formulas for Sklyanin--Whittaker integrals" (`arXiv:2603.12438v1`),
along with the elementary binomial-square identities needed for the type-$B_n, C_n, D_n$
$q$-Casoratian determinant derivations.

## Main declarations

* `Papers.arxiv_2603_12438.two_mul_cast_choose_two`,
  `Papers.arxiv_2603_12438.cast_choose_two_bcd`,
  `Papers.arxiv_2603_12438.choose_two_int_add_eq`,
  `Papers.arxiv_2603_12438.choose_two_int_sub_eq'`: integer binomial-identity helpers for
  $\binom{a \pm b}{2}$.
* `Papers.arxiv_2603_12438.thetaQ_shift_typeD_prod`: type-$D_n$ elliptic Vandermonde shift
  identity (Eq. (4.23a)).
* `Papers.arxiv_2603_12438.thetaQ_shift_typeB_short`: type-$B_n$ short-root theta shift
  identity (Eq. (4.23b)).
* `Papers.arxiv_2603_12438.thetaQ_shift_typeC_long`: type-$C_n$ long-root theta shift
  identity (Eq. (4.23c)).

## Source correspondence

* `draft.v1.tex` (`arXiv:2603.12438v1`), Section 4.2,
  Eqs. (4.23a)–(4.23c): `thetaQ_shift_typeD_prod`, `thetaQ_shift_typeB_short`,
  `thetaQ_shift_typeC_long`.
-/

public section

namespace Papers.arxiv_2603_12438

open Complex Finset
open scoped BigOperators

private lemma two_mul_ediv_two_int_bcd (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  have h : (2 : ℤ) ∣ k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · exact ⟨(2 * r + 1) * r, by ring⟩
  exact Int.mul_ediv_cancel' h

/-- Integer doubling identity $2 \binom{k}{2} = k(k - 1)$ for $k \in \mathbb{N}$. -/
theorem two_mul_cast_choose_two (k : ℕ) :
    2 * ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  have h1 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  rcases k with _ | k
  · simp
  · have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [hsub]
    exact_mod_cast (show 2 * (k + 1).choose 2 = (k + 1) * k from h1)

/-- Cast identity $\binom{k}{2} = k(k - 1) / 2$ in $\mathbb{Z}$ for $k \in \mathbb{N}$. -/
theorem cast_choose_two_bcd (k : ℕ) :
    ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) / 2 := by
  have h := two_mul_cast_choose_two k
  omega

/-- Binomial addition identity for $\binom{a + b}{2}$ on integers $a, b \in \mathbb{Z}$. -/
theorem choose_two_int_add_eq (a b : ℤ) :
    (a + b) * (a + b - 1) / 2 =
      a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have ha := two_mul_ediv_two_int_bcd a
  have hb := two_mul_ediv_two_int_bcd b
  have hab := two_mul_ediv_two_int_bcd (a + b)
  have hid : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by ring
  linarith

/-- Binomial subtraction identity for $\binom{a - b}{2}$ on integers $a, b \in \mathbb{Z}$. -/
theorem choose_two_int_sub_eq' (a b : ℤ) :
    (a - b) * (a - b - 1) / 2 =
      a * (a - 1) / 2 + b * (b - 1) / 2 - a * b + b := by
  have ha := two_mul_ediv_two_int_bcd a
  have hb := two_mul_ediv_two_int_bcd b
  have hab := two_mul_ediv_two_int_bcd (a - b)
  have hid : (a - b) * (a - b - 1) = a * (a - 1) + b * (b - 1) - 2 * (a * b) + 2 * b := by ring
  linarith

private lemma prod_Ioi_swap_bcd {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Iio i, f j i := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun _ hp ↦ by simpa using hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩) (fun _ _ ↦ rfl)

/-- **Eq. (4.23a)** (repaired $-2(n-1)m_i$ exponent): theta-product shift identity for the
type-$D_n$ elliptic Vandermonde factor. -/
theorem thetaQ_shift_typeD_prod {n : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (a : Fin n → ℂ) (ha₀ : ∀ i : Fin n, a i ≠ 0) (m : Fin n → ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (a i * q ^ m i)⁻¹ *
          thetaQ q ((a i * q ^ m i) / (a j * q ^ m j)) *
          thetaQ q ((a i * q ^ m i) * (a j * q ^ m j))) =
      ellipticVandermondeD q a *
        ∏ i : Fin n,
          ((a i * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((n : ℤ) - 1) * (m i : ℤ))) *
            q ^ (-((2 * ((n : ℤ) - 1)) * ((m i).choose 2 : ℤ)))) := by
  let g : Fin n → ℂ := fun k ↦
    (a k * q ^ ((1 : ℂ) / 2)) ^ (-(2 * (m k : ℤ))) * q ^ (-(2 * ((m k).choose 2 : ℤ)))
  have hpair : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      (a i * q ^ m i)⁻¹ *
          thetaQ q ((a i * q ^ m i) / (a j * q ^ m j)) *
          thetaQ q ((a i * q ^ m i) * (a j * q ^ m j)) =
        ((a i)⁻¹ * thetaQ q (a i / a j) * thetaQ q (a i * a j)) * (g i * g j) := by
    intro i j _
    have hij_div : a i / a j ≠ 0 := div_ne_zero (ha₀ i) (ha₀ j)
    have hij_mul : a i * a j ≠ 0 := mul_ne_zero (ha₀ i) (ha₀ j)
    have harg1 : (a i * q ^ m i) / (a j * q ^ m j) =
        (a i / a j) * q ^ ((m i : ℤ) - (m j : ℤ)) := by
      rw [zpow_sub₀ hq₀, zpow_natCast, zpow_natCast]; field_simp [hq₀, ha₀ j]
    have harg2 : (a i * q ^ m i) * (a j * q ^ m j) =
        (a i * a j) * q ^ ((m i : ℤ) + (m j : ℤ)) := by
      rw [zpow_add₀ hq₀, zpow_natCast, zpow_natCast]; ring
    rw [harg1, harg2, thetaQ_shift hq hq₀ hij_div ((m i : ℤ) - (m j : ℤ)),
      thetaQ_shift hq hq₀ hij_mul ((m i : ℤ) + (m j : ℤ)),
      show -(a i / a j) = (-1 : ℂ) * a i * (a j)⁻¹ by ring,
      show -(a i * a j) = (-1 : ℂ) * a i * a j by ring,
      mul_zpow, mul_zpow, mul_zpow, mul_zpow, _root_.inv_zpow, _root_.zpow_neg (a j), inv_inv]
    have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
    have hneg1_pair : (-1 : ℂ) ^ (-((m i : ℤ) - (m j : ℤ))) *
        (-1 : ℂ) ^ (-((m i : ℤ) + (m j : ℤ))) = 1 := by
      rw [← zpow_add₀ hneg1, show -((m i : ℤ) - (m j : ℤ)) + -((m i : ℤ) + (m j : ℤ)) =
        2 * (-(m i : ℤ)) by ring, _root_.zpow_mul]
      norm_num
    have hai_pair : (a i) ^ (-((m i : ℤ) - (m j : ℤ))) *
        (a i) ^ (-((m i : ℤ) + (m j : ℤ))) = (a i) ^ (-(2 * (m i : ℤ))) := by
      rw [← zpow_add₀ (ha₀ i)]; congr 1; ring
    have haj_pair : (a j) ^ ((m i : ℤ) - (m j : ℤ)) * (a j) ^ (-((m i : ℤ) + (m j : ℤ))) =
        (a j) ^ (-(2 * (m j : ℤ))) := by
      rw [← zpow_add₀ (ha₀ j)]; congr 1; ring
    have hq_pair : (q ^ m i)⁻¹ *
        (q ^ (-(((m i : ℤ) - (m j : ℤ)) * ((m i : ℤ) - (m j : ℤ) - 1) / 2)) *
          q ^ (-(((m i : ℤ) + (m j : ℤ)) * ((m i : ℤ) + (m j : ℤ) - 1) / 2))) =
        q ^ (-(m i : ℤ)) * q ^ (-(m j : ℤ)) *
          q ^ (-(2 * ((m i).choose 2 : ℤ))) * q ^ (-(2 * ((m j).choose 2 : ℤ))) := by
      rw [← zpow_natCast q (m i), ← _root_.zpow_neg, ← zpow_add₀ hq₀, ← zpow_add₀ hq₀,
        ← zpow_add₀ hq₀, ← zpow_add₀ hq₀, ← zpow_add₀ hq₀]
      congr 1
      rw [choose_two_int_sub_eq', choose_two_int_add_eq,
        ← cast_choose_two_bcd (m i), ← cast_choose_two_bcd (m j)]
      ring
    have hhalf_q : ∀ k : Fin n,
        (a k * q ^ ((1 : ℂ) / 2)) ^ (-(2 * (m k : ℤ))) =
          (a k) ^ (-(2 * (m k : ℤ))) * q ^ (-(m k : ℤ)) := fun k ↦ by
      rw [mul_zpow, cpow_zpow_eq q hq₀, ← Complex.cpow_intCast q (-(m k : ℤ))]
      congr 2; push_cast; ring
    dsimp only [g]
    rw [hhalf_q i, hhalf_q j, mul_inv (a i) (q ^ m i)]
    calc _ = ((a i)⁻¹ * thetaQ q (a i / a j) * thetaQ q (a i * a j)) *
          ((-1 : ℂ) ^ (-((m i : ℤ) - (m j : ℤ))) *
            (-1 : ℂ) ^ (-((m i : ℤ) + (m j : ℤ)))) *
          ((a i) ^ (-((m i : ℤ) - (m j : ℤ))) * (a i) ^ (-((m i : ℤ) + (m j : ℤ)))) *
          ((a j) ^ ((m i : ℤ) - (m j : ℤ)) * (a j) ^ (-((m i : ℤ) + (m j : ℤ)))) *
          ((q ^ m i)⁻¹ *
            (q ^ (-(((m i : ℤ) - (m j : ℤ)) * ((m i : ℤ) - (m j : ℤ) - 1) / 2)) *
              q ^ (-(((m i : ℤ) + (m j : ℤ)) * ((m i : ℤ) + (m j : ℤ) - 1) / 2)))) := by ring
      _ = _ := by rw [hneg1_pair, mul_one, hai_pair, haj_pair, hq_pair]; ring
  simp_rw [Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (hpair i))]
  have hsplit_outer :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((a i)⁻¹ * thetaQ q (a i / a j) * thetaQ q (a i * a j)) * (g i * g j)) =
      ellipticVandermondeD q a *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g j) := by
    rw [ellipticVandermondeD_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hsplit_outer]
  congr 1
  rw [prod_Ioi_swap_bcd (fun _ j ↦ g j), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
  have hunion : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact (ne_comm.trans ne_iff_lt_or_gt).symm
  rw [← Finset.prod_union hdisj, hunion, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Fin.elim0 i
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    dsimp only [g]
    rw [mul_pow, ← zpow_natCast (_ ^ _) (n - 1), ← zpow_natCast (q ^ _) (n - 1),
      ← _root_.zpow_mul, ← _root_.zpow_mul]
    congr 1 <;> congr 1 <;> (rw [Nat.cast_sub hn1, Nat.cast_one]; ring)

/-- **Eq. (4.23b)**: theta-product shift identity for the type-$B_n$ short-root factor. -/
theorem thetaQ_shift_typeB_short {q a : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (ha₀ : a ≠ 0) (m : ℕ)
    (hbranch_half :
      (a * q ^ m) ^ (-(1 / 2 : ℂ)) =
        a ^ (-(1 / 2 : ℂ)) * (q ^ ((1 : ℂ) / 2)) ^ (-(m : ℤ))) :
    (a * q ^ m) ^ (-(1 / 2 : ℂ)) * thetaQ q (a * q ^ m) =
      (-1 : ℂ) ^ m * (a * q ^ ((1 : ℂ) / 2)) ^ (-(m : ℤ)) *
        q ^ (-(((m.choose 2 : ℕ) : ℤ))) * (a ^ (-(1 / 2 : ℂ)) * thetaQ q a) := by
  have hcho2 : ((m : ℤ) * ((m : ℤ) - 1) / 2) = ((m.choose 2 : ℕ) : ℤ) :=
    (cast_choose_two_bcd m).symm
  rw [hbranch_half, ← zpow_natCast q m, thetaQ_shift hq hq₀ ha₀ (m : ℤ), hcho2,
    show -a = (-1 : ℂ) * a by ring, mul_zpow, mul_zpow]
  have hneg1_eq : (-1 : ℂ) ^ (-(m : ℤ)) = (-1 : ℂ) ^ m := by
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hneg1_eq]; ring

/-- **Eq. (4.23c)**: theta-product shift identity for the type-$C_n$ long-root factor. -/
theorem thetaQ_shift_typeC_long {q a : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (ha₀ : a ≠ 0) (m : ℕ) :
    (a * q ^ m)⁻¹ * thetaQ q ((a * q ^ m) ^ 2) =
      (a * q ^ ((1 : ℂ) / 2)) ^ (-(4 * (m : ℤ))) *
        q ^ (-(4 * ((m.choose 2 : ℕ) : ℤ))) * (a⁻¹ * thetaQ q (a ^ 2)) := by
  have ha2₀ : a ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have harg : (a * q ^ m) ^ 2 = a ^ 2 * q ^ (2 * (m : ℤ)) := by
    rw [mul_pow, ← pow_mul, mul_comm m 2, ← zpow_natCast q (2 * m)]; push_cast; rfl
  have hq_half4 : (q ^ ((1 : ℂ) / 2)) ^ (-(4 * (m : ℤ))) = q ^ (-(2 * (m : ℤ))) := by
    rw [cpow_zpow_eq q hq₀, ← Complex.cpow_intCast q]
    congr 1; push_cast; ring
  have hcho2 : ((2 * (m : ℤ)) * (2 * (m : ℤ) - 1) / 2) =
      4 * ((m.choose 2 : ℕ) : ℤ) + (m : ℤ) := by
    have h1 := two_mul_cast_choose_two m
    have h2 : (2 * (m : ℤ)) * (2 * (m : ℤ) - 1) =
        2 * (4 * ((m.choose 2 : ℕ) : ℤ) + (m : ℤ)) := by linear_combination -4 * h1
    rw [h2, Int.mul_ediv_cancel_left _ (by decide)]
  rw [harg, thetaQ_shift hq hq₀ ha2₀ (2 * (m : ℤ)), hcho2,
    show -(a ^ 2) = (-1 : ℂ) * a ^ (2 : ℤ) by simp, mul_zpow,
    show (-1 : ℂ) ^ (-(2 * (m : ℤ))) = (1 : ℂ) by
      rw [show -(2 * (m : ℤ)) = 2 * (-(m : ℤ)) by ring, _root_.zpow_mul]; norm_num,
    one_mul, ← _root_.zpow_mul, mul_zpow, hq_half4, mul_inv (a) (q ^ m),
    ← _root_.zpow_neg_one a, ← zpow_natCast q m, ← _root_.zpow_neg q (m : ℤ)]
  have ha_comb : a ^ (-1 : ℤ) * a ^ ((2 : ℤ) * -(2 * (m : ℤ))) =
      a ^ (-(4 * (m : ℤ))) * a ^ (-1 : ℤ) := by
    rw [← zpow_add₀ ha₀, ← zpow_add₀ ha₀]; congr 1; ring
  have hq_comb : q ^ (-(m : ℤ)) * q ^ (-(4 * ((m.choose 2 : ℕ) : ℤ) + (m : ℤ))) =
      q ^ (-(2 * (m : ℤ))) * q ^ (-(4 * ((m.choose 2 : ℕ) : ℤ))) := by
    rw [← zpow_add₀ hq₀, ← zpow_add₀ hq₀]; congr 1; ring
  calc _ = (a ^ (-1 : ℤ) * a ^ ((2 : ℤ) * -(2 * (m : ℤ)))) *
        (q ^ (-(m : ℤ)) * q ^ (-(4 * ((m.choose 2 : ℕ) : ℤ) + (m : ℤ)))) *
        thetaQ q (a ^ 2) := by ring
    _ = _ := by rw [ha_comb, hq_comb]; ring

end Papers.arxiv_2603_12438
