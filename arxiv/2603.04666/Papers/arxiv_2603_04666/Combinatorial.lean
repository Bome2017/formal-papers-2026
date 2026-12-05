module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Timothy Huber, James
   McLaughlin, Dongxi Ye, "The $p$-Dissection of a Product of Quintuple Products",
   arXiv:2603.04666, https://arxiv.org/abs/2603.04666, DOI:
   https://doi.org/10.1007/s40993-026-00794-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04666.Case5Mod12
public import Papers.arxiv_2603_04666.CombinatorialP13

import PaperLib.NumberTheory.QSeries.Winquist

/-!
# Headline Vanishing Theorem, $p = 17$ Combinatorial Application, and Concluding Remarks

Main vanishing theorem (`\label{thm:MainVanishing}`), the $p = 17$, $b = 2$ combinatorial dissection
and tri-partition application (`\label{p17ex}`, `\eqref{p-17partitionseq1}`,
`\eqref{p-17partitionseq2}`), low-degree triple-product checks (`\label{sec:conclusions}`), and
joint intended-domain non-vacuity witnesses for `arXiv:2603.04666v1` (*The $p$-Dissection of a
Product of Quintuple Products* by Taylor Daniels, Timothy Huber, James McLaughlin, and Dongxi Ye).
-/

public section

namespace Papers.arxiv_2603_04666

open scoped LaurentSeries PowerSeries
open HahnSeries (single)
open LaurentSeries (thetaBracket quintupleSeries dissect dissectComponent winquistSeries)
open QSeries (quintupleProd winquistProd HasAbsLaurentSum hasAbsLaurentSum_single
  hasAbsLaurentSum_add hasAbsLaurentSum_sub hasAbsLaurentSum_mul hasAbsLaurentSum_quintupleSeries
  hasAbsLaurentSum_winquistSeries)

/-! ### Part 1: Main Vanishing Theorem ($p \equiv 1 \pmod 4$) -/

private lemma three_dvd_either_of_mod_twelve_one {p : ℕ} (hp12 : p % 12 = 1) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) : (3 : ℤ) ∣ m ∨ (3 : ℤ) ∣ n := by
  by_contra hnot
  have h1 : m ^ 2 % 3 = 1 := by
    have : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with hm | hm <;>
      [rw [sq, Int.mul_emod, hm]; rw [sq, Int.mul_emod, hm]] <;> norm_num
  have h2 : n ^ 2 % 3 = 1 := by
    have : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with hn | hn <;>
      [rw [sq, Int.mul_emod, hn]; rw [sq, Int.mul_emod, hn]] <;> norm_num
  have hp3 : (p : ℤ) % 3 = 1 := by omega
  rw [hmn, Int.add_emod, h1, h2] at hp3; norm_num at hp3

/-- Vanishing progressions for $p \equiv 1 \pmod{12}$ without fixing which of $m, n$ is divisible
by $3$. -/
theorem coeffA_vanishing_one_mod_twelve (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1)
    {m n w : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hw : 2 * w ≡ m + n [ZMOD (p : ℕ)]) (b t : ℤ) :
    coeffA p m n b ((p : ℤ) * t + b * w) = 0 ∧
      coeffA p m n b ((p : ℤ) * t + b * (w - 3 * b)) = 0 := by
  rcases three_dvd_either_of_mod_twelve_one hp12 hmn with hm3 | hn3
  · rw [coeffA_comm p m n b _, coeffA_comm p m n b _]
    exact coeffA_eq_zero_one_mod_twelve p hp hp12 (by linarith) hm3
      (by simpa [add_comm] using hw) t
  · exact coeffA_eq_zero_one_mod_twelve p hp hp12 hmn hn3 hw t

/-- Combined vanishing theorem across both prime residue classes $p \equiv 1 \pmod{12}$ and
$p \equiv 5 \pmod{12}$ for any prime $p$ with $p = m^2 + n^2$ and
$2 w \equiv m + n \pmod p$. -/
theorem main_vanishing (p : ℕ+) (hp : (p : ℕ).Prime)
    {m n w : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hw : 2 * w ≡ m + n [ZMOD (p : ℕ)]) (b : ℤ) :
    ((p : ℕ) % 12 = 1 → ∀ t : ℤ,
      coeffA p m n b ((p : ℤ) * t + b * w) = 0 ∧
        coeffA p m n b ((p : ℤ) * t + b * (w - 3 * b)) = 0) ∧
    ((p : ℕ) % 12 = 5 → ∀ {mBar nBar : ℤ},
      m * mBar ≡ 1 [ZMOD (p : ℕ)] → n * nBar ≡ 1 [ZMOD (p : ℕ)] → ∀ t : ℤ,
        coeffA p m n b ((p : ℤ) * t + b * w * (1 - 3 * b * mBar)) = 0 ∧
          coeffA p m n b ((p : ℤ) * t + b * w * (1 - 3 * b * nBar)) = 0) :=
  ⟨fun hp12 t ↦ coeffA_vanishing_one_mod_twelve p hp hp12 hmn hw b t,
   fun hp12 _ _ hmBar hnBar t ↦
     coeffA_vanishing_five_mod_twelve p hp hp12 hmn hmBar hnBar hw b t⟩

private lemma mod_twelve_of_prime_mod_four {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    p % 12 = 1 ∨ p % 12 = 5 := by
  rcases (by omega : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 9) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; have h3 : 3 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h1 | h1 <;> omega

/-- Existence form of the main vanishing theorem for any prime $p \equiv 1 \pmod 4$,
$p = m^2 + n^2$, and $2 w \equiv m + n \pmod p$ (`\label{thm:MainVanishing}`). -/
theorem main_vanishing_of_prime_mod_four (p : ℕ+) (hp : (p : ℕ).Prime) (hp4 : (p : ℕ) % 4 = 1)
    {m n w : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hw : 2 * w ≡ m + n [ZMOD (p : ℕ)]) (b : ℤ) :
    ((p : ℕ) % 12 = 1 ∧ ∀ t : ℤ,
      coeffA p m n b ((p : ℤ) * t + b * w) = 0 ∧
        coeffA p m n b ((p : ℤ) * t + b * (w - 3 * b)) = 0) ∨
    ((p : ℕ) % 12 = 5 ∧ ∃ mBar nBar : ℤ,
      m * mBar ≡ 1 [ZMOD (p : ℕ)] ∧ n * nBar ≡ 1 [ZMOD (p : ℕ)] ∧ ∀ t : ℤ,
        coeffA p m n b ((p : ℤ) * t + b * w * (1 - 3 * b * mBar)) = 0 ∧
          coeffA p m n b ((p : ℤ) * t + b * w * (1 - 3 * b * nBar)) = 0) := by
  rcases mod_twelve_of_prime_mod_four hp hp4 with hp12 | hp12
  · exact Or.inl ⟨hp12, (main_vanishing p hp hmn hw b).1 hp12⟩
  · have hpZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨mBar, hm_a, hm_b⟩ :=
      (hpZ.coprime_iff_not_dvd.mpr (not_dvd_left_of_sq_add_sq_eq_prime hp hmn)).symm
    obtain ⟨nBar, hn_a, hn_b⟩ :=
      (hpZ.coprime_iff_not_dvd.mpr (not_dvd_right_of_sq_add_sq_eq_prime hp hmn)).symm
    have hmBar : m * mBar ≡ 1 [ZMOD (p : ℕ)] :=
      Int.modEq_iff_dvd.mpr ⟨hm_a, by linear_combination -hm_b⟩
    have hnBar : n * nBar ≡ 1 [ZMOD (p : ℕ)] :=
      Int.modEq_iff_dvd.mpr ⟨hn_a, by linear_combination -hn_b⟩
    exact Or.inr ⟨hp12, mBar, nBar, hmBar, hnBar,
      (main_vanishing p hp hmn hw b).2 hp12 hmBar hnBar⟩

/-! ### Part 2: Winquist Reflection Symmetries and the $p = 17$, $b = 2$ Combinatorial Example -/

private lemma winquistSeries_refl_left (u v : ℤ) (P : ℕ+) :
    winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) ((P : ℤ) - u) v P =
      winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v P := by
  refine QSeries.eq_of_hasAbsLaurentSum_complex (h := fun q ↦
      winquistProd (-q ^ ((P : ℤ) - u)) (-q ^ v) (q ^ (P : ℕ)))
    (fun q hq0 hq ↦ by
      simpa using hasAbsLaurentSum_winquistSeries hq (norm_pos_iff.mp hq0) (-1 : ℤˣ) (-1 : ℤˣ)
        ((P : ℤ) - u) v P)
    fun q hq0 hq ↦ ?_
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqp : ‖q ^ (P : ℕ)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq P.ne_zero
  have hqp_ne : q ^ (P : ℕ) ≠ 0 := pow_ne_zero _ hq_ne
  have ha_ne : -q ^ u ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero _ hq_ne)
  have hb_ne : -q ^ v ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero _ hq_ne)
  have hdiv : -q ^ ((P : ℤ) - u) = q ^ (P : ℕ) / (-q ^ u) := by
    rw [div_neg, zpow_sub₀ hq_ne, zpow_natCast]
  have hL := hasAbsLaurentSum_winquistSeries hq hq_ne (-1 : ℤˣ) (-1 : ℤˣ) u v P
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hL
  convert hL using 1
  rw [hdiv, QSeries.winquistProd_def, QSeries.winquistProd_def, QSeries.thetaBracket_div hqp_ne,
    show q ^ (P : ℕ) / (-q ^ u) * (-q ^ v) = q ^ (P : ℕ) * (-q ^ v / (-q ^ u)) by ring,
    QSeries.thetaBracket_mul_base hqp hqp_ne (div_ne_zero hb_ne ha_ne),
    show -q ^ v / -q ^ u = (-q ^ u / -q ^ v)⁻¹ by rw [inv_div],
    QSeries.thetaBracket_inv hqp hqp_ne (div_ne_zero ha_ne hb_ne),
    show q ^ (P : ℕ) / (-q ^ u) / (-q ^ v) = q ^ (P : ℕ) / ((-q ^ u) * (-q ^ v)) by ring,
    QSeries.thetaBracket_div hqp_ne]
  field_simp [ha_ne, hb_ne]

private lemma winquistSeries_refl_right (u v : ℤ) (P : ℕ+) :
    winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u ((P : ℤ) - v) P =
      single (2 * v - (P : ℤ)) 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v P := by
  have hsw1 := LaurentSeries.winquistSeries_swap (-1 : ℤˣ) (-1 : ℤˣ) u ((P : ℤ) - v) P
  have hsw2 := LaurentSeries.winquistSeries_swap (-1 : ℤˣ) (-1 : ℤˣ) u v P
  have hm : ((-1 : ℤˣ) * (-1 : ℤˣ)⁻¹ : ℤˣ) = 1 := by decide
  rw [hm, Units.val_one, show -single (v - u) (1 : ℤ) = single (v - u) (-1 : ℤ) by
    rw [← HahnSeries.single_neg]] at hsw2
  rw [hm, Units.val_one, show -single (((P : ℤ) - v) - u) (1 : ℤ) =
    single ((P : ℤ) - v - u) (-1 : ℤ) by rw [← HahnSeries.single_neg]] at hsw1
  have hinv := congrArg (fun X ↦ single (u - ((P : ℤ) - v)) (-1 : ℤ) * X) hsw1
  rw [← mul_assoc, HahnSeries.single_mul_single, mul_neg, neg_one_mul, neg_neg,
    show u - ((P : ℤ) - v) + ((P : ℤ) - v - u) = 0 by ring, HahnSeries.single_zero_one,
    one_mul] at hinv
  rw [← hinv, winquistSeries_refl_left, hsw2, ← mul_assoc, HahnSeries.single_mul_single,
    mul_neg, neg_one_mul, neg_neg, show u - ((P : ℤ) - v) + (v - u) = 2 * v - (P : ℤ) by ring]

private lemma p17_summand_eval (k : ℤ) :
    single (paramChiStar ((17 : ℕ+) : ℕ) 4 1 2 (paramS ((17 : ℕ+) : ℕ) 4 10) k) (1 : ℤ) *
        winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (paramBeta ((17 : ℕ+) : ℕ) 4 1 k / 3)
          ((paramAlpha ((17 : ℕ+) : ℕ) 4 1 2 k -
            4 * paramS ((17 : ℕ+) : ℕ) 4 10 * (((17 : ℕ+) : ℕ) : ℤ) ^ 2) / 3)
          ((17 : ℕ+) ^ 2) =
      let u0 := 17 * k + 153; let v0 := 68 * k - 2533
      let e0 := 24 * k + 17 * (k * (3 * k - 1) / 2) + 17 * (2034 - 108 * k)
      let t1 := u0 / 289; let u := u0 % 289; let t2 := v0 / 289; let v := v0 % 289
      let e := e0 - (3 * t1 * u + 867 * (t1 * (t1 - 1) / 2)) -
        (3 * t2 * v + 867 * (t2 * (t2 - 1) / 2) + 289 * t2)
      single e 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v 289 := by
  dsimp only
  have hs : paramS ((17 : ℕ+) : ℕ) 4 10 = 7 := by rw [paramS_def]; decide
  have h17N : ((17 : ℕ+) : ℕ) = 17 := rfl
  have h289Z : ((289 : ℕ+) : ℤ) = 289 := rfl
  have hu_eq : paramBeta ((17 : ℕ+) : ℕ) 4 1 k / 3 = 17 * k + 153 := by
    rw [paramBeta_def, h17N]; omega
  have hv_eq : (paramAlpha ((17 : ℕ+) : ℕ) 4 1 2 k -
      4 * 7 * (((17 : ℕ+) : ℕ) : ℤ) ^ 2) / 3 = 68 * k - 2533 := by
    rw [paramAlpha_def, h17N]; omega
  have hu0 : paramBeta ((17 : ℕ+) : ℕ) 4 1 k / 3 =
      (17 * k + 153) % 289 + ((17 * k + 153) / 289) * ((289 : ℕ+) : ℤ) := by
    have hd := Int.emod_add_mul_ediv (17 * k + 153) 289
    rw [hu_eq, h289Z]; linarith
  have hv0 : (paramAlpha ((17 : ℕ+) : ℕ) 4 1 2 k -
      4 * 7 * (((17 : ℕ+) : ℕ) : ℤ) ^ 2) / 3 =
      (68 * k - 2533) % 289 + ((68 * k - 2533) / 289) * ((289 : ℕ+) : ℤ) := by
    have hd := Int.emod_add_mul_ediv (68 * k - 2533) 289
    rw [hv_eq, h289Z]; linarith
  have he0 : paramChiStar ((17 : ℕ+) : ℕ) 4 1 2 7 k =
      24 * k + 17 * (k * (3 * k - 1) / 2) + 17 * (2034 - 108 * k) := by
    rw [paramChiStar_def, paramGamma_def, h17N]; norm_num; omega
  have h1 : (-((-1 : ℤˣ) ^ 3)) ^ (-((17 * k + 153) / 289)) = (1 : ℤˣ) := by
    rw [show -((-1 : ℤˣ) ^ 3) = 1 by decide, one_zpow]
  have h2 : (-((-1 : ℤˣ) ^ 3)) ^ (-((68 * k - 2533) / 289)) = (1 : ℤˣ) := by
    rw [show -((-1 : ℤˣ) ^ 3) = 1 by decide, one_zpow]
  rw [hs, he0, hu0, hv0, show (17 : ℕ+) ^ 2 = 289 by decide,
    LaurentSeries.winquistSeries_shift_left, LaurentSeries.winquistSeries_shift_right,
    h1, h2, Units.val_one, ← mul_assoc, ← mul_assoc,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one]
  congr 2; rw [h289Z]; ring

private lemma p17_swap_refl {e u v : ℤ} :
    single e 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v 289 =
      -(single (e + u - v) 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) v u 289) := by
  have hm : ((-1 : ℤˣ) * (-1 : ℤˣ)⁻¹ : ℤˣ) = 1 := by decide
  rw [LaurentSeries.winquistSeries_swap (-1 : ℤˣ) (-1 : ℤˣ) v u 289, hm, Units.val_one,
    show -single (u - v) (1 : ℤ) = -(single (u - v) 1) from rfl, neg_mul, mul_neg,
    ← mul_assoc, HahnSeries.single_mul_single, mul_one, ← add_sub_assoc]

private lemma p17_refl_both {e u v : ℤ} :
    single e 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v 289 =
      single (e + 289 - 2 * v) 1 *
        winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (289 - u) (289 - v) 289 := by
  have hr := congrArg (fun X ↦ single (e + 289 - 2 * v) 1 * X)
    (winquistSeries_refl_right u v 289)
  rw [← mul_assoc, HahnSeries.single_mul_single, mul_one,
    show ((289 : ℕ+) : ℤ) = 289 from rfl,
    show e + 289 - 2 * v + (2 * v - 289) = e by ring] at hr
  rw [← hr, ← winquistSeries_refl_left u (289 - v) 289, show ((289 : ℕ+) : ℤ) = 289 from rfl]

/-- Explicit 17-term Winquist dissection of `quintuplePairSeries 17 4 1 2` in `ℤ⸨X⸩`. -/
theorem quintuplePairSeries_p17_dissect : quintuplePairSeries 17 4 1 2 =
    winquistSeries (-1) (-1) 136 68 289 -
      single 1 1 * winquistSeries (-1) (-1) 119 51 289 -
      single 2 1 * winquistSeries (-1) (-1) 119 34 289 +
      single 3 1 * winquistSeries (-1) (-1) 119 68 289 +
      single 21 1 * winquistSeries (-1) (-1) 85 17 289 -
      single 73 1 * winquistSeries (-1) (-1) 34 0 289 +
      single 23 1 * winquistSeries (-1) (-1) 85 85 289 -
      single 24 1 * winquistSeries (-1) (-1) 136 119 289 -
      single 8 1 * winquistSeries (-1) (-1) 102 34 289 -
      single 43 1 * winquistSeries (-1) (-1) 51 51 289 +
      single 10 1 * winquistSeries (-1) (-1) 136 0 289 +
      single 28 1 * winquistSeries (-1) (-1) 68 51 289 -
      single 12 1 * winquistSeries (-1) (-1) 102 17 289 -
      single 13 1 * winquistSeries (-1) (-1) 136 102 289 +
      single 14 1 * winquistSeries (-1) (-1) 102 85 289 -
      single 66 1 * winquistSeries (-1) (-1) 34 17 289 +
      single 33 1 * winquistSeries (-1) (-1) 68 17 289 := by
  rw [quintuplePairSeries_dissect_five_mod_twelve_pos 17 (by decide) (by decide) (m := 4) (n := 1)
    (μ := 10) (by decide) (by decide) (by decide) 2,
    show Finset.range ((17 : ℕ+) : ℕ) = Finset.range 17 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, p17_summand_eval]
  norm_num only
  have hL (e u v : ℤ) : single e (1 : ℤ) * winquistSeries (-1) (-1) u v 289 =
      single e 1 * winquistSeries (-1) (-1) (289 - u) v 289 := by
    rw [← winquistSeries_refl_left u v 289, show ((289 : ℕ+) : ℤ) = 289 from rfl]
  have hSL (e u v : ℤ) : single e (1 : ℤ) * winquistSeries (-1) (-1) u v 289 =
      -(single (e + (289 - u) - v) 1 * winquistSeries (-1) (-1) v (289 - u) 289) := by
    rw [hL, p17_swap_refl]
  have hSLL (e u v : ℤ) : single e (1 : ℤ) * winquistSeries (-1) (-1) u v 289 =
      -(single (e + (289 - u) - v) 1 * winquistSeries (-1) (-1) (289 - v) (289 - u) 289) := by
    rw [hSL, ← winquistSeries_refl_left v (289 - u) 289, show ((289 : ℕ+) : ℤ) = 289 from rfl]
  have hSR (e u v : ℤ) : single e (1 : ℤ) * winquistSeries (-1) (-1) u v 289 =
      -(single (e + u - v) 1 * winquistSeries (-1) (-1) (289 - v) u 289) := by
    rw [p17_swap_refl, hL]
  rw [hL 0 153 68, hSL 41 170 136, p17_refl_both (e := 133) (u := 187) (v := 204),
    p17_refl_both (e := 276) (u := 204) (v := 272), hL 28 221 51, hSL 69 238 119,
    hSLL 161 255 187, hSLL 304 272 255, p17_swap_refl (e := 107) (u := 0) (v := 34),
    p17_swap_refl (e := 97) (u := 17) (v := 102), hSR 138 34 170, hSR 230 51 238,
    hSR 64 102 153, p17_refl_both (e := 156) (u := 119) (v := 221)]
  norm_num only
  rw [hL 3 170 68]
  norm_num [HahnSeries.single_zero_one]; ring

/-- Analytic 17-term Winquist dissection of $Q(q^2, q^{17}) Q(q^8, q^{17})$ over `ℂ`. -/
theorem quintupleProd_p17_dissect {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    quintupleProd (q ^ 2) (q ^ 17) * quintupleProd (q ^ 8) (q ^ 17) =
      winquistProd (-q ^ 136) (-q ^ 68) (q ^ 289) -
        q * winquistProd (-q ^ 119) (-q ^ 51) (q ^ 289) -
        q ^ 2 * winquistProd (-q ^ 119) (-q ^ 34) (q ^ 289) +
        q ^ 3 * winquistProd (-q ^ 119) (-q ^ 68) (q ^ 289) +
        q ^ 21 * winquistProd (-q ^ 85) (-q ^ 17) (q ^ 289) -
        q ^ 73 * winquistProd (-q ^ 34) (-1) (q ^ 289) +
        q ^ 23 * winquistProd (-q ^ 85) (-q ^ 85) (q ^ 289) -
        q ^ 24 * winquistProd (-q ^ 136) (-q ^ 119) (q ^ 289) -
        q ^ 8 * winquistProd (-q ^ 102) (-q ^ 34) (q ^ 289) -
        q ^ 43 * winquistProd (-q ^ 51) (-q ^ 51) (q ^ 289) +
        q ^ 10 * winquistProd (-q ^ 136) (-1) (q ^ 289) +
        q ^ 28 * winquistProd (-q ^ 68) (-q ^ 51) (q ^ 289) -
        q ^ 12 * winquistProd (-q ^ 102) (-q ^ 17) (q ^ 289) -
        q ^ 13 * winquistProd (-q ^ 136) (-q ^ 102) (q ^ 289) +
        q ^ 14 * winquistProd (-q ^ 102) (-q ^ 85) (q ^ 289) -
        q ^ 66 * winquistProd (-q ^ 34) (-q ^ 17) (q ^ 289) +
        q ^ 33 * winquistProd (-q ^ 68) (-q ^ 17) (q ^ 289) := by
  have hL := hasAbsLaurentSum_quintuplePairSeries hq hq0 17 4 1 2
  rw [show (2 : ℤ) * 4 = ((8 : ℕ) : ℤ) by decide,
    show (2 : ℤ) * 1 = ((2 : ℕ) : ℤ) by decide, zpow_natCast, zpow_natCast,
    show ((17 : ℕ+) : ℕ) = 17 from rfl, mul_comm (quintupleProd (q ^ 8) _),
    quintuplePairSeries_p17_dissect] at hL
  have hW (a b : ℕ) : HasAbsLaurentSum (winquistSeries (-1) (-1) (a : ℤ) (b : ℤ) 289) q
      (winquistProd (-q ^ a) (-q ^ b) (q ^ 289)) := by
    simpa [Int.cast_neg, Int.cast_one, neg_one_mul, zpow_natCast] using
      hasAbsLaurentSum_winquistSeries hq hq0 (-1 : ℤˣ) (-1 : ℤˣ) a b 289
  have hT (e a b : ℕ) : HasAbsLaurentSum
      (single (e : ℤ) 1 * winquistSeries (-1) (-1) (a : ℤ) (b : ℤ) 289) q
      (q ^ e * winquistProd (-q ^ a) (-q ^ b) (q ^ 289)) := by
    simpa [zpow_natCast] using hasAbsLaurentSum_mul hq0
      (by simpa [zpow_natCast] using hasAbsLaurentSum_single (e : ℤ) 1 q) (hW a b)
  have hsum := hasAbsLaurentSum_add (hasAbsLaurentSum_sub (hasAbsLaurentSum_add
    (hasAbsLaurentSum_sub (hasAbsLaurentSum_sub (hasAbsLaurentSum_add (hasAbsLaurentSum_add
      (hasAbsLaurentSum_sub (hasAbsLaurentSum_sub (hasAbsLaurentSum_sub (hasAbsLaurentSum_add
        (hasAbsLaurentSum_sub (hasAbsLaurentSum_add (hasAbsLaurentSum_add (hasAbsLaurentSum_sub
          (hasAbsLaurentSum_sub (hW 136 68) (hT 1 119 51)) (hT 2 119 34)) (hT 3 119 68))
          (hT 21 85 17)) (hT 73 34 0)) (hT 23 85 85)) (hT 24 136 119)) (hT 8 102 34))
        (hT 43 51 51)) (hT 10 136 0)) (hT 28 68 51)) (hT 12 102 17)) (hT 13 136 102))
      (hT 14 102 85)) (hT 66 34 17)) (hT 33 68 17)
  exact hL.2.unique (by
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one] using hsum.2)

/-- Allowed part set $A$ for the $p = 17$, $b = 2$ quintuple quotient. -/
@[expose] def partSetA17 (m : ℕ) : Prop :=
  0 < m ∧ m % 34 ∈ ([1, 2, 8, 9, 13, 15, 19, 21, 25, 26, 32, 33] : List ℕ)
instance instDecidablePredPartSetA17 : DecidablePred partSetA17 :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∈ _))
theorem partSetA17_iff_modEq (m : ℕ) : partSetA17 m ↔ 0 < m ∧
    ((m : ℤ) ≡ 1 [ZMOD 34] ∨ (m : ℤ) ≡ -1 [ZMOD 34] ∨ (m : ℤ) ≡ 2 [ZMOD 34] ∨
      (m : ℤ) ≡ -2 [ZMOD 34] ∨ (m : ℤ) ≡ 8 [ZMOD 34] ∨ (m : ℤ) ≡ -8 [ZMOD 34] ∨
      (m : ℤ) ≡ 9 [ZMOD 34] ∨ (m : ℤ) ≡ -9 [ZMOD 34] ∨ (m : ℤ) ≡ 13 [ZMOD 34] ∨
      (m : ℤ) ≡ -13 [ZMOD 34] ∨ (m : ℤ) ≡ 15 [ZMOD 34] ∨ (m : ℤ) ≡ -15 [ZMOD 34]) := by
  unfold partSetA17; simp only [Int.ModEq, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Distinct-part factor set $B$ for $p_{17, 2}(k)$. -/
@[expose] def partSetB17 (m : ℕ) : Prop :=
  0 < m ∧ m % 17 ∈ ([2, 7, 10, 15] : List ℕ)
instance instDecidablePredPartSetB17 : DecidablePred partSetB17 :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∈ _))
theorem partSetB17_iff_modEq (m : ℕ) : partSetB17 m ↔ 0 < m ∧
    ((m : ℤ) ≡ 2 [ZMOD 17] ∨ (m : ℤ) ≡ -2 [ZMOD 17] ∨ (m : ℤ) ≡ 7 [ZMOD 17] ∨
      (m : ℤ) ≡ -7 [ZMOD 17]) := by
  unfold partSetB17; simp only [Int.ModEq, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- First restricted-part factor set $C$ for $p_{17, 2}(k)$. -/
@[expose] def partSetC17 (m : ℕ) : Prop :=
  0 < m ∧ m % 17 ∉ ([0, 5, 12] : List ℕ)
instance instDecidablePredPartSetC17 : DecidablePred partSetC17 :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∉ _))
theorem partSetC17_iff_modEq (m : ℕ) : partSetC17 m ↔ 0 < m ∧
    (m : ℤ) % 17 ≠ 0 ∧ ¬ ((m : ℤ) ≡ 5 [ZMOD 17]) ∧ ¬ ((m : ℤ) ≡ -5 [ZMOD 17]) := by
  unfold partSetC17; simp only [Int.ModEq, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Second restricted-part factor set $D$ for $p_{17, 2}(k)$. -/
@[expose] def partSetD17 (m : ℕ) : Prop :=
  0 < m ∧ m % 17 ∉ ([0, 8, 9] : List ℕ)
instance instDecidablePredPartSetD17 : DecidablePred partSetD17 :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∉ _))
theorem partSetD17_iff_modEq (m : ℕ) : partSetD17 m ↔ 0 < m ∧
    (m : ℤ) % 17 ≠ 0 ∧ ¬ ((m : ℤ) ≡ 8 [ZMOD 17]) ∧ ¬ ((m : ℤ) ≡ -8 [ZMOD 17]) := by
  unfold partSetD17; simp only [Int.ModEq, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Formal generating-series identity equating `quintupleQuotientSeries 17 4 1 2` with the signed
distinct-partition series on `partSetA17`. -/
theorem quintupleQuotientSeries_p17_eq_distinctSigned : quintupleQuotientSeries 17 4 1 2 =
    (PowerSeries.distinctSignedPartitionSeries partSetA17 : ℤ⸨X⸩) := by
  have h17 : ((17 : ℕ+) : ℕ) = 17 := rfl
  rw [quintupleQuotientSeries_comm, show quintupleQuotientSeries 17 1 4 2 =
      (quintupleSeries ((2 : ℕ) : ℤ) 17 *
          LaurentSeries.expand ℤ 17 (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩)) *
        (quintupleSeries ((8 : ℕ) : ℤ) 17 *
          LaurentSeries.expand ℤ 17 (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩)) by
      rw [quintupleQuotientSeries_def, quintuplePairSeries_def]; norm_num; ring,
    quintuple_mul_expand_partition_eq_distinctSigned (p := 17) (l := 2) (by decide) (by decide)
      (by decide),
    quintuple_mul_expand_partition_eq_distinctSigned (p := 17) (l := 8) (by decide) (by decide)
      (by decide), ← PowerSeries.coe_mul]; congr 1
  rw [← PowerSeries.distinctSignedPartitionSeries_or_of_disjoint (fun m ⟨h1, h2⟩ ↦ by
    simp only [h17, show 2 * 17 = 34 by decide, List.mem_cons, List.not_mem_nil,
      or_false] at h1 h2; omega)]
  exact PowerSeries.distinctSignedPartitionSeries_congr fun m _ ↦ by
    unfold partSetA17; simp only [h17, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Negative-degree coefficients of `quintupleQuotientSeries 17 4 1 2` vanish. -/
theorem coeffB_p17_of_neg {t : ℤ} (ht : t < 0) : coeffB 17 4 1 2 t = 0 := by
  rw [coeffB_def, quintupleQuotientSeries_p17_eq_distinctSigned, HahnSeries.ofPowerSeries_apply,
    HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, rfl⟩; exact absurd ht (not_lt.mpr (Nat.cast_nonneg n))

/-- Nonnegative-degree coefficients of `quintupleQuotientSeries 17 4 1 2` equal
`distinctSignedDiff partSetA17 k`. -/
theorem coeffB_p17_eq_distinctSignedDiff (k : ℕ) :
    coeffB 17 4 1 2 (k : ℤ) = distinctSignedDiff partSetA17 k := by
  rw [coeffB_def, quintupleQuotientSeries_p17_eq_distinctSigned,
    LaurentSeries.coeff_coe_powerSeries, coeff_distinctSignedPartitionSeries_eq_distinctSignedDiff]

/-- Analytic generating-series identity for
$Q(q^2, q^{17}) Q(q^8, q^{17}) / (q^{17}; q^{17})_\infty^2$. -/
theorem quintupleProd_quotient_p17_eq_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    quintupleProd (q ^ 2) (q ^ 17) * quintupleProd (q ^ 8) (q ^ 17) /
        TauCeti.qPochhammerInf (q ^ 17) (q ^ 17) ^ 2 =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 17) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 17) *
        TauCeti.qPochhammerInf (q ^ 9) (q ^ 17) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 17)) *
      (TauCeti.qPochhammerInf q (q ^ 34) * TauCeti.qPochhammerInf (q ^ 13) (q ^ 34) *
        TauCeti.qPochhammerInf (q ^ 21) (q ^ 34) * TauCeti.qPochhammerInf (q ^ 33) (q ^ 34)) ∧
    quintupleProd (q ^ 2) (q ^ 17) * quintupleProd (q ^ 8) (q ^ 17) /
        TauCeti.qPochhammerInf (q ^ 17) (q ^ 17) ^ 2 =
      ∑' k : ℕ, (distinctSignedDiff partSetA17 k : 𝕜) * q ^ k := by
  have hp5 : (17 : ℕ) > 0 := by decide
  have qfac (l : ℕ) (h2l : 2 * l < 17) : quintupleProd (q ^ l) (q ^ 17) =
      TauCeti.qPochhammerInf (q ^ l) (q ^ 17) * TauCeti.qPochhammerInf (q ^ (17 - l)) (q ^ 17) *
        TauCeti.qPochhammerInf (q ^ 17) (q ^ 17) *
        TauCeti.qPochhammerInf (q ^ (17 + 2 * l)) (q ^ 34) *
        TauCeti.qPochhammerInf (q ^ (17 - 2 * l)) (q ^ 34) := by
    rw [QSeries.quintupleProd_def, QSeries.thetaBracket_def,
      show q ^ 17 / q ^ l = q ^ (17 - l) by
        rw [div_eq_iff (pow_ne_zero l hq0), ← pow_add, Nat.sub_add_cancel (by omega)],
      show q ^ 17 * (q ^ l) ^ 2 = q ^ (17 + 2 * l) by rw [← pow_mul, ← pow_add, mul_comm l 2],
      show q ^ 17 / (q ^ l) ^ 2 = q ^ (17 - 2 * l) by
        rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero l hq0)), ← pow_mul, mul_comm l 2, ← pow_add,
          Nat.sub_add_cancel (by omega)],
      show (q ^ 17) ^ 2 = q ^ 34 by rw [← pow_mul]]
  refine ⟨?_, ?_⟩
  · have hqp : ‖q ^ 17‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hp5.ne'
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqp hqp
    rw [qfac 2 (by decide), qfac 8 (by decide)]; norm_num; field_simp [hne]
  · have hbil := hasAbsLaurentSum_quintupleQuotientSeries hq hq0 17 4 1 2
    simp only [show (2 : ℤ) * 4 = ((8 : ℕ) : ℤ) by decide,
      show (2 : ℤ) * 1 = ((2 : ℕ) : ℤ) by decide, zpow_natCast,
      show ((17 : ℕ+) : ℕ) = 17 from rfl, mul_comm (quintupleProd (q ^ 8) _)] at hbil
    have hsum : (∑' k : ℕ, (coeffB 17 4 1 2 k : 𝕜) * q ^ k) =
        quintupleProd (q ^ 2) (q ^ 17) * quintupleProd (q ^ 8) (q ^ 17) /
          TauCeti.qPochhammerInf (q ^ 17) (q ^ 17) ^ 2 := by
      have hz : ∀ n : ℤ, n ∉ Set.range (Nat.cast : ℕ → ℤ) →
          ((coeffB 17 4 1 2 n : ℤ) : 𝕜) * q ^ n = 0 := fun n hn ↦ by
        have hlt : n < 0 := by
          by_contra hge; exact hn ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
        rw [coeffB_p17_of_neg hlt, Int.cast_zero, zero_mul]
      exact (((Nat.cast_injective.hasSum_iff hz).mpr (by
        simpa only [coeff_quintupleQuotientSeries] using hbil.2)).congr_fun fun k ↦ by
        dsimp only [Function.comp_apply]; rw [zpow_natCast]).tsum_eq
    rw [← hsum]
    exact tsum_congr fun k ↦ by rw [coeffB_p17_eq_distinctSignedDiff]

/-- Combinatorial vanishing $D_A(17 k + 6) = 0$ and $D_A(17 k + 9) = 0$ for all `k : ℕ`. -/
theorem distinctSignedDiff_p17_vanishing (k : ℕ) :
    distinctSignedDiff partSetA17 (17 * k + 6) = 0 ∧
      distinctSignedDiff partSetA17 (17 * k + 9) = 0 := by
  have hcomp (r : ℤ) (hr : ∀ t : ℤ, coeffA 17 4 1 2 (((17 : ℕ+) : ℤ) * t + r) = 0) :
      (quintupleQuotientSeries 17 4 1 2).coeff (((17 : ℕ+) : ℤ) * (k : ℤ) + r) = 0 :=
    (LaurentSeries.dissectComponent_eq_zero_iff 17 r _).mp (by
      rw [quintupleQuotientSeries_def, sq, ← map_mul, LaurentSeries.dissectComponent_mul_expand,
        (LaurentSeries.dissectComponent_eq_zero_iff 17 r _).mpr
          (fun t ↦ by rw [← coeffA_def]; exact hr t), zero_mul]) k
  rw [← coeffB_p17_eq_distinctSignedDiff, ← coeffB_p17_eq_distinctSignedDiff, coeffB_def,
    coeffB_def, show ((17 * k + 6 : ℕ) : ℤ) = ((17 : ℕ+) : ℤ) * (k : ℤ) + 6 by push_cast; rfl,
    show ((17 * k + 9 : ℕ) : ℤ) = ((17 : ℕ+) : ℤ) * (k : ℤ) + 9 by push_cast; rfl]
  exact ⟨hcomp 6 fun t ↦ (coeffA_vanishing_example_17 t).1,
    hcomp 9 fun t ↦ (coeffA_vanishing_example_17 t).2⟩

/-- Concrete count `(evenDistinctPartitions partSetA17 77).card = 56`. -/
theorem card_evenDistinctPartitions_p17_77 : (evenDistinctPartitions partSetA17 77).card = 56 := by
  rw [card_evenDistinctPartitions_eq]; decide
/-- Concrete count `(oddDistinctPartitions partSetA17 77).card = 56`. -/
theorem card_oddDistinctPartitions_p17_77 : (oddDistinctPartitions partSetA17 77).card = 56 := by
  rw [card_oddDistinctPartitions_eq]; decide
/-- Concrete evaluation $D_A(77) = 0$ at `77 = 17 * 4 + 9`. -/
theorem distinctSignedDiff_p17_77 : distinctSignedDiff partSetA17 77 = 0 := by
  rw [distinctSignedDiff_def, card_evenDistinctPartitions_p17_77,
    card_oddDistinctPartitions_p17_77]; rfl

/-- Tri-partition count $p_{17, 2}(k)$ for triples $(\pi_1, \pi_2, \pi_3)$ of total weight `k`
with distinct parts $\pi_1 \in \mathcal{B}$, parts $\pi_2 \in \mathcal{C}$, and parts
$\pi_3 \in \mathcal{D}$. -/
def triPartitionCount17_2 (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
    (Nat.Partition.distincts i ∩ Nat.Partition.restricted i partSetB17).card *
      ((Nat.Partition.restricted j partSetC17).card *
        (Nat.Partition.restricted (k - i - j) partSetD17).card)

theorem triPartitionCount17_2_def (k : ℕ) : triPartitionCount17_2 k =
    ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
      (Nat.Partition.distincts i ∩ Nat.Partition.restricted i partSetB17).card *
        ((Nat.Partition.restricted j partSetC17).card *
          (Nat.Partition.restricted (k - i - j) partSetD17).card) := by rfl

/-- Cartesian-product finset form of `triPartitionCount17_2`. -/
theorem triPartitionCount17_2_eq_sum_card_product (k : ℕ) : triPartitionCount17_2 k =
    ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
      ((Nat.Partition.distincts i ∩ Nat.Partition.restricted i partSetB17) ×ˢ
        (Nat.Partition.restricted j partSetC17 ×ˢ
          Nat.Partition.restricted (k - i - j) partSetD17)).card := by
  rw [triPartitionCount17_2_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.card_product, Finset.card_product]

private lemma distinctB17_hasAbs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasAbsLaurentSum (PowerSeries.distinctPartitionSeries partSetB17 : ℤ⸨X⸩) q
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 17) * TauCeti.qPochhammerInf (-q ^ 7) (q ^ 17) *
        TauCeti.qPochhammerInf (-q ^ 10) (q ^ 17) * TauCeti.qPochhammerInf (-q ^ 15) (q ^ 17)) := by
  let S₁ (m : ℕ) := 2 ≤ m ∧ 17 ∣ m - 2; let S₂ (m : ℕ) := 15 ≤ m ∧ 17 ∣ m - 15
  let S₃ (m : ℕ) := 7 ≤ m ∧ 17 ∣ m - 7; let S₄ (m : ℕ) := 10 ≤ m ∧ 17 ∣ m - 10
  have hB : PowerSeries.distinctPartitionSeries partSetB17 =
      (PowerSeries.distinctPartitionSeries S₁ * PowerSeries.distinctPartitionSeries S₃) *
        (PowerSeries.distinctPartitionSeries S₄ * PowerSeries.distinctPartitionSeries S₂) := by
    have ha (r m : ℕ) (hr : r < 17) : (r ≤ m ∧ 17 ∣ m - r) ↔ m % 17 = r :=
      ⟨fun ⟨_, t, _⟩ ↦ by rw [show m = r + 17 * t by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr], fun _ ↦ ⟨by omega, m / 17, by have := Nat.div_add_mod m 17; omega⟩⟩
    have h2 (m : ℕ) : S₁ m ↔ m % 17 = 2 := ha 2 m (by decide)
    have h15 (m : ℕ) : S₂ m ↔ m % 17 = 15 := ha 15 m (by decide)
    have h7 (m : ℕ) : S₃ m ↔ m % 17 = 7 := ha 7 m (by decide)
    have h10 (m : ℕ) : S₄ m ↔ m % 17 = 10 := ha 10 m (by decide)
    rw [← PowerSeries.distinctPartitionSeries_or_of_disjoint (fun m ⟨x, y⟩ ↦ by
        rw [h2, h7] at *; omega),
      ← PowerSeries.distinctPartitionSeries_or_of_disjoint (fun m ⟨x, y⟩ ↦ by
        rw [h10, h15] at *; omega),
      ← PowerSeries.distinctPartitionSeries_or_of_disjoint (fun m ⟨x, y⟩ ↦ by
        rw [h2, h7, h10, h15] at *; omega)]
    exact PowerSeries.distinctPartitionSeries_congr fun m hm ↦ by
      unfold partSetB17; rw [h2, h7, h10, h15]
      simp only [show 0 < m from hm, true_and, List.mem_cons, List.not_mem_nil, or_false]; omega
  rw [hB, PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_mul]
  convert hasAbsLaurentSum_mul hq0
    (hasAbsLaurentSum_mul hq0
      (QSeries.hasAbsLaurentSum_distinct_arith (a := 2) (p := 17) (by decide) (by decide) hq)
      (QSeries.hasAbsLaurentSum_distinct_arith (a := 7) (p := 17) (by decide) (by decide) hq))
    (hasAbsLaurentSum_mul hq0
      (QSeries.hasAbsLaurentSum_distinct_arith (a := 10) (p := 17) (by decide) (by decide) hq)
      (QSeries.hasAbsLaurentSum_distinct_arith (a := 15) (p := 17) (by decide) (by decide) hq))
    using 1
  ring

private lemma hasAbs_prod_coe_ps {ι : Type*} {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (s : Finset ι) {f : ι → ℤ⟦X⟧} {q : 𝕜} (hq0 : q ≠ 0) {v : ι → 𝕜}
    (hf : ∀ i ∈ s, HasAbsLaurentSum (f i : ℤ⸨X⸩) q (v i)) :
    HasAbsLaurentSum ((∏ i ∈ s, f i : ℤ⟦X⟧) : ℤ⸨X⸩) q (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QSeries.hasAbsLaurentSum_one q
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coe_mul, Finset.prod_insert ha]
    exact hasAbsLaurentSum_mul hq0 (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma restricted_residues_17_prod (S : Finset ℕ) (hS : ∀ r ∈ S, 1 ≤ r ∧ r ≤ 17) :
    PowerSeries.restrictedPartitionSeries (fun m ↦ 1 ≤ m ∧ (m - 1) % 17 + 1 ∈ S) =
      ∏ r ∈ S, PowerSeries.invQPochInfSeries r 17 := by
  have hmem (r m : ℕ) (hr1 : 1 ≤ r) (hr17 : r ≤ 17) (hm : 1 ≤ m) :
      (r ≤ m ∧ 17 ∣ m - r) ↔ (m - 1) % 17 + 1 = r := by
    refine ⟨fun ⟨_, k, hk⟩ ↦ ?_, fun hmod ↦ by
        have := Nat.div_add_mod (m - 1) 17; exact ⟨by omega, (m - 1) / 17, by omega⟩⟩
    rw [show m - 1 = (r - 1) + 17 * k by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]; omega
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact PowerSeries.restrictedPartitionSeries_eq_one_of_forall_not fun _ _ ↦ by simp
  | insert a t ha ih =>
    have hab := hS a (Finset.mem_insert_self a t)
    have hcon := PowerSeries.restrictedPartitionSeries_congr
      (P := fun m ↦ 1 ≤ m ∧ (m - 1) % 17 + 1 ∈ insert a t)
      (Q := fun m ↦ (a ≤ m ∧ 17 ∣ m - a) ∨ (1 ≤ m ∧ (m - 1) % 17 + 1 ∈ t)) fun m hm ↦ by
        simp only [hm, true_and, Finset.mem_insert, ← hmem a m hab.1 hab.2 hm]
    have hdisj (m : ℕ) : ¬ ((a ≤ m ∧ 17 ∣ m - a) ∧ (1 ≤ m ∧ (m - 1) % 17 + 1 ∈ t)) :=
      fun ⟨ham, hm, hmt⟩ ↦ by rw [(hmem a m hab.1 hab.2 hm).mp ham] at hmt; exact ha hmt
    rw [hcon, PowerSeries.restrictedPartitionSeries_or_of_disjoint hdisj,
      ← PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries hab.1 (by decide),
      ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)), Finset.prod_insert ha]

private lemma restricted_compl_mod17 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {l : ℕ} (hl : 0 < l) (hl2 : 2 * l < 17) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ m, 1 ≤ m → (P m ↔ m % 17 ≠ 0 ∧ m % 17 ≠ l ∧ m % 17 ≠ 17 - l)) :
    HasAbsLaurentSum (PowerSeries.restrictedPartitionSeries P : ℤ⸨X⸩) q
      (QSeries.thetaBracket (q ^ l) (q ^ 17) * (TauCeti.qPochhammerInf q q)⁻¹) := by
  let S : Finset ℕ := Finset.Icc 1 16 \ {l, 17 - l}
  have hP_eq : PowerSeries.restrictedPartitionSeries P =
      ∏ r ∈ S, PowerSeries.invQPochInfSeries r 17 := by
    rw [← restricted_residues_17_prod S fun r hr ↦ by
      have := Finset.mem_Icc.mp (Finset.sdiff_subset hr); omega]
    exact PowerSeries.restrictedPartitionSeries_congr fun m hm ↦ by
      have hmod17 : (m - 1) % 17 + 1 = if m % 17 = 0 then 17 else m % 17 := by
        by_cases h0 : m % 17 = 0
        · obtain ⟨_ | k, hk⟩ := Nat.dvd_of_mod_eq_zero h0; · omega
          rw [ite_eq_left h0, show m - 1 = 16 + 17 * k by rw [hk, mul_add, mul_one]; omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide)]
        · rw [ite_eq_right h0]
          have hm17 : 0 < m % 17 ∧ m % 17 < 17 := ⟨Nat.pos_of_ne_zero h0, Nat.mod_lt m (by decide)⟩
          rw [show m - 1 = 17 * (m / 17) + (m % 17 - 1) by have := Nat.div_add_mod m 17; omega,
            Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hP m hm]; simp only [S, hm, true_and, Finset.mem_sdiff, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton, hmod17]
      have := Nat.mod_lt m (by decide : 0 < 17); split_ifs <;> omega
  have h1_sum := QSeries.hasAbsLaurentSum_invQPochInfSeries (𝕜 := 𝕜) Nat.one_pos Nat.one_pos hq
  have h1_eq : PowerSeries.invQPochInfSeries 1 1 =
      ∏ r ∈ Finset.Icc 1 17, PowerSeries.invQPochInfSeries r 17 := by
    rw [PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries (by decide) (by decide),
      ← restricted_residues_17_prod (Finset.Icc 1 17) fun _ h ↦ Finset.mem_Icc.mp h]
    exact PowerSeries.restrictedPartitionSeries_congr fun m hm ↦ by
      simp only [Nat.one_dvd, and_true, Finset.mem_Icc]
      have := Nat.mod_lt (m - 1) (by decide : 0 < 17)
      exact ⟨fun _ ↦ ⟨hm, by omega, by omega⟩, fun _ ↦ hm⟩
  rw [pow_one, h1_eq] at h1_sum
  have h17_sum := hasAbs_prod_coe_ps (Finset.Icc 1 17) hq0 fun r hr ↦
    QSeries.hasAbsLaurentSum_invQPochInfSeries (a := r) (p := 17)
      (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hr).1) (by decide) hq
  have hq_inv : (TauCeti.qPochhammerInf q q)⁻¹ =
      (TauCeti.qPochhammerInf (q ^ 17) (q ^ 17))⁻¹ *
        ((TauCeti.qPochhammerInf (q ^ l) (q ^ 17))⁻¹ *
          (TauCeti.qPochhammerInf (q ^ (17 - l)) (q ^ 17))⁻¹ *
          ∏ r ∈ S, (TauCeti.qPochhammerInf (q ^ r) (q ^ 17))⁻¹) := by
    have hsp1 : Finset.Icc 1 17 = insert 17 (Finset.Icc 1 16) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsp2 : {l, 17 - l} ⊆ Finset.Icc 1 16 := fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rw [Finset.mem_Icc]
      rcases hr with rfl | rfl <;> omega
    have hu := h1_sum.2.unique h17_sum.2
    rw [hsp1, Finset.prod_insert (by simp), ← Finset.prod_sdiff hsp2,
      Finset.prod_insert (by simp; omega), Finset.prod_singleton] at hu
    change _ = _ at hu; linear_combination hu
  have hS_sum := hasAbs_prod_coe_ps S hq0 fun r hr ↦
    QSeries.hasAbsLaurentSum_invQPochInfSeries (a := r) (p := 17)
      (Nat.succ_le_iff.mp (Finset.mem_Icc.mp (Finset.sdiff_subset hr)).1) (by decide) hq
  rw [← hP_eq] at hS_sum
  have hqp : ‖q ^ 17‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hql : ‖q ^ l‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hl.ne'
  have hql' : ‖q ^ (17 - l)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hval : ∏ r ∈ S, (TauCeti.qPochhammerInf (q ^ r) (q ^ 17))⁻¹ =
      QSeries.thetaBracket (q ^ l) (q ^ 17) * (TauCeti.qPochhammerInf q q)⁻¹ := by
    rw [hq_inv, QSeries.thetaBracket_def, show q ^ 17 / q ^ l = q ^ (17 - l) by
      rw [div_eq_iff (pow_ne_zero l hq0), ← pow_add, Nat.sub_add_cancel (by omega)]]
    field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqp hqp,
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqp hql,
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqp hql']
  rwa [← hval]

/-- Formal $(17, 2)$-dissection of `quintupleQuotientSeries 17 4 1 2`. -/
theorem dissect_two_quintupleQuotientSeries_p17 :
    dissect 17 2 (quintupleQuotientSeries 17 4 1 2) =
      -((PowerSeries.distinctPartitionSeries partSetB17 *
          (PowerSeries.restrictedPartitionSeries partSetC17 *
            PowerSeries.restrictedPartitionSeries partSetD17) : ℤ⟦X⟧) : ℤ⸨X⸩) := by
  have hdis_pair : dissect 17 2 (quintuplePairSeries 17 4 1 2) =
      -(winquistSeries (-1) (-1) 7 2 17) := by
    have hd := dissectComponent_quintuplePairSeries_five_mod_twelve_pos 17 (by decide) (by decide)
      (m := 4) (n := 1) (μ := 10) (b := 2) (r := 2) (κ := 10) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    change dissectComponent 17 2 (quintuplePairSeries 17 4 1 2) =
      single (paramChiStar ((17 : ℕ+) : ℕ) 4 1 2 (paramS ((17 : ℕ+) : ℕ) 4 10) 10) 1 *
        winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (paramBeta ((17 : ℕ+) : ℕ) 4 1 10 / 3)
          ((paramAlpha ((17 : ℕ+) : ℕ) 4 1 2 10 -
            4 * paramS ((17 : ℕ+) : ℕ) 4 10 * (((17 : ℕ+) : ℕ) : ℤ) ^ 2) / 3)
          ((17 : ℕ+) ^ 2) at hd
    rw [p17_summand_eval 10] at hd
    norm_num only at hd
    have hsw : single 138 (1 : ℤ) * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) 34 170 289 =
        -(single 2 1 * winquistSeries (-1) (-1) 119 34 289) := by
      rw [p17_swap_refl, ← winquistSeries_refl_left 170 34 289,
        show ((289 : ℕ+) : ℤ) = 289 from rfl]; norm_num
    rw [hsw] at hd
    have hd1 : dissect 17 2 (dissectComponent 17 2 (quintuplePairSeries 17 4 1 2)) =
        dissect 17 2 (quintuplePairSeries 17 4 1 2) := by
      ext k; rw [LaurentSeries.coeff_dissect, LaurentSeries.coeff_dissectComponent,
        ite_eq_left ⟨k, by ring⟩, LaurentSeries.coeff_dissect]
    have hexp : winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) 119 34 289 =
        LaurentSeries.expand ℤ 17 (winquistSeries (-1) (-1) 7 2 17) := by
      rw [LaurentSeries.winquistSeries_expand]; rfl
    rw [← hd1, hd, hexp, LaurentSeries.dissect_neg, LaurentSeries.dissect_single_mul_expand,
      ite_eq_left (by decide), show (2 - 2 : ℤ) / ((17 : ℕ+) : ℤ) = 0 by decide,
      HahnSeries.single_zero_one, one_mul]
  have hpart : (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) =
      (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩) := QSeries.eq_of_hasAbsLaurentSum_complex
    (fun _ _ hq ↦ QSeries.hasAbsLaurentSum_partitionSeries hq)
    (fun _ _ hq ↦ by
      simpa using QSeries.hasAbsLaurentSum_invQPochInfSeries Nat.one_pos Nat.one_pos hq)
  rw [quintupleQuotientSeries_def, sq, ← map_mul, LaurentSeries.dissect_mul_expand, hdis_pair,
    neg_mul, hpart]; congr 1
  refine QSeries.eq_of_hasAbsLaurentSum_complex
    (h := fun q ↦ winquistProd (-q ^ 7) (-q ^ 2) (q ^ 17) * (TauCeti.qPochhammerInf q q)⁻¹ ^ 2)
    (fun q hq0 hq ↦ by
      have hw := hasAbsLaurentSum_winquistSeries hq (norm_pos_iff.mp hq0) (-1 : ℤˣ) (-1 : ℤˣ)
        7 2 17
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hw
      have hi := QSeries.hasAbsLaurentSum_invQPochInfSeries (𝕜 := ℂ) Nat.one_pos Nat.one_pos hq
      rw [pow_one] at hi
      exact hasAbsLaurentSum_mul (norm_pos_iff.mp hq0) hw (by
        rw [sq (TauCeti.qPochhammerInf q q)⁻¹]
        exact hasAbsLaurentSum_mul (norm_pos_iff.mp hq0) hi hi))
    fun q hq0 hq ↦ ?_
  have hq_ne := norm_pos_iff.mp hq0
  have hC := restricted_compl_mod17 hq hq_ne (l := 5) (by decide) (by decide) partSetC17
    fun m hm ↦ by
      unfold partSetC17
      simp only [show 0 < m from hm, true_and, List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hD := restricted_compl_mod17 hq hq_ne (l := 8) (by decide) (by decide) partSetD17
    fun m hm ↦ by
      unfold partSetD17
      simp only [show 0 < m from hm, true_and, List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hB := distinctB17_hasAbs hq hq_ne
  have hqp : ‖q ^ 17‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqp hqp
  rw [PowerSeries.coe_mul, PowerSeries.coe_mul]
  convert hasAbsLaurentSum_mul hq_ne hB (hasAbsLaurentSum_mul hq_ne hC hD) using 1
  rw [QSeries.winquistProd_def, QSeries.thetaBracket_def, QSeries.thetaBracket_def,
    show (-q ^ 7) * (-q ^ 2) = q ^ 9 by ring,
    show (-q ^ 7) / (-q ^ 2) = q ^ 5 by
      rw [neg_div_neg_eq, div_eq_iff (pow_ne_zero 2 hq_ne), ← pow_add],
    ← QSeries.thetaBracket_div (show q ^ 17 ≠ 0 from pow_ne_zero 17 hq_ne),
    show q ^ 17 / q ^ 9 = q ^ 8 by rw [div_eq_iff (pow_ne_zero 9 hq_ne), ← pow_add],
    show q ^ 17 / (-q ^ 7) = -q ^ 10 by
      rw [div_neg, neg_inj, div_eq_iff (pow_ne_zero 7 hq_ne), ← pow_add],
    show q ^ 17 / (-q ^ 2) = -q ^ 15 by
      rw [div_neg, neg_inj, div_eq_iff (pow_ne_zero 2 hq_ne), ← pow_add]]
  field_simp [hne]

/-- Combinatorial tri-partition identity $D_A(17 k + 2) = -p_{17, 2}(k)$ for all `k : ℕ`. -/
theorem distinctSignedDiff_p17_mod_two (k : ℕ) :
    distinctSignedDiff partSetA17 (17 * k + 2) = -(triPartitionCount17_2 k : ℤ) := by
  rw [← coeffB_p17_eq_distinctSignedDiff, coeffB_def,
    show ((17 * k + 2 : ℕ) : ℤ) = ((17 : ℕ+) : ℤ) * (k : ℤ) + 2 by push_cast; rfl,
    ← LaurentSeries.coeff_dissect 17 2 _ (k : ℤ), dissect_two_quintupleQuotientSeries_p17,
    HahnSeries.coeff_neg, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, triPartitionCount17_2_def, Nat.cast_sum]
  dsimp only; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_distinctPartitionSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum, Finset.mul_sum]
  dsimp only; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PowerSeries.coeff_restrictedPartitionSeries, Nat.cast_mul]

/-- Analytic generating-series identity for the $2 \pmod{17}$ component. -/
theorem tsum_distinctSignedDiff_p17_mod_two {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' k : ℕ, (distinctSignedDiff partSetA17 (17 * k + 2) : 𝕜) * q ^ k) =
        -(∑' k : ℕ, (triPartitionCount17_2 k : 𝕜) * q ^ k) ∧
      (∑' k : ℕ, (distinctSignedDiff partSetA17 (17 * k + 2) : 𝕜) * q ^ k) =
        -(TauCeti.qPochhammerInf (-q ^ 2) (q ^ 17) * TauCeti.qPochhammerInf (-q ^ 7) (q ^ 17) *
            TauCeti.qPochhammerInf (-q ^ 10) (q ^ 17) * TauCeti.qPochhammerInf (-q ^ 15) (q ^ 17)) *
          ((TauCeti.qPochhammerInf (q ^ 5) (q ^ 17) * TauCeti.qPochhammerInf (q ^ 12) (q ^ 17) *
              TauCeti.qPochhammerInf (q ^ 17) (q ^ 17)) / TauCeti.qPochhammerInf q q) *
          ((TauCeti.qPochhammerInf (q ^ 8) (q ^ 17) * TauCeti.qPochhammerInf (q ^ 9) (q ^ 17) *
              TauCeti.qPochhammerInf (q ^ 17) (q ^ 17)) / TauCeti.qPochhammerInf q q) := by
  refine ⟨(?_), ?_⟩
  · rw [← tsum_neg]; exact tsum_congr fun k ↦ by
      rw [distinctSignedDiff_p17_mod_two, Int.cast_neg, Int.cast_natCast, neg_mul]
  · have hC := restricted_compl_mod17 hq hq0 (l := 5) (by decide) (by decide) partSetC17
      fun m hm ↦ by
        unfold partSetC17
        simp only [show 0 < m from hm, true_and, List.mem_cons, List.not_mem_nil, or_false]
        omega
    have hD := restricted_compl_mod17 hq hq0 (l := 8) (by decide) (by decide) partSetD17
      fun m hm ↦ by
        unfold partSetD17
        simp only [show 0 < m from hm, true_and, List.mem_cons, List.not_mem_nil, or_false]
        omega
    have hprod := QSeries.hasAbsLaurentSum_neg (hasAbsLaurentSum_mul hq0 (distinctB17_hasAbs hq hq0)
      (hasAbsLaurentSum_mul hq0 hC hD))
    rw [← PowerSeries.coe_mul, ← PowerSeries.coe_mul,
      ← dissect_two_quintupleQuotientSeries_p17] at hprod
    have hz : ∀ n : ℤ, n ∉ Set.range (Nat.cast : ℕ → ℤ) →
        ((dissect 17 2 (quintupleQuotientSeries 17 4 1 2)).coeff n : 𝕜) * q ^ n = 0 :=
      fun n hn ↦ by
        rw [LaurentSeries.coeff_dissect, coeff_quintupleQuotientSeries,
          coeffB_p17_of_neg (by
            have hlt : n < 0 := by by_contra hge; exact hn ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
            change (17 : ℤ) * n + 2 < 0; omega),
          Int.cast_zero, zero_mul]
    have htsum : (∑' k : ℕ, (distinctSignedDiff partSetA17 (17 * k + 2) : 𝕜) * q ^ k) =
        -((TauCeti.qPochhammerInf (-q ^ 2) (q ^ 17) * TauCeti.qPochhammerInf (-q ^ 7) (q ^ 17) *
            TauCeti.qPochhammerInf (-q ^ 10) (q ^ 17) * TauCeti.qPochhammerInf (-q ^ 15) (q ^ 17)) *
          ((QSeries.thetaBracket (q ^ 5) (q ^ 17) * (TauCeti.qPochhammerInf q q)⁻¹) *
            (QSeries.thetaBracket (q ^ 8) (q ^ 17) * (TauCeti.qPochhammerInf q q)⁻¹))) := by
      exact (((Nat.cast_injective.hasSum_iff hz).mpr hprod.2).congr_fun fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [LaurentSeries.coeff_dissect, coeff_quintupleQuotientSeries,
          show ((17 : ℕ+) : ℤ) * (k : ℤ) + 2 = ((17 * k + 2 : ℕ) : ℤ) by push_cast; rfl,
          coeffB_p17_eq_distinctSignedDiff, zpow_natCast]).tsum_eq
    rw [htsum, QSeries.thetaBracket_def, QSeries.thetaBracket_def,
      show q ^ 17 / q ^ 5 = q ^ 12 by rw [div_eq_iff (pow_ne_zero 5 hq0), ← pow_add],
      show q ^ 17 / q ^ 8 = q ^ 9 by rw [div_eq_iff (pow_ne_zero 8 hq0), ← pow_add],
      ← div_eq_mul_inv, ← div_eq_mul_inv]
    ring

/-- Concrete count `(evenDistinctPartitions partSetA17 189).card = 5013`. -/
theorem card_evenDistinctPartitions_p17_189 :
    (evenDistinctPartitions partSetA17 189).card = 5013 := by
  rw [card_evenDistinctPartitions_eq]; decide +kernel
/-- Concrete count `(oddDistinctPartitions partSetA17 189).card = 5989`. -/
theorem card_oddDistinctPartitions_p17_189 :
    (oddDistinctPartitions partSetA17 189).card = 5989 := by
  rw [card_oddDistinctPartitions_eq]; decide +kernel
/-- Concrete evaluation $D_A(189) = 5013 - 5989 = -976$ at `189 = 17 * 11 + 2`. -/
theorem distinctSignedDiff_p17_189 : distinctSignedDiff partSetA17 189 = -976 := by
  rw [distinctSignedDiff_def, card_evenDistinctPartitions_p17_189,
    card_oddDistinctPartitions_p17_189]; rfl
/-- Concrete evaluation $p_{17, 2}(11) = 976$ matching $D_A(189) = -976$. -/
theorem triPartitionCount17_2_eleven : triPartitionCount17_2 11 = 976 := by
  have h : ∀ i ∈ Finset.range 12, ∀ j ∈ Finset.range (11 - i + 1),
      (Nat.Partition.distincts i ∩ Nat.Partition.restricted i partSetB17).card *
        ((Nat.Partition.restricted j partSetC17).card *
          (Nat.Partition.restricted (11 - i - j) partSetD17).card) =
      ((dpDistinctList (fun m ↦ decide (partSetB17 m)) 11).getD i 0).toNat *
        (((dpRestrictedList (fun m ↦ decide (partSetC17 m)) 11).getD j 0).toNat *
          ((dpRestrictedList (fun m ↦ decide (partSetD17 m)) 11).getD (11 - i - j) 0).toNat) :=
    fun i hi j hj ↦ by
      rw [Finset.mem_range] at hi hj
      rw [card_distinct_restricted_eq_dp partSetB17 (N := 11) (by omega),
        card_restricted_eq_dp partSetC17 (N := 11) (by omega),
        card_restricted_eq_dp partSetD17 (N := 11) (by omega)]
  rw [triPartitionCount17_2_def]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ h i hi j hj]; decide

/-! ### Part 3: Triple-Product Low-Degree Checks and Intended-Domain Witnesses -/

private def quintupleLowCoeff (x P m : ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc (-1 : ℤ) 1,
    ((if P * (k * (3 * k - 1) / 2) + 3 * k * x = m then (1 : ℤ) else 0) -
      (if P * (k * (3 * k - 1) / 2) + (3 * k + 1) * x + k * P = m then 1 else 0))

private lemma coeff_quintuple_low {x : ℤ} {P : ℕ+} (hx1 : 1 ≤ x) (hx5 : x ≤ 5) (hP13 : 13 ≤ (P : ℕ))
    {m : ℤ} (hm35 : m ≤ 35) : (quintupleSeries (R := ℤ) x P).coeff m = quintupleLowCoeff x P m := by
  rw [quintupleLowCoeff, LaurentSeries.coeff_quintupleSeries_eq_finsum,
    finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-1) 1)]
  intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot; apply hk
  have hp2 : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := Int.mul_ediv_cancel' (by
    rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
    exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _))
  have hPZ : (13 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP13
  have hk_mul1 : 2 * ((P : ℤ) * (k * (3 * k - 1) / 2) + 3 * k * x) =
      (P : ℤ) * (k * (3 * k - 1)) + 6 * k * x := by
    rw [mul_add, ← mul_assoc, mul_comm 2 (P : ℤ), mul_assoc, hp2]; ring
  have hk_mul2 : 2 * ((P : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * x + k * (P : ℤ)) =
      (P : ℤ) * (k * (3 * k - 1) + 2 * k) + 2 * (3 * k + 1) * x := by
    rw [mul_add, mul_add, ← mul_assoc, mul_comm 2 (P : ℤ), mul_assoc, hp2]; ring
  rcases (by omega : k ≤ -2 ∨ 2 ≤ k) with hk2 | hk2
  · have hm1 : 35 < (P : ℤ) * (k * (3 * k - 1) / 2) + 3 * k * x := by
      have hid : (P : ℤ) * (k * (3 * k - 1)) + 6 * k * x =
          ((P : ℤ) - 13) * ((-k - 2) * (3 * (-k) + 7)) + 14 * ((P : ℤ) - 13) +
            (-6 * k) * (5 - x) + 39 * (-k - 2) ^ 2 + 139 * (-k - 2) + 122 := by ring
      have := mul_nonneg (show 0 ≤ (P : ℤ) - 13 by omega)
        (mul_nonneg (show 0 ≤ -k - 2 by omega) (show 0 ≤ 3 * (-k) + 7 by omega))
      have := mul_nonneg (show 0 ≤ -6 * k by omega) (show 0 ≤ 5 - x by omega)
      have := sq_nonneg (-k - 2)
      linarith
    have hm2 : 35 < (P : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * x + k * (P : ℤ) := by
      have hid : (P : ℤ) * (k * (3 * k - 1) + 2 * k) + 2 * (3 * k + 1) * x =
          ((P : ℤ) - 13) * ((-k - 2) * (3 * (-k) + 5)) + 10 * ((P : ℤ) - 13) +
            (-2 * (3 * k + 1)) * (5 - x) + 39 * (-k - 2) ^ 2 + 113 * (-k - 2) + 80 := by ring
      have := mul_nonneg (show 0 ≤ (P : ℤ) - 13 by omega)
        (mul_nonneg (show 0 ≤ -k - 2 by omega) (show 0 ≤ 3 * (-k) + 5 by omega))
      have := mul_nonneg (show 0 ≤ -2 * (3 * k + 1) by omega) (show 0 ≤ 5 - x by omega)
      have := sq_nonneg (-k - 2)
      linarith
    rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  · have hm1 : 35 < (P : ℤ) * (k * (3 * k - 1) / 2) + 3 * k * x := by
      have hid : (P : ℤ) * (k * (3 * k - 1)) + 6 * k * x =
          ((P : ℤ) - 13) * ((k - 2) * (3 * k + 5)) + 10 * ((P : ℤ) - 13) +
            (6 * k) * (x - 1) + 39 * (k - 2) ^ 2 + 149 * (k - 2) + 142 := by ring
      have := mul_nonneg (show 0 ≤ (P : ℤ) - 13 by omega)
        (mul_nonneg (show 0 ≤ k - 2 by omega) (show 0 ≤ 3 * k + 5 by omega))
      have := mul_nonneg (show 0 ≤ 6 * k by omega) (show 0 ≤ x - 1 by omega)
      have := sq_nonneg (k - 2)
      linarith
    have hm2 : 35 < (P : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * x + k * (P : ℤ) := by
      have hid : (P : ℤ) * (k * (3 * k - 1) + 2 * k) + 2 * (3 * k + 1) * x =
          ((P : ℤ) - 13) * ((k - 2) * (3 * k + 7)) + 14 * ((P : ℤ) - 13) +
            (2 * (3 * k + 1)) * (x - 1) + 39 * (k - 2) ^ 2 + 175 * (k - 2) + 196 := by ring
      have := mul_nonneg (show 0 ≤ (P : ℤ) - 13 by omega)
        (mul_nonneg (show 0 ≤ k - 2 by omega) (show 0 ≤ 3 * k + 7 by omega))
      have := mul_nonneg (show 0 ≤ 2 * (3 * k + 1) by omega) (show 0 ≤ x - 1 by omega)
      have := sq_nonneg (k - 2)
      linarith
    rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]

private lemma coeff_quintuple_triple_low {x₁ x₂ x₃ : ℤ} {P : ℕ+} (hx₁ : 1 ≤ x₁ ∧ x₁ ≤ 5)
    (hx₂ : 1 ≤ x₂ ∧ x₂ ≤ 5) (hx₃ : 1 ≤ x₃ ∧ x₃ ≤ 5) (hP13 : 13 ≤ (P : ℕ)) {m : ℤ}
    (hm35 : m ≤ 35) :
    (quintupleSeries (R := ℤ) x₁ P * quintupleSeries x₂ P * quintupleSeries x₃ P).coeff m =
      ∑ a ∈ Finset.Icc 0 m, ∑ b ∈ Finset.Icc 0 (m - a),
        quintupleLowCoeff x₁ P a *
          (quintupleLowCoeff x₂ P b * quintupleLowCoeff x₃ P (m - a - b)) := by
  have hnonneg {x : ℤ} (hx1 : 1 ≤ x) (hx5 : x ≤ 5) (a : ℤ)
      (ha : (quintupleSeries (R := ℤ) x P).coeff a ≠ 0) : 0 ≤ a := by
    by_contra hlt; apply ha
    rw [coeff_quintuple_low hx1 hx5 hP13 (by omega), quintupleLowCoeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ∈ Finset.Icc (-1 : ℤ) 1 := hk
    have hp_val : (13 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP13
    fin_cases hk_le <;> simp <;> split_ifs <;> omega
  have hnonneg2 (a : ℤ)
      (ha : (quintupleSeries (R := ℤ) x₂ P * quintupleSeries x₃ P).coeff a ≠ 0) : 0 ≤ a := by
    by_contra hlt; apply ha
    rw [LaurentSeries.coeff_mul_eq_sum_Icc _ _ 0 0 a (hnonneg hx₂.1 hx₂.2) (hnonneg hx₃.1 hx₃.2),
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  rw [mul_assoc, LaurentSeries.coeff_mul_eq_sum_Icc _ _ 0 0 m (hnonneg hx₁.1 hx₁.2) hnonneg2,
    sub_zero]
  refine Finset.sum_congr rfl fun a ha ↦ ?_; have := Finset.mem_Icc.mp ha
  rw [coeff_quintuple_low hx₁.1 hx₁.2 hP13 (by omega),
    LaurentSeries.coeff_mul_eq_sum_Icc _ _ 0 0 (m - a) (hnonneg hx₂.1 hx₂.2)
      (hnonneg hx₃.1 hx₃.2), sub_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have := Finset.mem_Icc.mp hb
  rw [coeff_quintuple_low hx₂.1 hx₂.2 hP13 (by omega),
    coeff_quintuple_low hx₃.1 hx₃.2 hP13 (by omega)]

/-- Low-degree vanishing and nonzero checks for
$Q(X, X^{13}) Q(X^3, X^{13}) Q(X^4, X^{13})$ at degrees $0, 1$ and $13 k + \{2, 4, 10\}$
($k = 0, 1$). -/
theorem tripleQuintuple_p13_low_deg :
    let F := quintupleSeries (R := ℤ) 1 13 * quintupleSeries 3 13 * quintupleSeries 4 13
    F.coeff 0 = 1 ∧ F.coeff 1 = -1 ∧
      ∀ k ∈ ([2, 4, 10, 15, 17, 23] : List ℤ), F.coeff k = 0 := by
  dsimp only
  have hev (m : ℤ) (hm : m ≤ 23) :
      (quintupleSeries (R := ℤ) 1 13 * quintupleSeries 3 13 * quintupleSeries 4 13).coeff m =
        ∑ a ∈ Finset.Icc 0 m, ∑ b ∈ Finset.Icc 0 (m - a),
          quintupleLowCoeff 1 13 a *
            (quintupleLowCoeff 3 13 b * quintupleLowCoeff 4 13 (m - a - b)) :=
    coeff_quintuple_triple_low (by decide) (by decide) (by decide) (by decide) (by omega)
  refine ⟨by rw [hev 0 (by decide)]; decide, by rw [hev 1 (by decide)]; decide, fun k hk ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [hev _ (by decide)]; decide

/-- Low-degree vanishing and nonzero check for
$Q(X^2, X^{19}) Q(X^3, X^{19}) Q(X^5, X^{19})$ at degree $0$ and $19 k + \{4, 5, 16\}$
($k = 0, 1$). -/
theorem tripleQuintuple_p19_low_deg :
    let F := quintupleSeries (R := ℤ) 2 19 * quintupleSeries 3 19 * quintupleSeries 5 19
    F.coeff 0 = 1 ∧ ∀ k ∈ ([4, 5, 16, 23, 24, 35] : List ℤ), F.coeff k = 0 := by
  dsimp only
  have hev (m : ℤ) (hm : m ≤ 35) :
      (quintupleSeries (R := ℤ) 2 19 * quintupleSeries 3 19 * quintupleSeries 5 19).coeff m =
        ∑ a ∈ Finset.Icc 0 m, ∑ b ∈ Finset.Icc 0 (m - a),
          quintupleLowCoeff 2 19 a *
            (quintupleLowCoeff 3 19 b * quintupleLowCoeff 5 19 (m - a - b)) :=
    coeff_quintuple_triple_low (by decide) (by decide) (by decide) (by decide) hm
  refine ⟨by rw [hev 0 (by decide)]; decide, fun k hk ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [hev _ (by decide)]; decide

/-- Joint intended-domain non-vacuity witness at $p = 13 = 2^2 + 3^2$ ($p \equiv 1 \pmod{12}$)
combining `main_vanishing`, nontrivial coefficients, quotient signs, and `p13ex`. -/
theorem intended_domain_witness_p13 :
    ((13 : ℕ+) : ℕ).Prime ∧ ((13 : ℕ+) : ℕ) % 4 = 1 ∧ ((13 : ℕ+) : ℕ) % 12 = 1 ∧
      (((13 : ℕ+) : ℤ) = 2 ^ 2 + 3 ^ 2) ∧ (2 * (9 : ℤ) ≡ 2 + 3 [ZMOD 13]) ∧
      (∀ t : ℤ, coeffA 13 2 3 5 (13 * t + 6) = 0 ∧ coeffA 13 2 3 5 (13 * t + 9) = 0) ∧
      coeffA 13 2 3 5 (-26) = -1 ∧
      distinctSignedDiff partSetA13 96 = 62 ∧ biPartitionCount13_5 7 = 62 :=
  ⟨by decide, by decide, by decide, by decide, by decide, coeffA_p13_vanishing,
    coeffA_p13_neg_twenty_six, distinctSignedDiff_p13_96, biPartitionCount13_5_seven⟩

/-- Joint intended-domain non-vacuity witness at $p = 17 = 4^2 + 1^2$ ($p \equiv 5 \pmod{12}$)
combining `main_vanishing`, nontrivial coefficients, parity tuples, quotient signs, and `p17ex`. -/
theorem intended_domain_witness_p17 :
    ((17 : ℕ+) : ℕ).Prime ∧ ((17 : ℕ+) : ℕ) % 4 = 1 ∧ ((17 : ℕ+) : ℕ) % 12 = 5 ∧
      (((17 : ℕ+) : ℤ) = 4 ^ 2 + 1 ^ 2) ∧ (2 * (11 : ℤ) ≡ 4 + 1 [ZMOD 17]) ∧
      (∀ t : ℤ, coeffA 17 4 1 2 (17 * t + 6) = 0 ∧ coeffA 17 4 1 2 (17 * t + 9) = 0) ∧
      coeffA 17 4 1 2 10 = 2 ∧
      distinctSignedDiff partSetA17 189 = -976 ∧ triPartitionCount17_2 11 = 976 := by
  have h10 := congrArg (fun L ↦ L[0]?) coeffA_example_17_mod_10_tuple
  simp only [List.getElem?_ofFn, show (0 : ℕ) < 11 by decide, ↓reduceDIte,
    List.getElem?_cons_zero, Option.some.injEq] at h10
  norm_num at h10
  exact ⟨by decide, by decide, by decide, by decide, by decide, coeffA_vanishing_example_17, h10,
    distinctSignedDiff_p17_189, triPartitionCount17_2_eleven⟩

end Papers.arxiv_2603_04666
