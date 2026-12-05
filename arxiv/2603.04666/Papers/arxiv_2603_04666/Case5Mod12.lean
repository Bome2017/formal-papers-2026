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

public import PaperLib.NumberTheory.QSeries.Winquist
public import Papers.arxiv_2603_04666.Preliminaries

/-!
# Section 4: The Case $p \equiv 5 \pmod{12}$ — Winquist Dissections, Vanishing, Parity, and Signs

Formal Laurent (`ℤ⸨X⸩`) and complex analytic (`‖q‖ < 1`, `q ≠ 0`) $p$-dissections, vanishing
progressions, parity congruences, $p = 17$ / $p = 5$ evaluations, and eventual sign patterns for
primes $p \equiv 5 \pmod{12}$ in `arXiv:2603.04666v1` (Daniels, Huber, McLaughlin, and Ye).
* `\label{wineq}`, `\label{thm:QuintDiss(5mod12)}`, `\label{t2}`: `winquist_identity`,
  `quintuplePairSeries_dissect_five_mod_twelve_*`, `quintupleProd_dissect_five_mod_twelve_*`.
* `\label{Qdissectanvanc2}`, `\label{p=17vanex}`, `\label{p17mod2c}`, `\label{p=17mod2ex}`:
  `coeffA_vanishing_*`, `coeffA_neg_counterexample_*`, `two_dvd_coeffA_*`, `coeff*_example_17_*`.
* `\label{Qdissectanvanceqsign2}`, `\label{p17signpat}`: `signParamH*`, `coeffB_sign_*`.
-/
public section
namespace Papers.arxiv_2603_04666
open scoped LaurentSeries PowerSeries
open HahnSeries (single)
open LaurentSeries (thetaBracket quintupleSeries dissect dissectComponent winquistSeries)
open QSeries (quintupleProd winquistProd HasAbsLaurentSum hasAbsLaurentSum_single
  hasAbsLaurentSum_mul hasAbsLaurentSum_sum hasAbsLaurentSum_dissectComponent
  hasAbsLaurentSum_winquistSeries)

/-! ### Part 1: Winquist's Identity and Modulo-$3$ Divisibility -/

/-- Winquist's two-variable product-to-sum identity over `ℂ` for `‖q‖ < 1`, `a ≠ 0`, `b ≠ 0`. -/
theorem winquist_identity {a b q : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    winquistProd a b q =
      QSeries.thetaBracket (a ^ 3) (q ^ 3) * QSeries.thetaBracket (b ^ 3 * q) (q ^ 3) -
        b * (QSeries.thetaBracket (a ^ 3) (q ^ 3) * QSeries.thetaBracket (b ^ 3 * q ^ 2) (q ^ 3)) -
        (a / b) * (QSeries.thetaBracket (a ^ 3 * q) (q ^ 3) *
          QSeries.thetaBracket (b ^ 3) (q ^ 3)) +
        (a ^ 2 / b) * (QSeries.thetaBracket (a ^ 3 * q ^ 2) (q ^ 3) *
          QSeries.thetaBracket (b ^ 3) (q ^ 3)) := QSeries.winquistProd_eq hq ha hb
private lemma mod_three_one_or_two {p : ℕ} (hp12 : p % 12 = 5) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) : m % 3 = 1 ∨ m % 3 = 2 := by
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm0 | hm1 | hm2
  · exfalso; have hsq : (m ^ 2 + n ^ 2) % 3 = 2 := by rw [← hmn]; omega
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hn | hn | hn <;>
      (rw [sq, sq, Int.add_emod, Int.mul_emod m, Int.mul_emod n, hm0, hn] at hsq; omega)
  · exact Or.inl hm1
  · exact Or.inr hm2
/-- If $p \equiv 5 \pmod{12}$ and $p = m^2 + n^2$, then $m \equiv \pm n \pmod 3$. -/
theorem modEq_three_neg_or_pos {p : ℕ} (hp12 : p % 12 = 5) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) : m ≡ -n [ZMOD 3] ∨ m ≡ n [ZMOD 3] := by
  rcases mod_three_one_or_two hp12 hmn with hm | hm <;>
    rcases mod_three_one_or_two hp12 (by linarith : (p : ℤ) = n ^ 2 + m ^ 2) with hn | hn <;>
    first | exact Or.inr (by rw [Int.ModEq]; omega)
          | exact Or.inl (Int.modEq_iff_dvd.mpr ⟨-(m + n) / 3, by omega⟩)
private lemma paramS_mod_three {p : ℕ} (hp12 : p % 12 = 5) {m μ : ℤ}
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) : paramS p m μ % 3 = 1 := by
  have h0 : (1 + (p : ℤ) * paramS p m μ) % 3 = 0 := by
    rw [one_add_mul_paramS hμ, show 3 * m * μ = 3 * (m * μ) by ring, Int.mul_emod]; norm_num
  rw [Int.add_emod, Int.mul_emod, show (p : ℤ) % 3 = 2 by omega] at h0; omega
private lemma three_dvd_one_add_mul_paramS {p : ℕ} (hp12 : p % 12 = 5) {m μ : ℤ}
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) : (3 : ℤ) ∣ 1 + paramS p m μ * (p : ℤ) :=
  Int.dvd_of_emod_eq_zero (by
    rw [Int.add_emod, Int.mul_emod, paramS_mod_three hp12 hμ, show (p : ℤ) % 3 = 2 by omega]; rfl)
/-- Exact divisibility $3 \mid \alpha_k$ when $p = m^2 + n^2$ and $m \equiv -n \pmod 3$. -/
theorem three_dvd_paramAlpha {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hmod3 : m ≡ -n [ZMOD 3]) (b k : ℤ) : (3 : ℤ) ∣ paramAlpha p m n b k := by
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hmod3
  exact IsCoprime.dvd_of_dvd_mul_left (by decide : IsCoprime (3 : ℤ) 2) ⟨(2 * b + 2 * k * m + d +
    (p : ℤ)) * (p : ℤ), by rw [two_mul_paramAlpha hmn b k]; linear_combination (p : ℤ) * hd⟩
/-- Divisibility $3 \mid (\beta_k - n s p^2)$ for $p \equiv 5 \pmod{12}$, $m \equiv -n \pmod 3$. -/
theorem three_dvd_paramBeta_sub {p : ℕ} (hp12 : p % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ -n [ZMOD 3]) (hμ : 3 * m * μ ≡ 1 [ZMOD p])
    (k : ℤ) : (3 : ℤ) ∣ paramBeta p m n k - n * paramS p m μ * (p : ℤ) ^ 2 := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod3
  obtain ⟨d, hd⟩ := three_dvd_one_add_mul_paramS hp12 hμ
  refine IsCoprime.dvd_of_dvd_mul_left (by decide : IsCoprime (3 : ℤ) 2)
    ⟨(2 * k * n + (p : ℤ) - 2 * n * d - c) * (p : ℤ), ?_⟩
  rw [mul_sub, two_mul_paramBeta hmn k]; linear_combination -(p : ℤ) * hc - 2 * n * (p : ℤ) * hd
/-- Exact divisibility $3 \mid \beta_k$ when $p = m^2 + n^2$ and $m \equiv n \pmod 3$. -/
theorem three_dvd_paramBeta {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hmod3 : m ≡ n [ZMOD 3]) (k : ℤ) : (3 : ℤ) ∣ paramBeta p m n k := by
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hmod3
  exact IsCoprime.dvd_of_dvd_mul_left (by decide : IsCoprime (3 : ℤ) 2) ⟨(2 * k * n - d + (p : ℤ)) *
    (p : ℤ), by rw [two_mul_paramBeta hmn k]; linear_combination -(p : ℤ) * hd⟩
/-- Divisibility $3 \mid (\alpha_k - m s p^2)$ for $p \equiv 5 \pmod{12}$, $m \equiv n \pmod 3$. -/
theorem three_dvd_paramAlpha_sub {p : ℕ} (hp12 : p % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ n [ZMOD 3]) (hμ : 3 * m * μ ≡ 1 [ZMOD p])
    (b k : ℤ) : (3 : ℤ) ∣ paramAlpha p m n b k - m * paramS p m μ * (p : ℤ) ^ 2 := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod3
  obtain ⟨d, hd⟩ := three_dvd_one_add_mul_paramS hp12 hμ
  refine IsCoprime.dvd_of_dvd_mul_left (by decide : IsCoprime (3 : ℤ) 2)
    ⟨(2 * b + 2 * k * m + (p : ℤ) - 2 * m * d - c) * (p : ℤ), ?_⟩
  rw [mul_sub, two_mul_paramAlpha hmn b k]; linear_combination -(p : ℤ) * hc - 2 * m * (p : ℤ) * hd
/-! ### Part 2: Termwise, Summed, and Residue-Component Winquist Dissections -/
private lemma shift_theta_pair_to (p : ℕ+) {e e' y₁ y₂ x₁ x₂ t₁ t₂ : ℤ}
    (h1 : y₁ - x₁ = 3 * t₁ * (p : ℤ) ^ 2) (h2 : y₂ - x₂ = 3 * t₂ * (p : ℤ) ^ 2)
    (he : 6 * e' = 6 * e - (3 * t₁) * (2 * x₁) - (3 * t₁) * (3 * t₁ - 3) * (p : ℤ) ^ 2 -
      (3 * t₂) * (2 * x₂) - (3 * t₂) * (3 * t₂ - 3) * (p : ℤ) ^ 2) :
    single e (1 : ℤ) * (thetaBracket (-1 : ℤˣ) y₁ (paramYPos p) *
        thetaBracket (-1 : ℤˣ) y₂ (paramYPos p)) =
      single e' 1 * (thetaBracket (-1 : ℤˣ) x₁ (paramYPos p) *
        thetaBracket (-1 : ℤˣ) x₂ (paramYPos p)) := by
  rw [show y₁ = x₁ + t₁ * paramY p by rw [paramY_def]; linarith,
    show y₂ = x₂ + t₂ * paramY p by rw [paramY_def]; linarith,
    thetaBracket_neg_shift_paramSigma, thetaBracket_neg_shift_paramSigma, mul_mul_mul_comm,
    HahnSeries.single_mul_single, one_mul, ← mul_assoc, HahnSeries.single_mul_single, one_mul]
  exact congrArg (fun m ↦ single m 1 * _) (by
    linarith [paramY_def p ▸ two_mul_paramSigma p t₁, paramY_def p ▸ two_mul_paramSigma p t₂])
private lemma single_mul_winquistSeries_neg_one (p : ℕ+) (χ A B : ℤ)
    (hA : (3 : ℤ) ∣ A) (hB : (3 : ℤ) ∣ B) :
    single χ (1 : ℤ) * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (A / 3) (B / 3) (p ^ 2) =
      single χ 1 * (thetaBracket (-1 : ℤˣ) A (paramYPos p) *
          thetaBracket (-1 : ℤˣ) (B + (p : ℤ) ^ 2) (paramYPos p)) +
        single (χ + B / 3) 1 * (thetaBracket (-1 : ℤˣ) A (paramYPos p) *
          thetaBracket (-1 : ℤˣ) (B + 2 * (p : ℤ) ^ 2) (paramYPos p)) -
        single (χ + (A - B) / 3) 1 * (thetaBracket (-1 : ℤˣ) (A + (p : ℤ) ^ 2) (paramYPos p) *
          thetaBracket (-1 : ℤˣ) B (paramYPos p)) -
        single (χ + (2 * A - B) / 3) 1 * (thetaBracket (-1 : ℤˣ) (A + 2 * (p : ℤ) ^ 2)
          (paramYPos p) * thetaBracket (-1 : ℤˣ) B (paramYPos p)) := by
  have hy : 3 * (p ^ 2 : ℕ+) = paramYPos p := PNat.eq (by rw [coe_nat_paramYPos]; push_cast; ring)
  obtain ⟨a, rfl⟩ := hA; obtain ⟨b, rfl⟩ := hB
  have hdiv (c : ℤ) : 3 * c / 3 = c := Int.mul_ediv_cancel_left c (by decide)
  rw [LaurentSeries.winquistSeries_def, hy, show ((p ^ 2 : ℕ+) : ℤ) = (p : ℤ) ^ 2 by push_cast; rfl,
    hdiv, hdiv, show 3 * a - 3 * b = 3 * (a - b) by ring,
    show 2 * (3 * a) - 3 * b = 3 * (2 * a - b) by ring, hdiv, hdiv,
    show (-1 : ℤˣ) ^ 3 = (-1 : ℤˣ) by decide, show ((-1 : ℤˣ) : ℤ) = -1 by decide,
    show ((-1 : ℤˣ) * (-1 : ℤˣ)⁻¹ : ℤˣ).val = 1 by decide,
    show ((-1 : ℤˣ) ^ 2 * (-1 : ℤˣ)⁻¹ : ℤˣ).val = -1 by decide]
  have hs (e c : ℤ) (X : ℤ⸨X⸩) : single χ (1 : ℤ) * (single e c * X) = single (χ + e) c * X := by
    rw [← mul_assoc, HahnSeries.single_mul_single, one_mul]
  have hn (e : ℤ) (X : ℤ⸨X⸩) : single e (-1 : ℤ) * X = -(single e 1 * X) := by
    rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, HahnSeries.single_neg, neg_mul]
  rw [mul_add, mul_sub, mul_sub, hs, hs, hs, hn, hn]; ring
private lemma dvd_three_mul_sub {a s r : ℤ} (ha : a % 3 = r) (hs : s % 3 = 1) :
    (3 : ℤ) ∣ a * s - r :=
  Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.mul_emod, ha, hs]; omega)
private lemma four_term_eq {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ⸨X⸩}
    (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) (h4 : a₄ = b₄) :
    a₁ - a₂ - a₃ + a₄ = b₁ - b₂ - b₃ + b₄ := by rw [h1, h2, h3, h4]
/-- Winquist form of `rComponentTerm` when $p \equiv 5 \pmod{12}$ and $m \equiv -n \pmod 3$. -/
theorem rComponentTerm_eq_winquist_neg (p : ℕ+) (hp12 : (p : ℕ) % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ -n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    rComponentTerm p m n b (paramS p m μ) κ = single (paramChi p m n b (paramS p m μ) κ) 1 *
      winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (paramAlpha p m n b κ / 3)
        ((paramBeta p m n κ - n * paramS p m μ * (p : ℤ) ^ 2) / 3) (p ^ 2) := by
  have hp2 : (p : ℕ) % 2 = 1 := by omega
  have h2A := two_mul_paramAlpha hmn b κ; have hA3 := three_dvd_paramAlpha hmn hmod3 b κ
  have h6δ := six_mul_paramDelta hp2 hμ n b; have h6ξ := six_mul_paramXi hp2 hμ b κ
  have h6χ := six_mul_paramChi_sub hp12 hmn hmod3 hμ b κ
  have hB3 := three_dvd_paramBeta_sub hp12 hmn hmod3 hμ κ
  have hs3 : paramS p m μ % 3 = 1 := paramS_mod_three hp12 hμ
  rw [single_mul_winquistSeries_neg_one p _ _ _ hA3 hB3, rComponentTerm_def]
  set s := paramS p m μ; set A := paramAlpha p m n b κ
  set B := paramBeta p m n κ - n * s * (p : ℤ) ^ 2; set γ := paramGamma p m b κ
  set δ := paramDelta p n b s; set ξ := paramXi p m b s κ; set χ := paramChi p m n b s κ
  have h2B : 2 * B = 6 * κ * n * (p : ℤ) + (m - n) * (p : ℤ) + 3 * (p : ℤ) ^ 2 -
      2 * n * s * (p : ℤ) ^ 2 := by linarith [two_mul_paramBeta hmn κ]
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod3
  obtain ⟨K, hK⟩ : (3 : ℤ) ∣ (m + n) * s := ⟨-c * s, by linear_combination -s * hc⟩
  obtain ⟨M, hM⟩ := dvd_three_mul_sub (rfl : m % 3 = m % 3) hs3
  have hr := mod_three_one_or_two hp12 hmn; set r : ℤ := m % 3; set r' : ℤ := 3 - r
  obtain ⟨N, hN⟩ := dvd_three_mul_sub (show n % 3 = r' by omega) hs3
  have heB (u : ℤ) : 6 * (χ + (u - 1) * (B / 3)) = 6 * γ + 6 * (χ - γ) + (u - 1) * (2 * B) := by
    linear_combination 2 * (u - 1) * Int.mul_ediv_cancel' hB3
  have heAB (u : ℤ) : 6 * (χ + (u * A - B) / 3) = 6 * γ + 6 * (χ - γ) + u * (2 * A) - 2 * B := by
    linarith [Int.mul_ediv_cancel' (dvd_sub (dvd_mul_of_dvd_right hA3 u) hB3)]
  refine (four_term_eq
    (shift_theta_pair_to p (e' := χ + (r' - 1) * (B / 3)) (x₁ := A) (x₂ := B + r' * (p : ℤ) ^ 2)
      (t₁ := 0) (t₂ := N) (by ring) (by linear_combination (p : ℤ) ^ 2 * hN) (by
        rw [heB, h6χ, show 3 * N = n * s - r' by linarith, mul_add 2, h2B, hmn]
        dsimp only [r']; rcases hr with h | h <;> rw [h] <;> ring))
    (shift_theta_pair_to p (e' := χ + (r * A - B) / 3) (x₁ := A + r * (p : ℤ) ^ 2) (x₂ := B)
      (t₁ := -(N + 1)) (t₂ := K) (by linear_combination -(p : ℤ) ^ 2 * hN)
      (by linear_combination (p : ℤ) ^ 2 * hK) (by
        rw [heAB, mul_add 6, h6δ, h6χ, show 3 * -(N + 1) = -(n * s + r) by linarith, hK.symm,
          mul_add 2, h2A, h2B, hmn]; rcases hr with h | h <;> rw [h] <;> ring))
    (shift_theta_pair_to p (e' := χ + (r' * A - B) / 3) (x₁ := A + r' * (p : ℤ) ^ 2) (x₂ := B)
      (t₁ := -(M + 1)) (t₂ := 0) (by linear_combination -(p : ℤ) ^ 2 * hM) (by ring) (by
        rw [heAB, mul_add 6, h6ξ, h6χ, show 3 * -(M + 1) = -(m * s + r') by linarith, mul_add 2,
          h2A, h2B, hmn]; dsimp only [r']; rcases hr with h | h <;> rw [h] <;> ring))
    (shift_theta_pair_to p (e' := χ + (r - 1) * (B / 3)) (x₁ := A) (x₂ := B + r * (p : ℤ) ^ 2)
      (t₁ := -K) (t₂ := M) (by linear_combination -(p : ℤ) ^ 2 * hK)
      (by linear_combination (p : ℤ) ^ 2 * hM) (by
        rw [heB, mul_add 6, mul_add 6, h6δ, h6ξ, h6χ, show 3 * (-K) = -((m + n) * s) by linarith,
          show 3 * M = m * s - r by linarith, mul_add 2, h2A, h2B, hmn]
        rcases hr with h | h <;> rw [h] <;> ring))).trans ?_
  dsimp only [r']; rcases hr with h | h
  · rw [h, show (3 : ℤ) - 1 = 2 from rfl, show (2 : ℤ) - 1 = 1 from rfl,
      show (1 : ℤ) - 1 = 0 from rfl]; simp only [zero_mul, one_mul, add_zero]; ring
  · rw [h, show (3 : ℤ) - 2 = 1 from rfl, show (2 : ℤ) - 1 = 1 from rfl,
      show (1 : ℤ) - 1 = 0 from rfl]; simp only [zero_mul, one_mul, add_zero]; ring
/-- Winquist form of `rComponentTerm` when $p \equiv 5 \pmod{12}$ and $m \equiv n \pmod 3$. -/
theorem rComponentTerm_eq_winquist_pos (p : ℕ+) (hp12 : (p : ℕ) % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    rComponentTerm p m n b (paramS p m μ) κ = single (paramChiStar p m n b (paramS p m μ) κ) 1 *
      winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (paramBeta p m n κ / 3)
        ((paramAlpha p m n b κ - m * paramS p m μ * (p : ℤ) ^ 2) / 3) (p ^ 2) := by
  have hp2 : (p : ℕ) % 2 = 1 := by omega
  have h2B := two_mul_paramBeta hmn κ; have hB3 := three_dvd_paramBeta hmn hmod3 κ
  have h6δ := six_mul_paramDelta hp2 hμ n b; have h6ξ := six_mul_paramXi hp2 hμ b κ
  have h6χs := six_mul_paramChiStar_sub hp12 hmn hmod3 hμ b κ
  have hA3 := three_dvd_paramAlpha_sub hp12 hmn hmod3 hμ b κ
  have hs3 : paramS p m μ % 3 = 1 := paramS_mod_three hp12 hμ
  rw [single_mul_winquistSeries_neg_one p _ _ _ hB3 hA3, rComponentTerm_def]
  set s := paramS p m μ; set A := paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2
  set B := paramBeta p m n κ; set γ := paramGamma p m b κ
  set δ := paramDelta p n b s; set ξ := paramXi p m b s κ; set χs := paramChiStar p m n b s κ
  have h2A : 2 * A = 6 * b * (p : ℤ) + 6 * κ * m * (p : ℤ) - (m + n) * (p : ℤ) +
      3 * (p : ℤ) ^ 2 - 2 * m * s * (p : ℤ) ^ 2 := by linarith [two_mul_paramAlpha hmn b κ]
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod3
  obtain ⟨K, hK⟩ : (3 : ℤ) ∣ (m - n) * s := ⟨-c * s, by linear_combination -s * hc⟩
  obtain ⟨M, hM⟩ := dvd_three_mul_sub (rfl : m % 3 = m % 3) hs3
  have hr := mod_three_one_or_two hp12 hmn; set r : ℤ := m % 3; set r' : ℤ := 3 - r
  obtain ⟨N, hN⟩ := dvd_three_mul_sub (show n % 3 = r by omega) hs3
  have heA (u : ℤ) : 6 * (χs + (u - 1) * (A / 3)) = 6 * γ + 6 * (χs - γ) + (u - 1) * (2 * A) := by
    linear_combination 2 * (u - 1) * Int.mul_ediv_cancel' hA3
  have heBA (u : ℤ) : 6 * (χs + (u * B - A) / 3) = 6 * γ + 6 * (χs - γ) + u * (2 * B) - 2 * A := by
    linarith [Int.mul_ediv_cancel' (dvd_sub (dvd_mul_of_dvd_right hB3 u) hA3)]
  refine (four_term_eq
    (shift_theta_pair_to p (e' := χs + (r - 1) * (A / 3)) (x₁ := A + r * (p : ℤ) ^ 2) (x₂ := B)
      (t₁ := M) (t₂ := 0) (by linear_combination (p : ℤ) ^ 2 * hM) (by ring) (by
        rw [heA, h6χs, show 3 * M = m * s - r by linarith, mul_add 2, h2A, hmn]
        rcases hr with h | h <;> rw [h] <;> ring))
    (shift_theta_pair_to p (e' := χs + (r * B - A) / 3) (x₁ := A) (x₂ := B + r * (p : ℤ) ^ 2)
      (t₁ := K) (t₂ := M) (by linear_combination (p : ℤ) ^ 2 * hK)
      (by linear_combination (p : ℤ) ^ 2 * hM) (by
        rw [heBA, mul_add 6, h6δ, h6χs, hK.symm, show 3 * M = m * s - r by linarith, mul_add 2,
          h2A, h2B, hmn]; rcases hr with h | h <;> rw [h] <;> ring))
    (shift_theta_pair_to p (e' := χs + (r' * B - A) / 3) (x₁ := A) (x₂ := B + r' * (p : ℤ) ^ 2)
      (t₁ := 0) (t₂ := -(N + 1)) (by ring) (by linear_combination -(p : ℤ) ^ 2 * hN) (by
        rw [heBA, mul_add 6, h6ξ, h6χs, show 3 * -(N + 1) = -(n * s + r') by linarith, mul_add 2,
          h2A, h2B, hmn]; dsimp only [r']; rcases hr with h | h <;> rw [h] <;> ring))
    (shift_theta_pair_to p (e' := χs + (r' - 1) * (A / 3)) (x₁ := A + r' * (p : ℤ) ^ 2) (x₂ := B)
      (t₁ := -(N + 1)) (t₂ := K) (by linear_combination -(p : ℤ) ^ 2 * hN)
      (by linear_combination (p : ℤ) ^ 2 * hK) (by
        rw [heA, mul_add 6, mul_add 6, h6δ, h6ξ, h6χs,
          show 3 * -(N + 1) = -(n * s + r') by linarith, hK.symm, mul_add 2, h2A, h2B, hmn]
        dsimp only [r']; rcases hr with h | h <;> rw [h] <;> ring))).trans ?_
  dsimp only [r']; rcases hr with h | h
  · rw [h, show (3 : ℤ) - 1 = 2 from rfl, show (2 : ℤ) - 1 = 1 from rfl,
      show (1 : ℤ) - 1 = 0 from rfl]; simp only [zero_mul, one_mul, add_zero]; ring
  · rw [h, show (3 : ℤ) - 2 = 1 from rfl, show (2 : ℤ) - 1 = 1 from rfl,
      show (1 : ℤ) - 1 = 0 from rfl]; simp only [zero_mul, one_mul, add_zero]; ring
/-- Formal $p$-dissection in `ℤ⸨X⸩` for $p \equiv 5 \pmod{12}$ and $m \equiv -n \pmod 3$. -/
theorem quintuplePairSeries_dissect_five_mod_twelve_neg (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 5) {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hmod3 : m ≡ -n [ZMOD 3]) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b : ℤ) :
    quintuplePairSeries p m n b = ∑ k ∈ Finset.range (p : ℕ),
      single (paramChi p m n b (paramS p m μ) k) 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ)
        (paramAlpha p m n b k / 3) ((paramBeta p m n k - n * paramS p m μ * (p : ℤ) ^ 2) / 3)
        (p ^ 2) := by
  rw [quintuplePairSeries_eq_sum_rComponentTerm p hp (by omega) hmn hμ b]
  exact Finset.sum_congr rfl fun k _ ↦ rComponentTerm_eq_winquist_neg p hp12 hmn hmod3 hμ b k
/-- Formal $p$-dissection in `ℤ⸨X⸩` for $p \equiv 5 \pmod{12}$ and $m \equiv n \pmod 3$. -/
theorem quintuplePairSeries_dissect_five_mod_twelve_pos (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 5) {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hmod3 : m ≡ n [ZMOD 3]) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b : ℤ) :
    quintuplePairSeries p m n b = ∑ k ∈ Finset.range (p : ℕ),
      single (paramChiStar p m n b (paramS p m μ) k) 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ)
        (paramBeta p m n k / 3) ((paramAlpha p m n b k - m * paramS p m μ * (p : ℤ) ^ 2) / 3)
        (p ^ 2) := by
  rw [quintuplePairSeries_eq_sum_rComponentTerm p hp (by omega) hmn hμ b]
  exact Finset.sum_congr rfl fun k _ ↦ rComponentTerm_eq_winquist_pos p hp12 hmn hmod3 hμ b k
/-- Formal $r$-component Winquist formula for $p \equiv 5 \pmod{12}$ and $m \equiv -n \pmod 3$. -/
theorem dissectComponent_quintuplePairSeries_five_mod_twelve_neg (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 5) {m n μ b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hmod3 : m ≡ -n [ZMOD 3]) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)])
    (hb : ¬ ((p : ℕ) : ℤ) ∣ b) (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    dissectComponent p r (quintuplePairSeries p m n b) =
      single (paramChi p m n b (paramS p m μ) κ) 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ)
        (paramAlpha p m n b κ / 3) ((paramBeta p m n κ - n * paramS p m μ * (p : ℤ) ^ 2) / 3)
        (p ^ 2) := by
  rw [dissectComponent_quintuplePairSeries_eq_rComponentTerm p hp (by omega) hmn hμ hb hκ,
    rComponentTerm_eq_winquist_neg p hp12 hmn hmod3 hμ b κ]
/-- Formal $r$-component Winquist formula for $p \equiv 5 \pmod{12}$ and $m \equiv n \pmod 3$. -/
theorem dissectComponent_quintuplePairSeries_five_mod_twelve_pos (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 5) {m n μ b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hmod3 : m ≡ n [ZMOD 3]) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)])
    (hb : ¬ ((p : ℕ) : ℤ) ∣ b) (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    dissectComponent p r (quintuplePairSeries p m n b) =
      single (paramChiStar p m n b (paramS p m μ) κ) 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ)
        (paramBeta p m n κ / 3) ((paramAlpha p m n b κ - m * paramS p m μ * (p : ℤ) ^ 2) / 3)
        (p ^ 2) := by
  rw [dissectComponent_quintuplePairSeries_eq_rComponentTerm p hp (by omega) hmn hμ hb hκ,
    rComponentTerm_eq_winquist_pos p hp12 hmn hmod3 hμ b κ]
private lemma hasAbs_single_winquist {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (e A B : ℤ) :
    HasAbsLaurentSum (single e 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) A B (p ^ 2)) q
      (q ^ e * winquistProd (-q ^ A) (-q ^ B) (q ^ ((p : ℕ) ^ 2))) := by
  have hw := hasAbsLaurentSum_winquistSeries hq hq0 (-1 : ℤˣ) (-1 : ℤˣ) A B (p ^ 2)
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul,
    show ((p ^ 2 : ℕ+) : ℕ) = (p : ℕ) ^ 2 by push_cast; rfl] at hw
  exact hasAbsLaurentSum_mul hq0 (by simpa using hasAbsLaurentSum_single e 1 q) hw
/-- Complex $p$-dissection of $Q(q^{b m}, q^p) Q(q^{b n}, q^p)$ when $m \equiv -n \pmod 3$. -/
theorem quintupleProd_dissect_five_mod_twelve_neg {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ -n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b : ℤ) :
    quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) * quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ paramChi p m n b (paramS p m μ) k *
        winquistProd (-q ^ (paramAlpha p m n b k / 3))
          (-q ^ ((paramBeta p m n k - n * paramS p m μ * (p : ℤ) ^ 2) / 3)) (q ^ ((p : ℕ) ^ 2)) :=
  (quintuplePairSeries_dissect_five_mod_twelve_neg p hp hp12 hmn hmod3 hμ b ▸
    hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b).2.unique
    (hasAbsLaurentSum_sum (Finset.range (p : ℕ)) fun _ _ ↦ hasAbs_single_winquist hq hq0 p _ _ _).2
/-- Complex $p$-dissection of $Q(q^{b m}, q^p) Q(q^{b n}, q^p)$ when $m \equiv n \pmod 3$. -/
theorem quintupleProd_dissect_five_mod_twelve_pos {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b : ℤ) :
    quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) * quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ paramChiStar p m n b (paramS p m μ) k *
        winquistProd (-q ^ (paramBeta p m n k / 3))
          (-q ^ ((paramAlpha p m n b k - m * paramS p m μ * (p : ℤ) ^ 2) / 3))
          (q ^ ((p : ℕ) ^ 2)) :=
  (quintuplePairSeries_dissect_five_mod_twelve_pos p hp hp12 hmn hmod3 hμ b ▸
    hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b).2.unique
    (hasAbsLaurentSum_sum (Finset.range (p : ℕ)) fun _ _ ↦ hasAbs_single_winquist hq hq0 p _ _ _).2
/-- Explicit-exponent complex Winquist $p$-dissection when $m \equiv -n \pmod 3$. -/
theorem quintupleProd_dissect_five_mod_twelve_intro {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)])
    (hmod3 : m ≡ -n [ZMOD 3]) (b : ℤ) :
    let s : ℤ := (3 * m * μ - 1) / (p : ℤ)
    let α : ℕ → ℤ := fun k ↦
      3 * (k : ℤ) * m * (p : ℤ) + 3 * b * (p : ℤ) + (3 * (p : ℤ) - m - n) * (p : ℤ) / 2
    let β : ℕ → ℤ := fun k ↦ 3 * (k : ℤ) * n * (p : ℤ) + (3 * (p : ℤ) + m - n) * (p : ℤ) / 2
    let χ : ℕ → ℤ := fun k ↦ 3 * b * (k : ℤ) * m + (p : ℤ) * ((k : ℤ) * (3 * (k : ℤ) - 1) / 2 +
      (1 - n * s) * (6 * (k : ℤ) * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * s))) / 6)
    quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) * quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ χ k * winquistProd (-q ^ (α k / 3))
        (-q ^ ((β k - n * s * (p : ℤ) ^ 2) / 3)) (q ^ ((p : ℕ) ^ 2)) := by
  dsimp only; rw [quintupleProd_dissect_five_mod_twelve_neg hq hq0 p hp hp12 hmn hmod3 hμ b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← paramS_def, ← paramBeta_def,
    show 3 * (k : ℤ) * m * (p : ℤ) + 3 * b * (p : ℤ) + (3 * (p : ℤ) - m - n) * (p : ℤ) / 2 =
      paramAlpha p m n b k by rw [paramAlpha_def]; ring,
    show 3 * b * (k : ℤ) * m + (p : ℤ) * ((k : ℤ) * (3 * (k : ℤ) - 1) / 2 +
      (1 - n * paramS p m μ) *
        (6 * (k : ℤ) * n + ((p : ℤ) + m - n * (1 + (p : ℤ) * paramS p m μ))) / 6) =
      paramChi p m n b (paramS p m μ) k by rw [paramChi_def, paramGamma_def]; ring]
private lemma tsum_rComponent_of_dissect {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+)
    {m n b r e A B : ℤ} (hdis : dissectComponent p r (quintuplePairSeries p m n b) =
      single e 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) A B (p ^ 2)) :
    (∑' t : ℤ, (coeffA p m n b ((p : ℤ) * t + r) : ℂ) * q ^ ((p : ℤ) * t + r)) =
      q ^ e * winquistProd (-q ^ A) (-q ^ B) (q ^ ((p : ℕ) ^ 2)) := by
  have h1 := hasAbsLaurentSum_dissectComponent p r
    (hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b)
  simp_rw [coeff_quintuplePairSeries] at h1; rw [hdis] at h1
  exact h1.2.unique (hasAbs_single_winquist hq hq0 p e A B).2
/-- Analytic $r$-component Winquist formula over `ℂ` when $m \equiv -n \pmod 3$. -/
theorem tsum_rComponent_five_mod_twelve_neg {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5) {m n μ b r κ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ -n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (hb : ¬ ((p : ℕ) : ℤ) ∣ b)
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    (∑' t : ℤ, (coeffA p m n b ((p : ℤ) * t + r) : ℂ) * q ^ ((p : ℤ) * t + r)) =
      q ^ paramChi p m n b (paramS p m μ) κ * winquistProd (-q ^ (paramAlpha p m n b κ / 3))
        (-q ^ ((paramBeta p m n κ - n * paramS p m μ * (p : ℤ) ^ 2) / 3)) (q ^ ((p : ℕ) ^ 2)) :=
  tsum_rComponent_of_dissect hq hq0 p
    (dissectComponent_quintuplePairSeries_five_mod_twelve_neg p hp hp12 hmn hmod3 hμ hb hκ)
/-- Analytic $r$-component Winquist formula over `ℂ` when $m \equiv n \pmod 3$. -/
theorem tsum_rComponent_five_mod_twelve_pos {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5) {m n μ b r κ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (hb : ¬ ((p : ℕ) : ℤ) ∣ b)
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    (∑' t : ℤ, (coeffA p m n b ((p : ℤ) * t + r) : ℂ) * q ^ ((p : ℤ) * t + r)) =
      q ^ paramChiStar p m n b (paramS p m μ) κ * winquistProd (-q ^ (paramBeta p m n κ / 3))
        (-q ^ ((paramAlpha p m n b κ - m * paramS p m μ * (p : ℤ) ^ 2) / 3))
        (q ^ ((p : ℕ) ^ 2)) :=
  tsum_rComponent_of_dissect hq hq0 p
    (dissectComponent_quintuplePairSeries_five_mod_twelve_pos p hp hp12 hmn hmod3 hμ hb hκ)
/-! ### Part 3: Vanishing Arithmetic Progressions, Erratum 2 Witness, and $p = 17$ Example -/
private lemma isCoprime_two_and_three_of_mod_twelve {p : ℕ} (hp12 : p % 12 = 5) :
    IsCoprime (p : ℤ) 2 ∧ IsCoprime (p : ℤ) 3 :=
  ⟨⟨1, -((p : ℤ) / 2), by omega⟩, ⟨-1, ((p : ℤ) + 1) / 3, by omega⟩⟩
private lemma dvd_p2_div3 {p : ℕ+} (hp3 : IsCoprime ((p : ℕ) : ℤ) 3) {X : ℤ}
    (h3 : (3 : ℤ) ∣ X) (hp2 : (p : ℤ) ^ 2 ∣ X) : ((p ^ 2 : ℕ+) : ℤ) ∣ X / 3 := by
  rw [show ((p ^ 2 : ℕ+) : ℤ) = (p : ℤ) ^ 2 by push_cast; rfl]
  exact hp3.pow_left.dvd_of_dvd_mul_left (by rw [Int.mul_ediv_cancel' h3]; exact hp2)
private lemma coeffA_vanishing_mBar (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5)
    {m n mBar w : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmBar : m * mBar ≡ 1 [ZMOD (p : ℕ)])
    (hw : 2 * w ≡ m + n [ZMOD (p : ℕ)]) (b t : ℤ) :
    coeffA p m n b ((p : ℤ) * t + b * w * (1 - 3 * b * mBar)) = 0 := by
  by_cases hpb : ((p : ℕ) : ℤ) ∣ b
  · rw [coeffA_def, quintuplePairSeries_eq_zero_of_dvd p m n hpb, HahnSeries.coeff_zero]
  · set r : ℤ := b * w * (1 - 3 * b * mBar); obtain ⟨μ, hμ⟩ := exists_mu_modEq hp (by omega) hmn
    set κ : ℤ := μ * w * (1 - 3 * b * mBar)
    have hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)] := by
      simpa only [show 3 * b * κ * m = (3 * m * μ) * r by dsimp [κ, r]; ring, one_mul] using
        hμ.mul (Int.ModEq.refl r)
    have hpZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hndvd_m := not_dvd_left_of_sq_add_sq_eq_prime hp hmn
    have ⟨hp2_cop, hp3_cop⟩ := isCoprime_two_and_three_of_mod_twelve hp12
    have h2m : (p : ℤ) ∣ 2 * (3 * b - m + 3 * κ * (m - n)) := by
      have h3m_eq : m * (m * (2 * (3 * b - m + 3 * κ * (m - n)))) ≡ 0 [ZMOD (p : ℕ)] := by
        rw [show m * (m * (2 * (3 * b - m + 3 * κ * (m - n)))) = 6 * b * m ^ 2 - 2 * m ^ 3 +
            (3 * m * μ) * (2 * w) * (m - 3 * b * (m * mBar)) * (m - n) by dsimp only [κ]; ring]
        refine ((Int.ModEq.refl _).add (((hμ.mul hw).mul ((Int.ModEq.refl _).sub
          ((Int.ModEq.refl _).mul hmBar))).mul (Int.ModEq.refl _))).trans ?_
        rw [show 6 * b * m ^ 2 - 2 * m ^ 3 + 1 * (m + n) * (m - 3 * b * 1) * (m - n) =
            (3 * b - m) * (m ^ 2 + n ^ 2) by ring, ← hmn]
        exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      exact (hpZ.dvd_mul.mp ((hpZ.dvd_mul.mp (Int.modEq_zero_iff_dvd.mp h3m_eq)).resolve_left
        hndvd_m)).resolve_left hndvd_m
    obtain ⟨q, hq⟩ : (p : ℤ) ^ 2 ∣ paramAlpha p m n b κ - paramBeta p m n κ := by
      obtain ⟨q, hq⟩ := hp2_cop.dvd_of_dvd_mul_left h2m
      have h2 : 2 * (paramAlpha p m n b κ - paramBeta p m n κ) = 2 * ((p : ℤ) ^ 2 * q) := by
        linear_combination two_mul_paramAlpha hmn b κ - two_mul_paramBeta hmn κ + 2 * (p : ℤ) * hq
      exact ⟨q, by omega⟩
    have hzero {X Y : ℤ} (hX3 : (3 : ℤ) ∣ X) (hY3 : (3 : ℤ) ∣ Y) (hXY : (p : ℤ) ^ 2 ∣ X - Y) :
        winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (X / 3) (Y / 3) (p ^ 2) = 0 := by
      have hsub : X / 3 - Y / 3 = (X - Y) / 3 := by
        obtain ⟨a, rfl⟩ := hX3; obtain ⟨c, rfl⟩ := hY3; omega
      exact LaurentSeries.winquistSeries_eq_zero_of_dvd_sub
        (hsub ▸ dvd_p2_div3 hp3_cop (dvd_sub hX3 hY3) hXY)
    have hcomp0 : dissectComponent p r (quintuplePairSeries p m n b) = 0 := by
      rcases modEq_three_neg_or_pos hp12 hmn with hmod3 | hmod3
      · rw [dissectComponent_quintuplePairSeries_five_mod_twelve_neg p hp hp12 hmn hmod3 hμ hpb hκ,
          hzero (three_dvd_paramAlpha hmn hmod3 b κ) (three_dvd_paramBeta_sub hp12 hmn hmod3 hμ κ)
            ⟨q + n * paramS p m μ, by linear_combination hq⟩, mul_zero]
      · rw [dissectComponent_quintuplePairSeries_five_mod_twelve_pos p hp hp12 hmn hmod3 hμ hpb hκ,
          hzero (three_dvd_paramBeta hmn hmod3 κ) (three_dvd_paramAlpha_sub hp12 hmn hmod3 hμ b κ)
            ⟨m * paramS p m μ - q, by linear_combination -hq⟩, mul_zero]
    rw [coeffA_def]
    exact (LaurentSeries.dissectComponent_eq_zero_iff p r (quintuplePairSeries p m n b)).mp hcomp0 t
/-- Vanishing arithmetic progressions for $a_t$ when $p \equiv 5 \pmod{12}$ and $p = m^2 + n^2$. -/
theorem coeffA_vanishing_five_mod_twelve (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5)
    {m n mBar nBar w : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmBar : m * mBar ≡ 1 [ZMOD (p : ℕ)])
    (hnBar : n * nBar ≡ 1 [ZMOD (p : ℕ)]) (hw : 2 * w ≡ m + n [ZMOD (p : ℕ)]) (b t : ℤ) :
    coeffA p m n b ((p : ℤ) * t + b * w * (1 - 3 * b * mBar)) = 0 ∧
      coeffA p m n b ((p : ℤ) * t + b * w * (1 - 3 * b * nBar)) = 0 :=
  ⟨coeffA_vanishing_mBar p hp hp12 hmn hmBar hw b t, coeffA_comm p m n b _ ▸
    coeffA_vanishing_mBar p hp hp12 (by linarith) hnBar (by simpa [add_comm] using hw) b t⟩
/-- Vanishing example at $p = 17 = 4^2 + 1^2$, $b = 2$: $a_{17 t + 6} = a_{17 t + 9} = 0$. -/
theorem coeffA_vanishing_example_17 (t : ℤ) :
    coeffA 17 4 1 2 (17 * t + 6) = 0 ∧ coeffA 17 4 1 2 (17 * t + 9) = 0 := by
  have h := coeffA_vanishing_five_mod_twelve 17 (by decide) (by decide) (m := 4) (n := 1)
    (mBar := -4) (nBar := 1) (w := 11) (by decide) (by decide) (by decide) (by decide) 2
  have h1 := (h (t - 32)).1; have h2 := (h (t + 7)).2
  rw [show ((17 : ℕ+) : ℤ) = 17 from rfl] at h1 h2
  exact ⟨by rwa [show (17 : ℤ) * (t - 32) + 2 * 11 * (1 - 3 * 2 * (-4)) = 17 * t + 6 by ring] at h1,
    by rwa [show (17 : ℤ) * (t + 7) + 2 * 11 * (1 - 3 * 2 * 1) = 17 * t + 9 by ring] at h2⟩
private lemma quintuple5_coeff_eq_sum {x n : ℤ} (hx1 : 1 ≤ x) (hx3 : x ≤ 3) (hn : n ≤ 0) :
    (quintupleSeries (R := ℤ) x 5).coeff n = ∑ k ∈ Finset.Icc (-2 : ℤ) 2,
      ((if 5 * (k * (3 * k - 1) / 2) + 3 * k * x = n then (1 : ℤ) else 0) -
        (if 5 * (k * (3 * k - 1) / 2) + (3 * k + 1) * x + k * 5 = n then 1 else 0)) := by
  rw [LaurentSeries.coeff_quintupleSeries_eq_finsum,
    finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-2) 2)]
  · rfl
  · intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot; apply hk; rw [show ((5 : ℕ+) : ℤ) = 5 from rfl]
    have hp2 : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := Int.mul_ediv_cancel' (by
      rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
      exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _))
    rcases (by omega : k ≤ -3 ∨ 3 ≤ k) with h | h <;>
      (rw [ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self])
/-- Bilateral Laurent counterexample at $p = 5 = 2^2 + 1^2$, $b = 3$: $a_{-9} = -1 \ne 0$. -/
theorem coeffA_neg_counterexample_five_mod_twelve :
    coeffA 5 2 1 3 (-9) = -1 ∧ ∃ t : ℤ, t < 0 ∧ coeffA 5 2 1 3 t ≠ 0 := by
  have hsup (x L : ℤ) (hx1 : 1 ≤ x) (hx3 : x ≤ 3) (hL : L ≤ 0) (hchk : ∀ k ∈ Finset.Icc (-2 : ℤ) 2,
      L ≤ 5 * (k * (3 * k - 1) / 2) + 3 * k * x ∧
        L ≤ 5 * (k * (3 * k - 1) / 2) + (3 * k + 1) * x + k * 5) (a : ℤ)
      (ha : (quintupleSeries (R := ℤ) x 5).coeff a ≠ 0) : L ≤ a := by
    by_contra hlt; apply ha; rw [quintuple5_coeff_eq_sum hx1 hx3 (by omega)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have ⟨h1, h2⟩ := hchk k hk; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  have h1 : coeffA 5 2 1 3 (-9) = -1 := by
    rw [coeffA_def, quintuplePairSeries_def, show (3 : ℤ) * 2 = 1 + 1 * ((5 : ℕ+) : ℤ) by decide,
      show (3 : ℤ) * 1 = 3 by decide, LaurentSeries.quintupleSeries_shift,
      show -(3 * 1 * 1 + ((5 : ℕ+) : ℤ) * (1 * (3 * 1 - 1) / 2)) = -8 by decide,
      mul_assoc, HahnSeries.coeff_single_mul, one_mul, show (-9 : ℤ) - -8 = -1 by decide,
      LaurentSeries.coeff_mul_eq_sum_Icc _ _ 0 (-1) (-1)
        (hsup 1 0 (by decide) (by decide) (by decide) (by decide))
        (hsup 3 (-1) (by decide) (by decide) (by decide) (by decide))]
    simp only [sub_neg_eq_add, neg_add_cancel, Finset.Icc_self, Finset.sum_singleton, sub_zero]
    rw [quintuple5_coeff_eq_sum (by decide) (by decide) (by decide),
      quintuple5_coeff_eq_sum (by decide) (by decide) (by decide)]; decide
  exact ⟨h1, -9, by decide, by rw [h1]; decide⟩
/-! ### Part 4: Parity Congruences, $p = 17$ Example, and Erratum 3 Tuples -/
/-- Parity congruences for $a_t$ when $p \equiv 5 \pmod{12}$ and $2 w \equiv m + n \pmod p$. -/
theorem two_dvd_coeffA_five_mod_twelve (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5)
    {m n w : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hw : 2 * w ≡ m + n [ZMOD (p : ℕ)]) (b t : ℤ) :
    (2 : ℤ) ∣ coeffA p m n b ((p : ℤ) * t + b * w) ∧
      (2 : ℤ) ∣ coeffA p m n b ((p : ℤ) * t + b * (w - 3 * b)) := by
  by_cases hpb : ((p : ℕ) : ℤ) ∣ b
  · simp [coeffA_def, quintuplePairSeries_eq_zero_of_dvd p m n hpb]
  · obtain ⟨μ, hμ⟩ := exists_mu_modEq hp (by omega) hmn
    obtain ⟨cμ, hcμ⟩ := Int.modEq_iff_dvd.mp hμ; obtain ⟨cw, hcw⟩ := Int.modEq_iff_dvd.mp hw
    have hpZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hndvd_m := not_dvd_left_of_sq_add_sq_eq_prime hp hmn
    have ⟨hp2_cop, hp3_cop⟩ := isCoprime_two_and_three_of_mod_twelve hp12
    have hcoeff (r e A B : ℤ) (hd : dissectComponent p r (quintuplePairSeries p m n b) =
        single e 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) A B (p ^ 2))
        (h2 : ∀ k : ℤ, (2 : ℤ) ∣ (winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) A B (p ^ 2)).coeff k) :
        (2 : ℤ) ∣ coeffA p m n b ((p : ℤ) * t + r) := by
      have h := h2 ((p : ℤ) * t + r - e)
      rwa [← one_mul ((winquistSeries _ _ _ _ _).coeff _), ← HahnSeries.coeff_single_mul, ← hd,
        LaurentSeries.coeff_dissectComponent, show (p : ℤ) * t + r - r = (p : ℤ) * t by ring,
        ite_eq_left (dvd_mul_right _ _), coeff_quintuplePairSeries] at h
    have hκ_mk (c : ℤ) : 3 * b * (μ * c) * m ≡ b * c [ZMOD (p : ℕ)] :=
      Int.modEq_iff_dvd.mpr ⟨b * c * cμ, by linear_combination b * c * hcμ⟩
    constructor
    · set κ₁ : ℤ := μ * w
      have hm_dvd : (p : ℤ) ∣ m * (6 * κ₁ * n + (m - n)) := ⟨-(2 * w * cμ + cw) * n + 1, by
        dsimp only [κ₁]; linear_combination -2 * w * n * hcμ - n * hcw + hmn.symm⟩
      obtain ⟨q, hq⟩ := (hpZ.dvd_mul.mp hm_dvd).resolve_left hndvd_m
      have hβ_p2 : (p : ℤ) ^ 2 ∣ paramBeta p m n κ₁ := hp2_cop.pow_left.dvd_of_dvd_mul_left
        ⟨q + 3, by rw [two_mul_paramBeta hmn κ₁]; linear_combination (p : ℤ) * hq⟩
      rcases modEq_three_neg_or_pos hp12 hmn with hmod3 | hmod3
      · exact hcoeff _ _ _ _ (dissectComponent_quintuplePairSeries_five_mod_twelve_neg p hp hp12
          hmn hmod3 hμ hpb (hκ_mk w)) (LaurentSeries.two_dvd_coeff_winquistSeries_of_dvd_right
          (dvd_p2_div3 hp3_cop (three_dvd_paramBeta_sub hp12 hmn hmod3 hμ κ₁)
            (dvd_sub hβ_p2 ⟨n * paramS p m μ, by ring⟩)))
      · exact hcoeff _ _ _ _ (dissectComponent_quintuplePairSeries_five_mod_twelve_pos p hp hp12
          hmn hmod3 hμ hpb (hκ_mk w)) (LaurentSeries.two_dvd_coeff_winquistSeries_of_dvd_left
          (dvd_p2_div3 hp3_cop (three_dvd_paramBeta hmn hmod3 κ₁) hβ_p2))
    · set κ₂ : ℤ := μ * (w - 3 * b)
      have hα_p2 : (p : ℤ) ^ 2 ∣ paramAlpha p m n b κ₂ := hp2_cop.pow_left.dvd_of_dvd_mul_left
        ⟨-(2 * w - 6 * b) * cμ - cw + 3, by
          rw [two_mul_paramAlpha hmn b κ₂]; dsimp only [κ₂]
          linear_combination -(p : ℤ) * (2 * w - 6 * b) * hcμ - (p : ℤ) * hcw⟩
      rcases modEq_three_neg_or_pos hp12 hmn with hmod3 | hmod3
      · exact hcoeff _ _ _ _ (dissectComponent_quintuplePairSeries_five_mod_twelve_neg p hp hp12
          hmn hmod3 hμ hpb (hκ_mk _)) (LaurentSeries.two_dvd_coeff_winquistSeries_of_dvd_left
          (dvd_p2_div3 hp3_cop (three_dvd_paramAlpha hmn hmod3 b κ₂) hα_p2))
      · exact hcoeff _ _ _ _ (dissectComponent_quintuplePairSeries_five_mod_twelve_pos p hp hp12
          hmn hmod3 hμ hpb (hκ_mk _)) (LaurentSeries.two_dvd_coeff_winquistSeries_of_dvd_right
          (dvd_p2_div3 hp3_cop (three_dvd_paramAlpha_sub hp12 hmn hmod3 hμ b κ₂)
            (dvd_sub hα_p2 ⟨m * paramS p m μ, by ring⟩)))
/-- Concrete parity example at $p = 17 = 4^2 + 1^2$, $b = 2$: $a_{17 t + 5}, a_{17 t + 10}$ even. -/
theorem two_dvd_coeffA_example_17 (t : ℤ) :
    (2 : ℤ) ∣ coeffA 17 4 1 2 (17 * t + 5) ∧ (2 : ℤ) ∣ coeffA 17 4 1 2 (17 * t + 10) := by
  have h := two_dvd_coeffA_five_mod_twelve 17 (by decide) (by decide) (m := 4) (n := 1) (w := 11)
    (by decide) (by decide) 2
  have h1 := (h (t - 1)).1; have h2 := (h t).2; rw [show ((17 : ℕ+) : ℤ) = 17 from rfl] at h1 h2
  exact ⟨by rwa [show (17 : ℤ) * (t - 1) + 2 * 11 = 17 * t + 5 by ring] at h1,
    by rwa [show (17 : ℤ) * t + 2 * (11 - 3 * 2) = 17 * t + 10 by ring] at h2⟩
private def theta51Coeff (x M : ℤ) : ℤ :=
  ∑ j ∈ Finset.Icc (-2 : ℤ) 2, if j * x + 51 * (j * (j - 1) / 2) = M then 1 else 0
private lemma coeff_theta51 {x M : ℤ} (hx0 : 0 ≤ x) (hx1 : x ≤ 45) (hM : M ≤ 10) :
    (thetaBracket (-1 : ℤˣ) x 51).coeff M = theta51Coeff x M := by
  rw [theta51Coeff, LaurentSeries.coeff_thetaBracket,
    finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-2) 2)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((51 : ℕ+) : ℤ) = 51 from rfl, show -(-1 : ℤˣ) = 1 by decide, one_zpow, Units.val_one]
  · intro j hj; rw [Function.mem_support] at hj; rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot; apply hj; rw [ite_eq_right]; intro heq
    rw [show ((51 : ℕ+) : ℤ) = 51 from rfl] at heq
    have ht := Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd
    rcases (by omega : j ≤ -3 ∨ 3 ≤ j) with hj | hj <;> nlinarith
private def theta51Mul (x₁ x₂ N : ℤ) : ℤ :=
  ∑ a ∈ Finset.Icc 0 N, theta51Coeff x₁ a * theta51Coeff x₂ (N - a)
private lemma coeff_theta51_mul {x₁ x₂ N : ℤ}
    (hx : 0 ≤ x₁ ∧ x₁ ≤ 45 ∧ 0 ≤ x₂ ∧ x₂ ≤ 45 := by decide) (hN : N ≤ 10 := by omega) :
    (thetaBracket (-1 : ℤˣ) x₁ 51 * thetaBracket (-1 : ℤˣ) x₂ 51).coeff N = theta51Mul x₁ x₂ N := by
  have hsup {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x ≤ 45) (a : ℤ)
      (ha : (thetaBracket (-1 : ℤˣ) x 51).coeff a ≠ 0) : 0 ≤ a := by
    by_contra hlt; apply ha; rw [coeff_theta51 hx0 hx1 (by omega), theta51Coeff]
    refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun heq ↦ ?_
    fin_cases hj <;> (simp at heq; omega)
  rw [theta51Mul, LaurentSeries.coeff_mul_eq_sum_Icc _ _ 0 0 N (hsup hx.1 hx.2.1)
    (hsup hx.2.2.1 hx.2.2.2), sub_zero]
  refine Finset.sum_congr rfl fun a ha ↦ ?_; have := Finset.mem_Icc.mp ha
  rw [coeff_theta51 hx.1 hx.2.1 (by omega), coeff_theta51 hx.2.2.1 hx.2.2.2 (by omega)]
private lemma dissect_dissectComponent (p : ℕ+) (r : ℤ) (f : ℤ⸨X⸩) :
    dissect p r (dissectComponent p r f) = dissect p r f := by
  ext k; rw [LaurentSeries.coeff_dissect, LaurentSeries.coeff_dissect,
    LaurentSeries.coeff_dissectComponent, add_sub_cancel_right, ite_eq_left (dvd_mul_right _ _)]
private lemma dissect_17_winquist (r κ u v t₁ t₂ e : ℤ) (hκ : 3 * 2 * κ * 4 ≡ r [ZMOD (17 : ℕ)])
    (hu : paramBeta 17 4 1 κ / 3 = 17 * (u + t₁ * 17))
    (hv : (paramAlpha 17 4 1 2 κ - 4 * 7 * (17 : ℤ) ^ 2) / 3 = 17 * (v + t₂ * 17))
    (he : paramChiStar 17 4 1 2 7 κ - 17 * (3 * t₁ * u + 3 * t₂ * v +
      51 * (t₁ * (t₁ - 1) / 2 + t₂ * (t₂ - 1) / 2) + 17 * t₂) = 17 * e + r) :
    dissect 17 r (quintuplePairSeries 17 4 1 2) =
      single e 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v 17 := by
  have hcomp := dissectComponent_quintuplePairSeries_five_mod_twelve_pos 17 (by decide) (by decide)
    (m := 4) (n := 1) (μ := 10) (b := 2) (r := r) (κ := κ) (by decide) (by decide) (by decide)
    (by decide) hκ
  have hs : paramS 17 4 10 = 7 := by rw [paramS_def]; decide
  rw [show ((17 : ℕ+) : ℕ) = 17 from rfl, hs, show ((17 : ℕ) : ℤ) = 17 from rfl, hu, hv] at hcomp
  have hexp : winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (17 * (u + t₁ * 17)) (17 * (v + t₂ * 17))
      (17 ^ 2) = LaurentSeries.expand ℤ 17
        (winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (u + t₁ * 17) (v + t₂ * 17) 17) := by
    rw [LaurentSeries.winquistSeries_expand]; rfl
  have hsh : winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (u + t₁ * 17) (v + t₂ * 17) 17 =
      single (-(3 * t₁ * u + 3 * t₂ * v + 51 * (t₁ * (t₁ - 1) / 2 + t₂ * (t₂ - 1) / 2) +
        17 * t₂)) 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v 17 := by
    rw [show (17 : ℤ) = ((17 : ℕ+) : ℤ) from rfl, LaurentSeries.winquistSeries_shift_left,
      LaurentSeries.winquistSeries_shift_right, ← mul_assoc, HahnSeries.single_mul_single]
    have h1 (k : ℤ) : (-((-1 : ℤˣ) ^ 3)) ^ (-k) = (1 : ℤˣ) := by
      rw [show -((-1 : ℤˣ) ^ 3) = 1 by decide, one_zpow]
    rw [h1, h1, Units.val_one, mul_one]
    exact congrArg (fun m ↦ single m 1 * _) (by rw [show ((17 : ℕ+) : ℤ) = 17 from rfl]; ring)
  rw [hexp, hsh, map_mul, LaurentSeries.expand_single, ← mul_assoc, HahnSeries.single_mul_single,
    mul_one, show paramChiStar 17 4 1 2 7 κ + ((17 : ℕ+) : ℤ) * _ = 17 * e + r by
      rw [show ((17 : ℕ+) : ℤ) = 17 from rfl]; linarith] at hcomp
  rw [← dissect_dissectComponent 17 r, hcomp, LaurentSeries.dissect_single_mul_expand,
    ite_eq_left ⟨e, by rw [show ((17 : ℕ+) : ℤ) = 17 from rfl]; ring⟩,
    show (17 * e + r - r) / ((17 : ℕ+) : ℤ) = e by
      rw [add_sub_cancel_right, show ((17 : ℕ+) : ℤ) = 17 from rfl]
      exact Int.mul_ediv_cancel_left e (by decide)]
private lemma dissect_quintuplePairSeries_17_mod_5 : dissect 17 5 (quintuplePairSeries 17 4 1 2) =
    single 6 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) 0 2 17 :=
  dissect_17_winquist 5 8 0 2 1 (-7) 6 (by decide) (by rw [paramBeta_def]; decide)
    (by rw [paramAlpha_def]; decide) (by rw [paramChiStar_def, paramGamma_def]; decide)
private lemma dissect_quintuplePairSeries_17_mod_10 : dissect 17 10 (quintuplePairSeries 17 4 1 2) =
    winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) 8 0 17 := by
  simpa [HahnSeries.single_zero_one] using dissect_17_winquist 10 (-1) 8 0 0 (-9) 0 (by decide)
    (by rw [paramBeta_def]; decide) (by rw [paramAlpha_def]; decide)
    (by rw [paramChiStar_def, paramGamma_def]; decide)
private lemma winquist_17_def (u v : ℤ) : winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v 17 =
    thetaBracket (-1 : ℤˣ) (3 * u) 51 * thetaBracket (-1 : ℤˣ) (3 * v + 17) 51 -
      single v (-1 : ℤ) * (thetaBracket (-1 : ℤˣ) (3 * u) 51 *
        thetaBracket (-1 : ℤˣ) (3 * v + 34) 51) -
      single (u - v) (1 : ℤ) * (thetaBracket (-1 : ℤˣ) (3 * u + 17) 51 *
        thetaBracket (-1 : ℤˣ) (3 * v) 51) +
      single (2 * u - v) (-1 : ℤ) * (thetaBracket (-1 : ℤˣ) (3 * u + 34) 51 *
        thetaBracket (-1 : ℤˣ) (3 * v) 51) := by
  rw [LaurentSeries.winquistSeries_def, show (3 * 17 : ℕ+) = 51 by decide,
    show ((17 : ℕ+) : ℤ) = 17 from rfl, show (-1 : ℤˣ) ^ 3 = (-1 : ℤˣ) by decide,
    show ((-1 : ℤˣ) : ℤ) = -1 by decide, show ((-1 : ℤˣ) * (-1 : ℤˣ)⁻¹ : ℤˣ).val = 1 by decide,
    show ((-1 : ℤˣ) ^ 2 * (-1 : ℤˣ)⁻¹ : ℤˣ).val = -1 by decide]; norm_num only
private lemma coeff_winquist_17_0_2 (k : ℤ) (hk : k ≤ 4) :
    (winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) 0 2 17).coeff k =
      if k = -2 then -2 else if k = 0 then 2 else if k = 2 then 2 else if k = 4 then -2 else 0 := by
  rw [winquist_17_def]; norm_num only
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul]
  rw [show k - -2 = k + 2 by ring, coeff_theta51_mul, coeff_theta51_mul, coeff_theta51_mul,
    coeff_theta51_mul]
  by_cases hlt : k < -2
  · simp only [theta51Mul, Finset.Icc_eq_empty (by omega : ¬ 0 ≤ k),
      Finset.Icc_eq_empty (by omega : ¬ 0 ≤ k - 2), Finset.Icc_eq_empty (by omega : ¬ 0 ≤ k + 2),
      Finset.sum_empty, mul_zero, add_zero, sub_zero]; split_ifs <;> omega
  · have hkr := Finset.mem_Icc.mpr ⟨show -2 ≤ k by omega, hk⟩; fin_cases hkr <;> decide
private lemma coeff_winquist_17_8_0 (k : ℤ) (hk : k ≤ 10) :
    (winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) 8 0 17).coeff k =
      if k = 0 then 2 else if k = 8 then -2 else if k = 9 then -2 else 0 := by
  rw [winquist_17_def]; norm_num only
  have h58 : thetaBracket (-1 : ℤˣ) 58 51 = single (-7) 1 * thetaBracket (-1 : ℤˣ) 7 51 := by
    rw [show (58 : ℤ) = 7 + 1 * ((51 : ℕ+) : ℤ) by decide, LaurentSeries.thetaBracket_shift,
      show (-(-1 : ℤˣ)) ^ (-(1 : ℤ)) = (1 : ℤˣ) by decide, Units.val_one]
    exact congrArg (fun e ↦ single e 1 * _) (by decide)
  rw [h58, mul_assoc (single (-7) (1 : ℤ)), ← mul_assoc (single 16 (-1 : ℤ)),
    HahnSeries.single_mul_single, mul_one, show (16 : ℤ) + (-7) = 9 by decide]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, sub_zero]
  rw [coeff_theta51_mul, coeff_theta51_mul, coeff_theta51_mul, coeff_theta51_mul]
  by_cases hlt : k < 0
  · simp only [theta51Mul, Finset.Icc_eq_empty (by omega : ¬ 0 ≤ k),
      Finset.Icc_eq_empty (by omega : ¬ 0 ≤ k - 8), Finset.Icc_eq_empty (by omega : ¬ 0 ≤ k - 9),
      Finset.sum_empty, mul_zero, add_zero, sub_zero]; split_ifs <;> omega
  · have hkr := Finset.mem_Icc.mpr ⟨show (0 : ℤ) ≤ k by omega, hk⟩; fin_cases hkr <;> decide
private lemma list_ofFn_11_eq {f g : Fin 11 → ℤ} {L : List ℤ}
    (hfg : ∀ i : Fin 11, f i = g i) (hL : List.ofFn g = L) : List.ofFn f = L := by
  rw [← hL]; congr 1; funext i; exact hfg i
/-- First 11 coefficients $(a_{17 t + 5})_{0 \le t \le 10}$ at $p = 17, m = 4, n = 1, b = 2$. -/
theorem coeffA_example_17_mod_5_tuple :
    List.ofFn (fun t : Fin 11 ↦ coeffA 17 4 1 2 (17 * (t : ℤ) + 5)) =
      [0, 0, 0, 0, -2, 0, 2, 0, 2, 0, -2] := by
  refine list_ofFn_11_eq (g := fun t : Fin 11 ↦ if (t : ℕ) = 4 then -2 else if (t : ℕ) = 6 then 2
      else if (t : ℕ) = 8 then 2 else if (t : ℕ) = 10 then -2 else 0) (fun t ↦ ?_) (by decide)
  rw [coeffA_def, show (17 : ℤ) * (t : ℤ) + 5 = ((17 : ℕ+) : ℤ) * (t : ℤ) + 5 from rfl,
    ← LaurentSeries.coeff_dissect, dissect_quintuplePairSeries_17_mod_5,
    HahnSeries.coeff_single_mul, one_mul, coeff_winquist_17_0_2 ((t : ℤ) - 6) (by omega)]
  split_ifs <;> omega
/-- First 11 coefficients $(a_{17 t + 10})_{0 \le t \le 10}$ at $p = 17, m = 4, n = 1, b = 2$. -/
theorem coeffA_example_17_mod_10_tuple :
    List.ofFn (fun t : Fin 11 ↦ coeffA 17 4 1 2 (17 * (t : ℤ) + 10)) =
      [2, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0] := by
  refine list_ofFn_11_eq (g := fun t : Fin 11 ↦
      if (t : ℕ) = 0 then 2 else if (t : ℕ) = 8 then -2 else if (t : ℕ) = 9 then -2 else 0)
    (fun t ↦ ?_) (by decide)
  rw [coeffA_def, show (17 : ℤ) * (t : ℤ) + 10 = ((17 : ℕ+) : ℤ) * (t : ℤ) + 10 from rfl,
    ← LaurentSeries.coeff_dissect, dissect_quintuplePairSeries_17_mod_10,
    coeff_winquist_17_8_0 (t : ℤ) (by omega)]; split_ifs <;> omega
/-- Counterexamples showing the displayed $p = 17$ tuples are $(b_t)$ rather than $(a_t)$. -/
theorem coeffA_example_17_counterexample : coeffA 17 4 1 2 90 = 0 ∧ coeffA 17 4 1 2 90 ≠ -4 ∧
    coeffA 17 4 1 2 27 = 0 ∧ coeffA 17 4 1 2 27 ≠ 4 := by
  have h5 := congrArg (fun L ↦ L[5]?) coeffA_example_17_mod_5_tuple
  have h10 := congrArg (fun L ↦ L[1]?) coeffA_example_17_mod_10_tuple
  simp only [List.getElem?_ofFn, show (5 : ℕ) < 11 by decide, show (1 : ℕ) < 11 by decide,
    ↓reduceDIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h5 h10
  norm_num at h5 h10; exact ⟨h5, by omega, h10, by omega⟩
private def smallP : ℕ → ℤ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 7
  | 6 => 11 | 7 => 15 | 8 => 22 | 9 => 30 | 10 => 42 | _ => 0
private lemma card_partition_small (n : ℕ) (hn10 : n ≤ 10) :
    (Fintype.card (Nat.Partition n) : ℤ) = smallP n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [smallP]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hp : pentagonal 1 = 1 ∧ pentagonal (-1) = 2 ∧
          pentagonal 2 = 5 ∧ pentagonal (-2) = 7 := by simp [pentagonal_def]
      rw [Nat.Partition.card_partition_eq_sum_neg_negOnePow hn1]
      have hsub : (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) =
          ({1, -1, 2, -2} : Finset ℤ).filter (fun k ↦ pentagonal k ≤ n) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨_, _, hle⟩ ↦ ⟨?_, hle⟩, fun ⟨hk, hle⟩ ↦ ?_⟩
        · by_contra!; have := two_mul_natCast_pentagonal k
          rcases (by omega : k ≤ -3 ∨ 3 ≤ k) with hk | hk <;> nlinarith
        · rcases hk with rfl | rfl | rfl | rfl <;> simp only [hp] at hle ⊢ <;>
            exact ⟨⟨by omega, by omega⟩, by decide, hle⟩
      rw [hsub, Finset.sum_filter]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ -2 by decide,
        show (-1 : ℤ) ≠ 2 by decide, show (-1 : ℤ) ≠ -2 by decide, show (2 : ℤ) ≠ -2 by decide,
        or_self, not_false_eq_true, hp, Int.negOnePow_one,
        show Int.negOnePow (-1) = -1 by decide, show Int.negOnePow 2 = 1 by decide,
        show Int.negOnePow (-2) = 1 by decide, Units.val_neg, Units.val_one]
      rw [ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
        ih (n - 5) (by omega) (by omega), ih (n - 7) (by omega) (by omega)]
      interval_cases n <;> decide
private lemma coeffB_17_eval_small {r : ℤ} {F : ℤ⸨X⸩} {c : ℤ → ℤ}
    (hF : dissect 17 r (quintuplePairSeries 17 4 1 2) = F) (hc0 : ∀ a : ℤ, a < 0 → c a = 0)
    (hc : ∀ a : ℤ, a ≤ 10 → F.coeff a = c a) (k : ℕ) (hk : k ≤ 10) :
    coeffB 17 4 1 2 (17 * (k : ℤ) + r) = ∑ a ∈ Finset.range (k + 1), c a *
      ∑ i ∈ Finset.range (k - a + 1), smallP i * smallP (k - a - i) := by
  have hd : dissect 17 r (quintupleQuotientSeries 17 4 1 2) =
      F * (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) ^ 2 := by
    rw [quintupleQuotientSeries_def, ← map_pow, LaurentSeries.dissect_mul_expand, hF]
  have hsup (a : ℤ) (ha : F.coeff a ≠ 0) : 0 ≤ a := by
    by_contra hlt; exact ha ((hc a (by omega)).trans (hc0 a (by omega)))
  have hsup2 (b : ℤ) (hb : ((Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) ^ 2).coeff b ≠ 0) : 0 ≤ b := by
    by_contra hlt; apply hb; rw [sq, ← PowerSeries.coe_mul, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]; rintro ⟨m, hm⟩; have : (m : ℤ) = b := hm; omega
  rw [coeffB_def, show (17 : ℤ) * (k : ℤ) + r = ((17 : ℕ+) : ℤ) * (k : ℤ) + r from rfl,
    ← LaurentSeries.coeff_dissect, hd,
    LaurentSeries.coeff_mul_eq_sum_Icc _ _ 0 0 (k : ℤ) hsup hsup2, sub_zero,
    show Finset.Icc (0 : ℤ) (k : ℤ) = (Finset.range (k + 1)).image (Nat.cast : ℕ → ℤ) by
      ext z; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h0, _⟩ ↦ ⟨z.toNat, by omega, Int.toNat_of_nonneg h0⟩,
        fun ⟨n, _, _⟩ ↦ ⟨by omega, by omega⟩⟩,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [hc a (by omega), show (k : ℤ) - (a : ℤ) = ((k - a : ℕ) : ℤ) by omega, sq,
    ← PowerSeries.coe_mul, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine congrArg (c a * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.Partition.coeff_partitionSeries, Nat.Partition.coeff_partitionSeries,
    card_partition_small i (by omega), card_partition_small (k - a - i) (by omega)]
/-- First 11 quotient coefficients $(b_{17 t + 5})_{0 \le t \le 10}$ at $p = 17, m = 4, n = 1$. -/
theorem coeffB_example_17_mod_5_tuple :
    List.ofFn (fun t : Fin 11 ↦ coeffB 17 4 1 2 (17 * (t : ℤ) + 5)) =
      [0, 0, 0, 0, -2, -4, -8, -16, -28, -48, -82] := by
  let c : ℤ → ℤ := fun a ↦
    if a = 4 then -2 else if a = 6 then 2 else if a = 8 then 2 else if a = 10 then -2 else 0
  refine list_ofFn_11_eq (g := fun t : Fin 11 ↦ ∑ a ∈ Finset.range ((t : ℕ) + 1), c a *
      ∑ i ∈ Finset.range ((t : ℕ) - a + 1), smallP i * smallP ((t : ℕ) - a - i))
    (fun t ↦ coeffB_17_eval_small (c := c) dissect_quintuplePairSeries_17_mod_5
      (fun a ha ↦ by dsimp only [c]; split_ifs <;> omega) (fun a ha ↦ ?_) t (by omega)) (by decide)
  rw [HahnSeries.coeff_single_mul, one_mul, coeff_winquist_17_0_2 (a - 6) (by omega)]
  dsimp only [c]; split_ifs <;> omega
/-- First 11 quotient coefficients $(b_{17 t + 10})_{0 \le t \le 10}$ at $p = 17, m = 4, n = 1$. -/
theorem coeffB_example_17_mod_10_tuple :
    List.ofFn (fun t : Fin 11 ↦ coeffB 17 4 1 2 (17 * (t : ℤ) + 10)) =
      [2, 4, 10, 20, 40, 72, 130, 220, 368, 594, 948] := by
  let c : ℤ → ℤ := fun a ↦ if a = 0 then 2 else if a = 8 then -2 else if a = 9 then -2 else 0
  refine list_ofFn_11_eq (g := fun t : Fin 11 ↦ ∑ a ∈ Finset.range ((t : ℕ) + 1), c a *
      ∑ i ∈ Finset.range ((t : ℕ) - a + 1), smallP i * smallP ((t : ℕ) - a - i))
    (fun t ↦ coeffB_17_eval_small (c := c) dissect_quintuplePairSeries_17_mod_10
      (fun a ha ↦ by dsimp only [c]; split_ifs <;> omega)
      (fun a ha ↦ coeff_winquist_17_8_0 a (by omega)) t (by omega)) (by decide)
/-! ### Part 5: Eventual Sign Patterns for $(b_{p t + r})$ and $p = 17$ Sign Table -/
/-- Parameter $h = (\alpha_\kappa + \beta_\kappa - n s p^2) / (3 p)$ when $m \equiv -n \pmod 3$. -/
def signParamHNeg (p : ℕ) (m n b s κ : ℤ) : ℤ :=
  (paramAlpha p m n b κ + paramBeta p m n κ - n * s * (p : ℤ) ^ 2) / (3 * (p : ℤ))
theorem signParamHNeg_def (p : ℕ) (m n b s κ : ℤ) : signParamHNeg p m n b s κ =
    (paramAlpha p m n b κ + paramBeta p m n κ - n * s * (p : ℤ) ^ 2) / (3 * (p : ℤ)) := by rfl
/-- Parameter $h' = (\alpha_\kappa - \beta_\kappa + n s p^2) / (3 p)$ when $m \equiv -n \pmod 3$. -/
def signParamHPrimeNeg (p : ℕ) (m n b s κ : ℤ) : ℤ :=
  (paramAlpha p m n b κ - paramBeta p m n κ + n * s * (p : ℤ) ^ 2) / (3 * (p : ℤ))
theorem signParamHPrimeNeg_def (p : ℕ) (m n b s κ : ℤ) : signParamHPrimeNeg p m n b s κ =
    (paramAlpha p m n b κ - paramBeta p m n κ + n * s * (p : ℤ) ^ 2) / (3 * (p : ℤ)) := by rfl
/-- Parameter $h = (\beta_\kappa + \alpha_\kappa - m s p^2) / (3 p)$ when $m \equiv n \pmod 3$. -/
def signParamHPos (p : ℕ) (m n b s κ : ℤ) : ℤ :=
  (paramBeta p m n κ + paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2) / (3 * (p : ℤ))
theorem signParamHPos_def (p : ℕ) (m n b s κ : ℤ) : signParamHPos p m n b s κ =
    (paramBeta p m n κ + paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2) / (3 * (p : ℤ)) := by rfl
/-- Parameter $h' = (\beta_\kappa - \alpha_\kappa + m s p^2) / (3 p)$ when $m \equiv n \pmod 3$. -/
def signParamHPrimePos (p : ℕ) (m n b s κ : ℤ) : ℤ :=
  (paramBeta p m n κ - paramAlpha p m n b κ + m * s * (p : ℤ) ^ 2) / (3 * (p : ℤ))
theorem signParamHPrimePos_def (p : ℕ) (m n b s κ : ℤ) : signParamHPrimePos p m n b s κ =
    (paramBeta p m n κ - paramAlpha p m n b κ + m * s * (p : ℤ) ^ 2) / (3 * (p : ℤ)) := by rfl
private lemma ediv_three_p_of_two_mul (p : ℕ+) {X Y : ℤ} (h2 : 2 * X = 2 * (3 * (p : ℤ) * Y)) :
    X / (3 * (p : ℤ)) = Y := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast p.ne_zero
  rw [show X = 3 * (p : ℤ) * Y by omega, Int.mul_ediv_cancel_left _ (mul_ne_zero (by decide) hp0)]
private lemma three_dvd_mul_one_add_paramS {p : ℕ} {m μ : ℤ} (hμ : 3 * m * μ ≡ 1 [ZMOD p])
    (x : ℤ) : (3 : ℤ) ∣ x * (1 + (p : ℤ) * paramS p m μ) :=
  ⟨x * m * μ, by rw [one_add_mul_paramS hμ]; ring⟩
/-- Simplified linear formula for `signParamHNeg`. -/
theorem signParamHNeg_eq (p : ℕ+) {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) : signParamHNeg p m n b (paramS p m μ) κ =
      b + κ * (m + n) + (p : ℤ) - n * (1 + (p : ℤ) * paramS p m μ) / 3 := by
  rw [signParamHNeg_def]; exact ediv_three_p_of_two_mul p (by
    linear_combination two_mul_paramAlpha hmn b κ + two_mul_paramBeta hmn κ +
      2 * (p : ℤ) * Int.mul_ediv_cancel' (three_dvd_mul_one_add_paramS hμ n))
/-- Simplified linear formula for `signParamHPrimeNeg`. -/
theorem signParamHPrimeNeg_eq (p : ℕ+) {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hmod3 : m ≡ -n [ZMOD 3]) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    signParamHPrimeNeg p m n b (paramS p m μ) κ =
      b + κ * (m - n) - (m + n) / 3 + n * (1 + (p : ℤ) * paramS p m μ) / 3 := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod3; rw [signParamHPrimeNeg_def]
  exact ediv_three_p_of_two_mul p (by
    linear_combination two_mul_paramAlpha hmn b κ - two_mul_paramBeta hmn κ +
      2 * (p : ℤ) * Int.mul_ediv_cancel' (⟨-c, by linarith⟩ : (3 : ℤ) ∣ m + n) -
      2 * (p : ℤ) * Int.mul_ediv_cancel' (three_dvd_mul_one_add_paramS hμ n))
/-- Simplified linear formula for `signParamHPos`. -/
theorem signParamHPos_eq (p : ℕ+) {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hmod3 : m ≡ n [ZMOD 3]) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    signParamHPos p m n b (paramS p m μ) κ =
      b + κ * (m + n) + (p : ℤ) + (m - n) / 3 - m * (1 + (p : ℤ) * paramS p m μ) / 3 := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod3; rw [signParamHPos_def]
  exact ediv_three_p_of_two_mul p (by
    linear_combination two_mul_paramAlpha hmn b κ + two_mul_paramBeta hmn κ -
      2 * (p : ℤ) * Int.mul_ediv_cancel' (⟨-c, by linarith⟩ : (3 : ℤ) ∣ m - n) +
      2 * (p : ℤ) * Int.mul_ediv_cancel' (three_dvd_mul_one_add_paramS hμ m))
/-- Simplified linear formula for `signParamHPrimePos`. -/
theorem signParamHPrimePos_eq (p : ℕ+) {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) : signParamHPrimePos p m n b (paramS p m μ) κ =
      -b - κ * (m - n) + m * (1 + (p : ℤ) * paramS p m μ) / 3 := by
  rw [signParamHPrimePos_def]; exact ediv_three_p_of_two_mul p (by
    linear_combination two_mul_paramBeta hmn κ - two_mul_paramAlpha hmn b κ -
      2 * (p : ℤ) * Int.mul_ediv_cancel' (three_dvd_mul_one_add_paramS hμ m))
private lemma exists_nonneg_thetaBracket_neg (p : ℕ+) (u : ℤ) :
    ∃ (E : ℤ) (G : ℤ⟦X⟧), (∀ n, 0 ≤ PowerSeries.coeff n G) ∧ 0 < PowerSeries.coeff 0 G ∧
      ∀ {q : ℂ}, ‖q‖ < 1 → q ≠ 0 → HasAbsLaurentSum (G : ℤ⸨X⸩) q
        (q ^ (-E) * (QSeries.thetaBracket (-q ^ u) (q ^ (p : ℕ)) *
          (TauCeti.qPochhammerInf (q ^ (p : ℕ)) (q ^ (p : ℕ)))⁻¹)) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast p.pos
  set t : ℤ := u / (p : ℤ); set rZ : ℤ := u % (p : ℤ)
  have hr0 : 0 ≤ rZ := Int.emod_nonneg u hp_pos.ne'; have hrp := Int.emod_lt_of_pos u hp_pos
  have hu : u = rZ + t * (p : ℤ) := by dsimp [t, rZ]; linarith [Int.emod_add_mul_ediv u (p : ℤ)]
  set E : ℤ := -(t * rZ + (p : ℤ) * (t * (t - 1) / 2))
  have hshift (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : QSeries.thetaBracket (-q ^ u) (q ^ (p : ℕ)) =
      q ^ E * QSeries.thetaBracket (-q ^ rZ) (q ^ (p : ℕ)) := by
    have h := QSeries.thetaBracket_zpow_shift hq hq0 (by norm_num : (-1 : ℂ) ≠ 0) rZ p t
    rwa [neg_neg, one_zpow, one_mul, neg_one_mul, neg_one_mul, ← hu] at h
  have hqE {q : ℂ} (hq0 : q ≠ 0) : q ^ (-E) * q ^ E = 1 := by
    rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
  have hqp {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ (p : ℕ)‖ < 1 := by
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq p.ne_zero
  by_cases hr_zero : rZ = 0
  · let P (m : ℕ) : Prop := (p : ℕ) ≤ m ∧ (p : ℕ) ∣ m - p
    let F : ℤ⟦X⟧ := PowerSeries.distinctPartitionSeries P
    have hF_nn := PowerSeries.coeff_distinctPartitionSeries_nonneg P
    refine ⟨E, 2 * F ^ 2, fun n ↦ ?_, ?_, fun {q} hq hq0 ↦ ?_⟩
    · rw [sq, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul]
      exact mul_nonneg (by decide) (PowerSeries.coeff_mul_nonneg hF_nn hF_nn n)
    · simp [F, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_distinctPartitionSeries]
    · have h2 : ((2 : ℤ⟦X⟧) : ℤ⸨X⸩) = single 0 (2 : ℤ) := by
        rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 by simp, HahnSeries.ofPowerSeries_C]; rfl
      convert hasAbsLaurentSum_mul hq0 (by simpa [h2] using hasAbsLaurentSum_single 0 (2 : ℤ) q)
        (QSeries.hasAbsLaurentSum_pow hq0
          (QSeries.hasAbsLaurentSum_distinct_arith (a := (p : ℕ)) p.pos p.pos hq) 2) using 1
      · rw [PowerSeries.coe_mul, h2, PowerSeries.coe_pow]
      · rw [hshift q hq hq0, hr_zero, zpow_zero, QSeries.thetaBracket_def, div_neg, div_one,
          TauCeti.qPochhammerInf_eq_mul_shift (hqp hq) (-1 : ℂ), neg_one_mul,
          show (1 : ℂ) - (-1) = 2 by ring, ← mul_assoc, ← mul_assoc, hqE hq0, one_mul]
        field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hqp hq) (hqp hq)]
  · set r : ℕ := rZ.toNat; have hr_cast : (r : ℤ) = rZ := Int.toNat_of_nonneg hr0
    let G : ℤ⟦X⟧ := PowerSeries.distinctPartitionSeries (fun m ↦ r ≤ m ∧ (p : ℕ) ∣ m - r) *
      PowerSeries.distinctPartitionSeries (fun m ↦ (p : ℕ) - r ≤ m ∧ (p : ℕ) ∣ m - ((p : ℕ) - r))
    refine ⟨E, G, PowerSeries.coeff_mul_nonneg (PowerSeries.coeff_distinctPartitionSeries_nonneg _)
        (PowerSeries.coeff_distinctPartitionSeries_nonneg _), ?_, fun {q} hq hq0 ↦ ?_⟩
    · simp [G, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_distinctPartitionSeries]
    · convert hasAbsLaurentSum_mul hq0
        (QSeries.hasAbsLaurentSum_distinct_arith (a := r) (by omega) p.pos hq)
        (QSeries.hasAbsLaurentSum_distinct_arith (a := (p : ℕ) - r) (by omega) p.pos hq) using 1
      · exact PowerSeries.coe_mul _ _
      · rw [hshift q hq hq0, QSeries.thetaBracket_def, show q ^ (p : ℕ) / (-q ^ rZ) =
            -q ^ ((p : ℕ) - r) by
          rw [← hr_cast, zpow_natCast, div_neg, div_eq_mul_inv, ← pow_sub₀ q hq0 (by omega)],
          ← hr_cast, zpow_natCast, ← mul_assoc, ← mul_assoc, hqE hq0, one_mul]
        field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hqp hq) (hqp hq)]
private lemma exists_pos_thetaBracket_div_qPoch {p : ℕ+} (hp5 : 5 ≤ (p : ℕ)) (hp2 : (p : ℕ) % 2 = 1)
    {l : ℕ} (hl0 : 0 < l) (hlp : l < (p : ℕ)) :
    ∃ R : ℤ⟦X⟧, (∀ n, 0 ≤ PowerSeries.coeff n R) ∧ (∃ N, ∀ n ≥ N, 0 < PowerSeries.coeff n R) ∧
      ∀ {q : ℂ}, ‖q‖ < 1 → q ≠ 0 → HasAbsLaurentSum (R : ℤ⸨X⸩) q
        (QSeries.thetaBracket (q ^ l) (q ^ (p : ℕ)) * (TauCeti.qPochhammerInf q q)⁻¹) := by
  have hpl_pos : 0 < (p : ℕ) - l := (by omega); have hpl_lt : (p : ℕ) - l < (p : ℕ) := by omega
  let P₁ (m : ℕ) : Prop := l ≤ m ∧ (p : ℕ) ∣ m - l
  let P₂ (m : ℕ) : Prop := (p : ℕ) - l ≤ m ∧ (p : ℕ) ∣ m - ((p : ℕ) - l)
  let P₃ (m : ℕ) : Prop := (p : ℕ) ≤ m ∧ (p : ℕ) ∣ m - (p : ℕ)
  let Q (m : ℕ) : Prop := ¬ (P₁ m ∨ P₂ m ∨ P₃ m)
  have hmod_arith (a : ℕ) (ha0 : 0 < a) (hap : a ≤ (p : ℕ)) (m : ℕ) (hm : 1 ≤ m) :
      (a ≤ m ∧ (p : ℕ) ∣ m - a) ↔ m % (p : ℕ) = a % (p : ℕ) := by
    refine ⟨fun ⟨ham, ⟨k, hk⟩⟩ ↦ by
        rw [show m = a + (p : ℕ) * k by omega, Nat.add_mul_mod_self_left], fun hmod ↦ ?_⟩
    have ham : a ≤ m := by
      by_cases ha : a = (p : ℕ)
      · subst ha; rw [Nat.mod_self] at hmod
        exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
      · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hap ha)] at hmod; have := Nat.mod_le m (p : ℕ); omega
    exact ⟨ham, (Nat.modEq_iff_dvd' ham).mp hmod.symm⟩
  have hmod1 {m : ℕ} (hm : 1 ≤ m) : P₁ m ↔ m % (p : ℕ) = l :=
    (hmod_arith l hl0 hlp.le m hm).trans (by rw [Nat.mod_eq_of_lt hlp])
  have hmod2 {m : ℕ} (hm : 1 ≤ m) : P₂ m ↔ m % (p : ℕ) = (p : ℕ) - l :=
    (hmod_arith ((p : ℕ) - l) hpl_pos hpl_lt.le m hm).trans (by rw [Nat.mod_eq_of_lt hpl_lt])
  have hmod3 {m : ℕ} (hm : 1 ≤ m) : P₃ m ↔ m % (p : ℕ) = 0 :=
    (hmod_arith (p : ℕ) p.pos le_rfl m hm).trans (by rw [Nat.mod_self])
  have hdisj23 (m : ℕ) : ¬ (P₂ m ∧ P₃ m) := fun ⟨h2, h3⟩ ↦ by
    have hm : 1 ≤ m := by dsimp [P₂, P₃] at h2 h3; omega
    rw [hmod2 hm] at h2; rw [hmod3 hm] at h3; omega
  have hdisj123 (m : ℕ) : ¬ (P₁ m ∧ (P₂ m ∨ P₃ m)) := fun ⟨h1, h23⟩ ↦ by
    have hm : 1 ≤ m := by dsimp [P₁] at h1; omega
    rw [hmod1 hm] at h1; rcases h23 with h2 | h3 <;> [rw [hmod2 hm] at h2; rw [hmod3 hm] at h3] <;>
      omega
  have hR_eq : PowerSeries.restrictedPartitionSeries Q =
      PowerSeries.distinctSignedPartitionSeries P₁ *
        (PowerSeries.distinctSignedPartitionSeries P₂ *
          PowerSeries.distinctSignedPartitionSeries P₃) * PowerSeries.invQPochInfSeries 1 1 := by
    rw [← PowerSeries.distinctSignedPartitionSeries_or_of_disjoint hdisj23,
      ← PowerSeries.distinctSignedPartitionSeries_or_of_disjoint hdisj123,
      PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries (by decide) (by decide),
      PowerSeries.distinctSignedPartitionSeries_mul_restrictedPartitionSeries_of_imp
        (fun _ hm _ ↦ ⟨hm, one_dvd _⟩)]
    exact PowerSeries.restrictedPartitionSeries_congr fun _ hm ↦
      ⟨fun hq ↦ ⟨⟨hm, one_dvd _⟩, hq⟩, fun h ↦ h.2⟩
  refine ⟨PowerSeries.restrictedPartitionSeries Q,
    PowerSeries.coeff_restrictedPartitionSeries_nonneg Q, ?_, fun {q} hq hq0 ↦ ?_⟩
  · obtain ⟨x, y, hx1, hxp, hy1, hyp, hxl, hxpl, hyl, hypl, hcop⟩ :=
      QSeries.exists_coprime_not_mem_pair hp5 hl0 hlp
    have hQ (z : ℕ) (hz1 : 1 ≤ z) (hzp : z < (p : ℕ)) (hzl : z ≠ l) (hzpl : z ≠ (p : ℕ) - l) :
        Q z := fun hP ↦ by
      rcases hP with h1 | h2 | h3 <;>
        [rw [hmod1 hz1] at h1; rw [hmod2 hz1] at h2; rw [hmod3 hz1] at h3] <;>
        rw [Nat.mod_eq_of_lt hzp] at * <;> omega
    exact ⟨x * y, fun n hn ↦ PowerSeries.eventually_coeff_restrictedPartitionSeries_pos Q
      (by omega) (by omega) hcop (hQ x hx1 hxp hxl hxpl) (hQ y hy1 hyp hyl hypl) n (by omega)⟩
  · rw [hR_eq, PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_mul]
    have h4 := QSeries.hasAbsLaurentSum_invQPochInfSeries (by decide : 0 < 1) (by decide : 0 < 1) hq
    rw [pow_one] at h4
    convert hasAbsLaurentSum_mul hq0 (hasAbsLaurentSum_mul hq0
      (QSeries.hasAbsLaurentSum_distinctSigned_arith (a := l) hl0 p.pos hq)
      (hasAbsLaurentSum_mul hq0
        (QSeries.hasAbsLaurentSum_distinctSigned_arith (a := (p : ℕ) - l) hpl_pos p.pos hq)
        (QSeries.hasAbsLaurentSum_distinctSigned_arith (a := (p : ℕ)) p.pos p.pos hq))) h4 using 1
    rw [QSeries.thetaBracket_def, show q ^ (p : ℕ) / q ^ l = q ^ ((p : ℕ) - l) by
      rw [div_eq_mul_inv, ← pow_sub₀ q hq0 (by omega)]]; ring
private lemma negOnePow_cast_complex (t : ℤ) : ((t.negOnePow : ℤ) : ℂ) = (-1 : ℂ) ^ t := by
  rcases Int.even_or_odd t with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [Int.negOnePow_even _ ⟨c, rfl⟩, Units.val_one, Int.cast_one, show c + c = 2 * c by ring,
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  · rw [Int.negOnePow_odd _ ⟨c, rfl⟩, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
      one_mul, zpow_one]
private lemma winquist_mul_partition_sq_sign {p : ℕ+} (hp5 : 5 ≤ (p : ℕ)) (hp2 : (p : ℕ) % 2 = 1)
    (u v k l k' l' : ℤ) (hkl : u + v = k * (p : ℤ) + l) (hl0 : 0 < l) (hlp : l < (p : ℤ))
    (hkl' : u - v = k' * (p : ℤ) + l') (hl0' : 0 < l') (hlp' : l' < (p : ℤ)) :
    ∃ (E : ℤ) (S : ℤ⟦X⟧), (∀ n, 0 ≤ PowerSeries.coeff n S) ∧
      (∃ N, ∀ n ≥ N, 0 < PowerSeries.coeff n S) ∧
      winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v p * (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) ^ 2 =
        single E ((k + k').negOnePow : ℤ) * (S : ℤ⸨X⸩) := by
  obtain ⟨Eu, Gu, hGu_nn, hGu0, hGu_sum⟩ := exists_nonneg_thetaBracket_neg p u
  obtain ⟨Ev, Gv, hGv_nn, hGv0, hGv_sum⟩ := exists_nonneg_thetaBracket_neg p v
  set lN : ℕ := l.toNat; set l'N : ℕ := l'.toNat
  obtain ⟨R₁, hR₁_nn, hR₁_pos, hR₁_sum⟩ :=
    exists_pos_thetaBracket_div_qPoch hp5 hp2 (l := lN) (by omega) (by omega)
  obtain ⟨R₂, hR₂_nn, hR₂_pos, hR₂_sum⟩ :=
    exists_pos_thetaBracket_div_qPoch hp5 hp2 (l := l'N) (by omega) (by omega)
  set E₁ : ℤ := -(k * l + (p : ℤ) * (k * (k - 1) / 2))
  set E₂ : ℤ := -(k' * l' + (p : ℤ) * (k' * (k' - 1) / 2)); set E : ℤ := Eu + Ev + E₁ + E₂
  have hR12_nn := PowerSeries.coeff_mul_nonneg hR₁_nn hR₂_nn
  have hG_nn := PowerSeries.coeff_mul_nonneg hGu_nn hGv_nn
  have hG0 : 0 < PowerSeries.coeff 0 (Gu * Gv) := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] using mul_pos hGu0 hGv0
  refine ⟨E, (R₁ * R₂) * (Gu * Gv), PowerSeries.coeff_mul_nonneg hR12_nn hG_nn,
    PowerSeries.eventually_coeff_mul_pos hR12_nn
      (PowerSeries.eventually_coeff_mul_pos_of_pos_both hR₁_nn hR₁_pos hR₂_nn hR₂_pos) hG_nn hG0,
    QSeries.eq_of_hasAbsLaurentSum_complex (h := fun q ↦ winquistProd (-q ^ u) (-q ^ v)
      (q ^ (p : ℕ)) * (TauCeti.qPochhammerInf q q)⁻¹ ^ 2) (fun q hq0 hq ↦ ?_) (fun q hq0 hq ↦ ?_)⟩
  · have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
    have hw := hasAbsLaurentSum_winquistSeries hq hq_ne (-1 : ℤˣ) (-1 : ℤˣ) u v p
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul] at hw
    exact hasAbsLaurentSum_mul hq_ne hw
      (QSeries.hasAbsLaurentSum_pow hq_ne (QSeries.hasAbsLaurentSum_partitionSeries hq) 2)
  · have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
    have htot := hasAbsLaurentSum_mul hq_ne (hasAbsLaurentSum_single E ((k + k').negOnePow : ℤ) q)
      (hasAbsLaurentSum_mul hq_ne (hasAbsLaurentSum_mul hq_ne (hR₁_sum hq hq_ne) (hR₂_sum hq hq_ne))
        (hasAbsLaurentSum_mul hq_ne (hGu_sum hq hq_ne) (hGv_sum hq hq_ne)))
    rw [← PowerSeries.coe_mul, ← PowerSeries.coe_mul, ← PowerSeries.coe_mul] at htot
    convert htot using 1
    have hsh (w t r : ℤ) (rN : ℕ) (hw : w = t * (p : ℤ) + r) (hr : (rN : ℤ) = r) :
        QSeries.thetaBracket (q ^ w) (q ^ (p : ℕ)) =
          ((-1 : ℂ) ^ (-t)) * q ^ (-(t * r + (p : ℤ) * (t * (t - 1) / 2))) *
            QSeries.thetaBracket (q ^ rN) (q ^ (p : ℕ)) := by
      have h := QSeries.thetaBracket_zpow_shift hq hq_ne (by norm_num : (1 : ℂ) ≠ 0) r p t
      rwa [one_mul, one_mul, show r + t * (p : ℤ) = w by linarith,
        show q ^ r = q ^ rN by rw [← hr, zpow_natCast]] at h
    have hsign : (((k + k').negOnePow : ℤ) : ℂ) = (-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ (-k') := by
      have hu (t : ℤ) : ((-1 : ℂ) ^ (-t)) = ((-1 : ℂ) ^ t) := by
        rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
      rw [hu, hu, ← zpow_add₀ (by norm_num), negOnePow_cast_complex]
    have hpow : q ^ E * (q ^ (-Eu) * q ^ (-Ev)) = q ^ E₁ * q ^ E₂ := by
      rw [← mul_assoc, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
      congr 1; dsimp only [E]; ring
    rw [QSeries.winquistProd_def,
      show (-q ^ u) * (-q ^ v) = q ^ (u + v) by rw [zpow_add₀ hq_ne]; ring,
      show (-q ^ u) / (-q ^ v) = q ^ (u - v) by rw [neg_div_neg_eq, zpow_sub₀ hq_ne],
      hsh (u + v) k l lN hkl (Int.toNat_of_nonneg (by omega)),
      hsh (u - v) k' l' l'N hkl' (Int.toNat_of_nonneg (by omega)), hsign]
    linear_combination ((-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ (-k') *
      QSeries.thetaBracket (-q ^ u) (q ^ (p : ℕ)) * QSeries.thetaBracket (-q ^ v) (q ^ (p : ℕ)) *
      QSeries.thetaBracket (q ^ lN) (q ^ (p : ℕ)) * QSeries.thetaBracket (q ^ l'N) (q ^ (p : ℕ)) *
      (TauCeti.qPochhammerInf (q ^ (p : ℕ)) (q ^ (p : ℕ)))⁻¹ ^ 2 *
      (TauCeti.qPochhammerInf q q)⁻¹ ^ 2) * hpow.symm
private lemma coeffB_sign_from_dissect {p : ℕ+} (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5)
    {m n b r e A B k l k' l' : ℤ} (hdis : dissectComponent p r (quintuplePairSeries p m n b) =
      single e 1 * winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) (A / 3) (B / 3) (p ^ 2))
    (her : (p : ℤ) ∣ e - r) (hA3 : (3 : ℤ) ∣ A) (hB3 : (3 : ℤ) ∣ B) (hAp : (p : ℤ) ∣ A)
    (hBp : (p : ℤ) ∣ B) (hkl : (A + B) / (3 * (p : ℤ)) = k * (p : ℤ) + l) (hl0 : 0 ≤ l)
    (hlp : l < (p : ℤ)) (hkl' : (A - B) / (3 * (p : ℤ)) = k' * (p : ℤ) + l') (hl0' : 0 ≤ l')
    (hlp' : l' < (p : ℤ)) :
    (l = 0 ∨ l' = 0 → ∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∧
      (0 < l → 0 < l' → ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
        Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = ((k + k').negOnePow : ℤ)) := by
  have hp5 : 5 ≤ (p : ℕ) := by have := hp.two_le; omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast p.ne_zero
  have h3p := (isCoprime_two_and_three_of_mod_twelve hp12).2
  obtain ⟨u, hu⟩ : (p : ℤ) ∣ A / 3 := h3p.dvd_of_dvd_mul_left (by rwa [Int.mul_ediv_cancel' hA3])
  obtain ⟨v, hv⟩ : (p : ℤ) ∣ B / 3 := h3p.dvd_of_dvd_mul_left (by rwa [Int.mul_ediv_cancel' hB3])
  rw [hu, hv] at hdis; have h1 := Int.mul_ediv_cancel' hA3; have h2 := Int.mul_ediv_cancel' hB3
  rw [hu] at h1; rw [hv] at h2
  have huv_add : u + v = k * (p : ℤ) + l := by
    rw [← hkl, show A + B = 3 * (p : ℤ) * (u + v) by linarith,
      Int.mul_ediv_cancel_left _ (mul_ne_zero (by decide) hp0)]
  have huv_sub : u - v = k' * (p : ℤ) + l' := by
    rw [← hkl', show A - B = 3 * (p : ℤ) * (u - v) by linarith,
      Int.mul_ediv_cancel_left _ (mul_ne_zero (by decide) hp0)]
  have hq_dis : dissect p r (quintupleQuotientSeries p m n b) = single ((e - r) / (p : ℤ)) 1 *
      (winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v p *
        (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) ^ 2) := by
    have hexp : winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) ((p : ℤ) * u) ((p : ℤ) * v) (p ^ 2) =
        LaurentSeries.expand ℤ p (winquistSeries (-1 : ℤˣ) (-1 : ℤˣ) u v p) := by
      rw [LaurentSeries.winquistSeries_expand, sq]
    rw [quintupleQuotientSeries_def, ← map_pow, LaurentSeries.dissect_mul_expand,
      ← dissect_dissectComponent p r, hdis, hexp, LaurentSeries.dissect_single_mul_expand,
      ite_eq_left her, mul_assoc]
  refine ⟨fun hlz t ↦ ?_, fun hlp0 hlp0' ↦ ?_⟩
  · rw [coeffB_def, ← LaurentSeries.coeff_dissect, hq_dis]
    rcases hlz with rfl | rfl <;>
      [rw [LaurentSeries.winquistSeries_eq_zero_of_dvd_add ⟨k, by linarith⟩];
       rw [LaurentSeries.winquistSeries_eq_zero_of_dvd_sub ⟨k', by linarith⟩]] <;>
      rw [zero_mul, mul_zero, HahnSeries.coeff_zero]
  · obtain ⟨E, S, _, ⟨N, hN⟩, hS⟩ := winquist_mul_partition_sq_sign hp5 (by omega) u v k l k' l'
      huv_add hlp0 hlp huv_sub hlp0' hlp'
    set E₀ : ℤ := (e - r) / (p : ℤ) + E; refine ⟨E₀ + (N : ℤ), fun t ht ↦ ?_⟩
    rw [coeffB_def, ← LaurentSeries.coeff_dissect, hq_dis, hS, ← mul_assoc,
      HahnSeries.single_mul_single, one_mul, HahnSeries.coeff_single_mul]
    have hpos : 0 < PowerSeries.coeff (t - E₀).toNat S := hN _ (by omega)
    rw [← Int.toNat_of_nonneg (show 0 ≤ t - E₀ by omega), LaurentSeries.coeff_coe_powerSeries]
    rcases Int.units_eq_one_or (k + k').negOnePow with h1 | h1
    · rw [h1, Units.val_one, one_mul]; exact Int.sign_eq_one_of_pos hpos
    · rw [h1, Units.val_neg, Units.val_one, neg_one_mul]
      exact Int.sign_eq_neg_one_of_neg (by omega)
private lemma or_of_zero_or_pos {l l' : ℤ} (hl0 : 0 ≤ l) (hl0' : 0 ≤ l') {P Q : Prop}
    (h : (l = 0 ∨ l' = 0 → P) ∧ (0 < l → 0 < l' → Q)) : P ∨ Q :=
  if hz : l = 0 ∨ l' = 0 then Or.inl (h.1 hz) else Or.inr (h.2 (by omega) (by omega))
/-- Eventual sign pattern for $b_{p t + r}$ when $p \equiv 5 \pmod{12}$, $m \equiv -n \pmod 3$. -/
theorem coeffB_sign_five_mod_twelve_neg (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5)
    {m n μ b r κ k l k' l' : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ -n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)])
    (hkl : signParamHNeg p m n b (paramS p m μ) κ = k * (p : ℤ) + l) (hl0 : 0 ≤ l)
    (hlp : l < (p : ℤ)) (hkl' : signParamHPrimeNeg p m n b (paramS p m μ) κ = k' * (p : ℤ) + l')
    (hl0' : 0 ≤ l') (hlp' : l' < (p : ℤ)) :
    (∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∨
      ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
        Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = ((k + k').negOnePow : ℤ) := by
  by_cases hpb : ((p : ℕ) : ℤ) ∣ b
  · exact Or.inl fun t ↦ by simp [coeffB_def, quintupleQuotientSeries_eq_zero_of_dvd p m n hpb]
  · set s := paramS p m μ
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp ((paramChi_modEq (p : ℕ) m n b s κ).trans hκ)
    exact or_of_zero_or_pos hl0 hl0' (coeffB_sign_from_dissect hp hp12
      (dissectComponent_quintuplePairSeries_five_mod_twelve_neg p hp hp12 hmn hmod3 hμ hpb hκ)
      ⟨-q, by linarith⟩ (three_dvd_paramAlpha hmn hmod3 b κ)
      (three_dvd_paramBeta_sub hp12 hmn hmod3 hμ κ) (dvd_paramAlpha hmn b κ)
      (dvd_sub (dvd_paramBeta hmn κ) ⟨n * s * (p : ℤ), by ring⟩)
      (by simpa only [signParamHNeg_def, add_sub_assoc] using hkl) hl0 hlp
      (by rw [show paramAlpha p m n b κ - (paramBeta p m n κ - n * s * (p : ℤ) ^ 2) =
        paramAlpha p m n b κ - paramBeta p m n κ + n * s * (p : ℤ) ^ 2 by ring]; exact hkl')
      hl0' hlp')
private lemma coeffB_sign_pos_and (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5)
    {m n μ b r κ k l k' l' : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (hpb : ¬ ((p : ℕ) : ℤ) ∣ b)
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)])
    (hkl : signParamHPos p m n b (paramS p m μ) κ = k * (p : ℤ) + l) (hl0 : 0 ≤ l)
    (hlp : l < (p : ℤ)) (hkl' : signParamHPrimePos p m n b (paramS p m μ) κ = k' * (p : ℤ) + l')
    (hl0' : 0 ≤ l') (hlp' : l' < (p : ℤ)) :
    (l = 0 ∨ l' = 0 → ∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∧
      (0 < l → 0 < l' → ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
        Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = ((k + k').negOnePow : ℤ)) := by
  set s := paramS p m μ
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp ((paramChiStar_modEq (p : ℕ) m n b s κ).trans hκ)
  exact coeffB_sign_from_dissect hp hp12
    (dissectComponent_quintuplePairSeries_five_mod_twelve_pos p hp hp12 hmn hmod3 hμ hpb hκ)
    ⟨-q, by linarith⟩ (three_dvd_paramBeta hmn hmod3 κ)
    (three_dvd_paramAlpha_sub hp12 hmn hmod3 hμ b κ) (dvd_paramBeta hmn κ)
    (dvd_sub (dvd_paramAlpha hmn b κ) ⟨m * s * (p : ℤ), by ring⟩)
    (by simpa only [signParamHPos_def, add_sub_assoc] using hkl) hl0 hlp
    (by rw [show paramBeta p m n κ - (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2) =
      paramBeta p m n κ - paramAlpha p m n b κ + m * s * (p : ℤ) ^ 2 by ring]; exact hkl')
    hl0' hlp'
/-- Eventual sign pattern for $b_{p t + r}$ when $p \equiv 5 \pmod{12}$ and $m \equiv n \pmod 3$. -/
theorem coeffB_sign_five_mod_twelve_pos (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5)
    {m n μ b r κ k l k' l' : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hmod3 : m ≡ n [ZMOD 3])
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)])
    (hkl : signParamHPos p m n b (paramS p m μ) κ = k * (p : ℤ) + l) (hl0 : 0 ≤ l)
    (hlp : l < (p : ℤ)) (hkl' : signParamHPrimePos p m n b (paramS p m μ) κ = k' * (p : ℤ) + l')
    (hl0' : 0 ≤ l') (hlp' : l' < (p : ℤ)) :
    (∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∨
      ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
        Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = ((k + k').negOnePow : ℤ) := by
  by_cases hpb : ((p : ℕ) : ℤ) ∣ b
  · exact Or.inl fun t ↦ by simp [coeffB_def, quintupleQuotientSeries_eq_zero_of_dvd p m n hpb]
  · exact or_of_zero_or_pos hl0 hl0'
      (coeffB_sign_pos_and p hp hp12 hmn hmod3 hμ hpb hκ hkl hl0 hlp hkl' hl0' hlp')
/-- Combined eventual sign pattern for $b_{p t + r}$ for any prime $p \equiv 5 \pmod{12}$. -/
theorem coeffB_sign_five_mod_twelve (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 5)
    {m n μ b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)])
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    let h := if m ≡ -n [ZMOD 3] then signParamHNeg p m n b (paramS p m μ) κ
      else signParamHPos p m n b (paramS p m μ) κ
    let h' := if m ≡ -n [ZMOD 3] then signParamHPrimeNeg p m n b (paramS p m μ) κ
      else signParamHPrimePos p m n b (paramS p m μ) κ
    (∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∨
      ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t → Int.sign (coeffB p m n b ((p : ℤ) * t + r)) =
        ((h / (p : ℤ) + h' / (p : ℤ)).negOnePow : ℤ) := by
  dsimp only; have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast p.pos
  have hdiv (x : ℤ) : x = x / (p : ℤ) * (p : ℤ) + x % (p : ℤ) := by
    linarith [Int.emod_add_mul_ediv x (p : ℤ)]
  by_cases hmod : m ≡ -n [ZMOD 3]
  · rw [ite_eq_left hmod, ite_eq_left hmod]
    exact coeffB_sign_five_mod_twelve_neg p hp hp12 hmn hmod hμ hκ (hdiv _)
      (Int.emod_nonneg _ hp_pos.ne') (Int.emod_lt_of_pos _ hp_pos) (hdiv _)
      (Int.emod_nonneg _ hp_pos.ne') (Int.emod_lt_of_pos _ hp_pos)
  · rw [ite_eq_right hmod, ite_eq_right hmod]
    exact coeffB_sign_five_mod_twelve_pos p hp hp12 hmn
      ((modEq_three_neg_or_pos hp12 hmn).resolve_left hmod) hμ hκ (hdiv _)
      (Int.emod_nonneg _ hp_pos.ne') (Int.emod_lt_of_pos _ hp_pos) (hdiv _)
      (Int.emod_nonneg _ hp_pos.ne') (Int.emod_lt_of_pos _ hp_pos)
/-- Complete 17-entry eventual sign table for $(b_{17 t + r})$ at $p = 17 = 4^2 + 1^2$, $b = 2$. -/
theorem coeffB_sign_table_example_17 :
    let table : Fin 17 → ℤ := ![1, -1, -1, 1, 1, -1, 0, -1, -1, 0, 1, 1, -1, -1, 1, -1, 1]
    ∀ r : Fin 17, (table r = 0 → ∀ t : ℤ, coeffB 17 4 1 2 (17 * t + (r : ℤ)) = 0) ∧
      (table r ≠ 0 → ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
        Int.sign (coeffB 17 4 1 2 (17 * t + (r : ℤ))) = table r) := by
  intro table r
  have hvan (rZ : ℤ) (hr : ∀ k : ℤ, coeffA 17 4 1 2 (17 * k + rZ) = 0) (t : ℤ) :
      coeffB 17 4 1 2 (17 * t + rZ) = 0 := by
    have hd0 : dissect 17 rZ (quintuplePairSeries 17 4 1 2) = 0 := by
      ext k; simpa [LaurentSeries.coeff_dissect, coeff_quintuplePairSeries] using hr k
    rw [coeffB_def, show (17 : ℤ) * t + rZ = ((17 : ℕ+) : ℤ) * t + rZ from rfl,
      ← LaurentSeries.coeff_dissect, quintupleQuotientSeries_def, ← map_pow,
      LaurentSeries.dissect_mul_expand, hd0, zero_mul, HahnSeries.coeff_zero]
  by_cases h0 : table r = 0
  · refine ⟨fun _ t ↦ ?_, fun hne ↦ absurd h0 hne⟩
    rcases (by revert r h0; decide : (r : ℕ) = 6 ∨ (r : ℕ) = 9) with hr | hr
    · rw [hr]; exact hvan 6 (fun k ↦ (coeffA_vanishing_example_17 k).1) t
    · rw [hr]; exact hvan 9 (fun k ↦ (coeffA_vanishing_example_17 k).2) t
  · refine ⟨fun hz ↦ absurd hz h0, fun _ ↦ ?_⟩; set κ : ℤ := (5 * (r : ℤ)) % 17
    have hchk : 3 * 2 * κ * 4 ≡ (r : ℤ) [ZMOD (17 : ℕ)] ∧
        0 < (5 * κ - 140) % 17 ∧ 0 < (158 - 3 * κ) % 17 ∧
        (((5 * κ - 140) / 17 + (158 - 3 * κ) / 17).negOnePow : ℤ) = table r := by
      revert r h0; decide
    have hs : paramS 17 4 10 = 7 := by rw [paramS_def]; decide
    have hH : signParamHPos 17 4 1 2 (paramS 17 4 10) κ =
        (5 * κ - 140) / 17 * ((17 : ℕ+) : ℤ) + (5 * κ - 140) % 17 := by
      have h := signParamHPos_eq 17 (m := 4) (n := 1) (μ := 10) (by decide) (by decide) (by decide)
        2 κ
      change signParamHPos 17 4 1 2 (paramS 17 4 10) κ =
        2 + κ * (4 + 1) + 17 + (4 - 1) / 3 - 4 * (1 + 17 * paramS 17 4 10) / 3 at h
      rw [h, hs, show ((17 : ℕ+) : ℤ) = 17 from rfl]; omega
    have hHp : signParamHPrimePos 17 4 1 2 (paramS 17 4 10) κ =
        (158 - 3 * κ) / 17 * ((17 : ℕ+) : ℤ) + (158 - 3 * κ) % 17 := by
      have h := signParamHPrimePos_eq 17 (m := 4) (n := 1) (μ := 10) (by decide) (by decide) 2 κ
      change signParamHPrimePos 17 4 1 2 (paramS 17 4 10) κ =
        -2 - κ * (4 - 1) + 4 * (1 + 17 * paramS 17 4 10) / 3 at h
      rw [h, hs, show ((17 : ℕ+) : ℤ) = 17 from rfl]; omega
    rw [← hchk.2.2.2]; simpa only [show ((17 : ℕ+) : ℤ) = 17 from rfl] using
      (coeffB_sign_pos_and 17 (by decide) (by decide) (m := 4) (n := 1) (μ := 10) (by decide)
        (by decide) (by decide) (by decide) hchk.1 hH (le_of_lt hchk.2.1)
        (Int.emod_lt_of_pos _ (by decide)) hHp (le_of_lt hchk.2.2.1)
        (Int.emod_lt_of_pos _ (by decide))).2 hchk.2.1 hchk.2.2.1
end Papers.arxiv_2603_04666
