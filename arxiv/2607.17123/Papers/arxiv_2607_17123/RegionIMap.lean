module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17123.RegionIGeometry

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Proposition 4: Orbit Decrease, Univalence, and Bijection of $t$ on Region $\mathrm{I}$

Formalizes Proposition 4 of Pang Ern Thang's *A Modular Form Proof of the Irrationality of
$\zeta(3)$* (`main__2_.tex`, lines 398–706), proved under standard Lean axioms:

1. **Imaginary-part decrease**: on `regionI ∪ regionII`, every `γ ∈ Γ₀(6)` with `γ 1 0 ≠ 0`
   and every `fricke6 ∘ γ` strictly decreases `im τ`.
2. **Univalence and sign**: `tMod` is injective on `regionI` and `regionII`, maps `regionI` into
   `{0 < w.im}`, `regionII` into `{w.im < 0}`, and `closure regionI \ regionI` into `ℝ`.
3. **Derivative nonvanishing and bijection**: `deriv (tMod ∘ ofComplex) τ ≠ 0` away from
   `(√2 ± 1)^4`, `tMod '' regionI = {0 < w.im}`, and `tMod` maps `regionI` (resp. `regionII`)
   bijectively onto `{0 < w.im}` (resp. `{w.im < 0}`).

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, Proposition 2.4 (lines 398–706).
-/

public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint Set
open TauCeti.RiemannSurface Topology UpperHalfPlane
open CongruenceSubgroup
open scoped ContDiff Manifold MatrixGroups

namespace Papers.arxiv_2607_17123

/-! ### 4. Proposition 4: Orbit Decrease, Univalence, and Bijection onto $\mathcal{H}$ -/

private lemma regionI_union_regionII_coords {τ : ℍ} (hτ : τ ∈ regionI ∪ regionII) :
    |(τ : ℂ).re| < 1 / 2 ∧ (1 / 6 : ℝ) < (τ : ℂ).re ^ 2 + (τ : ℂ).im ^ 2 ∧
      5 / 6 * |(τ : ℂ).re| - 1 / 6 < (τ : ℂ).re ^ 2 + (τ : ℂ).im ^ 2 := by
  rcases hτ with hI | hII
  · have h := mem_regionI_iff.mp hI
    rw [Complex.normSq_apply, ← sq, ← sq] at h; rw [normSq_sub_five_twelfths] at h
    rw [abs_of_pos h.1]; exact ⟨by linarith [h.1, h.2.1], h.2.2.1, by linarith [h.2.2.2]⟩
  · have h := mem_regionII_iff.mp hII
    rw [Complex.normSq_apply, ← sq, ← sq] at h; rw [normSq_add_five_twelfths] at h
    rw [abs_of_neg h.2.1]; exact ⟨by linarith [h.1, h.2.1], h.2.2.1, by linarith [h.2.2.2]⟩

/-- Squared norm expansion of `(c : ℂ) * (τ : ℂ) + d` for integers `c, d`. -/
theorem normSq_linear (c d : ℤ) (τ : ℍ) :
    Complex.normSq ((c : ℂ) * (τ : ℂ) + (d : ℂ)) =
      (c.natAbs : ℝ) ^ 2 * ((τ : ℂ).re ^ 2 + (τ : ℂ).im ^ 2) +
        2 * (c : ℝ) * (d : ℝ) * (τ : ℂ).re + (d.natAbs : ℝ) ^ 2 := by
  have hc2 : (c : ℝ) ^ 2 = (c.natAbs : ℝ) ^ 2 := by
    rw [← Int.cast_pow, ← Int.natAbs_sq c]; norm_cast
  have hd2 : (d : ℝ) ^ 2 = (d.natAbs : ℝ) ^ 2 := by
    rw [← Int.cast_pow, ← Int.natAbs_sq d]; norm_cast
  rw [Complex.normSq_apply, ← sq, ← sq]; simp only [Complex.add_re, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
    add_zero]
  linear_combination ((τ : ℂ).re ^ 2 + (τ : ℂ).im ^ 2) * hc2 + hd2

private lemma coprime_six_of_dvd_det {a b c d : ℤ} (h6 : (6 : ℤ) ∣ c)
    (hdet : a * d - b * c = 1) : Nat.Coprime 6 a.natAbs ∧ Nat.Coprime 6 d.natAbs := by
  refine ⟨Nat.coprime_of_dvd fun p hp h6p hap ↦ ?_, Nat.coprime_of_dvd fun p hp h6p hdp ↦ ?_⟩
  · have hp1 : (p : ℤ) ∣ 1 := hdet ▸ dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hap) d)
      (dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd_natCast.mpr h6p) h6) b)
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hp1))
  · have hp1 : (p : ℤ) ∣ 1 := hdet ▸ dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hdp) a)
      (dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd_natCast.mpr h6p) h6) b)
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hp1))

private lemma not_dvd_of_coprime (p : ℕ) {u : ℕ} (hp6 : p ∣ 6) (hp : 1 < p)
    (hu : Nat.Coprime 6 u) : ¬ p ∣ u := fun h ↦ by
  have h1 := Nat.dvd_gcd hp6 h; rw [hu] at h1; exact absurd (Nat.dvd_one.mp h1) hp.ne'

private lemma quad_25_ge (u v : ℕ) (hu : Nat.Coprime 6 u) (hv : 1 ≤ v) :
    (25 : ℝ) ≤ (5 * (u : ℝ) - 12 * v) ^ 2 + 6 * (v : ℝ) ^ 2 := by
  have hu2 := not_dvd_of_coprime 2 (by decide) (by decide) hu
  have hu3 := not_dvd_of_coprime 3 (by decide) (by decide) hu
  exact_mod_cast show (25 : ℤ) ≤ (5 * (u : ℤ) - 12 * (v : ℤ)) ^ 2 + 6 * (v : ℤ) ^ 2 by
    rcases show v = 1 ∨ v = 2 ∨ 3 ≤ v by omega with rfl | rfl | hv3
    · rcases show u = 1 ∨ u = 5 ∨ 7 ≤ u by omega with rfl | rfl | hu7
      · norm_num
      · norm_num
      · have hu7Z : (7 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu7
        push_cast; nlinarith
    · rcases show u = 1 ∨ u = 5 ∨ 7 ≤ u by omega with rfl | rfl | hu7
      · norm_num
      · norm_num
      · have hu7Z : (7 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu7
        push_cast; nlinarith
    · have hv3Z : (3 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv3
      nlinarith [sq_nonneg (5 * (u : ℤ) - 12 * (v : ℤ))]

private lemma neg_natAbs_mul_le (k d : ℤ) (x : ℝ) :
    -(k.natAbs : ℝ) * (d.natAbs : ℝ) * |x| ≤ (k : ℝ) * (d : ℝ) * x := by
  have hle := neg_abs_le ((k : ℝ) * (d : ℝ) * x)
  have habs : |(k : ℝ) * (d : ℝ) * x| = (k.natAbs : ℝ) * (d.natAbs : ℝ) * |x| := by
    rw [abs_mul, abs_mul, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    rfl
  linarith

/-- On `regionI ∪ regionII`, every `γ ∈ Γ₀(6)` with `γ 1 0 ≠ 0` strictly decreases `im τ`. -/
theorem im_smul_lt_of_mem_regionI_union_regionII {τ : ℍ} (hτ : τ ∈ regionI ∪ regionII)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 6) (h10 : γ 1 0 ≠ 0) : (γ • τ).im < τ.im := by
  rw [im_smul_SL, ← UpperHalfPlane.coe_im]; refine div_lt_self τ.im_pos ?_
  obtain ⟨k, hk_eq⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hcop_d := (coprime_six_of_dvd_det (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ) hdet).2
  let m : ℕ := k.natAbs; let n : ℕ := (γ 1 1).natAbs
  have hm_pos : 1 ≤ m := Int.natAbs_pos.mpr fun h0 ↦ h10 (by simp [hk_eq, h0])
  have hn_pos : 1 ≤ n := Int.natAbs_pos.mpr fun h0 ↦ by simp [h0] at hcop_d
  let x : ℝ := (τ : ℂ).re; let y : ℝ := (τ : ℂ).im; let t : ℝ := |x|
  have ht := regionI_union_regionII_coords hτ; have hcross := neg_natAbs_mul_le k (γ 1 1) x
  have hns : Complex.normSq ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) =
      36 * (m : ℝ) ^ 2 * (x ^ 2 + y ^ 2) + 12 * (k : ℝ) * (γ 1 1 : ℝ) * x + (n : ℝ) ^ 2 := by
    rw [show (γ 1 0 : ℂ) = ((6 * k : ℤ) : ℂ) by exact_mod_cast hk_eq, normSq_linear]
    have hna : ((6 * k : ℤ).natAbs : ℝ) = 6 * m := by
      rw [Int.natAbs_mul, show (6 : ℤ).natAbs = 6 by decide, Nat.cast_mul]; norm_cast
    rw [hna]; push_cast; ring
  rw [hns]; have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  rcases le_or_gt (5 * m) (2 * n) with hmn | hmn
  · have hmnR : 5 * (m : ℝ) ≤ 2 * n := by exact_mod_cast hmn
    have hn3 := not_dvd_of_coprime 3 (by decide) (by decide) hcop_d
    have hne0 : (n : ℤ) - 3 * m ≠ 0 := fun h ↦ hn3 ⟨m, by omega⟩
    have hsq1 : (1 : ℝ) ≤ ((n : ℝ) - 3 * m) ^ 2 := by
      exact_mod_cast (by rcases Int.lt_or_lt_of_ne hne0 with h | h <;> nlinarith :
        (1 : ℤ) ≤ (n - 3 * m) ^ 2)
    have : 0 ≤ 6 * (m : ℝ) * (2 * n - 5 * m) * (1 / 2 - t) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith [ht.1])
    have : 6 * (m : ℝ) ^ 2 * (5 * t - 1) < 36 * (m : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by
      nlinarith [show 0 < 6 * (m : ℝ) ^ 2 by positivity, ht.2.2]
    linarith
  · have hmnR : 2 * (n : ℝ) < 5 * m := by exact_mod_cast hmn
    have h25 := quad_25_ge n m hcop_d hm_pos
    have h1 := mul_lt_mul_of_pos_left (by linarith [ht.2.1] : 5 < 30 * (x ^ 2 + y ^ 2))
      (by linarith : 0 < 5 * (m : ℝ) - 2 * n)
    have h2 := mul_lt_mul_of_pos_left (by linarith [ht.2.2] : 25 * t - 5 < 30 * (x ^ 2 + y ^ 2))
      (by positivity : 0 < 2 * (n : ℝ))
    have hcomb := mul_lt_mul_of_pos_left (by linarith :
      (5 * (m : ℝ) - 2 * n) * 5 + 2 * n * (25 * t - 5) < 150 * m * (x ^ 2 + y ^ 2))
      (by positivity : 0 < 6 * (m : ℝ))
    linarith

/-- On `regionI ∪ regionII`, every `fricke6 ∘ γ` (`γ ∈ Γ₀(6)`) strictly decreases `im τ`. -/
theorem im_fricke6_smul_lt_of_mem_regionI_union_regionII {τ : ℍ}
    (hτ : τ ∈ regionI ∪ regionII) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 6) :
    (fricke6 (γ • τ)).im < τ.im := by
  have him_comp : (fricke6 (γ • τ)).im =
      (τ : ℂ).im / (6 * Complex.normSq ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ))) := by
    have him_fr (z : ℍ) : (fricke6 z).im = (z : ℂ).im / (6 * Complex.normSq (z : ℂ)) := by
      rw [← UpperHalfPlane.coe_im, coe_fricke6, Complex.div_im, Complex.normSq_mul]
      simp [Complex.normSq_ofNat]; ring
    have hcoe : ((γ • τ : ℍ) : ℂ) =
        ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [algebraMap_int_eq, eq_intCast]
    have hden : Complex.normSq ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
      (Complex.normSq_pos.mpr fun h0 ↦ by
        have h := im_smul_SL γ τ; rw [h0, Complex.normSq_zero, div_zero] at h
        exact (γ • τ).im_pos.ne' h).ne'
    rw [him_fr, UpperHalfPlane.coe_im, im_smul_SL, hcoe, Complex.normSq_div]; field_simp [hden]
  rw [him_comp, ← UpperHalfPlane.coe_im]; refine div_lt_self τ.im_pos ?_
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hcop_a := (coprime_six_of_dvd_det (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ) hdet).1
  let m : ℕ := (γ 0 0).natAbs; let n : ℕ := (γ 0 1).natAbs
  have hm_pos : 1 ≤ m := Int.natAbs_pos.mpr fun h0 ↦ by simp [h0] at hcop_a
  let x : ℝ := (τ : ℂ).re; let y : ℝ := (τ : ℂ).im; let t : ℝ := |x|
  have ht := regionI_union_regionII_coords hτ; have hcross := neg_natAbs_mul_le (γ 0 0) (γ 0 1) x
  have hns : 6 * Complex.normSq ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) =
      6 * (m : ℝ) ^ 2 * (x ^ 2 + y ^ 2) + 12 * (γ 0 0 : ℝ) * (γ 0 1 : ℝ) * x +
        6 * (n : ℝ) ^ 2 := by rw [normSq_linear]; dsimp only [m, n, x, y]; ring
  rw [hns]; have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  by_cases hn0 : n = 0
  · have hb0 : (γ 0 1 : ℝ) = 0 := by exact_mod_cast Int.natAbs_eq_zero.mp hn0
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h6_gt : 1 < 6 * (m : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by nlinarith [ht.2.1, hm2]
    rw [hn0, Nat.cast_zero, hb0]; linarith
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    rcases le_or_gt (5 * m) (12 * n) with hmn | hmn
    · have hmnR : 5 * (m : ℝ) ≤ 12 * n := by exact_mod_cast hmn
      have hm2 := not_dvd_of_coprime 2 (by decide) (by decide) hcop_a
      have hne0 : (m : ℤ) - 2 * n ≠ 0 := fun h ↦ hm2 ⟨n, by omega⟩
      have hsq1 : (1 : ℝ) ≤ ((m : ℝ) - 2 * n) ^ 2 := by
        exact_mod_cast (by rcases Int.lt_or_lt_of_ne hne0 with h | h <;> nlinarith :
          (1 : ℤ) ≤ (m - 2 * n) ^ 2)
      have : 0 ≤ (m : ℝ) * (12 * n - 5 * m) * (1 / 2 - t) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith [ht.1])
      have : (m : ℝ) ^ 2 * (5 * t - 1) < 6 * (m : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by
        nlinarith [show 0 < (m : ℝ) ^ 2 by positivity, ht.2.2]
      linarith
    · have hmnR : 12 * (n : ℝ) < 5 * m := by exact_mod_cast hmn
      have h25 := quad_25_ge m n hcop_a hn_pos
      have h1 := mul_lt_mul_of_pos_left (by linarith [ht.2.1] : 1 < 6 * (x ^ 2 + y ^ 2))
        (by linarith : 0 < 5 * (m : ℝ) - 12 * n)
      have h2 := mul_lt_mul_of_pos_left (by linarith [ht.2.2] : 5 * t - 1 < 6 * (x ^ 2 + y ^ 2))
        (by positivity : 0 < 12 * (n : ℝ))
      have hcomb := mul_lt_mul_of_pos_left (by linarith :
        (5 * (m : ℝ) - 12 * n) * 1 + 12 * n * (5 * t - 1) < 5 * m * (6 * (x ^ 2 + y ^ 2)))
        (by positivity : 0 < (m : ℝ))
      linarith

private lemma im_le_of_Gamma0_six_smul {τ : ℍ} (hτ : τ ∈ regionI ∪ regionII) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 6) : (γ • τ).im ≤ τ.im ∧
      (τ.im ≤ (γ • τ).im → ∃ n : ℤ, ((γ • τ : ℍ) : ℂ) = (τ : ℂ) + n) := by
  by_cases h10 : γ 1 0 = 0
  · have hdet : γ 0 0 * γ 1 1 = 1 := by
      have := (by simpa only [Matrix.det_fin_two] using γ.det_coe :
        γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1)
      rwa [h10, mul_zero, sub_zero] at this
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩ <;>
      refine ⟨le_of_eq (by
        rw [im_smul_SL, h10]; simp [h11, Complex.normSq_one, Complex.normSq_neg]), fun _ ↦ ?_⟩
    · exact ⟨γ 0 1, by rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [algebraMap_int_eq,
        eq_intCast, h00, h10, h11]⟩
    · exact ⟨-γ 0 1, by rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [algebraMap_int_eq,
        eq_intCast, h00, h10, h11, div_neg]; ring⟩
  · have hlt := im_smul_lt_of_mem_regionI_union_regionII hτ hγ h10
    exact ⟨hlt.le, fun hle ↦ absurd hle hlt.not_ge⟩

private lemma gamma0_six_shift_of_tMod_eq {τ₁ τ₂ : ℍ} (h₁ : τ₁ ∈ regionI ∪ regionII)
    (h₂ : τ₂ ∈ regionI ∪ regionII) (heq : tMod τ₁ = tMod τ₂) :
    ∃ n : ℤ, (τ₂ : ℂ) = (τ₁ : ℂ) + n := by
  have him_bw : τ₁.im ≤ τ₂.im := by
    rcases (tMod_eq_iff_Gamma0_six τ₂ τ₁).mp heq.symm with ⟨η, hη, rfl⟩ | ⟨η, hη, hηeq⟩
    · exact (im_le_of_Gamma0_six_smul h₂ hη).1
    · exact ((by rw [hηeq, fricke6_fricke6] : fricke6 (η • τ₂) = τ₁) ▸
        im_fricke6_smul_lt_of_mem_regionI_union_regionII h₂ hη).le
  rcases (tMod_eq_iff_Gamma0_six τ₁ τ₂).mp heq with ⟨γ, hγ, hγeq⟩ | ⟨γ, hγ, hγeq⟩
  · exact hγeq ▸ (im_le_of_Gamma0_six_smul h₁ hγ).2 (hγeq ▸ him_bw)
  · exfalso; linarith [(by rw [hγeq, fricke6_fricke6] : fricke6 (γ • τ₁) = τ₂) ▸
      im_fricke6_smul_lt_of_mem_regionI_union_regionII h₁ hγ]

/-- **Proposition 4 (univalence)**: `tMod` is injective on `regionI`. -/
theorem tMod_injOn_regionI : Set.InjOn tMod regionI := by
  intro τ₁ h₁ τ₂ h₂ heq
  obtain ⟨n, hn⟩ := gamma0_six_shift_of_tMod_eq (Or.inl h₁) (Or.inl h₂) heq
  have h1 := mem_regionI_iff.mp h₁; have h2 := mem_regionI_iff.mp h₂
  have hre : (τ₂ : ℂ).re = (τ₁ : ℂ).re + n := by simpa using congrArg Complex.re hn
  have : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < n),
    by exact_mod_cast (by linarith : (n : ℝ) < 1)⟩
  exact UpperHalfPlane.coe_injective (by rw [hn, show n = 0 by omega, Int.cast_zero, add_zero])

/-- `tMod` is injective on `regionII`. -/
theorem tMod_injOn_regionII : Set.InjOn tMod regionII := fun _ h₁ _ h₂ heq ↦ by
  simpa using congrArg reflUHP (tMod_injOn_regionI (reflUHP_mem_regionI_iff.mpr h₁)
    (reflUHP_mem_regionI_iff.mpr h₂) (by rw [tMod_reflUHP, tMod_reflUHP, heq]))

/-- On `regionI`, `tMod` takes values strictly in `{0 < w.im}`. -/
theorem tMod_im_pos_of_mem_regionI {τ : ℍ} (hτ : τ ∈ regionI) : 0 < (tMod τ).im := by
  have hne0 : ∀ z ∈ regionI, (tMod z).im ≠ 0 := fun z hz h0 ↦ by
    obtain ⟨n, hn⟩ := gamma0_six_shift_of_tMod_eq (Or.inl hz)
      (Or.inr (reflUHP_mem_regionII_iff.mpr hz))
      (by rw [tMod_reflUHP, Complex.conj_eq_iff_im.mpr h0])
    have hre : -(z : ℂ).re = (z : ℂ).re + n := by
      simpa [coe_reflUHP] using congrArg Complex.re hn
    have hzb := mem_regionI_iff.mp hz
    have : (-1 : ℤ) < n ∧ n < 0 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < n),
      by exact_mod_cast (by linarith : (n : ℝ) < 0)⟩
    omega
  have him_sub : tMod '' regionI ⊆ {w : ℂ | 0 < w.im} ∪ {w : ℂ | w.im < 0} := by
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy (tMod z).im 0 with h | h | h
    · exact Or.inr h
    · exact absurd h (hne0 z hz)
    · exact Or.inl h
  have hne : (tMod '' regionI ∩ {w : ℂ | 0 < w.im}).Nonempty := by
    obtain ⟨B, hB⟩ := eventually_atTop.mp tMod_tendsto_zero_atImInfty_regionI.2
    refine ⟨_, ⟨_, ?_, rfl⟩, hB (max 2 B) (le_max_right 2 B)⟩
    have hz_eq : (1 / 4 + Complex.I * ↑(max 2 B) : ℂ) =
        ((1 / 4 : ℝ) : ℂ) + Complex.I * ((max 2 B : ℝ) : ℂ) := by push_cast; ring
    refine box_mem_regionI (z := 1 / 4 + Complex.I * ↑(max 2 B)) ?_ ?_ ?_
    · rw [hz_eq]; simp
    · rw [hz_eq]; simp; norm_num
    · rw [hz_eq]; simp
  have hconn : IsPreconnected (tMod '' regionI) :=
    isPreconnected_regionI.image tMod tMod_mdifferentiable.continuous.continuousOn
  exact hconn.subset_left_of_subset_union (isOpen_Ioi.preimage Complex.continuous_im)
    (isOpen_Iio.preimage Complex.continuous_im) (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith)
    him_sub hne ⟨τ, hτ, rfl⟩

/-- On `regionII`, `tMod` takes values strictly in `{w.im < 0}`. -/
theorem tMod_im_neg_of_mem_regionII {τ : ℍ} (hτ : τ ∈ regionII) : (tMod τ).im < 0 := by
  have h := tMod_im_pos_of_mem_regionI (reflUHP_mem_regionI_iff.mpr hτ)
  rw [tMod_reflUHP, Complex.conj_im] at h; linarith

/-- On `closure regionI \ regionI`, `tMod τ` is real. -/
theorem tMod_im_eq_zero_of_mem_closure_diff_regionI {τ : ℍ}
    (hτ : τ ∈ closure regionI \ regionI) : (tMod τ).im = 0 := by
  have hb := mem_closure_regionI_bounds hτ.1
  rw [← Complex.conj_eq_iff_im, ← tMod_reflUHP]
  by_cases h0 : (τ : ℂ).re = 0
  · rw [show reflUHP τ = τ from UpperHalfPlane.coe_injective (by
      rw [coe_reflUHP]; apply Complex.ext <;> simp [show τ.re = 0 from h0])]
  · by_cases hhalf : (τ : ℂ).re = 1 / 2
    · have hT : ModularGroup.T • reflUHP τ = τ := UpperHalfPlane.coe_injective <| by
        rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, coe_reflUHP]
        apply Complex.ext <;> simp [show τ.re = 1 / 2 from hhalf]; ring
      conv_rhs => rw [← hT]
      rw [tMod_smul_Gamma0_six (by rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; decide)]
    · by_cases hns1 : Complex.normSq (τ : ℂ) = 1 / 6
      · have hfr : fricke6 τ = reflUHP τ := UpperHalfPlane.coe_injective <| by
          rw [coe_fricke6, coe_reflUHP, div_eq_iff (mul_ne_zero (by norm_num) τ.ne_zero)]
          have hmul : (τ : ℂ) * starRingEnd ℂ (τ : ℂ) = 1 / 6 := by
            rw [Complex.mul_conj, hns1]; norm_num
          linear_combination 6 * hmul
        rw [← hfr, tMod_fricke6]
      · have hns2 : Complex.normSq ((τ : ℂ) - 5 / 12) = 1 / 144 := by_contra fun hne ↦ hτ.2
          (mem_regionI_iff.mpr ⟨lt_of_le_of_ne hb.1 (Ne.symm h0), lt_of_le_of_ne hb.2.1 hhalf,
            lt_of_le_of_ne hb.2.2.1 (Ne.symm hns1), lt_of_le_of_ne hb.2.2.2 (Ne.symm hne)⟩)
        rw [← matB_inv_smul_reflUHP_of_normSq hns2, tMod_smul_Gamma1_six matB_inv_mem_Gamma1_six]

/-- Nonvanishing of `deriv (tMod ∘ ofComplex) τ` away from `(√2 ± 1)^4`. -/
theorem deriv_tMod_comp_ofComplex_ne_zero {τ : ℍ}
    (ht1 : tMod τ ≠ (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ))
    (ht2 : tMod τ ≠ (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ)) :
    deriv (tMod ∘ UpperHalfPlane.ofComplex) τ ≠ 0 := by
  let R : ℂ → ℂ := fun Y ↦ Y * (1 - 9 * Y) / (1 - Y)
  have hev : (tMod ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      (R ∘ (yMod ∘ UpperHalfPlane.ofComplex)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z _
    simp only [Function.comp_apply, R, tMod_eq_yMod]
  set Y := yMod τ; have h1Y : 1 - Y ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ).symm
  have hR : HasDerivAt R (((1 * (1 - 9 * Y) + Y * (0 - 9 * 1)) * (1 - Y) -
        Y * (1 - 9 * Y) * (0 - 1)) / (1 - Y) ^ 2) ((yMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) := by
    rw [show (yMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ) = Y by
      simp [Y, UpperHalfPlane.ofComplex_apply]]
    exact ((hasDerivAt_id Y).mul ((hasDerivAt_const Y (1 : ℂ)).sub
      ((hasDerivAt_id Y).const_mul 9))).div ((hasDerivAt_const Y (1 : ℂ)).sub (hasDerivAt_id Y)) h1Y
  have hg : HasDerivAt (yMod ∘ UpperHalfPlane.ofComplex)
      (deriv (yMod ∘ UpperHalfPlane.ofComplex) τ) τ :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex yMod_mdifferentiable
      τ.im_pos).differentiableAt.hasDerivAt
  have hder : deriv (tMod ∘ UpperHalfPlane.ofComplex) τ =
      ((9 * Y ^ 2 - 18 * Y + 1) / (1 - Y) ^ 2) * deriv (yMod ∘ UpperHalfPlane.ofComplex) τ := by
    rw [hev.deriv_eq]; change deriv (R ∘ (yMod ∘ UpperHalfPlane.ofComplex)) (τ : ℂ) = _
    rw [(hR.comp (τ : ℂ) hg).deriv]; congr 1; ring
  have hid := tMod_quad_eq_yMod_sq τ
  have hpoly_ne : 9 * Y ^ 2 - 18 * Y + 1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide), t_quad_factor, mul_eq_zero, mul_eq_zero] at hid
    rcases hid with h | h | h
    · exact pow_ne_zero 2 h1Y h
    · exact ht1 (sub_eq_zero.mp h)
    · exact ht2 (sub_eq_zero.mp h)
  rw [hder]
  exact mul_ne_zero
    (div_ne_zero hpoly_ne (pow_ne_zero 2 h1Y)) (deriv_yMod_comp_ofComplex_ne_zero τ)

/-- On `regionI`, `deriv (tMod ∘ ofComplex) τ ≠ 0`. -/
theorem deriv_tMod_comp_ofComplex_ne_zero_of_mem_regionI {τ : ℍ} (hτ : τ ∈ regionI) :
    deriv (tMod ∘ UpperHalfPlane.ofComplex) τ ≠ 0 := by
  have him := (tMod_im_pos_of_mem_regionI hτ).ne'
  exact deriv_tMod_comp_ofComplex_ne_zero
    (fun h ↦ him (by rw [h, Complex.ofReal_im])) (fun h ↦ him (by rw [h, Complex.ofReal_im]))

/-- On `regionII`, `deriv (tMod ∘ ofComplex) τ ≠ 0`. -/
theorem deriv_tMod_comp_ofComplex_ne_zero_of_mem_regionII {τ : ℍ} (hτ : τ ∈ regionII) :
    deriv (tMod ∘ UpperHalfPlane.ofComplex) τ ≠ 0 := by
  have him := (tMod_im_neg_of_mem_regionII hτ).ne
  exact deriv_tMod_comp_ofComplex_ne_zero
    (fun h ↦ him (by rw [h, Complex.ofReal_im])) (fun h ↦ him (by rw [h, Complex.ofReal_im]))

/-- Compact height-truncated subset of `closure regionI`: `δ ≤ im τ ≤ B`. -/
def KRegionI (B δ : ℝ) : Set ℍ :=
  closure regionI ∩ {τ : ℍ | δ ≤ (τ : ℂ).im ∧ (τ : ℂ).im ≤ B}

/-- Definitional equality for `KRegionI`. -/
theorem KRegionI_def (B δ : ℝ) :
    KRegionI B δ = closure regionI ∩ {τ : ℍ | δ ≤ (τ : ℂ).im ∧ (τ : ℂ).im ≤ B} := by rw [KRegionI]

/-- Membership characterization for `KRegionI`. -/
@[simp] theorem mem_KRegionI_iff {B δ : ℝ} {τ : ℍ} :
    τ ∈ KRegionI B δ ↔ τ ∈ closure regionI ∧ δ ≤ (τ : ℂ).im ∧ (τ : ℂ).im ≤ B := by
  rw [KRegionI_def]; rfl

/-- `KRegionI B δ` is compact for `0 < δ`. -/
theorem isCompact_KRegionI (B δ : ℝ) (hδ : 0 < δ) : IsCompact (KRegionI B δ) := by
  have hc := UpperHalfPlane.continuous_coe
  have hcl : IsClosed (KRegionI B δ) := isClosed_closure.inter
    ((isClosed_Ici.preimage (Complex.continuous_im.comp hc)).inter
      (isClosed_Iic.preimage (Complex.continuous_im.comp hc)))
  let boxC : Set ℂ :=
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * p.2) '' (Icc 0 (1 / 2) ×ˢ Icc δ B)
  have hbox_cpt : IsCompact boxC := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have him_eq : UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' boxC) = boxC :=
    Set.image_preimage_eq_iff.mpr fun z ⟨p, hp, hpeq⟩ ↦ ⟨UpperHalfPlane.ofComplex z,
      coe_ofComplex_eq (by rw [← hpeq]; simp; linarith [hp.2.1])⟩
  refine (UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
    (him_eq ▸ hbox_cpt)).of_isClosed_subset hcl fun τ hτ ↦ ?_
  have hb := mem_closure_regionI_bounds hτ.1
  exact ⟨⟨(τ : ℂ).re, (τ : ℂ).im⟩, ⟨⟨hb.1, hb.2.1⟩, hτ.2.1, hτ.2.2⟩,
    Complex.ext (by simp) (by simp)⟩

/-- Points in `closure regionI` with `‖tMod τ‖ ≤ R` have height bounded away from `0`. -/
theorem exists_im_ge_of_mem_closure_norm_le (R : ℝ) :
    ∃ δ > 0, ∀ τ ∈ closure regionI, ‖tMod τ‖ ≤ R → δ ≤ (τ : ℂ).im := by
  have hU_mem : (OnePoint.some '' Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 (∞ : OnePoint ℂ) :=
    ((OnePoint.isOpen_compl_image_coe).mpr ⟨Metric.isClosed_closedBall,
      isCompact_closedBall 0 R⟩).mem_nhds fun ⟨_, _, h⟩ ↦ OnePoint.coe_ne_infty _ h
  obtain ⟨S, hS, hSU⟩ := Filter.mem_comap.mp (Filter.mem_map.mp (tMod_tendsto_infty_at_half hU_mem))
  obtain ⟨V, hV, hVS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨Real.sqrt (min (1 / 150) (ε ^ 2 / 2)),
    Real.sqrt_pos.mpr (lt_min (by norm_num) (by positivity)), fun τ hτ hR ↦ ?_⟩
  have hnot_ball : ¬ ‖(τ : ℂ) - 1 / 2‖ < ε := fun hlt ↦ hSU (hVS
    ⟨hball (by simpa [Metric.mem_ball, Complex.dist_eq] using hlt), ⟨τ, hτ, rfl⟩⟩)
    ⟨tMod τ, by simpa [Metric.mem_closedBall, dist_zero_right] using hR, rfl⟩
  have hge_eps : ε ^ 2 ≤ ‖(τ : ℂ) - 1 / 2‖ ^ 2 := by have := le_of_not_gt hnot_ball; nlinarith [hε]
  let x : ℝ := (τ : ℂ).re; let y : ℝ := (τ : ℂ).im; have hb := mem_closure_regionI_bounds hτ
  have hy_sq : min (1 / 150) (ε ^ 2 / 2) ≤ y ^ 2 := by
    rcases le_or_gt x (2 / 5) with hx25 | hx25
    · have h1 := hb.2.2.1; rw [Complex.normSq_apply, ← sq, ← sq] at h1
      exact le_trans (min_le_left _ _) (by nlinarith [hb.1])
    · rcases le_or_gt x (5 / 12) with hx512 | hx512
      · have h2 := hb.2.2.2; rw [normSq_sub_five_twelfths] at h2
        exact le_trans (min_le_left _ _) (by nlinarith)
      · have h2 := hb.2.2.2; rw [normSq_sub_five_twelfths] at h2
        let u : ℝ := 1 / 2 - x; have hu_def : u = 1 / 2 - x := rfl
        have hy_u : u / 12 ≤ y ^ 2 := by
          have hid : (x - 5 / 12) ^ 2 + y ^ 2 - 1 / 144 = y ^ 2 - u * (1 / 6 - u) := by
            rw [hu_def]; ring
          nlinarith [hb.2.1]
        by_contra hlt
        have hy150 : y ^ 2 < 1 / 150 := lt_of_lt_of_le (not_le.mp hlt) (min_le_left _ _)
        have hyeps : y ^ 2 < ε ^ 2 / 2 := lt_of_lt_of_le (not_le.mp hlt) (min_le_right _ _)
        have hnorm : ‖(τ : ℂ) - 1 / 2‖ ^ 2 = u ^ 2 + y ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
            Complex.normSq_apply]; simp [x, y, hu_def, sq]; ring
        have hu2 : u ^ 2 ≤ 144 * y ^ 4 := by nlinarith [hb.2.1]
        have hy4 : 144 * y ^ 4 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
        linarith
  have hy_pos : 0 < y := τ.im_pos; change _ ≤ y
  rw [← Real.sqrt_sq hy_pos.le]; exact Real.sqrt_le_sqrt hy_sq

/-- Points `τ : ℍ` with `0 < c ≤ ‖tMod τ‖` have height bounded above. -/
theorem exists_im_le_of_norm_ge {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ τ : ℍ, c ≤ ‖tMod τ‖ → (τ : ℂ).im ≤ B := by
  have hev := tMod_tendsto_atImInfty_zero (Metric.ball_mem_nhds 0 hc)
  rw [UpperHalfPlane.atImInfty, Filter.mem_map, Filter.mem_comap] at hev
  obtain ⟨S, hS, hSt⟩ := hev; obtain ⟨B, hB⟩ := Filter.mem_atTop_sets.mp hS
  refine ⟨B, fun τ hτ ↦ by_contra fun hgt ↦ ?_⟩
  have hball := hSt (hB τ.im (le_of_not_ge (by simpa [UpperHalfPlane.coe_im] using hgt)))
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hball; linarith

/-- **Proposition 4 (surjectivity onto `ℍ`)**: `tMod '' regionI = {w : ℂ | 0 < w.im}`. -/
theorem tMod_image_regionI : tMod '' regionI = {w : ℂ | 0 < w.im} := by
  have hisOpen : IsOpen (tMod '' regionI) := by
    let U : Set ℂ := UpperHalfPlane.coe '' regionI
    have hU_open : IsOpen U := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap regionI isOpen_regionI
    have hU_an : AnalyticOnNhd ℂ (tMod ∘ UpperHalfPlane.ofComplex) U := fun _ ⟨τ, _, h⟩ ↦
      h ▸ TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex tMod_mdifferentiable τ.im_pos
    rcases hU_an.is_constant_or_isOpen (isPreconnected_regionI.image UpperHalfPlane.coe
        UpperHalfPlane.continuous_coe.continuousOn) with ⟨w₀, hw₀⟩ | hopen
    · obtain ⟨τ₀, hτ₀⟩ := nonempty_regionI
      have hev : (tMod ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ₀ : ℂ)] fun _ ↦ w₀ := by
        filter_upwards [hU_open.mem_nhds ⟨τ₀, hτ₀, rfl⟩] with z hz; exact hw₀ z hz
      exact absurd (by rw [hev.deriv_eq, deriv_const])
        (deriv_tMod_comp_ofComplex_ne_zero_of_mem_regionI hτ₀)
    · rw [show tMod '' regionI = (tMod ∘ UpperHalfPlane.ofComplex) '' U by
        ext w; exact ⟨fun ⟨τ, hτ, h⟩ ↦ ⟨_, ⟨τ, hτ, rfl⟩, by simpa using h⟩,
          fun ⟨_, ⟨τ, hτ, rfl⟩, h⟩ ↦ ⟨τ, hτ, by simpa using h⟩⟩]
      exact hopen U Subset.rfl hU_open
  refine Set.Subset.antisymm (fun _ ⟨τ, hτ, h⟩ ↦ h ▸ tMod_im_pos_of_mem_regionI hτ) ?_
  have hconv : Convex ℝ {w : ℂ | 0 < w.im} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | _ <;>
      [rw [zero_add] at hab; nlinarith [hx, hy]]; rw [hab]; linarith
  obtain ⟨τ₀, hτ₀⟩ := nonempty_regionI
  refine hconv.isPreconnected.subset_of_closure_inter_subset hisOpen
    ⟨tMod τ₀, tMod_im_pos_of_mem_regionI hτ₀, τ₀, hτ₀, rfl⟩ fun w ⟨hw_cl, hw_im⟩ ↦ ?_
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hw_im
  obtain ⟨δ, hδ, hδ_le⟩ := exists_im_ge_of_mem_closure_norm_le (2 * ‖w‖)
  obtain ⟨B, hB_ge⟩ := exists_im_le_of_norm_ge (by positivity : 0 < ‖w‖ / 2)
  have hKcl : IsClosed (tMod '' KRegionI B δ) :=
    ((isCompact_KRegionI B δ hδ).image tMod_mdifferentiable.continuous).isClosed
  obtain ⟨wn, hwn_mem, hwn_lim⟩ := mem_closure_iff_seq_limit.mp hw_cl
  choose zn hzn_mem hzn_eq using hwn_mem
  have hev_K : ∀ᶠ n in atTop, wn n ∈ tMod '' KRegionI B δ := by
    filter_upwards [hwn_lim (Metric.ball_mem_nhds w (by positivity : 0 < ‖w‖ / 2))] with n hn
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← hzn_eq n] at hn
    have h1 : ‖w‖ - ‖tMod (zn n)‖ ≤ ‖tMod (zn n) - w‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le w (tMod (zn n))
    have h2 := norm_sub_norm_le (tMod (zn n)) w
    exact ⟨zn n, ⟨subset_closure (hzn_mem n),
      hδ_le _ (subset_closure (hzn_mem n)) (by linarith), hB_ge _ (by linarith)⟩, hzn_eq n⟩
  obtain ⟨τ, hτK, rfl⟩ := hKcl.mem_of_tendsto hwn_lim hev_K
  by_cases hI : τ ∈ regionI
  · exact ⟨τ, hI, rfl⟩
  · exact absurd (tMod_im_eq_zero_of_mem_closure_diff_regionI ⟨hτK.1, hI⟩)
      (by linarith [hw_im.out])

/-- **Proposition 4**: `tMod` maps `regionI` bijectively onto `{w : ℂ | 0 < w.im}`. -/
theorem tMod_bijOn_regionI : Set.BijOn tMod regionI {w : ℂ | 0 < w.im} :=
  ⟨fun _ hτ ↦ tMod_im_pos_of_mem_regionI hτ, tMod_injOn_regionI,
    fun _ hw ↦ tMod_image_regionI.symm ▸ hw⟩

/-- `tMod` maps `regionII` bijectively onto `{w : ℂ | w.im < 0}`. -/
theorem tMod_bijOn_regionII : Set.BijOn tMod regionII {w : ℂ | w.im < 0} := by
  refine ⟨fun _ hτ ↦ tMod_im_neg_of_mem_regionII hτ, tMod_injOn_regionII, fun w hw ↦ ?_⟩
  obtain ⟨τ, hτ, hτeq⟩ := tMod_bijOn_regionI.surjOn
    (by simp only [Complex.conj_im]; linarith [hw.out] : 0 < (starRingEnd ℂ w).im)
  exact ⟨reflUHP τ, reflUHP_mem_regionII_iff.mpr hτ, by rw [tMod_reflUHP, hτeq, Complex.conj_conj]⟩

end Papers.arxiv_2607_17123
