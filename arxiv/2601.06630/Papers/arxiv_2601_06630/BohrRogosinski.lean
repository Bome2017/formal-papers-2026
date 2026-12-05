module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, "Sharp Bohr-Rogosinski radii for Schwarz functions and Euler operators in
   C^n", arXiv:2601.06630v1, https://arxiv.org/abs/2601.06630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06630.Basic

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Multidimensional Bohr and Bohr--Rogosinski Radii on the Unit Polydisc

Formalizes Theorems 2.1 and 2.2, Corollary 4.1, and their 1D specializations (Theorems A, B,
and C) for `Complex.IsPolydiscSchur n` and `IsPolydiscSchwarzClass n m` on
`Metric.ball (0 : Fin n → ℂ) 1` (`arXiv:2601.06630v1`, `Ahamed+Majumder+Sarkar_6.tex`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `bohrSum_le_one_of_norm_le`, `bohrSum_le_one_of_sqrt_norm_le`,
  `not_sharp_one_div_three_mul_nat`, `exists_isPolydiscStrictSchur_one_lt_bohrSum_finOne`,
  `classicalBohr_finOne`: Theorem 2.1, Boas--Khavinson improvement, `n = 1` sharpness, Theorem A.
* `psiBohrRogosinski`, `bohrRogosinskiRadius`, `bohrRogosinskiLimitRadius`,
  `tendsto_bohrRogosinskiRadius_atTop_N`, `tendsto_bohrRogosinskiRadius_atTop_m`: Theorem 2.2
  polynomial, root `R_{m,n,N}`, and limits in `N` and `m`.
* `bohrRogosinskiTailSum`, `bohrRogosinskiTailSum_le_one`, `bohrRogosinskiSum_le_one`,
  `bohrRogosinskiSum_pow_le_one`: Theorem 2.2, Corollary 4.1, `n = 1` sharpness, non-sharpness.
* `theoremC_finOne`, `bohrRogosinskiSqRadius`, `theoremB_partOne_finOne`,
  `theoremB_partTwo_finOne`: 1D Theorems C and B (repaired `(1 - r) ^ 2` polynomials).
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2601_06630

/-! ### Private Algebraic, Schwarz, and Root-Finding Helpers -/

section Helpers

private lemma norm_zero_add_one_sub_sq_mul_div_le_one {x ρ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hρ3 : ρ ≤ 1 / 3) : x + (1 - x ^ 2) * ρ / (1 - ρ) ≤ 1 := by
  have hden : 0 < 1 - ρ := by linarith
  have hid : 1 - (x + (1 - x ^ 2) * ρ / (1 - ρ)) =
      (1 - x) * (1 - (2 + x) * ρ) / (1 - ρ) := by field_simp [hden.ne']; ring
  linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (by nlinarith : 0 ≤ 1 - (2 + x) * ρ))
    hden.le]

private lemma mobius_add_tail_le_one {x u p q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u)
    (hp0 : 0 ≤ p) (hq1 : q < 1) (hψ : 2 * p * (1 + u) - (1 - q) * (1 - u) ≤ 0) :
    (x + u) / (1 + x * u) + (1 - x ^ 2) * p / (1 - q) ≤ 1 := by
  have hd1 : 0 < 1 + x * u := by positivity
  have hd2 : 0 < 1 - q := sub_pos.mpr hq1
  have hid : (x + u) / (1 + x * u) + (1 - x ^ 2) * p / (1 - q) - 1 = (1 - x) *
      ((1 + x) * p * (1 + x * u) - (1 - q) * (1 - u)) / ((1 + x * u) * (1 - q)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  have hfac : (1 + x) * p * (1 + x * u) - (1 - q) * (1 - u) ≤
      2 * p * (1 + u) - (1 - q) * (1 - u) := by
    nlinarith [mul_le_mul (by linarith : 1 + x ≤ 2) (by nlinarith : 1 + x * u ≤ 1 + u)
      (by positivity) zero_le_two]
  linarith [div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1) (hfac.trans hψ)) (mul_pos hd1 hd2).le]

private lemma isPolydiscSchur_norm_comp_le {n m : ℕ} {f : (Fin n → ℂ) → ℂ}
    {ω : (Fin n → ℂ) → (Fin n → ℂ)} (hm : 1 ≤ m) (hf : Complex.IsPolydiscSchur n f)
    (hω : IsPolydiscSchwarzClass n m ω) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    ‖f (ω z)‖ ≤ (‖f 0‖ + ‖z‖ ^ m) / (1 + ‖f 0‖ * ‖z‖ ^ m) := by
  refine (hf.norm_le_add_div_one_add_mul (hω.mapsTo_ball hm hz)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)] :
    0 ≤ 1 - ‖f 0‖ ^ 2) (sub_nonneg.mpr (hω.norm_le_pow hz))]

private lemma strictMonoOn_mul_sub_mul {f₁ f₂ g₁ g₂ : ℝ → ℝ} {s : Set ℝ}
    (hf₁ : StrictMonoOn f₁ s) (hf₂ : MonotoneOn f₂ s) (hf₁0 : ∀ r ∈ s, 0 ≤ f₁ r)
    (hf₂0 : ∀ r ∈ s, 0 < f₂ r) (hg₁ : AntitoneOn g₁ s) (hg₂ : AntitoneOn g₂ s)
    (hg₁0 : ∀ r ∈ s, 0 ≤ g₁ r) (hg₂0 : ∀ r ∈ s, 0 ≤ g₂ r) :
    StrictMonoOn (fun r ↦ f₁ r * f₂ r - g₁ r * g₂ r) s := by
  rintro r₁ hr₁ r₂ hr₂ hlt
  have hf : f₁ r₁ * f₂ r₁ < f₁ r₂ * f₂ r₂ := lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (hf₁ hr₁ hr₂ hlt) (hf₂0 r₁ hr₁))
    (mul_le_mul_of_nonneg_left (hf₂ hr₁ hr₂ hlt.le) (hf₁0 r₂ hr₂))
  have hg : g₁ r₂ * g₂ r₂ ≤ g₁ r₁ * g₂ r₁ :=
    mul_le_mul (hg₁ hr₁ hr₂ hlt.le) (hg₂ hr₁ hr₂ hlt.le) (hg₂0 r₂ hr₂) (hg₁0 r₁ hr₁)
  linarith

private lemma existsUnique_root_Ioo_of_strictMonoOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn g (Icc a b)) (hm : StrictMonoOn g (Icc a b)) (ha : g a < 0)
    (hb : 0 < g b) : ∃! r : ℝ, r ∈ Ioo a b ∧ g r = 0 := by
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc hab.le hc ⟨ha.le, hb.le⟩
  exact ⟨r, ⟨⟨lt_of_le_of_ne hr.1 (fun h ↦ ha.ne (h.symm ▸ hgr)),
    lt_of_le_of_ne hr.2 (fun h ↦ hb.ne' (h ▸ hgr))⟩, hgr⟩,
    fun y ⟨hy, hgy⟩ ↦ hm.injOn ⟨hy.1.le, hy.2.le⟩ hr (hgy.trans hgr.symm)⟩

private lemma exists_near_one_pos {G : ℝ → ℝ} (hGc : ContinuousAt G 1) (hG1 : 0 < G 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1, 0 < G a :=
  (nhdsLT_neBot (1 : ℝ)).nonempty_of_mem <| Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
    ((hGc.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hG1))

private lemma tsum_le_div_one_sub_of_le_mul_pow (f : ℕ → ℝ) {C q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hf0 : ∀ k, 0 ≤ f k) (hf : ∀ k, f k ≤ C * q ^ k) :
    ∑' k : ℕ, f k ≤ C / (1 - q) := by
  have hg : Summable fun k : ℕ ↦ C * q ^ k := (summable_geometric_of_lt_one hq0 hq1).mul_left C
  exact ((hg.of_nonneg_of_le hf0 hf).tsum_le_tsum hf hg).trans_eq <| by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

private lemma slice_finOne_eq {f : (Fin 1 → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : Fin 1 → ℂ) 1)) (z : Fin 1 → ℂ) (k : ℕ) :
    (∑ α ∈ Complex.degreeEqFinset 1 k,
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j) =
      ‖Complex.taylorCoeffAtZero (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) k‖ * ‖z 0‖ ^ k := by
  have hdeg : Complex.degreeEqFinset 1 k = {fun _ ↦ k} := by
    ext α; rw [Complex.mem_degreeEqFinset_iff, Finset.mem_singleton, MultiIndex.degree_def,
      Fin.sum_univ_one]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by rw [h]⟩
  rw [hdeg, Finset.sum_singleton, Fin.prod_univ_one, holomorphicTaylorCoeff_finOne hf k]

private lemma isPolydiscSchur_of_isBoundedByOneOnDisc {g : ℂ → ℂ}
    (hg : Complex.IsBoundedByOneOnDisc g) :
    Complex.IsPolydiscSchur 1 (fun w : Fin 1 → ℂ ↦ g (w 0)) :=
  isPolydiscSchur_finOne_iff.mpr
    (Complex.isDiskSchur_iff.mpr ⟨hg.differentiableOn, fun _ hw ↦ hg.norm_le_one hw⟩)

private lemma tsum_taylorCoeffAtZero_bohrExtremal_tail {N : ℕ} (hN : 1 ≤ N) {a r : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + N)‖ * r ^ (k + N) =
      (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) := by
  rw [show (fun k : ℕ ↦ ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + N)‖ *
      r ^ (k + N)) = fun k : ℕ ↦ ((1 - a ^ 2) * a ^ (N - 1) * r ^ N) * (a * r) ^ k from
    funext fun k ↦ by
      rw [show k + N = k + (N - 1) + 1 by omega,
        Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha0, ha1⟩ (k + (N - 1)),
        pow_add a, show k + (N - 1) + 1 = N + k by omega, pow_add r, mul_pow]; ring]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ha0 hr0) (by nlinarith), div_eq_mul_inv]

end Helpers

/-! ### Section 1: Theorem 2.1, Boas--Khavinson Improvement, and 1D Theorem A -/

section Theorem21

/-- **Theorem 2.1 (product form)**: for `f ∈ IsPolydiscSchur n` and `(n : ℝ) * ‖z‖ ≤ 1 / 3`,
`bohrSum f z ≤ 1`. -/
theorem bohrSum_le_one_of_mul_norm_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : (n : ℝ) * ‖z‖ ≤ 1 / 3) :
    bohrSum f z ≤ 1 :=
  (bohrSum_le_add_mul hf (by linarith)).trans <|
    norm_zero_add_one_sub_sq_mul_div_le_one (norm_nonneg (f 0)) hf.norm_apply_zero_le_one hz

/-- **Theorem 2.1 (`1 / (3 * n)` polydisc Bohr inequality)**: for `1 ≤ n`,
`f ∈ IsPolydiscSchur n`, and `‖z‖ ≤ 1 / (3 * (n : ℝ))`, `bohrSum f z ≤ 1`. -/
theorem bohrSum_le_one_of_norm_le {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : ‖z‖ ≤ 1 / (3 * (n : ℝ))) :
    bohrSum f z ≤ 1 :=
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  bohrSum_le_one_of_mul_norm_le hf <|
    (mul_le_mul_of_nonneg_left hz hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])

/-- **Boas--Khavinson improved polydisc Bohr bound**: for `1 ≤ n`, `f ∈ IsPolydiscSchur n`, and
`Real.sqrt n * ‖z‖ ≤ 1 / 3`, `bohrSum f z ≤ 1`. -/
theorem bohrSum_le_one_of_sqrt_norm_le {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : Real.sqrt n * ‖z‖ ≤ 1 / 3) :
    bohrSum f z ≤ 1 := by
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hz_ball : z ∈ ball (0 : Fin n → ℂ) 1 := by
    rw [mem_ball_zero_iff]; nlinarith [norm_nonneg z]
  rw [bohrSum_eq_norm_zero_add_tsum hf hz_ball]
  have htail := bohrTail_le_sqrt hf (K := 1) le_rfl (by linarith)
  rw [pow_one] at htail
  linarith [norm_zero_add_one_sub_sq_mul_div_le_one (norm_nonneg (f 0))
    hf.norm_apply_zero_le_one hz]

/-- For `2 ≤ n`, `1 / (3 * n) < 1 / (3 * Real.sqrt n)` and `bohrSum f z ≤ 1` holds on the
strictly larger Boas--Khavinson polydisc `‖z‖ ≤ 1 / (3 * Real.sqrt n)`. -/
theorem not_sharp_one_div_three_mul_nat {n : ℕ} (hn : 2 ≤ n) :
    1 / (3 * (n : ℝ)) < 1 / (3 * Real.sqrt n) ∧
      ∀ (f : (Fin n → ℂ) → ℂ), Complex.IsPolydiscSchur n f →
        ∀ z : Fin n → ℂ, ‖z‖ ≤ 1 / (3 * Real.sqrt n) → bohrSum f z ≤ 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : Real.sqrt n < n := by nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)]
  refine ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith), fun f hf z hz ↦
    bohrSum_le_one_of_sqrt_norm_le (by omega) hf
      ((mul_le_mul_of_nonneg_left hz hs0.le).trans_eq (by field_simp [hs0.ne']))⟩

/-- **Sharpness of `1 / 3` at `n = 1`**: for every `r ∈ (1 / 3, 1)`, there exists
`f ∈ IsPolydiscStrictSchur 1` such that `1 < bohrSum f z` whenever `‖z‖ = r`. -/
theorem exists_isPolydiscStrictSchur_one_lt_bohrSum_finOne {r : ℝ} (hr3 : 1 / 3 < r)
    (hr1 : r < 1) :
    ∃ f : (Fin 1 → ℂ) → ℂ, Complex.IsPolydiscStrictSchur 1 f ∧
      ∀ z : Fin 1 → ℂ, ‖z‖ = r → 1 < bohrSum f z := by
  let a : ℝ := (max 0 ((1 - r) / (2 * r)) + 1) / 2
  have hm_lt : max 0 ((1 - r) / (2 * r)) < 1 :=
    max_lt zero_lt_one ((div_lt_one (by linarith)).mpr (by linarith))
  have ha : a ∈ Ioo (max 0 ((1 - r) / (2 * r))) 1 :=
    ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hf := isPolydiscStrictSchur_multidimBohrExtremal_finOne
    ⟨(le_max_left 0 _).trans ha.1.le, ha.2⟩
  refine ⟨multidimBohrExtremal 1 a, hf, fun z hz ↦ ?_⟩
  have hz0 : ‖z 0‖ = r := le_antisymm ((norm_le_pi_norm z 0).trans_eq hz)
    (hz.symm.le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg (z 0))).mpr fun i ↦ by
      fin_cases i; exact le_rfl))
  rw [bohrSum_finOne hf.differentiableOn z,
    show (fun ζ : ℂ ↦ multidimBohrExtremal 1 a (fun _ ↦ ζ)) = Complex.bohrExtremal a from
      funext fun ζ ↦ by simp [multidimBohrExtremal_apply], hz0]
  exact Complex.one_lt_bohrMajorant_bohrExtremal hr3 hr1 ha

/-- **1D Specialization (Theorem A)**: `n = 1` specialization of `bohrSum_le_one_of_norm_le`. -/
theorem classicalBohr_finOne {g : ℂ → ℂ} (hg : Complex.IsBoundedByOneOnDisc g) {r : ℝ}
    (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) : Complex.bohrMajorant g r ≤ 1 := by
  let z : Fin 1 → ℂ := fun _ ↦ (r : ℂ)
  have hf := isPolydiscSchur_of_isBoundedByOneOnDisc hg
  have hle := bohrSum_le_one_of_norm_le le_rfl hf (z := z)
    (by rw [pi_norm_const, Complex.norm_of_nonneg hr0]; norm_num; exact hr3)
  rwa [bohrSum_finOne hf.differentiableOn z,
    show ‖z 0‖ = r from Complex.norm_of_nonneg hr0] at hle

end Theorem21

/-! ### Section 2: Characteristic Function $\psi_{m,n,N}$, Radii, and Asymptotic Limits -/

section RadiiAndLimits

/-- The characteristic polynomial
`ψ_{m,n,N}(r) = 2 * (n * r) ^ N * (1 + r ^ m) - (1 - n * r) * (1 - r ^ m)` of Theorem 2.2. -/
def psiBohrRogosinski (m n N : ℕ) (r : ℝ) : ℝ :=
  2 * ((n : ℝ) * r) ^ N * (1 + r ^ m) - (1 - (n : ℝ) * r) * (1 - r ^ m)

/-- Definitional expansion of `psiBohrRogosinski`. -/
theorem psiBohrRogosinski_def (m n N : ℕ) (r : ℝ) :
    psiBohrRogosinski m n N r =
      2 * ((n : ℝ) * r) ^ N * (1 + r ^ m) - (1 - (n : ℝ) * r) * (1 - r ^ m) := by
  rw [psiBohrRogosinski]

/-- Evaluation lemma for `psiBohrRogosinski`. -/
@[simp, grind =]
theorem psiBohrRogosinski_apply (m n N : ℕ) (r : ℝ) :
    psiBohrRogosinski m n N r =
      2 * ((n : ℝ) * r) ^ N * (1 + r ^ m) - (1 - (n : ℝ) * r) * (1 - r ^ m) := by
  rw [psiBohrRogosinski]

/-- Evaluation of `psiBohrRogosinski` at `0`. -/
theorem psiBohrRogosinski_zero {m n N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    psiBohrRogosinski m n N 0 = -1 := by
  rw [psiBohrRogosinski_apply, mul_zero, zero_pow (by omega), zero_pow (by omega)]; norm_num

/-- Evaluation of `psiBohrRogosinski` at `1 / n` for `1 ≤ n`. -/
theorem psiBohrRogosinski_inv_nat {m n N : ℕ} (hn : 1 ≤ n) :
    psiBohrRogosinski m n N (1 / (n : ℝ)) = 2 * (1 + (1 / (n : ℝ)) ^ m) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [psiBohrRogosinski_apply, mul_one_div_cancel hn0, one_pow, mul_one, sub_self, zero_mul,
    sub_zero]

private lemma psi_like_strictMonoOn {c : ℝ} (hc1 : 1 ≤ c) {m N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun r : ℝ ↦ 2 * (c * r) ^ N * (1 + r ^ m) - (1 - c * r) * (1 - r ^ m))
      (Icc 0 (1 / c)) :=
  have hc0 : 0 < c := by linarith
  have hN0 : N ≠ 0 := by omega
  strictMonoOn_mul_sub_mul
    (fun r₁ hr₁ r₂ _ hlt ↦ mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hlt hc0) (mul_nonneg hc0.le hr₁.1) hN0)
      zero_lt_two)
    (fun r₁ hr₁ r₂ _ hle ↦ by linarith [pow_le_pow_left₀ hr₁.1 hle m])
    (fun r hr ↦ mul_nonneg zero_le_two (pow_nonneg (mul_nonneg hc0.le hr.1) N))
    (fun r hr ↦ add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hr.1 m))
    (fun r₁ _ r₂ _ hle ↦ by nlinarith)
    (fun r₁ hr₁ r₂ _ hle ↦ by linarith [pow_le_pow_left₀ hr₁.1 hle m])
    (fun r hr ↦ sub_nonneg.mpr ((le_div_iff₀' hc0).mp hr.2))
    (fun r hr ↦ sub_nonneg.mpr (pow_le_one₀ hr.1 (hr.2.trans ((div_le_one hc0).mpr hc1))))

/-- Strict monotonicity of `psiBohrRogosinski m n N` on `[0, 1 / n]` for `1 ≤ n, N`. -/
theorem psiBohrRogosinski_strictMonoOn {m n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    StrictMonoOn (psiBohrRogosinski m n N) (Icc 0 (1 / (n : ℝ))) := fun _ hr₁ _ hr₂ hlt ↦ by
  simpa only [psiBohrRogosinski_apply] using
    psi_like_strictMonoOn (by exact_mod_cast hn : (1 : ℝ) ≤ n) hN hr₁ hr₂ hlt

private lemma existsUnique_bohrRogosinskiRadius {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Ioo 0 (1 / (n : ℝ)) ∧ psiBohrRogosinski m n N r = 0 := by
  have hc : Continuous (fun r : ℝ ↦ psiBohrRogosinski m n N r) := by
    simp only [psiBohrRogosinski_apply]; fun_prop
  exact existsUnique_root_Ioo_of_strictMonoOn (one_div_pos.mpr (by exact_mod_cast hn))
    hc.continuousOn (psiBohrRogosinski_strictMonoOn hn hN)
    (by rw [psiBohrRogosinski_zero hm hN]; norm_num)
    (by rw [psiBohrRogosinski_inv_nat hn]; positivity)

/-- The sharp multidimensional Bohr--Rogosinski radius `R_{m,n,N}` in `(0, 1 / n)`. -/
noncomputable def bohrRogosinskiRadius (m n N : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ N then
    Classical.choose (existsUnique_bohrRogosinskiRadius h.1 h.2.1 h.2.2).exists
  else 0

/-- For `1 ≤ m, n, N`, `bohrRogosinskiRadius m n N ∈ (0, 1 / n)`. -/
theorem bohrRogosinskiRadius_mem_Ioo {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    bohrRogosinskiRadius m n N ∈ Ioo 0 (1 / (n : ℝ)) := by
  rw [bohrRogosinskiRadius]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_bohrRogosinskiRadius hm hn hN).exists).1
  · exact absurd ⟨hm, hn, hN⟩ h

/-- For `1 ≤ m, n, N`, `bohrRogosinskiRadius m n N` is a root of `psiBohrRogosinski m n N`. -/
theorem psiBohrRogosinski_eq_zero {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    psiBohrRogosinski m n N (bohrRogosinskiRadius m n N) = 0 := by
  rw [bohrRogosinskiRadius]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_bohrRogosinskiRadius hm hn hN).exists).2
  · exact absurd ⟨hm, hn, hN⟩ h

/-- Any root of `psiBohrRogosinski m n N` in `[0, 1 / n]` equals `bohrRogosinskiRadius m n N`. -/
theorem eq_bohrRogosinskiRadius_of_eq_zero {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {r : ℝ} (hr : r ∈ Icc 0 (1 / (n : ℝ))) (hpsi : psiBohrRogosinski m n N r = 0) :
    r = bohrRogosinskiRadius m n N :=
  have hR := bohrRogosinskiRadius_mem_Ioo hm hn hN
  (psiBohrRogosinski_strictMonoOn hn hN).injOn hr ⟨hR.1.le, hR.2.le⟩
    (hpsi.trans (psiBohrRogosinski_eq_zero hm hn hN).symm)

/-- For `0 ≤ r ≤ bohrRogosinskiRadius m n N`, `psiBohrRogosinski m n N r ≤ 0`. -/
theorem psiBohrRogosinski_nonpos_of_le {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ bohrRogosinskiRadius m n N) :
    psiBohrRogosinski m n N r ≤ 0 := by
  have hR := bohrRogosinskiRadius_mem_Ioo hm hn hN
  rw [← psiBohrRogosinski_eq_zero hm hn hN]
  exact (psiBohrRogosinski_strictMonoOn hn hN).monotoneOn
    ⟨hr0, hr.trans hR.2.le⟩ ⟨hR.1.le, hR.2.le⟩ hr

/-- For `bohrRogosinskiRadius m n N < r`, `0 < psiBohrRogosinski m n N r`. -/
theorem psiBohrRogosinski_pos_of_gt {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {r : ℝ} (hr : bohrRogosinskiRadius m n N < r) : 0 < psiBohrRogosinski m n N r := by
  have hR := bohrRogosinskiRadius_mem_Ioo hm hn hN
  have hr0 : 0 < r := hR.1.trans hr
  by_cases hrn : r ≤ 1 / (n : ℝ)
  · rw [← psiBohrRogosinski_eq_zero hm hn hN]
    exact psiBohrRogosinski_strictMonoOn hn hN ⟨hR.1.le, hR.2.le⟩ ⟨hr0.le, hrn⟩ hr
  · have hnr : 1 < (n : ℝ) * r := by
      linarith [(div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp (not_le.mp hrn)]
    rw [psiBohrRogosinski_apply]
    by_cases hr1 : r ≤ 1
    · have h2 : (1 - (n : ℝ) * r) * (1 - r ^ m) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1))
      linarith [show 0 < 2 * ((n : ℝ) * r) ^ N * (1 + r ^ m) by positivity]
    · have hmul : ((n : ℝ) * r - 1) * (r ^ m - 1) < ((n : ℝ) * r) * (1 + r ^ m) := mul_lt_mul
        (by linarith) (by linarith) (sub_pos.mpr (one_lt_pow₀ (not_le.mp hr1) (by omega)))
        (by linarith)
      have hmul2 : ((n : ℝ) * r) * (1 + r ^ m) ≤ 2 * ((n : ℝ) * r) ^ N * (1 + r ^ m) := by
        nlinarith [le_self_pow₀ hnr.le (by omega : N ≠ 0), show 0 < 1 + r ^ m by positivity]
      linarith [show (1 - (n : ℝ) * r) * (1 - r ^ m) = ((n : ℝ) * r - 1) * (r ^ m - 1) by ring]

private lemma lt_bohrRogosinskiRadius_of_neg {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {r : ℝ} (hpsi : psiBohrRogosinski m n N r < 0) : r < bohrRogosinskiRadius m n N := by
  by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
  · linarith [psiBohrRogosinski_eq_zero hm hn hN]
  · linarith [psiBohrRogosinski_pos_of_gt hm hn hN hgt]

private lemma limit_eq_strictMonoOn {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    StrictMonoOn (fun r : ℝ ↦ 2 * ((n : ℝ) * r) ^ N - (1 - (n : ℝ) * r))
      (Icc 0 (1 / (n : ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : N ≠ 0 := by omega
  rintro r₁ ⟨hr₁0, _⟩ r₂ ⟨_, _⟩ hlt
  have h1 : 2 * ((n : ℝ) * r₁) ^ N < 2 * ((n : ℝ) * r₂) ^ N := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hlt hn0) (mul_nonneg hn0.le hr₁0) hN0) zero_lt_two
  linarith [mul_lt_mul_of_pos_left hlt hn0]

private lemma existsUnique_bohrRogosinskiLimitRadius {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Ioo 0 (1 / (n : ℝ)) ∧ 2 * ((n : ℝ) * r) ^ N - (1 - (n : ℝ) * r) = 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact existsUnique_root_Ioo_of_strictMonoOn (one_div_pos.mpr hn_pos)
    (by fun_prop : Continuous _).continuousOn (limit_eq_strictMonoOn hn hN)
    (by simp [zero_pow (by omega : N ≠ 0)]) (by rw [mul_one_div_cancel hn_pos.ne']; norm_num)

/-- The limiting radius `A_{n,N} = lim_{m → ∞} R_{m,n,N}` in `(0, 1 / n)`. -/
noncomputable def bohrRogosinskiLimitRadius (n N : ℕ) : ℝ :=
  if h : 1 ≤ n ∧ 1 ≤ N then
    Classical.choose (existsUnique_bohrRogosinskiLimitRadius h.1 h.2).exists
  else 0

/-- For `1 ≤ n, N`, `bohrRogosinskiLimitRadius n N ∈ (0, 1 / n)`. -/
theorem bohrRogosinskiLimitRadius_mem_Ioo {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    bohrRogosinskiLimitRadius n N ∈ Ioo 0 (1 / (n : ℝ)) := by
  rw [bohrRogosinskiLimitRadius]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_bohrRogosinskiLimitRadius hn hN).exists).1
  · exact absurd ⟨hn, hN⟩ h

/-- For `1 ≤ n, N`, `bohrRogosinskiLimitRadius n N` satisfies `2 * (n * A) ^ N = 1 - n * A`. -/
theorem bohrRogosinskiLimitRadius_eq {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    2 * ((n : ℝ) * bohrRogosinskiLimitRadius n N) ^ N =
      1 - (n : ℝ) * bohrRogosinskiLimitRadius n N := by
  rw [bohrRogosinskiLimitRadius]; split_ifs with h
  · exact sub_eq_zero.mp
      (Classical.choose_spec (existsUnique_bohrRogosinskiLimitRadius hn hN).exists).2
  · exact absurd ⟨hn, hN⟩ h

/-- Uniqueness characterization of `bohrRogosinskiLimitRadius n N` in `[0, 1 / n]`. -/
theorem eq_bohrRogosinskiLimitRadius_of_eq {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Icc 0 (1 / (n : ℝ))) (heq : 2 * ((n : ℝ) * r) ^ N = 1 - (n : ℝ) * r) :
    r = bohrRogosinskiLimitRadius n N :=
  have hA := bohrRogosinskiLimitRadius_mem_Ioo hn hN
  (limit_eq_strictMonoOn hn hN).injOn hr ⟨hA.1.le, hA.2.le⟩
    (sub_eq_zero.mpr heq |>.trans (sub_eq_zero.mpr (bohrRogosinskiLimitRadius_eq hn hN)).symm)

/-- **Theorem 2.2 Remark (b)**: at `N = 1`, `bohrRogosinskiLimitRadius n 1 = 1 / (3 * n)`. -/
theorem bohrRogosinskiLimitRadius_one {n : ℕ} (hn : 1 ≤ n) :
    bohrRogosinskiLimitRadius n 1 = 1 / (3 * (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (eq_bohrRogosinskiLimitRadius_of_eq hn le_rfl
    ⟨by positivity, one_div_le_one_div_of_le (by exact_mod_cast hn) (by linarith)⟩ ?_).symm
  rw [pow_one]; field_simp [hn0]; ring

/-- **Theorem C (`A_2 = 1 / 2`)**: `bohrRogosinskiLimitRadius 1 2 = 1 / 2`. -/
theorem bohrRogosinskiLimitRadius_finOne_two : bohrRogosinskiLimitRadius 1 2 = 1 / 2 :=
  (eq_bohrRogosinskiLimitRadius_of_eq le_rfl (by omega) ⟨by norm_num, by norm_num⟩
    (by norm_num)).symm

/-- **Theorem 2.2 (limit as `N → ∞`)**: `bohrRogosinskiRadius m n N → 1 / n`. -/
theorem tendsto_bohrRogosinskiRadius_atTop_N {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Tendsto (fun N ↦ bohrRogosinskiRadius m n N) atTop (𝓝 (1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · let r : ℝ := max (1 / (2 * (n : ℝ))) ((l + 1 / (n : ℝ)) / 2)
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hrn : r < 1 / (n : ℝ) :=
      max_lt (one_div_lt_one_div_of_lt hn_pos (by linarith)) (by linarith)
    have hnr1 : (n : ℝ) * r < 1 := (lt_div_iff₀' hn_pos).mp hrn
    have hlim : Tendsto (fun N : ℕ ↦ psiBohrRogosinski m n N r) atTop
        (𝓝 (-(1 - (n : ℝ) * r) * (1 - r ^ m))) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hn_pos.le hr0.le) hnr1
      simpa only [psiBohrRogosinski_apply, mul_zero, zero_mul, zero_sub, neg_mul] using
        ((hp.const_mul (2 : ℝ)).mul_const (1 + r ^ m)).sub
          (tendsto_const_nhds (x := (1 - (n : ℝ) * r) * (1 - r ^ m)))
    have hpowm : r ^ m < 1 := pow_lt_one₀ hr0.le
      (hrn.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast hn))) (by omega)
    have hneg : -(1 - (n : ℝ) * r) * (1 - r ^ m) < 0 := by
      nlinarith [sub_pos.mpr hnr1, sub_pos.mpr hpowm]
    filter_upwards [eventually_ge_atTop 1, hlim (Iio_mem_nhds hneg)] with N hN hpsi
    exact (lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans
      (lt_bohrRogosinskiRadius_of_neg hm hn hN hpsi)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (bohrRogosinskiRadius_mem_Ioo hm hn hN).2.trans hu

/-- **Theorem C (`lim_{N → ∞} R_{m,N} = 1`)**: at `n = 1`, `bohrRogosinskiRadius m 1 N → 1`. -/
theorem tendsto_bohrRogosinskiRadius_finOne_atTop_N {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N ↦ bohrRogosinskiRadius m 1 N) atTop (𝓝 1) := by
  simpa using tendsto_bohrRogosinskiRadius_atTop_N hm le_rfl

/-- **Theorem 2.2 (`lim_{N → ∞} R_{m,n,N} = 1 / n` for `n ≥ 2`)**. -/
theorem tendsto_bohrRogosinskiRadius_atTop_N_of_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    Tendsto (fun N ↦ bohrRogosinskiRadius m n N) atTop (𝓝 (1 / (n : ℝ))) :=
  tendsto_bohrRogosinskiRadius_atTop_N hm (by omega)

/-- **Theorem 2.2 (limit as `m → ∞`)**:
`bohrRogosinskiRadius m n N → bohrRogosinskiLimitRadius n N` as `m → ∞`. -/
theorem tendsto_bohrRogosinskiRadius_atTop_m {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    Tendsto (fun m ↦ bohrRogosinskiRadius m n N) atTop (𝓝 (bohrRogosinskiLimitRadius n N)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set A : ℝ := bohrRogosinskiLimitRadius n N
  have hA := bohrRogosinskiLimitRadius_mem_Ioo hn hN
  have hAeq := bohrRogosinskiLimitRadius_eq hn hN
  have hAn1 : (n : ℝ) * A < 1 := (lt_div_iff₀' hn_pos).mp hA.2
  have hA1 : A < 1 := hA.2.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast hn))
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · let r : ℝ := max (A / 2) ((l + A) / 2)
    have hr0 : 0 < r := lt_of_lt_of_le (by linarith [hA.1]) (le_max_left _ _)
    have hrA : r < A := max_lt (by linarith [hA.1]) (by linarith)
    have hphi_lt : 2 * ((n : ℝ) * r) ^ N - (1 - (n : ℝ) * r) < 0 := by
      simpa [hAeq] using
        limit_eq_strictMonoOn hn hN ⟨hr0.le, (hrA.trans hA.2).le⟩ ⟨hA.1.le, hA.2.le⟩ hrA
    have hlim : Tendsto (fun m : ℕ ↦ psiBohrRogosinski m n N r) atTop
        (𝓝 (2 * ((n : ℝ) * r) ^ N - (1 - (n : ℝ) * r))) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le (hrA.trans hA1)
      simpa only [psiBohrRogosinski_apply, add_zero, sub_zero, mul_one] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add hp).const_mul (2 * ((n : ℝ) * r) ^ N)).sub
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul (1 - (n : ℝ) * r))
    filter_upwards [eventually_ge_atTop 1, hlim (Iio_mem_nhds hphi_lt)] with m hm hpsi
    exact (lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans
      (lt_bohrRogosinskiRadius_of_neg hm hn hN hpsi)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hpsiA : 0 < psiBohrRogosinski m n N A := by
      rw [psiBohrRogosinski_apply, hAeq,
        show (1 - (n : ℝ) * A) * (1 + A ^ m) - (1 - (n : ℝ) * A) * (1 - A ^ m) =
          2 * (1 - (n : ℝ) * A) * A ^ m by ring]
      exact mul_pos (mul_pos zero_lt_two (sub_pos.mpr hAn1)) (pow_pos hA.1 m)
    have hRA : bohrRogosinskiRadius m n N < A := by
      by_contra hle; linarith [psiBohrRogosinski_nonpos_of_le hm hn hN hA.1.le (not_lt.mp hle)]
    exact hRA.trans hu

end RadiiAndLimits

/-! ### Section 3: Theorem 2.2, Corollary 4.1, and Sharpness / Non-Sharpness -/

section Theorem22AndCor41

/-- The full-tail multidimensional Bohr--Rogosinski functional
`|f(ω(z))| + ∑_{k=N}^∞ ∑_{|α|=k} |a_α| |z|^α`. -/
noncomputable def bohrRogosinskiTailSum {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (N : ℕ) (z : Fin n → ℂ) : ℝ :=
  ‖f (ω z)‖ + ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n (k + N),
    ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j

/-- Definitional expansion of `bohrRogosinskiTailSum`. -/
theorem bohrRogosinskiTailSum_def {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (N : ℕ) (z : Fin n → ℂ) :
    bohrRogosinskiTailSum f ω N z = ‖f (ω z)‖ + ∑' k : ℕ,
      ∑ α ∈ Complex.degreeEqFinset n (k + N),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j := by
  rw [bohrRogosinskiTailSum]

/-- Evaluation lemma for `bohrRogosinskiTailSum`. -/
@[simp, grind =]
theorem bohrRogosinskiTailSum_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (N : ℕ) (z : Fin n → ℂ) :
    bohrRogosinskiTailSum f ω N z = ‖f (ω z)‖ + ∑' k : ℕ,
      ∑ α ∈ Complex.degreeEqFinset n (k + N),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j := by
  rw [bohrRogosinskiTailSum]

/-- Nonnegativity of `bohrRogosinskiTailSum`. -/
theorem bohrRogosinskiTailSum_nonneg {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (N : ℕ) (z : Fin n → ℂ) :
    0 ≤ bohrRogosinskiTailSum f ω N z :=
  add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- For `N = 1`, `bohrRogosinskiSum` and `bohrRogosinskiTailSum` coincide identically. -/
theorem bohrRogosinskiSum_one_eq_bohrRogosinskiTailSum {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (ω : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) :
    bohrRogosinskiSum f ω 1 z = bohrRogosinskiTailSum f ω 1 z := by
  simp [bohrRogosinskiSum_apply, bohrRogosinskiTailSum_apply]

/-- For `f ∈ IsPolydiscSchur n`, `1 ≤ N`, and `z ∈ ball 0 1`, `bohrRogosinskiSum f ω N z` is
dominated by `bohrRogosinskiTailSum f ω N z`. -/
theorem bohrRogosinskiSum_le_bohrRogosinskiTailSum {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) (ω : (Fin n → ℂ) → (Fin n → ℂ)) {N : ℕ} (hN : 1 ≤ N)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    bohrRogosinskiSum f ω N z ≤ bohrRogosinskiTailSum f ω N z := by
  rw [bohrRogosinskiSum_apply, bohrRogosinskiTailSum_apply]
  refine add_le_add le_rfl ?_
  let g : ℕ → ℝ := fun k ↦ ∑ α ∈ Complex.degreeEqFinset n (k + N),
    ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j
  have hg_sum : Summable g := (summable_nat_add_iff N).mpr (summable_degreeSliceNorm hf hz)
  have he_inj : Injective (fun i ↦ i * N) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hN h
  exact ((hg_sum.comp_injective he_inj).congr
      fun i ↦ by simp [g, Nat.add_mul]).tsum_le_tsum_of_inj
    (fun i ↦ i * N) he_inj (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (fun i ↦ by simp only [Nat.add_mul, one_mul, le_rfl]) hg_sum

private lemma bohrRogosinskiTailSum_le_one_of_le {m n N : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc1 : 1 ≤ c) {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f)
    {ω : (Fin n → ℂ) → (Fin n → ℂ)} (hω : IsPolydiscSchwarzClass n m ω) {z : Fin n → ℂ}
    (hcr : c * ‖z‖ < 1)
    (htail : ∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n (k + N),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j ≤
        (1 - ‖f 0‖ ^ 2) * (c * ‖z‖) ^ N / (1 - c * ‖z‖))
    (hpsi : 2 * (c * ‖z‖) ^ N * (1 + ‖z‖ ^ m) - (1 - c * ‖z‖) * (1 - ‖z‖ ^ m) ≤ 0) :
    bohrRogosinskiTailSum f ω N z ≤ 1 := by
  have hz_ball : z ∈ ball (0 : Fin n → ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact (le_mul_of_one_le_left (norm_nonneg z) hc1).trans_lt hcr
  have hfω := isPolydiscSchur_norm_comp_le hm hf hω hz_ball
  have hle := mobius_add_tail_le_one (norm_nonneg (f 0)) hf.norm_apply_zero_le_one
    (pow_nonneg (norm_nonneg z) m) (pow_nonneg (by positivity) N) hcr hpsi
  rw [bohrRogosinskiTailSum_apply]; linarith

/-- **Theorem 2.2 (strong tail form)**: `bohrRogosinskiTailSum f ω N z ≤ 1` for
`‖z‖ ≤ bohrRogosinskiRadius m n N`. -/
theorem bohrRogosinskiTailSum_le_one {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f)
    {ω : (Fin n → ℂ) → (Fin n → ℂ)} (hω : IsPolydiscSchwarzClass n m ω) {z : Fin n → ℂ}
    (hz : ‖z‖ ≤ bohrRogosinskiRadius m n N) : bohrRogosinskiTailSum f ω N z ≤ 1 := by
  have hnz_lt : (n : ℝ) * ‖z‖ < 1 := (lt_div_iff₀' (by exact_mod_cast hn)).mp
    (hz.trans_lt (bohrRogosinskiRadius_mem_Ioo hm hn hN).2)
  have hpsi := psiBohrRogosinski_nonpos_of_le hm hn hN (norm_nonneg z) hz
  rw [psiBohrRogosinski_apply] at hpsi
  exact bohrRogosinskiTailSum_le_one_of_le hm (by exact_mod_cast hn) hf hω hnz_lt
    (bohrTail_le hf hN hnz_lt) hpsi

/-- **Theorem 2.2**: `bohrRogosinskiSum f ω N z ≤ 1` for
`‖z‖ ≤ bohrRogosinskiRadius m n N`. -/
theorem bohrRogosinskiSum_le_one {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f)
    {ω : (Fin n → ℂ) → (Fin n → ℂ)} (hω : IsPolydiscSchwarzClass n m ω) {z : Fin n → ℂ}
    (hz : ‖z‖ ≤ bohrRogosinskiRadius m n N) : bohrRogosinskiSum f ω N z ≤ 1 := by
  have hz_ball : z ∈ ball (0 : Fin n → ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact (hz.trans_lt (bohrRogosinskiRadius_mem_Ioo hm hn hN).2).trans_le
      ((div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hn))
  exact (bohrRogosinskiSum_le_bohrRogosinskiTailSum hf ω hN hz_ball).trans
    (bohrRogosinskiTailSum_le_one hm hn hN hf hω hz)

/-- **Corollary 4.1**: specialization to `ω(z) = (z₁^m, ..., zₙ^m)`. -/
theorem bohrRogosinskiSum_pow_le_one {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ}
    (hz : ‖z‖ ≤ bohrRogosinskiRadius m n N) :
    bohrRogosinskiSum f (fun w i ↦ w i ^ m) N z ≤ 1 :=
  bohrRogosinskiSum_le_one hm hn hN hf (isPolydiscSchwarzClass_pow n m) hz

private lemma bohrRogosinskiTail_bohrExtremal_eval {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let ζ₀ : ℂ := Complex.exp (Real.pi * Complex.I / (m : ℂ)) * (r : ℂ)
    ‖ζ₀‖ = r ∧ ‖Complex.bohrExtremal a (ζ₀ ^ m)‖ +
        ∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + N)‖ * r ^ (k + N) =
      (a + r ^ m) / (1 + a * r ^ m) + (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) := by
  intro ζ₀
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ‖Complex.exp (Real.pi * Complex.I / (m : ℂ))‖ = 1 := by
    rw [show (Real.pi * Complex.I / (m : ℂ)) = ((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hζ_norm : ‖ζ₀‖ = r := by
    dsimp [ζ₀]; rw [norm_mul, hexp, one_mul, Complex.norm_of_nonneg hr0]
  have hζ_pow : ζ₀ ^ m = -((r : ℂ) ^ m) := by
    dsimp [ζ₀]; rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0, Complex.exp_pi_mul_I]
    ring
  have hval : ‖Complex.bohrExtremal a (ζ₀ ^ m)‖ = (a + r ^ m) / (1 + a * r ^ m) := by
    rw [hζ_pow, Complex.bohrExtremal_apply,
      show (a : ℂ) - -((r : ℂ) ^ m) = ((a + r ^ m : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (a : ℂ) * -((r : ℂ) ^ m) = ((1 + a * r ^ m : ℝ) : ℂ) by push_cast; ring,
      norm_div, Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity)]
  rw [hval, tsum_taylorCoeffAtZero_bohrExtremal_tail hN ha0 ha1 hr0 hr1]
  exact ⟨hζ_norm, rfl⟩

private lemma exists_bohrExtremal_bohrRogosinskiTail_gt_one {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {r : ℝ} (hrR : bohrRogosinskiRadius m 1 N < r) (hr1 : r < 1) :
    ∃ a ∈ Ico (0 : ℝ) 1,
      1 < (a + r ^ m) / (1 + a * r ^ m) + (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) := by
  let Q : ℝ → ℝ := fun a ↦
    (1 + a) * a ^ (N - 1) * r ^ N * (1 + a * r ^ m) - (1 - a * r) * (1 - r ^ m)
  have hQ1 : 0 < Q 1 := by
    have hpsi := psiBohrRogosinski_pos_of_gt hm le_rfl hN hrR
    rw [psiBohrRogosinski_apply, Nat.cast_one, one_mul] at hpsi
    dsimp [Q]; simp only [one_pow, one_mul, mul_one]; linarith
  obtain ⟨a, ha, hQa⟩ :=
    exists_near_one_pos (by dsimp [Q]; fun_prop : Continuous Q).continuousAt hQ1
  have ha0 : 0 ≤ a := ha.1.le
  have hr0 : 0 ≤ r := ((bohrRogosinskiRadius_mem_Ioo hm le_rfl hN).1.trans hrR).le
  have hd1 : 0 < 1 + a * r ^ m := by positivity
  have hd2 : 0 < 1 - a * r := by nlinarith [ha.2]
  have hid : (a + r ^ m) / (1 + a * r ^ m) + (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) - 1 =
      (1 - a) * Q a / ((1 + a * r ^ m) * (1 - a * r)) := by
    dsimp [Q]; field_simp [hd1.ne', hd2.ne']; ring
  exact ⟨a, ⟨ha0, ha.2⟩, by linarith [div_pos (mul_pos (sub_pos.mpr ha.2) hQa) (mul_pos hd1 hd2)]⟩

/-- **Sharpness of `bohrRogosinskiRadius m 1 N` for `bohrRogosinskiTailSum` at `n = 1`**. -/
theorem exists_isPolydiscStrictSchur_one_lt_bohrRogosinskiTailSum_finOne {m N : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) {r : ℝ} (hrR : bohrRogosinskiRadius m 1 N < r) (hr1 : r < 1) :
    ∃ f : (Fin 1 → ℂ) → ℂ, ∃ ω : (Fin 1 → ℂ) → (Fin 1 → ℂ), ∃ z : Fin 1 → ℂ,
      Complex.IsPolydiscStrictSchur 1 f ∧ IsPolydiscSchwarzClass 1 m ω ∧
        ‖z‖ = r ∧ 1 < bohrRogosinskiTailSum f ω N z := by
  have hr0 : 0 ≤ r := ((bohrRogosinskiRadius_mem_Ioo hm le_rfl hN).1.trans hrR).le
  obtain ⟨a, ha, hgt⟩ := exists_bohrExtremal_bohrRogosinskiTail_gt_one hm hN hrR hr1
  let f : (Fin 1 → ℂ) → ℂ := multidimBohrExtremal 1 a
  let ω : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun w i ↦ w i ^ m
  let z : Fin 1 → ℂ := fun _ ↦ Complex.exp (Real.pi * Complex.I / (m : ℂ)) * (r : ℂ)
  have hf := isPolydiscStrictSchur_multidimBohrExtremal_finOne ha
  obtain ⟨hζ_norm, heval⟩ := bohrRogosinskiTail_bohrExtremal_eval hm hN ha.1 ha.2 hr0 hr1
  refine ⟨f, ω, z, hf, isPolydiscSchwarzClass_pow 1 m,
    by rw [pi_norm_const]; exact hζ_norm, ?_⟩
  have hf_eq : f (ω z) = Complex.bohrExtremal a ((z 0) ^ m) := by
    simp [f, ω, multidimBohrExtremal_apply]
  have hfun : (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) = Complex.bohrExtremal a :=
    funext fun ζ ↦ by simp [f, multidimBohrExtremal_apply]
  have hslice_eq : ∀ k : ℕ,
      (∑ α ∈ Complex.degreeEqFinset 1 (k + N),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j) =
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + N)‖ * r ^ (k + N) := fun k ↦ by
    rw [slice_finOne_eq hf.differentiableOn z (k + N), hfun]; dsimp [z]; rw [hζ_norm]
  rw [bohrRogosinskiTailSum_apply, hf_eq]; simp_rw [hslice_eq]; linarith

/-- **Sharpness of `bohrRogosinskiRadius m 1 1` for `bohrRogosinskiSum` at `n = 1, N = 1`**. -/
theorem exists_isPolydiscStrictSchur_one_lt_bohrRogosinskiSum_finOne_of_N_eq_one {m : ℕ}
    (hm : 1 ≤ m) {r : ℝ} (hrR : bohrRogosinskiRadius m 1 1 < r) (hr1 : r < 1) :
    ∃ f : (Fin 1 → ℂ) → ℂ, ∃ ω : (Fin 1 → ℂ) → (Fin 1 → ℂ), ∃ z : Fin 1 → ℂ,
      Complex.IsPolydiscStrictSchur 1 f ∧ IsPolydiscSchwarzClass 1 m ω ∧
        ‖z‖ = r ∧ 1 < bohrRogosinskiSum f ω 1 z := by
  obtain ⟨f, ω, z, hf, hω, hz, hgt⟩ :=
    exists_isPolydiscStrictSchur_one_lt_bohrRogosinskiTailSum_finOne hm le_rfl hrR hr1
  exact ⟨f, ω, z, hf, hω, hz, by simpa [bohrRogosinskiSum_one_eq_bohrRogosinskiTailSum] using hgt⟩

/-- **Non-sharpness of `bohrRogosinskiRadius m 1 N` for `bohrRogosinskiSum` when `2 ≤ N`**. -/
theorem not_sharp_bohrRogosinskiRadius_of_two_le_N {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) :
    ∃ R' : ℝ, bohrRogosinskiRadius m 1 N < R' ∧ R' < 1 ∧
      2 * R' ^ N * (1 + R' ^ m) - (1 - R' ^ N) * (1 - R' ^ m) = 0 ∧
      ∀ (f : (Fin 1 → ℂ) → ℂ) (ω : (Fin 1 → ℂ) → (Fin 1 → ℂ)),
        Complex.IsPolydiscSchur 1 f → IsPolydiscSchwarzClass 1 m ω →
        ∀ z : Fin 1 → ℂ, ‖z‖ ≤ R' → bohrRogosinskiSum f ω N z ≤ 1 := by
  have hN0 : N ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  let g : ℝ → ℝ := fun r ↦ 2 * r ^ N * (1 + r ^ m) - (1 - r ^ N) * (1 - r ^ m)
  have hg_mono : StrictMonoOn g (Icc 0 1) := strictMonoOn_mul_sub_mul
    (fun r₁ hr₁ r₂ _ hlt ↦ mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hr₁.1 hN0) zero_lt_two)
    (fun r₁ hr₁ r₂ _ hle ↦ by linarith [pow_le_pow_left₀ hr₁.1 hle m])
    (fun r hr ↦ mul_nonneg zero_le_two (pow_nonneg hr.1 N))
    (fun r hr ↦ add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hr.1 m))
    (fun r₁ hr₁ r₂ _ hle ↦ by linarith [pow_le_pow_left₀ hr₁.1 hle N])
    (fun r₁ hr₁ r₂ _ hle ↦ by linarith [pow_le_pow_left₀ hr₁.1 hle m])
    (fun r hr ↦ sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2))
    (fun r hr ↦ sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2))
  let R : ℝ := bohrRogosinskiRadius m 1 N
  have hR : R ∈ Ioo 0 1 := by
    simpa only [Nat.cast_one, div_one] using bohrRogosinskiRadius_mem_Ioo hm le_rfl (by omega)
  have hgR : g R < 0 := by
    have hRN : R ^ N < R := by
      simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (m := 1) (n := N) hR.1 hR.2 hN
    have hRm : 0 < 1 - R ^ m := sub_pos.mpr (pow_lt_one₀ hR.1.le hR.2 hm0)
    have hpsi := psiBohrRogosinski_eq_zero hm le_rfl (by omega : 1 ≤ N)
    rw [psiBohrRogosinski_apply, Nat.cast_one, one_mul] at hpsi; dsimp [g]; nlinarith
  obtain ⟨R', ⟨hR'mem, hgR'⟩, _⟩ := existsUnique_root_Ioo_of_strictMonoOn hR.2
    (by dsimp [g]; fun_prop : Continuous g).continuousOn
    (hg_mono.mono (Icc_subset_Icc hR.1.le le_rfl)) hgR (by dsimp [g]; norm_num)
  refine ⟨R', hR'mem.1, hR'mem.2, hgR', fun f ω hf hω z hz ↦ ?_⟩
  have hr_lt : ‖z‖ < 1 := hz.trans_lt hR'mem.2
  have hgr : g ‖z‖ ≤ 0 := by
    rw [← hgR']
    exact hg_mono.monotoneOn ⟨norm_nonneg z, hr_lt.le⟩ ⟨(hR.1.trans hR'mem.1).le, hR'mem.2.le⟩ hz
  have hfω := isPolydiscSchur_norm_comp_le hm hf hω (mem_ball_zero_iff.mpr hr_lt)
  have hrN_lt : ‖z‖ ^ N < 1 := pow_lt_one₀ (norm_nonneg z) hr_lt hN0
  have htail : (∑' i : ℕ, ∑ α ∈ Complex.degreeEqFinset 1 ((i + 1) * N),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j) ≤
        (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ N / (1 - ‖z‖ ^ N) :=
    tsum_le_div_one_sub_of_le_mul_pow _ (pow_nonneg (norm_nonneg z) N) hrN_lt
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun i ↦ by
        have hs := degreeSlice_norm_le hf (k := (i + 1) * N)
          (Nat.mul_pos (Nat.succ_pos i) (by omega)) z
        rw [Nat.cast_one, one_mul] at hs
        exact hs.trans_eq <| by
          rw [Nat.add_mul, one_mul, add_comm (i * N) N, pow_add, mul_comm i N, pow_mul, mul_assoc]
  have hle := mobius_add_tail_le_one (norm_nonneg (f 0)) hf.norm_apply_zero_le_one
    (pow_nonneg (norm_nonneg z) m) (pow_nonneg (norm_nonneg z) N) hrN_lt hgr
  rw [bohrRogosinskiSum_apply]; linarith

/-- **Non-sharpness of `bohrRogosinskiRadius m n N` for `2 ≤ n` (Boas--Khavinson)**. -/
theorem not_sharp_bohrRogosinskiRadius_of_two_le_dim {m n N : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hN : 1 ≤ N) :
    ∃ R' : ℝ, bohrRogosinskiRadius m n N < R' ∧ R' < 1 / Real.sqrt n ∧
      ∀ (f : (Fin n → ℂ) → ℂ) (ω : (Fin n → ℂ) → (Fin n → ℂ)),
        Complex.IsPolydiscSchur n f → IsPolydiscSchwarzClass n m ω →
        ∀ z : Fin n → ℂ, ‖z‖ ≤ R' →
          bohrRogosinskiTailSum f ω N z ≤ 1 ∧ bohrRogosinskiSum f ω N z ≤ 1 := by
  have hN0 : N ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs_gt1 : 1 < Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hs0 : 0 < Real.sqrt n := by linarith
  have hs_lt_n : Real.sqrt n < n := by nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)]
  let g : ℝ → ℝ := fun r ↦
    2 * (Real.sqrt n * r) ^ N * (1 + r ^ m) - (1 - Real.sqrt n * r) * (1 - r ^ m)
  have hg_mono : StrictMonoOn g (Icc 0 (1 / Real.sqrt n)) := psi_like_strictMonoOn hs_gt1.le hN
  let R : ℝ := bohrRogosinskiRadius m n N
  have hR := bohrRogosinskiRadius_mem_Ioo hm (Nat.le_of_succ_le hn) hN
  have hR0 : 0 < R := hR.1
  have hgR : g R < 0 := by
    have hpowN : (Real.sqrt n * R) ^ N < ((n : ℝ) * R) ^ N :=
      pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hs_lt_n hR0) (mul_nonneg hs0.le hR0.le) hN0
    have hRm : 0 < 1 - R ^ m := sub_pos.mpr
      (pow_lt_one₀ hR0.le (hR.2.trans_le ((div_le_one (by linarith)).mpr (by linarith))) hm0)
    have hpsi := psiBohrRogosinski_eq_zero hm (Nat.le_of_succ_le hn) hN
    rw [psiBohrRogosinski_apply] at hpsi
    have h1 : 2 * (Real.sqrt n * R) ^ N * (1 + R ^ m) <
        2 * ((n : ℝ) * R) ^ N * (1 + R ^ m) := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hpowN zero_lt_two) (add_pos zero_lt_one (pow_pos hR0 m))
    have h2 : (1 - (n : ℝ) * R) * (1 - R ^ m) < (1 - Real.sqrt n * R) * (1 - R ^ m) :=
      mul_lt_mul_of_pos_right (by nlinarith [hs_lt_n, hR0]) hRm
    dsimp [g]; linarith
  have hg_end : 0 < g (1 / Real.sqrt n) := by
    dsimp [g]; rw [mul_one_div_cancel hs0.ne', one_pow, mul_one, sub_self, zero_mul, sub_zero]
    positivity
  obtain ⟨R', ⟨hR'mem, hgR'⟩, _⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (hR.2.trans (one_div_lt_one_div_of_lt hs0 hs_lt_n))
      (by dsimp [g]; fun_prop : Continuous g).continuousOn
      (hg_mono.mono (Icc_subset_Icc hR.1.le le_rfl)) hgR hg_end
  refine ⟨R', hR'mem.1, hR'mem.2, fun f ω hf hω z hz ↦ ?_⟩
  have hsr_lt : Real.sqrt n * ‖z‖ < 1 := (lt_div_iff₀' hs0).mp (hz.trans_lt hR'mem.2)
  have hgr : g ‖z‖ ≤ 0 := by
    rw [← hgR']
    exact hg_mono.monotoneOn ⟨norm_nonneg z, hz.trans hR'mem.2.le⟩
      ⟨(hR.1.trans hR'mem.1).le, hR'mem.2.le⟩ hz
  have htail_le := bohrRogosinskiTailSum_le_one_of_le hm hs_gt1.le hf hω hsr_lt
    (bohrTail_le_sqrt hf hN hsr_lt) hgr
  have hz_ball : z ∈ ball (0 : Fin n → ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact (le_mul_of_one_le_left (norm_nonneg z) hs_gt1.le).trans_lt hsr_lt
  exact ⟨htail_le, (bohrRogosinskiSum_le_bohrRogosinskiTailSum hf ω hN hz_ball).trans htail_le⟩

end Theorem22AndCor41

/-! ### Section 4: 1D Specializations — Theorem C and Repaired Theorem B -/

section TheoremsBandC

/-- **1D Theorem C**: for `1 ≤ m, 1 ≤ N`, `g ∈ IsBoundedByOneOnDisc`, and
`‖z‖ ≤ bohrRogosinskiRadius m 1 N`,
`‖g (z ^ m)‖ + ∑' k, ‖taylorCoeffAtZero g (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1`. -/
theorem theoremC_finOne {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {g : ℂ → ℂ}
    (hg : Complex.IsBoundedByOneOnDisc g) {z : ℂ} (hz : ‖z‖ ≤ bohrRogosinskiRadius m 1 N) :
    ‖g (z ^ m)‖ + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1 := by
  let w₀ : Fin 1 → ℂ := fun _ ↦ z
  have hf := isPolydiscSchur_of_isBoundedByOneOnDisc hg
  have hle := bohrRogosinskiTailSum_le_one hm le_rfl hN hf (isPolydiscSchwarzClass_pow 1 m)
    (z := w₀) (by simpa [w₀, pi_norm_const] using hz)
  rw [bohrRogosinskiTailSum_apply] at hle
  simpa only [w₀, slice_finOne_eq hf.differentiableOn w₀] using hle

/-- **Sharpness of `bohrRogosinskiRadius m 1 N` in 1D Theorem C**. -/
theorem theoremC_finOne_sharp {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {r : ℝ}
    (hrR : bohrRogosinskiRadius m 1 N < r) (hr1 : r < 1) :
    ∃ g : ℂ → ℂ, Complex.IsUnitDiscSelfMap g ∧ ∃ z : ℂ, ‖z‖ = r ∧
      1 < ‖g (z ^ m)‖ + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + N)‖ * r ^ (k + N) := by
  have hr0 : 0 ≤ r := ((bohrRogosinskiRadius_mem_Ioo hm le_rfl hN).1.trans hrR).le
  obtain ⟨a, ha, hgt⟩ := exists_bohrExtremal_bohrRogosinskiTail_gt_one hm hN hrR hr1
  obtain ⟨hζ_norm, heval⟩ := bohrRogosinskiTail_bohrExtremal_eval hm hN ha.1 ha.2 hr0 hr1
  refine ⟨Complex.bohrExtremal a,
    Complex.isUnitDiscSelfMap_bohrExtremal (by rw [abs_of_nonneg ha.1]; exact ha.2),
    Complex.exp (Real.pi * Complex.I / (m : ℂ)) * (r : ℂ), hζ_norm, by linarith⟩

/-- At `m = 1, n = 1`, `psiBohrRogosinski 1 1 N r = 2 * (1 + r) * r ^ N - (1 - r) ^ 2`. -/
theorem psiBohrRogosinski_one_finOne (N : ℕ) (r : ℝ) :
    psiBohrRogosinski 1 1 N r = 2 * (1 + r) * r ^ N - (1 - r) ^ 2 := by
  rw [psiBohrRogosinski_apply]; ring

/-- **1D Theorem B, Part 1**: for `1 ≤ N`, `g ∈ IsBoundedByOneOnDisc`, and
`‖z‖ ≤ bohrRogosinskiRadius 1 1 N`,
`‖g z‖ + ∑' k, ‖taylorCoeffAtZero g (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1`. -/
theorem theoremB_partOne_finOne {N : ℕ} (hN : 1 ≤ N) {g : ℂ → ℂ}
    (hg : Complex.IsBoundedByOneOnDisc g) {z : ℂ} (hz : ‖z‖ ≤ bohrRogosinskiRadius 1 1 N) :
    ‖g z‖ + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1 := by
  simpa only [pow_one] using theoremC_finOne le_rfl hN hg hz

/-- **Sharpness of 1D Theorem B, Part 1**. -/
theorem theoremB_partOne_finOne_sharp {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hrR : bohrRogosinskiRadius 1 1 N < r) (hr1 : r < 1) :
    ∃ g : ℂ → ℂ, Complex.IsUnitDiscSelfMap g ∧ ∃ z : ℂ, ‖z‖ = r ∧
      1 < ‖g z‖ + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + N)‖ * r ^ (k + N) := by
  simpa only [pow_one] using theoremC_finOne_sharp le_rfl hN hrR hr1

private lemma sq_radius_strictMonoOn {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun r : ℝ ↦ (1 + r) * r ^ N - (1 - r) ^ 2) (Icc 0 1) := by
  have hN0 : N ≠ 0 := by omega
  have hm := strictMonoOn_mul_sub_mul (s := Icc 0 1) (f₁ := fun r : ℝ ↦ r ^ N)
    (f₂ := fun r ↦ 1 + r) (g₁ := fun r ↦ 1 - r) (g₂ := fun r ↦ 1 - r)
    (fun r₁ hr₁ r₂ _ hlt ↦ pow_lt_pow_left₀ hlt hr₁.1 hN0) (fun r₁ _ r₂ _ hle ↦ by linarith)
    (fun r hr ↦ pow_nonneg hr.1 N) (fun r hr ↦ by linarith [hr.1])
    (fun r₁ _ r₂ _ hle ↦ by linarith) (fun r₁ _ r₂ _ hle ↦ by linarith)
    (fun r hr ↦ sub_nonneg.mpr hr.2) (fun r hr ↦ sub_nonneg.mpr hr.2)
  intro r₁ hr₁ r₂ hr₂ hlt; dsimp only
  rw [mul_comm (1 + r₁), mul_comm (1 + r₂), sq, sq]; exact hm hr₁ hr₂ hlt

private lemma existsUnique_bohrRogosinskiSqRadius {N : ℕ} (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ (1 + r) * r ^ N - (1 - r) ^ 2 = 0 :=
  existsUnique_root_Ioo_of_strictMonoOn zero_lt_one (by fun_prop : Continuous _).continuousOn
    (sq_radius_strictMonoOn hN) (by simp [zero_pow (by omega : N ≠ 0)]) (by norm_num)

/-- The sharp radius `R'_N` of Theorem B, Part 2: unique root in `(0, 1)` of
`(1 + r) * r ^ N - (1 - r) ^ 2 = 0` (and `0` if `N = 0`). -/
noncomputable def bohrRogosinskiSqRadius (N : ℕ) : ℝ :=
  if h : 1 ≤ N then Classical.choose (existsUnique_bohrRogosinskiSqRadius h).exists else 0

/-- For `1 ≤ N`, `bohrRogosinskiSqRadius N ∈ (0, 1)`. -/
theorem bohrRogosinskiSqRadius_mem_Ioo {N : ℕ} (hN : 1 ≤ N) :
    bohrRogosinskiSqRadius N ∈ Ioo 0 1 := by
  rw [bohrRogosinskiSqRadius]; split_ifs
  exact (Classical.choose_spec (existsUnique_bohrRogosinskiSqRadius hN).exists).1

/-- For `1 ≤ N`, `(1 + R'_N) * (R'_N) ^ N - (1 - R'_N) ^ 2 = 0`. -/
theorem bohrRogosinskiSqRadius_spec {N : ℕ} (hN : 1 ≤ N) :
    (1 + bohrRogosinskiSqRadius N) * bohrRogosinskiSqRadius N ^ N -
      (1 - bohrRogosinskiSqRadius N) ^ 2 = 0 := by
  rw [bohrRogosinskiSqRadius]; split_ifs
  exact (Classical.choose_spec (existsUnique_bohrRogosinskiSqRadius hN).exists).2

/-- At `N = 1`, `bohrRogosinskiSqRadius 1 = 1 / 3`. -/
theorem bohrRogosinskiSqRadius_one : bohrRogosinskiSqRadius 1 = 1 / 3 := by
  have hR := bohrRogosinskiSqRadius_mem_Ioo le_rfl
  exact (sq_radius_strictMonoOn le_rfl).injOn ⟨hR.1.le, hR.2.le⟩ ⟨by norm_num, by norm_num⟩
    ((bohrRogosinskiSqRadius_spec le_rfl).trans (by norm_num))

/-- **1D Theorem B, Part 2**: for `1 ≤ N`, `g ∈ IsBoundedByOneOnDisc`, and
`‖z‖ ≤ bohrRogosinskiSqRadius N`,
`‖g z‖ ^ 2 + ∑' k, ‖taylorCoeffAtZero g (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1`. -/
theorem theoremB_partTwo_finOne {N : ℕ} (hN : 1 ≤ N) {g : ℂ → ℂ}
    (hg : Complex.IsBoundedByOneOnDisc g) {z : ℂ} (hz : ‖z‖ ≤ bohrRogosinskiSqRadius N) :
    ‖g z‖ ^ 2 + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1 := by
  set r : ℝ := ‖z‖; set x : ℝ := ‖g 0‖
  have hr0 : 0 ≤ r := norm_nonneg z; have hR := bohrRogosinskiSqRadius_mem_Ioo hN
  have hr1 : r < 1 := hz.trans_lt hR.2
  have hx0 : 0 ≤ x := norm_nonneg (g 0); have hx1 : x ≤ 1 := hg.norm_apply_zero_le_one
  have hgz_sq : ‖g z‖ ^ 2 ≤ (r + x) ^ 2 / (1 + r * x) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hg.norm_apply_le (mem_ball_zero_iff.mpr hr1)) 2).trans_eq
      (div_pow _ _ 2)
  have htail : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + N)‖ * r ^ (k + N)) ≤
      (1 - x ^ 2) * r ^ N / (1 - r) :=
    tsum_le_div_one_sub_of_le_mul_pow _ hr0 hr1 (fun _ ↦ by positivity) fun k ↦ by
      rw [add_comm k N, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hg.norm_taylorCoeffAtZero_le (by omega)) (pow_nonneg hr0 N))
        (pow_nonneg hr0 k)
  have hpoly : (1 + r) * r ^ N - (1 - r) ^ 2 ≤ 0 := by
    rw [← bohrRogosinskiSqRadius_spec hN]
    exact (sq_radius_strictMonoOn hN).monotoneOn ⟨hr0, hr1.le⟩ ⟨hR.1.le, hR.2.le⟩ hz
  have h1rx : 0 < 1 + r * x := by positivity
  have h1r : 0 < 1 - r := sub_pos.mpr hr1; have h1r' : 0 < 1 + r := by linarith
  have hdiff1 : (r + x) ^ 2 / (1 + r * x) ^ 2 + (1 - x ^ 2) * r ^ N / (1 - r) - 1 =
      (1 - x ^ 2) * (r ^ N / (1 - r) - (1 - r ^ 2) / (1 + r * x) ^ 2) := by
    field_simp [h1rx.ne', h1r.ne', pow_ne_zero 2 h1rx.ne']; ring
  have hfrac : (1 - r ^ 2) / (1 + r) ^ 2 ≤ (1 - r ^ 2) / (1 + r * x) ^ 2 :=
    div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos h1rx)
      (pow_le_pow_left₀ h1rx.le (by nlinarith) 2)
  have hdiff2 : r ^ N / (1 - r) - (1 - r ^ 2) / (1 + r) ^ 2 =
      ((1 + r) * r ^ N - (1 - r) ^ 2) / ((1 - r) * (1 + r)) := by
    field_simp [h1r.ne', h1r'.ne', pow_ne_zero 2 h1r'.ne']; ring
  have hbr : r ^ N / (1 - r) - (1 - r ^ 2) / (1 + r * x) ^ 2 ≤ 0 := by
    linarith [div_nonpos_of_nonpos_of_nonneg hpoly (mul_pos h1r h1r').le]
  linarith [mul_nonpos_of_nonneg_of_nonpos (by nlinarith : 0 ≤ 1 - x ^ 2) hbr]

/-- **Sharpness of `bohrRogosinskiSqRadius N` in 1D Theorem B, Part 2**. -/
theorem theoremB_partTwo_finOne_sharp {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hrR : bohrRogosinskiSqRadius N < r) (hr1 : r < 1) :
    ∃ g : ℂ → ℂ, Complex.IsUnitDiscSelfMap g ∧ ∃ z : ℂ, ‖z‖ = r ∧
      1 < ‖g z‖ ^ 2 + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + N)‖ * r ^ (k + N) := by
  have hR := bohrRogosinskiSqRadius_mem_Ioo hN
  have hr0 : 0 ≤ r := (hR.1.trans hrR).le
  have hpoly : 0 < (1 + r) * r ^ N - (1 - r) ^ 2 := by
    rw [← bohrRogosinskiSqRadius_spec hN]
    exact sq_radius_strictMonoOn hN ⟨hR.1.le, hR.2.le⟩ ⟨hr0, hr1.le⟩ hrR
  let G : ℝ → ℝ := fun a ↦ a ^ (N - 1) * r ^ N / (1 - a * r) - (1 - r ^ 2) / (1 + a * r) ^ 2
  have hG_cont : ContinuousAt G 1 :=
    ((continuousAt_id.pow _).mul continuousAt_const |>.div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by simp; linarith)).sub
      (continuousAt_const.div ((continuousAt_const.add
        (continuousAt_id.mul continuousAt_const)).pow 2) (pow_ne_zero 2 (by simp; linarith)))
  have hG1 : 0 < G 1 := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1; have h1r' : 0 < 1 + r := by linarith
    have hid : G 1 = ((1 + r) * r ^ N - (1 - r) ^ 2) / ((1 - r) * (1 + r)) := by
      dsimp [G]; rw [one_pow, one_mul]
      field_simp [h1r.ne', h1r'.ne', pow_ne_zero 2 h1r'.ne']; ring
    rw [hid]; exact div_pos hpoly (mul_pos h1r h1r')
  obtain ⟨a, ha, hGa⟩ := exists_near_one_pos hG_cont hG1
  have ha0 : 0 ≤ a := ha.1.le
  refine ⟨Complex.bohrExtremal a,
    Complex.isUnitDiscSelfMap_bohrExtremal (by rw [abs_of_nonneg ha0]; exact ha.2),
    -(r : ℂ), by rw [norm_neg, Complex.norm_of_nonneg hr0], ?_⟩
  have hval : ‖Complex.bohrExtremal a (-(r : ℂ))‖ ^ 2 = (r + a) ^ 2 / (1 + a * r) ^ 2 := by
    rw [Complex.bohrExtremal_apply,
      show (a : ℂ) - -(r : ℂ) = ((r + a : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (a : ℂ) * -(r : ℂ) = ((1 + a * r : ℝ) : ℂ) by push_cast; ring, norm_div,
      Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity), div_pow]
  have h1ar : 0 < 1 + a * r := by positivity
  have h1ar' : 0 < 1 - a * r := by nlinarith [ha.2]
  have hid : (r + a) ^ 2 / (1 + a * r) ^ 2 + (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) -
      1 = (1 - a ^ 2) * G a := by
    dsimp [G]; field_simp [h1ar.ne', h1ar'.ne', pow_ne_zero 2 h1ar.ne']; ring
  rw [hval, tsum_taylorCoeffAtZero_bohrExtremal_tail hN ha0 ha.2 hr0 hr1]
  linarith [mul_pos (by nlinarith [ha.1, ha.2] : 0 < 1 - a ^ 2) hGa]

end TheoremsBandC

end Papers.arxiv_2601_06630
