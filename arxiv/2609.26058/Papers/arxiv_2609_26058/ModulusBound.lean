module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_26058.Defs

import Papers.arxiv_2609_26058.ReturnArithmetic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modulus Bound and Candidate Uniqueness

Formalization of the angle budget, candidate boundary uniqueness and continuity, and strict
convexity / Jensen modulus bound (`thm:convex-product` / `thm:jensen`) from *A proof of the
Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* **Angle budget & candidate equation**: `orientFareyPair_spec`, `arc_budget_Ioo`,
  `angle_budget`, `angle_budget_four_le`, `strictMonoOn_radialEqLHS`,
  `existsUnique_radialEqLHS_eq_sin`, `candidateRoot_mem_Ioo`, `radialEqLHS_candidateRoot`,
  `candidateRoot_eq_iff`, `le_candidateRoot_iff`, `continuousOn_candidateRoot`,
  `arc_endpoints_eval`, `continuous_arcA`, `continuous_arcB`,
  `continuousOn_candidateModulus_Ioo`, `tendsto_radialBranch_endpoints`,
  `continuousOn_candidateModulus`, and `tendsto_candidateModulus_three_pi`.
* **Convex product bound (`thm:convex-product`)**: `lineFactor`, `convexLogFactor`,
  `one_le_deriv2_convexLogFactor`, `strictConvexOn_convexLogFactor`, `hasDerivAt_arg_sub`,
  `strictMonoOn_arg_sub`, `omega_pow_q_props`, and `modulus_bound_of_product_phase`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

open scoped ComplexConjugate Topology

namespace Papers.arxiv_2609_26058

/-! ### Farey Orientation, Angle Budget, and Candidate Uniqueness -/

private lemma one_sub_den_eq (x : ℚ) : (1 - x).den = x.den := by
  rw [show (1 : ℚ) - x = -x + (1 : ℤ) by push_cast; ring, Rat.add_intCast_den, Rat.neg_den]

private lemma rat_cast_eq_num_div_den (r : ℚ) : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
  simpa [Rat.cast_div] using congrArg (Rat.cast (K := ℝ)) r.num_div_den.symm

private lemma orient_pair_props {n : ℕ} {a b : ℚ} (hcons : Rat.IsConsecutiveFarey n a b)
    (hden : a.den < b.den) {y : ℝ} (hy_lo : (a : ℝ) < y) (hy_hi : y < (b : ℝ)) :
    0 < a.den ∧ a.den < b.den ∧ b.den ≤ n ∧ n < a.den + b.den ∧ Nat.Coprime a.den b.den ∧
      b.num * (a.den : ℤ) - a.num * (b.den : ℤ) = 1 ∧ (a.num : ℝ) / a.den < y ∧
      y < (b.num : ℝ) / b.den ∧ 0 ≤ a.num ∧ a.num < (a.den : ℤ) ∧ 0 < b.num ∧
      b.num ≤ (b.den : ℤ) ∧ 1 ≤ arcM n a.den ∧ (arcM n a.den - 1) * a.den < b.den := by
  have ha := Rat.mem_fareyFinset.mp hcons.left_mem
  have hb := Rat.mem_fareyFinset.mp hcons.right_mem
  have hm_pos : 1 ≤ arcM n a.den := Nat.div_pos (hden.le.trans hb.2) a.pos
  have hm_lt : (arcM n a.den - 1) * a.den < b.den := by
    have hmul : arcM n a.den * a.den ≤ n := Nat.div_mul_le_self n a.den
    have h1 : (arcM n a.den - 1) * a.den + a.den = arcM n a.den * a.den := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hm_pos]
    have := hcons.lt_add_den; omega
  refine ⟨a.pos, hden, hb.2, hcons.lt_add_den, hcons.coprime_den,
    by simpa [Rat.areFareyNeighbors_iff] using hcons.areFareyNeighbors,
    by rwa [← rat_cast_eq_num_div_den a], by rwa [← rat_cast_eq_num_div_den b],
    hcons.num_nonneg, hcons.num_lt_den, Rat.num_pos.mpr (lt_of_le_of_lt ha.1.1 hcons.lt),
    by simpa using (Rat.le_iff b 1).mp hb.1.2, hm_pos, hm_lt⟩

/-- Structural properties of `orientFareyPair f g x` on a consecutive Farey interval `(f, g)` of
`F_n^+` for `2 ≤ n`. -/
theorem orientFareyPair_spec {n : ℕ} (hn : 2 ≤ n) {f g : ℚ}
    (hcons : IsConsecutiveFareyPos n f g) {x : ℝ} (hx_lo : (f : ℝ) < x) (hx_hi : x < (g : ℝ)) :
    let d := orientFareyPair f g x
    let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1; let y := d.2.2.2.2
    let m := arcM n q
    0 < q ∧ q < s ∧ s ≤ n ∧ n < q + s ∧ Nat.Coprime q s ∧ r * (q : ℤ) - p * (s : ℤ) = 1 ∧
      (p : ℝ) / q < y ∧ y < (r : ℝ) / s ∧ 0 ≤ p ∧ p < (q : ℤ) ∧ 0 < r ∧ r ≤ (s : ℤ) ∧
      1 ≤ m ∧ (m - 1) * q < s := by
  have hne := den_ne_of_isConsecutiveFareyPos hn hcons
  by_cases hle : f.den ≤ g.den
  · simp only [orientFareyPair_of_le hle]
    exact orient_pair_props hcons.1 (lt_of_le_of_ne hle hne) hx_lo hx_hi
  · have hlt : g.den < f.den := lt_of_not_ge hle
    simp only [orientFareyPair_of_lt hlt]
    exact orient_pair_props (Rat.isConsecutiveFarey_one_sub_iff.mpr hcons.1)
      (by rw [one_sub_den_eq, one_sub_den_eq]; exact hlt)
      (by push_cast; linarith) (by push_cast; linarith)

private lemma arc_budget_raw {p r : ℤ} {q s m : ℕ} (hq : 0 < q) (hqs : q < s) (hm : 0 < m)
    (hdet : r * (q : ℤ) - p * (s : ℤ) = 1) {ϑ : ℝ}
    (hϑ_lo : (p : ℝ) / q < ϑ / (2 * Real.pi)) (hϑ_hi : ϑ / (2 * Real.pi) < (r : ℝ) / s) :
    let y := ϑ / (2 * Real.pi); let t := (y - (p : ℝ) / q) / ((r : ℝ) / s - (p : ℝ) / q)
    t ∈ Set.Ioo 0 1 ∧ arcA q p ϑ = 2 * Real.pi * t / s ∧
      arcB m s r ϑ = 2 * Real.pi * (1 - t) / (m * q) ∧ 0 < arcA q p ϑ ∧ 0 < arcB m s r ϑ ∧
      (3 ≤ s → 2 ≤ m * q → arcA q p ϑ + arcB m s r ϑ < Real.pi) ∧
      (3 ≤ s → 3 ≤ m * q → arcA q p ϑ + arcB m s r ϑ ≤ 2 * Real.pi / 3) := by
  have hpi := Real.two_pi_pos; have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr (lt_trans hq hqs)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdetR : (r : ℝ) * q - (p : ℝ) * s = 1 := by exact_mod_cast hdet
  have hgap : (r : ℝ) / s - (p : ℝ) / q = 1 / ((q : ℝ) * s) := by field_simp; linarith
  have hgap_pos : 0 < (r : ℝ) / s - (p : ℝ) / q := by rw [hgap]; positivity
  set y := ϑ / (2 * Real.pi); set t := (y - (p : ℝ) / q) / ((r : ℝ) / s - (p : ℝ) / q)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hϑ_lo) hgap_pos
  have ht1 : t < 1 := (div_lt_one hgap_pos).mpr (by linarith)
  have hϑ_eq : ϑ = 2 * Real.pi * y := by dsimp only [y]; field_simp
  have hA_eq : arcA q p ϑ = 2 * Real.pi * t / s := by
    rw [arcA_def, hϑ_eq]; dsimp only [t]; rw [hgap]; field_simp
  have hB_t : (r : ℝ) / s - y = (1 - t) / ((q : ℝ) * s) := by
    dsimp only [t]; rw [hgap]; field_simp; linear_combination hdetR
  have hB_eq : arcB m s r ϑ = 2 * Real.pi * (1 - t) / (m * q) := by
    rw [arcB_def, hϑ_eq, show 2 * Real.pi * (r : ℝ) - (s : ℝ) * (2 * Real.pi * y) =
      2 * Real.pi * (s : ℝ) * ((r : ℝ) / s - y) by field_simp, hB_t]; field_simp
  refine ⟨⟨ht0, ht1⟩, hA_eq, hB_eq, by rw [hA_eq]; positivity,
    by rw [hB_eq]; have : 0 < 1 - t := sub_pos.mpr ht1; positivity, fun hs3 hmq2 ↦ ?_,
    fun hs3 hmq3 ↦ ?_⟩
  · have := div_le_div_of_nonneg_left ht0.le (by norm_num) (by exact_mod_cast hs3 : (3 : ℝ) ≤ s)
    have := div_le_div_of_nonneg_left (sub_nonneg.mpr ht1.le) (by norm_num)
      (by exact_mod_cast hmq2 : (2 : ℝ) ≤ (m : ℝ) * q)
    rw [hA_eq, hB_eq, show 2 * Real.pi * t / s + 2 * Real.pi * (1 - t) / (m * q) =
      2 * Real.pi * (t / s + (1 - t) / (m * q)) by ring]
    linarith [mul_lt_mul_of_pos_left (by linarith : t / s + (1 - t) / (m * q) < 1 / 2) hpi]
  · have := div_le_div_of_nonneg_left ht0.le (by norm_num) (by exact_mod_cast hs3 : (3 : ℝ) ≤ s)
    have := div_le_div_of_nonneg_left (sub_nonneg.mpr ht1.le) (by norm_num)
      (by exact_mod_cast hmq3 : (3 : ℝ) ≤ (m : ℝ) * q)
    rw [hA_eq, hB_eq, show 2 * Real.pi * t / s + 2 * Real.pi * (1 - t) / (m * q) =
      2 * Real.pi * (t / s + (1 - t) / (m * q)) by ring]
    linarith [mul_le_mul_of_nonneg_left (by linarith : t / s + (1 - t) / (m * q) ≤ 1 / 3) hpi.le]

/-- Open-interval angle budget on `(2π p / q, 2π r / s)` when `3 ≤ s` and `2 ≤ m * q`. -/
theorem arc_budget_Ioo {p r : ℤ} {q s m : ℕ} (hq : 0 < q) (hqs : q < s) (hm : 0 < m)
    (hdet : r * (q : ℤ) - p * (s : ℤ) = 1) (hs3 : 3 ≤ s) (hmq2 : 2 ≤ m * q) {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s)) :
    0 < arcA q p ϑ ∧ 0 < arcB m s r ϑ ∧ arcA q p ϑ + arcB m s r ϑ < Real.pi := by
  have h := arc_budget_raw hq hqs hm hdet
    ((lt_div_iff₀' Real.two_pi_pos).mpr (by simpa [mul_div_assoc] using hϑ.1))
    ((div_lt_iff₀' Real.two_pi_pos).mpr (by simpa [mul_div_assoc] using hϑ.2))
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1 hs3 hmq2⟩

/-- Angle budget for consecutive elements of `F_n^+` when `3 ≤ n`: expresses `A` and `B` via
`t ∈ (0, 1)` and proves `0 < A`, `0 < B`, `A + B < π`, `3 ≤ s`, and `2 ≤ m * q`. -/
theorem angle_budget {n : ℕ} (hn : 3 ≤ n) {f g : ℚ} (hcons : IsConsecutiveFareyPos n f g)
    {x : ℝ} (hx_lo : (f : ℝ) < x) (hx_hi : x < (g : ℝ)) :
    let d := orientFareyPair f g x
    let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1; let y := d.2.2.2.2
    let m := arcM n q; let ϑ := 2 * Real.pi * y; let A := arcA q p ϑ; let B := arcB m s r ϑ
    let t := (y - (p : ℝ) / q) / ((r : ℝ) / s - (p : ℝ) / q)
    t ∈ Set.Ioo 0 1 ∧ A = 2 * Real.pi * t / s ∧ B = 2 * Real.pi * (1 - t) / (m * q) ∧
      0 < A ∧ 0 < B ∧ A + B < Real.pi ∧ 3 ≤ s ∧ 2 ≤ m * q := by
  have hspec := orientFareyPair_spec (by omega) hcons hx_lo hx_hi
  dsimp only at hspec ⊢
  rcases hspec with ⟨hq_pos, hqs, _, hadd, _, hdet, hy_lo, hy_hi, _, _, _, _, hm_pos, _⟩
  set d := orientFareyPair f g x; set q := d.2.1; set s := d.2.2.2.1
  set y := d.2.2.2.2; set m := arcM n q
  have hy_eq : 2 * Real.pi * y / (2 * Real.pi) = y := by field_simp [Real.two_pi_pos.ne']
  have hraw := arc_budget_raw hq_pos hqs hm_pos hdet (ϑ := 2 * Real.pi * y)
    (by rwa [hy_eq]) (by rwa [hy_eq])
  rw [hy_eq] at hraw
  have hs3 : 3 ≤ s := by
    by_contra h; have : s = 2 := by omega
    have : q = 1 := by omega
    omega
  have hmq2 : 2 ≤ m * q := by
    by_cases hq1 : q = 1
    · rw [hq1, show m = n by dsimp [m]; rw [arcM_def, hq1, Nat.div_one]]; omega
    · have : 2 ≤ q := by omega
      nlinarith
  exact ⟨hraw.1, hraw.2.1, hraw.2.2.1, hraw.2.2.2.1, hraw.2.2.2.2.1,
    hraw.2.2.2.2.2.1 hs3 hmq2, hs3, hmq2⟩

/-- Stronger angle budget for `4 ≤ n`: `3 ≤ s`, `3 ≤ m * q`, and `A + B ≤ 2π / 3`. -/
theorem angle_budget_four_le {n : ℕ} (hn : 4 ≤ n) {f g : ℚ} (hcons : IsConsecutiveFareyPos n f g)
    {x : ℝ} (hx_lo : (f : ℝ) < x) (hx_hi : x < (g : ℝ)) :
    let d := orientFareyPair f g x
    let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1; let y := d.2.2.2.2
    let m := arcM n q; let ϑ := 2 * Real.pi * y
    3 ≤ s ∧ 3 ≤ m * q ∧ arcA q p ϑ + arcB m s r ϑ ≤ 2 * Real.pi / 3 := by
  have hspec := orientFareyPair_spec (by omega) hcons hx_lo hx_hi
  have hbud := angle_budget (by omega) hcons hx_lo hx_hi
  dsimp only at hspec hbud ⊢
  rcases hspec with ⟨hq_pos, hqs, _, _, _, hdet, hy_lo, hy_hi, _, _, _, _, hm_pos, _⟩
  set d := orientFareyPair f g x; set q := d.2.1; set m := arcM n q
  have hmq3 : 3 ≤ m * q := by
    by_cases hq1 : q = 1
    · rw [hq1, show m = n by dsimp [m]; rw [arcM_def, hq1, Nat.div_one]]; omega
    · by_cases hq2 : q = 2
      · have : 2 ≤ m := by dsimp [m]; rw [arcM_def, hq2]; omega
        rw [hq2]; nlinarith
      · have : 3 ≤ q := by omega
        nlinarith
  have hy_eq : 2 * Real.pi * d.2.2.2.2 / (2 * Real.pi) = d.2.2.2.2 := by
    field_simp [Real.two_pi_pos.ne']
  exact ⟨hbud.2.2.2.2.2.2.1, hmq3, (arc_budget_raw hq_pos hqs hm_pos hdet
    (ϑ := 2 * Real.pi * d.2.2.2.2) (by rwa [hy_eq]) (by rwa [hy_eq])).2.2.2.2.2.2
    hbud.2.2.2.2.2.2.1 hmq3⟩

/-- Half-angle trigonometric excess identity:
$\sin A + \sin B - \sin(A + B) = 4 \sin(A/2) \sin(B/2) \sin((A + B)/2)$. -/
theorem sin_add_sin_sub_sin_add (A B : ℝ) :
    Real.sin A + Real.sin B - Real.sin (A + B) =
      4 * Real.sin (A / 2) * Real.sin (B / 2) * Real.sin ((A + B) / 2) := by
  have hA : Real.sin A = 2 * Real.sin (A / 2) * Real.cos (A / 2) := by
    simpa [mul_div_cancel₀] using Real.sin_two_mul (A / 2)
  have hB : Real.sin B = 2 * Real.sin (B / 2) * Real.cos (B / 2) := by
    simpa [mul_div_cancel₀] using Real.sin_two_mul (B / 2)
  have hcA : Real.cos A = 1 - 2 * Real.sin (A / 2) ^ 2 := by
    have := Real.cos_two_mul (A / 2); have := Real.sin_sq_add_cos_sq (A / 2)
    rw [show 2 * (A / 2) = A by ring] at *; linarith
  have hcB : Real.cos B = 1 - 2 * Real.sin (B / 2) ^ 2 := by
    have := Real.cos_two_mul (B / 2); have := Real.sin_sq_add_cos_sq (B / 2)
    rw [show 2 * (B / 2) = B by ring] at *; linarith
  rw [Real.sin_add, show (A + B) / 2 = A / 2 + B / 2 by ring, Real.sin_add, hA, hB, hcA, hcB]
  ring

/-- Strict triangle excess $\sin(A + B) < \sin A + \sin B$ for $A, B > 0$ with $A + B < \pi$. -/
theorem sin_add_lt_sin_add_sin {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    Real.sin (A + B) < Real.sin A + Real.sin B := by
  rw [← sub_pos, sin_add_sin_sub_sin_add]
  have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < A / 2) (by linarith)
  have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < B / 2) (by linarith)
  have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (A + B) / 2) (by linarith)
  positivity

/-- Continuity of `radialEqLHS q s m A B` on `[0, ∞)` when `0 < q`, `0 < s`, and `0 < m`. -/
theorem continuousOn_radialEqLHS {q s m : ℕ} (_hq : 0 < q) (_hs : 0 < s) (_hm : 0 < m)
    (A B : ℝ) : ContinuousOn (radialEqLHS q s m A B) (Set.Ici 0) := by
  rw [show radialEqLHS q s m A B =
    fun ρ ↦ ρ ^ ((s : ℝ) / m) * Real.sin A + ρ ^ q * Real.sin B from
      funext (radialEqLHS_def q s m A B)]
  exact (((Real.continuous_rpow_const (by positivity)).mul continuous_const).add
    ((continuous_pow q).mul continuous_const)).continuousOn

/-- Strict monotonicity of `radialEqLHS q s m A B` on `[0, ∞)` for `0 < A, 0 < B, A + B < π`. -/
theorem strictMonoOn_radialEqLHS {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    StrictMonoOn (radialEqLHS q s m A B) (Set.Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ _ hlt
  have hsA := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have h1 := Real.rpow_lt_rpow hρ₁ hlt (show 0 < (s : ℝ) / m by positivity)
  have h2 := pow_lt_pow_left₀ hlt hρ₁ hq.ne'
  rw [radialEqLHS_def, radialEqLHS_def]; gcongr

/-- Existence and uniqueness of the solution $\rho \in (0, 1)$ to
$\rho^{s/m} \sin A + \rho^q \sin B = \sin(A + B)$ when $0 < A$, $0 < B$, and $A + B < \pi$. -/
theorem existsUnique_radialEqLHS_eq_sin {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    ∃! ρ ∈ Set.Ioo 0 1, radialEqLHS q s m A B ρ = Real.sin (A + B) := by
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Ioo (zero_le_one' ℝ)
    ((continuousOn_radialEqLHS hq hs hm A B).mono Set.Icc_subset_Ici_self)
    ⟨(radialEqLHS_zero hq.ne' hs.ne' hm.ne' A B) ▸
        Real.sin_pos_of_pos_of_lt_pi (by linarith) hAB,
      (radialEqLHS_one q s m A B) ▸ sin_add_lt_sin_add_sin hA hB hAB⟩
  exact ⟨ρ, ⟨hρ_mem, hρ_eq⟩, fun ρ' ⟨hρ'_mem, hρ'_eq⟩ ↦
    (strictMonoOn_radialEqLHS hq hs hm hA hB hAB).injOn hρ'_mem.1.le hρ_mem.1.le
      (hρ'_eq.trans hρ_eq.symm)⟩

private lemma candidateRoot_eq_of_eq {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A B ρ₀ : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi)
    (hρ₀_mem : ρ₀ ∈ Set.Ioo 0 1) (hρ₀_eq : radialEqLHS q s m A B ρ₀ = Real.sin (A + B)) :
    candidateRoot q s m A B = ρ₀ := by
  have hmono := strictMonoOn_radialEqLHS hq hs hm hA hB hAB
  have hmem : ρ₀ ∈ {ρ : ℝ | 0 < ρ ∧ ρ < 1 ∧ radialEqLHS q s m A B ρ ≤ Real.sin (A + B)} :=
    ⟨hρ₀_mem.1, hρ₀_mem.2, hρ₀_eq.le⟩
  rw [candidateRoot_def]
  refine le_antisymm (csSup_le ⟨ρ₀, hmem⟩ fun ρ hρ ↦ ?_) (le_csSup ⟨1, fun _ hr ↦ hr.2.1.le⟩ hmem)
  by_contra hgt; linarith [hmono hρ₀_mem.1.le hρ.1.le (lt_of_not_ge hgt), hρ.2.2, hρ₀_eq]

/-- Under the angle budget, `candidateRoot q s m A B` lies strictly in `(0, 1)`. -/
theorem candidateRoot_mem_Ioo {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    candidateRoot q s m A B ∈ Set.Ioo 0 1 := by
  obtain ⟨_, ⟨hρ₀_mem, hρ₀_eq⟩, _⟩ := existsUnique_radialEqLHS_eq_sin hq hs hm hA hB hAB
  rwa [candidateRoot_eq_of_eq hq hs hm hA hB hAB hρ₀_mem hρ₀_eq]

/-- `candidateRoot q s m A B` solves `radialEqLHS q s m A B ρ = sin (A + B)`. -/
theorem radialEqLHS_candidateRoot {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    radialEqLHS q s m A B (candidateRoot q s m A B) = Real.sin (A + B) := by
  obtain ⟨_, ⟨hρ₀_mem, hρ₀_eq⟩, _⟩ := existsUnique_radialEqLHS_eq_sin hq hs hm hA hB hAB
  rwa [candidateRoot_eq_of_eq hq hs hm hA hB hAB hρ₀_mem hρ₀_eq]

/-- Characterization of `candidateRoot q s m A B = ρ` for `0 ≤ ρ`. -/
theorem candidateRoot_eq_iff {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A B ρ : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) (hρ : 0 ≤ ρ) :
    candidateRoot q s m A B = ρ ↔ radialEqLHS q s m A B ρ = Real.sin (A + B) := by
  have hroot := candidateRoot_mem_Ioo hq hs hm hA hB hAB
  have heq := radialEqLHS_candidateRoot hq hs hm hA hB hAB
  exact ⟨fun h ↦ h ▸ heq, fun h ↦
    (strictMonoOn_radialEqLHS hq hs hm hA hB hAB).injOn hroot.1.le hρ (heq.trans h.symm)⟩

/-- Sub-solution equivalence: for `0 ≤ ρ`, `ρ ≤ candidateRoot` iff `radialEqLHS ≤ sin(A + B)`. -/
theorem le_candidateRoot_iff {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A B ρ : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) (hρ : 0 ≤ ρ) :
    ρ ≤ candidateRoot q s m A B ↔ radialEqLHS q s m A B ρ ≤ Real.sin (A + B) := by
  rw [← radialEqLHS_candidateRoot hq hs hm hA hB hAB]
  exact ((strictMonoOn_radialEqLHS hq hs hm hA hB hAB).le_iff_le hρ
    (candidateRoot_mem_Ioo hq hs hm hA hB hAB).1.le).symm

/-- Super-solution equivalence for `0 ≤ ρ`: `candidateRoot ≤ ρ` iff `sin(A + B) ≤ radialEqLHS`. -/
theorem candidateRoot_le_iff {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A B ρ : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) (hρ : 0 ≤ ρ) :
    candidateRoot q s m A B ≤ ρ ↔ Real.sin (A + B) ≤ radialEqLHS q s m A B ρ := by
  rw [← radialEqLHS_candidateRoot hq hs hm hA hB hAB]
  exact ((strictMonoOn_radialEqLHS hq hs hm hA hB hAB).le_iff_le
    (candidateRoot_mem_Ioo hq hs hm hA hB hAB).1.le hρ).symm

private lemma continuous_radialEqLHS_sub_sin (q s m : ℕ) (r : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ radialEqLHS q s m p.1 p.2 r - Real.sin (p.1 + p.2)) := by
  simp only [radialEqLHS_def]
  exact ((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).add
    (continuous_const.mul (Real.continuous_sin.comp continuous_snd))).sub
    (Real.continuous_sin.comp (continuous_fst.add continuous_snd))

/-- Continuity of `(A, B) ↦ candidateRoot q s m A B` on `{ (A, B) | 0 < A ∧ 0 < B ∧ A + B < π }`.
-/
theorem continuousOn_candidateRoot {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ candidateRoot q s m p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < Real.pi} := by
  intro p₀ hp₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  set ρ₀ := candidateRoot q s m p₀.1 p₀.2
  have hρ₀ := candidateRoot_mem_Ioo hq hs hm hp₀.1 hp₀.2.1 hp₀.2.2
  set r₁ := max (ρ₀ / 2) (ρ₀ - ε / 2); set r₂ := min ((ρ₀ + 1) / 2) (ρ₀ + ε / 2)
  have hr₁_pos : 0 < r₁ := lt_max_of_lt_left (by linarith [hρ₀.1])
  have hr₂_pos : 0 ≤ r₂ := le_min (by linarith [hρ₀.1]) (by linarith [hρ₀.1])
  have hmono0 := strictMonoOn_radialEqLHS hq hs hm hp₀.1 hp₀.2.1 hp₀.2.2
  have heq0 := radialEqLHS_candidateRoot hq hs hm hp₀.1 hp₀.2.1 hp₀.2.2
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp
    ((continuous_radialEqLHS_sub_sin q s m r₁).continuousAt (x := p₀)) _
    (neg_pos.mpr (sub_neg.mpr (heq0 ▸ hmono0 hr₁_pos.le hρ₀.1.le
      (max_lt (by linarith [hρ₀.1]) (by linarith)))))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp
    ((continuous_radialEqLHS_sub_sin q s m r₂).continuousAt (x := p₀)) _
    (sub_pos.mpr (heq0 ▸ hmono0 hρ₀.1.le hr₂_pos (lt_min (by linarith [hρ₀.2]) (by linarith))))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
  have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hball₁ (lt_of_lt_of_le hdist (min_le_left _ _)))).2
  have h2 := (abs_lt.mp (Real.dist_eq _ _ ▸ hball₂ (lt_of_lt_of_le hdist (min_le_right _ _)))).1
  have hr₁_le := (le_candidateRoot_iff hq hs hm hp.1 hp.2.1 hp.2.2 hr₁_pos.le).mpr (by linarith)
  have hr₂_ge := (candidateRoot_le_iff hq hs hm hp.1 hp.2.1 hp.2.2 hr₂_pos).mpr (by linarith)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (ρ₀ / 2) (ρ₀ - ε / 2)],
    by linarith [min_le_right ((ρ₀ + 1) / 2) (ρ₀ + ε / 2)]⟩

private lemma tendsto_candidateRoot_one_of_neg {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {p₀ : ℝ × ℝ}
    (hneg : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      radialEqLHS q s m p₀.1 p₀.2 r - Real.sin (p₀.1 + p₀.2) < 0) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ candidateRoot q s m p.1 p.2)
      (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < Real.pi}] p₀) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set r := max (1 / 2 : ℝ) (1 - ε / 2); have hr0 : 0 < r := lt_max_of_lt_left (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((continuous_radialEqLHS_sub_sin q s m r).continuousAt (x := p₀)) _
    (neg_pos.mpr (hneg r ⟨hr0, max_lt (by norm_num) (by linarith)⟩))
  refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
  have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hball hdist)).2
  have hge := (le_candidateRoot_iff hq hs hm hp.1 hp.2.1 hp.2.2 hr0.le).mpr (by linarith)
  have hlt1 := (candidateRoot_mem_Ioo hq hs hm hp.1 hp.2.1 hp.2.2).2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)], by linarith⟩

/-- Left endpoint limit `candidateRoot q s m A B → 1` as `(A, B) → (0, B₀)` with `B₀ ∈ (0, π)`. -/
theorem tendsto_candidateRoot_left_endpoint {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {B₀ : ℝ} (hB₀ : B₀ ∈ Set.Ioo 0 Real.pi) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ candidateRoot q s m p.1 p.2)
      (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < Real.pi}] (0, B₀)) (𝓝 1) := by
  refine tendsto_candidateRoot_one_of_neg hq hs hm fun r hr ↦ ?_
  have hsB₀ := Real.sin_pos_of_pos_of_lt_pi hB₀.1 hB₀.2
  have hrq1 : r ^ q < 1 := pow_lt_one₀ hr.1.le hr.2 hq.ne'
  rw [radialEqLHS_def, Real.sin_zero, mul_zero, zero_add, zero_add]; nlinarith

/-- Right endpoint limit `candidateRoot q s m A B → 1` as `(A, B) → (A₀, 0)` with `A₀ ∈ (0, π)`.
-/
theorem tendsto_candidateRoot_right_endpoint {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A₀ : ℝ} (hA₀ : A₀ ∈ Set.Ioo 0 Real.pi) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ candidateRoot q s m p.1 p.2)
      (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < Real.pi}] (A₀, 0)) (𝓝 1) := by
  refine tendsto_candidateRoot_one_of_neg hq hs hm fun r hr ↦ ?_
  have hsA₀ := Real.sin_pos_of_pos_of_lt_pi hA₀.1 hA₀.2
  have hrsm1 : r ^ ((s : ℝ) / m) < 1 := Real.rpow_lt_one hr.1.le hr.2 (by positivity)
  rw [radialEqLHS_def, Real.sin_zero, mul_zero, add_zero, add_zero]; nlinarith

private lemma continuousOn_candidateRoot_comp {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    (a b : ℝ → ℝ) {I : Set ℝ} (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (hpos : ∀ x ∈ I, 0 < a x ∧ 0 < b x ∧ a x + b x < Real.pi) :
    ContinuousOn (fun x ↦ candidateRoot q s m (a x) (b x)) I := by
  have hc : ContinuousOn ((fun p : ℝ × ℝ ↦ candidateRoot q s m p.1 p.2) ∘ fun x ↦ (a x, b x)) I :=
    (continuousOn_candidateRoot hq hs hm).comp (ha.prodMk hb) hpos
  rw [Function.comp_def] at hc; dsimp only at hc; exact hc

private lemma tendsto_candidateRoot_comp {α : Type*} {F : Filter α} {q s m : ℕ}
    (hq : 0 < q) (hs : 0 < s) (hm : 0 < m) (a b : α → ℝ) (a₀ b₀ : ℝ)
    (ha : Filter.Tendsto a F (𝓝 a₀)) (hb : Filter.Tendsto b F (𝓝 b₀))
    (hpos : ∀ᶠ x in F, 0 < a x ∧ 0 < b x ∧ a x + b x < Real.pi)
    (hlim : (a₀ = 0 ∧ b₀ ∈ Set.Ioo 0 Real.pi) ∨ (a₀ ∈ Set.Ioo 0 Real.pi ∧ b₀ = 0)) :
    Filter.Tendsto (fun x ↦ candidateRoot q s m (a x) (b x)) F (𝓝 1) := by
  have hpair : Filter.Tendsto (fun x ↦ (a x, b x)) F
      (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < Real.pi}] (a₀, b₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.prodMk_nhds hb, hpos⟩
  rcases hlim with ⟨rfl, hB₀⟩ | ⟨hA₀, rfl⟩
  · have hc : Filter.Tendsto
        ((fun p : ℝ × ℝ ↦ candidateRoot q s m p.1 p.2) ∘ fun x ↦ (a x, b x)) F (𝓝 1) :=
      (tendsto_candidateRoot_left_endpoint hq hs hm hB₀).comp hpair
    rw [Function.comp_def] at hc; dsimp only at hc; exact hc
  · have hc : Filter.Tendsto
        ((fun p : ℝ × ℝ ↦ candidateRoot q s m p.1 p.2) ∘ fun x ↦ (a x, b x)) F (𝓝 1) :=
      (tendsto_candidateRoot_right_endpoint hq hs hm hA₀).comp hpair
    rw [Function.comp_def] at hc; dsimp only at hc; exact hc

/-- Endpoint ordering and values of `arcA` and `arcB` on `(2π p / q, 2π r / s)` when `3 ≤ s`
and `3 ≤ m * q`. -/
theorem arc_endpoints_eval {p r : ℤ} {q s m : ℕ} (hq : 0 < q) (hqs : q < s) (hm : 0 < m)
    (hdet : r * (q : ℤ) - p * (s : ℤ) = 1) (hs3 : 3 ≤ s) (hmq3 : 3 ≤ m * q) :
    let a := 2 * Real.pi * (p : ℝ) / q; let b := 2 * Real.pi * (r : ℝ) / s
    a < b ∧ 2 * Real.pi / ((m : ℝ) * q) ∈ Set.Ioo 0 Real.pi ∧
      2 * Real.pi / (s : ℝ) ∈ Set.Ioo 0 Real.pi ∧
      arcA q p a = 0 ∧ arcB m s r a = 2 * Real.pi / ((m : ℝ) * q) ∧
      arcA q p b = 2 * Real.pi / s ∧ arcB m s r b = 0 := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr (lt_trans hq hqs)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdetR : (r : ℝ) * q - (p : ℝ) * s = 1 := by exact_mod_cast hdet
  set a := 2 * Real.pi * (p : ℝ) / q; set b := 2 * Real.pi * (r : ℝ) / s
  have hgap : b - a = 2 * Real.pi / ((q : ℝ) * s) := by dsimp only [a, b]; field_simp; linarith
  have hB₀ : 2 * Real.pi / ((m : ℝ) * q) ∈ Set.Ioo 0 Real.pi :=
    ⟨by positivity, lt_of_le_of_lt (div_le_div_of_nonneg_left Real.two_pi_pos.le (by norm_num)
      (by exact_mod_cast hmq3 : (3 : ℝ) ≤ (m : ℝ) * q)) (by linarith [Real.pi_pos])⟩
  have hA₀ : 2 * Real.pi / (s : ℝ) ∈ Set.Ioo 0 Real.pi :=
    ⟨by positivity, lt_of_le_of_lt (div_le_div_of_nonneg_left Real.two_pi_pos.le (by norm_num)
      (by exact_mod_cast hs3 : (3 : ℝ) ≤ s)) (by linarith [Real.pi_pos])⟩
  refine ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / ((q : ℝ) * s) by positivity],
    hB₀, hA₀, ?_, ?_, ?_, ?_⟩
  · rw [arcA_def]; dsimp only [a]; field_simp; ring
  · rw [arcB_def]; dsimp only [a]
    calc (2 * Real.pi * (r : ℝ) - (s : ℝ) * (2 * Real.pi * (p : ℝ) / q)) / (m : ℝ)
        = 2 * Real.pi * ((r : ℝ) * q - (p : ℝ) * s) / ((m : ℝ) * q) := by field_simp
      _ = 2 * Real.pi / ((m : ℝ) * q) := by rw [hdetR, mul_one]
  · rw [arcA_def]; dsimp only [b]; field_simp; linarith
  · rw [arcB_def]; dsimp only [b]; rw [mul_div_cancel₀ _ hsR.ne', sub_self, zero_div]

private lemma farey_arc_map_params {n : ℕ} (hn : 3 ≤ n) {f g : ℚ}
    (hcons : IsConsecutiveFareyPos n f g) :
    ∃ (p r : ℤ) (q s : ℕ) (ϑfn : ℝ → ℝ),
      0 < q ∧ q < s ∧ r * (q : ℤ) - p * (s : ℤ) = 1 ∧ 1 ≤ arcM n q ∧
      3 ≤ s ∧ (4 ≤ n → 3 ≤ arcM n q * q) ∧ Continuous ϑfn ∧
      (∀ θ ∈ Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ)),
        candidateModulus n θ =
          candidateRoot q s (arcM n q) (arcA q p (ϑfn θ)) (arcB (arcM n q) s r (ϑfn θ)) ∧
        arcA q p (ϑfn θ) ∈ Set.Ioi 0 ∧ arcB (arcM n q) s r (ϑfn θ) ∈ Set.Ioi 0 ∧
        arcA q p (ϑfn θ) + arcB (arcM n q) s r (ϑfn θ) < Real.pi) ∧
      ((ϑfn (2 * Real.pi * (f : ℝ)) = 2 * Real.pi * (p : ℝ) / q ∧
          ϑfn (2 * Real.pi * (g : ℝ)) = 2 * Real.pi * (r : ℝ) / s) ∨
       (ϑfn (2 * Real.pi * (f : ℝ)) = 2 * Real.pi * (r : ℝ) / s ∧
          ϑfn (2 * Real.pi * (g : ℝ)) = 2 * Real.pi * (p : ℝ) / q)) := by
  have hlt : (f : ℝ) < (g : ℝ) := Rat.cast_lt.mpr hcons.1.lt
  have hm1 : (f : ℝ) < ((f : ℝ) + (g : ℝ)) / 2 := by linarith
  have hm2 : ((f : ℝ) + (g : ℝ)) / 2 < (g : ℝ) := by linarith
  have hpi := Real.two_pi_pos
  by_cases hle : f.den ≤ g.den
  · have hspec := orientFareyPair_spec (by omega) hcons hm1 hm2
    have hbud := angle_budget hn hcons hm1 hm2
    simp only [orientFareyPair_of_le hle] at hspec hbud
    refine ⟨f.num, g.num, f.den, g.den, id, hspec.1, hspec.2.1, hspec.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, hbud.2.2.2.2.2.2.1, fun hn4 ↦ ?_, continuous_id,
      fun θ hθ ↦ ?_, Or.inl ⟨by simp [rat_cast_eq_num_div_den, mul_div_assoc],
        by simp [rat_cast_eq_num_div_den, mul_div_assoc]⟩⟩
    · have h4 := angle_budget_four_le hn4 hcons hm1 hm2
      simp only [orientFareyPair_of_le hle] at h4; exact h4.2.1
    · have hf' := (lt_div_iff₀' hpi).mpr hθ.1; have hg' := (div_lt_iff₀' hpi).mpr hθ.2
      have hbud' := angle_budget hn hcons hf' hg'
      have hmod := candidateModulus_eq_of_between hn hcons hf' hg'
      simp only [orientFareyPair_of_le hle] at hbud' hmod
      rw [show 2 * Real.pi * (θ / (2 * Real.pi)) = θ by field_simp] at hbud' hmod
      exact ⟨hmod, hbud'.2.2.2.1, hbud'.2.2.2.2.1, hbud'.2.2.2.2.2.1⟩
  · have hden_lt : g.den < f.den := lt_of_not_ge hle
    have hspec := orientFareyPair_spec (by omega) hcons hm1 hm2
    have hbud := angle_budget hn hcons hm1 hm2
    simp only [orientFareyPair_of_lt hden_lt] at hspec hbud
    refine ⟨(1 - g).num, (1 - f).num, (1 - g).den, (1 - f).den, fun θ ↦ 2 * Real.pi - θ,
      hspec.1, hspec.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hbud.2.2.2.2.2.2.1, fun hn4 ↦ ?_, continuous_const.sub continuous_id, fun θ hθ ↦ ?_,
      Or.inr ⟨?_, ?_⟩⟩
    · have h4 := angle_budget_four_le hn4 hcons hm1 hm2
      simp only [orientFareyPair_of_lt hden_lt] at h4; exact h4.2.1
    · have hf' := (lt_div_iff₀' hpi).mpr hθ.1; have hg' := (div_lt_iff₀' hpi).mpr hθ.2
      have hbud' := angle_budget hn hcons hf' hg'
      have hmod := candidateModulus_eq_of_between hn hcons hf' hg'
      simp only [orientFareyPair_of_lt hden_lt] at hbud' hmod
      rw [show 2 * Real.pi * (1 - θ / (2 * Real.pi)) = 2 * Real.pi - θ by field_simp]
        at hbud' hmod
      exact ⟨hmod, hbud'.2.2.2.1, hbud'.2.2.2.2.1, hbud'.2.2.2.2.2.1⟩
    · dsimp only
      rw [show 2 * Real.pi - 2 * Real.pi * (f : ℝ) = 2 * Real.pi * ((1 - f : ℚ) : ℝ) by
          push_cast; ring, rat_cast_eq_num_div_den, mul_div_assoc]
    · dsimp only
      rw [show 2 * Real.pi - 2 * Real.pi * (g : ℝ) = 2 * Real.pi * ((1 - g : ℚ) : ℝ) by
          push_cast; ring, rat_cast_eq_num_div_den, mul_div_assoc]

/-- Continuity of `arcA q p` on `ℝ`. -/
theorem continuous_arcA (q : ℕ) (p : ℤ) : Continuous (arcA q p) := by
  rw [show arcA q p = fun x ↦ (q : ℝ) * x - 2 * Real.pi * (p : ℝ) from funext (arcA_def q p)]
  fun_prop

/-- Continuity of `arcB m s r` on `ℝ`. -/
theorem continuous_arcB (m s : ℕ) (r : ℤ) : Continuous (arcB m s r) := by
  rw [show arcB m s r = fun x ↦ (2 * Real.pi * (r : ℝ) - (s : ℝ) * x) / (m : ℝ) from
    funext (arcB_def m s r)]
  fun_prop

/-- Continuity of `candidateModulus n` on any open Farey interval `(2π f, 2π g)` for `3 ≤ n`. -/
theorem continuousOn_candidateModulus_Ioo {n : ℕ} (hn : 3 ≤ n) {f g : ℚ}
    (hcons : IsConsecutiveFareyPos n f g) :
    ContinuousOn (candidateModulus n)
      (Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ))) := by
  obtain ⟨p, r, q, s, ϑfn, hq, hqs, _, hm, _, _, hϑ, heval, _⟩ := farey_arc_map_params hn hcons
  exact (continuousOn_candidateRoot_comp hq (lt_trans hq hqs) hm
    (fun θ ↦ arcA q p (ϑfn θ)) (fun θ ↦ arcB (arcM n q) s r (ϑfn θ))
    ((continuous_arcA q p).comp hϑ).continuousOn
    ((continuous_arcB (arcM n q) s r).comp hϑ).continuousOn
    (fun θ hθ ↦ let ⟨_, h1, h2, h3⟩ := heval θ hθ; ⟨h1, h2, h3⟩)).congr
    fun θ hθ ↦ (heval θ hθ).1

/-- Endpoint limits `candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ) → 1` at both endpoints of
`(2π p / q, 2π r / s)` when `3 ≤ s` and `3 ≤ m * q`. -/
theorem tendsto_radialBranch_endpoints {p r : ℤ} {q s m : ℕ} (hq : 0 < q) (hqs : q < s)
    (hm : 0 < m) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1) (hs3 : 3 ≤ s) (hmq3 : 3 ≤ m * q) :
    let a := 2 * Real.pi * (p : ℝ) / q; let b := 2 * Real.pi * (r : ℝ) / s
    Filter.Tendsto (fun ϑ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ)) (𝓝[>] a) (𝓝 1) ∧
      Filter.Tendsto
        (fun ϑ ↦ candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ)) (𝓝[<] b) (𝓝 1) := by
  have hs_pos := lt_trans hq hqs
  obtain ⟨hab, hB₀, hA₀, hAa, hBa, hAb, hBb⟩ := arc_endpoints_eval hq hqs hm hdet hs3 hmq3
  exact ⟨tendsto_candidateRoot_comp hq hs_pos hm (arcA q p) (arcB m s r)
      0 (2 * Real.pi / ((m : ℝ) * q))
      (hAa ▸ (continuous_arcA q p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hBa ▸ (continuous_arcB m s r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab)
        fun _ hϑ ↦ arc_budget_Ioo hq hqs hm hdet hs3 (by omega) hϑ)
      (Or.inl ⟨rfl, hB₀⟩),
    tendsto_candidateRoot_comp hq hs_pos hm (arcA q p) (arcB m s r)
      (2 * Real.pi / (s : ℝ)) 0
      (hAb ▸ (continuous_arcA q p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hBb ▸ (continuous_arcB m s r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab)
        fun _ hϑ ↦ arc_budget_Ioo hq hqs hm hdet hs3 (by omega) hϑ)
      (Or.inr ⟨hA₀, rfl⟩)⟩

private lemma tendsto_candidateModulus_endpoint {n : ℕ} (hn : 4 ≤ n) {f g : ℚ}
    (hcons : IsConsecutiveFareyPos n f g) :
    Filter.Tendsto (candidateModulus n) (𝓝[>] (2 * Real.pi * (f : ℝ))) (𝓝 1) ∧
      Filter.Tendsto (candidateModulus n) (𝓝[<] (2 * Real.pi * (g : ℝ))) (𝓝 1) := by
  obtain ⟨p, r, q, s, ϑfn, hq, hqs, hdet, hm, hs3, hmq3_fn, hϑ, heval, hLR⟩ :=
    farey_arc_map_params (by omega) hcons
  have hmq3 := hmq3_fn hn; have hs_pos := lt_trans hq hqs
  have hfg : 2 * Real.pi * (f : ℝ) < 2 * Real.pi * (g : ℝ) :=
    mul_lt_mul_of_pos_left (Rat.cast_lt.mpr hcons.1.lt) Real.two_pi_pos
  obtain ⟨_, hB₀, hA₀, hAa, hBa, hAb, hBb⟩ := arc_endpoints_eval hq hqs hm hdet hs3 hmq3
  have hA_cont := (continuous_arcA q p).comp hϑ
  have hB_cont := (continuous_arcB (arcM n q) s r).comp hϑ
  have tend_of : ∀ {F : Filter ℝ} {θ₀ a₀ b₀ : ℝ},
      Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ)) ∈ F → F ≤ 𝓝 θ₀ →
      arcA q p (ϑfn θ₀) = a₀ → arcB (arcM n q) s r (ϑfn θ₀) = b₀ →
      ((a₀ = 0 ∧ b₀ ∈ Set.Ioo 0 Real.pi) ∨ (a₀ ∈ Set.Ioo 0 Real.pi ∧ b₀ = 0)) →
      Filter.Tendsto (candidateModulus n) F (𝓝 1) := fun hIF hFn ha₀ hb₀ hlim ↦
    (tendsto_candidateRoot_comp hq hs_pos hm
      (fun θ ↦ arcA q p (ϑfn θ)) (fun θ ↦ arcB (arcM n q) s r (ϑfn θ)) _ _
      (ha₀ ▸ hA_cont.continuousAt.tendsto.mono_left hFn)
      (hb₀ ▸ hB_cont.continuousAt.tendsto.mono_left hFn)
      (Filter.eventually_of_mem hIF fun θ hθ ↦ let ⟨_, h1, h2, h3⟩ := heval θ hθ; ⟨h1, h2, h3⟩)
      hlim).congr' (Filter.eventuallyEq_of_mem hIF fun θ hθ ↦ (heval θ hθ).1.symm)
  rcases hLR with ⟨hf_eq, hg_eq⟩ | ⟨hf_eq, hg_eq⟩
  · exact ⟨tend_of (Ioo_mem_nhdsGT hfg) nhdsWithin_le_nhds (hf_eq ▸ hAa) (hf_eq ▸ hBa)
        (Or.inl ⟨rfl, hB₀⟩),
      tend_of (Ioo_mem_nhdsLT hfg) nhdsWithin_le_nhds (hg_eq ▸ hAb) (hg_eq ▸ hBb)
        (Or.inr ⟨hA₀, rfl⟩)⟩
  · exact ⟨tend_of (Ioo_mem_nhdsGT hfg) nhdsWithin_le_nhds (hf_eq ▸ hAb) (hf_eq ▸ hBb)
        (Or.inr ⟨hA₀, rfl⟩),
      tend_of (Ioo_mem_nhdsLT hfg) nhdsWithin_le_nhds (hg_eq ▸ hAa) (hg_eq ▸ hBa)
        (Or.inl ⟨rfl, hB₀⟩)⟩

private lemma isConsecutiveFareyPos_pred {n : ℕ} {r₀ : ℚ} (hr₀ : r₀ ∈ fareyPos n)
    (hr₀_pos : 0 < r₀) :
    let S := (fareyPos n).filter (· < r₀)
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨zero_mem_fareyPos (le_trans r₀.pos (Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hr₀).1).2),
        hr₀_pos⟩⟩
    IsConsecutiveFareyPos n (S.max' hS) r₀ := by
  classical
  have h1 : 1 ≤ n := le_trans r₀.pos (Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hr₀).1).2
  set S := (fareyPos n).filter (· < r₀)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨zero_mem_fareyPos h1, hr₀_pos⟩⟩
  have hf₀_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
  refine ⟨⟨(mem_fareyPos_iff.mp hf₀_mem.1).1, (mem_fareyPos_iff.mp hr₀).1, hf₀_mem.2,
    fun h hh ⟨hfh, hhr⟩ ↦ not_lt_of_ge (Finset.le_max' S h (Finset.mem_filter.mpr
      ⟨mem_fareyPos_iff.mpr ⟨hh, le_trans hhr.le (mem_fareyPos_iff.mp hr₀).2⟩, hhr⟩)) hfh⟩,
    (mem_fareyPos_iff.mp hf₀_mem.1).2, (mem_fareyPos_iff.mp hr₀).2⟩

private lemma isConsecutiveFareyPos_succ {n : ℕ} (hn : 2 ≤ n) {r₀ : ℚ} (hr₀ : r₀ ∈ fareyPos n)
    (hr₀_lt : r₀ < 1 / 2) : IsConsecutiveFareyPos n r₀ (Rat.fareySucc n r₀) := by
  have hr₀_fin := Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hr₀).1
  have hcons := Rat.isConsecutiveFarey_fareySucc (Rat.mem_fareyHalfOpenFinset.mpr
    ⟨⟨hr₀_fin.1.1, lt_trans hr₀_lt (by norm_num)⟩, hr₀_fin.2⟩)
  exact ⟨hcons, (mem_fareyPos_iff.mp hr₀).2, by
    by_contra hgt
    exact hcons.not_between (mem_fareyPos_iff.mp (one_half_mem_fareyPos hn)).1
      ⟨hr₀_lt, lt_of_not_ge hgt⟩⟩

/-- Global continuity of `candidateModulus n` on `[0, π]` for `4 ≤ n`. -/
theorem continuousOn_candidateModulus {n : ℕ} (hn : 4 ≤ n) :
    ContinuousOn (candidateModulus n) (Set.Icc 0 Real.pi) := by
  intro θ₀ hθ₀; have hpi := Real.two_pi_pos; set x₀ := θ₀ / (2 * Real.pi)
  have hx₀0 : 0 ≤ x₀ := div_nonneg hθ₀.1 hpi.le
  have hx₀1 : x₀ ≤ 1 / 2 := by rw [div_le_div_iff₀ hpi (by norm_num)]; linarith [hθ₀.2]
  by_cases hmem : ∃ r₀ ∈ fareyPos n, (r₀ : ℝ) = x₀
  · rcases hmem with ⟨r₀, hr₀, hr₀_eq⟩
    have hval := candidateModulus_eq_one_of_mem hθ₀.1 hθ₀.2 hr₀ hr₀_eq
    rw [ContinuousWithinAt, hval, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hθ₀_eq : θ₀ = 2 * Real.pi * (r₀ : ℝ) := by
      dsimp only [x₀] at hr₀_eq; rw [hr₀_eq]; field_simp
    have hL : ∃ δ₁ > 0, ∀ θ ∈ Set.Icc 0 Real.pi, θ < θ₀ → θ₀ - θ < δ₁ →
        dist (candidateModulus n θ) 1 < ε := by
      by_cases hr₀_pos : 0 < r₀
      · have ht :=
          (tendsto_candidateModulus_endpoint hn (isConsecutiveFareyPos_pred hr₀ hr₀_pos)).2
        rw [← hθ₀_eq, Metric.tendsto_nhdsWithin_nhds] at ht
        obtain ⟨δ₁, hδ₁, hball₁⟩ := ht ε hε
        exact ⟨δ₁, hδ₁, fun θ _ hlt _ ↦
          hball₁ hlt (by rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub])⟩
      · have hr₀_zero : r₀ = 0 :=
          le_antisymm (not_lt.mp hr₀_pos) (Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hr₀).1).1.1
        refine ⟨1, one_pos, fun θ hθ hlt _ ↦ False.elim ?_⟩
        rw [hθ₀_eq, hr₀_zero, Rat.cast_zero, mul_zero] at hlt; linarith [hθ.1]
    have hR : ∃ δ₂ > 0, ∀ θ ∈ Set.Icc 0 Real.pi, θ₀ < θ → θ - θ₀ < δ₂ →
        dist (candidateModulus n θ) 1 < ε := by
      by_cases hr₀_lt : r₀ < 1 / 2
      · have ht := (tendsto_candidateModulus_endpoint hn
          (isConsecutiveFareyPos_succ (by omega) hr₀ hr₀_lt)).1
        rw [← hθ₀_eq, Metric.tendsto_nhdsWithin_nhds] at ht
        obtain ⟨δ₂, hδ₂, hball₂⟩ := ht ε hε
        exact ⟨δ₂, hδ₂, fun θ _ hlt _ ↦
          hball₂ hlt (by rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)])⟩
      · have hr₀_half : r₀ = 1 / 2 := le_antisymm (mem_fareyPos_iff.mp hr₀).2 (not_lt.mp hr₀_lt)
        refine ⟨1, one_pos, fun θ hθ hlt _ ↦ False.elim ?_⟩
        have : θ₀ = Real.pi := by rw [hθ₀_eq, hr₀_half]; push_cast; ring
        linarith [hθ.2]
    rcases hL with ⟨δ₁, hδ₁, hL⟩; rcases hR with ⟨δ₂, hδ₂, hR⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
    · exact hL θ hθ hlt (lt_of_lt_of_le (by rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hdist)
        (min_le_left _ _))
    · simp [hval, hε]
    · exact hR θ hθ hgt (lt_of_lt_of_le (by rwa [abs_of_pos (sub_pos.mpr hgt)] at hdist)
        (min_le_right _ _))
  · push Not at hmem
    have hleft := isConsecutiveFareyPos_fareyLeftEndpoint (by omega) hx₀0 hx₀1 hmem
    have hθ_lo := (lt_div_iff₀' hpi).mp hleft.2.1; have hθ_hi := (div_lt_iff₀' hpi).mp hleft.2.2
    exact ((continuousOn_candidateModulus_Ioo (by omega) hleft.1).continuousWithinAt
      ⟨hθ_lo, hθ_hi⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hθ_lo hθ_hi))

/-- Positivity of `candidateModulus n θ` on `[0, π]` for `3 ≤ n`. -/
theorem candidateModulus_pos {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    0 < candidateModulus n θ := by
  have hpi := Real.two_pi_pos; set x := θ / (2 * Real.pi)
  by_cases hmem : ∃ r ∈ fareyPos n, (r : ℝ) = x
  · rcases hmem with ⟨r, hr, hr_eq⟩
    rw [candidateModulus_eq_one_of_mem hθ.1 hθ.2 hr hr_eq]; exact one_pos
  · push Not at hmem
    have hleft := isConsecutiveFareyPos_fareyLeftEndpoint (by omega)
      (div_nonneg hθ.1 hpi.le) (by rw [div_le_div_iff₀ hpi (by norm_num)]; linarith [hθ.2]) hmem
    rw [candidateModulus_eq_of_between hn hleft.1 hleft.2.1 hleft.2.2]
    have hbud := angle_budget hn hleft.1 hleft.2.1 hleft.2.2
    have hspec := orientFareyPair_spec (by omega) hleft.1 hleft.2.1 hleft.2.2
    dsimp only at hbud hspec ⊢
    exact (candidateRoot_mem_Ioo hspec.1 (lt_trans hspec.1 hspec.2.1)
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.1 hbud.2.2.2.2.1 hbud.2.2.2.2.2.1).1

private lemma sin_mul_div_tendsto (c : ℝ) :
    Filter.Tendsto (fun δ : ℝ ↦ Real.sin (c * δ) / δ) (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun δ : ℝ ↦ Real.sin (c * δ)) c 0 := by
    simpa [mul_zero, Real.cos_zero, mul_one] using
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c : HasDerivAt (fun δ ↦ c * δ) c 0).sin
  refine (hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ _; simp [div_eq_inv_mul]

/-- Limit of `candidateModulus 3` at `π⁻`: $\lim_{\theta \uparrow \pi} K_3(\theta) = 1 / 2$. -/
theorem tendsto_candidateModulus_three_pi :
    Filter.Tendsto (candidateModulus 3) (𝓝[<] Real.pi) (𝓝 (1 / 2)) := by
  have hcons : IsConsecutiveFareyPos 3 (1 / 3) (1 / 2) := by
    rw [isConsecutiveFareyPos_def, Rat.isConsecutiveFarey_iff, Rat.fareyFinset_three]
    refine ⟨⟨by simp, by simp, by norm_num, fun s hs ↦ ?_⟩, by norm_num, by norm_num⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlo : 2 * Real.pi * ((1 / 3 : ℚ) : ℝ) = 2 * Real.pi / 3 := by push_cast; ring
  have hhi : 2 * Real.pi * ((1 / 2 : ℚ) : ℝ) = Real.pi := by push_cast; ring
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set r₁ := max (1 / 4 : ℝ) (1 / 2 - ε / 2); set r₂ := min (3 / 4 : ℝ) (1 / 2 + ε / 2)
  have hr₁_pos : 0 < r₁ := lt_max_of_lt_left (by norm_num)
  have hr₁_lt : r₁ < 1 / 2 := max_lt (by norm_num) (by linarith)
  have hr₂_gt : 1 / 2 < r₂ := lt_min (by norm_num) (by linarith)
  let Q (r δ : ℝ) : ℝ :=
    r ^ 3 * (Real.sin (2 * δ) / δ) + r ^ 2 * (Real.sin (3 * δ) / δ) - Real.sin δ / δ
  have hQ_tend : ∀ r : ℝ, Filter.Tendsto (Q r) (𝓝[>] 0) (𝓝 (2 * r ^ 3 + 3 * r ^ 2 - 1)) :=
    fun r ↦ by
      have h1 : Filter.Tendsto (fun δ : ℝ ↦ Real.sin δ / δ) (𝓝[>] 0) (𝓝 1) := by
        simpa [one_mul] using sin_mul_div_tendsto 1
      simpa [Q, mul_comm] using ((tendsto_const_nhds.mul (sin_mul_div_tendsto 2)).add
        (tendsto_const_nhds.mul (sin_mul_div_tendsto 3))).sub h1
  have hpoly₁ : 2 * r₁ ^ 3 + 3 * r₁ ^ 2 - 1 < 0 := by
    rw [show 2 * r₁ ^ 3 + 3 * r₁ ^ 2 - 1 = (2 * r₁ - 1) * (r₁ + 1) ^ 2 by ring]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  have hpoly₂ : 0 < 2 * r₂ ^ 3 + 3 * r₂ ^ 2 - 1 := by
    rw [show 2 * r₂ ^ 3 + 3 * r₂ ^ 2 - 1 = (2 * r₂ - 1) * (r₂ + 1) ^ 2 by ring]
    exact mul_pos (by linarith) (by positivity)
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (((hQ_tend r₁).eventually (gt_mem_nhds hpoly₁)).and
      ((hQ_tend r₂).eventually (lt_mem_nhds hpoly₂)))
  refine ⟨min δ₀ (Real.pi / 3), lt_min hδ₀ (by positivity), fun θ hθ_lt hdist ↦ ?_⟩
  set δ := Real.pi - θ; have hδ_pos : 0 < δ := sub_pos.mpr hθ_lt
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hθ_lt), neg_sub] at hdist
  obtain ⟨hQ₁, hQ₂⟩ := hδ₀_prop ⟨hδ_pos, lt_of_lt_of_le hdist (min_le_left _ _)⟩
  have hδ_pi3 : δ < Real.pi / 3 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hθ_lo : 2 * Real.pi / 3 < θ := by dsimp [δ] at hδ_pi3; linarith
  have hmod := candidateModulus_eq_of_between (by omega) hcons
    ((lt_div_iff₀' Real.two_pi_pos).mpr (by rwa [hlo]))
    ((div_lt_iff₀' Real.two_pi_pos).mpr (by rwa [hhi]))
  simp only [orientFareyPair_of_lt (by norm_num : (1 / 2 : ℚ).den < (1 / 3 : ℚ).den)] at hmod
  rw [show (1 - (1 / 2 : ℚ)).num = 1 by norm_num, show (1 - (1 / 2 : ℚ)).den = 2 by norm_num,
    show (1 - (1 / 3 : ℚ)).num = 2 by norm_num, show (1 - (1 / 3 : ℚ)).den = 3 by norm_num,
    show arcM 3 2 = 1 by rw [arcM_def],
    show arcA 2 1 (2 * Real.pi * (1 - θ / (2 * Real.pi))) = 2 * δ by
      rw [arcA_def]; dsimp only [δ]; field_simp; ring,
    show arcB 1 3 2 (2 * Real.pi * (1 - θ / (2 * Real.pi))) = Real.pi - 3 * δ by
      rw [arcB_def]; dsimp only [δ]; field_simp; ring] at hmod
  have hA_pos : 0 < 2 * δ := by positivity
  have hB_pos : 0 < Real.pi - 3 * δ := by linarith
  have hAB_lt : 2 * δ + (Real.pi - 3 * δ) < Real.pi := by linarith
  have hLHS_eq : ∀ r : ℝ, radialEqLHS 2 3 1 (2 * δ) (Real.pi - 3 * δ) r -
      Real.sin (2 * δ + (Real.pi - 3 * δ)) = δ * Q r δ := fun r ↦ by
    rw [radialEqLHS_def, Real.sin_pi_sub (3 * δ),
      show 2 * δ + (Real.pi - 3 * δ) = Real.pi - δ by ring, Real.sin_pi_sub δ,
      show ((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [Q]; field_simp
  have hr₁_le := (le_candidateRoot_iff (q := 2) (s := 3) (m := 1) (by omega) (by omega) (by omega)
    hA_pos hB_pos hAB_lt hr₁_pos.le).mpr (by
      linarith [(hLHS_eq r₁).symm ▸ mul_neg_of_pos_of_neg hδ_pos hQ₁])
  have hr₂_ge := (candidateRoot_le_iff (q := 2) (s := 3) (m := 1) (by omega) (by omega) (by omega)
    hA_pos hB_pos hAB_lt (by linarith : 0 ≤ r₂)).mpr (by
      linarith [(hLHS_eq r₂).symm ▸ mul_pos hδ_pos hQ₂])
  rw [hmod, Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (1 / 4 : ℝ) (1 / 2 - ε / 2)],
    by linarith [min_le_right (3 / 4 : ℝ) (1 / 2 + ε / 2)]⟩

/-! ### Strict Convexity and Jensen Modulus Bound (`thm:convex-product`) -/

/-- Auxiliary line-equation function $\mathcal D(u) = \cos u + c \sin u$. -/
noncomputable def lineFactor (c u : ℝ) : ℝ :=
  Real.cos u + c * Real.sin u

/-- Definitional unfolding of `lineFactor`. -/
theorem lineFactor_def (c u : ℝ) : lineFactor c u = Real.cos u + c * Real.sin u :=
  rfl

/-- Identity $\cos u - \cot M \sin u = \sin(M - u) / \sin M$ for $M \in (0, \pi)$. -/
theorem lineFactor_eq_sin_sub_div_sin {M : ℝ} (hM : M ∈ Set.Ioo 0 Real.pi) (u : ℝ) :
    lineFactor (-Real.cos M / Real.sin M) u = Real.sin (M - u) / Real.sin M := by
  have hsM : Real.sin M ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hM.1 hM.2).ne'
  rw [lineFactor_def, Real.sin_sub]; field_simp; ring

/-- Convex log-modulus function $F(u) = -\log(\sin(M - u) / \sin M)$ on $(0, M)$. -/
noncomputable def convexLogFactor (M u : ℝ) : ℝ :=
  -Real.log (Real.sin (M - u) / Real.sin M)

/-- Definitional unfolding of `convexLogFactor`. -/
theorem convexLogFactor_def (M u : ℝ) :
    convexLogFactor M u = -Real.log (Real.sin (M - u) / Real.sin M) :=
  rfl

/-- First derivative $F'(u) = \cos(M - u) / \sin(M - u)$ on $(0, M)$ for $M \in (0, \pi)$. -/
theorem hasDerivAt_convexLogFactor {M : ℝ} (hM : M ∈ Set.Ioo 0 Real.pi)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 M) :
    HasDerivAt (convexLogFactor M) (Real.cos (M - u) / Real.sin (M - u)) u := by
  have hsM := Real.sin_pos_of_pos_of_lt_pi hM.1 hM.2
  have hsMu := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.2) (by linarith [hM.2, hu.1])
  have hsub : HasDerivAt (fun x : ℝ ↦ M - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub M
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (M - x) / Real.sin M)
      (-Real.cos (M - u) / Real.sin M) u := by
    simpa [Function.comp_def, mul_neg, neg_div] using
      ((Real.hasDerivAt_sin (M - u)).comp u hsub).div_const (Real.sin M)
  have hlog := (hsin.log (div_pos hsMu hsM).ne').neg
  rwa [show -((-Real.cos (M - u) / Real.sin M) / (Real.sin (M - u) / Real.sin M)) =
    Real.cos (M - u) / Real.sin (M - u) by field_simp] at hlog

/-- Second derivative $F''(u) = 1 + (\cos(M - u)/\sin(M - u))^2 \ge 1$ on $(0, M)$. -/
theorem one_le_deriv2_convexLogFactor {M : ℝ} (hM : M ∈ Set.Ioo 0 Real.pi)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 M) :
    (deriv^[2] (convexLogFactor M)) u = 1 + (Real.cos (M - u) / Real.sin (M - u)) ^ 2 ∧
      1 ≤ (deriv^[2] (convexLogFactor M)) u := by
  have hsMu := (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.2) (by linarith [hM.2, hu.1])).ne'
  have hev : deriv (convexLogFactor M) =ᶠ[𝓝 u]
      fun x : ℝ ↦ Real.cos (M - x) / Real.sin (M - x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    exact (hasDerivAt_convexLogFactor hM hx).deriv
  have hsub : HasDerivAt (fun x : ℝ ↦ M - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub M
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (M - x)) (Real.sin (M - u)) u := by
    simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using
      (Real.hasDerivAt_cos (M - u)).comp u hsub
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (M - x)) (-Real.cos (M - u)) u := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_sin (M - u)).comp u hsub
  have hquot := (hcos.fun_div hsin hsMu).congr_of_eventuallyEq hev
  have hval : (Real.sin (M - u) * Real.sin (M - u) - Real.cos (M - u) * -Real.cos (M - u)) /
      Real.sin (M - u) ^ 2 = 1 + (Real.cos (M - u) / Real.sin (M - u)) ^ 2 := by
    field_simp
    linarith [Real.sin_sq_add_cos_sq (M - u), sq (Real.sin (M - u)), sq (Real.cos (M - u))]
  have hd2 :
      (deriv^[2] (convexLogFactor M)) u = 1 + (Real.cos (M - u) / Real.sin (M - u)) ^ 2 := by
    change deriv (deriv (convexLogFactor M)) u = _; rw [hquot.deriv, hval]
  exact ⟨hd2, by rw [hd2]; linarith [sq_nonneg (Real.cos (M - u) / Real.sin (M - u))]⟩

/-- Strict convexity of `convexLogFactor M` on `(0, M)` for $M \in (0, \pi)$. -/
theorem strictConvexOn_convexLogFactor {M : ℝ} (hM : M ∈ Set.Ioo 0 Real.pi) :
    StrictConvexOn ℝ (Set.Ioo 0 M) (convexLogFactor M) :=
  strictConvexOn_of_deriv2_pos (convex_Ioo 0 M)
    (fun _ hu ↦ (hasDerivAt_convexLogFactor hM hu).continuousAt.continuousWithinAt)
    (fun _ hu ↦ by rw [interior_Ioo] at hu; linarith [(one_le_deriv2_convexLogFactor hM hu).2])

/-- Derivative of $\beta \mapsto \mathrm{Arg}(w - \beta)$ when $\mathrm{Im}\, w > 0$:
$\frac{du}{d\beta} = \frac{\mathrm{Im}\, w}{\|w - \beta\|^2} > 0$. -/
theorem hasDerivAt_arg_sub {w : ℂ} (hw : 0 < w.im) (β : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.arg (w - (x : ℂ))) (w.im / ‖w - (β : ℂ)‖ ^ 2) β := by
  let N : ℝ → ℝ := fun x ↦ (w.re - x) ^ 2 + w.im ^ 2
  have hN_eq : ∀ x : ℝ, N x = ‖w - (x : ℂ)‖ ^ 2 := fun x ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    dsimp only [N]; ring
  have hN_pos : ∀ x : ℝ, 0 < N x := fun x ↦ by dsimp only [N]; positivity
  have hs0 : √(N β) ≠ 0 := (Real.sqrt_pos.mpr (hN_pos β)).ne'
  have hsq : √(N β) ^ 2 = N β := Real.sq_sqrt (hN_pos β).le
  have hN0 : N β ≠ 0 := (hN_pos β).ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ w.re - x) (-1) β := by
    simpa using (hasDerivAt_id β).const_sub w.re
  have hN_d : HasDerivAt N (2 * (w.re - β) * (-1)) β := by
    simpa [N] using (hsub.pow 2).add_const (w.im ^ 2)
  have hsqrt_d : HasDerivAt (fun x : ℝ ↦ √(N x)) (-(w.re - β) / √(N β)) β := by
    have hd := hN_d.sqrt hN0
    rwa [show 2 * (w.re - β) * (-1) / (2 * √(N β)) = -(w.re - β) / √(N β) by ring] at hd
  have hf_d : HasDerivAt (fun x : ℝ ↦ (w.re - x) / √(N x)) (-w.im ^ 2 / (N β * √(N β))) β := by
    have hd := hsub.fun_div hsqrt_d hs0
    have hval : ((-1) * √(N β) - (w.re - β) * (-(w.re - β) / √(N β))) / √(N β) ^ 2 =
        -w.im ^ 2 / (N β * √(N β)) := by
      calc ((-1) * √(N β) - (w.re - β) * (-(w.re - β) / √(N β))) / √(N β) ^ 2
          = (-√(N β) ^ 2 + (w.re - β) ^ 2) / (√(N β) ^ 2 * √(N β)) := by field_simp; ring
        _ = (-N β + (w.re - β) ^ 2) / (N β * √(N β)) := by rw [hsq]
        _ = -w.im ^ 2 / (N β * √(N β)) := by dsimp only [N]; ring
    rwa [hval] at hd
  set q₀ := (w.re - β) / √(N β)
  have h1s : 1 - q₀ ^ 2 = w.im ^ 2 / N β := by
    dsimp only [q₀]; rw [div_pow, hsq]; field_simp; dsimp only [N]; ring
  have hqa : |q₀| < 1 := (sq_lt_one_iff_abs_lt_one _).mp (by
    linarith [show 0 < 1 - q₀ ^ 2 by rw [h1s]; exact div_pos (sq_pos_of_pos hw) (hN_pos β)])
  have hcomp := (Real.hasDerivAt_arccos
    (fun h ↦ by change q₀ = -1 at h; rw [h, abs_neg, abs_one] at hqa; linarith)
    (fun h ↦ by change q₀ = 1 at h; rw [h, abs_one] at hqa; linarith)).comp β hf_d
  have harg : (fun x : ℝ ↦ Complex.arg (w - (x : ℂ))) =
      fun x : ℝ ↦ Real.arccos ((w.re - x) / √(N x)) := funext fun x ↦ by
    rw [Complex.arg_of_im_pos (by simpa using hw),
      show √(N x) = ‖w - (x : ℂ)‖ from hN_eq x ▸ Real.sqrt_sq (norm_nonneg _)]; simp
  have hval : -(1 / √(1 - ((w.re - β) / √(N β)) ^ 2)) * (-w.im ^ 2 / (N β * √(N β))) =
      w.im / ‖w - (β : ℂ)‖ ^ 2 := by
    change -(1 / √(1 - q₀ ^ 2)) * (-w.im ^ 2 / (N β * √(N β))) = w.im / ‖w - (β : ℂ)‖ ^ 2
    rw [h1s, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hw.le, ← hN_eq β]
    have := hw.ne'; field_simp
  simpa only [Function.comp_def, ← harg, hval] using hcomp

/-- Global strict monotonicity of $\beta \mapsto \mathrm{Arg}(w - \beta)$ on $\mathbb{R}$
for $\mathrm{Im}\, w > 0$. -/
theorem strictMono_arg_sub {w : ℂ} (hw : 0 < w.im) :
    StrictMono (fun β : ℝ ↦ Complex.arg (w - (β : ℂ))) := by
  refine strictMono_of_deriv_pos fun β ↦ ?_
  rw [(hasDerivAt_arg_sub hw β).deriv]
  have him : 0 < (w - (β : ℂ)).im := by simpa using hw
  have hne : w - (β : ℂ) ≠ 0 := fun h ↦ by rw [h] at him; simp at him
  exact div_pos hw (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Strict monotonicity of $\beta \mapsto \mathrm{Arg}(w - \beta)$ on $[0, 1)$ when
$\mathrm{Im}\, w > 0$. -/
theorem strictMonoOn_arg_sub {w : ℂ} (hw : 0 < w.im) :
    StrictMonoOn (fun β : ℝ ↦ Complex.arg (w - (β : ℂ))) (Set.Ico 0 1) :=
  (strictMono_arg_sub hw).strictMonoOn _

private lemma complex_exp_two_pi_int_mul_I (k : ℤ) :
    Complex.exp ((2 * Real.pi * (k : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [show ((2 * Real.pi * (k : ℝ) : ℂ) * Complex.I) = (k : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

/-- Polar representation, real and imaginary parts, positivity of the imaginary part, and
principal argument of `ω ^ q` for `ω = ρ * exp (ϑ * I)` with `0 < ρ` and `arcA q p ϑ ∈ (0, π)`.
-/
theorem omega_pow_q_props {p : ℤ} {q : ℕ} {ρ ϑ : ℝ} (hρ0 : 0 < ρ)
    (hA0 : 0 < arcA q p ϑ) (hApi : arcA q p ϑ < Real.pi) :
    let ω : ℂ := (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I); let A := arcA q p ϑ
    ω ^ q = ((ρ ^ q : ℝ) : ℂ) * Complex.exp ((A : ℂ) * Complex.I) ∧
      (ω ^ q).re = ρ ^ q * Real.cos A ∧ (ω ^ q).im = ρ ^ q * Real.sin A ∧
      0 < (ω ^ q).im ∧ Complex.arg (ω ^ q) = A := by
  have hpolar : (((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q) =
      ((ρ ^ q : ℝ) : ℂ) * Complex.exp ((arcA q p ϑ : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
      show (q : ℂ) * ((ϑ : ℂ) * Complex.I) =
        (arcA q p ϑ : ℂ) * Complex.I + (2 * Real.pi * (p : ℝ) : ℂ) * Complex.I by
          simp only [arcA_def]; push_cast; ring,
      Complex.exp_add, complex_exp_two_pi_int_mul_I p, mul_one]
  have hre : ((((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q)).re =
      ρ ^ q * Real.cos (arcA q p ϑ) := by
    rw [hpolar]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have him : ((((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q)).im =
      ρ ^ q * Real.sin (arcA q p ϑ) := by
    rw [hpolar]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
  have him_pos : 0 < ((((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q)).im := by
    rw [him]; exact mul_pos (pow_pos hρ0 q) (Real.sin_pos_of_pos_of_lt_pi hA0 hApi)
  have harg : Complex.arg (((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q) = arcA q p ϑ := by
    rw [hpolar, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I (pow_pos hρ0 q) ⟨by linarith [Real.pi_pos], hApi.le⟩
  exact ⟨hpolar, hre, him, him_pos, harg⟩

/-- **Theorem (`thm:convex-product` / `thm:jensen`)**: Under the product relation and real phase
identity for $\omega = \rho e^{i\vartheta}$ ($0 < \rho < 1$) and weights $\beta_j \in [0, 1)$,
$\rho^{s/m} \sin A + \rho^q \sin B \le \sin(A + B)$, with equality iff all $\beta_j$ coincide;
consequently $\rho \le \rho_*$. -/
theorem modulus_bound_of_product_phase {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (_hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    {ϑ ρ : ℝ} (hϑ_lo : (p : ℝ) / q < ϑ / (2 * Real.pi))
    (hϑ_hi : ϑ / (2 * Real.pi) < (r : ℝ) / s)
    (hAB : arcA q p ϑ + arcB m s r ϑ < Real.pi) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ω : ℂ} (hω : ω = (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I))
    {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ico 0 1)
    (hprod : ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) =
      ∏ j : Fin m, ((1 - β j : ℝ) : ℂ))
    (hphase : ((s : ℝ) - (m : ℝ) * (q : ℝ)) * ϑ +
        ∑ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) =
      2 * Real.pi * ((r : ℝ) - (m : ℝ) * (p : ℝ))) :
    let A := arcA q p ϑ; let B := arcB m s r ϑ
    radialEqLHS q s m A B ρ ≤ Real.sin (A + B) ∧
      (radialEqLHS q s m A B ρ = Real.sin (A + B) ↔ ∀ j k : Fin m, β j = β k) ∧
      ρ ≤ candidateRoot q s m A B := by
  have hs_pos := lt_trans hq hqs; have hpi := Real.two_pi_pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set A := arcA q p ϑ; set B := arcB m s r ϑ
  have hA_pos : 0 < A := by
    have h := (div_lt_iff₀ hqR).mp (by
      have hm_lo := mul_lt_mul_of_pos_left hϑ_lo hpi
      rwa [mul_div_cancel₀ _ hpi.ne', mul_div_assoc'] at hm_lo)
    dsimp only [A]; rw [arcA_def]; linarith
  have hB_pos : 0 < B := by
    have h := (lt_div_iff₀ hsR).mp (by
      have hm_hi := mul_lt_mul_of_pos_left hϑ_hi hpi
      rwa [mul_div_cancel₀ _ hpi.ne', mul_div_assoc'] at hm_hi)
    dsimp only [B]; rw [arcB_def]; exact div_pos (by linarith) hmR
  have hA_lt_pi : A < Real.pi := by linarith
  set w : ℂ := ω ^ q
  obtain ⟨_, hw_re, hw_im, hw_im_pos, hw_arg⟩ :=
    hω ▸ omega_pow_q_props (p := p) (q := q) hρ0 hA_pos hA_lt_pi
  rw [show arcA q p ϑ = A from rfl] at hw_re hw_im hw_arg
  have hρq_pos := pow_pos hρ0 q; have hsA_pos := Real.sin_pos_of_pos_of_lt_pi hA_pos hA_lt_pi
  set M := Complex.arg (w - 1)
  have hM_im : 0 < (w - 1).im := by simpa using hw_im_pos
  have hM_ne0 : w - 1 ≠ 0 := fun h ↦ by rw [h] at hM_im; simp at hM_im
  have hM_pos : 0 < M := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hM_im.le) fun h ↦ by
    have hre_lt : w.re < 1 := hw_re ▸ lt_of_le_of_lt
      (mul_le_of_le_one_right hρq_pos.le (Real.cos_le_one A)) (pow_lt_one₀ hρ0.le hρ1 hq.ne')
    linarith [(Complex.arg_eq_zero_iff.mp h.symm).2]
  have hM_lt_pi : M < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hM_im.ne')
  have hM_mem : M ∈ Set.Ioo 0 Real.pi := ⟨hM_pos, hM_lt_pi⟩
  set c := (1 - w.re) / w.im
  have hc_eq : c = -Real.cos M / Real.sin M := by
    have := (Real.sin_pos_of_pos_of_lt_pi hM_pos hM_lt_pi).ne'
    have := norm_ne_zero_iff.mpr hM_ne0
    have hcos : Real.cos M = (w.re - 1) / ‖w - 1‖ := by simpa using Complex.cos_arg hM_ne0
    have hsin : Real.sin M = w.im / ‖w - 1‖ := by simpa using Complex.sin_arg (w - 1)
    dsimp only [c]; rw [hcos, hsin]; field_simp; ring
  set u : Fin m → ℝ := fun j ↦ Complex.arg (w - (β j : ℂ))
  have hu_ge_A : ∀ j : Fin m, A ≤ u j := fun j ↦ by
    have h0 : Complex.arg (w - ((0 : ℝ) : ℂ)) = A := by simpa using hw_arg
    exact h0 ▸ (strictMono_arg_sub hw_im_pos).monotone (hβ j).1
  have hu_lt_M : ∀ j : Fin m, u j < M := fun j ↦ by
    have h1 : Complex.arg (w - ((1 : ℝ) : ℂ)) = M := by simp [M]
    exact h1 ▸ strictMono_arg_sub hw_im_pos (hβ j).2
  have hu_mem : ∀ j : Fin m, u j ∈ Set.Ioo 0 M :=
    fun j ↦ ⟨lt_of_lt_of_le hA_pos (hu_ge_A j), hu_lt_M j⟩
  have havg : (∑ j : Fin m, ((1 : ℝ) / m) • u j) = A + B := by
    rw [← Finset.smul_sum, show ∑ j : Fin m, u j =
      2 * Real.pi * ((r : ℝ) - m * p) - ((s : ℝ) - m * q) * ϑ by linarith [hphase],
      smul_eq_mul, one_div]
    dsimp only [A, B]; rw [arcA_def, arcB_def]; field_simp; ring
  have hAB_mem : A + B ∈ Set.Ioo 0 M := ⟨by linarith, by
    have := Finset.sum_lt_sum (fun j _ ↦ (hu_lt_M j).le) ⟨⟨0, hm⟩, Finset.mem_univ _, hu_lt_M _⟩
    have : ∑ j : Fin m, u j = (m : ℝ) * (A + B) := by
      rw [← havg, ← Finset.smul_sum, smul_eq_mul]; field_simp
    have : ∑ _j : Fin m, M = (m : ℝ) * M := by simp
    nlinarith⟩
  set g : Fin m → ℂ := fun j ↦ (w - (β j : ℂ)) / ((1 - β j : ℝ) : ℂ)
  have hg_ne0 : ∀ j : Fin m, g j ≠ 0 := fun j h ↦ by
    have him : 0 < (g j).im := by
      simp only [g, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact div_pos hw_im_pos (sub_pos.mpr (hβ j).2)
    rw [h] at him; simp at him
  have hg_arg : ∀ j : Fin m, Complex.arg (g j) = u j := fun j ↦ by
    rw [show g j = ((1 - β j)⁻¹ : ℝ) * (w - (β j : ℂ)) by
        simp only [g, div_eq_mul_inv, mul_comm]; push_cast; rfl,
      Complex.arg_real_mul _ (inv_pos.mpr (sub_pos.mpr (hβ j).2))]
  have hg_log : ∀ j : Fin m, convexLogFactor M (u j) = Real.log ‖g j‖ := fun j ↦ by
    have hcos : ‖g j‖ * Real.cos (u j) = (g j).re := hg_arg j ▸ Complex.norm_mul_cos_arg (g j)
    have hsin : ‖g j‖ * Real.sin (u j) = (g j).im := hg_arg j ▸ Complex.norm_mul_sin_arg (g j)
    have h1β : 1 - β j ≠ 0 := (sub_pos.mpr (hβ j).2).ne'
    have hw_im0 : w.im ≠ 0 := hw_im_pos.ne'
    have hline : ‖g j‖ * (Real.sin (M - u j) / Real.sin M) = 1 := by
      rw [← lineFactor_eq_sin_sub_div_sin hM_mem, ← hc_eq, lineFactor_def, mul_add,
        ← mul_assoc, mul_comm ‖g j‖ c, mul_assoc, hcos, hsin]
      simp only [g, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, c]
      field_simp [hw_im0, h1β]; ring
    have hD : 0 < Real.sin (M - u j) / Real.sin M :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hu_mem j).2)
        (by linarith [(hu_mem j).1, hM_lt_pi])) (Real.sin_pos_of_pos_of_lt_pi hM_pos hM_lt_pi)
    have hlog := congrArg Real.log hline
    rw [Real.log_mul (norm_pos_iff.mpr (hg_ne0 j)).ne' hD.ne', Real.log_one] at hlog
    rw [convexLogFactor_def]; linarith
  have hprod_norm : ρ ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * ∏ j : Fin m, ‖g j‖ = 1 := by
    have hnorm := congrArg (‖·‖) hprod
    have hωn : ‖ω‖ = ρ := by
      rw [hω, norm_mul, Complex.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_mul, norm_zpow, hωn, norm_prod, norm_prod,
      Finset.prod_congr rfl fun j _ ↦ Complex.norm_of_nonneg (sub_nonneg.mpr (hβ j).2.le)]
      at hnorm
    have hden_pos : 0 < ∏ j : Fin m, (1 - β j) := Finset.prod_pos fun j _ ↦ sub_pos.mpr (hβ j).2
    have hpg : ∏ j : Fin m, ‖g j‖ =
        (∏ j : Fin m, ‖w - (β j : ℂ)‖) / ∏ j : Fin m, (1 - β j) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        simp only [g, norm_div, Complex.norm_of_nonneg (sub_nonneg.mpr (hβ j).2.le)]
    rw [hpg, ← mul_div_assoc, div_eq_one_iff_eq hden_pos.ne']; exact hnorm
  have hsum_F : ∑ j : Fin m, ((1 : ℝ) / m) • convexLogFactor M (u j) =
      -((((s : ℝ) - (m : ℝ) * (q : ℝ)) / m) * Real.log ρ) := by
    have hlp := congrArg Real.log hprod_norm
    rw [Real.log_mul (zpow_pos hρ0 _).ne'
        (Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hg_ne0 j)).ne',
      Real.log_zpow, Real.log_prod fun j _ ↦ (norm_pos_iff.mpr (hg_ne0 j)).ne', Real.log_one,
      show (((s : ℤ) - (m : ℤ) * (q : ℤ) : ℤ) : ℝ) = (s : ℝ) - (m : ℝ) * q by
        push_cast; ring] at hlp
    rw [← Finset.smul_sum, Finset.sum_congr rfl fun j _ ↦ hg_log j, smul_eq_mul]
    have : ∑ j : Fin m, Real.log ‖g j‖ = -((s : ℝ) - (m : ℝ) * q) * Real.log ρ := by linarith
    rw [this]; field_simp
  have hF_conv := strictConvexOn_convexLogFactor hM_mem
  have hw_pos : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) < 1 / m := fun _ _ ↦ by positivity
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin m)), (1 : ℝ) / m = 1 := by simp [hmR.ne']
  have hjensen := hF_conv.convexOn.map_sum_le (fun j hj ↦ (hw_pos j hj).le) hw_sum
    (fun j _ ↦ hu_mem j)
  rw [havg, hsum_F] at hjensen
  have hDAB : Real.sin (M - (A + B)) / Real.sin M =
      (Real.sin (A + B) - ρ ^ q * Real.sin B) / (ρ ^ q * Real.sin A) := by
    rw [← lineFactor_eq_sin_sub_div_sin hM_mem, ← hc_eq, lineFactor_def]
    dsimp only [c]; rw [hw_re, hw_im]
    have hsinB : Real.sin B = Real.sin (A + B) * Real.cos A - Real.cos (A + B) * Real.sin A := by
      nth_rw 1 [show B = (A + B) - A by ring, Real.sin_sub]
    rw [hsinB]; have := (mul_pos hρq_pos hsA_pos).ne'; field_simp; ring
  have hD_pos : 0 < Real.sin (M - (A + B)) / Real.sin M :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hAB_mem.2)
      (by linarith [hAB_mem.1, hM_lt_pi])) (Real.sin_pos_of_pos_of_lt_pi hM_pos hM_lt_pi)
  have hrpow_pos : 0 < ρ ^ (((s : ℝ) - (m : ℝ) * (q : ℝ)) / m) := Real.rpow_pos_of_pos hρ0 _
  have hrpow_mul : ρ ^ (((s : ℝ) - (m : ℝ) * (q : ℝ)) / m) * (ρ ^ q * Real.sin A) =
      ρ ^ ((s : ℝ) / m) * Real.sin A := by
    rw [← mul_assoc, ← Real.rpow_natCast ρ q, ← Real.rpow_add hρ0,
      show ((s : ℝ) - (m : ℝ) * (q : ℝ)) / m + (q : ℝ) = (s : ℝ) / m by field_simp; ring]
  have hle_out : radialEqLHS q s m A B ρ ≤ Real.sin (A + B) := by
    have hlog := (Real.log_le_log_iff hrpow_pos hD_pos).mp (by
      rw [Real.log_rpow hρ0]; rw [convexLogFactor_def] at hjensen; linarith)
    rw [hDAB, le_div_iff₀ (mul_pos hρq_pos hsA_pos), hrpow_mul] at hlog
    rw [radialEqLHS_def]; linarith
  refine ⟨hle_out, ?_, (le_candidateRoot_iff hq hs_pos hm hA_pos hB_pos hAB hρ0.le).mpr hle_out⟩
  have heq_conv : radialEqLHS q s m A B ρ = Real.sin (A + B) ↔
      convexLogFactor M (A + B) = ∑ j : Fin m, ((1 : ℝ) / m) • convexLogFactor M (u j) := by
    have hlog_eq : Real.log (ρ ^ (((s : ℝ) - (m : ℝ) * (q : ℝ)) / m)) =
        Real.log (Real.sin (M - (A + B)) / Real.sin M) ↔
        radialEqLHS q s m A B ρ = Real.sin (A + B) := by
      rw [Real.log_injOn_pos.eq_iff hrpow_pos hD_pos, hDAB,
        eq_div_iff (mul_pos hρq_pos hsA_pos).ne', hrpow_mul, radialEqLHS_def]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [← hlog_eq, hsum_F, convexLogFactor_def, Real.log_rpow hρ0]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq_conv, ← havg, hF_conv.map_sum_eq_iff_of_pos hw_pos hw_sum (fun j _ ↦ hu_mem j)]
  exact ⟨fun h j k ↦
      (strictMono_arg_sub hw_im_pos).injective (h (Finset.mem_univ j) (Finset.mem_univ k)),
    fun h j _ k _ ↦ congrArg (fun x : ℝ ↦ Complex.arg (w - (x : ℂ))) (h j k)⟩

end Papers.arxiv_2609_26058
