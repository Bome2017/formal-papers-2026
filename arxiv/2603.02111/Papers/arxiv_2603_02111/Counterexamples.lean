module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Horizontal Kakeya maximal operators in finite Heisenberg groups: Exact
   exponents and applications", arXiv:2603.02111, https://arxiv.org/abs/2603.02111. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2603_02111.PlanarReduction
public import Papers.arxiv_2603_02111.RefinedExponent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Counterexamples for Generalized Hypotheses

Formal boundary examples on genuine carriers illustrating sharp hypotheses in Pham, Pinamonti,
Tran, and Xue (`arXiv:2603.02111v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `erratum_goodremark_counterexample`: over `ZMod 3`, `η = 2` is a nonzero non-square, yet
  `quadSurface 2` (`t = x^2 + η y^2`) contains the horizontal line `{(s, s, 0) | s : ZMod 3}`
  and hence `2 < horizKakeyaMaximal 1_{E_ϕ} [(1, 1)]` (showing the `x^2 + η y^2` sign
  convention requires `¬ IsSquare (-η)` rather than `¬ IsSquare η`, whereas Remark 2.4 in
  `Submitted_version.tex` uses `x^2 - η y^2`).
* `erratum_planar_sqrt2_counterexample`: over `ZMod 2` at `u = 1`, both the planar Dirac delta
  on `Fin 2 → ZMod 2` and the Heisenberg Dirac delta on `SymplecticHeisenberg (ZMod 2) 1` have
  `ℓ¹` maximal norm `3 > 2 * Real.sqrt 2` (showing Theorems 3.2 and 3.3 require `2 ^ (u⁻¹).toReal`
  for general finite fields or `3 ≤ q ∨ 2 ≤ u` for `Real.sqrt 2`).
* `erratum_Nm_refined_u_top_counterexample`: for any finite field `F`, taking `Ω = Finset.univ`,
  `E = Finset.univ`, `m = Fintype.card F`, and `v = 1`, all hypotheses of Theorem 1.8 hold,
  `refinedKakeyaExp ⊤ 1 = 3`, and the exponentiated right-hand side diverges to `+∞` as `u → ∞`
  while `E.card` remains fixed at `Fintype.card F ^ 3` (showing why `1 ≤ u < ∞` is required).
* `erratum_Nm_refined_empty_v_top_counterexample`: for any finite field `F`, taking `Ω = ∅`,
  `E = ∅`, `m = 1`, and `v = ∞`, all hypotheses hold vacuously, yet under `|Ω|^{1/∞} = 1` both
  the unexponentiated bound and the exponentiated bound fail for every `1 ≤ u < ∞` (showing why
  `Ω.Nonempty ∨ v ≠ ∞` is required).

## Source correspondence

* `Submitted_version.tex` (`arXiv:2603.02111v2`): Remark 2.4, Theorems 3.2 and 3.3, and
  Theorem 1.8.
-/

public section

namespace Papers.arxiv_2603_02111

open MeasureTheory
open scoped ENNReal Papers.arxiv_2603_02111

universe u_f

private lemma one_add_mul_le_pow_self {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    1 + (n : ℝ) * d ≤ (1 + d) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    calc 1 + ((n : ℝ) + 1) * d
        ≤ (1 + (n : ℝ) * d) * (1 + d) := by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_nonneg hn (mul_nonneg hd hd)]
      _ ≤ (1 + d) ^ n * (1 + d) := mul_le_mul_of_nonneg_right ih (by linarith)

private lemma refinedKakeyaExp_of_two_le_one {u : ℝ≥0∞} (hu : 2 ≤ u) :
    refinedKakeyaExp.{u_f} u 1 = 3 - 3 * (u⁻¹).toReal := by
  rw [thm_exact_rd.{u_f} (one_le_two.trans hu) le_rfl]
  have h1 : ((1 : ℝ≥0∞)⁻¹).toReal = 1 := by simp
  have hu0 : 0 ≤ (u⁻¹).toReal := ENNReal.toReal_nonneg
  have hu_half : (u⁻¹).toReal ≤ 1 / 2 := by
    have hle : u⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_strictAnti.antitone hu
    have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by rw [ENNReal.toReal_inv]; norm_num
    exact h2 ▸ ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr two_ne_zero) hle
  rw [h1, show (1 : ℝ) + 2 * 1 - 3 * (u⁻¹).toReal = 3 - 3 * (u⁻¹).toReal by ring]
  have hmax3 : max (2 * (1 : ℝ) - (u⁻¹).toReal) (3 - 3 * (u⁻¹).toReal) =
      3 - 3 * (u⁻¹).toReal := max_eq_right (by linarith)
  have hmax2 : max (1 - (u⁻¹).toReal) (3 - 3 * (u⁻¹).toReal) = 3 - 3 * (u⁻¹).toReal :=
    max_eq_right (by linarith)
  have hmax1 : max (1 : ℝ) (3 - 3 * (u⁻¹).toReal) = 3 - 3 * (u⁻¹).toReal :=
    max_eq_right (by linarith)
  rw [hmax3, hmax2, hmax1]

/-- Counterexample showing that `\label{goodremark}` fails under the hypothesis `¬ IsSquare η`
alone: over `ZMod 3`, `η = 2` is a nonzero non-square, yet `-η = 1` is a square and
`horizKakeyaMaximal 1_{E_ϕ} [(1, 1)] = 3 > 2`. -/
theorem erratum_goodremark_counterexample :
    (2 : ZMod 3) ≠ 0 ∧ ¬ IsSquare (2 : ZMod 3) ∧
      ∃ d : HorizDir (ZMod 3) 1, (2 : ℝ) < horizKakeyaMaximal
        (fun p : SymplecticHeisenberg (ZMod 3) 1 ↦
          if p ∈ quadSurface (2 : ZMod 3) then (1 : ℂ) else 0) d := by
  classical
  let F_fun : SymplecticHeisenberg (ZMod 3) 1 → ℂ := fun p ↦
    if p ∈ quadSurface (2 : ZMod 3) then 1 else 0
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    fin_cases r <;> revert hr <;> decide
  · let v : (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) := (fun _ ↦ 1, fun _ ↦ 1)
    have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0)
    let d : HorizDir (ZMod 3) 1 := Projectivization.mk (ZMod 3) v hv
    refine ⟨d, ?_⟩
    have hmem : ∀ z ∈ horizLineOfDir (1 : SymplecticHeisenberg (ZMod 3) 1) d,
        z ∈ quadSurface (2 : ZMod 3) := by
      intro z hz
      dsimp only [d] at hz
      rw [horizLineOfDir_mk 1 v hv, mem_horizLine_iff] at hz
      obtain ⟨s, rfl⟩ := hz
      rw [mem_quadSurface_iff]
      simp only [SymplecticHeisenberg.mul_t, SymplecticHeisenberg.one_t,
        SymplecticHeisenberg.mul_x, SymplecticHeisenberg.one_x,
        SymplecticHeisenberg.mul_y, SymplecticHeisenberg.one_y,
        zero_add, add_zero, zero_dotProduct,
        sub_self, Pi.smul_apply, smul_eq_mul, mul_one, v]
      have h3 : (3 : ZMod 3) = 0 := by decide
      calc (0 : ZMod 3) = 3 * s ^ 2 := by rw [h3, zero_mul]
        _ = s ^ 2 + 2 * s ^ 2 := by ring
    have hsum : ∑ z ∈ horizLineOfDir (1 : SymplecticHeisenberg (ZMod 3) 1) d, ‖F_fun z‖ = 3 := by
      calc ∑ z ∈ horizLineOfDir (1 : SymplecticHeisenberg (ZMod 3) 1) d, ‖F_fun z‖
          = ∑ _z ∈ horizLineOfDir (1 : SymplecticHeisenberg (ZMod 3) 1) d, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            dsimp only [F_fun]
            split_ifs with hq
            · exact norm_one
            · exact absurd (hmem z hz) hq
        _ = (Fintype.card (ZMod 3) : ℝ) := by
            rw [Finset.sum_const, card_horizLineOfDir, nsmul_eq_mul, mul_one]
        _ = 3 := by simp [ZMod.card]
    have hle := sum_horizLineOfDir_le_horizKakeyaMaximal F_fun 1 d
    rw [hsum] at hle
    linarith

/-- Counterexample showing that the constant `Real.sqrt 2` fails in `\label{thm:planar-all-u}`
and `\label{thm:diag}` at `q = 2, u = 1`: for the point masses `δ₀` on `Fin 2 → ZMod 2` and `δ₁`
on `SymplecticHeisenberg (ZMod 2) 1`, both `ℓ¹` maximal norms equal `3 > 2 * Real.sqrt 2`. -/
theorem erratum_planar_sqrt2_counterexample :
    (∀ z : Fin 2 → ZMod 2, 0 ≤ if z = 0 then (1 : ℝ) else 0) ∧
      finiteLpNorm 1 (fun z : Fin 2 → ZMod 2 ↦ if z = 0 then (1 : ℝ) else 0) = 1 ∧
      finiteLpNorm 1
        (FiniteFieldIncidence.kakeyaMaximal
          (fun z : Fin 2 → ZMod 2 ↦ if z = 0 then (1 : ℝ) else 0)) = 3 ∧
      Real.sqrt 2 * (Fintype.card (ZMod 2) : ℝ) ^ planarTau 1 *
          finiteLpNorm 1 (fun z : Fin 2 → ZMod 2 ↦ if z = 0 then (1 : ℝ) else 0) <
        finiteLpNorm 1
          (FiniteFieldIncidence.kakeyaMaximal
            (fun z : Fin 2 → ZMod 2 ↦ if z = 0 then (1 : ℝ) else 0)) ∧
      finiteLpNorm 1
        (fun p : SymplecticHeisenberg (ZMod 2) 1 ↦ if p = 1 then (1 : ℂ) else 0) = 1 ∧
      finiteLpNorm 1
        (horizKakeyaMaximal
          (fun p : SymplecticHeisenberg (ZMod 2) 1 ↦ if p = 1 then (1 : ℂ) else 0)) = 3 ∧
      Real.sqrt 2 * (Fintype.card (ZMod 2) : ℝ) ^ planarTau 1 *
          finiteLpNorm 1
            (fun p : SymplecticHeisenberg (ZMod 2) 1 ↦ if p = 1 then (1 : ℂ) else 0) <
        finiteLpNorm 1
          (horizKakeyaMaximal
            (fun p : SymplecticHeisenberg (ZMod 2) 1 ↦ if p = 1 then (1 : ℂ) else 0)) := by
  classical
  let G : (Fin 2 → ZMod 2) → ℝ := fun z ↦ if z = 0 then 1 else 0
  let F_fun : SymplecticHeisenberg (ZMod 2) 1 → ℂ := fun p ↦ if p = 1 then 1 else 0
  have hG_nonneg : ∀ z, 0 ≤ G z := fun z ↦ by dsimp only [G]; split_ifs <;> norm_num
  have hG_norm : finiteLpNorm 1 G = 1 := by
    rw [finiteLpNorm_one, Finset.sum_eq_single (0 : Fin 2 → ZMod 2)]
    · simp [G]
    · intro z _ hz; simp [G, hz]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hMG_norm : finiteLpNorm 1 (FiniteFieldIncidence.kakeyaMaximal G) = 3 := by
    rw [finiteLpNorm_one]
    have hpt : ∀ ω : Projectivization (ZMod 2) (Fin 2 → ZMod 2),
        ‖FiniteFieldIncidence.kakeyaMaximal G ω‖ = 1 := fun ω ↦ by
      rw [FiniteFieldIncidence.kakeyaMaximal_delta_zero ω, norm_one]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_projFin2, ZMod.card,
      nsmul_eq_mul, mul_one]
    norm_num
  have hF_sum : ∑ z : SymplecticHeisenberg (ZMod 2) 1, ‖F_fun z‖ = 1 := by
    rw [Finset.sum_eq_single (1 : SymplecticHeisenberg (ZMod 2) 1)]
    · dsimp only [F_fun]; simp
    · intro z _ hz
      dsimp only [F_fun]
      split_ifs with h1
      · exact absurd h1 hz
      · exact norm_zero
    · intro h; exact absurd (Finset.mem_univ 1) h
  have hF_norm : finiteLpNorm 1 F_fun = 1 := by
    rw [finiteLpNorm_one, hF_sum]
  have hMF_eq : ∀ d : HorizDir (ZMod 2) 1, horizKakeyaMaximal F_fun d = 1 := fun d ↦ by
    refine le_antisymm ((horizKakeyaMaximal_le_sum F_fun d).trans_eq hF_sum) ?_
    have h1 : (1 : ℝ) = ‖F_fun 1‖ := by dsimp only [F_fun]; simp
    exact h1.trans_le ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (mem_horizLineOfDir_self 1 d)).trans (sum_horizLineOfDir_le_horizKakeyaMaximal F_fun 1 d))
  have hMF_norm : finiteLpNorm 1 (horizKakeyaMaximal F_fun) = 3 := by
    rw [finiteLpNorm_one]
    have hpt : ∀ d : HorizDir (ZMod 2) 1, ‖horizKakeyaMaximal F_fun d‖ = 1 := fun d ↦ by
      rw [hMF_eq d, norm_one]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_horizDir_one, ZMod.card,
      nsmul_eq_mul, mul_one]
    norm_num
  have h2sqrt2_lt_3 : Real.sqrt 2 * (Fintype.card (ZMod 2) : ℝ) ^ planarTau 1 * 1 < 3 := by
    rw [ZMod.card 2, planarTau_of_le_two one_le_two, inv_one, ENNReal.toReal_one,
      Real.rpow_one, mul_one]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    norm_num
  refine ⟨hG_nonneg, hG_norm, hMG_norm, ?_, hF_norm, hMF_norm, ?_⟩
  · rw [hG_norm, hMG_norm]; exact h2sqrt2_lt_3
  · rw [hF_norm, hMF_norm]; exact h2sqrt2_lt_3

/-- Counterexample showing that `\eqref{eq:Nm-uv-lower}` in `\label{thm:Nm-refined}` requires
`u < ∞`: for any finite field `F`, taking `Ω = Finset.univ`, `E = Finset.univ`,
`m = Fintype.card F`, and `v = 1`, all hypotheses hold, `refinedKakeyaExp ⊤ 1 = 3`, and the
exponentiated right-hand side diverges to `+∞` as `u → ∞` (both with `refinedKakeyaExp ⊤ 1` and
with `refinedKakeyaExp u 1`) while `E.card` stays fixed at `Fintype.card F ^ 3`. -/
theorem erratum_Nm_refined_u_top_counterexample (F : Type u_f) [Field F] [Fintype F]
    [DecidableEq F] :
    1 ≤ Fintype.card F ∧ Fintype.card F ≤ Fintype.card F ∧
      (∀ ω ∈ (Finset.univ : Finset (RefinedDirection F 1)),
        ∃ L : HorizLine F 1, refinedDir L = ω ∧
          Fintype.card F ≤ ((Finset.univ : Finset (SymplecticHeisenberg F 1)) ∩ L.1).card) ∧
      refinedKakeyaExp.{u_f} ⊤ 1 = 3 ∧
      (Fintype.card F : ℝ) * ((Finset.univ : Finset (RefinedDirection F 1)).card : ℝ) ^
          ((1 : ℝ≥0∞)⁻¹).toReal *
          (Fintype.card F : ℝ) ^ (-refinedKakeyaExp.{u_f} ⊤ 1) =
        1 + (Fintype.card F : ℝ)⁻¹ ∧
      (∀ c : ℝ, 0 < c → ∃ u : ℝ≥0∞, 1 ≤ u ∧ u ≠ ∞ ∧
        ((Finset.univ : Finset (SymplecticHeisenberg F 1)).card : ℝ) <
          c * ((Fintype.card F : ℝ) *
            ((Finset.univ : Finset (RefinedDirection F 1)).card : ℝ) ^
              ((1 : ℝ≥0∞)⁻¹).toReal *
            (Fintype.card F : ℝ) ^ (-refinedKakeyaExp.{u_f} ⊤ 1)) ^ u.toReal) ∧
      (∀ c : ℝ, 0 < c → ∃ u : ℝ≥0∞, 2 ≤ u ∧ u ≠ ∞ ∧
        ((Finset.univ : Finset (SymplecticHeisenberg F 1)).card : ℝ) <
          c * ((Fintype.card F : ℝ) *
            ((Finset.univ : Finset (RefinedDirection F 1)).card : ℝ) ^
              ((1 : ℝ≥0∞)⁻¹).toReal *
            (Fintype.card F : ℝ) ^ (-refinedKakeyaExp.{u_f} u 1)) ^ u.toReal) := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hA_top : refinedKakeyaExp.{u_f} ⊤ 1 = 3 := by
    simpa using refinedKakeyaExp_of_two_le_one.{u_f} (u := ⊤) le_top
  have hE_card : ((Finset.univ : Finset (SymplecticHeisenberg F 1)).card : ℝ) = q ^ 3 := by
    rw [Finset.card_univ, SymplecticHeisenberg.card_one, Nat.cast_pow]
  have hΩ_card : ((Finset.univ : Finset (RefinedDirection F 1)).card : ℝ) = q ^ 2 + q := by
    rw [Finset.card_univ, card_refinedDirection_one, Nat.cast_add, Nat.cast_pow]
  have hbase_top : (Fintype.card F : ℝ) *
      ((Finset.univ : Finset (RefinedDirection F 1)).card : ℝ) ^ ((1 : ℝ≥0∞)⁻¹).toReal *
      (Fintype.card F : ℝ) ^ (-refinedKakeyaExp.{u_f} ⊤ 1) = 1 + q⁻¹ := by
    rw [hΩ_card, hA_top, inv_one, ENNReal.toReal_one, Real.rpow_one,
      Real.rpow_neg hq_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change q * (q ^ 2 + q) * (q ^ 3)⁻¹ = 1 + q⁻¹
    field_simp
  have hpow_unbounded : ∀ B : ℝ, ∃ n : ℕ, 2 ≤ n ∧ B < (1 + q⁻¹) ^ n := by
    intro B
    obtain ⟨n, hn⟩ := exists_nat_gt (max (B * q) 2)
    have hn2 : 2 ≤ n := by
      have h2 : (2 : ℝ) < (n : ℝ) := (le_max_right (B * q) 2).trans_lt hn
      exact_mod_cast h2.le
    have hBq : B * q < (n : ℝ) := (le_max_left (B * q) 2).trans_lt hn
    have hdiv : B < (n : ℝ) * q⁻¹ := by
      have := mul_lt_mul_of_pos_right hBq (inv_pos.mpr hq_pos)
      simpa [mul_assoc, mul_inv_cancel₀ hq_ne] using this
    have hbern := one_add_mul_le_pow_self (inv_nonneg.mpr hq_pos.le) n
    exact ⟨n, hn2, hdiv.trans_le ((lt_one_add _).le.trans (by linarith))⟩
  refine ⟨Fintype.card_pos, le_rfl, ?_, hA_top, hbase_top, ?_, ?_⟩
  · intro ω _
    obtain ⟨L, hL⟩ := exists_horizLine_refinedDir ω
    refine ⟨L, hL, ?_⟩
    rw [Finset.univ_inter, card_horizLine_val]
  · intro c hc
    obtain ⟨n, hn2, hpow⟩ := hpow_unbounded (q ^ 3 / c)
    have hn1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
      have : 1 ≤ n := le_trans (by decide) hn2
      exact_mod_cast this
    refine ⟨(n : ℝ≥0∞), hn1, ENNReal.natCast_ne_top n, ?_⟩
    rw [hE_card, hbase_top, ENNReal.toReal_natCast, Real.rpow_natCast]
    have hlt := mul_lt_mul_of_pos_left hpow hc
    rwa [mul_div_cancel₀ _ hc.ne'] at hlt
  · intro c hc
    obtain ⟨n, hn2, hpow⟩ := hpow_unbounded (1 / c)
    have hu2 : (2 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hn2
    refine ⟨(n : ℝ≥0∞), hu2, ENNReal.natCast_ne_top n, ?_⟩
    rw [hE_card, refinedKakeyaExp_of_two_le_one.{u_f} hu2, hΩ_card, inv_one,
      ENNReal.toReal_one, Real.rpow_one, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    have hbase_eq : q * (q ^ 2 + q) * q ^ (-(3 - 3 * (n : ℝ)⁻¹)) =
        (1 + q⁻¹) * q ^ (3 * (n : ℝ)⁻¹) := by
      rw [show -(3 - 3 * (n : ℝ)⁻¹) = (-3 : ℝ) + 3 * (n : ℝ)⁻¹ by ring,
        Real.rpow_add hq_pos, Real.rpow_neg hq_pos.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hqinv : q * (q ^ 2 + q) * (q ^ 3)⁻¹ = 1 + q⁻¹ := by
        field_simp
      rw [← mul_assoc, hqinv]
    change q ^ 3 < c * (q * (q ^ 2 + q) * q ^ (-(3 - 3 * (n : ℝ)⁻¹))) ^ (n : ℝ)
    rw [hbase_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le,
      show 3 * (n : ℝ)⁻¹ * (n : ℝ) = (3 : ℝ) by field_simp,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    have h1c : 1 < c * (1 + q⁻¹) ^ n := by
      have := mul_lt_mul_of_pos_left hpow hc
      rwa [mul_one_div_cancel hc.ne'] at this
    calc q ^ 3 = 1 * q ^ 3 := (one_mul _).symm
      _ < (c * (1 + q⁻¹) ^ n) * q ^ 3 := mul_lt_mul_of_pos_right h1c (pow_pos hq_pos 3)
      _ = c * ((1 + q⁻¹) ^ n * q ^ 3) := by ring

/-- Counterexample showing that both the unexponentiated inequality (`Section 10`) and
`\eqref{eq:Nm-uv-lower}` in `\label{thm:Nm-refined}` fail when `Ω = ∅`, `E = ∅`, `m = 1`, and
`v = ∞` under the convention `|∅|^{1/∞} = 1` (`Final-Kakeya__2_.tex` line 2766): for any
finite field `F` and any `1 ≤ u < ∞`, all hypotheses hold vacuously yet the unexponentiated
right-hand side is `0 < 1` and `E.card = 0` is strictly less than the positive right-hand side
of `\eqref{eq:Nm-uv-lower}`. -/
theorem erratum_Nm_refined_empty_v_top_counterexample (F : Type u_f) [Field F] [Fintype F]
    [DecidableEq F] :
    1 ≤ 1 ∧ 1 ≤ Fintype.card F ∧
      (∀ ω ∈ (∅ : Finset (RefinedDirection F 1)),
        ∃ L : HorizLine F 1, refinedDir L = ω ∧
          1 ≤ ((∅ : Finset (SymplecticHeisenberg F 1)) ∩ L.1).card) ∧
      (∀ {u : ℝ≥0∞}, 1 ≤ u → u ≠ ∞ → ∀ C : ℝ,
        C * (Fintype.card F : ℝ) ^ refinedKakeyaExp.{u_f} u ∞ *
            ((∅ : Finset (SymplecticHeisenberg F 1)).card : ℝ) ^ (u⁻¹).toReal <
          (1 : ℝ) *
            ((∅ : Finset (RefinedDirection F 1)).card : ℝ) ^ ((∞ : ℝ≥0∞)⁻¹).toReal) ∧
      (∀ {u : ℝ≥0∞}, 1 ≤ u → u ≠ ∞ → ∀ c : ℝ, 0 < c →
        ((∅ : Finset (SymplecticHeisenberg F 1)).card : ℝ) <
          c * (1 : ℝ) ^ u.toReal *
            ((∅ : Finset (RefinedDirection F 1)).card : ℝ) ^
              (u.toReal * ((∞ : ℝ≥0∞)⁻¹).toReal) *
            (Fintype.card F : ℝ) ^ (-(u.toReal * refinedKakeyaExp.{u_f} u ∞))) := by
  refine ⟨le_rfl, Fintype.card_pos, fun ω hω ↦ absurd hω (Finset.notMem_empty ω), ?_, ?_⟩
  · intro u hu hu_top C
    have hu_inv_pos : 0 < u.toReal⁻¹ :=
      inv_pos.mpr (ENNReal.toReal_pos (zero_lt_one.trans_le hu).ne' hu_top)
    simp [Real.zero_rpow hu_inv_pos.ne']
  · intro u _ _ c hc
    have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [Finset.card_empty, Nat.cast_zero, Real.one_rpow, mul_one, ENNReal.inv_top,
      ENNReal.toReal_zero, mul_zero, Real.rpow_zero]
    exact mul_pos hc (Real.rpow_pos_of_pos hq_pos _)

end Papers.arxiv_2603_02111
