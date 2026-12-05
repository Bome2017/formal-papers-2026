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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumberTheory.Farey.Mediant
public import PaperLib.NumberTheory.Farey.Neighbors
public import Papers.arxiv_2609_26058.Defs

import Papers.arxiv_2609_26058.PolygonCriterion
import Papers.arxiv_2609_26058.ReturnArithmetic
import Papers.arxiv_2609_26058.ModulusBound
import Papers.arxiv_2609_26058.BranchMonotonicity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Farey Refinement, Order Monotonicity, and Low Orders

Formalization of Section 6 ("Farey refinement and completion") from *A proof of the Karpelevič
theorem via invariant polygons* (`arXiv:2609.26058`):

* **Factor-addition comparison (`lem:add-factor`)**: `add_factor_strict_lt`.
* **Sector difference lemma (`thm:sector-difference`, `eq:sector-difference`)**:
  `sector_difference_eq` and `sector_difference_pos`.
* **Mediant refinement (`lem:positive-mediant`, `eq:old-mediant-scalar`,
  `eq:mediant-differences`)**: `candidateModulus_positive_mediant`.
* **Monotonicity in the order (`thm:order-monotonicity`)**: `eq_mediant_of_between_fareyPos`,
  `candidateModulus_mono_order`, and `candidateModulus_le_of_le`.
* **Low orders (`prop:low-orders`, `eq:order-three`)**: `karpelevicSet_one`, `karpelevicSet_two`,
  `karpelevicSet_three`, `radialMax_three_eq`, `tendsto_radialMax_three_pi`, and
  `radialMax_three_le_candidateModulus_four`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

public section

open scoped ComplexConjugate Polynomial Topology
open Matrix

namespace Papers.arxiv_2609_26058

/-! ### Factor-Addition Comparison (`lem:add-factor`) -/

/-- **Factor-addition comparison (`lem:add-factor`)**: increasing the product factor count from
`m` to `m + 1` on a fixed Farey interval `(p/q, r/s)` strictly increases the candidate root. -/
theorem add_factor_strict_lt {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1) (hm : 1 ≤ m)
    {y : ℝ} (hy_lo : (p : ℝ) / q < y) (hy_hi : y < (r : ℝ) / s)
    (hAB : arcA q p (2 * Real.pi * y) + arcB m s r (2 * Real.pi * y) < Real.pi) :
    let ϑ := 2 * Real.pi * y
    let A := arcA q p ϑ
    candidateRoot q s m A (arcB m s r ϑ) < candidateRoot q s (m + 1) A (arcB (m + 1) s r ϑ) := by
  have hs : 0 < s := lt_trans hq hqs
  have hpi := Real.two_pi_pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1R : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  set ϑ := 2 * Real.pi * y; set A := arcA q p ϑ
  set Bm := arcB m s r ϑ; set Bm1 := arcB (m + 1) s r ϑ
  have hnumA : 0 < (q : ℝ) * y - (p : ℝ) := by linarith [(div_lt_iff₀ hqR).mp hy_lo]
  have hnumB : 0 < (r : ℝ) - (s : ℝ) * y := by linarith [(lt_div_iff₀ hsR).mp hy_hi]
  have hA : 0 < A := by
    dsimp only [A, ϑ]; rw [arcA_def]; nlinarith [hpi, hnumA]
  have hnumB' : 0 < 2 * Real.pi * (r : ℝ) - (s : ℝ) * ϑ := by
    dsimp only [ϑ]; nlinarith [hpi, hnumB]
  have hBm : 0 < Bm := by dsimp only [Bm]; rw [arcB_def]; exact div_pos hnumB' hmR
  have hBm1 : 0 < Bm1 := by dsimp only [Bm1]; rw [arcB_def]; exact div_pos hnumB' hm1R
  have hBm1_lt : Bm1 < Bm := by
    dsimp only [Bm1, Bm]; rw [arcB_def, arcB_def]
    exact div_lt_div_of_pos_left hnumB' hmR (by push_cast; linarith)
  have hAB1 : A + Bm1 < Real.pi := by linarith
  set ρ := candidateRoot q s m A Bm
  have hρ := candidateRoot_mem_Ioo hq hs hm hA hBm hAB
  set ω : ℂ := (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
  have hω_ne : ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.1.ne') (Complex.exp_ne_zero _)
  have hres := equal_parameters_factor_resolution hq hs hm hA hBm hAB
  dsimp only at hres
  rcases hres with ⟨_, hβ_mem, _, _, harg_β, _, hito_zpow, hphase_m⟩
  set β := branchBeta q A Bm ρ
  let β' : Fin (m + 1) → ℝ := fun j ↦ if j.val < m then β else 0
  have hβ' : ∀ j : Fin (m + 1), β' j ∈ Set.Ico 0 1 := fun j ↦ by
    dsimp only [β']; split_ifs
    · exact ⟨hβ_mem.1.le, hβ_mem.2⟩
    · exact ⟨le_rfl, zero_lt_one⟩
  have hprod_lhs : ∏ j : Fin (m + 1), (ω ^ q - (β' j : ℂ)) = (ω ^ q - (β : ℂ)) ^ m * ω ^ q := by
    have h1 : ∀ j : Fin m, ω ^ q - (β' j.castSucc : ℂ) = ω ^ q - (β : ℂ) := fun j ↦ by
      simp [β', j.isLt]
    rw [Fin.prod_univ_castSucc, Finset.prod_congr rfl fun j _ ↦ h1 j,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp [β']
  have hprod_rhs : ∏ j : Fin (m + 1), ((1 - β' j : ℝ) : ℂ) = ((1 - β : ℝ) : ℂ) ^ m := by
    have h1 : ∀ j : Fin m, ((1 - β' j.castSucc : ℝ) : ℂ) = ((1 - β : ℝ) : ℂ) := fun j ↦ by
      simp [β', j.isLt]
    rw [Fin.prod_univ_castSucc, Finset.prod_congr rfl fun j _ ↦ h1 j,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp [β']
  have hprod' : ω ^ ((s : ℤ) - ((m + 1 : ℕ) : ℤ) * (q : ℤ)) *
      ∏ j : Fin (m + 1), (ω ^ q - (β' j : ℂ)) = ∏ j : Fin (m + 1), ((1 - β' j : ℝ) : ℂ) := by
    rw [hprod_lhs, hprod_rhs, ← hito_zpow]
    calc ω ^ ((s : ℤ) - ((m + 1 : ℕ) : ℤ) * (q : ℤ)) * ((ω ^ q - (β : ℂ)) ^ m * ω ^ q)
        = (ω ^ ((s : ℤ) - ((m + 1 : ℕ) : ℤ) * (q : ℤ)) * ω ^ ((q : ℕ) : ℤ)) *
            (ω ^ q - (β : ℂ)) ^ m := by rw [zpow_natCast]; ring
      _ = ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * (ω ^ q - (β : ℂ)) ^ m := by
            rw [← zpow_add₀ hω_ne]; congr 2; push_cast; ring
  have harg_ωq : Complex.arg (ω ^ q) = A :=
    (omega_pow_q_props (p := p) (q := q) hρ.1 hA (by linarith)).2.2.2.2
  have hsum_arg : ∑ j : Fin (m + 1), Complex.arg (ω ^ q - (β' j : ℂ)) =
      (m : ℝ) * (A + Bm) + A := by
    have h1 : ∀ j : Fin m, Complex.arg (ω ^ q - (β' j.castSucc : ℂ)) = A + Bm := fun j ↦ by
      simp only [β', Fin.val_castSucc, j.isLt, ↓reduceIte]; exact harg_β
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [β', harg_ωq]
  have hphase' : ((s : ℝ) - ((m + 1 : ℕ) : ℝ) * (q : ℝ)) * ϑ +
      ∑ j : Fin (m + 1), Complex.arg (ω ^ q - (β' j : ℂ)) =
      2 * Real.pi * ((r : ℝ) - ((m + 1 : ℕ) : ℝ) * (p : ℝ)) := by
    rw [hsum_arg]; rw [harg_β] at hphase_m
    have hA_def : A = (q : ℝ) * ϑ - 2 * Real.pi * (p : ℝ) := arcA_def q p ϑ
    push_cast; linarith
  have hϑ_div : ϑ / (2 * Real.pi) = y := by dsimp only [ϑ]; field_simp [hpi.ne']
  obtain ⟨hle, heq_iff, _⟩ := modulus_bound_of_product_phase hq hqs (Nat.succ_pos m) hdet
    (by rwa [hϑ_div]) (by rwa [hϑ_div]) hAB1 hρ.1 hρ.2 rfl hβ' hprod' hphase'
  have hne : radialEqLHS q s (m + 1) A Bm1 ρ ≠ Real.sin (A + Bm1) := by
    intro heq
    have hall := heq_iff.mp heq ⟨0, by omega⟩ (Fin.last m)
    have h0 : β' ⟨0, by omega⟩ = β := by simp [β', show 0 < m by omega]
    have hlast : β' (Fin.last m) = 0 := by simp [β']
    linarith [hβ_mem.1]
  have hlt : radialEqLHS q s (m + 1) A Bm1 ρ < Real.sin (A + Bm1) := lt_of_le_of_ne hle hne
  have hroot1 := candidateRoot_mem_Ioo hq hs (Nat.succ_pos m) hA hBm1 hAB1
  rw [← radialEqLHS_candidateRoot hq hs (Nat.succ_pos m) hA hBm1 hAB1] at hlt
  exact (strictMonoOn_radialEqLHS hq hs (Nat.succ_pos m) hA hBm1 hAB1).lt_iff_lt hρ.1.le
    hroot1.1.le |>.mp hlt

/-! ### Sector Difference Lemma (`thm:sector-difference`, `eq:sector-difference`) -/

private lemma add_smul_sub_mem_segment {a b : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    b + t • (a - b) ∈ segment ℝ a b := by
  rw [segment_symm]
  refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
  rw [sub_smul, one_smul, smul_sub]; abel

/-- **Integral representation (`eq:sector-difference`)**: for $f$ complex differentiable on an
open neighborhood of the closed segment $[a, b]$,
$(\bar a - \bar b)(f(a) - f(b)) = |a - b|^2 \int_0^1 f'(b + t(a - b))\,dt$. -/
theorem sector_difference_eq {a b : ℂ} {U : Set ℂ} (hU : IsOpen U) (hsub : segment ℝ a b ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    (conj a - conj b) * (f a - f b) =
      ((‖a - b‖ ^ 2 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, deriv f (b + t • (a - b)) := by
  have hγ_cont : Continuous (fun t : ℝ ↦ b + t • (a - b)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : ContinuousOn (fun t : ℝ ↦ deriv f (b + t • (a - b))) (Set.Icc 0 1) :=
    (hf.deriv hU).continuousOn.comp hγ_cont.continuousOn
      fun t ht ↦ hsub (add_smul_sub_mem_segment ht)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f (deriv f (b + t • (a - b))) (b + t • (a - b)) := fun t ht ↦
    (hf.differentiableAt (hU.mem_nhds (hsub (add_smul_sub_mem_segment ht)))).hasDerivAt
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub hcont hderiv
  simp only [smul_eq_mul, add_sub_cancel] at hftc
  have hnorm_sq : (conj a - conj b) * (a - b) = ((‖a - b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← map_sub, Complex.conj_mul', Complex.ofReal_pow]
  calc (conj a - conj b) * (f a - f b)
      = (conj a - conj b) * ((a - b) * ∫ t in (0 : ℝ)..1, deriv f (b + t • (a - b))) := by
          rw [hftc]
    _ = ((conj a - conj b) * (a - b)) * ∫ t in (0 : ℝ)..1, deriv f (b + t • (a - b)) := by ring
    _ = ((‖a - b‖ ^ 2 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, deriv f (b + t • (a - b)) := by
          rw [hnorm_sq]

/-- **Sector difference lemma (`thm:sector-difference`)**: if $a \ne b$, $f$ is complex
differentiable on an open neighborhood of $[a, b]$, and $\mathrm{Im}(e^{i\chi} f'(z)) > 0$
for all $z \in [a, b]$, then $\mathrm{Im}(e^{i\chi}(\bar a - \bar b)(f(a) - f(b))) > 0$. -/
theorem sector_difference_pos {a b : ℂ} (hab : a ≠ b) {U : Set ℂ} (hU : IsOpen U)
    (hsub : segment ℝ a b ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {χ : ℝ}
    (hpos : ∀ z ∈ segment ℝ a b, 0 < (Complex.exp ((χ : ℂ) * Complex.I) * deriv f z).im) :
    0 < (Complex.exp ((χ : ℂ) * Complex.I) * ((conj a - conj b) * (f a - f b))).im := by
  have hγ_cont : Continuous (fun t : ℝ ↦ b + t • (a - b)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_d : ContinuousOn (fun t : ℝ ↦ deriv f (b + t • (a - b))) (Set.Icc 0 1) :=
    (hf.deriv hU).continuousOn.comp hγ_cont.continuousOn
      fun t ht ↦ hsub (add_smul_sub_mem_segment ht)
  have hcont_rot : ContinuousOn
      (fun t : ℝ ↦ Complex.exp ((χ : ℂ) * Complex.I) * deriv f (b + t • (a - b))) (Set.Icc 0 1) :=
    continuousOn_const.mul hcont_d
  have hint_rot : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp ((χ : ℂ) * Complex.I) * deriv f (b + t • (a - b)))
      MeasureTheory.volume 0 1 := hcont_rot.intervalIntegrable_of_Icc zero_le_one
  have him_eq :
      (Complex.exp ((χ : ℂ) * Complex.I) * ((conj a - conj b) * (f a - f b))).im =
        ‖a - b‖ ^ 2 * ∫ t in (0 : ℝ)..1,
          (Complex.exp ((χ : ℂ) * Complex.I) * deriv f (b + t • (a - b))).im := by
    rw [sector_difference_eq hU hsub hf, mul_left_comm, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, ← intervalIntegral.integral_const_mul]
    congr 1; exact (Complex.imCLM.intervalIntegral_comp_comm hint_rot).symm
  rw [him_eq]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)))
    (intervalIntegral.integral_pos zero_lt_one (Complex.continuous_im.comp_continuousOn hcont_rot)
      (fun t ht ↦ (hpos _ (add_smul_sub_mem_segment ⟨ht.1.le, ht.2⟩)).le)
      ⟨0, ⟨le_rfl, zero_le_one⟩, hpos _ (add_smul_sub_mem_segment ⟨le_rfl, zero_le_one⟩)⟩)

/-! ### Positive Mediant Comparison (`lem:positive-mediant`) -/

private lemma arg_mem_Icc_of_segment_pos_exp {r₁ r₂ α : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hα0 : 0 < α) (hαpi : α < Real.pi)
    {z : ℂ} (hz : z ∈ segment ℝ (r₁ : ℂ) ((r₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) :
    z ≠ 0 ∧ z.arg ∈ Set.Icc 0 α := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  set w : ℂ := s • (r₁ : ℂ) + t • ((r₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
  have hsα := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hw_re : w.re = s * r₁ + t * r₂ * Real.cos α := by
    simp only [w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]; ring
  have hw_im : w.im = t * r₂ * Real.sin α := by
    simp only [w, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]; ring
  have hw_ne : w ≠ 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · intro h0; have hre0 : w.re = 0 := by rw [h0]; rfl
      rw [hw_re, zero_mul, zero_mul, add_zero] at hre0; nlinarith
    · intro h0; have him0 : w.im = 0 := by rw [h0]; rfl
      rw [hw_im] at him0; linarith [show 0 < t * r₂ * Real.sin α by positivity]
  have harg_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr (by rw [hw_im]; positivity)
  have harg_lt_pi : w.arg < Real.pi := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [Complex.arg_eq_zero_iff.mpr ⟨by rw [hw_re]; nlinarith, by rw [hw_im]; simp⟩]
      exact Real.pi_pos
    · exact Complex.arg_lt_pi_iff.mpr (Or.inr (by rw [hw_im]; positivity : w.im ≠ 0))
  have hsin_le : Real.sin (w.arg - α) ≤ 0 := by
    have hmul : ‖w‖ * Real.sin (w.arg - α) = -(s * r₁ * Real.sin α) := by
      rw [Real.sin_sub, mul_sub, show ‖w‖ * (Real.sin w.arg * Real.cos α) =
          (‖w‖ * Real.sin w.arg) * Real.cos α by ring,
        show ‖w‖ * (Real.cos w.arg * Real.sin α) = (‖w‖ * Real.cos w.arg) * Real.sin α by ring,
        Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg, hw_im, hw_re]; ring
    have hnp : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    nlinarith [show 0 ≤ s * r₁ * Real.sin α by positivity]
  refine ⟨hw_ne, harg_nn, ?_⟩
  by_contra hgt; push Not at hgt
  exact not_lt_of_ge hsin_le (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith))

private lemma sector_difference_pow_pos {m : ℕ} (hm : 1 ≤ m) {a b : ℂ} (hab : a ≠ b)
    {B α : ℝ} (hB : 0 < B) (hBα : B + ((m - 1 : ℕ) : ℝ) * α < Real.pi)
    (hseg : ∀ z ∈ segment ℝ a b, z ≠ 0 ∧ z.arg ∈ Set.Icc 0 α) :
    0 < (Complex.exp ((B : ℂ) * Complex.I) * ((conj a - conj b) * (a ^ m - b ^ m))).im := by
  refine sector_difference_pos hab isOpen_univ (Set.subset_univ _)
    (f := fun z : ℂ ↦ z ^ m) (differentiable_pow m).differentiableOn fun z hz ↦ ?_
  obtain ⟨hz0, harg⟩ := hseg z hz
  have hderiv : deriv (fun w : ℂ ↦ w ^ m) z = (m : ℂ) * z ^ (m - 1) := by
    simp
  rw [hderiv]
  have hrot : Complex.exp ((B : ℂ) * Complex.I) * ((m : ℂ) * z ^ (m - 1)) =
      (((m : ℝ) * ‖z‖ ^ (m - 1) : ℝ) : ℂ) *
        Complex.exp (((B + ((m - 1 : ℕ) : ℝ) * z.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I z).symm]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    calc Complex.exp ((B : ℂ) * Complex.I) *
          ((m : ℂ) * ((‖z‖ ^ (m - 1) : ℝ) * Complex.exp (↑(m - 1) * ((z.arg : ℂ) * Complex.I))))
        = (((m : ℝ) * ‖z‖ ^ (m - 1) : ℝ) : ℂ) *
            (Complex.exp ((B : ℂ) * Complex.I) *
              Complex.exp (↑(m - 1) * ((z.arg : ℂ) * Complex.I))) := by push_cast; ring
      _ = (((m : ℝ) * ‖z‖ ^ (m - 1) : ℝ) : ℂ) *
            Complex.exp (((B + ((m - 1 : ℕ) : ℝ) * z.arg : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hrot, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  have hang_pos : 0 < B + ((m - 1 : ℕ) : ℝ) * z.arg := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m - 1)) harg.1]
  have hang_lt : B + ((m - 1 : ℕ) : ℝ) * z.arg < Real.pi := by
    linarith [mul_le_mul_of_nonneg_left harg.2 (Nat.cast_nonneg (α := ℝ) (m - 1))]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hm) (pow_pos (norm_pos_iff.mpr hz0) _))
    (Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt)

private lemma mediant_left_diff_eq {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 1 ≤ m)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    Real.sin (A + (B - A / (m : ℝ))) -
        radialEqLHS q (q + s) m A (B - A / (m : ℝ)) (candidateRoot q s m A B) =
      (Complex.exp ((B : ℂ) * Complex.I) *
        ((conj (Complex.exp (((A / (m : ℝ) : ℝ) : ℂ) * Complex.I)) -
            conj ((candidateRoot q s m A B ^ ((q : ℝ) / m) : ℝ) : ℂ)) *
          (Complex.exp (((A / (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ m -
            ((candidateRoot q s m A B ^ ((q : ℝ) / m) : ℝ) : ℂ) ^ m))).im := by
  set ρ := candidateRoot q s m A B; set η := A / (m : ℝ)
  set u := ρ ^ ((q : ℝ) / m); set v := ρ ^ ((s : ℝ) / m)
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ := candidateRoot_mem_Ioo hq hs hm hA hB hAB
  have hold : v * Real.sin A + u ^ m * Real.sin B = Real.sin (A + B) := by
    have h0 := radialEqLHS_candidateRoot hq hs hm hA hB hAB
    rw [radialEqLHS_def] at h0
    have hum : u ^ m = ρ ^ q := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.1.le, div_mul_cancel₀ _ hmR,
        Real.rpow_natCast]
    rw [hum]; exact h0
  have hum : u ^ m = ρ ^ q := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.1.le, div_mul_cancel₀ _ hmR,
      Real.rpow_natCast]
  have huv : u * v = ρ ^ (((q + s : ℕ) : ℝ) / m) := by
    dsimp only [u, v]; rw [← Real.rpow_add hρ.1]; congr 1; push_cast; ring
  have hA_eq : A = (m : ℝ) * η := by dsimp only [η]; field_simp
  have hDL : Real.sin (A + (B - η)) - radialEqLHS q (q + s) m A (B - η) ρ =
      Real.sin (B + ((m : ℝ) - 1) * η) - u * Real.sin (B + (m : ℝ) * η) -
        u ^ m * Real.sin (B - η) + u ^ (m + 1) * Real.sin B := by
    rw [radialEqLHS_def, ← huv, ← hum]
    have huvA : u * v * Real.sin A = u * Real.sin (A + B) - u ^ (m + 1) * Real.sin B := by
      rw [pow_succ']; linear_combination u * hold
    rw [huvA, show A + (B - η) = B + ((m : ℝ) - 1) * η by rw [hA_eq]; ring,
      show A + B = B + (m : ℝ) * η by rw [hA_eq]; ring]; ring
  rw [hDL]
  have hconj_e : conj (Complex.exp ((η : ℂ) * Complex.I)) =
      Complex.exp ((-(η : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have hpow_e : Complex.exp ((η : ℂ) * Complex.I) ^ m =
      Complex.exp ((((m : ℝ) * η : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hprod : Complex.exp ((B : ℂ) * Complex.I) *
      ((conj (Complex.exp ((η : ℂ) * Complex.I)) - conj (u : ℂ)) *
        (Complex.exp ((η : ℂ) * Complex.I) ^ m - (u : ℂ) ^ m)) =
      Complex.exp (((B + ((m : ℝ) - 1) * η : ℝ) : ℂ) * Complex.I) -
        (u : ℂ) * Complex.exp (((B + (m : ℝ) * η : ℝ) : ℂ) * Complex.I) -
        ((u ^ m : ℝ) : ℂ) * Complex.exp (((B - η : ℝ) : ℂ) * Complex.I) +
        ((u ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((B : ℂ) * Complex.I) := by
    rw [hconj_e, hpow_e, Complex.conj_ofReal, ← Complex.ofReal_pow]
    have h1 : Complex.exp ((B : ℂ) * Complex.I) * Complex.exp ((-(η : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((m : ℝ) * η : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((B + ((m : ℝ) - 1) * η : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp ((B : ℂ) * Complex.I) *
        Complex.exp ((((m : ℝ) * η : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((B + (m : ℝ) * η : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : Complex.exp ((B : ℂ) * Complex.I) * Complex.exp ((-(η : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((B - η : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp ((B : ℂ) * Complex.I) *
          ((Complex.exp ((-(η : ℝ) : ℂ) * Complex.I) - (u : ℂ)) *
            (Complex.exp ((((m : ℝ) * η : ℝ) : ℂ) * Complex.I) - ((u ^ m : ℝ) : ℂ)))
        = Complex.exp ((B : ℂ) * Complex.I) * Complex.exp ((-(η : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((m : ℝ) * η : ℝ) : ℂ) * Complex.I) -
          (u : ℂ) * (Complex.exp ((B : ℂ) * Complex.I) *
            Complex.exp ((((m : ℝ) * η : ℝ) : ℂ) * Complex.I)) -
          ((u ^ m : ℝ) : ℂ) * (Complex.exp ((B : ℂ) * Complex.I) *
            Complex.exp ((-(η : ℝ) : ℂ) * Complex.I)) +
          ((u * u ^ m : ℝ) : ℂ) * Complex.exp ((B : ℂ) * Complex.I) := by push_cast; ring
      _ = _ := by rw [h1, h2, h3, ← pow_succ']
  rw [hprod]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]

private lemma mediant_right_diff_eq {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 1 ≤ m)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    (Real.sin B / Real.sin A) * (Real.sin A -
        radialEqLHS s (q + s) 1 ((m : ℝ) * B) (A - (m : ℝ) * B) (candidateRoot q s m A B)) =
      (Complex.exp ((B : ℂ) * Complex.I) *
        ((conj (1 : ℂ) -
            conj (((candidateRoot q s m A B ^ ((s : ℝ) / m) : ℝ) : ℂ) *
              Complex.exp ((B : ℂ) * Complex.I))) *
          ((1 : ℂ) ^ m -
            (((candidateRoot q s m A B ^ ((s : ℝ) / m) : ℝ) : ℂ) *
              Complex.exp ((B : ℂ) * Complex.I)) ^ m))).im := by
  set ρ := candidateRoot q s m A B; set v := ρ ^ ((s : ℝ) / m)
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ := candidateRoot_mem_Ioo hq hs hm hA hB hAB
  have hold : v * Real.sin A + ρ ^ q * Real.sin B = Real.sin (A + B) := by
    simpa only [radialEqLHS_def] using radialEqLHS_candidateRoot hq hs hm hA hB hAB
  have hvm : v ^ m = ρ ^ s := by
    dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.1.le, div_mul_cancel₀ _ hmR,
      Real.rpow_natCast]
  have hsA : Real.sin A ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hA (by linarith)).ne'
  have htrig : Real.sin (A + B) * Real.sin ((m : ℝ) * B) +
      Real.sin B * Real.sin (A - (m : ℝ) * B) =
      Real.sin A * Real.sin (((m + 1 : ℕ) : ℝ) * B) := by
    rw [Real.sin_add, Real.sin_sub,
      show (((m + 1 : ℕ) : ℝ) * B) = (m : ℝ) * B + B by push_cast; ring, Real.sin_add]; ring
  have hDR : (Real.sin B / Real.sin A) *
      (Real.sin A - radialEqLHS s (q + s) 1 ((m : ℝ) * B) (A - (m : ℝ) * B) ρ) =
      Real.sin B - v ^ m * Real.sin (((m + 1 : ℕ) : ℝ) * B) +
        v ^ (m + 1) * Real.sin ((m : ℝ) * B) := by
    rw [radialEqLHS_def, Nat.cast_one, div_one, Real.rpow_natCast, pow_add, ← hvm]
    have hmul : Real.sin B * (Real.sin A -
        (ρ ^ q * v ^ m * Real.sin ((m : ℝ) * B) + v ^ m * Real.sin (A - (m : ℝ) * B))) =
        Real.sin A * (Real.sin B - v ^ m * Real.sin (((m + 1 : ℕ) : ℝ) * B) +
          v ^ (m + 1) * Real.sin ((m : ℝ) * B)) := by
      have huB : ρ ^ q * Real.sin B = Real.sin (A + B) - v * Real.sin A := by linarith
      rw [pow_succ']
      linear_combination -v ^ m * Real.sin ((m : ℝ) * B) * huB - v ^ m * htrig
    rw [div_mul_eq_mul_div, hmul, mul_div_cancel_left₀ _ hsA]
  rw [hDR]
  have hconj_v : conj ((v : ℂ) * Complex.exp ((B : ℂ) * Complex.I)) =
      (v : ℂ) * Complex.exp ((-(B : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have hpow_v : ((v : ℂ) * Complex.exp ((B : ℂ) * Complex.I)) ^ m =
      ((v ^ m : ℝ) : ℂ) * Complex.exp ((((m : ℝ) * B : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hprod : Complex.exp ((B : ℂ) * Complex.I) *
      ((conj (1 : ℂ) - conj ((v : ℂ) * Complex.exp ((B : ℂ) * Complex.I))) *
        ((1 : ℂ) ^ m - ((v : ℂ) * Complex.exp ((B : ℂ) * Complex.I)) ^ m)) =
      Complex.exp ((B : ℂ) * Complex.I) - (v : ℂ) -
        ((v ^ m : ℝ) : ℂ) * Complex.exp (((((m + 1 : ℕ) : ℝ) * B : ℝ) : ℂ) * Complex.I) +
        ((v ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((((m : ℝ) * B : ℝ) : ℂ) * Complex.I) := by
    rw [map_one, one_pow, hconj_v, hpow_v]
    have h1 : Complex.exp ((B : ℂ) * Complex.I) * Complex.exp ((-(B : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : Complex.exp ((B : ℂ) * Complex.I) *
        Complex.exp ((((m : ℝ) * B : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((((m + 1 : ℕ) : ℝ) * B : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp ((B : ℂ) * Complex.I) *
          ((1 - (v : ℂ) * Complex.exp ((-(B : ℝ) : ℂ) * Complex.I)) *
            (1 - ((v ^ m : ℝ) : ℂ) * Complex.exp ((((m : ℝ) * B : ℝ) : ℂ) * Complex.I)))
        = Complex.exp ((B : ℂ) * Complex.I) -
          (v : ℂ) * (Complex.exp ((B : ℂ) * Complex.I) *
            Complex.exp ((-(B : ℝ) : ℂ) * Complex.I)) -
          ((v ^ m : ℝ) : ℂ) * (Complex.exp ((B : ℂ) * Complex.I) *
            Complex.exp ((((m : ℝ) * B : ℝ) : ℂ) * Complex.I)) +
          ((v * v ^ m : ℝ) : ℂ) *
            ((Complex.exp ((B : ℂ) * Complex.I) * Complex.exp ((-(B : ℝ) : ℂ) * Complex.I)) *
              Complex.exp ((((m : ℝ) * B : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      _ = _ := by rw [h1, h2, mul_one, one_mul, ← pow_succ']
  rw [hprod]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, Complex.exp_ofReal_mul_I_im]

private lemma div_sub_one_eq_of_not_dvd {n q : ℕ} (hq : 0 < q) (hdvd : ¬ q ∣ n) :
    (n - 1) / q = n / q := by
  have hmod_pos : 0 < n % q := Nat.pos_of_ne_zero fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
  have hmod_lt : n % q < q := Nat.mod_lt n hq
  have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
  have hn1 : n - 1 = q * (n / q) + (n % q - 1) := by omega
  rw [hn1, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : n % q - 1 < q), add_zero]

private lemma div_eq_sub_one_add_one_of_dvd {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (hdvd : q ∣ n) :
    n / q = (n - 1) / q + 1 := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  have hmul : q * k = q * (k - 1) + q := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hk]
  have h1 : q * k - 1 = q * (k - 1) + (q - 1) := by omega
  rw [Nat.mul_div_cancel_left k hq, h1, Nat.mul_add_div hq,
    Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero, Nat.sub_add_cancel hk]

private lemma mediant_oriented_lt {n q s : ℕ} {p r : ℤ}
    (hn : 4 ≤ n) (hq : 0 < q) (hqs : q < s) (hsum : q + s = n) (hcop : Nat.Coprime q s)
    (hdet : r * (q : ℤ) - p * (s : ℤ) = 1) {y : ℝ}
    (hy_lo : (p : ℝ) / q < y) (hy_hi : y < (r : ℝ) / s)
    (hAB : arcA q p (2 * Real.pi * y) + arcB (arcM (n - 1) q) s r (2 * Real.pi * y) < Real.pi) :
    let m := arcM (n - 1) q
    let ϑ := 2 * Real.pi * y
    let A := arcA q p ϑ; let B := arcB m s r ϑ
    let ξ : ℝ := ((p + r : ℤ) : ℝ) / (n : ℝ)
    (y < ξ → candidateRoot q s m A B <
      candidateRoot q n (arcM n q) A (arcB (arcM n q) n (p + r) ϑ)) ∧
    (ξ < y → candidateRoot q s m A B < candidateRoot s n 1 ((m : ℝ) * B) (A - (m : ℝ) * B)) := by
  have hs : 0 < s := lt_trans hq hqs; have hn0 : 0 < n := by omega
  have hpi := Real.two_pi_pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hm_pos : 1 ≤ arcM (n - 1) q := by rw [arcM_def]; exact Nat.div_pos (by omega) hq
  set m := arcM (n - 1) q
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set ϑ := 2 * Real.pi * y; set A := arcA q p ϑ; set B := arcB m s r ϑ
  set ρ := candidateRoot q s m A B
  have hA : 0 < A := by
    dsimp only [A, ϑ]; rw [arcA_def]; nlinarith [hpi, (div_lt_iff₀ hqR).mp hy_lo]
  have hB : 0 < B := by
    dsimp only [B, ϑ]; rw [arcB_def]
    exact div_pos (by nlinarith [hpi, (lt_div_iff₀ hsR).mp hy_hi]) hmR
  have hρ := candidateRoot_mem_Ioo hq hs hm_pos hA hB hAB
  have hmB_sub_A : (m : ℝ) * B - A = 2 * Real.pi * (((p + r : ℤ) : ℝ) - (n : ℝ) * y) := by
    dsimp only [A, B, ϑ]; rw [arcA_def, arcB_def]
    have hsumR : (n : ℝ) = (q : ℝ) + (s : ℝ) := by exact_mod_cast hsum.symm
    push_cast; field_simp [hmR.ne']; rw [hsumR]; ring
  have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos, Nat.cast_one]
  constructor
  · intro hy_lt
    have hA_lt_mB : A < (m : ℝ) * B := by nlinarith [hmB_sub_A, hpi, (lt_div_iff₀ hnR).mp hy_lt]
    set η := A / (m : ℝ)
    have hη_pos : 0 < η := div_pos hA hmR
    have hη_lt_pi : η < Real.pi := by
      have : η ≤ A := div_le_self hA.le (by exact_mod_cast hm_pos)
      linarith
    have hB_sub_pos : 0 < B - η := by dsimp only [η]; rw [sub_pos, div_lt_iff₀ hmR]; linarith
    have hsum_lt_pi : A + (B - η) < Real.pi := by linarith
    have hDL_pos : 0 < Real.sin (A + (B - η)) - radialEqLHS q n m A (B - η) ρ := by
      rw [← hsum, mediant_left_diff_eq hq hs hm_pos hA hB hAB]
      have hu_pos : 0 < ρ ^ ((q : ℝ) / m) := Real.rpow_pos_of_pos hρ.1 _
      have hab : Complex.exp ((η : ℂ) * Complex.I) ≠ ((ρ ^ ((q : ℝ) / m) : ℝ) : ℂ) := fun h ↦ by
        have him := congrArg Complex.im h
        simp only [Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at him
        exact (Real.sin_pos_of_pos_of_lt_pi hη_pos hη_lt_pi).ne' him
      have hBη : B + ((m - 1 : ℕ) : ℝ) * η < Real.pi := by
        rw [hcast_m1, show B + ((m : ℝ) - 1) * η = A + (B - η) by dsimp only [η]; field_simp; ring]
        exact hsum_lt_pi
      refine sector_difference_pow_pos hm_pos hab hB hBη fun z hz ↦ ?_
      rw [segment_symm, ← one_mul (Complex.exp ((η : ℂ) * Complex.I))] at hz
      exact arg_mem_Icc_of_segment_pos_exp hu_pos one_pos hη_pos hη_lt_pi hz
    have hroot_m := candidateRoot_mem_Ioo hq hn0 hm_pos hA hB_sub_pos hsum_lt_pi
    have hlt_m : ρ < candidateRoot q n m A (B - η) := by
      have hlt' : radialEqLHS q n m A (B - η) ρ <
          radialEqLHS q n m A (B - η) (candidateRoot q n m A (B - η)) := by
        rw [radialEqLHS_candidateRoot hq hn0 hm_pos hA hB_sub_pos hsum_lt_pi]; linarith
      exact (strictMonoOn_radialEqLHS hq hn0 hm_pos hA hB_sub_pos hsum_lt_pi).lt_iff_lt
        hρ.1.le hroot_m.1.le |>.mp hlt'
    have hB_eq : B - η = arcB m n (p + r) ϑ := by
      dsimp only [B, η, A, ϑ]; rw [arcA_def, arcB_def, arcB_def]
      have hsumR : (n : ℝ) = (q : ℝ) + (s : ℝ) := by exact_mod_cast hsum.symm
      push_cast; rw [hsumR]; ring
    rw [hB_eq] at hlt_m hsum_lt_pi
    by_cases hq1 : q = 1
    · have hm_n : arcM n q = m + 1 := by
        dsimp only [m]; rw [arcM_def, arcM_def, hq1, Nat.div_one, Nat.div_one]; omega
      rw [hm_n]
      have hdet' : (p + r) * (q : ℤ) - p * (n : ℤ) = 1 := by
        have hsumZ : (n : ℤ) = (q : ℤ) + (s : ℤ) := by exact_mod_cast hsum.symm
        rw [hsumZ]; linarith
      exact hlt_m.trans (add_factor_strict_lt hq (by omega) hdet' hm_pos hy_lo hy_lt hsum_lt_pi)
    · have hndvd : ¬ q ∣ n := fun hdvd ↦ hq1 (Nat.eq_one_of_dvd_one
        (hcop ▸ Nat.dvd_gcd dvd_rfl ((Nat.dvd_add_right dvd_rfl).mp (hsum ▸ hdvd))))
      have hm_eq : arcM n q = m := by
        dsimp only [m]; rw [arcM_def, arcM_def, div_sub_one_eq_of_not_dvd hq hndvd]
      rwa [hm_eq]
  · intro hy_gt
    have hmB_lt_A : (m : ℝ) * B < A := by nlinarith [hmB_sub_A, hpi, (div_lt_iff₀ hnR).mp hy_gt]
    have hmB_pos : 0 < (m : ℝ) * B := mul_pos hmR hB
    have hA_sub_pos : 0 < A - (m : ℝ) * B := sub_pos.mpr hmB_lt_A
    have hsum_R : (m : ℝ) * B + (A - (m : ℝ) * B) = A := by ring
    have hsum_R_lt : (m : ℝ) * B + (A - (m : ℝ) * B) < Real.pi := by linarith
    have hsA := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
    have hsB := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
    have hDR_mul_pos : 0 < (Real.sin B / Real.sin A) *
        (Real.sin A - radialEqLHS s n 1 ((m : ℝ) * B) (A - (m : ℝ) * B) ρ) := by
      rw [← hsum, mediant_right_diff_eq hq hs hm_pos hA hB hAB]
      have hv_pos : 0 < ρ ^ ((s : ℝ) / m) := Real.rpow_pos_of_pos hρ.1 _
      have hab : (1 : ℂ) ≠ ((ρ ^ ((s : ℝ) / m) : ℝ) : ℂ) * Complex.exp ((B : ℂ) * Complex.I) :=
        fun h ↦ by
          have him := congrArg Complex.im h
          simp only [Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.exp_ofReal_mul_I_im] at him
          exact (mul_pos hv_pos hsB).ne him
      have hBB : B + ((m - 1 : ℕ) : ℝ) * B < Real.pi := by
        rw [hcast_m1, show B + ((m : ℝ) - 1) * B = (m : ℝ) * B by ring]; linarith
      refine sector_difference_pow_pos hm_pos hab hB hBB fun z hz ↦
        arg_mem_Icc_of_segment_pos_exp one_pos hv_pos hB (by linarith) hz
    have hDR_pos : 0 < Real.sin A - radialEqLHS s n 1 ((m : ℝ) * B) (A - (m : ℝ) * B) ρ :=
      pos_of_mul_pos_right hDR_mul_pos (div_pos hsB hsA).le
    have hroot_R := candidateRoot_mem_Ioo hs hn0 one_pos hmB_pos hA_sub_pos hsum_R_lt
    have hlt' : radialEqLHS s n 1 ((m : ℝ) * B) (A - (m : ℝ) * B) ρ <
        radialEqLHS s n 1 ((m : ℝ) * B) (A - (m : ℝ) * B)
          (candidateRoot s n 1 ((m : ℝ) * B) (A - (m : ℝ) * B)) := by
      rw [radialEqLHS_candidateRoot hs hn0 one_pos hmB_pos hA_sub_pos hsum_R_lt, hsum_R]; linarith
    exact (strictMonoOn_radialEqLHS hs hn0 one_pos hmB_pos hA_sub_pos hsum_R_lt).lt_iff_lt
      hρ.1.le hroot_R.1.le |>.mp hlt'

private lemma one_sub_den_eq_self (q : ℚ) : (1 - q).den = q.den := by
  rw [show (1 : ℚ) - q = -q + (1 : ℤ) by push_cast; ring, Rat.add_intCast_den, Rat.neg_den]

private lemma one_sub_num_eq (q : ℚ) : (1 - q).num = (q.den : ℤ) - q.num := by
  have hq : (1 - q : ℚ) = (((q.den : ℤ) - q.num : ℤ) : ℚ) / (q.den : ℚ) := by
    rw [Int.cast_sub, Int.cast_natCast, sub_div, div_self (Nat.cast_ne_zero.mpr q.pos.ne'),
      q.num_div_den]
  have hcop : IsCoprime ((q.den : ℤ) - q.num) (q.den : ℤ) := by
    have hq_cop : IsCoprime q.num (q.den : ℤ) :=
      ⟨Int.gcdA q.num q.den, Int.gcdB q.num q.den, by
        rw [mul_comm _ q.num, mul_comm _ (q.den : ℤ), ← Int.gcd_eq_gcd_ab]
        exact_mod_cast q.reduced⟩
    simpa [sub_eq_add_neg, add_comm] using hq_cop.neg_left.add_mul_left_left 1
  have := Rat.num_div_eq_of_isCoprime (Int.natCast_pos.mpr q.pos) hcop
  rwa [Int.cast_natCast, ← hq] at this

private lemma isConsecutiveFareyPos_mediant {n : ℕ} {f g : ℚ}
    (hcons : IsConsecutiveFareyPos (n - 1) f g) (hden : f.den + g.den = n) :
    Rat.mediant f g ∈ fareyPos n ∧ IsConsecutiveFareyPos n f (Rat.mediant f g) ∧
      IsConsecutiveFareyPos n (Rat.mediant f g) g := by
  set ξ := Rat.mediant f g
  have hξ_num : ξ.num = f.num + g.num := hcons.1.mediant_num
  have hξ_den : ξ.den = n := hcons.1.mediant_den.trans hden
  have hf_fin := Rat.mem_fareyFinset.mp hcons.1.left_mem
  have hg_fin := Rat.mem_fareyFinset.mp hcons.1.right_mem
  have hf_n : f ∈ fareyPos n :=
    mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr ⟨hf_fin.1, by omega⟩, hcons.2.1⟩
  have hg_n : g ∈ fareyPos n :=
    mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr ⟨hg_fin.1, by omega⟩, hcons.2.2⟩
  have hξ_n : ξ ∈ fareyPos n :=
    mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr
      ⟨⟨hf_fin.1.1.trans hcons.1.lt_mediant.le, hcons.1.mediant_lt.le.trans hg_fin.1.2⟩,
        hξ_den.le⟩,
      hcons.1.mediant_lt.le.trans hcons.2.2⟩
  have hdet : g.num * (f.den : ℤ) - f.num * (g.den : ℤ) = 1 :=
    (isConsecutiveFareyPos_iff_det_and_den_sum (mem_fareyPos_iff.mpr ⟨hcons.1.left_mem, hcons.2.1⟩)
      (mem_fareyPos_iff.mpr ⟨hcons.1.right_mem, hcons.2.2⟩)).mp hcons |>.1
  exact ⟨hξ_n,
    (isConsecutiveFareyPos_iff_det_and_den_sum hf_n hξ_n).mpr
      ⟨by rw [hξ_num, hξ_den, ← hden]; push_cast; linarith, by have := f.pos; omega⟩,
    (isConsecutiveFareyPos_iff_det_and_den_sum hξ_n hg_n).mpr
      ⟨by rw [hξ_num, hξ_den, ← hden]; push_cast; linarith, by have := g.pos; omega⟩⟩

private lemma rat_cast_eq_div (q : ℚ) : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
  simpa [Rat.cast_div] using congrArg (Rat.cast (K := ℝ)) q.num_div_den.symm

/-- **Positive mediant refinement (`lem:positive-mediant`)**: when an interval `(f, g)` of
`F_{n-1}^+` is split at order `n ≥ 4` by the mediant `ξ = Rat.mediant f g` with
`f.den + g.den = n`, `K_{n-1}(2π x) < K_n(2π x)` on `(f, ξ) ∪ (ξ, g)`. -/
theorem candidateModulus_positive_mediant {n : ℕ} (hn : 4 ≤ n) {f g : ℚ}
    (hcons : IsConsecutiveFareyPos (n - 1) f g) (hden : f.den + g.den = n) {x : ℝ}
    (hx : ((f : ℝ) < x ∧ x < (Rat.mediant f g : ℝ)) ∨
      ((Rat.mediant f g : ℝ) < x ∧ x < (g : ℝ))) :
    candidateModulus (n - 1) (2 * Real.pi * x) < candidateModulus n (2 * Real.pi * x) := by
  set ξ := Rat.mediant f g
  have hpi := Real.two_pi_pos
  have hdiv : 2 * Real.pi * x / (2 * Real.pi) = x := by field_simp [hpi.ne']
  have hfx : (f : ℝ) < x :=
    hx.elim And.left fun h ↦ lt_trans (Rat.cast_lt.mpr hcons.1.lt_mediant) h.1
  have hxg : x < (g : ℝ) :=
    hx.elim (fun h ↦ lt_trans h.2 (Rat.cast_lt.mpr hcons.1.mediant_lt)) And.right
  obtain ⟨_, hconsL, hconsR⟩ := isConsecutiveFareyPos_mediant hcons hden
  have hξ_num : ξ.num = f.num + g.num := hcons.1.mediant_num
  have hξ_den : ξ.den = n := hcons.1.mediant_den.trans hden
  have hspec := orientFareyPair_spec (by omega) hcons hfx hxg
  have hbud := angle_budget (by omega) hcons hfx hxg
  have hmod_old := candidateModulus_eq_of_between (by omega) hcons (by rwa [hdiv]) (by rwa [hdiv])
  rw [hdiv] at hmod_old; dsimp only at hspec hbud hmod_old
  by_cases hfg_den : f.den ≤ g.den
  · simp only [orientFareyPair_of_le hfg_den] at hspec hbud hmod_old
    have hcore := mediant_oriented_lt hn hspec.1 hspec.2.1 hden hspec.2.2.2.2.1
      hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1 hbud.2.2.2.2.2.1
    dsimp only at hcore
    have hξ_cast : (ξ : ℝ) = ((f.num + g.num : ℤ) : ℝ) / (n : ℝ) := by
      rw [rat_cast_eq_div ξ, hξ_num, hξ_den]
    rcases hx with ⟨hfx', hxξ⟩ | ⟨hξx, hxg'⟩
    · have hmod_new := candidateModulus_eq_of_between (by omega) hconsL (by rwa [hdiv])
        (by rwa [hdiv])
      rw [hdiv] at hmod_new; dsimp only at hmod_new
      rw [orientFareyPair_of_le (by rw [hξ_den]; omega : f.den ≤ ξ.den), hξ_num, hξ_den]
        at hmod_new
      dsimp only at hmod_new
      rw [hmod_old, hmod_new]; exact hcore.1 (hξ_cast ▸ hxξ)
    · have hmod_new := candidateModulus_eq_of_between (by omega) hconsR (by rwa [hdiv])
        (by rwa [hdiv])
      rw [hdiv] at hmod_new; dsimp only at hmod_new
      rw [orientFareyPair_of_lt (by rw [hξ_den]; omega : g.den < ξ.den),
        one_sub_den_eq_self g, one_sub_den_eq_self ξ, one_sub_num_eq g, one_sub_num_eq ξ,
        hξ_num, hξ_den] at hmod_new
      dsimp only at hmod_new
      have hm_one : arcM n g.den = 1 := by
        rw [arcM_def]; exact Nat.div_eq_of_lt_le (by omega) (by have := hspec.2.1; omega)
      have hm0 : (arcM (n - 1) f.den : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := hspec.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
      have hA_eq : arcA g.den ((g.den : ℤ) - g.num) (2 * Real.pi * (1 - x)) =
          (arcM (n - 1) f.den : ℝ) * arcB (arcM (n - 1) f.den) g.den g.num (2 * Real.pi * x) := by
        rw [arcA_def, arcB_def]; push_cast; field_simp; ring
      have hB_eq : arcB (arcM n g.den) n ((n : ℤ) - (f.num + g.num)) (2 * Real.pi * (1 - x)) =
          arcA f.den f.num (2 * Real.pi * x) -
            (arcM (n - 1) f.den : ℝ) * arcB (arcM (n - 1) f.den) g.den g.num (2 * Real.pi * x) := by
        rw [hm_one, arcA_def, arcB_def, arcB_def]
        have hdenR : (n : ℝ) = (f.den : ℝ) + (g.den : ℝ) := by exact_mod_cast hden.symm
        push_cast; field_simp; rw [hdenR]; ring
      rw [hmod_old, hmod_new, hA_eq, hB_eq, hm_one]; exact hcore.2 (hξ_cast ▸ hξx)
  · have hg_lt_f : g.den < f.den := lt_of_not_ge hfg_den
    simp only [orientFareyPair_of_lt hg_lt_f] at hspec hbud hmod_old
    have hsum' : (1 - g).den + (1 - f).den = n := by
      rw [one_sub_den_eq_self, one_sub_den_eq_self]; omega
    have hcore := mediant_oriented_lt hn hspec.1 hspec.2.1 hsum' hspec.2.2.2.2.1
      hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1 hbud.2.2.2.2.2.1
    dsimp only at hcore
    have hnum_sum : (1 - g).num + (1 - f).num = (n : ℤ) - (f.num + g.num) := by
      rw [one_sub_num_eq g, one_sub_num_eq f]
      have hdenZ : (n : ℤ) = (f.den : ℤ) + (g.den : ℤ) := by exact_mod_cast hden.symm
      linarith
    have hξ'_cast : (1 - (ξ : ℝ)) = (((1 - g).num + (1 - f).num : ℤ) : ℝ) / (n : ℝ) := by
      rw [rat_cast_eq_div ξ, hξ_num, hξ_den, hnum_sum]
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    rcases hx with ⟨hfx', hxξ⟩ | ⟨hξx, hxg'⟩
    · have hmod_new := candidateModulus_eq_of_between (by omega) hconsL (by rwa [hdiv])
        (by rwa [hdiv])
      rw [hdiv] at hmod_new; dsimp only at hmod_new
      rw [orientFareyPair_of_le (by rw [hξ_den]; omega : f.den ≤ ξ.den), hξ_num, hξ_den]
        at hmod_new
      dsimp only at hmod_new
      have hm_one : arcM n f.den = 1 := by
        rw [arcM_def]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm0 : (arcM (n - 1) (1 - g).den : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := hspec.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
      have hA_eq : arcA f.den f.num (2 * Real.pi * x) = (arcM (n - 1) (1 - g).den : ℝ) *
          arcB (arcM (n - 1) (1 - g).den) (1 - f).den (1 - f).num (2 * Real.pi * (1 - x)) := by
        rw [arcA_def, arcB_def, one_sub_den_eq_self f, one_sub_num_eq f]
        push_cast; field_simp; ring
      have hB_eq : arcB (arcM n f.den) n (f.num + g.num) (2 * Real.pi * x) =
          arcA (1 - g).den (1 - g).num (2 * Real.pi * (1 - x)) -
            (arcM (n - 1) (1 - g).den : ℝ) *
              arcB (arcM (n - 1) (1 - g).den) (1 - f).den (1 - f).num (2 * Real.pi * (1 - x)) := by
        rw [hm_one, arcA_def, arcB_def, arcB_def, one_sub_den_eq_self f, one_sub_den_eq_self g,
          one_sub_num_eq f, one_sub_num_eq g]
        have hm0' : (arcM (n - 1) g.den : ℝ) ≠ 0 := by rwa [one_sub_den_eq_self] at hm0
        have hdenR : (n : ℝ) = (f.den : ℝ) + (g.den : ℝ) := by exact_mod_cast hden.symm
        push_cast; field_simp; rw [hdenR]; ring
      rw [hmod_old, hmod_new, hA_eq, hB_eq, hm_one, ← one_sub_den_eq_self f]
      exact hcore.2 (by rw [← hξ'_cast]; linarith)
    · have hmod_new := candidateModulus_eq_of_between (by omega) hconsR (by rwa [hdiv])
        (by rwa [hdiv])
      rw [hdiv] at hmod_new; dsimp only at hmod_new
      rw [orientFareyPair_of_lt (by rw [hξ_den]; omega : g.den < ξ.den),
        one_sub_den_eq_self ξ, one_sub_num_eq ξ, hξ_num, hξ_den, ← hnum_sum] at hmod_new
      dsimp only at hmod_new
      rw [hmod_old, hmod_new]; exact hcore.1 (by rw [← hξ'_cast]; linarith)

/-! ### Monotonicity in the Order (`thm:order-monotonicity`) -/

private lemma fareyPos_subset_of_le {m n : ℕ} (hmn : m ≤ n) : fareyPos m ⊆ fareyPos n := by
  intro q hq; rw [mem_fareyPos_iff] at hq ⊢
  exact ⟨Rat.mem_fareyFinset.mpr ⟨(Rat.mem_fareyFinset.mp hq.1).1,
    (Rat.mem_fareyFinset.mp hq.1).2.trans hmn⟩, hq.2⟩

/-- Any fraction newly inserted at order `n` between consecutive elements `f < g` of `F_{n-1}^+`
forces `f.den + g.den = n` and equals the mediant `Rat.mediant f g`. -/
theorem eq_mediant_of_between_fareyPos {n : ℕ} {f g h : ℚ}
    (hcons : IsConsecutiveFareyPos (n - 1) f g) (hh : h ∈ fareyPos n)
    (hfh : f < h) (hhg : h < g) :
    f.den + g.den = n ∧ h = Rat.mediant f g := by
  have hle : f.den + g.den ≤ h.den := hcons.1.areFareyNeighbors.add_den_le_of_between hfh hhg
  have hh_den : h.den ≤ n := (Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hh).1).2
  have hlt : n - 1 < f.den + g.den := hcons.1.lt_add_den
  exact ⟨by omega,
    (hcons.1.areFareyNeighbors.den_eq_add_den_iff_eq_mediant hfh hhg).mp (by omega)⟩

/-- **Monotonicity in the order (`thm:order-monotonicity`)**: for `5 ≤ n` and `θ ∈ [0, π]`,
`K_{n-1}(θ) ≤ K_n(θ)`. If `θ / (2π) ∈ F_{n-1}^+`, both equal `1`; otherwise, on the enclosing
consecutive interval `(f, g)` of `F_{n-1}^+`, equality holds iff `(f, g)` remains consecutive in
`F_n^+` and `⌊(n - 1) / min f.den g.den⌋ = ⌊n / min f.den g.den⌋`. -/
theorem candidateModulus_mono_order {n : ℕ} (hn : 5 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    candidateModulus (n - 1) θ ≤ candidateModulus n θ ∧
      ((∃ r ∈ fareyPos (n - 1), (r : ℝ) = θ / (2 * Real.pi)) →
        candidateModulus (n - 1) θ = 1 ∧ candidateModulus n θ = 1) ∧
      (∀ f g : ℚ, IsConsecutiveFareyPos (n - 1) f g →
        (f : ℝ) < θ / (2 * Real.pi) → θ / (2 * Real.pi) < (g : ℝ) →
        (candidateModulus (n - 1) θ = candidateModulus n θ ↔
          IsConsecutiveFareyPos n f g ∧
            (n - 1) / min f.den g.den = n / min f.den g.den)) := by
  have hpi := Real.two_pi_pos; set x := θ / (2 * Real.pi)
  have hθ_eq : 2 * Real.pi * x = θ := by dsimp only [x]; field_simp [hpi.ne']
  have hx0 : 0 ≤ x := div_nonneg hθ.1 hpi.le
  have hx1 : x ≤ 1 / 2 := by rw [div_le_div_iff₀ hpi (by norm_num)]; linarith [hθ.2]
  have hinterval : ∀ f g : ℚ, IsConsecutiveFareyPos (n - 1) f g → (f : ℝ) < x → x < (g : ℝ) →
      candidateModulus (n - 1) θ ≤ candidateModulus n θ ∧
        (candidateModulus (n - 1) θ = candidateModulus n θ ↔
          IsConsecutiveFareyPos n f g ∧ (n - 1) / min f.den g.den = n / min f.den g.den) := by
    intro f g hcons hfx hxg
    have hgt : n - 1 < f.den + g.den := hcons.1.lt_add_den
    by_cases hsum : f.den + g.den = n
    · obtain ⟨hξ_mem, _, _⟩ := isConsecutiveFareyPos_mediant hcons hsum
      set ξ := Rat.mediant f g
      have hnot_cons : ¬ IsConsecutiveFareyPos n f g := fun h ↦
        h.1.not_between (mem_fareyPos_iff.mp hξ_mem).1 ⟨hcons.1.lt_mediant, hcons.1.mediant_lt⟩
      have hlt : candidateModulus (n - 1) θ < candidateModulus n θ := by
        rcases lt_trichotomy x (ξ : ℝ) with hxξ | hxξ | hξx
        · rw [← hθ_eq]; exact candidateModulus_positive_mediant (by omega) hcons hsum
            (Or.inl ⟨hfx, hxξ⟩)
        · rw [candidateModulus_eq_one_of_mem hθ.1 hθ.2 hξ_mem hxξ.symm,
            candidateModulus_eq_of_between (by omega) hcons hfx hxg]
          have hspec := orientFareyPair_spec (by omega) hcons hfx hxg
          have hbud := angle_budget (by omega) hcons hfx hxg
          dsimp only at hspec hbud ⊢
          exact (candidateRoot_mem_Ioo hspec.1 (lt_trans hspec.1 hspec.2.1)
            hspec.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.1 hbud.2.2.2.2.1 hbud.2.2.2.2.2.1).2
        · rw [← hθ_eq]; exact candidateModulus_positive_mediant (by omega) hcons hsum
            (Or.inr ⟨hξx, hxg⟩)
      exact ⟨hlt.le, ⟨fun heq ↦ (hlt.ne heq).elim, fun h ↦ (hnot_cons h.1).elim⟩⟩
    · have hcons_n : IsConsecutiveFareyPos n f g := by
        have hf_old := mem_fareyPos_iff.mpr ⟨hcons.1.left_mem, hcons.2.1⟩
        have hg_old := mem_fareyPos_iff.mpr ⟨hcons.1.right_mem, hcons.2.2⟩
        have hdet := (isConsecutiveFareyPos_iff_det_and_den_sum hf_old hg_old).mp hcons |>.1
        exact (isConsecutiveFareyPos_iff_det_and_den_sum
          (fareyPos_subset_of_le (by omega) hf_old) (fareyPos_subset_of_le (by omega) hg_old)).mpr
          ⟨hdet, by omega⟩
      have hmod_old := candidateModulus_eq_of_between (by omega) hcons hfx hxg
      have hmod_new := candidateModulus_eq_of_between (by omega) hcons_n hfx hxg
      dsimp only at hmod_old hmod_new
      set d := orientFareyPair f g x
      have hq_min : d.2.1 = min f.den g.den := by
        dsimp only [d]; by_cases hle : f.den ≤ g.den
        · simp only [orientFareyPair_of_le hle, min_eq_left hle]
        · have hlt := lt_of_not_ge hle
          rw [orientFareyPair_of_lt hlt, one_sub_den_eq_self, min_eq_right hlt.le]
      have hspec := orientFareyPair_spec (by omega) hcons hfx hxg
      have hbud := angle_budget (by omega) hcons hfx hxg
      dsimp only at hspec hbud
      by_cases hdvd : d.2.1 ∣ n
      · have hm_inc : arcM n d.2.1 = arcM (n - 1) d.2.1 + 1 := by
          rw [arcM_def, arcM_def]; exact div_eq_sub_one_add_one_of_dvd (by omega) hspec.1 hdvd
        have hlt : candidateModulus (n - 1) θ < candidateModulus n θ := by
          rw [hmod_old, hmod_new, hm_inc]
          exact add_factor_strict_lt hspec.1 hspec.2.1 hspec.2.2.2.2.2.1
            hspec.2.2.2.2.2.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1
            hbud.2.2.2.2.2.1
        refine ⟨hlt.le, ⟨fun heq ↦ (hlt.ne heq).elim, fun h ↦ ?_⟩⟩
        rw [← hq_min, ← arcM_def, ← arcM_def, hm_inc] at h; omega
      · have hm_eq : arcM n d.2.1 = arcM (n - 1) d.2.1 := by
          rw [arcM_def, arcM_def]; exact (div_sub_one_eq_of_not_dvd hspec.1 hdvd).symm
        have heq : candidateModulus (n - 1) θ = candidateModulus n θ := by
          rw [hmod_old, hmod_new, hm_eq]
        refine ⟨heq.le, ⟨fun _ ↦ ⟨hcons_n, ?_⟩, fun _ ↦ heq⟩⟩
        rw [← hq_min, ← arcM_def, ← arcM_def, hm_eq]
  have hmem_case : (∃ r ∈ fareyPos (n - 1), (r : ℝ) = x) →
      candidateModulus (n - 1) θ = 1 ∧ candidateModulus n θ = 1 := by
    rintro ⟨r, hr, hrx⟩
    exact ⟨candidateModulus_eq_one_of_mem hθ.1 hθ.2 hr hrx,
      candidateModulus_eq_one_of_mem hθ.1 hθ.2 (fareyPos_subset_of_le (by omega) hr) hrx⟩
  refine ⟨?_, hmem_case, fun f g hcons hfx hxg ↦ (hinterval f g hcons hfx hxg).2⟩
  by_cases hmem : ∃ r ∈ fareyPos (n - 1), (r : ℝ) = x
  · obtain ⟨h1, h2⟩ := hmem_case hmem; rw [h1, h2]
  · push Not at hmem
    have hleft := isConsecutiveFareyPos_fareyLeftEndpoint (by omega) hx0 hx1 hmem
    exact (hinterval _ _ hleft.1 hleft.2.1 hleft.2.2).1

/-- Monotonicity of `candidateModulus` in the matrix order for all `4 ≤ m ≤ n`. -/
theorem candidateModulus_le_of_le {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) : candidateModulus m θ ≤ candidateModulus n θ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := (candidateModulus_mono_order (n := m + d + 1) (by omega) hθ).1
    rw [Nat.add_sub_cancel] at hstep
    exact ih.trans hstep

/-! ### Low Orders (`prop:low-orders`, `eq:order-three`) -/

/-- Order-1 Karpelevič region: $\Theta_1 = \{1\}$. -/
theorem karpelevicSet_one : karpelevicSet 1 = {1} := by
  ext μ; simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA, v, hv, hAv⟩
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    have hrow := congrFun hAv 0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_one, Pi.smul_apply,
      smul_eq_mul] at hrow
    have hA0 : A 0 0 = 1 := by simpa [Fin.sum_univ_one] using sum_row_of_mem_rowStochastic hA 0
    rw [hA0, Complex.ofReal_one, one_mul] at hrow
    exact (mul_eq_right₀ hv0).mp hrow.symm
  · rintro rfl; exact one_mem_karpelevicSet le_rfl

/-- Order-2 Karpelevič region: $\Theta_2 = [-1, 1] \subset \mathbb{C}$. -/
theorem karpelevicSet_two :
    karpelevicSet 2 = {z : ℂ | z.im = 0 ∧ z.re ∈ Set.Icc (-1 : ℝ) 1} := by
  ext μ; simp only [Set.mem_ofPred_eq]
  constructor
  · intro hμ
    rw [mem_karpelevicSet_iff_isRoot_charpoly] at hμ
    rcases hμ with ⟨A, hA, hroot⟩
    have hdet : (Matrix.scalar (Fin 2) μ - A.map Complex.ofReal).det = 0 := by
      rw [← Matrix.eval_charpoly]; exact hroot
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      ↓reduceIte, Fin.reduceEq, zero_sub, neg_mul, mul_neg, neg_neg] at hdet
    have hr0 : A 0 0 + A 0 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_row_of_mem_rowStochastic hA 0
    have hr1 : A 1 0 + A 1 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_row_of_mem_rowStochastic hA 1
    have hA01 : (A 0 1 : ℂ) = 1 - (A 0 0 : ℂ) := by exact_mod_cast (by linarith : A 0 1 = 1 - A 0 0)
    have hA11 : (A 1 1 : ℂ) = 1 - (A 1 0 : ℂ) := by exact_mod_cast (by linarith : A 1 1 = 1 - A 1 0)
    rw [hA01, hA11] at hdet
    have hfac : (μ - 1) * (μ - ((A 0 0 - A 1 0 : ℝ) : ℂ)) = 0 := by
      push_cast; linear_combination hdet
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1]; simp
    · rw [sub_eq_zero.mp h2, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, by linarith [nonneg_of_mem_rowStochastic hA (i := 0) (j := 0),
          le_one_of_mem_rowStochastic hA (i := 1) (j := 0)],
        by linarith [le_one_of_mem_rowStochastic hA (i := 0) (j := 0),
          nonneg_of_mem_rowStochastic hA (i := 1) (j := 0)]⟩
  · rintro ⟨him, hlo, hhi⟩
    rw [show μ = (μ.re : ℂ) from Complex.ext rfl (by simpa using him)]
    by_cases hnn : 0 ≤ μ.re
    · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![μ.re, 1 - μ.re], ![0, 1]]
      have hA : A ∈ Matrix.rowStochastic ℝ (Fin 2) := by
        rw [Matrix.mem_rowStochastic_iff_sum]
        refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [A] <;> linarith
        · fin_cases i <;> simp [A, Fin.sum_univ_two]
      refine ⟨A, hA, ![1, 0], fun h ↦ by simpa using congrFun h 0, ?_⟩
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-μ.re, 1 + μ.re]]
      have hA : A ∈ Matrix.rowStochastic ℝ (Fin 2) := by
        rw [Matrix.mem_rowStochastic_iff_sum]
        refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [A] <;> linarith
        · fin_cases i <;> simp [A, Fin.sum_univ_two]
      refine ⟨A, hA, ![1, (μ.re : ℂ)], fun h ↦ by simpa using congrFun h 0, ?_⟩
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three_eq : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma exp_two_pi_div_three_props :
    (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)).re = -1 / 2 ∧
      (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)).im = √3 / 2 ∧
      Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I) ^ 2 =
        conj (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)) ∧
      Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I) ^ 3 = 1 := by
  have hcast : ((2 * Real.pi / 3 : ℝ) : ℂ) = (2 * Real.pi / 3 : ℂ) := by push_cast; rfl
  have hre : (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)).re = -1 / 2 := by
    rw [← hcast, Complex.exp_ofReal_mul_I_re, cos_two_pi_div_three_eq]
  have him : (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)).im = √3 / 2 := by
    rw [← hcast, Complex.exp_ofReal_mul_I_im, sin_two_pi_div_three_eq]
  refine ⟨hre, him, ?_, ?_⟩
  · apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.conj_re, hre, him]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [sq, Complex.mul_im, Complex.conj_im, hre, him]; ring
  · rw [← Complex.exp_nat_mul, Nat.cast_ofNat,
      show (3 : ℂ) * ((2 * Real.pi / 3 : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]

private lemma mem_triangle_three_iff (z : ℂ) :
    z ∈ convexHull ℝ ({(1 : ℂ), Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I),
        conj (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I))} : Set ℂ) ↔
      -1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 3 * z.im ^ 2 ≤ (1 - z.re) ^ 2 := by
  obtain ⟨hξ_re, hξ_im, _, _⟩ := exp_two_pi_div_three_props
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_nn : 0 ≤ √3 := Real.sqrt_nonneg 3
  let S : Set ℂ := {w : ℂ | -1 / 2 ≤ w.re ∧ √3 * w.im ≤ 1 - w.re ∧ -(√3 * w.im) ≤ 1 - w.re}
  have hS_eq : ∀ w : ℂ, w ∈ S ↔ -1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 3 * w.im ^ 2 ≤ (1 - w.re) ^ 2 := by
    intro w; dsimp only [S]; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by nlinarith [sq_nonneg (√3 * w.im), hs3]⟩
    · rintro ⟨h1, h2, h3⟩
      have habs : |√3 * w.im| ≤ 1 - w.re := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by linarith), sq_abs]; nlinarith [hs3]
      exact ⟨h1, (abs_le.mp habs).2, by linarith [(abs_le.mp habs).1]⟩
  rw [← hS_eq]
  constructor
  · intro hz
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      dsimp only [S] at hx hy ⊢; simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] at hx hy ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hsub : ({(1 : ℂ), Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I),
        conj (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I))} : Set ℂ) ⊆ S := by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · simp [S]; norm_num
      · dsimp only [S]; simp only [Set.mem_ofPred_eq, hξ_re, hξ_im]
        exact ⟨by norm_num, by nlinarith [hs3], by nlinarith [hs3, hs3_nn]⟩
      · dsimp only [S]; simp only [Set.mem_ofPred_eq, Complex.conj_re, Complex.conj_im,
          hξ_re, hξ_im]
        exact ⟨by norm_num, by nlinarith [hs3, hs3_nn], by nlinarith [hs3]⟩
    exact convexHull_min hsub hS_conv hz
  · intro hz; dsimp only [S] at hz
    set ξ := Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)
    set a := (2 * z.re + 1) / 3
    set b := (1 - z.re + √3 * z.im) / 3
    set c := (1 - z.re - √3 * z.im) / 3
    have ha : 0 ≤ a := by dsimp only [a]; linarith [hz.1]
    have hb : 0 ≤ b := by dsimp only [b]; linarith [hz.2.2]
    have hc : 0 ≤ c := by dsimp only [c]; linarith [hz.2.1]
    have hz_eq : a • (1 : ℂ) + b • ξ + c • conj ξ = z := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.conj_re, zero_mul, sub_zero]
        dsimp only [a, b, c, ξ]; rw [hξ_re]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.conj_im, zero_mul, add_zero,
          mul_zero, zero_add]
        dsimp only [a, b, c, ξ]; rw [hξ_im]
        have hcalc : (1 - z.re + √3 * z.im) / 3 * (√3 / 2) +
            (1 - z.re - √3 * z.im) / 3 * -(√3 / 2) = √3 ^ 2 / 3 * z.im := by ring
        rw [hcalc, hs3]; ring
    rw [← hz_eq]
    have hconv := convex_convexHull ℝ ({(1 : ℂ), ξ, conj ξ} : Set ℂ)
    have h1 : (1 : ℂ) ∈ convexHull ℝ ({(1 : ℂ), ξ, conj ξ} : Set ℂ) :=
      subset_convexHull _ _ (by simp)
    have h2 : ξ ∈ convexHull ℝ ({(1 : ℂ), ξ, conj ξ} : Set ℂ) :=
      subset_convexHull _ _ (by simp)
    have h3 : conj ξ ∈ convexHull ℝ ({(1 : ℂ), ξ, conj ξ} : Set ℂ) :=
      subset_convexHull _ _ (by simp)
    by_cases hbc0 : b + c = 0
    · have ha1 : a = 1 := by dsimp only [a, b, c] at hbc0 ⊢; linarith
      simpa [ha1, show b = 0 by linarith, show c = 0 by linarith] using h1
    · have hbc_pos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hbc0)
      have hmid : (b / (b + c)) • ξ + (c / (b + c)) • conj ξ ∈
          convexHull ℝ ({(1 : ℂ), ξ, conj ξ} : Set ℂ) :=
        hconv h2 h3 (div_nonneg hb hbc_pos.le) (div_nonneg hc hbc_pos.le) (by field_simp)
      have htot := hconv h1 hmid ha hbc_pos.le (by dsimp only [a, b, c]; ring)
      rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc0, mul_div_cancel₀ _ hbc0,
        ← add_assoc] at htot

private lemma charpoly_three_eq_of_nonreal_root {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin 3)) {μ : ℂ} (hμ_im : μ.im ≠ 0)
    (hroot : (A.map Complex.ofReal).charpoly.IsRoot μ) :
    (A.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C μ) *
        (Polynomial.X - Polynomial.C (conj μ)) := by
  set p := (A.map Complex.ofReal).charpoly
  have hpmonic : p.Monic := Matrix.charpoly_monic _
  have hpdeg : p.natDegree = 3 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have h1_root : p.IsRoot 1 := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ ↦ 1,
      fun h ↦ by simpa using congrFun h 0, ?_⟩
    ext i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, mul_one,
      Pi.zero_apply, sub_eq_zero]
    symm
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one]
    exact_mod_cast sum_row_of_mem_rowStochastic hA i
  have hconj_root : p.IsRoot (conj μ) := by
    have hmap : p = A.charpoly.map Complex.ofRealHom := by
      dsimp only [p]; exact Matrix.charpoly_map A Complex.ofRealHom
    rw [hmap, Polynomial.IsRoot, Polynomial.eval_map]
    have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
      ext r; simp [Complex.conj_ofReal]
    have hμ0 : Polynomial.eval₂ Complex.ofRealHom μ A.charpoly = 0 := by
      rw [← Polynomial.eval_map, ← hmap]; exact hroot
    have := congrArg (starRingEnd ℂ) hμ0
    rwa [Polynomial.hom_eval₂, hcomp, map_zero] at this
  have hne1 : μ ≠ 1 := fun h ↦ hμ_im (by rw [h]; simp)
  have hne2 : conj μ ≠ 1 := fun h ↦ hμ_im (by
    have h' := congrArg Complex.im h
    simp only [Complex.conj_im, Complex.one_im, neg_eq_zero] at h'; exact h')
  have hne3 : conj μ ≠ μ := fun h ↦ hμ_im (by
    have h' := congrArg Complex.im h; simp only [Complex.conj_im] at h'; linarith)
  obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.mpr h1_root
  have hp₁_root : p₁.IsRoot μ := by
    have := congrArg (Polynomial.eval μ) hp₁
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hroot.eq_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hne1)
  obtain ⟨p₂, hp₂⟩ := Polynomial.dvd_iff_isRoot.mpr hp₁_root
  have hp₂_root : p₂.IsRoot (conj μ) := by
    have := congrArg (Polynomial.eval (conj μ)) (hp₁.trans (by rw [hp₂]))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hconj_root.eq_zero] at this
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left
      (sub_ne_zero.mpr hne2))).resolve_left (sub_ne_zero.mpr hne3)
  obtain ⟨p₃, hp₃⟩ := Polynomial.dvd_iff_isRoot.mpr hp₂_root
  set q := (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C μ) *
    (Polynomial.X - Polynomial.C (conj μ))
  have hfac : p = q * p₃ := by rw [hp₁, hp₂, hp₃]; dsimp only [q]; ring
  have hqmonic : q.Monic :=
    ((Polynomial.monic_X_sub_C 1).mul (Polynomial.monic_X_sub_C μ)).mul
      (Polynomial.monic_X_sub_C (conj μ))
  have hqdeg : q.natDegree = 3 := by
    dsimp only [q]
    rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C 1).mul
        (Polynomial.monic_X_sub_C μ)).ne_zero (Polynomial.monic_X_sub_C (conj μ)).ne_zero,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C 1).ne_zero
        (Polynomial.monic_X_sub_C μ).ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hp₃_ne : p₃ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hfac; exact hpmonic.ne_zero hfac
  have hp₃_deg : p₃.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hfac
    rw [hpdeg, Polynomial.natDegree_mul hqmonic.ne_zero hp₃_ne, hqdeg] at this; omega
  have hp₃_monic : p₃.Monic := by
    have := congrArg Polynomial.leadingCoeff hfac
    rw [hpmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hqmonic.leadingCoeff, one_mul] at this
    exact this.symm
  have hp₃_one : p₃ = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp₃_deg]
    simpa [Polynomial.leadingCoeff, hp₃_deg] using congrArg Polynomial.C hp₃_monic.leadingCoeff
  rw [hfac, hp₃_one, mul_one]

/-- **Order-3 Karpelevič region (`prop:low-orders`, `eq:order-three`)**:
$\Theta_3 = \mathrm{conv}\{1, \xi, \bar\xi\} \cup [-1, -1/2]$ where $\xi = e^{2\pi i / 3}$. -/
theorem karpelevicSet_three :
    karpelevicSet 3 =
      convexHull ℝ ({(1 : ℂ), Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I),
        conj (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I))} : Set ℂ) ∪
      {z : ℂ | z.im = 0 ∧ z.re ∈ Set.Icc (-1 : ℝ) (-1 / 2)} := by
  obtain ⟨hξ_re, hξ_im, hξ_sq, hξ_cube⟩ := exp_two_pi_div_three_props
  ext μ
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem_triangle_three_iff]
  constructor
  · intro hμ
    have hnorm := norm_le_one_of_mem_karpelevicSet hμ
    by_cases him : μ.im = 0
    · have ⟨hlo, hhi⟩ := abs_le.mp ((Complex.abs_re_le_norm μ).trans hnorm)
      by_cases hge : -1 / 2 ≤ μ.re
      · exact Or.inl ⟨hge, hhi, by rw [him]; nlinarith⟩
      · exact Or.inr ⟨him, hlo, le_of_not_ge hge⟩
    · left
      have hre_le : μ.re ≤ 1 := (Complex.re_le_norm μ).trans hnorm
      rw [mem_karpelevicSet_iff_isRoot_charpoly] at hμ
      rcases hμ with ⟨A, hA, hroot⟩
      have hcp := charpoly_three_eq_of_nonreal_root hA him hroot
      have hdet_eq : (A.map Complex.ofReal).charpoly =
          (Matrix.scalar (Fin 3) Polynomial.X -
            (A.map Complex.ofReal).map Polynomial.C).det := rfl
      rw [hdet_eq, Matrix.det_fin_three] at hcp
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_sub] at hcp
      set a00 := A 0 0; set a01 := A 0 1; set a02 := A 0 2
      set a10 := A 1 0; set a11 := A 1 1; set a12 := A 1 2
      set a20 := A 2 0; set a21 := A 2 1; set a22 := A 2 2
      set t1 : ℂ := ((a00 + a11 + a22 : ℝ) : ℂ)
      set t2 : ℂ := ((a00 * a11 + a00 * a22 + a11 * a22 -
          a01 * a10 - a02 * a20 - a12 * a21 : ℝ) : ℂ)
      set t3 : ℂ := ((a00 * a12 * a21 + a01 * a10 * a22 + a02 * a11 * a20 -
          a00 * a11 * a22 - a01 * a12 * a20 - a02 * a10 * a21 : ℝ) : ℂ)
      have hlhs : (Polynomial.X - Polynomial.C (a00 : ℂ)) *
            (Polynomial.X - Polynomial.C (a11 : ℂ)) * (Polynomial.X - Polynomial.C (a22 : ℂ)) -
          (Polynomial.X - Polynomial.C (a00 : ℂ)) * -Polynomial.C (a12 : ℂ) *
            -Polynomial.C (a21 : ℂ) -
          -Polynomial.C (a01 : ℂ) * -Polynomial.C (a10 : ℂ) *
            (Polynomial.X - Polynomial.C (a22 : ℂ)) +
          -Polynomial.C (a01 : ℂ) * -Polynomial.C (a12 : ℂ) * -Polynomial.C (a20 : ℂ) +
          -Polynomial.C (a02 : ℂ) * -Polynomial.C (a10 : ℂ) * -Polynomial.C (a21 : ℂ) -
          -Polynomial.C (a02 : ℂ) * (Polynomial.X - Polynomial.C (a11 : ℂ)) *
            -Polynomial.C (a20 : ℂ) =
          Polynomial.X ^ 3 - Polynomial.C t1 * Polynomial.X ^ 2 +
            Polynomial.C t2 * Polynomial.X + Polynomial.C t3 := by
        dsimp only [t1, t2, t3]
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, map_add, map_sub,
          map_mul]
        ring
      have hrhs : (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C μ) *
          (Polynomial.X - Polynomial.C (conj μ)) =
          Polynomial.X ^ 3 - Polynomial.C (1 + μ + conj μ) * Polynomial.X ^ 2 +
            Polynomial.C (μ + conj μ + μ * conj μ) * Polynomial.X -
            Polynomial.C (μ * conj μ) := by
        simp only [map_add, map_mul, map_one]; ring
      rw [hlhs, hrhs] at hcp
      have htr_c : t1 = 1 + μ + conj μ := by
        have hc := congrArg (fun q : ℂ[X] ↦ q.coeff 2) hcp
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
        norm_num at hc; linear_combination -hc
      have he2_c : t2 = μ + conj μ + μ * conj μ := by
        have hc := congrArg (fun q : ℂ[X] ↦ q.coeff 1) hcp
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
        norm_num at hc; linear_combination hc
      have htr : a00 + a11 + a22 = 1 + 2 * μ.re := by
        have := congrArg Complex.re htr_c
        simp only [t1, Complex.ofReal_re, Complex.add_re, Complex.one_re, Complex.conj_re] at this
        linarith
      have he2 : a00 * a11 + a00 * a22 + a11 * a22 - a01 * a10 - a02 * a20 - a12 * a21 =
          2 * μ.re + μ.re ^ 2 + μ.im ^ 2 := by
        have := congrArg Complex.re he2_c
        simp only [t2, Complex.ofReal_re, Complex.add_re, Complex.conj_re, Complex.mul_re,
          Complex.conj_im, mul_neg, sub_neg_eq_add] at this
        linarith
      have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ nonneg_of_mem_rowStochastic hA
      have hdiag_le : a00 ^ 2 + a11 ^ 2 + a22 ^ 2 ≤ 1 + 2 * μ.re ^ 2 - 2 * μ.im ^ 2 := by
        have htr2 : a00 ^ 2 + a11 ^ 2 + a22 ^ 2 + 2 * (a01 * a10 + a02 * a20 + a12 * a21) =
            1 + 2 * μ.re ^ 2 - 2 * μ.im ^ 2 := by nlinarith [htr, he2]
        nlinarith [mul_nonneg (hnn 0 1) (hnn 1 0), mul_nonneg (hnn 0 2) (hnn 2 0),
          mul_nonneg (hnn 1 2) (hnn 2 1)]
      have hcs : (1 + 2 * μ.re) ^ 2 ≤ 3 * (a00 ^ 2 + a11 ^ 2 + a22 ^ 2) := by
        rw [← htr]
        nlinarith [sq_nonneg (a00 - a11), sq_nonneg (a00 - a22), sq_nonneg (a11 - a22)]
      exact ⟨by linarith [hnn 0 0, hnn 1 1, hnn 2 2], hre_le, by nlinarith⟩
  · rintro (⟨hlo, hhi, htri⟩ | ⟨him, hlo, hhi⟩)
    · set ξ := Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)
      have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have habs : |√3 * μ.im| ≤ 1 - μ.re := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by linarith), sq_abs]; nlinarith [hs3]
      set a := (2 * μ.re + 1) / 3
      set b := (1 - μ.re + √3 * μ.im) / 3
      set c := (1 - μ.re - √3 * μ.im) / 3
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith [(abs_le.mp habs).1]
      have hc : 0 ≤ c := by dsimp only [c]; linarith [(abs_le.mp habs).2]
      let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![a, b, c], ![c, a, b], ![b, c, a]]
      have hA : A ∈ Matrix.rowStochastic ℝ (Fin 3) := by
        rw [Matrix.mem_rowStochastic_iff_sum]
        refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [A, ha, hb, hc]
        · fin_cases i <;> simp [A, Fin.sum_univ_three] <;> dsimp only [a, b, c] <;> ring
      have hμ_comb : (a : ℂ) + (b : ℂ) * ξ + (c : ℂ) * ξ ^ 2 = μ := by
        rw [hξ_sq]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.conj_re, zero_mul, sub_zero]
          dsimp only [a, b, c, ξ]; rw [hξ_re]; ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.conj_im, zero_mul, add_zero, zero_add]
          dsimp only [a, b, c, ξ]; rw [hξ_im]
          have hcalc : (1 - μ.re + √3 * μ.im) / 3 * (√3 / 2) +
              (1 - μ.re - √3 * μ.im) / 3 * -(√3 / 2) = √3 ^ 2 / 3 * μ.im := by ring
          rw [hcalc, hs3]; ring
      refine ⟨A, hA, ![1, ξ, ξ ^ 2], fun h ↦ by simpa using congrFun h 0, ?_⟩
      ext i; fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, Pi.smul_apply,
          smul_eq_mul]
        change (a : ℂ) * 1 + (b : ℂ) * ξ + (c : ℂ) * ξ ^ 2 = μ * 1
        rw [mul_one, mul_one]; exact hμ_comb
      · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, Pi.smul_apply,
          smul_eq_mul]
        change (c : ℂ) * 1 + (a : ℂ) * ξ + (b : ℂ) * ξ ^ 2 = μ * ξ
        rw [← hμ_comb]; linear_combination (c : ℂ) * hξ_cube.symm
      · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, Pi.smul_apply,
          smul_eq_mul]
        change (b : ℂ) * 1 + (c : ℂ) * ξ + (a : ℂ) * ξ ^ 2 = μ * ξ ^ 2
        rw [← hμ_comb]; linear_combination ((b : ℂ) + (c : ℂ) * ξ) * hξ_cube.symm
    · exact karpelevicSet_mono (by omega : 2 ≤ 3)
        (by rw [karpelevicSet_two]; exact ⟨him, hlo, by linarith⟩)

private lemma isConsecutiveFareyPos_three_zero_third :
    IsConsecutiveFareyPos 3 0 (1 / 3) := by
  rw [isConsecutiveFareyPos_def, Rat.isConsecutiveFarey_iff, Rat.fareyFinset_three]
  refine ⟨⟨by simp, by simp, by norm_num, fun s hs ↦ ?_⟩, by norm_num, by norm_num⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma isConsecutiveFareyPos_three_third_half :
    IsConsecutiveFareyPos 3 (1 / 3) (1 / 2) := by
  rw [isConsecutiveFareyPos_def, Rat.isConsecutiveFarey_iff, Rat.fareyFinset_three]
  refine ⟨⟨by simp, by simp, by norm_num, fun s hs ↦ ?_⟩, by norm_num, by norm_num⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **Order-3 radial maximum (`prop:low-orders`)**: for every `θ ∈ [0, π]`,
`radialMax 3 θ = candidateModulus 3 θ` (taking the value `1` at `0`, `2π/3`, `π`,
`1 / (cos θ + √3 sin θ)` on `(0, 2π/3)`, and `-1 / (2 cos θ)` on `(2π/3, π)`). -/
theorem radialMax_three_eq {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    radialMax 3 θ = candidateModulus 3 θ := by
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos; have h2pi := Real.two_pi_pos
  have hR_one : ∀ φ : ℝ, φ ∈ Set.Icc 0 Real.pi →
      Complex.exp ((φ : ℂ) * Complex.I) ∈ karpelevicSet 3 →
      (∃ r ∈ fareyPos 3, (r : ℝ) = φ / (2 * Real.pi)) →
      radialMax 3 φ = candidateModulus 3 φ := by
    intro φ hφ hmem ⟨r, hr, hrx⟩
    rw [candidateModulus_eq_one_of_mem hφ.1 hφ.2 hr hrx]
    refine le_antisymm (radialMax_le_one 3 φ) ?_
    rw [← mem_karpelevicSet_iff_le_radialMax (by omega) zero_le_one φ]; simpa using hmem
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · exact hR_one 0 hθ (by simpa using one_mem_karpelevicSet (by omega))
      ⟨0, zero_mem_fareyPos (by omega), by simp⟩
  rcases eq_or_lt_of_le hθ.2 with rfl | hθpi
  · refine hR_one Real.pi hθ ?_
      ⟨1 / 2, one_half_mem_fareyPos (by omega), by push_cast; field_simp⟩
    rw [Complex.exp_pi_mul_I, karpelevicSet_three]; exact Or.inr ⟨by simp, by norm_num, by norm_num⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have haux_id : √3 * Real.sin θ + 3 * Real.cos θ = 2 * √3 * Real.sin (θ + Real.pi / 3) := by
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have : 2 * √3 * (Real.sin θ * (1 / 2) + Real.cos θ * (√3 / 2)) =
        √3 * Real.sin θ + √3 ^ 2 * Real.cos θ := by ring
    rw [this, hs3]
  rcases lt_trichotomy θ (2 * Real.pi / 3) with hθ_lt | rfl | hθ_gt
  · have hden_pos : 0 < Real.cos θ + √3 * Real.sin θ := by
      rw [show Real.cos θ + √3 * Real.sin θ = 2 * Real.sin (θ + Real.pi / 6) by
        rw [Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring]
      exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have haux_pos : 0 < √3 * Real.sin θ + 3 * Real.cos θ := by
      rw [haux_id]; exact mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    set ρ₀ := 1 / (Real.cos θ + √3 * Real.sin θ)
    have hρ₀_pos : 0 < ρ₀ := one_div_pos.mpr hden_pos
    have hR_eq : radialMax 3 θ = ρ₀ := by
      have hmem_iff : ∀ r : ℝ, 0 ≤ r →
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ karpelevicSet 3 ↔ r ≤ ρ₀) := by
        intro r hr
        rw [karpelevicSet_three, Set.mem_union, mem_triangle_three_iff]
        simp only [Set.mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
        constructor
        · rintro (⟨_, hre1, htri⟩ | ⟨him0, hlo, _⟩)
          · have habs : |√3 * (r * Real.sin θ)| ≤ 1 - r * Real.cos θ := by
              rw [← sq_le_sq₀ (abs_nonneg _) (by linarith), sq_abs]; nlinarith [hs3]
            exact (le_div_iff₀ hden_pos).mpr (by linarith [(abs_le.mp habs).2])
          · have hr0 : r = 0 := (mul_eq_zero.mp him0).resolve_right hsin_pos.ne'
            rw [hr0, zero_mul] at hlo; linarith
        · intro hle; left
          have h1 : r * (Real.cos θ + √3 * Real.sin θ) ≤ 1 := (le_div_iff₀ hden_pos).mp hle
          refine ⟨by nlinarith, by nlinarith [mul_nonneg hr hsin_pos.le], ?_⟩
          have habs : |√3 * (r * Real.sin θ)| ≤ 1 - r * Real.cos θ :=
            abs_le.mpr ⟨by nlinarith [mul_nonneg hr hsin_pos.le], by linarith⟩
          have := (sq_le_sq₀ (abs_nonneg _)
            (by nlinarith [mul_nonneg hr hsin_pos.le] : 0 ≤ 1 - r * Real.cos θ)).mpr habs
          rw [sq_abs] at this; nlinarith [hs3]
      refine le_antisymm ((hmem_iff _ (radialMax_nonneg 3 θ)).mp
        (radialMax_mul_exp_mem_karpelevicSet (by omega) θ))
        ((mem_karpelevicSet_iff_le_radialMax (by omega) hρ₀_pos.le θ).mp
          ((hmem_iff ρ₀ hρ₀_pos.le).mpr le_rfl))
    have hK_eq : candidateModulus 3 θ = ρ₀ := by
      have hlo : ((0 : ℚ) : ℝ) < θ / (2 * Real.pi) := by
        rw [Rat.cast_zero]; exact div_pos hθ0 h2pi
      have hhi : θ / (2 * Real.pi) < ((1 / 3 : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, div_lt_div_iff₀ h2pi (by norm_num)]
        linarith
      have hmod := candidateModulus_eq_of_between (by omega)
        isConsecutiveFareyPos_three_zero_third hlo hhi
      dsimp only at hmod
      rw [orientFareyPair_of_le (by norm_num : (0 : ℚ).den ≤ (1 / 3 : ℚ).den)] at hmod
      dsimp only at hmod
      rw [show 2 * Real.pi * (θ / (2 * Real.pi)) = θ by field_simp [h2pi.ne'],
        show (0 : ℚ).num = 0 by norm_num, show (0 : ℚ).den = 1 by norm_num,
        show (1 / 3 : ℚ).num = 1 by norm_num, show (1 / 3 : ℚ).den = 3 by norm_num,
        show arcM 3 1 = 3 by rw [arcM_def],
        show arcA 1 0 θ = θ by rw [arcA_def]; simp,
        show arcB 3 3 1 θ = 2 * Real.pi / 3 - θ by rw [arcB_def]; push_cast; ring] at hmod
      rw [hmod, candidateRoot_eq_iff (by omega) (by omega) (by omega) hθ0 (by linarith)
        (by linarith) hρ₀_pos.le, radialEqLHS_def, Nat.cast_ofNat,
        div_self (by norm_num : (3 : ℝ) ≠ 0), Real.rpow_one, pow_one, Real.sin_sub,
        sin_two_pi_div_three_eq, cos_two_pi_div_three_eq,
        show θ + (2 * Real.pi / 3 - θ) = 2 * Real.pi / 3 by ring, sin_two_pi_div_three_eq]
      dsimp only [ρ₀]
      have : 1 / (Real.cos θ + √3 * Real.sin θ) * Real.sin θ +
          1 / (Real.cos θ + √3 * Real.sin θ) * (√3 / 2 * Real.cos θ - -1 / 2 * Real.sin θ) =
          (√3 / 2) * ((Real.cos θ + √3 * Real.sin θ) / (Real.cos θ + √3 * Real.sin θ)) := by
        field_simp [hden_pos.ne']; nlinarith [hs3]
      rw [this, div_self hden_pos.ne', mul_one]
    rw [hR_eq, hK_eq]
  · refine hR_one (2 * Real.pi / 3) hθ ?_
      ⟨1 / 3, mem_fareyPos_iff.mpr ⟨by rw [Rat.fareyFinset_three]; simp, by norm_num⟩,
        by push_cast; field_simp⟩
    rw [karpelevicSet_three]; left
    rw [show ((2 * Real.pi / 3 : ℝ) : ℂ) = (2 * Real.pi / 3 : ℂ) by push_cast; rfl]
    exact subset_convexHull _ _ (by simp)
  · have hcos_neg : Real.cos θ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have haux_neg : √3 * Real.sin θ + 3 * Real.cos θ < 0 := by
      rw [haux_id]
      have hsin_neg : Real.sin (θ + Real.pi / 3) < 0 := by
        rw [show θ + Real.pi / 3 = (θ - 2 * Real.pi / 3) + Real.pi by ring, Real.sin_add_pi,
          neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact mul_neg_of_pos_of_neg (by positivity) hsin_neg
    set ρ₀ := -1 / (2 * Real.cos θ)
    have hρ₀_pos : 0 < ρ₀ := div_pos_of_neg_of_neg (by norm_num) (by linarith)
    have hR_eq : radialMax 3 θ = ρ₀ := by
      have hmem_iff : ∀ r : ℝ, 0 ≤ r →
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ karpelevicSet 3 ↔ r ≤ ρ₀) := by
        intro r hr
        rw [karpelevicSet_three, Set.mem_union, mem_triangle_three_iff]
        simp only [Set.mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
        constructor
        · rintro (⟨hlo, _, _⟩ | ⟨him0, hlo, _⟩)
          · dsimp only [ρ₀]; rw [le_div_iff_of_neg (by linarith)]; linarith
          · have hr0 : r = 0 := (mul_eq_zero.mp him0).resolve_right hsin_pos.ne'
            rw [hr0, zero_mul] at hlo; linarith
        · intro hle; left
          have h1 : -1 / 2 ≤ r * Real.cos θ := by
            dsimp only [ρ₀] at hle; linarith [(le_div_iff_of_neg (by linarith)).mp hle]
          refine ⟨h1, by nlinarith, ?_⟩
          have habs : |√3 * (r * Real.sin θ)| ≤ 1 - r * Real.cos θ :=
            abs_le.mpr ⟨by nlinarith [mul_nonneg hr hsin_pos.le], by nlinarith⟩
          have := (sq_le_sq₀ (abs_nonneg _) (by nlinarith : 0 ≤ 1 - r * Real.cos θ)).mpr habs
          rw [sq_abs] at this; nlinarith [hs3]
      refine le_antisymm ((hmem_iff _ (radialMax_nonneg 3 θ)).mp
        (radialMax_mul_exp_mem_karpelevicSet (by omega) θ))
        ((mem_karpelevicSet_iff_le_radialMax (by omega) hρ₀_pos.le θ).mp
          ((hmem_iff ρ₀ hρ₀_pos.le).mpr le_rfl))
    have hK_eq : candidateModulus 3 θ = ρ₀ := by
      have hlo : ((1 / 3 : ℚ) : ℝ) < θ / (2 * Real.pi) := by
        rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, div_lt_div_iff₀ (by norm_num) h2pi]
        linarith
      have hhi : θ / (2 * Real.pi) < ((1 / 2 : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, div_lt_div_iff₀ h2pi (by norm_num)]
        linarith
      have hmod := candidateModulus_eq_of_between (by omega)
        isConsecutiveFareyPos_three_third_half hlo hhi
      dsimp only at hmod
      rw [orientFareyPair_of_lt (by norm_num : (1 / 2 : ℚ).den < (1 / 3 : ℚ).den)] at hmod
      dsimp only at hmod
      rw [show 2 * Real.pi * (1 - θ / (2 * Real.pi)) = 2 * Real.pi - θ by field_simp [h2pi.ne'],
        show (1 - (1 / 2 : ℚ)).num = 1 by norm_num, show (1 - (1 / 2 : ℚ)).den = 2 by norm_num,
        show (1 - (1 / 3 : ℚ)).num = 2 by norm_num, show (1 - (1 / 3 : ℚ)).den = 3 by norm_num,
        show arcM 3 2 = 1 by rw [arcM_def],
        show arcA 2 1 (2 * Real.pi - θ) = 2 * Real.pi - 2 * θ by rw [arcA_def]; push_cast; ring,
        show arcB 1 3 2 (2 * Real.pi - θ) = 3 * θ - 2 * Real.pi by rw [arcB_def]; push_cast; ring]
        at hmod
      rw [hmod, candidateRoot_eq_iff (by omega) (by omega) (by omega) (by linarith) (by linarith)
        (by linarith) hρ₀_pos.le, radialEqLHS_def, Nat.cast_one, div_one, Real.rpow_natCast,
        show (2 * Real.pi - 2 * θ) + (3 * θ - 2 * Real.pi) = θ by ring]
      have hs1 : Real.sin (2 * Real.pi - 2 * θ) = -Real.sin (2 * θ) := by
        rw [show 2 * Real.pi - 2 * θ = -(2 * θ) + 2 * Real.pi by ring, Real.sin_add_two_pi,
          Real.sin_neg]
      have hs3t : Real.sin (3 * θ) = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) := by
        rw [Real.sin_three_mul]
        have := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      rw [hs1, Real.sin_sub_two_pi, Real.sin_two_mul, hs3t]
      dsimp only [ρ₀]; field_simp [hcos_neg.ne]; ring
    rw [hR_eq, hK_eq]

/-- Left limit of the order-3 radial maximum at `π`: $\lim_{\theta \uparrow \pi} R_3(\theta) = 1/2$.
-/
theorem tendsto_radialMax_three_pi :
    Filter.Tendsto (radialMax 3) (𝓝[<] Real.pi) (𝓝 (1 / 2)) := by
  refine tendsto_candidateModulus_three_pi.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
  exact (radialMax_three_eq ⟨hθ.1.le, hθ.2.le⟩).symm

/-- **Order-3 vs order-4 comparison (`prop:low-orders`)**: `R_3(θ) ≤ K_4(θ)` for all
`θ ∈ [0, π]`. -/
theorem radialMax_three_le_candidateModulus_four {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    radialMax 3 θ ≤ candidateModulus 4 θ := by
  rw [radialMax_three_eq hθ]
  have h2pi := Real.two_pi_pos; set x := θ / (2 * Real.pi)
  have hθ_eq : 2 * Real.pi * x = θ := by dsimp only [x]; field_simp [h2pi.ne']
  have hx0 : 0 ≤ x := div_nonneg hθ.1 h2pi.le
  have hx1 : x ≤ 1 / 2 := by rw [div_le_div_iff₀ h2pi (by norm_num)]; linarith [hθ.2]
  have hmem4 : ∀ r : ℚ, r ∈ fareyPos 4 → (r : ℝ) = x →
      candidateModulus 3 θ ≤ candidateModulus 4 θ := fun r hr hrx ↦ by
    rw [candidateModulus_eq_one_of_mem hθ.1 hθ.2 hr hrx]; exact candidateModulus_le_one 3 θ
  rcases eq_or_lt_of_le hx0 with hx_eq0 | hx_pos
  · exact hmem4 0 (zero_mem_fareyPos (by omega)) (by simpa using hx_eq0)
  rcases eq_or_lt_of_le hx1 with hx_eq_half | hx_lt_half
  · exact hmem4 (1 / 2) (one_half_mem_fareyPos (by omega)) (by push_cast; linarith)
  have hmed : Rat.mediant (0 : ℚ) (1 / 3) = 1 / 4 := by
    apply Rat.ext
    · have := isConsecutiveFareyPos_three_zero_third.1.mediant_num; norm_num at this ⊢; exact this
    · have := isConsecutiveFareyPos_three_zero_third.1.mediant_den; norm_num at this ⊢; exact this
  rcases lt_trichotomy x (1 / 3 : ℝ) with hx_lt3 | hx_eq3 | hx_gt3
  · rcases lt_trichotomy x (1 / 4 : ℝ) with hx_lt4 | hx_eq4 | hx_gt4
    · rw [← hθ_eq]
      exact (candidateModulus_positive_mediant le_rfl isConsecutiveFareyPos_three_zero_third
        (by norm_num) (Or.inl ⟨by simpa using hx_pos, by rw [hmed]; push_cast; exact hx_lt4⟩)).le
    · refine hmem4 (1 / 4) (mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr
        ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩) (by push_cast; linarith)
    · rw [← hθ_eq]
      exact (candidateModulus_positive_mediant le_rfl isConsecutiveFareyPos_three_zero_third
        (by norm_num)
        (Or.inr ⟨by rw [hmed]; push_cast; exact hx_gt4, by push_cast; exact hx_lt3⟩)).le
  · exact hmem4 (1 / 3) (fareyPos_subset_of_le (by omega : 3 ≤ 4)
      (mem_fareyPos_iff.mpr ⟨by rw [Rat.fareyFinset_three]; simp, by norm_num⟩))
      (by push_cast; linarith)
  · have hcons3 := isConsecutiveFareyPos_three_third_half
    have hcons4 : IsConsecutiveFareyPos 4 (1 / 3) (1 / 2) := by
      have hf3 : (1 / 3 : ℚ) ∈ fareyPos 3 :=
        mem_fareyPos_iff.mpr ⟨by rw [Rat.fareyFinset_three]; simp, by norm_num⟩
      have hg3 : (1 / 2 : ℚ) ∈ fareyPos 3 := one_half_mem_fareyPos (by omega)
      have hdet := (isConsecutiveFareyPos_iff_det_and_den_sum hf3 hg3).mp hcons3 |>.1
      exact (isConsecutiveFareyPos_iff_det_and_den_sum
        (fareyPos_subset_of_le (by omega) hf3) (fareyPos_subset_of_le (by omega) hg3)).mpr
        ⟨hdet, by norm_num⟩
    have hfx : ((1 / 3 : ℚ) : ℝ) < x := by push_cast; exact hx_gt3
    have hxg : x < ((1 / 2 : ℚ) : ℝ) := by push_cast; exact hx_lt_half
    have hmod3 := candidateModulus_eq_of_between (by omega) hcons3 hfx hxg
    have hmod4 := candidateModulus_eq_of_between (by omega) hcons4 hfx hxg
    have hspec := orientFareyPair_spec (by omega) hcons3 hfx hxg
    have hbud := angle_budget (by omega) hcons3 hfx hxg
    dsimp only at hmod3 hmod4 hspec hbud
    have hden_eq : (orientFareyPair (1 / 3) (1 / 2) x).2.1 = 2 := by
      rw [orientFareyPair_of_lt (by norm_num : (1 / 2 : ℚ).den < (1 / 3 : ℚ).den)]; norm_num
    have hm_inc : arcM 4 (orientFareyPair (1 / 3) (1 / 2) x).2.1 =
        arcM 3 (orientFareyPair (1 / 3) (1 / 2) x).2.1 + 1 := by rw [hden_eq, arcM_def, arcM_def]
    rw [hmod3, hmod4, hm_inc]
    exact (add_factor_strict_lt hspec.1 hspec.2.1 hspec.2.2.2.2.2.1
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1
      hbud.2.2.2.2.2.1).le

end Papers.arxiv_2609_26058
