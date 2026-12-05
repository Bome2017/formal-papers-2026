module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Pino Carmona, "Cylindrical
   generalized Ricci solitons in three dimensions", arXiv:2606.03983,
   https://arxiv.org/abs/2606.03983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Axis Smoothness Conditions and Symmetry Normalization for Cylindrical Solitons

This module formalizes Section 2.2 (`Lemma 2.2`) and Section 3.4 of Miguel Pino Carmona,
*Cylindrical generalized Ricci solitons in three dimensions* (`arXiv:2606.03983`):

1. **Hadamard's odd/even smooth factorization**: Any smooth even function `g : ℝ → ℝ` factors as
   `g t = g_tilde (t ^ 2)` for a smooth `g_tilde : ℝ → ℝ` (constructed via `Real.sqrt` and a
   Borel half-line extension), and any smooth odd function `g : ℝ → ℝ` vanishes at `0` and
   factors as `g t = t * g_tilde (t ^ 2)` with `g_tilde 0 = deriv g 0`.
2. **Smooth extension across the `z`-axis (`Lemma 2.2`)**: Compatibility conditions
   `AxisMetricSmoothCond`, `AxisThreeFormSmoothCond`, and `AxisPotentialSmoothCond` for
   diagonal cylindrical ansätze `g = dt² + φ(t)² dθ² + ψ(t)² dz²`, `H = h(t) dt ∧ dθ ∧ dz`, and
   `f = f(t)` to extend smoothly across `t = 0` in Cartesian coordinates `(x, y, z)`, together
   with both sufficiency (explicit smooth Cartesian Riemannian metric, `3`-form, and potential
   pulling back along cylindrical coordinates) and necessity.
3. **Symmetry reduction and normalization (`Section 3.4`)**: Invariance of the reduced
   Einstein–dilaton ODE system under homothety + radial rescaling, potential shift, and
   orientation reversal, and reduction of any smooth diagonal cylindrical solution with `k ≠ 0`
   and `ψ 0 > 0` to the normalized initial conditions at `t = 0`.
-/

@[expose] public section

open Set Filter MeasureTheory Topology TauCeti Bundle
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2606_03983

/-! ### Part 1: Borel Half-Line Extension and Hadamard Odd/Even Factorization -/

/-- Smooth bump `ρ(x)` on `ℝ` equal to `1` for `|x| ≤ 1/2` and `0` for `|x| ≥ 1`. -/
private def borelBump (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * x ^ 2)

private theorem contDiff_borelBump : ContDiff ℝ ∞ borelBump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

private theorem borelBump_eq_one {x : ℝ} (hx : |x| ≤ 1 / 2) : borelBump x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have hsq : x ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
    linarith)

private theorem borelBump_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : borelBump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have hsq : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith)

private theorem iteratedDeriv_borelBump_bound (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv j borelBump x| ≤ M := by
  have hcont : Continuous (iteratedDeriv j borelBump) :=
    contDiff_borelBump.continuous_iteratedDeriv j (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  refine ⟨max M 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ 1
  · have hMx : |iteratedDeriv j borelBump x| ≤ M := by
      simpa [Real.norm_eq_abs] using hM x (abs_le.mp hx)
    exact hMx.trans (le_max_left _ _)
  · push Not at hx
    have hev : borelBump =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact borelBump_eq_zero hy.le
    rw [hev.iteratedDeriv_eq j]
    cases j <;> simp

/-- Successive right-hand derivatives of `q` on `[0, ∞)`. -/
private def halfLineDeriv (q : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (fun f ↦ derivWithin f (Set.Ici 0))^[n] q

private theorem contDiffOn_halfLineDeriv {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q (Set.Ici 0)) (n : ℕ) :
    ContDiffOn ℝ ∞ (halfLineDeriv q n) (Set.Ici 0) := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    rw [halfLineDeriv, Function.iterate_succ_apply', ← halfLineDeriv]
    exact ih.derivWithin (uniqueDiffOn_Ici 0) le_rfl

/-- Scaling parameter `λ_n = 2 + |q^{(n)}(0)|` for Borel summation. -/
private def borelScale (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 + |c n|

private theorem two_le_borelScale (c : ℕ → ℝ) (n : ℕ) : 2 ≤ borelScale c n := by
  unfold borelScale; linarith [abs_nonneg (c n)]

private theorem borelScale_pos (c : ℕ → ℝ) (n : ℕ) : 0 < borelScale c n := by
  linarith [two_le_borelScale c n]

/-- `n`-th Borel Taylor-cutoff term `(c_n / n!) s^n ρ(λ_n s)`. -/
private def borelTerm (c : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (c n / (n.factorial : ℝ)) * s ^ n * borelBump (borelScale c n * s)

private theorem contDiff_borelTerm (c : ℕ → ℝ) (n : ℕ) : ContDiff ℝ ∞ (borelTerm c n) :=
  (contDiff_const.mul (contDiff_id.pow n)).mul
    (contDiff_borelBump.comp (contDiff_const.mul contDiff_id))

private theorem iteratedDeriv_borelTerm_zero (c : ℕ → ℝ) (m n : ℕ) :
    iteratedDeriv m (borelTerm c n) 0 = if n = m then c m else 0 := by
  have hpos : 0 < (2 * borelScale c n)⁻¹ := inv_pos.mpr (by linarith [borelScale_pos c n])
  have hev : borelTerm c n =ᶠ[𝓝 (0 : ℝ)] fun s ↦ (c n / (n.factorial : ℝ)) * s ^ n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have h1 : |borelScale c n * s| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (borelScale_pos c n)]
      have hmul := mul_le_mul_of_nonneg_left hs.le (borelScale_pos c n).le
      have hcalc : borelScale c n * (2 * borelScale c n)⁻¹ = 1 / 2 := by
        field_simp [(borelScale_pos c n).ne']
      linarith
    simp [borelTerm, borelBump_eq_one h1]
  rw [hev.iteratedDeriv_eq m]
  have hmul : (fun s : ℝ ↦ (c n / (n.factorial : ℝ)) * s ^ n) =
      fun s ↦ s ^ n * (c n / (n.factorial : ℝ)) := by ext s; ring
  rw [hmul, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  split_ifs with h1
  · subst m; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  · omega
  · omega
  · simp

private theorem norm_iteratedFDeriv_borelTerm_le (c : ℕ → ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ m + 1, ∀ s : ℝ,
      ‖iteratedFDeriv ℝ m (borelTerm c n) s‖ ≤ C * ((n : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (n - m - 1)) := by
  choose M hM0 hM_bound using iteratedDeriv_borelBump_bound
  let Mmax := ∑ j ∈ Finset.range (m + 1), M j
  have hMmax0 : 0 ≤ Mmax := Finset.sum_nonneg fun j _ ↦ hM0 j
  have hBump_all : ∀ j ≤ m, ∀ x : ℝ, |iteratedDeriv j borelBump x| ≤ Mmax := fun j hj x ↦
    (hM_bound j x).trans
      (Finset.single_le_sum (fun i _ ↦ hM0 i) (Finset.mem_range.mpr (by omega)))
  let C := (m + 1 : ℝ) * (m.factorial : ℝ) * Mmax
  refine ⟨C, by positivity, fun n hn s ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  set lam := borelScale c n
  have hlam : 2 ≤ lam := two_le_borelScale c n
  have hlam_pos : 0 < lam := borelScale_pos c n
  by_cases hs : lam⁻¹ < |s|
  · have hev : borelTerm c n =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with y hy
      have hy1 : 1 ≤ |lam * y| := by
        rw [abs_mul, abs_of_pos hlam_pos]
        simpa [mul_inv_cancel₀ hlam_pos.ne'] using mul_le_mul_of_nonneg_left hy.le hlam_pos.le
      dsimp only [borelTerm]
      rw [show borelScale c n * y = lam * y from rfl, borelBump_eq_zero hy1]
      ring
    have h0 : iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := by cases m <;> simp
    rw [hev.iteratedDeriv_eq m, h0, abs_zero]
    positivity
  · push Not at hs
    have hfn : borelTerm c n =
        (fun x : ℝ ↦ (c n / (n.factorial : ℝ)) * x ^ n) *
          (fun x : ℝ ↦ borelBump (lam * x)) := rfl
    have hf1_cd : ContDiffAt ℝ m (fun x : ℝ ↦ (c n / (n.factorial : ℝ)) * x ^ n) s :=
      ((contDiff_const.mul (contDiff_id.pow n)).of_le le_top).contDiffAt
    have hf2_cd : ContDiffAt ℝ m (fun x : ℝ ↦ borelBump (lam * x)) s :=
      ((contDiff_borelBump.comp (contDiff_const.mul contDiff_id)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [hfn, iteratedDeriv_mul hf1_cd hf2_cd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range (m + 1),
        |(m.choose j : ℝ) * iteratedDeriv j (fun x : ℝ ↦ (c n / (n.factorial : ℝ)) * x ^ n) s *
          iteratedDeriv (m - j) (fun x : ℝ ↦ borelBump (lam * x)) s| ≤
          (m.factorial : ℝ) * Mmax * ((n : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (n - m - 1)) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 : iteratedDeriv j (fun x : ℝ ↦ (c n / (n.factorial : ℝ)) * x ^ n) s =
          (c n / (n.factorial : ℝ)) * (n.descFactorial j : ℝ) * s ^ (n - j) := by
        have hswap : (fun x : ℝ ↦ (c n / (n.factorial : ℝ)) * x ^ n) =
            fun x ↦ x ^ n * (c n / (n.factorial : ℝ)) := by ext x; ring
        rw [hswap, iteratedDeriv_mul_const_field, iteratedDeriv_pow]; ring
      have h2 : iteratedDeriv (m - j) (fun x : ℝ ↦ borelBump (lam * x)) s =
          lam ^ (m - j) * iteratedDeriv (m - j) borelBump (lam * s) :=
        congrFun (iteratedDeriv_comp_const_mul
          (contDiff_borelBump.of_le (WithTop.coe_le_coe.mpr le_top)) lam) s
      have hnf : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have hnd : |(n.descFactorial j : ℝ)| = (n.descFactorial j : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [h1, h2, abs_mul, abs_mul, abs_div, hnf, hnd, abs_pow, abs_mul, abs_pow,
        abs_of_pos hlam_pos]
      have hchoose : (m.choose j : ℝ) ≤ (m.factorial : ℝ) := by
        have h1' := Nat.choose_mul_factorial_mul_factorial hjm
        have h2' : 1 ≤ j.factorial * (m - j).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        exact_mod_cast (by nlinarith : m.choose j ≤ m.factorial)
      have hcn : |c n| / (n.factorial : ℝ) ≤ lam := by
        have h1' : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        have hdiv : |c n| / (n.factorial : ℝ) ≤ |c n| := by
          simpa using div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one h1'
        exact hdiv.trans (by dsimp only [lam, borelScale]; linarith)
      have hdesc : (n.descFactorial j : ℝ) ≤ (n : ℝ) ^ m := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        exact (by exact_mod_cast Nat.descFactorial_le_pow n j :
          (n.descFactorial j : ℝ) ≤ (n : ℝ) ^ j).trans (pow_le_pow_right₀ hn1 hjm)
      have hspow : |s| ^ (n - j) ≤ lam⁻¹ ^ (n - j) :=
        pow_le_pow_left₀ (abs_nonneg _) hs (n - j)
      have hbump : |iteratedDeriv (m - j) borelBump (lam * s)| ≤ Mmax :=
        hBump_all (m - j) (by omega) (lam * s)
      have hlam_comb : lam * (lam⁻¹ ^ (n - j) * lam ^ (m - j)) ≤ (2 : ℝ)⁻¹ ^ (n - m - 1) := by
        rw [show n - j = (n - m - 1) + 1 + (m - j) by omega, pow_add, pow_add, pow_one]
        have hcancel1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_pos.ne'
        have hcancel2 : lam⁻¹ ^ (m - j) * lam ^ (m - j) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hlam_pos.ne', one_pow]
        have hrew : lam * (lam⁻¹ ^ (n - m - 1) * lam⁻¹ * lam⁻¹ ^ (m - j) * lam ^ (m - j)) =
            lam⁻¹ ^ (n - m - 1) := by
          linear_combination lam⁻¹ ^ (n - m - 1) * hcancel1 +
            (lam * lam⁻¹ * lam⁻¹ ^ (n - m - 1)) * hcancel2
        rw [hrew]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hlam) (n - m - 1)
      have hstep1 : (m.choose j : ℝ) *
            (|c n| / (n.factorial : ℝ) * (n.descFactorial j : ℝ) * |s| ^ (n - j)) *
            (lam ^ (m - j) * |iteratedDeriv (m - j) borelBump (lam * s)|) ≤
          (m.factorial : ℝ) * (lam * (n : ℝ) ^ m * lam⁻¹ ^ (n - j)) *
            (lam ^ (m - j) * Mmax) := by gcongr
      refine hstep1.trans ?_
      rw [show (m.factorial : ℝ) * (lam * (n : ℝ) ^ m * lam⁻¹ ^ (n - j)) *
          (lam ^ (m - j) * Mmax) = (m.factorial : ℝ) * Mmax *
          ((n : ℝ) ^ m * (lam * (lam⁻¹ ^ (n - j) * lam ^ (m - j)))) by ring]
      gcongr
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simp [C, Finset.sum_const, Finset.card_range]; ring

private theorem summable_pow_mul_half_pow_sub (m : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (n - m - 1) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one m (by norm_num : ‖(2 : ℝ)⁻¹‖ < 1)
  have hshift : Summable fun k : ℕ ↦ ((k + m + 1 : ℕ) : ℝ) ^ m * (2 : ℝ)⁻¹ ^ k := by
    refine (((summable_nat_add_iff (m + 1)).mpr h1).mul_left ((2 : ℝ) ^ (m + 1))).congr fun k ↦ ?_
    rw [pow_add (2 : ℝ)⁻¹ k (m + 1), mul_comm (2⁻¹ ^ k), ← mul_assoc, ← mul_assoc,
      mul_comm ((2 : ℝ) ^ (m + 1)), mul_assoc _ ((2 : ℝ) ^ (m + 1)), ← mul_pow]
    norm_num; ring
  rw [← summable_nat_add_iff (m + 1)]
  refine hshift.congr fun k ↦ ?_
  rw [show k + (m + 1) - m - 1 = k by omega, add_assoc]

private theorem contDiff_borelSum (c : ℕ → ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ ∑' n : ℕ, borelTerm c n s) := by
  choose C hC0 hC_bound using fun m ↦ norm_iteratedFDeriv_borelTerm_le c m
  refine contDiff_tsum_of_eventually (f := borelTerm c)
    (v := fun m n ↦ C m * ((n : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (n - m - 1)))
    (fun n ↦ contDiff_borelTerm c n)
    (fun m _ ↦ (summable_pow_mul_half_pow_sub m).mul_left (C m)) (fun m _ ↦ ?_)
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Iio (m + 1)).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hn
  rcases hn with ⟨s, hs⟩
  by_contra hge
  linarith [hC_bound m n (Nat.not_lt.mp (by simpa using hge)) s]

private theorem contDiff_borelTerm_nat (c : ℕ → ℝ) (n m : ℕ) :
    ContDiff ℝ m (borelTerm c n) :=
  (contDiff_borelTerm c n).of_le (WithTop.coe_le_coe.mpr le_top)

private theorem iteratedDeriv_borelSum_zero (c : ℕ → ℝ) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ ↦ ∑' n : ℕ, borelTerm c n s) 0 = c m := by
  choose C hC0 hC_bound using fun k ↦ norm_iteratedFDeriv_borelTerm_le c k
  have hsplit : (fun s : ℝ ↦ ∑' n : ℕ, borelTerm c n s) =
      (fun s : ℝ ↦ ∑ n ∈ Finset.range (m + 1), borelTerm c n s) +
        (fun s : ℝ ↦ ∑' k : ℕ, borelTerm c (k + (m + 1)) s) := by
    ext s
    refine (Summable.sum_add_tsum_nat_add (m + 1) ?_).symm
    refine Summable.of_norm_bounded_eventually
      ((summable_pow_mul_half_pow_sub 0).mul_left (C 0)) ?_
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    exact ⟨1, fun n hn ↦ by simpa only [norm_iteratedFDeriv_zero] using hC_bound 0 n hn s⟩
  have hbound : ∀ (k : ℕ) (i : ℕ) (s : ℝ), (k : ℕ∞) ≤ m →
      ‖iteratedFDeriv ℝ k (borelTerm c (i + (m + 1))) s‖ ≤
        C k * (((i + (m + 1) : ℕ) : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (i + (m + 1) - k - 1)) :=
    fun k i s hk ↦ hC_bound k (i + (m + 1)) (by have : k ≤ m := WithTop.coe_le_coe.mp hk; omega) s
  have hsum : ∀ k : ℕ, (k : ℕ∞) ≤ m → Summable fun i : ℕ ↦
      C k * (((i + (m + 1) : ℕ) : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (i + (m + 1) - k - 1)) := fun k _ ↦
    ((summable_nat_add_iff (m + 1)).mpr (summable_pow_mul_half_pow_sub k)).mul_left (C k)
  have htail_cont : ContDiff ℝ m (fun s : ℝ ↦ ∑' k : ℕ, borelTerm c (k + (m + 1)) s) :=
    contDiff_tsum (fun k ↦ contDiff_borelTerm_nat c (k + (m + 1)) m) hsum hbound
  have hfin_cont : ContDiff ℝ m (fun s : ℝ ↦ ∑ n ∈ Finset.range (m + 1), borelTerm c n s) :=
    ContDiff.sum fun n _ ↦ contDiff_borelTerm_nat c n m
  rw [hsplit, iteratedDeriv_add hfin_cont.contDiffAt htail_cont.contDiffAt,
    iteratedDeriv_fun_sum (fun n _ ↦ (contDiff_borelTerm_nat c n m).contDiffAt)]
  have hfin_val : ∑ n ∈ Finset.range (m + 1), iteratedDeriv m (borelTerm c n) 0 = c m := by
    simp_rw [iteratedDeriv_borelTerm_zero]
    rw [Finset.sum_ite_eq' (Finset.range (m + 1)) m (fun _ ↦ c m)]; simp
  have htail_val : iteratedDeriv m (fun s : ℝ ↦ ∑' k : ℕ, borelTerm c (k + (m + 1)) s) 0 = 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDeriv_tsum (fun k ↦ contDiff_borelTerm_nat c (k + (m + 1)) m) hsum hbound le_rfl]
    have h0 : ∀ k : ℕ, iteratedFDeriv ℝ m (borelTerm c (k + (m + 1))) 0 = 0 := by
      intro k
      apply ContinuousMultilinearMap.ext
      intro v
      have hterm0 : iteratedDeriv m (borelTerm c (k + (m + 1))) 0 = 0 := by
        rw [iteratedDeriv_borelTerm_zero, ite_eq_right (fun h ↦ by omega)]
      have hv : v = fun i ↦ v i • (1 : ℝ) :=
        funext fun i ↦ ((smul_eq_mul (v i) 1).trans (mul_one _)).symm
      rw [hv, ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv]
      simp [hterm0]
    simp [h0]
  rw [hfin_val, htail_val, add_zero]

/-- Pasting a `C^∞` function `S` on `(-∞, 0)` with a `C^∞` function `q` on `[0, ∞)` whose
derivatives of all orders match at `0` yields a `C^∞` function on `ℝ`. -/
private theorem contDiffNat_halfLineGlue :
    ∀ (n : ℕ) {S q : ℝ → ℝ},
      ContDiff ℝ ∞ S → ContDiffOn ℝ ∞ q (Set.Ici 0) →
      (∀ m : ℕ, iteratedDeriv m S 0 = halfLineDeriv q m 0) →
      ContDiff ℝ n (fun s : ℝ ↦ if 0 ≤ s then q s else S s)
  | 0, S, q, hS, hq, hmatch => by
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    have h0 : S 0 = q 0 := by simpa [halfLineDeriv] using hmatch 0
    refine continuous_iff_continuousAt.mpr fun s ↦ ?_
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · refine hS.continuous.continuousAt.congr ?_
      filter_upwards [isOpen_Iio.mem_nhds hs_neg] with x hx; simp [not_le.mpr hx]
    · have hright : ContinuousWithinAt (fun x : ℝ ↦ if 0 ≤ x then q x else S x) (Set.Ici 0) 0 :=
        (hq.continuousOn 0 le_rfl).congr (fun x (hx : 0 ≤ x) ↦ by simp [hx]) (by simp)
      have hleft : ContinuousWithinAt (fun x : ℝ ↦ if 0 ≤ x then q x else S x) (Set.Iic 0) 0 :=
        hS.continuous.continuousWithinAt.congr (fun x (hx : x ≤ 0) ↦ by
          rcases eq_or_lt_of_le hx with rfl | hx_neg
          · simp [h0]
          · simp [not_le.mpr hx_neg]) (by simp [h0])
      simpa [Set.Ici_union_Iic, continuousWithinAt_univ] using hright.union hleft
    · refine ((hq.continuousOn s hs_pos.le).continuousAt (Ici_mem_nhds hs_pos)).congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with x hx; simp [hx.le]
  | n + 1, S, q, hS, hq, hmatch => by
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    have h0 : S 0 = q 0 := by simpa [halfLineDeriv] using hmatch 0
    have h1 : deriv S 0 = derivWithin q (Set.Ici 0) 0 := by
      simpa [halfLineDeriv, iteratedDeriv_one] using hmatch 1
    have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ if 0 ≤ x then q x else S x)
        (if 0 ≤ s then derivWithin q (Set.Ici 0) s else deriv S s) s := by
      intro s
      rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
      · have hev : S =ᶠ[𝓝 s] fun x : ℝ ↦ if 0 ≤ x then q x else S x := by
          filter_upwards [isOpen_Iio.mem_nhds hs_neg] with x hx; simp [not_le.mpr hx]
        rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr hs_neg))]
        exact (((hS.differentiable (by simp)) s).hasDerivAt).congr_of_eventuallyEq hev.symm
      · have hright : HasDerivWithinAt (fun x : ℝ ↦ if 0 ≤ x then q x else S x)
            (derivWithin q (Set.Ici 0) 0) (Set.Ici 0) 0 :=
          ((hq.differentiableOn (by simp)) 0 le_rfl).hasDerivWithinAt.congr
            (fun x (hx : 0 ≤ x) ↦ by simp [hx]) (by simp)
        have hleft : HasDerivWithinAt (fun x : ℝ ↦ if 0 ≤ x then q x else S x)
            (derivWithin q (Set.Ici 0) 0) (Set.Iic 0) 0 := by
          refine ((((hS.differentiable (by simp)) 0).hasDerivAt.hasDerivWithinAt
            (s := Set.Iic 0)).congr_deriv h1).congr (fun x (hx : x ≤ 0) ↦ ?_) (by simp [h0])
          rcases eq_or_lt_of_le hx with rfl | hx_neg
          · simp [h0]
          · simp [not_le.mpr hx_neg]
        simpa [Set.Ici_union_Iic, hasDerivWithinAt_univ] using hright.union hleft
      · have hev : q =ᶠ[𝓝 s] fun x : ℝ ↦ if 0 ≤ x then q x else S x := by
          filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with x hx; simp [hx.le]
        rw [ite_eq_left hs_pos.le]
        exact ((((hq.differentiableOn (by simp)) s hs_pos.le).hasDerivWithinAt).hasDerivAt
          (Ici_mem_nhds hs_pos)).congr_of_eventuallyEq hev.symm
    refine ⟨fun s ↦ (hderiv s).differentiableAt, fun hω ↦ absurd hω (by simp), ?_⟩
    rw [show deriv (fun x : ℝ ↦ if 0 ≤ x then q x else S x) =
        fun s : ℝ ↦ if 0 ≤ s then derivWithin q (Set.Ici 0) s else deriv S s
      from funext fun s ↦ (hderiv s).deriv]
    refine contDiffNat_halfLineGlue n (contDiff_infty_iff_deriv.mp hS).2
      (hq.derivWithin (uniqueDiffOn_Ici 0) le_rfl) fun m ↦ ?_
    rw [← iteratedDeriv_succ', show halfLineDeriv (derivWithin q (Set.Ici 0)) m =
      halfLineDeriv q (m + 1) from Function.iterate_succ_apply _ m q]
    exact hmatch (m + 1)

/-- Borel's half-line extension theorem: any `C^∞` function on `[0, ∞)` extends to a `C^∞`
function on `ℝ`. -/
private theorem exists_contDiff_of_contDiffOn_Ici {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Set.Ici 0)) :
    ∃ g_tilde : ℝ → ℝ, ContDiff ℝ ∞ g_tilde ∧ ∀ s ≥ 0, g_tilde s = q s := by
  let c : ℕ → ℝ := fun n ↦ halfLineDeriv q n 0
  let S : ℝ → ℝ := fun s ↦ ∑' n : ℕ, borelTerm c n s
  refine ⟨fun s : ℝ ↦ if 0 ≤ s then q s else S s, contDiff_infty.mpr fun n ↦
    contDiffNat_halfLineGlue n (contDiff_borelSum c) hq (iteratedDeriv_borelSum_zero c),
    fun s (hs : 0 ≤ s) ↦ ite_eq_left hs⟩

/-- For a smooth odd function `g : ℝ → ℝ`, `g 0 = 0` and `g t = t * h t` with `h` smooth and
even and `h 0 = deriv g 0`. -/
private theorem odd_half_factor {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hodd : Function.Odd g) :
    g 0 = 0 ∧ ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Function.Even h ∧
      (∀ t : ℝ, g t = t * h t) ∧ h 0 = deriv g 0 := by
  have hg0 : g 0 = 0 := by have h0 := hodd 0; rw [neg_zero] at h0; linarith
  have hlin : ∀ x : ℝ, (hadamardFactor g 0 x) x = x * (hadamardFactor g 0 x) 1 := fun x ↦ by
    simpa [smul_eq_mul] using map_smul (hadamardFactor g 0 x) x (1 : ℝ)
  refine ⟨hg0, fun t ↦ hadamardFactor g 0 t 1,
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hg.contDiff_hadamardFactor g 0),
    ?_, ?_, ?_⟩
  · intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have h1 := (hg.of_le (by simp)).sub_eq_hadamardFactor_apply g 0 t
      have h2 := (hg.of_le (by simp)).sub_eq_hadamardFactor_apply g 0 (-t)
      simp only [hg0, sub_zero] at h1 h2; rw [hlin] at h1 h2
      have hodd_t := hodd t; rw [h1, h2] at hodd_t
      exact mul_left_cancel₀ (neg_ne_zero.mpr ht) (by linarith)
  · intro t
    have h1 := (hg.of_le (by simp)).sub_eq_hadamardFactor_apply g 0 t
    simp only [hg0, sub_zero] at h1; rwa [hlin] at h1
  · change hadamardFactor g 0 0 1 = deriv g 0; rw [hadamardFactor_self]; rfl

/-- A smooth even function `g : ℝ → ℝ` satisfies `deriv g t = 2 * t * g₁ t` for a smooth even
function `g₁ : ℝ → ℝ`. -/
private theorem even_deriv_factor {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (heven : Function.Even g) :
    ∃ g₁ : ℝ → ℝ, ContDiff ℝ ∞ g₁ ∧ Function.Even g₁ ∧ ∀ t : ℝ, deriv g t = 2 * t * g₁ t := by
  have hd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hodd : Function.Odd (deriv g) := fun t ↦ by
    have hcomp : deriv (fun x ↦ g (-x)) t = deriv g t := by congr 1; ext x; exact heven x
    have hchain : deriv (fun x ↦ g (-x)) t = -deriv g (-t) := by
      have h1 := ((hg.differentiable (by simp)) (-t)).hasDerivAt
      simpa [Function.comp_def] using (h1.comp t (hasDerivAt_id t).neg).deriv
    linarith
  obtain ⟨_, h, hh, heven_h, hfac, _⟩ := odd_half_factor hd hodd
  exact ⟨fun t ↦ (1 / 2) * h t, contDiff_const.mul hh, fun t ↦ by simp [heven_h t],
    fun t ↦ by rw [hfac t]; ring⟩

/-- For every `m : ℕ` and every smooth even `g : ℝ → ℝ`, `s ↦ g (Real.sqrt s)` is `C^m` on
`[0, ∞)`. -/
private theorem contDiffOn_comp_sqrt_Ici :
    ∀ (m : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Function.Even g →
      ContDiffOn ℝ m (fun s ↦ g (Real.sqrt s)) (Set.Ici 0)
  | 0, g, hg, _ =>
    contDiffOn_zero.mpr (hg.continuous.comp Real.continuous_sqrt).continuousOn
  | m + 1, g, hg, heven => by
    rw [Nat.cast_add_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    obtain ⟨g₁, hg₁, heven₁, hfac⟩ := even_deriv_factor hg heven
    have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ g (Real.sqrt u)) (g₁ (Real.sqrt s)) (Set.Ici 0) s := by
      intro s hs
      have hd_pos : ∀ x : ℝ, 0 < x →
          HasDerivAt (fun y ↦ g (Real.sqrt y)) (g₁ (Real.sqrt x)) x := fun x hx ↦ by
        refine ((((hg.differentiable (by simp)) (Real.sqrt x)).hasDerivAt).comp x
          (Real.hasDerivAt_sqrt hx.ne')).congr_deriv ?_
        rw [hfac (Real.sqrt x)]; field_simp [(Real.sqrt_pos.mpr hx).ne']
      rcases eq_or_lt_of_le (show 0 ≤ s from hs) with rfl | hs_pos
      · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
        have hcont₁ : ContinuousWithinAt (fun u ↦ g₁ (Real.sqrt u)) (Set.Ici 0) 0 :=
          (hg₁.continuous.comp Real.continuous_sqrt).continuousWithinAt
        rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont₁
        intro ε hε
        obtain ⟨δ, hδ, hδ_bound⟩ := hcont₁ ε hε
        refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
        rcases eq_or_lt_of_le (show 0 ≤ u from hu.1) with rfl | hu_pos
        · exact absurd rfl hu.2
        obtain ⟨c, hc, hslop⟩ := exists_hasDerivAt_eq_slope (fun y ↦ g (Real.sqrt y))
          (fun y ↦ g₁ (Real.sqrt y)) hu_pos
          (hg.continuous.comp Real.continuous_sqrt).continuousOn fun x hx ↦ hd_pos x hx.1
        rw [slope_def_field, ← hslop]
        refine hδ_bound hc.1.le ?_
        rw [Real.dist_eq, sub_zero] at hdist ⊢
        calc |c| = c := abs_of_pos hc.1
          _ < u := hc.2
          _ = |u| := (abs_of_pos hu_pos).symm
          _ < δ := hdist
      · exact (hd_pos s hs_pos).hasDerivWithinAt
    refine ⟨fun s hs ↦ (hderiv s hs).differentiableWithinAt, fun hω ↦ absurd hω (by simp), ?_⟩
    exact (contDiffOn_comp_sqrt_Ici m hg₁ heven₁).congr fun s hs ↦
      (hderiv s hs).derivWithin (uniqueDiffOn_Ici (0 : ℝ) s hs)

/-- **Hadamard's even smooth factorization on `ℝ`**: if `g : ℝ → ℝ` is `C^∞` and even, then there
exists `g_tilde : ℝ → ℝ` (`C^∞`) such that `g t = g_tilde (t ^ 2)` for all `t : ℝ`. -/
theorem even_contDiff_factor {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (heven : Function.Even g) :
    ∃ g_tilde : ℝ → ℝ, ContDiff ℝ ∞ g_tilde ∧ ∀ t : ℝ, g t = g_tilde (t ^ 2) := by
  have hq : ContDiffOn ℝ ∞ (fun s ↦ g (Real.sqrt s)) (Set.Ici 0) := by
    rw [contDiffOn_infty]
    exact fun m ↦ contDiffOn_comp_sqrt_Ici m hg heven
  obtain ⟨g_tilde, hg_tilde, hext⟩ := exists_contDiff_of_contDiffOn_Ici hq
  refine ⟨g_tilde, hg_tilde, fun t ↦ ?_⟩
  rw [hext (t ^ 2) (sq_nonneg t), Real.sqrt_sq_eq_abs]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, heven t]

/-- **Hadamard's odd smooth factorization on `ℝ`**: if `g : ℝ → ℝ` is `C^∞` and odd, then
`g 0 = 0` and there exists `g_tilde : ℝ → ℝ` (`C^∞`) such that `g t = t * g_tilde (t ^ 2)` for
all `t : ℝ` and `g_tilde 0 = deriv g 0`. -/
theorem odd_contDiff_factor {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hodd : Function.Odd g) :
    g 0 = 0 ∧ ∃ g_tilde : ℝ → ℝ, ContDiff ℝ ∞ g_tilde ∧
      (∀ t : ℝ, g t = t * g_tilde (t ^ 2)) ∧ g_tilde 0 = deriv g 0 := by
  obtain ⟨hg0, h, hh, heven_h, hfac, h0⟩ := odd_half_factor hg hodd
  obtain ⟨g_tilde, hg_tilde, hsq⟩ := even_contDiff_factor hh heven_h
  refine ⟨hg0, g_tilde, hg_tilde, fun t ↦ ?_, ?_⟩
  · rw [hfac t, hsq t]
  · have := (hsq 0).symm
    simpa [h0] using this

/-! ### Part 2: Smooth Extension Across the `z`-Axis (`Lemma 2.2`) -/

/-- Cylindrical-to-Cartesian coordinate map `(t, θ, z) ↦ (t cos θ, t sin θ, z)` on `ℝ³`. -/
def cylToCart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * Real.cos p.2.1, p.1 * Real.sin p.2.1, p.2.2)

theorem cylToCart_def (p : ℝ × ℝ × ℝ) :
    cylToCart p = (p.1 * Real.cos p.2.1, p.1 * Real.sin p.2.1, p.2.2) := rfl

theorem cylToCart_apply (p : ℝ × ℝ × ℝ) :
    cylToCart p = (p.1 * Real.cos p.2.1, p.1 * Real.sin p.2.1, p.2.2) := rfl

theorem contDiff_cylToCart : ContDiff ℝ ∞ cylToCart := by
  unfold cylToCart
  refine (contDiff_fst.mul (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd))).prodMk ?_
  exact (contDiff_fst.mul (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_snd.comp contDiff_snd)

theorem contMDiff_cylToCart :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ cylToCart :=
  contDiff_cylToCart.contMDiff

@[simp]
theorem cylToCart_neg_add_pi (t θ z : ℝ) :
    cylToCart (-t, θ + Real.pi, z) = cylToCart (t, θ, z) := by
  simp [cylToCart, Real.cos_add_pi, Real.sin_add_pi]

/-- First coordinate functional `dx` on `ℝ × ℝ × ℝ`. -/
def coordFstL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

/-- Second coordinate functional `dy` on `ℝ × ℝ × ℝ`. -/
def coordSndL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Third coordinate functional `dz` on `ℝ × ℝ × ℝ`. -/
def coordThdL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def cylToCartDeriv (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (Real.cos p.2.1 • coordFstL - (p.1 * Real.sin p.2.1) • coordSndL).prod
    ((Real.sin p.2.1 • coordFstL + (p.1 * Real.cos p.2.1) • coordSndL).prod coordThdL)

private theorem hasFDerivAt_cylToCart (p : ℝ × ℝ × ℝ) :
    HasFDerivAt cylToCart (cylToCartDeriv p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) coordFstL p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) coordSndL p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) coordThdL p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have hcos : HasFDerivAt (Real.cos ∘ fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      ((-Real.sin p.2.1) • coordSndL) p :=
    (Real.hasDerivAt_cos p.2.1).comp_hasFDerivAt p h2
  have hsin : HasFDerivAt (Real.sin ∘ fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      (Real.cos p.2.1 • coordSndL) p :=
    (Real.hasDerivAt_sin p.2.1).comp_hasFDerivAt p h2
  have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 * Real.cos q.2.1)
      (Real.cos p.2.1 • coordFstL - (p.1 * Real.sin p.2.1) • coordSndL) p :=
    (h1.mul hcos).congr_fderiv (by ext <;> simp <;> ring)
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 * Real.sin q.2.1)
      (Real.sin p.2.1 • coordFstL + (p.1 * Real.cos p.2.1) • coordSndL) p :=
    (h1.mul hsin).congr_fderiv (by ext <;> simp <;> ring)
  exact hx.prodMk (hy.prodMk h3)

theorem fderiv_cylToCart_apply (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ cylToCart p v =
      (v.1 * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * v.2.1,
       v.1 * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * v.2.1,
       v.2.2) := by
  rw [(hasFDerivAt_cylToCart p).fderiv]
  ext <;> simp [cylToCartDeriv, coordFstL, coordSndL, coordThdL] <;> ring

theorem mfderiv_cylToCart_apply (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart p v =
      (v.1 * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * v.2.1,
       v.1 * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * v.2.1,
       v.2.2) := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_cylToCart_apply p v

/-- Compatibility conditions `(i)` of Lemma 2.2 for a diagonal cylindrical metric
`dt² + φ(t)² dθ² + ψ(t)² dz²` to extend smoothly and positively across the `z`-axis `t = 0`. -/
def AxisMetricSmoothCond (φ ψ : ℝ → ℝ) : Prop :=
  Function.Odd φ ∧ Function.Even ψ ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧ 0 < ψ 0 ∧
    (∀ t > 0, 0 < φ t) ∧ ∀ t, 0 < ψ t

/-- Compatibility condition `(ii)` of Lemma 2.2 for a cylindrical `3`-form
`h(t) dt ∧ dθ ∧ dz` to extend smoothly across the `z`-axis `t = 0`. -/
def AxisThreeFormSmoothCond (h : ℝ → ℝ) : Prop :=
  Function.Odd h ∧ h 0 = 0

/-- Compatibility condition `(iii)` of Lemma 2.2 for a radial function `f(t)` to extend
smoothly across the `z`-axis `t = 0`. -/
def AxisPotentialSmoothCond (f : ℝ → ℝ) : Prop :=
  Function.Even f ∧ deriv f 0 = 0

/-- Cartesian bilinear form `dx² + dy² + η(x² + y²)(x dy - y dx)² + ψ_sq(x² + y²) dz²` on
`ℝ × ℝ × ℝ`. -/
def cartCylBilin (η ψ_sq : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let r2 := p.1 ^ 2 + p.2.1 ^ 2
  let ang : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := p.1 • coordSndL - p.2.1 • coordFstL
  coordFstL.smulRight coordFstL + coordSndL.smulRight coordSndL +
    η r2 • ang.smulRight ang + ψ_sq r2 • coordThdL.smulRight coordThdL

theorem cartCylBilin_apply (η ψ_sq : ℝ → ℝ) (p v w : ℝ × ℝ × ℝ) :
    cartCylBilin η ψ_sq p v w =
      v.1 * w.1 + v.2.1 * w.2.1 +
        η (p.1 ^ 2 + p.2.1 ^ 2) * (p.1 * v.2.1 - p.2.1 * v.1) * (p.1 * w.2.1 - p.2.1 * w.1) +
        ψ_sq (p.1 ^ 2 + p.2.1 ^ 2) * v.2.2 * w.2.2 := by
  simp [cartCylBilin, coordFstL, coordSndL, coordThdL]
  ring

theorem contDiff_cartCylBilin {η ψ_sq : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ_sq) :
    ContDiff ℝ ∞ (cartCylBilin η ψ_sq) := by
  unfold cartCylBilin
  have hr2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2 :=
    (contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)
  have hang : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ ↦ p.1 • coordSndL - p.2.1 • coordFstL :=
    (contDiff_fst.smul contDiff_const).sub ((contDiff_fst.comp contDiff_snd).smul contDiff_const)
  refine ((contDiff_const.add contDiff_const).add
    ((hη.comp hr2).smul (hang.smulRight hang))).add
    ((hψ.comp hr2).smul contDiff_const)

theorem isCoercive_cartCylBilin {η ψ_sq : ℝ → ℝ}
    (hη : ∀ s ≥ 0, 0 < 1 + s * η s) (hψ : ∀ s ≥ 0, 0 < ψ_sq s) (p : ℝ × ℝ × ℝ) :
    IsCoercive (cartCylBilin η ψ_sq p) := by
  set r2 := p.1 ^ 2 + p.2.1 ^ 2
  have hr2 : 0 ≤ r2 := by positivity
  set c₁ := min 1 (1 + r2 * η r2)
  have hc₁ : 0 < c₁ := lt_min zero_lt_one (hη r2 hr2)
  have hc₂ : 0 < ψ_sq r2 := hψ r2 hr2
  refine ⟨min c₁ (ψ_sq r2), lt_min hc₁ hc₂, fun v ↦ ?_⟩
  rw [cartCylBilin_apply]
  have hnorm_sq : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by
    have hv1 : |v.1| ≤ ‖v‖ := by simpa using norm_fst_le v
    have hv2 : |v.2.1| ≤ ‖v‖ :=
      le_trans (by simpa using norm_fst_le v.2) (norm_snd_le v)
    have hv3 : |v.2.2| ≤ ‖v‖ :=
      le_trans (by simpa using norm_snd_le v.2) (norm_snd_le v)
    have hmax : ‖v‖ = max |v.1| (max |v.2.1| |v.2.2|) := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rcases le_total |v.1| (max |v.2.1| |v.2.2|) with h12 | h12
    · rw [hmax, max_eq_right h12]
      rcases le_total |v.2.1| |v.2.2| with h23 | h23
      · rw [max_eq_right h23]; nlinarith [sq_abs v.2.2, sq_nonneg v.1, sq_nonneg v.2.1]
      · rw [max_eq_left h23]; nlinarith [sq_abs v.2.1, sq_nonneg v.1, sq_nonneg v.2.2]
    · rw [hmax, max_eq_left h12]; nlinarith [sq_abs v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have hcs : (p.1 * v.2.1 - p.2.1 * v.1) ^ 2 ≤ r2 * (v.1 ^ 2 + v.2.1 ^ 2) := by
    dsimp only [r2]; nlinarith [sq_nonneg (p.1 * v.1 + p.2.1 * v.2.1)]
  have hxy : c₁ * (v.1 ^ 2 + v.2.1 ^ 2) ≤
      v.1 * v.1 + v.2.1 * v.2.1 +
        η r2 * (p.1 * v.2.1 - p.2.1 * v.1) * (p.1 * v.2.1 - p.2.1 * v.1) := by
    by_cases hη_sign : 0 ≤ η r2
    · have hc₁_le : c₁ ≤ 1 := min_le_left _ _
      nlinarith [sq_nonneg (p.1 * v.2.1 - p.2.1 * v.1), sq_nonneg v.1, sq_nonneg v.2.1]
    · push Not at hη_sign
      have hc₁_le : c₁ ≤ 1 + r2 * η r2 := min_le_right _ _
      have hmul_cs :
          η r2 * (r2 * (v.1 ^ 2 + v.2.1 ^ 2)) ≤ η r2 * (p.1 * v.2.1 - p.2.1 * v.1) ^ 2 :=
        mul_le_mul_of_nonpos_left hcs hη_sign.le
      nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
  have hz : min c₁ (ψ_sq r2) * v.2.2 ^ 2 ≤ ψ_sq r2 * v.2.2 * v.2.2 := by
    have hm : min c₁ (ψ_sq r2) ≤ ψ_sq r2 := min_le_right _ _; nlinarith [sq_nonneg v.2.2]
  have hm1 : min c₁ (ψ_sq r2) ≤ c₁ := min_le_left _ _
  nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2, lt_min hc₁ hc₂]

/-- Smooth positive-definite Cartesian Riemannian metric on `ℝ × ℝ × ℝ` constructed from smooth
radial coefficients `η, ψ_sq`. -/
def cartCylMetricOfFactors {η ψ_sq : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ_sq)
    (hη_pos : ∀ s ≥ 0, 0 < 1 + s * η s) (hψ_pos : ∀ s ≥ 0, 0 < ψ_sq s) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
  coerciveRiemannianMetric (cartCylBilin η ψ_sq) (contDiff_cartCylBilin hη hψ)
    (fun p v w ↦ by rw [cartCylBilin_apply, cartCylBilin_apply]; ring)
    (isCoercive_cartCylBilin hη_pos hψ_pos)

theorem cartCylMetricOfFactors_pullback_cylToCart {η ψ_sq : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ_sq)
    (hη_pos : ∀ s ≥ 0, 0 < 1 + s * η s) (hψ_pos : ∀ s ≥ 0, 0 < ψ_sq s)
    (p : ℝ × ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (cartCylMetricOfFactors hη hψ hη_pos hψ_pos).inner (cylToCart p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart p v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart p w) =
      v.1 * w.1 + p.1 ^ 2 * (1 + p.1 ^ 2 * η (p.1 ^ 2)) * v.2.1 * w.2.1 +
        ψ_sq (p.1 ^ 2) * v.2.2 * w.2.2 := by
  rw [cartCylMetricOfFactors, coerciveRiemannianMetric_inner]
  have hmv : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (cylToCart p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart p v) =
      (v.1 * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * v.2.1,
       v.1 * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * v.2.1, v.2.2) := mfderiv_cylToCart_apply p v
  have hmw : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (cylToCart p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart p w) =
      (w.1 * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * w.2.1,
       w.1 * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * w.2.1, w.2.2) := mfderiv_cylToCart_apply p w
  rw [cartCylBilin_apply, hmv, hmw]
  have hsc : Real.cos p.2.1 ^ 2 + Real.sin p.2.1 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2.1
  have hr2 : (cylToCart p).1 ^ 2 + (cylToCart p).2.1 ^ 2 = p.1 ^ 2 := by
    simp only [cylToCart]; linear_combination p.1 ^ 2 * hsc
  rw [hr2]
  simp only [cylToCart]
  have hang_v :
      p.1 * Real.cos p.2.1 * (v.1 * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * v.2.1) -
        p.1 * Real.sin p.2.1 * (v.1 * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * v.2.1) =
        p.1 ^ 2 * v.2.1 := by
    linear_combination p.1 ^ 2 * v.2.1 * hsc
  have hang_w :
      p.1 * Real.cos p.2.1 * (w.1 * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * w.2.1) -
        p.1 * Real.sin p.2.1 * (w.1 * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * w.2.1) =
        p.1 ^ 2 * w.2.1 := by
    linear_combination p.1 ^ 2 * w.2.1 * hsc
  rw [hang_v, hang_w]
  have hxy :
      (v.1 * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * v.2.1) *
          (w.1 * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * w.2.1) +
        (v.1 * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * v.2.1) *
          (w.1 * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * w.2.1) =
        v.1 * w.1 + p.1 ^ 2 * v.2.1 * w.2.1 := by
    linear_combination (v.1 * w.1 + p.1 ^ 2 * v.2.1 * w.2.1) * hsc
  linear_combination hxy

/-- Existence of smooth radial metric factors `(η, ψ_sq)` from `AxisMetricSmoothCond φ ψ`. -/
theorem exists_axisMetric_factors {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ) :
    ∃ η ψ_sq : ℝ → ℝ,
      ContDiff ℝ ∞ η ∧ ContDiff ℝ ∞ ψ_sq ∧
      (∀ s ≥ 0, 0 < 1 + s * η s) ∧ (∀ s ≥ 0, 0 < ψ_sq s) ∧
      (∀ t : ℝ, φ t ^ 2 = t ^ 2 * (1 + t ^ 2 * η (t ^ 2))) ∧
      (∀ t : ℝ, ψ t ^ 2 = ψ_sq (t ^ 2)) := by
  rcases hcond with ⟨hφ_odd, hψ_even, _, hφ'_0, _, hφ_pos, hψ_pos⟩
  obtain ⟨_, φ_tilde, hφ_tilde, hφ_fac, hφ_tilde_0⟩ := odd_contDiff_factor hφ hφ_odd
  obtain ⟨ψ_tilde, hψ_tilde, hψ_fac⟩ := even_contDiff_factor hψ hψ_even
  let sqPhi : ℝ → ℝ := fun s ↦ (φ_tilde s) ^ 2
  have hsqPhi : ContDiff ℝ ∞ sqPhi := hφ_tilde.pow 2
  let η : ℝ → ℝ := fun s ↦ hadamardFactor sqPhi 0 s 1
  let ψ_sq : ℝ → ℝ := fun s ↦ (ψ_tilde s) ^ 2
  have hη : ContDiff ℝ ∞ η :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hsqPhi.contDiff_hadamardFactor sqPhi 0)
  have hψ_sq : ContDiff ℝ ∞ ψ_sq := hψ_tilde.pow 2
  have hsq_id : ∀ s : ℝ, 1 + s * η s = (φ_tilde s) ^ 2 := by
    intro s
    have h1 := (hsqPhi.of_le (by simp)).sub_eq_hadamardFactor_apply sqPhi 0 s
    simp only [sqPhi, hφ_tilde_0, hφ'_0, one_pow, sub_zero] at h1
    have hlin : (hadamardFactor sqPhi 0 s) s = s * η s := by
      dsimp only [η]
      have hs1 : (hadamardFactor sqPhi 0 s) (s • (1 : ℝ)) = s * (hadamardFactor sqPhi 0 s) 1 := by
        rw [map_smul, smul_eq_mul]
      simpa using hs1
    rw [hlin] at h1
    linarith
  refine ⟨η, ψ_sq, hη, hψ_sq, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [hsq_id s]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [hφ_tilde_0, hφ'_0]; norm_num
    · have hrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have hφ_rt := hφ_pos (Real.sqrt s) hrt
      have hfac_rt := hφ_fac (Real.sqrt s)
      rw [Real.sq_sqrt hs] at hfac_rt
      have hne : φ_tilde s ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hfac_rt; linarith
      exact sq_pos_of_ne_zero hne
  · intro s hs
    dsimp only [ψ_sq]
    have hfac_rt := hψ_fac (Real.sqrt s)
    rw [Real.sq_sqrt hs] at hfac_rt; rw [← hfac_rt]; exact sq_pos_of_pos (hψ_pos _)
  · intro t; rw [hsq_id (t ^ 2), hφ_fac t]; ring
  · intro t; dsimp only [ψ_sq]; rw [hψ_fac t]

/-- **Sufficiency of Lemma 2.2(i)**: smooth positive-definite Cartesian Riemannian metric on
`ℝ × ℝ × ℝ` extending `dt² + φ(t)² dθ² + ψ(t)² dz²` across the `z`-axis `t = 0`. -/
def cartCylMetric (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
  let ex := exists_axisMetric_factors hφ hψ hcond
  cartCylMetricOfFactors ex.choose_spec.choose_spec.1 ex.choose_spec.choose_spec.2.1
    ex.choose_spec.choose_spec.2.2.1 ex.choose_spec.choose_spec.2.2.2.1

theorem cartCylMetric_pullback_cylToCart (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    (p : ℝ × ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (cartCylMetric φ ψ hφ hψ hcond).inner (cylToCart p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart p v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart p w) =
      v.1 * w.1 + (φ p.1) ^ 2 * v.2.1 * w.2.1 + (ψ p.1) ^ 2 * v.2.2 * w.2.2 := by
  let ex := exists_axisMetric_factors hφ hψ hcond
  rw [cartCylMetric, cartCylMetricOfFactors_pullback_cylToCart,
    ← ex.choose_spec.choose_spec.2.2.2.2.1 p.1,
    ← ex.choose_spec.choose_spec.2.2.2.2.2 p.1]

/-- Coordinate `1`-form `dx` (or `dt`) on `ℝ × ℝ × ℝ`. -/
def coordOneForm₁ : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ 0 coordFstL)

/-- Coordinate `1`-form `dy` (or `dθ`) on `ℝ × ℝ × ℝ`. -/
def coordOneForm₂ : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ 0 coordSndL)

/-- Coordinate `1`-form `dz` on `ℝ × ℝ × ℝ`. -/
def coordOneForm₃ : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ 0 coordThdL)

/-- Standard coordinate volume `3`-form `dx ∧ dy ∧ dz` on `ℝ × ℝ × ℝ`. -/
def coordVolForm : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 3 :=
  SmoothForm.wedge (SmoothForm.wedge coordOneForm₁ coordOneForm₂) coordOneForm₃

/-- View a tangent vector on `ℝ × ℝ × ℝ` as a triple `(dx, dy, dz) : ℝ × ℝ × ℝ`. -/
def tsVec (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) : ℝ × ℝ × ℝ := v

@[simp]
theorem coordOneForm₁_apply (p : ℝ × ℝ × ℝ) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    coordOneForm₁.1 p v = (tsVec p (v 0)).1 := by
  rw [coordOneForm₁, SmoothForm.const_apply]; rfl

@[simp]
theorem coordOneForm₂_apply (p : ℝ × ℝ × ℝ) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    coordOneForm₂.1 p v = (tsVec p (v 0)).2.1 := by
  rw [coordOneForm₂, SmoothForm.const_apply]; rfl

@[simp]
theorem coordOneForm₃_apply (p : ℝ × ℝ × ℝ) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    coordOneForm₃.1 p v = (tsVec p (v 0)).2.2 := by
  rw [coordOneForm₃, SmoothForm.const_apply]; rfl

private theorem sum_perm_fin2 {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin (1 + 1)) → α) :
    ∑ σ : Equiv.Perm (Fin (1 + 1)), f σ = f 1 + f (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))) = {1, Equiv.swap 0 1} := by
    decide
  rw [huniv, Finset.sum_pair (by decide)]

private theorem sum_perm_fin3 {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin 3) → α) :
    ∑ σ : Equiv.Perm (Fin 3), f σ =
      f 1 + (f (Equiv.swap 0 1) + (f (Equiv.swap 0 2) + (f (Equiv.swap 1 2) +
        (f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1))))) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

theorem coordVolForm_apply (p : ℝ × ℝ × ℝ) (v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    coordVolForm.1 p v =
      ((tsVec p (v 0)).1 * (tsVec p (v 1)).2.1 - (tsVec p (v 1)).1 * (tsVec p (v 0)).2.1) *
        (tsVec p (v 2)).2.2 -
      ((tsVec p (v 0)).1 * (tsVec p (v 2)).2.1 - (tsVec p (v 2)).1 * (tsVec p (v 0)).2.1) *
        (tsVec p (v 1)).2.2 +
      ((tsVec p (v 1)).1 * (tsVec p (v 2)).2.1 - (tsVec p (v 2)).1 * (tsVec p (v 1)).2.1) *
        (tsVec p (v 0)).2.2 := by
  rw [coordVolForm, SmoothForm.wedge_apply]
  simp only [SmoothForm.wedge_apply, Nat.factorial_one, Nat.cast_one, mul_one, inv_one,
    smul_eq_mul, coordOneForm₁_apply, coordOneForm₂_apply, coordOneForm₃_apply]
  have hperm : (∀ i : Fin 3, Equiv.swap (0 : Fin 3) 1 i = ![1, 0, 2] i) ∧
      (∀ i : Fin 3, Equiv.swap (0 : Fin 3) 2 i = ![2, 1, 0] i) ∧
      (∀ i : Fin 3, Equiv.swap (1 : Fin 3) 2 i = ![0, 2, 1] i) ∧
      (∀ i : Fin 3, ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))) i =
        ![1, 2, 0] i) ∧
      (∀ i : Fin 3, ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))) i =
        ![2, 0, 1] i) ∧
      (∀ i : Fin (1 + 1), Equiv.swap (0 : Fin (1 + 1)) 1 i = ![1, 0] i) := by decide
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = (-1 : ℤˣ) ∧
      Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = (-1 : ℤˣ) ∧
      Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = (-1 : ℤˣ) ∧
      Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = (1 : ℤˣ) ∧
      Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = (1 : ℤˣ) ∧
      Equiv.Perm.sign (Equiv.swap (0 : Fin (1 + 1)) 1) = (-1 : ℤˣ) := by decide
  have hfin : (Fin.castAdd 1 (Fin.castAdd 1 (0 : Fin 1)) : Fin 3) = 0 ∧
      (Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 1)) : Fin 3) = 1 ∧
      (Fin.natAdd (1 + 1) (0 : Fin 1) : Fin 3) = 2 ∧
      (Fin.castAdd 1 (0 : Fin (1 + 1)) : Fin 3) = 0 ∧
      (Fin.castAdd 1 (1 : Fin (1 + 1)) : Fin 3) = 1 ∧
      (Fin.castAdd 1 (0 : Fin 1) : Fin (1 + 1)) = 0 ∧
      (Fin.natAdd 1 (0 : Fin 1) : Fin (1 + 1)) = 1 := by decide
  have hvec : ∀ a b c : Fin 3,
      ![a, b, c] (0 : Fin 3) = a ∧ ![a, b, c] (1 : Fin 3) = b ∧ ![a, b, c] (2 : Fin 3) = c :=
    fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩
  have hvec2 : ∀ a b : Fin (1 + 1),
      ![a, b] (0 : Fin (1 + 1)) = a ∧ ![a, b] (1 : Fin (1 + 1)) = b :=
    fun _ _ ↦ ⟨rfl, rfl⟩
  rw [sum_perm_fin3]; simp_rw [sum_perm_fin2]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.sign_one, hperm, hsign, hfin, hvec, hvec2,
    Units.smul_def, zsmul_eq_mul, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
  ring

/-- Smooth radially symmetric function `(x, y, z) ↦ h̃(x² + y²)` on `ℝ × ℝ × ℝ`. -/
def cartRadFun (h_tilde : ℝ → ℝ) (hh : ContDiff ℝ ∞ h_tilde) :
    C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p : ℝ × ℝ × ℝ ↦ h_tilde (p.1 ^ 2 + p.2.1 ^ 2),
    (hh.comp ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2))).contMDiff⟩

/-- Smooth Cartesian `3`-form `h̃(x² + y²) dx ∧ dy ∧ dz` on `ℝ × ℝ × ℝ`. -/
def cartCylThreeFormOfFactor (h_tilde : ℝ → ℝ) (hh : ContDiff ℝ ∞ h_tilde) :
    SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 3 :=
  SmoothForm.funSMulₗ (cartRadFun h_tilde hh) coordVolForm

theorem mpullback_cylToCart_cartCylThreeFormOfFactor (h_tilde : ℝ → ℝ) (hh : ContDiff ℝ ∞ h_tilde)
    (p : ℝ × ℝ × ℝ) (v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (SmoothForm.mpullback cylToCart contMDiff_cylToCart
        (cartCylThreeFormOfFactor h_tilde hh)).1 p v =
      (p.1 * h_tilde (p.1 ^ 2)) * coordVolForm.1 p v := by
  rw [SmoothForm.mpullback_apply, cartCylThreeFormOfFactor, SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, cartRadFun, ContMDiffMap.coeFn_mk]
  rw [coordVolForm_apply, coordVolForm_apply]
  simp only [mfderiv_cylToCart_apply, tsVec]
  have hsc : Real.cos p.2.1 ^ 2 + Real.sin p.2.1 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2.1
  have hr2 : (cylToCart p).1 ^ 2 + (cylToCart p).2.1 ^ 2 = p.1 ^ 2 := by
    simp only [cylToCart]; linear_combination p.1 ^ 2 * hsc
  rw [hr2]
  have hdet : ∀ a b c d : ℝ,
      (a * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * b) *
          (c * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * d) -
        (c * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * d) *
          (a * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * b) =
        p.1 * (a * d - c * b) := fun a b c d ↦ by
    linear_combination p.1 * (a * d - c * b) * hsc
  rw [hdet, hdet, hdet]
  ring

/-- **Sufficiency of Lemma 2.2(ii)**: smooth Cartesian `3`-form on `ℝ × ℝ × ℝ` pulling back along
cylindrical coordinates to `h(t) dt ∧ dθ ∧ dz`. -/
def cartCylThreeForm (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hcond : AxisThreeFormSmoothCond h) :
    SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 3 :=
  let ex := odd_contDiff_factor hh hcond.1
  cartCylThreeFormOfFactor ex.2.choose ex.2.choose_spec.1

theorem mpullback_cylToCart_cartCylThreeForm (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hcond : AxisThreeFormSmoothCond h)
    (p : ℝ × ℝ × ℝ) (v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    (SmoothForm.mpullback cylToCart contMDiff_cylToCart
        (cartCylThreeForm h hh hcond)).1 p v =
      h p.1 * coordVolForm.1 p v := by
  let ex := odd_contDiff_factor hh hcond.1
  rw [cartCylThreeForm, mpullback_cylToCart_cartCylThreeFormOfFactor,
    ← ex.2.choose_spec.2.1 p.1]

/-- **Sufficiency of Lemma 2.2(iii)**: smooth Cartesian potential `f̃(x² + y²)` on `ℝ × ℝ × ℝ`
pulling back along cylindrical coordinates to `f(t)`. -/
def cartCylPotential (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hcond : AxisPotentialSmoothCond f) :
    ℝ × ℝ × ℝ → ℝ :=
  let ex := even_contDiff_factor hf hcond.1
  fun p ↦ ex.choose (p.1 ^ 2 + p.2.1 ^ 2)

theorem contMDiff_cartCylPotential (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcond : AxisPotentialSmoothCond f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ (cartCylPotential f hf hcond) := by
  let ex := even_contDiff_factor hf hcond.1
  have hr2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2 :=
    (contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)
  exact (ex.choose_spec.1.comp hr2).contMDiff

theorem cartCylPotential_cylToCart (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcond : AxisPotentialSmoothCond f) (t θ z : ℝ) :
    cartCylPotential f hf hcond (cylToCart (t, θ, z)) = f t := by
  let ex := even_contDiff_factor hf hcond.1
  dsimp only [cartCylPotential, cylToCart]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hr2 : (t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 = t ^ 2 := by
    linear_combination t ^ 2 * hsc
  rw [hr2, ← ex.choose_spec.2 t]

/-- If `f : ℝ → ℝ` is smooth and even, then `deriv f 0 = 0` and `AxisPotentialSmoothCond f`
holds. -/
theorem axisPotentialSmoothCond_of_even {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (heven : Function.Even f) :
    AxisPotentialSmoothCond f := by
  refine ⟨heven, ?_⟩
  have hcomp : deriv (fun x ↦ f (-x)) 0 = deriv f 0 := by
    congr 1; ext x; exact heven x
  have hchain : deriv (fun x ↦ f (-x)) 0 = -deriv f 0 := by
    have h1 : HasDerivAt f (deriv f 0) (-0) := by
      simpa using ((hf.differentiable (by simp)) 0).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ -x) (-1) 0 := (hasDerivAt_id 0).neg
    have h3 := (h1.comp (0 : ℝ) h2).deriv
    simpa [Function.comp_def] using h3
  linarith

/-- **Necessity of Lemma 2.2(iii)**: if a smooth Cartesian function `F_cart` on `ℝ × ℝ × ℝ` pulls
back on `t > 0` along cylindrical coordinates to `f(t)`, then `f` extends to a smooth function
`f_ext : ℝ → ℝ` satisfying `AxisPotentialSmoothCond f_ext`. -/
theorem axisPotentialSmoothCond_of_cart {f : ℝ → ℝ} (F_cart : ℝ × ℝ × ℝ → ℝ)
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ F_cart)
    (hpull : ∀ t > 0, ∀ θ z : ℝ, F_cart (cylToCart (t, θ, z)) = f t) :
    ∃ f_ext : ℝ → ℝ, ContDiff ℝ ∞ f_ext ∧ AxisPotentialSmoothCond f_ext ∧
      ∀ t > 0, f_ext t = f t := by
  let f_ext : ℝ → ℝ := fun t ↦ F_cart (t, 0, 0)
  have hf_cart : ContDiff ℝ ∞ F_cart := contMDiff_iff_contDiff.mp hF
  have hf_ext : ContDiff ℝ ∞ f_ext :=
    hf_cart.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))))
  have hpos : ∀ t > 0, f_ext t = f t := fun t ht ↦ by
    have hcart0 : cylToCart (t, 0, 0) = (t, 0, 0) := by simp [cylToCart]
    calc f_ext t = F_cart (cylToCart (t, 0, 0)) := by rw [hcart0]
      _ = f t := hpull t ht 0 0
  have heven_pos : ∀ t > 0, f_ext (-t) = f_ext t := fun t ht ↦ by
    have hcart_pi : cylToCart (t, Real.pi, 0) = (-t, 0, 0) := by
      simp [cylToCart, Real.cos_pi, Real.sin_pi]
    calc f_ext (-t) = F_cart (cylToCart (t, Real.pi, 0)) := by rw [hcart_pi]
      _ = f t := hpull t ht Real.pi 0
      _ = f_ext t := (hpos t ht).symm
  have heven : Function.Even f_ext := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simpa [neg_neg] using (heven_pos (-t) (neg_pos.mpr ht)).symm
    · simp
    · exact heven_pos t ht
  exact ⟨f_ext, hf_ext, axisPotentialSmoothCond_of_even hf_ext heven, hpos⟩

/-- **Necessity of Lemma 2.2(ii)**: if a smooth Cartesian `3`-form `H_cart` on `ℝ × ℝ × ℝ` pulls
back on `t > 0` to `h(t) dt ∧ dθ ∧ dz`, then `h` extends to a smooth function `h_ext : ℝ → ℝ`
satisfying `AxisThreeFormSmoothCond h_ext`. -/
theorem axisThreeFormSmoothCond_of_cart {h : ℝ → ℝ}
    (H_cart : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 3)
    (hpull : ∀ t > 0, ∀ θ z : ℝ,
      ∀ v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (t, θ, z),
      (SmoothForm.mpullback cylToCart contMDiff_cylToCart H_cart).1 (t, θ, z) v =
        h t * coordVolForm.1 (t, θ, z) v) :
    ∃ h_ext : ℝ → ℝ, ContDiff ℝ ∞ h_ext ∧ AxisThreeFormSmoothCond h_ext ∧
      ∀ t > 0, h_ext t = h t := by
  let e₀ : Fin 3 → ℝ × ℝ × ℝ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  let eₜ (p : ℝ × ℝ × ℝ) : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p := fun i ↦ e₀ i
  let α : ℝ → ℝ := fun s ↦ H_cart.1 (s, 0, 0) (eₜ (s, 0, 0))
  let L : ((ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ ℝ × ℝ × ℝ) ℝ e₀).comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
  have hα : ContDiff ℝ ∞ α :=
    (L.contDiff.comp (TauCeti.isSmoothForm_modelSpace_iff.mp H_cart.isSmoothForm)).comp
      (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))))
  let h_ext : ℝ → ℝ := fun t ↦ t * α t
  have hh_ext : ContDiff ℝ ∞ h_ext := contDiff_id.mul hα
  have hpos_0 : ∀ t > 0, t * α t = h t := by
    intro t ht
    have hp := hpull t ht 0 0 (eₜ (t, 0, 0))
    have hvol : coordVolForm.1 (t, 0, 0) (eₜ (t, 0, 0)) = 1 := by
      rw [coordVolForm_apply]; simp [tsVec, eₜ, e₀]
    rw [hvol, mul_one, SmoothForm.mpullback_apply] at hp
    have hvec : (fun i : Fin 3 ↦
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart (t, 0, 0) (eₜ (t, 0, 0) i)) =
        Function.update (eₜ (cylToCart (t, 0, 0))) 1 (t • eₜ (cylToCart (t, 0, 0)) 1) := by
      ext i; fin_cases i
      · rw [mfderiv_cylToCart_apply]; simp [eₜ, e₀]; rfl
      · rw [mfderiv_cylToCart_apply]; dsimp only [eₜ, e₀]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_self, zero_add]
        change (0, t, 0) = (t * 0, t * 1, t * 0); simp
      · rw [mfderiv_cylToCart_apply]; simp [eₜ, e₀]; rfl
    have hcart0 : cylToCart (t, 0, 0) = (t, 0, 0) := by simp [cylToCart]
    rw [hvec, (H_cart.1 (cylToCart (t, 0, 0))).map_update_smul, Function.update_eq_self,
      hcart0] at hp
    simpa [α, eₜ, smul_eq_mul] using hp
  have hpos_pi : ∀ t > 0, t * α (-t) = h t := by
    intro t ht
    have hp := hpull t ht Real.pi 0 (eₜ (t, Real.pi, 0))
    have hvol : coordVolForm.1 (t, Real.pi, 0) (eₜ (t, Real.pi, 0)) = 1 := by
      rw [coordVolForm_apply]; simp [tsVec, eₜ, e₀]
    rw [hvol, mul_one, SmoothForm.mpullback_apply] at hp
    let m₁ : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (cylToCart (t, Real.pi, 0)) :=
      Function.update (eₜ (cylToCart (t, Real.pi, 0))) 0
        ((-1 : ℝ) • eₜ (cylToCart (t, Real.pi, 0)) 0)
    have hvec : (fun i : Fin 3 ↦
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart (t, Real.pi, 0)
          (eₜ (t, Real.pi, 0) i)) =
        Function.update m₁ 1 ((-t : ℝ) • m₁ 1) := by
      ext i; fin_cases i
      · rw [mfderiv_cylToCart_apply]; dsimp only [m₁, eₜ, e₀]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Real.cos_pi, mul_neg, mul_one,
          Real.sin_pi, mul_zero, sub_zero, add_zero, neg_smul, ne_eq, zero_ne_one,
          not_false_eq_true, Function.update_of_ne]
        change (-1, 0, 0) = ((-1 : ℝ) * 1, (-1 : ℝ) * 0, (-1 : ℝ) * 0); simp
      · rw [mfderiv_cylToCart_apply]; dsimp only [m₁, eₜ, e₀]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.cos_pi, mul_neg, mul_one, neg_zero, Real.sin_pi, mul_zero, sub_self, zero_add,
          neg_smul, Function.update_self]
        change (0, -t, 0) = -((t * 0, t * 1, t * 0)); simp
      · rw [mfderiv_cylToCart_apply]; simp [m₁, eₜ, e₀, Real.cos_pi, Real.sin_pi]; rfl
    have hcart_pi : cylToCart (t, Real.pi, 0) = (-t, 0, 0) := by
      simp [cylToCart, Real.cos_pi, Real.sin_pi]
    rw [hvec, (H_cart.1 (cylToCart (t, Real.pi, 0))).map_update_smul,
      Function.update_eq_self] at hp
    dsimp only [m₁] at hp
    rw [(H_cart.1 (cylToCart (t, Real.pi, 0))).map_update_smul, Function.update_eq_self,
      hcart_pi] at hp
    have hp' : (-t) * ((-1 : ℝ) * α (-t)) = h t := by
      simpa [α, eₜ, smul_eq_mul] using hp
    linarith
  have hα_even : Function.Even α := by
    have hpos_even : ∀ t > 0, α (-t) = α t := fun t ht ↦
      mul_left_cancel₀ ht.ne' ((hpos_pi t ht).trans (hpos_0 t ht).symm)
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simpa [neg_neg] using (hpos_even (-t) (neg_pos.mpr ht)).symm
    · simp
    · exact hpos_even t ht
  have hodd : Function.Odd h_ext := fun t ↦ by
    dsimp only [h_ext]; rw [hα_even t]; ring
  have h0 : h_ext 0 = 0 := by simp [h_ext]
  exact ⟨h_ext, hh_ext, ⟨hodd, h0⟩, hpos_0⟩

/-- **Necessity of Lemma 2.2(i)**: if a smooth positive-definite Cartesian Riemannian metric
`G_cart` on `ℝ × ℝ × ℝ` pulls back on `t > 0` to `dt² + φ(t)² dθ² + ψ(t)² dz²` with
`φ, ψ > 0` on `t > 0`, then `φ, ψ` extend to smooth functions `φ_ext, ψ_ext : ℝ → ℝ` satisfying
`AxisMetricSmoothCond φ_ext ψ_ext`. -/
theorem axisMetricSmoothCond_of_cart {φ ψ : ℝ → ℝ}
    (hφ_pos : ∀ t > 0, 0 < φ t) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (G_cart : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x))
    (hpull : ∀ t > 0, ∀ θ z : ℝ,
      ∀ v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (t, θ, z),
      G_cart.inner (cylToCart (t, θ, z))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart (t, θ, z) v)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart (t, θ, z) w) =
        v.1 * w.1 + (φ t) ^ 2 * v.2.1 * w.2.1 + (ψ t) ^ 2 * v.2.2 * w.2.2) :
    ∃ φ_ext ψ_ext : ℝ → ℝ,
      ContDiff ℝ ∞ φ_ext ∧ ContDiff ℝ ∞ ψ_ext ∧ AxisMetricSmoothCond φ_ext ψ_ext ∧
        ∀ t > 0, φ_ext t = φ t ∧ ψ_ext t = ψ t := by
  let vec (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p := u
  let v₁ := vec (1, 0, 0)
  let v₂ := vec (0, 1, 0)
  let v₃ := vec (0, 0, 1)
  let a : ℝ → ℝ := fun s ↦ G_cart.inner (s, 0, 0) (v₂ (s, 0, 0)) (v₂ (s, 0, 0))
  let b : ℝ → ℝ := fun s ↦ G_cart.inner (0, s, 0) (v₂ (0, s, 0)) (v₂ (0, s, 0))
  let c : ℝ → ℝ := fun s ↦ G_cart.inner (s, 0, 0) (v₃ (s, 0, 0)) (v₃ (s, 0, 0))
  have hinner_cd : ∀ (γ : ℝ → ℝ × ℝ × ℝ) (u : ℝ × ℝ × ℝ),
      ContDiff ℝ ∞ γ →
      ContDiff ℝ ∞ fun s : ℝ ↦ G_cart.inner (γ s) (vec u (γ s)) (vec u (γ s)) := by
    intro γ u hγ
    have hsec : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
        (fun y : ℝ × ℝ × ℝ ↦ Bundle.TotalSpace.mk' (ℝ × ℝ × ℝ) y (vec u y)) := by
      intro x₀
      rw [Bundle.contMDiffAt_section_iff]
      have heq : ∀ x : ℝ × ℝ × ℝ,
          (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) x₀
            ⟨x, vec u x⟩).2 = u := by
        intro x
        rw [TangentBundle.trivializationAt_apply, chartAt_self_eq]
        simp [vec, fderivWithin_univ]
      exact (contMDiffAt_const (c := u)).congr_of_eventuallyEq (Eventually.of_forall heq)
    refine contMDiff_iff_contDiff.mp fun s₀ ↦ ?_
    have hV : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
        (fun s : ℝ ↦ Bundle.TotalSpace.mk' (ℝ × ℝ × ℝ) (γ s) (vec u (γ s))) s₀ :=
      (hsec.comp hγ.contMDiff) s₀
    have htot : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ)) ∞
        (fun s ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial (ℝ × ℝ × ℝ) ℝ)
          (γ s) (G_cart.inner (γ s) (vec u (γ s)) (vec u (γ s)))) s₀ :=
      (G_cart.contMDiff.contMDiffAt.comp s₀ hγ.contMDiff.contMDiffAt).clm_bundle_apply₂
        (F₁ := ℝ × ℝ × ℝ) (F₂ := ℝ × ℝ × ℝ) hV hV
    exact ((Bundle.contMDiffAt_totalSpace_iff (IM := 𝓘(ℝ)) (IB := 𝓘(ℝ, ℝ × ℝ × ℝ)) (n := ∞)).mp
      htot).2
  have ha_cd : ContDiff ℝ ∞ a := hinner_cd (fun s ↦ (s, 0, 0)) (0, 1, 0) (by fun_prop)
  have hb_cd : ContDiff ℝ ∞ b := hinner_cd (fun s ↦ (0, s, 0)) (0, 1, 0) (by fun_prop)
  have hc_cd : ContDiff ℝ ∞ c := hinner_cd (fun s ↦ (s, 0, 0)) (0, 0, 1) (by fun_prop)
  have ha_pos : ∀ s : ℝ, 0 < a s := fun s ↦
    G_cart.pos (s, 0, 0) (v₂ (s, 0, 0)) fun h0 ↦
      one_ne_zero (congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) h0)
  have hc_pos : ∀ s : ℝ, 0 < c s := fun s ↦
    G_cart.pos (s, 0, 0) (v₃ (s, 0, 0)) fun h0 ↦
      one_ne_zero (congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) h0)
  have hsqrt_a : ContDiff ℝ ∞ fun s ↦ Real.sqrt (a s) := ha_cd.sqrt fun s ↦ (ha_pos s).ne'
  have hsqrt_c : ContDiff ℝ ∞ fun s ↦ Real.sqrt (c s) := hc_cd.sqrt fun s ↦ (hc_pos s).ne'
  let φ_ext : ℝ → ℝ := fun t ↦ t * Real.sqrt (a t)
  let ψ_ext : ℝ → ℝ := fun t ↦ Real.sqrt (c t)
  have hφ_ext : ContDiff ℝ ∞ φ_ext := contDiff_id.mul hsqrt_a
  have hψ_ext : ContDiff ℝ ∞ ψ_ext := hsqrt_c
  have hphi_a : ∀ t > 0, (φ t) ^ 2 = t ^ 2 * a t := by
    intro t ht
    have hp := hpull t ht 0 0 (v₂ (t, 0, 0)) (v₂ (t, 0, 0))
    have hder : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart (t, 0, 0) (v₂ (t, 0, 0)) =
        t • v₂ (cylToCart (t, 0, 0)) := by
      rw [mfderiv_cylToCart_apply]; dsimp only [v₂, vec]
      simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_self, zero_add]
      change (0, t, 0) = (t * 0, t * 1, t * 0); simp
    have hcart0 : cylToCart (t, 0, 0) = (t, 0, 0) := by simp [cylToCart]
    rw [hder] at hp
    have hbil : G_cart.inner (cylToCart (t, 0, 0))
        (t • v₂ (cylToCart (t, 0, 0))) (t • v₂ (cylToCart (t, 0, 0))) = t * t * a t := by
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      dsimp only [a, v₂, vec]; rw [hcart0]; ring
    rw [hbil] at hp; simpa [v₂, vec, sq] using hp.symm
  have hpsi_c : ∀ t > 0, (ψ t) ^ 2 = c t := by
    intro t ht
    have hp := hpull t ht 0 0 (v₃ (t, 0, 0)) (v₃ (t, 0, 0))
    have hder : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart (t, 0, 0) (v₃ (t, 0, 0)) =
        v₃ (cylToCart (t, 0, 0)) := by
      rw [mfderiv_cylToCart_apply]; simp [v₃, vec]; rfl
    have hcart0 : cylToCart (t, 0, 0) = (t, 0, 0) := by simp [cylToCart]
    rw [hder, hcart0] at hp
    simpa [c, v₃, vec] using hp.symm
  have hagree : ∀ t > 0, φ_ext t = φ t ∧ ψ_ext t = ψ t := by
    intro t ht
    refine ⟨?_, ?_⟩
    · calc φ_ext t = Real.sqrt (t ^ 2) * Real.sqrt (a t) := by rw [Real.sqrt_sq ht.le]
        _ = Real.sqrt (t ^ 2 * a t) := (Real.sqrt_mul (sq_nonneg t) (a t)).symm
        _ = Real.sqrt ((φ t) ^ 2) := by rw [← hphi_a t ht]
        _ = φ t := Real.sqrt_sq (hφ_pos t ht).le
    · dsimp only [ψ_ext]
      rw [← hpsi_c t ht, Real.sqrt_sq (hψ_pos t ht).le]
  have ha_pos_even : ∀ t > 0, a (-t) = a t := by
    intro t ht
    have hp := hpull t ht Real.pi 0 (v₂ (t, Real.pi, 0)) (v₂ (t, Real.pi, 0))
    have hder : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart (t, Real.pi, 0)
        (v₂ (t, Real.pi, 0)) = (-t) • v₂ (cylToCart (t, Real.pi, 0)) := by
      rw [mfderiv_cylToCart_apply]; dsimp only [v₂, vec]
      simp only [Real.cos_pi, mul_neg, mul_one, neg_zero, Real.sin_pi, mul_zero, sub_self,
        zero_add]
      change (0, -t, 0) = ((-t) * 0, (-t) * 1, (-t) * 0); simp
    have hcart_pi : cylToCart (t, Real.pi, 0) = (-t, 0, 0) := by
      simp [cylToCart, Real.cos_pi, Real.sin_pi]
    rw [hder] at hp
    have hbil : G_cart.inner (cylToCart (t, Real.pi, 0))
        ((-t) • v₂ (cylToCart (t, Real.pi, 0))) ((-t) • v₂ (cylToCart (t, Real.pi, 0))) =
        t * t * a (-t) := by
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      dsimp only [a, v₂, vec]; rw [hcart_pi]; ring
    rw [hbil] at hp
    have heq : t ^ 2 * a (-t) = t ^ 2 * a t := by
      rw [← hphi_a t ht]; simpa [v₂, vec, sq] using hp
    exact mul_left_cancel₀ (sq_pos_of_pos ht).ne' heq
  have hc_pos_even : ∀ t > 0, c (-t) = c t := by
    intro t ht
    have hp := hpull t ht Real.pi 0 (v₃ (t, Real.pi, 0)) (v₃ (t, Real.pi, 0))
    have hder : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart (t, Real.pi, 0)
        (v₃ (t, Real.pi, 0)) = v₃ (cylToCart (t, Real.pi, 0)) := by
      rw [mfderiv_cylToCart_apply]; simp [v₃, vec]; rfl
    have hcart_pi : cylToCart (t, Real.pi, 0) = (-t, 0, 0) := by
      simp [cylToCart, Real.cos_pi, Real.sin_pi]
    rw [hder, hcart_pi] at hp
    rw [← hpsi_c t ht]; simpa [c, v₃, vec] using hp
  have ha_even : Function.Even a := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simpa [neg_neg] using (ha_pos_even (-t) (neg_pos.mpr ht)).symm
    · simp
    · exact ha_pos_even t ht
  have hc_even : Function.Even c := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simpa [neg_neg] using (hc_pos_even (-t) (neg_pos.mpr ht)).symm
    · simp
    · exact hc_pos_even t ht
  have hb_eq_one : ∀ t > 0, b t = 1 := by
    intro t ht
    have hp := hpull t ht (Real.pi / 2) 0 (v₁ (t, Real.pi / 2, 0)) (v₁ (t, Real.pi / 2, 0))
    have hder : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) cylToCart (t, Real.pi / 2, 0)
        (v₁ (t, Real.pi / 2, 0)) = v₂ (cylToCart (t, Real.pi / 2, 0)) := by
      rw [mfderiv_cylToCart_apply]; simp [v₁, v₂, vec]; rfl
    have hcart_half : cylToCart (t, Real.pi / 2, 0) = (0, t, 0) := by simp [cylToCart]
    rw [hder, hcart_half] at hp
    simpa [b, v₁, v₂, vec] using hp
  have ha0 : a 0 = 1 := by
    have hb0 : b 0 = 1 := by
      have ht1 : Tendsto b (𝓝[>] 0) (𝓝 (b 0)) := hb_cd.continuous.continuousWithinAt
      have hev : b =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact hb_eq_one t ht
      exact tendsto_nhds_unique (ht1.congr' hev) tendsto_const_nhds
    simpa [a, b, v₂, vec] using hb0
  have hφ_odd : Function.Odd φ_ext := fun t ↦ by
    dsimp only [φ_ext]; rw [ha_even t]; ring
  have hψ_even : Function.Even ψ_ext := fun t ↦ by
    dsimp only [ψ_ext]; rw [hc_even t]
  have hφ0 : φ_ext 0 = 0 := by simp [φ_ext]
  have hdφ0 : deriv φ_ext 0 = 1 := by
    have h1 := ((hsqrt_a.differentiable (by simp)) 0).hasDerivAt
    have hmul : HasDerivAt φ_ext
        (1 * Real.sqrt (a 0) + 0 * deriv (fun s ↦ Real.sqrt (a s)) 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul h1
    simpa [ha0] using hmul.deriv
  have hψ0 : 0 < ψ_ext 0 := Real.sqrt_pos.mpr (hc_pos 0)
  have hφ_ext_pos : ∀ t > 0, 0 < φ_ext t := fun t ht ↦
    mul_pos ht (Real.sqrt_pos.mpr (ha_pos t))
  have hψ_ext_pos : ∀ t : ℝ, 0 < ψ_ext t := fun t ↦ Real.sqrt_pos.mpr (hc_pos t)
  exact ⟨φ_ext, ψ_ext, hφ_ext, hψ_ext,
    ⟨hφ_odd, hψ_even, hφ0, hdφ0, hψ0, hφ_ext_pos, hψ_ext_pos⟩, hagree⟩

/-! ### Part 3: Symmetry Reduction and Normalization (`Section 3.4`) -/

/-- Reduced Einstein–dilaton ODE system `\eqref{eq:phi''}`–`\eqref{eq:conservationlawreduced}`
on `t > 0` for a diagonal cylindrical quadruple `(φ, ψ, f, k)` with dilatonic constant `C`. -/
def IsReducedSolitonODE (φ ψ f : ℝ → ℝ) (k C : ℝ) : Prop :=
  ∀ t > 0,
    deriv (deriv φ) t =
      -(deriv ψ t / ψ t) * deriv φ t + deriv f t * deriv φ t -
        (1 / 2) * k ^ 2 * Real.exp (2 * f t) * φ t ∧
    deriv (deriv ψ) t =
      -(deriv φ t / φ t) * deriv ψ t + deriv f t * deriv ψ t -
        (1 / 2) * k ^ 2 * Real.exp (2 * f t) * ψ t ∧
    deriv (deriv f) t =
      (deriv φ t / φ t + deriv ψ t / ψ t) * deriv f t -
        2 * (deriv φ t * deriv ψ t) / (φ t * ψ t) -
        (1 / 2) * k ^ 2 * Real.exp (2 * f t) ∧
    -deriv (deriv f) t - (deriv φ t / φ t + deriv ψ t / ψ t) * deriv f t +
      (deriv f t) ^ 2 - k ^ 2 * Real.exp (2 * f t) = C

/-- Homothety + radial rescaling transformation (`Section 3.4(i)`) for `lam > 0`. -/
def homothetyRescale (lam : ℝ) (φ ψ f : ℝ → ℝ) (k : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × ℝ :=
  (fun t ↦ lam * φ (t / lam), fun t ↦ lam * ψ (t / lam), fun t ↦ f (t / lam) - Real.log lam, k)

/-- Potential shift transformation (`Section 3.4(ii)`) for `a : ℝ`. -/
def potentialShift (a : ℝ) (φ ψ f : ℝ → ℝ) (k : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × ℝ :=
  (φ, ψ, fun t ↦ f t + a, k * Real.exp (-a))

/-- Orientation reversal transformation (`Section 3.4(iii)`). -/
def orientationReverse (φ ψ f : ℝ → ℝ) (k : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × ℝ :=
  (φ, ψ, f, -k)

private theorem deriv_homothety_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {lam : ℝ} (hlam : lam ≠ 0) :
    deriv (fun t ↦ lam * g (t / lam)) = fun t ↦ deriv g (t / lam) := by
  ext t
  have h1 := ((hg.differentiable (by simp)) (t / lam)).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ ↦ x / lam) lam⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const lam⁻¹
  have hval : lam * (deriv g (t / lam) * lam⁻¹) = deriv g (t / lam) := by field_simp [hlam]
  simpa [Function.comp_def, hval] using ((h1.comp t h2).const_mul lam).deriv

private theorem deriv_homothety_shift {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {lam c : ℝ} :
    deriv (fun t ↦ g (t / lam) - c) = fun t ↦ lam⁻¹ * deriv g (t / lam) := by
  ext t
  have h1 := ((hg.differentiable (by simp)) (t / lam)).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ ↦ x / lam) lam⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const lam⁻¹
  simpa [Function.comp_def, mul_comm] using ((h1.comp t h2).sub_const c).deriv

/-- **Invariance under homothety + radial rescaling (`Section 3.4(i)`)**: for any `lam > 0`,
`(φ_lam, ψ_lam, f_lam, k)` solves the reduced ODE system with dilatonic constant
`lam ^ (-2 : ℤ) * C`. -/
theorem IsReducedSolitonODE.homothetyRescale {φ ψ f : ℝ → ℝ} {k C lam : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f)
    (hlam : 0 < lam) (hode : IsReducedSolitonODE φ ψ f k C) :
    IsReducedSolitonODE (fun t ↦ lam * φ (t / lam)) (fun t ↦ lam * ψ (t / lam))
      (fun t ↦ f (t / lam) - Real.log lam) k (lam ^ (-2 : ℤ) * C) := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hdφ : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hdψ : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hφ1 := deriv_homothety_mul hφ hlam_ne
  have hψ1 := deriv_homothety_mul hψ hlam_ne
  have hf1 : deriv (fun t ↦ f (t / lam) - Real.log lam) = fun t ↦ lam⁻¹ * deriv f (t / lam) :=
    deriv_homothety_shift hf
  have hφ2 : deriv (deriv (fun t ↦ lam * φ (t / lam))) =
      fun t ↦ lam⁻¹ * deriv (deriv φ) (t / lam) := by
    rw [hφ1]; simpa using deriv_homothety_shift hdφ (c := 0)
  have hψ2 : deriv (deriv (fun t ↦ lam * ψ (t / lam))) =
      fun t ↦ lam⁻¹ * deriv (deriv ψ) (t / lam) := by
    rw [hψ1]; simpa using deriv_homothety_shift hdψ (c := 0)
  have hf2 : deriv (deriv (fun t ↦ f (t / lam) - Real.log lam)) =
      fun t ↦ lam ^ (-2 : ℤ) * deriv (deriv f) (t / lam) := by
    rw [hf1]
    ext t
    have hlin : deriv (fun x ↦ lam⁻¹ * deriv f (x / lam)) t =
        lam⁻¹ * deriv (fun x ↦ deriv f (x / lam)) t := deriv_const_mul_field lam⁻¹
    have hshift : deriv (fun x ↦ deriv f (x / lam)) t = lam⁻¹ * deriv (deriv f) (t / lam) := by
      simpa using congrFun (deriv_homothety_shift hdf (c := 0)) t
    rw [hlin, hshift, zpow_neg, zpow_ofNat, sq, mul_inv]
    ring
  intro t ht
  set s := t / lam
  have hs : 0 < s := div_pos ht hlam
  rcases hode s hs with ⟨h1, h2, h3, h4⟩
  have hexp : Real.exp (2 * (f s - Real.log lam)) = lam ^ (-2 : ℤ) * Real.exp (2 * f s) := by
    rw [mul_sub, Real.exp_sub,
      show (2 : ℝ) * Real.log lam = ((2 : ℕ) : ℝ) * Real.log lam by norm_num,
      Real.exp_nat_mul, Real.exp_log hlam, zpow_neg, zpow_ofNat, div_eq_mul_inv]
    ring
  have hinv2 : lam ^ (-2 : ℤ) = lam⁻¹ * lam⁻¹ := by
    rw [zpow_neg, zpow_ofNat, sq, mul_inv]
  rw [hφ2, hψ2, hf2, hφ1, hψ1, hf1]
  dsimp only [s] at h1 h2 h3 h4 hexp ⊢
  rw [hexp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hinv2]; field_simp [hlam_ne]
  · rw [h2, hinv2]; field_simp [hlam_ne]
  · rw [h3, hinv2]; field_simp [hlam_ne]
  · rw [← h4, hinv2]; field_simp [hlam_ne]

/-- **Invariance under potential shift (`Section 3.4(ii)`)**: for any `a : ℝ`,
`k * Real.exp (-a) * Real.exp (f t + a) = k * Real.exp (f t)` and
`(φ, ψ, fun t ↦ f t + a, k * Real.exp (-a))` solves the reduced ODE system with the same `C`. -/
theorem potentialShift_flux_invariant (a : ℝ) (φ ψ f : ℝ → ℝ) (k t : ℝ) :
    let q := potentialShift a φ ψ f k
    q.2.2.2 * Real.exp (q.2.2.1 t) = k * Real.exp (f t) := by
  dsimp only [potentialShift]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem IsReducedSolitonODE.potentialShift {φ ψ f : ℝ → ℝ} {k C : ℝ} (a : ℝ)
    (hode : IsReducedSolitonODE φ ψ f k C) :
    IsReducedSolitonODE φ ψ (fun t ↦ f t + a) (k * Real.exp (-a)) C := by
  have hd1 : deriv (fun t ↦ f t + a) = deriv f := by ext t; exact deriv_add_const a
  have hd2 : deriv (deriv (fun t ↦ f t + a)) = deriv (deriv f) := by rw [hd1]
  intro t ht
  rcases hode t ht with ⟨h1, h2, h3, h4⟩
  have hflux :
      (k * Real.exp (-a)) ^ 2 * Real.exp (2 * (f t + a)) = k ^ 2 * Real.exp (2 * f t) := by
    have h : (k * Real.exp (-a)) * Real.exp (f t + a) = k * Real.exp (f t) := by
      have h0 := potentialShift_flux_invariant a φ ψ f k t
      dsimp only [potentialShift] at h0; exact h0
    calc (k * Real.exp (-a)) ^ 2 * Real.exp (2 * (f t + a))
        = ((k * Real.exp (-a)) * Real.exp (f t + a)) ^ 2 := by rw [two_mul, Real.exp_add]; ring
      _ = (k * Real.exp (f t)) ^ 2 := by rw [h]
      _ = k ^ 2 * Real.exp (2 * f t) := by rw [two_mul, Real.exp_add]; ring
  have hflux_half :
      (1 / 2 : ℝ) * (k * Real.exp (-a)) ^ 2 * Real.exp (2 * (f t + a)) =
        (1 / 2 : ℝ) * k ^ 2 * Real.exp (2 * f t) := by
    rw [mul_assoc, hflux, ← mul_assoc]
  rw [hd2, hd1]; simp_rw [hflux_half, hflux]; exact ⟨h1, h2, h3, h4⟩

/-- **Invariance under orientation reversal (`Section 3.4(iii)`)**: `(φ, ψ, f, -k)` solves the
reduced ODE system with the same `C`. -/
theorem IsReducedSolitonODE.orientationReverse {φ ψ f : ℝ → ℝ} {k C : ℝ}
    (hode : IsReducedSolitonODE φ ψ f k C) :
    IsReducedSolitonODE φ ψ f (-k) C := by
  intro t ht; rcases hode t ht with ⟨h1, h2, h3, h4⟩; simp only [neg_sq]; exact ⟨h1, h2, h3, h4⟩

/-- **Normalization theorem (`Section 3.4`, `\eqref{eq:normalizedinitial}`,
`\eqref{eq:boundaryconditions}`)**: for any smooth diagonal cylindrical solution `(φ, ψ, f, k)`
with `k ≠ 0` and `0 < ψ 0`, choosing `lam = (ψ 0)⁻¹`, `a = -(f 0 + Real.log (ψ 0))`, and sign
`±1` produces `(φ_hat, ψ_hat, f_hat, k_hat)` solving the reduced ODEs with dilatonic constant
`C_hat = (ψ 0) ^ 2 * C` (preserving the sign of `C`), satisfying all normalized boundary
conditions `φ_hat 0 = 0`, `deriv φ_hat 0 = 1`, `ψ_hat 0 = 1`, `deriv ψ_hat 0 = 0`, `f_hat 0 = 0`,
`deriv f_hat 0 = 0`, and `0 < k_hat`. -/
theorem exists_normalized_soliton {φ ψ f : ℝ → ℝ} {k C : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f)
    (hmetric : AxisMetricSmoothCond φ ψ) (hpot : AxisPotentialSmoothCond f)
    (hk : k ≠ 0) (hψ0 : 0 < ψ 0) (hode : IsReducedSolitonODE φ ψ f k C) :
    ∃ (φ_hat ψ_hat f_hat : ℝ → ℝ) (k_hat C_hat : ℝ),
      IsReducedSolitonODE φ_hat ψ_hat f_hat k_hat C_hat ∧
      AxisMetricSmoothCond φ_hat ψ_hat ∧
      AxisPotentialSmoothCond f_hat ∧
      φ_hat 0 = 0 ∧ deriv φ_hat 0 = 1 ∧
      ψ_hat 0 = 1 ∧ deriv ψ_hat 0 = 0 ∧
      f_hat 0 = 0 ∧ deriv f_hat 0 = 0 ∧
      0 < k_hat ∧ k_hat = |k| * ψ 0 * Real.exp (f 0) ∧
      C_hat = (ψ 0) ^ 2 * C ∧
      (0 ≤ C_hat ↔ 0 ≤ C) ∧ (C_hat = 0 ↔ C = 0) ∧ (0 < C_hat ↔ 0 < C) := by
  let lam := (ψ 0)⁻¹; have hlam : 0 < lam := inv_pos.mpr hψ0
  let a := -(f 0 + Real.log (ψ 0)); let sgn : ℝ := if 0 < k then 1 else -1
  let φ_hat : ℝ → ℝ := fun t ↦ lam * φ (t / lam)
  let ψ_hat : ℝ → ℝ := fun t ↦ lam * ψ (t / lam)
  let f_hat : ℝ → ℝ := fun t ↦ (f (t / lam) - Real.log lam) + a
  let k_hat : ℝ := sgn * (k * Real.exp (-a)); let C_hat : ℝ := lam ^ (-2 : ℤ) * C
  have hode2 := (hode.homothetyRescale hφ hψ hf hlam).potentialShift a
  have hode3 : IsReducedSolitonODE φ_hat ψ_hat f_hat k_hat C_hat := by
    dsimp only [k_hat, sgn]; split_ifs
    · simpa [φ_hat, ψ_hat, f_hat, C_hat] using hode2
    · simpa [φ_hat, ψ_hat, f_hat, C_hat] using hode2.orientationReverse
  have hφ_hat_0 : φ_hat 0 = 0 := by simp [φ_hat, hmetric.2.2.1]
  have hdφ_hat_0 : deriv φ_hat 0 = 1 := by
    rw [deriv_homothety_mul hφ hlam.ne']; simp [hmetric.2.2.2.1]
  have hψ_hat_0 : ψ_hat 0 = 1 := by simp [ψ_hat, lam, inv_mul_cancel₀ hψ0.ne']
  have hdψ_hat_0 : deriv ψ_hat 0 = 0 := by
    rw [deriv_homothety_mul hψ hlam.ne']
    simp [(axisPotentialSmoothCond_of_even hψ hmetric.2.1).2]
  have hf_hat_0 : f_hat 0 = 0 := by simp only [f_hat, zero_div, lam, a, Real.log_inv]; ring
  have hdf_hat_0 : deriv f_hat 0 = 0 := by
    have hd : deriv f_hat = fun t ↦ lam⁻¹ * deriv f (t / lam) := by
      ext t; rw [deriv_add_const a, deriv_homothety_shift hf]
    rw [hd]; simp [hpot.2]
  have hk_hat_eq : k_hat = |k| * ψ 0 * Real.exp (f 0) := by
    have hexp_a : Real.exp (-a) = ψ 0 * Real.exp (f 0) := by
      dsimp only [a]; rw [neg_neg, add_comm, Real.exp_add, Real.exp_log hψ0]
    dsimp only [k_hat, sgn]; rw [hexp_a]; split_ifs with hkp
    · rw [abs_of_pos hkp]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hkp) hk)]; ring
  have hk_hat_pos : 0 < k_hat :=
    hk_hat_eq ▸ mul_pos (mul_pos (abs_pos.mpr hk) hψ0) (Real.exp_pos _)
  have hC_hat_eq : C_hat = (ψ 0) ^ 2 * C := by
    dsimp only [C_hat, lam]; rw [zpow_neg, zpow_ofNat, inv_pow, inv_inv]
  have hmetric_hat : AxisMetricSmoothCond φ_hat ψ_hat :=
    ⟨fun t ↦ by dsimp only [φ_hat]; rw [neg_div, hmetric.1 (t / lam)]; ring,
     fun t ↦ by dsimp only [ψ_hat]; rw [neg_div, hmetric.2.1 (t / lam)],
     hφ_hat_0, hdφ_hat_0, by linarith,
     fun t ht ↦ mul_pos hlam (hmetric.2.2.2.2.2.1 (t / lam) (div_pos ht hlam)),
     fun t ↦ mul_pos hlam (hmetric.2.2.2.2.2.2 (t / lam))⟩
  have hpot_hat : AxisPotentialSmoothCond f_hat :=
    ⟨fun t ↦ by dsimp only [f_hat]; rw [neg_div, hpot.1 (t / lam)], hdf_hat_0⟩
  have hψ0_sq : 0 < (ψ 0) ^ 2 := sq_pos_of_pos hψ0
  exact ⟨φ_hat, ψ_hat, f_hat, k_hat, C_hat, hode3, hmetric_hat, hpot_hat,
    hφ_hat_0, hdφ_hat_0, hψ_hat_0, hdψ_hat_0, hf_hat_0, hdf_hat_0, hk_hat_pos, hk_hat_eq,
    hC_hat_eq, hC_hat_eq ▸ mul_nonneg_iff_of_pos_left hψ0_sq,
    hC_hat_eq ▸ mul_eq_zero_iff_left hψ0_sq.ne', hC_hat_eq ▸ mul_pos_iff_of_pos_left hψ0_sq⟩

end Papers.arxiv_2606_03983
