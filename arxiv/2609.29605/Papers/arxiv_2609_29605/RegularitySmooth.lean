module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Data.Finset.MultiIndex
public import Papers.arxiv_2609_29605.Regularity

import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Kugelsatz
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Complex Master Estimate, Global Smoothness, and Hartogs Obstruction (`arXiv:2609.29605v1`)

Formalization of Sections 7.4–7.5 (`thm:cxmaster`, `thm:smooth` / Theorem 1.2(iv), and Remark
`rem:hartogs`) of Puyu Zeng, *"A summation rule for the four-coupling beta function of
four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory under factorial coefficient bounds,
and a domain on which the summed beta function is well defined"* (`arXiv:2609.29605v1`), proved
under standard Lean axioms:

- **Complex master estimate (`thm:cxmaster`, Section 7.4)**: `complex_master_error_bound`, a
  two-term remainder bound on $\Delta_0$ for
  $1 \le N \le 1 + \frac{1}{2}\mathrm{Re}\,T(\mathbf{z})$.
- **Cauchy derivative remainder estimate and global $C^\infty$ smoothness (`thm:smooth`,
  Section 7.5, Theorem 1.2(iv))**: `norm_partialDerivVec_summationRule_sub_le`,
  `summationRule_contDiff`, `partialDerivVec_summationRule_zero`, `fderiv_summationRule_zero`,
  `not_analyticAt_of_divergent_formalBetaSum`, and `not_analyticAt_summationRule_zero`.
- **Hartogs obstruction (`rem:hartogs`)**: `not_exists_holomorphic_puncturedBall_asymptotic` and
  `not_exists_holomorphic_puncturedBall_asymptotic_complex`, showing via Hartogs's Kugelsatz that
  when the formal series has radius of convergence $0$, no holomorphic function on a punctured
  complex ball around $0 \in \mathbb{C}^4$ can be asymptotic to $B$ to all orders.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped Asymptotics ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2609_29605

/-! ### Section 7.4: Complex Master Estimate (`thm:cxmaster`) -/

section ComplexMasterEstimate

private lemma cplx_tsum_Icc_add_tsum_gt (g : ℕ → ℂ)
    (hg : Summable (fun q : {q : ℕ // 2 ≤ q} ↦ g q.1)) {N : ℕ} (hN : 1 ≤ N) :
    (∑' q : {q : ℕ // 2 ≤ q}, g q.1) =
      (∑ q ∈ Finset.Icc 2 N, g q) + ∑' q : {q : ℕ // N < q}, g q.1 := by
  let e2 : ℕ ≃ {q : ℕ // 2 ≤ q} :=
    { toFun := fun k ↦ ⟨k + 2, by omega⟩, invFun := fun q ↦ q.1 - 2
      left_inv := fun k ↦ by dsimp; omega, right_inv := fun q ↦ Subtype.ext (by dsimp; omega) }
  let eN : ℕ ≃ {q : ℕ // N < q} :=
    { toFun := fun k ↦ ⟨N + 1 + k, by omega⟩, invFun := fun q ↦ q.1 - (N + 1)
      left_inv := fun k ↦ by dsimp; omega, right_inv := fun q ↦ Subtype.ext (by dsimp; omega) }
  have hg_nat : Summable (fun k : ℕ ↦ g (k + 2)) :=
    (e2.summable_iff (f := fun q : {q : ℕ // 2 ≤ q} ↦ g q.1)).mpr hg
  have he2_eq : (∑' q : {q : ℕ // 2 ≤ q}, g q.1) = ∑' k : ℕ, g (k + 2) :=
    (Equiv.tsum_eq e2 fun q : {q : ℕ // 2 ≤ q} ↦ g q.1).symm
  have heN_eq : (∑' q : {q : ℕ // N < q}, g q.1) = ∑' k : ℕ, g (N + 1 + k) :=
    (Equiv.tsum_eq eN fun q : {q : ℕ // N < q} ↦ g q.1).symm
  rw [he2_eq, heN_eq, ← hg_nat.sum_add_tsum_nat_add (N - 1)]
  congr 1
  · refine Finset.sum_bij (fun k _ ↦ k + 2)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨q - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega),
        by have := Finset.mem_Icc.mp hq; omega⟩)
      (fun _ _ ↦ rfl)
  · exact tsum_congr fun k ↦ by rw [show k + (N - 1) + 2 = N + 1 + k by omega]

private lemma complexCutHeight_re_pos (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) :
    0 < (complexCutHeight C p.k p.θ z).re := by
  have hnorm : 0 < ‖complexCutHeight C p.k p.θ z‖ :=
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (cutHeight_pos hC p.hk p.hθ₀ hc₀)).trans_le
      (norm_complexCutHeight_bounds hC p.hk p.hθ₀.le hc₀ hz).1
  exact (mul_pos kappaZero_pos hnorm).trans_le
    (kappaZero_mul_norm_le_re_complexCutHeight hC p.hk p.hθ₀.le hc₀ hz)

private lemma complex_tail_error_bound (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑' q : {q : ℕ // N < q},
        homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) *
          complexLowerGamma q.1 (complexCutHeight C p.k p.θ z)‖ ≤
      (lambdaMajorant p.thetaStar / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖z‖ / kappaZero) ^ (N + 1) := by
  set T : ℂ := complexCutHeight C p.k p.θ z
  have hT_re : 0 < T.re := complexCutHeight_re_pos p hC hc₀ hz
  have hκT : kappaZero * ‖T‖ ≤ T.re :=
    kappaZero_mul_norm_le_re_complexCutHeight hC p.hk p.hθ₀.le hc₀ hz
  have hθs_pos : 0 < p.thetaStar := p.hθ₀.trans_le p.theta_le_thetaStar
  have hθs_lt : p.thetaStar < 1 := p.thetaStar_lt_one
  have hw_le : C * ‖z‖ * ‖T‖ ≤ p.thetaStar :=
    (mul_norm_mul_norm_complexCutHeight_le p hC hc₀ hz).1
  set w : ℝ := C * ‖z‖ * ‖T‖
  have hw_nn : 0 ≤ w := by positivity
  let F : {q : ℕ // N < q} → ℝ → ℂ := fun q s ↦
    (homogPart β q.1 z / ((q.1 - 1).factorial : ℂ)) *
      (T ^ q.1 * (Complex.exp (-T * (s : ℂ)) * (s : ℂ) ^ (q.1 - 1)))
  have hF_cont : ∀ q, Continuous (F q) := fun q ↦
    continuous_const.mul (continuous_const.mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.pow (q.1 - 1))))
  let bound : {q : ℕ // N < q} → ℝ := fun q ↦
    (Real.exp ‖T‖ / C) * ((Nat.choose (q.1 + 3) 3 : ℝ) * p.thetaStar ^ q.1)
  have hbound_sum : Summable bound := by
    refine ((summable_choose_add_three_mul_pow_gt N hθs_pos.le hθs_lt).mul_left
      (Real.exp ‖T‖ * p.thetaStar / C)).congr fun q ↦ ?_
    have hq1 : 1 ≤ q.1 := by have := q.2; omega
    dsimp [bound]
    have hpow : p.thetaStar ^ q.1 = p.thetaStar * p.thetaStar ^ (q.1 - 1) := by
      conv_lhs => rw [show q.1 = (q.1 - 1) + 1 by omega, pow_succ']
    rw [hpow]; ring
  have hF_le : ∀ q, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖F q s‖ ≤ bound q := fun q s hs ↦ by
    have hq2 : 2 ≤ q.1 := by have := q.2; omega
    have hfac_pos : (0 : ℝ) < ((q.1 - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hexp_le : ‖Complex.exp (-T * (s : ℂ))‖ ≤ Real.exp ‖T‖ := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have h1 : (-T * (s : ℂ)).re = -T.re * s := by simp
      have h2 : -T.re ≤ ‖T‖ := (neg_le_abs T.re).trans (Complex.abs_re_le_norm T)
      nlinarith [hs.1, hs.2, norm_nonneg T]
    have hs_le : ‖(s : ℂ) ^ (q.1 - 1)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1]; exact pow_le_one₀ hs.1 hs.2
    have hpow_θ : w ^ q.1 ≤ p.thetaStar ^ q.1 := pow_le_pow_left₀ hw_nn hw_le q.1
    dsimp [F, bound]
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, norm_pow, norm_mul]
    calc
      _ ≤ ((((q.1 - 1).factorial : ℝ) * C ^ (q.1 - 1) *
          (Nat.choose (q.1 + 3) 3 : ℝ) * ‖z‖ ^ q.1) / ((q.1 - 1).factorial : ℝ)) *
          (‖T‖ ^ q.1 * (Real.exp ‖T‖ * 1)) :=
        mul_le_mul (div_le_div_of_nonneg_right (norm_homogPart_le hβ hq2 z) hfac_pos.le)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_le hs_le (norm_nonneg _) (Real.exp_pos _).le)
            (pow_nonneg (norm_nonneg T) _)) (by positivity) (by positivity)
      _ = (Real.exp ‖T‖ / C) * ((Nat.choose (q.1 + 3) 3 : ℝ) * w ^ q.1) := by
        have hpowC : C ^ q.1 = C * C ^ (q.1 - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q.1)]
        dsimp [w]; rw [mul_pow, mul_pow, hpowC]; field_simp [hfac_pos.ne', hC.ne']
      _ ≤ _ := by gcongr
  have hhas_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) (F := F) (fun q _ ↦ bound q)
    (fun q ↦ (hF_cont q).aestronglyMeasurable)
    (fun q ↦ Filter.Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs; exact hF_le q s ⟨hs.1.le, hs.2⟩)
    (Filter.Eventually.of_forall fun _ _ ↦ hbound_sum) intervalIntegrable_const
    (Filter.Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact (Summable.of_norm_bounded hbound_sum fun q ↦ hF_le q s ⟨hs.1.le, hs.2⟩).hasSum)
  have hhas_term : HasSum (fun q : {q : ℕ // N < q} ↦
      homogPart β q.1 z / ((q.1 - 1).factorial : ℂ) * complexLowerGamma q.1 T)
      (∫ s in (0 : ℝ)..1, ∑' q : {q : ℕ // N < q}, F q s) := by
    refine hhas_int.congr_fun fun q ↦ ?_
    symm; dsimp [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← complexLowerGamma_def]
  rw [hhas_term.tsum_eq]
  let G : ℝ → ℂ := fun s ↦ ∑' q : {q : ℕ // N < q}, F q s
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_tsum (fun q ↦ (hF_cont q).comp continuous_subtype_val) hbound_sum
        (fun q x ↦ hF_le q x.1 x.2))
  have hG_int : IntervalIntegrable G MeasureTheory.volume 0 1 :=
    hG_cont.intervalIntegrable_of_Icc zero_le_one
  let M : ℝ := (lambdaMajorant p.thetaStar / C) * (Nat.choose (N + 4) 3 : ℝ) *
    (C * ‖z‖) ^ (N + 1) * ‖T‖ ^ (N + 1)
  have hlam_nn : 0 ≤ lambdaMajorant p.thetaStar := lambdaMajorant_nonneg hθs_pos.le hθs_lt
  have hM_nn : 0 ≤ M := by positivity
  have hG_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖G s‖ ≤ M * (Real.exp (-T.re * s) * s ^ N) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    set A : ℝ := Real.exp (-T.re * s) * ‖z‖ * ‖T‖ * s ^ N
    have hA_nn : 0 ≤ A := by positivity
    have hterm_le : ∀ q : {q : ℕ // N < q},
        ‖F q s‖ ≤ A * ((Nat.choose (q.1 + 3) 3 : ℝ) * w ^ (q.1 - 1)) := fun q ↦ by
      have hq2 : 2 ≤ q.1 := by have := q.2; omega
      have hfac_pos : (0 : ℝ) < ((q.1 - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hre : (-T * (s : ℂ)).re = -T.re * s := by simp
      have hs_pow : s ^ (q.1 - 1) ≤ s ^ N := by
        rw [show q.1 - 1 = N + (q.1 - 1 - N) by have := q.2; omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hs0 N) (pow_le_one₀ hs0 hs.2)
      have hpowz : ‖z‖ ^ q.1 = ‖z‖ * ‖z‖ ^ (q.1 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q.1)]
      have hpowT : ‖T‖ ^ q.1 = ‖T‖ * ‖T‖ ^ (q.1 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q.1)]
      dsimp [F]
      rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, norm_pow, norm_mul,
        Complex.norm_exp, hre, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0]
      calc
        _ ≤ ((((q.1 - 1).factorial : ℝ) * C ^ (q.1 - 1) *
            (Nat.choose (q.1 + 3) 3 : ℝ) * ‖z‖ ^ q.1) / ((q.1 - 1).factorial : ℝ)) *
            (‖T‖ ^ q.1 * (Real.exp (-T.re * s) * s ^ N)) :=
          mul_le_mul (div_le_div_of_nonneg_right (norm_homogPart_le hβ hq2 z) hfac_pos.le)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hs_pow (Real.exp_pos _).le)
              (pow_nonneg (norm_nonneg T) _)) (by positivity) (by positivity)
        _ = A * ((Nat.choose (q.1 + 3) 3 : ℝ) * w ^ (q.1 - 1)) := by
          dsimp [A, w]; rw [hpowz, hpowT, mul_pow, mul_pow]; field_simp [hfac_pos.ne']
    have hmaj_sum : Summable (fun q : {q : ℕ // N < q} ↦
        A * ((Nat.choose (q.1 + 3) 3 : ℝ) * w ^ (q.1 - 1))) :=
      (summable_choose_add_three_mul_pow_gt N hw_nn (hw_le.trans_lt hθs_lt)).mul_left A
    have hG_sum : Summable (fun q : {q : ℕ // N < q} ↦ ‖F q s‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum
    have htail := sum_choose_add_three_mul_pow_le N hw_nn hw_le hθs_lt
    calc
      ‖G s‖ ≤ ∑' q : {q : ℕ // N < q}, ‖F q s‖ := norm_tsum_le_tsum_norm hG_sum
      _ ≤ ∑' q : {q : ℕ // N < q}, A * ((Nat.choose (q.1 + 3) 3 : ℝ) * w ^ (q.1 - 1)) :=
        hG_sum.tsum_le_tsum hterm_le hmaj_sum
      _ = A * ∑' q : {q : ℕ // N < q}, (Nat.choose (q.1 + 3) 3 : ℝ) * w ^ (q.1 - 1) :=
        tsum_mul_left
      _ ≤ A * ((Nat.choose (N + 4) 3 : ℝ) * lambdaMajorant p.thetaStar * w ^ N) :=
        mul_le_mul_of_nonneg_left htail hA_nn
      _ = M * (Real.exp (-T.re * s) * s ^ N) := by
        dsimp [M, A, w]; rw [mul_pow, pow_succ, pow_succ]; field_simp [hC.ne']
  have hint_exp : (∫ s in (0 : ℝ)..1, Real.exp (-T.re * s) * s ^ N) ≤
      (N.factorial : ℝ) / T.re ^ (N + 1) := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ N) hT_re.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hcongr : (∫ s in (0 : ℝ)..1, Real.exp (-(T.re * s)) * (T.re * s) ^ N) =
        T.re ^ N * ∫ s in (0 : ℝ)..1, Real.exp (-T.re * s) * s ^ N := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [mul_pow, neg_mul]; ring
    rw [hcongr] at hsub
    have hgam : (∫ τ in (0 : ℝ)..T.re, Real.exp (-τ) * τ ^ N) =
        (N.factorial : ℝ) * TauCeti.regularizedGamma ((N + 1 : ℕ) : ℝ) T.re := by
      rw [regularizedGamma_nat_eq_integral (by omega : 1 ≤ N + 1) hT_re.le,
        Nat.add_sub_cancel,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]
    refine (le_div_iff₀' (pow_pos hT_re (N + 1))).mpr ?_
    have heq : T.re ^ (N + 1) * ∫ s in (0 : ℝ)..1, Real.exp (-T.re * s) * s ^ N =
        ∫ τ in (0 : ℝ)..T.re, Real.exp (-τ) * τ ^ N := by
      rw [pow_succ', mul_assoc, hsub, ← mul_assoc, mul_inv_cancel₀ hT_re.ne', one_mul]
    rw [heq, hgam]
    exact mul_le_of_le_one_right (Nat.cast_nonneg N.factorial)
      (TauCeti.regularizedGamma_le_one ((N + 1 : ℕ) : ℝ) T.re)
  have hκ_div : ‖T‖ / T.re ≤ 1 / kappaZero := by
    rw [div_le_div_iff₀ hT_re kappaZero_pos]; linarith
  have hκ_pow : (‖T‖ / T.re) ^ (N + 1) ≤ (1 / kappaZero) ^ (N + 1) :=
    pow_le_pow_left₀ (by positivity) hκ_div (N + 1)
  calc
    ‖∫ s in (0 : ℝ)..1, G s‖
        ≤ ∫ s in (0 : ℝ)..1, ‖G s‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, M * (Real.exp (-T.re * s) * s ^ N) :=
      intervalIntegral.integral_mono_on zero_le_one hG_int.norm
        ((continuous_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).mul (continuous_pow N))).intervalIntegrable 0 1)
        hG_bound
    _ = M * ∫ s in (0 : ℝ)..1, Real.exp (-T.re * s) * s ^ N :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ M * ((N.factorial : ℝ) / T.re ^ (N + 1)) := mul_le_mul_of_nonneg_left hint_exp hM_nn
    _ = (lambdaMajorant p.thetaStar / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
          (C * ‖z‖) ^ (N + 1) * (‖T‖ / T.re) ^ (N + 1) := by dsimp [M]; rw [div_pow]; ring
    _ ≤ (lambdaMajorant p.thetaStar / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
          (C * ‖z‖) ^ (N + 1) * (1 / kappaZero) ^ (N + 1) := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow, mul_one_div]

private lemma complex_head_error_bound (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) {N : ℕ} (hN : 1 ≤ N)
    (hNT : (N : ℝ) ≤ 1 + (complexCutHeight C p.k p.θ z).re / 2) :
    ‖∑ q ∈ Finset.Icc 2 N,
        homogPart β q z / ((q - 1).factorial : ℂ) *
          (((q - 1).factorial : ℂ) - complexLowerGamma q (complexCutHeight C p.k p.θ z))‖ ≤
      (20 * lambdaMajorant p.thetaStar * p.thetaStar / kappaZero) * ‖z‖ *
        Real.exp (-(complexCutHeight C p.k p.θ z).re) := by
  set T : ℂ := complexCutHeight C p.k p.θ z
  set a : ℝ := T.re
  have ha : 0 < a := complexCutHeight_re_pos p hC hc₀ hz
  have hκT : kappaZero * ‖T‖ ≤ a :=
    kappaZero_mul_norm_le_re_complexCutHeight hC p.hk p.hθ₀.le hc₀ hz
  have hθs_pos : 0 < p.thetaStar := p.hθ₀.trans_le p.theta_le_thetaStar
  have hθs_lt : p.thetaStar < 1 := p.thetaStar_lt_one
  set w : ℝ := C * ‖z‖ * ‖T‖
  have hw_nn : 0 ≤ w := by positivity
  have hw_le : w ≤ p.thetaStar := (mul_norm_mul_norm_complexCutHeight_le p hC hc₀ hz).1
  set b : ℝ := a - ((N - 1 : ℕ) : ℝ)
  have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ a / 2 := by rw [Nat.cast_sub hN, Nat.cast_one]; linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (half_pos ha) (by dsimp [b]; linarith)
  have hray_bound : ∀ q ∈ Finset.Icc 2 N,
      ‖∫ s in Set.Ioi (1 : ℝ), Complex.exp (-T * (s : ℂ)) * (s : ℂ) ^ (q - 1)‖ ≤
        (2 / a) * Real.exp (-a) := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨_, hqN⟩
    let f : ℝ → ℂ := fun s ↦ Complex.exp (-T * (s : ℂ)) * (s : ℂ) ^ (q - 1)
    have hf_cont : Continuous f :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.pow (q - 1))
    have hnorm_f : ∀ {s : ℝ}, 0 ≤ s → ‖f s‖ = Real.exp (-a * s) * s ^ (q - 1) := fun {s} hs0 ↦ by
      have hre : (-T * (s : ℂ)).re = -a * s := by simp [a]
      dsimp [f]
      rw [norm_mul, Complex.norm_exp, hre, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0]
    have hf_int : IntegrableOn f (Set.Ioi 1) := by
      refine (integrableOn_Ioi_exp_neg_mul_pow ha (q - 1)).mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [hnorm_f (zero_lt_one.trans hs).le]
    have hg_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-a) * Real.exp (-b * (s - 1)))
        (Set.Ioi 1) :=
      (integrableOn_Ioi_one_exp_neg_sub hb_pos).const_mul (Real.exp (-a))
    have hpt : ∀ s ∈ Set.Ioi (1 : ℝ), ‖f s‖ ≤ Real.exp (-a) * Real.exp (-b * (s - 1)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Set.mem_Ioi.mp hs).le
      have hs0 : 0 ≤ s := zero_le_one.trans hs1
      rw [hnorm_f hs0]
      have hspow : s ^ (q - 1) ≤ s ^ (N - 1) := pow_le_pow_right₀ hs1 (by omega)
      have hexp_s : s ^ (N - 1) ≤ Real.exp (((N - 1 : ℕ) : ℝ) * (s - 1)) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ hs0 (by linarith [Real.add_one_le_exp (s - 1)]) _
      calc
        Real.exp (-a * s) * s ^ (q - 1)
            ≤ Real.exp (-a * s) * Real.exp (((N - 1 : ℕ) : ℝ) * (s - 1)) :=
          mul_le_mul_of_nonneg_left (hspow.trans hexp_s) (Real.exp_pos _).le
        _ = Real.exp (-a) * Real.exp (-b * (s - 1)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [b]; ring
    have hinv_le : 1 / b ≤ 2 / a := by rw [div_le_div_iff₀ hb_pos ha]; linarith
    calc
      ‖∫ s in Set.Ioi (1 : ℝ), f s‖
          ≤ ∫ s in Set.Ioi (1 : ℝ), ‖f s‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioi (1 : ℝ), Real.exp (-a) * Real.exp (-b * (s - 1)) :=
        MeasureTheory.setIntegral_mono_on hf_int.norm hg_int measurableSet_Ioi hpt
      _ = Real.exp (-a) * (1 / b) := by
        rw [MeasureTheory.integral_const_mul, integral_Ioi_one_exp_neg_sub hb_pos]
      _ ≤ Real.exp (-a) * (2 / a) := mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
      _ = (2 / a) * Real.exp (-a) := by ring
  have hterm_le : ∀ q ∈ Finset.Icc 2 N,
      ‖homogPart β q z / ((q - 1).factorial : ℂ) *
          (((q - 1).factorial : ℂ) - complexLowerGamma q T)‖ ≤
        (2 * Real.exp (-a) / kappaZero) * ‖z‖ * ((Nat.choose (q + 3) 3 : ℝ) * w ^ (q - 1)) := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq2, _⟩
    have hq1 : 1 ≤ q := by omega
    rw [sub_complexLowerGamma_eq_integral_Ioi hq1 ha]
    have hfac_pos : (0 : ℝ) < ((q - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpowz : ‖z‖ ^ q = ‖z‖ * ‖z‖ ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq1]
    have hpowT : ‖T‖ ^ q = ‖T‖ * ‖T‖ ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq1]
    have hT_div_a : ‖T‖ / a ≤ 1 / kappaZero := by rw [div_le_div_iff₀ ha kappaZero_pos]; linarith
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, norm_pow]
    calc
      _ ≤ ((((q - 1).factorial : ℝ) * C ^ (q - 1) *
          (Nat.choose (q + 3) 3 : ℝ) * ‖z‖ ^ q) / ((q - 1).factorial : ℝ)) *
          (‖T‖ ^ q * ((2 / a) * Real.exp (-a))) :=
        mul_le_mul (div_le_div_of_nonneg_right (norm_homogPart_le hβ hq2 z) hfac_pos.le)
          (mul_le_mul_of_nonneg_left (hray_bound q hq) (pow_nonneg (norm_nonneg T) q))
          (by positivity) (by positivity)
      _ = (2 * Real.exp (-a) * (‖T‖ / a)) * ‖z‖ *
            ((Nat.choose (q + 3) 3 : ℝ) * w ^ (q - 1)) := by
        dsimp [w]; rw [hpowz, hpowT, mul_pow, mul_pow]; field_simp [hfac_pos.ne', ha.ne']
      _ ≤ (2 * Real.exp (-a) * (1 / kappaZero)) * ‖z‖ *
            ((Nat.choose (q + 3) 3 : ℝ) * w ^ (q - 1)) := by gcongr
      _ = _ := by ring
  have hfin_le : (∑ q ∈ Finset.Icc 2 N, (Nat.choose (q + 3) 3 : ℝ) * w ^ (q - 1)) ≤
      10 * lambdaMajorant p.thetaStar * p.thetaStar := by
    have hicc : Finset.Icc 2 N = Finset.Ioc 1 N := by ext q; simp; omega
    have h1 := sum_Ioc_choose_add_three_mul_pow_le 1 N hw_nn hw_le hθs_lt
    have h53 : (Nat.choose (1 + 4) 3 : ℝ) = 10 := by norm_cast
    rw [h53, pow_one] at h1
    have hlam_nn : 0 ≤ lambdaMajorant p.thetaStar := lambdaMajorant_nonneg hθs_pos.le hθs_lt
    exact (hicc ▸ h1).trans (by gcongr)
  have hκ_pos : 0 < kappaZero := kappaZero_pos
  calc
    ‖∑ q ∈ Finset.Icc 2 N, _‖ ≤ ∑ q ∈ Finset.Icc 2 N, _ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 2 N, (2 * Real.exp (-a) / kappaZero) * ‖z‖ *
          ((Nat.choose (q + 3) 3 : ℝ) * w ^ (q - 1)) := Finset.sum_le_sum hterm_le
    _ = (2 * Real.exp (-a) / kappaZero) * ‖z‖ *
          ∑ q ∈ Finset.Icc 2 N, (Nat.choose (q + 3) 3 : ℝ) * w ^ (q - 1) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.exp (-a) / kappaZero) * ‖z‖ *
          (10 * lambdaMajorant p.thetaStar * p.thetaStar) := by gcongr
    _ = _ := by ring

/-- Theorem `thm:cxmaster` (complex master estimate): for admissible parameters `p`, `0 < C`,
admissible `β`, `c₀ ≠ 0`, `z ∈ complexPolydisc p.k c₀`, and `1 ≤ N ≤ 1 + (1/2) Re T(z)`,
$$\|F(\mathbf{z}) - \sum_{q=2}^N b_q(\mathbf{z})\| \le
  \frac{\Lambda(\vartheta^*)}{C}\binom{N+4}{3}N!
  \left(\frac{C\|\mathbf{z}\|}{\kappa_0}\right)^{N+1}
  + \frac{20\Lambda(\vartheta^*)\vartheta^*}{\kappa_0}\|\mathbf{z}\|
    e^{-\mathrm{Re}\,T(\mathbf{z})}.$$
-/
theorem complex_master_error_bound (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) {N : ℕ} (hN : 1 ≤ N)
    (hNT : (N : ℝ) ≤ 1 + (complexCutHeight C p.k p.θ z).re / 2) :
    ‖complexSummationRule C p.k p.θ β z - ∑ q ∈ Finset.Icc 2 N, homogPart β q z‖ ≤
      (lambdaMajorant p.thetaStar / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖z‖ / kappaZero) ^ (N + 1) +
      (20 * lambdaMajorant p.thetaStar * p.thetaStar / kappaZero) * ‖z‖ *
        Real.exp (-(complexCutHeight C p.k p.θ z).re) := by
  set T : ℂ := complexCutHeight C p.k p.θ z
  have hhas := hasSum_complexSummationRule p hC hβ hc₀ hz
  rw [complexSummationRule_eq_tsum p hC hβ hc₀ hz,
    cplx_tsum_Icc_add_tsum_gt (fun q ↦ homogPart β q z / ((q - 1).factorial : ℂ) *
      complexLowerGamma q T) hhas.summable hN]
  have hsum_eq : (∑ q ∈ Finset.Icc 2 N,
        homogPart β q z / ((q - 1).factorial : ℂ) * complexLowerGamma q T) -
      ∑ q ∈ Finset.Icc 2 N, homogPart β q z =
      -(∑ q ∈ Finset.Icc 2 N, homogPart β q z / ((q - 1).factorial : ℂ) *
        (((q - 1).factorial : ℂ) - complexLowerGamma q T)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hfac_ne : ((q - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac_ne]; ring
  rw [add_sub_right_comm, hsum_eq, neg_add_eq_sub]
  exact (norm_sub_le _ _).trans
    (add_le_add (complex_tail_error_bound p hC hβ hc₀ hz hN)
      (complex_head_error_bound p hC hβ hc₀ hz hN hNT))

end ComplexMasterEstimate

/-! ### Section 7.5: Global Smoothness, Taylor Expansion, and Non-Analyticity (`thm:smooth`) -/

section GlobalSmoothness

private lemma kappaOne_div_le_re_complexCutHeight (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) :
    kappaOne p.k p.θ / (C * ‖c₀‖) ≤ (complexCutHeight C p.k p.θ z).re := by
  have hk_pos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.hk
  have hk1 : (1 : ℝ) ≤ p.k := Nat.one_le_cast.mpr p.hk
  have hexp_le : -(1 : ℝ) / 2 ≤ -(1 : ℝ) / (2 * (p.k : ℝ)) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hpow2 : (1 : ℝ) / Real.sqrt 2 ≤ (2 : ℝ) ^ (-(1 : ℝ) / (2 * (p.k : ℝ))) := by
    have hsqrt : (1 : ℝ) / Real.sqrt 2 = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, one_div, neg_div, Real.rpow_neg (by norm_num)]
    rw [hsqrt]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  rw [kappaOne_admissible_eq]
  calc
    kappaZero * p.thetaK / Real.sqrt 2 / (C * ‖c₀‖)
        = kappaZero * ((1 / Real.sqrt 2) * (p.thetaK / (C * ‖c₀‖))) := by ring
    _ ≤ kappaZero * ((2 : ℝ) ^ (-(1 : ℝ) / (2 * (p.k : ℝ))) * cutHeight C p.k p.θ c₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hpow2 (cutHeight_ge_admissible_thetaK_div hC p hc₀)
        (by have := p.thetaK_pos; positivity) (Real.rpow_nonneg (by norm_num) _)) kappaZero_pos.le
    _ ≤ kappaZero * ‖complexCutHeight C p.k p.θ z‖ :=
      mul_le_mul_of_nonneg_left
        (norm_complexCutHeight_bounds hC p.hk p.hθ₀.le hc₀ hz).1 kappaZero_pos.le
    _ ≤ (complexCutHeight C p.k p.θ z).re :=
      kappaZero_mul_norm_le_re_complexCutHeight hC p.hk p.hθ₀.le hc₀ hz

private noncomputable def smoothTerm1 (C : ℝ) (p : AdmissibleParams) (N : ℕ) : ℝ :=
  (lambdaMajorant p.thetaStar / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
    (33 * C / (32 * kappaZero)) ^ (N + 1)

private noncomputable def smoothTerm2 (C : ℝ) (p : AdmissibleParams) (N : ℕ) : ℝ :=
  (33 * 20 * lambdaMajorant p.thetaStar * p.thetaStar / (32 * kappaZero)) *
    (N.factorial : ℝ) * (C / kappaOne p.k p.θ) ^ N

/-- Cauchy remainder constant for `norm_partialDerivVec_summationRule_sub_le`. -/
private noncomputable def smoothCauchyConst (C : ℝ) (p : AdmissibleParams)
    (α : MultiIndex 4) (N : ℕ) : ℝ :=
  (α.factorial : ℝ) * (2 / deltaK p.k) ^ α.degree * (smoothTerm1 C p N + smoothTerm2 C p N)

private lemma smoothCauchyConst_nonneg {C : ℝ} (hC : 0 < C) (p : AdmissibleParams)
    (α : MultiIndex 4) (N : ℕ) : 0 ≤ smoothCauchyConst C p α N := by
  have hθs_pos : 0 < p.thetaStar := p.hθ₀.trans_le p.theta_le_thetaStar
  have hlam : 0 ≤ lambdaMajorant p.thetaStar := lambdaMajorant_nonneg hθs_pos.le p.thetaStar_lt_one
  have hδ : 0 < deltaK p.k := deltaK_pos p.hk
  have hκ₀ : 0 < kappaZero := kappaZero_pos
  have hκ₁ : 0 < kappaOne p.k p.θ := kappaOne_pos p.k p.hθ₀
  dsimp [smoothCauchyConst, smoothTerm1, smoothTerm2]
  positivity

/-- Theorem `thm:smooth` (Cauchy derivative remainder bound \eqref{eq:cauchyest}):
for admissible parameters `p`, `0 < C`, admissible `β`, `1 ≤ N`, `α.degree ≤ N`, and
`c₀ ≠ 0` satisfying `2 * C * ((N : ℝ) - 1) * ‖c₀‖ ≤ kappaOne p.k p.θ`,
$$\|\partial^\alpha (\mathcal{S}B - \sum_{q=2}^N b_q)(\mathbf{c}_0)\| \le
  K(N, \alpha) \|\mathbf{c}_0\|^{N + 1 - |\alpha|}.$$ -/
theorem norm_partialDerivVec_summationRule_sub_le (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) (α : MultiIndex 4) {N : ℕ}
    (hN : 1 ≤ N) (hαN : α.degree ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c₀ : Fin 4 → ℝ}, c₀ ≠ 0 →
      2 * C * ((N : ℝ) - 1) * ‖c₀‖ ≤ kappaOne p.k p.θ →
      ‖partialDerivVec ℝ α
          (fun c ↦ summationRule C p.k p.θ β c -
            ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c) c₀‖ ≤
        K * ‖c₀‖ ^ (N + 1 - α.degree) := by
  refine ⟨smoothCauchyConst C p α N, smoothCauchyConst_nonneg hC p α N, fun {c₀} hc₀ hc₀_sm ↦ ?_⟩
  set t₀ : ℝ := ‖c₀‖
  have ht₀_pos : 0 < t₀ := norm_pos_iff.mpr hc₀
  set r : ℝ := (deltaK p.k / 2) * t₀
  have hδ_pos : 0 < deltaK p.k := deltaK_pos p.hk
  have hr_pos : 0 < r := mul_pos (half_pos hδ_pos) ht₀_pos
  set F : (Fin 4 → ℂ) → ℂ := fun z ↦
    complexSummationRule C p.k p.θ β z - ∑ q ∈ Finset.Icc 2 N, homogPart β q z
  set f : (Fin 4 → ℝ) → ℝ := fun c ↦
    summationRule C p.k p.θ β c - ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c
  set U : Set (Fin 4 → ℂ) := interior (complexPolydisc p.k c₀)
  have hF_diff : DifferentiableOn ℂ F U :=
    (differentiableOn_complexSummationRule_interior p hC hβ hc₀).sub
      (Differentiable.fun_sum fun q _ ↦ differentiable_homogPart β q).differentiableOn
  have hsub_poly : {z : Fin 4 → ℂ | ∀ i, ‖z i - ofRealPi c₀ i‖ ≤ r} ⊆ U := by
    rw [← closedBall_eq_polydisc (ofRealPi c₀) hr_pos.le,
      show U = Metric.ball (ofRealPi c₀) (deltaK p.k * t₀) from interior_complexPolydisc p.hk hc₀]
    have hδt : 0 < deltaK p.k * t₀ := mul_pos hδ_pos ht₀_pos
    exact Metric.closedBall_subset_ball (by dsimp [r]; linarith)
  set M₀ : ℝ := smoothTerm1 C p N + smoothTerm2 C p N
  have hb : ∀ z ∈ {z : Fin 4 → ℂ | ∀ i, ‖z i - ofRealPi c₀ i‖ ≤ r},
      ‖F z‖ ≤ M₀ * t₀ ^ (N + 1) := by
    intro z hz_r
    have hz : z ∈ complexPolydisc p.k c₀ := (hsub_poly.trans interior_subset) hz_r
    have hre_lower : kappaOne p.k p.θ / (C * t₀) ≤ (complexCutHeight C p.k p.θ z).re :=
      kappaOne_div_le_re_complexCutHeight p hC hc₀ hz
    have hNT : (N : ℝ) ≤ 1 + (complexCutHeight C p.k p.θ z).re / 2 := by
      have h1 : (N : ℝ) - 1 ≤ kappaOne p.k p.θ / (C * t₀) / 2 := by
        rw [div_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    have hcx := complex_master_error_bound p hC hβ hc₀ hz hN hNT
    have hz_norm : ‖z‖ ≤ (33 / 32) * t₀ :=
      (norm_le_of_mem_complexPolydisc hz).trans
        (mul_le_mul_of_nonneg_right (one_add_deltaK_le p.hk) ht₀_pos.le)
    have hθs_pos : 0 < p.thetaStar := p.hθ₀.trans_le p.theta_le_thetaStar
    have hlam_nn : 0 ≤ lambdaMajorant p.thetaStar :=
      lambdaMajorant_nonneg hθs_pos.le p.thetaStar_lt_one
    have hκ₀_pos : 0 < kappaZero := kappaZero_pos
    have hκ₁_pos : 0 < kappaOne p.k p.θ := kappaOne_pos p.k p.hθ₀
    have hterm1 : (lambdaMajorant p.thetaStar / C) * (Nat.choose (N + 4) 3 : ℝ) *
        (N.factorial : ℝ) * (C * ‖z‖ / kappaZero) ^ (N + 1) ≤
        smoothTerm1 C p N * t₀ ^ (N + 1) := by
      have hbase : C * ‖z‖ / kappaZero ≤ (33 * C / (32 * kappaZero)) * t₀ :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz_norm hC.le) hκ₀_pos.le).trans_eq
          (by ring)
      have hpow := (pow_le_pow_left₀ (by positivity) hbase (N + 1)).trans_eq (mul_pow _ _ _)
      dsimp [smoothTerm1]
      calc
        _ ≤ (lambdaMajorant p.thetaStar / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
            ((33 * C / (32 * kappaZero)) ^ (N + 1) * t₀ ^ (N + 1)) := by gcongr
        _ = _ := by ring
    have hexp_bound : Real.exp (-(complexCutHeight C p.k p.θ z).re) ≤
        (N.factorial : ℝ) * (C / kappaOne p.k p.θ) ^ N * t₀ ^ N := by
      set y : ℝ := C * t₀ / kappaOne p.k p.θ
      have hy : 0 < y := by positivity
      have hy_eq : -1 / y = -(kappaOne p.k p.θ / (C * t₀)) := by
        dsimp [y]; field_simp [hκ₁_pos.ne', hC.ne', ht₀_pos.ne']
      have he1 : Real.exp (-(complexCutHeight C p.k p.θ z).re) ≤ Real.exp (-1 / y) := by
        rw [hy_eq]; exact Real.exp_le_exp.mpr (neg_le_neg hre_lower)
      refine he1.trans ((exp_neg_inv_le_factorial_mul_pow hy hN).trans_eq ?_)
      dsimp [y]
      rw [show C * t₀ / kappaOne p.k p.θ = (C / kappaOne p.k p.θ) * t₀ by ring,
        mul_pow, mul_assoc]
    have hterm2 : (20 * lambdaMajorant p.thetaStar * p.thetaStar / kappaZero) * ‖z‖ *
        Real.exp (-(complexCutHeight C p.k p.θ z).re) ≤
        smoothTerm2 C p N * t₀ ^ (N + 1) := by
      dsimp [smoothTerm2]
      calc
        _ ≤ (20 * lambdaMajorant p.thetaStar * p.thetaStar / kappaZero) * ((33 / 32) * t₀) *
            ((N.factorial : ℝ) * (C / kappaOne p.k p.θ) ^ N * t₀ ^ N) := by gcongr
        _ = (33 * 20 * lambdaMajorant p.thetaStar * p.thetaStar / (32 * kappaZero)) *
            (N.factorial : ℝ) * (C / kappaOne p.k p.θ) ^ N * (t₀ * t₀ ^ N) := by ring
        _ = _ := by rw [← pow_succ']
    calc
      ‖F z‖ ≤ _ := hcx
      _ ≤ smoothTerm1 C p N * t₀ ^ (N + 1) + smoothTerm2 C p N * t₀ ^ (N + 1) :=
        add_le_add hterm1 hterm2
      _ = M₀ * t₀ ^ (N + 1) := by dsimp [M₀]; ring
  have hFf : ∀ᶠ y in 𝓝 c₀, F (ofRealPi y) = (f y : ℂ) :=
    Filter.Eventually.of_forall fun y ↦ by
      dsimp [F, f]; rw [complexSummationRule_ofRealPi p hC hβ y]
      simp [Complex.ofReal_sum, homogPart_ofRealPi]
  refine (cauchy_polydisc_real_ineq isOpen_interior hF_diff hr_pos hsub_poly hb hFf α).trans_eq ?_
  have hr_inv : r⁻¹ = (2 / deltaK p.k) * t₀⁻¹ := by dsimp [r]; rw [mul_inv, inv_div]
  have ht₀_pow : (t₀⁻¹) ^ α.degree * t₀ ^ (N + 1) = t₀ ^ (N + 1 - α.degree) := by
    rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero α.degree ht₀_pos.ne'),
      ← pow_add, show N + 1 - α.degree + α.degree = N + 1 by omega]
  rw [hr_inv, mul_pow]
  calc
    (α.factorial : ℝ) * ((2 / deltaK p.k) ^ α.degree * (t₀⁻¹) ^ α.degree) * (M₀ * t₀ ^ (N + 1))
        = (α.factorial : ℝ) * (2 / deltaK p.k) ^ α.degree * M₀ *
            ((t₀⁻¹) ^ α.degree * t₀ ^ (N + 1)) := by ring
    _ = smoothCauchyConst C p α N * t₀ ^ (N + 1 - α.degree) := by rw [ht₀_pow]; rfl

private lemma partialDerivVec_finset_sum_real {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (α : MultiIndex d)
    (hf : ∀ i ∈ s, ContDiffAt ℝ α.degree (f i) x) :
    partialDerivVec ℝ α (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDerivVec ℝ α (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => have h0 : (fun _ : Fin d → ℝ ↦ (0 : ℝ)) = 0 := rfl; simp [h0]
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hsum, partialDerivVec_add (hf a (Finset.mem_insert_self a s))
      (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma partialDerivVec_contDiffAt_real {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    {k : ℕ} (α : MultiIndex d) (hf : ContDiffAt ℝ (k + α.degree : ℕ) f x) :
    ContDiffAt ℝ k (partialDerivVec ℝ α f) x := by
  let v : Fin α.degree → Fin d → ℝ := fun m ↦ Pi.single (α.coordFun m) 1
  let evalCLM : ((Fin d → ℝ) [×α.degree]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun L ↦ L v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (∏ m, ‖v m‖) fun L ↦ by rw [Real.norm_eq_abs, mul_comm]; exact L.le_opNorm v
  exact evalCLM.contDiff.contDiffAt.comp x (hf.iteratedFDeriv_right (m := k) (by norm_cast))

private lemma summationRule_smooth_and_deriv (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    ContDiff ℝ (⊤ : ℕ∞) (summationRule C p.k p.θ β) ∧
      ∀ α : MultiIndex 4, 0 < α.degree →
        partialDerivVec ℝ α (summationRule C p.k p.θ β) 0 =
          if 2 ≤ α.degree then (α.factorial : ℝ) * β α else 0 := by
  have hcompl_open : IsOpen ({(0 : Fin 4 → ℝ)}ᶜ) := isClosed_singleton.isOpen_compl
  have hg_an := summationRule_analyticOnNhd p hC hβ
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (summationRule C p.k p.θ β) ({(0 : Fin 4 → ℝ)}ᶜ) :=
    (hg_an.contDiffOn hcompl_open.uniqueDiffOn).of_le le_top
  have hg_cont : ContinuousAt (summationRule C p.k p.θ β) 0 := by
    rw [ContinuousAt, summationRule_zero]
    have hcont : Continuous (fun c : Fin 4 → ℝ ↦ 10 * lambdaMajorant p.θ * C * ‖c‖ ^ 2) :=
      continuous_const.mul (continuous_norm.pow 2)
    have hmaj : Filter.Tendsto (fun c : Fin 4 → ℝ ↦ 10 * lambdaMajorant p.θ * C * ‖c‖ ^ 2)
        (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto (0 : Fin 4 → ℝ)
    refine squeeze_zero_norm (fun c ↦ ?_) hmaj
    rw [Real.norm_eq_abs]
    exact abs_summationRule_le hC p.hk p.hθ₀ p.hθ₁ hβ c
  let L : MultiIndex 4 → ℝ := fun α ↦ if 2 ≤ α.degree then (α.factorial : ℝ) * β α else 0
  have hlim : ∀ α : MultiIndex 4, 0 < α.degree →
      Filter.Tendsto (partialDerivVec ℝ α (summationRule C p.k p.θ β)) (𝓝[≠] 0) (𝓝 (L α)) := by
    intro α _
    set N : ℕ := α.degree + 1
    have hN : 1 ≤ N := by omega
    have hαN : α.degree ≤ N := by omega
    obtain ⟨K, _, hK⟩ := norm_partialDerivVec_summationRule_sub_le p hC hβ α hN hαN
    let P : (Fin 4 → ℝ) → ℝ := fun c ↦ ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c
    have hP_cd : ContDiff ℝ ω P := ContDiff.sum fun q _ ↦ contDiff_homogPartReal β q
    have hP_pd_cont : Continuous (partialDerivVec ℝ α P) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (partialDerivVec_contDiffAt_real (k := 0) α
          (hP_cd.contDiffAt.of_le le_top)).continuousAt
    have hP_zero : partialDerivVec ℝ α P 0 = L α := by
      rw [show P = fun y ↦ ∑ q ∈ Finset.Icc 2 N, homogPartReal β q y from rfl,
        partialDerivVec_finset_sum_real _ _ _ _ fun q _ ↦ (contDiff_homogPartReal β q).contDiffAt]
      simp_rw [partialDerivVec_homogPartReal_zero]
      by_cases hα2 : 2 ≤ α.degree
      · simp only [L, hα2, ↓reduceIte]
        rw [Finset.sum_eq_single α.degree (fun _ _ hne ↦ by simp [hne.symm])
          (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨hα2, by omega⟩) hmem)]
        simp
      · simp only [L, hα2, ↓reduceIte]
        exact Finset.sum_eq_zero fun q hq ↦ by
          have := (Finset.mem_Icc.mp hq).1; simp [show α.degree ≠ q by omega]
    have hP_tend : Filter.Tendsto (partialDerivVec ℝ α P) (𝓝[≠] 0) (𝓝 (L α)) :=
      hP_zero ▸ hP_pd_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hκ₁_pos : 0 < kappaOne p.k p.θ := kappaOne_pos p.k p.hθ₀
    have hr_pos : 0 < kappaOne p.k p.θ / (2 * C * (N : ℝ)) := by positivity
    have hrem_tend : Filter.Tendsto
        (fun c ↦ partialDerivVec ℝ α (fun y ↦ summationRule C p.k p.θ β y - P y) c)
        (𝓝[≠] 0) (𝓝 0) := by
      have hmaj : Filter.Tendsto (fun c : Fin 4 → ℝ ↦ K * ‖c‖ ^ (N + 1 - α.degree))
          (𝓝[≠] 0) (𝓝 0) := by
        have h0 : K * ‖(0 : Fin 4 → ℝ)‖ ^ (N + 1 - α.degree) = 0 := by
          simp [show N + 1 - α.degree ≠ 0 by omega]
        exact h0 ▸ (continuous_const.mul (continuous_norm.pow _)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine squeeze_zero_norm' (eventually_nhdsWithin_iff.mpr ?_) hmaj
      filter_upwards [Metric.ball_mem_nhds (0 : Fin 4 → ℝ) hr_pos] with c hc_ball hc_ne
      rw [mem_ball_zero_iff, lt_div_iff₀' (by positivity : 0 < 2 * C * (N : ℝ))] at hc_ball
      have hc_sm : 2 * C * ((N : ℝ) - 1) * ‖c‖ ≤ kappaOne p.k p.θ := by
        have hle1 : 2 * C * ((N : ℝ) - 1) * ‖c‖ ≤ 2 * C * (N : ℝ) * ‖c‖ := by
          have : (N : ℝ) - 1 ≤ (N : ℝ) := by linarith
          gcongr
        linarith
      exact hK hc_ne hc_sm
    have hsplit : ∀ᶠ c in 𝓝[≠] (0 : Fin 4 → ℝ),
        partialDerivVec ℝ α (summationRule C p.k p.θ β) c =
          partialDerivVec ℝ α (fun y ↦ summationRule C p.k p.θ β y - P y) c +
            partialDerivVec ℝ α P c := by
      refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun c (hc : c ≠ 0) ↦ ?_)
      have hf_cd : ContDiffAt ℝ α.degree (summationRule C p.k p.θ β) c :=
        (hg_an c hc).contDiffAt.of_le le_top
      have hP_at : ContDiffAt ℝ α.degree P c := hP_cd.contDiffAt.of_le le_top
      have hsum_fun : summationRule C p.k p.θ β =
          (fun y ↦ summationRule C p.k p.θ β y - P y) + P := by ext y; dsimp; ring
      conv_lhs => rw [hsum_fun, partialDerivVec_add (hf_cd.sub hP_at) hP_at]
    exact (zero_add (L α) ▸ hrem_tend.add hP_tend).congr' (hsplit.mono fun _ h ↦ h.symm)
  exact flatness_smooth_and_deriv_global L hg_smooth hg_cont hlim

/-- Theorem `thm:smooth` (Theorem 1.2(iv), global $C^\infty$ smoothness):
for admissible parameters `p`, `0 < C`, and admissible `β`, `summationRule C p.k p.θ β` is
$C^\infty$ on all of $\mathbb{R}^4$. -/
theorem summationRule_contDiff (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    ContDiff ℝ (⊤ : ℕ∞) (summationRule C p.k p.θ β) :=
  (summationRule_smooth_and_deriv p hC hβ).1

/-- Theorem `thm:smooth` (Theorem 1.2(iv), origin Taylor derivatives):
for every multi-index `α : MultiIndex 4`,
$\partial^\alpha (\mathcal{S} B)(0) = \alpha! \, \beta(\alpha)$ when $|\alpha| \ge 2$, and $0$ when
$|\alpha| \le 1$. -/
theorem partialDerivVec_summationRule_zero (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) (α : MultiIndex 4) :
    partialDerivVec ℝ α (summationRule C p.k p.θ β) 0 =
      if 2 ≤ α.degree then (α.factorial : ℝ) * β α else 0 := by
  rcases Nat.eq_zero_or_pos α.degree with hdeg | hpos
  · have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα
    simp [partialDerivVec_zero, summationRule_zero]
  · exact (summationRule_smooth_and_deriv p hC hβ).2 α hpos

/-- First Fréchet derivative of `summationRule C p.k p.θ β` at the origin $0 \in \mathbb{R}^4$
vanishes. -/
theorem fderiv_summationRule_zero (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    fderiv ℝ (summationRule C p.k p.θ β) 0 = 0 := by
  have hcd : ContDiffAt ℝ (1 : ℕ) (summationRule C p.k p.θ β) 0 :=
    ((summationRule_contDiff p hC hβ).contDiffAt).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hbasis : ∀ j : Fin 4,
      fderiv ℝ (summationRule C p.k p.θ β) 0 (Pi.single j 1) = 0 := by
    intro j
    have hpd0 : partialDerivVec ℝ (0 : MultiIndex 4) (summationRule C p.k p.θ β) =
        summationRule C p.k p.θ β := by
      ext y; exact partialDerivVec_zero _ y
    have hsing := partialDerivVec_single_add j (0 : MultiIndex 4) (by simpa using hcd)
    rw [add_zero, hpd0] at hsing
    rw [← hsing, partialDerivVec_summationRule_zero p hC hβ (Pi.single j 1)]
    simp
  ext v
  calc
    fderiv ℝ (summationRule C p.k p.θ β) 0 v
        = fderiv ℝ (summationRule C p.k p.θ β) 0 (∑ j : Fin 4, v j • Pi.single j 1) :=
          congrArg _ (pi_eq_sum_univ' v)
    _ = 0 := by simp [map_sum, map_smul, hbasis]

/-- Theorem `thm:smooth` (impossibility of real-analytic asymptotic realization):
if the formal series $B$ fails to converge on any open ball around $0$, then no function
$f : \mathbb{R}^4 \to \mathbb{R}$ asymptotic to $B$ to all orders can be real-analytic at $0$. -/
theorem not_analyticAt_of_divergent_formalBetaSum {β : MultiIndex 4 → ℝ}
    (hdiv : ¬ ∃ r : ℝ, 0 < r ∧ ∀ c : Fin 4 → ℝ, ‖c‖ < r →
      Summable (fun q : {q : ℕ // 2 ≤ q} ↦ homogPartReal β q.1 c))
    {f : (Fin 4 → ℝ) → ℝ}
    (hasy : ∀ N : ℕ,
      (fun c : Fin 4 → ℝ ↦ f c - ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c) =o[𝓝[≠] 0]
        (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ N)) :
    ¬ AnalyticAt ℝ f 0 := by
  intro hf
  obtain ⟨r, hr, hsum⟩ := unique_graded_asymptotic_expansion_analyticAt_punctured
    (by decide : 0 < 4) hf (fun q c t ↦ homogPartReal_smul β q t c) hasy
  exact hdiv ⟨r, hr, fun c hc ↦ (hsum c hc).1⟩

/-- Theorem `thm:smooth` (Theorem 1.2(iv), non-analyticity of $\mathcal{S} B$ at $0$):
if the formal series $B$ fails to converge on any open ball around $0$, then
`summationRule C p.k p.θ β` is not real-analytic at $0 \in \mathbb{R}^4$. -/
theorem not_analyticAt_summationRule_zero (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (hdiv : ¬ ∃ r : ℝ, 0 < r ∧ ∀ c : Fin 4 → ℝ, ‖c‖ < r →
      Summable (fun q : {q : ℕ // 2 ≤ q} ↦ homogPartReal β q.1 c)) :
    ¬ AnalyticAt ℝ (summationRule C p.k p.θ β) 0 :=
  not_analyticAt_of_divergent_formalBetaSum hdiv fun N ↦
    (summationRule_isLittleO_pow hC p.hk p.hθ₀ p.hθ₁ hβ N).mono nhdsWithin_le_nhds

end GlobalSmoothness

/-! ### Remark `rem:hartogs`: Obstruction to Punctured-Ball Holomorphic Asymptotics -/

section HartogsObstruction

/-- Remark `rem:hartogs`: if the formal series $B$ fails to converge on any open ball around
$0 \in \mathbb{R}^4$, then there exist no $r > 0$ and holomorphic function
$f : \mathbb{C}^4 \to \mathbb{C}$ on the punctured ball $\{0 < \|\mathbf{z}\|_\infty < r\}$
whose real restriction is asymptotic to $B$ to all orders at $0$. -/
theorem not_exists_holomorphic_puncturedBall_asymptotic {β : MultiIndex 4 → ℝ}
    (hdiv : ¬ ∃ r : ℝ, 0 < r ∧ ∀ c : Fin 4 → ℝ, ‖c‖ < r →
      Summable (fun q : {q : ℕ // 2 ≤ q} ↦ homogPartReal β q.1 c)) :
    ¬ ∃ (r : ℝ) (f : (Fin 4 → ℂ) → ℂ), 0 < r ∧
      DifferentiableOn ℂ f (Metric.ball 0 r \ {0}) ∧
      ∀ N : ℕ,
        (fun c : Fin 4 → ℝ ↦
            (f (ofRealPi c)).re - ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c) =o[𝓝[≠] 0]
          (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ N) := by
  rintro ⟨r, f, hr, hf, hasy⟩
  have hΔU : (Set.univ.pi fun _ : Fin 4 ↦ Metric.ball (0 : ℂ) (r / 2)) ⊆
      Metric.ball (0 : Fin 4 → ℂ) r := by
    intro z hz
    rw [mem_ball_zero_iff]
    have hr2 : 0 < r / 2 := half_pos hr
    have hle : ‖z‖ ≤ r / 2 := (pi_norm_le_iff_of_nonneg hr2.le).mpr fun j ↦
      (mem_ball_zero_iff.mp (Set.mem_univ_pi.mp hz j)).le
    linarith
  have hKr : ({0} : Set (Fin 4 → ℂ)) ⊆
      Set.univ.pi fun _ : Fin 4 ↦ Metric.closedBall (0 : ℂ) 0 :=
    Set.singleton_subset_iff.mpr (Set.mem_univ_pi.mpr fun _ ↦ Metric.mem_closedBall_self le_rfl)
  have hconn : IsConnected
      ((Set.univ.pi fun _ : Fin 4 ↦ Metric.ball (0 : ℂ) (r / 2)) \ {0}) :=
    Complex.isConnected_pi_ball_diff_singleton (by decide : 1 ≤ 4) (fun _ ↦ half_pos hr)
  obtain ⟨F, hFd, hFeq, _⟩ := Complex.exists_differentiableOn_eqOn_sdiff
    (by decide : 2 ≤ 4) Metric.isOpen_ball (fun _ ↦ le_rfl) (fun _ ↦ half_pos hr)
    hΔU isClosed_singleton hKr hconn hf
  have hF_an : AnalyticAt ℂ F (ofRealPi (0 : Fin 4 → ℝ)) := by
    rw [ofRealPi_zero]
    exact (hFd.analyticOnNhd_of_finiteDimensional Metric.isOpen_ball) 0 (Metric.mem_ball_self hr)
  let g : (Fin 4 → ℝ) → ℝ := fun c ↦ (F (ofRealPi c)).re
  have hg_an : AnalyticAt ℝ g 0 := by
    have h1 : AnalyticAt ℝ (fun c : Fin 4 → ℝ ↦ F (ofRealPi c)) 0 := by
      simpa [Function.comp_def] using hF_an.restrictScalars.comp ((ofRealPiCLM 4).analyticAt 0)
    simpa [g, Function.comp_def] using (Complex.reCLM.analyticAt _).comp h1
  have hmem_nhds : Metric.ball (0 : Fin 4 → ℝ) r \ {0} ∈ 𝓝[≠] (0 : Fin 4 → ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr)) self_mem_nhdsWithin
  have hg_asy : ∀ N : ℕ,
      (fun c : Fin 4 → ℝ ↦ g c - ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c) =o[𝓝[≠] 0]
        (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ N) := by
    intro N
    refine (hasy N).congr' (Eventually.mono hmem_nhds fun c hc ↦ ?_) EventuallyEq.rfl
    have hofReal_mem : ofRealPi c ∈ Metric.ball (0 : Fin 4 → ℂ) r \ {0} := by
      refine ⟨?_, fun h0 ↦ hc.2 (ofRealPi_injective 4 (h0.trans ofRealPi_zero.symm))⟩
      simpa [mem_ball_zero_iff, norm_ofRealPi] using hc.1
    dsimp [g]
    rw [hFeq hofReal_mem]
  exact not_analyticAt_of_divergent_formalBetaSum hdiv hg_asy hg_an

/-- Remark `rem:hartogs` (complex-valued asymptotic variant): if the formal series $B$ fails to
converge on any open ball around $0 \in \mathbb{R}^4$, then no holomorphic function on a punctured
complex ball $\{0 < \|\mathbf{z}\|_\infty < r\} \subset \mathbb{C}^4$ can satisfy
$f(\mathbf{c}) - \sum_{q=2}^N b_q(\mathbf{c}) = o(\|\mathbf{c}\|^N)$ as $\mathbf{c} \to 0$. -/
theorem not_exists_holomorphic_puncturedBall_asymptotic_complex {β : MultiIndex 4 → ℝ}
    (hdiv : ¬ ∃ r : ℝ, 0 < r ∧ ∀ c : Fin 4 → ℝ, ‖c‖ < r →
      Summable (fun q : {q : ℕ // 2 ≤ q} ↦ homogPartReal β q.1 c)) :
    ¬ ∃ (r : ℝ) (f : (Fin 4 → ℂ) → ℂ), 0 < r ∧
      DifferentiableOn ℂ f (Metric.ball 0 r \ {0}) ∧
      ∀ N : ℕ,
        (fun c : Fin 4 → ℝ ↦
            f (ofRealPi c) - ∑ q ∈ Finset.Icc 2 N, (homogPartReal β q c : ℂ)) =o[𝓝[≠] 0]
          (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ N) := by
  rintro ⟨r, f, hr, hf, hasy⟩
  refine not_exists_holomorphic_puncturedBall_asymptotic hdiv ⟨r, f, hr, hf, fun N ↦ ?_⟩
  have hre : (fun c : Fin 4 → ℝ ↦
      ((f (ofRealPi c) - ∑ q ∈ Finset.Icc 2 N, (homogPartReal β q c : ℂ)).re)) =
      fun c : Fin 4 → ℝ ↦ (f (ofRealPi c)).re - ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c := by
    ext c
    simp [Complex.sub_re]
  rw [← hre]
  exact (Complex.reCLM.isBigO_comp _ _).trans_isLittleO (hasy N)

end HartogsObstruction

end Papers.arxiv_2609_29605
