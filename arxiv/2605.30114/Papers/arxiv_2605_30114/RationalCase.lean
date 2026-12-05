/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, "On the coefficient
   formula for de Branges-Rovnyak norms", arXiv:2605.30114 (v3),
   https://arxiv.org/abs/2605.30114v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30114.Defs
public import PaperLib.Analysis.DeBrangesRovnyak.RationalRange

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.EuclideanDomain

/-!
# The Rational Case (Section 5)

Formalizes Section 5 of Thomas Ransford, *"On the coefficient formula for
de Branges--Rovnyak norms"*, `arXiv:2605.30114v3`: rationality equivalences
(`isRationalHInfty_equivalences`), Costara–Ransford pole range `\eqref{E:rationalH(b)}`
(`mem_range_toHardy_iff_rational_poles`), conditional series limits (`HasCoeffSeriesLimit`),
growth vs. pole simplicity (`\label{L:bdedcoeffs}`: `lemma_bdedcoeffs_simple_of_growth`,
`lemma_bdedcoeffs_bounded_of_simple`), and Theorem `\label{T:rational}`
(`rational_case_mem_and_norm_sq`, `HasSimpleCirclePoles`, `rational_case_simple_poles_converse`,
`rational_case_multiple_pole_diverges`).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_30114

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProduct InnerProductSpace NNReal Polynomial
open TauCeti DeBrangesRovnyak

/-! ### 1. Private Polynomial, Taylor-Coefficient, and Factorization Helpers -/

private lemma diskTaylorCoeff_congr_ball {g h : ℂ → ℂ}
    (hgh : ∀ z ∈ ball (0 : ℂ) 1, g z = h z) (n : ℕ) :
    Complex.diskTaylorCoeff g n = Complex.diskTaylorCoeff h n := by
  simp only [Complex.diskTaylorCoeff_def]
  exact congrArg (· / (n.factorial : ℂ)) (Filter.EventuallyEq.iteratedDeriv_eq n
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hgh))

private lemma diskTaylorCoeff_add_of_differentiableOn {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (n : ℕ) :
    Complex.diskTaylorCoeff (fun z ↦ g z + h z) n =
      Complex.diskTaylorCoeff g n + Complex.diskTaylorCoeff h n := by
  have hca {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) : ContDiffAt ℂ n f 0 :=
    ((hf.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt).of_le le_top
  change Complex.diskTaylorCoeff (g + h) n = _
  rw [Complex.diskTaylorCoeff_def, iteratedDeriv_add (hca hg) (hca hh),
    Complex.diskTaylorCoeff_def, Complex.diskTaylorCoeff_def, add_div]

private lemma diskTaylorCoeff_poly (P : ℂ[X]) (n : ℕ) :
    Complex.diskTaylorCoeff (fun z : ℂ ↦ P.eval z) n = P.coeff n := by
  rw [diskTaylorCoeff_congr_ball (fun z hz ↦ (evalHInftyDisc_polyHInfty P hz).symm) n,
    diskTaylorCoeff_evalHInftyDisc_eq_hardyBasis_repr]
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [polyHInfty_add, analyticToeplitz_add, add_apply, map_add, lp.coeFn_add, Pi.add_apply,
      h₁, h₂, Polynomial.coeff_add]
  | monomial k c =>
    have hk : analyticToeplitz (polyHInfty (Polynomial.monomial k c)) (hardyBasis 0) =
        c • hardyBasis k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, polyHInfty_mul, polyHInfty_C, smul_mul_assoc,
        one_mul, polyHInfty_pow, polyHInfty_X, analyticToeplitz_smul, smul_apply]
      congr 1; induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', analyticToeplitz_mul, ContinuousLinearMap.comp_apply,
          analyticToeplitz_hInftyCoord, ih, hardyShift_hardyBasis]
    rw [hk, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
      lp.single_apply, Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk]

private lemma diskTaylorCoeff_poly_mul (P : ℂ[X]) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (n : ℕ) :
    Complex.diskTaylorCoeff (fun z ↦ P.eval z * g z) n =
      ∑ j ∈ Finset.range (n + 1), P.coeff j * Complex.diskTaylorCoeff g (n - j) :=
  (diskTaylorCoeff_mul_of_differentiableOn P.differentiable.differentiableOn hg n).trans
    (Finset.sum_congr rfl fun j _ ↦ by rw [diskTaylorCoeff_poly])

private lemma diskTaylorCoeff_mul_poly {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (P : ℂ[X]) (n : ℕ) :
    Complex.diskTaylorCoeff (fun z ↦ g z * P.eval z) n =
      ∑ j ∈ Finset.range (n + 1), Complex.diskTaylorCoeff g j * P.coeff (n - j) :=
  (diskTaylorCoeff_mul_of_differentiableOn hg P.differentiable.differentiableOn n).trans
    (Finset.sum_congr rfl fun j _ ↦ by rw [diskTaylorCoeff_poly])

private lemma hasSum_diskTaylorCoeff_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Complex.diskTaylorCoeff f n * z ^ n) (f z) := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hr0 : (0 : ℝ≥0) < r := by change (0 : ℝ) < (‖z‖ + 1) / 2; linarith [norm_nonneg z]
  have hzr : ‖z‖ < (r : ℝ) := by change ‖z‖ < (‖z‖ + 1) / 2; linarith
  have hr1 : (r : ℝ) < 1 := by change (‖z‖ + 1) / 2 < 1; linarith
  have hc := (hf.mono (closedBall_subset_ball hr1)).hasFPowerSeriesOnBall hr0
  have hcoeff (n : ℕ) : (cauchyPowerSeries f 0 r).coeff n = Complex.diskTaylorCoeff f n := by
    have h1 := hc.factorial_smul 1 n; rw [← iteratedDeriv_eq_iteratedFDeriv] at h1
    have h2 : (n.factorial : ℂ) * (cauchyPowerSeries f 0 r).coeff n = iteratedDeriv n f 0 := by
      change (n.factorial : ℂ) * (cauchyPowerSeries f 0 r n fun _ ↦ 1) = iteratedDeriv n f 0
      rw [← nsmul_eq_mul]; exact h1
    rw [Complex.diskTaylorCoeff_def, ← h2, mul_comm,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hz_em : z ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right]; exact_mod_cast (show ‖z‖₊ < r by exact_mod_cast hzr)
  have hzc : HasSum (fun n : ℕ ↦ (cauchyPowerSeries f 0 r) n fun _ ↦ z) (f z) := by
    simpa only [zero_add] using hc.hasSum hz_em
  exact hzc.congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, hcoeff n, mul_comm]

private lemma coprime_rational_quot_unique_const {p₁ q₁ p₂ q₂ : ℂ[X]}
    (hcop₁ : IsCoprime p₁ q₁) (hcop₂ : IsCoprime p₂ q₂)
    (hq₁ : ∀ z ∈ ball (0 : ℂ) 1, q₁.eval z ≠ 0) (hq₂ : ∀ z ∈ ball (0 : ℂ) 1, q₂.eval z ≠ 0)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, p₁.eval z / q₁.eval z = p₂.eval z / q₂.eval z) :
    ∃ c : ℂ, c ≠ 0 ∧ p₁ = Polynomial.C c * p₂ ∧ q₁ = Polynomial.C c * q₂ := by
  let P : ℂ[X] := p₁ * q₂ - p₂ * q₁
  let x : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)
  have hx_ball (n : ℕ) : x n ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hx_inj : Function.Injective x := fun m n hmn ↦ Nat.cast_injective (R := ℝ) (by
    have h : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_injective (Complex.ofReal_injective hmn); linarith)
  have hP0 : P = 0 := by
    by_contra hPne
    have hsub : Set.range x ⊆ (P.roots.toFinset : Set ℂ) := by
      rintro _ ⟨n, rfl⟩
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr ?_)
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        sub_eq_zero]
      exact (div_eq_div_iff (hq₁ _ (hx_ball n)) (hq₂ _ (hx_ball n))).mp (heq _ (hx_ball n))
    exact (Set.infinite_range_of_injective hx_inj).not_finite
      ((P.roots.toFinset.finite_toSet).subset hsub)
  have hmul_eq : p₁ * q₂ = p₂ * q₁ := sub_eq_zero.mp hP0
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd
    (hcop₂.symm.dvd_of_dvd_mul_left ⟨p₁, hmul_eq.symm.trans (mul_comm p₁ q₂)⟩)
    (hcop₁.symm.dvd_of_dvd_mul_left ⟨p₂, hmul_eq.trans (mul_comm p₂ q₁)⟩)
  obtain ⟨c, hc_unit, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hq_eq : q₁ = Polynomial.C c * q₂ := by rw [← hu, ← hcu, mul_comm]
  have hq₂_ne : q₂ ≠ 0 := fun h0 ↦ hq₂ 0 (mem_ball_self zero_lt_one) (by simp [h0])
  refine ⟨c, isUnit_iff_ne_zero.mp hc_unit, mul_right_cancel₀ hq₂_ne ?_, hq_eq⟩
  rw [hmul_eq, hq_eq]; ring

private lemma forall_rootMultiplicity_le_one_iff_nodup {q q_ext : ℂ[X]} {L : List ℂ}
    (hL : ∀ ζ ∈ L, ‖ζ‖ = 1) (hq_fac : q = prodPoly L * q_ext)
    (hq_ext : ∀ z ∈ closedBall (0 : ℂ) 1, q_ext.eval z ≠ 0) :
    (∀ ζ : ℂ, ‖ζ‖ = 1 → q.rootMultiplicity ζ ≤ 1) ↔ L.Nodup := by
  have hprod_cnt (M : List ℂ) (ζ : ℂ) : (prodPoly M).rootMultiplicity ζ = M.count ζ := by
    induction M with
    | nil => simp
    | cons ξ M ih =>
      rw [prodPoly_cons, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero ξ) (prodPoly_ne_zero M)), ih, List.count_cons]
      by_cases h : ξ = ζ
      · subst h; simp [Polynomial.rootMultiplicity_X_sub_C, add_comm]
      · simp [Polynomial.rootMultiplicity_X_sub_C, h, Ne.symm h]
  have hq_ext_ne : q_ext ≠ 0 := fun h0 ↦ hq_ext 0 (mem_closedBall_self zero_le_one) (by simp [h0])
  have hcount (ζ : ℂ) (hζ : ‖ζ‖ = 1) : q.rootMultiplicity ζ = L.count ζ := by
    rw [hq_fac, Polynomial.rootMultiplicity_mul (mul_ne_zero (prodPoly_ne_zero L) hq_ext_ne),
      hprod_cnt, Polynomial.rootMultiplicity_eq_zero (hq_ext ζ (by simp [hζ])), add_zero]
  rw [List.nodup_iff_count_le_one]
  refine ⟨fun h ζ ↦ ?_, fun h ζ hζ ↦ (hcount ζ hζ).symm ▸ h ζ⟩
  by_cases hζ : ζ ∈ L
  · exact (hcount ζ (hL ζ hζ)).symm ▸ h ζ (hL ζ hζ)
  · simp [List.count_eq_zero_of_not_mem hζ]

private lemma hardyBasis_repr_adjoint_polyHInfty (P : ℂ[X]) (u : HardySpace) (m : ℕ) :
    hardyBasis.repr (((analyticToeplitz (polyHInfty P))†) u) m =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        starRingEnd ℂ (P.coeff j) * hardyBasis.repr u (m + j) := by
  rw [hardyBasis_repr_adjoint_analyticToeplitz]
  have hcoeff (j : ℕ) :
      Complex.diskTaylorCoeff (Complex.evalHInftyDisc (polyHInfty P)) j = P.coeff j := by
    rw [diskTaylorCoeff_congr_ball (fun z hz ↦ evalHInftyDisc_polyHInfty P hz) j,
      diskTaylorCoeff_poly]
  simp_rw [hcoeff]
  exact tsum_eq_sum (s := Finset.range (P.natDegree + 1)) fun j hj ↦ by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range, not_lt] at hj; omega),
      map_zero, zero_mul]

private lemma hInfty_mul_polyHInfty_eq {r : ℂ[X]}
    (hr_closed : ∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0)
    (u : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (s : ℂ[X])
    (hs : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc u z = s.eval z / r.eval z) :
    u * polyHInfty r = polyHInfty s := by
  apply Subtype.ext; apply BoundedContinuousFunction.ext; intro z
  rw [← Complex.bcfZeroExtend_of_mem _ z.2, ← Complex.bcfZeroExtend_of_mem _ z.2,
    ← Complex.evalHInftyDisc_def, ← Complex.evalHInftyDisc_def,
    Complex.evalHInftyDisc_mul_of_mem _ _ z.2, hs z.1 z.2, evalHInftyDisc_polyHInfty r z.2,
    evalHInftyDisc_polyHInfty s z.2, div_mul_cancel₀ _ (hr_closed z.1 (ball_subset_closedBall z.2))]

private lemma fejerRiesz_adjoint_iff
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hrat : Complex.IsRationalHInfty b) :
    ∃ p q : ℂ[X], IsCoprime p q ∧ (∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, smirnovQuot a b z = p.eval z / q.eval z) ∧
      ∀ f g : HardySpace,
        (((analyticToeplitz b)†) f = ((analyticToeplitz a)†) g ↔
          ((analyticToeplitz (polyHInfty p))†) f = ((analyticToeplitz (polyHInfty q))†) g) := by
  obtain ⟨p, q, r, hcop, hq_ball, _, _, hr_closed, _, _, _, ha_eval, hb_eval⟩ :=
    exists_fejerRiesz_triple_of_isRationalHInfty hab hrat
  have ha_mul : a * polyHInfty r = polyHInfty q := hInfty_mul_polyHInfty_eq hr_closed a q ha_eval
  have hb_mul : b * polyHInfty r = polyHInfty p := hInfty_mul_polyHInfty_eq hr_closed b p hb_eval
  have hquot : ∀ z ∈ ball (0 : ℂ) 1, smirnovQuot a b z = p.eval z / q.eval z := fun z hz ↦ by
    rw [smirnovQuot_apply, ha_eval z hz, hb_eval z hz,
      div_div_div_cancel_right₀ (hr_closed z (ball_subset_closedBall hz))]
  obtain ⟨w, hw⟩ := isUnit_polyHInfty_of_ne_zero_closedBall hr_closed
  have hcomp (u v : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (x : HardySpace) :
      ((analyticToeplitz v)†) (((analyticToeplitz u)†) x) = ((analyticToeplitz (u * v))†) x := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
      ← analyticToeplitz_mul]
  have hr_inj : Function.Injective ((analyticToeplitz (polyHInfty r))†) := fun x y hxy ↦ by
    have h1 := congrArg ((analyticToeplitz (w⁻¹ : _))†) hxy
    rwa [hcomp _ _ x, hcomp _ _ y, ← hw, Units.mul_inv, analyticToeplitz_one,
      ContinuousLinearMap.adjoint_one, one_apply_eq_self, one_apply_eq_self] at h1
  refine ⟨p, q, hcop, hq_ball, hquot, fun f g ↦ ⟨fun h ↦ ?_, fun h ↦ hr_inj ?_⟩⟩
  · have h0 := congrArg ((analyticToeplitz (polyHInfty r))†) h
    rwa [hcomp b _ f, hcomp a _ g, hb_mul, ha_mul] at h0
  · rwa [hcomp b _ f, hcomp a _ g, hb_mul, ha_mul]

/-! ### 2. Rationality Equivalences and Boundary-Pole Range Characterization -/

/-- Rationality equivalences across a Pythagorean pair `(a, b)` (`arXiv:2605.30114v3`, Section 5,
`arXiv_R2.tex:646-649`): `b` is rational iff both `b` and `a` are rational iff the Smirnov quotient
$\phi = b / a$ is rational on $B(0, 1)$. -/
theorem isRationalHInfty_equivalences
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    (Complex.IsRationalHInfty b ↔
      Complex.IsRationalHInfty b ∧ Complex.IsRationalHInfty a) ∧
    (Complex.IsRationalHInfty b ↔
      ∃ p q : ℂ[X], q ≠ 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, smirnovQuot a b z * q.eval z = p.eval z) := by
  refine ⟨⟨fun hb ↦ ⟨hb, isRationalHInfty_mate hab hb⟩, fun h ↦ h.1⟩, ?_⟩
  rw [isRationalHInfty_iff_quotient_rational hab]
  refine ⟨fun ⟨p, q, hq, heq⟩ ↦ ⟨p, q, hq, fun z hz ↦ ?_⟩,
    fun ⟨p, q, hq, heq⟩ ↦ ⟨p, q, hq, fun z hz ↦ ?_⟩⟩
  · rw [smirnovQuot_apply, div_mul_eq_mul_div, heq z hz, mul_comm (Complex.evalHInftyDisc a z),
      mul_div_cancel_right₀ _ (hab.evalHInftyDisc_ne_zero z hz)]
  · have hz1 := heq z hz
    rw [smirnovQuot_apply, div_mul_eq_mul_div, div_eq_iff (hab.evalHInftyDisc_ne_zero z hz)] at hz1
    simpa [mul_comm] using hz1

/-- Costara–Ransford boundary-pole characterization (`\eqref{E:rationalH(b)}`):
for a Pythagorean pair `(a, b)` with $\phi = b / a = p / q$ coprime on $B(0, 1)$ and boundary
pole list $L$ on $\mathbb{T}$ ($q = \mathrm{prodPoly}(L) \cdot q_{\mathrm{ext}}$), $f \in
\mathcal{H}(b)$ iff $f(z) = \mathrm{prodPoly}(L)(z)\,g(z) + s(z)$ on $B(0, 1)$ with $g \in H^2$
and $s \in \mathbb{C}[X]$ of degree $< \mathrm{length}(L)$. -/
theorem mem_range_toHardy_iff_rational_poles
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    {p q q_ext : ℂ[X]} {L : List ℂ}
    (hcop : IsCoprime p q) (hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0)
    (hquot : ∀ z ∈ ball (0 : ℂ) 1, smirnovQuot a b z = p.eval z / q.eval z)
    (hL : ∀ ζ ∈ L, ‖ζ‖ = 1) (hq_fac : q = prodPoly L * q_ext)
    (hq_ext : ∀ z ∈ closedBall (0 : ℂ) 1, q_ext.eval z ≠ 0) (f : HardySpace) :
    f ∈ (DeBrangesRovnyakSpace.toHardy b).range ↔
      ∃ (g : HardySpace) (s : ℂ[X]), (s = 0 ∨ s.natDegree < L.length) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          f.diskFunction z = (prodPoly L).eval z * g.diskFunction z + s.eval z := by
  have hrat : Complex.IsRationalHInfty b := by
    rw [(isRationalHInfty_equivalences hab).2]
    exact ⟨p, q, fun h0 ↦ hq 0 (mem_ball_self zero_lt_one) (by simp [h0]), fun z hz ↦ by
      rw [hquot z hz, div_mul_cancel₀ _ (hq z hz)]⟩
  obtain ⟨p₀, q₀, r₀, hcop₀, hq₀_ball, _, _, hr₀_closed, _, _, _, ha₀, hb₀⟩ :=
    exists_fejerRiesz_triple_of_isRationalHInfty hab hrat
  obtain ⟨c, hc0, hp_eq, hq_eq⟩ := coprime_rational_quot_unique_const hcop hcop₀ hq hq₀_ball
    fun z hz ↦ by rw [← hquot z hz, smirnovQuot_apply, ha₀ z hz, hb₀ z hz,
      div_div_div_cancel_right₀ (hr₀_closed z (ball_subset_closedBall hz))]
  let r : ℂ[X] := Polynomial.C c * r₀
  have hr_closed : ∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0 := fun z hz ↦ by
    dsimp [r]; rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_ne_zero hc0 (hr₀_closed z hz)
  have ha_eval : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc a z = q.eval z / r.eval z :=
    fun z hz ↦ by dsimp [r]; rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      mul_div_mul_left _ _ hc0, ha₀ z hz]
  have hb_eval : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc b z = p.eval z / r.eval z :=
    fun z hz ↦ by dsimp [r]; rw [hp_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      mul_div_mul_left _ _ hc0, hb₀ z hz]
  exact mem_range_toHardy_iff_rational_roots hab hcop hL hq_fac hq_ext hr_closed ha_eval hb_eval f

/-! ### 3. Conditional Partial-Sum Convergence of Shifted Convolution Series -/

/-- The ordered shifted convolution series
$\sum_{n=0}^{\infty} \overline{\hat{\phi}(n)} \hat{f}(m+n)$ converges to `s`
(as a limit of partial sums; cf. Remark at `arXiv_R2.tex:688-693`). -/
def HasCoeffSeriesLimit (φ : ℂ → ℂ) (f : HardySpace) (m : ℕ) (s : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
    starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * hardyBasis.repr f (m + n)) atTop (𝓝 s)

/-- Unfolding lemma for `HasCoeffSeriesLimit`. -/
theorem hasCoeffSeriesLimit_def (φ : ℂ → ℂ) (f : HardySpace) (m : ℕ) (s : ℂ) :
    HasCoeffSeriesLimit φ f m s =
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * hardyBasis.repr f (m + n))
        atTop (𝓝 s) := by rfl

/-- Characterization lemma for `HasCoeffSeriesLimit`. -/
@[simp] theorem hasCoeffSeriesLimit_iff (φ : ℂ → ℂ) (f : HardySpace) (m : ℕ) (s : ℂ) :
    HasCoeffSeriesLimit φ f m s ↔
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * hardyBasis.repr f (m + n))
        atTop (𝓝 s) := Iff.rfl

/-- Uniqueness of the partial-sum limit `HasCoeffSeriesLimit`. -/
theorem HasCoeffSeriesLimit.unique {φ : ℂ → ℂ} {f : HardySpace} {m : ℕ} {s₁ s₂ : ℂ}
    (h₁ : HasCoeffSeriesLimit φ f m s₁) (h₂ : HasCoeffSeriesLimit φ f m s₂) : s₁ = s₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Unconditional summability implies `HasCoeffSeriesLimit` with limit equal to the `tsum`. -/
theorem HasCoeffSeriesLimit.of_summable {φ : ℂ → ℂ} {f : HardySpace} {m : ℕ}
    (hsum : Summable fun n : ℕ ↦
      starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * hardyBasis.repr f (m + n)) :
    HasCoeffSeriesLimit φ f m
      (∑' n : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * hardyBasis.repr f (m + n)) :=
  hsum.hasSum.tendsto_sum_nat

private lemma HasCoeffSeriesLimit.tendsto_term_zero {φ : ℂ → ℂ} {f : HardySpace} {m : ℕ}
    {s : ℂ} (hs : HasCoeffSeriesLimit φ f m s) :
    Tendsto (fun n : ℕ ↦
      starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * hardyBasis.repr f (m + n)) atTop (𝓝 0) := by
  have hsub := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
  rw [sub_self] at hsub
  exact hsub.congr fun N ↦ by
    dsimp only [Function.comp_apply]; rw [Finset.sum_range_succ, add_sub_cancel_left]

/-! ### 4. Boundary Poles vs. Coefficient Growth -/

private lemma norm_le_rpow_of_diskTaylorCoeff_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hbd : ∀ j : ℕ, ‖Complex.diskTaylorCoeff f j‖ ≤ C * (1 + (j : ℝ)) ^ α)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖f ((r : ℂ) * ζ)‖ ≤ C * (1 - r) ^ (-1 - α) := by
  have hz_mem : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, hζ, mul_one]; exact hr1
  refine le_of_tendsto (hasSum_diskTaylorCoeff_of_differentiableOn hf hz_mem).tendsto_sum_nat.norm
    (Eventually.of_forall fun N ↦ ?_)
  have hr_sub : 0 < 1 - r := sub_pos.mpr hr1
  have hconj : (1 / α).HolderConjugate (1 / (1 - α)) :=
    ⟨by simp only [one_div, inv_inv, add_sub_cancel, inv_one],
      one_div_pos.mpr hα0, one_div_pos.mpr (sub_pos.mpr hα1)⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range N)
    (f := fun j ↦ ((1 + (j : ℝ)) * r ^ j) ^ α) (g := fun j ↦ (r ^ j) ^ (1 - α)) hconj
    (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
  have hlhs : ∑ j ∈ Finset.range N, ((1 + (j : ℝ)) * r ^ j) ^ α * (r ^ j) ^ (1 - α) =
      ∑ j ∈ Finset.range N, (1 + (j : ℝ)) ^ α * r ^ j := Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.mul_rpow (by positivity) (pow_nonneg hr0.le j), mul_assoc,
      ← Real.rpow_add (pow_pos hr0 j), add_sub_cancel, Real.rpow_one]
  have hf_pow : ∑ j ∈ Finset.range N, (((1 + (j : ℝ)) * r ^ j) ^ α) ^ (1 / α) =
      ∑ j ∈ Finset.range N, (1 + (j : ℝ)) * r ^ j := Finset.sum_congr rfl fun j _ ↦ by
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα0.ne', Real.rpow_one]
  have hg_pow : ∑ j ∈ Finset.range N, ((r ^ j) ^ (1 - α)) ^ (1 / (1 - α)) =
      ∑ j ∈ Finset.range N, r ^ j := Finset.sum_congr rfl fun j _ ↦ by
    rw [← Real.rpow_mul (pow_nonneg hr0.le j), mul_one_div_cancel (sub_pos.mpr hα1).ne',
      Real.rpow_one]
  rw [hlhs, hf_pow, hg_pow] at hholder; simp only [one_div, inv_inv] at hholder
  have hsum2 : ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ :=
    ((summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum (Finset.range N)
      fun j _ ↦ pow_nonneg hr0.le j).trans_eq (tsum_geometric_of_lt_one hr0.le hr1)
  have hsum1 : ∑ j ∈ Finset.range N, (1 + (j : ℝ)) * r ^ j ≤ (1 - r)⁻¹ ^ 2 := by
    have htel : ∑ j ∈ Finset.range N, ((j : ℝ) * r ^ j - ((j + 1 : ℕ) : ℝ) * r ^ (j + 1)) =
        -((N : ℝ) * r ^ N) := by rw [Finset.sum_range_sub' (fun j ↦ (j : ℝ) * r ^ j) N]; simp
    have hrew : ∑ j ∈ Finset.range N, (1 - r) * ((1 + (j : ℝ)) * r ^ j) =
        (∑ j ∈ Finset.range N, r ^ j) +
          ∑ j ∈ Finset.range N, ((j : ℝ) * r ^ j - ((j + 1 : ℕ) : ℝ) * r ^ (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.cast_add, Nat.cast_one, pow_succ']; ring
    have hmul : (1 - r) * ∑ j ∈ Finset.range N, (1 + (j : ℝ)) * r ^ j =
        (∑ j ∈ Finset.range N, r ^ j) - (N : ℝ) * r ^ N := by
      rw [Finset.mul_sum, hrew, htel, sub_eq_add_neg]
    exact ((le_inv_mul_iff₀ hr_sub).mpr (by
      linarith [mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0.le N)])).trans_eq (sq _).symm
  have hrpow_prod : ((1 - r)⁻¹ ^ 2) ^ α * (1 - r)⁻¹ ^ (1 - α) = (1 - r) ^ (-1 - α) := by
    rw [← Real.rpow_neg_one (1 - r), ← Real.rpow_natCast ((1 - r) ^ (-1 : ℝ)) 2, Nat.cast_ofNat,
      ← Real.rpow_mul hr_sub.le, ← Real.rpow_mul hr_sub.le, ← Real.rpow_mul hr_sub.le,
      ← Real.rpow_add hr_sub]; congr 1; ring
  calc ‖∑ j ∈ Finset.range N, Complex.diskTaylorCoeff f j * ((r : ℂ) * ζ) ^ j‖
      ≤ ∑ j ∈ Finset.range N, ‖Complex.diskTaylorCoeff f j‖ * r ^ j :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_of_nonneg hr0.le, hζ, mul_one])
    _ ≤ C * ∑ j ∈ Finset.range N, (1 + (j : ℝ)) ^ α * r ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
          (mul_le_mul_of_nonneg_right (hbd j) (pow_nonneg hr0.le j)).trans_eq (by ring)
    _ ≤ C * (((1 - r)⁻¹ ^ 2) ^ α * (1 - r)⁻¹ ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul
          (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum1 hα0.le)
          (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0.le _) hsum2
            (sub_pos.mpr hα1).le) (by positivity) (by positivity))) hC
    _ = C * (1 - r) ^ (-1 - α) := by rw [hrpow_prod]

/-- **Lemma `\label{L:bdedcoeffs}` (i)** (`arXiv_R2.tex:699-718`): if a rational function
$\rho = p / q$ (with $p, q$ coprime and $q \ne 0$ on $B(0, 1)$) has Taylor coefficients
satisfying $|\hat{\rho}(j)| \le C (1 + j)^\alpha$ for some $\alpha \in (0, 1)$, then all poles
of $\rho$ on $\mathbb{T}$ are simple. -/
theorem lemma_bdedcoeffs_simple_of_growth {p q : ℂ[X]} (hcop : IsCoprime p q)
    (hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0) {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hbd : ∀ j : ℕ, ‖Complex.diskTaylorCoeff (fun z ↦ p.eval z / q.eval z) j‖ ≤
      C * (1 + (j : ℝ)) ^ α) : ∀ ζ : ℂ, ‖ζ‖ = 1 → q.rootMultiplicity ζ ≤ 1 := by
  intro ζ hζ; by_contra hmult; push Not at hmult
  have hq_ne : q ≠ 0 := fun h0 ↦ hq 0 (mem_ball_self zero_lt_one) (by simp [h0])
  have hq_root : q.eval ζ = 0 := (Polynomial.rootMultiplicity_pos hq_ne).mp (by omega)
  have hp_ne : p.eval ζ ≠ 0 := fun hp0 ↦ by
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congrArg (Polynomial.eval ζ) huv; simp [hp0, hq_root] at h1
  obtain ⟨q₁, hq_fac⟩ :=
    (pow_dvd_pow (Polynomial.X - Polynomial.C ζ) (show 2 ≤ q.rootMultiplicity ζ from hmult)).trans
      (Polynomial.pow_rootMultiplicity_dvd q ζ)
  let ρ : ℂ → ℂ := fun z ↦ p.eval z / q.eval z
  have hρ_diff : DifferentiableOn ℂ ρ (ball (0 : ℂ) 1) :=
    p.differentiable.differentiableOn.div q.differentiable.differentiableOn hq
  have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖p.eval ((r : ℂ) * ζ)‖ ≤ C * (1 - r) ^ (1 - α) * ‖q₁.eval ((r : ℂ) * ζ)‖ := fun r hr ↦ by
    have hz_mem : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, hζ, mul_one]; exact hr.2
    have hr_sub : 0 < 1 - r := sub_pos.mpr hr.2
    have hρ_le := norm_le_rpow_of_diskTaylorCoeff_bound hρ_diff hα0 hα1 hC hbd hr.1 hr.2 hζ
    have hsub_norm : ‖(r : ℂ) * ζ - ζ‖ = 1 - r := by
      rw [show (r : ℂ) * ζ - ζ = ((r - 1 : ℝ) : ℂ) * ζ by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul],
        norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one,
        abs_of_nonpos (sub_nonpos.mpr hr.2.le), neg_sub]
    have hq_norm : ‖q.eval ((r : ℂ) * ζ)‖ = (1 - r) ^ 2 * ‖q₁.eval ((r : ℂ) * ζ)‖ := by
      rw [hq_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, norm_mul, norm_pow, hsub_norm]
    have hexp : (1 - r) ^ (-1 - α) * (1 - r) ^ 2 = (1 - r) ^ (1 - α) := by
      rw [← Real.rpow_natCast (1 - r) 2, Nat.cast_ofNat, ← Real.rpow_add hr_sub]; congr 1; ring
    calc ‖p.eval ((r : ℂ) * ζ)‖ = ‖ρ ((r : ℂ) * ζ)‖ * ‖q.eval ((r : ℂ) * ζ)‖ := by
          rw [← norm_mul, div_mul_cancel₀ _ (hq _ hz_mem)]
      _ ≤ (C * (1 - r) ^ (-1 - α)) * ((1 - r) ^ 2 * ‖q₁.eval ((r : ℂ) * ζ)‖) :=
          mul_le_mul hρ_le hq_norm.le (norm_nonneg _) (by positivity)
      _ = C * (1 - r) ^ (1 - α) * ‖q₁.eval ((r : ℂ) * ζ)‖ := by rw [← hexp]; ring
  have hlim_z : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝[<] (1 : ℝ)) (𝓝 ζ) := by
    simpa only [Complex.ofReal_one, one_mul] using
      ((Complex.continuous_ofReal.tendsto 1).mul_const ζ).mono_left nhdsWithin_le_nhds
  have hrpow : Tendsto (fun r : ℝ ↦ (1 - r) ^ (1 - α)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1m : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (continuous_id'.tendsto (1 : ℝ))
      rw [sub_self] at h; exact h.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa only [Function.comp_def, Real.zero_rpow (sub_pos.mpr hα1).ne'] using
      (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr (sub_pos.mpr hα1).le)).tendsto.comp h1m
  have hrhs : Tendsto (fun r : ℝ ↦ C * (1 - r) ^ (1 - α) * ‖q₁.eval ((r : ℂ) * ζ)‖)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (hrpow.const_mul C).mul (q₁.continuous.continuousAt.norm.tendsto.comp hlim_z)
  exact hp_ne (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    (p.continuous.continuousAt.norm.tendsto.comp hlim_z) hrhs
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hbound)))

private lemma norm_diskTaylorCoeff_const_div_sub_eq (c ζ : ℂ) (hζ : ‖ζ‖ = 1) (n : ℕ) :
    ‖Complex.diskTaylorCoeff (fun w : ℂ ↦ c / (w - ζ)) n‖ = ‖c‖ := by
  have hderiv (k : ℕ) : ∀ z : ℂ, z ≠ ζ → iteratedDeriv k (fun w : ℂ ↦ (w - ζ)⁻¹) z =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * (z - ζ)⁻¹ ^ (k + 1) := by
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      have hev : iteratedDeriv k (fun w : ℂ ↦ (w - ζ)⁻¹) =ᶠ[𝓝 z]
          fun w : ℂ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) * (w - ζ)⁻¹ ^ (k + 1) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw ↦ ih w hw
      have hpow := ((((hasDerivAt_id' z).sub_const ζ).inv (sub_ne_zero.mpr hz)).fun_pow
        (k + 1)).const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))
      have hderiv_eq := hpow.deriv
      simp only [Pi.inv_apply] at hderiv_eq
      rw [iteratedDeriv_succ, hev.deriv_eq, hderiv_eq,
        show -1 / (z - ζ) ^ 2 = -((z - ζ)⁻¹ ^ 2) by rw [neg_div, one_div, inv_pow],
        Nat.add_sub_cancel k 1, Nat.factorial_succ, pow_succ', Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      ring
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  rw [Complex.diskTaylorCoeff_def, show (fun w : ℂ ↦ c / (w - ζ)) = fun w ↦ c * (w - ζ)⁻¹ from
    funext fun w ↦ div_eq_mul_inv c (w - ζ), iteratedDeriv_const_mul_field, hderiv n 0 hζ0.symm]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [show c * ((-1 : ℂ) ^ n * (n.factorial : ℂ) * (0 - ζ)⁻¹ ^ (n + 1)) / (n.factorial : ℂ) =
    c * (-1 : ℂ) ^ n * (-ζ)⁻¹ ^ (n + 1) by rw [zero_sub]; field_simp [hn0]]
  simp [hζ]

private lemma exists_bound_diskTaylorCoeff_of_prodPoly_mul (L : List ℂ) :
    (∀ ζ ∈ L, ‖ζ‖ = 1) → L.Nodup →
      ∀ (p q_ext : ℂ[X]), (∀ z ∈ closedBall (0 : ℂ) 1, q_ext.eval z ≠ 0) →
        ∃ M : ℝ, ∀ j : ℕ, ‖Complex.diskTaylorCoeff
          (fun z ↦ p.eval z / ((prodPoly L).eval z * q_ext.eval z)) j‖ ≤ M := by
  induction L with
  | nil =>
    intro _ _ p q_ext hq_ext
    let f : ℂ → ℂ := fun z ↦ p.eval z / ((prodPoly []).eval z * q_ext.eval z)
    have hf_diff : DifferentiableOn ℂ f {z : ℂ | q_ext.eval z ≠ 0} := by
      rw [show f = fun z ↦ p.eval z / q_ext.eval z from funext fun z ↦ by simp [f]]
      exact p.differentiable.differentiableOn.div q_ext.differentiable.differentiableOn fun _ h ↦ h
    have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) 1) :=
      ⟨hf_diff.mono (ball_subset_closedBall.trans hq_ext),
        (hf_diff.mono (closure_ball_subset_closedBall.trans hq_ext)).continuousOn⟩
    obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hf_diff.mono hq_ext).continuousOn
    refine ⟨max M' 0, fun j ↦ ?_⟩
    have hderiv : ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * max M' 0 := by
      simpa only [one_pow, div_one] using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        j zero_lt_one hdiff fun z hz ↦ (hM' z (sphere_subset_closedBall hz)).trans (le_max_left _ 0)
    rw [Complex.diskTaylorCoeff_def, norm_div, Complex.norm_natCast]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr
      (hderiv.trans_eq (mul_comm _ _))
  | cons ζ L' ih =>
    intro hL hnodup p q_ext hq_ext
    have hζ : ‖ζ‖ = 1 := hL ζ (by simp)
    have hL' : ∀ ξ ∈ L', ‖ξ‖ = 1 := fun ξ hξ ↦ hL ξ (by simp [hξ])
    have hL'_ne : (prodPoly L').eval ζ ≠ 0 := by
      rw [eval_prodPoly]; refine List.prod_ne_zero fun h0 ↦ ?_
      rcases List.mem_map.mp h0 with ⟨ξ, hξ, hsub⟩
      exact (List.nodup_cons.mp hnodup).1 ((sub_eq_zero.mp hsub) ▸ hξ)
    let c : ℂ := p.eval ζ / ((prodPoly L').eval ζ * q_ext.eval ζ)
    have hroot : (p - Polynomial.C c * (prodPoly L' * q_ext)).IsRoot ζ := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_mul]
      dsimp [c]
      rw [div_mul_cancel₀ _ (mul_ne_zero hL'_ne (hq_ext ζ (by rw [mem_closedBall_zero_iff, hζ]))),
        sub_self]
    obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    obtain ⟨M', hM'⟩ := ih hL' (List.nodup_cons.mp hnodup).2 p₁ q_ext hq_ext
    refine ⟨‖c‖ + M', fun j ↦ ?_⟩
    have hball_ne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
        z - ζ ≠ 0 ∧ (prodPoly L').eval z ≠ 0 ∧ q_ext.eval z ≠ 0 := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine ⟨sub_ne_zero.mpr fun h0 ↦ lt_irrefl (1 : ℝ) (by rwa [h0, hζ] at hz1), ?_,
        hq_ext z (ball_subset_closedBall hz)⟩
      rw [eval_prodPoly]; refine List.prod_ne_zero fun h0 ↦ ?_
      rcases List.mem_map.mp h0 with ⟨ξ, hξ, hsub⟩
      rw [sub_eq_zero.mp hsub, hL' ξ hξ] at hz1; exact lt_irrefl (1 : ℝ) hz1
    have hsplit (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
        p.eval z / ((prodPoly (ζ :: L')).eval z * q_ext.eval z) =
          c / (z - ζ) + p₁.eval z / ((prodPoly L').eval z * q_ext.eval z) := by
      obtain ⟨hzζ, hL'z, hqz⟩ := hball_ne z hz
      have h1 := congrArg (Polynomial.eval z) hp₁
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        at h1
      have hp_eq : p.eval z = c * ((prodPoly L').eval z * q_ext.eval z) + (z - ζ) * p₁.eval z := by
        linear_combination h1
      rw [prodPoly_cons, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, hp_eq]; field_simp [hzζ, hL'z, hqz]
    have hf1 : DifferentiableOn ℂ (fun z : ℂ ↦ c / (z - ζ)) (ball (0 : ℂ) 1) :=
      (differentiableOn_const c).div (differentiableOn_id.sub (differentiableOn_const ζ))
        fun z hz ↦ (hball_ne z hz).1
    have hf2 : DifferentiableOn ℂ (fun z : ℂ ↦ p₁.eval z / ((prodPoly L').eval z * q_ext.eval z))
        (ball (0 : ℂ) 1) :=
      p₁.differentiable.differentiableOn.div
        ((prodPoly L').differentiable.differentiableOn.mul q_ext.differentiable.differentiableOn)
        fun z hz ↦ mul_ne_zero (hball_ne z hz).2.1 (hball_ne z hz).2.2
    rw [diskTaylorCoeff_congr_ball hsplit j, diskTaylorCoeff_add_of_differentiableOn hf1 hf2 j]
    refine (norm_add_le _ _).trans ?_
    rw [norm_diskTaylorCoeff_const_div_sub_eq c ζ hζ j]; linarith [hM' j]

/-- **Lemma `\label{L:bdedcoeffs}` (ii)** (`arXiv_R2.tex:699-727`): if a rational function
$\rho = p / q$ (with $q \ne 0$ on $B(0, 1)$) has only simple poles on $\mathbb{T}$, then its
Taylor coefficients at $0$ are bounded. -/
theorem lemma_bdedcoeffs_bounded_of_simple {p q : ℂ[X]}
    (hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0)
    (hsimple : ∀ ζ : ℂ, ‖ζ‖ = 1 → q.rootMultiplicity ζ ≤ 1) :
    ∃ M : ℝ, ∀ j : ℕ, ‖Complex.diskTaylorCoeff (fun z ↦ p.eval z / q.eval z) j‖ ≤ M := by
  obtain ⟨L, q_ext, hL, hq_fac, hq_ext⟩ := exists_prodPoly_mul_ne_zero_closedBall hq
  obtain ⟨M, hM⟩ := exists_bound_diskTaylorCoeff_of_prodPoly_mul L hL
    ((forall_rootMultiplicity_le_one_iff_nodup hL hq_fac hq_ext).mp hsimple) p q_ext hq_ext
  exact ⟨M, fun j ↦ by
    rw [show (fun z ↦ p.eval z / q.eval z) = fun z ↦ p.eval z / ((prodPoly L).eval z * q_ext.eval z)
      from funext fun z ↦ by rw [hq_fac, Polynomial.eval_mul]]
    exact hM j⟩

/-! ### 5. Main Rational Dichotomy -/

/-- All poles of the rational Smirnov quotient $\phi = b / a$ on $\mathbb{T}$ are simple: there
exists a coprime polynomial representation $\phi = p / q$ on $B(0, 1)$ such that every root of $q$
on $\mathbb{T}$ has multiplicity at most $1$. -/
def HasSimpleCirclePoles (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  ∃ p q : ℂ[X], IsCoprime p q ∧ (∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0) ∧
    (∀ z ∈ ball (0 : ℂ) 1, smirnovQuot a b z = p.eval z / q.eval z) ∧
    ∀ ζ : ℂ, ‖ζ‖ = 1 → q.rootMultiplicity ζ ≤ 1

/-- Unfolding lemma for `HasSimpleCirclePoles`. -/
theorem hasSimpleCirclePoles_def (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    HasSimpleCirclePoles a b =
      (∃ p q : ℂ[X], IsCoprime p q ∧ (∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0) ∧
        (∀ z ∈ ball (0 : ℂ) 1, smirnovQuot a b z = p.eval z / q.eval z) ∧
        ∀ ζ : ℂ, ‖ζ‖ = 1 → q.rootMultiplicity ζ ≤ 1) := by rfl

/-- Simplicity of circle poles is invariant under change of coprime representation $\phi = p / q$.
-/
theorem hasSimpleCirclePoles_iff_of_coprime
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} {p q : ℂ[X]}
    (hcop : IsCoprime p q) (hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0)
    (hquot : ∀ z ∈ ball (0 : ℂ) 1, smirnovQuot a b z = p.eval z / q.eval z) :
    HasSimpleCirclePoles a b ↔ ∀ ζ : ℂ, ‖ζ‖ = 1 → q.rootMultiplicity ζ ≤ 1 := by
  refine ⟨?_, fun hsimple ↦ ⟨p, q, hcop, hq, hquot, hsimple⟩⟩
  rintro ⟨p', q', hcop', hq', hquot', hsimple'⟩ ζ hζ
  obtain ⟨c, hc0, _, hq_eq⟩ := coprime_rational_quot_unique_const hcop hcop' hq hq'
    fun z hz ↦ by rw [← hquot z hz, hquot' z hz]
  rw [hq_eq, Polynomial.rootMultiplicity_C_mul hc0]; exact hsimple' ζ hζ

/-- **Theorem `\label{T:rational}` (i)** (`arXiv_R2.tex:664-675`): if `(a, b)` is a rational
Pythagorean pair, $f \in H^2$, every ordered shifted convolution series
$s(m) = \sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m+n)$ converges, and
$\sum_{m \ge 0} |s(m)|^2 < \infty$, then $f \in \mathcal{H}(b)$ and
$\|f\|_{\mathcal{H}(b)}^2 = \|f\|_{H^2}^2 + \sum_{m \ge 0} |s(m)|^2$. -/
theorem rational_case_mem_and_norm_sq
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hrat : Complex.IsRationalHInfty b)
    {f : HardySpace} {s : ℕ → ℂ}
    (hs : ∀ m : ℕ, HasCoeffSeriesLimit (smirnovQuot a b) f m (s m))
    (hs_l2 : Summable fun m : ℕ ↦ ‖s m‖ ^ 2) :
    ∃ F : DeBrangesRovnyakSpace b, DeBrangesRovnyakSpace.toHardy b F = f ∧
      ‖F‖ ^ 2 = (∑' m : ℕ, ‖hardyBasis.repr f m‖ ^ 2) + ∑' m : ℕ, ‖s m‖ ^ 2 := by
  obtain ⟨p, q, _, hq_ball, hquot, hadj_iff⟩ := fejerRiesz_adjoint_iff hab hrat
  have hmul_ball : ∀ z ∈ ball (0 : ℂ) 1, q.eval z * smirnovQuot a b z = p.eval z :=
    fun z hz ↦ by rw [hquot z hz, mul_div_cancel₀ _ (hq_ball z hz)]
  let φ : ℂ → ℂ := smirnovQuot a b
  let g : HardySpace := hardySpaceOfSummable hs_l2
  have htp_tq_poly : ((analyticToeplitz (polyHInfty p))†) f =
      ((analyticToeplitz (polyHInfty q))†) g := by
    refine hardyBasis.repr.injective ?_; ext m
    rw [hardyBasis_repr_adjoint_polyHInfty, hardyBasis_repr_adjoint_polyHInfty]
    simp only [g, hardyBasis_repr_hardySpaceOfSummable]
    have hlim_j (j : ℕ) : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M,
        (if j ≤ k then starRingEnd ℂ (Complex.diskTaylorCoeff φ (k - j)) else 0) *
          hardyBasis.repr f (m + k)) atTop (𝓝 (s (j + m))) := by
      refine ((hs (j + m)).comp (tendsto_sub_atTop_nat j)).congr'
        (eventually_atTop.mpr ⟨j, fun M hM ↦ ?_⟩)
      dsimp only [Function.comp_apply]
      have hsplit : (∑ k ∈ Finset.range M,
          (if j ≤ k then starRingEnd ℂ (Complex.diskTaylorCoeff φ (k - j)) else 0) *
            hardyBasis.repr f (m + k)) = ∑ n ∈ Finset.range (M - j),
          starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * hardyBasis.repr f (j + m + n) := by
        conv_lhs => rw [show M = j + (M - j) from (Nat.add_sub_cancel' hM).symm]
        rw [Finset.sum_range_add, Finset.sum_eq_zero (fun k hk ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hk)),
              zero_mul]), zero_add]
        exact Finset.sum_congr rfl fun n _ ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right j n) h, Nat.add_sub_cancel_left,
            Nat.add_left_comm m j n, ← Nat.add_assoc j m n]
      exact hsplit.symm
    have hlim_sum : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (q.natDegree + 1),
        ∑ k ∈ Finset.range M, starRingEnd ℂ (q.coeff j) *
          ((if j ≤ k then starRingEnd ℂ (Complex.diskTaylorCoeff φ (k - j)) else 0) *
            hardyBasis.repr f (m + k)))
        atTop (𝓝 (∑ j ∈ Finset.range (q.natDegree + 1),
          starRingEnd ℂ (q.coeff j) * s (m + j))) :=
      tendsto_finsetSum (Finset.range (q.natDegree + 1)) fun j _ ↦ by
        have ht := (hlim_j j).const_mul (starRingEnd ℂ (q.coeff j))
        simp only [Finset.mul_sum, add_comm j m] at ht; exact ht
    have hcauchy (k : ℕ) : p.coeff k = ∑ j ∈ Finset.range (k + 1),
        q.coeff j * Complex.diskTaylorCoeff φ (k - j) :=
      (diskTaylorCoeff_poly p k).symm.trans ((diskTaylorCoeff_congr_ball hmul_ball k).symm.trans
        (diskTaylorCoeff_poly_mul q (differentiableOn_smirnovQuot hab) k))
    have hconst : ∀ᶠ M : ℕ in atTop,
        (∑ j ∈ Finset.range (q.natDegree + 1), ∑ k ∈ Finset.range M,
          starRingEnd ℂ (q.coeff j) * ((if j ≤ k then
            starRingEnd ℂ (Complex.diskTaylorCoeff φ (k - j)) else 0) *
              hardyBasis.repr f (m + k))) = ∑ k ∈ Finset.range (p.natDegree + 1),
          starRingEnd ℂ (p.coeff k) * hardyBasis.repr f (m + k) := by
      refine eventually_atTop.mpr ⟨p.natDegree + 1, fun M hM ↦ ?_⟩
      rw [Finset.sum_comm]
      have hinner (k : ℕ) :
          (∑ j ∈ Finset.range (q.natDegree + 1), starRingEnd ℂ (q.coeff j) *
            ((if j ≤ k then starRingEnd ℂ (Complex.diskTaylorCoeff φ (k - j)) else 0) *
              hardyBasis.repr f (m + k))) =
            starRingEnd ℂ (p.coeff k) * hardyBasis.repr f (m + k) := by
        have hsum_j : (∑ j ∈ Finset.range (q.natDegree + 1),
            if j ≤ k then q.coeff j * Complex.diskTaylorCoeff φ (k - j) else 0) = p.coeff k := by
          rcases le_or_gt q.natDegree k with hqk | hqk
          · refine (Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦
              absurd (by have := Finset.mem_range.mp hj; omega) h).trans ((Finset.sum_subset
                (Finset.range_mono (Nat.succ_le_succ hqk)) fun j hj₁ hj₂ ↦ by
                  have hgt : q.natDegree < j := by rw [Finset.mem_range] at hj₁ hj₂; omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]).trans
                (hcauchy k).symm)
          · have hzero : (∑ x ∈ Finset.range (q.natDegree - k),
                if k + 1 + x ≤ k then q.coeff (k + 1 + x) *
                  Complex.diskTaylorCoeff φ (k - (k + 1 + x)) else 0) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
            rw [show q.natDegree + 1 = (k + 1) + (q.natDegree - k) by omega, Finset.sum_range_add,
              hzero, add_zero, hcauchy k]
            exact Finset.sum_congr rfl fun j hj ↦
              ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h
        have hconj := congrArg (starRingEnd ℂ) hsum_j
        rw [map_sum] at hconj; rw [← hconj, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [map_mul, mul_assoc]
      rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
      exact (Finset.sum_subset (Finset.range_mono hM) fun k _ hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero, zero_mul]).symm
    exact (tendsto_nhds_unique hlim_sum
      (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))).symm
  obtain ⟨_, F, ⟨hF_hardy, hF_norm⟩, _⟩ :=
    sarason_tb_ta_unique_norm_sq hab ((hadj_iff f g).mpr htp_tq_poly)
  exact ⟨F, hF_hardy, by rw [hF_norm, norm_sq_eq_tsum_hardyBasis_repr f,
    norm_sq_hardySpaceOfSummable hs_l2]⟩

private lemma tendsto_sub_partial_sum_of_poly
    (P : ℂ[X]) (u : ℕ → ℂ) (hu : Tendsto u atTop (𝓝 0))
    (c ψhat : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ j : ℕ, ‖c j‖ ≤ M)
    (hcauchy : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), c j * P.coeff (n - j) = ψhat n) :
    Tendsto (fun J : ℕ ↦
      (∑ j ∈ Finset.range (J + 1), starRingEnd ℂ (c j) *
        ∑ k ∈ Finset.range (P.natDegree + 1), starRingEnd ℂ (P.coeff k) * u (j + k)) -
      ∑ n ∈ Finset.range (J + 1), starRingEnd ℂ (ψhat n) * u n) atTop (𝓝 0) := by
  let D : ℕ := P.natDegree
  let K : ℝ := ∑ k ∈ Finset.range (D + 1), ‖P.coeff k‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let term : ℕ → ℕ → ℂ := fun j n ↦
    if j ≤ n ∧ n - j ≤ D then starRingEnd ℂ (c j) * starRingEnd ℂ (P.coeff (n - j)) * u n else 0
  have hdiff (J : ℕ) :
      (∑ j ∈ Finset.range (J + 1), starRingEnd ℂ (c j) *
        ∑ k ∈ Finset.range (D + 1), starRingEnd ℂ (P.coeff k) * u (j + k)) -
      ∑ n ∈ Finset.range (J + 1), starRingEnd ℂ (ψhat n) * u n =
      ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.Ico (J + 1) (J + D + 1), term j n := by
    have hS : (∑ j ∈ Finset.range (J + 1), starRingEnd ℂ (c j) *
        ∑ k ∈ Finset.range (D + 1), starRingEnd ℂ (P.coeff k) * u (j + k)) =
        ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.range (J + D + 1), term j n := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : starRingEnd ℂ (c j) * ∑ k ∈ Finset.range (D + 1),
          starRingEnd ℂ (P.coeff k) * u (j + k) = ∑ n ∈ Finset.Ico j (j + D + 1), term j n := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, show j + D + 1 - j = D + 1 by omega]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          dsimp only [term]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Nat.le_add_right j k, by omega⟩ h),
            Nat.add_sub_cancel_left]; ring
      exact h1.trans (Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr
        (by have := Finset.mem_Ico.mp hn; omega)) fun n _ hn2 ↦ by
          rw [Finset.mem_Ico] at hn2; exact ite_eq_right_iff.mpr fun h ↦ by omega)
    have hT : (∑ n ∈ Finset.range (J + 1), starRingEnd ℂ (ψhat n) * u n) =
        ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.range (J + 1), term j n := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnJ : n ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hψ := congrArg (starRingEnd ℂ) (hcauchy n); rw [map_sum] at hψ
      have h2 : starRingEnd ℂ (ψhat n) * u n = ∑ j ∈ Finset.range (n + 1), term j n := by
        rw [← hψ, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        dsimp only [term]; split_ifs with hsub
        · rw [map_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D < n - j),
            mul_zero, map_zero, zero_mul]
      exact h2.trans (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj2 ↦ by
        rw [Finset.mem_range] at hj2; exact ite_eq_right_iff.mpr fun h ↦ by omega)
    rw [hS, hT, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : J + 1 ≤ J + D + 1), add_sub_cancel_left]
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := ((D : ℝ) + 1) ^ 2 * M * K + 1; have hB : 0 < B := by positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp hu))
    (ε / B) (div_pos hε hB)
  refine ⟨N₀, fun J hJ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hdiff J]
  have hsub_ico : (∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.Ico (J + 1) (J + D + 1), ‖term j n‖) =
      ∑ j ∈ Finset.Ico (J + 1 - D) (J + 1), ∑ n ∈ Finset.Ico (J + 1) (J + D + 1), ‖term j n‖ :=
    (Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      fun j hj₁ hj₂ ↦ Finset.sum_eq_zero fun n hn ↦ by
        have := Finset.mem_range.mp hj₁; have := (Finset.mem_Ico.mp hn).1
        rw [Finset.mem_Ico] at hj₂
        rw [show term j n = 0 from ite_eq_right_iff.mpr fun h ↦ by omega, norm_zero]).symm
  have hterm_le : ∀ j ∈ Finset.Ico (J + 1 - D) (J + 1), ∀ n ∈ Finset.Ico (J + 1) (J + D + 1),
      ‖term j n‖ ≤ M * K * (ε / B) := fun j _ n hn ↦ by
    have hun : ‖u n‖ < ε / B := by
      have := (Finset.mem_Ico.mp hn).1; simpa using hN₀ n (by omega)
    dsimp [term]; split_ifs with hjn
    · have hpk : ‖P.coeff (n - j)‖ ≤ K :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (by omega))
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      exact mul_le_mul (mul_le_mul (hc j) hpk (norm_nonneg _) hM) hun.le (norm_nonneg _)
        (mul_nonneg hM hK)
    · rw [norm_zero]; exact mul_nonneg (mul_nonneg hM hK) (div_pos hε hB).le
  calc ‖∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.Ico (J + 1) (J + D + 1), term j n‖
      ≤ ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.Ico (J + 1) (J + D + 1), ‖term j n‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ = ∑ j ∈ Finset.Ico (J + 1 - D) (J + 1), ∑ n ∈ Finset.Ico (J + 1) (J + D + 1), ‖term j n‖ :=
        hsub_ico
    _ ≤ ∑ j ∈ Finset.Ico (J + 1 - D) (J + 1),
          ∑ n ∈ Finset.Ico (J + 1) (J + D + 1), (M * K * (ε / B)) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun n hn ↦ hterm_le j hj n hn
    _ ≤ ((D : ℝ) + 1) ^ 2 * (M * K * (ε / B)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        rw [← mul_assoc ((J + 1 - (J + 1 - D) : ℕ) : ℝ)]
        have hc1 : ((J + 1 - (J + 1 - D) : ℕ) : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast (by omega : _)
        have hc2 : ((J + D + 1 - (J + 1) : ℕ) : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast (by omega : _)
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)).trans_eq (sq _).symm)
          (mul_nonneg (mul_nonneg hM hK) (div_pos hε hB).le)
    _ < ε := by
        have hlt : ((D : ℝ) + 1) ^ 2 * M * K < B := by dsimp [B]; linarith
        exact (mul_lt_mul_of_pos_right hlt (div_pos hε hB)).trans_eq' (by ring) |>.trans_eq
          (mul_div_cancel₀ ε hB.ne')

/-- **Theorem `\label{T:rational}` (ii)** (`arXiv_R2.tex:676-677`): if `(a, b)` is a rational
Pythagorean pair and all poles of $\phi = b / a$ on $\mathbb{T}$ are simple, then for every
$f \in \mathcal{H}(b)$ the shifted convolution series
$s(m) = \sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m+n)$ converge for all $m \ge 0$, satisfy
$\sum_{m \ge 0} |s(m)|^2 < \infty$, and realize
$\|f\|_{\mathcal{H}(b)}^2 = \|f\|_{H^2}^2 + \sum_{m \ge 0} |s(m)|^2$. -/
theorem rational_case_simple_poles_converse
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hrat : Complex.IsRationalHInfty b)
    (hsimple : HasSimpleCirclePoles a b) (F : DeBrangesRovnyakSpace b) :
    let f := DeBrangesRovnyakSpace.toHardy b F
    ∃ s : ℕ → ℂ, (∀ m : ℕ, HasCoeffSeriesLimit (smirnovQuot a b) f m (s m)) ∧
      Summable (fun m : ℕ ↦ ‖s m‖ ^ 2) ∧
      ‖F‖ ^ 2 = (∑' m : ℕ, ‖hardyBasis.repr f m‖ ^ 2) + ∑' m : ℕ, ‖s m‖ ^ 2 := by
  dsimp only; set f : HardySpace := DeBrangesRovnyakSpace.toHardy b F
  obtain ⟨g, htb_ta⟩ := (sarason_tb_ta_iff hab f).mp ⟨F, rfl⟩
  obtain ⟨_, F', ⟨hF'_hardy, hF'_norm⟩, _⟩ := sarason_tb_ta_unique_norm_sq hab htb_ta
  have hF_eq : F = F' := DeBrangesRovnyakSpace.injective_toHardy b hF'_hardy.symm
  obtain ⟨p, q, hcop, hq_ball, hquot, hadj_iff⟩ := fejerRiesz_adjoint_iff hab hrat
  have htp_tq : ((analyticToeplitz (polyHInfty p))†) f =
      ((analyticToeplitz (polyHInfty q))†) g := (hadj_iff f g).mp htb_ta
  let c : ℕ → ℂ := fun j ↦ Complex.diskTaylorCoeff (fun z ↦ (1 : ℂ[X]).eval z / q.eval z) j
  obtain ⟨M, hM_bd⟩ := lemma_bdedcoeffs_bounded_of_simple (p := 1) hq_ball
    ((hasSimpleCirclePoles_iff_of_coprime hcop hq_ball hquot).mp hsimple)
  have hM : 0 ≤ M := (norm_nonneg (c 0)).trans (hM_bd 0)
  have hinv_q_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 : ℂ[X]).eval z / q.eval z)
      (ball (0 : ℂ) 1) :=
    (1 : ℂ[X]).differentiable.differentiableOn.div q.differentiable.differentiableOn hq_ball
  have hcauchy_p (n : ℕ) : ∑ j ∈ Finset.range (n + 1), c j * p.coeff (n - j) =
      Complex.diskTaylorCoeff (smirnovQuot a b) n :=
    (diskTaylorCoeff_mul_poly hinv_q_diff p n).symm.trans (diskTaylorCoeff_congr_ball (fun z hz ↦ by
      rw [Polynomial.eval_one, one_div, inv_mul_eq_div, hquot z hz]) n)
  let idhat : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
  have hcauchy_q (n : ℕ) : ∑ j ∈ Finset.range (n + 1), c j * q.coeff (n - j) = idhat n := by
    have hid : Complex.diskTaylorCoeff (fun _ : ℂ ↦ (1 : ℂ)) n = idhat n := by
      rcases n with _ | n <;> simp [idhat, Complex.diskTaylorCoeff_zero,
        Complex.diskTaylorCoeff_const_succ]
    exact (diskTaylorCoeff_mul_poly hinv_q_diff q n).symm.trans ((diskTaylorCoeff_congr_ball
      (fun z hz ↦ by rw [Polynomial.eval_one, one_div, inv_mul_cancel₀ (hq_ball z hz)]) n).trans
        hid)
  have hrepr_zero (u : HardySpace) (m : ℕ) :
      Tendsto (fun n : ℕ ↦ hardyBasis.repr u (m + n)) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (summable_norm_sq_hardyBasis_repr u).tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt; rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)).comp
      (by simpa only [add_comm] using tendsto_add_atTop_nat m)
  refine ⟨fun m ↦ hardyBasis.repr g m, fun m ↦ ?_, summable_norm_sq_hardyBasis_repr g, ?_⟩
  · have hp_rem := tendsto_sub_partial_sum_of_poly p (fun n ↦ hardyBasis.repr f (m + n))
      (hrepr_zero f m) c (Complex.diskTaylorCoeff (smirnovQuot a b)) hM hM_bd hcauchy_p
    have hq_rem := tendsto_sub_partial_sum_of_poly q (fun n ↦ hardyBasis.repr g (m + n))
      (hrepr_zero g m) c idhat hM hM_bd hcauchy_q
    have hSp_Sq (J : ℕ) :
        (∑ j ∈ Finset.range (J + 1), starRingEnd ℂ (c j) *
          ∑ k ∈ Finset.range (p.natDegree + 1),
            starRingEnd ℂ (p.coeff k) * hardyBasis.repr f (m + (j + k))) =
        (∑ j ∈ Finset.range (J + 1), starRingEnd ℂ (c j) *
          ∑ k ∈ Finset.range (q.natDegree + 1),
            starRingEnd ℂ (q.coeff k) * hardyBasis.repr g (m + (j + k))) :=
      Finset.sum_congr rfl fun j _ ↦ by
        congr 1; have hcoord := congrArg (fun u : HardySpace ↦ hardyBasis.repr u (m + j)) htp_tq
        rw [hardyBasis_repr_adjoint_polyHInfty, hardyBasis_repr_adjoint_polyHInfty] at hcoord
        simpa only [add_assoc] using hcoord
    have hTq_eq (J : ℕ) :
        (∑ n ∈ Finset.range (J + 1), starRingEnd ℂ (idhat n) * hardyBasis.repr g (m + n)) =
          hardyBasis.repr g m := by
      rw [Finset.sum_eq_single 0]; · simp [idhat]
      · intro n _ hn; simp [idhat, hn]
      · simp
    have hdiff_lim : Tendsto (fun J : ℕ ↦
        (∑ n ∈ Finset.range (J + 1), starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
          hardyBasis.repr f (m + n)) - hardyBasis.repr g m) atTop (𝓝 0) := by
      have hsub := hq_rem.sub hp_rem; rw [sub_zero] at hsub
      exact hsub.congr fun J ↦ by rw [hSp_Sq J, hTq_eq J]; ring
    have hlim := (hdiff_lim.add_const (hardyBasis.repr g m)).congr fun J ↦
      sub_add_cancel _ (hardyBasis.repr g m)
    rw [zero_add] at hlim; rw [hasCoeffSeriesLimit_iff]
    exact (tendsto_add_atTop_iff_nat 1).mp hlim
  · rw [hF_eq, hF'_norm, norm_sq_eq_tsum_hardyBasis_repr f, norm_sq_eq_tsum_hardyBasis_repr g]

/-- **Theorem `\label{T:rational}` (iii)** (`arXiv_R2.tex:678-685`): if `(a, b)` is a rational
Pythagorean pair and $\phi = b / a$ has a multiple pole on $\mathbb{T}$, then there exist
$F \in \mathcal{H}(b)$ and $m \in \mathbb{N}$ such that the ordered series
$\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m+n)$ diverges. -/
theorem rational_case_multiple_pole_diverges
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hrat : Complex.IsRationalHInfty b)
    (hmult : ¬ HasSimpleCirclePoles a b) :
    ∃ (F : DeBrangesRovnyakSpace b) (m : ℕ),
      ¬ ∃ s : ℂ, HasCoeffSeriesLimit (smirnovQuot a b) (DeBrangesRovnyakSpace.toHardy b F) m s := by
  obtain ⟨p, q, r, hcop, hq_ball, _, _, hr_closed, _, _, _, ha_eval, hb_eval⟩ :=
    exists_fejerRiesz_triple_of_isRationalHInfty hab hrat
  obtain ⟨L, q_ext, hL, hq_fac, hq_ext⟩ := exists_prodPoly_mul_ne_zero_closedBall hq_ball
  let K : ℕ := L.length + 1; have hK_pos : 0 < K := Nat.succ_pos L.length
  let α : ℝ := 3 / 4
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  let cg : ℕ → ℂ := fun n ↦ if K ∣ n ∧ 0 < n then ((((n / K : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) else 0
  have hcg_l2 : Summable fun n : ℕ ↦ ‖cg n‖ ^ 2 := by
    let idx : ℕ → ℕ := fun j ↦ K * (j + 1)
    have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ by
      have h1 := mul_left_cancel₀ hK_pos.ne' h; omega
    rw [← hidx_inj.summable_iff (fun n hn ↦ ?_)]
    · have hseries : Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ (2 * α))⁻¹ := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num [α]))
      refine hseries.congr fun j ↦ ?_
      have hcond : K ∣ K * (j + 1) ∧ 0 < K * (j + 1) :=
        ⟨dvd_mul_right K (j + 1), mul_pos hK_pos (Nat.succ_pos j)⟩
      dsimp [idx, cg]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Nat.mul_div_right _ hK_pos,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast _ 2,
        Nat.cast_ofNat, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
      simp [mul_comm, Nat.cast_add, Nat.cast_one]
    · dsimp [cg]; split_ifs with hcond
      · exfalso; obtain ⟨q', hq'⟩ := hcond.1
        have hq'_pos : 0 < q' := by
          rcases Nat.eq_zero_or_pos q' with rfl | hp; · simp at hq'; omega
          · exact hp
        exact hn ⟨q' - 1, by dsimp [idx]; rw [Nat.sub_add_cancel hq'_pos, ← hq']⟩
      · simp
  let g : HardySpace := hardySpaceOfSummable hcg_l2
  let Q : ℂ[X] := prodPoly L; let f : HardySpace := analyticToeplitz (polyHInfty Q) g
  obtain ⟨F, hF⟩ := (mem_range_toHardy_iff_rational_roots hab hcop hL hq_fac hq_ext hr_closed
    ha_eval hb_eval f).mpr ⟨g, 0, Or.inl rfl, fun z hz ↦ by
      rw [diskFunction_analyticToeplitz _ _ (mem_ball_zero_iff.mp hz),
        evalHInftyDisc_polyHInfty Q hz, Polynomial.eval_zero, add_zero]⟩
  have hQ_coeff0_norm : ‖Q.coeff 0‖ = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prodPoly]; clear * - hL
    induction L with
    | nil => simp
    | cons ζ L ih =>
      rw [List.map_cons, List.prod_cons, norm_mul, zero_sub, norm_neg, hL ζ (by simp), one_mul]
      exact ih fun ξ hξ ↦ hL ξ (by simp [hξ])
  have hf_gap (j : ℕ) : ‖hardyBasis.repr f (K * (j + 1))‖ = ((j + 1 : ℝ) ^ (-α)) := by
    have hmul_disk : ∀ z ∈ ball (0 : ℂ) 1, f.diskFunction z = Q.eval z * g.diskFunction z :=
      fun z hz ↦ by
        rw [diskFunction_analyticToeplitz _ _ (mem_ball_zero_iff.mp hz),
          evalHInftyDisc_polyHInfty Q hz]
    rw [hardyBasis_repr_eq_diskTaylorCoeff, diskTaylorCoeff_congr_ball hmul_disk (K * (j + 1)),
      diskTaylorCoeff_poly_mul Q g.differentiableOn_diskFunction (K * (j + 1))]
    have hsum_single : (∑ i ∈ Finset.range (K * (j + 1) + 1), Q.coeff i *
        Complex.diskTaylorCoeff g.diskFunction (K * (j + 1) - i)) =
        Q.coeff 0 * ((((j + 1 : ℝ) ^ (-α) : ℝ) : ℂ)) := by
      rw [Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, ← hardyBasis_repr_eq_diskTaylorCoeff,
          hardyBasis_repr_hardySpaceOfSummable hcg_l2]
        have hcond : K ∣ K * (j + 1) ∧ 0 < K * (j + 1) :=
          ⟨dvd_mul_right K (j + 1), mul_pos hK_pos (Nat.succ_pos j)⟩
        dsimp [cg]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Nat.mul_div_right _ hK_pos]
        simp
      · intro i hi hi0
        rw [← hardyBasis_repr_eq_diskTaylorCoeff, hardyBasis_repr_hardySpaceOfSummable hcg_l2]
        rcases le_or_gt i L.length with hle | hgt
        · have hnot : ¬ (K ∣ K * (j + 1) - i) := fun hdvd ↦ by
            have hle_mul : i ≤ K * (j + 1) := by have := Finset.mem_range.mp hi; omega
            have hdvd_i : K ∣ i := (Nat.dvd_add_right hdvd).mp
              ((Nat.sub_add_cancel hle_mul).symm ▸ dvd_mul_right K (j + 1))
            exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd_i) (not_le.mpr (by omega))
          dsimp [cg]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hnot), mul_zero]
        · have hdeg : Q.natDegree < i := by dsimp [Q]; rw [natDegree_prodPoly]; exact hgt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
    rw [hsum_single, norm_mul, hQ_coeff0_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  by_contra hconv; push Not at hconv
  have hF' : DeBrangesRovnyakSpace.toHardy b F = f := hF
  have hconv_f (m : ℕ) : ∃ s : ℂ, HasCoeffSeriesLimit (smirnovQuot a b) f m s := hF' ▸ hconv F m
  have hbound_rem (r : Fin K) : ∃ M_r : ℝ, 0 ≤ M_r ∧ ∀ j : ℕ,
      ‖Complex.diskTaylorCoeff (smirnovQuot a b) (K * (j + 1) - r.1)‖ ≤ M_r * (j + 1 : ℝ) ^ α := by
    obtain ⟨s, hs⟩ := hconv_f r.1
    have hidx : Tendsto (fun j : ℕ ↦ K * (j + 1) - r.1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by
        have hk1 : 1 ≤ K := hK_pos; have hr1 : r.1 < K := r.2
        have hKj : K * (j + 1) ≥ j + K := by nlinarith
        omega⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_zero_iff_norm_tendsto_zero.mp
      (hs.tendsto_term_zero.comp hidx)).eventually_lt_const zero_lt_one)
    let M_r : ℝ := 1 + ∑ j ∈ Finset.range N,
      ‖Complex.diskTaylorCoeff (smirnovQuot a b) (K * (j + 1) - r.1)‖ * ((j + 1 : ℝ) ^ (-α))
    refine ⟨M_r, by positivity, fun j ↦ ?_⟩
    have hprod_le : ‖Complex.diskTaylorCoeff (smirnovQuot a b) (K * (j + 1) - r.1)‖ *
        ((j + 1 : ℝ) ^ (-α)) ≤ M_r := by
      by_cases hjN : j < N
      · have h1 := Finset.single_le_sum (f := fun j ↦
          ‖Complex.diskTaylorCoeff (smirnovQuot a b) (K * (j + 1) - r.1)‖ * ((j + 1 : ℝ) ^ (-α)))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hjN)
        linarith
      · have hj' := hN j (not_lt.mp hjN); dsimp only [Function.comp_apply] at hj'
        have hrle : r.1 ≤ K * (j + 1) := r.2.le.trans (Nat.le_mul_of_pos_right K (Nat.succ_pos j))
        rw [Nat.add_sub_cancel' hrle, norm_mul, Complex.norm_conj, hf_gap j] at hj'
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N,
            ‖Complex.diskTaylorCoeff (smirnovQuot a b) (K * (j + 1) - r.1)‖ *
              ((j + 1 : ℝ) ^ (-α)) := Finset.sum_nonneg fun _ _ ↦ by positivity
        dsimp [M_r]; linarith
    exact (mul_le_mul_of_nonneg_right hprod_le (by positivity)).trans_eq' (by
      rw [mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < (j : ℝ) + 1), neg_add_cancel,
        Real.rpow_zero, mul_one])
  choose M_fn hM_nonneg hM_bd using hbound_rem
  let C : ℝ := max ‖Complex.diskTaylorCoeff (smirnovQuot a b) 0‖ (∑ r : Fin K, M_fn r)
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
  have hbd_all (n : ℕ) : ‖Complex.diskTaylorCoeff (smirnovQuot a b) n‖ ≤ C * (1 + (n : ℝ)) ^ α := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one] using
        (le_max_left _ _ : ‖Complex.diskTaylorCoeff (smirnovQuot a b) 0‖ ≤ C)
    · let j : ℕ := (n - 1) / K
      have hmod := Nat.mod_lt (n - 1) hK_pos
      have hj_eq : K * j + (n - 1) % K = n - 1 := Nat.div_add_mod (n - 1) K
      have hKj : K * (j + 1) = K * j + K := Nat.mul_succ K j
      let r : Fin K := ⟨K * (j + 1) - n, by omega⟩
      have hn_eq : K * (j + 1) - r.1 = n := by dsimp [r]; omega
      have hM_le_C : M_fn r ≤ C :=
        (Finset.single_le_sum (fun s _ ↦ hM_nonneg s) (Finset.mem_univ r)).trans (le_max_right _ _)
      have hj_le_n : (j : ℝ) + 1 ≤ 1 + (n : ℝ) := by
        have hjK := Nat.div_le_self (n - 1) K; exact_mod_cast (by omega : j + 1 ≤ 1 + n)
      calc ‖Complex.diskTaylorCoeff (smirnovQuot a b) n‖
          = ‖Complex.diskTaylorCoeff (smirnovQuot a b) (K * (j + 1) - r.1)‖ := by rw [hn_eq]
        _ ≤ M_fn r * (j + 1 : ℝ) ^ α := hM_bd r j
        _ ≤ C * (1 + (n : ℝ)) ^ α :=
            mul_le_mul hM_le_C (Real.rpow_le_rpow (by positivity) hj_le_n hα0.le) (by positivity) hC
  have hquot : ∀ z ∈ ball (0 : ℂ) 1, smirnovQuot a b z = p.eval z / q.eval z := fun z hz ↦ by
    rw [smirnovQuot_apply, ha_eval z hz, hb_eval z hz,
      div_div_div_cancel_right₀ (hr_closed z (ball_subset_closedBall hz))]
  exact hmult ((hasSimpleCirclePoles_iff_of_coprime hcop hq_ball hquot).mpr
    (lemma_bdedcoeffs_simple_of_growth hcop hq_ball hα0 hα1 hC
      fun n ↦ by rw [← diskTaylorCoeff_congr_ball hquot n]; exact hbd_all n))

end Papers.arxiv_2605_30114

end
