module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15395.WishartDensity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Probability.Distributions.Hypoexponential.Transforms

/-!
# Strict Separation of $\mathrm{MPH}^*_n$ and $\mathrm{MVPH}_n$ ($n \ge 3$)

This module completes Section 4 (`\label{sec-separation}`) of Oscar Peralta, *Equivalence and
Separation for Multivariate Matrix-Exponential and Phase-Type Distribution Classes*
(`arXiv:2605.15395`), under standard Lean axioms, proving:

1. **Minimal-denominator leading factorization invariant (Theorem 4.2)**:
   `Papers.«arxiv-2605.15395».mphStar_minimal_denominator_leading_factorization` shows that for
   any $\mu \in \mathrm{MPH}^*_n$ with minimal rational Laplace transform $P / Q$ (`Q(0) ≠ 0`,
   `IsRelPrime P Q`), after scaling by `c ∈ {1, -1}` the leading homogeneous part of `Q` factors
   into real linear forms with nonnegative coefficients.
2. **Wishart separation in dimension `3` (Theorems 4.5 and 4.6)**:
   `Papers.«arxiv-2605.15395».wishartTraceLaw_not_mem_mphStarClass` proves
   `wishartTraceLaw ∉ mphStarClass 3` via Theorem 4.2 and quadratic non-factorization of
   `wishartLeadingQuad`, while `Papers.«arxiv-2605.15395».wishartTraceLaw_mem_mvphClass` proves
   `wishartTraceLaw ∈ mvphClass 3` by identifying every nonnegative projection with a two-stage
   hypoexponential distribution.
3. **Strict separation for all dimensions `n ≥ 3` (Corollary 4.7)**:
   `Papers.«arxiv-2605.15395».mphStarClass_ssubset_mvphClass` establishes the strict inclusion
   `mphStarClass n ⊂ mvphClass n` for all `n ≥ 3` by adjoining `n - 3` independent `Exp(1)`
   coordinates to `wishartTraceLaw`.

## Main declarations

* `Papers.«arxiv-2605.15395».mphStar_minimal_denominator_leading_factorization`
* `Papers.«arxiv-2605.15395».wishartTraceLaw_not_mem_mphStarClass`
* `Papers.«arxiv-2605.15395».wishartTraceLaw_mem_mvphClass`
* `Papers.«arxiv-2605.15395».mphStarClass_ssubset_mvphClass`

## Source correspondence

* Section 4 (`\label{sec-separation}`), `MVME_MVPH_Final.tex`:
  * Theorem 4.2 (`\label{thm-invariant}`):
    `mphStar_minimal_denominator_leading_factorization`.
  * Theorem 4.5 (`\label{thm-notmph}`): `wishartTraceLaw_not_mem_mphStarClass`.
  * Theorem 4.6 (`\label{thm-mvph}`): `wishartTraceLaw_mem_mvphClass`.
  * Corollary 4.7 (`\label{cor-alln}`): `mphStarClass_ssubset_mvphClass`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix Topology MeasureTheory

namespace Papers.arxiv_2605_15395

/-! ### 1. Minimal-Denominator Leading Factorization Invariant (Theorem 4.2) -/

private lemma continuous_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun s : Fin n → ℝ ↦ MvPolynomial.eval s P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have heq : (fun s : Fin n → ℝ ↦ MvPolynomial.eval s (p + q)) =
        fun s : Fin n → ℝ ↦ MvPolynomial.eval s p + MvPolynomial.eval s q :=
      funext fun s ↦ map_add (MvPolynomial.eval s) p q
    rw [heq]
    exact hp.add hq
  | mul_X p j hp =>
    have heq : (fun s : Fin n → ℝ ↦ MvPolynomial.eval s (p * MvPolynomial.X j)) =
        fun s : Fin n → ℝ ↦ MvPolynomial.eval s p * s j := by
      ext s; simp [map_mul, MvPolynomial.eval_X]
    rw [heq]
    exact hp.mul (continuous_apply j)

/-- **Theorem 4.2 (`\label{thm-invariant}`, $\mathrm{MPH}^*_n$ factorization)**: if
`μ ∈ mphStarClass n` has joint Laplace transform `P(s) / Q(s)` in minimal form (`IsRelPrime P Q`,
`MvPolynomial.eval 0 Q ≠ 0`) on `{s ∈ nonnegOrthant n | MvPolynomial.eval s Q ≠ 0}`, then for some
sign `c ∈ {1, -1}`, `MvPolynomial.C c * Q` has a nonnegative linear leading factorization. -/
theorem mphStar_minimal_denominator_leading_factorization {n : ℕ}
    {μ : Measure (Fin n → ℝ)} (hμ : μ ∈ mphStarClass n)
    {P Q : MvPolynomial (Fin n) ℝ} (hPQ : IsRelPrime P Q)
    (hQ0 : MvPolynomial.eval 0 Q ≠ 0)
    (hL : ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n → MvPolynomial.eval s Q ≠ 0 →
      jointLaplace μ s = MvPolynomial.eval s P / MvPolynomial.eval s Q) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ HasNonnegLinearLeadingFactorization (MvPolynomial.C c * Q) := by
  obtain ⟨_hsupp, m, _hm, α, T, K, hT, _hα_nn, _hα1, hK, hL_kulk⟩ := hμ
  let F : MvPolynomial (Fin n) ℝ := kulkarniDetPoly T K
  let N : MvPolynomial (Fin n) ℝ := kulkarniNumPoly (1 - α ⬝ᵥ 1) α T K (-(T *ᵥ 1))
  obtain ⟨hF_ne, hF0, hF_fac⟩ :=
    hasNonnegLinearLeadingFactorization_kulkarniDetPoly hT.isNonsingularMMatrix_neg.isPMatrix hK
  let U : Set (Fin n → ℝ) :=
    {s | (∀ j, 0 < s j) ∧ MvPolynomial.eval s F ≠ 0 ∧ MvPolynomial.eval s Q ≠ 0}
  have hcont_F : Continuous (fun s : Fin n → ℝ ↦ MvPolynomial.eval s F) :=
    continuous_mvPolynomial_eval F
  have hcont_Q : Continuous (fun s : Fin n → ℝ ↦ MvPolynomial.eval s Q) :=
    continuous_mvPolynomial_eval Q
  have hU_open : IsOpen U := by
    have hpos : IsOpen {s : Fin n → ℝ | ∀ j, 0 < s j} := by
      have heq : {s : Fin n → ℝ | ∀ j, 0 < s j} =
          ⋂ j : Fin n, (fun s : Fin n → ℝ ↦ s j) ⁻¹' Ioi 0 := by
        ext s; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
    have hF_open : IsOpen {s : Fin n → ℝ | MvPolynomial.eval s F ≠ 0} :=
      isOpen_compl_iff.mpr (isClosed_singleton.preimage hcont_F)
    have hQ_open : IsOpen {s : Fin n → ℝ | MvPolynomial.eval s Q ≠ 0} :=
      isOpen_compl_iff.mpr (isClosed_singleton.preimage hcont_Q)
    have heqU : U = {s : Fin n → ℝ | ∀ j, 0 < s j} ∩
        ({s : Fin n → ℝ | MvPolynomial.eval s F ≠ 0} ∩
          {s : Fin n → ℝ | MvPolynomial.eval s Q ≠ 0}) := by
      ext s; simp [U]
    rw [heqU]
    exact hpos.inter (hF_open.inter hQ_open)
  have hU_ne : U.Nonempty := by
    have hnearF : ∀ᶠ s in 𝓝 (0 : Fin n → ℝ), MvPolynomial.eval s F ≠ 0 :=
      (hcont_F.continuousAt).eventually_ne hF0.ne'
    have hnearQ : ∀ᶠ s in 𝓝 (0 : Fin n → ℝ), MvPolynomial.eval s Q ≠ 0 :=
      (hcont_Q.continuousAt).eventually_ne hQ0
    obtain ⟨V, hV_mem, hV_sub⟩ := (hnearF.and hnearQ).exists_mem
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV_mem
    let s : Fin n → ℝ := fun _ ↦ r / 2
    have hs_ball : s ∈ Metric.ball (0 : Fin n → ℝ) r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
      intro j
      change dist (r / 2) 0 < r
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    have hs_pair := hV_sub s (hr_sub hs_ball)
    exact ⟨s, fun _ ↦ half_pos hr_pos, hs_pair.1, hs_pair.2⟩
  have hNQ_eq_PF : N * Q = P * F := by
    by_contra hne
    have hdiff_ne : N * Q - P * F ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨s, hsU, hdiff_s⟩ := exists_eval_ne_zero_of_isOpen_nonempty hdiff_ne hU_open hU_ne
    have hs_orth : s ∈ nonnegOrthant n := fun j ↦ (hsU.1 j).le
    have hsF : MvPolynomial.eval s F ≠ 0 := hsU.2.1
    have hsQ : MvPolynomial.eval s Q ≠ 0 := hsU.2.2
    have hs_unit : IsUnit (-T + Matrix.diagonal (K *ᵥ s)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (by rwa [← eval_kulkarniDetPoly]))
    have hrat_eq :
        MvPolynomial.eval s N / MvPolynomial.eval s F =
          MvPolynomial.eval s P / MvPolynomial.eval s Q := by
      rw [eval_kulkarniNumPoly_div_kulkarniDetPoly (1 - α ⬝ᵥ 1) α T K (-(T *ᵥ 1)) hs_unit,
        ← hL_kulk s hs_orth, hL s hs_orth hsQ]
    have hmul_eq :
        MvPolynomial.eval s N * MvPolynomial.eval s Q =
          MvPolynomial.eval s P * MvPolynomial.eval s F :=
      (div_eq_div_iff hsF hsQ).mp hrat_eq
    apply hdiff_s
    simp [hmul_eq]
  have hQ_dvd_F : Q ∣ F := hPQ.symm.dvd_of_dvd_mul_left ⟨N, by rw [← hNQ_eq_PF, mul_comm]⟩
  exact exists_sign_hasNonnegLinearLeadingFactorization_of_dvd hF_ne hF_fac hQ_dvd_F

/-! ### 2. Wishart Separation in Dimension 3 (Theorems 4.5 and 4.6) -/

/-- **Theorem 4.5 (`\label{thm-notmph}`, `X ∉ MPH*_3`)**: `wishartTraceLaw` admits no
finite-dimensional $\mathrm{MPH}^*_3$ representation. -/
theorem wishartTraceLaw_not_mem_mphStarClass : wishartTraceLaw ∉ mphStarClass 3 := by
  intro hmph
  have hPQ : IsRelPrime (1 : MvPolynomial (Fin 3) ℝ) wishartDetPoly := isRelPrime_one_left
  have hQ0 : MvPolynomial.eval 0 wishartDetPoly ≠ 0 := by
    rw [eval_wishartDetPoly, show wishartPencil 0 = 0 by ext i j; simp [wishartPencil_def],
      add_zero, Matrix.det_one]
    exact one_ne_zero
  have hL : ∀ s : Fin 3 → ℝ, s ∈ nonnegOrthant 3 → MvPolynomial.eval s wishartDetPoly ≠ 0 →
      jointLaplace wishartTraceLaw s =
        MvPolynomial.eval s 1 / MvPolynomial.eval s wishartDetPoly := by
    intro s hs _
    rw [jointLaplace_wishartTraceLaw_eq_one_div_eval s hs, map_one]
  obtain ⟨c, hc, hfac⟩ :=
    mphStar_minimal_denominator_leading_factorization hmph hPQ hQ0 hL
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  exact not_hasNonnegLinearLeadingFactorization_C_mul_wishartDetPoly c hc_ne hfac

/-- **Theorem 4.6 (`\label{thm-mvph}`, `X ∈ MVPH_3`)**: every nonzero nonnegative linear
projection of `wishartTraceLaw` is a two-stage hypoexponential distribution, hence phase-type;
thus `wishartTraceLaw ∈ mvphClass 3`. -/
theorem wishartTraceLaw_mem_mvphClass : wishartTraceLaw ∈ mvphClass 3 := by
  refine ⟨isSupportedOnNonnegOrthant_wishartTraceLaw, fun a ha hane ↦ ?_⟩
  obtain ⟨lam₁, lam₂, hlam₁, hlam₂, hdet⟩ :=
    exists_pos_eigenvalues_det_one_add_smul_wishartPencil ha hane
  let r : Fin 2 → ℝ := ![lam₁⁻¹, lam₂⁻¹]
  have hr : ∀ i : Fin 2, 0 < r i := fun i ↦ by
    fin_cases i
    · exact inv_pos.mpr hlam₁
    · exact inv_pos.mpr hlam₂
  let μ_hypo : Measure ℝ := TauCeti.Probability.hypoexponentialMeasure r
  let _ : IsProbabilityMeasure μ_hypo :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hr
  have hsupp_hypo : IsSupportedOnNonneg μ_hypo := by
    have hae := TauCeti.Probability.ae_pos_hypoexponentialMeasure r
    rw [ae_iff] at hae
    exact ⟨inferInstance,
      measure_mono_null (fun x (hx : x ∉ Ici (0 : ℝ)) ↦ not_lt.mpr (le_of_not_ge hx)) hae⟩
  have hsupp_proj : IsSupportedOnNonneg (wishartTraceLaw.map (fun x ↦ a ⬝ᵥ x)) :=
    isSupportedOnNonnegOrthant_wishartTraceLaw.map_dotProduct ha
  have heq : wishartTraceLaw.map (fun x ↦ a ⬝ᵥ x) = μ_hypo := by
    refine ext_of_laplaceStieltjes_eq hsupp_proj hsupp_hypo fun u hu ↦ ?_
    rw [laplaceStieltjes_map_dotProduct,
      jointLaplace_wishartTraceLaw (u • a) (smul_mem_nonnegOrthant hu ha)]
    have hpencil : wishartPencil (u • a) = u • wishartPencil a := by
      simp only [wishartPencil_def, Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]
    rw [hpencil, hdet u]
    have hmgf := TauCeti.Probability.mgf_id_hypoexponentialMeasure hr (t := -u) fun i ↦ by
      have hri : 0 < r i := hr i
      linarith
    rw [mgf] at hmgf
    have hlap_hypo : laplaceStieltjes μ_hypo u = ∏ i : Fin 2, r i / (r i + u) := by
      change ∫ x : ℝ, Real.exp (-u * id x) ∂μ_hypo = _
      rw [hmgf]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring_nf
    rw [hlap_hypo, Fin.prod_univ_two]
    have hl1 : r 0 = lam₁⁻¹ := rfl
    have hl2 : r 1 = lam₂⁻¹ := rfl
    rw [hl1, hl2]
    have hpos1 : 0 < 1 + u * lam₁ := by positivity
    have hpos2 : 0 < 1 + u * lam₂ := by positivity
    have hrpos1 : 0 < lam₁⁻¹ + u := by positivity
    have hrpos2 : 0 < lam₂⁻¹ + u := by positivity
    field_simp [hlam₁.ne', hlam₂.ne', hpos1.ne', hpos2.ne', hrpos1.ne', hrpos2.ne']
  rw [heq]
  exact hypoexponentialMeasure_mem_phClass hr

/-! ### 3. Strict Separation in Every Dimension `n ≥ 3` (Corollary 4.7) -/

private noncomputable def wishartTailMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1

private lemma isProbabilityMeasure_wishartTailMeasure (m : ℕ) :
    IsProbabilityMeasure (wishartTailMeasure m) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨?_⟩
  rw [wishartTailMeasure, Measure.pi_univ]
  simp [measure_univ]

private lemma isSupportedOnNonnegOrthant_wishartTailMeasure (m : ℕ) :
    IsSupportedOnNonnegOrthant (wishartTailMeasure m) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let _ := isProbabilityMeasure_wishartTailMeasure m
  refine ⟨inferInstance, ?_⟩
  have hae : ∀ᵐ y ∂(wishartTailMeasure m), y ∈ nonnegOrthant m := by
    have hae_coord : ∀ i : Fin m, ∀ᵐ y ∂(wishartTailMeasure m), 0 ≤ y i := by
      intro i
      have hae_i : ∀ᵐ x : ℝ ∂ProbabilityTheory.expMeasure 1, 0 ≤ x := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
        exact hx.le
      have hsub : {y : Fin m → ℝ | ¬ 0 ≤ y i} ⊆
          Set.univ.pi (fun j ↦ if j = i then {x : ℝ | ¬ 0 ≤ x} else Set.univ) := by
        intro y hy j _
        by_cases hj : j = i
        · subst hj; simpa using hy
        · simp [hj]
      rw [ae_iff]
      refine measure_mono_null hsub ?_
      rw [wishartTailMeasure, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa [ae_iff] using hae_i
    filter_upwards [ae_all_iff.mpr hae_coord] with y hy
    exact hy
  rw [ae_iff] at hae
  exact hae

private lemma wishartTailMeasure_dotProduct_mem_phClass (m : ℕ) (b : Fin m → ℝ)
    (hb : ∀ j, 0 ≤ b j) :
    ((wishartTailMeasure m).map (fun y ↦ b ⬝ᵥ y)) ∈ phClass := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  induction m with
  | zero =>
    have hmap0 : (wishartTailMeasure 0).map (fun y ↦ b ⬝ᵥ y) = Measure.dirac 0 := by
      have hdot0 : (fun y : Fin 0 → ℝ ↦ b ⬝ᵥ y) = fun _ ↦ (0 : ℝ) := by
        ext y; simp [dotProduct]
      rw [hdot0, Measure.map_const]
      simp [(isProbabilityMeasure_wishartTailMeasure 0).measure_univ]
    rw [hmap0]
    exact dirac_zero_mem_phClass
  | succ m ih =>
    let _ := isProbabilityMeasure_wishartTailMeasure m
    let _ := isProbabilityMeasure_wishartTailMeasure (m + 1)
    let eFin : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
    have hemp :
        MeasurePreserving eFin (wishartTailMeasure (m + 1))
          ((ProbabilityTheory.expMeasure (1 : ℝ)).prod (wishartTailMeasure m)) :=
      measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ ProbabilityTheory.expMeasure (1 : ℝ)) 0
    let bTail : Fin m → ℝ := fun j ↦ b j.succ
    have hbTail : ∀ j, 0 ≤ bTail j := fun j ↦ hb j.succ
    let ν₀ : Measure ℝ := (ProbabilityTheory.expMeasure (1 : ℝ)).map (fun x ↦ b 0 * x)
    let νTail : Measure ℝ := (wishartTailMeasure m).map (fun y ↦ bTail ⬝ᵥ y)
    have hν₀_ph : ν₀ ∈ phClass := by
      have hsc := map_mul_mem_phClass (expMeasure_mem_phClass zero_lt_one) (hb 0)
      simpa [ν₀, mul_comm] using hsc
    have hνTail_ph : νTail ∈ phClass := ih bTail hbTail
    have hconv_eq : ((wishartTailMeasure (m + 1)).map (fun y ↦ b ⬝ᵥ y)) = ν₀ ∗ νTail := by
      have hmeas₀ : Measurable (fun x : ℝ ↦ b 0 * x) :=
        (continuous_const.mul continuous_id).measurable
      have hmeasTail : Measurable (fun y : Fin m → ℝ ↦ bTail ⬝ᵥ y) :=
        (continuous_const.dotProduct continuous_id).measurable
      have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
        (continuous_fst.add continuous_snd).measurable
      have hfn : (fun y : Fin (m + 1) → ℝ ↦ b ⬝ᵥ y) =
          ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
            Prod.map (fun x ↦ b 0 * x) (fun y ↦ bTail ⬝ᵥ y)) ∘ eFin := by
        ext y
        simp only [Function.comp_apply, Prod.map_apply, dotProduct, Fin.sum_univ_succ,
          eFin, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
        rfl
      rw [hfn, ← Measure.map_map (hadd_meas.comp (hmeas₀.prodMap hmeasTail)) eFin.measurable,
        hemp.map_eq, ← Measure.map_map hadd_meas (hmeas₀.prodMap hmeasTail),
        ← Measure.map_prod_map _ _ hmeas₀ hmeasTail]
      rfl
    rw [hconv_eq]
    exact conv_mem_phClass hν₀_ph hνTail_ph

private def splitFin {n : ℕ} (hn : 3 ≤ n) (y : Fin n → ℝ) : (Fin 3 → ℝ) × (Fin (n - 3) → ℝ) :=
  (fun i : Fin 3 ↦ y ⟨i.1, by omega⟩, fun j : Fin (n - 3) ↦ y ⟨3 + j.1, by omega⟩)

private def joinFin {n : ℕ} (hn : 3 ≤ n) (p : (Fin 3 → ℝ) × (Fin (n - 3) → ℝ)) :
    Fin n → ℝ :=
  fun i ↦ if hi : i.1 < 3 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - 3, by omega⟩

private lemma splitFin_measurable {n : ℕ} (hn : 3 ≤ n) : Measurable (splitFin hn) :=
  Measurable.prodMk
    (Measurable.of_eval fun i : Fin 3 ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin n))
    (Measurable.of_eval fun j : Fin (n - 3) ↦ measurable_pi_apply (⟨3 + j.1, by omega⟩ : Fin n))

private lemma joinFin_measurable {n : ℕ} (hn : 3 ≤ n) : Measurable (joinFin hn) :=
  Measurable.of_eval fun i : Fin n ↦ by
    by_cases hi : i.1 < 3
    · have hfn : (fun p : (Fin 3 → ℝ) × (Fin (n - 3) → ℝ) ↦ joinFin hn p i) =
          fun p ↦ p.1 ⟨i.1, hi⟩ := funext fun p ↦ by simp [joinFin, hi]
      rw [hfn]
      exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin 3)).comp measurable_fst
    · have hfn : (fun p : (Fin 3 → ℝ) × (Fin (n - 3) → ℝ) ↦ joinFin hn p i) =
          fun p ↦ p.2 ⟨i.1 - 3, by omega⟩ := funext fun p ↦ by simp [joinFin, hi]
      rw [hfn]
      exact (measurable_pi_apply (⟨i.1 - 3, by omega⟩ : Fin (n - 3))).comp measurable_snd

private lemma splitFin_joinFin {n : ℕ} (hn : 3 ≤ n)
    (p : (Fin 3 → ℝ) × (Fin (n - 3) → ℝ)) : splitFin hn (joinFin hn p) = p := by
  ext i
  · simp [splitFin, joinFin]
  · simp [splitFin, joinFin]

private lemma dotProduct_joinFin {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (p : (Fin 3 → ℝ) × (Fin (n - 3) → ℝ)) :
    a ⬝ᵥ joinFin hn p = (splitFin hn a).1 ⬝ᵥ p.1 + (splitFin hn a).2 ⬝ᵥ p.2 := by
  let e : Fin 3 ⊕ Fin (n - 3) ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨3 + j.1, by omega⟩)
      invFun := fun i ↦ if hi : i.1 < 3 then Sum.inl ⟨i.1, hi⟩
        else Sum.inr ⟨i.1 - 3, by omega⟩
      left_inv := by
        rintro (i | j)
        · simp [i.isLt]
        · have hnot : ¬ 3 + j.1 < 3 := by omega
          simp [hnot]
      right_inv := fun i ↦ by
        by_cases hi : i.1 < 3
        · simp [hi]
        · simp only [hi, ↓reduceDIte, Sum.elim_inr]
          ext
          dsimp
          omega }
  rw [dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnot : ¬ 3 + j.1 < 3 := by omega
  simp [e, splitFin, joinFin, hnot]

private noncomputable def wishartPaddedMeasure (n : ℕ) (hn : 3 ≤ n) : Measure (Fin n → ℝ) :=
  (wishartTraceLaw.prod (wishartTailMeasure (n - 3))).map (joinFin hn)

private lemma isProbabilityMeasure_wishartPaddedMeasure {n : ℕ} (hn : 3 ≤ n) :
    IsProbabilityMeasure (wishartPaddedMeasure n hn) := by
  let _ := isProbabilityMeasure_wishartTailMeasure (n - 3)
  refine ⟨?_⟩
  rw [wishartPaddedMeasure, Measure.map_apply (joinFin_measurable hn) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma isSupportedOnNonnegOrthant_wishartPaddedMeasure {n : ℕ} (hn : 3 ≤ n) :
    IsSupportedOnNonnegOrthant (wishartPaddedMeasure n hn) := by
  let _ := isProbabilityMeasure_wishartTailMeasure (n - 3)
  let _ := isProbabilityMeasure_wishartPaddedMeasure hn
  refine ⟨inferInstance, ?_⟩
  rw [wishartPaddedMeasure, Measure.map_apply (joinFin_measurable hn)
    (measurableSet_nonnegOrthant n).compl]
  have hsub : (joinFin hn) ⁻¹' (nonnegOrthant n)ᶜ ⊆
      (nonnegOrthant 3)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (nonnegOrthant (n - 3))ᶜ := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_compl_iff, mem_nonnegOrthant_iff, not_forall, not_le]
      at hp
    obtain ⟨i, hi⟩ := hp
    by_cases hi3 : i.1 < 3
    · left
      refine ⟨?_, Set.mem_univ _⟩
      simp only [Set.mem_compl_iff, mem_nonnegOrthant_iff, not_forall, not_le]
      exact ⟨⟨i.1, hi3⟩, by simpa [joinFin, hi3] using hi⟩
    · right
      refine ⟨Set.mem_univ _, ?_⟩
      simp only [Set.mem_compl_iff, mem_nonnegOrthant_iff, not_forall, not_le]
      exact ⟨⟨i.1 - 3, by omega⟩, by simpa [joinFin, hi3] using hi⟩
  refine measure_mono_null hsub ?_
  rw [← nonpos_iff_eq_zero]
  refine (measure_union_le _ _).trans ?_
  rw [Measure.prod_prod, isSupportedOnNonnegOrthant_wishartTraceLaw.2, zero_mul,
    Measure.prod_prod, (isSupportedOnNonnegOrthant_wishartTailMeasure (n - 3)).2, mul_zero,
    add_zero]

private lemma wishartPaddedMeasure_mem_mvphClass {n : ℕ} (hn : 3 ≤ n) :
    wishartPaddedMeasure n hn ∈ mvphClass n := by
  let _ := isProbabilityMeasure_wishartTailMeasure (n - 3)
  let _ := isProbabilityMeasure_wishartPaddedMeasure hn
  have hsupp_pad := isSupportedOnNonnegOrthant_wishartPaddedMeasure hn
  refine ⟨hsupp_pad, fun a ha _hane ↦ ?_⟩
  let a₁ : Fin 3 → ℝ := (splitFin hn a).1
  let a₂ : Fin (n - 3) → ℝ := (splitFin hn a).2
  have ha₁ : a₁ ∈ nonnegOrthant 3 := fun i ↦ ha ⟨i.1, by omega⟩
  have ha₂ : a₂ ∈ nonnegOrthant (n - 3) := fun j ↦ ha ⟨3 + j.1, by omega⟩
  let ν₁ : Measure ℝ := wishartTraceLaw.map (fun x ↦ a₁ ⬝ᵥ x)
  let ν₂ : Measure ℝ := (wishartTailMeasure (n - 3)).map (fun y ↦ a₂ ⬝ᵥ y)
  have hν₁_ph : ν₁ ∈ phClass := by
    by_cases ha₁0 : a₁ = 0
    · have hmap0 : ν₁ = Measure.dirac (0 : ℝ) := by
        dsimp only [ν₁]
        rw [ha₁0]
        simp only [zero_dotProduct]
        rw [Measure.map_const]
        simp [isProbabilityMeasure_wishartTraceLaw.measure_univ]
      rw [hmap0]
      exact dirac_zero_mem_phClass
    · exact wishartTraceLaw_mem_mvphClass.2 a₁ ha₁ ha₁0
  have hν₂_ph : ν₂ ∈ phClass := wishartTailMeasure_dotProduct_mem_phClass (n - 3) a₂ ha₂
  have hconv_eq : (wishartPaddedMeasure n hn).map (fun x ↦ a ⬝ᵥ x) = ν₁ ∗ ν₂ := by
    have hmeas_dot : Measurable (fun x : Fin n → ℝ ↦ a ⬝ᵥ x) :=
      (continuous_const.dotProduct continuous_id).measurable
    have hmeas1 : Measurable (fun x : Fin 3 → ℝ ↦ a₁ ⬝ᵥ x) :=
      (continuous_const.dotProduct continuous_id).measurable
    have hmeas2 : Measurable (fun y : Fin (n - 3) → ℝ ↦ a₂ ⬝ᵥ y) :=
      (continuous_const.dotProduct continuous_id).measurable
    have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
      (continuous_fst.add continuous_snd).measurable
    rw [wishartPaddedMeasure, Measure.map_map hmeas_dot (joinFin_measurable hn)]
    have hfn : (fun x : Fin n → ℝ ↦ a ⬝ᵥ x) ∘ joinFin hn =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map (fun x ↦ a₁ ⬝ᵥ x) (fun y ↦ a₂ ⬝ᵥ y) := by
      ext ⟨x, y⟩
      exact dotProduct_joinFin hn a (x, y)
    rw [hfn, ← Measure.map_map hadd_meas (hmeas1.prodMap hmeas2),
      ← Measure.map_prod_map _ _ hmeas1 hmeas2]
    rfl
  rw [hconv_eq]
  exact conv_mem_phClass hν₁_ph hν₂_ph

private lemma wishartPaddedMeasure_not_mem_mphStarClass {n : ℕ} (hn : 3 ≤ n) :
    wishartPaddedMeasure n hn ∉ mphStarClass n := by
  intro hmph
  let _ := isProbabilityMeasure_wishartTailMeasure (n - 3)
  let _ := isProbabilityMeasure_wishartPaddedMeasure hn
  obtain ⟨_hsupp, m, hm, α, T, K, hT, hα_nn, hα1, hK, hL⟩ := hmph
  let K₃ : Matrix (Fin m) (Fin 3) ℝ := fun i j ↦ K i ⟨j.1, by omega⟩
  have hK₃ : K₃.IsEntrywiseNonneg := fun i j ↦ hK.apply i ⟨j.1, by omega⟩
  have hL₃ : ∀ s : Fin 3 → ℝ, s ∈ nonnegOrthant 3 →
      jointLaplace wishartTraceLaw s =
        (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T + Matrix.diagonal (K₃ *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1))) := by
    intro s hs
    let sPad : Fin n → ℝ := joinFin hn (s, 0)
    have hsPad : sPad ∈ nonnegOrthant n := fun i ↦ by
      dsimp only [sPad, joinFin]
      split_ifs with hi
      · exact hs ⟨i.1, hi⟩
      · exact le_rfl
    have hKs : K *ᵥ sPad = K₃ *ᵥ s := by
      ext i
      have hdot := dotProduct_joinFin hn (fun j ↦ K i j) (s, 0)
      simpa [K₃, splitFin, Matrix.mulVec, dotProduct] using hdot
    have hlap_eq :
        jointLaplace (wishartPaddedMeasure n hn) sPad = jointLaplace wishartTraceLaw s := by
      have hcont : Continuous (fun x : Fin n → ℝ ↦ Real.exp (-(sPad ⬝ᵥ x))) :=
        Real.continuous_exp.comp (continuous_const.dotProduct continuous_id).neg
      rw [jointLaplace_def, wishartPaddedMeasure,
        integral_map (joinFin_measurable hn).aemeasurable hcont.aestronglyMeasurable]
      have hfn : (fun p : (Fin 3 → ℝ) × (Fin (n - 3) → ℝ) ↦
          Real.exp (-(sPad ⬝ᵥ joinFin hn p))) =
          fun p ↦ Real.exp (-(s ⬝ᵥ p.1)) * (1 : ℝ) := by
        ext ⟨x, y⟩
        have hdot := dotProduct_joinFin hn sPad (x, y)
        have hs1 : (splitFin hn sPad).1 = s := by
          ext i; simp [sPad, splitFin, joinFin]
        have hs2 : (splitFin hn sPad).2 = 0 := by
          ext j; simp [sPad, splitFin, joinFin]
        rw [hdot, hs1, hs2, zero_dotProduct, add_zero, mul_one]
      rw [hfn, integral_prod_mul (fun x ↦ Real.exp (-(s ⬝ᵥ x))) (fun _ ↦ (1 : ℝ))]
      simp [jointLaplace_def]
    rw [← hlap_eq, hL sPad hsPad, hKs]
  exact wishartTraceLaw_not_mem_mphStarClass
    ⟨isSupportedOnNonnegOrthant_wishartTraceLaw, m, hm, α, T, K₃, hT, hα_nn, hα1, hK₃, hL₃⟩

/-- **Corollary 4.7 (`\label{cor-alln}`, `MPH*_n ⊂ MVPH_n` for `n ≥ 3`)**: for every `n ≥ 3`,
Kulkarni's reward-based class `mphStarClass n` is a proper subset of Bladt--Nielsen's
projection-defined class `mvphClass n`. -/
theorem mphStarClass_ssubset_mvphClass {n : ℕ} (hn : 3 ≤ n) :
    mphStarClass n ⊂ mvphClass n := by
  refine ⟨mphStarClass_subset_mvphClass n, ?_⟩
  rw [Set.not_subset]
  exact ⟨wishartPaddedMeasure n hn, wishartPaddedMeasure_mem_mvphClass hn,
    wishartPaddedMeasure_not_mem_mphStarClass hn⟩

end Papers.arxiv_2605_15395
