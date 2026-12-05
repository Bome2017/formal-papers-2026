module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34324.RandomDefs
public import Papers.arxiv_2610_34324.RandomSemicircle

import PaperLib.Probability.RandomMatrixUniversality.IsotropicLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.SpectralEdgeBound
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2610_34324.RandomCompetitor

/-!
# Probabilistic Contour Local Law and Normalized Spectral Competitor Lower Bound

Probabilistic local-law argument and spectral competitor objective lower bound for the Erdős–Rényi
random graph ensemble `G(n, 1/2)`:

1. **Asymptotic Wigner and uniform-moment properties of `MaxCut.wignerSignMatrixC`**: establishes
   `MaxCut.isAsymptoticWignerMatrix_wignerSignMatrixC` with parameters `(1, 1, 1)` and
   `MaxCut.hasUniformMoments_wignerSignMatrixC` with uniform moment bound `1`.
2. **Tight Stieltjes vertical/local Lipschitz bound**: proves
   `MaxCut.norm_semicircleStieltjes_sub_le_invMoment`, bounding
   `‖semicircleStieltjes v - semicircleStieltjes w‖` by
   `‖v - w‖ * semicircleInvMoment 2 (3 * d / 4)` on `{z : ℂ | 2 + 3 * d / 4 ≤ z.re}`.
3. **Deterministic contour net and simultaneous diagonal resolvent bound**: constructs a polynomial
   angular net `MaxCut.contourGrid` on the upper half of `sphere (2 + d) (d / 4)` with
   `d = n^(-1/5)` and lower imaginary cutoff `ηMin = n^(-11/20)`, combines spectral-edge rigidity,
   the entrywise isotropic local law on the net, complete eigenvector delocalization, and the
   Kolmogorov–Smirnov semicircle rate to establish simultaneous diagonal resolvent bounds on the
   contour and at `(2 + d : ℝ) • 1 - wignerSignMatrix n ω` for powers `3` and `4`.
4. **Random graph Max-Cut competitor lower bound**: proves
   `MaxCut.exists_const_spectralCompetitor_lower_bound` (failure probability `≤ n^(-D)` for any
   `D > 0`) and `MaxCut.exists_const_tendsto_maxNormalizedCutObj_ge` (`G(n, 1/2)` normalized Max-Cut
   relaxation lower bound `2 - C₀ n^(-1/5)` with probability tending to `1`).

## Main declarations

* `MaxCut.isAsymptoticWignerMatrix_wignerSignMatrixC`,
  `MaxCut.hasUniformMoments_wignerSignMatrixC`: asymptotic Wigner and uniform moment properties of
  the complexified centered Wigner sign matrix.
* `MaxCut.norm_semicircleStieltjes_sub_le_invMoment`: tight semicircle Stieltjes Lipschitz bound
  for `2 + 3 * d / 4 ≤ v.re, w.re`.
* `MaxCut.contourOffset`, `MaxCut.contourEtaMin`, `MaxCut.contourMinAngle`,
  `MaxCut.contourGridAngle`, `MaxCut.contourGrid`: deterministic contour net on
  `sphere (2 + d) (d / 4)`.
* `MaxCut.exists_const_N0_wignerSignMatrixC_contour_bound`,
  `MaxCut.exists_const_N0_wignerSignMatrixC_inv_pow_diag_bound`: simultaneous contour local law
  and diagonal resolvent power estimates.
* `MaxCut.exists_const_spectralCompetitor_lower_bound`,
  `MaxCut.exists_const_tendsto_maxNormalizedCutObj_ge`: probabilistic lower bound for the
  normalized Max-Cut objective on `Matrix.elliptope n`.

## Source correspondence

Corresponds to `kneser.tex`, Section `\label{sec:open}`,
equation `\label{eq:fullbound}` (lines 404–406) and Step 3 (lines 491–548):
* `MaxCut.isAsymptoticWignerMatrix_wignerSignMatrixC`,
  `MaxCut.hasUniformMoments_wignerSignMatrixC`: verification of the generalized Wigner and uniform
  moment hypotheses (lines 500–501).
* `MaxCut.contourGrid`, `MaxCut.exists_const_N0_wignerSignMatrixC_contour_bound`,
  `MaxCut.exists_const_N0_wignerSignMatrixC_inv_pow_diag_bound`: contour net, interpolation to the
  real endpoints, and Cauchy estimates for `j = 3, 4` (lines 502–522).
* `MaxCut.exists_const_spectralCompetitor_lower_bound`,
  `MaxCut.exists_const_tendsto_maxNormalizedCutObj_ge`: equation `\eqref{eq:fullbound}`
  (lines 404–406 and 523–548).

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Wigner & Uniform Moment Instances for `wignerSignMatrixC` -/

section WignerAndMoments

private lemma norm_wignerSignMatrixC_apply_ne {n : ℕ} (hn : 1 ≤ n) (ω : GnpSample n)
    {i j : Fin n} (hij : i ≠ j) :
    ‖wignerSignMatrixC n ω i j‖ = (Real.sqrt n)⁻¹ := by
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [wignerSignMatrixC_apply, wignerSignMatrix_apply_ne ω hij, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_boolSign, abs_of_pos hsqrt, one_div]

private lemma norm_wignerSignMatrixC_apply_le {n : ℕ} (hn : 1 ≤ n) (ω : GnpSample n)
    (i j : Fin n) :
    ‖((Real.sqrt n : ℝ) : ℂ) * wignerSignMatrixC n ω i j‖ ≤ 1 := by
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt]
  by_cases hij : i = j
  · subst hij; simp [wignerSignMatrixC_apply, wignerSignMatrix_apply_self]
  · rw [norm_wignerSignMatrixC_apply_ne hn ω hij, mul_inv_cancel₀ hsqrt.ne']

private lemma integral_wignerSignMatrixC_apply {n : ℕ} (i j : Fin n) :
    ∫ ω, wignerSignMatrixC n ω i j ∂(gnpMeasure n) = 0 := by
  by_cases hij : i = j
  · subst hij; simp [wignerSignMatrixC_apply, wignerSignMatrix_apply_self]
  · simp_rw [wignerSignMatrixC_apply, wignerSignMatrix_apply_ne _ hij]
    rw [integral_complex_ofReal, integral_div]
    have hlaw : HasLaw (fun ω : GnpSample n ↦ ω (ordPair hij)) bernoulliHalf (gnpMeasure n) := by
      rw [gnpMeasure_eq_pi_bernoulliHalf]
      exact (measurePreserving_eval (fun _ : PairIdx n ↦ bernoulliHalf) (ordPair hij)).hasLaw
    have hint : ∫ ω : GnpSample n, boolSign (ω (ordPair hij)) ∂(gnpMeasure n) = 0 := by
      have hcomp := hlaw.integral_comp (f := boolSign) measurable_boolSign.aestronglyMeasurable
      simpa [Function.comp_def, integral_boolSign_bernoulliHalf] using hcomp
    rw [hint, zero_div, Complex.ofReal_zero]

private lemma integral_norm_sq_wignerSignMatrixC_apply {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    ∫ ω, ‖wignerSignMatrixC n ω i j‖ ^ 2 ∂(gnpMeasure n) = if i = j then 0 else (n : ℝ)⁻¹ := by
  by_cases hij : i = j
  · subst hij; simp [wignerSignMatrixC_apply, wignerSignMatrix_apply_self]
  · simp_rw [norm_wignerSignMatrixC_apply_ne hn _ hij, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), integral_const, smul_eq_mul, probReal_univ, one_mul,
      ite_eq_right hij]

private lemma iIndepFun_wignerSignMatrixC (n : ℕ) :
    iIndepFun
      (fun p : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ fun ω ↦ wignerSignMatrixC n ω p.1.1 p.1.2)
      (gnpMeasure n) := by
  let Y : PairIdx n → GnpSample n → ℂ :=
    fun q ω ↦ ((boolSign (ω q) / Real.sqrt n : ℝ) : ℂ)
  have hpi : iIndepFun (fun q : PairIdx n ↦ fun ω : GnpSample n ↦ ω q) (gnpMeasure n) := by
    rw [gnpMeasure_eq_pi_bernoulliHalf]
    exact iIndepFun_pi (X := fun _ ↦ (id : Bool → Bool)) fun _ ↦ aemeasurable_id
  have hY : iIndepFun Y (gnpMeasure n) :=
    hpi.comp (fun _ (b : Bool) ↦ ((boolSign b / Real.sqrt n : ℝ) : ℂ))
      (fun _ ↦ Complex.measurable_ofReal.comp (measurable_boolSign.div_const _))
  let X : {ij : Fin n × Fin n // ij.1 ≤ ij.2} → GnpSample n → ℂ :=
    fun p ω ↦ wignerSignMatrixC n ω p.1.1 p.1.2
  change iIndepFun X (gnpMeasure n)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hzero : ∃ p ∈ S, p.1.1 = p.1.2 ∧ (0 : ℂ) ∉ sets p
  · rcases hzero with ⟨p₀, hp₀, heq, hnot⟩
    have hempty : X p₀ ⁻¹' sets p₀ = ∅ := by
      ext ω
      simp only [X, mem_preimage, mem_empty_iff_false, iff_false, wignerSignMatrixC_apply, heq,
        wignerSignMatrix_apply_self, Complex.ofReal_zero]
      exact hnot
    have hinter : (⋂ p ∈ S, X p ⁻¹' sets p) = ∅ :=
      eq_empty_of_subset_empty ((biInter_subset_of_mem hp₀).trans hempty.subset)
    rw [hinter, measure_empty, Finset.prod_eq_zero hp₀ (by rw [hempty, measure_empty])]
  · push Not at hzero
    let toSub : PairIdx n → {ij : Fin n × Fin n // ij.1 ≤ ij.2} := fun q ↦ ⟨q.1, q.2.le⟩
    have htoSub_inj : Function.Injective toSub := by
      intro q₁ q₂ h
      exact Subtype.ext (congrArg (fun x : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ x.1) h)
    let S_off : Finset (PairIdx n) := Finset.univ.filter fun q ↦ toSub q ∈ S
    let sets' : PairIdx n → Set ℂ := fun q ↦ sets (toSub q)
    have hsets' : ∀ q, q ∈ S_off → MeasurableSet (sets' q) := fun q hq ↦
      hsets (toSub q) (Finset.mem_filter.mp hq).2
    have hX_diag : ∀ p : {ij : Fin n × Fin n // ij.1 ≤ ij.2},
        p.1.1 = p.1.2 → ∀ ω, X p ω = 0 := fun p heq ω ↦ by
      simp [X, wignerSignMatrixC_apply, heq]
    have hX_off : ∀ q : PairIdx n, ∀ ω, X (toSub q) ω = Y q ω := fun q ω ↦ by
      simp [X, Y, toSub, wignerSignMatrixC_apply, wignerSignMatrix_apply_ne _ q.2.ne]
    have hinter : (⋂ p ∈ S, X p ⁻¹' sets p) = ⋂ q ∈ S_off, Y q ⁻¹' sets' q := by
      ext ω
      simp only [mem_iInter, mem_preimage, S_off, Finset.mem_filter, Finset.mem_univ, true_and,
        sets']
      refine ⟨fun h q hq ↦ by rw [← hX_off q ω]; exact h (toSub q) hq, fun h p hp ↦ ?_⟩
      rcases eq_or_lt_of_le p.2 with heq | hlt
      · rw [hX_diag p heq ω]; exact hzero p hp heq
      · let q : PairIdx n := ⟨p.1, hlt⟩
        have hqp : toSub q = p := Subtype.ext rfl
        rw [← hqp, hX_off q ω]; exact h q (by simpa [hqp] using hp)
    have hprod_diag :
        ∏ p ∈ S.filter (fun p ↦ p.1.1 = p.1.2), (gnpMeasure n) (X p ⁻¹' sets p) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have huniv : X p ⁻¹' sets p = Set.univ := by
        ext ω; simp only [mem_preimage, mem_univ, iff_true]
        rw [hX_diag p hp.2 ω]; exact hzero p hp.1 hp.2
      rw [huniv, measure_univ]
    have hprod_off :
        ∏ p ∈ S.filter (fun p ↦ ¬ p.1.1 = p.1.2), (gnpMeasure n) (X p ⁻¹' sets p) =
          ∏ q ∈ S_off, (gnpMeasure n) (Y q ⁻¹' sets' q) := by
      refine (Finset.prod_bij (fun q _ ↦ toSub q) ?_ ?_ ?_ ?_).symm
      · exact fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, q.2.ne⟩
      · exact fun _ _ _ _ h ↦ htoSub_inj h
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨⟨p.1, lt_of_le_of_ne p.2 hp.2⟩, ?_, Subtype.ext rfl⟩
        simp [S_off, toSub, hp.1]
      · intro q _
        have heq_set : X (toSub q) ⁻¹' sets (toSub q) = Y q ⁻¹' sets' q := by
          ext ω; simp [sets', hX_off q ω]
        rw [heq_set]
    rw [hinter, ← Finset.prod_filter_mul_prod_filter_not S (fun p ↦ p.1.1 = p.1.2),
      hprod_diag, one_mul, hprod_off]
    exact hY.measure_inter_preimage_eq_mul S_off hsets'

/-- For every `1 ≤ n`, the complexified centered Erdős–Rényi Wigner matrix `wignerSignMatrixC n`
under `gnpMeasure n` is an asymptotic generalized Wigner matrix with parameters `(1, 1, 1)`. -/
theorem isAsymptoticWignerMatrix_wignerSignMatrixC (n : ℕ) (hn : 1 ≤ n) :
    IsAsymptoticWignerMatrix (wignerSignMatrixC n) (gnpMeasure n) 1 1 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmeas : ∀ i j : Fin n, Measurable fun ω ↦ wignerSignMatrixC n ω i j := fun i j ↦ by
    simp only [wignerSignMatrixC_apply]
    exact Complex.measurable_ofReal.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_wignerSignMatrix n)))
  refine (isAsymptoticWignerMatrix_def _ _ _ _ _).mpr
    ⟨zero_lt_one, le_rfl, zero_le_one, wignerSignMatrixC_isHermitian n, hmeas,
      iIndepFun_wignerSignMatrixC n, fun i j ↦ ?_,
      fun i j ↦ integral_wignerSignMatrixC_apply i j, fun i ↦ ?_, fun i j hij ↦ ?_,
      fun i j ↦ ?_⟩
  · refine MemLp.of_bound (hmeas i j).aestronglyMeasurable ((Real.sqrt n)⁻¹)
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp [wignerSignMatrixC_apply, wignerSignMatrix_apply_self]
    · exact (norm_wignerSignMatrixC_apply_ne hn ω hij).le
  · simp_rw [integral_norm_sq_wignerSignMatrixC_apply hn i _,
      show ∀ j : Fin n, (if i = j then (0 : ℝ) else (n : ℝ)⁻¹) =
        (n : ℝ)⁻¹ - (if i = j then (n : ℝ)⁻¹ else 0) from fun _ ↦ by split_ifs <;> ring,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), mul_inv_cancel₀ hn_pos.ne']
    rw [show (1 : ℝ) - (n : ℝ)⁻¹ - 1 = -(n : ℝ)⁻¹ by ring, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le), one_div]
  · rw [integral_norm_sq_wignerSignMatrixC_apply hn i j, ite_eq_right hij, one_div]
  · rw [integral_norm_sq_wignerSignMatrixC_apply hn i j, one_div]
    split_ifs
    · exact inv_nonneg.mpr hn_pos.le
    · exact le_rfl

/-- The complexified centered Erdős–Rényi Wigner ensemble `wignerSignMatrixC` under `gnpMeasure`
has uniform finite moments of all orders `p ≥ 1`, bounded by `1`. -/
theorem hasUniformMoments_wignerSignMatrixC :
    HasUniformMoments wignerSignMatrixC gnpMeasure (fun _ ↦ 1) := by
  rw [hasUniformMoments_def]
  intro p _
  refine ⟨zero_lt_one, fun n hn i j ↦ ?_⟩
  have hmeas : Measurable fun ω : GnpSample n ↦
      ((Real.sqrt n : ℝ) : ℂ) * wignerSignMatrixC n ω i j := by
    simp only [wignerSignMatrixC_apply]
    exact (Complex.measurable_ofReal.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_wignerSignMatrix n)))).const_mul _
  refine ⟨MemLp.of_bound hmeas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ norm_wignerSignMatrixC_apply_le hn ω i j), ?_⟩
  have hle : (∫ ω, ‖((Real.sqrt n : ℝ) : ℂ) * wignerSignMatrixC n ω i j‖ ^ p ∂(gnpMeasure n)) ≤
      ∫ _ : GnpSample n, (1 : ℝ) ∂(gnpMeasure n) :=
    integral_mono_of_nonneg (ae_of_all _ fun ω ↦ pow_nonneg (norm_nonneg _) p)
      (integrable_const 1)
      (ae_of_all _ fun ω ↦ pow_le_one₀ (norm_nonneg _) (norm_wignerSignMatrixC_apply_le hn ω i j))
  simpa using hle

end WignerAndMoments

/-! ### 2. Tight Stieltjes Vertical/Local Lipschitz Bound -/

section TightStieltjesLipschitz

private lemma integrable_sub_inv_semicircleReal {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : 2 + r ≤ z.re) :
    Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) (TauCeti.Probability.semicircleReal 0 1) := by
  refine Integrable.mono' (integrable_const r⁻¹) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx
  simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one, mem_Icc] at hx
  have hre : r ≤ (z - (x : ℂ)).re := by simp only [sub_re, ofReal_re]; linarith [hx.2]
  rw [norm_inv]
  exact inv_anti₀ hr (hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))

/-- Tight semicircle Stieltjes Lipschitz estimate on `{z : ℂ | 2 + 3 * d / 4 ≤ z.re}` (`0 < d`):
`‖semicircleStieltjes v - semicircleStieltjes w‖ ≤ ‖v - w‖ * semicircleInvMoment 2 (3 * d / 4)`. -/
theorem norm_semicircleStieltjes_sub_le_invMoment {d : ℝ} (hd : 0 < d) {v w : ℂ}
    (hv : 2 + 3 * d / 4 ≤ v.re) (hw : 2 + 3 * d / 4 ≤ w.re) :
    ‖semicircleStieltjes v - semicircleStieltjes w‖ ≤
      ‖v - w‖ * semicircleInvMoment 2 (3 * d / 4) := by
  have hr : 0 < 3 * d / 4 := by positivity
  have hiv := integrable_sub_inv_semicircleReal hr hv
  have hiw := integrable_sub_inv_semicircleReal hr hw
  rw [semicircleStieltjes_eq_integral v, semicircleStieltjes_eq_integral w, ← integral_sub hiv hiw]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_rhs : Integrable (fun x : ℝ ↦ ‖v - w‖ * ((2 + 3 * d / 4) - x) ^ (-((2 : ℕ) : ℤ)))
      (TauCeti.Probability.semicircleReal 0 1) :=
    (integrable_sub_zpow_semicircleReal (-((2 : ℕ) : ℤ)) hr).const_mul ‖v - w‖
  have hae : ∀ᵐ x : ℝ ∂(TauCeti.Probability.semicircleReal 0 1),
      ‖(v - (x : ℂ))⁻¹ - (w - (x : ℂ))⁻¹‖ ≤
        ‖v - w‖ * ((2 + 3 * d / 4) - x) ^ (-((2 : ℕ) : ℤ)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx
    simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one, mem_Icc] at hx
    have hgap : 0 < 2 + 3 * d / 4 - x := by linarith [hx.2]
    have hv_norm : 2 + 3 * d / 4 - x ≤ ‖v - (x : ℂ)‖ :=
      (by simp only [sub_re, ofReal_re]; linarith : 2 + 3 * d / 4 - x ≤ (v - (x : ℂ)).re).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hw_norm : 2 + 3 * d / 4 - x ≤ ‖w - (x : ℂ)‖ :=
      (by simp only [sub_re, ofReal_re]; linarith : 2 + 3 * d / 4 - x ≤ (w - (x : ℂ)).re).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hvn : v - (x : ℂ) ≠ 0 := norm_pos_iff.mp (hgap.trans_le hv_norm)
    have hwn : w - (x : ℂ) ≠ 0 := norm_pos_iff.mp (hgap.trans_le hw_norm)
    have hid : (v - (x : ℂ))⁻¹ - (w - (x : ℂ))⁻¹ =
        (w - v) * ((v - (x : ℂ))⁻¹ * (w - (x : ℂ))⁻¹) := by field_simp; ring
    rw [hid, norm_mul, norm_mul, norm_inv, norm_inv, norm_sub_rev]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [zpow_neg, zpow_natCast, sq, mul_inv]
    exact mul_le_mul (inv_anti₀ hgap hv_norm) (inv_anti₀ hgap hw_norm)
      (by positivity) (by positivity)
  have hmono := integral_mono_ae (hiv.sub hiw).norm hint_rhs hae
  rw [integral_const_mul] at hmono
  simpa only [semicircleInvMoment_def, Pi.sub_apply] using hmono

end TightStieltjesLipschitz

/-! ### 3. Deterministic Contour Net & Simultaneous Diagonal Resolvent Bound -/

section ContourNetAndResolvent

/-- Spectral contour shift parameter `d n = n ^ (-1 / 5)`. -/
def contourOffset (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 5)

/-- Definitional equation for `MaxCut.contourOffset`. -/
theorem contourOffset_def (n : ℕ) :
    contourOffset n = (n : ℝ) ^ (-(1 : ℝ) / 5) :=
  rfl

/-- Lower imaginary cutoff `ηMin n = n ^ (-11 / 20)` for the contour net. -/
def contourEtaMin (n : ℕ) : ℝ := (n : ℝ) ^ (-(11 : ℝ) / 20)

/-- Definitional equation for `MaxCut.contourEtaMin`. -/
theorem contourEtaMin_def (n : ℕ) :
    contourEtaMin n = (n : ℝ) ^ (-(11 : ℝ) / 20) :=
  rfl

/-- Minimum polar angle `θMin n = 8 * ηMin n / d n` for the upper-semicircle contour net. -/
def contourMinAngle (n : ℕ) : ℝ := 8 * contourEtaMin n / contourOffset n

/-- Definitional equation for `MaxCut.contourMinAngle`. -/
theorem contourMinAngle_def (n : ℕ) :
    contourMinAngle n = 8 * contourEtaMin n / contourOffset n :=
  rfl

/-- Polar angle of the `k`-th contour grid point on `[θMin n, π - θMin n]`. -/
def contourGridAngle (n : ℕ) (k : Fin (4 * n ^ 3 + 1)) : ℝ :=
  contourMinAngle n +
    (k.val : ℝ) / (4 * (n : ℝ) ^ 3) * (Real.pi - 2 * contourMinAngle n)

/-- Definitional equation for `MaxCut.contourGridAngle`. -/
theorem contourGridAngle_def (n : ℕ) (k : Fin (4 * n ^ 3 + 1)) :
    contourGridAngle n k =
      contourMinAngle n +
        (k.val : ℝ) / (4 * (n : ℝ) ^ 3) * (Real.pi - 2 * contourMinAngle n) :=
  rfl

/-- Deterministic angular net point
`wGrid n k = (2 + d n) + (d n / 4) * exp (I * θ_k)` on `sphere (2 + d n) (d n / 4)`. -/
def contourGrid (n : ℕ) (k : Fin (4 * n ^ 3 + 1)) : ℂ :=
  ((2 + contourOffset n : ℝ) : ℂ) +
    ((contourOffset n / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (contourGridAngle n k : ℂ))

/-- Definitional equation for `MaxCut.contourGrid`. -/
theorem contourGrid_def (n : ℕ) (k : Fin (4 * n ^ 3 + 1)) :
    contourGrid n k =
      ((2 + contourOffset n : ℝ) : ℂ) +
        ((contourOffset n / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (contourGridAngle n k : ℂ)) :=
  rfl

private lemma contourOffset_pos {n : ℕ} (hn : 1 ≤ n) : 0 < contourOffset n := by
  rw [contourOffset_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

private lemma contourOffset_le_one {n : ℕ} (hn : 1 ≤ n) : contourOffset n ≤ 1 := by
  rw [contourOffset_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (by norm_num)

private lemma contourEtaMin_pos {n : ℕ} (hn : 1 ≤ n) : 0 < contourEtaMin n := by
  rw [contourEtaMin_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

private lemma exists_N_geom :
    ∃ N_geom : ℕ, 1 ≤ N_geom ∧ ∀ n, N_geom ≤ n → contourMinAngle n ≤ 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_mul_rpow_neg_le
    (C := 16) (a := (7 : ℝ) / 20) (b := 1) (by positivity) zero_lt_one
  refine ⟨max 1 N, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hmin_eq : contourMinAngle n = 8 * (n : ℝ) ^ (-((7 : ℝ) / 20)) := by
    rw [contourMinAngle_def, contourEtaMin_def, contourOffset_def, mul_div_assoc,
      ← Real.rpow_sub hn_pos]
    congr 2; norm_num
  rw [hmin_eq]
  linarith [hN n ((le_max_right _ _).trans hn)]

/-- Every grid point `MaxCut.contourGrid n k` (`1 ≤ n`) lies on the contour circle
`Metric.sphere (2 + contourOffset n : ℂ) (contourOffset n / 4)`. -/
theorem contourGrid_mem_sphere {n : ℕ} (hn : 1 ≤ n) (k : Fin (4 * n ^ 3 + 1)) :
    contourGrid n k ∈ Metric.sphere ((2 + contourOffset n : ℝ) : ℂ) (contourOffset n / 4) := by
  rw [Metric.mem_sphere, dist_eq_norm, contourGrid_def, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by have := contourOffset_pos hn; positivity),
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_exp_I_mul_sub_exp_I_mul_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  have h1 : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := fun x ↦ by
    have hexp : Complex.exp (Complex.I * (x : ℂ)) =
        ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 ≤ |x| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hexp]
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, one_re, sub_im, add_im, mul_im, zero_add, one_im, add_zero, sub_self]
      have hcos_sub : (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x =
          2 - 2 * Real.cos x := by
        linarith [Real.cos_sq_add_sin_sq x,
          show (Real.cos x - 1) * (Real.cos x - 1) = Real.cos x ^ 2 - 2 * Real.cos x + 1 by ring,
          show Real.sin x * Real.sin x = Real.sin x ^ 2 by ring]
      have hhalf : 2 - 2 * Real.cos x = 4 * Real.sin (x / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (x / 2)
        have h3 := Real.cos_sq_add_sin_sq (x / 2)
        rw [show 2 * (x / 2) = x by ring] at h2
        linarith
      rw [hcos_sub, hhalf, sq_abs]
      calc 4 * Real.sin (x / 2) ^ 2 ≤ 4 * (x / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (by norm_num)
        _ = x ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) hsq
  have hfac : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (Complex.I * (θ₂ : ℂ)) *
        (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, mul_comm Complex.I (θ₂ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact h1 (θ₁ - θ₂)

/-- When `contourMinAngle n ≤ 1 / 2` (`1 ≤ n`), every grid point `contourGrid n k` has
imaginary part at least `contourEtaMin n`. -/
theorem contourEtaMin_le_contourGrid_im {n : ℕ} (hn : 1 ≤ n)
    (hmin : contourMinAngle n ≤ 1 / 2) (k : Fin (4 * n ^ 3 + 1)) :
    contourEtaMin n ≤ (contourGrid n k).im := by
  have hd_pos : 0 < contourOffset n := contourOffset_pos hn
  have hmin_nn : 0 ≤ contourMinAngle n := by
    rw [contourMinAngle_def]
    exact div_nonneg (mul_nonneg (by norm_num) (contourEtaMin_pos hn).le) hd_pos.le
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hspan_nn : 0 ≤ Real.pi - 2 * contourMinAngle n := by linarith
  have hk_le : (k.val : ℝ) / (4 * (n : ℝ) ^ 3) ≤ 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine (div_le_one (by positivity)).mpr ?_
    exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hk_nn : 0 ≤ (k.val : ℝ) / (4 * (n : ℝ) ^ 3) := by positivity
  have hθ_lo : contourMinAngle n ≤ contourGridAngle n k := by
    rw [contourGridAngle_def]; linarith [mul_nonneg hk_nn hspan_nn]
  have hθ_hi : contourGridAngle n k ≤ Real.pi - contourMinAngle n := by
    rw [contourGridAngle_def]; nlinarith
  have hsin_ge : (1 / 2 : ℝ) * contourMinAngle n ≤ Real.sin (contourGridAngle n k) := by
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ zero_lt_two Real.pi_pos]; linarith
    rcases le_or_gt (contourGridAngle n k) (Real.pi / 2) with hhalf | hhalf
    · have hjord := Real.mul_le_sin (hmin_nn.trans hθ_lo) hhalf
      nlinarith
    · have hle_half : Real.pi - contourGridAngle n k ≤ Real.pi / 2 := by linarith
      have hjord := Real.mul_le_sin (by linarith) hle_half
      rw [Real.sin_pi_sub] at hjord
      nlinarith
  have him_eq : (contourGrid n k).im =
      (contourOffset n / 4) * Real.sin (contourGridAngle n k) := by
    rw [contourGrid_def]
    simp [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [him_eq]
  calc contourEtaMin n = (contourOffset n / 4) * ((1 / 2 : ℝ) * contourMinAngle n) := by
        rw [contourMinAngle_def]; field_simp [hd_pos.ne']; ring
    _ ≤ (contourOffset n / 4) * Real.sin (contourGridAngle n k) :=
        mul_le_mul_of_nonneg_left hsin_ge (by positivity)

/-- Deterministic approximation lemma on the upper contour semicircle: for `1 ≤ n` with
`contourMinAngle n ≤ 1 / 2`, every `w ∈ sphere (2 + contourOffset n) (contourOffset n / 4)` with
`0 ≤ w.im` lies either within `n ^ (-3 : ℝ)` of some interior grid point or within
`2 * contourEtaMin n` of an endpoint grid point (`k = 0` or `k = 4 * n ^ 3`). -/
theorem exists_contourGrid_dist_le {n : ℕ} (hn : 1 ≤ n) (hmin : contourMinAngle n ≤ 1 / 2)
    {w : ℂ} (hw_sph : w ∈ Metric.sphere ((2 + contourOffset n : ℝ) : ℂ) (contourOffset n / 4))
    (hw_im : 0 ≤ w.im) :
    ∃ k : Fin (4 * n ^ 3 + 1),
      (‖w - contourGrid n k‖ ≤ (n : ℝ) ^ (-(3 : ℝ)) ∨
        ‖w - contourGrid n k‖ ≤ 2 * contourEtaMin n) := by
  let d : ℝ := contourOffset n
  let R : ℝ := d / 4
  have hd_pos : 0 < d := contourOffset_pos hn
  have hd_le1 : d ≤ 1 := contourOffset_le_one hn
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hnorm_w : ‖w - ((2 + d : ℝ) : ℂ)‖ = R := by
    simpa [Metric.mem_sphere, dist_eq_norm, d, R] using hw_sph
  have hsq_w : (w.re - (2 + d)) ^ 2 + w.im ^ 2 = R ^ 2 := by
    have h1 : Complex.normSq (w - ((2 + d : ℝ) : ℂ)) = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hnorm_w]
    simpa [Complex.normSq_apply, sub_re, sub_im, sq] using h1
  let t : ℝ := (w.re - (2 + d)) / R
  have ht_abs : |t| ≤ 1 := by
    have hre : |w.re - (2 + d)| ≤ R := by
      have h := Complex.abs_re_le_norm (w - ((2 + d : ℝ) : ℂ))
      rwa [hnorm_w, sub_re, Complex.ofReal_re] at h
    rw [show t = (w.re - (2 + d)) / R from rfl, abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
    exact hre
  let θ : ℝ := Real.arccos t
  have hcos : Real.cos θ = t := Real.cos_arccos (abs_le.mp ht_abs).1 (abs_le.mp ht_abs).2
  have hsin : Real.sin θ = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
  have hre_eq : w.re = (2 + d) + R * Real.cos θ := by
    rw [hcos]; dsimp [t]; field_simp [hR_pos.ne']; ring
  have him_eq : w.im = R * Real.sin θ := by
    rw [hsin]
    have h1t : 0 ≤ 1 - t ^ 2 := by
      have : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).mpr ht_abs; linarith
    have hsq_eq : w.im ^ 2 = (R * Real.sqrt (1 - t ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1t]; dsimp [t]
      have : R ^ 2 * (1 - ((w.re - (2 + d)) / R) ^ 2) = R ^ 2 - (w.re - (2 + d)) ^ 2 := by
        field_simp [hR_pos.ne']
      linarith
    have hr_nn : 0 ≤ R * Real.sqrt (1 - t ^ 2) := by positivity
    nlinarith [sq_nonneg (w.im - R * Real.sqrt (1 - t ^ 2))]
  have hw_eq : w = ((2 + d : ℝ) : ℂ) + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    apply Complex.ext
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        zero_mul, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simpa using hre_eq
    · simp only [add_im, ofReal_im, add_zero, mul_im, ofReal_re, zero_mul, zero_add,
        mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simpa using him_eq
  have hdist_angle : ∀ k : Fin (4 * n ^ 3 + 1),
      ‖w - contourGrid n k‖ ≤ R * |θ - contourGridAngle n k| := fun k ↦ by
    rw [hw_eq, contourGrid_def]
    have hfac : ((2 + d : ℝ) : ℂ) + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
        (((2 + contourOffset n : ℝ) : ℂ) +
          ((contourOffset n / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (contourGridAngle n k : ℂ))) =
        (R : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) -
          Complex.exp (Complex.I * (contourGridAngle n k : ℂ))) := by
      dsimp [R, d]; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_exp_I_mul_sub_exp_I_mul_le θ (contourGridAngle n k))
      hR_pos.le
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg t
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi t
  have hR_min : R * contourMinAngle n = 2 * contourEtaMin n := by
    dsimp [R, d]
    rw [contourMinAngle_def]
    have hd_ne : contourOffset n ≠ 0 := hd_pos.ne'
    field_simp [hd_ne]
    ring
  by_cases hlo : θ < contourMinAngle n
  · refine ⟨⟨0, Nat.zero_lt_succ _⟩, Or.inr ?_⟩
    have hθ0 : contourGridAngle n ⟨0, Nat.zero_lt_succ _⟩ = contourMinAngle n := by
      simp [contourGridAngle_def]
    have habs : |θ - contourGridAngle n ⟨0, Nat.zero_lt_succ _⟩| ≤ contourMinAngle n := by
      rw [hθ0, abs_of_neg (sub_neg.mpr hlo)]; linarith
    exact (hdist_angle _).trans ((mul_le_mul_of_nonneg_left habs hR_pos.le).trans_eq hR_min)
  · push Not at hlo
    by_cases hhi : Real.pi - contourMinAngle n < θ
    · refine ⟨⟨4 * n ^ 3, Nat.lt_succ_self _⟩, Or.inr ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hθL : contourGridAngle n ⟨4 * n ^ 3, Nat.lt_succ_self _⟩ =
          Real.pi - contourMinAngle n := by
        rw [contourGridAngle_def]
        have hdiv : ((4 * n ^ 3 : ℕ) : ℝ) / (4 * (n : ℝ) ^ 3) = 1 := by
          push_cast; field_simp [hn_pos.ne']
        rw [hdiv, one_mul]; ring
      have habs : |θ - contourGridAngle n ⟨4 * n ^ 3, Nat.lt_succ_self _⟩| ≤
          contourMinAngle n := by
        rw [hθL, abs_of_pos (sub_pos.mpr hhi)]; linarith
      exact (hdist_angle _).trans ((mul_le_mul_of_nonneg_left habs hR_pos.le).trans_eq hR_min)
    · push Not at hhi
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmin_nn : 0 ≤ contourMinAngle n := by
        rw [contourMinAngle_def]
        exact div_nonneg (mul_nonneg (by norm_num) (contourEtaMin_pos hn).le) hd_pos.le
      let span : ℝ := Real.pi - 2 * contourMinAngle n
      have hspan_pos : 0 < span := by dsimp [span]; linarith
      let Δ : ℝ := span / (4 * (n : ℝ) ^ 3)
      have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
      let k_nat : ℕ := Nat.floor ((θ - contourMinAngle n) / Δ)
      have hk_le : k_nat ≤ 4 * n ^ 3 := by
        refine Nat.floor_le_of_le ?_
        have h1 : θ - contourMinAngle n ≤ span := by dsimp [span]; linarith
        dsimp [Δ]; rw [div_div_eq_mul_div, div_le_iff₀ hspan_pos]; push_cast
        nlinarith [show (0 : ℝ) ≤ 4 * (n : ℝ) ^ 3 by positivity]
      let k : Fin (4 * n ^ 3 + 1) := ⟨k_nat, Nat.lt_succ_of_le hk_le⟩
      refine ⟨k, Or.inl ?_⟩
      have hθk_eq : contourGridAngle n k = contourMinAngle n + (k_nat : ℝ) * Δ := by
        rw [contourGridAngle_def]; dsimp [k, Δ, span]; ring
      have hdiff_nn : 0 ≤ θ - contourGridAngle n k := by
        rw [hθk_eq]
        linarith [(le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hlo)
          hΔ_pos.le))]
      have hdiff_lt : θ - contourGridAngle n k ≤ Δ := by
        rw [hθk_eq]
        linarith [(div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one ((θ - contourMinAngle n) / Δ))]
      have hΔ_le : Δ ≤ Real.pi / (4 * (n : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right (by dsimp [span]; linarith) (by positivity)
      have habs_le : |θ - contourGridAngle n k| ≤ Real.pi / (4 * (n : ℝ) ^ 3) := by
        rw [abs_of_nonneg hdiff_nn]; exact hdiff_lt.trans hΔ_le
      refine (hdist_angle k).trans ?_
      calc R * |θ - contourGridAngle n k|
          ≤ (1 / 4 : ℝ) * (4 / (4 * (n : ℝ) ^ 3)) :=
            mul_le_mul (by dsimp [R]; linarith)
              (habs_le.trans (div_le_div_of_nonneg_right hpi_lt.le (by positivity)))
              (abs_nonneg _) (by norm_num)
        _ ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
            rw [show (1 / 4 : ℝ) * (4 / (4 * (n : ℝ) ^ 3)) = (1 / 4 : ℝ) * ((n : ℝ) ^ 3)⁻¹ by
                ring,
              ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_neg hn_pos.le]
            push_cast
            nlinarith [Real.rpow_pos_of_pos hn_pos (-(3 : ℝ))]

private lemma contourGrid_re_im_bounds {n : ℕ} (hn : 1 ≤ n) (k : Fin (4 * n ^ 3 + 1)) :
    2 + 3 * contourOffset n / 4 ≤ (contourGrid n k).re ∧
      (contourGrid n k).re ≤ 2 + 5 * contourOffset n / 4 ∧
      (contourGrid n k).im ≤ contourOffset n / 4 := by
  have hsph : ‖contourGrid n k - ((2 + contourOffset n : ℝ) : ℂ)‖ = contourOffset n / 4 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using contourGrid_mem_sphere hn k
  have hre_abs : |(contourGrid n k).re - (2 + contourOffset n)| ≤ contourOffset n / 4 := by
    have h := Complex.abs_re_le_norm (contourGrid n k - ((2 + contourOffset n : ℝ) : ℂ))
    rwa [hsph, sub_re, Complex.ofReal_re] at h
  have him_abs : |(contourGrid n k).im| ≤ contourOffset n / 4 := by
    have h := Complex.abs_im_le_norm (contourGrid n k - ((2 + contourOffset n : ℝ) : ℂ))
    rwa [hsph, sub_im, Complex.ofReal_im, sub_zero] at h
  exact ⟨by linarith [(abs_le.mp hre_abs).1], by linarith [(abs_le.mp hre_abs).2],
    (le_abs_self _).trans him_abs⟩

private lemma contourGrid_mem_localLawDomain {n : ℕ} (hn : 1 ≤ n)
    (hmin : contourMinAngle n ≤ 1 / 2) (k : Fin (4 * n ^ 3 + 1)) :
    contourGrid n k ∈ localLawDomain n (1 / 10) 10 10 := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hd_pos : 0 < contourOffset n := contourOffset_pos hn
  have hd_le1 : contourOffset n ≤ 1 := contourOffset_le_one hn
  obtain ⟨hre_lo, hre_hi, him_hi⟩ := contourGrid_re_im_bounds hn k
  have him_ge : (n : ℝ) ^ (-(1 : ℝ) + 1 / 10) ≤ (contourGrid n k).im :=
    (by rw [contourEtaMin_def]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num) :
      (n : ℝ) ^ (-(1 : ℝ) + 1 / 10) ≤ contourEtaMin n).trans
      (contourEtaMin_le_contourGrid_im hn hmin k)
  rw [mem_localLawDomain_iff]
  exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith, him_ge, by linarith⟩

private lemma localLawControl_contourGrid_le {n : ℕ} (hn : 1 ≤ n)
    (hmin : contourMinAngle n ≤ 1 / 2) (k : Fin (4 * n ^ 3 + 1)) :
    localLawControl n (contourGrid n k) ≤ 4 * (n : ℝ) ^ (-(9 : ℝ) / 20) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : 0 < contourOffset n := contourOffset_pos hn
  have hd_le1 : contourOffset n ≤ 1 := contourOffset_le_one hn
  have him_ge : contourEtaMin n ≤ (contourGrid n k).im :=
    contourEtaMin_le_contourGrid_im hn hmin k
  have him_pos : 0 < (contourGrid n k).im := (contourEtaMin_pos hn).trans_le him_ge
  obtain ⟨hre_lo, hre_hi, him_le⟩ := contourGrid_re_im_bounds hn k
  have hE2 : 2 ≤ |(contourGrid n k).re| := by rw [abs_of_nonneg (by linarith)]; linarith
  have him_msc := im_resolventTransform_semicircleReal_exterior_le him_pos hE2
  have hnum_le : |(contourGrid n k).re| + (contourGrid n k).im ≤ 4 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hκ_ge : 3 * contourOffset n / 4 ≤
      |(|(contourGrid n k).re| - 2)| + (contourGrid n k).im := by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hsqrt_3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_κ : (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10) ≤
      Real.sqrt (|(|(contourGrid n k).re| - 2)| + (contourGrid n k).im) := by
    have h1 : Real.sqrt (3 * contourOffset n / 4) =
        (Real.sqrt 3 / 2) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
      rw [contourOffset_def,
        show 3 * (n : ℝ) ^ (-(1 : ℝ) / 5) / 4 = (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 5) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow ((n : ℝ) ^ (-(1 : ℝ) / 5)), ← Real.rpow_mul hn_pos.le]
      congr 2; norm_num
    have h2 : (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10) ≤
        (Real.sqrt 3 / 2) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
      nlinarith [show 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) by positivity]
    exact h2.trans (h1 ▸ Real.sqrt_le_sqrt hκ_ge)
  have hsqrt_pos : 0 < Real.sqrt (|(|(contourGrid n k).re| - 2)| + (contourGrid n k).im) :=
    Real.sqrt_pos.mpr (by linarith [abs_nonneg (|(contourGrid n k).re| - 2)])
  have hdiv_le : (resolventTransform (semicircleReal 0 1) (contourGrid n k)).im /
      ((n : ℝ) * (contourGrid n k).im) ≤ 9 * (n : ℝ) ^ (-(9 : ℝ) / 10) := by
    have h1 : (resolventTransform (semicircleReal 0 1) (contourGrid n k)).im /
        ((n : ℝ) * (contourGrid n k).im) ≤
        4 / ((n : ℝ) * Real.sqrt (|(|(contourGrid n k).re| - 2)| + (contourGrid n k).im)) := by
      rw [div_le_div_iff₀ (mul_pos hn_pos him_pos) (mul_pos hn_pos hsqrt_pos)]
      have h2 := (le_div_iff₀ hsqrt_pos).mp him_msc
      have h3 : (|(contourGrid n k).re| + (contourGrid n k).im) * (contourGrid n k).im ≤
          4 * (contourGrid n k).im := mul_le_mul_of_nonneg_right hnum_le him_pos.le
      nlinarith [mul_pos hn_pos him_pos]
    have h2 : 4 / ((n : ℝ) * Real.sqrt (|(|(contourGrid n k).re| - 2)| + (contourGrid n k).im)) ≤
        4 / ((n : ℝ) * ((3 / 4 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hsqrt_κ hn_pos.le)
    have h3 : 4 / ((n : ℝ) * ((3 / 4 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10))) =
        (16 / 3 : ℝ) * (n : ℝ) ^ (-(9 : ℝ) / 10) := by
      have hden : (n : ℝ) * ((3 / 4 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10)) =
          (3 / 4 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [show (n : ℝ) * ((3 / 4 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10)) =
            (3 / 4 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 10)) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add hn_pos]
        congr 2; norm_num
      rw [hden, div_eq_mul_inv, mul_inv,
        show (-(9 : ℝ) / 10) = -((9 : ℝ) / 10) by ring, Real.rpow_neg hn_pos.le]
      ring
    have h4 : (16 / 3 : ℝ) * (n : ℝ) ^ (-(9 : ℝ) / 10) ≤ 9 * (n : ℝ) ^ (-(9 : ℝ) / 10) := by
      linarith [show 0 ≤ (n : ℝ) ^ (-(9 : ℝ) / 10) by positivity]
    exact h1.trans (h2.trans (h3 ▸ h4))
  have hsqrt_le : Real.sqrt ((resolventTransform (semicircleReal 0 1) (contourGrid n k)).im /
      ((n : ℝ) * (contourGrid n k).im)) ≤ 3 * (n : ℝ) ^ (-(9 : ℝ) / 20) := by
    refine (Real.sqrt_le_sqrt hdiv_le).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_eq_rpow ((n : ℝ) ^ (-(9 : ℝ) / 10)), ← Real.rpow_mul hn_pos.le]
    congr 2; norm_num
  have hinv_le : ((n : ℝ) * (contourGrid n k).im)⁻¹ ≤ (n : ℝ) ^ (-(9 : ℝ) / 20) := by
    calc ((n : ℝ) * (contourGrid n k).im)⁻¹
        ≤ ((n : ℝ) * contourEtaMin n)⁻¹ :=
          inv_anti₀ (mul_pos hn_pos (contourEtaMin_pos hn))
            (mul_le_mul_of_nonneg_left him_ge hn_pos.le)
      _ = (n : ℝ) ^ (-(9 : ℝ) / 20) := by
          rw [contourEtaMin_def]
          conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
          congr 1; norm_num
  rw [localLawControl_def]
  linarith

private lemma matrix_inv_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv A h]
  · have hneg : ¬ IsUnit (-A).det := by
      rw [Matrix.det_neg]; intro hu; exact h (IsUnit.mul_iff.mp hu).2
    rw [Matrix.nonsing_inv_apply_not_isUnit (-A) hneg,
      Matrix.nonsing_inv_apply_not_isUnit A h, neg_zero]

private lemma norm_inv_smul_sub_semicircleStieltjes_eq {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (w : ℂ) (i : Fin n) :
    ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i - semicircleStieltjes w‖ =
      ‖(H - w • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ i i -
        resolventTransform (semicircleReal 0 1) w‖ := by
  have h1 : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ =
      -(H - w • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by
    rw [← neg_sub H (w • 1), matrix_inv_neg]
  rw [h1, Matrix.neg_apply, semicircleStieltjes_def, sub_neg_eq_add,
    show -((H - w • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ i i) +
        resolventTransform (semicircleReal 0 1) w =
      -((H - w • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ i i -
        resolventTransform (semicircleReal 0 1) w) by ring,
    norm_neg]

private lemma eigenvalues₀_map_ofReal {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hWC : (W.map Complex.ofReal).IsHermitian) :
    hWC.eigenvalues₀ = hW.eigenvalues₀ := by
  have hchar : (W.map Complex.ofReal).charpoly = W.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map W Complex.ofRealHom
  have hroots : (W.map Complex.ofReal).charpoly.roots =
      Multiset.map (fun i : Fin n ↦ (hW.eigenvalues i : ℂ)) Finset.univ.val := by
    rw [hchar, hW.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hre : (W.map Complex.ofReal).charpoly.roots.map RCLike.re =
      W.charpoly.roots.map RCLike.re := by
    rw [hroots, hW.roots_charpoly_eq_eigenvalues, Multiset.map_map, Multiset.map_map]
    rfl
  rw [← List.ofFn_inj, ← hWC.sort_roots_charpoly_eq_eigenvalues₀, hre,
    hW.sort_roots_charpoly_eq_eigenvalues₀]

private lemma measureReal_iUnion_fintype_le' {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (s : ι → Set Ω) :
    P.real (⋃ i : ι, s i) ≤ ∑ i : ι, P.real (s i) := by
  simp_rw [measureReal_def]
  rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (s i)]
  exact ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top P (s i)).ne
    (measure_iUnion_fintype_le P s)

private lemma re_ge_of_mem_sphere_two_add {d : ℝ} {w : ℂ}
    (hw : w ∈ Metric.sphere ((2 + d : ℝ) : ℂ) (d / 4)) : 2 + 3 * d / 4 ≤ w.re := by
  rw [Metric.mem_sphere, dist_eq_norm] at hw
  have hre : |w.re - (2 + d)| ≤ d / 4 := by
    have h := Complex.abs_re_le_norm (w - ((2 + d : ℝ) : ℂ))
    rwa [hw, sub_re, Complex.ofReal_re] at h
  linarith [(abs_le.mp hre).1]

private lemma contour_upper_bound_of_good {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (hmin : contourMinAngle n ≤ 1 / 2) (ω : GnpSample n) {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ d ∈ Ioc (0 : ℝ) 1,
      semicircleInvMoment 2 (3 * d / 4) ≤ C₂ * d ^ (-(1 : ℝ) / 2))
    (hEdge_ok : ∀ k, |(wignerSignMatrixC_isHermitian n ω).eigenvalues₀ k| ≤
      2 + contourOffset n / 4)
    (hLaw_ok : ∀ k : Fin (4 * n ^ 3 + 1), ∀ i : Fin n,
      ‖(contourGrid n k • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
        semicircleStieltjes (contourGrid n k)‖ ≤ 4 * (n : ℝ) ^ (-(2 : ℝ) / 5))
    (hDeloc_ok : ∀ i : Fin n,
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
        ‖⟪EuclideanSpace.single i (1 : ℂ),
          (wignerSignMatrixC_isHermitian n ω).eigenvectorBasis k⟫_ℂ‖ ^ 2) * n ≤
        (n : ℝ) ^ ((1 : ℝ) / 20))
    (hks : semicircleKolmogorovDist (wignerSignMatrixC n ω) (wignerSignMatrixC_isHermitian n ω) ≤
      (n : ℝ) ^ (-(19 : ℝ) / 20))
    {w : ℂ} (hw_sph : w ∈ Metric.sphere ((2 + contourOffset n : ℝ) : ℂ) (contourOffset n / 4))
    (hw_im : 0 ≤ w.im) (i : Fin n) :
    ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
      semicircleStieltjes w‖ ≤ (4 * C₂ + 12) * (n : ℝ) ^ (-(2 : ℝ) / 5) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hd_pos : 0 < contourOffset n := contourOffset_pos hn
  have hd_le1 : contourOffset n ≤ 1 := contourOffset_le_one hn
  have hKS_ok :
      4 * (contourOffset n)⁻¹ ^ 2 *
        semicircleKolmogorovDist (wignerSignMatrixC n ω) (wignerSignMatrixC_isHermitian n ω) ≤
      4 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have hd_inv_sq : (contourOffset n)⁻¹ ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [contourOffset_def, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_natCast ((n : ℝ) ^ (-(-(1 : ℝ) / 5))) 2, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    have hpow_le : (n : ℝ) ^ (-(11 : ℝ) / 20) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    calc 4 * (contourOffset n)⁻¹ ^ 2 *
          semicircleKolmogorovDist (wignerSignMatrixC n ω) (wignerSignMatrixC_isHermitian n ω)
        ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 5) * (n : ℝ) ^ (-(19 : ℝ) / 20) := by
          rw [hd_inv_sq]; exact mul_le_mul_of_nonneg_left hks (by positivity)
      _ = 4 * (n : ℝ) ^ (-(11 : ℝ) / 20) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 10) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  have ha2_le : semicircleInvMoment 2 (3 * contourOffset n / 4) ≤
      C₂ * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 := hC₂ (contourOffset n) ⟨hd_pos, hd_le1⟩
    have hrp : (contourOffset n) ^ (-(1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [contourOffset_def, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
    rwa [hrp] at h1
  have ha2_pos : 0 < semicircleInvMoment 2 (3 * contourOffset n / 4) :=
    semicircleInvMoment_pos 2 (by positivity)
  obtain ⟨k, hk⟩ := exists_contourGrid_dist_le hn hmin hw_sph hw_im
  have hdist_le : ‖w - contourGrid n k‖ ≤ 2 * contourEtaMin n := by
    rcases hk with h3 | h2η
    · refine h3.trans ?_
      rw [contourEtaMin_def]
      have h1 : (n : ℝ) ^ (-(3 : ℝ)) ≤ (n : ℝ) ^ (-(11 : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-(11 : ℝ) / 20) by positivity]
    · exact h2η
  have hw_re : 2 + 3 * contourOffset n / 4 ≤ w.re := re_ge_of_mem_sphere_two_add hw_sph
  have hk_re : 2 + 3 * contourOffset n / 4 ≤ (contourGrid n k).re :=
    re_ge_of_mem_sphere_two_add (contourGrid_mem_sphere hn k)
  have hres_diff :
      ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
          (contourGrid n k • (1 : Matrix (Fin n) (Fin n) ℂ) -
            wignerSignMatrixC n ω)⁻¹ i i‖ ≤
        2 * (C₂ + 4) * (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    have h1 := norm_inv_smul_one_sub_diag_sub_le (wignerSignMatrixC_isHermitian n ω)
      hd_pos hEdge_ok hw_re hk_re i
    have hS_nn : 0 ≤ (Finset.univ.sup' Finset.univ_nonempty fun k' : Fin n ↦
        ‖⟪EuclideanSpace.single i (1 : ℂ),
          (wignerSignMatrixC_isHermitian n ω).eigenvectorBasis k'⟫_ℂ‖ ^ 2) * n := by
      refine mul_nonneg ?_ hn_pos.le
      exact (sq_nonneg _).trans (Finset.le_sup' (fun k' : Fin n ↦
        ‖⟪EuclideanSpace.single i (1 : ℂ),
          (wignerSignMatrixC_isHermitian n ω).eigenvectorBasis k'⟫_ℂ‖ ^ 2)
        (Finset.mem_univ ⟨0, hn⟩))
    have hmom_nn : 0 ≤ semicircleInvMoment 2 (3 * contourOffset n / 4) +
        4 * (contourOffset n)⁻¹ ^ 2 *
          semicircleKolmogorovDist (wignerSignMatrixC n ω) (wignerSignMatrixC_isHermitian n ω) :=
      add_nonneg ha2_pos.le (mul_nonneg (by positivity) (semicircleKolmogorovDist_nonneg _ _))
    have hmom_le : semicircleInvMoment 2 (3 * contourOffset n / 4) +
        4 * (contourOffset n)⁻¹ ^ 2 *
          semicircleKolmogorovDist (wignerSignMatrixC n ω) (wignerSignMatrixC_isHermitian n ω) ≤
        (C₂ + 4) * (n : ℝ) ^ ((1 : ℝ) / 10) := by linarith
    have hmul1 := mul_le_mul (by simpa [contourEtaMin_def] using hdist_le) (hDeloc_ok i)
      hS_nn (by positivity)
    refine h1.trans ((mul_le_mul hmul1 hmom_le hmom_nn (by positivity)).trans_eq ?_)
    rw [show (2 * (n : ℝ) ^ (-(11 : ℝ) / 20)) * (n : ℝ) ^ ((1 : ℝ) / 20) *
          ((C₂ + 4) * (n : ℝ) ^ ((1 : ℝ) / 10)) =
        2 * (C₂ + 4) * ((n : ℝ) ^ (-(11 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) *
          (n : ℝ) ^ ((1 : ℝ) / 10)) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 2; norm_num
  have hq_diff :
      ‖semicircleStieltjes (contourGrid n k) - semicircleStieltjes w‖ ≤
        2 * C₂ * (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    have h1 := norm_semicircleStieltjes_sub_le_invMoment hd_pos hk_re hw_re
    have hdist_rev : ‖contourGrid n k - w‖ ≤ 2 * (n : ℝ) ^ (-(11 : ℝ) / 20) := by
      rw [norm_sub_rev]; simpa [contourEtaMin_def] using hdist_le
    have hpow_le : (n : ℝ) ^ (-(9 : ℝ) / 20) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    calc ‖semicircleStieltjes (contourGrid n k) - semicircleStieltjes w‖
        ≤ (2 * (n : ℝ) ^ (-(11 : ℝ) / 20)) * (C₂ * (n : ℝ) ^ ((1 : ℝ) / 10)) :=
          h1.trans (mul_le_mul hdist_rev ha2_le ha2_pos.le (by positivity))
      _ = 2 * C₂ * ((n : ℝ) ^ (-(11 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 10)) := by ring
      _ = 2 * C₂ * (n : ℝ) ^ (-(9 : ℝ) / 20) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ 2 * C₂ * (n : ℝ) ^ (-(2 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hsplit :
      (w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
        semicircleStieltjes w =
      ((w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
        (contourGrid n k • (1 : Matrix (Fin n) (Fin n) ℂ) -
          wignerSignMatrixC n ω)⁻¹ i i) +
      (((contourGrid n k • (1 : Matrix (Fin n) (Fin n) ℂ) -
          wignerSignMatrixC n ω)⁻¹ i i - semicircleStieltjes (contourGrid n k)) +
        (semicircleStieltjes (contourGrid n k) - semicircleStieltjes w)) := by ring
  rw [hsplit]
  calc ‖_‖ ≤ ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
            (contourGrid n k • (1 : Matrix (Fin n) (Fin n) ℂ) -
              wignerSignMatrixC n ω)⁻¹ i i‖ +
          (‖(contourGrid n k • (1 : Matrix (Fin n) (Fin n) ℂ) -
              wignerSignMatrixC n ω)⁻¹ i i - semicircleStieltjes (contourGrid n k)‖ +
            ‖semicircleStieltjes (contourGrid n k) - semicircleStieltjes w‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 2 * (C₂ + 4) * (n : ℝ) ^ (-(2 : ℝ) / 5) +
          (4 * (n : ℝ) ^ (-(2 : ℝ) / 5) + 2 * C₂ * (n : ℝ) ^ (-(2 : ℝ) / 5)) :=
        add_le_add hres_diff (add_le_add (hLaw_ok k i) hq_diff)
    _ = (4 * C₂ + 12) * (n : ℝ) ^ (-(2 : ℝ) / 5) := by ring

private lemma contour_bound_of_good {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (hmin : contourMinAngle n ≤ 1 / 2) (ω : GnpSample n) {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ d ∈ Ioc (0 : ℝ) 1,
      semicircleInvMoment 2 (3 * d / 4) ≤ C₂ * d ^ (-(1 : ℝ) / 2))
    (hEdge_ok : ∀ k, |(wignerSignMatrixC_isHermitian n ω).eigenvalues₀ k| ≤
      2 + contourOffset n / 4)
    (hLaw_ok : ∀ k : Fin (4 * n ^ 3 + 1), ∀ i : Fin n,
      ‖(contourGrid n k • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
        semicircleStieltjes (contourGrid n k)‖ ≤ 4 * (n : ℝ) ^ (-(2 : ℝ) / 5))
    (hDeloc_ok : ∀ i : Fin n,
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
        ‖⟪EuclideanSpace.single i (1 : ℂ),
          (wignerSignMatrixC_isHermitian n ω).eigenvectorBasis k⟫_ℂ‖ ^ 2) * n ≤
        (n : ℝ) ^ ((1 : ℝ) / 20))
    (hks : semicircleKolmogorovDist (wignerSignMatrixC n ω) (wignerSignMatrixC_isHermitian n ω) ≤
      (n : ℝ) ^ (-(19 : ℝ) / 20)) :
    ∀ w ∈ Metric.sphere ((2 + contourOffset n : ℝ) : ℂ) (contourOffset n / 4), ∀ i : Fin n,
      ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
        semicircleStieltjes w‖ ≤ (4 * C₂ + 12) * (n : ℝ) ^ (-(2 : ℝ) / 5) := by
  intro w hw_sph i
  rcases le_or_gt 0 w.im with hw_im | hw_im
  · exact contour_upper_bound_of_good hn hmin ω hC₂_pos hC₂ hEdge_ok hLaw_ok hDeloc_ok hks
      hw_sph hw_im i
  · have hconj_sph :
        conj w ∈ Metric.sphere ((2 + contourOffset n : ℝ) : ℂ) (contourOffset n / 4) := by
      rw [Metric.mem_sphere, dist_eq_norm] at hw_sph ⊢
      have hc : conj ((2 + contourOffset n : ℝ) : ℂ) = ((2 + contourOffset n : ℝ) : ℂ) :=
        Complex.conj_ofReal _
      rw [← hc, ← map_sub, Complex.norm_conj, hw_sph]
    have hconj_im : 0 ≤ (conj w).im := by simp [hw_im.le]
    have hsymm_res : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i =
        conj (((conj w) • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i) := by
      have h := inv_star_smul_one_sub_diag (wignerSignMatrixC_isHermitian n ω) (conj w) i
      simpa [Complex.star_def] using h
    have hsymm_q : semicircleStieltjes w = conj (semicircleStieltjes (conj w)) := by
      rw [← semicircleStieltjes_conj, Complex.conj_conj]
    rw [hsymm_res, hsymm_q, ← map_sub, Complex.norm_conj]
    exact contour_upper_bound_of_good hn hmin ω hC₂_pos hC₂ hEdge_ok hLaw_ok hDeloc_ok hks
      hconj_sph hconj_im i

private lemma badLaw_prob_le {n : ℕ} (hn : 1 ≤ n) (hmin : contourMinAngle n ≤ 1 / 2) {D : ℝ}
    (hN₂ : ∀ u ∈ {q : ℂ × Fin n × Fin n |
        q.1 ∈ localLawDomain n (1 / 10) ((1 / 10 : ℝ)⁻¹) ((1 / 10 : ℝ)⁻¹)},
      (gnpMeasure n).real {ω | (n : ℝ) ^ ((1 : ℝ) / 20) * localLawControl n u.1 <
        ‖(wignerSignMatrixC n ω - u.1 • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ u.2.1 u.2.2 -
          if u.2.1 = u.2.2 then resolventTransform (semicircleReal 0 1) u.1 else 0‖} ≤
        (n : ℝ) ^ (-(D + 5))) :
    (gnpMeasure n).real (⋃ p : Fin (4 * n ^ 3 + 1) × Fin n,
      {ω | 4 * (n : ℝ) ^ (-(2 : ℝ) / 5) <
        ‖(contourGrid n p.1 • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ p.2 p.2 -
          semicircleStieltjes (contourGrid n p.1)‖}) ≤ 5 * (n : ℝ) ^ (-(D + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  refine (measureReal_iUnion_fintype_le' _ _).trans ?_
  have hpt (p : Fin (4 * n ^ 3 + 1) × Fin n) :
      (gnpMeasure n).real {ω | 4 * (n : ℝ) ^ (-(2 : ℝ) / 5) <
        ‖(contourGrid n p.1 • (1 : Matrix (Fin n) (Fin n) ℂ) -
            wignerSignMatrixC n ω)⁻¹ p.2 p.2 -
          semicircleStieltjes (contourGrid n p.1)‖} ≤ (n : ℝ) ^ (-(D + 5)) := by
    have hmem : (contourGrid n p.1, p.2, p.2) ∈
        {q : ℂ × Fin n × Fin n |
          q.1 ∈ localLawDomain n (1 / 10) ((1 / 10 : ℝ)⁻¹) ((1 / 10 : ℝ)⁻¹)} := by
      rw [show ((1 / 10 : ℝ)⁻¹) = 10 by norm_num]
      exact contourGrid_mem_localLawDomain hn hmin p.1
    refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₂ _ hmem)
    simp only [mem_ofPred_eq, ite_true] at hω ⊢
    have hctl : (n : ℝ) ^ ((1 : ℝ) / 20) * localLawControl n (contourGrid n p.1) ≤
        4 * (n : ℝ) ^ (-(2 : ℝ) / 5) :=
      (mul_le_mul_of_nonneg_left (localLawControl_contourGrid_le hn hmin p.1)
        (by positivity)).trans_eq (by
          rw [show (n : ℝ) ^ ((1 : ℝ) / 20) * (4 * (n : ℝ) ^ (-(9 : ℝ) / 20)) =
            4 * ((n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ (-(9 : ℝ) / 20)) by ring,
            ← Real.rpow_add hn_pos]; congr 2; norm_num)
    rw [← norm_inv_smul_sub_semicircleStieltjes_eq]
    exact hctl.trans_lt hω
  calc ∑ p : Fin (4 * n ^ 3 + 1) × Fin n, _
      ≤ ∑ _ : Fin (4 * n ^ 3 + 1) × Fin n, (n : ℝ) ^ (-(D + 5)) :=
        Finset.sum_le_sum fun p _ ↦ hpt p
    _ = ((4 * n ^ 3 + 1 : ℕ) * (n : ℕ) : ℝ) * (n : ℝ) ^ (-(D + 5)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ (5 * (n : ℝ) ^ 4) * (n : ℝ) ^ (-(D + 5)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast; nlinarith [one_le_pow₀ hn_ge1 (n := 3)]
    _ = 5 * (n : ℝ) ^ (-(D + 1)) := by
        rw [mul_assoc, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hn_pos]
        congr 2; push_cast; ring

/-- Simultaneous probabilistic contour local-law estimate: there exists an absolute constant
`M_c > 0` such that for every `D > 0`, for all sufficiently large `n`, outside an event of
`gnpMeasure n`-probability at most `n ^ (-D)`, every eigenvalue of `wignerSignMatrixC n ω` lies
in `[-(2 + contourOffset n / 4), 2 + contourOffset n / 4]` and every contour point
`w ∈ sphere (2 + contourOffset n) (contourOffset n / 4)` and index `i : Fin n` satisfy
`‖(w • 1 - wignerSignMatrixC n ω)⁻¹ i i - semicircleStieltjes w‖ ≤ M_c * n ^ (-2 / 5)`. -/
theorem exists_const_N0_wignerSignMatrixC_contour_bound :
    ∃ M_c : ℝ, 0 < M_c ∧ ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 1 ≤ n ∧
      (gnpMeasure n).real {ω | ¬ (
        (∀ k, |(wignerSignMatrixC_isHermitian n ω).eigenvalues₀ k| ≤ 2 + contourOffset n / 4) ∧
        (∀ w ∈ Metric.sphere ((2 + contourOffset n : ℝ) : ℂ) (contourOffset n / 4), ∀ i : Fin n,
          ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
            semicircleStieltjes w‖ ≤ M_c * (n : ℝ) ^ (-(2 : ℝ) / 5)))} ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_semicircleInvMoment_two_three_fourths_le
  refine ⟨4 * C₂ + 12, by positivity, fun D hD ↦ ?_⟩
  have hW := isAsymptoticWignerMatrix_wignerSignMatrixC
  have hmom := hasUniformMoments_wignerSignMatrixC
  obtain ⟨N_geom, _, hN_geom⟩ := exists_N_geom
  obtain ⟨N₁, hN₁⟩ := exists_N0_spectral_edge_bound hW hmom
    (ε := (1 : ℝ) / 15) (D := D + 1) (by norm_num) (by positivity)
  have hτ : (1 : ℝ) / 10 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨N₂, hN₂⟩ := (isAsymptoticallyDominated_iff _ _ _ _).mp
    (entrywise_local_law_of_isotropic hW hmom hτ)
    ((1 : ℝ) / 20) (by norm_num) (D + 5) (by positivity)
  obtain ⟨N₃, hN₃⟩ := (isAsymptoticallyDominated_iff _ _ _ _).mp
    (eigenvectorBasis_isotropic_delocalization_of_wigner hW hmom)
    ((1 : ℝ) / 20) (by norm_num) (D + 3) (by positivity)
  obtain ⟨N₄, hN₄⟩ := (isAsymptoticallyDominated_iff _ _ _ _).mp
    (semicircle_kolmogorov_rate hW hmom)
    ((1 : ℝ) / 20) (by norm_num) (D + 1) (by positivity)
  let N₀ : ℕ := max 32 (max N_geom (max N₁ (max N₂ (max N₃ N₄))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn32 : 32 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have : NeZero n := ⟨Nat.ne_of_gt hn1⟩
  have hmin : contourMinAngle n ≤ 1 / 2 :=
    hN_geom n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn1_le : N₁ ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn2_le : N₂ ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn3_le : N₃ ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hn4_le : N₄ ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  let BadEdge : Set (GnpSample n) := {ω | ∃ k : Fin (Fintype.card (Fin n)),
    2 + contourOffset n / 4 < |(wignerSignMatrixC_isHermitian n ω).eigenvalues₀ k|}
  let BadLaw : Set (GnpSample n) := ⋃ p : Fin (4 * n ^ 3 + 1) × Fin n,
    {ω | 4 * (n : ℝ) ^ (-(2 : ℝ) / 5) <
      ‖(contourGrid n p.1 • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ p.2 p.2 -
        semicircleStieltjes (contourGrid n p.1)‖}
  let BadDeloc : Set (GnpSample n) := ⋃ p : Fin n × Fin n,
    {ω | (n : ℝ) ^ (-(19 : ℝ) / 20) <
      ‖⟪EuclideanSpace.single p.2 (1 : ℂ),
        (wignerSignMatrixC_isHermitian n ω).eigenvectorBasis p.1⟫_ℂ‖ ^ 2}
  let BadKS : Set (GnpSample n) := {ω | (n : ℝ) ^ (-(19 : ℝ) / 20) <
    semicircleKolmogorovDist (wignerSignMatrixC n ω) (wignerSignMatrixC_isHermitian n ω)}
  have hEdge_prob : (gnpMeasure n).real BadEdge ≤ (n : ℝ) ^ (-(D + 1)) := by
    have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := by
      have hpow32 : ((32 : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 = 4 ^ 5 := by
        rw [← Real.rpow_natCast ((32 : ℝ) ^ ((2 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num),
          show (2 : ℝ) / 5 * (5 : ℕ) = 2 by push_cast; ring, Real.rpow_two]
        norm_num
      exact (le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow32.symm.le).trans
        (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn32) (by norm_num))
    have hpow_le : (n : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 15) ≤ contourOffset n / 4 := by
      rw [contourOffset_def]
      have hmul : 4 * (n : ℝ) ^ (-(3 : ℝ) / 5) ≤ (n : ℝ) ^ (-(1 : ℝ) / 5) :=
        (mul_le_mul_of_nonneg_right h4_le (by positivity)).trans_eq
          (by rw [← Real.rpow_add hn_pos]; congr 1; norm_num)
      linarith [show -(2 : ℝ) / 3 + 1 / 15 = -(3 : ℝ) / 5 by norm_num]
    exact (measureReal_mono fun ω hω ↦ by
      rcases hω with ⟨k, hk⟩; exact ⟨k, by linarith⟩).trans (hN₁ n hn1_le hn1)
  have hLaw_prob : (gnpMeasure n).real BadLaw ≤ 5 * (n : ℝ) ^ (-(D + 1)) :=
    badLaw_prob_le hn1 hmin (hN₂ n hn2_le)
  have hDeloc_prob : (gnpMeasure n).real BadDeloc ≤ (n : ℝ) ^ (-(D + 1)) := by
    refine (measureReal_iUnion_fintype_le' _ _).trans ?_
    have hpt (p : Fin n × Fin n) :
        (gnpMeasure n).real {ω | (n : ℝ) ^ (-(19 : ℝ) / 20) <
          ‖⟪EuclideanSpace.single p.2 (1 : ℂ),
            (wignerSignMatrixC_isHermitian n ω).eigenvectorBasis p.1⟫_ℂ‖ ^ 2} ≤
          (n : ℝ) ^ (-(D + 3)) := by
      have hmem : (p.1, EuclideanSpace.single p.2 (1 : ℂ)) ∈
          {kv : Fin n × EuclideanSpace ℂ (Fin n) | ‖kv.2‖ = 1} := by simp [PiLp.norm_single]
      refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₃ n hn3_le _ hmem)
      simp only [mem_ofPred_eq, Real.norm_of_nonneg (sq_nonneg _)] at hω ⊢
      rwa [show (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(19 : ℝ) / 20) by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; norm_num]
    calc ∑ p : Fin n × Fin n, _
        ≤ ∑ _ : Fin n × Fin n, (n : ℝ) ^ (-(D + 3)) := Finset.sum_le_sum fun p _ ↦ hpt p
      _ = (n : ℝ) ^ 2 * (n : ℝ) ^ (-(D + 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq]
      _ = (n : ℝ) ^ (-(D + 1)) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
  have hKS_prob : (gnpMeasure n).real BadKS ≤ (n : ℝ) ^ (-(D + 1)) := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₄ n hn4_le () (Set.mem_singleton ()))
    simp only [BadKS, mem_ofPred_eq, dite_eq_left hn1,
      Real.norm_of_nonneg (semicircleKolmogorovDist_nonneg _ _)] at hω ⊢
    rwa [show (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(19 : ℝ) / 20) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; norm_num]
  have hBad_prob :
      (gnpMeasure n).real (BadEdge ∪ BadLaw ∪ BadDeloc ∪ BadKS) ≤ (n : ℝ) ^ (-D) := by
    have hu1 := measureReal_union_le (BadEdge ∪ BadLaw ∪ BadDeloc) BadKS (μ := gnpMeasure n)
    have hu2 := measureReal_union_le (BadEdge ∪ BadLaw) BadDeloc (μ := gnpMeasure n)
    have hu3 := measureReal_union_le BadEdge BadLaw (μ := gnpMeasure n)
    have h8 : 8 * (n : ℝ) ^ (-(D + 1)) ≤ (n : ℝ) ^ (-D) := by
      calc 8 * (n : ℝ) ^ (-(D + 1))
          ≤ (n : ℝ) * (n : ℝ) ^ (-(D + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 8 ≤ n)) (by positivity)
        _ = (n : ℝ) ^ (-D) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; congr 1; ring
    linarith
  refine ⟨hn1, (measureReal_mono fun ω hω ↦ ?_).trans hBad_prob⟩
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  have hEdge_ok : ∀ k, |(wignerSignMatrixC_isHermitian n ω).eigenvalues₀ k| ≤
      2 + contourOffset n / 4 := by simpa [BadEdge, not_lt] using hnot.1.1.1
  have hLaw_ok : ∀ k : Fin (4 * n ^ 3 + 1), ∀ i : Fin n,
      ‖(contourGrid n k • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
        semicircleStieltjes (contourGrid n k)‖ ≤ 4 * (n : ℝ) ^ (-(2 : ℝ) / 5) := fun k i ↦ by
    have h1 : ω ∉ {ω' | 4 * (n : ℝ) ^ (-(2 : ℝ) / 5) <
        ‖(contourGrid n k • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω')⁻¹ i i -
          semicircleStieltjes (contourGrid n k)‖} := fun hm ↦
      hnot.1.1.2 (Set.mem_iUnion.mpr ⟨(k, i), hm⟩)
    simpa [not_lt] using h1
  have hDeloc_ok : ∀ i : Fin n,
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
        ‖⟪EuclideanSpace.single i (1 : ℂ),
          (wignerSignMatrixC_isHermitian n ω).eigenvectorBasis k⟫_ℂ‖ ^ 2) * n ≤
        (n : ℝ) ^ ((1 : ℝ) / 20) := fun i ↦ by
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
        ‖⟪EuclideanSpace.single i (1 : ℂ),
          (wignerSignMatrixC_isHermitian n ω).eigenvectorBasis k⟫_ℂ‖ ^ 2) ≤
        (n : ℝ) ^ (-(19 : ℝ) / 20) := by
      rw [Finset.sup'_le_iff]
      intro k _
      have h1 : ω ∉ {ω' | (n : ℝ) ^ (-(19 : ℝ) / 20) <
          ‖⟪EuclideanSpace.single i (1 : ℂ),
            (wignerSignMatrixC_isHermitian n ω').eigenvectorBasis k⟫_ℂ‖ ^ 2} := fun hm ↦
        hnot.1.2 (Set.mem_iUnion.mpr ⟨(k, i), hm⟩)
      simpa [not_lt] using h1
    calc _ ≤ (n : ℝ) ^ (-(19 : ℝ) / 20) * (n : ℝ) := mul_le_mul_of_nonneg_right hsup hn_pos.le
      _ = (n : ℝ) ^ ((1 : ℝ) / 20) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hks : semicircleKolmogorovDist (wignerSignMatrixC n ω)
      (wignerSignMatrixC_isHermitian n ω) ≤ (n : ℝ) ^ (-(19 : ℝ) / 20) := by
    simpa [BadKS, not_lt] using hnot.2
  exact hω ⟨hEdge_ok, contour_bound_of_good hn1 hmin ω hC₂_pos hC₂ hEdge_ok hLaw_ok hDeloc_ok hks⟩

private lemma abs_inv_pow_diag_sub_semicircleInvMoment_le {n : ℕ} (hn : 1 ≤ n)
    (ω : GnpSample n) {M : ℝ}
    (hspecC : ∀ k, |(wignerSignMatrixC_isHermitian n ω).eigenvalues₀ k| ≤ 2 + contourOffset n / 4)
    (hcont : ∀ w ∈ Metric.sphere ((2 + contourOffset n : ℝ) : ℂ) (contourOffset n / 4),
      ∀ i : Fin n,
        ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
          semicircleStieltjes w‖ ≤ M)
    (m : ℕ) (i : Fin n) :
    |(((2 + contourOffset n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        wignerSignMatrix n ω)⁻¹ ^ (m + 1)) i i -
      semicircleInvMoment (m + 1) (contourOffset n)| ≤ (4 / contourOffset n) ^ m * M := by
  have hd_pos : 0 < contourOffset n := contourOffset_pos hn
  have hcont' : ∀ w ∈ Metric.sphere (2 + contourOffset n : ℂ) (contourOffset n / 4),
      ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - wignerSignMatrixC n ω)⁻¹ i i -
        semicircleStieltjes w‖ ≤ M := fun w hw ↦
    hcont w (by simpa [Complex.ofReal_add, Complex.ofReal_ofNat] using hw) i
  have hcauchy := norm_inv_pow_diag_sub_semicircleInvMoment_le
    (wignerSignMatrixC_isHermitian n ω) hd_pos hspecC i hcont' m
  have hbridge := ofReal_inv_smul_one_sub_pow_apply (wignerSignMatrix n ω)
    (2 + contourOffset n) (m + 1) i i
  rw [Complex.ofReal_add, Complex.ofReal_ofNat, ← wignerSignMatrixC_def] at hbridge
  rwa [← hbridge, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hcauchy

/-- Simultaneous diagonal resolvent estimates for powers `3` and `4` at `2 + contourOffset n`:
there exist absolute constants `K_3, K_4 > 0` such that for every `D > 0`, for all sufficiently
large `n`, outside an event of `gnpMeasure n`-probability at most `n ^ (-D)`, every eigenvalue of
`wignerSignMatrix n ω` lies in `[-(2 + contourOffset n / 4), 2 + contourOffset n / 4]` and every
`i : Fin n` satisfies
`|(((2 + contourOffset n : ℝ) • 1 - wignerSignMatrix n ω)⁻¹ ^ 4) i i / a_4 - 1| ≤ K_4 * n ^ (-3/10)`
and `|(((2 + contourOffset n : ℝ) • 1 - wignerSignMatrix n ω)⁻¹ ^ 3) i i - a_3| ≤ K_3`
where `a_j = semicircleInvMoment j (contourOffset n)`. -/
theorem exists_const_N0_wignerSignMatrixC_inv_pow_diag_bound :
    ∃ K₃ K₄ : ℝ, 0 < K₃ ∧ 0 < K₄ ∧ ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 1 ≤ n ∧
      (gnpMeasure n).real {ω | ¬ (
        (∀ k, |(Matrix.isHermitian_iff_isSymm.mpr
            (wignerSignMatrix_isSymm n ω)).eigenvalues₀ k| ≤ 2 + contourOffset n / 4) ∧
        (∀ i : Fin n,
          |(((2 + contourOffset n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              wignerSignMatrix n ω)⁻¹ ^ 4) i i / semicircleInvMoment 4 (contourOffset n) - 1| ≤
            K₄ * (n : ℝ) ^ (-(3 : ℝ) / 10)) ∧
        (∀ i : Fin n,
          |(((2 + contourOffset n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              wignerSignMatrix n ω)⁻¹ ^ 3) i i - semicircleInvMoment 3 (contourOffset n)| ≤ K₃))} ≤
        (n : ℝ) ^ (-D) := by
  obtain ⟨M_c, hM_c, hcontour⟩ := exists_const_N0_wignerSignMatrixC_contour_bound
  obtain ⟨c₄, _, hc₄, _, h4⟩ := exists_semicircleInvMoment_asymp (j := 4) (by norm_num)
  refine ⟨16 * M_c, 64 * M_c / c₄, by positivity, by positivity, fun D hD ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hcontour D hD
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hprob⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hd_pos : 0 < contourOffset n := contourOffset_pos hn1
  have hd_le1 : contourOffset n ≤ 1 := contourOffset_le_one hn1
  refine ⟨hn1, (measureReal_mono fun ω hω ↦ ?_).trans hprob⟩
  rintro ⟨hspecC, hcont⟩
  have hspecR : ∀ k, |(Matrix.isHermitian_iff_isSymm.mpr
      (wignerSignMatrix_isSymm n ω)).eigenvalues₀ k| ≤ 2 + contourOffset n / 4 := by
    have heq := eigenvalues₀_map_ofReal
      (Matrix.isHermitian_iff_isSymm.mpr (wignerSignMatrix_isSymm n ω))
      (wignerSignMatrixC_isHermitian n ω)
    intro k; simpa [wignerSignMatrixC_def, heq] using hspecC k
  have ha4_lo : c₄ * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ semicircleInvMoment 4 (contourOffset n) := by
    have h1 := (h4 (contourOffset n) ⟨hd_pos, hd_le1⟩).1
    have hrp : (contourOffset n) ^ ((3 : ℝ) / 2 - (4 : ℕ)) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [contourOffset_def, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
    rwa [hrp] at h1
  have ha4_pos : 0 < semicircleInvMoment 4 (contourOffset n) := semicircleInvMoment_pos 4 hd_pos
  have hp4 : ∀ i : Fin n,
      |(((2 + contourOffset n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          wignerSignMatrix n ω)⁻¹ ^ 4) i i / semicircleInvMoment 4 (contourOffset n) - 1| ≤
        64 * M_c / c₄ * (n : ℝ) ^ (-(3 : ℝ) / 10) := fun i ↦ by
    have hcauchy := abs_inv_pow_diag_sub_semicircleInvMoment_le hn1 ω hspecC hcont 3 i
    have hpow4 : (4 / contourOffset n) ^ 3 * (M_c * (n : ℝ) ^ (-(2 : ℝ) / 5)) =
        64 * M_c * (n : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [contourOffset_def, div_pow,
        ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 5)) 3, ← Real.rpow_mul hn_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
        show (4 ^ 3 * (n : ℝ) ^ (-(-(1 : ℝ) / 5 * (3 : ℕ)))) *
            (M_c * (n : ℝ) ^ (-(2 : ℝ) / 5)) =
          64 * M_c * ((n : ℝ) ^ ((3 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 5)) by
          push_cast; ring_nf, ← Real.rpow_add hn_pos]
      congr 2; norm_num
    have hdiv_eq :
        |(((2 + contourOffset n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
            wignerSignMatrix n ω)⁻¹ ^ 4) i i / semicircleInvMoment 4 (contourOffset n) - 1| =
        |(((2 + contourOffset n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
            wignerSignMatrix n ω)⁻¹ ^ 4) i i - semicircleInvMoment 4 (contourOffset n)| /
          semicircleInvMoment 4 (contourOffset n) := by
      rw [← div_self ha4_pos.ne', ← sub_div, abs_div, abs_of_pos ha4_pos]
    rw [hdiv_eq]
    calc _ ≤ (64 * M_c * (n : ℝ) ^ ((1 : ℝ) / 5)) / (c₄ * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
          div_le_div₀ (by positivity) (hcauchy.trans_eq hpow4)
            (mul_pos hc₄ (Real.rpow_pos_of_pos hn_pos _)) ha4_lo
      _ = 64 * M_c / c₄ * (n : ℝ) ^ (-(3 : ℝ) / 10) := by
          rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le,
            show 64 * M_c * (n : ℝ) ^ ((1 : ℝ) / 5) * (c₄⁻¹ * (n : ℝ) ^ (-((1 : ℝ) / 2))) =
              (64 * M_c / c₄) * ((n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ (-((1 : ℝ) / 2))) by ring,
            ← Real.rpow_add hn_pos]
          congr 2; norm_num
  have hp3 : ∀ i : Fin n,
      |(((2 + contourOffset n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          wignerSignMatrix n ω)⁻¹ ^ 3) i i - semicircleInvMoment 3 (contourOffset n)| ≤
        16 * M_c := fun i ↦ by
    have hcauchy := abs_inv_pow_diag_sub_semicircleInvMoment_le hn1 ω hspecC hcont 2 i
    refine hcauchy.trans_eq ?_
    rw [contourOffset_def, div_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 5)) 2, ← Real.rpow_mul hn_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
      show (4 ^ 2 * (n : ℝ) ^ (-(-(1 : ℝ) / 5 * (2 : ℕ)))) *
            (M_c * (n : ℝ) ^ (-(2 : ℝ) / 5)) =
          16 * M_c * ((n : ℝ) ^ ((2 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 5)) by
          push_cast; ring_nf, ← Real.rpow_add hn_pos,
      show (2 : ℝ) / 5 + -(2 : ℝ) / 5 = 0 by norm_num, Real.rpow_zero, mul_one]
  exact hω ⟨hspecR, hp4, hp3⟩

end ContourNetAndResolvent

/-! ### 4. Main Step 3 Theorem `\eqref{eq:fullbound}` -/

section FullBound

/-- For `G ~ G(n, 1/2)`, there is an absolute constant `C₀ > 0` such that for every `D > 0`
and sufficiently large `n`, there exists `X ∈ Matrix.elliptope n` achieving
`normalizedCutObj n ω X / n ≥ 2 - C₀ n^(-1/5)` outside an event of probability `≤ n^(-D)`. -/
theorem exists_const_spectralCompetitor_lower_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (gnpMeasure n).real {ω | ¬ (∃ X ∈ Matrix.elliptope n,
        2 - C₀ * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ normalizedCutObj n ω X / n)} ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨c₄, _, hc₄, _, h4⟩ := exists_semicircleInvMoment_asymp (j := 4) (by norm_num)
  obtain ⟨C_ratio, _, hratio⟩ := exists_semicircleInvMoment_three_div_four_le
  obtain ⟨C_det, hC_det, hdet⟩ :=
    normalizedCutObj_normalizedSpectralCompetitor_lower_bound hc₄ C_ratio
  obtain ⟨K₃, K₄, hK₃, hK₄, hdiag⟩ := exists_const_N0_wignerSignMatrixC_inv_pow_diag_bound
  obtain ⟨N_k4, hN_k4⟩ := exists_nat_mul_rpow_neg_le
    (C := K₄) (a := (1 : ℝ) / 10) (b := 1) (by positivity) zero_lt_one
  obtain ⟨N_k3, hN_k3⟩ := exists_nat_mul_rpow_neg_le
    (C := K₃ / c₄) (a := (3 : ℝ) / 10) (b := 1) (by positivity) zero_lt_one
  refine ⟨4 * C_det, by positivity, fun D hD ↦ ?_⟩
  obtain ⟨N_prob, hN_prob⟩ := hdiag D hD
  refine ⟨max 32 (max N_k4 (max N_k3 N_prob)), fun n hn ↦ ?_⟩
  have hn32 : 32 ≤ n := (le_max_left _ _).trans hn
  have hnk4 : N_k4 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnk3 : N_k3 ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnprob : N_prob ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨hn1, hprob⟩ := hN_prob n hnprob
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hd_pos : 0 < contourOffset n := contourOffset_pos hn1
  have hd_le1 : contourOffset n ≤ 1 := contourOffset_le_one hn1
  have hu_le_half : contourOffset n ≤ 1 / 2 := by
    rw [contourOffset_def]
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
      have hpow32 : ((32 : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 = 2 ^ 5 := by
        rw [← Real.rpow_natCast ((32 : ℝ) ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num),
          show (1 : ℝ) / 5 * (5 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
        norm_num
      exact (le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow32.symm.le).trans
        (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn32) (by norm_num))
    rw [show -(1 : ℝ) / 5 = -((1 : ℝ) / 5) by ring, Real.rpow_neg hn_pos.le, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2_le
  have hK4_le : K₄ * (n : ℝ) ^ (-(3 : ℝ) / 10) ≤ contourOffset n := by
    have h1 := hN_k4 n hnk4
    have h2 : K₄ * (n : ℝ) ^ (-((1 : ℝ) / 10)) * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤
        1 * (n : ℝ) ^ (-(1 : ℝ) / 5) := mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [mul_assoc, ← Real.rpow_add hn_pos, one_mul,
      show -((1 : ℝ) / 10) + -(1 : ℝ) / 5 = -(3 : ℝ) / 10 by norm_num, ← contourOffset_def] at h2
    exact h2
  have ha4_lo :
      c₄ * contourOffset n ^ (-(5 : ℝ) / 2) ≤ semicircleInvMoment 4 (contourOffset n) := by
    have h1 := (h4 (contourOffset n) ⟨hd_pos, hd_le1⟩).1
    refine h1.trans_eq' ?_
    congr 2; norm_num
  have ha4_pos : 0 < semicircleInvMoment 4 (contourOffset n) := semicircleInvMoment_pos 4 hd_pos
  have hK3_le : K₃ / semicircleInvMoment 4 (contourOffset n) ≤ contourOffset n := by
    have ha4_lo_n : c₄ * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ semicircleInvMoment 4 (contourOffset n) := by
      refine ha4_lo.trans_eq' ?_
      rw [contourOffset_def, ← Real.rpow_mul hn_pos.le]; congr 2; norm_num
    have h1 : K₃ / semicircleInvMoment 4 (contourOffset n) ≤
        (K₃ / c₄) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc K₃ / semicircleInvMoment 4 (contourOffset n)
          ≤ K₃ / (c₄ * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
            div_le_div_of_nonneg_left hK₃.le
              (mul_pos hc₄ (Real.rpow_pos_of_pos hn_pos _)) ha4_lo_n
        _ = (K₃ / c₄) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le,
              show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring,
              show K₃ * (c₄⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2)) =
                (K₃ / c₄) * (n : ℝ) ^ (-(1 : ℝ) / 2) by ring]
    have h2 : (K₃ / c₄) * (n : ℝ) ^ (-((3 : ℝ) / 10)) ≤ 1 := hN_k3 n hnk3
    have h3 : (K₃ / c₄) * (n : ℝ) ^ (-((3 : ℝ) / 10)) * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤
        1 * (n : ℝ) ^ (-(1 : ℝ) / 5) := mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [mul_assoc, ← Real.rpow_add hn_pos, one_mul,
      show -((3 : ℝ) / 10) + -(1 : ℝ) / 5 = -(1 : ℝ) / 2 by norm_num, ← contourOffset_def] at h3
    exact h1.trans h3
  have hpen_eq : contourOffset n ^ (-(3 : ℝ) / 2) / Real.sqrt n = contourOffset n := by
    rw [contourOffset_def, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow, div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
    congr 1; norm_num
  have hratio_n : semicircleInvMoment 3 (contourOffset n) /
      semicircleInvMoment 4 (contourOffset n) ≤ C_ratio * contourOffset n :=
    hratio (contourOffset n) ⟨hd_pos, hd_le1⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans hprob
  rintro ⟨hspec, hp4, hp3⟩
  let X := normalizedSpectralCompetitor (wignerSignMatrix n ω) (contourOffset n)
  have hX_ell : X ∈ Matrix.elliptope n :=
    normalizedSpectralCompetitor_mem_elliptope
      (Matrix.isHermitian_iff_isSymm.mpr (wignerSignMatrix_isSymm n ω)) hd_pos hspec
  have hlow := hdet hn1 ω hd_pos hd_le1 ha4_pos ha4_lo hratio_n hspec
    (fun i ↦ (hp4 i).trans hK4_le) hu_le_half hp3
  have hsum_le :
      contourOffset n + contourOffset n + K₃ / semicircleInvMoment 4 (contourOffset n) +
          contourOffset n ^ (-(3 : ℝ) / 2) / Real.sqrt n ≤
        4 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
    rw [hpen_eq, ← contourOffset_def n]; linarith
  have hfinal : 2 - 4 * C_det * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ normalizedCutObj n ω X / n := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le hC_det.le
    linarith
  exact hω ⟨X, hX_ell, hfinal⟩

/-- Equation `\eqref{eq:fullbound}` (`kneser.tex`, Section `\label{sec:open}`, lines 404–406 and
491–548): there exists an absolute constant `C₀ > 0` such that
`∃ X ∈ Matrix.elliptope n, 2 - C₀ n^(-1/5) ≤ normalizedCutObj n ω X / n` holds with
`gnpMeasure n`-probability tending to `1` as `n → ∞`. -/
theorem exists_const_tendsto_maxNormalizedCutObj_ge :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      Tendsto (fun n : ℕ ↦ (gnpMeasure n).real {ω | ∃ X ∈ Matrix.elliptope n,
        2 - C₀ * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ normalizedCutObj n ω X / n})
        atTop (𝓝 1) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_const_spectralCompetitor_lower_bound
  obtain ⟨N₀, hN₀⟩ := hbound 1 zero_lt_one
  refine ⟨C₀, hC₀, ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  set S : Set (GnpSample n) := {ω | ∃ X ∈ Matrix.elliptope n,
    2 - C₀ * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ normalizedCutObj n ω X / n}
  have huniv : (1 : ℝ) ≤ (gnpMeasure n).real S + (gnpMeasure n).real Sᶜ := by
    calc (1 : ℝ) = (gnpMeasure n).real Set.univ := probReal_univ.symm
      _ ≤ (gnpMeasure n).real (S ∪ Sᶜ) := measureReal_mono fun _ _ ↦ em _
      _ ≤ (gnpMeasure n).real S + (gnpMeasure n).real Sᶜ := measureReal_union_le S Sᶜ
  have hcomp_eq : Sᶜ = {ω | ¬ (∃ X ∈ Matrix.elliptope n,
      2 - C₀ * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ normalizedCutObj n ω X / n)} := rfl
  have hcomp : (gnpMeasure n).real Sᶜ ≤ (n : ℝ)⁻¹ := by
    rw [hcomp_eq]
    simpa [Real.rpow_neg_one] using hN₀ n hn
  linarith

end FullBound

end

end MaxCut
