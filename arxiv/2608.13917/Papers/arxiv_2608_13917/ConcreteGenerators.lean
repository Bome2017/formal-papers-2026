module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lazarev, "A Structural
   Characterization of Entropy Functionals", arXiv:2608.13917 (v1),
   https://arxiv.org/abs/2608.13917v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Papers.arxiv_2608_13917.Admissibility
public import Papers.arxiv_2608_13917.Definitions
public import Papers.arxiv_2608_13917.FDivergenceAndProcessing
public import Papers.arxiv_2608_13917.Postulates
public import Papers.arxiv_2608_13917.PowerMeanEntropies

import PaperLib.Analysis.QuasiArithmeticMean.Interval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Concrete Admissible Generators and Constructed Entropy Families

Formalizes Section 3.2 (`subsec:admissible-examples`) and Table 1 (`tab:additional-generators`)
of Daniel Lazarev, *"A Structural Characterization of Entropy Functionals"* (`arXiv:2608.13917v1`).

## Main declarations

* Sharma–Mittal (`L1256-1301`): `sharmaMittalEntropy_eq_genGHEntropy`,
  `sharmaMittalEntropy_postulateA`, `sharmaMittalEntropy_diag_eq_tsallis`,
  `tendsto_sharmaMittalEntropy_one`.
* Arctangent (`L1239-1250`, `L1305-1331`): `arctanEntropy`, `arctanEntropy_eq_tan`,
  `arctan_admissible`, `arctanEntropy_postulateA`, `arctan_weight_bounds`.
* Kernel & Laplace (`prop:kernel-construction`, `L1337-1473`): `kernelTransform`,
  `prop_kernel_construction`, `prop_kernel_construction_of_dominated`, `laplaceKernelGen`,
  `laplaceKernelGen_admissible`, `laplaceKernelGen_postulateA`, `genGEntropy_laplaceKernelGen`,
  `diracLaplaceGen`, `diracLaplaceGen_admissible`, `genGEntropy_diracLaplaceGen`,
  `entropyWeight_diracLaplaceGen_bounds`.
* Table 1 (`L2417-2591`): `shiftedLogGen`, `reflectedSoftplusGen`, `sqrtDiffGen`,
  `rationalSatGen`, admissibility, Postulate A, inverse/entropy formulas,
  `tendsto_shiftedLogGen_normalized_atTop`, `divGenOfEntropyGen_sqrtDiffGen`,
  `divGenOfEntropyGen_rationalSatGen`, and `fDiv_divGenOfEntropyGen_rationalSatGen`.
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

universe u

section InternalHelpers

private lemma cg_measureReal_univ_pos {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] : 0 < μ.real Set.univ :=
  ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)

private lemma cg_integral_rpow_normRnDeriv_eq {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) {p : ℝ} (hp0 : p ≠ 0) :
    (μ.real Set.univ)⁻¹ * ∫ x, normRnDeriv μ ν x ^ (p - 1) ∂μ =
      (μ.real Set.univ ^ p)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν := by
  have hm := cg_measureReal_univ_pos μ
  have hpt : ∀ x, (μ.rnDeriv ν x).toReal * normRnDeriv μ ν x ^ (p - 1) =
      μ.real Set.univ ^ (-(p - 1)) * (μ.rnDeriv ν x).toReal ^ p := fun x ↦ by
    rw [normRnDeriv_def, Real.mul_rpow (inv_pos.mpr hm).le ENNReal.toReal_nonneg,
      ← Real.rpow_neg_one (μ.real Set.univ), ← Real.rpow_mul hm.le, neg_one_mul]
    by_cases hx : (μ.rnDeriv ν x).toReal = 0
    · simp [hx, Real.zero_rpow hp0]
    · have hxp := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      rw [mul_left_comm]; congr 1
      calc (μ.rnDeriv ν x).toReal * (μ.rnDeriv ν x).toReal ^ (p - 1)
          = (μ.rnDeriv ν x).toReal ^ (1 : ℝ) * (μ.rnDeriv ν x).toReal ^ (p - 1) := by
            rw [Real.rpow_one]
        _ = (μ.rnDeriv ν x).toReal ^ p := by rw [← Real.rpow_add hxp, add_sub_cancel]
  have h_wd : ∫ x, normRnDeriv μ ν x ^ (p - 1) ∂μ =
      ∫ x, (μ.rnDeriv ν x).toReal * normRnDeriv μ ν x ^ (p - 1) ∂ν := by
    calc ∫ x, normRnDeriv μ ν x ^ (p - 1) ∂μ
        = ∫ x, normRnDeriv μ ν x ^ (p - 1) ∂(ν.withDensity (μ.rnDeriv ν)) :=
          congrArg (fun m : Measure X ↦ ∫ x, normRnDeriv μ ν x ^ (p - 1) ∂m)
            (Measure.withDensity_rnDeriv_eq μ ν hμν).symm
      _ = ∫ x, (μ.rnDeriv ν x).toReal * normRnDeriv μ ν x ^ (p - 1) ∂ν := by
          rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ν)
            (Measure.rnDeriv_lt_top μ ν)]
          simp only [smul_eq_mul]
  rw [h_wd]; simp only [hpt, integral_const_mul]
  rw [← mul_assoc, ← Real.rpow_neg_one (μ.real Set.univ), ← Real.rpow_add hm,
    show (-1 : ℝ) + -(p - 1) = -p by ring, Real.rpow_neg hm.le]

private lemma cg_postulateADom_congr_on
    {H₁ H₂ : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop} (hA : PostulateADom H₁ D)
    (heq : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → H₂ μ ν = H₁ μ ν)
    (hself : ∀ {X : Type u} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν], D ν ν) :
    PostulateADom H₂ D := by
  rw [postulateADom_def] at hA ⊢
  exact ⟨fun μ ν _ _ _ _ hμν hd ↦ by
      rw [heq μ ν hμν hd, heq ν ν .rfl (hself ν)]; exact hA.1 μ ν hμν hd,
    fun ν ξ _ _ _ _ hν hξ hm ↦ by rw [heq ν ν .rfl hν, heq ξ ξ .rfl hξ]; exact hA.2 ν ξ hν hξ hm⟩

private lemma cg_integrable_of_bounded {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    {C : ℝ} (hbd : ∀ t > 0, |g t| ≤ C) {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    Integrable (fun x ↦ g (normRnDeriv μ ν x)) μ := by
  let g₀ : ℝ → ℝ := fun t ↦ if 0 < t then g t else 0
  have hg₀ : Measurable g₀ := hg_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  refine (Integrable.of_bound (hg₀.comp (measurable_normRnDeriv μ ν)).aestronglyMeasurable
    (max C 0) (Eventually.of_forall fun x ↦ ?_)).congr
    ((ae_normRnDeriv_pos hμν).mono fun _ hx ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hx hn)
  rw [Real.norm_eq_abs]; dsimp only [Function.comp_apply, g₀]; split_ifs with hx
  · exact (hbd _ hx).trans (le_max_left C 0)
  · rw [abs_zero]; exact le_max_right C 0

private lemma cg_abs_le_of_mem_Ioo {y C : ℝ} (h : y ∈ Set.Ioo 0 C) : |y| ≤ C := by
  rw [abs_of_pos h.1]; exact h.2.le

private lemma cg_postulateA_of_bounded
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} (g : ℝ → ℝ)
    (hH : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X), H μ ν = genGEntropy g μ ν)
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_adm : AdmissibleGen g) (C : ℝ) (hbd : ∀ t > 0, |g t| ≤ C) : PostulateA H := by
  have hADom : PostulateADom (genGHEntropy.{u} g (fun u ↦ -Real.log u))
      (NaturalGHDomain.{u} g) :=
    ((thm_ent_admit g (fun u ↦ -Real.log u)
      (fun _ ha _ hb hab ↦ neg_lt_neg (Real.strictMonoOn_log ha hb hab))
      hg_cont hg_mono).out 3 1).mp ((admissibleGen_iff_ite hg_mono).mp hg_adm)
  rw [postulateADom_def] at hADom; rw [postulateA_def]
  refine ⟨fun {X} _ μ ν _ _ _ _ hμν ↦ ?_, fun {X Y} _ _ ν ξ _ _ _ _ hm ↦ ?_⟩
  · simpa only [hH, genGEntropy_eq_genGHEntropy] using hADom.1 μ ν hμν
      ((naturalGHDomain_def g μ ν).mpr (cg_integrable_of_bounded hg_cont hbd hμν))
  · simpa only [hH, genGEntropy_eq_genGHEntropy] using
      hADom.2 ν ξ (naturalGHDomain_self g ν) (naturalGHDomain_self g ξ) hm

private lemma cg_postulateA_of_Ioo (g : ℝ → ℝ) (C : ℝ) (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_adm : AdmissibleGen g) (himg : ∀ t > 0, g t ∈ Set.Ioo 0 C) :
    PostulateA (genGEntropy.{u} g) :=
  cg_postulateA_of_bounded g (fun _ _ ↦ rfl) hg_cont hg_mono hg_adm C
    fun t ht ↦ cg_abs_le_of_mem_Ioo (himg t ht)

private lemma cg_genGEntropy_eq_of_Ioo_inv (g invG : ℝ → ℝ) (C : ℝ)
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (himg : ∀ t > 0, g t ∈ Set.Ioo 0 C)
    (hinv : ∀ y ∈ Set.Ioo 0 C, Real.invOnSet g (Set.Ioi 0) y = invG y)
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    genGEntropy g μ ν =
      -Real.log (invG ((μ.real Set.univ)⁻¹ * ∫ x, g (normRnDeriv μ ν x) ∂μ)) := by
  rcases integral_div_measure_mem_image (convex_Ioi 0) hg_cont (ae_normRnDeriv_pos hμν)
    (cg_integrable_of_bounded hg_cont (fun t ht ↦ cg_abs_le_of_mem_Ioo (himg t ht)) hμν) with
    ⟨t, ht, ht_eq⟩
  rw [genGEntropy_def, quasiArithmeticMean_def, hinv _ (ht_eq ▸ himg t ht)]

private lemma cg_invOnSet_of_rightInv {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Set.Ioi 0))
    {x y : ℝ} (hx : 0 < x) (heq : g x = y) : Real.invOnSet g (Set.Ioi 0) y = x := by
  rw [← heq]; exact Real.invOnSet_apply_of_injOn hg_mono.injOn hx

private lemma cg_image_Ioi_of_rightInv {g invG : ℝ → ℝ} {S : Set ℝ}
    (himg : ∀ t > 0, g t ∈ S) (hpos : ∀ y ∈ S, 0 < invG y) (heq : ∀ y ∈ S, g (invG y) = y) :
    g '' Set.Ioi 0 = S := by
  ext y; exact ⟨by rintro ⟨t, ht, rfl⟩; exact himg t ht, fun hy ↦ ⟨invG y, hpos y hy, heq y hy⟩⟩

private lemma cg_admissible_of_inv_deriv {g : ℝ → ℝ} (φ φ' : ℝ → ℝ)
    (hg_mono : StrictMonoOn g (Set.Ioi 0)) (heq : ∀ t > 0, φ t = g t⁻¹)
    (hφ' : ∀ t > 0, HasDerivAt φ (φ' t) t) (hφ'_mono : StrictMonoOn φ' (Set.Ioi 0)) :
    AdmissibleGen g := by
  have hd : StrictMonoOn (deriv φ) (interior (Set.Ioi 0)) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    rw [interior_Ioi, Set.mem_Ioi] at ht₁ ht₂
    rw [(hφ' t₁ ht₁).deriv, (hφ' t₂ ht₂).deriv]; exact hφ'_mono ht₁ ht₂ h12
  exact (admissibleGen_of_strictMonoOn hg_mono).mpr ((hd.strictConvexOn_of_deriv (convex_Ioi 0)
    fun t ht ↦ (hφ' t ht).continuousAt.continuousWithinAt).congr fun t ht ↦ heq t ht)

private lemma cg_hasDerivAt_neg_div (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ -c / u) (c / t ^ 2) t := by
  convert (hasDerivAt_inv ht).const_mul (-c) using 1 <;> [ext u; ring]
  simp [div_eq_mul_inv]

private lemma cg_exp_neg_mul_le_exp_neg_one {w : ℝ} : w * Real.exp (-w) ≤ Real.exp (-1) := by
  calc w * Real.exp (-w) ≤ Real.exp (w - 1) * Real.exp (-w) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (w - 1)]) (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

private lemma cg_exp_neg_mul_le_one {w : ℝ} : w * Real.exp (-w) ≤ 1 := by
  calc w * Real.exp (-w) ≤ Real.exp w * Real.exp (-w) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp w]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma cg_sq_mul_exp_neg_le_four_nonneg {w : ℝ} (hw : 0 ≤ w) :
    w ^ 2 * Real.exp (-w) ≤ 4 := by
  have hsq : (w / 2) ^ 2 ≤ Real.exp w := by
    calc (w / 2) ^ 2 ≤ (Real.exp (w / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (w / 2)]) 2
      _ = Real.exp w := by rw [← Real.exp_nat_mul]; ring_nf
  have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-w)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith [show w ^ 2 * Real.exp (-w) = 4 * ((w / 2) ^ 2 * Real.exp (-w)) by ring]

private lemma cg_integrable_of_integral_ne_zero {S : Type*} [MeasurableSpace S] {Λ : Measure S}
    {f : S → ℝ} (h : ∫ s, f s ∂Λ ≠ 0) : Integrable f Λ := by
  by_contra hnot; exact h (integral_undef hnot)

private lemma dirac_nonneg_pos {lam : ℝ} (hlam : 0 < lam) :
    (Measure.dirac lam) (Set.Iio 0) = 0 ∧ 0 < (Measure.dirac lam) (Set.Ioi 0) :=
  ⟨by rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (not_lt.mpr hlam.le)],
   by rw [Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_mem hlam]; exact zero_lt_one⟩

end InternalHelpers

/-! ### 1. Sharma–Mittal Entropy Family -/

/-- `sharmaMittalEntropy q r` equals `genGHEntropy` with `g(t) = t^(q-1)` and
`h(u) = (1 - u^(r-1))/(r-1)`. -/
theorem sharmaMittalEntropy_eq_genGHEntropy {q r : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ q) ν) :
    sharmaMittalEntropy q r μ ν =
      genGHEntropy (fun t ↦ t ^ (q - 1)) (fun u ↦ (1 - u ^ (r - 1)) / (r - 1)) μ ν := by
  have hm := cg_measureReal_univ_pos μ; have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [genGHEntropy_def, ← powerMean_eq_quasiArithmeticMean hq1' (ae_normRnDeriv_pos hμν)
      ((integrable_rnDeriv_rpow_iff hμν hq0).mp hint),
    powerMean_of_ne_zero hq1', cg_integral_rpow_normRnDeriv_eq hμν hq0,
    ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hm.le q))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q)),
    sharmaMittalEntropy_def, div_eq_inv_mul (r - 1), div_eq_inv_mul]

/-- **Admissibility of Sharma–Mittal entropy** (`L1256-1301`) for `q > 0, q ≠ 1` and `r ≠ 1`. -/
theorem sharmaMittalEntropy_postulateA {q r : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (hr1 : r ≠ 1) :
    PostulateADom (sharmaMittalEntropy.{u} q r) (NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1))) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (q - 1); let h : ℝ → ℝ := fun u ↦ (1 - u ^ (r - 1)) / (r - 1)
  have hh_anti : StrictAntiOn h (Set.Ioi 0) := fun a ha b hb hab ↦ by
    dsimp only [h]; rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · have := Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hlt) ha hb hab
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr (sub_neg.mpr hlt))
    · have := Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hgt) ha.le hb.le hab
      exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hgt)
  have hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0) := by
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · exact Or.inr (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hlt))
    · exact Or.inl ((Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hgt)).mono
        Set.Ioi_subset_Ici_self)
  have h_ev : ∀ x > (0 : ℝ), deriv g =ᶠ[𝓝 x] fun y ↦ (q - 1) * y ^ (q - 2) := fun x hx ↦
    eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by simpa only [show q - 1 - 1 = q - 2 by ring]
      using (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hy.ne')).deriv
  refine cg_postulateADom_congr_on (cor_differential_admissibility g h hh_anti hg_mono
    (fun x hx ↦ ⟨(Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx.ne')).differentiableAt,
      ((Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hx.ne')).const_mul
        (q - 1)).differentiableAt.congr_of_eventuallyEq (h_ev x hx)⟩)
    fun x hx ↦ by
      have hd2 : HasDerivAt (fun y : ℝ ↦ (q - 1) * y ^ (q - 2))
          ((q - 1) * ((q - 2) * x ^ (q - 3))) x := by
        simpa only [show q - 2 - 1 = q - 3 by ring] using
          (Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hx.ne')).const_mul (q - 1)
      have h_pow : x * x ^ (q - 3) = x ^ (q - 2) := by
        calc x * x ^ (q - 3) = x ^ (1 : ℝ) * x ^ (q - 3) := by rw [Real.rpow_one]
          _ = x ^ (1 + (q - 3)) := (Real.rpow_add hx _ _).symm
          _ = x ^ (q - 2) := by ring_nf
      rw [(h_ev x hx).eq_of_nhds, (h_ev x hx).deriv_eq, hd2.deriv,
        show 2 * ((q - 1) * x ^ (q - 2)) + x * ((q - 1) * ((q - 2) * x ^ (q - 3))) =
          2 * ((q - 1) * x ^ (q - 2)) + (q - 1) * (q - 2) * (x * x ^ (q - 3)) by ring, h_pow,
        show 2 * ((q - 1) * x ^ (q - 2)) + (q - 1) * (q - 2) * x ^ (q - 2) =
          q * (q - 1) * x ^ (q - 2) by ring]
      rcases lt_or_gt_of_ne hq1 with hlt | hgt
      · rw [generatorSign_of_strictAntiOn
            (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hlt)),
          show (-1 : ℝ) * (q * (q - 1) * x ^ (q - 2)) = q * (1 - q) * x ^ (q - 2) by ring]
        exact mul_pos (mul_pos hq0 (sub_pos.mpr hlt)) (Real.rpow_pos_of_pos hx _)
      · rw [generatorSign_of_strictMonoOn ((Real.strictMonoOn_rpow_Ici_of_exponent_pos
            (sub_pos.mpr hgt)).mono Set.Ioi_subset_Ici_self), one_mul]
        exact mul_pos (mul_pos hq0 (sub_pos.mpr hgt)) (Real.rpow_pos_of_pos hx _))
    (fun μ ν _ _ _ _ hμν hdom ↦ sharmaMittalEntropy_eq_genGHEntropy hq0.ne' hq1 hμν
      ((integrable_rnDeriv_rpow_iff hμν hq0.ne').mpr ((naturalGHDomain_def _ _ _).mp hdom)))
    (fun ν _ ↦ naturalGHDomain_self g ν)

/-- On the diagonal `r = q`, Sharma–Mittal entropy equals Tsallis entropy. -/
theorem sharmaMittalEntropy_diag_eq_tsallis (q : ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : sharmaMittalEntropy q q μ ν = tsallisEntropy q μ ν := by
  rw [sharmaMittalEntropy_def, tsallisEntropy_def]
  by_cases hq1 : q = 1 <;> [subst hq1; skip] <;> simp_all [div_self (sub_ne_zero.mpr hq1)]

/-- As `r → 1` (`r ≠ 1`), `sharmaMittalEntropy q r μ ν → renyiEntropy q μ ν` (`q > 0, q ≠ 1`). -/
theorem tendsto_sharmaMittalEntropy_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ q) ν) :
    Tendsto (fun r ↦ sharmaMittalEntropy q r μ ν) (𝓝[≠] 1) (𝓝 (renyiEntropy q μ ν)) := by
  have hm := cg_measureReal_univ_pos μ; have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hpm := powerMean_pos_of_integrable (q - 1) (ae_normRnDeriv_pos hμν) fun _ ↦
    (integrable_rnDeriv_rpow_iff hμν hq0.ne').mp hint
  set A : ℝ := (μ.real Set.univ ^ q)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ q ∂ν
  have h_pm : powerMean μ (q - 1) (normRnDeriv μ ν) = A ^ (q - 1)⁻¹ := by
    rw [powerMean_of_ne_zero hq1', cg_integral_rpow_normRnDeriv_eq hμν hq0.ne']
  have hA_pos : 0 < A := by
    by_contra hle; rw [not_lt] at hle
    have hA0 : A = 0 := le_antisymm hle (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hm.le q))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q))
    rw [hA0, Real.zero_rpow (inv_ne_zero hq1')] at h_pm; linarith [hpm]
  set c : ℝ := Real.log A / (q - 1)
  have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (c * (r - 1))) c 1 := by
    simpa only [sub_self, mul_zero, Real.exp_zero, one_mul, mul_one] using
      (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul c).exp
  have h_eq : (fun r : ℝ ↦ -(slope (fun u ↦ Real.exp (c * (u - 1))) 1 r)) =
      fun r ↦ sharmaMittalEntropy q r μ ν := by
    ext r; simp only [slope_def_field, sub_self, mul_zero, Real.exp_zero, sharmaMittalEntropy_def]
    rw [show Real.exp (c * (r - 1)) = A ^ ((r - 1) / (q - 1)) by
      rw [Real.rpow_def_of_pos hA_pos]; congr 1; dsimp only [c]; ring,
      ← neg_div, neg_sub, div_eq_inv_mul]
  have hA_sp : A =
      μ.real Set.univ ^ (1 - q) * ((μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ q ∂ν) := by
    dsimp only [A]; rw [← mul_assoc, ← Real.rpow_neg_one (μ.real Set.univ), ← Real.rpow_add hm,
      show 1 - q + -1 = -q by ring, Real.rpow_neg hm.le]
  have h_in : 0 < (μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ q ∂ν := by
    have := Real.rpow_pos_of_pos hm (1 - q); nlinarith [hA_pos, hA_sp]
  have h_lim : -c = renyiEntropy q μ ν := by
    rw [renyiEntropy_of_ne hq0.ne' hq1]; dsimp only [c]
    rw [hA_sp, Real.log_mul (Real.rpow_pos_of_pos hm _).ne' h_in.ne', Real.log_rpow hm,
      div_eq_mul_inv, neg_mul_eq_mul_neg, show -((q - 1)⁻¹) = (1 - q)⁻¹ by rw [← inv_neg, neg_sub]]
    field_simp [sub_ne_zero.mpr hq1.symm]
  simpa only [h_eq, h_lim] using (hasDerivAt_iff_tendsto_slope.mp hd).neg

/-! ### 2. Arctangent Entropy -/

/-- **Arctangent entropy** (Section 3.2): `H_arctan(μ, (X, ν)) := genGEntropy Real.arctan μ ν`. -/
noncomputable def arctanEntropy {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  genGEntropy Real.arctan μ ν

/-- Definitional expansion of `arctanEntropy`. -/
theorem arctanEntropy_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    arctanEntropy μ ν = genGEntropy Real.arctan μ ν := by rfl

/-- On `(0, π / 2)`, `Real.invOnSet Real.arctan (Set.Ioi 0)` equals `Real.tan`. -/
theorem invOnSet_arctan_eq_tan {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.invOnSet Real.arctan (Set.Ioi 0) y = Real.tan y :=
  cg_invOnSet_of_rightInv (Real.arctan_strictMono.strictMonoOn _)
    (Real.tan_pos_of_pos_of_lt_pi_div_two hy.1 hy.2)
    (Real.arctan_tan (by linarith [Real.pi_pos, hy.1]) hy.2)

/-- `Real.arctan ∘ normRnDeriv μ ν` is `μ`-integrable on every finite measure space. -/
theorem integrable_arctan_normRnDeriv {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] : Integrable (fun x ↦ Real.arctan (normRnDeriv μ ν x)) μ :=
  Integrable.of_bound
    (Real.continuous_arctan.measurable.comp (measurable_normRnDeriv μ ν)).aestronglyMeasurable
    (Real.pi / 2) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; have h := Real.arctan_mem_Ioo (normRnDeriv μ ν x)
      exact ⟨h.1.le, h.2.le⟩)

/-- Explicit tangent formula for `arctanEntropy` (Section 3.2). -/
theorem arctanEntropy_eq_tan {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    arctanEntropy μ ν =
      -Real.log (Real.tan ((μ.real Set.univ)⁻¹ * ∫ x, Real.arctan (normRnDeriv μ ν x) ∂μ)) :=
  (arctanEntropy_def μ ν).trans <| cg_genGEntropy_eq_of_Ioo_inv Real.arctan Real.tan (Real.pi / 2)
    Real.continuous_arctan.continuousOn
    (fun t ht ↦ ⟨by simpa only [Real.arctan_zero] using Real.arctan_strictMono ht,
      (Real.arctan_mem_Ioo t).2⟩)
    (fun _ hy ↦ invOnSet_arctan_eq_tan hy) hμν

/-- `Real.arctan` is an admissible entropy generator (Section 3.2). -/
theorem arctan_admissible : AdmissibleGen Real.arctan := by
  refine cg_admissible_of_inv_deriv (fun t ↦ Real.arctan t⁻¹) (fun t ↦ -(1 + t ^ 2)⁻¹)
    (Real.arctan_strictMono.strictMonoOn _) (fun _ _ ↦ rfl) (fun t ht ↦ ?_)
    (fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_)
  · simpa only [Function.comp_def] using
      ((Real.hasDerivAt_arctan' t⁻¹).comp t (hasDerivAt_inv ht.ne')).congr_deriv
        (by field_simp [ht.ne']; ring)
  · rw [Set.mem_Ioi] at ht₁ ht₂; rw [neg_lt_neg_iff]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- `arctanEntropy` satisfies Postulate A on all nonzero finite reference pairs `μ ≪ ν`. -/
theorem arctanEntropy_postulateA : PostulateA arctanEntropy.{u} :=
  cg_postulateA_of_bounded Real.arctan (fun μ ν ↦ arctanEntropy_def μ ν)
    Real.continuous_arctan.continuousOn (Or.inl (Real.arctan_strictMono.strictMonoOn _))
    arctan_admissible (Real.pi / 2)
    fun t _ ↦ by rw [abs_le]; have h := Real.arctan_mem_Ioo t; exact ⟨h.1.le, h.2.le⟩

/-- Density-ratio weight `w_arctan(t) = t / (1 + t^2)`, bounded by `1 / 2` and vanishing at
`∞` and `0⁺` (Section 3.2). -/
theorem arctan_weight_bounds :
    (∀ t > 0, entropyWeight Real.arctan t = t / (1 + t ^ 2) ∧ entropyWeight Real.arctan t ≤ 1 / 2) ∧
      Tendsto (entropyWeight Real.arctan) atTop (𝓝 0) ∧
      Tendsto (entropyWeight Real.arctan) (𝓝[>] 0) (𝓝 0) := by
  have hw_eq : ∀ t > 0, entropyWeight Real.arctan t = t / (1 + t ^ 2) := fun t _ ↦ by
    rw [entropyWeight_def, (Real.hasDerivAt_arctan' t).deriv, abs_of_pos (by positivity),
      div_eq_mul_inv]
  have h_lim : Tendsto (fun t : ℝ ↦ t / (1 + t ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t / (1 + t ^ 2)) :=
      continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun _ ↦ by positivity
    simpa only [zero_div] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨fun t ht ↦ ⟨hw_eq t ht,
      by rw [hw_eq t ht, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (t - 1)]⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
      (eventually_gt_atTop 0 |>.mono fun t ht ↦ by rw [hw_eq t ht]; positivity)
      (eventually_gt_atTop 0 |>.mono fun t ht ↦ by
        rw [hw_eq t ht, div_le_iff₀ (by positivity), mul_comm t⁻¹]
        calc t = t ^ 2 * t⁻¹ := by rw [sq, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
          _ ≤ (1 + t ^ 2) * t⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr ht).le),
    h_lim.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hw_eq t ht).symm)⟩

/-! ### 3. Positive-Kernel Construction, Laplace Transform, and Dirac Scale -/

/-- Integral kernel transform `g_Λ(t) := ∫ s, K s t ∂Λ` (`prop:kernel-construction`). -/
noncomputable def kernelTransform {S : Type*} [MeasurableSpace S] (K : S → ℝ → ℝ)
    (Λ : Measure S) (t : ℝ) : ℝ := ∫ s, K s t ∂Λ

/-- Definitional expansion of `kernelTransform`. -/
theorem kernelTransform_def {S : Type*} [MeasurableSpace S] (K : S → ℝ → ℝ) (Λ : Measure S)
    (t : ℝ) : kernelTransform K Λ t = ∫ s, K s t ∂Λ := by rfl

/-- **Corollary `prop:kernel-construction`**: differentiation under the integral sign with both
integrals positive (resp. negative) yields an increasing (resp. decreasing) admissible generator. -/
theorem prop_kernel_construction {S : Type*} [MeasurableSpace S]
    (Λ : Measure S) (K K₁ K₂ : S → ℝ → ℝ)
    (hK₁ : ∀ t > 0, HasDerivAt (kernelTransform K Λ) (∫ s, K₁ s t ∂Λ) t)
    (hK₂ : ∀ t > 0, HasDerivAt (fun u ↦ ∫ s, K₁ s u ∂Λ) (∫ s, K₂ s t ∂Λ) t) :
    ((∀ t > 0, 0 < ∫ s, K₁ s t ∂Λ ∧ 0 < ∫ s, (2 * K₁ s t + t * K₂ s t) ∂Λ) →
      StrictMonoOn (kernelTransform K Λ) (Set.Ioi 0) ∧ AdmissibleGen (kernelTransform K Λ)) ∧
    ((∀ t > 0, ∫ s, K₁ s t ∂Λ < 0 ∧ ∫ s, (2 * K₁ s t + t * K₂ s t) ∂Λ < 0) →
      StrictAntiOn (kernelTransform K Λ) (Set.Ioi 0) ∧ AdmissibleGen (kernelTransform K Λ)) := by
  have hg_cont : ContinuousOn (kernelTransform K Λ) (Set.Ioi 0) :=
    fun t ht ↦ (hK₁ t ht).continuousAt.continuousWithinAt
  have h_ev : ∀ t > (0 : ℝ), deriv (kernelTransform K Λ) =ᶠ[𝓝 t] fun u ↦ ∫ s, K₁ s u ∂Λ :=
    fun t ht ↦ eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦ (hK₁ u hu).deriv
  have hg_diff : ∀ t > (0 : ℝ), DifferentiableAt ℝ (kernelTransform K Λ) t ∧
      DifferentiableAt ℝ (deriv (kernelTransform K Λ)) t := fun t ht ↦
    ⟨(hK₁ t ht).differentiableAt, (hK₂ t ht).differentiableAt.congr_of_eventuallyEq (h_ev t ht)⟩
  have h_eq : ∀ t > (0 : ℝ), ∫ s, K₁ s t ∂Λ ≠ 0 →
      ∫ s, (2 * K₁ s t + t * K₂ s t) ∂Λ ≠ 0 →
      ∫ s, (2 * K₁ s t + t * K₂ s t) ∂Λ =
        2 * deriv (kernelTransform K Λ) t + t * deriv (deriv (kernelTransform K Λ)) t := by
    intro t ht h1 hsum
    have hi1 := cg_integrable_of_integral_ne_zero h1
    have hitk : Integrable (fun s ↦ t * K₂ s t) Λ :=
      ((cg_integrable_of_integral_ne_zero hsum).sub (hi1.const_mul 2)).congr
        (Eventually.of_forall fun _ ↦ by simp)
    have hi2 : Integrable (fun s ↦ K₂ s t) Λ := (hitk.const_mul t⁻¹).congr
      (Eventually.of_forall fun s ↦ by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul])
    rw [integral_add (hi1.const_mul 2) (hi2.const_mul t), integral_const_mul, integral_const_mul,
      (hK₁ t ht).deriv, (h_ev t ht).deriv_eq, (hK₂ t ht).deriv]
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hmono : StrictMonoOn (kernelTransform K Λ) (Set.Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0) hg_cont fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hK₁ t ht).deriv]; exact (hpos t ht).1
    exact ⟨hmono, (admissibleGen_iff_ite (Or.inl hmono)).mpr
      (differential_admissibility_criterion _ (Or.inl hmono) hg_diff fun t ht ↦ by
        rw [generatorSign_of_strictMonoOn hmono, one_mul,
          ← h_eq t ht (hpos t ht).1.ne' (hpos t ht).2.ne']; exact (hpos t ht).2)⟩
  · have hanti : StrictAntiOn (kernelTransform K Λ) (Set.Ioi 0) :=
      strictAntiOn_of_deriv_neg (convex_Ioi 0) hg_cont fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hK₁ t ht).deriv]; exact (hneg t ht).1
    exact ⟨hanti, (admissibleGen_iff_ite (Or.inr hanti)).mpr
      (differential_admissibility_criterion _ (Or.inr hanti) hg_diff fun t ht ↦ by
        rw [generatorSign_of_strictAntiOn hanti, ← h_eq t ht (hneg t ht).1.ne (hneg t ht).2.ne]
        linarith [(hneg t ht).2])⟩

/-- Dominated-differentiation version of `prop_kernel_construction`. -/
theorem prop_kernel_construction_of_dominated {S : Type*} [MeasurableSpace S]
    (Λ : Measure S) (K K₁ K₂ : S → ℝ → ℝ)
    (hK_meas : ∀ t > 0, AEStronglyMeasurable (fun s ↦ K s t) Λ)
    (hK_int : ∀ t > 0, Integrable (fun s ↦ K s t) Λ)
    (hK₁_meas : ∀ t > 0, AEStronglyMeasurable (fun s ↦ K₁ s t) Λ)
    (hK₁_deriv : ∀ᵐ s ∂Λ, ∀ t > 0, HasDerivAt (K s) (K₁ s t) t)
    (hK₂_deriv : ∀ᵐ s ∂Λ, ∀ t > 0, HasDerivAt (K₁ s) (K₂ s t) t)
    (h_dom : ∀ t₀ > 0, ∃ u ∈ 𝓝 t₀, ∃ bound₁ bound₂ : S → ℝ,
      Integrable bound₁ Λ ∧ Integrable bound₂ Λ ∧
      ∀ᵐ s ∂Λ, ∀ t ∈ u, ‖K₁ s t‖ ≤ bound₁ s ∧ ‖K₂ s t‖ ≤ bound₂ s) :
    ((∀ t > 0, 0 < ∫ s, K₁ s t ∂Λ ∧ 0 < ∫ s, (2 * K₁ s t + t * K₂ s t) ∂Λ) →
      StrictMonoOn (kernelTransform K Λ) (Set.Ioi 0) ∧ AdmissibleGen (kernelTransform K Λ)) ∧
    ((∀ t > 0, ∫ s, K₁ s t ∂Λ < 0 ∧ ∫ s, (2 * K₁ s t + t * K₂ s t) ∂Λ < 0) →
      StrictAntiOn (kernelTransform K Λ) (Set.Ioi 0) ∧ AdmissibleGen (kernelTransform K Λ)) := by
  have hdiff₁ : ∀ t₀ > (0 : ℝ), Integrable (fun s ↦ K₁ s t₀) Λ ∧
      HasDerivAt (kernelTransform K Λ) (∫ s, K₁ s t₀ ∂Λ) t₀ := fun t₀ ht₀ ↦ by
    obtain ⟨u, hu, b₁, _, hb₁_int, _, hbd⟩ := h_dom t₀ ht₀
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Filter.inter_mem hu (Ioi_mem_nhds ht₀))
      (eventually_of_mem (Ioi_mem_nhds ht₀) fun t ht ↦ hK_meas t ht) (hK_int t₀ ht₀)
      (hK₁_meas t₀ ht₀) (hbd.mono fun s hs t ht ↦ (hs t ht.1).1) hb₁_int
      (hK₁_deriv.mono fun s hs t ht ↦ hs t ht.2)
  refine prop_kernel_construction Λ K K₁ K₂ (fun t ht ↦ (hdiff₁ t ht).2) fun t₀ ht₀ ↦ ?_
  obtain ⟨u, hu, _, b₂, _, hb₂_int, hbd⟩ := h_dom t₀ ht₀
  have hK₂_meas : AEStronglyMeasurable (fun s ↦ K₂ s t₀) Λ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ ↦ (((hK₁_meas (t₀ + (n + 1 : ℝ)⁻¹) (by positivity)).sub
        (hK₁_meas t₀ ht₀)).const_smul (n + 1 : ℝ))) ?_
    filter_upwards [hK₂_deriv] with s hs
    have h_inv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity))
    simpa only [Function.comp_def, inv_inv, Pi.smul_apply, Pi.sub_apply] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (hs t₀ ht₀)).comp h_inv
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Filter.inter_mem hu (Ioi_mem_nhds ht₀))
    (eventually_of_mem (Ioi_mem_nhds ht₀) fun t ht ↦ hK₁_meas t ht)
    (hdiff₁ t₀ ht₀).1 hK₂_meas (hbd.mono fun s hs t ht ↦ (hs t ht.1).2) hb₂_int
    (hK₂_deriv.mono fun s hs t ht ↦ hs t ht.2)).2

/-- Laplace-transform entropy generator `g_Λ(t) := ∫ s, exp(-s/t) ∂Λ` (Section 3.2). -/
noncomputable def laplaceKernelGen (Λ : Measure ℝ) (t : ℝ) : ℝ :=
  kernelTransform (fun s u ↦ Real.exp (-s / u)) Λ t

/-- Definitional expansion of `laplaceKernelGen`. -/
theorem laplaceKernelGen_def (Λ : Measure ℝ) (t : ℝ) :
    laplaceKernelGen Λ t = ∫ s, Real.exp (-s / t) ∂Λ := by rfl

private lemma laplaceKernelGen_integrable (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (hΛ_nonneg : Λ (Set.Iio 0) = 0) {t : ℝ} (ht : 0 < t) :
    Integrable (fun s ↦ Real.exp (-s / t)) Λ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (Real.continuous_exp.comp (continuous_neg.div_const t)).measurable.aestronglyMeasurable
    ((by rw [ae_iff]; simp only [not_le]; exact hΛ_nonneg : ∀ᵐ s ∂Λ, 0 ≤ s).mono fun s hs ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht.le)

private lemma laplaceKernelGen_continuousOn (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (hΛ_nonneg : Λ (Set.Iio 0) = 0) : ContinuousOn (laplaceKernelGen Λ) (Set.Ioi 0) := fun t ht ↦
  tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (eventually_of_mem self_mem_nhdsWithin fun u _ ↦
      (Real.continuous_exp.comp (continuous_neg.div_const u)).measurable.aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦
      (by rw [ae_iff]; simp only [not_le]; exact hΛ_nonneg : ∀ᵐ s ∂Λ, 0 ≤ s).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hu.le)
    (integrable_const _) ((by rw [ae_iff]; simp only [not_le]; exact hΛ_nonneg :
      ∀ᵐ s ∂Λ, 0 ≤ s).mono fun _ _ ↦ (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div continuousAt_id ht.ne')).continuousWithinAt)

private lemma laplaceKernelGen_mono_and_adm (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (hΛ_nonneg : Λ (Set.Iio 0) = 0) (hΛ_pos : 0 < Λ (Set.Ioi 0)) :
    StrictMonoOn (laplaceKernelGen Λ) (Set.Ioi 0) ∧ AdmissibleGen (laplaceKernelGen Λ) := by
  let K : ℝ → ℝ → ℝ := fun s t ↦ Real.exp (-s / t)
  let K₁ : ℝ → ℝ → ℝ := fun s t ↦ (s / t ^ 2) * Real.exp (-s / t)
  let K₂ : ℝ → ℝ → ℝ := fun s t ↦ ((s ^ 2 - 2 * s * t) / t ^ 4) * Real.exp (-s / t)
  have h_nn : ∀ᵐ s ∂Λ, 0 ≤ s := by rw [ae_iff]; simp only [not_le]; exact hΛ_nonneg
  have hK₁_m : ∀ t > 0, AEStronglyMeasurable (fun s ↦ K₁ s t) Λ := fun t _ ↦
    (by fun_prop : Measurable (fun s ↦ K₁ s t)).aestronglyMeasurable
  have hK₁_d : ∀ s t : ℝ, 0 < t → HasDerivAt (K s) (K₁ s t) t := fun s t ht ↦ by
    simpa only [K₁, mul_comm] using (cg_hasDerivAt_neg_div s ht.ne').exp
  have h_dom : ∀ t₀ > 0, ∃ u ∈ 𝓝 t₀, ∃ bound₁ bound₂ : ℝ → ℝ,
      Integrable bound₁ Λ ∧ Integrable bound₂ Λ ∧
      ∀ᵐ s ∂Λ, ∀ t ∈ u, ‖K₁ s t‖ ≤ bound₁ s ∧ ‖K₂ s t‖ ≤ bound₂ s := fun t₀ ht₀ ↦ by
    refine ⟨Set.Ioo (t₀ / 2) (2 * t₀), Ioo_mem_nhds (by linarith) (by linarith),
      fun _ ↦ (t₀ / 2)⁻¹, fun _ ↦ 6 * (t₀ / 2)⁻¹ ^ 2, integrable_const _, integrable_const _, ?_⟩
    filter_upwards [h_nn] with s hs t ht
    have htp : 0 < t := lt_trans (by positivity) ht.1
    have hsq : t⁻¹ ^ 2 ≤ (t₀ / 2)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_pos.mpr htp).le (inv_anti₀ (by positivity) ht.1.le) 2
    set w := s / t; have hwn : 0 ≤ w := div_nonneg hs htp.le
    have h1n : 0 ≤ w * Real.exp (-w) := mul_nonneg hwn (Real.exp_pos _).le
    have h2n : 0 ≤ w ^ 2 * Real.exp (-w) := mul_nonneg (sq_nonneg w) (Real.exp_pos _).le
    refine ⟨?_, ?_⟩
    · rw [show K₁ s t = t⁻¹ * (w * Real.exp (-w)) by dsimp only [K₁, w]; rw [neg_div]; ring,
        Real.norm_of_nonneg (mul_nonneg (inv_pos.mpr htp).le h1n)]
      exact (mul_le_of_le_one_right (inv_pos.mpr htp).le cg_exp_neg_mul_le_one).trans
        (inv_anti₀ (by positivity) ht.1.le)
    · rw [show K₂ s t = t⁻¹ ^ 2 * (w ^ 2 * Real.exp (-w)) - 2 * t⁻¹ ^ 2 * (w * Real.exp (-w)) by
        dsimp only [K₂, w]; rw [neg_div]; field_simp [htp.ne'], Real.norm_eq_abs]
      calc |t⁻¹ ^ 2 * (w ^ 2 * Real.exp (-w)) - 2 * t⁻¹ ^ 2 * (w * Real.exp (-w))|
          ≤ t⁻¹ ^ 2 * (w ^ 2 * Real.exp (-w)) + 2 * t⁻¹ ^ 2 * (w * Real.exp (-w)) := by
            refine (abs_sub _ _).trans_eq ?_
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) h2n),
              abs_of_nonneg (mul_nonneg (by positivity) h1n)]
        _ ≤ 6 * (t₀ / 2)⁻¹ ^ 2 := by
            nlinarith [mul_le_mul hsq (cg_sq_mul_exp_neg_le_four_nonneg hwn) h2n
                (sq_nonneg (t₀ / 2)⁻¹),
              mul_le_mul hsq cg_exp_neg_mul_le_one h1n (sq_nonneg (t₀ / 2)⁻¹)]
  refine (prop_kernel_construction_of_dominated Λ K K₁ K₂
    (fun t _ ↦ (by fun_prop : Measurable (fun s ↦ K s t)).aestronglyMeasurable)
    (fun _ ht ↦ laplaceKernelGen_integrable Λ hΛ_nonneg ht) hK₁_m
    (Eventually.of_forall hK₁_d) (Eventually.of_forall fun s t ht ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ s / u ^ 2) (-2 * s / t ^ 3) t := by
        convert ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).const_mul s using 1
        · ext u; simp [div_eq_mul_inv]
        · field_simp [ht.ne']; ring
      convert h1.mul (hK₁_d s t ht) using 1; dsimp only [K, K₁, K₂]; field_simp [ht.ne']; ring)
    h_dom).1 fun t ht ↦ ?_
  have h1_int : Integrable (fun s ↦ K₁ s t) Λ :=
    Integrable.mono' (integrable_const t⁻¹) (hK₁_m t ht) (h_nn.mono fun s hs ↦ by
      rw [show K₁ s t = t⁻¹ * ((s / t) * Real.exp (-(s / t))) by
          dsimp only [K₁]; rw [neg_div]; ring,
        Real.norm_of_nonneg (mul_nonneg (inv_pos.mpr ht).le
          (mul_nonneg (div_nonneg hs ht.le) (Real.exp_pos _).le))]
      exact mul_le_of_le_one_right (inv_pos.mpr ht).le cg_exp_neg_mul_le_one)
  have hcomb : (fun s ↦ 2 * K₁ s t + t * K₂ s t) = fun s ↦ (s ^ 2 / t ^ 3) * Real.exp (-s / t) := by
    ext s; dsimp only [K₁, K₂]; field_simp [ht.ne']; ring
  have h2_int : Integrable (fun s ↦ (s ^ 2 / t ^ 3) * Real.exp (-s / t)) Λ := by
    refine Integrable.mono' (integrable_const (4 * t⁻¹)) ?_ (h_nn.mono fun s hs ↦ by
      rw [show (s ^ 2 / t ^ 3) * Real.exp (-s / t) = t⁻¹ * ((s / t) ^ 2 * Real.exp (-(s / t))) by
          rw [neg_div]; ring,
        Real.norm_of_nonneg (mul_nonneg (inv_pos.mpr ht).le
          (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)), mul_comm 4 t⁻¹]
      exact mul_le_mul_of_nonneg_left (cg_sq_mul_exp_neg_le_four_nonneg (div_nonneg hs ht.le))
        (inv_pos.mpr ht).le)
    rw [← hcomb]; exact (hK₁_m t ht).const_mul 2 |>.add
      ((by fun_prop : Measurable (fun s ↦ K₂ s t)).aestronglyMeasurable.const_mul t)
  refine ⟨(integral_pos_iff_support_of_nonneg_ae (h_nn.mono fun s hs ↦
        mul_nonneg (div_nonneg hs (sq_nonneg t)) (Real.exp_pos _).le) h1_int).mpr
      (hΛ_pos.trans_le (measure_mono fun s hs ↦
        (mul_pos (div_pos hs (sq_pos_of_pos ht)) (Real.exp_pos _)).ne')), ?_⟩
  rw [hcomb]
  exact (integral_pos_iff_support_of_nonneg_ae (h_nn.mono fun s _ ↦
      mul_nonneg (div_nonneg (sq_nonneg s) (pow_pos ht 3).le) (Real.exp_pos _).le) h2_int).mpr
    (hΛ_pos.trans_le (measure_mono fun s hs ↦
      (mul_pos (div_pos (sq_pos_of_pos hs) (pow_pos ht 3)) (Real.exp_pos _)).ne'))

/-- For finite `Λ` on `[0, ∞)` with `0 < Λ (0, ∞)`, `laplaceKernelGen Λ` is strictly increasing. -/
theorem laplaceKernelGen_strictMonoOn (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (hΛ_nonneg : Λ (Set.Iio 0) = 0) (hΛ_pos : 0 < Λ (Set.Ioi 0)) :
    StrictMonoOn (laplaceKernelGen Λ) (Set.Ioi 0) :=
  (laplaceKernelGen_mono_and_adm Λ hΛ_nonneg hΛ_pos).1

/-- For finite `Λ` on `[0, ∞)` with `0 < Λ (0, ∞)`, `laplaceKernelGen Λ` is admissible. -/
theorem laplaceKernelGen_admissible (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (hΛ_nonneg : Λ (Set.Iio 0) = 0) (hΛ_pos : 0 < Λ (Set.Ioi 0)) :
    AdmissibleGen (laplaceKernelGen Λ) :=
  (laplaceKernelGen_mono_and_adm Λ hΛ_nonneg hΛ_pos).2

/-- `genGEntropy (laplaceKernelGen Λ)` satisfies Postulate A (Section 3.2). -/
theorem laplaceKernelGen_postulateA (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (hΛ_nonneg : Λ (Set.Iio 0) = 0) (hΛ_pos : 0 < Λ (Set.Ioi 0)) :
    PostulateA (genGEntropy.{u} (laplaceKernelGen Λ)) := by
  have h_ae_nonneg : ∀ᵐ s ∂Λ, 0 ≤ s := by rw [ae_iff]; simp only [not_le]; exact hΛ_nonneg
  refine cg_postulateA_of_bounded (laplaceKernelGen Λ) (fun _ _ ↦ rfl)
    (laplaceKernelGen_continuousOn Λ hΛ_nonneg)
    (Or.inl (laplaceKernelGen_strictMonoOn Λ hΛ_nonneg hΛ_pos))
    (laplaceKernelGen_admissible Λ hΛ_nonneg hΛ_pos) (Λ.real Set.univ) fun t ht ↦ ?_
  rw [laplaceKernelGen_def,
    abs_of_nonneg (integral_nonneg_of_ae (h_ae_nonneg.mono fun _ _ ↦ (Real.exp_pos _).le))]
  exact (integral_mono_ae (laplaceKernelGen_integrable Λ hΛ_nonneg ht) (integrable_const _)
    (h_ae_nonneg.mono fun s hs ↦ Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht.le))).trans_eq (by simp)

/-- Explicit formula for `genGEntropy (laplaceKernelGen Λ)` over `effectiveSupport μ ν`. -/
theorem genGEntropy_laplaceKernelGen (Λ : Measure ℝ) {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    genGEntropy (laplaceKernelGen Λ) μ ν =
      -Real.log (Real.invOnSet (laplaceKernelGen Λ) (Set.Ioi 0)
        ((μ.real Set.univ)⁻¹ * ∫ x in effectiveSupport μ ν,
          (∫ s, Real.exp (-s * μ.real Set.univ / (μ.rnDeriv ν x).toReal) ∂Λ) ∂μ)) := by
  have hrest : μ.restrict (effectiveSupport μ ν) = μ := Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [Measure.rnDeriv_pos hμν, hμν (Measure.rnDeriv_lt_top μ ν)] with x hx0 hxt
    rw [effectiveSupport_def]; exact ENNReal.toReal_pos hx0.ne' hxt.ne)
  rw [genGEntropy_def, quasiArithmeticMean_def, hrest]
  refine congrArg (fun z ↦ -Real.log (Real.invOnSet (laplaceKernelGen Λ) (Set.Ioi 0)
    ((μ.real Set.univ)⁻¹ * z))) (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only; rw [laplaceKernelGen_def]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [normRnDeriv_def, div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc, div_eq_mul_inv,
    neg_mul]

/-- Single-scale Dirac Laplace generator `g_λ(t) = exp (-λ / t)` (Section 3.2, Table 1). -/
noncomputable def diracLaplaceGen (lam t : ℝ) : ℝ := Real.exp (-lam / t)

/-- Definitional expansion of `diracLaplaceGen`. -/
theorem diracLaplaceGen_def (lam t : ℝ) : diracLaplaceGen lam t = Real.exp (-lam / t) := by rfl

/-- `diracLaplaceGen lam` equals `laplaceKernelGen (Measure.dirac lam)`. -/
theorem diracLaplaceGen_eq_laplaceKernelGen (lam t : ℝ) :
    diracLaplaceGen lam t = laplaceKernelGen (Measure.dirac lam) t := by
  rw [laplaceKernelGen_def, diracLaplaceGen_def, integral_dirac]

/-- For `lam > 0`, `diracLaplaceGen lam` is strictly increasing on `(0, ∞)`. -/
theorem diracLaplaceGen_strictMonoOn {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (diracLaplaceGen lam) (Set.Ioi 0) := by
  rw [show diracLaplaceGen lam = laplaceKernelGen (Measure.dirac lam) from
    funext (diracLaplaceGen_eq_laplaceKernelGen lam)]
  exact laplaceKernelGen_strictMonoOn _ (dirac_nonneg_pos hlam).1 (dirac_nonneg_pos hlam).2

/-- For `lam > 0`, `diracLaplaceGen lam` is an admissible entropy generator (Section 3.2). -/
theorem diracLaplaceGen_admissible {lam : ℝ} (hlam : 0 < lam) :
    AdmissibleGen (diracLaplaceGen lam) := by
  rw [show diracLaplaceGen lam = laplaceKernelGen (Measure.dirac lam) from
    funext (diracLaplaceGen_eq_laplaceKernelGen lam)]
  exact laplaceKernelGen_admissible _ (dirac_nonneg_pos hlam).1 (dirac_nonneg_pos hlam).2

/-- For `lam > 0`, `genGEntropy (diracLaplaceGen lam)` satisfies Postulate A (Section 3.2). -/
theorem diracLaplaceGen_postulateA {lam : ℝ} (hlam : 0 < lam) :
    PostulateA (genGEntropy.{u} (diracLaplaceGen lam)) := by
  rw [show diracLaplaceGen lam = laplaceKernelGen (Measure.dirac lam) from
    funext (diracLaplaceGen_eq_laplaceKernelGen lam)]
  exact laplaceKernelGen_postulateA _ (dirac_nonneg_pos hlam).1 (dirac_nonneg_pos hlam).2

private lemma diracLaplaceGen_rightInv {lam : ℝ} (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    0 < -lam / Real.log y ∧ diracLaplaceGen lam (-lam / Real.log y) = y :=
  ⟨div_pos_of_neg_of_neg (neg_lt_zero.mpr hlam) (Real.log_neg hy.1 hy.2),
   by rw [diracLaplaceGen_def, div_div_cancel₀ (neg_ne_zero.mpr hlam.ne'), Real.exp_log hy.1]⟩

/-- For `lam > 0`, `diracLaplaceGen lam '' Set.Ioi 0 = Set.Ioo 0 1`. -/
theorem diracLaplaceGen_image_Ioi {lam : ℝ} (hlam : 0 < lam) :
    diracLaplaceGen lam '' Set.Ioi 0 = Set.Ioo 0 1 :=
  cg_image_Ioi_of_rightInv
    (fun _ ht ↦ ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) ht)⟩)
    (fun _ hy ↦ (diracLaplaceGen_rightInv hlam hy).1)
    (fun _ hy ↦ (diracLaplaceGen_rightInv hlam hy).2)

/-- Explicit inverse of `diracLaplaceGen lam` on `(0, 1)` (Section 3.2). -/
theorem diracLaplaceGen_invOnSet {lam : ℝ} (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    Real.invOnSet (diracLaplaceGen lam) (Set.Ioi 0) y = -lam / Real.log y :=
  cg_invOnSet_of_rightInv (diracLaplaceGen_strictMonoOn hlam)
    (diracLaplaceGen_rightInv hlam hy).1 (diracLaplaceGen_rightInv hlam hy).2

/-- Explicit entropy formula for `genGEntropy (diracLaplaceGen lam)` (Section 3.2, Table 1). -/
theorem genGEntropy_diracLaplaceGen {lam : ℝ} (hlam : 0 < lam)
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    genGEntropy (diracLaplaceGen lam) μ ν =
      Real.log (-lam⁻¹ * Real.log ((μ.real Set.univ)⁻¹ *
        ∫ x, Real.exp (-lam / normRnDeriv μ ν x) ∂μ)) := by
  rw [cg_genGEntropy_eq_of_Ioo_inv (diracLaplaceGen lam) (fun y ↦ -lam / Real.log y) 1
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht))
    (fun _ ht ↦ ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) ht)⟩)
    (fun _ hy ↦ diracLaplaceGen_invOnSet hlam hy) hμν]
  simp only [diracLaplaceGen_def]; rw [← Real.log_inv, inv_div, div_eq_mul_inv]; ring_nf

/-- Derivative weight formula for `diracLaplaceGen lam` (Section 3.2). -/
theorem entropyWeight_diracLaplaceGen (lam : ℝ) {t : ℝ} (ht : t ≠ 0) :
    t * deriv (diracLaplaceGen lam) t = (lam / t) * Real.exp (-lam / t) := by
  rw [show diracLaplaceGen lam = fun u ↦ Real.exp (-lam / u) from rfl,
    (cg_hasDerivAt_neg_div lam ht).exp.deriv]
  field_simp [ht]

/-- Redescending bounds for `w_{g_λ}(t) = (λ/t) exp(-λ/t)` (Section 3.2). -/
theorem entropyWeight_diracLaplaceGen_bounds {lam : ℝ} (hlam : 0 < lam) :
    (∀ t > 0, entropyWeight (diracLaplaceGen lam) t = (lam / t) * Real.exp (-lam / t) ∧
      entropyWeight (diracLaplaceGen lam) t ≤ Real.exp (-1)) ∧
      Tendsto (entropyWeight (diracLaplaceGen lam)) atTop (𝓝 0) ∧
      Tendsto (entropyWeight (diracLaplaceGen lam)) (𝓝[>] 0) (𝓝 0) := by
  have hw_eq : ∀ t > 0, entropyWeight (diracLaplaceGen lam) t =
      (lam / t) * Real.exp (-lam / t) := fun t ht ↦ by
    rw [entropyWeight_def]; conv_lhs => lhs; rw [← abs_of_pos ht]
    rw [← abs_mul, entropyWeight_diracLaplaceGen lam ht.ne',
      abs_of_pos (mul_pos (div_pos hlam ht) (Real.exp_pos _))]
  have h_zero : Tendsto (fun t : ℝ ↦ (4 / lam) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((continuous_const_mul (4 / lam)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨fun t ht ↦ ⟨hw_eq t ht, by rw [hw_eq t ht, neg_div]; exact cg_exp_neg_mul_le_exp_neg_one⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := lam)).div_atTop tendsto_id)
      (eventually_gt_atTop 0 |>.mono fun t ht ↦ by
        rw [hw_eq t ht]; exact mul_nonneg (div_pos hlam ht).le (Real.exp_pos _).le)
      (eventually_gt_atTop 0 |>.mono fun t ht ↦ by
        rw [hw_eq t ht]; exact mul_le_of_le_one_right (div_pos hlam ht).le
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
            ht.le))),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        rw [hw_eq t ht]; exact mul_nonneg (div_pos hlam ht).le (Real.exp_pos _).le)
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        rw [hw_eq t ht, show (lam / t) * Real.exp (-lam / t) =
            ((lam / t) ^ 2 * Real.exp (-(lam / t))) * (t / lam) by
          rw [neg_div]; field_simp [hlam.ne', ht.ne']]
        exact (mul_le_mul_of_nonneg_right
          (cg_sq_mul_exp_neg_le_four_nonneg (div_nonneg hlam.le ht.le))
          (div_pos ht hlam).le).trans_eq (by ring))⟩

/-! ### 4. Table 1 Additional Generators (`tab:additional-generators`) -/

/-- Shifted logarithmic generator `g_a(t) = log (a + t)` (`a ≥ 0`, Table 1). -/
noncomputable def shiftedLogGen (a t : ℝ) : ℝ := Real.log (a + t)

/-- Definitional expansion of `shiftedLogGen`. -/
theorem shiftedLogGen_def (a t : ℝ) : shiftedLogGen a t = Real.log (a + t) := by rfl

private lemma shiftedLogGen_continuousOn {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (shiftedLogGen a) (Set.Ioi 0) :=
  Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun _ ht ↦
    (by linarith [Set.mem_Ioi.mp ht] : a + _ ≠ 0)

/-- For `a ≥ 0`, `shiftedLogGen a` is strictly increasing on `(0, ∞)`. -/
theorem shiftedLogGen_strictMonoOn {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (shiftedLogGen a) (Set.Ioi 0) := fun t₁ ht₁ t₂ _ h12 ↦ by
  rw [Set.mem_Ioi] at ht₁; rw [shiftedLogGen_def, shiftedLogGen_def]
  exact Real.strictMonoOn_log (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
    (by linarith)

/-- For `a ≥ 0`, `shiftedLogGen a` is an admissible entropy generator (Table 1). -/
theorem shiftedLogGen_admissible {a : ℝ} (ha : 0 ≤ a) : AdmissibleGen (shiftedLogGen a) :=
  cg_admissible_of_inv_deriv (fun t ↦ Real.log (a + t⁻¹)) (fun t ↦ -(t * (a * t + 1))⁻¹)
    (shiftedLogGen_strictMonoOn ha) (fun _ _ ↦ rfl)
    (fun t ht ↦ by
      convert ((hasDerivAt_inv ht.ne').const_add a).log (by positivity) using 1
      field_simp [ht.ne', (by positivity : a * t + 1 ≠ 0)])
    (fun t₁ ht₁ t₂ ht₂ h12 ↦ by
      rw [Set.mem_Ioi] at ht₁ ht₂; rw [neg_lt_neg_iff]
      exact inv_strictAnti₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left h12.le ha]))

/-- `genGEntropy (shiftedLogGen a)` satisfies Postulate A on `NaturalGHDomain` (`a ≥ 0`). -/
theorem shiftedLogGen_postulateA {a : ℝ} (ha : 0 ≤ a) :
    PostulateADom (genGEntropy.{u} (shiftedLogGen a)) (NaturalGHDomain.{u} (shiftedLogGen a)) :=
  cg_postulateADom_congr_on
    (((thm_ent_admit (shiftedLogGen a) (fun u ↦ -Real.log u)
      (fun _ ha _ hb hab ↦ neg_lt_neg (Real.strictMonoOn_log ha hb hab))
      (shiftedLogGen_continuousOn ha) (Or.inl (shiftedLogGen_strictMonoOn ha))).out 3 1).mp
      ((admissibleGen_iff_ite (Or.inl (shiftedLogGen_strictMonoOn ha))).mp
        (shiftedLogGen_admissible ha)))
    (fun μ ν _ _ _ _ _ _ ↦ genGEntropy_eq_genGHEntropy _ μ ν) (fun ν _ ↦ naturalGHDomain_self _ ν)

/-- Explicit inverse of `shiftedLogGen a` for `a > 0` on `(log a, ∞)`. -/
theorem shiftedLogGen_invOnSet_of_pos {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : Real.log a < y) :
    Real.invOnSet (shiftedLogGen a) (Set.Ioi 0) y = Real.exp y - a :=
  cg_invOnSet_of_rightInv (shiftedLogGen_strictMonoOn ha.le)
    (by have : a < Real.exp y := by rw [← Real.exp_log ha]; exact Real.exp_lt_exp.mpr hy
        linarith)
    (by rw [shiftedLogGen_def, show a + (Real.exp y - a) = Real.exp y by ring, Real.log_exp])

/-- Explicit inverse of `shiftedLogGen 0` on `ℝ`. -/
theorem shiftedLogGen_invOnSet_zero (y : ℝ) :
    Real.invOnSet (shiftedLogGen 0) (Set.Ioi 0) y = Real.exp y :=
  cg_invOnSet_of_rightInv (shiftedLogGen_strictMonoOn le_rfl) (Real.exp_pos y)
    (by rw [shiftedLogGen_def, zero_add, Real.log_exp])

/-- Explicit entropy formula for `genGEntropy (shiftedLogGen a)` (Table 1). -/
theorem genGEntropy_shiftedLogGen {a : ℝ} (ha : 0 ≤ a)
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ Real.log (a + normRnDeriv μ ν x)) μ) :
    genGEntropy (shiftedLogGen a) μ ν =
      -Real.log (Real.exp ((μ.real Set.univ)⁻¹ *
        ∫ x, Real.log (a + normRnDeriv μ ν x) ∂μ) - a) := by
  rcases integral_div_measure_mem_image (convex_Ioi 0) (shiftedLogGen_continuousOn ha)
      (ae_normRnDeriv_pos hμν) hint with ⟨t, ht, ht_eq⟩
  simp_rw [← shiftedLogGen_def a]
  rw [genGEntropy_def, quasiArithmeticMean_def, ← ht_eq,
    Real.invOnSet_apply_of_injOn (shiftedLogGen_strictMonoOn ha).injOn ht,
    shiftedLogGen_def, Real.exp_log (by linarith [Set.mem_Ioi.mp ht]), add_sub_cancel_left]

/-- At `a = 0`, `genGEntropy (shiftedLogGen 0)` equals Shannon entropy (Table 1). -/
theorem genGEntropy_shiftedLogGen_zero {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν) :
    genGEntropy (shiftedLogGen 0) μ ν = shannonEntropy μ ν := by
  rw [show shiftedLogGen 0 = Real.log from funext fun t ↦ by rw [shiftedLogGen_def, zero_add],
    shannonEntropy_eq_genGEntropy_log hμν hint]

/-- After affine normalization at `1`, `shiftedLogGen a` converges to `t - 1` as `a → ∞`. -/
theorem tendsto_shiftedLogGen_normalized_atTop (t : ℝ) :
    Tendsto (fun a : ℝ ↦ (shiftedLogGen a t - shiftedLogGen a 1) / deriv (shiftedLogGen a) 1)
      atTop (𝓝 (t - 1)) := by
  have h_ev : ∀ᶠ a in atTop, 0 < a + t ∧ 0 < a + 1 ∧ 0 < 1 + (t - 1) / (a + 1) := by
    filter_upwards [eventually_gt_atTop (max 0 (-t))] with a ha
    have hat : 0 < a + t := by linarith [(le_max_right 0 (-t)).trans_lt ha]
    have ha1 : 0 < a + 1 := by linarith [(le_max_left 0 (-t)).trans_lt ha]
    exact ⟨hat, ha1, by
      rw [show 1 + (t - 1) / (a + 1) = (a + t) / (a + 1) by field_simp [ha1.ne']; ring]
      exact div_pos hat ha1⟩
  have h_eq : (fun a : ℝ ↦ (shiftedLogGen a t - shiftedLogGen a 1) / deriv (shiftedLogGen a) 1)
      =ᶠ[atTop] fun a : ℝ ↦ (a + 1) * Real.log (1 + (t - 1) / (a + 1)) :=
    h_ev.mono fun a ⟨hat, ha1, _⟩ ↦ by
      have hd : deriv (shiftedLogGen a) 1 = (a + 1)⁻¹ := by
        rw [show shiftedLogGen a = fun y ↦ Real.log (a + y) from funext (shiftedLogGen_def a)]
        simpa only [one_div] using (((hasDerivAt_id' (1 : ℝ)).const_add a).log ha1.ne').deriv
      have hlog : Real.log (a + t) - Real.log (a + 1) = Real.log (1 + (t - 1) / (a + 1)) := by
        rw [← Real.log_div hat.ne' ha1.ne']; congr 1; field_simp [ha1.ne']; ring
      dsimp only; rw [shiftedLogGen_def, shiftedLogGen_def, hd, hlog, div_inv_eq_mul, mul_comm]
  have h_den : Tendsto (fun a : ℝ ↦ 1 + (t - 1) / (a + 1)) atTop (𝓝 1) := by
    simpa only [id_eq, add_zero] using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := t - 1)).div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
  have h_lb : Tendsto (fun a : ℝ ↦ (t - 1) / (1 + (t - 1) / (a + 1))) atTop (𝓝 (t - 1)) := by
    simpa only [div_eq_mul_inv, inv_one, mul_one] using
      (tendsto_const_nhds (x := t - 1)).mul (h_den.inv₀ one_ne_zero)
  refine Tendsto.congr' h_eq.symm
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lb tendsto_const_nhds
      (h_ev.mono fun a ⟨hat, ha1, hpos⟩ ↦ by
        rw [show (t - 1) / (1 + (t - 1) / (a + 1)) = (a + 1) * (1 - (1 + (t - 1) / (a + 1))⁻¹) by
          field_simp [ha1.ne', hat.ne', hpos.ne']; ring]
        exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hpos) ha1.le)
      (h_ev.mono fun a ⟨_, ha1, hpos⟩ ↦
        (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hpos).trans_eq
          (add_sub_cancel_left 1 _)) ha1.le).trans_eq (by field_simp [ha1.ne'])))

/-- Reflected softplus generator `g_λ(t) = log (1 + exp (-λ / t))` (`λ > 0`, Table 1). -/
noncomputable def reflectedSoftplusGen (lam t : ℝ) : ℝ := Real.log (1 + Real.exp (-lam / t))

/-- Definitional expansion of `reflectedSoftplusGen`. -/
theorem reflectedSoftplusGen_def (lam t : ℝ) :
    reflectedSoftplusGen lam t = Real.log (1 + Real.exp (-lam / t)) := by rfl

private lemma reflectedSoftplusGen_continuousOn (lam : ℝ) :
    ContinuousOn (reflectedSoftplusGen lam) (Set.Ioi 0) :=
  Real.continuousOn_log.comp (continuousOn_const.add (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht)))
    fun _ _ ↦ (by positivity : (0 : ℝ) < _).ne'

private lemma reflectedSoftplusGen_mem_Ioo {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    reflectedSoftplusGen lam t ∈ Set.Ioo 0 (Real.log 2) :=
  ⟨Real.log_pos (by linarith [Real.exp_pos (-lam / t)]), Real.log_lt_log (by positivity)
    (by linarith [Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) ht)])⟩

/-- For `lam > 0`, `reflectedSoftplusGen lam` is strictly increasing on `(0, ∞)`. -/
theorem reflectedSoftplusGen_strictMonoOn {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (reflectedSoftplusGen lam) (Set.Ioi 0) := fun t₁ ht₁ t₂ _ h12 ↦ by
  rw [reflectedSoftplusGen_def, reflectedSoftplusGen_def]
  have hexp : Real.exp (-lam / t₁) < Real.exp (-lam / t₂) := by
    rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hlam (Set.mem_Ioi.mp ht₁) h12
  exact Real.log_lt_log (by positivity) (by linarith)

/-- For `lam > 0`, `reflectedSoftplusGen lam` is an admissible entropy generator (Table 1). -/
theorem reflectedSoftplusGen_admissible {lam : ℝ} (hlam : 0 < lam) :
    AdmissibleGen (reflectedSoftplusGen lam) :=
  cg_admissible_of_inv_deriv (fun t ↦ Real.log (1 + Real.exp (-lam * t)))
    (fun t ↦ -lam / (Real.exp (lam * t) + 1)) (reflectedSoftplusGen_strictMonoOn hlam)
    (fun t _ ↦ by rw [reflectedSoftplusGen_def, div_inv_eq_mul])
    (fun t _ ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-lam)
      convert (hl.exp.const_add 1).log (by positivity) using 1
      rw [show Real.exp (-lam * t) = (Real.exp (lam * t))⁻¹ by rw [← Real.exp_neg, neg_mul]]
      field_simp [(Real.exp_pos (lam * t)).ne'])
    (fun t₁ _ t₂ _ h12 ↦ by
      dsimp only; rw [neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left hlam (by positivity)
        (by linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h12 hlam)]))

/-- For `lam > 0`, `genGEntropy (reflectedSoftplusGen lam)` satisfies Postulate A (Table 1). -/
theorem reflectedSoftplusGen_postulateA {lam : ℝ} (hlam : 0 < lam) :
    PostulateA (genGEntropy.{u} (reflectedSoftplusGen lam)) :=
  cg_postulateA_of_Ioo (reflectedSoftplusGen lam) (Real.log 2)
    (reflectedSoftplusGen_continuousOn lam) (Or.inl (reflectedSoftplusGen_strictMonoOn hlam))
    (reflectedSoftplusGen_admissible hlam) fun _ ht ↦ reflectedSoftplusGen_mem_Ioo hlam ht

private lemma reflectedSoftplusGen_rightInv {lam : ℝ} (hlam : 0 < lam) {y : ℝ}
    (hy : y ∈ Set.Ioo 0 (Real.log 2)) :
    0 < -lam / Real.log (Real.exp y - 1) ∧
      reflectedSoftplusGen lam (-lam / Real.log (Real.exp y - 1)) = y := by
  have he1 := Real.one_lt_exp_iff.mpr hy.1
  have he2 : Real.exp y < 2 := by rw [← Real.exp_log two_pos]; exact Real.exp_lt_exp.mpr hy.2
  refine ⟨div_pos_of_neg_of_neg (neg_lt_zero.mpr hlam) (Real.log_neg (by linarith) (by linarith)),
    ?_⟩
  rw [reflectedSoftplusGen_def, div_div_cancel₀ (neg_ne_zero.mpr hlam.ne'),
    Real.exp_log (by linarith), add_sub_cancel, Real.log_exp]

/-- For `lam > 0`, `reflectedSoftplusGen lam '' Set.Ioi 0 = Set.Ioo 0 (Real.log 2)`. -/
theorem reflectedSoftplusGen_image_Ioi {lam : ℝ} (hlam : 0 < lam) :
    reflectedSoftplusGen lam '' Set.Ioi 0 = Set.Ioo 0 (Real.log 2) :=
  cg_image_Ioi_of_rightInv (fun _ ht ↦ reflectedSoftplusGen_mem_Ioo hlam ht)
    (fun _ hy ↦ (reflectedSoftplusGen_rightInv hlam hy).1)
    (fun _ hy ↦ (reflectedSoftplusGen_rightInv hlam hy).2)

/-- Explicit inverse of `reflectedSoftplusGen lam` on `(0, log 2)` (Table 1). -/
theorem reflectedSoftplusGen_invOnSet {lam : ℝ} (hlam : 0 < lam)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.log 2)) :
    Real.invOnSet (reflectedSoftplusGen lam) (Set.Ioi 0) y = -lam / Real.log (Real.exp y - 1) :=
  cg_invOnSet_of_rightInv (reflectedSoftplusGen_strictMonoOn hlam)
    (reflectedSoftplusGen_rightInv hlam hy).1 (reflectedSoftplusGen_rightInv hlam hy).2

/-- Explicit entropy formula for `genGEntropy (reflectedSoftplusGen lam)` (Table 1). -/
theorem genGEntropy_reflectedSoftplusGen {lam : ℝ} (hlam : 0 < lam)
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    let m := (μ.real Set.univ)⁻¹ * ∫ x, Real.log (1 + Real.exp (-lam / normRnDeriv μ ν x)) ∂μ
    genGEntropy (reflectedSoftplusGen lam) μ ν = Real.log (-lam⁻¹ * Real.log (Real.exp m - 1)) := by
  rw [cg_genGEntropy_eq_of_Ioo_inv (reflectedSoftplusGen lam)
    (fun y ↦ -lam / Real.log (Real.exp y - 1)) (Real.log 2) (reflectedSoftplusGen_continuousOn lam)
    (fun _ ht ↦ reflectedSoftplusGen_mem_Ioo hlam ht)
    (fun _ hy ↦ reflectedSoftplusGen_invOnSet hlam hy) hμν]
  dsimp only; simp only [reflectedSoftplusGen_def]
  rw [← Real.log_inv, inv_div, div_eq_mul_inv]; ring_nf

/-- Square-root generator `g_ε(t) = √(t⁻² + ε²) - t⁻¹` (`ε > 0`, Table 1). -/
noncomputable def sqrtDiffGen (eps t : ℝ) : ℝ := Real.sqrt (t⁻¹ ^ 2 + eps ^ 2) - t⁻¹

/-- Definitional expansion of `sqrtDiffGen`. -/
theorem sqrtDiffGen_def (eps t : ℝ) :
    sqrtDiffGen eps t = Real.sqrt (t⁻¹ ^ 2 + eps ^ 2) - t⁻¹ := by rfl

private lemma sqrtDiffGen_eq_div {eps t : ℝ} (ht : 0 < t) :
    sqrtDiffGen eps t = eps ^ 2 / (Real.sqrt (t⁻¹ ^ 2 + eps ^ 2) + t⁻¹) := by
  rw [sqrtDiffGen_def,
    eq_div_iff (add_pos (Real.sqrt_pos.mpr (by positivity)) (inv_pos.mpr ht)).ne']
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ t⁻¹ ^ 2 + eps ^ 2)]

private lemma sqrtDiffGen_continuousOn (eps : ℝ) : ContinuousOn (sqrtDiffGen eps) (Set.Ioi 0) :=
  (Real.continuous_sqrt.comp_continuousOn
    (((continuousOn_inv₀.mono fun _ ht ↦ ne_of_gt ht).pow 2).add continuousOn_const)).sub
    (continuousOn_inv₀.mono fun _ ht ↦ ne_of_gt ht)

private lemma sqrtDiffGen_mem_Ioo {eps : ℝ} (heps : 0 < eps) {t : ℝ} (ht : 0 < t) :
    sqrtDiffGen eps t ∈ Set.Ioo 0 eps := by
  rw [sqrtDiffGen_eq_div ht]
  have hs : eps < Real.sqrt (t⁻¹ ^ 2 + eps ^ 2) :=
    (Real.sqrt_sq heps.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left _ (sq_pos_of_pos (inv_pos.mpr ht))))
  have hden : eps < Real.sqrt (t⁻¹ ^ 2 + eps ^ 2) + t⁻¹ := by linarith [inv_pos.mpr ht]
  exact ⟨div_pos (sq_pos_of_pos heps) (by linarith),
    (div_lt_div_of_pos_left (sq_pos_of_pos heps) heps hden).trans_eq (by field_simp [heps.ne'])⟩

/-- For `eps > 0`, `sqrtDiffGen eps` is strictly increasing on `(0, ∞)`. -/
theorem sqrtDiffGen_strictMonoOn {eps : ℝ} (heps : 0 < eps) :
    StrictMonoOn (sqrtDiffGen eps) (Set.Ioi 0) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
  rw [Set.mem_Ioi] at ht₁ ht₂; rw [sqrtDiffGen_eq_div ht₁, sqrtDiffGen_eq_div ht₂]
  have hinv := inv_strictAnti₀ ht₁ h12
  have hsq : Real.sqrt (t₂⁻¹ ^ 2 + eps ^ 2) < Real.sqrt (t₁⁻¹ ^ 2 + eps ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [inv_pos.mpr ht₁, inv_pos.mpr ht₂])
  exact div_lt_div_of_pos_left (sq_pos_of_pos heps)
    (add_pos (Real.sqrt_pos.mpr (by positivity)) (inv_pos.mpr ht₂)) (add_lt_add hsq hinv)

/-- For `eps > 0`, `sqrtDiffGen eps` is an admissible entropy generator (Table 1). -/
theorem sqrtDiffGen_admissible {eps : ℝ} (heps : 0 < eps) : AdmissibleGen (sqrtDiffGen eps) :=
  cg_admissible_of_inv_deriv (fun t ↦ Real.sqrt (t ^ 2 + eps ^ 2) - t)
    (fun t ↦ t / Real.sqrt (t ^ 2 + eps ^ 2) - 1) (sqrtDiffGen_strictMonoOn heps)
    (fun t _ ↦ by rw [sqrtDiffGen_def, inv_inv])
    (fun t _ ↦ by
      convert (((hasDerivAt_pow 2 t).add_const (eps ^ 2)).sqrt (by positivity)).sub
        (hasDerivAt_id' t) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + eps ^ 2)).ne'])
    (fun t₁ ht₁ t₂ ht₂ h12 ↦ by
      rw [Set.mem_Ioi] at ht₁ ht₂; dsimp only; rw [sub_lt_sub_iff_right]
      have hs1 := Real.sqrt_pos.mpr (by positivity : 0 < t₁ ^ 2 + eps ^ 2)
      have hs2 := Real.sqrt_pos.mpr (by positivity : 0 < t₂ ^ 2 + eps ^ 2)
      rw [div_lt_div_iff₀ hs1 hs2]
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ht₂.le hs1.le) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_pos_of_pos heps, show t₁ ^ 2 < t₂ ^ 2 by nlinarith])

/-- For `eps > 0`, `genGEntropy (sqrtDiffGen eps)` satisfies Postulate A (Table 1). -/
theorem sqrtDiffGen_postulateA {eps : ℝ} (heps : 0 < eps) :
    PostulateA (genGEntropy.{u} (sqrtDiffGen eps)) :=
  cg_postulateA_of_Ioo (sqrtDiffGen eps) eps (sqrtDiffGen_continuousOn eps)
    (Or.inl (sqrtDiffGen_strictMonoOn heps)) (sqrtDiffGen_admissible heps)
    fun _ ht ↦ sqrtDiffGen_mem_Ioo heps ht

private lemma sqrtDiffGen_rightInv {eps : ℝ} (heps : 0 < eps) {y : ℝ} (hy : y ∈ Set.Ioo 0 eps) :
    0 < (2 * y) / (eps ^ 2 - y ^ 2) ∧ sqrtDiffGen eps ((2 * y) / (eps ^ 2 - y ^ 2)) = y := by
  have hy0 := hy.1
  refine ⟨div_pos (by linarith) (sub_pos.mpr (sq_lt_sq' (by linarith) hy.2)), ?_⟩
  rw [sqrtDiffGen_def, inv_div,
    show ((eps ^ 2 - y ^ 2) / (2 * y)) ^ 2 + eps ^ 2 = ((eps ^ 2 + y ^ 2) / (2 * y)) ^ 2 by
      field_simp [hy0.ne']; ring, Real.sqrt_sq (by positivity)]
  field_simp [hy0.ne']; ring

/-- For `eps > 0`, `sqrtDiffGen eps '' Set.Ioi 0 = Set.Ioo 0 eps`. -/
theorem sqrtDiffGen_image_Ioi {eps : ℝ} (heps : 0 < eps) :
    sqrtDiffGen eps '' Set.Ioi 0 = Set.Ioo 0 eps :=
  cg_image_Ioi_of_rightInv (fun _ ht ↦ sqrtDiffGen_mem_Ioo heps ht)
    (fun _ hy ↦ (sqrtDiffGen_rightInv heps hy).1) (fun _ hy ↦ (sqrtDiffGen_rightInv heps hy).2)

/-- Explicit inverse of `sqrtDiffGen eps` on `(0, eps)` (Table 1). -/
theorem sqrtDiffGen_invOnSet {eps : ℝ} (heps : 0 < eps) {y : ℝ} (hy : y ∈ Set.Ioo 0 eps) :
    Real.invOnSet (sqrtDiffGen eps) (Set.Ioi 0) y = (2 * y) / (eps ^ 2 - y ^ 2) :=
  cg_invOnSet_of_rightInv (sqrtDiffGen_strictMonoOn heps)
    (sqrtDiffGen_rightInv heps hy).1 (sqrtDiffGen_rightInv heps hy).2

/-- Explicit entropy formula for `genGEntropy (sqrtDiffGen eps)` (Table 1). -/
theorem genGEntropy_sqrtDiffGen {eps : ℝ} (heps : 0 < eps)
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    let m := (μ.real Set.univ)⁻¹ * ∫ x, sqrtDiffGen eps (normRnDeriv μ ν x) ∂μ
    genGEntropy (sqrtDiffGen eps) μ ν = Real.log ((eps ^ 2 - m ^ 2) / (2 * m)) := by
  rw [cg_genGEntropy_eq_of_Ioo_inv (sqrtDiffGen eps) (fun y ↦ (2 * y) / (eps ^ 2 - y ^ 2)) eps
    (sqrtDiffGen_continuousOn eps)
    (fun _ ht ↦ sqrtDiffGen_mem_Ioo heps ht) (fun _ hy ↦ sqrtDiffGen_invOnSet heps hy) hμν,
    ← Real.log_inv, inv_div]

/-- Divergence generator associated to `sqrtDiffGen eps` (Table 1). -/
theorem divGenOfEntropyGen_sqrtDiffGen {eps : ℝ} (heps : 0 < eps) {t : ℝ} (ht : 0 < t) :
    divGenOfEntropyGen (sqrtDiffGen eps) t =
      Real.sqrt (1 + eps ^ 2 * t ^ 2) - Real.sqrt (1 + eps ^ 2) := by
  rw [divGenOfEntropyGen_def, generatorSign_of_strictMonoOn (sqrtDiffGen_strictMonoOn heps),
    one_mul, sqrtDiffGen_def, sqrtDiffGen_def, inv_one, one_pow]
  have ht_mul : t * Real.sqrt (t⁻¹ ^ 2 + eps ^ 2) = Real.sqrt (1 + eps ^ 2 * t ^ 2) := by
    calc t * Real.sqrt (t⁻¹ ^ 2 + eps ^ 2)
        = Real.sqrt (t ^ 2) * Real.sqrt (t⁻¹ ^ 2 + eps ^ 2) := by rw [Real.sqrt_sq ht.le]
      _ = Real.sqrt (t ^ 2 * (t⁻¹ ^ 2 + eps ^ 2)) := (Real.sqrt_mul (sq_nonneg t) _).symm
      _ = Real.sqrt (1 + eps ^ 2 * t ^ 2) := by congr 1; field_simp [ht.ne']
  rw [mul_sub, ht_mul, mul_inv_cancel₀ ht.ne']; ring

/-- Rational saturation generator `g(t) = t / (1 + t)` (Table 1). -/
noncomputable def rationalSatGen (t : ℝ) : ℝ := t / (1 + t)

/-- Definitional expansion of `rationalSatGen`. -/
theorem rationalSatGen_def (t : ℝ) : rationalSatGen t = t / (1 + t) := by rfl

private lemma rationalSatGen_continuousOn : ContinuousOn rationalSatGen (Set.Ioi 0) :=
  continuousOn_id.div (continuousOn_const.add continuousOn_id) fun _ ht ↦ by
    linarith [Set.mem_Ioi.mp ht]

private lemma rationalSatGen_mem_Ioo {t : ℝ} (ht : 0 < t) : rationalSatGen t ∈ Set.Ioo 0 1 :=
  ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- `rationalSatGen` is strictly increasing on `(0, ∞)`. -/
theorem rationalSatGen_strictMonoOn : StrictMonoOn rationalSatGen (Set.Ioi 0) :=
  fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    rw [Set.mem_Ioi] at ht₁ ht₂
    rw [rationalSatGen_def, rationalSatGen_def, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- `rationalSatGen` is an admissible entropy generator (Table 1). -/
theorem rationalSatGen_admissible : AdmissibleGen rationalSatGen :=
  cg_admissible_of_inv_deriv (fun t ↦ (1 + t)⁻¹) (fun t ↦ -((1 + t) ^ 2)⁻¹)
    rationalSatGen_strictMonoOn
    (fun t ht ↦ by rw [rationalSatGen_def]; field_simp [ht.ne', (by linarith : 1 + t ≠ 0)]; ring)
    (fun t ht ↦ by
      convert ((hasDerivAt_id' t).const_add 1).inv (by linarith : 1 + t ≠ 0) using 1; ring)
    (fun t₁ ht₁ t₂ ht₂ h12 ↦ by
      rw [Set.mem_Ioi] at ht₁ ht₂; rw [neg_lt_neg_iff]
      exact inv_strictAnti₀ (sq_pos_of_pos (by linarith)) (by nlinarith))

/-- `genGEntropy rationalSatGen` satisfies Postulate A on all nonzero finite `μ ≪ ν`. -/
theorem rationalSatGen_postulateA : PostulateA (genGEntropy.{u} rationalSatGen) :=
  cg_postulateA_of_Ioo rationalSatGen 1 rationalSatGen_continuousOn
    (Or.inl rationalSatGen_strictMonoOn) rationalSatGen_admissible fun _ ht ↦
      rationalSatGen_mem_Ioo ht

private lemma rationalSatGen_rightInv {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    0 < y / (1 - y) ∧ rationalSatGen (y / (1 - y)) = y :=
  ⟨div_pos hy.1 (sub_pos.mpr hy.2),
   by rw [rationalSatGen_def]; field_simp [(sub_pos.mpr hy.2).ne']; ring⟩

/-- `rationalSatGen '' Set.Ioi 0 = Set.Ioo 0 1`. -/
theorem rationalSatGen_image_Ioi : rationalSatGen '' Set.Ioi 0 = Set.Ioo 0 1 :=
  cg_image_Ioi_of_rightInv (fun _ ht ↦ rationalSatGen_mem_Ioo ht)
    (fun _ hy ↦ (rationalSatGen_rightInv hy).1) (fun _ hy ↦ (rationalSatGen_rightInv hy).2)

/-- Explicit inverse of `rationalSatGen` on `(0, 1)` (Table 1). -/
theorem rationalSatGen_invOnSet {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    Real.invOnSet rationalSatGen (Set.Ioi 0) y = y / (1 - y) :=
  cg_invOnSet_of_rightInv rationalSatGen_strictMonoOn
    (rationalSatGen_rightInv hy).1 (rationalSatGen_rightInv hy).2

/-- Explicit entropy formula for `genGEntropy rationalSatGen` (Table 1). -/
theorem genGEntropy_rationalSatGen {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    let m := (μ.real Set.univ)⁻¹ * ∫ x, rationalSatGen (normRnDeriv μ ν x) ∂μ
    genGEntropy rationalSatGen μ ν = -Real.log (m / (1 - m)) :=
  cg_genGEntropy_eq_of_Ioo_inv rationalSatGen (fun y ↦ y / (1 - y)) 1 rationalSatGen_continuousOn
    (fun _ ht ↦ rationalSatGen_mem_Ioo ht)
    (fun _ hy ↦ rationalSatGen_invOnSet hy) hμν

/-- Divergence generator associated to `rationalSatGen`: one quarter of `(t-1)^2/(1+t)` up to a
linear term `(3 / 4) * (t - 1)` for all `t ≥ 0` (Table 1). -/
theorem divGenOfEntropyGen_rationalSatGen {t : ℝ} (ht : 0 ≤ t) :
    divGenOfEntropyGen rationalSatGen t =
      (1 / 4) * ((t - 1) ^ 2 / (1 + t)) + (3 / 4) * (t - 1) := by
  rw [divGenOfEntropyGen_def, generatorSign_of_strictMonoOn rationalSatGen_strictMonoOn, one_mul,
    rationalSatGen_def, rationalSatGen_def]
  field_simp [(by linarith : 1 + t ≠ 0)]; ring

/-- For `P ≪ Q`, the `f`-divergence associated to `rationalSatGen` is one quarter of the
triangular discrimination (Table 1). -/
theorem fDiv_divGenOfEntropyGen_rationalSatGen {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) :
    (fDiv (divGenOfEntropyGen rationalSatGen) P Q).toReal =
      (1 / 4) * ∫ x, ((P.rnDeriv Q x).toReal - 1) ^ 2 / (1 + (P.rnDeriv Q x).toReal) ∂Q := by
  have hF_scvx := (admissibleGen_iff_strictConvexOn_divGen (Or.inl rationalSatGen_strictMonoOn)).mp
    rationalSatGen_admissible
  have hF1 : divGenOfEntropyGen rationalSatGen 1 = 0 := by
    rw [divGenOfEntropyGen_def, one_mul, sub_self, mul_zero]
  have ha : ∀ t > 0, (3 / 4 : ℝ) * (t - 1) ≤ divGenOfEntropyGen rationalSatGen t := fun t ht ↦ by
    rw [divGenOfEntropyGen_rationalSatGen ht.le]
    have hnn : 0 ≤ (1 / 4 : ℝ) * ((t - 1) ^ 2 / (1 + t)) :=
      mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (by linarith))
    linarith
  have h_shift_pos : ∀ {t : ℝ}, 0 < t →
      fDivShifted (divGenOfEntropyGen rationalSatGen) (3 / 4) t =
        ENNReal.ofReal ((1 / 4) * ((t - 1) ^ 2 / (1 + t))) := fun {t} ht ↦ by
    rw [fDivShifted_of_pos _ _ ht, divGenOfEntropyGen_rationalSatGen ht.le]
    ring_nf
  have h_shift_zero : fDivShifted (divGenOfEntropyGen rationalSatGen) (3 / 4) 0 =
      ENNReal.ofReal ((1 / 4) * (((0 : ℝ) - 1) ^ 2 / (1 + 0))) := by
    have hc1 := (continuousOn_fDivShifted hF_scvx.convexOn hF1 ha 0
      le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have h_ev : fDivShifted (divGenOfEntropyGen rationalSatGen) (3 / 4) =ᶠ[𝓝[>] 0]
        fun t ↦ ENNReal.ofReal ((1 / 4) * ((t - 1) ^ 2 / (1 + t))) :=
      eventually_nhdsWithin_of_forall fun _ ht ↦ h_shift_pos ht
    have h_cont_rhs : ContinuousWithinAt
        (fun t : ℝ ↦ ENNReal.ofReal ((1 / 4) * ((t - 1) ^ 2 / (1 + t)))) (Set.Ioi 0) 0 :=
      ((ENNReal.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).pow 2).div
          (continuousOn_const.add continuousOn_id) fun t ht h0 ↦ by
            change 1 + t = 0 at h0; linarith [Set.mem_Ici.mp ht]))).continuousWithinAt le_rfl).mono
        Set.Ioi_subset_Ici_self
    exact tendsto_nhds_unique (hc1.congr' h_ev) h_cont_rhs.tendsto
  have h_shift_nonneg : ∀ {t : ℝ}, 0 ≤ t →
      fDivShifted (divGenOfEntropyGen rationalSatGen) (3 / 4) t =
        ENNReal.ofReal ((1 / 4) * ((t - 1) ^ 2 / (1 + t))) := fun {t} ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact h_shift_zero
    · exact h_shift_pos hpos
  let g : X → ℝ := fun x ↦
    (1 / 4) * (((P.rnDeriv Q x).toReal - 1) ^ 2 / (1 + (P.rnDeriv Q x).toReal))
  have hg_meas : Measurable g :=
    measurable_const.mul ((((Measure.measurable_rnDeriv P Q).ennreal_toReal.sub
      measurable_const).pow_const 2).div (measurable_const.add
      (Measure.measurable_rnDeriv P Q).ennreal_toReal))
  have hg_nn : 0 ≤ᵐ[Q] g := Eventually.of_forall fun x ↦ by
    have hx := ENNReal.toReal_nonneg (a := P.rnDeriv Q x)
    exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (by linarith))
  have hg_int : Integrable g Q := by
    refine (((Measure.integrable_toReal_rnDeriv :
        Integrable (fun x ↦ (P.rnDeriv Q x).toReal) Q).add
        (integrable_const 1)).const_mul (1 / 4)).mono'
      hg_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hx := ENNReal.toReal_nonneg (a := P.rnDeriv Q x)
    have hden : 0 < 1 + (P.rnDeriv Q x).toReal := by linarith
    have hsq : ((P.rnDeriv Q x).toReal - 1) ^ 2 ≤ ((P.rnDeriv Q x).toReal + 1) ^ 2 := by
      nlinarith
    have hdiv : ((P.rnDeriv Q x).toReal - 1) ^ 2 / (1 + (P.rnDeriv Q x).toReal) ≤
        (P.rnDeriv Q x).toReal + 1 :=
      (div_le_iff₀ hden).mpr (by nlinarith)
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hden.le))]
    exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
  rw [fDiv_eq_lintegral_of_subgrad hF_scvx.convexOn hF1 ha hPQ]
  have h_ae : (fun x ↦ fDivShifted (divGenOfEntropyGen rationalSatGen) (3 / 4)
      (P.rnDeriv Q x).toReal) = fun x ↦ ENNReal.ofReal (g x) :=
    funext fun _ ↦ h_shift_nonneg ENNReal.toReal_nonneg
  rw [h_ae, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)]
  dsimp only [g]
  rw [integral_const_mul]

end Papers.arxiv_2608_13917
