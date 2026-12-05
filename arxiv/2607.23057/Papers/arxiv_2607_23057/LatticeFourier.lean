module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "Asymptotically sharp
   Hardy-Rellich inequalities on lattices", arXiv:2607.23057, https://arxiv.org/abs/2607.23057.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23057.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Lattice Fourier Transform and Torus Reduction

Fourier-analytic equivalence between discrete Hardy–Rellich functionals on $\mathbb{Z}^d$ and
weighted Hardy–Rellich functionals on the flat torus $\mathbb{T}^d = [-\pi, \pi]^d$, together
with the lower bound reduction $\mathcal{C}_{m,d} \ge 4^m C_{d,2m,m,m}$ and the explicit upper
bound test function $u_1(n) = \frac{(2\pi)^{d/2}}{2}(\delta_{e_1} - \delta_{-e_1})$ corresponding
to $\varphi_1(x) = \sin(x_1)$.

## Main declarations

* `Papers.arxiv_2607_23057.latticeFourierTransform`: the normalized Fourier series
  $\mathcal{F}\{a(n)\}(x) = (2\pi)^{-d/2} \sum_{n \in \mathbb{Z}^d} a(n) e^{-i n \cdot x}$ for
  finitely supported $a : \mathbb{Z}^d \to_0 \mathbb{R}$.
* `Papers.arxiv_2607_23057.latticePotentialTransform`: the potential transform
  $\Phi(x) = (-i)^m \mathcal{F}\{u(n)/|n|^{2m}\}(x)$ for $u : \mathbb{Z}^d \to_0 \mathbb{R}$.
* `Papers.arxiv_2607_23057.isZeroMeanTorusSmooth_re_latticePotentialTransform` and
  `Papers.arxiv_2607_23057.isZeroMeanTorusSmooth_im_latticePotentialTransform`: membership of
  $\mathrm{Re}\,\Phi$ and $\mathrm{Im}\,\Phi$ in $\dot{C}^\infty(\mathbb{T}^d)$ for
  $m \in \mathbb{N}$.
* `Papers.arxiv_2607_23057.lattice_fourier_parseval_identities`: Lemma 1.2 and
  `\eqref{Psim}` expressing both lattice sums in terms of $\mathrm{Re}\,\Phi$ and
  $\mathrm{Im}\,\Phi$.
* `Papers.arxiv_2607_23057.four_pow_mul_torusHardyRellichConst_le_lattice`: the lower bound
  $4^m C_{d,2m,m,m} \le \mathcal{C}_{m,d}$ for $d \ge 1$ and $m \in \mathbb{N}$.
* `Papers.arxiv_2607_23057.latticeSinTestFn` and
  `Papers.arxiv_2607_23057.latticeHardyRellichConst_le_torus_sin_ratio`: the explicit test
  function $u_1$ and the Rayleigh quotient upper bound evaluated on $\varphi_1(x) = \sin(x_1)$.

## Source correspondence

* Lemma 1.2: `Huang-Ye.tex` lines 215–224.
* Potential transform (`\eqref{Psim}`), lower bound reduction, and test function $u_1$:
  `Huang-Ye.tex` lines 714–737.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23057

open scoped ContDiff

section FourierDefs

/-- The normalized Fourier transform
$\mathcal{F}\{a(n)\}(x) = (2\pi)^{-d/2} \sum_{n \in \mathbb{Z}^d} a(n) e^{-i n \cdot x}$
for a finitely supported real function $a \in C_c(\mathbb{Z}^d)$. -/
@[expose] noncomputable def latticeFourierTransform {d : ℕ} (a : LatticePoint d →₀ ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
    ∑ n ∈ a.support, (a n : ℂ) *
      Complex.exp (-Complex.I * ∑ j : Fin d, (n j : ℂ) * (x.ofLp j : ℂ))

theorem latticeFourierTransform_def {d : ℕ} :
    (latticeFourierTransform :
        (LatticePoint d →₀ ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) =
      fun a x ↦ ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
        ∑ n ∈ a.support, (a n : ℂ) *
          Complex.exp (-Complex.I * ∑ j : Fin d, (n j : ℂ) * (x.ofLp j : ℂ)) :=
  rfl

@[simp]
theorem latticeFourierTransform_apply {d : ℕ} (a : LatticePoint d →₀ ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    latticeFourierTransform a x =
      ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
        ∑ n ∈ a.support, (a n : ℂ) *
          Complex.exp (-Complex.I * ∑ j : Fin d, (n j : ℂ) * (x.ofLp j : ℂ)) :=
  rfl

/-- The potential Fourier transform
$\Phi(x) = (-i)^m \mathcal{F}\{u(n) / |n|^{2m}\}(x)$ on $\mathbb{T}^d$. -/
@[expose] noncomputable def latticePotentialTransform {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (-Complex.I) ^ m *
    ∑ n ∈ u.support, (if n = 0 then (0 : ℂ) else
      ((u n / (latticeNormSq n) ^ m : ℝ) : ℂ) *
        ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
        Complex.exp (-Complex.I * ∑ j : Fin d, (n j : ℂ) * (x.ofLp j : ℂ)))

theorem latticePotentialTransform_def {d : ℕ} (m : ℕ) :
    (latticePotentialTransform m :
        (LatticePoint d →₀ ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) =
      fun u x ↦ (-Complex.I) ^ m *
        ∑ n ∈ u.support, (if n = 0 then (0 : ℂ) else
          ((u n / (latticeNormSq n) ^ m : ℝ) : ℂ) *
            ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
            Complex.exp (-Complex.I * ∑ j : Fin d, (n j : ℂ) * (x.ofLp j : ℂ))) :=
  rfl

@[simp]
theorem latticePotentialTransform_apply {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    latticePotentialTransform m u x =
      (-Complex.I) ^ m *
        ∑ n ∈ u.support, (if n = 0 then (0 : ℂ) else
          ((u n / (latticeNormSq n) ^ m : ℝ) : ℂ) *
            ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
            Complex.exp (-Complex.I * ∑ j : Fin d, (n j : ℂ) * (x.ofLp j : ℂ))) :=
  rfl

private noncomputable def torusChar {d : ℕ} (n : LatticePoint d)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-Complex.I * ∑ j : Fin d, (n j : ℂ) * (x.ofLp j : ℂ))

private noncomputable def trigPoly {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ n ∈ S, c n * torusChar n x

private noncomputable def finsetFourier {d : ℕ} (S : Finset (LatticePoint d))
    (f : LatticePoint d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
    trigPoly S (fun n ↦ (f n : ℂ)) x

private noncomputable def potentialCoeff {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ)
    (n : LatticePoint d) : ℝ :=
  if n = 0 then 0 else u n / (latticeNormSq n) ^ m

private theorem finsetFourier_congr_support {d : ℕ} {S₁ S₂ : Finset (LatticePoint d)}
    {f : LatticePoint d → ℝ} (hS₁ : ∀ n ∉ S₁, f n = 0) (hS₂ : ∀ n ∉ S₂, f n = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    finsetFourier S₁ f x = finsetFourier S₂ f x := by
  classical
  have hsub1 : finsetFourier S₁ f x = finsetFourier (S₁ ∪ S₂) f x := by
    unfold finsetFourier trigPoly
    congr 1
    exact Finset.sum_subset Finset.subset_union_left fun n _ hnS₁ ↦ by simp [hS₁ n hnS₁]
  have hsub2 : finsetFourier S₂ f x = finsetFourier (S₁ ∪ S₂) f x := by
    unfold finsetFourier trigPoly
    congr 1
    exact Finset.sum_subset Finset.subset_union_right fun n _ hnS₂ ↦ by simp [hS₂ n hnS₂]
  exact hsub1.trans hsub2.symm

private theorem latticeFourierTransform_eq_finsetFourier {d : ℕ} (a : LatticePoint d →₀ ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    latticeFourierTransform a x = finsetFourier a.support a x :=
  rfl

private theorem latticePotentialTransform_eq_finsetFourier {d : ℕ} (m : ℕ)
    (u : LatticePoint d →₀ ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    latticePotentialTransform m u x =
      (-Complex.I) ^ m * finsetFourier u.support (potentialCoeff m u) x := by
  rw [latticePotentialTransform_apply]
  unfold finsetFourier trigPoly potentialCoeff torusChar
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp
  · dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    push_cast
    ring

private theorem norm_const_sq_mul_two_pi_pow (d : ℕ) :
    (((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) ^ 2) * (2 * Real.pi : ℝ) ^ d = 1 := by
  have hpos : 0 < 2 * Real.pi := Real.two_pi_pos
  have h1 : ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2))) ^ 2 = (2 * Real.pi : ℝ) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-((d : ℝ) / 2))) 2,
      ← Real.rpow_mul (le_of_lt hpos)]
    congr 1; push_cast; ring
  rw [h1, ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add hpos, neg_add_cancel,
    Real.rpow_zero]

private theorem norm_c0_sq {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ) {n : LatticePoint d}
    (hn : n ≠ 0) :
    (2 * Real.pi : ℝ) ^ d *
      ‖(-Complex.I) ^ m * ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
        (potentialCoeff m u n : ℂ)‖ ^ 2 =
      (u n) ^ 2 / ((latticeNormSq n) ^ m) ^ 2 := by
  simp only [potentialCoeff, hn, ↓reduceIte, norm_mul, norm_pow, norm_neg, Complex.norm_I,
    one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt Real.two_pi_pos) _), mul_pow]
  rw [Real.norm_eq_abs, sq_abs, div_pow, ← mul_assoc]
  have hmul : 2 ^ d * Real.pi ^ d * ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2))) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm]; exact norm_const_sq_mul_two_pi_pow d
  rw [hmul, one_mul]

end FourierDefs

section Orthogonality

private theorem setIntegral_finset_sum {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → E)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (torusCube d)) :
    ∫ x in torusCube d, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in torusCube d, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hint_s : MeasureTheory.IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) (torusCube d) := by
      have hmem : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (torusCube d) :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ha ih hf
      induction s using Finset.induction_on with
      | empty => exact MeasureTheory.integrableOn_zero
      | insert b t hb iht =>
        simp only [Finset.sum_insert hb]
        exact (hmem b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi))
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s)) hint_s,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_exp_I_mul_int (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast; ring
  · set c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ ↦ c⁻¹ * Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
      have h2 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by simpa using h1.const_mul c
      have h3 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h2
      convert h3.const_mul c⁻¹ using 1; field_simp [hc]
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : c * (Real.pi : ℂ) =
        c * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [c, Complex.ofReal_neg]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

private theorem setIntegral_torusCube_prod {d : ℕ} (f : Fin d → ℝ → ℂ) :
    ∫ x in torusCube d, ∏ j : Fin d, f j (x.ofLp j) =
      ∏ j : Fin d, ∫ t in (-Real.pi)..Real.pi, f j t := by
  let e := PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.measurableEmbedding
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' torusCube d =
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) := by
    ext y
    simp only [Set.mem_preimage, mem_torusCube_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
  have h1 : ∫ x in torusCube d, ∏ j : Fin d, f j (x.ofLp j) =
      ∫ y in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi), ∏ j : Fin d, f j (y j) := by
    rw [← hpre, ← e.setIntegral_preimage_emb hemb]
  rw [h1, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  have : ∀ j : Fin d, MeasureTheory.SigmaFinite
      (MeasureTheory.volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun _ ↦ by
    have : MeasureTheory.IsFiniteMeasure
        (MeasureTheory.volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      ⟨by simp [Real.volume_Icc]⟩
    infer_instance
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

private theorem integral_torusChar_mul_star {d : ℕ} (n k : LatticePoint d) :
    ∫ x in torusCube d, torusChar n x * star (torusChar k x) =
      if n = k then ((2 * Real.pi : ℝ) ^ d : ℂ) else 0 := by
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ torusChar n x * star (torusChar k x)) =
      fun x ↦ ∏ j : Fin d, Complex.exp (Complex.I * ((k j - n j : ℤ) : ℂ) * (x.ofLp j : ℂ)) := by
    ext x
    simp only [torusChar, Complex.star_def]
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum, Complex.conj_ofReal]
    have hconj : ∀ j : Fin d, (starRingEnd ℂ) (k j : ℂ) = (k j : ℂ) := fun j ↦ by
      rw [← Complex.ofReal_intCast, Complex.conj_ofReal]
    simp_rw [hconj, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  rw [hprod, setIntegral_torusCube_prod
    (fun j t ↦ Complex.exp (Complex.I * ((k j - n j : ℤ) : ℂ) * (t : ℂ)))]
  simp_rw [integral_exp_I_mul_int]
  by_cases hnk : n = k
  · subst hnk; simp [Finset.prod_const]
  · simp only [hnk, ↓reduceIte]
    have hex : ∃ j : Fin d, k j - n j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnk; ext j; exact (sub_eq_zero.mp (hall j)).symm
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hj₀)

private theorem integral_torusChar_eq_zero {d : ℕ} {n : LatticePoint d} (hn : n ≠ 0) :
    ∫ x in torusCube d, torusChar n x = 0 := by
  have h0 : (fun x ↦ torusChar n x) = fun x ↦ torusChar n x * star (torusChar 0 x) := funext
    fun x ↦ by
      unfold torusChar
      have h1 : Complex.exp (-Complex.I * ∑ j : Fin d, ((0 : LatticePoint d) j : ℂ) *
          (x.ofLp j : ℂ)) = 1 := by
        simp
      rw [h1, star_one, mul_one]
  rw [h0, integral_torusChar_mul_star, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

end Orthogonality

section SmoothnessAndDerivatives

private noncomputable def torusCharLin {d : ℕ} (n : LatticePoint d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  ∑ j : Fin d, (-Complex.I * (n j : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj j))

private theorem torusCharLin_apply {d : ℕ} (n : LatticePoint d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusCharLin n x = ∑ j : Fin d, (-Complex.I * (n j : ℂ)) * (x.ofLp j : ℂ) := by
  simp only [torusCharLin, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  rfl

private theorem torusChar_eq_exp_lin {d : ℕ} (n : LatticePoint d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusChar n x = Complex.exp (torusCharLin n x) := by
  rw [torusCharLin_apply, torusChar, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem contDiff_torusChar {d : ℕ} (n : LatticePoint d) :
    ContDiff ℝ ⊤ (torusChar n) := by
  have heq : torusChar n = Complex.exp ∘ torusCharLin n := funext (torusChar_eq_exp_lin n)
  rw [heq]; exact Complex.contDiff_exp.comp (torusCharLin n).contDiff

private theorem torusChar_periodic {d : ℕ} (n : LatticePoint d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    torusChar n (x + (2 * Real.pi) • WithLp.toLp 2 (Pi.single j 1)) = torusChar n x := by
  simp only [torusChar, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hsum : ∑ i : Fin d, (n i : ℂ) *
      ((x.ofLp i + 2 * Real.pi * (Pi.single (M := fun _ ↦ ℝ) j 1 i) : ℝ) : ℂ) =
      (∑ i : Fin d, (n i : ℂ) * (x.ofLp i : ℂ)) + (n j : ℂ) * (2 * Real.pi : ℂ) := by
    have hsplit : ∀ i : Fin d, (n i : ℂ) *
        ((x.ofLp i + 2 * Real.pi * (Pi.single (M := fun _ ↦ ℝ) j 1 i) : ℝ) : ℂ) =
        (n i : ℂ) * (x.ofLp i : ℂ) + if i = j then (n j : ℂ) * (2 * Real.pi : ℂ) else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, mul_one, ↓reduceIte]; push_cast; ring
      · simp [hij]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum]
  have hexp : -Complex.I * ((∑ i : Fin d, (n i : ℂ) * (x.ofLp i : ℂ)) +
      (n j : ℂ) * (2 * Real.pi : ℂ)) =
      (-Complex.I * ∑ i : Fin d, (n i : ℂ) * (x.ofLp i : ℂ)) +
        ((-n j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem torusPartial_torusChar {d : ℕ} (n : LatticePoint d) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (torusChar n) x (WithLp.toLp 2 (Pi.single j 1)) =
      (-Complex.I * (n j : ℂ)) * torusChar n x := by
  have heq : torusChar n = Complex.exp ∘ torusCharLin n := funext (torusChar_eq_exp_lin n)
  have hd := ((Complex.hasDerivAt_exp (torusCharLin n x)).hasFDerivAt.restrictScalars ℝ).comp x
    (torusCharLin n).hasFDerivAt
  rw [← heq] at hd
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : torusCharLin n (WithLp.toLp 2 (Pi.single j 1)) = -Complex.I * (n j : ℂ) := by
    rw [torusCharLin_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hlin, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, ← torusChar_eq_exp_lin, mul_comm]

private theorem differentiable_trigPoly {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) :
    Differentiable ℝ (trigPoly S c) :=
  Differentiable.fun_sum fun n _ ↦ ((contDiff_torusChar n).differentiable (by simp)).const_mul (c n)

private theorem continuous_trigPoly {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) :
    Continuous (trigPoly S c) :=
  (differentiable_trigPoly S c).continuous

private theorem fderiv_trigPoly_unit {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (trigPoly S c) x (WithLp.toLp 2 (Pi.single j 1)) =
      trigPoly S (fun n ↦ c n * (-Complex.I * (n j : ℂ))) x := by
  have hsum : HasFDerivAt (trigPoly S c) (∑ n ∈ S, c n • fderiv ℝ (torusChar n) x) x :=
    HasFDerivAt.fun_sum fun n _ ↦
      ((contDiff_torusChar n).differentiable (by simp) x).hasFDerivAt.const_mul (c n)
  rw [hsum.fderiv, sum_apply]
  unfold trigPoly
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_apply, smul_eq_mul, torusPartial_torusChar]
  dsimp only
  ring

private theorem torusPartial_trigPoly_re {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ (trigPoly S c y).re) x =
      (trigPoly S (fun n ↦ c n * (-Complex.I * (n j : ℂ))) x).re := by
  have hd : HasFDerivAt (fun y ↦ (trigPoly S c y).re)
      (Complex.reCLM.comp (fderiv ℝ (trigPoly S c) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x (differentiable_trigPoly S c x).hasFDerivAt
  rw [torusPartial_apply, hd.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    fderiv_trigPoly_unit]

private theorem torusPartial_trigPoly_im {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ (trigPoly S c y).im) x =
      (trigPoly S (fun n ↦ c n * (-Complex.I * (n j : ℂ))) x).im := by
  have hd : HasFDerivAt (fun y ↦ (trigPoly S c y).im)
      (Complex.imCLM.comp (fderiv ℝ (trigPoly S c) x)) x :=
    Complex.imCLM.hasFDerivAt.comp x (differentiable_trigPoly S c x).hasFDerivAt
  rw [torusPartial_apply, hd.fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
    fderiv_trigPoly_unit]

private theorem trigPoly_laplacian_coeff {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin d, trigPoly S
        (fun n ↦ c n * (-Complex.I * (n j : ℂ)) * (-Complex.I * (n j : ℂ))) x) =
      trigPoly S (fun n ↦ c n * (-((latticeNormSq n : ℝ) : ℂ))) x := by
  unfold trigPoly
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsq : ∀ j : Fin d,
      c n * (-Complex.I * (n j : ℂ)) * (-Complex.I * (n j : ℂ)) * torusChar n x =
        c n * (-((n j : ℂ) ^ 2)) * torusChar n x := fun j ↦ by
    calc
      c n * (-Complex.I * (n j : ℂ)) * (-Complex.I * (n j : ℂ)) * torusChar n x
          = c n * (Complex.I ^ 2 * (n j : ℂ) ^ 2) * torusChar n x := by ring
      _ = c n * (-((n j : ℂ) ^ 2)) * torusChar n x := by rw [Complex.I_sq]; ring
  simp_rw [hsq, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_neg_distrib, latticeNormSq_apply]
  push_cast
  rfl

private theorem torusLaplacian_trigPoly_re {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacian (fun y ↦ (trigPoly S c y).re) x =
      (trigPoly S (fun n ↦ c n * (-((latticeNormSq n : ℝ) : ℂ))) x).re := by
  rw [torusLaplacian_apply]
  have h1 : ∀ j : Fin d, torusPartial j (fun y ↦ (trigPoly S c y).re) =
      fun y ↦ (trigPoly S (fun n ↦ c n * (-Complex.I * (n j : ℂ))) y).re :=
    fun j ↦ funext (torusPartial_trigPoly_re S c j)
  simp_rw [h1, torusPartial_trigPoly_re, ← Complex.re_sum]
  rw [trigPoly_laplacian_coeff]

private theorem torusLaplacian_trigPoly_im {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacian (fun y ↦ (trigPoly S c y).im) x =
      (trigPoly S (fun n ↦ c n * (-((latticeNormSq n : ℝ) : ℂ))) x).im := by
  rw [torusLaplacian_apply]
  have h1 : ∀ j : Fin d, torusPartial j (fun y ↦ (trigPoly S c y).im) =
      fun y ↦ (trigPoly S (fun n ↦ c n * (-Complex.I * (n j : ℂ))) y).im :=
    fun j ↦ funext (torusPartial_trigPoly_im S c j)
  simp_rw [h1, torusPartial_trigPoly_im, ← Complex.im_sum]
  rw [trigPoly_laplacian_coeff]

private theorem torusLaplacianIter_trigPoly_re {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacianIter r (fun y ↦ (trigPoly S c y).re) x =
      (trigPoly S (fun n ↦ c n * ((-1 : ℂ) ^ r * ((latticeNormSq n : ℝ) ^ r : ℂ))) x).re := by
  induction r generalizing c x with
  | zero => simp [trigPoly]
  | succ r ih =>
    have hfn : torusLaplacianIter r (fun y ↦ (trigPoly S c y).re) = fun y ↦
        (trigPoly S (fun n ↦ c n * ((-1 : ℂ) ^ r * ((latticeNormSq n : ℝ) ^ r : ℂ))) y).re :=
      funext (ih c)
    rw [torusLaplacianIter_succ, hfn, torusLaplacian_trigPoly_re]
    congr 2
    ext n
    rw [pow_succ', pow_succ']
    ring

private theorem torusLaplacianIter_trigPoly_im {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacianIter r (fun y ↦ (trigPoly S c y).im) x =
      (trigPoly S (fun n ↦ c n * ((-1 : ℂ) ^ r * ((latticeNormSq n : ℝ) ^ r : ℂ))) x).im := by
  induction r generalizing c x with
  | zero => simp [trigPoly]
  | succ r ih =>
    have hfn : torusLaplacianIter r (fun y ↦ (trigPoly S c y).im) = fun y ↦
        (trigPoly S (fun n ↦ c n * ((-1 : ℂ) ^ r * ((latticeNormSq n : ℝ) ^ r : ℂ))) y).im :=
      funext (ih c)
    rw [torusLaplacianIter_succ, hfn, torusLaplacian_trigPoly_im]
    congr 2
    ext n
    rw [pow_succ', pow_succ']
    ring

private theorem contDiff_latticePotentialTransform {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ) :
    ContDiff ℝ ⊤ (latticePotentialTransform m u) := by
  have heq : latticePotentialTransform m u =
      fun x ↦ ∑ n ∈ u.support,
        ((-Complex.I) ^ m * ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
          (potentialCoeff m u n : ℂ)) * torusChar n x := by
    ext x
    rw [latticePotentialTransform_eq_finsetFourier]
    unfold finsetFourier trigPoly
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [heq]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_torusChar n)

private theorem periodic_latticePotentialTransform {d : ℕ} (m : ℕ) (u : LatticePoint d →₀ ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    latticePotentialTransform m u (x + (2 * Real.pi) • WithLp.toLp 2 (Pi.single j 1)) =
      latticePotentialTransform m u x := by
  simp only [latticePotentialTransform_eq_finsetFourier, finsetFourier, trigPoly,
    torusChar_periodic]

private theorem integral_latticePotentialTransform_eq_zero {d : ℕ} (m : ℕ)
    (u : LatticePoint d →₀ ℝ) :
    ∫ x in torusCube d, latticePotentialTransform m u x = 0 := by
  have heq : latticePotentialTransform m u =
      fun x ↦ ∑ n ∈ u.support,
        ((-Complex.I) ^ m * ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
          (potentialCoeff m u n : ℂ)) * torusChar n x := by
    ext x
    rw [latticePotentialTransform_eq_finsetFourier]
    unfold finsetFourier trigPoly
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [heq, setIntegral_finset_sum]
  · refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    by_cases hn : n = 0
    · simp [hn, potentialCoeff]
    · rw [integral_torusChar_eq_zero hn, mul_zero]
  · intro n _
    exact (Continuous.mul continuous_const
      ((contDiff_torusChar n).continuous)).continuousOn.integrableOn_compact
        (isCompact_torusCube d)

/-- The real part $\Psi_1 = \mathrm{Re}\,\Phi$ of the potential transform belongs to
$\dot{C}^\infty(\mathbb{T}^d)$ for every $m \in \mathbb{N}$. -/
theorem isZeroMeanTorusSmooth_re_latticePotentialTransform {d : ℕ} (m : ℕ)
    (u : LatticePoint d →₀ ℝ) :
    IsZeroMeanTorusSmooth d ⊤ (fun x ↦ (latticePotentialTransform m u x).re) := by
  refine ⟨⟨Complex.reCLM.contDiff.comp (contDiff_latticePotentialTransform m u), ?_⟩, ?_⟩
  · intro x j
    dsimp only
    rw [periodic_latticePotentialTransform]
  · have hint : MeasureTheory.IntegrableOn (latticePotentialTransform m u) (torusCube d) :=
      (contDiff_latticePotentialTransform m u).continuous.continuousOn.integrableOn_compact
        (isCompact_torusCube d)
    have hcomm := Complex.reCLM.integral_comp_comm hint
    change ∫ x in torusCube d, Complex.reCLM (latticePotentialTransform m u x) = 0
    rw [hcomm, integral_latticePotentialTransform_eq_zero m u, map_zero]

/-- The imaginary part $\Psi_2 = \mathrm{Im}\,\Phi$ of the potential transform belongs to
$\dot{C}^\infty(\mathbb{T}^d)$ for every $m \in \mathbb{N}$. -/
theorem isZeroMeanTorusSmooth_im_latticePotentialTransform {d : ℕ} (m : ℕ)
    (u : LatticePoint d →₀ ℝ) :
    IsZeroMeanTorusSmooth d ⊤ (fun x ↦ (latticePotentialTransform m u x).im) := by
  refine ⟨⟨Complex.imCLM.contDiff.comp (contDiff_latticePotentialTransform m u), ?_⟩, ?_⟩
  · intro x j
    dsimp only
    rw [periodic_latticePotentialTransform]
  · have hint : MeasureTheory.IntegrableOn (latticePotentialTransform m u) (torusCube d) :=
      (contDiff_latticePotentialTransform m u).continuous.continuousOn.integrableOn_compact
        (isCompact_torusCube d)
    have hcomm := Complex.imCLM.integral_comp_comm hint
    change ∫ x in torusCube d, Complex.imCLM (latticePotentialTransform m u x) = 0
    rw [hcomm, integral_latticePotentialTransform_eq_zero m u, map_zero]

private theorem isZeroMeanTorusSmooth_of_top {d : ℕ} {k : ℕ∞ω}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsZeroMeanTorusSmooth d ⊤ φ) :
    IsZeroMeanTorusSmooth d k φ :=
  ⟨⟨h.1.1.of_le le_top, h.1.2⟩, h.2⟩

end SmoothnessAndDerivatives

section PlancherelAndDiscreteSymbols

private theorem integral_torusCube_normSq_trigPoly {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) :
    ∫ x in torusCube d, ‖trigPoly S c x‖ ^ 2 =
      (2 * Real.pi : ℝ) ^ d * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hcast : (((∫ x in torusCube d, ‖trigPoly S c x‖ ^ 2 : ℝ) : ℂ)) =
      ∫ x in torusCube d, (((‖trigPoly S c x‖ ^ 2 : ℝ) : ℂ)) :=
    (integral_ofReal).symm
  rw [hcast]
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin d),
      (((‖trigPoly S c x‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n ∈ S, ∑ k ∈ S, (c n * star (c k)) * (torusChar n x * star (torusChar k x)) := by
    intro x
    unfold trigPoly
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
      Complex.star_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.star_def, star_mul']
    ring
  simp_rw [hnorm]
  have hint_prod : ∀ n k : LatticePoint d,
      MeasureTheory.IntegrableOn
        (fun x ↦ (c n * star (c k)) * (torusChar n x * star (torusChar k x)))
        (torusCube d) := fun n k ↦
    (Continuous.mul continuous_const
      ((contDiff_torusChar n).continuous.mul
        (continuous_star.comp (contDiff_torusChar k).continuous))).continuousOn.integrableOn_compact
      (isCompact_torusCube d)
  rw [setIntegral_finset_sum]
  · simp_rw [setIntegral_finset_sum _ _ (fun k _ ↦ hint_prod _ k),
      MeasureTheory.integral_const_mul, integral_torusChar_mul_star]
    simp only [mul_ite, mul_zero, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte]
      rw [mul_comm (c n), Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      push_cast
      ring
    · intro k _ hkn
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hkn.symm
    · intro hmem
      exact absurd hn hmem
  · intro n _
    have hcont (s : Finset (LatticePoint d)) : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ k ∈ s, (c n * star (c k)) * (torusChar n x * star (torusChar k x))) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert k t hk ih =>
        simp only [Finset.sum_insert hk]
        exact (Continuous.mul continuous_const
          ((contDiff_torusChar n).continuous.mul
            (continuous_star.comp (contDiff_torusChar k).continuous))).add ih
    exact (hcont S).continuousOn.integrableOn_compact (isCompact_torusCube d)

private theorem re_sq_add_im_sq_trigPoly {d : ℕ} (S : Finset (LatticePoint d))
    (c : LatticePoint d → ℂ) :
    (∫ x in torusCube d, (trigPoly S c x).re ^ 2) +
      (∫ x in torusCube d, (trigPoly S c x).im ^ 2) =
      (2 * Real.pi : ℝ) ^ d * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have h1 : MeasureTheory.IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (trigPoly S c x).re ^ 2) (torusCube d) :=
    ((Complex.continuous_re.comp (continuous_trigPoly S c)).pow 2).continuousOn.integrableOn_compact
      (isCompact_torusCube d)
  have h2 : MeasureTheory.IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (trigPoly S c x).im ^ 2) (torusCube d) :=
    ((Complex.continuous_im.comp (continuous_trigPoly S c)).pow 2).continuousOn.integrableOn_compact
      (isCompact_torusCube d)
  rw [← MeasureTheory.integral_add h1 h2]
  have hpt : ∀ x,
      (trigPoly S c x).re ^ 2 + (trigPoly S c x).im ^ 2 = ‖trigPoly S c x‖ ^ 2 := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp_rw [hpt]
  exact integral_torusCube_normSq_trigPoly S c

private theorem torusChar_add {d : ℕ} (n v : LatticePoint d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusChar (n + v) x = torusChar n x * torusChar v x := by
  simp only [torusChar, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]

private theorem torusChar_sub {d : ℕ} (n v : LatticePoint d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusChar (n - v) x = torusChar n x * torusChar (-v) x := by
  rw [sub_eq_add_neg, torusChar_add]

private theorem finsetFourier_shift_sub {d : ℕ} (S : Finset (LatticePoint d))
    (f : LatticePoint d → ℝ) (v : LatticePoint d) (x : EuclideanSpace ℝ (Fin d)) :
    finsetFourier (S.image (· + v)) (fun n ↦ f (n - v)) x =
      torusChar v x * finsetFourier S f x := by
  unfold finsetFourier trigPoly
  rw [Finset.sum_image (fun a _ b _ hab ↦ add_right_cancel hab)]
  have hsum : (∑ n ∈ S, ((f (n + v - v) : ℂ) * torusChar (n + v) x)) =
      ∑ n ∈ S, torusChar v x * ((f n : ℂ) * torusChar n x) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_sub_cancel_right, torusChar_add]
    ring
  change ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
      ∑ n ∈ S, ((f (n + v - v) : ℂ) * torusChar (n + v) x) = _
  rw [hsum, ← Finset.mul_sum]
  ring

private theorem finsetFourier_shift_add {d : ℕ} (S : Finset (LatticePoint d))
    (f : LatticePoint d → ℝ) (v : LatticePoint d) (x : EuclideanSpace ℝ (Fin d)) :
    finsetFourier (S.image (· - v)) (fun n ↦ f (n + v)) x =
      torusChar (-v) x * finsetFourier S f x := by
  unfold finsetFourier trigPoly
  rw [Finset.sum_image (fun a _ b _ hab ↦ sub_left_inj.mp hab)]
  have hsum : (∑ n ∈ S, ((f (n - v + v) : ℂ) * torusChar (n - v) x)) =
      ∑ n ∈ S, torusChar (-v) x * ((f n : ℂ) * torusChar n x) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sub_add_cancel, torusChar_sub]
    ring
  change ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
      ∑ n ∈ S, ((f (n - v + v) : ℂ) * torusChar (n - v) x) = _
  rw [hsum, ← Finset.mul_sum]
  ring

private theorem torusChar_single_one {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    torusChar (Pi.single j 1) x = Complex.exp (-Complex.I * (x.ofLp j : ℂ)) := by
  simp only [torusChar]
  congr 2
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem torusChar_neg_single_one {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    torusChar (-Pi.single j 1) x = Complex.exp (Complex.I * (x.ofLp j : ℂ)) := by
  simp only [torusChar, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem exists_finsetFourier_discreteGrad {d : ℕ} {f : LatticePoint d → ℝ}
    {S : Finset (LatticePoint d)} (hf : ∀ n ∉ S, f n = 0) (j : Fin d) :
    ∃ S' : Finset (LatticePoint d),
      (∀ n ∉ S', discreteGrad f n j = 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        finsetFourier S' (fun n ↦ discreteGrad f n j) x =
          (1 - Complex.exp (-Complex.I * (x.ofLp j : ℂ))) * finsetFourier S f x := by
  classical
  let eⱼ : LatticePoint d := Pi.single j 1
  let S' : Finset (LatticePoint d) := S ∪ S.image (· + eⱼ)
  have hS'_supp : ∀ n ∉ S', discreteGrad f n j = 0 := by
    intro n hn
    simp only [S', Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hn
    rw [discreteGrad_apply, hf n hn.1,
      hf _ (fun hmem ↦ hn.2 _ hmem (sub_add_cancel n eⱼ)), sub_self]
  have hf_S' : ∀ n ∉ S', f n = 0 := fun n hn ↦
    hf n fun hmem ↦ hn (Finset.mem_union.mpr (Or.inl hmem))
  have hshift_supp : ∀ n ∉ S.image (· + eⱼ), f (n - eⱼ) = 0 := by
    intro n hn
    simp only [Finset.mem_image, not_exists, not_and] at hn
    exact hf _ fun hmem ↦ hn _ hmem (sub_add_cancel n eⱼ)
  refine ⟨S', hS'_supp, fun x ↦ ?_⟩
  have hlin : finsetFourier S' (fun n ↦ discreteGrad f n j) x =
      finsetFourier S' f x - finsetFourier S' (fun n ↦ f (n - eⱼ)) x := by
    unfold finsetFourier trigPoly
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [discreteGrad_apply, eⱼ, Complex.ofReal_sub]
    ring
  rw [hlin, finsetFourier_congr_support hf_S' hf,
    finsetFourier_congr_support
      (fun n hn ↦ hshift_supp n fun h ↦ hn (Finset.mem_union.mpr (Or.inr h)))
      hshift_supp,
    finsetFourier_shift_sub, torusChar_single_one]
  ring

private theorem cos_eq_one_sub_two_sin_sq_half (t : ℝ) :
    Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
  have h1 := Real.cos_two_mul' (t / 2)
  have ht : 2 * (t / 2) = t := by ring
  rw [ht] at h1
  have h2 := Real.cos_sq_add_sin_sq (t / 2)
  linarith

private theorem two_sub_exp_sub_exp_eq_four_sin_sq (t : ℝ) :
    (2 : ℂ) - Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ)) =
      ((4 * (Real.sin (t / 2)) ^ 2 : ℝ) : ℂ) := by
  have h1 : Complex.exp (Complex.I * (t : ℂ)) = Complex.cos t + Complex.sin t * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have h2 : Complex.exp (-Complex.I * (t : ℂ)) = Complex.cos t - Complex.sin t * Complex.I := by
    have heq : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2]
  have hcos := cos_eq_one_sub_two_sin_sq_half t
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.re_ofNat, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
      Complex.I_im, mul_one, add_zero, sub_zero, Complex.ofReal_re]
    rw [hcos]
    ring
  · simp only [Complex.sub_im, Complex.im_ofNat, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, mul_one, Complex.sin_ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.ofReal_im]
    ring

private theorem normSq_one_sub_exp_eq_four_sin_sq (t : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-Complex.I * (t : ℂ))‖ ^ 2 = 4 * (Real.sin (t / 2)) ^ 2 := by
  have h : (1 : ℂ) - Complex.exp (-Complex.I * (t : ℂ)) =
      ((1 - Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    have heq : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have htrig : (Real.cos t) ^ 2 + (Real.sin t) ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hcos := cos_eq_one_sub_two_sin_sq_half t
  nlinarith

private theorem exists_finsetFourier_discreteLaplacian {d : ℕ} {f : LatticePoint d → ℝ}
    {S : Finset (LatticePoint d)} (hf : ∀ n ∉ S, f n = 0) :
    ∃ S' : Finset (LatticePoint d),
      (∀ n ∉ S', discreteLaplacian f n = 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        finsetFourier S' (discreteLaplacian f) x =
          ((4 * torusWeight d x : ℝ) : ℂ) * finsetFourier S f x := by
  classical
  let S' : Finset (LatticePoint d) := S ∪ Finset.univ.biUnion fun j : Fin d ↦
    S.image (· + Pi.single j 1) ∪ S.image (· - Pi.single j 1)
  have hS'_supp : ∀ n ∉ S', discreteLaplacian f n = 0 := by
    intro n hn
    simp only [S', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, not_or, not_exists, not_and] at hn
    rw [discreteLaplacian_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hf n hn.1, hf _ (fun hm ↦ (hn.2 j).1 _ hm (sub_add_cancel n _)),
      hf _ (fun hm ↦ (hn.2 j).2 _ hm (add_sub_cancel_right n _))]
    ring
  have hf_S' : ∀ n ∉ S', f n = 0 := fun n hn ↦
    hf n fun hmem ↦ hn (Finset.mem_union.mpr (Or.inl hmem))
  refine ⟨S', hS'_supp, fun x ↦ ?_⟩
  have hsum : finsetFourier S' (discreteLaplacian f) x =
      ∑ j : Fin d, (2 * finsetFourier S' f x -
        finsetFourier S' (fun n ↦ f (n - Pi.single j 1)) x -
        finsetFourier S' (fun n ↦ f (n + Pi.single j 1)) x) := by
    unfold finsetFourier trigPoly
    have hinner : (∑ n ∈ S', (discreteLaplacian f n : ℂ) * torusChar n x) =
        ∑ j : Fin d, (2 * ∑ n ∈ S', (f n : ℂ) * torusChar n x -
          ∑ n ∈ S', ((f (n - Pi.single j 1) : ℝ) : ℂ) * torusChar n x -
          ∑ n ∈ S', ((f (n + Pi.single j 1) : ℝ) : ℂ) * torusChar n x) := by
      have hterm : ∀ n ∈ S', (discreteLaplacian f n : ℂ) * torusChar n x =
          ∑ j : Fin d, ((2 * (f n : ℂ) * torusChar n x -
            ((f (n - Pi.single j 1) : ℝ) : ℂ) * torusChar n x) -
            ((f (n + Pi.single j 1) : ℝ) : ℂ) * torusChar n x) := fun n _ ↦ by
        rw [discreteLaplacian_apply, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congr_arg₂ (· - ·) (congr_arg₂ (· - ·) ?_ rfl) rfl
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    change ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
        (∑ n ∈ S', (discreteLaplacian f n : ℂ) * torusChar n x) = _
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, finsetFourier_congr_support hf_S' hf]
  have hterm : ∀ j : Fin d,
      (2 * finsetFourier S f x -
        finsetFourier S' (fun n ↦ f (n - Pi.single j 1)) x -
        finsetFourier S' (fun n ↦ f (n + Pi.single j 1)) x) =
      ((4 * (Real.sin (x.ofLp j / 2)) ^ 2 : ℝ) : ℂ) * finsetFourier S f x := by
    intro j
    have hs1 : ∀ n ∉ S.image (· + Pi.single j 1), f (n - Pi.single j 1) = 0 := by
      intro n hn
      simp only [Finset.mem_image, not_exists, not_and] at hn
      exact hf _ fun hm ↦ hn _ hm (sub_add_cancel n _)
    have hs2 : ∀ n ∉ S.image (· - Pi.single j 1), f (n + Pi.single j 1) = 0 := by
      intro n hn
      simp only [Finset.mem_image, not_exists, not_and] at hn
      exact hf _ fun hm ↦ hn _ hm (add_sub_cancel_right n _)
    have hs1' : ∀ n ∉ S', f (n - Pi.single j 1) = 0 := fun n hn ↦
      hs1 n fun hm ↦ hn (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_union.mpr (Or.inl hm)⟩)))
    have hs2' : ∀ n ∉ S', f (n + Pi.single j 1) = 0 := fun n hn ↦
      hs2 n fun hm ↦ hn (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_union.mpr (Or.inr hm)⟩)))
    rw [finsetFourier_congr_support hs1' hs1, finsetFourier_congr_support hs2' hs2,
      finsetFourier_shift_sub, finsetFourier_shift_add, torusChar_single_one,
      torusChar_neg_single_one, ← two_sub_exp_sub_exp_eq_four_sin_sq]
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, torusWeight_apply, Finset.mul_sum]

private theorem exists_finsetFourier_discreteLaplacianIter {d : ℕ} (k : ℕ)
    (u : LatticePoint d →₀ ℝ) :
    ∃ S : Finset (LatticePoint d),
      (∀ n ∉ S, discreteLaplacianIter k u n = 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        finsetFourier S (discreteLaplacianIter k u) x =
          (((4 * torusWeight d x) ^ k : ℝ) : ℂ) * latticeFourierTransform u x := by
  induction k with
  | zero =>
    refine ⟨u.support, fun n hn ↦ Finsupp.notMem_support_iff.mp hn, fun x ↦ ?_⟩
    rw [discreteLaplacianIter_zero, latticeFourierTransform_eq_finsetFourier]
    simp
  | succ k ih =>
    obtain ⟨S, hS_supp, hS_four⟩ := ih
    obtain ⟨S', hS'_supp, hS'_four⟩ := exists_finsetFourier_discreteLaplacian hS_supp
    refine ⟨S', hS'_supp, fun x ↦ ?_⟩
    rw [discreteLaplacianIter_succ, hS'_four, hS_four]
    push_cast
    rw [pow_succ']
    ring

private theorem tsum_sq_eq_integral_finsetFourier {d : ℕ} {S : Finset (LatticePoint d)}
    {f : LatticePoint d → ℝ} (hf : ∀ n ∉ S, f n = 0) :
    ∑' n : LatticePoint d, (f n) ^ 2 =
      ∫ x in torusCube d, ‖finsetFourier S f x‖ ^ 2 := by
  have htsum : ∑' n : LatticePoint d, (f n) ^ 2 = ∑ n ∈ S, (f n) ^ 2 :=
    tsum_eq_sum fun n hn ↦ by simp [hf n hn]
  rw [htsum]
  have hint : ∫ x in torusCube d, ‖finsetFourier S f x‖ ^ 2 =
      (((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) ^ 2) *
        ∫ x in torusCube d, ‖trigPoly S (fun n ↦ (f n : ℂ)) x‖ ^ 2 := by
    have hpt : ∀ x, ‖finsetFourier S f x‖ ^ 2 =
        (((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) ^ 2) *
          ‖trigPoly S (fun n ↦ (f n : ℂ)) x‖ ^ 2 := fun x ↦ by
      unfold finsetFourier
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_nonneg (le_of_lt Real.two_pi_pos) _), mul_pow]
    simp_rw [hpt, MeasureTheory.integral_const_mul]
  rw [hint, integral_torusCube_normSq_trigPoly, ← mul_assoc, norm_const_sq_mul_two_pi_pow,
    one_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem tsum_discreteHighGradNormSq_eq_integral {d : ℕ} (m : ℕ)
    (u : LatticePoint d →₀ ℝ) :
    ∑' n : LatticePoint d, discreteHighGradNormSq m u n =
      ∫ x in torusCube d, (4 * torusWeight d x) ^ m * ‖latticeFourierTransform u x‖ ^ 2 := by
  by_cases hm : Even m
  · obtain ⟨S, hS_supp, hS_four⟩ := exists_finsetFourier_discreteLaplacianIter (m / 2) u
    have htsum : ∑' n : LatticePoint d, discreteHighGradNormSq m u n =
        ∑' n : LatticePoint d, (discreteLaplacianIter (m / 2) u n) ^ 2 := by
      congr 1
      ext n
      exact discreteHighGradNormSq_even hm u n
    rw [htsum, tsum_sq_eq_integral_finsetFourier hS_supp]
    congr 1
    ext x
    rw [hS_four, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (pow_nonneg (mul_nonneg (by norm_num) (torusWeight_nonneg d x)) _), mul_pow, ← pow_mul,
      Nat.div_mul_cancel (even_iff_two_dvd.mp hm)]
  · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm
    obtain ⟨S, hS_supp, hS_four⟩ := exists_finsetFourier_discreteLaplacianIter ((m - 1) / 2) u
    have htsum : ∑' n : LatticePoint d, discreteHighGradNormSq m u n =
        ∑ j : Fin d, ∑' n : LatticePoint d,
          (discreteGrad (discreteLaplacianIter ((m - 1) / 2) u) n j) ^ 2 := by
      have hpt : ∀ n, discreteHighGradNormSq m u n =
          ∑ j : Fin d, (discreteGrad (discreteLaplacianIter ((m - 1) / 2) u) n j) ^ 2 := fun n ↦ by
        rw [discreteHighGradNormSq_odd hm_odd, discreteGradSq_apply]
      simp_rw [hpt]
      exact Summable.tsum_finsetSum fun j _ ↦ by
        obtain ⟨Sj, hSj, _⟩ := exists_finsetFourier_discreteGrad hS_supp j
        exact summable_of_ne_finset_zero fun n hn ↦ by rw [hSj n hn]; norm_num
    rw [htsum]
    have hterm : ∀ j : Fin d,
        (∑' n : LatticePoint d,
          (discreteGrad (discreteLaplacianIter ((m - 1) / 2) u) n j) ^ 2) =
        ∫ x in torusCube d,
          (4 * (Real.sin (x.ofLp j / 2)) ^ 2) *
            ((4 * torusWeight d x) ^ ((m - 1) / 2 * 2) * ‖latticeFourierTransform u x‖ ^ 2) := by
      intro j
      obtain ⟨Sj, hSj_supp, hSj_four⟩ := exists_finsetFourier_discreteGrad hS_supp j
      rw [tsum_sq_eq_integral_finsetFourier hSj_supp]
      congr 1
      ext x
      rw [hSj_four, hS_four, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (mul_nonneg (by norm_num) (torusWeight_nonneg d x)) _),
        mul_pow, mul_pow, normSq_one_sub_exp_eq_four_sin_sq, ← pow_mul]
    simp_rw [hterm]
    rw [← setIntegral_finset_sum]
    · congr 1
      ext x
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← torusWeight_apply, ← mul_assoc, ← pow_succ']
      have hexp : (m - 1) / 2 * 2 + 1 = m := by
        obtain ⟨r, rfl⟩ := hm_odd
        omega
      rw [hexp]
    · intro j _
      have hfour_cont : Continuous (latticeFourierTransform u) :=
        continuous_const.mul (continuous_trigPoly u.support _)
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
          (4 * (Real.sin (x.ofLp j / 2)) ^ 2) *
            ((4 * torusWeight d x) ^ ((m - 1) / 2 * 2) * ‖latticeFourierTransform u x‖ ^ 2)) :=
        (continuous_const.mul
          ((Real.continuous_sin.comp ((EuclideanSpace.proj j).continuous.div_const 2)).pow 2)).mul
          (((continuous_const.mul (contDiff_torusWeight d 0).continuous).pow _).mul
            (hfour_cont.norm.pow 2))
      exact hcont.continuousOn.integrableOn_compact (isCompact_torusCube d)

end PlancherelAndDiscreteSymbols

section MainResults

/-- **Lemma 1.2 and `\eqref{Psim}` of Huang–Ye (`arXiv:2607.23057v1`)**:
For any $m \in \mathbb{N}$ and $u \in \mathcal{E}_0(\mathbb{Z}^d)$, letting
$\Psi_1 = \mathrm{Re}\,\Phi$ and $\Psi_2 = \mathrm{Im}\,\Phi$ where
$\Phi(x) = (-i)^m \mathcal{F}\{u(n)/|n|^{2m}\}(x)$, both weighted lattice norms equal the
corresponding torus integrals summed over $\Psi_1$ and $\Psi_2$. -/
theorem lattice_fourier_parseval_identities {d : ℕ} (m : ℕ)
    (u : LatticePoint d →₀ ℝ) (hu : IsVanishingOrigin u) :
    (∑' n : LatticePoint d, (if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) =
      (∫ x in torusCube d,
        torusHighGradNormSq m (fun y ↦ (latticePotentialTransform m u y).re) x) +
      (∫ x in torusCube d,
        torusHighGradNormSq m (fun y ↦ (latticePotentialTransform m u y).im) x)) ∧
    (∑' n : LatticePoint d, discreteHighGradNormSq m u n =
      (4 : ℝ) ^ m *
        ((∫ x in torusCube d,
            torusHighGradNormSq (2 * m) (fun y ↦ (latticePotentialTransform m u y).re) x *
              (torusWeight d x) ^ m) +
         (∫ x in torusCube d,
            torusHighGradNormSq (2 * m) (fun y ↦ (latticePotentialTransform m u y).im) x *
              (torusWeight d x) ^ m))) := by
  let c₀ : LatticePoint d → ℂ := fun n ↦
    (-Complex.I) ^ m * ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) * (potentialCoeff m u n : ℂ)
  have hPhi_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      latticePotentialTransform m u y = trigPoly u.support c₀ y := by
    intro y
    rw [latticePotentialTransform_eq_finsetFourier]
    unfold finsetFourier trigPoly
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by dsimp only [c₀]; ring
  have hΨ₁_eq : (fun y ↦ (latticePotentialTransform m u y).re) =
      fun y ↦ (trigPoly u.support c₀ y).re :=
    funext fun y ↦ congr_arg Complex.re (hPhi_eq y)
  have hΨ₂_eq : (fun y ↦ (latticePotentialTransform m u y).im) =
      fun y ↦ (trigPoly u.support c₀ y).im :=
    funext fun y ↦ congr_arg Complex.im (hPhi_eq y)
  constructor
  · have htsum : ∑' n : LatticePoint d,
        (if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) =
        ∑ n ∈ u.support, (if n = 0 then 0 else (u n) ^ 2 / (latticeNormSq n) ^ m) :=
      tsum_eq_sum fun n hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]
    rw [htsum, hΨ₁_eq, hΨ₂_eq]
    by_cases hm_even : Even m
    · have h1 : (fun x ↦ torusHighGradNormSq m (fun y ↦ (trigPoly u.support c₀ y).re) x) =
          fun x ↦ (trigPoly u.support (fun n ↦
            c₀ n * ((-1 : ℂ) ^ (m / 2) * ((latticeNormSq n : ℝ) ^ (m / 2) : ℂ))) x).re ^ 2 := by
        ext x
        rw [torusHighGradNormSq_even hm_even, torusLaplacianIter_trigPoly_re]
      have h2 : (fun x ↦ torusHighGradNormSq m (fun y ↦ (trigPoly u.support c₀ y).im) x) =
          fun x ↦ (trigPoly u.support (fun n ↦
            c₀ n * ((-1 : ℂ) ^ (m / 2) * ((latticeNormSq n : ℝ) ^ (m / 2) : ℂ))) x).im ^ 2 := by
        ext x
        rw [torusHighGradNormSq_even hm_even, torusLaplacianIter_trigPoly_im]
      rw [h1, h2, re_sq_add_im_sq_trigPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hn : n = 0
      · simp [hn, c₀, potentialCoeff]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
        have hnorm_fac : ‖c₀ n * ((-1 : ℂ) ^ (m / 2) * ((latticeNormSq n : ℝ) ^ (m / 2) : ℂ))‖ ^ 2 =
            ‖c₀ n‖ ^ 2 * ((latticeNormSq n) ^ (m / 2)) ^ 2 := by
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (latticeNormSq_nonneg n), mul_pow]
        rw [hnorm_fac, ← mul_assoc, norm_c0_sq m u hn]
        have hpow : ((latticeNormSq n) ^ (m / 2)) ^ 2 = (latticeNormSq n) ^ m := by
          rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp hm_even)]
        rw [hpow]
        have hpos : 0 < (latticeNormSq n) ^ m := pow_pos (latticeNormSq_pos hn) m
        field_simp [ne_of_gt hpos]
    · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_even
      let r : ℕ := (m - 1) / 2
      have hr : 2 * r + 1 = m := by
        obtain ⟨k, rfl⟩ := hm_odd
        omega
      let c₁ : LatticePoint d → ℂ := fun n ↦
        c₀ n * ((-1 : ℂ) ^ r * ((latticeNormSq n : ℝ) ^ r : ℂ))
      have hre_pt : ∀ x, torusHighGradNormSq m (fun y ↦ (trigPoly u.support c₀ y).re) x =
          ∑ j : Fin d,
            (trigPoly u.support (fun n ↦ c₁ n * (-Complex.I * (n j : ℂ))) x).re ^ 2 := by
        intro x
        rw [torusHighGradNormSq_odd hm_odd, torusGradSq_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlap : torusLaplacianIter r (fun y ↦ (trigPoly u.support c₀ y).re) =
            fun y ↦ (trigPoly u.support c₁ y).re :=
          funext (torusLaplacianIter_trigPoly_re u.support c₀ r)
        rw [hlap, torusPartial_trigPoly_re]
      have him_pt : ∀ x, torusHighGradNormSq m (fun y ↦ (trigPoly u.support c₀ y).im) x =
          ∑ j : Fin d,
            (trigPoly u.support (fun n ↦ c₁ n * (-Complex.I * (n j : ℂ))) x).im ^ 2 := by
        intro x
        rw [torusHighGradNormSq_odd hm_odd, torusGradSq_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlap : torusLaplacianIter r (fun y ↦ (trigPoly u.support c₀ y).im) =
            fun y ↦ (trigPoly u.support c₁ y).im :=
          funext (torusLaplacianIter_trigPoly_im u.support c₀ r)
        rw [hlap, torusPartial_trigPoly_im]
      simp_rw [hre_pt, him_pt]
      rw [setIntegral_finset_sum, setIntegral_finset_sum, ← Finset.sum_add_distrib]
      · simp_rw [re_sq_add_im_sq_trigPoly]
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hjsum : ∑ j : Fin d, ‖c₁ n * (-Complex.I * (n j : ℂ))‖ ^ 2 =
            ‖c₁ n‖ ^ 2 * latticeNormSq n := by
          simp_rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast,
            mul_pow, ← Finset.mul_sum, latticeNormSq_apply, sq_abs]
        rw [hjsum]
        by_cases hn : n = 0
        · simp [hn, c₁, c₀, potentialCoeff]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
          have hnorm_fac : ‖c₁ n‖ ^ 2 = ‖c₀ n‖ ^ 2 * ((latticeNormSq n) ^ r) ^ 2 := by
            simp only [c₁, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (latticeNormSq_nonneg n), mul_pow]
          have hpow : ((latticeNormSq n) ^ r) ^ 2 * latticeNormSq n = (latticeNormSq n) ^ m := by
            rw [← pow_mul, mul_comm r 2, ← pow_succ, hr]
          have hpos : 0 < (latticeNormSq n) ^ m := pow_pos (latticeNormSq_pos hn) m
          symm
          calc
            (2 * Real.pi : ℝ) ^ d * (‖c₁ n‖ ^ 2 * latticeNormSq n)
                = ((2 * Real.pi : ℝ) ^ d * ‖c₀ n‖ ^ 2) *
                    (((latticeNormSq n) ^ r) ^ 2 * latticeNormSq n) := by rw [hnorm_fac]; ring
            _ = ((u n) ^ 2 / ((latticeNormSq n) ^ m) ^ 2) * (latticeNormSq n) ^ m := by
                rw [norm_c0_sq m u hn, hpow]
            _ = (u n) ^ 2 / (latticeNormSq n) ^ m := by field_simp [ne_of_gt hpos]
      · intro j _
        exact ((Complex.continuous_im.comp
          (continuous_trigPoly u.support _)).pow 2).continuousOn.integrableOn_compact
          (isCompact_torusCube d)
      · intro j _
        exact ((Complex.continuous_re.comp
          (continuous_trigPoly u.support _)).pow 2).continuousOn.integrableOn_compact
          (isCompact_torusCube d)
  · rw [tsum_discreteHighGradNormSq_eq_integral, hΨ₁_eq, hΨ₂_eq]
    have h2m_even : Even (2 * m) := even_two_mul m
    have h2m_div : (2 * m) / 2 = m := Nat.mul_div_right m (by norm_num)
    let c₂ : LatticePoint d → ℂ := fun n ↦
      c₀ n * ((-1 : ℂ) ^ m * ((latticeNormSq n : ℝ) ^ m : ℂ))
    have hre_pt : ∀ x, torusHighGradNormSq (2 * m) (fun y ↦ (trigPoly u.support c₀ y).re) x =
        (trigPoly u.support c₂ x).re ^ 2 := fun x ↦ by
      rw [torusHighGradNormSq_even h2m_even, h2m_div, torusLaplacianIter_trigPoly_re]
    have him_pt : ∀ x, torusHighGradNormSq (2 * m) (fun y ↦ (trigPoly u.support c₀ y).im) x =
        (trigPoly u.support c₂ x).im ^ 2 := fun x ↦ by
      rw [torusHighGradNormSq_even h2m_even, h2m_div, torusLaplacianIter_trigPoly_im]
    simp_rw [hre_pt, him_pt]
    have hsum_norm : ∀ x,
        (trigPoly u.support c₂ x).re ^ 2 + (trigPoly u.support c₂ x).im ^ 2 =
        ‖latticeFourierTransform u x‖ ^ 2 := by
      intro x
      have hfactor : trigPoly u.support c₂ x = (Complex.I ^ m) * latticeFourierTransform u x := by
        rw [latticeFourierTransform_eq_finsetFourier]
        unfold finsetFourier trigPoly
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : n = 0
        · subst hn
          have hu0 : u 0 = 0 := hu
          simp [c₂, c₀, potentialCoeff, hu0]
        · have hpos : (latticeNormSq n) ^ m ≠ 0 := ne_of_gt (pow_pos (latticeNormSq_pos hn) m)
          have hdiv : ((u n / (latticeNormSq n) ^ m : ℝ) : ℂ) * ((latticeNormSq n : ℝ) ^ m : ℂ) =
              (u n : ℂ) := by
            norm_cast
            exact div_mul_cancel₀ (u n) hpos
          have hi : (-Complex.I) ^ m * (-1 : ℂ) ^ m = Complex.I ^ m := by
            rw [← mul_pow]
            ring
          calc
            c₂ n * torusChar n x
                = ((-Complex.I) ^ m * (-1 : ℂ) ^ m) *
                    ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
                    (((u n / (latticeNormSq n) ^ m : ℝ) : ℂ) *
                      ((latticeNormSq n : ℝ) ^ m : ℂ)) * torusChar n x := by
                  simp only [c₂, c₀, potentialCoeff, hn, ↓reduceIte]
                  ring
            _ = Complex.I ^ m * (((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
                  ((u n : ℂ) * torusChar n x)) := by
                  rw [hi, hdiv]
                  ring
      have hsq : (trigPoly u.support c₂ x).re ^ 2 + (trigPoly u.support c₂ x).im ^ 2 =
          ‖trigPoly u.support c₂ x‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [hsq, hfactor, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have hint1 : MeasureTheory.IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (trigPoly u.support c₂ x).re ^ 2 * (torusWeight d x) ^ m) (torusCube d) :=
      (((Complex.continuous_re.comp
        (continuous_trigPoly u.support c₂)).pow 2).mul
        ((contDiff_torusWeight d 0).continuous.pow m)).continuousOn.integrableOn_compact
        (isCompact_torusCube d)
    have hint2 : MeasureTheory.IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (trigPoly u.support c₂ x).im ^ 2 * (torusWeight d x) ^ m) (torusCube d) :=
      (((Complex.continuous_im.comp
        (continuous_trigPoly u.support c₂)).pow 2).mul
        ((contDiff_torusWeight d 0).continuous.pow m)).continuousOn.integrableOn_compact
        (isCompact_torusCube d)
    rw [← MeasureTheory.integral_add hint1 hint2, ← MeasureTheory.integral_const_mul]
    congr 1
    ext x
    calc
      (4 * torusWeight d x) ^ m * ‖latticeFourierTransform u x‖ ^ 2
          = (4 : ℝ) ^ m * (‖latticeFourierTransform u x‖ ^ 2 * (torusWeight d x) ^ m) := by
            rw [mul_pow]; ring
      _ = (4 : ℝ) ^ m *
            (((trigPoly u.support c₂ x).re ^ 2 + (trigPoly u.support c₂ x).im ^ 2) *
              (torusWeight d x) ^ m) := by rw [hsum_norm]
      _ = (4 : ℝ) ^ m *
            ((trigPoly u.support c₂ x).re ^ 2 * (torusWeight d x) ^ m +
             (trigPoly u.support c₂ x).im ^ 2 * (torusWeight d x) ^ m) := by ring

/-- **Lower bound reduction (`Huang-Ye.tex` lines 716–719)**:
For all $d \ge 1$ and $m \in \mathbb{N}$, the sharp lattice Hardy–Rellich constant satisfies
$\mathcal{C}_{m,d} \ge 4^m C_{d,2m,m,m}$. -/
theorem four_pow_mul_torusHardyRellichConst_le_lattice (m d : ℕ) (hd : 1 ≤ d) :
    (4 : ℝ) ^ m * torusHardyRellichConst d (2 * m) m m ≤ latticeHardyRellichConst m d := by
  rw [latticeHardyRellichConst_def]
  refine le_csSup (bddAbove_latticeHardyRellichSet m d hd) ?_
  intro u hu
  let Ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (latticePotentialTransform m u x).re
  let Ψ₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (latticePotentialTransform m u x).im
  have hspec1 := torusHardyRellichConst_spec d (2 * m) m m Ψ₁
    (isZeroMeanTorusSmooth_of_top (isZeroMeanTorusSmooth_re_latticePotentialTransform m u))
  have hspec2 := torusHardyRellichConst_spec d (2 * m) m m Ψ₂
    (isZeroMeanTorusSmooth_of_top (isZeroMeanTorusSmooth_im_latticePotentialTransform m u))
  have hexp : m + m - 2 * m = 0 := by omega
  simp only [hexp, pow_zero, mul_one] at hspec1 hspec2
  obtain ⟨hid1, hid2⟩ := lattice_fourier_parseval_identities m u hu
  rw [hid1, hid2]
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ m := pow_nonneg (by norm_num) m
  nlinarith

end MainResults

section UpperBoundTestFunction

/-- The explicit test function $u_1(n) = \frac{(2\pi)^{d/2}}{2}(\delta_{e_1} - \delta_{-e_1})$
supported on $\{|n| = 1\}$ (`Huang-Ye.tex` line 733). -/
@[expose] noncomputable def latticeSinTestFn (d : ℕ) (hd : 1 ≤ d) : LatticePoint d →₀ ℝ :=
  (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) •
    (Finsupp.single (Pi.single ⟨0, hd⟩ 1) 1 - Finsupp.single (-Pi.single ⟨0, hd⟩ 1) 1)

theorem latticeSinTestFn_def (d : ℕ) (hd : 1 ≤ d) :
    latticeSinTestFn d hd =
      (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) •
        (Finsupp.single (Pi.single ⟨0, hd⟩ 1) 1 - Finsupp.single (-Pi.single ⟨0, hd⟩ 1) 1) :=
  rfl

@[simp]
theorem latticeSinTestFn_apply (d : ℕ) (hd : 1 ≤ d) (n : LatticePoint d) :
    latticeSinTestFn d hd n =
      (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) *
        ((Finsupp.single (Pi.single ⟨0, hd⟩ 1) (1 : ℝ) n) -
         (Finsupp.single (-Pi.single ⟨0, hd⟩ 1) (1 : ℝ) n)) := by
  simp [latticeSinTestFn]

/-- The test function $u_1$ vanishes at the origin $0 \in \mathbb{Z}^d$. -/
theorem isVanishingOrigin_latticeSinTestFn (d : ℕ) (hd : 1 ≤ d) :
    IsVanishingOrigin (latticeSinTestFn d hd) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : LatticePoint d := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have := congr_fun h i₀
    simp [e₀] at this
  have hneg : -e₀ ≠ 0 := neg_ne_zero.mpr he₀
  rw [isVanishingOrigin_iff, latticeSinTestFn_apply]
  change (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) *
    ((Finsupp.single e₀ (1 : ℝ) 0) - (Finsupp.single (-e₀) (1 : ℝ) 0)) = 0
  simp only [Finsupp.single_apply]
  split_ifs <;> simp_all

private theorem torusHighGradNormSq_const_mul {d : ℕ} (r : ℕ) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ ⊤ φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq r (fun y ↦ c * φ y) x = c ^ 2 * torusHighGradNormSq r φ x := by
  have hpartial : ∀ (j : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      Differentiable ℝ ψ → ∀ y, torusPartial j (fun z ↦ c * ψ z) y = c * torusPartial j ψ y := by
    intro j ψ hψ y
    rw [torusPartial_apply, torusPartial_apply, fderiv_const_mul (hψ y) c, smul_apply, smul_eq_mul]
  have hlap_iter : ∀ k : ℕ,
      (torusLaplacianIter k (fun y ↦ c * φ y) = fun y ↦ c * torusLaplacianIter k φ y) ∧
        ContDiff ℝ ⊤ (torusLaplacianIter k φ) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hφ⟩
    | succ k ih =>
      obtain ⟨heq, hsmooth⟩ := ih
      have hlap_smooth : ContDiff ℝ ⊤ (torusLaplacian (torusLaplacianIter k φ)) := by
        refine ContDiff.sum fun j _ ↦ ?_
        have hp1 : ContDiff ℝ ⊤ (torusPartial j (torusLaplacianIter k φ)) :=
          (hsmooth.fderiv_right le_top).clm_apply contDiff_const
        exact (hp1.fderiv_right le_top).clm_apply contDiff_const
      refine ⟨funext fun y ↦ ?_, hlap_smooth⟩
      rw [torusLaplacianIter_succ, torusLaplacian_apply, heq]
      have h1 : ∀ j : Fin d,
          torusPartial j (fun z ↦ c * torusLaplacianIter k φ z) =
            fun z ↦ c * torusPartial j (torusLaplacianIter k φ) z :=
        fun j ↦ funext (hpartial j _ (hsmooth.differentiable (by simp)))
      simp_rw [h1]
      have hp_smooth : ∀ j : Fin d, ContDiff ℝ ⊤ (torusPartial j (torusLaplacianIter k φ)) :=
        fun j ↦ (hsmooth.fderiv_right le_top).clm_apply contDiff_const
      have h2 : ∀ j : Fin d,
          torusPartial j (fun z ↦ c * torusPartial j (torusLaplacianIter k φ) z) y =
            c * torusPartial j (torusPartial j (torusLaplacianIter k φ)) y :=
        fun j ↦ hpartial j _ ((hp_smooth j).differentiable (by simp)) y
      simp_rw [h2, ← Finset.mul_sum, torusLaplacianIter_succ, torusLaplacian_apply]
  rw [torusHighGradNormSq_apply, torusHighGradNormSq_apply]
  split_ifs
  · rw [(hlap_iter (r / 2)).1]
    ring
  · obtain ⟨heq, hsmooth⟩ := hlap_iter ((r - 1) / 2)
    rw [heq, torusGradSq_apply, torusGradSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpartial j _ (hsmooth.differentiable (by simp)) x]
    ring

private theorem latticePotentialTransform_latticeSinTestFn (m d : ℕ) (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    latticePotentialTransform m (latticeSinTestFn d hd) x =
      (-Complex.I) ^ (m + 1) * (Real.sin (x.ofLp ⟨0, hd⟩) : ℂ) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : LatticePoint d := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have := congr_fun h i₀
    simp [e₀] at this
  have hneg : -e₀ ≠ 0 := neg_ne_zero.mpr he₀
  have hne : e₀ ≠ -e₀ := by
    intro h
    have := congr_fun h i₀
    simp [e₀] at this
  have hsupp : ∀ n ∉ ({e₀, -e₀} : Finset (LatticePoint d)),
      potentialCoeff m (latticeSinTestFn d hd) n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    unfold potentialCoeff
    split_ifs with hn0
    · rfl
    · rw [latticeSinTestFn_apply]
      change (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) *
        ((Finsupp.single e₀ (1 : ℝ) n) - (Finsupp.single (-e₀) (1 : ℝ) n)) /
        (latticeNormSq n) ^ m = 0
      simp only [Finsupp.single_apply, Ne.symm hn.1, Ne.symm hn.2, ↓reduceIte, sub_self,
        mul_zero, zero_div]
  rw [latticePotentialTransform_eq_finsetFourier,
    finsetFourier_congr_support
      (fun n hn ↦ by simp [potentialCoeff, Finsupp.notMem_support_iff.mp hn]) hsupp,
    finsetFourier, trigPoly, Finset.sum_pair hne]
  have hnorm : latticeNormSq e₀ = 1 := by
    dsimp only [e₀]
    rw [latticeNormSq_single]
    norm_num
  have hc1 : potentialCoeff m (latticeSinTestFn d hd) e₀ =
      ((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2 := by
    unfold potentialCoeff
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he₀), latticeSinTestFn_apply]
    change (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) *
      ((Finsupp.single e₀ (1 : ℝ) e₀) - (Finsupp.single (-e₀) (1 : ℝ) e₀)) /
      (latticeNormSq e₀) ^ m = ((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2
    simp only [Finsupp.single_apply, ↓reduceIte, hnorm, one_pow, div_one]
    split_ifs with h
    · exact absurd h hne.symm
    · ring
  have hc2 : potentialCoeff m (latticeSinTestFn d hd) (-e₀) =
      -(((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) := by
    unfold potentialCoeff
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), latticeSinTestFn_apply]
    change (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) *
      ((Finsupp.single e₀ (1 : ℝ) (-e₀)) - (Finsupp.single (-e₀) (1 : ℝ) (-e₀))) /
      (latticeNormSq (-e₀)) ^ m = -(((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2)
    simp only [Finsupp.single_apply, ↓reduceIte, latticeNormSq_neg, hnorm, one_pow, div_one]
    split_ifs with h
    · exact absurd h hne
    · ring
  rw [hc1, hc2, torusChar_single_one, torusChar_neg_single_one]
  have hpow : ((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
      ((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add Real.two_pi_pos, neg_add_cancel, Real.rpow_zero]
  have hpowC : (((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
      (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hpow
  have hsin : Complex.exp (-Complex.I * (x.ofLp i₀ : ℂ)) -
      Complex.exp (Complex.I * (x.ofLp i₀ : ℂ)) =
      -2 * Complex.I * (Real.sin (x.ofLp i₀) : ℂ) := by
    have h1 : Complex.exp (Complex.I * (x.ofLp i₀ : ℂ)) =
        Complex.cos (x.ofLp i₀) + Complex.sin (x.ofLp i₀) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    have h2 : Complex.exp (-Complex.I * (x.ofLp i₀ : ℂ)) =
        Complex.cos (x.ofLp i₀) - Complex.sin (x.ofLp i₀) * Complex.I := by
      have heq : -Complex.I * (x.ofLp i₀ : ℂ) = ((-x.ofLp i₀ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [h1, h2]
    simp only [Complex.ofReal_sin]
    ring
  have hcast1 : (( (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2 : ℝ) ) : ℂ) =
      (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) / 2 := by
    push_cast; rfl
  have hcast2 : (( -(((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2)) / 2) : ℝ) : ℂ) =
      -((((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) / 2) := by
    push_cast; rfl
  rw [hcast1, hcast2]
  calc
    (-Complex.I) ^ m * (((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) *
        ((((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2) : ℝ) / 2) *
            Complex.exp (-Complex.I * (x.ofLp i₀ : ℂ)) +
          -(((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2) : ℝ) / 2) *
            Complex.exp (Complex.I * (x.ofLp i₀ : ℂ))))
        = (-Complex.I) ^ m *
            (((((2 * Real.pi : ℝ) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
              (((2 * Real.pi : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) / 2) *
            (Complex.exp (-Complex.I * (x.ofLp i₀ : ℂ)) -
              Complex.exp (Complex.I * (x.ofLp i₀ : ℂ))) := by ring
    _ = (-Complex.I) ^ m * (1 / 2) * (-2 * Complex.I * (Real.sin (x.ofLp i₀) : ℂ)) := by
        rw [hpowC, hsin]
    _ = (-Complex.I) ^ (m + 1) * (Real.sin (x.ofLp ⟨0, hd⟩) : ℂ) := by
        rw [pow_succ']; ring

/-- **Rayleigh quotient upper bound on $\varphi_1(x) = \sin(x_1)$ (`Huang-Ye.tex` lines 733–736)**:
Evaluating the lattice Hardy–Rellich inequality on $u_1$ yields
$\mathcal{C}_{m,d} \int_{\mathbb{T}^d} |D^m \sin(x_1)|^2\,dx \le
4^m \int_{\mathbb{T}^d} |D^{2m} \sin(x_1)|^2 \omega(x)^m\,dx$. -/
theorem latticeHardyRellichConst_le_torus_sin_ratio (m d : ℕ) (hd : 1 ≤ d) :
    latticeHardyRellichConst m d *
        (∫ x in torusCube d, torusHighGradNormSq m (fun y ↦ Real.sin (y.ofLp ⟨0, hd⟩)) x) ≤
      (4 : ℝ) ^ m *
        (∫ x in torusCube d,
          torusHighGradNormSq (2 * m) (fun y ↦ Real.sin (y.ofLp ⟨0, hd⟩)) x *
            (torusWeight d x) ^ m) := by
  let u₁ := latticeSinTestFn d hd
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
  let φ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.sin (y.ofLp ⟨0, hd⟩)
  let c : ℂ := (-Complex.I) ^ (m + 1)
  have hφ₁_smooth : ContDiff ℝ ⊤ φ₁ := Real.contDiff_sin.comp L.contDiff
  have hΨ₁ : (fun y ↦ (latticePotentialTransform m u₁ y).re) = fun y ↦ c.re * φ₁ y := by
    ext y
    rw [latticePotentialTransform_latticeSinTestFn, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hΨ₂ : (fun y ↦ (latticePotentialTransform m u₁ y).im) = fun y ↦ c.im * φ₁ y := by
    ext y
    rw [latticePotentialTransform_latticeSinTestFn, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
  have hc_norm : c.re ^ 2 + c.im ^ 2 = 1 := by
    have hnorm : ‖c‖ ^ 2 = 1 := by simp [c]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnorm
    simpa [sq] using hnorm
  obtain ⟨hid1, hid2⟩ :=
    lattice_fourier_parseval_identities m u₁ (isVanishingOrigin_latticeSinTestFn d hd)
  rw [hΨ₁, hΨ₂] at hid1 hid2
  have h1_eq : (∫ x in torusCube d, torusHighGradNormSq m (fun y ↦ c.re * φ₁ y) x) +
      (∫ x in torusCube d, torusHighGradNormSq m (fun y ↦ c.im * φ₁ y) x) =
      ∫ x in torusCube d, torusHighGradNormSq m φ₁ x := by
    simp_rw [torusHighGradNormSq_const_mul m _ φ₁ hφ₁_smooth, MeasureTheory.integral_const_mul]
    linear_combination hc_norm * ∫ x in torusCube d, torusHighGradNormSq m φ₁ x
  have h2_eq : (∫ x in torusCube d, torusHighGradNormSq (2 * m) (fun y ↦ c.re * φ₁ y) x *
        (torusWeight d x) ^ m) +
      (∫ x in torusCube d, torusHighGradNormSq (2 * m) (fun y ↦ c.im * φ₁ y) x *
        (torusWeight d x) ^ m) =
      ∫ x in torusCube d, torusHighGradNormSq (2 * m) φ₁ x * (torusWeight d x) ^ m := by
    have hpt1 : ∀ x, torusHighGradNormSq (2 * m) (fun y ↦ c.re * φ₁ y) x * (torusWeight d x) ^ m =
        c.re ^ 2 * (torusHighGradNormSq (2 * m) φ₁ x * (torusWeight d x) ^ m) := fun x ↦ by
      rw [torusHighGradNormSq_const_mul (2 * m) _ φ₁ hφ₁_smooth]; ring
    have hpt2 : ∀ x, torusHighGradNormSq (2 * m) (fun y ↦ c.im * φ₁ y) x * (torusWeight d x) ^ m =
        c.im ^ 2 * (torusHighGradNormSq (2 * m) φ₁ x * (torusWeight d x) ^ m) := fun x ↦ by
      rw [torusHighGradNormSq_const_mul (2 * m) _ φ₁ hφ₁_smooth]; ring
    simp_rw [hpt1, hpt2, MeasureTheory.integral_const_mul]
    linear_combination hc_norm *
      ∫ x in torusCube d, torusHighGradNormSq (2 * m) φ₁ x * (torusWeight d x) ^ m
  have hspec := latticeHardyRellichConst_spec m d u₁ (isVanishingOrigin_latticeSinTestFn d hd)
  rw [hid1, h1_eq, hid2, h2_eq] at hspec
  exact hspec

end UpperBoundTestFunction

end Papers.arxiv_2607_23057
