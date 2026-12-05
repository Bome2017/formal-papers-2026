module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lakshmi Lavanya, "Differentiation and
   Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group",
   arXiv:2610.40508, https://arxiv.org/abs/2610.40508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_40508.KernelRep

import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Shift-Property Characterisation and Equivalence with Differentiation

Formalizes Sections 5 and 6 (`\label{sec:shift}` and `\label{sec:furtherdisc}`) of
R. Lakshmi Lavanya, *Differentiation and Shift Property Characterisations of the Group Fourier
Transform on the Heisenberg Group* (`arXiv:2610.40508`), together with a concrete non-vacuity
witness for the shift-property characterisation.

## Main declarations

- `shiftGenSet`, `inv_mem_shiftGenSet`, `l2Pairing_rightTrans_kernel`,
  `shiftProp_at_iff_ae_cov`: generating family $\mathcal{K}$ of horizontal one-parameter
  subgroups, right-translation kernel formula (`\eqref{genformula}`), and kernel covariance
  equivalence (`\label{lemF}`).
- `covSubgroup`, `eq_prod_shiftGenSet`, `closure_shiftGenSet_eq_top`,
  `ae_cov_of_mem_shiftGenSet`: covariance subgroup closure and $(2n + 4)$-factor commutator
  generation of $\mathbb{H}^n$ by $\mathcal{K}$ (`\label{lemG}`).
- `exists_left_mul_schrodingerRep_of_shift`, `heisenberg_shift_char`,
  `heisenberg_shift_char_ae`, `groupFourierTransformWeak_shift_witness`: kernel collapse
  (`\label{lemH}`), shift-based characterisation of the group Fourier transform
  (`\label{thm:main-shift}`), and concrete non-vacuity witness.
- `rightTransSchwartz`, `hasDerivAt_rightTrans_horizRe`, `hasDerivAt_rightTrans_horizIm`,
  `expIQSchwartz`, `expSPSchwartz`, `hasDerivAt_expIQ_at`, `hasDerivAt_expSP_at`,
  `heisenbergDiffProp_iff_shiftProp`: $L^1$-differentiability of right translations on
  $\mathcal{S}(\mathbb{H}^n)$ and equivalence of the Heisenberg differentiation and shift
  properties (`\label{prop:equiv}`).

## Source correspondence

- `Diiferentiation_and_Shift_Characterisations.tex`, Section 5 (`\label{sec:shift}`,
  lines 800--976) and Section 6 (`\label{sec:furtherdisc}`, `\label{prop:equiv}`,
  lines 978--1046).

-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LineDeriv RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2610_40508

local instance (n : ℕ) : Nonempty (IdentityNhdsHn n) := ⟨⟨Set.univ, isOpen_univ, mem_univ _⟩⟩
local instance (n : ℕ) : IsCodirectedOrder (IdentityNhdsHn n) where
  directed U V := ⟨⟨U.1 ∩ V.1, U.2.1.inter V.2.1, ⟨U.2.2, V.2.2⟩⟩,
    Set.inter_subset_left, Set.inter_subset_right⟩

/-! ### Kernel Right-Translation Covariance (`\label{lemF}`) -/

section KernelCovariance

variable {n : ℕ}

/-- The generating family $\mathcal{K}$ of horizontal one-parameter subgroups
$(se_j, 0)$ and $(ise_j, 0)$ in $\mathbb{H}^n$. -/
def shiftGenSet (n : ℕ) : Set (HeisenbergHn n) :=
  Set.range (fun p : Fin n × ℝ ↦ HeisenbergHn.horizRe p.1 p.2) ∪
    Set.range (fun p : Fin n × ℝ ↦ HeisenbergHn.horizIm p.1 p.2)

theorem horizRe_mem_shiftGenSet (j : Fin n) (s : ℝ) :
    HeisenbergHn.horizRe j s ∈ shiftGenSet n :=
  Or.inl ⟨(j, s), rfl⟩

theorem horizIm_mem_shiftGenSet (j : Fin n) (s : ℝ) :
    HeisenbergHn.horizIm j s ∈ shiftGenSet n :=
  Or.inr ⟨(j, s), rfl⟩

@[simp] theorem horizRe_inv (j : Fin n) (s : ℝ) :
    (HeisenbergHn.horizRe (n := n) j s)⁻¹ = HeisenbergHn.horizRe j (-s) := by
  ext k <;> simp [neg_smul]

@[simp] theorem horizIm_inv (j : Fin n) (s : ℝ) :
    (HeisenbergHn.horizIm (n := n) j s)⁻¹ = HeisenbergHn.horizIm j (-s) := by
  ext k <;> simp [neg_smul]

theorem inv_mem_shiftGenSet {h : HeisenbergHn n} (hh : h ∈ shiftGenSet n) :
    h⁻¹ ∈ shiftGenSet n := by
  rcases hh with ⟨⟨j, s⟩, rfl⟩ | ⟨⟨j, s⟩, rfl⟩
  · rw [horizRe_inv]; exact horizRe_mem_shiftGenSet j (-s)
  · rw [horizIm_inv]; exact horizIm_mem_shiftGenSet j (-s)

/-- Right-translation kernel formula:
$(B_\lambda(R_h f)\varphi, \psi) =
\int_{\mathbb{H}^n} f(g)\,(k_\lambda(gh^{-1})\varphi, \psi)\,dg$. -/
theorem l2Pairing_rightTrans_kernel {B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)}
    {k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)}
    (hk_rep : ∀ (f : L1Hn n) (φ ψ : L2Rn n),
      l2Pairing (B_lam f φ) ψ =
        ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ
          ∂(haarMeasure n))
    (h : HeisenbergHn n) (f : L1Hn n) (φ ψ : L2Rn n) :
    l2Pairing (B_lam (rightTrans h f) φ) ψ =
      ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * l2Pairing (k (g * h⁻¹) φ) ψ
        ∂(haarMeasure n) := by
  rw [hk_rep (rightTrans h f) φ ψ]
  have hae : (fun g : HeisenbergHn n ↦
      (rightTrans h f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ) =ᵐ[haarMeasure n]
      fun g ↦ (f : HeisenbergHn n → ℂ) (g * h) * l2Pairing (k g φ) ψ :=
    (coeFn_rightTrans h f).mono fun g hg ↦ by dsimp only at hg ⊢; rw [hg]
  rw [integral_congr_ae hae]
  let F : HeisenbergHn n → ℂ := fun g ↦ (f : HeisenbergHn n → ℂ) (g * h) * l2Pairing (k g φ) ψ
  have hmp : MeasurePreserving (Homeomorph.mulRight h⁻¹).toMeasurableEquiv
      (haarMeasure n) (haarMeasure n) := measurePreserving_mul_right n h⁻¹
  have hcomp := (hmp.integral_comp' F).symm
  simpa [F, mul_assoc] using hcomp

private lemma ae_eq_zero_of_integral_mul_eq_zero {w : HeisenbergHn n → ℂ}
    (hw : MemLp w ∞ (haarMeasure n))
    (hint : ∀ f : L1Hn n,
      ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * w g ∂(haarMeasure n) = 0) :
    w =ᵐ[haarMeasure n] 0 := by
  let wLp : Lp ℂ ∞ (haarMeasure n) := hw.toLp w
  have hdual : MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ (haarMeasure n) wLp = 0 := by
    ext f
    rw [MeasureTheory.Lp.dualOneEquivSigmaFinite_apply, zero_apply]
    have hae : (fun g : HeisenbergHn n ↦
        (wLp : HeisenbergHn n → ℂ) g * (f : HeisenbergHn n → ℂ) g) =ᵐ[haarMeasure n]
        fun g ↦ (f : HeisenbergHn n → ℂ) g * w g :=
      hw.coeFn_toLp.mono fun g hg ↦ by dsimp only at hg ⊢; rw [hg, mul_comm]
    rw [integral_congr_ae hae, hint f]
  have hwLp0 : wLp = 0 :=
    (MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ (haarMeasure n)).injective
      (by simpa using hdual)
  have h0 : (wLp : HeisenbergHn n → ℂ) =ᵐ[haarMeasure n] 0 := by
    rw [hwLp0]; exact Lp.coeFn_zero ℂ ∞ (haarMeasure n)
  exact hw.coeFn_toLp.symm.trans h0

private lemma exists_countable_dense_l2Rn (n : ℕ) :
    ∃ D : Set (L2Rn n), D.Countable ∧ Dense D :=
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  TopologicalSpace.exists_countable_dense (L2Rn n)

/-- Kernel covariance equivalence: for fixed $\lambda \in \mathbb{R}$ and kernel $k$ representing
$B_\lambda$, the shift property at $\lambda$ holds if and only if
$k(gh) = k(g)\pi_\lambda(h)$ a.e. on $\mathbb{H}^n$ for every $h \in \mathcal{K}$. -/
theorem shiftProp_at_iff_ae_cov {lam : ℝ} {B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)}
    {k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)} {C : ℝ}
    (hk_norm : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (hk_rep : ∀ (f : L1Hn n) (φ ψ : L2Rn n),
      l2Pairing (B_lam f φ) ψ =
        ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ
          ∂(haarMeasure n)) :
    (∀ (j : Fin n) (s : ℝ) (f : L1Hn n),
      B_lam (rightTrans (HeisenbergHn.horizRe j s) f) = B_lam f ∘L expIQ j (-lam * s) ∧
      B_lam (rightTrans (HeisenbergHn.horizIm j s) f) = B_lam f ∘L expSP j (-s)) ↔
      ∀ h ∈ shiftGenSet n, ∀ᵐ g ∂(haarMeasure n),
        k (g * h) = k g ∘L schrodingerRep n lam h := by
  have hC0 : 0 ≤ C := (norm_nonneg (k 1)).trans (hk_norm 1)
  have hsch_re : ∀ (j : Fin n) (s : ℝ),
      schrodingerRep n lam (HeisenbergHn.horizRe j s)⁻¹ = expIQ j (-lam * s) := fun j s ↦ by
    rw [horizRe_inv, schrodingerRep_horizRe, mul_neg, neg_mul]
  have hsch_im : ∀ (j : Fin n) (s : ℝ),
      schrodingerRep n lam (HeisenbergHn.horizIm j s)⁻¹ = expSP j (-s) := fun j s ↦ by
    rw [horizIm_inv, schrodingerRep_horizIm]
  constructor
  · intro hshift h hh
    have hshift_gen : ∀ h₀ ∈ shiftGenSet n, ∀ f : L1Hn n,
        B_lam (rightTrans h₀ f) = B_lam f ∘L schrodingerRep n lam h₀⁻¹ := by
      rintro h₀ (⟨⟨j, s⟩, rfl⟩ | ⟨⟨j, s⟩, rfl⟩) f
      · rw [hsch_re]; exact (hshift j s f).1
      · rw [hsch_im]; exact (hshift j s f).2
    have hinv_cov : ∀ h₀ ∈ shiftGenSet n, ∀ᵐ g ∂(haarMeasure n),
        k (g * h₀⁻¹) = k g ∘L schrodingerRep n lam h₀⁻¹ := fun h₀ hh₀ ↦ by
      obtain ⟨D, hDc, hDd⟩ := exists_countable_dense_l2Rn n
      have : Countable D := hDc.to_subtype
      have hae_pair : ∀ (φ ψ : L2Rn n), ∀ᵐ g ∂(haarMeasure n),
          l2Pairing (k (g * h₀⁻¹) φ) ψ = l2Pairing (k g (schrodingerRep n lam h₀⁻¹ φ)) ψ := by
        intro φ ψ
        let w : HeisenbergHn n → ℂ := fun g ↦
          l2Pairing (k (g * h₀⁻¹) φ) ψ - l2Pairing (k g (schrodingerRep n lam h₀⁻¹ φ)) ψ
        have hw_meas : AEStronglyMeasurable w (haarMeasure n) :=
          ((hk_meas φ ψ).comp_quasiMeasurePreserving
            (measurePreserving_mul_right n h₀⁻¹).quasiMeasurePreserving).sub
            (hk_meas (schrodingerRep n lam h₀⁻¹ φ) ψ)
        have hw_bd : ∀ g, ‖w g‖ ≤ 2 * C * ‖φ‖ * ‖ψ‖ := fun g ↦ by
          have h1 : ‖l2Pairing (k (g * h₀⁻¹) φ) ψ‖ ≤ C * ‖φ‖ * ‖ψ‖ := by
            rw [l2Pairing_def]
            exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              (((k (g * h₀⁻¹)).le_opNorm φ).trans
                (mul_le_mul_of_nonneg_right (hk_norm _) (norm_nonneg _))) (norm_nonneg _))
              |>.trans_eq (by ring)
          have h2 : ‖l2Pairing (k g (schrodingerRep n lam h₀⁻¹ φ)) ψ‖ ≤ C * ‖φ‖ * ‖ψ‖ := by
            rw [l2Pairing_def]
            refine (norm_inner_le_norm _ _).trans ?_
            calc ‖ψ‖ * ‖k g (schrodingerRep n lam h₀⁻¹ φ)‖
                ≤ ‖ψ‖ * (C * ‖schrodingerRep n lam h₀⁻¹ φ‖) := mul_le_mul_of_nonneg_left
                  (((k g).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hk_norm g)
                    (norm_nonneg _))) (norm_nonneg _)
              _ = C * ‖φ‖ * ‖ψ‖ := by rw [norm_schrodingerRep_apply]; ring
          exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        have hw_int : ∀ f : L1Hn n,
            ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g * w g ∂(haarMeasure n) = 0 := by
          intro f
          have hint1 : Integrable (fun g ↦ (f : HeisenbergHn n → ℂ) g *
              l2Pairing (k (g * h₀⁻¹) φ) ψ) (haarMeasure n) :=
            ((L1.integrable_coeFn f).norm.mul_const (C * ‖φ‖ * ‖ψ‖)).mono'
              ((Lp.aestronglyMeasurable f).mul ((hk_meas φ ψ).comp_quasiMeasurePreserving
                (measurePreserving_mul_right n h₀⁻¹).quasiMeasurePreserving))
              (.of_forall fun g ↦ by
                rw [norm_mul, l2Pairing_def]
                exact (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left (((k _).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (hk_norm _) (norm_nonneg _))) (norm_nonneg _)))
                  (norm_nonneg _)).trans_eq (by ring))
          have hint2 : Integrable (fun g ↦ (f : HeisenbergHn n → ℂ) g *
              l2Pairing (k g (schrodingerRep n lam h₀⁻¹ φ)) ψ) (haarMeasure n) :=
            ((L1.integrable_coeFn f).norm.mul_const (C * ‖φ‖ * ‖ψ‖)).mono'
              ((Lp.aestronglyMeasurable f).mul (hk_meas _ _))
              (.of_forall fun g ↦ by
                rw [norm_mul, l2Pairing_def]
                refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left (((k g).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (hk_norm g) (norm_nonneg _)))
                    (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
                rw [norm_schrodingerRep_apply]; ring)
          have hsub : (fun g ↦ (f : HeisenbergHn n → ℂ) g * w g) =
              fun g ↦ (f : HeisenbergHn n → ℂ) g * l2Pairing (k (g * h₀⁻¹) φ) ψ -
                (f : HeisenbergHn n → ℂ) g * l2Pairing (k g (schrodingerRep n lam h₀⁻¹ φ)) ψ :=
            funext fun g ↦ mul_sub _ _ _
          rw [hsub, integral_sub hint1 hint2,
            ← l2Pairing_rightTrans_kernel hk_rep h₀ f φ ψ,
            ← hk_rep f (schrodingerRep n lam h₀⁻¹ φ) ψ, hshift_gen h₀ hh₀ f,
            ContinuousLinearMap.comp_apply, sub_self]
        have hw0 := ae_eq_zero_of_integral_mul_eq_zero
          (memLp_top_of_bound hw_meas _ (.of_forall hw_bd)) hw_int
        exact hw0.mono fun g hg ↦ sub_eq_zero.mp hg
      have hae_D : ∀ᵐ g ∂(haarMeasure n), ∀ u v : D,
          l2Pairing (k (g * h₀⁻¹) u.1) v.1 = l2Pairing (k g (schrodingerRep n lam h₀⁻¹ u.1)) v.1 :=
        ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ hae_pair u.1 v.1
      filter_upwards [hae_D] with g hg
      refine l2Pairing_ext fun φ ψ ↦ ?_
      refine hDd.denseRange_val.induction_on φ (isClosed_eq
        (continuous_const.inner (k (g * h₀⁻¹)).continuous)
        (continuous_const.inner ((k g).comp (schrodingerRep n lam h₀⁻¹)).continuous)) fun u ↦ ?_
      refine (starRingEnd ℂ).injective ?_
      refine hDd.denseRange_val.induction_on ψ (isClosed_eq
        (Complex.continuous_conj.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)))
        (Complex.continuous_conj.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)))) fun v ↦ ?_
      exact congrArg (starRingEnd ℂ) (hg u v)
    simpa [inv_inv] using hinv_cov h⁻¹ (inv_mem_shiftGenSet hh)
  · intro hcov j s f
    have hcov_op : ∀ h₀ ∈ shiftGenSet n, B_lam (rightTrans h₀ f) =
        B_lam f ∘L schrodingerRep n lam h₀⁻¹ := fun h₀ hh₀ ↦ by
      refine l2Pairing_ext fun φ ψ ↦ ?_
      rw [l2Pairing_rightTrans_kernel hk_rep h₀ f φ ψ, ContinuousLinearMap.comp_apply,
        hk_rep f (schrodingerRep n lam h₀⁻¹ φ) ψ]
      refine integral_congr_ae ?_
      filter_upwards [hcov h₀⁻¹ (inv_mem_shiftGenSet hh₀)] with g hg
      rw [hg, ContinuousLinearMap.comp_apply]
    exact ⟨by rw [← hsch_re j s]; exact hcov_op _ (horizRe_mem_shiftGenSet j s),
      by rw [← hsch_im j s]; exact hcov_op _ (horizIm_mem_shiftGenSet j s)⟩

end KernelCovariance

/-! ### Subgroup Closure and Generation (`\label{lemG}`) -/

section SubgroupGeneration

variable {n : ℕ}

/-- The subgroup of $h \in \mathbb{H}^n$ satisfying the a.e. covariance relation
$k(gh) = k(g)\pi_\lambda(h)$ with respect to `haarMeasure n`. -/
def covSubgroup (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)) (lam : ℝ) :
    Subgroup (HeisenbergHn n) where
  carrier := {h : HeisenbergHn n | ∀ᵐ g ∂(haarMeasure n),
    k (g * h) = k g ∘L schrodingerRep n lam h}
  one_mem' := by
    rw [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun g ↦ by rw [mul_one, map_one]; ext1 φ; rfl
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    have hqmp := (measurePreserving_mul_right n h₁).quasiMeasurePreserving
    filter_upwards [hh₁, hqmp.ae_eq_comp hh₂] with g hg₁ hg₂
    dsimp only [Function.comp_apply] at hg₂
    rw [← mul_assoc, hg₂, hg₁, map_mul]
    ext1 φ; rfl
  inv_mem' {h} hh := by
    have hqmp := (measurePreserving_mul_right n h⁻¹).quasiMeasurePreserving
    filter_upwards [hqmp.ae_eq_comp hh] with g hg
    dsimp only [Function.comp_apply] at hg
    rw [inv_mul_cancel_right] at hg
    have hcomp := congrArg (· ∘L schrodingerRep n lam h⁻¹) hg
    have h1 : (k (g * h⁻¹) ∘L schrodingerRep n lam h) ∘L schrodingerRep n lam h⁻¹ =
        k (g * h⁻¹) := by
      ext1 φ
      change k (g * h⁻¹) ((schrodingerRep n lam h * schrodingerRep n lam h⁻¹) φ) = _
      rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hcomp, h1]

@[simp] theorem mem_covSubgroup (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)) (lam : ℝ)
    (h : HeisenbergHn n) :
    h ∈ covSubgroup k lam ↔ ∀ᵐ g ∂(haarMeasure n), k (g * h) = k g ∘L schrodingerRep n lam h :=
  Iff.rfl

private lemma horizRe_mul_horizIm_pair (j : Fin n) (x y : ℝ) :
    HeisenbergHn.horizRe j x * HeisenbergHn.horizIm j y =
      ⟨EuclideanSpace.single j (⟨x, y⟩ : ℂ), -(1 / 2 : ℝ) * x * y⟩ := by
  ext k
  · simp only [HeisenbergHn.mul_horiz, HeisenbergHn.horizRe_horiz, HeisenbergHn.horizIm_horiz]
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.single_apply, PiLp.single_apply,
      PiLp.single_apply]
    split_ifs with hjk
    · subst hjk; apply Complex.ext <;> simp
    · simp
  · simp only [HeisenbergHn.mul_vert, HeisenbergHn.horizRe_vert, HeisenbergHn.horizIm_vert,
      HeisenbergHn.horizRe_horiz, HeisenbergHn.horizIm_horiz]
    rw [HeisenbergHn.inner_im_eq_sum, Finset.sum_eq_single j (fun i _ hi ↦ by
      simp [hi]) fun h ↦ absurd (Finset.mem_univ j) h]
    simp; ring

private lemma list_prod_horiz_pairs (g : HeisenbergHn n) :
    ∀ (l : List (Fin n)), l.Nodup →
      (l.map fun j ↦
        HeisenbergHn.horizRe j ((g.horiz j).re) * HeisenbergHn.horizIm j ((g.horiz j).im)).prod =
        ⟨WithLp.toLp 2 (fun i ↦ if i ∈ l then g.horiz i else 0),
          -(1 / 2 : ℝ) * (l.map fun j ↦ (g.horiz j).re * (g.horiz j).im).sum⟩
  | [], _ => by ext <;> simp
  | a :: l, hnd => by
    obtain ⟨ha, hndl⟩ := List.nodup_cons.mp hnd
    have ih := list_prod_horiz_pairs g l hndl
    rw [List.map_cons, List.prod_cons, ih, horizRe_mul_horizIm_pair, List.map_cons, List.sum_cons]
    ext i
    · simp only [HeisenbergHn.mul_horiz, PiLp.add_apply, PiLp.single_apply, List.mem_cons]
      by_cases hia : i = a <;> by_cases hil : i ∈ l <;> simp_all
    · simp only [HeisenbergHn.mul_vert]
      have him : (inner ℂ (WithLp.toLp 2 (fun i ↦ if i ∈ l then g.horiz i else 0))
          (EuclideanSpace.single a (⟨(g.horiz a).re, (g.horiz a).im⟩ : ℂ))).im = 0 := by
        rw [HeisenbergHn.inner_im_eq_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia]
      rw [him]; ring

private lemma commutator_vertCurve [NeZero n] (Δt : ℝ) :
    HeisenbergHn.horizRe (n := n) 0 1 * HeisenbergHn.horizIm 0 (-Δt) *
        HeisenbergHn.horizRe 0 (-1) * HeisenbergHn.horizIm 0 Δt =
      HeisenbergHn.vertCurve Δt := by
  have h1 : HeisenbergHn.horizRe (n := n) 0 1 * HeisenbergHn.horizIm 0 (-Δt) =
      ⟨EuclideanSpace.single (0 : Fin n) (1 : ℂ) +
        (-Δt) • EuclideanSpace.single (0 : Fin n) Complex.I, (1 / 2 : ℝ) * Δt⟩ := by
    rw [HeisenbergHn.mul_horizIm]
    ext k <;> simp [HeisenbergHn.horizRe_horiz, HeisenbergHn.horizRe_vert]
  have h2 : (HeisenbergHn.horizRe (n := n) 0 1 * HeisenbergHn.horizIm 0 (-Δt)) *
      HeisenbergHn.horizRe 0 (-1) =
      ⟨(-Δt) • EuclideanSpace.single (0 : Fin n) Complex.I, Δt⟩ := by
    rw [h1, HeisenbergHn.mul_horizRe]
    ext k
    · simp [PiLp.smul_apply, neg_smul]
    · simp [PiLp.add_apply, PiLp.smul_apply]; ring
  rw [h2, HeisenbergHn.mul_horizIm]
  ext k
  · simp [neg_smul]
  · simp [PiLp.smul_apply]

/-- Explicit $(2n + 4)$-element factorisation of an arbitrary element $g \in \mathbb{H}^n$
as a product of elements from $\mathcal{K}$. -/
theorem eq_prod_shiftGenSet [NeZero n] (g : HeisenbergHn n) :
    let Δt : ℝ := g.vert + (1 / 2 : ℝ) * ∑ j : Fin n, (g.horiz j).re * (g.horiz j).im
    (List.ofFn fun j : Fin n ↦
      HeisenbergHn.horizRe j ((g.horiz j).re) * HeisenbergHn.horizIm j ((g.horiz j).im)).prod *
      HeisenbergHn.horizRe 0 1 * HeisenbergHn.horizIm 0 (-Δt) *
      HeisenbergHn.horizRe 0 (-1) * HeisenbergHn.horizIm 0 Δt = g := by
  intro Δt
  rw [List.ofFn_eq_map, list_prod_horiz_pairs g (List.finRange n) (List.nodup_finRange n)]
  have hhoriz : (WithLp.toLp 2 fun i : Fin n ↦
      if i ∈ List.finRange n then g.horiz i else 0) = g.horiz := by
    ext i; simp [List.mem_finRange]
  have hsum : (List.map (fun j : Fin n ↦ (g.horiz j).re * (g.horiz j).im)
      (List.finRange n)).sum = ∑ j : Fin n, (g.horiz j).re * (g.horiz j).im := by
    rw [← List.ofFn_eq_map, Fin.sum_ofFn]
  rw [hhoriz, hsum,
    show ∀ (P a b c d : HeisenbergHn n), P * a * b * c * d = P * (a * b * c * d) from
      fun _ _ _ _ _ ↦ by simp only [mul_assoc],
    commutator_vertCurve Δt, HeisenbergHn.mul_vertCurve]
  ext k <;> simp [Δt]

/-- The generating family $\mathcal{K}$ generates $\mathbb{H}^n$ as a subgroup when $n \ge 1$. -/
theorem closure_shiftGenSet_eq_top (n : ℕ) [NeZero n] :
    Subgroup.closure (shiftGenSet n) = ⊤ := by
  rw [eq_top_iff]; intro g _
  let Δt : ℝ := g.vert + (1 / 2 : ℝ) * ∑ j : Fin n, (g.horiz j).re * (g.horiz j).im
  rw [← eq_prod_shiftGenSet g]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.list_prod_mem _ fun x hx ↦ ?_) ?_) ?_) ?_) ?_
  · rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (horizRe_mem_shiftGenSet j _))
      (Subgroup.subset_closure (horizIm_mem_shiftGenSet j _))
  · exact Subgroup.subset_closure (horizRe_mem_shiftGenSet 0 1)
  · exact Subgroup.subset_closure (horizIm_mem_shiftGenSet 0 (-Δt))
  · exact Subgroup.subset_closure (horizRe_mem_shiftGenSet 0 (-1))
  · exact Subgroup.subset_closure (horizIm_mem_shiftGenSet 0 Δt)

/-- If the kernel covariance relation holds on $\mathcal{K}$, then it holds for every
$h \in \mathbb{H}^n$. -/
theorem ae_cov_of_mem_shiftGenSet [NeZero n]
    {k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)} {lam : ℝ}
    (hk : ∀ h ∈ shiftGenSet n, ∀ᵐ g ∂(haarMeasure n),
      k (g * h) = k g ∘L schrodingerRep n lam h) :
    ∀ h : HeisenbergHn n, ∀ᵐ g ∂(haarMeasure n),
      k (g * h) = k g ∘L schrodingerRep n lam h := fun h ↦ by
  have hsub : Subgroup.closure (shiftGenSet n) ≤ covSubgroup k lam := by
    rw [Subgroup.closure_le]
    exact fun x hx ↦ hk x hx
  have hmem : h ∈ covSubgroup k lam := hsub (by rw [closure_shiftGenSet_eq_top]; trivial)
  exact (mem_covSubgroup k lam h).mp hmem

end SubgroupGeneration

/-! ### Kernel Collapse (`\label{lemH}`) and Shift Characterisation (`\label{thm:main-shift}`) -/

section KernelCollapseAndChar

variable {n : ℕ}

private lemma quasiMeasurePreserving_mul (n : ℕ) :
    QuasiMeasurePreserving (fun p : HeisenbergHn n × HeisenbergHn n ↦ p.1 * p.2)
      ((haarMeasure n).prod (haarMeasure n)) (haarMeasure n) := by
  refine ⟨continuous_mul.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply continuous_mul.measurable hs,
    Measure.prod_apply (continuous_mul.measurable hs)]
  have hslice : ∀ g : HeisenbergHn n,
      haarMeasure n (Prod.mk g ⁻¹' ((fun p : HeisenbergHn n × HeisenbergHn n ↦ p.1 * p.2) ⁻¹' s)) =
        0 := fun g ↦ by
    change haarMeasure n ((fun h : HeisenbergHn n ↦ g * h) ⁻¹' s) = 0
    rw [(measurePreserving_mul_left n g).measure_preimage hs.nullMeasurableSet, h0]
  simp_rw [hslice]; simp

private lemma l2Pairing_eq_of_hermiteBasis {A B : L2Rn n →L[ℂ] L2Rn n}
    (h : ∀ α β : Fin n → ℕ,
      l2Pairing (A (hermiteBasis n α)) (hermiteBasis n β) =
        l2Pairing (B (hermiteBasis n α)) (hermiteBasis n β)) : A = B := by
  have hvec : ∀ α : Fin n → ℕ, A (hermiteBasis n α) = B (hermiteBasis n α) := fun α ↦ by
    refine (hermiteBasis n).repr.injective ?_
    ext β
    rw [(hermiteBasis n).repr_apply_apply, (hermiteBasis n).repr_apply_apply]
    exact h α β
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range (hermiteBasis n)), A φ = B φ := fun φ hφ ↦ by
    induction hφ using Submodule.span_induction with
    | mem x hx => obtain ⟨α, rfl⟩ := hx; exact hvec α
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
    | smul c _ _ ih => simp [ih]
  have hdense : DenseRange (Submodule.span ℂ (Set.range (hermiteBasis n))).subtype := by
    change DenseRange (Subtype.val : Submodule.span ℂ (Set.range (hermiteBasis n)) → L2Rn n)
    rw [denseRange_subtype_val]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (hermiteBasis n).dense_span
  ext1 φ
  exact hdense.induction_on φ (isClosed_eq A.continuous B.continuous) fun ⟨u, hu⟩ ↦ hspan u hu

/-- Kernel collapse: if a weakly measurable norm-bounded kernel $k$ satisfies
$k(gh) = k(g)\pi_\lambda(h)$ a.e. for every $h \in \mathbb{H}^n$, then there exists
$D \in \mathcal{B}(L^2(\mathbb{R}^n))$ with $\|D\| \le C$ such that $k(g) = D\pi_\lambda(g)$
a.e. on $\mathbb{H}^n$. -/
theorem exists_left_mul_schrodingerRep_of_shift
    {k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)} {C lam : ℝ}
    (hk_norm : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (hcov : ∀ h : HeisenbergHn n, ∀ᵐ g ∂(haarMeasure n),
      k (g * h) = k g ∘L schrodingerRep n lam h) :
    ∃ D : L2Rn n →L[ℂ] L2Rn n, ‖D‖ ≤ C ∧
      ∀ᵐ g ∂(haarMeasure n), k g = D ∘L schrodingerRep n lam g := by
  let b := hermiteBasis n
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin n → ℕ)
  let S : ℕ → Finset (Fin n → ℕ) := fun m ↦ (Finset.range m).image e
  have hS_exhaust : ∀ s : Finset (Fin n → ℕ), ∃ m : ℕ, s ⊆ S m := fun s ↦ by
    classical
    choose idx hidx using fun γ : Fin n → ℕ ↦ he γ
    refine ⟨s.sup idx + 1, fun γ hγ ↦ Finset.mem_image.mpr ?_⟩
    exact ⟨idx γ, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hγ)), hidx γ⟩
  let μ := haarMeasure n
  have hae_gh : ∀ α β : Fin n → ℕ, ∀ᵐ g ∂μ, ∀ᵐ h ∂μ,
      l2Pairing (k (g * h) (b α)) (b β) =
        l2Pairing (k g (schrodingerRep n lam h (b α))) (b β) := fun α β ↦ by
    let f₁ : HeisenbergHn n × HeisenbergHn n → ℂ :=
      fun p ↦ l2Pairing (k (p.1 * p.2) (b α)) (b β)
    let f₂ : HeisenbergHn n × HeisenbergHn n → ℂ :=
      fun p ↦ l2Pairing (k p.1 (schrodingerRep n lam p.2 (b α))) (b β)
    have hf₁_meas : AEStronglyMeasurable f₁ (μ.prod μ) :=
      (hk_meas (b α) (b β)).comp_quasiMeasurePreserving (quasiMeasurePreserving_mul n)
    have hf₂_meas : AEStronglyMeasurable f₂ (μ.prod μ) := by
      let term : (Fin n → ℕ) → HeisenbergHn n × HeisenbergHn n → ℂ := fun γ p ↦
        b.repr (schrodingerRep n lam p.2 (b α)) γ * l2Pairing (k p.1 (b γ)) (b β)
      have hterm_meas : ∀ γ, AEStronglyMeasurable (term γ) (μ.prod μ) := fun γ ↦ by
        have hcont : Continuous fun p : HeisenbergHn n × HeisenbergHn n ↦
            b.repr (schrodingerRep n lam p.2 (b α)) γ := by
          simp_rw [b.repr_apply_apply]
          exact continuous_const.inner ((continuous_schrodingerRep lam (b α)).comp continuous_snd)
        exact hcont.aestronglyMeasurable.mul ((hk_meas (b γ) (b β)).comp_fst)
      have hsum_meas : ∀ m : ℕ, AEStronglyMeasurable (fun p ↦ ∑ γ ∈ S m, term γ p) (μ.prod μ) :=
        fun m ↦ Finset.aestronglyMeasurable_fun_sum (S m) fun γ _ ↦ hterm_meas γ
      refine aestronglyMeasurable_of_tendsto_ae atTop hsum_meas (.of_forall fun p ↦ ?_)
      have hhas : HasSum (fun γ ↦ term γ p) (f₂ p) := by
        let L : L2Rn n →L[ℂ] ℂ := (innerSL ℂ (b β)).comp (k p.1)
        have hL := (b.hasSum_repr (schrodingerRep n lam p.2 (b α))).mapL L
        have hfun : (fun γ ↦ L (b.repr (schrodingerRep n lam p.2 (b α)) γ • b γ)) =
            fun γ ↦ term γ p := funext fun γ ↦ by
          rw [L.map_smul]
          rfl
        rw [hfun] at hL
        exact hL
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hhas ε hε
      obtain ⟨m₀, hm₀⟩ := hS_exhaust s₀
      refine ⟨m₀, fun m hm ↦ hs₀ (S m) (hm₀.trans ?_)⟩
      exact Finset.image_subset_image (Finset.range_mono hm)
    let diff : HeisenbergHn n × HeisenbergHn n → ℂ := fun p ↦ f₁ p - f₂ p
    have hdiff_meas : AEStronglyMeasurable diff (μ.prod μ) := hf₁_meas.sub hf₂_meas
    let m_diff : HeisenbergHn n × HeisenbergHn n → ℂ :=
      hdiff_meas.prod_swap.mk (fun q ↦ diff q.swap)
    have hae_swap : (fun q ↦ diff q.swap) =ᵐ[μ.prod μ] m_diff := hdiff_meas.prod_swap.ae_eq_mk
    have hm_zero_ae_ae : ∀ᵐ h ∂μ, ∀ᵐ g ∂μ, m_diff (h, g) = 0 := by
      have hae_slice : ∀ᵐ h ∂μ, ∀ᵐ g ∂μ, diff (g, h) = m_diff (h, g) :=
        Measure.ae_ae_of_ae_prod hae_swap
      filter_upwards [hae_slice] with h hh
      filter_upwards [hh, hcov h] with g hgm hcovg
      rw [← hgm]; simp [diff, f₁, f₂, hcovg]
    have hm_set : MeasurableSet {q : HeisenbergHn n × HeisenbergHn n | m_diff q = 0} :=
      hdiff_meas.prod_swap.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
    have hm_zero : ∀ᵐ q ∂(μ.prod μ), m_diff q = 0 :=
      (Measure.ae_prod_iff_ae_ae hm_set).mpr hm_zero_ae_ae
    have hdiff_swap_zero :
        (fun q : HeisenbergHn n × HeisenbergHn n ↦ diff q.swap) =ᵐ[μ.prod μ] 0 := by
      filter_upwards [hae_swap, hm_zero] with q h1 h2
      rw [h1, h2]; rfl
    have hdiff_zero : ∀ᵐ p ∂(μ.prod μ), diff p = 0 :=
      ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
        hdiff_swap_zero).mono fun p hp ↦ by simpa [Function.comp_apply, Prod.swap_swap] using hp
    exact (Measure.ae_ae_of_ae_prod hdiff_zero).mono fun g hg ↦
      hg.mono fun h hh ↦ sub_eq_zero.mp hh
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hpos : 0 < μ Set.univ := isOpen_univ.measure_pos μ ⟨1, Set.mem_univ _⟩
    simp [h0] at hpos
  have hae_g : ∀ᵐ g ∂μ, ∀ᵐ h ∂μ,
      k (g * h) = k g ∘L schrodingerRep n lam h := by
    have hae_all : ∀ᵐ g ∂μ, ∀ α β : Fin n → ℕ, ∀ᵐ h ∂μ,
        l2Pairing (k (g * h) (b α)) (b β) =
          l2Pairing (k g (schrodingerRep n lam h (b α))) (b β) :=
      ae_all_iff.mpr fun α ↦ ae_all_iff.mpr fun β ↦ hae_gh α β
    filter_upwards [hae_all] with g hg
    filter_upwards [ae_all_iff.mpr fun α ↦ ae_all_iff.mpr fun β ↦ hg α β] with h hh
    exact l2Pairing_eq_of_hermiteBasis hh
  have : NeZero μ := ⟨hμ_ne⟩
  obtain ⟨g₀, hg₀⟩ := hae_g.exists
  let D : L2Rn n →L[ℂ] L2Rn n := k g₀ ∘L schrodingerRep n lam g₀⁻¹
  refine ⟨D, ?_, ?_⟩
  · calc ‖D‖ ≤ ‖k g₀‖ * ‖schrodingerRep n lam g₀⁻¹‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul (hk_norm g₀) (norm_schrodingerRep_le lam g₀⁻¹)
          (norm_nonneg _) ((norm_nonneg (k g₀)).trans (hk_norm g₀))
      _ = C := mul_one C
  · have hqmp := (measurePreserving_mul_left n g₀⁻¹).quasiMeasurePreserving
    filter_upwards [hqmp.ae_eq_comp hg₀] with g hg
    dsimp only [Function.comp_apply] at hg
    rw [mul_inv_cancel_left] at hg
    rw [hg, map_mul]
    ext1 φ; rfl

/-- Shift-based characterisation of the group Fourier transform: every continuous linear map
$B : L^1(\mathbb{H}^n) \to L^\infty_{\mathrm{weak}}$ satisfying the Heisenberg shift property
and the Heisenberg Dirac delta property equals `groupFourierTransformWeak n`. -/
theorem heisenberg_shift_char {n : ℕ} [NeZero n] {B : L1Hn n →L[ℂ] WeakLInftyOp n}
    (hshift : HasHeisenbergShiftProp B) (hdelta : HasHeisenbergDiracDeltaProp B) :
    B = groupFourierTransformWeak n := by
  obtain ⟨Λ, B_norm, hrep, _⟩ := exists_normalizedRep B
  obtain ⟨δ, hδ, hdelta_lim⟩ := hdelta
  have hdelta_lim' := hdelta_lim Λ B_norm hrep
  have hshift_all := hshift.ae_forall hrep
  have hae_lam : ∀ᵐ lam ∂(plancherelMeasure n), ∀ f : L1Hn n,
      B_norm lam f = groupFourierTransformHn n lam f := by
    filter_upwards [hshift_all, hdelta_lim'] with lam hsh_lam hdel_lam
    obtain ⟨k, hk_norm, hk_meas, hk_rep⟩ := exists_kernelRep (B_norm lam)
    have hcov_gen : ∀ h ∈ shiftGenSet n, ∀ᵐ g ∂(haarMeasure n),
        k (g * h) = k g ∘L schrodingerRep n lam h :=
      (shiftProp_at_iff_ae_cov hk_norm hk_meas hk_rep).mp hsh_lam
    have hcov_all := ae_cov_of_mem_shiftGenSet hcov_gen
    obtain ⟨D, _, hD_ae⟩ := exists_left_mul_schrodingerRep_of_shift hk_norm hk_meas hcov_all
    have hB_eq_D : ∀ f : L1Hn n, B_norm lam f = D ∘L groupFourierTransformHn n lam f := fun f ↦ by
      refine l2Pairing_ext fun φ ψ ↦ ?_
      rw [hk_rep f φ ψ, ContinuousLinearMap.comp_apply,
        show l2Pairing (D (groupFourierTransformHn n lam f φ)) ψ =
          l2Pairing (groupFourierTransformHn n lam f φ) (ContinuousLinearMap.adjoint D ψ) from by
          simp only [l2Pairing_def, ContinuousLinearMap.adjoint_inner_left],
        l2Pairing_groupFourierTransformHn]
      refine integral_congr_ae ?_
      filter_upwards [hD_ae] with g hg
      rw [hg, ContinuousLinearMap.comp_apply]
      simp only [l2Pairing_def, ContinuousLinearMap.adjoint_inner_left]
    have hD_id : D = ContinuousLinearMap.id ℂ (L2Rn n) := by
      ext1 φ
      have h1 : Tendsto (fun U ↦ D (groupFourierTransformHn n lam (hδ.toL1 U) φ))
          atBot (𝓝 (D φ)) :=
        (D.continuous.tendsto φ).comp (tendsto_groupFourierTransformHn_diracDelta lam hδ φ)
      have h2 : Tendsto (fun U ↦ D (groupFourierTransformHn n lam (hδ.toL1 U) φ))
          atBot (𝓝 φ) := by
        simp_rw [← ContinuousLinearMap.comp_apply, ← hB_eq_D]; exact hdel_lam φ
      exact tendsto_nhds_unique h1 h2
    intro f
    rw [hB_eq_D f, hD_id, ContinuousLinearMap.id_comp]
  ext1 f
  rw [WeakLInftyOp.eq_iff_aeFun_ae_eq]
  filter_upwards [hrep.ae_eq f, hae_lam, groupFourierTransformWeak_apply_aeFun n f] with
    lam h1 h2 h3
  rw [← h1, h2 f, h3]

/-- Pointwise-a.e. form of the shift-based characterisation: $B(f)(\lambda) = \pi_\lambda(f)$
for every $f \in L^1(\mathbb{H}^n)$ and a.e. $\lambda \in \mathbb{R}^*$. -/
theorem heisenberg_shift_char_ae {n : ℕ} [NeZero n] {B : L1Hn n →L[ℂ] WeakLInftyOp n}
    (hshift : HasHeisenbergShiftProp B) (hdelta : HasHeisenbergDiracDeltaProp B) (f : L1Hn n) :
    ∀ᵐ lam ∂(plancherelMeasure n), (B f).aeFun lam = groupFourierTransformHn n lam f := by
  rw [heisenberg_shift_char hshift hdelta]
  exact groupFourierTransformWeak_apply_aeFun n f

/-- Concrete non-vacuity witness for the shift-based characterisation:
there exists a nonzero continuous linear map (namely `groupFourierTransformWeak n`) satisfying
both the Heisenberg shift property and the Heisenberg Dirac delta property, and
`heisenberg_shift_char` recovers it. -/
theorem groupFourierTransformWeak_shift_witness {n : ℕ} [NeZero n] :
    ∃ B : L1Hn n →L[ℂ] WeakLInftyOp n,
      B ≠ 0 ∧ HasHeisenbergShiftProp B ∧ HasHeisenbergDiracDeltaProp B ∧
        B = groupFourierTransformWeak n := by
  have hne : groupFourierTransformWeak n ≠ 0 := by
    intro hzero
    obtain ⟨δ, hδ⟩ := exists_isHeisenbergDiracDeltaFamily n
    let φ₀ : L2Rn n := hermiteBasis n 0
    have hφ₀_ne : φ₀ ≠ 0 := by
      have hnorm : ‖φ₀‖ = 1 := (hermiteBasis n).orthonormal.norm_eq_one 0
      intro h0; simp [h0] at hnorm
    have hlim := tendsto_groupFourierTransformHn_diracDelta (lam := (1 : ℝ)) hδ φ₀
    obtain ⟨U, hU⟩ := ((hlim.eventually_ne hφ₀_ne).and
      (eventually_atBot.2 ⟨⟨Set.univ, isOpen_univ, mem_univ _⟩, fun _ _ ↦ trivial⟩)).exists
    have hopen : IsOpen {lam : ℝ | groupFourierTransformHn n lam (hδ.toL1 U) φ₀ ≠ 0} :=
      isOpen_ne.preimage (continuous_groupFourierTransformHn_lam (hδ.toL1 U) φ₀)
    have hmeas_pos : 0 < (volume : Measure ℝ)
        {lam : ℝ | groupFourierTransformHn n lam (hδ.toL1 U) φ₀ ≠ 0} :=
      hopen.measure_pos volume ⟨1, hU.1⟩
    have hae_zero : ∀ᵐ lam ∂(volume : Measure ℝ),
        groupFourierTransformHn n lam (hδ.toL1 U) = 0 := by
      rw [← plancherelMeasure_ae_eq_volume n]
      have hweak0 : (groupFourierTransformWeak n (hδ.toL1 U)).aeFun =ᵐ[plancherelMeasure n] 0 := by
        rw [hzero, zero_apply]
        exact WeakLInftyOp.aeFun_zero
      filter_upwards [groupFourierTransformWeak_apply_aeFun n (hδ.toL1 U), hweak0] with lam h1 h2
      rw [← h1, h2]; rfl
    have hnull : (volume : Measure ℝ)
        {lam : ℝ | groupFourierTransformHn n lam (hδ.toL1 U) φ₀ ≠ 0} = 0 :=
      measure_mono_null (fun _ hlam ↦ show ¬ groupFourierTransformHn n _ (hδ.toL1 U) = 0 from
        fun h0 ↦ hlam (by simp [h0])) (ae_iff.mp hae_zero)
    exact hmeas_pos.ne' hnull
  exact ⟨groupFourierTransformWeak n, hne,
    groupFourierTransformWeak_hasHeisenbergShiftProp n,
    groupFourierTransformWeak_hasHeisenbergDiracDeltaProp n,
    heisenberg_shift_char (groupFourierTransformWeak_hasHeisenbergShiftProp n)
      (groupFourierTransformWeak_hasHeisenbergDiracDeltaProp n)⟩

end KernelCollapseAndChar

end Papers.arxiv_2610_40508
