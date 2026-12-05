module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.HilbertScaleContraction
public import Papers.arxiv_2610_13916.TorusLinearContraction
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Probability.Distributions.Gaussian.Periodization

/-!
# Fourier Hilbert-Scale Realizations and Shift Multipliers on the Torus

This module formalizes the Fourier-analytic Hilbert-scale realization and shift-multiplier
contraction framework of Section 3.3 (`hilbert_scale.tex`) and Appendices B.1–B.2 (`fourier.tex`)
of Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`):

- **Fourier Hilbert-scale realization (`fourierScalePowerRealization`, `fourierPowerSpaceEquiv`,
  `isCompatiblePowerRealization_fourierScalePowerRealization`)**: diagonal action of
  `centeredIntegralOp` on `UnitAddTorus ι`, `centeredEffectiveSubspace hϕ = ⊤`, isometric
  equivalence between `CenteredPowerSpace` and `TorusFourierRKHS`, and continuous pointwise
  realization with exact norm identity `fourierScaleNormSq_evalFun`.
- **Shift-multiplier Markov operators (`fourierShiftMultiplierOp`, `fourierPowerMarkovOp`,
  `isHilbertScaleContracted_torusLinearNoiseKernel`,
  `mmd_fourierScalePowerRealization_pow_comp_le`)**:
  exact operator norm `R_α` and geometric `MMD_α` contraction for `torusLinearNoiseKernel`.

## Source correspondence

- `fourier.tex`: `\label{app:fourier-common}`, `\label{eq:fourier-power-norm}`,
  `\label{lem:fourier-contraction}`, `\label{eq:fourier-weighted-contraction}`,
  `\label{eq:fourier-uniform-mmd}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2610_13916

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
  Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 0. Torus Fourier coordinates for `centeredL2` and open-set positivity -/

section TorusFourierHelpers

private lemma isOpenPosMeasure_volume_unitAddTorus (ι : Type*) [Fintype ι] :
    (volume : Measure (UnitAddTorus ι)).IsOpenPosMeasure :=
  isOpenPosMeasure_of_addLeftInvariant_of_compact Set.univ isCompact_univ (by simp)

private lemma integrable_of_continuous {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E]
    {σ : Measure (UnitAddTorus ι)} [IsFiniteMeasure σ] {g : UnitAddTorus ι → E}
    (hg : Continuous g) : Integrable g σ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_lp_smul_of_memLp {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {π : Measure X} {ψ : X → H}
    (hψ : MemLp ψ 2 π) (f : Lp ℝ 2 π) : Integrable (fun x ↦ (f : X → ℝ) x • ψ x) π := by
  refine Integrable.mono' (((Lp.memLp f).integrable_norm_pow two_ne_zero |>.add
    (hψ.integrable_norm_pow two_ne_zero)).const_mul (1 / 2 : ℝ))
    ((Lp.aestronglyMeasurable f).smul hψ.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, norm_smul]; nlinarith [sq_nonneg (‖(f : X → ℝ) x‖ - ‖ψ x‖)]

private lemma tsum_split_zero_ne {α : Type*} [Zero α] {f : α → ℝ} (hf : Summable f) :
    (∑' x : α, f x) = f 0 + ∑' x : {x : α // x ≠ 0}, f x.1 := by
  classical
  have h2 : HasSum (fun x : α ↦ if x = 0 then 0 else f x) (∑' x : {x : α // x ≠ 0}, f x.1) :=
    (Subtype.val_injective.hasSum_iff fun x hx ↦ by
      have hx0 : x = 0 := by by_contra hne; exact hx ⟨⟨x, hne⟩, rfl⟩
      simp [hx0]).1 ((hf.comp_injective Subtype.val_injective).hasSum.congr_fun fun x ↦ by
      simp [x.2])
  exact hf.hasSum.unique (((hasSum_ite_eq 0 (f 0)).add h2).congr_fun fun x ↦ by
    by_cases hx : x = 0 <;> simp [hx])

variable {ι : Type*} [Fintype ι]

private def mCoeff (u : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) (m : ι → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ)) m

private lemma integrable_mFourier_mul_lp (m : ι → ℤ)
    (w : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) :
    Integrable (fun x ↦ UnitAddTorus.mFourier (-m) x • ((w : UnitAddTorus ι → ℝ) x : ℂ)) volume :=
  (Complex.ofRealCLM.integrable_comp ((Lp.memLp w).integrable one_le_two)).bdd_mul
    (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
    (.of_forall fun z ↦ by rw [UnitAddTorus.norm_mFourier_apply])

private lemma mCoeff_congr_ae {u : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))}
    {g : UnitAddTorus ι → ℂ} (h : (fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ)) =ᵐ[volume] g)
    (m : ι → ℤ) : mCoeff u m = ∫ x, UnitAddTorus.mFourier (-m) x • g x ∂volume := by
  rw [mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (ae_eq_rfl.smul h)

private lemma mCoeff_zero (m : ι → ℤ) :
    mCoeff (0 : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) m = 0 := by
  have hae : (fun x ↦ (((0 : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) :
      UnitAddTorus ι → ℝ) x : ℂ)) =ᵐ[volume] fun _ ↦ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (UnitAddTorus ι))] with x hx
    rw [hx]; simp
  rw [mCoeff_congr_ae hae]; simp

private lemma mCoeff_add (u v : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) (m : ι → ℤ) :
    mCoeff (u + v) m = mCoeff u m + mCoeff v m := by
  have hae : (fun x ↦ ((u + v : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) x : UnitAddTorus ι → ℂ) =ᵐ[
        volume] fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ) + ((v : UnitAddTorus ι → ℝ) x : ℂ) := by
    filter_upwards [Lp.coeFn_add u v] with x hx; rw [hx, Pi.add_apply, Complex.ofReal_add]
  rw [mCoeff_congr_ae hae]; simp_rw [smul_add]
  rw [integral_add (integrable_mFourier_mul_lp m u) (integrable_mFourier_mul_lp m v),
    mCoeff, mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

private lemma mCoeff_sub (u v : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) (m : ι → ℤ) :
    mCoeff (u - v) m = mCoeff u m - mCoeff v m := by
  have hae : (fun x ↦ ((u - v : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) x : UnitAddTorus ι → ℂ) =ᵐ[
        volume] fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ) - ((v : UnitAddTorus ι → ℝ) x : ℂ) := by
    filter_upwards [Lp.coeFn_sub u v] with x hx; rw [hx, Pi.sub_apply, Complex.ofReal_sub]
  rw [mCoeff_congr_ae hae]; simp_rw [smul_sub]
  rw [integral_sub (integrable_mFourier_mul_lp m u) (integrable_mFourier_mul_lp m v),
    mCoeff, mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

private lemma mCoeff_smul (r : ℝ) (u : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) (m : ι → ℤ) :
    mCoeff (r • u) m = (r : ℂ) * mCoeff u m := by
  have hae : (fun x ↦ ((r • u : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) x : UnitAddTorus ι → ℂ) =ᵐ[
        volume] fun x ↦ (r : ℂ) * ((u : UnitAddTorus ι → ℝ) x : ℂ) := by
    filter_upwards [Lp.coeFn_smul r u] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [mCoeff_congr_ae hae]; simp_rw [smul_eq_mul, mul_left_comm (UnitAddTorus.mFourier (-m) _)]
  rw [integral_const_mul, mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; rfl

private def lpRealToComplex (u : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) :
    Lp ℂ 2 (Measure.pi fun _ : ι ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
  TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι) ▸ Complex.ofRealCLM.compLp u

private lemma coeFn_lpRealToComplex (u : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) :
    (lpRealToComplex u : UnitAddTorus ι → ℂ) =ᵐ[volume]
      fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ) := by
  have hcast : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂) (v : Lp ℂ 2 μ₁),
      ((heq ▸ v : Lp ℂ 2 μ₂) : UnitAddTorus ι → ℂ) =ᵐ[μ₁] (v : UnitAddTorus ι → ℂ) := by
    intro μ₁ μ₂ heq v; subst heq; rfl
  exact (hcast TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (Complex.ofRealCLM.compLp u)).trans
    (Complex.ofRealCLM.coeFn_compLp u)

private lemma mFourierCoeff_lpRealToComplex (u : Lp ℝ 2 (volume : Measure (UnitAddTorus ι)))
    (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (lpRealToComplex u : UnitAddTorus ι → ℂ) m = mCoeff u m := by
  rw [mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (ae_eq_rfl.smul (coeFn_lpRealToComplex u))

private lemma mFourierCoeff_ofReal_neg (g : UnitAddTorus ι → ℝ) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ (g x : ℂ)) (-m) =
      conj (UnitAddTorus.mFourierCoeff (fun x ↦ (g x : ℂ)) m) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg, ← integral_conj]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change UnitAddTorus.mFourier m z * (g z : ℂ) = conj (UnitAddTorus.mFourier (-m) z * (g z : ℂ))
  rw [map_mul, UnitAddTorus.mFourier_neg, RCLike.conj_conj, Complex.conj_ofReal]

private lemma hasSum_prod_mCoeff (u v : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) :
    HasSum (fun m : ι → ℤ ↦ (conj (mCoeff u m) * mCoeff v m).re) ⟪u, v⟫_ℝ := by
  have hsum := Complex.reCLM.hasSum
    (UnitAddTorus.hasSum_prod_mFourierCoeff (lpRealToComplex u) (lpRealToComplex v))
  have hint_eq : Complex.reCLM (∫ t : UnitAddTorus ι,
      conj ((lpRealToComplex u : UnitAddTorus ι → ℂ) t) *
        (lpRealToComplex v : UnitAddTorus ι → ℂ) t ∂
          (Measure.pi fun _ : ι ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
      ⟪u, v⟫_ℝ := by
    have hcoe : (fun t : UnitAddTorus ι ↦ conj ((lpRealToComplex u : UnitAddTorus ι → ℂ) t) *
          (lpRealToComplex v : UnitAddTorus ι → ℂ) t) =ᵐ[volume]
        fun t ↦ ((⟪(u : UnitAddTorus ι → ℝ) t, (v : UnitAddTorus ι → ℝ) t⟫_ℝ : ℝ) : ℂ) := by
      filter_upwards [coeFn_lpRealToComplex u, coeFn_lpRealToComplex v] with x hxu hxv
      rw [hxu, hxv, Complex.conj_ofReal, ← Complex.ofReal_mul]; simp [RCLike.inner_apply, mul_comm]
    have haeCast : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂)
        {f g : UnitAddTorus ι → ℂ}, f =ᵐ[μ₁] g → f =ᵐ[μ₂] g := by
      intro μ₁ μ₂ heq f g h; subst heq; exact h
    rw [integral_congr_ae (haeCast TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle hcoe),
      ← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, L2.inner_def]
    change Complex.reCLM (∫ t, Complex.ofRealCLM _ ∂volume) = _
    rw [Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℝ) u v)]; rfl
  refine (hsum.congr_fun fun m ↦ ?_).trans_eq (congrArg nhds hint_eq)
  dsimp only [Complex.reCLM_apply]
  rw [mFourierCoeff_lpRealToComplex, mFourierCoeff_lpRealToComplex]

private lemma hasSum_sq_mCoeff (u : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) :
    HasSum (fun m : ι → ℤ ↦ ‖mCoeff u m‖ ^ 2) (‖u‖ ^ 2) := by
  have h := hasSum_prod_mCoeff u u
  rw [real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun m ↦ by rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma lp_ext_of_mCoeff_eq {u v : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))}
    (h : ∀ m : ι → ℤ, mCoeff u m = mCoeff v m) : u = v := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  have h0 : (fun m : ι → ℤ ↦ ‖mCoeff (u - v) m‖ ^ 2) = 0 := funext fun m ↦ by
    rw [Pi.zero_apply, mCoeff_sub u v m, h m, sub_self, norm_zero, sq_eq_zero_iff]
  exact ((hasSum_sq_mCoeff (u - v)).congr_fun (congrFun h0.symm)).unique hasSum_zero

private lemma mCoeff_zero_of_mem_centeredL2 (f : centeredL2 (volume : Measure (UnitAddTorus ι))) :
    mCoeff f.1 0 = 0 := by
  rw [mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
    UnitAddTorus.mFourier_zero]
  change ∫ x, (1 : ℂ) • Complex.ofRealCLM ((f.1 : UnitAddTorus ι → ℝ) x) ∂volume = 0
  simp_rw [one_smul]
  rw [Complex.ofRealCLM.integral_comp_comm ((Lp.memLp f.1).integrable one_le_two),
    mem_centeredL2_iff.mp f.2, map_zero]

private def lpOfFourierCoeff {c : (ι → ℤ) → ℂ} (hc : Memℓp c 2) :
    Lp ℝ 2 (volume : Measure (UnitAddTorus ι)) :=
  Complex.reCLM.compLp (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι) ▸
    (UnitAddTorus.mFourierBasis.repr.symm ⟨c, hc⟩))

private lemma mCoeff_lpOfFourierCoeff {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (hc : Memℓp c 2) (m : ι → ℤ) : mCoeff (lpOfFourierCoeff hc) m = c m := by
  let hpi := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
  let u₀ := UnitAddTorus.mFourierBasis.repr.symm ⟨c, hc⟩
  let uC : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) := hpi.symm ▸ u₀
  have hcast : (uC : UnitAddTorus ι → ℂ) =ᵐ[volume] (u₀ : UnitAddTorus ι → ℂ) := by
    have hfun : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂) (v : Lp ℂ 2 μ₁),
        ((heq ▸ v : Lp ℂ 2 μ₂) : UnitAddTorus ι → ℂ) =ᵐ[μ₂] (v : UnitAddTorus ι → ℂ) := by
      intro μ₁ μ₂ heq v; subst heq; rfl
    exact hfun hpi.symm u₀
  have huC_coeff (n : ι → ℤ) : UnitAddTorus.mFourierCoeff (uC : UnitAddTorus ι → ℂ) n = c n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      integral_congr_ae (ae_eq_rfl.smul hcast),
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← UnitAddTorus.mFourierBasis_repr u₀ n]
    simp [u₀]
  have hcoe : (fun x ↦ ((lpOfFourierCoeff hc : UnitAddTorus ι → ℝ) x : ℂ)) =ᵐ[volume]
      fun x ↦ ((((uC : UnitAddTorus ι → ℂ) x).re : ℝ) : ℂ) := by
    filter_upwards [Complex.reCLM.coeFn_compLp uC] with x hx
    change ((((Complex.reCLM.compLp uC : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) x : ℂ)) = _
    rw [hx]; rfl
  have huC_int : Integrable (fun x ↦ UnitAddTorus.mFourier (-m) x * (uC : UnitAddTorus ι → ℂ) x)
      volume := ((Lp.memLp uC).integrable one_le_two).bdd_mul
    (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
    (.of_forall fun z ↦ by rw [UnitAddTorus.norm_mFourier_apply])
  have hconj_int : Integrable
      (fun x ↦ UnitAddTorus.mFourier (-m) x * conj ((uC : UnitAddTorus ι → ℂ) x)) volume :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      ((Lp.memLp uC).integrable one_le_two)).bdd_mul
      (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
      (.of_forall fun z ↦ by rw [UnitAddTorus.norm_mFourier_apply])
  have heq_f : (fun x ↦ UnitAddTorus.mFourier (-m) x •
        ((((uC : UnitAddTorus ι → ℂ) x).re : ℝ) : ℂ)) =
      fun x ↦ (1 / 2 : ℂ) • (UnitAddTorus.mFourier (-m) x * (uC : UnitAddTorus ι → ℂ) x +
        UnitAddTorus.mFourier (-m) x * conj ((uC : UnitAddTorus ι → ℂ) x)) := funext fun x ↦ by
    rw [smul_eq_mul, smul_eq_mul, Complex.re_eq_add_conj]; ring
  rw [mCoeff_congr_ae hcoe, heq_f, integral_smul, integral_add huC_int hconj_int, smul_eq_mul]
  have h1 : ∫ x, UnitAddTorus.mFourier (-m) x * (uC : UnitAddTorus ι → ℂ) x ∂volume = c m := by
    simpa [smul_eq_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] using huC_coeff m
  have h2 : ∫ x, UnitAddTorus.mFourier (-m) x * conj ((uC : UnitAddTorus ι → ℂ) x) ∂volume =
      c m := by
    have hconj : (fun x ↦ UnitAddTorus.mFourier (-m) x * conj ((uC : UnitAddTorus ι → ℂ) x)) =
        fun x ↦ conj (UnitAddTorus.mFourier m x * (uC : UnitAddTorus ι → ℂ) x) := funext fun x ↦ by
      rw [map_mul, UnitAddTorus.mFourier_neg]
    rw [hconj, integral_conj,
      show ∫ x, UnitAddTorus.mFourier m x * (uC : UnitAddTorus ι → ℂ) x ∂volume = c (-m) by
        simpa [smul_eq_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] using
          huC_coeff (-m), hc_sym m, RCLike.conj_conj]
  rw [h1, h2]; ring

private def centeredL2OfFourierCoeff {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (hc0 : c 0 = 0) (hc : Memℓp c 2) : centeredL2 (volume : Measure (UnitAddTorus ι)) :=
  ⟨lpOfFourierCoeff hc, by
    rw [mem_centeredL2_iff]
    have h0 := mCoeff_lpOfFourierCoeff hc_sym hc 0
    rw [hc0, mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
      UnitAddTorus.mFourier_zero] at h0
    change ∫ x, (1 : ℂ) • Complex.ofRealCLM ((lpOfFourierCoeff hc : UnitAddTorus ι → ℝ) x) ∂
        volume = 0 at h0
    simp_rw [one_smul] at h0
    rw [Complex.ofRealCLM.integral_comp_comm
      ((Lp.memLp (lpOfFourierCoeff hc)).integrable one_le_two)] at h0
    exact Complex.ofReal_eq_zero.mp h0⟩

private def trigProj (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.imCLM else Complex.reCLM

private def realTrigMode (b : Bool) (m : ι → ℤ) (x : UnitAddTorus ι) : ℝ :=
  trigProj b (UnitAddTorus.mFourier m x)

private lemma memLp_realTrigMode (b : Bool) (m : ι → ℤ) :
    MemLp (realTrigMode b m) 2 (volume : Measure (UnitAddTorus ι)) :=
  MemLp.of_bound
    ((trigProj b).continuous.comp (UnitAddTorus.mFourier m).continuous).aestronglyMeasurable
    1 (.of_forall fun x ↦ by
      cases b <;> simp only [realTrigMode, trigProj, Bool.false_eq_true, ↓reduceIte,
        Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs]
      · exact (Complex.abs_re_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply m x)
      · exact (Complex.abs_im_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply m x))

private def realTrigModeCL2 (b : Bool) {m : ι → ℤ} (hm : m ≠ 0) :
    centeredL2 (volume : Measure (UnitAddTorus ι)) :=
  ⟨(memLp_realTrigMode b m).toLp (realTrigMode b m), by
    rw [mem_centeredL2_iff, integral_congr_ae (MemLp.coeFn_toLp _)]
    rw [show (∫ x, realTrigMode b m x ∂volume) = trigProj b (∫ x, UnitAddTorus.mFourier m x ∂volume)
      from (trigProj b).integral_comp_comm
        (integrable_of_continuous (UnitAddTorus.mFourier m).continuous),
      integral_mFourier_volume, ite_eq_right_iff.mpr fun h ↦ (hm h).elim, map_zero]⟩

private lemma inner_realTrigModeCL2 (b : Bool) {m : ι → ℤ} (hm : m ≠ 0)
    (u : centeredL2 (volume : Measure (UnitAddTorus ι))) :
    ⟪u, realTrigModeCL2 b hm⟫_ℝ =
      if b then -(mCoeff u.1 m).im else (mCoeff u.1 m).re := by
  change ⟪u.1, (memLp_realTrigMode b m).toLp (realTrigMode b m)⟫_ℝ = _
  rw [L2.inner_def]
  have hint : Integrable
      (fun x ↦ UnitAddTorus.mFourier (-m) x * ((u.1 : UnitAddTorus ι → ℝ) x : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp ((Lp.memLp u.1).integrable one_le_two)).bdd_mul
      (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
      (.of_forall fun z ↦ by rw [UnitAddTorus.norm_mFourier_apply])
  have hae : (fun x ↦ ⟪(u.1 : UnitAddTorus ι → ℝ) x,
        (((memLp_realTrigMode b m).toLp (realTrigMode b m) : Lp ℝ 2 volume) :
          UnitAddTorus ι → ℝ) x⟫_ℝ) =ᵐ[volume]
      fun x ↦ (if b then -1 else 1 : ℝ) *
        trigProj b (UnitAddTorus.mFourier (-m) x * ((u.1 : UnitAddTorus ι → ℝ) x : ℂ)) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_realTrigMode b m)] with x hx
    rw [hx]; cases b <;>
      simp [realTrigMode, trigProj, RCLike.inner_apply, UnitAddTorus.mFourier_neg,
        Complex.mul_im, mul_comm]
  rw [integral_congr_ae hae, integral_const_mul, (trigProj b).integral_comp_comm hint]
  cases b <;> simp [trigProj, mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    smul_eq_mul]

private lemma mCoeff_realTrigModeCL2 (b : Bool) {m : ι → ℤ} (hm : m ≠ 0) (k : ι → ℤ) :
    mCoeff (realTrigModeCL2 b hm).1 k =
      (if b then (1 / (2 * Complex.I)) else (1 / 2 : ℂ)) *
        ((if k = m then 1 else 0) + (if b then (-1 : ℂ) else 1) *
          (if k = -m then 1 else 0)) := by
  have hae : (fun x ↦ UnitAddTorus.mFourier (-k) x •
        (((realTrigModeCL2 b hm).1 : UnitAddTorus ι → ℝ) x : ℂ)) =ᵐ[volume]
      fun x ↦ (if b then (1 / (2 * Complex.I)) else (1 / 2 : ℂ)) •
        (UnitAddTorus.mFourier (-k) x • UnitAddTorus.mFourier m x +
          (if b then (-1 : ℂ) else 1) •
            (UnitAddTorus.mFourier (-k) x • UnitAddTorus.mFourier (-m) x)) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_realTrigMode b m)] with x hx
    change UnitAddTorus.mFourier (-k) x •
        ((((memLp_realTrigMode b m).toLp (realTrigMode b m) : Lp ℝ 2 volume) :
          UnitAddTorus ι → ℝ) x : ℂ) = _
    rw [hx]; cases b <;> dsimp only [realTrigMode, trigProj]
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.reCLM_apply, UnitAddTorus.mFourier_neg,
        Complex.re_eq_add_conj, smul_eq_mul]; ring
    · simp only [↓reduceIte, Complex.imCLM_apply, UnitAddTorus.mFourier_neg,
        Complex.im_eq_sub_conj, smul_eq_mul]; ring
  have hint (n : ι → ℤ) : Integrable
      (fun x ↦ UnitAddTorus.mFourier (-k) x • UnitAddTorus.mFourier n x) volume :=
    integrable_of_continuous ((UnitAddTorus.mFourier (-k)).continuous.mul
      (UnitAddTorus.mFourier n).continuous)
  have hint' : Integrable (fun x ↦ (if b then (-1 : ℂ) else 1) •
      (UnitAddTorus.mFourier (-k) x • UnitAddTorus.mFourier (-m) x)) volume :=
    (hint (-m)).smul (if b then (-1 : ℂ) else 1)
  rw [mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, integral_congr_ae hae,
    integral_smul, integral_add (hint m) hint', integral_smul,
    ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
    Pi.single_apply, Pi.single_apply, smul_eq_mul, smul_eq_mul]

private lemma re_tsum_mFourier_of_symm {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (hc_sum : Summable fun m ↦ ‖c m‖) (x : UnitAddTorus ι) :
    (((∑' m : ι → ℤ, c m * UnitAddTorus.mFourier m x).re : ℝ) : ℂ) =
      ∑' m : ι → ℤ, c m * UnitAddTorus.mFourier m x := by
  rw [← Complex.conj_eq_iff_re]
  have hts : HasSum (fun m ↦ c m * UnitAddTorus.mFourier m x)
      (∑' m : ι → ℤ, c m * UnitAddTorus.mFourier m x) :=
    (Summable.of_norm_bounded hc_sum fun m ↦ by
      rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]).hasSum
  rw [show conj (∑' m : ι → ℤ, c m * UnitAddTorus.mFourier m x) =
      Complex.conjCLE.toContinuousLinearMap
        (∑' m : ι → ℤ, c m * UnitAddTorus.mFourier m x) from rfl,
    Complex.conjCLE.toContinuousLinearMap.map_tsum hts.summable]
  refine (tsum_congr fun m ↦ ?_).trans ((Equiv.neg (ι → ℤ)).tsum_eq
      (fun m ↦ c m * UnitAddTorus.mFourier m x))
  change conj (c m * UnitAddTorus.mFourier m x) = c (-m) * UnitAddTorus.mFourier (-m) x
  simp [hc_sym m, UnitAddTorus.mFourier_neg]

end TorusFourierHelpers

/-! ### 1. Hilbert-scale realization and Fourier contraction on `CenteredPowerSpace` -/

section FourierPowerSpaceBridge

variable {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}

/-- Square-integrability of `torusFourierFeature ha` under normalized Lebesgue measure `volume`. -/
theorem memLp_torusFourierFeature (ha : IsSymmetricFourierWeight a) :
    MemLp (torusFourierFeature ha) 2 (volume : Measure (UnitAddTorus ι)) :=
  MemLp.of_bound (stronglyMeasurable_torusFourierFeature ha).aestronglyMeasurable
    (Real.sqrt (∑' m : ι → ℤ, a m))
    (.of_forall fun x ↦ by rw [← Real.sqrt_sq (norm_nonneg _), norm_torusFourierFeature_sq])

private lemma inner_centeredIntegralOp_torusFourier (ha : IsSymmetricFourierWeight a)
    (f g : centeredL2 (volume : Measure (UnitAddTorus ι))) :
    ⟪centeredIntegralOp (memLp_torusFourierFeature ha) f, g⟫_ℝ =
      ∫ y, (g.1 : UnitAddTorus ι → ℝ) y *
        (∫ x, (f.1 : UnitAddTorus ι → ℝ) x * torusFourierKernel a x y ∂volume) ∂volume := by
  let hϕ := memLp_torusFourierFeature ha
  rw [inner_centeredIntegralOp_apply, adjoint_centeredFeatureOp_eq_integral_smul hϕ g,
    ← integral_inner (𝕜 := ℝ) (integrable_lp_smul_of_memLp hϕ g.1)
      ((centeredFeatureOp hϕ).adjoint f)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [real_inner_smul_right]; congr 1
  rw [adjoint_centeredFeatureOp_eq_integral_smul hϕ f, real_inner_comm,
    ← integral_inner (𝕜 := ℝ) (integrable_lp_smul_of_memLp hϕ f.1) (torusFourierFeature ha y)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [real_inner_smul_right, inner_torusFourierFeature ha y x, torusFourierKernel_symm]

private lemma integral_mul_torusFourierKernel (ha : IsSymmetricFourierWeight a)
    (f : centeredL2 (volume : Measure (UnitAddTorus ι))) :
    let c : (ι → ℤ) → ℂ := fun m ↦ (a m : ℂ) * mCoeff f.1 m
    (Summable fun m ↦ ‖c m‖) ∧
      ∀ y : UnitAddTorus ι,
        ((∫ x, (f.1 : UnitAddTorus ι → ℝ) x * torusFourierKernel a x y ∂volume : ℝ) : ℂ) =
          ∑' m : ι → ℤ, c m * UnitAddTorus.mFourier m y := by
  let c : (ι → ℤ) → ℂ := fun m ↦ (a m : ℂ) * mCoeff f.1 m
  have hf_int : Integrable (fun x ↦ (f.1 : UnitAddTorus ι → ℝ) x) volume :=
    (Lp.memLp f.1).integrable one_le_two
  have hc_bd (m : ι → ℤ) : ‖c m‖ ≤ a m * ∫ x, |(f.1 : UnitAddTorus ι → ℝ) x| ∂volume := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha.nonneg m)]
    refine mul_le_mul_of_nonneg_left ?_ (ha.nonneg m)
    rw [mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    dsimp only; rw [smul_eq_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hc_bd (ha.summable.mul_right _),
    fun y ↦ ?_⟩
  have hk_cont : Continuous fun x ↦ torusFourierKernel a x y :=
    (continuous_torusFourierKernel ha).comp (Continuous.prodMk_left y)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk_cont.continuousOn
  have hint_real : Integrable
      (fun x ↦ (f.1 : UnitAddTorus ι → ℝ) x * torusFourierKernel a x y) volume :=
    Integrable.mono' (hf_int.norm.mul_const C)
      ((Lp.aestronglyMeasurable f.1).mul hk_cont.aestronglyMeasurable) (.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x (Set.mem_univ x)) (norm_nonneg _))
  have hcast : ((∫ x, (f.1 : UnitAddTorus ι → ℝ) x * torusFourierKernel a x y ∂volume : ℝ) : ℂ) =
      ∫ x, ((f.1 : UnitAddTorus ι → ℝ) x : ℂ) * (torusFourierKernel a x y : ℂ) ∂volume := by
    simpa using (Complex.ofRealCLM.integral_comp_comm hint_real).symm
  have hexp : (fun x ↦ ((f.1 : UnitAddTorus ι → ℝ) x : ℂ) * (torusFourierKernel a x y : ℂ)) =
      fun x ↦ ∑' m : ι → ℤ, ((a m : ℂ) * UnitAddTorus.mFourier (-m) y) *
        (UnitAddTorus.mFourier m x * ((f.1 : UnitAddTorus ι → ℝ) x : ℂ)) := funext fun x ↦ by
    rw [torusFourierKernel_eq_complex_tsum ha x y, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [sub_eq_add_neg, UnitAddTorus.mFourier_apply_add, mFourier_apply_neg,
      ← UnitAddTorus.mFourier_neg]; ring
  rw [hcast, hexp, integral_tsum]
  · have hswap : (∑' m : ι → ℤ, ∫ x, ((a m : ℂ) * UnitAddTorus.mFourier (-m) y) *
          (UnitAddTorus.mFourier m x * ((f.1 : UnitAddTorus ι → ℝ) x : ℂ)) ∂volume) =
        ∑' m : ι → ℤ, c (-m) * UnitAddTorus.mFourier (-m) y := by
      refine tsum_congr fun m ↦ ?_
      rw [integral_const_mul,
        show ∫ x, UnitAddTorus.mFourier m x * ((f.1 : UnitAddTorus ι → ℝ) x : ℂ) ∂volume =
            mCoeff f.1 (-m) by
          rw [mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg]; rfl]
      dsimp only [c]; rw [ha.neg_eq m]; ring
    rw [hswap]; exact (Equiv.neg (ι → ℤ)).tsum_eq (fun m ↦ c m * UnitAddTorus.mFourier m y)
  · exact fun m ↦ ((UnitAddTorus.mFourier m).continuous.aestronglyMeasurable.mul
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f.1))).const_mul _
  · have hterm (m : ι → ℤ) : (∫⁻ x, ‖((a m : ℂ) * UnitAddTorus.mFourier (-m) y) *
          (UnitAddTorus.mFourier m x * ((f.1 : UnitAddTorus ι → ℝ) x : ℂ))‖ₑ ∂volume) =
        ENNReal.ofReal (a m) * ∫⁻ x, ‖(f.1 : UnitAddTorus ι → ℝ) x‖ₑ ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (ha.nonneg m), UnitAddTorus.norm_mFourier_apply,
          UnitAddTorus.norm_mFourier_apply, Complex.norm_real, mul_one, one_mul,
          ENNReal.ofReal_mul (ha.nonneg m), ofReal_norm]
    simp_rw [hterm, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg ha.nonneg ha.summable]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_int.hasFiniteIntegral.ne

/-- Fourier-coordinate action of `centeredIntegralOp (memLp_torusFourierFeature ha)`. -/
theorem mFourierCoeff_centeredIntegralOp (ha : IsSymmetricFourierWeight a)
    (f : centeredL2 (volume : Measure (UnitAddTorus ι))) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun x ↦ (((centeredIntegralOp (memLp_torusFourierFeature ha) f).1 :
          UnitAddTorus ι → ℝ) x : ℂ)) m =
      if m = 0 then 0
      else (a m : ℂ) * UnitAddTorus.mFourierCoeff
        (fun x ↦ ((f.1 : UnitAddTorus ι → ℝ) x : ℂ)) m := by
  change mCoeff (centeredIntegralOp (memLp_torusFourierFeature ha) f).1 m =
    if m = 0 then 0 else (a m : ℂ) * mCoeff f.1 m
  by_cases hm : m = 0
  · subst hm; simp [mCoeff_zero_of_mem_centeredL2]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    obtain ⟨hc_sum, hKf⟩ := integral_mul_torusFourierKernel ha f
    let c : (ι → ℤ) → ℂ := fun k ↦ (a k : ℂ) * mCoeff f.1 k
    let Kf : UnitAddTorus ι → ℂ := fun y ↦ ∑' k : ι → ℤ, c k • UnitAddTorus.mFourier k y
    have hKf_cont : Continuous Kf := continuous_tsum
      (fun k ↦ (continuous_const (y := c k)).smul (UnitAddTorus.mFourier k).continuous) hc_sum
      fun k y ↦ by rw [norm_smul, UnitAddTorus.norm_mFourier_apply, mul_one]
    have hint : Integrable (fun y ↦ UnitAddTorus.mFourier (-m) y * Kf y) volume :=
      integrable_of_continuous ((UnitAddTorus.mFourier (-m)).continuous.mul hKf_cont)
    have hpart (b : Bool) : (∫ y, (((realTrigModeCL2 b hm).1 : UnitAddTorus ι → ℝ) y) *
          ∫ x, (f.1 : UnitAddTorus ι → ℝ) x * torusFourierKernel a x y ∂volume ∂volume) =
        (if b then -1 else 1 : ℝ) * trigProj b (c m) := by
      have hae : (fun y ↦ (((realTrigModeCL2 b hm).1 : UnitAddTorus ι → ℝ) y) *
            ∫ x, (f.1 : UnitAddTorus ι → ℝ) x * torusFourierKernel a x y ∂volume) =ᵐ[volume]
          fun y ↦ (if b then -1 else 1 : ℝ) *
            trigProj b (UnitAddTorus.mFourier (-m) y * Kf y) := by
        filter_upwards [MemLp.coeFn_toLp (memLp_realTrigMode b m)] with y hy
        change ((memLp_realTrigMode b m).toLp (realTrigMode b m) : UnitAddTorus ι → ℝ) y * _ = _
        have hKfy : ((∫ x, (f.1 : UnitAddTorus ι → ℝ) x * torusFourierKernel a x y ∂volume : ℝ) :
            ℂ) = Kf y := (hKf y).trans (tsum_congr fun _ ↦ rfl)
        have hstep : realTrigMode b m y * (∫ x, (f.1 : UnitAddTorus ι → ℝ) x *
              torusFourierKernel a x y ∂volume) =
            (if b then -1 else 1 : ℝ) * trigProj b (UnitAddTorus.mFourier (-m) y *
              ((∫ x, (f.1 : UnitAddTorus ι → ℝ) x *
                torusFourierKernel a x y ∂volume : ℝ) : ℂ)) := by
          cases b <;> dsimp only [realTrigMode, trigProj] <;>
            rw [UnitAddTorus.mFourier_neg] <;> simp [Complex.mul_re, Complex.mul_im]
        rw [hy, hstep, hKfy]
      rw [integral_congr_ae hae, integral_const_mul, (trigProj b).integral_comp_comm hint]
      congr 1; change trigProj b (∫ y, UnitAddTorus.mFourier (-m) y • Kf y ∂volume) = _
      rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hc_sum m]
    have hre := inner_realTrigModeCL2 false hm (centeredIntegralOp (memLp_torusFourierFeature ha) f)
    have him := inner_realTrigModeCL2 true hm (centeredIntegralOp (memLp_torusFourierFeature ha) f)
    rw [inner_centeredIntegralOp_torusFourier, hpart false] at hre
    rw [inner_centeredIntegralOp_torusFourier, hpart true] at him
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, trigProj,
      Complex.reCLM_apply, Complex.imCLM_apply] at hre him
    exact (Complex.ext hre (neg_inj.mp him)).symm

private lemma centeredIntegralOp_realTrigModeCL2 (ha : IsSymmetricFourierWeight a) (b : Bool)
    {m : ι → ℤ} (hm : m ≠ 0) :
    centeredIntegralOp (memLp_torusFourierFeature ha) (realTrigModeCL2 b hm) =
      a m • realTrigModeCL2 b hm := by
  apply Subtype.ext; apply lp_ext_of_mCoeff_eq; intro k
  change mCoeff (centeredIntegralOp (memLp_torusFourierFeature ha) (realTrigModeCL2 b hm)).1 k =
    mCoeff (a m • (realTrigModeCL2 b hm).1) k
  rw [mCoeff, mFourierCoeff_centeredIntegralOp ha (realTrigModeCL2 b hm) k,
    mCoeff_smul (a m) (realTrigModeCL2 b hm).1 k, ← mCoeff, mCoeff_realTrigModeCL2 b hm k]
  by_cases hk : k = 0
  · subst hk; simp [eq_comm, hm, neg_eq_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
    by_cases hkm : k = m <;> by_cases hkneg : k = -m <;> simp [hkm, hkneg, ha.neg_eq m]

/-- The effective subspace of `torusFourierFeature ha` is the entire centered $L^2_0(\pi)$
space: $\mathcal{G} = L^2_0(\pi)$. -/
theorem centeredEffectiveSubspace_torusFourierFeature (ha : IsSymmetricFourierWeight a) :
    centeredEffectiveSubspace (memLp_torusFourierFeature ha) = ⊤ := by
  rw [centeredEffectiveSubspace_def, Submodule.orthogonal_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf; rw [LinearMap.mem_ker, coe_coe] at hf
  apply Subtype.ext; apply lp_ext_of_mCoeff_eq; intro m
  rw [Submodule.coe_zero, mCoeff_zero m]
  by_cases hm : m = 0
  · subst hm; exact mCoeff_zero_of_mem_centeredL2 f
  · have h1 := mFourierCoeff_centeredIntegralOp ha f m
    have h0 : ((0 : centeredL2 (volume : Measure (UnitAddTorus ι))) :
        Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) = 0 := rfl
    rw [hf] at h1
    change mCoeff (0 : centeredL2 (volume : Measure (UnitAddTorus ι))).1 m =
      if m = 0 then 0 else (a m : ℂ) * mCoeff f.1 m at h1
    rw [h0, mCoeff_zero m, ite_eq_right_iff.mpr fun h ↦ (hm h).elim] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Complex.ofReal_ne_zero.mpr (ha.pos hm).ne')

private lemma trigProj_mCoeff_centeredEffectiveScaleOp (ha : IsSymmetricFourierWeight a) (α : ℝ)
    (g : centeredEffectiveSubspace (memLp_torusFourierFeature ha)) {m : ι → ℤ} (hm : m ≠ 0)
    (b : Bool) :
    trigProj b (mCoeff (centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α g :
        centeredL2 volume).1 m) =
      trigProj b (((a m ^ (max α 0 / 2) : ℝ) : ℂ) * mCoeff g.1.1 m) := by
  let e : centeredEffectiveSubspace (memLp_torusFourierFeature ha) :=
    ⟨realTrigModeCL2 b hm, centeredEffectiveSubspace_torusFourierFeature ha ▸ Submodule.mem_top⟩
  have heig : centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α e =
      a m ^ (max α 0 / 2) • e := by
    have hs := centeredEffectiveScaleOp_eigenvector (memLp_torusFourierFeature ha)
      (le_max_right α 0) (ha.pos hm) (e := e)
      (Subtype.ext (centeredIntegralOp_realTrigModeCL2 ha b hm))
    rwa [show centeredEffectiveScaleOp (memLp_torusFourierFeature ha) (max α 0) e =
        centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α e by
      rw [centeredEffectiveScaleOp_def, centeredEffectiveScaleOp_def,
        max_eq_left (le_max_right _ _)]] at hs
  have hsym : ⟪centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α g, e⟫_ℝ =
      ⟪g, centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α e⟫_ℝ :=
    isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α) g e
  rw [heig, real_inner_smul_right] at hsym
  change ⟪(centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α g).1,
      realTrigModeCL2 b hm⟫_ℝ =
    a m ^ (max α 0 / 2) * ⟪g.1, realTrigModeCL2 b hm⟫_ℝ at hsym
  rw [inner_realTrigModeCL2 b hm, inner_realTrigModeCL2 b hm] at hsym
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, trigProj, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hsym ⊢
  · exact hsym
  · exact neg_inj.mp (by rw [hsym]; ring)

/-- Fourier-coordinate action of `centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α`. -/
theorem mFourierCoeff_centeredEffectiveScaleOp (ha : IsSymmetricFourierWeight a) (α : ℝ)
    (g : centeredEffectiveSubspace (memLp_torusFourierFeature ha)) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦
        (((centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α g : centeredL2 volume).1 :
          UnitAddTorus ι → ℝ) x : ℂ)) m =
      if m = 0 then 0
      else ((a m ^ (max α 0 / 2) : ℝ) : ℂ) *
        UnitAddTorus.mFourierCoeff (fun x ↦ ((g.1.1 : UnitAddTorus ι → ℝ) x : ℂ)) m := by
  change mCoeff (centeredEffectiveScaleOp (memLp_torusFourierFeature ha) α g :
      centeredL2 volume).1 m =
    if m = 0 then 0 else ((a m ^ (max α 0 / 2) : ℝ) : ℂ) * mCoeff g.1.1 m
  by_cases hm : m = 0
  · subst hm; simp [mCoeff_zero_of_mem_centeredL2]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact Complex.ext (trigProj_mCoeff_centeredEffectiveScaleOp ha α g hm false)
      (trigProj_mCoeff_centeredEffectiveScaleOp ha α g hm true)

private lemma mCoeff_toCenteredL2 (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (m : ι → ℤ) :
    mCoeff f.toCenteredL2.1 m =
      if m = 0 then 0 else ((a m ^ (α / 2) : ℝ) : ℂ) * mCoeff f.preimage.1.1 m := by
  rw [mCoeff, CenteredPowerSpace.toCenteredL2_def, CenteredPowerSpace.toEffectiveSubspace_def,
    mFourierCoeff_centeredEffectiveScaleOp ha α f.preimage m, max_eq_left hα]; rfl

private lemma summable_norm_mCoeff_toCenteredL2 (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hα : 0 ≤ α) (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) :
    Summable (fun m : ι → ℤ ↦ ‖mCoeff f.toCenteredL2.1 m‖) := by
  have hf_sum : Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦ ‖mCoeff f.preimage.1.1 m.1‖ ^ 2) :=
    (hasSum_sq_mCoeff f.preimage.1.1).summable.comp_injective Subtype.val_injective
  have ha_sq (m : {m : ι → ℤ // m ≠ 0}) : (a m.1 ^ (α / 2)) ^ 2 = a m.1 ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha.pos m.2).le]; congr 1; norm_num
  let u : lp (fun _ : {m : ι → ℤ // m ≠ 0} ↦ ℝ) 2 := ⟨fun m ↦ a m.1 ^ (α / 2),
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ha_sq] using hκ)⟩
  let v : lp (fun _ : {m : ι → ℤ // m ≠ 0} ↦ ℝ) 2 :=
    ⟨fun m ↦ ‖mCoeff f.preimage.1.1 m.1‖,
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hf_sum)⟩
  have huv_eq : (fun m : {m : ι → ℤ // m ≠ 0} ↦ ⟪u m, v m⟫_ℝ) =
      fun m ↦ ‖mCoeff f.toCenteredL2.1 m.1‖ := funext fun m ↦ by
    rw [mCoeff_toCenteredL2 ha hα f m.1, ite_eq_right_iff.mpr fun h ↦ (m.2 h).elim,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (ha.pos m.2).le _)]
    change ‖mCoeff f.preimage.1.1 m.1‖ * a m.1 ^ (α / 2) = _; ring
  refine (Subtype.val_injective.summable_iff fun m hm ↦ ?_).mp (huv_eq ▸ lp.summable_inner u v)
  have hm0 : m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
  subst hm0; simp [mCoeff_toCenteredL2 ha hα f 0]

private def fourierPowerRep (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) (x : UnitAddTorus ι) :
    CenteredPowerSpace (memLp_torusFourierFeature ha) α :=
  let c : (ι → ℤ) → ℂ :=
    fun m ↦ if m = 0 then 0 else ((a m ^ (α / 2) : ℝ) : ℂ) * UnitAddTorus.mFourier (-m) x
  have hc_sym : ∀ m, c (-m) = conj (c m) := fun m ↦ by
    dsimp only [c]; by_cases hm : m = 0
    · subst hm; simp
    · simp [hm, ha.neg_eq m, UnitAddTorus.mFourier_neg]
  have hc_sum : Summable (fun m : ι → ℤ ↦ ‖c m‖ ^ 2) := by
    have hsub : Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦ ‖c m.1‖ ^ 2) := hκ.congr fun m ↦ by
      dsimp only [c]
      rw [ite_eq_right_iff.mpr fun h ↦ (m.2 h).elim, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (ha.pos m.2).le _),
        UnitAddTorus.norm_mFourier_apply, mul_one, ← Real.rpow_natCast, Nat.cast_two,
        ← Real.rpow_mul (ha.pos m.2).le, div_mul_cancel₀ _ two_ne_zero]
    exact (Subtype.val_injective.summable_iff fun m hm ↦ by
      have hm0 : m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
      subst hm0; simp [c]).mp hsub
  ⟨⟨centeredL2OfFourierCoeff hc_sym (by simp [c])
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hc_sum)),
    (centeredEffectiveSubspace_torusFourierFeature ha) ▸ Submodule.mem_top⟩⟩

private lemma mCoeff_fourierPowerRep (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) (x : UnitAddTorus ι) (m : ι → ℤ) :
    mCoeff (fourierPowerRep ha hκ x).preimage.1.1 m =
      if m = 0 then 0 else ((a m ^ (α / 2) : ℝ) : ℂ) * UnitAddTorus.mFourier (-m) x := by
  refine mCoeff_lpOfFourierCoeff (fun k ↦ ?_) _ m
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, ha.neg_eq k, UnitAddTorus.mFourier_neg]

private def fourierScaleEvalFun (ha : IsSymmetricFourierWeight a) (α : ℝ)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (x : UnitAddTorus ι) : ℝ :=
  (∑' m : ι → ℤ, mCoeff f.toCenteredL2.1 m * UnitAddTorus.mFourier m x).re

private lemma inner_fourierPowerRep_eq (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (x : UnitAddTorus ι) :
    ⟪f, fourierPowerRep ha hκ x⟫_ℝ = fourierScaleEvalFun ha α f x := by
  rw [CenteredPowerSpace.inner_def]
  change ⟪f.preimage.1.1, (fourierPowerRep ha hκ x).preimage.1.1⟫_ℝ = _
  have hsum := hasSum_prod_mCoeff f.preimage.1.1 (fourierPowerRep ha hκ x).preimage.1.1
  have hterm (m : ι → ℤ) :
      (conj (mCoeff f.preimage.1.1 m) * mCoeff (fourierPowerRep ha hκ x).preimage.1.1 m).re =
        (mCoeff f.toCenteredL2.1 m * UnitAddTorus.mFourier m x).re := by
    rw [mCoeff_fourierPowerRep ha hκ x m, mCoeff_toCenteredL2 ha hα f m]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte, UnitAddTorus.mFourier_neg]
      rw [← Complex.conj_re ((((a m ^ (α / 2) : ℝ) : ℂ) * mCoeff f.preimage.1.1 m) *
        UnitAddTorus.mFourier m x)]
      congr 1; simp only [map_mul, Complex.conj_ofReal]; ring
  have hprod_sum : Summable (fun m : ι → ℤ ↦
      mCoeff f.toCenteredL2.1 m * UnitAddTorus.mFourier m x) :=
    Summable.of_norm_bounded (summable_norm_mCoeff_toCenteredL2 ha hα hκ f) fun m ↦ by
      rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
  exact (hsum.congr_fun fun m ↦ (hterm m).symm).unique (Complex.reCLM.hasSum hprod_sum.hasSum)

private lemma fourierScaleEvalFun_ae_eq (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) :
    ((f.toCenteredL2 : centeredL2 (volume : Measure (UnitAddTorus ι))) : Lp ℝ 2 volume) =ᵐ[volume]
      fourierScaleEvalFun ha α f := by
  have hc_sum := summable_norm_mCoeff_toCenteredL2 ha hα hκ f
  let gC : UnitAddTorus ι → ℂ := fun x ↦ ∑' m : ι → ℤ,
    mCoeff f.toCenteredL2.1 m * UnitAddTorus.mFourier m x
  have hgC_cont : Continuous gC := continuous_tsum
    (fun m ↦ continuous_const.mul (UnitAddTorus.mFourier m).continuous) hc_sum
    fun m x ↦ by rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
  let gR : C(UnitAddTorus ι, ℝ) := ⟨fourierScaleEvalFun ha α f, Complex.continuous_re.comp hgC_cont⟩
  let gLp : Lp ℝ 2 (volume : Measure (UnitAddTorus ι)) := ContinuousMap.toLp 2 volume ℝ gR
  have hgLp_eq : gLp = f.toCenteredL2.1 := by
    apply lp_ext_of_mCoeff_eq; intro m
    have hae : (fun x ↦ ((gLp : UnitAddTorus ι → ℝ) x : ℂ)) =ᵐ[volume] gC := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ) gR] with x hx
      rw [hx]; exact re_tsum_mFourier_of_symm (fun k ↦ mFourierCoeff_ofReal_neg _ k) hc_sum x
    rw [mCoeff, mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      integral_congr_ae (ae_eq_rfl.smul hae),
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hc_sum m
  rw [← hgLp_eq]; exact ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ) gR

private lemma torusFourierKernel_scaleFourierWeight (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) (x y : UnitAddTorus ι) :
    torusFourierKernel (scaleFourierWeight a α) x y =
      ∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α * (UnitAddTorus.mFourier m.1 (x - y)).re := by
  let ϕ := fourierScaleFeature ha hκ
  have hsm := stronglyMeasurable_fourierScaleFeature ha hκ
  have hdirac (z : UnitAddTorus ι) : Integrable ϕ (Measure.dirac z) :=
    Integrable.of_bound hsm.aestronglyMeasurable (fourierScaleConst a α)
      (.of_forall fun w ↦ (norm_fourierScaleFeature ha hκ w).le)
  have hL : mmd ϕ (Measure.dirac x) (Measure.dirac y) ^ 2 =
      2 * fourierScaleConst a α ^ 2 - 2 * torusFourierKernel (scaleFourierWeight a α) x y := by
    rw [mmd_eq_norm_meanEmbedding_sub (hdirac x) (hdirac y),
      meanEmbedding_dirac_of_stronglyMeasurable hsm x,
      meanEmbedding_dirac_of_stronglyMeasurable hsm y, norm_sub_sq_real,
      norm_fourierScaleFeature ha hκ x, norm_fourierScaleFeature ha hκ y,
      inner_fourierScaleFeature ha hκ x y]
    ring
  have hR : mmd ϕ (Measure.dirac x) (Measure.dirac y) ^ 2 =
      2 * fourierScaleConst a α ^ 2 -
        2 * ∑' m : {m : ι → ℤ // m ≠ 0}, a m.1 ^ α * (UnitAddTorus.mFourier m.1 (x - y)).re := by
    rw [mmd_fourierScaleFeature_sq ha hκ, fourierSignedDualNormSq_def]
    have hterm (m : {m : ι → ℤ // m ≠ 0}) :
        a m.1 ^ α * ‖∫ z, star (UnitAddTorus.mFourier m.1 z) ∂Measure.dirac x -
          ∫ z, star (UnitAddTorus.mFourier m.1 z) ∂Measure.dirac y‖ ^ 2 =
          2 * a m.1 ^ α - 2 * (a m.1 ^ α * (UnitAddTorus.mFourier m.1 (x - y)).re) := by
      have hmx : ‖UnitAddTorus.mFourier m.1 x‖ ^ 2 = 1 := by
        rw [UnitAddTorus.norm_mFourier_apply, one_pow]
      have hmy : ‖UnitAddTorus.mFourier m.1 y‖ ^ 2 = 1 := by
        rw [UnitAddTorus.norm_mFourier_apply, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hmx hmy
      rw [integral_dirac, integral_dirac, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        sub_eq_add_neg x y, UnitAddTorus.mFourier_apply_add, mFourier_apply_neg]
      simp only [RCLike.star_def, Complex.sub_re, Complex.conj_re, Complex.sub_im,
        Complex.conj_im, Complex.mul_re]
      linear_combination a m.1 ^ α * (hmx + hmy)
    have hs1 : Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦ 2 * a m.1 ^ α) := hκ.mul_left 2
    have hs2' : Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦
        a m.1 ^ α * (UnitAddTorus.mFourier m.1 (x - y)).re) :=
      Summable.of_norm_bounded hκ fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (ha.pos m.2).le _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (ha.pos m.2).le _)
          ((Complex.abs_re_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply m.1 _))
    have hs2 := hs2'.mul_left 2
    simp_rw [hterm]
    rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left,
      fourierScaleConst_sq (fun _ hm ↦ (ha.pos hm).le) α]
  linarith

private lemma inner_fourierPowerRep_representer (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) (x y : UnitAddTorus ι) :
    ⟪fourierPowerRep ha hκ x, fourierPowerRep ha hκ y⟫_ℝ =
      torusFourierKernel (scaleFourierWeight a α) x y := by
  rw [CenteredPowerSpace.inner_def, torusFourierKernel_scaleFourierWeight ha hκ x y]
  change ⟪(fourierPowerRep ha hκ x).preimage.1.1,
    (fourierPowerRep ha hκ y).preimage.1.1⟫_ℝ = _
  have hsum : HasSum (fun m : {m : ι → ℤ // m ≠ 0} ↦
      (conj (mCoeff (fourierPowerRep ha hκ x).preimage.1.1 m.1) *
        mCoeff (fourierPowerRep ha hκ y).preimage.1.1 m.1).re)
      ⟪(fourierPowerRep ha hκ x).preimage.1.1, (fourierPowerRep ha hκ y).preimage.1.1⟫_ℝ :=
    (Subtype.val_injective.hasSum_iff fun m hm ↦ by
      have hm0 : m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
      subst hm0; simp [mCoeff_fourierPowerRep]).mpr
      (hasSum_prod_mCoeff (fourierPowerRep ha hκ x).preimage.1.1
        (fourierPowerRep ha hκ y).preimage.1.1)
  have hterm (m : {m : ι → ℤ // m ≠ 0}) :
      (conj (mCoeff (fourierPowerRep ha hκ x).preimage.1.1 m.1) *
        mCoeff (fourierPowerRep ha hκ y).preimage.1.1 m.1).re =
        a m.1 ^ α * (UnitAddTorus.mFourier m.1 (x - y)).re := by
    rw [mCoeff_fourierPowerRep ha hκ x m.1, mCoeff_fourierPowerRep ha hκ y m.1]
    simp only [m.2, ↓reduceIte, map_mul, Complex.conj_ofReal, UnitAddTorus.mFourier_neg,
      RCLike.conj_conj, ← mFourier_apply_neg m.1 y]
    have hp : ((a m.1 ^ (α / 2) : ℝ) : ℂ) * ((a m.1 ^ (α / 2) : ℝ) : ℂ) =
        ((a m.1 ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (ha.pos m.2), add_halves]
    rw [sub_eq_add_neg, UnitAddTorus.mFourier_apply_add, show
        (((a m.1 ^ (α / 2) : ℝ) : ℂ) * UnitAddTorus.mFourier m.1 x) *
          (((a m.1 ^ (α / 2) : ℝ) : ℂ) * UnitAddTorus.mFourier m.1 (-y)) =
        ((a m.1 ^ α : ℝ) : ℂ) * (UnitAddTorus.mFourier m.1 x * UnitAddTorus.mFourier m.1 (-y)) by
      linear_combination (UnitAddTorus.mFourier m.1 x * UnitAddTorus.mFourier m.1 (-y)) * hp,
      Complex.re_ofReal_mul]
  exact (hsum.congr_fun fun m ↦ (hterm m).symm).tsum_eq.symm

private lemma continuous_fourierPowerRep (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    Continuous (fourierPowerRep ha hκ) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hkc := continuous_torusFourierKernel (isSymmetricFourierWeight_scaleFourierWeight ha hκ)
  have h0 : ContinuousAt (fun x ↦ torusFourierKernel (scaleFourierWeight a α) x x -
        2 * torusFourierKernel (scaleFourierWeight a α) x x₀ +
        torusFourierKernel (scaleFourierWeight a α) x₀ x₀) x₀ :=
    (((hkc.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_const.mul (hkc.comp (continuous_id.prodMk continuous_const)))).add
      continuous_const).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp h0.tendsto (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
  have hsq : ‖fourierPowerRep ha hκ x - fourierPowerRep ha hκ x₀‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq_real]
    simp_rw [← real_inner_self_eq_norm_sq, inner_fourierPowerRep_representer]
    have hlt := (abs_lt.mp (hball hx)).2
    rw [torusFourierKernel_self, torusFourierKernel_self] at hlt ⊢
    linarith
  rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

/-- Pointwise reproducing Hilbert-scale realization of `CenteredPowerSpace` for
`torusFourierFeature`. -/
def fourierScalePowerRealization (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    PowerSpaceRealization (memLp_torusFourierFeature ha) α where
  representer := fourierPowerRep ha hκ
  evalFun := fourierScaleEvalFun ha α
  stronglyMeasurable_representer := (continuous_fourierPowerRep ha hκ).stronglyMeasurable
  evalFun_eq_inner f x := (inner_fourierPowerRep_eq ha hα hκ f x).symm
  coeFn_toCenteredL2_ae_eq f := fourierScaleEvalFun_ae_eq ha hα hκ f

theorem norm_fourierScalePowerRealization_representer (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hα : 0 ≤ α) (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (x : UnitAddTorus ι) :
    ‖(fourierScalePowerRealization ha hα hκ).representer x‖ = fourierScaleConst a α := by
  refine (sq_eq_sq₀ (norm_nonneg _) (fourierScaleConst_nonneg a α)).mp ?_
  rw [← real_inner_self_eq_norm_sq]
  change ⟪fourierPowerRep ha hκ x, fourierPowerRep ha hκ x⟫_ℝ = _
  rw [inner_fourierPowerRep_representer, ← inner_fourierScaleFeature ha hκ x x,
    real_inner_self_eq_norm_sq, norm_fourierScaleFeature ha hκ x]

theorem continuous_fourierScalePowerRealization_representer (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hα : 0 ≤ α) (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    Continuous (fourierScalePowerRealization ha hα hκ).representer :=
  continuous_fourierPowerRep ha hκ

theorem continuous_fourierScalePowerRealization_evalFun (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hα : 0 ≤ α) (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) :
    Continuous ((fourierScalePowerRealization ha hα hκ).evalFun f) :=
  (fourierScalePowerRealization ha hα hκ).continuous_evalFun_of_continuous
    (continuous_fourierScalePowerRealization_representer ha hα hκ) f

/-- Isometric equivalence between the centered Sobolev RKHS `TorusFourierRKHS` of weights
$a_m^\alpha$ and `CenteredPowerSpace (memLp_torusFourierFeature ha) α`. -/
def fourierPowerSpaceEquiv (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    TorusFourierRKHS (isSymmetricFourierWeight_scaleFourierWeight ha hκ) ≃ₗᵢ[ℝ]
      CenteredPowerSpace (memLp_torusFourierFeature ha) α := by
  refine (posSemidef_torusFourierKernel
      (isSymmetricFourierWeight_scaleFourierWeight ha hκ)).kolmogorovEquiv
    (fourierScalePowerRealization ha hα hκ).representer
    (inner_fourierPowerRep_representer ha hκ) ?_
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf; rw [Submodule.mem_orthogonal] at hf
  apply CenteredPowerSpace.injective_toCenteredL2
  rw [CenteredPowerSpace.toCenteredL2_zero]; apply Subtype.ext; apply Lp.ext
  refine ((fourierScalePowerRealization ha hα hκ).coeFn_toCenteredL2_ae_eq f).trans ?_
  refine Filter.EventuallyEq.trans (.of_forall fun x ↦ ?_) (Lp.coeFn_zero ℝ 2 volume).symm
  rw [(fourierScalePowerRealization ha hα hκ).evalFun_eq_inner, real_inner_comm,
    hf _ (Submodule.subset_span ⟨x, rfl⟩)]
  rfl

@[simp, grind =]
theorem fourierPowerSpaceEquiv_fourierScaleFeature (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hα : 0 ≤ α) (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) (x : UnitAddTorus ι) :
    fourierPowerSpaceEquiv ha hα hκ (fourierScaleFeature ha hκ x) =
      (fourierScalePowerRealization ha hα hκ).representer x := by
  rw [fourierScaleFeature_def, torusFourierFeature_def, fourierPowerSpaceEquiv]
  exact (posSemidef_torusFourierKernel
    (isSymmetricFourierWeight_scaleFourierWeight ha hκ)).kolmogorovEquiv_apply
    (fourierScalePowerRealization ha hα hκ).representer
    (inner_fourierPowerRep_representer ha hκ) _ x

theorem mmd_fourierScalePowerRealization_eq (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (μ ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mmd (fourierScalePowerRealization ha hα hκ).representer μ ν =
      mmd (fourierScaleFeature ha hκ) μ ν := by
  let R := fourierScalePowerRealization ha hα hκ
  let e := fourierPowerSpaceEquiv ha hα hκ
  have hμ : Integrable (fourierScaleFeature ha hκ) μ :=
    Integrable.of_bound (stronglyMeasurable_fourierScaleFeature ha hκ).aestronglyMeasurable
      (fourierScaleConst a α) (.of_forall fun x ↦ (norm_fourierScaleFeature ha hκ x).le)
  have hν : Integrable (fourierScaleFeature ha hκ) ν :=
    Integrable.of_bound (stronglyMeasurable_fourierScaleFeature ha hκ).aestronglyMeasurable
      (fourierScaleConst a α) (.of_forall fun x ↦ (norm_fourierScaleFeature ha hκ x).le)
  have hμR : Integrable R.representer μ := R.integrable_representer_of_norm_le
    fun x ↦ (norm_fourierScalePowerRealization_representer ha hα hκ x).le
  have hνR : Integrable R.representer ν := R.integrable_representer_of_norm_le
    fun x ↦ (norm_fourierScalePowerRealization_representer ha hα hκ x).le
  have hfun : R.representer = fun x ↦ e.toLinearIsometry.toContinuousLinearMap
      (fourierScaleFeature ha hκ x) :=
    funext fun x ↦ (fourierPowerSpaceEquiv_fourierScaleFeature ha hα hκ x).symm
  rw [mmd_eq_norm_meanEmbedding_sub hμR hνR, mmd_eq_norm_meanEmbedding_sub hμ hν, hfun,
    meanEmbedding_def, meanEmbedding_def, meanEmbedding_def, meanEmbedding_def,
    e.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hμ,
    e.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hν, ← map_sub]
  exact e.norm_map _

/-- Automatic compatibility of `fourierScalePowerRealization` with `centeredFeature` for
$\alpha \in (0, 1]$ by continuity and full support of normalized Lebesgue measure `volume`. -/
theorem isCompatiblePowerRealization_fourierScalePowerRealization
    (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) :
    IsCompatiblePowerRealization (fourierScalePowerRealization ha hα0.le hκ) hα0 hα1 :=
  have : (volume : Measure (UnitAddTorus ι)).IsOpenPosMeasure :=
    isOpenPosMeasure_volume_unitAddTorus ι
  IsCompatiblePowerRealization.of_continuous_isOpenPosMeasure _ hα0 hα1
    (continuous_torusFourierFeature ha)
    (continuous_fourierScalePowerRealization_evalFun ha hα0.le hκ)

/-- Norm identity $\|f\|_{\mathcal{E}_\alpha}^2 = \mathrm{fourierScaleNormSq}\,a\,\alpha\,f$. -/
theorem fourierScaleNormSq_evalFun (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) :
    fourierScaleNormSq a α
        (fun x ↦ (((fourierScalePowerRealization ha hα hκ).evalFun f x : ℝ) : ℂ)) =
      ‖f‖ ^ 2 := by
  have hf_ae := (fourierScalePowerRealization ha hα hκ).coeFn_toCenteredL2_ae_eq f
  have hcoeff (m : ι → ℤ) :
      UnitAddTorus.mFourierCoeff
          (fun x ↦ (((fourierScalePowerRealization ha hα hκ).evalFun f x : ℝ) : ℂ)) m =
        mCoeff f.toCenteredL2.1 m := by
    rw [mCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (ae_eq_rfl.smul (hf_ae.symm.mono fun _ hx ↦ by dsimp only; rw [hx]))
  have hsub : HasSum (fun m : {m : ι → ℤ // m ≠ 0} ↦ ‖mCoeff f.preimage.1.1 m.1‖ ^ 2)
      (‖f‖ ^ 2) := by
    refine (Subtype.val_injective.hasSum_iff fun m hm ↦ ?_).mpr (hasSum_sq_mCoeff f.preimage.1.1)
    have hm0 : m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
    subst hm0; simp [mCoeff_zero_of_mem_centeredL2]
  rw [fourierScaleNormSq_def]
  refine (hsub.congr_fun fun m ↦ ?_).tsum_eq
  rw [hcoeff m.1, mCoeff_toCenteredL2 ha hα f m.1,
    ite_eq_right_iff.mpr fun h ↦ (m.2 h).elim, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (ha.pos m.2).le _), mul_pow, ← Real.rpow_natCast,
    Nat.cast_two, ← Real.rpow_mul (ha.pos m.2).le, div_mul_cancel₀ _ two_ne_zero,
    ← mul_assoc, ← Real.rpow_add (ha.pos m.2), neg_add_cancel, Real.rpow_zero, one_mul]

/-! #### General Fourier-shift multiplier operator on `CenteredPowerSpace` -/

section FourierShiftMultiplier

private lemma nsmul_ne_zero_of_ne_zero' {ι' : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {m : ι' → ℤ}
    (hm : m ≠ 0) : ℓ • m ≠ 0 := fun h0 ↦ hm <| funext fun i ↦
  (mul_eq_zero.mp (by simpa using congrFun h0 i)).resolve_left
    (Int.natCast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hℓ))

private lemma nsmul_inj' {ι' : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Function.Injective (fun m : ι' → ℤ ↦ ℓ • m) := fun _ _ h ↦ funext fun i ↦
  mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hℓ))
    (by simpa using congrFun h i)

private def shiftSeq (ha : IsSymmetricFourierWeight a) {α : ℝ} (ℓ : ℕ)
    (c : (ι → ℤ) → ℂ) (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (n : ι → ℤ) : ℂ :=
  if ∀ i : ι, (ℓ : ℤ) ∣ n i then
    let m : ι → ℤ := fun i ↦ n i / (ℓ : ℤ)
    if m = 0 then 0
    else c m * (((a m / a (ℓ • m)) ^ (α / 2) : ℝ) : ℂ) * mCoeff f.preimage.1.1 m
  else 0

private lemma shiftSeq_nsmul (ha : IsSymmetricFourierWeight a) {α : ℝ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (c : (ι → ℤ) → ℂ)
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (m : ι → ℤ) :
    shiftSeq ha ℓ c f (ℓ • m) =
      if m = 0 then 0
      else c m * (((a m / a (ℓ • m)) ^ (α / 2) : ℝ) : ℂ) * mCoeff f.preimage.1.1 m := by
  have hdvd : ∀ i : ι, (ℓ : ℤ) ∣ (ℓ • m) i := fun i ↦ ⟨m i, by simp⟩
  have hdiv : (fun i : ι ↦ (ℓ • m) i / (ℓ : ℤ)) = m := funext fun i ↦
    Int.mul_ediv_cancel_left (m i) (Int.natCast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hℓ))
  simp only [shiftSeq, hdvd, implies_true, ↓reduceIte, hdiv]

private lemma shiftSeq_notMem (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (ℓ : ℕ) (c : (ι → ℤ) → ℂ) (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α)
    {n : ι → ℤ} (hn : n ∉ Set.range (fun m : ι → ℤ ↦ ℓ • m)) :
    shiftSeq ha ℓ c f n = 0 := by
  rw [shiftSeq, ite_eq_right_iff.mpr]
  intro hdvd; exact (hn ⟨fun i ↦ n i / (ℓ : ℤ), funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)⟩).elim

private lemma shiftSeq_symm (ha : IsSymmetricFourierWeight a) {α : ℝ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (n : ι → ℤ) :
    shiftSeq ha ℓ c f (-n) = conj (shiftSeq ha ℓ c f n) := by
  by_cases hn : ∃ m : ι → ℤ, ℓ • m = n
  · obtain ⟨m, rfl⟩ := hn
    rw [← smul_neg ℓ m, shiftSeq_nsmul ha hℓ, shiftSeq_nsmul ha hℓ]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, neg_eq_zero, ↓reduceIte, hc_sym m, ha.neg_eq m, smul_neg,
        ha.neg_eq (ℓ • m), mCoeff, mFourierCoeff_ofReal_neg, map_mul, Complex.conj_ofReal]
  · have hnot : -n ∉ Set.range (fun m : ι → ℤ ↦ ℓ • m) := by
      rintro ⟨m, hm⟩; dsimp only at hm; exact hn ⟨-m, by rw [smul_neg, hm, neg_neg]⟩
    rw [shiftSeq_notMem ha ℓ c f hnot, shiftSeq_notMem ha ℓ c f hn, map_zero]

private lemma shiftSeq_memℓp (ha : IsSymmetricFourierWeight a) {α : ℝ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ}
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) :
    Memℓp (shiftSeq ha ℓ c f) 2 ∧
      (∑' n : ι → ℤ, ‖shiftSeq ha ℓ c f n‖ ^ 2) ≤
        (⨆ m : {m : ι → ℤ // m ≠ 0}, ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)) ^ 2 *
          ‖f‖ ^ 2 := by
  let R : ℝ := ⨆ m : {m : ι → ℤ // m ≠ 0}, ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)
  have hf_sum : Summable (fun m : ι → ℤ ↦ ‖mCoeff f.preimage.1.1 m‖ ^ 2) :=
    (hasSum_sq_mCoeff f.preimage.1.1).summable
  have hbd (m : ι → ℤ) :
      ‖shiftSeq ha ℓ c f (ℓ • m)‖ ^ 2 ≤ R ^ 2 * ‖mCoeff f.preimage.1.1 m‖ ^ 2 := by
    rw [shiftSeq_nsmul ha hℓ]
    by_cases hm : m = 0
    · subst hm; simp [mul_nonneg (sq_nonneg R) (sq_nonneg _)]
    · simp only [hm, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg
        (div_pos (ha.pos hm) (ha.pos (nsmul_ne_zero_of_ne_zero' hℓ hm))).le _), mul_pow]
      rw [← mul_pow (‖c m‖)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (div_pos (ha.pos hm) (ha.pos (nsmul_ne_zero_of_ne_zero' hℓ hm))).le _))
        (le_ciSup hbdd ⟨m, hm⟩) 2) (sq_nonneg _)
  have hsum_m := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbd (hf_sum.mul_left _)
  have hsum_n : Summable (fun n : ι → ℤ ↦ ‖shiftSeq ha ℓ c f n‖ ^ 2) :=
    ((nsmul_inj' hℓ).summable_iff fun n hn ↦ by
      rw [shiftSeq_notMem ha ℓ c f hn, norm_zero, sq_eq_zero_iff]).1 hsum_m
  refine ⟨(memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum_n), ?_⟩
  calc ∑' n : ι → ℤ, ‖shiftSeq ha ℓ c f n‖ ^ 2
      = ∑' m : ι → ℤ, ‖shiftSeq ha ℓ c f (ℓ • m)‖ ^ 2 :=
        ((nsmul_inj' hℓ).tsum_eq fun n hn ↦ by
          by_contra hmem; apply hn; simp [shiftSeq_notMem ha ℓ c f hmem]).symm
    _ ≤ ∑' m : ι → ℤ, R ^ 2 * ‖mCoeff f.preimage.1.1 m‖ ^ 2 :=
        hsum_m.tsum_le_tsum hbd (hf_sum.mul_left _)
    _ = R ^ 2 * ‖f‖ ^ 2 := by rw [tsum_mul_left, (hasSum_sq_mCoeff f.preimage.1.1).tsum_eq]; rfl

private def shiftPreimageOp (ha : IsSymmetricFourierWeight a) {α : ℝ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) :
    CenteredPowerSpace (memLp_torusFourierFeature ha) α :=
  ⟨⟨centeredL2OfFourierCoeff (shiftSeq_symm ha hℓ hc_sym f)
    (by simpa using shiftSeq_nsmul ha hℓ c f 0) (shiftSeq_memℓp ha hℓ hbdd f).1,
    (centeredEffectiveSubspace_torusFourierFeature ha) ▸ Submodule.mem_top⟩⟩

private lemma mCoeff_shiftPreimageOp (ha : IsSymmetricFourierWeight a) {α : ℝ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (n : ι → ℤ) :
    mCoeff (shiftPreimageOp ha hℓ hc_sym hbdd f).preimage.1.1 n = shiftSeq ha ℓ c f n :=
  mCoeff_lpOfFourierCoeff (shiftSeq_symm ha hℓ hc_sym f) _ n

private lemma norm_shiftPreimageOp_le (ha : IsSymmetricFourierWeight a) {α : ℝ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) :
    ‖shiftPreimageOp ha hℓ hc_sym hbdd f‖ ≤
      (⨆ m : {m : ι → ℤ // m ≠ 0}, ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)) * ‖f‖ := by
  have hR0 : 0 ≤ ⨆ m : {m : ι → ℤ // m ≠ 0}, ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2) :=
    Real.iSup_nonneg fun m ↦ mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (div_pos (ha.pos m.2) (ha.pos (nsmul_ne_zero_of_ne_zero' hℓ m.2))).le _)
  refine le_of_sq_le_sq ?_ (mul_nonneg hR0 (norm_nonneg f))
  have hsum := hasSum_sq_mCoeff (shiftPreimageOp ha hℓ hc_sym hbdd f).preimage.1.1
  have hsq : ‖shiftPreimageOp ha hℓ hc_sym hbdd f‖ ^ 2 =
      ∑' n : ι → ℤ, ‖shiftSeq ha ℓ c f n‖ ^ 2 :=
    (hsum.congr_fun fun n ↦ by rw [mCoeff_shiftPreimageOp]).tsum_eq.symm
  rw [hsq, mul_pow]
  exact (shiftSeq_memℓp ha hℓ hbdd f).2

/-- Bounded Fourier-shift multiplier operator on `CenteredPowerSpace` sending mode $m \mapsto
c_m (a_m / a_{\ell m})^{\alpha/2} e_{\ell m}$. -/
def fourierShiftMultiplierOp (ha : IsSymmetricFourierWeight a) (α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    CenteredPowerSpace (memLp_torusFourierFeature ha) α →L[ℝ]
      CenteredPowerSpace (memLp_torusFourierFeature ha) α :=
  LinearMap.mkContinuous
    { toFun := shiftPreimageOp ha hℓ hc_sym hbdd
      map_add' := fun f g ↦ CenteredPowerSpace.ext <| Subtype.ext <| Subtype.ext <|
        lp_ext_of_mCoeff_eq fun n ↦ by
          change mCoeff (shiftPreimageOp ha hℓ hc_sym hbdd (f + g)).preimage.1.1 n =
            mCoeff ((shiftPreimageOp ha hℓ hc_sym hbdd f).preimage.1.1 +
              (shiftPreimageOp ha hℓ hc_sym hbdd g).preimage.1.1) n
          rw [mCoeff_shiftPreimageOp, mCoeff_add, mCoeff_shiftPreimageOp, mCoeff_shiftPreimageOp]
          by_cases hn : ∃ m : ι → ℤ, ℓ • m = n
          · obtain ⟨m, rfl⟩ := hn
            simp_rw [shiftSeq_nsmul ha hℓ, CenteredPowerSpace.preimage_add, Submodule.coe_add,
              mCoeff_add]
            by_cases hm : m = 0 <;> simp [hm]; ring
          · simp [shiftSeq_notMem ha ℓ c _ hn]
      map_smul' := fun r f ↦ CenteredPowerSpace.ext <| Subtype.ext <| Subtype.ext <|
        lp_ext_of_mCoeff_eq fun n ↦ by
          change mCoeff (shiftPreimageOp ha hℓ hc_sym hbdd (r • f)).preimage.1.1 n =
            mCoeff (r • (shiftPreimageOp ha hℓ hc_sym hbdd f).preimage.1.1) n
          rw [mCoeff_shiftPreimageOp, mCoeff_smul, mCoeff_shiftPreimageOp]
          by_cases hn : ∃ m : ι → ℤ, ℓ • m = n
          · obtain ⟨m, rfl⟩ := hn
            simp_rw [shiftSeq_nsmul ha hℓ, CenteredPowerSpace.preimage_smul, Submodule.coe_smul,
              mCoeff_smul]
            by_cases hm : m = 0 <;> simp [hm]; ring
          · simp [shiftSeq_notMem ha ℓ c _ hn] }
    (⨆ m : {m : ι → ℤ // m ≠ 0}, ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2))
    (norm_shiftPreimageOp_le ha hℓ hc_sym hbdd)

theorem mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul (ha : IsSymmetricFourierWeight a)
    (α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun x ↦ (((fourierShiftMultiplierOp ha α hℓ hc_sym hbdd f).preimage.1.1 :
          UnitAddTorus ι → ℝ) x : ℂ)) (ℓ • m) =
      if m = 0 then 0
      else c m * (((a m / a (ℓ • m)) ^ (α / 2) : ℝ) : ℂ) *
        UnitAddTorus.mFourierCoeff (fun x ↦ ((f.preimage.1.1 : UnitAddTorus ι → ℝ) x : ℂ)) m :=
  (mCoeff_shiftPreimageOp ha hℓ hc_sym hbdd f (ℓ • m)).trans (shiftSeq_nsmul ha hℓ c f m)

private lemma mCoeff_fourierShiftMultiplierOp_preimage_notMem
    (ha : IsSymmetricFourierWeight a) (α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ}
    (hc_sym : ∀ m, c (-m) = conj (c m))
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α)
    {n : ι → ℤ} (hn : n ∉ Set.range (fun m : ι → ℤ ↦ ℓ • m)) :
    mCoeff (fourierShiftMultiplierOp ha α hℓ hc_sym hbdd f).preimage.1.1 n = 0 :=
  (mCoeff_shiftPreimageOp ha hℓ hc_sym hbdd f n).trans (shiftSeq_notMem ha ℓ c f hn)

theorem mFourierCoeff_fourierShiftMultiplierOp_toCenteredL2 (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ}
    (hc_sym : ∀ m, c (-m) = conj (c m))
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun x ↦ (((fourierShiftMultiplierOp ha α hℓ hc_sym hbdd f).toCenteredL2.1 :
          UnitAddTorus ι → ℝ) x : ℂ)) n =
      ∑' m : ι → ℤ, if ℓ • m = n then
        c m * UnitAddTorus.mFourierCoeff
          (fun x ↦ ((f.toCenteredL2.1 : UnitAddTorus ι → ℝ) x : ℂ)) m
      else 0 := by
  change mCoeff (fourierShiftMultiplierOp ha α hℓ hc_sym hbdd f).toCenteredL2.1 n =
    ∑' m : ι → ℤ, if ℓ • m = n then c m * mCoeff f.toCenteredL2.1 m else 0
  by_cases hn : ∃ m : ι → ℤ, ℓ • m = n
  · obtain ⟨m, rfl⟩ := hn
    have hsing : (∑' m' : ι → ℤ, if ℓ • m' = ℓ • m then
        c m' * mCoeff f.toCenteredL2.1 m' else 0) = c m * mCoeff f.toCenteredL2.1 m := by
      refine (tsum_eq_single m (L := SummationFilter.unconditional _) fun m' hm' ↦ ?_).trans
        (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
      exact ite_eq_right_iff.mpr fun h ↦ (hm' (nsmul_inj' hℓ h)).elim
    rw [hsing, mCoeff_toCenteredL2 ha hα, mCoeff,
      mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul ha α hℓ hc_sym hbdd, ← mCoeff,
      mCoeff_toCenteredL2 ha hα]
    by_cases hm : m = 0
    · subst hm; simp
    · have hlm : ℓ • m ≠ 0 := nsmul_ne_zero_of_ne_zero' hℓ hm
      simp only [hlm, hm, ↓reduceIte]
      have hpow : ((a (ℓ • m) ^ (α / 2) : ℝ) : ℂ) * (((a m / a (ℓ • m)) ^ (α / 2) : ℝ) : ℂ) =
          ((a m ^ (α / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.div_rpow (ha.pos hm).le (ha.pos hlm).le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos (ha.pos hlm) _).ne']
      linear_combination c m * mCoeff f.preimage.1.1 m * hpow
  · rw [mCoeff_toCenteredL2 ha hα,
      mCoeff_fourierShiftMultiplierOp_preimage_notMem ha α hℓ hc_sym hbdd f hn, mul_zero]
    have h0 : (∑' m : ι → ℤ, if ℓ • m = n then c m * mCoeff f.toCenteredL2.1 m else 0) = 0 :=
      (tsum_congr fun m ↦ ite_eq_right_iff.mpr fun h ↦ (hn ⟨m, h⟩).elim).trans tsum_zero
    rw [h0]; split_ifs <;> rfl

theorem norm_fourierShiftMultiplierOp (ha : IsSymmetricFourierWeight a) (α : ℝ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {c : (ι → ℤ) → ℂ} (hc_sym : ∀ m, c (-m) = conj (c m))
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    ‖fourierShiftMultiplierOp ha α hℓ hc_sym hbdd‖ =
      ⨆ m : {m : ι → ℤ // m ≠ 0}, ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2) := by
  let T := fourierShiftMultiplierOp ha α hℓ hc_sym hbdd
  have hR0 : 0 ≤ ⨆ m : {m : ι → ℤ // m ≠ 0}, ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2) :=
    Real.iSup_nonneg fun m ↦ mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (div_pos (ha.pos m.2) (ha.pos (nsmul_ne_zero_of_ne_zero' hℓ m.2))).le _)
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ hR0 _) ?_
  by_cases hι : IsEmpty ι
  · have : IsEmpty {m : ι → ℤ // m ≠ 0} :=
      ⟨fun m ↦ m.2 (funext fun i ↦ (IsEmpty.false i).elim)⟩
    rw [Real.iSup_of_isEmpty]; exact norm_nonneg _
  · rw [not_isEmpty_iff] at hι
    have : Nonempty {m : ι → ℤ // m ≠ 0} :=
      ⟨⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 hι.some)⟩⟩
    refine ciSup_le fun m ↦ ?_
    let lam : ℝ := ‖c m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)
    let g : CenteredPowerSpace (memLp_torusFourierFeature ha) α :=
      ⟨⟨realTrigModeCL2 false m.2,
        centeredEffectiveSubspace_torusFourierFeature ha ▸ Submodule.mem_top⟩⟩
    have hm_ne_neg : m.1 ≠ -m.1 := fun heq ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp m.2
      have heqi := congrFun heq i; simp only [Pi.neg_apply, Pi.zero_apply] at heqi hi; omega
    have hg_ne0 : g ≠ 0 := fun h0 ↦ by
      have hc0 := congrArg (fun u : CenteredPowerSpace (memLp_torusFourierFeature ha) α ↦
        mCoeff u.preimage.1.1 m.1) h0
      change mCoeff (realTrigModeCL2 false m.2).1 m.1 = mCoeff (0 : Lp ℝ 2 volume) m.1 at hc0
      rw [mCoeff_realTrigModeCL2 false m.2 m.1, mCoeff_zero] at hc0
      simp [hm_ne_neg] at hc0
    have hTg_norm : ‖T g‖ = lam * ‖g‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
        (div_pos (ha.pos m.2) (ha.pos (nsmul_ne_zero_of_ne_zero' hℓ m.2))).le _))
        (norm_nonneg _))).mp ?_
      rw [mul_pow]
      have hg_sq := hasSum_sq_mCoeff g.preimage.1.1
      have hTg_sq := hasSum_sq_mCoeff (T g).preimage.1.1
      have hTg_nsmul : HasSum (fun k : ι → ℤ ↦ ‖mCoeff (T g).preimage.1.1 (ℓ • k)‖ ^ 2)
          (‖T g‖ ^ 2) :=
        ((nsmul_inj' hℓ).hasSum_iff fun n hn ↦ by
          rw [mCoeff_fourierShiftMultiplierOp_preimage_notMem ha α hℓ hc_sym hbdd g hn,
            norm_zero, sq_eq_zero_iff]).mpr hTg_sq
      have hterm (k : ι → ℤ) :
          ‖mCoeff (T g).preimage.1.1 (ℓ • k)‖ ^ 2 = lam ^ 2 * ‖mCoeff g.preimage.1.1 k‖ ^ 2 := by
        rw [mCoeff, mFourierCoeff_fourierShiftMultiplierOp_preimage_nsmul, ← mCoeff]
        by_cases hk : k = 0
        · subst hk; change _ = lam ^ 2 * ‖mCoeff (realTrigModeCL2 false m.2).1 0‖ ^ 2
          rw [mCoeff_realTrigModeCL2 false m.2 0]; simp [eq_comm, m.2, neg_eq_zero]
        · simp only [hk, ↓reduceIte]
          change _ = lam ^ 2 * ‖mCoeff (realTrigModeCL2 false m.2).1 k‖ ^ 2
          rw [mCoeff_realTrigModeCL2 false m.2 k]
          by_cases hkm : k = m.1
          · subst hkm; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
              (Real.rpow_nonneg (div_pos (ha.pos m.2)
                (ha.pos (nsmul_ne_zero_of_ne_zero' hℓ m.2))).le _), mul_pow]
          · by_cases hkneg : k = -m.1
            · subst hkneg; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
                (Real.rpow_nonneg (div_pos (ha.pos (neg_ne_zero.mpr m.2))
                  (ha.pos (nsmul_ne_zero_of_ne_zero' hℓ (neg_ne_zero.mpr m.2)))).le _),
                hc_sym m.1, RCLike.norm_conj, ha.neg_eq m.1, smul_neg, ha.neg_eq (ℓ • m.1),
                mul_pow]
            · simp [hkm, hkneg]
      exact (hTg_nsmul.congr_fun fun k ↦ (hterm k).symm).unique (hg_sq.mul_left (lam ^ 2))
    have hle := T.le_opNorm g
    rw [hTg_norm] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hg_ne0)

/-- Power-space Markov operator $P_\alpha : \mathcal{E}_\alpha \toL[\mathbb{R}] \mathcal{E}_\alpha$
implementing `torusLinearNoiseKernel ℓ ω hυ`. -/
def fourierPowerMarkovOp (ha : IsSymmetricFourierWeight a) {α : ℝ} (_hα : 0 ≤ α) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (_hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    CenteredPowerSpace (memLp_torusFourierFeature ha) α →L[ℝ]
      CenteredPowerSpace (memLp_torusFourierFeature ha) α :=
  fourierShiftMultiplierOp ha α hℓ (c := fun m ↦
      UnitAddTorus.mFourier m ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m))
    (fun m ↦ by simp [mFourierCoeff_ofReal_neg, UnitAddTorus.mFourier_neg])
    (by
      convert hbdd using 2; ext m
      rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, mFourierCoeff_ofReal_neg,
        RCLike.norm_conj])

theorem norm_fourierPowerMarkovOp (ha : IsSymmetricFourierWeight a) {α : ℝ} (_hα : 0 ≤ α) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2))) :
    ‖fourierPowerMarkovOp ha _hα hℓ ω hυ hbdd‖ = fourierScaleContraction a α ℓ υ := by
  rw [fourierPowerMarkovOp, norm_fourierShiftMultiplierOp, fourierScaleContraction_def]
  congr 1; ext m; simp [UnitAddTorus.norm_mFourier_apply, mFourierCoeff_ofReal_neg]

private lemma continuous_integral_torusLinearNoiseKernel {ℓ : ℕ} (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) {g : UnitAddTorus ι → ℝ}
    (hg : Continuous g) :
    Continuous fun y ↦ ∫ z, g z ∂(torusLinearNoiseKernel ℓ ω hυ y) := by
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hm_drift : Measurable (fun z : UnitAddTorus ι ↦ ℓ • z + ω) :=
    ((continuous_nsmul ℓ).add continuous_const).measurable
  have hP_int (y : UnitAddTorus ι) :
      ∫ z, g z ∂(torusLinearNoiseKernel ℓ ω hυ y) =
        ∫ u, g (ℓ • y + ω + u) ∂(torusNoiseMeasure υ) := by
    rw [torusLinearNoiseKernel_def, driftNoiseKernel_apply hm_drift,
      integral_map (measurable_const_add _).aemeasurable hg.aestronglyMeasurable]
  simp_rw [hP_int]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact continuous_of_dominated (bound := fun _ ↦ C)
    (fun y ↦ (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ hC _ (Set.mem_univ _)) (integrable_const C)
    (.of_forall fun u ↦ hg.comp (((continuous_nsmul ℓ).add continuous_const).add continuous_const))

/-- Fourier-coordinate action of `centeredMarkovL2Op (torusLinearNoiseKernel ℓ ω hυ)`. -/
theorem mFourierCoeff_centeredMarkovL2Op_torusLinearNoiseKernel {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (g : centeredL2 (volume : Measure (UnitAddTorus ι))) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦
        (((centeredMarkovL2Op (torusLinearNoiseKernel ℓ ω hυ)
          (invariant_torusLinearNoiseKernel hℓ ω hυ) g).1 :
          UnitAddTorus ι → ℝ) x : ℂ)) n =
      ∑' m : ι → ℤ, if ℓ • m = n then
        UnitAddTorus.mFourier m ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m) *
          UnitAddTorus.mFourierCoeff (fun x ↦ ((g.1 : UnitAddTorus ι → ℝ) x : ℂ)) m
      else 0 := by
  let P := torusLinearNoiseKernel ℓ ω hυ
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  let hinv := invariant_torusLinearNoiseKernel hℓ ω hυ
  have hg_int_ae : ∀ᵐ y ∂volume, Integrable (g.1 : UnitAddTorus ι → ℝ) (P y) := by
    have hfm := (Lp.stronglyMeasurable g.1).measurable.eNorm
    have hl : (∫⁻ y, ∫⁻ z, ‖(g.1 : UnitAddTorus ι → ℝ) z‖ₑ ∂(P y) ∂volume) ≠ ⊤ := by
      rw [← Measure.lintegral_bind P.aemeasurable hfm.aemeasurable, hinv.def]
      exact ((Lp.memLp g.1).integrable one_le_two).2.ne
    filter_upwards [ae_lt_top (hfm.comp measurable_snd).lintegral_kernel_prod_right' hl] with y hy
    exact ⟨(Lp.stronglyMeasurable g.1).aestronglyMeasurable, hy⟩
  have hPg_ae : (fun y ↦ (((centeredMarkovL2Op P hinv g).1 : UnitAddTorus ι → ℝ) y : ℂ)) =ᵐ[
        volume] markovBochnerFun P (lpRealToComplex g.1 : UnitAddTorus ι → ℂ) := by
    have hcomp : (fun z ↦ ((g.1 : UnitAddTorus ι → ℝ) z : ℂ)) =ᵐ[P ∘ₘ volume]
        (lpRealToComplex g.1 : UnitAddTorus ι → ℂ) := by
      rw [hinv.def]; exact (coeFn_lpRealToComplex g.1).symm
    filter_upwards [coeFn_markovL2Op P hinv g.1, hg_int_ae,
      Measure.ae_ae_of_ae_comp hcomp] with y hy1 hy2 hy3
    change (((markovL2Op P hinv g.1 : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) y : ℂ) = _
    rw [hy1, markovBochnerFun_apply, markovBochnerFun_apply]
    change Complex.ofRealCLM (∫ z, (g.1 : UnitAddTorus ι → ℝ) z ∂(P y)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hy2]
    exact integral_congr_ae (hy3.mono fun z hz ↦ by simpa using hz)
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    integral_congr_ae (ae_eq_rfl.smul hPg_ae),
    ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    mFourierCoeff_markovBochnerFun hℓ ω hυ (lpRealToComplex g.1) n]
  exact tsum_congr fun m ↦ by
    split_ifs <;> simp [mFourierCoeff_lpRealToComplex, mCoeff, mul_assoc]

theorem evalFun_fourierPowerMarkovOp (ha : IsSymmetricFourierWeight a) {α : ℝ} (hα : 0 ≤ α)
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (f : CenteredPowerSpace (memLp_torusFourierFeature ha) α) (x : UnitAddTorus ι) :
    (fourierScalePowerRealization ha hα hκ).evalFun (fourierPowerMarkovOp ha hα hℓ ω hυ hbdd f) x =
      ∫ y, (fourierScalePowerRealization ha hα hκ).evalFun f y ∂
        (torusLinearNoiseKernel ℓ ω hυ x) := by
  let R := fourierScalePowerRealization ha hα hκ
  let P := torusLinearNoiseKernel ℓ ω hυ
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hinv := invariant_torusLinearNoiseKernel hℓ ω hυ
  have hc_Pg : Continuous fun y ↦ ∫ z, R.evalFun f z ∂(P y) :=
    continuous_integral_torusLinearNoiseKernel ω hυ
      (continuous_fourierScalePowerRealization_evalFun ha hα hκ f)
  let Pg : C(UnitAddTorus ι, ℝ) := ⟨fun y ↦ ∫ z, R.evalFun f z ∂(P y), hc_Pg⟩
  let PgLp : Lp ℝ 2 (volume : Measure (UnitAddTorus ι)) := ContinuousMap.toLp 2 volume ℝ Pg
  have hPg_eq_c : PgLp = (centeredMarkovL2Op P hinv f.toCenteredL2).1 := by
    apply Lp.ext
    refine (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ) Pg).trans ?_
    refine EventuallyEq.trans ?_ (coeFn_markovL2Op P hinv f.toCenteredL2.1).symm
    have hcomp : R.evalFun f =ᵐ[P ∘ₘ volume] (f.toCenteredL2.1 : UnitAddTorus ι → ℝ) := by
      rw [hinv.def]; exact (R.coeFn_toCenteredL2_ae_eq f).symm
    filter_upwards [Measure.ae_ae_of_ae_comp hcomp] with y hy
    exact integral_congr_ae hy
  have htoL2 : (fourierPowerMarkovOp ha hα hℓ ω hυ hbdd f).toCenteredL2.1 = PgLp := by
    apply lp_ext_of_mCoeff_eq; intro n
    rw [hPg_eq_c, mCoeff, mCoeff,
      mFourierCoeff_centeredMarkovL2Op_torusLinearNoiseKernel hℓ ω hυ f.toCenteredL2 n,
      fourierPowerMarkovOp, mFourierCoeff_fourierShiftMultiplierOp_toCenteredL2 ha hα hℓ]
  have hae : R.evalFun (fourierPowerMarkovOp ha hα hℓ ω hυ hbdd f) =ᵐ[volume] Pg :=
    (R.coeFn_toCenteredL2_ae_eq _).symm.trans
      (htoL2 ▸ ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ) Pg)
  have : (volume : Measure (UnitAddTorus ι)).IsOpenPosMeasure :=
    isOpenPosMeasure_volume_unitAddTorus ι
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (continuous_fourierScalePowerRealization_evalFun ha hα hκ _) hc_Pg).mp hae) x

/-- **Lemma B.1 (`lem:fourier-contraction`) on `CenteredPowerSpace`**: when $R_\alpha < 1$,
`torusLinearNoiseKernel ℓ ω hυ` satisfies `IsHilbertScaleContracted` with $\rho_\alpha = R_\alpha$
and $\kappa_\alpha = \mathrm{fourierScaleConst}\,a\,\alpha$. -/
theorem isHilbertScaleContracted_torusLinearNoiseKernel (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hα : 0 ≤ α) (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (hR : fourierScaleContraction a α ℓ υ < 1) :
    IsHilbertScaleContracted (torusLinearNoiseKernel ℓ ω hυ) volume
      (memLp_torusFourierFeature ha) α (fourierScalePowerRealization ha hα hκ)
      (fourierScaleContraction a α ℓ υ) (fourierScaleConst a α) := by
  have hR0 : 0 ≤ fourierScaleContraction a α ℓ υ := by
    rw [fourierScaleContraction_def]
    exact Real.iSup_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
      (div_pos (ha.pos m.2) (ha.pos (nsmul_ne_zero_of_ne_zero' hℓ m.2))).le _)
  exact ⟨hα, hR0, hR, fourierScaleConst_nonneg a α,
    fun x ↦ (norm_fourierScalePowerRealization_representer ha hα hκ x).le,
    fourierPowerMarkovOp ha hα hℓ ω hυ hbdd,
    (norm_fourierPowerMarkovOp ha hα hℓ ω hυ hbdd).le,
    evalFun_fourierPowerMarkovOp ha hα hκ hℓ ω hυ hbdd⟩

/-- Uniform $n$-step $\mathrm{MMD}_\alpha$ contraction on `CenteredPowerSpace`:
$\mathrm{MMD}_\alpha(\mu P^n, \pi) \le \kappa_\alpha R_\alpha^n$. -/
theorem mmd_fourierScalePowerRealization_pow_comp_le (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hα : 0 ≤ α) (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (hR : fourierScaleContraction a α ℓ υ < 1)
    (μ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure μ] (n : ℕ) :
    mmd (fourierScalePowerRealization ha hα hκ).representer
        (((torusLinearNoiseKernel ℓ ω hυ) ^ n : Kernel _ _) ∘ₘ μ) volume ≤
      fourierScaleConst a α * fourierScaleContraction a α ℓ υ ^ n :=
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  (isHilbertScaleContracted_torusLinearNoiseKernel ha hα hκ hℓ ω hυ hbdd hR).mmd_pow_comp_le
    (invariant_torusLinearNoiseKernel hℓ ω hυ) μ n

end FourierShiftMultiplier

end FourierPowerSpaceBridge

end Papers.arxiv_2610_13916
