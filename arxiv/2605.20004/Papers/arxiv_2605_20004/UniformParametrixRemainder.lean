module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.BorelWeakExpectation
public import Papers.arxiv_2605_20004.DisjointSupportSmoothing
public import Papers.arxiv_2605_20004.DivSchrodSymbolicAction

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Pseudodifferential.Symbol.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition
import TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

/-!
# Uniform Interior Left-Inverse Remainder Bounds for `divSchrodClassical`

Uniform-in-$(\gamma, q)$ $H^{-M} \to H^0$ remainder bounds for the quantized Borel-Ritt
parametrix `borelSepParamSymbol` applied to any bounded $L^2(\Omega)$ operator satisfying the
interior left-inverse PDE identity for $-\nabla\cdot(\gamma_{\mathrm{ext}}\nabla) +
q_{\mathrm{ext}}$ in Lean with standard axioms for Cătălin I. Cârstea, *"A note on several inverse
problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `homogeneousSharpTerm_divSchrod_eq_zero_of_three_le`: exact vanishing of
  `HomogeneousSymbol.sharpTerm k (P.term i) r` for `k ≥ 3`.
* `exists_uniform_divSchrod_leftInverse_remainder_bound`: deterministic uniform $H^{-M} \to H^0$
  remainder factorization and norm bound `‖T‖ * C_M` for all $(\gamma, q)$ satisfying `CNBoundsOn`.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: uniform remainder estimates for
  localized interior parametrices of $(-\Delta + q)_D^{-1}$ and $(-\nabla\cdot\gamma\nabla)_D^{-1}$.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set
open TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

/-! ### 1. Local Equivalence, Bounded-Frequency, and Sobolev Helpers -/

section Helpers

/-- Triangle inequality for `Symbol.seminorm` over a finite sum. -/
theorem seminorm_finset_sum_le {n : ℕ} {m : ℝ} (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) {ι : Type*} (s : Finset ι) (f : ι → Symbol n ℂ ℂ m) :
    Symbol.seminorm K α β (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Symbol.seminorm K α β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add (Symbol.seminorm K α β) _ _).trans (add_le_add_right ih _)

private lemma seminorm_list_sum_le_upr {n : ℕ} {m : ℝ} (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (l : List (Symbol n ℂ ℂ m)) :
    Symbol.seminorm K α β l.sum ≤ (l.map (Symbol.seminorm K α β)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (map_add_le_add (Symbol.seminorm K α β) a l.sum).trans (by linarith)

private lemma seminorm_eq_of_eqOn_open {n : ℕ} {m : ℝ} (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) {a b : Symbol n ℂ ℂ m} {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    (hKU : (K : Set (CoordinateSpace n)) ⊆ U)
    (heq : ∀ y ∈ U, ∀ ξ, a.coefficient (y, ξ) = b.coefficient (y, ξ)) :
    Symbol.seminorm K α β a = Symbol.seminorm K α β b := by
  have hle : ∀ (u v : Symbol n ℂ ℂ m),
      (∀ y ∈ U, ∀ ξ, u.coefficient (y, ξ) = v.coefficient (y, ξ)) →
      Symbol.seminorm K α β u ≤ Symbol.seminorm K α β v := fun u v huv ↦ by
    refine Symbol.seminorm_le_bound K α β u (apply_nonneg _ _) fun x hx ξ ↦ ?_
    have hev : u.coefficient =ᶠ[𝓝 (x, ξ)] v.coefficient := by
      filter_upwards [(hU.preimage continuous_fst).mem_nhds (hKU hx)] with p hp
      exact huv p.1 hp p.2
    rw [hev.mixedDeriv_eq]
    exact Symbol.le_seminorm K α β v hx ξ
  exact le_antisymm (hle a b heq) (hle b a fun y hy ξ ↦ (heq y hy ξ).symm)

private lemma seminorm_sharpTerm_congr_open {n : ℕ} {m₁ m₂ : ℝ} (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) {a₁ a₂ : Symbol n ℂ ℂ m₁} (b : Symbol n ℂ ℂ m₂) (k : ℕ)
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) (hKU : (K : Set (CoordinateSpace n)) ⊆ U)
    (heq : ∀ y ∈ U, ∀ ξ, a₁.coefficient (y, ξ) = a₂.coefficient (y, ξ)) :
    Symbol.seminorm K α β (a₁.sharpTerm b k) = Symbol.seminorm K α β (a₂.sharpTerm b k) := by
  refine seminorm_eq_of_eqOn_open K α β hU hKU fun y hy ξ ↦ ?_
  rw [Symbol.coefficient_sharpTerm, Symbol.coefficient_sharpTerm]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hev : a₁.coefficient =ᶠ[𝓝 (y, ξ)] a₂.coefficient := by
    filter_upwards [(hU.preimage continuous_fst).mem_nhds hy] with p hp
    exact heq p.1 hp p.2
  rw [hev.mixedDeriv_eq]

/-- `Symbol.seminorm K α []` bound for `Symbol.ofBoundedFrequencySupport (a - b)` of order `-M`
when `a` and `b` agree for `R ≤ ‖ξ‖`. -/
theorem seminorm_ofBoundedFrequencySupport_sub_le {n : ℕ} (M : ℕ)
    (K : Compacts (CoordinateSpace n)) (α : List (Fin n))
    (a : Symbol n ℂ ℂ 0) (b : Symbol n ℂ ℂ (-(M : ℝ)))
    {R : ℝ} (_hR : 0 ≤ R)
    (hagree : ∀ x ξ, R ≤ ‖ξ‖ → a.coefficient (x, ξ) = b.coefficient (x, ξ)) :
    Symbol.seminorm K α []
        (Symbol.ofBoundedFrequencySupport (m := -(M : ℝ)) (a.coefficient - b.coefficient)
          (a.contDiff_coefficient.sub b.contDiff_coefficient) R
          (fun x ξ hξ ↦ sub_eq_zero.2 (hagree x ξ hξ))) ≤
      (Symbol.seminorm K α [] a + Symbol.seminorm K α [] b) *
        (1 + R ^ 2) ^ ((M : ℝ) / 2) := by
  let r : Symbol n ℂ ℂ (-(M : ℝ)) :=
    Symbol.ofBoundedFrequencySupport (a.coefficient - b.coefficient)
      (a.contDiff_coefficient.sub b.contDiff_coefficient) R
      (fun x ξ hξ ↦ sub_eq_zero.2 (hagree x ξ hξ))
  have hC : 0 ≤ (Symbol.seminorm K α [] a + Symbol.seminorm K α [] b) *
      (1 + R ^ 2) ^ ((M : ℝ) / 2) := by positivity
  refine Symbol.seminorm_le_bound K α [] r hC fun x hx ξ ↦ ?_
  have hr_coeff : r.coefficient = a.coefficient - b.coefficient :=
    Symbol.coefficient_ofBoundedFrequencySupport _ _ R _
  rw [hr_coeff]
  rcases lt_or_ge R ‖ξ‖ with hξ | hξ
  · have hzero : a.coefficient - b.coefficient =ᶠ[𝓝 (x, ξ)] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hξ] with p hp
      simp [sub_eq_zero.2 (hagree p.1 p.2 hp.le)]
    rw [hzero.mixedDeriv_eq, TauCeti.mixedDeriv_zero, norm_zero]
    exact mul_nonneg hC (rpow_weight_pos ξ _).le
  · have hsub_eq : a.coefficient - b.coefficient = a.coefficient + -b.coefficient := rfl
    have hneg_cd : ContDiff ℝ ∞ (-b.coefficient) := b.contDiff_coefficient.neg
    rw [hsub_eq, TauCeti.mixedDeriv_add a.contDiff_coefficient hneg_cd,
      TauCeti.mixedDeriv_neg, ← sub_eq_add_neg]
    have ha_le : ‖TauCeti.mixedDeriv α [] a.coefficient x ξ‖ ≤ Symbol.seminorm K α [] a := by
      simpa using Symbol.le_seminorm K α [] a hx ξ
    have hb_le : ‖TauCeti.mixedDeriv α [] b.coefficient x ξ‖ ≤ Symbol.seminorm K α [] b := by
      have hb1 := Symbol.le_seminorm K α [] b hx ξ
      refine hb1.trans ?_
      have hM0 : -(M : ℝ) / 2 ≤ 0 := by
        rw [neg_div]
        exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg M) zero_le_two)
      have hw1 : (1 + ‖ξ‖ ^ 2) ^ ((-(M : ℝ) - (List.length ([] : List (Fin n)) : ℝ)) / 2) ≤
          1 := by
        simpa using Real.rpow_le_one_of_one_le_of_nonpos
          (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) hM0
      simpa using mul_le_mul_of_nonneg_left hw1 (apply_nonneg _ _)
    have hnorm : ‖TauCeti.mixedDeriv α [] a.coefficient x ξ -
          TauCeti.mixedDeriv α [] b.coefficient x ξ‖ ≤
        Symbol.seminorm K α [] a + Symbol.seminorm K α [] b :=
      (norm_sub_le _ _).trans (add_le_add ha_le hb_le)
    have hrpow_pos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
    have hexp : (M : ℝ) / 2 + (-(M : ℝ) - (List.length ([] : List (Fin n)) : ℝ)) / 2 = 0 := by
      simp; ring
    have hmul_w : (1 + ‖ξ‖ ^ 2) ^ ((M : ℝ) / 2) *
        (1 + ‖ξ‖ ^ 2) ^ ((-(M : ℝ) - (List.length ([] : List (Fin n)) : ℝ)) / 2) = 1 := by
      rw [← Real.rpow_add hrpow_pos, hexp, Real.rpow_zero]
    have hRpow : (1 : ℝ) ≤ (1 + R ^ 2) ^ ((M : ℝ) / 2) *
        (1 + ‖ξ‖ ^ 2) ^ ((-(M : ℝ) - (List.length ([] : List (Fin n)) : ℝ)) / 2) := by
      conv_lhs => rw [← hmul_w]
      refine mul_le_mul_of_nonneg_right ?_ (rpow_weight_pos ξ _).le
      refine Real.rpow_le_rpow hrpow_pos.le ?_ (by positivity)
      exact add_le_add le_rfl (sq_le_sq' (by linarith [norm_nonneg ξ]) hξ)
    calc ‖TauCeti.mixedDeriv α [] a.coefficient x ξ -
          TauCeti.mixedDeriv α [] b.coefficient x ξ‖
        ≤ (Symbol.seminorm K α [] a + Symbol.seminorm K α [] b) * 1 := by simpa using hnorm
      _ ≤ (Symbol.seminorm K α [] a + Symbol.seminorm K α [] b) *
            ((1 + R ^ 2) ^ ((M : ℝ) / 2) *
              (1 + ‖ξ‖ ^ 2) ^ ((-(M : ℝ) - (List.length ([] : List (Fin n)) : ℝ)) / 2)) :=
          mul_le_mul_of_nonneg_left hRpow (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      _ = _ := by ring

/-- Extensional equality of `H⁰` quantizations for two compactly spatially supported symbols with
equal coefficients. -/
theorem inclusion_quantizeSobolev_eq_of_coeff_eq {n : ℕ} {m₁ m₂ : ℝ}
    (hm₁ : (0 : ℝ) ≤ 0 - m₁) (hm₂ : (0 : ℝ) ≤ 0 - m₂)
    {a : Symbol n ℂ ℂ m₁} {b : Symbol n ℂ ℂ m₂}
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport)
    (h : a.coefficient = b.coefficient) :
    BesselPotentialSpace.inclusion hm₁ ∘L a.quantizeSobolev ha 0 =
      BesselPotentialSpace.inclusion hm₂ ∘L b.quantizeSobolev hb 0 := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, h]

/-- Evaluation of `(inclusion hm ∘L a.quantizeSobolev ha 0)` on a Schwartz function equals `w` when
`w` agrees pointwise with `quantizeSchwartzValue a.coefficient u`. -/
theorem inclusion_quantizeSobolev_toBesselPotentialSpaceCLM_zero {n : ℕ} {m : ℝ}
    (hm : (0 : ℝ) ≤ 0 - m) (a : Symbol n ℂ ℂ m) (ha : a.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, ℂ)) (w : 𝓢(CoordinateSpace n, ℂ))
    (hw : ∀ x, w x = quantizeSchwartzValue a.coefficient u x) :
    (BesselPotentialSpace.inclusion hm ∘L a.quantizeSobolev ha 0)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 w := by
  apply (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).injective
  simp only [BesselPotentialSpace.toLpₗᵢ_apply, ContinuousLinearMap.comp_apply]
  rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  set z := BesselPotentialSpace.inclusion hm
    (a.quantizeSobolev ha 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
  have hz_distr : (z.toLp : 𝓢'(CoordinateSpace n, ℂ)) =
      ((w.toLp 2 volume : Lp ℂ 2 volume) : 𝓢'(CoordinateSpace n, ℂ)) := by
    ext φ
    have h := z.bessel_toDistr_eq_toLp
    rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] at h
    rw [← h, BesselPotentialSpace.toDistr_inclusion,
      Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae ((w.coeFn_toLp 2 volume).mono fun x hx ↦ by
      simp only [hx, hw x, smul_eq_mul])
  exact LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure (CoordinateSpace n))) (p := 2))
    (by simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using hz_distr)

/-- Positive separation distance between two disjoint compact sets in `CoordinateSpace n`. -/
theorem exists_dist_le_of_isCompact_disjoint {n : ℕ}
    {K₁ K₂ : Set (CoordinateSpace n)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ ‖x - y‖ := by
  by_cases h1 : K₁.Nonempty
  · by_cases h2 : K₂.Nonempty
    · let f : CoordinateSpace n × CoordinateSpace n → ℝ := fun p ↦ ‖p.1 - p.2‖
      have hf : ContinuousOn f (K₁ ×ˢ K₂) := (continuous_fst.sub continuous_snd).norm.continuousOn
      obtain ⟨p₀, hp₀, hmin⟩ := (hK₁.prod hK₂).exists_isMinOn (h1.prod h2) hf
      have hne : p₀.1 ≠ p₀.2 := fun h ↦ Set.disjoint_left.mp hdisj hp₀.1 (h ▸ hp₀.2)
      refine ⟨f p₀, norm_pos_iff.mpr (sub_ne_zero.mpr hne), fun x hx y hy ↦ ?_⟩
      exact isMinOn_iff.1 hmin (x, y) (Set.mk_mem_prod hx hy)
    · refine ⟨1, one_pos, fun _ _ y hy ↦ False.elim (h2 ⟨y, hy⟩)⟩
  · refine ⟨1, one_pos, fun x hx ↦ False.elim (h1 ⟨x, hx⟩)⟩

end Helpers

/-! ### 2. Separated Symbol Representation of `divSchrodClassical` -/

section DivSchrodSep

private def freqCoordCLM' {n : ℕ} (j : Fin n) : CoordinateSpace n →L[ℝ] (ℂ →L[ℂ] ℂ) where
  toFun ξ := (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ
  map_add' ξ₁ ξ₂ := by
    ext; simp only [inner_add_left, Complex.ofReal_add, mul_add, add_apply, smul_apply,
      id_apply, smul_eq_mul]; ring
  map_smul' c ξ := by
    ext; simp only [inner_smul_left, RingHom.id_apply, Complex.ofReal_mul, smul_apply,
      id_apply, Complex.real_smul, smul_eq_mul, conj_trivial]; ring
  cont := (continuous_const.mul (Complex.ofRealCLM.continuous.comp
    (continuous_id.inner continuous_const))).smul continuous_const

private def freqCoordSymbol' {n : ℕ} (j : Fin n) : Symbol n ℂ ℂ 1 :=
  Symbol.ofFrequency (freqCoordCLM' j) (freqCoordCLM' j).contDiff fun k ↦ by
    cases k with
    | zero =>
      refine ⟨‖freqCoordCLM' j‖, fun ξ ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero]
      simp only [Nat.cast_zero, sub_zero]
      have h1 : ‖(freqCoordCLM' j) ξ‖ ≤ ‖freqCoordCLM' j‖ * ‖ξ‖ := (freqCoordCLM' j).le_opNorm ξ
      have h2 : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        calc ‖ξ‖ = √(‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
          _ ≤ √(1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg (freqCoordCLM' j)))
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨‖freqCoordCLM' j‖, fun ξ ↦ ?_⟩
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        simp
      | succ k'' =>
        refine ⟨0, fun ξ ↦ ?_⟩
        have hf : fderiv ℝ (freqCoordCLM' j) = Function.const _ (freqCoordCLM' j) := by
          funext x; exact (freqCoordCLM' j).fderiv
        have hiter : iteratedFDeriv ℝ 2 (freqCoordCLM' j) = 0 := by
          funext x; apply ContinuousMultilinearMap.ext; intro m
          rw [iteratedFDeriv_two_apply, hf, fderiv_const]; simp
        have hstep : ∀ d : ℕ, iteratedFDeriv ℝ (d + 2) (freqCoordCLM' j) = 0 := by
          intro d; induction d with
          | zero => exact hiter
          | succ d ih =>
            funext x; apply ContinuousMultilinearMap.ext; intro m
            rw [iteratedFDeriv_succ_apply_left, ih]; simp
        simp [hstep k'']

private lemma coefficient_freqCoordSymbol' {n : ℕ} (j : Fin n) (x ξ : CoordinateSpace n) :
    (freqCoordSymbol' j).coefficient (x, ξ) =
      (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
  rw [freqCoordSymbol', Symbol.coefficient_ofFrequency]; rfl

private def freqNegICoordSymbol {n : ℕ} (j : Fin n) : Symbol n ℂ ℂ 1 :=
  -(freqCoordSymbol' j)

private lemma coefficient_freqNegICoordSymbol {n : ℕ} (j : Fin n) (x ξ : CoordinateSpace n) :
    (freqNegICoordSymbol j).coefficient (x, ξ) =
      (-Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
  rw [freqNegICoordSymbol, Symbol.coefficient_neg, Pi.neg_apply, coefficient_freqCoordSymbol',
    ← neg_smul]
  congr 1; ring

private def freqNormSqSymbol (n : ℕ) : Symbol n ℂ ℂ (1 + 1) :=
  -∑ j : Fin n, (freqCoordSymbol' j).comp (freqCoordSymbol' j)

private lemma sum_inner_eVec_sq_upr {n : ℕ} (ξ : CoordinateSpace n) :
    ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner ξ ξ
  simp only [EuclideanSpace.basisFun_apply] at h
  calc ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ ^ 2
      = ∑ j : Fin n, ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ *
          ⟪EuclideanSpace.single j (1 : ℝ), ξ⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (EuclideanSpace.single j 1) ξ, sq]
    _ = ⟪ξ, ξ⟫_ℝ := h
    _ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ

private lemma coefficient_freqNormSqSymbol {n : ℕ} (x ξ : CoordinateSpace n) :
    (freqNormSqSymbol n).coefficient (x, ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [freqNormSqSymbol, Symbol.coefficient_neg, Pi.neg_apply, Symbol.coefficient_sum,
    Finset.sum_apply]
  have hterm : ∀ j : Fin n,
      ((freqCoordSymbol' j).comp (freqCoordSymbol' j)).coefficient (x, ξ) =
        (-((⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2)) • ContinuousLinearMap.id ℂ ℂ := fun j ↦ by
    rw [Symbol.coefficient_comp, coefficient_freqCoordSymbol',
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
      smul_smul]
    congr 1
    calc Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ) * (Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ))
        = (Complex.I * Complex.I) * (⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2 := by ring
      _ = -((⟪ξ, eVec j⟫_ℝ : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
  simp_rw [hterm, ← Finset.sum_smul, ← neg_smul, ← Finset.sum_neg_distrib, neg_neg]
  congr 1
  rw [← sum_inner_eVec_sq_upr ξ, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_pow]

private def divSchrodSepSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)} (η_ext : 𝓓(Ω, ℝ))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) : Symbol n ℂ ℂ 2 :=
  Symbol.inclusion (by norm_num : (0 : ℝ) + (1 + 1) ≤ 2)
      ((Symbol.ofSpatialSchwartz ℂ
        (mulSmoothSchwartz ((CoeffExpr.gammaDeriv []).evalSOC γ q) η_ext)).comp
        (freqNormSqSymbol n)) +
    Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2)
      (∑ j : Fin n,
        (Symbol.ofSpatialSchwartz ℂ
          (mulSmoothSchwartz ((CoeffExpr.gammaDeriv [j]).evalSOC γ q) η_ext)).comp
          (freqNegICoordSymbol j)) +
    Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 2)
      (Symbol.ofSpatialSchwartz ℂ
        (mulSmoothSchwartz ((CoeffExpr.potDeriv []).evalSOC γ q) η_ext))

private lemma divSchrodSepSymbol_eqOn_interior {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η_ext : 𝓓(Ω, ℝ)) (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω)
    {y : CoordinateSpace n} (hy : y ∈ interior {z | η_ext z = 1}) (ξ : CoordinateSpace n) :
    (divSchrodSepSymbol η_ext γ q).coefficient (y, ξ) =
      ((divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
        (contDiff_smoothExtConductivity γ η_ext)
        (contDiff_smoothExtPotential q η_ext)).toSymbol).coefficient (y, ξ) := by
  have hy_ev : ∀ᶠ z in 𝓝 y, η_ext z = 1 :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hy) fun _ hz ↦ interior_subset hz
  have hy1 : η_ext y = 1 := hy_ev.self_of_nhds
  have hyΩ : y ∈ Ω := η_ext.tsupport_subset (subset_tsupport _ (by simp [hy1]))
  have hγ_ev : smoothExtConductivity γ η_ext =ᶠ[𝓝 y] γ.eval :=
    smoothExtConductivity_eventuallyEq γ hy_ev
  have hq_ev : smoothExtPotential q η_ext =ᶠ[𝓝 y] q.eval :=
    smoothExtPotential_eventuallyEq q hy_ev
  have hγ_eq : ((CoeffExpr.gammaDeriv []).evalSOC γ q).eval y =
      smoothExtConductivity γ η_ext y := by
    rw [CoeffExpr.evalSOC_eval_eq _ hyΩ hγ_ev hq_ev]
    simp
  have hγ'_eq : ∀ j : Fin n, ((CoeffExpr.gammaDeriv [j]).evalSOC γ q).eval y =
      lineDeriv ℝ (smoothExtConductivity γ η_ext) y (eVec j) := fun j ↦ by
    rw [CoeffExpr.evalSOC_eval_eq _ hyΩ hγ_ev hq_ev]
    simp only [CoeffExpr.evalExt_gammaDeriv]
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      ((contDiff_smoothExtConductivity γ η_ext).differentiable (by simp) y).lineDeriv_eq_fderiv]
  have hq_eq' : ((CoeffExpr.potDeriv []).evalSOC γ q).eval y =
      smoothExtPotential q η_ext y := by
    rw [CoeffExpr.evalSOC_eval_eq _ hyΩ hγ_ev hq_ev]
    simp
  rw [coefficient_toSymbol_divSchrodClassical, divSchrodDiffSymbol_apply]
  simp only [divSchrodSepSymbol, Symbol.coefficient_add, Symbol.coefficient_inclusion,
    Symbol.coefficient_sum, Symbol.coefficient_comp, Symbol.coefficient_ofSpatialSchwartz,
    Pi.add_apply, Finset.sum_apply, mulSmoothSchwartz_apply, hy1, mul_one,
    coefficient_freqNormSqSymbol, coefficient_freqNegICoordSymbol, hγ_eq, hγ'_eq, hq_eq',
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
    smul_smul]
  simp_rw [← Finset.sum_smul, ← add_smul]
  congr 1
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  have hs₁ : ∑ j : Fin n, (-Complex.I * (⟪ξ, eVec j⟫_ℝ : ℂ)) *
        ((lineDeriv ℝ (smoothExtConductivity γ η_ext) y (eVec j) : ℝ) : ℂ) =
      -(Complex.I * ∑ j : Fin n,
        ((lineDeriv ℝ (smoothExtConductivity γ η_ext) y (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul]; ring
  have hs₂ : Complex.I * ∑ j : Fin n,
        ((lineDeriv ℝ (smoothExtConductivity γ η_ext) y (eVec j) : ℝ) : ℂ) *
          (⟪ξ, eVec j⟫_ℝ : ℂ) =
      Complex.I * ∑ j : Fin n,
        ((lineDeriv ℝ (smoothExtConductivity γ η_ext) y (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) := by
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (Complex.ofReal_mul _ _).symm
  rw [hs₁, hs₂]
  ring

private lemma exists_seminorm_divSchrodSepSymbol_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (K : Compacts (CoordinateSpace n))
    (η_ext : 𝓓(Ω, ℝ)) (α β : List (Fin n)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
      CNBoundsOn hΩ γ q c₀ G Q →
      Symbol.seminorm K α β (divSchrodSepSymbol η_ext γ q) ≤ C := by
  let B := coeffBoundTable (n := n) c₀ G Q
  have hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_seminorm_sep_table_le K η_ext (freqNormSqSymbol n) α β
    (B (CoeffExpr.gammaDeriv [])) (hB (CoeffExpr.gammaDeriv []))
  choose C₁ hC₁0 hC₁ using fun j : Fin n ↦
    exists_seminorm_sep_table_le K η_ext (freqNegICoordSymbol j) α β
      (B (CoeffExpr.gammaDeriv [j])) (hB (CoeffExpr.gammaDeriv [j]))
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_seminorm_ofSpatialSchwartz_mulSmoothSchwartz_table_le K η_ext
    α β (B (CoeffExpr.potDeriv [])) (hB (CoeffExpr.potDeriv []))
  refine ⟨C₀ + (∑ j : Fin n, C₁ j) + C₂,
    add_nonneg (add_nonneg hC₀0 (Finset.sum_nonneg fun j _ ↦ hC₁0 j)) hC₂0,
    fun hCN ↦ ?_⟩
  have hsat := satisfiesBoundTable_evalSOC hΩ hCN
  rw [divSchrodSepSymbol]
  refine (map_add_le_add (Symbol.seminorm K α β) _ _).trans (add_le_add
    ((map_add_le_add (Symbol.seminorm K α β) _ _).trans (add_le_add
      ((Symbol.seminorm_inclusion_le _ K α β _).trans
        (hC₀ ((CoeffExpr.gammaDeriv []).evalSOC _ _) fun w _ _ hx ↦ hsat.bound _ w hx))
      ((Symbol.seminorm_inclusion_le _ K α β _).trans
        ((seminorm_finset_sum_le K α β Finset.univ _).trans
          (Finset.sum_le_sum fun j _ ↦
            hC₁ j ((CoeffExpr.gammaDeriv [j]).evalSOC _ _) fun w _ _ hx ↦
              hsat.bound _ w hx)))))
    ((Symbol.seminorm_inclusion_le _ K α β _).trans
      (hC₂ ((CoeffExpr.potDeriv []).evalSOC _ _) fun w _ _ hx ↦ hsat.bound _ w hx)))

/-- Uniform `Symbol.seminorm` bound on `sharpTerm` with `divSchrodClassical` on the left over
all `(γ, q)` satisfying `CNBoundsOn` when `K ⊆ interior {η_ext = 1}`. -/
theorem exists_seminorm_sharpTerm_divSchrod_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (K : Compacts (CoordinateSpace n))
    {η_ext : 𝓓(Ω, ℝ)} (hK_sub : (K : Set (CoordinateSpace n)) ⊆ interior {z | η_ext z = 1})
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (α β : List (Fin n)) (k : ℕ) (m : ℝ) :
    ∃ (t₂ : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        ∀ b : Symbol n ℂ ℂ m,
          Symbol.seminorm K α β
              ((divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
                (contDiff_smoothExtConductivity γ η_ext)
                (contDiff_smoothExtPotential q η_ext)).toSymbol.sharpTerm b k) ≤
            C * ∑ p ∈ t₂, Symbol.seminorm K p.1 p.2 b := by
  obtain ⟨t₁, t₂, C_st, hCst0, hst⟩ := exists_seminorm_sharpTerm_le (n := n) k 2 m K α β
  choose C_p hCp0 hCp using fun p : List (Fin n) × List (Fin n) ↦
    exists_seminorm_divSchrodSepSymbol_le hΩ K η_ext p.1 p.2 hc₀ hG hQ
  let S₁ := ∑ p ∈ t₁, C_p p
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun p _ ↦ hCp0 p
  refine ⟨t₂, C_st * S₁, mul_nonneg hCst0 hS₁0, ?_⟩
  intro γ q hCN b
  rw [seminorm_sharpTerm_congr_open K α β b k isOpen_interior hK_sub
    (fun y hy ξ ↦ (divSchrodSepSymbol_eqOn_interior η_ext γ q hy ξ).symm)]
  refine (hst (divSchrodSepSymbol η_ext γ q) b).trans ?_
  have hP : ∑ p ∈ t₁, Symbol.seminorm K p.1 p.2 (divSchrodSepSymbol η_ext γ q) ≤ S₁ :=
    Finset.sum_le_sum fun p _ ↦ hCp p hCN
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hCst0)
    (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)

end DivSchrodSep

/-! ### 3. High-Frequency Vanishing and Cancellation on `5 ≤ ‖ξ‖` -/

section HighFreqCancellation

private lemma coordinateDeriv_drop_three_eq_zero {n : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {f : CoordinateSpace n → A}
    (h3 : ∀ a b c : Fin n, TauCeti.coordinateDeriv [a, b, c] f = 0)
    (w : List (Fin n)) (hw : 3 ≤ w.length) :
    TauCeti.coordinateDeriv w f = 0 := by
  let k := w.length - 3
  have hk : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
  have hlen : (w.drop k).length = 3 := by simp [k]; omega
  obtain ⟨a, b, c, habc⟩ : ∃ a b c : Fin n, w.drop k = [a, b, c] := by
    match hd : w.drop k with
    | [a, b, c] => exact ⟨a, b, c, rfl⟩
    | [] => simp [hd] at hlen
    | [_] => simp [hd] at hlen
    | [_, _] => simp [hd] at hlen
    | _ :: _ :: _ :: _ :: _ => simp [hd] at hlen
  rw [hk, habc, TauCeti.coordinateDeriv_append, h3 a b c, TauCeti.coordinateDeriv_zero]

private lemma coordinateDeriv_three_quad_eq_zero {n : ℕ}
    (γ_val : ℝ) (a b c : Fin n) :
    TauCeti.coordinateDeriv [a, b, c]
      (fun η : CoordinateSpace n ↦ ((γ_val * ‖η‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
      0 := by
  let L : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    ContinuousLinearMap.smulRight Complex.ofRealCLM (ContinuousLinearMap.id ℂ ℂ)
  have hf : (fun η : CoordinateSpace n ↦ ((γ_val * ‖η‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
      L ∘ fun η ↦ γ_val * ‖η‖ ^ 2 := funext fun η ↦ by
    simp [L, ContinuousLinearMap.smulRight_apply]
  have hcd_sq : ∀ η : CoordinateSpace n,
      TauCeti.coordinateDeriv [c] (fun ζ ↦ γ_val * ‖ζ‖ ^ 2) η =
        2 * γ_val * ⟪η, eVec c⟫_ℝ := fun η ↦ by
    have h0 : HasFDerivAt (fun y : CoordinateSpace n ↦ ⟪y, y⟫_ℝ)
        ((fderivInnerCLM ℝ (η, η)).comp
          ((ContinuousLinearMap.id ℝ (CoordinateSpace n)).prod
            (ContinuousLinearMap.id ℝ (CoordinateSpace n)))) η :=
      (hasFDerivAt_id η).inner ℝ (hasFDerivAt_id η)
    have hnorm : HasFDerivAt (fun ζ : CoordinateSpace n ↦ ‖ζ‖ ^ 2) ((2 : ℝ) • innerSL ℝ η) η := by
      have hsq : (fun ζ : CoordinateSpace n ↦ ‖ζ‖ ^ 2) = fun ζ ↦ ⟪ζ, ζ⟫_ℝ :=
        funext fun ζ ↦ (real_inner_self_eq_norm_sq ζ).symm
      rw [hsq]; convert h0 using 1; ext v; simp [real_inner_comm v η, two_mul]
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, (hnorm.const_mul γ_val).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm]; ring
  have hcd1 : ContDiff ℝ (([c] : List (Fin n)).length)
      fun ζ : CoordinateSpace n ↦ γ_val * ‖ζ‖ ^ 2 :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have h1 : TauCeti.coordinateDeriv [c]
      (fun η : CoordinateSpace n ↦ ((γ_val * ‖η‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
      fun η ↦ L (2 * γ_val * ⟪η, eVec c⟫_ℝ) := by
    funext η
    rw [hf, L.coordinateDeriv_comp_left [c] hcd1 η, hcd_sq η]
  have hcd2 : ContDiff ℝ (([b] : List (Fin n)).length)
      fun ζ : CoordinateSpace n ↦ 2 * γ_val * ⟪ζ, eVec c⟫_ℝ :=
    contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
  have h2 : TauCeti.coordinateDeriv [b, c]
      (fun η : CoordinateSpace n ↦ ((γ_val * ‖η‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
      fun _ ↦ L (2 * γ_val * ⟪eVec b, eVec c⟫_ℝ) := by
    funext η
    change TauCeti.coordinateDeriv ([b] ++ [c]) _ η = _
    rw [TauCeti.coordinateDeriv_append, h1]
    change TauCeti.coordinateDeriv [b] (L ∘ fun ζ ↦ 2 * γ_val * ⟪ζ, eVec c⟫_ℝ) η = _
    rw [L.coordinateDeriv_comp_left [b] hcd2 η]
    have hi : HasFDerivAt (fun ζ : CoordinateSpace n ↦ 2 * γ_val * ⟪ζ, eVec c⟫_ℝ)
        ((2 * γ_val : ℝ) • innerSL ℝ (eVec c)) η := by
      simpa [real_inner_comm] using (innerSL ℝ (eVec c)).hasFDerivAt.const_mul (2 * γ_val)
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hi.fderiv]
    simp [innerSL_apply_apply, real_inner_comm]
  change TauCeti.coordinateDeriv ([a] ++ [b, c]) _ = 0
  rw [TauCeti.coordinateDeriv_append, h2, TauCeti.coordinateDeriv_const _ (by simp)]

private lemma coordinateDeriv_three_linear_eq_zero {n : ℕ}
    (v_val : Fin n → ℝ) (a b c : Fin n) :
    TauCeti.coordinateDeriv [a, b, c]
      (fun η : CoordinateSpace n ↦ (-Complex.I * ∑ l : Fin n,
        ((v_val l * ⟪η, eVec l⟫_ℝ : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ) = 0 := by
  let G : CoordinateSpace n →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun η ↦ (-Complex.I * ∑ l : Fin n,
          ((v_val l * ⟪η, eVec l⟫_ℝ : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ
        map_add' := fun η₁ η₂ ↦ by
          ext; simp only [inner_add_left, mul_add, Complex.ofReal_add, Finset.sum_add_distrib,
            add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
        map_smul' := fun r η ↦ by
          ext; simp only [inner_smul_left, mul_left_comm (v_val _), Complex.ofReal_mul,
            ← Finset.mul_sum, RingHom.id_apply, Complex.real_smul, smul_apply,
            ContinuousLinearMap.id_apply, smul_eq_mul, conj_trivial]; ring }
  have h1 : TauCeti.coordinateDeriv [c] G = fun _ ↦ G (eVec c) := by
    funext η
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, G.fderiv]
  change TauCeti.coordinateDeriv ([a, b] ++ [c]) G = 0
  rw [TauCeti.coordinateDeriv_append, h1, TauCeti.coordinateDeriv_const _ (by simp)]

/-- For `k ≥ 3`, every `HomogeneousSymbol.sharpTerm k ((divSchrodClassical γ_ext q_ext).term i) r`
vanishes identically because each homogeneous symbol component of `divSchrodClassical` is a
polynomial of degree at most `2` in `ξ`. -/
theorem homogeneousSharpTerm_divSchrod_eq_zero_of_three_le {n : ℕ}
    {γ_ext q_ext : CoordinateSpace n → ℝ} (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (i k : ℕ) (hk : 3 ≤ k) {m : ℝ}
    (r : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ m) :
    HomogeneousSymbol.sharpTerm k ((divSchrodClassical γ_ext q_ext hγ hq).term i) r = 0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_sharpTerm _ _ k hξ, HomogeneousSymbol.coefficient_zero,
    Pi.zero_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
  have hw : 3 ≤ (List.ofFn w).length := by simpa using hk
  have hzero : TauCeti.coordinateDeriv (List.ofFn w)
      (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term i).coefficient (x, η)) ξ = 0 := by
    match i with
    | 0 =>
      have hev : (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 0).coefficient (x, η)) =ᶠ[
          𝓝 ξ] fun η ↦ ((γ_ext x * ‖η‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
        filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
        rw [term_divSchrodClassical_zero, HomogeneousSymbol.coefficient_castDegree,
          coefficient_divSchrodPrincipal_of_ne_zero γ_ext hγ x hη]
      rw [(hev.coordinateDeriv (List.ofFn w)).self_of_nhds,
        coordinateDeriv_drop_three_eq_zero (fun a b c ↦
          coordinateDeriv_three_quad_eq_zero (γ_ext x) a b c) (List.ofFn w) hw,
        Pi.zero_apply]
    | 1 =>
      have hev : (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 1).coefficient (x, η)) =ᶠ[
          𝓝 ξ] fun η ↦ (-Complex.I * ∑ l : Fin n,
          ((lineDeriv ℝ γ_ext x (eVec l) * ⟪η, eVec l⟫_ℝ : ℝ) : ℂ)) •
            ContinuousLinearMap.id ℂ ℂ := by
        filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
        rw [term_divSchrodClassical_one, HomogeneousSymbol.coefficient_castDegree,
          coefficient_divSchrodOrder1_of_ne_zero γ_ext hγ x hη]
      rw [(hev.coordinateDeriv (List.ofFn w)).self_of_nhds,
        coordinateDeriv_drop_three_eq_zero (fun a b c ↦
          coordinateDeriv_three_linear_eq_zero (fun l ↦ lineDeriv ℝ γ_ext x (eVec l)) a b c)
          (List.ofFn w) hw,
        Pi.zero_apply]
    | 2 =>
      have hev : (fun η ↦ ((divSchrodClassical γ_ext q_ext hγ hq).term 2).coefficient (x, η)) =ᶠ[
          𝓝 ξ] fun _ ↦ ((q_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
        filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
        rw [term_divSchrodClassical_two, HomogeneousSymbol.coefficient_castDegree,
          coefficient_divSchrodOrder0_of_ne_zero q_ext hq x hη]
      rw [(hev.coordinateDeriv (List.ofFn w)).self_of_nhds,
        TauCeti.coordinateDeriv_const _ (by intro h; simp [h] at hw), Pi.zero_apply]
    | k' + 3 =>
      rw [term_divSchrodClassical_add_three]
      change TauCeti.coordinateDeriv (List.ofFn w) 0 ξ = 0
      rw [TauCeti.coordinateDeriv_zero, Pi.zero_apply]
  rw [hzero, ContinuousLinearMap.zero_comp]

/-- Separated localized `i`-th homogeneous operator symbol `pCutSymbol` of `divSchrodClassical`
cut off in frequency by `χ₀`. -/
def pCutSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (i : ℕ) : Symbol n ℂ ℂ (2 - i) :=
  Symbol.inclusion (by linarith : (0 : ℝ) + (2 - i) ≤ 2 - i)
    (((pTermList n i).map fun pf ↦
      (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz (f pf.1) η)).comp
        (pf.2.cutoffSymbol2 χ₀)).sum)

/-- Uniform `Symbol.seminorm` bound on `pCutSymbol f η χ₀ i` for all `f` satisfying table `B`. -/
theorem exists_seminorm_pCutSymbol_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (K : Compacts (CoordinateSpace n)) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (i : ℕ) (α β : List (Fin n))
    (B : CoeffExpr n → List (Fin n) → ℝ) (hB : ∀ e w, 0 ≤ B e w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : CoeffExpr n → SmoothOnClosure Ω, SatisfiesBoundTable Ω f B →
      Symbol.seminorm K α β (pCutSymbol f η χ₀ i) ≤ C := by
  choose Cp hCp0 hCp using fun pf : CoeffExpr n × PureFreqHomog n (2 - i) ↦
    exists_seminorm_sep_table_le K η (pf.2.cutoffSymbol2 χ₀) α β (B pf.1) (hB pf.1)
  refine ⟨((pTermList n i).map Cp).sum,
    List.sum_nonneg fun c hc ↦ by obtain ⟨pf, _, rfl⟩ := List.mem_map.1 hc; exact hCp0 pf,
    fun f hf ↦ ?_⟩
  rw [pCutSymbol]
  refine (Symbol.seminorm_inclusion_le _ K α β _).trans
    ((seminorm_list_sum_le_upr K α β _).trans ?_)
  rw [List.map_map]
  exact List.sum_le_sum fun pf _ ↦ hCp pf (f pf.1) fun w _ _ hx ↦ hf.bound pf.1 w hx

/-- Vanishing of `pCutSymbol f η χ₀ i` outside `tsupport η`. -/
theorem coefficient_pCutSymbol_eq_zero_of_notMem {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (f : CoeffExpr n → SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (i : ℕ)
    {x : CoordinateSpace n} (hx : x ∉ tsupport (η : CoordinateSpace n → ℝ))
    (ξ : CoordinateSpace n) :
    (pCutSymbol f η χ₀ i).coefficient (x, ξ) = 0 := by
  have hη : η x = 0 := image_eq_zero_of_notMem_tsupport hx
  rw [pCutSymbol, Symbol.coefficient_inclusion]
  induction pTermList n i with
  | nil => simp
  | cons pf l ih =>
    simp only [List.map_cons, List.sum_cons, Symbol.coefficient_add, Pi.add_apply,
      Symbol.coefficient_comp, Symbol.coefficient_ofSpatialSchwartz, mulSmoothSchwartz_apply,
      hη, mul_zero, Complex.ofReal_zero, zero_smul, ContinuousLinearMap.zero_comp, zero_add, ih]

private lemma pCutSymbol_eqOn {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
    {η η_ext : 𝓓(Ω, ℝ)} {χ₀ : FrequencyCutoff (CoordinateSpace n)} (i : ℕ)
    {y : CoordinateSpace n} (hy_η : y ∈ interior {z | η z = 1})
    (hy_ext : y ∈ interior {z | η_ext z = 1}) {ξ : CoordinateSpace n} (hξ : 4 < ‖ξ‖) :
    (pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).coefficient (y, ξ) =
      ((divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
        (contDiff_smoothExtConductivity γ η_ext)
        (contDiff_smoothExtPotential q η_ext)).term i).coefficient (y, ξ) := by
  have hy1 : η y = 1 := interior_subset hy_η
  have hyΩ : y ∈ Ω := η.tsupport_subset (subset_tsupport _ (by simp [hy1]))
  have hγ_ev : smoothExtConductivity γ η_ext =ᶠ[𝓝 y] γ.eval :=
    smoothExtConductivity_eventuallyEq γ
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds hy_ext) fun _ hz ↦ interior_subset hz)
  have hq_ev : smoothExtPotential q η_ext =ᶠ[𝓝 y] q.eval :=
    smoothExtPotential_eventuallyEq q
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds hy_ext) fun _ hz ↦ interior_subset hz)
  rw [term_divSchrodClassical_eq_sum_pTermList, pCutSymbol, Symbol.coefficient_inclusion]
  induction pTermList n i with
  | nil => simp
  | cons pf l ih =>
    simp only [List.map_cons, List.sum_cons, Symbol.coefficient_add, Pi.add_apply,
      Symbol.coefficient_comp, Symbol.coefficient_ofSpatialSchwartz, mulSmoothSchwartz_apply,
      hy1, mul_one, PureFreqHomog.coefficient_cutoffSymbol2_of_four_le χ₀ _ _ hξ.le,
      CoeffExpr.evalSOC_eval_eq _ hyΩ hγ_ev hq_ev, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp, ih]

private lemma sepParamSymbol_eqOn_rightInverseTerms {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
    {η η_ext : 𝓓(Ω, ℝ)} {χ₀ : FrequencyCutoff (CoordinateSpace n)}
    (hγ_ne : ∀ z, smoothExtConductivity γ η_ext z ≠ 0)
    (hp : (divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
      (contDiff_smoothExtConductivity γ η_ext)
      (contDiff_smoothExtPotential q η_ext)).principal.IsElliptic)
    (j : ℕ) {y : CoordinateSpace n} (hy_η : y ∈ interior {z | η z = 1})
    (hy_ext : y ∈ interior {z | η_ext z = 1}) {ξ : CoordinateSpace n} (hξ : 4 < ‖ξ‖) :
    (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j).coefficient (y, ξ) =
      ((divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
        (contDiff_smoothExtConductivity γ η_ext)
        (contDiff_smoothExtPotential q η_ext)).rightInverseTerms hp j).coefficient (y, ξ) := by
  have hy1 : η y = 1 := interior_subset hy_η
  have hyΩ : y ∈ Ω := η.tsupport_subset (subset_tsupport _ (by simp [hy1]))
  have hγ_ev : smoothExtConductivity γ η_ext =ᶠ[𝓝 y] γ.eval :=
    smoothExtConductivity_eventuallyEq γ
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds hy_ext) fun _ hz ↦ interior_subset hz)
  have hq_ev : smoothExtPotential q η_ext =ᶠ[𝓝 y] q.eval :=
    smoothExtPotential_eventuallyEq q
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds hy_ext) fun _ hz ↦ interior_subset hz)
  have h4 : 2 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
  have h4' : χ₀ ((2 : ℝ)⁻¹ • ξ) = 1 := by
    simpa [one_div] using χ₀.apply_eq_one_of_two_le_norm h4
  rw [coefficient_sepParamSymbol, one_div, h4', one_smul, coefficient_sepParamHomogTerm,
    rightInverseTerms_eq_sum_rightInvExpansion (contDiff_smoothExtConductivity γ η_ext) hγ_ne
      (contDiff_smoothExtPotential q η_ext) hp j y ξ]
  congr 1
  refine List.map_congr_left fun pr _ ↦ ?_
  simp only [mulSmoothSchwartz_apply, hy1, mul_one, CoeffExpr.evalSOC_eval_eq _ hyΩ hγ_ev hq_ev]

/-- On `interior {η = 1} ∩ interior {η_ext = 1}` and `4 < ‖ξ‖`, `P.toSymbol.sharpTerm r_j k`
agrees pointwise with the sum of `sharpTerm`s of `pCutSymbol i` for `i < 3`. -/
theorem sharpTerm_divSchrod_eq_sum_pCutSymbol {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
    {η η_ext : 𝓓(Ω, ℝ)} {χ₀ : FrequencyCutoff (CoordinateSpace n)}
    (j k : ℕ) {x : CoordinateSpace n} (hx_η : x ∈ interior {z | η z = 1})
    (hx_ext : x ∈ interior {z | η_ext z = 1}) {ξ : CoordinateSpace n} (hξ : 4 < ‖ξ‖) :
    ((divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
        (contDiff_smoothExtConductivity γ η_ext)
        (contDiff_smoothExtPotential q η_ext)).toSymbol.sharpTerm
        (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ) =
      ∑ i ∈ Finset.range 3,
        ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
          (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ) := by
  let P := divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
    (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
  let r_j := sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j
  have hP_ev : P.toSymbol.coefficient =ᶠ[𝓝 (x, ξ)]
      ∑ i ∈ Finset.range 3, (pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).coefficient := by
    have hopen : IsOpen ((interior {z | η z = 1} ∩ interior {z | η_ext z = 1}) ×ˢ
        {ζ : CoordinateSpace n | 4 < ‖ζ‖}) :=
      (isOpen_interior.inter isOpen_interior).prod (isOpen_lt continuous_const continuous_norm)
    filter_upwards [hopen.mem_nhds ⟨⟨hx_η, hx_ext⟩, hξ⟩] with ⟨y, ζ⟩ ⟨⟨hyη, hyext⟩, hζ⟩
    have hζ_val : 4 < ‖ζ‖ := hζ
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [Finset.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pCutSymbol_eqOn 0 hyη hyext hζ_val, pCutSymbol_eqOn 1 hyη hyext hζ_val,
      pCutSymbol_eqOn 2 hyη hyext hζ_val,
      term_divSchrodClassical_zero, term_divSchrodClassical_one, term_divSchrodClassical_two,
      HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_castDegree,
      HomogeneousSymbol.coefficient_castDegree,
      coefficient_divSchrodPrincipal_of_ne_zero _ _ y hζ_ne,
      coefficient_divSchrodOrder1_of_ne_zero _ _ y hζ_ne,
      coefficient_divSchrodOrder0_of_ne_zero _ _ y hζ_ne,
      coefficient_toSymbol_divSchrodClassical, divSchrodDiffSymbol_apply, ← add_smul, ← add_smul]
    congr 1
    simp only [Complex.ofReal_add]
    ring
  rw [Symbol.coefficient_sharpTerm, Finset.sum_congr rfl fun i _ ↦
    Symbol.coefficient_sharpTerm (pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i) r_j k x ξ,
    ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hderiv : TauCeti.mixedDeriv [] (List.ofFn w) P.toSymbol.coefficient x ξ =
      ∑ i ∈ Finset.range 3, TauCeti.mixedDeriv [] (List.ofFn w)
        (pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).coefficient x ξ := by
    rw [hP_ev.mixedDeriv_eq,
      TauCeti.mixedDeriv_sum (fun i _ ↦ (pCutSymbol _ η χ₀ i).contDiff_coefficient)]
  have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → ℂ →L[ℂ] ℂ) (g : ℂ →L[ℂ] ℂ),
      (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
    intro s f g; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ContinuousLinearMap.add_comp, ih]
  rw [hderiv, hsum_comp]

private lemma sharpTerm_pCutSymbol_eq_homogeneous {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
    {η η_ext : 𝓓(Ω, ℝ)} {χ₀ : FrequencyCutoff (CoordinateSpace n)}
    (hγ_ne : ∀ z, smoothExtConductivity γ η_ext z ≠ 0)
    (hp : (divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
      (contDiff_smoothExtConductivity γ η_ext)
      (contDiff_smoothExtPotential q η_ext)).principal.IsElliptic)
    (i j k : ℕ) {x : CoordinateSpace n} (hx_η : x ∈ interior {z | η z = 1})
    (hx_ext : x ∈ interior {z | η_ext z = 1}) {ξ : CoordinateSpace n} (hξ : 4 < ‖ξ‖) :
    ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
        (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ) =
      (HomogeneousSymbol.sharpTerm k
        ((divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
          (contDiff_smoothExtConductivity γ η_ext)
          (contDiff_smoothExtPotential q η_ext)).term i)
        ((divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
          (contDiff_smoothExtConductivity γ η_ext)
          (contDiff_smoothExtPotential q η_ext)).rightInverseTerms hp j)).coefficient (x, ξ) := by
  let P := divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
    (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hP_ev : (fun ζ ↦ (pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).coefficient (x, ζ)) =ᶠ[
      𝓝 ξ] fun ζ ↦ (P.term i).coefficient (x, ζ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with ζ hζ
    exact pCutSymbol_eqOn i hx_η hx_ext hζ
  have hR_ev : (fun y ↦ (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j).coefficient (y, ξ)) =ᶠ[
      𝓝 x] fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ) := by
    filter_upwards [(isOpen_interior.inter isOpen_interior).mem_nhds ⟨hx_η, hx_ext⟩] with
      y ⟨hyη, hyext⟩
    exact sepParamSymbol_eqOn_rightInverseTerms hγ_ne hp j hyη hyext hξ
  rw [Symbol.coefficient_sharpTerm, HomogeneousSymbol.coefficient_sharpTerm _ _ k hξ_ne]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [TauCeti.mixedDeriv_def, TauCeti.coordinateDeriv_nil]
  rw [(hP_ev.coordinateDeriv (List.ofFn w)).self_of_nhds,
    (hR_ev.coordinateDeriv (List.ofFn w)).self_of_nhds]

/-- Exact high-frequency cancellation of the truncated parametrix symbolic expansion on
`interior {η = 1} ∩ interior {η_ext = 1}` and `4 < ‖ξ‖`, yielding `ContinuousLinearMap.id ℂ ℂ`.
-/
theorem sum_sharpTerm_cancellation_on {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
    {η η_ext : 𝓓(Ω, ℝ)} {χ₀ : FrequencyCutoff (CoordinateSpace n)}
    (hγ_ne : ∀ z, smoothExtConductivity γ η_ext z ≠ 0)
    (hp : (divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
      (contDiff_smoothExtConductivity γ η_ext)
      (contDiff_smoothExtPotential q η_ext)).principal.IsElliptic)
    (M : ℕ) {x : CoordinateSpace n} (hx_η : x ∈ interior {z | η z = 1})
    (hx_ext : x ∈ interior {z | η_ext z = 1}) {ξ : CoordinateSpace n} (hξ : 4 < ‖ξ‖) :
    (∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), if j + k < M + 1 then
      ∑ i ∈ Finset.range 3,
        ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
          (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
      else 0) -
    (∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), if j + k < M + 1 then
      ∑ i ∈ Finset.range 3, if M + 1 ≤ i + j + k then
        ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
          (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
      else 0
      else 0) = ContinuousLinearMap.id ℂ ℂ := by
  let P := divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
    (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsub : (∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), if j + k < M + 1 then
        ∑ i ∈ Finset.range 3,
          ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
            (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
        else 0) -
      (∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), if j + k < M + 1 then
        ∑ i ∈ Finset.range 3, if M + 1 ≤ i + j + k then
          ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
            (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
        else 0
        else 0) =
      ∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if i + j ≤ m then
          (HomogeneousSymbol.sharpTerm (m - (i + j)) (P.term i)
            (P.rightInverseTerms hp j)).coefficient (x, ξ)
        else 0 := by
    have hsplit : ∀ k j i,
        ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
          (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ) -
        (if M + 1 ≤ i + j + k then
          ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
            (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ) else 0) =
        if i + j + k < M + 1 then
          (HomogeneousSymbol.sharpTerm k (P.term i)
            (P.rightInverseTerms hp j)).coefficient (x, ξ) else 0 := fun k j i ↦ by
      rw [sharpTerm_pCutSymbol_eq_homogeneous hγ_ne hp i j k hx_η hx_ext hξ]
      split_ifs with h1 h2 <;> try omega
      · exact sub_self _
      · exact sub_zero _
    have hL : (∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), if j + k < M + 1 then
          ∑ i ∈ Finset.range 3,
            ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
              (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
          else 0) -
        (∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), if j + k < M + 1 then
          ∑ i ∈ Finset.range 3, if M + 1 ≤ i + j + k then
            ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
              (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
          else 0
          else 0) =
        ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range 3,
          if i + j + k < M + 1 then
            (HomogeneousSymbol.sharpTerm k (P.term i)
              (P.rightInverseTerms hp j)).coefficient (x, ξ) else 0 := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j + k < M + 1
      · simp only [hjk, ↓reduceIte, ← Finset.sum_sub_distrib, hsplit]
      · simp only [hjk, ↓reduceIte, sub_self]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with h <;> [exact absurd h (by omega); rfl]
    rw [hL]
    let term (i j k : ℕ) : ℂ →L[ℂ] ℂ :=
      (HomogeneousSymbol.sharpTerm k (P.term i) (P.rightInverseTerms hp j)).coefficient (x, ξ)
    have hzero_i : ∀ i ≥ 3, ∀ j k, term i j k = 0 := fun i hi j k ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
      dsimp only [term, P]
      rw [term_divSchrodClassical_add_three, HomogeneousSymbol.coefficient_sharpTerm _ _ k hξ_ne]
      simp only [HomogeneousSymbol.coefficient_zero, Pi.zero_apply]
      change ((-Complex.I) ^ k / (k.factorial : ℂ)) • ∑ w : Fin k → Fin n,
        (TauCeti.coordinateDeriv (List.ofFn w) (0 : CoordinateSpace n → ℂ →L[ℂ] ℂ) ξ).comp
          (TauCeti.coordinateDeriv (List.ofFn w)
            (fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ)) x) = 0
      simp [TauCeti.coordinateDeriv_zero]
    have hzero_k : ∀ k ≥ 3, ∀ i j, term i j k = 0 := fun k hk i j ↦ by
      simp [term, P, homogeneousSharpTerm_divSchrod_eq_zero_of_three_le _ _ i k hk]
    have hrange_eq : ∀ {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (g : ℕ → ℂ →L[ℂ] ℂ),
        (∀ r ≥ M₁, g r = 0) → ∑ r ∈ Finset.range M₁, g r = ∑ r ∈ Finset.range M₂, g r := by
      intro M₁ M₂ hM g hg
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hM) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hr
      exact hg r hr.2
    have hLHS_k :
        (∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range 3,
          if i + j + k < M + 1 then term i j k else 0) =
        ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1),
          if i + j + k < M + 1 then term i j k else 0 := by
      let f (i j k : ℕ) : ℂ →L[ℂ] ℂ := if i + j + k < M + 1 then term i j k else 0
      have hi_ext : ∀ k j, ∑ i ∈ Finset.range 3, f i j k = ∑ i ∈ Finset.range (M + 1), f i j k :=
        fun k j ↦ (hrange_eq (le_max_left 3 (M + 1)) _ fun i hi ↦ by
          simp [f, hzero_i i hi j k]).trans
          (hrange_eq (le_max_right 3 (M + 1)) _ fun i hi ↦ by
            have hnt : ¬(i + j + k < M + 1) := by omega
            simp only [f, hnt, ↓reduceIte]).symm
      have hk_ext : ∑ k ∈ Finset.range 3, (∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1),
            f i j k) =
          ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1),
            f i j k :=
        (hrange_eq (le_max_left 3 (M + 1)) _ fun k hk ↦ Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun i _ ↦ by simp [f, hzero_k k hk i j]).trans
          (hrange_eq (le_max_right 3 (M + 1)) _ fun k hk ↦ Finset.sum_eq_zero fun j _ ↦
            Finset.sum_eq_zero fun i _ ↦ by
              have hnt : ¬(i + j + k < M + 1) := by omega
              simp only [f, hnt, ↓reduceIte]).symm
      calc ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range 3, f i j k
          = ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (M + 1),
              ∑ i ∈ Finset.range (M + 1), f i j k := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hi_ext k j
        _ = _ := hk_ext
    have hRHS_ext :
        (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          if i + j ≤ m then term i j (m - (i + j)) else 0) =
        ∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if i + j ≤ m then term i j (m - (i + j)) else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : m + 1 ≤ M + 1 := Finset.mem_range.1 hm
      have hj_ext : ∀ i, (∑ j ∈ Finset.range (m + 1),
            if i + j ≤ m then term i j (m - (i + j)) else 0) =
          ∑ j ∈ Finset.range (M + 1), if i + j ≤ m then term i j (m - (i + j)) else 0 :=
        fun i ↦ hrange_eq hm1 _ fun j hj ↦ by
          have hnt : ¬(i + j ≤ m) := by omega
          simp [hnt]
      calc (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
              if i + j ≤ m then term i j (m - (i + j)) else 0)
          = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (M + 1),
              if i + j ≤ m then term i j (m - (i + j)) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ hj_ext i
        _ = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
              if i + j ≤ m then term i j (m - (i + j)) else 0 :=
            hrange_eq hm1 _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
              have hnt : ¬(i + j ≤ m) := by omega
              simp [hnt]
    rw [hLHS_k, hRHS_ext]
    calc (∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1),
            if i + j + k < M + 1 then term i j k else 0)
        = ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
            if i + j + k < M + 1 then term i j k else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
            if i + j + k < M + 1 then term i j k else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (M + 1),
            if i + j ≤ m then term i j (m - (i + j)) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun k _ ↦ i + j + k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
            exact ⟨hk.2, Nat.le_add_right _ _⟩
          · intro k₁ _ k₂ _ h
            omega
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
            refine ⟨m - (i + j), ⟨by omega, by omega⟩, by omega⟩
          · intro k _
            simp [term]
      _ = ∑ i ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            if i + j ≤ m then term i j (m - (i + j)) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            if i + j ≤ m then term i j (m - (i + j)) else 0 := Finset.sum_comm
      _ = _ := by rfl
  rw [hsub, Finset.sum_range_succ']
  have hm0 : (∑ i ∈ Finset.range (0 + 1), ∑ j ∈ Finset.range (0 + 1), if i + j ≤ 0 then
      (HomogeneousSymbol.sharpTerm (0 - (i + j)) (P.term i)
        (P.rightInverseTerms hp j)).coefficient (x, ξ) else 0) = ContinuousLinearMap.id ℂ ℂ := by
    have hst := ClassicalSymbol.sharpTerms_rightInverseTerms_zero P hp
    have hcoeff := congrArg (fun a : HomogeneousSymbol _ _ ℂ ℂ _ ↦ a.coefficient (x, ξ)) hst
    rw [ClassicalSymbol.coefficient_sharpTerms, HomogeneousSymbol.coefficient_castDegree,
      HomogeneousSymbol.coefficient_id hξ_ne] at hcoeff
    exact hcoeff
  have hmsucc : ∀ m ∈ Finset.range M,
      (∑ i ∈ Finset.range (m + 1 + 1), ∑ j ∈ Finset.range (m + 1 + 1), if i + j ≤ m + 1 then
        (HomogeneousSymbol.sharpTerm (m + 1 - (i + j)) (P.term i)
          (P.rightInverseTerms hp j)).coefficient (x, ξ) else 0) = 0 := fun m _ ↦ by
    have hst := ClassicalSymbol.sharpTerms_rightInverseTerms_succ P hp m
    have hcoeff := congrArg (fun a : HomogeneousSymbol _ _ ℂ ℂ _ ↦ a.coefficient (x, ξ)) hst
    rw [ClassicalSymbol.coefficient_sharpTerms, HomogeneousSymbol.coefficient_zero,
      Pi.zero_apply] at hcoeff
    exact hcoeff
  rw [hm0, Finset.sum_eq_zero hmsucc, zero_add]

end HighFreqCancellation

end Papers.arxiv_2605_20004
