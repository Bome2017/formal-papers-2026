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

public import Papers.arxiv_2605_20004.InteriorLocalizedSymbols

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Pseudodifferential.Kernel
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Quantitative Disjoint-Support Smoothing Bounds

Quantitative $H^{-M} \to H^0$ smoothing estimates for localized pseudodifferential operators
$\mathrm{Op}(a) M_\psi$ whose spatial symbol support $K_a$ and cutoff support $K_\psi$
are separated by a positive distance $\delta > 0$, expressed cleanly in terms of frequency-deriv.
seminorms of $a$, in Lean with standard axioms for Cătălin I. Cârstea, *"A note on several inverse
problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `exists_norm_toLp_quantizeSchwartzValue_smulLeftCLM_le`: quantitative $H^{-M} \to L^2$
  Schwartz-space estimate for $\mathrm{Op}(a)(\psi u)$ with explicit dependence on
  finitely many frequency-derivative seminorms of $a$.
* `exists_isRightSmoothingH0Op_disjoint_support`: full $H^{-M} \to H^0$ factorization and
  quantitative norm bound for `Op_0(a) ∘ M_ψ` when `m ≤ 0`, together with
  `isRightSmoothingH0Op_disjoint_support`.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: pseudolocality and off-diagonal
  $H^{-M} \to H^0$ smoothing bounds for disjoint spatial supports, applied in the
  uniform-in-$\omega$ parametrix remainder estimates.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace Laplacian LineDeriv NNReal Real RealInnerProductSpace
open scoped SchwartzMap

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

/-! ### 1. Frequency Multiplication Symbols and Derivative Absorption -/

section DerivativeAbsorption

private def freqInnerCLM {n : ℕ} (v : CoordinateSpace n) :
    CoordinateSpace n →L[ℝ] (ℂ →L[ℂ] ℂ) where
  toFun ξ := (Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) • ContinuousLinearMap.id ℂ ℂ
  map_add' ξ₁ ξ₂ := by
    ext; simp only [inner_add_left, Complex.ofReal_add, mul_add, add_apply, smul_apply,
      id_apply, smul_eq_mul]; ring
  map_smul' c ξ := by
    ext; simp only [inner_smul_left, RingHom.id_apply, Complex.ofReal_mul, smul_apply,
      id_apply, Complex.real_smul, smul_eq_mul, conj_trivial]; ring
  cont := (continuous_const.mul (Complex.ofRealCLM.continuous.comp
    (continuous_id.inner continuous_const))).smul continuous_const

private def freqInnerSymbol {n : ℕ} (v : CoordinateSpace n) : Symbol n ℂ ℂ 1 :=
  Symbol.ofFrequency (freqInnerCLM v) (freqInnerCLM v).contDiff fun k ↦ by
    cases k with
    | zero =>
      refine ⟨‖freqInnerCLM v‖, fun ξ ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero]
      simp only [Nat.cast_zero, sub_zero]
      have h1 : ‖(freqInnerCLM v) ξ‖ ≤ ‖freqInnerCLM v‖ * ‖ξ‖ := (freqInnerCLM v).le_opNorm ξ
      have h2 : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        calc ‖ξ‖ = √(‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
          _ ≤ √(1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg (freqInnerCLM v)))
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨‖freqInnerCLM v‖, fun ξ ↦ ?_⟩
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        simp
      | succ k'' =>
        refine ⟨0, fun ξ ↦ ?_⟩
        have hf : fderiv ℝ (freqInnerCLM v) = Function.const _ (freqInnerCLM v) := by
          funext x; exact (freqInnerCLM v).fderiv
        have hiter : iteratedFDeriv ℝ 2 (freqInnerCLM v) = 0 := by
          funext x; apply ContinuousMultilinearMap.ext; intro m
          rw [iteratedFDeriv_two_apply, hf, fderiv_const]
          simp
        have hstep : ∀ d : ℕ, iteratedFDeriv ℝ (d + 2) (freqInnerCLM v) = 0 := by
          intro d; induction d with
          | zero => exact hiter
          | succ d ih =>
            funext x; apply ContinuousMultilinearMap.ext; intro m
            rw [iteratedFDeriv_succ_apply_left, ih]
            simp
        simp [hstep k'']

private lemma coefficient_freqInnerSymbol_comp {n : ℕ} {m : ℝ} (v : CoordinateSpace n)
    (a : Symbol n ℂ ℂ m) (x ξ : CoordinateSpace n) :
    ((freqInnerSymbol v).comp a).coefficient (x, ξ) =
      (Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) • a.coefficient (x, ξ) := by
  rw [Symbol.coefficient_comp, freqInnerSymbol, Symbol.coefficient_ofFrequency]
  apply ContinuousLinearMap.ext_ring
  rfl

private lemma quantizeSchwartzValue_lineDerivOp {n : ℕ} {m : ℝ} (a : Symbol n ℂ ℂ m)
    (v : CoordinateSpace n) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue a.coefficient (∂_{v} u) x =
      quantizeSchwartzValue ((freqInnerSymbol v).comp a).coefficient u x := by
  simp only [quantizeSchwartzValue_def, coefficient_freqInnerSymbol_comp]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [SchwartzMap.fourier_lineDerivOp_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  have hr : (⟪(2 * π) • ζ, v⟫_ℝ : ℂ) = (2 * π : ℂ) * (⟪ζ, v⟫_ℝ : ℂ) := by
    rw [real_inner_smul_left]; push_cast; ring
  rw [hr]; ring

private lemma lineDerivOp_sub_schwartz {n : ℕ} (v : CoordinateSpace n)
    (f g : 𝓢(CoordinateSpace n, ℂ)) : ∂_{v} (f - g) = ∂_{v} f - ∂_{v} g := by
  rw [sub_eq_add_neg, LineDerivAdd.lineDerivOp_add, ← neg_one_smul ℂ g,
    LineDerivSMul.lineDerivOp_smul, neg_one_smul, sub_eq_add_neg]

private lemma quantizeSchwartzValue_sub_right' {n : ℕ} {m : ℝ} (a : Symbol n ℂ ℂ m)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue a.coefficient (u - v) x =
      quantizeSchwartzValue a.coefficient u x - quantizeSchwartzValue a.coefficient v x := by
  have hm : AEStronglyMeasurable (fun ξ ↦ a.coefficient (x, ξ))
      (volume : Measure (CoordinateSpace n)) :=
    (a.continuous_coefficient_slice x).aestronglyMeasurable
  have hC := (a.exists_bound_coefficient_slice x).choose_spec.2
  rw [sub_eq_add_neg, quantizeSchwartzValue_add_right hm hC, ← neg_one_smul ℂ v,
    quantizeSchwartzValue_smul_right, neg_one_smul, sub_eq_add_neg]

private lemma quantizeSchwartzValue_sub_left' {n : ℕ} {m₁ m₂ : ℝ}
    (a : Symbol n ℂ ℂ m₁) (b : Symbol n ℂ ℂ m₂) (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.coefficient - b.coefficient) u x =
      quantizeSchwartzValue a.coefficient u x - quantizeSchwartzValue b.coefficient u x := by
  have hm₁ : AEStronglyMeasurable (fun ξ ↦ a.coefficient (x, ξ))
      (volume : Measure (CoordinateSpace n)) :=
    (a.continuous_coefficient_slice x).aestronglyMeasurable
  have hC₁ := (a.exists_bound_coefficient_slice x).choose_spec.2
  have hm₂ : AEStronglyMeasurable (fun ξ ↦ (-b).coefficient (x, ξ))
      (volume : Measure (CoordinateSpace n)) :=
    ((-b).continuous_coefficient_slice x).aestronglyMeasurable
  have hC₂ := ((-b).exists_bound_coefficient_slice x).choose_spec.2
  rw [sub_eq_add_neg]
  change quantizeSchwartzValue (a.coefficient + (-b).coefficient) u x = _
  rw [quantizeSchwartzValue_add_left hm₁ hC₁ hm₂ hC₂, Symbol.coefficient_neg,
    ← neg_one_smul ℂ b.coefficient, quantizeSchwartzValue_smul_left, neg_one_smul, sub_eq_add_neg]

private lemma smulLeftCLM_lineDerivOp_eq {n : ℕ} (ψ f : 𝓢(CoordinateSpace n, ℂ))
    (v : CoordinateSpace n) :
    SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) (∂_{v} f) =
      ∂_{v} (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) f) -
        SchwartzMap.smulLeftCLM ℂ ((∂_{v} ψ : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ)
          f := by
  have h := SchwartzMap.lineDerivOp_smulLeftCLM (𝕜 := ℂ) (F := ℂ) ψ.hasTemperateGrowth f v
  have hd : (fun x ↦ fderiv ℝ (ψ : CoordinateSpace n → ℂ) x v) =
      ((∂_{v} ψ : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) := by
    ext x
    symm
    rw [SchwartzMap.lineDerivOp_apply]
    exact (ψ.differentiableAt (x := x)).lineDeriv_eq_fderiv
  change ∂_{v} (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) f) =
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ (ψ : CoordinateSpace n → ℂ) x v) f +
      SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) (∂_{v} f) at h
  rw [hd] at h
  exact eq_sub_of_add_eq' h.symm

private lemma smulLeftCLM_lineDerivOp_two_eq {n : ℕ} (ψ w : 𝓢(CoordinateSpace n, ℂ))
    (v : CoordinateSpace n) :
    SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) (∂_{v} (∂_{v} w)) =
      ∂_{v} (∂_{v} (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w)) -
        (2 : ℂ) • ∂_{v} (SchwartzMap.smulLeftCLM ℂ
          ((∂_{v} ψ : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w) +
        SchwartzMap.smulLeftCLM ℂ
          ((∂_{v} (∂_{v} ψ) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w := by
  rw [smulLeftCLM_lineDerivOp_eq ψ (∂_{v} w) v,
    smulLeftCLM_lineDerivOp_eq ψ w v,
    smulLeftCLM_lineDerivOp_eq (∂_{v} ψ) w v,
    lineDerivOp_sub_schwartz, two_smul]
  abel

private lemma quantizeSchwartzValue_smulLeftCLM_laplacianResolvent {n : ℕ} {m : ℝ}
    (a : Symbol n ℂ ℂ m) (ψ u : 𝓢(CoordinateSpace n, ℂ)) :
    let c : ℝ := (2 * π) ^ 2
    let w := SchwartzMap.laplacianResolvent c u
    let a_inc : Symbol n ℂ ℂ (m + 2) := Symbol.inclusion (by linarith) a
    let a₁ : Fin n → Symbol n ℂ ℂ (m + 2) := fun j ↦
      Symbol.inclusion (by linarith : 1 + m ≤ m + 2) ((freqInnerSymbol (eVec j)).comp a)
    let a' : Symbol n ℂ ℂ (m + 2) :=
      (c : ℂ) • a_inc - ∑ j : Fin n, Symbol.inclusion (by linarith : 1 + (1 + m) ≤ m + 2)
        ((freqInnerSymbol (eVec j)).comp ((freqInnerSymbol (eVec j)).comp a))
    quantizeSchwartzValue a.coefficient (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) =
      quantizeSchwartzValue a'.coefficient
          (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w) +
        ∑ j : Fin n, ((2 : ℂ) • quantizeSchwartzValue (a₁ j).coefficient
            (SchwartzMap.smulLeftCLM ℂ
              ((∂_{eVec j} ψ : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w) -
          quantizeSchwartzValue a_inc.coefficient
            (SchwartzMap.smulLeftCLM ℂ
              ((∂_{eVec j} (∂_{eVec j} ψ) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ)
              w)) := by
  intro c w a_inc a₁ a'
  have hc : 0 < c := by positivity
  have hu : u = -Δ w + c • w := (SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hc u).symm
  have hΔ : Δ w = ∑ j : Fin n, ∂_{eVec j} (∂_{eVec j} w) := by
    rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ) w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [EuclideanSpace.basisFun_apply]
  have hM : SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u =
      (c : ℂ) • SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w -
        ∑ j : Fin n, (∂_{eVec j} (∂_{eVec j}
          (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w)) -
            (2 : ℂ) • ∂_{eVec j} (SchwartzMap.smulLeftCLM ℂ
              ((∂_{eVec j} ψ : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w) +
            SchwartzMap.smulLeftCLM ℂ
              ((∂_{eVec j} (∂_{eVec j} ψ) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ)
              w) := by
    conv_lhs => rw [hu, hΔ, map_add, map_neg, map_sum]
    have hsm : SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) (c • w) =
        (c : ℂ) • SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w := by
      rw [← Complex.coe_smul, map_smul]
    rw [hsm, add_comm, ← sub_eq_add_neg]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact smulLeftCLM_lineDerivOp_two_eq ψ w (eVec j)
  ext x
  rw [hM, quantizeSchwartzValue_sub_right', quantizeSchwartzValue_smul_right,
    Symbol.quantizeSchwartzValue_sum_right]
  have hterm : ∀ j : Fin n, quantizeSchwartzValue a.coefficient
      (∂_{eVec j} (∂_{eVec j} (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w)) -
        (2 : ℂ) • ∂_{eVec j} (SchwartzMap.smulLeftCLM ℂ
          ((∂_{eVec j} ψ : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w) +
        SchwartzMap.smulLeftCLM ℂ
          ((∂_{eVec j} (∂_{eVec j} ψ) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w) x =
      quantizeSchwartzValue ((freqInnerSymbol (eVec j)).comp
          ((freqInnerSymbol (eVec j)).comp a)).coefficient
          (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w) x -
        (2 : ℂ) * quantizeSchwartzValue (a₁ j).coefficient
          (SchwartzMap.smulLeftCLM ℂ
            ((∂_{eVec j} ψ : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w) x +
        quantizeSchwartzValue a_inc.coefficient
          (SchwartzMap.smulLeftCLM ℂ
            ((∂_{eVec j} (∂_{eVec j} ψ) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w)
          x := fun j ↦ by
    rw [quantizeSchwartzValue_add_right
        ((a.continuous_coefficient_slice x).aestronglyMeasurable)
        (a.exists_bound_coefficient_slice x).choose_spec.2,
      quantizeSchwartzValue_sub_right', quantizeSchwartzValue_smul_right,
      quantizeSchwartzValue_lineDerivOp, quantizeSchwartzValue_lineDerivOp,
      quantizeSchwartzValue_lineDerivOp]
    simp only [a₁, a_inc, Symbol.coefficient_inclusion, smul_eq_mul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  have hQinc : quantizeSchwartzValue a.coefficient
      (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w) x =
      quantizeSchwartzValue a_inc.coefficient
        (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w) x := by
    simp [a_inc, Symbol.coefficient_inclusion]
  have ha'q : quantizeSchwartzValue a'.coefficient
      (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w) x =
      (c : ℂ) * quantizeSchwartzValue a_inc.coefficient
          (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w) x -
        ∑ j : Fin n, quantizeSchwartzValue ((freqInnerSymbol (eVec j)).comp
          ((freqInnerSymbol (eVec j)).comp a)).coefficient
            (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w) x := by
    dsimp only [a']
    rw [Symbol.coefficient_sub, quantizeSchwartzValue_sub_left' ((c : ℂ) • a_inc) _,
      Symbol.coefficient_smul, quantizeSchwartzValue_smul_left,
      Symbol.quantizeSchwartzValue_sum_left]
    simp only [Symbol.coefficient_inclusion, smul_eq_mul]
  rw [hQinc, ha'q]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma lineDerivOp_eq_zero_outside {n : ℕ} {K : Compacts (CoordinateSpace n)}
    (ψ : 𝓢(CoordinateSpace n, ℂ)) (hψ : ∀ y ∉ K, ψ y = 0) (v y : CoordinateSpace n)
    (hy : y ∉ K) : (∂_{v} ψ : 𝓢(CoordinateSpace n, ℂ)) y = 0 := by
  have hev : (ψ : CoordinateSpace n → ℂ) =ᶠ[𝓝 y] 0 :=
    Filter.eventually_of_mem (K.isCompact.isClosed.isOpen_compl.mem_nhds hy) fun z hz ↦ hψ z hz
  rw [SchwartzMap.lineDerivOp_apply, (ψ.differentiableAt (x := y)).lineDeriv_eq_fderiv,
    hev.fderiv_eq]
  simp

private lemma coeff_eq_zero_comp_left {n : ℕ} {m₁ m₂ : ℝ} {K : Compacts (CoordinateSpace n)}
    (b : Symbol n ℂ ℂ m₁) {a : Symbol n ℂ ℂ m₂}
    (ha : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) {x : CoordinateSpace n} (hx : x ∉ K)
    (ξ : CoordinateSpace n) : (b.comp a).coefficient (x, ξ) = 0 := by
  rw [Symbol.coefficient_comp, ha x hx ξ, ContinuousLinearMap.comp_zero]

private lemma list_sum_map_le {α : Type*} (l : List α) {f g : α → ℝ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private lemma seminorm_comp_le_sum {n : ℕ} {m₁ m₂ : ℝ} (K : Compacts (CoordinateSpace n))
    (b : Symbol n ℂ ℂ m₁) (α : List (Fin n)) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ a : Symbol n ℂ ℂ m₂,
        Symbol.seminorm K [] α (b.comp a) ≤ C * ∑ β ∈ t, Symbol.seminorm K [] β a := by
  classical
  let t : Finset (List (Fin n)) := (α.sublists'.revzip.map Prod.snd).toFinset
  let C : ℝ := (α.sublists'.revzip.map fun p ↦ Symbol.seminorm K [] p.1 b).sum
  have hC : 0 ≤ C := List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.1 hr with ⟨_, _, rfl⟩; exact apply_nonneg _ _
  refine ⟨t, C, hC, fun a ↦ ?_⟩
  refine (Symbol.seminorm_comp_le K [] α b a).trans ?_
  have hzip : ∀ p ∈ α.sublists'.revzip,
      Symbol.seminorm K [] p.1 b * Symbol.seminorm K [] p.2 a ≤
        Symbol.seminorm K [] p.1 b * ∑ β ∈ t, Symbol.seminorm K [] β a := fun p hp ↦
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _)
      (List.mem_toFinset.2 (List.mem_map_of_mem hp))) (apply_nonneg _ _)
  have hlist : (α.sublists'.revzip.map fun p ↦
      ((List.nil : List (Fin n)).sublists'.revzip.map fun s ↦
        Symbol.seminorm K s.1 p.1 b * Symbol.seminorm K s.2 p.2 a).sum).sum ≤
      (α.sublists'.revzip.map fun p ↦
        Symbol.seminorm K [] p.1 b * ∑ β ∈ t, Symbol.seminorm K [] β a).sum := by
    refine list_sum_map_le _ fun p hp ↦ ?_
    have hnil : ([].sublists'.revzip : List (List (Fin n) × List (Fin n))) = [([], [])] := rfl
    rw [hnil]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact hzip p hp
  refine hlist.trans_eq ?_
  clear hlist hzip
  dsimp only [C]
  induction α.sublists'.revzip with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private lemma seminorm_comp_finset_le {n : ℕ} {m₁ m₂ : ℝ} (K : Compacts (CoordinateSpace n))
    (b : Symbol n ℂ ℂ m₁) (s : Finset (List (Fin n))) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ a : Symbol n ℂ ℂ m₂,
        ∑ α ∈ s, Symbol.seminorm K [] α (b.comp a) ≤ C * ∑ β ∈ t, Symbol.seminorm K [] β a := by
  classical
  choose t_f C_f hC0 hbound using fun α ↦ seminorm_comp_le_sum (m₂ := m₂) K b α
  refine ⟨s.biUnion t_f, ∑ α ∈ s, C_f α, Finset.sum_nonneg fun α _ ↦ hC0 α, fun a ↦ ?_⟩
  calc ∑ α ∈ s, Symbol.seminorm K [] α (b.comp a)
      ≤ ∑ α ∈ s, C_f α * ∑ β ∈ t_f α, Symbol.seminorm K [] β a :=
        Finset.sum_le_sum fun α _ ↦ hbound α a
    _ ≤ ∑ α ∈ s, C_f α * ∑ β ∈ s.biUnion t_f, Symbol.seminorm K [] β a := by
        refine Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem t_f hα)
            fun _ _ _ ↦ apply_nonneg _ _) (hC0 α)
    _ = (∑ α ∈ s, C_f α) * ∑ β ∈ s.biUnion t_f, Symbol.seminorm K [] β a :=
        (Finset.sum_mul _ _ _).symm

end DerivativeAbsorption

/-! ### 2. Iterated Frequency Laplacian Seminorms and Base `L^2` Bound (`M = 0`) -/

section BaseL2Bound

private lemma seminorm_sum_le {n : ℕ} {m : ℝ} (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) {ι : Type*} (s : Finset ι) (f : ι → Symbol n ℂ ℂ m) :
    Symbol.seminorm K α β (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Symbol.seminorm K α β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add (Symbol.seminorm K α β) _ _).trans (add_le_add_right ih _)

private lemma seminorm_le_of_coefficient_eq {n : ℕ} {m₁ m₂ : ℝ}
    (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (a : Symbol n ℂ ℂ m₁) (b : Symbol n ℂ ℂ m₂) (hm : m₁ = m₂)
    (hcoeff : a.coefficient = b.coefficient) :
    Symbol.seminorm K α β a ≤ Symbol.seminorm K α β b := by
  subst hm
  refine Symbol.seminorm_le_bound K α β a (apply_nonneg _ _) fun x hx ξ ↦ ?_
  rw [hcoeff]
  exact Symbol.le_seminorm K α β b hx ξ

private lemma seminorm_frequencyLaplacianPow_le {n : ℕ} (N : ℕ) (K : Compacts (CoordinateSpace n))
    (β : List (Fin n)) :
    ∃ t : Finset (List (Fin n)),
      ∀ (m : ℝ) (a : Symbol n ℂ ℂ m),
        Symbol.seminorm K [] β (Symbol.frequencyLaplacianPow N a) ≤
          ∑ γ ∈ t, Symbol.seminorm K [] γ a := by
  classical
  induction N generalizing β with
  | zero =>
    refine ⟨{β}, fun m a ↦ ?_⟩
    simpa only [Finset.sum_singleton] using seminorm_le_of_coefficient_eq K [] β
      (Symbol.frequencyLaplacianPow 0 a) a (by simp)
      (Symbol.coefficient_frequencyLaplacianPow_zero a)
  | succ N ih =>
    obtain ⟨t, ht⟩ := ih β
    let g : List (Fin n) × Fin n → List (Fin n) := fun p ↦ p.1 ++ [p.2, p.2]
    have hginj : Function.Injective g := fun p₁ p₂ h ↦ by
      have hr := congr_arg List.reverse h
      simp only [g, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] at hr
      obtain ⟨hp2, hr'⟩ := List.cons.inj hr
      obtain ⟨_, hrev⟩ := List.cons.inj hr'
      exact Prod.ext (List.reverse_injective hrev) hp2
    refine ⟨(t ×ˢ (Finset.univ : Finset (Fin n))).image g, fun m a ↦ ?_⟩
    have h1 : Symbol.seminorm K [] β (Symbol.frequencyLaplacianPow (N + 1) a) ≤
        Symbol.seminorm K [] β (Symbol.frequencyLaplacianPow N (Symbol.frequencyLaplacian a)) :=
      seminorm_le_of_coefficient_eq K [] β _ _ (by push_cast; ring)
        (Symbol.coefficient_frequencyLaplacianPow_succ N a)
    have h2 : Symbol.seminorm K [] β
          (Symbol.frequencyLaplacianPow N (Symbol.frequencyLaplacian a)) ≤
        ∑ γ ∈ t, Symbol.seminorm K [] γ (Symbol.frequencyLaplacian a) := ht (m - 2) _
    have h3 : ∀ γ : List (Fin n),
        Symbol.seminorm K [] γ (Symbol.frequencyLaplacian a) ≤
          ∑ j : Fin n, Symbol.seminorm K [] (γ ++ [j, j]) a := fun γ ↦ by
      rw [Symbol.frequencyLaplacian_eq_sum]
      refine (seminorm_sum_le K [] γ Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (Symbol.seminorm_inclusion_le _ K [] γ _).trans_eq ?_
      rw [Symbol.seminorm_frequencyDeriv, Symbol.seminorm_frequencyDeriv, List.append_assoc]
      simp
    have h4 : ∑ γ ∈ t, ∑ j : Fin n, Symbol.seminorm K [] (γ ++ [j, j]) a =
        ∑ η ∈ (t ×ˢ (Finset.univ : Finset (Fin n))).image g,
          Symbol.seminorm K [] η a := by
      rw [← Finset.sum_product']
      exact (Finset.sum_image (f := fun η ↦ Symbol.seminorm K [] η a)
        fun p₁ _ p₂ _ h ↦ hginj h).symm
    exact h1.trans (h2.trans ((Finset.sum_le_sum fun γ _ ↦ h3 γ).trans_eq h4))

private lemma exists_denom_cutoff {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D_inv : ℝ) (g : CoordinateSpace n → ℝ), 0 ≤ D_inv ∧ ContDiff ℝ ∞ g ∧
      (∀ z, |g z| ≤ D_inv) ∧ ∀ z, δ ≤ ‖z‖ → ‖z‖ ^ 2 * g z = 1 := by
  have hab : δ ^ 2 / 4 < δ ^ 2 := by nlinarith [sq_pos_of_pos hδ]
  obtain ⟨μ, hμ_cd, _, hμ_nn, hμ_zero, hμ_low, _⟩ :=
    TauCeti.exists_contDiff_antitone_cutoff hab (by positivity : (0 : ℝ) ≤ δ ^ 2 / 4)
  let denom : CoordinateSpace n → ℝ := fun z ↦ ‖z‖ ^ 2 + μ (‖z‖ ^ 2)
  have hden_cd : ContDiff ℝ ∞ denom :=
    (contDiff_norm_sq ℝ).add (hμ_cd.comp (contDiff_norm_sq ℝ))
  have hden_lo : ∀ z, δ ^ 2 / 4 ≤ denom z := fun z ↦ by
    dsimp only [denom]
    rcases le_total (‖z‖ ^ 2) (δ ^ 2 / 4) with h | h
    · rw [hμ_low _ h]; exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_le_of_nonneg h (hμ_nn _)
  have hden_ne : ∀ z, denom z ≠ 0 := fun z ↦ (lt_of_lt_of_le (by positivity) (hden_lo z)).ne'
  refine ⟨4 / δ ^ 2, fun z ↦ (denom z)⁻¹, by positivity, hden_cd.inv hden_ne, fun z ↦ ?_,
    fun z hz ↦ ?_⟩
  · have hpos : 0 < denom z := lt_of_lt_of_le (by positivity) (hden_lo z)
    rw [abs_inv, abs_of_pos hpos]
    exact (inv_anti₀ (by positivity) (hden_lo z)).trans_eq (by field_simp)
  · have hz2 : δ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    dsimp only [denom]
    rw [hμ_zero _ hz2, add_zero, mul_inv_cancel₀ (pow_ne_zero 2 (lt_of_lt_of_le hδ hz).ne')]

private lemma base_disjoint_support_l2_bound {n : ℕ} (m : ℝ)
    (K_a K_ψ : Compacts (CoordinateSpace n)) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ∈ K_a, ∀ y ∈ K_ψ, δ ≤ ‖x - y‖)
    (ψ : 𝓢(CoordinateSpace n, ℂ)) (hψ : ∀ y ∉ K_ψ, ψ y = 0) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n ℂ ℂ m), (∀ x ∉ K_a, ∀ ξ, a.coefficient (x, ξ) = 0) →
        ∀ u : 𝓢(CoordinateSpace n, ℂ),
          ∃ (ha : a.HasCompactSpatialSupport),
            ‖(ha.memLp_quantizeSchwartzValue
              (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) 2).toLp _‖ ≤
              C * (∑ α ∈ t, Symbol.seminorm K_a [] α a) * ‖u.toLp 2 volume‖ := by
  let N : ℕ := ⌈(m + (n : ℝ) + 1) / 2⌉₊
  have hN : m - 2 * (N : ℝ) < -(n : ℝ) := by
    have hce : (m + (n : ℝ) + 1) / 2 ≤ (N : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨t, ht⟩ := seminorm_frequencyLaplacianPow_le N K_a []
  obtain ⟨D_inv, g, hD0, hg_cd, hg_le, hg_one⟩ := exists_denom_cutoff (n := n) hδ
  have hweight : Integrable (fun ξ : CoordinateSpace n ↦ (1 + ‖ξ‖ ^ 2) ^ ((m - 2 * N) / 2)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (CoordinateSpace n)))
      (r := -(m - 2 * N)) (by simp only [finrank_euclideanSpace_fin]; linarith)
    simpa only [neg_neg] using h
  let I_w : ℝ := ∫ ξ : CoordinateSpace n, (1 + ‖ξ‖ ^ 2) ^ ((m - 2 * N) / 2)
  have hIw0 : 0 ≤ I_w := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  let M_ψ : ℝ := SchwartzMap.seminorm ℂ 0 0 ψ
  have hMψ0 : 0 ≤ M_ψ := apply_nonneg _ _
  have hψ_bd : ∀ y, ‖ψ y‖ ≤ M_ψ := fun y ↦ by
    simpa [M_ψ] using ψ.le_seminorm ℂ 0 0 y
  have hmem_indKψ : MemLp ((K_ψ : Set (CoordinateSpace n)).indicator (fun _ ↦ (1 : ℝ))) 2
      (volume : Measure (CoordinateSpace n)) :=
    memLp_indicator_const (2 : ℝ≥0∞) K_ψ.isCompact.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr K_ψ.isCompact.measure_lt_top.ne)
  have hmem_indKa : MemLp ((K_a : Set (CoordinateSpace n)).indicator (fun _ ↦ (1 : ℝ))) 2
      (volume : Measure (CoordinateSpace n)) :=
    memLp_indicator_const (2 : ℝ≥0∞) K_a.isCompact.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr K_a.isCompact.measure_lt_top.ne)
  let indKψ : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) := hmem_indKψ.toLp _
  let indKa : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) := hmem_indKa.toLp _
  let C_geom : ℝ := ((2 * π) ^ n)⁻¹ * I_w * D_inv ^ N * M_ψ * ‖indKψ‖ * ‖indKa‖
  have hCg0 : 0 ≤ C_geom := by positivity
  refine ⟨t, C_geom, hCg0, fun a ha u ↦ ?_⟩
  have ha_supp : a.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨K_a, K_a.isCompact, ha⟩
  refine ⟨ha_supp, ?_⟩
  let aN := Symbol.frequencyLaplacianPow N a
  let S_a : ℝ := ∑ α ∈ t, Symbol.seminorm K_a [] α a
  have hSa0 : 0 ≤ S_a := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  let P_bound : ℝ := ((2 * π) ^ n)⁻¹ * I_w * D_inv ^ N * M_ψ * ‖indKψ‖ * S_a * ‖u.toLp 2 volume‖
  have hPb0 : 0 ≤ P_bound := by positivity
  let Q_val := quantizeSchwartzValue a.coefficient
    (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u)
  have hQ_mem : MemLp Q_val 2 volume :=
    ha_supp.memLp_quantizeSchwartzValue _ 2
  have hpt : ∀ x, ‖Q_val x‖ ≤
      P_bound * (K_a : Set (CoordinateSpace n)).indicator (fun _ ↦ (1 : ℝ)) x :=
    fun x ↦ by
    by_cases hx : x ∈ K_a
    · rw [Set.indicator_of_mem hx, mul_one]
      let φx : CoordinateSpace n → ℂ := fun y ↦ ((g (x - y) ^ N : ℝ) : ℂ) * ψ y
      have hφx_cd : ContDiff ℝ ∞ φx :=
        (Complex.ofRealCLM.contDiff.comp ((hg_cd.comp (contDiff_const.sub contDiff_id)).pow N)).mul
          (ψ.smooth ⊤)
      have hφx_supp : HasCompactSupport φx :=
        HasCompactSupport.intro K_ψ.isCompact fun y hy ↦ by simp [φx, hψ y hy]
      let φxS : 𝓢(CoordinateSpace n, ℂ) := hφx_supp.toSchwartzMap hφx_cd
      let w : 𝓢(CoordinateSpace n, ℂ) := SchwartzMap.smulLeftCLM ℂ (φxS : CoordinateSpace n → ℂ) u
      have hmul_eq : SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u =
          SchwartzMap.smulLeftCLM ℂ (fun y ↦ ‖x - y‖ ^ (2 * N)) w := by
        ext y
        have htg : (fun y ↦ ‖x - y‖ ^ (2 * N)).HasTemperateGrowth :=
          Function.hasTemperateGrowth_norm_sub_pow x N
        rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth,
          SchwartzMap.smulLeftCLM_apply_apply htg,
          SchwartzMap.smulLeftCLM_apply_apply φxS.hasTemperateGrowth]
        by_cases hy : y ∈ K_ψ
        · have h1 := hg_one (x - y) (hdist x hx y hy)
          have h2 : (‖x - y‖ ^ (2 * N) : ℝ) * (g (x - y) ^ N) = 1 := by
            rw [pow_mul, ← mul_pow, h1, one_pow]
          have hc : ((‖x - y‖ ^ (2 * N) : ℝ) : ℂ) * ((g (x - y) ^ N : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, h2, Complex.ofReal_one]
          simp only [φxS, HasCompactSupport.toSchwartzMap_toFun, φx, smul_eq_mul]
          rw [Complex.real_smul, ← one_mul (ψ y * u y), ← hc]; ring
        · simp [φxS, φx, hψ y hy]
      have hQ_lap : Q_val x = (-1 : ℝ) ^ N • quantizeSchwartzValue aN.coefficient w x := by
        dsimp only [Q_val]
        rw [hmul_eq, Symbol.quantizeSchwartzValue_smulLeftCLM_norm_sub_pow]
      have hint_aN : Integrable (fun ξ ↦ aN.coefficient (x, ξ)) :=
        aN.integrable_coefficient hN x
      have hker := TauCeti.quantizeSchwartzValue_eq_integral_quantizationKernel hint_aN w
      have hker_le : ∀ y, ‖quantizationKernel aN.coefficient x y‖ ≤
          ((2 * π) ^ n)⁻¹ * I_w * S_a := fun y ↦ by
        have hslice : ∫ ξ, ‖aN.coefficient (x, ξ)‖ ≤ Symbol.seminorm K_a [] [] aN * I_w := by
          rw [← integral_const_mul]
          refine integral_mono hint_aN.norm (hweight.const_mul _) fun ξ ↦ ?_
          simpa using Symbol.norm_coefficient_le_seminorm K_a aN hx ξ
        refine (TauCeti.norm_quantizationKernel_le aN.coefficient x y).trans ?_
        rw [finrank_euclideanSpace_fin]
        exact (mul_le_mul_of_nonneg_left (hslice.trans ((mul_le_mul_of_nonneg_right (ht m a)
          hIw0).trans_eq (mul_comm _ _)))
          (inv_nonneg.mpr (pow_nonneg Real.two_pi_pos.le n))).trans_eq
          (by dsimp only [S_a]; ring)
      have hw_norm : ∀ y, ‖w y‖ ≤ D_inv ^ N * M_ψ *
          ((K_ψ : Set (CoordinateSpace n)).indicator (fun _ ↦ (1 : ℝ)) y * ‖u y‖) := fun y ↦ by
        simp only [w, SchwartzMap.smulLeftCLM_apply_apply φxS.hasTemperateGrowth, φxS,
          HasCompactSupport.toSchwartzMap_toFun, φx, smul_eq_mul]
        by_cases hy : y ∈ K_ψ
        · rw [Set.indicator_of_mem hy, one_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_pow]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
            (hg_le (x - y)) N) (hψ_bd y) (norm_nonneg _) (pow_nonneg hD0 N)) (norm_nonneg _)
        · simp [Set.indicator_of_notMem hy, hψ y hy]
      let uNormMem : MemLp (fun y ↦ ‖(u.toLp 2 volume) y‖) 2 volume :=
        (Lp.memLp (u.toLp 2 volume)).norm
      let uNormLp : Lp ℝ 2 volume := uNormMem.toLp _
      have huNorm_eq : ‖uNormLp‖ = ‖u.toLp 2 volume‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [uNormMem.coeFn_toLp] with y hy
        rw [hy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          Real.norm_of_nonneg (norm_nonneg _)]
      have huL2_int : Integrable (fun y ↦
          (K_ψ : Set (CoordinateSpace n)).indicator (fun _ ↦ (1 : ℝ)) y * ‖u y‖) := by
        have h := (Lp.memLp indKψ).integrable_mul uNormMem
        refine h.congr ?_
        filter_upwards [hmem_indKψ.coeFn_toLp, u.coeFn_toLp 2 volume] with y hy1 hy2
        change (indKψ : CoordinateSpace n → ℝ) y * ‖(u.toLp 2 volume) y‖ = _
        dsimp only [indKψ]
        rw [hy1, hy2]
      have hint_w_norm : ∫ y,
          (K_ψ : Set (CoordinateSpace n)).indicator (fun _ ↦ (1 : ℝ)) y * ‖u y‖ ≤
            ‖indKψ‖ * ‖u.toLp 2 volume‖ := by
        have hinner : ∫ y, (K_ψ : Set (CoordinateSpace n)).indicator (fun _ ↦ (1 : ℝ)) y * ‖u y‖ =
            ⟪indKψ, uNormLp⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hmem_indKψ.coeFn_toLp, uNormMem.coeFn_toLp, u.coeFn_toLp 2 volume] with
            y hy1 hy2 hy3
          dsimp only [indKψ, uNormLp]
          rw [hy1, hy2, hy3, real_inner_comm]
          simp [mul_comm]
        rw [hinner, ← huNorm_eq]
        exact real_inner_le_norm indKψ uNormLp
      have hw_zero : ∀ y ∉ K_ψ, w y = 0 := fun y hy ↦ by
        dsimp only [w]
        rw [SchwartzMap.smulLeftCLM_apply_apply φxS.hasTemperateGrowth]
        simp [φxS, φx, hψ y hy]
      have hQ_int : ‖∫ y, quantizationKernel aN.coefficient x y (w y)‖ ≤
          (((2 * π) ^ n)⁻¹ * I_w * S_a) * (D_inv ^ N * M_ψ * (‖indKψ‖ * ‖u.toLp 2 volume‖)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hmono : ∫ y, ‖quantizationKernel aN.coefficient x y (w y)‖ ≤
            ∫ y, (((2 * π) ^ n)⁻¹ * I_w * S_a) * (D_inv ^ N * M_ψ *
              ((K_ψ : Set (CoordinateSpace n)).indicator (fun _ ↦ (1 : ℝ)) y * ‖u y‖)) := by
          refine integral_mono ?_ ((huL2_int.const_mul _).const_mul _) fun y ↦ ?_
          · have hcontK : Continuous fun y ↦ quantizationKernel aN.coefficient x y :=
              TauCeti.continuous_quantizationKernel_right hint_aN
            exact ((hcontK.clm_apply w.continuous).norm).integrable_of_hasCompactSupport
              (HasCompactSupport.intro K_ψ.isCompact fun y hy ↦ by
                rw [hw_zero y hy, map_zero, norm_zero])
          · refine ((quantizationKernel aN.coefficient x y).le_opNorm (w y)).trans ?_
            exact mul_le_mul (hker_le y) (hw_norm y) (norm_nonneg _) (by positivity)
        refine hmono.trans ?_
        rw [integral_const_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_w_norm (by positivity))
          (by positivity)
      rw [hQ_lap, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hker]
      exact hQ_int.trans_eq (by dsimp only [P_bound]; ring)
    · rw [Set.indicator_of_notMem hx, mul_zero, norm_le_zero_iff]
      dsimp only [Q_val]
      simp [quantizeSchwartzValue_def, ha x hx]
  have hL2 : ‖hQ_mem.toLp Q_val‖ ≤ ‖P_bound • indKa‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 : (fun x ↦ ⟪(hQ_mem.toLp Q_val) x, (hQ_mem.toLp Q_val) x⟫_ℝ) =ᵐ[volume]
        fun x ↦ ‖Q_val x‖ ^ 2 := by
      filter_upwards [hQ_mem.coeFn_toLp] with x hx; simp [hx, sq]
    have h2 : (fun x ↦ ⟪(P_bound • indKa) x, (P_bound • indKa) x⟫_ℝ) =ᵐ[volume]
        fun x ↦ (P_bound * (K_a : Set (CoordinateSpace n)).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 := by
      filter_upwards [Lp.coeFn_smul P_bound indKa, hmem_indKa.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, real_inner_self_eq_norm_sq, smul_eq_mul, Real.norm_eq_abs,
        sq_abs]
    rw [integral_congr_ae h1, integral_congr_ae h2]
    refine integral_mono ((hQ_mem.integrable_norm_pow two_ne_zero).congr (.of_forall fun _ ↦ rfl))
      (((Lp.memLp (P_bound • indKa)).integrable_norm_pow two_ne_zero).congr
        (h2.mono fun _ hx ↦ by simpa [real_inner_self_eq_norm_sq] using hx))
      fun x ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hPb0
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x))).2 (hpt x)
  refine hL2.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hPb0]
  exact le_of_eq (by dsimp only [P_bound, C_geom]; ring)

end BaseL2Bound

/-! ### 3. Inductive `H^{-M} → L²` and `H^{-M} → H⁰` Disjoint-Support Bounds -/

section DisjointSupportBounds

private lemma lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    (∑ i ∈ s, f i : Lp E p μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact (Lp.coeFn_zero E p μ).mono fun _ hx ↦ by simpa only [Pi.zero_apply] using hx
  | @insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hx1 hx2
    simp only [Finset.sum_insert hi, hx1, Pi.add_apply, hx2]

private lemma norm_toBessel_laplacianResolvent_le {n : ℕ} (M : ℕ) (u : 𝓢(CoordinateSpace n, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2
        (SchwartzMap.laplacianResolvent ((2 * π) ^ 2) u)‖ ≤
      (2 * π) ^ (-2 : ℝ) * ‖SchwartzMap.toBesselPotentialSpaceCLM (-((M + 1 : ℕ) : ℝ)) 2 u‖ := by
  let c : ℝ := (2 * π) ^ 2
  have hc : 0 < c := by positivity
  let g₀ : CoordinateSpace n → ℝ := fun ξ ↦ ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹
  have hg₀ : g₀.HasTemperateGrowth :=
    TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (by positivity) hc
  let w := SchwartzMap.laplacianResolvent c u
  have hw_eq : w = SchwartzMap.fourierMultiplierCLM ℂ g₀ u :=
    SchwartzMap.laplacianResolvent_eq_fourierMultiplierCLM hc u
  have hFour : ∀ ξ, (𝓕 w : 𝓢(CoordinateSpace n, ℂ)) ξ =
      (g₀ ξ : ℝ) • (𝓕 u : 𝓢(CoordinateSpace n, ℂ)) ξ := fun ξ ↦ by
    let f : 𝓢(CoordinateSpace n, ℂ) := SchwartzMap.smulLeftCLM ℂ g₀ (𝓕 u)
    have hf_eq : 𝓕 (𝓕⁻ (f : CoordinateSpace n → ℂ)) = (f : CoordinateSpace n → ℂ) :=
      Continuous.fourier_fourierInv_eq f.continuous f.integrable
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable)
    have hw' : ((𝓕 w : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) =
        (f : CoordinateSpace n → ℂ) := by
      rw [hw_eq, SchwartzMap.fourierMultiplierCLM_apply]
      change ((𝓕 (𝓕⁻ f) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) = _
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hf_eq]
    simpa [f, SchwartzMap.smulLeftCLM_apply_apply hg₀] using congrFun hw' ξ
  let lhsFn : CoordinateSpace n → ℂ :=
    fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) : ℝ) : ℂ) • (𝓕 w : 𝓢(CoordinateSpace n, ℂ)) ξ
  let rhsFn : CoordinateSpace n → ℂ :=
    fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-((M + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • (𝓕 u : 𝓢(CoordinateSpace n, ℂ)) ξ
  have hlhs_mem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (-(M : ℝ)) w 2
  have hrhs_mem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (-((M + 1 : ℕ) : ℝ)) u 2
  have hpt : ∀ ξ, ‖lhsFn ξ‖ ≤ (2 * π) ^ (-2 : ℝ) * ‖rhsFn ξ‖ := fun ξ ↦ by
    have h1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have h2 : (2 * π) ^ 2 * ‖ξ‖ ^ 2 + c = (2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2) := by
      dsimp only [c]; ring
    have hg_nn : 0 ≤ g₀ ξ := by positivity
    have hg_eq : ‖g₀ ξ‖ = (2 * π) ^ (-2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by
      rw [Real.norm_of_nonneg hg_nn]
      have hg' : g₀ ξ = ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2))⁻¹ := by dsimp only [g₀]; rw [h2]
      rw [hg', mul_inv, ← Real.rpow_neg_one (1 + ‖ξ‖ ^ 2), ← Real.rpow_natCast (2 * π) 2,
        ← Real.rpow_neg Real.two_pi_pos.le, Nat.cast_ofNat]
    have hexp : (1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) ≤
        (1 + ‖ξ‖ ^ 2) ^ (-((M + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le h1 ?_
      push_cast; linarith
    have hrM0 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have hrM1 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-((M + 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    simp only [lhsFn, rhsFn, hFour, Complex.real_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hrM0, Real.norm_of_nonneg hrM1]
    calc (1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) * (‖g₀ ξ‖ * ‖(𝓕 u : 𝓢(CoordinateSpace n, ℂ)) ξ‖)
        = (2 * π) ^ (-2 : ℝ) * (((1 + ‖ξ‖ ^ 2) ^ (-(M : ℝ) / 2) *
            (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) * ‖(𝓕 u : 𝓢(CoordinateSpace n, ℂ)) ξ‖) := by
          rw [hg_eq]; ring
      _ ≤ (2 * π) ^ (-2 : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (-((M + 1 : ℕ) : ℝ) / 2) *
            ‖(𝓕 u : 𝓢(CoordinateSpace n, ℂ)) ξ‖) := by gcongr
  have h2pi0 : 0 ≤ (2 * π) ^ (-2 : ℝ) := Real.rpow_nonneg Real.two_pi_pos.le _
  have heLp : eLpNorm lhsFn 2 volume ≤
      ENNReal.ofReal ((2 * π) ^ (-2 : ℝ)) * eLpNorm rhsFn 2 volume := by
    have hrr : ‖(((2 * π) ^ (-2 : ℝ) : ℝ) : ℂ)‖ = (2 * π) ^ (-2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg h2pi0]
    have hpt_rhs : ∀ ξ, ‖lhsFn ξ‖ ≤ ‖((((2 * π) ^ (-2 : ℝ) : ℝ) : ℂ) • rhsFn) ξ‖ := fun ξ ↦ by
      have h1 : ‖((((2 * π) ^ (-2 : ℝ) : ℝ) : ℂ) • rhsFn) ξ‖ =
          (2 * π) ^ (-2 : ℝ) * ‖rhsFn ξ‖ := by
        rw [Pi.smul_apply]
        exact (norm_smul _ (rhsFn ξ)).trans (by rw [hrr])
      exact (hpt ξ).trans_eq h1.symm
    have hle := eLpNorm_mono_eNorm (p := 2) (g := (((2 * π) ^ (-2 : ℝ) : ℝ) : ℂ) • rhsFn)
      hlhs_mem.aestronglyMeasurable fun ξ ↦ (eNorm_le_iff_norm_le).2 (hpt_rhs ξ)
    rwa [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h2pi0] at hle
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrhs_mem.eLpNorm_ne_top)
    heLp).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2pi0]

/-- Quantitative $H^{-M} \to L^2$ smoothing bound on Schwartz functions for `Op(a) (ψ * u)` when
the spatial supports `K_a` and `K_ψ` are separated by `δ > 0`. -/
theorem exists_norm_toLp_quantizeSchwartzValue_smulLeftCLM_le {n : ℕ} (M : ℕ) :
    ∀ (m : ℝ) (K_a K_ψ : Compacts (CoordinateSpace n)) (δ : ℝ), 0 < δ →
      (∀ x ∈ K_a, ∀ y ∈ K_ψ, δ ≤ ‖x - y‖) →
      ∀ (ψ : 𝓢(CoordinateSpace n, ℂ)), (∀ y ∉ K_ψ, ψ y = 0) →
        ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧
          ∀ (a : Symbol n ℂ ℂ m), (∀ x ∉ K_a, ∀ ξ, a.coefficient (x, ξ) = 0) →
            ∀ u : 𝓢(CoordinateSpace n, ℂ),
              ∃ (ha : a.HasCompactSpatialSupport),
                ‖(ha.memLp_quantizeSchwartzValue
                  (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) 2).toLp _‖ ≤
                  C * (∑ α ∈ t, Symbol.seminorm K_a [] α a) *
                    ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ := by
  classical
  induction M with
  | zero =>
    intro m K_a K_ψ δ hδ hdist ψ hψ
    obtain ⟨t, C, hC0, hbound⟩ := base_disjoint_support_l2_bound m K_a K_ψ hδ hdist ψ hψ
    refine ⟨t, C, hC0, fun a ha u ↦ ?_⟩
    obtain ⟨ha_supp, hb⟩ := hbound a ha u
    refine ⟨ha_supp, ?_⟩
    rw [Nat.cast_zero, neg_zero, ← BesselPotentialSpace.norm_toLp_eq,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    exact hb
  | succ M ih =>
    intro m K_a K_ψ δ hδ hdist ψ hψ
    let c : ℝ := (2 * π) ^ 2
    obtain ⟨t₀, C₀, hC₀0, hb₀⟩ := ih (m + 2) K_a K_ψ δ hδ hdist ψ hψ
    choose t₁ C₁ hC₁0 hb₁ using fun j : Fin n ↦
      ih (m + 2) K_a K_ψ δ hδ hdist (∂_{eVec j} ψ) (lineDerivOp_eq_zero_outside ψ hψ (eVec j))
    choose t₂ C₂ hC₂0 hb₂ using fun j : Fin n ↦
      ih (m + 2) K_a K_ψ δ hδ hdist (∂_{eVec j} (∂_{eVec j} ψ))
        (lineDerivOp_eq_zero_outside (∂_{eVec j} ψ)
          (lineDerivOp_eq_zero_outside ψ hψ (eVec j)) (eVec j))
    choose tc₁ Cc₁ hCc₁0 hbc₁ using fun j : Fin n ↦
      seminorm_comp_finset_le (m₂ := m) K_a (freqInnerSymbol (eVec j)) (t₁ j)
    choose tc₂ Cc₂ hCc₂0 hbc₂ using fun j : Fin n ↦
      seminorm_comp_finset_le (m₂ := 1 + m) K_a (freqInnerSymbol (eVec j)) t₀
    choose tc₂' Cc₂' hCc₂'0 hbc₂' using fun j : Fin n ↦
      seminorm_comp_finset_le (m₂ := m) K_a (freqInnerSymbol (eVec j)) (tc₂ j)
    let t : Finset (List (Fin n)) :=
      t₀ ∪ Finset.univ.biUnion tc₂' ∪ Finset.univ.biUnion tc₁ ∪ Finset.univ.biUnion t₂
    have hc0 : 0 ≤ c := by positivity
    let K_sym : ℝ := C₀ * c + ∑ j : Fin n, C₀ * (Cc₂ j * Cc₂' j) +
      ∑ j : Fin n, 2 * C₁ j * Cc₁ j + ∑ j : Fin n, C₂ j
    have hKsym0 : 0 ≤ K_sym :=
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC₀0 hc0)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg hC₀0 (mul_nonneg (hCc₂0 j) (hCc₂'0 j))))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (by norm_num) (hC₁0 j)) (hCc₁0 j)))
        (Finset.sum_nonneg fun j _ ↦ hC₂0 j)
    have h2pi0 : 0 ≤ (2 * π) ^ (-2 : ℝ) := Real.rpow_nonneg Real.two_pi_pos.le _
    refine ⟨t, K_sym * (2 * π) ^ (-2 : ℝ), mul_nonneg hKsym0 h2pi0, fun a ha u ↦ ?_⟩
    have ha_supp : a.HasCompactSpatialSupport :=
      Symbol.hasCompactSpatialSupport_iff.2 ⟨K_a, K_a.isCompact, ha⟩
    refine ⟨ha_supp, ?_⟩
    let w := SchwartzMap.laplacianResolvent c u
    let a_inc : Symbol n ℂ ℂ (m + 2) := Symbol.inclusion (by linarith) a
    let a₁ : Fin n → Symbol n ℂ ℂ (m + 2) := fun j ↦
      Symbol.inclusion (by linarith : 1 + m ≤ m + 2) ((freqInnerSymbol (eVec j)).comp a)
    let a' : Symbol n ℂ ℂ (m + 2) :=
      (c : ℂ) • a_inc - ∑ j : Fin n, Symbol.inclusion (by linarith : 1 + (1 + m) ≤ m + 2)
        ((freqInnerSymbol (eVec j)).comp ((freqInnerSymbol (eVec j)).comp a))
    have ha_inc_supp : ∀ x ∉ K_a, ∀ ξ, a_inc.coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
      simp only [a_inc, Symbol.coefficient_inclusion, ha x hx ξ]
    have ha₁_supp : ∀ j x, x ∉ K_a → ∀ ξ, (a₁ j).coefficient (x, ξ) = 0 := fun j x hx ξ ↦ by
      rw [Symbol.coefficient_inclusion]; exact coeff_eq_zero_comp_left _ ha hx ξ
    have ha'_supp : ∀ x ∉ K_a, ∀ ξ, a'.coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
      simp only [a', Symbol.coefficient_sub, Symbol.coefficient_smul, Symbol.coefficient_sum,
        Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Symbol.coefficient_inclusion]
      rw [ha_inc_supp x hx ξ, smul_zero, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ ↦ coeff_eq_zero_comp_left _
        (fun y hy ζ ↦ coeff_eq_zero_comp_left _ ha hy ζ) hx ξ
    let S_a : ℝ := ∑ α ∈ t, Symbol.seminorm K_a [] α a
    have hSa0 : 0 ≤ S_a := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    have hsub : ∀ s : Finset (List (Fin n)), s ⊆ t →
        ∑ α ∈ s, Symbol.seminorm K_a [] α a ≤ S_a := fun s hs ↦
      Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ apply_nonneg _ _
    have hs_inc : ∀ s : Finset (List (Fin n)), s ⊆ t →
        ∑ α ∈ s, Symbol.seminorm K_a [] α a_inc ≤ S_a := fun s hs ↦
      (Finset.sum_le_sum fun α _ ↦ Symbol.seminorm_inclusion_le _ K_a [] α a).trans (hsub s hs)
    have hs_a₁ : ∀ j : Fin n,
        ∑ α ∈ t₁ j, Symbol.seminorm K_a [] α (a₁ j) ≤ Cc₁ j * S_a := fun j ↦ by
      refine (Finset.sum_le_sum fun α _ ↦ Symbol.seminorm_inclusion_le _ K_a [] α _).trans ?_
      refine (hbc₁ j a).trans (mul_le_mul_of_nonneg_left (hsub (tc₁ j) ?_) (hCc₁0 j))
      exact Finset.Subset.trans (Finset.subset_biUnion_of_mem tc₁ (Finset.mem_univ j))
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
    have hs_a' : ∑ α ∈ t₀, Symbol.seminorm K_a [] α a' ≤
        (c + ∑ j : Fin n, Cc₂ j * Cc₂' j) * S_a := by
      have ha'_term : ∀ α ∈ t₀, Symbol.seminorm K_a [] α a' ≤
          c * Symbol.seminorm K_a [] α a_inc +
            ∑ j : Fin n, Symbol.seminorm K_a [] α
              ((freqInnerSymbol (eVec j)).comp ((freqInnerSymbol (eVec j)).comp a)) :=
        fun α _ ↦ by
        rw [show a' = (c : ℂ) • a_inc + -(∑ j : Fin n, Symbol.inclusion
            (by linarith : 1 + (1 + m) ≤ m + 2)
            ((freqInnerSymbol (eVec j)).comp ((freqInnerSymbol (eVec j)).comp a))) from
          sub_eq_add_neg _ _]
        refine (map_add_le_add (Symbol.seminorm K_a [] α) _ _).trans (add_le_add ?_ ?_)
        · rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
        · rw [map_neg_eq_map]
          refine (seminorm_sum_le K_a [] α Finset.univ _).trans
            (Finset.sum_le_sum fun j _ ↦ Symbol.seminorm_inclusion_le _ K_a [] α _)
      calc ∑ α ∈ t₀, Symbol.seminorm K_a [] α a'
          ≤ ∑ α ∈ t₀, (c * Symbol.seminorm K_a [] α a_inc +
              ∑ j : Fin n, Symbol.seminorm K_a [] α
                ((freqInnerSymbol (eVec j)).comp ((freqInnerSymbol (eVec j)).comp a))) :=
            Finset.sum_le_sum ha'_term
        _ = c * ∑ α ∈ t₀, Symbol.seminorm K_a [] α a_inc +
              ∑ j : Fin n, ∑ α ∈ t₀, Symbol.seminorm K_a [] α
                ((freqInnerSymbol (eVec j)).comp ((freqInnerSymbol (eVec j)).comp a)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm]
        _ ≤ c * S_a + ∑ j : Fin n, Cc₂ j * (Cc₂' j * S_a) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (hs_inc t₀ ?_) (by positivity))
              (Finset.sum_le_sum fun j _ ↦ ?_)
            · exact Finset.Subset.trans Finset.subset_union_left
                (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
            · refine (hbc₂ j ((freqInnerSymbol (eVec j)).comp a)).trans
                (mul_le_mul_of_nonneg_left ((hbc₂' j a).trans
                  (mul_le_mul_of_nonneg_left (hsub (tc₂' j) ?_) (hCc₂'0 j))) (hCc₂0 j))
              exact Finset.Subset.trans (Finset.subset_biUnion_of_mem tc₂' (Finset.mem_univ j))
                (Finset.Subset.trans Finset.subset_union_right
                  (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))
        _ = (c + ∑ j : Fin n, Cc₂ j * Cc₂' j) * S_a := by
            simp_rw [← mul_assoc, ← Finset.sum_mul, add_mul]
    have hQeq := quantizeSchwartzValue_smulLeftCLM_laplacianResolvent a ψ u
    dsimp only at hQeq
    obtain ⟨ha'_suppC, hb0w⟩ := hb₀ a' ha'_supp w
    choose ha₁_suppC hb1w using fun j ↦ hb₁ j (a₁ j) (ha₁_supp j) w
    choose ha₂_suppC hb2w using fun j ↦ hb₂ j a_inc ha_inc_supp w
    have hmemQ := ha_supp.memLp_quantizeSchwartzValue
      (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) 2
    have hmem' := ha'_suppC.memLp_quantizeSchwartzValue
      (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) w) 2
    have hmem₁ : ∀ j, MemLp (quantizeSchwartzValue (a₁ j).coefficient
        (SchwartzMap.smulLeftCLM ℂ
          ((∂_{eVec j} ψ : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w)) 2 volume :=
      fun j ↦ (ha₁_suppC j).memLp_quantizeSchwartzValue _ 2
    have hmem₂ : ∀ j, MemLp (quantizeSchwartzValue a_inc.coefficient
        (SchwartzMap.smulLeftCLM ℂ
          ((∂_{eVec j} (∂_{eVec j} ψ) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w))
        2 volume := fun j ↦ (ha₂_suppC j).memLp_quantizeSchwartzValue _ 2
    have hLp_eq : hmemQ.toLp _ =
        hmem'.toLp _ +
        ∑ j : Fin n, ((2 : ℂ) • (hmem₁ j).toLp _ - (hmem₂ j).toLp _) := by
      refine Lp.ext ?_
      filter_upwards [hmemQ.coeFn_toLp, Lp.coeFn_add (hmem'.toLp _) _, hmem'.coeFn_toLp,
        lp_coeFn_finset_sum Finset.univ fun j : Fin n ↦
          (2 : ℂ) • (hmem₁ j).toLp _ - (hmem₂ j).toLp _,
        ae_all_iff.mpr fun j ↦ Lp.coeFn_sub ((2 : ℂ) • (hmem₁ j).toLp _) ((hmem₂ j).toLp _),
        ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (2 : ℂ) ((hmem₁ j).toLp _),
        ae_all_iff.mpr fun j ↦ (hmem₁ j).coeFn_toLp,
        ae_all_iff.mpr fun j ↦ (hmem₂ j).coeFn_toLp] with
          x hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8
      rw [hx1, hx2, Pi.add_apply, hx3, hx4]
      have hsx : ∀ j : Fin n,
          ((2 : ℂ) • (hmem₁ j).toLp _ - (hmem₂ j).toLp _) x =
          (2 : ℂ) * quantizeSchwartzValue (a₁ j).coefficient
              (SchwartzMap.smulLeftCLM ℂ
                ((∂_{eVec j} ψ : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) w) x -
            quantizeSchwartzValue a_inc.coefficient
              (SchwartzMap.smulLeftCLM ℂ
                ((∂_{eVec j} (∂_{eVec j} ψ) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ)
                w) x :=
        fun j ↦ by simp only [hx5 j, hx6 j, hx7 j, hx8 j, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hsx]
      dsimp only [a', a₁, a_inc, w, c]
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hQeq x
    let nw : ℝ := ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 w‖
    have hnw0 : 0 ≤ nw := norm_nonneg _
    have ht0 : ‖hmem'.toLp _‖ ≤ C₀ * (c + ∑ j : Fin n, Cc₂ j * Cc₂' j) * S_a * nw :=
      (hb0w.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_a' hC₀0) hnw0)).trans_eq
        (by ring)
    have ht1 : ∀ j : Fin n, ‖(2 : ℂ) • (hmem₁ j).toLp _‖ ≤ 2 * C₁ j * Cc₁ j * S_a * nw :=
      fun j ↦ by
      rw [norm_smul, Complex.norm_ofNat]
      refine (mul_le_mul_of_nonneg_left (hb1w j) (by norm_num)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs_a₁ j) (hC₁0 j)) hnw0) (by norm_num)).trans_eq ?_
      ring
    have ht2 : ∀ j : Fin n, ‖(hmem₂ j).toLp _‖ ≤ C₂ j * S_a * nw := fun j ↦ by
      refine (hb2w j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hs_inc (t₂ j) (Finset.Subset.trans (Finset.subset_biUnion_of_mem t₂ (Finset.mem_univ j))
          Finset.subset_union_right)) (hC₂0 j)) hnw0)
    have hnorm_w : ‖hmemQ.toLp _‖ ≤ K_sym * S_a * nw := by
      rw [hLp_eq]
      calc ‖hmem'.toLp _ + ∑ j : Fin n, ((2 : ℂ) • (hmem₁ j).toLp _ - (hmem₂ j).toLp _)‖
          ≤ ‖hmem'.toLp _‖ + ∑ j : Fin n, ‖(2 : ℂ) • (hmem₁ j).toLp _ - (hmem₂ j).toLp _‖ :=
            (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
        _ ≤ C₀ * (c + ∑ j : Fin n, Cc₂ j * Cc₂' j) * S_a * nw +
              ∑ j : Fin n, (2 * C₁ j * Cc₁ j * S_a * nw + C₂ j * S_a * nw) :=
            add_le_add ht0 (Finset.sum_le_sum fun j _ ↦
              (norm_sub_le _ _).trans (add_le_add (ht1 j) (ht2 j)))
        _ = K_sym * S_a * nw := by
            dsimp only [K_sym]
            have hpull : ∑ j : Fin n, C₀ * (Cc₂ j * Cc₂' j) =
                C₀ * ∑ j : Fin n, Cc₂ j * Cc₂' j := (Finset.mul_sum _ _ _).symm
            have hpull1 : ∑ j : Fin n, 2 * C₁ j * Cc₁ j * S_a * nw =
                (∑ j : Fin n, 2 * C₁ j * Cc₁ j) * S_a * nw := by simp_rw [← Finset.sum_mul]
            have hpull2 : ∑ j : Fin n, C₂ j * S_a * nw =
                (∑ j : Fin n, C₂ j) * S_a * nw := by simp_rw [← Finset.sum_mul]
            rw [hpull, Finset.sum_add_distrib, hpull1, hpull2]
            ring
    exact hnorm_w.trans ((mul_le_mul_of_nonneg_left (norm_toBessel_laplacianResolvent_le M u)
      (mul_nonneg hKsym0 hSa0)).trans_eq (by ring))

private lemma norm_inclusion_quantizeSobolev_toLp {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    (a : Symbol n ℂ ℂ m) (ha : a.HasCompactSpatialSupport) (ψ u : 𝓢(CoordinateSpace n, ℂ)) :
    ‖(BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        a.quantizeSobolev ha 0 ∘L BesselPotentialSpace.smulLeftCLM 0 ψ)
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)‖ =
      ‖(ha.memLp_quantizeSchwartzValue
        (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) 2).toLp _‖ := by
  have h1 : BesselPotentialSpace.smulLeftCLM 0 ψ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2
        (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) := by
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  simp only [ContinuousLinearMap.comp_apply, h1]
  set w := BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m)
    (a.quantizeSobolev ha 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2
      (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u)))
  have hf := ha.memLp_quantizeSchwartzValue
    (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) 2
  have hw_lp : w.toLp =ᵐ[volume]
      quantizeSchwartzValue a.coefficient
        (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) := by
    have hdistr : (w.toLp : 𝓢'(CoordinateSpace n, ℂ)) = (hf.toLp _ : 𝓢'(CoordinateSpace n, ℂ)) := by
      ext φ; have h := w.bessel_toDistr_eq_toLp
      rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] at h
      rw [← h, BesselPotentialSpace.toDistr_inclusion,
        Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
        Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp only [hx, smul_eq_mul])
    exact (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure (CoordinateSpace n))) (p := 2))
      (by simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using hdistr)
      ▸ hf.coeFn_toLp)
  rw [← BesselPotentialSpace.norm_toLp_eq]
  exact congrArg norm (Lp.ext (hw_lp.trans hf.coeFn_toLp.symm))

/-- Quantitative $H^{-M} \to H^0$ factorization and norm bound for `Op_0(a) ∘ M_ψ` when `m ≤ 0` and
the compact spatial supports `K_a` and `K_ψ` are separated by `δ > 0`. -/
theorem exists_isRightSmoothingH0Op_disjoint_support {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    (K_a K_ψ : Compacts (CoordinateSpace n)) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ∈ K_a, ∀ y ∈ K_ψ, δ ≤ ‖x - y‖)
    (ψ : 𝓢(CoordinateSpace n, ℂ)) (hψ : ∀ y ∉ K_ψ, ψ y = 0) (M : ℕ) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n ℂ ℂ m) (ha : a.HasCompactSpatialSupport),
        (∀ x ∉ K_a, ∀ ξ, a.coefficient (x, ξ) = 0) →
        ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
              a.quantizeSobolev ha 0 ∘L BesselPotentialSpace.smulLeftCLM 0 ψ =
            R_M ∘L BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_M‖ ≤ C * ∑ α ∈ t, Symbol.seminorm K_a [] α a := by
  obtain ⟨t, C, hC0, hbound⟩ :=
    exists_norm_toLp_quantizeSchwartzValue_smulLeftCLM_le M m K_a K_ψ δ hδ hdist ψ hψ
  refine ⟨t, C, hC0, fun a ha haK ↦ ?_⟩
  let T : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
      a.quantizeSobolev ha 0 ∘L BesselPotentialSpace.smulLeftCLM 0 ψ
  let ι₀ := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) 0 2
  let ιM := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) (-(M : ℝ)) 2
  have hS0 : 0 ≤ ∑ α ∈ t, Symbol.seminorm K_a [] α a :=
    Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hT_le : ∀ u : 𝓢(CoordinateSpace n, ℂ),
      ‖T (ι₀ u)‖ ≤ (C * ∑ α ∈ t, Symbol.seminorm K_a [] α a) * ‖ιM u‖ := fun u ↦ by
    rw [norm_inclusion_quantizeSobolev_toLp hm a ha ψ u]
    obtain ⟨ha', hb⟩ := hbound a haK u
    exact hb.trans_eq (by congr 1)
  let R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    (T.toLinearMap.comp ι₀.toLinearMap).extendOfNorm ιM.toLinearMap
  have hp2 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine ⟨R_M, BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top
    fun u ↦ ?_, ?_⟩
  · simp only [ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    exact (LinearMap.extendOfNorm_eq (f := T.toLinearMap.comp ι₀.toLinearMap)
      (e := ιM.toLinearMap)
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (-(M : ℝ)) ENNReal.ofNat_ne_top)
      ⟨C * ∑ α ∈ t, Symbol.seminorm K_a [] α a, hT_le⟩ u).symm
  · exact LinearMap.opNorm_extendOfNorm_le
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (-(M : ℝ)) ENNReal.ofNat_ne_top)
      (mul_nonneg hC0 hS0) hT_le

/-- If `a : Symbol n ℂ ℂ m` (`m ≤ 0`) and `ψ : 𝓢(CoordinateSpace n, ℂ)` have disjoint compact
spatial supports separated by `δ > 0`, then `Op_0(a) ∘ M_ψ` is right-smoothing on `H⁰`. -/
theorem isRightSmoothingH0Op_disjoint_support {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    (K_a K_ψ : Compacts (CoordinateSpace n)) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ∈ K_a, ∀ y ∈ K_ψ, δ ≤ ‖x - y‖)
    (ψ : 𝓢(CoordinateSpace n, ℂ)) (hψ : ∀ y ∉ K_ψ, ψ y = 0)
    (a : Symbol n ℂ ℂ m) (ha : a.HasCompactSpatialSupport)
    (haK : ∀ x ∉ K_a, ∀ ξ, a.coefficient (x, ξ) = 0) :
    IsRightSmoothingH0Op
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        a.quantizeSobolev ha 0 ∘L BesselPotentialSpace.smulLeftCLM 0 ψ) :=
  (isRightSmoothingH0Op_iff _).2 fun M ↦
    let ⟨_, _, _, h⟩ := exists_isRightSmoothingH0Op_disjoint_support hm K_a K_ψ hδ hdist ψ hψ M
    let ⟨R_M, hR_M, _⟩ := h a ha haK
    ⟨R_M, hR_M⟩

end DisjointSupportBounds

end Papers.arxiv_2605_20004
