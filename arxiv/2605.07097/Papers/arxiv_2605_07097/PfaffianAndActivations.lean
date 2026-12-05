module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07097.Defs
public import PaperLib.Analysis.AnalyticOMinimality.PfaffianChain
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Pfaffian Functions and Polynomial / Affine / Convolutional / Residual Layers

Formalizes Appendix A.1 (`Pfaffian Functions: A Smooth Tame Class`) and the polynomial / affine /
convolutional / residual block results of Section 4.1 (`prop:polynomial_maps_definable` through
`cor:residual_gated_polynomial_blocks`) and Appendix B.3 of Kratsios, Cousins, Sáez de Ocáriz
Borde, Kim, and Brugiapaglia (`arXiv:2605.07097v1`).

## Main declarations

- **Pfaffian chains, format `(q, D, d)`, and elementary / bounded-sine witnesses**:
  `IsNonemptyOpenDomain`, `contDiffOn_top_of_isPfaffianFun`,
  `isDefinableFun_pfaffianClosureMin_of_isPfaffianFunOfFormat`,
  `isDefinableFun_pfaffianClosure_of_isPfaffianFun`,
  `isDefinableMap_pfaffianClosureMin_of_isPfaffianMapOfFormat`,
  `isPfaffianFunOfFormat_exp_scaled`, `isPfaffianFunOfFormat_log_abs`,
  `isPfaffianFunOfFormat_arctan`, `isPfaffianFunOfFormat_rpow_rat`,
  `isPfaffianFunOfFormat_algebraic_branch_of_bezout`,
  `exists_discriminant_and_isPfaffianFun_algebraic_branch`,
  `not_isPfaffianFun_univ_sin`, `isPfaffianFunOfFormat_sin_affine_of_mem_Ioo`,
  `exists_isPfaffianFunOfFormat_bounded_sin_three`, `isPfaffianFun_sin_Ioo`.
- **Polynomial maps, affine/convolutional layers, and residual/gated blocks**:
  `IsPolynomialMap`, `mapGraph`, `polynomial_map_definable`,
  `vecMatrix`, `unvecMatrix`, `affineLayerEval`, `affineLayerParamEval`, `affineLayerMap`,
  `affineLayerGate`, `affine_layer_definable`, `isDefinableIn_affineLayerGate`,
  `convLayerEval`, `convLayerParamEval`, `convLayerMap`, `convLayerGate`, `conv_layer_definable`,
  `residualBlock`, `gatedResidualBlock`, `residual_and_gated_polynomial_blocks_definable`.

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - `\label{def:pfaffian_chain}` (`L1135-1153`), `\label{defn:PfaffianFunctionFormat}`
    (`L1155-1177`): `IsNonemptyOpenDomain`, `contDiffOn_top_of_isPfaffianFun`,
    `isDefinableFun_pfaffianClosureMin_of_isPfaffianFunOfFormat`,
    `isDefinableFun_pfaffianClosure_of_isPfaffianFun`,
    `isDefinableMap_pfaffianClosureMin_of_isPfaffianMapOfFormat`.
  - `\label{ex:Pfaffians}` (`L1181-1184`): `isPfaffianFunOfFormat_exp_scaled`,
    `isPfaffianFunOfFormat_log_abs`, `isPfaffianFunOfFormat_arctan`,
    `isPfaffianFunOfFormat_rpow_rat`, `isPfaffianFunOfFormat_algebraic_branch_of_bezout`,
    `exists_discriminant_and_isPfaffianFun_algebraic_branch`.
  - `\label{ex:bounded_sine_pfaffian}` (`L1186-1283`): `not_isPfaffianFun_univ_sin`,
    `isPfaffianFunOfFormat_sin_affine_of_mem_Ioo`,
    `exists_isPfaffianFunOfFormat_bounded_sin_three`, `isPfaffianFun_sin_Ioo`.
  - `\label{prop:polynomial_maps_definable}` (`L613-620`, proof `L1892-1910`):
    `IsPolynomialMap`, `mapGraph`, `polynomial_map_definable`.
  - `\label{cor:linear_affine_layers_definable}` (`L622-626`, proof `L1912-1920`):
    `affineLayerEval`, `affineLayerParamEval`, `affineLayerMap`, `affine_layer_definable`.
  - `\label{cor:convolutional_layers_definable}` (`L628-639`, proof `L1922-1932`):
    `convLayerEval`, `convLayerParamEval`, `convLayerMap`, `conv_layer_definable`.
  - `\label{cor:residual_gated_polynomial_blocks}` (`L644-650`, proof `L1934-1964`):
    `residualBlock`, `gatedResidualBlock`, `residual_and_gated_polynomial_blocks_definable`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open Set Finset Function Filter Topology
open Real (OMinimalStructure)
open scoped Matrix

/-! ### 1. Pfaffian Chains, Format `(q, D, d)`, Elementary Examples, and Bounded Sine -/

/-- A subset `U ⊆ Fin n → ℝ` is a *nonempty open domain* if `U` is nonempty and open. -/
def IsNonemptyOpenDomain {n : ℕ} (U : Set (Fin n → ℝ)) : Prop :=
  U.Nonempty ∧ IsOpen U

/-- Defining equation for `IsNonemptyOpenDomain`. -/
lemma isNonemptyOpenDomain_def {n : ℕ} (U : Set (Fin n → ℝ)) :
    IsNonemptyOpenDomain U = (U.Nonempty ∧ IsOpen U) := by rfl

/-- Unfolding characterization of `IsNonemptyOpenDomain`. -/
@[simp]
theorem isNonemptyOpenDomain_iff {n : ℕ} {U : Set (Fin n → ℝ)} :
    IsNonemptyOpenDomain U ↔ U.Nonempty ∧ IsOpen U := by rfl

/-- Every Pfaffian function on `U` is smooth (`C^∞`) on `U`. -/
theorem contDiffOn_top_of_isPfaffianFun {n : ℕ} {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg : Real.IsPfaffianFun U g) : ContDiffOn ℝ (⊤ : ℕ∞) g U := by
  obtain ⟨_, _, _, hg'⟩ := Real.isPfaffianFun_iff.mp hg
  exact hg'.contDiffOn

/-- Every Pfaffian function of format `(q, D, d)` on an `S`-definable open domain `U` is definable
in Speissegger's minimal Pfaffian closure `Real.pfaffianClosureMin S`. -/
theorem isDefinableFun_pfaffianClosureMin_of_isPfaffianFunOfFormat {S : OMinimalStructure}
    {n q D d : ℕ} {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hU : S.IsDefinable U) (hg : Real.IsPfaffianFunOfFormat q D d U g) :
    (Real.pfaffianClosureMin S).IsDefinableFun U g :=
  Real.isDefinableFun_pfaffianClosureMin_of_isPfaffianFun hU
    (Real.isPfaffianFun_iff.mpr ⟨q, D, d, hg⟩)

/-- Every Pfaffian function on a semialgebraic open domain `U ⊆ Fin n → ℝ` is definable in the
Pfaffian closure of the real field `Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure`. -/
theorem isDefinableFun_pfaffianClosure_of_isPfaffianFun {n : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hU : TauCeti.IsSemialgebraic U) (hg : Real.IsPfaffianFun U g) :
    (Real.pfaffianClosureMin Real.semialgebraicOMinimalStructure).IsDefinableFun U g :=
  Real.isDefinableFun_pfaffianClosureMin_of_isPfaffianFun
    (Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr hU) hg

/-- Every vector-valued Pfaffian map of format `(q, D, d)` on an `S`-definable open domain `U` is
definable in `Real.pfaffianClosureMin S`. -/
theorem isDefinableMap_pfaffianClosureMin_of_isPfaffianMapOfFormat {S : OMinimalStructure}
    {n m q D d : ℕ} {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin m → ℝ)}
    (hU : S.IsDefinable U) (hF : Real.IsPfaffianMapOfFormat q D d U F) :
    (Real.pfaffianClosureMin S).IsDefinableMap U F := by
  obtain ⟨_, hFk⟩ := Real.isPfaffianMapOfFormat_iff.mp hF
  exact ⟨isDefinable_of_le (le_pfaffianClosureMin S) hU,
    fun k ↦ isDefinableFun_pfaffianClosureMin_of_isPfaffianFunOfFormat hU (hFk k)⟩

/-! #### Internal Polynomial Degree and Calculus Helpers -/

private lemma td_C_le {σ : Type*} (c : ℝ) (d : ℕ) :
    (MvPolynomial.C c : MvPolynomial σ ℝ).totalDegree ≤ d := by
  simp [MvPolynomial.totalDegree_C]

private lemma td_X_le {σ : Type*} (s : σ) :
    (MvPolynomial.X s : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  le_of_eq (MvPolynomial.totalDegree_X s)

private lemma td_add_le {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

private lemma td_mul_le {σ : Type*} {p q : MvPolynomial σ ℝ} {d₁ d₂ : ℕ}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    (p * q).totalDegree ≤ d₁ + d₂ :=
  (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)

private lemma td_neg_le {σ : Type*} {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) : (-p).totalDegree ≤ d := by
  rw [show -p = MvPolynomial.C (-1 : ℝ) * p by simp]
  simpa using td_mul_le (td_C_le (-1 : ℝ) 0) hp

private lemma td_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d :=
  sub_eq_add_neg p q ▸ td_add_le hp (td_neg_le hq)

private lemma td_pow_le {σ : Type*} {p : MvPolynomial σ ℝ} (k : ℕ) {d : ℕ}
    (hp : p.totalDegree ≤ d) : (p ^ k).totalDegree ≤ k * d :=
  (MvPolynomial.totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private lemma td_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact td_add_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isPfaffianFunOfFormat_congr {n q D d : ℕ} {U : Set (Fin n → ℝ)}
    {g₁ g₂ : (Fin n → ℝ) → ℝ} (hg : Real.IsPfaffianFunOfFormat q D d U g₁)
    (heq : ∀ x ∈ U, g₁ x = g₂ x) : Real.IsPfaffianFunOfFormat q D d U g₂ := by
  obtain ⟨f, hf, Q, hQdeg, hQ⟩ := Real.isPfaffianFunOfFormat_iff.mp hg
  exact Real.isPfaffianFunOfFormat_iff.mpr
    ⟨f, hf, Q, hQdeg, fun x hx ↦ (heq x hx).symm.trans (hQ x hx)⟩

private lemma analyticAt_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    AnalyticAt ℝ (fun y : Fin n → ℝ ↦ y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).analyticAt x

private lemma analyticAt_mvPolynomial_eval {σ : Type*} {n : ℕ} {x : Fin n → ℝ}
    {v : (Fin n → ℝ) → σ → ℝ} (hv : ∀ s : σ, AnalyticAt ℝ (fun y ↦ v y s) x)
    (P : MvPolynomial σ ℝ) :
    AnalyticAt ℝ (fun y ↦ MvPolynomial.eval (v y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (analyticAt_const (v := c))
  | add p₁ p₂ ih₁ ih₂ => exact (ih₁.add ih₂).congr (Eventually.of_forall fun _ ↦ by simp)
  | mul_X p s ih => exact (ih.mul (hv s)).congr (Eventually.of_forall fun _ ↦ by simp)

private lemma hasDerivAt_mvPolynomial_eval_comp {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) {v : ℝ → σ → ℝ} {dv : σ → ℝ} {t₀ : ℝ}
    (hv : ∀ s : σ, HasDerivAt (fun t ↦ v t s) (dv s) t₀) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (v t) P)
      (∑ s : σ, MvPolynomial.eval (v t₀) (MvPolynomial.pderiv s P) * dv s) t₀ := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.pderiv_C] using hasDerivAt_const t₀ c
  | add p₁ p₂ ih₁ ih₂ =>
    refine ((ih₁.add ih₂).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_add, add_mul]
  | mul_X p r ih =>
    refine ((ih.mul (hv r)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
    have hsplit : ∀ s : σ,
        MvPolynomial.eval (v t₀) (MvPolynomial.pderiv s (p * MvPolynomial.X r)) * dv s =
          (MvPolynomial.eval (v t₀) (MvPolynomial.pderiv s p) * dv s) * v t₀ r +
            if s = r then MvPolynomial.eval (v t₀) p * dv r else 0 := by
      intro s; rw [MvPolynomial.pderiv_mul]
      by_cases hsr : s = r
      · subst hsr; simp; ring
      · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hsr), hsr]; ring
    symm; simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]; simp

private lemma totalDegree_pderiv_le {σ : Type*} (s : σ) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.pderiv s P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hm' : m + Finsupp.single s 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; simp [h0] at hm
  have hle : m.sum (fun _ e ↦ e) ≤ (m + Finsupp.single s 1).sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact Nat.le_add_right _ _
  exact hle.trans (MvPolynomial.le_totalDegree hm')

/-! #### Elementary Pfaffian Witnesses: `exp`, `log |·|`, `arctan`, `rpow`, Algebraic Branches -/

/-- For every `β : ℝ`, the scaled exponential `x ↦ Real.exp (β * x 0)` on `ℝ` is Pfaffian of format
`(1, 1, 1)`. -/
theorem isPfaffianFunOfFormat_exp_scaled (β : ℝ) :
    Real.IsPfaffianFunOfFormat 1 1 1 (Set.univ : Set (Fin 1 → ℝ))
      (fun x ↦ Real.exp (β * x 0)) :=
  Real.isPfaffianFunOfFormat_exp_const_mul β

/-- The log-modulus function `x ↦ Real.log |x 0|` on `{x : Fin 1 → ℝ | x 0 ≠ 0}` is Pfaffian of
format `(2, 2, 1)`. -/
theorem isPfaffianFunOfFormat_log_abs :
    Real.IsPfaffianFunOfFormat 2 2 1 {x : Fin 1 → ℝ | x 0 ≠ 0}
      (fun x ↦ Real.log |x 0|) := by
  let U : Set (Fin 1 → ℝ) := {x | x 0 ≠ 0}
  have hUo : IsOpen U := isOpen_ne.preimage (continuous_apply 0)
  let f : Fin 2 → (Fin 1 → ℝ) → ℝ := ![fun x ↦ (x 0)⁻¹, fun x ↦ Real.log |x 0|]
  have hf0_an : AnalyticOnNhd ℝ (f 0) U := fun x hx ↦
    ((analyticAt_coord 0 x).inv hx).congr (Eventually.of_forall fun _ ↦ rfl)
  have hf1_an : AnalyticOnNhd ℝ (f 1) U := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hneg_coord : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ -y 0) x := (analyticAt_coord 0 x).neg
      refine ((analyticAt_id.log (neg_pos.mpr hneg)).comp_of_eq (x := x) hneg_coord rfl).congr ?_
      filter_upwards [(isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hneg] with y hy
      simp [f]
    · refine ((analyticAt_id.log hpos).comp_of_eq (x := x) (analyticAt_coord 0 x) rfl).congr ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hpos] with y hy
      simp [f]
  rw [Real.isPfaffianFunOfFormat_iff]
  refine ⟨f, Real.isPfaffianChain_iff.mpr
    ⟨hUo, fun i ↦ by fin_cases i <;> [exact hf0_an; exact hf1_an], fun i j ↦ ?_⟩,
    MvPolynomial.X (Sum.inr 1), td_X_le _, fun x _ ↦ by simp [f]⟩
  rw [Subsingleton.elim j 0]
  fin_cases i
  · refine ⟨-(MvPolynomial.X (Sum.inr 0)) ^ 2, td_neg_le (td_pow_le 2 (td_X_le _)), fun x hx ↦ ?_⟩
    change HasDerivAt (fun t : ℝ ↦ (t)⁻¹) _ (x 0)
    exact (hasDerivAt_inv hx).congr_deriv (by simp [f, sq])
  · refine ⟨MvPolynomial.X (Sum.inr 0), (td_X_le _).trans (by decide), fun x hx ↦ ?_⟩
    change HasDerivAt (fun t : ℝ ↦ Real.log |t|) _ (x 0)
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hev : (fun t : ℝ ↦ Real.log |t|) =ᶠ[𝓝 (x 0)] fun t ↦ Real.log (-t) := by
        filter_upwards [eventually_lt_nhds hneg] with t ht
        rw [abs_of_neg ht]
      have hd : HasDerivAt (fun t : ℝ ↦ Real.log (-t)) ((x 0)⁻¹) (x 0) :=
        ((Real.hasDerivAt_log (neg_pos.mpr hneg).ne').comp (x 0)
          (hasDerivAt_neg (x 0))).congr_deriv (by field_simp [hneg.ne'])
      exact (hd.congr_of_eventuallyEq hev).congr_deriv (by simp [f])
    · have hev : (fun t : ℝ ↦ Real.log |t|) =ᶠ[𝓝 (x 0)] Real.log := by
        filter_upwards [eventually_gt_nhds hpos] with t ht
        rw [abs_of_pos ht]
      exact ((Real.hasDerivAt_log hpos.ne').congr_of_eventuallyEq hev).congr_deriv (by simp [f])

private lemma analyticAt_real_tan {y : ℝ} (hy : Real.cos y ≠ 0) : AnalyticAt ℝ Real.tan y :=
  (Real.analyticAt_sin.mul (Real.analyticAt_cos.inv hy)).congr
    (Eventually.of_forall fun t ↦ by
      change Real.sin t * (Real.cos t)⁻¹ = Real.tan t
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv])

private lemma analyticAt_real_arctan (x : ℝ) : AnalyticAt ℝ Real.arctan x := by
  let y : ℝ := Real.arctan x
  have hy_mem : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  have hcos_pos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo hy_mem
  have htan_deriv : deriv Real.tan y ≠ 0 := by
    rw [(Real.hasDerivAt_tan hcos_pos.ne').deriv]; positivity
  have hcomp_id : (Real.arctan ∘ Real.tan) =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hy_mem] with t ht
    exact Real.arctan_tan ht.1 ht.2
  have harctan_tan : AnalyticAt ℝ Real.arctan (Real.tan y) :=
    (analyticAt_comp_iff_of_deriv_ne_zero (analyticAt_real_tan hcos_pos.ne') htan_deriv).mp
      (analyticAt_id.congr hcomp_id.symm)
  rwa [Real.tan_arctan] at harctan_tan

/-- The arctangent function `x ↦ Real.arctan (x 0)` on `ℝ` is Pfaffian of format `(2, 3, 1)`. -/
theorem isPfaffianFunOfFormat_arctan :
    Real.IsPfaffianFunOfFormat 2 3 1 (Set.univ : Set (Fin 1 → ℝ))
      (fun x ↦ Real.arctan (x 0)) := by
  let f : Fin 2 → (Fin 1 → ℝ) → ℝ := ![fun x ↦ (1 + x 0 ^ 2)⁻¹, fun x ↦ Real.arctan (x 0)]
  have hden_pos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun _ ↦ by positivity
  have hf0_an : AnalyticOnNhd ℝ (f 0) Set.univ := fun x _ ↦
    (((analyticAt_const (v := (1 : ℝ))).add ((analyticAt_coord 0 x).pow 2)).inv
      (hden_pos (x 0)).ne').congr (Eventually.of_forall fun _ ↦ rfl)
  have hf1_an : AnalyticOnNhd ℝ (f 1) Set.univ := fun x _ ↦
    ((analyticAt_real_arctan (x 0)).comp_of_eq (x := x) (analyticAt_coord 0 x) rfl).congr
      (Eventually.of_forall fun _ ↦ rfl)
  rw [Real.isPfaffianFunOfFormat_iff]
  refine ⟨f, Real.isPfaffianChain_iff.mpr
    ⟨isOpen_univ, fun i ↦ by fin_cases i <;> [exact hf0_an; exact hf1_an], fun i j ↦ ?_⟩,
    MvPolynomial.X (Sum.inr 1), td_X_le _, fun x _ ↦ by simp [f]⟩
  rw [Subsingleton.elim j 0]
  fin_cases i
  · refine ⟨MvPolynomial.C (-2 : ℝ) * MvPolynomial.X (Sum.inl 0) *
        (MvPolynomial.X (Sum.inr 0)) ^ 2,
      td_mul_le (td_mul_le (td_C_le _ 0) (td_X_le _)) (td_pow_le 2 (td_X_le _)), fun x _ ↦ ?_⟩
    change HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) _ (x 0)
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x 0) (x 0) := by
      simpa using (hasDerivAt_pow 2 (x 0)).const_add 1
    refine (hd.inv (hden_pos (x 0)).ne').congr_deriv ?_
    have h0 (h : (0 : Fin 1).val < 2) : f ⟨(0 : Fin 1).val, h⟩ x = f 0 x := rfl
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, map_pow, h0]
    change -(2 * x 0) / (1 + x 0 ^ 2) ^ 2 = -2 * x 0 * f 0 x ^ 2
    simp only [f, Matrix.cons_val_zero]; field_simp [(hden_pos (x 0)).ne']
  · refine ⟨MvPolynomial.X (Sum.inr 0), (td_X_le _).trans (by decide), fun x _ ↦ ?_⟩
    change HasDerivAt Real.arctan _ (x 0)
    exact (Real.hasDerivAt_arctan (x 0)).congr_deriv (by simp [f, one_div])

/-- For every rational exponent `q : ℚ`, the power function `x ↦ (x 0) ^ (q : ℝ)` on
`{x : Fin 1 → ℝ | 0 < x 0}` is Pfaffian of format `(2, 2, 1)`. -/
theorem isPfaffianFunOfFormat_rpow_rat (q : ℚ) :
    Real.IsPfaffianFunOfFormat 2 2 1 {x : Fin 1 → ℝ | 0 < x 0}
      (fun x ↦ (x 0) ^ (q : ℝ)) := by
  let U : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  let f : Fin 2 → (Fin 1 → ℝ) → ℝ := ![fun x ↦ (x 0)⁻¹, fun x ↦ (x 0) ^ (q : ℝ)]
  have hf0_an : AnalyticOnNhd ℝ (f 0) U := fun x hx ↦
    ((analyticAt_coord 0 x).inv hx.ne').congr (Eventually.of_forall fun _ ↦ rfl)
  have hf1_an : AnalyticOnNhd ℝ (f 1) U := by
    intro x hx
    have hlog : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ Real.log (y 0)) x :=
      ((analyticAt_id.log hx).comp_of_eq (x := x) (analyticAt_coord 0 x) rfl).congr
        (Eventually.of_forall fun _ ↦ rfl)
    refine (hlog.mul (analyticAt_const (v := (q : ℝ)))).rexp.congr ?_
    filter_upwards [hUo.mem_nhds hx] with y hy
    exact (Real.rpow_def_of_pos hy (q : ℝ)).symm
  rw [Real.isPfaffianFunOfFormat_iff]
  refine ⟨f, Real.isPfaffianChain_iff.mpr
    ⟨hUo, fun i ↦ by fin_cases i <;> [exact hf0_an; exact hf1_an], fun i j ↦ ?_⟩,
    MvPolynomial.X (Sum.inr 1), td_X_le _, fun x _ ↦ by simp [f]⟩
  rw [Subsingleton.elim j 0]
  fin_cases i
  · refine ⟨-(MvPolynomial.X (Sum.inr 0)) ^ 2, td_neg_le (td_pow_le 2 (td_X_le _)), fun x hx ↦ ?_⟩
    change HasDerivAt Inv.inv _ (x 0)
    exact (hasDerivAt_inv hx.ne').congr_deriv (by simp [f, sq])
  · refine ⟨MvPolynomial.C (q : ℝ) * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1),
      td_mul_le (td_mul_le (td_C_le _ 0) (td_X_le _)) (td_X_le _), fun x hx ↦ ?_⟩
    change HasDerivAt (fun t : ℝ ↦ t ^ (q : ℝ)) _ (x 0)
    refine (Real.hasDerivAt_rpow_const (p := (q : ℝ)) (Or.inl hx.ne')).congr_deriv ?_
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
    change (q : ℝ) * x 0 ^ ((q : ℝ) - 1) = (q : ℝ) * f 0 x * f 1 x
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.rpow_sub hx, Real.rpow_one]; ring

/-- Any real-analytic branch `g : (Fin n → ℝ) → ℝ` of `F(x, g(x)) = 0` on an open set `U` where a
polynomial Bézout / resultant identity `A * F + B * ∂_Y F = Δ(X)` satisfies `Δ(x) ≠ 0` is Pfaffian
of format `(2, max (Δ.totalDegree + 2) (F.totalDegree + B.totalDegree + 1), 1)`. -/
theorem isPfaffianFunOfFormat_algebraic_branch_of_bezout {n : ℕ} {U : Set (Fin n → ℝ)}
    (hUo : IsOpen U) (F A B : MvPolynomial (Fin n ⊕ Fin 1) ℝ) (Δ : MvPolynomial (Fin n) ℝ)
    (hBezout : A * F + B * MvPolynomial.pderiv (Sum.inr 0) F = MvPolynomial.rename Sum.inl Δ)
    (hΔ : ∀ x ∈ U, MvPolynomial.eval x Δ ≠ 0)
    {g : (Fin n → ℝ) → ℝ} (hg_an : AnalyticOnNhd ℝ g U)
    (hg_zero : ∀ x ∈ U, MvPolynomial.eval (Sum.elim x ![g x]) F = 0) :
    Real.IsPfaffianFunOfFormat 2
      (max (Δ.totalDegree + 2) (F.totalDegree + B.totalDegree + 1)) 1 U g := by
  let f : Fin 2 → (Fin n → ℝ) → ℝ := ![fun x ↦ (MvPolynomial.eval x Δ)⁻¹, g]
  have hf0_an : AnalyticOnNhd ℝ (f 0) U := fun x hx ↦
    ((analyticAt_mvPolynomial_eval (fun j ↦ analyticAt_coord j x) Δ).inv (hΔ x hx)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  rw [Real.isPfaffianFunOfFormat_iff]
  refine ⟨f, Real.isPfaffianChain_iff.mpr
    ⟨hUo, fun i ↦ by fin_cases i <;> [exact hf0_an; exact hg_an], fun i j ↦ ?_⟩,
    MvPolynomial.X (Sum.inr 1), td_X_le _, fun x _ ↦ by simp [f]⟩
  fin_cases i
  · let P₀ : MvPolynomial (Fin n ⊕ Fin 1) ℝ :=
      -(MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j Δ) * (MvPolynomial.X (Sum.inr 0)) ^ 2)
    refine ⟨P₀, (td_neg_le (td_mul_le
      ((MvPolynomial.totalDegree_rename_le Sum.inl _).trans (totalDegree_pderiv_le j Δ))
      (td_pow_le 2 (td_X_le _)))).trans (le_max_left _ _), fun x hx ↦ ?_⟩
    have hΔ_d : HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (Function.update x j t) Δ)
        (MvPolynomial.eval x (MvPolynomial.pderiv j Δ)) (x j) := by
      simpa [Function.update_eq_self] using MvPolynomial.hasDerivAt_eval_update Δ x j (x j)
    change HasDerivAt (fun t : ℝ ↦ (MvPolynomial.eval (Function.update x j t) Δ)⁻¹) _ (x j)
    refine (hΔ_d.inv (by simpa [Function.update_eq_self] using hΔ x hx)).congr_deriv ?_
    have hsum (u : Fin 1 → ℝ) : (Sum.elim x u ∘ Sum.inl) = x := rfl
    simp only [Function.update_eq_self, P₀, map_neg, map_mul, map_pow,
      MvPolynomial.eval_rename, MvPolynomial.eval_X, hsum _]
    change -(MvPolynomial.eval x (MvPolynomial.pderiv j Δ)) / (MvPolynomial.eval x Δ) ^ 2 =
      -(MvPolynomial.eval x (MvPolynomial.pderiv j Δ) * f 0 x ^ 2)
    simp only [f, Matrix.cons_val_zero]; field_simp [hΔ x hx]
  · let ρ : Fin n ⊕ Fin 1 → Fin n ⊕ Fin 2 := Sum.map id (fun _ ↦ 1)
    let P₁ : MvPolynomial (Fin n ⊕ Fin 2) ℝ :=
      -(MvPolynomial.rename ρ (MvPolynomial.pderiv (Sum.inl j) F) *
        MvPolynomial.rename ρ B * MvPolynomial.X (Sum.inr 0))
    refine ⟨P₁, (td_neg_le (td_mul_le (td_mul_le
      ((MvPolynomial.totalDegree_rename_le ρ _).trans (totalDegree_pderiv_le _ F))
      (MvPolynomial.totalDegree_rename_le ρ B)) (td_X_le _))).trans (le_max_right _ _),
      fun x hx ↦ ?_⟩
    have hline_coord : ∀ k : Fin n,
        HasDerivAt (fun t : ℝ ↦ Function.update x j t k)
          ((Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)) k) (x j) := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        rw [show (fun t : ℝ ↦ Function.update x k t k) = fun t ↦ t by
          ext t; exact Function.update_self k t x, Pi.single_eq_same]
        exact (hasDerivAt_id (x k) : HasDerivAt (fun t : ℝ ↦ t) 1 (x k))
      · rw [show (fun t : ℝ ↦ Function.update x j t k) = fun _ ↦ x k by
          ext t; exact Function.update_of_ne hkj t x, Pi.single_eq_of_ne hkj]
        exact hasDerivAt_const (x j) (x k)
    have hline : HasDerivAt (fun t : ℝ ↦ Function.update x j t) (Pi.single j 1) (x j) :=
      hasDerivAt_update x j (x j)
    let dg : ℝ := (fderiv ℝ g x) (Pi.single j 1)
    have hgx_fderiv : HasFDerivAt g (fderiv ℝ g x) (Function.update x j (x j)) := by
      rw [Function.update_eq_self]; exact (hg_an x hx).differentiableAt.hasFDerivAt
    have hg_line : HasDerivAt (fun t : ℝ ↦ g (Function.update x j t)) dg (x j) :=
      hgx_fderiv.comp_hasDerivAt (x j) hline
    let v : ℝ → Fin n ⊕ Fin 1 → ℝ :=
      fun t ↦ Sum.elim (Function.update x j t) ![g (Function.update x j t)]
    let dv : Fin n ⊕ Fin 1 → ℝ := Sum.elim (Pi.single j 1) ![dg]
    have hv_x : v (x j) = Sum.elim x ![g x] := by
      ext s
      cases s with
      | inl k => dsimp [v]; rw [Function.update_eq_self]
      | inr k => fin_cases k; dsimp [v]; rw [Function.update_eq_self]
    have hF_comp := hasDerivAt_mvPolynomial_eval_comp F (v := v) (dv := dv) (t₀ := x j) fun s ↦ by
      cases s with
      | inl k =>
        change HasDerivAt (fun t ↦ Function.update x j t k)
          ((Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)) k) (x j)
        exact hline_coord k
      | inr k =>
        fin_cases k
        change HasDerivAt (fun t ↦ g (Function.update x j t)) dg (x j)
        exact hg_line
    have hF_zero : (fun t ↦ MvPolynomial.eval (v t) F) =ᶠ[𝓝 (x j)] fun _ ↦ 0 := by
      have hcont : Continuous (fun t : ℝ ↦ Function.update x j t) := continuous_pi fun k ↦ by
        by_cases hkj : k = j
        · subst hkj
          rw [show (fun t : ℝ ↦ Function.update x k t k) = fun t ↦ t by
            ext t; exact Function.update_self k t x]
          exact continuous_id
        · rw [show (fun t : ℝ ↦ Function.update x j t k) = fun _ ↦ x k by
            ext t; exact Function.update_of_ne hkj t x]
          exact continuous_const
      filter_upwards [(hUo.preimage hcont).mem_nhds
        (by change Function.update x j (x j) ∈ U; rw [Function.update_eq_self]; exact hx)]
        with t ht using hg_zero _ ht
    have hrel :
        MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inl j) F) +
          MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inr 0) F) * dg = 0 := by
      have heq := hF_comp.unique ((hasDerivAt_const (x j) (0 : ℝ)).congr_of_eventuallyEq hF_zero)
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, hv_x] at heq
      have hsum_inl :
          ∑ k : Fin n,
            MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inl k) F) *
              dv (Sum.inl k) =
          MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inl j) F) := by
        rw [Finset.sum_eq_single j]
        · simp [dv]
        · intro k _ hkj; simp [dv, Pi.single_eq_of_ne hkj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [hsum_inl] at heq; simpa [dv] using heq
    have hB_id :
        MvPolynomial.eval (Sum.elim x ![g x]) B *
          MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inr 0) F) =
        MvPolynomial.eval x Δ := by
      have heval := congrArg (MvPolynomial.eval (Sum.elim x ![g x])) hBezout
      simpa [map_add, map_mul, hg_zero x hx, MvPolynomial.eval_rename] using heval
    have hprod_dg :
        MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inr 0) F) * dg =
          -MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inl j) F) := by
      linarith
    have hdg_eq :
        dg = -(MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inl j) F) *
          MvPolynomial.eval (Sum.elim x ![g x]) B * (MvPolynomial.eval x Δ)⁻¹) := by
      have hmul : MvPolynomial.eval x Δ * dg =
          -(MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inl j) F) *
            MvPolynomial.eval (Sum.elim x ![g x]) B) := by
        calc MvPolynomial.eval x Δ * dg
          _ = MvPolynomial.eval (Sum.elim x ![g x]) B *
                (MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inr 0) F) * dg) :=
              by rw [← hB_id]; ring
          _ = -(MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inl j) F) *
                MvPolynomial.eval (Sum.elim x ![g x]) B) := by rw [hprod_dg]; ring
      calc dg = MvPolynomial.eval x Δ * dg * (MvPolynomial.eval x Δ)⁻¹ := by
            field_simp [hΔ x hx]
        _ = -(MvPolynomial.eval (Sum.elim x ![g x]) (MvPolynomial.pderiv (Sum.inl j) F) *
              MvPolynomial.eval (Sum.elim x ![g x]) B * (MvPolynomial.eval x Δ)⁻¹) := by
            rw [hmul]; ring
    dsimp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine hg_line.congr_deriv ?_
    have hρ_comp :
        (Sum.elim x (fun k : Fin 2 ↦ f ⟨k.val, k.isLt⟩ x) ∘ ρ) = Sum.elim x ![g x] := by
      ext s; cases s with | inl _ => rfl | inr k => fin_cases k; rfl
    simp only [P₁, map_neg, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X,
      Sum.elim_inr, hρ_comp, f]
    exact hdg_eq

/-- For every polynomial `P : Polynomial (MvPolynomial (Fin n) ℝ)` that is coprime with its formal
`Y`-derivative over `FractionRing (MvPolynomial (Fin n) ℝ)`, there exists a nonzero
discriminant/resultant polynomial `Δ : MvPolynomial (Fin n) ℝ` such that every real-analytic
algebraic branch `g` of `P(x)(g(x)) = 0` on any open domain `U ⊆ {x | eval x Δ ≠ 0}` is Pfaffian on
`U`. -/
theorem exists_discriminant_and_isPfaffianFun_algebraic_branch {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) ℝ))
    (hcop : IsCoprime
      (P.map (algebraMap (MvPolynomial (Fin n) ℝ) (FractionRing (MvPolynomial (Fin n) ℝ))))
      (P.derivative.map
        (algebraMap (MvPolynomial (Fin n) ℝ) (FractionRing (MvPolynomial (Fin n) ℝ))))) :
    ∃ Δ : MvPolynomial (Fin n) ℝ, Δ ≠ 0 ∧
      ∀ (U : Set (Fin n → ℝ)), IsOpen U → (∀ x ∈ U, MvPolynomial.eval x Δ ≠ 0) →
        ∀ (g : (Fin n → ℝ) → ℝ), AnalyticOnNhd ℝ g U →
          (∀ x ∈ U, (P.map (MvPolynomial.eval x)).eval (g x) = 0) →
          Real.IsPfaffianFun U g := by
  classical
  let R := MvPolynomial (Fin n) ℝ
  let K := FractionRing R
  obtain ⟨AK, BK, hAB⟩ := hcop
  have hclear : ∀ Q : Polynomial K, ∃ (d : R) (QR : Polynomial R), d ≠ 0 ∧
      Polynomial.C (algebraMap R K d) * Q = QR.map (algebraMap R K) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨dp, pR, hdp, hp⟩ := ihp; obtain ⟨dq, qR, hdq, hq⟩ := ihq
      refine ⟨dp * dq, Polynomial.C dq * pR + Polynomial.C dp * qR, mul_ne_zero hdp hdq, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
      calc Polynomial.C (algebraMap R K dp) * Polynomial.C (algebraMap R K dq) * (p + q)
        _ = Polynomial.C (algebraMap R K dq) * (Polynomial.C (algebraMap R K dp) * p) +
              Polynomial.C (algebraMap R K dp) * (Polynomial.C (algebraMap R K dq) * q) := by ring
        _ = Polynomial.C (algebraMap R K dq) * pR.map (algebraMap R K) +
              Polynomial.C (algebraMap R K dp) * qR.map (algebraMap R K) := by rw [hp, hq]
    | monomial m c =>
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors R) c
      refine ⟨(s : R), Polynomial.monomial m r, nonZeroDivisors.ne_zero s.2, ?_⟩
      rw [Polynomial.map_monomial, ← hrs, Polynomial.C_mul_monomial, mul_comm]
  obtain ⟨dA, AR, hdA, hAR⟩ := hclear AK
  obtain ⟨dB, BR, hdB, hBR⟩ := hclear BK
  let Δ : R := dA * dB
  have hPolyEq :
      (Polynomial.C dB * AR) * P + (Polynomial.C dA * BR) * P.derivative = Polynomial.C Δ := by
    apply Polynomial.map_injective _ (IsFractionRing.injective R K)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← hAR, ← hBR, Δ, map_mul]
    calc Polynomial.C (algebraMap R K dB) * (Polynomial.C (algebraMap R K dA) * AK) *
            P.map (algebraMap R K) +
          Polynomial.C (algebraMap R K dA) * (Polynomial.C (algebraMap R K dB) * BK) *
            P.derivative.map (algebraMap R K)
      _ = Polynomial.C (algebraMap R K dA) * Polynomial.C (algebraMap R K dB) *
            (AK * P.map (algebraMap R K) + BK * P.derivative.map (algebraMap R K)) := by ring
      _ = Polynomial.C (algebraMap R K dA) * Polynomial.C (algebraMap R K dB) := by
          rw [hAB, mul_one]
  let φ : Polynomial R →+* MvPolynomial (Fin n ⊕ Fin 1) ℝ :=
    Polynomial.eval₂RingHom (MvPolynomial.rename Sum.inl).toRingHom (MvPolynomial.X (Sum.inr 0))
  have hφ_C : ∀ r : R, φ (Polynomial.C r) = MvPolynomial.rename Sum.inl r := fun _ ↦ by simp [φ]
  have hφ_X : φ Polynomial.X = MvPolynomial.X (Sum.inr 0) := by simp [φ]
  have hnotMem_inl : ∀ r : R, (Sum.inr 0 : Fin n ⊕ Fin 1) ∉ (MvPolynomial.rename Sum.inl r).vars :=
    fun r hmem ↦ by
      obtain ⟨_, _, hj⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename Sum.inl r hmem)
      cases hj
  have hφ_deriv : ∀ Q : Polynomial R,
      φ Q.derivative = MvPolynomial.pderiv (Sum.inr 0) (φ Q) := fun Q ↦ by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => rw [Polynomial.derivative_add]; simp only [map_add, ihp, ihq]
    | monomial m r =>
      cases m with
      | zero =>
        rw [Polynomial.monomial_zero_left, Polynomial.derivative_C, map_zero, hφ_C,
          MvPolynomial.pderiv_eq_zero_of_notMem_vars (hnotMem_inl r)]
      | succ m =>
        rw [Polynomial.derivative_monomial]
        simp only [Nat.add_sub_cancel]
        have hm : φ (Polynomial.monomial (m + 1) r) =
            MvPolynomial.rename Sum.inl r * (MvPolynomial.X (Sum.inr 0)) ^ (m + 1) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hφ_C, hφ_X]
        have hm' : φ (Polynomial.monomial m (r * (m + 1 : ℕ))) =
            MvPolynomial.rename Sum.inl r * ((m + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin 1) ℝ) *
              (MvPolynomial.X (Sum.inr 0)) ^ m := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hφ_C, hφ_X, map_mul,
            map_natCast]
        rw [hm, hm', MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_eq_zero_of_notMem_vars (hnotMem_inl r),
          zero_mul, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
        simp [mul_assoc, mul_comm, mul_left_comm]
  have hφ_eval : ∀ (Q : Polynomial R) (x : Fin n → ℝ) (y : ℝ),
      MvPolynomial.eval (Sum.elim x ![y]) (φ Q) = (Q.map (MvPolynomial.eval x)).eval y := by
    intro Q x y
    have hcomp : (Sum.elim x ![y] ∘ Sum.inl) = x := rfl
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, Polynomial.map_add, Polynomial.eval_add, ihp, ihq]
    | monomial m r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hφ_C, hφ_X]
      simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        MvPolynomial.eval_rename, hcomp]
  have hBezout :
      φ (Polynomial.C dB * AR) * φ P +
        φ (Polynomial.C dA * BR) * MvPolynomial.pderiv (Sum.inr 0) (φ P) =
        MvPolynomial.rename Sum.inl Δ := by
    rw [← hφ_deriv P, ← map_mul, ← map_mul, ← map_add, hPolyEq, hφ_C]
  refine ⟨Δ, mul_ne_zero hdA hdB, fun U hUo hUΔ g hg_an hg_zero ↦
    Real.isPfaffianFun_iff.mpr ⟨_, _, _,
      isPfaffianFunOfFormat_algebraic_branch_of_bezout hUo (φ P)
        (φ (Polynomial.C dB * AR)) (φ (Polynomial.C dA * BR)) Δ hBezout hUΔ hg_an fun x hx ↦ ?_⟩⟩
  rw [hφ_eval]; exact hg_zero x hx

/-! #### Sinusoidal Functions on Bounded Domains -/

/-- Global sine `x ↦ Real.sin (x 0)` on `ℝ` is not Pfaffian of any finite format. -/
theorem not_isPfaffianFun_univ_sin :
    ¬ Real.IsPfaffianFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ Real.sin (x 0)) :=
  Real.not_isPfaffianFun_univ_sin

private lemma eval_aeval_mvPolynomial {σ : Type*} (v : σ → ℝ) (M : MvPolynomial σ ℝ)
    (p : Polynomial ℝ) :
    MvPolynomial.eval v (Polynomial.aeval M p) = p.eval (MvPolynomial.eval v M) := by
  induction p using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp

private lemma totalDegree_aeval_mvPolynomial_le {σ : Type*} (M : MvPolynomial σ ℝ)
    (p : Polynomial ℝ) :
    (Polynomial.aeval M p).totalDegree ≤ p.natDegree * M.totalDegree := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
  rw [map_sum]
  refine td_sum_le p.support _ (p.natDegree * M.totalDegree) fun m hm ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
  have htd : (MvPolynomial.C (p.coeff m) * M ^ m).totalDegree ≤ m * M.totalDegree := by
    simpa using td_mul_le (td_C_le (p.coeff m) 0) (td_pow_le m le_rfl)
  exact htd.trans (Nat.mul_le_mul_right M.totalDegree (Polynomial.le_natDegree_of_mem_supp m hm))

private lemma natDegree_chebyshev_U_le (m : ℕ) :
    (Polynomial.Chebyshev.U ℝ (m : ℤ)).natDegree ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · rw [Nat.cast_one, Polynomial.Chebyshev.U_one]
      exact Polynomial.natDegree_mul_le.trans (by simp)
    · have hrec :
          Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
            2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) -
              Polynomial.Chebyshev.U ℝ (m : ℤ) := by
        simp [Nat.cast_add, Polynomial.Chebyshev.U_add_two]
      rw [hrec]
      refine (Polynomial.natDegree_sub_le _ _).trans
        (max_le ?_ ((ih m (by omega)).trans (by omega)))
      have h2X : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have hmul := Polynomial.natDegree_mul_le
        (p := 2 * Polynomial.X) (q := Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ))
      have hih := ih (m + 1) (by omega)
      omega

private lemma isPfaffianFunOfFormat_sin_mvPolynomial_of_mem_Ioo {n : ℕ} {U : Set (Fin n → ℝ)}
    (hUo : IsOpen U) (Upoly : MvPolynomial (Fin n) ℝ)
    (hUdeg : ∀ j : Fin n, (MvPolynomial.pderiv j Upoly).totalDegree ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (c : ℝ)
    (hθ : ∀ z ∈ U, MvPolynomial.eval z Upoly / (k : ℝ) - c ∈ Set.Ioo (-Real.pi) Real.pi) :
    Real.IsPfaffianFunOfFormat 2 6 (3 * k) U (fun z ↦ Real.sin (MvPolynomial.eval z Upoly)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let u : (Fin n → ℝ) → ℝ := fun z ↦ MvPolynomial.eval z Upoly
  let θ : (Fin n → ℝ) → ℝ := fun z ↦ u z / (k : ℝ) - c
  let f : Fin 2 → (Fin n → ℝ) → ℝ :=
    ![fun z ↦ Real.tan (θ z / 2), fun z ↦ 1 / (1 + (Real.tan (θ z / 2)) ^ 2)]
  have hcos_pos : ∀ z ∈ U, 0 < Real.cos (θ z / 2) := fun z hz ↦ by
    obtain ⟨hl, hr⟩ := hθ z hz
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hhalf_an : ∀ z : Fin n → ℝ, AnalyticAt ℝ (fun y ↦ θ y / 2) z := fun z ↦ by
    have hu_an : AnalyticAt ℝ u z :=
      analyticAt_mvPolynomial_eval (fun j ↦ analyticAt_coord j z) Upoly
    refine (((hu_an.mul (analyticAt_const (v := (k : ℝ)⁻¹))).sub
      (analyticAt_const (v := c))).mul (analyticAt_const (v := (1 / 2 : ℝ)))).congr
      (Eventually.of_forall fun y ↦ ?_)
    change (u y * (k : ℝ)⁻¹ - c) * (1 / 2 : ℝ) = (u y / (k : ℝ) - c) / 2; ring
  have hf0_an : AnalyticOnNhd ℝ (f 0) U := fun z hz ↦
    ((analyticAt_real_tan (hcos_pos z hz).ne').comp (x := z) (hhalf_an z)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hf1_an : AnalyticOnNhd ℝ (f 1) U := fun z hz ↦
    (((analyticAt_const (v := (1 : ℝ))).add ((hf0_an z hz).pow 2)).inv
      (by positivity : (1 + (f 0 z) ^ 2) ≠ 0)).congr
      (Eventually.of_forall fun y ↦ by change (1 + f 0 y ^ 2)⁻¹ = f 1 y; simp [f, one_div])
  have hf_chain : Real.IsPfaffianChain 6 U f := by
    rw [Real.isPfaffianChain_iff]
    refine ⟨hUo, fun i ↦ by fin_cases i <;> [exact hf0_an; exact hf1_an], fun i j ↦ ?_⟩
    have hf0_deriv : ∀ z ∈ U, HasDerivAt (fun t : ℝ ↦ f 0 (Function.update z j t))
        ((1 / (2 * (k : ℝ))) * (1 + (f 0 z) ^ 2) *
          MvPolynomial.eval z (MvPolynomial.pderiv j Upoly)) (z j) := by
      intro z hz
      have hu_d : HasDerivAt (fun t : ℝ ↦ u (Function.update z j t))
          (MvPolynomial.eval z (MvPolynomial.pderiv j Upoly)) (z j) := by
        simpa [u, Function.update_eq_self] using
          MvPolynomial.hasDerivAt_eval_update Upoly z j (z j)
      have hhalf_d : HasDerivAt (fun t : ℝ ↦ θ (Function.update z j t) / 2)
          ((1 / (2 * (k : ℝ))) * MvPolynomial.eval z (MvPolynomial.pderiv j Upoly)) (z j) :=
        (((hu_d.div_const (k : ℝ)).sub_const c).div_const 2).congr_deriv (by ring)
      have htan_d : HasDerivAt Real.tan (1 + (f 0 z) ^ 2)
          (θ (Function.update z j (z j)) / 2) := by
        rw [Function.update_eq_self]
        refine (Real.hasDerivAt_tan (hcos_pos z hz).ne').congr_deriv ?_
        have hc := (hcos_pos z hz).ne'
        simp only [f, Matrix.cons_val_zero, Real.tan_eq_sin_div_cos]
        field_simp [hc]; linarith [Real.sin_sq_add_cos_sq (θ z / 2)]
      change HasDerivAt (Real.tan ∘ fun t : ℝ ↦ θ (Function.update z j t) / 2) _ (z j)
      exact (htan_d.comp (z j) hhalf_d).congr_deriv (by ring)
    fin_cases i
    · let P₀ : MvPolynomial (Fin n ⊕ Fin 1) ℝ :=
        MvPolynomial.C (1 / (2 * (k : ℝ))) * (1 + (MvPolynomial.X (Sum.inr 0)) ^ 2) *
          MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j Upoly)
      refine ⟨P₀, (td_mul_le (td_mul_le (td_C_le _ 0)
        (td_add_le (by simp) (td_pow_le 2 (td_X_le _))))
        ((MvPolynomial.totalDegree_rename_le Sum.inl _).trans (hUdeg j))).trans (by decide),
        fun z hz ↦ (hf0_deriv z hz).congr_deriv ?_⟩
      have h0 (h : (0 : Fin 1).val < 2) : f ⟨(0 : Fin 1).val, h⟩ z = f 0 z := rfl
      have hsum0 (u : Fin 1 → ℝ) : (Sum.elim z u ∘ Sum.inl) = z := rfl
      simp only [P₀, map_mul, map_add, map_one, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, MvPolynomial.eval_rename, Sum.elim_inr, h0, hsum0 _]
    · let P₁ : MvPolynomial (Fin n ⊕ Fin 2) ℝ :=
        -(MvPolynomial.C (1 / (k : ℝ)) * MvPolynomial.X (Sum.inr 0) *
          (MvPolynomial.X (Sum.inr 1)) ^ 2 * (1 + (MvPolynomial.X (Sum.inr 0)) ^ 2) *
          MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j Upoly))
      refine ⟨P₁, td_neg_le (td_mul_le (td_mul_le (td_mul_le
        (td_mul_le (td_C_le _ 0) (td_X_le _)) (td_pow_le 2 (td_X_le _)))
        (td_add_le (by simp) (td_pow_le 2 (td_X_le _))))
        ((MvPolynomial.totalDegree_rename_le Sum.inl _).trans (hUdeg j))), fun z hz ↦ ?_⟩
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 + (f 0 (Function.update z j t)) ^ 2)
          (2 * f 0 z * ((1 / (2 * (k : ℝ))) * (1 + (f 0 z) ^ 2) *
            MvPolynomial.eval z (MvPolynomial.pderiv j Upoly))) (z j) := by
        simpa [Function.update_eq_self] using ((hf0_deriv z hz).pow 2).const_add 1
      have hf1_eq : ∀ y, f 1 y = (1 + (f 0 y) ^ 2)⁻¹ := fun y ↦ by simp [f, one_div]
      change HasDerivAt (fun t : ℝ ↦ f 1 (Function.update z j t)) _ (z j)
      simp_rw [hf1_eq]
      have hpos : 1 + f 0 z ^ 2 ≠ 0 := by positivity
      refine (hsq.inv (by simpa [Function.update_eq_self] using hpos)).congr_deriv ?_
      have h0 (h : (0 : Fin 2).val < 2) : f ⟨(0 : Fin 2).val, h⟩ z = f 0 z := rfl
      have h1 (h : (1 : Fin 2).val < 2) : f ⟨(1 : Fin 2).val, h⟩ z = f 1 z := rfl
      have hsum_inl (u : Fin 2 → ℝ) : (Sum.elim z u ∘ Sum.inl) = z := rfl
      simp only [Function.update_eq_self, P₁, map_neg, map_mul, map_add, map_one, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_rename, Sum.elim_inr,
        h0, h1, hsum_inl _]
      rw [show f 1 z = (1 + f 0 z ^ 2)⁻¹ by simp [f, one_div]]
      field_simp [hk_ne, hpos]
  let Y₀ : MvPolynomial (Fin n ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 0)
  let Y₁ : MvPolynomial (Fin n ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 1)
  let Spoly : MvPolynomial (Fin n ⊕ Fin 2) ℝ :=
    MvPolynomial.C (2 * Real.cos c) * Y₀ * Y₁ + MvPolynomial.C (Real.sin c) * (1 - Y₀ ^ 2) * Y₁
  let Cpoly : MvPolynomial (Fin n ⊕ Fin 2) ℝ :=
    MvPolynomial.C (Real.cos c) * (1 - Y₀ ^ 2) * Y₁ - MvPolynomial.C (2 * Real.sin c) * Y₀ * Y₁
  have h1mY0 : (1 - Y₀ ^ 2).totalDegree ≤ 2 := td_sub_le (by simp) (td_pow_le 2 (td_X_le _))
  have hS_deg : Spoly.totalDegree ≤ 3 :=
    td_add_le ((td_mul_le (td_mul_le (td_C_le _ 0) (td_X_le _)) (td_X_le _)).trans (by decide))
      (td_mul_le (td_mul_le (td_C_le _ 0) h1mY0) (td_X_le _))
  have hC_deg : Cpoly.totalDegree ≤ 3 :=
    td_sub_le (td_mul_le (td_mul_le (td_C_le _ 0) h1mY0) (td_X_le _))
      ((td_mul_le (td_mul_le (td_C_le _ 0) (td_X_le _)) (td_X_le _)).trans (by decide))
  let Ucheb : Polynomial ℝ := Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)
  let Q : MvPolynomial (Fin n ⊕ Fin 2) ℝ := Spoly * Polynomial.aeval Cpoly Ucheb
  have hQ_deg : Q.totalDegree ≤ 3 * k := by
    have hU_deg := (totalDegree_aeval_mvPolynomial_le Cpoly Ucheb).trans
      (Nat.mul_le_mul (natDegree_chebyshev_U_le (k - 1)) hC_deg)
    calc Q.totalDegree ≤ 3 + (k - 1) * 3 := td_mul_le hS_deg hU_deg
      _ = 3 * k := by omega
  rw [Real.isPfaffianFunOfFormat_iff]
  refine ⟨f, hf_chain, Q, hQ_deg, fun z hz ↦ ?_⟩
  let ν : Fin n ⊕ Fin 2 → ℝ := Sum.elim z (fun i : Fin 2 ↦ f i z)
  have hcos_ne : Real.cos (θ z / 2) ≠ 0 := (hcos_pos z hz).ne'
  have hpyth : Real.cos (θ z / 2) ^ 2 + Real.sin (θ z / 2) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (θ z / 2)]
  have hsin_θ : Real.sin (θ z) = 2 * f 0 z * f 1 z := by
    conv_lhs => rw [show θ z = 2 * (θ z / 2) by ring, Real.sin_two_mul]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.tan_eq_sin_div_cos]
    field_simp [hcos_ne]; rw [hpyth]; ring
  have hcos_θ : Real.cos (θ z) = (1 - f 0 z ^ 2) * f 1 z := by
    conv_lhs => rw [show θ z = 2 * (θ z / 2) by ring, Real.cos_two_mul']
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.tan_eq_sin_div_cos]
    field_simp [hcos_ne]; rw [hpyth]; ring
  have hangle : u z / (k : ℝ) = θ z + c := by dsimp [θ]; ring
  have hS_eval : MvPolynomial.eval ν Spoly = Real.sin (u z / (k : ℝ)) := by
    rw [hangle, Real.sin_add, hsin_θ, hcos_θ]
    simp only [Spoly, Y₀, Y₁, ν, map_add, map_sub, map_mul, map_one, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]; ring
  have hC_eval : MvPolynomial.eval ν Cpoly = Real.cos (u z / (k : ℝ)) := by
    rw [hangle, Real.cos_add, hsin_θ, hcos_θ]
    simp only [Cpoly, Y₀, Y₁, ν, map_sub, map_mul, map_one, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]; ring
  have hcheb :
      Real.sin (u z) = Real.sin (u z / (k : ℝ)) * Ucheb.eval (Real.cos (u z / (k : ℝ))) := by
    have h1 := Polynomial.Chebyshev.U_real_cos (u z / (k : ℝ)) ((k - 1 : ℕ) : ℤ)
    have hcast : (((k - 1 : ℕ) : ℤ) + 1 : ℝ) = (k : ℝ) := by
      have hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hk
      exact_mod_cast hk'
    rw [hcast, mul_div_cancel₀ _ hk_ne] at h1
    simpa [Ucheb, mul_comm] using h1.symm
  change Real.sin (u z) = MvPolynomial.eval ν Q
  rw [hcheb]; simp only [Q, map_mul, eval_aeval_mvPolynomial, hS_eval, hC_eval]

/-- If `U ⊆ Fin 3 → ℝ` is open, `1 ≤ k`, and `(z 1 * z 0 + z 2) / k - c ∈ (-π, π)` for every
`z ∈ U`, then `z ↦ Real.sin (z 1 * z 0 + z 2)` is Pfaffian of format `(2, 6, 3 * k)` on `U`. -/
theorem isPfaffianFunOfFormat_sin_affine_of_mem_Ioo {U : Set (Fin 3 → ℝ)} (hUo : IsOpen U)
    {k : ℕ} (hk : 1 ≤ k) (c : ℝ)
    (hθ : ∀ z ∈ U, (z 1 * z 0 + z 2) / (k : ℝ) - c ∈ Set.Ioo (-Real.pi) Real.pi) :
    Real.IsPfaffianFunOfFormat 2 6 (3 * k) U (fun z ↦ Real.sin (z 1 * z 0 + z 2)) := by
  let Upoly : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 2
  have hUdeg : ∀ j : Fin 3, (MvPolynomial.pderiv j Upoly).totalDegree ≤ 1 := by
    intro j; fin_cases j <;> simp [Upoly, MvPolynomial.totalDegree_X]
  refine isPfaffianFunOfFormat_congr
    (isPfaffianFunOfFormat_sin_mvPolynomial_of_mem_Ioo hUo Upoly hUdeg hk c ?_)
    (fun z _ ↦ by simp [Upoly])
  intro z hz; simpa [Upoly] using hθ z hz

/-- On every bounded open domain `U ⊆ Fin 3 → ℝ`, there exists `k ≥ 1` such that
`(x, w, b) ↦ sin(w * x + b)` (`z ↦ Real.sin (z 1 * z 0 + z 2)`) is Pfaffian of format
`(2, 6, 3 * k)` on `U`. -/
theorem exists_isPfaffianFunOfFormat_bounded_sin_three {U : Set (Fin 3 → ℝ)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ k : ℕ, 1 ≤ k ∧
      Real.IsPfaffianFunOfFormat 2 6 (3 * k) U (fun z ↦ Real.sin (z 1 * z 0 + z 2)) := by
  obtain ⟨R, hR⟩ := hUb.exists_pos_norm_le
  have hR_pos : 0 < R := hR.1
  let M : ℝ := R * R + R + 1
  have hM_pos : 0 < M := by positivity
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (M / (Real.pi / 2))
  have hk_pos : 0 < k := Nat.cast_pos.mp ((div_pos hM_pos hpi2_pos).trans hk_gt)
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk_pos
  refine ⟨k, hk1, isPfaffianFunOfFormat_sin_affine_of_mem_Ioo hUo hk1 0 fun z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R := hR.2 z hz
  have hz0 : |z 0| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm z 0).trans hzR
  have hz1 : |z 1| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm z 1).trans hzR
  have hz2 : |z 2| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm z 2).trans hzR
  have hu_le : |z 1 * z 0 + z 2| < M := by
    have hmul : |z 1 * z 0| ≤ R * R := by
      rw [abs_mul]; exact mul_le_mul hz1 hz0 (abs_nonneg _) hR_pos.le
    linarith [(abs_add_le (z 1 * z 0) (z 2)).trans (add_le_add hmul hz2)]
  have hk_pi : M < (k : ℝ) * (Real.pi / 2) := (div_lt_iff₀ hpi2_pos).mp hk_gt
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have habs_div : |(z 1 * z 0 + z 2) / (k : ℝ)| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hk_r_pos, div_lt_iff₀ hk_r_pos]; linarith [Real.pi_pos]
  rw [sub_zero]
  obtain ⟨hl, hr⟩ := abs_lt.mp habs_div
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Restriction of `Real.sin` to any bounded open interval `Set.Ioo a b` (`{x : Fin 1 → ℝ | x 0 ∈
Set.Ioo a b}`) is a Pfaffian function. -/
theorem isPfaffianFun_sin_Ioo (a b : ℝ) :
    Real.IsPfaffianFun {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo a b} (fun x ↦ Real.sin (x 0)) := by
  let M : ℝ := max |a| |b| + 1
  have hM_pos : 0 < M := by positivity
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (M / (Real.pi / 2))
  have hk_pos : 0 < k := Nat.cast_pos.mp ((div_pos hM_pos hpi2_pos).trans hk_gt)
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk_pos
  have hdeg : ∀ j : Fin 1,
      (MvPolynomial.pderiv j (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)).totalDegree ≤ 1 := by
    intro j; rw [Subsingleton.elim j 0]; simp
  refine Real.isPfaffianFun_iff.mpr ⟨2, 6, 3 * k, isPfaffianFunOfFormat_congr
    (isPfaffianFunOfFormat_sin_mvPolynomial_of_mem_Ioo
      (isOpen_Ioo.preimage (continuous_apply 0)) (MvPolynomial.X 0) hdeg hk1 0 ?_)
    (fun x _ ↦ by simp)⟩
  intro x hx
  have hxM : |x 0| < M := by
    rw [abs_lt]
    exact ⟨by linarith [hx.1, le_abs_self (-a), abs_neg a, le_max_left |a| |b|],
      by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
  have hk_pi : M < (k : ℝ) * (Real.pi / 2) := (div_lt_iff₀ hpi2_pos).mp hk_gt
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have habs_div : |x 0 / (k : ℝ)| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hk_r_pos, div_lt_iff₀ hk_r_pos]; linarith [Real.pi_pos]
  simp only [MvPolynomial.eval_X, sub_zero]
  obtain ⟨hl, hr⟩ := abs_lt.mp habs_div
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-! ### 2. Polynomial Maps, Affine & Convolutional Layers, and Residual Polynomial Blocks -/

/-- A map `P : (Fin n → ℝ) → (Fin m → ℝ)` is a *polynomial map* if each output coordinate is given
by evaluating a real multivariate polynomial. -/
def IsPolynomialMap {n m : ℕ} (P : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ j : Fin m, ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, P x j = MvPolynomial.eval x p

/-- Defining equation for `IsPolynomialMap`. -/
lemma isPolynomialMap_def {n m : ℕ} (P : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsPolynomialMap P =
      (∀ j : Fin m, ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ,
        P x j = MvPolynomial.eval x p) := by rfl

/-- Unfolding characterization of `IsPolynomialMap`. -/
@[simp]
theorem isPolynomialMap_iff {n m : ℕ} {P : (Fin n → ℝ) → (Fin m → ℝ)} :
    IsPolynomialMap P ↔
      ∀ j : Fin m, ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ,
        P x j = MvPolynomial.eval x p := by rfl

/-- Graph `{(x, F(x)) ∈ ℝ^{n + m} : x ∈ U}` of a vector-valued map `F : ℝ^n → ℝ^m` over `U`. -/
def mapGraph {n m : ℕ} (U : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    Set (Fin (n + m) → ℝ) :=
  {z | OMinimalStructure.splitLeft z ∈ U ∧
    OMinimalStructure.splitRight z = F (OMinimalStructure.splitLeft z)}

/-- Defining equation for `mapGraph`. -/
lemma mapGraph_def {n m : ℕ} (U : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    mapGraph U F = {z | OMinimalStructure.splitLeft z ∈ U ∧
      OMinimalStructure.splitRight z = F (OMinimalStructure.splitLeft z)} := by rfl

/-- Membership characterization for `mapGraph`. -/
@[simp]
theorem mem_mapGraph_iff {n m : ℕ} {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin m → ℝ)}
    {z : Fin (n + m) → ℝ} :
    z ∈ mapGraph U F ↔
      OMinimalStructure.splitLeft z ∈ U ∧
        OMinimalStructure.splitRight z = F (OMinimalStructure.splitLeft z) := by rfl

/-- The graph of any polynomial map `P : ℝ^n → ℝ^m` is semialgebraic. -/
theorem isSemialgebraic_graph_of_isPolynomialMap {n m : ℕ} {P : (Fin n → ℝ) → (Fin m → ℝ)}
    (hP : IsPolynomialMap P) : TauCeti.IsSemialgebraic (mapGraph Set.univ P) := by
  choose p hp using isPolynomialMap_iff.mp hP
  have heq : mapGraph Set.univ P = ⋂ j : Fin m,
      {z : Fin (n + m) → ℝ |
        MvPolynomial.eval z (MvPolynomial.X (Fin.natAdd n j)) =
          MvPolynomial.eval z (MvPolynomial.rename (Fin.castAdd m) (p j))} := by
    ext z
    simp only [mem_mapGraph_iff, mem_univ, true_and, funext_iff, mem_iInter, mem_ofPred_eq,
      MvPolynomial.eval_X, MvPolynomial.eval_rename]
    refine forall_congr' fun j ↦ ?_
    rw [hp j (OMinimalStructure.splitLeft z)]
    rfl
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun j ↦ TauCeti.isSemialgebraic_eval_eq _ _

/-- Every polynomial map `P : ℝ^n → ℝ^m` is definable in the real field `ℝ_alg`. -/
theorem isDefinableMap_semialgebraic_of_isPolynomialMap {n m : ℕ}
    {P : (Fin n → ℝ) → (Fin m → ℝ)} (hP : IsPolynomialMap P) :
    Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ P := by
  rw [isDefinableMap_iff_definable_graph, ← mapGraph_def]
  exact Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr
    (isSemialgebraic_graph_of_isPolynomialMap hP)

/-- Every polynomial map `P : ℝ^n → ℝ^m` is definable in every o-minimal structure on `ℝ`. -/
theorem isDefinableMap_of_isPolynomialMap (S : OMinimalStructure) {n m : ℕ}
    {P : (Fin n → ℝ) → (Fin m → ℝ)} (hP : IsPolynomialMap P) :
    S.IsDefinableMap Set.univ P :=
  isDefinableMap_of_semialgebraic S (isDefinableMap_semialgebraic_of_isPolynomialMap hP)

/-- Every polynomial map `P : ℝ^n → ℝ^m` is Pfaffian of format `(0, 0, d)` on `ℝ^n` relative to
the empty Pfaffian chain. -/
theorem exists_isPfaffianMapOfFormat_of_isPolynomialMap {n m : ℕ}
    {P : (Fin n → ℝ) → (Fin m → ℝ)} (hP : IsPolynomialMap P) :
    ∃ d : ℕ, Real.IsPfaffianMapOfFormat 0 0 d Set.univ P := by
  choose p hp using isPolynomialMap_iff.mp hP
  let d : ℕ := Finset.univ.sup fun j : Fin m ↦ (p j).totalDegree
  refine ⟨d, Real.isPfaffianMapOfFormat_iff.mpr ⟨isOpen_univ, fun j ↦ ?_⟩⟩
  exact isPfaffianFunOfFormat_congr
    ((Real.IsPfaffianFunOfFormat.of_mvPolynomial isOpen_univ (p j)).mono_format le_rfl
      (Finset.le_sup (Finset.mem_univ j)))
    (fun x _ ↦ (hp j x).symm)

/-- **Definability and Pfaffianity of Polynomial Maps.** Every polynomial map `P : ℝ^n → ℝ^m` has a
semialgebraic graph, is definable in `ℝ_alg` and in every o-minimal structure `S` on `ℝ`, and is
Pfaffian relative to the empty Pfaffian chain. -/
theorem polynomial_map_definable {n m : ℕ} {P : (Fin n → ℝ) → (Fin m → ℝ)}
    (hP : IsPolynomialMap P) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ P) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ P ∧
      (∀ S : OMinimalStructure, S.IsDefinableMap Set.univ P) ∧
      ∃ d : ℕ, Real.IsPfaffianMapOfFormat 0 0 d Set.univ P :=
  ⟨isSemialgebraic_graph_of_isPolynomialMap hP,
    isDefinableMap_semialgebraic_of_isPolynomialMap hP,
    fun S ↦ isDefinableMap_of_isPolynomialMap S hP,
    exists_isPfaffianMapOfFormat_of_isPolynomialMap hP⟩

/-! #### Affine / Linear MLP Layers and Convolutional CNN Layers -/

/-- Row-major vectorization `vec(A) : Fin (m * n) → ℝ` of a matrix `A : Matrix (Fin m) (Fin n) ℝ`.
-/
def vecMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Fin (m * n) → ℝ :=
  fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Defining equation for `vecMatrix`. -/
lemma vecMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin (m * n)) :
    vecMatrix A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Evaluation of `vecMatrix` at `finProdFinEquiv (i, j)`. -/
@[simp]
theorem vecMatrix_apply_equiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    vecMatrix A (finProdFinEquiv (i, j)) = A i j := by
  unfold vecMatrix; simp

/-- Unflattening `unvec(v) : Matrix (Fin m) (Fin n) ℝ` of a parameter vector `v : Fin (m * n) → ℝ`.
-/
def unvecMatrix {m n : ℕ} (v : Fin (m * n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

/-- Defining equation for `unvecMatrix`. -/
lemma unvecMatrix_def {m n : ℕ} (v : Fin (m * n) → ℝ) :
    unvecMatrix v = Matrix.of fun i j ↦ v (finProdFinEquiv (i, j)) := by rfl

/-- Entrywise evaluation of `unvecMatrix`. -/
@[simp]
theorem unvecMatrix_apply {m n : ℕ} (v : Fin (m * n) → ℝ) (i : Fin m) (j : Fin n) :
    unvecMatrix v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- Left inverse identity `unvecMatrix (vecMatrix A) = A`. -/
@[simp]
theorem unvecMatrix_vecMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    unvecMatrix (vecMatrix A) = A := by
  ext i j; simp

/-- Right inverse identity `vecMatrix (unvecMatrix v) = v`. -/
@[simp]
theorem vecMatrix_unvecMatrix {m n : ℕ} (v : Fin (m * n) → ℝ) :
    vecMatrix (unvecMatrix v) = v := by
  ext k; rw [vecMatrix_def, unvecMatrix_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Structured affine MLP layer `(x, A, b) ↦ A *ᵥ x + b`. -/
def affineLayerEval {n m : ℕ} (x : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Fin m → ℝ :=
  A *ᵥ x + b

/-- Defining equation for `affineLayerEval`. -/
lemma affineLayerEval_def {n m : ℕ} (x : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : affineLayerEval x A b = A *ᵥ x + b := by rfl

/-- Coordinatewise formula for `affineLayerEval`. -/
@[simp]
theorem affineLayerEval_apply {n m : ℕ} (x : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (i : Fin m) :
    affineLayerEval x A b i = ∑ j : Fin n, A i j * x j + b i := by
  unfold affineLayerEval; simp [Matrix.mulVec, dotProduct]

/-- Parametric affine layer evaluation on flattened parameter vector `θ = (vec(A), b)` in
`Fin (m * n + m) → ℝ`. -/
def affineLayerParamEval {n m : ℕ} (x : Fin n → ℝ) (θ : Fin (m * n + m) → ℝ) : Fin m → ℝ :=
  affineLayerEval x (unvecMatrix (OMinimalStructure.splitLeft θ))
    (OMinimalStructure.splitRight θ)

/-- Defining equation for `affineLayerParamEval`. -/
lemma affineLayerParamEval_def {n m : ℕ} (x : Fin n → ℝ) (θ : Fin (m * n + m) → ℝ) :
    affineLayerParamEval x θ =
      affineLayerEval x (unvecMatrix (OMinimalStructure.splitLeft θ))
        (OMinimalStructure.splitRight θ) := by rfl

/-- Evaluation of `affineLayerParamEval` on `Fin.append (vecMatrix A) b`. -/
@[simp]
theorem affineLayerParamEval_append {n m : ℕ} (x : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    affineLayerParamEval x (Fin.append (vecMatrix A) b) = A *ᵥ x + b := by
  unfold affineLayerParamEval affineLayerEval; simp

/-- Jointly uncurried affine layer map `L : ℝ^n × ℝ^{m × n} × ℝ^m → ℝ^m` represented on
`Fin (n + (m * n + m)) → ℝ`. -/
def affineLayerMap {n m : ℕ} (z : Fin (n + (m * n + m)) → ℝ) : Fin m → ℝ :=
  affineLayerParamEval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)

/-- Defining equation for `affineLayerMap`. -/
lemma affineLayerMap_def {n m : ℕ} (z : Fin (n + (m * n + m)) → ℝ) :
    affineLayerMap z =
      affineLayerParamEval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) := by
  rfl

/-- Evaluation of `affineLayerMap` on `Fin.append x (Fin.append (vecMatrix A) b)`. -/
@[simp]
theorem affineLayerMap_append {n m : ℕ} (x : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    affineLayerMap (Fin.append x (Fin.append (vecMatrix A) b)) = A *ᵥ x + b := by
  unfold affineLayerMap; simp

/-- Packaging of `affineLayerParamEval` (`n, m ∈ ℕ_+`) as a `ParametricGate`. -/
@[expose] def affineLayerGate (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ParametricGate where
  inDim := n
  paramDim := m * n + m
  outDim := m
  inDim_pos := hn
  paramDim_pos := Nat.add_pos_right (m * n) hm
  outDim_pos := hm
  eval := affineLayerParamEval

/-- Defining equation for `affineLayerGate`. -/
lemma affineLayerGate_def (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (affineLayerGate n m hn hm).jointEval = affineLayerMap := by
  funext z
  exact ParametricGate.jointEval_def (affineLayerGate n m hn hm) z

private lemma splitLeft_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin p) :
    OMinimalStructure.splitLeft z i = z (Fin.castAdd n i) := rfl

private lemma splitRight_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (j : Fin n) :
    OMinimalStructure.splitRight z j = z (Fin.natAdd p j) := rfl

/-- The affine MLP layer map `affineLayerMap` is a polynomial map jointly in `(x, A, b)`. -/
theorem isPolynomialMap_affineLayerMap (n m : ℕ) :
    IsPolynomialMap (affineLayerMap (n := n) (m := m)) := by
  rw [isPolynomialMap_iff]
  intro i
  refine ⟨∑ j : Fin n,
      MvPolynomial.X (Fin.natAdd n (Fin.castAdd m (finProdFinEquiv (i, j)))) *
        MvPolynomial.X (Fin.castAdd (m * n + m) j) +
      MvPolynomial.X (Fin.natAdd n (Fin.natAdd (m * n) i)), fun z ↦ ?_⟩
  unfold affineLayerMap affineLayerParamEval
  simp [splitLeft_apply, splitRight_apply]

/-- **Definability of Linear / Affine MLP Layers.** For every `n, m : ℕ`, `affineLayerMap` is a
polynomial map jointly in `(x, A, b)`, has a semialgebraic graph, and is definable in `ℝ_alg` and in
every o-minimal structure `S` on `ℝ` (and as a `ParametricGate` when `0 < n` and `0 < m`). -/
theorem affine_layer_definable (n m : ℕ) :
    IsPolynomialMap (affineLayerMap (n := n) (m := m)) ∧
      TauCeti.IsSemialgebraic (mapGraph Set.univ (affineLayerMap (n := n) (m := m))) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ
        (affineLayerMap (n := n) (m := m)) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (affineLayerMap (n := n) (m := m)) := by
  have hpoly := isPolynomialMap_affineLayerMap n m
  obtain ⟨hsa, halg, hall, _⟩ := polynomial_map_definable hpoly
  exact ⟨hpoly, hsa, halg, hall⟩

/-- Every positive-dimension `affineLayerGate` is jointly definable in every o-minimal structure. -/
theorem isDefinableIn_affineLayerGate (S : OMinimalStructure) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (affineLayerGate n m hn hm).IsDefinableIn S := by
  rw [ParametricGate.isDefinableIn_iff, affineLayerGate_def]
  exact (affine_layer_definable n m).2.2.2 S

/-- Structured convolutional layer `(x, θ, b) ↦ T θ *ᵥ x + b` associated with a linear Toeplitz /
doubly block-Toeplitz kernel operator `T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ`. -/
def convLayerEval {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (θ : Fin p → ℝ) (b : Fin m → ℝ) : Fin m → ℝ :=
  T θ *ᵥ x + b

/-- Defining equation for `convLayerEval`. -/
lemma convLayerEval_def {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (θ : Fin p → ℝ) (b : Fin m → ℝ) :
    convLayerEval T x θ b = T θ *ᵥ x + b := by rfl

/-- Coordinatewise formula for `convLayerEval`. -/
@[simp]
theorem convLayerEval_apply {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (θ : Fin p → ℝ) (b : Fin m → ℝ) (i : Fin m) :
    convLayerEval T x θ b i = ∑ j : Fin n, T θ i j * x j + b i := by
  unfold convLayerEval; simp [Matrix.mulVec, dotProduct]

/-- Parametric convolutional layer evaluation on flattened `(θ, b) : Fin (p + m) → ℝ`. -/
def convLayerParamEval {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (w : Fin (p + m) → ℝ) : Fin m → ℝ :=
  convLayerEval T x (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)

/-- Defining equation for `convLayerParamEval`. -/
lemma convLayerParamEval_def {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (w : Fin (p + m) → ℝ) :
    convLayerParamEval T x w =
      convLayerEval T x (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w) := by rfl

/-- Evaluation of `convLayerParamEval` on `Fin.append θ b`. -/
@[simp]
theorem convLayerParamEval_append {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (θ : Fin p → ℝ) (b : Fin m → ℝ) :
    convLayerParamEval T x (Fin.append θ b) = T θ *ᵥ x + b := by
  unfold convLayerParamEval convLayerEval; simp

/-- Jointly uncurried convolutional layer `Conv : ℝ^n × ℝ^p × ℝ^m → ℝ^m` represented on
`Fin (n + (p + m)) → ℝ`. -/
def convLayerMap {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (z : Fin (n + (p + m)) → ℝ) : Fin m → ℝ :=
  convLayerParamEval T (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)

/-- Defining equation for `convLayerMap`. -/
lemma convLayerMap_def {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (z : Fin (n + (p + m)) → ℝ) :
    convLayerMap T z =
      convLayerParamEval T (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) := by
  rfl

/-- Evaluation of `convLayerMap` on `Fin.append x (Fin.append θ b)`. -/
@[simp]
theorem convLayerMap_append {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (θ : Fin p → ℝ) (b : Fin m → ℝ) :
    convLayerMap T (Fin.append x (Fin.append θ b)) = T θ *ᵥ x + b := by
  unfold convLayerMap; simp

/-- Packaging of `convLayerParamEval` (`n, m, p ∈ ℕ_+`) as a `ParametricGate`. -/
@[expose] def convLayerGate {n m p : ℕ} (hn : 0 < n) (hm : 0 < m) (_hp : 0 < p)
    (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) : ParametricGate where
  inDim := n
  paramDim := p + m
  outDim := m
  inDim_pos := hn
  paramDim_pos := Nat.add_pos_right p hm
  outDim_pos := hm
  eval := convLayerParamEval T

/-- Defining equation for `convLayerGate`. -/
lemma convLayerGate_def {n m p : ℕ} (hn : 0 < n) (hm : 0 < m) (hp : 0 < p)
    (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    (convLayerGate hn hm hp T).jointEval = convLayerMap T := by
  funext z
  exact ParametricGate.jointEval_def (convLayerGate hn hm hp T) z

/-- For every linear operator `T : ℝ^p →ₗ[ℝ] ℝ^{m × n}`, `convLayerMap T` is a polynomial map
jointly in `(x, θ, b)`. -/
theorem isPolynomialMap_convLayerMap {n m p : ℕ}
    (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    IsPolynomialMap (convLayerMap T) := by
  rw [isPolynomialMap_iff]
  intro i
  refine ⟨∑ j : Fin n,
      (∑ k : Fin p,
        MvPolynomial.C (T (Pi.single k 1) i j) *
          MvPolynomial.X (Fin.natAdd n (Fin.castAdd m k))) *
        MvPolynomial.X (Fin.castAdd (p + m) j) +
      MvPolynomial.X (Fin.natAdd n (Fin.natAdd p i)), fun z ↦ ?_⟩
  let θ : Fin p → ℝ := OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
  have hθ_eq : θ = ∑ k : Fin p, θ k • Pi.single k (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hT_entry : ∀ j : Fin n, T θ i j = ∑ k : Fin p, θ k * T (Pi.single k 1) i j := by
    intro j
    conv_lhs => rw [hθ_eq, map_sum]
    simp [Matrix.sum_apply, map_smul, smul_eq_mul]
  unfold convLayerMap convLayerParamEval
  simp only [convLayerEval_apply, map_add, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hT_entry j]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [θ]; rw [splitLeft_apply, splitRight_apply]
  ring

/-- **Definability of Convolutional Layers in CNNs.** For every linear kernel operator
`T : ℝ^p →ₗ[ℝ] ℝ^{m × n}`, `convLayerMap T` is a polynomial map jointly in `(x, θ, b)`, has a
semialgebraic graph, and is definable in `ℝ_alg` and in every o-minimal structure `S` on `ℝ`. -/
theorem conv_layer_definable {n m p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    IsPolynomialMap (convLayerMap T) ∧
      TauCeti.IsSemialgebraic (mapGraph Set.univ (convLayerMap T)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (convLayerMap T) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (convLayerMap T) := by
  have hpoly := isPolynomialMap_convLayerMap T
  obtain ⟨hsa, halg, hall, _⟩ := polynomial_map_definable hpoly
  exact ⟨hpoly, hsa, halg, hall⟩

/-! #### Residual and Gated Residual Blocks -/

/-- Residual (skip-connection) block `x ↦ x + F(x)` on `Fin n → ℝ`. -/
def residualBlock {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  x + F x

/-- Defining equation for `residualBlock`. -/
lemma residualBlock_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    residualBlock F x = x + F x := by rfl

/-- Coordinatewise evaluation of `residualBlock`. -/
@[simp]
theorem residualBlock_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i : Fin n) :
    residualBlock F x i = x i + F x i := by rfl

/-- Gated residual (Hadamard / highway) block `x ↦ x + G(x) ⊙ F(x)` on `Fin n → ℝ`. -/
def gatedResidualBlock {n : ℕ} (F G : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i + G x i * F x i

/-- Defining equation for `gatedResidualBlock`. -/
lemma gatedResidualBlock_def {n : ℕ} (F G : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    gatedResidualBlock F G x = fun i ↦ x i + G x i * F x i := by rfl

/-- Coordinatewise evaluation of `gatedResidualBlock`. -/
@[simp]
theorem gatedResidualBlock_apply {n : ℕ} (F G : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) :
    gatedResidualBlock F G x i = x i + G x i * F x i := by rfl

/-- Definability of `residualBlock F` on `U` from definability of `F`. -/
theorem isDefinableMap_residualBlock {S : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : S.IsDefinableMap U F) :
    S.IsDefinableMap U (residualBlock F) :=
  isDefinableMap_add (isDefinableMap_id S hF.1) hF

/-- Definability of `gatedResidualBlock F G` on `U` from definability of `F` and `G`. -/
theorem isDefinableMap_gatedResidualBlock {S : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    {F G : (Fin n → ℝ) → (Fin n → ℝ)} (hF : S.IsDefinableMap U F) (hG : S.IsDefinableMap U G) :
    S.IsDefinableMap U (gatedResidualBlock F G) :=
  ⟨hF.1, fun i ↦ (OMinimalStructure.IsDefinableFun.proj hF.1 i).add ((hG.2 i).mul (hF.2 i))⟩

/-- If `F` is a polynomial map on `ℝ^n`, then `residualBlock F` is a polynomial map. -/
theorem isPolynomialMap_residualBlock {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : IsPolynomialMap F) : IsPolynomialMap (residualBlock F) := by
  choose p hp using isPolynomialMap_iff.mp hF
  exact isPolynomialMap_iff.mpr fun i ↦
    ⟨MvPolynomial.X i + p i, fun x ↦ by simp [hp i x]⟩

/-- If `F` and `G` are polynomial maps on `ℝ^n`, then `gatedResidualBlock F G` is a polynomial map.
-/
theorem isPolynomialMap_gatedResidualBlock {n : ℕ} {F G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : IsPolynomialMap F) (hG : IsPolynomialMap G) :
    IsPolynomialMap (gatedResidualBlock F G) := by
  choose pF hpF using isPolynomialMap_iff.mp hF
  choose pG hpG using isPolynomialMap_iff.mp hG
  exact isPolynomialMap_iff.mpr fun i ↦
    ⟨MvPolynomial.X i + pG i * pF i, fun x ↦ by simp [hpF i x, hpG i x]⟩

/-- **Residual and Gated Residual Polynomial Blocks.** For polynomial maps `F, G : ℝ^n → ℝ^n`, both
`residualBlock F` and `gatedResidualBlock F G` are polynomial maps, have semialgebraic graphs, and
are definable in `ℝ_alg` and in every o-minimal structure `S` on `ℝ`. -/
theorem residual_and_gated_polynomial_blocks_definable {n : ℕ}
    {F G : (Fin n → ℝ) → (Fin n → ℝ)} (hF : IsPolynomialMap F) (hG : IsPolynomialMap G) :
    (IsPolynomialMap (residualBlock F) ∧
      TauCeti.IsSemialgebraic (mapGraph Set.univ (residualBlock F)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (residualBlock F) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (residualBlock F)) ∧
    (IsPolynomialMap (gatedResidualBlock F G) ∧
      TauCeti.IsSemialgebraic (mapGraph Set.univ (gatedResidualBlock F G)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (gatedResidualBlock F G) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (gatedResidualBlock F G)) := by
  have hR := isPolynomialMap_residualBlock hF
  have hH := isPolynomialMap_gatedResidualBlock hF hG
  obtain ⟨hR_sa, hR_alg, hR_all, _⟩ := polynomial_map_definable hR
  obtain ⟨hH_sa, hH_alg, hH_all, _⟩ := polynomial_map_definable hH
  exact ⟨⟨hR, hR_sa, hR_alg, hR_all⟩, ⟨hH, hH_sa, hH_alg, hH_all⟩⟩

end Papers.arxiv_2605_07097
