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

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2610_40508.Prelims

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Differential Operators, Vector Fields, and Intertwining on $\mathbb{H}^n$

Formalizes Subsections 2.2--2.4 of Section 2 (`\label{sec:prelims}`) of R. Lakshmi Lavanya,
*Differentiation and Shift Property Characterisations of the Group Fourier Transform on the
Heisenberg Group* (`arXiv:2610.40508`).

## Main declarations

- `opQ`, `opP`, `expIQ`, `expSP`, `hasDerivAt_expIQ`, `hasDerivAt_expSP`: multiplication and
  differentiation operators on $\mathcal{S}(\mathbb{R}^n)$, CCR, symmetry/skew-symmetry, and
  one-parameter unitary groups with strong $L^2$-derivatives.
- `vecX`, `vecY`, `vecT`, `rawVecX`, `rawVecY`, `rawVecT`, `rawVecX_rawVecY_comm`, `vecX_ibp`,
  `vecY_ibp`: left-invariant vector fields, left-translation commutation, Heisenberg brackets, and
  integration by parts.
- `hasDerivAt_schrodingerRep_horizRe`, `hasDerivAt_schrodingerRep_horizIm`,
  `groupFourierTransformHn_i_vecX`, `groupFourierTransformHn_neg_vecY`, `rightTrans`,
  `groupFourierTransformHn_rightTrans`: Lemma 2.1 (`\label{lemA}`), Proposition 2.2
  (`\label{prop:lt23}`), right translations, and Proposition 2.4 (`\label{prop:lt-prop3}`).

## Source correspondence

- `Diiferentiation_and_Shift_Characterisations.tex`, Section 2 (lines 175--280).

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LineDeriv RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2610_40508

/-! ### Multiplication and Differentiation Operators $Q_j$, $P_j$ and Unitary Groups -/

section QP

variable {n : ℕ}

/-- Multiplication operator $Q_j \varphi(\xi) = \xi_j \varphi(\xi)$. -/
def opQ (j : Fin n) : SchwartzRn n →L[ℂ] SchwartzRn n :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (ξ j : ℂ))
/-- Differentiation operator $P_j \varphi(\xi) = \partial_{\xi_j} \varphi(\xi)$. -/
def opP (j : Fin n) : SchwartzRn n →L[ℂ] SchwartzRn n :=
  LineDeriv.lineDerivOpCLM ℂ (SchwartzRn n) (EuclideanSpace.single j (1 : ℝ))

private lemma hasTemperateGrowth_coord (j : Fin n) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (ξ j : ℂ)).HasTemperateGrowth :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth

@[simp] theorem opQ_apply (j : Fin n) (φ : SchwartzRn n) (ξ : EuclideanSpace ℝ (Fin n)) :
    opQ j φ ξ = (ξ j : ℂ) * φ ξ := by
  simp [opQ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord j)]
@[simp] theorem opP_apply (j : Fin n) (φ : SchwartzRn n) (ξ : EuclideanSpace ℝ (Fin n)) :
    opP j φ ξ = ∂_{EuclideanSpace.single j (1 : ℝ)} φ ξ := rfl
theorem opQ_comm (j k : Fin n) : opQ j ∘L opQ k = opQ k ∘L opQ j := by
  ext φ ξ; simp only [ContinuousLinearMap.comp_apply, opQ_apply]; ring
theorem opP_comm (j k : Fin n) : opP j ∘L opP k = opP k ∘L opP j := by
  ext1 φ; exact SchwartzMap.lineDerivOp_comm φ _ _

/-- Canonical commutation relation $[Q_j, P_k] = -\delta_{jk} I$ on $\mathcal{S}(\mathbb{R}^n)$. -/
theorem comm_opQ_opP (j k : Fin n) :
    opQ j ∘L opP k - opP k ∘L opQ j =
      if j = k then -ContinuousLinearMap.id ℂ (SchwartzRn n) else 0 := by
  ext1 φ; simp only [sub_apply, ContinuousLinearMap.comp_apply]
  have hleib := SchwartzMap.lineDerivOp_smulLeftCLM (hasTemperateGrowth_coord j) φ
    (EuclideanSpace.single k (1 : ℝ))
  have hderiv : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (fun η : EuclideanSpace ℝ (Fin n) ↦ (η j : ℂ)) ξ
        (EuclideanSpace.single k (1 : ℝ))) = fun _ ↦ if j = k then (1 : ℂ) else 0 := by
    funext ξ; rw [show (fun η : EuclideanSpace ℝ (Fin n) ↦ (η j : ℂ)) =
        Complex.ofRealCLM ∘L EuclideanSpace.proj j from rfl, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    change ((EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j : ℂ) = _
    by_cases hjk : j = k <;> simp [PiLp.single_apply, hjk]
  change opQ j (opP k φ) - ∂_{EuclideanSpace.single k (1 : ℝ)} (opQ j φ) = _
  rw [show opQ j φ = SchwartzMap.smulLeftCLM ℂ _ φ from rfl, hleib, hderiv]
  split_ifs with hjk <;> · ext ξ; simp [opQ, opP, hjk]

theorem opQ_opP_comm_of_ne {j k : Fin n} (hjk : j ≠ k) (φ : SchwartzRn n) :
    opQ j (opP k φ) = opP k (opQ j φ) := by
  simpa [hjk, sub_eq_zero] using congrArg (fun T : SchwartzRn n →L[ℂ] SchwartzRn n ↦ T φ)
    (comm_opQ_opP j k)
theorem opQ_opP_comm_self (j : Fin n) (φ : SchwartzRn n) :
    opQ j (opP j φ) - opP j (opQ j φ) = -φ := by
  simpa using congrArg (fun T : SchwartzRn n →L[ℂ] SchwartzRn n ↦ T φ) (comm_opQ_opP j j)

theorem l2Pairing_opQ (j : Fin n) (φ ψ : SchwartzRn n) :
    l2Pairing (schwartzToL2 n (opQ j φ)) (schwartzToL2 n ψ) =
      l2Pairing (schwartzToL2 n φ) (schwartzToL2 n (opQ j ψ)) := by
  simp only [l2Pairing_schwartzToL2, opQ_apply, map_mul, Complex.conj_ofReal]
  exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; ring)

theorem l2Pairing_opP (j : Fin n) (φ ψ : SchwartzRn n) :
    l2Pairing (schwartzToL2 n (opP j φ)) (schwartzToL2 n ψ) =
      -l2Pairing (schwartzToL2 n φ) (schwartzToL2 n (opP j ψ)) := by
  have hconj : ∀ (a b : SchwartzRn n), l2Pairing (schwartzToL2 n a) (schwartzToL2 n b) =
      ∫ ξ, (b.postcompCLM Complex.conjCLE.toContinuousLinearMap) ξ * a ξ := fun a b ↦ by
    rw [l2Pairing_schwartzToL2]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [mul_comm]; rfl)
  rw [hconj (opP j φ) ψ, hconj φ (opP j ψ)]
  change ∫ ξ, (ψ.postcompCLM Complex.conjCLE.toContinuousLinearMap) ξ *
      ∂_{EuclideanSpace.single j (1 : ℝ)} φ ξ =
    -∫ ξ, ((∂_{EuclideanSpace.single j (1 : ℝ)} ψ).postcompCLM
      Complex.conjCLE.toContinuousLinearMap) ξ * φ ξ
  rw [SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left, TauCeti.lineDerivOp_postcompCLM]

/-- Pointwise unitary multiplier $e^{is\xi_j}$. -/
def expIQFun (j : Fin n) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (Complex.I * s * (ξ j : ℂ))

lemma norm_expIQFun (j : Fin n) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖expIQFun j s ξ‖ = 1 := by
  rw [expIQFun, show Complex.I * (s : ℂ) * (ξ j : ℂ) = ((s * ξ j : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- $L^\infty(\mathbb{R}^n)$ symbol corresponding to `expIQFun`. -/
def expIQSymbol (j : Fin n) (s : ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_top_of_bound (E := ℂ) (Continuous.aestronglyMeasurable (by unfold expIQFun; fun_prop)) 1
    (.of_forall fun ξ ↦ (norm_expIQFun j s ξ).le)).toLp _

private lemma coeFn_expIQSymbol (j : Fin n) (s : ℝ) :
    (⇑(expIQSymbol j s) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] expIQFun j s :=
  MemLp.coeFn_toLp _

/-- One-parameter unitary group $e^{is Q_j}$. -/
def expIQ (j : Fin n) (s : ℝ) : L2Rn n →L[ℂ] L2Rn n := Lp.multiplicationOperator (expIQSymbol j s)
/-- One-parameter unitary group $e^{s P_j}$. -/
def expSP (j : Fin n) (s : ℝ) : L2Rn n →L[ℂ] L2Rn n :=
  (Lp.compMeasurePreservingₗᵢ ℂ (· + s • EuclideanSpace.single j (1 : ℝ))
    (measurePreserving_add_right volume _)).toContinuousLinearMap

theorem coeFn_expIQ (j : Fin n) (s : ℝ) (φ : L2Rn n) :
    (⇑(expIQ j s φ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (Complex.I * s * (ξ j : ℂ)) * φ ξ := by
  filter_upwards [Lp.multiplicationOperator_ae (E := ℂ) (expIQSymbol j s) φ,
    coeFn_expIQSymbol j s] with ξ hm hs; rw [expIQ, hm, smul_eq_mul, hs]; rfl

theorem coeFn_expSP (j : Fin n) (s : ℝ) (φ : L2Rn n) :
    (⇑(expSP j s φ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ φ (ξ + s • EuclideanSpace.single j (1 : ℝ)) := by
  rw [expSP, LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply_coe]
  exact Lp.coeFn_compMeasurePreserving φ (measurePreserving_add_right volume _)

theorem norm_expIQ_apply (j : Fin n) (s : ℝ) (φ : L2Rn n) : ‖expIQ j s φ‖ = ‖φ‖ :=
  Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
    ((coeFn_expIQSymbol j s).mono fun ξ hξ ↦ by rw [hξ, norm_expIQFun]) φ
theorem norm_expSP_apply (j : Fin n) (s : ℝ) (φ : L2Rn n) : ‖expSP j s φ‖ = ‖φ‖ :=
  LinearIsometry.norm_map _ φ
@[simp] theorem expIQ_zero (j : Fin n) :
    expIQ (n := n) j 0 = ContinuousLinearMap.id ℂ (L2Rn n) := by
  ext1 φ; apply Lp.ext; filter_upwards [coeFn_expIQ j 0 φ] with ξ hξ; simpa using hξ
@[simp] theorem expSP_zero (j : Fin n) :
    expSP (n := n) j 0 = ContinuousLinearMap.id ℂ (L2Rn n) := by
  ext1 φ; apply Lp.ext; filter_upwards [coeFn_expSP j 0 φ] with ξ hξ; simpa using hξ

theorem expIQ_add (j : Fin n) (s t : ℝ) : expIQ (n := n) j (s + t) = expIQ j s ∘L expIQ j t := by
  ext1 φ; apply Lp.ext
  filter_upwards [coeFn_expIQ j (s + t) φ, coeFn_expIQ j s (expIQ j t φ),
    coeFn_expIQ j t φ] with ξ hst hs ht
  simp only [ContinuousLinearMap.comp_apply] at hs ⊢
  rw [hst, hs, ht, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem expSP_add (j : Fin n) (s t : ℝ) : expSP (n := n) j (s + t) = expSP j s ∘L expSP j t := by
  ext1 φ; apply Lp.ext
  have hqmp := (measurePreserving_add_right volume
    (s • EuclideanSpace.single j (1 : ℝ))).quasiMeasurePreserving
  filter_upwards [coeFn_expSP j (s + t) φ, coeFn_expSP j s (expSP j t φ),
    hqmp.ae_eq_comp (coeFn_expSP j t φ)] with ξ hst hs ht
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at hs ht ⊢
  rw [hst, hs, ht, add_smul, add_assoc]

@[simp] theorem adjoint_expIQ (j : Fin n) (s : ℝ) :
    ContinuousLinearMap.adjoint (expIQ (n := n) j s) = expIQ j (-s) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ φ ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_expIQ j (-s) ψ, coeFn_expIQ j s φ] with ξ h1 h2
  rw [h1, h2]; simp only [RCLike.inner_apply, map_mul]
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (ξ j : ℂ))) =
      Complex.exp (Complex.I * (s : ℂ) * (ξ j : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  rw [hconj]; ring

@[simp] theorem adjoint_expSP (j : Fin n) (s : ℝ) :
    ContinuousLinearMap.adjoint (expSP (n := n) j s) = expSP j (-s) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ φ ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ ξ, inner ℂ (expSP j (-s) ψ ξ) (φ ξ) =
      ∫ ξ, inner ℂ (ψ (ξ + (-s) • EuclideanSpace.single j (1 : ℝ))) (φ ξ) :=
    integral_congr_ae (by filter_upwards [coeFn_expSP j (-s) ψ] with ξ hξ; rw [hξ])
  have h2 : ∫ ξ, inner ℂ (ψ ξ) (expSP j s φ ξ) =
      ∫ ξ, inner ℂ (ψ ξ) (φ (ξ + s • EuclideanSpace.single j (1 : ℝ))) :=
    integral_congr_ae (by filter_upwards [coeFn_expSP j s φ] with ξ hξ; rw [hξ])
  rw [h1, h2, ← integral_add_right_eq_self (μ := volume) _ (s • EuclideanSpace.single j (1 : ℝ))]
  exact integral_congr_ae (.of_forall fun ξ ↦ by simp [neg_smul, add_assoc])

theorem schrodingerRep_horizRe (lam : ℝ) (j : Fin n) (s : ℝ) :
    schrodingerRep n lam (HeisenbergHn.horizRe j s) = expIQ j (lam * s) := by
  ext1 φ; apply Lp.ext
  filter_upwards [coeFn_schrodingerRep lam (HeisenbergHn.horizRe j s) φ,
    coeFn_expIQ j (lam * s) φ] with ξ h1 h2
  rw [h1, h2]
  have him : horizImVec n (s • EuclideanSpace.single j (1 : ℂ)) = 0 := by
    ext k; simp [PiLp.single_apply]; split_ifs <;> simp
  have hre : horizReVec n (s • EuclideanSpace.single j (1 : ℂ)) =
      s • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [PiLp.single_apply]; split_ifs <;> simp
  have hsum : ⟪s • EuclideanSpace.single j (1 : ℝ), ξ⟫_ℝ = s * ξ j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
      fun h ↦ absurd (Finset.mem_univ j) h]; simp [mul_comm]
  simp only [schrodingerFun_def, schrodingerPhase_def, HeisenbergHn.horizRe_horiz,
    HeisenbergHn.horizRe_vert] at *
  rw [him, hre, inner_zero_right]
  simp only [Complex.ofReal_zero, zero_add, add_zero, mul_zero]; rw [hsum]
  congr 2; push_cast; ring

theorem schrodingerRep_horizIm (lam : ℝ) (j : Fin n) (s : ℝ) :
    schrodingerRep n lam (HeisenbergHn.horizIm j s) = expSP j s := by
  ext1 φ; apply Lp.ext
  filter_upwards [coeFn_schrodingerRep lam (HeisenbergHn.horizIm j s) φ,
    coeFn_expSP j s φ] with ξ h1 h2
  rw [h1, h2]
  have hre : horizReVec n (s • EuclideanSpace.single j Complex.I) = 0 := by
    ext k; simp [PiLp.single_apply]; split_ifs <;> simp
  have him : horizImVec n (s • EuclideanSpace.single j Complex.I) =
      s • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [PiLp.single_apply]; split_ifs <;> simp
  simp only [schrodingerFun_def, schrodingerPhase_def, HeisenbergHn.horizIm_horiz,
    HeisenbergHn.horizIm_vert]
  rw [hre, him]; simp

theorem continuous_expIQ (lam : ℝ) (j : Fin n) (φ : L2Rn n) :
    Continuous (fun s : ℝ ↦ expIQ j (lam * s) φ) := by
  simp_rw [← schrodingerRep_horizRe]
  exact (continuous_schrodingerRep lam φ).comp <| (HeisenbergHn.toProd n).symm.continuous.comp
    ((continuous_id.smul continuous_const).prodMk continuous_const)
theorem continuous_expSP (j : Fin n) (φ : L2Rn n) : Continuous (fun s : ℝ ↦ expSP j s φ) := by
  simp_rw [← schrodingerRep_horizIm (lam := 1)]
  exact (continuous_schrodingerRep 1 φ).comp <| (HeisenbergHn.toProd n).symm.continuous.comp
    ((continuous_id.smul continuous_const).prodMk continuous_const)

/-- Strong $L^2$-derivative at $s = 0$ of $s \mapsto e^{is Q_j}\varphi$ on
$\mathcal{S}(\mathbb{R}^n)$. -/
theorem hasDerivAt_expIQ (j : Fin n) (φ : SchwartzRn n) :
    HasDerivAt (fun s : ℝ ↦ expIQ j s (schwartzToL2 n φ))
      (Complex.I • schwartzToL2 n (opQ j φ)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]; intro s hs
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hs).2
  let s' : ℕ → ℝ := fun k ↦ s (k + K)
  refine (tendsto_add_atTop_iff_nat K).mp <| tendsto_sub_nhds_zero_iff.mp <|
    l2_tendsto_zero_of_dominated
      (fun k ↦ slope (fun r : ℝ ↦ expIQ j r (schwartzToL2 n φ)) 0 (s' k) -
        Complex.I • schwartzToL2 n (opQ j φ))
      (fun k ξ ↦ ((s' k : ℂ)⁻¹ * (Complex.exp (Complex.I * (s' k : ℂ) * (ξ j : ℂ)) - 1) -
        Complex.I * (ξ j : ℂ)) * φ ξ)
      (fun ξ ↦ 4 * (SchwartzMap.seminorm ℝ 0 0 φ * (‖ξ‖ ^ 2 * ‖φ ξ‖)))
      (fun k ↦ by
        have hsl : slope (fun r : ℝ ↦ expIQ j r (schwartzToL2 n φ)) 0 (s' k) =
            (s' k)⁻¹ • (expIQ j (s' k) (schwartzToL2 n φ) - schwartzToL2 n φ) := by
          rw [slope_def_module, sub_zero, expIQ_zero, ContinuousLinearMap.id_apply]
        filter_upwards [Lp.coeFn_sub
            (slope (fun r : ℝ ↦ expIQ j r (schwartzToL2 n φ)) 0 (s' k))
            (Complex.I • schwartzToL2 n (opQ j φ)),
          hsl ▸ Lp.coeFn_smul (s' k)⁻¹ (expIQ j (s' k) (schwartzToL2 n φ) - schwartzToL2 n φ),
          Lp.coeFn_sub (expIQ j (s' k) (schwartzToL2 n φ)) (schwartzToL2 n φ),
          coeFn_expIQ j (s' k) (schwartzToL2 n φ), coeFn_schwartzToL2 φ,
          Lp.coeFn_smul Complex.I (schwartzToL2 n (opQ j φ)), coeFn_schwartzToL2 (opQ j φ)] with
          ξ hsub hsm hdiff hexp hφ hI hQ
        simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] at hsub hsm hdiff hI
        rw [hsub, hsm, hdiff, hexp, hφ, hI, hQ, opQ_apply]; push_cast; ring)
      (fun k ↦ (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖((s' k : ℂ)⁻¹ * (Complex.exp (Complex.I * (s' k : ℂ) * (ξ j : ℂ)) - 1) -
          Complex.I * (ξ j : ℂ)) * φ ξ‖ ^ 2).aestronglyMeasurable)
      (((φ.integrable_pow_mul volume 2).const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).const_mul 4)
      (fun k ↦ .of_forall fun ξ ↦ by
        have hxi : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
        have hexp : ‖Complex.exp (Complex.I * (s' k : ℂ) * (ξ j : ℂ)) - 1‖ ≤
            |s' k| * |ξ j| := by
          rw [mul_assoc, ← Complex.ofReal_mul]
          simpa [Real.norm_eq_abs, abs_mul] using
            Real.norm_exp_I_mul_ofReal_sub_one_le (x := s' k * ξ j)
        have h1 : ‖(s' k : ℂ)⁻¹ * (Complex.exp (Complex.I * (s' k : ℂ) * (ξ j : ℂ)) - 1)‖ ≤
            |ξ j| := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul,
            div_le_iff₀ (abs_pos.mpr (hK (k + K) (Nat.le_add_left K k)))]
          simpa [mul_comm] using hexp
        have h2 : ‖Complex.I * (ξ j : ℂ)‖ = |ξ j| := by simp [Complex.norm_real, Real.norm_eq_abs]
        have hfac : ‖(s' k : ℂ)⁻¹ * (Complex.exp (Complex.I * (s' k : ℂ) * (ξ j : ℂ)) - 1) -
            Complex.I * (ξ j : ℂ)‖ ≤ 2 * ‖ξ‖ := by
          linarith [norm_sub_le ((s' k : ℂ)⁻¹ *
            (Complex.exp (Complex.I * (s' k : ℂ) * (ξ j : ℂ)) - 1)) (Complex.I * (ξ j : ℂ))]
        have hφ : ‖φ ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
          simpa [pow_zero, one_mul] using SchwartzMap.norm_le_seminorm ℝ φ ξ
        have hsq1 : ‖(s' k : ℂ)⁻¹ * (Complex.exp (Complex.I * (s' k : ℂ) * (ξ j : ℂ)) - 1) -
            Complex.I * (ξ j : ℂ)‖ ^ 2 ≤ (2 * ‖ξ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hfac 2
        have hsq2 : ‖φ ξ‖ ^ 2 ≤ SchwartzMap.seminorm ℝ 0 0 φ * ‖φ ξ‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
        rw [norm_mul, mul_pow]
        calc _ ≤ (2 * ‖ξ‖) ^ 2 * (SchwartzMap.seminorm ℝ 0 0 φ * ‖φ ξ‖) := by gcongr
          _ = _ := by ring)
      (.of_forall fun ξ ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (ξ j : ℂ)))
            (Complex.I * (ξ j : ℂ)) 0 := by
          simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).mul_const
            (ξ j : ℂ)).cexp
        have hslope : Tendsto (fun k ↦ (s' k : ℂ)⁻¹ *
            (Complex.exp (Complex.I * (s' k : ℂ) * (ξ j : ℂ)) - 1)) atTop
            (𝓝 (Complex.I * (ξ j : ℂ))) :=
          ((hd.tendsto_slope_zero.comp hs).comp (tendsto_add_atTop_nat K)).congr
            (fun k ↦ by simp [s', Complex.real_smul])
        simpa using ((hslope.sub (tendsto_const_nhds (x := Complex.I * (ξ j : ℂ)))).mul_const
          (φ ξ)).norm.pow 2)

/-- Strong $L^2$-derivative at $s = 0$ of $s \mapsto e^{s P_j}\varphi$ on
$\mathcal{S}(\mathbb{R}^n)$. -/
theorem hasDerivAt_expSP (j : Fin n) (φ : SchwartzRn n) :
    HasDerivAt (fun s : ℝ ↦ expSP j s (schwartzToL2 n φ)) (schwartzToL2 n (opP j φ)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]; intro s hs
  have hs_bd : ∀ᶠ k in atTop, |s k| ≤ 1 :=
    ((tendsto_order.mp (tendsto_nhdsWithin_iff.mp hs).1.abs).2 1 (by norm_num)).mono
      fun _ h ↦ h.le
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hs_bd.and (tendsto_nhdsWithin_iff.mp hs).2)
  let s' : ℕ → ℝ := fun k ↦ s (k + K)
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  let l : ℕ := (volume : Measure (EuclideanSpace ℝ (Fin n))).integrablePower
  let ψ : SchwartzRn n := opP j φ
  let S := (Finset.Iic (l, 0)).sup (schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin n)) ℂ) ψ
  have hS_bd : ∀ η, (1 + ‖η‖) ^ l * ‖ψ η‖ ≤ 2 ^ l * S := fun η ↦ by
    have hS_eq : S = (Finset.Iic (l, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ := rfl
    rw [hS_eq]
    simpa [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (l, 0)) (k := l) (n := 0)
        le_rfl le_rfl ψ η
  let C : ℝ := (2 ^ l + 1) * (2 ^ l * S)
  have hS_nn : 0 ≤ S := apply_nonneg _ _
  refine (tendsto_add_atTop_iff_nat K).mp <| tendsto_sub_nhds_zero_iff.mp ?_
  change Tendsto (fun k ↦ slope (fun r : ℝ ↦ expSP j r (schwartzToL2 n φ)) 0 (s' k) -
    schwartzToL2 n (opP j φ)) atTop (𝓝 0)
  refine l2_tendsto_zero_of_dominated
      (fun k ↦ slope (fun r : ℝ ↦ expSP j r (schwartzToL2 n φ)) 0 (s' k) -
        schwartzToL2 n (opP j φ))
      (fun k ξ ↦ (s' k : ℂ)⁻¹ * (φ (ξ + s' k • e) - φ ξ) - ψ ξ)
      (fun ξ ↦ C ^ 2 * (1 + ‖ξ‖) ^ (-(l : ℝ)))
      (fun k ↦ by
        have hsl : slope (fun r : ℝ ↦ expSP j r (schwartzToL2 n φ)) 0 (s' k) =
            (s' k)⁻¹ • (expSP j (s' k) (schwartzToL2 n φ) - schwartzToL2 n φ) := by
          rw [slope_def_module, sub_zero, expSP_zero, ContinuousLinearMap.id_apply]
        have hqmp := (measurePreserving_add_right volume (s' k • e)).quasiMeasurePreserving
        filter_upwards [Lp.coeFn_sub
            (slope (fun r : ℝ ↦ expSP j r (schwartzToL2 n φ)) 0 (s' k)) (schwartzToL2 n (opP j φ)),
          hsl ▸ Lp.coeFn_smul (s' k)⁻¹ (expSP j (s' k) (schwartzToL2 n φ) - schwartzToL2 n φ),
          Lp.coeFn_sub (expSP j (s' k) (schwartzToL2 n φ)) (schwartzToL2 n φ),
          coeFn_expSP j (s' k) (schwartzToL2 n φ), hqmp.ae_eq_comp (coeFn_schwartzToL2 φ),
          coeFn_schwartzToL2 φ, coeFn_schwartzToL2 (opP j φ)] with
          ξ hsub hsm hdiff hexp hφs hφ hψ
        simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul] at hsub hsm hdiff
        simp only [Function.comp_apply] at hφs
        rw [hsub, hsm, hdiff, hexp, hφs, hφ, hψ]; dsimp [ψ]; push_cast; rfl)
      (fun k ↦ (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖(s' k : ℂ)⁻¹ * (φ (ξ + s' k • e) - φ ξ) - ψ ξ‖ ^ 2).aestronglyMeasurable)
      ((MeasureTheory.Measure.integrable_pow_neg_integrablePower volume).const_mul (C ^ 2))
      (fun k ↦ .of_forall fun ξ ↦ by
        have hkc := hK (k + K) (Nat.le_add_left K k)
        have he_norm : ‖e‖ ≤ 1 := by simp [e]
        have hline : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ φ (ξ + (u * s' k) • e))
            ((s' k : ℂ) * ψ (ξ + (t * s' k) • e)) t := fun t _ ↦ by
          convert (φ.hasFDerivAt (ξ + (t * s' k) • e)).comp_hasDerivAt t
            (((hasDerivAt_id t).mul_const (s' k)).smul_const e |>.const_add ξ) using 1
          · rfl
          · have hψ_eq : ψ (ξ + (t * s' k) • e) = fderiv ℝ φ (ξ + (t * s' k) • e) e := by
              rw [show ψ = opP j φ from rfl, opP_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
            rw [hψ_eq, one_mul, ContinuousLinearMap.map_smul, Complex.real_smul]
        have hmvt_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖(s' k : ℂ) * ψ (ξ + (t * s' k) • e)‖ ≤
            |s' k| * (2 ^ l * (2 ^ l * S) * (1 + ‖ξ‖) ^ (-(l : ℝ))) := fun t ht ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_
            (abs_nonneg _)
          have h1 : ‖(t * s' k) • e‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
            calc t * |s' k| * ‖e‖ ≤ 1 * 1 * 1 :=
                  mul_le_mul (mul_le_mul ht.2 hkc.1 (abs_nonneg _) zero_le_one)
                    he_norm (norm_nonneg _) (by positivity)
              _ = 1 := by ring
          have htri : 1 + ‖ξ‖ ≤ 2 * (1 + ‖ξ + (t * s' k) • e‖) := by
            have hle := (norm_sub_le (ξ + (t * s' k) • e) ((t * s' k) • e)).trans
              (add_le_add_right h1 _)
            rw [add_sub_cancel_right] at hle; linarith [norm_nonneg (ξ + (t * s' k) • e)]
          have hpos1 : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
          rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos hpos1 l), mul_comm (‖ψ _‖)]
          calc (1 + ‖ξ‖) ^ l * ‖ψ (ξ + (t * s' k) • e)‖
              ≤ 2 ^ l * ((1 + ‖ξ + (t * s' k) • e‖) ^ l * ‖ψ (ξ + (t * s' k) • e)‖) := by
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
                  (by rw [← mul_pow]; exact pow_le_pow_left₀ hpos1.le htri l) (norm_nonneg _)
            _ ≤ 2 ^ l * (2 ^ l * S) := mul_le_mul_of_nonneg_left (hS_bd _) (by positivity)
        have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
          (fun t ht ↦ (hline t ht).hasDerivWithinAt)
          (fun t ht ↦ hmvt_bd t ⟨ht.1, le_of_lt ht.2⟩)
        simp only [zero_mul, zero_smul, add_zero, one_mul] at hmvt
        have h1 : ‖(s' k : ℂ)⁻¹ * (φ (ξ + s' k • e) - φ ξ)‖ ≤
            2 ^ l * (2 ^ l * S) * (1 + ‖ξ‖) ^ (-(l : ℝ)) := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul,
            div_le_iff₀ (abs_pos.mpr hkc.2)]; simpa [mul_comm] using hmvt
        have h2 : ‖ψ ξ‖ ≤ 2 ^ l * S * (1 + ‖ξ‖) ^ (-(l : ℝ)) := by
          have hpos1 : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
          rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos hpos1 l), mul_comm]; exact hS_bd ξ
        have hdiff : ‖(s' k : ℂ)⁻¹ * (φ (ξ + s' k • e) - φ ξ) - ψ ξ‖ ≤
            C * (1 + ‖ξ‖) ^ (-(l : ℝ)) := (norm_sub_le _ _).trans <| by
          calc _ ≤ 2 ^ l * (2 ^ l * S) * (1 + ‖ξ‖) ^ (-(l : ℝ)) +
                2 ^ l * S * (1 + ‖ξ‖) ^ (-(l : ℝ)) := add_le_add h1 h2
            _ = C * (1 + ‖ξ‖) ^ (-(l : ℝ)) := by dsimp [C]; ring
        have hpow1 : (1 + ‖ξ‖) ^ (-(l : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [norm_nonneg ξ])
            (Nat.cast_nonneg l))
        calc ‖(s' k : ℂ)⁻¹ * (φ (ξ + s' k • e) - φ ξ) - ψ ξ‖ ^ 2
              ≤ (C * (1 + ‖ξ‖) ^ (-(l : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
          _ = C ^ 2 * ((1 + ‖ξ‖) ^ (-(l : ℝ)) * (1 + ‖ξ‖) ^ (-(l : ℝ))) := by ring
          _ ≤ C ^ 2 * (1 * (1 + ‖ξ‖) ^ (-(l : ℝ))) := by gcongr
          _ = C ^ 2 * (1 + ‖ξ‖) ^ (-(l : ℝ)) := by ring)
      (.of_forall fun ξ ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ φ (ξ + r • e)) (ψ ξ) 0 := by
          convert (φ.hasFDerivAt (ξ + (0 : ℝ) • e)).comp_hasDerivAt 0
            (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add ξ) using 1
          · rfl
          · simp [ψ, e, opP_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hslope : Tendsto (fun k ↦ (s' k : ℂ)⁻¹ * (φ (ξ + s' k • e) - φ ξ))
            atTop (𝓝 (ψ ξ)) :=
          ((hd.tendsto_slope_zero.comp hs).comp (tendsto_add_atTop_nat K)).congr
            (fun k ↦ by simp [s', Complex.real_smul])
        simpa using (hslope.sub (tendsto_const_nhds (x := ψ ξ))).norm.pow 2)

end QP

/-! ### Left-Invariant Vector Fields $X_j$, $Y_j$, Brackets, and Integration by Parts -/

section VectorFields

variable {n : ℕ}

/-- Coordinate direction $\partial_{x_j}$ in $\mathbb{C}^n \times \mathbb{R}$. -/
def dirX (j : Fin n) : EuclideanSpace ℂ (Fin n) × ℝ := (EuclideanSpace.single j (1 : ℂ), 0)
/-- Coordinate direction $\partial_{y_j}$ in $\mathbb{C}^n \times \mathbb{R}$. -/
def dirY (j : Fin n) : EuclideanSpace ℂ (Fin n) × ℝ := (EuclideanSpace.single j Complex.I, 0)
/-- Vertical coordinate direction $\partial_t$ in $\mathbb{C}^n \times \mathbb{R}$. -/
def dirT (n : ℕ) : EuclideanSpace ℂ (Fin n) × ℝ := (0, 1)

theorem dirX_def (j : Fin n) :
    dirX j = ((EuclideanSpace.single j (1 : ℂ), 0) : EuclideanSpace ℂ (Fin n) × ℝ) := rfl
theorem dirY_def (j : Fin n) :
    dirY j = ((EuclideanSpace.single j Complex.I, 0) : EuclideanSpace ℂ (Fin n) × ℝ) := rfl
theorem dirT_def (n : ℕ) :
    dirT n = ((0, 1) : EuclideanSpace ℂ (Fin n) × ℝ) := rfl

private lemma hasTemperateGrowth_half_im (j : Fin n) :
    (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      (1 / 2 : ℂ) * ((zt.1 j).im : ℂ)).HasTemperateGrowth := by
  let L : (EuclideanSpace ℂ (Fin n) × ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight Complex.imCLM (1 / 2 : ℂ)).comp
      (((EuclideanSpace.proj j).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ))
  exact (show (⇑L : _ → ℂ) = fun zt ↦ (1 / 2 : ℂ) * ((zt.1 j).im : ℂ) from
    funext fun zt ↦ by simp [L, Complex.real_smul, mul_comm]) ▸ L.hasTemperateGrowth

private lemma hasTemperateGrowth_half_re (j : Fin n) :
    (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      (1 / 2 : ℂ) * ((zt.1 j).re : ℂ)).HasTemperateGrowth := by
  let L : (EuclideanSpace ℂ (Fin n) × ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight Complex.reCLM (1 / 2 : ℂ)).comp
      (((EuclideanSpace.proj j).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ))
  exact (show (⇑L : _ → ℂ) = fun zt ↦ (1 / 2 : ℂ) * ((zt.1 j).re : ℂ) from
    funext fun zt ↦ by simp [L, Complex.real_smul, mul_comm]) ▸ L.hasTemperateGrowth

/-- Left-invariant vector field $X_j = \partial_{x_j} + \frac{1}{2} y_j \partial_t$. -/
def vecX (j : Fin n) : SchwartzHn n →L[ℂ] SchwartzHn n :=
  LineDeriv.lineDerivOpCLM ℂ (SchwartzHn n) (dirX j) +
    (SchwartzMap.smulLeftCLM ℂ
      (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦ (1 / 2 : ℂ) * ((zt.1 j).im : ℂ))).comp
      (LineDeriv.lineDerivOpCLM ℂ (SchwartzHn n) (dirT n))

/-- Left-invariant vector field $Y_j = \partial_{y_j} - \frac{1}{2} x_j \partial_t$. -/
def vecY (j : Fin n) : SchwartzHn n →L[ℂ] SchwartzHn n :=
  LineDeriv.lineDerivOpCLM ℂ (SchwartzHn n) (dirY j) -
    (SchwartzMap.smulLeftCLM ℂ
      (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦ (1 / 2 : ℂ) * ((zt.1 j).re : ℂ))).comp
      (LineDeriv.lineDerivOpCLM ℂ (SchwartzHn n) (dirT n))

/-- Vertical vector field $T = \partial_t$. -/
def vecT (n : ℕ) : SchwartzHn n →L[ℂ] SchwartzHn n :=
  LineDeriv.lineDerivOpCLM ℂ (SchwartzHn n) (dirT n)

@[simp] theorem vecX_apply (j : Fin n) (f : SchwartzHn n) (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    vecX j f zt = ∂_{dirX j} f zt + (1 / 2 : ℂ) * ((zt.1 j).im : ℂ) * ∂_{dirT n} f zt := by
  simp only [vecX, add_apply, ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_half_im j), smul_eq_mul]

@[simp] theorem vecY_apply (j : Fin n) (f : SchwartzHn n) (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    vecY j f zt = ∂_{dirY j} f zt - (1 / 2 : ℂ) * ((zt.1 j).re : ℂ) * ∂_{dirT n} f zt := by
  simp only [vecY, sub_apply, ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_half_re j), smul_eq_mul]

@[simp] theorem vecT_apply (f : SchwartzHn n) (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    vecT n f zt = ∂_{dirT n} f zt := rfl

/-- Directional derivative along the left-invariant vector field $X_j$ on $\mathbb{H}^n$. -/
def rawVecX (j : Fin n) (F : HeisenbergHn n → ℂ) (g : HeisenbergHn n) : ℂ :=
  deriv (fun r : ℝ ↦ F (g * HeisenbergHn.horizRe j r)) 0
/-- Directional derivative along the left-invariant vector field $Y_j$ on $\mathbb{H}^n$. -/
def rawVecY (j : Fin n) (F : HeisenbergHn n → ℂ) (g : HeisenbergHn n) : ℂ :=
  deriv (fun r : ℝ ↦ F (g * HeisenbergHn.horizIm j r)) 0
/-- Central derivative $\partial_t$ on $\mathbb{H}^n$. -/
def rawVecT (F : HeisenbergHn n → ℂ) (g : HeisenbergHn n) : ℂ :=
  deriv (fun r : ℝ ↦ F (g * HeisenbergHn.vertCurve r)) 0
/-- Pointwise left translation $(L_h F)(g) = F(h^{-1} g)$ on $\mathbb{H}^n$. -/
def leftTransFun (h : HeisenbergHn n) (F : HeisenbergHn n → ℂ) : HeisenbergHn n → ℂ :=
  fun g ↦ F (h⁻¹ * g)

theorem rawVecX_def (j : Fin n) (F : HeisenbergHn n → ℂ) (g : HeisenbergHn n) :
    rawVecX j F g = deriv (fun r : ℝ ↦ F (g * HeisenbergHn.horizRe j r)) 0 := rfl
theorem rawVecY_def (j : Fin n) (F : HeisenbergHn n → ℂ) (g : HeisenbergHn n) :
    rawVecY j F g = deriv (fun r : ℝ ↦ F (g * HeisenbergHn.horizIm j r)) 0 := rfl
theorem rawVecT_def (F : HeisenbergHn n → ℂ) (g : HeisenbergHn n) :
    rawVecT F g = deriv (fun r : ℝ ↦ F (g * HeisenbergHn.vertCurve r)) 0 := rfl
theorem leftTransFun_def (h : HeisenbergHn n) (F : HeisenbergHn n → ℂ) :
    leftTransFun h F = fun g ↦ F (h⁻¹ * g) := rfl
theorem leftTransFun_apply (h : HeisenbergHn n) (F : HeisenbergHn n → ℂ) (g : HeisenbergHn n) :
    leftTransFun h F g = F (h⁻¹ * g) := rfl

theorem rawVecX_leftTrans (j : Fin n) (h : HeisenbergHn n) (F : HeisenbergHn n → ℂ)
    (g : HeisenbergHn n) : rawVecX j (leftTransFun h F) g = rawVecX j F (h⁻¹ * g) := by
  simp only [rawVecX, leftTransFun, mul_assoc]
theorem rawVecY_leftTrans (j : Fin n) (h : HeisenbergHn n) (F : HeisenbergHn n → ℂ)
    (g : HeisenbergHn n) : rawVecY j (leftTransFun h F) g = rawVecY j F (h⁻¹ * g) := by
  simp only [rawVecY, leftTransFun, mul_assoc]
theorem rawVecT_leftTrans (h : HeisenbergHn n) (F : HeisenbergHn n → ℂ) (g : HeisenbergHn n) :
    rawVecT (leftTransFun h F) g = rawVecT F (h⁻¹ * g) := by
  simp only [rawVecT, leftTransFun, mul_assoc]

private lemma hasDerivAt_toProd_horizRe (j : Fin n) (g : HeisenbergHn n) :
    HasDerivAt (fun r : ℝ ↦ HeisenbergHn.toProd n (g * HeisenbergHn.horizRe j r))
      (dirX j + ((1 / 2 : ℝ) * (g.horiz j).im) • dirT n) 0 := by
  rw [show (fun r : ℝ ↦ HeisenbergHn.toProd n (g * HeisenbergHn.horizRe j r)) = fun r ↦
      HeisenbergHn.toProd n g + r • (dirX j + ((1 / 2 : ℝ) * (g.horiz j).im) • dirT n) from
      funext fun r ↦ by
        ext k
        · simp [HeisenbergHn.mul_horizRe, dirX, dirT]
        · simp [HeisenbergHn.mul_horizRe, dirX, dirT]; ring]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (dirX j + ((1 / 2 : ℝ) * (g.horiz j).im) • dirT n)).const_add (HeisenbergHn.toProd n g)

private lemma hasDerivAt_toProd_horizIm (j : Fin n) (g : HeisenbergHn n) :
    HasDerivAt (fun r : ℝ ↦ HeisenbergHn.toProd n (g * HeisenbergHn.horizIm j r))
      (dirY j - ((1 / 2 : ℝ) * (g.horiz j).re) • dirT n) 0 := by
  rw [show (fun r : ℝ ↦ HeisenbergHn.toProd n (g * HeisenbergHn.horizIm j r)) = fun r ↦
      HeisenbergHn.toProd n g + r • (dirY j - ((1 / 2 : ℝ) * (g.horiz j).re) • dirT n) from
      funext fun r ↦ by
        ext k
        · simp [HeisenbergHn.mul_horizIm, dirY, dirT]
        · simp [HeisenbergHn.mul_horizIm, dirY, dirT]; ring]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (dirY j - ((1 / 2 : ℝ) * (g.horiz j).re) • dirT n)).const_add (HeisenbergHn.toProd n g)

private lemma hasDerivAt_toProd_vertCurve (g : HeisenbergHn n) :
    HasDerivAt (fun r : ℝ ↦ HeisenbergHn.toProd n (g * HeisenbergHn.vertCurve r)) (dirT n) 0 := by
  rw [show (fun r : ℝ ↦ HeisenbergHn.toProd n (g * HeisenbergHn.vertCurve r)) = fun r ↦
      HeisenbergHn.toProd n g + r • dirT n from
      funext fun r ↦ by ext k <;> simp [HeisenbergHn.mul_vertCurve, dirT]]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dirT n)).const_add (HeisenbergHn.toProd n g)

theorem rawVecX_eq_fderiv (j : Fin n) {F : HeisenbergHn n → ℂ} {g : HeisenbergHn n}
    (hF : DifferentiableAt ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g)) :
    rawVecX j F g =
      fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) (dirX j) +
        (1 / 2 : ℂ) * ((g.horiz j).im : ℂ) *
          fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) (dirT n) := by
  have hF' : HasFDerivAt (F ∘ (HeisenbergHn.toProd n).symm)
      (fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g))
      (HeisenbergHn.toProd n (g * HeisenbergHn.horizRe j 0)) := by simpa using hF.hasFDerivAt
  rw [rawVecX, show (fun r : ℝ ↦ F (g * HeisenbergHn.horizRe j r)) =
      (F ∘ (HeisenbergHn.toProd n).symm) ∘
        (fun r ↦ HeisenbergHn.toProd n (g * HeisenbergHn.horizRe j r)) from rfl,
    (hF'.comp_hasDerivAt 0 (hasDerivAt_toProd_horizRe j g)).deriv]
  simp [map_add, map_smul, Complex.real_smul, mul_assoc]

theorem rawVecY_eq_fderiv (j : Fin n) {F : HeisenbergHn n → ℂ} {g : HeisenbergHn n}
    (hF : DifferentiableAt ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g)) :
    rawVecY j F g =
      fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) (dirY j) -
        (1 / 2 : ℂ) * ((g.horiz j).re : ℂ) *
          fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) (dirT n) := by
  have hF' : HasFDerivAt (F ∘ (HeisenbergHn.toProd n).symm)
      (fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g))
      (HeisenbergHn.toProd n (g * HeisenbergHn.horizIm j 0)) := by simpa using hF.hasFDerivAt
  rw [rawVecY, show (fun r : ℝ ↦ F (g * HeisenbergHn.horizIm j r)) =
      (F ∘ (HeisenbergHn.toProd n).symm) ∘
        (fun r ↦ HeisenbergHn.toProd n (g * HeisenbergHn.horizIm j r)) from rfl,
    (hF'.comp_hasDerivAt 0 (hasDerivAt_toProd_horizIm j g)).deriv]
  simp [map_sub, map_smul, Complex.real_smul, mul_assoc]

theorem rawVecT_eq_fderiv {F : HeisenbergHn n → ℂ} {g : HeisenbergHn n}
    (hF : DifferentiableAt ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g)) :
    rawVecT F g =
      fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) (dirT n) := by
  have hF' : HasFDerivAt (F ∘ (HeisenbergHn.toProd n).symm)
      (fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g))
      (HeisenbergHn.toProd n (g * HeisenbergHn.vertCurve 0)) := by simpa using hF.hasFDerivAt
  rw [rawVecT, show (fun r : ℝ ↦ F (g * HeisenbergHn.vertCurve r)) =
      (F ∘ (HeisenbergHn.toProd n).symm) ∘
        (fun r ↦ HeisenbergHn.toProd n (g * HeisenbergHn.vertCurve r)) from rfl,
    (hF'.comp_hasDerivAt 0 (hasDerivAt_toProd_vertCurve g)).deriv]

theorem rawVecX_schwartz (j : Fin n) (f : SchwartzHn n) (g : HeisenbergHn n) :
    rawVecX j (f ∘ HeisenbergHn.toProd n) g = vecX j f (HeisenbergHn.toProd n g) := by
  rw [rawVecX_eq_fderiv j (by simpa [Function.comp_def] using f.differentiableAt), vecX_apply]
  simp [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv]
theorem rawVecY_schwartz (j : Fin n) (f : SchwartzHn n) (g : HeisenbergHn n) :
    rawVecY j (f ∘ HeisenbergHn.toProd n) g = vecY j f (HeisenbergHn.toProd n g) := by
  rw [rawVecY_eq_fderiv j (by simpa [Function.comp_def] using f.differentiableAt), vecY_apply]
  simp [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv]
theorem rawVecT_schwartz (f : SchwartzHn n) (g : HeisenbergHn n) :
    rawVecT (f ∘ HeisenbergHn.toProd n) g = vecT n f (HeisenbergHn.toProd n g) := by
  rw [rawVecT_eq_fderiv (by simpa [Function.comp_def] using f.differentiableAt), vecT_apply]
  simp [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma fderiv_comp_symm_fderiv_comm {G : EuclideanSpace ℂ (Fin n) × ℝ → ℂ}
    (hG : ContDiff ℝ 2 G) (x u v : EuclideanSpace ℂ (Fin n) × ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ G y v) x u = fderiv ℝ (fun y ↦ fderiv ℝ G y u) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const u)]
  simpa using (hG.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq u v

private lemma hasFDerivAt_half_re (k : Fin n) (x : EuclideanSpace ℂ (Fin n) × ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) × ℝ ↦ (1 / 2 : ℂ) * ((y.1 k).re : ℂ))
      ((ContinuousLinearMap.smulRight Complex.reCLM (1 / 2 : ℂ)).comp
        (((EuclideanSpace.proj k).restrictScalars ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ))) x := by
  convert ((ContinuousLinearMap.smulRight Complex.reCLM (1 / 2 : ℂ)).comp
    (((EuclideanSpace.proj k).restrictScalars ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ))).hasFDerivAt using 1
  funext y; simp [Complex.real_smul, mul_comm]

private lemma hasFDerivAt_half_im (k : Fin n) (x : EuclideanSpace ℂ (Fin n) × ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) × ℝ ↦ (1 / 2 : ℂ) * ((y.1 k).im : ℂ))
      ((ContinuousLinearMap.smulRight Complex.imCLM (1 / 2 : ℂ)).comp
        (((EuclideanSpace.proj k).restrictScalars ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ))) x := by
  convert ((ContinuousLinearMap.smulRight Complex.imCLM (1 / 2 : ℂ)).comp
    (((EuclideanSpace.proj k).restrictScalars ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ))).hasFDerivAt using 1
  funext y; simp [Complex.real_smul, mul_comm]

private lemma fderiv_rawVec_aux {G : EuclideanSpace ℂ (Fin n) × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (w : EuclideanSpace ℂ (Fin n) × ℝ) {c : EuclideanSpace ℂ (Fin n) × ℝ → ℂ}
    {cL : (EuclideanSpace ℂ (Fin n) × ℝ) →L[ℝ] ℂ}
    (hc : ∀ y, HasFDerivAt c cL y) (x v : EuclideanSpace ℂ (Fin n) × ℝ) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ G y w + c y * fderiv ℝ G y (dirT n)) x ∧
      fderiv ℝ (fun y ↦ fderiv ℝ G y w + c y * fderiv ℝ G y (dirT n)) x v =
        fderiv ℝ (fun y ↦ fderiv ℝ G y w) x v + cL v * fderiv ℝ G x (dirT n) +
          c x * fderiv ℝ (fun y ↦ fderiv ℝ G y (dirT n)) x v := by
  have hd1 := (((hG.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := w))).differentiable one_ne_zero x).hasFDerivAt
  have hdT := (((hG.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := dirT n))).differentiable one_ne_zero x).hasFDerivAt
  have htot : HasFDerivAt (fun y ↦ fderiv ℝ G y w + c y * fderiv ℝ G y (dirT n))
      (fderiv ℝ (fun x ↦ fderiv ℝ G x w) x +
        (c x • fderiv ℝ (fun x ↦ fderiv ℝ G x (dirT n)) x + fderiv ℝ G x (dirT n) • cL)) x :=
    hd1.add ((hc x).mul hdT)
  refine ⟨htot.differentiableAt, ?_⟩
  rw [htot.fderiv]; simp [smul_eq_mul]; ring

private lemma rawVec_lin_comm {F : HeisenbergHn n → ℂ}
    (hF : ContDiff ℝ 2 (F ∘ (HeisenbergHn.toProd n).symm))
    (D₁ D₂ : (HeisenbergHn n → ℂ) → HeisenbergHn n → ℂ)
    (w₁ w₂ : EuclideanSpace ℂ (Fin n) × ℝ) (c₁ c₂ : EuclideanSpace ℂ (Fin n) × ℝ → ℂ)
    {c₁L c₂L : (EuclideanSpace ℂ (Fin n) × ℝ) →L[ℝ] ℂ}
    (hc₁ : ∀ y, HasFDerivAt c₁ c₁L y) (hc₂ : ∀ y, HasFDerivAt c₂ c₂L y)
    (hc₁T : c₁L (dirT n) = 0) (hc₂T : c₂L (dirT n) = 0)
    (hD₁ : ∀ {H : HeisenbergHn n → ℂ} {g},
      DifferentiableAt ℝ (H ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) →
      D₁ H g = fderiv ℝ (H ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) w₁ +
        c₁ (HeisenbergHn.toProd n g) *
          fderiv ℝ (H ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) (dirT n))
    (hD₂ : ∀ {H : HeisenbergHn n → ℂ} {g},
      DifferentiableAt ℝ (H ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) →
      D₂ H g = fderiv ℝ (H ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) w₂ +
        c₂ (HeisenbergHn.toProd n g) *
          fderiv ℝ (H ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) (dirT n))
    (g : HeisenbergHn n) :
    D₁ (D₂ F) g - D₂ (D₁ F) g = (c₂L w₁ - c₁L w₂) *
      fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) (HeisenbergHn.toProd n g) (dirT n) := by
  let G := F ∘ (HeisenbergHn.toProd n).symm
  let x := HeisenbergHn.toProd n g
  have h1_eq : D₁ F ∘ (HeisenbergHn.toProd n).symm = fun y ↦
      fderiv ℝ G y w₁ + c₁ y * fderiv ℝ G y (dirT n) := funext fun y ↦
    hD₁ (g := (HeisenbergHn.toProd n).symm y)
      ((hF.of_le (by norm_num)).differentiable one_ne_zero y)
  have h2_eq : D₂ F ∘ (HeisenbergHn.toProd n).symm = fun y ↦
      fderiv ℝ G y w₂ + c₂ y * fderiv ℝ G y (dirT n) := funext fun y ↦
    hD₂ (g := (HeisenbergHn.toProd n).symm y)
      ((hF.of_le (by norm_num)).differentiable one_ne_zero y)
  have hc1 := fun v ↦ fderiv_rawVec_aux hF w₁ hc₁ x v
  have hc2 := fun v ↦ fderiv_rawVec_aux hF w₂ hc₂ x v
  rw [hD₁ (h2_eq ▸ (hc2 w₁).1), hD₂ (h1_eq ▸ (hc1 w₂).1)]
  change fderiv ℝ (D₂ F ∘ (HeisenbergHn.toProd n).symm) x w₁ +
      c₁ x * fderiv ℝ (D₂ F ∘ (HeisenbergHn.toProd n).symm) x (dirT n) -
      (fderiv ℝ (D₁ F ∘ (HeisenbergHn.toProd n).symm) x w₂ +
        c₂ x * fderiv ℝ (D₁ F ∘ (HeisenbergHn.toProd n).symm) x (dirT n)) = _
  rw [h2_eq, (hc2 w₁).2, (hc2 (dirT n)).2, h1_eq, (hc1 w₂).2, (hc1 (dirT n)).2,
    fderiv_comp_symm_fderiv_comm hF x w₁ w₂, fderiv_comp_symm_fderiv_comm hF x (dirT n) w₂,
    fderiv_comp_symm_fderiv_comm hF x (dirT n) w₁, hc₁T, hc₂T]; ring

/-- Heisenberg bracket (`\label{bracket}`): $[X_j, Y_k] = -\delta_{jk}\partial_t$ on $C^2$
functions. -/
theorem rawVecX_rawVecY_comm (j k : Fin n) {F : HeisenbergHn n → ℂ}
    (hF : ContDiff ℝ 2 (F ∘ (HeisenbergHn.toProd n).symm)) (g : HeisenbergHn n) :
    rawVecX j (rawVecY k F) g - rawVecY k (rawVecX j F) g =
      if j = k then -rawVecT F g else 0 := by
  have hcomm := rawVec_lin_comm hF (rawVecX j) (rawVecY k) (dirX j) (dirY k)
    (fun y ↦ (1 / 2 : ℂ) * ((y.1 j).im : ℂ)) (fun y ↦ -((1 / 2 : ℂ) * ((y.1 k).re : ℂ)))
    (hasFDerivAt_half_im j) (fun y ↦ (hasFDerivAt_half_re k y).neg)
    (by simp [dirT]) (by simp [dirT]) (fun h ↦ rawVecX_eq_fderiv j h)
    (fun h ↦ by rw [rawVecY_eq_fderiv k h]; simp only [HeisenbergHn.toProd_apply]; ring) g
  rw [hcomm, rawVecT_eq_fderiv ((hF.of_le (by norm_num)).differentiable one_ne_zero _)]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul, dirX, dirY]
  split_ifs with h1 <;> simp_all; ring

/-- Heisenberg bracket (`\label{bracket}`): $[X_j, X_k] = 0$ on $C^2$ functions. -/
theorem rawVecX_rawVecX_comm (j k : Fin n) {F : HeisenbergHn n → ℂ}
    (hF : ContDiff ℝ 2 (F ∘ (HeisenbergHn.toProd n).symm)) (g : HeisenbergHn n) :
    rawVecX j (rawVecX k F) g - rawVecX k (rawVecX j F) g = 0 := by
  rw [rawVec_lin_comm hF (rawVecX j) (rawVecX k) (dirX j) (dirX k)
    (fun y ↦ (1 / 2 : ℂ) * ((y.1 j).im : ℂ)) (fun y ↦ (1 / 2 : ℂ) * ((y.1 k).im : ℂ))
    (hasFDerivAt_half_im j) (hasFDerivAt_half_im k)
    (by simp [dirT]) (by simp [dirT]) (fun h ↦ rawVecX_eq_fderiv j h)
    (fun h ↦ rawVecX_eq_fderiv k h) g]
  simp [dirX, PiLp.single_apply]; split_ifs <;> simp

/-- Heisenberg bracket (`\label{bracket}`): $[Y_j, Y_k] = 0$ on $C^2$ functions. -/
theorem rawVecY_rawVecY_comm (j k : Fin n) {F : HeisenbergHn n → ℂ}
    (hF : ContDiff ℝ 2 (F ∘ (HeisenbergHn.toProd n).symm)) (g : HeisenbergHn n) :
    rawVecY j (rawVecY k F) g - rawVecY k (rawVecY j F) g = 0 := by
  rw [rawVec_lin_comm hF (rawVecY j) (rawVecY k) (dirY j) (dirY k)
    (fun y ↦ -((1 / 2 : ℂ) * ((y.1 j).re : ℂ))) (fun y ↦ -((1 / 2 : ℂ) * ((y.1 k).re : ℂ)))
    (fun y ↦ (hasFDerivAt_half_re j y).neg) (fun y ↦ (hasFDerivAt_half_re k y).neg)
    (by simp [dirT]) (by simp [dirT])
    (fun h ↦ by rw [rawVecY_eq_fderiv j h]; simp only [HeisenbergHn.toProd_apply]; ring)
    (fun h ↦ by rw [rawVecY_eq_fderiv k h]; simp only [HeisenbergHn.toProd_apply]; ring) g]
  simp [dirY, PiLp.single_apply]; split_ifs <;> simp

theorem vecX_vecY_comm (j k : Fin n) :
    vecX j ∘L vecY k - vecY k ∘L vecX j = if j = k then -vecT n else 0 := by
  ext f zt
  have hF : ContDiff ℝ 2 ((f ∘ HeisenbergHn.toProd n) ∘ (HeisenbergHn.toProd n).symm) := by
    simpa [Function.comp_def] using (f.smooth 2).of_le (by norm_num)
  have hcomm := rawVecX_rawVecY_comm j k hF ((HeisenbergHn.toProd n).symm zt)
  rw [show rawVecY k (f ∘ HeisenbergHn.toProd n) = vecY k f ∘ HeisenbergHn.toProd n from
      funext (rawVecY_schwartz k f),
    show rawVecX j (f ∘ HeisenbergHn.toProd n) = vecX j f ∘ HeisenbergHn.toProd n from
      funext (rawVecX_schwartz j f),
    rawVecX_schwartz, rawVecY_schwartz, rawVecT_schwartz] at hcomm
  by_cases hjk : j = k <;> simp_all [sub_apply, ContinuousLinearMap.comp_apply]

private lemma integrable_schwartz_smul_poly {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : SchwartzHn n) {H : EuclideanSpace ℂ (Fin n) × ℝ → V}
    (hHm : AEStronglyMeasurable H volume)
    (hH_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H zt‖ ≤ C * (1 + ‖zt‖) ^ k) :
    Integrable (fun zt ↦ f zt • H zt) (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)) := by
  have : (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rcases hH_bd with ⟨C, k, hbd⟩
  have hint : Integrable (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      |C| * (2 ^ k * (‖f zt‖ + ‖zt‖ ^ k * ‖f zt‖))) volume :=
    (((f.integrable_pow_mul volume 0).add (f.integrable_pow_mul volume k)).congr
      (.of_forall fun zt ↦ by simp)).const_mul (2 ^ k) |>.const_mul |C|
  refine hint.mono' (f.continuous.aestronglyMeasurable.smul hHm) (.of_forall fun zt ↦ ?_)
  rw [norm_smul]
  have hpow : (1 + ‖zt‖) ^ k ≤ 2 ^ k * (1 + ‖zt‖ ^ k) := by
    have hmax : 1 + ‖zt‖ ≤ 2 * max 1 ‖zt‖ := by linarith [le_max_left 1 ‖zt‖, le_max_right 1 ‖zt‖]
    calc (1 + ‖zt‖) ^ k ≤ (2 * max 1 ‖zt‖) ^ k := pow_le_pow_left₀ (by positivity) hmax k
      _ = 2 ^ k * (max 1 ‖zt‖) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + ‖zt‖ ^ k) := by
          gcongr; rcases le_total 1 ‖zt‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg zt) k]
  calc ‖f zt‖ * ‖H zt‖ ≤ ‖f zt‖ * (C * (1 + ‖zt‖) ^ k) :=
        mul_le_mul_of_nonneg_left (hbd zt) (norm_nonneg _)
    _ ≤ ‖f zt‖ * (|C| * (2 ^ k * (1 + ‖zt‖ ^ k))) := by gcongr; exact le_abs_self C
    _ = |C| * (2 ^ k * (‖f zt‖ + ‖zt‖ ^ k * ‖f zt‖)) := by ring

private lemma dir_plus_temperate_ibp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : EuclideanSpace ℂ (Fin n) × ℝ)
    {c : EuclideanSpace ℂ (Fin n) × ℝ → ℂ} (hc : c.HasTemperateGrowth)
    (hcT : ∀ zt, fderiv ℝ c zt (dirT n) = 0)
    (f : SchwartzHn n) {H H_v H_T : EuclideanSpace ℂ (Fin n) × ℝ → V}
    (h_v : ∀ zt, HasLineDerivAt ℝ H (H_v zt) zt v)
    (h_T : ∀ zt, HasLineDerivAt ℝ H (H_T zt) zt (dirT n))
    (hHm : AEStronglyMeasurable H volume) (hHvm : AEStronglyMeasurable H_v volume)
    (hHTm : AEStronglyMeasurable H_T volume)
    (hH_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H zt‖ ≤ C * (1 + ‖zt‖) ^ k)
    (hHv_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H_v zt‖ ≤ C * (1 + ‖zt‖) ^ k)
    (hHT_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H_T zt‖ ≤ C * (1 + ‖zt‖) ^ k) :
    ∫ zt : EuclideanSpace ℂ (Fin n) × ℝ, (∂_{v} f zt + c zt * ∂_{dirT n} f zt) • H zt =
      -∫ zt : EuclideanSpace ℂ (Fin n) × ℝ, f zt • (H_v zt + c zt • H_T zt) := by
  have : (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let f₁ : SchwartzHn n := SchwartzMap.smulLeftCLM ℂ c f
  have h0 : SchwartzMap.smulLeftCLM ℂ (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      fderiv ℝ c zt (dirT n)) f = 0 := by ext zt; simp [hcT]
  have hf₁_deriv : ∂_{dirT n} f₁ = SchwartzMap.smulLeftCLM ℂ c (∂_{dirT n} f) := by
    rw [SchwartzMap.lineDerivOp_smulLeftCLM hc, h0, zero_add]
  have h1 : ∫ zt, ∂_{v} f zt • H zt = -∫ zt, f zt • H_v zt := by
    have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.lsmul ℝ ℂ)
      (integrable_schwartz_smul_poly (∂_{v} f) hHm hH_bd)
      (integrable_schwartz_smul_poly f hHvm hHv_bd)
      (integrable_schwartz_smul_poly f hHm hH_bd)
      (fun zt _ ↦ (f.hasFDerivAt zt).hasLineDerivAt v) (fun zt _ ↦ h_v zt)
    simpa only [ContinuousLinearMap.lsmul_apply, neg_neg] using congrArg Neg.neg hibp.symm
  have h2 : ∫ zt, (c zt * ∂_{dirT n} f zt) • H zt = -∫ zt, f zt • (c zt • H_T zt) := by
    have hlhs : (fun zt ↦ (c zt * ∂_{dirT n} f zt) • H zt) = fun zt ↦ ∂_{dirT n} f₁ zt • H zt :=
      funext fun zt ↦ by rw [hf₁_deriv, SchwartzMap.smulLeftCLM_apply_apply hc, smul_eq_mul]
    have hrhs : (fun zt ↦ f zt • (c zt • H_T zt)) = fun zt ↦ f₁ zt • H_T zt :=
      funext fun zt ↦ by rw [← smul_assoc, smul_eq_mul, mul_comm, ← smul_eq_mul,
        ← SchwartzMap.smulLeftCLM_apply_apply hc]
    have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.lsmul ℝ ℂ)
      (integrable_schwartz_smul_poly (∂_{dirT n} f₁) hHm hH_bd)
      (integrable_schwartz_smul_poly f₁ hHTm hHT_bd)
      (integrable_schwartz_smul_poly f₁ hHm hH_bd)
      (fun zt _ ↦ (f₁.hasFDerivAt zt).hasLineDerivAt (dirT n)) (fun zt _ ↦ h_T zt)
    rw [hlhs, hrhs]
    simpa only [ContinuousLinearMap.lsmul_apply, neg_neg] using congrArg Neg.neg hibp.symm
  have hint2 : Integrable (fun zt ↦ (c zt * ∂_{dirT n} f zt) • H zt) volume :=
    (integrable_schwartz_smul_poly (∂_{dirT n} f₁) hHm hH_bd).congr (.of_forall fun zt ↦ by
      simp [hf₁_deriv, SchwartzMap.smulLeftCLM_apply_apply hc])
  have hint2r : Integrable (fun zt ↦ f zt • (c zt • H_T zt)) volume :=
    (integrable_schwartz_smul_poly f₁ hHTm hHT_bd).congr (.of_forall fun zt ↦ by
      simp [f₁, SchwartzMap.smulLeftCLM_apply_apply hc, ← smul_assoc, mul_comm])
  rw [show (fun zt ↦ (∂_{v} f zt + c zt * ∂_{dirT n} f zt) • H zt) =
      fun zt ↦ ∂_{v} f zt • H zt + (c zt * ∂_{dirT n} f zt) • H zt from
      funext fun zt ↦ add_smul _ _ _,
    integral_add (integrable_schwartz_smul_poly (∂_{v} f) hHm hH_bd) hint2, h1, h2,
    show (fun zt ↦ f zt • (H_v zt + c zt • H_T zt)) =
      fun zt ↦ f zt • H_v zt + f zt • (c zt • H_T zt) from funext fun zt ↦ smul_add _ _ _,
    integral_add (integrable_schwartz_smul_poly f hHvm hHv_bd) hint2r]; abel

theorem vecX_ibp_temperate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : Fin n) (f : SchwartzHn n) {H H_X H_T : EuclideanSpace ℂ (Fin n) × ℝ → V}
    (h_X : ∀ zt, HasLineDerivAt ℝ H (H_X zt) zt (dirX j))
    (h_T : ∀ zt, HasLineDerivAt ℝ H (H_T zt) zt (dirT n))
    (hHm : AEStronglyMeasurable H volume) (hHXm : AEStronglyMeasurable H_X volume)
    (hHTm : AEStronglyMeasurable H_T volume)
    (hH_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H zt‖ ≤ C * (1 + ‖zt‖) ^ k)
    (hHX_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H_X zt‖ ≤ C * (1 + ‖zt‖) ^ k)
    (hHT_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H_T zt‖ ≤ C * (1 + ‖zt‖) ^ k) :
    ∫ zt : EuclideanSpace ℂ (Fin n) × ℝ, vecX j f zt • H zt =
      -∫ zt : EuclideanSpace ℂ (Fin n) × ℝ,
        f zt • (H_X zt + ((1 / 2 : ℂ) * ((zt.1 j).im : ℂ)) • H_T zt) := by
  simpa [vecX_apply] using dir_plus_temperate_ibp (dirX j) (hasTemperateGrowth_half_im j)
    (fun zt ↦ by rw [(hasFDerivAt_half_im j zt).fderiv]; simp [dirT]) f h_X h_T
    hHm hHXm hHTm hH_bd hHX_bd hHT_bd

theorem vecY_ibp_temperate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : Fin n) (f : SchwartzHn n) {H H_Y H_T : EuclideanSpace ℂ (Fin n) × ℝ → V}
    (h_Y : ∀ zt, HasLineDerivAt ℝ H (H_Y zt) zt (dirY j))
    (h_T : ∀ zt, HasLineDerivAt ℝ H (H_T zt) zt (dirT n))
    (hHm : AEStronglyMeasurable H volume) (hHYm : AEStronglyMeasurable H_Y volume)
    (hHTm : AEStronglyMeasurable H_T volume)
    (hH_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H zt‖ ≤ C * (1 + ‖zt‖) ^ k)
    (hHY_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H_Y zt‖ ≤ C * (1 + ‖zt‖) ^ k)
    (hHT_bd : ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖H_T zt‖ ≤ C * (1 + ‖zt‖) ^ k) :
    ∫ zt : EuclideanSpace ℂ (Fin n) × ℝ, vecY j f zt • H zt =
      -∫ zt : EuclideanSpace ℂ (Fin n) × ℝ,
        f zt • (H_Y zt - ((1 / 2 : ℂ) * ((zt.1 j).re : ℂ)) • H_T zt) := by
  simpa [vecY_apply, sub_eq_add_neg, neg_smul] using dir_plus_temperate_ibp (dirY j)
    (hasTemperateGrowth_half_re j).neg
    (fun zt ↦ by rw [(hasFDerivAt_half_re j zt).neg.fderiv]; simp [dirT]) f h_Y h_T
    hHm hHYm hHTm hH_bd hHY_bd hHT_bd

private lemma schwartzHn_poly_bd (u : SchwartzHn n) :
    ∃ (C : ℝ) (k : ℕ), ∀ zt, ‖u zt‖ ≤ C * (1 + ‖zt‖) ^ k :=
  ⟨SchwartzMap.seminorm ℝ 0 0 u, 0, fun zt ↦ by simpa using SchwartzMap.norm_le_seminorm ℝ u zt⟩

/-- Integration by parts (`\label{ibp}`) for $X_j$ on $\mathcal{S}(\mathbb{H}^n)$. -/
theorem vecX_ibp (j : Fin n) (f h : SchwartzHn n) :
    ∫ zt : EuclideanSpace ℂ (Fin n) × ℝ, vecX j f zt * h zt =
      -∫ zt : EuclideanSpace ℂ (Fin n) × ℝ, f zt * vecX j h zt := by
  simpa [smul_eq_mul, vecX_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
    vecX_ibp_temperate j f (H := ⇑h) (H_X := fun zt ↦ (∂_{dirX j} h : SchwartzHn n) zt)
      (H_T := fun zt ↦ (∂_{dirT n} h : SchwartzHn n) zt)
      (fun zt ↦ (h.hasFDerivAt zt).hasLineDerivAt (dirX j))
      (fun zt ↦ (h.hasFDerivAt zt).hasLineDerivAt (dirT n))
      h.continuous.aestronglyMeasurable
      (∂_{dirX j} h : SchwartzHn n).continuous.aestronglyMeasurable
      (∂_{dirT n} h : SchwartzHn n).continuous.aestronglyMeasurable
      (schwartzHn_poly_bd h) (schwartzHn_poly_bd (∂_{dirX j} h))
      (schwartzHn_poly_bd (∂_{dirT n} h))

/-- Integration by parts (`\label{ibp}`) for $Y_j$ on $\mathcal{S}(\mathbb{H}^n)$. -/
theorem vecY_ibp (j : Fin n) (f h : SchwartzHn n) :
    ∫ zt : EuclideanSpace ℂ (Fin n) × ℝ, vecY j f zt * h zt =
      -∫ zt : EuclideanSpace ℂ (Fin n) × ℝ, f zt * vecY j h zt := by
  simpa [smul_eq_mul, vecY_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
    vecY_ibp_temperate j f (H := ⇑h) (H_Y := fun zt ↦ (∂_{dirY j} h : SchwartzHn n) zt)
      (H_T := fun zt ↦ (∂_{dirT n} h : SchwartzHn n) zt)
      (fun zt ↦ (h.hasFDerivAt zt).hasLineDerivAt (dirY j))
      (fun zt ↦ (h.hasFDerivAt zt).hasLineDerivAt (dirT n))
      h.continuous.aestronglyMeasurable
      (∂_{dirY j} h : SchwartzHn n).continuous.aestronglyMeasurable
      (∂_{dirT n} h : SchwartzHn n).continuous.aestronglyMeasurable
      (schwartzHn_poly_bd h) (schwartzHn_poly_bd (∂_{dirY j} h))
      (schwartzHn_poly_bd (∂_{dirT n} h))

end VectorFields

/-! ### Intertwining under $\pi_\lambda$, Lemma `lemA`, Proposition `prop:lt23`, Right Trans. -/

section Intertwining

variable {n : ℕ}

/-- Lemma 2.1 (`\label{lemA}`), $X_j$ part. -/
theorem hasDerivAt_schrodingerRep_horizRe (lam : ℝ) (j : Fin n) (g : HeisenbergHn n)
    (φ : SchwartzRn n) :
    HasDerivAt (fun r : ℝ ↦ schrodingerRep n lam (g * HeisenbergHn.horizRe j r) (schwartzToL2 n φ))
      ((Complex.I * lam) • schrodingerRep n lam g (schwartzToL2 n (opQ j φ))) 0 := by
  have hmul : (fun r : ℝ ↦ schrodingerRep n lam (g * HeisenbergHn.horizRe j r)
      (schwartzToL2 n φ)) =
      fun r ↦ schrodingerRep n lam g (expIQ j (lam * r) (schwartzToL2 n φ)) := funext fun r ↦ by
    rw [map_mul]; change ((schrodingerRep n lam g).comp _) _ = _
    rw [ContinuousLinearMap.comp_apply, schrodingerRep_horizRe]
  have hmul_r : HasDerivAt (fun r : ℝ ↦ lam * r) lam 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul lam
  have hIQ : HasDerivAt (fun r : ℝ ↦ expIQ j (lam * r) (schwartzToL2 n φ))
      (lam • (Complex.I • schwartzToL2 n (opQ j φ))) 0 := by
    convert HasDerivAt.scomp (𝕜 := ℝ) 0 (by simpa [mul_zero] using hasDerivAt_expIQ j φ) hmul_r
      using 1 <;> rfl
  have hcomp : HasDerivAt (fun r : ℝ ↦ schrodingerRep n lam g (expIQ j (lam * r)
      (schwartzToL2 n φ)))
      (schrodingerRep n lam g (lam • (Complex.I • schwartzToL2 n (opQ j φ)))) 0 :=
    ((schrodingerRep n lam g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hIQ
  rw [hmul]; convert hcomp using 1
  rw [← smul_assoc, map_smul, Complex.real_smul, mul_comm]

/-- Lemma 2.1 (`\label{lemA}`), $Y_j$ part. -/
theorem hasDerivAt_schrodingerRep_horizIm (lam : ℝ) (j : Fin n) (g : HeisenbergHn n)
    (φ : SchwartzRn n) :
    HasDerivAt (fun r : ℝ ↦ schrodingerRep n lam (g * HeisenbergHn.horizIm j r) (schwartzToL2 n φ))
      (schrodingerRep n lam g (schwartzToL2 n (opP j φ))) 0 := by
  have hmul : (fun r : ℝ ↦ schrodingerRep n lam (g * HeisenbergHn.horizIm j r)
      (schwartzToL2 n φ)) =
      fun r ↦ schrodingerRep n lam g (expSP j r (schwartzToL2 n φ)) := funext fun r ↦ by
    rw [map_mul]; change ((schrodingerRep n lam g).comp _) _ = _
    rw [ContinuousLinearMap.comp_apply, schrodingerRep_horizIm]
  rw [hmul]
  exact ((schrodingerRep n lam g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_expSP j φ)

/-- Pointwise version of Lemma 2.1 (`\label{lemA}`) for $X_j$ on $\mathbb{R}^n$. -/
theorem hasDerivAt_schrodingerFun_horizRe (lam : ℝ) (j : Fin n) (g : HeisenbergHn n)
    (φ : SchwartzRn n) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun r : ℝ ↦ schrodingerFun n lam (g * HeisenbergHn.horizRe j r) φ ξ)
      ((Complex.I * lam) * schrodingerFun n lam g (opQ j φ) ξ) 0 := by
  have heq : (fun r : ℝ ↦ schrodingerFun n lam (g * HeisenbergHn.horizRe j r) φ ξ) =
      fun r : ℝ ↦ schrodingerPhase n lam g ξ *
        (Complex.exp (Complex.I * lam * (r : ℂ) * ((ξ + horizImVec n g.horiz) j : ℂ)) *
          φ (ξ + horizImVec n g.horiz)) := funext fun r ↦ by
    have hre : horizReVec n (r • EuclideanSpace.single j (1 : ℂ)) =
        r • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [PiLp.single_apply]; split_ifs <;> simp
    have him : horizImVec n (r • EuclideanSpace.single j (1 : ℂ)) = 0 := by
      ext k; simp [PiLp.single_apply]; split_ifs <;> simp
    have hsum : ⟪r • EuclideanSpace.single j (1 : ℝ), ξ + horizImVec n g.horiz⟫_ℝ =
        r * (ξ + horizImVec n g.horiz) j := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
        fun h ↦ absurd (Finset.mem_univ j) h]; simp [mul_comm]
    simp only [schrodingerFun_def, HeisenbergHn.mul_horiz, map_add]
    rw [schrodingerPhase_mul]; simp_rw [schrodingerPhase_def]
    simp only [HeisenbergHn.horizRe_horiz, HeisenbergHn.horizRe_vert] at *
    rw [hre, him]; simp [hsum]; ring_nf
  rw [heq]
  have hd_exp : HasDerivAt
      (fun r : ℝ ↦ Complex.exp (Complex.I * lam * (r : ℂ) * ((ξ + horizImVec n g.horiz) j : ℂ)))
      (Complex.I * lam * ((ξ + horizImVec n g.horiz) j : ℂ)) 0 := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      (Complex.I * lam)).mul_const ((ξ + horizImVec n g.horiz) j : ℂ)).cexp
  convert ((hd_exp.mul_const (φ (ξ + horizImVec n g.horiz))).const_mul
    (schrodingerPhase n lam g ξ)) using 1
  simp only [schrodingerFun_def, opQ_apply]; ring

/-- Pointwise version of Lemma 2.1 (`\label{lemA}`) for $Y_j$ on $\mathbb{R}^n$. -/
theorem hasDerivAt_schrodingerFun_horizIm (lam : ℝ) (j : Fin n) (g : HeisenbergHn n)
    (φ : SchwartzRn n) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun r : ℝ ↦ schrodingerFun n lam (g * HeisenbergHn.horizIm j r) φ ξ)
      (schrodingerFun n lam g (opP j φ) ξ) 0 := by
  have heq : (fun r : ℝ ↦ schrodingerFun n lam (g * HeisenbergHn.horizIm j r) φ ξ) =
      fun r : ℝ ↦ schrodingerPhase n lam g ξ *
        φ (ξ + horizImVec n g.horiz + r • EuclideanSpace.single j (1 : ℝ)) := funext fun r ↦ by
    have hre : horizReVec n (r • EuclideanSpace.single j Complex.I) = 0 := by
      ext k; simp [PiLp.single_apply]; split_ifs <;> simp
    have him : horizImVec n (r • EuclideanSpace.single j Complex.I) =
        r • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [PiLp.single_apply]; split_ifs <;> simp
    simp only [schrodingerFun_def, HeisenbergHn.mul_horiz, map_add]
    rw [schrodingerPhase_mul]; simp_rw [schrodingerPhase_def]
    simp only [HeisenbergHn.horizIm_horiz, HeisenbergHn.horizIm_vert] at *
    rw [hre, him]; simp [add_assoc]
  rw [heq]
  have hl : HasDerivAt (fun r : ℝ ↦ ξ + horizImVec n g.horiz + r • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
      (ξ + horizImVec n g.horiz)
  have hd_φ : HasDerivAt (fun r : ℝ ↦
      φ (ξ + horizImVec n g.horiz + r • EuclideanSpace.single j (1 : ℝ)))
      (opP j φ (ξ + horizImVec n g.horiz)) 0 := by
    convert (φ.hasFDerivAt (ξ + horizImVec n g.horiz + 0 • EuclideanSpace.single j 1))
        |>.comp_hasDerivAt 0 hl using 1
    · rfl
    · simp [opP_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simpa [schrodingerFun_def] using hd_φ.const_mul (schrodingerPhase n lam g ξ)

private lemma hasDerivAt_exp_vertCurve (lam c : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * lam * (c * r : ℝ)))
      (Complex.I * lam * (c : ℂ)) 0 := by
  have hcr : HasDerivAt (fun r : ℝ ↦ c * r) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h1 : HasDerivAt (fun r : ℝ ↦ ((c * r : ℝ) : ℂ)) (c : ℂ) 0 := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.real_smul]
      using (Complex.ofRealCLM.hasFDerivAt (x := c * (0 : ℝ))).comp_hasDerivAt 0 hcr
  simpa using (h1.const_mul (Complex.I * lam)).cexp

private lemma hasLineDerivAt_schrodingerRep_dirT (lam : ℝ) (φ : SchwartzRn n)
    (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    HasLineDerivAt ℝ (fun w : EuclideanSpace ℂ (Fin n) × ℝ ↦
        schrodingerRep n lam ((HeisenbergHn.toProd n).symm w) (schwartzToL2 n φ))
      ((Complex.I * lam) •
        schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ))
      zt (dirT n) := by
  change HasDerivAt (fun r : ℝ ↦ schrodingerRep n lam
    ((HeisenbergHn.toProd n).symm (zt + r • dirT n)) (schwartzToL2 n φ)) _ 0
  have heq : (fun r : ℝ ↦ schrodingerRep n lam ((HeisenbergHn.toProd n).symm (zt + r • dirT n))
      (schwartzToL2 n φ)) = fun r : ℝ ↦ Complex.exp (Complex.I * lam * (r : ℂ)) •
        schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ) :=
    funext fun r ↦ by
      have hg : (HeisenbergHn.toProd n).symm (zt + r • dirT n) =
          HeisenbergHn.vertCurve r * (HeisenbergHn.toProd n).symm zt := by
        ext k <;> simp [dirT, add_comm]
      rw [hg, map_mul]; change ((schrodingerRep n lam (HeisenbergHn.vertCurve r)).comp _) _ = _
      rw [ContinuousLinearMap.comp_apply, schrodingerRep_vertCurve]
  rw [heq]; have h1 := hasDerivAt_exp_vertCurve lam 1
  simpa using h1.smul_const
    (schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ))

private lemma hasLineDerivAt_schrodingerRep_dirX (lam : ℝ) (j : Fin n) (φ : SchwartzRn n)
    (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    HasLineDerivAt ℝ (fun w : EuclideanSpace ℂ (Fin n) × ℝ ↦
        schrodingerRep n lam ((HeisenbergHn.toProd n).symm w) (schwartzToL2 n φ))
      ((Complex.I * lam * (-(1 / 2 : ℂ) * ((zt.1 j).im : ℂ))) •
          schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ) +
        (Complex.I * lam) •
          schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n (opQ j φ)))
      zt (dirX j) := by
  change HasDerivAt (fun r : ℝ ↦
    schrodingerRep n lam ((HeisenbergHn.toProd n).symm (zt + r • dirX j)) (schwartzToL2 n φ)) _ 0
  let g := (HeisenbergHn.toProd n).symm zt
  let c : ℝ := -(1 / 2 : ℝ) * (zt.1 j).im
  have heq : (fun r : ℝ ↦ schrodingerRep n lam ((HeisenbergHn.toProd n).symm (zt + r • dirX j))
      (schwartzToL2 n φ)) = fun r ↦ Complex.exp (Complex.I * lam * (c * r : ℝ)) •
        schrodingerRep n lam (g * HeisenbergHn.horizRe j r) (schwartzToL2 n φ) := funext fun r ↦ by
    have hg : (HeisenbergHn.toProd n).symm (zt + r • dirX j) =
        HeisenbergHn.vertCurve (c * r) * (g * HeisenbergHn.horizRe j r) := by
      ext k; · simp [g, dirX, HeisenbergHn.mul_horizRe]
      · simp [g, c, dirX, HeisenbergHn.mul_horizRe]; ring
    rw [hg, map_mul]; change ((schrodingerRep n lam (HeisenbergHn.vertCurve (c * r))).comp _) _ = _
    rw [ContinuousLinearMap.comp_apply, schrodingerRep_vertCurve]
  rw [heq]
  convert (hasDerivAt_exp_vertCurve lam c).smul (hasDerivAt_schrodingerRep_horizRe lam j g φ)
    using 1
  simp only [g, c, HeisenbergHn.toProd_symm_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul, HeisenbergHn.horizRe_zero, mul_one]
  rw [add_comm]; congr 1; congr 1; push_cast; ring

private lemma hasLineDerivAt_schrodingerRep_dirY (lam : ℝ) (j : Fin n) (φ : SchwartzRn n)
    (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    HasLineDerivAt ℝ (fun w : EuclideanSpace ℂ (Fin n) × ℝ ↦
        schrodingerRep n lam ((HeisenbergHn.toProd n).symm w) (schwartzToL2 n φ))
      ((Complex.I * lam * ((1 / 2 : ℂ) * ((zt.1 j).re : ℂ))) •
          schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ) +
        schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n (opP j φ)))
      zt (dirY j) := by
  change HasDerivAt (fun r : ℝ ↦
    schrodingerRep n lam ((HeisenbergHn.toProd n).symm (zt + r • dirY j)) (schwartzToL2 n φ)) _ 0
  let g := (HeisenbergHn.toProd n).symm zt
  let c : ℝ := (1 / 2 : ℝ) * (zt.1 j).re
  have heq : (fun r : ℝ ↦ schrodingerRep n lam ((HeisenbergHn.toProd n).symm (zt + r • dirY j))
      (schwartzToL2 n φ)) = fun r ↦ Complex.exp (Complex.I * lam * (c * r : ℝ)) •
        schrodingerRep n lam (g * HeisenbergHn.horizIm j r) (schwartzToL2 n φ) := funext fun r ↦ by
    have hg : (HeisenbergHn.toProd n).symm (zt + r • dirY j) =
        HeisenbergHn.vertCurve (c * r) * (g * HeisenbergHn.horizIm j r) := by
      ext k; · simp [g, dirY, HeisenbergHn.mul_horizIm]
      · simp [g, c, dirY, HeisenbergHn.mul_horizIm]; ring
    rw [hg, map_mul]; change ((schrodingerRep n lam (HeisenbergHn.vertCurve (c * r))).comp _) _ = _
    rw [ContinuousLinearMap.comp_apply, schrodingerRep_vertCurve]
  rw [heq]
  convert (hasDerivAt_exp_vertCurve lam c).smul (hasDerivAt_schrodingerRep_horizIm lam j g φ)
    using 1
  simp only [g, c, HeisenbergHn.toProd_symm_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul, HeisenbergHn.horizIm_zero, mul_one]
  rw [add_comm]; congr 1; congr 1; push_cast; ring

/-- Proposition 2.2 (`\label{prop:lt23}`), $X_j$ identity:
$\pi_\lambda(i X_j f)\varphi = \lambda \pi_\lambda(f) Q_j \varphi$. -/
theorem groupFourierTransformHn_i_vecX (lam : ℝ) (j : Fin n) (f : SchwartzHn n)
    (φ : SchwartzRn n) :
    groupFourierTransformHn n lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
      (lam : ℂ) • groupFourierTransformHn n lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)) := by
  let H : EuclideanSpace ℂ (Fin n) × ℝ → L2Rn n :=
    fun zt ↦ schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ)
  let HQ : EuclideanSpace ℂ (Fin n) × ℝ → L2Rn n :=
    fun zt ↦ schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n (opQ j φ))
  let H_X : EuclideanSpace ℂ (Fin n) × ℝ → L2Rn n := fun zt ↦
    (Complex.I * lam * (-(1 / 2 : ℂ) * ((zt.1 j).im : ℂ))) • H zt + (Complex.I * lam) • HQ zt
  let H_T : EuclideanSpace ℂ (Fin n) × ℝ → L2Rn n := fun zt ↦ (Complex.I * lam) • H zt
  have hcontH : Continuous H :=
    (continuous_schrodingerRep lam _).comp (HeisenbergHn.toProd n).symm.continuous
  have hcontHQ : Continuous HQ :=
    (continuous_schrodingerRep lam _).comp (HeisenbergHn.toProd n).symm.continuous
  have hcontHX : Continuous H_X :=
    ((continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp ((EuclideanSpace.proj j).continuous.comp continuous_fst))))).smul
      hcontH).add ((continuous_const (y := Complex.I * (lam : ℂ))).smul hcontHQ)
  have hibp := vecX_ibp_temperate j f
    (hasLineDerivAt_schrodingerRep_dirX lam j φ) (hasLineDerivAt_schrodingerRep_dirT lam φ)
    hcontH.aestronglyMeasurable hcontHX.aestronglyMeasurable
    ((continuous_const (y := Complex.I * (lam : ℂ))).smul hcontH).aestronglyMeasurable
    ⟨‖schwartzToL2 n φ‖, 0, fun zt ↦ by
      dsimp [H]; rw [pow_zero, mul_one, norm_schrodingerRep_apply]⟩
    ⟨|lam| * ‖schwartzToL2 n φ‖ + |lam| * ‖schwartzToL2 n (opQ j φ)‖, 1, fun zt ↦ by
      have hnorm : |(zt.1 j).im| ≤ ‖zt‖ := (Complex.abs_im_le_norm (zt.1 j)).trans
        ((PiLp.norm_apply_le zt.1 j).trans (le_max_left _ _))
      have hhalf : (1 / 2 : ℝ) * |(zt.1 j).im| ≤ 1 + ‖zt‖ := by linarith [abs_nonneg (zt.1 j).im]
      have hbd1 : ‖(Complex.I * lam * (-(1 / 2 : ℂ) * ((zt.1 j).im : ℂ))) • H zt‖ ≤
          |lam| * (1 + ‖zt‖) * ‖schwartzToL2 n φ‖ := by
        rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_mul, norm_neg, Complex.norm_div, norm_one,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, norm_schrodingerRep_apply]
        gcongr
      have hbd2 : ‖(Complex.I * lam) • HQ zt‖ ≤ |lam| * ‖schwartzToL2 n (opQ j φ)‖ := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_schrodingerRep_apply]
      have hq_le : |lam| * ‖schwartzToL2 n (opQ j φ)‖ ≤
          |lam| * ‖schwartzToL2 n (opQ j φ)‖ * (1 + ‖zt‖) :=
        le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg zt])
      calc ‖H_X zt‖ ≤ ‖(Complex.I * lam * (-(1 / 2 : ℂ) * ((zt.1 j).im : ℂ))) • H zt‖ +
              ‖(Complex.I * lam) • HQ zt‖ := norm_add_le _ _
        _ ≤ |lam| * (1 + ‖zt‖) * ‖schwartzToL2 n φ‖ +
              |lam| * ‖schwartzToL2 n (opQ j φ)‖ * (1 + ‖zt‖) :=
            add_le_add hbd1 (hbd2.trans hq_le)
        _ = (|lam| * ‖schwartzToL2 n φ‖ + |lam| * ‖schwartzToL2 n (opQ j φ)‖) *
              (1 + ‖zt‖) ^ 1 := by ring⟩
    ⟨|lam| * ‖schwartzToL2 n φ‖, 0, fun zt ↦ by
      dsimp [H]; rw [pow_zero, mul_one, norm_smul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_schrodingerRep_apply]⟩
  have hcancel : ∀ zt : EuclideanSpace ℂ (Fin n) × ℝ,
      (Complex.I * lam * (-(1 / 2 : ℂ) * ((zt.1 j).im : ℂ))) • H zt +
        (Complex.I * lam) • HQ zt +
        ((1 / 2 : ℂ) * ((zt.1 j).im : ℂ)) • ((Complex.I * lam) • H zt) =
      (Complex.I * lam) • HQ zt := fun zt ↦ by
    rw [smul_smul, add_assoc, add_comm ((Complex.I * lam) • _), ← add_assoc, ← add_smul]
    have h0 : Complex.I * (lam : ℂ) * (-(1 / 2 : ℂ) * ((zt.1 j).im : ℂ)) +
        (1 / 2 : ℂ) * ((zt.1 j).im : ℂ) * (Complex.I * (lam : ℂ)) = 0 := by ring
    rw [h0, zero_smul, zero_add]
  have hibp' : ∫ zt, vecX j f zt • H zt =
      -∫ zt, f zt • ((Complex.I * lam) • HQ zt) := by
    dsimp only [H, HQ]; erw [hibp]; congr 1
    exact integral_congr_ae (.of_forall fun zt ↦ by
      dsimp only [H, HQ] at hcancel; exact congrArg (f zt • ·) (hcancel zt))
  rw [map_smul, groupFourierTransformHn_smul, smul_apply,
    groupFourierTransformHn_schwartzToL1, hibp', groupFourierTransformHn_schwartzToL1]
  have hrhs : ∀ zt, f zt • ((Complex.I * (lam : ℂ)) • HQ zt) =
      (Complex.I * (lam : ℂ)) • (f zt • HQ zt) := fun zt ↦ smul_comm _ _ _
  simp_rw [hrhs]; rw [integral_smul, smul_neg, smul_smul, ← neg_smul]
  dsimp only [HQ]; congr 1
  calc -(Complex.I * (Complex.I * (lam : ℂ))) = -(Complex.I * Complex.I) * lam := by ring
    _ = lam := by rw [Complex.I_mul_I]; ring

/-- Proposition 2.2 (`\label{prop:lt23}`), $Y_j$ identity:
$\pi_\lambda(-Y_j f)\varphi = \pi_\lambda(f) P_j \varphi$. -/
theorem groupFourierTransformHn_neg_vecY (lam : ℝ) (j : Fin n) (f : SchwartzHn n)
    (φ : SchwartzRn n) :
    groupFourierTransformHn n lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
      groupFourierTransformHn n lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)) := by
  let H : EuclideanSpace ℂ (Fin n) × ℝ → L2Rn n :=
    fun zt ↦ schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n φ)
  let HP : EuclideanSpace ℂ (Fin n) × ℝ → L2Rn n :=
    fun zt ↦ schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) (schwartzToL2 n (opP j φ))
  let H_Y : EuclideanSpace ℂ (Fin n) × ℝ → L2Rn n := fun zt ↦
    (Complex.I * lam * ((1 / 2 : ℂ) * ((zt.1 j).re : ℂ))) • H zt + HP zt
  let H_T : EuclideanSpace ℂ (Fin n) × ℝ → L2Rn n := fun zt ↦ (Complex.I * lam) • H zt
  have hcontH : Continuous H :=
    (continuous_schrodingerRep lam _).comp (HeisenbergHn.toProd n).symm.continuous
  have hcontHP : Continuous HP :=
    (continuous_schrodingerRep lam _).comp (HeisenbergHn.toProd n).symm.continuous
  have hcontHY : Continuous H_Y :=
    ((continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp ((EuclideanSpace.proj j).continuous.comp continuous_fst))))).smul
      hcontH).add hcontHP
  have hibp := vecY_ibp_temperate j f
    (hasLineDerivAt_schrodingerRep_dirY lam j φ) (hasLineDerivAt_schrodingerRep_dirT lam φ)
    hcontH.aestronglyMeasurable hcontHY.aestronglyMeasurable
    ((continuous_const (y := Complex.I * (lam : ℂ))).smul hcontH).aestronglyMeasurable
    ⟨‖schwartzToL2 n φ‖, 0, fun zt ↦ by
      dsimp [H]; rw [pow_zero, mul_one, norm_schrodingerRep_apply]⟩
    ⟨|lam| * ‖schwartzToL2 n φ‖ + ‖schwartzToL2 n (opP j φ)‖, 1, fun zt ↦ by
      have hnorm : |(zt.1 j).re| ≤ ‖zt‖ := (Complex.abs_re_le_norm (zt.1 j)).trans
        ((PiLp.norm_apply_le zt.1 j).trans (le_max_left _ _))
      have hhalf : (1 / 2 : ℝ) * |(zt.1 j).re| ≤ 1 + ‖zt‖ := by linarith [abs_nonneg (zt.1 j).re]
      have hbd1 : ‖(Complex.I * lam * ((1 / 2 : ℂ) * ((zt.1 j).re : ℂ))) • H zt‖ ≤
          |lam| * (1 + ‖zt‖) * ‖schwartzToL2 n φ‖ := by
        rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, norm_schrodingerRep_apply]
        gcongr
      have hbd2 : ‖HP zt‖ ≤ ‖schwartzToL2 n (opP j φ)‖ := by
        dsimp [HP]; rw [norm_schrodingerRep_apply]
      have hp_le : ‖schwartzToL2 n (opP j φ)‖ ≤ ‖schwartzToL2 n (opP j φ)‖ * (1 + ‖zt‖) :=
        le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg zt])
      calc ‖H_Y zt‖ ≤ ‖(Complex.I * lam * ((1 / 2 : ℂ) * ((zt.1 j).re : ℂ))) • H zt‖ +
              ‖HP zt‖ := norm_add_le _ _
        _ ≤ |lam| * (1 + ‖zt‖) * ‖schwartzToL2 n φ‖ +
              ‖schwartzToL2 n (opP j φ)‖ * (1 + ‖zt‖) :=
            add_le_add hbd1 (hbd2.trans hp_le)
        _ = (|lam| * ‖schwartzToL2 n φ‖ + ‖schwartzToL2 n (opP j φ)‖) *
              (1 + ‖zt‖) ^ 1 := by ring⟩
    ⟨|lam| * ‖schwartzToL2 n φ‖, 0, fun zt ↦ by
      dsimp [H]; rw [pow_zero, mul_one, norm_smul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_schrodingerRep_apply]⟩
  have hcancel : ∀ zt : EuclideanSpace ℂ (Fin n) × ℝ,
      (Complex.I * lam * ((1 / 2 : ℂ) * ((zt.1 j).re : ℂ))) • H zt + HP zt -
        ((1 / 2 : ℂ) * ((zt.1 j).re : ℂ)) • ((Complex.I * lam) • H zt) =
      HP zt := fun zt ↦ by
    rw [smul_smul, add_comm ((_ : ℂ) • _), add_sub_assoc, ← sub_smul]
    have h0 : Complex.I * (lam : ℂ) * ((1 / 2 : ℂ) * ((zt.1 j).re : ℂ)) -
        (1 / 2 : ℂ) * ((zt.1 j).re : ℂ) * (Complex.I * (lam : ℂ)) = 0 := by ring
    rw [h0, zero_smul, add_zero]
  have hibp' : ∫ zt, vecY j f zt • H zt = -∫ zt, f zt • HP zt := by
    dsimp only [H, HP]; erw [hibp]; congr 1
    exact integral_congr_ae (.of_forall fun zt ↦ by
      dsimp only [H, HP] at hcancel; exact congrArg (f zt • ·) (hcancel zt))
  rw [map_neg, ← neg_one_smul ℂ (schwartzToL1 n (vecY j f)), groupFourierTransformHn_smul,
    smul_apply, neg_one_smul, groupFourierTransformHn_schwartzToL1, hibp', neg_neg,
    groupFourierTransformHn_schwartzToL1]

/-- Right translation operator $(R_h f)(g) = f(g h)$ as a linear isometry on $L^1(\mathbb{H}^n)$. -/
def rightTrans (h : HeisenbergHn n) : L1Hn n →ₗᵢ[ℂ] L1Hn n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun g : HeisenbergHn n ↦ g * h) (measurePreserving_mul_right n h)

theorem coeFn_rightTrans (h : HeisenbergHn n) (f : L1Hn n) :
    (⇑(rightTrans h f) : HeisenbergHn n → ℂ) =ᵐ[haarMeasure n] fun g ↦ f (g * h) := by
  rw [rightTrans, Lp.compMeasurePreservingₗᵢ_apply_coe]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right n h)

@[simp] theorem rightTrans_one (f : L1Hn n) : rightTrans (1 : HeisenbergHn n) f = f := by
  apply Lp.ext; filter_upwards [coeFn_rightTrans 1 f] with g hg; simpa using hg

theorem rightTrans_mul (h₁ h₂ : HeisenbergHn n) (f : L1Hn n) :
    rightTrans (h₁ * h₂) f = rightTrans h₁ (rightTrans h₂ f) := by
  apply Lp.ext
  have hqmp := (measurePreserving_mul_right n h₁).quasiMeasurePreserving
  filter_upwards [coeFn_rightTrans (h₁ * h₂) f, coeFn_rightTrans h₁ (rightTrans h₂ f),
    hqmp.ae_eq_comp (coeFn_rightTrans h₂ f)] with g hg12 hg1 hg2
  dsimp only [Function.comp_apply] at hg2; rw [hg12, hg1, hg2, mul_assoc]

/-- Proposition 2.4 (`\label{prop:lt-prop3}`):
$\pi_\lambda(R_h f) = \pi_\lambda(f) \pi_\lambda(h)^*$. -/
theorem groupFourierTransformHn_rightTrans (lam : ℝ) (h : HeisenbergHn n) (f : L1Hn n) :
    groupFourierTransformHn n lam (rightTrans h f) =
      groupFourierTransformHn n lam f ∘L ContinuousLinearMap.adjoint (schrodingerRep n lam h) := by
  ext1 v
  rw [groupFourierTransformHn_apply, ContinuousLinearMap.comp_apply, adjoint_schrodingerRep,
    groupFourierTransformHn_apply]
  have hae : (fun g : HeisenbergHn n ↦ (rightTrans h f : HeisenbergHn n → ℂ) g •
      schrodingerRep n lam g v) =ᵐ[haarMeasure n]
      fun g ↦ (f : HeisenbergHn n → ℂ) (g * h) •
        schrodingerRep n lam (g * h) (schrodingerRep n lam h⁻¹ v) := by
    filter_upwards [coeFn_rightTrans h f] with g hg
    rw [hg, map_mul, mul_apply_eq_comp]
    change _ = (f : HeisenbergHn n → ℂ) (g * h) •
      schrodingerRep n lam g ((schrodingerRep n lam h * schrodingerRep n lam h⁻¹) v)
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [integral_congr_ae hae]
  let F : HeisenbergHn n → L2Rn n := fun u ↦
    (f : HeisenbergHn n → ℂ) u • schrodingerRep n lam u (schrodingerRep n lam h⁻¹ v)
  have hmp : MeasurePreserving (Homeomorph.mulRight h).toMeasurableEquiv
      (haarMeasure n) (haarMeasure n) := measurePreserving_mul_right n h
  exact (hmp.integral_comp' F)

end Intertwining

end Papers.arxiv_2610_40508
