module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeang Makara, Yusuke Tanaka, Takashi
   Matsubara, Takaharu Yaguchi, "Symplectic Neural Operators for Learning Infinite Dimensional
   Hamiltonian Systems", arXiv:2605.15881 (v1), https://arxiv.org/abs/2605.15881v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15881.TorusFourier

import TauCeti.Analysis.Fourier.Monomial

/-!
# Self-Adjoint Fourier Neural Operators on the $n$-Torus

Operator-level architecture, Hilbert-adjoint calculus, self-adjointness theorems, and finite-mode
$L^2 \to L^\infty$ smoothing estimates of Self-Adjoint Fourier Neural Operators (SAFNOs) on
$\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$ (`UnitAddTorus (Fin n)`), formalized under standard
Lean axioms on top of `Papers.arxiv_2605_15881.TorusFourier`:

1. **Pointwise channel lifting & frequency multipliers**: `torusPointwiseCLM` with adjoint
   `adjoint_torusPointwiseCLM`, and bounded multipliers `freqMultiplierCLM` with norm bound
   `norm_freqMultiplierCLM_le` and adjoint `adjoint_freqMultiplierCLM`.
2. **Self-Adjoint Linear FNOs**: single layers `fnoLayerCLM` (`adjoint_fnoLayerCLM`), $L$-step
   state recursion `fnoStateSeq`, $L$-layer `linearFNOCLM` and `matrixLinearFNOCLM`,
   self-adjointness under $W_k = W_{L-1-k}^*$ and $R_k(\xi) = R_{L-1-k}(\xi)^*$, and the 2-layer
   witness `exists_nonSelfAdjointLayer_selfAdjoint_linearFNOCLM`.
3. **Real finite-mode SAFNO $L^2 \to L^\infty$ smoothing**: `realFiniteModeFNOCLM`, essential
   supremum bounds, self-adjointness, `torusRealMeanCLM`, and `torusRealSmoothingSAFNO`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2605_15881`:
* `torusPointwiseCLM`, `adjoint_torusPointwiseCLM`, `bddAbove_range_norm_adjoint`,
  `freqMultiplierCLM`, `norm_freqMultiplierCLM_le`, `adjoint_freqMultiplierCLM`.
* `fnoLayerCLM`, `adjoint_fnoLayerCLM`, `fnoLayerStackCLM`, `fnoStateSeq`, `linearFNOCLM`,
  `linearFNOCLM_apply_eq_fnoStateSeq`, `isSelfAdjoint_linearFNOCLM`,
  `adjoint_linearFNOCLM_eq_self`, `inner_linearFNOCLM_eq`, `matrixLinearFNOCLM`,
  `matrixLinearFNOCLM_apply_eq_fnoStateSeq`, `isSelfAdjoint_matrixLinearFNOCLM`,
  `inner_matrixLinearFNOCLM_eq`, `exists_nonSelfAdjointLayer_selfAdjoint_linearFNOCLM`.
* `realFiniteModeFNOCLM`, `ae_norm_realFiniteModeFNOCLM_le`,
  `exists_ae_norm_realFiniteModeFNOCLM_le`, `adjoint_realFiniteModeFNOCLM`,
  `isSelfAdjoint_realFiniteModeFNOCLM`, `torusRealMeanCLM`, `torusRealSmoothingSAFNO`,
  `isSelfAdjoint_torusRealSmoothingSAFNO`, `exists_ae_norm_torusRealSmoothingSAFNO_le`,
  `torusRealSmoothingSAFNO_ne_zero`.

## Source correspondence

* `arXiv:2605.15881v1`, Section 4.2, `\label{safno}` (`template.tex` lines 662–701 & 1228–1346):
  `torusPointwiseCLM`, `adjoint_torusPointwiseCLM`, `freqMultiplierCLM`,
  `norm_freqMultiplierCLM_le`, `adjoint_freqMultiplierCLM`, `fnoLayerCLM`, `adjoint_fnoLayerCLM`,
  `fnoStateSeq`, `linearFNOCLM`, `linearFNOCLM_apply_eq_fnoStateSeq`,
  `isSelfAdjoint_linearFNOCLM`, `adjoint_linearFNOCLM_eq_self`, `inner_linearFNOCLM_eq`,
  `matrixLinearFNOCLM`, `matrixLinearFNOCLM_apply_eq_fnoStateSeq`,
  `isSelfAdjoint_matrixLinearFNOCLM`, `inner_matrixLinearFNOCLM_eq`.
* Real finite-mode SAFNO $L^2 \to L^\infty$ smoothing: `realFiniteModeFNOCLM`,
  `ae_norm_realFiniteModeFNOCLM_le`, `exists_ae_norm_realFiniteModeFNOCLM_le`,
  `isSelfAdjoint_realFiniteModeFNOCLM`, `torusRealMeanCLM`, `torusRealSmoothingSAFNO`,
  `isSelfAdjoint_torusRealSmoothingSAFNO`, `exists_ae_norm_torusRealSmoothingSAFNO_le`,
  `torusRealSmoothingSAFNO_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15881

open UnitAddTorus MeasureTheory Complex Filter
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

/-! ### 1. Pointwise Channel Lifting and Operator-Valued Frequency Multipliers -/

private lemma adjoint_compLpL {α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (P : E →L[𝕜] F) :
    ContinuousLinearMap.adjoint (P.compLpL 2 μ) =
      (ContinuousLinearMap.adjoint P).compLpL 2 μ := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro w v
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.adjoint P).coeFn_compLpL w, P.coeFn_compLpL v]
    with x hwx hvx
  rw [hwx, hvx, ContinuousLinearMap.adjoint_inner_left]

/-- Pointwise channel operator $(\mathcal{P} v)(x) = P(v(x))$ lifted from `P : E →L[𝕜] F` to
$L^2(\mathbb{T}^n; E) \to L^2(\mathbb{T}^n; F)$. -/
def torusPointwiseCLM {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (P : E →L[𝕜] F) :
    Lp E 2 (volume : Measure (UnitAddTorus (Fin n))) →L[𝕜]
      Lp F 2 (volume : Measure (UnitAddTorus (Fin n))) :=
  P.compLpL 2 (volume : Measure (UnitAddTorus (Fin n)))

section PointwiseTheorems

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (P : E →L[𝕜] F)

/-- Definitional unfolding of `torusPointwiseCLM`. -/
theorem torusPointwiseCLM_def :
    torusPointwiseCLM (n := n) P = P.compLpL 2 (volume : Measure (UnitAddTorus (Fin n))) := by
  rfl

/-- Almost-everywhere pointwise action of `torusPointwiseCLM`. -/
theorem coeFn_torusPointwiseCLM (v : Lp E 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    (torusPointwiseCLM (n := n) P v : UnitAddTorus (Fin n) → F) =ᵐ[volume] fun x ↦ P (v x) :=
  P.coeFn_compLpL v

/-- Operator-norm bound `‖torusPointwiseCLM P‖ ≤ ‖P‖`. -/
theorem norm_torusPointwiseCLM_le : ‖torusPointwiseCLM (n := n) P‖ ≤ ‖P‖ :=
  P.norm_compLpL_le

end PointwiseTheorems

/-- Functoriality of `torusPointwiseCLM` under operator composition. -/
theorem torusPointwiseCLM_comp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (Q : F →L[𝕜] G) (P : E →L[𝕜] F) :
    torusPointwiseCLM (n := n) (Q ∘L P) =
      torusPointwiseCLM (n := n) Q ∘L torusPointwiseCLM (n := n) P := by
  ext v : 1; ext1
  filter_upwards [coeFn_torusPointwiseCLM (n := n) (Q ∘L P) v,
    coeFn_torusPointwiseCLM (n := n) Q (torusPointwiseCLM (n := n) P v),
    coeFn_torusPointwiseCLM (n := n) P v] with x h₁ h₂ h₃
  simp only [ContinuousLinearMap.comp_apply] at h₁ ⊢
  rw [h₁, h₂, h₃]

/-- The Hilbert adjoint of `torusPointwiseCLM P` is `torusPointwiseCLM P.adjoint`. -/
@[simp, grind =]
theorem adjoint_torusPointwiseCLM {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (P : E →L[𝕜] F) :
    ContinuousLinearMap.adjoint (torusPointwiseCLM (n := n) P) =
      torusPointwiseCLM (n := n) (ContinuousLinearMap.adjoint P) :=
  adjoint_compLpL P

/-- Uniform operator-norm boundedness of a symbol `R` is preserved under pointwise Hilbert
adjoint, since `ContinuousLinearMap.adjoint` preserves operator norms. -/
theorem bddAbove_range_norm_adjoint {n m : ℕ}
    {R : (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    (hR : BddAbove (Set.range fun ξ ↦ ‖R ξ‖)) :
    BddAbove (Set.range fun ξ ↦ ‖ContinuousLinearMap.adjoint (R ξ)‖) := by
  simpa only [LinearIsometryEquiv.norm_map] using hR

private lemma rpow_norm_apply_le_ciSup {n m : ℕ}
    (R : (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (hR : BddAbove (Set.range fun ξ ↦ ‖R ξ‖)) (vh : FreqL2Complex n m) (ξ : Fin n → ℤ) :
    ‖R ξ (vh ξ)‖ ^ (2 : ℝ) ≤ (⨆ k : Fin n → ℤ, ‖R k‖) ^ (2 : ℝ) * ‖vh ξ‖ ^ (2 : ℝ) := by
  have hle : ‖R ξ (vh ξ)‖ ≤ (⨆ k : Fin n → ℤ, ‖R k‖) * ‖vh ξ‖ :=
    ((R ξ).le_opNorm (vh ξ)).trans (mul_le_mul_of_nonneg_right (le_ciSup hR ξ) (norm_nonneg _))
  have hM0 : 0 ≤ ⨆ k : Fin n → ℤ, ‖R k‖ := (norm_nonneg (R 0)).trans (le_ciSup hR 0)
  rw [← Real.mul_rpow hM0 (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)

private lemma memℓp_freqMultiplier {n m : ℕ}
    (R : (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (hR : BddAbove (Set.range fun ξ ↦ ‖R ξ‖)) (vh : FreqL2Complex n m) :
    Memℓp (fun ξ : Fin n → ℤ ↦ R ξ (vh ξ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact (((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 vh.2).mul_left
    ((⨆ ξ : Fin n → ℤ, ‖R ξ‖) ^ (2 : ℝ))).of_nonneg_of_le
    (fun _ ↦ by positivity) (rpow_norm_apply_le_ciSup R hR vh)

private lemma norm_freqMultiplier_le {n m : ℕ}
    (R : (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (hR : BddAbove (Set.range fun ξ ↦ ‖R ξ‖)) (vh : FreqL2Complex n m) :
    ‖(⟨fun ξ ↦ R ξ (vh ξ), memℓp_freqMultiplier R hR vh⟩ : FreqL2Complex n m)‖ ≤
      (⨆ ξ : Fin n → ℤ, ‖R ξ‖) * ‖vh‖ := by
  let M : ℝ := ⨆ ξ : Fin n → ℤ, ‖R ξ‖
  have hM0 : 0 ≤ M := (norm_nonneg (R 0)).trans (le_ciSup hR 0)
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hv := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 vh.2
  have hRv := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1
    (memℓp_freqMultiplier R hR vh)
  have hsum : ∑' ξ, ‖R ξ (vh ξ)‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ∑' ξ, ‖vh ξ‖ ^ (2 : ℝ) := by
    rw [← tsum_mul_left]
    exact hRv.tsum_le_tsum (rpow_norm_apply_le_ciSup R hR vh) (hv.mul_left _)
  calc
    (∑' ξ, ‖(⟨fun k ↦ R k (vh k), memℓp_freqMultiplier R hR vh⟩ :
        FreqL2Complex n m) ξ‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
        = (∑' ξ, ‖R ξ (vh ξ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by norm_num
    _ ≤ (M ^ (2 : ℝ) * ∑' ξ, ‖vh ξ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hsum (by norm_num)
    _ = M * (∑' ξ, ‖vh ξ‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
          rw [Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
            ← Real.rpow_mul hM0]
          norm_num

/-- **Operator-valued frequency multiplier** $M_R : \ell^2(\mathbb{Z}^n; \mathbb{C}^m) \to
\ell^2(\mathbb{Z}^n; \mathbb{C}^m)$ acting modewise by $(M_R \hat v)(\xi) = R(\xi)\hat v(\xi)$ for
a uniformly operator-norm-bounded symbol $R : \mathbb{Z}^n \to \mathcal{B}(\mathbb{C}^m)$. -/
def freqMultiplierCLM {n m : ℕ}
    (R : (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (hR : BddAbove (Set.range fun ξ ↦ ‖R ξ‖)) : FreqL2Complex n m →L[ℂ] FreqL2Complex n m :=
  LinearMap.mkContinuous
    { toFun := fun vh ↦ ⟨fun ξ ↦ R ξ (vh ξ), memℓp_freqMultiplier R hR vh⟩
      map_add' := fun vh wh ↦ by ext ξ; simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c vh ↦ by
        ext ξ; simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
    (⨆ ξ : Fin n → ℤ, ‖R ξ‖) (norm_freqMultiplier_le R hR)

section FreqMultiplierTheorems

variable {n m : ℕ}
  (R : (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
  (hR : BddAbove (Set.range fun ξ ↦ ‖R ξ‖))

/-- Modewise evaluation of `freqMultiplierCLM`. -/
@[simp, grind =]
theorem freqMultiplierCLM_apply (vh : FreqL2Complex n m) (ξ : Fin n → ℤ) :
    freqMultiplierCLM R hR vh ξ = R ξ (vh ξ) := by rfl

/-- **Operator-norm bound** for `freqMultiplierCLM`:
$\|M_R\|_{\mathrm{op}} \le \sup_\xi \|R(\xi)\|$. -/
theorem norm_freqMultiplierCLM_le : ‖freqMultiplierCLM R hR‖ ≤ ⨆ ξ : Fin n → ℤ, ‖R ξ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (R 0)).trans (le_ciSup hR 0))
    (norm_freqMultiplier_le R hR)

/-- **Hilbert adjoint of `freqMultiplierCLM`**: $M_R^* = M_{R^*}$, where $R^*(\xi) = R(\xi)^*$. -/
theorem adjoint_freqMultiplierCLM :
    ContinuousLinearMap.adjoint (freqMultiplierCLM R hR) =
      freqMultiplierCLM (fun ξ ↦ ContinuousLinearMap.adjoint (R ξ))
        (bddAbove_range_norm_adjoint hR) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro wh vh
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun ξ ↦ ?_
  simp only [freqMultiplierCLM_apply, ContinuousLinearMap.adjoint_inner_left]

end FreqMultiplierTheorems

/-! ### 2. Self-Adjoint Linear Fourier Neural Operators -/

/-- **Single linear FNO layer** $T : L^2(\mathbb{T}^n; \mathbb{C}^m) \to
L^2(\mathbb{T}^n; \mathbb{C}^m)$ given by
$(Tv)(x) = W v(x) + \mathcal{F}^{-1}(R \cdot \mathcal{F}v)(x)$. -/
def fnoLayerCLM {n m : ℕ} (W : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (R : (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (hR : BddAbove (Set.range fun ξ ↦ ‖R ξ‖)) : TorusL2Complex n m →L[ℂ] TorusL2Complex n m :=
  torusPointwiseCLM W +
    (torusVectorFourier n m).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      freqMultiplierCLM R hR ∘L
        (torusVectorFourier n m).toContinuousLinearEquiv.toContinuousLinearMap

section SingleLayerTheorems

variable {n m : ℕ} (W : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
  (R : (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
  (hR : BddAbove (Set.range fun ξ ↦ ‖R ξ‖))

/-- Definitional unfolding of `fnoLayerCLM`. -/
theorem fnoLayerCLM_def :
    fnoLayerCLM W R hR =
      torusPointwiseCLM W +
        (torusVectorFourier n m).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          freqMultiplierCLM R hR ∘L
            (torusVectorFourier n m).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- Evaluation of `fnoLayerCLM` on $v \in L^2(\mathbb{T}^n; \mathbb{C}^m)$. -/
@[simp, grind =]
theorem fnoLayerCLM_apply (v : TorusL2Complex n m) :
    fnoLayerCLM W R hR v =
      torusPointwiseCLM W v +
        (torusVectorFourier n m).symm (freqMultiplierCLM R hR (torusVectorFourier n m v)) := by
  rfl

/-- **Hilbert adjoint of a single FNO layer**: the adjoint of $T_{W, R}$ is $T_{W^*, R^*}$. -/
theorem adjoint_fnoLayerCLM :
    ContinuousLinearMap.adjoint (fnoLayerCLM W R hR) =
      fnoLayerCLM (ContinuousLinearMap.adjoint W)
        (fun ξ ↦ ContinuousLinearMap.adjoint (R ξ)) (bddAbove_range_norm_adjoint hR) := by
  rw [fnoLayerCLM_def, fnoLayerCLM_def, map_add, adjoint_torusPointwiseCLM,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_torusVectorFourier_symm, adjoint_freqMultiplierCLM R hR,
    adjoint_torusVectorFourier, ContinuousLinearMap.comp_assoc]

end SingleLayerTheorems

private lemma fnoLayerCLM_congr {n m : ℕ}
    {W₁ W₂ : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    {R₁ R₂ : (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    (hR₁ : BddAbove (Set.range fun ξ ↦ ‖R₁ ξ‖))
    (hR₂ : BddAbove (Set.range fun ξ ↦ ‖R₂ ξ‖)) (hW : W₁ = W₂) (hR : R₁ = R₂) :
    fnoLayerCLM W₁ R₁ hR₁ = fnoLayerCLM W₂ R₂ hR₂ := by
  subst hW; subst hR; rfl

private def compFinCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    {L : ℕ} → (Fin L → (H →L[ℂ] H)) → (H →L[ℂ] H)
  | 0, _ => ContinuousLinearMap.id ℂ H
  | L + 1, T => T (Fin.last L) ∘L compFinCLM (fun k : Fin L ↦ T k.castSucc)

private lemma compFinCLM_succ_right {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ∀ {L : ℕ} (T : Fin (L + 1) → (H →L[ℂ] H)),
      compFinCLM T = compFinCLM (fun k : Fin L ↦ T k.succ) ∘L T 0
  | 0, T => by
      change T (Fin.last 0) ∘L ContinuousLinearMap.id ℂ H = ContinuousLinearMap.id ℂ H ∘L T 0
      ext x; rfl
  | L + 1, T => by
      change T (Fin.last (L + 1)) ∘L compFinCLM (fun j : Fin (L + 1) ↦ T j.castSucc) =
        (T (Fin.last L).succ ∘L compFinCLM (fun k : Fin L ↦ T k.succ.castSucc)) ∘L T 0
      rw [compFinCLM_succ_right (fun j : Fin (L + 1) ↦ T j.castSucc),
        Fin.castSucc_zero, ← Fin.succ_last L, ← ContinuousLinearMap.comp_assoc]

private lemma adjoint_compFinCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    ∀ {L : ℕ} (T : Fin L → (H →L[ℂ] H)),
      ContinuousLinearMap.adjoint (compFinCLM T) =
        compFinCLM (fun k : Fin L ↦ ContinuousLinearMap.adjoint (T k.rev))
  | 0, _ => ContinuousLinearMap.adjoint_id
  | L + 1, T => by
      change ContinuousLinearMap.adjoint
          (T (Fin.last L) ∘L compFinCLM (fun k : Fin L ↦ T k.castSucc)) =
        compFinCLM (fun k : Fin (L + 1) ↦ ContinuousLinearMap.adjoint (T k.rev))
      rw [ContinuousLinearMap.adjoint_comp, adjoint_compFinCLM (fun k : Fin L ↦ T k.castSucc),
        compFinCLM_succ_right (fun k : Fin (L + 1) ↦ ContinuousLinearMap.adjoint (T k.rev)),
        Fin.rev_zero]
      congr 2; funext k; rw [Fin.rev_succ]

private lemma finInduction_castSucc {H : Type*} {L : ℕ} (T : Fin (L + 1) → (H → H)) (v₀ : H)
    (j : Fin (L + 1)) :
    Fin.induction (motive := fun _ ↦ H) v₀ (fun (k : Fin (L + 1)) (vk : H) ↦ T k vk) j.castSucc =
      Fin.induction (motive := fun _ ↦ H) v₀ (fun (k : Fin L) (vk : H) ↦ T k.castSucc vk) j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ k ih => rw [Fin.castSucc_succ, Fin.induction_succ, Fin.induction_succ, ih]

private lemma finInduction_last_eq_compFinCLM {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] :
    ∀ {L : ℕ} (T : Fin L → (H →L[ℂ] H)) (v₀ : H),
      Fin.induction (motive := fun _ ↦ H) v₀ (fun (k : Fin L) (vk : H) ↦ T k vk) (Fin.last L) =
        compFinCLM T v₀
  | 0, _, _ => rfl
  | L + 1, T, v₀ => by
      rw [← Fin.succ_last L, Fin.induction_succ,
        finInduction_castSucc (fun k ↦ ⇑(T k)) v₀ (Fin.last L),
        finInduction_last_eq_compFinCLM (fun k : Fin L ↦ T k.castSucc) v₀]
      rfl

/-- Ordered composition $T_{L-1} \circ \cdots \circ T_0$ of $L$ linear FNO hidden layers on
$L^2(\mathbb{T}^n; \mathbb{C}^m)$. -/
def fnoLayerStackCLM {n m L : ℕ}
    (W : Fin L → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (R : Fin L → (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖)) :
    TorusL2Complex n m →L[ℂ] TorusL2Complex n m :=
  compFinCLM (fun k : Fin L ↦ fnoLayerCLM (W k) (R k) (hR k))

/-- **$L$-layer linear Fourier Neural Operator**
$G = \mathcal{P}^* \circ T_{L-1} \circ \cdots \circ T_0 \circ \mathcal{P}$ on
$L^2(\mathbb{T}^n; \mathbb{C}^d)$. -/
def linearFNOCLM {n d m L : ℕ} (P : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (W : Fin L → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (R : Fin L → (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖)) :
    TorusL2Complex n d →L[ℂ] TorusL2Complex n d :=
  torusPointwiseCLM (ContinuousLinearMap.adjoint P) ∘L
    fnoLayerStackCLM W R hR ∘L torusPointwiseCLM P

/-- Explicit $L$-step hidden-state sequence $v_0, \dots, v_L \in L^2(\mathbb{T}^n; \mathbb{C}^m)$
with $v_0 = \mathcal{P} a$ and $v_{k+1} = T_k v_k$ for $k = 0, \dots, L-1$. -/
def fnoStateSeq {n d m L : ℕ} (P : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (W : Fin L → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (R : Fin L → (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖))
    (a : TorusL2Complex n d) : Fin (L + 1) → TorusL2Complex n m :=
  Fin.induction (torusPointwiseCLM P a)
    (fun (k : Fin L) (vk : TorusL2Complex n m) ↦ fnoLayerCLM (W k) (R k) (hR k) vk)

section MultiLayerTheorems

variable {n d m L : ℕ} (P : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin m))
  (W : Fin L → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
  (R : Fin L → (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
  (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖))

/-- Definitional unfolding of `linearFNOCLM`. -/
theorem linearFNOCLM_def :
    linearFNOCLM P W R hR =
      torusPointwiseCLM (ContinuousLinearMap.adjoint P) ∘L
        fnoLayerStackCLM W R hR ∘L torusPointwiseCLM P := by rfl

/-- Initial hidden state $v_0 = \mathcal{P} a$ of `fnoStateSeq`. -/
@[simp, grind =]
theorem fnoStateSeq_zero (a : TorusL2Complex n d) :
    fnoStateSeq P W R hR a 0 = torusPointwiseCLM P a := Fin.induction_zero _ _

/-- Single-step transition $v_{k+1} = T_k v_k$ of `fnoStateSeq`. -/
@[simp, grind =]
theorem fnoStateSeq_succ (a : TorusL2Complex n d) (k : Fin L) :
    fnoStateSeq P W R hR a k.succ =
      fnoLayerCLM (W k) (R k) (hR k) (fnoStateSeq P W R hR a k.castSucc) :=
  Fin.induction_succ _ _ k

/-- The terminal hidden state $v_L$ of `fnoStateSeq` equals `fnoLayerStackCLM W R hR (P a)`. -/
theorem fnoStateSeq_last (a : TorusL2Complex n d) :
    fnoStateSeq P W R hR a (Fin.last L) = fnoLayerStackCLM W R hR (torusPointwiseCLM P a) :=
  finInduction_last_eq_compFinCLM (fun k : Fin L ↦ fnoLayerCLM (W k) (R k) (hR k))
    (torusPointwiseCLM P a)

/-- **Equivalence of `linearFNOCLM` with the $L$-step state recursion**:
$G(a) = \mathcal{P}^* v_L$ where $v_0 = \mathcal{P} a$ and $v_{k+1} = T_k v_k$
for $k = 0, \dots, L-1$. -/
theorem linearFNOCLM_apply_eq_fnoStateSeq (a : TorusL2Complex n d) :
    linearFNOCLM P W R hR a =
      torusPointwiseCLM (ContinuousLinearMap.adjoint P)
        (fnoStateSeq P W R hR a (Fin.last L)) := by
  rw [fnoStateSeq_last, linearFNOCLM_def]; rfl

end MultiLayerTheorems

/-- Under $W_k = W_{L-1-k}^*$ and $R_k(\xi) = R_{L-1-k}(\xi)^*$, the hidden-layer stack
$T_{L-1} \circ \cdots \circ T_0$ is self-adjoint on $L^2(\mathbb{T}^n; \mathbb{C}^m)$. -/
theorem isSelfAdjoint_fnoLayerStackCLM {n m L : ℕ}
    {W : Fin L → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    {R : Fin L → (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖))
    (hW : ∀ k : Fin L, W k = ContinuousLinearMap.adjoint (W k.rev))
    (hR_symm : ∀ (k : Fin L) (ξ : Fin n → ℤ), R k ξ = ContinuousLinearMap.adjoint (R k.rev ξ)) :
    IsSelfAdjoint (fnoLayerStackCLM W R hR) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', fnoLayerStackCLM, adjoint_compFinCLM]
  congr 1; funext k; rw [adjoint_fnoLayerCLM (W k.rev) (R k.rev) (hR k.rev)]
  exact fnoLayerCLM_congr _ _ (hW k).symm (funext fun ξ ↦ (hR_symm k ξ).symm)

/-- **Self-Adjointness of Linear Fourier Neural Operators**: if $W_k = W_{L-1-k}^*$ and
$R_k(\xi) = R_{L-1-k}(\xi)^*$, `linearFNOCLM P W R hR` is self-adjoint on
$L^2(\mathbb{T}^n; \mathbb{C}^d)$. -/
theorem isSelfAdjoint_linearFNOCLM {n d m L : ℕ}
    (P : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin m))
    {W : Fin L → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    {R : Fin L → (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖))
    (hW : ∀ k : Fin L, W k = ContinuousLinearMap.adjoint (W k.rev))
    (hR_symm : ∀ (k : Fin L) (ξ : Fin n → ℤ), R k ξ = ContinuousLinearMap.adjoint (R k.rev ξ)) :
    IsSelfAdjoint (linearFNOCLM P W R hR) := by
  rw [linearFNOCLM_def, ← adjoint_torusPointwiseCLM P, ← ContinuousLinearMap.comp_assoc]
  exact (isSelfAdjoint_fnoLayerStackCLM hR hW hR_symm).adjoint_conj (torusPointwiseCLM P)

/-- Explicit Hilbert-adjoint fixed-point identity $G^* = G$ for a symmetric-pair linear SAFNO. -/
theorem adjoint_linearFNOCLM_eq_self {n d m L : ℕ}
    (P : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin m))
    {W : Fin L → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    {R : Fin L → (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖))
    (hW : ∀ k : Fin L, W k = ContinuousLinearMap.adjoint (W k.rev))
    (hR_symm : ∀ (k : Fin L) (ξ : Fin n → ℤ), R k ξ = ContinuousLinearMap.adjoint (R k.rev ξ)) :
    ContinuousLinearMap.adjoint (linearFNOCLM P W R hR) = linearFNOCLM P W R hR :=
  (isSelfAdjoint_linearFNOCLM P hR hW hR_symm).adjoint_eq

/-- **Inner-product symmetry of a linear SAFNO**: under $W_k = W_{L-1-k}^*$ and
$R_k(\xi) = R_{L-1-k}(\xi)^*$, $\langle G(a), b \rangle = \langle a, G(b) \rangle$. -/
theorem inner_linearFNOCLM_eq {n d m L : ℕ}
    (P : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin m))
    {W : Fin L → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    {R : Fin L → (Fin n → ℤ) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))}
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖))
    (hW : ∀ k : Fin L, W k = ContinuousLinearMap.adjoint (W k.rev))
    (hR_symm : ∀ (k : Fin L) (ξ : Fin n → ℤ), R k ξ = ContinuousLinearMap.adjoint (R k.rev ξ))
    (a b : TorusL2Complex n d) :
    ⟪linearFNOCLM P W R hR a, b⟫_ℂ = ⟪a, linearFNOCLM P W R hR b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_linearFNOCLM_eq_self P hR hW hR_symm]

private lemma toContinuousLinearMap_toEuclideanLin_conjTranspose {d m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℂ) :
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Aᴴ) =
      ContinuousLinearMap.adjoint
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]

/-- **$L$-layer linear Fourier Neural Operator parameterized by complex matrices**
$P \in \mathbb{C}^{m \times d}$, $W_k \in \mathbb{C}^{m \times m}$, and
$R_k : \mathbb{Z}^n \to \mathbb{C}^{m \times m}$ via `Matrix.toEuclideanLin`. -/
def matrixLinearFNOCLM {n d m L : ℕ} (P : Matrix (Fin m) (Fin d) ℂ)
    (W : Fin L → Matrix (Fin m) (Fin m) ℂ) (R : Fin L → (Fin n → ℤ) → Matrix (Fin m) (Fin m) ℂ)
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (R k ξ))‖)) :
    TorusL2Complex n d →L[ℂ] TorusL2Complex n d :=
  linearFNOCLM (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P))
    (fun k ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W k)))
    (fun k ξ ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (R k ξ))) hR

section MatrixLinearTheorems

variable {n d m L : ℕ} (P : Matrix (Fin m) (Fin d) ℂ) (W : Fin L → Matrix (Fin m) (Fin m) ℂ)
  (R : Fin L → (Fin n → ℤ) → Matrix (Fin m) (Fin m) ℂ)
  (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (R k ξ))‖))

/-- Definitional unfolding of `matrixLinearFNOCLM`. -/
theorem matrixLinearFNOCLM_def :
    matrixLinearFNOCLM P W R hR =
      linearFNOCLM (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P))
        (fun k ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W k)))
        (fun k ξ ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (R k ξ))) hR := by rfl

/-- State-recursion representation $G(a) = P^{\mathsf{H}} v_L$ of `matrixLinearFNOCLM`. -/
theorem matrixLinearFNOCLM_apply_eq_fnoStateSeq (a : TorusL2Complex n d) :
    matrixLinearFNOCLM P W R hR a =
      torusPointwiseCLM (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pᴴ))
        (fnoStateSeq (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P))
          (fun k ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W k)))
          (fun k ξ ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (R k ξ)))
          hR a (Fin.last L)) := by
  rw [matrixLinearFNOCLM_def, linearFNOCLM_apply_eq_fnoStateSeq,
    toContinuousLinearMap_toEuclideanLin_conjTranspose]

end MatrixLinearTheorems

/-- **Self-Adjointness of Matrix-Parameterized Linear SAFNOs**: if $W_k = W_{L-1-k}^{\mathsf{H}}$
and $R_k(\xi) = R_{L-1-k}(\xi)^{\mathsf{H}}$ with uniformly bounded operator norms, then
`matrixLinearFNOCLM P W R hR` is self-adjoint on $L^2(\mathbb{T}^n; \mathbb{C}^d)$. -/
theorem isSelfAdjoint_matrixLinearFNOCLM {n d m L : ℕ} (P : Matrix (Fin m) (Fin d) ℂ)
    {W : Fin L → Matrix (Fin m) (Fin m) ℂ} {R : Fin L → (Fin n → ℤ) → Matrix (Fin m) (Fin m) ℂ}
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (R k ξ))‖))
    (hW : ∀ k : Fin L, W k = (W k.rev)ᴴ)
    (hR_symm : ∀ (k : Fin L) (ξ : Fin n → ℤ), R k ξ = (R k.rev ξ)ᴴ) :
    IsSelfAdjoint (matrixLinearFNOCLM P W R hR) := by
  refine isSelfAdjoint_linearFNOCLM _ hR (fun k ↦ ?_) (fun k ξ ↦ ?_)
  · rw [hW k, toContinuousLinearMap_toEuclideanLin_conjTranspose]
  · rw [hR_symm k ξ, toContinuousLinearMap_toEuclideanLin_conjTranspose]

/-- **Inner-product symmetry of Matrix-Parameterized Linear SAFNOs**: under
$W_k = W_{L-1-k}^{\mathsf{H}}$ and $R_k(\xi) = R_{L-1-k}(\xi)^{\mathsf{H}}$,
$\langle G(a), b \rangle = \langle a, G(b) \rangle$. -/
theorem inner_matrixLinearFNOCLM_eq {n d m L : ℕ} (P : Matrix (Fin m) (Fin d) ℂ)
    {W : Fin L → Matrix (Fin m) (Fin m) ℂ} {R : Fin L → (Fin n → ℤ) → Matrix (Fin m) (Fin m) ℂ}
    (hR : ∀ k : Fin L, BddAbove (Set.range fun ξ ↦
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (R k ξ))‖))
    (hW : ∀ k : Fin L, W k = (W k.rev)ᴴ)
    (hR_symm : ∀ (k : Fin L) (ξ : Fin n → ℤ), R k ξ = (R k.rev ξ)ᴴ)
    (a b : TorusL2Complex n d) :
    ⟪matrixLinearFNOCLM P W R hR a, b⟫_ℂ = ⟪a, matrixLinearFNOCLM P W R hR b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,
    (isSelfAdjoint_matrixLinearFNOCLM P hR hW hR_symm).adjoint_eq]

/-- Concrete two-layer SAFNO witness on $L^2(\mathbb{T}^1; \mathbb{C}^1)$ whose individual hidden
layers are not self-adjoint ($W_0 = i I$, $W_1 = -i I$), while the reverse-layer adjoint-pair
symmetry holds and the composed 2-layer SAFNO is both self-adjoint and nonzero. -/
theorem exists_nonSelfAdjointLayer_selfAdjoint_linearFNOCLM :
    ∃ (P : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))
      (W : Fin 2 → (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
      (R : Fin 2 → (Fin 1 → ℤ) → (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
      (hR : ∀ k : Fin 2, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖)),
      (∀ k : Fin 2, W k = ContinuousLinearMap.adjoint (W k.rev)) ∧
      (∀ (k : Fin 2) (ξ : Fin 1 → ℤ), R k ξ = ContinuousLinearMap.adjoint (R k.rev ξ)) ∧
      ¬ IsSelfAdjoint (fnoLayerCLM (W 0) (R 0) (hR 0)) ∧
      IsSelfAdjoint (linearFNOCLM P W R hR) ∧
      linearFNOCLM P W R hR ≠ 0 := by
  let id1 := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
  let W : Fin 2 → (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) :=
    ![I • id1, (-I) • id1]
  let R : Fin 2 → (Fin 1 → ℤ) → (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) :=
    fun _ _ ↦ 0
  have hR : ∀ k : Fin 2, BddAbove (Set.range fun ξ ↦ ‖R k ξ‖) :=
    fun _ ↦ ⟨0, by rintro _ ⟨_, rfl⟩; simp [R]⟩
  have hW : ∀ k : Fin 2, W k = ContinuousLinearMap.adjoint (W k.rev) := fun k ↦ by
    fin_cases k <;> simp [W, id1, Fin.rev, map_smulₛₗ, ContinuousLinearMap.adjoint_id]
  have hR_symm : ∀ (k : Fin 2) (ξ : Fin 1 → ℤ),
      R k ξ = ContinuousLinearMap.adjoint (R k.rev ξ) := fun _ _ ↦ by simp [R]
  have he₀ : EuclideanSpace.single (0 : Fin 1) (1 : ℂ) ≠ 0 := fun h0 ↦ by
    have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)).ofLp 0 = 0 := by rw [h0]; rfl
    simp at h1
  let v₀ : TorusL2Complex 1 1 := torusVectorModeLp 1 1 0 (EuclideanSpace.single 0 1)
  have hv₀_norm : ‖v₀‖ = 1 := by rw [norm_torusVectorModeLp, PiLp.norm_single, norm_one]
  have hfreq_zero (k : Fin 2) : freqMultiplierCLM (R k) (hR k) = 0 := by ext vh ξ i; simp [R]
  have hlayer (k : Fin 2) : fnoLayerCLM (W k) (R k) (hR k) = torusPointwiseCLM (W k) := by
    ext v : 1; simp [fnoLayerCLM_apply, hfreq_zero]
  have hnotSA : ¬ IsSelfAdjoint (fnoLayerCLM (W 0) (R 0) (hR 0)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', hlayer 0, adjoint_torusPointwiseCLM]
    intro hEq
    have hae_eq : ∀ᵐ x : UnitAddTorus (Fin 1),
        ContinuousLinearMap.adjoint (W 0) (mFourier 0 x • EuclideanSpace.single 0 1) =
          W 0 (mFourier 0 x • EuclideanSpace.single 0 1) := by
      filter_upwards [coeFn_torusPointwiseCLM (n := 1) (ContinuousLinearMap.adjoint (W 0)) v₀,
        DFunLike.congr_fun hEq v₀ ▸ coeFn_torusPointwiseCLM (n := 1) (W 0) v₀,
        coeFn_torusVectorModeLp 1 1 0 (EuclideanSpace.single 0 1)] with x hx1 hx2 hx0
      change torusPointwiseCLM (ContinuousLinearMap.adjoint (W 0)) v₀ x = _ at hx1
      rw [← hx0, ← hx1, hx2]
    obtain ⟨x, hx⟩ := hae_eq.exists
    simp only [mFourier_zero, ContinuousMap.one_apply, one_smul, W, id1, Matrix.cons_val_zero,
      map_smulₛₗ, ContinuousLinearMap.adjoint_id, conj_I, smul_apply,
      ContinuousLinearMap.id_apply] at hx
    have h2I : (-I - I : ℂ) • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) = 0 := by
      rw [sub_smul, hx, sub_self]
    rcases smul_eq_zero.mp h2I with hI | hsingle
    · have hIm := congrArg Complex.im hI; norm_num at hIm
    · exact he₀ hsingle
  have hG_eq_id : linearFNOCLM id1 W R hR = ContinuousLinearMap.id ℂ (TorusL2Complex 1 1) := by
    ext v : 1
    have hstack : fnoLayerStackCLM W R hR =
        torusPointwiseCLM (W 1) ∘L torusPointwiseCLM (W 0) := by
      change (fnoLayerCLM (W 1) (R 1) (hR 1) ∘L
        (fnoLayerCLM (W 0) (R 0) (hR 0) ∘L ContinuousLinearMap.id ℂ _)) = _
      rw [hlayer 1, hlayer 0]; ext u : 1; rfl
    rw [linearFNOCLM_def, hstack, ← torusPointwiseCLM_comp]
    have hW10 : W 1 ∘L W 0 = id1 := by ext z i; simp [W, id1, ← mul_assoc]
    have hid :
        torusPointwiseCLM (n := 1) id1 = ContinuousLinearMap.id ℂ (TorusL2Complex 1 1) := by
      ext u : 1; ext1
      filter_upwards [coeFn_torusPointwiseCLM (n := 1) id1 u] with x hx
      simpa [id1] using hx
    simp [hW10, id1, ContinuousLinearMap.adjoint_id, hid]
  have hG_ne : linearFNOCLM id1 W R hR ≠ 0 := fun h0 ↦ by
    have hv : ‖linearFNOCLM id1 W R hR v₀‖ = 0 := by rw [h0]; simp
    rw [hG_eq_id, ContinuousLinearMap.id_apply, hv₀_norm] at hv; norm_num at hv
  exact ⟨id1, W, R, hR, hW, hR_symm, hnotSA,
    isSelfAdjoint_linearFNOCLM id1 hR hW hR_symm, hG_ne⟩

/-! ### 3. Real-Valued Finite-Mode Spectral Smoothing Operators -/

/-- **Real-valued finite-mode cosine Fourier neural operator** on
$L^2(\mathbb{T}^n; \mathbb{R}^d) \to L^2(\mathbb{T}^n; \mathbb{R}^m)$ supported on a finite
frequency set `S` with modewise linear operators `A k`. -/
def realFiniteModeFNOCLM {n d m : ℕ} (S : Finset (Fin n → ℤ))
    (A : (Fin n → ℤ) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))) :
    TorusL2Real n d →L[ℝ] TorusL2Real n m :=
  (ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin m)) 2
      (volume : Measure (UnitAddTorus (Fin n))) ℝ) ∘L
    ∑ k ∈ S, realCosModeSynthCLM k ∘L A k ∘L realCosModeCoeffCLM n d k

section RealFiniteModeTheorems

variable {n d m : ℕ} (S : Finset (Fin n → ℤ))
  (A : (Fin n → ℤ) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)))

/-- Definitional unfolding of `realFiniteModeFNOCLM`. -/
theorem realFiniteModeFNOCLM_def :
    realFiniteModeFNOCLM S A =
      (ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin m)) 2
          (volume : Measure (UnitAddTorus (Fin n))) ℝ) ∘L
        ∑ k ∈ S, realCosModeSynthCLM k ∘L A k ∘L realCosModeCoeffCLM n d k := by rfl

private lemma realFiniteModeFNOCLM_apply_eq_sum (u : TorusL2Real n d) :
    realFiniteModeFNOCLM S A u =
      ∑ k ∈ S, ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin m)) 2
        (volume : Measure (UnitAddTorus (Fin n))) ℝ
        (realCosModeSynthCLM k (A k (realCosModeCoeffCLM n d k u))) := by
  simp [realFiniteModeFNOCLM, map_sum]

/-- Almost-everywhere pointwise formula for `realFiniteModeFNOCLM S A u`. -/
theorem coeFn_realFiniteModeFNOCLM (u : TorusL2Real n d) :
    (realFiniteModeFNOCLM S A u : UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin m)) =ᵐ[volume]
      fun x ↦ ∑ k ∈ S, (mFourier k x).re • A k (realCosModeCoeffCLM n d k u) := by
  let g : C(UnitAddTorus (Fin n), EuclideanSpace ℝ (Fin m)) :=
    (∑ k ∈ S, realCosModeSynthCLM k ∘L A k ∘L realCosModeCoeffCLM n d k) u
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (volume : Measure (UnitAddTorus (Fin n))) g] with x hx
  refine hx.trans ?_
  simp only [g, FunLike.coe_sum, Finset.sum_apply, ContinuousMap.coe_sum,
    ContinuousLinearMap.comp_apply, realCosModeSynthCLM_apply]

/-- **Explicit $L^2 \to L^\infty$ spectral smoothing bound** for `realFiniteModeFNOCLM`:
for every $h \in L^2(\mathbb{T}^n; \mathbb{R}^d)$, almost everywhere on $\mathbb{T}^n$ one has
$\|(K h)(x)\| \le \left(\sum_{k \in S} \|A_k\|_{\mathrm{op}}\right) \|h\|_{L^2}$. -/
theorem ae_norm_realFiniteModeFNOCLM_le (h : TorusL2Real n d) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))),
      ‖realFiniteModeFNOCLM S A h x‖ ≤ (∑ k ∈ S, ‖A k‖) * ‖h‖ := by
  filter_upwards [coeFn_realFiniteModeFNOCLM S A h] with x hx
  rw [hx, Finset.sum_mul]
  refine (norm_sum_le S _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : |(mFourier k x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (norm_mFourier_apply k x).le
  calc
    |(mFourier k x).re| * ‖A k (realCosModeCoeffCLM n d k h)‖
        ≤ 1 * (‖A k‖ * ‖realCosModeCoeffCLM n d k h‖) :=
          mul_le_mul h1 ((A k).le_opNorm _) (norm_nonneg _) zero_le_one
    _ ≤ ‖A k‖ * ‖h‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (norm_realCosModeCoeffCLM_apply_le k h) (norm_nonneg _)

/-- **Existential $L^2 \to L^\infty$ smoothing bound** for `realFiniteModeFNOCLM`: there exists
$C \ge 0$ with $\|(K h)(x)\| \le C \|h\|_{L^2}$ almost everywhere for all $h$. -/
theorem exists_ae_norm_realFiniteModeFNOCLM_le :
    ∃ C ≥ 0, ∀ h : TorusL2Real n d,
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))),
        ‖realFiniteModeFNOCLM S A h x‖ ≤ C * ‖h‖ :=
  ⟨∑ k ∈ S, ‖A k‖, Finset.sum_nonneg fun k _ ↦ norm_nonneg (A k),
    ae_norm_realFiniteModeFNOCLM_le S A⟩

/-- **Hilbert adjoint of `realFiniteModeFNOCLM`**: replaces each mode weight `A k` by
`(A k).adjoint`. -/
theorem adjoint_realFiniteModeFNOCLM :
    ContinuousLinearMap.adjoint (realFiniteModeFNOCLM S A) =
      realFiniteModeFNOCLM S (fun k ↦ ContinuousLinearMap.adjoint (A k)) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro v u
  rw [realFiniteModeFNOCLM_apply_eq_sum, realFiniteModeFNOCLM_apply_eq_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_toLp_realCosModeSynthCLM_left, real_inner_comm _ v,
    inner_toLp_realCosModeSynthCLM_left, real_inner_comm (realCosModeCoeffCLM n m k v),
    ContinuousLinearMap.adjoint_inner_left]

end RealFiniteModeTheorems

/-- **Self-adjointness of `realFiniteModeFNOCLM`**: if every $A_k$ ($k \in S$) is self-adjoint,
then `realFiniteModeFNOCLM S A` is self-adjoint on $L^2(\mathbb{T}^n; \mathbb{R}^m)$. -/
theorem isSelfAdjoint_realFiniteModeFNOCLM {n m : ℕ} (S : Finset (Fin n → ℤ))
    {A : (Fin n → ℤ) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))}
    (hA : ∀ k ∈ S, IsSelfAdjoint (A k)) : IsSelfAdjoint (realFiniteModeFNOCLM S A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_realFiniteModeFNOCLM,
    realFiniteModeFNOCLM_def, realFiniteModeFNOCLM_def]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [(hA k hk).adjoint_eq]

/-- **Spatial-mean real Fourier operator** sending $u$ to $x \mapsto P(\int u)$. -/
def torusRealMeanCLM {n d m : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    TorusL2Real n d →L[ℝ] TorusL2Real n m :=
  realFiniteModeFNOCLM ({0} : Finset (Fin n → ℤ)) (fun _ ↦ P)

/-- Definitional unfolding of `torusRealMeanCLM`. -/
theorem torusRealMeanCLM_def {n d m : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    torusRealMeanCLM P = realFiniteModeFNOCLM ({0} : Finset (Fin n → ℤ)) (fun _ ↦ P) := by rfl

/-- Almost-everywhere evaluation of `torusRealMeanCLM P u` as `fun _ ↦ P (∫ x, u x)`. -/
theorem coeFn_torusRealMeanCLM {n d m : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (u : TorusL2Real n d) :
    (torusRealMeanCLM P u : UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin m)) =ᵐ[volume]
      fun _ ↦ P (∫ x : UnitAddTorus (Fin n), u x) := by
  rw [torusRealMeanCLM]
  filter_upwards [coeFn_realFiniteModeFNOCLM ({0} : Finset (Fin n → ℤ)) (fun _ ↦ P) u] with x hx
  simpa [mFourier_zero] using hx

/-- $L^2 \to L^\infty$ smoothing bound for `torusRealMeanCLM P`. -/
theorem exists_ae_norm_torusRealMeanCLM_le {n d m : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ C ≥ 0, ∀ h : TorusL2Real n d,
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖torusRealMeanCLM P h x‖ ≤ C * ‖h‖ :=
  exists_ae_norm_realFiniteModeFNOCLM_le ({0} : Finset (Fin n → ℤ)) (fun _ ↦ P)

/-- Concrete two-mode real-valued smoothing SAFNO on $L^2(\mathbb{T}^1; \mathbb{R}^1)$ retaining
both the spatial mean ($k = 0$) and the fundamental cosine mode ($k = 1$). -/
def torusRealSmoothingSAFNO : TorusL2Real 1 1 →L[ℝ] TorusL2Real 1 1 :=
  realFiniteModeFNOCLM ({0, fun _ ↦ 1} : Finset (Fin 1 → ℤ))
    (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))

/-- Definitional unfolding of `torusRealSmoothingSAFNO`. -/
theorem torusRealSmoothingSAFNO_def : torusRealSmoothingSAFNO =
    realFiniteModeFNOCLM ({0, fun _ ↦ 1} : Finset (Fin 1 → ℤ))
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by rfl

/-- `torusRealSmoothingSAFNO` is self-adjoint on $L^2(\mathbb{T}^1; \mathbb{R}^1)$. -/
theorem isSelfAdjoint_torusRealSmoothingSAFNO : IsSelfAdjoint torusRealSmoothingSAFNO :=
  isSelfAdjoint_realFiniteModeFNOCLM _ fun _ _ ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_id]

/-- `torusRealSmoothingSAFNO` satisfies an $L^2 \to L^\infty$ essential-supremum bound. -/
theorem exists_ae_norm_torusRealSmoothingSAFNO_le :
    ∃ C ≥ 0, ∀ h : TorusL2Real 1 1,
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 1))), ‖torusRealSmoothingSAFNO h x‖ ≤ C * ‖h‖ :=
  exists_ae_norm_realFiniteModeFNOCLM_le _ _

/-- `torusRealSmoothingSAFNO` is nonzero on $L^2(\mathbb{T}^1; \mathbb{R}^1)$. -/
theorem torusRealSmoothingSAFNO_ne_zero : torusRealSmoothingSAFNO ≠ 0 := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let u₀ : TorusL2Real 1 1 := Lp.const 2 (volume : Measure (UnitAddTorus (Fin 1))) e₀
  have hk01 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ 1) := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hKu₀ : (torusRealSmoothingSAFNO u₀ :
      UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume] fun _ ↦ e₀ := by
    rw [torusRealSmoothingSAFNO]
    filter_upwards [coeFn_realFiniteModeFNOCLM ({0, fun _ ↦ 1} : Finset (Fin 1 → ℤ))
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u₀] with x hx
    rw [hx, Finset.sum_pair hk01, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      realCosModeCoeffCLM_const, realCosModeCoeffCLM_const]
    simp [hk01.symm, mFourier_zero]
  intro hzero
  have hKu₀_zero : torusRealSmoothingSAFNO u₀ = 0 := by rw [hzero, zero_apply]
  have hae0 : ∀ᵐ _ : UnitAddTorus (Fin 1), e₀ = 0 := by
    filter_upwards [hKu₀,
      hKu₀_zero ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
        (volume : Measure (UnitAddTorus (Fin 1)))] with x hx1 hx2
    exact hx1.symm.trans hx2
  obtain ⟨_, hx⟩ := hae0.exists
  rw [hx, norm_zero] at he₀_norm; norm_num at he₀_norm

end Papers.arxiv_2605_15881
