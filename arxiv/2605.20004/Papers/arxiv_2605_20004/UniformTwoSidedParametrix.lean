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

public import Papers.arxiv_2605_20004.InteriorParametrixBridge
public import Papers.arxiv_2605_20004.InteriorTwoSidedSmoothing

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Pseudodifferential.OutputSupport
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Uniform Two-Sided Parametrix Bounds and Bridges to `IsInteriorClassicalPsiDO`

Self-adjointness helpers on $H^0(\mathbb{R}^n; \mathbb{C})$, uniform-in-$(\gamma, q)$ two-sided
$H^{-M} \to H^N$ remainder factorization and norm bounds for localized parametrices of symmetric
left inverses of $-\nabla \cdot (\gamma_{\mathrm{ext}} \nabla) + q_{\mathrm{ext}}$, and
deterministic and weak-expectation bridges to `IsInteriorClassicalPsiDO` in Lean with standard
axioms for Cătălin I. Cârstea, *"A note on several inverse problems with generally random
coefficients"* (`arXiv:2605.20004`).

## Main results

* `inner_extendComplexOp_symm`, `inner_smulLeftCLM_testToSchwartzC_symm`: symmetry on $H^0$ of
  complexified symmetric real $L^2(\Omega)$ operators and real smooth test cutoffs.
* `exists_uniform_divSchrod_twoSided_remainder_bound`: deterministic uniform $H^{-M} \to H^N$
  two-sided remainder factorization and norm bound `‖T‖ * C₁ + C₂` over all $(\gamma, q)$
  satisfying `CNBoundsOn` and symmetric left-inverse operators `T`.
* `isInteriorClassicalPsiDO_det_of_cnBoundsOn`,
  `isInteriorClassicalPsiDO_weakExp_of_cnBoundsOn`: deterministic and averaged bridges to
  `IsInteriorClassicalPsiDO Ω _ (-2)`.

## References

* Cătălin I. Cârstea, *"A note on several inverse problems with generally random coefficients"*,
  `arXiv:2605.20004`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set
open TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Self-Adjointness Helpers on `H⁰` -/

section SelfAdjointness

/-- Complexification of a symmetric real `L²(Ω)` operator is symmetric on `H⁰(ℝⁿ; ℂ)`. -/
theorem inner_extendComplexOp_symm {n : ℕ} (Ω : Opens (CoordinateSpace n))
    {T : L2Space Ω →L[ℝ] L2Space Ω}
    (hT : ∀ a b : L2Space Ω, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ)
    (u v : H^{0}(CoordinateSpace n, ℂ)) :
    inner ℂ (extendComplexOp Ω T u) v = inner ℂ u (extendComplexOp Ω T v) := by
  let u₁ := restrictLp Ω 2 (Complex.reCLM.compLp u.toLp)
  let u₂ := restrictLp Ω 2 (Complex.imCLM.compLp u.toLp)
  let v₁ := restrictLp Ω 2 (Complex.reCLM.compLp v.toLp)
  let v₂ := restrictLp Ω 2 (Complex.imCLM.compLp v.toLp)
  have hrhs : inner ℂ u (extendComplexOp Ω T v) =
      starRingEnd ℂ (inner ℂ (extendComplexOp Ω T v) u) :=
    (inner_conj_symm (𝕜 := ℂ) u (extendComplexOp Ω T v)).symm
  rw [inner_extendComplexOp_eq Ω T u v, hrhs, inner_extendComplexOp_eq Ω T v u]
  have h11 : ⟪T u₁, v₁⟫_ℝ = ⟪T v₁, u₁⟫_ℝ := by rw [hT, real_inner_comm]
  have h22 : ⟪T u₂, v₂⟫_ℝ = ⟪T v₂, u₂⟫_ℝ := by rw [hT, real_inner_comm]
  have h12 : ⟪T u₁, v₂⟫_ℝ = ⟪T v₂, u₁⟫_ℝ := by rw [hT, real_inner_comm]
  have h21 : ⟪T u₂, v₁⟫_ℝ = ⟪T v₁, u₂⟫_ℝ := by rw [hT, real_inner_comm]
  apply Complex.ext
  · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, mul_zero, zero_mul, sub_zero, add_zero, neg_zero]
    exact congrArg₂ (· + ·) h11 h22
  · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.neg_im, zero_add, one_mul, mul_zero, neg_mul]
    rw [h12, h21]
    ring

/-- Left multiplication on `H⁰(ℝⁿ; ℂ)` by a real test cutoff `χ ∈ 𝓓(Ω, ℝ)` is symmetric. -/
theorem inner_smulLeftCLM_testToSchwartzC_symm {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (χ : 𝓓(Ω, ℝ)) (u v : H^{0}(CoordinateSpace n, ℂ)) :
    inner ℂ (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) u) v =
      inner ℂ u (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) v) := by
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
    (E := CoordinateSpace n) (F := ℂ) (p := 2) 0 ENNReal.ofNat_ne_top
  refine hdense.induction ?_ ?_ u
  · rintro _ ⟨φ, rfl⟩
    refine hdense.induction ?_ ?_ v
    · rintro _ ⟨ψ, rfl⟩
      rw [smulLeftCLM_toBesselPotentialSpaceCLM' 0 (testToSchwartzC χ) φ,
        smulLeftCLM_toBesselPotentialSpaceCLM' 0 (testToSchwartzC χ) ψ,
        ← BesselPotentialSpace.inner_toLp_toLp, ← BesselPotentialSpace.inner_toLp_toLp,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp
          (SchwartzMap.smulLeftCLM ℂ (testToSchwartzC χ : CoordinateSpace n → ℂ) φ) 2
          (volume : Measure (CoordinateSpace n)),
        SchwartzMap.coeFn_toLp ψ 2 (volume : Measure (CoordinateSpace n)),
        SchwartzMap.coeFn_toLp φ 2 (volume : Measure (CoordinateSpace n)),
        SchwartzMap.coeFn_toLp
          (SchwartzMap.smulLeftCLM ℂ (testToSchwartzC χ : CoordinateSpace n → ℂ) ψ) 2
          (volume : Measure (CoordinateSpace n))] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4,
        SchwartzMap.smulLeftCLM_apply_apply (testToSchwartzC χ).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (testToSchwartzC χ).hasTemperateGrowth,
        testToSchwartzC_apply]
      simp only [smul_eq_mul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ)).continuous)
  · exact isClosed_eq
      ((BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ)).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)

end SelfAdjointness

/-! ### 2. Uniform Two-Sided $H^{-M} \to H^{+N}$ Parametrix Remainder Bound -/

section UniformTwoSidedBound

private lemma smulLeftCLM_comp_inclusion_twoSided {n : ℕ} {r s : ℝ} (h : r ≤ s)
    (φ : 𝓢(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.smulLeftCLM (F := ℂ) r φ ∘L BesselPotentialSpace.inclusion h =
      BesselPotentialSpace.inclusion h ∘L BesselPotentialSpace.smulLeftCLM (F := ℂ) s φ := by
  ext1 u
  apply BesselPotentialSpace.ext
  simp [BesselPotentialSpace.toDistr_smulLeftCLM, BesselPotentialSpace.toDistr_inclusion]

private lemma coefficient_sharpTerm_eq_zero_of_notMem' {n : ℕ} {m₁ m₂ : ℝ}
    (a : Symbol n ℂ ℂ m₁) {b : Symbol n ℂ ℂ m₂} {K : Set (CoordinateSpace n)}
    (hK : IsClosed K) (hbK : ∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0)
    (k : ℕ) {x : CoordinateSpace n} (hx : x ∉ K) (ξ : CoordinateSpace n) :
    (a.sharpTerm b k).coefficient (x, ξ) = 0 := by
  rw [Symbol.coefficient_sharpTerm]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
  have hzero : ∀ᶠ y in 𝓝 x, ∀ η, b.coefficient (y, η) = 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy η
    exact hbK y hy η
  rw [TauCeti.mixedDeriv_eq_zero_of_eventually hzero _ _, ContinuousLinearMap.comp_zero]

private lemma coefficient_sharpTerm_sum_right' {n : ℕ} {m₁ m₂ : ℝ} {ι : Type*} (s : Finset ι)
    (a : Symbol n ℂ ℂ m₁) (b : ι → Symbol n ℂ ℂ m₂) (k : ℕ) (x ξ : CoordinateSpace n) :
    (a.sharpTerm (∑ j ∈ s, b j) k).coefficient (x, ξ) =
      ∑ j ∈ s, (a.sharpTerm (b j) k).coefficient (x, ξ) := by
  classical
  rw [Symbol.coefficient_sharpTerm]
  simp_rw [Symbol.coefficient_sharpTerm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsum : TauCeti.mixedDeriv (List.ofFn w) [] (∑ j ∈ s, b j).coefficient x ξ =
      ∑ j ∈ s, TauCeti.mixedDeriv (List.ofFn w) [] (b j).coefficient x ξ := by
    rw [Symbol.coefficient_sum, TauCeti.mixedDeriv_sum (fun j _ ↦ (b j).contDiff_coefficient)]
  rw [hsum]
  clear hsum
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, ContinuousLinearMap.comp_add, smul_add]
    rw [ih]

private def localLeftSym {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η η_ext : 𝓓(Ω, ℝ)) (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) (K : ℕ) :
    Symbol n ℂ ℂ 0 :=
  ∑ k ∈ Finset.range 3,
    Symbol.inclusion (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      ((divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
        (contDiff_smoothExtConductivity γ η_ext)
        (contDiff_smoothExtPotential q η_ext)).toSymbol.sharpTerm
          (sepParamPartialSum (fun e ↦ e.evalSOC γ q) η χ₀ (K + 1)) k)

private lemma coefficient_localLeftSym_eq_zero_of_notMem {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (η η_ext : 𝓓(Ω, ℝ))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) (γ : SmoothPosConductivity Ω)
    (q : SmoothNonnegPotential Ω) (K : ℕ) {x : CoordinateSpace n}
    (hx : x ∉ tsupport (η : CoordinateSpace n → ℝ)) (ξ : CoordinateSpace n) :
    (localLeftSym η η_ext χ₀ γ q K).coefficient (x, ξ) = 0 := by
  rw [localLeftSym, Symbol.coefficient_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Symbol.coefficient_inclusion]
  exact coefficient_sharpTerm_eq_zero_of_notMem' _ (isClosed_tsupport _)
    (fun y hy ζ ↦ coefficient_sepParamPartialSum_eq_zero_of_notMem _ η χ₀ (K + 1) hy ζ) k hx ξ

private lemma exists_seminorm_localLeftSym_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (K_c : Compacts (CoordinateSpace n))
    {η η_ext : 𝓓(Ω, ℝ)} (hK_sub : (K_c : Set (CoordinateSpace n)) ⊆ interior {z | η_ext z = 1})
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (K : ℕ) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
      CNBoundsOn hΩ γ q c₀ G Q →
      Symbol.seminorm K_c α β (localLeftSym η η_ext χ₀ γ q K) ≤ C := by
  choose t_k C_k hCk0 hCk using fun k : ℕ ↦
    exists_seminorm_sharpTerm_divSchrod_le hΩ K_c hK_sub hc₀ hG hQ α β k (-2 : ℝ)
  let B := coeffBoundTable (n := n) c₀ G Q
  have hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  choose C_j hCj0 hCj using fun (j : ℕ) (p : List (Fin n) × List (Fin n)) ↦
    exists_seminorm_sepParamSymbol_le K_c η χ₀ j p.1 p.2 B hB
  let C_part : List (Fin n) × List (Fin n) → ℝ := fun p ↦ ∑ j ∈ Finset.range (K + 1), C_j j p
  have hCpart0 : ∀ p, 0 ≤ C_part p := fun p ↦ Finset.sum_nonneg fun j _ ↦ hCj0 j p
  let C := ∑ k ∈ Finset.range 3, C_k k * ∑ p ∈ t_k k, C_part p
  refine ⟨C, Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hCk0 k) (Finset.sum_nonneg fun p _ ↦ hCpart0 p), fun {γ q} hCN ↦ ?_⟩
  rw [localLeftSym]
  refine (seminorm_finset_sum_le K_c α β _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (Symbol.seminorm_inclusion_le _ K_c α β _).trans ?_
  refine (hCk k hCN (sepParamPartialSum (fun e ↦ e.evalSOC γ q) η χ₀ (K + 1))).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (hCk0 k)
  rw [sepParamPartialSum_eq_sum]
  refine (seminorm_finset_sum_le K_c p.1 p.2 _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (Symbol.seminorm_inclusion_le _ K_c p.1 p.2 _).trans
    (hCj j p (fun e ↦ e.evalSOC γ q) (satisfiesBoundTable_evalSOC hΩ hCN))

private def localInnerRemHi1 {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η₁ η η_ext : 𝓓(Ω, ℝ)) (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) (K : ℕ) :
    Symbol n ℂ ℂ (-(K : ℝ)) :=
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let P := divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
    (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
  ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (K + 1),
    if hjk : K + 1 ≤ j + k then
      Symbol.inclusion
        (by have hjk' : (K : ℝ) + 1 ≤ (j : ℝ) + (k : ℝ) := by exact_mod_cast hjk
            linarith)
        (L₀.comp (P.toSymbol.sharpTerm (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k))
    else 0

private def localInnerRemHi2 {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η₁ η : 𝓓(Ω, ℝ)) (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) (K : ℕ) :
    Symbol n ℂ ℂ (-(K : ℝ)) :=
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (K + 1),
    if j + k < K + 1 then
      ∑ i ∈ Finset.range 3,
        if hijk : K + 1 ≤ i + j + k then
          Symbol.inclusion
            (by have hijk' : (K : ℝ) + 1 ≤ (i : ℝ) + (j : ℝ) + (k : ℝ) := by exact_mod_cast hijk
                linarith)
            (L₀.comp ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
              (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k))
        else 0
    else 0

private lemma coefficient_localInnerRemHi_eq_zero_of_notMem {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η₁ η η_ext : 𝓓(Ω, ℝ)) (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) (K : ℕ)
    {x : CoordinateSpace n} (hx : x ∉ tsupport (η₁ : CoordinateSpace n → ℝ))
    (ξ : CoordinateSpace n) :
    (-(localInnerRemHi1 η₁ η η_ext χ₀ γ q K + localInnerRemHi2 η₁ η χ₀ γ q K)).coefficient
        (x, ξ) = 0 := by
  have hη₁ : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hL₀ : ∀ (d : ℝ) (a : Symbol n ℂ ℂ d),
      ((Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)).comp a).coefficient (x, ξ) = 0 :=
    fun d a ↦ by simp [Symbol.coefficient_comp, Symbol.coefficient_ofSpatialSchwartz, hη₁]
  have h1 : (localInnerRemHi1 η₁ η η_ext χ₀ γ q K).coefficient (x, ξ) = 0 := by
    rw [localInnerRemHi1, Symbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Symbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hjk
    · rw [Symbol.coefficient_inclusion]; exact hL₀ _ _
    · simp
  have h2 : (localInnerRemHi2 η₁ η χ₀ γ q K).coefficient (x, ξ) = 0 := by
    rw [localInnerRemHi2, Symbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Symbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hjk
    · rw [Symbol.coefficient_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hijk
      · rw [Symbol.coefficient_inclusion]; exact hL₀ _ _
      · simp
    · simp
  simp [h1, h2]

private lemma exists_seminorm_localInnerRemHi_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (K_c : Compacts (CoordinateSpace n))
    {η₁ η η_ext : 𝓓(Ω, ℝ)} (hK_sub : (K_c : Set (CoordinateSpace n)) ⊆ interior {z | η_ext z = 1})
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (K : ℕ) (α : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
      CNBoundsOn hΩ γ q c₀ G Q →
      Symbol.seminorm K_c α []
        (-(localInnerRemHi1 η₁ η η_ext χ₀ γ q K + localInnerRemHi2 η₁ η χ₀ γ q K)) ≤ C := by
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let B := coeffBoundTable (n := n) c₀ G Q
  have hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
  have hbd1 : ∀ (k j : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        Symbol.seminorm K_c α []
          (L₀.comp ((divSchrodClassical (smoothExtConductivity γ η_ext)
            (smoothExtPotential q η_ext) (contDiff_smoothExtConductivity γ η_ext)
            (contDiff_smoothExtPotential q η_ext)).toSymbol.sharpTerm
              (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k)) ≤ C := fun k j ↦ by
    obtain ⟨t₀, C₀, hC₀0, hL⟩ :=
      exists_seminorm_comp_left_le (m₂ := 2 + (-2 - (j : ℝ)) - k) K_c L₀ α []
    choose t_p C_p hCp0 hCp using fun p : List (Fin n) × List (Fin n) ↦
      exists_seminorm_sharpTerm_divSchrod_le hΩ K_c hK_sub hc₀ hG hQ p.1 p.2 k (-2 - (j : ℝ))
    choose C_r hCr0 hCr using fun q_idx : List (Fin n) × List (Fin n) ↦
      exists_seminorm_sepParamSymbol_le K_c η χ₀ j q_idx.1 q_idx.2 B hB
    refine ⟨C₀ * ∑ p ∈ t₀, C_p p * ∑ q_idx ∈ t_p p, C_r q_idx,
      mul_nonneg hC₀0 (Finset.sum_nonneg fun p _ ↦
        mul_nonneg (hCp0 p) (Finset.sum_nonneg fun q_idx _ ↦ hCr0 q_idx)), fun {γ q} hCN ↦ ?_⟩
    refine (hL _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hC₀0)
    refine (hCp p hCN _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q_idx _ ↦ ?_)
      (hCp0 p))
    exact hCr q_idx (fun e ↦ e.evalSOC γ q) (satisfiesBoundTable_evalSOC hΩ hCN)
  have hbd2 : ∀ (k j i : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        Symbol.seminorm K_c α []
          (L₀.comp ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
            (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k)) ≤ C := fun k j i ↦ by
    obtain ⟨t₀, C₀, hC₀0, hL⟩ :=
      exists_seminorm_comp_left_le (m₂ := 2 - (i : ℝ) + (-2 - (j : ℝ)) - k) K_c L₀ α []
    choose t_a t_b C_st hCst0 hst using fun p : List (Fin n) × List (Fin n) ↦
      exists_seminorm_sharpTerm_le (n := n) k (2 - (i : ℝ)) (-2 - (j : ℝ)) K_c p.1 p.2
    choose C_a hCa0 hCa using fun (p : List (Fin n) × List (Fin n)) ↦
      exists_seminorm_pCutSymbol_le K_c η χ₀ i p.1 p.2 B hB
    choose C_b hCb0 hCb using fun (p : List (Fin n) × List (Fin n)) ↦
      exists_seminorm_sepParamSymbol_le K_c η χ₀ j p.1 p.2 B hB
    refine ⟨C₀ * ∑ p ∈ t₀, C_st p * (∑ p₁ ∈ t_a p, C_a p₁) * (∑ p₂ ∈ t_b p, C_b p₂),
      mul_nonneg hC₀0 (Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (hCst0 p)
        (Finset.sum_nonneg fun p₁ _ ↦ hCa0 p₁)) (Finset.sum_nonneg fun p₂ _ ↦ hCb0 p₂)),
      fun {γ q} hCN ↦ ?_⟩
    refine (hL _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hC₀0)
    refine (hst p _ _).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ _ ↦
      hCa p₁ (fun e ↦ e.evalSOC γ q) (satisfiesBoundTable_evalSOC hΩ hCN)) (hCst0 p))
      (Finset.sum_le_sum fun p₂ _ ↦
        hCb p₂ (fun e ↦ e.evalSOC γ q) (satisfiesBoundTable_evalSOC hΩ hCN))
      (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
      (mul_nonneg (hCst0 p) (Finset.sum_nonneg fun p₁ _ ↦ hCa0 p₁))
  choose C₁ hC₁0 hC₁ using hbd1
  choose C₂ hC₂0 hC₂ using hbd2
  let S₁ := ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (K + 1), C₁ k j
  let S₂ := ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (K + 1), ∑ i ∈ Finset.range 3, C₂ k j i
  refine ⟨S₁ + S₂, add_nonneg
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hC₁0 k j)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun i _ ↦ hC₂0 k j i), fun {γ q} hCN ↦ ?_⟩
  rw [map_neg_eq_map]
  refine (map_add_le_add (Symbol.seminorm K_c α []) _ _).trans (add_le_add ?_ ?_)
  · rw [localInnerRemHi1]
    refine (seminorm_finset_sum_le K_c α [] _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (seminorm_finset_sum_le K_c α [] _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs
    · exact (Symbol.seminorm_inclusion_le _ K_c α [] _).trans (hC₁ k j hCN)
    · simpa using hC₁0 k j
  · rw [localInnerRemHi2]
    refine (seminorm_finset_sum_le K_c α [] _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (seminorm_finset_sum_le K_c α [] _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs
    · refine (seminorm_finset_sum_le K_c α [] _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      split_ifs
      · exact (Symbol.seminorm_inclusion_le _ K_c α [] _).trans (hC₂ k j i hCN)
      · simpa using hC₂0 k j i
    · simpa using Finset.sum_nonneg fun i _ ↦ hC₂0 k j i

private lemma localInnerRem_agree_highFreq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {η₁ η η_ext : 𝓓(Ω, ℝ)}
    (hη₁_sub : tsupport (η₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (hη_ext_rng : ∀ x, η_ext x ∈ Set.Icc (0 : ℝ) 1)
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {γ : SmoothPosConductivity Ω}
    {q : SmoothNonnegPotential Ω} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hγ_lo : ∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ γ x) (K : ℕ)
    (x ξ : CoordinateSpace n) (hξ : 5 ≤ ‖ξ‖) :
    (Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁) -
        Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
          ((Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)).comp
            (localLeftSym η η_ext χ₀ γ q K))).coefficient (x, ξ) =
      (-(localInnerRemHi1 η₁ η η_ext χ₀ γ q K +
        localInnerRemHi2 η₁ η χ₀ γ q K)).coefficient (x, ξ) := by
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let L_sym := localLeftSym η η_ext χ₀ γ q K
  let P := divSchrodClassical (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
    (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
  by_cases hx : x ∈ tsupport (η₁ : CoordinateSpace n → ℝ)
  · have hx_η : x ∈ interior {z | η z = 1} := hη₁_sub hx
    have hx_tη : x ∈ tsupport (η : CoordinateSpace n → ℝ) :=
      subset_tsupport _ (by rw [Function.mem_support, interior_subset hx_η]; exact one_ne_zero)
    have hx_ext : x ∈ interior {z | η_ext z = 1} := hη_sub hx_tη
    have hξ4 : 4 < ‖ξ‖ := by linarith
    have hγ_ne : ∀ z, smoothExtConductivity γ η_ext z ≠ 0 := fun z ↦
      (lt_of_lt_of_le (lt_min one_pos hc₀)
        (smoothExtConductivity_lower γ η_ext hη_ext_rng hc₀ hγ_lo z)).ne'
    have hp : P.principal.IsElliptic :=
      isElliptic_principal_divSchrodClassical _ _ _ _ hγ_ne
    let S₁ : ℂ →L[ℂ] ℂ := ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (K + 1),
      if K + 1 ≤ j + k then
        (P.toSymbol.sharpTerm (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient
          (x, ξ)
      else 0
    let S₂ : ℂ →L[ℂ] ℂ := ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (K + 1),
      if j + k < K + 1 then
        ∑ i ∈ Finset.range 3, if K + 1 ≤ i + j + k then
          ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
            (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
        else 0
      else 0
    have hL_exp : L_sym.coefficient (x, ξ) = ∑ k ∈ Finset.range 3,
        ∑ j ∈ Finset.range (K + 1),
          (P.toSymbol.sharpTerm (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient
            (x, ξ) := by
      dsimp only [L_sym]
      rw [localLeftSym, Symbol.coefficient_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Symbol.coefficient_inclusion, sepParamPartialSum_eq_sum, coefficient_sharpTerm_sum_right']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Symbol.coefficient_sharpTerm, Symbol.coefficient_sharpTerm]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have heq : (Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg j))
          (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j)).coefficient =
          (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j).coefficient := by
        ext z; simp [Symbol.coefficient_inclusion]
      rw [heq]
    have hS_sub : L_sym.coefficient (x, ξ) - S₁ =
        ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (K + 1), if j + k < K + 1 then
          ∑ i ∈ Finset.range 3,
            ((pCutSymbol (fun e ↦ e.evalSOC γ q) η χ₀ i).sharpTerm
              (sepParamSymbol (fun e ↦ e.evalSOC γ q) η χ₀ j) k).coefficient (x, ξ)
          else 0 := by
      rw [hL_exp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j + k < K + 1
      · have hnot : ¬(K + 1 ≤ j + k) := by omega
        simp only [hjk, hnot, ↓reduceIte, sub_zero]
        exact sharpTerm_divSchrod_eq_sum_pCutSymbol j k hx_η hx_ext hξ4
      · have hle : K + 1 ≤ j + k := by omega
        simp [hjk, hle]
    have hcancel : L_sym.coefficient (x, ξ) - (S₁ + S₂) = ContinuousLinearMap.id ℂ ℂ := by
      rw [← sub_sub, hS_sub]
      exact sum_sharpTerm_cancellation_on hγ_ne hp K hx_η hx_ext hξ4
    have hcomp_sum : ∀ (s : Finset ℕ) (f : ℕ → ℂ →L[ℂ] ℂ),
        (L₀.coefficient (x, ξ)).comp (∑ i ∈ s, f i) =
          ∑ i ∈ s, (L₀.coefficient (x, ξ)).comp (f i) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [ha, ContinuousLinearMap.comp_add, ih]
    have hHi1 : (localInnerRemHi1 η₁ η η_ext χ₀ γ q K).coefficient (x, ξ) =
        (L₀.coefficient (x, ξ)).comp S₁ := by
      dsimp only [S₁]
      rw [localInnerRemHi1, Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjk
      · rw [Symbol.coefficient_inclusion, Symbol.coefficient_comp]
      · simp
    have hHi2 : (localInnerRemHi2 η₁ η χ₀ γ q K).coefficient (x, ξ) =
        (L₀.coefficient (x, ξ)).comp S₂ := by
      dsimp only [S₂]
      rw [localInnerRemHi2, Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjk
      · rw [Symbol.coefficient_sum, Finset.sum_apply, hcomp_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hijk
        · rw [Symbol.coefficient_inclusion, Symbol.coefficient_comp]
        · simp
      · simp
    have h_alg : L₀.coefficient (x, ξ) - (L₀.coefficient (x, ξ)).comp (L_sym.coefficient (x, ξ)) =
        -((L₀.coefficient (x, ξ)).comp (S₁ + S₂)) := by
      calc L₀.coefficient (x, ξ) - (L₀.coefficient (x, ξ)).comp (L_sym.coefficient (x, ξ))
          = (L₀.coefficient (x, ξ)).comp
              (ContinuousLinearMap.id ℂ ℂ - L_sym.coefficient (x, ξ)) := by
            rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
        _ = (L₀.coefficient (x, ξ)).comp (-(S₁ + S₂)) := by
            congr 1; rw [← hcancel]; abel
        _ = -((L₀.coefficient (x, ξ)).comp (S₁ + S₂)) := ContinuousLinearMap.comp_neg _ _
    rw [Symbol.coefficient_sub, Pi.sub_apply, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
      Symbol.coefficient_neg, Symbol.coefficient_add, Pi.neg_apply, Pi.add_apply, hHi1, hHi2,
      ← ContinuousLinearMap.comp_add]
    exact h_alg
  · have hη₁ : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hL₀ : L₀.coefficient (x, ξ) = 0 := by
      simp [L₀, Symbol.coefficient_ofSpatialSchwartz, hη₁]
    have hLin : (Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
        (L₀.comp L_sym)).coefficient (x, ξ) = 0 := by
      rw [Symbol.coefficient_inclusion, Symbol.coefficient_comp, hL₀, ContinuousLinearMap.zero_comp]
    rw [Symbol.coefficient_sub, Pi.sub_apply, hL₀, hLin, sub_zero,
      coefficient_localInnerRemHi_eq_zero_of_notMem η₁ η η_ext χ₀ γ q K hx ξ]

private lemma exists_innerRem_HN_bound {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {η₁ η η_ext : 𝓓(Ω, ℝ)}
    (hη₁_sub : tsupport (η₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (hη_ext_rng : ∀ x, η_ext x ∈ Set.Icc (0 : ℝ) 1)
    (χ₀ : FrequencyCutoff (CoordinateSpace n))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (M N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
        let L_in := Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
          (L₀.comp (localLeftSym η η_ext χ₀ γ q (M + N)))
        let hL₀ : L₀.HasCompactSpatialSupport :=
          Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
        let hLin : L_in.HasCompactSpatialSupport :=
          (hL₀.comp_right (localLeftSym η η_ext χ₀ γ q (M + N))).inclusion _
        ∃ R_in : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
          BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
              (L₀ - L_in).quantizeSobolev (hL₀.sub hLin) 0 =
            BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_in ∘L
              BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_in‖ ≤ C := by
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let K_η₁ : Compacts (CoordinateSpace n) :=
    ⟨tsupport (η₁ : CoordinateSpace n → ℝ), η₁.hasCompactSupport.isCompact⟩
  have hK_ext : (K_η₁ : Set (CoordinateSpace n)) ⊆ interior {z | η_ext z = 1} := fun x hx ↦
    hη_sub (subset_tsupport _ (by
      rw [Function.mem_support, interior_subset (hη₁_sub hx)]; exact one_ne_zero))
  obtain ⟨t, C_f, hCf0, hfac⟩ :=
    factor_HN_of_symbol_le_neg_nat (n := n) (d := -((M + N : ℕ) : ℝ)) M N
      (by push_cast; linarith) K_η₁
  choose C_hi hChi0 hChi using fun α : List (Fin n) ↦
    exists_seminorm_localInnerRemHi_le hΩ K_η₁ hK_ext χ₀ hc₀ hG hQ (M + N) (η₁ := η₁) (η := η) α
  have hL_in_bd : ∀ α : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        Symbol.seminorm K_η₁ α []
          (Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
            (L₀.comp (localLeftSym η η_ext χ₀ γ q (M + N)))) ≤ C := fun α ↦ by
    obtain ⟨t_a, C_a, hCa0, ha⟩ := exists_seminorm_comp_left_le (m₂ := 0) K_η₁ L₀ α []
    choose C_sa hCsa0 hCsa using fun p : List (Fin n) × List (Fin n) ↦
      exists_seminorm_localLeftSym_le hΩ K_η₁ hK_ext χ₀ hc₀ hG hQ (M + N) (η := η) p.1 p.2
    refine ⟨C_a * ∑ p ∈ t_a, C_sa p,
      mul_nonneg hCa0 (Finset.sum_nonneg fun p _ ↦ hCsa0 p), fun {γ q} hCN ↦ ?_⟩
    refine (Symbol.seminorm_inclusion_le _ K_η₁ α [] _).trans ?_
    exact (ha _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hCsa p hCN) hCa0)
  choose C_in hCin0 hCin using hL_in_bd
  let R_fac : ℝ := (1 + (5 : ℝ) ^ 2) ^ (((M + N : ℕ) : ℝ) / 2)
  have hR0 : 0 ≤ R_fac := by positivity
  let C_α : List (Fin n) → ℝ := fun α ↦
    ((Symbol.seminorm K_η₁ α [] L₀ + C_in α + C_hi α) * R_fac) + C_hi α
  have hCα0 : ∀ α, 0 ≤ C_α α := fun α ↦
    add_nonneg (mul_nonneg (add_nonneg (add_nonneg (apply_nonneg _ _) (hCin0 α)) (hChi0 α)) hR0)
      (hChi0 α)
  refine ⟨C_f * ∑ α ∈ t, C_α α,
    mul_nonneg hCf0 (Finset.sum_nonneg fun α _ ↦ hCα0 α), fun {γ q} hCN ↦ ?_⟩
  let L_sym := localLeftSym η η_ext χ₀ γ q (M + N)
  let L_in := Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (L₀.comp L_sym)
  let L_diff := L₀ - L_in
  let L_hi := -(localInnerRemHi1 η₁ η η_ext χ₀ γ q (M + N) +
    localInnerRemHi2 η₁ η χ₀ γ q (M + N))
  let L_low : Symbol n ℂ ℂ (-((M + N : ℕ) : ℝ)) :=
    Symbol.ofBoundedFrequencySupport (L_diff.coefficient - L_hi.coefficient)
      (L_diff.contDiff_coefficient.sub L_hi.contDiff_coefficient) 5
      (fun x ξ hξ ↦ sub_eq_zero.2
        (localInnerRem_agree_highFreq hη₁_sub hη_sub hη_ext_rng χ₀ hc₀
          (cnBoundsOn_iff.1 hCN).2.1 (M + N) x ξ hξ))
  let L_rem : Symbol n ℂ ℂ (-((M + N : ℕ) : ℝ)) := L_low + L_hi
  have hLrem_supp : ∀ x ∉ K_η₁, ∀ ξ, L_rem.coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
    have hη₁ : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hL₀_x : L₀.coefficient (x, ξ) = 0 := by
      simp [L₀, Symbol.coefficient_ofSpatialSchwartz, hη₁]
    have hLin_x : L_in.coefficient (x, ξ) = 0 := by
      simp [L_in, Symbol.coefficient_inclusion, Symbol.coefficient_comp, hL₀_x]
    have hLhi_x : L_hi.coefficient (x, ξ) = 0 :=
      coefficient_localInnerRemHi_eq_zero_of_notMem η₁ η η_ext χ₀ γ q (M + N) hx ξ
    simp [L_rem, L_low, L_diff, hL₀_x, hLin_x, hLhi_x]
  have hLrem_cs : L_rem.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨K_η₁, K_η₁.isCompact, hLrem_supp⟩
  have hL₀_cs : L₀.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
  have hLin_cs : L_in.HasCompactSpatialSupport := (hL₀_cs.comp_right L_sym).inclusion _
  have hcoeff_eq : L_diff.coefficient = L_rem.coefficient := by
    ext p
    simp [L_rem, L_low]
  obtain ⟨R_in, hRin_eq, hRin_bd⟩ := hfac L_rem hLrem_cs hLrem_supp
  refine ⟨R_in, ?_, ?_⟩
  · rw [inclusion_quantizeSobolev_eq_of_coeff_eq (by norm_num) (by linarith)
      (hL₀_cs.sub hLin_cs) hLrem_cs hcoeff_eq, hRin_eq]
  · refine hRin_bd.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_) hCf0)
    refine (map_add_le_add (Symbol.seminorm K_η₁ α []) L_low L_hi).trans
      (add_le_add ?_ (hChi α hCN))
    refine (seminorm_ofBoundedFrequencySupport_sub_le (M + N) K_η₁ α L_diff L_hi (by norm_num)
      (fun x ξ hξ ↦
        localInnerRem_agree_highFreq hη₁_sub hη_sub hη_ext_rng χ₀ hc₀
          (cnBoundsOn_iff.1 hCN).2.1 (M + N) x ξ hξ)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hR0
    have hdiff_bd : Symbol.seminorm K_η₁ α [] L_diff ≤
        Symbol.seminorm K_η₁ α [] L₀ + C_in α := by
      rw [show L_diff = L₀ + -L_in from sub_eq_add_neg _ _]
      refine (map_add_le_add (Symbol.seminorm K_η₁ α []) L₀ (-L_in)).trans ?_
      rw [map_neg_eq_map]
      dsimp only [L_in, L_sym]
      exact add_le_add le_rfl (hCin α hCN)
    exact add_le_add hdiff_bd (hChi α hCN)

private lemma exists_outerRem_HN_bound {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {η₁ η η_ext ψ₁ : 𝓓(Ω, ℝ)}
    (hψ₁_sub : tsupport (ψ₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η₁ z = 1})
    (hη₁_sub : tsupport (η₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (χ₀ : FrequencyCutoff (CoordinateSpace n))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (M N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
        let L_sym := localLeftSym η η_ext χ₀ γ q (M + N)
        let L_out : Symbol n ℂ ℂ 0 :=
          L_sym - Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (L₀.comp L_sym)
        let hL_sym : L_sym.HasCompactSpatialSupport :=
          Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport (η : CoordinateSpace n → ℝ),
            η.hasCompactSupport.isCompact,
            fun _ hx ξ ↦ coefficient_localLeftSym_eq_zero_of_notMem η η_ext χ₀ γ q (M + N) hx ξ⟩
        let hL₀ : L₀.HasCompactSpatialSupport :=
          Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
        let hL_out : L_out.HasCompactSpatialSupport :=
          hL_sym.sub ((hL₀.comp_right L_sym).inclusion _)
        ∃ R_out : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
          BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
              L_out.quantizeSobolev hL_out 0 ∘L
              BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
            BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_out ∘L
              BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_out‖ ≤ C := by
  let K_out : Compacts (CoordinateSpace n) :=
    ⟨tsupport (η : CoordinateSpace n → ℝ) \ interior {z | η₁ z = 1},
      η.hasCompactSupport.isCompact.diff isOpen_interior⟩
  let K_ψ₁ : Compacts (CoordinateSpace n) :=
    ⟨tsupport (ψ₁ : CoordinateSpace n → ℝ), ψ₁.hasCompactSupport.isCompact⟩
  have hdisj : Disjoint (K_out : Set (CoordinateSpace n)) (K_ψ₁ : Set (CoordinateSpace n)) := by
    rw [Set.disjoint_left]
    intro x hx_out hx_ψ₁
    exact hx_out.2 (hψ₁_sub hx_ψ₁)
  obtain ⟨δ, hδ, hdist⟩ :=
    exists_dist_le_of_isCompact_disjoint K_out.isCompact K_ψ₁.isCompact hdisj
  have hψ₁_zero : ∀ y ∉ K_ψ₁, testToSchwartzC ψ₁ y = 0 := fun y hy ↦ by
    simp [image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨t, C_disj, hCdisj0, hdisj_bd⟩ := exists_isSmoothingH0Op_disjoint_support_HN
    (m := (0 : ℝ)) le_rfl K_out K_ψ₁ hδ hdist (testToSchwartzC ψ₁) hψ₁_zero M N
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  have hKout_ext : (K_out : Set (CoordinateSpace n)) ⊆ interior {z | η_ext z = 1} :=
    fun x hx ↦ hη_sub hx.1
  choose C_sym hCsym0 hCsym using fun (α β : List (Fin n)) ↦
    exists_seminorm_localLeftSym_le hΩ K_out hKout_ext χ₀ hc₀ hG hQ (M + N) (η := η) α β
  have hLin_bd : ∀ p : List (Fin n) × List (Fin n), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω},
        CNBoundsOn hΩ γ q c₀ G Q →
        Symbol.seminorm K_out p.1 p.2
          (Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0)
            (L₀.comp (localLeftSym η η_ext χ₀ γ q (M + N)))) ≤ C := fun p ↦ by
    obtain ⟨t_a, C_a, hCa0, ha⟩ := exists_seminorm_comp_left_le (m₂ := 0) K_out L₀ p.1 p.2
    refine ⟨C_a * ∑ q_idx ∈ t_a, C_sym q_idx.1 q_idx.2,
      mul_nonneg hCa0 (Finset.sum_nonneg fun q_idx _ ↦ hCsym0 q_idx.1 q_idx.2), fun {γ q} hCN ↦ ?_⟩
    refine (Symbol.seminorm_inclusion_le _ K_out p.1 p.2 _).trans ?_
    exact (ha _).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q_idx _ ↦ hCsym q_idx.1 q_idx.2 hCN) hCa0)
  choose C_in hCin0 hCin using hLin_bd
  refine ⟨C_disj * ∑ p ∈ t, (C_sym p.1 p.2 + C_in p),
    mul_nonneg hCdisj0 (Finset.sum_nonneg fun p _ ↦ add_nonneg (hCsym0 p.1 p.2) (hCin0 p)),
    fun {γ q} hCN ↦ ?_⟩
  let L_sym := localLeftSym η η_ext χ₀ γ q (M + N)
  let L_in := Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (L₀.comp L_sym)
  let L_out : Symbol n ℂ ℂ 0 := L_sym - L_in
  have hL_sym : L_sym.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport (η : CoordinateSpace n → ℝ),
      η.hasCompactSupport.isCompact,
      fun _ hx ξ ↦ coefficient_localLeftSym_eq_zero_of_notMem η η_ext χ₀ γ q (M + N) hx ξ⟩
  have hL₀ : L₀.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
  have hL_out : L_out.HasCompactSpatialSupport := hL_sym.sub ((hL₀.comp_right L_sym).inclusion _)
  have hLout_supp : ∀ x ∉ K_out, ∀ ξ, L_out.coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
    by_cases hxη : x ∈ tsupport (η : CoordinateSpace n → ℝ)
    · have hx_int : x ∈ interior {z | η₁ z = 1} := by
        by_contra hnt
        exact hx ⟨hxη, hnt⟩
      have h1 : η₁ x = 1 := interior_subset hx_int
      have hL₀_1 : L₀.coefficient (x, ξ) = ContinuousLinearMap.id ℂ ℂ := by
        simp [L₀, Symbol.coefficient_ofSpatialSchwartz, h1]
      have hLin_eq : L_in.coefficient (x, ξ) = L_sym.coefficient (x, ξ) := by
        simp [L_in, Symbol.coefficient_inclusion, Symbol.coefficient_comp, hL₀_1]
      simp [L_out, hLin_eq]
    · have hη₁ : x ∉ tsupport (η₁ : CoordinateSpace n → ℝ) := fun hx₁ ↦
        hxη (subset_tsupport _ (by
          rw [Function.mem_support, interior_subset (hη₁_sub hx₁)]; exact one_ne_zero))
      have h0 : η₁ x = 0 := image_eq_zero_of_notMem_tsupport hη₁
      have hL₀_0 : L₀.coefficient (x, ξ) = 0 := by
        simp [L₀, Symbol.coefficient_ofSpatialSchwartz, h0]
      have hLin_0 : L_in.coefficient (x, ξ) = 0 := by
        simp [L_in, Symbol.coefficient_inclusion, Symbol.coefficient_comp, hL₀_0]
      have hLsym_0 : L_sym.coefficient (x, ξ) = 0 :=
        coefficient_localLeftSym_eq_zero_of_notMem η η_ext χ₀ γ q (M + N) hxη ξ
      simp [L_out, hLsym_0, hLin_0]
  obtain ⟨R_out, hRout_eq, hRout_bd⟩ := hdisj_bd L_out hL_out hLout_supp
  refine ⟨R_out, hRout_eq,
    hRout_bd.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
    hCdisj0)⟩
  rw [show L_out = L_sym + -L_in from sub_eq_add_neg _ _]
  refine (map_add_le_add (Symbol.seminorm K_out p.1 p.2) L_sym (-L_in)).trans ?_
  rw [map_neg_eq_map]
  exact add_le_add (hCsym p.1 p.2 hCN) (hCin p hCN)

private lemma divSchrod_psi_pde_op {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {ψ₁ η η_ext : 𝓓(Ω, ℝ)} (χ₀ : FrequencyCutoff (CoordinateSpace n))
    (γ : SmoothPosConductivity Ω) (q : SmoothNonnegPotential Ω) (K : ℕ)
    (T : L2Space Ω →L[ℝ] L2Space Ω)
    (hInv : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
      tsupport (u : CoordinateSpace n → ℂ) ⊆ tsupport (η : CoordinateSpace n → ℝ) →
      extendComplexOp Ω T
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
            (contDiff_smoothExtConductivity γ η_ext)
            (contDiff_smoothExtPotential q η_ext) u hu)) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)
    (hL_sym : (localLeftSym η η_ext χ₀ γ q K).HasCompactSpatialSupport)
    (hb_part : (sepParamPartialSum (fun e ↦ e.evalSOC γ q) η χ₀ (K + 1)).HasCompactSpatialSupport) :
    extendComplexOp Ω T ∘L
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
          (localLeftSym η η_ext χ₀ γ q K).quantizeSobolev hL_sym 0) ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        (sepParamPartialSum (fun e ↦ e.evalSOC γ q) η χ₀ (K + 1)).quantizeSobolev hb_part 0) ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) := by
  let L_sym := localLeftSym η η_ext χ₀ γ q K
  let b_part := sepParamPartialSum (fun e ↦ e.evalSOC γ q) η χ₀ (K + 1)
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply,
    smulLeftCLM_toBesselPotentialSpaceCLM' 0 (testToSchwartzC ψ₁) v]
  let w := SchwartzMap.smulLeftCLM ℂ (testToSchwartzC ψ₁ : CoordinateSpace n → ℂ) v
  have hw_cs : HasCompactSupport (w : CoordinateSpace n → ℂ) :=
    HasCompactSupport.intro ψ₁.hasCompactSupport.isCompact fun x hx ↦ by
      simp [w, SchwartzMap.smulLeftCLM_apply_apply (testToSchwartzC ψ₁).hasTemperateGrowth,
        image_eq_zero_of_notMem_tsupport hx]
  let u := quantizeSchwartz b_part hb_part w
  have hu_cs : HasCompactSupport (u : CoordinateSpace n → ℂ) :=
    hasCompactSupport_quantizeSchwartz b_part hb_part w
  have hu_tsupp : tsupport (u : CoordinateSpace n → ℂ) ⊆ tsupport (η : CoordinateSpace n → ℝ) :=
    tsupport_quantizeSchwartz_subset (isClosed_tsupport _) b_part hb_part
      (fun x hx ξ ↦ coefficient_sepParamPartialSum_eq_zero_of_notMem _ η χ₀ (K + 1) hx ξ)
      hw_cs
  have hRHS : (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        b_part.quantizeSobolev hb_part 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 u :=
    inclusion_quantizeSobolev_toBesselPotentialSpaceCLM_zero _ b_part hb_part w u
      (quantizeSchwartz_apply b_part hb_part w)
  have hLHS_schwartz : ∀ x,
      divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
        (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
        u hu_cs x =
      quantizeSchwartzValue L_sym.coefficient w x := fun x ↦ by
    rw [divSchrodApplySchwartz_quantizeSchwartzValue_eq _ _ b_part hb_part w x,
      quantizeSchwartzValue_def, quantizeSchwartzValue_def]
    congr 2; funext ζ; congr 2
    simp [L_sym, b_part, localLeftSym, Symbol.coefficient_sum, Symbol.coefficient_inclusion]
  have hLHS : (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
        L_sym.quantizeSobolev hL_sym 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2
        (divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
          (contDiff_smoothExtConductivity γ η_ext) (contDiff_smoothExtPotential q η_ext)
          u hu_cs) :=
    inclusion_quantizeSobolev_toBesselPotentialSpaceCLM_zero _ L_sym hL_sym w _ hLHS_schwartz
  change extendComplexOp Ω T ((BesselPotentialSpace.inclusion _ ∘L L_sym.quantizeSobolev hL_sym 0)
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w)) =
    (BesselPotentialSpace.inclusion _ ∘L b_part.quantizeSobolev hb_part 0)
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w)
  rw [hLHS, hRHS]
  exact hInv u hu_cs hu_tsupp

private lemma divSchrod_psi_alg_factor {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T_op M_ψ op_b op_bp op_br op_Ls op_Li op_Lo : E →L[ℂ] E)
    (I_N : F →L[ℂ] E) (I_M : E →L[ℂ] G) (R_in R_out R_rem₀ : G →L[ℂ] F) (M_ψ_neg : G →L[ℂ] G)
    (hPDE : T_op ∘L op_Ls ∘L M_ψ = op_bp ∘L M_ψ)
    (hb_split : op_b = op_bp + op_br)
    (h_sym_split : op_Ls = op_Li + op_Lo)
    (h_in : M_ψ - op_Li ∘L M_ψ = (I_N ∘L (R_in ∘L M_ψ_neg)) ∘L I_M)
    (h_out : op_Lo ∘L M_ψ = (I_N ∘L R_out) ∘L I_M)
    (h_rem : op_br ∘L M_ψ = (I_N ∘L (R_rem₀ ∘L M_ψ_neg)) ∘L I_M) :
    T_op ∘L M_ψ - op_b ∘L M_ψ =
      (T_op ∘L I_N ∘L (R_in ∘L M_ψ_neg - R_out) - I_N ∘L (R_rem₀ ∘L M_ψ_neg)) ∘L I_M := by
  have h1 : T_op ∘L M_ψ - op_b ∘L M_ψ =
      T_op ∘L ((M_ψ - op_Li ∘L M_ψ) - op_Lo ∘L M_ψ) - op_br ∘L M_ψ := by
    rw [hb_split, ContinuousLinearMap.add_comp, ← sub_sub, ← hPDE, h_sym_split,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ← sub_sub (T_op ∘L _),
      ← ContinuousLinearMap.comp_sub T_op, ← ContinuousLinearMap.comp_sub T_op]
  rw [h1, h_in, h_out, h_rem]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_assoc]

private lemma divSchrod_psi_factorization_HN {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {ψ₁ η₁ η η_ext : 𝓓(Ω, ℝ)}
    (hψ₁_int : tsupport (ψ₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η₁ z = 1})
    (hη₁_int : tsupport (η₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (hη_ext_rng : ∀ x, η_ext x ∈ Set.Icc (0 : ℝ) 1)
    (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (M N : ℕ) :
    let B := coeffBoundTable (n := n) c₀ G Q
    let hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
    ∃ C_S C_rem : ℝ, 0 ≤ C_S ∧ 0 ≤ C_rem ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
        (hCN : CNBoundsOn hΩ γ q c₀ G Q) (T : L2Space Ω →L[ℝ] L2Space Ω),
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
          tsupport (u : CoordinateSpace n → ℂ) ⊆ tsupport (η : CoordinateSpace n → ℝ) →
          extendComplexOp Ω T
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2
              (divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
                (contDiff_smoothExtConductivity γ η_ext)
                (contDiff_smoothExtPotential q η_ext) u hu)) =
            SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) →
        let b := borelSepParamSymbol η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN)
        let hb := hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB
          (satisfiesBoundTable_evalSOC hΩ hCN)
        ∃ (S_MN R_rem : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ]
            H^{(N : ℝ)}(CoordinateSpace n, ℂ)),
          extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
            (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
              b.quantizeSobolev hb 0) ∘L
              BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
            (extendComplexOp Ω T ∘L BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L S_MN -
              BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_rem) ∘L
              BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖S_MN‖ ≤ C_S ∧ ‖R_rem‖ ≤ C_rem := by
  intro B hB
  obtain ⟨C_in, hCin0, hInner⟩ :=
    exists_innerRem_HN_bound hΩ hη₁_int hη_sub hη_ext_rng χ₀ hc₀ hG hQ M N
  obtain ⟨C_out, hCout0, hOuter⟩ :=
    exists_outerRem_HN_bound hΩ hψ₁_int hη₁_int hη_sub χ₀ hc₀ hG hQ M N
  let K_η : Compacts (CoordinateSpace n) :=
    ⟨tsupport (η : CoordinateSpace n → ℝ), η.hasCompactSupport.isCompact⟩
  obtain ⟨t_rem, C_rem0, hCrem00, hfac_rem⟩ :=
    factor_HN_of_symbol_le_neg_nat (n := n) (d := -2 - ((M + N + 1 : ℕ) : ℝ)) M N
      (by push_cast; linarith) K_η
  choose C_rem_α hCrem_α0 hCrem_α using fun α : List (Fin n) ↦
    exists_seminorm_borelSepParamRemainder_le η χ₀ χ_b B hB (M + N + 1) K_η α []
  let M_ψ_neg : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.smulLeftCLM (-(M : ℝ)) (testToSchwartzC ψ₁)
  let C_S : ℝ := C_in * ‖M_ψ_neg‖ + C_out
  let C_rem : ℝ := (C_rem0 * ∑ α ∈ t_rem, C_rem_α α) * ‖M_ψ_neg‖
  refine ⟨C_S, C_rem, add_nonneg (mul_nonneg hCin0 (norm_nonneg _)) hCout0,
    mul_nonneg (mul_nonneg hCrem00 (Finset.sum_nonneg fun α _ ↦ hCrem_α0 α)) (norm_nonneg _),
    fun {γ q} hCN T hInv ↦ ?_⟩
  dsimp only
  let b := borelSepParamSymbol η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN)
  let hb := hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB
    (satisfiesBoundTable_evalSOC hΩ hCN)
  let L₀ := Symbol.ofSpatialSchwartz ℂ (testToSchwartzC η₁)
  let hL₀ : L₀.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ (hasCompactSupport_testToSchwartzC η₁)
  let L_sym := localLeftSym η η_ext χ₀ γ q (M + N)
  let hL_sym : L_sym.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport (η : CoordinateSpace n → ℝ),
      η.hasCompactSupport.isCompact,
      fun _ hx ξ ↦ coefficient_localLeftSym_eq_zero_of_notMem η η_ext χ₀ γ q (M + N) hx ξ⟩
  let L_in := Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (L₀.comp L_sym)
  let hLin : L_in.HasCompactSpatialSupport := (hL₀.comp_right L_sym).inclusion _
  let L_out : Symbol n ℂ ℂ 0 := L_sym - L_in
  let hL_out : L_out.HasCompactSpatialSupport := hL_sym.sub hLin
  let b_part := sepParamPartialSum (fun e ↦ e.evalSOC γ q) η χ₀ (M + N + 1)
  let hb_part : b_part.HasCompactSpatialSupport :=
    hasCompactSpatialSupport_sepParamPartialSum _ η χ₀ (M + N + 1)
  let b_rem :=
    borelSepParamRemainder η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN) (M + N + 1)
  have hb_rem_supp : ∀ x ∉ K_η, ∀ ξ, b_rem.coefficient (x, ξ) = 0 := fun x hx ξ ↦
    coefficient_borelSepParamRemainder_eq_zero_of_notMem η χ₀ χ_b B hB _ (M + N + 1) hx ξ
  have hb_rem : b_rem.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨K_η, K_η.isCompact, hb_rem_supp⟩
  have hPDE_op := divSchrod_psi_pde_op (ψ₁ := ψ₁) (η := η) (η_ext := η_ext) χ₀ γ q (M + N) T
    hInv hL_sym hb_part
  have hM_η₁_ψ₁ :
      BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η₁) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) :=
    smulLeftCLM_comp_smulLeftCLM_test η₁ ψ₁ fun y ↦ by
      by_cases hy : y ∈ tsupport (ψ₁ : CoordinateSpace n → ℝ)
      · rw [interior_subset (hψ₁_int hy), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hOp_L₀ :
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
          L₀.quantizeSobolev hL₀ 0 =
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η₁) :=
    Symbol.quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM
      (V := ℂ) (hasCompactSupport_testToSchwartzC η₁) 0
  have hb_split :
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.quantizeSobolev hb 0 =
        BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b_part.quantizeSobolev hb_part 0 +
        BesselPotentialSpace.inclusion (by push_cast; linarith :
            (0 : ℝ) ≤ 0 - (-2 - ((M + N + 1 : ℕ) : ℝ))) ∘L
          b_rem.quantizeSobolev hb_rem 0 := by
    have hbeq : b = b_part +
        Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg (M + N + 1))) b_rem :=
      borelSepParamSymbol_eq_add_remainder η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN)
        (M + N + 1)
    have hq_eq : b.quantizeSobolev hb 0 =
        b_part.quantizeSobolev hb_part 0 +
          (Symbol.inclusion (sub_le_self (-2 : ℝ) (Nat.cast_nonneg (M + N + 1)))
            b_rem).quantizeSobolev (hb_rem.inclusion _) 0 := by
      have hcongr : ∀ {a₁ a₂ : Symbol n ℂ ℂ (-2)} (h : a₁ = a₂)
          (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport),
          a₁.quantizeSobolev ha₁ 0 = a₂.quantizeSobolev ha₂ 0 := fun h _ _ ↦ by subst h; rfl
      rw [hcongr hbeq hb (hb_part.add (hb_rem.inclusion _)),
        Symbol.quantizeSobolev_add hb_part (hb_rem.inclusion _)
          (hb_part.add (hb_rem.inclusion _)) 0]
    rw [hq_eq, ContinuousLinearMap.comp_add]
    congr 1
    ext u : 1
    simp only [ContinuousLinearMap.comp_apply]
    rw [Symbol.quantizeSobolev_inclusion_algebra, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.inclusion_inclusion]
  obtain ⟨R_in, hRin_eq, hRin_bd⟩ := hInner hCN
  obtain ⟨R_out, hRout_eq, hRout_bd⟩ := hOuter hCN
  obtain ⟨R_rem₀, hRrem_eq, hRrem_bd⟩ := hfac_rem b_rem hb_rem hb_rem_supp
  refine ⟨R_in ∘L M_ψ_neg - R_out, R_rem₀ ∘L M_ψ_neg, ?_, ?_, ?_⟩
  · have h_in_diff :
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_in.quantizeSobolev hLin 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
          (BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L (R_in ∘L M_ψ_neg)) ∘L
            BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) := by
      have h_in0 : BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_in.quantizeSobolev hLin 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            (L₀ - L_in).quantizeSobolev (hL₀.sub hLin) 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) := by
        rw [Symbol.quantizeSobolev_sub hL₀ hLin (hL₀.sub hLin) 0,
          ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
          ContinuousLinearMap.comp_assoc (BesselPotentialSpace.inclusion _), hOp_L₀, hM_η₁_ψ₁]
      rw [h_in0, hRin_eq, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        ← smulLeftCLM_comp_inclusion_twoSided (by linarith : -(M : ℝ) ≤ 0),
        ← ContinuousLinearMap.comp_assoc R_in, ← ContinuousLinearMap.comp_assoc]
    have h_sym_split :
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_sym.quantizeSobolev hL_sym 0) =
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_in.quantizeSobolev hLin 0) +
          (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
            L_out.quantizeSobolev hL_out 0) := by
      have hsub : L_sym = L_in + L_out := by dsimp only [L_out]; abel
      have hq : L_sym.quantizeSobolev hL_sym 0 =
          L_in.quantizeSobolev hLin 0 + L_out.quantizeSobolev hL_out 0 := by
        have hcongr : ∀ {a₁ a₂ : Symbol n ℂ ℂ 0} (h : a₁ = a₂)
            (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport),
            a₁.quantizeSobolev ha₁ 0 = a₂.quantizeSobolev ha₂ 0 := fun h _ _ ↦ by subst h; rfl
        rw [hcongr hsub hL_sym (hLin.add hL_out),
          Symbol.quantizeSobolev_add hLin hL_out (hLin.add hL_out) 0]
      rw [hq, ContinuousLinearMap.comp_add]
    have h_out_diff :
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
          L_out.quantizeSobolev hL_out 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
        (BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_out) ∘L
          BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) := by
      rw [ContinuousLinearMap.comp_assoc, hRout_eq, ← ContinuousLinearMap.comp_assoc]
    have h_rem_part :
        (BesselPotentialSpace.inclusion (by push_cast; linarith :
              (0 : ℝ) ≤ 0 - (-2 - ((M + N + 1 : ℕ) : ℝ))) ∘L
            b_rem.quantizeSobolev hb_rem 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
          (BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L (R_rem₀ ∘L M_ψ_neg)) ∘L
            BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) := by
      rw [hRrem_eq, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        ← smulLeftCLM_comp_inclusion_twoSided (by linarith : -(M : ℝ) ≤ 0),
        ← ContinuousLinearMap.comp_assoc R_rem₀, ← ContinuousLinearMap.comp_assoc]
    exact divSchrod_psi_alg_factor (extendComplexOp Ω T)
      (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁))
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        b.quantizeSobolev hb 0)
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        b_part.quantizeSobolev hb_part 0)
      (BesselPotentialSpace.inclusion (by push_cast; linarith :
          (0 : ℝ) ≤ 0 - (-2 - ((M + N + 1 : ℕ) : ℝ))) ∘L
        b_rem.quantizeSobolev hb_rem 0)
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
        L_sym.quantizeSobolev hL_sym 0)
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
        L_in.quantizeSobolev hLin 0)
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (0 : ℝ)) ∘L
        L_out.quantizeSobolev hL_out 0)
      (BesselPotentialSpace.inclusion (Nat.cast_nonneg N))
      (BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0))
      R_in R_out R_rem₀ M_ψ_neg hPDE_op hb_split h_sym_split h_in_diff h_out_diff h_rem_part
  · refine (norm_sub_le _ _).trans (add_le_add ?_ hRout_bd)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hRin_bd (norm_nonneg _))
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact hRrem_bd.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun α _ ↦ hCrem_α α (satisfiesBoundTable_evalSOC hΩ hCN)) hCrem00)

private lemma norm_inner_inclusion_quantize_le {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (χ : 𝓓(Ω, ℝ)) (M N : ℕ) (b : Symbol n ℂ ℂ (-2)) (hb : b.HasCompactSpatialSupport)
    (S_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ))
    {C_S C_b : ℝ} (hCb0 : 0 ≤ C_b) (hSMN : ‖S_MN‖ ≤ C_S)
    (hqb : ‖b.quantizeSobolev hb (-(N : ℝ))‖ ≤ C_b) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    let M_χ_neg := BesselPotentialSpace.smulLeftCLM (F := ℂ) (-(N : ℝ)) (testToSchwartzC χ)
    ‖inner ℂ (BesselPotentialSpace.inclusion (Nat.cast_nonneg N)
        (S_MN (SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u)))
      ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        b.quantizeSobolev hb 0)
          (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ)
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)))‖ ≤
      (C_b * ‖M_χ_neg‖ * C_S) * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ := by
  intro M_χ_neg
  have hinc_chi : BesselPotentialSpace.inclusion (by linarith : -(N : ℝ) ≤ 0)
      (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)) =
      M_χ_neg (SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v) := by
    have h := DFunLike.congr_fun
      (smulLeftCLM_comp_inclusion_twoSided (by linarith : -(N : ℝ) ≤ 0) (testToSchwartzC χ))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)
    simpa only [M_χ_neg, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] using h.symm
  rw [norm_inner_symm]
  refine (norm_inner_inclusion_le_norm_inclusion N _ _).trans ?_
  have hinc_b : BesselPotentialSpace.inclusion (by linarith : -(N : ℝ) ≤ 0)
      ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
        b.quantizeSobolev hb 0)
          (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ)
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v))) =
      BesselPotentialSpace.inclusion (by linarith : -(N : ℝ) ≤ -(N : ℝ) - (-2 : ℝ))
        (b.quantizeSobolev hb (-(N : ℝ))
          (M_χ_neg (SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v))) := by
    have hcomm := DFunLike.congr_fun
      (Symbol.inclusion_comp_quantizeSobolev hb (by linarith : -(N : ℝ) ≤ 0))
      (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v))
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.inclusion_inclusion,
      ← hinc_chi, ← hcomm, BesselPotentialSpace.inclusion_inclusion]
  rw [hinc_b]
  have hleft : ‖BesselPotentialSpace.inclusion (by linarith : -(N : ℝ) ≤ -(N : ℝ) - (-2 : ℝ))
      (b.quantizeSobolev hb (-(N : ℝ))
        (M_χ_neg (SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v)))‖ ≤
      C_b * ‖M_χ_neg‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ := by
    refine (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans ?_
    calc ‖b.quantizeSobolev hb (-(N : ℝ)) _‖
        ≤ ‖b.quantizeSobolev hb (-(N : ℝ))‖ * ‖M_χ_neg _‖ := (b.quantizeSobolev hb _).le_opNorm _
      _ ≤ C_b * (‖M_χ_neg‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖) :=
          mul_le_mul hqb (M_χ_neg.le_opNorm _) (norm_nonneg _) hCb0
      _ = C_b * ‖M_χ_neg‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ := by ring
  have hright : ‖S_MN (SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u)‖ ≤
      C_S * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ :=
    (S_MN.le_opNorm _).trans (mul_le_mul_of_nonneg_right hSMN (norm_nonneg _))
  calc _ ≤ (C_b * ‖M_χ_neg‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖) *
          (C_S * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖) :=
        mul_le_mul hleft hright (norm_nonneg _)
          (mul_nonneg (mul_nonneg hCb0 (norm_nonneg _)) (norm_nonneg _))
    _ = (C_b * ‖M_χ_neg‖ * C_S) * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ := by ring

private lemma inner_twoSided_split_eq_abs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M_χ T_op Q_b M_ψ : E →L[ℂ] E) (S_u R_u R_v u₀ v₀ : E)
    (hM_χ : ∀ x y, inner ℂ (M_χ x) y = inner ℂ x (M_χ y))
    (hT : ∀ x y, inner ℂ (T_op x) y = inner ℂ x (T_op y))
    (hPsi : (T_op ∘L M_ψ - Q_b ∘L M_ψ) u₀ = T_op S_u - R_u)
    (hChi : (T_op ∘L M_χ - Q_b ∘L M_χ) v₀ = R_v) :
    inner ℂ ((M_χ ∘L (T_op ∘L M_ψ - Q_b ∘L M_ψ)) u₀) v₀ =
      inner ℂ S_u (Q_b (M_χ v₀)) + inner ℂ S_u R_v - inner ℂ R_u (M_χ v₀) := by
  have hv : T_op (M_χ v₀) = Q_b (M_χ v₀) + R_v := by
    have h0 : T_op (M_χ v₀) - Q_b (M_χ v₀) = R_v := by simpa using hChi
    simpa [add_comm] using eq_add_of_sub_eq h0
  rw [ContinuousLinearMap.comp_apply, hM_χ, hPsi, inner_sub_left, hT, hv, inner_add_right]

private lemma exists_factor_HN_of_twoSided_split {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (χ ψ₁ : 𝓓(Ω, ℝ)) (M N : ℕ)
    (T : L2Space Ω →L[ℝ] L2Space Ω)
    (hT_symm : ∀ a b : L2Space Ω, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ)
    (b : Symbol n ℂ ℂ (-2)) (hb : b.HasCompactSpatialSupport)
    (S_MN R_rem : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ))
    (R_χN : H^{(-(N : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hPsi_fac :
      extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.quantizeSobolev hb 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) =
        (extendComplexOp Ω T ∘L BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L S_MN -
          BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_rem) ∘L
          BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0))
    (hRχN_eq :
      extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) -
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.quantizeSobolev hb 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) =
        R_χN ∘L BesselPotentialSpace.inclusion (by linarith : -(N : ℝ) ≤ 0))
    {C_S C_rem C_b C₁' C₂' : ℝ}
    (hCS0 : 0 ≤ C_S) (hCrem0 : 0 ≤ C_rem) (hCb0 : 0 ≤ C_b)
    (hC₁'0 : 0 ≤ C₁') (hC₂'0 : 0 ≤ C₂')
    (hSMN : ‖S_MN‖ ≤ C_S) (hRrem : ‖R_rem‖ ≤ C_rem)
    (hqb : ‖b.quantizeSobolev hb (-(N : ℝ))‖ ≤ C_b)
    (hRχN : ‖R_χN‖ ≤ ‖T‖ * C₁' + C₂') :
    let M_χ_neg := BesselPotentialSpace.smulLeftCLM (F := ℂ) (-(N : ℝ)) (testToSchwartzC χ)
    ∃ R_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
      BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L
          (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
            (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
              b.quantizeSobolev hb 0) ∘L
              BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁)) =
        BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_MN ∘L
          BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
      ‖R_MN‖ ≤
        ‖T‖ * (C_S * C₁') + (C_b * ‖M_χ_neg‖ * C_S + C_S * C₂' + ‖M_χ_neg‖ * C_rem) := by
  intro M_χ_neg
  let C_tot : ℝ := ‖T‖ * (C_S * C₁') + (C_b * ‖M_χ_neg‖ * C_S + C_S * C₂' + ‖M_χ_neg‖ * C_rem)
  have hCtot0 : 0 ≤ C_tot :=
    add_nonneg (mul_nonneg (norm_nonneg T) (mul_nonneg hCS0 hC₁'0))
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hCb0 (norm_nonneg _)) hCS0)
        (mul_nonneg hCS0 hC₂'0)) (mul_nonneg (norm_nonneg _) hCrem0))
  refine exists_factor_HN_of_inner_bound M N hCtot0 _ fun u v ↦ ?_
  have hinc_chi : BesselPotentialSpace.inclusion (by linarith : -(N : ℝ) ≤ 0)
      (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)) =
      M_χ_neg (SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v) := by
    have h := DFunLike.congr_fun
      (smulLeftCLM_comp_inclusion_twoSided (by linarith : -(N : ℝ) ≤ 0) (testToSchwartzC χ))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)
    simpa only [M_χ_neg, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] using h.symm
  have hPsi_u :
      (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.quantizeSobolev hb 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
      extendComplexOp Ω T (BesselPotentialSpace.inclusion (Nat.cast_nonneg N)
          (S_MN (SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u))) -
        BesselPotentialSpace.inclusion (Nat.cast_nonneg N)
          (R_rem (SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u)) := by
    have h0 := congrArg
      (fun f : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) ↦
        f (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)) hPsi_fac
    change _ = extendComplexOp Ω T (BesselPotentialSpace.inclusion _ (S_MN
        (BesselPotentialSpace.inclusion _ _))) -
      BesselPotentialSpace.inclusion _ (R_rem (BesselPotentialSpace.inclusion _ _)) at h0
    rwa [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at h0
  have hChi_v :
      (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) -
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
          b.quantizeSobolev hb 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) =
      R_χN (SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v) := by
    have h0 := congrArg
      (fun f : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) ↦
        f (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)) hRχN_eq
    change _ = R_χN (BesselPotentialSpace.inclusion _ _) at h0
    rwa [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at h0
  rw [inner_twoSided_split_eq_abs _ _ _ _ _ _ _ _ _
    (inner_smulLeftCLM_testToSchwartzC_symm χ) (inner_extendComplexOp_symm Ω hT_symm) hPsi_u hChi_v]
  have h1a := norm_inner_inclusion_quantize_le χ M N b hb S_MN hCb0 hSMN hqb u v
  have h1b : ‖inner ℂ (BesselPotentialSpace.inclusion (Nat.cast_nonneg N)
        (S_MN (SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u)))
      (R_χN (SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v))‖ ≤
      (‖T‖ * (C_S * C₁') + C_S * C₂') *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have hleft : ‖BesselPotentialSpace.inclusion (Nat.cast_nonneg N)
        (S_MN (SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u))‖ ≤
        C_S * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ :=
      (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans
        ((S_MN.le_opNorm _).trans (mul_le_mul_of_nonneg_right hSMN (norm_nonneg _)))
    have hright : ‖R_χN (SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v)‖ ≤
        (‖T‖ * C₁' + C₂') * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ :=
      (R_χN.le_opNorm _).trans (mul_le_mul_of_nonneg_right hRχN (norm_nonneg _))
    calc _ ≤ (C_S * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖) *
            ((‖T‖ * C₁' + C₂') * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖) :=
          mul_le_mul hleft hright (norm_nonneg _) (mul_nonneg hCS0 (norm_nonneg _))
      _ = _ := by ring
  have h2 : ‖inner ℂ (BesselPotentialSpace.inclusion (Nat.cast_nonneg N)
        (R_rem (SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u)))
      (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v))‖ ≤
      (‖M_χ_neg‖ * C_rem) *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ := by
    rw [norm_inner_symm]
    refine (norm_inner_inclusion_le_norm_inclusion N _ _).trans ?_
    rw [hinc_chi]
    have hright : ‖R_rem (SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u)‖ ≤
        C_rem * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ :=
      (R_rem.le_opNorm _).trans (mul_le_mul_of_nonneg_right hRrem (norm_nonneg _))
    calc _ ≤ (‖M_χ_neg‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖) *
            (C_rem * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖) :=
          mul_le_mul (M_χ_neg.le_opNorm _) hright (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have hsum : (C_b * ‖M_χ_neg‖ * C_S) * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ +
      (‖T‖ * (C_S * C₁') + C_S * C₂') * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ +
      (‖M_χ_neg‖ * C_rem) * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ =
      C_tot * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 v‖ := by
    dsimp only [C_tot]; ring
  linarith

/-- Deterministic uniform $H^{-M} \to H^N$ two-sided remainder factorization and norm bound for
`borelSepParamSymbol` applied to any symmetric bounded operator `T : L²(Ω) →L[ℝ] L²(Ω)` satisfying
the interior left-inverse PDE identity for `-∇·(γ_ext ∇) + q_ext`. -/
theorem exists_uniform_divSchrod_twoSided_remainder_bound {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {χ ψ₁ η η_ext : 𝓓(Ω, ℝ)}
    (hχ_sub : tsupport (χ : CoordinateSpace n → ℝ) ⊆ interior {z | ψ₁ z = 1})
    (hψ₁_sub : tsupport (ψ₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1})
    (hη_sub : tsupport (η : CoordinateSpace n → ℝ) ⊆ interior {z | η_ext z = 1})
    (hη_ext_rng : ∀ x, η_ext x ∈ Set.Icc (0 : ℝ) 1)
    (χ₀ χ_b : FrequencyCutoff (CoordinateSpace n))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {G Q : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N) (hQ : ∀ N, 0 ≤ Q N)
    (M N : ℕ) :
    let B := coeffBoundTable (n := n) c₀ G Q
    let hB := coeffBoundTable_nonneg (n := n) hc₀ hG hQ
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {γ : SmoothPosConductivity Ω} {q : SmoothNonnegPotential Ω}
        (hCN : CNBoundsOn hΩ γ q c₀ G Q) (T : L2Space Ω →L[ℝ] L2Space Ω),
        (∀ a b : L2Space Ω, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ) →
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)),
          tsupport (u : CoordinateSpace n → ℂ) ⊆ tsupport (η : CoordinateSpace n → ℝ) →
          extendComplexOp Ω T
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2
              (divSchrodApplySchwartz (smoothExtConductivity γ η_ext) (smoothExtPotential q η_ext)
                (contDiff_smoothExtConductivity γ η_ext)
                (contDiff_smoothExtPotential q η_ext) u hu)) =
            SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) →
        let b := borelSepParamSymbol η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN)
        let hb := hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB
          (satisfiesBoundTable_evalSOC hΩ hCN)
        ∃ R_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L
              (extendComplexOp Ω T ∘L BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁) -
                (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - (-2 : ℝ)) ∘L
                  b.quantizeSobolev hb 0) ∘L
                  BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ₁)) =
            BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_MN ∘L
              BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_MN‖ ≤ ‖T‖ * C₁ + C₂ := by
  intro B hB
  have hχ_η : tsupport (χ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1} := fun x hx ↦
    hψ₁_sub (subset_tsupport _ (by
      rw [Function.mem_support, interior_subset (hχ_sub hx)]; exact one_ne_zero))
  let U : Set (CoordinateSpace n) := interior {z | η z = 1} ∩ (Ω : Set (CoordinateSpace n))
  have hU_open : IsOpen U := isOpen_interior.inter Ω.isOpen
  have hψ₁_U : tsupport (ψ₁ : CoordinateSpace n → ℝ) ⊆ U :=
    Set.subset_inter hψ₁_sub ψ₁.tsupport_subset
  obtain ⟨η₁₀, hη₁_sm, _, hη₁_one, hη₁_supp, hη₁_tsupp⟩ :=
    ψ₁.hasCompactSupport.isCompact.exists_contDiff_cutoff_eventuallyEq_one hU_open hψ₁_U
  let η₁ : 𝓓(Ω, ℝ) := ⟨η₁₀, hη₁_sm, hη₁_supp, hη₁_tsupp.trans Set.inter_subset_right⟩
  have hψ₁_int : tsupport (ψ₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η₁ z = 1} :=
    fun x hx ↦ mem_interior_iff_mem_nhds.2 (hη₁_one x hx)
  have hη₁_int : tsupport (η₁ : CoordinateSpace n → ℝ) ⊆ interior {z | η z = 1} :=
    hη₁_tsupp.trans Set.inter_subset_left
  obtain ⟨C_S, C_rem, hCS0, hCrem0, hPsi⟩ :=
    divSchrod_psi_factorization_HN hΩ hψ₁_int hη₁_int hη_sub hη_ext_rng χ₀ χ_b hc₀ hG hQ M N
  obtain ⟨C₁', C₂', hC₁'0, hC₂'0, hχ_unif⟩ :=
    exists_uniform_divSchrod_leftInverse_remainder_bound hΩ hη_sub hη_ext_rng hχ_η χ₀ χ_b hc₀ hG
      hQ N
  let K_η : Compacts (CoordinateSpace n) :=
    ⟨tsupport (η : CoordinateSpace n → ℝ), η.hasCompactSupport.isCompact⟩
  obtain ⟨t_b, C_b0, hCb00, hqb_bd⟩ :=
    Symbol.exists_norm_quantizeSobolev_le_sum_seminorm (V := ℂ) (W := ℂ) (m := (-2 : ℝ)) K_η
      (-(N : ℝ))
  choose C_b_α hCb_α0 hCb_α using fun α : List (Fin n) ↦
    exists_seminorm_borelSepParamRemainder_le η χ₀ χ_b B hB 0 K_η α []
  let M_χ_neg := BesselPotentialSpace.smulLeftCLM (F := ℂ) (-(N : ℝ)) (testToSchwartzC χ)
  let C_b : ℝ := C_b0 * ∑ α ∈ t_b, C_b_α α
  have hCb0 : 0 ≤ C_b := mul_nonneg hCb00 (Finset.sum_nonneg fun α _ ↦ hCb_α0 α)
  let C₁ : ℝ := C_S * C₁'
  let C₂ : ℝ := C_b * ‖M_χ_neg‖ * C_S + C_S * C₂' + ‖M_χ_neg‖ * C_rem
  refine ⟨C₁, C₂, mul_nonneg hCS0 hC₁'0,
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hCb0 (norm_nonneg _)) hCS0)
      (mul_nonneg hCS0 hC₂'0)) (mul_nonneg (norm_nonneg _) hCrem0),
    fun {γ q} hCN T hT_symm hInv ↦ ?_⟩
  dsimp only
  let b := borelSepParamSymbol η χ₀ χ_b B hB (satisfiesBoundTable_evalSOC hΩ hCN)
  let hb := hasCompactSpatialSupport_borelSepParamSymbol η χ₀ χ_b B hB
    (satisfiesBoundTable_evalSOC hΩ hCN)
  obtain ⟨S_MN, R_rem, hPsi_fac, hSMN_bd, hRrem_bd⟩ := hPsi hCN T hInv
  obtain ⟨R_χN, hRχN_eq, hRχN_bd⟩ := hχ_unif hCN T hInv
  have hqb_norm : ‖b.quantizeSobolev hb (-(N : ℝ))‖ ≤ C_b := by
    have hb_supp : ∀ x ∉ K_η, ∀ ξ, b.coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
      dsimp only [b]
      rw [borelSepParamSymbol_eq_inclusion_remainder_zero, Symbol.coefficient_inclusion]
      exact coefficient_borelSepParamRemainder_eq_zero_of_notMem η χ₀ χ_b B hB _ 0 hx ξ
    refine (hqb_bd b hb hb_supp).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_)
      hCb00)
    dsimp only [b]
    rw [borelSepParamSymbol_eq_inclusion_remainder_zero]
    exact (Symbol.seminorm_inclusion_le _ K_η α [] _).trans
      (hCb_α α (satisfiesBoundTable_evalSOC hΩ hCN))
  exact exists_factor_HN_of_twoSided_split χ ψ₁ M N T hT_symm b hb S_MN R_rem R_χN
    hPsi_fac hRχN_eq hCS0 hCrem0 hCb0 hC₁'0 hC₂'0 hSMN_bd hRrem_bd hqb_norm hRχN_bd

end UniformTwoSidedBound

end Papers.arxiv_2605_20004
