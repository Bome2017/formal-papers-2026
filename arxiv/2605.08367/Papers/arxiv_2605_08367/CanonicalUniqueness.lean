module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Maksimović, Velichka Milousheva,
   "Canonical parameters on marginally trapped surfaces in the Minkowski 4-space",
   arXiv:2605.08367 (v1), https://arxiv.org/abs/2605.08367. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08367.CanonicalParameters
public import Papers.arxiv_2605_08367.PrincipalExistence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Chart-Free Existence and Uniqueness of Canonical Principal Parameters

This module completes the formalization of Section 3 (lines 318–436) of Miroslav Maksimović and
Velichka Milousheva, *"Canonical parameters on marginally trapped surfaces in the Minkowski
4-space"* (`arXiv:2605.08367v1`), under standard Lean axioms on top of
`Papers.arxiv_2605_08367.CanonicalParameters` and
`Papers.arxiv_2605_08367.PrincipalExistence`:

1. Chart-free Theorem 3.2 (`exists_canonicalPrincipalParam_of_isGeneralTypeOn`): every
marginally trapped surface of general type
   locally admits canonical principal parameters via a smooth `OpenPartialHomeomorph` from an open
   convex rectangle onto an open neighborhood of the basepoint.
2. Coordinate-swap invariance (`swapSurface`, `isPrincipalParamOn_swap`, `isGeneralTypeOn_swap`,
   `canonAlpha_swap`, `canonBeta_swap`, `canonPhi_swap`, `canonPsi_swap`,
   `isCanonicalPrincipalParamOn_swap`), tracking the constant shift $\exp(c_1 - c_2)$.
3. Principal-direction dichotomy (`principal_reparam_dichotomy`): any smooth local diffeomorphism
   between principal parametrizations on a preconnected open set is either diagonal
   ($\bar{u} = \bar{u}(u), \bar{v} = \bar{v}(v)$) or anti-diagonal
   ($\bar{u} = \bar{u}(v), \bar{v} = \bar{v}(u)$).
4. Lemma 3.2 (`lemma_canonical_uniqueness`, `lemma_canonical_uniqueness_symm`,
   `lemma_canonical_uniqueness_eq_const`): exact two-branch affine uniqueness of canonical
   principal parameters with explicit constant-shift factors, sharp unit-slope corollaries when
   $c_1 = c_2$ (or matching swapped constants), and a verified flat marginally trapped product
   surface counterexample (`exists_canonical_swap_counterexample`) showing that for any
   $c_1 \neq c_2$, the literal fixed-$(c_1, c_2)$ swapped branch has slope
   $e^{c_1 - c_2} \neq 1$.

## Main declarations

- `Papers.arxiv_2605_08367.exists_canonicalPrincipalParam_of_isGeneralTypeOn`
- `Papers.arxiv_2605_08367.swapSurface`, `Papers.arxiv_2605_08367.isPrincipalParamOn_swap`,
  `Papers.arxiv_2605_08367.isGeneralTypeOn_swap`, `Papers.arxiv_2605_08367.canonPhi_swap`,
  `Papers.arxiv_2605_08367.canonPsi_swap`,
  `Papers.arxiv_2605_08367.isCanonicalPrincipalParamOn_swap`
- `Papers.arxiv_2605_08367.principal_reparam_dichotomy`
- `Papers.arxiv_2605_08367.lemma_canonical_uniqueness`,
  `Papers.arxiv_2605_08367.lemma_canonical_uniqueness_symm`,
  `Papers.arxiv_2605_08367.lemma_canonical_uniqueness_eq_const`,
  `Papers.arxiv_2605_08367.exists_canonical_swap_counterexample`

## Source correspondence

- `canpmts.tex`, Section 3 (lines 318–436):
  - Theorem 3.2 `\label{eq:ExistenceCanonicalParameters}` (lines 318–320):
    `exists_canonicalPrincipalParam_of_isGeneralTypeOn`
  - Principal-direction dichotomy (lines 418–421): `principal_reparam_dichotomy`
  - Lemma 3.2 (lines 406–436): `lemma_canonical_uniqueness`, `lemma_canonical_uniqueness_symm`,
    `lemma_canonical_uniqueness_eq_const`, `exists_canonical_swap_counterexample`

## Formalization Notes

In Section 3, Lemma 3.2 (lines 406–436), the swapped-parameter branch with a fixed ordered pair
of integration constants $(c_1, c_2)$ yields scaling factors $e^{c_1 - c_2}$ and $e^{c_2 - c_1}$
rather than $1$ whenever $c_1 \neq c_2$ (witnessed by `exists_canonical_swap_counterexample`); the
sharp unit-slope affine relations hold when $c_1 = c_2$ (or when the constants are swapped
matching the coordinates), proved in `lemma_canonical_uniqueness_eq_const`.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2605_08367

section ChartFreeExistence

private def separatedOpenPartialHomeomorph {f fInv g gInv : ℝ → ℝ} {I J Ibar Jbar : Set ℝ}
    (hf : IsSmoothDiffeoOn1D f fInv I Ibar) (hg : IsSmoothDiffeoOn1D g gInv J Jbar) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  let hf' := isSmoothDiffeoOn1D_iff.mp hf
  let hg' := isSmoothDiffeoOn1D_iff.mp hg
  { toFun := fun q ↦ (fInv q.1, gInv q.2)
    invFun := fun p ↦ (f p.1, g p.2)
    source := Ibar ×ˢ Jbar
    target := I ×ˢ J
    map_source' := fun _ hq ↦ ⟨hf'.2.2.2.2.2.1 hq.1, hg'.2.2.2.2.2.1 hq.2⟩
    map_target' := fun _ hp ↦ ⟨hf'.2.2.2.2.1 hp.1, hg'.2.2.2.2.1 hp.2⟩
    left_inv' := fun q hq ↦ Prod.ext (hf'.2.2.2.2.2.2.2 q.1 hq.1) (hg'.2.2.2.2.2.2.2 q.2 hq.2)
    right_inv' := fun p hp ↦ Prod.ext (hf'.2.2.2.2.2.2.1 p.1 hp.1) (hg'.2.2.2.2.2.2.1 p.2 hp.2)
    open_source := hf'.2.1.prod hg'.2.1
    open_target := hf'.1.prod hg'.1
    continuousOn_toFun :=
      (hf'.2.2.2.1.continuousOn.comp continuousOn_fst fun _ (h : _ ∈ Ibar ×ˢ Jbar) ↦ h.1).prodMk
        (hg'.2.2.2.1.continuousOn.comp continuousOn_snd fun _ (h : _ ∈ Ibar ×ˢ Jbar) ↦ h.2)
    continuousOn_invFun :=
      (hf'.2.2.1.continuousOn.comp continuousOn_fst fun _ (h : _ ∈ I ×ˢ J) ↦ h.1).prodMk
        (hg'.2.2.1.continuousOn.comp continuousOn_snd fun _ (h : _ ∈ I ×ˢ J) ↦ h.2) }

/-- Chart-free Theorem 3.2: every marginally trapped
surface of general type locally admits canonical principal parameters via a smooth
`OpenPartialHomeomorph` from an open convex rectangle `Ibar ×ˢ Jbar` onto an open neighborhood of
`p₀` inside `D`. -/
theorem exists_canonicalPrincipalParam_of_isGeneralTypeOn
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsGeneralTypeOn z D) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D) (c₁ c₂ : ℝ) :
    ∃ (Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (Ibar Jbar : Set ℝ) (q₀ : ℝ × ℝ),
      IsOpen Ibar ∧ Convex ℝ Ibar ∧ IsOpen Jbar ∧ Convex ℝ Jbar ∧
      Ψ.source = Ibar ×ˢ Jbar ∧ q₀ ∈ Ψ.source ∧ p₀ ∈ Ψ.target ∧ Ψ.target ⊆ D ∧
      Ψ q₀ = p₀ ∧ ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
      IsCanonicalPrincipalParamOn (z ∘ Ψ) Ψ.source q₀ c₁ c₂ := by
  obtain ⟨Φ, hp₀_tgt, hΦ_sub, hΦ_cd, hΦs_cd, hΦ_prin, hΦ_gen⟩ :=
    exists_local_principalParam_of_isGeneralTypeOn hz hp₀
  set r₀ := Φ.symm p₀
  have hr₀ : r₀ ∈ Φ.source := Φ.map_target hp₀_tgt
  have hΦr₀ : Φ r₀ = p₀ := Φ.right_inv hp₀_tgt
  obtain ⟨I, J, Ibar, Jbar, U, Uinv, V, Vinv, _, _, _, _, hr₀_IJ, hIJ_sub,
    hIbar_open, hIbar_conv, hJbar_open, hJbar_conv, hr₀_bar, hU, hV, _, _, hU0, hV0, hcan⟩ :=
    exists_canonicalPrincipalParam_of_isPrincipalParamOn hΦ_prin hΦ_gen hr₀ c₁ c₂
  have hU' := isSmoothDiffeoOn1D_iff.mp hU; have hV' := isSmoothDiffeoOn1D_iff.mp hV
  let Θ := separatedOpenPartialHomeomorph hU hV
  let Ψ := Θ.trans Φ
  have hΨ_src : Ψ.source = Ibar ×ˢ Jbar := by
    ext q; simp only [Ψ, Θ, OpenPartialHomeomorph.trans_source, separatedOpenPartialHomeomorph,
      Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hIJ_sub ⟨hU'.2.2.2.2.2.1 h.1, hV'.2.2.2.2.2.1 h.2⟩⟩⟩
  have hΘr₀ : Θ r₀ = r₀ := Prod.ext
    (calc Uinv r₀.1 = Uinv (U r₀.1) := by rw [hU0]
      _ = r₀.1 := hU'.2.2.2.2.2.2.1 r₀.1 hr₀_IJ.1)
    (calc Vinv r₀.2 = Vinv (V r₀.2) := by rw [hV0]
      _ = r₀.2 := hV'.2.2.2.2.2.2.1 r₀.2 hr₀_IJ.2)
  have hΘ_cd : ContDiffOn ℝ ∞ Θ (Ibar ×ˢ Jbar) :=
    (hU'.2.2.2.1.comp contDiffOn_fst fun _ (h : _ ∈ Ibar ×ˢ Jbar) ↦ h.1).prodMk
      (hV'.2.2.2.1.comp contDiffOn_snd fun _ (h : _ ∈ Ibar ×ˢ Jbar) ↦ h.2)
  have hΘs_cd : ContDiffOn ℝ ∞ Θ.symm (I ×ˢ J) :=
    (hU'.2.2.1.comp contDiffOn_fst fun _ (h : _ ∈ I ×ˢ J) ↦ h.1).prodMk
      (hV'.2.2.1.comp contDiffOn_snd fun _ (h : _ ∈ I ×ˢ J) ↦ h.2)
  refine ⟨Ψ, Ibar, Jbar, r₀, hIbar_open, hIbar_conv, hJbar_open, hJbar_conv, hΨ_src,
    hΨ_src.symm ▸ hr₀_bar, ⟨hp₀_tgt, hr₀_IJ⟩, fun _ hp ↦ hΦ_sub hp.1,
    by change Φ (Θ r₀) = p₀; rw [hΘr₀, hΦr₀],
    by rw [hΨ_src]; exact hΦ_cd.comp hΘ_cd fun _ hq ↦
      hIJ_sub ⟨hU'.2.2.2.2.2.1 hq.1, hV'.2.2.2.2.2.1 hq.2⟩,
    hΘs_cd.comp (hΦs_cd.mono fun _ hp ↦ hp.1) fun _ hp ↦ hp.2, hΨ_src.symm ▸ hcan⟩

end ChartFreeExistence

section CoordinateSwap

/-- Coordinate-swapped surface parametrization `(u, v) ↦ z (v, u)`. -/
def swapSurface (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : Minkowski31 := z (p.2, p.1)

/-- Definitional unfolding of `swapSurface`. -/
theorem swapSurface_def (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    swapSurface z p = z (p.2, p.1) := by rfl

private lemma contDiff_prodSwap : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
  contDiff_snd.prodMk contDiff_fst

private def swapOpenPartialHomeomorph (D : Set (ℝ × ℝ)) (hD : IsOpen D) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun := Prod.swap
  invFun := Prod.swap
  source := Prod.swap ⁻¹' D
  target := D
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ _ := Prod.swap_swap _
  right_inv' _ _ := Prod.swap_swap _
  open_source := hD.preimage continuous_swap
  open_target := hD
  continuousOn_toFun := continuous_swap.continuousOn
  continuousOn_invFun := continuous_swap.continuousOn

private lemma partialU_swapSurface (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    partialU (swapSurface z) p = partialV z (p.2, p.1) := by rfl

private lemma partialV_swapSurface (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    partialV (swapSurface z) p = partialU z (p.2, p.1) := by rfl

private lemma firstFund_swap (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) :
    firstFundE (swapSurface z) p = firstFundG z (p.2, p.1) ∧
    firstFundF (swapSurface z) p = firstFundF z (p.2, p.1) ∧
    firstFundG (swapSurface z) p = firstFundE z (p.2, p.1) ∧
    firstFundDisc (swapSurface z) p = firstFundDisc z (p.2, p.1) := by
  have hE : firstFundE (swapSurface z) p = firstFundG z (p.2, p.1) := by
    rw [firstFundE_def, firstFundG_def, partialU_swapSurface]
  have hG : firstFundG (swapSurface z) p = firstFundE z (p.2, p.1) := by
    rw [firstFundG_def, firstFundE_def, partialV_swapSurface]
  have hF : firstFundF (swapSurface z) p = firstFundF z (p.2, p.1) := by
    rw [firstFundF_def, firstFundF_def, partialU_swapSurface, partialV_swapSurface,
      minkowski31Inner_comm]
  exact ⟨hE, hF, hG, by rw [firstFundDisc_def, firstFundDisc_def, hE, hF, hG]; ring⟩

private lemma normalProj_swap (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (w : Minkowski31) :
    normalProj (swapSurface z) p w = normalProj z (p.2, p.1) w := by
  have hFF := firstFund_swap z p
  rw [normalProj_apply, normalProj_apply, tangentProj_apply, tangentProj_apply,
    hFF.1, hFF.2.1, hFF.2.2.1, hFF.2.2.2, partialU_swapSurface, partialV_swapSurface,
    add_comm (_ • partialV z (p.2, p.1))]
  congr 2 <;> congr 1 <;> ring

/-- Coordinate swapping preserves `IsPrincipalParamOn` on `Prod.swap ⁻¹' D`. -/
theorem isPrincipalParamOn_swap {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) :
    IsPrincipalParamOn (swapSurface z) (Prod.swap ⁻¹' D) := by
  have hS := hz.isSpacelikeSurfaceOn
  let Φ := swapOpenPartialHomeomorph D hS.isOpen
  have hΦ_cd : ContDiffOn ℝ ∞ Φ Φ.source := contDiff_prodSwap.contDiffOn
  have hΦs_cd : ContDiffOn ℝ ∞ Φ.symm Φ.target := contDiff_prodSwap.contDiffOn
  have hmt : IsMarginallyTrappedOn (swapSurface z) (Prod.swap ⁻¹' D) :=
    hz.isMarginallyTrappedOn.comp_openPartialHomeomorph hΦ_cd hΦs_cd Set.Subset.rfl
  refine ⟨hmt, fun p hp ↦ ?_⟩
  have hp' : (p.2, p.1) ∈ D := hp
  have hH : meanCurvatureVec (swapSurface z) p = meanCurvatureVec z (p.2, p.1) :=
    meanCurvatureVec_comp_openPartialHomeomorph hS hΦ_cd hΦs_cd Set.Subset.rfl hp
  have hFF := firstFund_swap z p
  have h11 : secondFundForm (swapSurface z) p (1, 0) (1, 0) =
      secondFundForm z (p.2, p.1) (0, 1) (0, 1) := by
    simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul]
    exact normalProj_swap z p (partialV (partialV z) (p.2, p.1))
  have h22 : secondFundForm (swapSurface z) p (0, 1) (0, 1) =
      secondFundForm z (p.2, p.1) (1, 0) (1, 0) := by
    simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul]
    exact normalProj_swap z p (partialU (partialU z) (p.2, p.1))
  have h12 : secondFundForm (swapSurface z) p (1, 0) (0, 1) =
      secondFundForm z (p.2, p.1) (1, 0) (0, 1) := by
    simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul]
    change normalProj (swapSurface z) p (partialV (partialU z) (p.2, p.1)) =
      normalProj z (p.2, p.1) (partialU (partialV z) (p.2, p.1))
    rw [normalProj_swap z p, ← partialU_partialV_eq_partialV_partialU hS.contDiffOn hS.isOpen hp']
  refine ⟨hFF.2.1.trans (hz.2 _ hp').1, ?_, ?_, ?_⟩
  · rw [h11, hH]; exact (hz.2 _ hp').2.2.1
  · rw [h22, hH]; exact (hz.2 _ hp').2.1
  · rw [h12, hH]; exact (hz.2 _ hp').2.2.2

/-- Coordinate swapping preserves `IsGeneralTypeOn` on `Prod.swap ⁻¹' D`. -/
theorem isGeneralTypeOn_swap {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hgen : IsGeneralTypeOn z D) :
    IsGeneralTypeOn (swapSurface z) (Prod.swap ⁻¹' D) := by
  let Φ := swapOpenPartialHomeomorph D hgen.1.1.isOpen
  exact hgen.comp_openPartialHomeomorph (Φ := Φ) contDiff_prodSwap.contDiffOn
    contDiff_prodSwap.contDiffOn Set.Subset.rfl

/-- Under coordinate swapping, `canonAlpha (swapSurface z) p = canonBeta z (p.2, p.1)`. -/
theorem canonAlpha_swap {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {p : ℝ × ℝ} (hp : p ∈ Prod.swap ⁻¹' D) :
    canonAlpha (swapSurface z) p = canonBeta z (p.2, p.1) := by
  have hz' := isPrincipalParamOn_swap hz
  have hgen' := isGeneralTypeOn_swap hgen
  have hp' : (p.2, p.1) ∈ D := hp
  rw [canonAlpha_def, ← hz'.partialV_log_sqrt_firstFundE_eq hgen' hp,
    canonBeta_def, ← hz.partialU_log_sqrt_firstFundG_eq hgen hp']
  have hE : (fun q ↦ Real.log (Real.sqrt (firstFundE (swapSurface z) q))) =
      fun q ↦ Real.log (Real.sqrt (firstFundG z (q.2, q.1))) :=
    funext fun q ↦ by rw [(firstFund_swap z q).1]
  rw [hE]; rfl

/-- Under coordinate swapping, `canonBeta (swapSurface z) p = canonAlpha z (p.2, p.1)`. -/
theorem canonBeta_swap {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {p : ℝ × ℝ} (hp : p ∈ Prod.swap ⁻¹' D) :
    canonBeta (swapSurface z) p = canonAlpha z (p.2, p.1) := by
  have hz' := isPrincipalParamOn_swap hz
  have hgen' := isGeneralTypeOn_swap hgen
  have hp' : (p.2, p.1) ∈ D := hp
  rw [canonBeta_def, ← hz'.partialU_log_sqrt_firstFundG_eq hgen' hp,
    canonAlpha_def, ← hz.partialV_log_sqrt_firstFundE_eq hgen hp']
  have hG : (fun q ↦ Real.log (Real.sqrt (firstFundG (swapSurface z) q))) =
      fun q ↦ Real.log (Real.sqrt (firstFundE z (q.2, q.1))) :=
    funext fun q ↦ by rw [(firstFund_swap z q).2.2.1]
  rw [hG]; rfl

/-- Exact scaling-constant shift identity for `canonPhi`. -/
theorem canonPhi_const_shift (z : ℝ × ℝ → Minkowski31) (p₀ : ℝ × ℝ) (c₁ c₁' : ℝ) (p : ℝ × ℝ) :
    canonPhi z p₀ c₁' p = canonPhi z p₀ c₁ p * Real.exp (c₁' - c₁) := by
  rw [canonPhi_def, canonPhi_def, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Exact scaling-constant shift identity for `canonPsi`. -/
theorem canonPsi_const_shift (z : ℝ × ℝ → Minkowski31) (p₀ : ℝ × ℝ) (c₂ c₂' : ℝ) (p : ℝ × ℝ) :
    canonPsi z p₀ c₂' p = canonPsi z p₀ c₂ p * Real.exp (c₂' - c₂) := by
  rw [canonPsi_def, canonPsi_def, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Coordinate-swap identity for `canonPhi`, relating `canonPhi (swapSurface z)` to `canonPsi z`
with the constant shift factor `Real.exp (c₁ - c₂)`. -/
theorem canonPhi_swap {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {I J : Set ℝ} (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {q : ℝ × ℝ} (hq : q ∈ J ×ˢ I) (c₁ c₂ : ℝ) :
    canonPhi (swapSurface z) (p₀.2, p₀.1) c₁ q =
      canonPsi z p₀ c₂ (q.2, q.1) * Real.exp (c₁ - c₂) := by
  rw [← canonPsi_const_shift z p₀ c₂ c₁ (q.2, q.1), canonPhi_def, canonPsi_def,
    (firstFund_swap z q).1]
  dsimp only
  have hα : ∫ t in p₀.1..q.2, canonAlpha (swapSurface z) (q.1, t) =
      ∫ t in p₀.1..q.2, canonBeta z (t, q.1) :=
    intervalIntegral.integral_congr fun t ht ↦
      canonAlpha_swap hz hgen (hsub ⟨hI_conv.ordConnected.uIcc_subset hp₀.1 hq.2 ht, hq.1⟩)
  have hβ : ∫ s in p₀.2..q.1, canonBeta (swapSurface z) (s, p₀.1) =
      ∫ s in p₀.2..q.1, canonAlpha z (p₀.1, s) :=
    intervalIntegral.integral_congr fun s hs ↦
      canonBeta_swap hz hgen (hsub ⟨hp₀.1, hJ_conv.ordConnected.uIcc_subset hp₀.2 hq.1 hs⟩)
  rw [hα, hβ]

/-- Coordinate-swap identity for `canonPsi`, relating `canonPsi (swapSurface z)` to `canonPhi z`
with the constant shift factor `Real.exp (c₂ - c₁)`. -/
theorem canonPsi_swap {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hgen : IsGeneralTypeOn z D)
    {I J : Set ℝ} (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J) (hsub : I ×ˢ J ⊆ D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {q : ℝ × ℝ} (hq : q ∈ J ×ˢ I) (c₁ c₂ : ℝ) :
    canonPsi (swapSurface z) (p₀.2, p₀.1) c₂ q =
      canonPhi z p₀ c₁ (q.2, q.1) * Real.exp (c₂ - c₁) := by
  rw [← canonPhi_const_shift z p₀ c₁ c₂ (q.2, q.1), canonPsi_def, canonPhi_def,
    (firstFund_swap z q).2.2.1]
  dsimp only
  have hβ : ∫ s in p₀.2..q.1, canonBeta (swapSurface z) (s, q.2) =
      ∫ s in p₀.2..q.1, canonAlpha z (q.2, s) :=
    intervalIntegral.integral_congr fun s hs ↦
      canonBeta_swap hz hgen (hsub ⟨hq.2, hJ_conv.ordConnected.uIcc_subset hp₀.2 hq.1 hs⟩)
  have hα : ∫ t in p₀.1..q.2, canonAlpha (swapSurface z) (p₀.2, t) =
      ∫ t in p₀.1..q.2, canonBeta z (t, p₀.2) :=
    intervalIntegral.integral_congr fun t ht ↦
      canonAlpha_swap hz hgen (hsub ⟨hI_conv.ordConnected.uIcc_subset hp₀.1 hq.2 ht, hp₀.2⟩)
  rw [hβ, hα]

/-- Swapping coordinates of a canonical principal parametrization on a convex rectangle `I ×ˢ J`
yields a canonical principal parametrization on `J ×ˢ I` with swapped basepoint `(p₀.2, p₀.1)`
and swapped constants `(c₂, c₁)`. -/
theorem isCanonicalPrincipalParamOn_swap {z : ℝ × ℝ → Minkowski31}
    {I J : Set ℝ} (hI_conv : Convex ℝ I) (hJ_conv : Convex ℝ J)
    {p₀ : ℝ × ℝ} {c₁ c₂ : ℝ} (hcan : IsCanonicalPrincipalParamOn z (I ×ˢ J) p₀ c₁ c₂) :
    IsCanonicalPrincipalParamOn (swapSurface z) (J ×ˢ I) (p₀.2, p₀.1) c₂ c₁ := by
  obtain ⟨hprin, hgen, hp₀, hval⟩ := isCanonicalPrincipalParamOn_iff.mp hcan
  have hpre : Prod.swap ⁻¹' (I ×ˢ J) = J ×ˢ I := by ext q; simp [and_comm]
  rw [isCanonicalPrincipalParamOn_iff]
  refine ⟨hpre ▸ isPrincipalParamOn_swap hprin, hpre ▸ isGeneralTypeOn_swap hgen,
    ⟨hp₀.2, hp₀.1⟩, fun q hq ↦ ⟨?_, ?_⟩⟩
  · rw [canonPhi_swap hprin hgen hI_conv hJ_conv Set.Subset.rfl hp₀ hq c₂ c₂,
      sub_self, Real.exp_zero, mul_one, (hval _ ⟨hq.2, hq.1⟩).2]
  · rw [canonPsi_swap hprin hgen hI_conv hJ_conv Set.Subset.rfl hp₀ hq c₁ c₁,
      sub_self, Real.exp_zero, mul_one, (hval _ ⟨hq.2, hq.1⟩).1]

end CoordinateSwap

section PrincipalDichotomy

private lemma hasFDerivAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D)
    {p : ℝ × ℝ} (hp : p ∈ D) : HasFDerivAt f (fderiv ℝ f p) p :=
  ((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt

private lemma jacobianDet_ne_zero {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    (partialU Φ q).1 * (partialV Φ q).2 - (partialU Φ q).2 * (partialV Φ q).1 ≠ 0 := by
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  have hΦs_at := hasFDerivAt_of_contDiffOn hΦs Φ.open_target (Φ.map_source hq)
  have hid : Φ.symm ∘ Φ =ᶠ[𝓝 q] id := by
    filter_upwards [Φ.open_source.mem_nhds hq] with x hx using Φ.left_inv hx
  have hML : (fderiv ℝ Φ.symm (Φ q)).comp (fderiv ℝ Φ q) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ((hΦs_at.comp q hΦ_at).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id q)
  have hinj : ∀ w : ℝ × ℝ, fderiv ℝ Φ q w = 0 → w = 0 := fun w hw ↦ by
    simpa [ContinuousLinearMap.comp_apply, hw] using
      (congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L w) hML).symm
  have hL : ∀ w : ℝ × ℝ, fderiv ℝ Φ q w =
      (w.1 * (partialU Φ q).1 + w.2 * (partialV Φ q).1,
       w.1 * (partialU Φ q).2 + w.2 * (partialV Φ q).2) := fun w ↦ by
    rw [hasFDerivAt_apply_eq_partialU_add_partialV hΦ_at]; ext <;> simp
  intro hdet
  have h1 : ((partialV Φ q).2, -(partialU Φ q).2) = (0, 0) :=
    hinj _ (by rw [hL]; ext <;> dsimp <;> linarith)
  have hu2 : (partialU Φ q).2 = 0 := neg_eq_zero.mp (congr_arg Prod.snd h1)
  have hv2 : (partialV Φ q).2 = 0 := congr_arg Prod.fst h1
  have h2 : ((partialV Φ q).1, -(partialU Φ q).1) = (0, 0) :=
    hinj _ (by rw [hL, hu2, hv2]; ext <;> dsimp <;> ring)
  have hu1 : (partialU Φ q).1 = 0 := neg_eq_zero.mp (congr_arg Prod.snd h2)
  have hv1 : (partialV Φ q).1 = 0 := congr_arg Prod.fst h2
  exact one_ne_zero <| congr_arg Prod.fst <|
    hinj (1, 0) (by rw [hL, hu1, hu2, hv1, hv2]; ext <;> simp)

private lemma partial_coord_eq {Φ : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)}
    (hΦ : ContDiffOn ℝ ∞ Φ D) (hD : IsOpen D) {q : ℝ × ℝ} (hq : q ∈ D) :
    partialU (fun p ↦ (Φ p).1) q = (partialU Φ q).1 ∧
    partialU (fun p ↦ (Φ p).2) q = (partialU Φ q).2 ∧
    partialV (fun p ↦ (Φ p).1) q = (partialV Φ q).1 ∧
    partialV (fun p ↦ (Φ p).2) q = (partialV Φ q).2 := by
  have hdU := hasDerivAt_partialU_of_contDiffOn hΦ hD hq
  have hdV := hasDerivAt_partialV_of_contDiffOn hΦ hD hq
  exact ⟨HasDerivAt.partialU_eq
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hdU),
    HasDerivAt.partialU_eq ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hdU),
    HasDerivAt.partialV_eq ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hdV),
    HasDerivAt.partialV_eq ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hdV)⟩

private lemma partialU_comp_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    partialU (f ∘ Φ) q =
      (partialU Φ q).1 • partialU f (Φ q) + (partialU Φ q).2 • partialV f (Φ q) := by
  have hf_at := hasFDerivAt_of_contDiffOn hf hD (hsub (Φ.map_source hq))
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  rw [partialU_eq_of_hasFDerivAt (hf_at.comp q hΦ_at), ContinuousLinearMap.comp_apply,
    ← partialU_eq_of_hasFDerivAt hΦ_at, hasFDerivAt_apply_eq_partialU_add_partialV hf_at]

private lemma partialV_comp_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    partialV (f ∘ Φ) q =
      (partialV Φ q).1 • partialU f (Φ q) + (partialV Φ q).2 • partialV f (Φ q) := by
  have hf_at := hasFDerivAt_of_contDiffOn hf hD (hsub (Φ.map_source hq))
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  rw [partialV_eq_of_hasFDerivAt (hf_at.comp q hΦ_at), ContinuousLinearMap.comp_apply,
    ← partialV_eq_of_hasFDerivAt hΦ_at, hasFDerivAt_apply_eq_partialU_add_partialV hf_at]

private lemma minkowski31Inner_normalProj_of_mem_normalSubspace
    {z : ℝ × ℝ → Minkowski31} {p : ℝ × ℝ} {v w : Minkowski31} (hw : w ∈ normalSubspace z p) :
    minkowski31Inner (normalProj z p v) w = minkowski31Inner v w := by
  conv_rhs => rw [← tangentProj_add_normalProj z p v]
  rw [minkowski31Inner_add_left,
    minkowski31Inner_tangent_normal_eq_zero (tangentProj_mem_tangentSubspace z p v) hw, zero_add]

private lemma principal_reparam_pointwise_prod_zero
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hz' : IsPrincipalParamOn (z ∘ Φ) Φ.source)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    (partialU Φ q).1 * (partialU Φ q).2 = 0 ∧ (partialV Φ q).1 * (partialV Φ q).2 = 0 := by
  have hS := hz.isSpacelikeSurfaceOn
  have hp : Φ q ∈ D := hsub (Φ.map_source hq)
  set H := meanCurvatureVec z (Φ q)
  have hH_eq : meanCurvatureVec (z ∘ Φ) q = H :=
    meanCurvatureVec_comp_openPartialHomeomorph hS hΦ hΦs hsub hq
  have hH_n : H ∈ normalSubspace z (Φ q) :=
    meanCurvatureVec_mem_normalSubspace (hS.firstFundDisc_ne_zero hp)
  have hH_n' : H ∈ normalSubspace (z ∘ Φ) q :=
    hH_eq ▸ meanCurvatureVec_mem_normalSubspace
      (hz'.isSpacelikeSurfaceOn.firstFundDisc_ne_zero hq)
  have hH_u : minkowski31Inner (partialU z (Φ q)) H = 0 := by
    rw [minkowski31Inner_comm]; exact hH_n.1
  have hH_v : minkowski31Inner (partialV z (Φ q)) H = 0 := by
    rw [minkowski31Inner_comm]; exact hH_n.2
  have h11_0 : minkowski31Inner (partialU (partialU z) (Φ q)) H = 0 := by
    rw [← minkowski31Inner_normalProj_of_mem_normalSubspace hH_n]
    simpa [secondFundForm_def] using (hz.2 (Φ q) hp).2.1
  have h22_0 : minkowski31Inner (partialV (partialV z) (Φ q)) H = 0 := by
    rw [← minkowski31Inner_normalProj_of_mem_normalSubspace hH_n]
    simpa [secondFundForm_def] using (hz.2 (Φ q) hp).2.2.1
  have h12_ne : minkowski31Inner (partialU (partialV z) (Φ q)) H ≠ 0 := by
    rw [← minkowski31Inner_normalProj_of_mem_normalSubspace hH_n]
    simpa [secondFundForm_def] using (hz.2 (Φ q) hp).2.2.2
  have hschwarz := partialU_partialV_eq_partialV_partialU hS.contDiffOn hS.isOpen hp
  have hcd_zU : ContDiffOn ℝ ∞ (partialU z ∘ Φ) Φ.source :=
    hS.contDiffOn_partialU.comp hΦ fun r hr ↦ hsub (Φ.map_source hr)
  have hcd_zV : ContDiffOn ℝ ∞ (partialV z ∘ Φ) Φ.source :=
    hS.contDiffOn_partialV.comp hΦ fun r hr ↦ hsub (Φ.map_source hr)
  have hcd_dU := ContDiffOn.partialU hΦ Φ.open_source
  have hcd_dV := ContDiffOn.partialV hΦ Φ.open_source
  have hevU : partialU (z ∘ Φ) =ᶠ[𝓝 q]
      fun r ↦ (partialU Φ r).1 • (partialU z ∘ Φ) r + (partialU Φ r).2 • (partialV z ∘ Φ) r := by
    filter_upwards [Φ.open_source.mem_nhds hq] with r hr
    exact partialU_comp_eq hS.contDiffOn hS.isOpen hΦ hsub hr
  have hevV : partialV (z ∘ Φ) =ᶠ[𝓝 q]
      fun r ↦ (partialV Φ r).1 • (partialU z ∘ Φ) r + (partialV Φ r).2 • (partialV z ∘ Φ) r := by
    filter_upwards [Φ.open_source.mem_nhds hq] with r hr
    exact partialV_comp_eq hS.contDiffOn hS.isOpen hΦ hsub hr
  refine ⟨?_, ?_⟩
  · have hd1 := differentiableAt_sliceU_of_contDiffOn
      (show ContDiffOn ℝ ∞ (fun r ↦ (partialU Φ r).1) Φ.source from
        contDiff_fst.comp_contDiffOn hcd_dU) Φ.open_source hq
    have hd2 := differentiableAt_sliceU_of_contDiffOn
      (show ContDiffOn ℝ ∞ (fun r ↦ (partialU Φ r).2) Φ.source from
        contDiff_snd.comp_contDiffOn hcd_dU) Φ.open_source hq
    have hdz1 := differentiableAt_sliceU_of_contDiffOn hcd_zU Φ.open_source hq
    have hdz2 := differentiableAt_sliceU_of_contDiffOn hcd_zV Φ.open_source hq
    have h0 : minkowski31Inner (partialU (partialU (z ∘ Φ)) q) H = 0 := by
      rw [← minkowski31Inner_normalProj_of_mem_normalSubspace hH_n', ← hH_eq]
      simpa [secondFundForm_def] using (hz'.2 q hq).2.1
    rw [EventuallyEq.partialU_eq hevU, partialU_add (hd1.smul hdz1) (hd2.smul hdz2),
      partialU_smul hd1 hdz1, partialU_smul hd2 hdz2,
      partialU_comp_eq hS.contDiffOn_partialU hS.isOpen hΦ hsub hq,
      partialU_comp_eq hS.contDiffOn_partialV hS.isOpen hΦ hsub hq, ← hschwarz] at h0
    simp only [Function.comp_apply, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      hH_u, hH_v, h11_0, h22_0, mul_zero, zero_add, add_zero] at h0
    have hmul : (2 * ((partialU Φ q).1 * (partialU Φ q).2)) *
        minkowski31Inner (partialU (partialV z) (Φ q)) H = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h12_ne)).resolve_left two_ne_zero
  · have hd1 := differentiableAt_sliceV_of_contDiffOn
      (show ContDiffOn ℝ ∞ (fun r ↦ (partialV Φ r).1) Φ.source from
        contDiff_fst.comp_contDiffOn hcd_dV) Φ.open_source hq
    have hd2 := differentiableAt_sliceV_of_contDiffOn
      (show ContDiffOn ℝ ∞ (fun r ↦ (partialV Φ r).2) Φ.source from
        contDiff_snd.comp_contDiffOn hcd_dV) Φ.open_source hq
    have hdz1 := differentiableAt_sliceV_of_contDiffOn hcd_zU Φ.open_source hq
    have hdz2 := differentiableAt_sliceV_of_contDiffOn hcd_zV Φ.open_source hq
    have h0 : minkowski31Inner (partialV (partialV (z ∘ Φ)) q) H = 0 := by
      rw [← minkowski31Inner_normalProj_of_mem_normalSubspace hH_n', ← hH_eq]
      simpa [secondFundForm_def] using (hz'.2 q hq).2.2.1
    rw [EventuallyEq.partialV_eq hevV, partialV_add (hd1.smul hdz1) (hd2.smul hdz2),
      partialV_smul hd1 hdz1, partialV_smul hd2 hdz2,
      partialV_comp_eq hS.contDiffOn_partialU hS.isOpen hΦ hsub hq,
      partialV_comp_eq hS.contDiffOn_partialV hS.isOpen hΦ hsub hq, ← hschwarz] at h0
    simp only [Function.comp_apply, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      hH_u, hH_v, h11_0, h22_0, mul_zero, zero_add, add_zero] at h0
    have hmul : (2 * ((partialV Φ q).1 * (partialV Φ q).2)) *
        minkowski31Inner (partialU (partialV z) (Φ q)) H = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h12_ne)).resolve_left two_ne_zero

/-- Principal-direction dichotomy (Section 3, lines 418–421): a smooth local diffeomorphism `Φ`
between two principal parametrizations on a preconnected open set `Φ.source` has Jacobian either
everywhere diagonal (`∂Φ₁/∂v = 0` and `∂Φ₂/∂u = 0`) or everywhere anti-diagonal (`∂Φ₁/∂u = 0` and
`∂Φ₂/∂v = 0`). -/
theorem principal_reparam_dichotomy
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z D) (hz' : IsPrincipalParamOn (z ∘ Φ) Φ.source)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hsub : Φ.target ⊆ D) (hconn : IsPreconnected Φ.source) :
    (∀ q ∈ Φ.source, partialV (fun p ↦ (Φ p).1) q = 0 ∧ partialU (fun p ↦ (Φ p).2) q = 0) ∨
    (∀ q ∈ Φ.source, partialU (fun p ↦ (Φ p).1) q = 0 ∧ partialV (fun p ↦ (Φ p).2) q = 0) := by
  let fDiag : ℝ × ℝ → ℝ := fun q ↦ (partialU Φ q).1 * (partialV Φ q).2
  let fAnti : ℝ × ℝ → ℝ := fun q ↦ (partialV Φ q).1 * (partialU Φ q).2
  let U₁ : Set (ℝ × ℝ) := Φ.source ∩ fDiag ⁻¹' ({0}ᶜ)
  let U₂ : Set (ℝ × ℝ) := Φ.source ∩ fAnti ⁻¹' ({0}ᶜ)
  have hU₁_open : IsOpen U₁ :=
    (((contDiff_fst.comp_contDiffOn (ContDiffOn.partialU hΦ Φ.open_source)).mul
      (contDiff_snd.comp_contDiffOn (ContDiffOn.partialV hΦ Φ.open_source))).continuousOn
      ).isOpen_inter_preimage Φ.open_source isClosed_singleton.isOpen_compl
  have hU₂_open : IsOpen U₂ :=
    (((contDiff_fst.comp_contDiffOn (ContDiffOn.partialV hΦ Φ.open_source)).mul
      (contDiff_snd.comp_contDiffOn (ContDiffOn.partialU hΦ Φ.open_source))).continuousOn
      ).isOpen_inter_preimage Φ.open_source isClosed_singleton.isOpen_compl
  have hcover : Φ.source ⊆ U₁ ∪ U₂ := fun q hq ↦ by
    have hdet := jacobianDet_ne_zero hΦ hΦs hq
    by_cases h1 : fDiag q ≠ 0
    · exact Or.inl ⟨hq, h1⟩
    · push Not at h1
      refine Or.inr ⟨hq, fun h2 ↦ hdet ?_⟩
      change fDiag q - (partialU Φ q).2 * (partialV Φ q).1 = 0
      rw [h1, mul_comm]; change 0 - fAnti q = 0; rw [h2, sub_zero]
  have hdisj : Φ.source ∩ (U₁ ∩ U₂) = ∅ := by
    ext q; simp only [U₁, U₂, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hq, ⟨_, h1⟩, ⟨_, h2⟩⟩
    have hp := principal_reparam_pointwise_prod_zero hz hz' hΦ hΦs hsub hq
    exact mul_ne_zero (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h2) hp.1
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn U₁ U₂ hU₁_open hU₂_open hcover hdisj
    with hsub1 | hsub2
  · left; intro q hq
    have hp := principal_reparam_pointwise_prod_zero hz hz' hΦ hΦs hsub hq
    have hc := partial_coord_eq hΦ Φ.open_source hq
    rw [hc.2.2.1, hc.2.1]
    exact ⟨(mul_eq_zero.mp hp.2).resolve_right (right_ne_zero_of_mul (hsub1 hq).2),
      (mul_eq_zero.mp hp.1).resolve_left (left_ne_zero_of_mul (hsub1 hq).2)⟩
  · right; intro q hq
    have hp := principal_reparam_pointwise_prod_zero hz hz' hΦ hΦs hsub hq
    have hc := partial_coord_eq hΦ Φ.open_source hq
    rw [hc.1, hc.2.2.2]
    exact ⟨(mul_eq_zero.mp hp.1).resolve_right (right_ne_zero_of_mul (hsub2 hq).2),
      (mul_eq_zero.mp hp.2).resolve_left (left_ne_zero_of_mul (hsub2 hq).2)⟩

end PrincipalDichotomy

section CanonicalUniqueness

private lemma smoothDiffeoOn1D_of_deriv_ne_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hf : ContDiffOn ℝ ∞ f I)
    (hf' : ∀ u ∈ I, deriv f u ≠ 0) :
    IsOpen (f '' I) ∧ Convex ℝ (f '' I) ∧
      IsSmoothDiffeoOn1D f (Function.invFunOn f I) I (f '' I) ∧
      ((∀ u ∈ I, 0 < deriv f u) ∨ (∀ u ∈ I, deriv f u < 0)) := by
  have hderiv_cont : ContinuousOn (deriv f) I :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hI_open).mp hf).2.continuousOn
  have hsign : (∀ u ∈ I, 0 < deriv f u) ∨ (∀ u ∈ I, deriv f u < 0) := by
    have hdisj : I ∩ ((I ∩ deriv f ⁻¹' Set.Ioi 0) ∩ (I ∩ deriv f ⁻¹' Set.Iio 0)) = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩; linarith
    rcases isPreconnected_iff_subset_of_disjoint.mp hI_conv.isPreconnected
        (I ∩ deriv f ⁻¹' Set.Ioi 0) (I ∩ deriv f ⁻¹' Set.Iio 0)
        (hderiv_cont.isOpen_inter_preimage hI_open isOpen_Ioi)
        (hderiv_cont.isOpen_inter_preimage hI_open isOpen_Iio)
        (fun u hu ↦ (lt_or_gt_of_ne (hf' u hu)).elim (fun h ↦ Or.inr ⟨hu, h⟩)
          (fun h ↦ Or.inl ⟨hu, h⟩)) hdisj with h1 | h2
    · exact Or.inl fun u hu ↦ (h1 hu).2
    · exact Or.inr fun u hu ↦ (h2 hu).2
  have hinj : Set.InjOn f I := hsign.elim
    (fun hpos ↦ (strictMonoOn_of_deriv_pos hI_conv hf.continuousOn
      fun u hu ↦ hpos u (interior_subset hu)).injOn)
    (fun hneg ↦ (strictAntiOn_of_deriv_neg hI_conv hf.continuousOn
      fun u hu ↦ hneg u (interior_subset hu)).injOn)
  let fInv : ℝ → ℝ := Function.invFunOn f I
  have hleft : ∀ u ∈ I, fInv (f u) = u := fun u hu ↦ hinj.leftInvOn_invFunOn hu
  have hloc : ∀ u ∈ I, f '' I ∈ 𝓝 (f u) ∧ ContDiffAt ℝ ∞ fInv (f u) := by
    intro u hu
    have hcdAt : ContDiffAt ℝ ∞ f u := hf.contDiffAt (hI_open.mem_nhds hu)
    let L : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f u) (hf' u hu))
    have hfd : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) u := by
      have hd := (hcdAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
      convert hd using 1; ext; simp [L]
    let e := hcdAt.toOpenPartialHomeomorph f hfd (by simp)
    have hnhds : f '' I ∈ 𝓝 (f u) := by
      simpa [e, ContDiffAt.toOpenPartialHomeomorph_coe] using
        e.image_mem_nhds (hcdAt.mem_toOpenPartialHomeomorph_source hfd (by simp))
          (hI_open.mem_nhds hu)
    have hinv_cd : ContDiffAt ℝ ∞ e.symm (f u) := hcdAt.to_localInverse hfd (by simp)
    have hev : fInv =ᶠ[𝓝 (f u)] e.symm := by
      have h1 :=
        e.open_target.mem_nhds (hcdAt.image_mem_toOpenPartialHomeomorph_target hfd (by simp))
      have h2 := hinv_cd.continuousAt.preimage_mem_nhds
        ((hcdAt.localInverse_apply_image hfd (by simp)).symm ▸ hI_open.mem_nhds hu)
      filter_upwards [Filter.inter_mem h1 h2] with y ⟨hy_tgt, hy_I⟩
      have hfy : f (e.symm y) = y := by
        simpa [e, ContDiffAt.toOpenPartialHomeomorph_coe] using e.right_inv hy_tgt
      calc fInv y = fInv (f (e.symm y)) := by rw [hfy]
        _ = e.symm y := hleft _ hy_I
    exact ⟨hnhds, hinv_cd.congr_of_eventuallyEq hev⟩
  have hopen_img : IsOpen (f '' I) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, hu, rfl⟩; exact (hloc u hu).1
  refine ⟨hopen_img, Real.convex_iff_isPreconnected.mpr
    (hI_conv.isPreconnected.image f hf.continuousOn), ?_, hsign⟩
  rw [isSmoothDiffeoOn1D_iff]
  exact ⟨hI_open, hopen_img, hf, fun _ ⟨u, hu, h⟩ ↦ h ▸ (hloc u hu).2.contDiffWithinAt,
    Set.mapsTo_image f I, fun _ hy ↦ Function.invFunOn_mem hy,
    hleft, fun _ hy ↦ Function.invFunOn_eq hy⟩

private lemma diagonal_splits
    {Ibar Jbar : Set ℝ} (hIbar_open : IsOpen Ibar) (hIbar_conv : Convex ℝ Ibar)
    (hJbar_open : IsOpen Jbar) (hJbar_conv : Convex ℝ Jbar)
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ_src : Ibar ×ˢ Jbar ⊆ Φ.source) (hΦ_cd : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs_cd : ContDiffOn ℝ ∞ Φ.symm Φ.target) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ Ibar ×ˢ Jbar)
    (hdiag : ∀ q ∈ Ibar ×ˢ Jbar,
      partialV (fun p ↦ (Φ p).1) q = 0 ∧ partialU (fun p ↦ (Φ p).2) q = 0) :
    let fInv : ℝ → ℝ := fun u' ↦ (Φ (u', q₀.2)).1
    let gInv : ℝ → ℝ := fun v' ↦ (Φ (q₀.1, v')).2
    (∀ q ∈ Ibar ×ˢ Jbar, Φ q = (fInv q.1, gInv q.2)) ∧
    IsOpen (fInv '' Ibar) ∧ Convex ℝ (fInv '' Ibar) ∧
    IsSmoothDiffeoOn1D fInv (Function.invFunOn fInv Ibar) Ibar (fInv '' Ibar) ∧
    ((∀ u ∈ Ibar, 0 < deriv fInv u) ∨ (∀ u ∈ Ibar, deriv fInv u < 0)) ∧
    IsOpen (gInv '' Jbar) ∧ Convex ℝ (gInv '' Jbar) ∧
    IsSmoothDiffeoOn1D gInv (Function.invFunOn gInv Jbar) Jbar (gInv '' Jbar) ∧
    ((∀ v ∈ Jbar, 0 < deriv gInv v) ∨ (∀ v ∈ Jbar, deriv gInv v < 0)) := by
  intro fInv gInv
  have hfInv_eq : ∀ q ∈ Ibar ×ˢ Jbar, (Φ q).1 = fInv q.1 := fun q hq ↦ by
    have hcd : ContDiffOn ℝ ∞ (fun v ↦ (Φ (q.1, v)).1) Jbar :=
      (contDiff_fst.comp_contDiffOn (hΦ_cd.mono hΦ_src)).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun v hv ↦ ⟨hq.1, hv⟩
    exact hJbar_open.is_const_of_deriv_eq_zero hJbar_conv.isPreconnected
      (fun v hv ↦ ((hcd.contDiffAt (hJbar_open.mem_nhds hv)).differentiableAt
        (by simp)).differentiableWithinAt)
      (fun v hv ↦ (hdiag (q.1, v) ⟨hq.1, hv⟩).1) hq.2 hq₀.2
  have hgInv_eq : ∀ q ∈ Ibar ×ˢ Jbar, (Φ q).2 = gInv q.2 := fun q hq ↦ by
    have hcd : ContDiffOn ℝ ∞ (fun u ↦ (Φ (u, q.2)).2) Ibar :=
      (contDiff_snd.comp_contDiffOn (hΦ_cd.mono hΦ_src)).comp
        (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦ ⟨hu, hq.2⟩
    exact hIbar_open.is_const_of_deriv_eq_zero hIbar_conv.isPreconnected
      (fun u hu ↦ ((hcd.contDiffAt (hIbar_open.mem_nhds hu)).differentiableAt
        (by simp)).differentiableWithinAt)
      (fun u hu ↦ (hdiag (u, q.2) ⟨hu, hq.2⟩).2) hq.1 hq₀.1
  have hfInv_cd : ContDiffOn ℝ ∞ fInv Ibar :=
    (contDiff_fst.comp_contDiffOn (hΦ_cd.mono hΦ_src)).comp
      (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦ ⟨hu, hq₀.2⟩
  have hgInv_cd : ContDiffOn ℝ ∞ gInv Jbar :=
    (contDiff_snd.comp_contDiffOn (hΦ_cd.mono hΦ_src)).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun v hv ↦ ⟨hq₀.1, hv⟩
  have hfInv_ne : ∀ u' ∈ Ibar, deriv fInv u' ≠ 0 := fun u' hu' ↦ by
    have hq : (u', q₀.2) ∈ Ibar ×ˢ Jbar := ⟨hu', hq₀.2⟩
    have hdet := jacobianDet_ne_zero hΦ_cd hΦs_cd (hΦ_src hq)
    have hc := partial_coord_eq hΦ_cd Φ.open_source (hΦ_src hq)
    rw [← hc.1, ← hc.2.1, (hdiag _ hq).2, zero_mul, sub_zero] at hdet
    exact left_ne_zero_of_mul hdet
  have hgInv_ne : ∀ v' ∈ Jbar, deriv gInv v' ≠ 0 := fun v' hv' ↦ by
    have hq : (q₀.1, v') ∈ Ibar ×ˢ Jbar := ⟨hq₀.1, hv'⟩
    have hdet := jacobianDet_ne_zero hΦ_cd hΦs_cd (hΦ_src hq)
    have hc := partial_coord_eq hΦ_cd Φ.open_source (hΦ_src hq)
    rw [← hc.2.2.2, ← hc.2.2.1, (hdiag _ hq).1, mul_zero, sub_zero] at hdet
    exact right_ne_zero_of_mul hdet
  obtain ⟨h1, h2, h3, h4⟩ :=
    smoothDiffeoOn1D_of_deriv_ne_zero hIbar_open hIbar_conv hfInv_cd hfInv_ne
  obtain ⟨g1, g2, g3, g4⟩ :=
    smoothDiffeoOn1D_of_deriv_ne_zero hJbar_open hJbar_conv hgInv_cd hgInv_ne
  exact ⟨fun q hq ↦ Prod.ext (hfInv_eq q hq) (hgInv_eq q hq), h1, h2, h3, h4, g1, g2, g3, g4⟩

private lemma canonPhi_canonPsi_congr_on {z₁ z₂ : ℝ × ℝ → Minkowski31} {I J : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    (hz₁ : IsPrincipalParamOn z₁ (I ×ˢ J)) (hgen₁ : IsGeneralTypeOn z₁ (I ×ˢ J))
    (hz₂ : IsPrincipalParamOn z₂ (I ×ˢ J)) (hgen₂ : IsGeneralTypeOn z₂ (I ×ˢ J))
    (heq : ∀ q ∈ I ×ˢ J, z₁ q = z₂ q) {q₀ q : ℝ × ℝ} (hq₀ : q₀ ∈ I ×ˢ J) (hq : q ∈ I ×ˢ J)
    (c₁ c₂ : ℝ) :
    canonPhi z₁ q₀ c₁ q = canonPhi z₂ q₀ c₁ q ∧ canonPsi z₁ q₀ c₂ q = canonPsi z₂ q₀ c₂ q := by
  have hopen := hI_open.prod hJ_open
  have hE : ∀ r ∈ I ×ˢ J, firstFundE z₁ r = firstFundE z₂ r := fun r hr ↦ by
    rw [firstFundE_def, firstFundE_def,
      EventuallyEq.partialU_eq (Filter.eventually_of_mem (hopen.mem_nhds hr) heq)]
  have hG : ∀ r ∈ I ×ˢ J, firstFundG z₁ r = firstFundG z₂ r := fun r hr ↦ by
    rw [firstFundG_def, firstFundG_def,
      EventuallyEq.partialV_eq (Filter.eventually_of_mem (hopen.mem_nhds hr) heq)]
  have hα : ∀ r ∈ I ×ˢ J, canonAlpha z₁ r = canonAlpha z₂ r := fun r hr ↦ by
    rw [canonAlpha_def, canonAlpha_def, ← hz₁.partialV_log_sqrt_firstFundE_eq hgen₁ hr,
      ← hz₂.partialV_log_sqrt_firstFundE_eq hgen₂ hr]
    exact EventuallyEq.partialV_eq <| Filter.eventually_of_mem (hopen.mem_nhds hr) fun s hs ↦ by
      dsimp only; rw [hE s hs]
  have hβ : ∀ r ∈ I ×ˢ J, canonBeta z₁ r = canonBeta z₂ r := fun r hr ↦ by
    rw [canonBeta_def, canonBeta_def, ← hz₁.partialU_log_sqrt_firstFundG_eq hgen₁ hr,
      ← hz₂.partialU_log_sqrt_firstFundG_eq hgen₂ hr]
    exact EventuallyEq.partialU_eq <| Filter.eventually_of_mem (hopen.mem_nhds hr) fun s hs ↦ by
      dsimp only; rw [hG s hs]
  refine ⟨?_, ?_⟩
  · rw [canonPhi_def, canonPhi_def, hE q hq,
      intervalIntegral.integral_congr fun t ht ↦
        hα (q.1, t) ⟨hq.1, hJ_conv.ordConnected.uIcc_subset hq₀.2 hq.2 ht⟩,
      intervalIntegral.integral_congr fun s hs ↦
        hβ (s, q₀.2) ⟨hI_conv.ordConnected.uIcc_subset hq₀.1 hq.1 hs, hq₀.2⟩]
  · rw [canonPsi_def, canonPsi_def, hG q hq,
      intervalIntegral.integral_congr fun s hs ↦
        hβ (s, q.2) ⟨hI_conv.ordConnected.uIcc_subset hq₀.1 hq.1 hs, hq.2⟩,
      intervalIntegral.integral_congr fun t ht ↦
        hα (q₀.1, t) ⟨hq₀.1, hJ_conv.ordConnected.uIcc_subset hq₀.2 hq.2 ht⟩]

private lemma affine_of_deriv_const {I : Set ℝ} {f : ℝ → ℝ} {a₀ m : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hf : ContDiffOn ℝ ∞ f I)
    (ha₀ : a₀ ∈ I) (hderiv : ∀ x ∈ I, deriv f x = m) :
    ∀ x ∈ I, f x = f a₀ + m * (x - a₀) := by
  intro x hx
  let g : ℝ → ℝ := fun t ↦ f t - m * (t - a₀)
  have hgd : ∀ t ∈ I, HasDerivAt g 0 t := fun t ht ↦ by
    have hdf := ((hf.contDiffAt (hI_open.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hd1 : HasDerivAt (fun s ↦ m * (s - a₀)) (m * 1) t :=
      ((hasDerivAt_id t).sub_const a₀).const_mul m
    have h0 : deriv f t - m * 1 = 0 := by rw [hderiv t ht, mul_one, sub_self]
    exact h0 ▸ hdf.sub hd1
  have hconst := hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun t ht ↦ (hgd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hgd t ht).deriv) hx ha₀
  dsimp only [g] at hconst; linarith

private lemma canonical_uniqueness_diagonal
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} {Ibar Jbar : Set ℝ}
    (hIbar_open : IsOpen Ibar) (hIbar_conv : Convex ℝ Ibar)
    (hJbar_open : IsOpen Jbar) (hJbar_conv : Convex ℝ Jbar)
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ_src : Ibar ×ˢ Jbar ⊆ Φ.source) (hΦ_cd : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs_cd : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hΦ_img : Φ '' (Ibar ×ˢ Jbar) ⊆ D)
    {p₀ q₀ : ℝ × ℝ} {c₁ c₂ c₁' c₂' : ℝ}
    (hΦ_q₀ : Φ q₀ = p₀)
    (hz : IsCanonicalPrincipalParamOn z D p₀ c₁ c₂)
    (hz' : IsCanonicalPrincipalParamOn (z ∘ Φ) (Ibar ×ˢ Jbar) q₀ c₁' c₂')
    (hdiag : ∀ q ∈ Ibar ×ˢ Jbar,
      partialV (fun p ↦ (Φ p).1) q = 0 ∧ partialU (fun p ↦ (Φ p).2) q = 0) :
    ∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∀ q ∈ Ibar ×ˢ Jbar,
      (Φ q).1 = p₀.1 + ε₁ * Real.exp (c₁ - c₁') * (q.1 - q₀.1) ∧
      (Φ q).2 = p₀.2 + ε₂ * Real.exp (c₂ - c₂') * (q.2 - q₀.2) := by
  obtain ⟨hz_prin, hz_gen, _, hz_val⟩ := isCanonicalPrincipalParamOn_iff.mp hz
  obtain ⟨hz'_prin, hz'_gen, hq₀, hz'_val⟩ := isCanonicalPrincipalParamOn_iff.mp hz'
  obtain ⟨hΦ_sep, _, hI'_conv, hfInv_diffeo, hfInv_sign, _, hJ'_conv, hgInv_diffeo, hgInv_sign⟩ :=
    diagonal_splits hIbar_open hIbar_conv hJbar_open hJbar_conv hΦ_src hΦ_cd hΦs_cd hq₀ hdiag
  let fInv : ℝ → ℝ := fun u' ↦ (Φ (u', q₀.2)).1
  let gInv : ℝ → ℝ := fun v' ↦ (Φ (q₀.1, v')).2
  let f := Function.invFunOn fInv Ibar; let g := Function.invFunOn gInv Jbar
  have hfInv' := isSmoothDiffeoOn1D_iff.mp hfInv_diffeo
  have hgInv' := isSmoothDiffeoOn1D_iff.mp hgInv_diffeo
  have hf_diffeo := hfInv_diffeo.symm; have hg_diffeo := hgInv_diffeo.symm
  have hsub' : (fInv '' Ibar) ×ˢ (gInv '' Jbar) ⊆ D := by
    rintro ⟨u, v⟩ ⟨⟨u', hu', rfl⟩, ⟨v', hv', rfl⟩⟩
    exact hΦ_img ⟨(u', v'), ⟨hu', hv'⟩, hΦ_sep (u', v') ⟨hu', hv'⟩⟩
  have hfInv_q₀ : fInv q₀.1 = p₀.1 :=
    (congr_arg Prod.fst (hΦ_sep q₀ hq₀)).symm.trans (congr_arg Prod.fst hΦ_q₀)
  have hgInv_q₀ : gInv q₀.2 = p₀.2 :=
    (congr_arg Prod.snd (hΦ_sep q₀ hq₀)).symm.trans (congr_arg Prod.snd hΦ_q₀)
  have hp₀_1 : p₀.1 ∈ fInv '' Ibar := ⟨q₀.1, hq₀.1, hfInv_q₀⟩
  have hp₀_2 : p₀.2 ∈ gInv '' Jbar := ⟨q₀.2, hq₀.2, hgInv_q₀⟩
  have hfp₀ : f p₀.1 = q₀.1 := by rw [← hfInv_q₀]; exact hfInv'.2.2.2.2.2.2.1 q₀.1 hq₀.1
  have hgp₀ : g p₀.2 = q₀.2 := by rw [← hgInv_q₀]; exact hgInv'.2.2.2.2.2.2.1 q₀.2 hq₀.2
  let zSep : ℝ × ℝ → Minkowski31 := fun r ↦ z (fInv r.1, gInv r.2)
  have hzSep_prin : IsPrincipalParamOn zSep (Ibar ×ˢ Jbar) :=
    isPrincipalParamOn_reparam hz_prin hf_diffeo hg_diffeo hsub'
  have hzSep_gen : IsGeneralTypeOn zSep (Ibar ×ˢ Jbar) :=
    isGeneralTypeOn_reparam hz_prin hz_gen hf_diffeo hg_diffeo hsub'
  have hzSep_eq : ∀ q ∈ Ibar ×ˢ Jbar, zSep q = (z ∘ Φ) q := fun q hq ↦ by
    change z (fInv q.1, gInv q.2) = z (Φ q); rw [hΦ_sep q hq]
  have habs_f : ∀ u' ∈ Ibar, |deriv fInv u'| = Real.exp (c₁ - c₁') := fun u' hu' ↦ by
    have hq : (u', q₀.2) ∈ Ibar ×ˢ Jbar := ⟨hu', hq₀.2⟩
    have hu : fInv u' ∈ fInv '' Ibar := ⟨u', hu', rfl⟩
    have hPhi : canonPhi zSep (f p₀.1, g p₀.2) c₁ (f (fInv u'), g p₀.2) =
        canonPhi z (p₀.1, p₀.2) c₁ (fInv u', p₀.2) / |deriv f (fInv u')| :=
      canonPhi_reparam hz_prin hz_gen hf_diffeo hg_diffeo hI'_conv hJ'_conv hsub'
        hp₀_1 hu hp₀_2 hp₀_2 c₁
    rw [hfp₀, hgp₀, show f (fInv u') = u' from hfInv'.2.2.2.2.2.2.1 u' hu'] at hPhi
    have hcongr := (canonPhi_canonPsi_congr_on hIbar_open hIbar_conv hJbar_open hJbar_conv
      hzSep_prin hzSep_gen hz'_prin hz'_gen hzSep_eq hq₀ hq c₁' c₂').1
    have hcan1 : canonPhi zSep q₀ c₁ (u', q₀.2) = Real.exp (c₁ - c₁') := by
      rw [canonPhi_const_shift zSep q₀ c₁' c₁ (u', q₀.2), hcongr, (hz'_val _ hq).1, one_mul]
    rw [hcan1, (hz_val (fInv u', p₀.2) (hsub' ⟨hu, hp₀_2⟩)).1,
      show deriv f (fInv u') = (deriv fInv u')⁻¹ from hfInv_diffeo.deriv_inv hu',
      abs_inv, div_inv_eq_mul, one_mul] at hPhi
    exact hPhi.symm
  have habs_g : ∀ v' ∈ Jbar, |deriv gInv v'| = Real.exp (c₂ - c₂') := fun v' hv' ↦ by
    have hq : (q₀.1, v') ∈ Ibar ×ˢ Jbar := ⟨hq₀.1, hv'⟩
    have hv : gInv v' ∈ gInv '' Jbar := ⟨v', hv', rfl⟩
    have hPsi : canonPsi zSep (f p₀.1, g p₀.2) c₂ (f p₀.1, g (gInv v')) =
        canonPsi z (p₀.1, p₀.2) c₂ (p₀.1, gInv v') / |deriv g (gInv v')| :=
      canonPsi_reparam hz_prin hz_gen hf_diffeo hg_diffeo hI'_conv hJ'_conv hsub'
        hp₀_1 hp₀_1 hp₀_2 hv c₂
    rw [hfp₀, hgp₀, show g (gInv v') = v' from hgInv'.2.2.2.2.2.2.1 v' hv'] at hPsi
    have hcongr := (canonPhi_canonPsi_congr_on hIbar_open hIbar_conv hJbar_open hJbar_conv
      hzSep_prin hzSep_gen hz'_prin hz'_gen hzSep_eq hq₀ hq c₁' c₂').2
    have hcan1 : canonPsi zSep q₀ c₂ (q₀.1, v') = Real.exp (c₂ - c₂') := by
      rw [canonPsi_const_shift zSep q₀ c₂' c₂ (q₀.1, v'), hcongr, (hz'_val _ hq).2, one_mul]
    rw [hcan1, (hz_val (p₀.1, gInv v') (hsub' ⟨hp₀_1, hv⟩)).2,
      show deriv g (gInv v') = (deriv gInv v')⁻¹ from hgInv_diffeo.deriv_inv hv',
      abs_inv, div_inv_eq_mul, one_mul] at hPsi
    exact hPsi.symm
  obtain ⟨ε₁, hε₁_mem, hε₁_eq⟩ :
      ∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∀ u' ∈ Ibar, deriv fInv u' = ε₁ * Real.exp (c₁ - c₁') :=
    hfInv_sign.elim
      (fun hpos ↦ ⟨1, by simp, fun u' hu' ↦ by
        rw [one_mul, ← abs_of_pos (hpos u' hu'), habs_f u' hu']⟩)
      (fun hneg ↦ ⟨-1, by simp, fun u' hu' ↦ by
        have h := habs_f u' hu'; rw [abs_of_neg (hneg u' hu')] at h; linarith⟩)
  obtain ⟨ε₂, hε₂_mem, hε₂_eq⟩ :
      ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∀ v' ∈ Jbar, deriv gInv v' = ε₂ * Real.exp (c₂ - c₂') :=
    hgInv_sign.elim
      (fun hpos ↦ ⟨1, by simp, fun v' hv' ↦ by
        rw [one_mul, ← abs_of_pos (hpos v' hv'), habs_g v' hv']⟩)
      (fun hneg ↦ ⟨-1, by simp, fun v' hv' ↦ by
        have h := habs_g v' hv'; rw [abs_of_neg (hneg v' hv')] at h; linarith⟩)
  refine ⟨ε₁, hε₁_mem, ε₂, hε₂_mem, fun q hq ↦ ?_⟩
  have hf_aff : fInv q.1 = fInv q₀.1 + ε₁ * Real.exp (c₁ - c₁') * (q.1 - q₀.1) :=
    affine_of_deriv_const hIbar_open hIbar_conv hfInv'.2.2.1 hq₀.1 hε₁_eq q.1 hq.1
  have hg_aff : gInv q.2 = gInv q₀.2 + ε₂ * Real.exp (c₂ - c₂') * (q.2 - q₀.2) :=
    affine_of_deriv_const hJbar_open hJbar_conv hgInv'.2.2.1 hq₀.2 hε₂_eq q.2 hq.2
  rw [hfInv_q₀] at hf_aff; rw [hgInv_q₀] at hg_aff
  exact ⟨(congr_arg Prod.fst (hΦ_sep q hq)).trans hf_aff,
    (congr_arg Prod.snd (hΦ_sep q hq)).trans hg_aff⟩

/-- General two-branch uniqueness of canonical principal parameters (Section 3, Lemma 3.2):
any smooth local diffeomorphism `Φ` on an open convex rectangle `Ibar ×ˢ Jbar` carrying `q₀` to
`p₀` and relating two canonical principal charts with constants `(c₁, c₂)` and `(c₁', c₂')` is
affine of either unswapped form with slopes `±exp(c₁ - c₁'), ±exp(c₂ - c₂')` or swapped form with
slopes `±exp(c₁ - c₂'), ±exp(c₂ - c₁')`. -/
theorem lemma_canonical_uniqueness
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} {Ibar Jbar : Set ℝ}
    (hIbar_open : IsOpen Ibar) (hIbar_conv : Convex ℝ Ibar)
    (hJbar_open : IsOpen Jbar) (hJbar_conv : Convex ℝ Jbar)
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ_src : Ibar ×ˢ Jbar ⊆ Φ.source) (hΦ_cd : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs_cd : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hΦ_img : Φ '' (Ibar ×ˢ Jbar) ⊆ D)
    {p₀ q₀ : ℝ × ℝ} {c₁ c₂ c₁' c₂' : ℝ}
    (hΦ_q₀ : Φ q₀ = p₀)
    (hz : IsCanonicalPrincipalParamOn z D p₀ c₁ c₂)
    (hz' : IsCanonicalPrincipalParamOn (z ∘ Φ) (Ibar ×ˢ Jbar) q₀ c₁' c₂') :
    (∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∀ q ∈ Ibar ×ˢ Jbar,
      (Φ q).1 = p₀.1 + ε₁ * Real.exp (c₁ - c₁') * (q.1 - q₀.1) ∧
      (Φ q).2 = p₀.2 + ε₂ * Real.exp (c₂ - c₂') * (q.2 - q₀.2)) ∨
    (∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∀ q ∈ Ibar ×ˢ Jbar,
      (Φ q).1 = p₀.1 + ε₁ * Real.exp (c₁ - c₂') * (q.2 - q₀.2) ∧
      (Φ q).2 = p₀.2 + ε₂ * Real.exp (c₂ - c₁') * (q.1 - q₀.1)) := by
  obtain ⟨hz_prin, _, _, _⟩ := isCanonicalPrincipalParamOn_iff.mp hz
  obtain ⟨hz'_prin, _, hq₀, _⟩ := isCanonicalPrincipalParamOn_iff.mp hz'
  let Φr : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := Φ.restr (Ibar ×ˢ Jbar)
  have hΦr_src : Φr.source = Ibar ×ˢ Jbar := by
    simp only [Φr, OpenPartialHomeomorph.restr_source, (hIbar_open.prod hJbar_open).interior_eq]
    exact Set.inter_eq_right.mpr hΦ_src
  have hΦr_tgt : Φr.target ⊆ D := fun p hp ↦ by
    have hmem : Φ.symm p ∈ Ibar ×ˢ Jbar := by
      have h1 := hp.2; rwa [(hIbar_open.prod hJbar_open).interior_eq] at h1
    exact hΦ_img ⟨Φ.symm p, hmem, Φ.right_inv hp.1⟩
  have hΦr_cd : ContDiffOn ℝ ∞ Φr Φr.source := hΦ_cd.mono (hΦr_src.symm ▸ hΦ_src)
  have hΦrs_cd : ContDiffOn ℝ ∞ Φr.symm Φr.target := hΦs_cd.mono fun _ hp ↦ hp.1
  have hconn : IsPreconnected Φr.source :=
    hΦr_src.symm ▸ hIbar_conv.isPreconnected.prod hJbar_conv.isPreconnected
  rcases principal_reparam_dichotomy hz_prin (hΦr_src.symm ▸ hz'_prin)
      hΦr_cd hΦrs_cd hΦr_tgt hconn with hdiag | hanti
  · exact Or.inl (canonical_uniqueness_diagonal hIbar_open hIbar_conv hJbar_open hJbar_conv
      hΦ_src hΦ_cd hΦs_cd hΦ_img hΦ_q₀ hz hz' (hΦr_src ▸ hdiag))
  · right
    let Φswap := Φ.trans (swapOpenPartialHomeomorph Set.univ isOpen_univ)
    have hΦswap_src : Ibar ×ˢ Jbar ⊆ Φswap.source := fun q hq ↦ ⟨hΦ_src hq, trivial⟩
    have hΦswap_cd : ContDiffOn ℝ ∞ Φswap Φswap.source :=
      contDiff_prodSwap.comp_contDiffOn (hΦ_cd.mono fun _ h ↦ h.1)
    have hΦswaps_cd : ContDiffOn ℝ ∞ Φswap.symm Φswap.target :=
      (hΦs_cd.mono fun _ (h : _ ∈ Φ.target) ↦ h).comp contDiff_prodSwap.contDiffOn
        fun _ h ↦ h.2
    have hdiag_swap : ∀ q ∈ Ibar ×ˢ Jbar,
        partialV (fun p ↦ (Φswap p).1) q = 0 ∧ partialU (fun p ↦ (Φswap p).2) q = 0 :=
      fun q hq ↦ ⟨((hΦr_src ▸ hanti) q hq).2, ((hΦr_src ▸ hanti) q hq).1⟩
    obtain ⟨hsep, hJ'_open, hJ'_conv, _, _, hI'_open, hI'_conv, _, _⟩ :=
      diagonal_splits hIbar_open hIbar_conv hJbar_open hJbar_conv
        hΦswap_src hΦswap_cd hΦswaps_cd hq₀ hdiag_swap
    set J' := (fun u' ↦ (Φswap (u', q₀.2)).1) '' Ibar
    set I' := (fun v' ↦ (Φswap (q₀.1, v')).2) '' Jbar
    have hsub' : I' ×ˢ J' ⊆ D := by
      rintro ⟨u, v⟩ ⟨⟨v', hv', rfl⟩, ⟨u', hu', rfl⟩⟩
      refine hΦ_img ⟨(u', v'), ⟨hu', hv'⟩, ?_⟩
      have h := hsep (u', v') ⟨hu', hv'⟩
      exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
    have hp₀' : p₀ ∈ I' ×ˢ J' := by
      have h := hsep q₀ hq₀
      exact ⟨⟨q₀.2, hq₀.2, (congr_arg Prod.snd h).symm.trans (congr_arg Prod.fst hΦ_q₀)⟩,
        ⟨q₀.1, hq₀.1, (congr_arg Prod.fst h).symm.trans (congr_arg Prod.snd hΦ_q₀)⟩⟩
    have hz_swap : IsCanonicalPrincipalParamOn (swapSurface z) (J' ×ˢ I') (p₀.2, p₀.1) c₂ c₁ :=
      isCanonicalPrincipalParamOn_swap hI'_conv hJ'_conv
        (hz.mono (hI'_open.prod hJ'_open) hsub' hp₀')
    have hΦswap_img : Φswap '' (Ibar ×ˢ Jbar) ⊆ J' ×ˢ I' := by
      rintro _ ⟨q, hq, rfl⟩
      rw [hsep q hq]; exact ⟨⟨q.1, hq.1, rfl⟩, ⟨q.2, hq.2, rfl⟩⟩
    have hΦswap_q₀ : Φswap q₀ = (p₀.2, p₀.1) := by
      change ((Φ q₀).2, (Φ q₀).1) = (p₀.2, p₀.1); rw [hΦ_q₀]
    obtain ⟨ε₂, hε₂, ε₁, hε₁, hres⟩ :=
      canonical_uniqueness_diagonal hIbar_open hIbar_conv hJbar_open hJbar_conv
        hΦswap_src hΦswap_cd hΦswaps_cd hΦswap_img hΦswap_q₀ hz_swap hz' hdiag_swap
    exact ⟨ε₁, hε₁, ε₂, hε₂, fun q hq ↦ ⟨(hres q hq).2, (hres q hq).1⟩⟩

/-- Forward form of `lemma_canonical_uniqueness`, expressing `(ū, v̄) = Φ.symm (u, v)` on
`Φ '' (Ibar ×ˢ Jbar)` in terms of `(u, v)`. -/
theorem lemma_canonical_uniqueness_symm
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} {Ibar Jbar : Set ℝ}
    (hIbar_open : IsOpen Ibar) (hIbar_conv : Convex ℝ Ibar)
    (hJbar_open : IsOpen Jbar) (hJbar_conv : Convex ℝ Jbar)
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ_src : Ibar ×ˢ Jbar ⊆ Φ.source) (hΦ_cd : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs_cd : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hΦ_img : Φ '' (Ibar ×ˢ Jbar) ⊆ D)
    {p₀ q₀ : ℝ × ℝ} {c₁ c₂ c₁' c₂' : ℝ}
    (hΦ_q₀ : Φ q₀ = p₀)
    (hz : IsCanonicalPrincipalParamOn z D p₀ c₁ c₂)
    (hz' : IsCanonicalPrincipalParamOn (z ∘ Φ) (Ibar ×ˢ Jbar) q₀ c₁' c₂') :
    (∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∀ p ∈ Φ '' (Ibar ×ˢ Jbar),
      (Φ.symm p).1 = q₀.1 + ε₁ * Real.exp (c₁' - c₁) * (p.1 - p₀.1) ∧
      (Φ.symm p).2 = q₀.2 + ε₂ * Real.exp (c₂' - c₂) * (p.2 - p₀.2)) ∨
    (∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∀ p ∈ Φ '' (Ibar ×ˢ Jbar),
      (Φ.symm p).1 = q₀.1 + ε₁ * Real.exp (c₁' - c₂) * (p.2 - p₀.2) ∧
      (Φ.symm p).2 = q₀.2 + ε₂ * Real.exp (c₂' - c₁) * (p.1 - p₀.1)) := by
  have hinv : ∀ {ε a b x x₀ y y₀ : ℝ}, ε ∈ ({-1, 1} : Set ℝ) →
      x = x₀ + ε * Real.exp (a - b) * (y - y₀) →
      y = y₀ + ε * Real.exp (b - a) * (x - x₀) := fun {ε a b x x₀ y y₀} hε hxy ↦ by
    have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hcalc : ε * Real.exp (b - a) * (x - x₀) = y - y₀ := by
      rw [hxy, add_sub_cancel_left]
      calc ε * Real.exp (b - a) * (ε * Real.exp (a - b) * (y - y₀))
          = (ε * ε) * (Real.exp (b - a) * Real.exp (a - b)) * (y - y₀) := by ring
        _ = 1 * Real.exp (b - a + (a - b)) * (y - y₀) := by rw [hsq, ← Real.exp_add]
        _ = y - y₀ := by rw [show b - a + (a - b) = 0 by ring, Real.exp_zero, mul_one, one_mul]
    linarith
  rcases lemma_canonical_uniqueness hIbar_open hIbar_conv hJbar_open hJbar_conv
      hΦ_src hΦ_cd hΦs_cd hΦ_img hΦ_q₀ hz hz' with ⟨ε₁, hε₁, ε₂, hε₂, h⟩ | ⟨ε₁, hε₁, ε₂, hε₂, h⟩
  · left; refine ⟨ε₁, hε₁, ε₂, hε₂, ?_⟩
    rintro _ ⟨q, hq, rfl⟩; rw [Φ.left_inv (hΦ_src hq)]
    exact ⟨hinv hε₁ (h q hq).1, hinv hε₂ (h q hq).2⟩
  · right; refine ⟨ε₂, hε₂, ε₁, hε₁, ?_⟩
    rintro _ ⟨q, hq, rfl⟩; rw [Φ.left_inv (hΦ_src hq)]
    exact ⟨hinv hε₂ (h q hq).2, hinv hε₁ (h q hq).1⟩

/-- Sharp Lemma 3.2 corollary (Section 3, lines 406–415): when all canonical integration constants
coincide (`c₁ = c₂ = c₁' = c₂'`), any two canonical principal parametrizations are related on
`Φ '' (Ibar ×ˢ Jbar)` by exact unit-slope affine transformations
`ū = ±u + u_shift, v̄ = ±v + v_shift` or `ū = ±v + v_shift, v̄ = ±u + u_shift`. -/
theorem lemma_canonical_uniqueness_eq_const
    {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} {Ibar Jbar : Set ℝ}
    (hIbar_open : IsOpen Ibar) (hIbar_conv : Convex ℝ Ibar)
    (hJbar_open : IsOpen Jbar) (hJbar_conv : Convex ℝ Jbar)
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ_src : Ibar ×ˢ Jbar ⊆ Φ.source) (hΦ_cd : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs_cd : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hΦ_img : Φ '' (Ibar ×ˢ Jbar) ⊆ D)
    {p₀ q₀ : ℝ × ℝ} {c : ℝ}
    (hΦ_q₀ : Φ q₀ = p₀)
    (hz : IsCanonicalPrincipalParamOn z D p₀ c c)
    (hz' : IsCanonicalPrincipalParamOn (z ∘ Φ) (Ibar ×ˢ Jbar) q₀ c c) :
    (∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∃ u_shift v_shift : ℝ,
      ∀ p ∈ Φ '' (Ibar ×ˢ Jbar),
        (Φ.symm p).1 = ε₁ * p.1 + u_shift ∧ (Φ.symm p).2 = ε₂ * p.2 + v_shift) ∨
    (∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∃ u_shift v_shift : ℝ,
      ∀ p ∈ Φ '' (Ibar ×ˢ Jbar),
        (Φ.symm p).1 = ε₁ * p.2 + v_shift ∧ (Φ.symm p).2 = ε₂ * p.1 + u_shift) := by
  rcases lemma_canonical_uniqueness_symm hIbar_open hIbar_conv hJbar_open hJbar_conv
      hΦ_src hΦ_cd hΦs_cd hΦ_img hΦ_q₀ hz hz' with ⟨ε₁, hε₁, ε₂, hε₂, h⟩ | ⟨ε₁, hε₁, ε₂, hε₂, h⟩
  · left; refine ⟨ε₁, hε₁, ε₂, hε₂, q₀.1 - ε₁ * p₀.1, q₀.2 - ε₂ * p₀.2, fun p hp ↦ ?_⟩
    have h1 := (h p hp).1; have h2 := (h p hp).2
    simp only [sub_self, Real.exp_zero, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · right; refine ⟨ε₁, hε₁, ε₂, hε₂, q₀.2 - ε₂ * p₀.1, q₀.1 - ε₁ * p₀.2, fun p hp ↦ ?_⟩
    have h1 := (h p hp).1; have h2 := (h p hp).2
    simp only [sub_self, Real.exp_zero, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩

end CanonicalUniqueness

section SwapCounterexample

private noncomputable def flatProdSurface (p : ℝ × ℝ) : Minkowski31 :=
  ![Real.cos (p.1 - p.2), Real.sin (p.1 - p.2), Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)]

private lemma contDiffOn_flatProdSurface : ContDiffOn ℝ ∞ flatProdSurface Set.univ := by
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact (Real.contDiff_cos.comp (contDiff_fst.sub contDiff_snd)).contDiffOn
  · exact (Real.contDiff_sin.comp (contDiff_fst.sub contDiff_snd)).contDiffOn
  · exact (Real.contDiff_sinh.comp (contDiff_fst.add contDiff_snd)).contDiffOn
  · exact (Real.contDiff_cosh.comp (contDiff_fst.add contDiff_snd)).contDiffOn

private lemma partialU_flatProdSurface (p : ℝ × ℝ) :
    partialU flatProdSurface p =
      ![-Real.sin (p.1 - p.2), Real.cos (p.1 - p.2),
        Real.cosh (p.1 + p.2), Real.sinh (p.1 + p.2)] := by
  refine HasDerivAt.partialU_eq (hasDerivAt_pi.mpr fun i ↦ ?_); fin_cases i
  · simpa [flatProdSurface] using ((hasDerivAt_id p.1).sub_const p.2).cos
  · simpa [flatProdSurface] using ((hasDerivAt_id p.1).sub_const p.2).sin
  · simpa [flatProdSurface] using ((hasDerivAt_id p.1).add_const p.2).sinh
  · simpa [flatProdSurface] using ((hasDerivAt_id p.1).add_const p.2).cosh

private lemma partialV_flatProdSurface (p : ℝ × ℝ) :
    partialV flatProdSurface p =
      ![Real.sin (p.1 - p.2), -Real.cos (p.1 - p.2),
        Real.cosh (p.1 + p.2), Real.sinh (p.1 + p.2)] := by
  refine HasDerivAt.partialV_eq (hasDerivAt_pi.mpr fun i ↦ ?_); fin_cases i
  · simpa [flatProdSurface] using ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2)).cos
  · simpa [flatProdSurface] using ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2)).sin
  · simpa [flatProdSurface] using ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2)).sinh
  · simpa [flatProdSurface] using ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2)).cosh

private lemma firstFund_flatProdSurface (p : ℝ × ℝ) :
    firstFundE flatProdSurface p = 2 ∧ firstFundF flatProdSurface p = 0 ∧
    firstFundG flatProdSurface p = 2 ∧ firstFundDisc flatProdSurface p = 4 := by
  have h1 := Real.sin_sq_add_cos_sq (p.1 - p.2)
  have h2 := Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
  have hE : firstFundE flatProdSurface p = 2 := by
    rw [firstFundE_def, partialU_flatProdSurface, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h1 + h2
  have hF : firstFundF flatProdSurface p = 0 := by
    rw [firstFundF_def, partialU_flatProdSurface, partialV_flatProdSurface,
      minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -h1 + h2
  have hG : firstFundG flatProdSurface p = 2 := by
    rw [firstFundG_def, partialV_flatProdSurface, minkowski31Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h1 + h2
  exact ⟨hE, hF, hG, by rw [firstFundDisc_def, hE, hF, hG]; norm_num⟩

private lemma secondPartials_flatProdSurface (p : ℝ × ℝ) :
    partialU (partialU flatProdSurface) p =
      ![-Real.cos (p.1 - p.2), -Real.sin (p.1 - p.2),
        Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)] ∧
    partialU (partialV flatProdSurface) p =
      ![Real.cos (p.1 - p.2), Real.sin (p.1 - p.2),
        Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)] ∧
    partialV (partialV flatProdSurface) p =
      ![-Real.cos (p.1 - p.2), -Real.sin (p.1 - p.2),
        Real.sinh (p.1 + p.2), Real.cosh (p.1 + p.2)] := by
  have hU_eq : partialU flatProdSurface = fun q ↦
      ![-Real.sin (q.1 - q.2), Real.cos (q.1 - q.2),
        Real.cosh (q.1 + q.2), Real.sinh (q.1 + q.2)] := funext partialU_flatProdSurface
  have hV_eq : partialV flatProdSurface = fun q ↦
      ![Real.sin (q.1 - q.2), -Real.cos (q.1 - q.2),
        Real.cosh (q.1 + q.2), Real.sinh (q.1 + q.2)] := funext partialV_flatProdSurface
  refine ⟨?_, ?_, ?_⟩
  · rw [hU_eq]; refine HasDerivAt.partialU_eq (hasDerivAt_pi.mpr fun i ↦ ?_); fin_cases i
    · simpa using ((hasDerivAt_id p.1).sub_const p.2).sin.fun_neg
    · simpa using ((hasDerivAt_id p.1).sub_const p.2).cos
    · simpa using ((hasDerivAt_id p.1).add_const p.2).cosh
    · simpa using ((hasDerivAt_id p.1).add_const p.2).sinh
  · rw [hV_eq]; refine HasDerivAt.partialU_eq (hasDerivAt_pi.mpr fun i ↦ ?_); fin_cases i
    · simpa using ((hasDerivAt_id p.1).sub_const p.2).sin
    · simpa using ((hasDerivAt_id p.1).sub_const p.2).cos.fun_neg
    · simpa using ((hasDerivAt_id p.1).add_const p.2).cosh
    · simpa using ((hasDerivAt_id p.1).add_const p.2).sinh
  · rw [hV_eq]; refine HasDerivAt.partialV_eq (hasDerivAt_pi.mpr fun i ↦ ?_); fin_cases i
    · simpa using ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2)).sin
    · simpa using ((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id p.2)).cos.fun_neg
    · simpa using ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2)).cosh
    · simpa using ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2)).sinh

private lemma flatProdSurface_props :
    IsPrincipalParamOn flatProdSurface Set.univ ∧
    IsGeneralTypeOn flatProdSurface Set.univ ∧
    (∀ c₁ p, canonPhi flatProdSurface (0, 0) c₁ p = Real.sqrt 2 * Real.exp c₁) ∧
    (∀ c₂ p, canonPsi flatProdSurface (0, 0) c₂ p = Real.sqrt 2 * Real.exp c₂) := by
  have hS : IsSpacelikeSurfaceOn flatProdSurface Set.univ :=
    ⟨isOpen_univ, contDiffOn_flatProdSurface, fun p _ ↦ by
      have hff := firstFund_flatProdSurface p; rw [hff.1, hff.2.2.2]; norm_num⟩
  have hmem_n : ∀ p : ℝ × ℝ,
      partialU (partialU flatProdSurface) p ∈ normalSubspace flatProdSurface p ∧
      partialU (partialV flatProdSurface) p ∈ normalSubspace flatProdSurface p ∧
      partialV (partialV flatProdSurface) p ∈ normalSubspace flatProdSurface p := fun p ↦ by
    have h2 := secondPartials_flatProdSurface p
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [h2.1, h2.2.1, h2.2.2, partialU_flatProdSurface, partialV_flatProdSurface,
        minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> ring
  have hH_eq : ∀ p : ℝ × ℝ,
      meanCurvatureVec flatProdSurface p = (1 / 2 : ℝ) • partialU (partialU flatProdSurface) p :=
    fun p ↦ by
      have hff := firstFund_flatProdSurface p
      have h2 := secondPartials_flatProdSurface p
      have hn := hmem_n p
      rw [meanCurvatureVec_def, hff.1, hff.2.1, hff.2.2.1, hff.2.2.2]
      simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul]
      rw [normalProj_eq_self_of_mem_normalSubspace hn.1,
        normalProj_eq_self_of_mem_normalSubspace hn.2.2, h2.2.2, ← h2.1]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]; ring
  have hMT : IsMarginallyTrappedOn flatProdSurface Set.univ := by
    refine ⟨hS, fun p _ ↦ ?_⟩
    have h2 := secondPartials_flatProdSurface p
    rw [hH_eq p]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h3 := congr_fun h0 3; rw [h2.1] at h3
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val] at h3
      linarith [Real.cosh_pos (p.1 + p.2)]
    · rw [minkowski31Inner_smul_left, minkowski31Inner_smul_right, h2.1, minkowski31Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1 / 4 : ℝ) *
        (Real.sin_sq_add_cos_sq (p.1 - p.2) - Real.cosh_sq_sub_sinh_sq (p.1 + p.2))
  have hprin : IsPrincipalParamOn flatProdSurface Set.univ := by
    refine ⟨hMT, fun p _ ↦ ?_⟩
    have hff := firstFund_flatProdSurface p
    have h2 := secondPartials_flatProdSurface p
    have hn := hmem_n p
    have hH_self : minkowski31Inner (partialU (partialU flatProdSurface) p)
        (partialU (partialU flatProdSurface) p) = 0 := by
      rw [h2.1, minkowski31Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination Real.sin_sq_add_cos_sq (p.1 - p.2) - Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
    have hcross : minkowski31Inner (partialU (partialV flatProdSurface) p)
        (partialU (partialU flatProdSurface) p) = -2 := by
      rw [h2.1, h2.2.1, minkowski31Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination
        -Real.sin_sq_add_cos_sq (p.1 - p.2) - Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
    refine ⟨hff.2.1, ?_, ?_, ?_⟩
    · simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_smul, one_smul]
      rw [normalProj_eq_self_of_mem_normalSubspace hn.1, hH_eq p, minkowski31Inner_smul_right,
        hH_self, mul_zero]
    · simp only [secondFundForm_def, mul_one, mul_zero, zero_add, zero_smul, one_smul]
      rw [normalProj_eq_self_of_mem_normalSubspace hn.2.2, hH_eq p, minkowski31Inner_smul_right,
        h2.2.2, ← h2.1, hH_self, mul_zero]
    · simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul]
      rw [normalProj_eq_self_of_mem_normalSubspace hn.2.1, hH_eq p, minkowski31Inner_smul_right,
        hcross]
      norm_num
  have hN2 : ∀ p : ℝ × ℝ,
      conjugateNullNormal flatProdSurface p = partialU (partialV flatProdSurface) p := fun p ↦ by
    have h2 := secondPartials_flatProdSurface p
    refine (hMT.eq_conjugateNullNormal_of_mem_normalSubspace (Set.mem_univ p) (hmem_n p).2.1
      ?_ ?_).symm
    · rw [h2.2.1, minkowski31Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination Real.sin_sq_add_cos_sq (p.1 - p.2) - Real.cosh_sq_sub_sinh_sq (p.1 + p.2)
    · rw [hH_eq p, minkowski31Inner_smul_left, h2.1, h2.2.1, minkowski31Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1 / 2 : ℝ) *
        (-Real.sin_sq_add_cos_sq (p.1 - p.2) - Real.cosh_sq_sub_sinh_sq (p.1 + p.2))
  have hgen : IsGeneralTypeOn flatProdSurface Set.univ := by
    rw [hprin.isGeneralTypeOn_iff_four_mul]; intro p _
    have hE_eq : firstFundE flatProdSurface = fun _ ↦ (2 : ℝ) :=
      funext fun q ↦ (firstFund_flatProdSurface q).1
    have hG_eq : firstFundG flatProdSurface = fun _ ↦ (2 : ℝ) :=
      funext fun q ↦ (firstFund_flatProdSurface q).2.2.1
    have h2 := secondPartials_flatProdSurface p
    have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hnu : geomNu flatProdSurface p = 0 := by
      rw [geomNu_def, derivAlongX_def, geomN2_def, hN2 p]
      have hX_eq : geomX flatProdSurface = fun q ↦ (Real.sqrt 2)⁻¹ • partialU flatProdSurface q :=
        funext fun q ↦ by rw [geomX_def, hE_eq]
      rw [hE_eq, hX_eq, partialU_const_smul, smul_smul, hsq2, minkowski31Inner_smul_left,
        h2.1, h2.2.1, minkowski31Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(1 / 2 : ℝ) *
        (-Real.sin_sq_add_cos_sq (p.1 - p.2) - Real.cosh_sq_sub_sinh_sq (p.1 + p.2))
    have hlam : geomLambda flatProdSurface p = 0 := by
      rw [geomLambda_def, derivAlongX_def, geomN2_def, hN2 p]
      have hY_eq : geomY flatProdSurface = fun q ↦ (Real.sqrt 2)⁻¹ • partialV flatProdSurface q :=
        funext fun q ↦ by rw [geomY_def, hG_eq]
      rw [hE_eq, hY_eq, partialU_const_smul, smul_smul, hsq2, minkowski31Inner_smul_left,
        h2.2.1, minkowski31Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(1 / 2 : ℝ) *
        (Real.sin_sq_add_cos_sq (p.1 - p.2) - Real.cosh_sq_sub_sinh_sq (p.1 + p.2))
    rw [hnu, hlam]; norm_num
  have hα0 : ∀ p, canonAlpha flatProdSurface p = 0 := fun p ↦ by
    rw [canonAlpha_def, ← hprin.partialV_log_sqrt_firstFundE_eq hgen (Set.mem_univ p)]
    have hE_eq : (fun q ↦ Real.log (Real.sqrt (firstFundE flatProdSurface q))) =
        fun _ ↦ Real.log (Real.sqrt 2) := funext fun q ↦ by rw [(firstFund_flatProdSurface q).1]
    rw [hE_eq, partialV_const]
  have hβ0 : ∀ p, canonBeta flatProdSurface p = 0 := fun p ↦ by
    rw [canonBeta_def, ← hprin.partialU_log_sqrt_firstFundG_eq hgen (Set.mem_univ p)]
    have hG_eq : (fun q ↦ Real.log (Real.sqrt (firstFundG flatProdSurface q))) =
        fun _ ↦ Real.log (Real.sqrt 2) :=
      funext fun q ↦ by rw [(firstFund_flatProdSurface q).2.2.1]
    rw [hG_eq, partialU_const]
  refine ⟨hprin, hgen, fun c₁ p ↦ ?_, fun c₂ p ↦ ?_⟩
  · rw [canonPhi_def, (firstFund_flatProdSurface p).1]; simp [hα0, hβ0]
  · rw [canonPsi_def, (firstFund_flatProdSurface p).2.2.1]; simp [hα0, hβ0]

private lemma linearScaleDiffeo1D {a : ℝ} (ha : a ≠ 0) :
    IsSmoothDiffeoOn1D (fun t ↦ a * t) (fun t ↦ a⁻¹ * t) Set.univ Set.univ := by
  rw [isSmoothDiffeoOn1D_iff]
  exact ⟨isOpen_univ, isOpen_univ, (contDiff_const.mul contDiff_id).contDiffOn,
    (contDiff_const.mul contDiff_id).contDiffOn, Set.mapsTo_univ _ _, Set.mapsTo_univ _ _,
    fun t _ ↦ by field_simp [ha], fun t _ ↦ by field_simp [ha]⟩

private lemma isCanonical_linearScale {z : ℝ × ℝ → Minkowski31} {a₁ a₂ c₁ c₂ : ℝ}
    (hz : IsPrincipalParamOn z Set.univ) (hgen : IsGeneralTypeOn z Set.univ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hPhi0 : ∀ p, canonPhi z (0, 0) c₁ p = a₁) (hPsi0 : ∀ p, canonPsi z (0, 0) c₂ p = a₂) :
    IsCanonicalPrincipalParamOn (fun q ↦ z (a₁⁻¹ * q.1, a₂⁻¹ * q.2)) Set.univ (0, 0) c₁ c₂ := by
  have hf := linearScaleDiffeo1D ha₁.ne'; have hg := linearScaleDiffeo1D ha₂.ne'
  have hsub : (Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ Set.univ := Set.subset_univ _
  rw [isCanonicalPrincipalParamOn_iff]
  refine ⟨by simpa [Set.univ_prod_univ] using isPrincipalParamOn_reparam hz hf hg hsub,
    by simpa [Set.univ_prod_univ] using isGeneralTypeOn_reparam hz hgen hf hg hsub,
    Set.mem_univ _, fun q _ ↦ ?_⟩
  have hPhi := canonPhi_reparam hz hgen hf hg convex_univ convex_univ hsub
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (a₁⁻¹ * q.1))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (a₂⁻¹ * q.2)) c₁
  have hPsi := canonPsi_reparam hz hgen hf hg convex_univ convex_univ hsub
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (a₁⁻¹ * q.1))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (a₂⁻¹ * q.2)) c₂
  have hd1 : deriv (fun t ↦ a₁ * t) (a₁⁻¹ * q.1) = a₁ := by simp
  have hd2 : deriv (fun t ↦ a₂ * t) (a₂⁻¹ * q.2) = a₂ := by simp
  have hq1 : a₁ * (a₁⁻¹ * q.1) = q.1 := by field_simp [ha₁.ne']
  have hq2 : a₂ * (a₂⁻¹ * q.2) = q.2 := by field_simp [ha₂.ne']
  rw [mul_zero, mul_zero, hq1, hq2, hPhi0, hd1, abs_of_pos ha₁, div_self ha₁.ne'] at hPhi
  rw [mul_zero, mul_zero, hq1, hq2, hPsi0, hd2, abs_of_pos ha₂, div_self ha₂.ne'] at hPsi
  exact ⟨hPhi, hPsi⟩

/-- Verified counterexample for the swapped branch of Lemma 3.2 with fixed constants `(c₁, c₂)`
when `c₁ ≠ c₂`: on the flat marginally trapped product surface, there exist two canonical
principal parametrizations `z₁` and `z₁ ∘ Φ` on `Set.univ` with the same ordered constants
`(c₁, c₂)` at `(0, 0)` related by the swapped linear diffeomorphism
`Φ.symm (u, v) = (exp(c₁ - c₂) * v, exp(c₂ - c₁) * u)` with `|∂ū/∂v| = exp(c₁ - c₂) ≠ 1`,
refuting both literal unit-slope affine branches of Lemma 3.2. -/
theorem exists_canonical_swap_counterexample {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    ∃ (z₁ : ℝ × ℝ → Minkowski31) (Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      Φ.source = Set.univ ∧ Φ.target = Set.univ ∧
      ContDiffOn ℝ ∞ Φ Set.univ ∧ ContDiffOn ℝ ∞ Φ.symm Set.univ ∧
      Φ (0, 0) = (0, 0) ∧
      (∀ p : ℝ × ℝ, Φ.symm p = (Real.exp (c₁ - c₂) * p.2, Real.exp (c₂ - c₁) * p.1)) ∧
      IsCanonicalPrincipalParamOn z₁ Set.univ (0, 0) c₁ c₂ ∧
      IsCanonicalPrincipalParamOn (z₁ ∘ Φ) Set.univ (0, 0) c₁ c₂ ∧
      |partialV (fun p ↦ (Φ.symm p).1) (0, 0)| ≠ 1 ∧
      ¬ (∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∃ u₀ v₀ : ℝ,
          ∀ p : ℝ × ℝ, (Φ.symm p).1 = ε₁ * p.1 + u₀ ∧ (Φ.symm p).2 = ε₂ * p.2 + v₀) ∧
      ¬ (∃ ε₁ ∈ ({-1, 1} : Set ℝ), ∃ ε₂ ∈ ({-1, 1} : Set ℝ), ∃ u₀ v₀ : ℝ,
          ∀ p : ℝ × ℝ, (Φ.symm p).1 = ε₁ * p.2 + v₀ ∧ (Φ.symm p).2 = ε₂ * p.1 + u₀) := by
  obtain ⟨hprin0, hgen0, hPhi0, hPsi0⟩ := flatProdSurface_props
  set a₁ : ℝ := Real.sqrt 2 * Real.exp c₁
  set a₂ : ℝ := Real.sqrt 2 * Real.exp c₂
  let z₁ : ℝ × ℝ → Minkowski31 := fun q ↦ flatProdSurface (a₁⁻¹ * q.1, a₂⁻¹ * q.2)
  have hcan₁ : IsCanonicalPrincipalParamOn z₁ Set.univ (0, 0) c₁ c₂ :=
    isCanonical_linearScale hprin0 hgen0 (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.exp_pos c₁))
      (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.exp_pos c₂)) (hPhi0 c₁) (hPsi0 c₂)
  obtain ⟨hprin₁, hgen₁, _, hval₁⟩ := isCanonicalPrincipalParamOn_iff.mp hcan₁
  set e12 : ℝ := Real.exp (c₁ - c₂)
  set e21 : ℝ := Real.exp (c₂ - c₁)
  have he12_pos : 0 < e12 := Real.exp_pos _
  have he21_pos : 0 < e21 := Real.exp_pos _
  have he_mul : e12 * e21 = 1 := by
    dsimp only [e12, e21]
    rw [← Real.exp_add, show c₁ - c₂ + (c₂ - c₁) = 0 by ring, Real.exp_zero]
  have he_inv1 : e12⁻¹ = e21 := by field_simp [he12_pos.ne']; linarith
  have he_inv2 : e21⁻¹ = e12 := by field_simp [he21_pos.ne']; linarith
  let Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
    { toFun := fun q ↦ (e12 * q.2, e21 * q.1)
      invFun := fun p ↦ (e12 * p.2, e21 * p.1)
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ ↦ trivial
      map_target' := fun _ _ ↦ trivial
      left_inv' := fun q _ ↦ by
        ext <;> dsimp <;> rw [← mul_assoc]
        · rw [he_mul, one_mul]
        · rw [mul_comm e21 e12, he_mul, one_mul]
      right_inv' := fun p _ ↦ by
        ext <;> dsimp <;> rw [← mul_assoc]
        · rw [he_mul, one_mul]
        · rw [mul_comm e21 e12, he_mul, one_mul]
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := ((continuous_const.mul continuous_snd).prodMk
        (continuous_const.mul continuous_fst)).continuousOn
      continuousOn_invFun := ((continuous_const.mul continuous_snd).prodMk
        (continuous_const.mul continuous_fst)).continuousOn }
  have hΦs_eval : ∀ p : ℝ × ℝ, Φ.symm p = (e12 * p.2, e21 * p.1) := fun _ ↦ rfl
  have hcan₂ : IsCanonicalPrincipalParamOn (z₁ ∘ Φ) Set.univ (0, 0) c₁ c₂ := by
    have hsub : (Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ Set.univ := Set.subset_univ _
    have hfun : (z₁ ∘ Φ) = fun q ↦ swapSurface z₁ (e12⁻¹ * q.1, e21⁻¹ * q.2) := by
      funext q; change z₁ (e12 * q.2, e21 * q.1) = z₁ (e21⁻¹ * q.2, e12⁻¹ * q.1)
      rw [he_inv1, he_inv2]
    rw [hfun]
    refine isCanonical_linearScale (by simpa using isPrincipalParamOn_swap hprin₁)
      (by simpa using isGeneralTypeOn_swap hgen₁) he12_pos he21_pos (fun p ↦ ?_) (fun p ↦ ?_)
    · have hsw := canonPhi_swap hprin₁ hgen₁ convex_univ convex_univ hsub
        (p₀ := (0, 0)) ⟨Set.mem_univ _, Set.mem_univ _⟩ (q := p)
        ⟨Set.mem_univ _, Set.mem_univ _⟩ c₁ c₂
      rw [(hval₁ _ (Set.mem_univ _)).2, one_mul] at hsw
      exact hsw
    · have hsw := canonPsi_swap hprin₁ hgen₁ convex_univ convex_univ hsub
        (p₀ := (0, 0)) ⟨Set.mem_univ _, Set.mem_univ _⟩ (q := p)
        ⟨Set.mem_univ _, Set.mem_univ _⟩ c₁ c₂
      rw [(hval₁ _ (Set.mem_univ _)).1, one_mul] at hsw
      exact hsw
  have he12_ne1 : e12 ≠ 1 := fun h1 ↦
    hc (sub_eq_zero.mp (Real.exp_injective (h1.trans Real.exp_zero.symm)))
  have hpV : partialV (fun p ↦ (Φ.symm p).1) (0, 0) = e12 := by
    have hfun : (fun p ↦ (Φ.symm p).1) = fun p : ℝ × ℝ ↦ e12 * p.2 := funext fun _ ↦ rfl
    rw [hfun, partialV_def]; simp
  refine ⟨z₁, Φ, rfl, rfl,
    ((contDiff_const.mul contDiff_snd).prodMk (contDiff_const.mul contDiff_fst)).contDiffOn,
    ((contDiff_const.mul contDiff_snd).prodMk (contDiff_const.mul contDiff_fst)).contDiffOn,
    by simp [Φ], hΦs_eval, hcan₁, hcan₂, by rw [hpV, abs_of_pos he12_pos]; exact he12_ne1, ?_, ?_⟩
  · rintro ⟨ε₁, _, _, _, u₀, _, h⟩
    have h0 := (h (0, 0)).1; have h1 := (h (0, 1)).1
    rw [hΦs_eval] at h0 h1; dsimp at h0 h1
    exact he12_pos.ne' (by linarith)
  · rintro ⟨ε₁, hε₁, _, _, _, v₀, h⟩
    have h0 := (h (0, 0)).1; have h1 := (h (0, 1)).1
    rw [hΦs_eval] at h0 h1; dsimp at h0 h1
    have hε : e12 = ε₁ := by linarith
    rcases hε₁ with rfl | rfl
    · linarith
    · exact he12_ne1 hε

end SwapCounterexample

end Papers.arxiv_2605_08367
