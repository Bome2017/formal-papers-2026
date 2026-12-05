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

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2605_08367.BasicSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.ODE.Straightening

/-!
# Diffeomorphism Invariance and Local Existence of Principal Parameters

This module establishes the chart-free geometric foundation for Section 3 (Theorem 3.2, lines
318–320) of Miroslav Maksimović and Velichka
Milousheva, *"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"*
(`arXiv:2605.08367v1`), in Lean with standard Lean axioms on top of
`Papers.arxiv_2605_08367.BasicSystem`:

1. Smooth reparametrization invariance of spacelikeness, mean curvature vector $H$, the
   marginally trapped condition, conjugate null normal $n_2$, Gauss curvature $K$, squared
   shape-operator norm $\frac{1}{2}\mathrm{tr}(A_H^2)$ (`shapeMeanSq`), squared normal
   curvature $\varkappa^2$, and the general-type condition `IsGeneralTypeOn` under any $C^\infty$
   `OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)`.
2. Local existence of principal parameters (`exists_local_principalParam_of_isGeneralTypeOn`):
   every marginally trapped surface of general type locally admits a $C^\infty$ reparametrization
   into principal parameters (`IsPrincipalParamOn`) preserving `IsGeneralTypeOn`, proved via an
   explicit smooth $g$-orthonormal null-principal frame and double flow-box straightening
   (`TauCeti.exists_openPartialHomeomorph_fderiv_eq_const`).

## Main declarations

- `Papers.arxiv_2605_08367.IsSpacelikeSurfaceOn.comp_openPartialHomeomorph`
- `Papers.arxiv_2605_08367.meanCurvatureVec_comp_openPartialHomeomorph`
- `Papers.arxiv_2605_08367.IsMarginallyTrappedOn.comp_openPartialHomeomorph`
- `Papers.arxiv_2605_08367.conjugateNullNormal_comp_openPartialHomeomorph`
- `Papers.arxiv_2605_08367.gaussCurvature_comp_openPartialHomeomorph`
- `Papers.arxiv_2605_08367.shapeMeanSq_comp_openPartialHomeomorph`
- `Papers.arxiv_2605_08367.normalCurvature_sq_comp_openPartialHomeomorph`
- `Papers.arxiv_2605_08367.IsGeneralTypeOn.comp_openPartialHomeomorph`
- `Papers.arxiv_2605_08367.exists_local_principalParam_of_isGeneralTypeOn`

## Source correspondence

- `canpmts.tex`, Section 2 (lines 153–179) and Section 3
  (Theorem 3.2, lines 318–320):
  - Parameter independence of $H, n_2, K, \varkappa^2, \mu^2$ and `IsGeneralTypeOn`:
    `meanCurvatureVec_comp_openPartialHomeomorph`,
    `conjugateNullNormal_comp_openPartialHomeomorph`,
    `gaussCurvature_comp_openPartialHomeomorph`, `shapeMeanSq_comp_openPartialHomeomorph`,
    `normalCurvature_sq_comp_openPartialHomeomorph`,
    `IsGeneralTypeOn.comp_openPartialHomeomorph`
  - Local existence of principal parameters for marginally trapped surfaces with $A_H \neq 0$:
    `exists_local_principalParam_of_isGeneralTypeOn`

## Formalization Notes

None in the local existence of principal parameters or diffeomorphism invariance of curvature
invariants.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2605_08367

section DiffeomorphismInvariance

private lemma hasFDerivAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D)
    {p : ℝ × ℝ} (hp : p ∈ D) : HasFDerivAt f (fderiv ℝ f p) p :=
  ((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt

private lemma fderiv_symm_comp_fderiv {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    (fderiv ℝ Φ.symm (Φ q)).comp (fderiv ℝ Φ q) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have h1 := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  have h2 := hasFDerivAt_of_contDiffOn hΦs Φ.open_target (Φ.map_source hq)
  have hid : Φ.symm ∘ Φ =ᶠ[𝓝 q] id := by
    filter_upwards [Φ.open_source.mem_nhds hq] with x hx using Φ.left_inv hx
  exact ((h2.comp q h1).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id q)

private lemma fderiv_comp_fderiv_symm {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    (fderiv ℝ Φ q).comp (fderiv ℝ Φ.symm (Φ q)) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have h1 := hasFDerivAt_of_contDiffOn hΦs Φ.open_target (Φ.map_source hq)
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ q) (Φ.symm (Φ q)) := by
    rw [Φ.left_inv hq]; exact hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  have hid : Φ ∘ Φ.symm =ᶠ[𝓝 (Φ q)] id := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hq)] with y hy using Φ.right_inv hy
  exact ((h2.comp (Φ q) h1).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (Φ q))

private lemma jacobianDet_ne_zero {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    (partialU Φ q).1 * (partialV Φ q).2 - (partialU Φ q).2 * (partialV Φ q).1 ≠ 0 := by
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  have hML := fderiv_symm_comp_fderiv hΦ hΦs hq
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
  have h3 : ((1 : ℝ), (0 : ℝ)) = (0, 0) :=
    hinj (1, 0) (by rw [hL, hu1, hu2, hv1, hv2]; ext <;> simp)
  exact one_ne_zero (congr_arg Prod.fst h3)

private lemma partialU_comp_openPartialHomeomorph {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    partialU (f ∘ Φ) q =
      (partialU Φ q).1 • partialU f (Φ q) + (partialU Φ q).2 • partialV f (Φ q) := by
  have hf_at := hasFDerivAt_of_contDiffOn hf hD (hsub (Φ.map_source hq))
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  rw [partialU_eq_of_hasFDerivAt (hf_at.comp q hΦ_at), ContinuousLinearMap.comp_apply,
    ← partialU_eq_of_hasFDerivAt hΦ_at, hasFDerivAt_apply_eq_partialU_add_partialV hf_at]

private lemma partialV_comp_openPartialHomeomorph {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ × ℝ → F} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    partialV (f ∘ Φ) q =
      (partialV Φ q).1 • partialU f (Φ q) + (partialV Φ q).2 • partialV f (Φ q) := by
  have hf_at := hasFDerivAt_of_contDiffOn hf hD (hsub (Φ.map_source hq))
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  rw [partialV_eq_of_hasFDerivAt (hf_at.comp q hΦ_at), ContinuousLinearMap.comp_apply,
    ← partialV_eq_of_hasFDerivAt hΦ_at, hasFDerivAt_apply_eq_partialU_add_partialV hf_at]

private lemma partialU_comp_eq_tangentEmbed {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    partialU (z ∘ Φ) q = tangentEmbed z (Φ q) (partialU Φ q) :=
  partialU_comp_openPartialHomeomorph hz.contDiffOn hz.isOpen hΦ hsub hq

private lemma partialV_comp_eq_tangentEmbed {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    partialV (z ∘ Φ) q = tangentEmbed z (Φ q) (partialV Φ q) :=
  partialV_comp_openPartialHomeomorph hz.contDiffOn hz.isOpen hΦ hsub hq

private lemma tangentEmbed_comp_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source)
    (X : ℝ × ℝ) :
    tangentEmbed (z ∘ Φ) q X = tangentEmbed z (Φ q) (fderiv ℝ Φ q X) := by
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  rw [tangentEmbed_def, partialU_comp_eq_tangentEmbed hz hΦ hsub hq,
    partialV_comp_eq_tangentEmbed hz hΦ hsub hq, hasFDerivAt_apply_eq_partialU_add_partialV hΦ_at]
  ext i; simp only [tangentEmbed_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]; ring

private lemma firstFund_comp_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    firstFundE (z ∘ Φ) q =
      (partialU Φ q).1 ^ 2 * firstFundE z (Φ q) +
        2 * (partialU Φ q).1 * (partialU Φ q).2 * firstFundF z (Φ q) +
        (partialU Φ q).2 ^ 2 * firstFundG z (Φ q) ∧
    firstFundF (z ∘ Φ) q =
      (partialU Φ q).1 * (partialV Φ q).1 * firstFundE z (Φ q) +
        ((partialU Φ q).1 * (partialV Φ q).2 + (partialU Φ q).2 * (partialV Φ q).1) *
          firstFundF z (Φ q) +
        (partialU Φ q).2 * (partialV Φ q).2 * firstFundG z (Φ q) ∧
    firstFundG (z ∘ Φ) q =
      (partialV Φ q).1 ^ 2 * firstFundE z (Φ q) +
        2 * (partialV Φ q).1 * (partialV Φ q).2 * firstFundF z (Φ q) +
        (partialV Φ q).2 ^ 2 * firstFundG z (Φ q) ∧
    firstFundDisc (z ∘ Φ) q =
      ((partialU Φ q).1 * (partialV Φ q).2 - (partialU Φ q).2 * (partialV Φ q).1) ^ 2 *
        firstFundDisc z (Φ q) := by
  have hE : firstFundE (z ∘ Φ) q =
      (partialU Φ q).1 ^ 2 * firstFundE z (Φ q) +
        2 * (partialU Φ q).1 * (partialU Φ q).2 * firstFundF z (Φ q) +
        (partialU Φ q).2 ^ 2 * firstFundG z (Φ q) := by
    rw [firstFundE_def, partialU_comp_eq_tangentEmbed hz hΦ hsub hq, minkowski31Inner_tangentEmbed]
    ring
  have hF : firstFundF (z ∘ Φ) q =
      (partialU Φ q).1 * (partialV Φ q).1 * firstFundE z (Φ q) +
        ((partialU Φ q).1 * (partialV Φ q).2 + (partialU Φ q).2 * (partialV Φ q).1) *
          firstFundF z (Φ q) +
        (partialU Φ q).2 * (partialV Φ q).2 * firstFundG z (Φ q) := by
    rw [firstFundF_def, partialU_comp_eq_tangentEmbed hz hΦ hsub hq,
      partialV_comp_eq_tangentEmbed hz hΦ hsub hq, minkowski31Inner_tangentEmbed]
  have hG : firstFundG (z ∘ Φ) q =
      (partialV Φ q).1 ^ 2 * firstFundE z (Φ q) +
        2 * (partialV Φ q).1 * (partialV Φ q).2 * firstFundF z (Φ q) +
        (partialV Φ q).2 ^ 2 * firstFundG z (Φ q) := by
    rw [firstFundG_def, partialV_comp_eq_tangentEmbed hz hΦ hsub hq, minkowski31Inner_tangentEmbed]
    ring
  exact ⟨hE, hF, hG, by rw [firstFundDisc_def, firstFundDisc_def, hE, hF, hG]; ring⟩

/-- Spacelikeness is preserved under smooth local diffeomorphism reparametrizations `z ∘ Φ`. -/
theorem IsSpacelikeSurfaceOn.comp_openPartialHomeomorph {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hsub : Φ.target ⊆ D) :
    IsSpacelikeSurfaceOn (z ∘ Φ) Φ.source := by
  refine ⟨Φ.open_source, hz.contDiffOn.comp hΦ fun q hq ↦ hsub (Φ.map_source hq), fun q hq ↦ ?_⟩
  have hdet := jacobianDet_ne_zero hΦ hΦs hq
  have hp : Φ q ∈ D := hsub (Φ.map_source hq)
  have hu_ne : partialU Φ q ≠ 0 := fun h0 ↦ hdet (by rw [h0]; simp)
  refine ⟨?_, ?_⟩
  · rw [firstFundE_def, partialU_comp_eq_tangentEmbed hz hΦ hsub hq]
    exact hz.minkowski31Inner_tangentEmbed_pos hp hu_ne
  · rw [(firstFund_comp_eq hz hΦ hsub hq).2.2.2]
    exact mul_pos (sq_pos_of_ne_zero hdet) (hz.firstFundDisc_pos hp)

private lemma tangentSubspace_comp_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    tangentSubspace (z ∘ Φ) q = tangentSubspace z (Φ q) := by
  ext v
  rw [mem_tangentSubspace_iff_exists_tangentEmbed, mem_tangentSubspace_iff_exists_tangentEmbed]
  have hLM := fderiv_comp_fderiv_symm hΦ hΦs hq
  constructor
  · rintro ⟨X, rfl⟩; exact ⟨fderiv ℝ Φ q X, (tangentEmbed_comp_eq hz hΦ hsub hq X).symm⟩
  · rintro ⟨Y, rfl⟩
    refine ⟨fderiv ℝ Φ.symm (Φ q) Y, ?_⟩
    rw [tangentEmbed_comp_eq hz hΦ hsub hq]
    have hY : fderiv ℝ Φ q (fderiv ℝ Φ.symm (Φ q) Y) = Y := by
      simpa [ContinuousLinearMap.comp_apply] using
        congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L Y) hLM
    rw [hY]

private lemma normalSubspace_comp_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    normalSubspace (z ∘ Φ) q = normalSubspace z (Φ q) := by
  have ht := tangentSubspace_comp_eq hz hΦ hΦs hsub hq
  have hmem : ∀ z' p' w, (∀ v ∈ tangentSubspace z' p', minkowski31Inner w v = 0) →
      w ∈ normalSubspace z' p' := fun z' p' w horth ↦
    ⟨horth _ (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z' p' (1, 0)),
     horth _ (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z' p' (0, 1))⟩
  ext w; constructor
  · intro hw; exact hmem _ _ w fun v hv ↦ by
      rw [minkowski31Inner_comm]; exact minkowski31Inner_tangent_normal_eq_zero (ht.symm ▸ hv) hw
  · intro hw; exact hmem _ _ w fun v hv ↦ by
      rw [minkowski31Inner_comm]; exact minkowski31Inner_tangent_normal_eq_zero (ht ▸ hv) hw

private lemma normalProj_comp_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) (w : Minkowski31) :
    normalProj (z ∘ Φ) q w = normalProj z (Φ q) w := by
  have hΔ' := (hz.comp_openPartialHomeomorph hΦ hΦs hsub).firstFundDisc_ne_zero hq
  have hΔ := hz.firstFundDisc_ne_zero (hsub (Φ.map_source hq))
  have ht := tangentSubspace_comp_eq hz hΦ hΦs hsub hq
  have hn := normalSubspace_comp_eq hz hΦ hΦs hsub hq
  conv_lhs => rw [← tangentProj_add_normalProj z (Φ q) w]
  rw [map_add,
    normalProj_eq_zero_of_mem_tangentSubspace hΔ'
      (ht.symm ▸ tangentProj_mem_tangentSubspace z (Φ q) w),
    zero_add,
    normalProj_eq_self_of_mem_normalSubspace (hn.symm ▸ normalProj_mem_normalSubspace hΔ w)]

private lemma normalProj_partialU_tangentEmbed_comp {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {A : ℝ × ℝ → ℝ × ℝ}
    (hz : IsSpacelikeSurfaceOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hsub : Φ.target ⊆ D)
    (hA : ContDiffOn ℝ ∞ A Φ.source) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    normalProj z (Φ q) (partialU (fun q' ↦ tangentEmbed z (Φ q') (A q')) q) =
      secondFundForm z (Φ q) (partialU Φ q) (A q) := by
  have hp := hsub (Φ.map_source hq)
  have hΔ := hz.firstFundDisc_ne_zero hp
  have hd1 := differentiableAt_sliceU_of_contDiffOn
    (show ContDiffOn ℝ ∞ (fun q' ↦ (A q').1) Φ.source from contDiff_fst.comp_contDiffOn hA)
    Φ.open_source hq
  have hd2 := differentiableAt_sliceU_of_contDiffOn
    (show ContDiffOn ℝ ∞ (fun q' ↦ (A q').2) Φ.source from contDiff_snd.comp_contDiffOn hA)
    Φ.open_source hq
  have hdzU := differentiableAt_sliceU_of_contDiffOn
    (hz.contDiffOn_partialU.comp hΦ fun q' hq' ↦ hsub (Φ.map_source hq')) Φ.open_source hq
  have hdzV := differentiableAt_sliceU_of_contDiffOn
    (hz.contDiffOn_partialV.comp hΦ fun q' hq' ↦ hsub (Φ.map_source hq')) Φ.open_source hq
  have hpU : partialU (fun q' ↦ tangentEmbed z (Φ q') (A q')) q =
      partialU (fun q' ↦ (A q').1) q • partialU z (Φ q) + (A q).1 • partialU (partialU z ∘ Φ) q +
      (partialU (fun q' ↦ (A q').2) q • partialV z (Φ q) +
        (A q).2 • partialU (partialV z ∘ Φ) q) := by
    simp only [tangentEmbed_def]
    change partialU
      (fun q' ↦ (A q').1 • (partialU z ∘ Φ) q' + (A q').2 • (partialV z ∘ Φ) q') q = _
    rw [partialU_add (hd1.smul hdzU) (hd2.smul hdzV),
      partialU_smul hd1 hdzU, partialU_smul hd2 hdzV]
    rfl
  have hnU : normalProj z (Φ q) (partialU z (Φ q)) = 0 :=
    normalProj_eq_zero_of_mem_tangentSubspace hΔ
      (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z (Φ q) (1, 0))
  have hnV : normalProj z (Φ q) (partialV z (Φ q)) = 0 :=
    normalProj_eq_zero_of_mem_tangentSubspace hΔ
      (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z (Φ q) (0, 1))
  rw [hpU, partialU_comp_openPartialHomeomorph hz.contDiffOn_partialU hz.isOpen hΦ hsub hq,
    partialU_comp_openPartialHomeomorph hz.contDiffOn_partialV hz.isOpen hΦ hsub hq,
    (partialU_partialV_eq_partialV_partialU hz.contDiffOn hz.isOpen hp).symm]
  simp only [map_add, map_smul, hnU, hnV, smul_zero, zero_add, secondFundForm_def]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma normalProj_partialV_tangentEmbed_comp {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {A : ℝ × ℝ → ℝ × ℝ}
    (hz : IsSpacelikeSurfaceOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hsub : Φ.target ⊆ D)
    (hA : ContDiffOn ℝ ∞ A Φ.source) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    normalProj z (Φ q) (partialV (fun q' ↦ tangentEmbed z (Φ q') (A q')) q) =
      secondFundForm z (Φ q) (partialV Φ q) (A q) := by
  have hp := hsub (Φ.map_source hq)
  have hΔ := hz.firstFundDisc_ne_zero hp
  have hd1 := differentiableAt_sliceV_of_contDiffOn
    (show ContDiffOn ℝ ∞ (fun q' ↦ (A q').1) Φ.source from contDiff_fst.comp_contDiffOn hA)
    Φ.open_source hq
  have hd2 := differentiableAt_sliceV_of_contDiffOn
    (show ContDiffOn ℝ ∞ (fun q' ↦ (A q').2) Φ.source from contDiff_snd.comp_contDiffOn hA)
    Φ.open_source hq
  have hdzU := differentiableAt_sliceV_of_contDiffOn
    (hz.contDiffOn_partialU.comp hΦ fun q' hq' ↦ hsub (Φ.map_source hq')) Φ.open_source hq
  have hdzV := differentiableAt_sliceV_of_contDiffOn
    (hz.contDiffOn_partialV.comp hΦ fun q' hq' ↦ hsub (Φ.map_source hq')) Φ.open_source hq
  have hpV : partialV (fun q' ↦ tangentEmbed z (Φ q') (A q')) q =
      partialV (fun q' ↦ (A q').1) q • partialU z (Φ q) + (A q).1 • partialV (partialU z ∘ Φ) q +
      (partialV (fun q' ↦ (A q').2) q • partialV z (Φ q) +
        (A q).2 • partialV (partialV z ∘ Φ) q) := by
    simp only [tangentEmbed_def]
    change partialV
      (fun q' ↦ (A q').1 • (partialU z ∘ Φ) q' + (A q').2 • (partialV z ∘ Φ) q') q = _
    rw [partialV_add (hd1.smul hdzU) (hd2.smul hdzV),
      partialV_smul hd1 hdzU, partialV_smul hd2 hdzV]
    rfl
  have hnU : normalProj z (Φ q) (partialU z (Φ q)) = 0 :=
    normalProj_eq_zero_of_mem_tangentSubspace hΔ
      (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z (Φ q) (1, 0))
  have hnV : normalProj z (Φ q) (partialV z (Φ q)) = 0 :=
    normalProj_eq_zero_of_mem_tangentSubspace hΔ
      (by simpa [tangentEmbed_def] using tangentEmbed_mem_tangentSubspace z (Φ q) (0, 1))
  rw [hpV, partialV_comp_openPartialHomeomorph hz.contDiffOn_partialU hz.isOpen hΦ hsub hq,
    partialV_comp_openPartialHomeomorph hz.contDiffOn_partialV hz.isOpen hΦ hsub hq,
    (partialU_partialV_eq_partialV_partialU hz.contDiffOn hz.isOpen hp).symm]
  simp only [map_add, map_smul, hnU, hnV, smul_zero, zero_add, secondFundForm_def]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma secondFundForm_comp_basis {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    secondFundForm (z ∘ Φ) q (1, 0) (1, 0) =
      secondFundForm z (Φ q) (partialU Φ q) (partialU Φ q) ∧
    secondFundForm (z ∘ Φ) q (1, 0) (0, 1) =
      secondFundForm z (Φ q) (partialU Φ q) (partialV Φ q) ∧
    secondFundForm (z ∘ Φ) q (0, 1) (0, 1) =
      secondFundForm z (Φ q) (partialV Φ q) (partialV Φ q) := by
  have heqU : partialU (z ∘ Φ) =ᶠ[𝓝 q] fun q' ↦ tangentEmbed z (Φ q') (partialU Φ q') := by
    filter_upwards [Φ.open_source.mem_nhds hq] with q' hq'
    exact partialU_comp_eq_tangentEmbed hz hΦ hsub hq'
  have heqV : partialV (z ∘ Φ) =ᶠ[𝓝 q] fun q' ↦ tangentEmbed z (Φ q') (partialV Φ q') := by
    filter_upwards [Φ.open_source.mem_nhds hq] with q' hq'
    exact partialV_comp_eq_tangentEmbed hz hΦ hsub hq'
  refine ⟨?_, ?_, ?_⟩
  · simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_smul, one_smul]
    rw [normalProj_comp_eq hz hΦ hΦs hsub hq, EventuallyEq.partialU_eq heqU]
    exact normalProj_partialU_tangentEmbed_comp hz hΦ hsub (ContDiffOn.partialU hΦ Φ.open_source) hq
  · simp only [secondFundForm_def, mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul]
    rw [normalProj_comp_eq hz hΦ hΦs hsub hq, EventuallyEq.partialU_eq heqV]
    exact normalProj_partialU_tangentEmbed_comp hz hΦ hsub (ContDiffOn.partialV hΦ Φ.open_source) hq
  · simp only [secondFundForm_def, mul_one, mul_zero, zero_add, zero_smul, one_smul]
    rw [normalProj_comp_eq hz hΦ hΦs hsub hq, EventuallyEq.partialV_eq heqV]
    exact normalProj_partialV_tangentEmbed_comp hz hΦ hsub (ContDiffOn.partialV hΦ Φ.open_source) hq

private lemma secondFundForm_comp_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) (X Y : ℝ × ℝ) :
    secondFundForm (z ∘ Φ) q X Y = secondFundForm z (Φ q) (fderiv ℝ Φ q X) (fderiv ℝ Φ q Y) := by
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  have hb := secondFundForm_comp_basis hz hΦ hΦs hsub hq
  rw [secondFundForm_expand (z ∘ Φ) q X Y, hb.1, hb.2.1, hb.2.2,
    hasFDerivAt_apply_eq_partialU_add_partialV hΦ_at,
    hasFDerivAt_apply_eq_partialU_add_partialV hΦ_at]
  simp only [secondFundForm_add_left, secondFundForm_add_right, secondFundForm_smul_left,
    secondFundForm_smul_right, secondFundForm_symm z (Φ q) (partialV Φ q) (partialU Φ q)]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma shapeOpAt_comp_eq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hz : IsSpacelikeSurfaceOn z D)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hsub : Φ.target ⊆ D) {q : ℝ × ℝ} (hq : q ∈ Φ.source) (ξ₀ : Minkowski31) (X : ℝ × ℝ) :
    shapeOpAt (z ∘ Φ) q ξ₀ X = shapeOpAt z (Φ q) ξ₀ (fderiv ℝ Φ q X) := by
  have hp := hsub (Φ.map_source hq)
  have hΔ := hz.firstFundDisc_ne_zero hp
  have hΔ' := (hz.comp_openPartialHomeomorph hΦ hΦs hsub).firstFundDisc_ne_zero hq
  have ht := tangentSubspace_comp_eq hz hΦ hΦs hsub hq
  have hLM := fderiv_comp_fderiv_symm hΦ hΦs hq
  set v := shapeOpAt (z ∘ Φ) q ξ₀ X - shapeOpAt z (Φ q) ξ₀ (fderiv ℝ Φ q X)
  have hv_mem : v ∈ tangentSubspace z (Φ q) :=
    Submodule.sub_mem _ (ht ▸ shapeOpAt_mem_tangentSubspace (z ∘ Φ) q ξ₀ X)
      (shapeOpAt_mem_tangentSubspace z (Φ q) ξ₀ (fderiv ℝ Φ q X))
  by_contra hne
  have hpos := hz.minkowski31Inner_pos_of_mem_tangentSubspace hp hv_mem (sub_ne_zero.mpr hne)
  rcases (mem_tangentSubspace_iff_exists_tangentEmbed z (Φ q) v).mp hv_mem with ⟨Y, hY⟩
  set Y' := fderiv ℝ Φ.symm (Φ q) Y
  have hLY' : fderiv ℝ Φ q Y' = Y := by
    simpa [Y', ContinuousLinearMap.comp_apply] using
      congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L Y) hLM
  have h0 : minkowski31Inner v (tangentEmbed z (Φ q) Y) = 0 := by
    rw [minkowski31Inner_sub_left, ← hLY', ← tangentEmbed_comp_eq hz hΦ hsub hq Y',
      minkowski31Inner_shapeOpAt_tangentEmbed hΔ', tangentEmbed_comp_eq hz hΦ hsub hq Y',
      minkowski31Inner_shapeOpAt_tangentEmbed hΔ,
      secondFundForm_comp_eq hz hΦ hΦs hsub hq X Y', sub_self]
  rw [hY] at h0; exact hpos.ne' h0

private lemma shapeOpAt_expand (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (ξ₀ : Minkowski31)
    (X : ℝ × ℝ) :
    shapeOpAt z p ξ₀ X =
      X.1 • shapeOpAt z p ξ₀ (1, 0) + X.2 • shapeOpAt z p ξ₀ (0, 1) := by
  have hX : X = X.1 • (1, 0) + X.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hX]
  simp only [shapeOpAt_def, secondFundForm_add_left, secondFundForm_smul_left,
    minkowski31Inner_add_left, minkowski31Inner_smul_left]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Diffeomorphism invariance of the mean curvature vector field $H$. -/
theorem meanCurvatureVec_comp_openPartialHomeomorph {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hsub : Φ.target ⊆ D)
    {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    meanCurvatureVec (z ∘ Φ) q = meanCurvatureVec z (Φ q) := by
  have hΔ := hz.firstFundDisc_ne_zero (hsub (Φ.map_source hq))
  have hdet := jacobianDet_ne_zero hΦ hΦs hq
  have hff := firstFund_comp_eq hz hΦ hsub hq
  have hsf := secondFundForm_comp_basis hz hΦ hΦs hsub hq
  rw [meanCurvatureVec_def, meanCurvatureVec_def, hff.1, hff.2.1, hff.2.2.1, hff.2.2.2,
    hsf.1, hsf.2.1, hsf.2.2, secondFundForm_expand z (Φ q) (partialU Φ q) (partialU Φ q),
    secondFundForm_expand z (Φ q) (partialU Φ q) (partialV Φ q),
    secondFundForm_expand z (Φ q) (partialV Φ q) (partialV Φ q)]
  ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hΔ, hdet]; ring

/-- The marginally trapped condition is preserved under smooth local diffeomorphisms. -/
theorem IsMarginallyTrappedOn.comp_openPartialHomeomorph {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hsub : Φ.target ⊆ D) :
    IsMarginallyTrappedOn (z ∘ Φ) Φ.source := by
  refine ⟨hz.1.comp_openPartialHomeomorph hΦ hΦs hsub, fun q hq ↦ ?_⟩
  rw [meanCurvatureVec_comp_openPartialHomeomorph hz.1 hΦ hΦs hsub hq]
  exact hz.2 (Φ q) (hsub (Φ.map_source hq))

/-- Diffeomorphism invariance of the canonical conjugate null normal $n_2$. -/
theorem conjugateNullNormal_comp_openPartialHomeomorph {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hsub : Φ.target ⊆ D)
    {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    conjugateNullNormal (z ∘ Φ) q = conjugateNullNormal z (Φ q) := by
  rw [conjugateNullNormal_def, conjugateNullNormal_def,
    meanCurvatureVec_comp_openPartialHomeomorph hz.1 hΦ hΦs hsub hq,
    normalProj_comp_eq hz.1 hΦ hΦs hsub hq]

/-- Diffeomorphism invariance of the Gauss curvature $K$. -/
theorem gaussCurvature_comp_openPartialHomeomorph {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hsub : Φ.target ⊆ D)
    {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    gaussCurvature (z ∘ Φ) q = gaussCurvature z (Φ q) := by
  have hΔ := hz.firstFundDisc_ne_zero (hsub (Φ.map_source hq))
  have hdet := jacobianDet_ne_zero hΦ hΦs hq
  have hff := firstFund_comp_eq hz hΦ hsub hq
  have hsf := secondFundForm_comp_basis hz hΦ hΦs hsub hq
  rw [gaussCurvature_def, gaussCurvature_def, hff.2.2.2, hsf.1, hsf.2.1, hsf.2.2,
    secondFundForm_expand z (Φ q) (partialU Φ q) (partialU Φ q),
    secondFundForm_expand z (Φ q) (partialU Φ q) (partialV Φ q),
    secondFundForm_expand z (Φ q) (partialV Φ q) (partialV Φ q)]
  set s11 := secondFundForm z (Φ q) (1, 0) (1, 0)
  set s12 := secondFundForm z (Φ q) (1, 0) (0, 1)
  set s22 := secondFundForm z (Φ q) (0, 1) (0, 1)
  simp only [minkowski31Inner_add_left, minkowski31Inner_add_right,
    minkowski31Inner_smul_left, minkowski31Inner_smul_right,
    minkowski31Inner_comm s12 s11, minkowski31Inner_comm s22 s11, minkowski31Inner_comm s22 s12]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hdet) hΔ) hΔ]
  ring

private lemma trace_sq_congruence (a b c d E F G h11 h12 h22 : ℝ) :
    let E' := a ^ 2 * E + 2 * a * c * F + c ^ 2 * G
    let F' := a * b * E + (a * d + c * b) * F + c * d * G
    let G' := b ^ 2 * E + 2 * b * d * F + d ^ 2 * G
    let h11' := a ^ 2 * h11 + 2 * a * c * h12 + c ^ 2 * h22
    let h12' := a * b * h11 + (a * d + c * b) * h12 + c * d * h22
    let h22' := b ^ 2 * h11 + 2 * b * d * h12 + d ^ 2 * h22
    (G' * h11' - F' * h12') ^ 2 + 2 * (G' * h12' - F' * h22') * (-F' * h11' + E' * h12') +
      (-F' * h12' + E' * h22') ^ 2 =
    (a * d - c * b) ^ 4 *
      ((G * h11 - F * h12) ^ 2 + 2 * (G * h12 - F * h22) * (-F * h11 + E * h12) +
        (-F * h12 + E * h22) ^ 2) := by
  intro E' F' G' h11' h12' h22'
  set A11 := G * h11 - F * h12; set A12 := G * h12 - F * h22
  set A21 := -F * h11 + E * h12; set A22 := -F * h12 + E * h22
  set det := a * d - c * b
  have h1 : G' * h11' - F' * h12' =
      det * (d * (A11 * a + A12 * c) - b * (A21 * a + A22 * c)) := by
    dsimp only [E', F', G', h11', h12', h22', A11, A12, A21, A22, det]; ring
  have h2 : G' * h12' - F' * h22' =
      det * (d * (A11 * b + A12 * d) - b * (A21 * b + A22 * d)) := by
    dsimp only [E', F', G', h11', h12', h22', A11, A12, A21, A22, det]; ring
  have h3 : -F' * h11' + E' * h12' =
      det * (-c * (A11 * a + A12 * c) + a * (A21 * a + A22 * c)) := by
    dsimp only [E', F', G', h11', h12', h22', A11, A12, A21, A22, det]; ring
  have h4 : -F' * h12' + E' * h22' =
      det * (-c * (A11 * b + A12 * d) + a * (A21 * b + A22 * d)) := by
    dsimp only [E', F', G', h11', h12', h22', A11, A12, A21, A22, det]; ring
  rw [h1, h2, h3, h4]
  dsimp only [det]; ring

/-- Diffeomorphism invariance of the squared shape-operator norm `shapeMeanSq`. -/
theorem shapeMeanSq_comp_openPartialHomeomorph {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hsub : Φ.target ⊆ D)
    {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    shapeMeanSq (z ∘ Φ) q = shapeMeanSq z (Φ q) := by
  have hΔ := hz.1.firstFundDisc_ne_zero (hsub (Φ.map_source hq))
  have hdet := jacobianDet_ne_zero hΦ hΦs hq
  have hff := firstFund_comp_eq hz.1 hΦ hsub hq
  have hsf := secondFundForm_comp_basis hz.1 hΦ hΦs hsub hq
  have hH := meanCurvatureVec_comp_openPartialHomeomorph hz.1 hΦ hΦs hsub hq
  set a := (partialU Φ q).1; set c := (partialU Φ q).2
  set b := (partialV Φ q).1; set d := (partialV Φ q).2
  set H := meanCurvatureVec z (Φ q)
  set h11 := minkowski31Inner (secondFundForm z (Φ q) (1, 0) (1, 0)) H
  set h12 := minkowski31Inner (secondFundForm z (Φ q) (1, 0) (0, 1)) H
  set h22 := minkowski31Inner (secondFundForm z (Φ q) (0, 1) (0, 1)) H
  have hh11' : minkowski31Inner (secondFundForm (z ∘ Φ) q (1, 0) (1, 0)) H =
      a ^ 2 * h11 + 2 * a * c * h12 + c ^ 2 * h22 := by
    rw [hsf.1, secondFundForm_expand, minkowski31Inner_add_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left]; ring
  have hh12' : minkowski31Inner (secondFundForm (z ∘ Φ) q (1, 0) (0, 1)) H =
      a * b * h11 + (a * d + c * b) * h12 + c * d * h22 := by
    rw [hsf.2.1, secondFundForm_expand, minkowski31Inner_add_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left]
  have hh22' : minkowski31Inner (secondFundForm (z ∘ Φ) q (0, 1) (0, 1)) H =
      b ^ 2 * h11 + 2 * b * d * h12 + d ^ 2 * h22 := by
    rw [hsf.2.2, secondFundForm_expand, minkowski31Inner_add_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left]; ring
  rw [shapeMeanSq_def, shapeMeanSq_def]; dsimp only
  rw [hH, hh11', hh12', hh22', hff.1, hff.2.1, hff.2.2.1, hff.2.2.2]
  rw [trace_sq_congruence a b c d (firstFundE z (Φ q)) (firstFundF z (Φ q))
    (firstFundG z (Φ q)) h11 h12 h22]
  field_simp [hΔ, hdet]; dsimp only [h11, h12, h22, H]; ring

/-- Diffeomorphism invariance of the squared normal curvature $\varkappa^2$. -/
theorem normalCurvature_sq_comp_openPartialHomeomorph {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hsub : Φ.target ⊆ D)
    {q : ℝ × ℝ} (hq : q ∈ Φ.source) :
    normalCurvature (z ∘ Φ) q ^ 2 = normalCurvature z (Φ q) ^ 2 := by
  have hΔpos := hz.1.firstFundDisc_pos (hsub (Φ.map_source hq))
  have hdet := jacobianDet_ne_zero hΦ hΦs hq
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ Φ.open_source hq
  rw [normalCurvature_def, normalCurvature_def,
    meanCurvatureVec_comp_openPartialHomeomorph hz.1 hΦ hΦs hsub hq,
    conjugateNullNormal_comp_openPartialHomeomorph hz hΦ hΦs hsub hq,
    (firstFund_comp_eq hz.1 hΦ hsub hq).2.2.2]
  have h10 : fderiv ℝ Φ q (1, 0) = partialU Φ q := (partialU_eq_of_hasFDerivAt hΦ_at).symm
  have h01 : fderiv ℝ Φ q (0, 1) = partialV Φ q := (partialV_eq_of_hasFDerivAt hΦ_at).symm
  rw [shapeOpAt_comp_eq hz.1 hΦ hΦs hsub hq, shapeOpAt_comp_eq hz.1 hΦ hΦs hsub hq,
    shapeOpAt_comp_eq hz.1 hΦ hΦs hsub hq, shapeOpAt_comp_eq hz.1 hΦ hΦs hsub hq, h10, h01,
    shapeOpAt_expand z (Φ q) (meanCurvatureVec z (Φ q)) (partialU Φ q),
    shapeOpAt_expand z (Φ q) (meanCurvatureVec z (Φ q)) (partialV Φ q),
    shapeOpAt_expand z (Φ q) (conjugateNullNormal z (Φ q)) (partialU Φ q),
    shapeOpAt_expand z (Φ q) (conjugateNullNormal z (Φ q)) (partialV Φ q)]
  set u1 := shapeOpAt z (Φ q) (meanCurvatureVec z (Φ q)) (1, 0)
  set u2 := shapeOpAt z (Φ q) (meanCurvatureVec z (Φ q)) (0, 1)
  set w1 := shapeOpAt z (Φ q) (conjugateNullNormal z (Φ q)) (1, 0)
  set w2 := shapeOpAt z (Φ q) (conjugateNullNormal z (Φ q)) (0, 1)
  have hnum : minkowski31Inner ((partialU Φ q).1 • u1 + (partialU Φ q).2 • u2)
        ((partialV Φ q).1 • w1 + (partialV Φ q).2 • w2) -
      minkowski31Inner ((partialU Φ q).1 • w1 + (partialU Φ q).2 • w2)
        ((partialV Φ q).1 • u1 + (partialV Φ q).2 • u2) =
      ((partialU Φ q).1 * (partialV Φ q).2 - (partialU Φ q).2 * (partialV Φ q).1) *
        (minkowski31Inner u1 w2 - minkowski31Inner w1 u2) := by
    simp only [minkowski31Inner_add_left, minkowski31Inner_add_right,
      minkowski31Inner_smul_left, minkowski31Inner_smul_right,
      minkowski31Inner_comm w1 u1, minkowski31Inner_comm w2 u2,
      minkowski31Inner_comm u2 w1, minkowski31Inner_comm w2 u1]; ring
  rw [hnum, div_pow, div_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg _) hΔpos.le),
    Real.sq_sqrt hΔpos.le]
  field_simp [hΔpos.ne', hdet]

/-- The general-type condition is preserved under smooth local diffeomorphisms. -/
theorem IsGeneralTypeOn.comp_openPartialHomeomorph {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} {Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hz : IsGeneralTypeOn z D) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hsub : Φ.target ⊆ D) :
    IsGeneralTypeOn (z ∘ Φ) Φ.source := by
  refine ⟨hz.1.comp_openPartialHomeomorph hΦ hΦs hsub, fun q hq ↦ ?_⟩
  rw [shapeMeanSq_comp_openPartialHomeomorph hz.1 hΦ hΦs hsub hq,
    gaussCurvature_comp_openPartialHomeomorph hz.1.1 hΦ hΦs hsub hq,
    normalCurvature_sq_comp_openPartialHomeomorph hz.1 hΦ hΦs hsub hq]
  exact hz.2 (Φ q) (hsub (Φ.map_source hq))

end DiffeomorphismInvariance

section LocalPrincipalExistence

private noncomputable def orthFrameB1 (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((Real.sqrt (firstFundE z p))⁻¹, 0)

private noncomputable def orthFrameB2 (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-firstFundF z p / (Real.sqrt (firstFundE z p) * Real.sqrt (firstFundDisc z p)),
   Real.sqrt (firstFundE z p) / Real.sqrt (firstFundDisc z p))

private lemma contDiffOn_orthFrameB1 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (orthFrameB1 z) D :=
  (hz.contDiffOn_sqrt_firstFundE.inv fun _ hp ↦
    (Real.sqrt_pos.mpr (hz.firstFundE_pos hp)).ne').prodMk contDiffOn_const

private lemma contDiffOn_orthFrameB2 {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) : ContDiffOn ℝ ∞ (orthFrameB2 z) D := by
  have hsΔ : ContDiffOn ℝ ∞ (fun p ↦ Real.sqrt (firstFundDisc z p)) D :=
    hz.contDiffOn_firstFundDisc.sqrt fun _ hp ↦ hz.firstFundDisc_ne_zero hp
  exact (hz.contDiffOn_firstFundF.neg.div (hz.contDiffOn_sqrt_firstFundE.mul hsΔ) fun _ hp ↦
    mul_ne_zero (Real.sqrt_pos.mpr (hz.firstFundE_pos hp)).ne'
      (Real.sqrt_pos.mpr (hz.firstFundDisc_pos hp)).ne').prodMk
    (hz.contDiffOn_sqrt_firstFundE.div hsΔ fun _ hp ↦
      (Real.sqrt_pos.mpr (hz.firstFundDisc_pos hp)).ne')

private lemma orthFrame_orthonormal {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowski31Inner (tangentEmbed z p (orthFrameB1 z p))
      (tangentEmbed z p (orthFrameB1 z p)) = 1 ∧
    minkowski31Inner (tangentEmbed z p (orthFrameB2 z p))
      (tangentEmbed z p (orthFrameB2 z p)) = 1 ∧
    minkowski31Inner (tangentEmbed z p (orthFrameB1 z p))
      (tangentEmbed z p (orthFrameB2 z p)) = 0 := by
  have hE := hz.firstFundE_pos hp; have hΔ := hz.firstFundDisc_pos hp
  have hsE := (Real.sqrt_pos.mpr hE).ne'; have hsΔ := (Real.sqrt_pos.mpr hΔ).ne'
  have hE_sq : Real.sqrt (firstFundE z p) ^ 2 = firstFundE z p := Real.sq_sqrt hE.le
  have hΔ_sq : Real.sqrt (firstFundDisc z p) ^ 2 = firstFundDisc z p := Real.sq_sqrt hΔ.le
  have hE_4 : Real.sqrt (firstFundE z p) ^ 4 = firstFundE z p ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hE_sq]
  have hΔ_def : firstFundDisc z p = firstFundE z p * firstFundG z p - firstFundF z p ^ 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [minkowski31Inner_tangentEmbed]; dsimp [orthFrameB1]
    field_simp [hsE]; rw [hE_sq]; ring
  · rw [minkowski31Inner_tangentEmbed]; dsimp [orthFrameB2]
    field_simp [hsE, hsΔ]; ring_nf; rw [hE_4, hE_sq, hΔ_sq, hΔ_def]; ring
  · rw [minkowski31Inner_tangentEmbed]; dsimp [orthFrameB1, orthFrameB2]
    field_simp [hsE, hsΔ]; ring_nf; rw [hE_sq]; ring

private lemma orthFrame_span {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsSpacelikeSurfaceOn z D) {p : ℝ × ℝ} (hp : p ∈ D) (u : ℝ × ℝ) :
    u = (u.1 * Real.sqrt (firstFundE z p) +
          u.2 * firstFundF z p / Real.sqrt (firstFundE z p)) • orthFrameB1 z p +
        (u.2 * Real.sqrt (firstFundDisc z p) / Real.sqrt (firstFundE z p)) • orthFrameB2 z p := by
  have hsE := (Real.sqrt_pos.mpr (hz.firstFundE_pos hp)).ne'
  have hsΔ := (Real.sqrt_pos.mpr (hz.firstFundDisc_pos hp)).ne'
  ext <;> dsimp [orthFrameB1, orthFrameB2] <;> field_simp [hsE, hsΔ] <;> ring

private noncomputable def hForm (z : ℝ × ℝ → Minkowski31) (p X Y : ℝ × ℝ) : ℝ :=
  minkowski31Inner (secondFundForm z p X Y) (meanCurvatureVec z p)

private lemma contDiffOn_hForm {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    {X Y : ℝ × ℝ → ℝ × ℝ} (hz : IsSpacelikeSurfaceOn z D)
    (hX : ContDiffOn ℝ ∞ X D) (hY : ContDiffOn ℝ ∞ Y D) :
    ContDiffOn ℝ ∞ (fun p ↦ hForm z p (X p) (Y p)) D := by
  have h11 := ContDiffOn.minkowski31Inner (hz.contDiffOn_secondFundForm (1, 0) (1, 0))
    hz.contDiffOn_meanCurvatureVec
  have h12 := ContDiffOn.minkowski31Inner (hz.contDiffOn_secondFundForm (1, 0) (0, 1))
    hz.contDiffOn_meanCurvatureVec
  have h22 := ContDiffOn.minkowski31Inner (hz.contDiffOn_secondFundForm (0, 1) (0, 1))
    hz.contDiffOn_meanCurvatureVec
  have hX1 := contDiff_fst.comp_contDiffOn hX; have hX2 := contDiff_snd.comp_contDiffOn hX
  have hY1 := contDiff_fst.comp_contDiffOn hY; have hY2 := contDiff_snd.comp_contDiffOn hY
  refine ((((hX1.mul hY1).mul h11).add (((hX1.mul hY2).add (hX2.mul hY1)).mul h12)).add
    ((hX2.mul hY2).mul h22)).congr fun p _ ↦ ?_
  simp only [hForm, secondFundForm_expand z p (X p) (Y p),
    minkowski31Inner_add_left, minkowski31Inner_smul_left, Function.comp_apply]

private lemma hForm_orthFrame_trace_and_sq {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsMarginallyTrappedOn z D) {p : ℝ × ℝ} (hp : p ∈ D) :
    hForm z p (orthFrameB1 z p) (orthFrameB1 z p) +
      hForm z p (orthFrameB2 z p) (orthFrameB2 z p) = 0 ∧
    shapeMeanSq z p =
      hForm z p (orthFrameB1 z p) (orthFrameB1 z p) ^ 2 +
        hForm z p (orthFrameB1 z p) (orthFrameB2 z p) ^ 2 := by
  have ho := orthFrame_orthonormal hz.1 hp
  have htr := congr_arg (minkowski31Inner · (meanCurvatureVec z p))
    (meanCurvatureVec_eq_of_orthonormal ho.1 ho.2.1 ho.2.2)
  rw [(hz.2 p hp).2, minkowski31Inner_smul_left, minkowski31Inner_add_left] at htr
  have hsum : hForm z p (orthFrameB1 z p) (orthFrameB1 z p) +
      hForm z p (orthFrameB2 z p) (orthFrameB2 z p) = 0 := by
    simp only [hForm]; linarith
  refine ⟨hsum, ?_⟩
  have hE := hz.1.firstFundE_pos hp; have hΔ := hz.1.firstFundDisc_pos hp
  have hsE := (Real.sqrt_pos.mpr hE).ne'; have hsΔ := (Real.sqrt_pos.mpr hΔ).ne'
  have hE_sq : Real.sqrt (firstFundE z p) ^ 2 = firstFundE z p := Real.sq_sqrt hE.le
  have hΔ_sq : Real.sqrt (firstFundDisc z p) ^ 2 = firstFundDisc z p := Real.sq_sqrt hΔ.le
  have hΔ_def : firstFundDisc z p = firstFundE z p * firstFundG z p - firstFundF z p ^ 2 := rfl
  have ha : hForm z p (orthFrameB1 z p) (orthFrameB1 z p) =
      minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (meanCurvatureVec z p) /
        firstFundE z p := by
    rw [hForm, secondFundForm_expand, minkowski31Inner_add_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left]
    dsimp only [orthFrameB1]
    field_simp [hsE, hE.ne']; ring_nf; rw [hE_sq]
  have hb : hForm z p (orthFrameB1 z p) (orthFrameB2 z p) =
      (-firstFundF z p *
          minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (meanCurvatureVec z p) +
        firstFundE z p *
          minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (meanCurvatureVec z p)) /
        (firstFundE z p * Real.sqrt (firstFundDisc z p)) := by
    rw [hForm, secondFundForm_expand, minkowski31Inner_add_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left]
    dsimp only [orthFrameB1, orthFrameB2]
    field_simp [hsE, hsΔ, hE.ne']; ring_nf; rw [hE_sq]
  have hc : hForm z p (orthFrameB2 z p) (orthFrameB2 z p) =
      (firstFundF z p ^ 2 *
          minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (meanCurvatureVec z p) -
        2 * firstFundE z p * firstFundF z p *
          minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (meanCurvatureVec z p) +
        firstFundE z p ^ 2 *
          minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) (meanCurvatureVec z p)) /
        (firstFundE z p * firstFundDisc z p) := by
    rw [hForm, secondFundForm_expand, minkowski31Inner_add_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left]
    dsimp only [orthFrameB2]
    have hE_4 : Real.sqrt (firstFundE z p) ^ 4 = firstFundE z p ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hE_sq]
    field_simp [hsE, hsΔ, hE.ne', hΔ.ne']; ring_nf; rw [hE_4, hE_sq, hΔ_sq]; ring
  rw [ha, hc] at hsum
  set E := firstFundE z p; set F := firstFundF z p; set G := firstFundG z p
  set Δ := firstFundDisc z p
  set h11 := minkowski31Inner (secondFundForm z p (1, 0) (1, 0)) (meanCurvatureVec z p)
  set h12 := minkowski31Inner (secondFundForm z p (1, 0) (0, 1)) (meanCurvatureVec z p)
  set h22 := minkowski31Inner (secondFundForm z p (0, 1) (0, 1)) (meanCurvatureVec z p)
  have hT : G * h11 - 2 * F * h12 + E * h22 = 0 := by
    have hmul : E * Δ * (h11 / E + (F ^ 2 * h11 - 2 * E * F * h12 + E ^ 2 * h22) / (E * Δ)) =
        0 := by rw [hsum, mul_zero]
    have hsimp : E * Δ * (h11 / E + (F ^ 2 * h11 - 2 * E * F * h12 + E ^ 2 * h22) / (E * Δ)) =
        E * (G * h11 - 2 * F * h12 + E * h22) := by
      field_simp [hE.ne', hΔ.ne']; rw [hΔ_def]; ring
    rw [hsimp] at hmul; exact (mul_eq_zero.mp hmul).resolve_left hE.ne'
  have hh22 : h22 = (2 * F * h12 - G * h11) / E := by rw [eq_div_iff hE.ne']; linarith
  rw [shapeMeanSq_def, ha, hb]; dsimp only
  change ((G * h11 - F * h12) ^ 2 + 2 * (G * h12 - F * h22) * (-F * h11 + E * h12) +
    (-F * h12 + E * h22) ^ 2) / (2 * Δ ^ 2) =
    (h11 / E) ^ 2 + ((-F * h11 + E * h12) / (E * Real.sqrt Δ)) ^ 2
  rw [hh22]; field_simp [hE.ne', hΔ.ne', hsΔ]; rw [hΔ_sq, hΔ_def]; ring

private lemma exists_smooth_halfAngle {a b r : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (ha : ContDiffOn ℝ ∞ a D) (hb : ContDiffOn ℝ ∞ b D)
    (hr : ContDiffOn ℝ ∞ r D) (hr_pos : ∀ p ∈ D, 0 < r p)
    (hr_sq : ∀ p ∈ D, r p ^ 2 = a p ^ 2 + b p ^ 2) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    (hpos : 0 < r p₀ + b p₀) :
    ∃ (U : Set (ℝ × ℝ)) (x y : ℝ × ℝ → ℝ),
      IsOpen U ∧ p₀ ∈ U ∧ U ⊆ D ∧ ContDiffOn ℝ ∞ x U ∧ ContDiffOn ℝ ∞ y U ∧
      ∀ p ∈ U, x p ^ 2 + y p ^ 2 = 1 ∧ x p ^ 2 - y p ^ 2 = b p / r p ∧
        2 * x p * y p = a p / r p := by
  let U := D ∩ (fun p ↦ r p + b p) ⁻¹' Set.Ioi 0
  have hU_open : IsOpen U := (hr.add hb).continuousOn.isOpen_inter_preimage hD isOpen_Ioi
  have hU_sub : U ⊆ D := Set.inter_subset_left
  let x : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt ((r p + b p) / (2 * r p))
  let y : ℝ × ℝ → ℝ := fun p ↦ a p / Real.sqrt (2 * r p * (r p + b p))
  have h1_cd : ContDiffOn ℝ ∞ (fun p ↦ (r p + b p) / (2 * r p)) U :=
    ((hr.add hb).mono hU_sub).div ((contDiffOn_const (c := (2 : ℝ))).mul (hr.mono hU_sub))
      fun p hp ↦ mul_ne_zero two_ne_zero (hr_pos p hp.1).ne'
  have h2_cd : ContDiffOn ℝ ∞ (fun p ↦ 2 * r p * (r p + b p)) U :=
    ((contDiffOn_const (c := (2 : ℝ))).mul (hr.mono hU_sub)).mul ((hr.add hb).mono hU_sub)
  refine ⟨U, x, y, hU_open, ⟨hp₀, hpos⟩, hU_sub,
    h1_cd.sqrt fun p hp ↦ div_ne_zero (ne_of_gt hp.2)
      (mul_ne_zero two_ne_zero (hr_pos p hp.1).ne'),
    (ha.mono hU_sub).div (h2_cd.sqrt fun p hp ↦
      mul_ne_zero (mul_ne_zero two_ne_zero (hr_pos p hp.1).ne') (ne_of_gt hp.2))
      fun p hp ↦ (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos (hr_pos p hp.1)) hp.2)).ne',
    fun p hp ↦ ?_⟩
  have hrp := hr_pos p hp.1; have hrb : 0 < r p + b p := hp.2
  have hsq : a p ^ 2 = (r p - b p) * (r p + b p) := by linarith [hr_sq p hp.1]
  have hx2 : x p ^ 2 = (r p + b p) / (2 * r p) :=
    Real.sq_sqrt (div_nonneg hrb.le (mul_pos two_pos hrp).le)
  have hy2 : y p ^ 2 = (r p - b p) / (2 * r p) := by
    dsimp only [y]; rw [div_pow, Real.sq_sqrt (mul_pos (mul_pos two_pos hrp) hrb).le, hsq]
    field_simp [hrp.ne', hrb.ne']
  refine ⟨by rw [hx2, hy2]; field_simp [hrp.ne']; ring,
    by rw [hx2, hy2]; field_simp [hrp.ne']; ring, ?_⟩
  dsimp only [x, y]
  rw [Real.sqrt_div hrb.le, Real.sqrt_mul (mul_pos two_pos hrp).le]
  have hs2r := (Real.sqrt_pos.mpr (mul_pos two_pos hrp)).ne'
  have hsrb := (Real.sqrt_pos.mpr hrb).ne'
  field_simp [hrp.ne', hs2r, hsrb]; rw [Real.sq_sqrt (mul_pos two_pos hrp).le]

private lemma tangentEmbed_linComb (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ)
    (α β : ℝ) (X Y : ℝ × ℝ) :
    tangentEmbed z p (α • X + β • Y) = α • tangentEmbed z p X + β • tangentEmbed z p Y := by
  ext i; simp only [tangentEmbed_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]; ring

private lemma hForm_linComb (z : ℝ × ℝ → Minkowski31) (p : ℝ × ℝ) (α₁ β₁ α₂ β₂ : ℝ)
    (X Y : ℝ × ℝ) :
    hForm z p (α₁ • X + β₁ • Y) (α₂ • X + β₂ • Y) =
      (α₁ * α₂) * hForm z p X X + (α₁ * β₂ + β₁ * α₂) * hForm z p X Y +
        (β₁ * β₂) * hForm z p Y Y := by
  simp only [hForm, secondFundForm_add_left, secondFundForm_add_right, secondFundForm_smul_left,
    secondFundForm_smul_right, minkowski31Inner_add_left, minkowski31Inner_smul_left,
    secondFundForm_symm z p Y X]; ring

private lemma exists_smooth_nullPrincipal_frame {z : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)}
    (hz : IsGeneralTypeOn z D) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D) :
    ∃ (U : Set (ℝ × ℝ)) (W₁ W₂ : ℝ × ℝ → ℝ × ℝ),
      IsOpen U ∧ p₀ ∈ U ∧ U ⊆ D ∧ ContDiffOn ℝ ∞ W₁ U ∧ ContDiffOn ℝ ∞ W₂ U ∧
      ∀ p ∈ U,
        minkowski31Inner (tangentEmbed z p (W₁ p)) (tangentEmbed z p (W₁ p)) = 1 ∧
        minkowski31Inner (tangentEmbed z p (W₂ p)) (tangentEmbed z p (W₂ p)) = 1 ∧
        minkowski31Inner (tangentEmbed z p (W₁ p)) (tangentEmbed z p (W₂ p)) = 0 ∧
        hForm z p (W₁ p) (W₁ p) = 0 ∧
        hForm z p (W₂ p) (W₂ p) = 0 ∧
        hForm z p (W₁ p) (W₂ p) ≠ 0 ∧
        ∀ u : ℝ × ℝ, ∃ c₁ c₂ : ℝ, u = c₁ • W₁ p + c₂ • W₂ p := by
  have hS := hz.1.1
  let a : ℝ × ℝ → ℝ := fun p ↦ hForm z p (orthFrameB1 z p) (orthFrameB1 z p)
  let b : ℝ × ℝ → ℝ := fun p ↦ hForm z p (orthFrameB1 z p) (orthFrameB2 z p)
  let r : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (a p ^ 2 + b p ^ 2)
  have ha_cd : ContDiffOn ℝ ∞ a D :=
    contDiffOn_hForm hS (contDiffOn_orthFrameB1 hS) (contDiffOn_orthFrameB1 hS)
  have hb_cd : ContDiffOn ℝ ∞ b D :=
    contDiffOn_hForm hS (contDiffOn_orthFrameB1 hS) (contDiffOn_orthFrameB2 hS)
  have hr_sq : ∀ p ∈ D, r p ^ 2 = a p ^ 2 + b p ^ 2 := fun p _ ↦
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr_pos : ∀ p ∈ D, 0 < r p := fun p hp ↦ by
    have hne : a p ^ 2 + b p ^ 2 ≠ 0 := by
      rw [← (hForm_orthFrame_trace_and_sq hz.1 hp).2]; exact (hz.2 p hp).1
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hne.symm)
  have hr_cd : ContDiffOn ℝ ∞ r D :=
    ((ha_cd.pow 2).add (hb_cd.pow 2)).sqrt fun p hp ↦ by
      rw [← (hForm_orthFrame_trace_and_sq hz.1 hp).2]; exact (hz.2 p hp).1
  have hcs : ∃ (U : Set (ℝ × ℝ)) (c s : ℝ × ℝ → ℝ),
      IsOpen U ∧ p₀ ∈ U ∧ U ⊆ D ∧ ContDiffOn ℝ ∞ c U ∧ ContDiffOn ℝ ∞ s U ∧
      ∀ p ∈ U, c p ^ 2 + s p ^ 2 = 1 ∧ c p ^ 2 - s p ^ 2 = -b p / r p ∧
        2 * c p * s p = a p / r p := by
    have hr0 := hr_pos p₀ hp₀
    rcases lt_or_ge 0 (r p₀ - b p₀) with hneg | hpos
    · obtain ⟨U, c, s, hUo, hp₀U, hUs, hc, hs, h⟩ :=
        exists_smooth_halfAngle hS.isOpen ha_cd hb_cd.neg hr_cd hr_pos
          (fun p hp ↦ by simpa [neg_sq] using hr_sq p hp) hp₀ (by linarith)
      exact ⟨U, c, s, hUo, hp₀U, hUs, hc, hs, fun p hp ↦ h p hp⟩
    · obtain ⟨U, s, c, hUo, hp₀U, hUs, hs, hc, h⟩ :=
        exists_smooth_halfAngle hS.isOpen ha_cd hb_cd hr_cd hr_pos hr_sq hp₀ (by linarith)
      exact ⟨U, c, s, hUo, hp₀U, hUs, hc, hs, fun p hp ↦
        ⟨by linarith [(h p hp).1], by rw [neg_div]; linarith [(h p hp).2.1],
          by linarith [(h p hp).2.2]⟩⟩
  rcases hcs with ⟨U, c, s, hU_open, hp₀U, hU_sub, hc_cd, hs_cd, hcs_eq⟩
  let W₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ c p • orthFrameB1 z p + s p • orthFrameB2 z p
  let W₂ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-s p) • orthFrameB1 z p + c p • orthFrameB2 z p
  refine ⟨U, W₁, W₂, hU_open, hp₀U, hU_sub,
    (hc_cd.smul ((contDiffOn_orthFrameB1 hS).mono hU_sub)).add
      (hs_cd.smul ((contDiffOn_orthFrameB2 hS).mono hU_sub)),
    (hs_cd.neg.smul ((contDiffOn_orthFrameB1 hS).mono hU_sub)).add
      (hc_cd.smul ((contDiffOn_orthFrameB2 hS).mono hU_sub)),
    fun p hp ↦ ?_⟩
  have hpD := hU_sub hp; have ho := orthFrame_orthonormal hS hpD
  have h22 : hForm z p (orthFrameB2 z p) (orthFrameB2 z p) = -a p := by
    linarith [(hForm_orthFrame_trace_and_sq hz.1 hpD).1]
  have hcs_p := hcs_eq p hp; have hrp := hr_pos p hpD
  have hgram : ∀ α₁ β₁ α₂ β₂,
      minkowski31Inner (tangentEmbed z p (α₁ • orthFrameB1 z p + β₁ • orthFrameB2 z p))
        (tangentEmbed z p (α₂ • orthFrameB1 z p + β₂ • orthFrameB2 z p)) =
      α₁ * α₂ + β₁ * β₂ := fun α₁ β₁ α₂ β₂ ↦ by
    rw [tangentEmbed_linComb, tangentEmbed_linComb, minkowski31Inner_add_left,
      minkowski31Inner_add_right, minkowski31Inner_add_right,
      minkowski31Inner_smul_left, minkowski31Inner_smul_right, minkowski31Inner_smul_left,
      minkowski31Inner_smul_right, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
      minkowski31Inner_smul_left, minkowski31Inner_smul_right, ho.1, ho.2.1, ho.2.2,
      minkowski31Inner_comm (tangentEmbed z p (orthFrameB2 z p)), ho.2.2]; ring
  refine ⟨by rw [hgram]; linear_combination hcs_p.1,
    by rw [hgram]; linear_combination hcs_p.1,
    by rw [hgram]; ring,
    by dsimp only [W₁]; rw [hForm_linComb, h22]
       linear_combination a p * hcs_p.2.1 + b p * hcs_p.2.2,
    by dsimp only [W₂]; rw [hForm_linComb, h22]
       linear_combination -(a p * hcs_p.2.1 + b p * hcs_p.2.2),
    ?_, ?_⟩
  · dsimp only [W₁, W₂]; rw [hForm_linComb, h22]
    have hval : c p * -s p * a p + (c p * c p + s p * -s p) * b p + s p * c p * -a p = -r p := by
      have h1 : c p * -s p * a p + (c p * c p + s p * -s p) * b p + s p * c p * -a p =
          -(2 * c p * s p) * a p + (c p ^ 2 - s p ^ 2) * b p := by ring
      rw [h1, hcs_p.2.2, hcs_p.2.1]; field_simp [hrp.ne']; linarith [hr_sq p hpD]
    change c p * -s p * a p + (c p * c p + s p * -s p) * b p + s p * c p * -a p ≠ 0
    rw [hval]; exact neg_ne_zero.mpr hrp.ne'
  · intro u
    set α := u.1 * Real.sqrt (firstFundE z p) + u.2 * firstFundF z p / Real.sqrt (firstFundE z p)
    set β := u.2 * Real.sqrt (firstFundDisc z p) / Real.sqrt (firstFundE z p)
    refine ⟨α * c p + β * s p, -α * s p + β * c p, ?_⟩
    conv_lhs => rw [orthFrame_span hS hpD u]
    dsimp only [W₁, W₂]; ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination -(α * (orthFrameB1 z p).1 + β * (orthFrameB2 z p).1) * hcs_p.1
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination -(α * (orthFrameB1 z p).2 + β * (orthFrameB2 z p).2) * hcs_p.1

private lemma ker_perpFunctional {v u : ℝ × ℝ} (hv : v ≠ 0) (h : -v.2 * u.1 + v.1 * u.2 = 0) :
    ∃ t : ℝ, u = t • v := by
  have hnorm : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := fun h0 ↦
    hv (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg v.1, sq_nonneg v.2]))
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg v.1, sq_nonneg v.2])))
  refine ⟨(v.1 * u.1 + v.2 * u.2) / (v.1 ^ 2 + v.2 ^ 2), ?_⟩
  ext
  · dsimp; field_simp [hnorm]; linear_combination -v.2 * h
  · dsimp; field_simp [hnorm]; linear_combination v.1 * h

private lemma perpFunctional_fderiv_ne_zero {z : ℝ × ℝ → Minkowski31}
    {φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {y w₀ u v : ℝ × ℝ}
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφs : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hy : y ∈ φ.source) (hw₀ : w₀ ≠ 0) (hφv : fderiv ℝ φ y v = w₀)
    (huu : minkowski31Inner (tangentEmbed z y u) (tangentEmbed z y u) = 1)
    (hvv : minkowski31Inner (tangentEmbed z y v) (tangentEmbed z y v) = 1)
    (huv : minkowski31Inner (tangentEmbed z y u) (tangentEmbed z y v) = 0) :
    -w₀.2 * (fderiv ℝ φ y u).1 + w₀.1 * (fderiv ℝ φ y u).2 ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ := ker_perpFunctional hw₀ h0
  have hML := fderiv_symm_comp_fderiv hφ hφs hy
  have hker : fderiv ℝ φ y (u - t • v) = 0 := by rw [map_sub, map_smul, hφv, ht, sub_self]
  have hueq : u = t • v := sub_eq_zero.mp <| by
    simpa [ContinuousLinearMap.comp_apply, hker] using
      (congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (u - t • v)) hML).symm
  have hte : tangentEmbed z y (t • v) = t • tangentEmbed z y v := by
    simpa using tangentEmbed_linComb z y t 0 v 0
  rw [hueq, hte, minkowski31Inner_smul_left, hvv, mul_one] at huv
  rw [hueq, hte, minkowski31Inner_smul_left, minkowski31Inner_smul_right, huv, zero_mul] at huu
  norm_num at huu

/-- Local existence of principal parameters for any marginally trapped surface of general type:
near any `p₀ ∈ D`, there is a $C^\infty$ local diffeomorphism `Φ` onto an open neighborhood of
`p₀` inside `D` such that `z ∘ Φ` is in principal parameters and remains of general type. -/
theorem exists_local_principalParam_of_isGeneralTypeOn {z : ℝ × ℝ → Minkowski31}
    {D : Set (ℝ × ℝ)} (hz : IsGeneralTypeOn z D) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p₀ ∈ Φ.target ∧ Φ.target ⊆ D ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      IsPrincipalParamOn (z ∘ Φ) Φ.source ∧ IsGeneralTypeOn (z ∘ Φ) Φ.source := by
  obtain ⟨U, W₁, W₂, hU_open, hp₀U, hU_sub, hW₁_cd, hW₂_cd, hW⟩ :=
    exists_smooth_nullPrincipal_frame hz hp₀
  have hW₁_ne : W₁ p₀ ≠ 0 := fun h0 ↦ by
    have h1 := (hW p₀ hp₀U).1; rw [h0] at h1; simp [tangentEmbed_def] at h1
  have hW₂_ne : W₂ p₀ ≠ 0 := fun h0 ↦ by
    have h1 := (hW p₀ hp₀U).2.1; rw [h0] at h1; simp [tangentEmbed_def] at h1
  obtain ⟨φ₁, hp₀φ₁, hφ₁_cd, hφ₁s_cd, hφ₁_eq⟩ :=
    TauCeti.exists_openPartialHomeomorph_fderiv_eq_const (n := (⊤ : ℕ∞)) le_top
      hW₁_cd (hU_open.mem_nhds hp₀U) hW₁_ne
  obtain ⟨φ₂, hp₀φ₂, hφ₂_cd, hφ₂s_cd, hφ₂_eq⟩ :=
    TauCeti.exists_openPartialHomeomorph_fderiv_eq_const (n := (⊤ : ℕ∞)) le_top
      hW₂_cd (hU_open.mem_nhds hp₀U) hW₂_ne
  let V : Set (ℝ × ℝ) := U ∩ φ₁.source ∩ φ₂.source
  have hV_open : IsOpen V := (hU_open.inter φ₁.open_source).inter φ₂.open_source
  have hp₀V : p₀ ∈ V := ⟨⟨hp₀U, hp₀φ₁⟩, hp₀φ₂⟩
  have hφ₁_on : ContDiffOn ℝ ∞ φ₁ φ₁.source := fun y hy ↦ (hφ₁_cd y hy).contDiffWithinAt
  have hφ₁s_on : ContDiffOn ℝ ∞ φ₁.symm φ₁.target := fun y hy ↦ (hφ₁s_cd y hy).contDiffWithinAt
  have hφ₂_on : ContDiffOn ℝ ∞ φ₂ φ₂.source := fun y hy ↦ (hφ₂_cd y hy).contDiffWithinAt
  have hφ₂s_on : ContDiffOn ℝ ∞ φ₂.symm φ₂.target := fun y hy ↦ (hφ₂s_cd y hy).contDiffWithinAt
  let ℓ₁ : ℝ × ℝ →L[ℝ] ℝ :=
    (-(W₁ p₀).2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (W₁ p₀).1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let ℓ₂ : ℝ × ℝ →L[ℝ] ℝ :=
    (-(W₂ p₀).2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (W₂ p₀).1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hℓ₁_apply : ∀ u : ℝ × ℝ, ℓ₁ u = -(W₁ p₀).2 * u.1 + (W₁ p₀).1 * u.2 := fun u ↦ by simp [ℓ₁]
  have hℓ₂_apply : ∀ u : ℝ × ℝ, ℓ₂ u = -(W₂ p₀).2 * u.1 + (W₂ p₀).1 * u.2 := fun u ↦ by simp [ℓ₂]
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (ℓ₂ (φ₂ p), ℓ₁ (φ₁ p))
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ V :=
    (ℓ₂.contDiff.comp_contDiffOn (hφ₂_on.mono (show V ⊆ φ₂.source from fun _ hy ↦ hy.2))).prodMk
      (ℓ₁.contDiff.comp_contDiffOn (hφ₁_on.mono (show V ⊆ φ₁.source from fun _ hy ↦ hy.1.2)))
  have hΨ_fderiv : ∀ y ∈ V, ∀ u : ℝ × ℝ,
      fderiv ℝ Ψ y u = (ℓ₂ (fderiv ℝ φ₂ y u), ℓ₁ (fderiv ℝ φ₁ y u)) := fun y hy u ↦ by
    have hd1 := ℓ₁.hasFDerivAt.comp y (hasFDerivAt_of_contDiffOn hφ₁_on φ₁.open_source hy.1.2)
    have hd2 := ℓ₂.hasFDerivAt.comp y (hasFDerivAt_of_contDiffOn hφ₂_on φ₂.open_source hy.2)
    have hprod : HasFDerivAt Ψ ((ℓ₂.comp (fderiv ℝ φ₂ y)).prod (ℓ₁.comp (fderiv ℝ φ₁ y))) y :=
      hd2.prodMk hd1
    rw [hprod.fderiv]; rfl
  have hΨ_W₁ : ∀ y ∈ V, fderiv ℝ Ψ y (W₁ y) = (ℓ₂ (fderiv ℝ φ₂ y (W₁ y)), 0) := fun y hy ↦ by
    rw [hΨ_fderiv y hy, hφ₁_eq y hy.1.2, hℓ₁_apply]
    exact Prod.ext rfl (by ring)
  have hΨ_W₂ : ∀ y ∈ V, fderiv ℝ Ψ y (W₂ y) = (0, ℓ₁ (fderiv ℝ φ₁ y (W₂ y))) := fun y hy ↦ by
    rw [hΨ_fderiv y hy, hφ₂_eq y hy.2, hℓ₂_apply]
    exact Prod.ext (by ring) rfl
  have hα_ne : ∀ y ∈ V, ℓ₂ (fderiv ℝ φ₂ y (W₁ y)) ≠ 0 := fun y hy ↦ by
    rw [hℓ₂_apply]
    exact perpFunctional_fderiv_ne_zero hφ₂_on hφ₂s_on hy.2 hW₂_ne (hφ₂_eq y hy.2)
      (hW y hy.1.1).1 (hW y hy.1.1).2.1 (hW y hy.1.1).2.2.1
  have hβ_ne : ∀ y ∈ V, ℓ₁ (fderiv ℝ φ₁ y (W₂ y)) ≠ 0 := fun y hy ↦ by
    rw [hℓ₁_apply]
    exact perpFunctional_fderiv_ne_zero hφ₁_on hφ₁s_on hy.1.2 hW₁_ne (hφ₁_eq y hy.1.2)
      (hW y hy.1.1).2.1 (hW y hy.1.1).1 (by rw [minkowski31Inner_comm]; exact (hW y hy.1.1).2.2.1)
  set α₀ := ℓ₂ (fderiv ℝ φ₂ p₀ (W₁ p₀)); set β₀ := ℓ₁ (fderiv ℝ φ₁ p₀ (W₂ p₀))
  have hα₀ : α₀ ≠ 0 := hα_ne p₀ hp₀V; have hβ₀ : β₀ ≠ 0 := hβ_ne p₀ hp₀V
  let Linv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (α₀⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (W₁ p₀) +
      (β₀⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (W₂ p₀)
  have hLinv_apply : ∀ w : ℝ × ℝ, Linv w = (α₀⁻¹ * w.1) • W₁ p₀ + (β₀⁻¹ * w.2) • W₂ p₀ :=
    fun w ↦ by simp [Linv]
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℝ Ψ p₀) Linv
      (fun u ↦ by
        obtain ⟨c₁, c₂, rfl⟩ := (hW p₀ hp₀U).2.2.2.2.2.2 u
        rw [map_add, map_smul, map_smul, hΨ_W₁ p₀ hp₀V, hΨ_W₂ p₀ hp₀V, hLinv_apply]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          mul_zero, add_zero, zero_add]
        have hc1 : α₀⁻¹ * (c₁ * α₀) = c₁ := by field_simp [hα₀]
        have hc2 : β₀⁻¹ * (c₂ * β₀) = c₂ := by field_simp [hβ₀]
        change (α₀⁻¹ * (c₁ * α₀)) • W₁ p₀ + (β₀⁻¹ * (c₂ * β₀)) • W₂ p₀ = _
        rw [hc1, hc2])
      (fun w ↦ by
        rw [hLinv_apply, map_add, map_smul, map_smul, hΨ_W₁ p₀ hp₀V, hΨ_W₂ p₀ hp₀V]; ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
          change α₀⁻¹ * w.1 * α₀ = w.1; field_simp [hα₀]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
          change β₀⁻¹ * w.2 * β₀ = w.2; field_simp [hβ₀])
  obtain ⟨Θ, hΘ_fun, hp₀Θ, hΘ_sub, hΘs_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_cd hV_open hp₀V (by simp) (e := e) rfl
  let Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := Θ.symm
  have hΦ_sub : Φ.target ⊆ D := fun y hy ↦ hU_sub (hΘ_sub hy).1.1
  have hΦ_cd : ContDiffOn ℝ ∞ Φ Φ.source := hΘs_cd
  have hΦs_cd : ContDiffOn ℝ ∞ Φ.symm Φ.target :=
    (hΨ_cd.mono hΘ_sub).congr fun y _ ↦ congr_fun hΘ_fun y
  refine ⟨Φ, hp₀Θ, hΦ_sub, hΦ_cd, hΦs_cd, ?_,
    hz.comp_openPartialHomeomorph hΦ_cd hΦs_cd hΦ_sub⟩
  refine ⟨hz.1.comp_openPartialHomeomorph hΦ_cd hΦs_cd hΦ_sub, fun q hq ↦ ?_⟩
  have hyV : Φ q ∈ V := hΘ_sub (Φ.map_source hq)
  have hΦ_at := hasFDerivAt_of_contDiffOn hΦ_cd Φ.open_source hq
  have hΨ_at : HasFDerivAt Φ.symm (fderiv ℝ Ψ (Φ q)) (Φ q) := by
    have hfun : (Φ.symm : ℝ × ℝ → ℝ × ℝ) = Ψ := hΘ_fun
    rw [hfun]; exact hasFDerivAt_of_contDiffOn hΨ_cd hV_open hyV
  have hcomp_id : (fderiv ℝ Φ q).comp (fderiv ℝ Ψ (Φ q)) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h1 := fderiv_comp_fderiv_symm hΦ_cd hΦs_cd hq; rwa [hΨ_at.fderiv] at h1
  set α := ℓ₂ (fderiv ℝ φ₂ (Φ q) (W₁ (Φ q))); set β := ℓ₁ (fderiv ℝ φ₁ (Φ q) (W₂ (Φ q)))
  have hα : α ≠ 0 := hα_ne (Φ q) hyV; have hβ : β ≠ 0 := hβ_ne (Φ q) hyV
  have hU_eq : partialU Φ q = α⁻¹ • W₁ (Φ q) := by
    have h1 := congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (W₁ (Φ q))) hcomp_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hΨ_W₁ (Φ q) hyV] at h1
    have h2 : (α, (0 : ℝ)) = α • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [h2, map_smul, ← partialU_eq_of_hasFDerivAt hΦ_at] at h1
    calc partialU Φ q = α⁻¹ • (α • partialU Φ q) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      _ = α⁻¹ • W₁ (Φ q) := by rw [h1]
  have hV_eq : partialV Φ q = β⁻¹ • W₂ (Φ q) := by
    have h1 := congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (W₂ (Φ q))) hcomp_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hΨ_W₂ (Φ q) hyV] at h1
    have h2 : ((0 : ℝ), β) = β • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [h2, map_smul, ← partialV_eq_of_hasFDerivAt hΦ_at] at h1
    calc partialV Φ q = β⁻¹ • (β • partialV Φ q) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
      _ = β⁻¹ • W₂ (Φ q) := by rw [h1]
  have hsf := secondFundForm_comp_basis hz.1.1 hΦ_cd hΦs_cd hΦ_sub hq
  have hH := meanCurvatureVec_comp_openPartialHomeomorph hz.1.1 hΦ_cd hΦs_cd hΦ_sub hq
  have hWy := hW (Φ q) hyV.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [firstFundF_def, partialU_comp_eq_tangentEmbed hz.1.1 hΦ_cd hΦ_sub hq,
      partialV_comp_eq_tangentEmbed hz.1.1 hΦ_cd hΦ_sub hq, hU_eq, hV_eq]
    have hte1 : tangentEmbed z (Φ q) (α⁻¹ • W₁ (Φ q)) = α⁻¹ • tangentEmbed z (Φ q) (W₁ (Φ q)) := by
      simpa using tangentEmbed_linComb z (Φ q) α⁻¹ 0 (W₁ (Φ q)) 0
    have hte2 : tangentEmbed z (Φ q) (β⁻¹ • W₂ (Φ q)) = β⁻¹ • tangentEmbed z (Φ q) (W₂ (Φ q)) := by
      simpa using tangentEmbed_linComb z (Φ q) β⁻¹ 0 (W₂ (Φ q)) 0
    rw [hte1, hte2, minkowski31Inner_smul_left, minkowski31Inner_smul_right, hWy.2.2.1,
      mul_zero, mul_zero]
  · rw [hsf.1, hH, hU_eq, secondFundForm_smul_left, secondFundForm_smul_right,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left]
    change α⁻¹ * (α⁻¹ * hForm z (Φ q) (W₁ (Φ q)) (W₁ (Φ q))) = 0
    rw [hWy.2.2.2.1, mul_zero, mul_zero]
  · rw [hsf.2.2, hH, hV_eq, secondFundForm_smul_left, secondFundForm_smul_right,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left]
    change β⁻¹ * (β⁻¹ * hForm z (Φ q) (W₂ (Φ q)) (W₂ (Φ q))) = 0
    rw [hWy.2.2.2.2.1, mul_zero, mul_zero]
  · rw [hsf.2.1, hH, hU_eq, hV_eq, secondFundForm_smul_left, secondFundForm_smul_right,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left]
    exact mul_ne_zero (inv_ne_zero hα) (mul_ne_zero (inv_ne_zero hβ) hWy.2.2.2.2.2.1)

end LocalPrincipalExistence

end Papers.arxiv_2605_08367
