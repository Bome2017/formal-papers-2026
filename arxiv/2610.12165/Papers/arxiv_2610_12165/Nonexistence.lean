module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Nie, "(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces",
arXiv:2610.12165, https://arxiv.org/abs/2610.12165. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_12165.Defs
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.MongeAmpere.Affine

/-!
# Non-Existence of Monge–Ampère Subsolutions via Transverse Subgradient Estimate

Formalization of Section 4 (`\label{lemma_super}` and Theorem A part `\label{item_thmA2}`) and the
frontier-distance Remark 1.3 consequence of Xin Nie, *(In)finiteness of slopes for Monge-Ampère
equations at flat boundary pieces* (arXiv:2610.12165).

1. **Transverse contraction and subgradient box estimate**: for a continuous
   convex function `u` on `D = B_1^d × (Γ₀ ∩ B_1^m)` where `Γ₀` is a proper convex cone in `ℝ^m`
   (`m > 0`), and a compact set `K ⊆ DInt = B_1^d × (int Γ₀ ∩ B_1^m)`, the Aleksandrov
   Monge–Ampère mass of `transverseShrink d m t '' K` under `σ_t(y, z) = (y, t • z)` satisfies
   `MA_u(σ_t(K)) = o(t^{-m})` as `t → 0⁺`.
2. **Non-existence of Monge–Ampère subsolutions (`\label{thm_A}` part `\label{item_thmA2}`)**: for
   any bounded convex domain `Ω ⊆ ℝ^n` with a `d`-dimensional flat boundary piece
   `F = ∂Ω ∩ L` (`0 ≤ d < n`, in particular `n ≥ 2`) and any `α ≤ 2d - 2n`, `M > 0`, no convex
   function `u ∈ C(closure Ω)` satisfies `M dist(x, L)^α dV ≤ MA_u` (nor
   `M dist(x, ∂Ω)^α dV ≤ MA_u`) on `Ω`.

## Main declarations

* `Papers.arxiv_2610_12165.transverseShrink`,
  `Papers.arxiv_2610_12165.transverseShrink_def`,
  `Papers.arxiv_2610_12165.transverseShrink_apply`.
* `Papers.arxiv_2610_12165.mongeAmpereMeasure_transverseShrink_eventually_le`,
  `Papers.arxiv_2610_12165.mongeAmpereMeasure_transverseShrink_isLittleO`:
  subgradient box estimate for transverse contractions.
* `Papers.arxiv_2610_12165.theorem_A_part2`:
  non-existence of Aleksandrov subsolutions with density `M dist(·, L)^α` for `α ≤ 2d - 2n`
  (`\label{thm_A}` part `\label{item_thmA2}`).
* `Papers.arxiv_2610_12165.theorem_A_part2_frontier_dist`:
  non-existence of Aleksandrov subsolutions with density `M dist(·, frontier Ω)^α` for
  `α ≤ 2d - 2n` (Remark 1.3).

## Source correspondence

* `Infiniteness_of_slopes.tex` (`arXiv:2610.12165`),
  Section 1 (`\label{thm_A}` part `\label{item_thmA2}` and Remark 1.3, lines 340–353) and
  Section 4 (`\label{lemma_super}` and proof of `\label{item_thmA2}`, lines 975–1125).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12165

open MeasureTheory Measure Set Filter Metric Module Asymptotics TauCeti
open scoped Topology ENNReal InnerProductSpace

/-! ### 1. Transverse Contraction and Product Box Volume -/

/-- Transverse linear contraction `σ_t(y, z) = (y, t • z)` on
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))`. -/
def transverseShrink (d m : ℕ) (t : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (p.fst, t • p.snd)

lemma transverseShrink_def (d m : ℕ) (t : ℝ) :
    transverseShrink d m t =
      fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        WithLp.toLp 2 (p.fst, t • p.snd) := by
  ext p : 1; rw [transverseShrink]

@[simp]
lemma transverseShrink_apply (d m : ℕ) (t : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    transverseShrink d m t p = WithLp.toLp 2 (p.fst, t • p.snd) := by
  rw [transverseShrink]

private abbrev ProdSpace (d m : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))

private def transverseShrinkCLM (d m : ℕ) (t : ℝ) : ProdSpace d m →L[ℝ] ProdSpace d m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).prod
      (t • WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))))

private lemma transverseShrinkCLM_eq (d m : ℕ) (t : ℝ) :
    (transverseShrinkCLM d m t : ProdSpace d m → ProdSpace d m) = transverseShrink d m t := by
  ext p; rw [transverseShrink_apply]; rfl

private lemma continuous_transverseShrink (d m : ℕ) (t : ℝ) :
    Continuous (transverseShrink d m t) :=
  transverseShrinkCLM_eq d m t ▸ (transverseShrinkCLM d m t).continuous

private lemma injOn_transverseShrink (d m : ℕ) {t : ℝ} (ht : t ≠ 0) (s : Set (ProdSpace d m)) :
    InjOn (transverseShrink d m t) s := fun p _ q _ hpq ↦
  WithLp.ofLp_injective 2 <| Prod.ext
    (by simpa [transverseShrink_apply] using congrArg (fun w : ProdSpace d m ↦ w.fst) hpq)
    (smul_right_injective _ ht <|
      by simpa [transverseShrink_apply] using congrArg (fun w : ProdSpace d m ↦ w.snd) hpq)

private lemma abs_det_transverseShrinkCLM (d m : ℕ) {t : ℝ} (ht : 0 < t) :
    |(transverseShrinkCLM d m t).det| = t ^ m := by
  let eW := WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let fProd := LinearMap.prodMap (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
    (t • (LinearMap.id : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _))
  have hconj : (transverseShrinkCLM d m t).toLinearMap =
      (eW.symm : _ →ₗ[ℝ] ProdSpace d m) ∘ₗ fProd ∘ₗ ((eW.symm).symm : ProdSpace d m →ₗ[ℝ] _) := rfl
  change |LinearMap.det (transverseShrinkCLM d m t).toLinearMap| = t ^ m
  rw [hconj, LinearMap.det_conj fProd eW.symm, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos ht m)]

private lemma volume_euclideanSpace_box {k : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, |x i| ≤ r} =
      ENNReal.ofReal ((2 * r) ^ k) := by
  have hpre : {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, |x i| ≤ r} =
      (@WithLp.ofLp 2 (Fin k → ℝ)) ⁻¹' Set.Icc (fun _ ↦ -r) (fun _ ↦ r) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, abs_le]
    exact forall_and
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin,
    ENNReal.ofReal_pow (mul_nonneg zero_le_two hr)]

private lemma isClosed_euclideanSpace_box (k : ℕ) (r : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, |x i| ≤ r} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

private lemma volume_prodSpace_box {d m : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume {q : ProdSpace d m | (∀ i : Fin d, |q.fst i| ≤ A) ∧ (∀ j : Fin m, |q.snd j| ≤ B)} =
      ENNReal.ofReal ((2 * A) ^ d * (2 * B) ^ m) := by
  have hS₁ : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ A} :=
    (isClosed_euclideanSpace_box d A).measurableSet
  have hS₂ : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | ∀ j, |z j| ≤ B} :=
    (isClosed_euclideanSpace_box m B).measurableSet
  have hpre : {q : ProdSpace d m | (∀ i : Fin d, |q.fst i| ≤ A) ∧ (∀ j : Fin m, |q.snd j| ≤ B)} =
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))).symm ⁻¹'
        ({x | ∀ i, |x i| ≤ A} ×ˢ {z | ∀ j, |z j| ≤ B}) := rfl
  rw [hpre, (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).measure_preimage
    (hS₁.prod hS₂).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    volume_euclideanSpace_box hA, volume_euclideanSpace_box hB,
    ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg zero_le_two hA) d)]

/-! ### 2. Lemma 4.1: Transverse Subgradient Mass Estimate -/

private lemma isOpen_prodConeBall {d m : ℕ} {Γ₀ : Set (EuclideanSpace ℝ (Fin m))} :
    IsOpen {p : ProdSpace d m | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1} := by
  have hfst := (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).continuous
  have hsnd := (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).continuous
  exact (isOpen_lt hfst.norm continuous_const).inter
    ((isOpen_interior.preimage hsnd).inter (isOpen_lt hsnd.norm continuous_const))

private lemma convex_prodConeBall_open {d m : ℕ} {Γ₀ : Set (EuclideanSpace ℝ (Fin m))}
    (hΓ₀ : IsProperConvexCone Γ₀) :
    Convex ℝ {p : ProdSpace d m | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1} := by
  have hconvΓ := (isConvexCone_iff.1 (isProperConvexCone_iff.1 hΓ₀).1).2.1.interior
  intro p hp q hq a b ha hb hab
  refine ⟨?_, hconvΓ hp.2.1 hq.2.1 ha hb hab, ?_⟩
  · simpa [dist_zero_right] using (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (by simpa [dist_zero_right] using hp.1) (by simpa [dist_zero_right] using hq.1) ha hb hab
  · simpa [dist_zero_right] using (convex_ball (0 : EuclideanSpace ℝ (Fin m)) 1)
      (by simpa [dist_zero_right] using hp.2.2) (by simpa [dist_zero_right] using hq.2.2) ha hb hab

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Set E} (hΓ : IsConvexCone Γ) {z : E} (hz : z ∈ interior Γ) {t : ℝ} (ht : 0 < t) :
    t • z ∈ interior Γ := by
  have heq : (Homeomorph.smulOfNeZero t ht.ne') '' Γ = Γ := by
    ext w; simp only [Set.mem_image, Homeomorph.smulOfNeZero_apply]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (isConvexCone_iff.1 hΓ).2.2.2 v hv t ht,
      fun hw ↦ ⟨t⁻¹ • w, (isConvexCone_iff.1 hΓ).2.2.2 w hw t⁻¹ (inv_pos.2 ht),
        smul_inv_smul₀ ht.ne' w⟩⟩
  have himg := (Homeomorph.smulOfNeZero t ht.ne').image_interior Γ
  rw [heq] at himg; rw [← himg]; exact ⟨z, hz, rfl⟩

private lemma ne_zero_of_mem_interior_properCone {m : ℕ} (hm : 0 < m)
    {Γ₀ : Set (EuclideanSpace ℝ (Fin m))} (hΓ₀ : IsProperConvexCone Γ₀)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ interior Γ₀) : z ≠ 0 := by
  intro h0
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (h0 ▸ hz))
  let v : EuclideanSpace ℝ (Fin m) := (r / 2) • EuclideanSpace.single ⟨0, hm⟩ 1
  have hv_norm : ‖v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le]; simpa [v] using half_lt_self hr
  have hv : v ∈ Γ₀ := hb (by simpa [Metric.mem_ball, dist_zero_right] using hv_norm)
  have hnv : -v ∈ Γ₀ := hb (by simpa [Metric.mem_ball, dist_zero_right] using hv_norm)
  have hmem := mem_coneRidge_iff.2 ⟨hv, hnv⟩
  rw [(isProperConvexCone_iff.1 hΓ₀).2, Set.mem_singleton_iff] at hmem
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w ⟨0, hm⟩) hmem
  simp [v, (half_pos hr).ne'] at hcoord

private lemma exists_radius_lt_one_of_isCompact {E : Type*} [SeminormedAddCommGroup E]
    {S : Set E} (hS : IsCompact S) (hsub : ∀ x ∈ S, ‖x‖ < 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ S, ‖x‖ ≤ r := by
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨(‖x₀‖ + 1) / 2, ⟨by linarith [norm_nonneg x₀], by linarith [hsub x₀ hx₀]⟩,
      fun x hx ↦ by linarith [show ‖x‖ ≤ ‖x₀‖ from hmax hx, hsub x₀ hx₀]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun x hx ↦ by rw [hne] at hx; exact False.elim hx⟩

private lemma coord_abs_le_of_add_sub_single_le {k : ℕ} {q : EuclideanSpace ℝ (Fin k)} (i : Fin k)
    {h u₀ u_plus u_minus B : ℝ} (hh : 0 < h)
    (h_plus : u₀ + ⟪h • EuclideanSpace.single i (1 : ℝ), q⟫_ℝ ≤ u_plus)
    (h_minus : u₀ + ⟪-(h • EuclideanSpace.single i (1 : ℝ)), q⟫_ℝ ≤ u_minus)
    (hB_plus : u_plus - u₀ ≤ B) (hB_minus : u_minus - u₀ ≤ B) :
    |q i| ≤ B / h := by
  have h1 : ⟪h • EuclideanSpace.single i (1 : ℝ), q⟫_ℝ = h * q i := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
  have h2 : ⟪-(h • EuclideanSpace.single i (1 : ℝ)), q⟫_ℝ = -(h * q i) := by rw [inner_neg_left, h1]
  rw [h1] at h_plus; rw [h2] at h_minus
  refine abs_le.2 ⟨?_, (le_div_iff₀ hh).2 (by linarith)⟩
  have : -B ≤ q i * h := by rw [mul_comm]; linarith
  exact (neg_div h B).symm.trans_le ((div_le_iff₀ hh).2 this)

private lemma prod_dist_snd_zero {d m : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin m)) :
    dist (WithLp.toLp 2 (y, z)) (WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m)))) = ‖z‖ := by
  rw [WithLp.prod_dist_eq_of_L2]; simp [dist_self, dist_zero_right, Real.sqrt_sq (norm_nonneg z)]

private lemma subgradient_fst_coord_le {d m : ℕ} {DInt Q : Set (ProdSpace d m)}
    {u : ProdSpace d m → ℝ} {p q : ProdSpace d m} {t δ M₀ C : ℝ} (i : Fin d) (hδ_pos : 0 < δ)
    (hx_Q : transverseShrink d m t p ∈ Q)
    (hq_sub : ∀ x' ∈ DInt, u (transverseShrink d m t p) +
      ⟪x' - transverseShrink d m t p, q⟫_ℝ ≤ u x')
    (hxp_D : WithLp.toLp 2 (p.fst + δ • EuclideanSpace.single i (1 : ℝ), t • p.snd) ∈ DInt)
    (hxm_D : WithLp.toLp 2 (p.fst - δ • EuclideanSpace.single i (1 : ℝ), t • p.snd) ∈ DInt)
    (hxp_Q : WithLp.toLp 2 (p.fst + δ • EuclideanSpace.single i (1 : ℝ), t • p.snd) ∈ Q)
    (hxm_Q : WithLp.toLp 2 (p.fst - δ • EuclideanSpace.single i (1 : ℝ), t • p.snd) ∈ Q)
    (hM₀ : ∀ w ∈ Q, ‖u w‖ ≤ M₀) (hC : C = 2 * (max M₀ 0 + 1)) :
    |q.fst i| ≤ C / δ := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let x_plus : ProdSpace d m := WithLp.toLp 2 (p.fst + δ • ei, t • p.snd)
  let x_minus : ProdSpace d m := WithLp.toLp 2 (p.fst - δ • ei, t • p.snd)
  have hsub1 := hq_sub x_plus hxp_D
  have hsub2 := hq_sub x_minus hxm_D
  have hdiff1 : x_plus - transverseShrink d m t p = WithLp.toLp 2 (δ • ei, 0) := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [x_plus, transverseShrink_apply]
  have hdiff2 : x_minus - transverseShrink d m t p = WithLp.toLp 2 (-(δ • ei), 0) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [x_minus, transverseShrink_apply, sub_eq_add_neg]
  rw [hdiff1, WithLp.prod_inner_apply] at hsub1
  rw [hdiff2, WithLp.prod_inner_apply] at hsub2
  simp only [inner_zero_left, add_zero] at hsub1 hsub2
  have h2 : |u (transverseShrink d m t p)| ≤ M₀ := by simpa using hM₀ _ hx_Q
  have hb1 : u x_plus - u (transverseShrink d m t p) ≤ C := by
    have h1 : |u x_plus| ≤ M₀ := by simpa using hM₀ x_plus hxp_Q
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, le_max_left M₀ 0]
  have hb2 : u x_minus - u (transverseShrink d m t p) ≤ C := by
    have h1 : |u x_minus| ≤ M₀ := by simpa using hM₀ x_minus hxm_Q
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, le_max_left M₀ 0]
  exact coord_abs_le_of_add_sub_single_le i hδ_pos hsub1 hsub2 hb1 hb2

private lemma subgradient_snd_coord_le {d m : ℕ}
    {Γ₀ F : Set (EuclideanSpace ℝ (Fin m))} (hΓ₀c : IsConvexCone Γ₀)
    {u : ProdSpace d m → ℝ} {p q : ProdSpace d m} {r₁ r₂ δ δ₀ t ρ η : ℝ} (j : Fin m)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hδ_r₁ : r₁ + 2 * δ < 1) (hδ_r₂ : r₂ + 2 * δ < 1)
    (hδ_lt_δ₀ : δ < δ₀) (ht_pos : 0 < t) (ht_lt1 : t < 1) (ht_lt_ρ : t < ρ)
    (hy_norm : ‖p.fst‖ ≤ r₁) (hz_norm : ‖p.snd‖ ≤ r₂)
    (hzF : p.snd ∈ F) (hthF : thickening δ₀ F ⊆ interior Γ₀) (htz_int : t • p.snd ∈ interior Γ₀)
    (hρ : ∀ w₁ ∈ {w : ProdSpace d m | ‖w.fst‖ ≤ 1 - δ ∧ w.snd ∈ Γ₀ ∧ ‖w.snd‖ ≤ 1 - δ},
      ∀ w₂ ∈ {w : ProdSpace d m | ‖w.fst‖ ≤ 1 - δ ∧ w.snd ∈ Γ₀ ∧ ‖w.snd‖ ≤ 1 - δ},
        dist w₁ w₂ < ρ → dist (u w₁) (u w₂) < η)
    (hq_sub : ∀ x' ∈ {w : ProdSpace d m | ‖w.fst‖ < 1 ∧ w.snd ∈ interior Γ₀ ∧ ‖w.snd‖ < 1},
      u (transverseShrink d m t p) + ⟪x' - transverseShrink d m t p, q⟫_ℝ ≤ u x') :
    |q.snd j| ≤ (2 * η) / (t * δ) := by
  let fj : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  have hfj_norm : ‖fj‖ = 1 := by simp [fj]
  have hzp_int : p.snd + δ • fj ∈ interior Γ₀ := hthF (Metric.mem_thickening_iff.2 ⟨p.snd, hzF, by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le, hfj_norm]
    linarith⟩)
  have hzm_int : p.snd - δ • fj ∈ interior Γ₀ := hthF (Metric.mem_thickening_iff.2 ⟨p.snd, hzF, by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le,
      hfj_norm]
    linarith⟩)
  have hzp_norm : ‖p.snd + δ • fj‖ ≤ 1 - δ := by
    have := norm_add_le p.snd (δ • fj)
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hfj_norm, mul_one] at this; linarith
  have hzm_norm : ‖p.snd - δ • fj‖ ≤ 1 - δ := by
    have := norm_sub_le p.snd (δ • fj)
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hfj_norm, mul_one] at this; linarith
  have htz_norm : ‖t • p.snd‖ ≤ t * (1 - δ) := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
  let z_plus : ProdSpace d m := WithLp.toLp 2 (p.fst, t • p.snd + (t * δ) • fj)
  let z_minus : ProdSpace d m := WithLp.toLp 2 (p.fst, t • p.snd - (t * δ) • fj)
  have hzp_eq : t • p.snd + (t * δ) • fj = t • (p.snd + δ • fj) := by rw [smul_add, smul_smul]
  have hzm_eq : t • p.snd - (t * δ) • fj = t • (p.snd - δ • fj) := by rw [smul_sub, smul_smul]
  have hzp_t_int : z_plus.snd ∈ interior Γ₀ := by
    change t • p.snd + (t * δ) • fj ∈ interior Γ₀
    rw [hzp_eq]; exact smul_mem_interior_cone hΓ₀c hzp_int ht_pos
  have hzm_t_int : z_minus.snd ∈ interior Γ₀ := by
    change t • p.snd - (t * δ) • fj ∈ interior Γ₀
    rw [hzm_eq]; exact smul_mem_interior_cone hΓ₀c hzm_int ht_pos
  have hzp_t_norm : ‖t • p.snd + (t * δ) • fj‖ ≤ t * (1 - δ) := by
    rw [hzp_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left hzp_norm ht_pos.le
  have hzm_t_norm : ‖t • p.snd - (t * δ) • fj‖ ≤ t * (1 - δ) := by
    rw [hzm_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left hzm_norm ht_pos.le
  have ht1δ_lt1 : t * (1 - δ) < 1 - δ := mul_lt_of_lt_one_left (by linarith) ht_lt1
  have ht1δ_ltρ : t * (1 - δ) < ρ := by nlinarith
  have hzp_D : z_plus ∈ {w : ProdSpace d m | ‖w.fst‖ < 1 ∧ w.snd ∈ interior Γ₀ ∧ ‖w.snd‖ < 1} :=
    ⟨by change ‖p.fst‖ < 1; linarith, hzp_t_int, hzp_t_norm.trans_lt (by linarith)⟩
  have hzm_D : z_minus ∈ {w : ProdSpace d m | ‖w.fst‖ < 1 ∧ w.snd ∈ interior Γ₀ ∧ ‖w.snd‖ < 1} :=
    ⟨by change ‖p.fst‖ < 1; linarith, hzm_t_int, hzm_t_norm.trans_lt (by linarith)⟩
  have hx_Q : transverseShrink d m t p ∈
      {w : ProdSpace d m | ‖w.fst‖ ≤ 1 - δ ∧ w.snd ∈ Γ₀ ∧ ‖w.snd‖ ≤ 1 - δ} :=
    ⟨by rw [transverseShrink_apply]; change ‖p.fst‖ ≤ 1 - δ; linarith,
      by rw [transverseShrink_apply]; exact interior_subset htz_int,
      by rw [transverseShrink_apply]; exact htz_norm.trans ht1δ_lt1.le⟩
  have hzp_Q : z_plus ∈ {w : ProdSpace d m | ‖w.fst‖ ≤ 1 - δ ∧ w.snd ∈ Γ₀ ∧ ‖w.snd‖ ≤ 1 - δ} :=
    ⟨by change ‖p.fst‖ ≤ 1 - δ; linarith, interior_subset hzp_t_int, hzp_t_norm.trans ht1δ_lt1.le⟩
  have hzm_Q : z_minus ∈ {w : ProdSpace d m | ‖w.fst‖ ≤ 1 - δ ∧ w.snd ∈ Γ₀ ∧ ‖w.snd‖ ≤ 1 - δ} :=
    ⟨by change ‖p.fst‖ ≤ 1 - δ; linarith, interior_subset hzm_t_int, hzm_t_norm.trans ht1δ_lt1.le⟩
  let p₀ : ProdSpace d m := WithLp.toLp 2 (p.fst, 0)
  have hp₀_Q : p₀ ∈ {w : ProdSpace d m | ‖w.fst‖ ≤ 1 - δ ∧ w.snd ∈ Γ₀ ∧ ‖w.snd‖ ≤ 1 - δ} :=
    ⟨by change ‖p.fst‖ ≤ 1 - δ; linarith, hΓ₀c.zero_mem, by simp [p₀, hδ_lt1.le]⟩
  have hsub1 := hq_sub z_plus hzp_D
  have hsub2 := hq_sub z_minus hzm_D
  have hdiff1 : z_plus - transverseShrink d m t p = WithLp.toLp 2 (0, (t * δ) • fj) := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [z_plus, transverseShrink_apply]
  have hdiff2 : z_minus - transverseShrink d m t p = WithLp.toLp 2 (0, -((t * δ) • fj)) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [z_minus, transverseShrink_apply, sub_eq_add_neg]
  rw [hdiff1, WithLp.prod_inner_apply] at hsub1
  rw [hdiff2, WithLp.prod_inner_apply] at hsub2
  simp only [inner_zero_left, zero_add] at hsub1 hsub2
  have hu_x : |u (transverseShrink d m t p) - u p₀| < η := by
    simpa [Real.dist_eq] using hρ _ hx_Q _ hp₀_Q
      (by rw [transverseShrink_apply, prod_dist_snd_zero]; exact htz_norm.trans_lt ht1δ_ltρ)
  have hu_zp : |u z_plus - u p₀| < η := by
    simpa [Real.dist_eq] using hρ _ hzp_Q _ hp₀_Q
      (by rw [prod_dist_snd_zero]; exact hzp_t_norm.trans_lt ht1δ_ltρ)
  have hu_zm : |u z_minus - u p₀| < η := by
    simpa [Real.dist_eq] using hρ _ hzm_Q _ hp₀_Q
      (by rw [prod_dist_snd_zero]; exact hzm_t_norm.trans_lt ht1δ_ltρ)
  exact coord_abs_le_of_add_sub_single_le j (mul_pos ht_pos hδ_pos) hsub1 hsub2
    (by linarith [(abs_lt.1 hu_zp).2, (abs_lt.1 hu_x).1])
    (by linarith [(abs_lt.1 hu_zm).2, (abs_lt.1 hu_x).1])

/-- **Subgradient mass estimate under transverse contraction (`\label{lemma_super}`, eventual bound
in `ℝ≥0∞`).** Let `Γ₀` be a proper convex cone in `ℝ^m` (`m > 0`), `u` be convex and continuous on
`D = B_1^d × (Γ₀ ∩ B_1^m)`, and `K` be a compact subset of `DInt = B_1^d × (int Γ₀ ∩ B_1^m)`. For
every `ε > 0`, eventually as `t → 0⁺`, the Aleksandrov Monge–Ampère measure of `u` (restricted to
`DInt`) on `transverseShrink d m t '' K` is at most `ENNReal.ofReal (ε * t ^ (-(m : ℝ)))`. -/
theorem mongeAmpereMeasure_transverseShrink_eventually_le {d m : ℕ} (hm : 0 < m)
    {Γ₀ : Set (EuclideanSpace ℝ (Fin m))} (hΓ₀ : IsProperConvexCone Γ₀)
    {u : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hu_conv : ConvexOn ℝ {p | ‖p.fst‖ < 1 ∧ p.snd ∈ Γ₀ ∧ ‖p.snd‖ < 1} u)
    (hu_cont : ContinuousOn u {p | ‖p.fst‖ < 1 ∧ p.snd ∈ Γ₀ ∧ ‖p.snd‖ < 1})
    {K : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    [DecidablePred (· ∈ {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) |
      ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1})]
    (hK : IsCompact K)
    (hKD : K ⊆ {p | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1}) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) |
            ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1}
          then (u x : EReal) else ⊤)
        (transverseShrink d m t '' K) ≤ ENNReal.ofReal (ε * t ^ (-(m : ℝ))) := by
  intro ε hε
  let D : Set (ProdSpace d m) := {p | ‖p.fst‖ < 1 ∧ p.snd ∈ Γ₀ ∧ ‖p.snd‖ < 1}
  let DInt : Set (ProdSpace d m) := {p | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1}
  have hΓ₀c : IsConvexCone Γ₀ := (isProperConvexCone_iff.1 hΓ₀).1
  have hDInt_sub : DInt ⊆ D := fun p hp ↦ ⟨hp.1, interior_subset hp.2.1, hp.2.2⟩
  let E : Set (EuclideanSpace ℝ (Fin d)) := (fun p : ProdSpace d m ↦ p.fst) '' K
  let F : Set (EuclideanSpace ℝ (Fin m)) := (fun p : ProdSpace d m ↦ p.snd) '' K
  have hEc : IsCompact E := hK.image (WithLp.fstL 2 ℝ _ _).continuous
  have hFc : IsCompact F := hK.image (WithLp.sndL 2 ℝ _ _).continuous
  obtain ⟨r₁, hr₁, hEr₁⟩ := exists_radius_lt_one_of_isCompact hEc
    (fun y ⟨p, hp, hpy⟩ ↦ by rw [← hpy]; exact (hKD hp).1)
  obtain ⟨r₂, hr₂, hFr₂⟩ := exists_radius_lt_one_of_isCompact hFc
    (fun z ⟨p, hp, hpz⟩ ↦ by rw [← hpz]; exact (hKD hp).2.2)
  obtain ⟨δ₀, hδ₀, hthF⟩ := hFc.exists_thickening_subset_open isOpen_interior
    (fun z ⟨p, hp, hpz⟩ ↦ by rw [← hpz]; exact (hKD hp).2.1)
  let δ : ℝ := min (min ((1 - r₁) / 3) ((1 - r₂) / 3)) (min (δ₀ / 2) (1 / 4))
  have hδ_pos : 0 < δ := lt_min
    (lt_min (div_pos (sub_pos.2 hr₁.2) (by norm_num)) (div_pos (sub_pos.2 hr₂.2) (by norm_num)))
    (lt_min (half_pos hδ₀) (by norm_num))
  have hδ_r₁ : r₁ + 2 * δ < 1 := by
    have : δ ≤ (1 - r₁) / 3 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hδ_r₂ : r₂ + 2 * δ < 1 := by
    have : δ ≤ (1 - r₂) / 3 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hδ_lt_δ₀ : δ < δ₀ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  let Q : Set (ProdSpace d m) := {p | ‖p.fst‖ ≤ 1 - δ ∧ p.snd ∈ Γ₀ ∧ ‖p.snd‖ ≤ 1 - δ}
  have hQ_sub : Q ⊆ D := fun p hp ↦
    ⟨hp.1.trans_lt (by linarith), hp.2.1, hp.2.2.trans_lt (by linarith)⟩
  have hQ_comp : IsCompact Q := by
    have hfst := (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).continuous
    have hsnd := (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).continuous
    have hcl : IsClosed Q := (isClosed_le hfst.norm continuous_const).inter
      (((isConvexCone_iff.1 hΓ₀c).1.preimage hsnd).inter (isClosed_le hsnd.norm continuous_const))
    refine Metric.isCompact_of_isClosed_isBounded hcl (Metric.isBounded_iff_subset_closedBall 0 |>.2
      ⟨2, fun p hp ↦ ?_⟩)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq := WithLp.prod_norm_sq_eq_of_L2 p
    nlinarith [norm_nonneg p, norm_nonneg p.fst, norm_nonneg p.snd, hp.1, hp.2.2]
  obtain ⟨M₀, hM₀⟩ := hQ_comp.exists_bound_of_continuousOn (hu_cont.mono hQ_sub)
  let C : ℝ := 2 * (max M₀ 0 + 1)
  let K_tang : ℝ := (2 * (C / δ)) ^ d
  have hKtang_pos : 0 < K_tang := by positivity
  let η : ℝ := δ / 4 * (ε / K_tang) ^ (1 / (m : ℝ))
  have hη_pos : 0 < η := by positivity
  have hbox_le : K_tang * (4 * η / δ) ^ m ≤ ε := by
    have h4 : 4 * η / δ = (ε / K_tang) ^ (1 / (m : ℝ)) := by
      dsimp only [η]; field_simp [hδ_pos.ne']
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel (Nat.cast_ne_zero.2 hm.ne'), Real.rpow_one,
      mul_div_cancel₀ _ hKtang_pos.ne']
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.1
    (hQ_comp.uniformContinuousOn_of_continuous (hu_cont.mono hQ_sub)) η hη_pos
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hρ_pos)] with t ⟨ht_pos, ht_lt⟩
  have ht_lt1 : t < 1 := ht_lt.trans_le (min_le_left _ _)
  have ht_lt_ρ : t < ρ := ht_lt.trans_le (min_le_right _ _)
  have hKt_meas : MeasurableSet (transverseShrink d m t '' K) :=
    (hK.image (continuous_transverseShrink d m t)).isClosed.measurableSet
  change (TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ DInt then (u x : EReal) else ⊤))
      (transverseShrink d m t '' K) ≤ ENNReal.ofReal (ε * t ^ (-(m : ℝ)))
  rw [TauCeti.mongeAmpereMeasure_ite_apply volume isOpen_prodConeBall
    (hu_conv.subset hDInt_sub (convex_prodConeBall_open hΓ₀)) Measure.AbsolutelyContinuous.rfl
    hKt_meas]
  let A : ℝ := C / δ
  let B : ℝ := 2 * η / (t * δ)
  have hsub_box : (⋃ x ∈ (transverseShrink d m t '' K) ∩ DInt,
      {q : ProdSpace d m | ∀ x' ∈ DInt, u x + ⟪x' - x, q⟫_ℝ ≤ u x'}) ⊆
      {q : ProdSpace d m | (∀ i : Fin d, |q.fst i| ≤ A) ∧ (∀ j : Fin m, |q.snd j| ≤ B)} := by
    intro q hq
    simp only [Set.mem_iUnion, exists_prop] at hq
    obtain ⟨_, ⟨⟨p, hpK, rfl⟩, _⟩, hq_sub⟩ := hq
    have hy_norm : ‖p.fst‖ ≤ r₁ := hEr₁ p.fst ⟨p, hpK, rfl⟩
    have hzF : p.snd ∈ F := ⟨p, hpK, rfl⟩
    have hz_norm : ‖p.snd‖ ≤ r₂ := hFr₂ p.snd hzF
    have htz_int : t • p.snd ∈ interior Γ₀ := smul_mem_interior_cone hΓ₀c (hKD hpK).2.1 ht_pos
    have htz_norm : ‖t • p.snd‖ ≤ t * (1 - δ) := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    have ht1δ_lt1 : t * (1 - δ) < 1 - δ := mul_lt_of_lt_one_left (by linarith) ht_lt1
    have hx_Q : transverseShrink d m t p ∈ Q :=
      ⟨by rw [transverseShrink_apply]; change ‖p.fst‖ ≤ 1 - δ; linarith,
        by rw [transverseShrink_apply]; exact interior_subset htz_int,
        by rw [transverseShrink_apply]; exact htz_norm.trans ht1δ_lt1.le⟩
    refine ⟨fun i ↦ ?_, fun j ↦
      subgradient_snd_coord_le hΓ₀c j hδ_pos hδ_lt1 hδ_r₁ hδ_r₂ hδ_lt_δ₀ ht_pos ht_lt1 ht_lt_ρ
        hy_norm hz_norm hzF hthF htz_int hρ hq_sub⟩
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hei_norm : ‖ei‖ = 1 := by simp [ei]
    have hxp_norm : ‖p.fst + δ • ei‖ ≤ 1 - δ := by
      have := norm_add_le p.fst (δ • ei)
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hei_norm, mul_one] at this; linarith
    have hxm_norm : ‖p.fst - δ • ei‖ ≤ 1 - δ := by
      have := norm_sub_le p.fst (δ • ei)
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hei_norm, mul_one] at this; linarith
    exact subgradient_fst_coord_le i hδ_pos hx_Q hq_sub
      ⟨hxp_norm.trans_lt (by linarith), htz_int, htz_norm.trans_lt (by linarith)⟩
      ⟨hxm_norm.trans_lt (by linarith), htz_int, htz_norm.trans_lt (by linarith)⟩
      ⟨hxp_norm, interior_subset htz_int, htz_norm.trans ht1δ_lt1.le⟩
      ⟨hxm_norm, interior_subset htz_int, htz_norm.trans ht1δ_lt1.le⟩ hM₀ rfl
  calc volume (⋃ x ∈ (transverseShrink d m t '' K) ∩ DInt,
        {q : ProdSpace d m | ∀ x' ∈ DInt, u x + ⟪x' - x, q⟫_ℝ ≤ u x'})
      ≤ volume {q : ProdSpace d m | (∀ i : Fin d, |q.fst i| ≤ A) ∧ (∀ j : Fin m, |q.snd j| ≤ B)} :=
        measure_mono hsub_box
    _ = ENNReal.ofReal ((2 * A) ^ d * (2 * B) ^ m) :=
        volume_prodSpace_box (by positivity) (by positivity)
    _ ≤ ENNReal.ofReal (ε * t ^ (-(m : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have h2B : 2 * B = (4 * η / δ) * t⁻¹ := by
          dsimp only [B]; field_simp [ht_pos.ne', hδ_pos.ne']; ring
        have hpow_inv : (t⁻¹) ^ m = t ^ (-(m : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast t m, ← Real.rpow_neg ht_pos.le]
        have h2B_pow : (2 * B) ^ m = (4 * η / δ) ^ m * (t⁻¹) ^ m := by rw [h2B, mul_pow]
        calc (2 * A) ^ d * (2 * B) ^ m
            = K_tang * ((4 * η / δ) ^ m * (t⁻¹) ^ m) := by rw [h2B_pow]
          _ = (K_tang * (4 * η / δ) ^ m) * t ^ (-(m : ℝ)) := by rw [hpow_inv, mul_assoc]
          _ ≤ ε * t ^ (-(m : ℝ)) :=
              mul_le_mul_of_nonneg_right hbox_le (Real.rpow_nonneg ht_pos.le _)

/-- **Lemma 4.1.** Let `Γ₀` be a proper convex cone in `ℝ^m` (`m > 0`), `u`
be convex and continuous on `D = B_1^d × (Γ₀ ∩ B_1^m)`, and `K` be a compact subset of
`DInt = B_1^d × (int Γ₀ ∩ B_1^m)`. Under the transverse contractions
`transverseShrink d m t` (`σ_t(y, z) = (y, t • z)`), the Aleksandrov Monge–Ampère mass of
`σ_t(K)` satisfies `(MA_u(σ_t(K))).toReal = o(t ^ (-m))` as `t → 0⁺`. -/
theorem mongeAmpereMeasure_transverseShrink_isLittleO {d m : ℕ} (hm : 0 < m)
    {Γ₀ : Set (EuclideanSpace ℝ (Fin m))} (hΓ₀ : IsProperConvexCone Γ₀)
    {u : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hu_conv : ConvexOn ℝ {p | ‖p.fst‖ < 1 ∧ p.snd ∈ Γ₀ ∧ ‖p.snd‖ < 1} u)
    (hu_cont : ContinuousOn u {p | ‖p.fst‖ < 1 ∧ p.snd ∈ Γ₀ ∧ ‖p.snd‖ < 1})
    {K : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    [DecidablePred (· ∈ {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) |
      ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1})]
    (hK : IsCompact K)
    (hKD : K ⊆ {p | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1}) :
    (fun t : ℝ ↦ (TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) |
          ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1}
        then (u x : EReal) else ⊤)
      (transverseShrink d m t '' K)).toReal) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(m : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mongeAmpereMeasure_transverseShrink_eventually_le hm hΓ₀ hu_conv hu_cont hK hKD ε hε] with
    t ht_pos hle
  have ht_rpow_pos : 0 < t ^ (-(m : ℝ)) := Real.rpow_pos_of_pos ht_pos _
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ht_rpow_pos.le]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_pos hε ht_rpow_pos).le)

/-! ### 3. Theorem A(2) and Frontier-Distance Non-Existence -/

private lemma measurable_norm_snd_rpow (d m : ℕ) (α : ℝ) :
    Measurable (fun x : ProdSpace d m ↦ ENNReal.ofReal (‖x.snd‖ ^ α)) :=
  ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin m))).continuous.norm.measurable.pow_const α).ennreal_ofReal

private lemma setLIntegral_transverseShrink_norm_rpow {d m : ℕ} (α : ℝ)
    {K : Set (ProdSpace d m)} (hK : MeasurableSet K) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in transverseShrink d m t '' K, ENNReal.ofReal (‖x.snd‖ ^ α) ∂volume =
      ENNReal.ofReal (t ^ (α + (m : ℝ))) *
        ∫⁻ x in K, ENNReal.ofReal (‖x.snd‖ ^ α) ∂volume := by
  have hfderiv : ∀ x ∈ K,
      HasFDerivWithinAt (transverseShrink d m t) (transverseShrinkCLM d m t) K x := by
    rw [← transverseShrinkCLM_eq]
    exact fun x _ ↦ (transverseShrinkCLM d m t).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK hfderiv
    (injOn_transverseShrink d m ht.ne' K)]
  simp only [abs_det_transverseShrinkCLM d m ht, transverseShrink_apply, WithLp.toLp_snd]
  have hcongr : ∀ x : ProdSpace d m,
      ENNReal.ofReal (t ^ m) * ENNReal.ofReal (‖t • x.snd‖ ^ α) =
        ENNReal.ofReal (t ^ (α + (m : ℝ))) * ENNReal.ofReal (‖x.snd‖ ^ α) := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg ht.le m), ← Real.rpow_natCast t m,
      ← Real.rpow_add ht, add_comm]
  simp_rw [hcongr]
  exact MeasureTheory.lintegral_const_mul _ (measurable_norm_snd_rpow d m α)

private lemma scaled_cone_subsets {d m : ℕ} (hm : 0 < m) {Ω₁ : Set (ProdSpace d m)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {Γ₀ : Set (EuclideanSpace ℝ (Fin m))}
    (hΓ₀ : IsProperConvexCone Γ₀) {rU ε₀ s : ℝ} (hs_pos : 0 < s) (hs_rU : s ≤ rU)
    (hs_ε₀ : s ≤ ε₀) (hballU : Metric.ball 0 rU ⊆ U)
    (hUcone : ∀ y ∈ U, ∀ z ∈ Γ₀, 0 < ‖z‖ → ‖z‖ < ε₀ → WithLp.toLp 2 (y, z) ∈ Ω₁)
    {S : ProdSpace d m ≃ᵃ[ℝ] ProdSpace d m} (hS_eq : ∀ p, S p = s • p) :
    {p : ProdSpace d m | ‖p.fst‖ < 1 ∧ p.snd ∈ Γ₀ ∧ ‖p.snd‖ < 1} ⊆ closure (S.symm '' Ω₁) ∧
      {p : ProdSpace d m | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1} ⊆ S.symm '' Ω₁ := by
  have hΓ₀c : IsConvexCone Γ₀ := (isProperConvexCone_iff.1 hΓ₀).1
  have hmem_Ω₂ (p : ProdSpace d m) (hpf : ‖p.fst‖ < 1) (hpΓ : p.snd ∈ Γ₀) (hpz : p.snd ≠ 0)
      (hps : ‖p.snd‖ < 1) : p ∈ S.symm '' Ω₁ := by
    have hS_p : S p = WithLp.toLp 2 (s • p.fst, s • p.snd) := by
      rw [hS_eq]; apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
    refine ⟨S p, hS_p ▸ hUcone (s • p.fst) (hballU (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]; nlinarith))
      (s • p.snd) ((isConvexCone_iff.1 hΓ₀c).2.2.2 _ hpΓ s hs_pos)
      (by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]; exact mul_pos hs_pos (norm_pos_iff.2 hpz))
      (by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]; nlinarith), S.symm_apply_apply p⟩
  refine ⟨fun p ⟨hpf, hpΓ, hps⟩ ↦ ?_, fun p ⟨hpf, hpint, hps⟩ ↦
    hmem_Ω₂ p hpf (interior_subset hpint) (ne_zero_of_mem_interior_properCone hm hΓ₀ hpint) hps⟩
  by_cases hpz : p.snd = 0
  · obtain ⟨z₁, hz₁⟩ := (isConvexCone_iff.1 hΓ₀c).2.2.1
    have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.2 (ne_zero_of_mem_interior_properCone hm hΓ₀ hz₁)
    let seq : ℕ → ProdSpace d m := fun k ↦
      WithLp.toLp 2 (p.fst, (((k : ℝ) + 2)⁻¹ * (2 * ‖z₁‖)⁻¹) • z₁)
    have htend : Tendsto seq atTop (𝓝 p) := by
      have h0 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹ * (2 * ‖z₁‖)⁻¹) • z₁) atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
            (2 * ‖z₁‖)⁻¹).smul_const z₁
      have hp_eq : p = WithLp.toLp 2 (p.fst, 0) :=
        WithLp.ofLp_injective 2 (Prod.ext rfl (by simpa using congrArg WithLp.ofLp hpz))
      rw [hp_eq]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _ |>.comp
        (tendsto_const_nhds.prodMk_nhds h0)
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    let c_k : ℝ := ((k : ℝ) + 2)⁻¹ * (2 * ‖z₁‖)⁻¹
    have hk_pos : 0 < (k : ℝ) + 2 := by positivity
    have hck_pos : 0 < c_k := mul_pos (inv_pos.2 hk_pos) (inv_pos.2 (mul_pos zero_lt_two hz₁_pos))
    refine hmem_Ω₂ (seq k) hpf
      ((isConvexCone_iff.1 hΓ₀c).2.2.2 z₁ (interior_subset hz₁) c_k hck_pos)
      (smul_ne_zero hck_pos.ne' (norm_pos_iff.1 hz₁_pos)) ?_
    change ‖c_k • z₁‖ < 1
    rw [norm_smul, Real.norm_of_nonneg hck_pos.le,
      show c_k * ‖z₁‖ = (((k : ℝ) + 2) * 2)⁻¹ by dsimp only [c_k]; field_simp [hz₁_pos.ne'],
      inv_lt_one_iff₀]
    right; linarith [Nat.cast_nonneg (α := ℝ) k]
  · exact subset_closure (hmem_Ω₂ p hpf hpΓ hpz hps)

private lemma exists_compact_ball_in_prodConeBall {d m : ℕ} (hm : 0 < m)
    {Γ₀ : Set (EuclideanSpace ℝ (Fin m))} (hΓ₀ : IsProperConvexCone Γ₀) {α : ℝ} (hα_neg : α < 0) :
    ∃ K : Set (ProdSpace d m), IsCompact K ∧
      K ⊆ {p | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1} ∧
      0 < (volume K).toReal ∧ ∀ q ∈ K, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (‖q.snd‖ ^ α) := by
  have hΓ₀c : IsConvexCone Γ₀ := (isProperConvexCone_iff.1 hΓ₀).1
  obtain ⟨z_in, hz_in⟩ := (isConvexCone_iff.1 hΓ₀c).2.2.1
  have hz_pos : 0 < ‖z_in‖ := norm_pos_iff.2 (ne_zero_of_mem_interior_properCone hm hΓ₀ hz_in)
  let z_c : EuclideanSpace ℝ (Fin m) := (2 * ‖z_in‖)⁻¹ • z_in
  have hzc_pos : 0 < (2 * ‖z_in‖)⁻¹ := inv_pos.2 (mul_pos zero_lt_two hz_pos)
  have hzc_norm : ‖z_c‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hzc_pos.le]; field_simp [hz_pos.ne']
  let p_c : ProdSpace d m := WithLp.toLp 2 (0, z_c)
  have hpc : p_c ∈ {p : ProdSpace d m | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1} :=
    ⟨by simp [p_c], smul_mem_interior_cone hΓ₀c hz_in hzc_pos, by simp [p_c, hzc_norm]; norm_num⟩
  obtain ⟨rK, hrK, hballK⟩ := Metric.mem_nhds_iff.1 (isOpen_prodConeBall.mem_nhds hpc)
  let ρK : ℝ := min (rK / 2) (1 / 4)
  have hρK_pos : 0 < ρK := lt_min (half_pos hrK) (by norm_num)
  let K : Set (ProdSpace d m) := Metric.closedBall p_c ρK
  have hK_comp : IsCompact K := isCompact_closedBall p_c ρK
  have hK_sub : K ⊆ {p | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1} := fun q hq ↦
    hballK (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hrK)) hq)
  have hvol : 0 < (volume K).toReal := ENNReal.toReal_pos
    ((Metric.measure_ball_pos volume p_c hρK_pos).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne' hK_comp.measure_lt_top.ne
  refine ⟨K, hK_comp, hK_sub, hvol, fun q hq ↦ ?_⟩
  have hsnd_le : ‖q.snd - z_c‖ ≤ 1 / 4 := by
    have hdist : dist q p_c ≤ ρK := hq
    have h1 : dist q.snd z_c ≤ dist q p_c := by
      rw [WithLp.prod_dist_eq_of_L2]
      exact (show dist q.snd z_c = √(0 + dist q.snd p_c.snd ^ 2) by
        simp [p_c, Real.sqrt_sq dist_nonneg]).trans_le
        (Real.sqrt_le_sqrt (add_le_add_left (sq_nonneg _) _))
    exact (dist_eq_norm q.snd z_c ▸ h1).trans (hdist.trans (min_le_right _ _))
  have htri : ‖z_c‖ ≤ ‖q.snd‖ + ‖q.snd - z_c‖ := by
    have := norm_add_le q.snd (z_c - q.snd)
    rwa [add_sub_cancel, norm_sub_rev] at this
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (by linarith [hzc_norm]) (hK_sub hq).2.2.le hα_neg.le)

/-- **Theorem A(2) (`\label{thm_A}` part `\label{item_thmA2}`).** Let `Ω ⊆ ℝ^n` be a bounded convex
domain, `F ⊆ frontier Ω` be a `d`-dimensional flat boundary piece (`0 ≤ d < n`, in particular
`n ≥ 2`), supported by the affine subspace `L`, and let `α ≤ 2d - 2n` and `M > 0`. Then there does
not exist any convex function `u` on `Ω`, continuous on `closure Ω`, satisfying the Aleksandrov
subsolution inequality `M dist(x, L)^α dV ≤ MA_u` on `Ω`. -/
theorem theorem_A_part2 {n d : ℕ} (hd : d < n)
    {Ω F : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hF : IsFlatBoundaryPiece Ω F L d)
    {α M : ℝ} (hα : α ≤ 2 * (d : ℝ) - 2 * (n : ℝ)) (hM : 0 < M) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
      (volume.restrict Ω).withDensity
        (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α)) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) := by
  classical
  rintro ⟨u, hu_conv, hu_cont, hMA⟩
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hd
  set m : ℕ := n - d
  have hm : 0 < m := by omega
  obtain ⟨hΩdom, _⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, hΩne⟩ := isConvexDomain_iff.1 hΩdom
  obtain ⟨_, hdim, hFeq, ⟨x₀, hx₀rel⟩⟩ := isFlatBoundaryPiece_iff.1 hF
  obtain ⟨_, hx₀L, r₀, hr₀, hballF⟩ := mem_relInterior_iff.1 hx₀rel
  let Φ := splitAffineIsometryEquiv hd.le L hdim x₀
  let Ω₁ : Set (ProdSpace d m) := Φ '' Ω
  let u₁ : ProdSpace d m → ℝ := u ∘ Φ.symm
  have hΩ₁o : IsOpen Ω₁ := Φ.toHomeomorph.isOpenMap Ω hΩo
  have hΩ₁c : Convex ℝ Ω₁ := hΩc.affine_image Φ.toAffineMap
  have hU'_fr : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) ∈ frontier Ω₁ := fun y hy ↦ by
    let p : ProdSpace d m := WithLp.toLp 2 (y, 0)
    have hpL : Φ.symm p ∈ L := by
      rw [splitAffineIsometryEquiv_mem_subspace_iff hd.le L hdim hx₀L]; simp [Φ, p]
    have hx₀_eq : x₀ = Φ.symm 0 := (Φ.symm_apply_apply x₀).symm.trans
      (congrArg Φ.symm (splitAffineIsometryEquiv_apply_base hd.le L hdim x₀))
    have hpB : Φ.symm p ∈ Metric.ball x₀ r₀ := by
      rw [Metric.mem_ball, hx₀_eq, Φ.symm.isometry.dist_eq, WithLp.prod_dist_eq_of_L2]
      simpa [p, dist_zero_right, Real.sqrt_sq (norm_nonneg _)] using hy
    rw [show frontier Ω₁ = Φ '' frontier Ω from (Φ.toHomeomorph.image_frontier Ω).symm]
    exact ⟨Φ.symm p, (hFeq ▸ hballF ⟨hpB, hpL⟩).1, Φ.apply_symm_apply p⟩
  obtain ⟨U, Γ₀, ε₀, hUo, _, h0U, _, hΓ₀, hε₀, hUcone⟩ :=
    exists_open_convex_properCone_subset hΩ₁o hΩ₁c (hΩne.image Φ) Metric.isOpen_ball
      (Metric.mem_ball_self hr₀) hU'_fr
  obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds h0U)
  let s : ℝ := min rU ε₀
  have hs_pos : 0 < s := lt_min hrU hε₀
  let S : ProdSpace d m ≃ᵃ[ℝ] ProdSpace d m :=
    (LinearEquiv.smulOfNeZero (K := ℝ) (M := ProdSpace d m) s hs_pos.ne').toAffineEquiv
  have hS_eq : ∀ p : ProdSpace d m, S p = s • p := fun _ ↦ rfl
  let hH_Ssymm : ProdSpace d m ≃ₜ ProdSpace d m :=
    Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs_pos.ne')
  have hH_S : Continuous S := continuous_id.const_smul s
  let Ω₂ : Set (ProdSpace d m) := S.symm '' Ω₁
  let u₂ : ProdSpace d m → ℝ := u₁ ∘ S
  have hΩ₂c : Convex ℝ Ω₂ := hΩ₁c.affine_image S.symm.toAffineMap
  let D : Set (ProdSpace d m) := {p | ‖p.fst‖ < 1 ∧ p.snd ∈ Γ₀ ∧ ‖p.snd‖ < 1}
  let DInt : Set (ProdSpace d m) := {p | ‖p.fst‖ < 1 ∧ p.snd ∈ interior Γ₀ ∧ ‖p.snd‖ < 1}
  have hΓ₀c : IsConvexCone Γ₀ := (isProperConvexCone_iff.1 hΓ₀).1
  obtain ⟨hD_sub_cl, hDInt_sub_Ω₂⟩ := scaled_cone_subsets hm hΓ₀ hs_pos (min_le_left _ _)
    (min_le_right _ _) hballU hUcone hS_eq
  have hu₁_conv : ConvexOn ℝ Ω₁ u₁ := by
    refine ⟨hΩ₁c, fun p hp q hq a b ha hb hab ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hp; obtain ⟨y, hy, rfl⟩ := hq
    have hcomb : Φ.symm (a • Φ x + b • Φ y) = a • x + b • y := by
      simpa [Φ] using Convex.combo_affine_apply (f := Φ.symm.toAffineMap) (x := Φ x) (y := Φ y) hab
    simpa [u₁, hcomb] using hu_conv.2 hx hy ha hb hab
  have hu₁_cont : ContinuousOn u₁ (closure Ω₁) := by
    rw [show closure Ω₁ = Φ '' closure Ω from (Φ.toHomeomorph.image_closure Ω).symm]
    exact hu_cont.comp Φ.symm.continuous.continuousOn
      (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [Φ] using hx)
  have hu₂_conv_Ω₂ : ConvexOn ℝ Ω₂ u₂ := by
    refine ⟨hΩ₂c, fun p hp q hq a b ha hb hab ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hp; obtain ⟨y, hy, rfl⟩ := hq
    have hcomb : S (a • S.symm x + b • S.symm y) = a • x + b • y := by
      rw [hS_eq, smul_add, smul_comm s a, smul_comm s b, ← hS_eq, ← hS_eq,
        S.apply_symm_apply, S.apply_symm_apply]
    simpa [u₂, hcomb] using hu₁_conv.2 hx hy ha hb hab
  have hu₂_cont_cl : ContinuousOn u₂ (closure Ω₂) := by
    have hcl_eq : closure Ω₂ = hH_Ssymm '' closure Ω₁ := (hH_Ssymm.image_closure Ω₁).symm
    rw [hcl_eq]
    exact hu₁_cont.comp hH_S.continuousOn fun _ ⟨x, hx, hxy⟩ ↦ by
      rw [← hxy]; change S (s⁻¹ • x) ∈ closure Ω₁; rwa [hS_eq, smul_inv_smul₀ hs_pos.ne']
  have hD_conv : Convex ℝ D := fun p hp q hq a b ha hb hab ↦
    ⟨by simpa [dist_zero_right] using (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1)
          (by simpa [dist_zero_right] using hp.1) (by simpa [dist_zero_right] using hq.1) ha hb hab,
      (isConvexCone_iff.1 hΓ₀c).2.1 hp.2.1 hq.2.1 ha hb hab,
      by have hp' : p.snd ∈ Metric.ball 0 1 := by simpa [dist_zero_right] using hp.2.2
         have hq' : q.snd ∈ Metric.ball 0 1 := by simpa [dist_zero_right] using hq.2.2
         simpa [dist_zero_right] using
           (convex_ball (0 : EuclideanSpace ℝ (Fin m)) 1) hp' hq' ha hb hab⟩
  have hu₂_conv_D : ConvexOn ℝ D u₂ :=
    (hu₂_conv_Ω₂.closure_of_continuousOn hu₂_cont_cl).subset hD_sub_cl hD_conv
  have hMA₁ : (volume.restrict Ω₁).withDensity (fun p ↦ ENNReal.ofReal (M * ‖p.snd‖ ^ α)) ≤
      TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ Ω₁ then (u₁ p : EReal) else ⊤) := by
    refine le_trans (withDensity_mono (ae_restrict_of_forall_mem hΩ₁o.measurableSet fun p _ ↦ ?_))
      ((withDensity_le_mongeAmpereMeasure_iff_affineIsometryEquiv Φ Ω u
        (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α))).2 hMA)
    dsimp only; rw [infDist_subspace_eq_norm_snd hd.le L hdim hx₀L (Φ.symm p), Φ.apply_symm_apply]
  have hα_neg : α < 0 := by linarith [show (d : ℝ) < (n : ℝ) from Nat.cast_lt.2 hd, hn_pos]
  obtain ⟨K, hK_comp, hK_sub, hvolK_pos, hK_rpow_ge_one⟩ :=
    exists_compact_ball_in_prodConeBall hm hΓ₀ hα_neg
  let C₀ : ℝ := M * s ^ (α + 2 * (d : ℝ) + 2 * (m : ℝ)) * (volume K).toReal
  have hC₀_pos : 0 < C₀ := mul_pos (mul_pos hM (Real.rpow_pos_of_pos hs_pos _)) hvolK_pos
  obtain ⟨t, hMA_upper, ht_pos, ht_lt1⟩ := ((mongeAmpereMeasure_transverseShrink_eventually_le
    hm hΓ₀ hu₂_conv_D (hu₂_cont_cl.mono hD_sub_cl) hK_comp hK_sub (C₀ / 2)
    (half_pos hC₀_pos)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  let Kt := transverseShrink d m t '' K
  have hKt_comp : IsCompact Kt := hK_comp.image (continuous_transverseShrink d m t)
  have hKt_meas : MeasurableSet Kt := hKt_comp.isClosed.measurableSet
  have hKt_sub_DInt : Kt ⊆ DInt := by
    rintro _ ⟨q, hqK, rfl⟩
    obtain ⟨hq1, hq2, hq3⟩ := hK_sub hqK
    refine ⟨by rw [transverseShrink_apply]; exact hq1,
      by rw [transverseShrink_apply]; exact smul_mem_interior_cone hΓ₀c hq2 ht_pos, ?_⟩
    rw [transverseShrink_apply]; change ‖t • q.snd‖ < 1
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; nlinarith [ht_lt1, norm_nonneg q.snd]
  have hMA_DInt_eq : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ DInt then (u₂ x : EReal) else ⊤) Kt =
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω₂ then (u₂ x : EReal) else ⊤) Kt := by
    rw [TauCeti.mongeAmpereMeasure_ite_eq_restrict volume isOpen_prodConeBall
      (convex_prodConeBall_open hΓ₀) hDInt_sub_Ω₂ hu₂_conv_Ω₂,
      Measure.restrict_apply hKt_meas, Set.inter_eq_left.2 hKt_sub_DInt]
  have hfun_S : (fun x ↦ if x ∈ Ω₂ then (u₂ x : EReal) else ⊤) =
      (fun y ↦ if y ∈ Ω₁ then (u₁ y : EReal) else ⊤) ∘ S := by
    funext x
    have hmem : x ∈ Ω₂ ↔ S x ∈ Ω₁ :=
      ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy, fun hx ↦ ⟨S x, hx, S.symm_apply_apply x⟩⟩
    by_cases hx : S x ∈ Ω₁ <;> simp [hx, hmem.2, mt hmem.1, u₂]
  have hdet_S : |LinearMap.det (S.linear : ProdSpace d m →ₗ[ℝ] ProdSpace d m)| = s ^ (d + m) := by
    have hlin : (S.linear : ProdSpace d m →ₗ[ℝ] ProdSpace d m) = s • LinearMap.id := rfl
    have hfin : Module.finrank ℝ (ProdSpace d m) = d + m := by
      rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
        finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, hfin, abs_of_pos (pow_pos hs_pos _)]
  have hSKt_sub_Ω₁ : S '' Kt ⊆ Ω₁ := by
    rintro _ ⟨x, hxKt, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hDInt_sub_Ω₂ (hKt_sub_DInt hxKt); simpa [← hyx] using hy
  have hSKt_meas : MeasurableSet (S '' Kt) := (hKt_comp.image hH_S).isClosed.measurableSet
  have hSKt_lintegral :
      ∫⁻ z in S '' Kt, ENNReal.ofReal (M * ‖z.snd‖ ^ α) ∂volume =
        ENNReal.ofReal (M * s ^ (α + (d : ℝ) + (m : ℝ)) * t ^ (α + (m : ℝ))) *
          ∫⁻ q in K, ENNReal.ofReal (‖q.snd‖ ^ α) ∂volume := by
    let SCLM : ProdSpace d m →L[ℝ] ProdSpace d m := s • ContinuousLinearMap.id ℝ (ProdSpace d m)
    have hfderiv_S : ∀ x ∈ Kt, HasFDerivWithinAt S SCLM Kt x :=
      fun x _ ↦ SCLM.hasFDerivAt.hasFDerivWithinAt
    have hdet_SCLM : |SCLM.det| = s ^ (d + m) := hdet_S
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hKt_meas
      hfderiv_S S.injective.injOn]
    have hcongr : ∀ x : ProdSpace d m,
        ENNReal.ofReal |SCLM.det| * ENNReal.ofReal (M * ‖(S x).snd‖ ^ α) =
          ENNReal.ofReal (M * s ^ (α + (d : ℝ) + (m : ℝ))) * ENNReal.ofReal (‖x.snd‖ ^ α) :=
      fun x ↦ by
        rw [hdet_SCLM, hS_eq x]
        change ENNReal.ofReal (s ^ (d + m)) * ENNReal.ofReal (M * ‖s • x.snd‖ ^ α) = _
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, Real.mul_rpow hs_pos.le (norm_nonneg _),
          ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hM.le (Real.rpow_nonneg hs_pos.le _)),
          ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le _)]
        congr 2
        rw [← Real.rpow_natCast s (d + m), Nat.cast_add, mul_left_comm, ← Real.rpow_add hs_pos]
        ring_nf
    simp_rw [hcongr]
    rw [MeasureTheory.lintegral_const_mul _ (measurable_norm_snd_rpow d m α),
      setLIntegral_transverseShrink_norm_rpow α hK_comp.isClosed.measurableSet ht_pos,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hMA_lower : ENNReal.ofReal (C₀ * t ^ (-(m : ℝ))) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ DInt then (u₂ x : EReal) else ⊤) Kt := by
    rw [hMA_DInt_eq, hfun_S, TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ S hKt_meas,
      hdet_S]
    have h1 := hMA₁ (S '' Kt)
    rw [withDensity_apply _ hSKt_meas, Measure.restrict_restrict hSKt_meas,
      Set.inter_eq_left.2 hSKt_sub_Ω₁, hSKt_lintegral] at h1
    have hK_ge : volume K ≤ ∫⁻ q in K, ENNReal.ofReal (‖q.snd‖ ^ α) ∂volume :=
      (setLIntegral_one K).symm.trans_le <| setLIntegral_mono_ae
        (measurable_norm_snd_rpow d m α).aemeasurable (Eventually.of_forall hK_rpow_ge_one)
    have ht_pow_le : t ^ (-(m : ℝ)) ≤ t ^ (α + (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt1.le
        (by have : (d : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hd.le
            linarith)
    calc ENNReal.ofReal (C₀ * t ^ (-(m : ℝ)))
        = ENNReal.ofReal (s ^ (d + m)) *
            (ENNReal.ofReal (M * s ^ (α + (d : ℝ) + (m : ℝ)) * t ^ (-(m : ℝ))) * volume K) := by
          rw [(ENNReal.ofReal_toReal hK_comp.measure_lt_top.ne).symm,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [C₀]; rw [← Real.rpow_natCast s (d + m), Nat.cast_add]
          have hs_eq : s ^ ((d : ℝ) + (m : ℝ)) * s ^ (α + (d : ℝ) + (m : ℝ)) =
              s ^ (α + 2 * (d : ℝ) + 2 * (m : ℝ)) := by
            rw [← Real.rpow_add hs_pos]; congr 1; ring
          rw [← hs_eq]; ring
      _ ≤ ENNReal.ofReal (s ^ (d + m)) *
            (ENNReal.ofReal (M * s ^ (α + (d : ℝ) + (m : ℝ)) * t ^ (α + (m : ℝ))) *
              ∫⁻ q in K, ENNReal.ofReal (‖q.snd‖ ^ α) ∂volume) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left ht_pow_le (by positivity))) hK_ge zero_le zero_le) zero_le
      _ ≤ ENNReal.ofReal (s ^ (d + m)) *
            TauCeti.mongeAmpereMeasure volume
              (fun z ↦ if z ∈ Ω₁ then (u₁ z : EReal) else ⊤) (S '' Kt) :=
          mul_le_mul_of_nonneg_left h1 zero_le
  have hcontra : ENNReal.ofReal (C₀ * t ^ (-(m : ℝ))) ≤
      ENNReal.ofReal (C₀ / 2 * t ^ (-(m : ℝ))) := hMA_lower.trans hMA_upper
  have ht_rpow_pos : 0 < t ^ (-(m : ℝ)) := Real.rpow_pos_of_pos ht_pos _
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_pos (half_pos hC₀_pos) ht_rpow_pos).le).1 hcontra
  nlinarith

/-- **Frontier-distance non-existence (Remark 1.3 after `\label{thm_A}`).** Let `Ω ⊆ ℝ^n` be a
bounded convex domain with a `d`-dimensional flat boundary piece `F ⊆ frontier Ω` (`0 ≤ d < n`, in
particular `n ≥ 2`), and let `α ≤ 2d - 2n` and `M > 0`. Then there does not exist any convex
function `u` on `Ω`, continuous on `closure Ω`, satisfying `M dist(x, frontier Ω)^α dV ≤ MA_u` on
`Ω`. -/
theorem theorem_A_part2_frontier_dist {n d : ℕ} (hd : d < n)
    {Ω F : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hF : IsFlatBoundaryPiece Ω F L d)
    {α M : ℝ} (hα : α ≤ 2 * (d : ℝ) - 2 * (n : ℝ)) (hM : 0 < M) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
      (volume.restrict Ω).withDensity
        (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (frontier Ω) ^ α)) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) := by
  rintro ⟨u, hu_conv, hu_cont, hMA⟩
  apply theorem_A_part2 hd hΩ hF hα hM
  refine ⟨u, hu_conv, hu_cont, le_trans ?_ hMA⟩
  obtain ⟨hΩdom, _⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, _, _⟩ := isConvexDomain_iff.1 hΩdom
  have hα_neg : α < 0 := by linarith [show (d : ℝ) < (n : ℝ) from Nat.cast_lt.2 hd]
  have hfr_ne : (frontier Ω).Nonempty := by
    obtain ⟨_, _, hFeq, x₀, hx₀rel⟩ := isFlatBoundaryPiece_iff.1 hF
    exact ⟨x₀, (hFeq ▸ (mem_relInterior_iff.1 hx₀rel).1).1⟩
  refine withDensity_mono (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx ↦ ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM.le)
  have hdist_pos : 0 < Metric.infDist x (frontier Ω) := by
    rw [← isClosed_frontier.notMem_iff_infDist_pos hfr_ne]
    exact fun h ↦ h.2 (hΩo.interior_eq.symm ▸ hx)
  exact Real.rpow_le_rpow_of_nonpos hdist_pos
    (hF.infDist_frontier_le_infDist_subspace hΩdom hx) hα_neg.le

end Papers.arxiv_2610_12165
end
