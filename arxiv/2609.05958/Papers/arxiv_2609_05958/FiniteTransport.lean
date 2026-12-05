/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.Algebra.Structures
import Papers.arxiv_2609_05958.FlowPushforward
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Finite and Relative Transport of Smooth Vector Fields

Formalization of Section 2 (Lemmas 2.1 and 2.2) of Zeyu Zeng, *Single Lie Brackets on Closed
Manifolds* (`arXiv:2609.05958`, `main.tex`, lines 134–209):
solving the Lie bracket equation `[D, S] = E` near a compact set `K ⊆ O` where `S(f) = 1`, both
with support control in `{f ≥ e}` / `{f ≤ -e}` and relatively to a compact subset `A ⊆ K ∩ f⁻¹(0)`
near which the target field vanishes.

## Main declarations

- `Manifold.finiteDimensional_of_compact_boundaryless`:
  finite dimensionality of the model space `E` of a nonempty compact Hausdorff boundaryless
  manifold.
- `VectorField.exists_mlieBracket_eq_near`:
  finite transport primitive `[D, S] = E_vf` on an open neighborhood of `K`.
- `VectorField.exists_mlieBracket_eq_near_of_tsupport_ge`:
  finite transport primitive near `K` with vanishing near `K ∩ {|f| < e / 2}` when
  `tsupport (⇑E_vf) ⊆ {x | e ≤ f x}` (`e > 0`).
- `VectorField.exists_mlieBracket_eq_near_of_tsupport_le`:
  analogous finite transport primitive when `tsupport (⇑E_vf) ⊆ {x | f x ≤ -e}` (`e > 0`).
- `VectorField.exists_mlieBracket_eq_near_relative`:
  relative transport primitive `[C, S] = E_vf` near `K` with `C = 0` near a compact subset
  `A ⊆ K` contained in `f⁻¹(0)` when `E_vf = 0` on a neighborhood of `A`.

## Source correspondence

- Section 2, Lemma 2.1 (`\label{lem:finite}`, lines 134–166):
  `VectorField.exists_mlieBracket_eq_near`,
  `VectorField.exists_mlieBracket_eq_near_of_tsupport_ge`,
  `VectorField.exists_mlieBracket_eq_near_of_tsupport_le`.
- Section 2, Lemma 2.2 (`\label{lem:relative}`, lines 168–209):
  `VectorField.exists_mlieBracket_eq_near_relative`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Interval Manifold Topology

namespace Papers.arxiv_2609_05958

open _root_.AddCircle _root_.Manifold _root_.VectorField

namespace Manifold

/-- A nonempty compact Hausdorff boundaryless manifold is modelled on a finite-dimensional real
normed space: a compact neighborhood of `x` inside `(extChartAt I x).source` maps to a compact
neighborhood of `extChartAt I x x` in `E`, yielding a compact closed ball in `E`. -/
theorem finiteDimensional_of_compact_boundaryless
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [Nonempty M] :
    FiniteDimensional ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let c := extChartAt I x
  obtain ⟨L, hL_comp, _, hxL, hL_src⟩ := exists_compact_closed_between
    (isCompact_singleton (x := x)) (isOpen_extChartAt_source (I := I) x)
    (singleton_subset_iff.2 (mem_extChartAt_source (I := I) x))
  have hL_nhds : L ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 (hxL rfl)
  have himg_comp : IsCompact (c '' L) :=
    hL_comp.image_of_continuousOn ((continuousOn_extChartAt (I := I) x).mono hL_src)
  have himg_nhds : c '' L ∈ 𝓝 (c x) :=
    extChartAt_image_nhds_mem_nhds_of_mem_interior_range (I := I)
      (mem_extChartAt_source (I := I) x) (by simp [I.range_eq_univ]) hL_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 himg_nhds
  have hball_comp : IsCompact (Metric.closedBall (c x) (r / 2)) :=
    himg_comp.of_isClosed_subset Metric.isClosed_closedBall
      ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub)
  exact FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hr_pos) hball_comp

end Manifold

namespace VectorField

section TransportHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma mlieBracket_sum_left [CompleteSpace E] [IsManifold I 2 M]
    {ι : Type*} (s : Finset ι) (V : ι → Π x : M, TangentSpace I x)
    (hV : ∀ i ∈ s, MDiff (T% (V i))) (W : Π x : M, TangentSpace I x) (x : M) :
    VectorField.mlieBracket I (fun y ↦ ∑ i ∈ s, V i y) W x =
      ∑ i ∈ s, VectorField.mlieBracket I (V i) W x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun y : M ↦ (∑ i ∈ (∅ : Finset ι), V i y)) = (0 : Π y : M, TangentSpace I y) := by
      funext y
      exact Finset.sum_empty
    rw [h0, Finset.sum_empty]
    exact congr_fun (mlieBracket_zero_left (I := I) (W := W)) x
  | insert i s hi ih =>
    have hsum_eq : (fun y ↦ ∑ j ∈ insert i s, V j y) = V i + fun y ↦ ∑ j ∈ s, V j y := by
      funext y
      exact Finset.sum_insert hi
    have hi_diff : MDiffAt (T% (V i)) x := hV i (Finset.mem_insert_self i s) x
    have hs_diff : MDiffAt (T% (fun y ↦ ∑ j ∈ s, V j y)) x :=
      MDifferentiableAt.sum_section fun j hj ↦ hV j (Finset.mem_insert_of_mem hj) x
    rw [hsum_eq, mlieBracket_add_left hi_diff hs_diff, Finset.sum_insert hi,
      ih fun j hj ↦ hV j (Finset.mem_insert_of_mem hj)]

private lemma apply_globalFlow_eq_add_of_mapsTo [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {O : Set M} {f : M → ℝ} (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    {x : M} {t : ℝ}
    (ht : ∀ s ∈ Set.uIcc 0 t, TauCeti.globalFlow S hS hc s x ∈ O) :
    f (TauCeti.globalFlow S hS hc t x) = f x + t := by
  let γ : ℝ → M := fun s ↦ TauCeti.globalFlow S hS hc s x
  let g : ℝ → ℝ := (f ∘ γ) - id
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt g 0 s := by
    intro s hs
    have hsO : γ s ∈ O := ht s hs
    have hmd : MDifferentiableAt I 𝓘(ℝ) f (γ s) :=
      TauCeti.mdifferentiableAt_of_mvfderiv_apply_ne_zero (by rw [hSf _ hsO]; norm_num)
    have h1 := TauCeti.Manifold.hasDerivAt_comp_curve hmd
      (TauCeti.isMIntegralCurve_globalFlow hS hc x s)
    rw [hSf _ hsO] at h1
    simpa only [g, sub_self] using h1.sub (hasDerivAt_id s)
  have hnorm : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hderiv s hs).differentiableAt)
      (fun s hs ↦ by rw [(hderiv s hs).deriv, norm_zero])
      left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  have hgt : g t = f (γ t) - t := rfl
  have hg0 : g 0 = f x := by
    change f (γ 0) - 0 = f x
    simp [γ]
  linarith

private lemma exists_symm_time_band_mapsTo [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {C O : Set M} (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ e > 0, ∀ t ∈ Set.Icc (-e) e, ∀ x ∈ C, TauCeti.globalFlow S hS hc t x ∈ O := by
  let φ := TauCeti.globalFlow S hS hc
  have hcont : Continuous (fun p : ℝ × M ↦ φ p.1 p.2) :=
    (TauCeti.contMDiff_globalFlow_uncurry hc le_rfl hS).continuous
  have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ C ⊆ (fun p : ℝ × M ↦ φ p.1 p.2) ⁻¹' O := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have ht0 : t = 0 := ht
    change φ t x ∈ O
    rw [ht0, Flow.map_zero_apply]
    exact hCO hx
  obtain ⟨u, v, hu_open, _, h0u, hCv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hC (hO.preimage hcont) hsub
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hu_open 0 (h0u rfl)
  refine ⟨r / 2, half_pos hr_pos, fun t ht x hx ↦ ?_⟩
  have htu : t ∈ u := by
    refine hr_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, hr_pos], by linarith [ht.2, hr_pos]⟩
  exact huv (mk_mem_prod htu (hCv hx))

private lemma exists_neg_time_band_mapsTo [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {C O : Set M} (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (-δ) 0, ∀ x ∈ C, TauCeti.globalFlow S hS hc t x ∈ O := by
  obtain ⟨δ, hδ, h⟩ := exists_symm_time_band_mapsTo S hS hc hC hO hCO
  exact ⟨δ, hδ, fun t ht x hx ↦ h t ⟨ht.1, ht.2.trans hδ.le⟩ x hx⟩

private def transportStep [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    (δ : ℝ) (χ : C^∞⟮I, M; ℝ⟯) (W₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ℕ → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯
  | 0 => W₀
  | j + 1 =>
    ⟨fun x ↦ χ x • flowPushforward S (hS.of_le (by simp)) hc δ (transportStep S hS hc δ χ W₀ j) x,
      χ.contMDiff.smul_section
        (contMDiff_flowPushforward_slice S hS hc δ (transportStep S hS hc δ χ W₀ j).contMDiff)⟩

private lemma transportStep_zero [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    (δ : ℝ) (χ : C^∞⟮I, M; ℝ⟯) (W₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    transportStep S hS hc δ χ W₀ 0 = W₀ := rfl

private lemma transportStep_succ_apply [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    (δ : ℝ) (χ : C^∞⟮I, M; ℝ⟯) (W₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (j : ℕ) (x : M) :
    transportStep S hS hc δ χ W₀ (j + 1) x =
      χ x • flowPushforward S (hS.of_le (by simp)) hc δ (transportStep S hS hc δ χ W₀ j) x := rfl

private lemma tsupport_transportStep_subset_ge [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {O U : Set M} {f : M → ℝ} (hf : Continuous f)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hflowU : ∀ t ∈ Set.Icc (-δ) 0, ∀ y ∈ closure U,
      TauCeti.globalFlow S (hS.of_le (by simp)) hc t y ∈ O)
    {χ : C^∞⟮I, M; ℝ⟯} (hχU : tsupport (⇑χ) ⊆ U)
    {W₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} {a₀ : ℝ}
    (hW₀_supp : W₀.tsupport ⊆ {x | a₀ ≤ f x}) :
    ∀ j, (transportStep S hS hc δ χ W₀ j).tsupport ⊆ {x | a₀ + j * δ ≤ f x}
  | 0 => by simpa only [transportStep_zero, Nat.cast_zero, zero_mul, add_zero] using hW₀_supp
  | j + 1 => by
    let hS1 := hS.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let φ := TauCeti.globalFlow S hS1 hc
    have ih := tsupport_transportStep_subset_ge S hS hc hf hSf hδ hflowU hχU hW₀_supp j
    rw [ContMDiffSection.tsupport_def]
    refine closure_minimal ?_ (isClosed_le continuous_const hf)
    intro y hy
    rw [mem_ofPred_eq, transportStep_succ_apply] at hy
    have hχy : χ y ≠ 0 := fun h0 ↦ hy (by rw [h0, zero_smul])
    have hPy : flowPushforward S hS1 hc δ (transportStep S hS hc δ χ W₀ j) y ≠ 0 :=
      fun h0 ↦ hy (by rw [h0, smul_zero])
    have hyU : y ∈ U := hχU (subset_tsupport (⇑χ) hχy)
    have hWj_ne : transportStep S hS hc δ χ W₀ j (φ (-δ) y) ≠ 0 := fun h0 ↦
      hPy (flowPushforward_eq_zero_of_apply_eq_zero S hS1 hc h0)
    have hWj_mem : φ (-δ) y ∈ (transportStep S hS hc δ χ W₀ j).tsupport := by
      rw [ContMDiffSection.tsupport_def]
      exact subset_closure hWj_ne
    have hfx_ge : a₀ + j * δ ≤ f (φ (-δ) y) := ih hWj_mem
    have hmaps : ∀ s ∈ Set.uIcc 0 (-δ), φ s y ∈ O := by
      intro s hs
      rw [uIcc_of_ge (neg_nonpos.2 hδ.le)] at hs
      exact hflowU s hs y (subset_closure hyU)
    have hf_step : f (φ (-δ) y) = f y + (-δ) :=
      apply_globalFlow_eq_add_of_mapsTo S hS1 hc hSf hmaps
    rw [mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
    linarith

private lemma tsupport_transportStep_subset_const_ge [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {O U : Set M} {f : M → ℝ} (hf : Continuous f)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hflowU : ∀ t ∈ Set.Icc (-δ) 0, ∀ y ∈ closure U,
      TauCeti.globalFlow S (hS.of_le (by simp)) hc t y ∈ O)
    {χ : C^∞⟮I, M; ℝ⟯} (hχU : tsupport (⇑χ) ⊆ U)
    {W₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} {e : ℝ}
    (hW₀_supp : W₀.tsupport ⊆ {x | e ≤ f x}) (j : ℕ) :
    (transportStep S hS hc δ χ W₀ j).tsupport ⊆ {x | e ≤ f x} :=
  (tsupport_transportStep_subset_ge S hS hc hf hSf hδ hflowU hχU hW₀_supp j).trans fun x hx ↦ by
    have hj : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ.le
    rw [mem_ofPred_eq] at hx ⊢
    linarith

private lemma flowPushforward_eq_zero_of_gt_sup [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {O U : Set M} {f : M → ℝ} (hf : Continuous f)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hflowU : ∀ t ∈ Set.Icc (-δ) 0, ∀ y ∈ closure U,
      TauCeti.globalFlow S (hS.of_le (by simp)) hc t y ∈ O)
    {χ : C^∞⟮I, M; ℝ⟯} (hχU : tsupport (⇑χ) ⊆ U)
    {W₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} {a₀ : ℝ}
    (hW₀_supp : W₀.tsupport ⊆ {x | a₀ ≤ f x})
    {q : ℕ} {x : M} (hxU : x ∈ U) (hq : f x < a₀ + (q + 1 : ℕ) * δ) :
    flowPushforward S (hS.of_le (by simp)) hc δ (transportStep S hS hc δ χ W₀ q) x = 0 := by
  let hS1 := hS.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let φ := TauCeti.globalFlow S hS1 hc
  refine flowPushforward_eq_zero_of_apply_eq_zero S hS1 hc ?_
  refine (transportStep S hS hc δ χ W₀ q).eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hge := tsupport_transportStep_subset_ge S hS hc hf hSf hδ hflowU hχU hW₀_supp q hmem
  have hmaps : ∀ s ∈ Set.uIcc 0 (-δ), φ s x ∈ O := by
    intro s hs
    rw [uIcc_of_ge (neg_nonpos.2 hδ.le)] at hs
    exact hflowU s hs x (subset_closure hxU)
  have hf_step : f (φ (-δ) x) = f x + (-δ) :=
    apply_globalFlow_eq_add_of_mapsTo S hS1 hc hSf hmaps
  rw [mem_ofPred_eq] at hge
  rw [Nat.cast_add, Nat.cast_one] at hq
  linarith

private lemma sum_sub_transportStep_eq [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {δ : ℝ} {χ : C^∞⟮I, M; ℝ⟯} {W₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    {x : M} (hχ1 : χ x = 1) :
    ∀ q : ℕ,
      (∑ j ∈ Finset.range (q + 1),
        (transportStep S hS hc δ χ W₀ j x -
          flowPushforward S (hS.of_le (by simp)) hc δ (transportStep S hS hc δ χ W₀ j) x)) =
      W₀ x - flowPushforward S (hS.of_le (by simp)) hc δ (transportStep S hS hc δ χ W₀ q) x
  | 0 => by simp [transportStep_zero]
  | q + 1 => by
    rw [Finset.sum_range_succ, sum_sub_transportStep_eq S hS hc hχ1 q,
      transportStep_succ_apply, hχ1, one_smul]
    abel

private lemma transportPrimitive_mlieBracket_eq [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {δ : ℝ} {χ : C^∞⟮I, M; ℝ⟯} {W₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (q : ℕ) {U₁ : Set M}
    (hχ1 : ∀ x ∈ U₁, χ x = 1)
    (hvanish : ∀ x ∈ U₁,
      flowPushforward S (hS.of_le (by simp)) hc δ (transportStep S hS hc δ χ W₀ q) x = 0) :
    ∀ x ∈ U₁,
      VectorField.mlieBracket I
        (fun y ↦ ∑ j ∈ Finset.range (q + 1),
          flowTransportIntegral S (hS.of_le (by simp)) hc δ (transportStep S hS hc δ χ W₀ j) y)
        S x = W₀ x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let hS2 := hS.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  let hS1 := hS2.of_le one_le_two
  intro x hx
  have hdiff : ∀ j ∈ Finset.range (q + 1),
      MDiff (T% (flowTransportIntegral S hS1 hc δ (transportStep S hS hc δ χ W₀ j))) := fun j _ ↦
    (contMDiff_flowTransportIntegral S hS hc δ
      (transportStep S hS hc δ χ W₀ j).contMDiff).mdifferentiable (by simp)
  rw [mlieBracket_sum_left (Finset.range (q + 1)) _ hdiff S x]
  have hterm : ∀ j ∈ Finset.range (q + 1),
      VectorField.mlieBracket I
        (flowTransportIntegral S hS1 hc δ (transportStep S hS hc δ χ W₀ j)) S x =
        transportStep S hS hc δ χ W₀ j x -
          flowPushforward S hS1 hc δ (transportStep S hS hc δ χ W₀ j) x := fun j _ ↦
    mlieBracket_flowTransportIntegral_apply S hS2 hc δ
      ((transportStep S hS hc δ χ W₀ j).contMDiff.of_le (by simp)) x
  rw [Finset.sum_congr rfl hterm, sum_sub_transportStep_eq S hS hc (hχ1 x hx) q,
    hvanish x hx, sub_zero]

private lemma core_finite_transport [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
    {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (S : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    (E_vf : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ∃ (D : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (U_out : Set M),
      IsOpen U_out ∧ K ⊆ U_out ∧ U_out ⊆ O ∧
      (∀ x ∈ U_out, VectorField.mlieBracket I D S x = E_vf x) ∧
      (∀ {e : ℝ}, 0 < e → tsupport (⇑E_vf) ⊆ {x | e ≤ f x} →
        ∀ x ∈ U_out, |f x| < e / 2 → D x = 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hS1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)) :=
    S.contMDiff.of_le (by simp)
  have hc : TauCeti.IsCompleteVectorField S :=
    TauCeti.isCompleteVectorField_of_compactSpace hS1
  obtain ⟨U, hU_open, hKU, hclUO, hclU_comp⟩ :=
    exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨δ, hδ_pos, hflowU⟩ := exists_neg_time_band_mapsTo S hS1 hc hclU_comp hO hclUO
  obtain ⟨χ_fn, hχ_smooth, hχ_one, _, hχU, _⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset I hU_open hKU
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨χ_fn, hχ_smooth⟩
  obtain ⟨ρ_fn, hρ_smooth, hρ_one, _, _, _⟩ :=
    hclU_comp.exists_contMDiff_one_nhds_tsupport_subset I hO hclUO
  let ρ : C^∞⟮I, M; ℝ⟯ := ⟨ρ_fn, hρ_smooth⟩
  let W₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := ρ • E_vf
  let U_out : Set M := U ∩ interior {y | χ y = 1} ∩ interior {y | ρ y = 1}
  have hU_out_open : IsOpen U_out := (hU_open.inter isOpen_interior).inter isOpen_interior
  have hKU_out : K ⊆ U_out := fun x hx ↦
    ⟨⟨hKU hx, subset_interior_iff_mem_nhdsSet.2 hχ_one hx⟩,
      subset_interior_iff_mem_nhdsSet.2 hρ_one (subset_closure (hKU hx))⟩
  have hU_out_O : U_out ⊆ O := fun x hx ↦ hclUO (subset_closure hx.1.1)
  have hW₀_eq : ∀ x ∈ U_out, W₀ x = E_vf x := by
    intro x hx
    have hρx : ρ x = 1 := interior_subset hx.2
    rw [ContMDiffSection.smul_apply, hρx, one_smul]
  by_cases hW₀_zero : W₀ = 0
  · refine ⟨0, U_out, hU_out_open, hKU_out, hU_out_O, ?_, fun _ _ _ _ _ ↦ rfl⟩
    intro x hx
    have hEx : E_vf x = 0 := by
      rw [← hW₀_eq x hx, hW₀_zero, ContMDiffSection.coe_zero, Pi.zero_apply]
    rw [hEx]
    exact congr_fun (mlieBracket_zero_left (I := I) (W := S)) x
  · have hW₀_nonempty : W₀.tsupport.Nonempty :=
      nonempty_iff_ne_empty.2 (ContMDiffSection.tsupport_eq_empty_iff.not.2 hW₀_zero)
    have hW₀_comp : IsCompact W₀.tsupport := W₀.isClosed_tsupport.isCompact
    obtain ⟨x_min, _, hx_min⟩ :=
      hW₀_comp.exists_isMinOn hW₀_nonempty hf.continuous.continuousOn
    let a₀ : ℝ := f x_min
    have hW₀_supp_a₀ : W₀.tsupport ⊆ {x | a₀ ≤ f x} := fun x hx ↦ hx_min hx
    obtain ⟨x_max, _, hx_max⟩ :=
      isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
    let M_sup : ℝ := f x_max
    obtain ⟨q, hq⟩ := exists_nat_gt ((M_sup - a₀) / δ)
    have hq_ineq : M_sup < a₀ + (q + 1 : ℕ) * δ := by
      have h1 : M_sup - a₀ < q * δ := (div_lt_iff₀ hδ_pos).1 hq
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    let D_fn : Π x : M, TangentSpace I x := fun x ↦
      ∑ j ∈ Finset.range (q + 1),
        flowTransportIntegral S hS1 hc δ (transportStep S S.contMDiff hc δ χ W₀ j) x
    have hD_smooth : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, D_fn x⟩ : TangentBundle I M)) :=
      ContMDiff.sum_section fun j _ ↦
        contMDiff_flowTransportIntegral S S.contMDiff hc δ
          (transportStep S S.contMDiff hc δ χ W₀ j).contMDiff
    let D : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := ⟨D_fn, hD_smooth⟩
    have hvanish_top : ∀ x ∈ U_out,
        flowPushforward S hS1 hc δ (transportStep S S.contMDiff hc δ χ W₀ q) x = 0 := by
      intro x hx
      have hx_le : f x ≤ M_sup := hx_max (mem_univ x)
      exact flowPushforward_eq_zero_of_gt_sup S S.contMDiff hc hf.continuous hSf hδ_pos
        hflowU hχU hW₀_supp_a₀ hx.1.1 (hx_le.trans_lt hq_ineq)
    have hχ1_out : ∀ x ∈ U_out, χ x = 1 := fun x hx ↦ interior_subset hx.1.2
    have hbr_W₀ := transportPrimitive_mlieBracket_eq S S.contMDiff hc q hχ1_out hvanish_top
    refine ⟨D, U_out, hU_out_open, hKU_out, hU_out_O, ?_, ?_⟩
    · intro x hx
      exact (hbr_W₀ x hx).trans (hW₀_eq x hx)
    · intro e _ hE_supp x hx hfx_abs
      have hW₀_supp_e : W₀.tsupport ⊆ {y | e ≤ f y} := by
        refine (ContMDiffSection.tsupport_smul_function_subset ρ E_vf).trans ?_
        refine inter_subset_right.trans ?_
        rw [ContMDiffSection.tsupport_def]
        exact hE_supp
      change ∑ j ∈ Finset.range (q + 1),
        flowTransportIntegral S hS1 hc δ (transportStep S S.contMDiff hc δ χ W₀ j) x = 0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine flowTransportIntegral_eq_zero_of_forall_eq_zero S hS1 hc fun t ht ↦ ?_
      rw [uIcc_of_le hδ_pos.le] at ht
      refine (transportStep S S.contMDiff hc δ χ W₀ j).eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hge := tsupport_transportStep_subset_const_ge S S.contMDiff hc hf.continuous hSf
        hδ_pos hflowU hχU hW₀_supp_e j hmem
      have hmaps : ∀ s ∈ Set.uIcc 0 (-t), TauCeti.globalFlow S hS1 hc s x ∈ O := by
        intro s hs
        rw [uIcc_of_ge (neg_nonpos.2 ht.1)] at hs
        exact hflowU s ⟨by linarith [ht.2, hs.1], hs.2⟩ x (subset_closure hx.1.1)
      have hf_step : f (TauCeti.globalFlow S hS1 hc (-t) x) = f x + (-t) :=
        apply_globalFlow_eq_add_of_mapsTo S hS1 hc hSf hmaps
      have hfx_lt : f x < e / 2 := (abs_lt.1 hfx_abs).2
      rw [mem_ofPred_eq] at hge
      linarith [ht.1]

private lemma mvfderiv_invariant_cutoff_eq_zero [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x)
    (hS : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)))
    (hc : TauCeti.IsCompleteVectorField S)
    {O : Set M} (hO : IsOpen O) {f η₀ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hη₀ : ContMDiff I 𝓘(ℝ) ∞ η₀)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1) :
    let Ψ : M → M := fun q ↦ TauCeti.globalFlow S (hS.of_le (by simp)) hc (-f q) q
    ∀ p ∈ O, mvfderiv I (η₀ ∘ Ψ) p (S p) = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let hS1 := hS.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let φ := TauCeti.globalFlow S hS1 hc
  intro Ψ p hp
  have hΨ_smooth : ContMDiff I I ∞ Ψ :=
    (TauCeti.contMDiff_globalFlow_uncurry hc le_top hS).comp (hf.neg.prodMk contMDiff_id)
  have hη_mdiff : MDifferentiableAt I 𝓘(ℝ) (η₀ ∘ Ψ) (φ 0 p) := by
    rw [Flow.map_zero_apply]
    exact (hη₀.comp hΨ_smooth p).mdifferentiableAt (by simp)
  have hcurve := TauCeti.Manifold.hasDerivAt_comp_curve hη_mdiff
    (TauCeti.isMIntegralCurve_globalFlow hS1 hc p 0)
  have hcurve0 : HasDerivAt (fun t : ℝ ↦ (η₀ ∘ Ψ) (φ t p))
      (mvfderiv I (η₀ ∘ Ψ) p (S p)) 0 := by
    have hval : ((fun y ↦ mvfderiv I (η₀ ∘ Ψ) y (S y)) (φ 0 p)) =
        mvfderiv I (η₀ ∘ Ψ) p (S p) := by
      rw [Flow.map_zero_apply]
    exact hcurve.congr_deriv hval
  have hφ_cont : Continuous (fun t : ℝ ↦ φ t p) :=
    φ.continuous continuous_id continuous_const
  have hO_nhds : (fun t : ℝ ↦ φ t p) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    (hO.preimage hφ_cont).mem_nhds (by simpa [mem_preimage] using hp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hO_nhds
  have hconst_ball : ∀ t ∈ Metric.ball (0 : ℝ) r, Ψ (φ t p) = Ψ p := by
    intro t ht
    have hmaps : ∀ s ∈ Set.uIcc 0 t, φ s p ∈ O := by
      intro s hs
      refine hr_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht ⊢
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [uIcc_of_le ht0] at hs
        exact ⟨by linarith [hs.1, hr_pos], by linarith [hs.2, ht.2]⟩
      · rw [uIcc_of_ge ht0.le] at hs
        exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, hr_pos]⟩
    have hft : f (φ t p) = f p + t :=
      apply_globalFlow_eq_add_of_mapsTo S hS1 hc hSf hmaps
    dsimp only [Ψ]
    rw [← Flow.map_add, hft]
    exact congrArg (fun u ↦ φ u p) (by ring)
  have hev : (fun t : ℝ ↦ (η₀ ∘ Ψ) (φ t p)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (η₀ ∘ Ψ) p := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    exact congrArg η₀ (hconst_ball t ht)
  exact ((hasDerivAt_const (0 : ℝ) ((η₀ ∘ Ψ) p)).congr_of_eventuallyEq hev).unique hcurve0
    |>.symm

private lemma exists_invariant_cutoff_and_strip [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M] [CompactSpace M]
    {O : Set M} (hO : IsOpen O)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (S : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    (E_vf : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    {A : Set M} (hA : IsCompact A) (hAf : ∀ x ∈ A, f x = 0)
    (hE₀ : ∀ᶠ x in 𝓝ˢ A, E_vf x = 0) :
    ∃ (η : M → ℝ) (W_η : Set M) (e : ℝ),
      ContMDiff I 𝓘(ℝ) ∞ η ∧
      (∀ p ∈ O, mvfderiv I η p (S p) = 0) ∧
      IsOpen W_η ∧ A ⊆ W_η ∧ (∀ x ∈ W_η, η x = 1) ∧
      0 < e ∧ ∀ p : M, |f p| ≤ e → η p • E_vf p = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hS1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, S y⟩ : TangentBundle I M)) :=
    S.contMDiff.of_le (by simp)
  have hc : TauCeti.IsCompleteVectorField S :=
    TauCeti.isCompleteVectorField_of_compactSpace hS1
  let φ := TauCeti.globalFlow S hS1 hc
  obtain ⟨U₀, hU₀_open, hAU₀, hE_zero_U₀⟩ := eventually_nhdsSet_iff_exists.1 hE₀
  obtain ⟨η₀, hη₀_smooth, hη₀_one, hη₀_comp, hη₀_supp, _⟩ :=
    hA.exists_contMDiff_one_nhds_tsupport_subset I hU₀_open hAU₀
  let Ψ : M → M := fun p ↦ φ (-f p) p
  have hΨ_smooth : ContMDiff I I ∞ Ψ :=
    (TauCeti.contMDiff_globalFlow_uncurry hc le_top S.contMDiff).comp (hf.neg.prodMk contMDiff_id)
  let η : M → ℝ := η₀ ∘ Ψ
  have hη_smooth : ContMDiff I 𝓘(ℝ) ∞ η := hη₀_smooth.comp hΨ_smooth
  have hSη_zero : ∀ p ∈ O, mvfderiv I η p (S p) = 0 :=
    mvfderiv_invariant_cutoff_eq_zero S S.contMDiff hc hO hf hη₀_smooth hSf
  have hΨ_id_A : ∀ x ∈ A, Ψ x = x := by
    intro x hx
    dsimp only [Ψ]
    rw [hAf x hx, neg_zero, Flow.map_zero_apply]
  let W_η : Set M := Ψ ⁻¹' interior {y | η₀ y = 1}
  have hW_η_open : IsOpen W_η := isOpen_interior.preimage hΨ_smooth.continuous
  have hAW_η : A ⊆ W_η := by
    intro x hx
    rw [mem_preimage, hΨ_id_A x hx]
    exact subset_interior_iff_mem_nhdsSet.2 hη₀_one hx
  have hη_one_W : ∀ x ∈ W_η, η x = 1 := fun x hx ↦ interior_subset hx
  obtain ⟨e, he_pos, hflow_η₀⟩ :=
    exists_symm_time_band_mapsTo S hS1 hc hη₀_comp hU₀_open hη₀_supp
  refine ⟨η, W_η, e, hη_smooth, hSη_zero, hW_η_open, hAW_η, hη_one_W, he_pos, ?_⟩
  intro p hfp
  by_cases hηp : η p = 0
  · rw [hηp, zero_smul]
  · have hΨp_supp : Ψ p ∈ tsupport η₀ := subset_tsupport η₀ hηp
    have hp_eq : φ (f p) (Ψ p) = p := by
      dsimp only [Ψ]
      rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
    have hp_U₀ : p ∈ U₀ := hp_eq ▸ hflow_η₀ (f p) (abs_le.1 hfp) (Ψ p) hΨp_supp
    rw [hE_zero_U₀ p hp_U₀, smul_zero]

end TransportHelpers

section FiniteAndRelativeTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- **Finite transport with positive support control**: on a compact smooth boundaryless manifold
`M`, if `K ⊆ O` with `K` compact and `O` open, `S(f) = 1` on `O`, and `E_vf` is supported in
`{x | e ≤ f x}` for `e > 0`, there exists a smooth vector field `D` satisfying `[D, S] = E_vf` on
an open neighborhood `U` of `K` and vanishing on an open neighborhood `V` of
`K ∩ {x | |f x| < e / 2}`. -/
theorem exists_mlieBracket_eq_near_of_tsupport_ge
    {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (S : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    (E_vf : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    {e : ℝ} (he : 0 < e) (hE_supp : tsupport (⇑E_vf) ⊆ {x | e ≤ f x}) :
    ∃ (D : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (U V : Set M),
      IsOpen U ∧ K ⊆ U ∧ (∀ x ∈ U, VectorField.mlieBracket I D S x = E_vf x) ∧
      IsOpen V ∧ K ∩ {x | |f x| < e / 2} ⊆ V ∧ ∀ x ∈ V, D x = 0 := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, ∅, ∅, isOpen_empty, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x,
      isOpen_empty, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  obtain ⟨D, U, hU_open, hKU, _, hbr, hvan⟩ :=
    core_finite_transport hK hO hKO hf S hSf E_vf
  let V : Set M := U ∩ {x | |f x| < e / 2}
  have hV_open : IsOpen V :=
    hU_open.inter (isOpen_lt (continuous_abs.comp hf.continuous) continuous_const)
  have hKV : K ∩ {x | |f x| < e / 2} ⊆ V := fun x hx ↦ ⟨hKU hx.1, hx.2⟩
  refine ⟨D, U, V, hU_open, hKU, hbr, hV_open, hKV, fun x hx ↦ hvan he hE_supp x hx.1 hx.2⟩

/-- **Finite transport with negative support control**: on a compact smooth boundaryless manifold
`M`, if `K ⊆ O` with `K` compact and `O` open, `S(f) = 1` on `O`, and `E_vf` is supported in
`{x | f x ≤ -e}` for `e > 0`, there exists a smooth vector field `D` satisfying `[D, S] = E_vf` on
an open neighborhood `U` of `K` and vanishing on an open neighborhood `V` of
`K ∩ {x | |f x| < e / 2}`. -/
theorem exists_mlieBracket_eq_near_of_tsupport_le
    {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (S : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    (E_vf : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    {e : ℝ} (he : 0 < e) (hE_supp : tsupport (⇑E_vf) ⊆ {x | f x ≤ -e}) :
    ∃ (D : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (U V : Set M),
      IsOpen U ∧ K ⊆ U ∧ (∀ x ∈ U, VectorField.mlieBracket I D S x = E_vf x) ∧
      IsOpen V ∧ K ∩ {x | |f x| < e / 2} ⊆ V ∧ ∀ x ∈ V, D x = 0 := by
  have hSf_neg : ∀ x ∈ O, mvfderiv I (-f) x ((-S) x) = 1 := by
    intro x hx
    rw [mvfderiv_neg, neg_apply, ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, neg_neg]
    exact hSf x hx
  have hE_supp_neg : tsupport (⇑E_vf) ⊆ {x | e ≤ (-f) x} := by
    refine hE_supp.trans fun x hx ↦ ?_
    rw [mem_ofPred_eq] at hx ⊢
    change e ≤ -f x
    linarith
  obtain ⟨D₀, U, V, hU_open, hKU, hbr, hV_open, hKV, hD₀_zero⟩ :=
    exists_mlieBracket_eq_near_of_tsupport_ge hK hO hKO hf.neg (-S) hSf_neg E_vf he hE_supp_neg
  refine ⟨-D₀, U, V, hU_open, hKU, ?_, hV_open, ?_, ?_⟩
  · intro x hx
    change VectorField.mlieBracket I (-⇑D₀) ⇑S x = E_vf x
    have hbr_x : VectorField.mlieBracket I (⇑D₀) (-⇑S) x = E_vf x := hbr x hx
    rw [mlieBracket_neg_left]
    rw [mlieBracket_neg_right] at hbr_x
    exact hbr_x
  · refine Subset.trans ?_ hKV
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hx2 : |f x| < e / 2 := hx.2
    change |-f x| < e / 2
    rwa [abs_neg]
  · intro x hx
    simp [hD₀_zero x hx]

/-- **Finite transport**: on a compact smooth boundaryless manifold `M`, if `K ⊆ O` with `K`
compact and `O` open, and `S(f) = 1` on `O` for a smooth function `f` and smooth vector field `S`,
then for every smooth vector field `E_vf` there exists a smooth vector field `D` with
`[D, S] = E_vf` on an open neighborhood `U` of `K`. -/
theorem exists_mlieBracket_eq_near
    {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (S : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    (E_vf : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ∃ (D : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (U : Set M),
      IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, VectorField.mlieBracket I D S x = E_vf x := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, ∅, isOpen_empty, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  obtain ⟨D, U, hU_open, hKU, _, hbr, _⟩ :=
    core_finite_transport hK hO hKO hf S hSf E_vf
  exact ⟨D, U, hU_open, hKU, hbr⟩

/-- **Relative transport**: on a compact smooth boundaryless manifold `M`, under the hypotheses of
finite transport (`K ⊆ O` with `K` compact and `O` open, `S(f) = 1` on `O`), if `A ⊆ K` is compact
with `f = 0` on `A` and `E_vf` vanishes on a neighborhood of `A`, then there exists a smooth vector
field `C` satisfying `[C, S] = E_vf` on an open neighborhood `U` of `K` and vanishing on an open
neighborhood `V` of `A`. -/
theorem exists_mlieBracket_eq_near_relative
    {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (S : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1)
    (E_vf : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    {A : Set M} (hA : IsCompact A) (hAK : A ⊆ K) (hAf : ∀ x ∈ A, f x = 0)
    (hE₀ : ∀ᶠ x in 𝓝ˢ A, E_vf x = 0) :
    ∃ (C : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (U V : Set M),
      IsOpen U ∧ K ⊆ U ∧ (∀ x ∈ U, VectorField.mlieBracket I C S x = E_vf x) ∧
      IsOpen V ∧ A ⊆ V ∧ ∀ x ∈ V, C x = 0 := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, ∅, ∅, isOpen_empty, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x,
      isOpen_empty, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨η, W_η, e, hη_smooth, hSη_zero, hW_η_open, hAW_η, hη_one_W, he_pos, hηE_strip⟩ :=
    exists_invariant_cutoff_and_strip hO hf S hSf E_vf hA hAf hE₀
  let ζ_pos : ℝ → ℝ := fun t ↦ Real.smoothTransition (t / e)
  have hζ_pos_smooth : ContMDiff I 𝓘(ℝ) ∞ (ζ_pos ∘ f) :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const e)).contMDiff.comp hf
  let E_pos : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
    ⟨fun p ↦ (ζ_pos (f p) * η p) • E_vf p,
      (hζ_pos_smooth.mul hη_smooth).smul_section E_vf.contMDiff⟩
  let E_neg : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
    ⟨fun p ↦ ((1 - ζ_pos (f p)) * η p) • E_vf p,
      ((contMDiff_const.sub hζ_pos_smooth).mul hη_smooth).smul_section E_vf.contMDiff⟩
  have hE_pos_supp : tsupport (⇑E_pos) ⊆ {p | e ≤ f p} := by
    refine closure_minimal ?_ (isClosed_le continuous_const hf.continuous)
    intro p hp
    have hp_ne : (ζ_pos (f p) * η p) • E_vf p ≠ 0 := hp
    rw [mem_ofPred_eq]
    by_contra! hlt
    rcases le_or_gt (f p) 0 with hle0 | hgt0
    · have hζ0 : ζ_pos (f p) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle0 he_pos.le)
      exact hp_ne (by rw [hζ0, zero_mul, zero_smul])
    · have hstrip : η p • E_vf p = 0 :=
        hηE_strip p (abs_le.2 ⟨by linarith [he_pos], hlt.le⟩)
      exact hp_ne (by rw [mul_smul, hstrip, smul_zero])
  have hE_neg_supp : tsupport (⇑E_neg) ⊆ {p | f p ≤ -e} := by
    refine closure_minimal ?_ (isClosed_le hf.continuous continuous_const)
    intro p hp
    have hp_ne : ((1 - ζ_pos (f p)) * η p) • E_vf p ≠ 0 := hp
    rw [mem_ofPred_eq]
    by_contra! hgt
    rcases le_or_gt (f p) e with hle_e | hgt_e
    · have hstrip : η p • E_vf p = 0 := hηE_strip p (abs_le.2 ⟨hgt.le, hle_e⟩)
      exact hp_ne (by rw [mul_smul, hstrip, smul_zero])
    · have hζ1 : ζ_pos (f p) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div he_pos).2 hgt_e.le)
      exact hp_ne (by rw [hζ1, sub_self, zero_mul, zero_smul])
  obtain ⟨Q, U_Q, hUQ_open, hKUQ, hbr_Q⟩ :=
    exists_mlieBracket_eq_near hK hO hKO hf S hSf E_vf
  obtain ⟨C_pos, U_pos, V_pos, hUpos_open, hKUpos, hbr_pos, hVpos_open, hKVpos, hCpos_zero⟩ :=
    exists_mlieBracket_eq_near_of_tsupport_ge hK hO hKO hf S hSf E_pos he_pos hE_pos_supp
  obtain ⟨C_neg, U_neg, V_neg, hUneg_open, hKUneg, hbr_neg, hVneg_open, hKVneg, hCneg_zero⟩ :=
    exists_mlieBracket_eq_near_of_tsupport_le hK hO hKO hf S hSf E_neg he_pos hE_neg_supp
  let Q_scaled : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
    ⟨fun p ↦ (1 - η p) • Q p, (contMDiff_const.sub hη_smooth).smul_section Q.contMDiff⟩
  let C : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := Q_scaled + C_pos + C_neg
  let U : Set M := O ∩ U_Q ∩ U_pos ∩ U_neg
  have hU_open : IsOpen U := ((hO.inter hUQ_open).inter hUpos_open).inter hUneg_open
  have hKU : K ⊆ U := fun x hx ↦ ⟨⟨⟨hKO hx, hKUQ hx⟩, hKUpos hx⟩, hKUneg hx⟩
  let V : Set M := W_η ∩ V_pos ∩ V_neg
  have hV_open : IsOpen V := (hW_η_open.inter hVpos_open).inter hVneg_open
  have hAK_strip : A ⊆ K ∩ {x | |f x| < e / 2} := by
    intro x hx
    refine ⟨hAK hx, ?_⟩
    rw [mem_ofPred_eq, hAf x hx, abs_zero]
    exact half_pos he_pos
  have hAV : A ⊆ V := fun x hx ↦
    ⟨⟨hAW_η hx, hKVpos (hAK_strip hx)⟩, hKVneg (hAK_strip hx)⟩
  refine ⟨C, U, V, hU_open, hKU, ?_, hV_open, hAV, ?_⟩
  · intro x hx
    have hxO : x ∈ O := hx.1.1.1
    have hxUQ : x ∈ U_Q := hx.1.1.2
    have hxUpos : x ∈ U_pos := hx.1.2
    have hxUneg : x ∈ U_neg := hx.2
    have hdiff_Qs_Cpos : MDiffAt (T% ⇑(Q_scaled + C_pos)) x := (Q_scaled + C_pos).mdifferentiableAt
    have hdiff_Cneg : MDiffAt (T% ⇑C_neg) x := C_neg.mdifferentiableAt
    have hdiff_Qs : MDiffAt (T% ⇑Q_scaled) x := Q_scaled.mdifferentiableAt
    have hdiff_Cpos : MDiffAt (T% ⇑C_pos) x := C_pos.mdifferentiableAt
    change VectorField.mlieBracket I (⇑(Q_scaled + C_pos) + ⇑C_neg) ⇑S x = E_vf x
    rw [mlieBracket_add_left hdiff_Qs_Cpos hdiff_Cneg]
    change VectorField.mlieBracket I (⇑Q_scaled + ⇑C_pos) ⇑S x +
      VectorField.mlieBracket I ⇑C_neg ⇑S x = E_vf x
    rw [mlieBracket_add_left hdiff_Qs hdiff_Cpos, hbr_pos x hxUpos, hbr_neg x hxUneg]
    have hQs_eq : (⇑Q_scaled) = (fun p ↦ 1 - η p) • (⇑Q) := rfl
    have h1_sub_diff : MDiffAt (fun p ↦ 1 - η p) x :=
      ((contMDiff_const.sub hη_smooth) x).mdifferentiableAt (by simp)
    have hQ_diff : MDiffAt (T% ⇑Q) x := Q.mdifferentiableAt
    have hd_one_sub : mvfderiv I (fun p ↦ 1 - η p) x (S x) = 0 := by
      have hη_diff : MDiffAt η x := (hη_smooth x).mdifferentiableAt (by simp)
      have hfn_eq : (fun p ↦ 1 - η p) = (fun _ : M ↦ (1 : ℝ)) - η := rfl
      rw [hfn_eq, mvfderiv_sub mdifferentiableAt_const hη_diff, sub_apply,
        mvfderiv_const, zero_apply, hSη_zero x hxO, sub_zero]
    rw [hQs_eq, mlieBracket_smul_left h1_sub_diff hQ_diff, hd_one_sub, neg_zero, zero_smul,
      zero_add, hbr_Q x hxUQ]
    change (1 - η x) • E_vf x + (ζ_pos (f x) * η x) • E_vf x +
      ((1 - ζ_pos (f x)) * η x) • E_vf x = E_vf x
    rw [← add_smul, ← add_smul]
    have hsum_one : (1 - η x) + (ζ_pos (f x) * η x) + ((1 - ζ_pos (f x)) * η x) = 1 := by ring
    rw [hsum_one, one_smul]
  · intro x hx
    have hηx : η x = 1 := hη_one_W x hx.1.1
    have hCpx : C_pos x = 0 := hCpos_zero x hx.1.2
    have hCnx : C_neg x = 0 := hCneg_zero x hx.2
    change (1 - η x) • Q x + C_pos x + C_neg x = 0
    rw [hηx, sub_self, zero_smul, hCpx, hCnx, add_zero, add_zero]

end FiniteAndRelativeTransport

end VectorField

end Papers.arxiv_2609_05958
