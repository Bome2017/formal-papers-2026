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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Normal Component of the Lie Bracket on a Cylinder

Formalization of Section 4.1 of Zeyu Zeng, *Single Lie Brackets on Closed Manifolds*
(`arXiv:2609.05958`, `main.tex`, lines 305–550):
the normal-component bracket formula on `ℝ × E`, positivity on the transverse critical locus,
and the positive normal component lemma on the cylinder `C = [0, L] ×ˢ Set.univ`.

## Main declarations

- `VectorField.mlieBracket_prod_fst`, `VectorField.mlieBracket_prod_mk_fst`:
  first (normal) coordinate of the manifold Lie bracket `[Y, Z]` on `ℝ × E` in terms of
  `s`-derivatives and transverse directional derivatives.
- `VectorField.normalScalarBracket`, `VectorField.normalScalarBracket_apply`,
  `VectorField.normalScalarBracket_eq_ε_mul_mlieBracket_fst`:
  the scaled normal bracket functional `F(v)` for fixed transverse fields `A₀, B₀`.
- `VectorField.exists_normalScalarBracket_gt_half_of_zero_fderiv`:
  perturbation arranging `F(v) > 1 / 2` wherever `d_u v = 0` on `C` (Sard transversality for
  `m ≥ 2` and equal-dimensional Sard plus local jet perturbations for `m = 1`).
- `VectorField.exists_positive_normal_of_posOnTransverseZeroSet`:
  transverse gradient correction turning positivity on `{d_u v = 0}` into global positivity
  `1 / 2 ≤ ε * ds([Y, Z])` on `C`.
- `VectorField.exists_positive_normal_component`:
  extension of an exact pair `(Y_*, Z_*)` near a closed collar/exterior set `E ⊆ C` to global
  smooth vector fields `(Y, Z)` with `1 / 2 ≤ ε * ds([Y, Z])` everywhere on `C`.

## Source correspondence

- Section 4.1, Equation (4.1) (`\label{eq:normal}`):
  `VectorField.mlieBracket_prod_fst`, `VectorField.mlieBracket_prod_mk_fst`.
- Section 4.1, Equation (4.2) (`\label{eq:positivity-on-zero-set}`):
  `VectorField.exists_normalScalarBracket_gt_half_of_zero_fderiv`,
  `VectorField.exists_positive_normal_of_posOnTransverseZeroSet`.
- Section 4.1, Lemma 4.1 (`\label{lem:positive}`):
  `VectorField.exists_positive_normal_component`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

namespace Papers.arxiv_2609_05958

open _root_.AddCircle _root_.Manifold _root_.VectorField

namespace VectorField

section NormalBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First coordinate of the manifold Lie bracket of two differentiable vector fields `Y, Z` on
`ℝ × E`, decomposed as `det(v, v_s) + A(b) - B(a)` where `Y = (a, A)` and `Z = (b, B)`. -/
theorem mlieBracket_prod_fst {Y Z : ℝ × E → ℝ × E} {s : ℝ} {u : E}
    (hY : DifferentiableAt ℝ Y (s, u)) (hZ : DifferentiableAt ℝ Z (s, u)) :
    (VectorField.mlieBracket 𝓘(ℝ, ℝ × E) Y Z (s, u)).1 =
      (Y (s, u)).1 * deriv (fun s' ↦ (Z (s', u)).1) s -
        (Z (s, u)).1 * deriv (fun s' ↦ (Y (s', u)).1) s +
        fderiv ℝ (fun u' ↦ (Z (s, u')).1) u (Y (s, u)).2 -
        fderiv ℝ (fun u' ↦ (Y (s, u')).1) u (Z (s, u)).2 := by
  let Y' : ∀ p : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) p := Y
  let Z' : ∀ p : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) p := Z
  have hbr : VectorField.mlieBracket 𝓘(ℝ, ℝ × E) Y Z (s, u) =
      fderiv ℝ Z (s, u) (Y (s, u)) - fderiv ℝ Y (s, u) (Z (s, u)) := by
    change VectorField.mlieBracket 𝓘(ℝ, ℝ × E) Y' Z' (s, u) = _
    rw [VectorField.mlieBracket_eq_lieBracket]
    rfl
  have hfderiv_fst (W V : ℝ × E → ℝ × E) (hW : DifferentiableAt ℝ W (s, u)) :
      (fderiv ℝ W (s, u) (V (s, u))).1 =
        (V (s, u)).1 * deriv (fun s' ↦ (W (s', u)).1) s +
          fderiv ℝ (fun u' ↦ (W (s, u')).1) u (V (s, u)).2 := by
    have hW1 : DifferentiableAt ℝ (fun p ↦ (W p).1) (s, u) := differentiableAt_fst.comp (s, u) hW
    have hcomp : fderiv ℝ (fun p ↦ (W p).1) (s, u) (V (s, u)) =
        (fderiv ℝ W (s, u) (V (s, u))).1 := by
      have hf := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E)).comp (s, u) hW.hasFDerivAt
      change fderiv ℝ (Prod.fst ∘ W) (s, u) (V (s, u)) = (fderiv ℝ W (s, u) (V (s, u))).1
      rw [hf.fderiv]
      rfl
    rw [← hcomp, TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hW1 (V (s, u)),
      fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [hbr, Prod.fst_sub, hfderiv_fst Z Y hZ, hfderiv_fst Y Z hY]
  ring

/-- Decomposed form of the normal-component Lie bracket formula on `ℝ × E`:
for `Y(s, u) = (a(s, u), A(s, u))` and `Z(s, u) = (b(s, u), B(s, u))`,
`ds([Y, Z]) = a ∂_s b - b ∂_s a + A(b) - B(a)`. -/
theorem mlieBracket_prod_mk_fst {a b : ℝ × E → ℝ} {A B : ℝ × E → E} {s : ℝ} {u : E}
    (ha : DifferentiableAt ℝ a (s, u)) (hA : DifferentiableAt ℝ A (s, u))
    (hb : DifferentiableAt ℝ b (s, u)) (hB : DifferentiableAt ℝ B (s, u)) :
    (VectorField.mlieBracket 𝓘(ℝ, ℝ × E)
        (fun p ↦ (a p, A p)) (fun p ↦ (b p, B p)) (s, u)).1 =
      a (s, u) * deriv (fun s' ↦ b (s', u)) s -
        b (s, u) * deriv (fun s' ↦ a (s', u)) s +
        fderiv ℝ (fun u' ↦ b (s, u')) u (A (s, u)) -
        fderiv ℝ (fun u' ↦ a (s, u')) u (B (s, u)) :=
  mlieBracket_prod_fst (ha.prodMk hA) (hb.prodMk hB)

/-- The scaled normal bracket functional `F(v) = ε (det(v, v_s) + A₀(b) - B₀(a))` for a scalar
pair `v = (a, b) : ℝ × E → ℝ × ℝ` and fixed transverse fields `A₀, B₀ : ℝ × E → E`. -/
def normalScalarBracket (ε : ℝ) (A₀ B₀ : ℝ × E → E) (v : ℝ × E → ℝ × ℝ)
    (p : ℝ × E) : ℝ :=
  ε * ((v p).1 * deriv (fun s' ↦ (v (s', p.2)).2) p.1 -
    (v p).2 * deriv (fun s' ↦ (v (s', p.2)).1) p.1 +
    fderiv ℝ (fun u' ↦ (v (p.1, u')).2) p.2 (A₀ p) -
    fderiv ℝ (fun u' ↦ (v (p.1, u')).1) p.2 (B₀ p))

/-- Definition of `VectorField.normalScalarBracket`. -/
theorem normalScalarBracket_def (ε : ℝ) (A₀ B₀ : ℝ × E → E) (v : ℝ × E → ℝ × ℝ) :
    normalScalarBracket ε A₀ B₀ v = fun p ↦
      ε * ((v p).1 * deriv (fun s' ↦ (v (s', p.2)).2) p.1 -
        (v p).2 * deriv (fun s' ↦ (v (s', p.2)).1) p.1 +
        fderiv ℝ (fun u' ↦ (v (p.1, u')).2) p.2 (A₀ p) -
        fderiv ℝ (fun u' ↦ (v (p.1, u')).1) p.2 (B₀ p)) :=
  rfl

@[simp, grind =]
theorem normalScalarBracket_apply (ε : ℝ) (A₀ B₀ : ℝ × E → E) (v : ℝ × E → ℝ × ℝ)
    (p : ℝ × E) :
    normalScalarBracket ε A₀ B₀ v p =
      ε * ((v p).1 * deriv (fun s' ↦ (v (s', p.2)).2) p.1 -
        (v p).2 * deriv (fun s' ↦ (v (s', p.2)).1) p.1 +
        fderiv ℝ (fun u' ↦ (v (p.1, u')).2) p.2 (A₀ p) -
        fderiv ℝ (fun u' ↦ (v (p.1, u')).1) p.2 (B₀ p)) :=
  rfl

/-- Connection between `normalScalarBracket` and the manifold Lie bracket of `(v.1, A₀)` and
`(v.2, B₀)`. -/
theorem normalScalarBracket_eq_ε_mul_mlieBracket_fst {ε : ℝ} {A₀ B₀ : ℝ × E → E}
    {v : ℝ × E → ℝ × ℝ} {p : ℝ × E}
    (hv : DifferentiableAt ℝ v p) (hA₀ : DifferentiableAt ℝ A₀ p)
    (hB₀ : DifferentiableAt ℝ B₀ p) :
    normalScalarBracket ε A₀ B₀ v p =
      ε * (VectorField.mlieBracket 𝓘(ℝ, ℝ × E)
        (fun q ↦ ((v q).1, A₀ q)) (fun q ↦ ((v q).2, B₀ q)) p).1 := by
  rw [normalScalarBracket_apply]
  congr 1
  exact (mlieBracket_prod_mk_fst (differentiableAt_fst.comp p hv) hA₀
    (differentiableAt_snd.comp p hv) hB₀).symm

private lemma normalScalarBracket_congr_of_eventuallyEq {ε : ℝ} {A₀ B₀ : ℝ × E → E}
    {v₁ v₂ : ℝ × E → ℝ × ℝ} {p : ℝ × E} (hv : v₁ =ᶠ[𝓝 p] v₂) :
    normalScalarBracket ε A₀ B₀ v₁ p = normalScalarBracket ε A₀ B₀ v₂ p := by
  have hval : v₁ p = v₂ p := hv.eq_of_nhds
  have hs1 : (fun s' ↦ (v₁ (s', p.2)).1) =ᶠ[𝓝 p.1] fun s' ↦ (v₂ (s', p.2)).1 :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hv).mono fun _ h ↦
      congrArg Prod.fst h
  have hs2 : (fun s' ↦ (v₁ (s', p.2)).2) =ᶠ[𝓝 p.1] fun s' ↦ (v₂ (s', p.2)).2 :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hv).mono fun _ h ↦
      congrArg Prod.snd h
  have hu1 : (fun u' ↦ (v₁ (p.1, u')).1) =ᶠ[𝓝 p.2] fun u' ↦ (v₂ (p.1, u')).1 :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hv).mono fun _ h ↦
      congrArg Prod.fst h
  have hu2 : (fun u' ↦ (v₁ (p.1, u')).2) =ᶠ[𝓝 p.2] fun u' ↦ (v₂ (p.1, u')).2 :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hv).mono fun _ h ↦
      congrArg Prod.snd h
  simp only [normalScalarBracket_apply, hval, hs1.deriv_eq, hs2.deriv_eq, hu1.fderiv_eq,
    hu2.fderiv_eq]

private lemma contDiff_slice_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : ℝ × E ↦ deriv (fun s' ↦ f (s', p.2)) p.1 := by
  have h : (fun p : ℝ × E ↦ deriv (fun s' ↦ f (s', p.2)) p.1) =
      fun p ↦ fderiv ℝ f p ((1 : ℝ), (0 : E)) := by
    funext p
    exact (TauCeti.fderiv_apply_mk_one_zero (hf.differentiable (by simp) p)).symm
  rw [h]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_slice_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : ℝ × E ↦ fderiv ℝ (fun u' ↦ f (p.1, u')) p.2 :=
  contDiff_iff_contDiffAt.2 fun p ↦ (hf.contDiffAt.fderiv_slice (by simp))

private lemma contDiff_normalScalarBracket {ε : ℝ} {A₀ B₀ : ℝ × E → E} {v : ℝ × E → ℝ × ℝ}
    (hA₀ : ContDiff ℝ ∞ A₀) (hB₀ : ContDiff ℝ ∞ B₀) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (normalScalarBracket ε A₀ B₀ v) := by
  have hv1 : ContDiff ℝ ∞ fun p ↦ (v p).1 := contDiff_fst.comp hv
  have hv2 : ContDiff ℝ ∞ fun p ↦ (v p).2 := contDiff_snd.comp hv
  simpa only [normalScalarBracket_def] using
    contDiff_const.mul ((((hv1.mul (contDiff_slice_deriv hv2)).sub
      (hv2.mul (contDiff_slice_deriv hv1))).add
        ((contDiff_slice_fderiv hv2).clm_apply hA₀)).sub
      ((contDiff_slice_fderiv hv1).clm_apply hB₀))

end NormalBracket

section PositiveNormal

private lemma isOpen_cylinderCompl {E : Type*} [NormedAddCommGroup E]
    {L : ℝ} (hL : 0 < L) {Eset : Set (ℝ × E)} (hE_closed : IsClosed Eset)
    (hE_bdry : ({0, L} ×ˢ (Set.univ : Set E)) ⊆ Eset) :
    (Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E)) \ Eset =
      (Set.Ioo (0 : ℝ) L ×ˢ (Set.univ : Set E)) ∩ Esetᶜ ∧
      IsOpen ((Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E)) \ Eset) := by
  have hfr : frontier (Set.Icc (0 : ℝ) L) = {0, L} := frontier_Icc hL.le
  have hcl : Set.Icc (0 : ℝ) L \ frontier (Set.Icc (0 : ℝ) L) = Set.Ioo (0 : ℝ) L := by
    have h := closure_sdiff_frontier (Set.Icc (0 : ℝ) L)
    rwa [isClosed_Icc.closure_eq, interior_Icc] at h
  have hEq : (Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E)) \ Eset =
      (Set.Ioo (0 : ℝ) L ×ˢ (Set.univ : Set E)) ∩ Esetᶜ := by
    ext p
    refine ⟨fun hp ↦ ⟨⟨?_, mem_univ _⟩, hp.2⟩, fun hp ↦ ⟨⟨Ioo_subset_Icc_self hp.1.1, mem_univ _⟩,
      hp.2⟩⟩
    have hmem : p.1 ∈ Set.Icc (0 : ℝ) L \ frontier (Set.Icc (0 : ℝ) L) := by
      refine ⟨hp.1.1, fun hfr_mem ↦ hp.2 (hE_bdry ⟨?_, mem_univ _⟩)⟩
      rwa [← hfr]
    rwa [hcl] at hmem
  rw [hEq]
  exact ⟨rfl, (isOpen_Ioo.prod isOpen_univ).inter hE_closed.isOpen_compl⟩

private lemma isCompact_sublevel_of_eq_one_nhds {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {L R₀ c : ℝ} (hR₀ : 0 < R₀) (hc : c < 1)
    {Eset W : Set (ℝ × E)} (hEW : Eset ⊆ W)
    (hE_tail : Set.Icc (0 : ℝ) L ×ˢ {u : E | R₀ ≤ ‖u‖} ⊆ Eset)
    {f : ℝ × E → ℝ} (hf_cont : Continuous f)
    (hf_one : ∀ p ∈ W ∩ (Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E)), f p = 1) :
    let K := {p ∈ Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E) | f p ≤ c}
    IsCompact K ∧ K ∩ W = ∅ ∧ K ⊆ (Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E)) \ Eset := by
  intro K
  have hK_closed : IsClosed K :=
    (isClosed_Icc.prod isClosed_univ).inter (isClosed_le hf_cont continuous_const)
  have hKW : K ∩ W = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨⟨hpC, hp_le⟩, hpW⟩
    have h1 := hf_one p ⟨hpW, hpC⟩
    linarith
  have hKE : K ⊆ (Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E)) \ Eset := by
    rintro p ⟨hpC, hp_le⟩
    refine ⟨hpC, fun hpE ↦ ?_⟩
    have h1 := hf_one p ⟨hEW hpE, hpC⟩
    linarith
  have hK_bdd : K ⊆ Set.Icc (0 : ℝ) L ×ˢ Metric.closedBall (0 : E) (2 * R₀) := by
    rintro p ⟨hpC, hp_le⟩
    refine ⟨hpC.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    have hR_le : R₀ ≤ ‖p.2‖ := by linarith
    have hpE : p ∈ Eset := hE_tail ⟨hpC.1, by simpa using hR_le⟩
    exact (hKE ⟨hpC, hp_le⟩).2 hpE
  have hK_cpt : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : E) (2 * R₀))).of_isClosed_subset hK_closed hK_bdd
  exact ⟨hK_cpt, hKW, hKE⟩

private lemma exists_prePair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {Eset N_open : Set (ℝ × E)} (hE_closed : IsClosed Eset) (hN_open : IsOpen N_open)
    (hEN : Eset ⊆ N_open) {Ystar Zstar : ℝ × E → ℝ × E}
    (hYstar : ContDiffOn ℝ ∞ Ystar N_open) (hZstar : ContDiffOn ℝ ∞ Zstar N_open)
    (hBracket : ∀ p ∈ N_open ∩ (Set.Icc (0 : ℝ) L ×ˢ Set.univ),
      VectorField.mlieBracket 𝓘(ℝ, ℝ × E) Ystar Zstar p = (ε, 0)) :
    ∃ (W₀ : Set (ℝ × E)) (a_pre b_pre : ℝ × E → ℝ) (A₀ B₀ : ℝ × E → E),
      IsOpen W₀ ∧ Eset ⊆ W₀ ∧ W₀ ⊆ N_open ∧
      ContDiff ℝ ∞ a_pre ∧ ContDiff ℝ ∞ b_pre ∧ ContDiff ℝ ∞ A₀ ∧ ContDiff ℝ ∞ B₀ ∧
      (∀ p ∈ W₀, (a_pre p, A₀ p) = Ystar p ∧ (b_pre p, B₀ p) = Zstar p) ∧
      (∀ p ∈ W₀ ∩ (Set.Icc (0 : ℝ) L ×ˢ Set.univ),
        normalScalarBracket ε A₀ B₀ (fun q ↦ (a_pre q, b_pre q)) p = 1) := by
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ × E)
    hN_open.isClosed_compl hE_closed (disjoint_compl_left_iff_subset.mpr hEN) (n := (⊤ : ℕ∞))
  obtain ⟨W₀', hW₀'_open, hEW₀', hθW₀'⟩ := mem_nhdsSet_iff_exists.mp hθ1
  have hθ_tsupp : tsupport θ ⊆ N_open := by
    intro p hp
    by_contra hpN
    exact (notMem_tsupport_iff_eventuallyEq.mpr (mem_nhdsSet_iff_forall.mp hθ0 p hpN)) hp
  have hθ_cd : ContDiff ℝ ∞ (⇑θ) := θ.contMDiff.contDiff
  let Y_pre : ℝ × E → ℝ × E := fun p ↦ θ p • Ystar p
  let Z_pre : ℝ × E → ℝ × E := fun p ↦ θ p • Zstar p
  have hY_pre : ContDiff ℝ ∞ Y_pre :=
    hYstar.contDiff_smul_of_tsupport_subset hN_open hθ_cd.contDiffOn hθ_tsupp
  have hZ_pre : ContDiff ℝ ∞ Z_pre :=
    hZstar.contDiff_smul_of_tsupport_subset hN_open hθ_cd.contDiffOn hθ_tsupp
  let W₀ := W₀' ∩ N_open
  have hW₀_open : IsOpen W₀ := hW₀'_open.inter hN_open
  have hEW₀ : Eset ⊆ W₀ := subset_inter hEW₀' hEN
  have hAgree : ∀ p ∈ W₀, Y_pre p = Ystar p ∧ Z_pre p = Zstar p := fun p hp ↦ by
    have h1 : θ p = 1 := hθW₀' hp.1
    simp [Y_pre, Z_pre, h1]
  refine ⟨W₀, fun p ↦ (Y_pre p).1, fun p ↦ (Z_pre p).1, fun p ↦ (Y_pre p).2,
    fun p ↦ (Z_pre p).2, hW₀_open, hEW₀, inter_subset_right,
    contDiff_fst.comp hY_pre, contDiff_fst.comp hZ_pre,
    contDiff_snd.comp hY_pre, contDiff_snd.comp hZ_pre, hAgree, fun p hp ↦ ?_⟩
  have hY_ev : Y_pre =ᶠ[𝓝 p] Ystar :=
    Filter.eventually_of_mem (hW₀_open.mem_nhds hp.1) fun q hq ↦ (hAgree q hq).1
  have hZ_ev : Z_pre =ᶠ[𝓝 p] Zstar :=
    Filter.eventually_of_mem (hW₀_open.mem_nhds hp.1) fun q hq ↦ (hAgree q hq).2
  have hbr_eq : VectorField.mlieBracket 𝓘(ℝ, ℝ × E) Y_pre Z_pre p = (ε, 0) := by
    have hev := Filter.EventuallyEq.mlieBracket_vectorField_eq (I := 𝓘(ℝ, ℝ × E)) hY_ev hZ_ev
    exact hev.trans (hBracket p ⟨hp.1.2, hp.2⟩)
  have hnsb : normalScalarBracket ε (fun q ↦ (Y_pre q).2) (fun q ↦ (Z_pre q).2)
      (fun q ↦ ((Y_pre q).1, (Z_pre q).1)) p =
      ε * (VectorField.mlieBracket 𝓘(ℝ, ℝ × E) Y_pre Z_pre p).1 := by
    rw [normalScalarBracket_apply]
    congr 1
    exact (mlieBracket_prod_fst (hY_pre.differentiable (by simp) p)
      (hZ_pre.differentiable (by simp) p)).symm
  rw [hnsb, hbr_eq]
  rcases hε with rfl | rfl <;> norm_num

private lemma exists_sandwich_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K Ω : Set (ℝ × E)} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) :
    ∃ (U V : Set (ℝ × E)) (ρ : ℝ × E → ℝ),
      IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ closure U ⊆ V ∧ closure V ⊆ Ω ∧
      IsCompact (closure U) ∧ IsCompact (closure V) ∧
      ContDiff ℝ ∞ ρ ∧ range ρ ⊆ Set.Icc 0 1 ∧
      closure U ⊆ interior (ρ ⁻¹' {1}) ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ V := by
  obtain ⟨V, hV_open, hKV, hVΩ, hVcpt⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  obtain ⟨U, hU_open, hKU, hUV, hUcpt⟩ := exists_open_between_and_isCompact_closure hK hV_open hKV
  obtain ⟨ρ, hρ_cd, hρ_range, hρ_one, hρ_cpt, hρ_tsupp⟩ :=
    hUcpt.exists_contDiff_cutoff hV_open hUV
  exact ⟨U, V, ρ, hU_open, hV_open, hKU, hUV, hVΩ, hUcpt, hVcpt, hρ_cd, hρ_range, hρ_one,
    hρ_cpt, hρ_tsupp⟩

private lemma normalScalarBracket_add_linear_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} {A₀ B₀ : ℝ × E → E} {v_pre : ℝ × E → ℝ × ℝ} {ρ : ℝ × E → ℝ}
    (hv_pre : ContDiff ℝ ∞ v_pre) (hρ : ContDiff ℝ ∞ ρ)
    (P : E →L[ℝ] ℝ × ℝ) (p : ℝ × E) :
    let vP := fun q ↦ v_pre q + ρ q • P q.2
    normalScalarBracket ε A₀ B₀ vP p =
      ε * (((v_pre p).1 + ρ p * (P p.2).1) *
          (deriv (fun s' ↦ (v_pre (s', p.2)).2) p.1 +
            deriv (fun s' ↦ ρ (s', p.2)) p.1 * (P p.2).2) -
        ((v_pre p).2 + ρ p * (P p.2).2) *
          (deriv (fun s' ↦ (v_pre (s', p.2)).1) p.1 +
            deriv (fun s' ↦ ρ (s', p.2)) p.1 * (P p.2).1) +
        (fderiv ℝ (fun u' ↦ (v_pre (p.1, u')).2) p.2 (A₀ p) +
          ρ p * (P (A₀ p)).2 +
          fderiv ℝ (fun u' ↦ ρ (p.1, u')) p.2 (A₀ p) * (P p.2).2) -
        (fderiv ℝ (fun u' ↦ (v_pre (p.1, u')).1) p.2 (B₀ p) +
          ρ p * (P (B₀ p)).1 +
          fderiv ℝ (fun u' ↦ ρ (p.1, u')) p.2 (B₀ p) * (P p.2).1)) := by
  intro vP
  have hv1_diff : Differentiable ℝ (fun q ↦ (v_pre q).1) :=
    (contDiff_fst.comp hv_pre).differentiable (by simp)
  have hv2_diff : Differentiable ℝ (fun q ↦ (v_pre q).2) :=
    (contDiff_snd.comp hv_pre).differentiable (by simp)
  have hρ_diff : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hd_s1 : deriv (fun s' ↦ (vP (s', p.2)).1) p.1 =
      deriv (fun s' ↦ (v_pre (s', p.2)).1) p.1 +
        deriv (fun s' ↦ ρ (s', p.2)) p.1 * (P p.2).1 := by
    have h1 : HasDerivAt (fun s' ↦ (v_pre (s', p.2)).1)
        (deriv (fun s' ↦ (v_pre (s', p.2)).1) p.1) p.1 :=
      (hv1_diff.comp (differentiable_id.prodMk (differentiable_const p.2)) p.1).hasDerivAt
    have h2 : HasDerivAt (fun s' ↦ ρ (s', p.2)) (deriv (fun s' ↦ ρ (s', p.2)) p.1) p.1 :=
      (hρ_diff.comp (differentiable_id.prodMk (differentiable_const p.2)) p.1).hasDerivAt
    exact (h1.add (h2.mul_const (P p.2).1)).deriv
  have hd_s2 : deriv (fun s' ↦ (vP (s', p.2)).2) p.1 =
      deriv (fun s' ↦ (v_pre (s', p.2)).2) p.1 +
        deriv (fun s' ↦ ρ (s', p.2)) p.1 * (P p.2).2 := by
    have h1 : HasDerivAt (fun s' ↦ (v_pre (s', p.2)).2)
        (deriv (fun s' ↦ (v_pre (s', p.2)).2) p.1) p.1 :=
      (hv2_diff.comp (differentiable_id.prodMk (differentiable_const p.2)) p.1).hasDerivAt
    have h2 : HasDerivAt (fun s' ↦ ρ (s', p.2)) (deriv (fun s' ↦ ρ (s', p.2)) p.1) p.1 :=
      (hρ_diff.comp (differentiable_id.prodMk (differentiable_const p.2)) p.1).hasDerivAt
    exact (h1.add (h2.mul_const (P p.2).2)).deriv
  have hd_u1 : fderiv ℝ (fun u' ↦ (vP (p.1, u')).1) p.2 (B₀ p) =
      fderiv ℝ (fun u' ↦ (v_pre (p.1, u')).1) p.2 (B₀ p) +
        ρ p * (P (B₀ p)).1 +
        fderiv ℝ (fun u' ↦ ρ (p.1, u')) p.2 (B₀ p) * (P p.2).1 := by
    let P₁ : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp P
    have h1 : HasFDerivAt (fun u' ↦ (v_pre (p.1, u')).1)
        (fderiv ℝ (fun u' ↦ (v_pre (p.1, u')).1) p.2) p.2 :=
      (hv1_diff.comp ((differentiable_const p.1).prodMk differentiable_id) p.2).hasFDerivAt
    have h2 : HasFDerivAt (fun u' ↦ ρ (p.1, u'))
        (fderiv ℝ (fun u' ↦ ρ (p.1, u')) p.2) p.2 :=
      (hρ_diff.comp ((differentiable_const p.1).prodMk differentiable_id) p.2).hasFDerivAt
    have hmul := (h1.add (h2.mul P₁.hasFDerivAt)).fderiv
    have hfun : (fun u' ↦ (vP (p.1, u')).1) =
        (fun u' ↦ (v_pre (p.1, u')).1) + (fun u' ↦ ρ (p.1, u')) * ⇑P₁ := by
      ext u'
      simp [vP, P₁]
    rw [hfun, hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    dsimp [P₁]
    ring
  have hd_u2 : fderiv ℝ (fun u' ↦ (vP (p.1, u')).2) p.2 (A₀ p) =
      fderiv ℝ (fun u' ↦ (v_pre (p.1, u')).2) p.2 (A₀ p) +
        ρ p * (P (A₀ p)).2 +
        fderiv ℝ (fun u' ↦ ρ (p.1, u')) p.2 (A₀ p) * (P p.2).2 := by
    let P₂ : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp P
    have h1 : HasFDerivAt (fun u' ↦ (v_pre (p.1, u')).2)
        (fderiv ℝ (fun u' ↦ (v_pre (p.1, u')).2) p.2) p.2 :=
      (hv2_diff.comp ((differentiable_const p.1).prodMk differentiable_id) p.2).hasFDerivAt
    have h2 : HasFDerivAt (fun u' ↦ ρ (p.1, u'))
        (fderiv ℝ (fun u' ↦ ρ (p.1, u')) p.2) p.2 :=
      (hρ_diff.comp ((differentiable_const p.1).prodMk differentiable_id) p.2).hasFDerivAt
    have hmul := (h1.add (h2.mul P₂.hasFDerivAt)).fderiv
    have hfun : (fun u' ↦ (vP (p.1, u')).2) =
        (fun u' ↦ (v_pre (p.1, u')).2) + (fun u' ↦ ρ (p.1, u')) * ⇑P₂ := by
      ext u'
      simp [vP, P₂]
    rw [hfun, hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    dsimp [P₂]
    ring
  rw [normalScalarBracket_apply, hd_s1, hd_s2, hd_u1, hd_u2]
  simp only [vP, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

private lemma exists_ball_norm_normalScalarBracket_sub_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} {A₀ B₀ : ℝ × E → E} {v_pre : ℝ × E → ℝ × ℝ} {ρ : ℝ × E → ℝ}
    {V : Set (ℝ × E)} (hVcpt : IsCompact (closure V)) (hρ_tsupp : tsupport ρ ⊆ V)
    (hA₀ : ContDiff ℝ ∞ A₀) (hB₀ : ContDiff ℝ ∞ B₀)
    (hv_pre : ContDiff ℝ ∞ v_pre) (hρ : ContDiff ℝ ∞ ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : E →L[ℝ] ℝ × ℝ, ‖P‖ < δ → ∀ p : ℝ × E,
      |normalScalarBracket ε A₀ B₀ (fun q ↦ v_pre q + ρ q • P q.2) p -
        normalScalarBracket ε A₀ B₀ v_pre p| < 1 / 8 := by
  let Φ : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) → ℝ := fun q ↦
    normalScalarBracket ε A₀ B₀ (fun x ↦ v_pre x + ρ x • q.1 x.2) q.2 -
      normalScalarBracket ε A₀ B₀ v_pre q.2
  have hv1 : ContDiff ℝ ∞ fun p ↦ (v_pre p).1 := contDiff_fst.comp hv_pre
  have hv2 : ContDiff ℝ ∞ fun p ↦ (v_pre p).2 := contDiff_snd.comp hv_pre
  have hΦ_cont : Continuous Φ := by
    have h_eq : Φ = fun q ↦
        ε * (((v_pre q.2).1 + ρ q.2 * (q.1 q.2.2).1) *
            (deriv (fun s' ↦ (v_pre (s', q.2.2)).2) q.2.1 +
              deriv (fun s' ↦ ρ (s', q.2.2)) q.2.1 * (q.1 q.2.2).2) -
          ((v_pre q.2).2 + ρ q.2 * (q.1 q.2.2).2) *
            (deriv (fun s' ↦ (v_pre (s', q.2.2)).1) q.2.1 +
              deriv (fun s' ↦ ρ (s', q.2.2)) q.2.1 * (q.1 q.2.2).1) +
          (fderiv ℝ (fun u' ↦ (v_pre (q.2.1, u')).2) q.2.2 (A₀ q.2) +
            ρ q.2 * (q.1 (A₀ q.2)).2 +
            fderiv ℝ (fun u' ↦ ρ (q.2.1, u')) q.2.2 (A₀ q.2) * (q.1 q.2.2).2) -
          (fderiv ℝ (fun u' ↦ (v_pre (q.2.1, u')).1) q.2.2 (B₀ q.2) +
            ρ q.2 * (q.1 (B₀ q.2)).1 +
            fderiv ℝ (fun u' ↦ ρ (q.2.1, u')) q.2.2 (B₀ q.2) * (q.1 q.2.2).1)) -
        normalScalarBracket ε A₀ B₀ v_pre q.2 := by
      ext q
      exact congrArg (· - normalScalarBracket ε A₀ B₀ v_pre q.2)
        (normalScalarBracket_add_linear_eq hv_pre hρ q.1 q.2)
    rw [h_eq]
    have hq2 : Continuous (fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦ q.2) := continuous_snd
    have hP_u1 : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦ (q.1 q.2.2).1 :=
      continuous_fst.comp (continuous_fst.clm_apply (continuous_snd.comp hq2))
    have hP_u2 : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦ (q.1 q.2.2).2 :=
      continuous_snd.comp (continuous_fst.clm_apply (continuous_snd.comp hq2))
    have hP_A2 : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦ (q.1 (A₀ q.2)).2 :=
      continuous_snd.comp (continuous_fst.clm_apply (hA₀.continuous.comp hq2))
    have hP_B1 : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦ (q.1 (B₀ q.2)).1 :=
      continuous_fst.comp (continuous_fst.clm_apply (hB₀.continuous.comp hq2))
    have hv1_q : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦ (v_pre q.2).1 :=
      hv1.continuous.comp hq2
    have hv2_q : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦ (v_pre q.2).2 :=
      hv2.continuous.comp hq2
    have hρ_q : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦ ρ q.2 :=
      hρ.continuous.comp hq2
    have hds1 : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦
        deriv (fun s' ↦ (v_pre (s', q.2.2)).1) q.2.1 :=
      (contDiff_slice_deriv hv1).continuous.comp hq2
    have hds2 : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦
        deriv (fun s' ↦ (v_pre (s', q.2.2)).2) q.2.1 :=
      (contDiff_slice_deriv hv2).continuous.comp hq2
    have hdsρ : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦
        deriv (fun s' ↦ ρ (s', q.2.2)) q.2.1 :=
      (contDiff_slice_deriv hρ).continuous.comp hq2
    have hdu1 : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦
        fderiv ℝ (fun u' ↦ (v_pre (q.2.1, u')).1) q.2.2 (B₀ q.2) :=
      ((contDiff_slice_fderiv hv1).continuous.clm_apply hB₀.continuous).comp hq2
    have hdu2 : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦
        fderiv ℝ (fun u' ↦ (v_pre (q.2.1, u')).2) q.2.2 (A₀ q.2) :=
      ((contDiff_slice_fderiv hv2).continuous.clm_apply hA₀.continuous).comp hq2
    have hduρA : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦
        fderiv ℝ (fun u' ↦ ρ (q.2.1, u')) q.2.2 (A₀ q.2) :=
      ((contDiff_slice_fderiv hρ).continuous.clm_apply hA₀.continuous).comp hq2
    have hduρB : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦
        fderiv ℝ (fun u' ↦ ρ (q.2.1, u')) q.2.2 (B₀ q.2) :=
      ((contDiff_slice_fderiv hρ).continuous.clm_apply hB₀.continuous).comp hq2
    have hFpre : Continuous fun q : (E →L[ℝ] ℝ × ℝ) × (ℝ × E) ↦
        normalScalarBracket ε A₀ B₀ v_pre q.2 :=
      (contDiff_normalScalarBracket hA₀ hB₀ hv_pre).continuous.comp hq2
    exact (continuous_const.mul ((((hv1_q.add (hρ_q.mul hP_u1)).mul
      (hds2.add (hdsρ.mul hP_u2))).sub ((hv2_q.add (hρ_q.mul hP_u2)).mul
      (hds1.add (hdsρ.mul hP_u1)))).add ((hdu2.add (hρ_q.mul hP_A2)).add
      (hduρA.mul hP_u2)) |>.sub ((hdu1.add (hρ_q.mul hP_B1)).add
      (hduρB.mul hP_u1)))).sub hFpre
  have hO_open : IsOpen (Φ ⁻¹' Metric.ball (0 : ℝ) (1 / 8)) := isOpen_ball.preimage hΦ_cont
  have hO_mem : {(0 : E →L[ℝ] ℝ × ℝ)} ×ˢ closure V ⊆ Φ ⁻¹' Metric.ball (0 : ℝ) (1 / 8) := by
    rintro ⟨P, p⟩ ⟨rfl, _⟩
    simp [Φ]
  obtain ⟨W_P, W_V, hWP_open, -, h0WP, hVWV, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hVcpt hO_open hO_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hWP_open 0 (by simpa using h0WP)
  refine ⟨δ, hδ_pos, fun P hP p ↦ ?_⟩
  by_cases hp : p ∈ closure V
  · have hmem : (P, p) ∈ W_P ×ˢ W_V :=
      ⟨hδ_sub (by simpa [Metric.mem_ball, dist_zero_right] using hP), hVWV hp⟩
    have hball := hprod hmem
    simpa [Φ, Metric.mem_ball, Real.dist_eq] using hball
  · have hnot : p ∉ tsupport ρ := fun h ↦ hp (subset_closure (hρ_tsupp h))
    have hev : (fun q ↦ v_pre q + ρ q • P q.2) =ᶠ[𝓝 p] v_pre := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with q hq
      simp [hq]
    rw [normalScalarBracket_congr_of_eventuallyEq hev, sub_self, abs_zero]
    norm_num

private lemma finrank_clm_prod_two (m : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ × ℝ) = 2 * m ∧
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) = 1 + m := by
  let e : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ × ℝ) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ × ℝ) :=
    LinearMap.toContinuousLinearMap
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ × ℝ) = 2 * m := by
    rw [← e.finrank_eq, Module.finrank_linearMap, finrank_euclideanSpace_fin,
      Module.finrank_prod, Module.finrank_self]
    ring
  have h2 : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) = 1 + m := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  exact ⟨h1, h2⟩

private lemma exists_posOnZeroSet_of_two_le {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    {C K_pre U V : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    {A₀ B₀ : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {v_pre : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × ℝ} {ρ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hKU : K_pre ⊆ U)
    (hK_def : K_pre = {p ∈ C | normalScalarBracket ε A₀ B₀ v_pre p ≤ 3 / 4})
    (hρ_one : closure U ⊆ interior (ρ ⁻¹' {1})) (hρ_tsupp : tsupport ρ ⊆ V)
    (hA₀ : ContDiff ℝ ∞ A₀) (hB₀ : ContDiff ℝ ∞ B₀)
    (hv_pre : ContDiff ℝ ∞ v_pre) (hρ : ContDiff ℝ ∞ ρ)
    (hVcpt : IsCompact (closure V)) :
    ∃ v : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × ℝ,
      ContDiff ℝ ∞ v ∧
      (∀ p ∉ closure V, v p = v_pre p) ∧
      (∀ p ∈ C, fderiv ℝ (fun u' ↦ v (p.1, u')) p.2 = 0 →
        1 / 2 < normalScalarBracket ε A₀ B₀ v p) := by
  let E_u := EuclideanSpace ℝ (Fin m)
  let H_u := E_u →L[ℝ] ℝ × ℝ
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_norm_normalScalarBracket_sub_lt (ε := ε)
    hVcpt hρ_tsupp hA₀ hB₀ hv_pre hρ
  let g : ℝ × E_u → H_u := fun p ↦ -(fderiv ℝ (fun u' ↦ v_pre (p.1, u')) p.2)
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_slice_fderiv hv_pre).neg
  have hmd : MDifferentiable 𝓘(ℝ, ℝ × E_u) 𝓘(ℝ, H_u) g :=
    (contMDiff_iff_contDiff.mpr hg_cd).mdifferentiable (by simp)
  borelize H_u
  obtain ⟨hdim_clm, hdim_dom⟩ := finrank_clm_prod_two m
  have hdim_lt : Module.finrank ℝ (ℝ × E_u) < Module.finrank ℝ H_u := by
    rw [hdim_clm, hdim_dom]
    omega
  have hnull : TauCeti.IsNullSet 𝓘(ℝ, H_u) (range g) :=
    hmd.isNullSet_range_of_finrank_lt_finrank hdim_lt
  obtain ⟨P, hP_ball, hP_not⟩ :=
    hnull.dense_compl.inter_open_nonempty (Metric.ball (0 : H_u) δ) Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hδ_pos⟩
  have hP_norm : ‖P‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hP_ball
  let v : ℝ × E_u → ℝ × ℝ := fun q ↦ v_pre q + ρ q • P q.2
  have hv_cd : ContDiff ℝ ∞ v :=
    hv_pre.add (hρ.smul (P.contDiff.comp contDiff_snd))
  refine ⟨v, hv_cd, fun p hp ↦ ?_, fun p hpC hdu ↦ ?_⟩
  · have hnot : p ∉ tsupport ρ := fun h ↦ hp (subset_closure (hρ_tsupp h))
    have hρ0 : ρ p = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [v, hρ0]
  · have hpU : p ∉ U := by
      intro hpU
      have hρ_ev : ρ =ᶠ[𝓝 p] 1 := Filter.eventually_of_mem
        (isOpen_interior.mem_nhds (hρ_one (subset_closure hpU))) fun _ h ↦ interior_subset h
      have hρ_u : (fun u' ↦ ρ (p.1, u')) =ᶠ[𝓝 p.2] 1 :=
        (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hρ_ev
      have hdu_eq : fderiv ℝ (fun u' ↦ v (p.1, u')) p.2 =
          fderiv ℝ (fun u' ↦ v_pre (p.1, u')) p.2 + P := by
        have hv_u : (fun u' ↦ v (p.1, u')) =ᶠ[𝓝 p.2] fun u' ↦ v_pre (p.1, u') + P u' :=
          hρ_u.mono fun u' hu' ↦ by simp [v, hu']
        have hv_u_diff : DifferentiableAt ℝ (fun u' ↦ v_pre (p.1, u')) p.2 :=
          ((hv_pre.differentiable (by simp)).comp
            ((differentiable_const p.1).prodMk differentiable_id)) p.2
        rw [hv_u.fderiv_eq, fderiv_fun_add hv_u_diff P.differentiableAt, P.fderiv]
      rw [hdu_eq] at hdu
      have hPg : P = g p := show P = -(fderiv ℝ (fun u' ↦ v_pre (p.1, u')) p.2) from
        eq_neg_of_add_eq_zero_right hdu
      exact hP_not ⟨p, hPg.symm⟩
    have hpK : p ∉ K_pre := fun hpK ↦ hpU (hKU hpK)
    have hgt : 3 / 4 < normalScalarBracket ε A₀ B₀ v_pre p := by
      by_contra! hle
      exact hpK (hK_def ▸ ⟨hpC, hle⟩)
    have hclose := hδ P hP_norm p
    linarith [abs_lt.mp hclose]

private lemma exists_isolated_zero_nhd {E_u : Type*} [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    [FiniteDimensional ℝ E_u]
    (hdim_eq : Module.finrank ℝ (ℝ × E_u) = Module.finrank ℝ (E_u →L[ℝ] ℝ × ℝ))
    {f : ℝ × E_u → E_u →L[ℝ] ℝ × ℝ} {p : ℝ × E_u}
    (hf : ContDiff ℝ ∞ f) (hfp : f p = 0)
    (hsurj : Surjective (fderiv ℝ f p)) :
    ∃ Wp : Set (ℝ × E_u), IsOpen Wp ∧ p ∈ Wp ∧ ∀ q ∈ Wp, f q = 0 → q = p := by
  have hbij : Bijective (fderiv ℝ f p) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).2 hsurj, hsurj⟩
  let L : (ℝ × E_u) ≃L[ℝ] (E_u →L[ℝ] ℝ × ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ f p : (ℝ × E_u) →ₗ[ℝ] (E_u →L[ℝ] ℝ × ℝ))
      hbij).toContinuousLinearEquiv
  have hL : (L : (ℝ × E_u) →L[ℝ] (E_u →L[ℝ] ℝ × ℝ)) = fderiv ℝ f p := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hf_strict : HasStrictFDerivAt f (L : (ℝ × E_u) →L[ℝ] (E_u →L[ℝ] ℝ × ℝ)) p := by
    rw [hL]
    exact hf.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨Wp, hWp_sub, hWp_open, hWp_mem⟩ :=
    _root_.mem_nhds_iff.mp hf_strict.eventually_left_inverse
  refine ⟨Wp, hWp_open, hWp_mem, fun q hq hfq ↦ ?_⟩
  have hleft_q : hf_strict.localInverse f L p (f q) = q := hWp_sub hq
  have hleft_p : hf_strict.localInverse f L p (f p) = p := hf_strict.localInverse_apply_image
  rw [← hleft_q, hfq, ← hfp, hleft_p]

private lemma exists_pos_forall_mem_le {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 < f a) : ∃ r : ℝ, 0 < r ∧ ∀ a ∈ s, r ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨r, hr_pos, hr⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    refine ⟨min (f a) r, lt_min (hf a (Finset.mem_insert_self _ _)) hr_pos, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hr b hb')

private lemma exists_disjoint_rectangles {E_u : Type*} [NormedAddCommGroup E_u]
    {B : Set (ℝ × E_u)} (hB : B.Finite)
    {W : ℝ × E_u → Set (ℝ × E_u)} (hW_open : ∀ p ∈ B, IsOpen (W p))
    (hpW : ∀ p ∈ B, p ∈ W p) :
    ∃ (B_fin : Finset (ℝ × E_u)) (r : ℝ),
      (B_fin : Set (ℝ × E_u)) = B ∧ 0 < r ∧
      (∀ p ∈ B_fin, Metric.closedBall p.1 r ×ˢ Metric.closedBall p.2 r ⊆ W p) ∧
      (∀ p₁ ∈ B_fin, ∀ p₂ ∈ B_fin, p₁ ≠ p₂ →
        Disjoint (Metric.closedBall p₁.1 r ×ˢ Metric.closedBall p₁.2 r)
          (Metric.closedBall p₂.1 r ×ˢ Metric.closedBall p₂.2 r)) := by
  let B_fin := hB.toFinset
  have hB_eq : (B_fin : Set (ℝ × E_u)) = B := hB.coe_toFinset
  have hr_each : ∀ p : ℝ × E_u, ∃ rp : ℝ, 0 < rp ∧
      (p ∈ B_fin → Metric.closedBall p.1 rp ×ˢ Metric.closedBall p.2 rp ⊆ W p) := by
    intro p
    by_cases hp : p ∈ B_fin
    · have hpB : p ∈ B := hB_eq ▸ hp
      obtain ⟨rp, hrp_pos, hrp⟩ := Metric.isOpen_iff.mp (hW_open p hpB) p (hpW p hpB)
      refine ⟨rp / 2, half_pos hrp_pos, fun _ q hq ↦ hrp ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_closedBall.mp hq.1).trans_lt (half_lt_self hrp_pos))
        ((Metric.mem_closedBall.mp hq.2).trans_lt (half_lt_self hrp_pos))
    · exact ⟨1, one_pos, fun h ↦ (hp h).elim⟩
  choose rp hrp_pos hrp_sub using hr_each
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_pos_forall_mem_le B_fin fun p _ ↦ hrp_pos p
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := exists_pos_forall_mem_le (f := fun pq ↦ dist pq.1 pq.2 / 3)
    B_fin.offDiag fun pq hpq ↦ div_pos (dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2)
      (by norm_num)
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  refine ⟨B_fin, r, hB_eq, hr_pos, fun p hp q hq ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
  · have hrp : r ≤ rp p := (min_le_left r₁ r₂).trans (hr₁ p hp)
    exact hrp_sub p hp ⟨Metric.closedBall_subset_closedBall hrp hq.1,
      Metric.closedBall_subset_closedBall hrp hq.2⟩
  · rw [Set.disjoint_left]
    rintro q ⟨hq1_1, hq1_2⟩ ⟨hq2_1, hq2_2⟩
    have hd1 : dist p₁.1 p₂.1 ≤ 2 * r := by
      have h1 : dist p₁.1 q.1 ≤ r := by simpa only [dist_comm] using Metric.mem_closedBall.mp hq1_1
      have h2 : dist q.1 p₂.1 ≤ r := Metric.mem_closedBall.mp hq2_1
      linarith [dist_triangle p₁.1 q.1 p₂.1]
    have hd2 : dist p₁.2 p₂.2 ≤ 2 * r := by
      have h1 : dist p₁.2 q.2 ≤ r := by simpa only [dist_comm] using Metric.mem_closedBall.mp hq1_2
      have h2 : dist q.2 p₂.2 ≤ r := Metric.mem_closedBall.mp hq2_2
      linarith [dist_triangle p₁.2 q.2 p₂.2]
    have hdp : dist p₁ p₂ ≤ 2 * r := by
      rw [Prod.dist_eq]
      exact max_le hd1 hd2
    have hr_le : r ≤ dist p₁ p₂ / 3 :=
      (min_le_right _ _).trans (hr₂ (p₁, p₂) (Finset.mem_offDiag.mpr ⟨hp₁, hp₂, hne⟩))
    have hdp_pos : 0 < dist p₁ p₂ := dist_pos.mpr hne
    linarith

private lemma exists_local_eta_bump {r δ s₀ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (α β : ℝ × ℝ)
    (hα : ‖α‖ < δ / 2) :
    ∃ (h : ℝ) (η : ℝ → ℝ × ℝ),
      0 < h ∧ h ≤ r / 4 ∧ ContDiff ℝ ∞ η ∧
      (∀ s, s ∉ Metric.closedBall s₀ h → η s = 0) ∧
      (∀ s, ‖η s‖ < δ) ∧
      (η =ᶠ[𝓝 s₀] fun s ↦ α + (s - s₀) • β) := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  let h := min (r / 4) (δ / (4 * (‖β‖ + 1)))
  have hh_pos : 0 < h := lt_min (by positivity) (div_pos hδ (by positivity))
  let η : ℝ → ℝ × ℝ := fun s ↦ ψ ((s - s₀) / h) • (α + (s - s₀) • β)
  have hη_cd : ContDiff ℝ ∞ η :=
    (ψ.contDiff.comp ((contDiff_id.sub contDiff_const).div_const h)).smul
      (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const))
  refine ⟨h, η, hh_pos, min_le_left _ _, hη_cd, fun s hs ↦ ?_, fun s ↦ ?_, ?_⟩
  · have hgt : h < |s - s₀| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs
    have h1 : 1 ≤ dist ((s - s₀) / h) 0 := by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hh_pos, one_le_div hh_pos]
      exact hgt.le
    simp [η, ψ.zero_of_le_dist h1]
  · by_cases hs : h ≤ |s - s₀|
    · have h1 : 1 ≤ dist ((s - s₀) / h) 0 := by
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hh_pos, one_le_div hh_pos]
        exact hs
      simp [η, ψ.zero_of_le_dist h1, hδ]
    · push Not at hs
      have hψ1 : |ψ ((s - s₀) / h)| ≤ 1 := by
        rw [abs_of_nonneg ψ.nonneg]
        exact ψ.le_one
      calc ‖η s‖ = |ψ ((s - s₀) / h)| * ‖α + (s - s₀) • β‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (‖α‖ + |s - s₀| * ‖β‖) := by
            gcongr
            exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
        _ < δ / 2 + h * ‖β‖ := by
            rw [one_mul]
            have hle : |s - s₀| * ‖β‖ ≤ h * ‖β‖ :=
              mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
            linarith
        _ ≤ δ / 2 + (δ / (4 * (‖β‖ + 1))) * ‖β‖ := by
            gcongr
            exact min_le_right _ _
        _ < δ := by
            have hfrac : δ / (4 * (‖β‖ + 1)) * ‖β‖ < δ / 4 := by
              have hlt : ‖β‖ / (‖β‖ + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
              calc δ / (4 * (‖β‖ + 1)) * ‖β‖ = (δ / 4) * (‖β‖ / (‖β‖ + 1)) := by field_simp
                _ < (δ / 4) * 1 := mul_lt_mul_of_pos_left hlt (by positivity)
                _ = δ / 4 := mul_one _
            linarith
  · have hψ_ev : (fun s ↦ ψ ((s - s₀) / h)) =ᶠ[𝓝 s₀] 1 := by
      have hcont : ContinuousAt (fun s ↦ (s - s₀) / h) s₀ := by fun_prop
      have h0 : (s₀ - s₀) / h = 0 := by simp
      have hψ1 : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 1 := ψ.eventuallyEq_one
      exact hcont.tendsto.eventually (by simpa only [h0] using hψ1)
    exact hψ_ev.mono fun s hs ↦ by simp [η, hs]

private lemma exists_local_jet_perturbation {E_u : Type*} [NormedAddCommGroup E_u]
    [NormedSpace ℝ E_u] [FiniteDimensional ℝ E_u] {ε r : ℝ} (hr : 0 < r) (hε : ε = 1 ∨ ε = -1)
    {A₀ B₀ : ℝ × E_u → E_u} {v₁ : ℝ × E_u → ℝ × ℝ} {p : ℝ × E_u}
    (hv₁ : ContDiff ℝ ∞ v₁)
    (hp_zero : fderiv ℝ (fun u' ↦ v₁ (p.1, u')) p.2 = 0)
    (hp_iso : ∀ q ∈ Metric.closedBall p.1 r ×ˢ Metric.closedBall p.2 r,
      fderiv ℝ (fun u' ↦ v₁ (q.1, u')) q.2 = 0 → q = p) :
    ∃ w : ℝ × E_u → ℝ × ℝ,
      ContDiff ℝ ∞ w ∧
      tsupport w ⊆ Metric.closedBall p.1 (r / 2) ×ˢ Metric.closedBall p.2 (r / 2) ∧
      (∀ q : ℝ × E_u, fderiv ℝ (fun u' ↦ (v₁ + w) (q.1, u')) q.2 = 0 ↔
        fderiv ℝ (fun u' ↦ v₁ (q.1, u')) q.2 = 0) ∧
      normalScalarBracket ε A₀ B₀ (v₁ + w) p = 2 := by
  let χ : ContDiffBump p.2 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχ_cd : ContDiff ℝ ∞ (⇑χ) := χ.contDiff
  have hχ_tsupp : tsupport (⇑χ) = Metric.closedBall p.2 (r / 2) := χ.tsupport_eq
  have hχ_deriv_tsupp : tsupport (fderiv ℝ ⇑χ) ⊆ Metric.closedBall p.2 (r / 2) :=
    (closure_minimal (support_fderiv_subset ℝ) (isClosed_tsupport (⇑χ))).trans hχ_tsupp.le
  have hχ_deriv_p2 : p.2 ∉ tsupport (fderiv ℝ ⇑χ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    have h0 : fderiv ℝ (⇑χ) =ᶠ[𝓝 p.2] fderiv ℝ (fun _ : E_u ↦ (1 : ℝ)) :=
      χ.eventuallyEq_one.fderiv
    simpa using h0
  let K_χ := Metric.closedBall p.1 r ×ˢ tsupport (fderiv ℝ ⇑χ)
  have hK_χ_cpt : IsCompact K_χ :=
    (isCompact_closedBall p.1 r).prod
      ((isCompact_closedBall p.2 (r / 2)).of_isClosed_subset
        (isClosed_tsupport (fderiv ℝ ⇑χ)) hχ_deriv_tsupp)
  have hdu_cont : Continuous fun q : ℝ × E_u ↦ ‖fderiv ℝ (fun u' ↦ v₁ (q.1, u')) q.2‖ :=
    (contDiff_slice_fderiv hv₁).continuous.norm
  obtain ⟨lam, hlam_pos, hlam⟩ :
      ∃ lam : ℝ, 0 < lam ∧ ∀ q ∈ K_χ, lam ≤ ‖fderiv ℝ (fun u' ↦ v₁ (q.1, u')) q.2‖ := by
    rcases K_χ.eq_empty_or_nonempty with h_empty | h_ne
    · refine ⟨1, one_pos, fun q hq ↦ ?_⟩
      rw [h_empty] at hq
      exact False.elim hq
    · obtain ⟨q_min, hq_min, hmin⟩ := hK_χ_cpt.exists_isMinOn h_ne hdu_cont.continuousOn
      have hne_p : q_min ≠ p := fun heq ↦ hχ_deriv_p2 (heq ▸ hq_min.2)
      have hne0 : fderiv ℝ (fun u' ↦ v₁ (q_min.1, u')) q_min.2 ≠ 0 := fun h0 ↦
        hne_p (hp_iso q_min ⟨hq_min.1, Metric.closedBall_subset_closedBall (by linarith)
          (hχ_deriv_tsupp hq_min.2)⟩ h0)
      exact ⟨‖fderiv ℝ (fun u' ↦ v₁ (q_min.1, u')) q_min.2‖, norm_pos_iff.mpr hne0,
        fun q hq ↦ hmin hq⟩
  obtain ⟨C_χ, hC_χ⟩ :=
    (hχ_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv ℝ)
  let M_χ := max (1 : ℝ) C_χ
  have hM_χ_pos : 0 < M_χ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM_χ_ge : ∀ u, ‖fderiv ℝ (⇑χ) u‖ ≤ M_χ := fun u ↦ (hC_χ u).trans (le_max_right 1 C_χ)
  let δ := lam / (2 * M_χ)
  have hδ_pos : 0 < δ := div_pos hlam_pos (mul_pos two_pos hM_χ_pos)
  let z : ℝ × ℝ := if v₁ p = 0 then (δ / 4, 0) else v₁ p
  have hz_ne : z ≠ 0 := by
    by_cases hv0 : v₁ p = 0
    · simp only [z, hv0, ↓reduceIte, ne_eq, Prod.mk_eq_zero]
      exact fun h ↦ by linarith [h.1]
    · dsimp only [z]
      split_ifs
      exact hv0
  have hz_sq_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    by_contra! hle
    have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    exact hz_ne (Prod.ext h1 h2)
  have hz_dist : ‖z - v₁ p‖ < δ / 2 := by
    by_cases hv0 : v₁ p = 0
    · have hpos4 : (0 : ℝ) < δ / 4 := div_pos hδ_pos (by norm_num)
      simp only [z, hv0, ↓reduceIte, sub_zero, Prod.norm_mk, Real.norm_eq_abs, norm_zero,
        abs_of_pos hpos4, max_eq_left hpos4.le]
      linarith
    · simp [z, hv0, hδ_pos]
  let α : ℝ × ℝ := z - v₁ p
  let β : ℝ × ℝ := (2 * ε / (z.1 ^ 2 + z.2 ^ 2)) • (-z.2, z.1) -
    deriv (fun s' ↦ v₁ (s', p.2)) p.1
  obtain ⟨h, η, hh_pos, hh_le, hη_cd, hη_supp, hη_norm, hη_ev⟩ :=
    exists_local_eta_bump hr hδ_pos α β hz_dist
  let w : ℝ × E_u → ℝ × ℝ := fun q ↦ χ q.2 • η q.1
  have hw_cd : ContDiff ℝ ∞ w :=
    (hχ_cd.comp contDiff_snd).smul (hη_cd.comp contDiff_fst)
  have hw_tsupp : tsupport w ⊆ Metric.closedBall p.1 (r / 2) ×ˢ Metric.closedBall p.2 (r / 2) := by
    refine closure_minimal (fun (q : ℝ × E_u) hq ↦ ?_)
      (isClosed_closedBall.prod isClosed_closedBall)
    by_contra hnot
    rw [mem_prod, not_and_or] at hnot
    rcases hnot with h1 | h2
    · exact hq (by simp [w, hη_supp q.1 fun h' ↦ h1 (Metric.closedBall_subset_closedBall
        (hh_le.trans (by linarith)) h')])
    · have h0 : χ q.2 = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hχ_tsupp])
      exact hq (by simp [w, h0])
  have hw_fderiv_u : ∀ s u, fderiv ℝ (fun u' ↦ (v₁ + w) (s, u')) u =
      fderiv ℝ (fun u' ↦ v₁ (s, u')) u + (fderiv ℝ (⇑χ) u).smulRight (η s) := fun s u ↦ by
    have hv1_u : DifferentiableAt ℝ (fun u' ↦ v₁ (s, u')) u :=
      ((hv₁.differentiable (by simp)).comp
        ((differentiable_const s).prodMk differentiable_id)) u
    have hw_u : HasFDerivAt (fun u' ↦ w (s, u')) ((fderiv ℝ (⇑χ) u).smulRight (η s)) u :=
      ((hχ_cd.differentiable (by simp) u).hasFDerivAt).smul_const (η s)
    change fderiv ℝ (fun u' ↦ v₁ (s, u') + w (s, u')) u = _
    rw [fderiv_fun_add hv1_u hw_u.differentiableAt, hw_u.fderiv]
  refine ⟨w, hw_cd, hw_tsupp, fun (q : ℝ × E_u) ↦ ?_, ?_⟩
  · rw [hw_fderiv_u q.1 q.2]
    by_cases hq : q ∈ K_χ
    · have h1 : lam ≤ ‖fderiv ℝ (fun u' ↦ v₁ (q.1, u')) q.2‖ := hlam q hq
      have h2 : ‖(fderiv ℝ (⇑χ) q.2).smulRight (η q.1)‖ < lam / 2 := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        calc ‖fderiv ℝ (⇑χ) q.2‖ * ‖η q.1‖ ≤ M_χ * ‖η q.1‖ :=
              mul_le_mul_of_nonneg_right (hM_χ_ge q.2) (norm_nonneg _)
          _ < M_χ * δ := mul_lt_mul_of_pos_left (hη_norm q.1) hM_χ_pos
          _ = lam / 2 := by simp only [δ]; field_simp
      have hne1 : fderiv ℝ (fun u' ↦ v₁ (q.1, u')) q.2 ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at h1
        linarith
      have hne2 : fderiv ℝ (fun u' ↦ v₁ (q.1, u')) q.2 +
          (fderiv ℝ (⇑χ) q.2).smulRight (η q.1) ≠ 0 := fun h0 ↦ by
        have heq := eq_neg_of_add_eq_zero_left h0
        rw [heq, norm_neg] at h1
        linarith
      simp [hne1, hne2]
    · have hzero : (fderiv ℝ (⇑χ) q.2).smulRight (η q.1) = 0 := by
        rw [mem_prod, not_and_or] at hq
        rcases hq with h1 | h2
        · have hs0 : η q.1 = 0 := hη_supp q.1 fun h' ↦ h1
            (Metric.closedBall_subset_closedBall (hh_le.trans (by linarith)) h')
          simp [hs0]
        · have hu0 : fderiv ℝ (⇑χ) q.2 = 0 := image_eq_zero_of_notMem_tsupport h2
          simp [hu0]
      rw [hzero, add_zero]
  · have hw_ev : w =ᶠ[𝓝 p] fun q ↦ α + (q.1 - p.1) • β := by
      have hχ_ev : (fun q : ℝ × E_u ↦ χ q.2) =ᶠ[𝓝 p] 1 :=
        continuousAt_snd.tendsto.eventually χ.eventuallyEq_one
      have hη_ev' : (fun q : ℝ × E_u ↦ η q.1) =ᶠ[𝓝 p] fun q ↦ α + (q.1 - p.1) • β :=
        continuousAt_fst.tendsto.eventually hη_ev
      filter_upwards [hχ_ev, hη_ev'] with q hq1 hq2
      simp [w, hq1, hq2]
    have hw_val : (v₁ + w) p = z := by
      have hwp : w p = α := by
        have := hw_ev.eq_of_nhds
        simpa using this
      simp [Pi.add_apply, hwp, α]
    have hv1_diff : Differentiable ℝ v₁ := hv₁.differentiable (by simp)
    have hds : deriv (fun s' ↦ (v₁ + w) (s', p.2)) p.1 =
        (2 * ε / (z.1 ^ 2 + z.2 ^ 2)) • (-z.2, z.1) := by
      have hv_s : HasDerivAt (fun s' ↦ v₁ (s', p.2)) (deriv (fun s' ↦ v₁ (s', p.2)) p.1) p.1 :=
        ((hv1_diff.comp (differentiable_id.prodMk (differentiable_const p.2))) p.1).hasDerivAt
      have hw_s : (fun s' ↦ w (s', p.2)) =ᶠ[𝓝 p.1] fun s' ↦ α + (s' - p.1) • β :=
        (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hw_ev
      have haff : HasDerivAt (fun s' ↦ α + (s' - p.1) • β) β p.1 := by
        simpa using (hasDerivAt_const p.1 α).fun_add
          (((hasDerivAt_id p.1).sub_const p.1).smul_const β)
      have hsum := hv_s.fun_add (haff.congr_of_eventuallyEq hw_s)
      simpa [β] using hsum.deriv
    have hds_at : HasDerivAt (fun s' ↦ (v₁ + w) (s', p.2))
        ((2 * ε / (z.1 ^ 2 + z.2 ^ 2)) • (-z.2, z.1)) p.1 := by
      rw [← hds]
      exact (((hv1_diff.add (hw_cd.differentiable (by simp))).comp
        (differentiable_id.prodMk (differentiable_const p.2))) p.1).hasDerivAt
    have hds1 : deriv (fun s' ↦ ((v₁ + w) (s', p.2)).1) p.1 =
        (2 * ε / (z.1 ^ 2 + z.2 ^ 2)) * (-z.2) := by
      have h1 : deriv (fun s' ↦ ((v₁ + w) (s', p.2)).1) p.1 =
          deriv (Prod.fst ∘ fun s' ↦ (v₁ + w) (s', p.2)) p.1 := rfl
      rw [h1, ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt p.1 hds_at).deriv]
      simp [smul_eq_mul]
    have hds2 : deriv (fun s' ↦ ((v₁ + w) (s', p.2)).2) p.1 =
        (2 * ε / (z.1 ^ 2 + z.2 ^ 2)) * z.1 := by
      have h2 : deriv (fun s' ↦ ((v₁ + w) (s', p.2)).2) p.1 =
          deriv (Prod.snd ∘ fun s' ↦ (v₁ + w) (s', p.2)) p.1 := rfl
      rw [h2, ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt p.1 hds_at).deriv]
      simp [smul_eq_mul]
    have hdu0 : fderiv ℝ (fun u' ↦ (v₁ + w) (p.1, u')) p.2 = 0 := by
      rw [hw_fderiv_u p.1 p.2, hp_zero, zero_add]
      have hχ0 : fderiv ℝ (⇑χ) p.2 = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hχ_deriv_p2).eq_of_nhds
      simp [hχ0]
    have hdu_at : HasFDerivAt (fun u' ↦ (v₁ + w) (p.1, u')) (0 : E_u →L[ℝ] ℝ × ℝ) p.2 := by
      rw [← hdu0]
      exact (((hv1_diff.add (hw_cd.differentiable (by simp))).comp
        ((differentiable_const p.1).prodMk differentiable_id)) p.2).hasFDerivAt
    have hdu1 : fderiv ℝ (fun u' ↦ ((v₁ + w) (p.1, u')).1) p.2 = 0 := by
      have h1 : fderiv ℝ (fun u' ↦ ((v₁ + w) (p.1, u')).1) p.2 =
          fderiv ℝ (Prod.fst ∘ fun u' ↦ (v₁ + w) (p.1, u')) p.2 := rfl
      rw [h1, ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp p.2 hdu_at).fderiv]
      simp
    have hdu2 : fderiv ℝ (fun u' ↦ ((v₁ + w) (p.1, u')).2) p.2 = 0 := by
      have h2 : fderiv ℝ (fun u' ↦ ((v₁ + w) (p.1, u')).2) p.2 =
          fderiv ℝ (Prod.snd ∘ fun u' ↦ (v₁ + w) (p.1, u')) p.2 := rfl
      rw [h2, ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp p.2 hdu_at).fderiv]
      simp
    rw [normalScalarBracket_apply, hw_val, hds1, hds2, hdu1, hdu2]
    simp only [zero_apply, add_zero, sub_zero]
    have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    calc ε * (z.1 * ((2 * ε / (z.1 ^ 2 + z.2 ^ 2)) * z.1) -
          z.2 * ((2 * ε / (z.1 ^ 2 + z.2 ^ 2)) * (-z.2)))
        = 2 * (ε * ε) * ((z.1 ^ 2 + z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2)) := by ring
      _ = 2 := by rw [hεsq, div_self hz_sq_pos.ne']; ring

private lemma exists_isolated_zero_on_U {U : Set (ℝ × EuclideanSpace ℝ (Fin 1))}
    (hU_open : IsOpen U) {v_pre : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × ℝ}
    {ρ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ} (hρ_one : closure U ⊆ interior (ρ ⁻¹' {1}))
    (hv_pre : ContDiff ℝ ∞ v_pre) (hρ : ContDiff ℝ ∞ ρ)
    (P : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ)
    (hP_reg : TauCeti.IsRegularValue 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ -(fderiv ℝ (fun u' ↦ v_pre (p.1, u')) p.2)) P)
    {p : ℝ × EuclideanSpace ℝ (Fin 1)} (hpU : p ∈ U)
    (hdp : fderiv ℝ (fun u' ↦ (v_pre (p.1, u') + ρ (p.1, u') • P u')) p.2 = 0) :
    ∃ Wp : Set (ℝ × EuclideanSpace ℝ (Fin 1)),
      IsOpen Wp ∧ p ∈ Wp ∧ Wp ⊆ U ∧
      ∀ q ∈ Wp, fderiv ℝ (fun u' ↦ (v_pre (q.1, u') + ρ (q.1, u') • P u')) q.2 = 0 → q = p := by
  let E_u := EuclideanSpace ℝ (Fin 1)
  let H_u := E_u →L[ℝ] ℝ × ℝ
  let g : ℝ × E_u → H_u := fun q ↦ -(fderiv ℝ (fun u' ↦ v_pre (q.1, u')) q.2)
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_slice_fderiv hv_pre).neg
  let v₁ : ℝ × E_u → ℝ × ℝ := fun q ↦ v_pre q + ρ q • P q.2
  have hv₁_cd : ContDiff ℝ ∞ v₁ := hv_pre.add (hρ.smul (P.contDiff.comp contDiff_snd))
  let d_u : ℝ × E_u → H_u := fun q ↦ fderiv ℝ (fun u' ↦ v₁ (q.1, u')) q.2
  have hdu_cd : ContDiff ℝ ∞ d_u := contDiff_slice_fderiv hv₁_cd
  obtain ⟨hdim_clm, hdim_dom⟩ := finrank_clm_prod_two 1
  have hdim_eq : Module.finrank ℝ (ℝ × E_u) = Module.finrank ℝ H_u := by rw [hdim_clm, hdim_dom]
  have hdu_ev : d_u =ᶠ[𝓝 p] fun q ↦ -g q + P := by
    filter_upwards [hU_open.mem_nhds hpU] with q hqU
    have hρ_ev : ρ =ᶠ[𝓝 q] 1 := Filter.eventually_of_mem
      (isOpen_interior.mem_nhds (hρ_one (subset_closure hqU))) fun _ h ↦ interior_subset h
    have hρ_u : (fun u' ↦ ρ (q.1, u')) =ᶠ[𝓝 q.2] 1 :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hρ_ev
    have hv_u : (fun u' ↦ v₁ (q.1, u')) =ᶠ[𝓝 q.2] fun u' ↦ v_pre (q.1, u') + P u' :=
      hρ_u.mono fun u' hu' ↦ by simp [v₁, hu']
    have hv_u_diff : DifferentiableAt ℝ (fun u' ↦ v_pre (q.1, u')) q.2 :=
      ((hv_pre.differentiable (by simp)).comp
        ((differentiable_const q.1).prodMk differentiable_id)) q.2
    simp only [d_u, g, neg_neg, hv_u.fderiv_eq]
    rw [fderiv_fun_add hv_u_diff P.differentiableAt, P.fderiv]
  have hgp : g p = P := by
    have hp_eq := hdu_ev.eq_of_nhds
    rw [show d_u p = 0 from hdp] at hp_eq
    exact neg_inj.mp (eq_neg_of_add_eq_zero_left hp_eq.symm)
  have hsurj_g : Surjective (fderiv ℝ g p) :=
    TauCeti.isRegularPoint_iff_surjective_fderiv.mp (hP_reg.isRegularPoint hgp)
  have hsurj_du : Surjective (fderiv ℝ d_u p) := by
    have hfd_eq : fderiv ℝ d_u p = -(fderiv ℝ g p) := by
      rw [hdu_ev.fderiv_eq]
      have hg_diff := (hg_cd.differentiable (by simp) p).hasFDerivAt
      exact (hg_diff.neg.add_const P).fderiv
    rw [hfd_eq]
    intro y
    obtain ⟨x, hx⟩ := hsurj_g (-y)
    exact ⟨x, by simp [hx]⟩
  obtain ⟨Wp', hWp'_open, hpWp', hWp'_iso⟩ := exists_isolated_zero_nhd hdim_eq hdu_cd hdp hsurj_du
  exact ⟨Wp' ∩ U, hWp'_open.inter hU_open, ⟨hpWp', hpU⟩, inter_subset_right,
    fun q hq hq0 ↦ hWp'_iso q hq.1 hq0⟩

private lemma exists_posOnZeroSet_of_eq_one {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {C K_pre U V : Set (ℝ × EuclideanSpace ℝ (Fin 1))}
    {A₀ B₀ : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {v_pre : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × ℝ} {ρ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ}
    (hC_closed : IsClosed C)
    (hU_open : IsOpen U) (hKU : K_pre ⊆ U) (hUV : closure U ⊆ V) (hKcpt : IsCompact K_pre)
    (hK_def : K_pre = {p ∈ C | normalScalarBracket ε A₀ B₀ v_pre p ≤ 3 / 4})
    (hρ_one : closure U ⊆ interior (ρ ⁻¹' {1})) (hρ_tsupp : tsupport ρ ⊆ V)
    (hA₀ : ContDiff ℝ ∞ A₀) (hB₀ : ContDiff ℝ ∞ B₀)
    (hv_pre : ContDiff ℝ ∞ v_pre) (hρ : ContDiff ℝ ∞ ρ)
    (hVcpt : IsCompact (closure V)) :
    ∃ v : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × ℝ,
      ContDiff ℝ ∞ v ∧
      (∀ p ∉ closure V, v p = v_pre p) ∧
      (∀ p ∈ C, fderiv ℝ (fun u' ↦ v (p.1, u')) p.2 = 0 →
        1 / 2 < normalScalarBracket ε A₀ B₀ v p) := by
  classical
  let E_u := EuclideanSpace ℝ (Fin 1)
  let H_u := E_u →L[ℝ] ℝ × ℝ
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_norm_normalScalarBracket_sub_lt (ε := ε)
    hVcpt hρ_tsupp hA₀ hB₀ hv_pre hρ
  let g : ℝ × E_u → H_u := fun p ↦ -(fderiv ℝ (fun u' ↦ v_pre (p.1, u')) p.2)
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_slice_fderiv hv_pre).neg
  have hmg : ContMDiff 𝓘(ℝ, ℝ × E_u) 𝓘(ℝ, H_u) ∞ g := contMDiff_iff_contDiff.mpr hg_cd
  obtain ⟨hdim_clm, hdim_dom⟩ := finrank_clm_prod_two 1
  have hdim_eq : Module.finrank ℝ (ℝ × E_u) = Module.finrank ℝ H_u := by
    rw [hdim_clm, hdim_dom]
  have hdense : Dense {P | TauCeti.IsRegularValue 𝓘(ℝ, ℝ × E_u) 𝓘(ℝ, H_u) g P} :=
    hmg.dense_isRegularValue (by simp [hdim_eq])
  obtain ⟨P, hP_ball, hP_reg⟩ := hdense.inter_open_nonempty (Metric.ball (0 : H_u) δ)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hδ_pos⟩
  have hP_norm : ‖P‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hP_ball
  let v₁ : ℝ × E_u → ℝ × ℝ := fun q ↦ v_pre q + ρ q • P q.2
  have hv₁_cd : ContDiff ℝ ∞ v₁ := hv_pre.add (hρ.smul (P.contDiff.comp contDiff_snd))
  let d_u : ℝ × E_u → H_u := fun q ↦ fderiv ℝ (fun u' ↦ v₁ (q.1, u')) q.2
  have hdu_cd : ContDiff ℝ ∞ d_u := contDiff_slice_fderiv hv₁_cd
  let K₁ := {p ∈ C | normalScalarBracket ε A₀ B₀ v₁ p ≤ 1 / 2}
  have hK₁_sub_Kpre : K₁ ⊆ K_pre := by
    rintro p ⟨hpC, hp_le⟩
    rw [hK_def]
    refine ⟨hpC, ?_⟩
    have hclose := abs_lt.mp (hδ P hP_norm p)
    linarith
  have hK₁_sub_U : K₁ ⊆ U := hK₁_sub_Kpre.trans hKU
  have hK₁_closed : IsClosed K₁ :=
    hC_closed.inter (isClosed_le (contDiff_normalScalarBracket hA₀ hB₀ hv₁_cd).continuous
      continuous_const)
  have hK₁_cpt : IsCompact K₁ := hKcpt.of_isClosed_subset hK₁_closed hK₁_sub_Kpre
  let B := K₁ ∩ {p | d_u p = 0}
  have hB_cpt : IsCompact B :=
    hK₁_cpt.inter_right (isClosed_eq hdu_cd.continuous continuous_const)
  have h_isol : ∀ p ∈ B, ∃ Wp : Set (ℝ × E_u),
      IsOpen Wp ∧ p ∈ Wp ∧ Wp ⊆ U ∧ ∀ q ∈ Wp, d_u q = 0 → q = p := fun p ⟨hpK, hdp⟩ ↦ by
    rw [Set.mem_ofPred_eq] at hP_reg
    exact exists_isolated_zero_on_U hU_open hρ_one hv_pre hρ P hP_reg (hK₁_sub_U hpK) hdp
  choose W_map hW_open hpW hWU hW_iso using fun p : B ↦ h_isol p.1 p.2
  have hB_fin : B.Finite := by
    obtain ⟨s, hs⟩ := hB_cpt.elim_finite_subcover (fun p : B ↦ W_map p) (fun p ↦ hW_open p)
      fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩
    refine (s.finite_toSet.image (fun p : B ↦ (p : ℝ × E_u))).subset fun q hq ↦ ?_
    obtain ⟨p, hp_s, hqWp⟩ := mem_iUnion₂.mp (hs hq)
    have hqp := hW_iso p q hqWp hq.2
    exact ⟨p, hp_s, hqp.symm⟩
  let W_ext : ℝ × E_u → Set (ℝ × E_u) := fun p ↦
    if hp : p ∈ B then W_map ⟨p, hp⟩ else U
  have hW_ext_eq : ∀ p (hp : p ∈ B), W_ext p = W_map ⟨p, hp⟩ := fun p hp ↦ by
    dsimp only [W_ext]
    split_ifs with h_if
    · rfl
    · exact (h_if hp).elim
  have hW_ext_open : ∀ p ∈ B, IsOpen (W_ext p) := fun p hp ↦ by
    rw [hW_ext_eq p hp]
    exact hW_open ⟨p, hp⟩
  have hpW_ext : ∀ p ∈ B, p ∈ W_ext p := fun p hp ↦ by
    rw [hW_ext_eq p hp]
    exact hpW ⟨p, hp⟩
  obtain ⟨B_fin, r, hB_eq, hr_pos, hQ_sub, hQ_disj⟩ :=
    exists_disjoint_rectangles hB_fin hW_ext_open hpW_ext
  let Q : ℝ × E_u → Set (ℝ × E_u) := fun p ↦ Metric.closedBall p.1 r ×ˢ Metric.closedBall p.2 r
  have hQ_iso : ∀ p ∈ B_fin, ∀ q ∈ Q p, d_u q = 0 → q = p := fun p hp q hq hq0 ↦ by
    have hpB : p ∈ B := hB_eq ▸ hp
    have hqWp := hQ_sub p hp hq
    rw [hW_ext_eq p hpB] at hqWp
    exact hW_iso ⟨p, hpB⟩ q hqWp hq0
  have hQ_sub_U : ∀ p ∈ B_fin, Q p ⊆ U := fun p hp ↦ by
    have hpB : p ∈ B := hB_eq ▸ hp
    refine (hQ_sub p hp).trans ?_
    rw [hW_ext_eq p hpB]
    exact hWU ⟨p, hpB⟩
  have hw_each : ∀ p : ℝ × E_u, ∃ w : ℝ × E_u → ℝ × ℝ,
      ContDiff ℝ ∞ w ∧
      (p ∈ B_fin →
        tsupport w ⊆ Metric.closedBall p.1 (r / 2) ×ˢ Metric.closedBall p.2 (r / 2) ∧
        (∀ q, fderiv ℝ (fun u' ↦ (v₁ + w) (q.1, u')) q.2 = 0 ↔ d_u q = 0) ∧
        normalScalarBracket ε A₀ B₀ (v₁ + w) p = 2) ∧
      (p ∉ B_fin → w = 0) := by
    intro p
    by_cases hp : p ∈ B_fin
    · have hpB : p ∈ B := hB_eq ▸ hp
      obtain ⟨w, hw_cd, hw_ts, hw_zero, hw_2⟩ :=
        exists_local_jet_perturbation (A₀ := A₀) (B₀ := B₀) hr_pos hε hv₁_cd hpB.2 (hQ_iso p hp)
      exact ⟨w, hw_cd, fun _ ↦ ⟨hw_ts, hw_zero, hw_2⟩, fun h ↦ (h hp).elim⟩
    · exact ⟨0, contDiff_const, fun h ↦ (hp h).elim, fun _ ↦ rfl⟩
  choose w_map hw_cd hw_in hw_out using hw_each
  let v₂ : ℝ × E_u → ℝ × ℝ := fun q ↦ v₁ q + ∑ p ∈ B_fin, w_map p q
  have hv₂_cd : ContDiff ℝ ∞ v₂ := hv₁_cd.add (ContDiff.sum fun p _ ↦ hw_cd p)
  have hw_tsupp_Q : ∀ p ∈ B_fin, tsupport (w_map p) ⊆ Q p := fun p hp ↦
    (hw_in p hp).1.trans (prod_mono (Metric.closedBall_subset_closedBall (by linarith))
      (Metric.closedBall_subset_closedBall (by linarith)))
  refine ⟨v₂, hv₂_cd, fun q hq ↦ ?_, fun q hqC hdu2 ↦ ?_⟩
  · have hqV : q ∉ V := fun h ↦ hq (subset_closure h)
    have hqU : q ∉ U := fun h ↦ hq (subset_closure (hUV (subset_closure h)))
    have hρ0 : ρ q = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hqV (hρ_tsupp h)
    have hw0 : ∀ p ∈ B_fin, w_map p q = 0 := fun p hp ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hqU (hQ_sub_U p hp (hw_tsupp_Q p hp h))
    simp [v₂, v₁, hρ0, Finset.sum_eq_zero hw0]
  · by_cases hq_union : ∃ p ∈ B_fin, q ∈ Q p
    · obtain ⟨p, hp, hqQp⟩ := hq_union
      have hv₂_ev : v₂ =ᶠ[𝓝 q] v₁ + w_map p := by
        have h_other : ∀ p' ∈ B_fin, p' ≠ p → w_map p' =ᶠ[𝓝 q] 0 := fun p' hp' hne ↦ by
          rw [← notMem_tsupport_iff_eventuallyEq]
          intro hmem
          exact (Set.disjoint_left.mp (hQ_disj p hp p' hp' hne.symm)) hqQp (hw_tsupp_Q p' hp' hmem)
        have hfin : ∀ᶠ y in 𝓝 q, ∀ p' : B_fin, p'.1 ≠ p → w_map p'.1 y = 0 :=
          Filter.eventually_all.mpr fun p' ↦ by
            by_cases hne : p'.1 = p
            · exact Filter.Eventually.of_forall fun _ h ↦ (h hne).elim
            · exact (h_other p'.1 p'.2 hne).mono fun y hy _ ↦ hy
        filter_upwards [hfin] with y hy
        simp only [v₂, Pi.add_apply]
        rw [Finset.sum_eq_single p (fun p' hp' hne ↦ hy ⟨p', hp'⟩ hne) (fun h ↦ (h hp).elim)]
      have hdu_ev : (fun u' ↦ v₂ (q.1, u')) =ᶠ[𝓝 q.2] fun u' ↦ (v₁ + w_map p) (q.1, u') :=
        (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hv₂_ev
      rw [hdu_ev.fderiv_eq] at hdu2
      have hdu1_q : d_u q = 0 := ((hw_in p hp).2.1 q).mp hdu2
      have hqp : q = p := hQ_iso p hp q hqQp hdu1_q
      subst hqp
      rw [normalScalarBracket_congr_of_eventuallyEq hv₂_ev, (hw_in q hp).2.2]
      norm_num
    · push Not at hq_union
      have hv₂_ev : v₂ =ᶠ[𝓝 q] v₁ := by
        have h_all : ∀ p' : B_fin, w_map p'.1 =ᶠ[𝓝 q] 0 := fun p' ↦ by
          rw [← notMem_tsupport_iff_eventuallyEq]
          intro hmem
          exact hq_union p'.1 p'.2 (hw_tsupp_Q p'.1 p'.2 hmem)
        have hfin : ∀ᶠ y in 𝓝 q, ∀ p' : B_fin, w_map p'.1 y = 0 := Filter.eventually_all.mpr h_all
        filter_upwards [hfin] with y hy
        simp only [v₂]
        rw [Finset.sum_eq_zero fun p' hp' ↦ hy ⟨p', hp'⟩, add_zero]
      have hdu_ev : (fun u' ↦ v₂ (q.1, u')) =ᶠ[𝓝 q.2] fun u' ↦ v₁ (q.1, u') :=
        (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hv₂_ev
      rw [hdu_ev.fderiv_eq] at hdu2
      have hqK₁ : q ∉ K₁ := fun hqK₁ ↦ by
        have hqB : q ∈ B := ⟨hqK₁, hdu2⟩
        have hqBf : q ∈ B_fin := by rwa [← Finset.mem_coe, hB_eq]
        exact hq_union q hqBf ⟨Metric.mem_closedBall_self hr_pos.le,
          Metric.mem_closedBall_self hr_pos.le⟩
      have hgt : 1 / 2 < normalScalarBracket ε A₀ B₀ v₁ q := by
        by_contra! hle
        exact hqK₁ ⟨hqC, hle⟩
      rwa [normalScalarBracket_congr_of_eventuallyEq hv₂_ev]

/-- Perturbation of a preliminary smooth scalar pair `(a_pre, b_pre)` compactly inside
`C \ Eset` arranging `normalScalarBracket ε A₀ B₀ v > 1 / 2` wherever `d_u v = 0` on `C`. -/
theorem exists_normalScalarBracket_gt_half_of_zero_fderiv {m : ℕ} (hm : 1 ≤ m) {L : ℝ}
    (hL : 0 < L) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {Eset W₀ : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    (hE_closed : IsClosed Eset) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hE_bdry : ({0, L} ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) ⊆ Eset)
    (hE_tail : Set.Icc (0 : ℝ) L ×ˢ {u : EuclideanSpace ℝ (Fin m) | R₀ ≤ ‖u‖} ⊆ Eset)
    (hW₀Open : IsOpen W₀) (hEW₀ : Eset ⊆ W₀)
    {A₀ B₀ : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {a_pre b_pre : ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hA₀ : ContDiff ℝ ∞ A₀) (hB₀ : ContDiff ℝ ∞ B₀)
    (ha_pre : ContDiff ℝ ∞ a_pre) (hb_pre : ContDiff ℝ ∞ b_pre)
    (hPre : ∀ p ∈ W₀ ∩ (Set.Icc (0 : ℝ) L ×ˢ Set.univ),
      normalScalarBracket ε A₀ B₀ (fun q ↦ (a_pre q, b_pre q)) p = 1) :
    ∃ (v : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × ℝ) (W₁ : Set (ℝ × EuclideanSpace ℝ (Fin m))),
      ContDiff ℝ ∞ v ∧ IsOpen W₁ ∧ Eset ⊆ W₁ ∧ W₁ ⊆ W₀ ∧
      (∀ p ∈ W₁, v p = (a_pre p, b_pre p)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))),
        fderiv ℝ (fun u' ↦ v (p.1, u')) p.2 = 0 →
        1 / 2 < normalScalarBracket ε A₀ B₀ v p) := by
  let C : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Set.Icc (0 : ℝ) L ×ˢ Set.univ
  let Ω := C \ Eset
  have hΩ_open : IsOpen Ω := (isOpen_cylinderCompl hL hE_closed hE_bdry).2
  let v_pre : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × ℝ := fun q ↦ (a_pre q, b_pre q)
  have hv_pre : ContDiff ℝ ∞ v_pre := ha_pre.prodMk hb_pre
  let K_pre := {p ∈ C | normalScalarBracket ε A₀ B₀ v_pre p ≤ 3 / 4}
  obtain ⟨hK_cpt, -, hKΩ⟩ := isCompact_sublevel_of_eq_one_nhds hR₀ (c := 3 / 4) (by norm_num)
    hEW₀ hE_tail (contDiff_normalScalarBracket hA₀ hB₀ hv_pre).continuous hPre
  obtain ⟨U, V, ρ, hU_open, _, hKU, hUV, hVΩ, _, hVcpt, hρ_cd, _, hρ_one, _, hρ_tsupp⟩ :=
    exists_sandwich_cutoff hK_cpt hΩ_open hKΩ
  have hC_closed : IsClosed C := isClosed_Icc.prod isClosed_univ
  obtain ⟨v, hv_cd, hv_eq, hv_gt⟩ :
      ∃ v : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × ℝ,
        ContDiff ℝ ∞ v ∧
        (∀ p ∉ closure V, v p = v_pre p) ∧
        (∀ p ∈ C, fderiv ℝ (fun u' ↦ v (p.1, u')) p.2 = 0 →
          1 / 2 < normalScalarBracket ε A₀ B₀ v p) := by
    rcases hm.eq_or_lt with rfl | hm2
    · exact exists_posOnZeroSet_of_eq_one hε hC_closed hU_open hKU hUV hK_cpt rfl
        hρ_one hρ_tsupp hA₀ hB₀ hv_pre hρ_cd hVcpt
    · exact exists_posOnZeroSet_of_two_le (by omega) hKU rfl
        hρ_one hρ_tsupp hA₀ hB₀ hv_pre hρ_cd hVcpt
  refine ⟨v, W₀ ∩ (closure V)ᶜ, hv_cd, hW₀Open.inter isClosed_closure.isOpen_compl,
    subset_inter hEW₀ ?_, inter_subset_left, fun p hp ↦ hv_eq p hp.2, hv_gt⟩
  intro p hpE hpV
  exact (hVΩ hpV).2 hpE

/-- Transverse gradient correction: given a smooth scalar pair `v = (a, b)` satisfying
`normalScalarBracket ε A₀ B₀ v > 1 / 2` wherever `d_u v = 0` on `C` and agreeing with
`(a_pre, b_pre)` near `Eset`, adding `± ε R χ₀ ∇_u b / ∇_u a` to `(A₀, B₀)` achieves
`1 / 2 ≤ ε * ds([Y, Z])` everywhere on `C`. -/
theorem exists_positive_normal_of_posOnTransverseZeroSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {L : ℝ} (hL : 0 < L) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {Eset W₁ : Set (ℝ × E)}
    (hEC : Eset ⊆ Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E))
    (hE_closed : IsClosed Eset) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hE_bdry : ({0, L} ×ˢ (Set.univ : Set E)) ⊆ Eset)
    (hE_tail : Set.Icc (0 : ℝ) L ×ˢ {u : E | R₀ ≤ ‖u‖} ⊆ Eset)
    (hW₁Open : IsOpen W₁) (hEW₁ : Eset ⊆ W₁)
    {A₀ B₀ : ℝ × E → E} {a_pre b_pre : ℝ × E → ℝ} {v : ℝ × E → ℝ × ℝ}
    (hA₀ : ContDiff ℝ ∞ A₀) (hB₀ : ContDiff ℝ ∞ B₀)
    (hv : ContDiff ℝ ∞ v)
    (hAgree : ∀ p ∈ W₁, v p = (a_pre p, b_pre p))
    (hPre : ∀ p ∈ W₁ ∩ (Set.Icc (0 : ℝ) L ×ˢ Set.univ),
      normalScalarBracket ε A₀ B₀ (fun q ↦ (a_pre q, b_pre q)) p = 1)
    (hZero : ∀ p ∈ Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E),
      fderiv ℝ (fun u' ↦ v (p.1, u')) p.2 = 0 →
      1 / 2 < normalScalarBracket ε A₀ B₀ v p) :
    ∃ (Y Z : ℝ × E → ℝ × E) (W : Set (ℝ × E)),
      ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ Z ∧ IsOpen W ∧ Eset ⊆ W ∧ W ⊆ W₁ ∧
      (∀ p ∈ W, Y p = (a_pre p, A₀ p) ∧ Z p = (b_pre p, B₀ p)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set E),
        1 / 2 ≤ ε * (VectorField.mlieBracket 𝓘(ℝ, ℝ × E) Y Z p).1) := by
  let C : Set (ℝ × E) := Set.Icc (0 : ℝ) L ×ˢ Set.univ
  let Ω := C \ Eset
  have hΩ_open : IsOpen Ω := (isOpen_cylinderCompl hL hE_closed hE_bdry).2
  let a : ℝ × E → ℝ := fun p ↦ (v p).1
  let b : ℝ × E → ℝ := fun p ↦ (v p).2
  have ha_cd : ContDiff ℝ ∞ a := contDiff_fst.comp hv
  have hb_cd : ContDiff ℝ ∞ b := contDiff_snd.comp hv
  let grad_a : ℝ × E → E := fun p ↦ ∇ (fun u' ↦ a (p.1, u')) p.2
  let grad_b : ℝ × E → E := fun p ↦ ∇ (fun u' ↦ b (p.1, u')) p.2
  have hga_cd : ContDiff ℝ ∞ grad_a :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (contDiff_slice_fderiv ha_cd)
  have hgb_cd : ContDiff ℝ ∞ grad_b :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (contDiff_slice_fderiv hb_cd)
  let F₂ : ℝ × E → ℝ := normalScalarBracket ε A₀ B₀ v
  let G₂ : ℝ × E → ℝ := fun p ↦ ‖grad_a p‖ ^ 2 + ‖grad_b p‖ ^ 2
  have hF₂_cd : ContDiff ℝ ∞ F₂ := contDiff_normalScalarBracket hA₀ hB₀ hv
  have hG₂_cd : ContDiff ℝ ∞ G₂ :=
    ((hga_cd.norm_sq ℝ).add (hgb_cd.norm_sq ℝ))
  have hF₂_one : ∀ p ∈ W₁ ∩ C, F₂ p = 1 := fun p hp ↦ by
    have hev : v =ᶠ[𝓝 p] fun q ↦ (a_pre q, b_pre q) :=
      Filter.eventually_of_mem (hW₁Open.mem_nhds hp.1) hAgree
    dsimp only [F₂]
    rw [normalScalarBracket_congr_of_eventuallyEq hev]
    exact hPre p hp
  let K₂ := {p ∈ C | F₂ p ≤ 1 / 2}
  obtain ⟨hK₂_cpt, -, hK₂Ω⟩ := isCompact_sublevel_of_eq_one_nhds hR₀ (c := 1 / 2) (by norm_num)
    hEW₁ hE_tail hF₂_cd.continuous hF₂_one
  have hG₂_nonneg : ∀ p, 0 ≤ G₂ p := fun p ↦ by positivity
  have hG₂_pos : ∀ p ∈ K₂, 0 < G₂ p := fun p ⟨hpC, hp_le⟩ ↦ by
    refine lt_of_le_of_ne (hG₂_nonneg p) (Ne.symm fun h0 ↦ ?_)
    have hgab : grad_a p = 0 ∧ grad_b p = 0 := by
      have hsq : ‖grad_a p‖ ^ 2 = 0 ∧ ‖grad_b p‖ ^ 2 = 0 :=
        (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.1),
        norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.2)⟩
    have hfa : fderiv ℝ (fun u' ↦ a (p.1, u')) p.2 = 0 :=
      TauCeti.gradient_eq_zero_iff.mp hgab.1
    have hfb : fderiv ℝ (fun u' ↦ b (p.1, u')) p.2 = 0 :=
      TauCeti.gradient_eq_zero_iff.mp hgab.2
    have hfv : fderiv ℝ (fun u' ↦ v (p.1, u')) p.2 = 0 := by
      have ha_diff : DifferentiableAt ℝ (fun u' ↦ a (p.1, u')) p.2 :=
        ((ha_cd.differentiable (by simp)).comp
          ((differentiable_const p.1).prodMk differentiable_id)) p.2
      have hb_diff : DifferentiableAt ℝ (fun u' ↦ b (p.1, u')) p.2 :=
        ((hb_cd.differentiable (by simp)).comp
          ((differentiable_const p.1).prodMk differentiable_id)) p.2
      have hv_eq : (fun u' ↦ v (p.1, u')) = fun u' ↦ (a (p.1, u'), b (p.1, u')) := rfl
      rw [hv_eq, (ha_diff.hasFDerivAt.prodMk hb_diff.hasFDerivAt).fderiv, hfa, hfb]
      ext <;> simp
    linarith [hZero p hpC hfv]
  obtain ⟨χ₀, R, hχ₀_cd, hχ₀_nonneg, hχ₀_tsupp, hχ₀_one, hR_nonneg, hR_bound⟩ :
      ∃ (χ₀ : ℝ × E → ℝ) (R : ℝ),
        ContDiff ℝ ∞ χ₀ ∧ (∀ p, 0 ≤ χ₀ p) ∧ tsupport χ₀ ⊆ Ω ∧
        (∀ p ∈ K₂, χ₀ p = 1) ∧ 0 ≤ R ∧ (∀ p ∈ K₂, 1 / 2 ≤ F₂ p + R * G₂ p) := by
    rcases K₂.eq_empty_or_nonempty with h_empty | h_ne
    · refine ⟨0, 0, contDiff_const, fun _ ↦ le_rfl, by simp, fun p hp ↦ ?_, le_rfl,
        fun p hp ↦ ?_⟩ <;> [skip; skip] <;> simp [h_empty] at hp
    · obtain ⟨χ₀, hχ₀_cd, hχ₀_range, hχ₀_int, -, hχ₀_tsupp⟩ :=
        hK₂_cpt.exists_contDiff_cutoff hΩ_open hK₂Ω
      have hq_cont : ContinuousOn (fun p ↦ (1 / 2 - F₂ p) / G₂ p) K₂ :=
        (continuous_const.sub hF₂_cd.continuous).continuousOn.div hG₂_cd.continuous.continuousOn
          fun p hp ↦ (hG₂_pos p hp).ne'
      obtain ⟨p_max, -, hp_max⟩ := hK₂_cpt.exists_isMaxOn h_ne hq_cont
      let R := max (0 : ℝ) ((1 / 2 - F₂ p_max) / G₂ p_max)
      refine ⟨χ₀, R, hχ₀_cd, fun p ↦ (hχ₀_range (mem_range_self p)).1, hχ₀_tsupp,
        fun p hp ↦ interior_subset (hχ₀_int hp), le_max_left _ _, fun p hp ↦ ?_⟩
      have hdiv : (1 / 2 - F₂ p) / G₂ p ≤ R := (hp_max hp).trans (le_max_right _ _)
      have hmul := (div_le_iff₀ (hG₂_pos p hp)).mp hdiv
      linarith
  let A : ℝ × E → E := fun p ↦ A₀ p + (ε * R * χ₀ p) • grad_b p
  let B : ℝ × E → E := fun p ↦ B₀ p - (ε * R * χ₀ p) • grad_a p
  let Y : ℝ × E → ℝ × E := fun p ↦ (a p, A p)
  let Z : ℝ × E → ℝ × E := fun p ↦ (b p, B p)
  let W : Set (ℝ × E) := W₁ ∩ (tsupport χ₀)ᶜ
  have hA_cd : ContDiff ℝ ∞ A :=
    hA₀.add (((contDiff_const.mul hχ₀_cd)).smul hgb_cd)
  have hB_cd : ContDiff ℝ ∞ B :=
    hB₀.sub (((contDiff_const.mul hχ₀_cd)).smul hga_cd)
  have hC_diff : C \ Ω = Eset := Set.sdiff_sdiff_cancel_left hEC
  refine ⟨Y, Z, W, ha_cd.prodMk hA_cd, hb_cd.prodMk hB_cd,
    hW₁Open.inter (isClosed_tsupport χ₀).isOpen_compl, ?_,
    inter_subset_left, fun p hp ↦ ?_, fun p hpC ↦ ?_⟩
  · rw [← hC_diff]
    rintro p ⟨hpC, hpΩ⟩
    exact ⟨hEW₁ (hC_diff ▸ ⟨hpC, hpΩ⟩), fun hmem ↦ hpΩ (hχ₀_tsupp hmem)⟩
  · have hχ0 : χ₀ p = 0 := image_eq_zero_of_notMem_tsupport hp.2
    have hv_p := hAgree p hp.1
    have ha_p : a p = a_pre p := congrArg Prod.fst hv_p
    have hb_p : b p = b_pre p := congrArg Prod.snd hv_p
    simp [Y, Z, A, B, ha_p, hb_p, hχ0]
  · have ha_d := (ha_cd.differentiable (by simp) p)
    have hb_d := (hb_cd.differentiable (by simp) p)
    have hA_d := (hA_cd.differentiable (by simp) p)
    have hB_d := (hB_cd.differentiable (by simp) p)
    have hbr := mlieBracket_prod_mk_fst (s := p.1) (u := p.2) ha_d hA_d hb_d hB_d
    have hself_a : fderiv ℝ (fun u' ↦ a (p.1, u')) p.2 (grad_a p) = ‖grad_a p‖ ^ 2 := by
      rw [← inner_gradient_left (𝕜 := ℝ), real_inner_self_eq_norm_sq]
    have hself_b : fderiv ℝ (fun u' ↦ b (p.1, u')) p.2 (grad_b p) = ‖grad_b p‖ ^ 2 := by
      rw [← inner_gradient_left (𝕜 := ℝ), real_inner_self_eq_norm_sq]
    have hfa : fderiv ℝ (fun u' ↦ a (p.1, u')) p.2 (B p) =
        fderiv ℝ (fun u' ↦ a (p.1, u')) p.2 (B₀ p) -
          (ε * R * χ₀ p) * ‖grad_a p‖ ^ 2 := by
      rw [map_sub, map_smul, smul_eq_mul, hself_a]
    have hfb : fderiv ℝ (fun u' ↦ b (p.1, u')) p.2 (A p) =
        fderiv ℝ (fun u' ↦ b (p.1, u')) p.2 (A₀ p) +
          (ε * R * χ₀ p) * ‖grad_b p‖ ^ 2 := by
      rw [map_add, map_smul, smul_eq_mul, hself_b]
    have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hval : ε * (VectorField.mlieBracket 𝓘(ℝ, ℝ × E) Y Z p).1 =
        F₂ p + R * χ₀ p * G₂ p := by
      rw [hbr, hfa, hfb]
      simp only [F₂, G₂, normalScalarBracket_apply, a, b]
      calc ε * ((v p).1 * deriv (fun s' ↦ (v (s', p.2)).2) p.1 -
            (v p).2 * deriv (fun s' ↦ (v (s', p.2)).1) p.1 +
            (fderiv ℝ (fun u' ↦ (v (p.1, u')).2) p.2 (A₀ p) +
              ε * R * χ₀ p * ‖grad_b p‖ ^ 2) -
            (fderiv ℝ (fun u' ↦ (v (p.1, u')).1) p.2 (B₀ p) -
              ε * R * χ₀ p * ‖grad_a p‖ ^ 2))
          = ε * ((v p).1 * deriv (fun s' ↦ (v (s', p.2)).2) p.1 -
              (v p).2 * deriv (fun s' ↦ (v (s', p.2)).1) p.1 +
              fderiv ℝ (fun u' ↦ (v (p.1, u')).2) p.2 (A₀ p) -
              fderiv ℝ (fun u' ↦ (v (p.1, u')).1) p.2 (B₀ p)) +
            (ε * ε) * R * χ₀ p * (‖grad_a p‖ ^ 2 + ‖grad_b p‖ ^ 2) := by ring
        _ = _ := by rw [hεsq]; ring
    rw [hval]
    by_cases hpK : p ∈ K₂
    · rw [hχ₀_one p hpK, mul_one]
      exact hR_bound p hpK
    · have hgt : 1 / 2 < F₂ p := by
        by_contra! hle
        exact hpK ⟨hpC, hle⟩
      have hterm : 0 ≤ R * χ₀ p * G₂ p :=
        mul_nonneg (mul_nonneg hR_nonneg (hχ₀_nonneg p)) (hG₂_nonneg p)
      linarith

/-- Positive normal component extension on a cylinder `C = [0, L] × ℝ^m`: given closed
`Eset ⊆ C` containing `{0, L} × ℝ^m` and `[0, L] × {‖u‖ ≥ R₀}` (`R₀ > 0`), and smooth vector
fields `Ystar, Zstar` on an open neighborhood `N_open ⊇ Eset` satisfying `[Ystar, Zstar] = (ε, 0)`
on `N_open ∩ C` (`ε ∈ {1, -1}`), there exist globally smooth vector fields `Y, Z` on `ℝ × ℝ^m` and
an open neighborhood `W ⊆ N_open` of `Eset` such that `(Y, Z) = (Ystar, Zstar)` on `W` and
`1 / 2 ≤ ε * ([Y, Z] p).1` everywhere on `C`. -/
theorem exists_positive_normal_component
    {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {Eset : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    (hEC : Eset ⊆ Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))))
    (hE_closed : IsClosed Eset)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hE_bdry : ({0, L} ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) ⊆ Eset)
    (hE_tail : Set.Icc (0 : ℝ) L ×ˢ {u : EuclideanSpace ℝ (Fin m) | R₀ ≤ ‖u‖} ⊆ Eset)
    {N_open : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    (hN_open : IsOpen N_open) (hEN : Eset ⊆ N_open)
    {Ystar Zstar : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m)}
    (hYstar : ContDiffOn ℝ ∞ Ystar N_open) (hZstar : ContDiffOn ℝ ∞ Zstar N_open)
    (hBracket : ∀ p ∈ N_open ∩ (Set.Icc (0 : ℝ) L ×ˢ Set.univ),
      VectorField.mlieBracket 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) Ystar Zstar p = (ε, 0)) :
    ∃ (Y Z : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m))
      (W : Set (ℝ × EuclideanSpace ℝ (Fin m))),
      ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ Z ∧ IsOpen W ∧ Eset ⊆ W ∧ W ⊆ N_open ∧
        (∀ p ∈ W, Y p = Ystar p ∧ Z p = Zstar p) ∧
        (∀ p ∈ Set.Icc (0 : ℝ) L ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))),
          1 / 2 ≤ ε * (VectorField.mlieBracket 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) Y Z p).1) := by
  obtain ⟨W₀, a_pre, b_pre, A₀, B₀, hW₀_open, hEW₀, hW₀N, ha_pre, hb_pre, hA₀, hB₀, hPreEq, hPre⟩ :=
    exists_prePair hε hE_closed hN_open hEN hYstar hZstar hBracket
  obtain ⟨v, W₁, hv, hW₁_open, hEW₁, hW₁W₀, hAgree₁, hZero⟩ :=
    exists_normalScalarBracket_gt_half_of_zero_fderiv hm hL hε hE_closed hR₀ hE_bdry hE_tail
      hW₀_open hEW₀ hA₀ hB₀ ha_pre hb_pre hPre
  obtain ⟨Y, Z, W, hY, hZ, hW_open, hEW, hWW₁, hAgree, hPos⟩ :=
    exists_positive_normal_of_posOnTransverseZeroSet hL hε hEC hE_closed hR₀ hE_bdry hE_tail
      hW₁_open hEW₁ hA₀ hB₀ hv hAgree₁ (fun p hp ↦ hPre p ⟨hW₁W₀ hp.1, hp.2⟩) hZero
  refine ⟨Y, Z, W, hY, hZ, hW_open, hEW, hWW₁.trans hW₁W₀ |>.trans hW₀N, fun p hp ↦ ?_, hPos⟩
  obtain ⟨hYp, hZp⟩ := hAgree p hp
  obtain ⟨hYpre, hZpre⟩ := hPreEq p (hW₁W₀ (hWW₁ hp))
  exact ⟨hYp.trans hYpre, hZp.trans hZpre⟩

end PositiveNormal

end VectorField

end Papers.arxiv_2609_05958
