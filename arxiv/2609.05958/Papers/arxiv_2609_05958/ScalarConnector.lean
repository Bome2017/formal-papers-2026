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

public import Papers.arxiv_2609_05958.SmoothLoop
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Scalar connectors on transverse domains

This file constructs the reference scalar pair, the single-box sheared scalar connector, and the
general transverse-domain scalar connector of Section 3.2 of *Single Lie Brackets on Closed
Manifolds* (Zeyu Zeng, `arXiv:2609.05958`).

Given smooth functions `c_in, c_out` on an open transverse domain `U ⊆ EuclideanSpace ℝ (Fin m)`
(`m ≥ 1`) that agree outside a compact subset `K₀ ⊆ U`, we construct smooth vector fields `(Y, Z)`
on `ℝ × U` with `[Y, Z] = ∂_t` everywhere on `ℝ × U` transitioning in any prescribed time interval
`(t₀, t₁)` from the incoming reference pair `(∂_t, (t + c_in) ∂_t)` to the outgoing reference pair
`(∂_t, (t + c_out) ∂_t)` while remaining equal to `(∂_t, (t + c_in) ∂_t)` outside a compact
transverse subset `K_trans ⊆ U`.

## Main declarations

* `VectorField.scalarRefPair`: the second vector field `(t, u) ↦ (t + c u, 0)` of the reference
  scalar pair `R_c = (∂_t, (t + c) ∂_t)`.
* `VectorField.mlieBracket_scalarRefPair`: the Lie bracket identity
  `[∂_t, (t + c) ∂_t] = ∂_t` on `ℝ × U`.
* `VectorField.exists_scalarConnector_box`: single-box scalar connector realizing a discrepancy `Δ`
  compactly supported in an open coordinate box `coordBox lo hi ⊆ U` by conjugating a `+K e_i`
  transverse shift with a small time shear `S_g(s, u) = (s + g u, u)` and following it with an
  ordinary `-K e_i` transverse shift.
* `VectorField.exists_scalarConnector`: general transverse-domain scalar connector decomposing the
  compactly supported discrepancy across finitely many open coordinate boxes in `U` and gluing the
  single-box connectors sequentially in time.

## Source correspondence

* Section 3.2, Lemma 3.2 (`\label{lem:scalar}`) of `main.tex`
  (lines 279–303), together with the reference pair `R_c` (lines 213–219).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_05958

open _root_.AddCircle _root_.Manifold _root_.VectorField

namespace VectorField

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev stdBasis {m : ℕ} (i : Fin m) : Euc m := EuclideanSpace.single i (1 : ℝ)

/-! ### Reference scalar pair and local Lie bracket congruence -/

/-- The second vector field `(t, u) ↦ (t + c u, 0)` of the reference scalar pair
`(∂_t, (t + c) ∂_t)` on `ℝ × EuclideanSpace ℝ (Fin m)`. -/
def scalarRefPair {m : ℕ} (c : EuclideanSpace ℝ (Fin m) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m) :=
  fun p ↦ (p.1 + c p.2, 0)

/-- Definitional expansion of `VectorField.scalarRefPair`. -/
theorem scalarRefPair_def {m : ℕ} (c : EuclideanSpace ℝ (Fin m) → ℝ) :
    scalarRefPair c = fun p ↦ (p.1 + c p.2, 0) := by
  unfold scalarRefPair
  rfl

@[simp, grind =]
theorem scalarRefPair_apply {m : ℕ} (c : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    scalarRefPair c p = (p.1 + c p.2, 0) := by rw [scalarRefPair_def]

/-- On `ℝ × U` for an open set `U` on which `c` is smooth, the reference scalar pair
`(∂_t, scalarRefPair c)` has Lie bracket `∂_t = (1, 0)`. -/
theorem mlieBracket_scalarRefPair {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {c : EuclideanSpace ℝ (Fin m) → ℝ} (hc : ContDiffOn ℝ ∞ c U)
    {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : p ∈ (univ : Set ℝ) ×ˢ U) :
    mlieBracket 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (fun _ ↦ (1, 0)) (scalarRefPair c) p =
      (1, 0) := by
  have hconst := VectorField.mlieBracket_const_left_model_space (𝕜 := ℝ)
    ((1 : ℝ), (0 : Euc m)) (fun q : ℝ × Euc m ↦ (scalarRefPair c q :
      TangentSpace 𝓘(ℝ, ℝ × Euc m) q)) p
  have hc_diff : DifferentiableAt ℝ c p.2 :=
    (hc.contDiffAt (hU.mem_nhds hp.2)).differentiableAt (by simp)
  have hd : HasFDerivAt (scalarRefPair c)
      ((ContinuousLinearMap.fst ℝ ℝ (Euc m) +
        (fderiv ℝ c p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Euc m))).prod 0) p := by
    rw [scalarRefPair_def]
    exact (hasFDerivAt_fst.add (hc_diff.hasFDerivAt.comp p hasFDerivAt_snd)).prodMk
      (hasFDerivAt_const (0 : Euc m) p)
  have hdf : fderiv ℝ (scalarRefPair c) p ((1 : ℝ), (0 : Euc m)) = ((1 : ℝ), (0 : Euc m)) := by
    rw [hd.fderiv]
    simp
  exact hconst.trans hdf

private theorem mlieBracket_eq_of_eventuallyEq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Y₁ Z₁ Y₂ Z₂ : F → F} {p : F}
    (hY : Y₁ =ᶠ[𝓝 p] Y₂) (hZ : Z₁ =ᶠ[𝓝 p] Z₂) :
    mlieBracket 𝓘(ℝ, F) Y₁ Z₁ p = mlieBracket 𝓘(ℝ, F) Y₂ Z₂ p := by
  have h1 : mlieBracket 𝓘(ℝ, F) Y₁ Z₁ p = VectorField.lieBracket ℝ Y₁ Z₁ p :=
    congrFun (VectorField.mlieBracket_eq_lieBracket (V := Y₁) (W := Z₁)) p
  have h2 : mlieBracket 𝓘(ℝ, F) Y₂ Z₂ p = VectorField.lieBracket ℝ Y₂ Z₂ p :=
    congrFun (VectorField.mlieBracket_eq_lieBracket (V := Y₂) (W := Z₂)) p
  rw [h1, h2]
  change fderiv ℝ Z₁ p (Y₁ p) - fderiv ℝ Y₁ p (Z₁ p) =
    fderiv ℝ Z₂ p (Y₂ p) - fderiv ℝ Y₂ p (Z₂ p)
  rw [hY.fderiv_eq, hZ.fderiv_eq, hY.eq_of_nhds, hZ.eq_of_nhds]

/-! ### Sequential gluing of exact pairs across an open time overlap -/

private def timeGlue {α β : Type*} (t_mid : ℝ) (F₁ F₂ : ℝ × α → β) (p : ℝ × α) : β :=
  if p.1 < t_mid then F₁ p else F₂ p

private theorem timeGlue_eq_left_of_lt {α β : Type*} {a t_mid b : ℝ} (ha : a < t_mid)
    {U : Set α} {F₁ F₂ : ℝ × α → β} (hov : ∀ t ∈ Ioo a b, ∀ u ∈ U, F₁ (t, u) = F₂ (t, u))
    {t : ℝ} (ht : t < b) {u : α} (hu : u ∈ U) :
    timeGlue t_mid F₁ F₂ (t, u) = F₁ (t, u) := by
  dsimp [timeGlue]
  split_ifs with h
  · rfl
  · exact (hov t ⟨ha.trans_le (not_lt.1 h), ht⟩ u hu).symm

private theorem timeGlue_eq_right_of_gt {α β : Type*} {a t_mid b : ℝ} (hb : t_mid < b)
    {U : Set α} {F₁ F₂ : ℝ × α → β} (hov : ∀ t ∈ Ioo a b, ∀ u ∈ U, F₁ (t, u) = F₂ (t, u))
    {t : ℝ} (ht : a < t) {u : α} (hu : u ∈ U) :
    timeGlue t_mid F₁ F₂ (t, u) = F₂ (t, u) := by
  dsimp [timeGlue]
  split_ifs with h
  · exact hov t ⟨ht, h.trans hb⟩ u hu
  · rfl

private theorem timeGlue_eq_of_eq {α β : Type*} (t_mid : ℝ) {F₁ F₂ : ℝ × α → β}
    {p : ℝ × α} {v : β} (h₁ : F₁ p = v) (h₂ : F₂ p = v) :
    timeGlue t_mid F₁ F₂ p = v := by
  dsimp [timeGlue]
  split_ifs <;> assumption

private theorem timeGlue_eventuallyEq_left {m : ℕ} {a t_mid b : ℝ} (ha : a < t_mid)
    {U : Set (Euc m)} (hU : IsOpen U) {F₁ F₂ : ℝ × Euc m → ℝ × Euc m}
    (hov : ∀ t ∈ Ioo a b, ∀ u ∈ U, F₁ (t, u) = F₂ (t, u))
    {p : ℝ × Euc m} (hp : p.1 < b) (hu : p.2 ∈ U) :
    timeGlue t_mid F₁ F₂ =ᶠ[𝓝 p] F₁ :=
  eventually_of_mem ((isOpen_Iio.prod hU).mem_nhds ⟨hp, hu⟩) fun ⟨_, _⟩ hs ↦
    timeGlue_eq_left_of_lt ha hov hs.1 hs.2

private theorem timeGlue_eventuallyEq_right {m : ℕ} {a t_mid b : ℝ} (hb : t_mid < b)
    {U : Set (Euc m)} (hU : IsOpen U) {F₁ F₂ : ℝ × Euc m → ℝ × Euc m}
    (hov : ∀ t ∈ Ioo a b, ∀ u ∈ U, F₁ (t, u) = F₂ (t, u))
    {p : ℝ × Euc m} (hp : a < p.1) (hu : p.2 ∈ U) :
    timeGlue t_mid F₁ F₂ =ᶠ[𝓝 p] F₂ :=
  eventually_of_mem ((isOpen_Ioi.prod hU).mem_nhds ⟨hp, hu⟩) fun ⟨_, _⟩ hs ↦
    timeGlue_eq_right_of_gt hb hov hs.1 hs.2

private theorem contDiffOn_timeGlue {m : ℕ} {a t_mid b : ℝ} (ha : a < t_mid) (hb : t_mid < b)
    {U : Set (Euc m)} (hU : IsOpen U) {F₁ F₂ : ℝ × Euc m → ℝ × Euc m}
    (hF₁ : ContDiffOn ℝ ∞ F₁ ((univ : Set ℝ) ×ˢ U))
    (hF₂ : ContDiffOn ℝ ∞ F₂ ((univ : Set ℝ) ×ˢ U))
    (hov : ∀ t ∈ Ioo a b, ∀ u ∈ U, F₁ (t, u) = F₂ (t, u)) :
    ContDiffOn ℝ ∞ (timeGlue t_mid F₁ F₂) ((univ : Set ℝ) ×ˢ U) := by
  intro p hp
  by_cases hlt : p.1 < b
  · exact ((hF₁.contDiffAt ((isOpen_univ.prod hU).mem_nhds hp)).congr_of_eventuallyEq
      (timeGlue_eventuallyEq_left ha hU hov hlt hp.2)).contDiffWithinAt
  · have hgt : a < p.1 := (ha.trans hb).trans_le (not_lt.1 hlt)
    exact ((hF₂.contDiffAt ((isOpen_univ.prod hU).mem_nhds hp)).congr_of_eventuallyEq
      (timeGlue_eventuallyEq_right hb hU hov hgt hp.2)).contDiffWithinAt

private theorem mlieBracket_timeGlue {m : ℕ} {a t_mid b : ℝ} (ha : a < t_mid) (hb : t_mid < b)
    {U : Set (Euc m)} (hU : IsOpen U) {Y₁ Z₁ Y₂ Z₂ : ℝ × Euc m → ℝ × Euc m}
    (hbr₁ : ∀ p ∈ (univ : Set ℝ) ×ˢ U, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₁ Z₁ p = (1, 0))
    (hbr₂ : ∀ p ∈ (univ : Set ℝ) ×ˢ U, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₂ Z₂ p = (1, 0))
    (hovY : ∀ t ∈ Ioo a b, ∀ u ∈ U, Y₁ (t, u) = Y₂ (t, u))
    (hovZ : ∀ t ∈ Ioo a b, ∀ u ∈ U, Z₁ (t, u) = Z₂ (t, u))
    {p : ℝ × Euc m} (hp : p ∈ (univ : Set ℝ) ×ˢ U) :
    mlieBracket 𝓘(ℝ, ℝ × Euc m) (timeGlue t_mid Y₁ Y₂) (timeGlue t_mid Z₁ Z₂) p = (1, 0) := by
  by_cases hlt : p.1 < b
  · rw [mlieBracket_eq_of_eventuallyEq (timeGlue_eventuallyEq_left ha hU hovY hlt hp.2)
      (timeGlue_eventuallyEq_left ha hU hovZ hlt hp.2)]
    exact hbr₁ p hp
  · have hgt : a < p.1 := (ha.trans hb).trans_le (not_lt.1 hlt)
    rw [mlieBracket_eq_of_eventuallyEq (timeGlue_eventuallyEq_right hb hU hovY hgt hp.2)
      (timeGlue_eventuallyEq_right hb hU hovZ hgt hp.2)]
    exact hbr₂ p hp

/-! ### Shear diffeomorphism and single-box scalar connector -/

private def shearDiffeomorph {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g) :
    (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m) where
  toFun p := (p.1 + g p.2, p.2)
  invFun p := (p.1 - g p.2, p.2)
  left_inv := fun ⟨s, u⟩ ↦ by simp
  right_inv := fun ⟨t, u⟩ ↦ by simp
  contMDiff_toFun := ((contDiff_fst.add (hg.comp contDiff_snd)).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_fst.sub (hg.comp contDiff_snd)).prodMk contDiff_snd).contMDiff

private theorem shearDiffeomorph_apply {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    (p : ℝ × Euc m) : shearDiffeomorph hg p = (p.1 + g p.2, p.2) := rfl

private theorem shearDiffeomorph_symm_apply {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    (p : ℝ × Euc m) : (shearDiffeomorph hg).symm p = (p.1 - g p.2, p.2) := rfl

private theorem mpullback_diffeomorph_symm_apply {m : ℕ} (Φ : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m))
    (V : ∀ x : ℝ × Euc m, TangentSpace 𝓘(ℝ, ℝ × Euc m) x) (p : ℝ × Euc m) :
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ.symm V p =
      fderiv ℝ Φ (Φ.symm p) (V (Φ.symm p)) := by
  have hmp := Φ.symm.mfderiv_apply_mpullback (by simp) V p
  have hid := Φ.mfderiv_apply_mfderiv_symm_apply (by simp) (Φ.symm p)
    (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ.symm V p)
  rw [Φ.apply_symm_apply, hmp, mfderiv_eq_fderiv] at hid
  exact hid.symm

private theorem fderiv_shearDiffeomorph_apply {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    (q v : ℝ × Euc m) :
    fderiv ℝ (shearDiffeomorph hg) q v = (v.1 + fderiv ℝ g q.2 v.2, v.2) := by
  have hd_g : HasFDerivAt g (fderiv ℝ g q.2) q.2 :=
    (hg.differentiable (by simp) q.2).hasFDerivAt
  have hd : HasFDerivAt (shearDiffeomorph hg : ℝ × Euc m → ℝ × Euc m)
      ((ContinuousLinearMap.fst ℝ ℝ (Euc m) +
        (fderiv ℝ g q.2).comp (ContinuousLinearMap.snd ℝ ℝ (Euc m))).prod
        (ContinuousLinearMap.snd ℝ ℝ (Euc m))) q := by
    rw [show (shearDiffeomorph hg : ℝ × Euc m → ℝ × Euc m) = fun p ↦ (p.1 + g p.2, p.2) from rfl]
    exact (hasFDerivAt_fst.add (hd_g.comp q hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  rfl

private theorem mpullback_shearDiffeomorph_symm_apply {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    (V : ∀ x : ℝ × Euc m, TangentSpace 𝓘(ℝ, ℝ × Euc m) x) (t : ℝ) (u : Euc m) :
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) (shearDiffeomorph hg).symm V (t, u) =
      ((V (t - g u, u)).1 + fderiv ℝ g u (V (t - g u, u)).2, (V (t - g u, u)).2) :=
  (mpullback_diffeomorph_symm_apply (shearDiffeomorph hg) V (t, u)).trans
    (fderiv_shearDiffeomorph_apply hg (t - g u, u) (V (t - g u, u)))

private theorem exists_shear_profile {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {Δ : Euc m → ℝ} (hΔ_supp : tsupport Δ ⊆ coordBox lo hi) {η : ℝ} (hη : 0 < η) :
    ∃ (g : Euc m → ℝ) (ε : ℝ),
      0 < ε ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ coordBox lo hi ∧
      (∀ u, |g u| < η) ∧
      (∀ u, ((1 / ε) * Δ u) * fderiv ℝ g u (stdBasis i) = Δ u) := by
  have hΔ_cpt : HasCompactSupport Δ := hasCompactSupport_of_tsupport_subset_coordBox hΔ_supp
  obtain ⟨χ, hχ_smooth, _, hχ_one, _, hχ_supp⟩ :=
    hΔ_cpt.exists_contDiff_cutoff (isOpen_coordBox lo hi) hΔ_supp
  let g₀ : Euc m → ℝ := fun u ↦ χ u * u i
  have hg₀_smooth : ContDiff ℝ ∞ g₀ := hχ_smooth.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hg₀_supp : tsupport g₀ ⊆ coordBox lo hi := tsupport_mul_subset_left.trans hχ_supp
  have hg₀_cpt : HasCompactSupport g₀ := hasCompactSupport_of_tsupport_subset_coordBox hg₀_supp
  obtain ⟨M₀, hM₀⟩ := hg₀_smooth.continuous.bounded_above_of_compact_support hg₀_cpt
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hg₀_lt : ∀ u, |g₀ u| < M := fun u ↦ by
    have hle : |g₀ u| ≤ max M₀ 0 := by
      simpa only [Real.norm_eq_abs] using (hM₀ u).trans (le_max_left _ _)
    linarith
  let ε : ℝ := η / M
  have hε : 0 < ε := div_pos hη hM_pos
  let g : Euc m → ℝ := fun u ↦ ε * g₀ u
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_const.mul hg₀_smooth
  have hg_supp : tsupport g ⊆ coordBox lo hi := tsupport_mul_subset_right.trans hg₀_supp
  have hg_bd : ∀ u, |g u| < η := fun u ↦ by
    calc |g u| = ε * |g₀ u| := by rw [abs_mul, abs_of_pos hε]
      _ < (η / M) * M := mul_lt_mul_of_pos_left (hg₀_lt u) hε
      _ = η := div_mul_cancel₀ η hM_pos.ne'
  refine ⟨g, ε, hε, hg_smooth, hg_supp, hg_bd, fun u ↦ ?_⟩
  by_cases hu : u ∈ tsupport Δ
  · have hevχ : χ =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
      eventually_of_mem (isOpen_interior.mem_nhds (hχ_one hu)) fun v hv ↦ interior_subset hv
    have hevg : g =ᶠ[𝓝 u] fun v : Euc m ↦ ε * (EuclideanSpace.proj (𝕜 := ℝ) i) v := by
      filter_upwards [hevχ] with v hv
      simp [g, g₀, hv]
    have hd : HasFDerivAt (fun v : Euc m ↦ ε * (EuclideanSpace.proj (𝕜 := ℝ) i) v)
        (ε • (EuclideanSpace.proj (𝕜 := ℝ) i : Euc m →L[ℝ] ℝ)) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul ε
    have hfg : fderiv ℝ g u (stdBasis i) = ε := by
      rw [hevg.fderiv_eq, hd.fderiv]
      simp [stdBasis]
    rw [hfg]
    field_simp [hε.ne']
  · have hΔ0 : Δ u = 0 := image_eq_zero_of_notMem_tsupport hu
    simp [hΔ0]

private theorem exists_shearedStage {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {U : Set (Euc m)} (hU : IsOpen U) (hboxU : coordBox lo hi ⊆ U)
    {c_in c_out Δ g K : Euc m → ℝ}
    (hc_in : ContDiffOn ℝ ∞ c_in U) (hK : ContDiffOn ℝ ∞ K U)
    (hK_supp : tsupport K ⊆ coordBox lo hi) (hg : ContDiff ℝ ∞ g)
    (hΔ_eq : ∀ u ∈ U, c_out u = c_in u + Δ u)
    (hKg : ∀ u, K u * fderiv ℝ g u (stdBasis i) = Δ u)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hg_bd : ∀ u, |g u| < (t₁ - t₀) / 20) :
    ∃ (Y₁ Z₁ : ℝ × Euc m → ℝ × Euc m) (K_src : Set (Euc m)),
      IsCompact K_src ∧ K_src ⊆ coordBox lo hi ∧
      ContDiffOn ℝ ∞ Y₁ ((univ : Set ℝ) ×ˢ U) ∧ ContDiffOn ℝ ∞ Z₁ ((univ : Set ℝ) ×ˢ U) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ U, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₁ Z₁ p = (1, 0)) ∧
      (∀ t < t₀ + 3 * (t₁ - t₀) / 20, ∀ u ∈ U,
        Y₁ (t, u) = (1, 0) ∧ Z₁ (t, u) = (t + c_in u, 0)) ∧
      (∀ t > t₀ + 9 * (t₁ - t₀) / 20, ∀ u ∈ U,
        Y₁ (t, u) = (1, 0) ∧ Z₁ (t, u) = (t + c_out u, K u • stdBasis i)) ∧
      (∀ t : ℝ, ∀ u ∈ U \ K_src, Y₁ (t, u) = (1, 0) ∧ Z₁ (t, u) = (t + c_in u, 0)) := by
  let ℓ : ℝ := t₁ - t₀
  have hℓ : 0 < ℓ := sub_pos.2 ht
  have hs_lt : t₀ + ℓ / 5 < t₀ + 2 * ℓ / 5 := by linarith
  obtain ⟨Y_src, Z_src, K_src, δ_src, hK_cpt, hK_sub, hδ_src, hY_src, hZ_src,
      hbr_src, hent_src, hexit_src, hoff_src⟩ :=
    exists_transverseShift i hU hboxU hK hK_supp (hc_in.add hg.contDiffOn)
      (contDiffOn_const (c := (0 : ℝ))) (contDiffOn_const (c := (0 : Euc m))) hs_lt
  let S := shearDiffeomorph hg
  let Y₁ := VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) S.symm Y_src
  let Z₁ := VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) S.symm Z_src
  have hS_maps : MapsTo S.symm ((univ : Set ℝ) ×ˢ U) ((univ : Set ℝ) ×ˢ U) :=
    fun ⟨_, _⟩ ⟨_, hu⟩ ↦ ⟨mem_univ _, hu⟩
  have hY₁_smooth : ContDiffOn ℝ ∞ Y₁ ((univ : Set ℝ) ×ˢ U) := by
    rw [show (Y₁ : ℝ × Euc m → ℝ × Euc m) =
      fun p ↦ fderiv ℝ S (S.symm p) (Y_src (S.symm p)) from
      funext (mpullback_diffeomorph_symm_apply S Y_src)]
    exact ((S.contDiff.fderiv_right (m := ∞) (by simp)).comp S.symm.contDiff).contDiffOn.clm_apply
      (hY_src.comp S.symm.contDiff.contDiffOn hS_maps)
  have hZ₁_smooth : ContDiffOn ℝ ∞ Z₁ ((univ : Set ℝ) ×ˢ U) := by
    rw [show (Z₁ : ℝ × Euc m → ℝ × Euc m) =
      fun p ↦ fderiv ℝ S (S.symm p) (Z_src (S.symm p)) from
      funext (mpullback_diffeomorph_symm_apply S Z_src)]
    exact ((S.contDiff.fderiv_right (m := ∞) (by simp)).comp S.symm.contDiff).contDiffOn.clm_apply
      (hZ_src.comp S.symm.contDiff.contDiffOn hS_maps)
  refine ⟨Y₁, Z₁, K_src, hK_cpt, hK_sub, hY₁_smooth, hZ₁_smooth, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hq : S.symm p ∈ (univ : Set ℝ) ×ˢ U := hS_maps hp
    have hY_md := (_root_.TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
      (𝕜 := ℝ) (E := ℝ × Euc m) (V := Y_src) (x := S.symm p)).2
      ((hY_src.contDiffAt ((isOpen_univ.prod hU).mem_nhds hq)).differentiableAt (by simp))
    have hZ_md := (_root_.TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
      (𝕜 := ℝ) (E := ℝ × Euc m) (V := Z_src) (x := S.symm p)).2
      ((hZ_src.contDiffAt ((isOpen_univ.prod hU).mem_nhds hq)).differentiableAt (by simp))
    have hbr := VectorField.mpullback_mlieBracket hY_md hZ_md S.symm.contMDiffAt (by simp)
    change mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₁ Z₁ p = ((1 : ℝ), (0 : Euc m))
    rw [show mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₁ Z₁ p = VectorField.mpullback 𝓘(ℝ, ℝ × Euc m)
        𝓘(ℝ, ℝ × Euc m) S.symm (mlieBracket 𝓘(ℝ, ℝ × Euc m) Y_src Z_src) p from hbr.symm,
      mpullback_diffeomorph_symm_apply, hbr_src (S.symm p) hq]
    exact (fderiv_shearDiffeomorph_apply hg (S.symm p) (1, 0)).trans (by simp)
  · intro t ht_lt u hu
    have hs : t - g u < (t₀ + ℓ / 5) + δ_src := by
      linarith [(abs_lt.1 (hg_bd u)).1, ht_lt, hδ_src]
    obtain ⟨hYs, hZs⟩ := hent_src (t - g u) hs u hu
    dsimp only [Y₁, Z₁, S]
    rw [mpullback_shearDiffeomorph_symm_apply hg Y_src t u,
      mpullback_shearDiffeomorph_symm_apply hg Z_src t u, hYs, hZs]
    simp
  · intro t ht_gt u hu
    have hs : t - g u > (t₀ + 2 * ℓ / 5) - δ_src := by
      linarith [(abs_lt.1 (hg_bd u)).2, ht_gt, hδ_src]
    obtain ⟨hYs, hZs⟩ := hexit_src (t - g u) hs u hu
    dsimp only [Y₁, Z₁, S]
    rw [mpullback_shearDiffeomorph_symm_apply hg Y_src t u,
      mpullback_shearDiffeomorph_symm_apply hg Z_src t u, hYs, hZs]
    simp only [zero_add, add_zero, map_zero, map_smul, smul_eq_mul, Prod.mk.injEq, and_true,
      true_and]
    rw [hKg u, hΔ_eq u hu]
    ring
  · intro t u hu
    obtain ⟨hYs, hZs⟩ := hoff_src (t - g u) u hu
    dsimp only [Y₁, Z₁, S]
    rw [mpullback_shearDiffeomorph_symm_apply hg Y_src t u,
      mpullback_shearDiffeomorph_symm_apply hg Z_src t u, hYs, hZs]
    simp

/-- **Single-box scalar connector.** Given `1 ≤ m`, an open coordinate box `coordBox lo hi ⊆ U`
inside an open set `U ⊆ EuclideanSpace ℝ (Fin m)`, smooth functions `c_in, c_out` on `U` whose
difference `Δ` on `U` satisfies `tsupport Δ ⊆ coordBox lo hi`, and `t₀ < t₁`, there exist smooth
vector fields `Y, Z` on `ℝ × U`, a compact set `K_trans ⊆ coordBox lo hi`, and `δ > 0` such that
`[Y, Z] = ∂_t` on `ℝ × U`, `(Y, Z)` equals `(∂_t, scalarRefPair c_in)` for `t < t₀ + δ` and for
`u ∈ U \ K_trans`, and equals `(∂_t, scalarRefPair c_out)` for `t > t₁ - δ`. -/
theorem exists_scalarConnector_box {m : ℕ} (hm : 1 ≤ m) {lo hi : Fin m → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hboxU : coordBox lo hi ⊆ U)
    {c_in c_out Δ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hc_in : ContDiffOn ℝ ∞ c_in U) (hc_out : ContDiffOn ℝ ∞ c_out U)
    (hΔ_supp : tsupport Δ ⊆ coordBox lo hi)
    (hΔ_eq : ∀ u ∈ U, c_out u = c_in u + Δ u)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∃ (Y Z : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m))
      (K_trans : Set (EuclideanSpace ℝ (Fin m))) (δ : ℝ),
      IsCompact K_trans ∧ K_trans ⊆ coordBox lo hi ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ Y ((univ : Set ℝ) ×ˢ U) ∧ ContDiffOn ℝ ∞ Z ((univ : Set ℝ) ×ˢ U) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ U,
        mlieBracket 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) Y Z p = (1, 0)) ∧
      (∀ t < t₀ + δ, ∀ u ∈ U, Y (t, u) = (1, 0) ∧ Z (t, u) = scalarRefPair c_in (t, u)) ∧
      (∀ t > t₁ - δ, ∀ u ∈ U, Y (t, u) = (1, 0) ∧ Z (t, u) = scalarRefPair c_out (t, u)) ∧
      (∀ t : ℝ, ∀ u ∈ U \ K_trans, Y (t, u) = (1, 0) ∧ Z (t, u) = scalarRefPair c_in (t, u) ∧
        c_out u = c_in u) := by
  let i : Fin m := ⟨0, hm⟩
  let ℓ : ℝ := t₁ - t₀
  have hℓ : 0 < ℓ := sub_pos.2 ht
  have hΔ_U : ContDiffOn ℝ ∞ Δ U :=
    (hc_out.sub hc_in).congr fun u hu ↦ by linarith [hΔ_eq u hu]
  obtain ⟨g, ε, hε, hg_smooth, _, hg_bd, hKg⟩ :=
    exists_shear_profile i hΔ_supp (div_pos hℓ (by norm_num : (0 : ℝ) < 20))
  let K : Euc m → ℝ := fun u ↦ (1 / ε) * Δ u
  have hK_U : ContDiffOn ℝ ∞ K U := contDiffOn_const.mul hΔ_U
  have hK_supp : tsupport K ⊆ coordBox lo hi := tsupport_mul_subset_right.trans hΔ_supp
  obtain ⟨Y₁, Z₁, K_src, hK_src_cpt, hK_src_sub, hY₁, hZ₁, hbr₁, hent₁, hexit₁, hoff₁⟩ :=
    exists_shearedStage i hU hboxU hc_in hK_U hK_supp hg_smooth hΔ_eq hKg ht hg_bd
  have hr_lt : t₀ + 3 * ℓ / 5 < t₀ + 4 * ℓ / 5 := by linarith
  have hnegK_supp : tsupport (-K) ⊆ coordBox lo hi := by
    simpa only [tsupport_neg] using hK_supp
  obtain ⟨Y₂, Z₂, K_inv, δ_inv, hK_inv_cpt, hK_inv_sub, hδ_inv, hY₂, hZ₂, hbr₂,
      hent₂, hexit₂, hoff₂⟩ :=
    exists_transverseShift i hU hboxU hK_U.neg hnegK_supp hc_out hK_U
      (contDiffOn_const (c := (0 : Euc m))) hr_lt
  let a : ℝ := t₀ + 9 * ℓ / 20
  let t_mid : ℝ := t₀ + ℓ / 2
  let b : ℝ := t₀ + 3 * ℓ / 5
  have ha : a < t_mid := by dsimp [a, t_mid]; linarith
  have hb : t_mid < b := by dsimp [t_mid, b]; linarith
  have hovY : ∀ t ∈ Ioo a b, ∀ u ∈ U, Y₁ (t, u) = Y₂ (t, u) := fun t ht_mem u hu ↦ by
    have htb : t < t₀ + 3 * ℓ / 5 := ht_mem.2
    rw [(hexit₁ t ht_mem.1 u hu).1, (hent₂ t (by linarith [htb, hδ_inv]) u hu).1]
  have hovZ : ∀ t ∈ Ioo a b, ∀ u ∈ U, Z₁ (t, u) = Z₂ (t, u) := fun t ht_mem u hu ↦ by
    have htb : t < t₀ + 3 * ℓ / 5 := ht_mem.2
    rw [(hexit₁ t ht_mem.1 u hu).2, (hent₂ t (by linarith [htb, hδ_inv]) u hu).2, add_zero]
  let K_trans : Set (Euc m) := K_src ∪ K_inv ∪ tsupport Δ
  have hΔ_cpt : HasCompactSupport Δ := hasCompactSupport_of_tsupport_subset_coordBox hΔ_supp
  refine ⟨timeGlue t_mid Y₁ Y₂, timeGlue t_mid Z₁ Z₂, K_trans, 3 * ℓ / 20,
    (hK_src_cpt.union hK_inv_cpt).union hΔ_cpt,
    union_subset (union_subset hK_src_sub hK_inv_sub) hΔ_supp, by positivity,
    contDiffOn_timeGlue ha hb hU hY₁ hY₂ hovY,
    contDiffOn_timeGlue ha hb hU hZ₁ hZ₂ hovZ,
    fun p hp ↦ mlieBracket_timeGlue ha hb hU hbr₁ hbr₂ hovY hovZ hp, ?_, ?_, ?_⟩
  · intro t ht_lt u hu
    have htb : t < b := by dsimp [b]; linarith
    rw [timeGlue_eq_left_of_lt ha hovY htb hu, timeGlue_eq_left_of_lt ha hovZ htb hu,
      scalarRefPair_apply]
    exact hent₁ t ht_lt u hu
  · intro t ht_gt u hu
    have hta : a < t := by dsimp [a, ℓ] at *; linarith
    have htr : t > (t₀ + 4 * ℓ / 5) - δ_inv := by dsimp [ℓ] at *; linarith
    rw [timeGlue_eq_right_of_gt hb hovY hta hu, timeGlue_eq_right_of_gt hb hovZ hta hu,
      scalarRefPair_apply]
    obtain ⟨hY₂t, hZ₂t⟩ := hexit₂ t htr u hu
    exact ⟨hY₂t, by simpa using hZ₂t⟩
  · intro t u hu
    have hu_src : u ∈ U \ K_src := ⟨hu.1, fun h ↦ hu.2 (Or.inl (Or.inl h))⟩
    have hu_inv : u ∈ U \ K_inv := ⟨hu.1, fun h ↦ hu.2 (Or.inl (Or.inr h))⟩
    have hu_Δ : u ∉ tsupport Δ := fun h ↦ hu.2 (Or.inr h)
    have hΔ0 : Δ u = 0 := image_eq_zero_of_notMem_tsupport hu_Δ
    have hc_eq : c_out u = c_in u := by rw [hΔ_eq u hu.1, hΔ0, add_zero]
    have hK0 : K u = 0 := by simp [K, hΔ0]
    obtain ⟨hY₁u, hZ₁u⟩ := hoff₁ t u hu_src
    obtain ⟨hY₂u, hZ₂u⟩ := hoff₂ t u hu_inv
    have hZ₂u' : Z₂ (t, u) = (t + c_in u, 0) := by
      rw [hZ₂u, hc_eq, hK0, zero_smul, zero_add]
    exact ⟨timeGlue_eq_of_eq t_mid hY₁u hY₂u,
      by rw [scalarRefPair_apply]; exact timeGlue_eq_of_eq t_mid hZ₁u hZ₂u', hc_eq⟩

/-! ### Coordinate-box partition and general transverse-domain scalar connector -/

private theorem sum_prod_one_sub_mul (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (∏ j ∈ Finset.range k, (1 - f j)) * f k) =
      1 - ∏ j ∈ Finset.range n, (1 - f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

private theorem exists_coordBox_sub_of_mem_open {m : ℕ} {U : Set (Euc m)} (hU : IsOpen U)
    {x : Euc m} (hx : x ∈ U) :
    ∃ lo hi lo' hi' : Fin m → ℝ,
      x ∈ coordBox lo' hi' ∧ closure (coordBox lo' hi') ⊆ coordBox lo hi ∧ coordBox lo hi ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
  let δ : ℝ := r / (2 * ((m : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let lo : Fin m → ℝ := fun j ↦ x j - δ
  let hi : Fin m → ℝ := fun j ↦ x j + δ
  let lo' : Fin m → ℝ := fun j ↦ x j - δ / 2
  let hi' : Fin m → ℝ := fun j ↦ x j + δ / 2
  refine ⟨lo, hi, lo', hi', ?_, ?_, ?_⟩
  · rw [mem_coordBox_iff]
    intro j
    exact ⟨by dsimp [lo']; linarith, by dsimp [hi']; linarith⟩
  · let C : Set (Euc m) := ⋂ j : Fin m, (fun u : Euc m ↦ u j) ⁻¹' Icc (lo' j) (hi' j)
    have hC_closed : IsClosed C :=
      isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
    have hsubC : coordBox lo' hi' ⊆ C := fun u hu ↦
      mem_iInter.2 fun j ↦ Ioo_subset_Icc_self ((mem_coordBox_iff lo' hi' u).1 hu j)
    refine (closure_minimal hsubC hC_closed).trans fun u hu ↦ ?_
    rw [mem_coordBox_iff]
    intro j
    have huj : u j ∈ Icc (lo' j) (hi' j) := mem_iInter.1 hu j
    exact ⟨by dsimp [lo, lo'] at *; linarith [huj.1], by dsimp [hi, hi'] at *; linarith [huj.2]⟩
  · intro u hu
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsum : u - x = ∑ j : Fin m, (u j - x j) • stdBasis j := by
      ext j
      simp [Finset.sum_apply, stdBasis, Pi.single_apply]
    have hterm : ∀ j : Fin m, ‖(u j - x j) • stdBasis j‖ ≤ δ := fun j ↦ by
      have huj := (mem_coordBox_iff lo hi u).1 hu j
      have habs : |u j - x j| ≤ δ := abs_le.2 ⟨by dsimp [lo] at huj; linarith [huj.1],
        by dsimp [hi] at huj; linarith [huj.2]⟩
      rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.orthonormal_single.1 j, mul_one]
      exact habs
    have hmδ : (m : ℝ) * δ < r := by
      have h1 : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ.le
      have h2 : ((m : ℝ) + 1) * δ = r / 2 := by
        dsimp [δ]
        have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]
      linarith
    calc ‖u - x‖ = ‖∑ j : Fin m, (u j - x j) • stdBasis j‖ := by rw [hsum]
      _ ≤ ∑ j : Fin m, ‖(u j - x j) • stdBasis j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, δ := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (m : ℝ) * δ := by simp
      _ < r := hmδ

private theorem exists_coordBox_partition {m : ℕ} {U K₀ : Set (Euc m)} (hU : IsOpen U)
    (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U) :
    ∃ (r : ℕ) (lo hi : ℕ → Fin m → ℝ) (ψ : ℕ → Euc m → ℝ),
      (∀ k < r, coordBox (lo k) (hi k) ⊆ U) ∧
      (∀ k < r, ContDiff ℝ ∞ (ψ k)) ∧
      (∀ k < r, tsupport (ψ k) ⊆ coordBox (lo k) (hi k)) ∧
      (∀ u ∈ K₀, ∑ k ∈ Finset.range r, ψ k u = 1) := by
  have hcover_pt : ∀ x : K₀, ∃ lo hi lo' hi' : Fin m → ℝ,
      (x : Euc m) ∈ coordBox lo' hi' ∧
      closure (coordBox lo' hi') ⊆ coordBox lo hi ∧ coordBox lo hi ⊆ U :=
    fun x ↦ exists_coordBox_sub_of_mem_open hU (hK₀U x.2)
  choose lo_x hi_x lo'_x hi'_x hx_mem hx_clos hx_sub using hcover_pt
  obtain ⟨s, hs_cov⟩ := hK₀.elim_finite_subcover (fun x : K₀ ↦ coordBox (lo'_x x) (hi'_x x))
    (fun x ↦ isOpen_coordBox _ _) (fun u hu ↦ mem_iUnion.2 ⟨⟨u, hu⟩, hx_mem ⟨u, hu⟩⟩)
  let L : List K₀ := s.toList
  let r : ℕ := L.length
  let lo : ℕ → Fin m → ℝ := fun k ↦ if hk : k < r then lo_x L[k] else 0
  let hi : ℕ → Fin m → ℝ := fun k ↦ if hk : k < r then hi_x L[k] else 0
  let lo' : ℕ → Fin m → ℝ := fun k ↦ if hk : k < r then lo'_x L[k] else 0
  let hi' : ℕ → Fin m → ℝ := fun k ↦ if hk : k < r then hi'_x L[k] else 0
  have hφ_ex : ∀ k : ℕ, ∃ φ : Euc m → ℝ, ContDiff ℝ ∞ φ ∧
      (k < r → closure (coordBox (lo' k) (hi' k)) ⊆ interior (φ ⁻¹' {1}) ∧
        tsupport φ ⊆ coordBox (lo k) (hi k)) := fun k ↦ by
    by_cases hk : k < r
    · have hcl : closure (coordBox (lo' k) (hi' k)) ⊆ coordBox (lo k) (hi k) := by
        simpa only [lo, hi, lo', hi', hk, ↓reduceDIte] using hx_clos L[k]
      obtain ⟨φ, hφ_sm, _, hφ_one, _, hφ_supp⟩ :=
        (isCompact_closure_coordBox (lo' k) (hi' k)).exists_contDiff_cutoff
          (isOpen_coordBox (lo k) (hi k)) hcl
      exact ⟨φ, hφ_sm, fun _ ↦ ⟨hφ_one, hφ_supp⟩⟩
    · exact ⟨fun _ ↦ 0, contDiff_const, fun h ↦ absurd h hk⟩
  choose φ hφ_sm hφ_prop using hφ_ex
  let ψ : ℕ → Euc m → ℝ := fun k u ↦ (∏ j ∈ Finset.range k, (1 - φ j u)) * φ k u
  refine ⟨r, lo, hi, ψ, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simpa only [lo, hi, hk, ↓reduceDIte] using hx_sub L[k]
  · intro k _
    have hprod_sm : ∀ n : ℕ, ContDiff ℝ ∞ fun u ↦ ∏ j ∈ Finset.range n, (1 - φ j u) := fun n ↦ by
      induction n with
      | zero => simpa only [Finset.prod_range_zero] using contDiff_const
      | succ n ih =>
        simp_rw [Finset.prod_range_succ]
        exact ih.mul (contDiff_const.sub (hφ_sm n))
    exact (hprod_sm k).mul (hφ_sm k)
  · intro k hk
    exact tsupport_mul_subset_right.trans (hφ_prop k hk).2
  · intro u hu
    obtain ⟨x, hx_mem_U⟩ := mem_iUnion.1 (hs_cov hu)
    obtain ⟨hx_s, hux⟩ := mem_iUnion.1 hx_mem_U
    obtain ⟨k₀, hk₀, hLk₀⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hx_s)
    have hk₀_r : k₀ < r := hk₀
    have hu_lo' : u ∈ coordBox (lo' k₀) (hi' k₀) := by
      simp only [lo', hi', hk₀_r, ↓reduceDIte]
      rwa [hLk₀]
    have hφ1 : φ k₀ u = 1 :=
      interior_subset ((hφ_prop k₀ hk₀_r).1 (subset_closure hu_lo'))
    have hprod0 : (∏ j ∈ Finset.range r, (1 - φ j u)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hk₀_r) (by simp [hφ1])
    dsimp [ψ]
    rw [sum_prod_one_sub_mul (fun j ↦ φ j u) r, hprod0, sub_zero]

private theorem exists_scalarConnector_chain {m : ℕ} (hm : 1 ≤ m) {U : Set (Euc m)}
    (hU : IsOpen U) {c_in : Euc m → ℝ} (hc_in : ContDiffOn ℝ ∞ c_in U)
    (lo hi : ℕ → Fin m → ℝ) (Δ_seq : ℕ → Euc m → ℝ) (n : ℕ)
    (hboxU : ∀ k < n, coordBox (lo k) (hi k) ⊆ U)
    (hΔ_sm : ∀ k < n, ContDiff ℝ ∞ (Δ_seq k))
    (hΔ_supp : ∀ k < n, tsupport (Δ_seq k) ⊆ coordBox (lo k) (hi k))
    {a b : ℝ} (hab : a < b) :
    ∃ (Y Z : ℝ × Euc m → ℝ × Euc m) (K_trans : Set (Euc m)) (δ : ℝ),
      IsCompact K_trans ∧ K_trans ⊆ U ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ Y ((univ : Set ℝ) ×ˢ U) ∧ ContDiffOn ℝ ∞ Z ((univ : Set ℝ) ×ˢ U) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ U, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y Z p = (1, 0)) ∧
      (∀ t < a + δ, ∀ u ∈ U, Y (t, u) = (1, 0) ∧ Z (t, u) = (t + c_in u, 0)) ∧
      (∀ t > b - δ, ∀ u ∈ U, Y (t, u) = (1, 0) ∧
        Z (t, u) = (t + (c_in u + ∑ k ∈ Finset.range n, Δ_seq k u), 0)) ∧
      (∀ t : ℝ, ∀ u ∈ U \ K_trans, Y (t, u) = (1, 0) ∧ Z (t, u) = (t + c_in u, 0) ∧
        ∑ k ∈ Finset.range n, Δ_seq k u = 0) := by
  induction n generalizing a b with
  | zero =>
    have hZ_sm : ContDiffOn ℝ ∞ (scalarRefPair c_in) ((univ : Set ℝ) ×ˢ U) := by
      rw [scalarRefPair_def]
      exact (contDiffOn_fst.add
        (hc_in.comp contDiffOn_snd fun _ (hp : _ ∈ (univ : Set ℝ) ×ˢ U) ↦ hp.2)).prodMk
        contDiffOn_const
    refine ⟨fun _ ↦ (1, 0), scalarRefPair c_in, ∅, (b - a) / 2,
      isCompact_empty, empty_subset U, half_pos (sub_pos.2 hab),
      contDiffOn_const, hZ_sm, fun p hp ↦ mlieBracket_scalarRefPair hU hc_in hp, ?_, ?_, ?_⟩
    · intro t _ u _; simp
    · intro t _ u _; simp
    · intro t u _; simp
  | succ n ih =>
    let t_mid : ℝ := (a + b) / 2
    have ha_mid : a < t_mid := by dsimp [t_mid]; linarith
    have hmid_b : t_mid < b := by dsimp [t_mid]; linarith
    obtain ⟨Y₁, Z₁, K₁, δ₁, hK₁, hK₁U, hδ₁, hY₁, hZ₁, hbr₁, hent₁, hexit₁, hoff₁⟩ :=
      ih (fun k hk ↦ hboxU k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hΔ_sm k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hΔ_supp k (Nat.lt_succ_of_lt hk)) ha_mid
    let c_n : Euc m → ℝ := fun u ↦ c_in u + ∑ k ∈ Finset.range n, Δ_seq k u
    let c_succ : Euc m → ℝ := fun u ↦ c_in u + ∑ k ∈ Finset.range (n + 1), Δ_seq k u
    have hc_n : ContDiffOn ℝ ∞ c_n U := hc_in.add
      (ContDiff.sum fun k hk ↦ hΔ_sm k (Nat.lt_succ_of_lt (Finset.mem_range.1 hk))).contDiffOn
    have hc_succ : ContDiffOn ℝ ∞ c_succ U := hc_in.add
      (ContDiff.sum fun k hk ↦ hΔ_sm k (Finset.mem_range.1 hk)).contDiffOn
    have hstep_eq : ∀ u ∈ U, c_succ u = c_n u + Δ_seq n u := fun u _ ↦ by
      dsimp [c_succ, c_n]
      rw [Finset.sum_range_succ, add_assoc]
    obtain ⟨Y₂, Z₂, K₂, δ₂, hK₂, hK₂_box, hδ₂, hY₂, hZ₂, hbr₂, hent₂, hexit₂, hoff₂⟩ :=
      exists_scalarConnector_box hm hU (hboxU n (Nat.lt_succ_self n)) hc_n hc_succ
        (hΔ_supp n (Nat.lt_succ_self n)) hstep_eq hmid_b
    have hlo_lt : t_mid - δ₁ < t_mid := by linarith
    have hhi_gt : t_mid < t_mid + δ₂ := by linarith
    have hovY : ∀ t ∈ Ioo (t_mid - δ₁) (t_mid + δ₂), ∀ u ∈ U, Y₁ (t, u) = Y₂ (t, u) :=
      fun t ht_mem u hu ↦ by rw [(hexit₁ t ht_mem.1 u hu).1, (hent₂ t ht_mem.2 u hu).1]
    have hovZ : ∀ t ∈ Ioo (t_mid - δ₁) (t_mid + δ₂), ∀ u ∈ U, Z₁ (t, u) = Z₂ (t, u) :=
      fun t ht_mem u hu ↦ by
        rw [(hexit₁ t ht_mem.1 u hu).2, (hent₂ t ht_mem.2 u hu).2, scalarRefPair_apply]
    let δ : ℝ := min δ₁ (min δ₂ ((b - a) / 4))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (div_pos (sub_pos.2 hab) (by norm_num)))
    have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
    have hδ_le₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_q : δ ≤ (b - a) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨timeGlue t_mid Y₁ Y₂, timeGlue t_mid Z₁ Z₂, K₁ ∪ K₂, δ,
      hK₁.union hK₂, union_subset hK₁U (hK₂_box.trans (hboxU n (Nat.lt_succ_self n))), hδ,
      contDiffOn_timeGlue hlo_lt hhi_gt hU hY₁ hY₂ hovY,
      contDiffOn_timeGlue hlo_lt hhi_gt hU hZ₁ hZ₂ hovZ,
      fun p hp ↦ mlieBracket_timeGlue hlo_lt hhi_gt hU hbr₁ hbr₂ hovY hovZ hp, ?_, ?_, ?_⟩
    · intro t ht_lt u hu
      have htb : t < t_mid + δ₂ := by dsimp [t_mid]; linarith
      rw [timeGlue_eq_left_of_lt hlo_lt hovY htb hu, timeGlue_eq_left_of_lt hlo_lt hovZ htb hu]
      exact hent₁ t (by linarith) u hu
    · intro t ht_gt u hu
      have hta : t_mid - δ₁ < t := by dsimp [t_mid]; linarith
      rw [timeGlue_eq_right_of_gt hhi_gt hovY hta hu, timeGlue_eq_right_of_gt hhi_gt hovZ hta hu]
      obtain ⟨hY₂t, hZ₂t⟩ := hexit₂ t (by linarith) u hu
      rw [scalarRefPair_apply] at hZ₂t
      exact ⟨hY₂t, hZ₂t⟩
    · intro t u hu
      have hu₁ : u ∈ U \ K₁ := ⟨hu.1, fun h ↦ hu.2 (Or.inl h)⟩
      have hu₂ : u ∈ U \ K₂ := ⟨hu.1, fun h ↦ hu.2 (Or.inr h)⟩
      obtain ⟨hY₁u, hZ₁u, hsum₁⟩ := hoff₁ t u hu₁
      obtain ⟨hY₂u, hZ₂u, hc_eq⟩ := hoff₂ t u hu₂
      rw [scalarRefPair_apply] at hZ₂u
      have hc_nu : c_n u = c_in u := by dsimp [c_n]; rw [hsum₁, add_zero]
      have hZ₂u' : Z₂ (t, u) = (t + c_in u, 0) := by rw [hZ₂u, hc_nu]
      have hΔn0 : Δ_seq n u = 0 := by linarith [hstep_eq u hu.1, hc_eq]
      have hsum_succ : ∑ k ∈ Finset.range (n + 1), Δ_seq k u = 0 := by
        rw [Finset.sum_range_succ, hsum₁, hΔn0, add_zero]
      exact ⟨timeGlue_eq_of_eq t_mid hY₁u hY₂u, timeGlue_eq_of_eq t_mid hZ₁u hZ₂u', hsum_succ⟩

/-- **Scalar connector on a transverse domain.** Let `U ⊆ EuclideanSpace ℝ (Fin m)` (`1 ≤ m`) be
open, let `c_in, c_out` be smooth functions on `U` agreeing outside a compact subset `K₀ ⊆ U`, and
let `t₀ < t₁`. Then there exist smooth vector fields `Y, Z` on `ℝ × U`, a compact subset
`K_trans ⊆ U`, and `δ > 0` such that `[Y, Z] = ∂_t` on `ℝ × U`, `(Y, Z)` equals
`(∂_t, (t + c_in) ∂_t)` for `t < t₀ + δ`, equals `(∂_t, (t + c_out) ∂_t)` for `t > t₁ - δ`, and
retains the common pair `(∂_t, (t + c_in) ∂_t)` with `c_out = c_in` outside `K_trans`. -/
theorem exists_scalarConnector {m : ℕ} (hm : 1 ≤ m)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {c_in c_out : EuclideanSpace ℝ (Fin m) → ℝ}
    (hc_in : ContDiffOn ℝ ∞ c_in U) (hc_out : ContDiffOn ℝ ∞ c_out U)
    {K₀ : Set (EuclideanSpace ℝ (Fin m))} (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    (hAgree : ∀ u ∈ U \ K₀, c_out u = c_in u)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∃ (Y Z : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m))
      (K_trans : Set (EuclideanSpace ℝ (Fin m))) (δ : ℝ),
      IsCompact K_trans ∧ K_trans ⊆ U ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ Y ((univ : Set ℝ) ×ˢ U) ∧ ContDiffOn ℝ ∞ Z ((univ : Set ℝ) ×ˢ U) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ U,
        mlieBracket 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) Y Z p = (1, 0)) ∧
      (∀ t < t₀ + δ, ∀ u ∈ U, Y (t, u) = (1, 0) ∧ Z (t, u) = (t + c_in u, 0)) ∧
      (∀ t > t₁ - δ, ∀ u ∈ U, Y (t, u) = (1, 0) ∧ Z (t, u) = (t + c_out u, 0)) ∧
      (∀ t : ℝ, ∀ u ∈ U \ K_trans, Y (t, u) = (1, 0) ∧ Z (t, u) = (t + c_in u, 0) ∧
        c_out u = c_in u) := by
  classical
  let Δ : Euc m → ℝ := fun u ↦ if u ∈ U then c_out u - c_in u else 0
  have hΔ_zero_off : ∀ u ∉ K₀, Δ u = 0 := fun u huK₀ ↦ by
    dsimp [Δ]
    split_ifs with huU
    · rw [hAgree u ⟨huU, huK₀⟩, sub_self]
    · rfl
  have hΔ_supp_K₀ : tsupport Δ ⊆ K₀ :=
    closure_minimal (fun u hu ↦ by by_contra h; exact hu (hΔ_zero_off u h)) hK₀.isClosed
  have hΔ_smooth : ContDiff ℝ ∞ Δ := contDiff_iff_contDiffAt.2 fun u ↦ by
    by_cases hu : u ∈ U
    · refine ((hc_out.sub hc_in).contDiffAt (hU.mem_nhds hu)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hu] with v hv
      simp [Δ, hv]
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hu (hK₀U (hΔ_supp_K₀ h)))
  obtain ⟨r, lo, hi, ψ, hboxU, hψ_sm, hψ_supp, hψ_sum⟩ :=
    exists_coordBox_partition hU hK₀ hK₀U
  let Δ_seq : ℕ → Euc m → ℝ := fun k u ↦ ψ k u * Δ u
  have hΔ_decomp : ∀ u : Euc m, ∑ k ∈ Finset.range r, Δ_seq k u = Δ u := fun u ↦ by
    dsimp [Δ_seq]
    rw [← Finset.sum_mul]
    by_cases huK₀ : u ∈ K₀
    · rw [hψ_sum u huK₀, one_mul]
    · rw [hΔ_zero_off u huK₀, mul_zero]
  obtain ⟨Y, Z, K_trans, δ, hK_cpt, hK_U, hδ, hY, hZ, hbr, hent, hexit, hoff⟩ :=
    exists_scalarConnector_chain hm hU hc_in lo hi Δ_seq r hboxU
      (fun k hk ↦ (hψ_sm k hk).mul hΔ_smooth)
      (fun k hk ↦ tsupport_mul_subset_left.trans (hψ_supp k hk)) ht
  refine ⟨Y, Z, K_trans, δ, hK_cpt, hK_U, hδ, hY, hZ, hbr, hent, ?_, ?_⟩
  · intro t ht_gt u hu
    obtain ⟨hYt, hZt⟩ := hexit t ht_gt u hu
    have hsum_u : c_in u + ∑ k ∈ Finset.range r, Δ_seq k u = c_out u := by
      rw [hΔ_decomp u]
      simp only [Δ, hu, ↓reduceIte]
      ring
    rw [hsum_u] at hZt
    exact ⟨hYt, hZt⟩
  · intro t u hu
    obtain ⟨hYt, hZt, hsum0⟩ := hoff t u hu
    have hΔ0 : c_out u - c_in u = 0 := by
      have h := (hΔ_decomp u).symm.trans hsum0
      simpa only [Δ, hu.1, ↓reduceIte] using h
    exact ⟨hYt, hZt, sub_eq_zero.1 hΔ0⟩

end VectorField

end Papers.arxiv_2609_05958
