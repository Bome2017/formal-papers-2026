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

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Papers.arxiv_2609_05958.FlowStraightening

import Mathlib.Analysis.Calculus.Deriv.Prod
import Papers.arxiv_2609_05958.NormalComponent
import Papers.arxiv_2609_05958.ScalarConnector
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Graph Connectors with Lateral Sides Attached

Formalization of Proposition 4.2 of Zeyu Zeng, *Single Lie Brackets on Closed Manifolds*
(`arXiv:2609.05958`, `main.tex`, lines 552–761).

Given a closed transverse disk `P = Metric.closedBall u₀ a` (`a > 0`) inside an open domain `U_g`
with a smooth graph `Γ = {(t, u) : u ∈ P, t = g(u)}` and an exact pair `(Y₀, Z₀)` near `Γ`
satisfying `[Y₀, Z₀] = ∂_t` that equals the reference pair `R = (∂_t, t ∂_t)` near `∂Γ`, we
construct for either sign `ε ∈ {1, -1}` and every height `H > 0` an exact pair `(Y, Z)` on an open
neighborhood of the graph cylinder `{(t, u) : u ∈ P, t = g(u) + ε r, 0 ≤ r ≤ H}` that equals
`(Y₀, Z₀)` near `r = 0`, equals `R` near `r = H`, and equals `R` on a full vertical collar of
`∂P`.

## Main declarations

* `VectorField.exists_graphConnector`: existence of an exact pair on an open neighborhood of the
  graph cylinder matching the entrance pair on an open bottom collar and the reference pair on an
  open top collar and a full open lateral vertical collar.

## Source correspondence

* Section 4.2, Proposition 4.2 (`\label{prop:graph}`, lines 552–761):
  `VectorField.exists_graphConnector`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_05958

open _root_.AddCircle _root_.Manifold _root_.VectorField

namespace VectorField

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### Local Lie bracket congruence and graph diffeomorphisms -/

private theorem eps_mul_self {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> norm_num

private theorem eps_smul_eps_zero {m : ℕ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (ε • ((ε : ℝ), (0 : Euc m)) : ℝ × Euc m) = (1, 0) := by
  ext <;> simp [eps_mul_self hε]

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

private theorem mlieBracket_refPair {m : ℕ} (p : ℝ × Euc m) :
    mlieBracket 𝓘(ℝ, ℝ × Euc m) (fun _ ↦ (1, 0)) (fun q ↦ (q.1, 0)) p = (1, 0) := by
  have h := mlieBracket_scalarRefPair (m := m) isOpen_univ (contDiffOn_const (c := (0 : ℝ)))
    (p := p) ⟨mem_univ _, mem_univ _⟩
  have hZ : scalarRefPair (fun _ : Euc m ↦ (0 : ℝ)) =ᶠ[𝓝 p] fun q : ℝ × Euc m ↦ (q.1, 0) :=
    Filter.Eventually.of_forall fun q ↦ by simp [scalarRefPair_apply]
  exact (mlieBracket_eq_of_eventuallyEq Filter.EventuallyEq.rfl hZ.symm).trans h

private def graphDiffeomorph {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m) where
  toFun p := (g p.2 + ε * p.1, p.2)
  invFun p := (ε * (p.1 - g p.2), p.2)
  left_inv := fun ⟨r, u⟩ ↦ by
    ext <;> dsimp
    calc ε * (g u + ε * r - g u) = (ε * ε) * r := by ring
      _ = r := by rw [eps_mul_self hε, one_mul]
  right_inv := fun ⟨t, u⟩ ↦ by
    ext <;> dsimp
    calc g u + ε * (ε * (t - g u)) = g u + (ε * ε) * (t - g u) := by ring
      _ = t := by rw [eps_mul_self hε]; ring
  contMDiff_toFun :=
    (((hg.comp contDiff_snd).add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd).contMDiff
  contMDiff_invFun :=
    ((contDiff_const.mul (contDiff_fst.sub (hg.comp contDiff_snd))).prodMk contDiff_snd).contMDiff

private theorem graphDiffeomorph_apply {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p : ℝ × Euc m) :
    graphDiffeomorph hg hε p = (g p.2 + ε * p.1, p.2) := rfl

private theorem graphDiffeomorph_symm_apply {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p : ℝ × Euc m) :
    (graphDiffeomorph hg hε).symm p = (ε * (p.1 - g p.2), p.2) := rfl

private theorem fderiv_diffeomorph_symm_apply_fderiv {m : ℕ}
    (Φ : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m)) (q v : ℝ × Euc m) :
    fderiv ℝ Φ.symm (Φ q) (fderiv ℝ Φ q v) = v := by
  have hcomp : fderiv ℝ ((Φ.symm : ℝ × Euc m → ℝ × Euc m) ∘ Φ) q =
      (fderiv ℝ Φ.symm (Φ q)).comp (fderiv ℝ Φ q) :=
    fderiv_comp q (Φ.symm.contDiff.differentiable (by simp) _)
      (Φ.contDiff.differentiable (by simp) _)
  have hid : (Φ.symm : ℝ × Euc m → ℝ × Euc m) ∘ Φ = id := funext Φ.symm_apply_apply
  simpa [hid] using congrArg (fun L_clm : ℝ × Euc m →L[ℝ] ℝ × Euc m ↦ L_clm v) hcomp.symm

private theorem mpullback_diffeomorph_apply {m : ℕ} (Φ : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m))
    (V : ℝ × Euc m → ℝ × Euc m) (p : ℝ × Euc m) :
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ V p =
      fderiv ℝ Φ.symm (Φ p) (V (Φ p)) := by
  have hmp := Φ.mfderiv_apply_mpullback (by simp) V p
  have hid := Φ.mfderiv_symm_apply_mfderiv_apply (by simp) p
    (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ V p)
  rw [hmp, mfderiv_eq_fderiv] at hid
  exact hid.symm

private theorem mpullback_diffeomorph_symm_apply {m : ℕ} (Φ : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m))
    (V : ℝ × Euc m → ℝ × Euc m) (p : ℝ × Euc m) :
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ.symm V p =
      fderiv ℝ Φ (Φ.symm p) (V (Φ.symm p)) :=
  mpullback_diffeomorph_apply Φ.symm V p

private theorem contDiffOn_mpullback_diffeomorph {m : ℕ} (Φ : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m))
    {U V_set : Set (ℝ × Euc m)} (hmaps : MapsTo Φ U V_set)
    {W : ℝ × Euc m → ℝ × Euc m} (hW : ContDiffOn ℝ ∞ W V_set) :
    ContDiffOn ℝ ∞ (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ W) U := by
  rw [show (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ W :
      ℝ × Euc m → ℝ × Euc m) = fun p ↦ fderiv ℝ Φ.symm (Φ p) (W (Φ p)) from
    funext (mpullback_diffeomorph_apply Φ W)]
  exact ((Φ.symm.contDiff.fderiv_right (m := ∞) (by simp)).comp Φ.contDiff).contDiffOn.clm_apply
    (hW.comp Φ.contDiff.contDiffOn hmaps)

private theorem mlieBracket_mpullback_diffeomorph {m : ℕ} (Φ : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m))
    {V_set : Set (ℝ × Euc m)} (hOpen : IsOpen V_set)
    {Y Z : ℝ × Euc m → ℝ × Euc m} (hY : ContDiffOn ℝ ∞ Y V_set) (hZ : ContDiffOn ℝ ∞ Z V_set)
    {p : ℝ × Euc m} (hp : Φ p ∈ V_set) :
    mlieBracket 𝓘(ℝ, ℝ × Euc m)
      (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ Y)
      (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ Z) p =
      fderiv ℝ Φ.symm (Φ p) (mlieBracket 𝓘(ℝ, ℝ × Euc m) Y Z (Φ p)) := by
  have hY_md := (_root_.TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
    (𝕜 := ℝ) (E := ℝ × Euc m) (V := Y) (x := Φ p)).2
    ((hY.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp))
  have hZ_md := (_root_.TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
    (𝕜 := ℝ) (E := ℝ × Euc m) (V := Z) (x := Φ p)).2
    ((hZ.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp))
  have hbr := VectorField.mpullback_mlieBracket hY_md hZ_md Φ.contMDiffAt (by simp)
  exact hbr.symm.trans (mpullback_diffeomorph_apply Φ (mlieBracket 𝓘(ℝ, ℝ × Euc m) Y Z) p)

private theorem fderiv_graphDiffeomorph_apply {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (q v : ℝ × Euc m) :
    fderiv ℝ (graphDiffeomorph hg hε) q v = (fderiv ℝ g q.2 v.2 + ε * v.1, v.2) := by
  have hd_g : HasFDerivAt g (fderiv ℝ g q.2) q.2 :=
    (hg.differentiable (by simp) q.2).hasFDerivAt
  have hd : HasFDerivAt (graphDiffeomorph hg hε : ℝ × Euc m → ℝ × Euc m)
      (((fderiv ℝ g q.2).comp (ContinuousLinearMap.snd ℝ ℝ (Euc m)) +
        ε • ContinuousLinearMap.fst ℝ ℝ (Euc m)).prod
        (ContinuousLinearMap.snd ℝ ℝ (Euc m))) q := by
    rw [show (graphDiffeomorph hg hε : ℝ × Euc m → ℝ × Euc m) =
      fun p ↦ (g p.2 + ε * p.1, p.2) from rfl]
    exact ((hd_g.comp q hasFDerivAt_snd).add (hasFDerivAt_fst.const_mul ε)).prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  rfl

private theorem fderiv_graphDiffeomorph_symm_apply {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (q v : ℝ × Euc m) :
    fderiv ℝ (graphDiffeomorph hg hε).symm q v = (ε * (v.1 - fderiv ℝ g q.2 v.2), v.2) := by
  have hd_g : HasFDerivAt g (fderiv ℝ g q.2) q.2 :=
    (hg.differentiable (by simp) q.2).hasFDerivAt
  have hd : HasFDerivAt ((graphDiffeomorph hg hε).symm : ℝ × Euc m → ℝ × Euc m)
      ((ε • (ContinuousLinearMap.fst ℝ ℝ (Euc m) -
        (fderiv ℝ g q.2).comp (ContinuousLinearMap.snd ℝ ℝ (Euc m)))).prod
        (ContinuousLinearMap.snd ℝ ℝ (Euc m))) q := by
    rw [show ((graphDiffeomorph hg hε).symm : ℝ × Euc m → ℝ × Euc m) =
      fun p ↦ (ε * (p.1 - g p.2), p.2) from rfl]
    exact ((hasFDerivAt_fst.sub (hd_g.comp q hasFDerivAt_snd)).const_mul ε).prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  rfl

private theorem mpullback_graphDiffeomorph_vertical {m : ℕ} {g : Euc m → ℝ} (hg : ContDiff ℝ ∞ g)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (φ : ℝ × Euc m → ℝ) (q : ℝ × Euc m) :
    (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) (graphDiffeomorph hg hε)
      (fun p ↦ (φ p, 0)) q : ℝ × Euc m) = (ε * φ (g q.2 + ε * q.1, q.2), 0) := by
  rw [mpullback_diffeomorph_apply, fderiv_graphDiffeomorph_symm_apply hg hε]
  exact Prod.ext (by simp [graphDiffeomorph_apply]) (by simp)

/-! ### Open-cover and three-band gluing helpers -/

private theorem contDiffOn_of_open_cover₂ {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {O U₁ U₂ : Set E₁} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : O ⊆ U₁ ∪ U₂)
    {F F₁ F₂ : E₁ → E₂} (hF₁ : ContDiffOn ℝ ∞ F₁ U₁) (hF₂ : ContDiffOn ℝ ∞ F₂ U₂)
    (heq₁ : EqOn F F₁ U₁) (heq₂ : EqOn F F₂ U₂) :
    ContDiffOn ℝ ∞ F O := by
  intro p hp
  rcases hcov hp with hp₁ | hp₂
  · exact ((hF₁.contDiffAt (hU₁.mem_nhds hp₁)).congr_of_eventuallyEq
      (eventually_of_mem (hU₁.mem_nhds hp₁) fun _ hq ↦ heq₁ hq)).contDiffWithinAt
  · exact ((hF₂.contDiffAt (hU₂.mem_nhds hp₂)).congr_of_eventuallyEq
      (eventually_of_mem (hU₂.mem_nhds hp₂) fun _ hq ↦ heq₂ hq)).contDiffWithinAt

private theorem mlieBracket_of_open_cover₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U₁ U₂ : Set F} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {Y Z Y₁ Z₁ Y₂ Z₂ : F → F} {w : F}
    (hbr₁ : ∀ q ∈ U₁, mlieBracket 𝓘(ℝ, F) Y₁ Z₁ q = w)
    (hbr₂ : ∀ q ∈ U₂, mlieBracket 𝓘(ℝ, F) Y₂ Z₂ q = w)
    (hY₁ : EqOn Y Y₁ U₁) (hZ₁ : EqOn Z Z₁ U₁)
    (hY₂ : EqOn Y Y₂ U₂) (hZ₂ : EqOn Z Z₂ U₂)
    {p : F} (hp : p ∈ U₁ ∪ U₂) :
    mlieBracket 𝓘(ℝ, F) Y Z p = w := by
  rcases hp with hp₁ | hp₂
  · exact (mlieBracket_eq_of_eventuallyEq
      (eventually_of_mem (hU₁.mem_nhds hp₁) fun _ hq ↦ hY₁ hq)
      (eventually_of_mem (hU₁.mem_nhds hp₁) fun _ hq ↦ hZ₁ hq)).trans (hbr₁ p hp₁)
  · exact (mlieBracket_eq_of_eventuallyEq
      (eventually_of_mem (hU₂.mem_nhds hp₂) fun _ hq ↦ hY₂ hq)
      (eventually_of_mem (hU₂.mem_nhds hp₂) fun _ hq ↦ hZ₂ hq)).trans (hbr₂ p hp₂)

private def threeBandGlue {α β : Type*} (δ_end L : ℝ) (F_bot F_mid F_top : ℝ × α → β)
    (q : ℝ × α) : β :=
  if q.1 < δ_end / 2 then F_bot q else if q.1 < L - δ_end / 2 then F_mid q else F_top q

private theorem threeBandGlue_eq_bot {α β : Type*} {δ_end L : ℝ} (hδL : 2 * δ_end < L)
    {F_bot F_mid F_top : ℝ × α → β}
    (hov_bot : ∀ s ∈ Ioo 0 δ_end, ∀ v : α, F_bot (s, v) = F_mid (s, v))
    {q : ℝ × α} (hq : q.1 < δ_end) :
    threeBandGlue δ_end L F_bot F_mid F_top q = F_bot q := by
  dsimp [threeBandGlue]
  split_ifs with h1 h2
  · rfl
  · exact (hov_bot q.1 ⟨by linarith [not_lt.1 h1], hq⟩ q.2).symm
  · linarith [not_lt.1 h2]

private theorem threeBandGlue_eq_mid {α β : Type*} {δ_end L : ℝ} (hδ : 0 < δ_end)
    {F_bot F_mid F_top : ℝ × α → β}
    (hov_bot : ∀ s ∈ Ioo 0 δ_end, ∀ v : α, F_bot (s, v) = F_mid (s, v))
    (hov_top : ∀ s ∈ Ioo (L - δ_end) L, ∀ v : α, F_mid (s, v) = F_top (s, v))
    {q : ℝ × α} (hq : q.1 ∈ Ioo 0 L) :
    threeBandGlue δ_end L F_bot F_mid F_top q = F_mid q := by
  dsimp [threeBandGlue]
  split_ifs with h1 h2
  · exact hov_bot q.1 ⟨hq.1, by linarith⟩ q.2
  · rfl
  · exact (hov_top q.1 ⟨by linarith [not_lt.1 h2], hq.2⟩ q.2).symm

private theorem threeBandGlue_eq_top {α β : Type*} {δ_end L : ℝ}
    (hδ : 0 < δ_end) (hδL : 2 * δ_end < L)
    {F_bot F_mid F_top : ℝ × α → β}
    (hov_top : ∀ s ∈ Ioo (L - δ_end) L, ∀ v : α, F_mid (s, v) = F_top (s, v))
    {q : ℝ × α} (hq : L - δ_end < q.1) :
    threeBandGlue δ_end L F_bot F_mid F_top q = F_top q := by
  dsimp [threeBandGlue]
  split_ifs with h1 h2
  · linarith
  · exact hov_top q.1 ⟨hq, by linarith⟩ q.2
  · rfl

private theorem contDiffOn_threeBandGlue {m : ℕ} {s₀ δ_end L : ℝ}
    (hδ : 0 < δ_end) (hδL : 2 * δ_end < L)
    {F_bot F_mid F_top : ℝ × Euc m → ℝ × Euc m}
    (h_bot : ContDiffOn ℝ ∞ F_bot (Ioo s₀ δ_end ×ˢ univ))
    (h_mid : ContDiff ℝ ∞ F_mid) (h_top : ContDiff ℝ ∞ F_top)
    (hov_bot : ∀ s ∈ Ioo 0 δ_end, ∀ v : Euc m, F_bot (s, v) = F_mid (s, v))
    (hov_top : ∀ s ∈ Ioo (L - δ_end) L, ∀ v : Euc m, F_mid (s, v) = F_top (s, v)) :
    ContDiffOn ℝ ∞ (threeBandGlue δ_end L F_bot F_mid F_top) (Ioi s₀ ×ˢ univ) := by
  have h_mid_top : ContDiffOn ℝ ∞ (threeBandGlue δ_end L F_bot F_mid F_top) (Ioi 0 ×ˢ univ) :=
    contDiffOn_of_open_cover₂ (U₁ := Ioo 0 L ×ˢ univ) (U₂ := Ioi (L - δ_end) ×ˢ univ)
      (isOpen_Ioo.prod isOpen_univ) (isOpen_Ioi.prod isOpen_univ)
      (fun q hq ↦ by
        by_cases hlt : q.1 < L
        · exact Or.inl ⟨⟨hq.1, hlt⟩, mem_univ _⟩
        · exact Or.inr ⟨by change L - δ_end < q.1; linarith [not_lt.1 hlt], mem_univ _⟩)
      h_mid.contDiffOn h_top.contDiffOn
      (fun q hq ↦ threeBandGlue_eq_mid hδ hov_bot hov_top hq.1)
      (fun q hq ↦ threeBandGlue_eq_top hδ hδL hov_top hq.1)
  exact contDiffOn_of_open_cover₂ (U₁ := Ioo s₀ δ_end ×ˢ univ) (U₂ := Ioi 0 ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ) (isOpen_Ioi.prod isOpen_univ)
    (fun q hq ↦ by
      by_cases hlt : q.1 < δ_end
      · exact Or.inl ⟨⟨hq.1, hlt⟩, mem_univ _⟩
      · exact Or.inr ⟨by change 0 < q.1; linarith [not_lt.1 hlt], mem_univ _⟩)
    h_bot h_mid_top
    (fun q hq ↦ threeBandGlue_eq_bot hδL hov_bot hq.1.2) (fun _ _ ↦ rfl)

/-! ### Metric thickening and global extension of the graph and entrance pair -/

private theorem closedBall_add_half_subset_thickening {m : ℕ} {u₀ : Euc m} {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) :
    closedBall u₀ (a + δ / 2) ⊆ thickening δ (closedBall u₀ a) := by
  intro v hv
  rw [mem_closedBall] at hv
  by_cases hle : dist v u₀ ≤ a
  · exact mem_thickening_iff.2 ⟨v, hle, by simpa using hδ⟩
  · push Not at hle
    let d := dist v u₀
    have hd_pos : 0 < d := ha.trans hle
    let w : Euc m := u₀ + (a / d) • (v - u₀)
    have hw_ball : w ∈ closedBall u₀ a := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos ha hd_pos), ← dist_eq_norm, div_mul_cancel₀ a hd_pos.ne']
    have hsub : v - w = (1 - a / d) • (v - u₀) := by dsimp [w]; rw [sub_smul, one_smul]; abel
    have h1 : 0 ≤ 1 - a / d := sub_nonneg.2 ((div_le_one hd_pos).2 hle.le)
    have hvw : dist v w < δ := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, ← dist_eq_norm]
      have hcalc : (1 - a / d) * d = d - a := by field_simp [hd_pos.ne']
      linarith
    exact mem_thickening_iff.2 ⟨w, hw_ball, hvw⟩

private theorem annulus_subset_thickening_sphere {m : ℕ} {u₀ v : Euc m} {a δ : ℝ}
    (ha : 0 < a) (hδa : δ < a) (hlo : a - δ < dist v u₀) (hhi : dist v u₀ < a + δ) :
    v ∈ thickening δ (sphere u₀ a) := by
  let d := dist v u₀
  have hd_pos : 0 < d := by linarith
  let w : Euc m := u₀ + (a / d) • (v - u₀)
  have hw_sph : w ∈ sphere u₀ a := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos ha hd_pos), ← dist_eq_norm, div_mul_cancel₀ a hd_pos.ne']
  have hsub : v - w = (1 - a / d) • (v - u₀) := by dsimp [w]; rw [sub_smul, one_smul]; abel
  have hvw : dist v w < δ := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    have hcalc : |1 - a / d| * d = |d - a| := by
      calc |1 - a / d| * d = |(1 - a / d) * d| := by rw [abs_mul, abs_of_pos hd_pos]
        _ = |d - a| := by congr 1; field_simp [hd_pos.ne']
    rw [hcalc, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact mem_thickening_iff.2 ⟨w, hw_sph, hvw⟩

private theorem exists_global_graph_and_entrance_ext {m : ℕ}
    {u₀ : Euc m} {a : ℝ} (ha : 0 < a)
    {U_g : Set (Euc m)} (hU_g : IsOpen U_g) (hPU_g : closedBall u₀ a ⊆ U_g)
    {g : Euc m → ℝ} (hg : ContDiffOn ℝ ∞ g U_g)
    {N₀ : Set (ℝ × Euc m)} (hN₀ : IsOpen N₀)
    (hΓ : {p : ℝ × Euc m | p.2 ∈ closedBall u₀ a ∧ p.1 = g p.2} ⊆ N₀)
    {Y₀ Z₀ : ℝ × Euc m → ℝ × Euc m}
    (hY₀ : ContDiffOn ℝ ∞ Y₀ N₀) (hZ₀ : ContDiffOn ℝ ∞ Z₀ N₀)
    (hBracket₀ : ∀ p ∈ N₀, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₀ Z₀ p = (1, 0))
    {N_rim : Set (ℝ × Euc m)} (hN_rim : IsOpen N_rim)
    (hΓ_rim : {p : ℝ × Euc m | p.2 ∈ sphere u₀ a ∧ p.1 = g p.2} ⊆ N_rim)
    (hRef_rim : ∀ p ∈ N_rim, Y₀ p = (1, 0) ∧ Z₀ p = (p.1, 0))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (g_ext : Euc m → ℝ) (hg_ext : ContDiff ℝ ∞ g_ext)
      (δ_t δ_lat : ℝ) (Y₀_ext Z₀_ext : ℝ × Euc m → ℝ × Euc m),
      0 < δ_t ∧ 0 < δ_lat ∧ 4 * δ_lat < a ∧
      ball u₀ (a + 2 * δ_lat) ⊆ U_g ∧
      (∀ u ∈ ball u₀ (a + 2 * δ_lat), g_ext u = g u) ∧
      let J := graphDiffeomorph hg_ext hε
      let O_ent := {p : ℝ × Euc m | (J.symm p).1 ∈ Ioo (-δ_t) δ_t}
      IsOpen O_ent ∧
      ContDiffOn ℝ ∞ Y₀_ext O_ent ∧ ContDiffOn ℝ ∞ Z₀_ext O_ent ∧
      (∀ p ∈ O_ent, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₀_ext Z₀_ext p = (1, 0)) ∧
      (∀ p ∈ O_ent, p.2 ∈ ball u₀ (a + 2 * δ_lat) →
        p ∈ N₀ ∧ Y₀_ext p = Y₀ p ∧ Z₀_ext p = Z₀ p) ∧
      (∀ p ∈ O_ent, a - 4 * δ_lat < dist p.2 u₀ →
        Y₀_ext p = (1, 0) ∧ Z₀_ext p = (p.1, 0)) := by
  classical
  obtain ⟨δ_g, hδ_g, hthick_g⟩ :=
    (isCompact_closedBall u₀ a).exists_thickening_subset_open hU_g hPU_g
  have hK_g_sub : closedBall u₀ (a + δ_g / 2) ⊆ U_g :=
    (closedBall_add_half_subset_thickening ha hδ_g).trans hthick_g
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_supp⟩ :=
    (isCompact_closedBall u₀ (a + δ_g / 2)).exists_contDiff_cutoff hU_g hK_g_sub
  let g_ext : Euc m → ℝ := fun u ↦ if u ∈ U_g then χ u * g u else 0
  have hg_ext_supp : tsupport g_ext ⊆ tsupport χ := by
    refine closure_minimal (fun u hu ↦ subset_tsupport χ ?_) (isClosed_tsupport χ)
    by_contra h0
    exact hu (by simp [g_ext, Function.notMem_support.1 h0])
  have hg_ext : ContDiff ℝ ∞ g_ext := contDiff_iff_contDiffAt.2 fun u ↦ by
    by_cases hu : u ∈ U_g
    · refine ((hχ_cd.contDiffOn.mul hg).contDiffAt (hU_g.mem_nhds hu)).congr_of_eventuallyEq ?_
      filter_upwards [hU_g.mem_nhds hu] with v hv
      simp [g_ext, hv]
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hu (hχ_supp (hg_ext_supp h)))
  have hg_ext_eq : ∀ u ∈ ball u₀ (a + δ_g / 2), g_ext u = g u := fun u hu ↦ by
    have hu_cb : u ∈ closedBall u₀ (a + δ_g / 2) := ball_subset_closedBall hu
    have hχ1 : χ u = 1 := interior_subset (hχ_one hu_cb)
    simp [g_ext, hK_g_sub hu_cb, hχ1]
  let J := graphDiffeomorph hg_ext hε
  obtain ⟨δ₁, hδ₁, hthick₁⟩ :=
    ((isCompact_singleton (x := (0 : ℝ))).prod
      (isCompact_closedBall u₀ a)).exists_thickening_subset_open (hN₀.preimage J.continuous) (by
        rintro ⟨s, v⟩ ⟨hs, hv⟩
        rw [mem_singleton_iff] at hs; subst hs
        have hv_ball : v ∈ ball u₀ (a + δ_g / 2) := mem_ball.2 (by linarith [mem_closedBall.1 hv])
        exact hΓ ⟨hv, by simp [J, graphDiffeomorph_apply, hg_ext_eq v hv_ball]⟩)
  obtain ⟨δ₂, hδ₂, hthick₂⟩ :=
    ((isCompact_singleton (x := (0 : ℝ))).prod
      (isCompact_sphere u₀ a)).exists_thickening_subset_open
      ((hN_rim.inter hN₀).preimage J.continuous) (by
        rintro ⟨s, v⟩ ⟨hs, hv⟩
        rw [mem_singleton_iff] at hs; subst hs
        have hv_cb := sphere_subset_closedBall hv
        have hv_ball : v ∈ ball u₀ (a + δ_g / 2) :=
          mem_ball.2 (by linarith [mem_closedBall.1 hv_cb])
        have hp : J (0, v) ∈ {p : ℝ × Euc m | p.2 ∈ sphere u₀ a ∧ p.1 = g p.2} :=
          ⟨hv, by simp [J, graphDiffeomorph_apply, hg_ext_eq v hv_ball]⟩
        exact ⟨hΓ_rim hp, hΓ ⟨hv_cb, hp.2⟩⟩)
  let δ_t : ℝ := min δ₁ δ₂
  have hδ_t : 0 < δ_t := lt_min hδ₁ hδ₂
  let δ_lat : ℝ := min (min (a / 5) (δ_g / 5)) (min (δ₁ / 5) (δ₂ / 5))
  have hδ_lat : 0 < δ_lat := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have h4δ_lat : 4 * δ_lat < a := by
    have hle : δ_lat ≤ a / 5 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hball_sub_g : ball u₀ (a + 2 * δ_lat) ⊆ ball u₀ (a + δ_g / 2) := by
    have hle : δ_lat ≤ δ_g / 5 := (min_le_left _ _).trans (min_le_right _ _)
    exact ball_subset_ball (by linarith)
  have h_in_N₀ : ∀ s ∈ Ioo (-δ_t) δ_t, ∀ v ∈ ball u₀ (a + 2 * δ_lat), J (s, v) ∈ N₀ := by
    intro s hs v hv
    have hs1 : |s| < δ₁ :=
      abs_lt.2 ⟨by linarith [min_le_left δ₁ δ₂, hs.1], hs.2.trans_le (min_le_left _ _)⟩
    have hle1 : δ_lat ≤ δ₁ / 5 := (min_le_right _ _).trans (min_le_left _ _)
    have hv1 : v ∈ closedBall u₀ (a + δ₁ / 2) := mem_closedBall.2 (by linarith [mem_ball.1 hv])
    obtain ⟨w, hw, hvw⟩ :=
      mem_thickening_iff.1 (closedBall_add_half_subset_thickening ha hδ₁ hv1)
    exact hthick₁ (mem_thickening_iff.2 ⟨(0, w), ⟨rfl, hw⟩,
      by rw [Prod.dist_eq]; exact max_lt (by simpa using hs1) hvw⟩)
  have h_in_rim : ∀ s ∈ Ioo (-δ_t) δ_t, ∀ v : Euc m,
      a - 4 * δ_lat < dist v u₀ → dist v u₀ < a + 2 * δ_lat → J (s, v) ∈ N_rim ∩ N₀ := by
    intro s hs v hlo hhi
    have hs2 : |s| < δ₂ :=
      abs_lt.2 ⟨by linarith [min_le_right δ₁ δ₂, hs.1], hs.2.trans_le (min_le_right _ _)⟩
    have hle2 : δ_lat ≤ δ₂ / 5 := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_ann_2 : 4 * δ_lat < δ₂ := by linarith
    obtain ⟨w, hw, hvw⟩ := mem_thickening_iff.1
      (annulus_subset_thickening_sphere ha h4δ_lat hlo (by linarith))
    exact hthick₂ (mem_thickening_iff.2 ⟨(0, w), ⟨rfl, hw⟩,
      by rw [Prod.dist_eq]; exact max_lt (by simpa using hs2) (hvw.trans hδ_ann_2)⟩)
  let O_ent : Set (ℝ × Euc m) := {p | (J.symm p).1 ∈ Ioo (-δ_t) δ_t}
  have hO_ent_open : IsOpen O_ent :=
    isOpen_Ioo.preimage (continuous_fst.comp J.symm.continuous)
  let Y₀_ext : ℝ × Euc m → ℝ × Euc m := fun p ↦ if dist p.2 u₀ < a then Y₀ p else (1, 0)
  let Z₀_ext : ℝ × Euc m → ℝ × Euc m := fun p ↦ if dist p.2 u₀ < a then Z₀ p else (p.1, 0)
  have hp_eq_J : ∀ p : ℝ × Euc m, J ((J.symm p).1, p.2) = p := fun p ↦ by
    have h2 : (J.symm p).2 = p.2 := rfl
    rw [← h2, Prod.mk.eta, J.apply_symm_apply]
  have hExt_rim : ∀ p ∈ O_ent, a - 4 * δ_lat < dist p.2 u₀ →
      Y₀_ext p = (1, 0) ∧ Z₀_ext p = (p.1, 0) := by
    intro p hp hlo
    dsimp [Y₀_ext, Z₀_ext]
    split_ifs with hlt
    · exact hRef_rim p (hp_eq_J p ▸ (h_in_rim (J.symm p).1 hp p.2 hlo (by linarith)).1)
    · exact ⟨rfl, rfl⟩
  have hExt_ball : ∀ p ∈ O_ent, p.2 ∈ ball u₀ (a + 2 * δ_lat) →
      p ∈ N₀ ∧ Y₀_ext p = Y₀ p ∧ Z₀_ext p = Z₀ p := by
    intro p hp hv
    refine ⟨hp_eq_J p ▸ h_in_N₀ (J.symm p).1 hp p.2 hv, ?_⟩
    dsimp [Y₀_ext, Z₀_ext]
    split_ifs with hlt
    · exact ⟨rfl, rfl⟩
    · obtain ⟨hY_ref, hZ_ref⟩ := hRef_rim p
        (hp_eq_J p ▸ (h_in_rim (J.symm p).1 hp p.2 (by linarith [not_lt.1 hlt]) (mem_ball.1 hv)).1)
      exact ⟨hY_ref.symm, hZ_ref.symm⟩
  have hU_in_open : IsOpen (O_ent ∩ {p : ℝ × Euc m | dist p.2 u₀ < a}) :=
    hO_ent_open.inter (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)
  have hU_out_open : IsOpen (O_ent ∩ {p : ℝ × Euc m | a - 4 * δ_lat < dist p.2 u₀}) :=
    hO_ent_open.inter (isOpen_lt continuous_const (continuous_snd.dist continuous_const))
  have hcov_ent : O_ent ⊆ (O_ent ∩ {p : ℝ × Euc m | dist p.2 u₀ < a}) ∪
      (O_ent ∩ {p : ℝ × Euc m | a - 4 * δ_lat < dist p.2 u₀}) := fun p hp ↦ by
    by_cases hlt : dist p.2 u₀ < a
    · exact Or.inl ⟨hp, hlt⟩
    · have hge : a ≤ dist p.2 u₀ := not_lt.1 hlt
      exact Or.inr ⟨hp, by change a - 4 * δ_lat < dist p.2 u₀; linarith⟩
  have hU_in_N₀ : O_ent ∩ {p : ℝ × Euc m | dist p.2 u₀ < a} ⊆ N₀ :=
    fun p hp ↦ (hExt_ball p hp.1 (mem_ball.2 (by linarith [show dist p.2 u₀ < a from hp.2]))).1
  have hY₀_ext_cd : ContDiffOn ℝ ∞ Y₀_ext O_ent :=
    contDiffOn_of_open_cover₂ hU_in_open hU_out_open hcov_ent (hY₀.mono hU_in_N₀) contDiffOn_const
      (fun q hq ↦ by simp [Y₀_ext, show dist q.2 u₀ < a from hq.2])
      (fun q hq ↦ (hExt_rim q hq.1 hq.2).1)
  have hZ₀_ext_cd : ContDiffOn ℝ ∞ Z₀_ext O_ent :=
    contDiffOn_of_open_cover₂ hU_in_open hU_out_open hcov_ent (hZ₀.mono hU_in_N₀)
      (contDiffOn_fst.prodMk contDiffOn_const)
      (fun q hq ↦ by simp [Z₀_ext, show dist q.2 u₀ < a from hq.2])
      (fun q hq ↦ (hExt_rim q hq.1 hq.2).2)
  have hBr_ext : ∀ p ∈ O_ent, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₀_ext Z₀_ext p = (1, 0) :=
    fun p hp ↦ mlieBracket_of_open_cover₂ hU_in_open hU_out_open
      (fun q hq ↦ hBracket₀ q (hU_in_N₀ hq)) (fun q _ ↦ mlieBracket_refPair q)
      (fun q hq ↦ by simp [Y₀_ext, show dist q.2 u₀ < a from hq.2])
      (fun q hq ↦ by simp [Z₀_ext, show dist q.2 u₀ < a from hq.2])
      (fun q hq ↦ (hExt_rim q hq.1 hq.2).1) (fun q hq ↦ (hExt_rim q hq.1 hq.2).2) (hcov_ent hp)
  exact ⟨g_ext, hg_ext, δ_t, δ_lat, Y₀_ext, Z₀_ext, hδ_t, hδ_lat, h4δ_lat,
    hball_sub_g.trans (ball_subset_closedBall.trans hK_g_sub),
    fun u hu ↦ hg_ext_eq u (hball_sub_g hu),
    hO_ent_open, hY₀_ext_cd, hZ₀_ext_cd, hBr_ext, hExt_ball, hExt_rim⟩

/-! ### Auxiliary cylinder positive-normal pair and complete bracket field -/

private theorem exists_auxiliary_cylinder_pair {m : ℕ} (hm : 1 ≤ m)
    {u₀ : Euc m} {a δ_t δ_lat : ℝ} (hδ_lat : 0 < δ_lat) (h4δ_lat : 4 * δ_lat < a)
    {g_ext : Euc m → ℝ} (hg_ext : ContDiff ℝ ∞ g_ext)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {Y₀_ext Z₀_ext : ℝ × Euc m → ℝ × Euc m}
    (hO_ent_open : IsOpen {p : ℝ × Euc m |
      ((graphDiffeomorph hg_ext hε).symm p).1 ∈ Ioo (-δ_t) δ_t})
    (hY₀_ext_cd : ContDiffOn ℝ ∞ Y₀_ext
      {p : ℝ × Euc m | ((graphDiffeomorph hg_ext hε).symm p).1 ∈ Ioo (-δ_t) δ_t})
    (hZ₀_ext_cd : ContDiffOn ℝ ∞ Z₀_ext
      {p : ℝ × Euc m | ((graphDiffeomorph hg_ext hε).symm p).1 ∈ Ioo (-δ_t) δ_t})
    (hBr_ext : ∀ p ∈ {p : ℝ × Euc m | ((graphDiffeomorph hg_ext hε).symm p).1 ∈ Ioo (-δ_t) δ_t},
      mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₀_ext Z₀_ext p = (1, 0))
    (hExt_rim : ∀ p ∈ {p : ℝ × Euc m | ((graphDiffeomorph hg_ext hε).symm p).1 ∈ Ioo (-δ_t) δ_t},
      a - 4 * δ_lat < dist p.2 u₀ → Y₀_ext p = (1, 0) ∧ Z₀_ext p = (p.1, 0))
    {L : ℝ} (hL : 0 < L) (hL_dt : L ≤ δ_t / 2) :
    let J := graphDiffeomorph hg_ext hε
    let δ₀ := L / 3
    let r_lat := a - 3 * δ_lat
    ∃ (Yhat_ext Zhat_ext V : ℝ × Euc m → ℝ × Euc m) (δ_end : ℝ) (K_V : Set (ℝ × Euc m)),
      0 < δ_end ∧ δ_end < δ₀ ∧ IsCompact K_V ∧
      ContDiffOn ℝ ∞ Yhat_ext (Ioi (-δ₀) ×ˢ univ) ∧
      ContDiffOn ℝ ∞ Zhat_ext (Ioi (-δ₀) ×ˢ univ) ∧
      ContDiff ℝ ∞ V ∧
      (∀ q ∈ Ioi (-δ₀) ×ˢ (univ : Set (Euc m)),
        V q = ε • (mlieBracket 𝓘(ℝ, ℝ × Euc m) Yhat_ext Zhat_ext q : ℝ × Euc m)) ∧
      (∀ q ∉ K_V, V q = (1, 0)) ∧
      (∀ q : ℝ × Euc m, 1 / 2 ≤ (V q).1) ∧
      (∀ q : ℝ × Euc m, q.1 < δ_end → V q = (1, 0)) ∧
      (∀ q : ℝ × Euc m, L - δ_end < q.1 →
        V q = (1, 0) ∧ Yhat_ext q = (ε, 0) ∧ Zhat_ext q = (ε * (g_ext q.2 + ε * q.1), 0)) ∧
      (∀ q : ℝ × Euc m, -δ₀ < q.1 → q.1 < δ_end →
        Yhat_ext q = VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) J Y₀_ext q ∧
        Zhat_ext q = VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) J Z₀_ext q) ∧
      (∀ q : ℝ × Euc m, r_lat < dist q.2 u₀ →
        V q = (1, 0) ∧
        (-δ₀ < q.1 → Yhat_ext q = (ε, 0) ∧ Zhat_ext q = (ε * (g_ext q.2 + ε * q.1), 0))) := by
  classical
  intro J δ₀ r_lat
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hr_lat : 0 < r_lat := by dsimp [r_lat]; linarith
  let R_tail : ℝ := ‖u₀‖ + r_lat
  have hR_tail : 0 < R_tail := add_pos_of_nonneg_of_pos (norm_nonneg u₀) hr_lat
  let Eset : Set (ℝ × Euc m) :=
    ({0, L} ×ˢ univ) ∪ (Icc 0 L ×ˢ {v : Euc m | r_lat ≤ dist v u₀})
  have hEC : Eset ⊆ Icc (0 : ℝ) L ×ˢ (univ : Set (Euc m)) := by
    rintro ⟨s, v⟩ (⟨rfl | rfl, -⟩ | ⟨hs, -⟩)
    · exact ⟨⟨le_rfl, hL.le⟩, mem_univ _⟩
    · exact ⟨⟨hL.le, le_rfl⟩, mem_univ _⟩
    · exact ⟨hs, mem_univ _⟩
  have hE_closed : IsClosed Eset :=
    ((isClosed_singleton.union isClosed_singleton).prod isClosed_univ).union
      (isClosed_Icc.prod (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have hE_tail : Icc (0 : ℝ) L ×ˢ {v : Euc m | R_tail ≤ ‖v‖} ⊆ Eset := by
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    have htri : ‖v‖ ≤ ‖u₀‖ + dist v u₀ := by simpa only [dist_eq_norm] using norm_le_insert' v u₀
    exact Or.inr ⟨hs, by change r_lat ≤ dist v u₀; linarith [show ‖u₀‖ + r_lat ≤ ‖v‖ from hv]⟩
  let N₁ : Set (ℝ × Euc m) := Ioo (-δ₀) δ₀ ×ˢ univ
  let N₂ : Set (ℝ × Euc m) := Ioo (L - δ₀) (L + δ₀) ×ˢ univ
  let N₃ : Set (ℝ × Euc m) := Ioo (-δ₀) (L + δ₀) ×ˢ {v : Euc m | a - 4 * δ_lat < dist v u₀}
  let N_open : Set (ℝ × Euc m) := N₁ ∪ (N₂ ∪ N₃)
  have hN₁_open : IsOpen N₁ := isOpen_Ioo.prod isOpen_univ
  have hN₂₃_open : IsOpen (N₂ ∪ N₃) := (isOpen_Ioo.prod isOpen_univ).union
    (isOpen_Ioo.prod (isOpen_lt continuous_const (continuous_id.dist continuous_const)))
  have hEN : Eset ⊆ N_open := by
    rintro ⟨s, v⟩ (⟨rfl | rfl, -⟩ | ⟨hs, hv⟩)
    · exact Or.inl ⟨⟨by linarith, hδ₀⟩, mem_univ _⟩
    · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)
    · refine Or.inr (Or.inr ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩)
      change a - 4 * δ_lat < dist v u₀
      linarith [show a - 3 * δ_lat ≤ dist v u₀ from hv]
  let O_ent : Set (ℝ × Euc m) := {p | (J.symm p).1 ∈ Ioo (-δ_t) δ_t}
  have hmaps_band : MapsTo J (Ioo (-δ_t) δ_t ×ˢ univ) O_ent := fun q hq ↦ by
    change (J.symm (J q)).1 ∈ Ioo (-δ_t) δ_t
    rw [J.symm_apply_apply]; exact hq.1
  let Y_old : ℝ × Euc m → ℝ × Euc m :=
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) J Y₀_ext
  let Z_old : ℝ × Euc m → ℝ × Euc m :=
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) J Z₀_ext
  let Y_ref : ℝ × Euc m → ℝ × Euc m := fun _ ↦ (ε, 0)
  let Z_ref : ℝ × Euc m → ℝ × Euc m := fun q ↦ (ε * (g_ext q.2 + ε * q.1), 0)
  have hY_ref_eq : (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) J
      (fun _ ↦ (1, 0)) : ℝ × Euc m → ℝ × Euc m) = Y_ref := funext fun q ↦ by
    simpa [Y_ref] using mpullback_graphDiffeomorph_vertical hg_ext hε (fun _ ↦ 1) q
  have hZ_ref_eq : (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) J
      (fun p ↦ (p.1, 0)) : ℝ × Euc m → ℝ × Euc m) = Z_ref :=
    funext fun q ↦ by simpa [Z_ref] using mpullback_graphDiffeomorph_vertical hg_ext hε Prod.fst q
  have hY_old_cd : ContDiffOn ℝ ∞ Y_old (Ioo (-δ_t) δ_t ×ˢ univ) :=
    contDiffOn_mpullback_diffeomorph J hmaps_band hY₀_ext_cd
  have hZ_old_cd : ContDiffOn ℝ ∞ Z_old (Ioo (-δ_t) δ_t ×ˢ univ) :=
    contDiffOn_mpullback_diffeomorph J hmaps_band hZ₀_ext_cd
  have hY_ref_cd : ContDiff ℝ ∞ Y_ref := contDiff_const
  have hZ_ref_cd : ContDiff ℝ ∞ Z_ref :=
    (contDiff_const.mul ((hg_ext.comp contDiff_snd).add (contDiff_const.mul contDiff_fst))).prodMk
      contDiff_const
  have hBr_old : ∀ q ∈ Ioo (-δ_t) δ_t ×ˢ (univ : Set (Euc m)),
      mlieBracket 𝓘(ℝ, ℝ × Euc m) Y_old Z_old q = (ε, 0) := fun q hq ↦ by
    rw [mlieBracket_mpullback_diffeomorph J hO_ent_open hY₀_ext_cd hZ₀_ext_cd (hmaps_band hq),
      hBr_ext (J q) (hmaps_band hq), fderiv_graphDiffeomorph_symm_apply hg_ext hε]
    exact Prod.ext (by simp) (by simp)
  have hBr_ref : ∀ q : ℝ × Euc m, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y_ref Z_ref q = (ε, 0) := fun q ↦ by
    rw [← hY_ref_eq, ← hZ_ref_eq,
      mlieBracket_mpullback_diffeomorph J isOpen_univ contDiffOn_const
        (contDiffOn_fst.prodMk contDiffOn_const) (mem_univ _),
      mlieBracket_refPair (J q), fderiv_graphDiffeomorph_symm_apply hg_ext hε]
    exact Prod.ext (by simp) (by simp)
  have hband_sub : Ioo (-δ₀) (L + δ₀) ⊆ Ioo (-δ_t) δ_t := fun s hs ↦ by
    have hδ₀_eq : δ₀ = L / 3 := rfl
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h_old_eq_ref : ∀ q : ℝ × Euc m, q.1 ∈ Ioo (-δ_t) δ_t → a - 4 * δ_lat < dist q.2 u₀ →
      Y_old q = Y_ref q ∧ Z_old q = Z_ref q := fun q hq1 hq2 ↦ by
    obtain ⟨hYq, hZq⟩ := hExt_rim (J q) (hmaps_band ⟨hq1, mem_univ _⟩) hq2
    exact ⟨by rw [← hY_ref_eq]; dsimp [Y_old]
              rw [mpullback_diffeomorph_apply, mpullback_diffeomorph_apply, hYq],
      by rw [← hZ_ref_eq]; dsimp [Z_old]
         rw [mpullback_diffeomorph_apply, mpullback_diffeomorph_apply, hZq]⟩
  let Ystar : ℝ × Euc m → ℝ × Euc m := fun q ↦ if q.1 < L / 2 then Y_old q else Y_ref q
  let Zstar : ℝ × Euc m → ℝ × Euc m := fun q ↦ if q.1 < L / 2 then Z_old q else Z_ref q
  have h_on_N₁ : EqOn Ystar Y_old N₁ ∧ EqOn Zstar Z_old N₁ :=
    ⟨fun q hq ↦ by dsimp [Ystar]; split_ifs with h
                   · rfl
                   · have h1 : q.1 < L / 3 := hq.1.2; linarith,
      fun q hq ↦ by dsimp [Zstar]; split_ifs with h
                    · rfl
                    · have h1 : q.1 < L / 3 := hq.1.2; linarith⟩
  have h_on_N₂₃ : EqOn Ystar Y_ref (N₂ ∪ N₃) ∧ EqOn Zstar Z_ref (N₂ ∪ N₃) :=
    ⟨fun q hq ↦ hq.elim
        (fun h ↦ by dsimp [Ystar]; split_ifs with hlt
                    · have h1 : L - L / 3 < q.1 := h.1.1; linarith
                    · rfl)
        (fun h ↦ by dsimp [Ystar]; split_ifs
                    · exact (h_old_eq_ref q (hband_sub h.1) h.2).1
                    · rfl),
      fun q hq ↦ hq.elim
        (fun h ↦ by dsimp [Zstar]; split_ifs with hlt
                    · have h1 : L - L / 3 < q.1 := h.1.1; linarith
                    · rfl)
        (fun h ↦ by dsimp [Zstar]; split_ifs
                    · exact (h_old_eq_ref q (hband_sub h.1) h.2).2
                    · rfl)⟩
  have hN₁_sub : N₁ ⊆ Ioo (-δ_t) δ_t ×ˢ univ :=
    prod_mono (fun s hs ↦ hband_sub ⟨hs.1, by linarith [hs.2]⟩) Subset.rfl
  obtain ⟨Yhat, Zhat, W, hYhat_cd, hZhat_cd, hW_open, hEW, _, hAgreeW, hPosC⟩ :=
    exists_positive_normal_component hm hL hε hEC hE_closed hR_tail subset_union_left hE_tail
      (hN₁_open.union hN₂₃_open) hEN
      (contDiffOn_of_open_cover₂ hN₁_open hN₂₃_open Subset.rfl (hY_old_cd.mono hN₁_sub)
        hY_ref_cd.contDiffOn h_on_N₁.1 h_on_N₂₃.1)
      (contDiffOn_of_open_cover₂ hN₁_open hN₂₃_open Subset.rfl (hZ_old_cd.mono hN₁_sub)
        hZ_ref_cd.contDiffOn h_on_N₁.2 h_on_N₂₃.2)
      (fun q hq ↦ mlieBracket_of_open_cover₂ hN₁_open hN₂₃_open
        (fun x hx ↦ hBr_old x (hN₁_sub hx)) (fun x _ ↦ hBr_ref x)
        h_on_N₁.1 h_on_N₁.2 h_on_N₂₃.1 h_on_N₂₃.2 hq.1)
  obtain ⟨δ_w, hδ_w, hthick_w⟩ :=
    ((isCompact_singleton.union isCompact_singleton).prod
      (isCompact_closedBall u₀ r_lat)).exists_thickening_subset_open hW_open
      ((prod_mono Subset.rfl (subset_univ _)).trans (subset_union_left.trans hEW))
  let δ_end : ℝ := min δ_w (δ₀ / 2)
  have hδ_end : 0 < δ_end := lt_min hδ_w (by positivity)
  have hδ_end_lt : δ_end < δ₀ := (min_le_right _ _).trans_lt (by linarith)
  have h2δ_L : 2 * δ_end < L := by dsimp [δ₀] at hδ_end_lt; linarith
  have hbot_W : Ioo 0 δ_end ×ˢ (univ : Set (Euc m)) ⊆ W := by
    rintro ⟨s, v⟩ ⟨hs, -⟩
    by_cases hv : dist v u₀ ≤ r_lat
    · refine hthick_w (mem_thickening_iff.2 ⟨(0, v), ⟨Or.inl rfl, hv⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact max_lt (hs.2.trans_le (min_le_left _ _)) hδ_w
    · exact hEW (Or.inr ⟨⟨hs.1.le, by linarith [hs.2]⟩, (not_le.1 hv).le⟩)
  have htop_W : Ioo (L - δ_end) L ×ˢ (univ : Set (Euc m)) ⊆ W := by
    rintro ⟨s, v⟩ ⟨hs, -⟩
    by_cases hv : dist v u₀ ≤ r_lat
    · refine hthick_w (mem_thickening_iff.2 ⟨(L, v), ⟨Or.inr rfl, hv⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hs.2)]
      exact max_lt ((sub_lt_iff_lt_add'.2 (by linarith [hs.1])).trans_le (min_le_left _ _)) hδ_w
    · exact hEW (Or.inr ⟨⟨by linarith [hs.1], hs.2.le⟩, (not_le.1 hv).le⟩)
  have hov_bot : ∀ s ∈ Ioo 0 δ_end, ∀ v : Euc m,
      Y_old (s, v) = Yhat (s, v) ∧ Z_old (s, v) = Zhat (s, v) := fun s hs v ↦ by
    obtain ⟨hY, hZ⟩ := hAgreeW (s, v) (hbot_W ⟨hs, mem_univ _⟩)
    have hN₁_sv : (s, v) ∈ N₁ := ⟨⟨by linarith [hs.1], hs.2.trans hδ_end_lt⟩, mem_univ _⟩
    exact ⟨(h_on_N₁.1 hN₁_sv).symm.trans hY.symm, (h_on_N₁.2 hN₁_sv).symm.trans hZ.symm⟩
  have hov_top : ∀ s ∈ Ioo (L - δ_end) L, ∀ v : Euc m,
      Yhat (s, v) = Y_ref (s, v) ∧ Zhat (s, v) = Z_ref (s, v) := fun s hs v ↦ by
    obtain ⟨hY, hZ⟩ := hAgreeW (s, v) (htop_W ⟨hs, mem_univ _⟩)
    have hN₂_sv : (s, v) ∈ N₂ ∪ N₃ := Or.inl ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩
    exact ⟨hY.trans (h_on_N₂₃.1 hN₂_sv), hZ.trans (h_on_N₂₃.2 hN₂_sv)⟩
  have hsub_bot : Ioo (-δ₀) δ_end ⊆ Ioo (-δ_t) δ_t :=
    fun s hs ↦ hband_sub ⟨hs.1, by linarith [hs.2]⟩
  let Yhat_ext := threeBandGlue δ_end L Y_old Yhat Y_ref
  let Zhat_ext := threeBandGlue δ_end L Z_old Zhat Z_ref
  have hYhat_ext_cd : ContDiffOn ℝ ∞ Yhat_ext (Ioi (-δ₀) ×ˢ univ) :=
    contDiffOn_threeBandGlue hδ_end h2δ_L (hY_old_cd.mono (prod_mono hsub_bot Subset.rfl))
      hYhat_cd hY_ref_cd (fun s hs v ↦ (hov_bot s hs v).1) (fun s hs v ↦ (hov_top s hs v).1)
  have hZhat_ext_cd : ContDiffOn ℝ ∞ Zhat_ext (Ioi (-δ₀) ×ˢ univ) :=
    contDiffOn_threeBandGlue hδ_end h2δ_L (hZ_old_cd.mono (prod_mono hsub_bot Subset.rfl))
      hZhat_cd hZ_ref_cd (fun s hs v ↦ (hov_bot s hs v).2) (fun s hs v ↦ (hov_top s hs v).2)
  have h_ext_bot : ∀ q : ℝ × Euc m, q.1 < δ_end → Yhat_ext q = Y_old q ∧ Zhat_ext q = Z_old q :=
    fun q hq ↦ ⟨threeBandGlue_eq_bot h2δ_L (fun s hs v ↦ (hov_bot s hs v).1) hq,
      threeBandGlue_eq_bot h2δ_L (fun s hs v ↦ (hov_bot s hs v).2) hq⟩
  have h_ext_mid : ∀ q : ℝ × Euc m, q.1 ∈ Ioo 0 L → Yhat_ext q = Yhat q ∧ Zhat_ext q = Zhat q :=
    fun q hq ↦ ⟨threeBandGlue_eq_mid hδ_end (fun s hs v ↦ (hov_bot s hs v).1)
        (fun s hs v ↦ (hov_top s hs v).1) hq,
      threeBandGlue_eq_mid hδ_end (fun s hs v ↦ (hov_bot s hs v).2)
        (fun s hs v ↦ (hov_top s hs v).2) hq⟩
  have h_ext_top : ∀ q : ℝ × Euc m, L - δ_end < q.1 →
      Yhat_ext q = Y_ref q ∧ Zhat_ext q = Z_ref q :=
    fun q hq ↦ ⟨threeBandGlue_eq_top hδ_end h2δ_L (fun s hs v ↦ (hov_top s hs v).1) hq,
      threeBandGlue_eq_top hδ_end h2δ_L (fun s hs v ↦ (hov_top s hs v).2) hq⟩
  have h_ext_lat : ∀ q : ℝ × Euc m, -δ₀ < q.1 → r_lat < dist q.2 u₀ →
      Yhat_ext q = Y_ref q ∧ Zhat_ext q = Z_ref q := by
    intro ⟨s, v⟩ hs₀ hv
    have hv4 : a - 4 * δ_lat < dist v u₀ := by dsimp [r_lat] at hv; linarith
    by_cases hs_top : L - δ_end < s
    · exact h_ext_top (s, v) hs_top
    · by_cases hs_bot : s < δ_end
      · obtain ⟨hY, hZ⟩ := h_ext_bot (s, v) hs_bot
        obtain ⟨hYr, hZr⟩ := h_old_eq_ref (s, v) (hsub_bot ⟨hs₀, hs_bot⟩) hv4
        exact ⟨hY.trans hYr, hZ.trans hZr⟩
      · have hs_mid : s ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
        obtain ⟨hY, hZ⟩ := h_ext_mid (s, v) hs_mid
        obtain ⟨hYw, hZw⟩ := hAgreeW (s, v) (hEW (Or.inr ⟨⟨hs_mid.1.le, hs_mid.2.le⟩, hv.le⟩))
        have hN₃_mem : (s, v) ∈ N₂ ∪ N₃ := Or.inr ⟨⟨hs₀, by linarith [hs_mid.2]⟩, hv4⟩
        exact ⟨hY.trans (hYw.trans (h_on_N₂₃.1 hN₃_mem)),
          hZ.trans (hZw.trans (h_on_N₂₃.2 hN₃_mem))⟩
  let W_br : ℝ × Euc m → ℝ × Euc m :=
    fun q ↦ ε • (fderiv ℝ Zhat q (Yhat q) - fderiv ℝ Yhat q (Zhat q))
  have hW_br_eq : ∀ q : ℝ × Euc m,
      W_br q = ε • (mlieBracket 𝓘(ℝ, ℝ × Euc m) Yhat Zhat q : ℝ × Euc m) := fun q ↦
    congrArg (ε • ·)
      (congrFun (VectorField.mlieBracket_eq_lieBracket (V := Yhat) (W := Zhat)) q).symm
  have hW_br_cd : ContDiff ℝ ∞ W_br :=
    (contDiff_const (c := ε)).smul (((hZhat_cd.fderiv_right (m := ∞) (by simp)).clm_apply
      hYhat_cd).sub ((hYhat_cd.fderiv_right (m := ∞) (by simp)).clm_apply hZhat_cd))
  have hW_br_bot : ∀ s ∈ Ioo 0 δ_end, ∀ v : Euc m, W_br (s, v) = (1, 0) := fun s hs v ↦ by
    have hmem : Ioo 0 δ_end ×ˢ (univ : Set (Euc m)) ∈ 𝓝 (s, v) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩
    have hbr := (mlieBracket_eq_of_eventuallyEq
      (eventually_of_mem hmem fun ⟨t, u⟩ hq ↦ (hov_bot t hq.1 u).1.symm)
      (eventually_of_mem hmem fun ⟨t, u⟩ hq ↦ (hov_bot t hq.1 u).2.symm)).trans
      (hBr_old (s, v) ⟨hsub_bot ⟨by linarith [hs.1], hs.2⟩, mem_univ _⟩)
    exact (hW_br_eq (s, v)).trans
      ((congrArg (fun x : ℝ × Euc m ↦ ε • x) hbr).trans (eps_smul_eps_zero hε))
  have hW_br_top : ∀ s ∈ Ioo (L - δ_end) L, ∀ v : Euc m, W_br (s, v) = (1, 0) := fun s hs v ↦ by
    have hmem : Ioo (L - δ_end) L ×ˢ (univ : Set (Euc m)) ∈ 𝓝 (s, v) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩
    have hbr := (mlieBracket_eq_of_eventuallyEq
      (eventually_of_mem hmem fun ⟨t, u⟩ hq ↦ (hov_top t hq.1 u).1)
      (eventually_of_mem hmem fun ⟨t, u⟩ hq ↦ (hov_top t hq.1 u).2)).trans (hBr_ref (s, v))
    exact (hW_br_eq (s, v)).trans
      ((congrArg (fun x : ℝ × Euc m ↦ ε • x) hbr).trans (eps_smul_eps_zero hε))
  let V := threeBandGlue δ_end L (fun _ ↦ (1, 0)) W_br (fun _ ↦ (1, 0))
  have hV_bot : ∀ q : ℝ × Euc m, q.1 < δ_end → V q = (1, 0) :=
    fun q hq ↦ threeBandGlue_eq_bot h2δ_L (fun s hs v ↦ (hW_br_bot s hs v).symm) hq
  have hV_mid : ∀ q : ℝ × Euc m, q.1 ∈ Ioo 0 L → V q = W_br q :=
    fun q hq ↦ threeBandGlue_eq_mid hδ_end (fun s hs v ↦ (hW_br_bot s hs v).symm) hW_br_top hq
  have hV_top : ∀ q : ℝ × Euc m, L - δ_end < q.1 → V q = (1, 0) :=
    fun q hq ↦ threeBandGlue_eq_top hδ_end h2δ_L hW_br_top hq
  have hV_cd : ContDiff ℝ ∞ V := contDiffOn_univ.1 <|
    contDiffOn_of_open_cover₂ (U₁ := Iio δ_end ×ˢ univ) (U₂ := Ioi (-L) ×ˢ univ)
      (isOpen_Iio.prod isOpen_univ) (isOpen_Ioi.prod isOpen_univ)
      (fun q _ ↦ by
        by_cases hlt : q.1 < δ_end
        · exact Or.inl ⟨hlt, mem_univ _⟩
        · exact Or.inr ⟨by change -L < q.1; linarith [not_lt.1 hlt], mem_univ _⟩)
      contDiffOn_const
      (contDiffOn_threeBandGlue (s₀ := -L) hδ_end h2δ_L contDiffOn_const hW_br_cd contDiff_const
        (fun s hs v ↦ (hW_br_bot s hs v).symm) hW_br_top)
      (fun q hq ↦ hV_bot q hq.1) (fun _ _ ↦ rfl)
  have hV_lat : ∀ q : ℝ × Euc m, r_lat < dist q.2 u₀ → V q = (1, 0) := by
    intro ⟨s, v⟩ hv
    by_cases hs_bot : s < δ_end
    · exact hV_bot (s, v) hs_bot
    · by_cases hs_top : L - δ_end < s
      · exact hV_top (s, v) hs_top
      · have hs_mid : s ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
        have hmem_lat : Ioo 0 L ×ˢ {u : Euc m | r_lat < dist u u₀} ∈ 𝓝 (s, v) :=
          (isOpen_Ioo.prod (isOpen_lt continuous_const
            (continuous_id.dist continuous_const))).mem_nhds ⟨hs_mid, hv⟩
        have hYZ_lat : ∀ t ∈ Ioo 0 L, ∀ u : Euc m, r_lat < dist u u₀ →
            Yhat (t, u) = Y_ref (t, u) ∧ Zhat (t, u) = Z_ref (t, u) := fun t ht u hu ↦ by
          obtain ⟨hYw, hZw⟩ := hAgreeW (t, u) (hEW (Or.inr ⟨⟨ht.1.le, ht.2.le⟩, hu.le⟩))
          have hN₃_tu : (t, u) ∈ N₂ ∪ N₃ := Or.inr ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
            by change a - 4 * δ_lat < dist u u₀; dsimp [r_lat] at hu; linarith⟩
          exact ⟨hYw.trans (h_on_N₂₃.1 hN₃_tu), hZw.trans (h_on_N₂₃.2 hN₃_tu)⟩
        have hbr := (mlieBracket_eq_of_eventuallyEq
          (eventually_of_mem hmem_lat fun ⟨t, u⟩ htu ↦ (hYZ_lat t htu.1 u htu.2).1)
          (eventually_of_mem hmem_lat fun ⟨t, u⟩ htu ↦ (hYZ_lat t htu.1 u htu.2).2)).trans
          (hBr_ref (s, v))
        exact (hV_mid (s, v) hs_mid).trans ((hW_br_eq (s, v)).trans
          ((congrArg (fun x : ℝ × Euc m ↦ ε • x) hbr).trans (eps_smul_eps_zero hε)))
  have hV_br : ∀ q ∈ Ioi (-δ₀) ×ˢ (univ : Set (Euc m)),
      V q = ε • (mlieBracket 𝓘(ℝ, ℝ × Euc m) Yhat_ext Zhat_ext q : ℝ × Euc m) := by
    rintro ⟨s, v⟩ ⟨hs₀, -⟩
    by_cases hs_bot : s < δ_end
    · have hmem : Ioo (-δ₀) δ_end ×ˢ (univ : Set (Euc m)) ∈ 𝓝 (s, v) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hs₀, hs_bot⟩, mem_univ _⟩
      have hbr := (mlieBracket_eq_of_eventuallyEq
        (eventually_of_mem hmem fun q hq ↦ (h_ext_bot q hq.1.2).1)
        (eventually_of_mem hmem fun q hq ↦ (h_ext_bot q hq.1.2).2)).trans
        (hBr_old (s, v) ⟨hsub_bot ⟨hs₀, hs_bot⟩, mem_univ _⟩)
      exact (hV_bot (s, v) hs_bot).trans
        (((congrArg (fun x : ℝ × Euc m ↦ ε • x) hbr).trans (eps_smul_eps_zero hε)).symm)
    · by_cases hs_top : L - δ_end < s
      · have hmem : Ioi (L - δ_end) ×ˢ (univ : Set (Euc m)) ∈ 𝓝 (s, v) :=
          (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs_top, mem_univ _⟩
        have hbr := (mlieBracket_eq_of_eventuallyEq
          (eventually_of_mem hmem fun q hq ↦ (h_ext_top q hq.1).1)
          (eventually_of_mem hmem fun q hq ↦ (h_ext_top q hq.1).2)).trans (hBr_ref (s, v))
        exact (hV_top (s, v) hs_top).trans
          (((congrArg (fun x : ℝ × Euc m ↦ ε • x) hbr).trans (eps_smul_eps_zero hε)).symm)
      · have hs_mid : s ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
        have hmem : Ioo 0 L ×ˢ (univ : Set (Euc m)) ∈ 𝓝 (s, v) :=
          (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs_mid, mem_univ _⟩
        have hbr : (mlieBracket 𝓘(ℝ, ℝ × Euc m) Yhat_ext Zhat_ext (s, v) : ℝ × Euc m) =
            (mlieBracket 𝓘(ℝ, ℝ × Euc m) Yhat Zhat (s, v) : ℝ × Euc m) :=
          mlieBracket_eq_of_eventuallyEq
            (eventually_of_mem hmem fun q hq ↦ (h_ext_mid q hq.1).1)
            (eventually_of_mem hmem fun q hq ↦ (h_ext_mid q hq.1).2)
        rw [hV_mid (s, v) hs_mid, hW_br_eq, hbr]
  let K_V : Set (ℝ × Euc m) := Icc (δ_end / 2) (L - δ_end / 2) ×ˢ closedBall u₀ r_lat
  have hK_V_cpt : IsCompact K_V := isCompact_Icc.prod (isCompact_closedBall u₀ r_lat)
  have hV_off : ∀ q ∉ K_V, V q = (1, 0) := fun q hq ↦ by
    by_cases hs1 : q.1 < δ_end / 2
    · exact hV_bot q (by linarith)
    · by_cases hs2 : L - δ_end / 2 < q.1
      · exact hV_top q (by linarith)
      · exact hV_lat q (by by_contra! hle; exact hq ⟨⟨not_lt.1 hs1, not_lt.1 hs2⟩, hle⟩)
  have hV_pos : ∀ q : ℝ × Euc m, 1 / 2 ≤ (V q).1 := fun q ↦ by
    by_cases hs1 : q.1 < δ_end
    · rw [hV_bot q hs1]; norm_num
    · by_cases hs2 : L - δ_end < q.1
      · rw [hV_top q hs2]; norm_num
      · have hs_mid : q.1 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
        have hf : (W_br q).1 = ε * (mlieBracket 𝓘(ℝ, ℝ × Euc m) Yhat Zhat q).1 := by
          rw [hW_br_eq]; rfl
        rw [hV_mid q hs_mid, hf]
        exact hPosC q ⟨⟨hs_mid.1.le, hs_mid.2.le⟩, mem_univ _⟩
  exact ⟨Yhat_ext, Zhat_ext, V, δ_end, K_V, hδ_end, hδ_end_lt, hK_V_cpt, hYhat_ext_cd,
    hZhat_ext_cd, hV_cd, hV_br, hV_off, hV_pos, hV_bot,
    fun q hq ↦ ⟨hV_top q hq, (h_ext_top q hq).1, (h_ext_top q hq).2⟩,
    fun q _ hq2 ↦ h_ext_bot q hq2,
    fun q hq ↦ ⟨hV_lat q hq, fun hs₀ ↦ h_ext_lat q hs₀ hq⟩⟩

/-! ### Stage-one physical pair, stage-two scalar correction, and graph connector -/

private theorem exists_stageOne_pair {m : ℕ}
    {u₀ : Euc m} {L δ₀ δ_end r_lat : ℝ} (hδ₀ : 0 < δ₀)
    {g_ext : Euc m → ℝ} (hg_ext : ContDiff ℝ ∞ g_ext)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {Y₀_ext Z₀_ext Yhat_ext Zhat_ext V : ℝ × Euc m → ℝ × Euc m}
    (hYhat_ext_cd : ContDiffOn ℝ ∞ Yhat_ext (Ioi (-δ₀) ×ˢ univ))
    (hZhat_ext_cd : ContDiffOn ℝ ∞ Zhat_ext (Ioi (-δ₀) ×ˢ univ))
    (hV_br : ∀ q ∈ Ioi (-δ₀) ×ˢ (univ : Set (Euc m)),
      V q = ε • (mlieBracket 𝓘(ℝ, ℝ × Euc m) Yhat_ext Zhat_ext q : ℝ × Euc m))
    (h_aux_top : ∀ q : ℝ × Euc m, L - δ_end < q.1 →
      V q = (1, 0) ∧ Yhat_ext q = (ε, 0) ∧ Zhat_ext q = (ε * (g_ext q.2 + ε * q.1), 0))
    (h_aux_bot : ∀ q : ℝ × Euc m, -δ₀ < q.1 → q.1 < δ_end →
      Yhat_ext q = VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m)
        (graphDiffeomorph hg_ext hε) Y₀_ext q ∧
      Zhat_ext q = VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m)
        (graphDiffeomorph hg_ext hε) Z₀_ext q)
    (h_aux_lat : ∀ q : ℝ × Euc m, r_lat < dist q.2 u₀ →
      V q = (1, 0) ∧
      (-δ₀ < q.1 → Yhat_ext q = (ε, 0) ∧ Zhat_ext q = (ε * (g_ext q.2 + ε * q.1), 0)))
    {Θ : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m)} {T : Euc m → ℝ} {H₀ : Euc m → Euc m}
    (hΘ_fderiv : ∀ r : ℝ, ∀ u : Euc m, fderiv ℝ Θ (r, u) (1, 0) = V (Θ (r, u)))
    (hΘ_gt_neg : ∀ δ' > 0, ∀ r : ℝ, ∀ u : Euc m, -δ' < r → -δ' < (Θ (r, u)).1)
    (hΘ_bot : ∀ r : ℝ, ∀ u : Euc m, r < δ_end → Θ (r, u) = (r, u))
    (hΘ_lat : ∀ r : ℝ, ∀ u : Euc m, r_lat < dist u u₀ → Θ (r, u) = (r, u))
    (hΘ_top : ∀ r : ℝ, ∀ u : Euc m, T u - δ_end < r → Θ (r, u) = (L + r - T u, H₀ u)) :
    let J := graphDiffeomorph hg_ext hε
    let O₁ := {p : ℝ × Euc m | -δ₀ < (J.symm p).1}
    let c := graphExitDefect ε L g_ext T H₀
    ∃ Y₁ Z₁ : ℝ × Euc m → ℝ × Euc m,
      ContDiffOn ℝ ∞ Y₁ O₁ ∧ ContDiffOn ℝ ∞ Z₁ O₁ ∧
      (∀ p ∈ O₁, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₁ Z₁ p = (1, 0)) ∧
      (∀ p : ℝ × Euc m, (J.symm p).1 ∈ Ioo (-δ₀) δ_end → Y₁ p = Y₀_ext p ∧ Z₁ p = Z₀_ext p) ∧
      (∀ p ∈ O₁, r_lat < dist p.2 u₀ → Y₁ p = (1, 0) ∧ Z₁ p = (p.1, 0)) ∧
      (∀ p : ℝ × Euc m, T p.2 - δ_end < (J.symm p).1 →
        Y₁ p = (1, 0) ∧ Z₁ p = (p.1 + c p.2, 0)) := by
  intro J O₁ c
  have hεsq := eps_mul_self hε
  let Ψ : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m) := J.symm.trans Θ
  have hΨ_apply : ∀ p : ℝ × Euc m, Ψ p = Θ (J.symm p) := fun _ ↦ rfl
  have hΨ_symm_apply : ∀ q : ℝ × Euc m, Ψ.symm q = J (Θ.symm q) := fun _ ↦ rfl
  have hJ_symm_eta : ∀ p : ℝ × Euc m, ((J.symm p).1, p.2) = J.symm p := fun _ ↦ rfl
  have hΨ_maps : MapsTo Ψ O₁ (Ioi (-δ₀) ×ˢ univ) := fun p hp ↦ by
    rw [hΨ_apply, ← hJ_symm_eta p]
    exact ⟨hΘ_gt_neg δ₀ hδ₀ (J.symm p).1 p.2 hp, mem_univ _⟩
  let Y₁ : ℝ × Euc m → ℝ × Euc m :=
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Ψ Yhat_ext
  let Z₁ : ℝ × Euc m → ℝ × Euc m :=
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Ψ Zhat_ext
  have hΨ_vel : ∀ p : ℝ × Euc m, fderiv ℝ Ψ.symm (Ψ p) (V (Ψ p)) = (ε, 0) := by
    intro p
    let q₀ := J.symm p
    have hq₀ : (q₀.1, q₀.2) = q₀ := rfl
    have hV_eq : V (Ψ p) = fderiv ℝ Θ q₀ (1, 0) := by rw [hΨ_apply, ← hq₀, hΘ_fderiv]
    have hcomp : fderiv ℝ Ψ.symm (Θ q₀) =
        (fderiv ℝ J (Θ.symm (Θ q₀))).comp (fderiv ℝ Θ.symm (Θ q₀)) :=
      fderiv_comp (Θ q₀) (J.contDiff.differentiable (by simp) _)
        (Θ.symm.contDiff.differentiable (by simp) _)
    rw [hV_eq, hΨ_apply, hcomp, ContinuousLinearMap.comp_apply,
      fderiv_diffeomorph_symm_apply_fderiv Θ q₀ (1, 0), Θ.symm_apply_apply,
      fderiv_graphDiffeomorph_apply hg_ext hε]
    simp
  have hBr₁ : ∀ p ∈ O₁, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₁ Z₁ p = (1, 0) := by
    intro p hp
    let w : ℝ × Euc m := mlieBracket 𝓘(ℝ, ℝ × Euc m) Yhat_ext Zhat_ext (Ψ p)
    have hbrV : V (Ψ p) = ε • w := hV_br (Ψ p) (hΨ_maps hp)
    have hw_eq : w = ε • V (Ψ p) := by rw [hbrV, smul_smul, hεsq, one_smul]
    rw [mlieBracket_mpullback_diffeomorph Ψ (isOpen_Ioi.prod isOpen_univ)
        hYhat_ext_cd hZhat_ext_cd (hΨ_maps hp)]
    change fderiv ℝ Ψ.symm (Ψ p) w = (1, 0)
    rw [hw_eq, map_smul, hΨ_vel p, eps_smul_eps_zero hε]
  have hΨ_fderiv_of_id : ∀ {q : ℝ × Euc m} {U_q : Set (ℝ × Euc m)},
      IsOpen U_q → q ∈ U_q → (∀ x ∈ U_q, Θ x = x) → fderiv ℝ Ψ.symm q = fderiv ℝ J q := by
    intro q U_q hUq hq hΘ_id
    have hev : (Ψ.symm : ℝ × Euc m → ℝ × Euc m) =ᶠ[𝓝 q] J :=
      eventually_of_mem (hUq.mem_nhds hq) fun x hx ↦ by
        rw [hΨ_symm_apply, show Θ.symm x = x from
          (congrArg Θ.symm (hΘ_id x hx)).symm.trans (Θ.symm_apply_apply x)]
    exact hev.fderiv_eq
  have hY₁_bot : ∀ p : ℝ × Euc m, (J.symm p).1 ∈ Ioo (-δ₀) δ_end →
      Y₁ p = Y₀_ext p ∧ Z₁ p = Z₀_ext p := by
    intro p hp
    have hΨp : Ψ p = J.symm p := by rw [hΨ_apply, ← hJ_symm_eta p]; exact hΘ_bot _ _ hp.2
    have hfd := hΨ_fderiv_of_id (isOpen_Iio.prod isOpen_univ) ⟨hp.2, mem_univ _⟩
      fun ⟨r, u⟩ hru ↦ hΘ_bot r u hru.1
    obtain ⟨hYh, hZh⟩ := h_aux_bot (J.symm p) hp.1 hp.2
    have hmpY := J.mfderiv_apply_mpullback (by simp) Y₀_ext (J.symm p)
    have hmpZ := J.mfderiv_apply_mpullback (by simp) Z₀_ext (J.symm p)
    rw [mfderiv_eq_fderiv, J.apply_symm_apply] at hmpY hmpZ
    exact ⟨by dsimp [Y₁]; rw [mpullback_diffeomorph_apply, hΨp, hfd, hYh]; exact hmpY,
      by dsimp [Z₁]; rw [mpullback_diffeomorph_apply, hΨp, hfd, hZh]; exact hmpZ⟩
  have hY₁_lat : ∀ p ∈ O₁, r_lat < dist p.2 u₀ → Y₁ p = (1, 0) ∧ Z₁ p = (p.1, 0) := by
    intro p hp hv
    have hΨp : Ψ p = J.symm p := by rw [hΨ_apply, ← hJ_symm_eta p]; exact hΘ_lat _ _ hv
    have hvJ : J.symm p ∈ {x : ℝ × Euc m | r_lat < dist x.2 u₀} := hv
    have hfd := hΨ_fderiv_of_id
      (isOpen_lt continuous_const (continuous_snd.dist continuous_const)) hvJ
      fun ⟨r, u⟩ hru ↦ hΘ_lat r u hru
    obtain ⟨hYh, hZh⟩ := (h_aux_lat (J.symm p) hv).2 hp
    have hp1 : g_ext p.2 + ε * (J.symm p).1 = p.1 := congrArg Prod.fst (J.apply_symm_apply p)
    refine ⟨?_, ?_⟩
    · dsimp [Y₁]
      rw [mpullback_diffeomorph_apply, hΨp, hfd, hYh, fderiv_graphDiffeomorph_apply hg_ext hε]
      ext <;> simp [hεsq]
    · dsimp [Z₁]
      rw [mpullback_diffeomorph_apply, hΨp, hfd, hZh, fderiv_graphDiffeomorph_apply hg_ext hε]
      change (fderiv ℝ g_ext (J.symm p).2 0 + ε * (ε * (g_ext (J.symm p).2 + ε * (J.symm p).1)),
        (0 : Euc m)) = (p.1, 0)
      have h2 : (J.symm p).2 = p.2 := rfl
      rw [map_zero, zero_add, h2, hp1, ← mul_assoc, hεsq, one_mul]
  have hY₁_top : ∀ p : ℝ × Euc m, T p.2 - δ_end < (J.symm p).1 →
      Y₁ p = (1, 0) ∧ Z₁ p = (p.1 + c p.2, 0) := by
    intro p hr
    let r := (J.symm p).1
    have hΨp : Ψ p = (L + r - T p.2, H₀ p.2) := by
      rw [hΨ_apply, ← hJ_symm_eta p]; exact hΘ_top r p.2 hr
    obtain ⟨hVq, hYhq, hZhq⟩ := h_aux_top (Ψ p) (by rw [hΨp]; dsimp; linarith)
    have hvel := hΨ_vel p
    rw [hVq] at hvel
    have hp1 : p.1 = g_ext p.2 + ε * r := (congrArg Prod.fst (J.apply_symm_apply p)).symm
    refine ⟨?_, ?_⟩
    · dsimp [Y₁]
      rw [mpullback_diffeomorph_apply, hYhq,
        show ((ε : ℝ), (0 : Euc m)) = ε • ((1 : ℝ), (0 : Euc m)) by ext <;> simp,
        map_smul, hvel, eps_smul_eps_zero hε]
    · dsimp [Z₁]
      let α := ε * (g_ext (Ψ p).2 + ε * (Ψ p).1)
      rw [mpullback_diffeomorph_apply, hZhq,
        show (α, (0 : Euc m)) = α • ((1 : ℝ), (0 : Euc m)) by ext <;> simp [α],
        map_smul, hvel]
      ext
      · dsimp [α, c]; rw [hΨp, hp1, graphExitDefect_apply]; dsimp
        calc ε * (g_ext (H₀ p.2) + ε * (L + r - T p.2)) * ε
            = (ε * ε) * (g_ext (H₀ p.2) + ε * (L + r - T p.2)) := by ring
          _ = g_ext p.2 + ε * r + (g_ext (H₀ p.2) - g_ext p.2 + ε * (L - T p.2)) := by
              rw [hεsq]; ring
      · simp
  exact ⟨Y₁, Z₁, contDiffOn_mpullback_diffeomorph Ψ hΨ_maps hYhat_ext_cd,
    contDiffOn_mpullback_diffeomorph Ψ hΨ_maps hZhat_ext_cd, hBr₁, hY₁_bot, hY₁_lat, hY₁_top⟩

private theorem exists_stageTwo_pair {m : ℕ} (hm : 1 ≤ m)
    {u₀ : Euc m} {a δ_lat ℓ : ℝ} (hδ_lat : 0 < δ_lat) (hℓ : 0 < ℓ)
    {b c : Euc m → ℝ} (hb_cd : ContDiff ℝ ∞ b) (hc_cd : ContDiff ℝ ∞ c)
    (hc_lat : ∀ u : Euc m, a - 3 * δ_lat < dist u u₀ → c u = 0)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let K := graphDiffeomorph hb_cd hε
    ∃ (Y₂ Z₂ : ℝ × Euc m → ℝ × Euc m) (δ_sc : ℝ),
      0 < δ_sc ∧ ContDiff ℝ ∞ Y₂ ∧ ContDiff ℝ ∞ Z₂ ∧
      (∀ p : ℝ × Euc m, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₂ Z₂ p = (1, 0)) ∧
      (∀ p : ℝ × Euc m, (K.symm p).1 < δ_sc → Y₂ p = (1, 0) ∧ Z₂ p = (p.1 + c p.2, 0)) ∧
      (∀ p : ℝ × Euc m, ℓ - δ_sc < (K.symm p).1 → Y₂ p = (1, 0) ∧ Z₂ p = (p.1, 0)) ∧
      (∀ p : ℝ × Euc m, a - 2 * δ_lat ≤ dist p.2 u₀ → Y₂ p = (1, 0) ∧ Z₂ p = (p.1, 0)) := by
  classical
  intro K
  have hεsq := eps_mul_self hε
  let r_lat := a - 3 * δ_lat
  let U_sc : Set (Euc m) := ball u₀ (a - 2 * δ_lat)
  have hK₀U : closedBall u₀ r_lat ⊆ U_sc := closedBall_subset_ball (by dsimp [r_lat]; linarith)
  let c_in : Euc m → ℝ := fun u ↦ ε * (b u + c u)
  let c_out : Euc m → ℝ := fun u ↦ ε * b u
  have hc_in_cd : ContDiff ℝ ∞ c_in := contDiff_const.mul (hb_cd.add hc_cd)
  have hc_out_cd : ContDiff ℝ ∞ c_out := contDiff_const.mul hb_cd
  have hAgree_sc : ∀ u ∈ U_sc \ closedBall u₀ r_lat, c_out u = c_in u := fun u hu ↦ by
    simp [c_in, c_out, hc_lat u (not_le.1 (mt mem_closedBall.2 hu.2))]
  obtain ⟨A, B, K_trans, δ_sc, hK_tr_cpt, hK_tr_sub, hδ_sc, hA_cd, hB_cd,
      hBr_AB, hent_AB, hexit_AB, hoff_AB⟩ :=
    exists_scalarConnector hm isOpen_ball hc_in_cd.contDiffOn hc_out_cd.contDiffOn
      (isCompact_closedBall u₀ r_lat) hK₀U hAgree_sc hℓ
  let A_ext : ℝ × Euc m → ℝ × Euc m := fun q ↦ if q.2 ∈ U_sc then A q else (1, 0)
  let B_ext : ℝ × Euc m → ℝ × Euc m := fun q ↦ if q.2 ∈ U_sc then B q else scalarRefPair c_out q
  have hcov_sc : (univ : Set (ℝ × Euc m)) ⊆ (univ ×ˢ U_sc) ∪ (univ ×ˢ K_transᶜ) := fun q _ ↦ by
    by_cases hq : q.2 ∈ U_sc
    · exact Or.inl ⟨mem_univ _, hq⟩
    · exact Or.inr ⟨mem_univ _, fun h ↦ hq (hK_tr_sub h)⟩
  have hAB_off : ∀ q ∈ (univ : Set ℝ) ×ˢ K_transᶜ,
      A_ext q = (1, 0) ∧ B_ext q = scalarRefPair c_out q := fun ⟨ρ, u⟩ ⟨_, hu⟩ ↦ by
    dsimp [A_ext, B_ext]
    split_ifs with huU
    · obtain ⟨hA0, hB0, hcout⟩ := hoff_AB ρ u ⟨huU, hu⟩
      rw [hA0, hB0, scalarRefPair_apply, hcout]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hA_ext_cd : ContDiff ℝ ∞ A_ext := contDiffOn_univ.1 <|
    contDiffOn_of_open_cover₂ (isOpen_univ.prod isOpen_ball)
      (isOpen_univ.prod hK_tr_cpt.isClosed.isOpen_compl) hcov_sc hA_cd contDiffOn_const
      (fun q hq ↦ by simp [A_ext, hq.2]) (fun q hq ↦ (hAB_off q hq).1)
  have hB_ext_cd : ContDiff ℝ ∞ B_ext := contDiffOn_univ.1 <|
    contDiffOn_of_open_cover₂ (isOpen_univ.prod isOpen_ball)
      (isOpen_univ.prod hK_tr_cpt.isClosed.isOpen_compl) hcov_sc hB_cd
      ((contDiff_fst.add (hc_out_cd.comp contDiff_snd)).prodMk contDiff_const).contDiffOn
      (fun q hq ↦ by simp [B_ext, hq.2])
      (fun q hq ↦ (hAB_off q hq).2.trans (scalarRefPair_apply c_out q))
  have hBr_AB_ext : ∀ q : ℝ × Euc m, mlieBracket 𝓘(ℝ, ℝ × Euc m) A_ext B_ext q = (1, 0) :=
    fun q ↦ mlieBracket_of_open_cover₂ (U₁ := univ ×ˢ U_sc) (U₂ := univ ×ˢ K_transᶜ)
      (isOpen_univ.prod isOpen_ball)
      (isOpen_univ.prod hK_tr_cpt.isClosed.isOpen_compl) hBr_AB
      (fun _ _ ↦ mlieBracket_scalarRefPair isOpen_univ hc_out_cd.contDiffOn
        ⟨mem_univ _, mem_univ _⟩)
      (fun x hx ↦ by simp [A_ext, hx.2]) (fun x hx ↦ by simp [B_ext, hx.2])
      (fun x hx ↦ (hAB_off x hx).1) (fun x hx ↦ (hAB_off x hx).2) (hcov_sc (mem_univ q))
  have hεA_cd : ContDiff ℝ ∞ (fun q ↦ ε • A_ext q) := (contDiff_const (c := ε)).smul hA_ext_cd
  let Y₂ : ℝ × Euc m → ℝ × Euc m :=
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) K.symm (fun q ↦ ε • A_ext q)
  let Z₂ : ℝ × Euc m → ℝ × Euc m :=
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) K.symm B_ext
  have hBr₂ : ∀ p : ℝ × Euc m, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y₂ Z₂ p = (1, 0) := by
    intro p
    let q := K.symm p
    have hA_md := (_root_.TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
      (𝕜 := ℝ) (E := ℝ × Euc m) (V := A_ext) (x := q)).2 (hA_ext_cd.differentiable (by simp) q)
    have hsmul : (mlieBracket 𝓘(ℝ, ℝ × Euc m) (fun x ↦ ε • A_ext x) B_ext q : ℝ × Euc m) =
        (ε, 0) := by
      have h := VectorField.mlieBracket_const_smul_left (c := ε) (W := B_ext) hA_md
      exact h.trans ((congrArg (fun x : ℝ × Euc m ↦ ε • x) (hBr_AB_ext q)).trans
        (Prod.ext (by simp) (by simp)))
    have hpull := mlieBracket_mpullback_diffeomorph K.symm isOpen_univ
      hεA_cd.contDiffOn hB_ext_cd.contDiffOn (p := p) (mem_univ _)
    have hKss : (K.symm.symm : ℝ × Euc m → ℝ × Euc m) = K := rfl
    have hcalc : fderiv ℝ K.symm.symm q (ε, 0) = (1, 0) := by
      rw [hKss, fderiv_graphDiffeomorph_apply hb_cd hε]
      exact Prod.ext (by simp [hεsq]) (by simp)
    exact hpull.trans ((congrArg (fderiv ℝ K.symm.symm q) hsmul).trans hcalc)
  have hY₂_eval_vert : ∀ {p : ℝ × Euc m} {γ : Euc m → ℝ},
      A_ext (K.symm p) = (1, 0) → B_ext (K.symm p) = ((K.symm p).1 + ε * (b p.2 + γ p.2), 0) →
      Y₂ p = (1, 0) ∧ Z₂ p = (p.1 + γ p.2, 0) := by
    intro p γ hAp hBp
    refine ⟨by dsimp [Y₂]
               rw [mpullback_diffeomorph_symm_apply, hAp, fderiv_graphDiffeomorph_apply hb_cd hε]
               ext <;> simp [hεsq], ?_⟩
    dsimp [Z₂]
    rw [mpullback_diffeomorph_symm_apply, hBp, fderiv_graphDiffeomorph_apply hb_cd hε]
    ext
    · dsimp [K, graphDiffeomorph_symm_apply]
      calc fderiv ℝ b (K.symm p).2 0 + ε * (ε * (p.1 - b p.2) + ε * (b p.2 + γ p.2))
          = (ε * ε) * (p.1 - b p.2 + b p.2 + γ p.2) := by rw [map_zero]; ring
        _ = p.1 + γ p.2 := by rw [hεsq]; ring
    · simp
  have hK2 : ∀ p : ℝ × Euc m, (K.symm p).2 = p.2 := fun _ ↦ rfl
  have hK_eta : ∀ p : ℝ × Euc m, ((K.symm p).1, p.2) = K.symm p := fun _ ↦ rfl
  have hY₂_bot : ∀ p : ℝ × Euc m, (K.symm p).1 < δ_sc →
      Y₂ p = (1, 0) ∧ Z₂ p = (p.1 + c p.2, 0) := fun p hp ↦
    hY₂_eval_vert
      (by dsimp [A_ext]; split_ifs with hu
          · rw [← hK_eta p]; exact (hent_AB (K.symm p).1 (by linarith) p.2 hu).1
          · rfl)
      (by dsimp [B_ext]; split_ifs with hu
          · rw [← hK_eta p]; exact (hent_AB (K.symm p).1 (by linarith) p.2 hu).2
          · have hge : a - 2 * δ_lat ≤ dist p.2 u₀ := not_lt.1 (mt mem_ball.2 (hK2 p ▸ hu))
            rw [scalarRefPair_apply, hK2 p]
            simp [c_out, hc_lat p.2 (by linarith)])
  have hY₂_top : ∀ p : ℝ × Euc m, ℓ - δ_sc < (K.symm p).1 →
      Y₂ p = (1, 0) ∧ Z₂ p = (p.1, 0) := fun p hp ↦ by
    simpa using hY₂_eval_vert (p := p) (γ := fun _ ↦ 0)
      (by dsimp [A_ext]; split_ifs with hu
          · rw [← hK_eta p]; exact (hexit_AB (K.symm p).1 hp p.2 hu).1
          · rfl)
      (by dsimp [B_ext]; split_ifs with hu
          · rw [← hK_eta p]; simpa [c_out] using (hexit_AB (K.symm p).1 hp p.2 hu).2
          · rw [scalarRefPair_apply, hK2 p]; simp [c_out])
  have hY₂_lat : ∀ p : ℝ × Euc m, a - 2 * δ_lat ≤ dist p.2 u₀ →
      Y₂ p = (1, 0) ∧ Z₂ p = (p.1, 0) := fun p hp ↦ by
    have hu : (K.symm p).2 ∉ U_sc := fun h ↦ (not_lt.2 hp) (mem_ball.1 h)
    have hB : B_ext (K.symm p) = ((K.symm p).1 + ε * (b p.2 + 0), 0) := by
      dsimp [B_ext]; split_ifs
      rw [scalarRefPair_apply, hK2 p]; simp [c_out]
    simpa using hY₂_eval_vert (p := p) (γ := fun _ ↦ 0) (by simp [A_ext, hu]) hB
  exact ⟨Y₂, Z₂, δ_sc, hδ_sc,
    contDiffOn_univ.1 (contDiffOn_mpullback_diffeomorph K.symm (mapsTo_univ _ _) hεA_cd.contDiffOn),
    contDiffOn_univ.1
      (contDiffOn_mpullback_diffeomorph K.symm (mapsTo_univ _ _) hB_ext_cd.contDiffOn),
    hBr₂, hY₂_bot, hY₂_top, hY₂_lat⟩

/-- **Graph connector with every lateral side attached.** Let `P = Metric.closedBall u₀ a`
(`0 < a`) be a closed transverse disk inside an open domain `U_g ⊆ EuclideanSpace ℝ (Fin m)`
(`1 ≤ m`) with a smooth graph `Γ = {(t, u) : u ∈ P, t = g(u)}`. Suppose `(Y₀, Z₀)` is a smooth
pair of vector fields on an open neighborhood `N₀` of `Γ` satisfying `[Y₀, Z₀] = ∂_t` on `N₀` and
equaling the reference pair `R = (∂_t, t ∂_t)` on an open neighborhood `N_rim` of
`∂Γ = {(t, u) : u ∈ Metric.sphere u₀ a, t = g(u)}`. Then for either sign `ε ∈ {1, -1}` and every
height `H > 0`, there exist smooth vector fields `Y, Z` on an open neighborhood `U_cyl` of the
graph cylinder `{(t, u) : u ∈ P, ∃ r ∈ [0, H], t = g(u) + ε r}` and collar widths
`0 < δ_r < H / 2` and `0 < δ_u < a` such that `[Y, Z] = ∂_t` on `U_cyl`, `(Y, Z) = (Y₀, Z₀)` near
`r = 0`, `(Y, Z) = R` near `r = H`, and `(Y, Z) = R` on a full vertical collar of `∂P`. -/
theorem exists_graphConnector {m : ℕ} (hm : 1 ≤ m)
    {u₀ : EuclideanSpace ℝ (Fin m)} {a : ℝ} (ha : 0 < a)
    {U_g : Set (EuclideanSpace ℝ (Fin m))} (hU_g : IsOpen U_g)
    (hPU_g : Metric.closedBall u₀ a ⊆ U_g)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiffOn ℝ ∞ g U_g)
    {N₀ : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hN₀ : IsOpen N₀)
    (hΓ : {p : ℝ × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Metric.closedBall u₀ a ∧ p.1 = g p.2} ⊆ N₀)
    {Y₀ Z₀ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m)}
    (hY₀ : ContDiffOn ℝ ∞ Y₀ N₀) (hZ₀ : ContDiffOn ℝ ∞ Z₀ N₀)
    (hBracket₀ : ∀ p ∈ N₀,
      mlieBracket 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) Y₀ Z₀ p = (1, 0))
    {N_rim : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hN_rim : IsOpen N_rim)
    (hΓ_rim : {p : ℝ × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Metric.sphere u₀ a ∧ p.1 = g p.2} ⊆ N_rim)
    (hRef_rim : ∀ p ∈ N_rim, Y₀ p = (1, 0) ∧ Z₀ p = (p.1, 0))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {H : ℝ} (hH : 0 < H) :
    ∃ (Y Z : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m))
      (U_cyl : Set (ℝ × EuclideanSpace ℝ (Fin m))) (δ_r δ_u : ℝ),
      0 < δ_r ∧ δ_r < H / 2 ∧ 0 < δ_u ∧ δ_u < a ∧
      Metric.ball u₀ (a + δ_u) ⊆ U_g ∧
      IsOpen U_cyl ∧
      {p : ℝ × EuclideanSpace ℝ (Fin m) |
        p.2 ∈ Metric.ball u₀ (a + δ_u) ∧
        ε * (p.1 - g p.2) ∈ Set.Ioo (-δ_r) (H + δ_r)} ⊆ U_cyl ∧
      {p : ℝ × EuclideanSpace ℝ (Fin m) |
        p.2 ∈ Metric.closedBall u₀ a ∧
        ∃ r ∈ Set.Icc 0 H, p.1 = g p.2 + ε * r} ⊆ U_cyl ∧
      ContDiffOn ℝ ∞ Y U_cyl ∧ ContDiffOn ℝ ∞ Z U_cyl ∧
      (∀ p ∈ U_cyl,
        mlieBracket 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) Y Z p = (1, 0)) ∧
      (∀ p : ℝ × EuclideanSpace ℝ (Fin m),
        p.2 ∈ Metric.ball u₀ (a + δ_u) →
        ε * (p.1 - g p.2) ∈ Set.Ioo (-δ_r) δ_r →
        p ∈ N₀ ∧ Y p = Y₀ p ∧ Z p = Z₀ p) ∧
      (∀ p : ℝ × EuclideanSpace ℝ (Fin m),
        p.2 ∈ Metric.ball u₀ (a + δ_u) →
        ε * (p.1 - g p.2) ∈ Set.Ioo (H - δ_r) (H + δ_r) →
        Y p = (1, 0) ∧ Z p = (p.1, 0)) ∧
      (∀ p : ℝ × EuclideanSpace ℝ (Fin m),
        a - δ_u < dist p.2 u₀ →
        p.2 ∈ Metric.ball u₀ (a + δ_u) →
        ε * (p.1 - g p.2) ∈ Set.Ioo (-δ_r) (H + δ_r) →
        Y p = (1, 0) ∧ Z p = (p.1, 0)) := by
  classical
  obtain ⟨g_ext, hg_ext, δ_t, δ_lat, Y₀_ext, Z₀_ext, hδ_t, hδ_lat, h4δ_lat,
      hball_Ug, hg_ext_eq, hO_ent_open, hY₀_ext_cd, hZ₀_ext_cd, hBr_ext, hExt_ball, hExt_rim⟩ :=
    exists_global_graph_and_entrance_ext ha hU_g hPU_g hg hN₀ hΓ hY₀ hZ₀ hBracket₀
      hN_rim hΓ_rim hRef_rim hε
  let J := graphDiffeomorph hg_ext hε
  let L : ℝ := min (H / 4) (δ_t / 2)
  have hL : 0 < L := lt_min (by positivity) (by positivity)
  have hL_H : L ≤ H / 4 := min_le_left _ _
  have hL_dt : L ≤ δ_t / 2 := min_le_right _ _
  let ℓ : ℝ := H / 4
  have hℓ : 0 < ℓ := by positivity
  let δ₀ : ℝ := L / 3
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  let r_lat : ℝ := a - 3 * δ_lat
  obtain ⟨Yhat_ext, Zhat_ext, V, δ_end, K_V, hδ_end, hδ_end_lt, hK_V_cpt,
      hYhat_ext_cd, hZhat_ext_cd, hV_cd, hV_br, hV_off, hV_pos, hV_bot,
      h_aux_top, h_aux_bot, h_aux_lat⟩ :=
    exists_auxiliary_cylinder_pair hm hδ_lat h4δ_lat hg_ext hε hO_ent_open
      hY₀_ext_cd hZ₀_ext_cd hBr_ext hExt_rim hL hL_dt
  have hδ_end_δ₀ : δ_end < δ₀ := hδ_end_lt
  obtain ⟨Θ, T, H₀, hT_cd, hH₀_cd, hΘ_fderiv, hΘ_gt_neg, hT_bounds, hΘ_bot,
      hΘ_lat, hTH_lat, hΘ_top⟩ :=
    exists_flowStraighteningDiffeomorph hL hδ_end hV_cd hK_V_cpt hV_off hV_pos hV_bot
      (fun q hq ↦ (h_aux_top q hq).1) (fun q hq ↦ (h_aux_lat q hq).1)
  obtain ⟨Y₁, Z₁, hY₁_cd, hZ₁_cd, hBr₁, hY₁_bot, hY₁_lat, hY₁_top⟩ :=
    exists_stageOne_pair hδ₀ hg_ext hε hYhat_ext_cd hZhat_ext_cd hV_br h_aux_top h_aux_bot
      h_aux_lat hΘ_fderiv hΘ_gt_neg hΘ_bot hΘ_lat hΘ_top
  have hεsq := eps_mul_self hε
  let O₁ : Set (ℝ × Euc m) := {p | -δ₀ < (J.symm p).1}
  have hO₁_open : IsOpen O₁ := isOpen_lt continuous_const (continuous_fst.comp J.symm.continuous)
  let c : Euc m → ℝ := graphExitDefect ε L g_ext T H₀
  have hc_cd : ContDiff ℝ ∞ c := by
    dsimp only [c]; rw [graphExitDefect_def]
    exact ((hg_ext.comp hH₀_cd).sub hg_ext).add (contDiff_const.mul (contDiff_const.sub hT_cd))
  have hc_lat : ∀ u : Euc m, r_lat < dist u u₀ → c u = 0 := fun u hu ↦ by
    obtain ⟨hTu, hH₀u⟩ := hTH_lat u hu; simp [c, hTu, hH₀u]
  let b : Euc m → ℝ := fun u ↦ g_ext u + ε * T u
  have hb_cd : ContDiff ℝ ∞ b := hg_ext.add (contDiff_const.mul hT_cd)
  let K := graphDiffeomorph hb_cd hε
  have hK_fst : ∀ p : ℝ × Euc m, (K.symm p).1 = (J.symm p).1 - T p.2 := fun p ↦ by
    dsimp [K, J, graphDiffeomorph_symm_apply, b]
    calc ε * (p.1 - (g_ext p.2 + ε * T p.2))
        = ε * (p.1 - g_ext p.2) - (ε * ε) * T p.2 := by ring
      _ = ε * (p.1 - g_ext p.2) - T p.2 := by rw [hεsq, one_mul]
  obtain ⟨Y₂, Z₂, δ_sc, hδ_sc, hY₂_cd, hZ₂_cd, hBr₂, hY₂_bot, hY₂_top, hY₂_lat⟩ :=
    exists_stageTwo_pair hm hδ_lat hℓ hb_cd hc_cd hc_lat hε
  let Y : ℝ × Euc m → ℝ × Euc m := fun p ↦ if (K.symm p).1 < 0 then Y₁ p else Y₂ p
  let Z : ℝ × Euc m → ℝ × Euc m := fun p ↦ if (K.symm p).1 < 0 then Z₁ p else Z₂ p
  let δ_ov : ℝ := min δ_end δ_sc
  let U_lo : Set (ℝ × Euc m) := O₁ ∩ {p | (K.symm p).1 < δ_ov}
  let U_hi : Set (ℝ × Euc m) := {p | -δ_ov < (K.symm p).1}
  have hU_lo_open : IsOpen U_lo :=
    hO₁_open.inter (isOpen_lt (continuous_fst.comp K.symm.continuous) continuous_const)
  have hU_hi_open : IsOpen U_hi :=
    isOpen_lt continuous_const (continuous_fst.comp K.symm.continuous)
  have hcov_O₁ : O₁ ⊆ U_lo ∪ U_hi := fun p hp ↦ by
    by_cases hlt : (K.symm p).1 < δ_ov
    · exact Or.inl ⟨hp, hlt⟩
    · exact Or.inr (by change -δ_ov < (K.symm p).1; linarith [not_lt.1 hlt, lt_min hδ_end hδ_sc])
  have hov_YZ : ∀ p : ℝ × Euc m, (K.symm p).1 ∈ Ioo (-δ_ov) δ_ov →
      Y₁ p = Y₂ p ∧ Z₁ p = Z₂ p := fun p hp ↦ by
    have hr_gt : T p.2 - δ_end < (J.symm p).1 := by
      have h1 : -(min δ_end δ_sc) < (J.symm p).1 - T p.2 := by rw [← hK_fst p]; exact hp.1
      linarith [min_le_left δ_end δ_sc]
    obtain ⟨hY1, hZ1⟩ := hY₁_top p hr_gt
    obtain ⟨hY2, hZ2⟩ := hY₂_bot p (hp.2.trans_le (min_le_right _ _))
    exact ⟨hY1.trans hY2.symm, hZ1.trans hZ2.symm⟩
  have hYZ_lo : EqOn Y Y₁ U_lo ∧ EqOn Z Z₁ U_lo :=
    ⟨fun p hp ↦ by dsimp [Y]; split_ifs with hlt
                   · rfl
                   · exact (hov_YZ p
                       ⟨by linarith [not_lt.1 hlt, lt_min hδ_end hδ_sc], hp.2⟩).1.symm,
      fun p hp ↦ by dsimp [Z]; split_ifs with hlt
                    · rfl
                    · exact (hov_YZ p
                        ⟨by linarith [not_lt.1 hlt, lt_min hδ_end hδ_sc], hp.2⟩).2.symm⟩
  have hYZ_hi : EqOn Y Y₂ U_hi ∧ EqOn Z Z₂ U_hi :=
    ⟨fun p hp ↦ by dsimp [Y]; split_ifs with hlt
                   · exact (hov_YZ p ⟨hp, by linarith [lt_min hδ_end hδ_sc]⟩).1
                   · rfl,
      fun p hp ↦ by dsimp [Z]; split_ifs with hlt
                    · exact (hov_YZ p ⟨hp, by linarith [lt_min hδ_end hδ_sc]⟩).2
                    · rfl⟩
  have hY_O₁ : ContDiffOn ℝ ∞ Y O₁ := contDiffOn_of_open_cover₂ hU_lo_open hU_hi_open hcov_O₁
    (hY₁_cd.mono inter_subset_left) hY₂_cd.contDiffOn hYZ_lo.1 hYZ_hi.1
  have hZ_O₁ : ContDiffOn ℝ ∞ Z O₁ := contDiffOn_of_open_cover₂ hU_lo_open hU_hi_open hcov_O₁
    (hZ₁_cd.mono inter_subset_left) hZ₂_cd.contDiffOn hYZ_lo.2 hYZ_hi.2
  have hBr_O₁ : ∀ p ∈ O₁, mlieBracket 𝓘(ℝ, ℝ × Euc m) Y Z p = (1, 0) :=
    fun p hp ↦ mlieBracket_of_open_cover₂ hU_lo_open hU_hi_open
      (fun q hq ↦ hBr₁ q hq.1) (fun q _ ↦ hBr₂ q)
      hYZ_lo.1 hYZ_lo.2 hYZ_hi.1 hYZ_hi.2 (hcov_O₁ hp)
  let δ_u : ℝ := δ_lat
  have hball_u_sub : ball u₀ (a + δ_u) ⊆ ball u₀ (a + 2 * δ_lat) :=
    ball_subset_ball (by dsimp [δ_u]; linarith)
  obtain ⟨u_min, -, hu_min⟩ := (isCompact_closedBall u₀ (a + δ_u)).exists_isMinOn
    ⟨u₀, mem_closedBall_self (by positivity)⟩ hT_cd.continuous.continuousOn
  let T_min : ℝ := T u_min
  have hT_min_pos : 0 < T_min := (hT_bounds u_min).1
  let δ_r : ℝ := min (min (H / 8) (δ_end / 2)) (T_min / 2)
  have hδ_r : 0 < δ_r := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_r_H : δ_r < H / 2 := by
    have hle : δ_r ≤ H / 8 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_r_end : δ_r < δ_end := by
    have hle : δ_r ≤ δ_end / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  let U_cyl : Set (ℝ × Euc m) :=
    {p | p.2 ∈ ball u₀ (a + δ_u) ∧ ε * (p.1 - g p.2) ∈ Ioo (-δ_r) (H + δ_r)}
  have hJ_fst_on_ball : ∀ p : ℝ × Euc m, p.2 ∈ ball u₀ (a + δ_u) →
      (J.symm p).1 = ε * (p.1 - g p.2) := fun p hp ↦ by
    dsimp [J, graphDiffeomorph_symm_apply]; rw [hg_ext_eq p.2 (hball_u_sub hp)]
  have hU_cyl_open : IsOpen U_cyl := by
    have heq : U_cyl = (univ ×ˢ ball u₀ (a + δ_u)) ∩
        {p : ℝ × Euc m | (J.symm p).1 ∈ Ioo (-δ_r) (H + δ_r)} := by
      ext p
      simp only [U_cyl, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and]
      exact and_congr_right fun hp ↦ by rw [hJ_fst_on_ball p hp]
    rw [heq]
    exact (isOpen_univ.prod isOpen_ball).inter
      (isOpen_Ioo.preimage (continuous_fst.comp J.symm.continuous))
  have hU_cyl_O₁ : U_cyl ⊆ O₁ := fun p hp ↦ by
    change -δ₀ < (J.symm p).1; rw [hJ_fst_on_ball p hp.1]; linarith [hp.2.1]
  have hCyl_sub : {p : ℝ × Euc m | p.2 ∈ closedBall u₀ a ∧
      ∃ r ∈ Icc 0 H, p.1 = g p.2 + ε * r} ⊆ U_cyl := by
    rintro p ⟨hp2, r, hr, hp1⟩
    refine ⟨mem_ball.2 (by linarith [mem_closedBall.1 hp2]), ?_⟩
    have hr_eq : ε * (p.1 - g p.2) = r := by
      rw [hp1]; calc ε * (g p.2 + ε * r - g p.2) = (ε * ε) * r := by ring
        _ = r := by rw [hεsq, one_mul]
    rw [hr_eq]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨Y, Z, U_cyl, δ_r, δ_u, hδ_r, hδ_r_H, hδ_lat, by dsimp [δ_u]; linarith,
    hball_u_sub.trans hball_Ug, hU_cyl_open, Subset.rfl, hCyl_sub,
    hY_O₁.mono hU_cyl_O₁, hZ_O₁.mono hU_cyl_O₁, fun p hp ↦ hBr_O₁ p (hU_cyl_O₁ hp), ?_, ?_, ?_⟩
  · intro p hp_u hp_r
    have hJr := hJ_fst_on_ball p hp_u
    have hT_ge : T_min ≤ T p.2 := hu_min (ball_subset_closedBall hp_u)
    have hK_neg : (K.symm p).1 < 0 := by
      rw [hK_fst, hJr]; linarith [hp_r.2, min_le_right (min (H / 8) (δ_end / 2)) (T_min / 2)]
    have hJ_bot : (J.symm p).1 ∈ Ioo (-δ₀) δ_end := by
      rw [hJr]; exact ⟨by linarith [hp_r.1], by linarith [hp_r.2]⟩
    have hp_ent : p ∈ {q : ℝ × Euc m | (J.symm q).1 ∈ Ioo (-δ_t) δ_t} := by
      change (J.symm p).1 ∈ Ioo (-δ_t) δ_t
      have hδ₀_eq : δ₀ = L / 3 := rfl
      exact ⟨by linarith [hJ_bot.1], by linarith [hJ_bot.2]⟩
    obtain ⟨hY1, hZ1⟩ := hY₁_bot p hJ_bot
    obtain ⟨hpN₀, hY0, hZ0⟩ := hExt_ball p hp_ent (hball_u_sub hp_u)
    refine ⟨hpN₀, ?_, ?_⟩
    · dsimp [Y]; split_ifs
      · exact hY1.trans hY0
    · dsimp [Z]; split_ifs
      · exact hZ1.trans hZ0
  · intro p hp_u hp_r
    have hJr := hJ_fst_on_ball p hp_u
    have hT_le : T p.2 ≤ H / 2 := by linarith [(hT_bounds p.2).2, hL_H]
    have hδ_r_8 : δ_r ≤ H / 8 := (min_le_left _ _).trans (min_le_left _ _)
    have hK_gt : 3 * H / 8 < (K.symm p).1 := by rw [hK_fst, hJr]; linarith [hp_r.1]
    have hK_nn : ¬ (K.symm p).1 < 0 := by linarith
    obtain ⟨hY2, hZ2⟩ := hY₂_top p (by dsimp [ℓ]; linarith)
    refine ⟨?_, ?_⟩
    · dsimp [Y]; split_ifs
      · exact hY2
    · dsimp [Z]; split_ifs
      · exact hZ2
  · intro p hp_lo hp_hi hp_r
    obtain ⟨hY1, hZ1⟩ := hY₁_lat p (hU_cyl_O₁ ⟨hp_hi, hp_r⟩)
      (by dsimp [r_lat, δ_u] at hp_lo ⊢; linarith)
    obtain ⟨hY2, hZ2⟩ := hY₂_lat p (by dsimp [δ_u] at hp_lo; linarith)
    dsimp [Y, Z]; split_ifs
    · exact ⟨hY1, hZ1⟩
    · exact ⟨hY2, hZ2⟩

end VectorField

end Papers.arxiv_2609_05958
