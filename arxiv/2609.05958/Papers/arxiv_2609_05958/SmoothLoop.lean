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
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_05958.RectLoop
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smooth parameter rectangle loops and exact transverse shifts

This file constructs the smooth parameter rectangle loops and exact transverse shift
diffeomorphisms of Section 3.1 of *Single Lie Brackets on Closed Manifolds* (Zeyu Zeng,
`arXiv:2609.05958`).

## Main declarations

* `VectorField.smoothRamp`: smooth step from `0` on `(-∞, a]` to `1` on `[b, ∞)` (`a < b`).
* `VectorField.rectLoopA`, `VectorField.rectLoopC`, `VectorField.rectLoop`: smooth closed loop
  in `[t₀, t₁]` traversing the boundary of `[0, α] × [0, 1]` counterclockwise `N` times, equal
  to `(0, 0)` near `(-∞, t₀]` and `[t₁, ∞)`.
* `VectorField.coordBox`: open coordinate box `{u | ∀ j, u j ∈ Set.Ioo (lo j) (hi j)}`.
* `VectorField.transverseRatio`, `VectorField.transversePot`: the integrand ratio
  `H / (N * α - H)` and its coordinate primitive `P`.
* `VectorField.transverseShiftF`, `VectorField.transverseShiftPhiFun`,
  `VectorField.transverseShiftDiffeomorph`: global smooth diffeomorphism
  `Φ(t, u) = (t, F(t, u))` performing the transverse shift.
* `VectorField.transverseShift_loop_integral`: the closed-loop integral identity `∫ F_t / F_{u_i} =
  -K`.
* `VectorField.exists_transverseShift`: construction of exact vector fields `(Y, Z)` on `ℝ × U`
  with bracket `∂_t` realizing a prescribed transverse shift `K` compactly supported in a box.

## Source correspondence

* Section 3.1, Lemma 3.1 (`\label{lem:kick}`) and Equation (3.1) (`\label{eq:loop}`) of
  `main.tex` (lines 211–278).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2609_05958

open _root_.AddCircle _root_.Manifold _root_.VectorField

namespace VectorField

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev stdBasis {m : ℕ} (i : Fin m) : Euc m := EuclideanSpace.single i (1 : ℝ)


/-! ### Coordinate boxes and regularity of affine-parameter integrals -/

/-- The open coordinate box `{u : EuclideanSpace ℝ (Fin m) | ∀ j, u j ∈ Ioo (lo j) (hi j)}`. -/
def coordBox {m : ℕ} (lo hi : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ j, u j ∈ Ioo (lo j) (hi j)}
/-- Definitional characterization of membership in `VectorField.coordBox`. -/
theorem coordBox_def {m : ℕ} (lo hi : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ coordBox lo hi ↔ ∀ j, u j ∈ Ioo (lo j) (hi j) := by rw [coordBox]; rfl
/-- Membership in `VectorField.coordBox` holds iff every coordinate lies in `(lo j, hi j)`. -/
@[simp, grind =]
theorem mem_coordBox_iff {m : ℕ} (lo hi : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ coordBox lo hi ↔ ∀ j, u j ∈ Ioo (lo j) (hi j) := coordBox_def lo hi u
/-- `VectorField.coordBox` is open in `EuclideanSpace ℝ (Fin m)`. -/
theorem isOpen_coordBox {m : ℕ} (lo hi : Fin m → ℝ) : IsOpen (coordBox lo hi) := by
  have heq : coordBox lo hi = ⋂ j : Fin m, (fun u : Euc m ↦ u j) ⁻¹'
      Ioo (lo j) (hi j) := by ext u; simp [coordBox_def]
  rw [heq]; exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ j)
/-- `closure (VectorField.coordBox lo hi)` is compact. -/
theorem isCompact_closure_coordBox {m : ℕ} (lo hi : Fin m → ℝ) :
    IsCompact (closure (coordBox lo hi)) := by
  let K : Set (Euc m) := (WithLp.equiv 2 (Fin m → ℝ)).symm '' Set.pi univ fun j ↦ Icc (lo j) (hi j)
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous
  have hsub : coordBox lo hi ⊆ K := fun u hu ↦
    ⟨WithLp.ofLp u, fun j _ ↦ Ioo_subset_Icc_self ((mem_coordBox_iff lo hi u).1 hu j), rfl⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
/-- A function whose topological support lies in `VectorField.coordBox lo hi` has compact
support. -/
theorem hasCompactSupport_of_tsupport_subset_coordBox {m : ℕ} {lo hi : Fin m → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : tsupport f ⊆ coordBox lo hi) : HasCompactSupport f :=
  (isCompact_closure_coordBox lo hi).of_isClosed_subset (isClosed_tsupport f)
    (hf.trans subset_closure)
private theorem contDiff_of_contDiffOn_tsupport_subset {m : ℕ} {lo hi : Fin m → ℝ}
    {U : Set (Euc m)} (hU : IsOpen U) (hboxU : coordBox lo hi ⊆ U)
    {f : Euc m → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hf_supp : tsupport f ⊆ coordBox lo hi) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.2 fun u ↦ by
    by_cases hu : u ∈ U
    · exact hf.contDiffAt (hU.mem_nhds hu)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hu (hboxU (hf_supp h)))
private theorem contDiff_integral_affine {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {ψ : E₂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    {L : ℝ → E₁ →L[ℝ] E₂} (hLcont : Continuous L)
    {C : ℝ} (hC : ∀ τ ∈ Icc (0 : ℝ) 1, ‖L τ‖ ≤ C) {b : ℝ → E₂} (hbcont : Continuous b) :
    ContDiff ℝ ∞ fun x : E₁ ↦ ∫ τ in (0 : ℝ)..1, ψ (L τ x + b τ) := by
  rw [contDiff_infty]; intro N; let u : ℝ → E₁ → ℝ := fun τ x ↦ ψ (L τ x + b τ)
  have huN : ∀ τ : ℝ, ContDiff ℝ N (u τ) := fun τ ↦
    (hψ.of_le (by simp)).comp ((L τ).contDiff.add contDiff_const)
  have hit (k : ℕ) (τ : ℝ) (x : E₁) : iteratedFDeriv ℝ k (u τ) x =
      (iteratedFDeriv ℝ k ψ (L τ x + b τ)).compContinuousLinearMap fun _ ↦ L τ := by
    have hψ' : ContDiff ℝ (k : ℕ∞) (fun y ↦ ψ (y + b τ)) :=
      (hψ.comp (contDiff_id.add contDiff_const)).of_le (by simp)
    simpa only [u, Function.comp_def, ContinuousLinearMap.coe_coe,
      iteratedFDeriv_comp_add_right] using (L τ).iteratedFDeriv_comp_right (i := k) hψ' x le_rfl
  have hmeas (k : ℕ) (_ : k ≤ N) (x : E₁) :
      AEStronglyMeasurable (fun τ ↦ iteratedFDeriv ℝ k (u τ) x) (volume.restrict (Ι 0 1)) := by
    have heq : (fun τ ↦ iteratedFDeriv ℝ k (u τ) x) = fun τ ↦
        (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin k ↦ E₁) (fun _ : Fin k ↦ E₂) ℝ (fun _ ↦ L τ))
          (iteratedFDeriv ℝ k ψ (L τ x + b τ)) := by funext τ; rw [hit]; rfl
    rw [heq]; have h1 := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin k ↦ E₁) (fun _ : Fin k ↦ E₂) ℝ).cont.comp (continuous_pi fun _ ↦ hLcont)
    exact (h1.clm_apply ((hψ.continuous_iteratedFDeriv (by simp)).comp
      ((hLcont.clm_apply continuous_const).add hbcont))).aestronglyMeasurable
  have hM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E₂, ‖iteratedFDeriv ℝ k ψ y‖ ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := (hψ.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
      (hψ_cpt.iteratedFDeriv k)
    exact ⟨max M 0, le_max_right _ _, fun y ↦ (hM y).trans (le_max_left _ _)⟩
  choose M hM0 hM using hM
  refine TauCeti.contDiff_intervalIntegral (N := N) (μ := volume) (a := (0 : ℝ)) (b := 1)
    (ae_of_all _ huN) hmeas (bound := fun k _ ↦ M k * (max C 0) ^ k)
    (fun _ _ ↦ intervalIntegrable_const) fun k _ ↦ ?_
  rw [ae_restrict_iff' measurableSet_uIoc]; refine ae_of_all _ fun τ hτ x ↦ ?_
  rw [uIoc_of_le zero_le_one] at hτ; rw [hit]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _ : Fin k, ‖L τ‖ ≤ (max C 0) ^ k := by
    rw [Finset.prod_const, Finset.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hC τ ⟨hτ.1.le, hτ.2⟩).trans (le_max_left _ _)) k
  exact mul_le_mul (hM k _) hprod (by positivity) (hM0 k)
private theorem update_eq_add_sub_smul_single {m : ℕ} (u : Euc m)
    (i : Fin m) (s : ℝ) : WithLp.toLp 2 (Function.update (WithLp.ofLp u) i s) =
      u + (s - u i) • stdBasis i := by
  ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-! ### Transverse shift potential, diffeomorphism, and closed-loop integral -/

/-- The ratio `H / (N * α - H)` appearing in the transverse shift construction. -/
def transverseRatio {E : Type*} (H : E → ℝ) (α : ℝ) (N : ℕ) (u : E) : ℝ :=
  H u / ((N : ℝ) * α - H u)
/-- Definitional expansion of `VectorField.transverseRatio`. -/
theorem transverseRatio_def {E : Type*} (H : E → ℝ) (α : ℝ) (N : ℕ) (u : E) :
    transverseRatio H α N u = H u / ((N : ℝ) * α - H u) := by rw [transverseRatio]
/-- Coordinate primitive `P(u) = ∫ s in u₀..(u i), a (Function.update u i s)` along direction
`i : Fin m`. -/
def transversePot {m : ℕ} (i : Fin m) (u₀ : ℝ)
    (a : EuclideanSpace ℝ (Fin m) → ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ s in u₀..(u i), a (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i s))
/-- Definitional expansion of `VectorField.transversePot`. -/
theorem transversePot_def {m : ℕ} (i : Fin m) (u₀ : ℝ)
    (a : EuclideanSpace ℝ (Fin m) → ℝ) (u : EuclideanSpace ℝ (Fin m)) : transversePot i u₀ a u =
      ∫ s in u₀..(u i), a (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i s)) := by
  rw [transversePot]
private theorem contDiff_transversePot {m : ℕ} (i : Fin m) (u₀ : ℝ)
    {a : Euc m → ℝ} (ha : ContDiff ℝ ∞ a) (ha_cpt : HasCompactSupport a) :
    ContDiff ℝ ∞ (transversePot i u₀ a) := by
  let E := Euc m; let e : E := stdBasis i
  let S : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.smulRightL ℝ E E).flip e
  let L : ℝ → E →L[ℝ] E := fun τ ↦ ContinuousLinearMap.id ℝ E + S ((τ - 1) • EuclideanSpace.proj i)
  let b : ℝ → E := fun τ ↦ ((1 - τ) * u₀) • e
  have he : ‖e‖ ≤ 1 := (EuclideanSpace.orthonormal_single.1 i).le
  have hLcont : Continuous L := continuous_const.add
    (S.continuous.comp ((continuous_id.sub continuous_const).smul continuous_const))
  have hL_apply : ∀ τ (v : E), L τ v = v + ((τ - 1) * v i) • e := fun τ v ↦ by
    have hpi : (EuclideanSpace.proj i : E →L[ℝ] ℝ) v = v i := rfl
    simp [L, S, ContinuousLinearMap.smulRightL_apply_apply, smul_smul, hpi]
  have hLbound : ∀ τ ∈ Icc (0 : ℝ) 1, ‖L τ‖ ≤ 2 := fun τ hτ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      have hτ1 : |τ - 1| ≤ 1 := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hproj : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      calc ‖L τ v‖ = ‖v + ((τ - 1) * v i) • e‖ := by rw [hL_apply]
        _ ≤ ‖v‖ + ‖((τ - 1) * v i) • e‖ := norm_add_le _ _
        _ ≤ ‖v‖ + |τ - 1| * |v i| * 1 := by rw [norm_smul, Real.norm_eq_abs, abs_mul]; gcongr
        _ ≤ ‖v‖ + 1 * ‖v‖ * 1 := by gcongr
        _ = 2 * ‖v‖ := by ring
  have hbcont : Continuous b :=
    ((continuous_const.sub continuous_id).mul continuous_const).smul continuous_const
  have heq : transversePot i u₀ a =
      fun u : E ↦ (u i - u₀) * ∫ τ in (0 : ℝ)..1, a (L τ u + b τ) := by
    ext u; rw [transversePot_def]; simp_rw [update_eq_add_sub_smul_single]
    have hsub : (fun τ : ℝ ↦ a (L τ u + b τ)) =
        fun τ : ℝ ↦ a (u + (u₀ + (u i - u₀) * τ - u i) • e) := by
      ext τ; congr 1; rw [hL_apply, add_assoc, ← add_smul]; congr 2; ring
    rw [hsub]; simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
        (f := fun s ↦ a (u + (s - u i) • e)) (u i - u₀) u₀).symm
  rw [heq]; exact ((EuclideanSpace.proj i).contDiff.sub contDiff_const).mul
    (contDiff_integral_affine ha ha_cpt hLcont hLbound hbcont)
private theorem fderiv_transversePot_single {m : ℕ} (i : Fin m) (u₀ : ℝ)
    {a : Euc m → ℝ} (ha : ContDiff ℝ ∞ a) (ha_cpt : HasCompactSupport a)
    (u : Euc m) :
    fderiv ℝ (transversePot i u₀ a) u (stdBasis i) = a u := by
  let e : Euc m := stdBasis i; have hP := contDiff_transversePot i u₀ ha ha_cpt
  have hline : HasDerivAt (fun r : ℝ ↦ transversePot i u₀ a (u + r • e)) (a u) 0 := by
    have heq : (fun r : ℝ ↦ transversePot i u₀ a (u + r • e)) =
        fun r : ℝ ↦ ∫ s in u₀..(u i + r), a (u + (s - u i) • e) := by
      ext r; rw [transversePot_def]; simp_rw [update_eq_add_sub_smul_single]
      have hcoord : (u + r • e) i = u i + r := by simp [e, PiLp.add_apply, PiLp.smul_apply]
      rw [hcoord]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 1; rw [add_assoc, ← add_smul]; congr 2; ring
    rw [heq]; have hcont : Continuous fun s ↦ a (u + (s - u i) • e) := ha.continuous.comp
      (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
    have harg : HasDerivAt (fun r : ℝ ↦ u i + r) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (u i)
    exact (((hcont.integral_hasStrictDerivAt u₀ (u i)).hasDerivAt).comp_of_eq (0 : ℝ) harg
      (add_zero (u i)).symm).congr_deriv (by simp)
  have hcurve : HasDerivAt (fun r : ℝ ↦ u + r • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add u
  exact ((hP.differentiable (by simp) u).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve
    (by simp)).unique hline
private theorem abs_transversePot_le {m : ℕ} {i : Fin m} {lo hi : Fin m → ℝ}
    {a : Euc m → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ u, |a u| ≤ M)
    {u : Euc m} (hu : u ∈ coordBox lo hi) :
    |transversePot i (lo i) a u| ≤ (hi i - lo i) * M := by
  rw [transversePot_def]; have hui := (mem_coordBox_iff lo hi u).1 hu i
  have hle : |u i - lo i| ≤ hi i - lo i := by rw [abs_of_pos (sub_pos.2 hui.1)]; linarith [hui.2]
  calc |∫ s in lo i..u i, a (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i s))|
      = ‖∫ s in lo i..u i, a (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i s))‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ M * |u i - lo i| := intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
          simpa only [Real.norm_eq_abs] using ha _
    _ ≤ M * (hi i - lo i) := mul_le_mul_of_nonneg_left hle hM
    _ = (hi i - lo i) * M := mul_comm _ _
/-- The spatial transverse shift map `F(t, u) = u + (A(t) * B_cut(u) + C(t) * D(u)) • e_i`. -/
def transverseShiftF {m : ℕ} (i : Fin m)
    (B_cut D : EuclideanSpace ℝ (Fin m) → ℝ) (α t₀ t₁ : ℝ) (N : ℕ)
    (t : ℝ) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  u + (rectLoopA α t₀ t₁ N t * B_cut u + rectLoopC t₀ t₁ N t * D u) •
    EuclideanSpace.single i (1 : ℝ)
/-- Definitional expansion of `VectorField.transverseShiftF`. -/
theorem transverseShiftF_def {m : ℕ} (i : Fin m)
    (B_cut D : EuclideanSpace ℝ (Fin m) → ℝ) (α t₀ t₁ : ℝ) (N : ℕ)
    (t : ℝ) (u : EuclideanSpace ℝ (Fin m)) : transverseShiftF i B_cut D α t₀ t₁ N t u =
      u + (rectLoopA α t₀ t₁ N t * B_cut u + rectLoopC t₀ t₁ N t * D u) •
        EuclideanSpace.single i (1 : ℝ) := by rw [transverseShiftF]
/-- Underlying map `Φ(t, u) = (t, F(t, u))` on `ℝ × EuclideanSpace ℝ (Fin m)`. -/
def transverseShiftPhiFun {m : ℕ} (i : Fin m)
    (B_cut D : EuclideanSpace ℝ (Fin m) → ℝ) (α t₀ t₁ : ℝ) (N : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin m)) : ℝ × EuclideanSpace ℝ (Fin m) :=
  (p.1, transverseShiftF i B_cut D α t₀ t₁ N p.1 p.2)
/-- Definitional expansion of `VectorField.transverseShiftPhiFun`. -/
theorem transverseShiftPhiFun_def {m : ℕ} (i : Fin m)
    (B_cut D : EuclideanSpace ℝ (Fin m) → ℝ) (α t₀ t₁ : ℝ) (N : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin m)) : transverseShiftPhiFun i B_cut D α t₀ t₁ N p =
      (p.1, transverseShiftF i B_cut D α t₀ t₁ N p.1 p.2) := by rw [transverseShiftPhiFun]
private theorem contDiff_transverseShiftF {m : ℕ} (i : Fin m) {B_cut D : Euc m → ℝ}
    (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D) (α t₀ t₁ : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × Euc m ↦ transverseShiftF i B_cut D α t₀ t₁ N p.1 p.2 := by
  rw [show (fun p : ℝ × Euc m ↦ transverseShiftF i B_cut D α t₀ t₁ N p.1 p.2) =
      fun p ↦ p.2 + (rectLoopA α t₀ t₁ N p.1 * B_cut p.2 +
        rectLoopC t₀ t₁ N p.1 * D p.2) • stdBasis i from
      funext fun p ↦ transverseShiftF_def i B_cut D α t₀ t₁ N p.1 p.2]
  exact contDiff_snd.add
    ((((contDiff_rectLoopA α t₀ t₁ N).comp contDiff_fst).mul (hB.comp contDiff_snd)).add
      (((contDiff_rectLoopC t₀ t₁ N).comp contDiff_fst).mul (hD.comp contDiff_snd)) |>.smul
      contDiff_const)
private theorem deriv_transverseShiftF_t {m : ℕ} (i : Fin m)
    {B_cut D : Euc m → ℝ} (α t₀ t₁ : ℝ) (N : ℕ)
    (t : ℝ) (u : Euc m) :
    deriv (fun s ↦ (transverseShiftF i B_cut D α t₀ t₁ N s u) i) t =
      deriv (rectLoopA α t₀ t₁ N) t * B_cut u + deriv (rectLoopC t₀ t₁ N) t * D u := by
  have heq : (fun s ↦ (transverseShiftF i B_cut D α t₀ t₁ N s u) i) =
      fun s ↦ u i + (rectLoopA α t₀ t₁ N s * B_cut u + rectLoopC t₀ t₁ N s * D u) := by
    ext s; rw [transverseShiftF_def]; simp [PiLp.add_apply, PiLp.smul_apply]
  have hdA := ((contDiff_rectLoopA α t₀ t₁ N).differentiable (by simp) t).hasDerivAt
  have hdC := ((contDiff_rectLoopC t₀ t₁ N).differentiable (by simp) t).hasDerivAt
  rw [heq]; exact ((hdA.mul_const (B_cut u)).add (hdC.mul_const (D u))).const_add (u i) |>.deriv
private theorem fderiv_transverseShiftF_single {m : ℕ} (i : Fin m) {B_cut D : Euc m → ℝ}
    (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D) (α t₀ t₁ : ℝ) (N : ℕ)
    (t : ℝ) (u : Euc m) :
    fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N t v) i) u (stdBasis i) =
      1 + rectLoopA α t₀ t₁ N t * fderiv ℝ B_cut u (stdBasis i) +
        rectLoopC t₀ t₁ N t * fderiv ℝ D u (stdBasis i) := by
  have heq : (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N t v) i) =
      ⇑(EuclideanSpace.proj i) + fun v ↦
        rectLoopA α t₀ t₁ N t * B_cut v + rectLoopC t₀ t₁ N t * D v := by
    ext v; rw [transverseShiftF_def]; simp [PiLp.add_apply, PiLp.smul_apply]
  have hd : HasFDerivAt (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N t v) i)
      (EuclideanSpace.proj i + (rectLoopA α t₀ t₁ N t • fderiv ℝ B_cut u +
        rectLoopC t₀ t₁ N t • fderiv ℝ D u)) u := by
    rw [heq]; exact (EuclideanSpace.proj i).hasFDerivAt.add
      (((hB.differentiable (by simp) u).hasFDerivAt.const_mul (rectLoopA α t₀ t₁ N t)).add
        ((hD.differentiable (by simp) u).hasFDerivAt.const_mul (rectLoopC t₀ t₁ N t)))
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, PiLp.single_apply,
    ↓reduceIte]
  ring
private theorem fderiv_transverseShiftF_single_gt_half {m : ℕ} (i : Fin m) {B_cut D : Euc m → ℝ}
    (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D) {α : ℝ} (t₀ t₁ : ℝ) (hα : 0 ≤ α) (N : ℕ)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (stdBasis i)| < 1 / 4)
    (hD_bd : ∀ u, |fderiv ℝ D u (stdBasis i)| < 1 / 4)
    (t : ℝ) (u : Euc m) :
    1 / 2 < fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N t v) i) u (stdBasis i) := by
  let e := stdBasis i; rw [fderiv_transverseShiftF_single i hB hD α t₀ t₁ N t u]
  have hA := rectLoopA_mem_Icc hα t₀ t₁ N t; have hC := rectLoopC_mem_Icc t₀ t₁ N t
  have h1 : |rectLoopA α t₀ t₁ N t * fderiv ℝ B_cut u e| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hA.1]
    exact (mul_le_mul_of_nonneg_right hA.2 (abs_nonneg _)).trans_lt (hB_bd u)
  have h2 : |rectLoopC t₀ t₁ N t * fderiv ℝ D u e| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hC.1]; simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hC.2 (abs_nonneg _)).trans_lt (by simpa using hD_bd u)
  linarith [neg_abs_le (rectLoopA α t₀ t₁ N t * fderiv ℝ B_cut u e),
    neg_abs_le (rectLoopC t₀ t₁ N t * fderiv ℝ D u e)]
private theorem strictMono_transverseShiftF_line {m : ℕ} (i : Fin m) {B_cut D : Euc m → ℝ}
    (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D) {α : ℝ} (t₀ t₁ : ℝ) (hα : 0 ≤ α) (N : ℕ)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (stdBasis i)| < 1 / 4)
    (hD_bd : ∀ u, |fderiv ℝ D u (stdBasis i)| < 1 / 4)
    (t : ℝ) (u : Euc m) :
    StrictMono fun s : ℝ ↦ (transverseShiftF i B_cut D α t₀ t₁ N t
      (u + (s - u i) • stdBasis i)) i := by
  let e := stdBasis i; refine strictMono_of_deriv_pos fun s ↦ ?_
  let v := u + (s - u i) • e
  have hcurve : HasDerivAt (fun r : ℝ ↦ u + (r - u i) • e) e s := by
    simpa using (((hasDerivAt_id s).sub_const (u i)).smul_const e).const_add u
  have hF0 : Differentiable ℝ fun w ↦ (transverseShiftF i B_cut D α t₀ t₁ N t w) i :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((contDiff_transverseShiftF i hB hD α t₀ t₁ N).comp
        (contDiff_const.prodMk contDiff_id))).differentiable (by simp))
  have hder := ((hF0 v).hasFDerivAt.comp_hasDerivAt s hcurve).deriv
  change deriv (fun r : ℝ ↦ (transverseShiftF i B_cut D α t₀ t₁ N t (u + (r - u i) • e)) i) s = _
    at hder
  rw [hder]; exact (by norm_num : (0 : ℝ) < 1 / 2).trans
    (fderiv_transverseShiftF_single_gt_half i hB hD t₀ t₁ hα N hB_bd hD_bd t v)
private theorem transverseShiftF_eq_self_of_notMem {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {B_cut D : Euc m → ℝ}
    (hB_supp : tsupport B_cut ⊆ coordBox lo hi) (hD_supp : tsupport D ⊆ tsupport B_cut)
    (α t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) {v : Euc m} (hv : v ∉ coordBox lo hi) :
    transverseShiftF i B_cut D α t₀ t₁ N t v = v := by
  have hvB : v ∉ tsupport B_cut := fun h ↦ hv (hB_supp h)
  rw [transverseShiftF_def, image_eq_zero_of_notMem_tsupport hvB,
    image_eq_zero_of_notMem_tsupport fun h ↦ hvB (hD_supp h)]; simp
private theorem transverseShiftPhiFun_injective_fderiv {m : ℕ} (i : Fin m) {B_cut D : Euc m → ℝ}
    (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D) {α : ℝ} (t₀ t₁ : ℝ) (hα : 0 ≤ α) (N : ℕ)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (stdBasis i)| < 1 / 4)
    (hD_bd : ∀ u, |fderiv ℝ D u (stdBasis i)| < 1 / 4)
    (p : ℝ × Euc m) :
    Function.Injective (fderiv ℝ (transverseShiftPhiFun i B_cut D α t₀ t₁ N) p) := by
  let Φ := transverseShiftPhiFun i B_cut D α t₀ t₁ N; let e := stdBasis i
  rcases p with ⟨t, u⟩; intro ⟨δt₁, δu₁⟩ ⟨δt₂, δu₂⟩ hfeq
  have hker : ∀ v : ℝ × Euc m, fderiv ℝ Φ (t, u) v = 0 → v = 0 := by
    intro ⟨δt, δu⟩ h0; have hF := contDiff_transverseShiftF i hB hD α t₀ t₁ N
    have hΦd : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ (Euc m)).prod
        (fderiv ℝ (fun p : ℝ × Euc m ↦
          transverseShiftF i B_cut D α t₀ t₁ N p.1 p.2) (t, u))) (t, u) :=
      hasFDerivAt_fst.prodMk (hF.differentiable (by simp) (t, u)).hasFDerivAt
    have hfst : δt = 0 := by have := congrArg Prod.fst h0; rw [hΦd.fderiv] at this; simpa using this
    subst hfst
    have hsnd : fderiv ℝ (fun v ↦ transverseShiftF i B_cut D α t₀ t₁ N t v) u δu = 0 := by
      have hslice := (hF.differentiable (by simp) (t, u)).hasFDerivAt.comp u
        (hasFDerivAt_prodMk_right t u)
      have := congrArg Prod.snd h0; rw [hΦd.fderiv] at this
      change fderiv ℝ ((fun p : ℝ × Euc m ↦
        transverseShiftF i B_cut D α t₀ t₁ N p.1 p.2) ∘ Prod.mk t) u δu = 0
      rw [hslice.fderiv]; simpa using this
    have hFun : (fun v ↦ transverseShiftF i B_cut D α t₀ t₁ N t v) =
        id + fun v ↦ (rectLoopA α t₀ t₁ N t * B_cut v + rectLoopC t₀ t₁ N t * D v) • e := by
      ext v; rw [transverseShiftF_def]; rfl
    have hd := (hasFDerivAt_id u).add
      ((((hB.differentiable (by simp) u).hasFDerivAt.const_mul (rectLoopA α t₀ t₁ N t)).add
        ((hD.differentiable (by simp) u).hasFDerivAt.const_mul
          (rectLoopC t₀ t₁ N t))).smul_const e)
    have hF_slice : fderiv ℝ (fun v ↦ transverseShiftF i B_cut D α t₀ t₁ N t v) u δu =
        δu + (rectLoopA α t₀ t₁ N t * fderiv ℝ B_cut u δu +
          rectLoopC t₀ t₁ N t * fderiv ℝ D u δu) • e := by
      rw [hFun]; simpa [e] using congrArg (fun L ↦ L δu) hd.fderiv
    rw [hF_slice] at hsnd
    have hδu_eq : δu = δu i • e := by
      ext j; by_cases hj : j = i
      · subst hj; simp [e]
      · have hcoord : δu j = 0 := by
          have := congrFun (congrArg WithLp.ofLp hsnd) j
          simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hj, e] using this
        simp [hcoord, hj, e]
    rw [hδu_eq] at hsnd
    have hi0 : δu i * fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N t v) i) u e = 0 := by
      have hproj := congrArg (fun w : Euc m ↦ w i) hsnd
      rw [fderiv_transverseShiftF_single i hB hD α t₀ t₁ N t u]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
        mul_one, PiLp.zero_apply, e] at hproj
      simp only [map_smul, smul_eq_mul] at hproj; linarith
    have hpos := fderiv_transverseShiftF_single_gt_half i hB hD t₀ t₁ hα N hB_bd hD_bd t u
    rw [hδu_eq, (mul_eq_zero.1 hi0).resolve_right (by linarith), zero_smul]; rfl
  exact sub_eq_zero.1 (hker ((δt₁, δu₁) - (δt₂, δu₂)) (by rw [map_sub, hfeq, sub_self]))
private theorem transverseShiftPhiFun_bijective {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {B_cut D : Euc m → ℝ} (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D)
    (hB_supp : tsupport B_cut ⊆ coordBox lo hi) (hD_supp : tsupport D ⊆ tsupport B_cut)
    {α : ℝ} (t₀ t₁ : ℝ) (hα : 0 ≤ α) (N : ℕ)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (stdBasis i)| < 1 / 4)
    (hD_bd : ∀ u, |fderiv ℝ D u (stdBasis i)| < 1 / 4) :
    Function.Bijective (transverseShiftPhiFun i B_cut D α t₀ t₁ N) := by
  let e := stdBasis i
  constructor
  · rintro ⟨t₁', u₁⟩ ⟨t₂', u₂⟩ heq
    have ht : t₁' = t₂' := congrArg Prod.fst heq; subst ht
    have hF : transverseShiftF i B_cut D α t₀ t₁ N t₁' u₁ =
        transverseShiftF i B_cut D α t₀ t₁ N t₁' u₂ := congrArg Prod.snd heq
    have hu₂_eq : u₂ = u₁ + (u₂ i - u₁ i) • e := by
      ext j; by_cases hj : j = i
      · subst hj; simp [e]
      · have hother : u₁ j = u₂ j := by
          have := congrFun (congrArg WithLp.ofLp hF) j
          simpa [transverseShiftF_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hj]
            using this
        simp [hother, hj, e]
    have hmono := strictMono_transverseShiftF_line i hB hD t₀ t₁ hα N hB_bd hD_bd t₁' u₁
    have hui : u₁ i = u₂ i := hmono.injective (by
      rw [sub_self, zero_smul, add_zero, ← hu₂_eq]; exact congrArg (fun w ↦ w i) hF)
    exact Prod.ext rfl (by rw [hu₂_eq, hui, sub_self, zero_smul, add_zero])
  · rintro ⟨t, y⟩
    let φ : ℝ → ℝ := fun s ↦ (transverseShiftF i B_cut D α t₀ t₁ N t (y + (s - y i) • e)) i
    have hcont : Continuous φ := (PiLp.continuous_apply 2 _ i).comp
      ((contDiff_transverseShiftF i hB hD α t₀ t₁ N).continuous.comp (continuous_const.prodMk
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))))
    let a := min (lo i) (y i); let b := max (hi i) (y i)
    have ha_le : a ≤ b := by
      rcases le_total (lo i) (hi i) with h | h
      · exact (min_le_left _ _).trans (h.trans (le_max_left _ _))
      · exact (min_le_right _ _).trans (le_max_right _ _)
    have hout : ∀ s, s ≤ lo i ∨ hi i ≤ s → y + (s - y i) • e ∉ coordBox lo hi := fun s hs hmem ↦ by
      have := (mem_coordBox_iff lo hi _).1 hmem i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one, add_sub_cancel, e] at this
      rcases hs with h | h <;> linarith [this.1, this.2]
    have hφa : φ a = a := by
      dsimp [φ]; rw [transverseShiftF_eq_self_of_notMem i hB_supp hD_supp α t₀ t₁ N t
        (hout a (Or.inl (min_le_left _ _)))]; simp [e]
    have hφb : φ b = b := by
      dsimp [φ]; rw [transverseShiftF_eq_self_of_notMem i hB_supp hD_supp α t₀ t₁ N t
        (hout b (Or.inr (le_max_left _ _)))]; simp [e]
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc ha_le hcont.continuousOn
      (by rw [hφa, hφb]; exact ⟨min_le_right _ _, le_max_right _ _⟩)
    refine ⟨(t, y + (s - y i) • e), Prod.ext rfl ?_⟩; dsimp [transverseShiftPhiFun]; ext j
    by_cases hj : j = i
    · subst hj; exact hs
    · rw [transverseShiftF_def]; simp [PiLp.add_apply, PiLp.smul_apply, hj, e]
/-- Global smooth diffeomorphism `Φ(t, u) = (t, F(t, u))` of `ℝ × EuclideanSpace ℝ (Fin m)`
associated to `B_cut, D, α, t₀, t₁, N`. -/
def transverseShiftDiffeomorph {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {B_cut D : EuclideanSpace ℝ (Fin m) → ℝ} (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D)
    (hB_supp : tsupport B_cut ⊆ coordBox lo hi) (hD_supp : tsupport D ⊆ tsupport B_cut)
    {α : ℝ} (t₀ t₁ : ℝ) (hα : 0 ≤ α) (N : ℕ)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (EuclideanSpace.single i (1 : ℝ))| < 1 / 4)
    (hD_bd : ∀ u, |fderiv ℝ D u (EuclideanSpace.single i (1 : ℝ))| < 1 / 4) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₘ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) :=
  have hΦ : ContDiff ℝ ∞ (transverseShiftPhiFun i B_cut D α t₀ t₁ N) := by
    rw [show transverseShiftPhiFun i B_cut D α t₀ t₁ N =
        fun p ↦ (p.1, transverseShiftF i B_cut D α t₀ t₁ N p.1 p.2) from
        funext fun p ↦ transverseShiftPhiFun_def i B_cut D α t₀ t₁ N p]
    exact contDiff_fst.prodMk (contDiff_transverseShiftF i hB hD α t₀ t₁ N)
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × Euc m)
      𝓘(ℝ, ℝ × Euc m) ∞ (transverseShiftPhiFun i B_cut D α t₀ t₁ N) :=
    fun p ↦ by
      have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × Euc m)
          𝓘(ℝ, ℝ × Euc m) (transverseShiftPhiFun i B_cut D α t₀ t₁ N) p) := by
        rw [mfderiv_eq_fderiv]
        exact transverseShiftPhiFun_injective_fderiv i hB hD t₀ t₁ hα N hB_bd hD_bd p
      exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
        (contMDiff_iff_contDiff.2 hΦ).contMDiffOn isOpen_univ (mem_univ p)
        BoundarylessManifold.isInteriorPoint (by simp) hinj rfl
  hloc.diffeomorphOfBijective
    (transverseShiftPhiFun_bijective i hB hD hB_supp hD_supp t₀ t₁ hα N hB_bd hD_bd)
/-- Underlying map of `VectorField.transverseShiftDiffeomorph`. -/
@[simp]
theorem coe_transverseShiftDiffeomorph {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {B_cut D : EuclideanSpace ℝ (Fin m) → ℝ} (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D)
    (hB_supp : tsupport B_cut ⊆ coordBox lo hi) (hD_supp : tsupport D ⊆ tsupport B_cut)
    {α : ℝ} (t₀ t₁ : ℝ) (hα : 0 ≤ α) (N : ℕ)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (EuclideanSpace.single i (1 : ℝ))| < 1 / 4)
    (hD_bd : ∀ u, |fderiv ℝ D u (EuclideanSpace.single i (1 : ℝ))| < 1 / 4) :
    ⇑(transverseShiftDiffeomorph i hB hD hB_supp hD_supp t₀ t₁ hα N hB_bd hD_bd) =
      transverseShiftPhiFun i B_cut D α t₀ t₁ N := by
  rw [transverseShiftDiffeomorph]; exact IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
/-- `VectorField.transverseShiftPhiFun` equals the identity for `t ≤ t₀ + (t₁ - t₀) / (16 * N)`. -/
theorem transverseShiftPhiFun_eq_self_of_lt {m : ℕ} (i : Fin m)
    (B_cut D : EuclideanSpace ℝ (Fin m) → ℝ) {α t₀ t₁ : ℝ} (ht : t₀ < t₁) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (hs : t ≤ t₀ + (t₁ - t₀) / (16 * N)) (u : EuclideanSpace ℝ (Fin m)) :
    transverseShiftPhiFun i B_cut D α t₀ t₁ N (t, u) = (t, u) := by
  obtain ⟨hA, hC⟩ := Prod.ext_iff.1 (rectLoop_eq_zero_of_lt (α := α) ht hN hs)
  simp only [rectLoop_fst, rectLoop_snd] at hA hC
  rw [transverseShiftPhiFun_def, transverseShiftF_def, hA, hC]; simp
/-- `VectorField.transverseShiftPhiFun` equals the identity for `t₁ - (t₁ - t₀) / (16 * N) ≤ t`. -/
theorem transverseShiftPhiFun_eq_self_of_gt {m : ℕ} (i : Fin m)
    (B_cut D : EuclideanSpace ℝ (Fin m) → ℝ) {α t₀ t₁ : ℝ} (ht : t₀ < t₁) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (hs : t₁ - (t₁ - t₀) / (16 * N) ≤ t) (u : EuclideanSpace ℝ (Fin m)) :
    transverseShiftPhiFun i B_cut D α t₀ t₁ N (t, u) = (t, u) := by
  obtain ⟨hA, hC⟩ := Prod.ext_iff.1 (rectLoop_eq_zero_of_gt (α := α) ht hN hs)
  simp only [rectLoop_fst, rectLoop_snd] at hA hC
  rw [transverseShiftPhiFun_def, transverseShiftF_def, hA, hC]; simp
/-- `VectorField.transverseShiftPhiFun` equals the identity outside `tsupport B_cut` when
`tsupport D ⊆ tsupport B_cut`. -/
theorem transverseShiftPhiFun_eq_self_of_notMem {m : ℕ} (i : Fin m)
    {B_cut D : EuclideanSpace ℝ (Fin m) → ℝ} (hD_supp : tsupport D ⊆ tsupport B_cut)
    (α t₀ t₁ : ℝ) (N : ℕ) (t : ℝ) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∉ tsupport B_cut) :
    transverseShiftPhiFun i B_cut D α t₀ t₁ N (t, u) = (t, u) := by
  rw [transverseShiftPhiFun_def, transverseShiftF_def, image_eq_zero_of_notMem_tsupport hu,
    image_eq_zero_of_notMem_tsupport fun h ↦ hu (hD_supp h)]; simp
/-- `VectorField.transverseShiftF t` maps `coordBox lo hi` into itself. -/
theorem transverseShiftF_mapsTo_coordBox {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {B_cut D : EuclideanSpace ℝ (Fin m) → ℝ} (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D)
    (hB_supp : tsupport B_cut ⊆ coordBox lo hi) (hD_supp : tsupport D ⊆ tsupport B_cut)
    {α : ℝ} (t₀ t₁ : ℝ) (hα : 0 ≤ α) (N : ℕ)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (EuclideanSpace.single i (1 : ℝ))| < 1 / 4)
    (hD_bd : ∀ u, |fderiv ℝ D u (EuclideanSpace.single i (1 : ℝ))| < 1 / 4) (t : ℝ) :
    MapsTo (transverseShiftF i B_cut D α t₀ t₁ N t) (coordBox lo hi) (coordBox lo hi) := by
  intro u hu; rw [mem_coordBox_iff]; intro j
  by_cases hj : j = i
  · subst hj; let e := EuclideanSpace.single j (1 : ℝ)
    have hmono := strictMono_transverseShiftF_line j hB hD t₀ t₁ hα N hB_bd hD_bd t u
    have hout : ∀ s, s ≤ lo j ∨ hi j ≤ s → u + (s - u j) • e ∉ coordBox lo hi := fun s hs h ↦ by
      have := (mem_coordBox_iff lo hi _).1 h j
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
        mul_one, add_sub_cancel, e] at this
      rcases hs with h' | h' <;> linarith [this.1, this.2]
    have hui := (mem_coordBox_iff lo hi u).1 hu j
    have h1 := hmono hui.1; have h2 := hmono hui.2; dsimp only at h1 h2
    rw [transverseShiftF_eq_self_of_notMem j hB_supp hD_supp α t₀ t₁ N t
      (hout (lo j) (Or.inl le_rfl))] at h1
    rw [transverseShiftF_eq_self_of_notMem j hB_supp hD_supp α t₀ t₁ N t
      (hout (hi j) (Or.inr le_rfl))] at h2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
      mul_one, add_sub_cancel, sub_self, zero_smul, add_zero, e] at h1 h2
    exact ⟨h1, h2⟩
  · have hother : (transverseShiftF i B_cut D α t₀ t₁ N t u) j = u j := by
      rw [transverseShiftF_def]; simp [PiLp.add_apply, PiLp.smul_apply, hj]
    rw [hother]; exact (mem_coordBox_iff lo hi u).1 hu j
private theorem transverseRatio_contDiff_and_support {m : ℕ}
    {H : Euc m → ℝ} (hH : ContDiff ℝ ∞ H) (hH_cpt : HasCompactSupport H)
    {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N) (hH_bd : ∀ u, 2 * |H u| < (N : ℝ) * α) :
    ContDiff ℝ ∞ (transverseRatio H α N) ∧ HasCompactSupport (transverseRatio H α N) ∧
      (∀ u, (N : ℝ) * α / 2 < (N : ℝ) * α - H u) := by
  have hden_pos : ∀ u, (N : ℝ) * α / 2 < (N : ℝ) * α - H u := fun u ↦ by
    linarith [hH_bd u, le_abs_self (H u)]
  have hden_ne : ∀ u, (N : ℝ) * α - H u ≠ 0 := fun u ↦ by
    have hNa : 0 < (N : ℝ) * α := mul_pos (Nat.cast_pos.2 hN) hα; linarith [hden_pos u]
  refine ⟨hH.div (contDiff_const.sub hH) hden_ne, hH_cpt.mono fun v hv ↦ ?_, hden_pos⟩
  simp only [Function.mem_support, transverseRatio] at hv ⊢; intro hHv; apply hv; simp [hHv]
private theorem fderiv_transverseD_single {m : ℕ} (i : Fin m)
    {B_cut P : Euc m → ℝ} (hB : ContDiff ℝ ∞ B_cut) (hP : ContDiff ℝ ∞ P)
    (u : Euc m) :
    fderiv ℝ (fun v ↦ B_cut v * P v) u (stdBasis i) = B_cut u * fderiv ℝ P u (stdBasis i) +
        fderiv ℝ B_cut u (stdBasis i) * P u := by
  have hd := (hB.differentiable (by simp) u).hasFDerivAt.mul
    (hP.differentiable (by simp) u).hasFDerivAt
  rw [show (fun v ↦ B_cut v * P v) = B_cut * P from rfl, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring
private theorem rectLoop_quarter_C_integral {α t₀ t₁ : ℝ} {N : ℕ} (ht : t₀ < t₁) (hN : 0 < N)
    {k : ℕ} (hk : k < N) {D_u a_u : ℝ} (h1a : 1 / 2 < 1 + a_u)
    {G : ℝ → ℝ} (hG : ∀ c, HasDerivAt G (D_u / max (1 / 2) (1 + c * a_u)) c)
    {f_int : ℝ → ℝ} (hf_int : ∀ t, f_int t = (deriv (rectLoopA α t₀ t₁ N) t +
      deriv (rectLoopC t₀ t₁ N) t * D_u) / (1 + rectLoopC t₀ t₁ N t * a_u))
    (hf_cont : Continuous f_int) :
    (∫ t in lapPt t₀ t₁ N k 1..lapPt t₀ t₁ N k 2, f_int t = G 1 - G 0) ∧
    (∫ t in lapPt t₀ t₁ N k 3..lapPt t₀ t₁ N k 4, f_int t = G 0 - G 1) := by
  have hle : ∀ q : ℕ, lapPt t₀ t₁ N k q ≤ lapPt t₀ t₁ N k (q + 1) := fun q ↦ by
    simp only [lapPt_def]; gcongr; norm_num
  have hCy_gt : ∀ y ∈ Icc (0 : ℝ) 1, 1 / 2 < 1 + y * a_u := fun y hy ↦ by
    by_cases hy0 : y = 0
    · subst hy0; norm_num
    · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have hpos_sum : 0 < (1 - y) * (1 / 2) + y * (a_u + 1 / 2) := by nlinarith [hy.2, h1a, hy_pos]
      linarith
  have hq := rectLoop_quarter_eval (α := α) ht hN hk
  have hpt := rectLoop_at_lapPt (α := α) ht hN hk
  have q_int (q : ℕ) (hA0 : ∀ t ∈ Icc (lapPt t₀ t₁ N k q) (lapPt t₀ t₁ N k (q + 1)),
      deriv (rectLoopA α t₀ t₁ N) t = 0) :
      ∫ t in lapPt t₀ t₁ N k q..lapPt t₀ t₁ N k (q + 1), f_int t =
        G (rectLoopC t₀ t₁ N (lapPt t₀ t₁ N k (q + 1))) -
          G (rectLoopC t₀ t₁ N (lapPt t₀ t₁ N k q)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ G (rectLoopC t₀ t₁ N s))
      (f' := f_int) (fun t ht_mem ↦ ?_) (hf_cont.intervalIntegrable _ _)
    rw [uIcc_of_le (hle q)] at ht_mem
    have hg_eq : max (1 / 2 : ℝ) (1 + rectLoopC t₀ t₁ N t * a_u) = 1 + rectLoopC t₀ t₁ N t * a_u :=
      max_eq_right (hCy_gt _ (rectLoopC_mem_Icc t₀ t₁ N t)).le
    refine ((hG (rectLoopC t₀ t₁ N t)).comp t
      ((contDiff_rectLoopC t₀ t₁ N).differentiable (by simp) t).hasDerivAt).congr_deriv ?_
    rw [hf_int t, hA0 t ht_mem, hg_eq]; ring
  refine ⟨?_, ?_⟩
  · simpa only [hpt.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.1] using
      q_int 1 fun t ht_mem ↦ (hq.2.1 t ht_mem).2
  · simpa only [hpt.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2] using
      q_int 3 fun t ht_mem ↦ (hq.2.2.2 t ht_mem).2
private def transverseIntegrand {m : ℕ} (i : Fin m) (B_cut D : Euc m → ℝ) (α t₀ t₁ : ℝ) (N : ℕ)
    (p : ℝ × Euc m) : ℝ :=
  deriv (fun s ↦ (transverseShiftF i B_cut D α t₀ t₁ N s p.2) i) p.1 /
    fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N p.1 v) i) p.2 (stdBasis i)
private theorem rectLoop_deriv_eq_zero_of_lt {α t₀ t₁ : ℝ} {N : ℕ} (ht : t₀ < t₁) (hN : 0 < N)
    {t : ℝ} (ht_lt : t < t₀ + (t₁ - t₀) / (16 * N)) :
    deriv (rectLoopA α t₀ t₁ N) t = 0 ∧ deriv (rectLoopC t₀ t₁ N) t = 0 := by
  have hA : rectLoopA α t₀ t₁ N =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (Iio_mem_nhds ht_lt) fun s hs ↦ by
      simpa [rectLoop_fst] using congrArg Prod.fst (rectLoop_eq_zero_of_lt (α := α) ht hN hs.le)
  have hC : rectLoopC t₀ t₁ N =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (Iio_mem_nhds ht_lt) fun s hs ↦ by
      simpa [rectLoop_snd] using congrArg Prod.snd (rectLoop_eq_zero_of_lt (α := α) ht hN hs.le)
  exact ⟨by rw [hA.deriv_eq, deriv_const], by rw [hC.deriv_eq, deriv_const]⟩
private theorem rectLoop_deriv_eq_zero_of_gt {α t₀ t₁ : ℝ} {N : ℕ} (ht : t₀ < t₁) (hN : 0 < N)
    {t : ℝ} (ht_gt : t > t₁ - (t₁ - t₀) / (16 * N)) :
    deriv (rectLoopA α t₀ t₁ N) t = 0 ∧ deriv (rectLoopC t₀ t₁ N) t = 0 := by
  have hA : rectLoopA α t₀ t₁ N =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (Ioi_mem_nhds ht_gt) fun s hs ↦ by
      simpa [rectLoop_fst] using congrArg Prod.fst (rectLoop_eq_zero_of_gt (α := α) ht hN hs.le)
  have hC : rectLoopC t₀ t₁ N =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (Ioi_mem_nhds ht_gt) fun s hs ↦ by
      simpa [rectLoop_snd] using congrArg Prod.snd (rectLoop_eq_zero_of_gt (α := α) ht hN hs.le)
  exact ⟨by rw [hA.deriv_eq, deriv_const], by rw [hC.deriv_eq, deriv_const]⟩
private theorem transverseIntegrand_contDiff_and_compactSupport {m : ℕ} (i : Fin m)
    {B_cut D : Euc m → ℝ} (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D)
    (hB_cpt : HasCompactSupport B_cut) (hD_supp : tsupport D ⊆ tsupport B_cut)
    {α t₀ t₁ : ℝ} (hα : 0 ≤ α) (ht : t₀ < t₁) {N : ℕ} (hN : 0 < N)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (stdBasis i)| < 1 / 4)
    (hD_bd : ∀ u, |fderiv ℝ D u (stdBasis i)| < 1 / 4) :
    ContDiff ℝ ∞ (transverseIntegrand i B_cut D α t₀ t₁ N) ∧
      HasCompactSupport (transverseIntegrand i B_cut D α t₀ t₁ N) := by
  let e := stdBasis i; have hint_eq : transverseIntegrand i B_cut D α t₀ t₁ N = fun p ↦
      (deriv (rectLoopA α t₀ t₁ N) p.1 * B_cut p.2 + deriv (rectLoopC t₀ t₁ N) p.1 * D p.2) /
        (1 + rectLoopA α t₀ t₁ N p.1 * fderiv ℝ B_cut p.2 e +
          rectLoopC t₀ t₁ N p.1 * fderiv ℝ D p.2 e) := by
    ext p; dsimp [transverseIntegrand]; rw [deriv_transverseShiftF_t i α t₀ t₁ N p.1 p.2,
      fderiv_transverseShiftF_single i hB hD α t₀ t₁ N p.1 p.2]
  have hden_pos : ∀ p : ℝ × Euc m, 1 / 2 < 1 + rectLoopA α t₀ t₁ N p.1 * fderiv ℝ B_cut p.2 e +
        rectLoopC t₀ t₁ N p.1 * fderiv ℝ D p.2 e := fun p ↦ by
    have := fderiv_transverseShiftF_single_gt_half i hB hD t₀ t₁ hα N hB_bd hD_bd p.1 p.2
    rwa [fderiv_transverseShiftF_single i hB hD α t₀ t₁ N p.1 p.2] at this
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := t₀) (b := t₁)).prod hB_cpt) ?_⟩
  · rw [hint_eq]
    have hA_d := (contDiff_infty_iff_deriv.1 (contDiff_rectLoopA α t₀ t₁ N)).2
    have hC_d := (contDiff_infty_iff_deriv.1 (contDiff_rectLoopC t₀ t₁ N)).2
    have hB_fd : ContDiff ℝ ∞ fun u ↦ fderiv ℝ B_cut u e :=
      (hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hD_fd : ContDiff ℝ ∞ fun u ↦ fderiv ℝ D u e :=
      (hD.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (((hA_d.comp contDiff_fst).mul (hB.comp contDiff_snd)).add
      ((hC_d.comp contDiff_fst).mul (hD.comp contDiff_snd))).div
      ((contDiff_const.add (((contDiff_rectLoopA α t₀ t₁ N).comp contDiff_fst).mul
        (hB_fd.comp contDiff_snd))).add
        (((contDiff_rectLoopC t₀ t₁ N).comp contDiff_fst).mul (hD_fd.comp contDiff_snd)))
      fun p ↦ by linarith [hden_pos p]
  · intro ⟨t, u⟩ hmem; rw [hint_eq, Function.mem_support] at hmem
    have hδ : 0 < (t₁ - t₀) / (16 * N) := div_pos (sub_pos.2 ht) (by positivity)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hlt; push Not at hlt
      obtain ⟨hA0, hC0⟩ := rectLoop_deriv_eq_zero_of_lt (α := α) ht hN (hlt.trans (by linarith))
      exact hmem (by simp [hA0, hC0])
    · by_contra hgt; push Not at hgt
      obtain ⟨hA0, hC0⟩ := rectLoop_deriv_eq_zero_of_gt (α := α) ht hN
        ((by linarith : t₁ - (t₁ - t₀) / (16 * N) < t₁).trans hgt)
      exact hmem (by simp [hA0, hC0])
    · by_contra huB; exact hmem (by simp [image_eq_zero_of_notMem_tsupport huB,
        image_eq_zero_of_notMem_tsupport fun h ↦ huB (hD_supp h)])
/-- **Closed-loop integral identity (Equation (3.1))**: integrating `(∂_t F_i) / (∂_{u_i} F_i)`
over `[t₀, t₁]` equals `H(u) = -K(u)` at every point `u`. -/
theorem transverseShift_loop_integral {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {B_cut K : EuclideanSpace ℝ (Fin m) → ℝ} (hB : ContDiff ℝ ∞ B_cut) (hK : ContDiff ℝ ∞ K)
    (hB_supp : tsupport B_cut ⊆ coordBox lo hi) (hB_one : tsupport K ⊆ interior (B_cut ⁻¹' {1}))
    {α t₀ t₁ : ℝ} (hα : 0 < α) (ht : t₀ < t₁) {N : ℕ} (hN : 0 < N)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (EuclideanSpace.single i (1 : ℝ))| < 1 / 4)
    (hN_bd : ∀ u, 2 * |K u| < (N : ℝ) * α)
    (hD_bd : ∀ u, |fderiv ℝ (fun v ↦ B_cut v * transversePot i (lo i) (transverseRatio (-K) α N) v)
      u (EuclideanSpace.single i (1 : ℝ))| < 1 / 4)
    (u : EuclideanSpace ℝ (Fin m)) : (∫ t in t₀..t₁, deriv (fun s ↦ (transverseShiftF i B_cut
        (fun v ↦ B_cut v * transversePot i (lo i) (transverseRatio (-K) α N) v)
        α t₀ t₁ N s u) i) t /
      fderiv ℝ (fun v ↦ (transverseShiftF i B_cut
        (fun v ↦ B_cut v * transversePot i (lo i) (transverseRatio (-K) α N) v)
        α t₀ t₁ N t v) i) u (EuclideanSpace.single i (1 : ℝ))) = -K u := by
  let H : Euc m → ℝ := -K; let a : Euc m → ℝ := transverseRatio H α N
  let P : Euc m → ℝ := transversePot i (lo i) a; let D : Euc m → ℝ := fun v ↦ B_cut v * P v
  let A := rectLoopA α t₀ t₁ N; let C := rectLoopC t₀ t₁ N; let e := stdBasis i
  have hK_cpt : HasCompactSupport K :=
    hasCompactSupport_of_tsupport_subset_coordBox (hB_one.trans (interior_subset.trans fun v hv ↦ by
      by_contra h
      have hB0 : B_cut v = 0 := image_eq_zero_of_notMem_tsupport fun hb ↦ h (hB_supp hb)
      rw [mem_preimage, mem_singleton_iff] at hv; linarith))
  have hB_cpt : HasCompactSupport B_cut := hasCompactSupport_of_tsupport_subset_coordBox hB_supp
  have hH_bd : ∀ v, 2 * |H v| < (N : ℝ) * α := fun v ↦ by
    simpa only [H, Pi.neg_apply, abs_neg] using hN_bd v
  obtain ⟨ha_cont, ha_cpt, hden_pos⟩ :=
    transverseRatio_contDiff_and_support (H := H) hK.neg hK_cpt.neg hα hN hH_bd
  have hP_cont : ContDiff ℝ ∞ P := contDiff_transversePot i (lo i) ha_cont ha_cpt
  have hD_cont : ContDiff ℝ ∞ D := hB.mul hP_cont
  have hdD : fderiv ℝ D u e = B_cut u * a u + fderiv ℝ B_cut u e * P u := by
    rw [show D = fun v ↦ B_cut v * P v from rfl, fderiv_transverseD_single i hB hP_cont u,
      show P = transversePot i (lo i) a from rfl,
      fderiv_transversePot_single i (lo i) ha_cont ha_cpt u]
  have hnum (t : ℝ) : deriv (fun s ↦ (transverseShiftF i B_cut D α t₀ t₁ N s u) i) t =
      deriv A t * B_cut u + deriv C t * D u := deriv_transverseShiftF_t i α t₀ t₁ N t u
  have hden (t : ℝ) : fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N t v) i) u e =
      1 + A t * fderiv ℝ B_cut u e + C t * fderiv ℝ D u e :=
    fderiv_transverseShiftF_single i hB hD_cont α t₀ t₁ N t u
  have hden_gt (t : ℝ) :
      1 / 2 < fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N t v) i) u e :=
    fderiv_transverseShiftF_single_gt_half i hB hD_cont t₀ t₁ hα.le N hB_bd hD_bd t u
  have hdA_cont : Continuous (deriv A) := (contDiff_rectLoopA α t₀ t₁ N).continuous_deriv (by simp)
  let f_int : ℝ → ℝ := fun t ↦ transverseIntegrand i B_cut D α t₀ t₁ N (t, u)
  have hf_cont : Continuous f_int :=
    ((transverseIntegrand_contDiff_and_compactSupport i hB hD_cont hB_cpt
      tsupport_mul_subset_left hα.le ht hN hB_bd hD_bd).1).continuous.comp
      (continuous_id.prodMk continuous_const)
  change (∫ t in t₀..t₁, f_int t) = H u
  by_cases hHu : H u = 0
  · have hau : a u = 0 := by simp [a, transverseRatio, hHu]
    have hdDu : fderiv ℝ D u e = fderiv ℝ B_cut u e * P u := by rw [hdD, hau, mul_zero, zero_add]
    let z : ℝ → ℝ := fun t ↦ A t + C t * P u; let b' := fderiv ℝ B_cut u e
    have hdenom_cont : Continuous fun w ↦ B_cut u / max (1 / 2) (1 + b' * w) :=
      continuous_const.div
        (continuous_const.max (continuous_const.add (continuous_const.mul continuous_id)))
        fun w ↦ by linarith [le_max_left (1 / 2 : ℝ) (1 + b' * w)]
    let Ψ : ℝ → ℝ := fun y ↦ ∫ w in (0 : ℝ)..y, B_cut u / max (1 / 2) (1 + b' * w)
    have hcomp_deriv (t : ℝ) : HasDerivAt (fun s ↦ Ψ (z s)) (f_int t) t := by
      have hz : HasDerivAt z (deriv A t + deriv C t * P u) t :=
        ((contDiff_rectLoopA α t₀ t₁ N).differentiable (by simp) t).hasDerivAt.add
          (((contDiff_rectLoopC t₀ t₁ N).differentiable (by simp) t).hasDerivAt.mul_const (P u))
      have hpos : 1 / 2 < 1 + b' * z t := by
        have := hden_gt t; rw [hden t, hdDu] at this; simpa only [z, b'] using by linarith
      have hf_t : f_int t = (deriv A t * B_cut u + deriv C t * D u) /
          (1 + A t * b' + C t * (b' * P u)) := by
        dsimp [f_int, transverseIntegrand]; rw [hnum t, hden t, hdDu]
      refine ((hdenom_cont.integral_hasStrictDerivAt 0 (z t)).hasDerivAt.comp t hz).congr_deriv ?_
      rw [max_eq_right hpos.le, hf_t]; dsimp [D, z]; ring
    have h0 := rectLoop_eq_zero_of_lt (α := α) ht hN (t := t₀)
      (by linarith [div_pos (sub_pos.2 ht) (by positivity : (0 : ℝ) < 16 * N)])
    have h1 := rectLoop_eq_zero_of_gt (α := α) ht hN (t := t₁)
      (by linarith [div_pos (sub_pos.2 ht) (by positivity : (0 : ℝ) < 16 * N)])
    have hz0 : z t₀ = 0 := by
      dsimp [z, A, C]
      rw [show rectLoopA α t₀ t₁ N t₀ = 0 by simpa [rectLoop_fst] using congrArg Prod.fst h0,
        show rectLoopC t₀ t₁ N t₀ = 0 by simpa [rectLoop_snd] using congrArg Prod.snd h0]; ring
    have hz1 : z t₁ = 0 := by
      dsimp [z, A, C]
      rw [show rectLoopA α t₀ t₁ N t₁ = 0 by simpa [rectLoop_fst] using congrArg Prod.fst h1,
        show rectLoopC t₀ t₁ N t₁ = 0 by simpa [rectLoop_snd] using congrArg Prod.snd h1]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Ψ (z s)) (f' := f_int)
      (fun t _ ↦ hcomp_deriv t) (hf_cont.intervalIntegrable _ _), hz0, hz1, sub_self, hHu]
  · have huK : u ∈ tsupport K := subset_tsupport K fun hKu ↦ hHu (by simp [H, hKu])
    have hevB : B_cut =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
      eventually_of_mem (isOpen_interior.mem_nhds (hB_one huK)) fun v hv ↦ interior_subset hv
    have hBu : B_cut u = 1 := hevB.eq_of_nhds
    have hdBu_e : fderiv ℝ B_cut u e = 0 := by rw [hevB.fderiv_eq, fderiv_const_apply]; simp
    have hdDu : fderiv ℝ D u e = a u := by rw [hdD, hBu, hdBu_e, one_mul, zero_mul, add_zero]
    have hNa : 0 < (N : ℝ) * α := mul_pos (Nat.cast_pos.2 hN) hα
    have hden_pos_u : (N : ℝ) * α / 2 < (N : ℝ) * α - H u := hden_pos u
    have hden_ne_u : (N : ℝ) * α - H u ≠ 0 := by linarith
    have h1a_gt : 1 / 2 < 1 + a u := by
      have hsub : (N : ℝ) * α - H u ≤ (3 / 2) * ((N : ℝ) * α) := by
        linarith [neg_abs_le (H u), hH_bd u]
      have hdiv : 2 / 3 ≤ ((N : ℝ) * α) / ((N : ℝ) * α - H u) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have heq : 1 + a u = ((N : ℝ) * α) / ((N : ℝ) * α - H u) := by
        dsimp [a]; rw [transverseRatio_def]; field_simp [hden_ne_u]; ring
      linarith
    have hg_cont : Continuous fun y ↦ D u / max (1 / 2) (1 + y * a u) := continuous_const.div
        (continuous_const.max (continuous_const.add (continuous_id.mul continuous_const)))
        fun y ↦ by linarith [le_max_left (1 / 2 : ℝ) (1 + y * a u)]
    let G : ℝ → ℝ := fun c ↦ ∫ y in (0 : ℝ)..c, D u / max (1 / 2) (1 + y * a u)
    have hf_simp (t : ℝ) : f_int t = (deriv A t + deriv C t * D u) / (1 + C t * a u) := by
      dsimp [f_int, transverseIntegrand]; rw [hnum t, hden t, hBu, hdBu_e, hdDu]; ring
    have h_lap (k : ℕ) (hk : k < N) :
        ∫ t in lapPt t₀ t₁ N k 0..lapPt t₀ t₁ N k 4, f_int t = H u / N := by
      have hle : ∀ q : ℕ, lapPt t₀ t₁ N k q ≤ lapPt t₀ t₁ N k (q + 1) := fun q ↦ by
        simp only [lapPt_def]; gcongr; norm_num
      have hiq (q : ℕ) : IntervalIntegrable f_int volume (lapPt t₀ t₁ N k q)
          (lapPt t₀ t₁ N k (q + 1)) := hf_cont.intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals ((hiq 0).trans (hiq 1))
          ((hiq 2).trans (hiq 3)),
        ← intervalIntegral.integral_add_adjacent_intervals (hiq 0) (hiq 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hiq 2) (hiq 3)]
      have hq := rectLoop_quarter_eval (α := α) ht hN hk
      have hpt := rectLoop_at_lapPt (α := α) ht hN hk
      have hq0 : ∫ t in lapPt t₀ t₁ N k 0..lapPt t₀ t₁ N k 1, f_int t = α := by
        have hcon : ∫ t in lapPt t₀ t₁ N k 0..lapPt t₀ t₁ N k 1, f_int t =
            ∫ t in lapPt t₀ t₁ N k 0..lapPt t₀ t₁ N k 1, deriv A t :=
          intervalIntegral.integral_congr fun t ht_mem ↦ by
            rw [uIcc_of_le (hle 0)] at ht_mem; obtain ⟨hC0, hdC0⟩ := hq.1 t ht_mem
            rw [hf_simp t, show C t = rectLoopC t₀ t₁ N t from rfl, hC0, hdC0]; simp
        rw [hcon, intervalIntegral.integral_deriv_eq_sub
          (fun t _ ↦ (contDiff_rectLoopA α t₀ t₁ N).differentiable (by simp) t)
          (hdA_cont.intervalIntegrable _ _), hpt.1, hpt.2.1, sub_zero]
      have hq2 : ∫ t in lapPt t₀ t₁ N k 2..lapPt t₀ t₁ N k 3, f_int t = -α / (1 + a u) := by
        have hcon : ∫ t in lapPt t₀ t₁ N k 2..lapPt t₀ t₁ N k 3, f_int t =
            ∫ t in lapPt t₀ t₁ N k 2..lapPt t₀ t₁ N k 3, (1 + a u)⁻¹ * deriv A t :=
          intervalIntegral.integral_congr fun t ht_mem ↦ by
            rw [uIcc_of_le (hle 2)] at ht_mem; obtain ⟨hC1, hdC0⟩ := hq.2.2.1 t ht_mem
            rw [hf_simp t, show C t = rectLoopC t₀ t₁ N t from rfl, hC1, hdC0]; ring
        rw [hcon, intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
            (fun t _ ↦ (contDiff_rectLoopA α t₀ t₁ N).differentiable (by simp) t)
            (hdA_cont.intervalIntegrable _ _), hpt.2.2.1, hpt.2.2.2.1]; ring
      obtain ⟨hq1, hq3⟩ := rectLoop_quarter_C_integral ht hN hk h1a_gt
        (fun c ↦ (hg_cont.integral_hasStrictDerivAt 0 c).hasDerivAt) hf_simp hf_cont
      rw [hq0, hq1, hq2, hq3]
      have h1a_ne : 1 + a u ≠ 0 := by linarith
      have hNr_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
      have hden_ne_u' : α * ↑N - H u ≠ 0 := by rw [mul_comm]; exact hden_ne_u
      have h_alg : α + (G 1 - G 0) + (-α / (1 + a u) + (G 0 - G 1)) =
          α * a u / (1 + a u) := by field_simp [h1a_ne]; ring
      rw [h_alg]; dsimp [a]; rw [transverseRatio_def]
      field_simp [hden_ne_u', h1a_ne, hNr_ne]; ring
    have hsum_step : ∀ n ≤ N, ∫ t in t₀..lapPt t₀ t₁ N n 0, f_int t = (n : ℝ) * (H u / N) := by
      intro n hn; induction n with
      | zero => simp [lapPt_def]
      | succ n ih =>
        have h4 : lapPt t₀ t₁ N n 4 = lapPt t₀ t₁ N (n + 1) 0 := by simp [lapPt_def]
        have hsplit : ∫ t in t₀..lapPt t₀ t₁ N (n + 1) 0, f_int t =
            (∫ t in t₀..lapPt t₀ t₁ N n 0, f_int t) +
              ∫ t in lapPt t₀ t₁ N n 0..lapPt t₀ t₁ N n 4, f_int t := by
          rw [← h4]; exact (intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
        rw [hsplit, ih (Nat.le_of_succ_le hn), h_lap n hn]; push_cast; ring
    have htot := hsum_step N le_rfl
    have hN0 : lapPt t₀ t₁ N N 0 = t₁ := by
      have hNr : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'; simp [lapPt_def]; field_simp; ring
    rw [hN0] at htot; rw [htot, mul_div_cancel₀ _ (Nat.cast_pos.2 hN).ne']

/-! ### Exact transverse shift (Lemma 3.1) -/
private theorem exists_transverseShift_coeffs {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {K : Euc m → ℝ} (hK : ContDiff ℝ ∞ K)
    (hK_supp : tsupport K ⊆ coordBox lo hi) :
    ∃ (B_cut : Euc m → ℝ) (α : ℝ) (N : ℕ),
      ContDiff ℝ ∞ B_cut ∧ tsupport K ⊆ interior (B_cut ⁻¹' {1}) ∧
      HasCompactSupport B_cut ∧ tsupport B_cut ⊆ coordBox lo hi ∧ 0 < α ∧ 0 < N ∧
      (∀ u, α * |fderiv ℝ B_cut u (stdBasis i)| < 1 / 4) ∧
      (∀ u, 2 * |K u| < (N : ℝ) * α) ∧
      ContDiff ℝ ∞ (fun v ↦ B_cut v * transversePot i (lo i) (transverseRatio (-K) α N) v) ∧
      (tsupport (fun v ↦ B_cut v * transversePot i (lo i) (transverseRatio (-K) α N) v) ⊆
        tsupport B_cut) ∧
      (∀ u, |fderiv ℝ (fun v ↦ B_cut v * transversePot i (lo i) (transverseRatio (-K) α N) v) u
        (stdBasis i)| < 1 / 4) := by
  let E := Euc m; let e : E := stdBasis i
  have hK_cpt : HasCompactSupport K := hasCompactSupport_of_tsupport_subset_coordBox hK_supp
  obtain ⟨B_cut, hB_smooth, hB_range, hB_one, hB_cpt, hB_supp⟩ :=
    hK_cpt.exists_contDiff_cutoff (isOpen_coordBox lo hi) hK_supp
  obtain ⟨M_dB0, hM_dB0⟩ := ((hB_smooth.continuous_fderiv (by simp)).clm_apply
      continuous_const).bounded_above_of_compact_support
      ((hB_cpt.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L e) rfl)
  let M_dB : ℝ := max M_dB0 0; have hM_dB_nonneg : 0 ≤ M_dB := le_max_right _ _
  have hM_dB_bd : ∀ u, |fderiv ℝ B_cut u e| ≤ M_dB := fun u ↦ by
    simpa only [Real.norm_eq_abs] using (hM_dB0 u).trans (le_max_left _ _)
  let α : ℝ := 1 / (8 * (M_dB + 1)); have hα : 0 < α := by positivity
  have hB_bd : ∀ u, α * |fderiv ℝ B_cut u e| < 1 / 4 := fun u ↦ by
    have h1 : α * |fderiv ℝ B_cut u e| ≤ M_dB / (8 * (M_dB + 1)) := by
      calc α * |fderiv ℝ B_cut u e| ≤ α * M_dB := mul_le_mul_of_nonneg_left (hM_dB_bd u) hα.le
        _ = M_dB / (8 * (M_dB + 1)) := by simp only [α]; ring
    exact h1.trans_lt (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  let H : E → ℝ := -K
  obtain ⟨M_H0, hM_H0⟩ := hK.continuous.bounded_above_of_compact_support hK_cpt
  let M_H : ℝ := max M_H0 0; have hM_H_nonneg : 0 ≤ M_H := le_max_right _ _
  have hM_H_bd : ∀ u, |H u| ≤ M_H := fun u ↦ by
    simpa only [H, Pi.neg_apply, abs_neg, Real.norm_eq_abs] using (hM_H0 u).trans (le_max_left _ _)
  let len : ℝ := max (hi i - lo i) 0; have hlen_nonneg : 0 ≤ len := le_max_right _ _
  let C_N : ℝ := max (2 * M_H / α) (8 * (M_dB * len + 1) * M_H / α) + 1
  obtain ⟨N, hNC⟩ := exists_nat_gt C_N
  have hC_ge_one : 1 ≤ C_N :=
    le_add_of_nonneg_of_le ((div_nonneg (by positivity) hα.le).trans (le_max_left _ _)) le_rfl
  have hN : 0 < N := by exact_mod_cast zero_lt_one.trans (hC_ge_one.trans_lt hNC)
  have hN_bd : ∀ u, 2 * |K u| < (N : ℝ) * α := fun u ↦ by
    have hle1 : 2 * M_H / α ≤ C_N := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    have h1 : 2 * M_H < (N : ℝ) * α := (div_lt_iff₀ hα).1 (hle1.trans_lt hNC)
    have h2 := hM_H_bd u; simp only [H, Pi.neg_apply, abs_neg] at h2; linarith
  have hN_gt2 : (M_dB * len + 1) * (2 * M_H / ((N : ℝ) * α)) < 1 / 4 := by
    have hle_max : 8 * (M_dB * len + 1) * M_H / α ≤ C_N :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hNa : 0 < (N : ℝ) * α := mul_pos (Nat.cast_pos.2 hN) hα
    have h2 := (div_lt_iff₀ hα).1 (hle_max.trans_lt hNC)
    rw [← mul_div_assoc, div_lt_div_iff₀ hNa (by norm_num)]; linarith
  let a : E → ℝ := transverseRatio H α N; let P : E → ℝ := transversePot i (lo i) a
  let D : E → ℝ := fun u ↦ B_cut u * P u
  obtain ⟨ha_cont, ha_cpt, hden_pos⟩ := transverseRatio_contDiff_and_support (H := H) hK.neg
    hK_cpt.neg hα hN (fun u ↦ by simpa only [H, Pi.neg_apply, abs_neg] using hN_bd u)
  have ha_bd : ∀ u, |a u| ≤ 2 * M_H / ((N : ℝ) * α) := fun u ↦ by
    have hNa : 0 < (N : ℝ) * α := mul_pos (Nat.cast_pos.2 hN) hα
    have hden_pos' : 0 < (N : ℝ) * α - H u := by linarith [hden_pos u]
    dsimp [a]
    rw [transverseRatio_def, abs_div, abs_of_pos hden_pos', div_le_div_iff₀ hden_pos' hNa]
    have h1 : |H u| * ((N : ℝ) * α) ≤ M_H * ((N : ℝ) * α) :=
      mul_le_mul_of_nonneg_right (hM_H_bd u) hNa.le
    have h2 : 2 * M_H * ((N : ℝ) * α / 2) ≤ 2 * M_H * ((N : ℝ) * α - H u) :=
      mul_le_mul_of_nonneg_left (hden_pos u).le (by positivity)
    linarith
  have hP_cont : ContDiff ℝ ∞ P := contDiff_transversePot i (lo i) ha_cont ha_cpt
  have hD_cont : ContDiff ℝ ∞ D := hB_smooth.mul hP_cont
  have hD_supp : tsupport D ⊆ tsupport B_cut := tsupport_mul_subset_left
  have hD_bd : ∀ u, |fderiv ℝ D u e| < 1 / 4 := fun u ↦ by
    by_cases hu : u ∈ coordBox lo hi
    · have hdD : fderiv ℝ D u e = B_cut u * a u + fderiv ℝ B_cut u e * P u := by
        rw [show D = fun v ↦ B_cut v * P v from rfl,
          fderiv_transverseD_single i hB_smooth hP_cont u,
          show P = transversePot i (lo i) a from rfl,
          fderiv_transversePot_single i (lo i) ha_cont ha_cpt u]
      have haM_nonneg : 0 ≤ 2 * M_H / ((N : ℝ) * α) := by positivity
      have hBu_bd : |B_cut u| ≤ 1 := by
        have hmem := hB_range (mem_range_self u); exact abs_le.2 ⟨by linarith [hmem.1], hmem.2⟩
      have hPu_bd : |P u| ≤ len * (2 * M_H / ((N : ℝ) * α)) :=
        (abs_transversePot_le (i := i) haM_nonneg ha_bd hu).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) haM_nonneg)
      calc |fderiv ℝ D u e| = |B_cut u * a u + fderiv ℝ B_cut u e * P u| := by rw [hdD]
        _ ≤ |B_cut u| * |a u| + |fderiv ℝ B_cut u e| * |P u| := by
            simpa only [abs_mul] using abs_add_le (B_cut u * a u) (fderiv ℝ B_cut u e * P u)
        _ ≤ 1 * (2 * M_H / ((N : ℝ) * α)) + M_dB * (len * (2 * M_H / ((N : ℝ) * α))) := by
            gcongr
            · exact ha_bd u
            · exact hM_dB_bd u
        _ = (M_dB * len + 1) * (2 * M_H / ((N : ℝ) * α)) := by ring
        _ < 1 / 4 := hN_gt2
    · have huD : u ∉ tsupport D := fun h ↦ hu (hB_supp (hD_supp h))
      have hev0 : D =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 huD
      rw [hev0.fderiv_eq, fderiv_const_apply]; simp
  exact ⟨B_cut, α, N, hB_smooth, hB_one, hB_cpt, hB_supp, hα, hN, hB_bd, hN_bd,
    hD_cont, hD_supp, hD_bd⟩
private theorem contDiff_transverseQ {m : ℕ} (i : Fin m)
    {B_cut D : Euc m → ℝ} (α t₀ t₁ : ℝ) (N : ℕ)
    (hint_contDiff : ContDiff ℝ ∞ (transverseIntegrand i B_cut D α t₀ t₁ N))
    (hint_cpt : HasCompactSupport (transverseIntegrand i B_cut D α t₀ t₁ N)) :
    ContDiff ℝ ∞ fun p : ℝ × Euc m ↦
      ∫ s in t₀..p.1, transverseIntegrand i B_cut D α t₀ t₁ N (s, p.2) := by
  let E := Euc m; let integrand := transverseIntegrand i B_cut D α t₀ t₁ N
  let L : ℝ → (ℝ × E) →L[ℝ] (ℝ × E) := fun τ ↦ ContinuousLinearMap.id ℝ (ℝ × E) +
      (ContinuousLinearMap.inl ℝ ℝ E).comp ((τ - 1) • ContinuousLinearMap.fst ℝ ℝ E)
  let b : ℝ → ℝ × E := fun τ ↦ ((1 - τ) * t₀, 0)
  have hLcont : Continuous L := continuous_const.add
    (continuous_const.clm_comp ((continuous_id.sub continuous_const).smul continuous_const))
  have hbcont : Continuous b := (((continuous_const (y := (1 : ℝ))).sub continuous_id).mul
      (continuous_const (y := t₀))).prodMk (continuous_const (y := (0 : E)))
  have hLbound : ∀ τ ∈ Icc (0 : ℝ) 1, ‖L τ‖ ≤ 1 := fun τ hτ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ⟨t, u⟩ ↦ ?_
    have hτabs : |τ| ≤ 1 := abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩
    have hLtu : L τ (t, u) = (τ * t, u) := by ext <;> simp [L]; ring
    rw [hLtu]; simp only [Prod.norm_def, Real.norm_eq_abs, one_mul, max_le_iff]
    exact ⟨(abs_mul τ t).symm ▸ (mul_le_of_le_one_left (abs_nonneg t) hτabs).trans
        (le_max_left _ _), le_max_right _ _⟩
  have hint_aff := contDiff_integral_affine hint_contDiff hint_cpt hLcont hLbound hbcont
  have heq : (fun p : ℝ × E ↦ ∫ s in t₀..p.1, integrand (s, p.2)) =
      fun p : ℝ × E ↦ (p.1 - t₀) * ∫ τ in (0 : ℝ)..1, integrand (L τ p + b τ) := by
    ext ⟨t, u⟩; have hsub : (fun τ : ℝ ↦ integrand (L τ (t, u) + b τ)) =
        fun τ : ℝ ↦ integrand (t₀ + (t - t₀) * τ, u) := by
      ext τ; congr 1; ext <;> simp [L, b]; ring
    rw [hsub]; simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
        (f := fun s ↦ integrand (s, u)) (t - t₀) t₀).symm
  rw [heq]; exact (contDiff_fst.sub contDiff_const).mul hint_aff
private theorem fderiv_transverseShift_bracket {m : ℕ} (i : Fin m) {B_cut D c R : Euc m → ℝ}
    {W : Euc m → Euc m}
    (hB : ContDiff ℝ ∞ B_cut) (hD : ContDiff ℝ ∞ D) {α t₀ t₁ : ℝ} (hα : 0 ≤ α) (N : ℕ)
    (hB_bd : ∀ u, α * |fderiv ℝ B_cut u (stdBasis i)| < 1 / 4)
    (hD_bd : ∀ u, |fderiv ℝ D u (stdBasis i)| < 1 / 4)
    (hint_contDiff : ContDiff ℝ ∞ (transverseIntegrand i B_cut D α t₀ t₁ N))
    {q : ℝ × Euc m}
    (hV₂_diff : DifferentiableAt ℝ (fun p : ℝ × Euc m ↦ (p.1 + c p.2,
          (R p.2 - ∫ s in t₀..p.1, transverseIntegrand i B_cut D α t₀ t₁ N (s, p.2)) •
            stdBasis i + W p.2)) q) :
    fderiv ℝ (transverseShiftPhiFun i B_cut D α t₀ t₁ N) q
      (fderiv ℝ (fun p : ℝ × Euc m ↦ (p.1 + c p.2,
          (R p.2 - ∫ s in t₀..p.1, transverseIntegrand i B_cut D α t₀ t₁ N (s, p.2)) •
            stdBasis i + W p.2)) q
        ((1 : ℝ), (0 : Euc m))) =
      ((1 : ℝ), (0 : Euc m)) := by
  let e : Euc m := stdBasis i; let integrand := transverseIntegrand i B_cut D α t₀ t₁ N
  let Q : ℝ → Euc m → ℝ := fun t u ↦ ∫ s in t₀..t, integrand (s, u)
  have hint_slice : Continuous fun r ↦ integrand (r, q.2) :=
    hint_contDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hQ_der : HasDerivAt (fun r ↦ Q r q.2) (integrand q) q.1 :=
    (hint_slice.integral_hasStrictDerivAt t₀ q.1).hasDerivAt
  have h1 : HasDerivAt (fun r : ℝ ↦ r + c q.2) 1 q.1 := by
    simpa using (hasDerivAt_id q.1).add_const (c q.2)
  have h2 : HasDerivAt (fun r : ℝ ↦ (R q.2 - Q r q.2) • e + W q.2) (-integrand q • e) q.1 := by
    simpa using ((hQ_der.const_sub (R q.2)).smul_const e).add_const (W q.2)
  have hline : HasDerivAt (fun r : ℝ ↦ (r, q.2)) ((1 : ℝ), (0 : Euc m)) q.1 :=
    HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2)
  have hfV₂ := (hV₂_diff.hasFDerivAt.comp_hasDerivAt q.1 hline).unique (HasDerivAt.prodMk h1 h2)
  rw [hfV₂]
  let g : ℝ × Euc m → ℝ :=
    fun x ↦ rectLoopA α t₀ t₁ N x.1 * B_cut x.2 + rectLoopC t₀ t₁ N x.1 * D x.2
  have hg_smooth : ContDiff ℝ ∞ g :=
    (((contDiff_rectLoopA α t₀ t₁ N).comp contDiff_fst).mul (hB.comp contDiff_snd)).add
      (((contDiff_rectLoopC t₀ t₁ N).comp contDiff_fst).mul (hD.comp contDiff_snd))
  have hΦ_eq : transverseShiftPhiFun i B_cut D α t₀ t₁ N = fun x ↦ (x.1, x.2 + g x • e) := by
    ext x <;> simp [transverseShiftPhiFun_def, transverseShiftF_def, g, e]
  have hd := hasFDerivAt_fst.prodMk
    (hasFDerivAt_snd.add ((hg_smooth.differentiable (by simp) q).hasFDerivAt.smul_const e))
  have hΦ_deriv : fderiv ℝ (transverseShiftPhiFun i B_cut D α t₀ t₁ N) q (1, -integrand q • e) =
      (1, -integrand q • e + fderiv ℝ g q (1, -integrand q • e) • e) := by
    rw [hΦ_eq]; exact congrArg (fun L ↦ L (1, -integrand q • e)) hd.fderiv
  rw [hΦ_deriv]
  have hgf1 := (((contDiff_rectLoopA α t₀ t₁ N).differentiable (by simp) q.1).hasDerivAt
    |>.hasFDerivAt.comp q hasFDerivAt_fst).mul
    ((hB.differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd)
  have hgf := hgf1.add ((((contDiff_rectLoopC t₀ t₁ N).differentiable (by simp) q.1).hasDerivAt
    |>.hasFDerivAt.comp q hasFDerivAt_fst).mul
    ((hD.differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd))
  have hg_eq : g = ((rectLoopA α t₀ t₁ N ∘ Prod.fst) * (B_cut ∘ Prod.snd)) +
      ((rectLoopC t₀ t₁ N ∘ Prod.fst) * (D ∘ Prod.snd)) := rfl
  have hg_t : fderiv ℝ g q ((1 : ℝ), (0 : Euc m)) =
      deriv (fun s ↦ (transverseShiftF i B_cut D α t₀ t₁ N s q.2) i) q.1 := by
    rw [hg_eq, hgf.fderiv, deriv_transverseShiftF_t i α t₀ t₁ N q.1 q.2]
    simp; ring
  have hg_u : fderiv ℝ g q (0, e) =
      fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N q.1 v) i) q.2 e - 1 := by
    rw [hg_eq, hgf.fderiv, fderiv_transverseShiftF_single i hB hD α t₀ t₁ N q.1 q.2]
    simp [e, stdBasis]; ring
  have hsplit : (1, -integrand q • e) =
      ((1 : ℝ), (0 : Euc m)) + (-integrand q) • (0, e) := by ext <;> simp
  have hden_ne_q :
      fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N q.1 v) i) q.2 e ≠ 0 := by
    linarith [fderiv_transverseShiftF_single_gt_half i hB hD t₀ t₁ hα N hB_bd hD_bd q.1 q.2]
  have hcoeff : -integrand q + fderiv ℝ g q (1, -integrand q • e) = 0 := by
    rw [hsplit, map_add, map_smul, smul_eq_mul, hg_t, hg_u]; dsimp [integrand, transverseIntegrand]
    change -(deriv (fun s ↦ (transverseShiftF i B_cut D α t₀ t₁ N s q.2) i) q.1 /
        fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N q.1 v) i) q.2 e) +
      (deriv (fun s ↦ (transverseShiftF i B_cut D α t₀ t₁ N s q.2) i) q.1 +
        -(deriv (fun s ↦ (transverseShiftF i B_cut D α t₀ t₁ N s q.2) i) q.1 /
          fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N q.1 v) i) q.2 e) *
          (fderiv ℝ (fun v ↦ (transverseShiftF i B_cut D α t₀ t₁ N q.1 v) i) q.2 e - 1)) = 0
    field_simp [hden_ne_q]; ring
  ext
  · rfl
  · rw [← add_smul, hcoeff, zero_smul]
/-- **Transverse shift (Lemma 3.1).** Given an open coordinate box `coordBox lo hi ⊆ U` (`U` open
in `EuclideanSpace ℝ (Fin m)`), a smooth `K` with `tsupport K ⊆ coordBox lo hi`, smooth functions
`c, R` and a smooth `t`-independent transverse field `W` on `U`, and `t₀ < t₁`, there exist vector
fields `Y, Z` smooth on `ℝ × U`, a compact set `K_trans ⊆ coordBox lo hi`, and `δ > 0` such that
`[Y, Z] = ∂_t` on `ℝ × U`, `(Y, Z)` agrees with `(∂_t, (t + c) ∂_t + R e_i + W)` for
`t < t₀ + δ` and for `u ∈ U \ K_trans`, and agrees with `(∂_t, (t + c) ∂_t + (R + K) e_i + W)`
for `t > t₁ - δ`. -/
theorem exists_transverseShift {m : ℕ} (i : Fin m) {lo hi : Fin m → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hboxU : coordBox lo hi ⊆ U)
    {K c R : EuclideanSpace ℝ (Fin m) → ℝ} {W : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hK : ContDiffOn ℝ ∞ K U) (hK_supp : tsupport K ⊆ coordBox lo hi)
    (hc : ContDiffOn ℝ ∞ c U) (hR : ContDiffOn ℝ ∞ R U) (hW : ContDiffOn ℝ ∞ W U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∃ (Y Z : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m))
      (K_trans : Set (EuclideanSpace ℝ (Fin m))) (δ : ℝ),
      IsCompact K_trans ∧ K_trans ⊆ coordBox lo hi ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ Y ((univ : Set ℝ) ×ˢ U) ∧ ContDiffOn ℝ ∞ Z ((univ : Set ℝ) ×ˢ U) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ U, mlieBracket 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) Y Z p = (1, 0)) ∧
      (∀ t < t₀ + δ, ∀ u ∈ U, Y (t, u) = (1, 0) ∧
        Z (t, u) = (t + c u, R u • EuclideanSpace.single i (1 : ℝ) + W u)) ∧
      (∀ t > t₁ - δ, ∀ u ∈ U, Y (t, u) = (1, 0) ∧
        Z (t, u) = (t + c u, (R u + K u) • EuclideanSpace.single i (1 : ℝ) + W u)) ∧
      (∀ t : ℝ, ∀ u ∈ U \ K_trans, Y (t, u) = (1, 0) ∧
        Z (t, u) = (t + c u, R u • EuclideanSpace.single i (1 : ℝ) + W u)) := by
  let e : Euc m := stdBasis i
  have hK_global : ContDiff ℝ ∞ K := contDiff_of_contDiffOn_tsupport_subset hU hboxU hK hK_supp
  obtain ⟨B_cut, α, N, hB_smooth, hB_one, hB_cpt, hB_supp, hα, hN, hB_bd, hN_bd,
      hD_cont, hD_supp, hD_bd⟩ := exists_transverseShift_coeffs i hK_global hK_supp
  let D := fun v ↦ B_cut v * transversePot i (lo i) (transverseRatio (-K) α N) v
  let Φ := transverseShiftDiffeomorph i hB_smooth hD_cont hB_supp hD_supp t₀ t₁ hα.le N hB_bd hD_bd
  have hΦ_coe : ⇑Φ = transverseShiftPhiFun i B_cut D α t₀ t₁ N :=
    coe_transverseShiftDiffeomorph i hB_smooth hD_cont hB_supp hD_supp t₀ t₁ hα.le N hB_bd hD_bd
  have hΦ_smooth : ContDiff ℝ ∞ Φ := by
    rw [hΦ_coe, show transverseShiftPhiFun i B_cut D α t₀ t₁ N =
      fun p ↦ (p.1, transverseShiftF i B_cut D α t₀ t₁ N p.1 p.2) from
      funext fun p ↦ transverseShiftPhiFun_def i B_cut D α t₀ t₁ N p]
    exact contDiff_fst.prodMk (contDiff_transverseShiftF i hB_smooth hD_cont α t₀ t₁ N)
  let integrand := transverseIntegrand i B_cut D α t₀ t₁ N
  obtain ⟨hint_contDiff, hint_cpt⟩ := transverseIntegrand_contDiff_and_compactSupport i hB_smooth
    hD_cont hB_cpt hD_supp hα.le ht hN hB_bd hD_bd
  let δ : ℝ := (t₁ - t₀) / (16 * N); have hδ : 0 < δ := div_pos (sub_pos.2 ht) (by positivity)
  let Q : ℝ → Euc m → ℝ := fun t u ↦ ∫ s in t₀..t, integrand (s, u)
  have hQ_smooth : ContDiff ℝ ∞ fun p : ℝ × Euc m ↦ Q p.1 p.2 :=
    contDiff_transverseQ i α t₀ t₁ N hint_contDiff hint_cpt
  let V₁ : ∀ x : ℝ × Euc m, TangentSpace 𝓘(ℝ, ℝ × Euc m) x := fun _ ↦ ((1 : ℝ), (0 : Euc m))
  let V₂ : ∀ x : ℝ × Euc m, TangentSpace 𝓘(ℝ, ℝ × Euc m) x :=
    fun p ↦ (p.1 + c p.2, (R p.2 - Q p.1 p.2) • e + W p.2)
  let Y := VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ.symm V₁
  let Z := VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ.symm V₂
  have hΦsymm_maps_U : MapsTo Φ.symm ((univ : Set ℝ) ×ˢ U) ((univ : Set ℝ) ×ˢ U) := by
    rintro ⟨t, y⟩ ⟨_, hyU⟩; by_contra hnot
    have hnot_B : (Φ.symm (t, y)).2 ∉ tsupport B_cut := fun h ↦
      hnot ⟨mem_univ _, hboxU (hB_supp h)⟩
    have hfix : Φ (Φ.symm (t, y)) = Φ.symm (t, y) := by
      simpa only [hΦ_coe, Prod.mk.eta] using
        transverseShiftPhiFun_eq_self_of_notMem i hD_supp α t₀ t₁ N (Φ.symm (t, y)).1 hnot_B
    rw [Φ.apply_symm_apply] at hfix; exact hnot (by rw [← hfix]; exact ⟨mem_univ _, hyU⟩)
  have hV₂_smooth : ContDiffOn ℝ ∞ V₂ ((univ : Set ℝ) ×ˢ U) :=
    (contDiffOn_fst.add (hc.comp contDiffOn_snd fun _ (hp : _ ∈ (univ : Set ℝ) ×ˢ U) ↦ hp.2)).prodMk
      ((((hR.comp contDiffOn_snd fun _ (hp : _ ∈ (univ : Set ℝ) ×ˢ U) ↦ hp.2).sub
        hQ_smooth.contDiffOn).smul contDiffOn_const).add
        (hW.comp contDiffOn_snd fun _ (hp : _ ∈ (univ : Set ℝ) ×ˢ U) ↦ hp.2))
  have hmpull_formula (V : ∀ x : ℝ × Euc m, TangentSpace 𝓘(ℝ, ℝ × Euc m) x) (p : ℝ × Euc m) :
      VectorField.mpullback 𝓘(ℝ, ℝ × Euc m)
        𝓘(ℝ, ℝ × Euc m) Φ.symm V p = fderiv ℝ Φ (Φ.symm p) (V (Φ.symm p)) := by
    have hmp := Φ.symm.mfderiv_apply_mpullback (by simp) V p
    have hid := Φ.mfderiv_apply_mfderiv_symm_apply (by simp) (Φ.symm p)
      (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ.symm V p)
    rw [Φ.apply_symm_apply, hmp, mfderiv_eq_fderiv] at hid; exact hid.symm
  have hY_smooth : ContDiffOn ℝ ∞ Y ((univ : Set ℝ) ×ˢ U) := by
    rw [show (Y : ℝ × Euc m → ℝ × Euc m) =
      fun p ↦ fderiv ℝ Φ (Φ.symm p) (V₁ (Φ.symm p)) from funext (hmpull_formula V₁)]
    exact ((hΦ_smooth.fderiv_right (m := ∞) (by simp)).comp Φ.symm.contDiff).contDiffOn.clm_apply
      contDiff_const.contDiffOn
  have hZ_smooth : ContDiffOn ℝ ∞ Z ((univ : Set ℝ) ×ˢ U) := by
    rw [show (Z : ℝ × Euc m → ℝ × Euc m) =
      fun p ↦ fderiv ℝ Φ (Φ.symm p) (V₂ (Φ.symm p)) from funext (hmpull_formula V₂)]
    exact ((hΦ_smooth.fderiv_right (m := ∞) (by simp)).comp Φ.symm.contDiff).contDiffOn.clm_apply
      (hV₂_smooth.comp Φ.symm.contDiff.contDiffOn hΦsymm_maps_U)
  have h_id_nhds (V : ∀ x : ℝ × Euc m, TangentSpace 𝓘(ℝ, ℝ × Euc m) x)
      (p : ℝ × Euc m) (hev : Φ =ᶠ[𝓝 p] id) :
      VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) Φ.symm V p = V p := by
    have hsymm : Φ.symm p = p := Φ.symm_apply_eq.2 hev.eq_of_nhds.symm
    rw [hmpull_formula, hsymm, hev.fderiv_eq, fderiv_id]; rfl
  refine ⟨Y, Z, tsupport B_cut, δ, hB_cpt, hB_supp, hδ, hY_smooth, hZ_smooth, ?_, ?_, ?_, ?_⟩
  · intro p hp; have hq : Φ.symm p ∈ (univ : Set ℝ) ×ˢ U := hΦsymm_maps_U hp
    have hV₂_diff : DifferentiableAt ℝ (V₂ : ℝ × Euc m → ℝ × Euc m) (Φ.symm p) :=
      (hV₂_smooth.contDiffAt ((isOpen_univ.prod hU).mem_nhds hq)).differentiableAt (by simp)
    have hV₁_md := (_root_.TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
      (𝕜 := ℝ) (E := ℝ × Euc m) (V := V₁) (x := Φ.symm p)).2
      (differentiableAt_const _)
    have hV₂_md := (_root_.TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
      (𝕜 := ℝ) (E := ℝ × Euc m) (V := V₂) (x := Φ.symm p)).2 hV₂_diff
    have hbr := VectorField.mpullback_mlieBracket hV₁_md hV₂_md Φ.symm.contMDiffAt (by simp)
    have hconst := VectorField.mlieBracket_const_left_model_space
      ((1 : ℝ), (0 : Euc m)) V₂ (Φ.symm p)
    change mlieBracket 𝓘(ℝ, ℝ × Euc m) Y Z p = ((1 : ℝ), (0 : Euc m))
    rw [show mlieBracket 𝓘(ℝ, ℝ × Euc m) Y Z p = VectorField.mpullback 𝓘(ℝ, ℝ × Euc m)
        𝓘(ℝ, ℝ × Euc m) Φ.symm
        (mlieBracket 𝓘(ℝ, ℝ × Euc m) V₁ V₂) p from hbr.symm,
      hmpull_formula, hconst, hΦ_coe]
    exact fderiv_transverseShift_bracket i hB_smooth hD_cont hα.le N hB_bd hD_bd
      hint_contDiff hV₂_diff
  · intro t ht_lt u _; have hev : Φ =ᶠ[𝓝 (t, u)] id := eventually_of_mem
      ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨ht_lt, mem_univ _⟩) fun ⟨s, v⟩ hs ↦ by
        rw [hΦ_coe]; exact transverseShiftPhiFun_eq_self_of_lt i B_cut D ht hN hs.1.le v
    have hQ0 : Q t u = 0 := (intervalIntegral.integral_congr fun s hs ↦ by
      have hs_lt : s < t₀ + δ := by
        rcases le_total t₀ t with hle | hle
        · rw [uIcc_of_le hle] at hs; exact hs.2.trans_lt ht_lt
        · rw [uIcc_of_ge hle] at hs; exact hs.2.trans_lt (by linarith)
      obtain ⟨hA0, hC0⟩ := rectLoop_deriv_eq_zero_of_lt (α := α) ht hN hs_lt
      dsimp [integrand, transverseIntegrand]
      rw [deriv_transverseShiftF_t, hA0, hC0]; simp).trans intervalIntegral.integral_zero
    exact ⟨by dsimp only [Y]; rw [h_id_nhds V₁ (t, u) hev],
      by dsimp only [Z]; rw [h_id_nhds V₂ (t, u) hev]; simp [V₂, hQ0, e]⟩
  · intro t ht_gt u _; have hev : Φ =ᶠ[𝓝 (t, u)] id := eventually_of_mem
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht_gt, mem_univ _⟩) fun ⟨s, v⟩ hs ↦ by
        rw [hΦ_coe]; exact transverseShiftPhiFun_eq_self_of_gt i B_cut D ht hN hs.1.le v
    have hQt₁t : ∫ s in t₁..t, integrand (s, u) = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by
        have hs_gt : t₁ - δ < s := by
          rcases le_total t₁ t with hle | hle
          · rw [uIcc_of_le hle] at hs; exact (by linarith : t₁ - δ < t₁).trans_le hs.1
          · rw [uIcc_of_ge hle] at hs; exact ht_gt.trans_le hs.1
        obtain ⟨hA0, hC0⟩ := rectLoop_deriv_eq_zero_of_gt (α := α) ht hN hs_gt
        dsimp [integrand, transverseIntegrand]
        rw [deriv_transverseShiftF_t, hA0, hC0]; simp).trans intervalIntegral.integral_zero
    have hQ_loop : Q t u = -K u := by
      have hint_u : Continuous fun s ↦ integrand (s, u) :=
        hint_contDiff.continuous.comp (continuous_id.prodMk continuous_const)
      rw [show Q t u = ∫ s in t₀..t, integrand (s, u) from rfl,
        ← intervalIntegral.integral_add_adjacent_intervals (hint_u.intervalIntegrable t₀ t₁)
          (hint_u.intervalIntegrable t₁ t), hQt₁t, add_zero]
      exact transverseShift_loop_integral i hB_smooth hK_global hB_supp hB_one hα ht hN hB_bd
        hN_bd hD_bd u
    refine ⟨by dsimp only [Y]; rw [h_id_nhds V₁ (t, u) hev], ?_⟩
    dsimp only [Z]; rw [h_id_nhds V₂ (t, u) hev]; simp only [V₂, hQ_loop, sub_neg_eq_add, e]
  · intro t u hu
    have huB : u ∉ tsupport B_cut := hu.2; have hev : Φ =ᶠ[𝓝 (t, u)] id := eventually_of_mem
      ((isOpen_univ.prod (isClosed_tsupport B_cut).isOpen_compl).mem_nhds ⟨mem_univ _, huB⟩)
      fun ⟨s, v⟩ hv ↦ by
        rw [hΦ_coe]; exact transverseShiftPhiFun_eq_self_of_notMem i hD_supp α t₀ t₁ N s hv.2
    have hDu : D u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ huB (hD_supp h)
    have hQ0 : Q t u = 0 := (intervalIntegral.integral_congr fun s _ ↦ by
      dsimp [integrand, transverseIntegrand]
      rw [deriv_transverseShiftF_t, image_eq_zero_of_notMem_tsupport huB, hDu]; simp).trans
      intervalIntegral.integral_zero
    exact ⟨by dsimp only [Y]; rw [h_id_nhds V₁ (t, u) hev],
      by dsimp only [Z]; rw [h_id_nhds V₂ (t, u) hev]; simp [V₂, hQ0, e]⟩

end VectorField

end Papers.arxiv_2609_05958
