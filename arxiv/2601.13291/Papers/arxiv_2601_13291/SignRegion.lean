/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.GreensGmSign
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant-Sign Regions and Extremum Localization for $H_{m,M}$

Formalizes Section 5 (`L683–915`) of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under
standard Lean axioms:

* Necessary constant-sign conditions `0 < m + M` and `m + M < 0` (`L689–691`) and the
  eigenvalue curve `M = -m` (`L697–699`).
* Predicate `SatisfiesPropCarah` encoding the eight structural properties of Proposition
  `\ref{carah}` (`L650–679`) and localization of global extrema to the diagonal `t = s` and
  integer slices `s ∈ I ∩ ℤ` (Proposition `\ref{posicion}`, `L707–714`).
* Explicit simplification `H_{m,M}(t, s) = G_m(t, s) - (M / (m + M)) G_m(0, s)` for `T ∈ (0, 1]`.
* Critical transition roots `α₂, α₃ ∈ (-π², 0)` (`L832–853`, `L868–893`), explicit constant-sign
  regions for `0 < T ≤ 1` (`L796–894`), and the counterexample and sharp repair for the reversed
  inequality `-m < M < -2 / T²` in `L859`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Necessary sign conditions and eigenvalue curve `M = -m` -/

private lemma isLinearSolW21_const_one {T m M : ℝ} (_hT : 0 < T) :
    IsLinearSolW21 T m M (fun _ ↦ m + M) (fun _ ↦ 1) := by
  have hderiv : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := deriv_const' 1
  have hac : AbsolutelyContinuousOnInterval (deriv (fun _ : ℝ ↦ (1 : ℝ))) (-T) T := by
    rw [hderiv]
    exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
  have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv (fun _ : ℝ ↦ (1 : ℝ))) ((m + M) - m * 1 - M * 1) t := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [hderiv]
    have h0 : (m + M) - m * (1 : ℝ) - M * 1 = 0 := by ring
    rw [h0]
    exact hasDerivAt_const t (0 : ℝ)
  exact (isLinearSolW21_iff).mpr
    ⟨(isW21On_iff).mpr ⟨contDiffOn_const, hac⟩, hae, rfl, by rw [hderiv]⟩

/-- Necessary condition (`L689–691`, positive case): if `H` is the continuous Green's kernel of
Problem `(tot1)` and `0 < H(t, s)` everywhere on `[-T, T] × [-T, T]`, then `0 < m + M`. -/
theorem add_pos_of_isGreensKernelTot1_pos {T m M : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : IsGreensKernelTot1 T m M H)
    (hpos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) :
    0 < m + M := by
  rcases (isGreensKernelTot1_iff).mp hH with ⟨hT, hcont, _, hrep⟩
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩
  have hσ_int : IntegrableOn (fun _ : ℝ ↦ m + M) (symInterval T) := by
    rw [symInterval_def]
    exact continuousOn_const.integrableOn_Icc
  have hv := isLinearSolW21_const_one (T := T) (m := m) (M := M) hT
  have heq1 := hrep (fun _ ↦ m + M) (fun _ ↦ 1) hσ_int hv 0 h0_mem
  have hint_eq : (∫ s in (-T)..T, H 0 s * (m + M)) = (m + M) * ∫ s in (-T)..T, H 0 s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint_eq] at heq1
  have hcont0 : ContinuousOn (fun s ↦ H 0 s) (Icc (-T) T) :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
      ⟨h0_mem, mem_symInterval_iff.mpr hs⟩
  have hint_pos : 0 < ∫ s in (-T)..T, H 0 s := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith : -T < T) continuousOn_const hcont0
      (fun s hs ↦ (hpos 0 h0_mem s (mem_symInterval_iff.mpr ⟨hs.1.le, hs.2⟩)).le)
      ⟨0, ⟨by linarith, hT.le⟩, hpos 0 h0_mem 0 h0_mem⟩
  by_contra hle
  push Not at hle
  have hprod : (m + M) * ∫ s in (-T)..T, H 0 s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle hint_pos.le
  linarith

/-- Necessary condition (`L689–691`, negative case): if `H` is the continuous Green's kernel of
Problem `(tot1)` and `H(t, s) < 0` everywhere on `[-T, T] × [-T, T]`, then `m + M < 0`. -/
theorem add_neg_of_isGreensKernelTot1_neg {T m M : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : IsGreensKernelTot1 T m M H)
    (hneg : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, H t s < 0) :
    m + M < 0 := by
  rcases (isGreensKernelTot1_iff).mp hH with ⟨hT, hcont, _, hrep⟩
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩
  have hσ_int : IntegrableOn (fun _ : ℝ ↦ m + M) (symInterval T) := by
    rw [symInterval_def]
    exact continuousOn_const.integrableOn_Icc
  have hv := isLinearSolW21_const_one (T := T) (m := m) (M := M) hT
  have heq1 := hrep (fun _ ↦ m + M) (fun _ ↦ 1) hσ_int hv 0 h0_mem
  have hint_eq : (∫ s in (-T)..T, H 0 s * (m + M)) = -(m + M) * ∫ s in (-T)..T, -H 0 s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint_eq] at heq1
  have hcont0 : ContinuousOn (fun s ↦ -H 0 s) (Icc (-T) T) :=
    (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
      ⟨h0_mem, mem_symInterval_iff.mpr hs⟩).neg
  have hint_pos : 0 < ∫ s in (-T)..T, -H 0 s := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith : -T < T) continuousOn_const hcont0
      (fun s hs ↦ neg_nonneg.mpr (hneg 0 h0_mem s (mem_symInterval_iff.mpr ⟨hs.1.le, hs.2⟩)).le)
      ⟨0, ⟨by linarith, hT.le⟩, neg_pos.mpr (hneg 0 h0_mem 0 h0_mem)⟩
  by_contra hge
  push Not at hge
  have hprod : -(m + M) * ∫ s in (-T)..T, -H 0 s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hint_pos.le
  linarith

/-- Remark (`L697–699`): `M = -m` is a curve of eigenvalues of Problem `(tot1)`, witnessed by
the nontrivial constant periodic solution `v(t) = 1`. -/
theorem isLinearBVP1Sol_const_one_neg {T : ℝ} (hT : 0 < T) (m : ℝ) :
    IsLinearBVP1Sol T m (-m) 0 (fun _ ↦ 1) := by
  have hsol := isLinearSolW21_const_one (T := T) (m := m) (M := -m) hT
  rcases (isLinearSolW21_iff).mp hsol with ⟨hw21, hae, hbc1, hbc2⟩
  have h0_mem : (fun _ : ℝ ↦ (0 : ℝ)) ∈ LambdaSpace T := by
    rw [lambdaSpace_def]
    exact ⟨fun _ _ _ ↦ continuousWithinAt_const,
      fun _ _ _ _ ↦ ⟨0, tendsto_const_nhds⟩,
      fun _ _ _ _ ↦ tendsto_const_nhds⟩
  have hae0 : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv (fun _ : ℝ ↦ (1 : ℝ))) (0 - m * 1 - (-m) * 1) t := by
    have heq : (0 : ℝ) - m * 1 - (-m) * 1 = (m + -m) - m * 1 - (-m) * 1 := by ring
    simpa only [heq] using hae
  have homega : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Omega2Space T := by
    rw [omega2Space_def]
    exact ⟨hw21, fun _ ↦ 0, h0_mem, by simpa using hae0⟩
  rw [isLinearBVP1Sol_def]
  exact ⟨homega, hae0, hbc1, hbc2⟩

/-! ### Section 2: Proposition `\ref{carah}` predicate and Proposition `\ref{posicion}` -/

/-- Structural properties of the Green's function `H_{m,M}` from Proposition `\ref{carah}`
(`L650–679`): joint continuity on `[-T, T]²`, off-diagonal `C¹`/`C²` regularity and reflection-delay
ODE in `t`, off-singular `C¹`/`C²` regularity and reflection ODE in `s`, unit derivative jump
across the diagonal, periodic boundary conditions at `±T`, and central symmetry. -/
structure SatisfiesPropCarah (T m M : ℝ) (H : ℝ → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T)
  hasDerivAt_t : ∀ s ∈ symInterval T, ∀ t ∈ Ioo (-T) T, t ≠ s →
    HasDerivAt (fun x ↦ H x s) (deriv (fun x ↦ H x s) t) t
  deriv_t_continuousOn : ∀ s ∈ symInterval T,
    ContinuousOn (fun t ↦ deriv (fun x ↦ H x s) t) {t ∈ symInterval T | t ≠ s}
  hasDerivAt_t_deriv : ∀ s ∈ symInterval T, ∀ t ∈ Ioo (-T) T, t ≠ s →
    t ∉ jumpPoints T \ {0} →
    HasDerivAt (fun x ↦ deriv (fun y ↦ H y s) x)
      (-m * H (-t) s - M * H (piecewiseArg t) s) t
  hasDerivAt_s : ∀ t ∈ symInterval T, ∀ s ∈ Ioo (-T) T, s ≠ t → s ∉ jumpPoints T →
    HasDerivAt (fun y ↦ H t y) (deriv (fun y ↦ H t y) s) s
  deriv_s_continuousOn : ∀ t ∈ symInterval T,
    ContinuousOn (fun s ↦ deriv (fun y ↦ H t y) s)
      {s ∈ symInterval T | s ≠ t ∧ s ∉ jumpPoints T}
  hasDerivAt_s_deriv : ∀ t ∈ symInterval T, ∀ s ∈ Ioo (-T) T, s ∉ jumpPointsWith T t →
    HasDerivAt (fun y ↦ deriv (fun z ↦ H t z) y) (-m * H t (-s)) s
  diag_jump : ∀ t ∈ Ioo (-T) T, t ∉ jumpPoints T →
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun x ↦ deriv (fun y ↦ H y t) x) (𝓝[<] t) (𝓝 lMinus) ∧
      Tendsto (fun x ↦ deriv (fun y ↦ H y t) x) (𝓝[>] t) (𝓝 lPlus) ∧
      lPlus - lMinus = 1
  periodic_t : ∀ s ∈ symInterval T, H T s = H (-T) s
  deriv_t_periodic : ∀ s ∈ Ioo (-T) T,
    deriv (fun x ↦ H x s) T = deriv (fun x ↦ H x s) (-T)
  deriv_t_periodic_tendsto : ∀ s ∈ Ioo (-T) T,
    Tendsto (fun x ↦ deriv (fun y ↦ H y s) x) (𝓝[<] T) (𝓝 (deriv (fun x ↦ H x s) T)) ∧
    Tendsto (fun x ↦ deriv (fun y ↦ H y s) x) (𝓝[>] (-T)) (𝓝 (deriv (fun x ↦ H x s) (-T)))
  periodic_s : ∀ t ∈ symInterval T, H t T = H t (-T)
  deriv_s_periodic : ∀ t ∈ Ioo (-T) T, T ∉ jumpPoints T →
    deriv (fun y ↦ H t y) T = deriv (fun y ↦ H t y) (-T)
  deriv_s_periodic_tendsto : ∀ t ∈ Ioo (-T) T, T ∉ jumpPoints T →
    Tendsto (fun y ↦ deriv (fun z ↦ H t z) y) (𝓝[<] T) (𝓝 (deriv (fun y ↦ H t y) T)) ∧
    Tendsto (fun y ↦ deriv (fun z ↦ H t z) y) (𝓝[>] (-T)) (𝓝 (deriv (fun y ↦ H t y) (-T)))
  symm_neg : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, H t s = H (-t) (-s)

/-- Definitional equation for `SatisfiesPropCarah`. -/
lemma satisfiesPropCarah_def (T m M : ℝ) (H : ℝ → ℝ → ℝ) :
    SatisfiesPropCarah T m M H =
      (ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T) ∧
        (∀ s ∈ symInterval T, ∀ t ∈ Ioo (-T) T, t ≠ s →
          HasDerivAt (fun x ↦ H x s) (deriv (fun x ↦ H x s) t) t) ∧
        (∀ s ∈ symInterval T,
          ContinuousOn (fun t ↦ deriv (fun x ↦ H x s) t) {t ∈ symInterval T | t ≠ s}) ∧
        (∀ s ∈ symInterval T, ∀ t ∈ Ioo (-T) T, t ≠ s → t ∉ jumpPoints T \ {0} →
          HasDerivAt (fun x ↦ deriv (fun y ↦ H y s) x)
            (-m * H (-t) s - M * H (piecewiseArg t) s) t) ∧
        (∀ t ∈ symInterval T, ∀ s ∈ Ioo (-T) T, s ≠ t → s ∉ jumpPoints T →
          HasDerivAt (fun y ↦ H t y) (deriv (fun y ↦ H t y) s) s) ∧
        (∀ t ∈ symInterval T,
          ContinuousOn (fun s ↦ deriv (fun y ↦ H t y) s)
            {s ∈ symInterval T | s ≠ t ∧ s ∉ jumpPoints T}) ∧
        (∀ t ∈ symInterval T, ∀ s ∈ Ioo (-T) T, s ∉ jumpPointsWith T t →
          HasDerivAt (fun y ↦ deriv (fun z ↦ H t z) y) (-m * H t (-s)) s) ∧
        (∀ t ∈ Ioo (-T) T, t ∉ jumpPoints T →
          ∃ lMinus lPlus : ℝ,
            Tendsto (fun x ↦ deriv (fun y ↦ H y t) x) (𝓝[<] t) (𝓝 lMinus) ∧
            Tendsto (fun x ↦ deriv (fun y ↦ H y t) x) (𝓝[>] t) (𝓝 lPlus) ∧
            lPlus - lMinus = 1) ∧
        (∀ s ∈ symInterval T, H T s = H (-T) s) ∧
        (∀ s ∈ Ioo (-T) T, deriv (fun x ↦ H x s) T = deriv (fun x ↦ H x s) (-T)) ∧
        (∀ s ∈ Ioo (-T) T,
          Tendsto (fun x ↦ deriv (fun y ↦ H y s) x) (𝓝[<] T) (𝓝 (deriv (fun x ↦ H x s) T)) ∧
          Tendsto (fun x ↦ deriv (fun y ↦ H y s) x) (𝓝[>] (-T))
            (𝓝 (deriv (fun x ↦ H x s) (-T)))) ∧
        (∀ t ∈ symInterval T, H t T = H t (-T)) ∧
        (∀ t ∈ Ioo (-T) T, T ∉ jumpPoints T →
          deriv (fun y ↦ H t y) T = deriv (fun y ↦ H t y) (-T)) ∧
        (∀ t ∈ Ioo (-T) T, T ∉ jumpPoints T →
          Tendsto (fun y ↦ deriv (fun z ↦ H t z) y) (𝓝[<] T) (𝓝 (deriv (fun y ↦ H t y) T)) ∧
          Tendsto (fun y ↦ deriv (fun z ↦ H t z) y) (𝓝[>] (-T))
            (𝓝 (deriv (fun y ↦ H t y) (-T)))) ∧
        (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, H t s = H (-t) (-s))) := by
  ext
  constructor
  · intro h
    exact ⟨h.continuousOn, h.hasDerivAt_t, h.deriv_t_continuousOn, h.hasDerivAt_t_deriv,
      h.hasDerivAt_s, h.deriv_s_continuousOn, h.hasDerivAt_s_deriv, h.diag_jump,
      h.periodic_t, h.deriv_t_periodic, h.deriv_t_periodic_tendsto,
      h.periodic_s, h.deriv_s_periodic, h.deriv_s_periodic_tendsto, h.symm_neg⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private lemma antitoneOn_Ioo_of_deriv_nonpos_off_finset {f' : ℝ → ℝ}
    (S : Finset ℝ) :
    ∀ {a b : ℝ}, ContinuousOn f' (Ioo a b) →
      (∀ x ∈ Ioo a b, x ∉ (S : Set ℝ) → ∃ d : ℝ, HasDerivAt f' d x ∧ d ≤ 0) →
      AntitoneOn f' (Ioo a b) := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b hf' hderiv
    refine antitoneOn_of_deriv_nonpos (convex_Ioo a b) hf' ?_ ?_
    · intro x hx
      rw [interior_Ioo] at hx
      obtain ⟨d, hd, _⟩ := hderiv x hx (by simp)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      obtain ⟨d, hd, hd0⟩ := hderiv x hx (by simp)
      rwa [hd.deriv]
  | @insert c S _ ih =>
    intro a b hf' hderiv
    by_cases hcab : c ∈ Ioo a b
    · have hL : AntitoneOn f' (Ioo a c) :=
        ih (hf'.mono (Ioo_subset_Ioo_right hcab.2.le)) fun x hx hxS ↦
          hderiv x ⟨hx.1, hx.2.trans hcab.2⟩ (by simp [hx.2.ne, hxS])
      have hR : AntitoneOn f' (Ioo c b) :=
        ih (hf'.mono (Ioo_subset_Ioo_left hcab.1.le)) fun x hx hxS ↦
          hderiv x ⟨hcab.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hxS])
      have hfc : ContinuousAt f' c := hf'.continuousAt (Ioo_mem_nhds hcab.1 hcab.2)
      have hle_c : ∀ x ∈ Ioo a c, f' c ≤ f' x := by
        intro x hx
        have ht : Tendsto f' (𝓝[<] c) (𝓝 (f' c)) := hfc.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto (a := f' c) ht ?_
        filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
        exact hL hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1.le
      have hc_le : ∀ y ∈ Ioo c b, f' y ≤ f' c := by
        intro y hy
        have ht : Tendsto f' (𝓝[>] c) (𝓝 (f' c)) := hfc.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto (a := f' c) ht ?_
        filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
        exact hR ⟨hx.1, hx.2.trans hy.2⟩ hy hx.2.le
      intro x hx y hy hxy
      rcases lt_trichotomy x c with hxc | rfl | hxc
      · rcases lt_trichotomy y c with hyc | rfl | hyc
        · exact hL ⟨hx.1, hxc⟩ ⟨hy.1, hyc⟩ hxy
        · exact hle_c x ⟨hx.1, hxc⟩
        · exact (hc_le y ⟨hyc, hy.2⟩).trans (hle_c x ⟨hx.1, hxc⟩)
      · rcases lt_or_eq_of_le hxy with hcy | rfl
        · exact hc_le y ⟨hcy, hy.2⟩
        · exact le_rfl
      · exact hR ⟨hxc, hx.2⟩ ⟨hxc.trans_le hxy, hy.2⟩ hxy
    · refine ih hf' fun x hx hxS ↦ hderiv x hx ?_
      simp only [Finset.coe_insert, mem_insert_iff, not_or]
      exact ⟨fun hxc ↦ hcab (hxc ▸ hx), hxS⟩

private lemma concaveOn_Icc_of_deriv_nonpos_off_finset {f f' : ℝ → ℝ} {a b : ℝ}
    (S : Finset ℝ) (hf : ContinuousOn f (Icc a b))
    (hderiv1 : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Ioo a b))
    (hderiv2 : ∀ x ∈ Ioo a b, x ∉ (S : Set ℝ) → ∃ d : ℝ, HasDerivAt f' d x ∧ d ≤ 0) :
    ConcaveOn ℝ (Icc a b) f := by
  have hanti : AntitoneOn f' (Ioo a b) := antitoneOn_Ioo_of_deriv_nonpos_off_finset S hf' hderiv2
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc a b) hf ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact (hderiv1 x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hderiv1 x hx).deriv, (hderiv1 y hy).deriv]
    exact hanti hx hy hxy

private lemma concaveOn_min_at_endpoints {f : ℝ → ℝ} {a b : ℝ}
    (hconc : ConcaveOn ℝ (Icc a b) f) {x : ℝ} (hx : x ∈ Icc a b) :
    min (f a) (f b) ≤ f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact min_le_left _ _
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact min_le_right _ _
    · have hab : a < b := hax.trans hxb
      have hab_pos : 0 < b - a := sub_pos.mpr hab
      set θ : ℝ := (x - a) / (b - a)
      have hθ0 : 0 < θ := div_pos (sub_pos.mpr hax) hab_pos
      have h1θ0 : 0 < 1 - θ := by
        have hlt1 : θ < 1 := (div_lt_one hab_pos).mpr (sub_lt_sub_right hxb a)
        linarith
      have hcomb : (1 - θ) • a + θ • b = x := by
        simp only [smul_eq_mul]
        dsimp only [θ]
        field_simp [hab_pos.ne']
        ring
      have hle := hconc.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h1θ0.le hθ0.le (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hle
      have hm1 : min (f a) (f b) ≤ f a := min_le_left _ _
      have hm2 : min (f a) (f b) ≤ f b := min_le_right _ _
      nlinarith

private lemma concaveOn_left_end_tendsto_pos {f f' : ℝ → ℝ} {a b da : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hconc : ConcaveOn ℝ (Icc a b) f)
    (hderiv1 : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (htend : Tendsto f' (𝓝[>] a) (𝓝 da)) (hlt : f a < f b) :
    0 < da := by
  have hab_pos : 0 < b - a := sub_pos.mpr hab
  have hslope_pos : 0 < (f b - f a) / (b - a) := div_pos (sub_pos.mpr hlt) hab_pos
  have hex_c : ∀ x ∈ Ioo a b, ∃ c ∈ Ioo a x, (f b - f a) / (b - a) ≤ f' c := by
    intro x hx
    have hx_pos : 0 < x - a := sub_pos.mpr hx.1
    set θ : ℝ := (x - a) / (b - a)
    have hθ0 : 0 ≤ θ := (div_pos hx_pos hab_pos).le
    have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_lt_one hab_pos).mpr (sub_lt_sub_right hx.2 a)).le
    have hcomb : (1 - θ) • a + θ • b = x := by
      simp only [smul_eq_mul]
      dsimp only [θ]
      field_simp [hab_pos.ne']
      ring
    have hle := hconc.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h1θ0 hθ0 (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hle
    have hsec : (f b - f a) / (b - a) ≤ (f x - f a) / (x - a) := by
      rw [div_le_div_iff₀ hab_pos hx_pos]
      have hmul : θ * (b - a) = x - a := div_mul_cancel₀ _ hab_pos.ne'
      nlinarith
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope f hx.1 (hf.mono (Icc_subset_Icc_right hx.2.le))
      (fun y hy ↦ (hderiv1 y ⟨hy.1, hy.2.trans hx.2⟩).differentiableAt.differentiableWithinAt)
    have hc_Ioo : c ∈ Ioo a b := ⟨hc.1, hc.2.trans hx.2⟩
    rw [(hderiv1 c hc_Ioo).deriv] at hc_eq
    exact ⟨c, hc, hc_eq ▸ hsec⟩
  have hlim : (f b - f a) / (b - a) ≤ da := by
    by_contra hlt_da
    push Not at hlt_da
    have hev : ∀ᶠ x in 𝓝[>] a, f' x < (f b - f a) / (b - a) :=
      htend.eventually (Iio_mem_nhds hlt_da)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨x', hx'_Ioo⟩ :=
      Filter.nonempty_of_mem (Ioo_mem_nhdsGT (lt_min hab (by linarith : a < a + ε)))
    have hx'_ab : x' ∈ Ioo a b := ⟨hx'_Ioo.1, lt_of_lt_of_le hx'_Ioo.2 (min_le_left _ _)⟩
    obtain ⟨c', hc', hc'_ge⟩ := hex_c x' hx'_ab
    have hc'_dist : dist c' a < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc'.1)]
      have : x' < a + ε := lt_of_lt_of_le hx'_Ioo.2 (min_le_right _ _)
      linarith [hc'.2]
    have hlt_c' := hball hc'_dist hc'.1
    linarith
  linarith

private lemma concaveOn_right_end_tendsto_neg {f f' : ℝ → ℝ} {a b db : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hconc : ConcaveOn ℝ (Icc a b) f)
    (hderiv1 : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (htend : Tendsto f' (𝓝[<] b) (𝓝 db)) (hlt : f b < f a) :
    db < 0 := by
  have hab_pos : 0 < b - a := sub_pos.mpr hab
  have hslope_neg : (f b - f a) / (b - a) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hab_pos
  have hex_c : ∀ x ∈ Ioo a b, ∃ c ∈ Ioo x b, f' c ≤ (f b - f a) / (b - a) := by
    intro x hx
    have hx_pos : 0 < b - x := sub_pos.mpr hx.2
    set θ : ℝ := (x - a) / (b - a)
    have hθ0 : 0 ≤ θ := (div_pos (sub_pos.mpr hx.1) hab_pos).le
    have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_lt_one hab_pos).mpr (sub_lt_sub_right hx.2 a)).le
    have hcomb : (1 - θ) • a + θ • b = x := by
      simp only [smul_eq_mul]
      dsimp only [θ]
      field_simp [hab_pos.ne']
      ring
    have hle := hconc.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h1θ0 hθ0 (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hle
    have hsec : (f b - f x) / (b - x) ≤ (f b - f a) / (b - a) := by
      rw [div_le_div_iff₀ hx_pos hab_pos]
      have hmul : θ * (b - a) = x - a := div_mul_cancel₀ _ hab_pos.ne'
      nlinarith
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope f hx.2 (hf.mono (Icc_subset_Icc_left hx.1.le))
      (fun y hy ↦ (hderiv1 y ⟨hx.1.trans hy.1, hy.2⟩).differentiableAt.differentiableWithinAt)
    have hc_Ioo : c ∈ Ioo a b := ⟨hx.1.trans hc.1, hc.2⟩
    rw [(hderiv1 c hc_Ioo).deriv] at hc_eq
    exact ⟨c, hc, hc_eq ▸ hsec⟩
  have hlim : db ≤ (f b - f a) / (b - a) := by
    by_contra hgt_db
    push Not at hgt_db
    have hev : ∀ᶠ x in 𝓝[<] b, (f b - f a) / (b - a) < f' x :=
      htend.eventually (Ioi_mem_nhds hgt_db)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨x', hx'_Ioo⟩ :=
      Filter.nonempty_of_mem (Ioo_mem_nhdsLT (max_lt hab (by linarith : b - ε < b)))
    have hx'_ab : x' ∈ Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hx'_Ioo.1, hx'_Ioo.2⟩
    obtain ⟨c', hc', hc'_le⟩ := hex_c x' hx'_ab
    have hc'_dist : dist c' b < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc'.2)]
      have : b - ε < x' := lt_of_le_of_lt (le_max_right _ _) hx'_Ioo.1
      linarith [hc'.1]
    have hgt_c' := hball hc'_dist hc'.2
    linarith
  linarith

private lemma propPosicion_part1_Ioo {T m M : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hcar : SatisfiesPropCarah T m M H)
    (hpos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s)
    {s : ℝ} (hs : s ∈ Ioo (-T) T) :
    ∀ t ∈ symInterval T, H s s ≤ H t s := by
  have hs_mem : s ∈ symInterval T := mem_symInterval_iff.mpr ⟨hs.1.le, hs.2.le⟩
  let f : ℝ → ℝ := fun t ↦ H t s
  let f' : ℝ → ℝ := fun t ↦ deriv (fun x ↦ H x s) t
  let S : Finset ℝ := (jumpIndices T).image (fun j : ℤ ↦ (j : ℝ))
  have hf_cont : ContinuousOn f (symInterval T) :=
    hcar.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, hs_mem⟩
  have hfL_cont : ContinuousOn f (Icc (-T) s) :=
    hf_cont.mono (by rw [symInterval_def]; exact Icc_subset_Icc_right hs.2.le)
  have hfR_cont : ContinuousOn f (Icc s T) :=
    hf_cont.mono (by rw [symInterval_def]; exact Icc_subset_Icc_left hs.1.le)
  have hderiv2L : ∀ x ∈ Ioo (-T) s, x ∉ (S : Set ℝ) → ∃ d : ℝ, HasDerivAt f' d x ∧ d ≤ 0 := by
    intro x hx hxS
    have hx_Ioo : x ∈ Ioo (-T) T := ⟨hx.1, hx.2.trans hs.2⟩
    have hx_not_jump : x ∉ jumpPoints T \ {0} := by
      intro hmem; apply hxS
      have hjp := hmem.1; rw [jumpPoints_def] at hjp
      rcases hjp with ⟨j, hj, rfl⟩; exact Finset.mem_image_of_mem _ hj
    refine ⟨-m * H (-x) s - M * H (piecewiseArg x) s,
      hcar.hasDerivAt_t_deriv s hs_mem x hx_Ioo hx.2.ne hx_not_jump, ?_⟩
    have h1 := hpos (-x) (mem_symInterval_iff.mpr ⟨by linarith [hx_Ioo.2], by linarith [hx_Ioo.1]⟩)
      s hs_mem
    have h3 := hpos (piecewiseArg x) (piecewiseArg_mem_symInterval hT.le
      (mem_symInterval_iff.mpr ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩)) s hs_mem
    nlinarith
  have hderiv2R : ∀ x ∈ Ioo s T, x ∉ (S : Set ℝ) → ∃ d : ℝ, HasDerivAt f' d x ∧ d ≤ 0 := by
    intro x hx hxS
    have hx_Ioo : x ∈ Ioo (-T) T := ⟨hs.1.trans hx.1, hx.2⟩
    have hx_not_jump : x ∉ jumpPoints T \ {0} := by
      intro hmem; apply hxS
      have hjp := hmem.1; rw [jumpPoints_def] at hjp
      rcases hjp with ⟨j, hj, rfl⟩; exact Finset.mem_image_of_mem _ hj
    refine ⟨-m * H (-x) s - M * H (piecewiseArg x) s,
      hcar.hasDerivAt_t_deriv s hs_mem x hx_Ioo hx.1.ne' hx_not_jump, ?_⟩
    have h1 := hpos (-x) (mem_symInterval_iff.mpr ⟨by linarith [hx_Ioo.2], by linarith [hx_Ioo.1]⟩)
      s hs_mem
    have h3 := hpos (piecewiseArg x) (piecewiseArg_mem_symInterval hT.le
      (mem_symInterval_iff.mpr ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩)) s hs_mem
    nlinarith
  have hL_conc : ConcaveOn ℝ (Icc (-T) s) f :=
    concaveOn_Icc_of_deriv_nonpos_off_finset S hfL_cont
      (fun x hx ↦ hcar.hasDerivAt_t s hs_mem x ⟨hx.1, hx.2.trans hs.2⟩ hx.2.ne)
      ((hcar.deriv_t_continuousOn s hs_mem).mono fun x hx ↦
        ⟨mem_symInterval_iff.mpr ⟨hx.1.le, (hx.2.trans hs.2).le⟩, hx.2.ne⟩) hderiv2L
  have hR_conc : ConcaveOn ℝ (Icc s T) f :=
    concaveOn_Icc_of_deriv_nonpos_off_finset S hfR_cont
      (fun x hx ↦ hcar.hasDerivAt_t s hs_mem x ⟨hs.1.trans hx.1, hx.2⟩ hx.1.ne')
      ((hcar.deriv_t_continuousOn s hs_mem).mono fun x hx ↦
        ⟨mem_symInterval_iff.mpr ⟨(hs.1.trans hx.1).le, hx.2.le⟩, hx.1.ne'⟩) hderiv2R
  have hfs_le_negT : f s ≤ f (-T) := by
    by_contra hlt
    push Not at hlt
    have hper : f T = f (-T) := hcar.periodic_t s hs_mem
    have htend := hcar.deriv_t_periodic_tendsto s hs
    have hd_pos := concaveOn_left_end_tendsto_pos hs.1 hfL_cont hL_conc
      (fun x hx ↦ hcar.hasDerivAt_t s hs_mem x ⟨hx.1, hx.2.trans hs.2⟩ hx.2.ne)
      htend.2 hlt
    have hd_neg := concaveOn_right_end_tendsto_neg hs.2 hfR_cont hR_conc
      (fun x hx ↦ hcar.hasDerivAt_t s hs_mem x ⟨hs.1.trans hx.1, hx.2⟩ hx.1.ne')
      htend.1 (hper.symm ▸ hlt)
    have hdeq := hcar.deriv_t_periodic s hs
    linarith
  have hfs_le_T : f s ≤ f T := by
    dsimp only [f]
    rw [hcar.periodic_t s hs_mem]
    exact hfs_le_negT
  intro t ht
  rw [mem_symInterval_iff] at ht
  rcases le_total t s with hts | hst
  · have hm := concaveOn_min_at_endpoints hL_conc ⟨ht.1, hts⟩
    exact (le_min hfs_le_negT le_rfl).trans hm
  · have hm := concaveOn_min_at_endpoints hR_conc ⟨hst, ht.2⟩
    exact (le_min le_rfl hfs_le_T).trans hm

/-- Proposition `\ref{posicion}` item 1 (`L711`): if `0 ≤ m`, `0 ≤ M`, `H` satisfies Proposition
`\ref{carah}`, and `0 < H(t, s)` everywhere on `[-T, T]²`, then the global minimum of `H` on
`[-T, T]²` is attained on the diagonal `t = s`. -/
theorem propPosicion_part1 {T m M : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hcar : SatisfiesPropCarah T m M H)
    (hpos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) :
    ∃ s ∈ symInterval T, ∀ t' ∈ symInterval T, ∀ s' ∈ symInterval T, H s s ≤ H t' s' := by
  have hdiag_le : ∀ s ∈ symInterval T, ∀ t ∈ symInterval T, H s s ≤ H t s := by
    intro s hs t ht
    have hcont1 : ContinuousOn (fun σ ↦ H σ σ) (symInterval T) :=
      hcar.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn
        fun σ hσ ↦ ⟨hσ, hσ⟩
    have hcont2 : ContinuousOn (fun σ ↦ H t σ) (symInterval T) :=
      hcar.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun σ hσ ↦ ⟨ht, hσ⟩
    let Sset : Set ℝ := {σ ∈ symInterval T | 0 ≤ H t σ - H σ σ}
    have hclosed : IsClosed Sset := by
      dsimp only [Sset]
      rw [symInterval_def] at hcont1 hcont2 ⊢
      exact (hcont2.sub hcont1).preimage_isClosed_of_isClosed isCompact_Icc.isClosed isClosed_Ici
    have hsub : Ioo (-T) T ⊆ Sset := fun σ hσ ↦
      ⟨mem_symInterval_iff.mpr ⟨hσ.1.le, hσ.2.le⟩,
        sub_nonneg.mpr (propPosicion_part1_Ioo hT hm hM hcar hpos hσ t ht)⟩
    have hcl : symInterval T ⊆ closure (Ioo (-T) T) := by
      rw [closure_Ioo (by linarith : (-T : ℝ) ≠ T), symInterval_def]
    have hmem : s ∈ Sset := (hclosed.closure_subset_iff.mpr hsub) (hcl hs)
    exact sub_nonneg.mp hmem.2
  have hdiag_cont : ContinuousOn (fun s ↦ H s s) (symInterval T) :=
    hcar.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hs, hs⟩
  have hne : (symInterval T).Nonempty := ⟨0, mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩⟩
  rw [symInterval_def] at hdiag_cont hne
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hdiag_cont
  refine ⟨s₀, mem_symInterval_iff.mpr hs₀, fun t' ht' s' hs' ↦ ?_⟩
  exact (hmin (mem_symInterval_iff.mp hs')).trans (hdiag_le s' hs' t' ht')

private lemma propPosicion_fixed_t_concave {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ symInterval T)
    (hg_cont : ContinuousOn g (symInterval T))
    (hderiv1 : ∀ s ∈ Ioo (-T) T, s ≠ t → s ∉ jumpPoints T → HasDerivAt g (deriv g s) s)
    (hderiv_cont : ContinuousOn (deriv g) {s ∈ symInterval T | s ≠ t ∧ s ∉ jumpPoints T})
    (hderiv2 : ∀ s ∈ Ioo (-T) T, s ∉ jumpPointsWith T t →
      ∃ d : ℝ, HasDerivAt (deriv g) d s ∧ d ≤ 0)
    (hper : g T = g (-T))
    (hderiv_per : t ∈ Ioo (-T) T → T ∉ jumpPoints T → deriv g T = deriv g (-T))
    (hderiv_tend : t ∈ Ioo (-T) T → T ∉ jumpPoints T →
      Tendsto (deriv g) (𝓝[<] T) (𝓝 (deriv g T)) ∧
      Tendsto (deriv g) (𝓝[>] (-T)) (𝓝 (deriv g (-T)))) :
    ∃ s ∈ symInterval T, (s ∈ jumpPoints T ∨ s = t) ∧ ∀ s' ∈ symInterval T, g s ≤ g s' := by
  classical
  let J : Finset ℝ := (jumpIndices T).image (fun j : ℤ ↦ (j : ℝ))
  let P : Finset ℝ := ({-T, T, t} ∪ J).filter (· ∈ symInterval T)
  let Q : Finset ℝ := ({t} ∪ J).filter (· ∈ symInterval T)
  have h0_mem_Q : (0 : ℝ) ∈ Q := by
    dsimp only [Q, J]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, ?_, Int.cast_zero⟩),
      mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩⟩
    rw [mem_jumpIndices_iff]
    exact ⟨neg_nonpos.mpr (Int.floor_nonneg.mpr hT.le), Int.floor_nonneg.mpr hT.le⟩
  have hQ_ne : Q.Nonempty := ⟨0, h0_mem_Q⟩
  have hP_iff : ∀ x : ℝ,
      x ∈ P ↔ (x = -T ∨ x = T ∨ x = t ∨ x ∈ jumpPoints T) ∧ x ∈ symInterval T := by
    intro x
    dsimp only [P, J]
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, jumpPoints_def]
    simp only [or_assoc]
    rfl
  have hQ_iff : ∀ x : ℝ, x ∈ Q ↔ (x = t ∨ x ∈ jumpPoints T) ∧ x ∈ symInterval T := by
    intro x
    dsimp only [Q, J]
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, jumpPoints_def]
    rfl
  have hinterval_min : ∀ a b : ℝ, a ∈ symInterval T → b ∈ symInterval T → a < b →
      (∀ x ∈ Ioo a b, x ∉ (P : Set ℝ)) →
      ∀ s ∈ Icc a b, min (g a) (g b) ≤ g s := by
    intro a b ha hb hab hdisj
    have ha' := mem_symInterval_iff.mp ha
    have hb' := mem_symInterval_iff.mp hb
    have hsub : Icc a b ⊆ symInterval T := by
      rw [symInterval_def]; exact Icc_subset_Icc ha'.1 hb'.2
    have hIoo_sub : Ioo a b ⊆ Ioo (-T) T := Ioo_subset_Ioo ha'.1 hb'.2
    have hnot_sing : ∀ x ∈ Ioo a b, x ≠ t ∧ x ∉ jumpPoints T := by
      intro x hx
      have hxP : x ∉ P := hdisj x hx
      rw [hP_iff] at hxP
      have hnot : ¬ (x = -T ∨ x = T ∨ x = t ∨ x ∈ jumpPoints T) :=
        fun h ↦ hxP ⟨h, hsub ⟨hx.1.le, hx.2.le⟩⟩
      push Not at hnot
      exact ⟨hnot.2.2.1, hnot.2.2.2⟩
    have hconc : ConcaveOn ℝ (Icc a b) g := by
      refine concaveOn_Icc_of_deriv_nonpos_off_finset ({-t} : Finset ℝ)
        (hg_cont.mono hsub)
        (fun x hx ↦ hderiv1 x (hIoo_sub hx) (hnot_sing x hx).1 (hnot_sing x hx).2)
        (hderiv_cont.mono fun x hx ↦ ⟨hsub ⟨hx.1.le, hx.2.le⟩, hnot_sing x hx⟩)
        fun x hx hxt ↦ ?_
      have hx_not_with : x ∉ jumpPointsWith T t := by
        rw [jumpPointsWith_def, mem_union, mem_insert_iff, mem_singleton_iff]
        push Not
        exact ⟨(hnot_sing x hx).2, (hnot_sing x hx).1, by simpa using hxt⟩
      exact hderiv2 x (hIoo_sub hx) hx_not_with
    exact fun s hs ↦ concaveOn_min_at_endpoints hconc hs
  have hP_le_all : ∀ s ∈ symInterval T, ∃ p ∈ P, g p ≤ g s := by
    intro s hs
    by_cases hsP : s ∈ P
    · exact ⟨s, hsP, le_rfl⟩
    · have hs' := mem_symInterval_iff.mp hs
      have hnegT_mem : -T ∈ P :=
        (hP_iff _).mpr ⟨Or.inl rfl, mem_symInterval_iff.mpr ⟨le_rfl, by linarith⟩⟩
      have hT_mem : T ∈ P :=
        (hP_iff _).mpr ⟨Or.inr (Or.inl rfl), mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩⟩
      have hs_ne_negT : s ≠ -T := fun h ↦ hsP (h ▸ hnegT_mem)
      have hs_ne_T : s ≠ T := fun h ↦ hsP (h ▸ hT_mem)
      let PL := P.filter (· < s)
      let PR := P.filter (s < ·)
      have hPL_ne : PL.Nonempty :=
        ⟨-T, Finset.mem_filter.mpr ⟨hnegT_mem, lt_of_le_of_ne hs'.1 hs_ne_negT.symm⟩⟩
      have hPR_ne : PR.Nonempty :=
        ⟨T, Finset.mem_filter.mpr ⟨hT_mem, lt_of_le_of_ne hs'.2 hs_ne_T⟩⟩
      let a := PL.max' hPL_ne
      let b := PR.min' hPR_ne
      have ha_mem := Finset.mem_filter.mp (Finset.max'_mem PL hPL_ne)
      have hb_mem := Finset.mem_filter.mp (Finset.min'_mem PR hPR_ne)
      have hdisj : ∀ x ∈ Ioo a b, x ∉ (P : Set ℝ) := by
        intro x hx hxP
        rcases lt_trichotomy x s with hxs | rfl | hsx
        · linarith [Finset.le_max' PL x (Finset.mem_filter.mpr ⟨hxP, hxs⟩), hx.1]
        · exact hsP hxP
        · linarith [Finset.min'_le PR x (Finset.mem_filter.mpr ⟨hxP, hsx⟩), hx.2]
      have hm := hinterval_min a b ((hP_iff a).mp ha_mem.1).2 ((hP_iff b).mp hb_mem.1).2
        (ha_mem.2.trans hb_mem.2) hdisj s ⟨ha_mem.2.le, hb_mem.2.le⟩
      rcases le_total (g a) (g b) with hab_le | hba_le
      · rw [min_eq_left hab_le] at hm
        exact ⟨a, ha_mem.1, hm⟩
      · rw [min_eq_right hba_le] at hm
        exact ⟨b, hb_mem.1, hm⟩
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := Finset.exists_min_image Q g hQ_ne
  have hq₀_prop : q₀ ∈ symInterval T ∧ (q₀ ∈ jumpPoints T ∨ q₀ = t) :=
    ⟨((hQ_iff q₀).mp hq₀_mem).2, ((hQ_iff q₀).mp hq₀_mem).1.symm⟩
  have hq₀_le_P : ∀ p ∈ P, g q₀ ≤ g p := by
    intro p hp
    by_cases hpQ : p ∈ Q
    · exact hq₀_min p hpQ
    · have hp1 := (hP_iff p).mp hp
      have hp' : p = -T ∨ p = T := by
        rcases hp1.1 with hp_eq | hp_eq | hrest
        · exact Or.inl hp_eq
        · exact Or.inr hp_eq
        · exact False.elim (hpQ ((hQ_iff p).mpr ⟨hrest, hp1.2⟩))
      by_cases hnegT_Q : -T ∈ Q
      · have hle_negT : g q₀ ≤ g (-T) := hq₀_min (-T) hnegT_Q
        have hle_T : g q₀ ≤ g T := hper.symm ▸ hle_negT
        rcases hp' with rfl | rfl <;> assumption
      · by_cases hT_Q : T ∈ Q
        · have hle_T : g q₀ ≤ g T := hq₀_min T hT_Q
          have hle_negT : g q₀ ≤ g (-T) := hper ▸ hle_T
          rcases hp' with rfl | rfl <;> assumption
        · have ht_Ioo : t ∈ Ioo (-T) T := by
            have ht' := mem_symInterval_iff.mp ht
            refine ⟨lt_of_le_of_ne ht'.1 ?_, lt_of_le_of_ne ht'.2 ?_⟩
            · intro h
              exact hnegT_Q ((hQ_iff (-T)).mpr
                ⟨Or.inl h, mem_symInterval_iff.mpr ⟨le_rfl, by linarith⟩⟩)
            · intro h
              exact hT_Q ((hQ_iff T).mpr
                ⟨Or.inl h.symm, mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩⟩)
          have hT_not_jump : T ∉ jumpPoints T := fun h ↦ hT_Q ((hQ_iff T).mpr
            ⟨Or.inr h, mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩⟩)
          let a' := Q.min' hQ_ne
          let b' := Q.max' hQ_ne
          have ha'_mem := Q.min'_mem hQ_ne
          have hb'_mem := Q.max'_mem hQ_ne
          have ha'_sym : a' ∈ symInterval T := ((hQ_iff a').mp ha'_mem).2
          have hb'_sym : b' ∈ symInterval T := ((hQ_iff b').mp hb'_mem).2
          have ha'_gt : -T < a' := lt_of_le_of_ne (mem_symInterval_iff.mp ha'_sym).1
            (fun h ↦ hnegT_Q (h ▸ ha'_mem))
          have hb'_lt : b' < T := lt_of_le_of_ne (mem_symInterval_iff.mp hb'_sym).2
            (fun h ↦ hT_Q (h ▸ hb'_mem))
          have ha'_lt_T : a' < T := lt_of_le_of_ne (mem_symInterval_iff.mp ha'_sym).2
            (fun h ↦ hT_Q (h ▸ ha'_mem))
          have hnegT_lt_b' : -T < b' := lt_of_le_of_ne (mem_symInterval_iff.mp hb'_sym).1
            (fun h ↦ hnegT_Q (h.symm ▸ hb'_mem))
          have hdisjL : ∀ x ∈ Ioo (-T) a', x ∉ (P : Set ℝ) := by
            intro x hx hxP
            have hx1 := (hP_iff x).mp (Finset.mem_coe.mp hxP)
            have hxQ : x ∈ Q := by
              refine (hQ_iff x).mpr ⟨?_, hx1.2⟩
              rcases hx1.1 with rfl | rfl | hrest
              · exact False.elim (lt_irrefl _ hx.1)
              · linarith [hx.2, hb'_lt]
              · exact hrest
            linarith [Finset.min'_le Q x hxQ, hx.2]
          have hdisjR : ∀ x ∈ Ioo b' T, x ∉ (P : Set ℝ) := by
            intro x hx hxP
            have hx1 := (hP_iff x).mp (Finset.mem_coe.mp hxP)
            have hxQ : x ∈ Q := by
              refine (hQ_iff x).mpr ⟨?_, hx1.2⟩
              rcases hx1.1 with rfl | rfl | hrest
              · linarith [hx.1, ha'_gt]
              · exact False.elim (lt_irrefl _ hx.2)
              · exact hrest
            linarith [Finset.le_max' Q x hxQ, hx.1]
          have hnot_singL : ∀ x ∈ Ioo (-T) a', x ≠ t ∧ x ∉ jumpPoints T := by
            intro x hx
            have hxP : x ∉ P := fun h ↦ hdisjL x hx (Finset.mem_coe.mpr h)
            rw [hP_iff] at hxP
            have hx_sym : x ∈ symInterval T :=
              mem_symInterval_iff.mpr
                ⟨hx.1.le, (hx.2.trans_le (mem_symInterval_iff.mp ha'_sym).2).le⟩
            have hnot : ¬ (x = -T ∨ x = T ∨ x = t ∨ x ∈ jumpPoints T) := fun h ↦ hxP ⟨h, hx_sym⟩
            push Not at hnot
            exact ⟨hnot.2.2.1, hnot.2.2.2⟩
          have hnot_singR : ∀ x ∈ Ioo b' T, x ≠ t ∧ x ∉ jumpPoints T := by
            intro x hx
            have hxP : x ∉ P := fun h ↦ hdisjR x hx (Finset.mem_coe.mpr h)
            rw [hP_iff] at hxP
            have hx_sym : x ∈ symInterval T :=
              mem_symInterval_iff.mpr
                ⟨(mem_symInterval_iff.mp hb'_sym).1.trans hx.1.le, hx.2.le⟩
            have hnot : ¬ (x = -T ∨ x = T ∨ x = t ∨ x ∈ jumpPoints T) := fun h ↦ hxP ⟨h, hx_sym⟩
            push Not at hnot
            exact ⟨hnot.2.2.1, hnot.2.2.2⟩
          have hgL_cont : ContinuousOn g (Icc (-T) a') :=
            hg_cont.mono (by rw [symInterval_def]; exact Icc_subset_Icc_right ha'_lt_T.le)
          have hgR_cont : ContinuousOn g (Icc b' T) :=
            hg_cont.mono (by rw [symInterval_def]; exact Icc_subset_Icc_left hnegT_lt_b'.le)
          have hderiv2L : ∀ x ∈ Ioo (-T) a', x ∉ (({-t} : Finset ℝ) : Set ℝ) →
              ∃ d : ℝ, HasDerivAt (deriv g) d x ∧ d ≤ 0 := by
            intro x hx hxt
            have hx_not_with : x ∉ jumpPointsWith T t := by
              rw [jumpPointsWith_def, mem_union, mem_insert_iff, mem_singleton_iff]
              push Not
              exact ⟨(hnot_singL x hx).2, (hnot_singL x hx).1, by simpa using hxt⟩
            exact hderiv2 x ⟨hx.1, hx.2.trans ha'_lt_T⟩ hx_not_with
          have hderiv2R : ∀ x ∈ Ioo b' T, x ∉ (({-t} : Finset ℝ) : Set ℝ) →
              ∃ d : ℝ, HasDerivAt (deriv g) d x ∧ d ≤ 0 := by
            intro x hx hxt
            have hx_not_with : x ∉ jumpPointsWith T t := by
              rw [jumpPointsWith_def, mem_union, mem_insert_iff, mem_singleton_iff]
              push Not
              exact ⟨(hnot_singR x hx).2, (hnot_singR x hx).1, by simpa using hxt⟩
            exact hderiv2 x ⟨hnegT_lt_b'.trans hx.1, hx.2⟩ hx_not_with
          have hL_conc : ConcaveOn ℝ (Icc (-T) a') g :=
            concaveOn_Icc_of_deriv_nonpos_off_finset ({-t} : Finset ℝ) hgL_cont
              (fun x hx ↦ hderiv1 x ⟨hx.1, hx.2.trans ha'_lt_T⟩
                (hnot_singL x hx).1 (hnot_singL x hx).2)
              (hderiv_cont.mono fun x hx ↦
                ⟨mem_symInterval_iff.mpr ⟨hx.1.le, (hx.2.trans ha'_lt_T).le⟩, hnot_singL x hx⟩)
              hderiv2L
          have hR_conc : ConcaveOn ℝ (Icc b' T) g :=
            concaveOn_Icc_of_deriv_nonpos_off_finset ({-t} : Finset ℝ) hgR_cont
              (fun x hx ↦ hderiv1 x ⟨hnegT_lt_b'.trans hx.1, hx.2⟩
                (hnot_singR x hx).1 (hnot_singR x hx).2)
              (hderiv_cont.mono fun x hx ↦
                ⟨mem_symInterval_iff.mpr ⟨(hnegT_lt_b'.trans hx.1).le, hx.2.le⟩, hnot_singR x hx⟩)
              hderiv2R
          have hnegT_ge : min (g a') (g b') ≤ g (-T) := by
            by_contra hlt
            push Not at hlt
            have htend := hderiv_tend ht_Ioo hT_not_jump
            have hd_pos := concaveOn_left_end_tendsto_pos ha'_gt hgL_cont hL_conc
              (fun x hx ↦ hderiv1 x ⟨hx.1, hx.2.trans ha'_lt_T⟩
                (hnot_singL x hx).1 (hnot_singL x hx).2)
              htend.2 (lt_min_iff.mp hlt).1
            have hd_neg := concaveOn_right_end_tendsto_neg hb'_lt hgR_cont hR_conc
              (fun x hx ↦ hderiv1 x ⟨hnegT_lt_b'.trans hx.1, hx.2⟩
                (hnot_singR x hx).1 (hnot_singR x hx).2)
              htend.1 (hper.symm ▸ (lt_min_iff.mp hlt).2)
            have hdeq := hderiv_per ht_Ioo hT_not_jump
            linarith
          have hq₀_le_min : g q₀ ≤ min (g a') (g b') :=
            le_min (hq₀_min a' ha'_mem) (hq₀_min b' hb'_mem)
          rcases hp' with rfl | rfl
          · exact hq₀_le_min.trans hnegT_ge
          · rw [hper]; exact hq₀_le_min.trans hnegT_ge
  refine ⟨q₀, hq₀_prop.1, hq₀_prop.2, fun s' hs' ↦ ?_⟩
  obtain ⟨p, hpP, hp_le⟩ := hP_le_all s' hs'
  exact (hq₀_le_P p hpP).trans hp_le

/-- Proposition `\ref{posicion}` item 2 (`L712`, positive case): if `0 ≤ m`, `H` satisfies
Proposition `\ref{carah}`, and `0 < H(t, s)` everywhere on `[-T, T]²`, then the global minimum
of `H` on `[-T, T]²` is attained at some `(t, s)` with `s ∈ D` (`I ∩ ℤ`) or `s = t`. -/
theorem propPosicion_part2_pos {T m M : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hm : 0 ≤ m) (hcar : SatisfiesPropCarah T m M H)
    (hpos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) :
    ∃ t ∈ symInterval T, ∃ s ∈ symInterval T, (s ∈ jumpPoints T ∨ s = t) ∧
      ∀ t' ∈ symInterval T, ∀ s' ∈ symInterval T, H t s ≤ H t' s' := by
  have hne : (symInterval T ×ˢ symInterval T).Nonempty :=
    ⟨(0, 0), ⟨mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩,
      mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩⟩⟩
  have hcomp : IsCompact (symInterval T ×ˢ symInterval T) := by
    rw [symInterval_def]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn hne hcar.continuousOn
  obtain ⟨s₁, hs₁, hs₁_loc, hs₁_min⟩ :=
    propPosicion_fixed_t_concave hT hp₀.1
      (hcar.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hp₀.1, hs⟩)
      (hcar.hasDerivAt_s p₀.1 hp₀.1)
      (hcar.deriv_s_continuousOn p₀.1 hp₀.1)
      (fun s hs hsw ↦ ⟨-m * H p₀.1 (-s), hcar.hasDerivAt_s_deriv p₀.1 hp₀.1 s hs hsw, by
        have h1 := hpos p₀.1 hp₀.1 (-s)
          (mem_symInterval_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        nlinarith⟩)
      (hcar.periodic_s p₀.1 hp₀.1)
      (hcar.deriv_s_periodic p₀.1)
      (hcar.deriv_s_periodic_tendsto p₀.1)
  refine ⟨p₀.1, hp₀.1, s₁, hs₁, hs₁_loc, fun t' ht' s' hs' ↦ ?_⟩
  have h1 : Function.uncurry H p₀ ≤ Function.uncurry H (t', s') := hmin ⟨ht', hs'⟩
  exact (hs₁_min p₀.2 hp₀.2).trans h1

/-- Proposition `\ref{posicion}` item 2 (`L712`, negative case): if `0 ≤ m`, `H` satisfies
Proposition `\ref{carah}`, and `H(t, s) < 0` everywhere on `[-T, T]²`, then the global maximum
of `H` on `[-T, T]²` is attained at some `(t, s)` with `s ∈ D` (`I ∩ ℤ`) or `s = t`. -/
theorem propPosicion_part2_neg {T m M : ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hm : 0 ≤ m) (hcar : SatisfiesPropCarah T m M H)
    (hneg : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, H t s < 0) :
    ∃ t ∈ symInterval T, ∃ s ∈ symInterval T, (s ∈ jumpPoints T ∨ s = t) ∧
      ∀ t' ∈ symInterval T, ∀ s' ∈ symInterval T, H t' s' ≤ H t s := by
  have hne : (symInterval T ×ˢ symInterval T).Nonempty :=
    ⟨(0, 0), ⟨mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩,
      mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩⟩⟩
  have hcomp : IsCompact (symInterval T ×ˢ symInterval T) := by
    rw [symInterval_def]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, hp₀, hmax⟩ := hcomp.exists_isMaxOn hne hcar.continuousOn
  have hderiv_eq : ∀ y : ℝ, deriv (fun z ↦ -H p₀.1 z) y = -deriv (fun z ↦ H p₀.1 z) y := by
    intro y
    rw [show (fun z ↦ -H p₀.1 z) = -(fun z ↦ H p₀.1 z) from rfl, deriv.neg]
  obtain ⟨s₁, hs₁, hs₁_loc, hs₁_min⟩ :=
    propPosicion_fixed_t_concave (g := fun z ↦ -H p₀.1 z) hT hp₀.1
      ((hcar.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hp₀.1, hs⟩).neg)
      (fun s hs hst hsj ↦ by
        rw [hderiv_eq s]; exact (hcar.hasDerivAt_s p₀.1 hp₀.1 s hs hst hsj).neg)
      ((hcar.deriv_s_continuousOn p₀.1 hp₀.1).neg.congr fun s _ ↦ hderiv_eq s)
      (fun s hs hsw ↦ by
        have hfun : deriv (fun z ↦ -H p₀.1 z) = fun y ↦ -deriv (fun z ↦ H p₀.1 z) y :=
          funext hderiv_eq
        rw [hfun]
        refine ⟨-(-m * H p₀.1 (-s)), (hcar.hasDerivAt_s_deriv p₀.1 hp₀.1 s hs hsw).neg, ?_⟩
        have h1 := hneg p₀.1 hp₀.1 (-s)
          (mem_symInterval_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        nlinarith)
      (by simp only [neg_inj]; exact hcar.periodic_s p₀.1 hp₀.1)
      (fun ht_Ioo hT_jp ↦ by
        rw [hderiv_eq T, hderiv_eq (-T), hcar.deriv_s_periodic p₀.1 ht_Ioo hT_jp])
      (fun ht_Ioo hT_jp ↦ by
        have hfun : deriv (fun z ↦ -H p₀.1 z) = fun y ↦ -deriv (fun z ↦ H p₀.1 z) y :=
          funext hderiv_eq
        rw [hfun]
        have ht := hcar.deriv_s_periodic_tendsto p₀.1 ht_Ioo hT_jp
        exact ⟨ht.1.neg, ht.2.neg⟩)
  refine ⟨p₀.1, hp₀.1, s₁, hs₁, hs₁_loc, fun t' ht' s' hs' ↦ ?_⟩
  have h1 : Function.uncurry H (t', s') ≤ Function.uncurry H p₀ := hmax ⟨ht', hs'⟩
  have h2 := hs₁_min p₀.2 hp₀.2
  dsimp only [Function.uncurry] at h1
  linarith

/-! ### Section 3: Explicit formula for `H_{m, M}` when `T ∈ (0, 1]` (`L631`) -/

private lemma piecewiseArgInt_eq_zero_of_Ioo_le_one {T r : ℝ} (hT1 : T ≤ 1)
    (hr : r ∈ Ioo (-T) T) : piecewiseArgInt r = 0 := by
  rw [piecewiseArgInt_def]
  rcases le_or_gt 0 r with hr0 | hr0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr0 h]
    exact Int.floor_eq_zero_iff.mpr ⟨hr0, hr.2.trans_le hT1⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr0), neg_eq_zero]
    exact Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith [hr.1]⟩

private lemma integral_greensMatrix_entry_le_one {T m : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) (l j : jumpIndices T) :
    (∫ r in (-T)..T, if piecewiseArgInt r = (j : ℤ) then greensGm T m (l : ℝ) r else 0) =
      if (j : ℤ) = 0 then 1 / m else 0 := by
  have hl_mem : (l : ℝ) ∈ symInterval T := by
    have hl := (mem_jumpIndices_iff).mp l.2
    refine mem_symInterval_iff.mpr ⟨?_, ?_⟩
    · have hfl : (⌊T⌋ : ℝ) ≤ T := Int.floor_le T
      have hcast : (-⌊T⌋ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.1
      linarith
    · have hfl : (⌊T⌋ : ℝ) ≤ T := Int.floor_le T
      have hcast : (l : ℝ) ≤ (⌊T⌋ : ℝ) := by exact_mod_cast hl.2
      linarith
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T →
      (if piecewiseArgInt r = (j : ℤ) then greensGm T m (l : ℝ) r else 0) =
        (if (j : ℤ) = 0 then greensGm T m (l : ℝ) r else 0) := by
    have hne : ({-T, T} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite {-T, T}).measure_zero volume
    filter_upwards [hne] with r hr_ne hr_int
    rw [uIoc_of_le (by linarith)] at hr_int
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hr_ne
    have hr_Ioo : r ∈ Ioo (-T) T :=
      ⟨lt_of_le_of_ne hr_int.1.le (Ne.symm hr_ne.1), lt_of_le_of_ne hr_int.2 hr_ne.2⟩
    rw [piecewiseArgInt_eq_zero_of_Ioo_le_one hT1 hr_Ioo]
    by_cases hj0 : (j : ℤ) = 0
    · simp [hj0]
    · have hj0' : (0 : ℤ) ≠ (j : ℤ) := Ne.symm hj0
      simp [hj0, hj0']
  rw [intervalIntegral.integral_congr_ae hae]
  by_cases hj0 : (j : ℤ) = 0
  · simp [hj0, integral_greensGm_eq_inv hT0 hm (l : ℝ) hl_mem]
  · simp [hj0]

/-- Explicit Green's function formula (`L631`) on `0 < T ≤ 1`: for every non-resonant `m` with
`m + M ≠ 0`, `greensHmm T m M` is well-defined via `greensHmmExplicit` and equals
`G_m(t, s) - (M / (m + M)) G_m(0, s)`. -/
theorem greensHmm_eq_of_le_one {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm : IsNonResonantSimp T m) (hmM : m + M ≠ 0) {t : ℝ} (ht : t ∈ symInterval T) (s : ℝ) :
    greensHmm T m M t s = greensGm T m t s - (M / (m + M)) * greensGm T m 0 s := by
  classical
  have hm0 : m ≠ 0 := hm.ne_zero
  have h0_idx : (0 : ℤ) ∈ jumpIndices T := by
    rw [mem_jumpIndices_iff]
    exact ⟨neg_nonpos.mpr (Int.floor_nonneg.mpr hT0.le), Int.floor_nonneg.mpr hT0.le⟩
  let idx0 : jumpIndices T := ⟨0, h0_idx⟩
  have hA_eq : ∀ l j : jumpIndices T,
      greensMatrix T m M l j =
        (if l = j then (1 : ℝ) else 0) + (if j = idx0 then M / m else 0) := by
    intro l j
    rw [greensMatrix_def, integral_greensMatrix_entry_le_one hT0 hT1 hm l j]
    have hj_iff : (j : ℤ) = 0 ↔ j = idx0 :=
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    by_cases hj : j = idx0
    · subst hj; simp [idx0, div_eq_mul_inv]
    · simp [hj, mt hj_iff.mp hj]
  let B : Matrix (jumpIndices T) (jumpIndices T) ℝ :=
    fun i j ↦ (if i = j then (1 : ℝ) else 0) - (if j = idx0 then M / (m + M) else 0)
  have hAB : greensMatrix T m M * B = 1 := by
    ext l j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hj : j = idx0
    · subst hj
      by_cases hl0 : l = idx0
      · subst hl0
        simp only [ite_true]
        rw [Finset.sum_eq_single idx0]
        · rw [hA_eq idx0 idx0]
          dsimp only [B]
          simp only [ite_true]
          field_simp [hm0, hmM]
          ring
        · intro i _ hi
          rw [hA_eq idx0 i]
          have hi' : idx0 ≠ i := Ne.symm hi
          simp [hi, hi']
        · intro h
          exact False.elim (h (Finset.mem_univ idx0))
      · simp only [hl0, ite_false]
        have hterm : ∀ i : jumpIndices T,
            greensMatrix T m M l i * B i idx0 =
              (if l = i then -(M / (m + M)) else 0) +
                (if i = idx0 then (M / m) * (1 - M / (m + M)) else 0) := by
          intro i
          rw [hA_eq l i]
          dsimp only [B]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          by_cases hi0 : i = idx0
          · subst hi0
            simp [hl0]
          · by_cases hli : l = i <;> simp [hi0, hli]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        field_simp [hm0, hmM]
        ring
    · have hterm : ∀ i : jumpIndices T,
          greensMatrix T m M l i * B i j = if i = j then greensMatrix T m M l j else 0 := by
        intro i
        dsimp only [B]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, sub_zero, mul_ite, mul_one, mul_zero]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hA_eq l j, ite_eq_right_iff.mpr fun h ↦ absurd h hj, add_zero]
  have hdet_unit : IsUnit (greensMatrix T m M).det := by
    refine isUnit_iff_exists_inv.mpr ⟨B.det, ?_⟩
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hinv_eq : (greensMatrix T m M)⁻¹ = B :=
    Matrix.inv_eq_right_inv hAB
  rw [greensHmm_of_nonResonant hm hdet_unit, greensHmmExplicit_def, hinv_eq]
  have hint_t : ∀ i : jumpIndices T,
      (∫ r in (-T)..T, if piecewiseArgInt r = (i : ℤ) then greensGm T m t r else 0) =
        if i = idx0 then 1 / m else 0 := by
    intro i
    have hi_iff : (i : ℤ) = 0 ↔ i = idx0 :=
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T →
        (if piecewiseArgInt r = (i : ℤ) then greensGm T m t r else 0) =
          (if (i : ℤ) = 0 then greensGm T m t r else 0) := by
      have hne : ({-T, T} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite {-T, T}).measure_zero volume
      filter_upwards [hne] with r hr_ne hr_int
      rw [uIoc_of_le (by linarith)] at hr_int
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hr_ne
      have hr_Ioo : r ∈ Ioo (-T) T :=
        ⟨lt_of_le_of_ne hr_int.1.le (Ne.symm hr_ne.1), lt_of_le_of_ne hr_int.2 hr_ne.2⟩
      rw [piecewiseArgInt_eq_zero_of_Ioo_le_one hT1 hr_Ioo]
      by_cases hi0 : (i : ℤ) = 0
      · simp [hi0]
      · have hi0' : (0 : ℤ) ≠ (i : ℤ) := Ne.symm hi0
        simp [hi0, hi0']
    rw [intervalIntegral.integral_congr_ae hae]
    by_cases hi : i = idx0
    · subst hi; simp [idx0, integral_greensGm_eq_inv hT0 hm t ht]
    · simp [hi, mt hi_iff.mp hi]
  simp_rw [hint_t]
  have hsum_i : ∀ j : jumpIndices T,
      (∑ i : jumpIndices T,
        greensGm T m (j : ℝ) s * B i j * (if i = idx0 then 1 / m else 0)) =
      greensGm T m (j : ℝ) s * B idx0 j * (1 / m) := by
    intro j
    rw [Finset.sum_eq_single idx0]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact False.elim (h (Finset.mem_univ idx0))
  simp_rw [hsum_i]
  have hsum_j :
      (∑ j : jumpIndices T, greensGm T m (j : ℝ) s * B idx0 j * (1 / m)) =
      greensGm T m 0 s * (1 - M / (m + M)) * (1 / m) := by
    rw [Finset.sum_eq_single idx0]
    · dsimp only [B, idx0]
      simp
    · intro j _ hj
      have hj' : idx0 ≠ j := Ne.symm hj
      dsimp only [B]
      simp [hj, hj']
    · intro h
      exact False.elim (h (Finset.mem_univ idx0))
  rw [hsum_j]
  have halg : M * (greensGm T m 0 s * (1 - M / (m + M)) * (1 / m)) =
      M / (m + M) * greensGm T m 0 s := by
    field_simp [hm0, hmM]
    ring
  rw [halg]

end Papers.arxiv_2601_13291
