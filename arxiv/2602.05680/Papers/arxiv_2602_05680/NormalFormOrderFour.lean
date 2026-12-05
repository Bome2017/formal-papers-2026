module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_05680.ActionDerivatives
public import Papers.arxiv_2602_05680.FloquetJordan
public import Papers.arxiv_2602_05680.NormalForm
public import Papers.arxiv_2602_05680.NormalFormJets
public import Papers.arxiv_2602_05680.NormalFormKappa
public import Papers.arxiv_2602_05680.NormalFormReduction
public import Papers.arxiv_2602_05680.NormalFormSolv
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.PrimaryODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-!
# Appendix B Order `O(ε⁴)` Reduction & Codimension-Two Normal Form `(4.1)`

Formalizes Sections 4–5 of the Appendix B / Section 4 multiscale normal-form reduction in
`arXiv:2602.05680`:
1. `taylorJetCoeff_twoScaleResidual_4` and `taylorJetCoeff_twoScaleResidual_4_zero` (`(B-3)`):
   explicit `O(ε⁴)` Taylor jet expansion `L(0)(w₄ - c₃ q û_{zk}) + q² q_X Υ + q_{XXX} 𝒯 + Solv`.
2. `periodicInnerProd_uz_order4_jet_eq_codim2NormalFormResidual`: Fredholm projection of the
   `O(ε⁴)` Taylor jet against `û_z` equals `codim2NormalFormResidual 𝒦 A_{kkk} q X` (`(4.1)`).
3. `order4_jet_solvable_iff_codim2NormalFormResidual` and
   `order4_jet_solvable_iff_floquetTerminationCoeff`: smooth `2π`-periodic `O(ε⁴)` correction
   `w₄X` exists iff `𝒦 q_{XXX} + (1/2) A_{kkk} q² q_X = 0` (`(4.1)` / `(3.16)`).
   (See `normalFormReduction_nonlinear_witness` in `NormalFormWitness.lean` for the full
   nonlinear joint-hypothesis witness.)

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. `O(ε⁴)` Taylor Jet Expansion (`(B-3)`) -/

section OrderFour

/-- **`O(ε⁴)` Taylor jet expansion (Appendix B, `(B-3)`)**: substituting
`w₂(Z, X) = deriv q X * ξ₃ Z` and
`w₃(Z, X) = q X * deriv q X * ξ₃k Z + iteratedDeriv 2 q X * ξ₄ Z + c₃ * deriv (û k₀) Z`,
the fourth `ε`-Taylor coefficient of `twoScaleFourthOrderResidual` at `(Z, X)` equals
`L(0)(w₄ - c₃ q û_{zk}) + q² q_X Υ + q_{XXX} 𝒯 + Solv`. -/
theorem taylorJetCoeff_twoScaleResidual_4 {Iε I JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ c₃ : ℝ}
    {V' V'' V''' V'''' V''''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    {ξ₃ ξ₃k ξ₄ : ℝ → ℝ} (hξ₃_cd : ContDiff ℝ ∞ ξ₃) (hξ₃k_cd : ContDiff ℝ ∞ ξ₃k)
    (hξ₄_cd : ContDiff ℝ ∞ ξ₄)
    {w₄ : ℝ → ℝ → ℝ} (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q
        (fun z x ↦ deriv q x * ξ₃ z)
        (fun z x ↦ q x * deriv q x * ξ₃k z + iteratedDeriv 2 q x * ξ₄ z +
          c₃ * deriv (û k₀) z)
        w₄ ε p.1 p.2) Z X) =
      rescaledLinOp σ k₀ V'' (û k₀)
        (fun z ↦ w₄ z X - c₃ * q X * familyMixedDeriv û 1 1 k₀ z) Z +
      q X ^ 2 * deriv q X * normalFormUpsilon σ k₀ V''' V'''' û ξ₃ ξ₃k Z +
      iteratedDeriv 3 q X * normalFormDispersionVec σ k₀ û ξ₃ ξ₄ Z +
      normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃ ξ₃k ξ₄ X Z := by
  have hk0 : k₀ ∈ I := by simpa using hmap 0 h0 X hX
  have hΩ : IsOpen ((Set.univ : Set ℝ) ×ˢ JX) := isOpen_univ.prod hJX
  have hq' : ContDiffOn ℝ ∞ q (Prod.snd '' ((Set.univ : Set ℝ) ×ˢ JX)) := by
    rwa [snd_image_univ_prod]
  have hp : (Z, X) ∈ (Set.univ : Set ℝ) ×ˢ JX := ⟨Set.mem_univ Z, hX⟩
  have hq1 : ContDiffOn ℝ ∞ (deriv q) JX := contDiffOn_deriv_open hJX hq
  have hq2 : ContDiffOn ℝ ∞ (iteratedDeriv 2 q) JX := contDiffOn_iteratedDeriv_open hJX hq 2
  have hcd_u := fun n m ↦ contDiff_familyMixedDeriv_infty_red hI hk0 hu n m
  have hduz : ContDiff ℝ ∞ (deriv (û k₀)) := contDiff_deriv_infty_red (contDiff_slice_fst hk0 hu)
  let w₂ : ℝ → ℝ → ℝ := fun z x ↦ deriv q x * ξ₃ z
  let w₃ : ℝ → ℝ → ℝ := fun z x ↦
    q x * deriv q x * ξ₃k z + iteratedDeriv 2 q x * ξ₄ z + c₃ * deriv (û k₀) z
  have hw₂ : ContDiffOn ℝ ∞ (Function.uncurry w₂) (Set.univ ×ˢ JX) := contDiffOn_sep hq1 hξ₃_cd
  have hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX) :=
    ((contDiffOn_sep (hq.mul hq1) hξ₃k_cd).add (contDiffOn_sep hq2 hξ₄_cd)).add
      (contDiffOn_const.mul (hduz.contDiffOn.comp contDiffOn_fst fun _ _ ↦ Set.mem_univ _))
  let H : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2
  have hH := contDiffOn_multiscaleAnsatz hu hq hw₂ hw₃ hw₄ hmap
  have hh_eps : ContDiffOn ℝ ∞ (fun ε ↦ H ε (Z, X)) Iε :=
    hH.comp (contDiffOn_id.prodMk contDiffOn_const) fun ε hε ↦ ⟨hε, Set.mem_univ Z, hX⟩
  have hVcd := contDiffAt_comp_hasDeriv_four hIε h0 hV1 hV2 hV3 hV4 hh_eps
  have hV4_jet : taylorJetCoeff 4 (fun ε ↦ V' (H ε (Z, X))) =
      V'' (H 0 (Z, X)) * taylorJetCoeff 4 (fun ε ↦ H ε (Z, X)) +
      V''' (H 0 (Z, X)) * (taylorJetCoeff 1 (fun ε ↦ H ε (Z, X)) *
        taylorJetCoeff 3 (fun ε ↦ H ε (Z, X)) +
        (1 / 2 : ℝ) * taylorJetCoeff 2 (fun ε ↦ H ε (Z, X)) ^ 2) +
      (1 / 2 : ℝ) * V'''' (H 0 (Z, X)) * taylorJetCoeff 1 (fun ε ↦ H ε (Z, X)) ^ 2 *
        taylorJetCoeff 2 (fun ε ↦ H ε (Z, X)) +
      (1 / 24 : ℝ) * V''''' (H 0 (Z, X)) * taylorJetCoeff 1 (fun ε ↦ H ε (Z, X)) ^ 4 := by
    have h4 := (taylorJetCoeff_comp_deriv4 hIε h0 hV1 hV2 hV3 hV4 hh_eps).2.2.2.2
    dsimp only at h4
    simpa only [taylorJetCoeff_zero] using h4
  have hsplit := taylorJetCoeff_twoScaleResidual_split (σ := σ) (k₀ := k₀) hIε h0 hJX hq hH
    (m := 3) hX hVcd.1 hVcd.2
  let c : ℕ → ℝ × ℝ → ℝ := fun j p ↦ taylorJetCoeff j (fun ε ↦ H ε p)
  have hc0 : EqOn (c 0) (fun p ↦ û k₀ p.1) (Set.univ ×ˢ JX) := fun p hp' ↦
    (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).1
  have hc1 : EqOn (c 1) (fun p ↦ q p.2 * familyMixedDeriv û 1 0 k₀ p.1) (Set.univ ×ˢ JX) :=
    fun p hp' ↦ (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).2.1
  have hc2 : EqOn (c 2) (fun p ↦ (1 / 2 : ℝ) * q p.2 ^ 2 * familyMixedDeriv û 2 0 k₀ p.1 +
      deriv q p.2 * ξ₃ p.1) (Set.univ ×ˢ JX) := fun p hp' ↦
    (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).2.2.1
  have hc3 : EqOn (c 3) (fun p ↦ (((1 / 6 : ℝ) * q p.2 ^ 3 * familyMixedDeriv û 3 0 k₀ p.1 +
      (q p.2 * deriv q p.2) * ξ₃k p.1) + iteratedDeriv 2 q p.2 * ξ₄ p.1) +
      c₃ * familyMixedDeriv û 0 1 k₀ p.1) (Set.univ ×ˢ JX) := fun p hp' ↦ by
    have h := (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).2.2.2.1
    dsimp only [c, H, w₃] at h ⊢; rw [h, familyMixedDeriv_zero_one]; ring
  have hc4 : EqOn (c 4) (fun p ↦ (1 / 24 : ℝ) * q p.2 ^ 4 * familyMixedDeriv û 4 0 k₀ p.1 +
      w₄ p.1 p.2) (Set.univ ×ˢ JX) := fun p hp' ↦
    (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).2.2.2.2
  have hcd := fun j ↦ contDiffOn_taylorJetCoeff hIε h0 hΩ (H := H) hH j
  have hcd_w4 : ContDiff ℝ ∞ (fun z ↦ w₄ z X) := contDiff_slice_w hw₄ hX
  have hcd_ξ₃1 := contDiff_deriv_infty_red hξ₃_cd
  have hcd_ξ₃2 := contDiff_iteratedDeriv_infty_red hξ₃_cd 2
  have hcd_ξ₃k1 := contDiff_deriv_infty_red hξ₃k_cd
  have hcd_ξ₄1 := contDiff_deriv_infty_red hξ₄_cd
  have hdq0 : HasDerivAt q (deriv q X) X :=
    ((hq.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
  have hdq1 : HasDerivAt (deriv q) (iteratedDeriv 2 q X) X := by
    have h := ((hq1.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
    rwa [show deriv (deriv q) X = iteratedDeriv 2 q X by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hdq2 : HasDerivAt (iteratedDeriv 2 q) (iteratedDeriv 3 q X) X := by
    have h := ((hq2.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
    rwa [show deriv (iteratedDeriv 2 q) X = iteratedDeriv 3 q X by rw [← iteratedDeriv_succ]] at h
  have hdq3 : HasDerivAt (fun x ↦ (1 / 6 : ℝ) * q x ^ 3)
      ((1 / 2 : ℝ) * q X ^ 2 * deriv q X) X :=
    ((hdq0.fun_pow 3).const_mul (1 / 6 : ℝ)).congr_deriv (by ring)
  have hdqq1 : HasDerivAt (fun x ↦ q x * deriv q x)
      (deriv q X ^ 2 + q X * iteratedDeriv 2 q X) X :=
    (hdq0.fun_mul hdq1).congr_deriv (by ring)
  have hD1c3 : ∀ z, multiscaleSlowDeriv q (c 3) (z, X) =
      ((((1 / 6 : ℝ) * q X ^ 4 * familyMixedDeriv û 3 1 k₀ z +
        ((1 / 2 : ℝ) * q X ^ 2 * deriv q X) * familyMixedDeriv û 3 0 k₀ z) +
      ((q X ^ 2 * deriv q X) * deriv ξ₃k z +
        (deriv q X ^ 2 + q X * iteratedDeriv 2 q X) * ξ₃k z)) +
      ((q X * iteratedDeriv 2 q X) * deriv ξ₄ z + iteratedDeriv 3 q X * ξ₄ z)) +
      (c₃ * q X) * familyMixedDeriv û 0 2 k₀ z := fun z ↦ by
    have hcA := contDiffOn_sep
      (((contDiffOn_const (c := (1 / 6 : ℝ))).mul (hq.pow 3)).of_le (by simp))
      ((hcd_u 3 0).of_le (by simp)) (n := (1 : ℕ))
    have hcB := contDiffOn_sep ((hq.mul hq1).of_le (by simp)) (hξ₃k_cd.of_le (by simp)) (n :=
      (1 : ℕ))
    have hcC := contDiffOn_sep (hq2.of_le (by simp)) (hξ₄_cd.of_le (by simp)) (n := (1 : ℕ))
    have hcD := contDiffOn_sep contDiffOn_const ((hcd_u 0 1).of_le (by simp)) (JX := JX)
      (a := fun _ ↦ c₃) (n := (1 : ℕ))
    rw [multiscaleSlowDeriv_congrOn hΩ ⟨Set.mem_univ z, hX⟩ hc3,
      multiscaleSlowDeriv_add hΩ ((hcA.add hcB).add hcC) hcD ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_add hΩ (hcA.add hcB) hcC ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_add hΩ hcA hcB ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_sep q (fun x ↦ (1 / 6 : ℝ) * q x ^ 3) (familyMixedDeriv û 3 0 k₀)
        hdq3.differentiableAt,
      multiscaleSlowDeriv_sep q (fun x ↦ q x * deriv q x) ξ₃k hdqq1.differentiableAt,
      multiscaleSlowDeriv_sep q (iteratedDeriv 2 q) ξ₄ hdq2.differentiableAt,
      multiscaleSlowDeriv_const_mul, multiscaleSlowDeriv_fst,
      hdq3.deriv, hdqq1.deriv, hdq2.deriv, ← familyMixedDeriv_succ_snd û 3 0 k₀ z,
      ← familyMixedDeriv_succ_snd û 0 1 k₀ z]; ring
  have hD12c2 : ∀ z, (multiscaleSlowDeriv q)^[2] (c 2) (z, X) =
      (((1 / 2 : ℝ) * q X ^ 4 * familyMixedDeriv û 2 2 k₀ z +
        ((5 / 2 : ℝ) * q X ^ 2 * deriv q X) * familyMixedDeriv û 2 1 k₀ z) +
        (deriv q X ^ 2 + q X * iteratedDeriv 2 q X) * familyMixedDeriv û 2 0 k₀ z) +
      (((q X ^ 2 * deriv q X) * iteratedDeriv 2 ξ₃ z +
        (deriv q X ^ 2 + 2 * q X * iteratedDeriv 2 q X) * deriv ξ₃ z) +
        iteratedDeriv 3 q X * ξ₃ z) := fun z ↦ by
    have hcA := contDiffOn_sep
      (((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hq.pow 2)).of_le (by simp))
      ((hcd_u 2 0).of_le (by simp)) (n := (2 : ℕ))
    have hcB := contDiffOn_sep (hq1.of_le (by simp)) (hξ₃_cd.of_le (by simp)) (n := (2 : ℕ))
    have hqsq_d1 : deriv (fun x ↦ (1 / 2 : ℝ) * q x ^ 2) X = q X * deriv q X :=
      (((hdq0.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
    have hqsq_d2 : iteratedDeriv 2 (fun x ↦ (1 / 2 : ℝ) * q x ^ 2) X =
        deriv q X ^ 2 + q X * iteratedDeriv 2 q X := by
      have hev : deriv (fun x ↦ (1 / 2 : ℝ) * q x ^ 2) =ᶠ[𝓝 X] fun x ↦ q x * deriv q x := by
        filter_upwards [hJX.mem_nhds hX] with x hx
        have hdx := ((hq.contDiffAt (hJX.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
        exact (((hdx.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hdqq1.deriv]
    rw [multiscaleSlowDeriv_iterate_congrOn hΩ 2 hc2 ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_iterate_add hΩ hq' 2 hcA hcB ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_iterate2_sep hJX hq (contDiffOn_const.mul (hq.pow 2)) (hcd_u 2 0) hX,
      multiscaleSlowDeriv_iterate2_sep hJX hq hq1 hξ₃_cd hX,
      hqsq_d1, hqsq_d2, hdq1.deriv, iteratedDeriv_deriv_eq_succ_red q 2 X,
      familyMixedDeriv_iteratedDeriv_snd_red (r := 2), ← familyMixedDeriv_succ_snd û 2 0 k₀ z]
    simp only [Nat.zero_add]; ring
  have hD13c1 : ∀ z, (multiscaleSlowDeriv q)^[3] (c 1) (z, X) =
      ((q X ^ 4 * familyMixedDeriv û 1 3 k₀ z +
        (6 * q X ^ 2 * deriv q X) * familyMixedDeriv û 1 2 k₀ z) +
        (3 * deriv q X ^ 2 + 4 * q X * iteratedDeriv 2 q X) * familyMixedDeriv û 1 1 k₀ z) +
      iteratedDeriv 3 q X * familyMixedDeriv û 1 0 k₀ z := fun z ↦ by
    rw [multiscaleSlowDeriv_iterate_congrOn hΩ 3 hc1 ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_iterate3_q_mul hJX hq (hcd_u 1 0) hX,
      familyMixedDeriv_iteratedDeriv_snd_red (r := 3),
      familyMixedDeriv_iteratedDeriv_snd_red (r := 2), ← familyMixedDeriv_succ_snd û 1 0 k₀ z]
  have hD14c0 : (multiscaleSlowDeriv q)^[4] (c 0) (Z, X) =
      q X ^ 4 * familyMixedDeriv û 0 4 k₀ Z +
      6 * q X ^ 2 * deriv q X * familyMixedDeriv û 0 3 k₀ Z +
      (3 * deriv q X ^ 2 + 4 * q X * iteratedDeriv 2 q X) * familyMixedDeriv û 0 2 k₀ Z +
      iteratedDeriv 3 q X * familyMixedDeriv û 0 1 k₀ Z := by
    rw [multiscaleSlowDeriv_iterate_congrOn hΩ 4 hc0 hp,
      multiscaleSlowDeriv_iterate_fst_eq hJX 3 hp,
      multiscaleSlowDeriv_iterate3_q_mul hJX hq hduz hX,
      show deriv (û k₀) = familyMixedDeriv û 0 1 k₀ from
        funext fun w ↦ (familyMixedDeriv_zero_one û k₀ w).symm,
      familyMixedDeriv_iteratedDeriv_snd_red (r := 3),
      familyMixedDeriv_iteratedDeriv_snd_red (r := 2), ← familyMixedDeriv_succ_snd û 0 1 k₀ Z]
  have hD0m_c4 : ∀ m, (twoScaleD0 k₀)^[m] (c 4) (Z, X) =
      k₀ ^ m * ((1 / 24 : ℝ) * q X ^ 4 * familyMixedDeriv û 4 m k₀ Z +
        iteratedDeriv m (fun z ↦ w₄ z X) Z) := fun m ↦ by
    rw [twoScaleD0_iterate_eq_of_slice ((hcd 4).of_le (by simp)) hX
        (fun z ↦ hc4 ⟨Set.mem_univ z, hX⟩) Z]
    dsimp only
    rw [iteratedDeriv_add_infty (contDiff_const.mul (hcd_u 4 0)) hcd_w4 Z,
      iteratedDeriv_const_mul_field, familyMixedDeriv_iteratedDeriv_snd_red]; simp
  have hD0m_D1c3 : ∀ m, (twoScaleD0 k₀)^[m] (multiscaleSlowDeriv q (c 3)) (Z, X) =
      k₀ ^ m * (((((1 / 6 : ℝ) * q X ^ 4 * familyMixedDeriv û 3 (1 + m) k₀ Z +
          ((1 / 2 : ℝ) * q X ^ 2 * deriv q X) * familyMixedDeriv û 3 m k₀ Z) +
        ((q X ^ 2 * deriv q X) * iteratedDeriv (m + 1) ξ₃k Z +
          (deriv q X ^ 2 + q X * iteratedDeriv 2 q X) * iteratedDeriv m ξ₃k Z)) +
        ((q X * iteratedDeriv 2 q X) * iteratedDeriv (m + 1) ξ₄ Z +
          iteratedDeriv 3 q X * iteratedDeriv m ξ₄ Z)) +
        (c₃ * q X) * familyMixedDeriv û 0 (2 + m) k₀ Z) := fun m ↦ by
    have cd12 : ContDiff ℝ ∞ (fun z ↦
        (1 / 6 : ℝ) * q X ^ 4 * familyMixedDeriv û 3 1 k₀ z +
          ((1 / 2 : ℝ) * q X ^ 2 * deriv q X) * familyMixedDeriv û 3 0 k₀ z) :=
      (contDiff_const.mul (hcd_u 3 1)).add (contDiff_const.mul (hcd_u 3 0))
    have cd34 : ContDiff ℝ ∞ (fun z ↦
        (q X ^ 2 * deriv q X) * deriv ξ₃k z +
          (deriv q X ^ 2 + q X * iteratedDeriv 2 q X) * ξ₃k z) :=
      (contDiff_const.mul hcd_ξ₃k1).add (contDiff_const.mul hξ₃k_cd)
    have cd56 : ContDiff ℝ ∞ (fun z ↦
        (q X * iteratedDeriv 2 q X) * deriv ξ₄ z + iteratedDeriv 3 q X * ξ₄ z) :=
      (contDiff_const.mul hcd_ξ₄1).add (contDiff_const.mul hξ₄_cd)
    rw [twoScaleD0_iterate_eq_of_slice
        (contDiffOn_multiscaleSlowDeriv hΩ (hq'.of_le (by simp)) ((hcd 3).of_le (by simp)) le_rfl)
        hX hD1c3 Z,
      iteratedDeriv_add_infty ((cd12.add cd34).add cd56) (contDiff_const.mul (hcd_u 0 2)) Z,
      iteratedDeriv_add_infty (cd12.add cd34) cd56 Z, iteratedDeriv_add_infty cd12 cd34 Z,
      iteratedDeriv_add_cmul (hcd_u 3 1) (hcd_u 3 0) Z,
      iteratedDeriv_add_cmul hcd_ξ₃k1 hξ₃k_cd Z, iteratedDeriv_add_cmul hcd_ξ₄1 hξ₄_cd Z,
      iteratedDeriv_const_mul_field, familyMixedDeriv_iteratedDeriv_snd_red,
      familyMixedDeriv_iteratedDeriv_snd_red, familyMixedDeriv_iteratedDeriv_snd_red,
      iteratedDeriv_deriv_eq_succ_red, iteratedDeriv_deriv_eq_succ_red]; simp
  have hD02_D12c2 : (twoScaleD0 k₀)^[2] ((multiscaleSlowDeriv q)^[2] (c 2)) (Z, X) =
      k₀ ^ 2 * ((((1 / 2 : ℝ) * q X ^ 4 * familyMixedDeriv û 2 4 k₀ Z +
          ((5 / 2 : ℝ) * q X ^ 2 * deriv q X) * familyMixedDeriv û 2 3 k₀ Z) +
          (deriv q X ^ 2 + q X * iteratedDeriv 2 q X) * familyMixedDeriv û 2 2 k₀ Z) +
        (((q X ^ 2 * deriv q X) * iteratedDeriv 4 ξ₃ Z +
          (deriv q X ^ 2 + 2 * q X * iteratedDeriv 2 q X) * iteratedDeriv 3 ξ₃ Z) +
          iteratedDeriv 3 q X * iteratedDeriv 2 ξ₃ Z)) := by
    have cd12 : ContDiff ℝ ∞ (fun z ↦
        (1 / 2 : ℝ) * q X ^ 4 * familyMixedDeriv û 2 2 k₀ z +
          ((5 / 2 : ℝ) * q X ^ 2 * deriv q X) * familyMixedDeriv û 2 1 k₀ z) :=
      (contDiff_const.mul (hcd_u 2 2)).add (contDiff_const.mul (hcd_u 2 1))
    have cd45 : ContDiff ℝ ∞ (fun z ↦
        (q X ^ 2 * deriv q X) * iteratedDeriv 2 ξ₃ z +
          (deriv q X ^ 2 + 2 * q X * iteratedDeriv 2 q X) * deriv ξ₃ z) :=
      (contDiff_const.mul hcd_ξ₃2).add (contDiff_const.mul hcd_ξ₃1)
    have hid22 : iteratedDeriv 2 (iteratedDeriv 2 ξ₃) Z = iteratedDeriv 4 ξ₃ Z := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
        iteratedDeriv_eq_iterate]
    rw [twoScaleD0_iterate_eq_of_slice
        (contDiffOn_multiscaleSlowDeriv_iterate hΩ hq' 2 ((hcd 2).of_le (by simp)) le_rfl)
        hX hD12c2 Z,
      iteratedDeriv_add_infty (cd12.add (contDiff_const.mul (hcd_u 2 0)))
        (cd45.add (contDiff_const.mul hξ₃_cd)) Z,
      iteratedDeriv_add_infty cd12 (contDiff_const.mul (hcd_u 2 0)) Z,
      iteratedDeriv_add_infty cd45 (contDiff_const.mul hξ₃_cd) Z,
      iteratedDeriv_add_cmul (hcd_u 2 2) (hcd_u 2 1) Z,
      iteratedDeriv_add_cmul hcd_ξ₃2 hcd_ξ₃1 Z,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      familyMixedDeriv_iteratedDeriv_snd_red, familyMixedDeriv_iteratedDeriv_snd_red,
      familyMixedDeriv_iteratedDeriv_snd_red, hid22,
      iteratedDeriv_deriv_eq_succ_red]
  have hD01_D13c1 : twoScaleD0 k₀ ((multiscaleSlowDeriv q)^[3] (c 1)) (Z, X) =
      k₀ * (((q X ^ 4 * familyMixedDeriv û 1 4 k₀ Z +
          (6 * q X ^ 2 * deriv q X) * familyMixedDeriv û 1 3 k₀ Z) +
          (3 * deriv q X ^ 2 + 4 * q X * iteratedDeriv 2 q X) * familyMixedDeriv û 1 2 k₀ Z) +
        iteratedDeriv 3 q X * familyMixedDeriv û 1 1 k₀ Z) := by
    have cd12 : ContDiff ℝ ∞ (fun z ↦
        q X ^ 4 * familyMixedDeriv û 1 3 k₀ z +
          (6 * q X ^ 2 * deriv q X) * familyMixedDeriv û 1 2 k₀ z) :=
      (contDiff_const.mul (hcd_u 1 3)).add (contDiff_const.mul (hcd_u 1 2))
    have h := twoScaleD0_iterate_eq_of_slice (k₀ := k₀) (m := 1)
      (contDiffOn_multiscaleSlowDeriv_iterate hΩ hq' 3 ((hcd 1).of_le (by simp)) le_rfl)
      hX hD13c1 Z
    rw [Function.iterate_one, pow_one,
      iteratedDeriv_add_infty (cd12.add (contDiff_const.mul (hcd_u 1 1)))
        (contDiff_const.mul (hcd_u 1 0)) Z,
      iteratedDeriv_add_infty cd12 (contDiff_const.mul (hcd_u 1 1)) Z,
      iteratedDeriv_add_cmul (hcd_u 1 3) (hcd_u 1 2) Z,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      familyMixedDeriv_iteratedDeriv_snd_red, familyMixedDeriv_iteratedDeriv_snd_red,
      familyMixedDeriv_iteratedDeriv_snd_red, familyMixedDeriv_iteratedDeriv_snd_red] at h
    exact h
  have hj4 := (taylorJetCoeff_twoScaleDerivOp_four hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).2.2.2.2
  have hj2 := (taylorJetCoeff_twoScaleDerivOp_two hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).2.2 2
  have hD01 := hD0m_D1c3 1
  rw [Function.iterate_one, pow_one, iteratedDeriv_one, iteratedDeriv_one] at hD01
  have hH0 : H 0 (Z, X) = û k₀ Z := by
    have h0' := hc0 hp
    simpa [c, taylorJetCoeff_zero] using h0'
  have hH1 : taylorJetCoeff 1 (fun ε ↦ H ε (Z, X)) = q X * familyMixedDeriv û 1 0 k₀ Z := hc1 hp
  have hH2 : taylorJetCoeff 2 (fun ε ↦ H ε (Z, X)) =
      (1 / 2 : ℝ) * q X ^ 2 * familyMixedDeriv û 2 0 k₀ Z + deriv q X * ξ₃ Z := hc2 hp
  have hH3 : taylorJetCoeff 3 (fun ε ↦ H ε (Z, X)) =
      (((1 / 6 : ℝ) * q X ^ 3 * familyMixedDeriv û 3 0 k₀ Z + (q X * deriv q X) * ξ₃k Z) +
        iteratedDeriv 2 q X * ξ₄ Z) + c₃ * familyMixedDeriv û 0 1 k₀ Z := hc3 hp
  have hH4 : taylorJetCoeff 4 (fun ε ↦ H ε (Z, X)) =
      (1 / 24 : ℝ) * q X ^ 4 * familyMixedDeriv û 4 0 k₀ Z + w₄ Z X := hc4 hp
  have hp1z := pdeParamDeriv1_derivZ_eq_zero hI hk0 hu hV1 hV2 hres Z
  rw [hsplit, hj4, hj2, hV4_jet, hH0, hH1, hH2, hH3, hH4, hD0m_c4 4, hD0m_c4 2, hD0m_D1c3 3,
    hD01, hD02_D12c2, hD12c2 Z, hD01_D13c1, hD14c0,
    rescaledLinOp_sub_red (hcd_w4.of_le (by simp))
      ((contDiff_const.mul (hcd_u 1 1)).of_le (by simp)) Z,
    rescaledLinOp_const_mul_red, normalFormUpsilon_apply, normalFormDispersionVec_apply,
    normalFormSolv_apply, pdeParamDeriv4_apply, solvQ1Sq_apply, solvQQ2_apply]
  simp only [rescaledLinOp_apply, familyMixedDeriv_iteratedDeriv_snd_red, Nat.zero_add] at hp1z ⊢
  linear_combination c₃ * q X * hp1z

/-- Specialization of `taylorJetCoeff_twoScaleResidual_4` to `c₃ = 0` matching `(B-3)` verbatim:
`L(0) w₄ + q² q_X Υ + q_{XXX} 𝒯 + Solv`. -/
theorem taylorJetCoeff_twoScaleResidual_4_zero {Iε I JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ : ℝ}
    {V' V'' V''' V'''' V''''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    {ξ₃ ξ₃k ξ₄ : ℝ → ℝ} (hξ₃_cd : ContDiff ℝ ∞ ξ₃) (hξ₃k_cd : ContDiff ℝ ∞ ξ₃k)
    (hξ₄_cd : ContDiff ℝ ∞ ξ₄)
    {w₄ : ℝ → ℝ → ℝ} (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q
        (fun z x ↦ deriv q x * ξ₃ z)
        (fun z x ↦ q x * deriv q x * ξ₃k z + iteratedDeriv 2 q x * ξ₄ z)
        w₄ ε p.1 p.2) Z X) =
      rescaledLinOp σ k₀ V'' (û k₀) (fun z ↦ w₄ z X) Z +
      q X ^ 2 * deriv q X * normalFormUpsilon σ k₀ V''' V'''' û ξ₃ ξ₃k Z +
      iteratedDeriv 3 q X * normalFormDispersionVec σ k₀ û ξ₃ ξ₄ Z +
      normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃ ξ₃k ξ₄ X Z := by
  simpa using taylorJetCoeff_twoScaleResidual_4 (c₃ := 0) hIε h0 hI hJX hV1 hV2 hV3 hV4 hu hres
    hq hξ₃_cd hξ₃k_cd hξ₄_cd hw₄ hmap hX

end OrderFour

/-! ### 2. Main Appendix B / Section 4 `(4.1)` Normal-Form Solvability Theorem -/

section NormalFormSolvability

private lemma continuous_upsilon {σ k₀ : ℝ} {V''' V'''' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV3c : Continuous V''') (hV4c : Continuous V'''') (ξ₃ ξ₃k : SmoothPeriodic) :
    Continuous (normalFormUpsilon σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1) := by
  have sl := fun n m ↦ (contDiff_familyMixedDeriv_infty_red hI hk hu n m).continuous
  have hu0c := (contDiff_slice_fst hk hu).continuous
  have hξ3_4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξk_4 := smoothPeriodic_contDiff_nat ξ₃k 4
  simp only [normalFormUpsilon_def]
  exact ((((((((((((continuous_const.mul (sl 3 3)).add (continuous_const.mul (sl 2 3))).add
    (continuous_const.mul (sl 1 3))).add (continuous_const.mul (sl 0 3))).add
    (continuous_const.mul (hξk_4.continuous_iteratedDeriv 4 le_rfl))).add
    (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 4 le_rfl))).add
    (continuous_const.mul (hξk_4.continuous_iteratedDeriv 2 (by norm_num)))).add
    (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 2 (by norm_num)))).add
    (continuous_const.mul (sl 3 1))).add (continuous_const.mul (sl 2 1))).add
    (((continuous_const.mul (hV4c.comp hu0c)).mul ((sl 1 0).pow 2)).mul hξ3_4.continuous)).add
    (((continuous_const.mul (hV3c.comp hu0c)).mul (sl 2 0)).mul hξ3_4.continuous)).add
    (((hV3c.comp hu0c).mul (sl 1 0)).mul hξk_4.continuous)

private lemma continuous_dispersion {σ k₀ : ℝ} {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (ξ₃ ξ₄ : SmoothPeriodic) :
    Continuous (normalFormDispersionVec σ k₀ û ξ₃.1 ξ₄.1) := by
  have sl := fun n m ↦ (contDiff_familyMixedDeriv_infty_red hI hk hu n m).continuous
  have hξ3_4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξ4_4 := smoothPeriodic_contDiff_nat ξ₄ 4
  simp only [normalFormDispersionVec_def]
  exact (((((continuous_const.mul (hξ4_4.continuous_iteratedDeriv 3 (by norm_num))).add
    (continuous_const.mul (hξ4_4.continuous_deriv (by norm_num)))).add
    (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 2 (by norm_num)))).add
    (continuous_const.mul hξ3_4.continuous)).add (continuous_const.mul (sl 1 1))).add (sl 0 1)

private lemma continuous_solv_of_res {σ k₀ : ℝ} {V' V'' V''' V'''' V''''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y)
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    (q : ℝ → ℝ) (ξ₃ ξ₃k ξ₄ : SmoothPeriodic) (X : ℝ) :
    Continuous (normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X) := by
  have sl := fun n m ↦ (contDiff_familyMixedDeriv_infty_red hI hk hu n m).continuous
  have hu0c := (contDiff_slice_fst hk hu).continuous
  have hV3c : Continuous V''' := continuous_iff_continuousAt.2 fun y ↦ (hV3 y).continuousAt
  have hξ3_4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξk_4 := smoothPeriodic_contDiff_nat ξ₃k 4
  have hξ4_4 := smoothPeriodic_contDiff_nat ξ₄ 4
  have hc1 : Continuous (solvQ1Sq σ k₀ V''' û ξ₃.1 ξ₃k.1) := by
    simp only [solvQ1Sq_def]
    exact ((((((((continuous_const.mul (hξk_4.continuous_iteratedDeriv 3 (by norm_num))).add
      (continuous_const.mul (hξk_4.continuous_deriv (by norm_num)))).add
      (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 3 (by norm_num)))).add
      (continuous_const.mul (hξ3_4.continuous_deriv (by norm_num)))).add
      (continuous_const.mul (sl 2 2))).add (continuous_const.mul (sl 2 0))).add
      (continuous_const.mul (sl 1 2))).add (continuous_const.mul (sl 0 2))).add
      ((continuous_const.mul (hV3c.comp hu0c)).mul (hξ3_4.continuous.pow 2))
  have hc2 : Continuous (solvQQ2 σ k₀ V''' û ξ₃.1 ξ₃k.1 ξ₄.1) := by
    simp only [solvQQ2_def]
    exact ((((((((((continuous_const.mul (hξ4_4.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (hξ4_4.continuous_iteratedDeriv 2 (by norm_num)))).add
      (continuous_const.mul (hξk_4.continuous_iteratedDeriv 3 (by norm_num)))).add
      (continuous_const.mul (hξk_4.continuous_deriv (by norm_num)))).add
      (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 3 (by norm_num)))).add
      (continuous_const.mul (hξ3_4.continuous_deriv (by norm_num)))).add
      (continuous_const.mul (sl 2 2))).add (continuous_const.mul (sl 2 0))).add
      (continuous_const.mul (sl 1 2))).add (continuous_const.mul (sl 0 2))).add
      (((hV3c.comp hu0c).mul (sl 1 0)).mul hξ4_4.continuous)
  have heq : normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X = fun z ↦
      deriv q X ^ 2 * solvQ1Sq σ k₀ V''' û ξ₃.1 ξ₃k.1 z +
      q X * iteratedDeriv 2 q X * solvQQ2 σ k₀ V''' û ξ₃.1 ξ₃k.1 ξ₄.1 z := funext fun z ↦ by
    rw [normalFormSolv_apply, pdeParamDeriv4_eq_zero hI hk hu hV1 hV2 hV3 hV4 hres z, mul_zero,
      mul_zero, zero_add]
  rw [heq]; exact (continuous_const.mul hc1).add (continuous_const.mul hc2)

/-- **`O(ε⁴)` Fredholm inner-product projection equals the codimension-two normal form `(4.1)`**:
projecting the `O(ε⁴)` Taylor jet against `û_z` yields
`codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1) (actionDeriv3 σ k₀ û) q X`,
independently of `w₄` and `c₃`. -/
theorem periodicInnerProd_uz_order4_jet_eq_codim2NormalFormResidual {Iε I JX : Set ℝ}
    (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ c₃ : ℝ}
    {V' V'' V''' V'''' V''''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    {ξ₃ ξ₃k ξ₄ : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0)
    (hξ₄ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 z = xi4Forcing σ k₀ û ξ₃.1 z)
    {w₄ : ℝ → ℝ → ℝ} (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {X : ℝ} (hX : X ∈ JX)
    (hw₄per : Function.Periodic (fun z ↦ w₄ z X) (2 * Real.pi)) :
    periodicInnerProd (deriv (û k₀)) (fun z ↦ taylorJetCoeff 4
      (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
        (fun p ↦ multiscaleAnsatz k₀ û q
          (fun z' x' ↦ deriv q x' * ξ₃.1 z')
          (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z' +
            c₃ * deriv (û k₀) z')
          w₄ ε p.1 p.2) z X)) =
      codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1) (actionDeriv3 σ k₀ û) q X := by
  have hk0 : k₀ ∈ I := by simpa using hmap 0 h0 X hX
  have hV2c : Continuous V'' := continuous_iff_continuousAt.2 fun y ↦ (hV2 y).continuousAt
  have hV3c : Continuous V''' := continuous_iff_continuousAt.2 fun y ↦ (hV3 y).continuousAt
  have hV4c : Continuous V'''' := continuous_iff_continuousAt.2 fun y ↦ (hV4 y).continuousAt
  have hu0 : ContDiff ℝ ∞ (û k₀) := contDiff_slice_fst hk0 hu
  have hcuz : Continuous (deriv (û k₀)) := hu0.continuous_deriv (by simp)
  let v : ℝ → ℝ := fun z ↦ w₄ z X - c₃ * q X * familyMixedDeriv û 1 1 k₀ z
  have hv4 : ContDiff ℝ 4 v :=
    ((contDiff_slice_w hw₄ hX).sub
      (contDiff_const.mul (contDiff_familyMixedDeriv_infty_red hI hk0 hu 1 1))).of_le (by simp)
  have hvper : Function.Periodic v (2 * Real.pi) := fun z ↦ by
    have hwp := hw₄per z; dsimp only [v] at hwp ⊢
    rw [hwp, familyMixedDeriv_periodic hI hper 1 1 hk0 z]
  have hLv_c : Continuous (rescaledLinOp σ k₀ V'' (û k₀) v) := by
    simp only [rescaledLinOp_def]
    exact ((continuous_const.mul (hv4.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (hv4.continuous_iteratedDeriv 2 (by norm_num)))).add
      ((hV2c.comp hu0.continuous).mul hv4.continuous)
  have hUp_c := continuous_upsilon (σ := σ) hI hk0 hu hV3c hV4c ξ₃ ξ₃k
  have hDi_c := continuous_dispersion (σ := σ) hI hk0 hu ξ₃ ξ₄
  have hSo_c := continuous_solv_of_res hI hk0 hu hV1 hV2 hV3 hV4 hres q ξ₃ ξ₃k ξ₄ X
  have hjet : (fun z ↦ taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q
        (fun z' x' ↦ deriv q x' * ξ₃.1 z')
        (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z' +
          c₃ * deriv (û k₀) z')
        w₄ ε p.1 p.2) z X)) = fun z ↦
      ((rescaledLinOp σ k₀ V'' (û k₀) v z +
        q X ^ 2 * deriv q X * normalFormUpsilon σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1 z) +
        iteratedDeriv 3 q X * normalFormDispersionVec σ k₀ û ξ₃.1 ξ₄.1 z) +
        normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X z := funext fun z ↦
    taylorJetCoeff_twoScaleResidual_4 hIε h0 hI hJX hV1 hV2 hV3 hV4 hu hres hq
      (smoothPeriodic_contDiff ξ₃) (smoothPeriodic_contDiff ξ₃k) (smoothPeriodic_contDiff ξ₄)
      hw₄ hmap hX
  have hL0 : periodicInnerProd (deriv (û k₀)) (rescaledLinOp σ k₀ V'' (û k₀) v) = 0 := by
    have hcomm := periodicInnerProd_rescaledLinOp_comm (σ := σ) (k₀ := k₀)
      (V'' := V'') (û₀ := û k₀)
      (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv (hper k₀ hk0) 1) hvper
      ((contDiff_deriv_infty_red hu0).of_le (by simp)) hv4 (hV2c.comp hu0.continuous)
    have h0' : rescaledLinOp σ k₀ V'' (û k₀) (deriv (û k₀)) = fun _ ↦ (0 : ℝ) :=
      funext (rescaledLinOp_deriv_eq_zero (hu0.of_le (by simp)) hV1 (hres k₀ hk0))
    rw [← hcomm, h0']
    simp [periodicInnerProd_apply]
  let fL : ℝ → ℝ := rescaledLinOp σ k₀ V'' (û k₀) v
  let fU : ℝ → ℝ := fun z ↦ q X ^ 2 * deriv q X * normalFormUpsilon σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1 z
  let fD : ℝ → ℝ := fun z ↦ iteratedDeriv 3 q X * normalFormDispersionVec σ k₀ û ξ₃.1 ξ₄.1 z
  let fS : ℝ → ℝ := normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X
  have hfU_c : Continuous fU := continuous_const.mul hUp_c
  have hfD_c : Continuous fD := continuous_const.mul hDi_c
  have h12 : periodicInnerProd (deriv (û k₀)) (fun z ↦ fL z + fU z) =
      periodicInnerProd (deriv (û k₀)) fL + periodicInnerProd (deriv (û k₀)) fU :=
    periodicInnerProd_add_right
      ((hcuz.mul hLv_c).intervalIntegrable _ _)
      ((hcuz.mul hfU_c).intervalIntegrable _ _)
  have h123 : periodicInnerProd (deriv (û k₀)) (fun z ↦ (fL z + fU z) + fD z) =
      (periodicInnerProd (deriv (û k₀)) fL + periodicInnerProd (deriv (û k₀)) fU) +
        periodicInnerProd (deriv (û k₀)) fD := by
    rw [← h12]
    exact periodicInnerProd_add_right
      ((hcuz.mul (hLv_c.add hfU_c)).intervalIntegrable _ _)
      ((hcuz.mul hfD_c).intervalIntegrable _ _)
  have h1234 : periodicInnerProd (deriv (û k₀)) (fun z ↦ ((fL z + fU z) + fD z) + fS z) =
      ((periodicInnerProd (deriv (û k₀)) fL + periodicInnerProd (deriv (û k₀)) fU) +
        periodicInnerProd (deriv (û k₀)) fD) + periodicInnerProd (deriv (û k₀)) fS := by
    rw [← h123]
    exact periodicInnerProd_add_right
      ((hcuz.mul ((hLv_c.add hfU_c).add hfD_c)).intervalIntegrable _ _)
      ((hcuz.mul hSo_c).intervalIntegrable _ _)
  rw [hjet, h1234, hL0, zero_add]
  have hsm1 : periodicInnerProd (deriv (û k₀)) fU =
      (q X ^ 2 * deriv q X) *
        periodicInnerProd (deriv (û k₀)) (normalFormUpsilon σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1) :=
    periodicInnerProd_smul_right (q X ^ 2 * deriv q X) (deriv (û k₀))
      (normalFormUpsilon σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1)
  have hsm2 : periodicInnerProd (deriv (û k₀)) fD =
      iteratedDeriv 3 q X *
        periodicInnerProd (deriv (û k₀)) (normalFormDispersionVec σ k₀ û ξ₃.1 ξ₄.1) :=
    periodicInnerProd_smul_right (iteratedDeriv 3 q X) (deriv (û k₀))
      (normalFormDispersionVec σ k₀ û ξ₃.1 ξ₄.1)
  rw [hsm1, hsm2,
    ← kappaCoeff_apply, ← scriptKCoeff_apply,
    periodicInnerProd_uz_normalFormSolv_eq_zero hI hk0 hu hV1 hV2 hV3 hV4 hper hres q hξ₃ hξ₃k
      hξ₄ X,
    add_zero, kappaCoeff_eq_half_actionDeriv3 hI hk0 hu hV1 hV2 hV3 hV4c hper hres hξ₃ hξ₃k,
    codim2NormalFormResidual_apply]
  ring

/-- **Main Appendix B / Section 4 `(4.1)` Normal-Form Solvability Theorem**: under simple kernel
`ker L(0) = ℝ ∙ û_z` and `k₀ ≠ 0`, there exists a smooth `2π`-periodic `O(ε⁴)` correction
`w₄X : SmoothPeriodic` annihilating the `O(ε⁴)` Taylor jet of `twoScaleFourthOrderResidual` at `X`
**if and only if** `q` satisfies the codimension-two normal form `(4.1)`:
`𝒦 q_{XXX} + (1/2) A_{kkk} q² q_X = 0`. -/
theorem order4_jet_solvable_iff_codim2NormalFormResidual {Iε I JX : Set ℝ}
    (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ c₃ : ℝ}
    (hk0 : k₀ ∈ I) (hk0_ne : k₀ ≠ 0) {V' V'' V''' V'''' V''''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y)
    (hV4_cd : ContDiff ℝ ∞ V'''')
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {X : ℝ} (hX : X ∈ JX)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k₀ z))
    (hker : LinearMap.ker (floquetPencilCoeff σ k₀ Vpp 0) =
      Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk0 hu hper)})
    (huz : periodicDerivOp (smoothPeriodicSlice hk0 hu hper) ≠ 0)
    {ξ₃ ξ₃k ξ₄ : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0)
    (hξ₄ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 z = xi4Forcing σ k₀ û ξ₃.1 z) :
    (∃ w₄X : SmoothPeriodic, ∀ z,
      taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
        (fun p ↦ multiscaleAnsatz k₀ û q
          (fun z' x' ↦ deriv q x' * ξ₃.1 z')
          (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z' +
            c₃ * deriv (û k₀) z')
          (fun z' _ ↦ w₄X.1 z') ε p.1 p.2) z X) = 0) ↔
      codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1) (actionDeriv3 σ k₀ û) q X = 0 := by
  have hV3_cd : ContDiff ℝ ∞ V''' := contDiff_infty_iff_deriv.2
    ⟨fun y ↦ (hV3 y).differentiableAt, by rwa [show deriv V''' = V'''' from
      funext fun y ↦ (hV3 y).deriv]⟩
  have hu0 : ContDiff ℝ ∞ (û k₀) := contDiff_slice_fst hk0 hu
  have sl := fun n m ↦ contDiff_familyMixedDeriv_infty_red hI hk0 hu n m
  have hξ3_cd := smoothPeriodic_contDiff ξ₃
  have hξk_cd := smoothPeriodic_contDiff ξ₃k
  have hξ4_cd := smoothPeriodic_contDiff ξ₄
  have hξ3_per := smoothPeriodic_periodic ξ₃
  have hξk_per := smoothPeriodic_periodic ξ₃k
  have hξ4_per := smoothPeriodic_periodic ξ₄
  have hUp_cd : ContDiff ℝ ∞ (normalFormUpsilon σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1) := by
    simp only [normalFormUpsilon_def]
    exact ((((((((((((contDiff_const.mul (sl 3 3)).add (contDiff_const.mul (sl 2 3))).add
      (contDiff_const.mul (sl 1 3))).add (contDiff_const.mul (sl 0 3))).add
      (contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξk_cd 4))).add
      (contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξ3_cd 4))).add
      (contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξk_cd 2))).add
      (contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξ3_cd 2))).add
      (contDiff_const.mul (sl 3 1))).add (contDiff_const.mul (sl 2 1))).add
      (((contDiff_const.mul (hV4_cd.comp hu0)).mul ((sl 1 0).pow 2)).mul hξ3_cd)).add
      (((contDiff_const.mul (hV3_cd.comp hu0)).mul (sl 2 0)).mul hξ3_cd)).add
      (((hV3_cd.comp hu0).mul (sl 1 0)).mul hξk_cd)
  have hUp_per : Function.Periodic (normalFormUpsilon σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1)
      (2 * Real.pi) := fun z ↦ by
    simp only [normalFormUpsilon_apply, hper k₀ hk0 z, hξ3_per z, hξk_per z,
      periodic_iteratedDeriv hξ3_per 4 z, periodic_iteratedDeriv hξ3_per 2 z,
      periodic_iteratedDeriv hξk_per 4 z, periodic_iteratedDeriv hξk_per 2 z,
      familyMixedDeriv_periodic hI hper 3 3 hk0 z, familyMixedDeriv_periodic hI hper 2 3 hk0 z,
      familyMixedDeriv_periodic hI hper 1 3 hk0 z, familyMixedDeriv_periodic hI hper 0 3 hk0 z,
      familyMixedDeriv_periodic hI hper 3 1 hk0 z, familyMixedDeriv_periodic hI hper 2 1 hk0 z,
      familyMixedDeriv_periodic hI hper 1 0 hk0 z, familyMixedDeriv_periodic hI hper 2 0 hk0 z]
  have hDi_cd : ContDiff ℝ ∞ (normalFormDispersionVec σ k₀ û ξ₃.1 ξ₄.1) := by
    simp only [normalFormDispersionVec_def]
    exact (((((contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξ4_cd 3)).add
      (contDiff_const.mul (contDiff_deriv_infty_red hξ4_cd))).add
      (contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξ3_cd 2))).add
      (contDiff_const.mul hξ3_cd)).add (contDiff_const.mul (sl 1 1))).add (sl 0 1)
  have hDi_per : Function.Periodic (normalFormDispersionVec σ k₀ û ξ₃.1 ξ₄.1) (2 * Real.pi) :=
    fun z ↦ by
      simp only [normalFormDispersionVec_apply, hξ3_per z,
        periodic_iteratedDeriv hξ4_per 3 z, periodic_iteratedDeriv hξ3_per 2 z,
        show deriv ξ₄.1 (z + 2 * Real.pi) = deriv ξ₄.1 z by
          simpa [iteratedDeriv_one] using periodic_iteratedDeriv hξ4_per 1 z,
        familyMixedDeriv_periodic hI hper 1 1 hk0 z, familyMixedDeriv_periodic hI hper 0 1 hk0 z]
  have hS1_cd : ContDiff ℝ ∞ (solvQ1Sq σ k₀ V''' û ξ₃.1 ξ₃k.1) := by
    simp only [solvQ1Sq_def]
    exact ((((((((contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξk_cd 3)).add
      (contDiff_const.mul (contDiff_deriv_infty_red hξk_cd))).add
      (contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξ3_cd 3))).add
      (contDiff_const.mul (contDiff_deriv_infty_red hξ3_cd))).add
      (contDiff_const.mul (sl 2 2))).add (contDiff_const.mul (sl 2 0))).add
      (contDiff_const.mul (sl 1 2))).add (contDiff_const.mul (sl 0 2))).add
      ((contDiff_const.mul (hV3_cd.comp hu0)).mul (hξ3_cd.pow 2))
  have hS2_cd : ContDiff ℝ ∞ (solvQQ2 σ k₀ V''' û ξ₃.1 ξ₃k.1 ξ₄.1) := by
    simp only [solvQQ2_def]
    exact ((((((((((contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξ4_cd 4)).add
      (contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξ4_cd 2))).add
      (contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξk_cd 3))).add
      (contDiff_const.mul (contDiff_deriv_infty_red hξk_cd))).add
      (contDiff_const.mul (contDiff_iteratedDeriv_infty_red hξ3_cd 3))).add
      (contDiff_const.mul (contDiff_deriv_infty_red hξ3_cd))).add
      (contDiff_const.mul (sl 2 2))).add (contDiff_const.mul (sl 2 0))).add
      (contDiff_const.mul (sl 1 2))).add (contDiff_const.mul (sl 0 2))).add
      (((hV3_cd.comp hu0).mul (sl 1 0)).mul hξ4_cd)
  have hSo_eq : normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X = fun z ↦
      deriv q X ^ 2 * solvQ1Sq σ k₀ V''' û ξ₃.1 ξ₃k.1 z +
      q X * iteratedDeriv 2 q X * solvQQ2 σ k₀ V''' û ξ₃.1 ξ₃k.1 ξ₄.1 z := funext fun z ↦ by
    rw [normalFormSolv_apply, pdeParamDeriv4_eq_zero hI hk0 hu hV1 hV2 hV3 hV4 hres z, mul_zero,
      mul_zero, zero_add]
  have hSo_cd : ContDiff ℝ ∞ (normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X) := by
    rw [hSo_eq]; exact (contDiff_const.mul hS1_cd).add (contDiff_const.mul hS2_cd)
  have hSo_per : Function.Periodic
      (normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X) (2 * Real.pi) :=
    fun z ↦ by
      rw [hSo_eq]; dsimp only
      simp only [solvQ1Sq_apply, solvQQ2_apply, hper k₀ hk0 z, hξ3_per z, hξ4_per z,
        periodic_iteratedDeriv hξ4_per 4 z, periodic_iteratedDeriv hξ4_per 2 z,
        periodic_iteratedDeriv hξk_per 3 z, periodic_iteratedDeriv hξ3_per 3 z,
        show deriv ξ₃k.1 (z + 2 * Real.pi) = deriv ξ₃k.1 z by
          simpa [iteratedDeriv_one] using periodic_iteratedDeriv hξk_per 1 z,
        show deriv ξ₃.1 (z + 2 * Real.pi) = deriv ξ₃.1 z by
          simpa [iteratedDeriv_one] using periodic_iteratedDeriv hξ3_per 1 z,
        familyMixedDeriv_periodic hI hper 2 2 hk0 z, familyMixedDeriv_periodic hI hper 2 0 hk0 z,
        familyMixedDeriv_periodic hI hper 1 2 hk0 z, familyMixedDeriv_periodic hI hper 0 2 hk0 z,
        familyMixedDeriv_periodic hI hper 1 0 hk0 z]
  let rhsFun : ℝ → ℝ := fun z ↦
    -(q X ^ 2 * deriv q X * normalFormUpsilon σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1 z +
      iteratedDeriv 3 q X * normalFormDispersionVec σ k₀ û ξ₃.1 ξ₄.1 z +
      normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X z)
  let rhsSP : SmoothPeriodic :=
    ⟨rhsFun, mem_smoothPeriodic.2
      ⟨(((contDiff_const.mul hUp_cd).add (contDiff_const.mul hDi_cd)).add hSo_cd).neg,
        fun z ↦ by dsimp only [rhsFun]; rw [hUp_per z, hDi_per z, hSo_per z]⟩⟩
  let u11SP : SmoothPeriodic :=
    ⟨familyMixedDeriv û 1 1 k₀, mem_smoothPeriodic.2
      ⟨sl 1 1, familyMixedDeriv_periodic hI hper 1 1 hk0⟩⟩
  have hw4_cd : ∀ w₄X : SmoothPeriodic,
      ContDiffOn ℝ ∞ (Function.uncurry fun z' (_ : ℝ) ↦ w₄X.1 z') (Set.univ ×ˢ JX) :=
    fun w₄X ↦ (smoothPeriodic_contDiff w₄X).contDiffOn.comp contDiffOn_fst fun _ _ ↦ Set.mem_univ _
  constructor
  · rintro ⟨w₄X, hw⟩
    have hproj := periodicInnerProd_uz_order4_jet_eq_codim2NormalFormResidual (c₃ := c₃)
      hIε h0 hI hJX hV1 hV2 hV3 hV4 hu hper hres hq hξ₃ hξ₃k hξ₄ (hw4_cd w₄X) hmap hX
      (smoothPeriodic_periodic w₄X)
    rw [show (fun z ↦ taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
        (fun p ↦ multiscaleAnsatz k₀ û q
          (fun z' x' ↦ deriv q x' * ξ₃.1 z')
          (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z' +
            c₃ * deriv (û k₀) z')
          (fun z' _ ↦ w₄X.1 z') ε p.1 p.2) z X)) = fun _ ↦ (0 : ℝ) from funext hw] at hproj
    simpa [periodicInnerProd_apply] using hproj.symm
  · intro hnf
    have hpair : periodicBilinForm
        (periodicDerivOp (smoothPeriodicSlice hk0 hu hper)) rhsSP = 0 := by
      have hus : (periodicDerivOp (smoothPeriodicSlice hk0 hu hper)).1 = deriv (û k₀) :=
        funext fun z ↦ by
          rw [periodicDerivOp_apply, show (smoothPeriodicSlice hk0 hu hper).1 = û k₀ from
            funext (smoothPeriodicSlice_apply hk0 hu hper)]
      have hproj0 := periodicInnerProd_uz_order4_jet_eq_codim2NormalFormResidual (c₃ := 0)
        hIε h0 hI hJX hV1 hV2 hV3 hV4 hu hper hres hq hξ₃ hξ₃k hξ₄
        (hw4_cd (0 : SmoothPeriodic)) hmap hX (smoothPeriodic_periodic (0 : SmoothPeriodic))
      have hrhs_eq : rhsSP.1 = fun z ↦ -taylorJetCoeff 4 (fun ε ↦
          twoScaleFourthOrderResidual σ V' k₀ ε q
            (fun p ↦ multiscaleAnsatz k₀ û q
              (fun z' x' ↦ deriv q x' * ξ₃.1 z')
              (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z' +
                0 * deriv (û k₀) z')
              (fun z' _ ↦ (0 : SmoothPeriodic).1 z') ε p.1 p.2) z X) := funext fun z ↦ by
        rw [taylorJetCoeff_twoScaleResidual_4 hIε h0 hI hJX hV1 hV2 hV3 hV4 hu hres hq
          hξ3_cd hξk_cd hξ4_cd (hw4_cd (0 : SmoothPeriodic)) hmap hX]
        have hL0 : rescaledLinOp σ k₀ V'' (û k₀)
            (fun z' ↦ (0 : SmoothPeriodic).1 z' - 0 * q X * familyMixedDeriv û 1 1 k₀ z') z =
            0 := by
          rw [show (fun z' ↦ (0 : SmoothPeriodic).1 z' - 0 * q X * familyMixedDeriv û 1 1 k₀ z') =
              fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp]
          simp [rescaledLinOp_apply]
        rw [hL0, zero_add]
      rw [periodicBilinForm_apply, hus, hrhs_eq, periodicInnerProd_neg_right, hproj0, hnf,
        neg_zero]
    obtain ⟨v, hv⟩ := (fredholm_alternative_fourthOrderPeriodic hk0_ne huz hker rhsSP).2 hpair
    refine ⟨v + (c₃ * q X) • u11SP, fun z ↦ ?_⟩
    rw [taylorJetCoeff_twoScaleResidual_4 hIε h0 hI hJX hV1 hV2 hV3 hV4 hu hres hq
      hξ3_cd hξk_cd hξ4_cd (hw4_cd (v + (c₃ * q X) • u11SP)) hmap hX]
    have hveq : (fun z' ↦ (v + (c₃ * q X) • u11SP).1 z' -
        c₃ * q X * familyMixedDeriv û 1 1 k₀ z') = v.1 := funext fun z' ↦ by
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        u11SP]; ring
    have hvz := congrArg (fun f : SmoothPeriodic ↦ f.1 z) hv
    rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z] at hvz
    rw [hveq, hvz]; dsimp only [rhsSP, rhsFun]; ring

/-- Equivalent form of `order4_jet_solvable_iff_codim2NormalFormResidual` expressing the dispersion
coefficient `𝒦` as the Floquet Jordan-chain termination coefficient `floquetTerminationCoeff`
(`(3.16)`). -/
theorem order4_jet_solvable_iff_floquetTerminationCoeff {Iε I JX : Set ℝ}
    (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ c₃ : ℝ}
    (hk0 : k₀ ∈ I) (hk0_ne : k₀ ≠ 0) {V' V'' V''' V'''' V''''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y)
    (hV4_cd : ContDiff ℝ ∞ V'''')
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {X : ℝ} (hX : X ∈ JX)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k₀ z))
    (hker : LinearMap.ker (floquetPencilCoeff σ k₀ Vpp 0) =
      Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk0 hu hper)})
    (huz : periodicDerivOp (smoothPeriodicSlice hk0 hu hper) ≠ 0)
    {ξ₃ ξ₃k ξ₄ : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0)
    (hξ₄ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 z = xi4Forcing σ k₀ û ξ₃.1 z) :
    (∃ w₄X : SmoothPeriodic, ∀ z,
      taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
        (fun p ↦ multiscaleAnsatz k₀ û q
          (fun z' x' ↦ deriv q x' * ξ₃.1 z')
          (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z' +
            c₃ * deriv (û k₀) z')
          (fun z' _ ↦ w₄X.1 z') ε p.1 p.2) z X) = 0) ↔
      codim2NormalFormResidual
        (floquetTerminationCoeff σ k₀
          (periodicDerivOp (smoothPeriodicSlice hk0 hu hper))
          (smoothPeriodicParamDeriv hI hk0 hu hper) ξ₃ ξ₄)
        (actionDeriv3 σ k₀ û) q X = 0 := by
  rw [order4_jet_solvable_iff_codim2NormalFormResidual hIε h0 hI hJX hk0 hk0_ne hV1 hV2 hV3 hV4
      hV4_cd hu hper hres hq hmap hX hVpp hker huz hξ₃ hξ₃k hξ₄,
    scriptKCoeff_eq_floquetTerminationCoeff hI hk0 hu hper ξ₃ ξ₄]

end NormalFormSolvability

end Papers.arxiv_2602_05680
