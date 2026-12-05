module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wang, "Geometry of BPS Attractor,
   Hessian, and Spectral Flows", arXiv:2606.29190 (v3), https://arxiv.org/abs/2606.29190.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.NoncrossingPartition.Narayana
public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Basic
public import Papers.arxiv_2606_29190.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

namespace Papers.arxiv_2606_29190

/-!
# Spectral Network Lift–Projection Refutations, Tropical Scattering, and BPS Series

This module formalizes the analysis of spectral network lift–projection duality, tropical
scattering automorphisms, Cecotti–Vafa Narayana BPS index formulas, and multiple-cover tropical
disk generating series from Qiang Wang, *Geometry of BPS Attractor, Hessian, and Spectral Flows*
(`arXiv:2606.29190v3`, `main.tex`).

## Main declarations

* `su2SpectralNetwork_lift_nonunique`, `su2SpectralNetwork_fst_eq_univ`,
  `su2SpectralNetwork_fst_inter_compl_zero`, `mem_su2SpectralNetwork_of_isSU2StokesWallLift`,
  `disprove_su2_lift_uniqueness`: every regular point `(u, p₀)` with `p₀^2 ≠ u` lies in
  `su2SpectralNetwork ϑ`, forcing `pr_B(W_ϑ) = ℂ`, and every wall-aligned base trajectory
  admits distinct smooth coupled Stokes lifts `IsSU2StokesWallLift` (even sharing `p(0)`),
  refuting `Set.EqOn` lift uniqueness.
* `IsAiryBranchAnchoredSWall`, `airyBranchAnchoredNetwork`, `airyBranchAnchoredNetwork_fst_eq_univ`,
  `disprove_airy_lift_projection`: even for global branch-point-anchored primary WKB `S`-walls on
  the irreducible trace-free `𝔰𝔩₂(ℂ)` Hitchin spectral curve `y^2 = z - u`, the base projection
  equals all of `ℂ` and strictly separates from the union of marginal stability walls for every
  Seiberg–Witten period pair with `(a_D(u₀) / a(u₀)).im ≠ 0`.
* `seibergWittenPeriodCharge`, `disprove_su2LiftProjection_of_wall_avoided`,
  `disprove_su2LiftProjection_seibergWitten`, `disprove_theorem1_2_su2`,
  `disprove_theorem1_2_su2_lift_uniqueness`, `nonvacuity_theorem1_2_hypotheses`: formal
  refutation of both projection-equality and coupled `Set.EqOn` lift-uniqueness parts of
  `SU2LiftProjectionClaim` for every Seiberg–Witten period pair `(a, a_D)` whose ratio
  `a_D(u₀) / a(u₀)` has nonzero imaginary part at some `u₀ ≠ 0` (including the linear period
  specialization), paired with a joint non-vacuity witness.
* `classicalTropicalBracket`, `classicalTropicalDerivation`,
  `disprove_corollary8_1_classical_commutativity`,
  `tropicalClusterAutomorphism`, `disprove_corollary8_1_automorphism_commutativity`,
  `cor81ClaimedMultiplicity_height_one`, `cor81ClaimedMultiplicity_height_two`: formal refutations
  of classical commutativity of tropical wall-crossing derivations (on `QuantumTorus (1 : ℝˣ)`) and
  birational tropical scattering automorphisms for `A_2` simple roots, together with height-1 and
  height-2 multiple-cover coefficients.
* `h1Narayana_dvd`, `h1NarayanaFormula_eq_natDiv`,
  `h1NarayanaFormula_eq_card_noncrossingPartition`, `h1NarayanaFormula_zero_one`,
  `h1NarayanaFormula_one_one`, `h1NarayanaFormula_one_zero_ne_one`,
  `h1NarayanaFormula_two_one_ne_three`: integrality and noncrossing-partition identification of the
  Section 7.6 Cecotti–Vafa Narayana formula `h1NarayanaFormula`, together with exact evaluations
  and boundary/index discrepancies between `main.tex:424` and `main.tex:429`.
* `summable_tropicalDiskTerm`, `tsum_tropicalDiskTerm_height_one`,
  `exp_tsum_tropicalDiskTerm_height_one`: absolute convergence of `tropicalDiskTerm` for `s > 0`,
  and closed-form height-1 logarithmic and exponential evaluations.

## Source correspondence

* Theorem 1.2 (`\label{thm:lift}`, `main.tex:63–65`) & Section 5 (`main.tex:167–228`):
  `su2SpectralNetwork_lift_nonunique`, `su2SpectralNetwork_fst_eq_univ`,
  `mem_su2SpectralNetwork_of_isSU2StokesWallLift`, `airyBranchAnchoredNetwork_fst_eq_univ`,
  `disprove_airy_lift_projection`, `disprove_su2_lift_uniqueness`,
  `disprove_su2LiftProjection_seibergWitten`, `disprove_theorem1_2_su2`,
  `disprove_theorem1_2_su2_lift_uniqueness`, `nonvacuity_theorem1_2_hypotheses`.
* Section 7.6 (`main.tex:421–429`): `h1Narayana_dvd`, `h1NarayanaFormula_eq_natDiv`,
  `h1NarayanaFormula_eq_card_noncrossingPartition`, `h1NarayanaFormula_zero_one`,
  `h1NarayanaFormula_one_one`, `h1NarayanaFormula_one_zero_ne_one`,
  `h1NarayanaFormula_two_one_ne_three`.
* Section 8.3 (`main.tex:468`) & Section 8.4, Corollary 8.1 (`\label{cor:SU(N)tropical}`,
  `main.tex:470–492`):
  `disprove_corollary8_1_classical_commutativity`,
  `disprove_corollary8_1_automorphism_commutativity`, `cor81ClaimedMultiplicity_height_one`,
  `cor81ClaimedMultiplicity_height_two`, `summable_tropicalDiskTerm`,
  `tsum_tropicalDiskTerm_height_one`, `exp_tsum_tropicalDiskTerm_height_one`.

## Formalization notes

Theorem 1.2 (`thm:lift`, `main.tex:63–65`) is refuted by `disprove_theorem1_2_su2`,
`disprove_theorem1_2_su2_lift_uniqueness`, `disprove_su2LiftProjection_seibergWitten`,
`disprove_su2_lift_uniqueness`, and `disprove_airy_lift_projection`: the spectral network at fixed
`(u, ϑ)` is a nonempty graph on `C`, so `pr_B(W_ϑ)` covers `B \ Δ` rather than the real
codimension-one walls, and smooth coupled `IsSU2StokesWallLift` lifts over base curves (even
sharing `p(0)`) are non-unique modulo `Set.EqOn`. In Section 7.6 (`main.tex:424` vs.
`main.tex:429`), the asymmetric formula
`h1NarayanaFormula n m = C(n + m, n) * C(n + m, n + 1) / (n + m)` evaluates to `0 ≠ 1` at `(1, 0)`
and `1 ≠ 3` at `(2, 1)` (`h1NarayanaFormula_one_zero_ne_one`,
`h1NarayanaFormula_two_one_ne_three`). In Corollary 8.1 (`cor:SU(N)tropical`, `main.tex:478`,
`main.tex:489`), classical tropical scattering maps for non-orthogonal roots do not commute
(`disprove_corollary8_1_classical_commutativity`,
`disprove_corollary8_1_automorphism_commutativity`).
-/

@[expose] public section

open scoped ContDiff Manifold RealInnerProductSpace Topology
open TauCeti

section SpectralNetworkLiftDisproof

private lemma hasDerivAt_linear_complex (p₀ v : ℂ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p₀ + v * (t : ℂ)) v t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t₀ := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ v * (t : ℂ)) (v * 1) t₀ := h1.const_mul v
  simpa using h2.const_add p₀

private lemma exp_neg_mul_exp_pos_mul_star (ϑ : ℝ) (c : ℂ) :
    Complex.exp (-Complex.I * (ϑ : ℂ)) * c *
      (Complex.exp (Complex.I * (ϑ : ℂ)) * star c) = (Complex.normSq c : ℂ) := by
  have hexp : Complex.exp (-Complex.I * (ϑ : ℂ)) * Complex.exp (Complex.I * (ϑ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hstar : c * star c = (Complex.normSq c : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  calc
    Complex.exp (-Complex.I * (ϑ : ℂ)) * c * (Complex.exp (Complex.I * (ϑ : ℂ)) * star c)
        = (Complex.exp (-Complex.I * (ϑ : ℂ)) * Complex.exp (Complex.I * (ϑ : ℂ))) *
            (c * star c) := by ring
    _ = 1 * (Complex.normSq c : ℂ) := by rw [hexp, hstar]
    _ = (Complex.normSq c : ℂ) := one_mul _

/-- Every pair `(u, p₀)` away from the branch locus `p₀^2 = u` belongs to `su2SpectralNetwork ϑ`,
producing a two-real-parameter family of distinct spectral network points over each `u ∈ ℂ`. -/
theorem su2SpectralNetwork_lift_nonunique (ϑ : ℝ) (u p₀ : ℂ) (hp₀ : p₀ ^ 2 ≠ u) :
    (u, p₀) ∈ su2SpectralNetwork ϑ := by
  set c₀ : ℂ := su2SWDiffCoeff u p₀
  have hc₀ : c₀ ≠ 0 := sub_ne_zero.mpr hp₀
  set y : ℂ := Complex.exp (Complex.log c₀ / 2)
  have hy_sq : y ^ 2 = c₀ := by
    dsimp only [y]
    rw [← Complex.exp_nat_mul]
    have harg : ((2 : ℕ) : ℂ) * (Complex.log c₀ / 2) = Complex.log c₀ := by
      push_cast
      ring
    rw [harg, Complex.exp_log hc₀]
  have hy2_ne : 2 * y ≠ 0 := mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  set v : ℂ := Complex.exp (Complex.I * (ϑ : ℂ)) * star (2 * y)
  have hp0 : p₀ + v * ((0 : ℝ) : ℂ) = p₀ := by simp
  refine ⟨fun t : ℝ ↦ p₀ + v * (t : ℂ), hp0, y, v, Complex.normSq (2 * y),
    Complex.normSq_pos.mpr hy2_ne, ?_, hasDerivAt_linear_complex p₀ v 0, ?_⟩
  · dsimp only
    rw [hp0]
    exact hy_sq
  · rw [← mul_assoc]
    exact exp_neg_mul_exp_pos_mul_star ϑ (2 * y)

/-- The projection of `su2SpectralNetwork ϑ` onto the first factor `ℂ` equals `Set.univ`. -/
theorem su2SpectralNetwork_fst_eq_univ (ϑ : ℝ) :
    Prod.fst '' su2SpectralNetwork ϑ = Set.univ := by
  ext u
  simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ, iff_true]
  by_cases hu : u = 0
  · subst hu
    exact ⟨1, su2SpectralNetwork_lift_nonunique ϑ 0 1 (by norm_num)⟩
  · exact ⟨0, su2SpectralNetwork_lift_nonunique ϑ u 0 (by simpa [eq_comm] using hu)⟩

/-- Every nonzero parameter `u ∈ ℂ \ {0}` lies in `Prod.fst '' su2SpectralNetwork ϑ`. -/
theorem compl_zero_subset_su2SpectralNetwork_fst (ϑ : ℝ) :
    {u : ℂ | u ≠ 0} ⊆ Prod.fst '' su2SpectralNetwork ϑ := by
  intro u _
  rw [su2SpectralNetwork_fst_eq_univ]
  trivial

/-- Intersecting `Prod.fst '' su2SpectralNetwork ϑ` with `ℂ \ {0}` gives all of `ℂ \ {0}`. -/
theorem su2SpectralNetwork_fst_inter_compl_zero (ϑ : ℝ) :
    {u : ℂ | u ≠ 0 ∧ u ∈ Prod.fst '' su2SpectralNetwork ϑ} = {u : ℂ | u ≠ 0} := by
  ext u
  simp [su2SpectralNetwork_fst_eq_univ]

/-- Every point `(c t, p t)` along a smooth coupled `SU(2)` Stokes-wall lift
`IsSU2StokesWallLift ϑ c p a b` for `t ∈ Set.Ioo a b` belongs to `su2SpectralNetwork ϑ`. -/
theorem mem_su2SpectralNetwork_of_isSU2StokesWallLift
    {ϑ : ℝ} {c p : ℝ → ℂ} {a b : ℝ}
    (hlift : IsSU2StokesWallLift ϑ c p a b) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    (c t, p t) ∈ su2SpectralNetwork ϑ :=
  ⟨fun τ ↦ p (t + τ), congrArg p (add_zero t), (hlift t ht).2⟩

private noncomputable def su2StokesWallLiftCurve (ϑ b m t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ϑ / 2 : ℝ) : ℂ)) * Complex.I * (((b + 2 : ℝ) - m * t : ℝ) : ℂ)

private lemma su2StokesWallLiftCurve_isLift
    {ϑ a b m : ℝ} (hb : 0 < b) (hm_pos : 0 < m) (hm_le : m ≤ 1)
    {c : ℝ → ℂ}
    (hc_ray : ∀ t ∈ Set.Ioo a b, ∃ s : ℝ, 0 < s ∧
      c t = Complex.exp (Complex.I * (ϑ : ℂ)) * (s : ℂ)) :
    IsSU2StokesWallLift ϑ c (su2StokesWallLiftCurve ϑ b m) a b := by
  intro t ht
  rcases hc_ray t ht with ⟨s, hs, hct⟩
  set uHalf : ℂ := Complex.exp (Complex.I * ((ϑ / 2 : ℝ) : ℂ))
  have huHalf_sq : uHalf ^ 2 = Complex.exp (Complex.I * (ϑ : ℂ)) := by
    dsimp only [uHalf]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  set α : ℝ := (b + 2 : ℝ) - m * t
  have hα : 2 < α := by
    dsimp only [α]
    nlinarith [ht.2]
  have hsq_ne : (su2StokesWallLiftCurve ϑ b m t) ^ 2 ≠ c t := by
    intro heq
    have hmul : Complex.exp (Complex.I * (ϑ : ℂ)) * ((-(α ^ 2) : ℝ) : ℂ) =
        Complex.exp (Complex.I * (ϑ : ℂ)) * (s : ℂ) := by
      calc
        Complex.exp (Complex.I * (ϑ : ℂ)) * ((-(α ^ 2) : ℝ) : ℂ)
            = (uHalf * Complex.I * (α : ℂ)) ^ 2 := by
                rw [mul_pow, mul_pow, huHalf_sq, Complex.I_sq]
                push_cast
                ring
        _ = (su2StokesWallLiftCurve ϑ b m t) ^ 2 := rfl
        _ = c t := heq
        _ = Complex.exp (Complex.I * (ϑ : ℂ)) * (s : ℂ) := hct
    have hreal : -(α ^ 2) = s :=
      Complex.ofReal_inj.mp (mul_left_cancel₀ (Complex.exp_ne_zero _) hmul)
    linarith [sq_nonneg α]
  refine ⟨hsq_ne, ?_⟩
  set R : ℝ := α ^ 2 + s
  have hR : 0 < R := by positivity
  set y : ℂ := uHalf * Complex.I * (Real.sqrt R : ℂ)
  set v : ℂ := uHalf * Complex.I * ((-m : ℝ) : ℂ)
  set r : ℝ := 2 * m * Real.sqrt R
  have hr : 0 < r := by positivity
  have hy_sq :
      y ^ 2 = su2SWDiffCoeff (c t) ((fun τ ↦ su2StokesWallLiftCurve ϑ b m (t + τ)) 0) := by
    have hsq : (Real.sqrt R : ℂ) ^ 2 = (R : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hR.le]
    have hp0 : su2StokesWallLiftCurve ϑ b m (t + 0) = uHalf * Complex.I * (α : ℂ) := by
      rw [add_zero]
      rfl
    change y ^ 2 = (su2StokesWallLiftCurve ϑ b m (t + 0)) ^ 2 - c t
    rw [hp0, hct]
    calc
      y ^ 2 = uHalf ^ 2 * Complex.I ^ 2 * (Real.sqrt R : ℂ) ^ 2 := by
          dsimp only [y]
          ring
      _ = Complex.exp (Complex.I * (ϑ : ℂ)) * (-1) * (R : ℂ) := by
          rw [huHalf_sq, Complex.I_sq, hsq]
      _ = (uHalf * Complex.I * (α : ℂ)) ^ 2 - Complex.exp (Complex.I * (ϑ : ℂ)) * (s : ℂ) := by
          rw [mul_pow, mul_pow, huHalf_sq, Complex.I_sq]
          dsimp only [R]
          push_cast
          ring
  have hderiv : HasDerivAt (fun τ ↦ su2StokesWallLiftCurve ϑ b m (t + τ)) v 0 := by
    have hlin : (fun τ : ℝ ↦ su2StokesWallLiftCurve ϑ b m (t + τ)) =
        fun τ : ℝ ↦ uHalf * Complex.I * (α : ℂ) + v * (τ : ℂ) := by
      ext τ
      dsimp only [su2StokesWallLiftCurve, uHalf, α, v]
      push_cast
      ring
    rw [hlin]
    exact hasDerivAt_linear_complex (uHalf * Complex.I * (α : ℂ)) v 0
  have hexp : Complex.exp (-Complex.I * (ϑ : ℂ)) * Complex.exp (Complex.I * (ϑ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hstokes : Complex.exp (-Complex.I * (ϑ : ℂ)) * (2 * y * v) = (r : ℂ) := by
    calc
      Complex.exp (-Complex.I * (ϑ : ℂ)) * (2 * y * v)
          = (Complex.exp (-Complex.I * (ϑ : ℂ)) * (uHalf ^ 2 * Complex.I ^ 2)) *
              (2 * ((-m : ℝ) : ℂ) * (Real.sqrt R : ℂ)) := by
                dsimp only [y, v]
                ring
      _ = (Complex.exp (-Complex.I * (ϑ : ℂ)) * Complex.exp (Complex.I * (ϑ : ℂ))) *
            ((-1 : ℂ) * (2 * -(m : ℂ) * (Real.sqrt R : ℂ))) := by
              rw [huHalf_sq, Complex.I_sq]
              push_cast
              ring
      _ = 1 * (2 * (m : ℂ) * (Real.sqrt R : ℂ)) := by
              rw [hexp]
              ring
      _ = (r : ℂ) := by
              dsimp only [r]
              push_cast
              ring
  exact ⟨y, v, r, hr, hy_sq, hderiv, hstokes⟩

/-- Over any base trajectory `c : ℝ → ℂ` on `(a, b)` (`a < 0 < b`) lying along the wall ray
`c t ∈ e^{iϑ} ℝ_{>0}`, there is no unique smooth coupled `SU(2)` Stokes-wall lift
`IsSU2StokesWallLift ϑ c p a b` modulo `Set.EqOn` on `Set.Ioo a b`: the distinct smooth coupled
curves `p₁(t) = e^{iϑ/2} i (b + 2 - t)` and `p₂(t) = e^{iϑ/2} i (b + 2 - t / 2)` both satisfy
`IsSU2StokesWallLift ϑ c p_j a b` (and even share `p₁ 0 = p₂ 0`) while `p₁ (b / 2) ≠ p₂ (b / 2)`. -/
theorem disprove_su2_lift_uniqueness (ϑ : ℝ) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (c : ℝ → ℂ)
    (hc_ray : ∀ t ∈ Set.Ioo a b, ∃ s : ℝ, 0 < s ∧
      c t = Complex.exp (Complex.I * (ϑ : ℂ)) * (s : ℂ)) :
    ¬ (∃ p : ℝ → ℂ, IsSU2StokesWallLift ϑ c p a b ∧
        ∀ p' : ℝ → ℂ, IsSU2StokesWallLift ϑ c p' a b → Set.EqOn p' p (Set.Ioo a b)) := by
  let p₁ : ℝ → ℂ := su2StokesWallLiftCurve ϑ b 1
  let p₂ : ℝ → ℂ := su2StokesWallLiftCurve ϑ b (1 / 2)
  have hp₁ : IsSU2StokesWallLift ϑ c p₁ a b :=
    su2StokesWallLiftCurve_isLift hb zero_lt_one le_rfl hc_ray
  have hp₂ : IsSU2StokesWallLift ϑ c p₂ a b :=
    su2StokesWallLiftCurve_isLift hb (by norm_num) (by norm_num) hc_ray
  rintro ⟨p, _, huniq⟩
  have ht₀ : b / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have heq : p₁ (b / 2) = p₂ (b / 2) := (huniq p₁ hp₁ ht₀).trans (huniq p₂ hp₂ ht₀).symm
  have hcoeff : (((b + 2 : ℝ) - 1 * (b / 2) : ℝ) : ℂ) =
      (((b + 2 : ℝ) - (1 / 2 : ℝ) * (b / 2) : ℝ) : ℂ) :=
    mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) heq
  have hreal : (b + 2 : ℝ) - 1 * (b / 2) = (b + 2 : ℝ) - (1 / 2 : ℝ) * (b / 2) :=
    Complex.ofReal_inj.mp hcoeff
  linarith

/-- Global branch-point-anchored primary WKB `S`-wall on the trace-free `𝔰𝔩₂(ℂ)` Airy Hitchin
spectral curve `Σ_u = {(z, y) ∈ ℂ × ℂ : y^2 = z - u}`: starts at the branch point `z(0) = u`,
remains in the complement `z(t) ≠ u` for all `t > 0`, lifts to sheets `± y(t)` with
`y(t)^2 = z(t) - u`, and satisfies `e^{-iϑ} (2 y(t) z'(t)) ∈ ℝ_{>0}` for all `t > 0`. -/
def IsAiryBranchAnchoredSWall (ϑ : ℝ) (u : ℂ) (z y : ℝ → ℂ) : Prop :=
  z 0 = u ∧
  (∀ t : ℝ, 0 < t → z t ≠ u) ∧
  (∀ t : ℝ, (y t) ^ 2 = z t - u) ∧
  ∃ w : ℝ → ℂ, (∀ t : ℝ, HasDerivAt z (w t) t) ∧
    ∀ t : ℝ, 0 < t → ∃ r : ℝ, 0 < r ∧
      Complex.exp (-Complex.I * (ϑ : ℂ)) * (2 * y t * w t) = (r : ℂ)

/-- Global branch-point-anchored spectral network `W_ϑ^{\mathrm{Airy}} ⊆ ℂ × ℂ` consisting of all
pairs `(u, p)` visited at positive parameter `t > 0` by a branch-point-anchored primary `S`-wall
over `u`. -/
def airyBranchAnchoredNetwork (ϑ : ℝ) : Set (ℂ × ℂ) :=
  {up : ℂ × ℂ | ∃ (z y : ℝ → ℂ) (t : ℝ),
    0 < t ∧ z t = up.2 ∧ IsAiryBranchAnchoredSWall ϑ up.1 z y}

/-- Even when restricted strictly to global branch-point-anchored primary WKB `S`-walls on the
irreducible curve `y^2 = z - u`, the projection to the Hitchin base `ℂ` equals `Set.univ`. -/
theorem airyBranchAnchoredNetwork_fst_eq_univ (ϑ : ℝ) :
    Prod.fst '' airyBranchAnchoredNetwork ϑ = Set.univ := by
  ext u
  simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ, iff_true]
  let s : ℂ := Complex.exp (Complex.I * ((ϑ / 3 : ℝ) : ℂ))
  let z : ℝ → ℂ := fun t ↦ u + s ^ 2 * (t : ℂ) ^ 2
  let y : ℝ → ℂ := fun t ↦ s * (t : ℂ)
  let w : ℝ → ℂ := fun t ↦ 2 * s ^ 2 * (t : ℂ)
  have hs_ne : s ≠ 0 := Complex.exp_ne_zero _
  refine ⟨z 1, z, y, 1, zero_lt_one, rfl, ?_⟩
  refine ⟨by simp [z], ?_, ?_, w, ?_, ?_⟩
  · intro t ht hzt
    have hmul : s ^ 2 * (t : ℂ) ^ 2 = 0 := by
      have hsub := congrArg (fun x ↦ x - u) hzt
      simpa [z] using hsub
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    exact mul_ne_zero (pow_ne_zero 2 hs_ne) (pow_ne_zero 2 ht_ne) hmul
  · intro t
    dsimp only [y, z]
    ring
  · intro t
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) ^ 2) (2 * (t : ℂ) ^ (2 - 1) * 1) t := h1.pow 2
    have h3 : HasDerivAt (fun τ : ℝ ↦ s ^ 2 * (τ : ℂ) ^ 2)
        (s ^ 2 * (2 * (t : ℂ) ^ (2 - 1) * 1)) t := h2.const_mul (s ^ 2)
    have h4 := h3.const_add u
    convert h4 using 1
    dsimp only [w]
    ring
  · intro t ht
    refine ⟨4 * t ^ 2, by positivity, ?_⟩
    have hs3 : Complex.exp (-Complex.I * (ϑ : ℂ)) * s ^ 3 = 1 := by
      have hpow : s ^ 3 = Complex.exp (Complex.I * (ϑ : ℂ)) := by
        dsimp only [s]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hpow, ← Complex.exp_add]
      simp
    calc
      Complex.exp (-Complex.I * (ϑ : ℂ)) * (2 * y t * w t)
          = (Complex.exp (-Complex.I * (ϑ : ℂ)) * s ^ 3) * (4 * (t : ℂ) ^ 2) := by
            dsimp only [y, w]
            ring
      _ = 1 * (4 * (t : ℂ) ^ 2) := by rw [hs3]
      _ = ((4 * t ^ 2 : ℝ) : ℂ) := by
            push_cast
            ring

/-- Electromagnetic period central charge `Z_{(p, q)}(u) = p * a_D(u) + q * a(u)` associated to
Seiberg–Witten period maps `a, a_D : ℂ → ℂ`. -/
def seibergWittenPeriodCharge (a aD : ℂ → ℂ) (γ : ℤ × ℤ) (u : ℂ) : ℂ :=
  (γ.1 : ℂ) * aD u + (γ.2 : ℂ) * a u

/-- Linear rank-two central charge `Z_{(p, q)}(u) = (p + i q) u` on `ℂ`. -/
def su2LinearCentralCharge (γ : ℤ × ℤ) (u : ℂ) : ℂ :=
  ((γ.1 : ℂ) + Complex.I * (γ.2 : ℂ)) * u

@[simp, grind =]
theorem su2LinearCentralCharge_apply (γ : ℤ × ℤ) (u : ℂ) :
    su2LinearCentralCharge γ u = ((γ.1 : ℂ) + Complex.I * (γ.2 : ℂ)) * u := rfl

private lemma characteristicHF_linear_charge_10 (u : ℂ) :
    characteristicHFVectorField (canonicalComplexStructure ℂ ℂ)
      (su2LinearCentralCharge (1, 0)) 0 u =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm (-1 : ℂ) := by
  have hpot : wallPotential (su2LinearCentralCharge (1, 0)) 0 = fun x : ℂ ↦ x.im := by
    ext x
    rw [wallPotential_apply, rotatedCentralCharge_apply]
    simp
  have hgrad : NormedSpace.fromTangentSpace (𝕜 := ℝ) u
      (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ)
        (wallPotential (su2LinearCentralCharge (1, 0)) 0) u) = Complex.I := by
    refine ext_inner_right ℝ fun v ↦ ?_
    let v' : TangentSpace 𝓘(ℝ, ℂ) u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm v
    have hv : v = NormedSpace.fromTangentSpace (𝕜 := ℝ) u v' := by simp [v']
    rw [hv, ← TauCeti.Manifold.inner_tangentSpace_vectorSpace,
      TauCeti.Manifold.inner_mgradient, hpot, TauCeti.mvfderiv_eq_fderiv_apply]
    have him : (fun x : ℂ ↦ x.im) = Complex.imCLM := rfl
    rw [him, Complex.imCLM.fderiv]
    change Complex.imCLM (NormedSpace.fromTangentSpace (𝕜 := ℝ) u v') =
      ⟪Complex.I, NormedSpace.fromTangentSpace (𝕜 := ℝ) u v'⟫
    simp [v', Complex.inner]
  rw [characteristicHFVectorField_def]
  let v : ℂ := hfVectorField ℂ (su2LinearCentralCharge (1, 0)) 0 u
  have hJ : (canonicalComplexStructure ℂ ℂ) u v = Complex.I • v :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply u v
  change -((canonicalComplexStructure ℂ ℂ) u v) = _
  rw [hJ, NormedSpace.fromTangentSpace_symm_apply]
  have hv : v = -Complex.I := by
    dsimp only [v]
    rw [hfVectorField_def]
    rw [NormedSpace.fromTangentSpace_apply] at hgrad
    rw [hgrad]
    rfl
  rw [hv]
  simp only [smul_eq_mul, mul_neg, Complex.I_mul_I, neg_neg]
  rfl

private lemma su2WitnessCurve_props :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, ∃ s : ℝ, 0 < s ∧
      (2 : ℂ) + (-1 : ℂ) * (t : ℂ) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * (s : ℂ)) ∧
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, (2 : ℂ) + (-1 : ℂ) * (t : ℂ) ≠ 0) ∧
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (2 : ℂ) + (-1 : ℂ) * (t : ℂ) ∈
        marginalStabilityWall (su2LinearCentralCharge (1, 0)) 0) ∧
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ (2 : ℂ) + (-1 : ℂ) * (τ : ℂ))
        (characteristicHFVectorField (canonicalComplexStructure ℂ ℂ)
          (su2LinearCentralCharge (1, 0)) 0 ((2 : ℂ) + (-1 : ℂ) * (t : ℂ))) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨2 - t, by linarith [ht.2], ?_⟩
    simp
    ring
  · intro t ht h0
    have hre := congrArg Complex.re h0
    norm_num at hre
    linarith [ht.2]
  · intro t ht
    have hpos : 0 < 2 - t := by linarith [ht.2]
    have hval : su2LinearCentralCharge (1, 0) ((2 : ℂ) + (-1 : ℂ) * (t : ℂ)) =
        ((2 - t : ℝ) : ℂ) := by
      simp [su2LinearCentralCharge]
      ring
    refine ⟨?_, 2 - t, hpos, ?_⟩
    · rw [hval]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    · rw [rotatedCentralCharge_apply, hval]
      simp
  · intro t _
    rw [characteristicHF_linear_charge_10]
    exact hasDerivAt_linear_complex 2 (-1) t

/-- Joint non-vacuity witness for the hypotheses of `SU2LiftProjectionClaim` on `ℂ \ {0}` with
`su2LinearCentralCharge` at `ϑ = 0`, exhibiting a non-constant characteristic Hessian flow
trajectory `c(t) = 2 - t` on `(-1, 1)` remaining strictly inside the marginal stability wall. -/
theorem nonvacuity_theorem1_2_hypotheses :
    su2LinearCentralCharge (1, 0) 2 ≠ 0 ∧
    (2 : ℂ) ∈ marginalStabilityWall (su2LinearCentralCharge (1, 0)) 0 ∧
    ∃ (γ : ℤ × ℤ) (a b : ℝ) (c : ℝ → ℂ),
      a < 0 ∧ 0 < b ∧
      c 0 = 2 ∧
      c 0 ≠ c (1 / 2) ∧
      (∀ t ∈ Set.Ioo a b, c t ≠ 0) ∧
      (∀ t ∈ Set.Ioo a b, c t ∈ marginalStabilityWall (su2LinearCentralCharge γ) 0) ∧
      (∀ t ∈ Set.Ioo a b, HasDerivAt c (characteristicHFVectorField
        (canonicalComplexStructure ℂ ℂ) (su2LinearCentralCharge γ) 0 (c t)) t) := by
  rcases su2WitnessCurve_props with ⟨_, hne, hwall, hderiv⟩
  refine ⟨by norm_num [su2LinearCentralCharge], ?_, (1, 0), -1, 1,
    fun t : ℝ ↦ (2 : ℂ) + (-1 : ℂ) * (t : ℂ),
    by norm_num, by norm_num, by simp, ?_, hne, hwall, hderiv⟩
  · refine ⟨by norm_num [su2LinearCentralCharge], 2, by norm_num, ?_⟩
    rw [rotatedCentralCharge_apply]
    simp
  · intro h
    have hre := congrArg Complex.re h
    norm_num at hre

/-- General refutation of `SU2LiftProjectionClaim Z`: if at some phase `ϑ` and regular base point
`u₀ ≠ 0`, every charge `γ ∈ ℤ × ℤ` avoids `marginalStabilityWall (Z γ) ϑ` at `u₀`, then
`SU2LiftProjectionClaim Z` is false. -/
theorem disprove_su2LiftProjection_of_wall_avoided
    (Z : ℤ × ℤ → ℂ → ℂ) (ϑ : ℝ) (u₀ : ℂ) (hu₀ : u₀ ≠ 0)
    (havoid : ∀ γ : ℤ × ℤ, u₀ ∉ marginalStabilityWall (Z γ) ϑ) :
    ¬ SU2LiftProjectionClaim Z := by
  intro hclaim
  have hmem : u₀ ∈ {u : ℂ | u ≠ 0 ∧ u ∈ Prod.fst '' su2SpectralNetwork ϑ} := by
    rw [su2SpectralNetwork_fst_inter_compl_zero]
    exact hu₀
  rw [(hclaim ϑ).1] at hmem
  rcases hmem with ⟨_, γ, a, b, c, ha, hb, hc0, hwall, _⟩
  exact havoid γ (hc0 ▸ hwall 0 ⟨ha, hb⟩)

private lemma no_nat_sq_eq_two_mul_sq (a b : ℕ) (hb : 0 < b) (h : 2 * b ^ 2 = a ^ 2) :
    False := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    have ha_even : a % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · exact h0
      · have hmod : a ^ 2 % 2 = 1 := by
          rw [sq, Nat.mul_mod, h1]
        have heven : (2 * b ^ 2) % 2 = 0 := by omega
        omega
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero ha_even
    have hb_sq : b ^ 2 = 2 * k ^ 2 := by linarith
    have hb_even : b % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exact h0
      · have hmod : b ^ 2 % 2 = 1 := by
          rw [sq, Nat.mul_mod, h1]
        have heven : (2 * k ^ 2) % 2 = 0 := by omega
        omega
    obtain ⟨l, rfl⟩ := Nat.dvd_of_mod_eq_zero hb_even
    have hl_pos : 0 < l := by omega
    have hk_lt : k < 2 * k := by nlinarith
    exact ih k hk_lt l hl_pos (by linarith)

private lemma exists_phase_avoiding_seibergWitten_walls
    (a aD : ℂ → ℂ) (u₀ : ℂ) (ha : a u₀ ≠ 0) (him : (aD u₀ / a u₀).im ≠ 0) :
    ∃ ϑ₀ : ℝ, ∀ γ : ℤ × ℤ,
      u₀ ∉ marginalStabilityWall (seibergWittenPeriodCharge a aD γ) ϑ₀ := by
  set τ : ℂ := aD u₀ / a u₀
  have haD_eq : aD u₀ = τ * a u₀ := (div_mul_cancel₀ (aD u₀) ha).symm
  set w : ℂ := (1 + (Real.sqrt 2 : ℂ) * τ) * a u₀
  have hw_im1 : (1 + (Real.sqrt 2 : ℂ) * τ).im ≠ 0 := by
    have hcalc : (1 + (Real.sqrt 2 : ℂ) * τ).im = Real.sqrt 2 * τ.im := by
      simp [Complex.mul_im]
    rw [hcalc]
    exact mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) him
  have hw_ne : w ≠ 0 := by
    refine mul_ne_zero ?_ ha
    intro h0
    apply hw_im1
    rw [h0, Complex.zero_im]
  let ϑ₀ : ℝ := Complex.arg w
  have hw_polar : Complex.exp (-Complex.I * (ϑ₀ : ℂ)) * w = (‖w‖ : ℂ) := by
    have hmul : (‖w‖ : ℂ) * Complex.exp ((ϑ₀ : ℂ) * Complex.I) = w :=
      Complex.norm_mul_exp_arg_mul_I w
    calc
      Complex.exp (-Complex.I * (ϑ₀ : ℂ)) * w
          = Complex.exp (-Complex.I * (ϑ₀ : ℂ)) *
              ((‖w‖ : ℂ) * Complex.exp ((ϑ₀ : ℂ) * Complex.I)) := by rw [hmul]
      _ = (‖w‖ : ℂ) *
            (Complex.exp (-Complex.I * (ϑ₀ : ℂ)) * Complex.exp ((ϑ₀ : ℂ) * Complex.I)) := by ring
      _ = (‖w‖ : ℂ) * 1 := by
            rw [← Complex.exp_add]
            have hzero : -Complex.I * (ϑ₀ : ℂ) + (ϑ₀ : ℂ) * Complex.I = 0 := by ring
            rw [hzero, Complex.exp_zero]
      _ = (‖w‖ : ℂ) := mul_one _
  refine ⟨ϑ₀, fun γ hmem ↦ ?_⟩
  rcases hmem with ⟨_, r, hr, hrot⟩
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set c : ℝ := r / ‖w‖
  have hc_pos : 0 < c := div_pos hr hnorm_pos
  have hexp_ne : Complex.exp (-Complex.I * (ϑ₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hZ_eq : seibergWittenPeriodCharge a aD γ u₀ = (c : ℂ) * w := by
    apply mul_left_cancel₀ hexp_ne
    rw [← rotatedCentralCharge_apply, hrot]
    calc
      (r : ℂ) = (c : ℂ) * (‖w‖ : ℂ) := by
        dsimp only [c]
        push_cast
        exact (div_mul_cancel₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')).symm
      _ = (c : ℂ) * (Complex.exp (-Complex.I * (ϑ₀ : ℂ)) * w) := by rw [hw_polar]
      _ = Complex.exp (-Complex.I * (ϑ₀ : ℂ)) * ((c : ℂ) * w) := by ring
  have hrel : ((γ.1 : ℂ) * τ + (γ.2 : ℂ)) * a u₀ =
      ((c : ℂ) * (1 + (Real.sqrt 2 : ℂ) * τ)) * a u₀ := by
    calc
      ((γ.1 : ℂ) * τ + (γ.2 : ℂ)) * a u₀
          = (γ.1 : ℂ) * (τ * a u₀) + (γ.2 : ℂ) * a u₀ := by ring
      _ = seibergWittenPeriodCharge a aD γ u₀ := by
            rw [← haD_eq]
            rfl
      _ = (c : ℂ) * w := hZ_eq
      _ = ((c : ℂ) * (1 + (Real.sqrt 2 : ℂ) * τ)) * a u₀ := by
            dsimp only [w]
            ring
  have hlin : (γ.1 : ℂ) * τ + (γ.2 : ℂ) = (c : ℂ) * (1 + (Real.sqrt 2 : ℂ) * τ) :=
    mul_right_cancel₀ ha hrel
  have him_eq := congrArg Complex.im hlin
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, zero_mul, add_zero, zero_add] at him_eq
  have hp_eq : (γ.1 : ℝ) = c * Real.sqrt 2 :=
    mul_right_cancel₀ him (him_eq.trans (mul_assoc c (Real.sqrt 2) τ.im).symm)
  have hre_eq := congrArg Complex.re hlin
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, zero_mul, sub_zero] at hre_eq
  have hq_eq : (γ.2 : ℝ) = c := by
    rw [hp_eq] at hre_eq
    linarith
  have hsq_real : ((γ.1 ^ 2 : ℤ) : ℝ) = ((2 * γ.2 ^ 2 : ℤ) : ℝ) := by
    push_cast
    rw [hp_eq, hq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hsq_int : γ.1 ^ 2 = 2 * γ.2 ^ 2 := Int.cast_injective hsq_real
  have hq_ne : γ.2 ≠ 0 := by
    intro hq0
    rw [hq0, Int.cast_zero] at hq_eq
    linarith
  have h1sq : (γ.1.natAbs : ℤ) ^ 2 = γ.1 ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have h2sq : (γ.2.natAbs : ℤ) ^ 2 = γ.2 ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  exact no_nat_sq_eq_two_mul_sq γ.1.natAbs γ.2.natAbs (Int.natAbs_pos.mpr hq_ne)
    (by exact_mod_cast (by linarith [hsq_int, h1sq, h2sq] :
      2 * (γ.2.natAbs : ℤ) ^ 2 = (γ.1.natAbs : ℤ) ^ 2))

/-- Formal refutation of `SU2LiftProjectionClaim` for any Seiberg–Witten period pair `a, aD : ℂ → ℂ`
admitting a regular point `u₀ ≠ 0` where `a(u₀) ≠ 0` and `(aD(u₀) / a(u₀)).im ≠ 0` (which holds
everywhere on the regular pure `SU(2)` Coulomb branch by positivity of `Im(τ)`). -/
theorem disprove_su2LiftProjection_seibergWitten
    (a aD : ℂ → ℂ) (u₀ : ℂ) (hu₀ : u₀ ≠ 0) (ha : a u₀ ≠ 0)
    (him : (aD u₀ / a u₀).im ≠ 0) :
    ¬ SU2LiftProjectionClaim (seibergWittenPeriodCharge a aD) := by
  rcases exists_phase_avoiding_seibergWitten_walls a aD u₀ ha him with ⟨ϑ₀, havoid⟩
  exact disprove_su2LiftProjection_of_wall_avoided
    (seibergWittenPeriodCharge a aD) ϑ₀ u₀ hu₀ havoid

/-- Formal refutation of the lift–projection duality (`Theorem 1.2`) even when restricted to global
branch-point-anchored primary WKB `S`-walls on the irreducible trace-free `𝔰𝔩₂(ℂ)` Airy spectral
curve `y^2 = z - u`: for any Seiberg–Witten period pair `(a, aD)` and regular point `u₀ ≠ 0` with
`a(u₀) ≠ 0` and `(aD(u₀) / a(u₀)).im ≠ 0`, there exists a phase `ϑ₀ : ℝ` such that `u₀` lies in the
base projection `Prod.fst '' airyBranchAnchoredNetwork ϑ₀` yet avoids every marginal stability wall
`marginalStabilityWall (seibergWittenPeriodCharge a aD γ) ϑ₀`, proving that both the full and
regular-locus base projections strictly differ from the union of marginal stability walls. -/
theorem disprove_airy_lift_projection
    (a aD : ℂ → ℂ) (u₀ : ℂ) (hu₀ : u₀ ≠ 0) (ha : a u₀ ≠ 0)
    (him : (aD u₀ / a u₀).im ≠ 0) :
    ∃ ϑ₀ : ℝ,
      u₀ ∈ Prod.fst '' airyBranchAnchoredNetwork ϑ₀ ∧
      (∀ γ : ℤ × ℤ, u₀ ∉ marginalStabilityWall (seibergWittenPeriodCharge a aD γ) ϑ₀) ∧
      Prod.fst '' airyBranchAnchoredNetwork ϑ₀ ≠
        {u : ℂ | ∃ γ : ℤ × ℤ, u ∈ marginalStabilityWall (seibergWittenPeriodCharge a aD γ) ϑ₀} ∧
      {u : ℂ | u ≠ 0 ∧ u ∈ Prod.fst '' airyBranchAnchoredNetwork ϑ₀} ≠
        {u : ℂ | u ≠ 0 ∧ ∃ γ : ℤ × ℤ,
          u ∈ marginalStabilityWall (seibergWittenPeriodCharge a aD γ) ϑ₀} := by
  rcases exists_phase_avoiding_seibergWitten_walls a aD u₀ ha him with ⟨ϑ₀, havoid⟩
  have hmem : u₀ ∈ Prod.fst '' airyBranchAnchoredNetwork ϑ₀ := by
    rw [airyBranchAnchoredNetwork_fst_eq_univ]
    trivial
  refine ⟨ϑ₀, hmem, havoid, ?_, ?_⟩
  · intro heq
    have hwall : u₀ ∈ {u : ℂ | ∃ γ : ℤ × ℤ,
        u ∈ marginalStabilityWall (seibergWittenPeriodCharge a aD γ) ϑ₀} := by
      rw [← heq]
      exact hmem
    rcases hwall with ⟨γ, hγ⟩
    exact havoid γ hγ
  · intro heq
    have hreg : u₀ ∈ {u : ℂ | u ≠ 0 ∧ u ∈ Prod.fst '' airyBranchAnchoredNetwork ϑ₀} :=
      ⟨hu₀, hmem⟩
    rw [heq] at hreg
    rcases hreg with ⟨_, γ, hγ⟩
    exact havoid γ hγ

/-- Formal disproof of `SU2LiftProjectionClaim` for the linear rank-two central charge
`su2LinearCentralCharge` on `ℂ \ {0}`. -/
theorem disprove_theorem1_2_su2 : ¬ SU2LiftProjectionClaim su2LinearCentralCharge := by
  have heq : su2LinearCentralCharge =
      seibergWittenPeriodCharge (fun u ↦ Complex.I * u) (fun u ↦ u) := by
    ext γ u
    simp [su2LinearCentralCharge, seibergWittenPeriodCharge]
    ring
  rw [heq]
  refine disprove_su2LiftProjection_seibergWitten
    (fun u ↦ Complex.I * u) (fun u ↦ u) 1 one_ne_zero (by simp) ?_
  have hdiv : (1 : ℂ) / (Complex.I * 1) = -Complex.I := by
    rw [mul_one, one_div, Complex.inv_I]
  rw [hdiv]
  simp

/-- Direct formal disproof of the second (coupled lift existence and `Set.EqOn` uniqueness)
conjunct of `SU2LiftProjectionClaim su2LinearCentralCharge`: along the wall-aligned characteristic
Hessian flow trajectory `c(t) = 2 - t` on `(-1, 1)` at `ϑ = 0` from
`nonvacuity_theorem1_2_hypotheses`, smooth coupled `IsSU2StokesWallLift` lifts fail `Set.EqOn`
uniqueness (even sharing the initial point `p(0)`). -/
theorem disprove_theorem1_2_su2_lift_uniqueness :
    ¬ ∀ ϑ : ℝ, ∀ (γ : ℤ × ℤ) (a b : ℝ) (c : ℝ → ℂ),
      a < 0 → 0 < b →
      (∀ t ∈ Set.Ioo a b, c t ≠ 0) →
      (∀ t ∈ Set.Ioo a b, c t ∈ marginalStabilityWall (su2LinearCentralCharge γ) ϑ) →
      (∀ t ∈ Set.Ioo a b, HasDerivAt c (characteristicHFVectorField
        (canonicalComplexStructure ℂ ℂ) (su2LinearCentralCharge γ) ϑ (c t)) t) →
      ∃ p : ℝ → ℂ, IsSU2StokesWallLift ϑ c p a b ∧
        ∀ p' : ℝ → ℂ, IsSU2StokesWallLift ϑ c p' a b → Set.EqOn p' p (Set.Ioo a b) := by
  intro hclaim
  rcases su2WitnessCurve_props with ⟨hray, hne, hwall, hderiv⟩
  exact disprove_su2_lift_uniqueness 0 (by norm_num) (by norm_num)
    (fun t : ℝ ↦ (2 : ℂ) + (-1 : ℂ) * (t : ℂ)) hray
    (hclaim 0 (1, 0) (-1) 1 (fun t : ℝ ↦ (2 : ℂ) + (-1 : ℂ) * (t : ℂ))
      (by norm_num) (by norm_num) hne hwall hderiv)

end SpectralNetworkLiftDisproof

section TropicalScatteringDisproof

/-- Skew-symmetric Euler pairing `⟨(a₁, b₁), (a₂, b₂)⟩ = a₁ b₂ - a₂ b₁` on `ℤ × ℤ`. -/
def rank2EulerPairing (α β : ℤ × ℤ) : ℤ :=
  α.1 * β.2 - α.2 * β.1

@[simp, grind =]
theorem rank2EulerPairing_apply (a₁ b₁ a₂ b₂ : ℤ) :
    rank2EulerPairing (a₁, b₁) (a₂, b₂) = a₁ * b₂ - b₁ * a₂ := rfl

theorem rank2EulerPairing_skew (α β : ℤ × ℤ) :
    rank2EulerPairing α β = -rank2EulerPairing β α := by
  simp [rank2EulerPairing]
  ring

@[simp, grind =]
theorem rank2EulerPairing_self (α : ℤ × ℤ) :
    rank2EulerPairing α α = 0 := by
  simp [rank2EulerPairing]
  ring

/-- Classical Poisson bracket `{x^α, x^β} = ⟨α, β⟩ x^{α + β}` on the commutative Laurent polynomial
algebra `QuantumTorus (1 : ℝˣ)`. -/
noncomputable def classicalTropicalBracket :
    QuantumTorus (1 : ℝˣ) →ₗ[ℝ] QuantumTorus (1 : ℝˣ) →ₗ[ℝ] QuantumTorus (1 : ℝˣ) :=
  (QuantumTorus.basisMonomials (1 : ℝˣ)).constr ℝ fun α ↦
    (QuantumTorus.basisMonomials (1 : ℝˣ)).constr ℝ fun β ↦
      (rank2EulerPairing α β : ℝ) • QuantumTorus.basis (α.1 + β.1) (α.2 + β.2)

@[simp, grind =]
theorem classicalTropicalBracket_basis (a₁ b₁ a₂ b₂ : ℤ) :
    classicalTropicalBracket (QuantumTorus.basis a₁ b₁) (QuantumTorus.basis a₂ b₂) =
      (rank2EulerPairing (a₁, b₁) (a₂, b₂) : ℝ) •
        QuantumTorus.basis (a₁ + a₂) (b₁ + b₂) := by
  rw [classicalTropicalBracket, ← QuantumTorus.basisMonomials_apply (1 : ℝˣ) (a₁, b₁),
    ← QuantumTorus.basisMonomials_apply (1 : ℝˣ) (a₂, b₂),
    Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- Infinitesimal classical tropical wall-crossing derivation `D_α = {x^α, ·}` on
`QuantumTorus (1 : ℝˣ)`. -/
noncomputable def classicalTropicalDerivation (α : ℤ × ℤ) :
    QuantumTorus (1 : ℝˣ) →ₗ[ℝ] QuantumTorus (1 : ℝˣ) :=
  classicalTropicalBracket (QuantumTorus.basis α.1 α.2)

@[simp, grind =]
theorem classicalTropicalDerivation_basis (α : ℤ × ℤ) (a b : ℤ) :
    classicalTropicalDerivation α (QuantumTorus.basis a b) =
      (rank2EulerPairing α (a, b) : ℝ) • QuantumTorus.basis (α.1 + a) (α.2 + b) := by
  simp [classicalTropicalDerivation]

/-- Formal disproof of commutativity for the classical tropical wall-crossing derivations
`D_{(1, 0)}` and `D_{(0, 1)}` of `A_2` simple roots on `QuantumTorus (1 : ℝˣ)`. -/
theorem disprove_corollary8_1_classical_commutativity :
    classicalTropicalDerivation (1, 0)
      (classicalTropicalDerivation (0, 1) (QuantumTorus.basis 1 0)) ≠
    classicalTropicalDerivation (0, 1)
      (classicalTropicalDerivation (1, 0) (QuantumTorus.basis 1 0)) := by
  intro heq
  have hcoeff := congrArg (QuantumTorus.coeff 2 1) heq
  simp [classicalTropicalDerivation_basis] at hcoeff

/-- Classical birational tropical scattering map
`θ_α(x₁, x₂) = (x₁ * (1 - x^α)^{-⟨α, e₁⟩}, x₂ * (1 - x^α)^{-⟨α, e₂⟩})` generated by the exponential
`exp({Li₂(x^α), ·})` for simple roots `α ∈ {(1, 0), (0, 1)}` on `(0, 1)^2 ⊆ ℝ × ℝ`. -/
noncomputable def tropicalClusterAutomorphism (α : ℤ × ℤ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let mon : ℝ := x.1 ^ α.1 * x.2 ^ α.2
  (x.1 * (1 - mon) ^ (-rank2EulerPairing α (1, 0)),
   x.2 * (1 - mon) ^ (-rank2EulerPairing α (0, 1)))

/-- Formal disproof of commutativity for the classical tropical scattering automorphisms
`θ_{(1, 0)}` and `θ_{(0, 1)}` of `A_2` simple roots at `(1 / 3, 1 / 3) ∈ (0, 1)^2`:
`(θ_{(1, 0)} ∘ θ_{(0, 1)})(1/3, 1/3) = (2/9, 3/7)` whereas
`(θ_{(0, 1)} ∘ θ_{(1, 0)})(1/3, 1/3) = (1/6, 1/2)`. -/
theorem disprove_corollary8_1_automorphism_commutativity :
    tropicalClusterAutomorphism (1, 0) (tropicalClusterAutomorphism (0, 1) (1 / 3, 1 / 3)) ≠
    tropicalClusterAutomorphism (0, 1) (tropicalClusterAutomorphism (1, 0) (1 / 3, 1 / 3)) := by
  intro heq
  have hfst := congrArg Prod.fst heq
  norm_num [tropicalClusterAutomorphism, rank2EulerPairing] at hfst

/-- Multiple-cover binomial coefficient `C(k + ht - 1, ht - 1)` appearing in the tropical disk
exponent for a root of height `ht` at cover order `k`. -/
def cor81ClaimedMultiplicity (ht k : ℕ) : ℕ :=
  Nat.choose (k + ht - 1) (ht - 1)

/-- For a height-1 simple root (`ht = 1`, such as `α₁` or `α₂` in `A_2`),
`cor81ClaimedMultiplicity 1 k` equals `1`. -/
@[simp, grind =]
theorem cor81ClaimedMultiplicity_height_one (k : ℕ) :
    cor81ClaimedMultiplicity 1 k = 1 := by
  simp [cor81ClaimedMultiplicity]

/-- For a height-2 root (`ht = 2`, such as `α₁ + α₂` in `A_2`), `cor81ClaimedMultiplicity 2 k`
equals `k + 1`. -/
@[simp, grind =]
theorem cor81ClaimedMultiplicity_height_two (k : ℕ) :
    cor81ClaimedMultiplicity 2 k = k + 1 := by
  simp [cor81ClaimedMultiplicity]

end TropicalScatteringDisproof

section SoundCombinatoricsAndSeries

/-- Integrality of the Section 7.6 Cecotti–Vafa Narayana BPS index formula: `n + m` always divides
`C(n + m, n) * C(n + m, n + 1)`. -/
theorem h1Narayana_dvd (n m : ℕ) :
    (n + m) ∣ Nat.choose (n + m) n * Nat.choose (n + m) (n + 1) := by
  refine ⟨(Finset.univ.filter fun P :
      TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n + m))) ↦
        P.1.parts.card = n + 1).card, ?_⟩
  rw [mul_comm (Nat.choose (n + m) n)]
  exact (TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq (n + m) n).symm

/-- Exact natural-number quotient form of `h1NarayanaFormula n m` for all `n, m : ℕ`. -/
theorem h1NarayanaFormula_eq_natDiv (n m : ℕ) :
    h1NarayanaFormula n m =
      ((Nat.choose (n + m) n * Nat.choose (n + m) (n + 1) / (n + m) : ℕ) : ℚ) := by
  rw [h1NarayanaFormula_def]
  rcases Nat.eq_zero_or_pos (n + m) with h0 | hpos
  · rw [h0]
    simp
  · rw [Nat.cast_div (h1Narayana_dvd n m) (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Identification of the Section 7.6 Cecotti–Vafa Narayana formula `h1NarayanaFormula n m` with
the canonical Narayana number counting noncrossing partitions of `Fin (n + m)` into `n + 1`
blocks (`TauCeti.NoncrossingPartition`). -/
theorem h1NarayanaFormula_eq_card_noncrossingPartition (n m : ℕ) :
    h1NarayanaFormula n m =
      ((Finset.univ.filter fun P :
          TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (n + m))) ↦
            P.1.parts.card = n + 1).card : ℚ) := by
  rw [h1NarayanaFormula_eq_natDiv,
    TauCeti.NoncrossingPartition.card_parts_eq_div (Finset.univ : Finset (Fin (n + m))) n]
  simp [mul_comm]

/-- Exact evaluation `h1NarayanaFormula 0 1 = 1` matching `Ω(0, 1) = 1` in Section 7.6. -/
theorem h1NarayanaFormula_zero_one : h1NarayanaFormula 0 1 = 1 := by
  rw [h1NarayanaFormula_def]
  norm_num

/-- Exact evaluation `h1NarayanaFormula 1 1 = 1` matching `Ω(1, 1) = 1` in Section 7.6. -/
theorem h1NarayanaFormula_one_one : h1NarayanaFormula 1 1 = 1 := by
  rw [h1NarayanaFormula_def]
  norm_num

/-- Boundary discrepancy in Section 7.6: `h1NarayanaFormula 1 0 = 0 ≠ 1`, disagreeing with the
small-value verification claim `Ω(1, 0) = 1`. -/
theorem h1NarayanaFormula_one_zero_ne_one :
    h1NarayanaFormula 1 0 = 0 ∧ h1NarayanaFormula 1 0 ≠ 1 := by
  have h0 : h1NarayanaFormula 1 0 = 0 := by
    rw [h1NarayanaFormula_def]
    norm_num
  exact ⟨h0, by rw [h0]; norm_num⟩

/-- Index-order discrepancy in Section 7.6: `h1NarayanaFormula 2 1 = 1 ≠ 3`, disagreeing with the
small-value verification claim `Ω(2, 1) = 3`. -/
theorem h1NarayanaFormula_two_one_ne_three :
    h1NarayanaFormula 2 1 = 1 ∧ h1NarayanaFormula 2 1 ≠ 3 := by
  have h1 : h1NarayanaFormula 2 1 = 1 := by
    rw [h1NarayanaFormula_def]
    norm_num [Nat.choose]
  exact ⟨h1, by rw [h1]; norm_num⟩

private lemma choose_add_le_pow (k ht : ℕ) :
    Nat.choose (k + ht) (ht - 1) ≤ (k + ht) ^ ht := by
  calc
    Nat.choose (k + ht) (ht - 1) ≤ (k + ht) ^ (ht - 1) := Nat.choose_le_pow (k + ht) (ht - 1)
    _ ≤ (k + ht) ^ ht := by
      rcases Nat.eq_zero_or_pos (k + ht) with h0 | hpos
      · have hk : k = 0 := by omega
        have hht : ht = 0 := by omega
        simp [hk, hht]
      · exact Nat.pow_le_pow_right hpos (Nat.sub_le ht 1)

private lemma tropicalDiskTerm_nonneg (ht : ℕ) (s : ℝ) (k : ℕ) :
    0 ≤ tropicalDiskTerm ht s k := by
  rw [tropicalDiskTerm_def]
  positivity

private lemma tropicalDiskTerm_le (ht : ℕ) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    tropicalDiskTerm ht s k ≤ ((k + ht : ℕ) : ℝ) ^ ht * (Real.exp (-s)) ^ k := by
  rw [tropicalDiskTerm_def]
  have hinv : (1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_pos k
  have hchoose : (Nat.choose (k + ht) (ht - 1) : ℝ) ≤ ((k + ht : ℕ) : ℝ) ^ ht := by
    exact_mod_cast choose_add_le_pow k ht
  have hexp_eq : Real.exp (-(((k + 1 : ℕ) : ℝ) * s)) =
      Real.exp (-s) * (Real.exp (-s)) ^ k := by
    have harg : -(((k + 1 : ℕ) : ℝ) * s) = ((k + 1 : ℕ) : ℝ) * (-s) := by ring
    rw [harg, Real.exp_nat_mul, pow_succ']
  have hexp_le : Real.exp (-(((k + 1 : ℕ) : ℝ) * s)) ≤ (Real.exp (-s)) ^ k := by
    rw [hexp_eq]
    have hr1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [pow_nonneg (Real.exp_pos (-s)).le k]
  have hterm1 :
      (1 / ((k + 1 : ℕ) : ℝ)) * (Nat.choose (k + ht) (ht - 1) : ℝ) ≤
        ((k + ht : ℕ) : ℝ) ^ ht := by
    nlinarith [show (0 : ℝ) ≤ (Nat.choose (k + ht) (ht - 1) : ℝ) by positivity]
  nlinarith [pow_nonneg (Real.exp_pos (-s)).le k, Real.exp_pos (-(((k + 1 : ℕ) : ℝ) * s))]

/-- Absolute convergence of `∑' k, tropicalDiskTerm ht s k` for every root height `ht : ℕ` and
positive action `s > 0`. -/
theorem summable_tropicalDiskTerm (ht : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable (tropicalDiskTerm ht s) := by
  set r : ℝ := Real.exp (-s)
  have hr_pos : 0 < r := Real.exp_pos (-s)
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr_pos.le]
    exact hr_lt_one
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ ht * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one ht hr_norm
  have hshift : Summable (fun k : ℕ ↦ ((k + ht : ℕ) : ℝ) ^ ht * r ^ (k + ht)) :=
    (summable_nat_add_iff ht).mpr hgeom
  have hdom : Summable (fun k : ℕ ↦ ((k + ht : ℕ) : ℝ) ^ ht * r ^ k) := by
    have hmul : Summable (fun k : ℕ ↦ (r ^ ht)⁻¹ * (((k + ht : ℕ) : ℝ) ^ ht * r ^ (k + ht))) :=
      hshift.mul_left (r ^ ht)⁻¹
    refine hmul.congr fun k ↦ ?_
    rw [pow_add]
    field_simp [pow_ne_zero ht hr_pos.ne']
  refine Summable.of_nonneg_of_le (tropicalDiskTerm_nonneg ht s) ?_ hdom
  intro k
  exact tropicalDiskTerm_le ht hs.le k

private lemma tropicalDiskTerm_height_one_eq (s : ℝ) (k : ℕ) :
    tropicalDiskTerm 1 s k = (Real.exp (-s)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rw [tropicalDiskTerm_def]
  have harg : -(((k + 1 : ℕ) : ℝ) * s) = ((k + 1 : ℕ) : ℝ) * (-s) := by ring
  rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, harg, Real.exp_nat_mul]
  ring

/-- Closed-form logarithmic sum `∑' k, tropicalDiskTerm 1 s k = -Real.log (1 - Real.exp (-s))`
for height-one roots at positive action `s > 0`. -/
theorem tsum_tropicalDiskTerm_height_one {s : ℝ} (hs : 0 < s) :
    ∑' k : ℕ, tropicalDiskTerm 1 s k = -Real.log (1 - Real.exp (-s)) := by
  set x : ℝ := Real.exp (-s)
  have hx_pos : 0 < x := Real.exp_pos (-s)
  have hx_lt_one : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hx_abs : |x| < 1 := by
    rw [abs_of_pos hx_pos]
    exact hx_lt_one
  have hsum : HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - x)) := by
    simpa using Real.hasSum_pow_div_log_of_abs_lt_one hx_abs
  simp_rw [tropicalDiskTerm_height_one_eq s]
  exact hsum.tsum_eq

/-- Closed-form exponential evaluation
`Real.exp (∑' k, tropicalDiskTerm 1 s k) = (1 - Real.exp (-s))⁻¹` for height-one tropical disk
factors (`N = 2`, `s > 0`). -/
theorem exp_tsum_tropicalDiskTerm_height_one {s : ℝ} (hs : 0 < s) :
    Real.exp (∑' k : ℕ, tropicalDiskTerm 1 s k) = (1 - Real.exp (-s))⁻¹ := by
  rw [tsum_tropicalDiskTerm_height_one hs, Real.exp_neg]
  have hpos : 0 < 1 - Real.exp (-s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  rw [Real.exp_log hpos]

end SoundCombinatoricsAndSeries

end

end Papers.arxiv_2606_29190
