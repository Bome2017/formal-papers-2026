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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_05680.ActionDerivatives
public import Papers.arxiv_2602_05680.FloquetJordan
public import Papers.arxiv_2602_05680.NormalForm
public import Papers.arxiv_2602_05680.NormalFormJets
public import Papers.arxiv_2602_05680.NormalFormOrderFour
public import Papers.arxiv_2602_05680.NormalFormReduction
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.PrimaryODE

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic
import Papers.arxiv_2602_05680.CosineWiener
import Papers.arxiv_2602_05680.PeriodicL2Helpers
import Papers.arxiv_2602_05680.WitnessAction
import Papers.arxiv_2602_05680.WitnessDegeneracy
import Papers.arxiv_2602_05680.WitnessFamily
import Papers.arxiv_2602_05680.WitnessSpectral

/-!
# Genuine Nonlinear Joint-Hypothesis Witness for the Order `O(ε⁴)` Normal Form `(4.1)`

Instantiates every hypothesis of `order4_jet_solvable_iff_codim2NormalFormResidual` and
`order4_jet_solvable_iff_floquetTerminationCoeff` simultaneously on the genuine nonlinear
quintic-cubic family `V'(u) = u + (32/3) ε₁² u³ - (24/5) u⁵` constructed via the implicit
function theorem (`WitnessFamily`–`WitnessSpectral`), establishing `0 < A_{kkk}`, `0 < 𝒦`,
simple kernel `ker L(0) = ℝ ∙ û_z`, solvability for `q(X) = X` at `X = 0`, and non-solvability
for `q(X) = X` at `X = 1/2` and for `q(X) = X^3` at `X = 0`. All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

private noncomputable def evalCosPerpSP (b : CosWienerPerp) : SmoothPeriodic :=
  ⟨evalCosPerp b, mem_smoothPeriodic.mpr
    ⟨by
      rw [show evalCosPerp b = evalCos (perpToCosWiener b) from
        funext fun z ↦ (evalCos_perpToCosWiener b z).symm]
      exact contDiff_evalCos _,
    fun z ↦ by
      simp_rw [← evalCos_perpToCosWiener]
      exact evalCos_periodic _ z⟩⟩

private lemma evalCosPerpSP_apply (b : CosWienerPerp) (z : ℝ) :
    (evalCosPerpSP b).1 z = evalCosPerp b z := rfl

private lemma w0Perp_norm_le_one : ‖w0Perp‖ ≤ 1 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, Real.norm_eq_abs]
  let m3 : {n : ℕ // n ≠ 1} := ⟨3, by omega⟩
  let m5 : {n : ℕ // n ≠ 1} := ⟨5, by omega⟩
  let s : Finset {n : ℕ // n ≠ 1} := {m3, m5}
  have hts : ∑' m : {n : ℕ // n ≠ 1}, |w0Perp m| = ∑ m ∈ s, |w0Perp m| := by
    refine tsum_eq_sum fun m hm ↦ ?_
    have h3 : m.1 ≠ 3 := fun h ↦ hm (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
    have h5 : m.1 ≠ 5 := fun h ↦
      hm (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h))))
    simp [w0Perp_apply_other h3 h5]
  have hne : m3 ≠ m5 := by decide
  rw [hts, Finset.sum_pair hne]
  have h3v : |w0Perp m3| = 7 / 48 := by
    change |w0Perp ⟨3, by omega⟩| = 7 / 48
    rw [w0Perp_apply_three]; norm_num
  have h5v : |w0Perp m5| = 1 / 60 := by
    change |w0Perp ⟨5, by omega⟩| = 1 / 60
    rw [w0Perp_apply_five]; norm_num
  rw [h3v, h5v]
  norm_num

private lemma two_mul_abs_le_bilin {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    {t : ℝ} (ht : 0 < t) :
    |2 * periodicInnerProd a b| ≤
      t * periodicInnerProd a a + t⁻¹ * periodicInnerProd b b := by
  let A := periodicInnerProd a a
  let B := periodicInnerProd b b
  let C := periodicInnerProd a b
  have hA0 : 0 ≤ A := periodicInnerProd_self_nonneg a
  have hB0 : 0 ≤ B := periodicInnerProd_self_nonneg b
  have hcs : C ^ 2 ≤ A * B := periodicInnerProd_sq_le ha hb
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hsum_nn : 0 ≤ t * A + t⁻¹ * B :=
    add_nonneg (mul_nonneg ht.le hA0) (mul_nonneg (inv_nonneg.mpr ht.le) hB0)
  have hdiff_sq : 0 ≤ (t * A - t⁻¹ * B) ^ 2 := sq_nonneg _
  have hsq : (2 * C) ^ 2 ≤ (t * A + t⁻¹ * B) ^ 2 := by
    calc (2 * C) ^ 2 = 4 * C ^ 2 := by ring
      _ ≤ 4 * (A * B) := by gcongr
      _ = 4 * ((t * A) * (t⁻¹ * B)) := by
            rw [show (t * A) * (t⁻¹ * B) = (t * t⁻¹) * (A * B) by ring, htt, one_mul]
      _ ≤ 4 * ((t * A) * (t⁻¹ * B)) + (t * A - t⁻¹ * B) ^ 2 := by linarith
      _ = (t * A + t⁻¹ * B) ^ 2 := by ring
  rw [← sq_le_sq₀ (abs_nonneg _) hsum_nn, sq_abs]
  exact hsq

private lemma even_iteratedDeriv_odd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (heven : ∀ z, f (-z) = f z) {m : ℕ} (hm : Odd m) (z : ℝ) :
    iteratedDeriv m f (-z) = -iteratedDeriv m f z := by
  have hc := congrFun (iteratedDeriv_comp_const_mul (n := m)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (-1 : ℝ)) z
  have hfn : (fun x : ℝ ↦ f ((-1 : ℝ) * x)) = f := funext fun x ↦ by
    rw [show (-1 : ℝ) * x = -x by ring, heven x]
  rw [hfn, show (-1 : ℝ) * z = -z by ring, hm.neg_one_pow] at hc
  linarith

private lemma cos_iteratedDeriv_one_and_three :
    (∀ z, iteratedDeriv 1 Real.cos z = -Real.sin z) ∧
      (∀ z, iteratedDeriv 3 Real.cos z = Real.sin z) := by
  have h1 : ∀ z, iteratedDeriv 1 Real.cos z = -Real.sin z := fun z ↦ by
    rw [iteratedDeriv_one]; exact Real.deriv_cos
  have h2 : ∀ z, iteratedDeriv 2 Real.cos z = -Real.cos z := fun z ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 1 Real.cos = fun w ↦ -Real.sin w from funext h1]
    exact (Real.hasDerivAt_sin z).neg.deriv
  have h3 : ∀ z, iteratedDeriv 3 Real.cos z = Real.sin z := fun z ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 Real.cos = fun w ↦ -Real.cos w from funext h2]
    exact ((Real.hasDerivAt_cos z).neg.congr_deriv (by ring)).deriv
  exact ⟨h1, h3⟩

private lemma witness_uk_closed_form {ε₁ k₀ s₂ : ℝ} {I : Set ℝ} (hI : IsOpen I) (hk0 : k₀ ∈ I)
    {tInv : ℝ → ℝ} (htInv : ContDiffOn ℝ ∞ tInv I)
    (hw_diff : DifferentiableAt ℝ (fun k' ↦ witnessWPerp ε₁ (tInv k') s₂) k₀) (z : ℝ) :
    familyMixedDeriv
        (fun k y ↦ ε₁ * tInv k *
          (Real.cos y + ε₁ ^ 4 * evalCosPerp (witnessWPerp ε₁ (tInv k) s₂) y))
        1 0 k₀ z =
      (ε₁ * deriv tInv k₀) * Real.cos z +
        (ε₁ ^ 5 * deriv tInv k₀) * evalCosPerp (witnessWPerp ε₁ (tInv k₀) s₂) z +
        (ε₁ ^ 5 * tInv k₀) *
          evalCosPerp (deriv (fun k' ↦ witnessWPerp ε₁ (tInv k') s₂) k₀) z := by
  let t₀ := tInv k₀
  let t₀' := deriv tInv k₀
  let w₀' := deriv (fun k' ↦ witnessWPerp ε₁ (tInv k') s₂) k₀
  rw [familyMixedDeriv_one_zero, partialFst_def]
  have ht_diff : DifferentiableAt ℝ tInv k₀ :=
    ((htInv.contDiffAt (hI.mem_nhds hk0)).of_le
      (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have ht_deriv : HasDerivAt tInv t₀' k₀ := ht_diff.hasDerivAt
  let Lz : CosWienerPerp →L[ℝ] ℝ := (evalCosCLM z).comp perpToCosWiener
  have hLz : ∀ b : CosWienerPerp, Lz b = evalCosPerp b z := fun b ↦
    (evalCosCLM_apply z (perpToCosWiener b)).trans (evalCos_perpToCosWiener b z)
  have hw_eval : HasDerivAt (fun k' ↦ evalCosPerp (witnessWPerp ε₁ (tInv k') s₂) z)
      (evalCosPerp w₀' z) k₀ := by
    have hcomp : HasDerivAt (fun k' ↦ Lz (witnessWPerp ε₁ (tInv k') s₂)) (Lz w₀') k₀ :=
      Lz.hasFDerivAt.comp_hasDerivAt k₀ hw_diff.hasDerivAt
    simpa only [Function.comp_def, hLz] using hcomp
  have hmul := (ht_deriv.const_mul ε₁).mul ((hw_eval.const_mul (ε₁ ^ 4)).const_add (Real.cos z))
  have hfn : (fun k' ↦ ε₁ * tInv k' *
        (Real.cos z + ε₁ ^ 4 * evalCosPerp (witnessWPerp ε₁ (tInv k') s₂) z)) =
      (fun y ↦ ε₁ * tInv y) *
        (fun x ↦ Real.cos z + ε₁ ^ 4 * evalCosPerp (witnessWPerp ε₁ (tInv x) s₂) z) :=
    rfl
  change deriv (fun k' ↦ ε₁ * tInv k' *
    (Real.cos z + ε₁ ^ 4 * evalCosPerp (witnessWPerp ε₁ (tInv k') s₂) z)) k₀ = _
  rw [hfn, hmul.deriv]
  dsimp [t₀, t₀', w₀']
  ring

private lemma witness_rSP_bounds {ε₁ t₀ t₀' M_sol : ℝ} {w₀ w₀' : CosWienerPerp}
    (hε_pos : 0 < ε₁) (hε_lt : ε₁ ≤ 1 / (10 ^ 7 * M_sol)) (hM : 1 ≤ M_sol)
    (ht0 : |t₀| ≤ 2) (ht0' : |t₀'| ≤ 2 / ε₁ ^ 2) (hw₀ : ‖w₀‖ ≤ 2)
    (hw₀' : ‖w₀'‖ ≤ (2 * M_sol) / ε₁ ^ 2) {m : ℕ} (hm : m ≤ 3) (z : ℝ) :
    let rSP : SmoothPeriodic :=
      (ε₁ ^ 5 * t₀') • evalCosPerpSP w₀ + (ε₁ ^ 5 * t₀) • evalCosPerpSP w₀'
    |iteratedDeriv m rSP.1 z| ≤ ε₁ ^ 2 := by
  intro rSP
  have hcd0 : ContDiff ℝ ∞ (evalCosPerp w₀) := smoothPeriodic_contDiff (evalCosPerpSP w₀)
  have hcd1 : ContDiff ℝ ∞ (evalCosPerp w₀') := smoothPeriodic_contDiff (evalCosPerpSP w₀')
  have hrfn : rSP.1 = fun y ↦
      (ε₁ ^ 5 * t₀') * evalCosPerp w₀ y + (ε₁ ^ 5 * t₀) * evalCosPerp w₀' y := rfl
  rw [hrfn, iteratedDeriv_add_cmul hcd0 hcd1 z]
  have he2_pos : 0 < ε₁ ^ 2 := pow_pos hε_pos 2
  have ht1 : |ε₁ ^ 5 * t₀'| * |iteratedDeriv m (evalCosPerp w₀) z| ≤ 32 * ε₁ ^ 3 := by
    have hcoeff : |ε₁ ^ 5 * t₀'| ≤ 2 * ε₁ ^ 3 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le 5)]
      calc ε₁ ^ 5 * |t₀'| ≤ ε₁ ^ 5 * (2 / ε₁ ^ 2) := by gcongr
        _ = 2 * ε₁ ^ 3 := by field_simp [he2_pos.ne']
    calc |ε₁ ^ 5 * t₀'| * |iteratedDeriv m (evalCosPerp w₀) z|
        ≤ (2 * ε₁ ^ 3) * (8 * ‖w₀‖) := by gcongr; exact abs_iteratedDeriv_evalCosPerp_le w₀ hm z
      _ ≤ (2 * ε₁ ^ 3) * (8 * 2) := by gcongr
      _ = 32 * ε₁ ^ 3 := by ring
  have ht2 : |ε₁ ^ 5 * t₀| * |iteratedDeriv m (evalCosPerp w₀') z| ≤ 32 * M_sol * ε₁ ^ 3 := by
    have hcoeff : |ε₁ ^ 5 * t₀| ≤ 2 * ε₁ ^ 5 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le 5)]
      calc ε₁ ^ 5 * |t₀| ≤ ε₁ ^ 5 * 2 := by gcongr
        _ = 2 * ε₁ ^ 5 := by ring
    calc |ε₁ ^ 5 * t₀| * |iteratedDeriv m (evalCosPerp w₀') z|
        ≤ (2 * ε₁ ^ 5) * (8 * ‖w₀'‖) := by gcongr; exact abs_iteratedDeriv_evalCosPerp_le w₀' hm z
      _ ≤ (2 * ε₁ ^ 5) * (8 * ((2 * M_sol) / ε₁ ^ 2)) := by gcongr
      _ = 32 * M_sol * ε₁ ^ 3 := by field_simp [he2_pos.ne']; ring
  have hsum : 64 * M_sol * ε₁ ≤ 1 := by
    have hmul : ε₁ * (10 ^ 7 * M_sol) ≤ 1 := by
      calc ε₁ * (10 ^ 7 * M_sol) ≤ (1 / (10 ^ 7 * M_sol)) * (10 ^ 7 * M_sol) := by gcongr
        _ = 1 := by field_simp [(by positivity : 0 < 10 ^ 7 * M_sol).ne']
    linarith
  have hm1 : |ε₁ ^ 5 * t₀' * iteratedDeriv m (evalCosPerp w₀) z| =
      |ε₁ ^ 5 * t₀'| * |iteratedDeriv m (evalCosPerp w₀) z| := abs_mul _ _
  have hm2 : |ε₁ ^ 5 * t₀ * iteratedDeriv m (evalCosPerp w₀') z| =
      |ε₁ ^ 5 * t₀| * |iteratedDeriv m (evalCosPerp w₀') z| := abs_mul _ _
  calc |ε₁ ^ 5 * t₀' * iteratedDeriv m (evalCosPerp w₀) z +
          ε₁ ^ 5 * t₀ * iteratedDeriv m (evalCosPerp w₀') z|
      ≤ |ε₁ ^ 5 * t₀'| * |iteratedDeriv m (evalCosPerp w₀) z| +
          |ε₁ ^ 5 * t₀| * |iteratedDeriv m (evalCosPerp w₀') z| := by
            rw [← hm1, ← hm2]; exact abs_add_le _ _
    _ ≤ 32 * ε₁ ^ 3 + 32 * M_sol * ε₁ ^ 3 := add_le_add ht1 ht2
    _ ≤ 32 * M_sol * ε₁ ^ 3 + 32 * M_sol * ε₁ ^ 3 := by
          gcongr; exact le_mul_of_one_le_right (by norm_num) hM
    _ = (64 * M_sol * ε₁) * ε₁ ^ 2 := by ring
    _ ≤ 1 * ε₁ ^ 2 := by gcongr
    _ = ε₁ ^ 2 := one_mul _

private lemma witness_xi3Forcing_bound {ε₁ t₀ t₀' κ₀ s₂ k₀ σ M_sol : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hk0 : k₀ ∈ I)
    (hε_pos : 0 < ε₁) (hε_lt : ε₁ ≤ 1 / (10 ^ 7 * M_sol)) (hM : 1 ≤ M_sol)
    (ht0 : |t₀| ≤ 2) (ht0' : |t₀'| ≤ 2 / ε₁ ^ 2) (hk_eq : k₀ = 1 + ε₁ ^ 2 * κ₀)
    (hσ_eq : σ = 2 + ε₁ ^ 4 * s₂) (hkap : |κ₀| ≤ 1) (hs2 : |s₂| ≤ 10)
    (hk_hi : k₀ ^ 2 ≤ 2) (hσ_abs : |σ - 2| ≤ 10 * ε₁ ^ 4)
    {w₀ w₀' : CosWienerPerp} (hw₀ : ‖w₀‖ ≤ 2) (hw₀' : ‖w₀'‖ ≤ (2 * M_sol) / ε₁ ^ 2)
    {û : ℝ → ℝ → ℝ} (hu_cd : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hu₀_eq : ∀ z, û k₀ z = ε₁ * t₀ * (Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z))
    (huk_eq : ∀ z, familyMixedDeriv û 1 0 k₀ z =
      (ε₁ * t₀') * Real.cos z + (ε₁ ^ 5 * t₀') * evalCosPerp w₀ z +
        (ε₁ ^ 5 * t₀) * evalCosPerp w₀' z)
    (hu_even : ∀ k' ∈ I, ∀ z, û k' (-z) = û k' z) :
    (∀ z, |xi3Forcing σ k₀ û z| ≤ 300 * ε₁) ∧
    (∀ z, xi3Forcing σ k₀ û (-z) = -xi3Forcing σ k₀ û z) ∧
    periodicInnerProd Real.cos (xi3Forcing σ k₀ û) = 0 := by
  have hε1 : ε₁ ≤ 1 := hε_lt.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have he2_le1 : ε₁ ^ 2 ≤ 1 := by nlinarith
  have he4_le1 : ε₁ ^ 4 ≤ 1 := by nlinarith
  have hε10 : ε₁ ≤ 1 / 10 := hε_lt.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have he4_10 : ε₁ ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε10 4
  have hk_abs : |k₀| ≤ 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; linarith
  have hσ_abs3 : |σ| ≤ 3 := by
    have : |σ - 2| ≤ 1 := hσ_abs.trans (by linarith)
    rw [abs_le] at this ⊢; constructor <;> linarith
  let rSP : SmoothPeriodic :=
    (ε₁ ^ 5 * t₀') • evalCosPerpSP w₀ + (ε₁ ^ 5 * t₀) • evalCosPerpSP w₀'
  let ukSP : SmoothPeriodic := (ε₁ * t₀') • cosSP + rSP
  let u0SP : SmoothPeriodic := (ε₁ * t₀) • cosSP + (ε₁ ^ 5 * t₀) • evalCosPerpSP w₀
  have hcos_fn : cosSP.1 = Real.cos := funext cosSP_apply
  have huk_fn : familyMixedDeriv û 1 0 k₀ = ukSP.1 := funext fun z ↦ by
    rw [huk_eq z]
    change _ = (ε₁ * t₀') * cosSP.1 z +
      ((ε₁ ^ 5 * t₀') * evalCosPerp w₀ z + (ε₁ ^ 5 * t₀) * evalCosPerp w₀' z)
    rw [hcos_fn]; ring
  have hu0_fn : û k₀ = u0SP.1 := funext fun z ↦ by
    rw [hu₀_eq z]
    change _ = (ε₁ * t₀) * cosSP.1 z + (ε₁ ^ 5 * t₀) * evalCosPerp w₀ z
    rw [hcos_fn]; ring
  obtain ⟨hc1, hc3⟩ := cos_iteratedDeriv_one_and_three
  have hcd_r := smoothPeriodic_contDiff rSP
  have hcd_w0 := smoothPeriodic_contDiff (evalCosPerpSP w₀)
  have hm_uk : ∀ m : ℕ, ∀ z, familyMixedDeriv û 1 m k₀ z =
      (ε₁ * t₀') * iteratedDeriv m Real.cos z + iteratedDeriv m rSP.1 z := fun m z ↦ by
    have hlhs : familyMixedDeriv û 1 m k₀ z = iteratedDeriv m ukSP.1 z := by
      have h0m : familyMixedDeriv û 1 m k₀ z = familyMixedDeriv û 1 (0 + m) k₀ z := by
        rw [Nat.zero_add]
      rw [h0m, ← familyMixedDeriv_iteratedDeriv_snd_red, huk_fn]
    have hfn : ukSP.1 = fun y ↦ (ε₁ * t₀') * Real.cos y + 1 * rSP.1 y := funext fun y ↦ by
      change (ε₁ * t₀') * cosSP.1 y + rSP.1 y = _; rw [hcos_fn]; ring
    rw [hlhs, hfn, iteratedDeriv_add_cmul Real.contDiff_cos hcd_r z]
    ring
  have hm_u0 : ∀ m : ℕ, ∀ z, familyMixedDeriv û 0 m k₀ z =
      (ε₁ * t₀) * iteratedDeriv m Real.cos z + (ε₁ ^ 5 * t₀) * iteratedDeriv m (evalCosPerp w₀) z :=
    fun m z ↦ by
      rw [familyMixedDeriv_zero_fst, hu0_fn]
      have hfn : u0SP.1 = fun y ↦ (ε₁ * t₀) * Real.cos y + (ε₁ ^ 5 * t₀) * evalCosPerp w₀ y :=
        funext fun y ↦ by change (ε₁ * t₀) * cosSP.1 y + _ = _; rw [hcos_fn]; rfl
      rw [hfn]
      exact iteratedDeriv_add_cmul Real.contDiff_cos hcd_w0 z
  have hbd : ∀ z, |xi3Forcing σ k₀ û z| ≤ 300 * ε₁ := fun z ↦ by
    rw [xi3Forcing_apply, hm_uk 3 z, hm_uk 1 z, hm_u0 3 z, hm_u0 1 z, hc3 z, hc1 z]
    have hsplit : -(4 * k₀ ^ 3 * (ε₁ * t₀' * Real.sin z + iteratedDeriv 3 rSP.1 z) +
          6 * k₀ ^ 2 * (ε₁ * t₀ * Real.sin z + ε₁ ^ 5 * t₀ * iteratedDeriv 3 (evalCosPerp w₀) z) +
          2 * σ * k₀ * (ε₁ * t₀' * -Real.sin z + iteratedDeriv 1 rSP.1 z) +
          σ * (ε₁ * t₀ * -Real.sin z + ε₁ ^ 5 * t₀ * iteratedDeriv 1 (evalCosPerp w₀) z)) =
        -((ε₁ * t₀') * (4 * k₀ ^ 3 - 2 * σ * k₀) * Real.sin z +
          (4 * k₀ ^ 3 * iteratedDeriv 3 rSP.1 z + 2 * σ * k₀ * iteratedDeriv 1 rSP.1 z) +
          (6 * k₀ ^ 2 * (ε₁ * t₀ * Real.sin z + ε₁ ^ 5 * t₀ * iteratedDeriv 3 (evalCosPerp w₀) z) +
            σ * (ε₁ * t₀ * -Real.sin z + ε₁ ^ 5 * t₀ * iteratedDeriv 1 (evalCosPerp w₀) z))) := by
      ring
    rw [hsplit, abs_neg]
    have hlead_alg : 4 * k₀ ^ 3 - 2 * σ * k₀ =
        2 * k₀ * (4 * ε₁ ^ 2 * κ₀ + 2 * ε₁ ^ 4 * κ₀ ^ 2 - ε₁ ^ 4 * s₂) := by
      rw [hk_eq, hσ_eq]; ring
    have hlead_bd : |4 * k₀ ^ 3 - 2 * σ * k₀| ≤ 64 * ε₁ ^ 2 := by
      rw [hlead_alg, abs_mul]
      have hfac1 : |2 * k₀| ≤ 4 := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
      have hk2 : κ₀ ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg κ₀]
      have h42 : ε₁ ^ 4 ≤ ε₁ ^ 2 := by
        calc ε₁ ^ 4 = ε₁ ^ 2 * ε₁ ^ 2 := by ring
          _ ≤ ε₁ ^ 2 * 1 := by gcongr
          _ = ε₁ ^ 2 := mul_one _
      have hfac2 : |4 * ε₁ ^ 2 * κ₀ + 2 * ε₁ ^ 4 * κ₀ ^ 2 - ε₁ ^ 4 * s₂| ≤ 16 * ε₁ ^ 2 := by
        calc |4 * ε₁ ^ 2 * κ₀ + 2 * ε₁ ^ 4 * κ₀ ^ 2 - ε₁ ^ 4 * s₂|
            ≤ |4 * ε₁ ^ 2 * κ₀| + |2 * ε₁ ^ 4 * κ₀ ^ 2| + |ε₁ ^ 4 * s₂| := by
              have h1 := abs_sub (4 * ε₁ ^ 2 * κ₀ + 2 * ε₁ ^ 4 * κ₀ ^ 2) (ε₁ ^ 4 * s₂)
              have h2 := abs_add_le (4 * ε₁ ^ 2 * κ₀) (2 * ε₁ ^ 4 * κ₀ ^ 2)
              linarith
          _ = 4 * ε₁ ^ 2 * |κ₀| + 2 * ε₁ ^ 4 * (κ₀ ^ 2) + ε₁ ^ 4 * |s₂| := by
              rw [abs_mul (4 * ε₁ ^ 2) κ₀, abs_mul (2 * ε₁ ^ 4) (κ₀ ^ 2),
                abs_mul (ε₁ ^ 4) s₂,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ε₁ ^ 2),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ε₁ ^ 4),
                abs_of_nonneg (sq_nonneg κ₀),
                abs_of_nonneg (pow_nonneg hε_pos.le 4)]
          _ ≤ 4 * ε₁ ^ 2 * 1 + 2 * ε₁ ^ 2 * 1 + ε₁ ^ 2 * 10 := by gcongr
          _ = 16 * ε₁ ^ 2 := by ring
      calc |2 * k₀| * |4 * ε₁ ^ 2 * κ₀ + 2 * ε₁ ^ 4 * κ₀ ^ 2 - ε₁ ^ 4 * s₂|
          ≤ 4 * (16 * ε₁ ^ 2) := mul_le_mul hfac1 hfac2 (abs_nonneg _) (by norm_num)
        _ = 64 * ε₁ ^ 2 := by ring
    have ht0'_e : |ε₁ * t₀'| ≤ 2 / ε₁ := by
      rw [abs_mul, abs_of_pos hε_pos]
      calc ε₁ * |t₀'| ≤ ε₁ * (2 / ε₁ ^ 2) := by gcongr
        _ = 2 / ε₁ := by field_simp [hε_pos.ne']
    have hterm1 : |(ε₁ * t₀') * (4 * k₀ ^ 3 - 2 * σ * k₀) * Real.sin z| ≤ 128 * ε₁ := by
      rw [abs_mul, abs_mul]
      calc |ε₁ * t₀'| * |4 * k₀ ^ 3 - 2 * σ * k₀| * |Real.sin z|
          ≤ (2 / ε₁) * (64 * ε₁ ^ 2) * 1 := by
            gcongr; exact Real.abs_sin_le_one _
        _ = 128 * ε₁ := by field_simp [hε_pos.ne']; ring
    have hr3 := witness_rSP_bounds hε_pos hε_lt hM ht0 ht0' hw₀ hw₀' (by omega : 3 ≤ 3) z
    have hr1 := witness_rSP_bounds hε_pos hε_lt hM ht0 ht0' hw₀ hw₀' (by omega : 1 ≤ 3) z
    have hterm2 : |4 * k₀ ^ 3 * iteratedDeriv 3 rSP.1 z +
        2 * σ * k₀ * iteratedDeriv 1 rSP.1 z| ≤ 44 * ε₁ := by
      have hk3 : |4 * k₀ ^ 3| ≤ 32 := by
        rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        have : |k₀| ^ 3 ≤ 8 := by
          calc |k₀| ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hk_abs 3
            _ = 8 := by norm_num
        linarith
      have hsk : |2 * σ * k₀| ≤ 12 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc 2 * |σ| * |k₀| ≤ 2 * 3 * 2 := by gcongr
          _ = 12 := by norm_num
      have hm_a : |4 * k₀ ^ 3 * iteratedDeriv 3 rSP.1 z| =
          |4 * k₀ ^ 3| * |iteratedDeriv 3 rSP.1 z| := abs_mul _ _
      have hm_b : |2 * σ * k₀ * iteratedDeriv 1 rSP.1 z| =
          |2 * σ * k₀| * |iteratedDeriv 1 rSP.1 z| := abs_mul _ _
      calc |4 * k₀ ^ 3 * iteratedDeriv 3 rSP.1 z + 2 * σ * k₀ * iteratedDeriv 1 rSP.1 z|
          ≤ |4 * k₀ ^ 3| * |iteratedDeriv 3 rSP.1 z| +
            |2 * σ * k₀| * |iteratedDeriv 1 rSP.1 z| := by
            rw [← hm_a, ← hm_b]; exact abs_add_le _ _
        _ ≤ 32 * ε₁ ^ 2 + 12 * ε₁ ^ 2 := by gcongr
        _ = 44 * ε₁ ^ 2 := by ring
        _ ≤ 44 * ε₁ := by
            have : ε₁ ^ 2 ≤ ε₁ := by nlinarith
            gcongr
    have hu0_m_bd : ∀ m ≤ 3, |ε₁ * t₀ * iteratedDeriv m Real.cos z +
        ε₁ ^ 5 * t₀ * iteratedDeriv m (evalCosPerp w₀) z| ≤ 3 * ε₁ := fun m hm ↦ by
      have h1 : |ε₁ * t₀ * iteratedDeriv m Real.cos z| ≤ 2 * ε₁ := by
        rw [abs_mul, abs_mul, abs_of_pos hε_pos]
        calc ε₁ * |t₀| * |iteratedDeriv m Real.cos z|
            ≤ ε₁ * 2 * 1 := by gcongr; exact Real.abs_iteratedDeriv_cos_le_one m _
          _ = 2 * ε₁ := by ring
      have h2 : |ε₁ ^ 5 * t₀ * iteratedDeriv m (evalCosPerp w₀) z| ≤ 1 * ε₁ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le 5)]
        calc ε₁ ^ 5 * |t₀| * |iteratedDeriv m (evalCosPerp w₀) z|
            ≤ ε₁ ^ 5 * 2 * (8 * ‖w₀‖) := by gcongr; exact abs_iteratedDeriv_evalCosPerp_le w₀ hm z
          _ ≤ ε₁ ^ 5 * 2 * (8 * 2) := by gcongr
          _ = 32 * ε₁ ^ 4 * ε₁ := by ring
          _ ≤ 1 * ε₁ := by
              have h32 : 32 * ε₁ ^ 4 ≤ 1 := by
                have he10 : ε₁ ≤ 1 / 10 := hε_lt.trans (by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
                have : ε₁ ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le he10 4
                linarith
              gcongr
      calc |ε₁ * t₀ * iteratedDeriv m Real.cos z +
              ε₁ ^ 5 * t₀ * iteratedDeriv m (evalCosPerp w₀) z|
          ≤ |ε₁ * t₀ * iteratedDeriv m Real.cos z| +
              |ε₁ ^ 5 * t₀ * iteratedDeriv m (evalCosPerp w₀) z| := abs_add_le _ _
        _ ≤ 2 * ε₁ + 1 * ε₁ := add_le_add h1 h2
        _ = 3 * ε₁ := by ring
    have hu0_3 := hu0_m_bd 3 (by omega)
    have hu0_1 := hu0_m_bd 1 (by omega)
    have h6k : |6 * k₀ ^ 2| ≤ 12 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg (sq_nonneg k₀)]
      linarith
    have hterm3 : |6 * k₀ ^ 2 * (ε₁ * t₀ * Real.sin z +
          ε₁ ^ 5 * t₀ * iteratedDeriv 3 (evalCosPerp w₀) z) +
        σ * (ε₁ * t₀ * -Real.sin z + ε₁ ^ 5 * t₀ * iteratedDeriv 1 (evalCosPerp w₀) z)| ≤
        45 * ε₁ := by
      rw [← hc1 z, ← hc3 z]
      calc |6 * k₀ ^ 2 * (ε₁ * t₀ * iteratedDeriv 3 Real.cos z +
              ε₁ ^ 5 * t₀ * iteratedDeriv 3 (evalCosPerp w₀) z) +
            σ * (ε₁ * t₀ * iteratedDeriv 1 Real.cos z +
              ε₁ ^ 5 * t₀ * iteratedDeriv 1 (evalCosPerp w₀) z)|
          ≤ |6 * k₀ ^ 2| * |ε₁ * t₀ * iteratedDeriv 3 Real.cos z +
              ε₁ ^ 5 * t₀ * iteratedDeriv 3 (evalCosPerp w₀) z| +
            |σ| * |ε₁ * t₀ * iteratedDeriv 1 Real.cos z +
              ε₁ ^ 5 * t₀ * iteratedDeriv 1 (evalCosPerp w₀) z| := by
            have hm_a : |6 * k₀ ^ 2 * (ε₁ * t₀ * iteratedDeriv 3 Real.cos z +
                ε₁ ^ 5 * t₀ * iteratedDeriv 3 (evalCosPerp w₀) z)| =
              |6 * k₀ ^ 2| * |ε₁ * t₀ * iteratedDeriv 3 Real.cos z +
                ε₁ ^ 5 * t₀ * iteratedDeriv 3 (evalCosPerp w₀) z| := abs_mul _ _
            have hm_b : |σ * (ε₁ * t₀ * iteratedDeriv 1 Real.cos z +
                ε₁ ^ 5 * t₀ * iteratedDeriv 1 (evalCosPerp w₀) z)| =
              |σ| * |ε₁ * t₀ * iteratedDeriv 1 Real.cos z +
                ε₁ ^ 5 * t₀ * iteratedDeriv 1 (evalCosPerp w₀) z| := abs_mul _ _
            rw [← hm_a, ← hm_b]; exact abs_add_le _ _
        _ ≤ 12 * (3 * ε₁) + 3 * (3 * ε₁) := by gcongr
        _ = 45 * ε₁ := by ring
    calc |((ε₁ * t₀') * (4 * k₀ ^ 3 - 2 * σ * k₀) * Real.sin z +
            (4 * k₀ ^ 3 * iteratedDeriv 3 rSP.1 z + 2 * σ * k₀ * iteratedDeriv 1 rSP.1 z)) +
          (6 * k₀ ^ 2 * (ε₁ * t₀ * Real.sin z + ε₁ ^ 5 * t₀ * iteratedDeriv 3 (evalCosPerp w₀) z) +
            σ * (ε₁ * t₀ * -Real.sin z + ε₁ ^ 5 * t₀ * iteratedDeriv 1 (evalCosPerp w₀) z))|
        ≤ |(ε₁ * t₀') * (4 * k₀ ^ 3 - 2 * σ * k₀) * Real.sin z +
            (4 * k₀ ^ 3 * iteratedDeriv 3 rSP.1 z + 2 * σ * k₀ * iteratedDeriv 1 rSP.1 z)| +
          |6 * k₀ ^ 2 * (ε₁ * t₀ * Real.sin z + ε₁ ^ 5 * t₀ * iteratedDeriv 3 (evalCosPerp w₀) z) +
            σ * (ε₁ * t₀ * -Real.sin z + ε₁ ^ 5 * t₀ * iteratedDeriv 1 (evalCosPerp w₀) z)| :=
            abs_add_le _ _
      _ ≤ (|(ε₁ * t₀') * (4 * k₀ ^ 3 - 2 * σ * k₀) * Real.sin z| +
            |4 * k₀ ^ 3 * iteratedDeriv 3 rSP.1 z + 2 * σ * k₀ * iteratedDeriv 1 rSP.1 z|) +
          45 * ε₁ := add_le_add (abs_add_le _ _) hterm3
      _ ≤ (128 * ε₁ + 44 * ε₁) + 45 * ε₁ := by gcongr
      _ ≤ 300 * ε₁ := by linarith
  have hodd : ∀ z, xi3Forcing σ k₀ û (-z) = -xi3Forcing σ k₀ û z := fun z ↦ by
    have huk_even : ∀ y, ukSP.1 (-y) = ukSP.1 y := fun y ↦ by
      have h1 : familyMixedDeriv û 1 0 k₀ (-y) = familyMixedDeriv û 1 0 k₀ y := by
        rw [familyMixedDeriv_one_zero, partialFst_def, familyMixedDeriv_one_zero, partialFst_def]
        have hev : (fun k' ↦ Function.uncurry û (k', -y)) =ᶠ[𝓝 k₀]
            (fun k' ↦ Function.uncurry û (k', y)) := by
          filter_upwards [hI.mem_nhds hk0] with k' hk'
          exact hu_even k' hk' y
        exact hev.deriv_eq
      rwa [← huk_fn]
    have hu0_ev : ∀ y, u0SP.1 (-y) = u0SP.1 y := fun y ↦ by
      rw [← hu0_fn]; exact hu_even k₀ hk0 y
    have hcd_uk := smoothPeriodic_contDiff ukSP
    have hcd_u0 := smoothPeriodic_contDiff u0SP
    have h13 : familyMixedDeriv û 1 3 k₀ (-z) = -familyMixedDeriv û 1 3 k₀ z := by
      have hfn : ∀ w, familyMixedDeriv û 1 3 k₀ w = iteratedDeriv 3 ukSP.1 w := fun w ↦ by
        rw [← huk_fn]
        exact (familyMixedDeriv_iteratedDeriv_snd_red (n := 1) (m := 0) (r := 3) û k₀ w).symm
      rw [hfn (-z), hfn z]
      exact even_iteratedDeriv_odd hcd_uk huk_even (by decide : Odd 3) z
    have h11 : familyMixedDeriv û 1 1 k₀ (-z) = -familyMixedDeriv û 1 1 k₀ z := by
      have hfn : ∀ w, familyMixedDeriv û 1 1 k₀ w = iteratedDeriv 1 ukSP.1 w := fun w ↦ by
        rw [← huk_fn]
        exact (familyMixedDeriv_iteratedDeriv_snd_red (n := 1) (m := 0) (r := 1) û k₀ w).symm
      rw [hfn (-z), hfn z]
      exact even_iteratedDeriv_odd hcd_uk huk_even (by decide : Odd 1) z
    have h03 : familyMixedDeriv û 0 3 k₀ (-z) = -familyMixedDeriv û 0 3 k₀ z := by
      simp only [familyMixedDeriv_zero_fst, hu0_fn]
      exact even_iteratedDeriv_odd hcd_u0 hu0_ev (by decide : Odd 3) z
    have h01 : familyMixedDeriv û 0 1 k₀ (-z) = -familyMixedDeriv û 0 1 k₀ z := by
      simp only [familyMixedDeriv_zero_fst, hu0_fn]
      exact even_iteratedDeriv_odd hcd_u0 hu0_ev (by decide : Odd 1) z
    rw [xi3Forcing_apply, h13, h11, h03, h01, xi3Forcing_apply]
    ring
  have hcos_zero : periodicInnerProd Real.cos (xi3Forcing σ k₀ û) = 0 := by
    have hcd_m := fun n m ↦ contDiff_familyMixedDeriv_infty_red hI hk0 hu_cd n m
    have hcont_rhs : Continuous (xi3Forcing σ k₀ û) := by
      rw [xi3Forcing_def]
      exact (((((continuous_const.mul (hcd_m 1 3).continuous).add
        (continuous_const.mul (hcd_m 0 3).continuous)).add
        (continuous_const.mul (hcd_m 1 1).continuous)).add
        (continuous_const.mul (hcd_m 0 1).continuous)).neg)
    have hper_rhs : Function.Periodic (xi3Forcing σ k₀ û) (2 * Real.pi) := fun z ↦ by
      rw [xi3Forcing_apply, familyMixedDeriv_periodic hI hper 1 3 hk0 z,
        familyMixedDeriv_periodic hI hper 0 3 hk0 z,
        familyMixedDeriv_periodic hI hper 1 1 hk0 z,
        familyMixedDeriv_periodic hI hper 0 1 hk0 z, xi3Forcing_apply]
    have hc_prod : Continuous fun z ↦ Real.cos z * xi3Forcing σ k₀ û z :=
      Real.continuous_cos.mul hcont_rhs
    have hp_prod : Function.Periodic (fun z ↦ Real.cos z * xi3Forcing σ k₀ û z) (2 * Real.pi) :=
      fun z ↦ by simp only [Real.cos_periodic z, hper_rhs z]
    have ho_prod : ∀ z, Real.cos (-z) * xi3Forcing σ k₀ û (-z) =
        -(Real.cos z * xi3Forcing σ k₀ û z) := fun z ↦ by
      rw [Real.cos_neg, hodd z]; ring
    rw [periodicInnerProd_apply,
      intervalIntegral_eq_zero_of_periodic_odd hc_prod hp_prod ho_prod, mul_zero]
  exact ⟨hbd, hodd, hcos_zero⟩

private lemma witness_xi3_norm_bound {ε₁ σ k₀ M_sol : ℝ} {Vpp ξ₃ rhsSP : SmoothPeriodic}
    (hε_pos : 0 < ε₁) (hε_lt : ε₁ ≤ 1 / (10 ^ 7 * M_sol)) (hM : 1 ≤ M_sol)
    (hk2_ge1 : 1 ≤ k₀ ^ 2) (hσ_14 : |σ - 2| ≤ 1 / 4)
    (hV_bd : ∀ z, |Vpp.1 z - 1| ≤ 3000 * ε₁ ^ 4)
    (hLcos_lo : ε₁ ^ 4 ≤ periodicBilinForm cosSP (floquetPencilCoeff σ k₀ Vpp 0 cosSP))
    (hLcos_hi : periodicBilinForm cosSP (floquetPencilCoeff σ k₀ Vpp 0 cosSP) ≤ 10 * ε₁ ^ 4)
    (hsin_ξ₃ : periodicInnerProd Real.sin ξ₃.1 = 0)
    (hrhs_bd : ∀ z, |rhsSP.1 z| ≤ 300 * ε₁)
    (hrhs_cos : periodicInnerProd Real.cos rhsSP.1 = 0)
    (hLξ₃ : floquetPencilCoeff σ k₀ Vpp 0 ξ₃ = rhsSP) :
    |periodicBilinForm ξ₃ rhsSP| ≤ 1 := by
  let L := floquetPencilCoeff σ k₀ Vpp 0
  let β : ℝ := 2 * periodicInnerProd Real.cos ξ₃.1
  let ξ₃p : SmoothPeriodic := ξ₃ - β • cosSP
  have hcos_fn : cosSP.1 = Real.cos := funext cosSP_apply
  have hsin_fn : sinSP.1 = Real.sin := funext sinSP_apply
  have hε_1e7 : ε₁ ≤ 1 / 10 ^ 7 := hε_lt.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  have hξ₃p_sin : periodicInnerProd Real.sin ξ₃p.1 = 0 := by
    rw [← hsin_fn, ← periodicBilinForm_apply sinSP ξ₃p]
    dsimp [ξ₃p]
    rw [map_sub, map_smul, smul_eq_mul, periodicBilinForm_apply, periodicBilinForm_apply,
      hsin_fn, hcos_fn, hsin_ξ₃,
      show periodicInnerProd Real.sin Real.cos = 0 from
        (periodicInnerProd_comm _ _).trans periodicInnerProd_cos_sin,
      mul_zero, sub_zero]
  have hξ₃p_cos : periodicInnerProd Real.cos ξ₃p.1 = 0 := by
    rw [← hcos_fn, ← periodicBilinForm_apply cosSP ξ₃p]
    dsimp [ξ₃p]
    rw [map_sub, map_smul, smul_eq_mul, periodicBilinForm_apply, periodicBilinForm_apply,
      hcos_fn, periodicInnerProd_cos_cos]
    dsimp [β]; ring
  have hV_14 : ∀ z, |Vpp.1 z - 1| ≤ 1 / 4 := fun z ↦ by
    have h1 := hV_bd z
    have he4 : ε₁ ^ 4 ≤ (1 / 10 ^ 7 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε_1e7 4
    linarith
  have hcoer := coercive_floquetPencil hk2_ge1 hσ_14 hV_14 hξ₃p_cos hξ₃p_sin
  have hL_ξ₃p : L ξ₃p = rhsSP - β • L cosSP := by
    dsimp [ξ₃p]; rw [map_sub, map_smul, hLξ₃]
  have hsymm_pair : periodicBilinForm ξ₃p (L cosSP) =
      -(β * periodicBilinForm cosSP (L cosSP)) := by
    have hsymm := (floquetPencilCoeff_zero_symm σ k₀ Vpp ξ₃p cosSP).symm
    rw [hsymm, hL_ξ₃p, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      periodicBilinForm_apply, hcos_fn, periodicInnerProd_comm rhsSP.1 Real.cos, hrhs_cos,
      periodicBilinForm_isSymm.eq]
    ring
  have hproj : periodicBilinForm ξ₃p (L cosSP) =
      periodicInnerProd (fun z ↦ (Vpp.1 z - 1) * ξ₃p.1 z) Real.cos := by
    have hc2 : iteratedDeriv 2 Real.cos = fun z ↦ -Real.cos z := funext fun z ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv Real.cos = fun w ↦ -Real.sin w from funext fun _ ↦ Real.deriv_cos]
      exact (Real.hasDerivAt_sin z).neg.deriv
    have hc4 : iteratedDeriv 4 Real.cos = Real.cos := funext fun z ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hc2,
        show deriv (fun w ↦ -Real.cos w) = Real.sin from funext fun w ↦ by simp]
      exact congrFun Real.deriv_sin z
    have hLcos_fn : (L cosSP).1 =
        fun z ↦ (k₀ ^ 4 - σ * k₀ ^ 2 + 1) * Real.cos z + (Vpp.1 z - 1) * Real.cos z :=
      funext fun z ↦ by
        rw [floquetPencilCoeff_zero_apply, hcos_fn, hc4, hc2]; ring
    have hiv1 : IntervalIntegrable
        (fun z ↦ ξ₃p.1 z * ((k₀ ^ 4 - σ * k₀ ^ 2 + 1) * Real.cos z)) volume 0 (2 * Real.pi) :=
      ((smoothPeriodic_contDiff_nat ξ₃p 0).continuous.mul
        (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
    have hiv2 : IntervalIntegrable
        (fun z ↦ ξ₃p.1 z * ((Vpp.1 z - 1) * Real.cos z)) volume 0 (2 * Real.pi) :=
      ((smoothPeriodic_contDiff_nat ξ₃p 0).continuous.mul
        (((smoothPeriodic_contDiff_nat Vpp 0).continuous.sub continuous_const).mul
          Real.continuous_cos)).intervalIntegrable _ _
    rw [periodicBilinForm_apply]
    change periodicInnerProd ξ₃p.1 (L cosSP).1 = _
    rw [hLcos_fn, periodicInnerProd_add_right hiv1 hiv2, periodicInnerProd_smul_right,
      periodicInnerProd_comm ξ₃p.1 Real.cos, hξ₃p_cos, mul_zero, zero_add]
    simp only [periodicInnerProd_apply]
    congr 1
    refine intervalIntegral.integral_congr fun z _ ↦ by ring
  have hVcont : Continuous fun z ↦ Vpp.1 z - 1 :=
    (smoothPeriodic_contDiff_nat Vpp 0).continuous.sub continuous_const
  have hcs := periodicInnerProd_mul_sq_le hVcont (smoothPeriodic_contDiff_nat ξ₃p 0).continuous
    Real.continuous_cos (by positivity : (0 : ℝ) ≤ 3000 * ε₁ ^ 4) hV_bd
  rw [← hproj, hsymm_pair, periodicInnerProd_cos_cos] at hcs
  have he4_pos : 0 < ε₁ ^ 4 := pow_pos hε_pos 4
  have he8_pos : 0 < ε₁ ^ 8 := pow_pos hε_pos 8
  have hbeta_bd : β ^ 2 ≤ 4500000 * periodicInnerProd ξ₃p.1 ξ₃p.1 := by
    have hlo : ε₁ ^ 8 * β ^ 2 ≤ (-(β * periodicBilinForm cosSP (L cosSP))) ^ 2 := by
      have heq : (-(β * periodicBilinForm cosSP (L cosSP))) ^ 2 =
          β ^ 2 * periodicBilinForm cosSP (L cosSP) ^ 2 := by ring
      have heq2 : ε₁ ^ 8 * β ^ 2 = β ^ 2 * ε₁ ^ 8 := by ring
      rw [heq, heq2]
      exact mul_le_mul_of_nonneg_left
        (by calc ε₁ ^ 8 = (ε₁ ^ 4) ^ 2 := by ring
            _ ≤ periodicBilinForm cosSP (L cosSP) ^ 2 := pow_le_pow_left₀ he4_pos.le hLcos_lo 2)
        (sq_nonneg β)
    have hhi : ε₁ ^ 8 * β ^ 2 ≤ ε₁ ^ 8 * (4500000 * periodicInnerProd ξ₃p.1 ξ₃p.1) := by
      have heq : (3000 * ε₁ ^ 4) ^ 2 * periodicInnerProd ξ₃p.1 ξ₃p.1 * (1 / 2 : ℝ) =
          ε₁ ^ 8 * (4500000 * periodicInnerProd ξ₃p.1 ξ₃p.1) := by ring
      linarith only [hlo, hcs, heq]
    exact le_of_mul_le_mul_left hhi he8_pos
  have he14 : 45000000 * ε₁ ^ 4 ≤ (1 / 4 : ℝ) := by
    have he4 : ε₁ ^ 4 ≤ (1 / 10 ^ 7 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε_1e7 4
    calc 45000000 * ε₁ ^ 4 ≤ 45000000 * (1 / 10 ^ 7 : ℝ) ^ 4 := by gcongr
      _ ≤ 1 / 4 := by norm_num
  have habs_term : β ^ 2 * periodicBilinForm cosSP (L cosSP) ≤
      (1 / 4 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1 := by
    calc β ^ 2 * periodicBilinForm cosSP (L cosSP)
        ≤ (4500000 * periodicInnerProd ξ₃p.1 ξ₃p.1) * (10 * ε₁ ^ 4) :=
          mul_le_mul hbeta_bd hLcos_hi (he4_pos.le.trans hLcos_lo)
            (mul_nonneg (by norm_num) (periodicInnerProd_self_nonneg _))
      _ = (45000000 * ε₁ ^ 4) * periodicInnerProd ξ₃p.1 ξ₃p.1 := by ring
      _ ≤ (1 / 4 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1 :=
          mul_le_mul_of_nonneg_right he14 (periodicInnerProd_self_nonneg _)
  have hbilin_xp : periodicBilinForm ξ₃p (L ξ₃p) =
      periodicInnerProd ξ₃p.1 rhsSP.1 + β ^ 2 * periodicBilinForm cosSP (L cosSP) := by
    rw [hL_ξ₃p, map_sub, map_smul, smul_eq_mul, hsymm_pair, periodicBilinForm_apply]
    ring
  have hxp_lin : (1 / 4 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1 ≤ periodicInnerProd ξ₃p.1 rhsSP.1 := by
    linarith only [hcoer, hbilin_xp, habs_term]
  have hrhs_l2 : periodicInnerProd rhsSP.1 rhsSP.1 ≤ (300 * ε₁) ^ 2 :=
    periodicInnerProd_self_le_sq (smoothPeriodic_contDiff_nat rhsSP 0).continuous
      (by positivity) hrhs_bd
  have hxp_l2 : periodicInnerProd ξ₃p.1 ξ₃p.1 ≤ 16 * (300 * ε₁) ^ 2 := by
    have hcs_r := periodicInnerProd_sq_le (smoothPeriodic_contDiff_nat ξ₃p 0).continuous
      (smoothPeriodic_contDiff_nat rhsSP 0).continuous
    have hxp_nn := periodicInnerProd_self_nonneg ξ₃p.1
    rcases eq_or_lt_of_le hxp_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hsq_le : (1 / 16 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1 ^ 2 ≤
          periodicInnerProd ξ₃p.1 ξ₃p.1 * periodicInnerProd rhsSP.1 rhsSP.1 := by
        calc (1 / 16 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1 ^ 2
            = ((1 / 4 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1) ^ 2 := by ring
          _ ≤ periodicInnerProd ξ₃p.1 rhsSP.1 ^ 2 :=
              pow_le_pow_left₀ (by positivity) hxp_lin 2
          _ ≤ periodicInnerProd ξ₃p.1 ξ₃p.1 * periodicInnerProd rhsSP.1 rhsSP.1 := hcs_r
      have hdiv : (1 / 16 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1 ≤
          periodicInnerProd rhsSP.1 rhsSP.1 := by
        have hmul_le : (1 / 16 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1 *
            periodicInnerProd ξ₃p.1 ξ₃p.1 ≤
            periodicInnerProd rhsSP.1 rhsSP.1 * periodicInnerProd ξ₃p.1 ξ₃p.1 := by
          calc (1 / 16 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1 * periodicInnerProd ξ₃p.1 ξ₃p.1
              = (1 / 16 : ℝ) * periodicInnerProd ξ₃p.1 ξ₃p.1 ^ 2 := by ring
            _ ≤ periodicInnerProd ξ₃p.1 ξ₃p.1 * periodicInnerProd rhsSP.1 rhsSP.1 := hsq_le
            _ = periodicInnerProd rhsSP.1 rhsSP.1 * periodicInnerProd ξ₃p.1 ξ₃p.1 := mul_comm _ _
        exact le_of_mul_le_mul_right hmul_le hpos
      linarith only [hdiv, hrhs_l2]
  have hξ₃_l2 : periodicInnerProd ξ₃.1 ξ₃.1 ≤ 1 := by
    have hsplit : ξ₃ = ξ₃p + β • cosSP := by dsimp [ξ₃p]; abel
    have hnorm : periodicInnerProd ξ₃.1 ξ₃.1 =
        periodicInnerProd ξ₃p.1 ξ₃p.1 + β ^ 2 * (1 / 2 : ℝ) := by
      rw [← periodicBilinForm_apply ξ₃ ξ₃, hsplit]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        periodicBilinForm_apply, hcos_fn, periodicInnerProd_cos_cos]
      rw [periodicInnerProd_comm ξ₃p.1 Real.cos, hξ₃p_cos]
      ring
    have he2_bd : (300 * ε₁) ^ 2 ≤ 1 / 10 ^ 9 := by
      have h300 : 300 * ε₁ ≤ 300 * (1 / 10 ^ 7 : ℝ) := by linarith only [hε_1e7]
      calc (300 * ε₁) ^ 2 ≤ (300 * (1 / 10 ^ 7 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h300 2
        _ ≤ 1 / 10 ^ 9 := by norm_num
    have hcomb : periodicInnerProd ξ₃p.1 ξ₃p.1 + β ^ 2 * (1 / 2 : ℝ) ≤
        (16 + 2250000 * 16) * (300 * ε₁) ^ 2 := by
      linarith only [hxp_l2, hbeta_bd]
    have hcomb2 : (16 + 2250000 * 16) * (300 * ε₁) ^ 2 ≤ 1 := by
      calc (16 + 2250000 * 16) * (300 * ε₁) ^ 2
          ≤ (16 + 2250000 * 16) * (1 / 10 ^ 9 : ℝ) := by gcongr
        _ ≤ 1 := by norm_num
    linarith only [hnorm, hcomb, hcomb2]
  have hcs_final := periodicInnerProd_sq_le (smoothPeriodic_contDiff_nat ξ₃ 0).continuous
    (smoothPeriodic_contDiff_nat rhsSP 0).continuous
  have hrhs_le1 : periodicInnerProd rhsSP.1 rhsSP.1 ≤ 1 := by
    have he2_bd : (300 * ε₁) ^ 2 ≤ 1 := by
      have h300 : 300 * ε₁ ≤ 300 * (1 / 10 ^ 7 : ℝ) := by linarith only [hε_1e7]
      calc (300 * ε₁) ^ 2 ≤ (300 * (1 / 10 ^ 7 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h300 2
        _ ≤ 1 := by norm_num
    linarith only [hrhs_l2, he2_bd]
  have hsq1 : periodicBilinForm ξ₃ rhsSP ^ 2 ≤ 1 := by
    calc periodicBilinForm ξ₃ rhsSP ^ 2
        = periodicInnerProd ξ₃.1 rhsSP.1 ^ 2 := by rw [periodicBilinForm_apply]
      _ ≤ periodicInnerProd ξ₃.1 ξ₃.1 * periodicInnerProd rhsSP.1 rhsSP.1 := hcs_final
      _ ≤ 1 * 1 := mul_le_mul hξ₃_l2 hrhs_le1 (periodicInnerProd_self_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
  linarith only [hsq1]

private lemma witness_scriptK_identity {σ k₀ : ℝ} {V' V'' : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hk0 : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp ξ₃ ξ₄ : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k₀ z))
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (hξ₄ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 z = xi4Forcing σ k₀ û ξ₃.1 z) :
    let ξ₁ := periodicDerivOp (smoothPeriodicSlice hk0 hu hper)
    let uk := smoothPeriodicParamDeriv hI hk0 hu hper
    scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 =
      -periodicBilinForm ξ₃ (floquetPencilCoeff σ k₀ Vpp 0 ξ₃) +
        6 * k₀ ^ 2 * periodicInnerProd (deriv uk.1) (deriv uk.1) -
        σ * periodicInnerProd uk.1 uk.1 +
        8 * k₀ * periodicInnerProd ξ₁.1 (deriv uk.1) +
        periodicInnerProd ξ₁.1 ξ₁.1 := by
  intro ξ₁ uk
  let L := floquetPencilCoeff σ k₀ Vpp
  have hus : (smoothPeriodicSlice hk0 hu hper).1 = û k₀ :=
    funext (smoothPeriodicSlice_apply hk0 hu hper)
  have hξ₁_fn : ξ₁.1 = deriv (û k₀) := funext fun z ↦ by
    dsimp [ξ₁]; rw [periodicDerivOp_apply, hus]
  have huk_fn : uk.1 = familyMixedDeriv û 1 0 k₀ := funext fun z ↦ by
    dsimp [uk]; rw [smoothPeriodicParamDeriv_apply, familyMixedDeriv_one_zero]
  have h2 : L 0 uk = -L 1 ξ₁ := floquet_paramDeriv_solves_xi2 hI hk0 hu hV1 hper hres hVpp
  have h3 : L 0 ξ₃ = -L 1 uk - L 2 ξ₁ := by
    ext z
    rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z, hξ₃ z, Submodule.coe_sub,
      Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply, floquetPencilCoeff_one_apply,
      floquetPencilCoeff_two_apply, xi3Forcing_apply]
    have hd1 : deriv uk.1 z = familyMixedDeriv û 1 1 k₀ z := by
      rw [huk_fn, ← familyMixedDeriv_succ_snd û 1 0 k₀ z]
    have hd3 : iteratedDeriv 3 uk.1 z = familyMixedDeriv û 1 3 k₀ z := by
      rw [huk_fn, familyMixedDeriv_iteratedDeriv_snd_red]
    have h01 : ξ₁.1 z = familyMixedDeriv û 0 1 k₀ z := by rw [hξ₁_fn, familyMixedDeriv_zero_one]
    have h03 : iteratedDeriv 2 ξ₁.1 z = familyMixedDeriv û 0 3 k₀ z := by
      rw [hξ₁_fn, iteratedDeriv_succ' (n := 2) |>.symm, ← familyMixedDeriv_zero_fst]
    rw [hd1, hd3, h01, h03]; ring
  have h4 : L 0 ξ₄ = -L 1 ξ₃ - L 2 uk - L 3 ξ₁ := by
    ext z
    rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z, hξ₄ z, Submodule.coe_sub,
      Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.sub_apply, Pi.neg_apply,
      floquetPencilCoeff_one_apply, floquetPencilCoeff_two_apply, floquetPencilCoeff_three_apply,
      xi4Forcing_apply]
    have h02 : deriv ξ₁.1 z = familyMixedDeriv û 0 2 k₀ z := by
      rw [hξ₁_fn, ← iteratedDeriv_one (f := deriv (û k₀)), ← iteratedDeriv_succ' (n := 1),
        ← familyMixedDeriv_zero_fst]
    have h12 : iteratedDeriv 2 uk.1 z = familyMixedDeriv û 1 2 k₀ z := by
      rw [huk_fn, familyMixedDeriv_iteratedDeriv_snd_red]
    rw [h02, h12, huk_fn]; ring
  have hL1ξ₄ : periodicBilinForm ξ₁ (L 1 ξ₄) =
      -periodicBilinForm ξ₃ (L 0 ξ₃) - periodicBilinForm ξ₁ (L 2 ξ₃) -
        periodicBilinForm uk (L 2 uk) + periodicBilinForm ξ₁ (L 3 uk) := by
    have hs1 := floquetPencilCoeff_one_skew σ k₀ Vpp ξ₁ ξ₄
    have hs0 := floquetPencilCoeff_zero_symm σ k₀ Vpp uk ξ₄
    have hs2 := floquetPencilCoeff_one_skew σ k₀ Vpp uk ξ₃
    have hs_L2 := floquetPencilCoeff_two_symm σ k₀ Vpp ξ₁ ξ₃
    have hs3 := floquetPencilCoeff_three_skew σ k₀ Vpp uk ξ₁
    have hL1ξ₁ : periodicBilinForm (L 1 ξ₁) ξ₄ = -periodicBilinForm uk (L 0 ξ₄) := by
      have hn : L 1 ξ₁ = -L 0 uk := by rw [h2, neg_neg]
      rw [hn, map_neg, LinearMap.neg_apply, hs0]
    have hL0ξ₄ : periodicBilinForm uk (L 0 ξ₄) =
        -periodicBilinForm uk (L 1 ξ₃) - periodicBilinForm uk (L 2 uk) -
          periodicBilinForm uk (L 3 ξ₁) := by
      rw [h4, map_sub, map_sub, map_neg]
    have hL1uk : -periodicBilinForm uk (L 1 ξ₃) =
        -periodicBilinForm ξ₃ (L 0 ξ₃) - periodicBilinForm ξ₁ (L 2 ξ₃) := by
      have hl : -periodicBilinForm uk (L 1 ξ₃) = periodicBilinForm (L 1 uk) ξ₃ := by linarith
      have hl1 : L 1 uk = -L 0 ξ₃ - L 2 ξ₁ := by rw [h3]; abel
      rw [hl, hl1, map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
        periodicBilinForm_isSymm.eq (L 0 ξ₃) ξ₃, hs_L2]
    have hL3uk : -periodicBilinForm uk (L 3 ξ₁) = periodicBilinForm ξ₁ (L 3 uk) := by
      rw [periodicBilinForm_isSymm.eq ξ₁ (L 3 uk)]
      linarith
    linarith
  have hK_bilin : scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 =
      -periodicBilinForm ξ₃ (L 0 ξ₃) - periodicBilinForm uk (L 2 uk) +
        2 * periodicBilinForm ξ₁ (L 3 uk) + periodicBilinForm ξ₁ (L 4 ξ₁) := by
    rw [scriptKCoeff_eq_floquetTerminationCoeff hI hk0 hu hper ξ₃ ξ₄,
      floquetTerminationCoeff_apply]
    change periodicBilinForm ξ₁ (floquetPencilCoeff σ k₀ 0 1 ξ₄ + floquetPencilCoeff σ k₀ 0 2 ξ₃ +
        floquetPencilCoeff σ k₀ 0 3 uk + floquetPencilCoeff σ k₀ 0 4 ξ₁) = _
    have hc1 : floquetPencilCoeff σ k₀ 0 1 ξ₄ = L 1 ξ₄ := by
      ext z; simp [L, floquetPencilCoeff_one_apply]
    have hc2 : floquetPencilCoeff σ k₀ 0 2 ξ₃ = L 2 ξ₃ := by
      ext z; simp [L, floquetPencilCoeff_two_apply]
    have hc3 : floquetPencilCoeff σ k₀ 0 3 uk = L 3 uk := by
      ext z; simp [L, floquetPencilCoeff_three_apply]
    have hc4 : floquetPencilCoeff σ k₀ 0 4 ξ₁ = L 4 ξ₁ := by
      ext z; simp [L, floquetPencilCoeff_four_apply]
    rw [hc1, hc2, hc3, hc4, map_add, map_add, map_add]
    linarith
  have huk_L2 : periodicBilinForm uk (L 2 uk) =
      -6 * k₀ ^ 2 * periodicInnerProd (deriv uk.1) (deriv uk.1) +
        σ * periodicInnerProd uk.1 uk.1 := by
    rw [periodicBilinForm_apply]
    have hfn : (L 2 uk).1 = fun z ↦
        (6 * k₀ ^ 2) * deriv (deriv uk.1) z + σ * uk.1 z := funext fun z ↦ by
      dsimp [L]; rw [floquetPencilCoeff_two_apply, iteratedDeriv_succ, iteratedDeriv_one]
    have hcd1 : ContDiff ℝ 1 uk.1 := (smoothPeriodic_contDiff uk).of_le (by simp)
    have hcd2 : ContDiff ℝ 1 (deriv (deriv uk.1)) :=
      (contDiff_deriv_infty_red (contDiff_deriv_infty_red (smoothPeriodic_contDiff uk))).of_le
        (by simp)
    have hcd_d1 : ContDiff ℝ 1 (deriv uk.1) :=
      (contDiff_deriv_infty_red (smoothPeriodic_contDiff uk)).of_le (by simp)
    have hiv1 : IntervalIntegrable (fun z ↦ uk.1 z * ((6 * k₀ ^ 2) * deriv (deriv uk.1) z))
        volume 0 (2 * Real.pi) :=
      ((hcd1.continuous.mul (continuous_const.mul hcd2.continuous) :
        Continuous fun z ↦ uk.1 z * ((6 * k₀ ^ 2) * deriv (deriv uk.1) z)).intervalIntegrable
        _ _)
    have hiv2 : IntervalIntegrable (fun z ↦ uk.1 z * (σ * uk.1 z)) volume 0 (2 * Real.pi) :=
      ((hcd1.continuous.mul (continuous_const.mul hcd1.continuous) :
        Continuous fun z ↦ uk.1 z * (σ * uk.1 z)).intervalIntegrable _ _)
    rw [hfn, periodicInnerProd_add_right hiv1 hiv2, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right,
      periodicInnerProd_deriv_right (smoothPeriodic_periodic uk)
        (fun z ↦ by simpa [periodicDerivOp_apply] using
          smoothPeriodic_periodic (periodicDerivOp uk) z) hcd1 hcd_d1]
    ring
  have hξ₁_L3 : periodicBilinForm ξ₁ (L 3 uk) =
      4 * k₀ * periodicInnerProd ξ₁.1 (deriv uk.1) := by
    rw [periodicBilinForm_apply,
      show (L 3 uk).1 = fun z ↦ (4 * k₀) * deriv uk.1 z from funext fun z ↦ by
        dsimp [L]; rw [floquetPencilCoeff_three_apply],
      periodicInnerProd_smul_right]
  have hξ₁_L4 : periodicBilinForm ξ₁ (L 4 ξ₁) = periodicInnerProd ξ₁.1 ξ₁.1 := by
    rw [periodicBilinForm_apply,
      show (L 4 ξ₁).1 = ξ₁.1 from funext fun z ↦ by dsimp [L]; rw [floquetPencilCoeff_four_apply] ]
  rw [hK_bilin, huk_L2, hξ₁_L3, hξ₁_L4]
  ring

private lemma witness_scriptK_lower_bound {ε₁ t₀ t₀' k₀ σ M_sol : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hk0 : k₀ ∈ I)
    (hε_pos : 0 < ε₁) (hε_lt : ε₁ ≤ 1 / (10 ^ 7 * M_sol)) (hM : 1 ≤ M_sol)
    (ht0 : |t₀| ≤ 2) (ht0'_hi : t₀' ≤ -(1 / (2 * ε₁ ^ 2))) (ht0'_lo : -(2 / ε₁ ^ 2) ≤ t₀')
    (hk_lo : 1 ≤ k₀) (hk_hi : k₀ ^ 2 ≤ 2) (hσ_abs : |σ - 2| ≤ 10 * ε₁ ^ 4)
    {w₀ w₀' : CosWienerPerp} (hw₀ : ‖w₀‖ ≤ 2) (hw₀' : ‖w₀'‖ ≤ (2 * M_sol) / ε₁ ^ 2)
    {û : ℝ → ℝ → ℝ} (hu_cd : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hu₀_eq : ∀ z, û k₀ z = ε₁ * t₀ * (Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z))
    (huk_eq : ∀ z, familyMixedDeriv û 1 0 k₀ z =
      (ε₁ * t₀') * Real.cos z + (ε₁ ^ 5 * t₀') * evalCosPerp w₀ z +
        (ε₁ ^ 5 * t₀) * evalCosPerp w₀' z)
    {Vpp ξ₃ ξ₄ : SmoothPeriodic}
    (hξ₃_pair : |periodicBilinForm ξ₃ (floquetPencilCoeff σ k₀ Vpp 0 ξ₃)| ≤ 1)
    (hK_id :
      let ξ₁ := periodicDerivOp (smoothPeriodicSlice hk0 hu_cd hper)
      let uk := smoothPeriodicParamDeriv hI hk0 hu_cd hper
      scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 =
        -periodicBilinForm ξ₃ (floquetPencilCoeff σ k₀ Vpp 0 ξ₃) +
          6 * k₀ ^ 2 * periodicInnerProd (deriv uk.1) (deriv uk.1) -
          σ * periodicInnerProd uk.1 uk.1 +
          8 * k₀ * periodicInnerProd ξ₁.1 (deriv uk.1) +
          periodicInnerProd ξ₁.1 ξ₁.1) :
    1 / (8 * ε₁ ^ 2) ≤ scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 := by
  let ξ₁ := periodicDerivOp (smoothPeriodicSlice hk0 hu_cd hper)
  let uk := smoothPeriodicParamDeriv hI hk0 hu_cd hper
  let rSP : SmoothPeriodic :=
    (ε₁ ^ 5 * t₀') • evalCosPerpSP w₀ + (ε₁ ^ 5 * t₀) • evalCosPerpSP w₀'
  have hcos_fn : cosSP.1 = Real.cos := funext cosSP_apply
  have hε1 : ε₁ ≤ 1 / 10 ^ 7 := hε_lt.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have he2_pos : 0 < ε₁ ^ 2 := pow_pos hε_pos 2
  have he2_1 : ε₁ ^ 2 ≤ 1 := by nlinarith
  have he4_1 : ε₁ ^ 4 ≤ 1 := by nlinarith
  have ht0'_abs : |t₀'| ≤ 2 / ε₁ ^ 2 := by
    have hnn : 0 ≤ 2 / ε₁ ^ 2 := by positivity
    have hnn2 : 0 ≤ 1 / (2 * ε₁ ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith
  have hr0_bd : ∀ z, |rSP.1 z| ≤ 1 := fun z ↦
    (witness_rSP_bounds hε_pos hε_lt hM ht0 ht0'_abs hw₀ hw₀' (by omega : 0 ≤ 3) z).trans
      he2_1
  have hr1_bd : ∀ z, |deriv rSP.1 z| ≤ 1 := fun z ↦ by
    rw [← iteratedDeriv_one]
    exact (witness_rSP_bounds hε_pos hε_lt hM ht0 ht0'_abs hw₀ hw₀' (by omega : 1 ≤ 3) z).trans
      he2_1
  have hr0_l2 : periodicInnerProd rSP.1 rSP.1 ≤ 1 := by
    simpa using periodicInnerProd_self_le_sq (smoothPeriodic_contDiff_nat rSP 0).continuous
      zero_le_one hr0_bd
  have hr1_l2 : periodicInnerProd (deriv rSP.1) (deriv rSP.1) ≤ 1 := by
    simpa using periodicInnerProd_self_le_sq
      ((smoothPeriodic_contDiff rSP).continuous_deriv (by simp)) zero_le_one hr1_bd
  let c : ℝ := ε₁ * t₀'
  have huk_fn : uk.1 = fun z ↦ c * Real.cos z + rSP.1 z := funext fun z ↦ by
    dsimp [uk, c, rSP]
    rw [smoothPeriodicParamDeriv_apply, ← familyMixedDeriv_one_zero, huk_eq z,
      evalCosPerpSP_apply, evalCosPerpSP_apply]
    ring
  have hduk_fn : deriv uk.1 = fun z ↦ (-c) * Real.sin z + deriv rSP.1 z := funext fun z ↦ by
    have h1 : HasDerivAt (fun y ↦ c * Real.cos y) (-c * Real.sin z) z := by
      refine ((Real.hasDerivAt_cos z).const_mul c).congr_deriv ?_; ring
    have h2 : HasDerivAt rSP.1 (deriv rSP.1 z) z :=
      ((smoothPeriodic_contDiff rSP).differentiable (by simp) z).hasDerivAt
    have hfn : uk.1 = (fun y ↦ c * Real.cos y) + rSP.1 := huk_fn
    rw [hfn, (h1.add h2).deriv]
  have huk_l2_bd : periodicInnerProd uk.1 uk.1 =
      c ^ 2 * (1 / 2 : ℝ) + 2 * periodicInnerProd (fun z ↦ c * Real.cos z) rSP.1 +
        periodicInnerProd rSP.1 rSP.1 := by
    have h1 : IntervalIntegrable (fun z ↦ c * Real.cos z * (c * Real.cos z + rSP.1 z))
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul Real.continuous_cos).mul
        ((continuous_const.mul Real.continuous_cos).add
          (smoothPeriodic_contDiff_nat rSP 0).continuous)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun z ↦ rSP.1 z * (c * Real.cos z + rSP.1 z))
        volume 0 (2 * Real.pi) :=
      ((smoothPeriodic_contDiff_nat rSP 0).continuous.mul
        ((continuous_const.mul Real.continuous_cos).add
          (smoothPeriodic_contDiff_nat rSP 0).continuous)).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun z ↦ c * Real.cos z * (c * Real.cos z))
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul Real.continuous_cos).mul
        (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun z ↦ c * Real.cos z * rSP.1 z) volume 0 (2 * Real.pi) :=
      ((continuous_const.mul Real.continuous_cos).mul
        (smoothPeriodic_contDiff_nat rSP 0).continuous).intervalIntegrable _ _
    have h5 : IntervalIntegrable (fun z ↦ rSP.1 z * (c * Real.cos z)) volume 0 (2 * Real.pi) :=
      ((smoothPeriodic_contDiff_nat rSP 0).continuous.mul
        (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
    have h6 : IntervalIntegrable (fun z ↦ rSP.1 z * rSP.1 z) volume 0 (2 * Real.pi) :=
      smoothPeriodic_mul_intervalIntegrable rSP rSP
    rw [huk_fn, periodicInnerProd_add_left h1 h2, periodicInnerProd_add_right h3 h4,
      periodicInnerProd_add_right h5 h6, periodicInnerProd_smul_left, periodicInnerProd_smul_right,
      periodicInnerProd_cos_cos, periodicInnerProd_comm rSP.1]
    ring
  have hduk_l2_bd : periodicInnerProd (deriv uk.1) (deriv uk.1) =
      c ^ 2 * (1 / 2 : ℝ) + 2 * periodicInnerProd (fun z ↦ (-c) * Real.sin z) (deriv rSP.1) +
        periodicInnerProd (deriv rSP.1) (deriv rSP.1) := by
    have hdr_cont : Continuous (deriv rSP.1) :=
      (smoothPeriodic_contDiff rSP).continuous_deriv (by simp)
    have h1 : IntervalIntegrable (fun z ↦ (-c) * Real.sin z * ((-c) * Real.sin z + deriv rSP.1 z))
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul Real.continuous_sin).mul
        ((continuous_const.mul Real.continuous_sin).add hdr_cont)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun z ↦ deriv rSP.1 z * ((-c) * Real.sin z + deriv rSP.1 z))
        volume 0 (2 * Real.pi) :=
      (hdr_cont.mul ((continuous_const.mul Real.continuous_sin).add hdr_cont)).intervalIntegrable
        _ _
    have h3 : IntervalIntegrable (fun z ↦ (-c) * Real.sin z * ((-c) * Real.sin z))
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul Real.continuous_sin).mul
        (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun z ↦ (-c) * Real.sin z * deriv rSP.1 z)
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul Real.continuous_sin).mul hdr_cont).intervalIntegrable _ _
    have h5 : IntervalIntegrable (fun z ↦ deriv rSP.1 z * ((-c) * Real.sin z))
        volume 0 (2 * Real.pi) :=
      (hdr_cont.mul (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
    have h6 : IntervalIntegrable (fun z ↦ deriv rSP.1 z * deriv rSP.1 z) volume 0 (2 * Real.pi) :=
      (hdr_cont.mul hdr_cont).intervalIntegrable _ _
    rw [hduk_fn, periodicInnerProd_add_left h1 h2, periodicInnerProd_add_right h3 h4,
      periodicInnerProd_add_right h5 h6, periodicInnerProd_smul_left, periodicInnerProd_smul_right,
      periodicInnerProd_sin_sin, periodicInnerProd_comm (deriv rSP.1)]
    ring
  have hcos_c_self : periodicInnerProd (fun z ↦ c * Real.cos z) (fun z ↦ c * Real.cos z) =
      c ^ 2 * (1 / 2 : ℝ) := by
    rw [periodicInnerProd_smul_left, periodicInnerProd_smul_right, periodicInnerProd_cos_cos]; ring
  have hsin_c_self : periodicInnerProd (fun z ↦ (-c) * Real.sin z) (fun z ↦ (-c) * Real.sin z) =
      c ^ 2 * (1 / 2 : ℝ) := by
    rw [periodicInnerProd_smul_left, periodicInnerProd_smul_right, periodicInnerProd_sin_sin]; ring
  have hmix1 := @two_mul_abs_le_bilin (fun z ↦ c * Real.cos z) rSP.1
    (continuous_const.mul Real.continuous_cos) (smoothPeriodic_contDiff_nat rSP 0).continuous
    (1 / 16) (by norm_num : (0 : ℝ) < 1 / 16)
  rw [hcos_c_self] at hmix1
  have hmix2 := @two_mul_abs_le_bilin (fun z ↦ (-c) * Real.sin z) (deriv rSP.1)
    (continuous_const.mul Real.continuous_sin)
    ((smoothPeriodic_contDiff rSP).continuous_deriv (by simp))
    (1 / 16) (by norm_num : (0 : ℝ) < 1 / 16)
  rw [hsin_c_self] at hmix2
  have huk_hi : periodicInnerProd uk.1 uk.1 ≤ (17 / 32 : ℝ) * c ^ 2 + 17 := by
    have := (abs_le.mp hmix1).2
    linarith
  have hduk_lo : (15 / 32 : ℝ) * c ^ 2 - 15 ≤ periodicInnerProd (deriv uk.1) (deriv uk.1) := by
    have := (abs_le.mp hmix2).1
    linarith [periodicInnerProd_self_nonneg (deriv rSP.1)]
  have hduk_hi : periodicInnerProd (deriv uk.1) (deriv uk.1) ≤ (17 / 32 : ℝ) * c ^ 2 + 17 := by
    have := (abs_le.mp hmix2).2
    linarith
  have hξ₁_bd : ∀ z, |ξ₁.1 z| ≤ 4 * ε₁ := fun z ↦ by
    dsimp [ξ₁]
    rw [periodicDerivOp_apply]
    have hus : (smoothPeriodicSlice hk0 hu_cd hper).1 = û k₀ :=
      funext (smoothPeriodicSlice_apply hk0 hu_cd hper)
    have hfn : (smoothPeriodicSlice hk0 hu_cd hper).1 =
        fun y ↦ ε₁ * t₀ * Real.cos y + ε₁ ^ 5 * t₀ * evalCosPerp w₀ y := funext fun y ↦ by
      rw [hus, hu₀_eq y]; ring
    have hw_cd : ContDiff ℝ ∞ (evalCosPerp w₀) := smoothPeriodic_contDiff (evalCosPerpSP w₀)
    have hd1 : HasDerivAt (fun y ↦ ε₁ * t₀ * Real.cos y) (-ε₁ * t₀ * Real.sin z) z := by
      refine ((Real.hasDerivAt_cos z).const_mul (ε₁ * t₀)).congr_deriv ?_; ring
    have hd2 : HasDerivAt (fun y ↦ ε₁ ^ 5 * t₀ * evalCosPerp w₀ y)
        (ε₁ ^ 5 * t₀ * deriv (evalCosPerp w₀) z) z :=
      (((hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
        one_ne_zero z).hasDerivAt).const_mul (ε₁ ^ 5 * t₀)
    rw [hfn, (hd1.fun_add hd2).deriv]
    have h1 : |-ε₁ * t₀ * Real.sin z| ≤ 2 * ε₁ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hε_pos]
      calc ε₁ * |t₀| * |Real.sin z| ≤ ε₁ * 2 * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = 2 * ε₁ := by ring
    have h2 : |ε₁ ^ 5 * t₀ * deriv (evalCosPerp w₀) z| ≤ 2 * ε₁ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le 5)]
      calc ε₁ ^ 5 * |t₀| * |deriv (evalCosPerp w₀) z|
          ≤ ε₁ ^ 5 * 2 * (8 * ‖w₀‖) := by
            gcongr; rw [← iteratedDeriv_one]; exact abs_iteratedDeriv_evalCosPerp_le w₀ (by omega) z
        _ ≤ ε₁ ^ 5 * 2 * (8 * 2) := by gcongr
        _ = 32 * ε₁ ^ 4 * ε₁ := by ring
        _ ≤ 2 * ε₁ := by
            have h4 : ε₁ ^ 4 ≤ (1 / 10 ^ 7 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε1 4
            have h32 : 32 * ε₁ ^ 4 ≤ 2 := by linarith only [h4]
            gcongr
    linarith [abs_add_le (-ε₁ * t₀ * Real.sin z) (ε₁ ^ 5 * t₀ * deriv (evalCosPerp w₀) z)]
  have hξ₁_l2 : periodicInnerProd ξ₁.1 ξ₁.1 ≤ 16 * ε₁ ^ 2 := by
    have h := periodicInnerProd_self_le_sq (smoothPeriodic_contDiff_nat ξ₁ 0).continuous
      (by positivity) hξ₁_bd
    linarith only [h]
  have hc_lo : 1 / (4 * ε₁ ^ 2) ≤ c ^ 2 := by
    have hc1 : 1 / (2 * ε₁) ≤ -c := by
      have : 1 / (2 * ε₁) = ε₁ * (1 / (2 * ε₁ ^ 2)) := by field_simp [hε_pos.ne']
      rw [this]
      change ε₁ * (1 / (2 * ε₁ ^ 2)) ≤ -(ε₁ * t₀')
      calc ε₁ * (1 / (2 * ε₁ ^ 2))
          ≤ ε₁ * (-t₀') := mul_le_mul_of_nonneg_left (by linarith only [ht0'_hi]) hε_pos.le
        _ = -(ε₁ * t₀') := by ring
    have hc2 : (1 / (2 * ε₁)) ^ 2 ≤ (-c) ^ 2 := pow_le_pow_left₀ (by positivity) hc1 2
    rw [show (-c) ^ 2 = c ^ 2 by ring, div_pow, one_pow, mul_pow] at hc2
    linarith only [hc2]
  have hc_hi : c ^ 2 ≤ 4 / ε₁ ^ 2 := by
    have hc1 : |c| ≤ 2 / ε₁ := by
      rw [show c = ε₁ * t₀' by rfl, abs_mul, abs_of_pos hε_pos]
      calc ε₁ * |t₀'| ≤ ε₁ * (2 / ε₁ ^ 2) := by gcongr
        _ = 2 / ε₁ := by field_simp [hε_pos.ne']
    have hc2 : |c| ^ 2 ≤ (2 / ε₁) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc1 2
    rw [sq_abs, div_pow] at hc2
    linarith only [hc2]
  have he2_tiny : ε₁ ^ 2 ≤ 1 / 10 ^ 14 := by
    calc ε₁ ^ 2 ≤ (1 / 10 ^ 7 : ℝ) ^ 2 := pow_le_pow_left₀ hε_pos.le hε1 2
      _ = 1 / 10 ^ 14 := by norm_num
  have hcross_bd : |8 * k₀ * periodicInnerProd ξ₁.1 (deriv uk.1)| ≤ 200 := by
    have hk_abs2 : k₀ ^ 2 ≤ 4 := by linarith only [hk_hi]
    have hcs := periodicInnerProd_sq_le (smoothPeriodic_contDiff_nat ξ₁ 0).continuous
      ((smoothPeriodic_contDiff uk).continuous_deriv (by simp))
    have hduk_hi2 : periodicInnerProd (deriv uk.1) (deriv uk.1) ≤ 4 / ε₁ ^ 2 + 17 := by
      have h1 : (17 / 32 : ℝ) * c ^ 2 ≤ (17 / 32 : ℝ) * (4 / ε₁ ^ 2) := by gcongr
      have h2 : (17 / 32 : ℝ) * (4 / ε₁ ^ 2) ≤ 4 / ε₁ ^ 2 := by
        rw [show (17 / 32 : ℝ) * (4 / ε₁ ^ 2) = (17 / 8 : ℝ) * (1 / ε₁ ^ 2) by ring,
          show (4 : ℝ) / ε₁ ^ 2 = 4 * (1 / ε₁ ^ 2) by ring]
        have hpos : 0 ≤ 1 / ε₁ ^ 2 := by positivity
        linarith only [hpos]
      linarith only [hduk_hi, h1, h2]
    have hprod_le : periodicInnerProd ξ₁.1 ξ₁.1 * periodicInnerProd (deriv uk.1) (deriv uk.1) ≤
        16 * ε₁ ^ 2 * (4 / ε₁ ^ 2 + 17) :=
      mul_le_mul hξ₁_l2 hduk_hi2 (periodicInnerProd_self_nonneg _) (by positivity)
    have h64 : 16 * ε₁ ^ 2 * (4 / ε₁ ^ 2 + 17) = 64 + 272 * ε₁ ^ 2 := by
      field_simp [he2_pos.ne']; ring
    have hsq_le : (8 * k₀ * periodicInnerProd ξ₁.1 (deriv uk.1)) ^ 2 ≤ 200 ^ 2 := by
      calc (8 * k₀ * periodicInnerProd ξ₁.1 (deriv uk.1)) ^ 2
          = 64 * k₀ ^ 2 * periodicInnerProd ξ₁.1 (deriv uk.1) ^ 2 := by ring
        _ ≤ 64 * 4 * (64 + 272 * ε₁ ^ 2) := by
            gcongr; linarith only [hcs, hprod_le, h64]
        _ ≤ 200 ^ 2 := by linarith only [he2_tiny]
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    linarith only [hsq_le]
  have hk2_ge1 : 1 ≤ k₀ ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ k₀ ^ 2 := pow_le_pow_left₀ zero_le_one hk_lo 2
  have he4_tiny : ε₁ ^ 4 ≤ 1 / 100 := by
    calc ε₁ ^ 4 ≤ (1 / 10 ^ 7 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε1 4
      _ ≤ 1 / 100 := by norm_num
  have hσ_hi : σ ≤ 5 / 2 := by
    have := abs_le.mp hσ_abs; linarith only [this.2, he4_tiny]
  have hσ_lo : 0 ≤ σ := by
    have := abs_le.mp hσ_abs; linarith only [this.1, he4_tiny]
  have h6k_bd : 6 * ((15 / 32 : ℝ) * c ^ 2 - 15) ≤
      6 * k₀ ^ 2 * periodicInnerProd (deriv uk.1) (deriv uk.1) := by
    calc 6 * ((15 / 32 : ℝ) * c ^ 2 - 15)
        ≤ 6 * periodicInnerProd (deriv uk.1) (deriv uk.1) := by linarith only [hduk_lo]
      _ ≤ 6 * k₀ ^ 2 * periodicInnerProd (deriv uk.1) (deriv uk.1) := by
          have : 6 ≤ 6 * k₀ ^ 2 := by linarith only [hk2_ge1]
          exact mul_le_mul_of_nonneg_right this (periodicInnerProd_self_nonneg _)
  have hsig_bd : σ * periodicInnerProd uk.1 uk.1 ≤ (5 / 2 : ℝ) * ((17 / 32 : ℝ) * c ^ 2 + 17) :=
    mul_le_mul hσ_hi huk_hi (periodicInnerProd_self_nonneg _) (by norm_num)
  have hmain_lo : (95 / 64 : ℝ) * c ^ 2 - 133 ≤
      6 * k₀ ^ 2 * periodicInnerProd (deriv uk.1) (deriv uk.1) -
        σ * periodicInnerProd uk.1 uk.1 := by
    linarith only [h6k_bd, hsig_bd]
  have hξ₃_lo := (abs_le.mp hξ₃_pair).1
  have hξ₃_hi := (abs_le.mp hξ₃_pair).2
  have hcross_lo := (abs_le.mp hcross_bd).1
  have hξ₁_nn := periodicInnerProd_self_nonneg ξ₁.1
  have hc_term : (95 / 256 : ℝ) / ε₁ ^ 2 ≤ (95 / 64 : ℝ) * c ^ 2 := by
    rw [show (95 / 256 : ℝ) / ε₁ ^ 2 = (95 / 64 : ℝ) * (1 / (4 * ε₁ ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left hc_lo (by norm_num)
  have hslack : 334 ≤ (31 / 256 : ℝ) / ε₁ ^ 2 := by
    have hmul : 334 * ε₁ ^ 2 ≤ 334 * (1 / 10 ^ 14) := by linarith only [he2_tiny]
    rw [le_div_iff₀ he2_pos]
    linarith only [hmul]
  have hinv_le : 1 / (8 * ε₁ ^ 2) ≤ (95 / 256 : ℝ) / ε₁ ^ 2 - (31 / 256 : ℝ) / ε₁ ^ 2 := by
    rw [show (1 : ℝ) / (8 * ε₁ ^ 2) = (32 / 256 : ℝ) / ε₁ ^ 2 by ring,
      show (95 / 256 : ℝ) / ε₁ ^ 2 - (31 / 256 : ℝ) / ε₁ ^ 2 = (64 / 256 : ℝ) / ε₁ ^ 2 by ring]
    gcongr; norm_num
  rw [hK_id]
  dsimp only [ξ₁, uk] at hmain_lo hcross_lo hξ₁_nn
  linarith only [hmain_lo, hξ₃_hi, hcross_lo, hξ₁_nn, hc_term, hslack, hinv_le]

/-- **Genuine nonlinear joint-hypothesis non-vacuity witness** for the codimension-two normal-form
solvability theorem (`order4_jet_solvable_iff_codim2NormalFormResidual` and
`order4_jet_solvable_iff_floquetTerminationCoeff`): constructs an explicit quintic-cubic potential
`V'(u) = u + (32/3) ε₁² u³ - (24/5) u⁵` (`V''''' ≠ 0`), periodic orbit family `û`, open intervals
`Iε, I, JX`, and complete Jordan chain `(û_z, û_k, ξ₃, ξ₄)` together with `ξ₃k` verifying **all**
PDE, action-degeneracy (`A_k = A_{kk} = 0`, `A_{kkk} > 0`), simple-kernel (`ker L(0) = ℝ ∙ û_z`),
and `𝒦 > 0` conditions simultaneously, plus positive and negative solvability instantiations for
`q(X) = X` at `X = 0`, `q(X) = X` at `X = 1/2`, and `q(X) = X^3` at `X = 0`. -/
theorem normalFormReduction_nonlinear_witness :
    ∃ (Iε I JX : Set ℝ) (σ k₀ : ℝ) (V' V'' V''' V'''' V''''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
      (Vpp ξ₃ ξ₃k ξ₄ : SmoothPeriodic),
      IsOpen Iε ∧ (0 : ℝ) ∈ Iε ∧ IsOpen I ∧ IsOpen JX ∧ k₀ ∈ I ∧ k₀ ≠ 0 ∧
      (0 : ℝ) ∈ JX ∧ (1 / 2 : ℝ) ∈ JX ∧
      (∀ y, HasDerivAt V' (V'' y) y) ∧ (∀ y, HasDerivAt V'' (V''' y) y) ∧
      (∀ y, HasDerivAt V''' (V'''' y) y) ∧ (∀ y, HasDerivAt V'''' (V''''' y) y) ∧
      ContDiff ℝ ∞ V'''' ∧
      V' 1 ≠ 0 ∧ V''''' 1 ≠ 0 ∧
      ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ) ∧
      (∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) ∧
      (∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) ∧
      actionDeriv1 σ k₀ û = 0 ∧ actionDeriv2 σ k₀ û = 0 ∧
      0 < actionDeriv3 σ k₀ û ∧
      (∀ z, Vpp.1 z = V'' (û k₀ z)) ∧
      (∃ (hI : IsOpen I) (hk0 : k₀ ∈ I)
        (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
        (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)),
        LinearMap.ker (floquetPencilCoeff σ k₀ Vpp 0) =
          Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk0 hu hper)} ∧
        periodicDerivOp (smoothPeriodicSlice hk0 hu hper) ≠ 0 ∧
        scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 =
          floquetTerminationCoeff σ k₀ (periodicDerivOp (smoothPeriodicSlice hk0 hu hper))
            (smoothPeriodicParamDeriv hI hk0 hu hper) ξ₃ ξ₄) ∧
      (∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z) ∧
      (∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0) ∧
      (∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 z = xi4Forcing σ k₀ û ξ₃.1 z) ∧
      0 < scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 ∧
      (let q : ℝ → ℝ := fun X ↦ X
       ContDiffOn ℝ ∞ q JX ∧
       (∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) ∧
       codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1) (actionDeriv3 σ k₀ û) q 0 = 0 ∧
       (∃ w₄₀ : SmoothPeriodic, ∀ z,
         taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
           (fun p ↦ multiscaleAnsatz k₀ û q
             (fun z' x' ↦ deriv q x' * ξ₃.1 z')
             (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z')
             (fun z' _ ↦ w₄₀.1 z') ε p.1 p.2) z 0) = 0) ∧
       codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1) (actionDeriv3 σ k₀ û) q
         (1 / 2) ≠ 0 ∧
       (¬ ∃ w₄₁ : SmoothPeriodic, ∀ z,
         taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
           (fun p ↦ multiscaleAnsatz k₀ û q
             (fun z' x' ↦ deriv q x' * ξ₃.1 z')
             (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z')
             (fun z' _ ↦ w₄₁.1 z') ε p.1 p.2) z (1 / 2)) = 0)) ∧
      (let q_cub : ℝ → ℝ := fun X ↦ X ^ 3
       ContDiffOn ℝ ∞ q_cub JX ∧
       (∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q_cub X ∈ I) ∧
       codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1) (actionDeriv3 σ k₀ û) q_cub
         0 ≠ 0 ∧
       (¬ ∃ w₄₂ : SmoothPeriodic, ∀ z,
         taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q_cub
           (fun p ↦ multiscaleAnsatz k₀ û q_cub
             (fun z' x' ↦ deriv q_cub x' * ξ₃.1 z')
             (fun z' x' ↦ q_cub x' * deriv q_cub x' * ξ₃k.1 z' +
               iteratedDeriv 2 q_cub x' * ξ₄.1 z')
             (fun z' _ ↦ w₄₂.1 z') ε p.1 p.2) z 0) = 0)) := by
  let M_sol : ℝ := ‖fderiv ℝ witnessSol (0, 1, 6)‖ + 1
  have hM_sol : 1 ≤ M_sol := by
    dsimp [M_sol]; linarith [norm_nonneg (fderiv ℝ witnessSol (0, 1, 6))]
  let δ₀ : ℝ := 1 / (10 ^ 7 * M_sol)
  have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨u, hu_pos, hu_prop⟩ := Metric.mem_nhdsWithin_iff.mp witnessDegeneracy_eventually
  let ε₁ : ℝ := min (u / 2) δ₀
  have hε_pos : 0 < ε₁ := lt_min (half_pos hu_pos) hδ₀
  have hε_mem : ε₁ ∈ Metric.ball (0 : ℝ) u ∩ Set.Ioi (0 : ℝ) :=
    ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hu_pos), hε_pos⟩
  have hε_lt : ε₁ ≤ δ₀ := min_le_right _ _
  have hε_1000 : ε₁ ≤ 1 / 1000 := hε_lt.trans (by
    dsimp [δ₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hM_sol])
  have hε_100 : ε₁ ≤ 1 / 100 := hε_1000.trans (by norm_num)
  obtain ⟨I, k₀, σ, s₂, tInv, hI_open, hk0_I, hk_lo, hk_hi, hσ_eq, hs2_abs, hσ_abs,
    htInv_cd, hu_cd, hper, hres, hact1, hact2, hact3, ht0_lo, ht0_hi, ht0_p, hs2_p, hk0_eq,
    hkap_abs, hkap_p, hw0_norm, hw0_diff, hdt_hi, hdt_lo, hu_even, hw_diff, hw_deriv_bd⟩ :=
    hu_prop hε_mem
  let û : ℝ → ℝ → ℝ := fun k z ↦
    ε₁ * tInv k * (Real.cos z + ε₁ ^ 4 * evalCosPerp (witnessWPerp ε₁ (tInv k) s₂) z)
  let V' := witnessVDeriv ε₁
  let V'' := witnessVDerivDeriv ε₁
  let V''' := witnessVDerivDeriv2 ε₁
  let V'''' := witnessVDerivDeriv3 ε₁
  let V''''' := witnessVDerivDeriv4
  let t₀ := tInv k₀
  let t₀' := deriv tInv k₀
  let κ₀ := witnessKap ε₁ t₀ s₂
  let w₀ := witnessWPerp ε₁ t₀ s₂
  let w₀' := deriv (fun k' ↦ witnessWPerp ε₁ (tInv k') s₂) k₀
  have hk0_ne : k₀ ≠ 0 := by linarith only [hk_lo]
  have hw0_le2 : ‖w₀‖ ≤ 2 := hw0_norm.trans (by linarith only [w0Perp_norm_le_one])
  have hV1 : ∀ y, HasDerivAt V' (V'' y) y := hasDerivAt_witnessVDeriv ε₁
  have hV2 : ∀ y, HasDerivAt V'' (V''' y) y := hasDerivAt_witnessVDerivDeriv ε₁
  have hV3 : ∀ y, HasDerivAt V''' (V'''' y) y := hasDerivAt_witnessVDerivDeriv2 ε₁
  have hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y := hasDerivAt_witnessVDerivDeriv3 ε₁
  have hV4_cd : ContDiff ℝ ∞ V'''' := contDiff_witnessVDerivDeriv3 ε₁
  have hV3_cd : ContDiff ℝ ∞ V''' := contDiff_infty_iff_deriv.2
    ⟨fun y ↦ (hV3 y).differentiableAt, by
      rwa [show deriv V''' = V'''' from funext fun y ↦ (hV3 y).deriv]⟩
  let û₀SP := smoothPeriodicSlice hk0_I hu_cd hper
  let ξ₁ := periodicDerivOp û₀SP
  let uk := smoothPeriodicParamDeriv hI_open hk0_I hu_cd hper
  have hu₀_eq : ∀ z, û₀SP.1 z = ε₁ * t₀ * (Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z) := fun z ↦ by
    exact smoothPeriodicSlice_apply hk0_I hu_cd hper z
  have hu₀_even : ∀ z, û₀SP.1 (-z) = û₀SP.1 z := fun z ↦ by
    rw [smoothPeriodicSlice_apply, smoothPeriodicSlice_apply]; exact hu_even k₀ hk0_I z
  let Vpp : SmoothPeriodic := ⟨fun z ↦ V'' (û k₀ z), mem_smoothPeriodic.mpr
    ⟨(contDiff_witnessVDerivDeriv ε₁).comp (contDiff_slice_fst hk0_I hu_cd),
      fun z ↦ by
        dsimp only
        rw [show û k₀ (z + 2 * Real.pi) = û k₀ z from hper k₀ hk0_I z]⟩⟩
  have hVpp : ∀ z, Vpp.1 z = V'' (û k₀ z) := fun _ ↦ rfl
  have hVpp' : ∀ z, Vpp.1 z = witnessVDerivDeriv ε₁ (û₀SP.1 z) := fun z ↦ by
    dsimp [Vpp, û₀SP]; rw [smoothPeriodicSlice_apply]
  have hker0 : floquetPencilCoeff σ k₀ Vpp 0 ξ₁ = 0 :=
    floquetPencilCoeff_zero_deriv_eq_zero hV1 hVpp'
      (fun z ↦ by
        have hus : (smoothPeriodicSlice hk0_I hu_cd hper).1 = û k₀ :=
          funext (smoothPeriodicSlice_apply hk0_I hu_cd hper)
        rw [hus]
        exact hres k₀ hk0_I z)
  obtain ⟨hsin_ξ₁, hcos_ξ₁, hξ₁_ne, hker⟩ :=
    witness_ker_floquetPencil_eq_span hε_pos hε_1000 ht0_p hs2_p hkap_p hk0_eq hσ_eq hw0_le2
      hu₀_eq hu₀_even hVpp' hker0
  obtain ⟨ξ₃raw, hξ₃raw⟩ := (order2_jet_solvable_iff hI_open hk0_I hk0_ne hu_cd hper hVpp hker
    hξ₁_ne id 0).mpr (by rw [hact1, mul_zero])
  have hξ₃raw' : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃raw.1 z = xi3Forcing σ k₀ û z := fun z ↦ by
    have h := hξ₃raw z
    rw [show deriv (id : ℝ → ℝ) 0 = 1 from deriv_id (0 : ℝ), one_mul, sub_eq_zero] at h
    exact h
  let α : ℝ := periodicInnerProd Real.sin ξ₃raw.1 / periodicInnerProd Real.sin ξ₁.1
  let ξ₃ : SmoothPeriodic := ξ₃raw - α • ξ₁
  have hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z := fun z ↦ by
    have hL : floquetPencilCoeff σ k₀ Vpp 0 ξ₃ = floquetPencilCoeff σ k₀ Vpp 0 ξ₃raw := by
      dsimp [ξ₃]; rw [map_sub, map_smul, hker0, smul_zero, sub_zero]
    have hz := congrArg (fun f : SmoothPeriodic ↦ f.1 z) hL
    rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z,
      ← rescaledLinOp_eq_floquetPencilCoeff hVpp z] at hz
    exact hz.trans (hξ₃raw' z)
  have hsin_ne : periodicInnerProd Real.sin ξ₁.1 ≠ 0 := fun h ↦ hξ₁_ne (by
    rw [hsin_ξ₁] at h
    have ht_pos : 0 < t₀ := by linarith only [ht0_lo]
    exact absurd h (mul_ne_zero (mul_ne_zero (by norm_num) hε_pos.ne') ht_pos.ne'))
  have hsin_ξ₃ : periodicInnerProd Real.sin ξ₃.1 = 0 := by
    have hsin_fn : sinSP.1 = Real.sin := funext sinSP_apply
    rw [← hsin_fn, ← periodicBilinForm_apply sinSP ξ₃]
    dsimp [ξ₃]
    rw [map_sub, map_smul, smul_eq_mul, periodicBilinForm_apply, periodicBilinForm_apply,
      hsin_fn]
    dsimp [α]
    field_simp [hsin_ne]
    ring
  obtain ⟨ξ₃k, hξ₃k⟩ := (order3_xi3k_exists_iff_actionDeriv2_eq_zero hI_open hk0_I hk0_ne hu_cd
    hV1 hV2 hV3_cd hper hres hVpp hker hξ₁_ne hξ₃).mpr hact2
  obtain ⟨_, ξ₄, hξ₄⟩ := order3_xi4_exists_of_xi3 hI_open hk0_I hk0_ne hu_cd hV1 hper hres hVpp
    hker hξ₁_ne hξ₃
  have ht0_abs : |t₀| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [ht0_lo, ht0_hi]
  have ht0'_abs : |t₀'| ≤ 2 / ε₁ ^ 2 := by
    have hnn : 0 ≤ 2 / ε₁ ^ 2 := by positivity
    have hnn2 : 0 ≤ 1 / (2 * ε₁ ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith only [hdt_hi, hdt_lo, hnn, hnn2]
  have huk_eq : ∀ z, familyMixedDeriv û 1 0 k₀ z =
      (ε₁ * t₀') * Real.cos z + (ε₁ ^ 5 * t₀') * evalCosPerp w₀ z +
        (ε₁ ^ 5 * t₀) * evalCosPerp w₀' z :=
    fun z ↦ witness_uk_closed_form hI_open hk0_I htInv_cd hw_diff z
  obtain ⟨hrhs_bd, _, hrhs_cos⟩ := witness_xi3Forcing_bound hI_open hk0_I hε_pos hε_lt hM_sol
    ht0_abs ht0'_abs hk0_eq hσ_eq hkap_abs hs2_abs hk_hi hσ_abs hw0_le2 hw_deriv_bd hu_cd hper
    (fun _ ↦ rfl) huk_eq hu_even
  obtain ⟨hV_bd, hLcos_lo, hLcos_hi⟩ := witness_cos_floquetPencil_bounds hε_pos hε_100 ht0_p hs2_p
    hkap_p hk0_eq hσ_eq hw0_le2 hu₀_eq hVpp'
  have hk_ge1 : 1 ≤ k₀ := by
    have hκ_pos : 0 < κ₀ := by linarith only [(abs_le.mp hkap_p).1]
    rw [hk0_eq]; linarith only [mul_pos (pow_pos hε_pos 2) hκ_pos]
  have hk2_ge1 : 1 ≤ k₀ ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ k₀ ^ 2 := pow_le_pow_left₀ zero_le_one hk_ge1 2
  have hσ_14 : |σ - 2| ≤ 1 / 4 := by
    have he4 : ε₁ ^ 4 ≤ 1 / 100 := by
      calc ε₁ ^ 4 ≤ (1 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε_1000 4
        _ ≤ 1 / 100 := by norm_num
    calc |σ - 2| ≤ 10 * ε₁ ^ 4 := hσ_abs
      _ ≤ 10 * (1 / 100) := by gcongr
      _ ≤ 1 / 4 := by norm_num
  let rhsSP : SmoothPeriodic := floquetPencilCoeff σ k₀ Vpp 0 ξ₃
  have hrhsSP_eq : rhsSP.1 = xi3Forcing σ k₀ û := funext fun z ↦ by
    change (floquetPencilCoeff σ k₀ Vpp 0 ξ₃).1 z = _
    rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z, hξ₃ z]
  have hrhs_bd' : ∀ z, |rhsSP.1 z| ≤ 300 * ε₁ := fun z ↦ by rw [hrhsSP_eq]; exact hrhs_bd z
  have hrhs_cos' : periodicInnerProd Real.cos rhsSP.1 = 0 := by rw [hrhsSP_eq]; exact hrhs_cos
  have hξ₃_pair := witness_xi3_norm_bound hε_pos hε_lt hM_sol hk2_ge1 hσ_14 hV_bd hLcos_lo
    hLcos_hi hsin_ξ₃ hrhs_bd' hrhs_cos' rfl
  have hK_id := witness_scriptK_identity hI_open hk0_I hu_cd hV1 hper hres hVpp hξ₃ hξ₄
  have hK_lo := witness_scriptK_lower_bound hI_open hk0_I hε_pos hε_lt hM_sol ht0_abs hdt_hi
    hdt_lo hk_ge1 hk_hi hσ_abs hw0_le2 hw_deriv_bd hu_cd hper (fun _ ↦ rfl) huk_eq hξ₃_pair
    hK_id
  have hK_pos : 0 < scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 :=
    lt_of_lt_of_le (div_pos one_pos (mul_pos (by norm_num) (pow_pos hε_pos 2))) hK_lo
  have hA3_pos : 0 < actionDeriv3 σ k₀ û :=
    lt_of_lt_of_le (div_pos (by norm_num) (pow_pos hε_pos 2)) hact3
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hI_open k₀ hk0_I
  let δ : ℝ := min r 1
  have hδ_pos : 0 < δ := lt_min hr_pos zero_lt_one
  let Iε : Set ℝ := Set.Ioo (-δ) δ
  let JX : Set ℝ := Set.Ioo (-1) 1
  have hIε_open : IsOpen Iε := isOpen_Ioo
  have h0_Iε : (0 : ℝ) ∈ Iε := ⟨by linarith only [hδ_pos], hδ_pos⟩
  have hJX_open : IsOpen JX := isOpen_Ioo
  have h0_JX : (0 : ℝ) ∈ JX := ⟨by norm_num, by norm_num⟩
  have hhalf_JX : (1 / 2 : ℝ) ∈ JX := ⟨by norm_num, by norm_num⟩
  have hV'1 : V' 1 ≠ 0 := by
    dsimp [V']; rw [witnessVDeriv_apply]
    have he2 : ε₁ ^ 2 ≤ 1 / 1000000 := by
      calc ε₁ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_1000 2
        _ = 1 / 1000000 := by norm_num
    linarith only [he2]
  have hV'''''1 : V''''' 1 ≠ 0 := by
    dsimp [V''''']; rw [witnessVDerivDeriv4_apply]; norm_num
  have hK_eq_term : scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 =
      floquetTerminationCoeff σ k₀ ξ₁ uk ξ₃ ξ₄ :=
    scriptKCoeff_eq_floquetTerminationCoeff hI_open hk0_I hu_cd hper ξ₃ ξ₄
  have hq_conj :
      let q : ℝ → ℝ := fun X ↦ X
      ContDiffOn ℝ ∞ q JX ∧
      (∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) ∧
      codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1) (actionDeriv3 σ k₀ û) q 0 = 0 ∧
      (∃ w₄₀ : SmoothPeriodic, ∀ z,
        taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
          (fun p ↦ multiscaleAnsatz k₀ û q
            (fun z' x' ↦ deriv q x' * ξ₃.1 z')
            (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z')
            (fun z' _ ↦ w₄₀.1 z') ε p.1 p.2) z 0) = 0) ∧
      codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1) (actionDeriv3 σ k₀ û) q
        (1 / 2) ≠ 0 ∧
      (¬ ∃ w₄₁ : SmoothPeriodic, ∀ z,
        taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
          (fun p ↦ multiscaleAnsatz k₀ û q
            (fun z' x' ↦ deriv q x' * ξ₃.1 z')
            (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z')
            (fun z' _ ↦ w₄₁.1 z') ε p.1 p.2) z (1 / 2)) = 0) := by
    intro q
    have hq_cd : ContDiffOn ℝ ∞ q JX := contDiff_id.contDiffOn
    have hq_map : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I := fun ε hε X hX ↦ by
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left, abs_mul]
      have hε_abs : |ε| < r := lt_of_lt_of_le (abs_lt.mpr hε) (min_le_left _ _)
      have hX_abs : |X| ≤ 1 := (abs_lt.mpr hX).le
      calc |ε| * |q X| ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hX_abs (abs_nonneg _)
        _ < r := by linarith only [hε_abs]
    have hq_res0 : codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1)
        (actionDeriv3 σ k₀ û) q 0 = 0 := by
      rw [codim2NormalFormResidual_apply]
      have hid3 : iteratedDeriv 3 q 0 = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          show deriv q = fun _ ↦ (1 : ℝ) from by dsimp [q]; exact deriv_id'',
          show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 1]
        exact deriv_const 0 0
      rw [hid3]
      dsimp [q]; ring
    have hq_solv0 := (order4_jet_solvable_iff_codim2NormalFormResidual hIε_open h0_Iε hI_open
      hJX_open hk0_I hk0_ne hV1 hV2 hV3 hV4 hV4_cd hu_cd hper hres hq_cd hq_map h0_JX hVpp hker
      hξ₁_ne hξ₃ hξ₃k hξ₄ (c₃ := 0)).mpr hq_res0
    have hq_solv0' : ∃ w₄₀ : SmoothPeriodic, ∀ z,
        taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
          (fun p ↦ multiscaleAnsatz k₀ û q
            (fun z' x' ↦ deriv q x' * ξ₃.1 z')
            (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z')
            (fun z' _ ↦ w₄₀.1 z') ε p.1 p.2) z 0) = 0 := by
      obtain ⟨w, hw⟩ := hq_solv0
      exact ⟨w, fun z ↦ by simpa only [zero_mul, add_zero] using hw z⟩
    have hq_res_half : codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1)
        (actionDeriv3 σ k₀ û) q (1 / 2) ≠ 0 := by
      rw [codim2NormalFormResidual_apply]
      have hid1 : deriv q (1 / 2) = 1 := by dsimp [q]; exact congrFun deriv_id'' (1 / 2)
      have hid3 : iteratedDeriv 3 q (1 / 2) = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          show deriv q = fun _ ↦ (1 : ℝ) from by dsimp [q]; exact deriv_id'',
          show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 1]
        exact deriv_const _ 0
      rw [hid1, hid3]
      dsimp [q]; linarith only [hA3_pos]
    have hq_nsolv_half : ¬ ∃ w₄₁ : SmoothPeriodic, ∀ z,
        taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
          (fun p ↦ multiscaleAnsatz k₀ û q
            (fun z' x' ↦ deriv q x' * ξ₃.1 z')
            (fun z' x' ↦ q x' * deriv q x' * ξ₃k.1 z' + iteratedDeriv 2 q x' * ξ₄.1 z')
            (fun z' _ ↦ w₄₁.1 z') ε p.1 p.2) z (1 / 2)) = 0 := by
      have hiff := order4_jet_solvable_iff_codim2NormalFormResidual hIε_open h0_Iε hI_open hJX_open
        hk0_I hk0_ne hV1 hV2 hV3 hV4 hV4_cd hu_cd hper hres hq_cd hq_map hhalf_JX hVpp hker
        hξ₁_ne hξ₃ hξ₃k hξ₄ (c₃ := 0)
      intro h
      apply hq_res_half
      simp only [zero_mul, add_zero] at hiff
      exact hiff.mp h
    exact ⟨hq_cd, hq_map, hq_res0, hq_solv0', hq_res_half, hq_nsolv_half⟩
  have hqc_conj :
      let q_cub : ℝ → ℝ := fun X ↦ X ^ 3
      ContDiffOn ℝ ∞ q_cub JX ∧
      (∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q_cub X ∈ I) ∧
      codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1) (actionDeriv3 σ k₀ û) q_cub
        0 ≠ 0 ∧
      (¬ ∃ w₄₂ : SmoothPeriodic, ∀ z,
        taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q_cub
          (fun p ↦ multiscaleAnsatz k₀ û q_cub
            (fun z' x' ↦ deriv q_cub x' * ξ₃.1 z')
            (fun z' x' ↦ q_cub x' * deriv q_cub x' * ξ₃k.1 z' +
              iteratedDeriv 2 q_cub x' * ξ₄.1 z')
            (fun z' _ ↦ w₄₂.1 z') ε p.1 p.2) z 0) = 0) := by
    intro q_cub
    have hqc_cd : ContDiffOn ℝ ∞ q_cub JX := (contDiff_id.pow 3).contDiffOn
    have hqc_map : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q_cub X ∈ I := fun ε hε X hX ↦ by
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left, abs_mul]
      have hε_abs : |ε| < r := lt_of_lt_of_le (abs_lt.mpr hε) (min_le_left _ _)
      have hX_abs : |X| ≤ 1 := (abs_lt.mpr hX).le
      have hX3 : |q_cub X| ≤ 1 := by
        change |X ^ 3| ≤ 1
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hX_abs
      calc |ε| * |q_cub X| ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hX3 (abs_nonneg _)
        _ < r := by linarith only [hε_abs]
    have hqc_res0 : codim2NormalFormResidual (scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1)
        (actionDeriv3 σ k₀ û) q_cub 0 ≠ 0 := by
      rw [codim2NormalFormResidual_apply]
      have hid3 : iteratedDeriv 3 q_cub 0 = 6 := by
        have hd1 : deriv q_cub = fun x : ℝ ↦ 3 * x ^ 2 := funext fun x ↦ by
          exact ((hasDerivAt_pow 3 x).congr_deriv (by simp)).deriv
        have hd2 : iteratedDeriv 2 q_cub = fun x : ℝ ↦ 6 * x := funext fun x ↦ by
          rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
          exact (((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).congr_deriv (by simp; ring)).deriv
        rw [iteratedDeriv_succ, hd2]
        exact (((hasDerivAt_id (0 : ℝ)).const_mul (6 : ℝ)).congr_deriv (by ring)).deriv
      rw [hid3, show q_cub 0 = 0 from by dsimp [q_cub]; norm_num]
      simp only [sq, mul_zero, zero_mul, zero_add]
      linarith only [hK_pos]
    have hqc_nsolv0 : ¬ ∃ w₄₂ : SmoothPeriodic, ∀ z,
        taylorJetCoeff 4 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q_cub
          (fun p ↦ multiscaleAnsatz k₀ û q_cub
            (fun z' x' ↦ deriv q_cub x' * ξ₃.1 z')
            (fun z' x' ↦ q_cub x' * deriv q_cub x' * ξ₃k.1 z' +
              iteratedDeriv 2 q_cub x' * ξ₄.1 z')
            (fun z' _ ↦ w₄₂.1 z') ε p.1 p.2) z 0) = 0 := by
      have hiff := order4_jet_solvable_iff_floquetTerminationCoeff hIε_open h0_Iε hI_open
        hJX_open hk0_I hk0_ne hV1 hV2 hV3 hV4 hV4_cd hu_cd hper hres hqc_cd hqc_map h0_JX hVpp
        hker hξ₁_ne hξ₃ hξ₃k hξ₄ (c₃ := 0)
      intro h
      apply hqc_res0
      rw [hK_eq_term]
      simp only [zero_mul, add_zero] at hiff
      exact hiff.mp h
    exact ⟨hqc_cd, hqc_map, hqc_res0, hqc_nsolv0⟩
  refine ⟨Iε, I, JX, σ, k₀, V', V'', V''', V'''', V''''', û, Vpp, ξ₃, ξ₃k, ξ₄,
    hIε_open, h0_Iε, hI_open, hJX_open, hk0_I, hk0_ne, h0_JX, hhalf_JX,
    hV1, hV2, hV3, hV4, hV4_cd, hV'1, hV'''''1, hu_cd, hper, hres,
    hact1, hact2, hA3_pos, hVpp, ⟨hI_open, hk0_I, hu_cd, hper, hker, hξ₁_ne, hK_eq_term⟩,
    hξ₃, hξ₃k, hξ₄, hK_pos, hq_conj, hqc_conj⟩

end Papers.arxiv_2602_05680
