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
public import Papers.arxiv_2602_05680.ActionDerivatives
public import Papers.arxiv_2602_05680.CosineWiener
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.WitnessAction
public import Papers.arxiv_2602_05680.WitnessFamily

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Codimension-Two Action Degeneracy (`A_k = A_{kk} = 0`, `A_{kkk} ≠ 0`) for the Witness Family

Constructs a genuine smooth curve `(t(ε), s₂(ε))` near `(1, 6)` solving
`∂_t A_scaled = ∂_t² A_scaled = 0` via the 2D implicit function theorem, then for all sufficiently
small `ε₁ > 0` inverts `t ↦ 1 + ε₁² κ(ε₁, t, s₂(ε₁))` to produce an open interval `I ∋ k₀` and
smooth `2π`-periodic family `û : ℝ → ℝ → ℝ` solving `rescaledFourthOrderResidual = 0` on
`I ×ˢ Set.univ` with `A_k(k₀) = 0`, `A_{kk}(k₀) = 0`, and `6 / ε₁² ≤ A_{kkk}(k₀)`.

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

section WitnessDegeneracy

private noncomputable def partialT (g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ g p (0, 1, 0)

private noncomputable def partialS (g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ g p (0, 0, 1)

private noncomputable def witnessA (p : ℝ × ℝ × ℝ) : ℝ :=
  witnessActionScaled p.1 p.2.1 p.2.2 (witnessKap p.1 p.2.1 p.2.2)
    (witnessWPerp p.1 p.2.1 p.2.2)

private lemma contDiffAt_partialT {g : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hg : ContDiffAt ℝ ∞ g p) : ContDiffAt ℝ ∞ (partialT g) p :=
  (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

private lemma contDiffAt_partialS {g : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hg : ContDiffAt ℝ ∞ g p) : ContDiffAt ℝ ∞ (partialS g) p :=
  (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

private lemma contDiffAt_witnessKap :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ witnessKap p.1 p.2.1 p.2.2) (0, 1, 6) := by
  rw [witnessKap_fn]
  exact contDiffAt_fst.comp (0, 1, 6) contDiffAt_witnessSol

private lemma contDiffAt_witnessA : ContDiffAt ℝ ∞ witnessA (0, 1, 6) := by
  have hsol : ContDiffAt ℝ ∞ witnessSol (0, 1, 6) := contDiffAt_witnessSol
  have hfn : witnessA =
      (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
        witnessActionScaled p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) ∘
      fun p : ℝ × ℝ × ℝ ↦ (p, witnessSol p) :=
    funext fun p ↦ by simp [witnessA, witnessKap_apply, witnessWPerp_apply]
  rw [hfn]
  exact (contDiff_witnessActionScaled.contDiffAt
    (x := ((0, 1, 6), witnessSol (0, 1, 6)))).comp (0, 1, 6) (contDiffAt_id.prodMk hsol)

private lemma partialT_eq_slice0 {g : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (0, q)) :
    partialT g (0, q) = fderiv ℝ (fun r : ℝ × ℝ ↦ g (0, r.1, r.2)) q (1, 0) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hfd : HasFDerivAt (fun r : ℝ × ℝ ↦ g (0, r.1, r.2))
      (fderiv ℝ g (0, q) ∘L L) q :=
    hg.hasFDerivAt.comp q L.hasFDerivAt
  rw [hfd.fderiv]
  rfl

private lemma partialS_eq_slice0 {g : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (0, q)) :
    partialS g (0, q) = fderiv ℝ (fun r : ℝ × ℝ ↦ g (0, r.1, r.2)) q (0, 1) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hfd : HasFDerivAt (fun r : ℝ × ℝ ↦ g (0, r.1, r.2))
      (fderiv ℝ g (0, q) ∘L L) q :=
    hg.hasFDerivAt.comp q L.hasFDerivAt
  rw [hfd.fderiv]
  rfl

private lemma witnessNL_t_e1Cos (t : ℝ) :
    witnessNL t e1Cos =
      (16 * t ^ 2 - 6 * t ^ 4) • basisCos 1 +
        ((64 / 3 : ℝ) * t ^ 2 - 12 * t ^ 4) • basisCos 3 +
        (-(48 / 5 : ℝ) * t ^ 4) • basisCos 5 := by
  apply evalCos_injective
  ext z
  rw [evalCos_witnessNL, evalCos_e1Cos, evalCos_add, evalCos_add, evalCos_smul, evalCos_smul,
    evalCos_smul, evalCos_basisCos, evalCos_basisCos, evalCos_basisCos]
  have hc3 : Real.cos (3 * z) = 4 * Real.cos z ^ 3 - 3 * Real.cos z := Real.cos_three_mul z
  have hc5 : Real.cos (5 * z) =
      16 * Real.cos z ^ 5 - 20 * Real.cos z ^ 3 + 5 * Real.cos z := by
    have hs : Real.sin z ^ 2 = 1 - Real.cos z ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq z]
    rw [show (5 : ℝ) * z = 3 * z + 2 * z by ring, Real.cos_add, hc3, Real.cos_two_mul,
      Real.sin_three_mul, Real.sin_two_mul]
    calc
      (4 * Real.cos z ^ 3 - 3 * Real.cos z) * (2 * Real.cos z ^ 2 - 1) -
          (3 * Real.sin z - 4 * Real.sin z ^ 3) * (2 * Real.sin z * Real.cos z)
          = (4 * Real.cos z ^ 3 - 3 * Real.cos z) * (2 * Real.cos z ^ 2 - 1) -
              (6 * Real.sin z ^ 2 - 8 * (Real.sin z ^ 2) ^ 2) * Real.cos z := by ring
      _ = (4 * Real.cos z ^ 3 - 3 * Real.cos z) * (2 * Real.cos z ^ 2 - 1) -
              (6 * (1 - Real.cos z ^ 2) - 8 * (1 - Real.cos z ^ 2) ^ 2) * Real.cos z := by
          rw [hs]
      _ = 16 * Real.cos z ^ 5 - 20 * Real.cos z ^ 3 + 5 * Real.cos z := by ring
  simp only [Nat.cast_one, Nat.cast_ofNat]
  rw [hc3, hc5]
  norm_num; ring

private noncomputable def baseRad (q : ℝ × ℝ) : ℝ :=
  q.2 - 8 * q.1 ^ 2 + 3 * q.1 ^ 4

private noncomputable def baseP1 (q : ℝ × ℝ) : ℝ :=
  -2 * q.1 * q.2 + 24 * q.1 ^ 3 - 12 * q.1 ^ 5

private noncomputable def baseP2 (q : ℝ × ℝ) : ℝ :=
  (-2 * q.2 + 72 * q.1 ^ 2 - 60 * q.1 ^ 4) * baseRad q -
    baseP1 q * (-8 * q.1 + 6 * q.1 ^ 3)

private noncomputable def baseA0 (q : ℝ × ℝ) : ℝ :=
  -(q.1 ^ 2) * Real.sqrt (baseRad q)

private noncomputable def baseA1 (q : ℝ × ℝ) : ℝ :=
  baseP1 q / Real.sqrt (baseRad q)

private noncomputable def baseA2 (q : ℝ × ℝ) : ℝ :=
  baseP2 q / (Real.sqrt (baseRad q) * baseRad q)

private lemma baseRad_base : baseRad (1, 6) = 1 := by simp [baseRad]; norm_num
private lemma baseP1_base : baseP1 (1, 6) = 0 := by simp [baseP1]; norm_num
private lemma baseP2_base : baseP2 (1, 6) = 0 := by simp [baseP2, baseRad, baseP1]; norm_num

private lemma eventually_slice0_kap_and_A :
    (∀ᶠ q : ℝ × ℝ in 𝓝 (1, 6),
      witnessKap 0 q.1 q.2 = (1 / 2 : ℝ) * Real.sqrt (baseRad q)) ∧
    (∀ᶠ q : ℝ × ℝ in 𝓝 (1, 6), witnessA (0, q.1, q.2) = baseA0 q) := by
  have hcont_embed : Continuous (fun q : ℝ × ℝ ↦ ((0 : ℝ), q)) :=
    continuous_const.prodMk continuous_id
  have htend : Tendsto (fun q : ℝ × ℝ ↦ ((0 : ℝ), q)) (𝓝 (1, 6)) (𝓝 (0, 1, 6)) :=
    hcont_embed.continuousAt.tendsto
  have hmap : ∀ᶠ q : ℝ × ℝ in 𝓝 (1, 6),
      witnessMap ((0, q.1, q.2), witnessSol (0, q.1, q.2)) = (0, 0) :=
    htend.eventually eventually_witnessMap_eq_zero
  have hkap_cont : ContinuousAt (fun q : ℝ × ℝ ↦ witnessKap 0 q.1 q.2) (1, 6) :=
    (contDiffAt_witnessKap.continuousAt).comp_of_eq hcont_embed.continuousAt rfl
  have hkap_pos : ∀ᶠ q : ℝ × ℝ in 𝓝 (1, 6), 0 < witnessKap 0 q.1 q.2 := by
    have hmem : Ioi (0 : ℝ) ∈ 𝓝 (witnessKap 0 1 6) := by
      rw [witnessKap_base]; exact isOpen_Ioi.mem_nhds (by norm_num)
    exact hkap_cont.preimage_mem_nhds hmem
  have hrad_cont : Continuous baseRad := by
    unfold baseRad; fun_prop
  have hrad_pos : ∀ᶠ q : ℝ × ℝ in 𝓝 (1, 6), 0 < baseRad q := by
    have hmem : Ioi (0 : ℝ) ∈ 𝓝 (baseRad (1, 6)) := by
      rw [baseRad_base]; exact isOpen_Ioi.mem_nhds (by norm_num)
    exact hrad_cont.continuousAt.preimage_mem_nhds hmem
  have hkap_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 (1, 6),
      witnessKap 0 q.1 q.2 = (1 / 2 : ℝ) * Real.sqrt (baseRad q) := by
    filter_upwards [hmap, hkap_pos, hrad_pos] with q hmq hkp hrp
    have hF1 : (witnessMap ((0, q.1, q.2), witnessSol (0, q.1, q.2))).1 = 0 :=
      congrArg Prod.fst hmq
    rw [witnessMap_apply_fst, ← witnessKap_apply, ← witnessWPerp_apply] at hF1
    have hF1' : witnessKap 0 q.1 q.2 ^ 2 * 4 - q.2 +
        (1 / 2 : ℝ) * (witnessNL q.1 e1Cos) 1 = 0 := by
      simpa [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        show (2 : ℝ) ^ 2 = 4 by norm_num] using hF1
    have hnl1 : (witnessNL q.1 e1Cos) 1 = 16 * q.1 ^ 2 - 6 * q.1 ^ 4 := by
      rw [witnessNL_t_e1Cos]
      change (16 * q.1 ^ 2 - 6 * q.1 ^ 4) * basisCos 1 1 +
          ((64 / 3 : ℝ) * q.1 ^ 2 - 12 * q.1 ^ 4) * basisCos 3 1 +
          (-(48 / 5 : ℝ) * q.1 ^ 4) * basisCos 5 1 = 16 * q.1 ^ 2 - 6 * q.1 ^ 4
      simp
    rw [hnl1] at hF1'
    have hsq : (2 * witnessKap 0 q.1 q.2) ^ 2 = baseRad q := by
      unfold baseRad; linarith
    have h2 : 2 * witnessKap 0 q.1 q.2 = Real.sqrt (baseRad q) := by
      rw [← hsq, Real.sqrt_sq (by linarith)]
    linarith
  refine ⟨hkap_eq, ?_⟩
  filter_upwards [hkap_eq] with q hkq
  change witnessActionScaled 0 q.1 q.2 (witnessKap 0 q.1 q.2) (witnessWPerp 0 q.1 q.2) =
    -(q.1 ^ 2) * Real.sqrt (baseRad q)
  rw [witnessActionScaled_apply, hkq]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_pow (by norm_num : 6 ≠ 0), zero_mul, add_zero, mul_one]
  ring

private lemma hasFDerivAt_baseRad (q : ℝ × ℝ) :
    HasFDerivAt baseRad
      ((-16 * q.1 + 12 * q.1 ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hf : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun r : ℝ × ℝ ↦ r.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt (fun r : ℝ × ℝ ↦ 8 * r.1 ^ 2)
      ((16 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    refine ((hf.pow 2).const_mul (8 : ℝ)).congr_fderiv ?_
    ext
    · simp [smul_eq_mul]; ring
    · simp
  have h2 : HasFDerivAt (fun r : ℝ × ℝ ↦ 3 * r.1 ^ 4)
      ((12 * q.1 ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    refine ((hf.pow 4).const_mul (3 : ℝ)).congr_fderiv ?_
    ext
    · simp [smul_eq_mul]; ring
    · simp
  have hfn : baseRad = fun r : ℝ × ℝ ↦ r.2 - 8 * r.1 ^ 2 + 3 * r.1 ^ 4 := rfl
  rw [hfn]
  refine ((hs.sub h1).add h2).congr_fderiv ?_
  ext <;> simp [smul_eq_mul]

private lemma hasFDerivAt_baseA0 {q : ℝ × ℝ} (hr : 0 < baseRad q) :
    HasFDerivAt baseA0
      (baseA1 q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(q.1 ^ 2 / (2 * Real.sqrt (baseRad q)))) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hR := hasFDerivAt_baseRad q
  have hrt := hR.sqrt hr.ne'
  have hsq : HasFDerivAt (fun r : ℝ × ℝ ↦ -(r.1 ^ 2))
      ((-2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).pow 2).neg).congr_fderiv ?_
    ext <;> simp
  have hmul := hsq.mul hrt
  have hsqrt_ne : Real.sqrt (baseRad q) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  refine hmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  change -(q.1 ^ 2) * (1 / (2 * Real.sqrt (baseRad q)) * ((-16 * q.1 + 12 * q.1 ^ 3) * a + b)) +
      Real.sqrt (baseRad q) * (-2 * q.1 * a) =
    baseA1 q * a + -(q.1 ^ 2 / (2 * Real.sqrt (baseRad q))) * b
  rw [baseA1, baseP1]
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt hr.le, baseRad]
  ring

private lemma differentiableAt_baseP1 (q : ℝ × ℝ) : DifferentiableAt ℝ baseP1 q := by
  unfold baseP1
  exact (((differentiableAt_const (-2 : ℝ)).fun_mul differentiableAt_fst).fun_mul
    differentiableAt_snd).fun_add
    ((differentiableAt_const (24 : ℝ)).fun_mul (differentiableAt_fst.pow 3)) |>.fun_sub
    ((differentiableAt_const (12 : ℝ)).fun_mul (differentiableAt_fst.pow 5))

private lemma hasFDerivAt_baseA1_fst {q : ℝ × ℝ} (hr : 0 < baseRad q) :
    fderiv ℝ baseA1 q (1, 0) = baseA2 q := by
  have hr_deriv : HasDerivAt (fun t ↦ Real.sqrt (baseRad (t, q.2)))
      ((-16 * q.1 + 12 * q.1 ^ 3) / (2 * Real.sqrt (baseRad q))) q.1 := by
    have hR : HasDerivAt (fun t ↦ baseRad (t, q.2)) (-16 * q.1 + 12 * q.1 ^ 3) q.1 := by
      have hfn : (fun t ↦ baseRad (t, q.2)) = fun t : ℝ ↦ q.2 - 8 * t ^ 2 + 3 * t ^ 4 := rfl
      rw [hfn]
      have ht1 := ((hasDerivAt_pow 2 q.1).const_mul (8 : ℝ)).const_sub q.2
      have ht2 := (hasDerivAt_pow 4 q.1).const_mul (3 : ℝ)
      convert ht1.add ht2 using 1
      ring
    exact hR.sqrt hr.ne'
  have hp1_deriv : HasDerivAt (fun t ↦ baseP1 (t, q.2))
      (-2 * q.2 + 72 * q.1 ^ 2 - 60 * q.1 ^ 4) q.1 := by
    have hfn : (fun t ↦ baseP1 (t, q.2)) =
        fun t : ℝ ↦ (-2 * q.2) * t + 24 * t ^ 3 - 12 * t ^ 5 := funext fun t ↦ by
      dsimp [baseP1]; ring
    rw [hfn]
    have ht1 : HasDerivAt (fun t : ℝ ↦ (-2 * q.2) * t) (-2 * q.2) q.1 := by
      simpa using (hasDerivAt_id q.1).const_mul (-2 * q.2)
    have ht2 := (hasDerivAt_pow 3 q.1).const_mul (24 : ℝ)
    have ht3 := (hasDerivAt_pow 5 q.1).const_mul (12 : ℝ)
    have hsum : HasDerivAt (fun t : ℝ ↦ (-2 * q.2) * t + 24 * t ^ 3 - 12 * t ^ 5)
        ((-2 * q.2) + 24 * (↑3 * q.1 ^ (3 - 1)) - 12 * (↑5 * q.1 ^ (5 - 1))) q.1 :=
      (ht1.add ht2).sub ht3
    refine hsum.congr_deriv ?_
    norm_num; ring
  have hsqrt_ne : Real.sqrt (baseRad q) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hdiv := hp1_deriv.div hr_deriv hsqrt_ne
  have hdiff_rad : DifferentiableAt ℝ baseRad q := (hasFDerivAt_baseRad q).differentiableAt
  have hdiff_rt : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ Real.sqrt (baseRad r)) q :=
    hdiff_rad.sqrt hr.ne'
  have hdiff_p1 : DifferentiableAt ℝ baseP1 q := differentiableAt_baseP1 q
  have hdiff_a1 : DifferentiableAt ℝ baseA1 q := by
    rw [show baseA1 = fun r ↦ baseP1 r * (Real.sqrt (baseRad r))⁻¹ from
      funext fun r ↦ div_eq_mul_inv _ _]
    exact hdiff_p1.fun_mul (hdiff_rt.fun_inv hsqrt_ne)
  have hslice : HasDerivAt (fun t ↦ baseA1 (t, q.2)) (fderiv ℝ baseA1 q (1, 0)) q.1 := by
    have hL : HasDerivAt (fun t : ℝ ↦ (t, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact hdiff_a1.hasFDerivAt.comp_hasDerivAt q.1 hL
  have hval := hslice.unique hdiv
  rw [hval, baseA2, baseP2]
  have hsq_rt : Real.sqrt (baseRad q) ^ 2 = baseRad q := Real.sq_sqrt hr.le
  field_simp [hsqrt_ne]
  rw [show Real.sqrt (baseRad q) ^ 2 = baseRad q from hsq_rt]
  ring

private lemma baseA1_snd_base : fderiv ℝ baseA1 (1, 6) (0, 1) = -2 := by
  have hrad_pos : 0 < baseRad (1, 6) := by rw [baseRad_base]; norm_num
  have hsqrt_ne : Real.sqrt (baseRad (1, 6)) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hdiff_rad : DifferentiableAt ℝ baseRad (1, 6) :=
    (hasFDerivAt_baseRad (1, 6)).differentiableAt
  have hdiff_rt : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ Real.sqrt (baseRad r)) (1, 6) :=
    hdiff_rad.sqrt hrad_pos.ne'
  have hdiff_p1 : DifferentiableAt ℝ baseP1 (1, 6) := differentiableAt_baseP1 (1, 6)
  have hdiff_a1 : DifferentiableAt ℝ baseA1 (1, 6) := by
    rw [show baseA1 = fun r ↦ baseP1 r * (Real.sqrt (baseRad r))⁻¹ from
      funext fun r ↦ div_eq_mul_inv _ _]
    exact hdiff_p1.fun_mul (hdiff_rt.fun_inv hsqrt_ne)
  have hslice : HasDerivAt (fun s ↦ baseA1 (1, s)) (fderiv ℝ baseA1 (1, 6) (0, 1)) 6 := by
    have hL : HasDerivAt (fun s : ℝ ↦ ((1 : ℝ), s)) (0, 1) 6 :=
      (hasDerivAt_const (6 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id 6)
    exact hdiff_a1.hasFDerivAt.comp_hasDerivAt 6 hL
  have hp1_s : HasDerivAt (fun s ↦ baseP1 (1, s)) (-2) 6 := by
    have hfn : (fun s ↦ baseP1 (1, s)) =
        fun s : ℝ ↦ (-2 : ℝ) * s + 12 := funext fun s ↦ by
      dsimp [baseP1]; ring
    rw [hfn]
    refine (((hasDerivAt_id (6 : ℝ)).const_mul (-2 : ℝ)).add_const (12 : ℝ)).congr_deriv ?_
    ring
  have hrt_s : HasDerivAt (fun s ↦ Real.sqrt (baseRad (1, s)))
      (1 / (2 * Real.sqrt (baseRad (1, 6)))) 6 := by
    have hR : HasDerivAt (fun s ↦ baseRad (1, s)) 1 6 := by
      have hfn : (fun s ↦ baseRad (1, s)) = fun s : ℝ ↦ s - 5 := funext fun s ↦ by
        dsimp [baseRad]; ring
      rw [hfn]
      exact (hasDerivAt_id (6 : ℝ)).sub_const (5 : ℝ)
    exact hR.sqrt hrad_pos.ne'
  have hdiv := hp1_s.div hrt_s hsqrt_ne
  rw [hslice.unique hdiv, baseP1_base, baseRad_base, Real.sqrt_one]
  norm_num

private lemma baseA2_derivs_base :
    fderiv ℝ baseA2 (1, 6) (1, 0) = -96 ∧ fderiv ℝ baseA2 (1, 6) (0, 1) = -6 := by
  have hrad_pos : 0 < baseRad (1, 6) := by rw [baseRad_base]; norm_num
  have hsqrt_ne : Real.sqrt (baseRad (1, 6)) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hden_ne : Real.sqrt (baseRad (1, 6)) * baseRad (1, 6) ≠ 0 :=
    mul_ne_zero hsqrt_ne hrad_pos.ne'
  have hdiff_rad : DifferentiableAt ℝ baseRad (1, 6) :=
    (hasFDerivAt_baseRad (1, 6)).differentiableAt
  have hdiff_rt : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ Real.sqrt (baseRad r)) (1, 6) :=
    hdiff_rad.sqrt hrad_pos.ne'
  have hdiff_p1 : DifferentiableAt ℝ baseP1 (1, 6) := differentiableAt_baseP1 (1, 6)
  have hdiff_p2 : DifferentiableAt ℝ baseP2 (1, 6) := by
    unfold baseP2
    have hcoeff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ -2 * q.2 + 72 * q.1 ^ 2 - 60 * q.1 ^ 4)
        (1, 6) :=
      (((differentiableAt_const (-2 : ℝ)).fun_mul differentiableAt_snd).fun_add
        ((differentiableAt_const (72 : ℝ)).fun_mul (differentiableAt_fst.pow 2))).fun_sub
        ((differentiableAt_const (60 : ℝ)).fun_mul (differentiableAt_fst.pow 4))
    have hpoly : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ -8 * q.1 + 6 * q.1 ^ 3) (1, 6) :=
      ((differentiableAt_const (-8 : ℝ)).fun_mul differentiableAt_fst).fun_add
        ((differentiableAt_const (6 : ℝ)).fun_mul (differentiableAt_fst.pow 3))
    exact (hcoeff.fun_mul hdiff_rad).fun_sub (hdiff_p1.fun_mul hpoly)
  have hdiff_a2 : DifferentiableAt ℝ baseA2 (1, 6) := by
    rw [show baseA2 = fun r ↦ baseP2 r * (Real.sqrt (baseRad r) * baseRad r)⁻¹ from
      funext fun r ↦ div_eq_mul_inv _ _]
    exact hdiff_p2.fun_mul ((hdiff_rt.fun_mul hdiff_rad).fun_inv hden_ne)
  constructor
  · have hslice : HasDerivAt (fun t ↦ baseA2 (t, 6)) (fderiv ℝ baseA2 (1, 6) (1, 0)) 1 := by
      have hL : HasDerivAt (fun t : ℝ ↦ (t, (6 : ℝ))) (1, 0) 1 :=
        (hasDerivAt_id (1 : ℝ)).prodMk (hasDerivAt_const (1 : ℝ) (6 : ℝ))
      exact hdiff_a2.hasFDerivAt.comp_hasDerivAt 1 hL
    have hR : HasDerivAt (fun t ↦ baseRad (t, 6)) (-4 : ℝ) (1 : ℝ) := by
      have hfn : (fun t ↦ baseRad (t, 6)) = fun t : ℝ ↦ 6 - 8 * t ^ 2 + 3 * t ^ 4 := rfl
      rw [hfn]
      have hd := (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (8 : ℝ)).const_sub (6 : ℝ)).add
        ((hasDerivAt_pow 4 (1 : ℝ)).const_mul (3 : ℝ))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have hrt : HasDerivAt (fun t ↦ Real.sqrt (baseRad (t, 6))) (-2 : ℝ) (1 : ℝ) := by
      refine (hR.sqrt hrad_pos.ne').congr_deriv ?_
      rw [baseRad_base, Real.sqrt_one]; norm_num
    have hp1 : HasDerivAt (fun t ↦ baseP1 (t, 6)) (0 : ℝ) (1 : ℝ) := by
      have hfn : (fun t ↦ baseP1 (t, 6)) =
          fun t : ℝ ↦ (-12 : ℝ) * t + 24 * t ^ 3 - 12 * t ^ 5 := funext fun t ↦ by
        dsimp [baseP1]; ring
      rw [hfn]
      have hd := (((hasDerivAt_id (1 : ℝ)).const_mul (-12 : ℝ)).add
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (24 : ℝ))).sub
        ((hasDerivAt_pow 5 (1 : ℝ)).const_mul (12 : ℝ))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have hcoeff : HasDerivAt (fun t : ℝ ↦ -2 * (6 : ℝ) + 72 * t ^ 2 - 60 * t ^ 4)
        (-96 : ℝ) (1 : ℝ) := by
      have hd := (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (72 : ℝ)).const_add (-2 * (6 : ℝ))).sub
        ((hasDerivAt_pow 4 (1 : ℝ)).const_mul (60 : ℝ))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have hpoly : HasDerivAt (fun t : ℝ ↦ -8 * t + 6 * t ^ 3) (10 : ℝ) (1 : ℝ) := by
      have hd := ((hasDerivAt_id (1 : ℝ)).const_mul (-8 : ℝ)).add
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (6 : ℝ))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have hfn_p2 : (fun t ↦ baseP2 (t, 6)) =
        (fun t ↦ (-2 * (6 : ℝ) + 72 * t ^ 2 - 60 * t ^ 4) * baseRad (t, 6) -
          baseP1 (t, 6) * (-8 * t + 6 * t ^ 3)) := rfl
    have hp2 : HasDerivAt (fun t ↦ baseP2 (t, 6)) (-96 : ℝ) (1 : ℝ) := by
      rw [hfn_p2]
      refine ((hcoeff.mul hR).sub (hp1.mul hpoly)).congr_deriv ?_
      rw [baseRad_base, baseP1_base]; norm_num
    have hdiv : HasDerivAt (fun t ↦ baseA2 (t, 6))
        ((-96 * (Real.sqrt (baseRad (1, 6)) * baseRad (1, 6)) -
          baseP2 (1, 6) * (-2 * baseRad (1, 6) + Real.sqrt (baseRad (1, 6)) * (-4))) /
          (Real.sqrt (baseRad (1, 6)) * baseRad (1, 6)) ^ 2) 1 :=
      hp2.div (hrt.mul hR) hden_ne
    have hval := hslice.unique hdiv
    rw [hval, baseP2_base, baseRad_base, Real.sqrt_one]
    norm_num
  · have hslice : HasDerivAt (fun s ↦ baseA2 (1, s)) (fderiv ℝ baseA2 (1, 6) (0, 1)) 6 := by
      have hL : HasDerivAt (fun s : ℝ ↦ ((1 : ℝ), s)) (0, 1) 6 :=
        (hasDerivAt_const (6 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id (6 : ℝ))
      exact hdiff_a2.hasFDerivAt.comp_hasDerivAt 6 hL
    have hR : HasDerivAt (fun s ↦ baseRad (1, s)) 1 6 := by
      have hfn : (fun s ↦ baseRad (1, s)) = fun s : ℝ ↦ s - 5 := funext fun s ↦ by
        dsimp [baseRad]; ring
      rw [hfn]
      exact (hasDerivAt_id 6).sub_const 5
    have hrt : HasDerivAt (fun s ↦ Real.sqrt (baseRad (1, s))) (1 / 2) 6 := by
      refine (hR.sqrt hrad_pos.ne').congr_deriv ?_
      rw [baseRad_base, Real.sqrt_one]; norm_num
    have hp2 : HasDerivAt (fun s ↦ baseP2 (1, s)) (-6) 6 := by
      have hfn : (fun s ↦ baseP2 (1, s)) =
          fun s : ℝ ↦ (-2 : ℝ) * s ^ 2 + 18 * s - 36 := funext fun s ↦ by
        dsimp [baseP2, baseRad, baseP1]; ring
      rw [hfn]
      have hd := (((hasDerivAt_pow 2 6).const_mul (-2 : ℝ)).add
        ((hasDerivAt_id 6).const_mul (18 : ℝ))).sub_const (36 : ℝ)
      refine hd.congr_deriv ?_
      norm_num
    have hdiv : HasDerivAt (fun s ↦ baseA2 (1, s))
        ((-6 * (Real.sqrt (baseRad (1, 6)) * baseRad (1, 6)) -
          baseP2 (1, 6) * (1 / 2 * baseRad (1, 6) + Real.sqrt (baseRad (1, 6)) * 1)) /
          (Real.sqrt (baseRad (1, 6)) * baseRad (1, 6)) ^ 2) 6 :=
      hp2.div (hrt.mul hR) hden_ne
    have hval := hslice.unique hdiv
    rw [hval, baseP2_base, baseRad_base, Real.sqrt_one]
    norm_num

private lemma witnessA_and_kap_base_derivs :
    partialT witnessA (0, 1, 6) = 0 ∧
    partialT (partialT witnessA) (0, 1, 6) = 0 ∧
    partialT (partialT (partialT witnessA)) (0, 1, 6) = -96 ∧
    partialS (partialT witnessA) (0, 1, 6) = -2 ∧
    partialS (partialT (partialT witnessA)) (0, 1, 6) = -6 ∧
    partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (0, 1, 6) = -1 := by
  have hA_cd : ContDiffAt ℝ 4 witnessA (0, 1, 6) := contDiffAt_witnessA.of_le (by simp)
  have hA_ev : ∀ᶠ p in 𝓝 (0, 1, 6), ContDiffAt ℝ 4 witnessA p :=
    hA_cd.eventually (by simp)
  have hT_ev : ∀ᶠ p in 𝓝 (0, 1, 6), DifferentiableAt ℝ (partialT witnessA) p := by
    have hT_cd : ContDiffAt ℝ 3 (partialT witnessA) (0, 1, 6) :=
      (contDiffAt_partialT contDiffAt_witnessA).of_le (by simp)
    filter_upwards [hT_cd.eventually (by simp)] with p hp
    exact hp.differentiableAt (by simp)
  have hTT_ev : ∀ᶠ p in 𝓝 (0, 1, 6), DifferentiableAt ℝ (partialT (partialT witnessA)) p := by
    have hTT_cd : ContDiffAt ℝ 2 (partialT (partialT witnessA)) (0, 1, 6) :=
      (contDiffAt_partialT (contDiffAt_partialT contDiffAt_witnessA)).of_le (by simp)
    filter_upwards [hTT_cd.eventually (by simp)] with p hp
    exact hp.differentiableAt (by simp)
  have hcont_embed : Continuous (fun q : ℝ × ℝ ↦ ((0 : ℝ), q)) :=
    continuous_const.prodMk continuous_id
  have htend : Tendsto (fun q : ℝ × ℝ ↦ ((0 : ℝ), q)) (𝓝 (1, 6)) (𝓝 (0, 1, 6)) :=
    hcont_embed.continuousAt.tendsto
  have hrad_cont : Continuous baseRad := by unfold baseRad; fun_prop
  have hrad_pos : ∀ᶠ q : ℝ × ℝ in 𝓝 (1, 6), 0 < baseRad q := by
    have hmem : Ioi (0 : ℝ) ∈ 𝓝 (baseRad (1, 6)) := by
      rw [baseRad_base]; exact isOpen_Ioi.mem_nhds (by norm_num)
    exact hrad_cont.continuousAt.preimage_mem_nhds hmem
  have hdiffA_q : ∀ᶠ q in 𝓝 (1, 6), DifferentiableAt ℝ witnessA (0, q) := by
    filter_upwards [htend.eventually hA_ev] with q hq
    exact hq.differentiableAt (by simp)
  have hdiffT_q : ∀ᶠ q in 𝓝 (1, 6), DifferentiableAt ℝ (partialT witnessA) (0, q) :=
    htend.eventually hT_ev
  have hdiffTT_q : DifferentiableAt ℝ (partialT (partialT witnessA)) (0, 1, 6) :=
    ((contDiffAt_partialT (contDiffAt_partialT contDiffAt_witnessA)).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by simp)
  have hslice_T : (fun q : ℝ × ℝ ↦ partialT witnessA (0, q)) =ᶠ[𝓝 (1, 6)] baseA1 := by
    have hslice0_ev := eventually_slice0_kap_and_A.2
    filter_upwards [hdiffA_q, hrad_pos, hslice0_ev.eventually_nhds] with q hd hr h0
    rw [partialT_eq_slice0 hd, Filter.EventuallyEq.fderiv_eq h0, (hasFDerivAt_baseA0 hr).fderiv]
    simp
  have hslice_TT : (fun q : ℝ × ℝ ↦ partialT (partialT witnessA) (0, q)) =ᶠ[𝓝 (1, 6)]
      baseA2 := by
    filter_upwards [hdiffT_q, hrad_pos, hslice_T.eventually_nhds] with q hd hr h1
    rw [partialT_eq_slice0 hd, Filter.EventuallyEq.fderiv_eq h1, hasFDerivAt_baseA1_fst hr]
  have h10 : partialT witnessA (0, 1, 6) = 0 := by
    rw [hslice_T.eq_of_nhds, baseA1, baseP1_base, zero_div]
  have h20 : partialT (partialT witnessA) (0, 1, 6) = 0 := by
    rw [hslice_TT.eq_of_nhds, baseA2, baseP2_base, zero_div]
  have h30 : partialT (partialT (partialT witnessA)) (0, 1, 6) = -96 := by
    rw [partialT_eq_slice0 hdiffTT_q, Filter.EventuallyEq.fderiv_eq hslice_TT,
      baseA2_derivs_base.1]
  have hS1 : partialS (partialT witnessA) (0, 1, 6) = -2 := by
    have hd : DifferentiableAt ℝ (partialT witnessA) (0, 1, 6) :=
      ((contDiffAt_partialT contDiffAt_witnessA).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by simp)
    rw [partialS_eq_slice0 hd, Filter.EventuallyEq.fderiv_eq hslice_T, baseA1_snd_base]
  have hS2 : partialS (partialT (partialT witnessA)) (0, 1, 6) = -6 := by
    rw [partialS_eq_slice0 hdiffTT_q, Filter.EventuallyEq.fderiv_eq hslice_TT,
      baseA2_derivs_base.2]
  have hkap_T : partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (0, 1, 6) = -1 := by
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ witnessKap p.1 p.2.1 p.2.2) (0, 1, 6) :=
      contDiffAt_witnessKap.differentiableAt (by simp)
    rw [partialT_eq_slice0 hd, Filter.EventuallyEq.fderiv_eq eventually_slice0_kap_and_A.1]
    have hR := hasFDerivAt_baseRad (1, 6)
    have hrt := (hR.sqrt (by rw [baseRad_base]; norm_num)).const_mul (1 / 2 : ℝ)
    rw [hrt.fderiv]
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one,
      add_zero, baseRad_base]
    norm_num
  exact ⟨h10, h20, h30, hS1, hS2, hkap_T⟩

private noncomputable def degenMap : ℝ × (ℝ × ℝ) → ℝ × ℝ :=
  fun p ↦ (partialT witnessA (p.1, p.2.1, p.2.2),
    partialT (partialT witnessA) (p.1, p.2.1, p.2.2))

private lemma contDiffAt_degenMap : ContDiffAt ℝ ∞ degenMap (0, (1, 6)) := by
  have h1 : ContDiffAt ℝ ∞ (partialT witnessA) (0, 1, 6) :=
    contDiffAt_partialT contDiffAt_witnessA
  have h2 : ContDiffAt ℝ ∞ (partialT (partialT witnessA)) (0, 1, 6) :=
    contDiffAt_partialT (contDiffAt_partialT contDiffAt_witnessA)
  let e : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have he1 : (fun p : ℝ × (ℝ × ℝ) ↦ partialT witnessA (p.1, p.2.1, p.2.2)) =
      (partialT witnessA) ∘ e := rfl
  have he2 : (fun p : ℝ × (ℝ × ℝ) ↦ partialT (partialT witnessA) (p.1, p.2.1, p.2.2)) =
      (partialT (partialT witnessA)) ∘ e := rfl
  exact (h1.comp (0, (1, 6)) e.contDiff.contDiffAt).prodMk
    (h2.comp (0, (1, 6)) e.contDiff.contDiffAt)

private lemma degenMap_base : degenMap (0, (1, 6)) = (0, 0) := by
  simp [degenMap, witnessA_and_kap_base_derivs.1, witnessA_and_kap_base_derivs.2.1]

private lemma degenMap_fderiv_inr_isInvertible :
    (fderiv ℝ degenMap (0, (1, 6)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
  have hdiff : DifferentiableAt ℝ degenMap (0, (1, 6)) :=
    contDiffAt_degenMap.differentiableAt (by simp)
  have hfd : HasFDerivAt (fun ts : ℝ × ℝ ↦ degenMap (0, ts))
      (fderiv ℝ degenMap (0, (1, 6)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (1, 6) :=
    hdiff.hasFDerivAt.comp (1, 6) (hasFDerivAt_prodMk_right 0 (1, 6))
  let L_J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-96 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-6 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hslice_eq : (fun ts : ℝ × ℝ ↦ degenMap (0, ts)) =
      fun ts : ℝ × ℝ ↦
        (partialT witnessA (0, ts.1, ts.2),
          partialT (partialT witnessA) (0, ts.1, ts.2)) := rfl
  have h1_cd : ContDiffAt ℝ ∞ (fun ts : ℝ × ℝ ↦ partialT witnessA (0, ts.1, ts.2)) (1, 6) := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
    exact (contDiffAt_partialT contDiffAt_witnessA).comp (1, 6) L.contDiff.contDiffAt
  have h2_cd : ContDiffAt ℝ ∞
      (fun ts : ℝ × ℝ ↦ partialT (partialT witnessA) (0, ts.1, ts.2)) (1, 6) := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
    exact (contDiffAt_partialT (contDiffAt_partialT contDiffAt_witnessA)).comp (1, 6)
      L.contDiff.contDiffAt
  have h1_diff : DifferentiableAt ℝ (partialT witnessA) (0, 1, 6) :=
    (contDiffAt_partialT contDiffAt_witnessA).differentiableAt (by simp)
  have h2_diff : DifferentiableAt ℝ (partialT (partialT witnessA)) (0, 1, 6) :=
    (contDiffAt_partialT (contDiffAt_partialT contDiffAt_witnessA)).differentiableAt (by simp)
  have h1_fd : HasFDerivAt (fun ts : ℝ × ℝ ↦ partialT witnessA (0, ts.1, ts.2))
      ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 6) := by
    have hf := (h1_cd.differentiableAt (by simp)).hasFDerivAt
    convert hf using 1
    ext
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero]
      rw [← partialT_eq_slice0 h1_diff, witnessA_and_kap_base_derivs.2.1]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
      rw [← partialS_eq_slice0 h1_diff, witnessA_and_kap_base_derivs.2.2.2.1]
  have h2_fd : HasFDerivAt
      (fun ts : ℝ × ℝ ↦ partialT (partialT witnessA) (0, ts.1, ts.2))
      ((-96 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-6 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 6) := by
    have hf := (h2_cd.differentiableAt (by simp)).hasFDerivAt
    convert hf using 1
    ext
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        mul_one, mul_zero, add_zero]
      rw [← partialT_eq_slice0 h2_diff, witnessA_and_kap_base_derivs.2.2.1]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        mul_zero, mul_one, zero_add]
      rw [← partialS_eq_slice0 h2_diff, witnessA_and_kap_base_derivs.2.2.2.2.1]
  have heq : fderiv ℝ degenMap (0, (1, 6)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = L_J :=
    hfd.unique (h1_fd.prodMk h2_fd)
  rw [heq]
  let e_inv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ ((3 * p.1 - p.2) / 96, -(p.1 / 2))
      map_add' := fun a b ↦ by ext <;> simp <;> ring
      map_smul' := fun c a ↦ by ext <;> simp <;> ring }
  let eCLE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearMap := L_J.toLinearMap
      invFun := e_inv
      left_inv := fun x ↦ by
        ext <;> simp [L_J, e_inv] <;> ring
      right_inv := fun y ↦ by
        ext <;> simp [L_J, e_inv] <;> ring
      continuous_toFun := L_J.continuous
      continuous_invFun := by
        change Continuous fun p : ℝ × ℝ ↦ ((3 * p.1 - p.2) / 96, -(p.1 / 2))
        fun_prop }
  have heCLE : (eCLE : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L_J := by ext <;> simp [eCLE]
  rw [← heCLE]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Smooth turning-point degeneracy curve `(t(ε), s₂(ε))` solving `∂_t A_scaled = ∂_t² A_scaled = 0`
near `ε = 0`, with `(t(0), s₂(0)) = (1, 6)`. -/
noncomputable def witnessDegenerateCurve : ℝ → ℝ × ℝ :=
  contDiffAt_degenMap.implicitFunction (n := (⊤ : ℕ∞)) (by decide)
    degenMap_fderiv_inr_isInvertible

/-- Amplitude parameter `t(ε)` along the codimension-two curve. -/
noncomputable def tDeg (ε : ℝ) : ℝ := (witnessDegenerateCurve ε).1

/-- Control parameter `s₂(ε)` along the codimension-two curve. -/
noncomputable def s2Deg (ε : ℝ) : ℝ := (witnessDegenerateCurve ε).2

theorem witnessDegenerateCurve_zero : witnessDegenerateCurve 0 = (1, 6) :=
  contDiffAt_degenMap.implicitFunction_apply_self (n := (⊤ : ℕ∞)) (by decide)
    degenMap_fderiv_inr_isInvertible

theorem tDeg_zero : tDeg 0 = 1 := by simp [tDeg, witnessDegenerateCurve_zero]
theorem s2Deg_zero : s2Deg 0 = 6 := by simp [s2Deg, witnessDegenerateCurve_zero]

theorem contDiffAt_witnessDegenerateCurve : ContDiffAt ℝ ∞ witnessDegenerateCurve 0 :=
  contDiffAt_degenMap.contDiffAt_implicitFunction (n := (⊤ : ℕ∞)) (by decide)
    degenMap_fderiv_inr_isInvertible

private lemma eventually_degenMap_eq_zero :
    ∀ᶠ ε in 𝓝 (0 : ℝ), degenMap (ε, witnessDegenerateCurve ε) = (0, 0) := by
  filter_upwards [contDiffAt_degenMap.eventually_apply_implicitFunction (n := (⊤ : ℕ∞))
    (by decide) degenMap_fderiv_inr_isInvertible] with ε hε
  exact hε.trans degenMap_base

private lemma iteratedDeriv3_comp_of_crit12 {f g : ℝ → ℝ} {k₀ : ℝ}
    (hf : ContDiffAt ℝ 3 f (g k₀)) (hg : ContDiffAt ℝ 3 g k₀)
    (hf1 : deriv f (g k₀) = 0) (hf2 : iteratedDeriv 2 f (g k₀) = 0) :
    deriv (f ∘ g) k₀ = 0 ∧
    iteratedDeriv 2 (f ∘ g) k₀ = 0 ∧
    iteratedDeriv 3 (f ∘ g) k₀ = iteratedDeriv 3 f (g k₀) * (deriv g k₀) ^ 3 := by
  have hg_ev : ∀ᶠ k in 𝓝 k₀, ContDiffAt ℝ 3 g k := hg.eventually (by simp)
  have hf_ev : ∀ᶠ y in 𝓝 (g k₀), ContDiffAt ℝ 3 f y := hf.eventually (by simp)
  have hfg_ev : ∀ᶠ k in 𝓝 k₀, ContDiffAt ℝ 3 f (g k) :=
    hg.continuousAt.tendsto.eventually hf_ev
  have hd1_ev : (fun k ↦ deriv (f ∘ g) k) =ᶠ[𝓝 k₀]
      fun k ↦ deriv f (g k) * deriv g k := by
    filter_upwards [hg_ev, hfg_ev] with k hgk hfk
    have h1 := hfk.differentiableAt (by simp)
    have h2 := hgk.differentiableAt (by simp)
    exact (h1.hasDerivAt.comp k h2.hasDerivAt).deriv
  have hd1_at : deriv (f ∘ g) k₀ = 0 := by
    rw [hd1_ev.eq_of_nhds, hf1, zero_mul]
  have hd_f_cd : ContDiffAt ℝ 2 (deriv f) (g k₀) := by
    have h1 : deriv f = fun y ↦ fderiv ℝ f y 1 := rfl
    rw [h1]
    exact (hf.fderiv_right (by decide)).clm_apply contDiffAt_const
  have hd_g_cd : ContDiffAt ℝ 2 (deriv g) k₀ := by
    have h1 : deriv g = fun y ↦ fderiv ℝ g y 1 := rfl
    rw [h1]
    exact (hg.fderiv_right (by decide)).clm_apply contDiffAt_const
  have hdf_g_cd : ContDiffAt ℝ 2 (fun k ↦ deriv f (g k)) k₀ :=
    hd_f_cd.comp k₀ (hg.of_le (by decide))
  have hdf_g_ev : ∀ᶠ k in 𝓝 k₀, ContDiffAt ℝ 2 (fun y ↦ deriv f (g y)) k :=
    hdf_g_cd.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)
  have hd_g_ev : ∀ᶠ k in 𝓝 k₀, ContDiffAt ℝ 2 (deriv g) k :=
    hd_g_cd.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)
  have hf_ev2 : ∀ᶠ k in 𝓝 k₀, ContDiffAt ℝ 2 (deriv f) (g k) :=
    (hg.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).continuousAt.tendsto.eventually
      (hd_f_cd.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))
  have hd2_ev : (fun k ↦ iteratedDeriv 2 (f ∘ g) k) =ᶠ[𝓝 k₀]
      fun k ↦ iteratedDeriv 2 f (g k) * deriv g k ^ 2 + deriv f (g k) * iteratedDeriv 2 g k := by
    filter_upwards [hd1_ev.eventually_nhds, hf_ev2, hdf_g_ev, hd_g_ev, hg_ev]
      with k h1k hfk' hfgk hdgk hgk
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq h1k]
    have hd_fg : HasDerivAt (fun y ↦ deriv f (g y))
        (iteratedDeriv 2 f (g k) * deriv g k) k :=
      ((hfk'.differentiableAt (by simp)).hasDerivAt.comp k
        (hgk.differentiableAt (by simp)).hasDerivAt).congr_deriv
        (by rw [iteratedDeriv_succ, iteratedDeriv_one])
    have hd_dg : HasDerivAt (deriv g) (iteratedDeriv 2 g k) k :=
      ((hdgk.differentiableAt (by simp)).hasDerivAt).congr_deriv
        (by rw [iteratedDeriv_succ, iteratedDeriv_one])
    have hmul := (hd_fg.mul hd_dg).deriv
    change deriv (fun x ↦ deriv f (g x) * deriv g x) k = _ at hmul
    rw [hmul]
    ring
  have hd2_at : iteratedDeriv 2 (f ∘ g) k₀ = 0 := by
    rw [hd2_ev.eq_of_nhds, hf1, hf2]
    ring
  have hd2_f_cd : ContDiffAt ℝ 1 (iteratedDeriv 2 f) (g k₀) := by
    have h1 : iteratedDeriv 2 f = fun y ↦ fderiv ℝ (deriv f) y 1 := funext fun y ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
    rw [h1]
    exact (hd_f_cd.fderiv_right (by decide)).clm_apply contDiffAt_const
  have hd2_g_cd : ContDiffAt ℝ 1 (iteratedDeriv 2 g) k₀ := by
    have h1 : iteratedDeriv 2 g = fun y ↦ fderiv ℝ (deriv g) y 1 := funext fun y ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
    rw [h1]
    exact (hd_g_cd.fderiv_right (by decide)).clm_apply contDiffAt_const
  have hd3_at : iteratedDeriv 3 (f ∘ g) k₀ = iteratedDeriv 3 f (g k₀) * (deriv g k₀) ^ 3 := by
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hd2_ev]
    have hd_f2 : HasDerivAt (fun k ↦ iteratedDeriv 2 f (g k))
        (iteratedDeriv 3 f (g k₀) * deriv g k₀) k₀ :=
      ((hd2_f_cd.differentiableAt (by simp)).hasDerivAt.comp k₀
        (hg.differentiableAt (by simp)).hasDerivAt).congr_deriv
        (by rw [iteratedDeriv_succ (n := 2)])
    have hd_dg : HasDerivAt (fun k ↦ deriv g k ^ 2)
        (2 * deriv g k₀ * iteratedDeriv 2 g k₀) k₀ :=
      (((hd_g_cd.differentiableAt (by simp)).hasDerivAt).pow 2).congr_deriv
        (by rw [iteratedDeriv_succ, iteratedDeriv_one]; ring)
    have hd_f1 : HasDerivAt (fun k ↦ deriv f (g k))
        (iteratedDeriv 2 f (g k₀) * deriv g k₀) k₀ :=
      ((hd_f_cd.differentiableAt (by simp)).hasDerivAt.comp k₀
        (hg.differentiableAt (by simp)).hasDerivAt).congr_deriv
        (by rw [iteratedDeriv_succ, iteratedDeriv_one])
    have hd_g2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g k₀) k₀ :=
      ((hd2_g_cd.differentiableAt (by simp)).hasDerivAt).congr_deriv
        (by rw [iteratedDeriv_succ (n := 2)])
    have hsum := ((hd_f2.mul hd_dg).add (hd_f1.mul hd_g2)).deriv
    change deriv (fun k ↦
      iteratedDeriv 2 f (g k) * deriv g k ^ 2 + deriv f (g k) * iteratedDeriv 2 g k) k₀ = _
      at hsum
    rw [hsum, hf1, hf2]
    ring
  exact ⟨hd1_at, hd2_at, hd3_at⟩

/-- Main degeneracy theorem for the nonlinear witness family: for all sufficiently small `ε₁ > 0`,
there exists an open interval `I ∋ k₀`, parameters `σ, s₂`, and smooth `tInv : ℝ → ℝ` on `I` such
that `û(k, z) := ε₁ * tInv k * (cos z + ε₁⁴ * evalCosPerp (witnessWPerp ε₁ (tInv k) s₂) z)` solves
`rescaledFourthOrderResidual σ (witnessVDeriv ε₁) k (û k) z = 0` on `I ×ˢ Set.univ`, satisfies
`A_k(k₀) = 0`, `A_{kk}(k₀) = 0`, `6 / ε₁² ≤ A_{kkk}(k₀)`, and admits explicit asymptotic bounds
on `k₀, σ, tInv k₀, deriv tInv k₀, witnessWPerp`, and `deriv (w ∘ tInv) k₀`. -/
theorem witnessDegeneracy_eventually :
    ∀ᶠ ε₁ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ (I : Set ℝ) (k₀ σ s₂ : ℝ) (tInv : ℝ → ℝ),
        let û : ℝ → ℝ → ℝ := fun k z ↦
          ε₁ * tInv k * (Real.cos z + ε₁ ^ 4 * evalCosPerp (witnessWPerp ε₁ (tInv k) s₂) z)
        IsOpen I ∧ k₀ ∈ I ∧
          (3 / 4 : ℝ) ≤ k₀ ∧ k₀ ^ 2 ≤ 2 ∧
          σ = 2 + ε₁ ^ 4 * s₂ ∧ |s₂| ≤ 10 ∧ |σ - 2| ≤ 10 * ε₁ ^ 4 ∧
          ContDiffOn ℝ ∞ tInv I ∧
          ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ) ∧
          (∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) ∧
          (∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ (witnessVDeriv ε₁) k' (û k') z = 0) ∧
          actionDeriv1 σ k₀ û = 0 ∧
          actionDeriv2 σ k₀ û = 0 ∧
          6 / ε₁ ^ 2 ≤ actionDeriv3 σ k₀ û ∧
          (1 / 2 : ℝ) ≤ tInv k₀ ∧ tInv k₀ ≤ 2 ∧
          |tInv k₀ - 1| ≤ 1 / 100 ∧
          |s₂ - 6| ≤ 1 / 10 ∧
          k₀ = 1 + ε₁ ^ 2 * witnessKap ε₁ (tInv k₀) s₂ ∧
          |witnessKap ε₁ (tInv k₀) s₂| ≤ 1 ∧
          |witnessKap ε₁ (tInv k₀) s₂ - 1 / 2| ≤ 1 / 100 ∧
          ‖witnessWPerp ε₁ (tInv k₀) s₂‖ ≤ ‖w0Perp‖ + 1 ∧
          ‖witnessWPerp ε₁ (tInv k₀) s₂ - w0Perp‖ ≤ 1 / 100 ∧
          deriv tInv k₀ ≤ -(1 / (2 * ε₁ ^ 2)) ∧
          -(2 / ε₁ ^ 2) ≤ deriv tInv k₀ ∧
          (∀ k' ∈ I, ∀ z, û k' (-z) = û k' z) ∧
          DifferentiableAt ℝ (fun k' ↦ witnessWPerp ε₁ (tInv k') s₂) k₀ ∧
          ‖deriv (fun k' ↦ witnessWPerp ε₁ (tInv k') s₂) k₀‖ ≤
            (2 * (‖fderiv ℝ witnessSol (0, 1, 6)‖ + 1)) / ε₁ ^ 2 := by
  obtain ⟨U₀, hU₀_open, hU₀_mem, hU₀_cd⟩ := contDiffOn_witnessSol
  let M_sol : ℝ := ‖fderiv ℝ witnessSol (0, 1, 6)‖ + 1
  have hM_sol_pos : 0 < M_sol := by positivity
  have hsol_fderiv_cont : ContinuousAt (fderiv ℝ witnessSol) (0, 1, 6) :=
    (contDiffAt_witnessSol.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
  have hU_fderiv : ∀ᶠ p in 𝓝 (0, 1, 6), ‖fderiv ℝ witnessSol p‖ ≤ M_sol := by
    have hmem : Metric.closedBall (fderiv ℝ witnessSol (0, 1, 6)) 1 ∈
        𝓝 (fderiv ℝ witnessSol (0, 1, 6)) := Metric.closedBall_mem_nhds _ one_pos
    filter_upwards [hsol_fderiv_cont.preimage_mem_nhds hmem] with p hp
    have hd : ‖fderiv ℝ witnessSol p - fderiv ℝ witnessSol (0, 1, 6)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hp
    have htri : ‖fderiv ℝ witnessSol p‖ ≤
        ‖fderiv ℝ witnessSol p - fderiv ℝ witnessSol (0, 1, 6)‖ +
        ‖fderiv ℝ witnessSol (0, 1, 6)‖ := by
      calc ‖fderiv ℝ witnessSol p‖ =
          ‖(fderiv ℝ witnessSol p - fderiv ℝ witnessSol (0, 1, 6)) +
            fderiv ℝ witnessSol (0, 1, 6)‖ := by simp [sub_add_cancel]
        _ ≤ ‖fderiv ℝ witnessSol p - fderiv ℝ witnessSol (0, 1, 6)‖ +
            ‖fderiv ℝ witnessSol (0, 1, 6)‖ := norm_add_le _ _
    linarith
  have hw_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ witnessWPerp p.1 p.2.1 p.2.2) (0, 1, 6) := by
    rw [witnessWPerp_fn]
    exact continuousAt_snd.comp contDiffAt_witnessSol.continuousAt
  have hU_w : ∀ᶠ p in 𝓝 (0, 1, 6), ‖witnessWPerp p.1 p.2.1 p.2.2 - w0Perp‖ ≤ 1 / 100 := by
    have hmem : Metric.closedBall w0Perp (1 / 100 : ℝ) ∈ 𝓝 (witnessWPerp 0 1 6) := by
      rw [witnessWPerp_base]; exact Metric.closedBall_mem_nhds _ (by norm_num)
    filter_upwards [hw_cont.preimage_mem_nhds hmem] with p hp
    simpa [Metric.mem_closedBall, dist_eq_norm] using hp
  have hkap_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ witnessKap p.1 p.2.1 p.2.2) (0, 1, 6) :=
    contDiffAt_witnessKap.continuousAt
  have hU_kap : ∀ᶠ p in 𝓝 (0, 1, 6), |witnessKap p.1 p.2.1 p.2.2 - 1 / 2| ≤ 1 / 100 := by
    have hmem : Metric.closedBall (1 / 2 : ℝ) (1 / 100 : ℝ) ∈ 𝓝 (witnessKap 0 1 6) := by
      rw [witnessKap_base]; exact Metric.closedBall_mem_nhds _ (by norm_num)
    filter_upwards [hkap_cont.preimage_mem_nhds hmem] with p hp
    simpa [Metric.mem_closedBall, Real.dist_eq] using hp
  have hkapT_cont : ContinuousAt (partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2)) (0, 1, 6) :=
    (contDiffAt_partialT contDiffAt_witnessKap).continuousAt
  have hU_kapT : ∀ᶠ p in 𝓝 (0, 1, 6),
      partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) p ≤ -(1 / 2 : ℝ) ∧
      -(2 : ℝ) ≤ partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) p := by
    have hmem : Icc (-(2 : ℝ)) (-(1 / 2 : ℝ)) ∈
        𝓝 (partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (0, 1, 6)) := by
      rw [witnessA_and_kap_base_derivs.2.2.2.2.2]
      exact Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hkapT_cont.preimage_mem_nhds hmem] with p hp
    exact ⟨hp.2, hp.1⟩
  have hA3_cont : ContinuousAt (partialT (partialT (partialT witnessA))) (0, 1, 6) :=
    (contDiffAt_partialT (contDiffAt_partialT
      (contDiffAt_partialT contDiffAt_witnessA))).continuousAt
  have hU_A3 : ∀ᶠ p in 𝓝 (0, 1, 6),
      partialT (partialT (partialT witnessA)) p ≤ -(48 : ℝ) := by
    have hmem : Iic (-(48 : ℝ)) ∈
        𝓝 (partialT (partialT (partialT witnessA)) (0, 1, 6)) := by
      rw [witnessA_and_kap_base_derivs.2.2.1]
      exact isOpen_Iio.mem_nhds (by norm_num) |> fun h ↦ mem_of_superset h Iio_subset_Iic_self
    exact hA3_cont.preimage_mem_nhds hmem
  have hA_cd3 : ContDiffAt ℝ 3 witnessA (0, 1, 6) := contDiffAt_witnessA.of_le (by simp)
  have hA_ev3 : ∀ᶠ p in 𝓝 (0, 1, 6), ContDiffAt ℝ 3 witnessA p := hA_cd3.eventually (by simp)
  have hU_all : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 1, 6),
      p ∈ U₀ ∧ witnessMap (p, witnessSol p) = (0, 0) ∧
      ‖fderiv ℝ witnessSol p‖ ≤ M_sol ∧
      ‖witnessWPerp p.1 p.2.1 p.2.2 - w0Perp‖ ≤ 1 / 100 ∧
      |witnessKap p.1 p.2.1 p.2.2 - 1 / 2| ≤ 1 / 100 ∧
      (partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) p ≤ -(1 / 2 : ℝ) ∧
        -(2 : ℝ) ≤ partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) p) ∧
      partialT (partialT (partialT witnessA)) p ≤ -(48 : ℝ) ∧
      ContDiffAt ℝ 3 witnessA p ∧
      |p.2.1 - 1| ≤ 1 / 100 ∧ |p.2.2 - 6| ≤ 1 / 10 := by
    have hpt : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 1, 6),
        |p.2.1 - 1| ≤ 1 / 100 ∧ |p.2.2 - 6| ≤ 1 / 10 := by
      have hc1 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (0, 1, 6) :=
        continuousAt_fst.comp continuousAt_snd
      have hc2 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (0, 1, 6) :=
        continuousAt_snd.comp continuousAt_snd
      have h1 := hc1.preimage_mem_nhds
        (Metric.closedBall_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 100))
      have h2 := hc2.preimage_mem_nhds
        (Metric.closedBall_mem_nhds (6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10))
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨by simpa [Real.dist_eq] using hp1, by simpa [Real.dist_eq] using hp2⟩
    exact Filter.Eventually.and (hU₀_open.mem_nhds hU₀_mem)
      (eventually_witnessMap_eq_zero.and (hU_fderiv.and (hU_w.and (hU_kap.and
        (hU_kapT.and (hU_A3.and (hA_ev3.and hpt)))))))
  obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU_all
  let curve : ℝ → ℝ × ℝ × ℝ := fun ε ↦ (ε, tDeg ε, s2Deg ε)
  have hcurve_cont : ContinuousAt curve 0 :=
    continuousAt_id.prodMk contDiffAt_witnessDegenerateCurve.continuousAt
  have hcurve_tend : Tendsto curve (𝓝 (0 : ℝ)) (𝓝 (0, 1, 6)) := by
    have h0 : curve 0 = (0, 1, 6) := by
      simp [curve, tDeg_zero, s2Deg_zero]
    rw [← h0]
    exact hcurve_cont.tendsto
  have hε_nhds : ∀ᶠ ε₁ : ℝ in 𝓝[>] (0 : ℝ),
      0 < ε₁ ∧ ε₁ < 1 / 4 ∧ curve ε₁ ∈ V ∧ degenMap (ε₁, witnessDegenerateCurve ε₁) = (0, 0) := by
    have hpos : ∀ᶠ ε₁ : ℝ in 𝓝[>] (0 : ℝ), 0 < ε₁ := self_mem_nhdsWithin
    have hlt : ∀ᶠ ε₁ : ℝ in 𝓝[>] (0 : ℝ), ε₁ < 1 / 4 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    have hV_ev : ∀ᶠ ε₁ : ℝ in 𝓝[>] (0 : ℝ), curve ε₁ ∈ V :=
      nhdsWithin_le_nhds (hcurve_tend.eventually (hV_open.mem_nhds hV_mem))
    have hdeg_ev : ∀ᶠ ε₁ : ℝ in 𝓝[>] (0 : ℝ),
        degenMap (ε₁, witnessDegenerateCurve ε₁) = (0, 0) :=
      nhdsWithin_le_nhds eventually_degenMap_eq_zero
    exact hpos.and (hlt.and (hV_ev.and hdeg_ev))
  filter_upwards [hε_nhds] with ε₁ ⟨hε_pos, hε_lt, hV1, hdeg1⟩
  obtain ⟨hU0_p, hmap_p, hfderiv_p, hw_p, hkap_p, ⟨hkapT_hi, hkapT_lo⟩, hA3_p, hAcd_p, ht_p,
    hs2_p⟩ :=
    hV_sub hV1
  let t₀ : ℝ := tDeg ε₁
  let s₂ : ℝ := s2Deg ε₁
  let κ₀ : ℝ := witnessKap ε₁ t₀ s₂
  let k₀ : ℝ := 1 + ε₁ ^ 2 * κ₀
  let σ : ℝ := 2 + ε₁ ^ 4 * s₂
  have hk_bounds : (3 / 4 : ℝ) ≤ k₀ ∧ k₀ ^ 2 ≤ 2 := by
    have hκ_abs : |κ₀| ≤ 1 := by
      have := abs_sub_le_iff.mp hkap_p
      rw [abs_le]; constructor <;> linarith
    have hε2 : ε₁ ^ 2 < 1 / 16 := by nlinarith
    have h1 : (3 / 4 : ℝ) ≤ 1 - ε₁ ^ 2 := by nlinarith
    have h2 : 1 + ε₁ ^ 2 ≤ (5 / 4 : ℝ) := by nlinarith
    have hlo : 1 - ε₁ ^ 2 ≤ k₀ := by
      dsimp [k₀]
      nlinarith [abs_le.mp hκ_abs]
    have hhi : k₀ ≤ 1 + ε₁ ^ 2 := by
      dsimp [k₀]
      nlinarith [abs_le.mp hκ_abs]
    constructor
    · linarith
    · nlinarith
  have hs2_abs : |s₂| ≤ 10 := by
    have := abs_sub_le_iff.mp hs2_p
    rw [abs_le]; constructor <;> linarith
  have hσ_abs : |σ - 2| ≤ 10 * ε₁ ^ 4 := by
    have heq : σ - 2 = ε₁ ^ 4 * s₂ := by dsimp [σ]; ring
    rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le 4)]
    calc ε₁ ^ 4 * |s₂| ≤ ε₁ ^ 4 * 10 := by gcongr
      _ = 10 * ε₁ ^ 4 := by ring
  let invKMap : ℝ × ℝ → ℝ := fun p ↦ (1 + ε₁ ^ 2 * witnessKap ε₁ p.2 s₂) - p.1
  have hU0_t₀ : (ε₁, t₀, s₂) ∈ U₀ := hU0_p
  have h_embed_t : ContDiff ℝ ω (fun p : ℝ × ℝ ↦ (ε₁, p.2, s₂)) :=
    contDiff_const.prodMk (contDiff_snd.prodMk contDiff_const)
  have hsol_at_t₀ : ContDiffAt ℝ ω witnessSol (ε₁, t₀, s₂) :=
    (hU₀_cd (ε₁, t₀, s₂) hU0_t₀).contDiffAt (hU₀_open.mem_nhds hU0_t₀)
  have hinvK_cd : ContDiffAt ℝ ω invKMap (k₀, t₀) := by
    have hkap_ω : ContDiffAt ℝ ω (fun p : ℝ × ℝ ↦ witnessKap ε₁ p.2 s₂) (k₀, t₀) := by
      have hfst : ContDiffAt ℝ ω (fun p : ℝ × ℝ × ℝ ↦ witnessKap p.1 p.2.1 p.2.2)
          (ε₁, t₀, s₂) := by
        rw [witnessKap_fn]
        exact contDiffAt_fst.comp (ε₁, t₀, s₂) hsol_at_t₀
      exact hfst.comp (k₀, t₀) h_embed_t.contDiffAt
    exact (contDiffAt_const.add (contDiffAt_const.mul hkap_ω)).sub contDiffAt_fst
  have hinvK_inr : (fderiv ℝ invKMap (k₀, t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have hkap_ω : ContDiffAt ℝ ∞ (fun t : ℝ ↦ witnessKap ε₁ t s₂) t₀ := by
      have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ (ε₁, t, s₂)) :=
        contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
      have hfst : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ witnessKap p.1 p.2.1 p.2.2)
          (ε₁, t₀, s₂) := by
        rw [witnessKap_fn]
        exact contDiffAt_fst.comp (ε₁, t₀, s₂) (hsol_at_t₀.of_le (by simp))
      exact hfst.comp t₀ h1.contDiffAt
    have hkap_slice_deriv : deriv (fun t ↦ witnessKap ε₁ t s₂) t₀ =
        partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂) := by
      have hdiff_p : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ witnessKap p.1 p.2.1 p.2.2)
          (ε₁, t₀, s₂) := by
        rw [witnessKap_fn]
        exact (contDiffAt_fst.comp (ε₁, t₀, s₂)
          (hsol_at_t₀.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω))).differentiableAt one_ne_zero
      have hL : HasDerivAt (fun t : ℝ ↦ (ε₁, t, s₂)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t₀ :=
        (hasDerivAt_const t₀ ε₁).prodMk ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s₂))
      have hd := hdiff_p.hasFDerivAt.comp_hasDerivAt t₀ hL
      simpa [Function.comp_def, partialT] using hd.deriv
    have hk_deriv : HasDerivAt (fun t ↦ (1 + ε₁ ^ 2 * witnessKap ε₁ t s₂) - k₀)
        (ε₁ ^ 2 * partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂)) t₀ := by
      have hk_d := (hkap_ω.differentiableAt (by simp)).hasDerivAt
      rw [hkap_slice_deriv] at hk_d
      exact ((hk_d.const_mul (ε₁ ^ 2)).const_add 1).sub_const k₀
    have hdiff_invK : DifferentiableAt ℝ invKMap (k₀, t₀) :=
      (hinvK_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω)).differentiableAt one_ne_zero
    have hfd_inr : HasFDerivAt (fun t ↦ invKMap (k₀, t))
        (fderiv ℝ invKMap (k₀, t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) t₀ :=
      hdiff_invK.hasFDerivAt.comp t₀ (hasFDerivAt_prodMk_right k₀ t₀)
    let d₀ : ℝ := ε₁ ^ 2 * partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂)
    have hd₀_ne : d₀ ≠ 0 := by
      have hlt : partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂) < 0 := by linarith
      exact mul_ne_zero (pow_ne_zero 2 hε_pos.ne') hlt.ne
    have heq : fderiv ℝ invKMap (k₀, t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
        d₀ • ContinuousLinearMap.id ℝ ℝ := by
      have h1 : HasDerivAt (fun t ↦ invKMap (k₀, t)) d₀ t₀ := hk_deriv
      refine hfd_inr.unique (h1.hasFDerivAt.congr_fderiv ?_)
      ext; simp [smul_eq_mul, mul_comm]
    rw [heq]
    let e1 : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 d₀ hd₀_ne)
    have he1 : (e1 : ℝ →L[ℝ] ℝ) = d₀ • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [e1, ContinuousLinearEquiv.smulLeft]
    rw [← he1]
    exact ContinuousLinearMap.isInvertible_equiv
  let tInv : ℝ → ℝ := hinvK_cd.implicitFunction (n := ω) (by decide) hinvK_inr
  have htInv_self : tInv k₀ = t₀ :=
    hinvK_cd.implicitFunction_apply_self (n := ω) (by decide) hinvK_inr
  have htInv_cd_ω : ContDiffAt ℝ ω tInv k₀ :=
    hinvK_cd.contDiffAt_implicitFunction (n := ω) (by decide) hinvK_inr
  have htInv_ev_eq : ∀ᶠ k in 𝓝 k₀, 1 + ε₁ ^ 2 * witnessKap ε₁ (tInv k) s₂ = k := by
    filter_upwards [hinvK_cd.eventually_apply_implicitFunction (n := ω) (by decide) hinvK_inr]
      with k hk
    have h0 : invKMap (k₀, t₀) = 0 := by simp [invKMap, k₀, κ₀, t₀]
    have hk' := hk.trans h0
    dsimp [invKMap] at hk'
    linarith
  obtain ⟨u_t, hu_t_nhds, hu_t_cd⟩ := htInv_cd_ω.contDiffOn le_top (fun _ ↦ rfl)
  have hI_ev : ∀ᶠ k in 𝓝 k₀,
      k ∈ u_t ∧ (ε₁, tInv k, s₂) ∈ V ∧ 1 + ε₁ ^ 2 * witnessKap ε₁ (tInv k) s₂ = k := by
    have htend_t : Tendsto (fun k ↦ (ε₁, tInv k, s₂)) (𝓝 k₀) (𝓝 (ε₁, t₀, s₂)) := by
      have h_t_at : ContinuousAt (fun k ↦ (ε₁, tInv k, s₂)) k₀ :=
        continuousAt_const.prodMk (htInv_cd_ω.continuousAt.prodMk continuousAt_const)
      rw [← show (ε₁, tInv k₀, s₂) = (ε₁, t₀, s₂) by rw [htInv_self]]
      exact h_t_at.tendsto
    exact Filter.Eventually.and hu_t_nhds
      ((htend_t.eventually (hV_open.mem_nhds hV1)).and htInv_ev_eq)
  obtain ⟨I, hI_sub, hI_open, hk0_I⟩ := mem_nhds_iff.mp hI_ev
  have htInv_cd_I : ContDiffOn ℝ ∞ tInv I := (hu_t_cd.of_le le_top).mono (fun k hk ↦ (hI_sub hk).1)
  let û : ℝ → ℝ → ℝ := fun k z ↦
    ε₁ * tInv k * (Real.cos z + ε₁ ^ 4 * evalCosPerp (witnessWPerp ε₁ (tInv k) s₂) z)
  have hγ_cd : ContDiffOn ℝ ∞
      (fun k : ℝ ↦ (ε₁ * tInv k) • e1Cos +
        (ε₁ ^ 5 * tInv k) • perpToCosWiener (witnessWPerp ε₁ (tInv k) s₂)) I := by
    have hw_cd : ContDiffOn ℝ ∞ (fun k ↦ witnessWPerp ε₁ (tInv k) s₂) I := by
      have hfn : (fun k ↦ witnessWPerp ε₁ (tInv k) s₂) =
          (Prod.snd ∘ witnessSol) ∘ fun r ↦ (ε₁, tInv r, s₂) :=
        funext fun r ↦ witnessWPerp_apply _ _ _
      rw [hfn]
      intro k hk
      have hpV : (ε₁, tInv k, s₂) ∈ V := (hI_sub hk).2.1
      have hpU : (ε₁, tInv k, s₂) ∈ U₀ := (hV_sub hpV).1
      have hsol_k : ContDiffAt ℝ ∞ witnessSol (ε₁, tInv k, s₂) :=
        ((hU₀_cd (ε₁, tInv k, s₂) hpU).of_le le_top).contDiffAt (hU₀_open.mem_nhds hpU)
      have hcomp_t : ContDiffWithinAt ℝ ∞ (fun r ↦ (ε₁, tInv r, s₂)) I k :=
        contDiffWithinAt_const.prodMk
          ((htInv_cd_I k hk).prodMk contDiffWithinAt_const)
      exact (contDiffAt_snd.comp (ε₁, tInv k, s₂) hsol_k).comp_contDiffWithinAt k hcomp_t
    exact ((contDiffOn_const.mul htInv_cd_I).smul contDiffOn_const).add
      ((contDiffOn_const.mul htInv_cd_I).smul (perpToCosWiener.contDiff.comp_contDiffOn hw_cd))
  have hu_cd : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ) := by
    have hev := contDiffOn_evalCos_comp hI_open hγ_cd
    refine hev.congr fun ⟨k, z⟩ _ ↦ ?_
    simp only [Function.uncurry_apply_pair, evalCos_add, evalCos_smul, evalCos_e1Cos,
      evalCos_perpToCosWiener, û]
    ring
  have hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi) := fun k' _ z ↦ by
    dsimp [û]
    have hcos : Real.cos (z + 2 * Real.pi) = Real.cos z := Real.cos_periodic z
    have hp : evalCosPerp (witnessWPerp ε₁ (tInv k') s₂) (z + 2 * Real.pi) =
        evalCosPerp (witnessWPerp ε₁ (tInv k') s₂) z := by
      rw [← evalCos_perpToCosWiener, ← evalCos_perpToCosWiener]
      exact evalCos_periodic _ z
    rw [hcos, hp]
  have hres : ∀ k' ∈ I, ∀ z,
      rescaledFourthOrderResidual σ (witnessVDeriv ε₁) k' (û k') z = 0 := fun k' hk' z ↦ by
    have hmap_k : witnessMap ((ε₁, tInv k', s₂), witnessSol (ε₁, tInv k', s₂)) = (0, 0) :=
      (hV_sub (hI_sub hk').2.1).2.1
    have hkeq : 1 + ε₁ ^ 2 * witnessKap ε₁ (tInv k') s₂ = k' := (hI_sub hk').2.2
    have hr := witness_rescaled_residual_zero hmap_k z
    rw [← witnessKap_apply, ← witnessWPerp_apply, hkeq] at hr
    exact hr
  have hk_deriv_val : deriv tInv k₀ =
      (ε₁ ^ 2 * partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂))⁻¹ := by
    have hkap_ω : ContDiffAt ℝ ∞ (fun t ↦ witnessKap ε₁ t s₂) t₀ := by
      have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ (ε₁, t, s₂)) :=
        contDiff_const.prodMk ((contDiff_id (𝕜 := ℝ) (E := ℝ)).prodMk contDiff_const)
      have hfst : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂) := by
        rw [witnessKap_fn]
        exact contDiffAt_fst.comp (ε₁, t₀, s₂) (hsol_at_t₀.of_le (by simp))
      exact hfst.comp t₀ h1.contDiffAt
    have hkap_slice_deriv : deriv (fun t ↦ witnessKap ε₁ t s₂) t₀ =
        partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂) := by
      have hdiff_p : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ witnessKap p.1 p.2.1 p.2.2)
          (ε₁, t₀, s₂) := by
        rw [witnessKap_fn]
        exact (contDiffAt_fst.comp (ε₁, t₀, s₂)
          (hsol_at_t₀.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω))).differentiableAt one_ne_zero
      have hL : HasDerivAt (fun t : ℝ ↦ (ε₁, t, s₂)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t₀ :=
        (hasDerivAt_const t₀ ε₁).prodMk ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s₂))
      have hd := hdiff_p.hasFDerivAt.comp_hasDerivAt t₀ hL
      simpa [Function.comp_def, partialT] using hd.deriv
    have hleft : HasDerivAt (fun k ↦ 1 + ε₁ ^ 2 * witnessKap ε₁ (tInv k) s₂)
        (ε₁ ^ 2 * partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂) * deriv tInv k₀)
        k₀ := by
      have hd_kap : HasDerivAt (fun t ↦ 1 + ε₁ ^ 2 * witnessKap ε₁ t s₂)
          (ε₁ ^ 2 * partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂)) t₀ := by
        have hk_d := (hkap_ω.differentiableAt (by simp)).hasDerivAt
        rw [hkap_slice_deriv] at hk_d
        exact (hk_d.const_mul (ε₁ ^ 2)).const_add 1
      have hd_t : HasDerivAt tInv (deriv tInv k₀) k₀ :=
        ((htInv_cd_ω.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω)).differentiableAt
          one_ne_zero).hasDerivAt
      rw [← htInv_self] at hd_kap
      simpa [Function.comp_def, htInv_self] using hd_kap.comp k₀ hd_t
    have hmul1 : ε₁ ^ 2 * partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂) *
        deriv tInv k₀ = 1 := by
      have h_ev_eq : (id : ℝ → ℝ) =ᶠ[𝓝 k₀] fun k ↦ 1 + ε₁ ^ 2 * witnessKap ε₁ (tInv k) s₂ :=
        htInv_ev_eq.mono fun k hk ↦ hk.symm
      have hder := (hleft.congr_of_eventuallyEq h_ev_eq).deriv.symm
      simpa [deriv_id''] using hder
    exact eq_inv_of_mul_eq_one_right hmul1
  have hdt_bounds : deriv tInv k₀ ≤ -(1 / (2 * ε₁ ^ 2)) ∧ -(2 / ε₁ ^ 2) ≤ deriv tInv k₀ := by
    rw [hk_deriv_val, ← one_div]
    set a := partialT (fun p ↦ witnessKap p.1 p.2.1 p.2.2) (ε₁, t₀, s₂)
    have ha_neg : a < 0 := by linarith
    have he2_pos : 0 < ε₁ ^ 2 := pow_pos hε_pos 2
    have hneg : ε₁ ^ 2 * a < 0 := mul_neg_of_pos_of_neg he2_pos ha_neg
    constructor
    · rw [div_le_iff_of_neg hneg]
      have : -(1 / (2 * ε₁ ^ 2)) * (ε₁ ^ 2 * a) = -a / 2 := by field_simp [he2_pos.ne']
      rw [this]; linarith
    · rw [le_div_iff_of_neg hneg]
      have : -(2 / ε₁ ^ 2) * (ε₁ ^ 2 * a) = -2 * a := by field_simp [he2_pos.ne']
      rw [this]; linarith
  have hA_eq : ∀ k' ∈ I,
      periodicAction σ k' (û k') = ε₁ ^ 4 * witnessA (ε₁, tInv k', s₂) := fun k' hk' ↦ by
    have hkeq : 1 + ε₁ ^ 2 * witnessKap ε₁ (tInv k') s₂ = k' := (hI_sub hk').2.2
    have hpa := periodicAction_witness_eq ε₁ (tInv k') s₂ (witnessKap ε₁ (tInv k') s₂)
      (witnessWPerp ε₁ (tInv k') s₂)
    rw [hkeq] at hpa
    exact hpa
  have hA_ev : (fun k' ↦ periodicAction σ k' (û k')) =ᶠ[𝓝 k₀]
      fun k' ↦ ε₁ ^ 4 * witnessA (ε₁, tInv k', s₂) := by
    filter_upwards [hI_open.mem_nhds hk0_I] with k' hk'
    exact hA_eq k' hk'
  let fA : ℝ → ℝ := fun t ↦ witnessA (ε₁, t, s₂)
  have hfA_cd : ContDiffAt ℝ 3 fA t₀ := by
    have h_emb : ContDiff ℝ 3 (fun t : ℝ ↦ (ε₁, t, s₂)) :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    exact hAcd_p.comp t₀ h_emb.contDiffAt
  have hfA1 : deriv fA t₀ = 0 := by
    have hdiff : DifferentiableAt ℝ witnessA (ε₁, t₀, s₂) := hAcd_p.differentiableAt (by simp)
    have hL : HasDerivAt (fun t : ℝ ↦ (ε₁, t, s₂)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ ε₁).prodMk ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s₂))
    have hde_raw := (hdiff.hasFDerivAt.comp_hasDerivAt t₀ hL).deriv
    have hde : deriv fA t₀ = partialT witnessA (ε₁, t₀, s₂) := hde_raw
    rw [hde]
    exact congrArg Prod.fst hdeg1
  have hfA2 : iteratedDeriv 2 fA t₀ = 0 := by
    have hA_ev_t : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 3 witnessA (ε₁, t, s₂) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (ε₁, t, s₂)) t₀ :=
        continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
      have hcd_p : ∀ᶠ p in 𝓝 (ε₁, t₀, s₂), ContDiffAt ℝ 3 witnessA p := hAcd_p.eventually (by simp)
      exact hc.tendsto.eventually hcd_p
    have hd_ev : (fun t ↦ deriv fA t) =ᶠ[𝓝 t₀] fun t ↦ partialT witnessA (ε₁, t, s₂) := by
      filter_upwards [hA_ev_t] with t ht
      have hdiff : DifferentiableAt ℝ witnessA (ε₁, t, s₂) := ht.differentiableAt (by simp)
      have hL : HasDerivAt (fun r : ℝ ↦ (ε₁, r, s₂)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_const t ε₁).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t s₂))
      exact (hdiff.hasFDerivAt.comp_hasDerivAt t hL).deriv
    have hT_cd : ContDiffAt ℝ 2 (partialT witnessA) (ε₁, t₀, s₂) :=
      (hAcd_p.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hdiffT : DifferentiableAt ℝ (partialT witnessA) (ε₁, t₀, s₂) :=
      hT_cd.differentiableAt (by simp)
    have hL : HasDerivAt (fun t : ℝ ↦ (ε₁, t, s₂)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ ε₁).prodMk ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s₂))
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hd_ev]
    have h2e_raw := (hdiffT.hasFDerivAt.comp_hasDerivAt t₀ hL).deriv
    have h2e : deriv (fun t ↦ partialT witnessA (ε₁, t, s₂)) t₀ =
        partialT (partialT witnessA) (ε₁, t₀, s₂) := h2e_raw
    rw [h2e]
    exact congrArg Prod.snd hdeg1
  have hfA3 : iteratedDeriv 3 fA t₀ ≤ -(48 : ℝ) := by
    have hT_cd : ContDiffAt ℝ 2 (partialT witnessA) (ε₁, t₀, s₂) :=
      (hAcd_p.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hTT_cd : ContDiffAt ℝ 1 (partialT (partialT witnessA)) (ε₁, t₀, s₂) :=
      (hT_cd.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hT_ev_t : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 2 (partialT witnessA) (ε₁, t, s₂) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (ε₁, t, s₂)) t₀ :=
        continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
      exact hc.tendsto.eventually (hT_cd.eventually (by simp))
    have hA_ev_t : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 3 witnessA (ε₁, t, s₂) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (ε₁, t, s₂)) t₀ :=
        continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
      exact hc.tendsto.eventually (hAcd_p.eventually (by simp))
    have hd2_ev : (fun t ↦ iteratedDeriv 2 fA t) =ᶠ[𝓝 t₀]
        fun t ↦ partialT (partialT witnessA) (ε₁, t, s₂) := by
      have hd1_ev : (fun t ↦ deriv fA t) =ᶠ[𝓝 t₀] fun t ↦ partialT witnessA (ε₁, t, s₂) := by
        filter_upwards [hA_ev_t] with t ht
        have hdiff : DifferentiableAt ℝ witnessA (ε₁, t, s₂) := ht.differentiableAt (by simp)
        have hL : HasDerivAt (fun r : ℝ ↦ (ε₁, r, s₂)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t :=
          (hasDerivAt_const t ε₁).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t s₂))
        exact (hdiff.hasFDerivAt.comp_hasDerivAt t hL).deriv
      filter_upwards [hd1_ev.eventually_nhds, hT_ev_t] with t h1t hTt
      have hdiffT : DifferentiableAt ℝ (partialT witnessA) (ε₁, t, s₂) :=
        hTt.differentiableAt (by simp)
      have hL : HasDerivAt (fun r : ℝ ↦ (ε₁, r, s₂)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_const t ε₁).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t s₂))
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq h1t]
      exact (hdiffT.hasFDerivAt.comp_hasDerivAt t hL).deriv
    have hdiffTT : DifferentiableAt ℝ (partialT (partialT witnessA)) (ε₁, t₀, s₂) :=
      hTT_cd.differentiableAt (by simp)
    have hL : HasDerivAt (fun t : ℝ ↦ (ε₁, t, s₂)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ ε₁).prodMk ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s₂))
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hd2_ev]
    have h3e_raw := (hdiffTT.hasFDerivAt.comp_hasDerivAt t₀ hL).deriv
    have h3e : deriv (fun t ↦ partialT (partialT witnessA) (ε₁, t, s₂)) t₀ =
        partialT (partialT (partialT witnessA)) (ε₁, t₀, s₂) := h3e_raw
    rw [h3e]
    exact hA3_p
  have htInv_cd3 : ContDiffAt ℝ 3 tInv k₀ := htInv_cd_ω.of_le (by decide)
  rw [← htInv_self] at hfA_cd hfA1 hfA2 hfA3
  obtain ⟨hcomp1, hcomp2, hcomp3⟩ :=
    iteratedDeriv3_comp_of_crit12 hfA_cd htInv_cd3 hfA1 hfA2
  have hact1_ev : (fun k' ↦ actionDeriv1 σ k' û) =ᶠ[𝓝 k₀]
      fun k' ↦ deriv (fun k'' ↦ periodicAction σ k'' (û k'')) k' := by
    filter_upwards [hI_open.mem_nhds hk0_I] with k' hk'
    exact (hasDerivAt_periodicAction_eq_actionDeriv1 hI_open hk'
      (hu_cd.of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)) le_rfl).deriv.symm
  have hact2_ev : (fun k' ↦ actionDeriv2 σ k' û) =ᶠ[𝓝 k₀]
      fun k' ↦ deriv (fun k'' ↦ actionDeriv1 σ k'' û) k' := by
    filter_upwards [hI_open.mem_nhds hk0_I] with k' hk'
    exact (hasDerivAt_actionDeriv1_eq_actionDeriv2 hI_open hk'
      (hu_cd.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ ∞)) le_rfl).deriv.symm
  have hact1 : actionDeriv1 σ k₀ û = 0 := by
    rw [hact1_ev.eq_of_nhds, Filter.EventuallyEq.deriv_eq hA_ev]
    change deriv (fun k' ↦ ε₁ ^ 4 * (fA ∘ tInv) k') k₀ = 0
    rw [deriv_const_mul _ (((hfA_cd.differentiableAt (by simp)).comp k₀
      (htInv_cd3.differentiableAt (by simp)))), hcomp1, mul_zero]
  have hact2 : actionDeriv2 σ k₀ û = 0 := by
    have hd1_action : (fun k'' ↦ actionDeriv1 σ k'' û) =ᶠ[𝓝 k₀]
        deriv (fun k''' ↦ ε₁ ^ 4 * (fA ∘ tInv) k''') :=
      hact1_ev.trans (Filter.EventuallyEq.deriv hA_ev)
    rw [hact2_ev.eq_of_nhds, Filter.EventuallyEq.deriv_eq hd1_action]
    rw [← iteratedDeriv_one (f := fun k''' ↦ ε₁ ^ 4 * (fA ∘ tInv) k'''), ← iteratedDeriv_succ]
    change iteratedDeriv 2 (fun k' ↦ ε₁ ^ 4 * (fA ∘ tInv) k') k₀ = 0
    rw [iteratedDeriv_const_mul_field, hcomp2, mul_zero]
  have hact3 : 6 / ε₁ ^ 2 ≤ actionDeriv3 σ k₀ û := by
    have hd3 := (hasDerivAt_actionDeriv2_eq_actionDeriv3 (σ := σ) hI_open hk0_I
      (hu_cd.of_le (by simp : ((5 : ℕ) : WithTop ℕ∞) ≤ ∞)) le_rfl).deriv.symm
    have hd1_action : (fun k'' ↦ actionDeriv1 σ k'' û) =ᶠ[𝓝 k₀]
        deriv (fun k''' ↦ ε₁ ^ 4 * (fA ∘ tInv) k''') :=
      hact1_ev.trans (Filter.EventuallyEq.deriv hA_ev)
    have hd2_action : (fun k' ↦ actionDeriv2 σ k' û) =ᶠ[𝓝 k₀]
        deriv (deriv (fun k''' ↦ ε₁ ^ 4 * (fA ∘ tInv) k''')) :=
      hact2_ev.trans (Filter.EventuallyEq.deriv hd1_action)
    rw [hd3, Filter.EventuallyEq.deriv_eq hd2_action]
    have hid3 : iteratedDeriv 3 (fun k' ↦ ε₁ ^ 4 * (fA ∘ tInv) k') k₀ =
        ε₁ ^ 4 * iteratedDeriv 3 (fA ∘ tInv) k₀ := iteratedDeriv_const_mul_field _ _
    have hid3' : deriv (deriv (deriv (fun k''' ↦ ε₁ ^ 4 * (fA ∘ tInv) k'''))) k₀ =
        iteratedDeriv 3 (fun k' ↦ ε₁ ^ 4 * (fA ∘ tInv) k') k₀ := by
      rw [← iteratedDeriv_one (f := fun k''' ↦ ε₁ ^ 4 * (fA ∘ tInv) k'''),
        ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    rw [hid3', hid3, hcomp3]
    have he2_pos : 0 < ε₁ ^ 2 := pow_pos hε_pos 2
    have hd_cubed : deriv tInv k₀ ^ 3 ≤ -(1 / (2 * ε₁ ^ 2)) ^ 3 := by
      have hc1 : 1 / (2 * ε₁ ^ 2) ≤ -deriv tInv k₀ := by linarith [hdt_bounds.1]
      have hc3 : (1 / (2 * ε₁ ^ 2)) ^ 3 ≤ (-deriv tInv k₀) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hc1 3
      rw [show (-deriv tInv k₀) ^ 3 = -(deriv tInv k₀ ^ 3) by ring] at hc3
      linarith
    have hprod : (-(48 : ℝ)) * (-(1 / (2 * ε₁ ^ 2)) ^ 3) ≤
        iteratedDeriv 3 fA (tInv k₀) * deriv tInv k₀ ^ 3 := by
      have hneg_a3 : (0 : ℝ) ≤ -iteratedDeriv 3 fA (tInv k₀) := by linarith [hfA3]
      have hneg_d3 : (1 / (2 * ε₁ ^ 2)) ^ 3 ≤ -(deriv tInv k₀ ^ 3) := by linarith
      have hmul_pos : 48 * (1 / (2 * ε₁ ^ 2)) ^ 3 ≤
          (-iteratedDeriv 3 fA (tInv k₀)) * (-(deriv tInv k₀ ^ 3)) :=
        mul_le_mul (by linarith [hfA3]) hneg_d3 (by positivity) hneg_a3
      linarith
    calc 6 / ε₁ ^ 2 = ε₁ ^ 4 * (-(48 : ℝ) * (-(1 / (2 * ε₁ ^ 2)) ^ 3)) := by
          field_simp [he2_pos.ne']; ring
      _ ≤ ε₁ ^ 4 * (iteratedDeriv 3 fA (tInv k₀) * deriv tInv k₀ ^ 3) := by
          gcongr
  have ht0_bounds : (1 / 2 : ℝ) ≤ tInv k₀ ∧ tInv k₀ ≤ 2 := by
    rw [htInv_self]
    have := abs_sub_le_iff.mp ht_p
    constructor <;> linarith
  have hkap0_abs : |witnessKap ε₁ (tInv k₀) s₂| ≤ 1 := by
    rw [htInv_self]
    have := abs_sub_le_iff.mp hkap_p
    rw [abs_le]; constructor <;> linarith
  have hw0_norm : ‖witnessWPerp ε₁ (tInv k₀) s₂‖ ≤ ‖w0Perp‖ + 1 := by
    rw [htInv_self]
    have hle : ‖witnessWPerp ε₁ t₀ s₂‖ ≤
        ‖witnessWPerp ε₁ t₀ s₂ - w0Perp‖ + ‖w0Perp‖ := by
      simpa [sub_add_cancel] using norm_add_le (witnessWPerp ε₁ t₀ s₂ - w0Perp) w0Perp
    linarith
  have hw0_diff : ‖witnessWPerp ε₁ (tInv k₀) s₂ - w0Perp‖ ≤ 1 / 100 := by
    rwa [htInv_self]
  have hu_even : ∀ k' ∈ I, ∀ z, û k' (-z) = û k' z := fun k' _ z ↦ by
    dsimp [û]
    have hcos : Real.cos (-z) = Real.cos z := Real.cos_neg z
    have hperp : evalCosPerp (witnessWPerp ε₁ (tInv k') s₂) (-z) =
        evalCosPerp (witnessWPerp ε₁ (tInv k') s₂) z := by
      simp_rw [evalCosPerp_apply, mul_neg, Real.cos_neg]
    rw [hcos, hperp]
  have hw_deriv_bd :
      DifferentiableAt ℝ (fun k' ↦ witnessWPerp ε₁ (tInv k') s₂) k₀ ∧
        ‖deriv (fun k' ↦ witnessWPerp ε₁ (tInv k') s₂) k₀‖ ≤ (2 * M_sol) / ε₁ ^ 2 := by
    have hdiff_sol : DifferentiableAt ℝ witnessSol (ε₁, t₀, s₂) :=
      (hsol_at_t₀.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω)).differentiableAt one_ne_zero
    have h_emb : HasDerivAt (fun t ↦ (ε₁, t, s₂)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ ε₁).prodMk ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s₂))
    have hd_sol_raw := hdiff_sol.hasFDerivAt.comp_hasDerivAt t₀ h_emb
    have hd_w_raw := hasFDerivAt_snd.comp_hasDerivAt t₀ hd_sol_raw
    have hd_w_t : HasDerivAt (fun t ↦ witnessWPerp ε₁ t s₂)
        (fderiv ℝ witnessSol (ε₁, t₀, s₂) (0, 1, 0)).2 t₀ := by
      simpa [Function.comp_def, witnessWPerp_apply] using hd_w_raw
    have hd_t : HasDerivAt tInv (deriv tInv k₀) k₀ :=
      ((htInv_cd_ω.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω)).differentiableAt
        one_ne_zero).hasDerivAt
    rw [← htInv_self] at hd_w_t
    have hd_wk : HasDerivAt (fun k' ↦ witnessWPerp ε₁ (tInv k') s₂)
        (deriv tInv k₀ • (fderiv ℝ witnessSol (ε₁, tInv k₀, s₂) (0, 1, 0)).2) k₀ :=
      hd_w_t.scomp k₀ hd_t
    refine ⟨hd_wk.differentiableAt, ?_⟩
    rw [hd_wk.deriv, norm_smul, Real.norm_eq_abs]
    have hdt_abs : |deriv tInv k₀| ≤ 2 / ε₁ ^ 2 := by
      have hpos1 : (0 : ℝ) ≤ 1 / (2 * ε₁ ^ 2) := by positivity
      have hpos2 : (0 : ℝ) ≤ 2 / ε₁ ^ 2 := by positivity
      rw [abs_le]; constructor <;> linarith [hdt_bounds.1, hdt_bounds.2]
    have hfd_w : ‖(fderiv ℝ witnessSol (ε₁, tInv k₀, s₂) (0, 1, 0)).2‖ ≤ M_sol := by
      rw [htInv_self]
      have h1 : ‖(fderiv ℝ witnessSol (ε₁, t₀, s₂) (0, 1, 0)).2‖ ≤
          ‖fderiv ℝ witnessSol (ε₁, t₀, s₂) (0, 1, 0)‖ := norm_snd_le _
      have h2 : ‖fderiv ℝ witnessSol (ε₁, t₀, s₂) (0, 1, 0)‖ ≤
          ‖fderiv ℝ witnessSol (ε₁, t₀, s₂)‖ * ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h3 : ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ = 1 := by
        simp [Prod.norm_def]
      rw [h3, mul_one] at h2
      exact h1.trans (h2.trans hfderiv_p)
    calc |deriv tInv k₀| * ‖(fderiv ℝ witnessSol (ε₁, tInv k₀, s₂) (0, 1, 0)).2‖
        ≤ (2 / ε₁ ^ 2) * M_sol := mul_le_mul hdt_abs hfd_w (norm_nonneg _) (by positivity)
      _ = (2 * M_sol) / ε₁ ^ 2 := by ring
  exact ⟨I, k₀, σ, s₂, tInv, hI_open, hk0_I, hk_bounds.1, hk_bounds.2, rfl, hs2_abs, hσ_abs,
    htInv_cd_I, hu_cd, hper, hres, hact1, hact2, hact3, ht0_bounds.1, ht0_bounds.2,
    by rw [htInv_self]; exact ht_p, hs2_p,
    by rw [htInv_self], hkap0_abs, by rw [htInv_self]; exact hkap_p, hw0_norm, hw0_diff,
    hdt_bounds.1, hdt_bounds.2, hu_even, hw_deriv_bd.1, hw_deriv_bd.2⟩

end WitnessDegeneracy

end Papers.arxiv_2602_05680
