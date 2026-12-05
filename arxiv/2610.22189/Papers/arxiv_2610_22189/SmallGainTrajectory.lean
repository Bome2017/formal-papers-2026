module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22189.MatrixResolvent
public import Papers.arxiv_2610_22189.FrictionFadingMemory

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Trajectory-Level Characteristic and Small-Gain Resolvent Bounds

This module formalizes the initial/input vectors, characteristic-line
Duhamel estimates, and the causal resolvent trajectory bound on `riemannBox` from
`arXiv:2610.22189v3` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix MeasureTheory

/-! ### 4a. Input vectors, characteristic Duhamel bounds, and causal resolvent estimate -/

/-- Initial subsystem-norm vector `W₀ = [‖w_{1,0}‖, ‖w_{2,0}‖, ‖w_{3,0}‖, ‖w_{4,0}‖]^T`. -/
def initSubsysNormVec (w₀ : ℝ → Fin 8 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ riemannSubsysNorm w₀ i

@[simp]
theorem initSubsysNormVec_apply (w₀ : ℝ → Fin 8 → ℝ) (i : Fin 4) :
    initSubsysNormVec w₀ i = riemannSubsysNorm w₀ i := by rfl

/-- Causal exogenous input vector `β_causal(t)` on `[0, t]`. -/
def causalInputVec {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂) (μ₁ μ₂ : ℝ → ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![R.constCf1 μ₁ μ₂ X₀, riemannFullL2Norm (fun z ↦ Gsrc 0 0 z),
    sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)]

@[simp]
theorem causalInputVec_zero {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂) (μ₁ μ₂ : ℝ → ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) (t : ℝ) :
    causalInputVec R μ₁ μ₂ Gsrc H U X₀ t 0 = R.constCf1 μ₁ μ₂ X₀ := by rfl

@[simp]
theorem causalInputVec_one {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂) (μ₁ μ₂ : ℝ → ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) (t : ℝ) :
    causalInputVec R μ₁ μ₂ Gsrc H U X₀ t 1 = riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) := by rfl

@[simp]
theorem causalInputVec_two {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂) (μ₁ μ₂ : ℝ → ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) (t : ℝ) :
    causalInputVec R μ₁ μ₂ Gsrc H U X₀ t 2 =
      sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t) := by rfl

/-- Global exogenous input vector `β` on `[0, ∞)`. -/
def globalInputVec {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂) (μ₁ μ₂ : ℝ → ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) : Fin 3 → ℝ :=
  ![R.constCf1 μ₁ μ₂ X₀, riemannFullL2Norm (fun z ↦ Gsrc 0 0 z),
    sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ))]

@[simp]
theorem globalInputVec_zero {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂) (μ₁ μ₂ : ℝ → ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) :
    globalInputVec R μ₁ μ₂ Gsrc H U X₀ 0 = R.constCf1 μ₁ μ₂ X₀ := by rfl

@[simp]
theorem globalInputVec_one {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂) (μ₁ μ₂ : ℝ → ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) :
    globalInputVec R μ₁ μ₂ Gsrc H U X₀ 1 = riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) := by rfl

@[simp]
theorem globalInputVec_two {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂) (μ₁ μ₂ : ℝ → ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) :
    globalInputVec R μ₁ μ₂ Gsrc H U X₀ 2 =
      sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) := by rfl

/-- Pointwise axial-velocity bound `|(v 3 + v 7) / 2| ≤ riemannVelCoeff * ‖riemannPair v 3‖`. -/
theorem abs_vel_le_riemannVelCoeff_mul_pair (v : Fin 8 → ℝ) :
    |(v 3 + v 7) / 2| ≤ riemannVelCoeff * ‖riemannPair v 3‖ := by
  change |(wPos v 3 + wNeg v 3) / 2| ≤ 1 / Real.sqrt 2 * ‖riemannPair v 3‖
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, norm_riemannPair_sq,
    div_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (wPos v 3 - wNeg v 3)]

/-- Componentwise bound on symmetric outgoing/ingoing Riemann pairs
`|wPos g i|, |wNeg g i| ≤ ‖riemannPair g i‖ / √2`. -/
theorem abs_wPos_wNeg_le_of_symm_pair {g : Fin 8 → ℝ} {i : Fin 4}
    (hg : wPos g i = wNeg g i) :
    |wPos g i| ≤ ‖riemannPair g i‖ / √2 ∧ |wNeg g i| ≤ ‖riemannPair g i‖ / √2 := by
  have hpos : |wPos g i| ≤ ‖riemannPair g i‖ / √2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, div_pow, sq_sqrt zero_le_two,
      norm_riemannPair_sq, ← hg]
    linarith
  exact ⟨hpos, hg ▸ hpos⟩

/-- Strict lower bound `1 < η i c` for any three-way reciprocal convex partition
`IsEtaPartition η`. -/
theorem one_lt_eta_of_isEtaPartition {η : Fin 4 → Fin 3 → ℝ} (hη : IsEtaPartition η)
    (i : Fin 4) (c : Fin 3) : 1 < η i c := by
  obtain ⟨hη_pos, hη_sum⟩ := isEtaPartition_iff.mp hη
  have hsum := hη_sum i
  rw [Fin.sum_univ_three] at hsum
  have hp0 := inv_pos.mpr (hη_pos i 0)
  have hp1 := inv_pos.mpr (hη_pos i 1)
  have hp2 := inv_pos.mpr (hη_pos i 2)
  have hinv_lt : (η i c)⁻¹ < 1 := by fin_cases c <;> dsimp <;> linarith
  have hmul := mul_lt_mul_of_pos_left hinv_lt (hη_pos i c)
  rwa [mul_inv_cancel₀ (hη_pos i c).ne', mul_one] at hmul

/-- Continuity in time of the spatial subsystem norm `t ↦ riemannSubsysNorm (fun z ↦ w z t) i`
on `[0, T]`. -/
theorem continuousOn_riemannSubsysNorm {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hw : ∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 m) (Icc 0 1 ×ˢ Icc 0 T)) (i : Fin 4) :
    ContinuousOn (fun t ↦ riemannSubsysNorm (fun z ↦ w z t) i) (Icc 0 T) := by
  set φ : ℝ × ℝ → ℝ := fun p ↦ ‖riemannPair (w p.1 p.2) i‖
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
    (((hw ⟨i.1, by omega⟩).pow 2).add ((hw ⟨i.1 + 4, by omega⟩).pow 2)).sqrt.congr fun p _ ↦ by
      dsimp only [φ]
      rw [← sqrt_sq (norm_nonneg _), norm_riemannPair_sq]; rfl
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hφ_cont
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t₂ ht₂ hdist ↦ ?_⟩
  have hslice : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (fun z ↦ w z t) (Icc 0 1) := fun t ht ↦
    continuousOn_pi.mpr fun m ↦ (hw m).comp (continuousOn_id.prodMk continuousOn_const)
      fun z hz ↦ ⟨hz, ht⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hle_dir {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (hab : dist a b < δ) :
      riemannSubsysNorm (fun z ↦ w z a) i ≤ riemannSubsysNorm (fun z ↦ w z b) i + ε / 2 := by
    rw [riemannSubsysNorm_def]
    refine csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸ ?_
    have hd : dist (z, a) (z, b) < δ := by simpa [Prod.dist_eq, dist_self, dist_nonneg] using hab
    have hc := abs_lt.mp (Real.dist_eq _ _ ▸ hball (z, a) ⟨hz, ha⟩ (z, b) ⟨hz, hb⟩ hd)
    have hzb := norm_riemannPair_le_riemannSubsysNorm (hslice b hb) i hz
    dsimp [φ] at hc; linarith
  have h12 := hle_dir ht₂ ht₁ hdist
  have h21 := hle_dir ht₁ ht₂ (dist_comm t₁ t₂ ▸ hdist)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Exponentially weighted integral estimate along a characteristic segment `[a, s]` of length
`s - a ≤ L⁻¹`. -/
theorem exp_char_integral_bound {a s δ L Msrc : ℝ} {g : ℝ → ℝ}
    (hδ : 0 ≤ δ) (_hL : 0 < L) (hM : 0 ≤ Msrc) (has : a ≤ s) (hlen : s - a ≤ L⁻¹)
    (hg : ∀ u ∈ Ioc a s, Real.exp (δ * u) * |g u| ≤ Msrc / √2) :
    Real.exp (δ * s) * |∫ u in a..s, g u| ≤ Real.exp (δ / L) * (L⁻¹ * Msrc / √2) := by
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := s) (f := g) (C := Real.exp (-(δ * s)) * Real.exp (δ / L) * (Msrc / √2))
    fun u hu ↦ by
      rw [uIoc_of_le has] at hu
      rw [Real.norm_eq_abs]
      have hsu : δ * (s - u) ≤ δ / L := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by linarith [hu.1]) hδ
      have hexp : Real.exp (δ * (s - u)) ≤ Real.exp (δ / L) := Real.exp_le_exp.mpr hsu
      have hprod := mul_le_mul hexp (hg u hu) (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
        (Real.exp_nonneg _)
      have hid : Real.exp (δ * (s - u)) * (Real.exp (δ * u) * |g u|) =
          Real.exp (δ * s) * |g u| := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hid] at hprod
      have hm := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg (-(δ * s)))
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
        ← mul_assoc] at hm
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr has)] at hint
  have hm := mul_le_mul_of_nonneg_left hint (Real.exp_nonneg (δ * s))
  have hcan : Real.exp (δ * s) *
      (Real.exp (-(δ * s)) * Real.exp (δ / L) * (Msrc / √2) * (s - a)) =
      Real.exp (δ / L) * ((s - a) * Msrc / √2) := by
    have he0 : Real.exp (δ * s) * Real.exp (-(δ * s)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp (δ * s) * (Real.exp (-(δ * s)) * Real.exp (δ / L) * (Msrc / √2) * (s - a))
          = (Real.exp (δ * s) * Real.exp (-(δ * s))) *
              (Real.exp (δ / L) * ((s - a) * Msrc / √2)) := by ring
      _ = Real.exp (δ / L) * ((s - a) * Msrc / √2) := by rw [he0, one_mul]
  rw [hcan] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlen hM) (sqrt_nonneg 2))
    (Real.exp_nonneg _))

/-- Exponentially weighted Duhamel bound on `riemannSubsysNorm (fun z ↦ w z s) i` for
generalised characteristic solutions along `[0, T]`. -/
theorem subsysNorm_exp_le_of_generalisedSolutionOn {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T s δ ϱ Mbc Msrc : ℝ} {i : Fin 4}
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hsol : IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T)
    (hs : s ∈ Icc (0 : ℝ) T) (hδ0 : 0 ≤ δ) (hδϱ : δ ≤ ϱ) (hMbc : 0 ≤ Mbc) (hMsrc : 0 ≤ Msrc)
    (hbc : ∀ u ∈ Icc (0 : ℝ) s,
      Real.exp (δ * u) * ‖riemannPair (H (wPos (w 1 u)) (wNeg (w 0 u)) (U u)) i‖ ≤ Mbc)
    (hsrc : ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) s,
      Real.exp (δ * u) * ‖riemannPair (Gsrc (X ζ u) (w ζ u) ζ) i‖ ≤ Msrc) :
    Real.exp (δ * s) * riemannSubsysNorm (fun z ↦ w z s) i ≤
      √2 * Real.exp (ϱ / lam i) * riemannSubsysNorm w₀ i +
        Real.exp (δ / lam i) * (√2 * Mbc + (lam i)⁻¹ * Msrc) := by
  have hl := hlam i
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set B := Real.exp (ϱ / lam i) * riemannSubsysNorm w₀ i +
    Real.exp (δ / lam i) * Mbc + Real.exp (δ / lam i) * ((lam i)⁻¹ * Msrc / √2)
  have hB_nn : 0 ≤ B := add_nonneg (add_nonneg
    (mul_nonneg (Real.exp_nonneg _) (riemannSubsysNorm_nonneg w₀ i))
    (mul_nonneg (Real.exp_nonneg _) hMbc)) (by positivity)
  have hpt : ∀ z ∈ Icc (0 : ℝ) 1, Real.exp (δ * s) * ‖riemannPair (w z s) i‖ ≤ √2 * B := by
    intro z hz
    have hpos_b : Real.exp (δ * s) * |wPos (w z s) i| ≤ B := by
      have hpde := hsol.pde_pos_eq z hz s hs i
      split_ifs at hpde with hτ
      · have hτ' : s - z / lam i ≤ 0 := hτ
        have hslen : s - 0 ≤ (lam i)⁻¹ := by
          have : s ≤ z / lam i := sub_nonpos.mp hτ'
          simpa [one_div] using this.trans (div_le_div_of_nonneg_right hz.2 hl.le)
        have hexp_ic : Real.exp (δ * s) ≤ Real.exp (ϱ / lam i) := Real.exp_le_exp.mpr <| by
          have : δ * s ≤ ϱ * (lam i)⁻¹ := mul_le_mul hδϱ (by linarith) hs.1 (hδ0.trans hδϱ)
          simpa [div_eq_mul_inv] using this
        have hz0 := charPos_mem_Icc_of_hitPos_nonpos hl hz ⟨le_rfl, hs.1⟩ hτ
        have hic_val : |wPos (w₀ (charPos lam i z s 0)) i| ≤ riemannSubsysNorm w₀ i := by
          have h1 : |riemannPair (w₀ (charPos lam i z s 0)) i 0| ≤
              ‖riemannPair (w₀ (charPos lam i z s 0)) i‖ :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (riemannPair (w₀ (charPos lam i z s 0)) i) 0)
          rw [riemannPair_zero] at h1
          exact h1.trans (norm_riemannPair_le_riemannSubsysNorm hw₀_cont i hz0)
        have hint := exp_char_integral_bound hδ0 hl hMsrc hs.1 hslen fun u hu ↦ by
          have hzu := charPos_mem_Icc_of_hitPos_nonpos hl hz ⟨hu.1.le, hu.2⟩ hτ
          have hsym := (abs_wPos_wNeg_le_of_symm_pair
            (hG_symm (X (charPos lam i z s u) u) (w (charPos lam i z s u) u)
              (charPos lam i z s u) hzu)).1
          exact (mul_le_mul_of_nonneg_left hsym (Real.exp_nonneg _)).trans
            ((mul_div_assoc _ _ _).symm.trans_le
              (div_le_div_of_nonneg_right (hsrc _ hzu u ⟨hu.1.le, hu.2⟩) (sqrt_nonneg 2)))
        have habs : |wPos (w z s) i| ≤ |wPos (w₀ (charPos lam i z s 0)) i| +
            |∫ u in (0 : ℝ)..s, wPos (Gsrc (X (charPos lam i z s u) u)
              (w (charPos lam i z s u) u) (charPos lam i z s u)) i| :=
          hpde ▸ abs_add_le _ _
        have hm := mul_le_mul_of_nonneg_left habs (Real.exp_nonneg (δ * s))
        rw [mul_add] at hm
        have hm1 := mul_le_mul hexp_ic hic_val (abs_nonneg _) (Real.exp_nonneg _)
        dsimp [B]; linarith [mul_nonneg (Real.exp_nonneg (δ / lam i)) hMbc]
      · push Not at hτ
        have hτ_def : hitPos lam i z s = s - z / lam i := rfl
        have hτ_le_s : hitPos lam i z s ≤ s := by rw [hτ_def]; linarith [div_nonneg hz.1 hl.le]
        have hslen : s - hitPos lam i z s ≤ (lam i)⁻¹ := by
          rw [hτ_def, sub_sub_cancel]; simpa [one_div] using div_le_div_of_nonneg_right hz.2 hl.le
        have hbc_pt : Real.exp (δ * s) *
            |wPos (H (wPos (w 1 (hitPos lam i z s))) (wNeg (w 0 (hitPos lam i z s)))
              (U (hitPos lam i z s))) i| ≤ Real.exp (δ / lam i) * Mbc := by
          have h1 : |riemannPair (H (wPos (w 1 (hitPos lam i z s)))
              (wNeg (w 0 (hitPos lam i z s))) (U (hitPos lam i z s))) i 0| ≤
              ‖riemannPair (H (wPos (w 1 (hitPos lam i z s)))
                (wNeg (w 0 (hitPos lam i z s))) (U (hitPos lam i z s))) i‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
          rw [riemannPair_zero] at h1
          have hexp_d : Real.exp (δ * (s - hitPos lam i z s)) ≤ Real.exp (δ / lam i) :=
            Real.exp_le_exp.mpr (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hslen hδ0)
          have h2 := (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (δ * hitPos lam i z s))).trans
            (hbc _ ⟨hτ.le, hτ_le_s⟩)
          simpa [← mul_assoc, ← Real.exp_add, show δ * (s - hitPos lam i z s) +
            δ * hitPos lam i z s = δ * s by ring] using
            mul_le_mul hexp_d h2 (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
              (Real.exp_nonneg _)
        have hint := exp_char_integral_bound hδ0 hl hMsrc hτ_le_s hslen fun u hu ↦ by
          have hzu := charPos_mem_Icc_of_hitPos_nonneg hl hz ⟨hu.1.le, hu.2⟩
          have hsym := (abs_wPos_wNeg_le_of_symm_pair
            (hG_symm (X (charPos lam i z s u) u) (w (charPos lam i z s u) u)
              (charPos lam i z s u) hzu)).1
          exact (mul_le_mul_of_nonneg_left hsym (Real.exp_nonneg _)).trans
            ((mul_div_assoc _ _ _).symm.trans_le
              (div_le_div_of_nonneg_right
                (hsrc _ hzu u ⟨(hτ.trans hu.1).le, hu.2⟩) (sqrt_nonneg 2)))
        have habs : |wPos (w z s) i| ≤
            |wPos (H (wPos (w 1 (hitPos lam i z s))) (wNeg (w 0 (hitPos lam i z s)))
              (U (hitPos lam i z s))) i| +
            |∫ u in hitPos lam i z s..s, wPos (Gsrc (X (charPos lam i z s u) u)
              (w (charPos lam i z s u) u) (charPos lam i z s u)) i| :=
          hpde ▸ abs_add_le _ _
        have hm := mul_le_mul_of_nonneg_left habs (Real.exp_nonneg (δ * s))
        rw [mul_add] at hm
        dsimp [B]
        linarith [mul_nonneg (Real.exp_nonneg (ϱ / lam i)) (riemannSubsysNorm_nonneg w₀ i)]
    have hneg_b : Real.exp (δ * s) * |wNeg (w z s) i| ≤ B := by
      have hpde := hsol.pde_neg_eq z hz s hs i
      split_ifs at hpde with hτ
      · have hτ' : s - (1 - z) / lam i ≤ 0 := hτ
        have hslen : s - 0 ≤ (lam i)⁻¹ := by
          have : s ≤ (1 - z) / lam i := sub_nonpos.mp hτ'
          rw [sub_zero, ← one_div]
          exact this.trans (div_le_div_of_nonneg_right (sub_le_self 1 hz.1) hl.le)
        have hexp_ic : Real.exp (δ * s) ≤ Real.exp (ϱ / lam i) := Real.exp_le_exp.mpr <| by
          have : δ * s ≤ ϱ * (lam i)⁻¹ := mul_le_mul hδϱ (by linarith) hs.1 (hδ0.trans hδϱ)
          simpa [div_eq_mul_inv] using this
        have hz0 := charNeg_mem_Icc_of_hitNeg_nonpos hl hz ⟨le_rfl, hs.1⟩ hτ
        have hic_val : |wNeg (w₀ (charNeg lam i z s 0)) i| ≤ riemannSubsysNorm w₀ i := by
          have h1 : |riemannPair (w₀ (charNeg lam i z s 0)) i 1| ≤
              ‖riemannPair (w₀ (charNeg lam i z s 0)) i‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1
          rw [riemannPair_one] at h1
          exact h1.trans (norm_riemannPair_le_riemannSubsysNorm hw₀_cont i hz0)
        have hint := exp_char_integral_bound hδ0 hl hMsrc hs.1 hslen fun u hu ↦ by
          have hzu := charNeg_mem_Icc_of_hitNeg_nonpos hl hz ⟨hu.1.le, hu.2⟩ hτ
          have hsym := (abs_wPos_wNeg_le_of_symm_pair
            (hG_symm (X (charNeg lam i z s u) u) (w (charNeg lam i z s u) u)
              (charNeg lam i z s u) hzu)).2
          exact (mul_le_mul_of_nonneg_left hsym (Real.exp_nonneg _)).trans
            ((mul_div_assoc _ _ _).symm.trans_le
              (div_le_div_of_nonneg_right (hsrc _ hzu u ⟨hu.1.le, hu.2⟩) (sqrt_nonneg 2)))
        have habs : |wNeg (w z s) i| ≤ |wNeg (w₀ (charNeg lam i z s 0)) i| +
            |∫ u in (0 : ℝ)..s, wNeg (Gsrc (X (charNeg lam i z s u) u)
              (w (charNeg lam i z s u) u) (charNeg lam i z s u)) i| :=
          hpde ▸ abs_add_le _ _
        have hm := mul_le_mul_of_nonneg_left habs (Real.exp_nonneg (δ * s))
        rw [mul_add] at hm
        have hm1 := mul_le_mul hexp_ic hic_val (abs_nonneg _) (Real.exp_nonneg _)
        dsimp [B]; linarith [mul_nonneg (Real.exp_nonneg (δ / lam i)) hMbc]
      · push Not at hτ
        have hτ_def : hitNeg lam i z s = s - (1 - z) / lam i := rfl
        have hτ_le_s : hitNeg lam i z s ≤ s := by
          rw [hτ_def]; linarith [div_nonneg (sub_nonneg.mpr hz.2) hl.le]
        have hslen : s - hitNeg lam i z s ≤ (lam i)⁻¹ := by
          rw [hτ_def, sub_sub_cancel, ← one_div]
          exact div_le_div_of_nonneg_right (by linarith [hz.1]) hl.le
        have hbc_pt : Real.exp (δ * s) *
            |wNeg (H (wPos (w 1 (hitNeg lam i z s))) (wNeg (w 0 (hitNeg lam i z s)))
              (U (hitNeg lam i z s))) i| ≤ Real.exp (δ / lam i) * Mbc := by
          have h1 : |riemannPair (H (wPos (w 1 (hitNeg lam i z s)))
              (wNeg (w 0 (hitNeg lam i z s))) (U (hitNeg lam i z s))) i 1| ≤
              ‖riemannPair (H (wPos (w 1 (hitNeg lam i z s)))
                (wNeg (w 0 (hitNeg lam i z s))) (U (hitNeg lam i z s))) i‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1
          rw [riemannPair_one] at h1
          have hexp_d : Real.exp (δ * (s - hitNeg lam i z s)) ≤ Real.exp (δ / lam i) :=
            Real.exp_le_exp.mpr (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hslen hδ0)
          have h2 := (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (δ * hitNeg lam i z s))).trans
            (hbc _ ⟨hτ.le, hτ_le_s⟩)
          simpa [← mul_assoc, ← Real.exp_add, show δ * (s - hitNeg lam i z s) +
            δ * hitNeg lam i z s = δ * s by ring] using
            mul_le_mul hexp_d h2 (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
              (Real.exp_nonneg _)
        have hint := exp_char_integral_bound hδ0 hl hMsrc hτ_le_s hslen fun u hu ↦ by
          have hzu := charNeg_mem_Icc_of_hitNeg_nonneg hl hz ⟨hu.1.le, hu.2⟩
          have hsym := (abs_wPos_wNeg_le_of_symm_pair
            (hG_symm (X (charNeg lam i z s u) u) (w (charNeg lam i z s u) u)
              (charNeg lam i z s u) hzu)).2
          exact (mul_le_mul_of_nonneg_left hsym (Real.exp_nonneg _)).trans
            ((mul_div_assoc _ _ _).symm.trans_le
              (div_le_div_of_nonneg_right
                (hsrc _ hzu u ⟨(hτ.trans hu.1).le, hu.2⟩) (sqrt_nonneg 2)))
        have habs : |wNeg (w z s) i| ≤
            |wNeg (H (wPos (w 1 (hitNeg lam i z s))) (wNeg (w 0 (hitNeg lam i z s)))
              (U (hitNeg lam i z s))) i| +
            |∫ u in hitNeg lam i z s..s, wNeg (Gsrc (X (charNeg lam i z s u) u)
              (w (charNeg lam i z s u) u) (charNeg lam i z s u)) i| :=
          hpde ▸ abs_add_le _ _
        have hm := mul_le_mul_of_nonneg_left habs (Real.exp_nonneg (δ * s))
        rw [mul_add] at hm
        dsimp [B]
        linarith [mul_nonneg (Real.exp_nonneg (ϱ / lam i)) (riemannSubsysNorm_nonneg w₀ i)]
    rw [← sq_le_sq₀ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (by positivity),
      mul_pow, norm_riemannPair_sq, mul_pow, sq_sqrt zero_le_two]
    have hp2 := pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) hpos_b 2
    have hn2 := pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) hneg_b 2
    rw [mul_pow, sq_abs] at hp2 hn2
    linarith
  have hsup_le : riemannSubsysNorm (fun z ↦ w z s) i ≤ Real.exp (-δ * s) * (√2 * B) := by
    rw [riemannSubsysNorm_def]
    exact csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸ by
      have hm := mul_le_mul_of_nonneg_left (hpt z hz) (Real.exp_nonneg (-δ * s))
      rwa [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul,
        ← neg_mul] at hm
  have hm := mul_le_mul_of_nonneg_left hsup_le (Real.exp_nonneg (δ * s))
  rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at hm
  refine hm.trans_eq ?_
  dsimp [B]
  have hcan : √2 * ((lam i)⁻¹ * Msrc / √2) = (lam i)⁻¹ * Msrc := by
    field_simp [(sqrt_pos.mpr zero_lt_two).ne']
  linear_combination Real.exp (δ / lam i) * hcan

/-- Componentwise Neumann-resolvent trajectory bound on `riemannBox wBar` over `[0, t]`. -/
theorem smallGain_resolvent_bound_on_box {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    {wBar ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ}
    {T t δ ϱ εc εf ε : ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG0_cont : ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1))
    (hG_bound : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (hH_bound : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      wp ∈ riemannBox wBar → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j)
    (hX₀_cont : ∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1))
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hsol : IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w T)
    (ht : t ∈ Icc (0 : ℝ) T)
    (hbox : ∀ s ∈ Icc (0 : ℝ) t, (fun z ↦ w z s) ∈ riemannBox wBar)
    (hδ0 : 0 ≤ δ) (hδϱ : δ ≤ ϱ) (hεc : 0 ≤ εc) (hεf : 0 ≤ εf)
    (hprod_ε : (1 + εc) * (1 + εf) = 1 + ε)
    (hexp_c : ∀ i : Fin 4, Real.exp (δ / lam i) ≤ 1 + εc)
    (hUnit : IsUnit (1 - (1 + ε) • thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)))
    (hRes_nn : ∀ i j,
      0 ≤ ((1 - (1 + ε) • thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) i j)
    (hfric : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) t,
      Real.exp (δ * s) * |X z s (.inl ())| ≤
        (1 + εf) * R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
          (1 + εf) * R.constCf2 μ₂ * riemannVelCoeff *
            sSup ((fun u ↦ Real.exp (δ * u) * riemannSubsysNorm (fun ζ ↦ w ζ u) 3) '' Icc 0 t)) :
    ∀ i : Fin 4,
      riemannSubsysNorm (fun z ↦ w z t) i ≤
        (((1 - (1 + ε) • thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) *ᵥ
          (Real.exp (-δ * t) •
              (aDecayMatrix (fun j ↦ repairedK lam j 0) lam ϱ *ᵥ initSubsysNormVec w₀) +
            (1 + ε) • (bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
              causalInputVec R μ₁ μ₂ Gsrc H U X₀ t))) i := by
  set K := repairedK lam
  set Θ := thetaMatrix K ψ φ φf η (R.constCf2 μ₂)
  set Bw := bGainMatrix K ψ0 φ0 φf η
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0_t : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht.1⟩
  have hCf1_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.1
  have hCf2_nn := (R.constCf2_pos hμ₂_cont).le
  have hG0_nn : 0 ≤ riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) :=
    (norm_nonneg _).trans (norm_toLp_le_riemannFullL2Norm hG0_cont h0_Icc)
  set Wδ : Fin 4 → ℝ := fun j ↦
    sSup ((fun s ↦ Real.exp (δ * s) * riemannSubsysNorm (fun z ↦ w z s) j) '' Icc (0 : ℝ) t)
  have hWδ_bdd : ∀ j : Fin 4,
      BddAbove ((fun s ↦ Real.exp (δ * s) * riemannSubsysNorm (fun z ↦ w z s) j) '' Icc 0 t) :=
    fun j ↦ ⟨Real.exp (δ * t) * max (wBar j) 0, fun _ ⟨s, hs, hse⟩ ↦ hse ▸ mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hδ0))
      (((mem_riemannBox_iff.mp (hbox s hs)).2 j).trans (le_max_left _ _))
      (riemannSubsysNorm_nonneg _ _) (Real.exp_nonneg _)⟩
  have hWδ_nn : ∀ j, 0 ≤ Wδ j := fun j ↦
    (mul_nonneg (Real.exp_nonneg _) (riemannSubsysNorm_nonneg _ _)).trans
      (le_csSup (hWδ_bdd j) ⟨0, h0_t, rfl⟩)
  obtain ⟨MH, hMH⟩ := hH0_bdd
  have hMH_nn : 0 ≤ MH := (norm_nonneg _).trans (hMH ⟨0, le_rfl, rfl⟩)
  set Hδ := sSup ((fun s ↦ Real.exp (δ * s) * ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)
  have hHδ_bdd :
      BddAbove ((fun s ↦ Real.exp (δ * s) * ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t) :=
    ⟨Real.exp (δ * t) * MH, fun _ ⟨s, hs, hse⟩ ↦ hse ▸ mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hδ0))
      (hMH ⟨s, hs.1, rfl⟩) (norm_nonneg _) (Real.exp_nonneg _)⟩
  have hHδ_nn : 0 ≤ Hδ :=
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans (le_csSup hHδ_bdd ⟨0, h0_t, rfl⟩)
  set βδ : Fin 3 → ℝ :=
    ![R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t),
      riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t), Hδ]
  have hlin_delta : ∀ i : Fin 4,
      ((1 - (1 + ε) • Θ) *ᵥ Wδ) i ≤
        (aDecayMatrix (fun j ↦ K j 0) lam ϱ *ᵥ initSubsysNormVec w₀ +
          (1 + ε) • (Bw *ᵥ βδ)) i := by
    intro i
    have hK1_nn : 0 ≤ K i 1 := by simp [K, sqrt_nonneg]
    have hK2_nn : 0 ≤ K i 2 := by simp [K, inv_nonneg.mpr (hlam i).le]
    have hCv_nn : 0 ≤ riemannVelCoeff := div_nonneg zero_le_one (sqrt_nonneg 2)
    set Mbc0 := ψ0 i * Hδ + ∑ j : Fin 4, ψ i j * Wδ j
    set Msrc0 := φ0 i * (riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t)) +
      (∑ j : Fin 4, φ i j * Wδ j) +
      φf i * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
        R.constCf2 μ₂ * riemannVelCoeff * Wδ 3)
    have hMbc0_nn : 0 ≤ Mbc0 := add_nonneg (mul_nonneg (hψ0_nn i) hHδ_nn)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hψ_nn i j) (hWδ_nn j))
    have hMsrc0_nn : 0 ≤ Msrc0 := add_nonneg
      (add_nonneg (mul_nonneg (hφ0_nn i) (mul_nonneg hG0_nn (Real.exp_nonneg _)))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hφ_nn i j) (hWδ_nn j)))
      (mul_nonneg (hφf_nn i) (add_nonneg (mul_nonneg hCf1_nn (Real.exp_nonneg _))
        (mul_nonneg (mul_nonneg hCf2_nn hCv_nn) (hWδ_nn 3))))
    have hWδ_le : Wδ i ≤
        (aDecayMatrix (fun j ↦ K j 0) lam ϱ *ᵥ initSubsysNormVec w₀) i +
          (1 + ε) * ((Θ *ᵥ Wδ) i + (Bw *ᵥ βδ) i) := by
      refine csSup_le ⟨_, ⟨0, h0_t, rfl⟩⟩ fun _ ⟨s, hs, hse⟩ ↦ hse ▸ ?_
      have hduh := subsysNorm_exp_le_of_generalisedSolutionOn hlam hw₀_cont
        (fun Xv wv z hz ↦ hG_symm Xv wv z hz i) hsol ⟨hs.1, hs.2.trans ht.2⟩ hδ0 hδϱ
        hMbc0_nn (mul_nonneg (show 0 ≤ 1 + εf by linarith) hMsrc0_nn)
        (fun u hu ↦ by
          have hut : u ∈ Icc (0 : ℝ) t := ⟨hu.1, hu.2.trans hs.2⟩
          have hb := mul_le_mul_of_nonneg_left (hH_bound _ (U u) (hbox u hut) i)
            (Real.exp_nonneg (δ * u))
          rw [mul_add, Finset.mul_sum] at hb
          refine hb.trans (add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_))
          · rw [← mul_assoc, mul_comm (Real.exp (δ * u)), mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_csSup hHδ_bdd ⟨u, hut, rfl⟩) (hψ0_nn i)
          · rw [← mul_assoc, mul_comm (Real.exp (δ * u)), mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_csSup (hWδ_bdd j) ⟨u, hut, rfl⟩) (hψ_nn i j))
        (fun ζ hζ u hu ↦ by
          have hut : u ∈ Icc (0 : ℝ) t := ⟨hu.1, hu.2.trans hs.2⟩
          have hX_cont : ∀ k, ContinuousOn (fun z ↦ X z u k) (Icc 0 1) := fun k ↦
            (hsol.cont_X k).comp (continuousOn_id.prodMk continuousOn_const)
              fun z hz ↦ ⟨hz, ⟨hut.1, hut.2.trans ht.2⟩⟩
          have hf_sup : Real.exp (δ * u) * sSup ((fun z ↦ |X z u (.inl ())|) '' Icc 0 1) ≤
              (1 + εf) * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
                R.constCf2 μ₂ * riemannVelCoeff * Wδ 3) := by
            have hsup : sSup ((fun z ↦ |X z u (.inl ())|) '' Icc 0 1) ≤
                Real.exp (-(δ * u)) * ((1 + εf) * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
                  R.constCf2 μ₂ * riemannVelCoeff * Wδ 3)) :=
              csSup_le ⟨_, ⟨0, h0_Icc, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸ by
                have hm := mul_le_mul_of_nonneg_left (hfric z hz u hut) (Real.exp_nonneg (-(δ * u)))
                rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
                  show (1 + εf) * R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
                    (1 + εf) * R.constCf2 μ₂ * riemannVelCoeff * Wδ 3 =
                    (1 + εf) * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
                      R.constCf2 μ₂ * riemannVelCoeff * Wδ 3) by ring] at hm
            have hm := mul_le_mul_of_nonneg_left hsup (Real.exp_nonneg (δ * u))
            rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
          have hg := mul_le_mul_of_nonneg_left (hG_bound _ _ hX_cont (hbox u hut) ζ hζ i)
            (Real.exp_nonneg (δ * u))
          rw [mul_add, mul_add, Finset.mul_sum] at hg
          have hexp_ut : Real.exp (δ * u) ≤ Real.exp (δ * t) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hut.2 hδ0)
          have hg1 : Real.exp (δ * u) * (φ0 i * riemannFullL2Norm (fun z ↦ Gsrc 0 0 z)) ≤
              (1 + εf) * (φ0 i * (riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t))) := by
            have hbase : Real.exp (δ * u) * (φ0 i * riemannFullL2Norm (fun z ↦ Gsrc 0 0 z)) ≤
                φ0 i * (riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t)) := by
              have := mul_le_mul_of_nonneg_left hexp_ut (mul_nonneg (hφ0_nn i) hG0_nn)
              linarith [show φ0 i * riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * u) =
                Real.exp (δ * u) * (φ0 i * riemannFullL2Norm (fun z ↦ Gsrc 0 0 z)) by ring,
                show φ0 i * riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t) =
                φ0 i * (riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t)) by ring]
            nlinarith [mul_nonneg (hφ0_nn i) (mul_nonneg hG0_nn (Real.exp_nonneg (δ * t)))]
          have hg2 : (∑ j : Fin 4, Real.exp (δ * u) *
                (φ i j * riemannSubsysNorm (fun z ↦ w z u) j)) ≤
              (1 + εf) * ∑ j : Fin 4, φ i j * Wδ j := by
            have hbase : (∑ j : Fin 4, Real.exp (δ * u) *
                  (φ i j * riemannSubsysNorm (fun z ↦ w z u) j)) ≤
                ∑ j : Fin 4, φ i j * Wδ j := Finset.sum_le_sum fun j _ ↦ by
              rw [← mul_assoc, mul_comm (Real.exp (δ * u)), mul_assoc]
              exact mul_le_mul_of_nonneg_left (le_csSup (hWδ_bdd j) ⟨u, hut, rfl⟩) (hφ_nn i j)
            nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
              mul_nonneg (hφ_nn i j) (hWδ_nn j)]
          have hg3 : Real.exp (δ * u) * (φf i * sSup ((fun z ↦ |X z u (.inl ())|) '' Icc 0 1)) ≤
              (1 + εf) * (φf i * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
                R.constCf2 μ₂ * riemannVelCoeff * Wδ 3)) := by
            rw [← mul_assoc, mul_comm (Real.exp (δ * u)), mul_assoc]
            exact (mul_le_mul_of_nonneg_left hf_sup (hφf_nn i)).trans_eq (by ring)
          have hsum_le : Real.exp (δ * u) * (φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ)) +
              (∑ j : Fin 4, Real.exp (δ * u) * (φ i j * riemannSubsysNorm (fun z ↦ w z u) j)) +
              Real.exp (δ * u) * (φf i * sSup ((fun ζ ↦ |X ζ u (.inl ())|) '' Icc 0 1)) ≤
              (1 + εf) * Msrc0 := by
            dsimp [Msrc0]; linarith
          exact hg.trans hsum_le)
      have h1_lt0 := (one_lt_eta_of_isEtaPartition hη i 0).le
      have h1_lt1 := (one_lt_eta_of_isEtaPartition hη i 1).le
      have h1_lt2 := (one_lt_eta_of_isEtaPartition hη i 2).le
      have hpart1 : K i 1 * Mbc0 + K i 2 * ((1 + εf) * Msrc0) ≤
          (1 + εf) * (η i 0 * K i 1 * Mbc0 +
            η i 1 * K i 2 * (φ0 i * (riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t)) +
              ∑ j : Fin 4, φ i j * Wδ j) +
            η i 2 * K i 2 * (φf i * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
              R.constCf2 μ₂ * riemannVelCoeff * Wδ 3))) := by
        have hp0 : K i 1 * Mbc0 ≤ (1 + εf) * (η i 0 * K i 1 * Mbc0) := by
          have : 1 ≤ (1 + εf) * η i 0 := by nlinarith
          nlinarith [mul_nonneg hK1_nn hMbc0_nn]
        have hp12 : K i 2 * Msrc0 ≤
            η i 1 * K i 2 * (φ0 i * (riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t)) +
              ∑ j : Fin 4, φ i j * Wδ j) +
            η i 2 * K i 2 * (φf i * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
              R.constCf2 μ₂ * riemannVelCoeff * Wδ 3)) := by
          dsimp [Msrc0]
          have hs1 : 0 ≤ K i 2 * (φ0 i * (riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) *
              Real.exp (δ * t)) + ∑ j : Fin 4, φ i j * Wδ j) :=
            mul_nonneg hK2_nn (add_nonneg
              (mul_nonneg (hφ0_nn i) (mul_nonneg hG0_nn (Real.exp_nonneg _)))
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hφ_nn i j) (hWδ_nn j)))
          have hs2 : 0 ≤ K i 2 * (φf i * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
              R.constCf2 μ₂ * riemannVelCoeff * Wδ 3)) :=
            mul_nonneg hK2_nn (mul_nonneg (hφf_nn i) (add_nonneg
              (mul_nonneg hCf1_nn (Real.exp_nonneg _))
              (mul_nonneg (mul_nonneg hCf2_nn hCv_nn) (hWδ_nn 3))))
          nlinarith
        linarith [mul_le_mul_of_nonneg_left hp12 (by linarith : 0 ≤ 1 + εf)]
      have hmat_eq : η i 0 * K i 1 * Mbc0 +
            η i 1 * K i 2 * (φ0 i * (riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t)) +
              ∑ j : Fin 4, φ i j * Wδ j) +
            η i 2 * K i 2 * (φf i * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t) +
              R.constCf2 μ₂ * riemannVelCoeff * Wδ 3)) =
          (Θ *ᵥ Wδ) i + (Bw *ᵥ βδ) i := by
        dsimp [Mbc0, Θ, Bw, βδ]
        simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, thetaMatrix_apply,
          bGainMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        norm_num
        ring
      rw [hmat_eq] at hpart1
      have hcomb := mul_le_mul (hexp_c i) hpart1
        (add_nonneg (mul_nonneg hK1_nn hMbc0_nn) (mul_nonneg hK2_nn (mul_nonneg (by linarith)
          hMsrc0_nn))) (by linarith)
      rw [← mul_assoc (1 + εc), hprod_ε] at hcomb
      have ha_eq : (aDecayMatrix (fun j ↦ K j 0) lam ϱ *ᵥ initSubsysNormVec w₀) i =
          √2 * Real.exp (ϱ / lam i) * riemannSubsysNorm w₀ i := by
        simp [K]
      rw [ha_eq]
      exact hduh.trans (add_le_add le_rfl (by simpa [K] using hcomb))
    rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hres := mulVec_le_inv_one_sub_of_le hUnit hRes_nn hlin_delta
  intro i
  have ht_le : Real.exp (δ * t) * riemannSubsysNorm (fun z ↦ w z t) i ≤ Wδ i :=
    le_csSup (hWδ_bdd i) ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
  have hm := mul_le_mul_of_nonneg_left (ht_le.trans (hres i)) (Real.exp_nonneg (-δ * t))
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at hm
  refine hm.trans ?_
  have hβ_le : ∀ c : Fin 3, Real.exp (-δ * t) * βδ c ≤ causalInputVec R μ₁ μ₂ Gsrc H U X₀ t c := by
    have hcan : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    intro c
    fin_cases c
    · simp only [Fin.zero_eta, causalInputVec_zero, βδ, Matrix.cons_val_zero]
      have h1 : Real.exp (-δ * t) * (R.constCf1 μ₁ μ₂ X₀ * Real.exp (δ * t)) =
          R.constCf1 μ₁ μ₂ X₀ * (Real.exp (-δ * t) * Real.exp (δ * t)) := by ring
      rw [h1, hcan, mul_one]
    · simp only [Fin.mk_one, causalInputVec_one, βδ, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 : Real.exp (-δ * t) *
            (riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * Real.exp (δ * t)) =
          riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) * (Real.exp (-δ * t) * Real.exp (δ * t)) := by
        ring
      rw [h1, hcan, mul_one]
    · simp only [Fin.reduceFinMk, causalInputVec_two, βδ]
      have hsub_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t) :=
        ⟨MH, fun _ ⟨s, hs, hse⟩ ↦ hse ▸ hMH ⟨s, hs.1, rfl⟩⟩
      have hle_exp : Hδ ≤ Real.exp (δ * t) *
          sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t) :=
        csSup_le ⟨_, ⟨0, h0_t, rfl⟩⟩ fun _ ⟨s, hs, hse⟩ ↦ hse ▸ mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hδ0))
          (le_csSup hsub_bdd ⟨s, hs, rfl⟩) (norm_nonneg _) (Real.exp_nonneg _)
      have hm2 := mul_le_mul_of_nonneg_left hle_exp (Real.exp_nonneg (-δ * t))
      rwa [← mul_assoc, hcan, one_mul] at hm2
  have hη_pos := (isEtaPartition_iff.mp hη).1
  have hBw_nn : ∀ r c, 0 ≤ Bw r c := fun r c ↦ by
    fin_cases c <;> simp only [Bw, bGainMatrix_apply, K, repairedK_one, repairedK_two]
    · exact mul_nonneg (mul_nonneg (hη_pos r 2).le (inv_nonneg.mpr (hlam r).le)) (hφf_nn r)
    · exact mul_nonneg (mul_nonneg (hη_pos r 1).le (inv_nonneg.mpr (hlam r).le)) (hφ0_nn r)
    · exact mul_nonneg (mul_nonneg (hη_pos r 0).le (sqrt_nonneg 2)) (hψ0_nn r)
  have h1ε_nn : 0 ≤ 1 + ε := by rw [← hprod_ε]; positivity
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← neg_mul]
  calc
    Real.exp (-δ * t) * (((1 - (1 + ε) • Θ)⁻¹) i j *
        ((aDecayMatrix (fun j ↦ K j 0) lam ϱ *ᵥ initSubsysNormVec w₀) j +
          (1 + ε) * (Bw *ᵥ βδ) j))
        = ((1 - (1 + ε) • Θ)⁻¹) i j *
            (Real.exp (-δ * t) * (aDecayMatrix (fun j ↦ K j 0) lam ϱ *ᵥ initSubsysNormVec w₀) j +
              (1 + ε) * (Real.exp (-δ * t) * (Bw *ᵥ βδ) j)) := by ring
    _ ≤ ((1 - (1 + ε) • Θ)⁻¹) i j *
            (Real.exp (-δ * t) * (aDecayMatrix (fun j ↦ K j 0) lam ϱ *ᵥ initSubsysNormVec w₀) j +
              (1 + ε) * (Bw *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ t) j) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h1ε_nn))
            (hRes_nn i j)
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_le_sum fun c _ ↦ by
            rw [← mul_assoc, mul_comm (Real.exp (-δ * t)), mul_assoc]
            exact mul_le_mul_of_nonneg_left (hβ_le c) (hBw_nn j c)

end Papers.arxiv_2610_22189
