module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.FadingPDS

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PDS-SIC Decoders and Repaired Finite-Blocklength Theorem 1

This module formalizes the finite-blocklength PDS objectives `pdsFiniteObj`
($G_n(\vec{\alpha})$) and `pdsFiniteUnionObj` ($G_n^{\mathrm{union}}(\vec{\alpha})$), both the
literal
unscaled SIC recursion (`main.tex:546`) and the CSI-scaled SIC recursion (`main.tex:511, 527, 746`),
and the repaired CSI-scaled union-bound achievability bound
(`pdsFiniteUnionObj_le_pdsOperationalObj_csi`,
`sSup_pdsFiniteUnionObj_le_sSup_pdsOperationalObj_csi`).

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section I (lines 511, 525--527, 543--547): unscaled SIC vs. CSI-scaled SIC decoder.
  - Section III (`\label{PDS_results}`, lines 734--769): Theorem 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### 1. Finite-blocklength objectives, SIC decoders, and regularity lemmas -/

section DecodersAndObjectives

/-- Layer-$i$ SINR $\rho_i(\gamma) = \frac{\gamma \alpha_i P}{1 + \gamma P \beta_i}$
(`\label{sinrdef}`, `main.tex:746`). -/
def pdsSINR {K : ℕ} (P : ℝ) (α : Fin K → ℝ) (i : Fin K) (γ : ℝ) : ℝ :=
  (γ * α i * P) / (1 + γ * P * residualPower α i)

theorem pdsSINR_def {K : ℕ} (P : ℝ) (α : Fin K → ℝ) (i : Fin K) (γ : ℝ) :
    pdsSINR P α i γ = (γ * α i * P) / (1 + γ * P * residualPower α i) := by rfl

theorem pdsSINR_nonneg {K : ℕ} {P : ℝ} (hP : 0 ≤ P) {α : Fin K → ℝ} (hα : ∀ j, 0 ≤ α j)
    (i : Fin K) {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ pdsSINR P α i γ := by
  rw [pdsSINR_def]; have := residualPower_nonneg hα i
  exact div_nonneg (mul_nonneg (mul_nonneg hγ (hα i)) hP) (by positivity)

/-- Product-form finite-blocklength PDS objective $G_n(\vec{\alpha})$. -/
def pdsFiniteObj {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d α : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (∫ γ, (∏ j ∈ Finset.univ.filter (· ≤ i),
    (1 - blockErrorBound (n : ℝ) R (pdsSINR P α j γ))) ∂expMeasure (1 / σSq)) * d i

theorem pdsFiniteObj_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d α : Fin K → ℝ) :
    pdsFiniteObj n R P σSq d α =
      ∑ i : Fin K, (∫ γ, (∏ j ∈ Finset.univ.filter (· ≤ i),
        (1 - blockErrorBound (n : ℝ) R (pdsSINR P α j γ))) ∂expMeasure (1 / σSq)) * d i := by rfl

/-- Repaired union-bound finite-blocklength PDS objective $G_n^{\mathrm{union}}(\vec{\alpha})$. -/
def pdsFiniteUnionObj {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d α : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (∫ γ, max (0 : ℝ) (1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
    blockErrorBound (n : ℝ) R (pdsSINR P α j γ)) ∂expMeasure (1 / σSq)) * d i

theorem pdsFiniteUnionObj_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d α : Fin K → ℝ) :
    pdsFiniteUnionObj n R P σSq d α =
      ∑ i : Fin K, (∫ γ, max (0 : ℝ) (1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
        blockErrorBound (n : ℝ) R (pdsSINR P α j γ)) ∂expMeasure (1 / σSq)) * d i := by rfl

/-- A measurable CSI minimum-distance per-layer decoder family for PDS (`main.tex:525–527`). -/
def IsPDSSICDecoderFamily {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)) : Prop :=
  (∀ i : Fin K, Measurable fun hcy : ℂ × (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
    dec hcy.1 i hcy.2.1 hcy.2.2) ∧
  ∀ (h : ℂ) (i : Fin K), IsMinDistDecoder (h * ((Real.sqrt (α i * P) : ℝ) : ℂ)) (dec h i)

theorem isPDSSICDecoderFamily_def {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)) :
    IsPDSSICDecoderFamily P α dec =
      ((∀ i : Fin K, Measurable fun hcy : ℂ × (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
        dec hcy.1 i hcy.2.1 hcy.2.2) ∧
      ∀ (h : ℂ) (i : Fin K), IsMinDistDecoder (h * ((Real.sqrt (α i * P) : ℝ) : ℂ)) (dec h i)) :=
  by rfl

@[simp] theorem isPDSSICDecoderFamily_iff {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)) :
    IsPDSSICDecoderFamily P α dec ↔
      (∀ i : Fin K, Measurable fun hcy : ℂ × (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
        dec hcy.1 i hcy.2.1 hcy.2.2) ∧
      ∀ (h : ℂ) (i : Fin K), IsMinDistDecoder (h * ((Real.sqrt (α i * P) : ℝ) : ℂ)) (dec h i) :=
  Iff.rfl

/-- Canonical measurable CSI minimum-distance decoder family on `Fin (2 ^ m)`. -/
def canonicalPDSSICDecoder {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ) (h : ℂ) (i : Fin K) :
    (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m) :=
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  minDistDecoder (h * ((Real.sqrt (α i * P) : ℝ) : ℂ))

theorem isPDSSICDecoderFamily_canonicalPDSSICDecoder {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ) :
    IsPDSSICDecoderFamily P α (canonicalPDSSICDecoder (K := K) (m := m) (n := n) P α) := by
  let : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  refine ⟨fun i ↦ ?_, fun h i ↦ isMinDistDecoder_minDistDecoder _⟩
  change Measurable ((fun acy : ℂ × (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
    minDistDecoder acy.1 acy.2.1 acy.2.2) ∘
      fun hcy : ℂ × (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
        (hcy.1 * ((Real.sqrt (α i * P) : ℝ) : ℂ), hcy.2))
  exact measurable_uncurry_minDistDecoder.comp
    ((measurable_fst.mul measurable_const).prodMk measurable_snd)

theorem exists_isPDSSICDecoderFamily (K m n : ℕ) (P : ℝ) (α : Fin K → ℝ) :
    ∃ dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m),
      IsPDSSICDecoderFamily P α dec :=
  ⟨canonicalPDSSICDecoder P α, isPDSSICDecoderFamily_canonicalPDSSICDecoder P α⟩

/-- Step-`k` residual signal $\mathbf{Y}^{(k)}$ of the literal unscaled SIC recursion
(`main.tex:545–546`), omitting the channel fade $H_0$ in the interference subtraction. -/
def pdsSICResidualUnscaled {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) : ℕ → (Fin n → ℂ)
  | 0 => Y
  | k + 1 =>
    if hk : k < K then
      let i : Fin K := ⟨k, hk⟩
      let r := pdsSICResidualUnscaled P α dec C h Y k
      r - ((Real.sqrt (α i * P) : ℝ) : ℂ) • C i (dec h i (C i) r)
    else pdsSICResidualUnscaled P α dec C h Y k

@[simp] theorem pdsSICResidualUnscaled_zero {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) :
    pdsSICResidualUnscaled P α dec C h Y 0 = Y := by rfl

/-- Literal unscaled SIC decoder (`main.tex:545–546`). -/
def pdsSICDecodeUnscaled {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) (i : Fin K) : Fin (2 ^ m) :=
  dec h i (C i) (pdsSICResidualUnscaled P α dec C h Y i.1)

theorem pdsSICDecodeUnscaled_def {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) (i : Fin K) :
    pdsSICDecodeUnscaled P α dec C h Y i =
      dec h i (C i) (pdsSICResidualUnscaled P α dec C h Y i.1) := by rfl

theorem pdsSICResidualUnscaled_succ {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) {k : ℕ} (hk : k < K) :
    pdsSICResidualUnscaled P α dec C h Y (k + 1) =
      pdsSICResidualUnscaled P α dec C h Y k -
        ((Real.sqrt (α ⟨k, hk⟩ * P) : ℝ) : ℂ) •
          C ⟨k, hk⟩ (pdsSICDecodeUnscaled P α dec C h Y ⟨k, hk⟩) := by
  simp [pdsSICResidualUnscaled, hk, pdsSICDecodeUnscaled]

/-- Step-`k` residual signal $\mathbf{Y}^{(k)}$ of the CSI-scaled SIC recursion
(subtracting $H_0 \sqrt{\alpha_i P}\, \mathcal{C}_i(\widehat{B}_i^m)$ to match
`main.tex:511, 527, 746`). -/
def pdsSICResidualCSI {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) : ℕ → (Fin n → ℂ)
  | 0 => Y
  | k + 1 =>
    if hk : k < K then
      let i : Fin K := ⟨k, hk⟩
      let r := pdsSICResidualCSI P α dec C h Y k
      r - (h * ((Real.sqrt (α i * P) : ℝ) : ℂ)) • C i (dec h i (C i) r)
    else pdsSICResidualCSI P α dec C h Y k

@[simp] theorem pdsSICResidualCSI_zero {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) :
    pdsSICResidualCSI P α dec C h Y 0 = Y := by rfl

/-- Intended CSI-scaled SIC decoder (`main.tex:511, 527, 746`). -/
def pdsSICDecodeCSI {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) (i : Fin K) : Fin (2 ^ m) :=
  dec h i (C i) (pdsSICResidualCSI P α dec C h Y i.1)

theorem pdsSICDecodeCSI_def {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) (i : Fin K) :
    pdsSICDecodeCSI P α dec C h Y i =
      dec h i (C i) (pdsSICResidualCSI P α dec C h Y i.1) := by rfl

theorem pdsSICResidualCSI_succ {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (h : ℂ) (Y : Fin n → ℂ) {k : ℕ} (hk : k < K) :
    pdsSICResidualCSI P α dec C h Y (k + 1) =
      pdsSICResidualCSI P α dec C h Y k -
        (h * ((Real.sqrt (α ⟨k, hk⟩ * P) : ℝ) : ℂ)) •
          C ⟨k, hk⟩ (pdsSICDecodeCSI P α dec C h Y ⟨k, hk⟩) := by
  simp [pdsSICResidualCSI, hk, pdsSICDecodeCSI]

/-- Ensemble decoded message random variable under literal unscaled SIC (`main.tex:545–546`). -/
def pdsUnscaledDecodedMsg {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (ω : PDSSample K m n) : Fin K → Fin (2 ^ m) :=
  pdsSICDecodeUnscaled P α dec ω.2.1 (ω.2.2.1 0)
    (fadingChannelOutput ω.2.2.1 (pdsTransmitSignal P α ω.2.1 ω.1) ω.2.2.2)

theorem pdsUnscaledDecodedMsg_def {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (ω : PDSSample K m n) :
    pdsUnscaledDecodedMsg P α dec ω = pdsSICDecodeUnscaled P α dec ω.2.1 (ω.2.2.1 0)
      (fadingChannelOutput ω.2.2.1 (pdsTransmitSignal P α ω.2.1 ω.1) ω.2.2.2) := by rfl

/-- Ensemble decoded message random variable under CSI-scaled SIC (`main.tex:511, 527, 746`). -/
def pdsCSIDecodedMsg {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (ω : PDSSample K m n) : Fin K → Fin (2 ^ m) :=
  pdsSICDecodeCSI P α dec ω.2.1 (ω.2.2.1 0)
    (fadingChannelOutput ω.2.2.1 (pdsTransmitSignal P α ω.2.1 ω.1) ω.2.2.2)

theorem pdsCSIDecodedMsg_def {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (ω : PDSSample K m n) :
    pdsCSIDecodedMsg P α dec ω = pdsSICDecodeCSI P α dec ω.2.1 (ω.2.2.1 0)
      (fadingChannelOutput ω.2.2.1 (pdsTransmitSignal P α ω.2.1 ω.1) ω.2.2.2) := by rfl

theorem measurable_pdsUnscaledDecodedMsg {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    {dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)}
    (hdec : ∀ i : Fin K, Measurable fun hcy : ℂ × (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
      dec hcy.1 i hcy.2.1 hcy.2.2) (i : Fin K) :
    Measurable fun ω : PDSSample K m n ↦ pdsUnscaledDecodedMsg P α dec ω i := by
  have hres : ∀ k : ℕ, Measurable
      fun chy : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
        pdsSICResidualUnscaled P α dec chy.1 chy.2.1 chy.2.2 k := fun k ↦ by
    induction k with
    | zero => exact measurable_snd.comp measurable_snd
    | succ k ih =>
      simp only [pdsSICResidualUnscaled]; split_ifs with hk
      · let j : Fin K := ⟨k, hk⟩
        have hcj := (measurable_pi_apply j).comp
          (measurable_fst : Measurable fun chy :
            (Fin K → Fin (2 ^ m) → Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ chy.1)
        have hb := (hdec j).comp ((measurable_fst.comp measurable_snd).prodMk (hcj.prodMk ih))
        exact ih.sub ((measurable_const_smul (((Real.sqrt (α j * P) : ℝ) : ℂ))).comp
          (measurable_eval_code hcj hb))
      · exact ih
  have hh : Measurable fun ω : PDSSample K m n ↦ ω.2.2.1 0 :=
    (measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  exact (hdec i).comp (hh.prodMk (((measurable_pi_apply i).comp
    (measurable_fst.comp measurable_snd)).prodMk ((hres i.1).comp
      ((measurable_fst.comp measurable_snd).prodMk (hh.prodMk (measurable_pdsChannelOut P α))))))

theorem measurable_pdsCSIDecodedMsg {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    {dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)}
    (hdec : ∀ i : Fin K, Measurable fun hcy : ℂ × (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
      dec hcy.1 i hcy.2.1 hcy.2.2) (i : Fin K) :
    Measurable fun ω : PDSSample K m n ↦ pdsCSIDecodedMsg P α dec ω i := by
  have hres : ∀ k : ℕ, Measurable
      fun chy : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦
        pdsSICResidualCSI P α dec chy.1 chy.2.1 chy.2.2 k := fun k ↦ by
    induction k with
    | zero => exact measurable_snd.comp measurable_snd
    | succ k ih =>
      simp only [pdsSICResidualCSI]; split_ifs with hk
      · let j : Fin K := ⟨k, hk⟩
        have hcj := (measurable_pi_apply j).comp
          (measurable_fst : Measurable fun chy :
            (Fin K → Fin (2 ^ m) → Fin n → ℂ) × ℂ × (Fin n → ℂ) ↦ chy.1)
        have hb := (hdec j).comp ((measurable_fst.comp measurable_snd).prodMk (hcj.prodMk ih))
        exact ih.sub (((measurable_fst.comp measurable_snd).mul measurable_const).smul
          (measurable_eval_code hcj hb))
      · exact ih
  have hh : Measurable fun ω : PDSSample K m n ↦ ω.2.2.1 0 :=
    (measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  exact (hdec i).comp (hh.prodMk (((measurable_pi_apply i).comp
    (measurable_fst.comp measurable_snd)).prodMk ((hres i.1).comp
      ((measurable_fst.comp measurable_snd).prodMk (hh.prodMk (measurable_pdsChannelOut P α))))))

theorem continuousOn_gallagerExp_Ici (R : ℝ) : ContinuousOn (gallagerExp R) (Ici (0 : ℝ)) := by
  have hlip_le : ∀ {ρ₁ ρ₂ : ℝ}, 0 ≤ ρ₂ → ρ₂ ≤ ρ₁ →
      gallagerExp R ρ₂ ≤ gallagerExp R ρ₁ ∧
        gallagerExp R ρ₁ ≤ gallagerExp R ρ₂ + (ρ₁ - ρ₂) := fun {ρ₁ ρ₂} hρ₂ hle ↦ by
    have hρ₁ : 0 ≤ ρ₁ := hρ₂.trans hle
    refine ⟨?_, ?_⟩
    · rw [gallagerExp_def]
      refine csSup_le ⟨gallagerObj R ρ₂ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      refine le_trans ?_ (gallagerObj_le_gallagerExp hρ₁ hlam)
      rw [gallagerObj_def, gallagerObj_def]
      have hpos2 : 0 < 1 + ρ₂ / (1 + lam) :=
        add_pos_of_pos_of_nonneg one_pos (div_nonneg hρ₂ (by linarith [hlam.1]))
      have hlog := Real.log_le_log hpos2
        (add_le_add_right (div_le_div_of_nonneg_right hle (by linarith [hlam.1])) 1)
      nlinarith [hlam.1]
    · rw [gallagerExp_def]
      refine csSup_le ⟨gallagerObj R ρ₁ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      have hbd := gallagerObj_le_gallagerExp (R := R) hρ₂ hlam
      have hd1 : 0 < 1 + lam + ρ₁ := by linarith [hlam.1]
      have hd2 : 0 < 1 + lam + ρ₂ := by linarith [hlam.1]
      have hlog_sub : Real.log (1 + ρ₁ / (1 + lam)) - Real.log (1 + ρ₂ / (1 + lam)) =
          Real.log ((1 + lam + ρ₁) / (1 + lam + ρ₂)) := by
        have hq1 : 1 + ρ₁ / (1 + lam) = (1 + lam + ρ₁) / (1 + lam) := by
          field_simp [(by linarith [hlam.1] : (1 + lam) ≠ 0)]
        have hq2 : 1 + ρ₂ / (1 + lam) = (1 + lam + ρ₂) / (1 + lam) := by
          field_simp [(by linarith [hlam.1] : (1 + lam) ≠ 0)]
        rw [hq1, hq2, Real.log_div hd1.ne' (by linarith [hlam.1]),
          Real.log_div hd2.ne' (by linarith [hlam.1]), sub_sub_sub_cancel_right,
          ← Real.log_div hd1.ne' hd2.ne']
      have hquot_le : (1 + lam + ρ₁) / (1 + lam + ρ₂) ≤ Real.exp (ρ₁ - ρ₂) :=
        ((div_le_iff₀ hd2).mpr (by nlinarith [hlam.1])).trans (Real.add_one_le_exp (ρ₁ - ρ₂))
      have hlog_le : Real.log ((1 + lam + ρ₁) / (1 + lam + ρ₂)) ≤ ρ₁ - ρ₂ :=
        (Real.log_le_log (div_pos hd1 hd2) hquot_le).trans_eq (Real.log_exp _)
      have hlog_nn : 0 ≤ Real.log ((1 + lam + ρ₁) / (1 + lam + ρ₂)) :=
        Real.log_nonneg ((one_le_div hd2).mpr (by linarith))
      have hdiff : gallagerObj R ρ₁ lam - gallagerObj R ρ₂ lam ≤ ρ₁ - ρ₂ := by
        rw [gallagerObj_def, gallagerObj_def,
          show (lam * Real.log (1 + ρ₁ / (1 + lam)) - lam * R * Real.log 2) -
            (lam * Real.log (1 + ρ₂ / (1 + lam)) - lam * R * Real.log 2) =
            lam * (Real.log (1 + ρ₁ / (1 + lam)) - Real.log (1 + ρ₂ / (1 + lam))) by ring,
          hlog_sub]
        nlinarith [hlam.2]
      linarith
  rw [Metric.continuousOn_iff]
  intro ρ₁ hρ₁ ε hε
  refine ⟨ε, hε, fun ρ₂ hρ₂ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total ρ₂ ρ₁ with hle | hle
  · obtain ⟨h1, h2⟩ := hlip_le hρ₂ hle
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]; rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
    linarith
  · obtain ⟨h1, h2⟩ := hlip_le hρ₁ hle
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    linarith

theorem measurable_blockErrorBound_right (n : ℕ) (R : ℝ) :
    Measurable (blockErrorBound (n : ℝ) R) := by
  have hg_cont : Continuous fun ρ : ℝ ↦ gallagerExp R (max 0 ρ) :=
    (continuousOn_gallagerExp_Ici R).comp_continuous (continuous_const.max continuous_id)
      fun ρ ↦ le_max_left 0 ρ
  have hcond : MeasurableSet {ρ : ℝ | (n : ℝ) ≤ 0 ∨ ρ ≤ 0} :=
    (measurableSet_le (measurable_const : Measurable fun _ : ℝ ↦ (n : ℝ)) measurable_const).union
      (measurableSet_le measurable_id measurable_const)
  have hexp_meas : Measurable (expErrorBound (n : ℝ) R) := by
    have heq : expErrorBound (n : ℝ) R = fun ρ : ℝ ↦
        if (n : ℝ) ≤ 0 ∨ ρ ≤ 0 then 1 else Real.exp (-(n : ℝ) * gallagerExp R (max 0 ρ)) := by
      ext ρ; rw [expErrorBound_def]; split_ifs with h
      · rfl
      · push Not at h; rw [max_eq_right h.2.le]
    exact heq ▸ Measurable.ite hcond measurable_const
      (Real.continuous_exp.measurable.comp (measurable_const.mul hg_cont.measurable))
  have hnor_meas : Measurable (normalErrorBound (n : ℝ) R) := by
    have hcap : Measurable awgnCapacity := by
      rw [show awgnCapacity = fun ρ : ℝ ↦ Real.log (1 + ρ) / Real.log 2 by
        ext ρ; rw [awgnCapacity_def, Real.logb]]; fun_prop
    have hvtot : Measurable awgnTotalVar := by
      rw [show awgnTotalVar = fun ρ : ℝ ↦
        (Real.logb 2 (Real.exp 1)) ^ 2 * (2 * ρ / (1 + ρ)) from rfl]; fun_prop
    exact Measurable.ite hcond measurable_const
      (measurable_const.min ((continuous_stdNormalCDF.measurable.comp
        (((measurable_const.mul (measurable_const.sub hcap)).add measurable_const).div
          (Real.continuous_sqrt.measurable.comp hvtot))).add measurable_const))
  exact hnor_meas.min hexp_meas

theorem measurable_pdsSINR {K : ℕ} (P : ℝ) (α : Fin K → ℝ) (j : Fin K) :
    Measurable (pdsSINR P α j) := by
  rw [show pdsSINR P α j = fun γ : ℝ ↦ (γ * α j * P) / (1 + γ * P * residualPower α j) from rfl]
  fun_prop

end DecodersAndObjectives

/-! ### 2. Repaired Theorem 1 (CSI-scaled union-bound achievability) -/

section RepairedTheorem1

private def pdsGenieResidualCSI {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (b : Fin K → Fin (2 ^ m)) (h : ℂ) (Z : Fin n → ℂ)
    (j : Fin K) : Fin n → ℂ :=
  (h * ((Real.sqrt (α j * P) : ℝ) : ℂ)) • C j (b j) +
    ((∑ k ∈ Finset.univ.filter (j < ·),
      (h * ((Real.sqrt (α k * P) : ℝ) : ℂ)) • C k (b k)) + Z)

private lemma pdsSICResidualCSI_eq_genie_of_prefix_eq {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m))
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (b : Fin K → Fin (2 ^ m)) (h : ℂ) (Z : Fin n → ℂ)
    (j : Fin K)
    (hj : ∀ i : Fin K, i < j →
      pdsSICDecodeCSI P α dec C h (h • pdsTransmitSignal P α C b + Z) i = b i) :
    pdsSICResidualCSI P α dec C h (h • pdsTransmitSignal P α C b + Z) j.1 =
      pdsGenieResidualCSI P α C b h Z j := by
  let Y := h • pdsTransmitSignal P α C b + Z
  have hrec : ∀ (k : ℕ) (_ : k < K),
      (∀ i : Fin K, i.1 < k → pdsSICDecodeCSI P α dec C h Y i = b i) →
      pdsSICResidualCSI P α dec C h Y k =
        (∑ l ∈ Finset.univ.filter (fun l : Fin K ↦ k ≤ l.1),
          (h * ((Real.sqrt (α l * P) : ℝ) : ℂ)) • C l (b l)) + Z := fun k ↦ by
    induction k with
    | zero =>
      intro _ _
      rw [pdsSICResidualCSI_zero, Finset.filter_true_of_mem (fun _ _ ↦ Nat.zero_le _)]
      dsimp [Y]; rw [pdsTransmitSignal_def, Finset.smul_sum]; simp_rw [smul_smul]
    | succ k ih =>
      intro hk hprev
      have hk_lt : k < K := Nat.lt_of_succ_lt hk
      let ik : Fin K := ⟨k, hk_lt⟩
      rw [pdsSICResidualCSI_succ P α dec C h Y hk_lt,
        ih hk_lt (fun i hi ↦ hprev i (Nat.lt_succ_of_lt hi)), hprev ik (Nat.lt_succ_self k)]
      have hmem : ik ∈ Finset.univ.filter (fun l : Fin K ↦ k ≤ l.1) := by simp [ik]
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase : (Finset.univ.filter fun l : Fin K ↦ k ≤ l.1).erase ik =
          Finset.univ.filter (fun l : Fin K ↦ k + 1 ≤ l.1) := by
        ext l; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Fin.ext_iff, ik]; omega
      rw [herase]; abel
  rw [hrec j.1 j.2 fun i hi ↦ hj i hi]; dsimp [pdsGenieResidualCSI]
  have hmem : j ∈ Finset.univ.filter (fun l : Fin K ↦ j.1 ≤ l.1) := by simp
  rw [← Finset.add_sum_erase _ _ hmem, add_assoc]
  congr 2; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    Fin.ext_iff, Fin.lt_def]; omega

private lemma pdsGenieErr_le_blockErrorBound {K m n : ℕ} (hn : 1 ≤ n) {P : ℝ} (hP : 0 < P)
    {α : Fin K → ℝ} (hα : α ∈ probSimplex K)
    {dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)}
    (hdec : IsPDSSICDecoderFamily P α dec) (b : Fin K → Fin (2 ^ m)) (h : ℂ) (j : Fin K) :
    ((pdsCodebooksMeasure K m n).prod (awgnInputMeasure n 1)).real
      {cz | dec h j (cz.1 j) (pdsGenieResidualCSI P α cz.1 b h cz.2 j) ≠ b j} ≤
      blockErrorBound (n : ℝ) ((m : ℝ) / (n : ℝ)) (pdsSINR P α j (‖h‖ ^ 2)) := by
  obtain ⟨hα_nn, _⟩ := mem_probSimplex_iff.mp hα
  let R : ℝ := (m : ℝ) / (n : ℝ)
  set ρ : ℝ := pdsSINR P α j (‖h‖ ^ 2)
  have hρ_nn : 0 ≤ ρ := pdsSINR_nonneg hP.le hα_nn j (sq_nonneg ‖h‖)
  rcases hρ_nn.eq_or_lt with hρ0 | hρ_pos
  · rw [← hρ0, blockErrorBound_zero_right]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · let ak : Fin K → ℂ := fun k ↦ h * ((Real.sqrt (α k * P) : ℝ) : ℂ)
    set σW : ℝ := 1 + ∑ k ∈ Finset.univ.filter (j < ·), ‖ak k‖ ^ 2
    have hσW_eq : σW = 1 + ‖h‖ ^ 2 * P * residualPower α j := by
      dsimp [σW]; rw [residualPower_def, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [ak]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (mul_nonneg (hα_nn k) hP.le)]; ring
    have hσW_pos : 0 < σW := add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsR_pos : 0 < Real.sqrt σW := Real.sqrt_pos.mpr hσW_pos
    let sC : ℂ := ((Real.sqrt σW : ℝ) : ℂ)
    have hsC_ne : sC ≠ 0 := Complex.ofReal_ne_zero.mpr hsR_pos.ne'
    let c : ℂ := ak j / sC
    have hc_sq : ‖c‖ ^ 2 = ρ := by
      dsimp [c, ak, sC, ρ]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_real, Real.norm_of_nonneg hsR_pos.le, div_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (hα_nn j) hP.le), Real.sq_sqrt hσW_pos.le, hσW_eq, ← mul_assoc,
        pdsSINR_def]
    have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, norm_zero, sq, zero_mul] at hc_sq; linarith
    have hak_ne : ak j ≠ 0 := fun h0 ↦ hc_ne (by simp [c, h0])
    let scaleCode : (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) →
        (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) := Prod.map (fun Cj b' ↦ c • Cj b') id
    have hm_sc : Measurable scaleCode :=
      (measurable_pi_iff.mpr fun b' ↦
        (measurable_const_smul c).comp (measurable_pi_apply b')).prodMap measurable_id
    have hsc_law : (jointCodeOutMeasure (2 ^ m) (awgnInputMeasure n 1) volume
        (fun x y ↦ awgnChannelDensity n (c • x) y) (b j)).map scaleCode =
        jointCodeOutMeasure (2 ^ m) (awgnInputMeasure n ρ) volume (awgnChannelDensity n) (b j) := by
      let addc : (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) →
          (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) := fun cz ↦ (cz.1, c • cz.1 (b j) + cz.2)
      let add1 : (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) →
          (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) :=
        fun cw ↦ (cw.1, (1 : ℂ) • cw.1 (b j) + cw.2)
      let sc : (Fin (2 ^ m) → Fin n → ℂ) → (Fin (2 ^ m) → Fin n → ℂ) := fun Cj b' ↦ c • Cj b'
      have hm_sc0 : Measurable sc :=
        measurable_pi_iff.mpr fun b' ↦ (measurable_const_smul c).comp (measurable_pi_apply b')
      have hm_addc : Measurable addc := measurable_fst.prodMk
        (((measurable_const_smul c).comp ((measurable_pi_apply (b j)).comp measurable_fst)).add
          measurable_snd)
      have hm_add1 : Measurable add1 := measurable_fst.prodMk
        (((measurable_const_smul (1 : ℂ)).comp
          ((measurable_pi_apply (b j)).comp measurable_fst)).add measurable_snd)
      rw [← map_addSmulCode_eq_jointCodeOutMeasure, Measure.map_map hm_sc hm_addc,
        show scaleCode ∘ addc = add1 ∘ scaleCode by ext ⟨C, z⟩ : 1; simp [scaleCode, addc, add1],
        ← Measure.map_map hm_add1 hm_sc,
        show scaleCode = Prod.map sc id from rfl,
        ← Measure.map_prod_map _ _ hm_sc0 measurable_id,
        Measure.map_id, Measure.pi_map_pi fun _ ↦ (measurable_const_smul c).aemeasurable]
      simp_rw [map_smul_awgnInputMeasure n zero_le_one c, mul_one, hc_sq]
      dsimp only [add1]
      rw [map_addSmulCode_eq_jointCodeOutMeasure]
      simp_rw [one_smul]
    let gDec : (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m) :=
      fun C' y' ↦ dec h j (fun b' ↦ c⁻¹ • C' b') (sC • y')
    have hgDec_min : IsMinDistDecoder 1 gDec := by
      have hmd := hdec.2 h j
      refine ⟨?_, fun C' y' b' ↦ ?_⟩
      · change Measurable (Function.uncurry (dec h j) ∘
          fun cy : (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
            (fun b' ↦ c⁻¹ • cy.1 b', sC • cy.2))
        exact hmd.1.comp ((measurable_pi_iff.mpr fun b' ↦ (measurable_const_smul c⁻¹).comp
          ((measurable_pi_apply b').comp measurable_fst)).prodMk
            ((measurable_const_smul sC).comp measurable_snd))
      · have hdist : ∀ idx : Fin (2 ^ m),
            ∑ t : Fin n, ‖(sC • y') t - ak j * (c⁻¹ • C' idx) t‖ ^ 2 =
              σW * ∑ t : Fin n, ‖y' t - 1 * C' idx t‖ ^ 2 := fun idx ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hac : ak j * (c⁻¹ * C' idx t) = sC * C' idx t := by
            dsimp [c]; field_simp [hsC_ne, hak_ne]
          simp only [Pi.smul_apply, smul_eq_mul, one_mul, hac, ← mul_sub, norm_mul, mul_pow]
          dsimp [sC]
          rw [Complex.norm_real, Real.norm_of_nonneg hsR_pos.le, Real.sq_sqrt hσW_pos.le]
        have hle := hmd.2 (fun b' ↦ c⁻¹ • C' b') (sC • y') b'
        change ∑ i : Fin n, ‖(sC • y') i - ak j * (c⁻¹ • C' (gDec C' y')) i‖ ^ 2 ≤
          ∑ i : Fin n, ‖(sC • y') i - ak j * (c⁻¹ • C' b') i‖ ^ 2 at hle
        rw [hdist (gDec C' y'), hdist b'] at hle
        exact le_of_mul_le_mul_left hle hσW_pos
    have hgDec_ml : IsChannelMLDecoder (awgnChannelDensity n) gDec := by
      rw [show awgnChannelDensity n = fun x y : Fin n → ℂ ↦
        properComplexGaussianPDFReal ((1 : ℂ) • x) (((1 : ℝ) : ℂ) • 1) y by
          ext; simp [awgnChannelDensity_def]]
      exact (isChannelMLDecoder_properComplexGaussian_iff_isMinDistDecoder 1 one_pos gDec).mpr
        hgDec_min
    let normMap : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) →
        (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) :=
      fun cz ↦ (cz.1 j, sC⁻¹ • (pdsGenieResidualCSI P α cz.1 b h cz.2 j))
    have hm_norm : Measurable normMap := by
      have hm_res : Measurable fun cz : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
          pdsGenieResidualCSI P α cz.1 b h cz.2 j := by
        have hterm : ∀ k : Fin K, Measurable
            fun cz : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
              ak k • cz.1 k (b k) := fun k ↦
          (measurable_const_smul (ak k)).comp
            ((measurable_pi_apply (b k)).comp ((measurable_pi_apply k).comp measurable_fst))
        change Measurable fun cz : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
          ak j • cz.1 j (b j) + ((∑ k ∈ Finset.univ.filter (j < ·), ak k • cz.1 k (b k)) + cz.2)
        exact (hterm j).add ((Finset.measurable_sum _ fun k _ ↦ hterm k).add measurable_snd)
      exact ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_const_smul sC⁻¹).comp hm_res)
    let E : Set ((Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ)) := {cy | gDec cy.1 cy.2 ≠ b j}
    have hE_meas : MeasurableSet E := (measurableSet_singleton (b j)).compl.preimage hgDec_min.1
    have hpre : {cz : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) |
        dec h j (cz.1 j) (pdsGenieResidualCSI P α cz.1 b h cz.2 j) ≠ b j} =
        (scaleCode ∘ normMap) ⁻¹' E := by
      ext cz; simp only [Set.mem_ofPred, mem_preimage, Function.comp_apply, E, gDec, scaleCode,
        normMap, Prod.map_apply, id_eq]
      have hcode_eq : (fun b' ↦ c⁻¹ • c • cz.1 j b') = cz.1 j := by
        ext b'; rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rw [hcode_eq, smul_smul, mul_inv_cancel₀ hsC_ne, one_smul]
    have hlaw_full : ((pdsCodebooksMeasure K m n).prod (awgnInputMeasure n 1)).map
        (scaleCode ∘ normMap) =
        jointCodeOutMeasure (2 ^ m) (awgnInputMeasure n ρ) volume (awgnChannelDensity n) (b j) := by
      rw [← Measure.map_map hm_sc hm_norm]
      exact (congr_arg (Measure.map scaleCode)
        (map_genieNormalizedCodeOut b j (by simp) (ak j) ak (b j))).trans hsc_law
    rw [hpre, show ((pdsCodebooksMeasure K m n).prod (awgnInputMeasure n 1)).real
        ((scaleCode ∘ normMap) ⁻¹' E) =
        (((pdsCodebooksMeasure K m n).prod (awgnInputMeasure n 1)).map
          (scaleCode ∘ normMap)).real E by
      simp [Measure.real, Measure.map_apply (hm_sc.comp hm_norm) hE_meas], hlaw_full]
    have hM : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans_eq ?_
      dsimp [R]; rw [mul_div_cancel₀ _ hn_pos.ne', Real.rpow_natCast]; push_cast; rfl
    exact codeErr_awgn_le_blockErrorBound hρ_pos.le hM hgDec_ml (b j)

private lemma max_one_sub_sum_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    max (0 : ℝ) (1 - ∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - f i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hs1 i hi)
    have hprod_le1 : ∏ i ∈ s, (1 - f i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (hs1 i hi)) fun i hi ↦ by linarith [hs0 i hi]
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine max_le (mul_nonneg (sub_nonneg.mpr ha1) hprod_nn) ?_
    have hih : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := (le_max_right 0 _).trans (ih hs0 hs1)
    nlinarith

/-- The union-bound finite-blocklength objective $G_n^{\mathrm{union}}(\vec{\alpha})$ never exceeds
the product-form expression $G_n(\vec{\alpha})$ when $d_i \ge 0$. -/
theorem pdsFiniteUnionObj_le_pdsFiniteObj {K : ℕ} (n : ℕ) (R P σSq : ℝ) {d : Fin K → ℝ}
    (hd : ∀ i, 0 ≤ d i) (α : Fin K → ℝ) :
    pdsFiniteUnionObj n R P σSq d α ≤ pdsFiniteObj n R P σSq d α := by
  rw [pdsFiniteUnionObj_def, pdsFiniteObj_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hd i)
  rcases le_or_gt σSq 0 with hσ0 | hσ_pos
  · rw [expMeasure_of_nonpos (div_nonpos_of_nonneg_of_nonpos zero_le_one hσ0),
      integral_zero_measure, integral_zero_measure]
  · have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
      isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ_pos)
    let uFun : ℝ → ℝ := fun γ ↦ max (0 : ℝ) (1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
      blockErrorBound (n : ℝ) R (pdsSINR P α j γ))
    let pFun : ℝ → ℝ := fun γ ↦ ∏ j ∈ Finset.univ.filter (· ≤ i),
      (1 - blockErrorBound (n : ℝ) R (pdsSINR P α j γ))
    have hu_meas : Measurable uFun := measurable_const.max (measurable_const.sub
      (Finset.measurable_sum _ fun j _ ↦
        (measurable_blockErrorBound_right n R).comp (measurable_pdsSINR P α j)))
    have hp_meas : Measurable pFun := Finset.measurable_prod _ fun j _ ↦
      measurable_const.sub ((measurable_blockErrorBound_right n R).comp (measurable_pdsSINR P α j))
    have hu_int : Integrable uFun (expMeasure (1 / σSq)) :=
      (integrable_const (1 : ℝ)).mono' hu_meas.aestronglyMeasurable (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (le_max_left 0 _)]
        exact max_le zero_le_one (sub_le_self 1
          (Finset.sum_nonneg fun _ _ ↦ blockErrorBound_nonneg _ _ _)))
    have hp_int : Integrable pFun (expMeasure (1 / σSq)) :=
      (integrable_const (1 : ℝ)).mono' hp_meas.aestronglyMeasurable (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦
          sub_nonneg.mpr (blockErrorBound_le_one _ _ _))]
        exact Finset.prod_le_one₀ (fun _ _ ↦ sub_nonneg.mpr (blockErrorBound_le_one _ _ _))
          fun _ _ ↦ sub_le_self 1 (blockErrorBound_nonneg _ _ _))
    exact integral_mono hu_int hp_int fun γ ↦ max_one_sub_sum_le_prod _
      (fun _ _ ↦ blockErrorBound_nonneg _ _ _) (fun _ _ ↦ blockErrorBound_le_one _ _ _)

/-- **Repaired Theorem 1 (CSI-Scaled Union-Bound Achievability, `main.tex:734–762`)**:
For any $n \ge 1$, $P > 0$, $\sigma^2 > 0$, non-negative weights $d_i \ge 0$, power split
$\vec{\alpha} \in \Delta^{K-1}$, and measurable CSI minimum-distance decoder family `dec`, the
ensemble operational objective under `pdsCSIDecodedMsg` satisfies
$\sum_{i=1}^K \mathbb{P}(B_i^m = \widehat{B}_i^m) d_i \ge G_n^{\mathrm{union}}(\vec{\alpha})$. -/
theorem pdsFiniteUnionObj_le_pdsOperationalObj_csi {K m n : ℕ} (hn : 1 ≤ n) {P σSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i)
    {α : Fin K → ℝ} (hα : α ∈ probSimplex K)
    {dec : ℂ → Fin K → (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)}
    (hdec : IsPDSSICDecoderFamily P α dec) :
    pdsFiniteUnionObj n ((m : ℝ) / (n : ℝ)) P σSq d α ≤
      pdsOperationalObj σSq d (pdsCSIDecodedMsg P α dec) := by
  let R : ℝ := (m : ℝ) / (n : ℝ)
  rw [pdsFiniteUnionObj_def, pdsOperationalObj_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hd i)
  have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  let Succ : Set (PDSSample K m n) := {ω | ω.1 i = pdsCSIDecodedMsg P α dec ω i}
  have hSucc_meas : MeasurableSet Succ :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      (measurable_pdsCSIDecodedMsg P α hdec.1 i)
  rw [probReal_pdsEnsemble_eq_integral_fading σSq hSucc_meas]
  let μB := unifMsgTupleMeasure K m
  let μCZ := (pdsCodebooksMeasure K m n).prod (awgnInputMeasure n 1)
  have : IsProbabilityMeasure μB := by dsimp [μB]; infer_instance
  have : IsProbabilityMeasure μCZ := by dsimp [μCZ]; infer_instance
  have hpt : ∀ h : Fin 1 → ℂ,
      max (0 : ℝ) (1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
        blockErrorBound (n : ℝ) R (pdsSINR P α j (‖h 0‖ ^ 2))) ≤
        (μB.prod μCZ).real {bcz | (bcz.1, (bcz.2.1, (h, bcz.2.2))) ∈ Succ} := fun h ↦ by
    refine max_le measureReal_nonneg ?_
    let Sh : Set ((Fin K → Fin (2 ^ m)) × ((Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ))) :=
      {bcz | (bcz.1, (bcz.2.1, (h, bcz.2.2))) ∈ Succ}
    have hSh_meas : MeasurableSet Sh := hSucc_meas.preimage
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_snd))))
    rw [show (μB.prod μCZ).real Sh = 1 - (μB.prod μCZ).real Shᶜ by
      rw [probReal_compl_eq_one_sub hSh_meas]; ring, sub_le_sub_iff_left,
      Measure.real, Measure.prod_apply hSh_meas.compl,
      ← integral_toReal (measurable_measure_prodMk_left hSh_meas.compl).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    have hb_bound : ∀ b : Fin K → Fin (2 ^ m),
        (μCZ (Prod.mk b ⁻¹' Shᶜ)).toReal ≤
          ∑ j ∈ Finset.univ.filter (· ≤ i),
            blockErrorBound (n : ℝ) R (pdsSINR P α j (‖h 0‖ ^ 2)) := fun b ↦ by
      let F : Fin K → Set ((Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ)) :=
        fun j ↦ {cz | dec (h 0) j (cz.1 j) (pdsGenieResidualCSI P α cz.1 b (h 0) cz.2 j) ≠ b j}
      have hsub : Prod.mk b ⁻¹' Shᶜ ⊆ ⋃ j ∈ Finset.univ.filter (· ≤ i), F j := by
        intro cz hnot
        simp only [mem_preimage, mem_compl_iff, Sh, Succ, pdsCSIDecodedMsg, fadingChannelOutput_def,
          Set.mem_ofPred] at hnot
        by_contra hall
        simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, F,
          Set.mem_ofPred, not_not] at hall
        have hall_eq : ∀ (m₀ : ℕ) (hm₀ : m₀ < K), (⟨m₀, hm₀⟩ : Fin K) ≤ i →
            pdsSICDecodeCSI P α dec cz.1 (h 0) (h 0 • pdsTransmitSignal P α cz.1 b + cz.2)
              ⟨m₀, hm₀⟩ = b ⟨m₀, hm₀⟩ := fun m₀ ↦ by
          induction m₀ using Nat.strong_induction_on with
          | ind m₀ ih =>
            intro hm₀ hji
            rw [pdsSICDecodeCSI_def, pdsSICResidualCSI_eq_genie_of_prefix_eq P α dec cz.1 b (h 0)
              cz.2 ⟨m₀, hm₀⟩ fun k hkj ↦ ih k.1 hkj k.2 (hkj.le.trans hji)]
            exact hall ⟨m₀, hm₀⟩ hji
        exact hnot (hall_eq i.1 i.2 le_rfl).symm
      exact ((measureReal_mono hsub (measure_ne_top μCZ _)).trans
        (measureReal_biUnion_finset_le _ _)).trans
        (Finset.sum_le_sum fun j _ ↦ pdsGenieErr_le_blockErrorBound hn hP hα hdec b (h 0) j)
    refine (integral_mono Integrable.of_finite (integrable_const _) hb_bound).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  let uFun : ℝ → ℝ := fun γ ↦ max (0 : ℝ) (1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
    blockErrorBound (n : ℝ) R (pdsSINR P α j γ))
  have hu_meas : Measurable uFun := measurable_const.max (measurable_const.sub
    (Finset.measurable_sum _ fun j _ ↦
      (measurable_blockErrorBound_right n R).comp (measurable_pdsSINR P α j)))
  have hnorm_meas : Measurable fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2 := by fun_prop
  rw [← map_norm_sq_fadingCoeffMeasure hσ, integral_map hnorm_meas.aemeasurable
    (by rw [map_norm_sq_fadingCoeffMeasure hσ]; exact hu_meas.aestronglyMeasurable)]
  have huH_int : Integrable (fun h : Fin 1 → ℂ ↦ uFun (‖h 0‖ ^ 2)) (fadingCoeffMeasure σSq) :=
    (integrable_const (1 : ℝ)).mono' (hu_meas.comp hnorm_meas).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (le_max_left 0 _)]
        exact max_le zero_le_one (sub_le_self 1
          (Finset.sum_nonneg fun _ _ ↦ blockErrorBound_nonneg _ _ _)))
  have hSucc_meas' : Measurable fun h : Fin 1 → ℂ ↦
      (μB.prod μCZ).real {bcz | (bcz.1, (bcz.2.1, (h, bcz.2.2))) ∈ Succ} := by
    let S2 : Set ((Fin 1 → ℂ) × ((Fin K → Fin (2 ^ m)) ×
        ((Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ)))) :=
      { q | (q.2.1, (q.2.2.1, (q.1, q.2.2.2))) ∈ Succ }
    have hS2 : MeasurableSet S2 := hSucc_meas.preimage
      ((measurable_fst.comp measurable_snd).prodMk
        (((measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    exact (measurable_measure_prodMk_left hS2).ennreal_toReal
  have hSucc_int : Integrable
      (fun h : Fin 1 → ℂ ↦ (μB.prod μCZ).real {bcz | (bcz.1, (bcz.2.1, (h, bcz.2.2))) ∈ Succ})
      (fadingCoeffMeasure σSq) :=
    (integrable_const (1 : ℝ)).mono' hSucc_meas'.aestronglyMeasurable (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  exact integral_mono huH_int hSucc_int hpt

/-- Supremum form of **Repaired Theorem 1** over $\vec{\alpha} \in \Delta^{K-1}$ (`K > 0`). -/
theorem sSup_pdsFiniteUnionObj_le_sSup_pdsOperationalObj_csi {K : ℕ} (m n : ℕ) (hK : 0 < K)
    (hn : 1 ≤ n) {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i) :
    sSup (pdsFiniteUnionObj n ((m : ℝ) / (n : ℝ)) P σSq d '' probSimplex K) ≤
      sSup ((fun α ↦ pdsOperationalObj (m := m) (n := n) σSq d
        (pdsCSIDecodedMsg P α (canonicalPDSSICDecoder P α))) '' probSimplex K) := by
  obtain ⟨α₀, hα₀⟩ := probSimplex_nonempty hK
  have hbdd : BddAbove ((fun α ↦ pdsOperationalObj (m := m) (n := n) σSq d
      (pdsCSIDecodedMsg P α (canonicalPDSSICDecoder P α))) '' probSimplex K) := by
    refine ⟨∑ i : Fin K, d i, ?_⟩
    rintro _ ⟨α, -, rfl⟩; dsimp only; rw [pdsOperationalObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hp1 : (pdsEnsembleMeasure K m n σSq).real
        {ω | ω.1 i = pdsCSIDecodedMsg P α (canonicalPDSSICDecoder P α) ω i} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact (mul_le_mul_of_nonneg_right hp1 (hd i)).trans_eq (one_mul _)
  refine csSup_le ⟨pdsFiniteUnionObj n ((m : ℝ) / (n : ℝ)) P σSq d α₀, α₀, hα₀, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  exact (pdsFiniteUnionObj_le_pdsOperationalObj_csi hn hP hσ hd hα
    (isPDSSICDecoderFamily_canonicalPDSSICDecoder P α)).trans (le_csSup hbdd ⟨α, hα, rfl⟩)

end RepairedTheorem1

end Papers.arxiv_2602_24225
