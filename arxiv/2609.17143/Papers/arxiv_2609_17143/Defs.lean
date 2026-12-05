module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuš Kameník, "On certain fine
   properties of sequence spaces" (metadata: "On Certian Fine Properties of Sequence Spaces"),
   arXiv:2609.17143 (2026-09-15; no version suffix supplied), https://arxiv.org/abs/2609.17143.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2609_17143.Rearrangement

import Mathlib.MeasureTheory.Measure.Count

/-!
# Core Definitions for Banach, Orlicz, and Lorentz–Zygmund Sequence Spaces

Shared definitions, asymptotic comparison relations, sequence norms, and `@[simp]` APIs for
Sections 3–6 of Hanuš Kameník, *On certain fine properties of sequence spaces*
(`arXiv:2609.17143`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17143.SeqLe`, `Papers.arxiv_2609_17143.SeqApprox`: positive-constant
  domination `u ≲ v` and equivalence `u ≈ v` for extended-nonnegative sequences over `n ≥ 1`.
* `Papers.arxiv_2609_17143.NearZeroSim`: near-zero scaling equivalence `F ~ G` on `[0, ∞)`.
* `Papers.arxiv_2609_17143.zygmundProfile`, `Papers.arxiv_2609_17143.expZygmundProfile`:
  local Orlicz–Zygmund gauge profiles `t^p (1 - log t)^{α p}` and `exp(-t^{-1/β})`.
* `Papers.arxiv_2609_17143.charSeq`, `Papers.arxiv_2609_17143.seqELpNorm`: characteristic
  sequences `χ_E ∈ 𝓜` and discrete Lebesgue `(quasi-)norms` `‖a‖_p` via `MeasureTheory.eLpNorm`.
* `Papers.arxiv_2609_17143.IsBanachSeqNorm`, `Papers.arxiv_2609_17143.IsQuasiBanachSeqNorm`,
  `Papers.arxiv_2609_17143.IsRearrangementInvariant`: Banach and quasi-Banach sequence norms
  and rearrangement invariance.
* `Papers.arxiv_2609_17143.NormLe`, `Papers.arxiv_2609_17143.SeqEmbedsInto`,
  `Papers.arxiv_2609_17143.SeqCoincides`: norm domination, continuous embeddings `Y ↪ X`, and
  coincidence `X = Y` of sequence spaces.
* `Papers.arxiv_2609_17143.associateNorm`, `Papers.arxiv_2609_17143.fundamentalSeq`:
  associate sequence norm `‖a‖_{X'}` and fundamental sequence `φ_X(n)`.
* `Papers.arxiv_2609_17143.evalYoung`, `Papers.arxiv_2609_17143.seqLuxemburgNorm`,
  `Papers.arxiv_2609_17143.youngZeroSup`, `Papers.arxiv_2609_17143.youngRightInv`:
  extended Young function evaluation, discrete Luxemburg norm `‖a‖_A`, zero-locus supremum `t₀`,
  and right-continuous inverse `A⁻¹`.
* `Papers.arxiv_2609_17143.lzWeight`, `Papers.arxiv_2609_17143.lorentzZygmundNorm`,
  `Papers.arxiv_2609_17143.modLorentzZygmundNorm`: discrete Lorentz–Zygmund weight and the
  functionals `‖a‖_{p,q;α}` and `‖a‖_{(p,q;α)}`.

## Source correspondence

* Section 3 (`body.tex:136-236`): `SeqLe`, `SeqApprox`, `NearZeroSim`, `charSeq`, `seqELpNorm`,
  `IsBanachSeqNorm`, `IsQuasiBanachSeqNorm`,
  `IsRearrangementInvariant`, `NormLe`, `SeqEmbedsInto`, `SeqCoincides`,
  `associateNorm`, `fundamentalSeq`.
* Section 4 (`body.tex:314-374, 428-445`): `evalYoung`, `seqLuxemburgNorm`, `youngZeroSup`,
  `youngRightInv`, `zygmundProfile`,
  `expZygmundProfile`.
* Section 5 (`body.tex:607-624`): `lzWeight`, `lorentzZygmundNorm`, `modLorentzZygmundNorm`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Asymptotic sequence domination and near-zero equivalence -/

/-- Positive-constant domination `u ≲ v` over positive integers `n ≥ 1` (`1`-indexed sequences):
there exists `C > 0` such that `u n ≤ C * v n` for every `n ≥ 1`. -/
def SeqLe (u v : ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → u n ≤ (C : ℝ≥0∞) * v n

theorem seqLe_def (u v : ℕ → ℝ≥0∞) :
    SeqLe u v = (∃ C : ℝ≥0, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → u n ≤ (C : ℝ≥0∞) * v n) := (rfl)

@[simp, grind =]
theorem seqLe_iff {u v : ℕ → ℝ≥0∞} :
    SeqLe u v ↔ ∃ C : ℝ≥0, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → u n ≤ (C : ℝ≥0∞) * v n := Iff.rfl

/-- Reflexivity of positive-constant sequence domination `u ≲ u`. -/
theorem SeqLe.refl (u : ℕ → ℝ≥0∞) : SeqLe u u :=
  ⟨1, zero_lt_one, fun n _ ↦ by simp⟩

/-- Transitivity of positive-constant sequence domination. -/
theorem SeqLe.trans {u v w : ℕ → ℝ≥0∞} (huv : SeqLe u v) (hvw : SeqLe v w) : SeqLe u w := by
  obtain ⟨C₁, hC₁, h₁⟩ := huv
  obtain ⟨C₂, hC₂, h₂⟩ := hvw
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun n hn ↦ ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact (h₁ n hn).trans (mul_le_mul_of_nonneg_left (h₂ n hn) zero_le)

/-- Mutual positive-constant domination `u ≈ v` (`u ≲ v` and `v ≲ u`) over `n ≥ 1`. -/
def SeqApprox (u v : ℕ → ℝ≥0∞) : Prop :=
  SeqLe u v ∧ SeqLe v u

theorem seqApprox_def (u v : ℕ → ℝ≥0∞) : SeqApprox u v = (SeqLe u v ∧ SeqLe v u) := (rfl)

@[simp, grind =]
theorem seqApprox_iff {u v : ℕ → ℝ≥0∞} : SeqApprox u v ↔ SeqLe u v ∧ SeqLe v u := Iff.rfl

/-- Reflexivity of asymptotic equivalence `u ≈ u`. -/
theorem SeqApprox.refl (u : ℕ → ℝ≥0∞) : SeqApprox u u := ⟨SeqLe.refl u, SeqLe.refl u⟩

/-- Symmetry of asymptotic equivalence `u ≈ v`. -/
theorem SeqApprox.symm {u v : ℕ → ℝ≥0∞} (h : SeqApprox u v) : SeqApprox v u := ⟨h.2, h.1⟩

/-- Transitivity of asymptotic equivalence `u ≈ v`. -/
theorem SeqApprox.trans {u v w : ℕ → ℝ≥0∞} (huv : SeqApprox u v) (hvw : SeqApprox v w) :
    SeqApprox u w :=
  ⟨huv.1.trans hvw.1, hvw.2.trans huv.2⟩

/-- Near-zero scaling equivalence `F ~ G` on `[0, ∞)`: there exist `c, C, δ > 0` such that
`F(c t) ≤ G(t) ≤ F(C t)` for all `t ∈ [0, δ)`. -/
def NearZeroSim (F G : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ c C δ : ℝ≥0, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ t : ℝ≥0, t < δ → F (c * t) ≤ G t ∧ G t ≤ F (C * t)

theorem nearZeroSim_def (F G : ℝ≥0 → ℝ≥0∞) :
    NearZeroSim F G = (∃ c C δ : ℝ≥0,
      0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ t : ℝ≥0, t < δ → F (c * t) ≤ G t ∧ G t ≤ F (C * t)) := (rfl)

@[simp, grind =]
theorem nearZeroSim_iff {F G : ℝ≥0 → ℝ≥0∞} :
    NearZeroSim F G ↔ ∃ c C δ : ℝ≥0,
      0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ t : ℝ≥0, t < δ → F (c * t) ≤ G t ∧ G t ≤ F (C * t) := Iff.rfl

/-- Reflexivity of near-zero scaling equivalence `F ~ F`. -/
theorem NearZeroSim.refl (F : ℝ≥0 → ℝ≥0∞) : NearZeroSim F F :=
  ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, fun t _ ↦ by simp⟩

/-- Symmetry of near-zero scaling equivalence `F ~ G`. -/
theorem NearZeroSim.symm {F G : ℝ≥0 → ℝ≥0∞} (h : NearZeroSim F G) : NearZeroSim G F := by
  obtain ⟨c, C, δ, hc, hC, hδ, hFG⟩ := h
  refine ⟨C⁻¹, c⁻¹, min (C * δ) (c * δ), inv_pos.2 hC, inv_pos.2 hc,
    lt_min (mul_pos hC hδ) (mul_pos hc hδ), fun s hs ↦ ⟨?_, ?_⟩⟩
  · have hsC : C⁻¹ * s < δ := (inv_mul_lt_iff₀ hC).2 (lt_min_iff.1 hs).1
    have h2 := (hFG (C⁻¹ * s) hsC).2
    rwa [mul_inv_cancel_left₀ hC.ne'] at h2
  · have hsc : c⁻¹ * s < δ := (inv_mul_lt_iff₀ hc).2 (lt_min_iff.1 hs).2
    have h1 := (hFG (c⁻¹ * s) hsc).1
    rwa [mul_inv_cancel_left₀ hc.ne'] at h1

/-- Transitivity of near-zero scaling equivalence `F ~ G`. -/
theorem NearZeroSim.trans {F G H : ℝ≥0 → ℝ≥0∞} (hFG : NearZeroSim F G)
    (hGH : NearZeroSim G H) : NearZeroSim F H := by
  obtain ⟨c₁, C₁, δ₁, hc₁, hC₁, hδ₁, h₁⟩ := hFG
  obtain ⟨c₂, C₂, δ₂, hc₂, hC₂, hδ₂, h₂⟩ := hGH
  refine ⟨c₁ * c₂, C₁ * C₂, min δ₂ (min (c₂⁻¹ * δ₁) (C₂⁻¹ * δ₁)),
    mul_pos hc₁ hc₂, mul_pos hC₁ hC₂,
    lt_min hδ₂ (lt_min (mul_pos (inv_pos.2 hc₂) hδ₁) (mul_pos (inv_pos.2 hC₂) hδ₁)),
    fun t ht ↦ ?_⟩
  have ht₂ : t < δ₂ := (lt_min_iff.1 ht).1
  have ht_rest := (lt_min_iff.1 ht).2
  have hc₂t : c₂ * t < δ₁ := by
    have hlt : t < c₂⁻¹ * δ₁ := (lt_min_iff.1 ht_rest).1
    rwa [lt_inv_mul_iff₀ hc₂] at hlt
  have hC₂t : C₂ * t < δ₁ := by
    have hlt : t < C₂⁻¹ * δ₁ := (lt_min_iff.1 ht_rest).2
    rwa [lt_inv_mul_iff₀ hC₂] at hlt
  refine ⟨?_, ?_⟩
  · rw [mul_assoc]
    exact (h₁ (c₂ * t) hc₂t).1.trans (h₂ t ht₂).1
  · rw [mul_assoc]
    exact (h₂ t ht₂).2.trans (h₁ (C₂ * t) hC₂t).2

/-- Characterization of `F ~ 0`: `F` vanishes identically on some positive interval `[0, δ)`. -/
theorem nearZeroSim_zero_iff {F : ℝ≥0 → ℝ≥0∞} :
    NearZeroSim F 0 ↔ ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ≥0, t < δ → F t = 0 := by
  constructor
  · rintro ⟨c, _, δ, hc, _, hδ, hF⟩
    refine ⟨c * δ, mul_pos hc hδ, fun s hs ↦ ?_⟩
    have hcs : c⁻¹ * s < δ := (inv_mul_lt_iff₀ hc).2 hs
    have hle : F (c * (c⁻¹ * s)) ≤ 0 := (hF (c⁻¹ * s) hcs).1
    rw [mul_inv_cancel_left₀ hc.ne'] at hle
    exact nonpos_iff_eq_zero.1 hle
  · rintro ⟨δ, hδ, hF⟩
    refine ⟨1, 1, δ, zero_lt_one, zero_lt_one, hδ, fun t ht ↦ ?_⟩
    simp [hF t ht]

/-- Local Zygmund power-logarithm profile `t ↦ t^p (1 - log t)^{α p}` on `[0, ∞)`
(extended continuously by `0` at `t = 0`). -/
def zygmundProfile (p α : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  if t = 0 then 0 else ENNReal.ofReal ((t : ℝ) ^ p * (1 - Real.log (t : ℝ)) ^ (α * p))

theorem zygmundProfile_def (p α : ℝ) :
    zygmundProfile p α = fun t : ℝ≥0 ↦
      if t = 0 then 0 else ENNReal.ofReal ((t : ℝ) ^ p * (1 - Real.log (t : ℝ)) ^ (α * p)) := (rfl)

@[simp, grind =]
theorem zygmundProfile_apply (p α : ℝ) (t : ℝ≥0) :
    zygmundProfile p α t =
      if t = 0 then 0 else ENNReal.ofReal ((t : ℝ) ^ p * (1 - Real.log (t : ℝ)) ^ (α * p)) := (rfl)

/-- Value of `zygmundProfile p α` at `t = 0`. -/
theorem zygmundProfile_zero (p α : ℝ) : zygmundProfile p α 0 = 0 := by simp

/-- Explicit formula for `zygmundProfile p α t` when `t > 0`. -/
theorem zygmundProfile_of_pos (p α : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    zygmundProfile p α t =
      ENNReal.ofReal ((t : ℝ) ^ p * (1 - Real.log (t : ℝ)) ^ (α * p)) := by
  simp [ht.ne']

/-- Local exponential Zygmund profile `t ↦ exp(-t^{-1/β})` on `[0, ∞)`
(extended continuously by `0` at `t = 0`). -/
def expZygmundProfile (β : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  if t = 0 then 0 else ENNReal.ofReal (Real.exp (-((t : ℝ) ^ (-1 / β))))

theorem expZygmundProfile_def (β : ℝ) :
    expZygmundProfile β = fun t : ℝ≥0 ↦
      if t = 0 then 0 else ENNReal.ofReal (Real.exp (-((t : ℝ) ^ (-1 / β)))) := (rfl)

@[simp, grind =]
theorem expZygmundProfile_apply (β : ℝ) (t : ℝ≥0) :
    expZygmundProfile β t =
      if t = 0 then 0 else ENNReal.ofReal (Real.exp (-((t : ℝ) ^ (-1 / β)))) := (rfl)

/-- Value of `expZygmundProfile β` at `t = 0`. -/
theorem expZygmundProfile_zero (β : ℝ) : expZygmundProfile β 0 = 0 := by simp

/-- Explicit formula for `expZygmundProfile β t` when `t > 0`. -/
theorem expZygmundProfile_of_pos (β : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    expZygmundProfile β t = ENNReal.ofReal (Real.exp (-((t : ℝ) ^ (-1 / β)))) := by
  simp [ht.ne']

/-- Explicit formula for `expZygmundProfile (-α) t` when `t > 0`. -/
theorem expZygmundProfile_neg_of_pos (α : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    expZygmundProfile (-α) t = ENNReal.ofReal (Real.exp (-((t : ℝ) ^ (1 / α)))) := by
  rw [expZygmundProfile_of_pos (-α) ht]
  congr 4
  ring

/-! ### Characteristic sequences and discrete Lebesgue norms -/

/-- Characteristic sequence `χ_E ∈ 𝓜` of a subset `E ⊆ ℕ`, equal to `1` on `E` and `0` off `E`. -/
def charSeq (E : Set ℕ) : MeasurableSeq := E.indicator 1

theorem charSeq_def (E : Set ℕ) : charSeq E = E.indicator 1 := (rfl)

@[simp, grind =]
theorem charSeq_apply (E : Set ℕ) (n : ℕ) :
    charSeq E n = E.indicator (1 : ℕ → EReal) n := (rfl)

/-- Entry of `charSeq E` at a member `n ∈ E` equals `1`. -/
theorem charSeq_of_mem {E : Set ℕ} {n : ℕ} (hn : n ∈ E) : charSeq E n = 1 := by
  simp [charSeq_apply, hn]

/-- Entry of `charSeq E` at a non-member `n ∉ E` equals `0`. -/
theorem charSeq_of_notMem {E : Set ℕ} {n : ℕ} (hn : n ∉ E) : charSeq E n = 0 := by
  simp [charSeq_apply, hn]

/-- Characteristic sequence of the empty set is `0`. -/
@[simp]
theorem charSeq_empty : charSeq ∅ = 0 := by
  ext n; simp [charSeq_apply]

/-- Every coordinate of `charSeq E` is non-negative. -/
theorem charSeq_nonneg (E : Set ℕ) (n : ℕ) : 0 ≤ charSeq E n := by
  by_cases hn : n ∈ E <;> simp [charSeq_apply, hn]

/-- Coordinatewise modulus of `charSeq E` equals the `ℝ≥0∞` indicator of `E`. -/
theorem enormSeq_charSeq (E : Set ℕ) (n : ℕ) :
    enormSeq (charSeq E) n = E.indicator (1 : ℕ → ℝ≥0∞) n := by
  by_cases hn : n ∈ E
  · simp only [charSeq_apply, enormSeq_apply, Set.indicator_of_mem hn, Pi.one_apply]
    change ((1 : ℝ) : EReal).abs = 1
    rw [EReal.abs_def]
    simp
  · simp [charSeq_apply, enormSeq_apply, hn]

/-- Discrete Lebesgue `(quasi-)norm` `‖a‖_p` of `a ∈ 𝓜` for `p ∈ (0, ∞]`, defined via
`MeasureTheory.eLpNorm` on `(ℕ, Measure.count)`. -/
def seqELpNorm (p : ℝ≥0∞) (a : MeasurableSeq) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm (enormSeq a) p Measure.count

theorem seqELpNorm_def (p : ℝ≥0∞) :
    seqELpNorm p = fun a : MeasurableSeq ↦
      MeasureTheory.eLpNorm (enormSeq a) p Measure.count := (rfl)

@[simp, grind =]
theorem seqELpNorm_apply (p : ℝ≥0∞) (a : MeasurableSeq) :
    seqELpNorm p a = MeasureTheory.eLpNorm (enormSeq a) p Measure.count := (rfl)

/-- Supremum formula `‖a‖_∞ = sup_n |a_n|` for the discrete `ℓ^∞` norm. -/
theorem seqELpNorm_top (a : MeasurableSeq) : seqELpNorm ∞ a = ⨆ n : ℕ, enormSeq a n := by
  rw [seqELpNorm_apply, eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable]
  exact eLpNormEssSup_count (enormSeq a)

/-- Identification `‖a‖_∞ = a*_0` with the initial entry of the decreasing rearrangement. -/
theorem seqELpNorm_top_eq_rearrSeq_zero (a : MeasurableSeq) :
    seqELpNorm ∞ a = rearrSeq a 0 := by
  rw [seqELpNorm_top, rearrSeq_zero_eq_iSup]

/-- Series formula `‖a‖_p = (∑_n |a_n|^p)^{1/p}` for `0 < p < ∞`. -/
theorem seqELpNorm_of_lt_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (a : MeasurableSeq) :
    seqELpNorm p a = (∑' n : ℕ, enormSeq a n ^ p.toReal) ^ (1 / p.toReal) := by
  rw [seqELpNorm_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
    Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
  rfl

/-! ### Banach and quasi-Banach sequence spaces, embeddings, associate norms, and `φ_X` -/

/-- A functional `normX : 𝓜 → [0, ∞]` is a *Banach sequence norm* if `(P1)`–`(P5)` hold:
`(P1)` norm axioms and `‖a‖_X = ‖|a|‖_X`, `(P2)` monotonicity on non-negative sequences,
`(P3)` monotone convergence `0 ≤ a^m ↗ a ⇒ ‖a^m‖_X ↗ ‖a‖_X`, `(P4)` finiteness on finite-measure
characteristic sequences, and `(P5)` local `ℓ¹` control on finite subsets of `ℕ`. -/
structure IsBanachSeqNorm (normX : MeasurableSeq → ℝ≥0∞) : Prop where
  /-- Definiteness: `‖a‖_X = 0 ↔ a = 0`. -/
  eq_zero_iff : ∀ a : MeasurableSeq, normX a = 0 ↔ a = 0
  /-- Real scalar homogeneity: `‖c a‖_X = |c| ‖a‖_X`. -/
  map_seqSMul : ∀ (c : ℝ) (a : MeasurableSeq),
    normX (seqSMul c a) = ENNReal.ofReal |c| * normX a
  /-- Subadditivity: `‖a + b‖_X ≤ ‖a‖_X + ‖b‖_X`. -/
  map_add_le : ∀ a b : MeasurableSeq, normX (a + b) ≤ normX a + normX b
  /-- Lattice invariance under coordinatewise modulus: `‖a‖_X = ‖|a|‖_X`. -/
  map_absSeq : ∀ a : MeasurableSeq, normX a = normX (absSeq a)
  /-- Monotonicity `(P2)`: `0 ≤ a ≤ b ⇒ ‖a‖_X ≤ ‖b‖_X`. -/
  mono_nonneg : ∀ ⦃a b : MeasurableSeq⦄, (∀ n, 0 ≤ a n) → a ≤ b → normX a ≤ normX b
  /-- Order-continuity / Fatou property `(P3)`: `0 ≤ a^m ↗ a ⇒ ⨆_m ‖a^m‖_X = ‖a‖_X`. -/
  iSup_of_monotone : ∀ ⦃aSeq : ℕ → MeasurableSeq⦄ ⦃a : MeasurableSeq⦄,
    (∀ n, 0 ≤ aSeq 0 n) → Monotone aSeq →
    (∀ k, Tendsto (fun m ↦ aSeq m k) atTop (𝓝 (a k))) →
    (⨆ m : ℕ, normX (aSeq m)) = normX a
  /-- Finite-set characteristic finiteness `(P4)`: `m(E) < ∞ ⇒ ‖χ_E‖_X < ∞`. -/
  charSeq_lt_top : ∀ E : Set ℕ, (Measure.count : Measure ℕ) E < ∞ → normX (charSeq E) < ∞
  /-- Local `ℓ¹` control `(P5)`: if `m(E) < ∞`, `∑_{n ∈ E} |a_n| ≤ C_E ‖a‖_X` for all `a ∈ X`. -/
  sum_le_of_measure_lt_top : ∀ E : Set ℕ, (Measure.count : Measure ℕ) E < ∞ →
    ∃ C : ℝ≥0, ∀ a : MeasurableSeq, normX a < ∞ →
      (∑' n : ℕ, E.indicator (enormSeq a) n) ≤ (C : ℝ≥0∞) * normX a

/-- A functional `normX : 𝓜 → [0, ∞]` is a *Banach sequence quasi-norm* if `(Q1)` and `(P2)`–`(P5)`
hold, replacing exact subadditivity by `‖a + b‖_X ≤ C (‖a‖_X + ‖b‖_X)` for some `C > 0`. -/
structure IsQuasiBanachSeqNorm (normX : MeasurableSeq → ℝ≥0∞) : Prop where
  /-- Definiteness: `‖a‖_X = 0 ↔ a = 0`. -/
  eq_zero_iff : ∀ a : MeasurableSeq, normX a = 0 ↔ a = 0
  /-- Real scalar homogeneity: `‖c a‖_X = |c| ‖a‖_X`. -/
  map_seqSMul : ∀ (c : ℝ) (a : MeasurableSeq),
    normX (seqSMul c a) = ENNReal.ofReal |c| * normX a
  /-- Quasi-triangle inequality: `∃ C > 0, ∀ a b, ‖a + b‖_X ≤ C (‖a‖_X + ‖b‖_X)`. -/
  exists_add_le : ∃ C : ℝ, 0 < C ∧ ∀ a b : MeasurableSeq,
    normX (a + b) ≤ ENNReal.ofReal C * (normX a + normX b)
  /-- Lattice invariance under coordinatewise modulus: `‖a‖_X = ‖|a|‖_X`. -/
  map_absSeq : ∀ a : MeasurableSeq, normX a = normX (absSeq a)
  /-- Monotonicity `(P2)`: `0 ≤ a ≤ b ⇒ ‖a‖_X ≤ ‖b‖_X`. -/
  mono_nonneg : ∀ ⦃a b : MeasurableSeq⦄, (∀ n, 0 ≤ a n) → a ≤ b → normX a ≤ normX b
  /-- Order-continuity / Fatou property `(P3)`: `0 ≤ a^m ↗ a ⇒ ⨆_m ‖a^m‖_X = ‖a‖_X`. -/
  iSup_of_monotone : ∀ ⦃aSeq : ℕ → MeasurableSeq⦄ ⦃a : MeasurableSeq⦄,
    (∀ n, 0 ≤ aSeq 0 n) → Monotone aSeq →
    (∀ k, Tendsto (fun m ↦ aSeq m k) atTop (𝓝 (a k))) →
    (⨆ m : ℕ, normX (aSeq m)) = normX a
  /-- Finite-set characteristic finiteness `(P4)`: `m(E) < ∞ ⇒ ‖χ_E‖_X < ∞`. -/
  charSeq_lt_top : ∀ E : Set ℕ, (Measure.count : Measure ℕ) E < ∞ → normX (charSeq E) < ∞
  /-- Local `ℓ¹` control `(P5)`: if `m(E) < ∞`, `∑_{n ∈ E} |a_n| ≤ C_E ‖a‖_X` for all `a ∈ X`. -/
  sum_le_of_measure_lt_top : ∀ E : Set ℕ, (Measure.count : Measure ℕ) E < ∞ →
    ∃ C : ℝ≥0, ∀ a : MeasurableSeq, normX a < ∞ →
      (∑' n : ℕ, E.indicator (enormSeq a) n) ≤ (C : ℝ≥0∞) * normX a

/-- Every Banach sequence norm is a Banach sequence quasi-norm
(with quasi-triangle constant `1`). -/
theorem IsBanachSeqNorm.isQuasiBanachSeqNorm {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsBanachSeqNorm normX) : IsQuasiBanachSeqNorm normX where
  eq_zero_iff := hX.eq_zero_iff
  map_seqSMul := hX.map_seqSMul
  exists_add_le := ⟨1, zero_lt_one, fun a b ↦ by simpa using hX.map_add_le a b⟩
  map_absSeq := hX.map_absSeq
  mono_nonneg := hX.mono_nonneg
  iSup_of_monotone := hX.iSup_of_monotone
  charSeq_lt_top := hX.charSeq_lt_top
  sum_le_of_measure_lt_top := hX.sum_le_of_measure_lt_top

/-- A sequence functional `normX` is *rearrangement-invariant* if `‖a‖_X = ‖b‖_X` whenever
`a_* = b_*`. -/
def IsRearrangementInvariant (normX : MeasurableSeq → ℝ≥0∞) : Prop :=
  ∀ ⦃a b : MeasurableSeq⦄, distFn a = distFn b → normX a = normX b

theorem isRearrangementInvariant_def (normX : MeasurableSeq → ℝ≥0∞) :
    IsRearrangementInvariant normX =
      (∀ ⦃a b : MeasurableSeq⦄, distFn a = distFn b → normX a = normX b) := (rfl)

@[simp, grind =]
theorem isRearrangementInvariant_iff {normX : MeasurableSeq → ℝ≥0∞} :
    IsRearrangementInvariant normX ↔
      ∀ ⦃a b : MeasurableSeq⦄, distFn a = distFn b → normX a = normX b := Iff.rfl

/-- Positive-constant domination `normX ≲ normY` between sequence functionals on `𝓜`. -/
def NormLe (normX normY : MeasurableSeq → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ a : MeasurableSeq, normX a ≤ (C : ℝ≥0∞) * normY a

theorem normLe_def (normX normY : MeasurableSeq → ℝ≥0∞) :
    NormLe normX normY =
      (∃ C : ℝ≥0, 0 < C ∧ ∀ a : MeasurableSeq, normX a ≤ (C : ℝ≥0∞) * normY a) := (rfl)

@[simp, grind =]
theorem normLe_iff {normX normY : MeasurableSeq → ℝ≥0∞} :
    NormLe normX normY ↔
      ∃ C : ℝ≥0, 0 < C ∧ ∀ a : MeasurableSeq, normX a ≤ (C : ℝ≥0∞) * normY a := Iff.rfl

/-- Reflexivity of functional norm domination `normX ≲ normX`. -/
theorem NormLe.refl (normX : MeasurableSeq → ℝ≥0∞) : NormLe normX normX :=
  ⟨1, zero_lt_one, fun a ↦ by simp⟩

/-- Transitivity of functional norm domination. -/
theorem NormLe.trans {normX normY normZ : MeasurableSeq → ℝ≥0∞}
    (hXY : NormLe normX normY) (hYZ : NormLe normY normZ) : NormLe normX normZ := by
  obtain ⟨C₁, hC₁, h₁⟩ := hXY
  obtain ⟨C₂, hC₂, h₂⟩ := hYZ
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun a ↦ ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact (h₁ a).trans (mul_le_mul_of_nonneg_left (h₂ a) zero_le)

/-- Continuous embedding `Y ↪ X` (`SeqEmbedsInto normY normX`), defined by `‖·‖_X ≲ ‖·‖_Y`. -/
def SeqEmbedsInto (normY normX : MeasurableSeq → ℝ≥0∞) : Prop :=
  NormLe normX normY

theorem seqEmbedsInto_def (normY normX : MeasurableSeq → ℝ≥0∞) :
    SeqEmbedsInto normY normX = NormLe normX normY := (rfl)

@[simp, grind =]
theorem seqEmbedsInto_iff {normY normX : MeasurableSeq → ℝ≥0∞} :
    SeqEmbedsInto normY normX ↔ NormLe normX normY := Iff.rfl

/-- Reflexivity of continuous sequence-space embedding `X ↪ X`. -/
theorem SeqEmbedsInto.refl (normX : MeasurableSeq → ℝ≥0∞) : SeqEmbedsInto normX normX :=
  NormLe.refl normX

/-- Transitivity of continuous sequence-space embedding. -/
theorem SeqEmbedsInto.trans {normZ normY normX : MeasurableSeq → ℝ≥0∞}
    (hZY : SeqEmbedsInto normZ normY) (hYX : SeqEmbedsInto normY normX) :
    SeqEmbedsInto normZ normX :=
  NormLe.trans hYX hZY

/-- Coincidence `X = Y` of sequence spaces (`Y ↪ X` and `X ↪ Y`, i.e., `‖·‖_X ≈ ‖·‖_Y`). -/
def SeqCoincides (normX normY : MeasurableSeq → ℝ≥0∞) : Prop :=
  SeqEmbedsInto normX normY ∧ SeqEmbedsInto normY normX

theorem seqCoincides_def (normX normY : MeasurableSeq → ℝ≥0∞) :
    SeqCoincides normX normY = (SeqEmbedsInto normX normY ∧ SeqEmbedsInto normY normX) := (rfl)

@[simp, grind =]
theorem seqCoincides_iff {normX normY : MeasurableSeq → ℝ≥0∞} :
    SeqCoincides normX normY ↔ SeqEmbedsInto normX normY ∧ SeqEmbedsInto normY normX := Iff.rfl

/-- Reflexivity of sequence-space coincidence `X = X`. -/
theorem SeqCoincides.refl (normX : MeasurableSeq → ℝ≥0∞) : SeqCoincides normX normX :=
  ⟨SeqEmbedsInto.refl normX, SeqEmbedsInto.refl normX⟩

/-- Symmetry of sequence-space coincidence `X = Y`. -/
theorem SeqCoincides.symm {normX normY : MeasurableSeq → ℝ≥0∞} (h : SeqCoincides normX normY) :
    SeqCoincides normY normX :=
  ⟨h.2, h.1⟩

/-- Transitivity of sequence-space coincidence. -/
theorem SeqCoincides.trans {normX normY normZ : MeasurableSeq → ℝ≥0∞}
    (hXY : SeqCoincides normX normY) (hYZ : SeqCoincides normY normZ) :
    SeqCoincides normX normZ :=
  ⟨hXY.1.trans hYZ.1, hYZ.2.trans hXY.2⟩

/-- Associate functional `‖a‖_{X'} = sup { ∑_{n=0}^∞ |a_n b_n| : b ∈ 𝓜, ‖b‖_X ≤ 1 }`. -/
def associateNorm (normX : MeasurableSeq → ℝ≥0∞) (a : MeasurableSeq) : ℝ≥0∞ :=
  ⨆ (b : MeasurableSeq) (_ : normX b ≤ 1), ∑' n : ℕ, enormSeq a n * enormSeq b n

theorem associateNorm_def (normX : MeasurableSeq → ℝ≥0∞) :
    associateNorm normX = fun a : MeasurableSeq ↦
      ⨆ (b : MeasurableSeq) (_ : normX b ≤ 1), ∑' n : ℕ, enormSeq a n * enormSeq b n := (rfl)

@[simp, grind =]
theorem associateNorm_apply (normX : MeasurableSeq → ℝ≥0∞) (a : MeasurableSeq) :
    associateNorm normX a =
      ⨆ (b : MeasurableSeq) (_ : normX b ≤ 1), ∑' n : ℕ, enormSeq a n * enormSeq b n := (rfl)

/-- Fundamental sequence `φ_X(n) = ‖χ_{{0, ..., n-1}}‖_X` for `n ∈ ℕ`
(shown independent of the choice of subset `E_n` with `m(E_n) = n` for r.i. spaces). -/
def fundamentalSeq (normX : MeasurableSeq → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  normX (charSeq (Finset.range n : Set ℕ))

theorem fundamentalSeq_def (normX : MeasurableSeq → ℝ≥0∞) :
    fundamentalSeq normX = fun n : ℕ ↦ normX (charSeq (Finset.range n : Set ℕ)) := (rfl)

@[simp, grind =]
theorem fundamentalSeq_apply (normX : MeasurableSeq → ℝ≥0∞) (n : ℕ) :
    fundamentalSeq normX n = normX (charSeq (Finset.range n : Set ℕ)) := (rfl)

/-! ### Orlicz sequence norms and Young function inverses -/

/-- Extended evaluation of `A : ℝ≥0 → ℝ≥0∞` on `[0, ∞]`, mapping `∞` to `∞`. -/
def evalYoung (A : ℝ≥0 → ℝ≥0∞) (x : ℝ≥0∞) : ℝ≥0∞ :=
  x.recTopCoe ∞ A

theorem evalYoung_def (A : ℝ≥0 → ℝ≥0∞) : evalYoung A = fun x : ℝ≥0∞ ↦ x.recTopCoe ∞ A := (rfl)

/-- Extended Young function evaluation sends `∞` to `∞`. -/
@[simp]
theorem evalYoung_top (A : ℝ≥0 → ℝ≥0∞) : evalYoung A ∞ = ∞ := (rfl)

/-- Extended Young function evaluation agrees with `A` on finite arguments `r : ℝ≥0`. -/
@[simp]
theorem evalYoung_coe (A : ℝ≥0 → ℝ≥0∞) (r : ℝ≥0) : evalYoung A (r : ℝ≥0∞) = A r := (rfl)

/-- Extended Young function evaluation at `0` equals `A 0`. -/
@[simp]
theorem evalYoung_zero (A : ℝ≥0 → ℝ≥0∞) : evalYoung A 0 = A 0 := (rfl)

/-- Discrete Luxemburg norm `‖a‖_A = inf { λ > 0 : ∑_{n=0}^∞ A(|a_n| / λ) ≤ 1 }` on `𝓜`. -/
def seqLuxemburgNorm (A : ℝ≥0 → ℝ≥0∞) (a : MeasurableSeq) : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam)
    (_ : (∑' n : ℕ, evalYoung A (enormSeq a n / (lam : ℝ≥0∞))) ≤ 1), (lam : ℝ≥0∞)

theorem seqLuxemburgNorm_def (A : ℝ≥0 → ℝ≥0∞) :
    seqLuxemburgNorm A = fun a : MeasurableSeq ↦
      ⨅ (lam : ℝ≥0) (_ : 0 < lam)
        (_ : (∑' n : ℕ, evalYoung A (enormSeq a n / (lam : ℝ≥0∞))) ≤ 1), (lam : ℝ≥0∞) := (rfl)

@[simp, grind =]
theorem seqLuxemburgNorm_apply (A : ℝ≥0 → ℝ≥0∞) (a : MeasurableSeq) :
    seqLuxemburgNorm A a =
      ⨅ (lam : ℝ≥0) (_ : 0 < lam)
        (_ : (∑' n : ℕ, evalYoung A (enormSeq a n / (lam : ℝ≥0∞))) ≤ 1), (lam : ℝ≥0∞) := (rfl)

/-- Supremum `t₀ = sup { t ≥ 0 : A(t) = 0 }` of the zero locus of a Young function `A`. -/
def youngZeroSup (A : ℝ≥0 → ℝ≥0∞) : ℝ≥0 :=
  sSup {t : ℝ≥0 | A t = 0}

theorem youngZeroSup_def (A : ℝ≥0 → ℝ≥0∞) :
    youngZeroSup A = sSup {t : ℝ≥0 | A t = 0} := (rfl)

/-- Right-continuous generalized inverse `A⁻¹(y) = sup { τ ≥ 0 : A(τ) ≤ y }` on `[0, ∞)`. -/
def youngRightInv (A : ℝ≥0 → ℝ≥0∞) (y : ℝ≥0) : ℝ≥0 :=
  sSup {τ : ℝ≥0 | A τ ≤ (y : ℝ≥0∞)}

theorem youngRightInv_def (A : ℝ≥0 → ℝ≥0∞) :
    youngRightInv A = fun y : ℝ≥0 ↦ sSup {τ : ℝ≥0 | A τ ≤ (y : ℝ≥0∞)} := (rfl)

@[simp, grind =]
theorem youngRightInv_apply (A : ℝ≥0 → ℝ≥0∞) (y : ℝ≥0) :
    youngRightInv A y = sSup {τ : ℝ≥0 | A τ ≤ (y : ℝ≥0∞)} := (rfl)

/-! ### Discrete Lorentz–Zygmund weights and functionals -/

/-- Discrete Lorentz–Zygmund weight `(k + 1)^{1/p - 1/q} (1 + log(k + 1))^α` at `0`-based index
`k : ℕ` (corresponding to `1`-based index `n = k + 1 ≥ 1`, with convention `1 / ∞ = 0`). -/
def lzWeight (p q : ℝ≥0∞) (α : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((k + 1 : ℝ) ^ ((p⁻¹).toReal - (q⁻¹).toReal)) * (1 + Real.log (k + 1 : ℝ)) ^ α)

theorem lzWeight_def (p q : ℝ≥0∞) (α : ℝ) :
    lzWeight p q α = fun k : ℕ ↦ ENNReal.ofReal
      (((k + 1 : ℝ) ^ ((p⁻¹).toReal - (q⁻¹).toReal)) * (1 + Real.log (k + 1 : ℝ)) ^ α) := (rfl)

@[simp, grind =]
theorem lzWeight_apply (p q : ℝ≥0∞) (α : ℝ) (k : ℕ) :
    lzWeight p q α k = ENNReal.ofReal
      (((k + 1 : ℝ) ^ ((p⁻¹).toReal - (q⁻¹).toReal)) * (1 + Real.log (k + 1 : ℝ)) ^ α) := (rfl)

/-- Lorentz–Zygmund sequence functional `‖a‖_{p,q;α} = ‖a*_n n^{1/p - 1/q} (1 + log n)^α‖_q`. -/
def lorentzZygmundNorm (p q : ℝ≥0∞) (α : ℝ) (a : MeasurableSeq) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm (fun k : ℕ ↦ rearrSeq a k * lzWeight p q α k) q Measure.count

theorem lorentzZygmundNorm_def (p q : ℝ≥0∞) (α : ℝ) :
    lorentzZygmundNorm p q α = fun a : MeasurableSeq ↦
      MeasureTheory.eLpNorm (fun k : ℕ ↦ rearrSeq a k * lzWeight p q α k) q Measure.count := (rfl)

@[simp, grind =]
theorem lorentzZygmundNorm_apply (p q : ℝ≥0∞) (α : ℝ) (a : MeasurableSeq) :
    lorentzZygmundNorm p q α a =
      MeasureTheory.eLpNorm (fun k : ℕ ↦ rearrSeq a k * lzWeight p q α k) q Measure.count := (rfl)

/-- Modified Lorentz–Zygmund sequence functional
`‖a‖_{(p,q;α)} = ‖a**_n n^{1/p - 1/q} (1 + log n)^α‖_q` built from the maximal sequence `a**`. -/
def modLorentzZygmundNorm (p q : ℝ≥0∞) (α : ℝ) (a : MeasurableSeq) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm (fun k : ℕ ↦ maxSeq a k * lzWeight p q α k) q Measure.count

theorem modLorentzZygmundNorm_def (p q : ℝ≥0∞) (α : ℝ) :
    modLorentzZygmundNorm p q α = fun a : MeasurableSeq ↦
      MeasureTheory.eLpNorm (fun k : ℕ ↦ maxSeq a k * lzWeight p q α k) q Measure.count := (rfl)

@[simp, grind =]
theorem modLorentzZygmundNorm_apply (p q : ℝ≥0∞) (α : ℝ) (a : MeasurableSeq) :
    modLorentzZygmundNorm p q α a =
      MeasureTheory.eLpNorm (fun k : ℕ ↦ maxSeq a k * lzWeight p q α k) q Measure.count := (rfl)

end Papers.arxiv_2609_17143
