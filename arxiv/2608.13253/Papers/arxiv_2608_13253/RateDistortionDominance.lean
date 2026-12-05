module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwen Fu, Ming Xiao, "Resource-efficient
   Semantic Coding Schemes with Manifold-constrained Hyper-connections", arXiv:2608.13253 (v1),
   https://arxiv.org/abs/2608.13253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_13253.BaselineInclusion

import Mathlib.Tactic

/-!
# End-to-End Coding Schemes, Two-Stage Adaptation, and Rate-Distortion Dominance

End-to-end transceiver coding schemes, two-stage semantic pre-training and task-oriented (`TOC`)
head adaptation, achievable rate-distortion (`RD`) and distortion-rate (`DR`) functions, and
`RD`/`DR` dominance of manifold-constrained hyper-connection (`mHC`) coding schemes over
single-stream residual baselines for Fu and Xiao (`arXiv:2608.13253v1`), proved under standard
Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2608_13253.CodingScheme`, `Papers.arxiv_2608_13253.mkCodingScheme`,
  `Papers.arxiv_2608_13253.tocAdaptCodingScheme`,
  `Papers.arxiv_2608_13253.tocAdaptCodingScheme_rate_eq`,
  `Papers.arxiv_2608_13253.tocAdaptCodingScheme_valid_eq`,
  `Papers.arxiv_2608_13253.codingSchemeFamily`, `Papers.arxiv_2608_13253.baselineSchemeClass`,
  `Papers.arxiv_2608_13253.mhcSchemeClass`,
  `Papers.arxiv_2608_13253.lem_baseline_scheme_inclusion`:
  end-to-end transceiver coding schemes with symbol-support admissibility, frozen-backbone `TOC`
  adaptation preserving the entropy bottleneck coding rate and support admissibility, and
  baseline-into-`mHC` coding-scheme inclusion.
- `Papers.arxiv_2608_13253.expectedSchemeDistortion`,
  `Papers.arxiv_2608_13253.expectedSchemeRate`,
  `Papers.arxiv_2608_13253.expectedSchemeRate_nonneg_of_mem_codingSchemeFamily`,
  `Papers.arxiv_2608_13253.rdFeasibleSchemes`, `Papers.arxiv_2608_13253.drFeasibleSchemes`,
  `Papers.arxiv_2608_13253.achievableDistortion`, `Papers.arxiv_2608_13253.achievableRate`,
  `Papers.arxiv_2608_13253.achievableDistortionReal`,
  `Papers.arxiv_2608_13253.achievableRateReal`:
  expected distortion/rate functionals, `P`-a.e. support-admissible and integrability-guarded
  feasible sets, and extended-real and real achievable `RD`/`DR` functions.
- `Papers.arxiv_2608_13253.achievableDistortion_anti`,
  `Papers.arxiv_2608_13253.achievableRate_anti`,
  `Papers.arxiv_2608_13253.achievableDistortion_le_of_subset`,
  `Papers.arxiv_2608_13253.achievableRate_le_of_subset`,
  `Papers.arxiv_2608_13253.achievableDistortion_le_iff_achievableRate_le_of_attained`,
  `Papers.arxiv_2608_13253.thm_rd_dominance_mhc`,
  `Papers.arxiv_2608_13253.thm_rd_dominance_mhc_real`,
  `Papers.arxiv_2608_13253.mhc_rd_dominance_fin4_nonvacuous`:
  monotonicity, attainment equivalence, `mHC` rate-distortion dominance, and joint non-vacuity on
  `S = Fin 4`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2608.13253v1`):
  - `\label{sec:method_train}` (`\label{alg:training}`, lines 441–485):
    `tocAdaptCodingScheme`, `tocAdaptCodingScheme_rate_eq`, `tocAdaptCodingScheme_valid_eq`,
    `expectedSchemeRate_tocAdaptCodingScheme`.
  - `\label{sec:theory_rd}` (`\label{lem:baseline_inclusion_main}`,
    lines 659–698) and `\label{app:proof_rd_dominance}` (lines 1122–1136):
    `lem_baseline_scheme_inclusion`, `achievableDistortion`, `achievableRate`,
    `achievableDistortion_anti`, `achievableRate_anti`,
    `achievableDistortion_le_iff_achievableRate_le_of_attained`, `thm_rd_dominance_mhc`,
    `thm_rd_dominance_mhc_real`, `mhc_rd_dominance_fin4_nonvacuous`.

## Formalization Notes

See `Papers.arxiv_2608_13253.BaselineInclusion` and `README.md#formalization-notes` for the
uniform-softmax repair of `\label{lem:baseline_inclusion_main}` consumed by
`lem_baseline_scheme_inclusion`, `thm_rd_dominance_mhc`, and `thm_rd_dominance_mhc_real`.
-/

public section

namespace Papers.arxiv_2608_13253

open Matrix Finset MeasureTheory ProbabilityTheory BigOperators

/-! ### End-to-End Transceiver Coding Schemes and Two-Stage TOC Adaptation -/

section RateDistortionDominance

variable {Ω D M K α WOut UHat Y YHat : Type*} {L : ℕ}

/-- An end-to-end semantic or task-oriented coding scheme on sample space `Ω` with prediction
space `YHat`, pairing receiver predictions `predict` with entropy-bottleneck code lengths `rate`
and symbol-support admissibility `valid`. -/
@[ext]
structure CodingScheme (Ω YHat : Type*) where
  /-- Reconstructed semantic or task prediction `sHat(ω)` produced at the receiver. -/
  predict : Ω → YHat
  /-- Realized entropy-bottleneck coding length `R(zHat(ω))` in bits on support-admissible
  samples. -/
  rate : Ω → ℝ
  /-- Support-admissibility predicate ensuring every quantized symbol receives positive probability
  under the entropy-bottleneck prior (so arithmetic coding length is finite rather than `+∞`). -/
  valid : Ω → Prop

/-- End-to-end transceiver coding scheme induced by source map `src`, encoder `enc`, power
normalizer `pNorm`, quantizer `quant`, factorized entropy-bottleneck prior `q`, wireless channel
`chan`, and receiver decoder/head `dec`. -/
noncomputable def mkCodingScheme [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (dec : WOut → YHat) : CodingScheme Ω YHat where
  predict ω := dec (chan ω (quant ω (pNorm (enc (src ω)))))
  rate ω := ebCodeLength (fun i a ↦ (q i a).toReal) (quant ω (pNorm (enc (src ω))))
  valid ω := ∀ i, q i (quant ω (pNorm (enc (src ω))) i) ≠ 0

@[simp, grind =]
theorem mkCodingScheme_predict [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (dec : WOut → YHat) (ω : Ω) :
    (mkCodingScheme src pNorm quant chan enc q dec).predict ω =
      dec (chan ω (quant ω (pNorm (enc (src ω))))) := by rfl

@[simp, grind =]
theorem mkCodingScheme_rate [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (dec : WOut → YHat) (ω : Ω) :
    (mkCodingScheme src pNorm quant chan enc q dec).rate ω =
      ebCodeLength (fun i a ↦ (q i a).toReal) (quant ω (pNorm (enc (src ω)))) := by rfl

@[simp, grind =]
theorem mkCodingScheme_valid [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (dec : WOut → YHat) (ω : Ω) :
    (mkCodingScheme src pNorm quant chan enc q dec).valid ω ↔
      ∀ i, q i (quant ω (pNorm (enc (src ω))) i) ≠ 0 := by rfl

/-- On any support-admissible sample `ω`, every quantized feature `zHat_i(ω)` has strictly
positive prior mass in `(0, 1]`, so `mkCodingScheme` has nonnegative finite bit-length without
hitting `Real.log 0 = 0`. -/
theorem mkCodingScheme_rate_nonneg_of_valid [Fintype K] (src : Ω → D → ℝ)
    (pNorm : (K → ℝ) → (K → ℝ)) (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (dec : WOut → YHat) {ω : Ω}
    (hValid : (mkCodingScheme src pNorm quant chan enc q dec).valid ω) :
    0 ≤ (mkCodingScheme src pNorm quant chan enc q dec).rate ω := by
  rw [mkCodingScheme_rate]
  have hVal := (mkCodingScheme_valid src pNorm quant chan enc q dec ω).mp hValid
  exact ebCodeLength_nonneg _
    (fun i ↦ ENNReal.toReal_pos (hVal i) ((q i).apply_ne_top _))
    (fun i ↦ by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((q i).coe_le_one _))

/-- Stage-2 task-oriented (`TOC`) adaptation of a frozen pretrained transceiver backbone
`(enc, q, chDec)`: replaces the Stage-1 semantic head `tSem` with a lightweight task head
`tTask : UHat → YHat` composed after the frozen channel decoder `chDec : WOut → UHat`. -/
noncomputable def tocAdaptCodingScheme [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (chDec : WOut → UHat) (tTask : UHat → YHat) :
    CodingScheme Ω YHat :=
  mkCodingScheme src pNorm quant chan enc q (tTask ∘ chDec)

@[simp, grind =]
theorem tocAdaptCodingScheme_rate [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (chDec : WOut → UHat) (tTask : UHat → YHat)
    (ω : Ω) :
    (tocAdaptCodingScheme src pNorm quant chan enc q chDec tTask).rate ω =
      ebCodeLength (fun i a ↦ (q i a).toReal) (quant ω (pNorm (enc (src ω)))) := by rfl

@[simp, grind =]
theorem tocAdaptCodingScheme_valid [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (chDec : WOut → UHat) (tTask : UHat → YHat)
    (ω : Ω) :
    (tocAdaptCodingScheme src pNorm quant chan enc q chDec tTask).valid ω ↔
      ∀ i, q i (quant ω (pNorm (enc (src ω))) i) ≠ 0 := by rfl

/-- Freezing the pretrained Stage-1 transceiver backbone `(enc, q, chDec)` during Stage-2 `TOC`
head adaptation leaves the pointwise entropy-bottleneck coding length strictly unchanged across any
choice of semantic head `tSem` and task head `tTask`. -/
theorem tocAdaptCodingScheme_rate_eq {Y SemOut : Type*} [Fintype K] (src : Ω → D → ℝ)
    (pNorm : (K → ℝ) → (K → ℝ)) (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (chDec : WOut → UHat)
    (tSem : UHat → SemOut) (tTask : UHat → Y) :
    (tocAdaptCodingScheme src pNorm quant chan enc q chDec tTask).rate =
      (mkCodingScheme src pNorm quant chan enc q (tSem ∘ chDec)).rate := by rfl

/-- Freezing the pretrained Stage-1 transceiver backbone `(enc, q, chDec)` during Stage-2 `TOC`
head adaptation leaves pointwise symbol-support admissibility strictly unchanged across heads. -/
theorem tocAdaptCodingScheme_valid_eq {Y SemOut : Type*} [Fintype K] (src : Ω → D → ℝ)
    (pNorm : (K → ℝ) → (K → ℝ)) (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (chDec : WOut → UHat)
    (tSem : UHat → SemOut) (tTask : UHat → Y) :
    (tocAdaptCodingScheme src pNorm quant chan enc q chDec tTask).valid =
      (mkCodingScheme src pNorm quant chan enc q (tSem ∘ chDec)).valid := by rfl

/-- End-to-end coding scheme family generated over `encs`, `ebPriors`, and `decoders`. -/
def codingSchemeFamily [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (ebPriors : Set (K → PMF α))
    (chan : Ω → (K → α) → WOut) (decoders : Set (WOut → YHat))
    (encs : Set ((D → ℝ) → (K → ℝ))) : Set (CodingScheme Ω YHat) :=
  {f | ∃ enc ∈ encs, ∃ q ∈ ebPriors, ∃ dec ∈ decoders,
    f = mkCodingScheme src pNorm quant chan enc q dec}

@[simp, grind =]
theorem mem_codingSchemeFamily_iff [Fintype K] {src : Ω → D → ℝ} {pNorm : (K → ℝ) → (K → ℝ)}
    {quant : Ω → (K → ℝ) → (K → α)} {ebPriors : Set (K → PMF α)}
    {chan : Ω → (K → α) → WOut} {decoders : Set (WOut → YHat)}
    {encs : Set ((D → ℝ) → (K → ℝ))} {f : CodingScheme Ω YHat} :
    f ∈ codingSchemeFamily src pNorm quant ebPriors chan decoders encs ↔
      ∃ enc ∈ encs, ∃ q ∈ ebPriors, ∃ dec ∈ decoders,
        f = mkCodingScheme src pNorm quant chan enc q dec := by rfl

/-- Monotonicity of `codingSchemeFamily` in the encoder class `encs`. -/
theorem codingSchemeFamily_mono [Fintype K] {src : Ω → D → ℝ} {pNorm : (K → ℝ) → (K → ℝ)}
    {quant : Ω → (K → ℝ) → (K → α)} {ebPriors : Set (K → PMF α)}
    {chan : Ω → (K → α) → WOut} {decoders : Set (WOut → YHat)}
    {encs₁ encs₂ : Set ((D → ℝ) → (K → ℝ))} (hSub : encs₁ ⊆ encs₂) :
    codingSchemeFamily src pNorm quant ebPriors chan decoders encs₁ ⊆
      codingSchemeFamily src pNorm quant ebPriors chan decoders encs₂ := by
  intro f hf; rcases mem_codingSchemeFamily_iff.mp hf with ⟨enc, henc, q, hq, dec, hdec, rfl⟩
  exact mem_codingSchemeFamily_iff.mpr ⟨enc, hSub henc, q, hq, dec, hdec, rfl⟩

/-- End-to-end hypothesis class of single-stream residual baseline coding schemes. -/
def baselineSchemeClass [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (ebPriors : Set (K → PMF α))
    (chan : Ω → (K → α) → WOut) (decoders : Set (WOut → YHat))
    (subblocks : Fin L → Set ((D → ℝ) → (D → ℝ))) (norm : (D → ℝ) → (D → ℝ))
    (chEncs : Set ((D → ℝ) → (K → ℝ))) : Set (CodingScheme Ω YHat) :=
  codingSchemeFamily src pNorm quant ebPriors chan decoders
    (baselineEncoderClass subblocks norm chEncs)

/-- Definitional unfolding of `baselineSchemeClass`. -/
theorem baselineSchemeClass_def [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (ebPriors : Set (K → PMF α))
    (chan : Ω → (K → α) → WOut) (decoders : Set (WOut → YHat))
    (subblocks : Fin L → Set ((D → ℝ) → (D → ℝ))) (norm : (D → ℝ) → (D → ℝ))
    (chEncs : Set ((D → ℝ) → (K → ℝ))) :
    baselineSchemeClass src pNorm quant ebPriors chan decoders subblocks norm chEncs =
      codingSchemeFamily src pNorm quant ebPriors chan decoders
        (baselineEncoderClass subblocks norm chEncs) := by rfl

/-- End-to-end hypothesis class of `S`-stream `mHC` coding schemes. -/
def mhcSchemeClass (S : Type*) [Fintype S] [DecidableEq S] [Fintype K]
    (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (ebPriors : Set (K → PMF α))
    (chan : Ω → (K → α) → WOut) (decoders : Set (WOut → YHat))
    (subblocks : Fin L → Set ((D → ℝ) → (D → ℝ))) (norm : (D → ℝ) → (D → ℝ))
    (chEncs : Set ((D → ℝ) → (K → ℝ))) : Set (CodingScheme Ω YHat) :=
  codingSchemeFamily src pNorm quant ebPriors chan decoders
    (mhcEncoderClass S subblocks norm chEncs)

/-- Definitional unfolding of `mhcSchemeClass`. -/
theorem mhcSchemeClass_def (S : Type*) [Fintype S] [DecidableEq S] [Fintype K]
    (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (ebPriors : Set (K → PMF α))
    (chan : Ω → (K → α) → WOut) (decoders : Set (WOut → YHat))
    (subblocks : Fin L → Set ((D → ℝ) → (D → ℝ))) (norm : (D → ℝ) → (D → ℝ))
    (chEncs : Set ((D → ℝ) → (K → ℝ))) :
    mhcSchemeClass S src pNorm quant ebPriors chan decoders subblocks norm chEncs =
      codingSchemeFamily src pNorm quant ebPriors chan decoders
        (mhcEncoderClass S subblocks norm chEncs) := by rfl

/-- End-to-end baseline coding scheme inclusion into `mhcSchemeClass`. -/
theorem lem_baseline_scheme_inclusion (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype D] [Fintype M] [Fintype K] (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (ebPriors : Set (K → PMF α))
    (chan : Ω → (K → α) → WOut) (decoders : Set (WOut → YHat))
    (Φ : Fin L → Set ((D → ℝ) → (M → ℝ))) (norm : (D → ℝ) → (D → ℝ)) :
    baselineSchemeClass src pNorm quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K) ⊆
    mhcSchemeClass S src pNorm quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K) := by
  rw [baselineSchemeClass_def, mhcSchemeClass_def]
  exact codingSchemeFamily_mono (baselineEncoderClass_proj_subset_mhcEncoderClass S Φ norm)

/-- Expected task distortion `∫ ω, loss (f.predict ω) (target ω) ∂P` of a coding scheme `f`. -/
noncomputable def expectedSchemeDistortion [MeasurableSpace Ω]
    (P : Measure Ω) (loss : YHat → Y → ℝ) (target : Ω → Y) (f : CodingScheme Ω YHat) : ℝ :=
  ∫ ω, loss (f.predict ω) (target ω) ∂P

@[simp, grind =]
theorem expectedSchemeDistortion_apply [MeasurableSpace Ω]
    (P : Measure Ω) (loss : YHat → Y → ℝ) (target : Ω → Y) (f : CodingScheme Ω YHat) :
    expectedSchemeDistortion P loss target f = ∫ ω, loss (f.predict ω) (target ω) ∂P := by rfl

/-- Expected entropy-bottleneck rate `∫ ω, f.rate ω ∂P` of a coding scheme `f`. -/
noncomputable def expectedSchemeRate [MeasurableSpace Ω]
    (P : Measure Ω) (f : CodingScheme Ω YHat) : ℝ := ∫ ω, f.rate ω ∂P

@[simp, grind =]
theorem expectedSchemeRate_apply [MeasurableSpace Ω] (P : Measure Ω) (f : CodingScheme Ω YHat) :
    expectedSchemeRate P f = ∫ ω, f.rate ω ∂P := by rfl

/-- Every scheme in `codingSchemeFamily` that is `P`-almost-everywhere support-admissible has
nonnegative expected coding rate. -/
theorem expectedSchemeRate_nonneg_of_mem_codingSchemeFamily [MeasurableSpace Ω] [Fintype K]
    (P : Measure Ω) {src : Ω → D → ℝ} {pNorm : (K → ℝ) → (K → ℝ)}
    {quant : Ω → (K → ℝ) → (K → α)} {ebPriors : Set (K → PMF α)}
    {chan : Ω → (K → α) → WOut} {decoders : Set (WOut → YHat)}
    {encs : Set ((D → ℝ) → (K → ℝ))} {f : CodingScheme Ω YHat}
    (hf : f ∈ codingSchemeFamily src pNorm quant ebPriors chan decoders encs)
    (hValid : ∀ᵐ ω ∂P, f.valid ω) :
    0 ≤ expectedSchemeRate P f := by
  rcases mem_codingSchemeFamily_iff.mp hf with ⟨enc, _, q, _, dec, _, rfl⟩
  rw [expectedSchemeRate_apply]
  exact integral_nonneg_of_ae
    (hValid.mono fun _ hω ↦ mkCodingScheme_rate_nonneg_of_valid src pNorm quant chan enc q dec hω)

/-- Expected entropy-bottleneck rate is preserved identically when adapting a frozen Stage-1
semantic transceiver to a Stage-2 `TOC` head. -/
theorem expectedSchemeRate_tocAdaptCodingScheme {SemOut : Type*} [MeasurableSpace Ω] [Fintype K]
    (P : Measure Ω) (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (chan : Ω → (K → α) → WOut)
    (enc : (D → ℝ) → (K → ℝ)) (q : K → PMF α) (chDec : WOut → UHat)
    (tSem : UHat → SemOut) (tTask : UHat → YHat) :
    expectedSchemeRate P (tocAdaptCodingScheme src pNorm quant chan enc q chDec tTask) =
      expectedSchemeRate P (mkCodingScheme src pNorm quant chan enc q (tSem ∘ chDec)) := by
  simp [expectedSchemeRate_apply]

/-- Compatibility of `expectedSchemeDistortion` and `expectedSchemeRate` with
`rateTaskObjective`. -/
theorem rateTaskObjective_codingScheme [MeasurableSpace Ω]
    (P : Measure Ω) (loss : YHat → Y → ℝ) (target : Ω → Y) (f : CodingScheme Ω YHat) (lam : ℝ) :
    rateTaskObjective P (fun ω ↦ loss (f.predict ω) (target ω)) f.rate lam =
      expectedSchemeDistortion P loss target f + lam * expectedSchemeRate P f := by
  simp [rateTaskObjective_apply, expectedSchemeDistortion_apply, expectedSchemeRate_apply]

/-- `P`-a.e. support-admissible and integrability-guarded rate-constrained feasible subset of `F`
at rate budget `R`. Requiring `∀ᵐ ω ∂P, f.valid ω` excludes quantized symbols outside the support
of the entropy-bottleneck prior (which have infinite Shannon code length rather than `0` bits). -/
def rdFeasibleSchemes [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ) (target : Ω → Y)
    (F : Set (CodingScheme Ω YHat)) (R : ℝ) : Set (CodingScheme Ω YHat) :=
  {f ∈ F | (∀ᵐ ω ∂P, f.valid ω) ∧ Integrable (fun ω ↦ loss (f.predict ω) (target ω)) P ∧
    Integrable f.rate P ∧ expectedSchemeRate P f ≤ R}

@[simp, grind =]
theorem mem_rdFeasibleSchemes_iff [MeasurableSpace Ω] {P : Measure Ω} {loss : YHat → Y → ℝ}
    {target : Ω → Y} {F : Set (CodingScheme Ω YHat)} {R : ℝ} {f : CodingScheme Ω YHat} :
    f ∈ rdFeasibleSchemes P loss target F R ↔
      f ∈ F ∧ (∀ᵐ ω ∂P, f.valid ω) ∧ Integrable (fun ω ↦ loss (f.predict ω) (target ω)) P ∧
        Integrable f.rate P ∧ expectedSchemeRate P f ≤ R := by rfl

/-- `P`-a.e. support-admissible and integrability-guarded distortion-constrained feasible subset
of `F` at distortion target `D`. -/
def drFeasibleSchemes [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ) (target : Ω → Y)
    (F : Set (CodingScheme Ω YHat)) (D : ℝ) : Set (CodingScheme Ω YHat) :=
  {f ∈ F | (∀ᵐ ω ∂P, f.valid ω) ∧ Integrable (fun ω ↦ loss (f.predict ω) (target ω)) P ∧
    Integrable f.rate P ∧ expectedSchemeDistortion P loss target f ≤ D}

@[simp, grind =]
theorem mem_drFeasibleSchemes_iff [MeasurableSpace Ω] {P : Measure Ω} {loss : YHat → Y → ℝ}
    {target : Ω → Y} {F : Set (CodingScheme Ω YHat)} {D : ℝ} {f : CodingScheme Ω YHat} :
    f ∈ drFeasibleSchemes P loss target F D ↔
      f ∈ F ∧ (∀ᵐ ω ∂P, f.valid ω) ∧ Integrable (fun ω ↦ loss (f.predict ω) (target ω)) P ∧
        Integrable f.rate P ∧ expectedSchemeDistortion P loss target f ≤ D := by rfl

/-- Achievable rate-distortion function `D^\star_F(R) ∈ EReal` over `rdFeasibleSchemes`. -/
noncomputable def achievableDistortion [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) (R : ℝ) : EReal :=
  sInf ((fun f ↦ (expectedSchemeDistortion P loss target f : EReal)) ''
    rdFeasibleSchemes P loss target F R)

/-- Definitional unfolding of `achievableDistortion`. -/
theorem achievableDistortion_def [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) (R : ℝ) :
    achievableDistortion P loss target F R =
      sInf ((fun f ↦ (expectedSchemeDistortion P loss target f : EReal)) ''
        rdFeasibleSchemes P loss target F R) := by rfl

/-- Achievable distortion-rate function `R^\star_F(D) ∈ EReal` over `drFeasibleSchemes`. -/
noncomputable def achievableRate [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) (D : ℝ) : EReal :=
  sInf ((fun f ↦ (expectedSchemeRate P f : EReal)) '' drFeasibleSchemes P loss target F D)

/-- Definitional unfolding of `achievableRate`. -/
theorem achievableRate_def [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) (D : ℝ) :
    achievableRate P loss target F D =
      sInf ((fun f ↦ (expectedSchemeRate P f : EReal)) '' drFeasibleSchemes P loss target F D) := by
  rfl

/-- Real-valued achievable rate-distortion function `sInf` on `ℝ` over `rdFeasibleSchemes`. -/
noncomputable def achievableDistortionReal [MeasurableSpace Ω] (P : Measure Ω)
    (loss : YHat → Y → ℝ) (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) (R : ℝ) : ℝ :=
  sInf (expectedSchemeDistortion P loss target '' rdFeasibleSchemes P loss target F R)

/-- Definitional unfolding of `achievableDistortionReal`. -/
theorem achievableDistortionReal_def [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) (R : ℝ) :
    achievableDistortionReal P loss target F R =
      sInf (expectedSchemeDistortion P loss target '' rdFeasibleSchemes P loss target F R) := by rfl

/-- Real-valued achievable distortion-rate function `sInf` on `ℝ` over `drFeasibleSchemes`. -/
noncomputable def achievableRateReal [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) (D : ℝ) : ℝ :=
  sInf (expectedSchemeRate P '' drFeasibleSchemes P loss target F D)

/-- Definitional unfolding of `achievableRateReal`. -/
theorem achievableRateReal_def [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) (D : ℝ) :
    achievableRateReal P loss target F D =
      sInf (expectedSchemeRate P '' drFeasibleSchemes P loss target F D) := by rfl

/-- Relaxing the rate constraint `R₁ ≤ R₂` cannot increase `achievableDistortion`. -/
theorem achievableDistortion_anti [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) :
    Antitone (achievableDistortion P loss target F) := by
  intro R₁ R₂ hR; rw [achievableDistortion_def, achievableDistortion_def]
  refine sInf_le_sInf (Set.image_mono fun f hf ↦ ?_)
  rcases mem_rdFeasibleSchemes_iff.mp hf with ⟨hfF, hVal, hIntL, hIntR, hle⟩
  exact mem_rdFeasibleSchemes_iff.mpr ⟨hfF, hVal, hIntL, hIntR, hle.trans hR⟩

/-- Relaxing the distortion target `D₁ ≤ D₂` cannot increase `achievableRate`. -/
theorem achievableRate_anti [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) (F : Set (CodingScheme Ω YHat)) :
    Antitone (achievableRate P loss target F) := by
  intro D₁ D₂ hD; rw [achievableRate_def, achievableRate_def]
  refine sInf_le_sInf (Set.image_mono fun f hf ↦ ?_)
  rcases mem_drFeasibleSchemes_iff.mp hf with ⟨hfF, hVal, hIntL, hIntR, hle⟩
  exact mem_drFeasibleSchemes_iff.mpr ⟨hfF, hVal, hIntL, hIntR, hle.trans hD⟩

/-- Enlarging the hypothesis class `F₁ ⊆ F₂` cannot increase `achievableDistortion`. -/
theorem achievableDistortion_le_of_subset [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) {F₁ F₂ : Set (CodingScheme Ω YHat)} (hSub : F₁ ⊆ F₂) (R : ℝ) :
    achievableDistortion P loss target F₂ R ≤ achievableDistortion P loss target F₁ R := by
  rw [achievableDistortion_def, achievableDistortion_def]
  refine sInf_le_sInf (Set.image_mono fun f hf ↦ ?_)
  rcases mem_rdFeasibleSchemes_iff.mp hf with ⟨hfF, hrest⟩
  exact mem_rdFeasibleSchemes_iff.mpr ⟨hSub hfF, hrest⟩

/-- Enlarging the hypothesis class `F₁ ⊆ F₂` cannot increase `achievableRate`. -/
theorem achievableRate_le_of_subset [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) {F₁ F₂ : Set (CodingScheme Ω YHat)} (hSub : F₁ ⊆ F₂) (D : ℝ) :
    achievableRate P loss target F₂ D ≤ achievableRate P loss target F₁ D := by
  rw [achievableRate_def, achievableRate_def]
  refine sInf_le_sInf (Set.image_mono fun f hf ↦ ?_)
  rcases mem_drFeasibleSchemes_iff.mp hf with ⟨hfF, hrest⟩
  exact mem_drFeasibleSchemes_iff.mpr ⟨hSub hfF, hrest⟩

/-- Real-valued subset dominance for `achievableDistortionReal` under feasibility and lower
bound. -/
theorem achievableDistortionReal_le_of_subset [MeasurableSpace Ω] (P : Measure Ω)
    (loss : YHat → Y → ℝ) (target : Ω → Y) {F₁ F₂ : Set (CodingScheme Ω YHat)} (hSub : F₁ ⊆ F₂)
    {R : ℝ} (hNe : (rdFeasibleSchemes P loss target F₁ R).Nonempty)
    (hBdd : BddBelow (expectedSchemeDistortion P loss target ''
      rdFeasibleSchemes P loss target F₂ R)) :
    achievableDistortionReal P loss target F₂ R ≤ achievableDistortionReal P loss target F₁ R := by
  rw [achievableDistortionReal_def, achievableDistortionReal_def]
  refine csInf_le_csInf hBdd (hNe.image _) (Set.image_mono fun f hf ↦ ?_)
  rcases mem_rdFeasibleSchemes_iff.mp hf with ⟨hfF, hrest⟩
  exact mem_rdFeasibleSchemes_iff.mpr ⟨hSub hfF, hrest⟩

/-- Real-valued subset dominance for `achievableRateReal` under feasibility and lower bound. -/
theorem achievableRateReal_le_of_subset [MeasurableSpace Ω] (P : Measure Ω) (loss : YHat → Y → ℝ)
    (target : Ω → Y) {F₁ F₂ : Set (CodingScheme Ω YHat)} (hSub : F₁ ⊆ F₂) {D : ℝ}
    (hNe : (drFeasibleSchemes P loss target F₁ D).Nonempty)
    (hBdd : BddBelow (expectedSchemeRate P '' drFeasibleSchemes P loss target F₂ D)) :
    achievableRateReal P loss target F₂ D ≤ achievableRateReal P loss target F₁ D := by
  rw [achievableRateReal_def, achievableRateReal_def]
  refine csInf_le_csInf hBdd (hNe.image _) (Set.image_mono fun f hf ↦ ?_)
  rcases mem_drFeasibleSchemes_iff.mp hf with ⟨hfF, hrest⟩
  exact mem_drFeasibleSchemes_iff.mpr ⟨hSub hfF, hrest⟩

/-- Equivalence between `RD` dominance and `DR` dominance when `P`-a.e. support-admissible schemes
in `F₂` have nonnegative expected rates and nonempty feasible sets in `F₁` attain their infima. -/
theorem achievableDistortion_le_iff_achievableRate_le_of_attained [MeasurableSpace Ω]
    (P : Measure Ω) (loss : YHat → Y → ℝ) (target : Ω → Y) (F₁ F₂ : Set (CodingScheme Ω YHat))
    (hRate₂ : ∀ f ∈ F₂, (∀ᵐ ω ∂P, f.valid ω) → Integrable f.rate P → 0 ≤ expectedSchemeRate P f)
    (hAttRD₁ : ∀ R, (rdFeasibleSchemes P loss target F₁ R).Nonempty →
      ∃ f ∈ rdFeasibleSchemes P loss target F₁ R,
        (expectedSchemeDistortion P loss target f : EReal) =
          achievableDistortion P loss target F₁ R)
    (hAttDR₁ : ∀ D, (drFeasibleSchemes P loss target F₁ D).Nonempty →
      ∃ f ∈ drFeasibleSchemes P loss target F₁ D,
        (expectedSchemeRate P f : EReal) = achievableRate P loss target F₁ D) :
    (∀ R : ℝ, 0 ≤ R →
      achievableDistortion P loss target F₁ R ≤ achievableDistortion P loss target F₂ R) ↔
      ∀ D : ℝ, achievableRate P loss target F₁ D ≤ achievableRate P loss target F₂ D := by
  constructor
  · intro hRD D; rw [achievableRate_def]; refine le_sInf ?_
    rintro _ ⟨f₂, hf₂_dr, rfl⟩
    rcases mem_drFeasibleSchemes_iff.mp hf₂_dr with ⟨hf₂, hVal₂, hIntL₂, hIntR₂, hDist₂⟩
    let R := expectedSchemeRate P f₂
    have hf₂_rd : f₂ ∈ rdFeasibleSchemes P loss target F₂ R :=
      mem_rdFeasibleSchemes_iff.mpr ⟨hf₂, hVal₂, hIntL₂, hIntR₂, le_rfl⟩
    have hD_le : achievableDistortion P loss target F₁ R ≤ (D : EReal) := by
      refine (hRD R (hRate₂ f₂ hf₂ hVal₂ hIntR₂)).trans ?_
      rw [achievableDistortion_def]
      exact (sInf_le (Set.mem_image_of_mem _ hf₂_rd)).trans (EReal.coe_le_coe_iff.mpr hDist₂)
    have hNe₁ : (rdFeasibleSchemes P loss target F₁ R).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro hemp
      rw [achievableDistortion_def, hemp] at hD_le; simp at hD_le
    obtain ⟨f₁, hf₁_rd, hEq₁⟩ := hAttRD₁ R hNe₁
    rcases mem_rdFeasibleSchemes_iff.mp hf₁_rd with ⟨hf₁, hVal₁, hIntL₁, hIntR₁, hRate₁⟩
    have hDist₁ : expectedSchemeDistortion P loss target f₁ ≤ D :=
      EReal.coe_le_coe_iff.mp (hEq₁.le.trans hD_le)
    have hf₁_dr : f₁ ∈ drFeasibleSchemes P loss target F₁ D :=
      mem_drFeasibleSchemes_iff.mpr ⟨hf₁, hVal₁, hIntL₁, hIntR₁, hDist₁⟩
    exact (sInf_le (Set.mem_image_of_mem _ hf₁_dr)).trans (EReal.coe_le_coe_iff.mpr hRate₁)
  · intro hDR R _; rw [achievableDistortion_def]; refine le_sInf ?_
    rintro _ ⟨f₂, hf₂_rd, rfl⟩
    rcases mem_rdFeasibleSchemes_iff.mp hf₂_rd with ⟨hf₂, hVal₂, hIntL₂, hIntR₂, hRate₂_le⟩
    let D := expectedSchemeDistortion P loss target f₂
    have hf₂_dr : f₂ ∈ drFeasibleSchemes P loss target F₂ D :=
      mem_drFeasibleSchemes_iff.mpr ⟨hf₂, hVal₂, hIntL₂, hIntR₂, le_rfl⟩
    have hR_le : achievableRate P loss target F₁ D ≤ (R : EReal) := by
      refine (hDR D).trans ?_
      rw [achievableRate_def]
      exact (sInf_le (Set.mem_image_of_mem _ hf₂_dr)).trans (EReal.coe_le_coe_iff.mpr hRate₂_le)
    have hNe₁ : (drFeasibleSchemes P loss target F₁ D).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro hemp
      rw [achievableRate_def, hemp] at hR_le; simp at hR_le
    obtain ⟨f₁, hf₁_dr, hEq₁⟩ := hAttDR₁ D hNe₁
    rcases mem_drFeasibleSchemes_iff.mp hf₁_dr with ⟨hf₁, hVal₁, hIntL₁, hIntR₁, hDist₁⟩
    have hRate₁ : expectedSchemeRate P f₁ ≤ R :=
      EReal.coe_le_coe_iff.mp (hEq₁.le.trans hR_le)
    have hf₁_rd : f₁ ∈ rdFeasibleSchemes P loss target F₁ R :=
      mem_rdFeasibleSchemes_iff.mpr ⟨hf₁, hVal₁, hIntL₁, hIntR₁, hRate₁⟩
    exact (sInf_le (Set.mem_image_of_mem _ hf₁_rd)).trans (EReal.coe_le_coe_iff.mpr hDist₁)

/-- Rate-distortion and distortion-rate dominance of `mHC` coding schemes over the single-stream
residual baseline (`D^\star_{mHC}(R) ≤ D^\star_{baseline}(R)` for all `R ≥ 0` and
`R^\star_{mHC}(D) ≤ R^\star_{baseline}(D)` for all `D`). -/
theorem thm_rd_dominance_mhc (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace Ω] [Fintype D] [Fintype M] [Fintype K] (P : Measure Ω)
    (loss : YHat → Y → ℝ) (target : Ω → Y) (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (ebPriors : Set (K → PMF α))
    (chan : Ω → (K → α) → WOut) (decoders : Set (WOut → YHat))
    (Φ : Fin L → Set ((D → ℝ) → (M → ℝ))) (norm : (D → ℝ) → (D → ℝ)) :
    let baseCls := baselineSchemeClass src pNorm quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K)
    let mhcCls := mhcSchemeClass S src pNorm quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K)
    (∀ R : ℝ, 0 ≤ R →
      achievableDistortion P loss target mhcCls R ≤ achievableDistortion P loss target baseCls R) ∧
    (∀ dist : ℝ,
      achievableRate P loss target mhcCls dist ≤ achievableRate P loss target baseCls dist) := by
  have hInc := lem_baseline_scheme_inclusion S src pNorm quant ebPriors chan decoders Φ norm
  exact ⟨fun R _ ↦ achievableDistortion_le_of_subset P loss target hInc R,
    fun dist ↦ achievableRate_le_of_subset P loss target hInc dist⟩

/-- Real-valued rate-distortion dominance of `mHC` over the residual baseline for nonnegative task
losses whenever at least one baseline scheme meets rate budget `R`. -/
theorem thm_rd_dominance_mhc_real (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace Ω] [Fintype D] [Fintype M] [Fintype K] (P : Measure Ω)
    (loss : YHat → Y → ℝ) (target : Ω → Y) (src : Ω → D → ℝ) (pNorm : (K → ℝ) → (K → ℝ))
    (quant : Ω → (K → ℝ) → (K → α)) (ebPriors : Set (K → PMF α))
    (chan : Ω → (K → α) → WOut) (decoders : Set (WOut → YHat))
    (Φ : Fin L → Set ((D → ℝ) → (M → ℝ))) (norm : (D → ℝ) → (D → ℝ))
    (hLoss : ∀ yHat y, 0 ≤ loss yHat y) {R : ℝ}
    (hFeas : (rdFeasibleSchemes P loss target
      (baselineSchemeClass src pNorm quant ebPriors chan decoders
        (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K)) R).Nonempty) :
    let baseCls := baselineSchemeClass src pNorm quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K)
    let mhcCls := mhcSchemeClass S src pNorm quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K)
    0 ≤ achievableDistortionReal P loss target mhcCls R ∧
      achievableDistortionReal P loss target mhcCls R ≤
        achievableDistortionReal P loss target baseCls R := by
  dsimp only
  have hInc := lem_baseline_scheme_inclusion S src pNorm quant ebPriors chan decoders Φ norm
  have hNonneg : ∀ d ∈ expectedSchemeDistortion P loss target ''
      rdFeasibleSchemes P loss target
        (mhcSchemeClass S src pNorm quant ebPriors chan decoders
          (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K)) R, 0 ≤ d := by
    rintro _ ⟨f, _, rfl⟩; exact integral_nonneg fun ω ↦ hLoss (f.predict ω) (target ω)
  have hNeMHC : (rdFeasibleSchemes P loss target
      (mhcSchemeClass S src pNorm quant ebPriors chan decoders
        (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily D K)) R).Nonempty := by
    refine hFeas.mono fun f hf ↦ ?_
    rcases mem_rdFeasibleSchemes_iff.mp hf with ⟨hfF, hrest⟩
    exact mem_rdFeasibleSchemes_iff.mpr ⟨hInc hfF, hrest⟩
  refine ⟨?_, achievableDistortionReal_le_of_subset P loss target hInc hFeas ⟨0, hNonneg⟩⟩
  rw [achievableDistortionReal_def]; exact le_csInf (hNeMHC.image _) hNonneg

/-! ### Joint Intended-Domain Non-Vacuity on `S = Fin 4` -/

/-- Symmetric dyadic probability mass function on `{-1, 0, 1} ⊂ ℤ` assigning mass `1 / 4` to `±1`
and `1 / 2` to `0`, modeling a discrete factorized entropy-bottleneck prior. -/
noncomputable def dyadicThreePointPMF : PMF ℤ :=
  PMF.ofFinset
    (fun z : ℤ ↦ if z = -1 ∨ z = 1 then ENNReal.ofReal (1 / 4)
      else if z = 0 then ENNReal.ofReal (1 / 2) else 0)
    ({-1, 0, 1} : Finset ℤ)
    (by
      have hsum : (∑ z ∈ ({-1, 0, 1} : Finset ℤ),
          (if z = -1 ∨ z = 1 then ENNReal.ofReal (1 / 4)
            else if z = 0 then ENNReal.ofReal (1 / 2) else 0)) =
          ENNReal.ofReal (1 / 4) + (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4)) := by simp
      rw [hsum, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
    (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases hz with ⟨hz1, hz0, hzp1⟩; simp [hz1, hz0, hzp1])

private lemma dyadicThreePointPMF_toReal_pm_one {z : ℤ} (hz : z = -1 ∨ z = 1) :
    (dyadicThreePointPMF z).toReal = 1 / 4 := by
  change (if z = -1 ∨ z = 1 then ENNReal.ofReal (1 / 4)
    else if z = 0 then ENNReal.ofReal (1 / 2) else 0).toReal = 1 / 4
  rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim, ENNReal.toReal_ofReal (by norm_num)]

private lemma dyadicThreePointPMF_ne_zero_pm_one {z : ℤ} (hz : z = -1 ∨ z = 1) :
    dyadicThreePointPMF z ≠ 0 := by
  intro h0
  have htr := dyadicThreePointPMF_toReal_pm_one hz
  rw [h0, ENNReal.toReal_zero] at htr
  norm_num at htr

private lemma dyadicThreePointPMF_neg_logb_ge_one {z : ℤ} (hz : dyadicThreePointPMF z ≠ 0) :
    1 ≤ -Real.logb 2 (dyadicThreePointPMF z).toReal := by
  have hbds : 0 < (dyadicThreePointPMF z).toReal ∧ (dyadicThreePointPMF z).toReal ≤ 1 / 2 := by
    have hdef : dyadicThreePointPMF z =
        (if z = -1 ∨ z = 1 then ENNReal.ofReal (1 / 4)
          else if z = 0 then ENNReal.ofReal (1 / 2) else 0) := rfl
    by_cases hpm : z = -1 ∨ z = 1
    · rw [dyadicThreePointPMF_toReal_pm_one hpm]; constructor <;> norm_num
    · by_cases hz0 : z = 0
      · rw [hdef, ite_eq_right_iff.mpr fun h ↦ (hpm h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hz0).elim, ENNReal.toReal_ofReal (by norm_num)]
        constructor <;> norm_num
      · rw [hdef, ite_eq_right_iff.mpr fun h ↦ (hpm h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hz0 h).elim] at hz
        exact (hz rfl).elim
  have hlog : Real.logb 2 (dyadicThreePointPMF z).toReal ≤ -1 := by
    have hle := Real.logb_le_logb_of_le (b := 2) one_lt_two hbds.1 hbds.2
    have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    exact hle.trans_eq hhalf
  linarith

/-- Joint non-vacuity of `S = Fin 4` `mHC` and baseline transceiver classes on `Bool` under the
uniform coin-flip measure with `2`-layer ReLU feature maps on `Fin 2 → ℝ`, zero-mean centering,
`scalarQuantize`, `dyadicThreePointPMF`, `awgnChannel` noise, and squared-error distortion:
every support-admissible scheme requires rate `≥ 2` bits (`rdFeasibleSchemes = ∅` for `R' < 2`),
while at rate budget `R ≥ 4` both classes are feasible with distortion `≤ 1 / 200` and positive
distortion-rate floor `2 ≤ achievableRateReal`. -/
theorem mhc_rd_dominance_fin4_nonvacuous {R : ℝ} (hR : 4 ≤ R) :
    let P : Measure Bool := (PMF.ofFintype (fun _ : Bool ↦ (2 : ENNReal)⁻¹)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))).toMeasure
    let src : Bool → Fin 2 → ℝ :=
      fun ω j ↦ if ω then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 1)
    let Φ : Fin 2 → Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) := fun _ ↦ {fun v j ↦ max 0 (v j)}
    let norm : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v j ↦ v j - (v 0 + v 1) / 2
    let quant : Bool → (Fin 2 → ℝ) → (Fin 2 → ℤ) := fun _ zBar i ↦ scalarQuantize (zBar i)
    let ebPriors : Set (Fin 2 → PMF ℤ) := {fun _ ↦ dyadicThreePointPMF}
    let chan : Bool → (Fin 2 → ℤ) → (Fin 2 → ℝ) := fun ω zHat ↦
      awgnChannel (fun i ↦ (zHat i : ℝ)) (fun _ ↦ if ω then (1 / 10 : ℝ) else -(1 / 10 : ℝ))
    let decoders : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) := {fun y j ↦ (y j + 1) / 2}
    let loss : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun yHat y ↦ ∑ j : Fin 2, (yHat j - y j) ^ 2
    let baseCls := baselineSchemeClass src id quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily (Fin 2) (Fin 2))
    let mhcCls := mhcSchemeClass (Fin 4) src id quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily (Fin 2) (Fin 2))
    (∀ R' : ℝ, R' < 2 → rdFeasibleSchemes P loss src mhcCls R' = ∅) ∧
      (rdFeasibleSchemes P loss src baseCls R).Nonempty ∧
      BddBelow (expectedSchemeDistortion P loss src '' rdFeasibleSchemes P loss src mhcCls R) ∧
      0 ≤ achievableDistortionReal P loss src mhcCls R ∧
      achievableDistortionReal P loss src mhcCls R ≤
        achievableDistortionReal P loss src baseCls R ∧
      achievableDistortionReal P loss src baseCls R ≤ 1 / 200 ∧
      2 ≤ achievableRateReal P loss src mhcCls (1 / 200) ∧
      achievableRateReal P loss src mhcCls (1 / 200) ≤
        achievableRateReal P loss src baseCls (1 / 200) ∧
      achievableRateReal P loss src baseCls (1 / 200) ≤ 4 := by
  let pBool : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2 : ENNReal)⁻¹)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  intro P src Φ norm quant ebPriors chan decoders loss baseCls mhcCls
  have hP_eq : P = pBool.toMeasure := rfl
  have hProb : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  have hInc := lem_baseline_scheme_inclusion (Fin 4) src id quant ebPriors chan decoders Φ norm
  have hRateGe2 : ∀ f ∈ mhcCls, (∀ᵐ ω ∂P, f.valid ω) → 2 ≤ expectedSchemeRate P f := by
    intro f hf hValAE
    have hValAll : ∀ ω : Bool, f.valid ω := fun ω ↦ by
      by_contra hnot
      have h0 : P {ω' : Bool | ¬ f.valid ω'} = 0 := ae_iff.mp hValAE
      have hle : P {ω} ≤ P {ω' : Bool | ¬ f.valid ω'} :=
        measure_mono (Set.singleton_subset_iff.mpr hnot)
      have hsing : P {ω} = (2 : ENNReal)⁻¹ := by
        rw [hP_eq, pBool.toMeasure_apply_singleton ω (measurableSet_singleton ω)]
        rfl
      rw [hsing, h0, le_zero_iff] at hle
      exact ENNReal.inv_ne_zero.mpr (by norm_num) hle
    change f ∈ mhcSchemeClass (Fin 4) src id quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily (Fin 2) (Fin 2)) at hf
    rw [mhcSchemeClass_def, mem_codingSchemeFamily_iff] at hf
    rcases hf with ⟨enc, _, q, hq, dec, _, rfl⟩
    rw [Set.mem_singleton_iff.mp hq] at hValAll ⊢
    have hpt : ∀ ω : Bool,
        2 ≤ (mkCodingScheme src id quant chan enc (fun _ ↦ dyadicThreePointPMF) dec).rate ω := by
      intro ω
      have hv := (mkCodingScheme_valid src id quant chan enc (fun _ ↦ dyadicThreePointPMF)
        dec ω).mp (hValAll ω)
      rw [mkCodingScheme_rate, ebCodeLength_apply, Fin.sum_univ_two]
      linarith [dyadicThreePointPMF_neg_logb_ge_one (hv 0),
        dyadicThreePointPMF_neg_logb_ge_one (hv 1)]
    rw [expectedSchemeRate_apply]
    calc (2 : ℝ) = ∫ _ : Bool, (2 : ℝ) ∂P := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ ω : Bool,
          (mkCodingScheme src id quant chan enc (fun _ ↦ dyadicThreePointPMF) dec).rate ω ∂P :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hEmptyLt2 : ∀ R' : ℝ, R' < 2 → rdFeasibleSchemes P loss src mhcCls R' = ∅ := by
    intro R' hR'; ext f; simp only [Set.mem_empty_iff_false, iff_false]
    intro hf
    rcases mem_rdFeasibleSchemes_iff.mp hf with ⟨hfM, hVal, _, _, hle⟩
    linarith [hRateGe2 f hfM hVal]
  let relu : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v j ↦ max 0 (v j)
  let fsub : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ relu v + 0
  let genc : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun y ↦ ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ y + 0
  let enc₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x ↦ genc (norm (residualStack (fun _ : Fin 2 ↦ fsub) x))
  let f₀ : CodingScheme Bool (Fin 2 → ℝ) :=
    mkCodingScheme src id quant chan enc₀ (fun _ ↦ dyadicThreePointPMF) (fun y j ↦ (y j + 1) / 2)
  have hf₀_mem : f₀ ∈ baseCls := by
    change f₀ ∈ baselineSchemeClass src id quant ebPriors chan decoders
      (fun l ↦ projSubblockFamily (Φ l)) norm (affineChannelEncFamily (Fin 2) (Fin 2))
    rw [baselineSchemeClass_def, mem_codingSchemeFamily_iff]
    exact ⟨enc₀, mem_baselineEncoderClass_iff.mpr
      ⟨fun _ ↦ fsub, fun _ ↦ mem_projSubblockFamily_iff.mpr ⟨relu, Set.mem_singleton _, 1, 0, rfl⟩,
        genc, mem_affineChannelEncFamily_iff.mpr ⟨(1 / 2 : ℝ) • 1, 0, rfl⟩, rfl⟩,
      fun _ ↦ dyadicThreePointPMF, Set.mem_singleton _,
      fun y j ↦ (y j + 1) / 2, Set.mem_singleton _, rfl⟩
  have henc₀ : ∀ ω : Bool, enc₀ (src ω) =
      fun i : Fin 2 ↦ if ω then (if i = 0 then 1 else -1) else (if i = 0 then -1 else 1) := by
    intro ω; ext i; fin_cases ω <;> fin_cases i <;>
      simp [enc₀, genc, norm, fsub, relu, src, Matrix.smul_mulVec, Matrix.one_mulVec,
        residualStack_succ, residualStack_zero, residualStep_apply] <;> norm_num
  have hquant : ∀ ω : Bool, quant ω (id (enc₀ (src ω))) =
      fun i : Fin 2 ↦ if ω then (if i = 0 then (1 : ℤ) else -1)
        else (if i = 0 then (-1 : ℤ) else 1) := by
    intro ω; ext i; rw [id_eq, henc₀ ω]
    have h1 : round (1 : ℝ) = (1 : ℤ) := by exact_mod_cast round_intCast (1 : ℤ)
    have hm1 : round (-1 : ℝ) = (-1 : ℤ) := by exact_mod_cast round_intCast (-1 : ℤ)
    fin_cases ω <;> fin_cases i <;> simp [quant, scalarQuantize_apply, h1, hm1]
  have hf₀_valid : ∀ᵐ ω ∂P, f₀.valid ω := Filter.Eventually.of_forall fun ω ↦ by
    rw [mkCodingScheme_valid, hquant ω]
    intro i; fin_cases ω <;> fin_cases i <;>
      exact dyadicThreePointPMF_ne_zero_pm_one (by simp)
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
    norm_num
  have hrate_pt : f₀.rate = fun _ : Bool ↦ (4 : ℝ) := by
    ext ω; rw [mkCodingScheme_rate, hquant ω, ebCodeLength_apply, Fin.sum_univ_two]
    fin_cases ω <;> simp [dyadicThreePointPMF_toReal_pm_one, hlog4] <;> norm_num
  have hloss_pt : (fun ω : Bool ↦ loss (f₀.predict ω) (src ω)) = fun _ ↦ (1 / 200 : ℝ) := by
    ext ω; rw [mkCodingScheme_predict, hquant ω]
    fin_cases ω <;> simp [loss, chan, awgnChannel_apply, src, Fin.sum_univ_two] <;> norm_num
  have hrate_exp : expectedSchemeRate P f₀ = 4 := by
    rw [expectedSchemeRate_apply, hrate_pt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hloss_exp : expectedSchemeDistortion P loss src f₀ = 1 / 200 := by
    rw [expectedSchemeDistortion_apply, hloss_pt, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hf₀_feas : f₀ ∈ rdFeasibleSchemes P loss src baseCls R :=
    mem_rdFeasibleSchemes_iff.mpr
      ⟨hf₀_mem, hf₀_valid, Integrable.of_finite, Integrable.of_finite, hrate_exp.le.trans hR⟩
  have hf₀_dr_base : f₀ ∈ drFeasibleSchemes P loss src baseCls (1 / 200) :=
    mem_drFeasibleSchemes_iff.mpr
      ⟨hf₀_mem, hf₀_valid, Integrable.of_finite, Integrable.of_finite, hloss_exp.le⟩
  have hFeas : (rdFeasibleSchemes P loss src baseCls R).Nonempty := ⟨f₀, hf₀_feas⟩
  have hLossNonneg : ∀ yHat y : Fin 2 → ℝ, 0 ≤ loss yHat y :=
    fun yHat y ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (yHat j - y j)
  have hBddMHC : BddBelow (expectedSchemeDistortion P loss src ''
      rdFeasibleSchemes P loss src mhcCls R) :=
    ⟨0, by rintro _ ⟨f, _, rfl⟩; exact integral_nonneg fun ω ↦ hLossNonneg (f.predict ω) (src ω)⟩
  have hBddBase : BddBelow (expectedSchemeDistortion P loss src ''
      rdFeasibleSchemes P loss src baseCls R) :=
    ⟨0, by rintro _ ⟨f, _, rfl⟩; exact integral_nonneg fun ω ↦ hLossNonneg (f.predict ω) (src ω)⟩
  have hGe2MHC : ∀ r ∈ expectedSchemeRate P '' drFeasibleSchemes P loss src mhcCls (1 / 200),
      2 ≤ r := by
    rintro _ ⟨f, hf, rfl⟩
    rcases mem_drFeasibleSchemes_iff.mp hf with ⟨hfM, hVal, _, _, _⟩
    exact hRateGe2 f hfM hVal
  have hBddRateBase : BddBelow (expectedSchemeRate P ''
      drFeasibleSchemes P loss src baseCls (1 / 200)) :=
    ⟨2, by
      rintro _ ⟨f, hf, rfl⟩
      rcases mem_drFeasibleSchemes_iff.mp hf with ⟨hfB, hVal, _, _, _⟩
      exact hRateGe2 f (hInc hfB) hVal⟩
  obtain ⟨h0le, hmhc_le⟩ := thm_rd_dominance_mhc_real (Fin 4) P loss src src id quant ebPriors
    chan decoders Φ norm hLossNonneg hFeas
  refine ⟨hEmptyLt2, hFeas, hBddMHC, h0le, hmhc_le, ?_, ?_,
    achievableRateReal_le_of_subset P loss src hInc ⟨f₀, hf₀_dr_base⟩ ⟨2, hGe2MHC⟩, ?_⟩
  · rw [achievableDistortionReal_def]
    exact (csInf_le hBddBase ⟨f₀, hf₀_feas, rfl⟩).trans hloss_exp.le
  · rw [achievableRateReal_def]
    refine le_csInf ⟨expectedSchemeRate P f₀, f₀, ?_, rfl⟩ hGe2MHC
    exact mem_drFeasibleSchemes_iff.mpr
      ⟨hInc hf₀_mem, hf₀_valid, Integrable.of_finite, Integrable.of_finite, hloss_exp.le⟩
  · rw [achievableRateReal_def]
    exact (csInf_le hBddRateBase ⟨f₀, hf₀_dr_base, rfl⟩).trans hrate_exp.le

end RateDistortionDominance

end Papers.arxiv_2608_13253
