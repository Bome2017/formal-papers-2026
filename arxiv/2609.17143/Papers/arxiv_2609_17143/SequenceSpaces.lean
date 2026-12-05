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

public import Mathlib.Analysis.MeanInequalitiesPow
public import Papers.arxiv_2609_17143.Defs

import PaperLib.Data.EReal.ENNReal
import Mathlib.Data.Nat.ModEq
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Banach Sequence Spaces, Associate Norms, and Fundamental Sequences

Formalizes Section 3 of Hanuš Kameník, *On certain fine properties of sequence spaces*
(`arXiv:2609.17143`), together with the set-inclusion embedding theorem, generalized Hölder
inequality, associate space Banach property, quasi-concavity of the fundamental sequence, and
characterization of `ℓ^∞` coincidence under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17143.seqELpNorm_isBanachSeqNorm`,
  `Papers.arxiv_2609_17143.seqELpNorm_isQuasiBanachSeqNorm`,
  `Papers.arxiv_2609_17143.seqELpNorm_isRearrangementInvariant`:
  the discrete Lebesgue spaces `ℓ^p` are r.i. Banach sequence spaces for `1 ≤ p ≤ ∞` and
  r.i. quasi-Banach sequence spaces for `0 < p ≤ ∞`.
* `Papers.arxiv_2609_17143.tsum_indicator_enormSeq_le_of_ri`,
  `Papers.arxiv_2609_17143.sum_le_of_measure_lt_top_of_ri`:
  derivation of axiom `(P5)` from monotonicity, positive homogeneity, characteristic finiteness,
  and rearrangement invariance.
* `Papers.arxiv_2609_17143.seqEmbedsInto_of_forall_lt_top`:
  set-inclusion embedding theorem (`X ⊆ Y ⇒ X ↪ Y`) for quasi-Banach sequence spaces.
* `Papers.arxiv_2609_17143.tsum_enorm_mul_le_norm_mul_associateNorm`,
  `Papers.arxiv_2609_17143.IsQuasiBanachSeqNorm.associateNorm_isBanachSeqNorm`:
  generalized Hölder inequality `∑ |a_n b_n| ≤ ‖a‖_X ‖b‖_{X'}` and Banach sequence space
  axioms for the associate space `X'`.
* `Papers.arxiv_2609_17143.fundamentalSeq_eq_of_measure_eq`,
  `Papers.arxiv_2609_17143.fundamentalSeq_quasiConcave`:
  subset-independence and quasi-concavity of `φ_X` for r.i. Banach sequence spaces.
* `Papers.arxiv_2609_17143.ri_qbss_embeds_into_top`,
  `Papers.arxiv_2609_17143.ri_qbss_coincides_top_iff`:
  continuous embedding `X ↪ ℓ^∞` and characterization `X = ℓ^∞ ↔ φ_X ≈ 1`.

## Source correspondence

* Section 3 (`body.tex:139-207`): `charSeq` and `seqELpNorm` properties, derivation of `(P5)`.
* Section 3 (`body.tex:209-222`): `seqEmbedsInto_of_forall_lt_top`,
  `tsum_enorm_mul_le_norm_mul_associateNorm`,
  `IsQuasiBanachSeqNorm.associateNorm_isBanachSeqNorm`.
* Section 3 (`body.tex:226-286`): `fundamentalSeq` properties, `fundamentalSeq_quasiConcave`,
  `ri_qbss_embeds_into_top`, `ri_qbss_coincides_top_iff`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Characteristic sequences and discrete Lebesgue norms -/

/-- Coordinatewise modulus vanishes at `n` if and only if `a n = 0`. -/
theorem enormSeq_eq_zero_iff (a : MeasurableSeq) (n : ℕ) : enormSeq a n = 0 ↔ a n = 0 := by
  rw [enormSeq_apply, EReal.abs_eq_zero_iff]

/-- Coordinatewise modulus sequence vanishes identically if and only if `a = 0`. -/
@[simp]
theorem enormSeq_eq_zero_iff_seq (a : MeasurableSeq) : enormSeq a = 0 ↔ a = 0 := by
  simp [funext_iff]

/-- Characteristic sequence `χ_E` vanishes if and only if `E = ∅`. -/
@[simp]
theorem charSeq_eq_zero_iff (E : Set ℕ) : charSeq E = 0 ↔ E = ∅ := by
  constructor
  · intro h
    ext n
    simp only [mem_empty_iff_false, iff_false]
    intro hn
    have h0 := congr_fun h n
    simp [charSeq_apply, hn] at h0
  · rintro rfl
    exact charSeq_empty

/-- Characteristic sequence of a nonempty set is nonzero. -/
theorem charSeq_ne_zero_of_nonempty {E : Set ℕ} (hE : E.Nonempty) : charSeq E ≠ 0 := by
  rw [ne_eq, charSeq_eq_zero_iff]
  exact hE.ne_empty

/-- Characteristic sequence of a singleton is nonzero. -/
theorem charSeq_singleton_ne_zero (k : ℕ) : charSeq {k} ≠ 0 :=
  charSeq_ne_zero_of_nonempty (singleton_nonempty k)

/-- Inclusion `E ⊆ F` implies `χ_E ≤ χ_F`. -/
theorem charSeq_mono {E F : Set ℕ} (hEF : E ⊆ F) : charSeq E ≤ charSeq F := by
  intro n
  by_cases hnE : n ∈ E
  · simp [charSeq_apply, hnE, hEF hnE]
  · by_cases hnF : n ∈ F <;> simp [charSeq_apply, hnE, hnF]

/-- Distribution function of `χ_E` equals `m(E)` on `[0, 1)` and `0` on `[1, ∞)`. -/
theorem distFn_charSeq (E : Set ℕ) (lam : ℝ≥0) :
    distFn (charSeq E) lam = if lam < 1 then (Measure.count : Measure ℕ) E else 0 := by
  rw [distFn_apply]
  simp_rw [enormSeq_charSeq]
  split_ifs with hlam
  · have hlt : (lam : ℝ≥0∞) < 1 := ENNReal.coe_lt_coe.2 hlam
    congr 1
    ext n
    by_cases hn : n ∈ E <;> simp [hn, hlt]
  · have hge : (1 : ℝ≥0∞) ≤ (lam : ℝ≥0∞) := ENNReal.coe_le_coe.2 (not_lt.1 hlam)
    have hsub : {n : ℕ | (lam : ℝ≥0∞) < E.indicator (1 : ℕ → ℝ≥0∞) n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      by_cases hn : n ∈ E
      · simpa [hn] using hge
      · simp [hn]
    rw [hsub, measure_empty]

/-- Equal-measure subsets have identically distributed characteristic sequences. -/
theorem distFn_charSeq_eq_of_measure_eq {E F : Set ℕ}
    (h : (Measure.count : Measure ℕ) E = (Measure.count : Measure ℕ) F) :
    distFn (charSeq E) = distFn (charSeq F) := by
  ext lam
  rw [distFn_charSeq, distFn_charSeq, h]

/-- Decreasing rearrangement of `χ_{Finset.range m}` equals `1` on `[0, m)` and `0` above `m`. -/
theorem rearrSeq_charSeq_range (m k : ℕ) :
    rearrSeq (charSeq (Finset.range m : Set ℕ)) k = if k < m then 1 else 0 := by
  have hanti : Antitone (charSeq (Finset.range m : Set ℕ)) := by
    intro i j hij
    by_cases hj : j < m
    · have hi : i < m := hij.trans_lt hj
      simp [charSeq_apply, hi, hj]
    · by_cases hi : i < m <;> simp [charSeq_apply, hi, hj]
  have h0 : ∀ n, 0 ≤ charSeq (Finset.range m : Set ℕ) n :=
    charSeq_nonneg (Finset.range m : Set ℕ)
  have hre := rearrSeq_of_antitone h0 hanti k
  by_cases hk : k < m
  · have h1 : (rearrSeq (charSeq (Finset.range m : Set ℕ)) k : EReal) = 1 := by
      simpa [charSeq_apply, hk] using hre
    simp only [hk, ↓reduceIte]
    exact_mod_cast h1
  · have h0' : (rearrSeq (charSeq (Finset.range m : Set ℕ)) k : EReal) = 0 := by
      simpa [charSeq_apply, hk] using hre
    simp only [hk, ↓reduceIte]
    exact_mod_cast h0'

/-- Decreasing rearrangement of `χ_E` for a set `E` of cardinality `m`. -/
theorem rearrSeq_charSeq_eq_of_measure_eq {E : Set ℕ} {m : ℕ}
    (hE : (Measure.count : Measure ℕ) E = (m : ℝ≥0∞)) (k : ℕ) :
    rearrSeq (charSeq E) k = if k < m then 1 else 0 := by
  have hm : (Measure.count : Measure ℕ) (Finset.range m : Set ℕ) = (m : ℝ≥0∞) := by
    rw [Measure.count_apply_finset, Finset.card_range]
  have hdist := distFn_charSeq_eq_of_measure_eq (hE.trans hm.symm)
  rw [rearrSeq_eq_of_distFn_eq hdist, rearrSeq_charSeq_range]

/-- The discrete `ℓ^p` norm of the zero sequence is `0`. -/
theorem seqELpNorm_zero (p : ℝ≥0∞) : seqELpNorm p 0 = 0 := by
  rw [seqELpNorm_apply, enormSeq_zero]
  exact eLpNorm_zero

/-- Definiteness `‖a‖_p = 0 ↔ a = 0` for `p ≠ 0`. -/
theorem seqELpNorm_eq_zero_iff {p : ℝ≥0∞} (hp : p ≠ 0) (a : MeasurableSeq) :
    seqELpNorm p a = 0 ↔ a = 0 := by
  rw [seqELpNorm_apply, eLpNorm_eq_zero_iff hp]
  simp only [Filter.EventuallyEq, Pi.zero_apply, Measure.ae_count_iff]
  constructor
  · intro h
    ext n
    exact (enormSeq_eq_zero_iff a n).1 (h n)
  · rintro rfl n
    simp

/-- Lattice invariance `‖|a|‖_p = ‖a‖_p` for `seqELpNorm p`. -/
theorem seqELpNorm_absSeq (p : ℝ≥0∞) (a : MeasurableSeq) :
    seqELpNorm p (absSeq a) = seqELpNorm p a := by
  rw [seqELpNorm_apply, enormSeq_absSeq, seqELpNorm_apply]

/-- Scalar homogeneity `‖c a‖_p = |c| ‖a‖_p` for `seqELpNorm p`. -/
theorem seqELpNorm_seqSMul (p : ℝ≥0∞) (c : ℝ) (a : MeasurableSeq) :
    seqELpNorm p (seqSMul c a) = ENNReal.ofReal |c| * seqELpNorm p a := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [seqELpNorm_apply]
    rw [eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable,
      eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable, mul_zero]
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [seqELpNorm_top, seqELpNorm_top, ENNReal.mul_iSup]
    congr 1
    ext n
    exact enormSeq_seqSMul c a n
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [seqELpNorm_of_lt_top hp0 hptop, seqELpNorm_of_lt_top hp0 hptop]
    simp_rw [enormSeq_seqSMul, ENNReal.mul_rpow_of_nonneg _ _ hpos.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpos.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hpos.ne', ENNReal.rpow_one]

/-- Minkowski triangle inequality for `seqELpNorm p` when `1 ≤ p`. -/
theorem seqELpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (a b : MeasurableSeq) :
    seqELpNorm p (a + b) ≤ seqELpNorm p a + seqELpNorm p b := by
  rw [seqELpNorm_apply, seqELpNorm_apply, seqELpNorm_apply]
  have hmono : eLpNorm (enormSeq (a + b)) p Measure.count ≤
      eLpNorm (enormSeq a + enormSeq b) p Measure.count :=
    eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun n ↦ by
      simpa only [eNorm_eq_self, Pi.add_apply] using enormSeq_add_le a b n
  exact hmono.trans (eLpNorm_add_le hp)

/-- Quasi-triangle inequality for `seqELpNorm p` across all `p : ℝ≥0∞`. -/
theorem seqELpNorm_add_le' (p : ℝ≥0∞) (a b : MeasurableSeq) :
    seqELpNorm p (a + b) ≤ ENNReal.LpAddConst p * (seqELpNorm p a + seqELpNorm p b) := by
  rw [seqELpNorm_apply, seqELpNorm_apply, seqELpNorm_apply]
  have hmono : eLpNorm (enormSeq (a + b)) p Measure.count ≤
      eLpNorm (enormSeq a + enormSeq b) p Measure.count :=
    eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun n ↦ by
      simpa only [eNorm_eq_self, Pi.add_apply] using enormSeq_add_le a b n
  exact hmono.trans (eLpNorm_add_le' p)

/-- Monotonicity of `seqELpNorm p` under coordinatewise modulus domination. -/
theorem seqELpNorm_mono_enorm (p : ℝ≥0∞) {a b : MeasurableSeq} (hab : enormSeq a ≤ enormSeq b) :
    seqELpNorm p a ≤ seqELpNorm p b := by
  rw [seqELpNorm_apply, seqELpNorm_apply]
  exact eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun n ↦ by
    simpa only [eNorm_eq_self] using hab n

/-- Monotonicity of `seqELpNorm p` on non-negative sequences. -/
theorem seqELpNorm_mono_nonneg (p : ℝ≥0∞) {a b : MeasurableSeq} (ha : ∀ n, 0 ≤ a n)
    (hab : a ≤ b) : seqELpNorm p a ≤ seqELpNorm p b := by
  refine seqELpNorm_mono_enorm p fun n ↦ ?_
  rw [enormSeq_eq_toENNReal (ha n), enormSeq_eq_toENNReal ((ha n).trans (hab n))]
  exact EReal.toENNReal_le_toENNReal (hab n)

/-- Order-continuity `(P3)` for `seqELpNorm p` under monotone pointwise convergence. -/
theorem seqELpNorm_iSup_of_monotone (p : ℝ≥0∞) {aSeq : ℕ → MeasurableSeq} {a : MeasurableSeq}
    (h0 : ∀ n, 0 ≤ aSeq 0 n) (hmono : Monotone aSeq)
    (hlim : ∀ k, Tendsto (fun m ↦ aSeq m k) atTop (𝓝 (a k))) :
    (⨆ m : ℕ, seqELpNorm p (aSeq m)) = seqELpNorm p a := by
  have hnn : ∀ m k, 0 ≤ aSeq m k := fun m k ↦ (h0 k).trans (hmono (Nat.zero_le m) k)
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ ge_of_tendsto' (hlim k) (fun m ↦ hnn m k)
  have hsup : ∀ k, (⨆ m : ℕ, enormSeq (aSeq m) k) = enormSeq a k := fun k ↦ by
    have hsup_ereal : (⨆ m : ℕ, aSeq m k) = a k :=
      tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij ↦ hmono hij k) (hlim k)
    rw [enormSeq_eq_toENNReal (ha0 k), ← hsup_ereal, EReal.toENNReal_iSup]
    simp_rw [fun m ↦ enormSeq_eq_toENNReal (hnn m k)]
  have hmono_enorm : ∀ᵐ k ∂(Measure.count : Measure ℕ),
      Monotone (fun m ↦ enormSeq (aSeq m) k) :=
    Filter.Eventually.of_forall fun k i j hij ↦ by
      dsimp only
      rw [enormSeq_eq_toENNReal (hnn i k), enormSeq_eq_toENNReal (hnn j k)]
      exact EReal.toENNReal_le_toENNReal (hmono hij k)
  have hfun : enormSeq a = fun k ↦ ⨆ m : ℕ, enormSeq (aSeq m) k := by
    ext k
    exact (hsup k).symm
  simp_rw [seqELpNorm_apply]
  rw [hfun,
    eLpNorm_iSup_eq_iSup_eLpNorm (fun _ ↦ Measurable.of_discrete.aemeasurable) hmono_enorm]

/-- Equimeasurable sequences have equal discrete `ℓ^p` norms. -/
theorem seqELpNorm_eq_of_distFn_eq (p : ℝ≥0∞) {a b : MeasurableSeq} (h : distFn a = distFn b) :
    seqELpNorm p a = seqELpNorm p b := by
  rw [seqELpNorm_apply, seqELpNorm_apply]
  exact (equimeasurable_of_distFn_eq h).eLpNorm_eq
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable p

/-- Decreasing rearrangement preserves the discrete `ℓ^p` norm. -/
theorem seqELpNorm_rearrMeasSeq (p : ℝ≥0∞) (a : MeasurableSeq) :
    seqELpNorm p (rearrMeasSeq a) = seqELpNorm p a :=
  seqELpNorm_eq_of_distFn_eq p (distFn_rearrMeasSeq a)

/-- Discrete `ℓ^p` norms are rearrangement-invariant. -/
theorem seqELpNorm_isRearrangementInvariant (p : ℝ≥0∞) :
    IsRearrangementInvariant (seqELpNorm p) := by
  rw [isRearrangementInvariant_iff]
  exact fun _ _ h ↦ seqELpNorm_eq_of_distFn_eq p h

/-- The `ℓ^∞` norm of a characteristic sequence of a nonempty set equals `1`. -/
theorem seqELpNorm_top_charSeq_of_nonempty {E : Set ℕ} (hE : E.Nonempty) :
    seqELpNorm ∞ (charSeq E) = 1 := by
  rw [seqELpNorm_top]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    rw [enormSeq_charSeq]
    by_cases hn : n ∈ E <;> simp [hn]
  · obtain ⟨n, hn⟩ := hE
    refine le_iSup_of_le n ?_
    rw [enormSeq_charSeq]
    simp [hn]

/-- The `ℓ^∞` norm of `χ_∅` equals `0`. -/
theorem seqELpNorm_top_charSeq_empty : seqELpNorm ∞ (charSeq ∅) = 0 := by
  rw [charSeq_empty, seqELpNorm_zero]

/-- Explicit value `‖χ_E‖_p = m(E)^{1/p}` for `0 < p < ∞`. -/
theorem seqELpNorm_charSeq {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (E : Set ℕ) :
    seqELpNorm p (charSeq E) = (Measure.count : Measure ℕ) E ^ (1 / p.toReal) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [seqELpNorm_of_lt_top hp0 hptop]
  have hsum : (∑' n : ℕ, enormSeq (charSeq E) n ^ p.toReal) = (Measure.count : Measure ℕ) E := by
    have hfun : (fun n : ℕ ↦ enormSeq (charSeq E) n ^ p.toReal) =
        E.indicator (1 : ℕ → ℝ≥0∞) := by
      ext n
      rw [enormSeq_charSeq]
      by_cases hn : n ∈ E
      · simp [hn]
      · simp [hn, ENNReal.zero_rpow_of_pos hpos]
    rw [hfun, ← lintegral_count, lintegral_indicator_one MeasurableSet.of_discrete]
  rw [hsum]

/-- Finiteness `(P4)` of `‖χ_E‖_p` whenever `m(E) < ∞`. -/
theorem seqELpNorm_charSeq_lt_top (p : ℝ≥0∞) {E : Set ℕ}
    (hE : (Measure.count : Measure ℕ) E < ∞) : seqELpNorm p (charSeq E) < ∞ := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [seqELpNorm_apply, eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable]
    exact ENNReal.zero_lt_top
  rcases eq_or_ne p ∞ with rfl | hptop
  · by_cases hEne : E.Nonempty
    · rw [seqELpNorm_top_charSeq_of_nonempty hEne]; norm_num
    · rw [not_nonempty_iff_eq_empty] at hEne
      subst hEne
      rw [seqELpNorm_top_charSeq_empty]
      exact ENNReal.zero_lt_top
  · rw [seqELpNorm_charSeq hp0 hptop]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hE.ne

/-! ### Axiom `(P5)` from monotonicity, homogeneity, `(P4)`, and rearrangement invariance -/

/-- Exact local `ℓ¹` bound derived from `(P2)`, positive homogeneity, `0 < ‖χ_{{0}}‖_X < ∞`, and
rearrangement invariance, replicating `∑_{n ∈ E} |a_n| ≤ m(E) ‖a‖_X / ‖χ_{{0}}‖_X`. -/
theorem tsum_indicator_enormSeq_le_of_ri {normX : MeasurableSeq → ℝ≥0∞}
    (hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normX (seqSMul c a) = ENNReal.ofReal c * normX a)
    (hmono : ∀ ⦃a b : MeasurableSeq⦄, (∀ n, 0 ≤ a n) → a ≤ b → normX a ≤ normX b)
    (hri : IsRearrangementInvariant normX)
    (hpos : 0 < normX (charSeq {0})) (hlt : normX (charSeq {0}) < ∞)
    (E : Set ℕ) (a : MeasurableSeq) :
    (∑' n : ℕ, E.indicator (enormSeq a) n) ≤
      ((Measure.count : Measure ℕ) E / normX (charSeq {0})) * normX a := by
  have hc0 : normX (charSeq {0}) ≠ 0 := hpos.ne'
  have hctop : normX (charSeq {0}) ≠ ∞ := hlt.ne
  have hrearr : normX (rearrMeasSeq a) = normX a :=
    (isRearrangementInvariant_iff.1 hri) (distFn_rearrMeasSeq a)
  rcases eq_or_ne (rearrSeq a 0) ∞ with htop | hfin
  · have hnorm_top : normX a = ∞ := by
      rw [← hrearr]
      refine top_unique (le_of_forall_lt fun r hr ↦ ?_)
      lift r to ℝ≥0 using hr.ne
      let M : ℝ≥0 := (r + 1) * (normX (charSeq {0})).toNNReal⁻¹
      have hM0 : ∀ k, 0 ≤ seqSMul (M : ℝ) (charSeq {0}) k := fun k ↦ by
        rw [seqSMul_apply]
        exact mul_nonneg (EReal.coe_nonneg.2 M.coe_nonneg) (charSeq_nonneg {0} k)
      have hMle : seqSMul (M : ℝ) (charSeq {0}) ≤ rearrMeasSeq a := fun k ↦ by
        by_cases hk : k = 0
        · subst hk
          rw [seqSMul_apply, charSeq_of_mem (mem_singleton 0), mul_one, rearrMeasSeq_apply, htop]
          exact le_top
        · rw [seqSMul_apply, charSeq_of_notMem hk, mul_zero]
          exact rearrMeasSeq_nonneg a k
      have h1 : ENNReal.ofReal (M : ℝ) * normX (charSeq {0}) ≤ normX (rearrMeasSeq a) := by
        rw [← hsmul (M : ℝ) M.coe_nonneg]
        exact hmono hM0 hMle
      have hM_eq : ENNReal.ofReal (M : ℝ) * normX (charSeq {0}) = (r : ℝ≥0∞) + 1 := by
        have hcoe : (normX (charSeq {0})).toNNReal ≠ 0 :=
          (ENNReal.toNNReal_pos hc0 hctop).ne'
        rw [ENNReal.ofReal_coe_nnreal]
        simp only [M, ENNReal.coe_mul, ENNReal.coe_inv hcoe, ENNReal.coe_toNNReal hctop]
        rw [mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, mul_one]
        simp
      rw [hM_eq] at h1
      exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (lt_add_one r)) h1
    rcases eq_or_ne ((Measure.count : Measure ℕ) E) 0 with hE0 | hEpos
    · have hE_empty : E = ∅ := by rwa [Measure.count_eq_zero_iff] at hE0
      subst hE_empty
      simp
    · have hdiv_ne : (Measure.count : Measure ℕ) E / normX (charSeq {0}) ≠ 0 := by
        rw [ENNReal.div_eq_inv_mul]
        exact mul_ne_zero (ENNReal.inv_ne_zero.2 hctop) hEpos
      rw [hnorm_top, ENNReal.mul_top hdiv_ne]
      exact le_top
  · lift rearrSeq a 0 to ℝ≥0 using hfin with r hr
    have hsum_le : (∑' n : ℕ, E.indicator (enormSeq a) n) ≤
        (Measure.count : Measure ℕ) E * (r : ℝ≥0∞) := by
      have hpt : ∀ n : ℕ, E.indicator (enormSeq a) n ≤ E.indicator (fun _ ↦ (r : ℝ≥0∞)) n :=
        fun n ↦ Set.indicator_le_indicator' fun _ ↦ by
          calc enormSeq a n ≤ ⨆ k : ℕ, enormSeq a k := le_iSup (enormSeq a) n
            _ = rearrSeq a 0 := (rearrSeq_zero_eq_iSup a).symm
            _ = (r : ℝ≥0∞) := hr.symm
      calc (∑' n : ℕ, E.indicator (enormSeq a) n)
          ≤ ∑' n : ℕ, E.indicator (fun _ ↦ (r : ℝ≥0∞)) n := tsum_le_tsum hpt
        _ = ∫⁻ n : ℕ, E.indicator (fun _ ↦ (r : ℝ≥0∞)) n ∂Measure.count := (lintegral_count _).symm
        _ = (Measure.count : Measure ℕ) E * (r : ℝ≥0∞) := by
              rw [lintegral_indicator MeasurableSet.of_discrete, setLIntegral_const, mul_comm]
    have hr0 : ∀ k, 0 ≤ seqSMul (r : ℝ) (charSeq {0}) k := fun k ↦ by
      rw [seqSMul_apply]
      exact mul_nonneg (EReal.coe_nonneg.2 r.coe_nonneg) (charSeq_nonneg {0} k)
    have hseq : seqSMul (r : ℝ) (charSeq {0}) ≤ rearrMeasSeq a := fun k ↦ by
      by_cases hk : k = 0
      · subst hk
        rw [seqSMul_apply, charSeq_of_mem (mem_singleton 0), mul_one, rearrMeasSeq_apply, ← hr]
        rfl
      · rw [seqSMul_apply, charSeq_of_notMem hk, mul_zero]
        exact rearrMeasSeq_nonneg a k
    have hr_mul : (r : ℝ≥0∞) * normX (charSeq {0}) ≤ normX a := by
      rw [← hrearr, ← ENNReal.ofReal_coe_nnreal, ← hsmul (r : ℝ) r.coe_nonneg]
      exact hmono hr0 hseq
    have hr_div : (r : ℝ≥0∞) ≤ normX a / normX (charSeq {0}) :=
      ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop) |>.2 hr_mul
    calc (∑' n : ℕ, E.indicator (enormSeq a) n)
        ≤ (Measure.count : Measure ℕ) E * (normX a / normX (charSeq {0})) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left hr_div zero_le)
      _ = ((Measure.count : Measure ℕ) E / normX (charSeq {0})) * normX a := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, mul_comm (normX a)]

/-- Derivation of `(P5)` with finite constant `C : ℝ≥0` on finite-measure sets `E ⊆ ℕ`. -/
theorem sum_le_of_measure_lt_top_of_ri {normX : MeasurableSeq → ℝ≥0∞}
    (hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normX (seqSMul c a) = ENNReal.ofReal c * normX a)
    (hmono : ∀ ⦃a b : MeasurableSeq⦄, (∀ n, 0 ≤ a n) → a ≤ b → normX a ≤ normX b)
    (hri : IsRearrangementInvariant normX)
    (hpos : 0 < normX (charSeq {0})) (hlt : normX (charSeq {0}) < ∞)
    (E : Set ℕ) (hE : (Measure.count : Measure ℕ) E < ∞) :
    ∃ C : ℝ≥0, ∀ a : MeasurableSeq, normX a < ∞ →
      (∑' n : ℕ, E.indicator (enormSeq a) n) ≤ (C : ℝ≥0∞) * normX a := by
  have hdiv_lt : (Measure.count : Measure ℕ) E / normX (charSeq {0}) < ∞ :=
    ENNReal.div_lt_top hE.ne hpos.ne'
  refine ⟨((Measure.count : Measure ℕ) E / normX (charSeq {0})).toNNReal, fun a _ ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hdiv_lt.ne]
  exact tsum_indicator_enormSeq_le_of_ri hsmul hmono hri hpos hlt E a

/-- Local `ℓ¹` bound `(P5)` for the discrete `ℓ^p` norm on finite-measure subsets `E ⊆ ℕ`. -/
theorem seqELpNorm_sum_le_of_measure_lt_top {p : ℝ≥0∞} (hp : p ≠ 0) (E : Set ℕ)
    (hE : (Measure.count : Measure ℕ) E < ∞) :
    ∃ C : ℝ≥0, ∀ a : MeasurableSeq, seqELpNorm p a < ∞ →
      (∑' n : ℕ, E.indicator (enormSeq a) n) ≤ (C : ℝ≥0∞) * seqELpNorm p a := by
  refine sum_le_of_measure_lt_top_of_ri (fun c hc a ↦ ?_)
    (fun _ _ ha hab ↦ seqELpNorm_mono_nonneg p ha hab)
    (seqELpNorm_isRearrangementInvariant p) ?_ (seqELpNorm_charSeq_lt_top p (by simp)) E hE
  · rw [seqELpNorm_seqSMul, abs_of_nonneg hc]
  · exact pos_iff_ne_zero.2 fun h0 ↦
      charSeq_singleton_ne_zero 0 ((seqELpNorm_eq_zero_iff hp _).1 h0)

/-- For `1 ≤ p ≤ ∞`, `seqELpNorm p` is a Banach sequence norm (`ℓ^p` is a r.i. BSS). -/
theorem seqELpNorm_isBanachSeqNorm {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsBanachSeqNorm (seqELpNorm p) where
  eq_zero_iff := seqELpNorm_eq_zero_iff (lt_of_lt_of_le zero_lt_one hp).ne'
  map_seqSMul := seqELpNorm_seqSMul p
  map_add_le := seqELpNorm_add_le hp
  map_absSeq := fun a ↦ (seqELpNorm_absSeq p a).symm
  mono_nonneg := fun _ _ ha hab ↦ seqELpNorm_mono_nonneg p ha hab
  iSup_of_monotone := fun _ _ h0 hmono hlim ↦ seqELpNorm_iSup_of_monotone p h0 hmono hlim
  charSeq_lt_top _ hE := seqELpNorm_charSeq_lt_top p hE
  sum_le_of_measure_lt_top := seqELpNorm_sum_le_of_measure_lt_top
    (lt_of_lt_of_le zero_lt_one hp).ne'

/-- For `0 < p ≤ ∞`, `seqELpNorm p` is a Banach sequence quasi-norm (`ℓ^p` is a r.i. qBSS). -/
theorem seqELpNorm_isQuasiBanachSeqNorm {p : ℝ≥0∞} (hp : 0 < p) :
    IsQuasiBanachSeqNorm (seqELpNorm p) where
  eq_zero_iff := seqELpNorm_eq_zero_iff hp.ne'
  map_seqSMul := seqELpNorm_seqSMul p
  exists_add_le :=
    ⟨(ENNReal.LpAddConst p).toReal,
      ENNReal.toReal_pos (ENNReal.LpAddConst_ne_zero p) (ENNReal.LpAddConst_lt_top p).ne,
      fun a b ↦ by
        rw [ENNReal.ofReal_toReal (ENNReal.LpAddConst_lt_top p).ne]
        exact seqELpNorm_add_le' p a b⟩
  map_absSeq := fun a ↦ (seqELpNorm_absSeq p a).symm
  mono_nonneg := fun _ _ ha hab ↦ seqELpNorm_mono_nonneg p ha hab
  iSup_of_monotone := fun _ _ h0 hmono hlim ↦ seqELpNorm_iSup_of_monotone p h0 hmono hlim
  charSeq_lt_top _ hE := seqELpNorm_charSeq_lt_top p hE
  sum_le_of_measure_lt_top := seqELpNorm_sum_le_of_measure_lt_top hp.ne'

/-! ### Basic properties of `(q)BSS` and set-inclusion embeddings -/

/-- A Banach sequence quasi-norm assigns `0` to the zero sequence. -/
theorem IsQuasiBanachSeqNorm.norm_zero {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) : normX 0 = 0 :=
  (hX.eq_zero_iff 0).2 rfl

/-- A Banach sequence norm assigns `0` to the zero sequence. -/
theorem IsBanachSeqNorm.norm_zero {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsBanachSeqNorm normX) : normX 0 = 0 :=
  (hX.eq_zero_iff 0).2 rfl

/-- Characteristic sequences of nonempty subsets have strictly positive quasi-norm. -/
theorem IsQuasiBanachSeqNorm.charSeq_pos_of_nonempty {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) {E : Set ℕ} (hE : E.Nonempty) : 0 < normX (charSeq E) :=
  pos_iff_ne_zero.2 fun h0 ↦ charSeq_ne_zero_of_nonempty hE ((hX.eq_zero_iff _).1 h0)

/-- Finite quasi-norm implies every coordinate modulus `|a_k|` is finite. -/
theorem IsQuasiBanachSeqNorm.enormSeq_lt_top_of_norm_lt_top {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) {a : MeasurableSeq} (ha : normX a < ∞) (k : ℕ) :
    enormSeq a k < ∞ := by
  have hk : (Measure.count : Measure ℕ) {k} < ∞ := by simp
  obtain ⟨C, hC⟩ := hX.sum_le_of_measure_lt_top {k} hk
  have hle : enormSeq a k ≤ ∑' n : ℕ, ({k} : Set ℕ).indicator (enormSeq a) n := by
    rw [tsum_eq_single k (fun n hn ↦ Set.indicator_of_notMem hn _)]
    simp
  exact lt_of_le_of_lt (hle.trans (hC a ha)) (ENNReal.mul_lt_top ENNReal.coe_lt_top ha)

/-- Finite sum triangle inequality for any Banach sequence norm. -/
theorem IsBanachSeqNorm.map_finsetSum_le {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsBanachSeqNorm normX) {ι : Type*} (s : Finset ι) (f : ι → MeasurableSeq) :
    normX (∑ i ∈ s, f i) ≤ ∑ i ∈ s, normX (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hX.norm_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hX.map_add_le _ _).trans (add_le_add_right ih _)

/-- Iterated quasi-triangle inequality on finite prefix sums with constant `K`. -/
theorem IsQuasiBanachSeqNorm.map_sum_range_le {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) {K : ℝ≥0}
    (hadd : ∀ a b : MeasurableSeq, normX (a + b) ≤ (K : ℝ≥0∞) * (normX a + normX b))
    (N : ℕ) (f : ℕ → MeasurableSeq) :
    normX (∑ m ∈ Finset.range N, f m) ≤
      ∑ m ∈ Finset.range N, (K : ℝ≥0∞) ^ (m + 1) * normX (f m) := by
  induction N generalizing f with
  | zero => simp [hX.norm_zero]
  | succ N ih =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      calc normX ((∑ m ∈ Finset.range N, f (m + 1)) + f 0)
          = normX (f 0 + ∑ m ∈ Finset.range N, f (m + 1)) := by rw [add_comm]
        _ ≤ (K : ℝ≥0∞) * (normX (f 0) + normX (∑ m ∈ Finset.range N, f (m + 1))) := hadd _ _
        _ ≤ (K : ℝ≥0∞) * (normX (f 0) + ∑ m ∈ Finset.range N,
              (K : ℝ≥0∞) ^ (m + 1) * normX (f (m + 1))) :=
            mul_le_mul_of_nonneg_left (add_le_add_right (ih (fun m ↦ f (m + 1))) _) zero_le
        _ = (K : ℝ≥0∞) * normX (f 0) +
              ∑ m ∈ Finset.range N, (K : ℝ≥0∞) * ((K : ℝ≥0∞) ^ (m + 1) * normX (f (m + 1))) := by
            rw [mul_add, Finset.mul_sum]
        _ = (∑ m ∈ Finset.range N, (K : ℝ≥0∞) ^ (m + 1 + 1) * normX (f (m + 1))) +
              (K : ℝ≥0∞) ^ (0 + 1) * normX (f 0) := by
            rw [add_comm ((K : ℝ≥0∞) * normX (f 0))]
            congr 1
            · refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [← mul_assoc, ← pow_succ']
            · simp

/-- Set-inclusion embedding theorem for quasi-Banach sequence spaces: if `X ⊆ Y`
(`∀ a, normX a < ∞ → normY a < ∞`), then `X ↪ Y` (`normY ≲ normX`). -/
theorem seqEmbedsInto_of_forall_lt_top {normX normY : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) (hY : IsQuasiBanachSeqNorm normY)
    (hsub : ∀ a : MeasurableSeq, normX a < ∞ → normY a < ∞) :
    SeqEmbedsInto normX normY := by
  rw [seqEmbedsInto_iff, normLe_iff]
  by_contra! hnot
  obtain ⟨K_raw, hK_pos, hK_add⟩ := hX.exists_add_le
  let K₀ : ℝ≥0 := ⟨K_raw, hK_pos.le⟩
  let K : ℝ≥0 := max K₀ 1
  have hK_add' : ∀ a b : MeasurableSeq, normX (a + b) ≤ (K : ℝ≥0∞) * (normX a + normX b) := by
    intro a b
    refine (hK_add a b).trans (mul_le_mul_of_nonneg_right ?_ zero_le)
    have hK_eq : ENNReal.ofReal K_raw = (K₀ : ℝ≥0∞) := by
      rw [show K_raw = (K₀ : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    rw [hK_eq]
    exact ENNReal.coe_le_coe.2 (le_max_left _ _)
  let C : ℕ → ℝ≥0 := fun m ↦ ((m + 1 : ℕ) : ℝ≥0) * (2 * K) ^ (m + 1)
  have hCpos : ∀ m : ℕ, 0 < C m := fun m ↦ by
    have h2K : 0 < 2 * K := by positivity
    exact mul_pos (Nat.cast_pos.2 (Nat.succ_pos m)) (pow_pos h2K (m + 1))
  choose aSeq haSeq using fun m : ℕ ↦ hnot (C m) (hCpos m)
  have haX_ne_top : ∀ m : ℕ, normX (aSeq m) ≠ ∞ := fun m htop ↦ by
    have hlt := haSeq m
    rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (hCpos m).ne')] at hlt
    exact (not_lt_of_ge le_top) hlt
  have haX_ne_zero : ∀ m : ℕ, normX (aSeq m) ≠ 0 := fun m hzero ↦ by
    have hlt := haSeq m
    have ha0 : aSeq m = 0 := (hX.eq_zero_iff _).1 hzero
    rw [ha0, hY.norm_zero] at hlt
    exact (not_lt_of_ge zero_le) hlt
  let b : ℕ → MeasurableSeq := fun m ↦
    seqSMul ((((2 * K) ^ (m + 1) * (normX (aSeq m)).toNNReal : ℝ≥0))⁻¹ : ℝ)
      (absSeq (aSeq m))
  have hb_nonneg : ∀ m n : ℕ, 0 ≤ b m n := fun m n ↦ by
    dsimp only [b]
    rw [seqSMul_apply]
    exact mul_nonneg (EReal.coe_nonneg.2 (inv_nonneg.2 (NNReal.coe_nonneg _)))
      (absSeq_nonneg _ n)
  have hb_normX : ∀ m : ℕ, normX (b m) = (((2 * K) ^ (m + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    intro m
    have hxpos : 0 < (normX (aSeq m)).toNNReal :=
      ENNReal.toNNReal_pos (haX_ne_zero m) (haX_ne_top m)
    have hden_pos : 0 < (2 * K) ^ (m + 1) * (normX (aSeq m)).toNNReal :=
      mul_pos (pow_pos (by positivity) _) hxpos
    dsimp only [b]
    rw [hX.map_seqSMul, ← hX.map_absSeq, ← NNReal.coe_inv, abs_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hden_pos.ne', ENNReal.coe_mul,
      ENNReal.coe_toNNReal (haX_ne_top m), ENNReal.mul_inv (Or.inl (by positivity))
        (Or.inl ENNReal.coe_ne_top),
      mul_assoc, ENNReal.inv_mul_cancel (haX_ne_zero m) (haX_ne_top m), mul_one]
  have hb_normY : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ≥0∞) < normY (b m) := by
    intro m
    have hxpos : 0 < (normX (aSeq m)).toNNReal :=
      ENNReal.toNNReal_pos (haX_ne_zero m) (haX_ne_top m)
    have hden_pos : 0 < (2 * K) ^ (m + 1) * (normX (aSeq m)).toNNReal :=
      mul_pos (pow_pos (by positivity) _) hxpos
    have hden_ne_zero : ((2 * K) ^ (m + 1) * (normX (aSeq m)).toNNReal : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 hden_pos.ne'
    dsimp only [b]
    rw [hY.map_seqSMul, ← hY.map_absSeq, ← NNReal.coe_inv, abs_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hden_pos.ne']
    have hinv_ne0 :
        (((2 * K) ^ (m + 1) * (normX (aSeq m)).toNNReal : ℝ≥0) : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top
    have hinv_ne_top :
        (((2 * K) ^ (m + 1) * (normX (aSeq m)).toNNReal : ℝ≥0) : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 hden_ne_zero
    have hlt := ENNReal.mul_lt_mul_right hinv_ne0 hinv_ne_top (haSeq m)
    have hleft : (((2 * K) ^ (m + 1) * (normX (aSeq m)).toNNReal : ℝ≥0) : ℝ≥0∞)⁻¹ *
        ((C m : ℝ≥0∞) * normX (aSeq m)) = ((m + 1 : ℕ) : ℝ≥0∞) := by
      have hcoe : normX (aSeq m) = ((normX (aSeq m)).toNNReal : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal (haX_ne_top m)).symm
      simp only [C, ENNReal.coe_mul]
      nth_rw 2 [hcoe]
      have h0 : (((2 * K) ^ (m + 1) : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.2 (pow_pos (by positivity) _).ne'
      have hx0 : ((normX (aSeq m)).toNNReal : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hxpos.ne'
      rw [ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.coe_ne_top)]
      calc (((((2 * K) ^ (m + 1) : ℝ≥0) : ℝ≥0∞))⁻¹ *
              ((normX (aSeq m)).toNNReal : ℝ≥0∞)⁻¹) *
            ((((m + 1 : ℕ) : ℝ≥0∞) * (((2 * K) ^ (m + 1) : ℝ≥0) : ℝ≥0∞)) *
              ((normX (aSeq m)).toNNReal : ℝ≥0∞))
          = ((m + 1 : ℕ) : ℝ≥0∞) *
              (((((2 * K) ^ (m + 1) : ℝ≥0) : ℝ≥0∞))⁻¹ *
                (((2 * K) ^ (m + 1) : ℝ≥0) : ℝ≥0∞)) *
              (((normX (aSeq m)).toNNReal : ℝ≥0∞)⁻¹ *
                ((normX (aSeq m)).toNNReal : ℝ≥0∞)) := by
            ring
        _ = ((m + 1 : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top,
              ENNReal.inv_mul_cancel hx0 ENNReal.coe_ne_top, mul_one, mul_one]
    rwa [hleft] at hlt
  let S : ℕ → MeasurableSeq := fun N ↦ ∑ m ∈ Finset.range (N + 1), b m
  have hS0 : ∀ n : ℕ, 0 ≤ S 0 n := fun n ↦ by
    simp only [S, zero_add, Finset.sum_range_one]
    exact hb_nonneg 0 n
  have hS_mono : Monotone S := by
    intro i j hij n
    induction hij with
    | refl => exact le_rfl
    | @step j hij ih =>
        have hstep : S j n ≤ S (j + 1) n := by
          simp only [S, Finset.sum_range_succ, Pi.add_apply]
          exact le_add_of_nonneg_right (hb_nonneg (j + 1) n)
        exact ih.trans hstep
  let a : MeasurableSeq := fun n ↦ ⨆ N : ℕ, S N n
  have ha_lim : ∀ k : ℕ, Tendsto (fun N ↦ S N k) atTop (𝓝 (a k)) := fun k ↦
    tendsto_atTop_iSup fun i j hij ↦ hS_mono hij k
  have ha_normX_lt : normX a < ∞ := by
    rw [← hX.iSup_of_monotone hS0 hS_mono ha_lim]
    refine lt_of_le_of_lt (iSup_le fun N ↦ ?_) (by norm_num : (1 : ℝ≥0∞) < ∞)
    refine (hX.map_sum_range_le hK_add' (N + 1) b).trans ?_
    have hterm : ∀ m : ℕ, (K : ℝ≥0∞) ^ (m + 1) * normX (b m) ≤ (2⁻¹ : ℝ≥0∞) ^ (m + 1) := fun m ↦ by
      rw [hb_normX m, ENNReal.coe_pow, ENNReal.coe_mul, ENNReal.coe_ofNat, mul_pow,
        ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
          (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))]
      have hK0 : (K : ℝ≥0∞) ^ (m + 1) ≠ 0 := pow_ne_zero _ (ENNReal.coe_ne_zero.2 (by positivity))
      have hKtop : (K : ℝ≥0∞) ^ (m + 1) ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
      rw [mul_left_comm, ENNReal.mul_inv_cancel hK0 hKtop, mul_one, ENNReal.inv_pow]
    calc (∑ m ∈ Finset.range (N + 1), (K : ℝ≥0∞) ^ (m + 1) * normX (b m))
        ≤ ∑ m ∈ Finset.range (N + 1), (2⁻¹ : ℝ≥0∞) ^ (m + 1) :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ ≤ ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1) := sum_le_tsum _
      _ = 1 := by
          rw [ENNReal.tsum_geometric_add_one]
          have hsub1 : (1 - (2⁻¹ : ℝ≥0∞)) = 2⁻¹ :=
            ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 (by norm_num))
              ENNReal.inv_two_add_inv_two.symm
          rw [hsub1, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have ha_normY_lt : normY a < ∞ := hsub a ha_normX_lt
  have ha_normY_top : normY a = ∞ := by
    refine top_unique (le_of_forall_lt fun r hr ↦ ?_)
    lift r to ℝ≥0 using hr.ne
    obtain ⟨m, hm⟩ := exists_nat_gt (r : ℝ)
    have hb_le_a : b m ≤ a := fun n ↦ by
      have hmS : b m n ≤ S m n := by
        simp only [S, Finset.sum_apply]
        exact Finset.single_le_sum (fun j _ ↦ hb_nonneg j n)
          (Finset.mem_range.2 (Nat.lt_succ_self m))
      exact hmS.trans (le_iSup (fun N ↦ S N n) m)
    have hm_lt : (r : ℝ≥0∞) < ((m + 1 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (hm.trans (by push_cast; linarith))
    exact hm_lt.trans ((hb_normY m).trans_le (hY.mono_nonneg (hb_nonneg m) hb_le_a))
  exact ha_normY_lt.ne ha_normY_top

/-- Set-equality coincidence criterion for quasi-Banach sequence spaces: `X = Y` if and only
if `‖a‖_X < ∞ ↔ ‖a‖_Y < ∞` for all `a ∈ 𝓜`. -/
theorem seqCoincides_iff_forall_lt_top_iff {normX normY : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) (hY : IsQuasiBanachSeqNorm normY) :
    SeqCoincides normX normY ↔ ∀ a : MeasurableSeq, normX a < ∞ ↔ normY a < ∞ := by
  rw [seqCoincides_iff]
  constructor
  · rintro ⟨hXY, hYX⟩ a
    rw [seqEmbedsInto_iff, normLe_iff] at hXY hYX
    obtain ⟨C₁, _, h₁⟩ := hXY
    obtain ⟨C₂, _, h₂⟩ := hYX
    exact ⟨fun ha ↦ lt_of_le_of_lt (h₁ a) (ENNReal.mul_lt_top ENNReal.coe_lt_top ha),
      fun ha ↦ lt_of_le_of_lt (h₂ a) (ENNReal.mul_lt_top ENNReal.coe_lt_top ha)⟩
  · intro h
    exact ⟨seqEmbedsInto_of_forall_lt_top hX hY (fun a ↦ (h a).1),
      seqEmbedsInto_of_forall_lt_top hY hX (fun a ↦ (h a).2)⟩

/-! ### Associate spaces and generalized Hölder inequality -/

/-- The associate norm vanishes on the zero sequence. -/
theorem associateNorm_zero (normX : MeasurableSeq → ℝ≥0∞) : associateNorm normX 0 = 0 := by
  simp [associateNorm_apply]

/-- Scalar homogeneity `‖c a‖_{X'} = |c| ‖a‖_{X'}` of the associate norm. -/
theorem associateNorm_seqSMul (normX : MeasurableSeq → ℝ≥0∞) (c : ℝ) (a : MeasurableSeq) :
    associateNorm normX (seqSMul c a) = ENNReal.ofReal |c| * associateNorm normX a := by
  simp_rw [associateNorm_apply, enormSeq_seqSMul, mul_assoc, ENNReal.tsum_mul_left,
    ← ENNReal.mul_iSup]

/-- Subadditivity `‖a + b‖_{X'} ≤ ‖a‖_{X'} + ‖b‖_{X'}` of the associate norm. -/
theorem associateNorm_add_le (normX : MeasurableSeq → ℝ≥0∞) (a b : MeasurableSeq) :
    associateNorm normX (a + b) ≤ associateNorm normX a + associateNorm normX b := by
  rw [associateNorm_apply, associateNorm_apply, associateNorm_apply]
  refine iSup₂_le fun u hu ↦ ?_
  have hle : (∑' n : ℕ, enormSeq (a + b) n * enormSeq u n) ≤
      (∑' n : ℕ, enormSeq a n * enormSeq u n) + ∑' n : ℕ, enormSeq b n * enormSeq u n := by
    rw [← tsum_add]
    refine tsum_le_tsum fun n ↦ ?_
    calc enormSeq (a + b) n * enormSeq u n
        ≤ (enormSeq a n + enormSeq b n) * enormSeq u n :=
            mul_le_mul_of_nonneg_right (enormSeq_add_le a b n) zero_le
      _ = enormSeq a n * enormSeq u n + enormSeq b n * enormSeq u n := add_mul _ _ _
  exact hle.trans (add_le_add (le_iSup₂_of_le u hu le_rfl) (le_iSup₂_of_le u hu le_rfl))

/-- Lattice invariance `‖|a|‖_{X'} = ‖a‖_{X'}` of the associate norm. -/
theorem associateNorm_absSeq (normX : MeasurableSeq → ℝ≥0∞) (a : MeasurableSeq) :
    associateNorm normX (absSeq a) = associateNorm normX a := by
  rw [associateNorm_apply, associateNorm_apply]
  simp_rw [enormSeq_absSeq]

/-- Monotonicity of `associateNorm normX` on non-negative sequences. -/
theorem associateNorm_mono_nonneg (normX : MeasurableSeq → ℝ≥0∞) {a b : MeasurableSeq}
    (ha : ∀ n, 0 ≤ a n) (hab : a ≤ b) :
    associateNorm normX a ≤ associateNorm normX b := by
  rw [associateNorm_apply, associateNorm_apply]
  refine iSup₂_le fun u hu ↦ le_iSup₂_of_le u hu (tsum_le_tsum fun n ↦ ?_)
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [enormSeq_eq_toENNReal (ha n), enormSeq_eq_toENNReal ((ha n).trans (hab n))]
  exact EReal.toENNReal_le_toENNReal (hab n)

/-- Monotone convergence `(P3)` for `associateNorm normX`. -/
theorem associateNorm_iSup_of_monotone (normX : MeasurableSeq → ℝ≥0∞)
    {aSeq : ℕ → MeasurableSeq} {a : MeasurableSeq}
    (h0 : ∀ n, 0 ≤ aSeq 0 n) (hmono : Monotone aSeq)
    (hlim : ∀ k, Tendsto (fun m ↦ aSeq m k) atTop (𝓝 (a k))) :
    (⨆ m : ℕ, associateNorm normX (aSeq m)) = associateNorm normX a := by
  have hnn : ∀ m k, 0 ≤ aSeq m k := fun m k ↦ (h0 k).trans (hmono (Nat.zero_le m) k)
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ ge_of_tendsto' (hlim k) (fun m ↦ hnn m k)
  have hsup : ∀ k, (⨆ m : ℕ, enormSeq (aSeq m) k) = enormSeq a k := fun k ↦ by
    have hsup_ereal : (⨆ m : ℕ, aSeq m k) = a k :=
      tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij ↦ hmono hij k) (hlim k)
    rw [enormSeq_eq_toENNReal (ha0 k), ← hsup_ereal, EReal.toENNReal_iSup]
    simp_rw [fun m ↦ enormSeq_eq_toENNReal (hnn m k)]
  have hterm : ∀ u : MeasurableSeq,
      (∑' n : ℕ, enormSeq a n * enormSeq u n) =
        ⨆ m : ℕ, ∑' n : ℕ, enormSeq (aSeq m) n * enormSeq u n := fun u ↦ by
    simp_rw [← lintegral_count]
    have hfun : (fun n : ℕ ↦ enormSeq a n * enormSeq u n) =
        fun n : ℕ ↦ ⨆ m : ℕ, enormSeq (aSeq m) n * enormSeq u n := by
      ext n
      rw [← hsup n, ENNReal.iSup_mul]
    rw [hfun]
    refine lintegral_iSup (fun _ ↦ Measurable.of_discrete) fun i j hij n ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [enormSeq_eq_toENNReal (hnn i n), enormSeq_eq_toENNReal (hnn j n)]
    exact EReal.toENNReal_le_toENNReal (hmono hij n)
  apply le_antisymm
  · refine iSup_le fun m ↦ associateNorm_mono_nonneg normX (hnn m) fun k ↦ ?_
    have hsup_ereal : (⨆ i : ℕ, aSeq i k) = a k :=
      tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij ↦ hmono hij k) (hlim k)
    exact hsup_ereal ▸ le_iSup (fun i ↦ aSeq i k) m
  · rw [associateNorm_apply]
    refine iSup₂_le fun u hu ↦ ?_
    rw [hterm u]
    refine iSup_le fun m ↦ le_iSup_of_le m ?_
    rw [associateNorm_apply]
    exact le_iSup₂_of_le u hu le_rfl

/-- Strict positivity of `associateNorm normX a` whenever `a ≠ 0`. -/
theorem associateNorm_pos_of_ne_zero {normX : MeasurableSeq → ℝ≥0∞}
    (hzero : ∀ a : MeasurableSeq, normX a = 0 ↔ a = 0)
    (hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normX (seqSMul c a) = ENNReal.ofReal c * normX a)
    (hsing : ∀ k : ℕ, normX (charSeq {k}) < ∞) {a : MeasurableSeq} (ha : a ≠ 0) :
    0 < associateNorm normX a := by
  have hex : ∃ k : ℕ, a k ≠ 0 := by
    by_contra! hall
    exact ha (funext hall)
  obtain ⟨k, hk⟩ := hex
  have hpos_e : 0 < enormSeq a k := pos_iff_ne_zero.2 fun h0 ↦ hk ((enormSeq_eq_zero_iff a k).1 h0)
  have hck_pos : 0 < normX (charSeq {k}) :=
    pos_iff_ne_zero.2 fun h0 ↦ charSeq_singleton_ne_zero k ((hzero _).1 h0)
  have hck_lt : normX (charSeq {k}) < ∞ := hsing k
  lift normX (charSeq {k}) to ℝ≥0 using hck_lt.ne with c hc
  have hc_pos : 0 < c := ENNReal.coe_pos.1 (hc ▸ hck_pos)
  let b := seqSMul ((c : ℝ)⁻¹) (charSeq {k})
  have hb_norm : normX b ≤ 1 := by
    dsimp only [b]
    rw [hsmul (c : ℝ)⁻¹ (inv_nonneg.2 hc_pos.le), ← hc, ← NNReal.coe_inv,
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hc_pos.ne',
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hc_pos.ne') ENNReal.coe_ne_top]
  have hle : enormSeq a k * (c : ℝ≥0∞)⁻¹ ≤ associateNorm normX a := by
    rw [associateNorm_apply]
    refine le_iSup₂_of_le b hb_norm ?_
    have hterm : enormSeq a k * (c : ℝ≥0∞)⁻¹ ≤ enormSeq a k * enormSeq b k := by
      dsimp only [b]
      rw [enormSeq_seqSMul, enormSeq_charSeq, ← NNReal.coe_inv, abs_of_nonneg (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hc_pos.ne']
      simp
    exact hterm.trans (le_tsum (fun n ↦ enormSeq a n * enormSeq b n) k)
  exact lt_of_lt_of_le (ENNReal.mul_pos hpos_e.ne' (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)) hle

/-- Definiteness `‖a‖_{X'} = 0 ↔ a = 0` for the associate norm. -/
theorem associateNorm_eq_zero_iff {normX : MeasurableSeq → ℝ≥0∞}
    (hzero : ∀ a : MeasurableSeq, normX a = 0 ↔ a = 0)
    (hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normX (seqSMul c a) = ENNReal.ofReal c * normX a)
    (hsing : ∀ k : ℕ, normX (charSeq {k}) < ∞) (a : MeasurableSeq) :
    associateNorm normX a = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    exact (associateNorm_pos_of_ne_zero hzero hsmul hsing hne).ne' ha
  · rintro rfl
    exact associateNorm_zero normX

/-- Generalized Hölder inequality: `∑_{n=0}^∞ |a_n b_n| ≤ ‖a‖_X ‖b‖_{X'}` for all `a, b ∈ 𝓜`. -/
theorem tsum_enorm_mul_le_norm_mul_associateNorm {normX : MeasurableSeq → ℝ≥0∞}
    (hzero : ∀ a : MeasurableSeq, normX a = 0 ↔ a = 0)
    (hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normX (seqSMul c a) = ENNReal.ofReal c * normX a)
    (hsing : ∀ k : ℕ, normX (charSeq {k}) < ∞) (a b : MeasurableSeq) :
    (∑' n : ℕ, enormSeq a n * enormSeq b n) ≤ normX a * associateNorm normX b := by
  rcases eq_or_ne (normX a) 0 with ha0 | ha_pos
  · have ha_eq : a = 0 := (hzero a).1 ha0
    subst ha_eq
    simp [ha0]
  rcases eq_or_ne (normX a) ∞ with hatop | hafin
  · by_cases hb0 : b = 0
    · subst hb0
      simp
    · have hb_pos := associateNorm_pos_of_ne_zero hzero hsmul hsing hb0
      rw [hatop, ENNReal.top_mul hb_pos.ne']
      exact le_top
  · lift normX a to ℝ≥0 using hafin with r hr
    have hr_pos : 0 < r := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 ha_pos)
    let a' := seqSMul ((r : ℝ)⁻¹) a
    have ha'_norm : normX a' ≤ 1 := by
      dsimp only [a']
      rw [hsmul (r : ℝ)⁻¹ (inv_nonneg.2 hr_pos.le), ← hr, ← NNReal.coe_inv,
        ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hr_pos.ne',
        ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hr_pos.ne') ENNReal.coe_ne_top]
    have hassoc : (∑' n : ℕ, enormSeq b n * enormSeq a' n) ≤ associateNorm normX b := by
      rw [associateNorm_apply]
      exact le_iSup₂_of_le a' ha'_norm le_rfl
    have hsum_eq : (∑' n : ℕ, enormSeq a n * enormSeq b n) =
        (r : ℝ≥0∞) * ∑' n : ℕ, enormSeq b n * enormSeq a' n := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [a']
      rw [enormSeq_seqSMul, ← NNReal.coe_inv, abs_of_nonneg (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hr_pos.ne', mul_comm (enormSeq b n),
        ← mul_assoc (r : ℝ≥0∞), ← mul_assoc (r : ℝ≥0∞),
        ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hr_pos.ne') ENNReal.coe_ne_top, one_mul]
    rw [hsum_eq, hr]
    exact mul_le_mul_of_nonneg_left hassoc zero_le

/-- Symmetric generalized Hölder inequality: `∑_{n=0}^∞ |a_n b_n| ≤ ‖a‖_{X'} ‖b‖_X`. -/
theorem tsum_enorm_mul_le_associateNorm_mul_norm {normX : MeasurableSeq → ℝ≥0∞}
    (hzero : ∀ a : MeasurableSeq, normX a = 0 ↔ a = 0)
    (hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normX (seqSMul c a) = ENNReal.ofReal c * normX a)
    (hsing : ∀ k : ℕ, normX (charSeq {k}) < ∞) (a b : MeasurableSeq) :
    (∑' n : ℕ, enormSeq a n * enormSeq b n) ≤ associateNorm normX a * normX b := by
  simpa [mul_comm] using tsum_enorm_mul_le_norm_mul_associateNorm hzero hsmul hsing b a

/-- Generalized Hölder inequality expressed directly with `(a n * b n).abs`. -/
theorem tsum_abs_mul_le_norm_mul_associateNorm {normX : MeasurableSeq → ℝ≥0∞}
    (hzero : ∀ a : MeasurableSeq, normX a = 0 ↔ a = 0)
    (hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normX (seqSMul c a) = ENNReal.ofReal c * normX a)
    (hsing : ∀ k : ℕ, normX (charSeq {k}) < ∞) (a b : MeasurableSeq) :
    (∑' n : ℕ, (a n * b n).abs) ≤ normX a * associateNorm normX b := by
  simpa [enormSeq_apply, EReal.abs_mul] using
    tsum_enorm_mul_le_norm_mul_associateNorm hzero hsmul hsing a b

/-- The associate functional of any quasi-Banach sequence space is a Banach sequence norm. -/
theorem IsQuasiBanachSeqNorm.associateNorm_isBanachSeqNorm {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) : IsBanachSeqNorm (associateNorm normX) where
  eq_zero_iff := associateNorm_eq_zero_iff hX.eq_zero_iff
    (fun c hc a ↦ by rw [hX.map_seqSMul, abs_of_nonneg hc])
    (fun k ↦ hX.charSeq_lt_top {k} (by simp))
  map_seqSMul := associateNorm_seqSMul normX
  map_add_le := associateNorm_add_le normX
  map_absSeq := fun a ↦ (associateNorm_absSeq normX a).symm
  mono_nonneg := fun _ _ ha hab ↦ associateNorm_mono_nonneg normX ha hab
  iSup_of_monotone := fun _ _ h0 hmono hlim ↦ associateNorm_iSup_of_monotone normX h0 hmono hlim
  charSeq_lt_top E hE := by
    obtain ⟨C, hC⟩ := hX.sum_le_of_measure_lt_top E hE
    rw [associateNorm_apply]
    refine lt_of_le_of_lt (iSup₂_le fun b hb ↦ ?_) (ENNReal.coe_lt_top (r := C))
    have hsum : (∑' n : ℕ, enormSeq (charSeq E) n * enormSeq b n) =
        ∑' n : ℕ, E.indicator (enormSeq b) n := by
      refine tsum_congr fun n ↦ ?_
      rw [enormSeq_charSeq]
      by_cases hn : n ∈ E <;> simp [hn]
    rw [hsum]
    exact (hC b (hb.trans_lt (by norm_num))).trans
      (by simpa using mul_le_mul_of_nonneg_left hb zero_le)
  sum_le_of_measure_lt_top E hE := by
    by_cases hEmpty : E = ∅
    · subst hEmpty
      refine ⟨0, fun a _ ↦ by simp⟩
    · have hEne : E.Nonempty := Set.nonempty_iff_ne_empty.2 hEmpty
      have hpos : 0 < normX (charSeq E) := hX.charSeq_pos_of_nonempty hEne
      have hlt : normX (charSeq E) < ∞ := hX.charSeq_lt_top E hE
      lift normX (charSeq E) to ℝ≥0 using hlt.ne with c hc
      have hc_pos : 0 < c := ENNReal.coe_pos.1 (hc ▸ hpos)
      refine ⟨c, fun a _ ↦ ?_⟩
      let b := seqSMul ((c : ℝ)⁻¹) (charSeq E)
      have hb_norm : normX b ≤ 1 := by
        dsimp only [b]
        rw [hX.map_seqSMul, ← NNReal.coe_inv, abs_of_nonneg (NNReal.coe_nonneg _), ← hc,
          ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hc_pos.ne',
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hc_pos.ne') ENNReal.coe_ne_top]
      have hle : (∑' n : ℕ, enormSeq a n * enormSeq b n) ≤ associateNorm normX a := by
        rw [associateNorm_apply]
        exact le_iSup₂_of_le b hb_norm le_rfl
      have hsum_eq : (∑' n : ℕ, enormSeq a n * enormSeq b n) =
          (c : ℝ≥0∞)⁻¹ * ∑' n : ℕ, E.indicator (enormSeq a) n := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        dsimp only [b]
        rw [enormSeq_seqSMul, enormSeq_charSeq, ← NNReal.coe_inv,
          abs_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          ENNReal.coe_inv hc_pos.ne']
        by_cases hn : n ∈ E
        · simp [hn, mul_comm]
        · simp [hn]
      rw [hsum_eq] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (zero_le (a := (c : ℝ≥0∞)))
      rwa [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hc_pos.ne')
        ENNReal.coe_ne_top, one_mul] at hmul

/-- Contravariance of continuous embedding under taking associate spaces: `Y ↪ X ⇒ X' ↪ Y'`. -/
theorem SeqEmbedsInto.associate {normX normY : MeasurableSeq → ℝ≥0∞}
    (hX : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normX (seqSMul c a) = ENNReal.ofReal c * normX a)
    (hXY : SeqEmbedsInto normY normX) :
    SeqEmbedsInto (associateNorm normX) (associateNorm normY) := by
  rw [seqEmbedsInto_iff, normLe_iff] at hXY ⊢
  obtain ⟨C, hC, hle⟩ := hXY
  refine ⟨C, hC, fun a ↦ ?_⟩
  rw [associateNorm_apply, associateNorm_apply]
  refine iSup₂_le fun b hb ↦ ?_
  let b' := seqSMul ((C : ℝ)⁻¹) b
  have hb'_norm : normX b' ≤ 1 := by
    dsimp only [b']
    rw [hX (C : ℝ)⁻¹ (inv_nonneg.2 hC.le) b, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_inv hC.ne']
    calc ((C : ℝ≥0∞))⁻¹ * normX b
        ≤ (C : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * normY b) :=
          mul_le_mul_of_nonneg_left (hle b) zero_le
      _ = normY b := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hC.ne')
            ENNReal.coe_ne_top, one_mul]
      _ ≤ 1 := hb
  have hassoc : (∑' n : ℕ, enormSeq a n * enormSeq b' n) ≤
      ⨆ (u : MeasurableSeq) (_ : normX u ≤ 1), ∑' n : ℕ, enormSeq a n * enormSeq u n :=
    le_iSup₂_of_le b' hb'_norm le_rfl
  have hsum : (∑' n : ℕ, enormSeq a n * enormSeq b n) =
      (C : ℝ≥0∞) * ∑' n : ℕ, enormSeq a n * enormSeq b' n := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [b']
    calc enormSeq a n * enormSeq b n
        = ((C : ℝ≥0∞) * (C : ℝ≥0∞)⁻¹) * (enormSeq a n * enormSeq b n) := by
            rw [ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hC.ne') ENNReal.coe_ne_top, one_mul]
      _ = (C : ℝ≥0∞) * (enormSeq a n * ((C : ℝ≥0∞)⁻¹ * enormSeq b n)) := by ring
      _ = (C : ℝ≥0∞) * (enormSeq a n * enormSeq b' n) := by
            rw [enormSeq_seqSMul, ← NNReal.coe_inv, abs_of_nonneg (NNReal.coe_nonneg _),
              ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hC.ne']
  rw [hsum]
  exact mul_le_mul_of_nonneg_left hassoc zero_le

/-- Congruence of associate spaces under coincidence: `X = Y ⇒ X' = Y'`. -/
theorem SeqCoincides.associate {normX normY : MeasurableSeq → ℝ≥0∞}
    (hX : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normX (seqSMul c a) = ENNReal.ofReal c * normX a)
    (hY : ∀ (c : ℝ), 0 ≤ c → ∀ a : MeasurableSeq,
      normY (seqSMul c a) = ENNReal.ofReal c * normY a)
    (hXY : SeqCoincides normX normY) :
    SeqCoincides (associateNorm normX) (associateNorm normY) := by
  rw [seqCoincides_iff] at hXY ⊢
  exact ⟨hXY.2.associate hX, hXY.1.associate hY⟩

/-! ### Fundamental sequence properties and `ℓ^∞` characterization -/

/-- For any rearrangement-invariant norm and subset `E ⊆ ℕ` of cardinality `n`,
`‖χ_E‖_X = φ_X(n)`. -/
theorem fundamentalSeq_eq_of_measure_eq {normX : MeasurableSeq → ℝ≥0∞}
    (hri : IsRearrangementInvariant normX) {E : Set ℕ} {n : ℕ}
    (hE : (Measure.count : Measure ℕ) E = (n : ℝ≥0∞)) :
    normX (charSeq E) = fundamentalSeq normX n := by
  rw [fundamentalSeq_apply]
  have hn : (Measure.count : Measure ℕ) (Finset.range n : Set ℕ) = (n : ℝ≥0∞) := by
    rw [Measure.count_apply_finset, Finset.card_range]
  exact (isRearrangementInvariant_iff.1 hri) (distFn_charSeq_eq_of_measure_eq (hE.trans hn.symm))

/-- Value `φ_X(0) = 0` of the fundamental sequence. -/
theorem fundamentalSeq_zero {normX : MeasurableSeq → ℝ≥0∞} (h0 : normX 0 = 0) :
    fundamentalSeq normX 0 = 0 := by
  rw [fundamentalSeq_apply, Finset.range_zero, Finset.coe_empty, charSeq_empty, h0]

/-- Strict positivity `0 < φ_X(n)` for `n > 0` in any quasi-Banach sequence space. -/
theorem fundamentalSeq_pos {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) {n : ℕ} (hn : 0 < n) : 0 < fundamentalSeq normX n := by
  rw [fundamentalSeq_apply]
  exact hX.charSeq_pos_of_nonempty ⟨0, Finset.mem_coe.2 (Finset.mem_range.2 hn)⟩

/-- Finiteness `φ_X(n) < ∞` for all `n : ℕ` in any quasi-Banach sequence space. -/
theorem fundamentalSeq_lt_top {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) (n : ℕ) : fundamentalSeq normX n < ∞ := by
  rw [fundamentalSeq_apply]
  exact hX.charSeq_lt_top _ (by simp)

/-- Monotonicity of the fundamental sequence `φ_X` for any monotone sequence norm. -/
theorem fundamentalSeq_mono {normX : MeasurableSeq → ℝ≥0∞}
    (hmono : ∀ ⦃a b : MeasurableSeq⦄, (∀ n, 0 ≤ a n) → a ≤ b → normX a ≤ normX b) :
    Monotone (fundamentalSeq normX) := by
  intro m n hmn
  rw [fundamentalSeq_apply, fundamentalSeq_apply]
  exact hmono (charSeq_nonneg _)
    (charSeq_mono (Finset.coe_subset.2 (Finset.range_mono hmn)))

/-- Quasi-concavity of the fundamental sequence `φ_X` of any r.i. Banach sequence space:
`m ≤ n ⇒ m φ_X(n) ≤ n φ_X(m)`. -/
theorem fundamentalSeq_quasiConcave {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsBanachSeqNorm normX) (hri : IsRearrangementInvariant normX)
    {m n : ℕ} (hmn : m ≤ n) :
    (m : ℝ≥0∞) * fundamentalSeq normX n ≤ (n : ℝ≥0∞) * fundamentalSeq normX m := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  have hnpos : 0 < n := hmpos.trans_le hmn
  let E : ℕ → Finset ℕ := fun k ↦ (Finset.range m).image (fun i ↦ (i + k) % n)
  have hE_inj : ∀ k : ℕ, Set.InjOn (fun i ↦ (i + k) % n) (Finset.range m) := by
    intro k i hi j hj heq
    rw [Finset.coe_range, mem_Iio] at hi hj
    have hmod : i + k ≡ j + k [MOD n] := heq
    have hij : i ≡ j [MOD n] := hmod.add_right_cancel' k
    calc i = i % n := (Nat.mod_eq_of_lt (hi.trans_le hmn)).symm
      _ = j % n := hij
      _ = j := Nat.mod_eq_of_lt (hj.trans_le hmn)
  have hE_card : ∀ k : ℕ, (E k).card = m := fun k ↦ by
    rw [Finset.card_image_of_injOn (hE_inj k), Finset.card_range]
  have hE_norm : ∀ k : ℕ, normX (charSeq (E k : Set ℕ)) = fundamentalSeq normX m := fun k ↦
    fundamentalSeq_eq_of_measure_eq hri (by rw [Measure.count_apply_finset, hE_card k])
  have hsum_eq : (∑ k ∈ Finset.range n, charSeq (E k : Set ℕ)) =
      seqSMul (m : ℝ) (charSeq (Finset.range n : Set ℕ)) := by
    ext j
    rw [Finset.sum_apply, seqSMul_apply]
    by_cases hj : j < n
    · rw [charSeq_of_mem (Finset.mem_coe.2 (Finset.mem_range.2 hj)), mul_one]
      have hterm : ∀ k ∈ Finset.range n, charSeq (E k : Set ℕ) j =
          ∑ i ∈ Finset.range m, if (i + k) % n = j then (1 : EReal) else 0 := fun k _ ↦ by
        by_cases hmem : j ∈ E k
        · obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hmem
          rw [charSeq_of_mem (Finset.mem_coe.2 hmem), Finset.sum_eq_single i₀]
          · simp
          · intro i hi hne
            have hneq : (i + k) % n ≠ (i₀ + k) % n := fun heq ↦
              hne (hE_inj k (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hi₀) heq)
            simp [hneq]
          · intro hi₀'
            exact absurd hi₀ hi₀'
        · rw [charSeq_of_notMem (Finset.mem_coe.not.2 hmem)]
          refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
          have hneq : (i + k) % n ≠ j := fun heq ↦
            hmem (Finset.mem_image.2 ⟨i, hi, heq⟩)
          simp [hneq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hinner : ∀ i ∈ Finset.range m,
          (∑ k ∈ Finset.range n, if (i + k) % n = j then (1 : EReal) else 0) = 1 := by
        intro i _
        let k₀ : ℕ := (j + n - i % n) % n
        have hk₀_lt : k₀ < n := Nat.mod_lt _ hnpos
        have hk₀_eq : (i + k₀) % n = j := by
          have him : i % n < n := Nat.mod_lt i hnpos
          calc (i + (j + n - i % n) % n) % n
              = (i + (j + n - i % n)) % n := Nat.add_mod_mod _ _ _
            _ = (i % n + (j + n - i % n)) % n := (Nat.mod_add_mod _ _ _).symm
            _ = (j + n) % n := by congr 1; omega
            _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        rw [Finset.sum_eq_single k₀]
        · simp [hk₀_eq]
        · intro k hk hne
          rw [Finset.mem_range] at hk
          have hneq : (i + k) % n ≠ j := fun heq ↦ by
            have hmod : i + k ≡ i + k₀ [MOD n] := heq.trans hk₀_eq.symm
            have hkmod : k ≡ k₀ [MOD n] := hmod.add_left_cancel' i
            exact hne ((Nat.mod_eq_of_lt hk).symm.trans (hkmod.trans (Nat.mod_eq_of_lt hk₀_lt)))
          simp [hneq]
        · intro hk₀'
          exact absurd (Finset.mem_range.2 hk₀_lt) hk₀'
      rw [Finset.sum_congr rfl hinner]
      simp [Finset.sum_const, Finset.card_range]
    · rw [charSeq_of_notMem (by simpa [Finset.mem_coe, Finset.mem_range] using hj), mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ charSeq_of_notMem fun hmem ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hmem)
      exact hj (Nat.mod_lt _ hnpos)
  calc (m : ℝ≥0∞) * fundamentalSeq normX n
      = ENNReal.ofReal |(m : ℝ)| * normX (charSeq (Finset.range n : Set ℕ)) := by
          rw [fundamentalSeq_apply, abs_of_nonneg (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    _ = normX (seqSMul (m : ℝ) (charSeq (Finset.range n : Set ℕ))) :=
          (hX.map_seqSMul (m : ℝ) _).symm
    _ = normX (∑ k ∈ Finset.range n, charSeq (E k : Set ℕ)) := by rw [hsum_eq]
    _ ≤ ∑ k ∈ Finset.range n, normX (charSeq (E k : Set ℕ)) := hX.map_finsetSum_le _ _
    _ = (n : ℝ≥0∞) * fundamentalSeq normX m := by
          simp_rw [hE_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Continuous embedding `Y ↪ X` implies `φ_X ≲ φ_Y` on fundamental sequences. -/
theorem SeqEmbedsInto.fundamentalSeq_le {normX normY : MeasurableSeq → ℝ≥0∞}
    (hXY : SeqEmbedsInto normY normX) :
    SeqLe (fundamentalSeq normX) (fundamentalSeq normY) := by
  rw [seqEmbedsInto_iff, normLe_iff] at hXY
  rw [seqLe_iff]
  obtain ⟨C, hC, hle⟩ := hXY
  refine ⟨C, hC, fun n _ ↦ ?_⟩
  rw [fundamentalSeq_apply, fundamentalSeq_apply]
  exact hle (charSeq (Finset.range n : Set ℕ))

/-- Coincidence `X = Y` implies `φ_X ≈ φ_Y` on fundamental sequences. -/
theorem SeqCoincides.fundamentalSeq_approx {normX normY : MeasurableSeq → ℝ≥0∞}
    (hXY : SeqCoincides normX normY) :
    SeqApprox (fundamentalSeq normX) (fundamentalSeq normY) := by
  rw [seqCoincides_iff] at hXY
  rw [seqApprox_iff]
  exact ⟨hXY.2.fundamentalSeq_le, hXY.1.fundamentalSeq_le⟩

/-- Explicit fundamental sequence `φ_{ℓ^p}(n) = n^{1/p}` for `0 < p < ∞`. -/
theorem fundamentalSeq_seqELpNorm_of_lt_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (n : ℕ) :
    fundamentalSeq (seqELpNorm p) n = (n : ℝ≥0∞) ^ (1 / p.toReal) := by
  rw [fundamentalSeq_apply, seqELpNorm_charSeq hp0 hptop, Measure.count_apply_finset,
    Finset.card_range]

/-- Explicit fundamental sequence `φ_{ℓ^∞}(n) = 1` for `n > 0`. -/
theorem fundamentalSeq_seqELpNorm_top_of_pos {n : ℕ} (hn : 0 < n) :
    fundamentalSeq (seqELpNorm ∞) n = 1 := by
  rw [fundamentalSeq_apply]
  exact seqELpNorm_top_charSeq_of_nonempty ⟨0, Finset.mem_coe.2 (Finset.mem_range.2 hn)⟩

/-- Monotone limit formula `‖χ_ℕ‖_X = sup_n φ_X(n)` for any quasi-Banach sequence space. -/
theorem normX_charSeq_univ_eq_iSup_fundamentalSeq {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) :
    normX (charSeq Set.univ) = ⨆ n : ℕ, fundamentalSeq normX n := by
  let aSeq : ℕ → MeasurableSeq := fun n ↦ charSeq (Finset.range n : Set ℕ)
  have h0 : ∀ k, 0 ≤ aSeq 0 k := charSeq_nonneg _
  have hmono : Monotone aSeq := fun i j hij ↦
    charSeq_mono (Finset.coe_subset.2 (Finset.range_mono hij))
  have hlim : ∀ k, Tendsto (fun n ↦ aSeq n k) atTop (𝓝 (charSeq Set.univ k)) := fun k ↦
    tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ by
      dsimp only [aSeq]
      rw [charSeq_of_mem (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))),
        charSeq_of_mem (mem_univ k)]
  rw [← hX.iSup_of_monotone h0 hmono hlim]
  simp_rw [aSeq, fundamentalSeq_apply]

/-- Continuous embedding `X ↪ ℓ^∞` for any rearrangement-invariant quasi-Banach sequence
space `X`, with explicit constant `(φ_X(1))⁻¹`. -/
theorem ri_qbss_embeds_into_top {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) (hri : IsRearrangementInvariant normX) :
    SeqEmbedsInto normX (seqELpNorm ∞) := by
  rw [seqEmbedsInto_iff, normLe_iff]
  have hpos : 0 < fundamentalSeq normX 1 := fundamentalSeq_pos hX zero_lt_one
  have hlt : fundamentalSeq normX 1 < ∞ := fundamentalSeq_lt_top hX 1
  lift fundamentalSeq normX 1 to ℝ≥0 using hlt.ne with c hc
  have hc_pos : 0 < c := ENNReal.coe_pos.1 (hc ▸ hpos)
  refine ⟨c⁻¹, inv_pos.2 hc_pos, fun a ↦ ?_⟩
  have h1 : charSeq ({0} : Set ℕ) = charSeq (Finset.range 1 : Set ℕ) := by
    rw [Finset.range_one, Finset.coe_singleton]
  have htop_le : seqELpNorm ∞ a ≤ (c : ℝ≥0∞)⁻¹ * normX a := by
    rw [seqELpNorm_top_eq_rearrSeq_zero]
    rcases eq_or_ne (rearrSeq a 0) ∞ with htop | hfin
    · have hnorm_top : normX a = ∞ := by
        by_contra hlt'
        have hlt_a : normX a < ∞ := lt_top_iff_ne_top.2 hlt'
        have hrearr_lt : normX (rearrMeasSeq a) < ∞ := by
          rwa [(isRearrangementInvariant_iff.1 hri) (distFn_rearrMeasSeq a)]
        have hbad := hX.enormSeq_lt_top_of_norm_lt_top hrearr_lt 0
        rw [enormSeq_rearrMeasSeq, htop] at hbad
        exact (lt_irrefl ∞) hbad
      rw [hnorm_top, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)]
      exact le_top
    · lift rearrSeq a 0 to ℝ≥0 using hfin with r hr
      have hseq : seqSMul (r : ℝ) (charSeq {0}) ≤ rearrMeasSeq a := fun k ↦ by
        by_cases hk : k = 0
        · subst hk
          rw [seqSMul_apply, charSeq_of_mem (mem_singleton 0), mul_one, rearrMeasSeq_apply, ← hr]
          rfl
        · rw [seqSMul_apply, charSeq_of_notMem hk, mul_zero]
          exact rearrMeasSeq_nonneg a k
      have hr0 : ∀ k, 0 ≤ seqSMul (r : ℝ) (charSeq {0}) k := fun k ↦ by
        rw [seqSMul_apply]
        exact mul_nonneg (EReal.coe_nonneg.2 r.coe_nonneg) (charSeq_nonneg {0} k)
      have hmul : (r : ℝ≥0∞) * (c : ℝ≥0∞) ≤ normX a := by
        rw [hc, fundamentalSeq_apply, ← h1, ← ENNReal.ofReal_coe_nnreal,
          ← abs_of_nonneg r.coe_nonneg, ← hX.map_seqSMul,
          ← (isRearrangementInvariant_iff.1 hri) (distFn_rearrMeasSeq a)]
        exact hX.mono_nonneg hr0 hseq
      have hdiv := ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hc_pos.ne'))
        (Or.inl ENNReal.coe_ne_top) |>.2 hmul
      rwa [div_eq_mul_inv, mul_comm] at hdiv
  simpa [ENNReal.coe_inv hc_pos.ne'] using htop_le

/-- Characterization of coincidence with `ℓ^∞` for an r.i. quasi-Banach sequence space `X`:
`X = ℓ^∞` if and only if `φ_X ≈ 1`. -/
theorem ri_qbss_coincides_top_iff {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsQuasiBanachSeqNorm normX) (hri : IsRearrangementInvariant normX) :
    SeqCoincides normX (seqELpNorm ∞) ↔ SeqApprox (fundamentalSeq normX) (fun _ ↦ 1) := by
  constructor
  · intro hco
    have happrox := hco.fundamentalSeq_approx
    rw [seqApprox_iff] at happrox ⊢
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC, hle⟩ := seqLe_iff.1 happrox.1
      rw [seqLe_iff]
      refine ⟨C, hC, fun n hn ↦ ?_⟩
      have h1 := hle n hn
      rw [fundamentalSeq_seqELpNorm_top_of_pos hn] at h1
      exact h1
    · obtain ⟨C, hC, hle⟩ := seqLe_iff.1 happrox.2
      rw [seqLe_iff]
      refine ⟨C, hC, fun n hn ↦ ?_⟩
      have h1 := hle n hn
      rw [fundamentalSeq_seqELpNorm_top_of_pos hn] at h1
      exact h1
  · rw [seqApprox_iff, seqLe_iff, seqLe_iff]
    rintro ⟨⟨C, hC, hle⟩, _⟩
    rw [seqCoincides_iff]
    refine ⟨ri_qbss_embeds_into_top hX hri, ?_⟩
    rw [seqEmbedsInto_iff, normLe_iff]
    refine ⟨C, hC, fun a ↦ ?_⟩
    rcases eq_or_ne (seqELpNorm ∞ a) ∞ with htop | hfin
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC.ne')]
      exact le_top
    · lift seqELpNorm ∞ a to ℝ≥0 using hfin with M hM
      have huniv : normX (charSeq Set.univ) ≤ (C : ℝ≥0∞) := by
        rw [normX_charSeq_univ_eq_iSup_fundamentalSeq hX]
        refine iSup_le fun n ↦ ?_
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [fundamentalSeq_zero hX.norm_zero]; exact zero_le
        · simpa using hle n hn
      have hpt : absSeq a ≤ seqSMul (M : ℝ) (charSeq Set.univ) := fun k ↦ by
        have hk_le : enormSeq a k ≤ (M : ℝ≥0∞) := by
          rw [hM, seqELpNorm_top]
          exact le_iSup (enormSeq a) k
        rw [absSeq_apply, seqSMul_apply, charSeq_of_mem (mem_univ k), mul_one,
          ← enormSeq_apply, ← ENNReal.coe_toReal (r := M),
          EReal.coe_ennreal_toReal ENNReal.coe_ne_top]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hk_le
      calc normX a = normX (absSeq a) := hX.map_absSeq a
        _ ≤ normX (seqSMul (M : ℝ) (charSeq Set.univ)) :=
            hX.mono_nonneg (absSeq_nonneg a) hpt
        _ = (M : ℝ≥0∞) * normX (charSeq Set.univ) := by
            rw [hX.map_seqSMul, abs_of_nonneg M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ ≤ (M : ℝ≥0∞) * (C : ℝ≥0∞) := mul_le_mul_of_nonneg_left huniv zero_le
        _ = (C : ℝ≥0∞) * (M : ℝ≥0∞) := mul_comm _ _

end Papers.arxiv_2609_17143
