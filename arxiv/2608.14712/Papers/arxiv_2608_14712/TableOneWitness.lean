module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14712.ClassicalMetrics
public import Papers.arxiv_2608_14712.SimplexGeometry
public import Papers.arxiv_2608_14712.SinkDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Exact Table 1 Reversal Witness and Mixture Identities

Formalizes the exact rational three-part witness $p = (9/10, 2/25, 1/50)$,
$q = (7/10, 6/25, 3/50)$, $r = (9/10, 1/50, 2/25)$ of Table 1 (`tab:witness`) together with the
Bernoulli and sink-mixture Jensen–Shannon identities used in both the worked witness and the
general ranking-reversal proof.

## Main declarations

* `bernoulliComp`, `jsDiv_le_log_two`, `half_sq_sub_le_jsDiv`, `jsDiv_sinkEmbed_same_content`,
  `jsDiv_sinkEmbed_same_sink`, `jsDiv_bernoulliComp_le_open`: binary simplex embedding,
  $\log 2$ upper bound, Pinsker coordinate lower bound, and exact Jensen–Shannon mixture and
  coarse-graining identities under `sinkEmbed`.
* `tableContentPos`, `tableContentNeg`, `tableWitnessP`, `tableWitnessQ`, `tableWitnessR`:
  exact rational witness compositions in `OpenSimplex 2` and `OpenSimplex 3`, with coordinate
  evaluations and `sinkDrop` / `sinkEmbed` factorizations.
* Exact closed-form evaluations, strict ranking reversals, and subcompositional non-dominance
  inequalities for Euclidean distance, cosine similarity and dissimilarity, Jensen–Shannon
  divergence, sink balance `sinkBalance`, content distance `dAc`, and full Aitchison distance
  `dA`.

## Source correspondence

Formalizes `tab:witness` (`main.tex:127-146`) and its exact closed-form evaluations in
`app:worked` (`appendix.tex:12-17`), `app:incoherence` (`appendix.tex:112-143, 390-409`),
`app:characterization` (`appendix.tex:812-853`), and `app:consequences`
(`appendix.tex:2477-2659`) in `arXiv:2608.14712v1`, using standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open MeasureTheory
open scoped InnerProductSpace NNReal ENNReal

/-! ### Bernoulli compositions and Jensen–Shannon mixture identities -/

/-- Binary open-simplex composition $(s, 1 - s) \in \mathcal{S}^2$ for $s \in (0, 1)$. -/
noncomputable def bernoulliComp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : OpenSimplex 2 :=
  ⟨WithLp.toLp 2 ![s, 1 - s],
    ⟨fun i ↦ by fin_cases i <;> simp [hs0, sub_pos.mpr hs1],
     by simp [Fin.sum_univ_two]⟩⟩

/-- Zeroth coordinate of `bernoulliComp`. -/
@[simp]
theorem bernoulliComp_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (bernoulliComp hs0 hs1).1 0 = s := by
  rw [bernoulliComp, PiLp.toLp_apply]; rfl

/-- First coordinate of `bernoulliComp`. -/
@[simp]
theorem bernoulliComp_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (bernoulliComp hs0 hs1).1 1 = 1 - s := by
  rw [bernoulliComp, PiLp.toLp_apply]; rfl

/-- Sharp upper bound $\mathrm{JS}(p, q) \le \log 2$ on `ClosedSimplex D`. -/
theorem jsDiv_le_log_two {D : ℕ} (p q : ClosedSimplex D) :
    jsDiv p q ≤ Real.log 2 := by
  rw [jsDiv_def, ← ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    InformationTheory.jensenShannonDiv_le_ofReal_log_two

/-- Coordinatewise Pinsker lower bound $\frac{1}{2}(p_i - q_i)^2 \le \mathrm{JS}(p, q)$ on
`ClosedSimplex D` (`appendix.tex:179-184, 2599-2607`). -/
theorem half_sq_sub_le_jsDiv {D : ℕ} (p q : ClosedSimplex D) (i : Fin D) :
    (p.1 i - q.1 i) ^ 2 / 2 ≤ jsDiv p q := by
  let μ : Measure (Fin D) := p.toPMF.toMeasure
  let ν : Measure (Fin D) := q.toPMF.toMeasure
  let m : Measure (Fin D) := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
  have hprob_m : IsProbabilityMeasure m :=
    ⟨by
      simp only [m, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
        measure_univ, mul_one, ← ENNReal.coe_add]
      norm_num⟩
  have hμi : μ.real {i} = p.1 i := by simp [μ, Measure.real]
  have hνi : ν.real {i} = q.1 i := by simp [ν, Measure.real]
  have hmi : m.real {i} = (p.1 i + q.1 i) / 2 := by
    have h1 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ {i} ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ {i})
    have h2 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ν {i} ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν {i})
    simp only [m, Measure.real, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    change (2⁻¹ : ℝ) * μ.real {i} + (2⁻¹ : ℝ) * ν.real {i} = (p.1 i + q.1 i) / 2
    rw [hμi, hνi]; ring
  have hp1 := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := m) (.singleton i)
  have hp2 := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := ν) (ν := m) (.singleton i)
  rw [hμi, hmi, show 2 * (p.1 i - (p.1 i + q.1 i) / 2) ^ 2 = (p.1 i - q.1 i) ^ 2 / 2 by ring]
    at hp1
  rw [hνi, hmi, show 2 * (q.1 i - (p.1 i + q.1 i) / 2) ^ 2 = (p.1 i - q.1 i) ^ 2 / 2 by ring]
    at hp2
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]; norm_num
  have hjs : ENNReal.ofReal ((p.1 i - q.1 i) ^ 2 / 2) ≤
      InformationTheory.jensenShannonDiv μ ν := by
    calc ENNReal.ofReal ((p.1 i - q.1 i) ^ 2 / 2)
        = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((p.1 i - q.1 i) ^ 2 / 2) +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((p.1 i - q.1 i) ^ 2 / 2) := by
          rw [← add_mul, hhalf, one_mul]
      _ ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * InformationTheory.klDiv μ m +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * InformationTheory.klDiv ν m := by gcongr
      _ = InformationTheory.jensenShannonDiv μ ν := by
          rw [InformationTheory.jensenShannonDiv_def]
  rw [jsDiv_def, ← ENNReal.toReal_ofReal (show 0 ≤ (p.1 i - q.1 i) ^ 2 / 2 by positivity)]
  exact ENNReal.toReal_mono InformationTheory.jensenShannonDiv_ne_top hjs

/-- Jensen–Shannon divergence between two compositions sharing the same content $\pi$ equals the
Bernoulli Jensen–Shannon divergence of their sink weights (`eq:rev-js-pq`,
`appendix.tex:125-133, 2547-2550`). -/
theorem jsDiv_sinkEmbed_same_content {D : ℕ} (hD : 2 ≤ D) {s s' : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs'0 : 0 < s') (hs'1 : s' < 1) (π : OpenSimplex (D - 1)) :
    jsDiv (sinkEmbed hD hs0 hs1 π).toClosedSimplex (sinkEmbed hD hs'0 hs'1 π).toClosedSimplex =
      jsDiv (bernoulliComp hs0 hs1).toClosedSimplex
        (bernoulliComp hs'0 hs'1).toClosedSimplex := by
  rw [jsDiv_eq_half_sum_kl_open, jsDiv_eq_half_sum_kl_open, sum_fin_eq_zero_add_content hD,
    Fin.sum_univ_two]
  simp only [sinkEmbed_zero, sinkEmbed_content, bernoulliComp_zero, bernoulliComp_one]
  congr 2
  have hterm : ∀ j : Fin (D - 1),
      (1 - s) * π.1 j * Real.log (2 * ((1 - s) * π.1 j) / ((1 - s) * π.1 j + (1 - s') * π.1 j)) +
      (1 - s') * π.1 j *
        Real.log (2 * ((1 - s') * π.1 j) / ((1 - s) * π.1 j + (1 - s') * π.1 j)) =
      π.1 j * ((1 - s) * Real.log (2 * (1 - s) / (1 - s + (1 - s'))) +
        (1 - s') * Real.log (2 * (1 - s') / (1 - s + (1 - s')))) := fun j ↦ by
    have hπ : π.1 j ≠ 0 := (π.pos j).ne'
    have hsum : (1 - s + (1 - s')) ≠ 0 := by linarith
    have hr1 : 2 * ((1 - s) * π.1 j) / ((1 - s) * π.1 j + (1 - s') * π.1 j) =
        2 * (1 - s) / (1 - s + (1 - s')) := by field_simp [hπ, hsum]
    have hr2 : 2 * ((1 - s') * π.1 j) / ((1 - s) * π.1 j + (1 - s') * π.1 j) =
        2 * (1 - s') / (1 - s + (1 - s')) := by field_simp [hπ, hsum]
    rw [hr1, hr2]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, π.sum_eq_one, one_mul]

/-- Jensen–Shannon divergence between two compositions sharing the same sink weight $s$ scales
the content divergence by $1 - s$ (`eq:rev-js-pr`, `appendix.tex:140-143, 2528-2530`). -/
theorem jsDiv_sinkEmbed_same_sink {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π η : OpenSimplex (D - 1)) :
    jsDiv (sinkEmbed hD hs0 hs1 π).toClosedSimplex (sinkEmbed hD hs0 hs1 η).toClosedSimplex =
      (1 - s) * jsDiv π.toClosedSimplex η.toClosedSimplex := by
  rw [jsDiv_eq_half_sum_kl_open, jsDiv_eq_half_sum_kl_open, sum_fin_eq_zero_add_content hD]
  simp only [sinkEmbed_zero, sinkEmbed_content]
  have hs0_term : 2 * s / (s + s) = 1 := by field_simp [hs0.ne']; ring
  rw [hs0_term, Real.log_one, mul_zero, add_zero, zero_add]
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  have hterm : ∀ j : Fin (D - 1),
      (1 - s) * π.1 j * Real.log (2 * ((1 - s) * π.1 j) / ((1 - s) * π.1 j + (1 - s) * η.1 j)) +
      (1 - s) * η.1 j * Real.log (2 * ((1 - s) * η.1 j) / ((1 - s) * π.1 j + (1 - s) * η.1 j)) =
      (1 - s) * (π.1 j * Real.log (2 * π.1 j / (π.1 j + η.1 j)) +
        η.1 j * Real.log (2 * η.1 j / (π.1 j + η.1 j))) := fun j ↦ by
    have hsum : π.1 j + η.1 j ≠ 0 := (add_pos (π.pos j) (η.pos j)).ne'
    have hr1 : 2 * ((1 - s) * π.1 j) / ((1 - s) * π.1 j + (1 - s) * η.1 j) =
        2 * π.1 j / (π.1 j + η.1 j) := by field_simp [h1s, hsum]
    have hr2 : 2 * ((1 - s) * η.1 j) / ((1 - s) * π.1 j + (1 - s) * η.1 j) =
        2 * η.1 j / (π.1 j + η.1 j) := by field_simp [h1s, hsum]
    rw [hr1, hr2]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]; ring

/-- Coarse-graining data-processing inequality collapsing all content coordinates into one mass
(`appendix.tex:2612-2623`). -/
theorem jsDiv_bernoulliComp_le_open {D : ℕ} (hD : 2 ≤ D) (u v : OpenSimplex D) :
    jsDiv (bernoulliComp (u.pos ⟨0, by omega⟩) (u.lt_one hD ⟨0, by omega⟩)).toClosedSimplex
        (bernoulliComp (v.pos ⟨0, by omega⟩) (v.lt_one hD ⟨0, by omega⟩)).toClosedSimplex ≤
      jsDiv u.toClosedSimplex v.toClosedSimplex := by
  rw [jsDiv_eq_half_sum_kl_open, jsDiv_eq_half_sum_kl_open, Fin.sum_univ_two,
    sum_fin_eq_zero_add_content hD]
  simp only [bernoulliComp_zero, bernoulliComp_one]
  have hne : (Finset.univ : Finset (Fin (D - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_u := sum_content_eq_one_sub hD u
  have hsum_v := sum_content_eq_one_sub hD v
  have hsum_mid : ∑ j : Fin (D - 1), (u.1 (contentIdx hD j) + v.1 (contentIdx hD j)) / 2 =
      (1 - u.1 ⟨0, by omega⟩ + (1 - v.1 ⟨0, by omega⟩)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum_u, hsum_v]
  have h1 := InformationTheory.sum_mul_log_div_le hne (a := fun j ↦ u.1 (contentIdx hD j))
    (b := fun j ↦ (u.1 (contentIdx hD j) + v.1 (contentIdx hD j)) / 2)
    (fun j _ ↦ u.nonneg _)
    (fun j _ ↦ by linarith [u.pos (contentIdx hD j), v.pos (contentIdx hD j)])
  have h2 := InformationTheory.sum_mul_log_div_le hne (a := fun j ↦ v.1 (contentIdx hD j))
    (b := fun j ↦ (u.1 (contentIdx hD j) + v.1 (contentIdx hD j)) / 2)
    (fun j _ ↦ v.nonneg _)
    (fun j _ ↦ by linarith [u.pos (contentIdx hD j), v.pos (contentIdx hD j)])
  rw [hsum_u, hsum_mid, div_div_eq_mul_div, mul_comm _ 2] at h1
  rw [hsum_v, hsum_mid, div_div_eq_mul_div, mul_comm _ 2] at h2
  have h1' := h1.trans_eq (Finset.sum_congr rfl fun j _ ↦ by
    rw [div_div_eq_mul_div, mul_comm _ 2])
  have h2' := h2.trans_eq (Finset.sum_congr rfl fun j _ ↦ by
    rw [div_div_eq_mul_div, mul_comm _ 2])
  rw [Finset.sum_add_distrib]; linarith

/-! ### Exact Table 1 compositions and coordinate lemmas -/

private noncomputable def mkComp3 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) : OpenSimplex 3 :=
  ⟨WithLp.toLp 2 ![a, b, c],
    ⟨fun i ↦ by fin_cases i <;> simp [ha, hb, hc], by simp [Fin.sum_univ_three, hsum]⟩⟩

/-- Content composition $\pi_+ = (4/5, 1/5) \in \mathcal{S}^2$ of `tableWitnessP` and
`tableWitnessQ` (`appendix.tex:12, 822, 2554`). -/
noncomputable def tableContentPos : OpenSimplex 2 :=
  bernoulliComp (s := 4 / 5) (by norm_num) (by norm_num)

/-- Mirrored content composition $\pi_- = (1/5, 4/5) \in \mathcal{S}^2$ of `tableWitnessR`
(`appendix.tex:12, 824, 2556`). -/
noncomputable def tableContentNeg : OpenSimplex 2 :=
  bernoulliComp (s := 1 / 5) (by norm_num) (by norm_num)

/-- Zeroth coordinate of `tableContentPos` is $4/5$. -/
@[simp] theorem tableContentPos_zero : tableContentPos.1 0 = 4 / 5 := by
  rw [tableContentPos, bernoulliComp_zero]

/-- First coordinate of `tableContentPos` is $1/5$. -/
@[simp] theorem tableContentPos_one : tableContentPos.1 1 = 1 / 5 := by
  rw [tableContentPos, bernoulliComp_one]; norm_num

/-- Zeroth coordinate of `tableContentNeg` is $1/5$. -/
@[simp] theorem tableContentNeg_zero : tableContentNeg.1 0 = 1 / 5 := by
  rw [tableContentNeg, bernoulliComp_zero]

/-- First coordinate of `tableContentNeg` is $4/5$. -/
@[simp] theorem tableContentNeg_one : tableContentNeg.1 1 = 4 / 5 := by
  rw [tableContentNeg, bernoulliComp_one]; norm_num

/-- Swapping the two content coordinates maps `tableContentPos` to `tableContentNeg`. -/
@[simp] theorem permuteComp_swap_tableContentPos :
    permuteComp (Equiv.swap 0 1) tableContentPos = tableContentNeg := by
  ext j; fin_cases j <;> simp

/-- `tableContentPos` and `tableContentNeg` are distinct compositions in $\mathcal{S}^2$. -/
theorem tableContentPos_ne_tableContentNeg : tableContentPos ≠ tableContentNeg := fun h ↦ by
  have h0 := congrArg (fun x : OpenSimplex 2 ↦ x.1 0) h
  rw [tableContentPos_zero, tableContentNeg_zero] at h0; norm_num at h0

/-- Worked three-part witness anchor row $p = (9/10, 2/25, 1/50) \in \mathcal{S}^3$
(`tab:witness`, `main.tex:130`). -/
noncomputable def tableWitnessP : OpenSimplex 3 :=
  mkComp3 (9 / 10) (2 / 25) (1 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Worked three-part witness content-matched row $q = (7/10, 6/25, 3/50) \in \mathcal{S}^3$
(`tab:witness`, `main.tex:130`). -/
noncomputable def tableWitnessQ : OpenSimplex 3 :=
  mkComp3 (7 / 10) (6 / 25) (3 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Worked three-part witness sink-matched row $r = (9/10, 1/50, 2/25) \in \mathcal{S}^3$
(`tab:witness`, `main.tex:130`). -/
noncomputable def tableWitnessR : OpenSimplex 3 :=
  mkComp3 (9 / 10) (1 / 50) (2 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Coordinate `0` of `tableWitnessP` is $9/10$. -/
@[simp] theorem tableWitnessP_zero : tableWitnessP.1 0 = 9 / 10 := by
  rw [tableWitnessP, mkComp3, PiLp.toLp_apply]; rfl

/-- Coordinate `1` of `tableWitnessP` is $2/25$. -/
@[simp] theorem tableWitnessP_one : tableWitnessP.1 1 = 2 / 25 := by
  rw [tableWitnessP, mkComp3, PiLp.toLp_apply]; rfl

/-- Coordinate `2` of `tableWitnessP` is $1/50$. -/
@[simp] theorem tableWitnessP_two : tableWitnessP.1 2 = 1 / 50 := by
  rw [tableWitnessP, mkComp3, PiLp.toLp_apply]; rfl

/-- Coordinate `0` of `tableWitnessQ` is $7/10$. -/
@[simp] theorem tableWitnessQ_zero : tableWitnessQ.1 0 = 7 / 10 := by
  rw [tableWitnessQ, mkComp3, PiLp.toLp_apply]; rfl

/-- Coordinate `1` of `tableWitnessQ` is $6/25$. -/
@[simp] theorem tableWitnessQ_one : tableWitnessQ.1 1 = 6 / 25 := by
  rw [tableWitnessQ, mkComp3, PiLp.toLp_apply]; rfl

/-- Coordinate `2` of `tableWitnessQ` is $3/50$. -/
@[simp] theorem tableWitnessQ_two : tableWitnessQ.1 2 = 3 / 50 := by
  rw [tableWitnessQ, mkComp3, PiLp.toLp_apply]; rfl

/-- Coordinate `0` of `tableWitnessR` is $9/10$. -/
@[simp] theorem tableWitnessR_zero : tableWitnessR.1 0 = 9 / 10 := by
  rw [tableWitnessR, mkComp3, PiLp.toLp_apply]; rfl

/-- Coordinate `1` of `tableWitnessR` is $1/50$. -/
@[simp] theorem tableWitnessR_one : tableWitnessR.1 1 = 1 / 50 := by
  rw [tableWitnessR, mkComp3, PiLp.toLp_apply]; rfl

/-- Coordinate `2` of `tableWitnessR` is $2/25$. -/
@[simp] theorem tableWitnessR_two : tableWitnessR.1 2 = 2 / 25 := by
  rw [tableWitnessR, mkComp3, PiLp.toLp_apply]; rfl

private lemma contentIdx3_zero : contentIdx (by omega : 2 ≤ 3) 0 = 1 := Fin.ext (by simp)
private lemma contentIdx3_one : contentIdx (by omega : 2 ≤ 3) 1 = 2 := Fin.ext (by simp)

/-- Sink-dropped content of `tableWitnessP` is $(4/5, 1/5)$. -/
@[simp] theorem sinkDrop_tableWitnessP : sinkDrop (by omega) tableWitnessP = tableContentPos := by
  have hz : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [sinkDrop_apply, contentIdx3_zero, hz]; norm_num
  · rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one, sinkDrop_apply, contentIdx3_one, hz]
    norm_num

/-- Sink-dropped content of `tableWitnessQ` is $(4/5, 1/5)$. -/
@[simp] theorem sinkDrop_tableWitnessQ : sinkDrop (by omega) tableWitnessQ = tableContentPos := by
  have hz : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [sinkDrop_apply, contentIdx3_zero, hz]; norm_num
  · rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one, sinkDrop_apply, contentIdx3_one, hz]
    norm_num

/-- Sink-dropped content of `tableWitnessR` is $(1/5, 4/5)$. -/
@[simp] theorem sinkDrop_tableWitnessR : sinkDrop (by omega) tableWitnessR = tableContentNeg := by
  have hz : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [sinkDrop_apply, contentIdx3_zero, hz]; norm_num
  · rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one, sinkDrop_apply, contentIdx3_one, hz]
    norm_num

/-- Parameterization $p = (9/10, (1 - 9/10)\pi_+)$ via `sinkEmbed`. -/
theorem tableWitnessP_eq_sinkEmbed :
    tableWitnessP =
      sinkEmbed (by omega) (s := 9 / 10) (by norm_num) (by norm_num) tableContentPos := by
  simpa using (sinkEmbed_sinkDrop (by omega) tableWitnessP).symm

/-- Parameterization $q = (7/10, (1 - 7/10)\pi_+)$ via `sinkEmbed`. -/
theorem tableWitnessQ_eq_sinkEmbed :
    tableWitnessQ =
      sinkEmbed (by omega) (s := 7 / 10) (by norm_num) (by norm_num) tableContentPos := by
  simpa using (sinkEmbed_sinkDrop (by omega) tableWitnessQ).symm

/-- Parameterization $r = (9/10, (1 - 9/10)\tau \pi_+)$ via `sinkEmbed`. -/
theorem tableWitnessR_eq_sinkEmbed :
    tableWitnessR =
      sinkEmbed (by omega) (s := 9 / 10) (by norm_num) (by norm_num)
        (permuteComp (Equiv.swap 0 1) tableContentPos) := by
  simpa using (sinkEmbed_sinkDrop (by omega) tableWitnessR).symm

/-! ### Euclidean closed-form evaluations and comparisons -/

/-- Exact squared Euclidean distance $\|p - r\|_2^2 = 18 / 2500$ (`appendix.tex:2480-2482`). -/
theorem euclidDist_sq_tableWitnessP_tableWitnessR :
    euclidDist tableWitnessP.1 tableWitnessR.1 ^ 2 = 18 / 2500 := by
  rw [euclidDist_sq, Fin.sum_univ_three]; norm_num

/-- Exact squared Euclidean distance $\|p - q\|_2^2 = 168 / 2500$ (`appendix.tex:2484-2486`). -/
theorem euclidDist_sq_tableWitnessP_tableWitnessQ :
    euclidDist tableWitnessP.1 tableWitnessQ.1 ^ 2 = 168 / 2500 := by
  rw [euclidDist_sq, Fin.sum_univ_three]; norm_num

/-- Exact squared Euclidean distance $\|q - r\|_2^2 = 222 / 2500$ (`appendix.tex:2488-2490`). -/
theorem euclidDist_sq_tableWitnessQ_tableWitnessR :
    euclidDist tableWitnessQ.1 tableWitnessR.1 ^ 2 = 222 / 2500 := by
  rw [euclidDist_sq, Fin.sum_univ_three]; norm_num

/-- Exact sink-dropped Euclidean distance $\|p' - q'\|_2 = 0$. -/
theorem euclidDist_sinkDrop_tableWitnessP_tableWitnessQ :
    euclidDist (sinkDrop (by omega) tableWitnessP).1
      (sinkDrop (by omega) tableWitnessQ).1 = 0 := by
  simp [euclidDist_def]

/-- Exact sink-dropped squared Euclidean distance $\|p' - r'\|_2^2 = 18 / 25$. -/
theorem euclidDist_sq_sinkDrop_tableWitnessP_tableWitnessR :
    euclidDist (sinkDrop (by omega) tableWitnessP).1
      (sinkDrop (by omega) tableWitnessR).1 ^ 2 = 18 / 25 := by
  simp only [sinkDrop_tableWitnessP, sinkDrop_tableWitnessR]
  rw [euclidDist_sq, Fin.sum_univ_two]; norm_num

/-- Exact sink-dropped Euclidean distance $\|p' - r'\|_2 = 3\sqrt{2}/5$
(`appendix.tex:2653-2654`). -/
theorem euclidDist_sinkDrop_tableWitnessP_tableWitnessR :
    euclidDist (sinkDrop (by omega) tableWitnessP).1 (sinkDrop (by omega) tableWitnessR).1 =
      3 * Real.sqrt 2 / 5 := by
  have hsq : euclidDist (sinkDrop (by omega) tableWitnessP).1
      (sinkDrop (by omega) tableWitnessR).1 ^ 2 = (3 * Real.sqrt 2 / 5) ^ 2 := by
    rw [euclidDist_sq_sinkDrop_tableWitnessP_tableWitnessR, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hnn : 0 ≤ euclidDist (sinkDrop (by omega) tableWitnessP).1
      (sinkDrop (by omega) tableWitnessR).1 := by rw [euclidDist_def]; exact norm_nonneg _
  nlinarith [show 0 ≤ 3 * Real.sqrt 2 / 5 by positivity]

private lemma euclidDist_nonneg {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    0 ≤ euclidDist x y := by
  rw [euclidDist_def]; exact norm_nonneg _

/-- With-sink Euclidean ranking $\|p - r\|_2 < \|p - q\|_2$. -/
theorem euclidDist_tableWitnessP_tableWitnessR_lt_PQ :
    euclidDist tableWitnessP.1 tableWitnessR.1 < euclidDist tableWitnessP.1 tableWitnessQ.1 := by
  nlinarith [euclidDist_sq_tableWitnessP_tableWitnessR, euclidDist_sq_tableWitnessP_tableWitnessQ,
    euclidDist_nonneg tableWitnessP.1 tableWitnessR.1,
    euclidDist_nonneg tableWitnessP.1 tableWitnessQ.1]

/-- With-sink Euclidean ranking $\|p - q\|_2 < \|q - r\|_2$. -/
theorem euclidDist_tableWitnessP_tableWitnessQ_lt_QR :
    euclidDist tableWitnessP.1 tableWitnessQ.1 < euclidDist tableWitnessQ.1 tableWitnessR.1 := by
  nlinarith [euclidDist_sq_tableWitnessP_tableWitnessQ, euclidDist_sq_tableWitnessQ_tableWitnessR,
    euclidDist_nonneg tableWitnessP.1 tableWitnessQ.1,
    euclidDist_nonneg tableWitnessQ.1 tableWitnessR.1]

/-- With-sink Euclidean ranking $\|p - r\|_2 < \|q - r\|_2$. -/
theorem euclidDist_tableWitnessP_tableWitnessR_lt_QR :
    euclidDist tableWitnessP.1 tableWitnessR.1 < euclidDist tableWitnessQ.1 tableWitnessR.1 :=
  lt_trans euclidDist_tableWitnessP_tableWitnessR_lt_PQ
    euclidDist_tableWitnessP_tableWitnessQ_lt_QR

/-- Sink-dropped Euclidean ranking $\|p' - q'\|_2 < \|p' - r'\|_2$. -/
theorem euclidDist_sinkDrop_tableWitnessPQ_lt_PR :
    euclidDist (sinkDrop (by omega) tableWitnessP).1 (sinkDrop (by omega) tableWitnessQ).1 <
      euclidDist (sinkDrop (by omega) tableWitnessP).1 (sinkDrop (by omega) tableWitnessR).1 := by
  rw [euclidDist_sinkDrop_tableWitnessP_tableWitnessQ,
    euclidDist_sinkDrop_tableWitnessP_tableWitnessR]; positivity

/-- Violation of subcompositional dominance for Euclidean distance:
$\|p - r\|_2 < \|p' - r'\|_2$ (`main.tex:130`). -/
theorem euclidDist_tableWitness_non_dominance :
    euclidDist tableWitnessP.1 tableWitnessR.1 <
      euclidDist (sinkDrop (by omega) tableWitnessP).1 (sinkDrop (by omega) tableWitnessR).1 := by
  nlinarith [euclidDist_sq_tableWitnessP_tableWitnessR,
    euclidDist_sq_sinkDrop_tableWitnessP_tableWitnessR,
    euclidDist_nonneg tableWitnessP.1 tableWitnessR.1,
    euclidDist_nonneg (sinkDrop (by omega) tableWitnessP).1 (sinkDrop (by omega) tableWitnessR).1]

/-! ### Cosine similarity and dissimilarity evaluations and comparisons -/

private lemma norm_tableWitnessP : ‖tableWitnessP.1‖ = Real.sqrt 2042 / 50 := by
  have hsq : ‖tableWitnessP.1‖ ^ 2 = (Real.sqrt 2042 / 50) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg tableWitnessP.1, show 0 ≤ Real.sqrt 2042 / 50 by positivity]

private lemma norm_tableWitnessR : ‖tableWitnessR.1‖ = Real.sqrt 2042 / 50 := by
  have hsq : ‖tableWitnessR.1‖ ^ 2 = (Real.sqrt 2042 / 50) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg tableWitnessR.1, show 0 ≤ Real.sqrt 2042 / 50 by positivity]

private lemma norm_tableWitnessQ : ‖tableWitnessQ.1‖ = Real.sqrt 1378 / 50 := by
  have hsq : ‖tableWitnessQ.1‖ ^ 2 = (Real.sqrt 1378 / 50) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg tableWitnessQ.1, show 0 ≤ Real.sqrt 1378 / 50 by positivity]

/-- Exact cosine similarity $c(p, r) = 2033 / 2042$ (`appendix.tex:2499`). -/
theorem cosineSim_tableWitnessP_tableWitnessR :
    cosineSim tableWitnessP.1 tableWitnessR.1 = 2033 / 2042 := by
  rw [cosineSim_def, PiLp.inner_apply, Fin.sum_univ_three, norm_tableWitnessP, norm_tableWitnessR,
    div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Exact cosine similarity $c(p, q) = 1626 / \sqrt{2042 \cdot 1378}$ (`appendix.tex:2500`). -/
theorem cosineSim_tableWitnessP_tableWitnessQ :
    cosineSim tableWitnessP.1 tableWitnessQ.1 = 1626 / Real.sqrt (2042 * 1378) := by
  rw [cosineSim_def, PiLp.inner_apply, Fin.sum_univ_three, norm_tableWitnessP, norm_tableWitnessQ,
    div_mul_div_comm, ← Real.sqrt_mul (by norm_num)]
  have hne : Real.sqrt (2042 * 1378) ≠ 0 := by positivity
  simp only [tableWitnessP_zero, tableWitnessP_one, tableWitnessP_two, tableWitnessQ_zero,
    tableWitnessQ_one, tableWitnessQ_two, RCLike.inner_apply, conj_trivial]
  field_simp [hne]; norm_num

/-- Exact cosine similarity $c(q, r) = 1599 / \sqrt{2042 \cdot 1378}$ (`appendix.tex:2501`). -/
theorem cosineSim_tableWitnessQ_tableWitnessR :
    cosineSim tableWitnessQ.1 tableWitnessR.1 = 1599 / Real.sqrt (2042 * 1378) := by
  rw [cosineSim_def, PiLp.inner_apply, Fin.sum_univ_three, norm_tableWitnessQ, norm_tableWitnessR,
    div_mul_div_comm, mul_comm (Real.sqrt 1378), ← Real.sqrt_mul (by norm_num)]
  have hne : Real.sqrt (2042 * 1378) ≠ 0 := by positivity
  simp only [tableWitnessQ_zero, tableWitnessQ_one, tableWitnessQ_two, tableWitnessR_zero,
    tableWitnessR_one, tableWitnessR_two, RCLike.inner_apply, conj_trivial]
  field_simp [hne]; norm_num

/-- Exact sink-dropped cosine similarity $c(p', q') = 1$. -/
theorem cosineSim_sinkDrop_tableWitnessP_tableWitnessQ :
    cosineSim (sinkDrop (by omega) tableWitnessP).1
      (sinkDrop (by omega) tableWitnessQ).1 = 1 := by
  simp [tableContentPos.val_ne_zero]

/-- Exact sink-dropped cosine similarity $c(p', r') = 8 / 17$. -/
theorem cosineSim_sinkDrop_tableWitnessP_tableWitnessR :
    cosineSim (sinkDrop (by omega) tableWitnessP).1
      (sinkDrop (by omega) tableWitnessR).1 = 8 / 17 := by
  simp only [sinkDrop_tableWitnessP, sinkDrop_tableWitnessR]
  have hn1 : ‖tableContentPos.1‖ = Real.sqrt 17 / 5 := by
    have hsq : ‖tableContentPos.1‖ ^ 2 = (Real.sqrt 17 / 5) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg tableContentPos.1, show 0 ≤ Real.sqrt 17 / 5 by positivity]
  have hn2 : ‖tableContentNeg.1‖ = Real.sqrt 17 / 5 := by
    have hsq : ‖tableContentNeg.1‖ ^ 2 = (Real.sqrt 17 / 5) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg tableContentNeg.1, show 0 ≤ Real.sqrt 17 / 5 by positivity]
  rw [cosineSim_def, PiLp.inner_apply, Fin.sum_univ_two, hn1, hn2, div_mul_div_comm,
    Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Exact sink-dropped cosine dissimilarity $d_{\cos}(p', q') = 0$. -/
theorem cosineDist_sinkDrop_tableWitnessP_tableWitnessQ :
    cosineDist (sinkDrop (by omega) tableWitnessP).1
      (sinkDrop (by omega) tableWitnessQ).1 = 0 := by
  rw [cosineDist_def, cosineSim_sinkDrop_tableWitnessP_tableWitnessQ, sub_self]

/-- Exact sink-dropped cosine dissimilarity $d_{\cos}(p', r') = 9 / 17$
(`appendix.tex:2647-2648`). -/
theorem cosineDist_sinkDrop_tableWitnessP_tableWitnessR :
    cosineDist (sinkDrop (by omega) tableWitnessP).1
      (sinkDrop (by omega) tableWitnessR).1 = 9 / 17 := by
  rw [cosineDist_def, cosineSim_sinkDrop_tableWitnessP_tableWitnessR]; norm_num

/-- Strict inequality $c(q, r) < c(p, q)$ (`appendix.tex:2511-2512`). -/
theorem cosineSim_tableWitnessQ_tableWitnessR_lt_PQ :
    cosineSim tableWitnessQ.1 tableWitnessR.1 < cosineSim tableWitnessP.1 tableWitnessQ.1 := by
  rw [cosineSim_tableWitnessQ_tableWitnessR, cosineSim_tableWitnessP_tableWitnessQ]
  gcongr; norm_num

/-- Strict inequality $c(p, q) < c(p, r)$ (`appendix.tex:2505-2512`). -/
theorem cosineSim_tableWitnessP_tableWitnessQ_lt_PR :
    cosineSim tableWitnessP.1 tableWitnessQ.1 < cosineSim tableWitnessP.1 tableWitnessR.1 := by
  rw [cosineSim_tableWitnessP_tableWitnessQ, cosineSim_tableWitnessP_tableWitnessR]
  have hsq : (1626 / Real.sqrt (2042 * 1378)) ^ 2 < (2033 / 2042 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [show 0 ≤ 1626 / Real.sqrt (2042 * 1378) by positivity,
    show (0 : ℝ) ≤ 2033 / 2042 by norm_num]

/-- Strict dissimilarity ranking $d_{\cos}(p, r) < d_{\cos}(p, q)$. -/
theorem cosineDist_tableWitnessP_tableWitnessR_lt_PQ :
    cosineDist tableWitnessP.1 tableWitnessR.1 < cosineDist tableWitnessP.1 tableWitnessQ.1 := by
  rw [cosineDist_def, cosineDist_def]; linarith [cosineSim_tableWitnessP_tableWitnessQ_lt_PR]

/-- Strict dissimilarity ranking $d_{\cos}(p, q) < d_{\cos}(q, r)$. -/
theorem cosineDist_tableWitnessP_tableWitnessQ_lt_QR :
    cosineDist tableWitnessP.1 tableWitnessQ.1 < cosineDist tableWitnessQ.1 tableWitnessR.1 := by
  rw [cosineDist_def, cosineDist_def]; linarith [cosineSim_tableWitnessQ_tableWitnessR_lt_PQ]

/-- Sink-dropped cosine similarity ranking $c(p', r') < c(p', q')$. -/
theorem cosineSim_sinkDrop_tableWitnessPR_lt_PQ :
    cosineSim (sinkDrop (by omega) tableWitnessP).1 (sinkDrop (by omega) tableWitnessR).1 <
      cosineSim (sinkDrop (by omega) tableWitnessP).1 (sinkDrop (by omega) tableWitnessQ).1 := by
  rw [cosineSim_sinkDrop_tableWitnessP_tableWitnessR,
    cosineSim_sinkDrop_tableWitnessP_tableWitnessQ]; norm_num

/-! ### Jensen–Shannon divergence evaluations and comparisons -/

/-- Exact sink-dropped Jensen–Shannon divergence $\mathrm{JS}(p', q') = 0$. -/
theorem jsDiv_sinkDrop_tableWitnessP_tableWitnessQ :
    jsDiv (sinkDrop (by omega) tableWitnessP).toClosedSimplex
      (sinkDrop (by omega) tableWitnessQ).toClosedSimplex = 0 := by simp

/-- Exact sink-dropped Jensen–Shannon divergence
$\mathrm{JS}(p', r') = \frac{1}{5}\log(8192/3125)$ (`appendix.tex:2563-2569, 2650-2651`). -/
theorem jsDiv_sinkDrop_tableWitnessP_tableWitnessR :
    jsDiv (sinkDrop (by omega) tableWitnessP).toClosedSimplex
      (sinkDrop (by omega) tableWitnessR).toClosedSimplex =
      (1 / 5) * Real.log (8192 / 3125) := by
  simp only [sinkDrop_tableWitnessP, sinkDrop_tableWitnessR]
  rw [jsDiv_eq_half_sum_kl_open, Fin.sum_univ_two]
  simp only [tableContentPos_zero, tableContentPos_one, tableContentNeg_zero, tableContentNeg_one]
  norm_num
  have hlog : 4 * Real.log (8 / 5) + Real.log (2 / 5) = Real.log (8192 / 3125) := by
    have hpow : (4 : ℝ) * Real.log (8 / 5) = Real.log ((8 / 5 : ℝ) ^ (4 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [hpow, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Strict positivity $\mathrm{JS}(p', r') > 0$. -/
theorem jsDiv_sinkDrop_tableWitnessP_tableWitnessR_pos :
    0 < jsDiv (sinkDrop (by omega) tableWitnessP).toClosedSimplex
      (sinkDrop (by omega) tableWitnessR).toClosedSimplex := by
  rw [jsDiv_sinkDrop_tableWitnessP_tableWitnessR]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Exact with-sink Jensen–Shannon divergence $\mathrm{JS}(p, r) = \frac{1}{50}\log(8192/3125)$
(`appendix.tex:2560-2569`). -/
theorem jsDiv_tableWitnessP_tableWitnessR :
    jsDiv tableWitnessP.toClosedSimplex tableWitnessR.toClosedSimplex =
      (1 / 50) * Real.log (8192 / 3125) := by
  rw [tableWitnessP_eq_sinkEmbed, tableWitnessR_eq_sinkEmbed, jsDiv_sinkEmbed_same_sink,
    permuteComp_swap_tableContentPos]
  have hdrop := jsDiv_sinkDrop_tableWitnessP_tableWitnessR
  simp only [sinkDrop_tableWitnessP, sinkDrop_tableWitnessR] at hdrop
  rw [hdrop]; ring

/-- Strict upper bound $\mathrm{JS}(p, r) < 1 / 50$ via the fifth-order exponential partial sum
$8192 / 3125 < 65 / 24 \le e$ (`appendix.tex:2570-2583`). -/
theorem jsDiv_tableWitnessP_tableWitnessR_lt :
    jsDiv tableWitnessP.toClosedSimplex tableWitnessR.toClosedSimplex < 1 / 50 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
  have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / i.factorial) = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hlog : Real.log (8192 / 3125) < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_lt_of_le (by norm_num) (hval ▸ hsum))
  rw [jsDiv_tableWitnessP_tableWitnessR]; linarith

/-- Pinsker lower bound $1 / 50 \le \mathrm{JS}(p, q)$ (`appendix.tex:2603-2607`). -/
theorem one_div_fifty_le_jsDiv_tableWitnessP_tableWitnessQ :
    1 / 50 ≤ jsDiv tableWitnessP.toClosedSimplex tableWitnessQ.toClosedSimplex := by
  have h := half_sq_sub_le_jsDiv tableWitnessP.toClosedSimplex tableWitnessQ.toClosedSimplex 0
  simp only [OpenSimplex.coe_toClosedSimplex, tableWitnessP_zero, tableWitnessQ_zero] at h
  linarith

/-- Coarse-graining comparison $\mathrm{JS}(p, q) \le \mathrm{JS}(q, r)$
(`appendix.tex:2619-2630`). -/
theorem jsDiv_tableWitnessP_tableWitnessQ_le_QR :
    jsDiv tableWitnessP.toClosedSimplex tableWitnessQ.toClosedSimplex ≤
      jsDiv tableWitnessQ.toClosedSimplex tableWitnessR.toClosedSimplex := by
  have hcg := jsDiv_bernoulliComp_le_open (by omega : 2 ≤ 3) tableWitnessQ tableWitnessR
  have hbQ : bernoulliComp (tableWitnessQ.pos ⟨0, by omega⟩)
      (tableWitnessQ.lt_one (by omega) ⟨0, by omega⟩) =
      bernoulliComp (s := 7 / 10) (by norm_num) (by norm_num) := by ext j; fin_cases j <;> simp
  have hbR : bernoulliComp (tableWitnessR.pos ⟨0, by omega⟩)
      (tableWitnessR.lt_one (by omega) ⟨0, by omega⟩) =
      bernoulliComp (s := 9 / 10) (by norm_num) (by norm_num) := by ext j; fin_cases j <;> simp
  rw [hbQ, hbR, jsDiv_comm] at hcg
  have hpq : jsDiv tableWitnessP.toClosedSimplex tableWitnessQ.toClosedSimplex =
      jsDiv (bernoulliComp (s := 9 / 10) (by norm_num) (by norm_num)).toClosedSimplex
        (bernoulliComp (s := 7 / 10) (by norm_num) (by norm_num)).toClosedSimplex := by
    rw [tableWitnessP_eq_sinkEmbed, tableWitnessQ_eq_sinkEmbed, jsDiv_sinkEmbed_same_content]
  linarith

/-- Strict with-sink Jensen–Shannon ranking $\mathrm{JS}(p, r) < \mathrm{JS}(p, q)$. -/
theorem jsDiv_tableWitnessP_tableWitnessR_lt_PQ :
    jsDiv tableWitnessP.toClosedSimplex tableWitnessR.toClosedSimplex <
      jsDiv tableWitnessP.toClosedSimplex tableWitnessQ.toClosedSimplex :=
  lt_of_lt_of_le jsDiv_tableWitnessP_tableWitnessR_lt
    one_div_fifty_le_jsDiv_tableWitnessP_tableWitnessQ

/-- Strict with-sink Jensen–Shannon ranking $\mathrm{JS}(p, r) < \mathrm{JS}(q, r)$. -/
theorem jsDiv_tableWitnessP_tableWitnessR_lt_QR :
    jsDiv tableWitnessP.toClosedSimplex tableWitnessR.toClosedSimplex <
      jsDiv tableWitnessQ.toClosedSimplex tableWitnessR.toClosedSimplex :=
  lt_of_lt_of_le jsDiv_tableWitnessP_tableWitnessR_lt_PQ jsDiv_tableWitnessP_tableWitnessQ_le_QR

/-- Sink-dropped Jensen–Shannon ranking $\mathrm{JS}(p', q') < \mathrm{JS}(p', r')$. -/
theorem jsDiv_sinkDrop_tableWitnessPQ_lt_PR :
    jsDiv (sinkDrop (by omega) tableWitnessP).toClosedSimplex
        (sinkDrop (by omega) tableWitnessQ).toClosedSimplex <
      jsDiv (sinkDrop (by omega) tableWitnessP).toClosedSimplex
        (sinkDrop (by omega) tableWitnessR).toClosedSimplex := by
  rw [jsDiv_sinkDrop_tableWitnessP_tableWitnessQ]
  exact jsDiv_sinkDrop_tableWitnessP_tableWitnessR_pos

/-- Violation of subcompositional dominance for Jensen–Shannon divergence:
$\mathrm{JS}(p, r) < \mathrm{JS}(p', r')$ (`main.tex:130`). -/
theorem jsDiv_tableWitness_non_dominance :
    jsDiv tableWitnessP.toClosedSimplex tableWitnessR.toClosedSimplex <
      jsDiv (sinkDrop (by omega) tableWitnessP).toClosedSimplex
        (sinkDrop (by omega) tableWitnessR).toClosedSimplex := by
  rw [jsDiv_tableWitnessP_tableWitnessR, jsDiv_sinkDrop_tableWitnessP_tableWitnessR]
  linarith [Real.log_pos (show (1 : ℝ) < 8192 / 3125 by norm_num)]

/-! ### Sink-balance and Aitchison closed-form evaluations -/

private lemma geomMean_tableContentPos : geomMean tableContentPos.1 = 2 / 5 := by
  rw [geomMean_def, Fin.prod_univ_two, tableContentPos_zero, tableContentPos_one,
    show ((4 / 5 : ℝ) * (1 / 5)) = (2 / 5 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma geomMean_tableContentNeg : geomMean tableContentNeg.1 = 2 / 5 := by
  rw [geomMean_def, Fin.prod_univ_two, tableContentNeg_zero, tableContentNeg_one,
    show ((1 / 5 : ℝ) * (4 / 5)) = (2 / 5 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Exact sink balance $b(p) = \sqrt{2/3}\log(45/2)$ (`appendix.tex:828-829`). -/
theorem sinkBalance_tableWitnessP :
    sinkBalance (by omega) tableWitnessP = Real.sqrt (2 / 3) * Real.log (45 / 2) := by
  rw [tableWitnessP_eq_sinkEmbed, sinkBalance_sinkEmbed, geomMean_tableContentPos]; norm_num

/-- Exact sink balance $b(r) = \sqrt{2/3}\log(45/2)$ (`appendix.tex:828-829`). -/
theorem sinkBalance_tableWitnessR :
    sinkBalance (by omega) tableWitnessR = Real.sqrt (2 / 3) * Real.log (45 / 2) := by
  rw [tableWitnessR_eq_sinkEmbed, sinkBalance_sinkEmbed, permuteComp_swap_tableContentPos,
    geomMean_tableContentNeg]; norm_num

/-- Equality of sink balances $b(r) = b(p)$. -/
theorem sinkBalance_tableWitnessR_eq_P :
    sinkBalance (by omega) tableWitnessR = sinkBalance (by omega) tableWitnessP := by
  rw [sinkBalance_tableWitnessR, sinkBalance_tableWitnessP]

/-- Exact sink balance $b(q) = \sqrt{2/3}\log(35/6)$ (`appendix.tex:831-832`). -/
theorem sinkBalance_tableWitnessQ :
    sinkBalance (by omega) tableWitnessQ = Real.sqrt (2 / 3) * Real.log (35 / 6) := by
  rw [tableWitnessQ_eq_sinkEmbed, sinkBalance_sinkEmbed, geomMean_tableContentPos]; norm_num

/-- Content distance $d_A^\perp(p, q) = 0$ (`appendix.tex:837`). -/
theorem dAc_tableWitnessP_tableWitnessQ :
    dAc (by omega) tableWitnessP tableWitnessQ = 0 := by simp [dAc_def]

/-- Exact content distance $d_A(\pi_+, \pi_-) = \sqrt{2}\log 4$ (`appendix.tex:399, 843-850`). -/
theorem dA_tableContentPos_tableContentNeg :
    dA tableContentPos tableContentNeg = Real.sqrt 2 * Real.log 4 := by
  have hsq : dA tableContentPos tableContentNeg ^ 2 = (Real.sqrt 2 * Real.log 4) ^ 2 := by
    rw [dA_sq, Fin.sum_univ_two, clr_apply, clr_apply, clr_apply, clr_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, tableContentPos_zero, tableContentPos_one, tableContentNeg_zero,
      tableContentNeg_one, mul_pow, Real.sq_sqrt (by norm_num)]
    have hlog4 : Real.log 4 = Real.log (4 / 5) - Real.log (1 / 5) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [hlog4]; push_cast; ring
  have hrhs : 0 ≤ Real.sqrt 2 * Real.log 4 :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by norm_num))
  nlinarith [dA_nonneg tableContentPos tableContentNeg]

/-- Exact content distance $d_A^\perp(p, r) = \sqrt{2}\log 4$ (`appendix.tex:843-850`). -/
theorem dAc_tableWitnessP_tableWitnessR :
    dAc (by omega) tableWitnessP tableWitnessR = Real.sqrt 2 * Real.log 4 := by
  rw [dAc_def, sinkDrop_tableWitnessP, sinkDrop_tableWitnessR, dA_tableContentPos_tableContentNeg]

/-- Exact squared full Aitchison distance $d_A(p, q)^2 = \frac{2}{3}(\log(27/7))^2$
(`appendix.tex:838-839`). -/
theorem dA_sq_tableWitnessP_tableWitnessQ :
    dA tableWitnessP tableWitnessQ ^ 2 = (2 / 3) * (Real.log (27 / 7)) ^ 2 := by
  rw [dA_sq_eq_dAc_sq_add_balance_sq (by omega), dAc_tableWitnessP_tableWitnessQ,
    sinkBalance_tableWitnessP, sinkBalance_tableWitnessQ, ← mul_sub,
    ← Real.log_div (by norm_num) (by norm_num), show (45 / 2 : ℝ) / (35 / 6) = 27 / 7 by norm_num,
    mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Exact full Aitchison distance $d_A(p, q) = \sqrt{2/3}\log(27/7)$ (`appendix.tex:401`). -/
theorem dA_tableWitnessP_tableWitnessQ :
    dA tableWitnessP tableWitnessQ = Real.sqrt (2 / 3) * Real.log (27 / 7) := by
  have hsq : dA tableWitnessP tableWitnessQ ^ 2 =
      (Real.sqrt (2 / 3) * Real.log (27 / 7)) ^ 2 := by
    rw [dA_sq_tableWitnessP_tableWitnessQ, mul_pow, Real.sq_sqrt (by norm_num)]
  have hrhs : 0 ≤ Real.sqrt (2 / 3) * Real.log (27 / 7) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by norm_num))
  nlinarith [dA_nonneg tableWitnessP tableWitnessQ]

/-- Exact squared full Aitchison distance $d_A(p, r)^2 = 2(\log 4)^2$ (`appendix.tex:842-844`). -/
theorem dA_sq_tableWitnessP_tableWitnessR :
    dA tableWitnessP tableWitnessR ^ 2 = 2 * (Real.log 4) ^ 2 := by
  rw [dA_sq_eq_dAc_sq_add_balance_sq (by omega), dAc_tableWitnessP_tableWitnessR,
    sinkBalance_tableWitnessR_eq_P, sub_self, mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Exact full Aitchison distance $d_A(p, r) = \sqrt{2}\log 4$ (`appendix.tex:850`). -/
theorem dA_tableWitnessP_tableWitnessR :
    dA tableWitnessP tableWitnessR = Real.sqrt 2 * Real.log 4 := by
  have hsq : dA tableWitnessP tableWitnessR ^ 2 = (Real.sqrt 2 * Real.log 4) ^ 2 := by
    rw [dA_sq_tableWitnessP_tableWitnessR, mul_pow, Real.sq_sqrt (by norm_num)]
  have hrhs : 0 ≤ Real.sqrt 2 * Real.log 4 :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by norm_num))
  nlinarith [dA_nonneg tableWitnessP tableWitnessR]

/-- Full Aitchison distance ranks $q$ strictly closer to $p$ than $r$:
$d_A(p, q) < d_A(p, r)$ (`appendix.tex:405-408`). -/
theorem dA_tableWitnessP_tableWitnessQ_lt_PR :
    dA tableWitnessP tableWitnessQ < dA tableWitnessP tableWitnessR := by
  rw [dA_tableWitnessP_tableWitnessQ, dA_tableWitnessP_tableWitnessR]
  calc Real.sqrt (2 / 3) * Real.log (27 / 7)
      < Real.sqrt (2 / 3) * Real.log 4 :=
        mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num))
          (Real.sqrt_pos.mpr (by norm_num))
    _ < Real.sqrt 2 * Real.log 4 :=
        mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
          (Real.log_pos (by norm_num))

end Papers.arxiv_2608_14712

end
