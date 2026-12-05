module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Auditing
   Combinatorial Randomness from Finite Transcripts", arXiv:2606.22034 (v1),
   https://arxiv.org/abs/2606.22034v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Combinatorial Draw Space, Transcript Auditors, and the Sparse-Uniformity Scale

This module formalizes the combinatorial draw space $\Omega_{m,k}$, source probability laws on
$\Omega_{m,k}$ via Mathlib's `PMF`, product transcript measures via `Measure.pi`, probabilistic
total variation distance via `MeasureTheory.tvDist`, the pushforward bridge to
`ProbabilityTheory.uniformSubsetMeasure`, randomized and deterministic transcript auditors
(Definition 1), and the arbitrary-alternative sparse-uniformity radius (Definition 2) from
Sections 1 and 3 of Faruk Alpay and Levent Sarioglu, *"Auditing Combinatorial Randomness from
Finite Transcripts"* (`arXiv:2606.22034v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22034.DrawSpace`, `Papers.arxiv_2606_22034.IncidenceSpace`,
  `Papers.arxiv_2606_22034.drawSpaceEquivIncidence`, `Papers.arxiv_2606_22034.incidenceVec`:
  combinatorial draw space $\Omega_{m,k} = \{S \subseteq \{0, \dots, m - 1\} : |S| = k\}$,
  binary incidence representation $\{x \in \{0, 1\}^m : \|x\|_1 = k\}$, and real incidence vector.
* `Papers.arxiv_2606_22034.card_drawSpace`,
  `Papers.arxiv_2606_22034.card_drawSpace_euromillions_main`,
  `Papers.arxiv_2606_22034.card_drawSpace_lotto_6_49`,
  `Papers.arxiv_2606_22034.card_drawSpace_lotto_6_54`,
  `Papers.arxiv_2606_22034.card_drawSpace_lotto_6_90`: exact support size
  $|\Omega_{m,k}| = \binom{m}{k}$ and benchmark lottery support sizes.
* `Papers.arxiv_2606_22034.uniformDrawLaw`,
  `Papers.arxiv_2606_22034.map_subtypeVal_uniformDrawLaw`,
  `Papers.arxiv_2606_22034.transcriptMeasure`, `Papers.arxiv_2606_22034.drawTvDist`:
  uniform draw law $U \in \mathrm{PMF}(\Omega_{m,k})$, pushforward equality with
  `ProbabilityTheory.uniformSubsetMeasure`, product transcript measure $P^n$ via `Measure.pi`,
  and total variation distance $\mathrm{TV}(P, Q) = \frac{1}{2} \|P - Q\|_{\mathrm{TV}}$.
* `Papers.arxiv_2606_22034.TranscriptAuditor`, `Papers.arxiv_2606_22034.rejectionProb`,
  `Papers.arxiv_2606_22034.IsLevelAuditor`, `Papers.arxiv_2606_22034.auditAdvantage`:
  Definition 1 (randomized and deterministic transcript auditors, level-$\alpha$ control, and
  audit advantage $\mathrm{Adv}_A(P) = \Pr_{P^n}(A = 1) - \Pr_{U^n}(A = 1)$).
* `Papers.arxiv_2606_22034.arbAltRadius`, `Papers.arxiv_2606_22034.mul_arbAltRadius_sq`:
  Definition 2 (sparse-uniformity scale $\varepsilon_{\mathrm{arb}}(m, k, n) = (\sqrt{N}/n)^{1/2}$
  with $N = \binom{m}{k}$).

## Source correspondence

* `main.tex` (`arXiv:2606.22034v1`):
  * Section 1, display lines 74–80: `DrawSpace`, `IncidenceSpace`, `drawSpaceEquivIncidence`,
    `card_drawSpace`, `card_drawSpace_euromillions_main`, `card_drawSpace_lotto_6_90`.
  * Section 3, Definition 1 (lines 155–164): `TranscriptAuditor`, `rejectionProb`,
    `IsLevelAuditor`, `auditAdvantage`.
  * Section 3, Definition 2 (lines 166–174): `arbAltRadius`, `arbAltRadius_sq`,
    `mul_arbAltRadius_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22034

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### 1. Combinatorial draw space $\Omega_{m,k}$ and binary incidence representation -/

/-- The combinatorial draw space $\Omega_{m,k}$ of $k$-element draws without replacement from an
$m$-element label universe `Fin m`. -/
abbrev DrawSpace (m k : ℕ) : Type :=
  { S : Finset (Fin m) // S.card = k }

/-- The binary incidence-vector representation $\{x \in \{0, 1\}^m : \|x\|_1 = k\}$ of
$\Omega_{m,k}$. -/
abbrev IncidenceSpace (m k : ℕ) : Type :=
  { x : Fin m → Fin 2 // (∑ i : Fin m, (x i).val) = k }

/-- An $n$-draw transcript $\omega = (\omega_0, \dots, \omega_{n-1}) \in \Omega_{m,k}^n$. -/
abbrev Transcript (m k n : ℕ) : Type :=
  Fin n → DrawSpace m k

/-- Map a $k$-subset draw $S \in \Omega_{m,k}$ to its binary incidence vector in
$\{0, 1\}^m$ of Hamming weight $k$. -/
def drawToIncidence {m k : ℕ} (S : DrawSpace m k) : IncidenceSpace m k :=
  ⟨fun i ↦ if i ∈ S.1 then ⟨1, by decide⟩ else ⟨0, by decide⟩, by
    have hsum : (∑ i : Fin m, (if i ∈ S.1 then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩).val) =
        ∑ i : Fin m, if i ∈ S.1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id, S.2]⟩

/-- Map a binary incidence vector $x \in \{0, 1\}^m$ of Hamming weight $k$ to its support
$k$-subset in $\Omega_{m,k}$. -/
def incidenceToDraw {m k : ℕ} (x : IncidenceSpace m k) : DrawSpace m k :=
  ⟨Finset.univ.filter (fun i : Fin m ↦ (x.1 i).val = 1), by
    rw [Finset.card_filter]
    have hsum : (∑ i : Fin m, if (x.1 i).val = 1 then 1 else 0) =
        ∑ i : Fin m, (x.1 i).val := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := (x.1 i).isLt
      by_cases h1 : (x.1 i).val = 1
      · simp [h1]
      · simp [h1]; omega
    rw [hsum, x.2]⟩

/-- Canonical bijection between the $k$-subset representation `DrawSpace m k` and the binary
incidence representation `IncidenceSpace m k`. -/
def drawSpaceEquivIncidence (m k : ℕ) : DrawSpace m k ≃ IncidenceSpace m k where
  toFun := drawToIncidence
  invFun := incidenceToDraw
  left_inv S := by
    ext i
    by_cases hi : i ∈ S.1 <;> simp [drawToIncidence, incidenceToDraw, hi]
  right_inv x := by
    ext i
    dsimp [drawToIncidence, incidenceToDraw]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi := (x.1 i).isLt
    by_cases h1 : (x.1 i).val = 1
    · simp [h1]
    · simp [h1]; omega

/-- Real incidence vector $x(S) \in \{0, 1\}^m \subset \mathbb{R}^m$ of a draw $S \in \Omega_{m,k}$,
with $i$-th coordinate $1$ if $i \in S$ and $0$ otherwise. -/
def incidenceVec {m k : ℕ} (S : DrawSpace m k) (i : Fin m) : ℝ :=
  if i ∈ S.1 then 1 else 0

/-- Definitional unfolding of `incidenceVec`. -/
theorem incidenceVec_def {m k : ℕ} (S : DrawSpace m k) (i : Fin m) :
    incidenceVec S i = if i ∈ S.1 then 1 else 0 := by rfl

/-- Each coordinate of `incidenceVec S` lies in $[0, 1]$. -/
theorem incidenceVec_mem_Icc {m k : ℕ} (S : DrawSpace m k) (i : Fin m) :
    incidenceVec S i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [incidenceVec_def]
  split_ifs <;> constructor <;> norm_num

/-- Each coordinate of `incidenceVec S` is idempotent. -/
@[simp, grind =]
theorem incidenceVec_mul_self {m k : ℕ} (S : DrawSpace m k) (i : Fin m) :
    incidenceVec S i * incidenceVec S i = incidenceVec S i := by
  rw [incidenceVec_def]; split_ifs <;> ring

/-- The coordinates of `incidenceVec S` sum to $k$. -/
@[simp, grind =]
theorem sum_incidenceVec {m k : ℕ} (S : DrawSpace m k) :
    ∑ i : Fin m, incidenceVec S i = (k : ℝ) := by
  simp only [incidenceVec_def, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    S.2]

/-- Canonical equivalence between `DrawSpace m k` and
`(Finset.univ : Finset (Fin m)).powersetCard k`. -/
def drawSpaceEquivPowersetCard (m k : ℕ) :
    DrawSpace m k ≃ ((Finset.univ : Finset (Fin m)).powersetCard k) where
  toFun S := ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S.1, S.2⟩⟩
  invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The support size of the combinatorial draw space $\Omega_{m,k}$ is
$|\Omega_{m,k}| = \binom{m}{k}$. -/
theorem card_drawSpace (m k : ℕ) : Fintype.card (DrawSpace m k) = Nat.choose m k := by
  rw [Fintype.card_congr (drawSpaceEquivPowersetCard m k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The binary incidence space $\{x \in \{0, 1\}^m : \|x\|_1 = k\}$ has cardinality
$\binom{m}{k}$. -/
theorem card_incidenceSpace (m k : ℕ) : Fintype.card (IncidenceSpace m k) = Nat.choose m k := by
  rw [← Fintype.card_congr (drawSpaceEquivIncidence m k), card_drawSpace]

/-- The draw space $\Omega_{m,k}$ is nonempty if and only if $k \le m$. -/
theorem nonempty_drawSpace_iff {m k : ℕ} : Nonempty (DrawSpace m k) ↔ k ≤ m := by
  rw [← Fintype.card_pos_iff, card_drawSpace]
  refine ⟨fun h ↦ ?_, Nat.choose_pos⟩
  by_contra hlt
  exact absurd (Nat.choose_eq_zero_of_lt (not_le.mp hlt)) h.ne'

/-- When $k \le m$, `DrawSpace m k` is nonempty. -/
theorem nonempty_drawSpace {m k : ℕ} (hkm : k ≤ m) : Nonempty (DrawSpace m k) :=
  nonempty_drawSpace_iff.mpr hkm

/-- Support size of the EuroMillions main-number draw format ($5/50$):
$|\Omega_{50,5}| = \binom{50}{5} = 2{,}118{,}760$. -/
theorem card_drawSpace_euromillions_main : Fintype.card (DrawSpace 50 5) = 2118760 := by
  rw [card_drawSpace]; decide

/-- Support size of the $6/49$ lottery draw format:
$|\Omega_{49,6}| = \binom{49}{6} = 13{,}983{,}816$. -/
theorem card_drawSpace_lotto_6_49 : Fintype.card (DrawSpace 49 6) = 13983816 := by
  rw [card_drawSpace]; decide

/-- Support size of the $6/54$ lottery draw format:
$|\Omega_{54,6}| = \binom{54}{6} = 25{,}827{,}165$. -/
theorem card_drawSpace_lotto_6_54 : Fintype.card (DrawSpace 54 6) = 25827165 := by
  rw [card_drawSpace]; decide

/-- Support size of the $6/90$ lottery draw format:
$|\Omega_{90,6}| = \binom{90}{6} = 622{,}614{,}630$. -/
theorem card_drawSpace_lotto_6_90 : Fintype.card (DrawSpace 90 6) = 622614630 := by
  rw [card_drawSpace]; decide

/-! ### 2. Canonical `PMF` draw laws, uniform law, and product transcript measures -/

/-- Construct a `PMF (DrawSpace m k)` from a nonnegative real mass function summing to $1$. -/
noncomputable def pmfOfReal {m k : ℕ} (p : DrawSpace m k → ℝ) (h0 : ∀ S, 0 ≤ p S)
    (h1 : ∑ S : DrawSpace m k, p S = 1) : PMF (DrawSpace m k) :=
  PMF.ofFintype (fun S ↦ ENNReal.ofReal (p S)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ h0 S), h1, ENNReal.ofReal_one])

@[simp, grind =]
theorem pmfOfReal_apply {m k : ℕ} (p : DrawSpace m k → ℝ) (h0 : ∀ S, 0 ≤ p S)
    (h1 : ∑ S : DrawSpace m k, p S = 1) (S : DrawSpace m k) :
    pmfOfReal p h0 h1 S = ENNReal.ofReal (p S) :=
  PMF.ofFintype_apply _ S

theorem pmfOfReal_apply_toReal {m k : ℕ} (p : DrawSpace m k → ℝ) (h0 : ∀ S, 0 ≤ p S)
    (h1 : ∑ S : DrawSpace m k, p S = 1) (S : DrawSpace m k) :
    (pmfOfReal p h0 h1 S).toReal = p S := by
  rw [pmfOfReal_apply, ENNReal.toReal_ofReal (h0 S)]

/-- Any probability mass function on $\Omega_{m,k}$ witnesses $k \le m$. -/
theorem pmf_le_of_exists {m k : ℕ} (P : PMF (DrawSpace m k)) : k ≤ m :=
  nonempty_drawSpace_iff.mp ⟨P.support_nonempty.some⟩

/-- Real probability masses of `P : PMF (DrawSpace m k)` sum to $1$. -/
@[simp]
theorem sum_pmf_toReal {m k : ℕ} (P : PMF (DrawSpace m k)) :
    ∑ S : DrawSpace m k, (P S).toReal = 1 := by
  have htsum : ∑ S : DrawSpace m k, P S = 1 := by
    simpa [tsum_fintype] using P.tsum_coe
  rw [← ENNReal.toReal_sum (fun S _ ↦ P.apply_ne_top S), htsum, ENNReal.toReal_one]

/-- Every real probability mass `(P S).toReal` is at most $1$. -/
theorem pmf_toReal_le_one {m k : ℕ} (P : PMF (DrawSpace m k)) (S : DrawSpace m k) :
    (P S).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one S)

/-- Real singleton mass of `P.toMeasure` equals `(P S).toReal`. -/
@[simp, grind =]
theorem pmf_toMeasure_real_singleton {m k : ℕ} (P : PMF (DrawSpace m k)) (S : DrawSpace m k) :
    P.toMeasure.real {S} = (P S).toReal := by
  rw [Measure.real, P.toMeasure_apply_singleton S (DiscreteMeasurableSpace.forall_measurableSet _)]

/-- Real event probability under `P.toMeasure` expressed as a finite sum over `DrawSpace m k`. -/
theorem pmf_toMeasure_real_eq_sum {m k : ℕ} (P : PMF (DrawSpace m k)) (E : Set (DrawSpace m k)) :
    P.toMeasure.real E =
      (by classical exact ∑ S ∈ Finset.univ.filter (· ∈ E), (P S).toReal) := by
  classical
  rw [Measure.real, P.toMeasure_apply_fintype E,
    ENNReal.toReal_sum (fun S _ ↦ by
      by_cases hS : S ∈ E <;> simp [hS, P.apply_ne_top S]),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S ∈ E <;> simp [hS]

/-- Integration against `P.toMeasure` expands as the finite sum
$\sum_{S \in \Omega_{m,k}} P(S) f(S)$. -/
theorem integral_pmf_toMeasure {m k : ℕ} (P : PMF (DrawSpace m k)) (f : DrawSpace m k → ℝ) :
    ∫ S, f S ∂P.toMeasure = ∑ S : DrawSpace m k, (P S).toReal * f S := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pmf_toMeasure_real_singleton, smul_eq_mul]

/-- The exact uniform law $U \in \mathrm{PMF}(\Omega_{m,k})$ ($k \le m$), assigning probability
$\binom{m}{k}^{-1}$ to every $k$-element draw. -/
noncomputable def uniformDrawLaw (m k : ℕ) (hkm : k ≤ m) : PMF (DrawSpace m k) :=
  pmfOfReal (fun _ ↦ (Nat.choose m k : ℝ)⁻¹) (fun _ ↦ by positivity) (by
    rw [Finset.sum_const, Finset.card_univ, card_drawSpace, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne')])

theorem uniformDrawLaw_apply_toReal {m k : ℕ} (hkm : k ≤ m) (S : DrawSpace m k) :
    (uniformDrawLaw m k hkm S).toReal = (Nat.choose m k : ℝ)⁻¹ :=
  pmfOfReal_apply_toReal _ _ _ S

@[simp, grind =]
theorem uniformDrawLaw_apply {m k : ℕ} (hkm : k ≤ m) (S : DrawSpace m k) :
    uniformDrawLaw m k hkm S = ENNReal.ofReal ((Nat.choose m k : ℝ)⁻¹) :=
  pmfOfReal_apply _ _ _ S

/-- Pushforward bridge to `ProbabilityTheory.uniformSubsetMeasure`: pushing
`(uniformDrawLaw m k hkm).toMeasure` forward along `Subtype.val : DrawSpace m k → Finset (Fin m)`
recovers the canonical uniform $k$-subset measure on `Fin m`. -/
theorem map_subtypeVal_uniformDrawLaw {m k : ℕ} (hkm : k ≤ m) :
    (uniformDrawLaw m k hkm).toMeasure.map Subtype.val =
      ProbabilityTheory.uniformSubsetMeasure (Fin m) k := by
  classical
  ext s hs
  let t : Finset (Finset (Fin m)) := s.toFinset
  have hts : (t : Set (Finset (Fin m))) = s := Set.coe_toFinset s
  rw [Measure.map_apply Measurable.of_discrete hs, ProbabilityTheory.uniformSubsetMeasure_def,
    ← hts, ProbabilityTheory.uniformOn_apply_finset,
    (uniformDrawLaw m k hkm).toMeasure_apply_fintype]
  have hcard_bij :
      (Finset.univ.filter (fun S : DrawSpace m k ↦ S.1 ∈ (t : Set (Finset (Fin m))))).card =
      (((Finset.univ : Finset (Fin m)).powersetCard k) ∩ t).card := by
    refine Finset.card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hS
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S.1, S.2⟩, hS⟩
    · intro S₁ _ S₂ _ h; exact Subtype.ext h
    · intro A hA
      rcases Finset.mem_inter.mp hA with ⟨hApow, hAt⟩
      exact ⟨⟨A, (Finset.mem_powersetCard.mp hApow).2⟩, by simp [hAt], rfl⟩
  have hinv : ENNReal.ofReal ((Nat.choose m k : ℝ)⁻¹) = ((Nat.choose m k : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hkm)), ENNReal.ofReal_natCast]
  have hpow : ((Finset.univ : Finset (Fin m)).powersetCard k).card = Nat.choose m k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← hcard_bij, div_eq_mul_inv]
  simp only [Set.indicator, Set.mem_preimage, uniformDrawLaw_apply, hinv, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

/-- Canonical product probability measure $P^n = \bigotimes_{i=0}^{n-1} P$ on the $n$-draw
transcript space `Transcript m k n = Fin n → DrawSpace m k`. -/
noncomputable def transcriptMeasure {m k : ℕ} (P : PMF (DrawSpace m k)) (n : ℕ) :
    Measure (Transcript m k n) :=
  Measure.pi (fun _ : Fin n ↦ P.toMeasure)

/-- Definitional unfolding of `transcriptMeasure`. -/
theorem transcriptMeasure_def {m k : ℕ} (P : PMF (DrawSpace m k)) (n : ℕ) :
    transcriptMeasure P n = Measure.pi (fun _ : Fin n ↦ P.toMeasure) := by rfl

/-- `transcriptMeasure P n` is a probability measure on `Transcript m k n`. -/
instance instIsProbabilityMeasureTranscriptMeasure {m k : ℕ} (P : PMF (DrawSpace m k)) (n : ℕ) :
    IsProbabilityMeasure (transcriptMeasure P n) := by
  rw [transcriptMeasure_def]
  infer_instance

/-- Real singleton mass of `transcriptMeasure P n` equals $\prod_{i=0}^{n-1} P(\omega_i)$. -/
@[simp, grind =]
theorem transcriptMeasure_real_singleton {m k n : ℕ} (P : PMF (DrawSpace m k))
    (ω : Transcript m k n) :
    (transcriptMeasure P n).real {ω} = ∏ i : Fin n, (P (ω i)).toReal := by
  have hsing : ({ω} : Set (Transcript m k n)) = Set.univ.pi (fun i : Fin n ↦ {ω i}) := by
    ext ω'; simp [funext_iff]
  rw [transcriptMeasure_def, Measure.real, hsing, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [P.toMeasure_apply_singleton (ω i) (DiscreteMeasurableSpace.forall_measurableSet _)]

/-- Singleton weights of `transcriptMeasure P n` sum to $1$. -/
@[simp]
theorem sum_transcriptWeight_toReal {m k n : ℕ} (P : PMF (DrawSpace m k)) :
    ∑ ω : Transcript m k n, ∏ i : Fin n, (P (ω i)).toReal = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (S : DrawSpace m k) ↦ (P S).toReal)]
  simp [sum_pmf_toReal]

/-- Integration against `transcriptMeasure P n` expands as the finite sum over transcripts. -/
theorem integral_transcriptMeasure {m k n : ℕ} (P : PMF (DrawSpace m k))
    (g : Transcript m k n → ℝ) :
    ∫ ω, g ω ∂(transcriptMeasure P n) =
      ∑ ω : Transcript m k n, (∏ i : Fin n, (P (ω i)).toReal) * g ω := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [transcriptMeasure_real_singleton, smul_eq_mul]

/-- Real event probability under `transcriptMeasure P n` expressed as a finite sum. -/
theorem transcriptMeasure_real_eq_sum {m k n : ℕ} (P : PMF (DrawSpace m k))
    (E : Set (Transcript m k n)) :
    (transcriptMeasure P n).real E =
      (by classical exact ∑ ω ∈ Finset.univ.filter (· ∈ E), ∏ i : Fin n, (P (ω i)).toReal) := by
  classical
  have h1 : (transcriptMeasure P n).real E =
      ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂(transcriptMeasure P n) := by
    rw [integral_indicator (DiscreteMeasurableSpace.forall_measurableSet E), setIntegral_const,
      smul_eq_mul, mul_one]
  rw [h1, integral_transcriptMeasure, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ E <;> simp [hω]

/-- Factorization of expectation under `transcriptMeasure P n` for product functionals across the
$n$ independent transcript coordinates. -/
theorem integral_transcriptMeasure_prod {m k n : ℕ} (P : PMF (DrawSpace m k))
    (f : Fin n → DrawSpace m k → ℝ) :
    ∫ ω, (∏ t : Fin n, f t (ω t)) ∂(transcriptMeasure P n) =
      ∏ t : Fin n, ∫ S, f t S ∂P.toMeasure := by
  simp only [integral_transcriptMeasure, integral_pmf_toMeasure, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t S ↦ (P S).toReal * f t S)).symm

/-- Single-coordinate expectation under `transcriptMeasure P n`. -/
theorem integral_transcriptMeasure_eval {m k n : ℕ} (P : PMF (DrawSpace m k)) (t₀ : Fin n)
    (g : DrawSpace m k → ℝ) :
    ∫ ω, g (ω t₀) ∂(transcriptMeasure P n) = ∫ S, g S ∂P.toMeasure := by
  let f : Fin n → DrawSpace m k → ℝ := fun t S ↦ if t = t₀ then g S else 1
  have hprod : ∀ ω : Transcript m k n,
      g (ω t₀) = ∏ t : Fin n, f t (ω t) := fun ω ↦ by
    dsimp [f]
    rw [Finset.prod_ite_eq' Finset.univ t₀ (fun t ↦ g (ω t))]
    simp
  simp_rw [hprod, integral_transcriptMeasure_prod]
  have hfac : ∀ t : Fin n,
      (∫ S, f t S ∂P.toMeasure) = if t = t₀ then ∫ S, g S ∂P.toMeasure else 1 := fun t ↦ by
    dsimp [f]; split_ifs <;> simp
  simp_rw [hfac]
  rw [Finset.prod_ite_eq' Finset.univ t₀ (fun _ ↦ ∫ S, g S ∂P.toMeasure)]
  simp

/-- Uncorrelatedness of observables at distinct transcript indices $t_1 \ne t_2$ under $P^n$. -/
theorem integral_transcriptMeasure_mul_eval_of_ne {m k n : ℕ} (P : PMF (DrawSpace m k))
    {t₁ t₂ : Fin n} (hne : t₁ ≠ t₂) (g₁ g₂ : DrawSpace m k → ℝ) :
    ∫ ω, g₁ (ω t₁) * g₂ (ω t₂) ∂(transcriptMeasure P n) =
      (∫ S, g₁ S ∂P.toMeasure) * (∫ S, g₂ S ∂P.toMeasure) := by
  let f : Fin n → DrawSpace m k → ℝ :=
    fun t S ↦ if t = t₁ then g₁ S else if t = t₂ then g₂ S else 1
  have hprod_eval : ∀ ω : Transcript m k n,
      g₁ (ω t₁) * g₂ (ω t₂) = ∏ t : Fin n, f t (ω t) := fun ω ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁)]
    have ht₂ : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase t₁) _ ht₂]
    have hrest : ∏ t ∈ (Finset.univ.erase t₁).erase t₂, f t (ω t) = 1 :=
      Finset.prod_eq_one fun t ht ↦ by
        have h2 : t ≠ t₂ := (Finset.mem_erase.mp ht).1
        have h1 : t ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [f, h1, h2]
    rw [hrest, mul_one]; simp [f, hne.symm]
  simp_rw [hprod_eval, integral_transcriptMeasure_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁)]
  have ht₂ : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase t₁) _ ht₂]
  have hrest : ∏ t ∈ (Finset.univ.erase t₁).erase t₂, ∫ S, f t S ∂P.toMeasure = 1 :=
    Finset.prod_eq_one fun t ht ↦ by
      have h2 : t ≠ t₂ := (Finset.mem_erase.mp ht).1
      have h1 : t ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp [f, h1, h2]
  rw [hrest, mul_one]; simp [f, hne.symm]

/-- Three-coordinate factorization under $P^n$ for pairwise distinct time indices. -/
theorem integral_transcriptMeasure_mul_mul_eval_of_ne {m k n : ℕ} (P : PMF (DrawSpace m k))
    {t₁ t₂ t₃ : Fin n} (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃)
    (g₁ g₂ g₃ : DrawSpace m k → ℝ) :
    ∫ ω, g₁ (ω t₁) * g₂ (ω t₂) * g₃ (ω t₃) ∂(transcriptMeasure P n) =
      (∫ S, g₁ S ∂P.toMeasure) * (∫ S, g₂ S ∂P.toMeasure) * (∫ S, g₃ S ∂P.toMeasure) := by
  let f : Fin n → DrawSpace m k → ℝ :=
    fun t S ↦ if t = t₁ then g₁ S else if t = t₂ then g₂ S else if t = t₃ then g₃ S else 1
  have ht₂ : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨h₁₂.symm, Finset.mem_univ t₂⟩
  have ht₃ : t₃ ∈ (Finset.univ.erase t₁).erase t₂ :=
    Finset.mem_erase.mpr ⟨h₂₃.symm, Finset.mem_erase.mpr ⟨h₁₃.symm, Finset.mem_univ t₃⟩⟩
  have hprod_eval : ∀ ω : Transcript m k n,
      g₁ (ω t₁) * g₂ (ω t₂) * g₃ (ω t₃) = ∏ t : Fin n, f t (ω t) := fun ω ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
      ← Finset.mul_prod_erase _ _ ht₂, ← Finset.mul_prod_erase _ _ ht₃]
    have hrest : ∏ t ∈ ((Finset.univ.erase t₁).erase t₂).erase t₃, f t (ω t) = 1 :=
      Finset.prod_eq_one fun t ht ↦ by
        have h3 : t ≠ t₃ := (Finset.mem_erase.mp ht).1
        have h2 : t ≠ t₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        have h1 : t ≠ t₁ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
        simp [f, h1, h2, h3]
    rw [hrest, mul_one]; simp [f, h₁₂.symm, h₁₃.symm, h₂₃.symm, mul_assoc]
  simp_rw [hprod_eval, integral_transcriptMeasure_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
    ← Finset.mul_prod_erase _ _ ht₂, ← Finset.mul_prod_erase _ _ ht₃]
  have hrest :
      ∏ t ∈ ((Finset.univ.erase t₁).erase t₂).erase t₃, ∫ S, f t S ∂P.toMeasure = 1 :=
    Finset.prod_eq_one fun t ht ↦ by
      have h3 : t ≠ t₃ := (Finset.mem_erase.mp ht).1
      have h2 : t ≠ t₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have h1 : t ≠ t₁ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
      simp [f, h1, h2, h3]
  rw [hrest, mul_one]; simp [f, h₁₂.symm, h₁₃.symm, h₂₃.symm, mul_assoc]

/-- Linearity of `∫ · ∂(transcriptMeasure P n)` over finite sums. -/
theorem integral_transcriptMeasure_sum {m k n : ℕ} {ι : Type*} (P : PMF (DrawSpace m k))
    (s : Finset ι) (f : ι → Transcript m k n → ℝ) :
    ∫ ω, (∑ a ∈ s, f a ω) ∂(transcriptMeasure P n) =
      ∑ a ∈ s, ∫ ω, f a ω ∂(transcriptMeasure P n) := by
  simp only [integral_transcriptMeasure, Finset.mul_sum]
  exact Finset.sum_comm

/-- Two-coordinate joint expectation under `transcriptMeasure P n` for distinct indices
$t_1 \ne t_2$. -/
theorem integral_transcriptMeasure_pair_eval_of_ne {m k n : ℕ} (P : PMF (DrawSpace m k))
    {t₁ t₂ : Fin n} (hne : t₁ ≠ t₂) (h : DrawSpace m k → DrawSpace m k → ℝ) :
    ∫ ω, h (ω t₁) (ω t₂) ∂(transcriptMeasure P n) =
      ∫ S₁, (∫ S₂, h S₁ S₂ ∂P.toMeasure) ∂P.toMeasure := by
  have hdecomp : (fun ω : Transcript m k n ↦ h (ω t₁) (ω t₂)) =
      fun ω ↦ ∑ S₁ : DrawSpace m k, ∑ S₂ : DrawSpace m k,
        h S₁ S₂ * ((if ω t₁ = S₁ then (1 : ℝ) else 0) *
          (if ω t₂ = S₂ then (1 : ℝ) else 0)) := by
    ext ω
    rw [Finset.sum_eq_single (ω t₁)]
    · rw [Finset.sum_eq_single (ω t₂)]
      · simp
      · intro S₂ _ hS₂; simp [hS₂.symm]
      · simp
    · intro S₁ _ hS₁; simp [hS₁.symm]
    · simp
  rw [hdecomp, integral_transcriptMeasure_sum P Finset.univ]
  simp_rw [integral_transcriptMeasure_sum P Finset.univ, integral_const_mul, integral_pmf_toMeasure]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
  have hmul := integral_transcriptMeasure_mul_eval_of_ne P hne
    (fun S ↦ if S = S₁ then (1 : ℝ) else 0) (fun S ↦ if S = S₂ then (1 : ℝ) else 0)
  rw [hmul, integral_pmf_toMeasure, integral_pmf_toMeasure]
  have h1 : (∑ S : DrawSpace m k, (P S).toReal * if S = S₁ then (1 : ℝ) else 0) =
      (P S₁).toReal := by
    rw [Finset.sum_eq_single S₁]
    · simp
    · intro S _ hS; simp [hS]
    · simp
  have h2 : (∑ S : DrawSpace m k, (P S).toReal * if S = S₂ then (1 : ℝ) else 0) =
      (P S₂).toReal := by
    rw [Finset.sum_eq_single S₂]
    · simp
    · intro S _ hS; simp [hS]
    · simp
  rw [h1, h2]
  ring

/-! ### 3. Total variation distance via Mathlib's `MeasureTheory.tvDist` -/

/-- Probabilistic total variation distance
$\mathrm{TV}(P, Q) = \frac{1}{2} \|P - Q\|_{\mathrm{TV}} = \frac{1}{2} \sum_{S \in \Omega_{m,k}}
|P(S) - Q(S)| \in [0, 1]$ between two probability laws on $\Omega_{m,k}$, defined directly via
Mathlib's canonical `MeasureTheory.tvDist`. -/
noncomputable def drawTvDist {m k : ℕ} (P Q : PMF (DrawSpace m k)) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist P.toMeasure Q.toMeasure

/-- Definitional unfolding of `drawTvDist`. -/
theorem drawTvDist_def {m k : ℕ} (P Q : PMF (DrawSpace m k)) :
    drawTvDist P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist P.toMeasure Q.toMeasure := by rfl

/-- Exact $\ell^1$ evaluation of Mathlib's `MeasureTheory.tvDist` on finite `PMF` measures:
`MeasureTheory.tvDist P.toMeasure Q.toMeasure = ∑ S, |(P S).toReal - (Q S).toReal|`. -/
theorem measureTheory_tvDist_pmf {m k : ℕ} (P Q : PMF (DrawSpace m k)) :
    MeasureTheory.tvDist P.toMeasure Q.toMeasure =
      ∑ S : DrawSpace m k, |(P S).toReal - (Q S).toReal| := by
  classical
  let s : Set (DrawSpace m k) := { S | P S ≤ Q S }
  have hHahn : IsHahnDecomposition P.toMeasure Q.toMeasure s := by
    refine ⟨DiscreteMeasurableSpace.forall_measurableSet s, ?_, ?_⟩
    · refine Measure.le_iff.mpr fun t ht ↦ ?_
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        P.toMeasure_apply_fintype, Q.toMeasure_apply_fintype]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hSt : S ∈ t ∩ s
      · simp only [Set.indicator_of_mem hSt]; exact hSt.2
      · simp [hSt]
    · refine Measure.le_iff.mpr fun t ht ↦ ?_
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        P.toMeasure_apply_fintype, Q.toMeasure_apply_fintype]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hSt : S ∈ t ∩ sᶜ
      · simp only [Set.indicator_of_mem hSt]
        exact le_of_not_ge hSt.2
      · simp [hSt]
  have hreal : ∀ (R : PMF (DrawSpace m k)) (E : Set (DrawSpace m k)),
      R.toMeasure.real E = ∑ S : DrawSpace m k, if S ∈ E then (R S).toReal else 0 := fun R E ↦ by
    rw [pmf_toMeasure_real_eq_sum, Finset.sum_filter]
  rw [hHahn.tvDist_eq, hreal Q s, hreal P s, hreal P sᶜ, hreal Q sᶜ,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S ∈ s
  · have hle : (P S).toReal ≤ (Q S).toReal := ENNReal.toReal_mono (Q.apply_ne_top S) hS
    have hnot : S ∉ sᶜ := by simp [hS]
    simp only [hS, hnot, ↓reduceIte, sub_self, add_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  · have hge : (Q S).toReal ≤ (P S).toReal :=
      ENNReal.toReal_mono (P.apply_ne_top S) (le_of_not_ge hS)
    have hmem : S ∈ sᶜ := hS
    simp only [hS, hmem, ↓reduceIte, sub_self, zero_add]
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]

/-- Exact $\frac{1}{2} \ell^1$ evaluation of `drawTvDist`. -/
theorem drawTvDist_eq_half_sum_abs {m k : ℕ} (P Q : PMF (DrawSpace m k)) :
    drawTvDist P Q = (1 / 2 : ℝ) * ∑ S : DrawSpace m k, |(P S).toReal - (Q S).toReal| := by
  rw [drawTvDist_def, measureTheory_tvDist_pmf]

@[simp, grind =]
theorem drawTvDist_self {m k : ℕ} (P : PMF (DrawSpace m k)) : drawTvDist P P = 0 := by
  rw [drawTvDist_def, MeasureTheory.tvDist_self, mul_zero]

theorem drawTvDist_comm {m k : ℕ} (P Q : PMF (DrawSpace m k)) :
    drawTvDist P Q = drawTvDist Q P := by
  rw [drawTvDist_def, drawTvDist_def, MeasureTheory.tvDist_comm]

theorem drawTvDist_nonneg {m k : ℕ} (P Q : PMF (DrawSpace m k)) : 0 ≤ drawTvDist P Q :=
  mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg

theorem drawTvDist_triangle {m k : ℕ} (P Q R : PMF (DrawSpace m k)) :
    drawTvDist P R ≤ drawTvDist P Q + drawTvDist Q R := by
  rw [drawTvDist_def, drawTvDist_def, drawTvDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (MeasureTheory.tvDist_triangle _ _ _) (by norm_num)

theorem drawTvDist_le_one {m k : ℕ} (P Q : PMF (DrawSpace m k)) : drawTvDist P Q ≤ 1 := by
  rw [drawTvDist_def]
  have h := MeasureTheory.tvDist_le_add (μ := P.toMeasure) (ν := Q.toMeasure)
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one] at h
  linarith

theorem drawTvDist_eq_zero_iff {m k : ℕ} (P Q : PMF (DrawSpace m k)) :
    drawTvDist P Q = 0 ↔ P = Q := by
  rw [drawTvDist_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    MeasureTheory.tvDist_eq_zero_iff, PMF.toMeasure_inj]

/-! ### 4. Definition 1: Transcript auditors, level $\alpha$, and audit advantage -/

/-- **Definition 1 (Transcript auditor)**: A (possibly randomized) transcript auditor on
$\Omega_{m,k}^n$ is identified with its rejection-probability map $A : \Omega_{m,k}^n \to [0, 1]$,
where $A(\omega)$ denotes the probability of rejecting the null on transcript $\omega$ (and
deterministic auditors take values in $\{0, 1\}$). -/
@[ext]
structure TranscriptAuditor (m k n : ℕ) where
  /-- Rejection probability $A(\omega) \in [0, 1]$ on transcript $\omega \in \Omega_{m,k}^n$. -/
  rejectProb : Transcript m k n → ℝ
  /-- Nonnegativity $0 \le A(\omega)$. -/
  nonneg : ∀ ω, 0 ≤ rejectProb ω
  /-- Upper bound $A(\omega) \le 1$. -/
  le_one : ∀ ω, rejectProb ω ≤ 1

instance instCoeFunTranscriptAuditor (m k n : ℕ) :
    CoeFun (TranscriptAuditor m k n) (fun _ ↦ Transcript m k n → ℝ) where
  coe A := A.rejectProb

/-- Construct a deterministic $\{0, 1\}$-valued transcript auditor from a rejection region
$E \subseteq \Omega_{m,k}^n$. -/
noncomputable def TranscriptAuditor.ofRejectionSet {m k n : ℕ}
    (E : Set (Transcript m k n)) : TranscriptAuditor m k n where
  rejectProb := E.indicator fun _ ↦ (1 : ℝ)
  nonneg ω := by by_cases hω : ω ∈ E <;> simp [hω]
  le_one ω := by by_cases hω : ω ∈ E <;> simp [hω]

/-- Construct a deterministic $\{0, 1\}$-valued transcript auditor from a Boolean rejection map
$A : \Omega_{m,k}^n \to \mathrm{Bool}$. -/
def TranscriptAuditor.ofBool {m k n : ℕ}
    (A : Transcript m k n → Bool) : TranscriptAuditor m k n where
  rejectProb ω := if A ω then 1 else 0
  nonneg ω := by split_ifs <;> norm_num
  le_one ω := by split_ifs <;> norm_num

/-- Rejection probability $\Pr_{P^n}(A = 1) = \mathbb{E}_{P^n}[A(\omega)]$ of a transcript auditor
$A$ under the product source measure `transcriptMeasure P n`. -/
noncomputable def rejectionProb {m k n : ℕ} (A : TranscriptAuditor m k n)
    (P : PMF (DrawSpace m k)) : ℝ :=
  ∫ ω, A.rejectProb ω ∂(transcriptMeasure P n)

/-- Definitional unfolding of `rejectionProb`. -/
theorem rejectionProb_def {m k n : ℕ} (A : TranscriptAuditor m k n) (P : PMF (DrawSpace m k)) :
    rejectionProb A P = ∫ ω, A.rejectProb ω ∂(transcriptMeasure P n) := by rfl

/-- For a deterministic rejection region $E \subseteq \Omega_{m,k}^n$, `rejectionProb` equals
the event probability `(transcriptMeasure P n).real E`. -/
@[simp, grind =]
theorem rejectionProb_ofRejectionSet {m k n : ℕ} (E : Set (Transcript m k n))
    (P : PMF (DrawSpace m k)) :
    rejectionProb (TranscriptAuditor.ofRejectionSet E) P = (transcriptMeasure P n).real E := by
  rw [rejectionProb_def, TranscriptAuditor.ofRejectionSet,
    integral_indicator (DiscreteMeasurableSpace.forall_measurableSet E), setIntegral_const,
    smul_eq_mul, mul_one]

/-- Rejection probability always lies in $[0, 1]$. -/
theorem rejectionProb_nonneg {m k n : ℕ} (A : TranscriptAuditor m k n) (P : PMF (DrawSpace m k)) :
    0 ≤ rejectionProb A P :=
  integral_nonneg A.nonneg

theorem rejectionProb_le_one {m k n : ℕ} (A : TranscriptAuditor m k n) (P : PMF (DrawSpace m k)) :
    rejectionProb A P ≤ 1 := by
  rw [rejectionProb_def]
  calc ∫ ω, A.rejectProb ω ∂(transcriptMeasure P n)
      ≤ ∫ _, (1 : ℝ) ∂(transcriptMeasure P n) :=
        integral_mono Integrable.of_finite Integrable.of_finite A.le_one
    _ = 1 := by simp

/-- **Definition 1 (Level-$\alpha$ auditor)**: A transcript auditor $A$ has level $\alpha$ if
$\Pr_{U^n}(A = 1) \le \alpha$. -/
def IsLevelAuditor {m k n : ℕ} (hkm : k ≤ m) (A : TranscriptAuditor m k n) (α : ℝ) : Prop :=
  rejectionProb A (uniformDrawLaw m k hkm) ≤ α

/-- Definitional unfolding of `IsLevelAuditor`. -/
theorem isLevelAuditor_def {m k n : ℕ} (hkm : k ≤ m) (A : TranscriptAuditor m k n) (α : ℝ) :
    IsLevelAuditor hkm A α = (rejectionProb A (uniformDrawLaw m k hkm) ≤ α) := by rfl

@[simp, grind =]
theorem isLevelAuditor_iff {m k n : ℕ} (hkm : k ≤ m) (A : TranscriptAuditor m k n) (α : ℝ) :
    IsLevelAuditor hkm A α ↔ rejectionProb A (uniformDrawLaw m k hkm) ≤ α := by rfl

/-- **Definition 1 (Audit advantage)**: The audit advantage of a transcript auditor $A$ against a
source law $P$ is $\mathrm{Adv}_A(P) = \Pr_{P^n}(A = 1) - \Pr_{U^n}(A = 1)$. -/
noncomputable def auditAdvantage {m k n : ℕ} (hkm : k ≤ m) (A : TranscriptAuditor m k n)
    (P : PMF (DrawSpace m k)) : ℝ :=
  rejectionProb A P - rejectionProb A (uniformDrawLaw m k hkm)

/-- Definitional unfolding of `auditAdvantage`. -/
theorem auditAdvantage_def {m k n : ℕ} (hkm : k ≤ m) (A : TranscriptAuditor m k n)
    (P : PMF (DrawSpace m k)) :
    auditAdvantage hkm A P = rejectionProb A P - rejectionProb A (uniformDrawLaw m k hkm) := by
  rfl

/-- The audit advantage against the uniform null law $U$ is zero. -/
@[simp, grind =]
theorem auditAdvantage_uniform {m k n : ℕ} (hkm : k ≤ m) (A : TranscriptAuditor m k n) :
    auditAdvantage hkm A (uniformDrawLaw m k hkm) = 0 :=
  sub_self _

/-- If $A$ has level $\alpha$ and rejection probability at least $1 - \beta$ under $P^n$, then
its audit advantage satisfies $\mathrm{Adv}_A(P) \ge 1 - \alpha - \beta$. -/
theorem le_auditAdvantage_of_isLevelAuditor {m k n : ℕ} {hkm : k ≤ m}
    {A : TranscriptAuditor m k n} {P : PMF (DrawSpace m k)} {α β : ℝ}
    (hlevel : IsLevelAuditor hkm A α) (hpow : 1 - β ≤ rejectionProb A P) :
    1 - α - β ≤ auditAdvantage hkm A P := by
  rw [auditAdvantage_def]
  rw [isLevelAuditor_iff] at hlevel
  linarith

/-- For any probability weights $w_1, w_2 : \Omega_{m,k}^n \to \mathbb{R}$ summing to $1$ and any
transcript auditor $A$, $\sum_\omega (w_1(\omega) - w_2(\omega)) A(\omega) \le
\frac{1}{2} \sum_\omega |w_1(\omega) - w_2(\omega)|$. -/
theorem sum_sub_mul_rejectProb_le_half_sum_abs {m k n : ℕ} (A : TranscriptAuditor m k n)
    (w₁ w₂ : Transcript m k n → ℝ)
    (hw₁ : ∑ ω : Transcript m k n, w₁ ω = 1) (hw₂ : ∑ ω : Transcript m k n, w₂ ω = 1) :
    (∑ ω : Transcript m k n, w₁ ω * A ω) - (∑ ω : Transcript m k n, w₂ ω * A ω) ≤
      (1 / 2 : ℝ) * ∑ ω : Transcript m k n, |w₁ ω - w₂ ω| := by
  have hshift : (∑ ω : Transcript m k n, w₁ ω * A ω) - (∑ ω : Transcript m k n, w₂ ω * A ω) =
      ∑ ω : Transcript m k n, (w₁ ω - w₂ ω) * (A ω - 1 / 2) := by
    have hdiff : ∑ ω : Transcript m k n, (w₁ ω - w₂ ω) * (1 / 2 : ℝ) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw₁, hw₂, sub_self, zero_mul]
    calc (∑ ω : Transcript m k n, w₁ ω * A ω) - (∑ ω : Transcript m k n, w₂ ω * A ω)
        = (∑ ω : Transcript m k n, (w₁ ω - w₂ ω) * A ω) -
            ∑ ω : Transcript m k n, (w₁ ω - w₂ ω) * (1 / 2 : ℝ) := by
          rw [hdiff, sub_zero, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ω _ ↦ by ring
      _ = ∑ ω : Transcript m k n, (w₁ ω - w₂ ω) * (A ω - 1 / 2) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hshift, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hA : |A ω - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [A.nonneg ω, A.le_one ω]
  calc (w₁ ω - w₂ ω) * (A ω - 1 / 2)
      ≤ |(w₁ ω - w₂ ω) * (A ω - 1 / 2)| := le_abs_self _
    _ = |w₁ ω - w₂ ω| * |A ω - 1 / 2| := abs_mul _ _
    _ ≤ |w₁ ω - w₂ ω| * (1 / 2) := mul_le_mul_of_nonneg_left hA (abs_nonneg _)
    _ = (1 / 2) * |w₁ ω - w₂ ω| := mul_comm _ _

/-! ### 5. Definition 2: Arbitrary-alternative sparse-uniformity radius -/

/-- **Definition 2 (Arbitrary-alternative radius)**: For $N = \binom{m}{k}$, the sparse-uniformity
scale for arbitrary alternatives is
$\varepsilon_{\mathrm{arb}}(m, k, n) = \left(\frac{\sqrt{N}}{n}\right)^{1/2}$. -/
noncomputable def arbAltRadius (m k n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Nat.choose m k : ℝ) / (n : ℝ))

/-- Definitional unfolding of `arbAltRadius`. -/
theorem arbAltRadius_def (m k n : ℕ) :
    arbAltRadius m k n = Real.sqrt (Real.sqrt (Nat.choose m k : ℝ) / (n : ℝ)) := by rfl

/-- The arbitrary-alternative radius is always nonnegative. -/
theorem arbAltRadius_nonneg (m k n : ℕ) : 0 ≤ arbAltRadius m k n :=
  Real.sqrt_nonneg _

/-- Squaring `arbAltRadius` gives
$\varepsilon_{\mathrm{arb}}(m, k, n)^2 = \sqrt{\binom{m}{k}} / n$. -/
@[simp, grind =]
theorem arbAltRadius_sq (m k n : ℕ) :
    arbAltRadius m k n ^ 2 = Real.sqrt (Nat.choose m k : ℝ) / (n : ℝ) := by
  rw [arbAltRadius_def, Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n))]

/-- For $n > 0$, the arbitrary-alternative radius solves
$n \cdot \varepsilon_{\mathrm{arb}}(m, k, n)^2 = \sqrt{\binom{m}{k}}$. -/
theorem mul_arbAltRadius_sq {m k n : ℕ} (hn : 0 < n) :
    (n : ℝ) * arbAltRadius m k n ^ 2 = Real.sqrt (Nat.choose m k : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [arbAltRadius_sq, mul_div_cancel₀ _ hn_ne]

/-- For $n > 0$ and $\varepsilon > 0$, the sample-size condition
$n \ge \sqrt{\binom{m}{k}} / \varepsilon^2$ is equivalent to
$\varepsilon \ge \varepsilon_{\mathrm{arb}}(m, k, n)$. -/
theorem sqrt_choose_div_sq_le_iff_arbAltRadius_le {m k n : ℕ} {ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε) :
    Real.sqrt (Nat.choose m k : ℝ) / ε ^ 2 ≤ (n : ℝ) ↔ arbAltRadius m k n ≤ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [div_le_iff₀ hε2_pos, ← div_le_iff₀' hn_pos, ← arbAltRadius_sq,
    sq_le_sq₀ (arbAltRadius_nonneg m k n) hε.le]

/-- `arbAltRadius m k n` is decreasing in the transcript length $n$. -/
theorem arbAltRadius_antitone_n (m k : ℕ) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₂) :
    arbAltRadius m k n₂ ≤ arbAltRadius m k n₁ := by
  rw [arbAltRadius_def, arbAltRadius_def]
  refine Real.sqrt_le_sqrt ?_
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Nat.cast_pos.mpr hn₁) (Nat.cast_le.mpr hle)

end Papers.arxiv_2606_22034
