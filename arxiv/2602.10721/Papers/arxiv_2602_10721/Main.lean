module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zechun Hu, Ting Ma, Renming Song, Li Wang,
   "The range of once-reinforced random walk on the half-line", arXiv:2602.10721v2,
   https://arxiv.org/abs/2602.10721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10721.Asymptotics
public import Papers.arxiv_2602_10721.ORRWExcursions

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Main Results for the Range of Once-Reinforced Random Walk on the Half-Line

This module assembles the canonical path-space instantiations and headline theorems of
*The range of once-reinforced random walk on the half-line* (`arXiv:2602.10721v2`):

* `Papers.arxiv_2602_10721.orrwCoord`: the canonical coordinate process `X_n(ω) = ω n` on
  `(ℕ → ℕ, orrwLaw c)` with the canonical filtration `Filtration.piLE`, satisfying
  `IsORRW c (orrwLaw c) Filtration.piLE orrwCoord`.
* Canonical instantiations of Lemma 2.3, the geometric retry and excursion PGF decomposition
  `(2.1)`, Lemma 2.4 (`(2.17)`), Proposition 2.5, Theorem 1.1, and Remark 1.3 on
  `(ℕ → ℕ, orrwLaw c)`, as well as the Remark 1.3 equivalence between the `c = 1` ORRW and the
  reflected simple symmetric random walk at `0`.

## Main declarations

* `Papers.«arxiv-2602.10721».orrwCoord`: canonical coordinate process on `(ℕ → ℕ, orrwLaw c)`.
* `Papers.«arxiv-2602.10721».orrwLaw_rangeHitTime_pgf`,
  `Papers.«arxiv-2602.10721».orrwLaw_rangeWaitTime_pgf`,
  `Papers.«arxiv-2602.10721».orrwLaw_hasLaw_retryCount`,
  `Papers.«arxiv-2602.10721».orrwLaw_excursionTime_pgf_on_attempt`: Lemma 3.3 and `\eqref{2.3}`
  on `orrwLaw c`.
* `Papers.«arxiv-2602.10721».orrwLaw_hFun_eq`,
  `Papers.«arxiv-2602.10721».orrwLaw_isEquivalent_hFun`: Lemma 3.4 and Proposition 3.5 on
  `orrwLaw c`.
* `Papers.«arxiv-2602.10721».orrwLaw_tendsto_moment_div_sqrt_pow`,
  `Papers.«arxiv-2602.10721».orrwLaw_isEquivalent_moment_runningMax`,
  `Papers.«arxiv-2602.10721».orrwLaw_isEquivalent_moment_rangeSet_card`,
  `Papers.«arxiv-2602.10721».orrwLaw_isEquivalent_first_moment`,
  `Papers.«arxiv-2602.10721».orrwLaw_isEquivalent_second_moment`,
  `Papers.«arxiv-2602.10721».orrwLaw_isEquivalent_first_moment_c_one`,
  `Papers.«arxiv-2602.10721».orrwLaw_isEquivalent_second_moment_c_one`: Theorem 1.1 and
  Remark 1.2 on `orrwLaw c`.
* `Papers.«arxiv-2602.10721».IsORRW.isReflectedSSWalk_c_one`,
  `Papers.«arxiv-2602.10721».IsReflectedSSWalk.ae_ge_neg`,
  `Papers.«arxiv-2602.10721».IsReflectedSSWalk.isORRW_one`,
  `Papers.«arxiv-2602.10721».IsReflectedSSWalk.isEquivalent_first_moment_zero`,
  `Papers.«arxiv-2602.10721».IsReflectedSSWalk.isEquivalent_second_moment_zero`: Remark 1.2
  equivalence between `IsORRW 1` and `IsReflectedSSWalk 0 0`.

## Source correspondence

Corresponds to `Hu-Ma-Song-Wang-3-6-1.tex` (`arXiv:2602.10721v2`):
* Theorem 1.1 (`\label{thm-1.1}`): `IsORRW.isEquivalent_moment_runningMax`,
  `IsORRW.isEquivalent_moment_rangeSet_card`, `orrwLaw_isEquivalent_moment_runningMax`,
  `orrwLaw_isEquivalent_moment_rangeSet_card`.
* Remark 1.3 (`\label{rem-1.2}`): `IsORRW.isReflectedSSWalk_c_one`,
  `IsReflectedSSWalk.ae_ge_neg`, `IsReflectedSSWalk.isORRW_one`,
  `IsReflectedSSWalk.isEquivalent_first_moment_zero`,
  `IsReflectedSSWalk.isEquivalent_second_moment_zero`, `IsORRW.isEquivalent_first_moment_c_one`,
  `IsORRW.isEquivalent_second_moment_c_one`, `orrwLaw_isEquivalent_first_moment_c_one`,
  `orrwLaw_isEquivalent_second_moment_c_one`.
* Section 2 (`(2.1)`, source label `\eqref{2.3}`):
  `IsORRW.rangeWaitTime_eq_one_add_sum_excursions_ae`,
  `IsORRW.hasLaw_retryCount`, `IsORRW.excursionTime_pgf_on_attempt`, and their `orrwLaw c`
  instantiations.
* Lemma 2.3 (`\label{lem-3.3}`): `IsORRW.rangeWaitTime_pgf`, `IsORRW.rangeHitTime_pgf`,
  `orrwLaw_rangeWaitTime_pgf`, `orrwLaw_rangeHitTime_pgf`.
* Lemma 2.4 (`\label{lem-3.4}`): `IsORRW.hFun_eq_hSeriesRHS`, `orrwLaw_hFun_eq`.
* Proposition 2.5 (`\label{pro-3.5}`): `IsORRW.isEquivalent_hFun`, `orrwLaw_isEquivalent_hFun`.

Note: See `README.md#formalization-notes` and `Papers.arxiv_2602_10721.Errata` for a formalization
note on the `(3.5)` (source label `\eqref{4.10}`) remainder term (which does not affect
Theorem 1.1 or Remark 1.3).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_2602_10721

/-- Canonical coordinate process `X_n(ω) = ω n` on `ℕ → ℕ`. -/
def orrwCoord (n : ℕ) (ω : ℕ → ℕ) : ℕ := ω n

/-- Definitional unfolding of `orrwCoord`. -/
theorem orrwCoord_def (n : ℕ) (ω : ℕ → ℕ) : orrwCoord n ω = ω n := by rfl

/-- The canonical coordinate process `orrwCoord` under `orrwLaw c` satisfies `IsORRW`. -/
theorem isORRW_orrwCoord (c : ℝ) :
    IsORRW c (orrwLaw c) Filtration.piLE orrwCoord :=
  isORRW_orrwLaw c

/-- Canonical instantiation of Lemma 3.3 (`T_i` PGF) on `(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_rangeWaitTime_pgf {c : ℝ} (hc : 0 < c) {i : ℕ} (hi : 1 ≤ i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ ω, hitTimePow s (rangeWaitTime orrwCoord i ω) ∂orrwLaw c = GFun c (i : ℝ) s :=
  (isORRW_orrwCoord c).rangeWaitTime_pgf hc hi hs0 hs1

/-- Canonical instantiation of Lemma 3.3 (`S_k` PGF, `\eqref{lem-3.3-a}`) on
`(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_rangeHitTime_pgf {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ ω, hitTimePow s (rangeHitTime orrwCoord k ω) ∂orrwLaw c =
      s * ∏ i ∈ Finset.Ico 1 k, GFun c (i : ℝ) s :=
  (isORRW_orrwCoord c).rangeHitTime_pgf hc hk hs0 hs1

/-- Canonical instantiation of the geometric retry law (`\eqref{2.3}`) on
`(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_hasLaw_retryCount {c : ℝ} (hc : 0 < c) {i : ℕ} (hi : 1 ≤ i) :
    HasLaw (retryCount orrwCoord i) (geometricMeasure (orrwStepProb c)) (orrwLaw c) :=
  (isORRW_orrwCoord c).hasLaw_retryCount hc hi

/-- Canonical instantiation of the excursion generating function (`\eqref{2.3}`, Lemma 3.3) on
`(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_excursionTime_pgf_on_attempt {c : ℝ} (hc : 0 < c) {i : ℕ} (hi : 1 ≤ i) (j : ℕ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ ω in {ω | j < retryCount orrwCoord i ω}, hitTimePow s (excursionTime orrwCoord i j ω)
        ∂orrwLaw c =
      (1 - (orrwStepProb c : ℝ)) ^ (j + 1) * gFun (i : ℝ) s :=
  (isORRW_orrwCoord c).excursionTime_pgf_on_attempt hc hi j hs0 hs1

/-- Canonical instantiation of Lemma 3.4 (`\eqref{3.15-a}`) on `(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_hFun_eq {c : ℝ} (hc : 0 < c) (ℓ : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    hFun (orrwLaw c) orrwCoord ℓ s = hSeriesRHS c ℓ s :=
  (isORRW_orrwCoord c).hFun_eq_hSeriesRHS hc ℓ hs0 hs1

/-- Canonical instantiation of Proposition 3.5 on `(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_isEquivalent_hFun {c : ℝ} (hc : 0 < c) (ℓ : ℕ) :
    (fun s : ℝ ↦ hFun (orrwLaw c) orrwCoord ℓ s) ~[𝓝[<] 1]
      (fun s : ℝ ↦ KConst c ℓ / (1 - s) ^ (((ℓ : ℝ) + 3) / 2)) :=
  (isORRW_orrwCoord c).isEquivalent_hFun hc ℓ

/-- Canonical instantiation of Theorem 1.1 (`\label{thm-1.1}`, limit form) on
`(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_tendsto_moment_div_sqrt_pow {c : ℝ} (hc : 0 < c) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((runningMax orrwCoord n ω : ℝ) / Real.sqrt n) ^ ℓ ∂orrwLaw c)
      atTop (𝓝 (JConst c ℓ / ((2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * Real.Gamma ((ℓ : ℝ) / 2)))) :=
  (isORRW_orrwCoord c).tendsto_moment_div_sqrt_pow hc hℓ

/-- Canonical instantiation of Theorem 1.1 (`\label{thm-1.1}`, running maximum `R_n`) on
`(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_isEquivalent_moment_runningMax {c : ℝ} (hc : 0 < c) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ ∫ ω, ((runningMax orrwCoord n ω : ℝ) / Real.sqrt n) ^ ℓ ∂orrwLaw c) ~[atTop]
      (fun _ : ℕ ↦ JConst c ℓ / ((2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * Real.Gamma ((ℓ : ℝ) / 2))) :=
  (isORRW_orrwCoord c).isEquivalent_moment_runningMax hc hℓ

/-- Canonical instantiation of Theorem 1.1 (`\label{thm-1.1}`, range cardinality `|ℛ_n|`) on
`(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_isEquivalent_moment_rangeSet_card {c : ℝ} (hc : 0 < c) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ ∫ ω, (((rangeSet orrwCoord n ω).card : ℝ) / Real.sqrt n) ^ ℓ ∂orrwLaw c)
      ~[atTop]
      (fun _ : ℕ ↦ JConst c ℓ / ((2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * Real.Gamma ((ℓ : ℝ) / 2))) :=
  (isORRW_orrwCoord c).isEquivalent_moment_rangeSet_card hc hℓ

/-- Canonical instantiation of Theorem 1.1 (first moment) on `(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_isEquivalent_first_moment {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ ∫ ω, (runningMax orrwCoord n ω : ℝ) / Real.sqrt n ∂orrwLaw c) ~[atTop]
      (fun _ : ℕ ↦ Real.sqrt (2 / Real.pi) * JConst c 1) :=
  (isORRW_orrwCoord c).isEquivalent_first_moment_runningMax hc

/-- Canonical instantiation of Theorem 1.1 (second moment) on `(ℕ → ℕ, orrwLaw c)`. -/
theorem orrwLaw_isEquivalent_second_moment {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ ∫ ω, (runningMax orrwCoord n ω : ℝ) ^ 2 / n ∂orrwLaw c) ~[atTop]
      (fun _ : ℕ ↦ JConst c 2) :=
  (isORRW_orrwCoord c).isEquivalent_second_moment_runningMax hc

/-- Canonical instantiation of Remark 1.2 (`\label{rem-1.2}`, first moment for `c = 1`) on
`(ℕ → ℕ, orrwLaw 1)`. -/
theorem orrwLaw_isEquivalent_first_moment_c_one :
    (fun n : ℕ ↦ ∫ ω, (runningMax orrwCoord n ω : ℝ) / Real.sqrt n ∂orrwLaw 1) ~[atTop]
      (fun _ : ℕ ↦ Real.sqrt (Real.pi / 2)) :=
  (isORRW_orrwCoord 1).isEquivalent_first_moment_c_one

/-- Canonical instantiation of Remark 1.2 (`\label{rem-1.2}`, second moment for `c = 1`) on
`(ℕ → ℕ, orrwLaw 1)`. -/
theorem orrwLaw_isEquivalent_second_moment_c_one :
    (fun n : ℕ ↦ ∫ ω, (runningMax orrwCoord n ω : ℝ) ^ 2 / n ∂orrwLaw 1) ~[atTop]
      (fun _ : ℕ ↦ 2 * catalanConstant) :=
  (isORRW_orrwCoord 1).isEquivalent_second_moment_c_one

/-- **Remark 1.2 (`\label{rem-1.2}`)**: any once-reinforced random walk with parameter `c = 1`
is a simple symmetric random walk on `ℤ` started at `0` with reflecting barrier at `0`. -/
theorem IsORRW.isReflectedSSWalk_c_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    (hX : IsORRW 1 P ℱ X) :
    IsReflectedSSWalk 0 0 P ℱ (fun n ω ↦ (X n ω : ℤ)) := by
  have hXd := (isORRW_def 1 P ℱ X).mp hX
  have hadaptZ : Adapted ℱ (fun n ω ↦ (X n ω : ℤ)) :=
    fun n ↦ Measurable.of_discrete.comp (hXd.1 n)
  refine (isReflectedSSWalk_def 0 0 P ℱ (fun n ω ↦ (X n ω : ℤ))).mpr
    ⟨hadaptZ, hXd.2.1.mono fun ω hω ↦ by simp [hω], ⟨hadaptZ, fun n g hg ⟨C, hC⟩ ↦ ?_⟩⟩
  have hf_meas : Measurable (fun p : ℕ × ℕ ↦ g (p.1 : ℤ)) :=
    hg.comp (measurable_of_countable fun p : ℕ × ℕ ↦ (p.1 : ℤ))
  have hce := hXd.2.2.condExp_eq n (fun p : ℕ × ℕ ↦ g (p.1 : ℤ)) hf_meas ⟨C, fun p ↦ hC (p.1 : ℤ)⟩
  filter_upwards [hce] with ω hω
  refine hω.trans ?_
  by_cases hx0 : X n ω = 0
  · rw [hx0, integral_orrwPairKernel_zero, Nat.cast_zero]
    simpa only [neg_zero, zero_add, Nat.cast_one] using (integral_reflectedWalkKernel_neg 0 g).symm
  · have hxpos : 0 < X n ω := Nat.pos_of_ne_zero hx0
    have hgt : -(0 : ℤ) < (X n ω : ℤ) := by omega
    rw [integral_reflectedWalkKernel_of_gt 0 hgt]
    have hp1 : ((X n ω + 1 : ℕ) : ℤ) = (X n ω : ℤ) + 1 := by omega
    have hm1 : ((X n ω - 1 : ℕ) : ℤ) = (X n ω : ℤ) - 1 := by omega
    by_cases hxr : X n ω < runningMax X n ω
    · rw [integral_orrwPairKernel_of_pos_lt 1 hxpos hxr, hp1, hm1]
    · have hrx : runningMax X n ω ≤ X n ω := not_lt.mp hxr
      rw [integral_orrwPairKernel_of_le 1 hxpos hrx, coe_orrwStepProb_of_pos zero_lt_one, hp1, hm1]
      norm_num

private lemma reflectedWalkKernel_ae_ge_neg (a z : ℤ) :
    ∀ᵐ y ∂reflectedWalkKernel a z, -a ≤ y := by
  by_cases hle : z ≤ -a
  · rw [reflectedWalkKernel_apply_of_le a hle, ae_dirac_iff MeasurableSet.of_discrete]
    omega
  · have hgt : -a < z := lt_of_not_ge hle
    rw [reflectedWalkKernel_apply_of_gt a hgt, ae_iff, bernoulliMeasure_def, add_apply,
      smul_apply, smul_apply]
    have hd1 : Measure.dirac (z + 1) {y : ℤ | ¬(-a ≤ y)} = 0 := by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (by simp; omega)]
    have hd2 : Measure.dirac (z - 1) {y : ℤ | ¬(-a ≤ y)} = 0 := by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (by simp; omega)]
    rw [hd1, hd2, smul_zero, smul_zero, add_zero]

/-- Any reflected simple symmetric random walk with barrier at `-a` starting at `x ≥ -a`
stays almost surely in `{z : ℤ | -a ≤ z}` at every time `n`. -/
theorem IsReflectedSSWalk.ae_ge_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℤ}
    {a x : ℤ} (hax : -a ≤ x) (hZ : IsReflectedSSWalk a x P ℱ Z) (n : ℕ) :
    ∀ᵐ ω ∂P, -a ≤ Z n ω := by
  let μ := markovChainLaw (Measure.dirac x) (reflectedWalkKernel a)
  have hcanon : ∀ k, ∀ᵐ w ∂μ, -a ≤ w k := by
    intro k
    induction k with
    | zero =>
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (reflectedWalkKernel a) x] with w hw
      omega
    | succ k _ =>
      rw [ae_iff]
      have hmeas : Measurable fun w : ℕ → ℤ ↦ (w k, w (k + 1)) :=
        (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
      have hpre : {w : ℕ → ℤ | ¬(-a ≤ w (k + 1))} =
          (fun w : ℕ → ℤ ↦ (w k, w (k + 1))) ⁻¹' {p : ℤ × ℤ | ¬(-a ≤ p.2)} := rfl
      rw [hpre, ← Measure.map_apply hmeas MeasurableSet.of_discrete, markovChainLaw_map_pair_succ,
        Measure.compProd_apply MeasurableSet.of_discrete]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z ↦ ?_)
      exact ae_iff.mp (reflectedWalkKernel_ae_ge_neg a z)
  have hm : MeasurableSet {w : ℕ → ℤ | -a ≤ w n} :=
    (MeasurableSet.of_discrete (s := {z : ℤ | -a ≤ z})).preimage (measurable_pi_apply n)
  exact (hZ.hasLaw_markovChainLaw.ae_iff (measurableSet_setOfPred.1 hm)).2 (hcanon n)

/-- **Remark 1.2 (`\label{rem-1.2}`)**: conversely, any simple symmetric random walk on `ℤ`
started at `0` with reflecting barrier at `0` induces a once-reinforced random walk with
parameter `c = 1` via `n ω ↦ (Z n ω).toNat`. -/
theorem IsReflectedSSWalk.isORRW_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℤ}
    (hZ : IsReflectedSSWalk 0 0 P ℱ Z) :
    IsORRW 1 P ℱ (fun n ω ↦ (Z n ω).toNat) := by
  have hZd := (isReflectedSSWalk_def 0 0 P ℱ Z).mp hZ
  let X : ℕ → Ω → ℕ := fun n ω ↦ (Z n ω).toNat
  let R : ℕ → Ω → ℕ := runningMax X
  have hadaptX : Adapted ℱ X := fun n ↦ (measurable_of_countable Int.toNat).comp (hZd.1 n)
  have hadaptR : Adapted ℱ R := adapted_runningMax hadaptX
  have hinitX : ∀ᵐ ω ∂P, X 0 ω = 0 := hZd.2.1.mono fun ω hω ↦ by simp [X, hω]
  refine (isORRW_def 1 P ℱ X).mpr
    ⟨hadaptX, hinitX, ⟨fun n ↦ (hadaptX n).prodMk (hadaptR n), fun n f hf ⟨C, hC⟩ ↦ ?_⟩⟩
  let F : Ω → ℝ := fun ω ↦ f (X (n + 1) ω, R (n + 1) ω)
  have hF_meas : Measurable F :=
    hf.comp (((hadaptX (n + 1)).mono (ℱ.le (n + 1)) le_rfl).prodMk
      ((hadaptR (n + 1)).mono (ℱ.le (n + 1)) le_rfl))
  have hF_int : Integrable F P :=
    ⟨hF_meas.aestronglyMeasurable, .of_bounded (C := C) (Eventually.of_forall fun ω ↦ hC _)⟩
  let A : ℕ → Set Ω := fun r ↦ {ω | R n ω = r}
  have hA : ∀ r : ℕ, MeasurableSet[ℱ n] (A r) := fun r ↦
    (hadaptR n) (measurableSet_singleton r)
  have hge_n : ∀ᵐ ω ∂P, 0 ≤ Z n ω := by
    simpa only [neg_zero] using hZ.ae_ge_neg (by omega : -(0 : ℤ) ≤ 0) n
  have hpiece : ∀ r : ℕ,
      (A r).indicator (P[F | ℱ n]) =ᵐ[P]
        (A r).indicator fun ω ↦ ∫ y, f y ∂orrwPairKernel 1 (X n ω, R n ω) := by
    intro r
    let gr : ℤ → ℝ := fun z ↦ f (z.toNat, max r z.toNat)
    let Gr : Ω → ℝ := fun ω ↦ gr (Z (n + 1) ω)
    have hGr_meas : Measurable Gr :=
      (measurable_of_countable gr).comp ((hZd.1 (n + 1)).mono (ℱ.le (n + 1)) le_rfl)
    have hGr_int : Integrable Gr P :=
      ⟨hGr_meas.aestronglyMeasurable, .of_bounded (C := C) (Eventually.of_forall fun ω ↦ hC _)⟩
    have hind_eq : (A r).indicator F = (A r).indicator Gr := by
      ext ω
      by_cases hω : ω ∈ A r
      · have hr : runningMax X n ω = r := hω
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        change f (X (n + 1) ω, runningMax X (n + 1) ω) = gr (Z (n + 1) ω)
        rw [runningMax_succ, hr]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    have hcond_Z := hZd.2.2.condExp_eq n gr (measurable_of_countable gr) ⟨C, fun z ↦ hC _⟩
    have h1 : (A r).indicator (P[F | ℱ n]) =ᵐ[P] (A r).indicator (P[Gr | ℱ n]) := by
      refine (condExp_indicator hF_int (hA r)).symm.trans ?_
      rw [hind_eq]
      exact condExp_indicator hGr_int (hA r)
    filter_upwards [h1, hcond_Z, hge_n] with ω h1ω hZω hnn
    by_cases hω : ω ∈ A r
    · have hr : R n ω = r := hω
      simp_rw [Set.indicator_of_mem hω] at h1ω ⊢
      rw [h1ω, hZω]
      have hZn : Z n ω = (X n ω : ℤ) := by dsimp only [X]; omega
      have hXR : X n ω ≤ r := hr ▸ le_runningMax X le_rfl ω
      by_cases hx0 : X n ω = 0
      · have hZ0 : Z n ω = 0 := by omega
        rw [hZ0, hx0, hr, integral_orrwPairKernel_zero]
        have hI := integral_reflectedWalkKernel_neg 0 gr
        simp only [neg_zero, zero_add] at hI
        exact hI
      · have hxpos : 0 < X n ω := Nat.pos_of_ne_zero hx0
        have hgt : -(0 : ℤ) < Z n ω := by omega
        rw [integral_reflectedWalkKernel_of_gt 0 hgt, hZn]
        have hp1 : ((X n ω : ℤ) + 1).toNat = X n ω + 1 := by omega
        have hm1 : ((X n ω : ℤ) - 1).toNat = X n ω - 1 := by omega
        dsimp only [gr]
        rw [hp1, hm1]
        by_cases hxr : X n ω < r
        · rw [hr, integral_orrwPairKernel_of_pos_lt 1 hxpos hxr,
            show max r (X n ω + 1) = r by omega, show max r (X n ω - 1) = r by omega]
        · have hrx : r ≤ X n ω := not_lt.mp hxr
          rw [hr, integral_orrwPairKernel_of_le 1 hxpos hrx, coe_orrwStepProb_of_pos zero_lt_one,
            show max r (X n ω - 1) = r by omega]
          norm_num
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  filter_upwards [ae_all_iff.mpr hpiece] with ω hω
  have hmem : ω ∈ A (R n ω) := rfl
  simpa only [Set.indicator_of_mem hmem] using hω (R n ω)

/-- **Remark 1.2 (`\label{rem-1.2}`, first moment for reflected SSRW at `0`)**:
for any simple symmetric random walk `Z` on `ℤ` started at `0` with reflection at `0`,
`𝔼[R_n / √n] ~[atTop] √(π / 2)` where `R_n = runningMax (fun k u ↦ (Z k u).toNat) n ω`. -/
theorem IsReflectedSSWalk.isEquivalent_first_moment_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℤ}
    (hZ : IsReflectedSSWalk 0 0 P ℱ Z) :
    (fun n : ℕ ↦
        ∫ ω, (runningMax (fun k u ↦ (Z k u).toNat) n ω : ℝ) / Real.sqrt n ∂P) ~[atTop]
      (fun _ : ℕ ↦ Real.sqrt (Real.pi / 2)) :=
  hZ.isORRW_one.isEquivalent_first_moment_c_one

/-- **Remark 1.2 (`\label{rem-1.2}`, second moment for reflected SSRW at `0`)**:
for any simple symmetric random walk `Z` on `ℤ` started at `0` with reflection at `0`,
`𝔼[R_n^2 / n] ~[atTop] 2 * catalanConstant` where
`R_n = runningMax (fun k u ↦ (Z k u).toNat) n ω`. -/
theorem IsReflectedSSWalk.isEquivalent_second_moment_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℤ}
    (hZ : IsReflectedSSWalk 0 0 P ℱ Z) :
    (fun n : ℕ ↦
        ∫ ω, (runningMax (fun k u ↦ (Z k u).toNat) n ω : ℝ) ^ 2 / n ∂P) ~[atTop]
      (fun _ : ℕ ↦ 2 * catalanConstant) :=
  hZ.isORRW_one.isEquivalent_second_moment_c_one

end Papers.arxiv_2602_10721
