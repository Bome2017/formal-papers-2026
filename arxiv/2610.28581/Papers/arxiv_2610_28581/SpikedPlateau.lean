module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Birthday Estimators Are
   Uniformly Optimal for Renyi Entropy", arXiv:2610.28581 (v1),
   https://arxiv.org/abs/2610.28581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28581.BirthdayEstimator
public import Papers.arxiv_2610_28581.ChiSqTesting

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Spiked-Plateau Family and Exact Finite-Sample Mixture Chi-Square Analysis

Formalization of Section 4.2 (the plateau null $p_0$, hidden-spike alternatives $p_j$,
single-sample likelihood ratios, fixed-spike $\chi^2$ bounds, and exact finite-sample mixture
$\chi^2$-divergence calculations) of Maciej Skórski,
*Birthday Estimators Are Uniformly Optimal for Rényi Entropy* (`arXiv:2610.28581v1`).

## Main declarations

- Section 4.2 (The spiked-plateau hard family):
  - `Papers.arxiv_2610_28581.plateauNullPMF` and
    `Papers.arxiv_2610_28581.spikedPlateauPMF`: the plateau null distribution $p_0$ and
    hidden-spike alternatives $p_j$ ($j \in S$) on `Fin k`.
  - `Papers.arxiv_2610_28581.plateauNullMeasure` and
    `Papers.arxiv_2610_28581.spikedMixtureMeasure`: the null sample law $P = p_0^{\otimes n}$ and
    mixture alternative sample law $Q = \frac{1}{|S|} \sum_{j \in S} p_j^{\otimes n}$.
- Section 4.2 (Likelihood ratios and fixed-spike / mixture $\chi^2$ bounds):
  - `Papers.arxiv_2610_28581.spikeLikelihoodRatio`: single-sample likelihood ratio
    $\ell_j(x) = p_j(x) / p_0(x)$, its unit mean `sum_plateauNullPMF_mul_spikeLikelihoodRatio`,
    and pairwise correlation `sum_plateauNullPMF_mul_sub_one_spikeLikelihoodRatio`.
  - `Papers.arxiv_2610_28581.chiSqDiv_spikedPlateauPMF_eq`,
    `Papers.arxiv_2610_28581.chiSqDiv_spikedPlateauPMF_le`,
    `Papers.arxiv_2610_28581.one_add_chiSqDiv_sampleMeasure_spikedPlateau_eq`, and
    `Papers.arxiv_2610_28581.one_add_chiSqDiv_sampleMeasure_spikedPlateau_le`: fixed-spike
    single-sample and $n$-sample $\chi^2$ formulas and bounds.
  - `Papers.arxiv_2610_28581.one_add_chiSqDiv_spikedMixtureMeasure_eq`,
    `Papers.arxiv_2610_28581.one_add_chiSqDiv_spikedMixtureMeasure_le_exp_mul`, and
    `Papers.arxiv_2610_28581.one_add_chiSqDiv_spikedMixtureMeasure_le`: exact
    diagonal/off-diagonal polynomial formula and exponential upper bounds for
    $1 + \chi^2(Q \Vert p_0^{\otimes n})$.

## Source correspondence

In `main.tex`:
- Section 4.2 spiked-plateau family and likelihood-ratio $\chi^2$ bounds
  (`\label{eq:bound_fixed_spike}`, lines 504–588):
  `plateauNullPMF`, `spikedPlateauPMF`, `plateauNullMeasure`, `spikedMixtureMeasure`,
  `spikeLikelihoodRatio`, `sum_plateauNullPMF_mul_spikeLikelihoodRatio`,
  `sum_plateauNullPMF_mul_sub_one_spikeLikelihoodRatio`, `chiSqDiv_spikedPlateauPMF_eq`,
  `chiSqDiv_spikedPlateauPMF_le`, `one_add_chiSqDiv_sampleMeasure_spikedPlateau_eq`,
  `one_add_chiSqDiv_sampleMeasure_spikedPlateau_le`,
  `one_add_chiSqDiv_spikedMixtureMeasure_eq`,
  `one_add_chiSqDiv_spikedMixtureMeasure_le_exp_mul`,
  `one_add_chiSqDiv_spikedMixtureMeasure_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2610_28581

/-! ### Section 4.2: The spiked-plateau hard family -/

private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (μ : ι → Measure Ω) (E : Set Ω) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_sdiff_univ_const {k : ℕ} (S : Finset (Fin k)) (c : ℝ) :
    ∑ _x ∈ (Finset.univ : Finset (Fin k)) \ S, c = ((k : ℝ) - (S.card : ℝ)) * c := by
  rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (S.card_le_univ.trans_eq (Fintype.card_fin k))]

private lemma sum_plateauNull_weights_eq_one {k : ℕ} (S : Finset (Fin k)) (K : ℝ)
    (hK : 0 < K) (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) :
    ∑ x : Fin k,
      ENNReal.ofReal (if x ∈ S then 1 / K
        else (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ))) = 1 := by
  have hkr : (0 : ℝ) < (k : ℝ) - (S.card : ℝ) := sub_pos.mpr (by exact_mod_cast hSk)
  have h1SK : 0 ≤ 1 - (S.card : ℝ) / K := sub_nonneg.mpr ((div_le_one hK).mpr hSK)
  have hnn : ∀ x : Fin k, 0 ≤ (if x ∈ S then 1 / K
      else (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ))) := fun _ ↦ by
    split_ifs <;> positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x, ← ENNReal.ofReal_one]
  congr 1
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  have h1 : ∑ x ∈ S, (if x ∈ S then 1 / K
      else (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ))) = (S.card : ℝ) * (1 / K) := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ (Finset.univ : Finset (Fin k)) \ S, (if x ∈ S then 1 / K
      else (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ))) = 1 - (S.card : ℝ) / K := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_sdiff.mp hx).2,
      sum_sdiff_univ_const, mul_div_cancel₀ _ hkr.ne']
  rw [h1, h2]; ring

/-- The **plateau null probability mass function** $p_0 : \mathrm{PMF}\,(\mathrm{Fin}\, k)$, which
assigns mass $1 / K$ to each symbol $x \in S$ and spreads the remaining mass $1 - |S| / K$
uniformly over the floor $\mathrm{Fin}\, k \setminus S$. -/
def plateauNullPMF {k : ℕ} (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) : PMF (Fin k) :=
  PMF.ofFintype
    (fun x : Fin k ↦ ENNReal.ofReal (if x ∈ S then 1 / K
      else (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ))))
    (by exact sum_plateauNull_weights_eq_one S K hK hSK hSk)

/-- Definitional unfolding of `plateauNullPMF` at a symbol `x : Fin k`. -/
lemma plateauNullPMF_def {k : ℕ} (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) (x : Fin k) :
    plateauNullPMF S K hK hSK hSk x =
      ENNReal.ofReal (if x ∈ S then 1 / K
        else (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ))) := by rfl

/-- Evaluation of `plateauNullPMF` on a plateau symbol $x \in S$. -/
lemma plateauNullPMF_apply_of_mem {k : ℕ} (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) {x : Fin k} (hx : x ∈ S) :
    plateauNullPMF S K hK hSK hSk x = ENNReal.ofReal (1 / K) := by
  simp [plateauNullPMF_def, hx]

/-- Evaluation of `plateauNullPMF` on a floor symbol $x \notin S$. -/
lemma plateauNullPMF_apply_of_notMem {k : ℕ} (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) {x : Fin k} (hx : x ∉ S) :
    plateauNullPMF S K hK hSK hSk x =
      ENNReal.ofReal ((1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ))) := by
  simp [plateauNullPMF_def, hx]

/-- Real-valued probability assigned by `plateauNullPMF` to a plateau symbol $x \in S$. -/
@[simp, grind =]
lemma plateauNullPMF_toReal_of_mem {k : ℕ} (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) {x : Fin k} (hx : x ∈ S) :
    (plateauNullPMF S K hK hSK hSk x).toReal = 1 / K := by
  rw [plateauNullPMF_apply_of_mem S K hK hSK hSk hx, ENNReal.toReal_ofReal (by positivity)]

/-- Real-valued probability assigned by `plateauNullPMF` to a floor symbol $x \notin S$. -/
@[simp, grind =]
lemma plateauNullPMF_toReal_of_notMem {k : ℕ} (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) {x : Fin k} (hx : x ∉ S) :
    (plateauNullPMF S K hK hSK hSk x).toReal =
      (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ)) := by
  have hkr : (0 : ℝ) < (k : ℝ) - (S.card : ℝ) := sub_pos.mpr (by exact_mod_cast hSk)
  have h1SK : 0 ≤ 1 - (S.card : ℝ) / K := sub_nonneg.mpr ((div_le_one hK).mpr hSK)
  rw [plateauNullPMF_apply_of_notMem S K hK hSK hSk hx,
    ENNReal.toReal_ofReal (div_nonneg h1SK hkr.le)]

/-- When $|S| < K$, the plateau null distribution assigns strictly positive probability to every
symbol $x \in \mathrm{Fin}\, k$. -/
theorem plateauNullPMF_toReal_pos {k : ℕ} (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (x : Fin k) :
    0 < (plateauNullPMF S K hK hSK.le hSk x).toReal := by
  by_cases hx : x ∈ S
  · rw [plateauNullPMF_toReal_of_mem S K hK hSK.le hSk hx]; positivity
  · rw [plateauNullPMF_toReal_of_notMem S K hK hSK.le hSk hx]
    exact div_pos (sub_pos.mpr ((div_lt_one hK).mpr hSK)) (sub_pos.mpr (by exact_mod_cast hSk))

/-- When $|S| < K$, `plateauNullPMF` is nonzero at every symbol $x \in \mathrm{Fin}\, k$. -/
theorem plateauNullPMF_apply_ne_zero {k : ℕ} (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (x : Fin k) :
    plateauNullPMF S K hK hSK.le hSk x ≠ 0 := fun h0 ↦ by
  have hpos := plateauNullPMF_toReal_pos S K hK hSK hSk x
  simp [h0] at hpos

private lemma sum_spikedPlateau_weights_eq_one {k : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) (j : Fin k) :
    ∑ x : Fin k,
      ENNReal.ofReal (if j ∈ S then
        (if x = j then (1 + η) / K
          else if x ∈ S then 1 / K
          else (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ)))
      else (if x ∈ S then 1 / K
        else (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ)))) = 1 := by
  by_cases hj : j ∈ S
  · simp_rw [ite_eq_left hj]
    have hkr : (0 : ℝ) < (k : ℝ) - (S.card : ℝ) := sub_pos.mpr (by exact_mod_cast hSk)
    have hnum : 0 ≤ 1 - (S.card : ℝ) / K - η / K := by
      have : ((S.card : ℝ) + η) / K ≤ 1 := (div_le_one hK).mpr (by linarith)
      linarith [add_div (S.card : ℝ) η K]
    have hnn : ∀ x : Fin k, 0 ≤ (if x = j then (1 + η) / K
        else if x ∈ S then 1 / K
        else (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ))) := fun _ ↦ by
      split_ifs <;> positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x, ← ENNReal.ofReal_one]
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have h1 : ∑ x ∈ S, (if x = j then (1 + η) / K
        else if x ∈ S then 1 / K
        else (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ))) =
          (S.card : ℝ) / K + η / K := by
      have hS : ∑ x ∈ S, (if x = j then (1 + η) / K
          else if x ∈ S then 1 / K
          else (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ))) =
            ∑ x ∈ S, (1 / K + if x = j then η / K else 0) :=
        Finset.sum_congr rfl fun x hx ↦ by
          by_cases hxj : x = j <;> simp [hxj, hx, add_div]
      rw [hS, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' S j, ite_eq_left hj]; ring
    have h2 : ∑ x ∈ (Finset.univ : Finset (Fin k)) \ S, (if x = j then (1 + η) / K
        else if x ∈ S then 1 / K
        else (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ))) =
          1 - (S.card : ℝ) / K - η / K := by
      have hU : ∀ x ∈ (Finset.univ : Finset (Fin k)) \ S,
          (if x = j then (1 + η) / K
            else if x ∈ S then 1 / K
            else (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ))) =
          (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ)) := fun x hx ↦ by
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        have hxj : x ≠ j := fun h ↦ hxS (h ▸ hj)
        simp [hxj, hxS]
      rw [Finset.sum_congr rfl hU, sum_sdiff_univ_const, mul_div_cancel₀ _ hkr.ne']
    rw [h1, h2]; ring
  · simp_rw [ite_eq_right hj]
    exact sum_plateauNull_weights_eq_one S K hK (by linarith) hSk

/-- The **spiked-plateau probability mass function** $p_j : \mathrm{PMF}\,(\mathrm{Fin}\, k)$ for
$j \in S$, which boosts atom $j$ to mass $(1 + \eta) / K$, keeps mass $1 / K$ on
$S \setminus \{j\}$, and compensates by lowering the floor $\mathrm{Fin}\, k \setminus S$ uniformly
to mass $(1 - |S| / K - \eta / K) / (k - |S|)$. -/
def spikedPlateauPMF {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) (j : Fin k) : PMF (Fin k) :=
  PMF.ofFintype
    (fun x : Fin k ↦ ENNReal.ofReal (if j ∈ S then
      (if x = j then (1 + η) / K
        else if x ∈ S then 1 / K
        else (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ)))
    else (if x ∈ S then 1 / K
      else (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ)))))
    (by exact sum_spikedPlateau_weights_eq_one S K η hK hSk hη0 hη j)

/-- Definitional unfolding of `spikedPlateauPMF` at symbol `x : Fin k`. -/
lemma spikedPlateauPMF_def {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) (j x : Fin k) :
    spikedPlateauPMF S K η hK hSk hη0 hη j x =
      ENNReal.ofReal (if j ∈ S then
        (if x = j then (1 + η) / K
          else if x ∈ S then 1 / K
          else (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ)))
      else (if x ∈ S then 1 / K
        else (1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ)))) := by rfl

/-- Evaluation of `spikedPlateauPMF` at the spiked atom $j \in S$. -/
lemma spikedPlateauPMF_apply_self {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) {j : Fin k} (hj : j ∈ S) :
    spikedPlateauPMF S K η hK hSk hη0 hη j j = ENNReal.ofReal ((1 + η) / K) := by
  simp [spikedPlateauPMF_def, hj]

/-- Evaluation of `spikedPlateauPMF` at an unspiked plateau atom $x \in S \setminus \{j\}$. -/
lemma spikedPlateauPMF_apply_of_mem_of_ne {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) {j x : Fin k} (hj : j ∈ S)
    (hx : x ∈ S) (hne : x ≠ j) :
    spikedPlateauPMF S K η hK hSk hη0 hη j x = ENNReal.ofReal (1 / K) := by
  simp [spikedPlateauPMF_def, hj, hx, hne]

/-- Evaluation of `spikedPlateauPMF` at a floor atom $x \notin S$. -/
lemma spikedPlateauPMF_apply_of_notMem {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) {j x : Fin k} (hj : j ∈ S)
    (hx : x ∉ S) :
    spikedPlateauPMF S K η hK hSk hη0 hη j x =
      ENNReal.ofReal ((1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ))) := by
  have hne : x ≠ j := fun h ↦ hx (h ▸ hj)
  simp [spikedPlateauPMF_def, hj, hx, hne]

/-- Real-valued probability assigned by `spikedPlateauPMF` to the spiked atom $j \in S$. -/
@[simp, grind =]
lemma spikedPlateauPMF_toReal_self {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) {j : Fin k} (hj : j ∈ S) :
    (spikedPlateauPMF S K η hK hSk hη0 hη j j).toReal = (1 + η) / K := by
  rw [spikedPlateauPMF_apply_self S K η hK hSk hη0 hη hj, ENNReal.toReal_ofReal (by positivity)]

/-- Real-valued probability assigned by `spikedPlateauPMF` to $x \in S \setminus \{j\}$. -/
@[simp, grind =]
lemma spikedPlateauPMF_toReal_of_mem_of_ne {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) {j x : Fin k} (hj : j ∈ S)
    (hx : x ∈ S) (hne : x ≠ j) :
    (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal = 1 / K := by
  rw [spikedPlateauPMF_apply_of_mem_of_ne S K η hK hSk hη0 hη hj hx hne,
    ENNReal.toReal_ofReal (by positivity)]

/-- Real-valued probability assigned by `spikedPlateauPMF` to a floor atom $x \notin S$. -/
@[simp, grind =]
lemma spikedPlateauPMF_toReal_of_notMem {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) {j x : Fin k} (hj : j ∈ S)
    (hx : x ∉ S) :
    (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal =
      (1 - (S.card : ℝ) / K - η / K) / ((k : ℝ) - (S.card : ℝ)) := by
  have hkr : (0 : ℝ) < (k : ℝ) - (S.card : ℝ) := sub_pos.mpr (by exact_mod_cast hSk)
  have hnum : 0 ≤ 1 - (S.card : ℝ) / K - η / K := by
    have : ((S.card : ℝ) + η) / K ≤ 1 := (div_le_one hK).mpr (by linarith)
    linarith [add_div (S.card : ℝ) η K]
  rw [spikedPlateauPMF_apply_of_notMem S K η hK hSk hη0 hη hj hx,
    ENNReal.toReal_ofReal (div_nonneg hnum hkr.le)]

/-- The **plateau null sample measure** $P = p_0^{\otimes n}$ on `Fin n → Fin k`. -/
def plateauNullMeasure {k : ℕ} (n : ℕ) (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) : Measure (Fin n → Fin k) :=
  sampleMeasure n (plateauNullPMF S K hK hSK hSk)

/-- Definitional unfolding of `plateauNullMeasure`. -/
lemma plateauNullMeasure_def {k : ℕ} (n : ℕ) (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) :
    plateauNullMeasure n S K hK hSK hSk = sampleMeasure n (plateauNullPMF S K hK hSK hSk) := by
  rfl

instance {k : ℕ} (n : ℕ) (S : Finset (Fin k)) (K : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) ≤ K) (hSk : S.card < k) :
    IsProbabilityMeasure (plateauNullMeasure n S K hK hSK hSk) := by
  rw [plateauNullMeasure_def]; infer_instance

/-- When $|S| < K$, the plateau null sample measure $P = p_0^{\otimes n}$ assigns nonzero mass to
every sample vector $X \in \mathrm{Fin}\, n \to \mathrm{Fin}\, k$. -/
theorem plateauNullMeasure_singleton_ne_zero {k : ℕ} (n : ℕ) (S : Finset (Fin k)) (K : ℝ)
    (hK : 0 < K) (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (X : Fin n → Fin k) :
    plateauNullMeasure n S K hK hSK.le hSk {X} ≠ 0 := by
  rw [plateauNullMeasure_def, sampleMeasure_singleton]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    plateauNullPMF_apply_ne_zero S K hK hSK hSk (X i)

/-- The **spiked mixture sample measure** $Q = \frac{1}{|S|} \sum_{j \in S} p_j^{\otimes n}$ on
`Fin n → Fin k`. -/
def spikedMixtureMeasure {k : ℕ} (n : ℕ) (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) : Measure (Fin n → Fin k) :=
  (S.card : ℝ≥0∞)⁻¹ • ∑ j ∈ S, sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)

/-- Definitional unfolding of `spikedMixtureMeasure`. -/
lemma spikedMixtureMeasure_def {k : ℕ} (n : ℕ) (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) :
    spikedMixtureMeasure n S K η hK hSk hη0 hη =
      (S.card : ℝ≥0∞)⁻¹ •
        ∑ j ∈ S, sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j) := by rfl

/-- When $1 \le |S|$, the spiked mixture sample measure $Q$ is a probability measure. -/
theorem isProbabilityMeasure_spikedMixtureMeasure {k : ℕ} (n : ℕ) (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hS : 1 ≤ S.card) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) :
    IsProbabilityMeasure (spikedMixtureMeasure n S K η hK hSk hη0 hη) := by
  refine ⟨?_⟩
  rw [spikedMixtureMeasure_def, smul_apply, measure_finset_sum_apply]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)

/-- Real measure evaluation for `spikedMixtureMeasure` on any event $E$:
$Q(E) = \frac{1}{|S|} \sum_{j \in S} p_j^{\otimes n}(E)$. -/
@[simp, grind =]
theorem spikedMixtureMeasure_real_apply {k : ℕ} (n : ℕ) (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ))
    (E : Set (Fin n → Fin k)) :
    (spikedMixtureMeasure n S K η hK hSk hη0 hη).real E =
      (1 / (S.card : ℝ)) *
        ∑ j ∈ S, (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real E := by
  rw [Measure.real, spikedMixtureMeasure_def, smul_apply, measure_finset_sum_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div, ENNReal.toReal_sum fun j _ ↦ measure_ne_top _ E]
  rfl

/-! ### Section 4.2: Single-sample likelihood ratio and fixed-spike / mixture chi-square bounds -/

/-- Single-sample likelihood ratio $\ell_j(x) = p_j(x) / p_0(x)$ of the spiked plateau $p_j$
with respect to the plateau null $p_0$. -/
def spikeLikelihoodRatio {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) (j x : Fin k) : ℝ :=
  (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal /
    (plateauNullPMF S K hK (by linarith) hSk x).toReal

/-- Definitional unfolding of `spikeLikelihoodRatio`. -/
lemma spikeLikelihoodRatio_def {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) (j x : Fin k) :
    spikeLikelihoodRatio S K η hK hSk hη0 hη j x =
      (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal /
        (plateauNullPMF S K hK (by linarith) hSk x).toReal := by rfl

@[simp, grind =]
lemma spikeLikelihoodRatio_self {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) {j : Fin k} (hj : j ∈ S) :
    spikeLikelihoodRatio S K η hK hSk hη0 hη j j = 1 + η := by
  rw [spikeLikelihoodRatio_def, spikedPlateauPMF_toReal_self S K η hK hSk hη0 hη hj,
    plateauNullPMF_toReal_of_mem S K hK (by linarith) hSk hj]
  field_simp [hK.ne']

@[simp, grind =]
lemma spikeLikelihoodRatio_of_mem_of_ne {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) {j x : Fin k} (hj : j ∈ S)
    (hx : x ∈ S) (hne : x ≠ j) :
    spikeLikelihoodRatio S K η hK hSk hη0 hη j x = 1 := by
  rw [spikeLikelihoodRatio_def, spikedPlateauPMF_toReal_of_mem_of_ne S K η hK hSk hη0 hη hj hx hne,
    plateauNullPMF_toReal_of_mem S K hK (by linarith) hSk hx]
  exact div_self (one_div_ne_zero hK.ne')

@[simp, grind =]
lemma spikeLikelihoodRatio_of_notMem {k : ℕ} (S : Finset (Fin k)) (K η : ℝ) (hK : 0 < K)
    (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ))
    {j x : Fin k} (hj : j ∈ S) (hx : x ∉ S) :
    spikeLikelihoodRatio S K η hK hSk hη0 hη j x =
      1 - (η / K) / (1 - (S.card : ℝ) / K) := by
  have hkr : (0 : ℝ) < (k : ℝ) - (S.card : ℝ) := sub_pos.mpr (by exact_mod_cast hSk)
  have h1SK : 0 < 1 - (S.card : ℝ) / K := sub_pos.mpr ((div_lt_one hK).mpr hSK)
  rw [spikeLikelihoodRatio_def, spikedPlateauPMF_toReal_of_notMem S K η hK hSk hη0 hη hj hx,
    plateauNullPMF_toReal_of_notMem S K hK (by linarith) hSk hx,
    div_div_div_cancel_right₀ hkr.ne', sub_div, div_self h1SK.ne']

/-- Pointwise multiplication identity $p_0(x) \ell_j(x) = p_j(x)$ when $|S| < K$. -/
lemma plateauNullPMF_toReal_mul_spikeLikelihoodRatio {k : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) (j x : Fin k) :
    (plateauNullPMF S K hK hSK.le hSk x).toReal *
      spikeLikelihoodRatio S K η hK hSk hη0 hη j x =
        (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal := by
  rw [spikeLikelihoodRatio_def]
  exact mul_div_cancel₀ _ (plateauNullPMF_toReal_pos S K hK hSK hSk x).ne'

/-- The single-sample likelihood ratio has expectation $1$ under $p_0$:
$\mathbb{E}_{p_0}[\ell_j] = \sum_x p_0(x) \ell_j(x) = 1$. -/
theorem sum_plateauNullPMF_mul_spikeLikelihoodRatio {k : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) (j : Fin k) :
    ∑ x : Fin k, (plateauNullPMF S K hK hSK.le hSk x).toReal *
      spikeLikelihoodRatio S K η hK hSk hη0 hη j x = 1 := by
  simp_rw [plateauNullPMF_toReal_mul_spikeLikelihoodRatio S K η hK hSK hSk hη0 hη j]
  exact PMF.sum_toReal_eq_one (spikedPlateauPMF S K η hK hSk hη0 hη j)

/-- Pairwise centered likelihood-ratio correlation under $p_0$: for $i, j \in S$,
$\rho_{ij} = \mathbb{E}_{p_0}[(\ell_i - 1)(\ell_j - 1)] = \mathbf{1}_{\{i = j\}} \eta^2 / K +
\frac{(\eta / K)^2}{1 - |S| / K}$. -/
theorem sum_plateauNullPMF_mul_sub_one_spikeLikelihoodRatio {k : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) :
    ∑ x : Fin k, (plateauNullPMF S K hK hSK.le hSk x).toReal *
      (spikeLikelihoodRatio S K η hK hSk hη0 hη i x - 1) *
      (spikeLikelihoodRatio S K η hK hSk hη0 hη j x - 1) =
      (if i = j then η ^ 2 / K else 0) + (η / K) ^ 2 / (1 - (S.card : ℝ) / K) := by
  have hkr : (0 : ℝ) < (k : ℝ) - (S.card : ℝ) := sub_pos.mpr (by exact_mod_cast hSk)
  have h1SK : 0 < 1 - (S.card : ℝ) / K := sub_pos.mpr ((div_lt_one hK).mpr hSK)
  rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  congr 1
  · have hS : ∀ x ∈ S,
        (plateauNullPMF S K hK hSK.le hSk x).toReal *
          (spikeLikelihoodRatio S K η hK hSk hη0 hη i x - 1) *
          (spikeLikelihoodRatio S K η hK hSk hη0 hη j x - 1) =
        if x = i then (if i = j then η ^ 2 / K else 0) else 0 := fun x hx ↦ by
      rw [plateauNullPMF_toReal_of_mem S K hK hSK.le hSk hx]
      by_cases hxi : x = i
      · subst hxi
        rw [spikeLikelihoodRatio_self S K η hK hSk hη0 hη hi, ite_eq_left rfl]
        by_cases hij : x = j
        · subst hij
          rw [spikeLikelihoodRatio_self S K η hK hSk hη0 hη hi, ite_eq_left rfl]; ring
        · rw [spikeLikelihoodRatio_of_mem_of_ne S K η hK hSk hη0 hη hj hi hij, ite_eq_right hij]
          ring
      · rw [spikeLikelihoodRatio_of_mem_of_ne S K η hK hSk hη0 hη hi hx hxi, ite_eq_right hxi]
        ring
    rw [Finset.sum_congr rfl hS, Finset.sum_ite_eq' S i, ite_eq_left hi]
  · have hU : ∀ x ∈ (Finset.univ : Finset (Fin k)) \ S,
        (plateauNullPMF S K hK hSK.le hSk x).toReal *
          (spikeLikelihoodRatio S K η hK hSk hη0 hη i x - 1) *
          (spikeLikelihoodRatio S K η hK hSk hη0 hη j x - 1) =
        ((1 - (S.card : ℝ) / K) / ((k : ℝ) - (S.card : ℝ))) *
          ((η / K) / (1 - (S.card : ℝ) / K)) ^ 2 := fun x hx ↦ by
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      rw [plateauNullPMF_toReal_of_notMem S K hK hSK.le hSk hxS,
        spikeLikelihoodRatio_of_notMem S K η hK hSK hSk hη0 hη hi hxS,
        spikeLikelihoodRatio_of_notMem S K η hK hSK hSk hη0 hη hj hxS]; ring
    rw [Finset.sum_congr rfl hU, sum_sdiff_univ_const]
    field_simp [hkr.ne', h1SK.ne']

/-- Uncentered pairwise likelihood-ratio inner product under $p_0$: for $i, j \in S$,
$\mathbb{E}_{p_0}[\ell_i \ell_j] = \sum_x p_i(x) p_j(x) / p_0(x) =
1 + \mathbf{1}_{\{i = j\}} \eta^2 / K + \frac{(\eta / K)^2}{1 - |S| / K}$. -/
theorem sum_spikedPlateauPMF_mul_div_plateauNullPMF {k : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) :
    ∑ x : Fin k,
      ((spikedPlateauPMF S K η hK hSk hη0 hη i x).toReal *
        (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal) /
        (plateauNullPMF S K hK hSK.le hSk x).toReal =
      1 + (if i = j then η ^ 2 / K else 0) + (η / K) ^ 2 / (1 - (S.card : ℝ) / K) := by
  have hrew : ∀ x : Fin k,
      ((spikedPlateauPMF S K η hK hSk hη0 hη i x).toReal *
        (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal) /
        (plateauNullPMF S K hK hSK.le hSk x).toReal =
      (plateauNullPMF S K hK hSK.le hSk x).toReal *
        (spikeLikelihoodRatio S K η hK hSk hη0 hη i x - 1) *
        (spikeLikelihoodRatio S K η hK hSk hη0 hη j x - 1) +
      (spikedPlateauPMF S K η hK hSk hη0 hη i x).toReal +
      (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal -
      (plateauNullPMF S K hK hSK.le hSk x).toReal := fun x ↦ by
    have hp0 : (plateauNullPMF S K hK hSK.le hSk x).toReal ≠ 0 :=
      (plateauNullPMF_toReal_pos S K hK hSK hSk x).ne'
    rw [spikeLikelihoodRatio_def, spikeLikelihoodRatio_def]
    field_simp [hp0]; ring
  simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_plateauNullPMF_mul_sub_one_spikeLikelihoodRatio S K η hK hSK hSk hη0 hη hi hj,
    PMF.sum_toReal_eq_one]
  ring

/-- Product-sample cross-inner-product identity: for $i, j \in S$,
$\sum_X p_i^{\otimes n}(X) p_j^{\otimes n}(X) / p_0^{\otimes n}(X) = (1 + \rho_{ij})^n$. -/
theorem sum_sampleMeasure_spikedPlateau_mul_div_plateauNull {k : ℕ} (n : ℕ) (S : Finset (Fin k))
    (K η : ℝ) (hK : 0 < K) (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) :
    ∑ X : Fin n → Fin k,
      ((sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη i)).real {X} *
        (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real {X}) /
        (plateauNullMeasure n S K hK hSK.le hSk).real {X} =
      (1 + (if i = j then η ^ 2 / K else 0) + (η / K) ^ 2 / (1 - (S.card : ℝ) / K)) ^ n := by
  have hpoint : ∀ X : Fin n → Fin k,
      ((sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη i)).real {X} *
        (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real {X}) /
        (plateauNullMeasure n S K hK hSK.le hSk).real {X} =
      ∏ t : Fin n,
        ((spikedPlateauPMF S K η hK hSk hη0 hη i (X t)).toReal *
          (spikedPlateauPMF S K η hK hSk hη0 hη j (X t)).toReal) /
          (plateauNullPMF S K hK hSK.le hSk (X t)).toReal := fun X ↦ by
    rw [plateauNullMeasure_def, sampleMeasure_real_singleton, sampleMeasure_real_singleton,
      sampleMeasure_real_singleton, ← Finset.prod_mul_distrib, Finset.prod_div_distrib]
  simp_rw [hpoint]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Fin k) ↦
    ((spikedPlateauPMF S K η hK hSk hη0 hη i x).toReal *
      (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal) /
      (plateauNullPMF S K hK hSK.le hSk x).toReal)]
  simp [sum_spikedPlateauPMF_mul_div_plateauNullPMF S K η hK hSK hSk hη0 hη hi hj]

/-- **Single-sample fixed-spike $\chi^2$ identity**: for $j \in S$,
$\chi^2(p_j \Vert p_0) = \eta^2 / K + \frac{(\eta / K)^2}{1 - |S| / K}$. -/
theorem chiSqDiv_spikedPlateauPMF_eq {k : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) {j : Fin k} (hj : j ∈ S) :
    (InformationTheory.chiSqDiv (spikedPlateauPMF S K η hK hSk hη0 hη j).toMeasure
      (plateauNullPMF S K hK hSK.le hSk).toMeasure).toReal =
      η ^ 2 / K + (η / K) ^ 2 / (1 - (S.card : ℝ) / K) := by
  have hp0 : ∀ x : Fin k, (plateauNullPMF S K hK hSK.le hSk).toMeasure {x} ≠ 0 := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
    exact plateauNullPMF_apply_ne_zero S K hK hSK hSk x
  have h1 := one_add_chiSqDiv_toReal_eq_sum
    (spikedPlateauPMF S K η hK hSk hη0 hη j).toMeasure
    (plateauNullPMF S K hK hSK.le hSk).toMeasure hp0
  have hsum : (∑ x : Fin k,
      ((spikedPlateauPMF S K η hK hSk hη0 hη j).toMeasure.real {x}) ^ 2 /
        (plateauNullPMF S K hK hSK.le hSk).toMeasure.real {x}) =
      1 + η ^ 2 / K + (η / K) ^ 2 / (1 - (S.card : ℝ) / K) := by
    have hcongr : (∑ x : Fin k,
        ((spikedPlateauPMF S K η hK hSk hη0 hη j).toMeasure.real {x}) ^ 2 /
          (plateauNullPMF S K hK hSK.le hSk).toMeasure.real {x}) =
        ∑ x : Fin k,
          ((spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal *
            (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal) /
            (plateauNullPMF S K hK hSK.le hSk x).toReal :=
      Finset.sum_congr rfl fun x _ ↦ by
        simp [Measure.real, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), sq]
    rw [hcongr, sum_spikedPlateauPMF_mul_div_plateauNullPMF S K η hK hSK hSk hη0 hη hj hj,
      ite_eq_left rfl]
  linarith

private lemma floor_corr_le_two_mul_sq {k : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 0 < K) (hSK : (S.card : ℝ) ≤ K / 2) :
    (η / K) ^ 2 / (1 - (S.card : ℝ) / K) ≤ 2 * (η / K) ^ 2 := by
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (S.card : ℝ) / K := by
    have : (S.card : ℝ) / K ≤ 1 / 2 := by rw [div_le_div_iff₀ hK (by norm_num)]; linarith
    linarith
  have h1SK : 0 < 1 - (S.card : ℝ) / K := by linarith
  rw [div_le_iff₀ h1SK]
  nlinarith [sq_nonneg (η / K)]

/-- **Single-sample fixed-spike $\chi^2$ upper bound**: for $2 \le K$, $|S| \le K / 2$, and
$j \in S$, $\chi^2(p_j \Vert p_0) \le 2 \eta^2 / K$. -/
theorem chiSqDiv_spikedPlateauPMF_le {k : ℕ} (S : Finset (Fin k)) (K η : ℝ)
    (hK : 2 ≤ K) (hSK : (S.card : ℝ) ≤ K / 2) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) {j : Fin k} (hj : j ∈ S) :
    (InformationTheory.chiSqDiv (spikedPlateauPMF S K η (by linarith) hSk hη0 hη j).toMeasure
      (plateauNullPMF S K (by linarith) (by linarith) hSk).toMeasure).toReal ≤
      2 * η ^ 2 / K := by
  have hK0 : 0 < K := by linarith
  have hSK_lt : (S.card : ℝ) < K := by linarith
  rw [chiSqDiv_spikedPlateauPMF_eq S K η hK0 hSK_lt hSk hη0 hη hj]
  have hB := floor_corr_le_two_mul_sq S K η hK0 hSK
  have h2K : 2 * (η / K) ^ 2 ≤ η ^ 2 / K := by
    rw [div_pow, show 2 * (η ^ 2 / K ^ 2) = (η ^ 2 / K) * (2 / K) by ring]
    have h21 : 2 / K ≤ 1 := (div_le_one hK0).mpr hK
    nlinarith [div_nonneg (sq_nonneg η) hK0.le]
  have htwo : 2 * η ^ 2 / K = η ^ 2 / K + η ^ 2 / K := by ring
  linarith

/-- **$n$-sample fixed-spike $\chi^2$ identity**: for $0 < K$, $|S| < K$, and $j \in S$,
$1 + \chi^2(p_j^{\otimes n} \Vert p_0^{\otimes n}) =
(1 + \chi^2(p_j \Vert p_0))^n = (1 + \eta^2 / K + (\eta / K)^2 / (1 - |S| / K))^n$. -/
theorem one_add_chiSqDiv_sampleMeasure_spikedPlateau_eq {k : ℕ} (n : ℕ) (S : Finset (Fin k))
    (K η : ℝ) (hK : 0 < K) (hSK : (S.card : ℝ) < K) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) {j : Fin k} (hj : j ∈ S) :
    1 + (InformationTheory.chiSqDiv
      (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j))
      (plateauNullMeasure n S K hK hSK.le hSk)).toReal =
      (1 + η ^ 2 / K + (η / K) ^ 2 / (1 - (S.card : ℝ) / K)) ^ n := by
  rw [one_add_chiSqDiv_toReal_eq_sum _ _ (plateauNullMeasure_singleton_ne_zero n S K hK hSK hSk)]
  have h := sum_sampleMeasure_spikedPlateau_mul_div_plateauNull
    n S K η hK hSK hSk hη0 hη hj hj
  rw [ite_eq_left rfl] at h
  simpa only [sq] using h

/-- **$n$-sample fixed-spike $\chi^2$ exponential upper bound**: for $2 \le K$, $|S| \le K / 2$,
and $j \in S$, $1 + \chi^2(p_j^{\otimes n} \Vert p_0^{\otimes n}) \le e^{2 n \eta^2 / K}$. -/
theorem one_add_chiSqDiv_sampleMeasure_spikedPlateau_le {k : ℕ} (n : ℕ) (S : Finset (Fin k))
    (K η : ℝ) (hK : 2 ≤ K) (hSK : (S.card : ℝ) ≤ K / 2) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) {j : Fin k} (hj : j ∈ S) :
    1 + (InformationTheory.chiSqDiv
      (sampleMeasure n (spikedPlateauPMF S K η (by linarith) hSk hη0 hη j))
      (plateauNullMeasure n S K (by linarith) (by linarith) hSk)).toReal ≤
      Real.exp (2 * (n : ℝ) * η ^ 2 / K) := by
  have hK0 : 0 < K := by linarith
  have hSK_lt : (S.card : ℝ) < K := by linarith
  rw [one_add_chiSqDiv_sampleMeasure_spikedPlateau_eq n S K η hK0 hSK_lt hSk hη0 hη hj]
  have hbase_le : 1 + η ^ 2 / K + (η / K) ^ 2 / (1 - (S.card : ℝ) / K) ≤
      Real.exp (2 * η ^ 2 / K) := by
    have h1 := chiSqDiv_spikedPlateauPMF_le S K η hK hSK hSk hη0 hη hj
    rw [chiSqDiv_spikedPlateauPMF_eq S K η hK0 hSK_lt hSk hη0 hη hj] at h1
    linarith [Real.add_one_le_exp (2 * η ^ 2 / K)]
  have hbase_nn : 0 ≤ 1 + η ^ 2 / K + (η / K) ^ 2 / (1 - (S.card : ℝ) / K) := by
    have : 0 < 1 - (S.card : ℝ) / K := sub_pos.mpr ((div_lt_one hK0).mpr hSK_lt)
    positivity
  calc
    (1 + η ^ 2 / K + (η / K) ^ 2 / (1 - (S.card : ℝ) / K)) ^ n
      ≤ (Real.exp (2 * η ^ 2 / K)) ^ n := pow_le_pow_left₀ hbase_nn hbase_le n
    _ = Real.exp (2 * (n : ℝ) * η ^ 2 / K) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Exact mixture $\chi^2$ identity**: for $1 \le |S| < K$,
$1 + \chi^2(Q \Vert p_0^{\otimes n}) = \frac{1}{|S|} (1 + A + B)^n + (1 - \frac{1}{|S|}) (1 + B)^n$
where $A = \eta^2 / K$ and $B = (\eta / K)^2 / (1 - |S| / K)$. -/
theorem one_add_chiSqDiv_spikedMixtureMeasure_eq {k : ℕ} (n : ℕ) (S : Finset (Fin k))
    (K η : ℝ) (hK : 0 < K) (hS : 1 ≤ S.card) (hSK : (S.card : ℝ) < K) (hSk : S.card < k)
    (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) :
    1 + (InformationTheory.chiSqDiv
      (spikedMixtureMeasure n S K η hK hSk hη0 hη)
      (plateauNullMeasure n S K hK hSK.le hSk)).toReal =
      (1 / (S.card : ℝ)) *
        (1 + η ^ 2 / K + (η / K) ^ 2 / (1 - (S.card : ℝ) / K)) ^ n +
      (1 - 1 / (S.card : ℝ)) *
        (1 + (η / K) ^ 2 / (1 - (S.card : ℝ) / K)) ^ n := by
  let _ : IsProbabilityMeasure (spikedMixtureMeasure n S K η hK hSk hη0 hη) :=
    isProbabilityMeasure_spikedMixtureMeasure n S K η hK hS hSk hη0 hη
  rw [one_add_chiSqDiv_toReal_eq_sum _ _
    (plateauNullMeasure_singleton_ne_zero n S K hK hSK hSk)]
  set A : ℝ := η ^ 2 / K
  set B : ℝ := (η / K) ^ 2 / (1 - (S.card : ℝ) / K)
  have hr_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpoint : ∀ X : Fin n → Fin k,
      ((spikedMixtureMeasure n S K η hK hSk hη0 hη).real {X}) ^ 2 /
        (plateauNullMeasure n S K hK hSK.le hSk).real {X} =
      (1 / (S.card : ℝ)) ^ 2 * ∑ i ∈ S, ∑ j ∈ S,
        ((sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη i)).real {X} *
          (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real {X}) /
          (plateauNullMeasure n S K hK hSK.le hSk).real {X} := fun X ↦ by
    rw [spikedMixtureMeasure_real_apply, mul_pow, mul_div_assoc,
      sq (∑ j ∈ S, (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real {X}),
      Finset.sum_mul_sum, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_div _ _ _
  simp_rw [hpoint]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : (∑ i ∈ S, ∑ X : Fin n → Fin k, ∑ j ∈ S,
      ((sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη i)).real {X} *
        (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real {X}) /
        (plateauNullMeasure n S K hK hSK.le hSk).real {X}) =
      ∑ i ∈ S, ∑ j ∈ S, (1 + (if i = j then A else 0) + B) ^ n := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj ↦
      sum_sampleMeasure_spikedPlateau_mul_div_plateauNull n S K η hK hSK hSk hη0 hη hi hj
  rw [hswap]
  have hinner : ∀ i ∈ S,
      ∑ j ∈ S, (1 + (if i = j then A else 0) + B) ^ n =
        (1 + A + B) ^ n + ((S.card : ℝ) - 1) * (1 + B) ^ n := fun i hi ↦ by
    have hsplit : ∀ j ∈ S,
        (1 + (if i = j then A else 0) + B) ^ n =
          (1 + B) ^ n + if j = i then (1 + A + B) ^ n - (1 + B) ^ n else 0 := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_eq' S i, ite_eq_left hi]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [hr_pos.ne']

/-- **First exponential upper bound on the mixture $\chi^2$-divergence**:
$1 + \chi^2(Q \Vert p_0^{\otimes n}) \le e^{n B} (1 + (e^{n A} - 1) / |S|)$ where
$A = \eta^2 / K$ and $B = (\eta / K)^2 / (1 - |S| / K)$. -/
theorem one_add_chiSqDiv_spikedMixtureMeasure_le_exp_mul {k : ℕ} (n : ℕ) (S : Finset (Fin k))
    (K η : ℝ) (hK : 0 < K) (hS : 1 ≤ S.card) (hSK : (S.card : ℝ) < K) (hSk : S.card < k)
    (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) :
    1 + (InformationTheory.chiSqDiv
      (spikedMixtureMeasure n S K η hK hSk hη0 hη)
      (plateauNullMeasure n S K hK hSK.le hSk)).toReal ≤
      Real.exp ((n : ℝ) * ((η / K) ^ 2 / (1 - (S.card : ℝ) / K))) *
        (1 + (Real.exp ((n : ℝ) * (η ^ 2 / K)) - 1) / (S.card : ℝ)) := by
  rw [one_add_chiSqDiv_spikedMixtureMeasure_eq n S K η hK hS hSK hSk hη0 hη]
  set A : ℝ := η ^ 2 / K
  set B : ℝ := (η / K) ^ 2 / (1 - (S.card : ℝ) / K)
  have h1SK : 0 < 1 - (S.card : ℝ) / K := sub_pos.mpr ((div_lt_one hK).mpr hSK)
  have hA : 0 ≤ A := div_nonneg (sq_nonneg η) hK.le
  have hB : 0 ≤ B := div_nonneg (sq_nonneg (η / K)) h1SK.le
  have hr1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hr0 : (0 : ℝ) < (S.card : ℝ) := by linarith
  have h1r_nn : 0 ≤ 1 - 1 / (S.card : ℝ) := sub_nonneg.mpr ((div_le_one hr0).mpr hr1)
  have hAB_le : (1 + A + B) ^ n ≤ Real.exp ((n : ℝ) * B) * Real.exp ((n : ℝ) * A) := by
    have h1 : 1 + A + B ≤ Real.exp B * Real.exp A := by
      calc
        1 + A + B ≤ (1 + B) * (1 + A) := by nlinarith
        _ ≤ Real.exp B * Real.exp A :=
          mul_le_mul (by linarith [Real.add_one_le_exp B])
            (by linarith [Real.add_one_le_exp A]) (by positivity) (by positivity)
    calc
      (1 + A + B) ^ n ≤ (Real.exp B * Real.exp A) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp ((n : ℝ) * B) * Real.exp ((n : ℝ) * A) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hB_le : (1 + B) ^ n ≤ Real.exp ((n : ℝ) * B) := by
    calc
      (1 + B) ^ n ≤ (Real.exp B) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp B]) n
      _ = Real.exp ((n : ℝ) * B) := (Real.exp_nat_mul B n).symm
  calc
    (1 / (S.card : ℝ)) * (1 + A + B) ^ n + (1 - 1 / (S.card : ℝ)) * (1 + B) ^ n
      ≤ (1 / (S.card : ℝ)) * (Real.exp ((n : ℝ) * B) * Real.exp ((n : ℝ) * A)) +
          (1 - 1 / (S.card : ℝ)) * Real.exp ((n : ℝ) * B) :=
        add_le_add (mul_le_mul_of_nonneg_left hAB_le (by positivity))
          (mul_le_mul_of_nonneg_left hB_le h1r_nn)
    _ = Real.exp ((n : ℝ) * B) * (1 + (Real.exp ((n : ℝ) * A) - 1) / (S.card : ℝ)) := by
        field_simp [hr0.ne']; ring

/-- **Second exponential upper bound on the mixture $\chi^2$-divergence**: for $0 < K$ and
$1 \le |S| \le K / 2$,
$1 + \chi^2(Q \Vert p_0^{\otimes n}) \le e^{2 n \eta^2 / K^2} (1 + (e^{n \eta^2 / K} - 1) / |S|)$.
-/
theorem one_add_chiSqDiv_spikedMixtureMeasure_le {k : ℕ} (n : ℕ) (S : Finset (Fin k))
    (K η : ℝ) (hK : 0 < K) (hS : 1 ≤ S.card) (hSK : (S.card : ℝ) ≤ K / 2) (hSk : S.card < k)
    (hη0 : 0 ≤ η) (hη : η ≤ K - (S.card : ℝ)) :
    1 + (InformationTheory.chiSqDiv
      (spikedMixtureMeasure n S K η hK hSk hη0 hη)
      (plateauNullMeasure n S K hK (by linarith) hSk)).toReal ≤
      Real.exp (2 * (n : ℝ) * η ^ 2 / K ^ 2) *
        (1 + (Real.exp ((n : ℝ) * η ^ 2 / K) - 1) / (S.card : ℝ)) := by
  have hSK_lt : (S.card : ℝ) < K := by linarith
  refine (one_add_chiSqDiv_spikedMixtureMeasure_le_exp_mul
    n S K η hK hS hSK_lt hSk hη0 hη).trans ?_
  have hB := floor_corr_le_two_mul_sq S K η hK hSK
  have hexp_le : Real.exp ((n : ℝ) * ((η / K) ^ 2 / (1 - (S.card : ℝ) / K))) ≤
      Real.exp (2 * (n : ℝ) * η ^ 2 / K ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      (n : ℝ) * ((η / K) ^ 2 / (1 - (S.card : ℝ) / K)) ≤ (n : ℝ) * (2 * (η / K) ^ 2) :=
        mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg n)
      _ = 2 * (n : ℝ) * η ^ 2 / K ^ 2 := by ring
  have hr0 : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbrack_nn : 0 ≤ 1 + (Real.exp ((n : ℝ) * η ^ 2 / K) - 1) / (S.card : ℝ) := by
    have : 0 ≤ Real.exp ((n : ℝ) * η ^ 2 / K) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    positivity
  rw [show (n : ℝ) * (η ^ 2 / K) = (n : ℝ) * η ^ 2 / K by ring]
  exact mul_le_mul_of_nonneg_right hexp_le hbrack_nn

end Papers.arxiv_2610_28581

end
