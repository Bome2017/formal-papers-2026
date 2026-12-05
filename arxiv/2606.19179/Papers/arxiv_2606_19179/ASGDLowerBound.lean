module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Depen Morwani, Alexandru Meterez, Pranav
   Nair, Sham Kakade, "Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum
   Methods", arXiv:2606.19179 (v1), https://arxiv.org/abs/2606.19179. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19179.ASGDStabilitySecular
public import Papers.arxiv_2606_19179.HeavyBallLowerBound
public import Papers.arxiv_2606_19179.SpectralSetup
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Accelerated SGD Minibatch Spectral-Radius Lower Bound under Power-Law Spectra

This module formalizes the stochastic secular lower bound at $s = 1$, descending power-law tail
sums, threshold-cardinality branch bounds (`\zeta \ge 1`, `k = 0`, `k > d / 2`, and `1 \le k \le
d / 2`), the $(\zeta, k)$ crossover optimization across batch regimes, the power-law spectral-radius
lower bound for Accelerated SGD, and the critical batch-size comparison between `asgdCritBatch` and
`hbCritBatch` under standard Lean axioms (`arXiv:2606.19179v1`, Section 4.2 and Appendix B.2–B.3).

## Main declarations

- `Papers.«arxiv-2606.19179».asgdSmallSet`, `Papers.«arxiv-2606.19179».asgdLargeSet`,
  `Papers.«arxiv-2606.19179».asgdSecularFn_one_lower`, `Papers.«arxiv-2606.19179».eq_asgd_F1_lower`:
  small/large eigenvalue partition and four-term secular lower bound at `s = 1`.
- `Papers.«arxiv-2606.19179».sum_S_powerlaw_lower`, `Papers.«arxiv-2606.19179».asgd_step_cap_stoch`,
  `Papers.«arxiv-2606.19179».asgd_gap_zeta_ge_one`, `Papers.«arxiv-2606.19179».asgd_gap_card_zero`,
  `Papers.«arxiv-2606.19179».asgd_gap_card_gt_half`,
  `Papers.«arxiv-2606.19179».asgd_gap_small_zeta`: power-law tail sum lower bound, stochastic
  step-size cap, and exhaustive cardinality/$\zeta$ branch bounds.
- `Papers.«arxiv-2606.19179».asgdPowerLawRate`, `Papers.«arxiv-2606.19179».asgdPowerLawConst`,
  `Papers.«arxiv-2606.19179».thm_asgd_powerlaw`,
  `Papers.«arxiv-2606.19179».thm_asgd_powerlaw_exact`: three-regime power-law lower bound on
  `asgdOptimalSpectralRadius` and `asgdOptimalSpectralRadiusExact`.
- `Papers.«arxiv-2606.19179».asgdCritBatch`, `Papers.«arxiv-2606.19179».cor_asgd_earlier_than_hb`,
  `Papers.«arxiv-2606.19179».cor_asgd_critBatch_ratio`: critical batch size `d^{1/2}` and ratio
  bounds `hbCritBatch / asgdCritBatch ≍ d^{(a-1)/2}`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2606.19179v1`):
- Section 4.2 (`\label{thm:asgd-powerlaw}`, lines 573–589; `\label{cor:asgd-earlier-than-hb}`,
  lines 594–614).
- Appendix B.2–B.3 (`\label{eq:asgd-F1-lower-hbstyle}`, `\label{eq:asgd-step-cap-stoch-hbstyle}`,
  lines 1742–1997; crossover proof of `\label{thm:asgd-powerlaw}`, lines 1999–2272).

-/

public section
namespace Papers.arxiv_2606_19179
open scoped Matrix MatrixOrder BigOperators

section SecularLowerBound
variable {d : ℕ}
/-- Small-eigenvalue index set `{i : Fin d | β * η * ζ * lam i ≤ 1 - β}`. -/
noncomputable def asgdSmallSet (lam : Fin d → ℝ) (η β ζ : ℝ) : Finset (Fin d) :=
  @Finset.filter (Fin d) (fun i ↦ β * η * ζ * lam i ≤ 1 - β) (Classical.decPred _) Finset.univ
theorem asgdSmallSet_def : asgdSmallSet (d := d) = fun lam η β ζ ↦
    @Finset.filter (Fin d) (fun i ↦ β * η * ζ * lam i ≤ 1 - β)
      (Classical.decPred _) Finset.univ := by rfl
@[simp] theorem asgdSmallSet_apply (lam : Fin d → ℝ) (η β ζ : ℝ) : asgdSmallSet lam η β ζ =
    @Finset.filter (Fin d) (fun i ↦ β * η * ζ * lam i ≤ 1 - β)
      (Classical.decPred _) Finset.univ := by rfl
theorem mem_asgdSmallSet {lam : Fin d → ℝ} {η β ζ : ℝ} {i : Fin d} :
    i ∈ asgdSmallSet lam η β ζ ↔ β * η * ζ * lam i ≤ 1 - β := by simp
/-- Large-eigenvalue index set `{i : Fin d | 1 - β < β * η * ζ * lam i}`. -/
noncomputable def asgdLargeSet (lam : Fin d → ℝ) (η β ζ : ℝ) : Finset (Fin d) :=
  @Finset.filter (Fin d) (fun i ↦ 1 - β < β * η * ζ * lam i) (Classical.decPred _) Finset.univ
theorem asgdLargeSet_def : asgdLargeSet (d := d) = fun lam η β ζ ↦
    @Finset.filter (Fin d) (fun i ↦ 1 - β < β * η * ζ * lam i)
      (Classical.decPred _) Finset.univ := by rfl
@[simp] theorem asgdLargeSet_apply (lam : Fin d → ℝ) (η β ζ : ℝ) : asgdLargeSet lam η β ζ =
    @Finset.filter (Fin d) (fun i ↦ 1 - β < β * η * ζ * lam i)
      (Classical.decPred _) Finset.univ := by rfl
theorem mem_asgdLargeSet {lam : Fin d → ℝ} {η β ζ : ℝ} {i : Fin d} :
    i ∈ asgdLargeSet lam η β ζ ↔ 1 - β < β * η * ζ * lam i := by simp
theorem disjoint_asgdSmallSet_asgdLargeSet (lam : Fin d → ℝ) (η β ζ : ℝ) :
    Disjoint (asgdSmallSet lam η β ζ) (asgdLargeSet lam η β ζ) :=
  Finset.disjoint_left.mpr fun _ a b ↦ by linarith [mem_asgdSmallSet.mp a, mem_asgdLargeSet.mp b]
theorem asgdSmallSet_union_asgdLargeSet (lam : Fin d → ℝ) (η β ζ : ℝ) :
    asgdSmallSet lam η β ζ ∪ asgdLargeSet lam η β ζ = Finset.univ := by
  classical
  ext i; simp only [Finset.mem_union, mem_asgdSmallSet, mem_asgdLargeSet, Finset.mem_univ, iff_true]
  exact le_or_gt (β * η * ζ * lam i) (1 - β)
theorem card_asgdSmallSet_add_card_asgdLargeSet (lam : Fin d → ℝ) (η β ζ : ℝ) :
    (asgdSmallSet lam η β ζ).card + (asgdLargeSet lam η β ζ).card = d := by
  classical
  have hd := Finset.card_union_of_disjoint (disjoint_asgdSmallSet_asgdLargeSet lam η β ζ)
  rw [asgdSmallSet_union_asgdLargeSet, Finset.card_univ, Fintype.card_fin] at hd; exact hd.symm
/-- Nonemptiness of `asgdLargeSet` forces `0 < β` whenever `0 ≤ β < 1`. -/
theorem pos_beta_of_asgdLargeSet_nonempty {lam : Fin d → ℝ} {η β ζ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hne : (asgdLargeSet lam η β ζ).Nonempty) : 0 < β := by
  rcases hne with ⟨i, hi⟩; rw [mem_asgdLargeSet] at hi; rcases eq_or_lt_of_le hβ0 with rfl | hpos
  · simp only [zero_mul] at hi; linarith
  · exact hpos
/-- Lower bound on `asgdSecularFn` at `s = 1` within the deterministic stability band. -/
theorem asgdSecularFn_one_lower [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {B : ℕ} {η β ζ : ℝ} (hB : 0 < B) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hη_max : η < 2 * (1 + β) / ((1 - β + ζ * (1 + β)) * eigMax hH.1)) :
    let lam := sortedEigenvalues hH.1; let S := asgdSmallSet lam η β ζ
    let Sc := asgdLargeSet lam η β ζ
    (η / (4 * (B : ℝ))) * (∑ i ∈ S, lam i) + (η * ζ / (4 * (B : ℝ))) * H.trace +
      (η * (1 - β) / (4 * (B : ℝ) * (1 + β))) * (∑ i ∈ Sc, lam i) +
      (if Sc.Nonempty then (1 - β) * (1 + ζ) / (4 * (B : ℝ) * β * ζ) * (Sc.card : ℝ) else 0) ≤
      asgdSecularFn lam η β ζ B 1 := by
  classical
  intro lam S Sc; have h1b : 0 < 1 - β := sub_pos.mpr hβ1; have h1bp : 0 < 1 + β := (by linarith)
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hcoef : 0 < 1 - β + ζ * (1 + β) := (by positivity)
  have hmax_prod := (lt_div_iff₀ (mul_pos hcoef (eigMax_pos hH))).mp hη_max
  let N : Fin d → ℝ := fun i ↦ (1 - β ^ 2) * (1 + ζ) + β * η * ζ * lam i * (ζ + 1 - β + β * ζ)
  let x : Fin d → ℝ := fun i ↦ (1 - β) + β * η * ζ * lam i
  have hN_nn (i : Fin d) : 0 ≤ N i := by
    have := pos_sortedEigenvalues hH i; have : 0 ≤ β * η * ζ * lam i := (by positivity)
    dsimp only [N]; nlinarith
  have hx_pos (i : Fin d) : 0 < x i := by
    have := pos_sortedEigenvalues hH i; exact add_pos_of_pos_of_nonneg h1b (by positivity)
  have hF1 := asgdSecularFn_one_eq B (fun i ↦ (pos_sortedEigenvalues hH i).ne') hη.ne' hβ1.ne hζ
  have hstep1 : (η / (2 * (B : ℝ) * (1 + β))) * (∑ i : Fin d, lam i * (N i / x i)) ≤
      asgdSecularFn lam η β ζ B 1 := by
    rw [hF1, show η / (2 * (B : ℝ) * (1 + β)) = (η / (B : ℝ)) * (1 / (2 * (1 + β))) by field_simp,
      mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have hlam_pos : 0 < lam i := pos_sortedEigenvalues hH i
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sortedEigenvalues_le_eigMax hH.1 i) hη.le) hcoef.le
    have hy_le : 2 * (1 + β) - η * lam i * (1 - β + ζ * (1 + β)) ≤ 2 * (1 + β) := by
      have : 0 < η * lam i * (1 - β + ζ * (1 + β)) := (by positivity); linarith
    rw [show 1 / (2 * (1 + β)) * (lam i * (N i / x i)) =
      lam i * (N i / (x i * (2 * (1 + β)))) by have := (hx_pos i).ne'; field_simp]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hN_nn i)
      (mul_pos (hx_pos i) (by linarith))
      (mul_le_mul_of_nonneg_left hy_le (hx_pos i).le)) hlam_pos.le
  have hS_bound : (η * (1 + ζ) / (4 * (B : ℝ))) * (∑ i ∈ S, lam i) ≤
      (η / (2 * (B : ℝ) * (1 + β))) * ∑ i ∈ S, lam i * (N i / x i) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hlam_pos : 0 < lam i := pos_sortedEigenvalues hH i; have hi_le := mem_asgdSmallSet.mp hi
    have hN_ge : (1 - β ^ 2) * (1 + ζ) ≤ N i := by
      have : 0 ≤ β * η * ζ * lam i := (by positivity); dsimp only [N]; nlinarith
    have hNx : (1 + β) * (1 + ζ) / 2 ≤ N i / x i :=
      (show (1 + β) * (1 + ζ) / 2 = ((1 - β ^ 2) * (1 + ζ)) / (2 * (1 - β)) by
        have := h1b.ne'; field_simp; ring).trans_le
        ((div_le_div_of_nonneg_right hN_ge (by positivity)).trans
          (div_le_div_of_nonneg_left (by nlinarith) (hx_pos i) (by dsimp only [x]; linarith)))
    exact (show η * (1 + ζ) / (4 * (B : ℝ)) * lam i =
        (η / (2 * (B : ℝ) * (1 + β))) * (lam i * ((1 + β) * (1 + ζ) / 2)) by
      field_simp; ring).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNx hlam_pos.le) (by positivity))
  have hSc_bound : (η * ζ / (4 * (B : ℝ))) * (∑ i ∈ Sc, lam i) +
      (η * (1 - β) / (4 * (B : ℝ) * (1 + β))) * (∑ i ∈ Sc, lam i) +
      (if Sc.Nonempty then (1 - β) * (1 + ζ) / (4 * (B : ℝ) * β * ζ) * (Sc.card : ℝ) else 0) ≤
      (η / (2 * (B : ℝ) * (1 + β))) * ∑ i ∈ Sc, lam i * (N i / x i) := by
    split_ifs with hne
    · have hβpos := pos_beta_of_asgdLargeSet_nonempty hβ0 hβ1 hne
      rw [show (1 - β) * (1 + ζ) / (4 * (B : ℝ) * β * ζ) * (Sc.card : ℝ) =
          ∑ _i ∈ Sc, (1 - β) * (1 + ζ) / (4 * (B : ℝ) * β * ζ) by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm], Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hlam_pos : 0 < lam i := pos_sortedEigenvalues hH i; have hi_gt := mem_asgdLargeSet.mp hi
      have hNx := div_le_div_of_nonneg_left (hN_nn i) (hx_pos i)
        (show x i ≤ 2 * (β * η * ζ * lam i) by dsimp only [x]; linarith)
      exact (show η * ζ / (4 * (B : ℝ)) * lam i + η * (1 - β) / (4 * (B : ℝ) * (1 + β)) * lam i +
            (1 - β) * (1 + ζ) / (4 * (B : ℝ) * β * ζ) =
          (η / (2 * (B : ℝ) * (1 + β))) * (lam i * (N i / (2 * (β * η * ζ * lam i)))) by
        dsimp only [N]; have := hβpos.ne'; have := hζ.ne'; have := hη.ne'
        have := hlam_pos.ne'; field_simp; ring).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNx hlam_pos.le) (by positivity))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
  have hdisj := disjoint_asgdSmallSet_asgdLargeSet lam η β ζ
  have hunion := asgdSmallSet_union_asgdLargeSet lam η β ζ
  have htr : (∑ i ∈ S, lam i) + (∑ i ∈ Sc, lam i) = H.trace := by
    rw [← Finset.sum_union hdisj, hunion, sum_sortedEigenvalues_eq_trace hH.1]
  rw [← hunion, Finset.sum_union hdisj, mul_add] at hstep1
  linarith [show (η / (4 * (B : ℝ))) * (∑ i ∈ S, lam i) + (η * ζ / (4 * (B : ℝ))) * H.trace =
    (η * (1 + ζ) / (4 * (B : ℝ))) * (∑ i ∈ S, lam i) +
      (η * ζ / (4 * (B : ℝ))) * (∑ i ∈ Sc, lam i) by rw [← htr]; ring]
/-- Stochastic secular lower bound at `s = 1` under `asgdSpectralRadius H hH.1 η β ζ B ≤ 1`. -/
theorem eq_asgd_F1_lower [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {B : ℕ} {η β ζ : ℝ} (hB : 0 < B) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hstab : asgdSpectralRadius H hH.1 η β ζ B ≤ 1) :
    let lam := sortedEigenvalues hH.1; let S := asgdSmallSet lam η β ζ
    let Sc := asgdLargeSet lam η β ζ
    (η / (4 * (B : ℝ))) * (∑ i ∈ S, lam i) + (η * ζ / (4 * (B : ℝ))) * H.trace +
      (η * (1 - β) / (4 * (B : ℝ) * (1 + β))) * (∑ i ∈ Sc, lam i) +
      (if Sc.Nonempty then
        (1 - β) * (1 + ζ) / (4 * (B : ℝ) * β * ζ) * (Sc.card : ℝ) else 0) ≤ 1 := by
  rw [asgdSpectralRadius_def] at hstab; exact (asgdSecularFn_one_lower hH hB hβ0 hβ1 hζ hη
    (asgd_det_strict_of_stoch_stable hH hB hβ0 hβ1 hζ hη hstab)).trans
    (asgd_secular_le_one_of_stable hH hB hβ0 hβ1 hζ hη hstab)
private lemma f1_two_term_le_one [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {B : ℕ} {η β ζ : ℝ} (hB : 0 < B) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hstab : asgdSpectralRadius H hH.1 η β ζ B ≤ 1) :
    (η / (4 * (B : ℝ))) *
        (∑ i ∈ asgdSmallSet (sortedEigenvalues hH.1) η β ζ, sortedEigenvalues hH.1 i) +
      (η * ζ / (4 * (B : ℝ))) * H.trace ≤ 1 := by
  let lam := sortedEigenvalues hH.1; let Sc := asgdLargeSet lam η β ζ
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hF1 := eq_asgd_F1_lower hH hB hβ0 hβ1 hζ hη hstab; dsimp only at hF1
  have hSc1 : 0 ≤ (η * (1 - β) / (4 * (B : ℝ) * (1 + β))) * ∑ i ∈ Sc, lam i :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ nonneg_sortedEigenvalues hH.posSemidef i)
  have hSc2 : 0 ≤ (if Sc.Nonempty then
      (1 - β) * (1 + ζ) / (4 * (B : ℝ) * β * ζ) * (Sc.card : ℝ) else 0) := by
    split_ifs with hne
    · have := pos_beta_of_asgdLargeSet_nonempty hβ0 hβ1 hne; positivity
    · exact le_rfl
  linarith
end SecularLowerBound

section PowerLawTailAndBranches
variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {a c₁ c₂ η β ζ : ℝ} {B : ℕ}
private lemma card_filter_Ico {s k : ℕ} (hsk : s + k ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ s ≤ i.1 ∧ i.1 < s + k).card = k := by
  have heq : (Finset.univ.filter fun i : Fin d ↦ s ≤ i.1 ∧ i.1 < s + k) =
      Finset.univ.image (fun j : Fin k ↦ (⟨s + j.1, by have := j.2; omega⟩ : Fin d)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨i.1 - s, by omega⟩, Fin.ext (by dsimp only; omega)⟩,
      fun ⟨j, hj⟩ ↦ by subst hj; have := j.2; dsimp only; omega⟩
  rw [heq, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ Fin.ext (by
    have := Fin.mk.inj h; omega)), Finset.card_univ, Fintype.card_fin]
private lemma gap_le_det_gap_bound [NeZero d] (hH : H.PosDef) (B : ℕ) (hβ1 : β < 1)
    (hζ : 0 < ζ) (hη : 0 < η) : 1 - asgdSpectralRadius H hH.1 η β ζ B ≤
      min (4 * η * eigMin hH.1 * (1 + ζ)) ((1 - β) + η * β * ζ * eigMin hH.1) := by
  have hdet : gelfandRadius (asgdDetSymmOp H η β ζ) ≤ asgdSpectralRadius H hH.1 η β ζ B := by
    rw [asgdSpectralRadius_def]; exact asgd_det_upper_bound hH.posSemidef η β ζ B
  exact (sub_le_sub_left hdet 1).trans (asgd_det_gap_bound hH hβ1 hζ hη)
private lemma one_le_two_rpow (ha : 1 < a) : 1 ≤ (2 : ℝ) ^ a := by
  rw [← Real.rpow_zero 2]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
private lemma one_sub_beta_le_of_mem_largeSet {lam : Fin d → ℝ} {i : Fin d}
    (hi : i ∈ asgdLargeSet lam η β ζ) (hβ1 : β < 1) (hη : 0 < η) (hζ : 0 < ζ)
    (hlam : 0 < lam i) : 1 - β ≤ η * ζ * lam i := by
  have hle := mul_le_of_le_one_left (mul_pos (mul_pos hη hζ) hlam).le hβ1.le
  linarith [(mem_asgdLargeSet.mp hi).le, show β * η * ζ * lam i = β * (η * ζ * lam i) by ring]
private lemma beta_eigMin_le [NeZero d] (hpow : IsPowerLawSpectrum H a c₁ c₂)
    (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η) :
    η * β * ζ * eigMin hpow.posDef.1 ≤ c₂ * η * ζ * (d : ℝ) ^ (-a) := by
  have h1 : η * β * ζ * eigMin hpow.posDef.1 ≤ η * ζ * eigMin hpow.posDef.1 := by
    rw [show η * β * ζ * eigMin hpow.posDef.1 = β * (η * ζ * eigMin hpow.posDef.1) by ring]
    exact mul_le_of_le_one_left (mul_pos (mul_pos hη hζ) (eigMin_pos hpow.posDef)).le hβ1.le
  have h2 := mul_le_mul_of_nonneg_left (powerLaw_spectrum_bounds hpow).2.1.2
    (show 0 ≤ η * ζ by positivity)
  linarith [show η * ζ * (c₂ * (d : ℝ) ^ (-a)) = c₂ * η * ζ * (d : ℝ) ^ (-a) by ring]
private lemma exists_mem_largeSet_ge {lam : Fin d → ℝ} (hk : 1 ≤ (asgdLargeSet lam η β ζ).card) :
    ∃ i ∈ asgdLargeSet lam η β ζ, (asgdLargeSet lam η β ζ).card - 1 ≤ i.1 := by
  classical
  let k := (asgdLargeSet lam η β ζ).card
  have hk_le : k ≤ d := by
    simpa [k, Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (asgdLargeSet lam η β ζ)
  let Top : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 ≤ i.1 ∧ i.1 < 0 + (k - 1)
  have hnot : ¬ asgdLargeSet lam η β ζ ⊆ Top := fun hsub ↦ by
    have h1 : k ≤ Top.card := Finset.card_le_card hsub
    have h2 : Top.card = k - 1 := card_filter_Ico (by omega); omega
  obtain ⟨i, hi, hiTop⟩ := Finset.not_subset.mp hnot
  exact ⟨i, hi, Nat.le_of_not_lt fun hlt ↦ hiTop
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.zero_le _, (Nat.zero_add (k - 1)).symm ▸ hlt⟩)⟩
private lemma eigMin_four_le [NeZero d] (hpow : IsPowerLawSpectrum H a c₁ c₂) (hζ : 0 < ζ)
    (hη : 0 < η) : 4 * η * eigMin hpow.posDef.1 * (1 + ζ) ≤ 4 * c₂ * η * (1 + ζ) * (d : ℝ) ^ (-a) :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (powerLaw_spectrum_bounds hpow).2.1.2
    (show 0 ≤ 4 * η by positivity)) (show 0 ≤ 1 + ζ by positivity)).trans_eq (by ring)
private lemma le_four_B_div {X : ℝ} (hc₁ : 0 < c₁) (hB : 0 < B) (hX : 0 ≤ X)
    (htr : c₁ ≤ H.trace) (h : (X / (4 * (B : ℝ))) * H.trace ≤ 1) : X ≤ 4 * (B : ℝ) / c₁ := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have h1 := mul_le_mul_of_nonneg_left htr (show 0 ≤ X / (4 * (B : ℝ)) by positivity)
  rw [le_div_iff₀ hc₁]; refine (div_le_one (show 0 < 4 * (B : ℝ) by positivity)).mp ?_
  linarith [show (X * c₁) / (4 * (B : ℝ)) = (X / (4 * (B : ℝ))) * c₁ by ring]
private lemma step_cap_trace [NeZero d] (hpow : IsPowerLawSpectrum H a c₁ c₂) (hB : 0 < B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hstab : asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 1) : η * ζ ≤ 4 * (B : ℝ) / c₁ := by
  let lam := sortedEigenvalues hpow.posDef.1
  have hF1 := f1_two_term_le_one hpow.posDef hB hβ0 hβ1 hζ hη hstab
  have hS_nn : 0 ≤ (η / (4 * (B : ℝ))) * ∑ i ∈ asgdSmallSet lam η β ζ, lam i :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ nonneg_sortedEigenvalues hpow.posDef.posSemidef i)
  exact le_four_B_div hpow.c₁_pos hB (by positivity)
    (powerLaw_spectrum_bounds hpow).2.2.1 (by linarith)
private lemma step_cap_det [NeZero d] (hpow : IsPowerLawSpectrum H a c₁ c₂) (hB : 0 < B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hstab : asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 1) : η * ζ ≤ 4 / c₁ := by
  rw [asgdSpectralRadius_def] at hstab; have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hden : ζ * c₁ ≤ (1 - β + ζ * (1 + β)) * eigMax hpow.posDef.1 :=
    mul_le_mul (by nlinarith) (powerLaw_spectrum_bounds hpow).1.1 hpow.c₁_pos.le (by positivity)
  have hprod := (lt_div_iff₀ (mul_pos (by positivity) (eigMax_pos hpow.posDef))).mp
    (asgd_det_strict_of_stoch_stable hpow.posDef hB hβ0 hβ1 hζ hη hstab)
  rw [le_div_iff₀ hpow.c₁_pos]; linarith [mul_le_mul_of_nonneg_left hden hη.le]
/-- Descending power-law tail lower bound for `1 ≤ (asgdLargeSet lam η β ζ).card ≤ d / 2`. -/
theorem sum_S_powerlaw_lower (hpow : IsPowerLawSpectrum H a c₁ c₂)
    (hk1 : 1 ≤ (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card)
    (hk2 : (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card ≤ d / 2) :
    let lam := sortedEigenvalues hpow.posDef.1; let S := asgdSmallSet lam η β ζ
    let k := (asgdLargeSet lam η β ζ).card
    c₁ * (2 : ℝ) ^ (-a) * (k : ℝ) ^ (1 - a) ≤ ∑ i ∈ S, lam i := by
  classical
  intro lam S k; change 1 ≤ k at hk1; change k ≤ d / 2 at hk2; have hk_lt : k < d := (by omega)
  let T : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ k ≤ i.1
  have hT_card : T.card = d - k := by
    rw [show T = Finset.univ.filter fun i : Fin d ↦ k ≤ i.1 ∧ i.1 < k + (d - k) by
      ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h, by have := i.2; omega⟩, And.left⟩, card_filter_Ico (by omega)]
  have hsdiff_card : (S \ T).card = (T \ S).card := by
    have h2 : S.card + k = d := card_asgdSmallSet_add_card_asgdLargeSet lam η β ζ
    have hS := Finset.card_inter_add_card_sdiff S T; have hT := Finset.card_inter_add_card_sdiff T S
    rw [Finset.inter_comm T S] at hT; omega
  let ik : Fin d := ⟨k, hk_lt⟩
  have hswap : (∑ j ∈ T, lam j) ≤ ∑ i ∈ S, lam i := by
    have hTS_le : (∑ j ∈ T \ S, lam j) ≤ ∑ i ∈ S \ T, lam i :=
      (Finset.sum_le_sum fun j hj ↦ antitone_sortedEigenvalues hpow.posDef.1
        (Fin.le_def.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2)).trans
        ((by simp only [Finset.sum_const, hsdiff_card] :
            (∑ _j ∈ T \ S, lam ik) = ∑ _i ∈ S \ T, lam ik).trans_le
          (Finset.sum_le_sum fun i hi ↦ antitone_sortedEigenvalues hpow.posDef.1
            (Fin.le_def.mpr (Nat.le_of_lt (Nat.lt_of_not_ge fun h ↦
              (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))))))
    have hS_sp := Finset.sum_union (f := lam) (Finset.disjoint_sdiff_inter S T)
    have hT_sp := Finset.sum_union (f := lam) (Finset.disjoint_sdiff_inter T S)
    rw [Finset.sdiff_union_inter] at hS_sp hT_sp; rw [Finset.inter_comm T S] at hT_sp; linarith
  let U : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ k ≤ j.1 ∧ j.1 < k + k
  have hU_le_T := Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩ : U ⊆ T)
    fun j _ _ ↦ nonneg_sortedEigenvalues hpow.posDef.posSemidef j
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hterm : ∀ j ∈ U, c₁ * (2 * (k : ℝ)) ^ (-a) ≤ lam j := fun j hj ↦
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast (show j.1 + 1 ≤ 2 * k by have := (Finset.mem_filter.mp hj).2.2; omega))
      (by linarith [hpow.one_lt_a])) hpow.c₁_pos.le).trans (hpow.lower j)
  have hU_lower : c₁ * (2 : ℝ) ^ (-a) * (k : ℝ) ^ (1 - a) ≤ ∑ j ∈ U, lam j := by
    rw [show (k : ℝ) ^ (1 - a) = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-a) by
      rw [← Real.rpow_add hk_pos, show (1 : ℝ) + -a = 1 - a by ring]]
    exact (show c₁ * (2 : ℝ) ^ (-a) * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-a)) =
        ∑ _j ∈ U, c₁ * (2 * (k : ℝ)) ^ (-a) by
      rw [Finset.sum_const, card_filter_Ico (s := k) (k := k) (by omega), nsmul_eq_mul,
        Real.rpow_one, Real.mul_rpow zero_le_two hk_pos.le]; ring).trans_le
      (Finset.sum_le_sum hterm)
  exact (hU_lower.trans hU_le_T).trans hswap
/-- Stochastic step-size cap `η * (k ^ (1 - a) + ζ) ≤ (4 * 2 ^ a / c₁) * B` for `1 ≤ k ≤ d / 2`. -/
theorem asgd_step_cap_stoch [NeZero d] (hpow : IsPowerLawSpectrum H a c₁ c₂) (hB : 0 < B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hstab : asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 1)
    (hk1 : 1 ≤ (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card)
    (hk2 : (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card ≤ d / 2) :
    let k := (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card
    η * ((k : ℝ) ^ (1 - a) + ζ) ≤ (4 * (2 : ℝ) ^ a / c₁) * (B : ℝ) := by
  intro k; have hc₁ : 0 < c₁ := hpow.c₁_pos; have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hF1 := f1_two_term_le_one hpow.posDef hB hβ0 hβ1 hζ hη hstab
  have hS_lo := sum_S_powerlaw_lower hpow hk1 hk2; dsimp only at hS_lo
  have h2a_le : (2 : ℝ) ^ (-a) ≤ 1 := by
    rw [← Real.rpow_zero 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hpow.one_lt_a])
  have htr_lo := (mul_le_of_le_one_right hc₁.le h2a_le).trans (powerLaw_spectrum_bounds hpow).2.2.1
  have hprod : η * ((k : ℝ) ^ (1 - a) + ζ) * (c₁ * (2 : ℝ) ^ (-a)) ≤ 4 * (B : ℝ) := by
    refine (div_le_one (by positivity)).mp ?_
    have h1 := mul_le_mul_of_nonneg_left hS_lo (show 0 ≤ η / (4 * (B : ℝ)) by positivity)
    have h2 := mul_le_mul_of_nonneg_left htr_lo (show 0 ≤ η * ζ / (4 * (B : ℝ)) by positivity)
    linarith [show (η * ((k : ℝ) ^ (1 - a) + ζ) * (c₁ * (2 : ℝ) ^ (-a))) / (4 * (B : ℝ)) =
      (η / (4 * (B : ℝ))) * (c₁ * (2 : ℝ) ^ (-a) * (k : ℝ) ^ (1 - a)) +
        (η * ζ / (4 * (B : ℝ))) * (c₁ * (2 : ℝ) ^ (-a)) by ring]
  have h2neg : (2 : ℝ) ^ a * (2 : ℝ) ^ (-a) = 1 := (by rw [← Real.rpow_add two_pos]; norm_num)
  refine le_of_mul_le_mul_right (hprod.trans_eq ?_) (show 0 < c₁ * (2 : ℝ) ^ (-a) by positivity)
  calc 4 * (B : ℝ) = (4 * ((2 : ℝ) ^ a * (2 : ℝ) ^ (-a))) * (c₁ / c₁) * (B : ℝ) := by
        rw [h2neg, div_self hc₁.ne']; ring
    _ = (4 * (2 : ℝ) ^ a / c₁) * (B : ℝ) * (c₁ * (2 : ℝ) ^ (-a)) := by ring
/-- Branch `ζ ≥ 1`: spectral-gap upper bounds of order `d ^ (-a)` and `B * d ^ (-a)`. -/
theorem asgd_gap_zeta_ge_one [NeZero d] (hpow : IsPowerLawSpectrum H a c₁ c₂) (hB : 0 < B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ1 : 1 ≤ ζ) (hη : 0 < η)
    (hstab : asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 1) :
    1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ (32 * c₂ / c₁) * (d : ℝ) ^ (-a) ∧
      1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤
        (32 * c₂ / c₁) * (B : ℝ) * (d : ℝ) ^ (-a) := by
  have hζ : 0 < ζ := (by linarith); have hc₂_nn : 0 ≤ c₂ := hpow.c₁_pos.le.trans hpow.c₁_le_c₂
  have hd_nn : 0 ≤ (d : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hbase : 1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 8 * c₂ * (η * ζ) * (d : ℝ) ^ (-a) :=
    ((gap_le_det_gap_bound hpow.posDef B hβ1 hζ hη).trans (min_le_left _ _)).trans
      ((eigMin_four_le hpow hζ hη).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show 1 + ζ ≤ 2 * ζ by linarith)
          (show 0 ≤ 4 * c₂ * η by positivity)) hd_nn).trans_eq (by ring)))
  have hcap_det := step_cap_det hpow hB hβ0 hβ1 hζ hη hstab
  have hcap_tr := step_cap_trace hpow hB hβ0 hβ1 hζ hη hstab
  exact ⟨hbase.trans ((by gcongr : 8 * c₂ * (η * ζ) * (d : ℝ) ^ (-a) ≤
      8 * c₂ * (4 / c₁) * (d : ℝ) ^ (-a)).trans_eq (by ring)),
    hbase.trans ((by gcongr : 8 * c₂ * (η * ζ) * (d : ℝ) ^ (-a) ≤
      8 * c₂ * (4 * (B : ℝ) / c₁) * (d : ℝ) ^ (-a)).trans_eq (by ring))⟩
/-- Branch `k = 0` for `0 < ζ < 1`: spectral-gap bound `(32 * c₂ / c₁) * B * d ^ (-a)`. -/
theorem asgd_gap_card_zero [NeZero d] (hpow : IsPowerLawSpectrum H a c₁ c₂) (hB : 0 < B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hη : 0 < η)
    (hstab : asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 1)
    (hk0 : (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card = 0) :
    1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ (32 * c₂ / c₁) * (B : ℝ) * (d : ℝ) ^ (-a) := by
  classical
  let lam := sortedEigenvalues hpow.posDef.1; have hc₁ : 0 < c₁ := hpow.c₁_pos
  have hc₂ : 0 < c₂ := hc₁.trans_le hpow.c₁_le_c₂
  have hd_nn : 0 ≤ (d : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hS_univ : asgdSmallSet lam η β ζ = Finset.univ := by
    have hu := asgdSmallSet_union_asgdLargeSet lam η β ζ
    rwa [Finset.card_eq_zero.mp hk0, Finset.union_empty] at hu
  have hF1 := f1_two_term_le_one hpow.posDef hB hβ0 hβ1 hζ0 hη hstab
  rw [hS_univ, sum_sortedEigenvalues_eq_trace hpow.posDef.1] at hF1
  have htr_nn : 0 ≤ (η * ζ / (4 * (B : ℝ))) * H.trace :=
    mul_nonneg (by positivity) (trace_pos_of_posDef hpow.posDef).le
  have hη_le := le_four_B_div hc₁ hB hη.le (powerLaw_spectrum_bounds hpow).2.2.1 (by linarith)
  exact (((gap_le_det_gap_bound hpow.posDef B hβ1 hζ0 hη).trans (min_le_left _ _)).trans
    ((eigMin_four_le hpow hζ0 hη).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hη_le (show 0 ≤ 4 * c₂ by positivity))
        (show 1 + ζ ≤ 2 by linarith) (by positivity) (by positivity)) hd_nn))).trans_eq (by ring)
/-- Branch `k > d / 2`: upper bounds on `(1 - β) + η * β * ζ * eigMin` and the spectral gap. -/
theorem asgd_gap_card_gt_half [NeZero d] (hpow : IsPowerLawSpectrum H a c₁ c₂) (hB : 0 < B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hstab : asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 1)
    (hk_gt : d / 2 < (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card) :
    (1 - β) + η * β * ζ * eigMin hpow.posDef.1 ≤ (2 : ℝ) ^ (a + 1) * c₂ * η * ζ * (d : ℝ) ^ (-a) ∧
      1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤
        ((2 : ℝ) ^ (a + 3) * c₂ / c₁) * (B : ℝ) * (d : ℝ) ^ (-a) := by
  let lam := sortedEigenvalues hpow.posDef.1; let k := (asgdLargeSet lam η β ζ).card
  change d / 2 < k at hk_gt; have hc₁ : 0 < c₁ := hpow.c₁_pos
  have hc₂ : 0 < c₂ := hc₁.trans_le hpow.c₁_le_c₂; obtain ⟨i₀, hi₀, hi₀_ge⟩ :=
    exists_mem_largeSet_ge (lam := lam) (η := η) (β := β) (ζ := ζ) (by omega)
  change k - 1 ≤ i₀.1 at hi₀_ge
  have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd2_le : (d : ℝ) / 2 ≤ (i₀.1 : ℝ) + 1 := by
    have h1 : (d : ℝ) ≤ 2 * (k : ℝ) := (by exact_mod_cast (show d ≤ 2 * k by omega))
    have h2 : (k : ℝ) ≤ (i₀.1 : ℝ) + 1 := (by exact_mod_cast (show k ≤ i₀.1 + 1 by omega)); linarith
  have hrpow_le : ((i₀.1 : ℝ) + 1) ^ (-a) ≤ (2 : ℝ) ^ a * (d : ℝ) ^ (-a) :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hd2_le (by linarith [hpow.one_lt_a])).trans_eq (by
      rw [div_eq_mul_inv, Real.mul_rpow hd_pos_r.le (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm])
  have h1b_le : 1 - β ≤ (2 : ℝ) ^ a * c₂ * η * ζ * (d : ℝ) ^ (-a) :=
    (one_sub_beta_le_of_mem_largeSet hi₀ hβ1 hη hζ (pos_sortedEigenvalues hpow.posDef i₀)).trans
      ((mul_le_mul_of_nonneg_left ((hpow.upper i₀).trans
        (mul_le_mul_of_nonneg_left hrpow_le hc₂.le)) (by positivity)).trans_eq (by ring))
  have hterm2_le : η * β * ζ * eigMin hpow.posDef.1 ≤
      (2 : ℝ) ^ a * c₂ * η * ζ * (d : ℝ) ^ (-a) := by
    have h1 := beta_eigMin_le hpow hβ1 hζ hη
    linarith [mul_le_mul_of_nonneg_right (one_le_two_rpow hpow.one_lt_a)
      (show 0 ≤ c₂ * η * ζ * (d : ℝ) ^ (-a) by positivity)]
  have hsum : (1 - β) + η * β * ζ * eigMin hpow.posDef.1 ≤
      (2 : ℝ) ^ (a + 1) * c₂ * η * ζ * (d : ℝ) ^ (-a) := by
    rw [Real.rpow_add two_pos, Real.rpow_one]; linarith
  refine ⟨hsum, ?_⟩
  have hgap := (gap_le_det_gap_bound hpow.posDef B hβ1 hζ hη).trans (min_le_right _ _)
  have hcap_tr := step_cap_trace hpow hB hβ0 hβ1 hζ hη hstab
  have h2a3 : (2 : ℝ) ^ (a + 3) = 4 * (2 : ℝ) ^ (a + 1) := by
    rw [show a + 3 = (a + 1) + 2 by ring, Real.rpow_add two_pos]; norm_num; ring
  exact ((show 1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤
      (2 : ℝ) ^ (a + 1) * c₂ * (η * ζ) * (d : ℝ) ^ (-a) by linarith).trans
    (by gcongr : (2 : ℝ) ^ (a + 1) * c₂ * (η * ζ) * (d : ℝ) ^ (-a) ≤
      (2 : ℝ) ^ (a + 1) * c₂ * (4 * (B : ℝ) / c₁) * (d : ℝ) ^ (-a))).trans_eq (by rw [h2a3]; ring)
/-- Small-`ζ` and four-term spectral-gap upper bounds for `0 < ζ < 1` and `1 ≤ k ≤ d / 2`. -/
theorem asgd_gap_small_zeta [NeZero d] (hpow : IsPowerLawSpectrum H a c₁ c₂) (hB : 0 < B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hη : 0 < η)
    (hstab : asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 1)
    (hk1 : 1 ≤ (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card)
    (hk2 : (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card ≤ d / 2) :
    let k := (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card
    1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤
        8 * c₂ * η * min ((d : ℝ) ^ (-a)) (ζ * (k : ℝ) ^ (-a)) ∧
      1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ (32 * c₂ * (2 : ℝ) ^ a / c₁) *
          min (min ((B : ℝ) * (d : ℝ) ^ (-a) / ((k : ℝ) ^ (1 - a) + ζ)) ((d : ℝ) ^ (-a) / ζ))
            (min ((B : ℝ) * ζ * (k : ℝ) ^ (-a) / ((k : ℝ) ^ (1 - a) + ζ)) ((k : ℝ) ^ (-a))) := by
  intro k; let lam := sortedEigenvalues hpow.posDef.1; change 1 ≤ k at hk1; change k ≤ d / 2 at hk2
  have hc₁ : 0 < c₁ := hpow.c₁_pos; have hc₂ : 0 < c₂ := hc₁.trans_le hpow.c₁_le_c₂
  have hb1 : 4 * η * eigMin hpow.posDef.1 * (1 + ζ) ≤ 8 * c₂ * η * (d : ℝ) ^ (-a) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (powerLaw_spectrum_bounds hpow).2.1.2 (by positivity))
      (by linarith) (by positivity) (by positivity) : 4 * η * eigMin hpow.posDef.1 * (1 + ζ) ≤
        4 * η * (c₂ * (d : ℝ) ^ (-a)) * 2).trans_eq (by ring)
  obtain ⟨i₀, hi₀, hi₀_ge⟩ := exists_mem_largeSet_ge (lam := lam) (η := η) (β := β) (ζ := ζ) hk1
  change k - 1 ≤ i₀.1 at hi₀_ge; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_le_i : (k : ℝ) ≤ (i₀.1 : ℝ) + 1 := (by exact_mod_cast (show k ≤ i₀.1 + 1 by omega))
  have h1b_le : 1 - β ≤ c₂ * η * ζ * (k : ℝ) ^ (-a) := by
    have hrpow := Real.rpow_le_rpow_of_nonpos hk_pos hk_le_i (by linarith [hpow.one_lt_a] : -a ≤ 0)
    exact (one_sub_beta_le_of_mem_largeSet hi₀ hβ1 hη hζ0
      (pos_sortedEigenvalues hpow.posDef i₀)).trans ((mul_le_mul_of_nonneg_left
        ((hpow.upper i₀).trans (mul_le_mul_of_nonneg_left hrpow hc₂.le)) (by positivity)).trans_eq
        (by ring))
  have hd_le_k : (d : ℝ) ^ (-a) ≤ (k : ℝ) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast (show k ≤ d by omega))
      (by linarith [hpow.one_lt_a])
  have hb2 : (1 - β) + η * β * ζ * eigMin hpow.posDef.1 ≤ 8 * c₂ * η * (ζ * (k : ℝ) ^ (-a)) := by
    have ht1 := (beta_eigMin_le hpow hβ1 hζ0 hη).trans
      (mul_le_mul_of_nonneg_left hd_le_k (show 0 ≤ c₂ * η * ζ by positivity))
    have : 0 ≤ c₂ * η * ζ * (k : ℝ) ^ (-a) := (by positivity); linarith
  have hsmall_zeta : 1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤
      8 * c₂ * η * min ((d : ℝ) ^ (-a)) (ζ * (k : ℝ) ^ (-a)) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact (gap_le_det_gap_bound hpow.posDef B hβ1 hζ0 hη).trans (min_le_min hb1 hb2)
  refine ⟨hsmall_zeta, hsmall_zeta.trans ?_⟩
  let K := 32 * c₂ * (2 : ℝ) ^ a / c₁; have hK_nn : 0 ≤ K := (by positivity)
  have hden_pos : 0 < (k : ℝ) ^ (1 - a) + ζ := (by positivity)
  have hcap_st : 8 * c₂ * η ≤ K * ((B : ℝ) / ((k : ℝ) ^ (1 - a) + ζ)) :=
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hden_pos).mpr
      (asgd_step_cap_stoch hpow hB hβ0 hβ1 hζ0 hη hstab hk1 hk2))
      (show 0 ≤ 8 * c₂ by positivity)).trans_eq (by dsimp only [K]; ring)
  have hcap_dt : 8 * c₂ * η ≤ K * (1 / ζ) := by
    have hdt := (le_div_iff₀ hζ0).mpr (step_cap_det hpow hB hβ0 hβ1 hζ0 hη hstab)
    have h2a := mul_le_mul_of_nonneg_right (one_le_two_rpow hpow.one_lt_a)
      (show 0 ≤ 32 * c₂ / (c₁ * ζ) by positivity)
    dsimp only [K]; linarith [mul_le_mul_of_nonneg_left hdt (show 0 ≤ 8 * c₂ by positivity),
      show 8 * c₂ * ((4 / c₁) / ζ) = 1 * (32 * c₂ / (c₁ * ζ)) by ring,
      show (2 : ℝ) ^ a * (32 * c₂ / (c₁ * ζ)) = (32 * c₂ * (2 : ℝ) ^ a / c₁) * (1 / ζ) by ring]
  have hm_nn : 0 ≤ min ((d : ℝ) ^ (-a)) (ζ * (k : ℝ) ^ (-a)) :=
    le_min (Real.rpow_nonneg (Nat.cast_nonneg d) _) (by positivity)
  rw [mul_min_of_nonneg _ _ hK_nn, mul_min_of_nonneg _ _ hK_nn, mul_min_of_nonneg _ _ hK_nn,
    le_min_iff, le_min_iff, le_min_iff]
  exact ⟨⟨(mul_le_mul hcap_st (min_le_left _ _) hm_nn (by positivity)).trans_eq (by ring),
      (mul_le_mul hcap_dt (min_le_left _ _) hm_nn (by positivity)).trans_eq (by ring)⟩,
    ⟨(mul_le_mul hcap_st (min_le_right _ _) hm_nn (by positivity)).trans_eq (by ring),
      (mul_le_mul hcap_dt (min_le_right _ _) hm_nn (by positivity)).trans_eq
        (by have := hζ0.ne'; field_simp)⟩⟩
end PowerLawTailAndBranches

section CrossoverAndPowerLawTheorem
/-- Three-regime ASGD power-law spectral-gap scaling function across batch sizes `B`. -/
noncomputable def asgdPowerLawRate (d : ℕ) (a B : ℝ) : ℝ :=
  if B ≤ 1 then B * (d : ℝ) ^ (-(a ^ 2 / (2 * a - 1))) else if B ≤ (d : ℝ) ^ (1 / 2 : ℝ) then
    B ^ (a / (2 * a - 1)) * (d : ℝ) ^ (-(a ^ 2 / (2 * a - 1))) else (d : ℝ) ^ (-a / 2)
theorem asgdPowerLawRate_def (d : ℕ) (a : ℝ) : asgdPowerLawRate d a = fun B ↦
    if B ≤ 1 then B * (d : ℝ) ^ (-(a ^ 2 / (2 * a - 1))) else if B ≤ (d : ℝ) ^ (1 / 2 : ℝ) then
      B ^ (a / (2 * a - 1)) * (d : ℝ) ^ (-(a ^ 2 / (2 * a - 1))) else (d : ℝ) ^ (-a / 2) := by rfl
@[simp] theorem asgdPowerLawRate_apply (d : ℕ) (a B : ℝ) : asgdPowerLawRate d a B =
    if B ≤ 1 then B * (d : ℝ) ^ (-(a ^ 2 / (2 * a - 1))) else if B ≤ (d : ℝ) ^ (1 / 2 : ℝ) then
      B ^ (a / (2 * a - 1)) * (d : ℝ) ^ (-(a ^ 2 / (2 * a - 1))) else (d : ℝ) ^ (-a / 2) := by rfl
theorem asgdPowerLawRate_nonneg (d : ℕ) (a : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ asgdPowerLawRate d a B := by
  rw [asgdPowerLawRate_apply]; split_ifs
  · exact mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · exact mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · exact Real.rpow_nonneg (Nat.cast_nonneg d) _
theorem asgdPowerLawRate_pos (d : ℕ) [NeZero d] (a : ℝ) {B : ℝ} (hB : 0 < B) :
    0 < asgdPowerLawRate d a B := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [asgdPowerLawRate_apply]; split_ifs
  · exact mul_pos hB (Real.rpow_pos_of_pos hd _)
  · exact mul_pos (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hd _)
  · exact Real.rpow_pos_of_pos hd _
/-- Explicit constant `C(a, c₁, c₂) > 0` in the ASGD power-law lower bound. -/
noncomputable def asgdPowerLawConst (a c₁ c₂ : ℝ) : ℝ :=
  max (32 * Real.sqrt (c₂ / c₁)) (max ((2 : ℝ) ^ (a + 4) * c₂ / c₁) (32 * c₂ * (2 : ℝ) ^ a / c₁))
theorem asgdPowerLawConst_def : asgdPowerLawConst = fun a c₁ c₂ ↦ max (32 * Real.sqrt (c₂ / c₁))
      (max ((2 : ℝ) ^ (a + 4) * c₂ / c₁) (32 * c₂ * (2 : ℝ) ^ a / c₁)) := by rfl
@[simp] theorem asgdPowerLawConst_apply (a c₁ c₂ : ℝ) : asgdPowerLawConst a c₁ c₂ =
    max (32 * Real.sqrt (c₂ / c₁))
      (max ((2 : ℝ) ^ (a + 4) * c₂ / c₁) (32 * c₂ * (2 : ℝ) ^ a / c₁)) := by rfl
theorem asgdPowerLawConst_pos (a : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    0 < asgdPowerLawConst a c₁ c₂ := by
  rw [asgdPowerLawConst_apply]; exact lt_max_of_lt_left (mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (div_pos (hc₁.trans_le hc₁₂) hc₁)))
private lemma exp_asgd_sq {a : ℝ} (h : 2 * a - 1 ≠ 0) :
    -a + a * ((a - 1) / (2 * a - 1)) = -(a ^ 2 / (2 * a - 1)) :=
  calc -a + a * ((a - 1) / (2 * a - 1)) = (-a * (2 * a - 1) + a * (a - 1)) / (2 * a - 1) := by
          rw [add_div, mul_div_cancel_right₀ (-a) h, mul_div_assoc]
    _ = (-a ^ 2) / (2 * a - 1) := (div_eq_div_iff h h).mpr (by ring)
    _ = -(a ^ 2 / (2 * a - 1)) := neg_div _ _
/-- Crossover optimization over `ζ > 0` maximized at `ζ_x = (x / d) ^ a`. -/
theorem asgd_four_term_le_crossover {a B d x ζ : ℝ} (hB : 0 ≤ B) (hd : 0 < d) (hx : 0 < x)
    (hζ : 0 < ζ) : let ζx := (x / d) ^ a
    min (min (B * d ^ (-a) / (x ^ (1 - a) + ζ)) (d ^ (-a) / ζ))
        (min (B * ζ * x ^ (-a) / (x ^ (1 - a) + ζ)) (x ^ (-a))) ≤
      min (B * d ^ (-a) / (x ^ (1 - a) + ζx)) (x ^ (-a)) := by
  intro ζx; have hζx_pos : 0 < ζx := Real.rpow_pos_of_pos (div_pos hx hd) a
  have hcross1 : ζx * x ^ (-a) = d ^ (-a) := by
    dsimp only [ζx]; rw [Real.div_rpow hx.le hd.le, div_mul_eq_mul_div, ← Real.rpow_add hx,
      add_neg_cancel, Real.rpow_zero, one_div, ← Real.rpow_neg hd.le]
  have hcross2 : d ^ (-a) / ζx = x ^ (-a) := by rw [← hcross1, mul_div_cancel_left₀ _ hζx_pos.ne']
  have hden_pos : 0 < x ^ (1 - a) + ζ := (by positivity)
  have hdenx_pos : 0 < x ^ (1 - a) + ζx := (by positivity); rcases le_or_gt ζ ζx with hle | hgt
  · refine (min_le_right _ _).trans (min_le_min ?_ le_rfl)
    rw [← hcross1, show B * (ζx * x ^ (-a)) = (B * x ^ (-a)) * ζx by ring,
      show B * ζ * x ^ (-a) = (B * x ^ (-a)) * ζ by ring, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hden_pos hdenx_pos).mpr
      (by linarith [mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx.le (1 - a))]))
      (by positivity)
  · exact (min_le_left _ _).trans (min_le_min
      (div_le_div_of_nonneg_left (by positivity) hdenx_pos (by linarith))
      (hcross2 ▸ div_le_div_of_nonneg_left (Real.rpow_nonneg hd.le _) hζx_pos hgt.le))
/-- Small-batch crossover bound (`B ≥ 0`) via `x_* = d ^ (a / (2 * a - 1))`. -/
theorem asgd_crossover_regime_one {a B d x : ℝ} (ha : 1 < a) (hB : 0 ≤ B) (hd : 0 < d)
    (hx : 0 < x) :
    B * d ^ (-a) / (x ^ (1 - a) + (x / d) ^ a) ≤ B * d ^ (-(a ^ 2 / (2 * a - 1))) := by
  have h2a1 : 2 * a - 1 ≠ 0 := (by linarith)
  let xstar := d ^ (a / (2 * a - 1)); have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos hd _
  have hf_ge : d ^ (a * (1 - a) / (2 * a - 1)) ≤ x ^ (1 - a) + (x / d) ^ a := by
    rcases le_or_gt x xstar with hle | hgt
    · have h1 := Real.rpow_le_rpow_of_nonpos hx hle (show 1 - a ≤ 0 by linarith)
      have h2 : xstar ^ (1 - a) = d ^ (a * (1 - a) / (2 * a - 1)) := by
        dsimp only [xstar]; rw [← Real.rpow_mul hd.le, mul_div_right_comm]
      linarith [Real.rpow_nonneg (div_nonneg hx.le hd.le) a]
    · have h1 := Real.rpow_le_rpow (div_nonneg hxstar_pos.le hd.le)
        (div_le_div_of_nonneg_right hgt.le hd.le) (show 0 ≤ a by linarith)
      have hexp1 : a / (2 * a - 1) * a - a = a * (1 - a) / (2 * a - 1) :=
        calc a / (2 * a - 1) * a - a = (a * a - a * (2 * a - 1)) / (2 * a - 1) := by
              rw [sub_div, mul_div_cancel_right₀ a h2a1, mul_div_right_comm]
          _ = a * (1 - a) / (2 * a - 1) := (div_eq_div_iff h2a1 h2a1).mpr (by ring)
      have h2 : (xstar / d) ^ a = d ^ (a * (1 - a) / (2 * a - 1)) := by
        dsimp only [xstar]; rw [Real.div_rpow (Real.rpow_nonneg hd.le _) hd.le,
          ← Real.rpow_mul hd.le, ← Real.rpow_sub hd, hexp1]
      linarith [Real.rpow_nonneg hx.le (1 - a)]
  refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hd _) hf_ge).trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_sub hd,
    show -a - a * (1 - a) / (2 * a - 1) = -a + a * ((a - 1) / (2 * a - 1)) by ring,
    exp_asgd_sq h2a1]
/-- Intermediate-batch crossover bound (`B > 0`) via `x_* = (d ^ a / B) ^ (1 / (2 * a - 1))`. -/
theorem asgd_crossover_regime_two {a B d x : ℝ} (ha : 1 < a) (hB : 0 < B) (hd : 0 < d)
    (hx : 0 < x) : min (B * d ^ (-a) / (x ^ (1 - a) + (x / d) ^ a)) (x ^ (-a)) ≤
      B ^ (a / (2 * a - 1)) * d ^ (-(a ^ 2 / (2 * a - 1))) := by
  have h2a1 : 0 < 2 * a - 1 := (by linarith); have h2a1_ne : 2 * a - 1 ≠ 0 := h2a1.ne'
  let xstar := (d ^ a / B) ^ (1 / (2 * a - 1))
  have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hd a) hB) _
  have hxstar_pow (p : ℝ) :
      xstar ^ p = d ^ (a * (1 / (2 * a - 1) * p)) * B ^ (-1 * (1 / (2 * a - 1) * p)) := by
    dsimp only [xstar]; rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hd.le a) hB.le),
      div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hd.le a) (inv_nonneg.mpr hB.le),
      ← Real.rpow_mul hd.le, ← Real.rpow_neg_one B, ← Real.rpow_mul hB.le]
  rcases le_or_gt xstar x with hge | hlt
  · refine (min_le_right _ _).trans
      ((Real.rpow_le_rpow_of_nonpos hxstar_pos hge (by linarith)).trans_eq ?_)
    rw [hxstar_pow (-a), mul_comm]; congr 1 <;> (congr 1; ring)
  · refine (min_le_left _ _).trans ?_
    have hdrop : B * d ^ (-a) / (x ^ (1 - a) + (x / d) ^ a) ≤ B * d ^ (-a) * x ^ (a - 1) :=
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx (1 - a))
        (by linarith [Real.rpow_nonneg (div_nonneg hx.le hd.le) a])).trans_eq
        (by rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, show -(1 - a) = a - 1 by ring])
    have hx_le : x ^ (a - 1) ≤ xstar ^ (a - 1) := Real.rpow_le_rpow hx.le hlt.le (by linarith)
    have hB_exp : 1 + -1 * (1 / (2 * a - 1) * (a - 1)) = a / (2 * a - 1) := (by field_simp; ring)
    have hd_exp : -a + a * (1 / (2 * a - 1) * (a - 1)) = -(a ^ 2 / (2 * a - 1)) := by
      rw [one_div_mul_eq_div]; exact exp_asgd_sq h2a1_ne
    refine (hdrop.trans (mul_le_mul_of_nonneg_left hx_le (by positivity))).trans_eq ?_
    rw [hxstar_pow (a - 1)]
    have hB_comb : B * B ^ (-1 * (1 / (2 * a - 1) * (a - 1))) = B ^ (a / (2 * a - 1)) := by
      have hne : 1 + -1 * (1 / (2 * a - 1) * (a - 1)) ≠ 0 :=
        hB_exp.symm ▸ (div_pos (by linarith) h2a1).ne'
      rw [← Real.rpow_one_add' hB.le hne, hB_exp]
    have hd_comb : d ^ (-a) * d ^ (a * (1 / (2 * a - 1) * (a - 1))) =
        d ^ (-(a ^ 2 / (2 * a - 1))) := by rw [← Real.rpow_add hd, hd_exp]
    exact (by ring : B * d ^ (-a) *
        (d ^ (a * (1 / (2 * a - 1) * (a - 1))) * B ^ (-1 * (1 / (2 * a - 1) * (a - 1)))) =
      (B * B ^ (-1 * (1 / (2 * a - 1) * (a - 1)))) *
        (d ^ (-a) * d ^ (a * (1 / (2 * a - 1) * (a - 1))))).trans (by rw [hB_comb, hd_comb])
private lemma mul_rpow_neg_le_rate {d : ℕ} [NeZero d] {a B : ℝ} (ha : 1 < a) (hB0 : 0 < B)
    (hBd : B ≤ (d : ℝ) ^ (1 / 2 : ℝ)) : B * (d : ℝ) ^ (-a) ≤ asgdPowerLawRate d a B := by
  have hd1 : (1 : ℝ) ≤ d := (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hd0 : (0 : ℝ) < d := (by linarith); have h2a1 : 0 < 2 * a - 1 := (by linarith)
  rw [asgdPowerLawRate_apply]; split_ifs with hB1
  · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 ?_) hB0.le
    rw [neg_le_neg_iff, div_le_iff₀ h2a1]; nlinarith
  · have hB_pow : B ^ ((a - 1) / (2 * a - 1)) ≤ ((d : ℝ) ^ a) ^ ((a - 1) / (2 * a - 1)) :=
      Real.rpow_le_rpow hB0.le (hBd.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)))
        (div_nonneg (by linarith) h2a1.le)
    have hB_split : B = B ^ (a / (2 * a - 1)) * B ^ ((a - 1) / (2 * a - 1)) := by
      rw [← Real.rpow_add hB0, ← add_div, show a + (a - 1) = 2 * a - 1 by ring,
        div_self h2a1.ne', Real.rpow_one]
    calc B * (d : ℝ) ^ (-a) = B ^ (a / (2 * a - 1)) *
            (B ^ ((a - 1) / (2 * a - 1)) * (d : ℝ) ^ (-a)) :=
          (congrArg (· * (d : ℝ) ^ (-a)) hB_split).trans (mul_assoc _ _ _)
      _ ≤ B ^ (a / (2 * a - 1)) *
            (((d : ℝ) ^ a) ^ ((a - 1) / (2 * a - 1)) * (d : ℝ) ^ (-a)) := by gcongr
      _ = B ^ (a / (2 * a - 1)) * (d : ℝ) ^ (-(a ^ 2 / (2 * a - 1))) := by
          rw [← Real.rpow_mul hd0.le, ← Real.rpow_add hd0, add_comm, exp_asgd_sq h2a1.ne']
/-- Deterministic spectral-gap ceiling `1 - asgdSpectralRadius ≤ 32 * √(c₂ / c₁) * d ^ (-a / 2)`. -/
theorem asgd_det_ceiling_powerlaw {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    {a c₁ c₂ η β ζ : ℝ} {B : ℕ} (hpow : IsPowerLawSpectrum H a c₁ c₂) (hB : 0 < B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η) :
    1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤
      32 * Real.sqrt (c₂ / c₁) * (d : ℝ) ^ (-a / 2) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc₁ : 0 < c₁ := hpow.c₁_pos; have hc₂ : 0 < c₂ := hc₁.trans_le hpow.c₁_le_c₂
  by_cases hstab : asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 1
  · have hdet_le : gelfandRadius (asgdDetSymmOp H η β ζ) ≤
        asgdSpectralRadius H hpow.posDef.1 η β ζ B := by
      rw [asgdSpectralRadius_def]; exact asgd_det_upper_bound hpow.posDef.posSemidef η β ζ B
    rw [asgdSpectralRadius_def] at hstab; have hceil := (sub_le_sub_left hdet_le 1).trans
      (asgd_det_gap_ceiling hpow.posDef hβ0 hβ1 hζ hη
        (asgd_det_strict_of_stoch_stable hpow.posDef hB hβ0 hβ1 hζ hη hstab))
    have hbds := powerLaw_spectrum_bounds hpow
    have hratio : eigMin hpow.posDef.1 / eigMax hpow.posDef.1 ≤ (c₂ / c₁) * (d : ℝ) ^ (-a) := by
      rw [show (c₂ / c₁) * (d : ℝ) ^ (-a) = (c₂ * (d : ℝ) ^ (-a)) / c₁ by ring]
      exact div_le_div₀ (by positivity) hbds.2.1.2 hc₁ hbds.1.1
    have hsqrt := (Real.sqrt_le_sqrt hratio).trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((d : ℝ) ^ (-a)),
        ← Real.rpow_mul hd0.le, show -a * (1 / 2 : ℝ) = -a / 2 by ring] :
      Real.sqrt ((c₂ / c₁) * (d : ℝ) ^ (-a)) = Real.sqrt (c₂ / c₁) * (d : ℝ) ^ (-a / 2))
    exact hceil.trans (by linarith)
  · push Not at hstab
    linarith [show 0 ≤ 32 * Real.sqrt (c₂ / c₁) * (d : ℝ) ^ (-a / 2) by positivity]
/-- Power-law lower bound for the optimal ASGD spectral radius across all batch sizes `B > 0`. -/
theorem thm_asgd_powerlaw {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} {a c₁ c₂ : ℝ}
    (hpow : IsPowerLawSpectrum H a c₁ c₂) {B : ℕ} (hB : 0 < B) :
    1 - asgdPowerLawConst a c₁ c₂ * asgdPowerLawRate d a (B : ℝ) ≤
      asgdOptimalSpectralRadius H hpow.posDef.1 B := by
  refine le_asgdOptimalSpectralRadius H hpow.posDef.1 B fun η hη β hβ ζ hζ ↦ ?_
  rcases hβ with ⟨hβ0, hβ1⟩; have hc₁ : 0 < c₁ := hpow.c₁_pos
  have hc₂ : 0 < c₂ := hc₁.trans_le hpow.c₁_le_c₂; have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hC_pos := asgdPowerLawConst_pos a hc₁ hpow.c₁_le_c₂
  have hrate_pos := asgdPowerLawRate_pos d a hB_pos
  suffices hgap : 1 - asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤
      asgdPowerLawConst a c₁ c₂ * asgdPowerLawRate d a (B : ℝ) by linarith
  by_cases hstab : asgdSpectralRadius H hpow.posDef.1 η β ζ B ≤ 1
  · rcases lt_or_ge ((d : ℝ) ^ (1 / 2 : ℝ)) (B : ℝ) with hB_gt | hB_le
    · have hd_ge1 : (1 : ℝ) ≤ d := (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow zero_le_one hd_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show asgdPowerLawRate d a (B : ℝ) = (d : ℝ) ^ (-a / 2) by
        rw [asgdPowerLawRate_apply]; split_ifs with h1 h2 <;> [linarith; linarith; rfl]]
      exact (asgd_det_ceiling_powerlaw hpow hB hβ0 hβ1 hζ hη).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
    · have hmul_le := mul_rpow_neg_le_rate (d := d) hpow.one_lt_a hB_pos hB_le
      have hC_main : 32 * c₂ * (2 : ℝ) ^ a / c₁ ≤ asgdPowerLawConst a c₁ c₂ :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hC32 : 32 * c₂ / c₁ ≤ asgdPowerLawConst a c₁ c₂ :=
        (by rw [show 32 * c₂ / c₁ = (32 * c₂ / c₁) * 1 by ring,
              show 32 * c₂ * (2 : ℝ) ^ a / c₁ = (32 * c₂ / c₁) * (2 : ℝ) ^ a by ring]
            exact mul_le_mul_of_nonneg_left (one_le_two_rpow hpow.one_lt_a) (by positivity) :
          32 * c₂ / c₁ ≤ 32 * c₂ * (2 : ℝ) ^ a / c₁).trans hC_main
      rcases le_or_gt 1 ζ with hζ1 | hζ_lt
      · have h1 := (asgd_gap_zeta_ge_one hpow hB hβ0 hβ1 hζ1 hη hstab).2; rw [mul_assoc] at h1
        exact h1.trans (mul_le_mul hC32 hmul_le (by positivity) hC_pos.le)
      · let k := (asgdLargeSet (sortedEigenvalues hpow.posDef.1) η β ζ).card
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · have h1 := asgd_gap_card_zero hpow hB hβ0 hβ1 hζ hζ_lt hη hstab hk0; rw [mul_assoc] at h1
          exact h1.trans (mul_le_mul hC32 hmul_le (by positivity) hC_pos.le)
        · rcases lt_or_ge (d / 2) k with hk_gt | hk_le
          · have h1 := (asgd_gap_card_gt_half hpow hB hβ0 hβ1 hζ hη hstab hk_gt).2
            rw [mul_assoc] at h1
            have hC2a : (2 : ℝ) ^ (a + 3) * c₂ / c₁ ≤ asgdPowerLawConst a c₁ c₂ :=
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hc₂.le)
                hc₁.le).trans ((le_max_left _ _).trans (le_max_right _ _))
            exact h1.trans (mul_le_mul hC2a hmul_le (by positivity) hC_pos.le)
          · have hfour := (asgd_gap_small_zeta hpow hB hβ0 hβ1 hζ hζ_lt hη hstab hk_pos hk_le).2
            have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
            have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
            have hrate : min ((B : ℝ) * (d : ℝ) ^ (-a) / ((k : ℝ) ^ (1 - a) + ((k : ℝ) / d) ^ a))
                ((k : ℝ) ^ (-a)) ≤ asgdPowerLawRate d a (B : ℝ) := by
              rw [asgdPowerLawRate_apply]; split_ifs with hB1
              · exact (min_le_left _ _).trans
                  (asgd_crossover_regime_one hpow.one_lt_a hB_pos.le hd_pos hk_pos_r)
              · exact asgd_crossover_regime_two hpow.one_lt_a hB_pos hd_pos hk_pos_r
            have hcross :=
              (asgd_four_term_le_crossover (a := a) hB_pos.le hd_pos hk_pos_r hζ).trans hrate
            exact hfour.trans ((mul_le_mul_of_nonneg_left hcross (by positivity)).trans
              (mul_le_mul_of_nonneg_right hC_main hrate_pos.le))
  · push Not at hstab; linarith [mul_nonneg hC_pos.le hrate_pos.le]
/-- Uniform existential formulation of `thm_asgd_powerlaw` across all `(d, H, B)`. -/
theorem thm_asgd_powerlaw_uniform {a c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ (d : ℕ) [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ)
      (hpow : IsPowerLawSpectrum H a c₁ c₂) (B : ℕ), 0 < B →
        1 - C * asgdPowerLawRate d a (B : ℝ) ≤ asgdOptimalSpectralRadius H hpow.posDef.1 B :=
  ⟨asgdPowerLawConst a c₁ c₂, asgdPowerLawConst_pos a hc₁ hc₁₂,
    fun _ _ _ hpow _ hB ↦ thm_asgd_powerlaw hpow hB⟩
/-- Power-law lower bound for the exact Gaussian minibatch optimal ASGD spectral radius. -/
theorem thm_asgd_powerlaw_exact {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} {a c₁ c₂ : ℝ}
    (hpow : IsPowerLawSpectrum H a c₁ c₂) {B : ℕ} (hB : 0 < B) :
    1 - asgdPowerLawConst a c₁ c₂ * asgdPowerLawRate d a (B : ℝ) ≤
      asgdOptimalSpectralRadiusExact H hpow.posDef.1 B :=
  (thm_asgd_powerlaw hpow hB).trans (asgdOptimalSpectralRadius_le_exact hpow.posDef.posSemidef B)
/-- Uniform existential formulation of `thm_asgd_powerlaw_exact` across all `(d, H, B)`. -/
theorem thm_asgd_powerlaw_exact_uniform {a c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ (d : ℕ) [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ)
      (hpow : IsPowerLawSpectrum H a c₁ c₂) (B : ℕ), 0 < B →
        1 - C * asgdPowerLawRate d a (B : ℝ) ≤ asgdOptimalSpectralRadiusExact H hpow.posDef.1 B :=
  ⟨asgdPowerLawConst a c₁ c₂, asgdPowerLawConst_pos a hc₁ hc₁₂,
    fun _ _ _ hpow _ hB ↦ thm_asgd_powerlaw_exact hpow hB⟩
end CrossoverAndPowerLawTheorem
section AcceleratedRegimeComparison
/-- Critical batch-size scale `d ^ (1 / 2)` where the ASGD rate reaches `d ^ (-a / 2)`. -/
noncomputable def asgdCritBatch (d : ℕ) : ℝ := (d : ℝ) ^ (1 / 2 : ℝ)
theorem asgdCritBatch_def : asgdCritBatch = fun d : ℕ ↦ (d : ℝ) ^ (1 / 2 : ℝ) := by rfl
@[simp] theorem asgdCritBatch_apply (d : ℕ) : asgdCritBatch d = (d : ℝ) ^ (1 / 2 : ℝ) := by rfl
theorem asgdCritBatch_pos (d : ℕ) [NeZero d] : 0 < asgdCritBatch d :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))) _
/-- Characterization `asgdPowerLawRate d a B = d ^ (-a / 2) ↔ asgdCritBatch d ≤ B`. -/
theorem asgdPowerLawRate_eq_accel_iff {d : ℕ} (hd : 2 ≤ d) {a B : ℝ} (ha : 1 < a) (hB : 0 < B) :
    asgdPowerLawRate d a B = (d : ℝ) ^ (-a / 2) ↔ asgdCritBatch d ≤ B := by
  have hd_gt1 : (1 : ℝ) < d := (by exact_mod_cast hd); have hd_pos : (0 : ℝ) < d := (by linarith)
  have ha0 : 0 < a := (by linarith); have h2a1 : 0 < 2 * a - 1 := (by linarith)
  have hcrit_gt1 : 1 < asgdCritBatch d := by
    rw [asgdCritBatch_apply]; exact Real.one_lt_rpow hd_gt1 (by norm_num)
  have hexp : 1 / 2 * (a / (2 * a - 1)) + -(a ^ 2 / (2 * a - 1)) = -a / 2 :=
    (by rw [sub_div]; ring : 1 / 2 * (a / (2 * a - 1)) + -(a ^ 2 / (2 * a - 1)) =
      (a / 2 - a ^ 2) / (2 * a - 1)).trans ((div_eq_div_iff h2a1.ne' two_ne_zero).mpr (by ring))
  have hmatch : (asgdCritBatch d) ^ (a / (2 * a - 1)) * (d : ℝ) ^ (-(a ^ 2 / (2 * a - 1))) =
      (d : ℝ) ^ (-a / 2) := by
    rw [asgdCritBatch_apply, ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos, hexp]
  refine ⟨fun heq ↦ ?_, fun hge ↦ ?_⟩
  · by_contra hlt; push Not at hlt; rw [asgdPowerLawRate_apply] at heq; split_ifs at heq with h1 h2
    · have hexp_lt : -(a ^ 2 / (2 * a - 1)) < -a / 2 := by
        have : 0 < 1 / 2 * (a / (2 * a - 1)) := (by positivity); linarith
      linarith [(Real.rpow_lt_rpow_left_iff hd_gt1).mpr hexp_lt,
        mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le (-(a ^ 2 / (2 * a - 1)))) h1]
    · have hpow_lt := Real.rpow_lt_rpow hB.le hlt (show 0 < a / (2 * a - 1) by positivity)
      linarith [mul_lt_mul_of_pos_right hpow_lt
        (Real.rpow_pos_of_pos hd_pos (-(a ^ 2 / (2 * a - 1)))), hmatch]
    · rw [← asgdCritBatch_apply] at h2; exact h2 hlt.le
  · rw [asgdPowerLawRate_apply]; split_ifs with h1 h2
    · linarith
    · rw [← asgdCritBatch_apply] at h2; rw [le_antisymm h2 hge, hmatch]
    · rfl
/-- Accelerated regime comparison separating `asgdCritBatch d` strictly below `d ^ (a / 2)`. -/
theorem cor_asgd_earlier_than_hb {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    {a c₁ c₂ : ℝ} (hpow : IsPowerLawSpectrum H a c₁ c₂) (hd : 2 ≤ d) :
    ((d : ℝ) ^ (a / 2)) / asgdCritBatch d = (d : ℝ) ^ ((a - 1) / 2) ∧
      1 < (d : ℝ) ^ ((a - 1) / 2) ∧ asgdCritBatch d < (d : ℝ) ^ (a / 2) ∧
      (∀ B : ℝ, asgdCritBatch d ≤ B → B ≤ (d : ℝ) ^ (a / 2) →
        asgdPowerLawRate d a B = (d : ℝ) ^ (-a / 2) ∧ B * (d : ℝ) ^ (-a) ≤ (d : ℝ) ^ (-a / 2)) ∧
      (∀ B : ℝ, B < (d : ℝ) ^ (a / 2) → B * (d : ℝ) ^ (-a) < (d : ℝ) ^ (-a / 2)) ∧
      (∀ B : ℕ, asgdCritBatch d ≤ (B : ℝ) → 1 - asgdPowerLawConst a c₁ c₂ * (d : ℝ) ^ (-a / 2) ≤
          asgdOptimalSpectralRadius H hpow.posDef.1 B) := by
  have : NeZero d := ⟨by omega⟩
  have hd_gt1 : (1 : ℝ) < d := (by exact_mod_cast hd); have hd_pos : (0 : ℝ) < d := (by linarith)
  have ha := hpow.one_lt_a; have hcrit_pos : 0 < asgdCritBatch d := asgdCritBatch_pos d
  have hratio : ((d : ℝ) ^ (a / 2)) / asgdCritBatch d = (d : ℝ) ^ ((a - 1) / 2) := by
    rw [asgdCritBatch_apply, ← Real.rpow_sub hd_pos]; congr 1; ring
  have hgt1 : 1 < (d : ℝ) ^ ((a - 1) / 2) := Real.one_lt_rpow hd_gt1 (by linarith)
  have hprod_eq : (d : ℝ) ^ (a / 2) * (d : ℝ) ^ (-a) = (d : ℝ) ^ (-a / 2) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  refine ⟨hratio, hgt1, (one_lt_div hcrit_pos).mp (hratio.symm ▸ hgt1),
    fun B hlo hhi ↦ ⟨(asgdPowerLawRate_eq_accel_iff hd ha (hcrit_pos.trans_le hlo)).mpr hlo,
      (mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hd_pos.le (-a))).trans_eq hprod_eq⟩,
    fun B hlt ↦ (mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hd_pos (-a))).trans_eq hprod_eq,
    fun B hlo ↦ ?_⟩
  have hB_pos_r : (0 : ℝ) < B := hcrit_pos.trans_le hlo
  have hthm := thm_asgd_powerlaw hpow (Nat.cast_pos.mp hB_pos_r)
  rwa [(asgdPowerLawRate_eq_accel_iff hd ha hB_pos_r).mpr hlo] at hthm

/-- Two-sided critical batch-size ratio `hbCritBatch / asgdCritBatch ≍ d^{(a-1)/2}`, strict
separation `asgdCritBatch d < hbCritBatch H hpow.posDef.1` above `(c₂ / c₁)^{3/(a-1)}`, and
accelerated-scale saturation for every `[NeZero d]` under `IsPowerLawSpectrum H a c₁ c₂`. -/
theorem cor_asgd_critBatch_ratio {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    {a c₁ c₂ : ℝ} (hpow : IsPowerLawSpectrum H a c₁ c₂) :
    ((c₁ / c₂) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (a / 2) ≤ hbCritBatch H hpow.posDef.1 ∧
      hbCritBatch H hpow.posDef.1 ≤
        (c₂ / c₁) ^ (3 / 2 : ℝ) * (a / (a - 1)) * (d : ℝ) ^ (a / 2)) ∧
    ((c₁ / c₂) ^ (3 / 2 : ℝ) * (d : ℝ) ^ ((a - 1) / 2) ≤
        hbCritBatch H hpow.posDef.1 / asgdCritBatch d ∧
      hbCritBatch H hpow.posDef.1 / asgdCritBatch d ≤
        (c₂ / c₁) ^ (3 / 2 : ℝ) * (a / (a - 1)) * (d : ℝ) ^ ((a - 1) / 2)) ∧
    ((c₂ / c₁) ^ (3 / (a - 1)) < (d : ℝ) → asgdCritBatch d < hbCritBatch H hpow.posDef.1) ∧
    (∀ B : ℕ, asgdCritBatch d ≤ (B : ℝ) →
      asgdPowerLawRate d a (B : ℝ) = (d : ℝ) ^ (-a / 2) ∧
        1 - asgdPowerLawConst a c₁ c₂ * (d : ℝ) ^ (-a / 2) ≤
          asgdOptimalSpectralRadius H hpow.posDef.1 B ∧
        1 - asgdPowerLawConst a c₁ c₂ * (d : ℝ) ^ (-a / 2) ≤
          asgdOptimalSpectralRadiusExact H hpow.posDef.1 B) := by
  obtain ⟨hhb_lo, hhb_hi⟩ := hbCritBatch_powerLaw_bounds hpow
  have hd_pos_nat : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos_nat
  have hcrit_pos : 0 < asgdCritBatch d := asgdCritBatch_pos d
  have ha1 : 0 < a - 1 := sub_pos.mpr hpow.one_lt_a
  have hc₁ : 0 < c₁ := hpow.c₁_pos
  have hc₂ : 0 < c₂ := hc₁.trans_le hpow.c₁_le_c₂
  have hd_div : (d : ℝ) ^ (a / 2) / asgdCritBatch d = (d : ℝ) ^ ((a - 1) / 2) := by
    rw [asgdCritBatch_apply, ← Real.rpow_sub hd_pos]; congr 1; ring
  have hrat_lo : (c₁ / c₂) ^ (3 / 2 : ℝ) * (d : ℝ) ^ ((a - 1) / 2) ≤
      hbCritBatch H hpow.posDef.1 / asgdCritBatch d := by
    calc (c₁ / c₂) ^ (3 / 2 : ℝ) * (d : ℝ) ^ ((a - 1) / 2)
        = ((c₁ / c₂) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (a / 2)) / asgdCritBatch d := by
          rw [mul_div_assoc, hd_div]
      _ ≤ hbCritBatch H hpow.posDef.1 / asgdCritBatch d :=
          div_le_div_of_nonneg_right hhb_lo hcrit_pos.le
  have hrat_hi : hbCritBatch H hpow.posDef.1 / asgdCritBatch d ≤
      (c₂ / c₁) ^ (3 / 2 : ℝ) * (a / (a - 1)) * (d : ℝ) ^ ((a - 1) / 2) := by
    calc hbCritBatch H hpow.posDef.1 / asgdCritBatch d
        ≤ ((c₂ / c₁) ^ (3 / 2 : ℝ) * (a / (a - 1)) * (d : ℝ) ^ (a / 2)) / asgdCritBatch d :=
          div_le_div_of_nonneg_right hhb_hi hcrit_pos.le
      _ = (c₂ / c₁) ^ (3 / 2 : ℝ) * (a / (a - 1)) * (d : ℝ) ^ ((a - 1) / 2) := by
          rw [mul_div_assoc, hd_div]
  refine ⟨⟨hhb_lo, hhb_hi⟩, ⟨hrat_lo, hrat_hi⟩, fun hd_gt ↦ ?_, fun B hlo ↦ ?_⟩
  · have hpow_lt : ((c₂ / c₁) ^ (3 / (a - 1))) ^ ((a - 1) / 2) < (d : ℝ) ^ ((a - 1) / 2) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hc₂.le hc₁.le) _) hd_gt (by positivity)
    rw [← Real.rpow_mul (div_nonneg hc₂.le hc₁.le),
      show 3 / (a - 1) * ((a - 1) / 2) = (3 / 2 : ℝ) by field_simp [ha1.ne']] at hpow_lt
    have hprod1 : (c₁ / c₂) ^ (3 / 2 : ℝ) * (c₂ / c₁) ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.mul_rpow (div_nonneg hc₁.le hc₂.le) (div_nonneg hc₂.le hc₁.le),
        show (c₁ / c₂) * (c₂ / c₁) = 1 by field_simp [hc₁.ne', hc₂.ne'], Real.one_rpow]
    have hgt1 : 1 < hbCritBatch H hpow.posDef.1 / asgdCritBatch d :=
      (hprod1 ▸ mul_lt_mul_of_pos_left hpow_lt
        (Real.rpow_pos_of_pos (div_pos hc₁ hc₂) _)).trans_le hrat_lo
    exact (one_lt_div hcrit_pos).mp hgt1
  · have hB_pos_r : (0 : ℝ) < B := hcrit_pos.trans_le hlo
    have hB_pos : 0 < B := Nat.cast_pos.mp hB_pos_r
    have hrate : asgdPowerLawRate d a (B : ℝ) = (d : ℝ) ^ (-a / 2) := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos_nat) with rfl | hd2
      · rw [asgdCritBatch_apply, Nat.cast_one, Real.one_rpow] at hlo
        rw [asgdPowerLawRate_apply, Nat.cast_one, Real.one_rpow, Real.one_rpow, Real.one_rpow]
        split_ifs with hB1
        · linarith
        · rfl
      · exact (asgdPowerLawRate_eq_accel_iff hd2 hpow.one_lt_a hB_pos_r).mpr hlo
    exact ⟨hrate, hrate ▸ thm_asgd_powerlaw hpow hB_pos,
      hrate ▸ thm_asgd_powerlaw_exact hpow hB_pos⟩
end AcceleratedRegimeComparison
end Papers.arxiv_2606_19179
