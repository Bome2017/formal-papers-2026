module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import Papers.arxiv_2607_16890.GruicaBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Asymptotic Evasiveness Threshold and Decoding Beyond Half Minimum Distance

Formalization of the asymptotic evasiveness threshold for the quotient Desarguesian spread
$\pi_a(\boldsymbol{\mathcal{D}}_q)$ as $q \to \infty$ (Section 6.1.1, Equation (21), and
Subsection 4.2), its consequence for asymptotic unique nearest-neighbour decoding beyond half
minimum distance, and a concrete finite-field tower witness over
$\mathbb{F}_2 \subset \mathbb{F}_8 \subset \mathbb{F}_{512}$ strictly beyond half minimum
distance, from Ermes Franch, Chunlei Li, and Angelica Piccirillo, *"Decoding Desarguesian spread
codes beyond half minimum distance"* (`arXiv:2607.16890v1`).

## Main declarations

* `evasiveThreshold`, `evasiveThreshold_def`, `evasiveThreshold_one`,
  `le_evasiveThreshold_iff`, `evasiveThreshold_add_two_le_iff`: threshold dimension
  $\gamma = \frac{\eta}{\eta + 1}(n - 2 k) + \eta$ and its integer characterizations.
* `natCard_isEvasive_quotientDesarguesianSpread_le_ubGev`: Gruica–Ravagnani upper bound for
  the quotient Desarguesian spread $\pi_a(\boldsymbol{\mathcal{D}})$.
* `quotientDesarguesianSpread_evasive_prob_near_one`,
  `quotientDesarguesianSpread_evasive_prob_near_zero`,
  `tendsto_quotientDesarguesianSpread_evasive_prob_one`,
  `tendsto_quotientDesarguesianSpread_evasive_prob_zero`: asymptotic density $1$ for
  $i \le \gamma$ and sparsity $0$ for $i \ge \gamma + 2$ as $q \to \infty$.
* `prob_isUniqueNearestNeighbourDecoded_near_one`,
  `tendsto_prob_isUniqueNearestNeighbourDecoded_one`: asymptotic unique nearest-neighbour
  decoding guarantee below the insertion threshold $\gamma$.
* `exists_galoisField_unique_nnd_beyond_half_min_dist`: concrete non-vacuity witness in
  $\mathbb{F}_2 \subset \mathbb{F}_8 \subset \mathbb{F}_{512}$ ($k = 3$, $d = 1$, $t = 3$,
  $d_S(\mathcal{R}, a K) = 4 > 3 = k$) achieving unique nearest-neighbour recovery strictly beyond
  half minimum distance.

## Source correspondence

* `ProbabiltyAnalysis.tex`:
  * Subsubsection 6.1.1 (`Final Remarks on the Success Probability`, lines 343–356, Equation
    `\label{eq: threshold dimension}`): `evasiveThreshold`,
    `quotientDesarguesianSpread_evasive_prob_near_one`,
    `quotientDesarguesianSpread_evasive_prob_near_zero`,
    `tendsto_quotientDesarguesianSpread_evasive_prob_one`,
    `tendsto_quotientDesarguesianSpread_evasive_prob_zero`,
    `prob_isUniqueNearestNeighbourDecoded_near_one`,
    `tendsto_prob_isUniqueNearestNeighbourDecoded_one`.
* `Decoding.tex`:
  * Subsection 4.2 (lines 705–708): `evasiveThreshold_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open Filter SubspaceCode

/-! ### 1. Asymptotic threshold dimension $\gamma$ -/

section ThresholdDimension

/-- Asymptotic evasiveness threshold dimension
$\gamma(n, k, \eta) = \frac{\eta}{\eta + 1}(n - 2 k) + \eta$ for the quotient Desarguesian
spread $\pi_a(\boldsymbol{\mathcal{D}}_q)$ in $\mathbb{F}_{q^n} / a \mathbb{F}_{q^k}$. -/
noncomputable def evasiveThreshold (n k η : ℕ) : ℝ :=
  ((η : ℝ) / ((η : ℝ) + 1)) * ((n : ℝ) - 2 * (k : ℝ)) + (η : ℝ)

/-- Definitional expansion of `evasiveThreshold`. -/
lemma evasiveThreshold_def (n k η : ℕ) :
    evasiveThreshold n k η =
      ((η : ℝ) / ((η : ℝ) + 1)) * ((n : ℝ) - 2 * (k : ℝ)) + (η : ℝ) := by
  rfl

/-- At $\eta = 1$, the threshold dimension simplifies to $(n - 2 k) / 2 + 1$. -/
@[simp, grind =] lemma evasiveThreshold_one (n k : ℕ) :
    evasiveThreshold n k 1 = ((n : ℝ) - 2 * (k : ℝ)) / 2 + 1 := by
  rw [evasiveThreshold_def]
  ring

/-- Integer characterization of $i \le \gamma(n, k, \eta)$ when $2 k \le n$. -/
lemma le_evasiveThreshold_iff {n k η i : ℕ} (h2k : 2 * k ≤ n) :
    (i : ℝ) ≤ evasiveThreshold n k η ↔
      (η + 1) * i ≤ η * (n - 2 * k) + η * (η + 1) := by
  rw [evasiveThreshold_def]
  have hpos : (0 : ℝ) < (η : ℝ) + 1 := by positivity
  have hsub : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat]
  rw [← hsub]
  have hiff : (i : ℝ) ≤ ((η : ℝ) / ((η : ℝ) + 1)) * ((n - 2 * k : ℕ) : ℝ) + (η : ℝ) ↔
      ((η : ℝ) + 1) * (i : ℝ) ≤ (η : ℝ) * ((n - 2 * k : ℕ) : ℝ) + (η : ℝ) * ((η : ℝ) + 1) := by
    constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_left h hpos.le
      have hmul : ((η : ℝ) + 1) * (((η : ℝ) / ((η : ℝ) + 1)) * ((n - 2 * k : ℕ) : ℝ) + (η : ℝ)) =
          (η : ℝ) * ((n - 2 * k : ℕ) : ℝ) + (η : ℝ) * ((η : ℝ) + 1) := by
        field_simp [hpos.ne']
      linarith
    · rw [← mul_le_mul_iff_right₀ hpos]
      have hmul : (((η : ℝ) / ((η : ℝ) + 1)) * ((n - 2 * k : ℕ) : ℝ) + (η : ℝ)) * ((η : ℝ) + 1) =
          (η : ℝ) * ((n - 2 * k : ℕ) : ℝ) + (η : ℝ) * ((η : ℝ) + 1) := by
        field_simp [hpos.ne']
      linarith
  rw [hiff]
  exact_mod_cast Iff.rfl

/-- Integer characterization of $\gamma(n, k, \eta) + 2 \le i$ when $2 k \le n$. -/
lemma evasiveThreshold_add_two_le_iff {n k η i : ℕ} (h2k : 2 * k ≤ n) :
    evasiveThreshold n k η + 2 ≤ (i : ℝ) ↔
      η * (n - 2 * k) + (η + 1) * (η + 2) ≤ (η + 1) * i := by
  rw [evasiveThreshold_def]
  have hpos : (0 : ℝ) < (η : ℝ) + 1 := by positivity
  have hsub : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat]
  rw [← hsub]
  have hiff : ((η : ℝ) / ((η : ℝ) + 1)) * ((n - 2 * k : ℕ) : ℝ) + (η : ℝ) + 2 ≤ (i : ℝ) ↔
      (η : ℝ) * ((n - 2 * k : ℕ) : ℝ) + ((η : ℝ) + 1) * ((η : ℝ) + 2) ≤
        ((η : ℝ) + 1) * (i : ℝ) := by
    constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_left h hpos.le
      have hmul : ((η : ℝ) + 1) *
            (((η : ℝ) / ((η : ℝ) + 1)) * ((n - 2 * k : ℕ) : ℝ) + (η : ℝ) + 2) =
          (η : ℝ) * ((n - 2 * k : ℕ) : ℝ) + ((η : ℝ) + 1) * ((η : ℝ) + 2) := by
        field_simp [hpos.ne']; ring
      linarith
    · rw [← mul_le_mul_iff_right₀ hpos]
      have hmul : (((η : ℝ) / ((η : ℝ) + 1)) * ((n - 2 * k : ℕ) : ℝ) + (η : ℝ) + 2) *
            ((η : ℝ) + 1) =
          (η : ℝ) * ((n - 2 * k : ℕ) : ℝ) + ((η : ℝ) + 1) * ((η : ℝ) + 2) := by
        field_simp [hpos.ne']; ring
      linarith
  rw [hiff]
  exact_mod_cast Iff.rfl

end ThresholdDimension

/-! ### 2. Quotient-spread Gruica–Ravagnani upper bound and quantitative asymptotics -/

section AsymptoticBounds

/-- Cauchy–Schwarz upper bound for the quotient Desarguesian spread
$\pi_a(\boldsymbol{\mathcal{D}})$ in $E / a K$. -/
theorem natCard_isEvasive_quotientDesarguesianSpread_le_ubGev {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {K : IntermediateField F E} {a : E}
    (ha : a ≠ 0) (i η : ℕ) :
    (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
        Module.finrank F W = i ∧ IsEvasive (quotientDesarguesianSpread K a) η W} : ℚ) ≤
      ubGev (Nat.card F) (Module.finrank F E - Module.finrank F K) i (Module.finrank F K) η := by
  rw [ubGev_def, ← ncard_quotientDesarguesianSpread ha,
    ← finrank_quotient_scaledSubspace_toSubmodule ha]
  exact partialSpread_ub_ge (isPartialSpread_quotientDesarguesianSpread ha) i η

private lemma div_sub_one_le_two_mul_pow {q m k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (((q ^ m - 1) / (q ^ k - 1) : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ (m - k) := by
  have hqk_ge2 : 2 ≤ q ^ k := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
  have hmul_le : ((q ^ m - 1) / (q ^ k - 1)) * (q ^ k - 1) ≤ q ^ m :=
    (Nat.div_mul_le_self (q ^ m - 1) (q ^ k - 1)).trans (Nat.sub_le _ _)
  have hmulR : (((q ^ m - 1) / (q ^ k - 1) : ℕ) : ℝ) * ((q ^ k - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ m := by
    exact_mod_cast hmul_le
  have hhalf : (q : ℝ) ^ k / 2 ≤ ((q ^ k - 1 : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ≤ (q : ℝ) ^ k := by exact_mod_cast hqk_ge2
    rw [Nat.cast_sub (by omega : 1 ≤ q ^ k), Nat.cast_pow, Nat.cast_one]
    linarith
  have hpow : (q : ℝ) ^ (m - k) * (q : ℝ) ^ k = (q : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  have hq0 : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < q)) k
  nlinarith [show (0 : ℝ) ≤ (((q ^ m - 1) / (q ^ k - 1) : ℕ) : ℝ) from Nat.cast_nonneg _]

private lemma pow_sub_le_div_sub_one {q m k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkm : k ≤ m) :
    q ^ (m - k) ≤ (q ^ m - 1) / (q ^ k - 1) := by
  have hqk_pos : 0 < q ^ k - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
  rw [Nat.le_div_iff_mul_le hqk_pos]
  have h1 : 1 ≤ q ^ (m - k) := Nat.one_le_pow _ _ (by omega)
  have hmul : q ^ (m - k) * (q ^ k - 1) = q ^ m - q ^ (m - k) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.sub_add_cancel hkm]
  rw [hmul]
  exact Nat.sub_le_sub_left h1 (q ^ m)

private lemma qBinomConst_le_exp_two {q : ℝ} (hq : 2 ≤ q) :
    qBinomConst q ≤ Real.exp 2 := by
  refine (qBinomConst_le_exp (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  have hsub : (0 : ℝ) < (q - 1) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_iff₀ hsub]
  nlinarith

private lemma deltaQ_eq_sum_Icc_of_finite {F : Type*} [Field F] [Finite F] {m i k η : ℕ}
    (hk : k ≤ m) :
    deltaQ (Nat.card F) m i k η =
      ∑ h ∈ Finset.Icc (η + 1) k, evasiveSliceCount (Nat.card F) m i k h := by
  have hfn : Module.finrank F (Fin m → F) = m := Module.finrank_fin_fun F
  obtain ⟨S, -, hS⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin m → F)) (h := k)
    (by rw [finrank_top, hfn]; exact hk)
  have hfull : ∑ h ∈ Finset.range (i + 1), evasiveSliceCount (Nat.card F) m i k h =
      qBinom (Nat.card F) m i := by
    have h := Submodule.qBinom_eq_sum_finrank_inf S i
    rw [hfn, hS] at h
    rw [h]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [evasiveSliceCount_of_le _ _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))]
    ring
  have hzero_gt_k : ∀ h, k < h → evasiveSliceCount (Nat.card F) m i k h = 0 := fun h hh ↦ by
    by_cases hi : h ≤ i
    · rw [evasiveSliceCount_of_le _ _ _ _ hi, qBinom_eq_zero_of_lt _ hh, mul_zero]
    · exact evasiveSliceCount_of_gt _ _ _ _ (by omega)
  have hfull_k : ∑ h ∈ Finset.range (k + 1), evasiveSliceCount (Nat.card F) m i k h =
      qBinom (Nat.card F) m i := by
    rw [← hfull]
    by_cases hik : i ≤ k
    · symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun h _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      exact evasiveSliceCount_of_gt _ _ _ _ (by omega)
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun h _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      exact hzero_gt_k h (by omega)
  rw [deltaQ_def, ← hfull_k]
  by_cases hηk : η ≤ k
  · have hsub : Finset.range (η + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
    have hsdiff : Finset.range (k + 1) \ Finset.range (η + 1) = Finset.Icc (η + 1) k := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]; omega
    have hsplit := Finset.sum_sdiff hsub (f := fun h ↦ evasiveSliceCount (Nat.card F) m i k h)
    rw [hsdiff] at hsplit
    omega
  · have hemp : Finset.Icc (η + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hge : ∑ h ∈ Finset.range (k + 1), evasiveSliceCount (Nat.card F) m i k h ≤
        ∑ h ∈ Finset.range (η + 1), evasiveSliceCount (Nat.card F) m i k h :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega

private lemma slice_ratio_le_below_threshold {q n k η i h : ℕ} (hq : 2 ≤ q) (h2k : 2 * k ≤ n)
    (hi_le : i ≤ n - k) (hη_le : (η + 1) * i ≤ η * (n - 2 * k) + η * (η + 1))
    (hh_lo : η + 1 ≤ h) (hh_hi : h ≤ k) :
    2 * (q : ℝ) ^ (n - 2 * k) * (evasiveSliceCount q (n - k) i k h : ℝ) /
        ((qBinom q (n - k) i : ℕ) : ℝ) ≤
      2 * qBinomConst (q : ℝ) ^ 2 / (q : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hC0 : (0 : ℝ) < qBinomConst (q : ℝ) := qBinomConst_pos hq1
  by_cases hhi : h ≤ i
  · by_cases hiu : i - h ≤ n - 2 * k
    · have hm : n - k = n - 2 * k + k := by omega
      have hslice : (evasiveSliceCount q (n - k) i k h : ℝ) =
          (q : ℝ) ^ ((k - h) * (i - h)) * ((qBinom q (n - 2 * k) (i - h) : ℕ) : ℝ) *
            ((qBinom q k h : ℕ) : ℝ) := by
        rw [evasiveSliceCount_of_le _ _ _ _ hhi, show n - k - k = n - 2 * k by omega]
        push_cast; rfl
      have hqb1 : ((qBinom q (n - 2 * k) (i - h) : ℕ) : ℝ) ≤
          qBinomConst (q : ℝ) * (q : ℝ) ^ ((i - h) * (n - 2 * k - (i - h))) :=
        natCast_qBinom_le_qBinomConst_mul_pow hq hiu
      have hqb2 : ((qBinom q k h : ℕ) : ℝ) ≤
          qBinomConst (q : ℝ) * (q : ℝ) ^ (h * (k - h)) :=
        natCast_qBinom_le_qBinomConst_mul_pow hq hh_hi
      have hden_lo : (q : ℝ) ^ (i * (n - k - i)) ≤ ((qBinom q (n - k) i : ℕ) : ℝ) :=
        natCast_pow_mul_sub_le_qBinom hq hi_le
      have hden_pos : (0 : ℝ) < ((qBinom q (n - k) i : ℕ) : ℝ) :=
        lt_of_lt_of_le (pow_pos hq0 _) hden_lo
      have hexp :
          (n - 2 * k) + (k - h) * (i - h) + (i - h) * (n - 2 * k - (i - h)) +
            h * (k - h) + 1 ≤ i * (n - k - i) := by
        zify [h2k, hi_le, hhi, hiu, hh_hi, (by omega : k ≤ n)]
        have hη_leZ : ((η : ℤ) + 1) * (i : ℤ) ≤
            (η : ℤ) * ((n : ℤ) - 2 * (k : ℤ)) + (η : ℤ) * ((η : ℤ) + 1) := by
          zify [h2k] at hη_le; linarith
        have hkey : ((η : ℤ) + 1) * ((h : ℤ) * ((n : ℤ) - 2 * (k : ℤ) - (i : ℤ) + (h : ℤ)) -
            ((n : ℤ) - 2 * (k : ℤ))) =
            (h : ℤ) * (((η : ℤ) + 1) * ((n : ℤ) - 2 * (k : ℤ)) - ((η : ℤ) + 1) * (i : ℤ) +
              ((η : ℤ) + 1) * (h : ℤ)) - ((η : ℤ) + 1) * ((n : ℤ) - 2 * (k : ℤ)) := by ring
        have hstep1 : ((η : ℤ) + 1) * ((n : ℤ) - 2 * (k : ℤ)) - ((η : ℤ) + 1) * (i : ℤ) +
            ((η : ℤ) + 1) * (h : ℤ) ≥
            ((n : ℤ) - 2 * (k : ℤ)) + ((η : ℤ) + 1) * ((h : ℤ) - (η : ℤ)) := by linarith
        have hmul : (h : ℤ) * (((η : ℤ) + 1) * ((n : ℤ) - 2 * (k : ℤ)) -
              ((η : ℤ) + 1) * (i : ℤ) + ((η : ℤ) + 1) * (h : ℤ)) ≥
            (h : ℤ) * (((n : ℤ) - 2 * (k : ℤ)) + ((η : ℤ) + 1) * ((h : ℤ) - (η : ℤ))) :=
          mul_le_mul_of_nonneg_left hstep1 (by omega)
        have hdiff_ge : ((η : ℤ) + 1) *
            ((h : ℤ) * ((n : ℤ) - 2 * (k : ℤ) - (i : ℤ) + (h : ℤ)) -
              ((n : ℤ) - 2 * (k : ℤ))) ≥ ((η : ℤ) + 1) * 1 := by
          have h1 : (0 : ℤ) ≤ ((h : ℤ) - ((η : ℤ) + 1)) * ((n : ℤ) - 2 * (k : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          have h2 : (1 : ℤ) ≤ (h : ℤ) - (η : ℤ) := by omega
          have h2h : (1 : ℤ) ≤ (h : ℤ) * ((h : ℤ) - (η : ℤ)) := by
            have hh1 : (1 : ℤ) ≤ (h : ℤ) := by omega
            nlinarith
          have h3 : ((η : ℤ) + 1) ≤ (h : ℤ) * ((η : ℤ) + 1) * ((h : ℤ) - (η : ℤ)) := by
            nlinarith
          nlinarith
        have hgap : (1 : ℤ) ≤
            (h : ℤ) * ((n : ℤ) - 2 * (k : ℤ) - (i : ℤ) + (h : ℤ)) - ((n : ℤ) - 2 * (k : ℤ)) := by
          nlinarith
        nlinarith
      have hpow_le :
          (q : ℝ) ^ ((n - 2 * k) + (k - h) * (i - h) + (i - h) * (n - 2 * k - (i - h)) +
              h * (k - h)) * (q : ℝ) ≤ (q : ℝ) ^ (i * (n - k - i)) := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hq1.le hexp
      have hnum_le :
          2 * (q : ℝ) ^ (n - 2 * k) * (evasiveSliceCount q (n - k) i k h : ℝ) ≤
            2 * qBinomConst (q : ℝ) ^ 2 *
              (q : ℝ) ^ ((n - 2 * k) + (k - h) * (i - h) +
                (i - h) * (n - 2 * k - (i - h)) + h * (k - h)) := by
        rw [hslice]
        have hprod : ((qBinom q (n - 2 * k) (i - h) : ℕ) : ℝ) * ((qBinom q k h : ℕ) : ℝ) ≤
            (qBinomConst (q : ℝ) * (q : ℝ) ^ ((i - h) * (n - 2 * k - (i - h)))) *
              (qBinomConst (q : ℝ) * (q : ℝ) ^ (h * (k - h))) :=
          mul_le_mul hqb1 hqb2 (Nat.cast_nonneg _) (by positivity)
        have hscale := mul_le_mul_of_nonneg_left hprod
          (show (0 : ℝ) ≤ 2 * (q : ℝ) ^ (n - 2 * k) * (q : ℝ) ^ ((k - h) * (i - h)) by positivity)
        have hrew :
            2 * (q : ℝ) ^ (n - 2 * k) * (q : ℝ) ^ ((k - h) * (i - h)) *
                ((qBinomConst (q : ℝ) * (q : ℝ) ^ ((i - h) * (n - 2 * k - (i - h)))) *
                  (qBinomConst (q : ℝ) * (q : ℝ) ^ (h * (k - h)))) =
              2 * qBinomConst (q : ℝ) ^ 2 *
                (q : ℝ) ^ ((n - 2 * k) + (k - h) * (i - h) +
                  (i - h) * (n - 2 * k - (i - h)) + h * (k - h)) := by
          simp only [pow_add]; ring
        linarith
      rw [div_le_div_iff₀ hden_pos hq0]
      calc 2 * (q : ℝ) ^ (n - 2 * k) * (evasiveSliceCount q (n - k) i k h : ℝ) * (q : ℝ)
          ≤ 2 * qBinomConst (q : ℝ) ^ 2 *
              (q : ℝ) ^ ((n - 2 * k) + (k - h) * (i - h) +
                (i - h) * (n - 2 * k - (i - h)) + h * (k - h)) * (q : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_le hq0.le
        _ = 2 * qBinomConst (q : ℝ) ^ 2 *
              ((q : ℝ) ^ ((n - 2 * k) + (k - h) * (i - h) +
                (i - h) * (n - 2 * k - (i - h)) + h * (k - h)) * (q : ℝ)) := by ring
        _ ≤ 2 * qBinomConst (q : ℝ) ^ 2 * (q : ℝ) ^ (i * (n - k - i)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ 2 * qBinomConst (q : ℝ) ^ 2 * ((qBinom q (n - k) i : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hden_lo (by positivity)
    · have h0 : evasiveSliceCount q (n - k) i k h = 0 := by
        rw [evasiveSliceCount_of_le _ _ _ _ hhi,
          qBinom_eq_zero_of_lt q (by omega : n - k - k < i - h)]
        simp
      rw [h0]
      simp only [CharP.cast_eq_zero, mul_zero, zero_div]
      positivity
  · rw [evasiveSliceCount_of_gt _ _ _ _ (by omega)]
    simp only [CharP.cast_eq_zero, mul_zero, zero_div]
    positivity

/-- Quantitative asymptotic density below the threshold ($i \le \gamma$): for every $\varepsilon >
0$, there exists $Q$ such that for every finite field tower $F \subseteq K \subseteq E$ with
$|F| \ge Q$, $\dim_F K = k$, $\dim_F E = n$, and $a \in E^\times$, the fraction of
$(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive $i$-dimensional subspaces of $E / a K$ lies in
$[1 - \varepsilon, 1]$. -/
theorem quotientDesarguesianSpread_evasive_prob_near_one {n k η i : ℕ} (hη : 1 ≤ η) (hηk : η < k)
    (h2k : 2 * k ≤ n) (hi_le : i ≤ n - k) (hi_thr : (i : ℝ) ≤ evasiveThreshold n k η) :
    ∀ ε > (0 : ℝ), ∃ Q : ℕ, ∀ {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
      [FiniteDimensional F E] (K : IntermediateField F E) (a : E),
      a ≠ 0 → Module.finrank F K = k → Module.finrank F E = n → Q ≤ Nat.card F →
      1 - ε ≤ (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
          Module.finrank F W = i ∧ IsEvasive (quotientDesarguesianSpread K a) η W} : ℝ) /
        ((qBinom (Nat.card F) (n - k) i : ℕ) : ℝ) := by
  intro ε hε
  let Q : ℕ := max 2 (Nat.ceil (2 * (k : ℝ) * Real.exp 2 ^ 2 / ε) + 1)
  refine ⟨Q, fun {F E} _ _ _ _ _ K a ha hK hE hqQ ↦ ?_⟩
  set q := Nat.card F
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hqQ
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < ((qBinom q (n - k) i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos q hi_le)
  have hlb : (evasiveLowerBound q (n - k) i k η : ℝ) / ((qBinom q (n - k) i : ℕ) : ℝ) ≤
      (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
          Module.finrank F W = i ∧ IsEvasive (quotientDesarguesianSpread K a) η W} : ℝ) /
        ((qBinom q (n - k) i : ℕ) : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have h := evasiveLowerBound_le_natCard_isEvasive_quotientDesarguesianSpread (K := K) ha i η
    rw [hE, hK] at h
    exact_mod_cast h
  have hlb_eq : (evasiveLowerBound q (n - k) i k η : ℝ) / ((qBinom q (n - k) i : ℕ) : ℝ) =
      1 - (((q ^ (n - k) - 1) / (q ^ k - 1) : ℕ) : ℝ) * (deltaQ q (n - k) i k η : ℝ) /
        ((qBinom q (n - k) i : ℕ) : ℝ) := by
    rw [evasiveLowerBound_def, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, sub_div, div_self hden_pos.ne']
  have hη_int := (le_evasiveThreshold_iff h2k).mp hi_thr
  have hM : (((q ^ (n - k) - 1) / (q ^ k - 1) : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ (n - 2 * k) := by
    simpa [show n - k - k = n - 2 * k by omega] using
      div_sub_one_le_two_mul_pow hq2 (by omega : 1 ≤ k) (by omega : k ≤ n - k)
  have hdelta : (deltaQ q (n - k) i k η : ℝ) =
      ∑ h ∈ Finset.Icc (η + 1) k, (evasiveSliceCount q (n - k) i k h : ℝ) := by
    rw [deltaQ_eq_sum_Icc_of_finite (F := F) (by omega : k ≤ n - k), Nat.cast_sum]
  have herr_le :
      (((q ^ (n - k) - 1) / (q ^ k - 1) : ℕ) : ℝ) * (deltaQ q (n - k) i k η : ℝ) /
          ((qBinom q (n - k) i : ℕ) : ℝ) ≤
        2 * (k : ℝ) * Real.exp 2 ^ 2 / (q : ℝ) := by
    have hstep1 :
        (((q ^ (n - k) - 1) / (q ^ k - 1) : ℕ) : ℝ) * (deltaQ q (n - k) i k η : ℝ) /
            ((qBinom q (n - k) i : ℕ) : ℝ) ≤
          2 * (q : ℝ) ^ (n - 2 * k) * (deltaQ q (n - k) i k η : ℝ) /
            ((qBinom q (n - k) i : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      exact mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)
    refine hstep1.trans ?_
    rw [hdelta, Finset.mul_sum]
    have hsum_div :
        (∑ h ∈ Finset.Icc (η + 1) k,
            2 * (q : ℝ) ^ (n - 2 * k) * (evasiveSliceCount q (n - k) i k h : ℝ)) /
          ((qBinom q (n - k) i : ℕ) : ℝ) =
        ∑ h ∈ Finset.Icc (η + 1) k,
          2 * (q : ℝ) ^ (n - 2 * k) * (evasiveSliceCount q (n - k) i k h : ℝ) /
            ((qBinom q (n - k) i : ℕ) : ℝ) := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [hsum_div]
    calc ∑ h ∈ Finset.Icc (η + 1) k,
            2 * (q : ℝ) ^ (n - 2 * k) * (evasiveSliceCount q (n - k) i k h : ℝ) /
              ((qBinom q (n - k) i : ℕ) : ℝ)
        ≤ ∑ _h ∈ Finset.Icc (η + 1) k, (2 * qBinomConst (q : ℝ) ^ 2 / (q : ℝ)) := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          rcases Finset.mem_Icc.mp hh with ⟨hlo, hhi⟩
          exact slice_ratio_le_below_threshold hq2 h2k hi_le hη_int hlo hhi
      _ = ((Finset.Icc (η + 1) k).card : ℝ) * (2 * qBinomConst (q : ℝ) ^ 2 / (q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (2 * Real.exp 2 ^ 2 / (q : ℝ)) := by
          have hcard : ((Finset.Icc (η + 1) k).card : ℝ) ≤ (k : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (show k + 1 - (η + 1) ≤ k by omega)
          have hC : qBinomConst (q : ℝ) ^ 2 ≤ Real.exp 2 ^ 2 := by
            nlinarith [qBinomConst_le_exp_two hqR, qBinomConst_pos (by linarith : (1 : ℝ) < q)]
          have hfrac : 2 * qBinomConst (q : ℝ) ^ 2 / (q : ℝ) ≤ 2 * Real.exp 2 ^ 2 / (q : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hq0.le
          exact mul_le_mul hcard hfrac (by positivity) (Nat.cast_nonneg _)
      _ = 2 * (k : ℝ) * Real.exp 2 ^ 2 / (q : ℝ) := by ring
  have hq_big : 2 * (k : ℝ) * Real.exp 2 ^ 2 / (q : ℝ) ≤ ε := by
    have hq_ge : 2 * (k : ℝ) * Real.exp 2 ^ 2 / ε ≤ (q : ℝ) := by
      have h1 : Nat.ceil (2 * (k : ℝ) * Real.exp 2 ^ 2 / ε) ≤ q :=
        le_trans (by omega) (le_trans (le_max_right _ _) hqQ)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hq0]
    have := (div_le_iff₀ hε).mp hq_ge
    linarith
  linarith

private lemma ubGev_ratio_mono {C M P₁ P₂ W₁ W₂ : ℝ} (hC : 0 < C) (hM : 1 ≤ M)
    (hP1 : 0 < P₁) (hP : P₁ ≤ P₂) (hW1 : 0 ≤ W₁) (hW : W₁ ≤ W₂) :
    1 - M * P₂ ^ 2 / (C * (P₂ + (M - 1) * W₁)) ≤
      1 - M * P₁ ^ 2 / (C * (P₁ + (M - 1) * W₂)) := by
  have hA1 : 0 ≤ (M - 1) * W₁ := mul_nonneg (by linarith) hW1
  have hA2 : 0 ≤ (M - 1) * W₂ := mul_nonneg (by linarith) (hW1.trans hW)
  have hA : (M - 1) * W₁ ≤ (M - 1) * W₂ := mul_le_mul_of_nonneg_left hW (by linarith)
  have hden1 : 0 < C * (P₁ + (M - 1) * W₂) := mul_pos hC (by linarith)
  have hden2 : 0 < C * (P₂ + (M - 1) * W₁) := mul_pos hC (by linarith)
  suffices h : M * P₁ ^ 2 / (C * (P₁ + (M - 1) * W₂)) ≤
      M * P₂ ^ 2 / (C * (P₂ + (M - 1) * W₁)) by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hdiff :
      M * P₂ ^ 2 * (C * (P₁ + (M - 1) * W₂)) - M * P₁ ^ 2 * (C * (P₂ + (M - 1) * W₁)) =
        M * C * (P₁ * P₂ * (P₂ - P₁) + (M - 1) * (P₂ ^ 2 * W₂ - P₁ ^ 2 * W₁)) := by ring
  have h1 : 0 ≤ P₁ * P₂ * (P₂ - P₁) :=
    mul_nonneg (mul_nonneg hP1.le (by linarith)) (by linarith)
  have h2 : P₁ ^ 2 * W₁ ≤ P₂ ^ 2 * W₂ :=
    mul_le_mul (by nlinarith) hW hW1 (sq_nonneg P₂)
  nlinarith [mul_nonneg (show 0 ≤ M * C by positivity)
    (add_nonneg h1 (mul_nonneg (by linarith : 0 ≤ M - 1) (sub_nonneg.mpr h2)))]

private lemma ubGev_case3_bound {F : Type*} [Field F] [Finite F] {n k η i : ℕ}
    (hη : 1 ≤ η) (hηk : η < k) (h3k : 3 * k ≤ n)
    (hi_lo : η * (n - 2 * k) + (η + 1) * (η + 2) ≤ (η + 1) * i)
    (hi_hi : i ≤ n - 2 * k + η) :
    (ubGev (Nat.card F) (n - k) i k η : ℝ) / ((qBinom (Nat.card F) (n - k) i : ℕ) : ℝ) ≤
      2 * qBinomConst (Nat.card F : ℝ) / (Nat.card F : ℝ) +
        (1 - 1 / qBinomConst (Nat.card F : ℝ) ^ 2) := by
  set q := Nat.card F
  set m := n - k
  set u := n - 2 * k
  set d := η + 1
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hC1 : 1 < qBinomConst (q : ℝ) := one_lt_qBinomConst hq1
  have hC0 : (0 : ℝ) < qBinomConst (q : ℝ) := by linarith
  have hdk : d ≤ k := by omega
  have hku : k ≤ u := by omega
  have h2km : 2 * k ≤ m := by omega
  have him : i ≤ m := by omega
  have h2di : 2 * d ≤ i := by
    have hd_def : d = η + 1 := rfl
    have hηu : η * d ≤ η * u := Nat.mul_le_mul_left η (by omega)
    nlinarith
  have hidu : i - d ≤ u := by omega
  have h2dm : 2 * d ≤ m := by omega
  set C : ℝ := ((qBinom q m i : ℕ) : ℝ)
  set M : ℝ := (((q ^ m - 1) / (q ^ k - 1) : ℕ) : ℝ)
  set P : ℝ := (partialQ q m i k η : ℝ)
  set W : ℝ := (omegaQ q m i k η : ℝ)
  set P₀ : ℝ := (evasiveSliceCount q m i k d : ℝ)
  set W₀ : ℝ :=
    ((qBinom q k d : ℕ) : ℝ) ^ 2 * ((qBinom q (m - 2 * d) (i - 2 * d) : ℕ) : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.qBinom_pos q him)
  have hqu_le_M : (q : ℝ) ^ u ≤ M := by
    have h := pow_sub_le_div_sub_one hq2 (by omega : 1 ≤ k) (by omega : k ≤ m)
    rw [show m - k = u by omega] at h
    dsimp only [M]
    exact_mod_cast h
  have hqu_ge2 : (2 : ℝ) ≤ (q : ℝ) ^ u := by
    have : 2 ≤ q ^ u := by
      calc 2 ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ u := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hM1 : 1 < M := by linarith
  have hP0_eq : P₀ = (q : ℝ) ^ ((k - d) * (i - d)) * ((qBinom q u (i - d) : ℕ) : ℝ) *
      ((qBinom q k d : ℕ) : ℝ) := by
    dsimp only [P₀]
    rw [evasiveSliceCount_of_le _ _ _ _ (by omega : d ≤ i), show m - k = u by omega]
    push_cast; rfl
  have hP0_pos : 0 < P₀ := by
    rw [hP0_eq]
    have h1 : (0 : ℝ) < ((qBinom q u (i - d) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q hidu)
    have h2 : (0 : ℝ) < ((qBinom q k d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q hdk)
    positivity
  have hP0_le_P : P₀ ≤ P := by
    dsimp only [P₀, P]
    exact_mod_cast evasiveSliceCount_le_partialQ (q := q) (n := m) (i := i) (k := k) (η := η)
      (h := d) (by omega) le_rfl
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    exact_mod_cast omegaQ_nonneg (F := F) (n := m) (i := i) (k := k) (η := η) h2km
  have hW_le_W0 : W ≤ W₀ := by
    dsimp only [W, W₀]
    exact_mod_cast omegaQ_le_qBinom_sq_mul_qBinom (F := F) (n := m) (i := i) (k := k) (η := η)
      h2km h2di
  have hW0_pos : 0 < W₀ := by
    have h1 : (0 : ℝ) < ((qBinom q k d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.qBinom_pos q hdk)
    have h2 : (0 : ℝ) < ((qBinom q (m - 2 * d) (i - 2 * d) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega))
    positivity
  have hub_eq : (ubGev q m i k η : ℝ) / C = 1 - M * P ^ 2 / (C * (P + (M - 1) * W)) := by
    rw [ubGev_def]
    push_cast
    rw [sub_div, div_self hC_pos.ne', div_div, mul_comm C]
  rw [hub_eq]
  refine (ubGev_ratio_mono hC_pos hM1.le hP0_pos hP0_le_P hW_nn hW_le_W0).trans ?_
  have hP0_sq_div : 1 / qBinomConst (q : ℝ) ^ 2 ≤ P₀ ^ 2 / (C * W₀) := by
    have hqb_u : (q : ℝ) ^ ((i - d) * (u - (i - d))) ≤ ((qBinom q u (i - d) : ℕ) : ℝ) :=
      natCast_pow_mul_sub_le_qBinom hq2 hidu
    have hC_ub : C ≤ qBinomConst (q : ℝ) * (q : ℝ) ^ (i * (m - i)) :=
      natCast_qBinom_le_qBinomConst_mul_pow hq2 him
    have hW0_ub : W₀ ≤ qBinomConst (q : ℝ) * ((qBinom q k d : ℕ) : ℝ) ^ 2 *
        (q : ℝ) ^ ((i - 2 * d) * (m - 2 * d - (i - 2 * d))) := by
      have h := natCast_qBinom_le_qBinomConst_mul_pow hq2 (show i - 2 * d ≤ m - 2 * d by omega)
      calc W₀ = ((qBinom q k d : ℕ) : ℝ) ^ 2 * ((qBinom q (m - 2 * d) (i - 2 * d) : ℕ) : ℝ) := rfl
        _ ≤ ((qBinom q k d : ℕ) : ℝ) ^ 2 *
              (qBinomConst (q : ℝ) * (q : ℝ) ^ ((i - 2 * d) * (m - 2 * d - (i - 2 * d)))) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by ring
    have hexp_eq : 2 * ((k - d) * (i - d) + (i - d) * (u - (i - d))) =
        i * (m - i) + (i - 2 * d) * (m - 2 * d - (i - 2 * d)) := by
      have h1 : i - 2 * d ≤ m - 2 * d := by omega
      have hmu : (m : ℤ) = (u : ℤ) + (k : ℤ) := by omega
      zify [hdk, hidu, him, h2di, h2dm, h1, (by omega : d ≤ i)]
      rw [hmu]
      ring
    have hP0_lo : (q : ℝ) ^ ((k - d) * (i - d) + (i - d) * (u - (i - d))) *
        ((qBinom q k d : ℕ) : ℝ) ≤ P₀ := by
      rw [hP0_eq, pow_add]
      have h1 := mul_le_mul_of_nonneg_left hqb_u (pow_nonneg hq0.le ((k - d) * (i - d)))
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    rw [div_le_div_iff₀ (sq_pos_of_pos hC0) (mul_pos hC_pos hW0_pos), one_mul]
    calc C * W₀
        ≤ (qBinomConst (q : ℝ) * (q : ℝ) ^ (i * (m - i))) *
            (qBinomConst (q : ℝ) * ((qBinom q k d : ℕ) : ℝ) ^ 2 *
              (q : ℝ) ^ ((i - 2 * d) * (m - 2 * d - (i - 2 * d)))) :=
          mul_le_mul hC_ub hW0_ub hW0_pos.le (by positivity)
      _ = qBinomConst (q : ℝ) ^ 2 *
            ((q : ℝ) ^ (i * (m - i) + (i - 2 * d) * (m - 2 * d - (i - 2 * d))) *
              ((qBinom q k d : ℕ) : ℝ) ^ 2) := by rw [pow_add]; ring
      _ = qBinomConst (q : ℝ) ^ 2 *
            ((q : ℝ) ^ ((k - d) * (i - d) + (i - d) * (u - (i - d))) *
              ((qBinom q k d : ℕ) : ℝ)) ^ 2 := by rw [← hexp_eq, mul_pow, ← pow_mul, mul_comm 2]
      _ ≤ qBinomConst (q : ℝ) ^ 2 * P₀ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (by positivity) hP0_lo 2
      _ = P₀ ^ 2 * qBinomConst (q : ℝ) ^ 2 := by ring
  have hratio_le : P₀ / ((M - 1) * W₀) ≤ 2 * qBinomConst (q : ℝ) / (q : ℝ) := by
    have hM_half : (q : ℝ) ^ u / 2 ≤ M - 1 := by linarith
    have hP0_ub : P₀ ≤ qBinomConst (q : ℝ) *
        (q : ℝ) ^ ((k - d) * (i - d) + (i - d) * (u - (i - d))) * ((qBinom q k d : ℕ) : ℝ) := by
      rw [hP0_eq, pow_add]
      have h := natCast_qBinom_le_qBinomConst_mul_pow hq2 hidu
      have h1 := mul_le_mul_of_nonneg_left h (pow_nonneg hq0.le ((k - d) * (i - d)))
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (qBinom q k d))
      linarith
    have hW0_lo : ((qBinom q k d : ℕ) : ℝ) *
        (q : ℝ) ^ (d * (k - d) + (i - 2 * d) * (m - 2 * d - (i - 2 * d))) ≤ W₀ := by
      have h1 := natCast_pow_mul_sub_le_qBinom hq2 hdk
      have h2 := natCast_pow_mul_sub_le_qBinom hq2 (show i - 2 * d ≤ m - 2 * d by omega)
      have h3 := mul_le_mul h1 h2 (pow_nonneg hq0.le _) (Nat.cast_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (qBinom q k d))
      have hrew : ((qBinom q k d : ℕ) : ℝ) *
            ((q : ℝ) ^ (d * (k - d)) * (q : ℝ) ^ ((i - 2 * d) * (m - 2 * d - (i - 2 * d)))) =
          ((qBinom q k d : ℕ) : ℝ) *
            (q : ℝ) ^ (d * (k - d) + (i - 2 * d) * (m - 2 * d - (i - 2 * d))) := by
        rw [pow_add]
      have hrew2 : ((qBinom q k d : ℕ) : ℝ) *
            (((qBinom q k d : ℕ) : ℝ) * ((qBinom q (m - 2 * d) (i - 2 * d) : ℕ) : ℝ)) = W₀ := by
        dsimp only [W₀]; ring
      linarith
    have hexp_gap :
        (k - d) * (i - d) + (i - d) * (u - (i - d)) + 1 ≤
          u + (d * (k - d) + (i - 2 * d) * (m - 2 * d - (i - 2 * d))) := by
      have h1 : i - 2 * d ≤ m - 2 * d := by omega
      have hmu : (m : ℤ) = (u : ℤ) + (k : ℤ) := by omega
      have hdZ : (d : ℤ) = (η : ℤ) + 1 := by omega
      have hi_loZ : (η : ℤ) * (u : ℤ) + (d : ℤ) * ((η : ℤ) + 2) ≤ (d : ℤ) * (i : ℤ) := by
        exact_mod_cast hi_lo
      zify [hdk, hidu, him, h2di, h2dm, h1, (by omega : d ≤ i)]
      rw [hmu]
      nlinarith
    have hpow_gap : (q : ℝ) ^ ((k - d) * (i - d) + (i - d) * (u - (i - d))) * (q : ℝ) ≤
        (q : ℝ) ^ u * (q : ℝ) ^ (d * (k - d) + (i - 2 * d) * (m - 2 * d - (i - 2 * d))) := by
      rw [← pow_succ, ← pow_add]
      exact pow_le_pow_right₀ hq1.le hexp_gap
    rw [div_le_div_iff₀ (mul_pos (by linarith) hW0_pos) hq0]
    calc P₀ * (q : ℝ)
        ≤ qBinomConst (q : ℝ) *
            ((q : ℝ) ^ ((k - d) * (i - d) + (i - d) * (u - (i - d))) * (q : ℝ)) *
              ((qBinom q k d : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_right hP0_ub hq0.le; linarith
      _ ≤ qBinomConst (q : ℝ) *
            ((q : ℝ) ^ u * (q : ℝ) ^ (d * (k - d) + (i - 2 * d) * (m - 2 * d - (i - 2 * d)))) *
              ((qBinom q k d : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left hpow_gap hC0.le
      _ = 2 * qBinomConst (q : ℝ) *
            (((q : ℝ) ^ u / 2) *
              (((qBinom q k d : ℕ) : ℝ) *
                (q : ℝ) ^ (d * (k - d) + (i - 2 * d) * (m - 2 * d - (i - 2 * d))))) := by ring
      _ ≤ 2 * qBinomConst (q : ℝ) * ((M - 1) * W₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hM_half hW0_lo (by positivity) (by linarith)
  have hB_pos : 0 < (M - 1) * W₀ := mul_pos (by linarith) hW0_pos
  have hden_pos : 0 < P₀ + (M - 1) * W₀ := add_pos hP0_pos hB_pos
  have hstep : 1 - M * P₀ ^ 2 / (C * (P₀ + (M - 1) * W₀)) ≤
      P₀ / ((M - 1) * W₀) + (1 - 1 / qBinomConst (q : ℝ) ^ 2) := by
    have hM_drop : (M - 1) * P₀ ^ 2 / (C * (P₀ + (M - 1) * W₀)) ≤
        M * P₀ ^ 2 / (C * (P₀ + (M - 1) * W₀)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        (mul_pos hC_pos hden_pos).le
    have hrew : 1 - (M - 1) * P₀ ^ 2 / (C * (P₀ + (M - 1) * W₀)) =
        (P₀ + (M - 1) * W₀ * (1 - P₀ ^ 2 / (C * W₀))) / (P₀ + (M - 1) * W₀) := by
      field_simp [hC_pos.ne', hden_pos.ne', hW0_pos.ne']; ring
    have hη_nn : 0 ≤ 1 - 1 / qBinomConst (q : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hC0)]; nlinarith
    have hnum_le : P₀ + (M - 1) * W₀ * (1 - P₀ ^ 2 / (C * W₀)) ≤
        P₀ + (M - 1) * W₀ * (1 - 1 / qBinomConst (q : ℝ) ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hP0_sq_div 1) hB_pos.le) P₀
    have hdiv_le :
        (P₀ + (M - 1) * W₀ * (1 - P₀ ^ 2 / (C * W₀))) / (P₀ + (M - 1) * W₀) ≤
          P₀ / (P₀ + (M - 1) * W₀) +
            ((M - 1) * W₀ / (P₀ + (M - 1) * W₀)) * (1 - 1 / qBinomConst (q : ℝ) ^ 2) := by
      calc (P₀ + (M - 1) * W₀ * (1 - P₀ ^ 2 / (C * W₀))) / (P₀ + (M - 1) * W₀)
          ≤ (P₀ + (M - 1) * W₀ * (1 - 1 / qBinomConst (q : ℝ) ^ 2)) / (P₀ + (M - 1) * W₀) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = P₀ / (P₀ + (M - 1) * W₀) +
              ((M - 1) * W₀ / (P₀ + (M - 1) * W₀)) * (1 - 1 / qBinomConst (q : ℝ) ^ 2) := by
            rw [add_div, mul_div_right_comm]
    have h1 : P₀ / (P₀ + (M - 1) * W₀) ≤ P₀ / ((M - 1) * W₀) :=
      div_le_div_of_nonneg_left hP0_pos.le hB_pos (le_add_of_nonneg_left hP0_pos.le)
    have h2 : (M - 1) * W₀ / (P₀ + (M - 1) * W₀) ≤ 1 :=
      (div_le_one hden_pos).mpr (le_add_of_nonneg_left hP0_pos.le)
    have h3 : ((M - 1) * W₀ / (P₀ + (M - 1) * W₀)) * (1 - 1 / qBinomConst (q : ℝ) ^ 2) ≤
        1 - 1 / qBinomConst (q : ℝ) ^ 2 :=
      mul_le_of_le_one_left hη_nn h2
    calc 1 - M * P₀ ^ 2 / (C * (P₀ + (M - 1) * W₀))
        ≤ 1 - (M - 1) * P₀ ^ 2 / (C * (P₀ + (M - 1) * W₀)) := sub_le_sub_left hM_drop 1
      _ = (P₀ + (M - 1) * W₀ * (1 - P₀ ^ 2 / (C * W₀))) / (P₀ + (M - 1) * W₀) := hrew
      _ ≤ P₀ / (P₀ + (M - 1) * W₀) +
            ((M - 1) * W₀ / (P₀ + (M - 1) * W₀)) * (1 - 1 / qBinomConst (q : ℝ) ^ 2) := hdiv_le
      _ ≤ P₀ / ((M - 1) * W₀) + (1 - 1 / qBinomConst (q : ℝ) ^ 2) := add_le_add h1 h3
  exact hstep.trans (add_le_add_left hratio_le _)

/-- Quantitative asymptotic sparsity above the threshold ($i \ge \gamma + 2$): for every
$\varepsilon > 0$, there exists $Q$ such that for every finite field tower $F \subseteq K \subseteq
E$ with $|F| \ge Q$, $\dim_F K = k$, $\dim_F E = n$, and $a \in E^\times$, the fraction of
$(\pi_a(\boldsymbol{\mathcal{D}}), \eta)$-evasive $i$-dimensional subspaces of $E / a K$ is at
most $\varepsilon$. -/
theorem quotientDesarguesianSpread_evasive_prob_near_zero {n k η i : ℕ} (hη : 1 ≤ η) (hηk : η < k)
    (h2k : 2 * k ≤ n) (hi_le : i ≤ n - k) (hi_thr : evasiveThreshold n k η + 2 ≤ (i : ℝ)) :
    ∀ ε > (0 : ℝ), ∃ Q : ℕ, ∀ {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
      [FiniteDimensional F E] (K : IntermediateField F E) (a : E),
      a ≠ 0 → Module.finrank F K = k → Module.finrank F E = n → Q ≤ Nat.card F →
      (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
          Module.finrank F W = i ∧ IsEvasive (quotientDesarguesianSpread K a) η W} : ℝ) /
        ((qBinom (Nat.card F) (n - k) i : ℕ) : ℝ) ≤ ε := by
  intro ε hε
  have hlim : Tendsto (fun q : ℝ ↦ 2 * qBinomConst q / q + (1 - 1 / qBinomConst q ^ 2))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun q : ℝ ↦ 2 * qBinomConst q / q) atTop (nhds 0) := by
      have hmul := (tendsto_const_nhds (x := (2 : ℝ)).mul tendsto_qBinomConst_atTop).mul
        tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv, mul_assoc] using hmul
    have h2 : Tendsto (fun q : ℝ ↦ 1 - 1 / qBinomConst q ^ 2) atTop (nhds 0) := by
      have hsq : Tendsto (fun q : ℝ ↦ qBinomConst q ^ 2) atTop (nhds 1) := by
        simpa using tendsto_qBinomConst_atTop.pow 2
      have hdiv : Tendsto (fun q : ℝ ↦ 1 / qBinomConst q ^ 2) atTop (nhds 1) := by
        simpa [one_div] using hsq.inv₀ one_ne_zero
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hdiv
    simpa using h1.add h2
  obtain ⟨Q₀, hQ₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max 2 (Nat.ceil Q₀), fun {F E} _ _ _ _ _ K a ha hK hE hqQ ↦ ?_⟩
  have hden_pos : (0 : ℝ) < ((qBinom (Nat.card F) (n - k) i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos (Nat.card F) hi_le)
  have hspread_ne : (quotientDesarguesianSpread K a).Nonempty := by
    have : Finite (E ⧸ scaledSubspace F a K.toSubmodule) := Module.finite_of_finite F
    have hnc : 0 < (quotientDesarguesianSpread K a).ncard := by
      rw [ncard_quotientDesarguesianSpread ha, hE, hK]
      exact lt_of_lt_of_le (Nat.pow_pos (by have := Finite.one_lt_card (α := F); omega))
        (pow_sub_le_div_sub_one Finite.one_lt_card (by omega) (by omega))
    exact (Set.ncard_pos (Set.toFinite _)).mp hnc
  by_cases hhigh : n - 2 * k + η + 1 ≤ i
  · have hemp : IsEmpty {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
        Module.finrank F W = i ∧ IsEvasive (quotientDesarguesianSpread K a) η W} := by
      refine ⟨fun ⟨W, hWdim, hWev⟩ ↦ ?_⟩
      obtain ⟨S, hS⟩ := hspread_ne
      have hSdim : Module.finrank F S = k := by
        have := (isPartialSpread_quotientDesarguesianSpread (K := K) ha).1 S hS
        rwa [hK] at this
      have hinf_le : Module.finrank F ↥(W ⊓ S) ≤ η := isEvasive_iff.mp hWev S hS
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W S
      have hsup_le : Module.finrank F ↥(W ⊔ S) ≤ n - k := by
        have := Submodule.finrank_le (W ⊔ S)
        rwa [finrank_quotient_scaledSubspace_toSubmodule ha, hE, hK] at this
      omega
    rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero, zero_div]
    exact hε.le
  · have h3k : 3 * k ≤ n := by
      have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
      have hmul := Module.finrank_mul_finrank F K E
      rw [hK, hE] at hmul
      have hr2 : 2 ≤ Module.finrank K E := by nlinarith
      by_contra hlt
      have hr_eq : Module.finrank K E = 2 := by nlinarith
      have hn2k : n = 2 * k := by rw [hr_eq] at hmul; omega
      have hi_int := (evasiveThreshold_add_two_le_iff h2k).mp hi_thr
      rw [hn2k, Nat.sub_self, mul_zero, zero_add] at hi_int
      have : η + 2 ≤ i := by nlinarith
      omega
    have hub_rat := natCard_isEvasive_quotientDesarguesianSpread_le_ubGev (K := K) ha i η
    rw [hE, hK] at hub_rat
    have hub_real :
        (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
            Module.finrank F W = i ∧ IsEvasive (quotientDesarguesianSpread K a) η W} : ℝ) /
          ((qBinom (Nat.card F) (n - k) i : ℕ) : ℝ) ≤
        (ubGev (Nat.card F) (n - k) i k η : ℝ) / ((qBinom (Nat.card F) (n - k) i : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      exact_mod_cast hub_rat
    have hcase3 := ubGev_case3_bound (F := F) hη hηk h3k
      ((evasiveThreshold_add_two_le_iff h2k).mp hi_thr) (by omega)
    have hq_ge : Q₀ ≤ (Nat.card F : ℝ) :=
      (Nat.le_ceil Q₀).trans (by exact_mod_cast le_trans (le_max_right _ _) hqQ)
    have hbound : 2 * qBinomConst (Nat.card F : ℝ) / (Nat.card F : ℝ) +
        (1 - 1 / qBinomConst (Nat.card F : ℝ) ^ 2) ≤ ε := by
      have hdist := hQ₀ (Nat.card F : ℝ) hq_ge
      rw [Real.dist_eq, sub_zero] at hdist
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _) hdist)
    exact hub_real.trans (hcase3.trans hbound)

/-- Sequence limit form of the asymptotic density theorem ($i \le \gamma$): along any family of
finite field towers $F_m \subseteq K_m \subseteq E_m$ of fixed degrees $k, n$ with
$|F_m| \to \infty$, the fraction of $(\pi_{a_m}(\boldsymbol{\mathcal{D}}_m), \eta)$-evasive
$i$-dimensional subspaces of $E_m / a_m K_m$ converges to $1$. -/
theorem tendsto_quotientDesarguesianSpread_evasive_prob_one {n k η i : ℕ}
    (hη : 1 ≤ η) (hηk : η < k) (h2k : 2 * k ≤ n) (hi_le : i ≤ n - k)
    (hi_thr : (i : ℝ) ≤ evasiveThreshold n k η)
    (F E : ℕ → Type*) [∀ m, Field (F m)] [∀ m, Finite (F m)] [∀ m, Field (E m)]
    [∀ m, Algebra (F m) (E m)] [∀ m, FiniteDimensional (F m) (E m)]
    (K : ∀ m, IntermediateField (F m) (E m)) (a : ∀ m, E m)
    (ha : ∀ m, a m ≠ 0) (hK : ∀ m, Module.finrank (F m) (K m) = k)
    (hE : ∀ m, Module.finrank (F m) (E m) = n)
    (hq : Tendsto (fun m ↦ (Nat.card (F m) : ℝ)) atTop atTop) :
    Tendsto (fun m ↦
      (Nat.card {W : Submodule (F m) (E m ⧸ scaledSubspace (F m) (a m) (K m).toSubmodule) //
          Module.finrank (F m) W = i ∧
            IsEvasive (quotientDesarguesianSpread (K m) (a m)) η W} : ℝ) /
        ((qBinom (Nat.card (F m)) (n - k) i : ℕ) : ℝ))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ⟩ := quotientDesarguesianSpread_evasive_prob_near_one hη hηk h2k hi_le hi_thr
    (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hq.eventually_ge_atTop (Q : ℝ))
  refine ⟨N, fun m hm ↦ ?_⟩
  have hqm : Q ≤ Nat.card (F m) := by exact_mod_cast hN m hm
  have hlo := hQ (K m) (a m) (ha m) (hK m) (hE m) hqm
  have hden_pos : (0 : ℝ) < ((qBinom (Nat.card (F m)) (n - k) i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos (Nat.card (F m)) hi_le)
  have hhi : (Nat.card {W : Submodule (F m) (E m ⧸ scaledSubspace (F m) (a m) (K m).toSubmodule) //
          Module.finrank (F m) W = i ∧
            IsEvasive (quotientDesarguesianSpread (K m) (a m)) η W} : ℝ) /
        ((qBinom (Nat.card (F m)) (n - k) i : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hden_pos]
    have hcard_le :
        Nat.card {W : Submodule (F m) (E m ⧸ scaledSubspace (F m) (a m) (K m).toSubmodule) //
            Module.finrank (F m) W = i ∧
              IsEvasive (quotientDesarguesianSpread (K m) (a m)) η W} ≤
          Nat.card {W : Submodule (F m) (E m ⧸ scaledSubspace (F m) (a m) (K m).toSubmodule) //
            Module.finrank (F m) W = i} := by
      have : Finite (E m ⧸ scaledSubspace (F m) (a m) (K m).toSubmodule) :=
        Module.finite_of_finite (F m)
      exact Nat.card_le_card_of_injective (fun W ↦ ⟨W.1, W.2.1⟩)
        fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    rw [Submodule.natCard_finrank_eq, finrank_quotient_scaledSubspace_toSubmodule (ha m),
      hE m, hK m] at hcard_le
    exact_mod_cast hcard_le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Sequence limit form of the asymptotic sparsity theorem ($i \ge \gamma + 2$): along any family
of finite field towers $F_m \subseteq K_m \subseteq E_m$ of fixed degrees $k, n$ with
$|F_m| \to \infty$, the fraction of $(\pi_{a_m}(\boldsymbol{\mathcal{D}}_m), \eta)$-evasive
$i$-dimensional subspaces of $E_m / a_m K_m$ converges to $0$. -/
theorem tendsto_quotientDesarguesianSpread_evasive_prob_zero {n k η i : ℕ}
    (hη : 1 ≤ η) (hηk : η < k) (h2k : 2 * k ≤ n) (hi_le : i ≤ n - k)
    (hi_thr : evasiveThreshold n k η + 2 ≤ (i : ℝ))
    (F E : ℕ → Type*) [∀ m, Field (F m)] [∀ m, Finite (F m)] [∀ m, Field (E m)]
    [∀ m, Algebra (F m) (E m)] [∀ m, FiniteDimensional (F m) (E m)]
    (K : ∀ m, IntermediateField (F m) (E m)) (a : ∀ m, E m)
    (ha : ∀ m, a m ≠ 0) (hK : ∀ m, Module.finrank (F m) (K m) = k)
    (hE : ∀ m, Module.finrank (F m) (E m) = n)
    (hq : Tendsto (fun m ↦ (Nat.card (F m) : ℝ)) atTop atTop) :
    Tendsto (fun m ↦
      (Nat.card {W : Submodule (F m) (E m ⧸ scaledSubspace (F m) (a m) (K m).toSubmodule) //
          Module.finrank (F m) W = i ∧
            IsEvasive (quotientDesarguesianSpread (K m) (a m)) η W} : ℝ) /
        ((qBinom (Nat.card (F m)) (n - k) i : ℕ) : ℝ))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ⟩ := quotientDesarguesianSpread_evasive_prob_near_zero hη hηk h2k hi_le hi_thr
    (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hq.eventually_ge_atTop (Q : ℝ))
  refine ⟨N, fun m hm ↦ ?_⟩
  have hqm : Q ≤ Nat.card (F m) := by exact_mod_cast hN m hm
  have hhi := hQ (K m) (a m) (ha m) (hK m) (hE m) hqm
  have hnn : 0 ≤
      (Nat.card {W : Submodule (F m) (E m ⧸ scaledSubspace (F m) (a m) (K m).toSubmodule) //
          Module.finrank (F m) W = i ∧
            IsEvasive (quotientDesarguesianSpread (K m) (a m)) η W} : ℝ) /
        ((qBinom (Nat.card (F m)) (n - k) i : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end AsymptoticBounds

/-! ### 3. Asymptotic unique nearest-neighbour decoding and concrete witness -/

section AsymptoticDecodingAndWitness

/-- Quantitative asymptotic unique nearest-neighbour decoding guarantee below the insertion
threshold $t \le \gamma(n, k, \eta)$ with $1 \le \eta < k - d$: for every $\varepsilon > 0$, for
all sufficiently large $|F|$, the probability that a uniformly random $t$-dimensional insertion
subspace $B$ disjoint from $a K$ yields unique nearest-neighbour recovery of $a K$ from $U \sqcup
B$ is at least $1 - \varepsilon$. -/
theorem prob_isUniqueNearestNeighbourDecoded_near_one {n k d t η : ℕ} (hη : 1 ≤ η)
    (hd : d ≤ k) (hηd : η < k - d) (h2k : 2 * k ≤ n) (ht_le : t ≤ n - k)
    (ht_thr : (t : ℝ) ≤ evasiveThreshold n k η) :
    ∀ ε > (0 : ℝ), ∃ Q : ℕ, ∀ {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
      [FiniteDimensional F E] (K : IntermediateField F E) (a : E) (U : Submodule F E),
      a ≠ 0 → Module.finrank F K = k → Module.finrank F E = n →
      U ≤ scaledSubspace F a K.toSubmodule → Module.finrank F U = k - d → Q ≤ Nat.card F →
      1 - ε ≤
        (Nat.card {B : Submodule F E // Module.finrank F B = t ∧
            Disjoint (scaledSubspace F a K.toSubmodule) B ∧
            IsUniqueNearestNeighbourDecoded K (U ⊔ B) (scaledSubspace F a K.toSubmodule)} : ℝ) /
          (Nat.card {B : Submodule F E //
            Module.finrank F B = t ∧ Disjoint (scaledSubspace F a K.toSubmodule) B} : ℝ) := by
  intro ε hε
  obtain ⟨Q, hQ⟩ := quotientDesarguesianSpread_evasive_prob_near_one hη (by omega : η < k)
    h2k ht_le ht_thr ε hε
  refine ⟨Q, fun {F E} _ _ _ _ _ K a U ha hK hE hU hdimU hqQ ↦ ?_⟩
  have h1 := hQ K a ha hK hE hqQ
  have h2 :
      (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
            Module.finrank F W = t ∧ IsEvasive (quotientDesarguesianSpread K a) η W} : ℚ) /
          ((qBinom (Nat.card F) (n - k) t : ℕ) : ℚ) =
        (Nat.card {B : Submodule F E // Module.finrank F B = t ∧
            Disjoint (scaledSubspace F a K.toSubmodule) B ∧
            IsEvasive (quotientDesarguesianSpread K a) η (B.map (quotientMap K a))} : ℚ) /
          (Nat.card {B : Submodule F E //
            Module.finrank F B = t ∧ Disjoint (scaledSubspace F a K.toSubmodule) B} : ℚ) := by
    have h := natCard_disjoint_and_map_quotientMap_div_eq (K := K) ha
      (by omega : t ≤ Module.finrank F E - Module.finrank F K)
      (P := IsEvasive (quotientDesarguesianSpread K a) η)
    rw [hE, hK] at h
    have hqcast : ((qBinom (Nat.card F) (n - k) t : ℕ) : ℚ) =
        qBinom (Nat.card F : ℚ) (n - k) t :=
      RingHom.map_qBinom (Nat.castRingHom ℚ) _ _ _
    rw [hqcast]
    exact h.symm
  have h2R :
      (Nat.card {W : Submodule F (E ⧸ scaledSubspace F a K.toSubmodule) //
            Module.finrank F W = t ∧ IsEvasive (quotientDesarguesianSpread K a) η W} : ℝ) /
          ((qBinom (Nat.card F) (n - k) t : ℕ) : ℝ) =
        (Nat.card {B : Submodule F E // Module.finrank F B = t ∧
            Disjoint (scaledSubspace F a K.toSubmodule) B ∧
            IsEvasive (quotientDesarguesianSpread K a) η (B.map (quotientMap K a))} : ℝ) /
          (Nat.card {B : Submodule F E //
            Module.finrank F B = t ∧ Disjoint (scaledSubspace F a K.toSubmodule) B} : ℝ) := by
    have hcast := congrArg ((↑) : ℚ → ℝ) h2
    simpa only [Rat.cast_div, Rat.cast_natCast] using hcast
  have h3 :
      Nat.card {B : Submodule F E // Module.finrank F B = t ∧
          Disjoint (scaledSubspace F a K.toSubmodule) B ∧
          IsEvasive (quotientDesarguesianSpread K a) η (B.map (quotientMap K a))} ≤
        Nat.card {B : Submodule F E // Module.finrank F B = t ∧
          Disjoint (scaledSubspace F a K.toSubmodule) B ∧
          IsUniqueNearestNeighbourDecoded K (U ⊔ B) (scaledSubspace F a K.toSubmodule)} := by
    have : Finite E := Module.finite_of_finite F
    refine Nat.card_le_card_of_injective
      (fun ⟨B, hdim, hdisj, hev⟩ ↦ ⟨B, hdim, hdisj,
        isUniqueNearestNeighbourDecoded_of_isEvasive_quotientDesarguesianSpread ha hU hdisj
          (hK.symm ▸ hd) (hK.symm ▸ hdimU) hdim (hK.symm ▸ hηd) hev⟩) ?_
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl
  rw [h2R] at h1
  exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast h3) (Nat.cast_nonneg _))

/-- Sequence limit form of the asymptotic unique nearest-neighbour decoding theorem below the
insertion threshold $t \le \gamma(n, k, \eta)$. -/
theorem tendsto_prob_isUniqueNearestNeighbourDecoded_one {n k d t η : ℕ} (hη : 1 ≤ η)
    (hd : d ≤ k) (hηd : η < k - d) (h2k : 2 * k ≤ n) (ht_le : t ≤ n - k)
    (ht_thr : (t : ℝ) ≤ evasiveThreshold n k η)
    (F E : ℕ → Type*) [∀ m, Field (F m)] [∀ m, Finite (F m)] [∀ m, Field (E m)]
    [∀ m, Algebra (F m) (E m)] [∀ m, FiniteDimensional (F m) (E m)]
    (K : ∀ m, IntermediateField (F m) (E m)) (a : ∀ m, E m)
    (U : ∀ m, Submodule (F m) (E m))
    (ha : ∀ m, a m ≠ 0) (hK : ∀ m, Module.finrank (F m) (K m) = k)
    (hE : ∀ m, Module.finrank (F m) (E m) = n)
    (hU : ∀ m, U m ≤ scaledSubspace (F m) (a m) (K m).toSubmodule)
    (hdimU : ∀ m, Module.finrank (F m) (U m) = k - d)
    (hq : Tendsto (fun m ↦ (Nat.card (F m) : ℝ)) atTop atTop) :
    Tendsto (fun m ↦
      (Nat.card {B : Submodule (F m) (E m) // Module.finrank (F m) B = t ∧
          Disjoint (scaledSubspace (F m) (a m) (K m).toSubmodule) B ∧
          IsUniqueNearestNeighbourDecoded (K m) (U m ⊔ B)
            (scaledSubspace (F m) (a m) (K m).toSubmodule)} : ℝ) /
        (Nat.card {B : Submodule (F m) (E m) //
          Module.finrank (F m) B = t ∧
            Disjoint (scaledSubspace (F m) (a m) (K m).toSubmodule) B} : ℝ))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ⟩ := prob_isUniqueNearestNeighbourDecoded_near_one hη hd hηd h2k ht_le ht_thr
    (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hq.eventually_ge_atTop (Q : ℝ))
  refine ⟨N, fun m hm ↦ ?_⟩
  have hqm : Q ≤ Nat.card (F m) := by exact_mod_cast hN m hm
  have hlo := hQ (K m) (a m) (U m) (ha m) (hK m) (hE m) (hU m) (hdimU m) hqm
  have hcard_le :
      Nat.card {B : Submodule (F m) (E m) // Module.finrank (F m) B = t ∧
          Disjoint (scaledSubspace (F m) (a m) (K m).toSubmodule) B ∧
          IsUniqueNearestNeighbourDecoded (K m) (U m ⊔ B)
            (scaledSubspace (F m) (a m) (K m).toSubmodule)} ≤
        Nat.card {B : Submodule (F m) (E m) //
          Module.finrank (F m) B = t ∧
            Disjoint (scaledSubspace (F m) (a m) (K m).toSubmodule) B} := by
    have : Finite (E m) := Module.finite_of_finite (F m)
    exact Nat.card_le_card_of_injective (fun B ↦ ⟨B.1, B.2.1, B.2.2.1⟩)
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  have hhi :
      (Nat.card {B : Submodule (F m) (E m) // Module.finrank (F m) B = t ∧
          Disjoint (scaledSubspace (F m) (a m) (K m).toSubmodule) B ∧
          IsUniqueNearestNeighbourDecoded (K m) (U m ⊔ B)
            (scaledSubspace (F m) (a m) (K m).toSubmodule)} : ℝ) /
        (Nat.card {B : Submodule (F m) (E m) //
          Module.finrank (F m) B = t ∧
            Disjoint (scaledSubspace (F m) (a m) (K m).toSubmodule) B} : ℝ) ≤ 1 := by
    by_cases h0 : Nat.card {B : Submodule (F m) (E m) //
        Module.finrank (F m) B = t ∧
          Disjoint (scaledSubspace (F m) (a m) (K m).toSubmodule) B} = 0
    · rw [h0]; simp
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
      exact_mod_cast hcard_le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Concrete non-vacuity witness strictly beyond half minimum distance: over
$\mathbb{F}_2 \subset K \cong \mathbb{F}_8 \subset \mathbb{F}_{512}$ ($k = 3$, $r = 3$, $n = 9$),
there exist a $2$-dimensional deletion subspace $U \le K$ ($d = 1$) and a $3$-dimensional
insertion subspace $B$ disjoint from $K$ ($t = 3$) such that the received subspace $R = U \sqcup B$
has subspace distance $d_S(K, R) = 4 > 3 = k$ (strictly beyond half the minimum distance $2 k = 6$)
yet is uniquely nearest-neighbour decoded to $K$. -/
theorem exists_galoisField_unique_nnd_beyond_half_min_dist :
    ∃ (K : IntermediateField (ZMod 2) (GaloisField 2 9))
      (U B : Submodule (ZMod 2) (GaloisField 2 9)),
      Module.finrank (ZMod 2) K = 3 ∧
      Module.finrank K (GaloisField 2 9) = 3 ∧
      U ≤ K.toSubmodule ∧
      Module.finrank (ZMod 2) U = 2 ∧
      Module.finrank (ZMod 2) B = 3 ∧
      Disjoint K.toSubmodule B ∧
      subspaceDist K.toSubmodule (U ⊔ B) = 4 ∧
      Module.finrank (ZMod 2) K < subspaceDist K.toSubmodule (U ⊔ B) ∧
      IsUniqueNearestNeighbourDecoded K (U ⊔ B) K.toSubmodule := by
  have hfin3 : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  have hfin9 : Module.finrank (ZMod 2) (GaloisField 2 9) = 9 := GaloisField.finrank 2 (by decide)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 3)
    (L := GaloisField 2 9) (by rw [hfin3, hfin9]; exact ⟨3, rfl⟩)
  let K : IntermediateField (ZMod 2) (GaloisField 2 9) := f.fieldRange
  have hK : Module.finrank (ZMod 2) K = 3 :=
    f.equivFieldRange.symm.toLinearEquiv.finrank_eq.trans hfin3
  have hKE : Module.finrank K (GaloisField 2 9) = 3 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) K (GaloisField 2 9)
    rw [hK, hfin9] at hmul; omega
  obtain ⟨U, hUK, hUdim⟩ := Submodule.exists_le_and_finrank_eq K.toSubmodule
    (show 2 ≤ Module.finrank (ZMod 2) K.toSubmodule by
      change 2 ≤ Module.finrank (ZMod 2) K; omega)
  have hlb_val : evasiveLowerBound 2 6 3 3 1 = 504 := by
    rw [evasiveLowerBound_def, deltaQ_def, Finset.sum_range_succ, Finset.sum_range_one,
      evasiveSliceCount_of_le _ _ _ _ (by decide), evasiveSliceCount_of_le _ _ _ _ (by decide)]
    decide
  have hprob := evasiveLowerBound_div_eq_prob_isEvasive_quotientDesarguesianSpread_of_le
    (K := K) (a := (1 : GaloisField 2 9)) one_ne_zero (t := 3) (η := 1)
    (by rw [hfin9, hK]; decide) (by decide)
  rw [Nat.card_zmod, hfin9, hK, hlb_val] at hprob
  have hden_pos : (0 : ℚ) < (qBinom (2 : ℚ) 6 3) := by
    have h : qBinom (2 : ℚ) 6 3 = ((qBinom 2 6 3 : ℕ) : ℚ) := by
      simpa using (RingHom.map_qBinom (Nat.castRingHom ℚ) 2 6 3).symm
    rw [h]
    exact_mod_cast Nat.qBinom_pos 2 (by decide : 3 ≤ 6)
  have hpos_rat :
      (0 : ℚ) < (Nat.card {B : Submodule (ZMod 2) (GaloisField 2 9) //
          Module.finrank (ZMod 2) B = 3 ∧
          Disjoint (scaledSubspace (ZMod 2) (1 : GaloisField 2 9) K.toSubmodule) B ∧
          IsEvasive (quotientDesarguesianSpread K 1) 1 (B.map (quotientMap K 1))} : ℚ) /
        (Nat.card {B : Submodule (ZMod 2) (GaloisField 2 9) //
          Module.finrank (ZMod 2) B = 3 ∧
          Disjoint (scaledSubspace (ZMod 2) (1 : GaloisField 2 9) K.toSubmodule) B} : ℚ) := by
    rw [← hprob]
    exact div_pos (by norm_num) hden_pos
  have hcard_pos : 0 < Nat.card {B : Submodule (ZMod 2) (GaloisField 2 9) //
      Module.finrank (ZMod 2) B = 3 ∧
      Disjoint (scaledSubspace (ZMod 2) (1 : GaloisField 2 9) K.toSubmodule) B ∧
      IsEvasive (quotientDesarguesianSpread K 1) 1 (B.map (quotientMap K 1))} := by
    by_contra h0
    have hz : Nat.card {B : Submodule (ZMod 2) (GaloisField 2 9) //
        Module.finrank (ZMod 2) B = 3 ∧
        Disjoint (scaledSubspace (ZMod 2) (1 : GaloisField 2 9) K.toSubmodule) B ∧
        IsEvasive (quotientDesarguesianSpread K 1) 1 (B.map (quotientMap K 1))} = 0 := by omega
    rw [hz] at hpos_rat; simp at hpos_rat
  obtain ⟨⟨B, hBdim, hBdisj, hBev⟩⟩ := (Nat.card_pos_iff.mp hcard_pos).1
  have hBdisj' : Disjoint K.toSubmodule B := by simpa only [scaledSubspace_one] using hBdisj
  have hdist : subspaceDist K.toSubmodule (U ⊔ B) = 4 := by
    have h := subspaceDist_sup_eq_add_of_disjoint
      (F := ZMod 2) (E := GaloisField 2 9) (C := K.toSubmodule) (U := U) (B := B)
      (k := 3) (d := 1) (t := 3) hK hUK hBdisj' (by decide) (by omega) hBdim
    simpa using h
  have hnnd : IsUniqueNearestNeighbourDecoded K (U ⊔ B) K.toSubmodule := by
    have h := isUniqueNearestNeighbourDecoded_of_isEvasive_quotientDesarguesianSpread
      (K := K) (a := (1 : GaloisField 2 9)) one_ne_zero (U := U) (B := B) (d := 1) (t := 3)
      (η := 1) (by simpa only [scaledSubspace_one] using hUK) hBdisj (by rw [hK]; decide)
      (by rw [hK]; omega) hBdim (by rw [hK]; decide) hBev
    simpa only [scaledSubspace_one] using h
  exact ⟨K, U, B, hK, hKE, hUK, hUdim, hBdim, hBdisj', hdist, by rw [hK, hdist]; decide, hnnd⟩

end AsymptoticDecodingAndWitness

end Papers.arxiv_2607_16890
