module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12369.Defs

/-!
# Deterministic Clustering-Variance Risk Identities, Monotonicity, and Subsegment Calculus

Develops the deterministic clustering-variance risk calculus for nonparametric multi-change-point
detection in Banerjee, Lei, and Mehrotra, *"Nonparametric Multi Change Point Detection for Markov
Chains via Adaptive Clustering"* (`arXiv:2607.12369v1`), under standard Lean axioms (with master
risk lower bounds, pigeonhole localization, and uniform squared-CDF jump approximation proved in
`Papers.arxiv_2607_12369.RiskMasterBounds`):

1. Exact two-segment empirical distribution and clustering-variance merge identities, symmetric
   window variance drops, and signal-minus-deviation lower bounds.
2. Multi-segment partition concavity, zero-variance equality characterization, and within-segment
   `L²` deviation upper bounds.
3. Local subsegment splicing (`extendSegmentEndpoints`, `insertSegmentPoints`), exact local risk
   difference formulas, and unordered/ordered refinement monotonicity.

## Main declarations

- `mul_segmentEmpiricalCdf_split`, `singleSegmentVar_sub_add_eq`, `singleSegmentVar_add_le`,
  `singleSegmentVar_symm_window_sub`, `singleSegmentVar_symm_window_sub_ge_signal`: two-segment
  empirical CDF splitting, exact variance merge identity, and symmetric window signal lower bound.
- `betweenClusterVar_le_singleSegmentVar`, `betweenClusterVar_eq_singleSegmentVar_iff`,
  `singleSegmentVar_sub_betweenClusterVar_le_sum_deviation`: multi-segment partition concavity,
  zero-variance equality criterion, and subsegment deviation bound.
- `extendSegmentEndpoints`, `monotone_extendSegmentEndpoints`,
  `monotone_extendEndpoints_of_monotone`, `insertSegmentPoints`,
  `clusterVarRisk_insertSegmentPoints_sub`, `unorderedClusterVarRisk_append_sub_of_mem_Icc`:
  local subsegment splicing and exact risk difference identities.
- `unorderedClusterVarRisk_comp_perm`, `unorderedClusterVarRisk_append_comm`,
  `unorderedClusterVarRisk_cons_le`, `unorderedClusterVarRisk_append_le`,
  `unorderedClusterVarRisk_append_le_clusterVarRisk`,
  `unorderedClusterVarRisk_cons_eq_of_mem_range`, `clusterVarRisk_le_of_range_subset`:
  permutation invariance and refinement monotonicity of clustering-variance risk.

## Source correspondence

- `preprint.tex` (`arXiv:2607.12369v1`):
  - Appendix A.1 (`\label{lemma:monotone3}`, `lines 875–886, 1382–1417`):
    `betweenClusterVar_le_singleSegmentVar`, `betweenClusterVar_eq_singleSegmentVar_iff`,
    `unorderedClusterVarRisk_append_le`, `unorderedClusterVarRisk_append_le_clusterVarRisk`,
    `clusterVarRisk_le_of_range_subset`, `clusterVarRisk_insertSegmentPoints_sub`,
    `unorderedClusterVarRisk_append_sub_of_mem_Icc`.
  - Appendix A.1 (`\label{lemma:monotone2}`,
    `\eqref{eq:newmonotone-eq1}`, `lines 889–897, 1246–1273`):
    `singleSegmentVar_sub_betweenClusterVar_le_sum_deviation`.
  - Appendix A.1 (`\eqref{eq:DeltaS}`, `\eqref{eq:signalequation1}`, `\eqref{eq:signalequation2}`,
    `lines 962–1002`): `singleSegmentVar_symm_window_sub`,
    `singleSegmentVar_symm_window_sub_ge_signal`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Exact Two-Segment Merge and Symmetric Window Identities -/

section TwoSegmentMerge

/-- Weighted empirical distribution functions telescope additively across adjacent half-open index
blocks `[a, b)` and `[b, c)` when `a ≤ b ≤ c`. -/
theorem mul_segmentEmpiricalCdf_split {n : ℕ} (x : Fin n → ℝ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (u : ℝ) :
    ((c - a : ℕ) : ℝ) * segmentEmpiricalCdf x a c u =
      ((b - a : ℕ) : ℝ) * segmentEmpiricalCdf x a b u +
        ((c - b : ℕ) : ℝ) * segmentEmpiricalCdf x b c u := by
  rw [mul_segmentEmpiricalCdf_eq_sum x (hab.trans hbc) u, mul_segmentEmpiricalCdf_eq_sum x hab u,
    mul_segmentEmpiricalCdf_eq_sum x hbc u]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < c) (fun i : Fin n ↦ i.1 < b)]
  congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;> ext i <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> omega

/-- On any empty or degenerate index interval (`l ≤ k`), `singleSegmentVar x k l` vanishes. -/
theorem singleSegmentVar_of_le {n : ℕ} (x : Fin n → ℝ) {k l : ℕ} (hlk : l ≤ k) :
    singleSegmentVar x k l = 0 := by
  rw [singleSegmentVar_def, Nat.sub_eq_zero_of_le hlk, Nat.cast_zero, zero_mul]

/-- Exact two-segment variance merge identity: merging `[a, b)` and `[b, c)` (`a < b < c`)
increases the clustering variance by `(b - a)(c - b) / (c - a)` times the empirical `L²` squared
difference between `segmentEmpiricalCdf x a b` and `segmentEmpiricalCdf x b c`. -/
theorem singleSegmentVar_sub_add_eq {n : ℕ} (x : Fin n → ℝ) {a b c : ℕ}
    (hab : a < b) (hbc : b < c) :
    singleSegmentVar x a c - (singleSegmentVar x a b + singleSegmentVar x b c) =
      ((b - a : ℕ) : ℝ) * ((c - b : ℕ) : ℝ) / ((c - a : ℕ) : ℝ) *
        ((n : ℝ)⁻¹ * ∑ j : Fin n,
          (segmentEmpiricalCdf x a b (x j) - segmentEmpiricalCdf x b c (x j)) ^ 2) := by
  have hac : a < c := hab.trans hbc
  have hw_nat : c - a = (b - a) + (c - b) := by omega
  have hw_add : ((c - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) := by
    exact_mod_cast hw_nat
  have hw_ne : ((c - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hac).ne'
  rw [singleSegmentVar_def, singleSegmentVar_def, singleSegmentVar_def]
  simp_rw [mul_comm _ ((n : ℝ)⁻¹ * _), mul_assoc]
  rw [← mul_add, ← mul_sub]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit := mul_segmentEmpiricalCdf_split x hab.le hbc.le (x j)
  set w₁ := ((b - a : ℕ) : ℝ)
  set w₂ := ((c - b : ℕ) : ℝ)
  set W := ((c - a : ℕ) : ℝ)
  set F := segmentEmpiricalCdf x a c (x j)
  set F₁ := segmentEmpiricalCdf x a b (x j)
  set F₂ := segmentEmpiricalCdf x b c (x j)
  apply mul_left_cancel₀ hw_ne
  have hsplit' : F * W = F₁ * w₁ + F₂ * w₂ := by linarith [hsplit]
  calc W * (F * (1 - F) * W - (F₁ * (1 - F₁) * w₁ + F₂ * (1 - F₂) * w₂))
      = W * (F * W) - (F * W) ^ 2 - W * (F₁ * (1 - F₁) * w₁ + F₂ * (1 - F₂) * w₂) := by ring
    _ = (w₁ + w₂) * (F₁ * w₁ + F₂ * w₂) - (F₁ * w₁ + F₂ * w₂) ^ 2 -
          (w₁ + w₂) * (F₁ * (1 - F₁) * w₁ + F₂ * (1 - F₂) * w₂) := by
          rw [hsplit', hw_add]
    _ = w₁ * w₂ * (F₁ - F₂) ^ 2 := by ring
    _ = W * ((F₁ - F₂) ^ 2 * (w₁ * w₂ / W)) := by
          have hdiv : W * (w₁ * w₂ / W) = w₁ * w₂ := mul_div_cancel₀ _ hw_ne
          linear_combination (F₁ - F₂) ^ 2 * hdiv.symm

/-- Subadditivity of single-segment clustering variance under binary splitting (`a ≤ b ≤ c`). -/
theorem singleSegmentVar_add_le {n : ℕ} (x : Fin n → ℝ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    singleSegmentVar x a b + singleSegmentVar x b c ≤ singleSegmentVar x a c := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp [singleSegmentVar_of_le x le_rfl]
  · rcases hbc.eq_or_lt with rfl | hbc'
    · simp [singleSegmentVar_of_le x le_rfl]
    · suffices 0 ≤ singleSegmentVar x a c - (singleSegmentVar x a b + singleSegmentVar x b c) by
        linarith
      rw [singleSegmentVar_sub_add_eq x hab' hbc']
      refine mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Exact variance drop across a symmetric window `[τr - d, τr + d)` (`1 ≤ d ≤ τr`) split at its
midpoint `τr`. -/
theorem singleSegmentVar_symm_window_sub {n : ℕ} (x : Fin n → ℝ) {τr d : ℕ}
    (hd1 : 1 ≤ d) (hd : d ≤ τr) :
    singleSegmentVar x (τr - d) (τr + d) - singleSegmentVar x (τr - d) τr -
        singleSegmentVar x τr (τr + d) =
      ((d : ℝ) / 2) *
        ((n : ℝ)⁻¹ * ∑ j : Fin n,
          (segmentEmpiricalCdf x (τr - d) τr (x j) -
            segmentEmpiricalCdf x τr (τr + d) (x j)) ^ 2) := by
  have h1 : τr - d < τr := by omega
  have h2 : τr < τr + d := by omega
  rw [sub_sub, singleSegmentVar_sub_add_eq x h1 h2]
  congr 1
  have hba : τr - (τr - d) = d := by omega
  have hcb : τr + d - τr = d := by omega
  have hca : τr + d - (τr - d) = 2 * d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [hba, hcb, hca, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- Signal-minus-deviation lower bound on the symmetric window variance drop around `τr`: for any
reference functions `F_left, F_right : ℝ → ℝ`, the variance drop across `[τr - d, τr + d)` is at
least `(d / 4)` times the empirical squared jump between `F_left` and `F_right` minus the two
half-window deviations `segmentCdfDeviation`. -/
theorem singleSegmentVar_symm_window_sub_ge_signal {n : ℕ} (x : Fin n → ℝ)
    (F_left F_right : ℝ → ℝ) {τr d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ τr) :
    ((d : ℝ) / 4) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (F_left (x j) - F_right (x j)) ^ 2) -
        segmentCdfDeviation x F_left (τr - d) τr -
        segmentCdfDeviation x F_right τr (τr + d) ≤
      singleSegmentVar x (τr - d) (τr + d) - singleSegmentVar x (τr - d) τr -
        singleSegmentVar x τr (τr + d) := by
  rw [singleSegmentVar_symm_window_sub x hd1 hd, segmentCdfDeviation_def, segmentCdfDeviation_def]
  have hba : τr - (τr - d) = d := by omega
  have hcb : τr + d - τr = d := by omega
  rw [hba, hcb]
  have hinv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hsum : ∑ j : Fin n,
      ((1 / 2 : ℝ) * (F_left (x j) - F_right (x j)) ^ 2 -
        2 * (segmentEmpiricalCdf x (τr - d) τr (x j) - F_left (x j)) ^ 2 -
        2 * (segmentEmpiricalCdf x τr (τr + d) (x j) - F_right (x j)) ^ 2) ≤
      ∑ j : Fin n,
        (segmentEmpiricalCdf x (τr - d) τr (x j) -
          segmentEmpiricalCdf x τr (τr + d) (x j)) ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set A := F_left (x j) - F_right (x j)
    set e₁ := segmentEmpiricalCdf x (τr - d) τr (x j) - F_left (x j)
    set e₂ := segmentEmpiricalCdf x τr (τr + d) (x j) - F_right (x j)
    have hdiff : segmentEmpiricalCdf x (τr - d) τr (x j) -
        segmentEmpiricalCdf x τr (τr + d) (x j) = A + (e₁ - e₂) := by ring
    rw [hdiff]
    have hsq1 : 0 ≤ (A + 2 * (e₁ - e₂)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (e₁ + e₂) ^ 2 := sq_nonneg _
    linarith
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hinv_nn)
    (div_nonneg hd_nn zero_le_two)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hmul
  linarith

end TwoSegmentMerge

/-! ### 2. Multi-Segment Concavity, Splicing, and Refinement Monotonicity -/

section MultiSegmentRefinement

private lemma sum_sub_monotone {m : ℕ} {t : Fin (m + 1) → ℕ} {a b : ℕ}
    (ht : Monotone t) (h0 : t 0 = a) (hlast : t (Fin.last m) = b) :
    (∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ)) = ((b - a : ℕ) : ℝ) := by
  induction m generalizing b with
  | zero =>
    have hab : a = b := h0.symm.trans hlast
    simp [hab]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have ht' : Monotone (fun i : Fin (m + 1) ↦ t i.castSucc) :=
      fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    have ih_eq := ih (b := t (Fin.last m).castSucc) ht' h0 rfl
    have hcs (j : Fin m) : j.castSucc.succ = j.succ.castSucc := rfl
    simp_rw [hcs]
    have hle1 : a ≤ t (Fin.last m).castSucc := h0 ▸ ht (Fin.zero_le _)
    have hle2 : t (Fin.last m).castSucc ≤ b := hlast ▸ ht (Fin.le_last _)
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    have hnat : (t (Fin.last m).castSucc - a) + (b - t (Fin.last m).castSucc) = b - a := by omega
    rw [ih_eq, hsucc, hlast]
    exact_mod_cast hnat

private lemma sum_mul_segmentEmpiricalCdf_monotone {n m : ℕ} (x : Fin n → ℝ)
    {t : Fin (m + 1) → ℕ} {a b : ℕ} (ht : Monotone t) (h0 : t 0 = a)
    (hlast : t (Fin.last m) = b) (u : ℝ) :
    (∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) *
      segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u) =
      ((b - a : ℕ) : ℝ) * segmentEmpiricalCdf x a b u := by
  induction m generalizing b with
  | zero =>
    have hab : a = b := h0.symm.trans hlast
    simp [hab]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have ht' : Monotone (fun i : Fin (m + 1) ↦ t i.castSucc) :=
      fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    have ih_eq := ih (b := t (Fin.last m).castSucc) ht' h0 rfl
    have hcs (j : Fin m) : j.castSucc.succ = j.succ.castSucc := rfl
    simp_rw [hcs]
    have hle1 : a ≤ t (Fin.last m).castSucc := h0 ▸ ht (Fin.zero_le _)
    have hle2 : t (Fin.last m).castSucc ≤ b := hlast ▸ ht (Fin.le_last _)
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    rw [ih_eq, hsucc, hlast, ← mul_segmentEmpiricalCdf_split x hle1 hle2 u]

private lemma singleSegmentVar_sub_betweenClusterVar_pointwise {n m : ℕ} (x : Fin n → ℝ)
    {t : Fin (m + 1) → ℕ} {a b : ℕ} (ht : Monotone t) (h0 : t 0 = a)
    (hlast : t (Fin.last m) = b) (u : ℝ) (c : ℝ) :
    ((b - a : ℕ) : ℝ) * (segmentEmpiricalCdf x a b u * (1 - segmentEmpiricalCdf x a b u)) -
        ∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) *
          (segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u *
            (1 - segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u)) =
      (∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) *
        (segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u - c) ^ 2) -
        ((b - a : ℕ) : ℝ) * (segmentEmpiricalCdf x a b u - c) ^ 2 := by
  have hw := sum_sub_monotone ht h0 hlast
  have hf := sum_mul_segmentEmpiricalCdf_monotone x ht h0 hlast u
  have h1 : (∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) *
      (segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u *
        (1 - segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u))) =
      (∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) *
        segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u) -
      ∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) *
        segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) *
      (segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u - c) ^ 2) =
      (∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) *
        segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u ^ 2) -
      2 * c * (∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) *
        segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u) +
      c ^ 2 * ∑ j : Fin m, ((t j.succ - t j.castSucc : ℕ) : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, hf, hw]
  ring

private lemma singleSegmentVar_sub_betweenClusterVar_eq_sum_deviation_sub {n m : ℕ}
    (x : Fin n → ℝ) (Fm : ℝ → ℝ) {t : Fin (m + 1) → ℕ} {a b : ℕ} (ht : Monotone t)
    (h0 : t 0 = a) (hlast : t (Fin.last m) = b) :
    singleSegmentVar x a b - betweenClusterVar x t =
      (∑ j : Fin m, segmentCdfDeviation x Fm (t j.castSucc) (t j.succ)) -
        segmentCdfDeviation x Fm a b := by
  have hterm_var (k l : ℕ) :
      singleSegmentVar x k l = (n : ℝ)⁻¹ * ∑ u : Fin n, ((l - k : ℕ) : ℝ) *
        (segmentEmpiricalCdf x k l (x u) * (1 - segmentEmpiricalCdf x k l (x u))) := by
    rw [singleSegmentVar_def, ← mul_assoc, mul_comm ((l - k : ℕ) : ℝ), mul_assoc, Finset.mul_sum]
  have hterm_dev (k l : ℕ) :
      segmentCdfDeviation x Fm k l = (n : ℝ)⁻¹ * ∑ u : Fin n, ((l - k : ℕ) : ℝ) *
        (segmentEmpiricalCdf x k l (x u) - Fm (x u)) ^ 2 := by
    rw [segmentCdfDeviation_def, ← mul_assoc, mul_comm ((l - k : ℕ) : ℝ), mul_assoc,
      Finset.mul_sum]
  rw [hterm_var a b, betweenClusterVar_def]
  simp_rw [hterm_var, hterm_dev, ← Finset.mul_sum, ← mul_sub]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin m))),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact singleSegmentVar_sub_betweenClusterVar_pointwise x ht h0 hlast (x u) (Fm (x u))

private lemma singleSegmentVar_sub_betweenClusterVar_eq_sum_sq {n m : ℕ} (x : Fin n → ℝ)
    {t : Fin (m + 1) → ℕ} {a b : ℕ} (ht : Monotone t) (h0 : t 0 = a)
    (hlast : t (Fin.last m) = b) :
    singleSegmentVar x a b - betweenClusterVar x t =
      (n : ℝ)⁻¹ * ∑ u : Fin n, ∑ j : Fin m,
        ((t j.succ - t j.castSucc : ℕ) : ℝ) *
          (segmentEmpiricalCdf x (t j.castSucc) (t j.succ) (x u) -
            segmentEmpiricalCdf x a b (x u)) ^ 2 := by
  have hdev := singleSegmentVar_sub_betweenClusterVar_eq_sum_deviation_sub x
    (segmentEmpiricalCdf x a b) ht h0 hlast
  have hself : segmentCdfDeviation x (segmentEmpiricalCdf x a b) a b = 0 := by
    simp [segmentCdfDeviation_def]
  rw [hdev, hself, sub_zero]
  simp_rw [segmentCdfDeviation_def, ← mul_assoc, mul_comm _ (n : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Partitioning `[a, b)` along any monotone sequence `t : Fin (m + 1) → ℕ` with `t 0 = a` and
`t (Fin.last m) = b` never increases the clustering variance:
`betweenClusterVar x t ≤ singleSegmentVar x a b`. -/
theorem betweenClusterVar_le_singleSegmentVar {n m : ℕ} (x : Fin n → ℝ)
    {t : Fin (m + 1) → ℕ} {a b : ℕ} (ht : Monotone t) (h0 : t 0 = a)
    (hlast : t (Fin.last m) = b) :
    betweenClusterVar x t ≤ singleSegmentVar x a b := by
  suffices 0 ≤ singleSegmentVar x a b - betweenClusterVar x t by linarith
  rw [singleSegmentVar_sub_betweenClusterVar_eq_sum_sq x ht h0 hlast]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- For a nonempty sample (`0 < n`) and monotone partition `t` of `[a, b)`, equality
`betweenClusterVar x t = singleSegmentVar x a b` holds if and only if every nonempty subsegment of
`t` has the exact same empirical distribution at all sample points `x u` as `[a, b)`. -/
theorem betweenClusterVar_eq_singleSegmentVar_iff {n m : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {t : Fin (m + 1) → ℕ} {a b : ℕ} (ht : Monotone t) (h0 : t 0 = a)
    (hlast : t (Fin.last m) = b) :
    betweenClusterVar x t = singleSegmentVar x a b ↔
      ∀ j : Fin m, t j.castSucc < t j.succ →
        ∀ u : Fin n, segmentEmpiricalCdf x (t j.castSucc) (t j.succ) (x u) =
          segmentEmpiricalCdf x a b (x u) := by
  rw [eq_comm, ← sub_eq_zero,
    singleSegmentVar_sub_betweenClusterVar_eq_sum_sq x ht h0 hlast,
    mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero, or_iff_right hn.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
  simp_rw [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
    Finset.mem_univ, forall_true_left, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h j hj u
    have hpos : ((t j.succ - t j.castSucc : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt hj).ne'
    exact (h u j).resolve_left hpos
  · intro h u j
    rcases (ht j.castSucc_le_succ).eq_or_lt with heq | hlt
    · left
      simp [heq]
    · exact Or.inr (h j hlt u)

/-- For any monotone partition `t` of `[a, b)` and any reference function `Fm : ℝ → ℝ`, the
variance reduction `singleSegmentVar x a b - betweenClusterVar x t` is bounded above by the sum of
within-subsegment `L²` deviations `segmentCdfDeviation x Fm (t j.castSucc) (t j.succ)`. -/
theorem singleSegmentVar_sub_betweenClusterVar_le_sum_deviation {n m : ℕ} (x : Fin n → ℝ)
    (Fm : ℝ → ℝ) {t : Fin (m + 1) → ℕ} {a b : ℕ} (ht : Monotone t) (h0 : t 0 = a)
    (hlast : t (Fin.last m) = b) :
    singleSegmentVar x a b - betweenClusterVar x t ≤
      ∑ j : Fin m, segmentCdfDeviation x Fm (t j.castSucc) (t j.succ) := by
  rw [singleSegmentVar_sub_betweenClusterVar_eq_sum_deviation_sub x Fm ht h0 hlast]
  linarith [segmentCdfDeviation_nonneg x Fm a b]

/-- Extension of an interior subsegment tuple `τ' : Fin L → ℕ` by endpoints `a` and `b`, yielding
`(a, τ'_0, ..., τ'_{L-1}, b) : Fin (L + 2) → ℕ`. -/
def extendSegmentEndpoints (a b : ℕ) {L : ℕ} (τ' : Fin L → ℕ) (i : Fin (L + 2)) : ℕ :=
  Fin.cases a (fun j ↦ Fin.lastCases b τ' j) i

lemma extendSegmentEndpoints_def (a b : ℕ) {L : ℕ} (τ' : Fin L → ℕ) (i : Fin (L + 2)) :
    extendSegmentEndpoints a b τ' i = Fin.cases a (fun j ↦ Fin.lastCases b τ' j) i :=
  rfl

@[simp, grind =]
theorem extendSegmentEndpoints_zero (a b : ℕ) {L : ℕ} (τ' : Fin L → ℕ) :
    extendSegmentEndpoints a b τ' 0 = a :=
  rfl

@[simp, grind =]
theorem extendSegmentEndpoints_last (a b : ℕ) {L : ℕ} (τ' : Fin L → ℕ) :
    extendSegmentEndpoints a b τ' (Fin.last (L + 1)) = b := by
  have hlast : (Fin.last (L + 1) : Fin (L + 2)) = (Fin.last L).succ := by ext; simp
  rw [hlast, extendSegmentEndpoints_def, Fin.cases_succ, Fin.lastCases_last]

@[simp, grind =]
theorem extendSegmentEndpoints_castSucc_succ (a b : ℕ) {L : ℕ} (τ' : Fin L → ℕ) (j : Fin L) :
    extendSegmentEndpoints a b τ' j.castSucc.succ = τ' j := by
  simp [extendSegmentEndpoints]

/-- Extending a monotone tuple `τ' : Fin L → ℕ` taking values in `[a, b]` (`a ≤ b`) by endpoints
`a` and `b` preserves monotonicity. -/
theorem monotone_extendSegmentEndpoints {a b L : ℕ} {τ' : Fin L → ℕ}
    (hab : a ≤ b) (hmono : Monotone τ') (hmem : ∀ j, a ≤ τ' j ∧ τ' j ≤ b) :
    Monotone (extendSegmentEndpoints a b τ') := by
  refine Fin.monotone_iff_le_succ.mpr fun m ↦ ?_
  refine Fin.cases ?_ (fun r ↦ ?_) m
  · change a ≤ extendSegmentEndpoints a b τ' (0 : Fin (L + 1)).succ
    by_cases hL : 0 < L
    · let q : Fin L := ⟨0, hL⟩
      have h0 : (0 : Fin (L + 1)).succ = q.castSucc.succ := Fin.ext rfl
      rw [h0, extendSegmentEndpoints_castSucc_succ]
      exact (hmem q).1
    · have h0 : (0 : Fin (L + 1)).succ = Fin.last (L + 1) := by
        ext
        simp
        omega
      rw [h0, extendSegmentEndpoints_last]
      exact hab
  · have hcs : r.succ.castSucc = r.castSucc.succ := rfl
    rw [hcs, extendSegmentEndpoints_castSucc_succ]
    by_cases hlt : r.1 + 1 < L
    · let q : Fin L := ⟨r.1 + 1, hlt⟩
      have hrq : r.succ = q.castSucc := Fin.ext rfl
      rw [hrq, extendSegmentEndpoints_castSucc_succ]
      exact hmono (Fin.le_def.mpr (Nat.le_succ r.1))
    · have hlast : r.succ.succ = Fin.last (L + 1) := by
        ext
        simp
        omega
      rw [hlast, extendSegmentEndpoints_last]
      exact (hmem r).2

/-- Extending a monotone tuple `τ : Fin s → ℕ` bounded above by `n` via `extendEndpoints n τ`
yields a monotone sequence on `Fin (s + 2)`. -/
theorem monotone_extendEndpoints_of_monotone {n s : ℕ} {τ : Fin s → ℕ}
    (hmono : Monotone τ) (hbnd : ∀ i, τ i ≤ n) :
    Monotone (extendEndpoints n τ) :=
  monotone_extendSegmentEndpoints (Nat.zero_le n) hmono (fun i ↦ ⟨Nat.zero_le _, hbnd i⟩)

/-- Splicing `L` candidate points `τ' : Fin L → ℕ` into `τ_base : Fin K → ℕ` at segment index
`m : Fin (K + 1)`. -/
def insertSegmentPoints {K L : ℕ} (τ_base : Fin K → ℕ) (m : Fin (K + 1))
    (τ' : Fin L → ℕ) (i : Fin (K + L)) : ℕ :=
  if hi : i.1 < m.1 then τ_base ⟨i.1, by omega⟩
  else if hi' : i.1 < m.1 + L then τ' ⟨i.1 - m.1, by omega⟩
  else τ_base ⟨i.1 - L, by omega⟩

lemma insertSegmentPoints_def {K L : ℕ} (τ_base : Fin K → ℕ) (m : Fin (K + 1))
    (τ' : Fin L → ℕ) (i : Fin (K + L)) :
    insertSegmentPoints τ_base m τ' i =
      if hi : i.1 < m.1 then τ_base ⟨i.1, by omega⟩
      else if hi' : i.1 < m.1 + L then τ' ⟨i.1 - m.1, by omega⟩
      else τ_base ⟨i.1 - L, by omega⟩ :=
  rfl

private lemma extendEndpoints_insertSegmentPoints_of_le {n K L : ℕ} (τ_base : Fin K → ℕ)
    (m : Fin (K + 1)) (τ' : Fin L → ℕ) {k : ℕ} (hk : k < K + L + 2) (hr : k ≤ m.1) :
    extendEndpoints n (insertSegmentPoints τ_base m τ') ⟨k, hk⟩ =
      extendEndpoints n τ_base ⟨k, by omega⟩ := by
  cases k with
  | zero => rfl
  | succ j =>
    have hj : j < m.1 := by omega
    let p : Fin (K + L) := ⟨j, by omega⟩
    let p' : Fin K := ⟨j, by omega⟩
    have hp : (⟨j + 1, hk⟩ : Fin (K + L + 2)) = p.castSucc.succ := Fin.ext rfl
    have hp' : (⟨j + 1, by omega⟩ : Fin (K + 2)) = p'.castSucc.succ := Fin.ext rfl
    rw [hp, hp', extendEndpoints_castSucc_succ, extendEndpoints_castSucc_succ,
      insertSegmentPoints_def, dite_eq_left hj]

private lemma extendEndpoints_insertSegmentPoints_of_ge {n K L : ℕ} (τ_base : Fin K → ℕ)
    (m : Fin (K + 1)) (τ' : Fin L → ℕ) {k : ℕ} (hk : k < K + L + 2) (hr : m.1 + L + 1 ≤ k) :
    extendEndpoints n (insertSegmentPoints τ_base m τ') ⟨k, hk⟩ =
      extendEndpoints n τ_base ⟨k - L, by omega⟩ := by
  by_cases hlast : k = K + L + 1
  · have hr_eq : (⟨k, hk⟩ : Fin (K + L + 2)) = Fin.last (K + L + 1) := Fin.ext hlast
    have hr'_eq : (⟨k - L, by omega⟩ : Fin (K + 2)) = Fin.last (K + 1) :=
      Fin.ext (by dsimp; omega)
    rw [hr_eq, hr'_eq, extendEndpoints_last, extendEndpoints_last]
  · let p : Fin (K + L) := ⟨k - 1, by omega⟩
    let p' : Fin K := ⟨k - L - 1, by omega⟩
    have hp : (⟨k, hk⟩ : Fin (K + L + 2)) = p.castSucc.succ := Fin.ext (by dsimp [p]; omega)
    have hp' : (⟨k - L, by omega⟩ : Fin (K + 2)) = p'.castSucc.succ :=
      Fin.ext (by dsimp [p']; omega)
    have hn1 : ¬ p.1 < m.1 := by dsimp [p]; omega
    have hn2 : ¬ p.1 < m.1 + L := by dsimp [p]; omega
    rw [hp, hp', extendEndpoints_castSucc_succ, extendEndpoints_castSucc_succ,
      insertSegmentPoints_def, dite_eq_right hn1, dite_eq_right hn2]
    exact congrArg τ_base (Fin.ext (by dsimp [p, p']; omega))

private lemma extendEndpoints_insertSegmentPoints_mid {n K L : ℕ} (τ_base : Fin K → ℕ)
    (m : Fin (K + 1)) (τ' : Fin L → ℕ) {k : ℕ} (hk : k < K + L + 2)
    (hr1 : m.1 ≤ k) (hr2 : k ≤ m.1 + L + 1) :
    extendEndpoints n (insertSegmentPoints τ_base m τ') ⟨k, hk⟩ =
      extendSegmentEndpoints (extendEndpoints n τ_base m.castSucc)
        (extendEndpoints n τ_base m.succ) τ' ⟨k - m.1, by omega⟩ := by
  rcases hr1.eq_or_lt with heq1 | hlt1
  · rw [extendEndpoints_insertSegmentPoints_of_le τ_base m τ' hk heq1.symm.le]
    have h0 : (⟨k - m.1, by omega⟩ : Fin (L + 2)) = 0 := Fin.ext (by dsimp; omega)
    have hm : (⟨k, by omega⟩ : Fin (K + 2)) = m.castSucc := Fin.ext heq1.symm
    rw [h0, hm, extendSegmentEndpoints_zero]
  · rcases hr2.eq_or_lt with heq2 | hlt2
    · rw [extendEndpoints_insertSegmentPoints_of_ge τ_base m τ' hk heq2.symm.le]
      have hlast : (⟨k - m.1, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) :=
        Fin.ext (by dsimp; omega)
      have hm : (⟨k - L, by omega⟩ : Fin (K + 2)) = m.succ := Fin.ext (by dsimp; omega)
      rw [hlast, hm, extendSegmentEndpoints_last]
    · let p : Fin (K + L) := ⟨k - 1, by omega⟩
      let q : Fin L := ⟨k - m.1 - 1, by omega⟩
      have hp : (⟨k, hk⟩ : Fin (K + L + 2)) = p.castSucc.succ := Fin.ext (by dsimp [p]; omega)
      have hq : (⟨k - m.1, by omega⟩ : Fin (L + 2)) = q.castSucc.succ :=
        Fin.ext (by dsimp [q]; omega)
      have hn1 : ¬ p.1 < m.1 := by dsimp [p]; omega
      have hy2 : p.1 < m.1 + L := by dsimp [p]; omega
      rw [hp, hq, extendEndpoints_castSucc_succ, extendSegmentEndpoints_castSucc_succ,
        insertSegmentPoints_def, dite_eq_right hn1, dite_eq_left hy2]
      exact congrArg τ' (Fin.ext (by dsimp [p, q]; omega))

/-- Splicing `τ' : Fin L → ℕ` into segment `m` of `τ_base : Fin K → ℕ` changes `clusterVarRisk x`
by `betweenClusterVar x (extendSegmentEndpoints a b τ') - singleSegmentVar x a b`, where
`a = extendEndpoints n τ_base m.castSucc` and `b = extendEndpoints n τ_base m.succ`. -/
theorem clusterVarRisk_insertSegmentPoints_sub {n K L : ℕ} (x : Fin n → ℝ)
    (τ_base : Fin K → ℕ) (m : Fin (K + 1)) (τ' : Fin L → ℕ) :
    clusterVarRisk x (insertSegmentPoints τ_base m τ') - clusterVarRisk x τ_base =
      betweenClusterVar x
        (extendSegmentEndpoints (extendEndpoints n τ_base m.castSucc)
          (extendEndpoints n τ_base m.succ) τ') -
        singleSegmentVar x (extendEndpoints n τ_base m.castSucc)
          (extendEndpoints n τ_base m.succ) := by
  let m₀ : ℕ := m.1
  have hm₀ : m₀ < K + 1 := m.2
  let E_ins := extendEndpoints n (insertSegmentPoints τ_base m τ')
  let E_base := extendEndpoints n τ_base
  let E_seg := extendSegmentEndpoints (E_base m.castSucc) (E_base m.succ) τ'
  let f_ins : ℕ → ℝ := fun k ↦
    if hk : k < K + L + 1 then
      singleSegmentVar x (E_ins ⟨k, by omega⟩) (E_ins ⟨k + 1, by omega⟩)
    else 0
  let f_base : ℕ → ℝ := fun k ↦
    if hk : k < K + 1 then
      singleSegmentVar x (E_base ⟨k, by omega⟩) (E_base ⟨k + 1, by omega⟩)
    else 0
  let f_seg : ℕ → ℝ := fun k ↦
    if hk : k < L + 1 then
      singleSegmentVar x (E_seg ⟨k, by omega⟩) (E_seg ⟨k + 1, by omega⟩)
    else 0
  have hsum_ins : clusterVarRisk x (insertSegmentPoints τ_base m τ') =
      (∑ k ∈ Finset.range m₀, f_ins k) + (∑ q ∈ Finset.range (L + 1), f_ins (m₀ + q)) +
        ∑ r ∈ Finset.range (K - m₀), f_ins (m₀ + (L + 1) + r) := by
    have h1 : clusterVarRisk x (insertSegmentPoints τ_base m τ') =
        ∑ k ∈ Finset.range (K + L + 1), f_ins k := by
      rw [clusterVarRisk_def, betweenClusterVar_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f_ins]
      rw [dite_eq_left j.2]
      rfl
    have hlen : K + L + 1 = m₀ + (L + 1) + (K - m₀) := by omega
    rw [h1, hlen, Finset.sum_range_add, Finset.sum_range_add]
  have hsum_base : clusterVarRisk x τ_base =
      (∑ k ∈ Finset.range m₀, f_base k) + f_base (m₀ + 0) +
        ∑ r ∈ Finset.range (K - m₀), f_base (m₀ + 1 + r) := by
    have h1 : clusterVarRisk x τ_base = ∑ k ∈ Finset.range (K + 1), f_base k := by
      rw [clusterVarRisk_def, betweenClusterVar_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f_base]
      rw [dite_eq_left j.2]
      rfl
    have hlen : K + 1 = m₀ + 1 + (K - m₀) := by omega
    rw [h1, hlen, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  have hsum_seg : betweenClusterVar x E_seg = ∑ k ∈ Finset.range (L + 1), f_seg k := by
    rw [betweenClusterVar_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f_seg]
    rw [dite_eq_left j.2]
    rfl
  rw [hsum_ins, hsum_base, hsum_seg]
  have hleft : ∑ k ∈ Finset.range m₀, f_ins k = ∑ k ∈ Finset.range m₀, f_base k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    dsimp [f_ins, f_base, E_ins, E_base]
    rw [dite_eq_left (by omega), dite_eq_left (by omega),
      extendEndpoints_insertSegmentPoints_of_le τ_base m τ' (by omega) (by omega),
      extendEndpoints_insertSegmentPoints_of_le τ_base m τ' (by omega) (by omega)]
  have hmid : ∑ q ∈ Finset.range (L + 1), f_ins (m₀ + q) =
      ∑ q ∈ Finset.range (L + 1), f_seg q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    dsimp [f_ins, f_seg, E_ins, E_seg, E_base]
    rw [dite_eq_left (by omega), dite_eq_left hq,
      extendEndpoints_insertSegmentPoints_mid τ_base m τ' (by omega) (by omega) (by omega),
      extendEndpoints_insertSegmentPoints_mid τ_base m τ' (by omega) (by omega) (by omega)]
    exact congrArg₂ (singleSegmentVar x)
      (congrArg E_seg (Fin.ext (by dsimp [m₀]; omega)))
      (congrArg E_seg (Fin.ext (by dsimp [m₀]; omega)))
  have hright : ∑ r ∈ Finset.range (K - m₀), f_ins (m₀ + (L + 1) + r) =
      ∑ r ∈ Finset.range (K - m₀), f_base (m₀ + 1 + r) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    dsimp [f_ins, f_base, E_ins, E_base]
    rw [dite_eq_left (by omega), dite_eq_left (by omega),
      extendEndpoints_insertSegmentPoints_of_ge τ_base m τ' (by omega) (by omega),
      extendEndpoints_insertSegmentPoints_of_ge τ_base m τ' (by omega) (by omega)]
    exact congrArg₂ (singleSegmentVar x)
      (congrArg E_base (Fin.ext (by dsimp [m₀]; omega)))
      (congrArg E_base (Fin.ext (by dsimp [m₀]; omega)))
  have hm_eq : f_base (m₀ + 0) = singleSegmentVar x (E_base m.castSucc) (E_base m.succ) := by
    dsimp [f_base]
    rw [dite_eq_left hm₀]
    rfl
  rw [hleft, hmid, hright, hm_eq]
  ring

/-- Reindexing any candidate tuple `τ : Fin L → ℕ` by a permutation `σ : Equiv.Perm (Fin L)` leaves
`unorderedClusterVarRisk` unchanged. -/
theorem unorderedClusterVarRisk_comp_perm {n L : ℕ} (x : Fin n → ℝ) (τ : Fin L → ℕ)
    (σ : Equiv.Perm (Fin L)) :
    unorderedClusterVarRisk x (τ ∘ σ) = unorderedClusterVarRisk x τ := by
  simp_rw [unorderedClusterVarRisk_def, orderStatistic_comp_perm]

/-- Reindexing any candidate tuple `τ : Fin L₂ → ℕ` along an equivalence `e : Fin L₁ ≃ Fin L₂`
leaves `unorderedClusterVarRisk` unchanged. -/
theorem unorderedClusterVarRisk_comp_equiv {n L₁ L₂ : ℕ} (x : Fin n → ℝ) (τ : Fin L₂ → ℕ)
    (e : Fin L₁ ≃ Fin L₂) :
    unorderedClusterVarRisk x (τ ∘ e) = unorderedClusterVarRisk x τ := by
  have hL : L₁ = L₂ := by simpa using Fintype.card_congr e
  subst hL
  exact unorderedClusterVarRisk_comp_perm x τ e

/-- Commutativity of `unorderedClusterVarRisk` with respect to tuple concatenation `Fin.append`. -/
theorem unorderedClusterVarRisk_append_comm {n L₁ L₂ : ℕ} (x : Fin n → ℝ)
    (τ₁ : Fin L₁ → ℕ) (τ₂ : Fin L₂ → ℕ) :
    unorderedClusterVarRisk x (Fin.append τ₁ τ₂) =
      unorderedClusterVarRisk x (Fin.append τ₂ τ₁) := by
  let e : Fin (L₂ + L₁) ≃ Fin (L₁ + L₂) := finAddFlip
  have hcomp : (Fin.append τ₁ τ₂) ∘ e = Fin.append τ₂ τ₁ := by
    ext i
    refine Fin.addCases (fun i₂ ↦ ?_) (fun i₁ ↦ ?_) i
    · change Fin.append τ₁ τ₂ (finAddFlip (Fin.castAdd L₁ i₂)) = _
      simp [finAddFlip]
    · change Fin.append τ₁ τ₂ (finAddFlip (Fin.natAdd L₂ i₁)) = _
      simp [finAddFlip]
  rw [← unorderedClusterVarRisk_comp_equiv x (Fin.append τ₁ τ₂) e, hcomp]

private def insertSegmentPerm (K L : ℕ) (m : Fin (K + 1)) : Equiv.Perm (Fin (K + L)) where
  toFun i :=
    if hi : i.1 < m.1 then ⟨i.1, by omega⟩
    else if hi' : i.1 < m.1 + L then ⟨K + (i.1 - m.1), by omega⟩
    else ⟨i.1 - L, by omega⟩
  invFun j :=
    if hj : j.1 < m.1 then ⟨j.1, by omega⟩
    else if hj' : j.1 < K then ⟨j.1 + L, by omega⟩
    else ⟨m.1 + (j.1 - K), by omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h1 : i.1 < m.1
    · simp only [dite_eq_left h1]
    · by_cases h2 : i.1 < m.1 + L
      · simp only [dite_eq_right h1, dite_eq_left h2]
        have hn1 : ¬ (K + (i.1 - m.1) < m.1) := by omega
        have hn2 : ¬ (K + (i.1 - m.1) < K) := by omega
        simp only [dite_eq_right hn1, dite_eq_right hn2]
        omega
      · simp only [dite_eq_right h1, dite_eq_right h2]
        have hn1 : ¬ (i.1 - L < m.1) := by omega
        have hy2 : i.1 - L < K := by omega
        simp only [dite_eq_right hn1, dite_eq_left hy2]
        omega
  right_inv j := by
    ext
    dsimp only
    by_cases h1 : j.1 < m.1
    · simp only [dite_eq_left h1]
    · by_cases h2 : j.1 < K
      · simp only [dite_eq_right h1, dite_eq_left h2]
        have hn1 : ¬ (j.1 + L < m.1) := by omega
        have hn2 : ¬ (j.1 + L < m.1 + L) := by omega
        simp only [dite_eq_right hn1, dite_eq_right hn2]
        omega
      · simp only [dite_eq_right h1, dite_eq_right h2]
        have hn1 : ¬ (m.1 + (j.1 - K) < m.1) := by omega
        have hy2 : m.1 + (j.1 - K) < m.1 + L := by omega
        simp only [dite_eq_right hn1, dite_eq_left hy2]
        omega

private lemma append_comp_insertSegmentPerm {K L : ℕ} (τ_base : Fin K → ℕ) (m : Fin (K + 1))
    (τ' : Fin L → ℕ) :
    (Fin.append τ_base τ') ∘ insertSegmentPerm K L m = insertSegmentPoints τ_base m τ' := by
  ext i
  simp only [Function.comp_apply, insertSegmentPoints_def]
  by_cases h1 : i.1 < m.1
  · have hp : insertSegmentPerm K L m i = Fin.castAdd L ⟨i.1, by omega⟩ := by
      ext
      dsimp [insertSegmentPerm]
      rw [dite_eq_left h1]
    rw [hp, Fin.append_left, dite_eq_left h1]
  · by_cases h2 : i.1 < m.1 + L
    · have hp : insertSegmentPerm K L m i = Fin.natAdd K ⟨i.1 - m.1, by omega⟩ := by
        ext
        dsimp [insertSegmentPerm]
        rw [dite_eq_right h1, dite_eq_left h2]
      rw [hp, Fin.append_right, dite_eq_right h1, dite_eq_left h2]
    · have hp : insertSegmentPerm K L m i = Fin.castAdd L ⟨i.1 - L, by omega⟩ := by
        ext
        dsimp [insertSegmentPerm]
        rw [dite_eq_right h1, dite_eq_right h2]
      rw [hp, Fin.append_left, dite_eq_right h1, dite_eq_right h2]

private lemma monotone_insertSegmentPoints {n K L : ℕ} {τ_base : Fin K → ℕ}
    (hbase : Monotone τ_base) (hbnd : ∀ i, τ_base i ≤ n) (m : Fin (K + 1))
    {τ' : Fin L → ℕ} (hmono' : Monotone τ')
    (hmem : ∀ j, extendEndpoints n τ_base m.castSucc ≤ τ' j ∧
      τ' j ≤ extendEndpoints n τ_base m.succ) :
    Monotone (insertSegmentPoints τ_base m τ') := by
  have hext := monotone_extendEndpoints_of_monotone hbase hbnd
  have hleft_le (i : Fin K) (hi : i.1 < m.1) :
      τ_base i ≤ extendEndpoints n τ_base m.castSucc := by
    have hle : i.castSucc.succ ≤ m.castSucc := Fin.le_def.mpr (by dsimp; omega)
    simpa [extendEndpoints_castSucc_succ] using hext hle
  have hright_ge (i : Fin K) (hi : m.1 ≤ i.1) :
      extendEndpoints n τ_base m.succ ≤ τ_base i := by
    have hle : m.succ ≤ i.castSucc.succ := Fin.le_def.mpr (by dsimp; omega)
    simpa [extendEndpoints_castSucc_succ] using hext hle
  intro a b hab
  have hab_val : a.1 ≤ b.1 := Fin.le_def.mp hab
  simp only [insertSegmentPoints_def]
  split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' hb1'' hb2''
  · exact hbase (Fin.le_def.mpr hab_val)
  · exact (hleft_le ⟨a.1, by omega⟩ ha1).trans (hmem ⟨b.1 - m.1, by omega⟩).1
  · exact hbase (Fin.le_def.mpr (by dsimp; omega))
  · omega
  · exact hmono' (Fin.le_def.mpr (by dsimp; omega))
  · exact (hmem ⟨a.1 - m.1, by omega⟩).2.trans (hright_ge ⟨b.1 - L, by omega⟩ (by dsimp; omega))
  · omega
  · omega
  · exact hbase (Fin.le_def.mpr (by dsimp; omega))

/-- When `τ_base` is monotone in `[0, n]` and `τ'` is monotone inside
`[extendEndpoints n τ_base m.castSucc, extendEndpoints n τ_base m.succ]`, appending `τ'` to
`τ_base` changes `unorderedClusterVarRisk` by the local between-cluster variance difference on
segment `m`. -/
theorem unorderedClusterVarRisk_append_sub_of_mem_Icc {n K L : ℕ} (x : Fin n → ℝ)
    {τ_base : Fin K → ℕ} (hbase : Monotone τ_base) (hbnd : ∀ i, τ_base i ≤ n)
    (m : Fin (K + 1)) {τ' : Fin L → ℕ} (hmono' : Monotone τ')
    (hmem : ∀ j, extendEndpoints n τ_base m.castSucc ≤ τ' j ∧
      τ' j ≤ extendEndpoints n τ_base m.succ) :
    unorderedClusterVarRisk x (Fin.append τ_base τ') - clusterVarRisk x τ_base =
      betweenClusterVar x
        (extendSegmentEndpoints (extendEndpoints n τ_base m.castSucc)
          (extendEndpoints n τ_base m.succ) τ') -
        singleSegmentVar x (extendEndpoints n τ_base m.castSucc)
          (extendEndpoints n τ_base m.succ) := by
  rw [← unorderedClusterVarRisk_comp_perm x (Fin.append τ_base τ') (insertSegmentPerm K L m),
    append_comp_insertSegmentPerm,
    unorderedClusterVarRisk_of_monotone x (monotone_insertSegmentPoints hbase hbnd m hmono' hmem),
    clusterVarRisk_insertSegmentPoints_sub]

private def liftPermSucc {s : ℕ} (σ : Equiv.Perm (Fin s)) : Equiv.Perm (Fin (s + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv i := Fin.cases rfl (fun j ↦ by simp) i
  right_inv i := Fin.cases rfl (fun j ↦ by simp) i

private def consToAppendPerm (s : ℕ) : Equiv.Perm (Fin (s + 1)) where
  toFun := Fin.cases (Fin.last s) (fun j ↦ j.castSucc)
  invFun := Fin.lastCases 0 (fun j ↦ j.succ)
  left_inv i := Fin.cases (by simp) (fun j ↦ by simp) i
  right_inv i := Fin.lastCases (by simp) (fun j ↦ by simp) i

private lemma unorderedClusterVarRisk_cons_eq_append_singleton {n s : ℕ} (x : Fin n → ℝ)
    (c : ℕ) (τ : Fin s → ℕ) :
    unorderedClusterVarRisk x (Fin.cons c τ) =
      unorderedClusterVarRisk x (Fin.append τ (fun _ : Fin 1 ↦ c)) := by
  have hcomp : (Fin.append τ (fun _ : Fin 1 ↦ c)) ∘ consToAppendPerm s = Fin.cons c τ := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h0 : consToAppendPerm s 0 = Fin.natAdd s (0 : Fin 1) :=
        Fin.ext (by simp [consToAppendPerm])
      change Fin.append τ (fun _ : Fin 1 ↦ c) (consToAppendPerm s 0) = c
      rw [h0, Fin.append_right]
    · have hj : consToAppendPerm s j.succ = Fin.castAdd 1 j := Fin.ext rfl
      change Fin.append τ (fun _ : Fin 1 ↦ c) (consToAppendPerm s j.succ) = τ j
      rw [hj, Fin.append_left]
  rw [← unorderedClusterVarRisk_comp_perm x (Fin.append τ (fun _ : Fin 1 ↦ c)) (consToAppendPerm s),
    hcomp]

private lemma exists_mem_segment_of_le {M : ℕ} (E : Fin (M + 2) → ℕ) {c : ℕ}
    (h0 : E 0 ≤ c) (hlast : c ≤ E (Fin.last (M + 1))) :
    ∃ m : Fin (M + 1), E m.castSucc ≤ c ∧ c ≤ E m.succ := by
  induction M with
  | zero =>
    refine ⟨0, h0, ?_⟩
    have hl : (0 : Fin 1).succ = Fin.last 1 := rfl
    rwa [hl]
  | succ M ih =>
    rcases le_total c (E 1) with hc1 | h1c
    · exact ⟨0, h0, hc1⟩
    · have hlast' : c ≤ (fun i : Fin (M + 2) ↦ E i.succ) (Fin.last (M + 1)) := by
        have hl : (Fin.last (M + 1)).succ = Fin.last (M + 2) := Fin.ext (by simp)
        simpa [hl] using hlast
      obtain ⟨m', hm1, hm2⟩ := ih (fun i ↦ E i.succ) h1c hlast'
      exact ⟨m'.succ, hm1, hm2⟩

private lemma betweenClusterVar_extendSegmentEndpoints_singleton {n : ℕ} (x : Fin n → ℝ)
    (a b c : ℕ) :
    betweenClusterVar x (extendSegmentEndpoints a b (fun _ : Fin 1 ↦ c)) =
      singleSegmentVar x a c + singleSegmentVar x c b := by
  rw [betweenClusterVar_def, Fin.sum_univ_two]
  have h00 : (0 : Fin 2).castSucc = 0 := rfl
  have h01 : (0 : Fin 2).succ = (0 : Fin 1).castSucc.succ := rfl
  have h10 : (1 : Fin 2).castSucc = (0 : Fin 1).castSucc.succ := rfl
  have h11 : (1 : Fin 2).succ = Fin.last 2 := rfl
  rw [h00, h01, h10, h11, extendSegmentEndpoints_zero, extendSegmentEndpoints_castSucc_succ,
    extendSegmentEndpoints_last]

/-- Inserting a single candidate point `c ≤ n` into any tuple `τ : Fin s → ℕ` bounded by `n`
never increases `unorderedClusterVarRisk`. -/
theorem unorderedClusterVarRisk_cons_le {n s : ℕ} (x : Fin n → ℝ) {c : ℕ} (hc : c ≤ n)
    {τ : Fin s → ℕ} (hτ : ∀ i, τ i ≤ n) :
    unorderedClusterVarRisk x (Fin.cons c τ) ≤ unorderedClusterVarRisk x τ := by
  let τs : Fin s → ℕ := fun j ↦ orderStatistic j τ
  have hτs_eq : τs = τ ∘ Tuple.sort τ := by ext j; exact orderStatistic_def j τ
  have hτs_mono : Monotone τs := by
    rw [hτs_eq]
    exact Tuple.monotone_sort τ
  have hτs_bnd : ∀ j, τs j ≤ n := fun j ↦ by
    rw [hτs_eq]
    exact hτ _
  have hcons_perm : unorderedClusterVarRisk x (Fin.cons c τ) =
      unorderedClusterVarRisk x (Fin.cons c τs) := by
    have hcomp : Fin.cons c τs = (Fin.cons c τ) ∘ liftPermSucc (Tuple.sort τ) := by
      ext i
      refine Fin.cases (by simp [liftPermSucc]) (fun j ↦ by simp [liftPermSucc, hτs_eq]) i
    rw [hcomp, unorderedClusterVarRisk_comp_perm]
  rw [hcons_perm, unorderedClusterVarRisk_def (τ := τ),
    unorderedClusterVarRisk_cons_eq_append_singleton]
  obtain ⟨m, hm1, hm2⟩ := exists_mem_segment_of_le (extendEndpoints n τs)
    (by simp) (by simpa using hc)
  have hsub := unorderedClusterVarRisk_append_sub_of_mem_Icc x hτs_mono hτs_bnd m monotone_const
    (fun _ : Fin 1 ↦ ⟨hm1, hm2⟩)
  rw [betweenClusterVar_extendSegmentEndpoints_singleton] at hsub
  linarith [singleSegmentVar_add_le x hm1 hm2]

private def appendSuccPerm (s p : ℕ) : Fin (s + p + 1) ≃ Fin (s + (p + 1)) where
  toFun := Fin.cases (Fin.last (s + p)) (fun j ↦ j.castSucc)
  invFun := Fin.lastCases 0 (fun j ↦ j.succ)
  left_inv i := Fin.cases (by simp) (fun j ↦ by simp) i
  right_inv i := Fin.lastCases (by simp) (fun j ↦ by simp) i

private lemma unorderedClusterVarRisk_append_zero {n s : ℕ} (x : Fin n → ℝ)
    (τ_coarse : Fin s → ℕ) (τ_extra : Fin 0 → ℕ) :
    unorderedClusterVarRisk x (Fin.append τ_coarse τ_extra) =
      unorderedClusterVarRisk x τ_coarse := by
  let e : Fin s ≃ Fin (s + 0) := finCongr rfl
  have hcomp : (Fin.append τ_coarse τ_extra) ∘ e = τ_coarse := by
    ext i
    have hi : e i = Fin.castAdd 0 i := Fin.ext rfl
    change Fin.append τ_coarse τ_extra (e i) = τ_coarse i
    rw [hi, Fin.append_left]
  rw [← unorderedClusterVarRisk_comp_equiv x (Fin.append τ_coarse τ_extra) e, hcomp]

private lemma unorderedClusterVarRisk_append_succ {n s p : ℕ} (x : Fin n → ℝ)
    (τ_coarse : Fin s → ℕ) (τ_extra : Fin (p + 1) → ℕ) :
    unorderedClusterVarRisk x (Fin.append τ_coarse τ_extra) =
      unorderedClusterVarRisk x
        (Fin.cons (τ_extra (Fin.last p)) (Fin.append τ_coarse (Fin.init τ_extra))) := by
  have hcomp : (Fin.append τ_coarse τ_extra) ∘ appendSuccPerm s p =
      Fin.cons (τ_extra (Fin.last p)) (Fin.append τ_coarse (Fin.init τ_extra)) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h0 : appendSuccPerm s p 0 = Fin.natAdd s (Fin.last p) :=
        Fin.ext (by simp [appendSuccPerm])
      change Fin.append τ_coarse τ_extra (appendSuccPerm s p 0) = τ_extra (Fin.last p)
      rw [h0, Fin.append_right]
    · rcases lt_or_ge j.1 s with hlt | hge
      · let q : Fin s := ⟨j.1, hlt⟩
        have hj1 : appendSuccPerm s p j.succ = Fin.castAdd (p + 1) q := Fin.ext rfl
        have hj2 : j = Fin.castAdd p q := Fin.ext rfl
        change Fin.append τ_coarse τ_extra (appendSuccPerm s p j.succ) =
          Fin.append τ_coarse (Fin.init τ_extra) j
        rw [hj1, hj2, Fin.append_left, Fin.append_left]
      · let r : Fin p := ⟨j.1 - s, by omega⟩
        have hj1 : appendSuccPerm s p j.succ = Fin.natAdd s r.castSucc :=
          Fin.ext (by dsimp [appendSuccPerm, r]; omega)
        have hj2 : j = Fin.natAdd s r := Fin.ext (by dsimp [r]; omega)
        change Fin.append τ_coarse τ_extra (appendSuccPerm s p j.succ) =
          Fin.append τ_coarse (Fin.init τ_extra) j
        rw [hj1, hj2, Fin.append_right, Fin.append_right, Fin.init]
  rw [← unorderedClusterVarRisk_comp_equiv x (Fin.append τ_coarse τ_extra) (appendSuccPerm s p),
    hcomp]

/-- Appending any extra candidate points `τ_extra : Fin p → ℕ` (bounded by `n`) to a tuple
`τ_coarse : Fin s → ℕ` (bounded by `n`) never increases `unorderedClusterVarRisk`. -/
theorem unorderedClusterVarRisk_append_le {n s p : ℕ} (x : Fin n → ℝ)
    {τ_coarse : Fin s → ℕ} (hc : ∀ i, τ_coarse i ≤ n)
    {τ_extra : Fin p → ℕ} (he : ∀ j, τ_extra j ≤ n) :
    unorderedClusterVarRisk x (Fin.append τ_coarse τ_extra) ≤
      unorderedClusterVarRisk x τ_coarse := by
  induction p with
  | zero =>
    rw [unorderedClusterVarRisk_append_zero]
  | succ p ih =>
    rw [unorderedClusterVarRisk_append_succ]
    have hbnd_init : ∀ i : Fin (s + p), Fin.append τ_coarse (Fin.init τ_extra) i ≤ n := by
      intro i
      refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) i
      · simpa using hc i'
      · simpa [Fin.init] using he j'.castSucc
    exact (unorderedClusterVarRisk_cons_le x (he _) hbnd_init).trans (ih fun j ↦ he j.castSucc)

/-- When `τ_coarse` is monotone and bounded by `n`, appending any extra candidate points `τ_extra`
(bounded by `n`) yields unordered clustering-variance risk bounded above by
`clusterVarRisk x τ_coarse`. -/
theorem unorderedClusterVarRisk_append_le_clusterVarRisk {n s p : ℕ} (x : Fin n → ℝ)
    {τ_coarse : Fin s → ℕ} (hmono : Monotone τ_coarse) (hc : ∀ i, τ_coarse i ≤ n)
    {τ_extra : Fin p → ℕ} (he : ∀ j, τ_extra j ≤ n) :
    unorderedClusterVarRisk x (Fin.append τ_coarse τ_extra) ≤ clusterVarRisk x τ_coarse :=
  (unorderedClusterVarRisk_append_le x hc he).trans_eq
    (unorderedClusterVarRisk_of_monotone x hmono)

/-- Inserting a duplicate point `c ∈ Set.range τ` into `τ` leaves `unorderedClusterVarRisk`
unchanged. -/
theorem unorderedClusterVarRisk_cons_eq_of_mem_range {n s : ℕ} (x : Fin n → ℝ)
    {τ : Fin s → ℕ} {c : ℕ} (hc : c ∈ Set.range τ) :
    unorderedClusterVarRisk x (Fin.cons c τ) = unorderedClusterVarRisk x τ := by
  let τs : Fin s → ℕ := fun j ↦ orderStatistic j τ
  have hτs_eq : τs = τ ∘ Tuple.sort τ := by ext j; exact orderStatistic_def j τ
  have hτs_mono : Monotone τs := by
    rw [hτs_eq]
    exact Tuple.monotone_sort τ
  have hc_s : c ∈ Set.range τs := by
    rcases hc with ⟨i, rfl⟩
    exact ⟨(Tuple.sort τ).symm i, by simp [hτs_eq]⟩
  rcases hc_s with ⟨j₀, rfl⟩
  have hcons_perm : unorderedClusterVarRisk x (Fin.cons (τs j₀) τ) =
      unorderedClusterVarRisk x (Fin.cons (τs j₀) τs) := by
    have hcomp : Fin.cons (τs j₀) τs = (Fin.cons (τs j₀) τ) ∘ liftPermSucc (Tuple.sort τ) := by
      ext i
      refine Fin.cases (by simp [liftPermSucc]) (fun j ↦ by simp [liftPermSucc, hτs_eq]) i
    rw [hcomp, unorderedClusterVarRisk_comp_perm]
  have hmono_ins : Monotone (insertSegmentPoints τs j₀.castSucc (fun _ : Fin 1 ↦ τs j₀)) := by
    intro a b hab
    have hab_val : a.1 ≤ b.1 := Fin.le_def.mp hab
    simp only [insertSegmentPoints_def, Fin.val_castSucc]
    split_ifs with ha1 hb1 hb2 ha2
    · exact hτs_mono (Fin.le_def.mpr hab_val)
    · exact hτs_mono (Fin.le_def.mpr (by dsimp; omega))
    · exact hτs_mono (Fin.le_def.mpr (by dsimp; omega))
    · omega
    · exact le_rfl
    · exact hτs_mono (Fin.le_def.mpr (by dsimp; omega))
    · omega
    · omega
    · exact hτs_mono (Fin.le_def.mpr (by dsimp; omega))
  rw [hcons_perm, unorderedClusterVarRisk_def (τ := τ),
    unorderedClusterVarRisk_cons_eq_append_singleton,
    ← unorderedClusterVarRisk_comp_perm x (Fin.append τs (fun _ : Fin 1 ↦ τs j₀))
      (insertSegmentPerm s 1 j₀.castSucc),
    append_comp_insertSegmentPerm, unorderedClusterVarRisk_of_monotone x hmono_ins]
  have hdiff := clusterVarRisk_insertSegmentPoints_sub x τs j₀.castSucc (fun _ : Fin 1 ↦ τs j₀)
  have hb_eq : extendEndpoints n τs (j₀.castSucc : Fin (s + 1)).succ = τs j₀ :=
    extendEndpoints_castSucc_succ n τs j₀
  rw [betweenClusterVar_extendSegmentEndpoints_singleton, hb_eq, singleSegmentVar_of_le x le_rfl,
    add_zero, sub_self] at hdiff
  linarith

private lemma unorderedClusterVarRisk_append_eq_of_range_subset {n s p : ℕ} (x : Fin n → ℝ)
    {τ_coarse : Fin s → ℕ} {τ_extra : Fin p → ℕ}
    (hsub : Set.range τ_extra ⊆ Set.range τ_coarse) :
    unorderedClusterVarRisk x (Fin.append τ_coarse τ_extra) =
      unorderedClusterVarRisk x τ_coarse := by
  induction p with
  | zero =>
    exact unorderedClusterVarRisk_append_zero x τ_coarse τ_extra
  | succ p ih =>
    rw [unorderedClusterVarRisk_append_succ]
    obtain ⟨i₀, hi₀⟩ := hsub ⟨Fin.last p, rfl⟩
    have hmem : τ_extra (Fin.last p) ∈ Set.range (Fin.append τ_coarse (Fin.init τ_extra)) :=
      ⟨Fin.castAdd p i₀, by simp [hi₀]⟩
    rw [unorderedClusterVarRisk_cons_eq_of_mem_range x hmem]
    refine ih ?_
    rintro _ ⟨j, rfl⟩
    exact hsub ⟨j.castSucc, rfl⟩

/-- Set-refinement monotonicity for strictly increasing interior change-point tuples: if
`Set.range τ₁ ⊆ Set.range τ₂`, then `clusterVarRisk x τ₂ ≤ clusterVarRisk x τ₁`. -/
theorem clusterVarRisk_le_of_range_subset {n L₁ L₂ : ℕ} (x : Fin n → ℝ)
    {τ₁ : Fin L₁ → ℕ} {τ₂ : Fin L₂ → ℕ} (hτ₁ : τ₁ ∈ strictChangePointFinset n L₁)
    (hτ₂ : τ₂ ∈ strictChangePointFinset n L₂) (hsub : Set.range τ₁ ⊆ Set.range τ₂) :
    clusterVarRisk x τ₂ ≤ clusterVarRisk x τ₁ := by
  have h₁ := mem_strictChangePointFinset_iff.mp hτ₁
  have h₂ := mem_strictChangePointFinset_iff.mp hτ₂
  calc clusterVarRisk x τ₂
      = unorderedClusterVarRisk x τ₂ := (unorderedClusterVarRisk_of_monotone x h₂.1.monotone).symm
    _ = unorderedClusterVarRisk x (Fin.append τ₂ τ₁) :=
        (unorderedClusterVarRisk_append_eq_of_range_subset x hsub).symm
    _ = unorderedClusterVarRisk x (Fin.append τ₁ τ₂) :=
        unorderedClusterVarRisk_append_comm x τ₂ τ₁
    _ ≤ clusterVarRisk x τ₁ :=
        unorderedClusterVarRisk_append_le_clusterVarRisk x h₁.1.monotone
          (fun i ↦ (h₁.2 i).2.le) (fun j ↦ (h₂.2 j).2.le)

end MultiSegmentRefinement

end Papers.arxiv_2607_12369
