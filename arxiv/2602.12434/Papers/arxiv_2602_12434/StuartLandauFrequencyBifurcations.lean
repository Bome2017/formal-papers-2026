module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauFrequency

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stuart-Landau Frequency Bifurcations: Proposition 1(1)--(2), Remarks 1--3, and Fold Curve

Continuation of `Papers.arxiv_2602_12434.StuartLandauFrequency` formalizing Proposition 1(1)--(2),
Remarks 1--3, the Witch of Agnesi root-count classification
(`Figures/TikzFigures/WitchOfAgnesi.tex`), and the bifurcation cubic and parametric fold curve
foundations from Section 4.1.2 and Appendix B of Abdullah Ahmed, Maria Cameron, Antonio Palacios,
Hengyuan Qi, and Samir Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward Networks*
(`arXiv:2602.12434v1`, 2026-02-12)
under standard Lean axioms.

## Main declarations

* **Witch of Agnesi root-count structure & Proposition 1(1)**:
  `witchOfAgnesi_eq_self_iff`, `witchOfAgnesi_fixedPoint_set_eq`,
  `witchRoot_pos`, `strictMonoOn_witchLHS_Ici_one`,
  `witchRoots_finite_and_card_le_three`, `witchRoot_Ici_one_eq_one_iff`,
  `witchRoot_existsUnique_Ici_one`, `witchRoots_count_of_abs_le_one`,
  `witchRoots_Ioo_empty_of_lt_two`, `witchRoots_Ioo_one_of_eq_two_abs_one`,
  `witchRoots_Ioo_two_of_gt_two_sqrt_two`, `witchRoots_count_of_one_lt_abs`,
  `witchRoots_three_in_Ioo_witness`, `stuartLandauFreq_unique_large_eq_stable`.
* **Proposition 1(2) & Remarks 1--3**:
  `stuartLandauFreq_zero_sigma_large_eq_real`,
  `exists_stuartLandauFreq_zero_sigma_large_branch`,
  `tendsto_stuartLandauFreq_zero_sigma_blowup`,
  `stuartLandauFreqCoRotField_eq_zero_iff`,
  `tendsto_stuartLandauFreq_coRot_zero_sigma_blowup`,
  `tendsto_stuartLandauFreq_full_zero_sigma_blowup`,
  `stuartLandauFreq_amp_sq_le_inv_sq`, `stuartLandauFreq_coRot_amp_sq_le`,
  `stuartLandauFreq_amp_lower_bound_of_trace_neg`,
  `stuartLandauFreq_coRot_amp_lower_bound_of_trace_neg`.
* **Bifurcation cubic & parametric fold curve foundations**:
  `stuartLandauFreqCritCubic`, `stuartLandauFreqCritCubic_def`,
  `stuartLandauFreqCritSigma`, `stuartLandauFreqCritSigma_def`,
  `stuartLandauFreqCritMu`, `stuartLandauFreqCritMu_def`,
  `stuartLandauFreqCritCubic_strictMonoOn`, `stuartLandauFreqCritCubic_strictAntiOn`,
  `stuartLandauFreqCritCubic_le_max`,
  `stuartLandauFreqCritCubic_lt_of_lt_critMu`,
  `stuartLandauFreqCritCubic_unique_of_eq_critMu`,
  `stuartLandauFreqCritCubic_two_roots_of_gt_critMu`,
  `stuartLandauFreqCritCubic_root_one_comparisons`,
  `stuartLandauFreqCritCubic_root_two_comparisons`,
  `stuartLandauFreqCritCurve_at_one_third`, `stuartLandauFreqCritCurve_at_one_half`,
  `stuartLandauFreqCritCurve_at_two_thirds`, `stuartLandauFreqCritCurve_at_three_fourths`,
  `stuartLandauFreqCritSigma_strictMonoOn`, `stuartLandauFreqCritSigma_strictAntiOn`,
  `hasDerivAt_stuartLandauFreqCritSigma_two_thirds`,
  `tendsto_stuartLandauFreqCritSigma_nhdsLT_one`,
  `stuartLandauFreqCritMu_strictAntiOn`, `stuartLandauFreqCritMu_strictMonoOn`,
  `tendsto_stuartLandauFreqCritMu_nhdsLT_one`,
  `stuartLandauFreqCritCurve_tangency_iff`,
  `stuartLandauFreqCritCurve_eq_det_zero_trace`.

## Source correspondence & errata

- `main.tex`: Section 4.1.2 (Proposition 1(1)--(2) at lines 577--579,
  Remarks 1--3 at lines 610, 612, 620), Appendix B (lines 1327--1449: `\eqref{eq:witch}`,
  `\eqref{eq:v2asymp}`, `\eqref{eq:mucond}`, `\eqref{eq:mucond1}`, `\eqref{eq:mucrit}`,
  `\eqref{eq:sigmacrit}`), `Figures/TikzFigures/WitchOfAgnesi.tex` (line 102), and
  `Figures/TikzFigures/system2_mu_cubic.tex`.
- `Source discrepancies`: None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. Witch of Agnesi Root-Count Structure and Large-Amplitude Stable Equilibrium -/

section WitchOfAgnesiRoots

private noncomputable def witchRootPoly (muTilde sigmaTilde : ℝ) : ℝ[X] :=
  C (muTilde ^ 2) * X ^ 3 - C (2 * muTilde ^ 2) * X ^ 2 +
    C (muTilde ^ 2 + sigmaTilde ^ 2) * X - 1

private lemma witchRootPoly_eval (muTilde sigmaTilde x : ℝ) :
    (witchRootPoly muTilde sigmaTilde).eval x =
      x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) - 1 := by
  simp only [witchRootPoly, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  ring

private lemma witchRootPoly_cont (muTilde sigmaTilde : ℝ) :
    Continuous (fun x : ℝ ↦ x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) - 1) := by
  fun_prop

private lemma witchRootPoly_ne_zero {muTilde : ℝ} (hmu : muTilde ≠ 0) (sigmaTilde : ℝ) :
    witchRootPoly muTilde sigmaTilde ≠ 0 := by
  intro h0
  have hc3 : (witchRootPoly muTilde sigmaTilde).coeff 3 = muTilde ^ 2 := by
    simp only [witchRootPoly, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    norm_num
  rw [h0, coeff_zero] at hc3
  exact hmu (sq_eq_zero_iff.mp hc3.symm)

private lemma witchRootPoly_natDegree_le (muTilde sigmaTilde : ℝ) :
    (witchRootPoly muTilde sigmaTilde).natDegree ≤ 3 := by
  refine natDegree_le_of_degree_le ?_
  have h1 : (C (muTilde ^ 2) * X ^ 3).degree ≤ 3 :=
    (degree_C_mul_X_pow_le 3 (muTilde ^ 2)).trans_eq (by simp)
  have h2 : (C (2 * muTilde ^ 2) * X ^ 2).degree ≤ 3 :=
    (degree_C_mul_X_pow_le 2 (2 * muTilde ^ 2)).trans (by norm_num)
  have h3 : (C (muTilde ^ 2 + sigmaTilde ^ 2) * X).degree ≤ 3 :=
    (degree_C_mul_X_le (muTilde ^ 2 + sigmaTilde ^ 2)).trans (by norm_num)
  have h4 : (1 : ℝ[X]).degree ≤ 3 := degree_one_le.trans (by norm_num)
  exact (degree_sub_le _ _).trans (max_le
    ((degree_add_le _ _).trans (max_le ((degree_sub_le _ _).trans (max_le h1 h2)) h3)) h4)

private lemma witchRoots_eq_roots_toFinset {muTilde : ℝ} (hmu : muTilde ≠ 0) (sigmaTilde : ℝ) :
    {x : ℝ | x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1} =
      ↑(witchRootPoly muTilde sigmaTilde).roots.toFinset := by
  ext x
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
    mem_roots (witchRootPoly_ne_zero hmu sigmaTilde), IsRoot.def, witchRootPoly_eval, sub_eq_zero]

private lemma exists_mem_Ioo_of_neg_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 (fun h ↦ ha.ne (h ▸ hx0)),
    lt_of_le_of_ne hx_mem.2 (fun h ↦ hb.ne' (h ▸ hx0))⟩, hx0⟩

private lemma exists_mem_Ioo_of_pos_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (ha : 0 < f a) (hb : f b < 0) :
    ∃ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 (fun h ↦ ha.ne' (h ▸ hx0)),
    lt_of_le_of_ne hx_mem.2 (fun h ↦ hb.ne (h ▸ hx0))⟩, hx0⟩

private lemma ncard_ge_two_of_lt {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (hab : a < b)
    (ha : a ∈ S) (hb : b ∈ S) : 2 ≤ S.ncard := by
  have hsub : (↑({a, b} : Finset ℝ) : Set ℝ) ⊆ S := by
    intro y hy; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hy; rcases hy with rfl | rfl <;> assumption
  have hle := Set.ncard_le_ncard hsub hS
  rwa [Set.ncard_coe_finset, Finset.card_pair hab.ne] at hle

private lemma ncard_ge_three_of_lt {S : Set ℝ} (hS : S.Finite) {a b c : ℝ} (hab : a < b)
    (hbc : b < c) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : 3 ≤ S.ncard := by
  have hsub : (↑({a, b, c} : Finset ℝ) : Set ℝ) ⊆ S := by
    intro y hy; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hy; rcases hy with rfl | rfl | rfl <;> assumption
  have hle := Set.ncard_le_ncard hsub hS
  rwa [Set.ncard_coe_finset,
    Finset.card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne]),
    Finset.card_pair hbc.ne] at hle

private lemma ncard_ge_four_of_lt {S : Set ℝ} (hS : S.Finite) {a b c d : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    4 ≤ S.ncard := by
  have hsub : (↑({a, b, c, d} : Finset ℝ) : Set ℝ) ⊆ S := by
    intro y hy; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hy; rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have hle := Set.ncard_le_ncard hsub hS
  rwa [Set.ncard_coe_finset,
    Finset.card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne,
      (hab.trans hbc |>.trans hcd).ne]),
    Finset.card_insert_of_notMem (by simp [hbc.ne, (hbc.trans hcd).ne]),
    Finset.card_pair hcd.ne] at hle

private lemma witchRoots_split_card {S : Set ℝ} (hfin : S.Finite) (hpos : S ⊆ Ioi 0) :
    S = (S ∩ Ioo 0 1) ∪ (S ∩ Ici 1) ∧
      S.ncard = (S ∩ Ioo 0 1).ncard + (S ∩ Ici 1).ncard := by
  have hsplit : S = (S ∩ Ioo 0 1) ∪ (S ∩ Ici 1) := by
    ext y
    simp only [mem_union, mem_inter_iff, mem_Ioo, mem_Ici]
    exact ⟨fun hy ↦ (lt_or_ge y 1).imp (fun h ↦ ⟨hy, hpos hy, h⟩) (fun h ↦ ⟨hy, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (S ∩ Ioo 0 1) (S ∩ Ici 1) :=
    Set.disjoint_left.mpr fun _ ⟨_, hy⟩ ⟨_, hy1⟩ ↦ absurd hy.2 (not_lt.mpr hy1)
  have hsum : S.ncard = (S ∩ Ioo 0 1).ncard + (S ∩ Ici 1).ncard := by
    conv_lhs => rw [hsplit]
    exact Set.ncard_union_eq hdisj (hfin.subset inter_subset_left) (hfin.subset inter_subset_left)
  exact ⟨hsplit, hsum⟩

/-- Fixed-point equivalence for the Witch of Agnesi: whenever `μ̃ ≠ 0` or `σ̃ ≠ 0`, `witchOfAgnesi
μ̃ σ̃ x = x` holds if and only if `x * (μ̃^2 * (1 - x)^2 + σ̃^2) = 1`. -/
theorem witchOfAgnesi_eq_self_iff {muTilde sigmaTilde x : ℝ} (h : muTilde ≠ 0 ∨ sigmaTilde ≠ 0) :
    witchOfAgnesi muTilde sigmaTilde x = x ↔
      x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1 := by
  rw [witchOfAgnesi_def]
  set D := muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2
  by_cases hD : D = 0
  · have hs0 : sigmaTilde = 0 := sq_eq_zero_iff.mp <| by
      nlinarith [sq_nonneg (muTilde * (1 - x)), sq_nonneg sigmaTilde]
    have hm0 : muTilde ≠ 0 := h.elim id (fun hs ↦ absurd hs0 hs)
    have hx1 : x = 1 := by
      have hmul : muTilde ^ 2 * (1 - x) ^ 2 = 0 := by nlinarith [sq_nonneg sigmaTilde]
      have h1x : 1 - x = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hm0))
      linarith
    rw [hD, div_zero, mul_zero, hx1]
  · rw [div_eq_iff hD, mul_comm, eq_comm]

/-- Equality of the Witch of Agnesi fixed-point set and the polynomial root set when `μ̃ ≠ 0` or
`σ̃ ≠ 0`. -/
theorem witchOfAgnesi_fixedPoint_set_eq {muTilde sigmaTilde : ℝ}
    (h : muTilde ≠ 0 ∨ sigmaTilde ≠ 0) :
    {x : ℝ | witchOfAgnesi muTilde sigmaTilde x = x} =
      {x : ℝ | x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1} := by
  ext x; simp only [Set.mem_ofPred_eq]; exact witchOfAgnesi_eq_self_iff h

/-- Any real root of `x * (μ̃^2 * (1 - x)^2 + σ̃^2) = 1` is strictly positive. -/
theorem witchRoot_pos {muTilde sigmaTilde x : ℝ}
    (hx : x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1) : 0 < x := by
  have hD : 0 ≤ muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2 := by positivity
  by_contra hle
  linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hD]

/-- Strict monotonicity of `x ↦ x * (μ̃^2 * (1 - x)^2 + σ̃^2)` on `[1, ∞)` for `μ̃ ≠ 0`. -/
theorem strictMonoOn_witchLHS_Ici_one {muTilde : ℝ} (hmu : muTilde ≠ 0) (sigmaTilde : ℝ) :
    StrictMonoOn (fun x : ℝ ↦ x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2)) (Ici 1) := by
  intro a ha b _ hab
  have ha1 : 0 ≤ a - 1 := sub_nonneg.mpr (mem_Ici.mp ha)
  have hb1 : 0 < b - 1 := sub_pos.mpr (lt_of_le_of_lt (mem_Ici.mp ha) hab)
  have hdiff : b * (muTilde ^ 2 * (1 - b) ^ 2 + sigmaTilde ^ 2) -
      a * (muTilde ^ 2 * (1 - a) ^ 2 + sigmaTilde ^ 2) =
      (b - a) * (muTilde ^ 2 * ((b - 1) ^ 2 + (b - 1) * (a - 1) + (a - 1) ^ 2 +
        (b - 1) + (a - 1)) + sigmaTilde ^ 2) := by ring
  have hpoly : 0 < (b - 1) ^ 2 + (b - 1) * (a - 1) + (a - 1) ^ 2 + (b - 1) + (a - 1) := by
    nlinarith [sq_pos_of_pos hb1]
  have hpos : 0 < muTilde ^ 2 * ((b - 1) ^ 2 + (b - 1) * (a - 1) + (a - 1) ^ 2 +
      (b - 1) + (a - 1)) + sigmaTilde ^ 2 := by
    linarith [mul_pos (sq_pos_of_ne_zero hmu) hpoly, sq_nonneg sigmaTilde]
  linarith [mul_pos (sub_pos.mpr hab) hpos]

/-- For `μ̃ ≠ 0`, the real root set of `x * (μ̃^2 * (1 - x)^2 + σ̃^2) = 1` is finite, contained in
`(0, ∞)`, and has cardinality at most `3`. -/
theorem witchRoots_finite_and_card_le_three {muTilde : ℝ} (hmu : muTilde ≠ 0) (sigmaTilde : ℝ) :
    let S : Set ℝ := {x : ℝ | x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1}
    S.Finite ∧ S ⊆ Ioi 0 ∧ S.ncard ≤ 3 := by
  intro S
  have hS : S = ↑(witchRootPoly muTilde sigmaTilde).roots.toFinset :=
    witchRoots_eq_roots_toFinset hmu sigmaTilde
  refine ⟨?_, fun _ hx ↦ witchRoot_pos hx, ?_⟩
  · rw [hS]; exact Finset.finite_toSet _
  · rw [hS, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (witchRootPoly_natDegree_le muTilde sigmaTilde))

/-- For `μ̃ ≠ 0` and any root `x ≥ 1` of `x * (μ̃^2 * (1 - x)^2 + σ̃^2) = 1`, we have `x = 1` iff
`|σ̃| = 1` and `1 < x` iff `|σ̃| < 1`. -/
theorem witchRoot_Ici_one_eq_one_iff {muTilde sigmaTilde x : ℝ} (hmu : muTilde ≠ 0) (hx1 : 1 ≤ x)
    (hx : x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1) :
    (|sigmaTilde| = 1 ↔ x = 1) ∧ (|sigmaTilde| < 1 ↔ 1 < x) := by
  have heq : |sigmaTilde| = 1 ↔ x = 1 := by
    constructor
    · intro hs1
      have h1 : (1 : ℝ) * (muTilde ^ 2 * (1 - 1) ^ 2 + sigmaTilde ^ 2) = 1 := by
        simp [← sq_abs, hs1]
      exact (strictMonoOn_witchLHS_Ici_one hmu sigmaTilde).injOn hx1 le_rfl (hx.trans h1.symm)
    · intro hx_eq
      rw [hx_eq, sub_self, zero_pow two_ne_zero, mul_zero, zero_add, one_mul, ← sq_abs,
        sq_eq_one_iff] at hx
      exact hx.resolve_right (by linarith [abs_nonneg sigmaTilde])
  have hle : |sigmaTilde| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    have hD : sigmaTilde ^ 2 ≤ muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2 := by
      linarith [sq_nonneg (muTilde * (1 - x))]
    have hmul : 1 * sigmaTilde ^ 2 ≤ x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) :=
      mul_le_mul hx1 hD (sq_nonneg sigmaTilde) (by linarith)
    linarith
  exact ⟨heq, ⟨fun hs ↦ lt_of_le_of_ne hx1 (fun h1 ↦ hs.ne (heq.mpr h1.symm)),
    fun hxgt ↦ lt_of_le_of_ne hle (fun hs1 ↦ hxgt.ne' (heq.mp hs1))⟩⟩

/-- For `μ̃ > 0` and `|σ̃| ≤ 1`, `x * (μ̃^2 * (1 - x)^2 + σ̃^2) = 1` has a unique root `x` in `[1,
∞)`. -/
theorem witchRoot_existsUnique_Ici_one {muTilde sigmaTilde : ℝ} (hmu : 0 < muTilde)
    (hsigma : |sigmaTilde| ≤ 1) :
    ∃! x : ℝ, 1 ≤ x ∧ x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1 := by
  let g : ℝ → ℝ := fun x ↦ x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2)
  have hs2_le : sigmaTilde ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hsigma
  have hg1 : g 1 ≤ 1 := by simp [g, hs2_le]
  let R : ℝ := 1 + 1 / muTilde + 1
  have hR_gt : 1 < R := by dsimp [R]; linarith [div_pos one_pos hmu]
  have h1R : muTilde ^ 2 * (1 - R) ^ 2 = (1 + muTilde) ^ 2 := by
    dsimp [R]; field_simp [hmu.ne']; ring
  have hgR : 1 ≤ g R := by
    dsimp [g]; rw [h1R]
    have h1 : 1 < (1 + muTilde) ^ 2 := by nlinarith
    nlinarith [sq_nonneg sigmaTilde]
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hR_gt.le
    (show Continuous g by dsimp [g]; fun_prop).continuousOn ⟨hg1, hgR⟩
  have hmono := strictMonoOn_witchLHS_Ici_one hmu.ne' sigmaTilde
  exact ⟨x, ⟨hx_mem.1, hx_eq⟩, fun y ⟨hy1, hy_eq⟩ ↦
    hmono.injOn hy1 hx_mem.1 (hy_eq.trans hx_eq.symm)⟩

/-- Complete Witch of Agnesi root-count structure when `|σ̃| ≤ 1` (`μ̃ > 0`): unique root in `[1,
∞)`, at most `2` roots in `(0, 1)`, and total positive root count in `{1, 2, 3}`. -/
theorem witchRoots_count_of_abs_le_one {muTilde sigmaTilde : ℝ} (hmu : 0 < muTilde)
    (hsigma : |sigmaTilde| ≤ 1) :
    let S : Set ℝ := {x : ℝ | x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1}
    S.Finite ∧ S ⊆ Ioi 0 ∧ (S ∩ Ici 1).ncard = 1 ∧ (S ∩ Ioo 0 1).ncard ≤ 2 ∧
      1 ≤ S.ncard ∧ S.ncard ≤ 3 ∧
      (S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3) ∧
      ((S ∩ Ioo 0 1).ncard = 0 ∨ (S ∩ Ioo 0 1).ncard = 1 ∨ (S ∩ Ioo 0 1).ncard = 2) ∧
      ¬ ∃ a b c : ℝ, a ∈ S ∩ Ioo 0 1 ∧ b ∈ S ∩ Ioo 0 1 ∧ c ∈ S ∩ Ioo 0 1 ∧ a < b ∧ b < c := by
  intro S
  obtain ⟨hfin, hpos, hle3⟩ := witchRoots_finite_and_card_le_three hmu.ne' sigmaTilde
  obtain ⟨x₀, ⟨hx₀_ge, hx₀_eq⟩, hx₀_uniq⟩ := witchRoot_existsUnique_Ici_one hmu hsigma
  have hIci : S ∩ Ici 1 = {x₀} := by
    ext y
    simp only [S, mem_inter_iff, Set.mem_ofPred_eq, mem_Ici, mem_singleton_iff]
    exact ⟨fun ⟨hy_eq, hy1⟩ ↦ hx₀_uniq y ⟨hy1, hy_eq⟩, fun h ↦ h ▸ ⟨hx₀_eq, hx₀_ge⟩⟩
  have hcard_Ici : (S ∩ Ici 1).ncard = 1 := by rw [hIci, Set.ncard_singleton]
  obtain ⟨_, hsum⟩ := witchRoots_split_card hfin hpos
  change S.ncard ≤ 3 at hle3
  change S.ncard = (S ∩ Ioo 0 1).ncard + (S ∩ Ici 1).ncard at hsum
  rw [hcard_Ici] at hsum
  have hlo_le2 : (S ∩ Ioo 0 1).ncard ≤ 2 := by omega
  have hge1 : 1 ≤ S.ncard := by omega
  have hS_cases : S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3 := by omega
  have hlo_cases : (S ∩ Ioo 0 1).ncard = 0 ∨ (S ∩ Ioo 0 1).ncard = 1 ∨
      (S ∩ Ioo 0 1).ncard = 2 := by omega
  refine ⟨hfin, hpos, hcard_Ici, hlo_le2, hge1, hle3, hS_cases, hlo_cases, ?_⟩
  rintro ⟨a, b, c, ha, hb, hc, hab, hbc⟩
  have hge3 : 3 ≤ (S ∩ Ioo 0 1).ncard :=
    ncard_ge_three_of_lt (hfin.subset inter_subset_left) hab hbc ha hb hc
  omega

/-- When `|σ̃| ≤ 1` and `0 < μ̃ < 2`, `x * (μ̃^2 * (1 - x)^2 + σ̃^2) = 1` has no roots in `(0, 1)`
(unique positive root in `[1, ∞)`). -/
theorem witchRoots_Ioo_empty_of_lt_two {muTilde sigmaTilde : ℝ} (hmu : 0 < muTilde)
    (hmu2 : muTilde < 2) (hsigma : |sigmaTilde| ≤ 1) :
    let S : Set ℝ := {x : ℝ | x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1}
    (∀ x ∈ Ioo (0 : ℝ) 1, x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) < 1) ∧
      S ∩ Ioo 0 1 = ∅ ∧ (S ∩ Ioo 0 1).ncard = 0 ∧ S.ncard = 1 := by
  intro S
  have hlt : ∀ x ∈ Ioo (0 : ℝ) 1, x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) < 1 := by
    intro x ⟨hx0, hx1⟩
    have hm2 : muTilde ^ 2 < 4 := by nlinarith
    have hx1x : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
    have hmul1 : muTilde ^ 2 * (x * (1 - x)) < 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hx1x (sq_nonneg muTilde)]
    have hmul2 : x * (muTilde ^ 2 * (1 - x) ^ 2) < 1 - x := by
      have hid : x * (muTilde ^ 2 * (1 - x) ^ 2) = (muTilde ^ 2 * (x * (1 - x))) * (1 - x) := by
        ring
      rw [hid]; nlinarith [mul_lt_mul_of_pos_right hmul1 (sub_pos.mpr hx1)]
    have hs2 : sigmaTilde ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hsigma
    have hmul3 : x * sigmaTilde ^ 2 ≤ x := by nlinarith
    linarith [show x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) =
      x * (muTilde ^ 2 * (1 - x) ^ 2) + x * sigmaTilde ^ 2 by ring]
  have hempty : S ∩ Ioo 0 1 = ∅ := by
    ext x; simp only [S, mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hx_eq hx_mem ↦ (hlt x hx_mem).ne hx_eq
  obtain ⟨hfin, hpos, hcard1, _⟩ := witchRoots_count_of_abs_le_one hmu hsigma
  obtain ⟨_, hsum⟩ := witchRoots_split_card hfin hpos
  rw [hempty, Set.ncard_empty, hcard1, zero_add] at hsum
  exact ⟨hlt, hempty, by rw [hempty, Set.ncard_empty], hsum⟩

/-- At `μ̃ = 2` and `|σ̃| = 1`, `x * (μ̃^2 * (1 - x)^2 + σ̃^2) = 1` has the unique root `x = 1/2`
in `(0, 1)` (total `2` positive roots: `1/2` and `1`). -/
theorem witchRoots_Ioo_one_of_eq_two_abs_one {sigmaTilde : ℝ} (hsigma : |sigmaTilde| = 1) :
    let S : Set ℝ := {x : ℝ | x * ((2 : ℝ) ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1}
    S ∩ Ioo 0 1 = {1 / 2} ∧ (S ∩ Ioo 0 1).ncard = 1 ∧ S.ncard = 2 := by
  intro S
  have hs2 : sigmaTilde ^ 2 = 1 := by rw [← sq_abs, hsigma, one_pow]
  have hIoo : S ∩ Ioo 0 1 = {1 / 2} := by
    ext x
    simp only [S, mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo, mem_singleton_iff, hs2]
    constructor
    · rintro ⟨hx_eq, _, hx1⟩
      have hfac : x * ((2 : ℝ) ^ 2 * (1 - x) ^ 2 + 1) - 1 = (x - 1) * (2 * x - 1) ^ 2 := by ring
      have h0 : (x - 1) * (2 * x - 1) ^ 2 = 0 := by linarith
      have h2x : 2 * x - 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (by linarith))
      linarith
    · rintro rfl; exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hcard_lo : (S ∩ Ioo 0 1).ncard = 1 := by rw [hIoo, Set.ncard_singleton]
  obtain ⟨hfin, hpos, hcard1, _⟩ :=
    witchRoots_count_of_abs_le_one (by norm_num : (0 : ℝ) < 2) hsigma.le
  obtain ⟨_, hsum⟩ := witchRoots_split_card hfin hpos
  rw [hcard_lo, hcard1] at hsum
  exact ⟨hIoo, hcard_lo, hsum⟩

/-- When `|σ̃| ≤ 1` and `2 √2 < μ̃`, `x * (μ̃^2 * (1 - x)^2 + σ̃^2) = 1` has exact `2` roots in
`(0, 1)` (one in `(0, 1/2)` and one in `(1/2, 1)`) and `3` positive roots in total. -/
theorem witchRoots_Ioo_two_of_gt_two_sqrt_two {muTilde sigmaTilde : ℝ}
    (hmu : 2 * Real.sqrt 2 < muTilde) (hsigma : |sigmaTilde| ≤ 1) :
    let S : Set ℝ := {x : ℝ | x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1}
    (∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < 1 / 2 ∧ 1 / 2 < x₂ ∧ x₂ < 1 ∧ x₁ ∈ S ∧ x₂ ∈ S) ∧
      (S ∩ Ioo 0 1).ncard = 2 ∧ S.ncard = 3 := by
  intro S
  have hmu_pos : 0 < muTilde := lt_trans (by positivity) hmu
  have hmu2_gt8 : 8 < muTilde ^ 2 := by
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hmu
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hex : ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < 1 / 2 ∧ 1 / 2 < x₂ ∧ x₂ < 1 ∧ x₁ ∈ S ∧ x₂ ∈ S := by
    rcases hsigma.eq_or_lt with hs1 | hs_lt
    · have hs2 : sigmaTilde ^ 2 = 1 := by rw [← sq_abs, hs1, one_pow]
      let q : ℝ → ℝ := fun x ↦ muTilde ^ 2 * x ^ 2 - muTilde ^ 2 * x + 1
      have hq_cont : Continuous q := by dsimp [q]; fun_prop
      have hq0 : 0 < q 0 := by dsimp [q]; norm_num
      have hq_half : q (1 / 2) < 0 := by dsimp [q]; linarith
      have hq1 : 0 < q 1 := by dsimp [q]; ring_nf; norm_num
      obtain ⟨x₁, hx₁, hq₁⟩ := exists_mem_Ioo_of_pos_neg (by norm_num : (0 : ℝ) < 1 / 2)
        hq_cont hq0 hq_half
      obtain ⟨x₂, hx₂, hq₂⟩ := exists_mem_Ioo_of_neg_pos (by norm_num : (1 / 2 : ℝ) < 1)
        hq_cont hq_half hq1
      have hq_root : ∀ x : ℝ, q x = 0 → x ∈ S := fun x hqx ↦ by
        have hfac : x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) - 1 = (x - 1) * q x := by
          dsimp [q]; rw [hs2]; ring
        exact sub_eq_zero.mp (by rw [hfac, hqx, mul_zero])
      exact ⟨x₁, x₂, hx₁.1, hx₁.2, hx₂.1, hx₂.2, hq_root x₁ hq₁, hq_root x₂ hq₂⟩
    · have hs2 : sigmaTilde ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hs_lt
      let f : ℝ → ℝ := fun x ↦ x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) - 1
      have hf_cont : Continuous f := witchRootPoly_cont muTilde sigmaTilde
      have hf0 : f 0 < 0 := by dsimp [f]; norm_num
      have hf_half : 0 < f (1 / 2) := by
        dsimp [f]
        linarith [show (1 / 2 : ℝ) * (muTilde ^ 2 * (1 - 1 / 2) ^ 2 + sigmaTilde ^ 2) - 1 =
          muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 - 1 by ring, sq_nonneg sigmaTilde]
      have hf1 : f 1 < 0 := by
        dsimp [f]
        rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add, one_mul]
        linarith
      obtain ⟨x₁, hx₁, hf₁⟩ := exists_mem_Ioo_of_neg_pos (by norm_num : (0 : ℝ) < 1 / 2)
        hf_cont hf0 hf_half
      obtain ⟨x₂, hx₂, hf₂⟩ := exists_mem_Ioo_of_pos_neg (by norm_num : (1 / 2 : ℝ) < 1)
        hf_cont hf_half hf1
      exact ⟨x₁, x₂, hx₁.1, hx₁.2, hx₂.1, hx₂.2, sub_eq_zero.mp hf₁, sub_eq_zero.mp hf₂⟩
  obtain ⟨x₁, x₂, hx₁0, hx₁h, hx₂h, hx₂1, hx₁S, hx₂S⟩ := hex
  obtain ⟨hfin, hpos, hcard1, hlo_le2, _⟩ := witchRoots_count_of_abs_le_one hmu_pos hsigma
  have hge2 := ncard_ge_two_of_lt (hfin.subset inter_subset_left) (hx₁h.trans hx₂h)
    (⟨hx₁S, hx₁0, by linarith⟩ : x₁ ∈ S ∩ Ioo 0 1)
    (⟨hx₂S, by linarith, hx₂1⟩ : x₂ ∈ S ∩ Ioo 0 1)
  have hlo_eq2 : (S ∩ Ioo 0 1).ncard = 2 := le_antisymm hlo_le2 hge2
  obtain ⟨_, hsum⟩ := witchRoots_split_card hfin hpos
  change S.ncard = (S ∩ Ioo 0 1).ncard + (S ∩ Ici 1).ncard at hsum
  rw [hlo_eq2, hcard1] at hsum
  exact ⟨⟨x₁, x₂, hx₁0, hx₁h, hx₂h, hx₂1, hx₁S, hx₂S⟩, hlo_eq2, hsum⟩

/-- Witch of Agnesi root-count structure when `|σ̃| > 1` (`μ̃ > 0`): no roots in `[1, ∞)`, and at
least `1`, at most `3` roots in `(0, 1)`. -/
theorem witchRoots_count_of_one_lt_abs {muTilde sigmaTilde : ℝ} (hmu : 0 < muTilde)
    (hsigma : 1 < |sigmaTilde|) :
    let S : Set ℝ := {x : ℝ | x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1}
    S.Finite ∧ S ⊆ Ioo 0 1 ∧ (S ∩ Ici 1 = ∅) ∧
      (∀ x ≥ (1 : ℝ), 1 < x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2)) ∧
      (∃ x ∈ Ioo (0 : ℝ) 1, x ∈ S) ∧ 1 ≤ S.ncard ∧ S.ncard ≤ 3 ∧
      ¬ ∃ a b c d : ℝ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a < b ∧ b < c ∧ c < d := by
  intro S
  have hs2 : 1 < sigmaTilde ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg sigmaTilde]
  have hgt_one : ∀ x ≥ (1 : ℝ),
      1 < x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) := fun x hx1 ↦ by
    have hD : 1 < muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2 := by
      linarith [sq_nonneg (muTilde * (1 - x))]
    nlinarith
  have hsub_Ioo : S ⊆ Ioo 0 1 := fun x hx ↦
    ⟨witchRoot_pos hx, by by_contra hge; exact (hgt_one x (not_lt.mp hge)).ne' hx⟩
  have hempty : S ∩ Ici 1 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Ici, mem_empty_iff_false, iff_false, not_and]
    exact fun hx hx1 ↦ (hgt_one x hx1).ne' hx
  obtain ⟨x, hx_mem, hx_eq⟩ := exists_mem_Ioo_of_neg_pos zero_lt_one
    (witchRootPoly_cont muTilde sigmaTilde) (by norm_num)
    (by rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add, one_mul]; linarith)
  obtain ⟨hfin, _, hle3⟩ := witchRoots_finite_and_card_le_three hmu.ne' sigmaTilde
  have hge1 : 1 ≤ S.ncard := by
    have hsub1 : ({x} : Set ℝ) ⊆ S := singleton_subset_iff.mpr (sub_eq_zero.mp hx_eq)
    simpa [Set.ncard_singleton] using Set.ncard_le_ncard hsub1 hfin
  refine ⟨hfin, hsub_Ioo, hempty, hgt_one, ⟨x, hx_mem, sub_eq_zero.mp hx_eq⟩, hge1, hle3, ?_⟩
  rintro ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩
  have hge4 := ncard_ge_four_of_lt hfin hab hbc hcd ha hb hc hd
  omega

/-- Explicit witness realizing three roots in `(0, 1)` when `|σ̃| > 1` (`μ̃ = 9/4`, `σ̃ = 41/40`,
corresponding to panel (d) of `WitchOfAgnesi.tex`). -/
theorem witchRoots_three_in_Ioo_witness :
    let muTilde : ℝ := 9 / 4
    let sigmaTilde : ℝ := 41 / 40
    let S : Set ℝ := {x : ℝ | x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1}
    0 < muTilde ∧ 1 < |sigmaTilde| ∧ S ⊆ Ioo 0 1 ∧ S.ncard = 3 := by
  intro muTilde sigmaTilde S
  let f : ℝ → ℝ := fun x ↦ x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) - 1
  have hf_cont : Continuous f := witchRootPoly_cont muTilde sigmaTilde
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := exists_mem_Ioo_of_neg_pos (by norm_num : (0 : ℝ) < 1 / 2)
    hf_cont (by dsimp [f, muTilde, sigmaTilde]; norm_num)
    (by dsimp [f, muTilde, sigmaTilde]; norm_num)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := exists_mem_Ioo_of_pos_neg (by norm_num : (1 / 2 : ℝ) < 17 / 20)
    hf_cont (by dsimp [f, muTilde, sigmaTilde]; norm_num)
    (by dsimp [f, muTilde, sigmaTilde]; norm_num)
  obtain ⟨x₃, hx₃, hx₃_eq⟩ := exists_mem_Ioo_of_neg_pos (by norm_num : (17 / 20 : ℝ) < 1)
    hf_cont (by dsimp [f, muTilde, sigmaTilde]; norm_num)
    (by dsimp [f, muTilde, sigmaTilde]; norm_num)
  obtain ⟨hfin, hsub_Ioo, _, _, _, _, hle3, _⟩ := witchRoots_count_of_one_lt_abs
    (by norm_num : (0 : ℝ) < muTilde) (by norm_num : 1 < |(41 / 40 : ℝ)|)
  have hge3 := ncard_ge_three_of_lt hfin (hx₁.2.trans hx₂.1) (hx₂.2.trans hx₃.1)
    (sub_eq_zero.mp hx₁_eq) (sub_eq_zero.mp hx₂_eq) (sub_eq_zero.mp hx₃_eq)
  exact ⟨by norm_num, by dsimp [sigmaTilde]; norm_num, hsub_Ioo, le_antisymm hle3 hge3⟩

/-- For `μ̃ > 0` and `|σ̃| ≤ 1`, `stuartLandauFreqPlanarField μ̃ σ̃` has a unique equilibrium `p`
with `1 ≤ p.1^2 + p.2^2`, and this equilibrium satisfies `det J(p) > 0`, `tr J(p) < 0`, and
`ODE.IsLocallyAsymptoticallyStable`. -/
theorem stuartLandauFreq_unique_large_eq_stable {muTilde sigmaTilde : ℝ} (hmu : 0 < muTilde)
    (hsigma : |sigmaTilde| ≤ 1) :
    (∃! p : ℝ × ℝ, 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧
      stuartLandauFreqPlanarField muTilde sigmaTilde p = 0) ∧
    ∀ p : ℝ × ℝ, 1 ≤ p.1 ^ 2 + p.2 ^ 2 →
      stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 →
      0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det ∧
        (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 ∧
        IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p := by
  obtain ⟨x₀, ⟨hx₀_ge, hx₀_eq⟩, hx₀_uniq⟩ := witchRoot_existsUnique_Ici_one hmu hsigma
  obtain ⟨hp₀_eq, hp₀_norm⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse hx₀_eq
  refine ⟨⟨stuartLandauFreqEqParam muTilde sigmaTilde x₀, ⟨by rw [hp₀_norm]; exact hx₀_ge, hp₀_eq⟩,
    ?_⟩, ?_⟩
  · rintro q ⟨hq_norm, hq_eq⟩
    obtain ⟨hqD, hq_param⟩ :=
      (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde q).mp hq_eq
    have hqx : q.1 ^ 2 + q.2 ^ 2 = x₀ := hx₀_uniq (q.1 ^ 2 + q.2 ^ 2) ⟨hq_norm, hqD⟩
    rwa [hqx] at hq_param
  · intro p hp_norm hp_eq
    have hx_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by linarith
    have hdet : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det := by
      rw [stuartLandauFreqJacobian_det_on_eq hp_eq]
      refine div_pos ?_ hx_pos
      have hnonpos : 2 * muTilde ^ 2 * (p.1 ^ 2 + p.2 ^ 2) ^ 2 * (1 - (p.1 ^ 2 + p.2 ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    have htr : (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 := by
      rw [stuartLandauFreqJacobian_trace]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    exact ⟨hdet, htr,
      isLocallyAsymptoticallyStable_stuartLandauFreq_of_det_pos_trace_neg hp_eq hdet htr⟩

end WitchOfAgnesiRoots

/-! ### 2. Zero-Detuning Blow-Up Rate and Amplitude Bounds (Remarks 1--3) -/

section ZeroDetuningAndAmplitudeBounds

/-- At `σ̃ = 0` (`μ̃ > 0`), any equilibrium `p` of `stuartLandauFreqPlanarField μ̃ 0` with `1 ≤
p.1^2 + p.2^2` is real (`p.2 = 0`, `p.1 < 0`, `1 < p.1^2`) and satisfies : `(p.1^2)^3 -
2*(p.1^2)^2 + p.1^2 = 1 / μ̃^2`. -/
theorem stuartLandauFreq_zero_sigma_large_eq_real {muTilde : ℝ} (hmu : 0 < muTilde)
    {p : ℝ × ℝ} (hp_norm : 1 ≤ p.1 ^ 2 + p.2 ^ 2)
    (hp_eq : stuartLandauFreqPlanarField muTilde 0 p = 0) :
    p.2 = 0 ∧ p.1 < 0 ∧ 1 < p.1 ^ 2 ∧
      (p.1 ^ 2) ^ 3 - 2 * (p.1 ^ 2) ^ 2 + p.1 ^ 2 = 1 / muTilde ^ 2 := by
  obtain ⟨hx_eq, hp_param⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde 0 p).mp hp_eq
  have hp2 : p.2 = 0 := by simpa [stuartLandauFreqEqParam_snd] using congrArg Prod.snd hp_param
  have hx_eq' : p.1 ^ 2 * (muTilde ^ 2 * (1 - p.1 ^ 2) ^ 2) = 1 := by simpa [hp2] using hx_eq
  have hx_ne1 : p.1 ^ 2 ≠ 1 := fun h1 ↦ by rw [h1] at hx_eq'; norm_num at hx_eq'
  have hx_gt1 : 1 < p.1 ^ 2 :=
    lt_of_le_of_ne (by rw [hp2] at hp_norm; linarith) hx_ne1.symm
  have hp1 : p.1 = muTilde * (1 - p.1 ^ 2) / (muTilde ^ 2 * (1 - p.1 ^ 2) ^ 2) := by
    simpa [stuartLandauFreqEqParam_fst, hp2] using congrArg Prod.fst hp_param
  have hp1_neg : p.1 < 0 := by
    rw [hp1]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hmu (by linarith))
      (mul_pos (sq_pos_of_pos hmu) (sq_pos_of_ne_zero (by linarith)))
  have hasymp : (p.1 ^ 2) ^ 3 - 2 * (p.1 ^ 2) ^ 2 + p.1 ^ 2 = 1 / muTilde ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hmu.ne')]; linear_combination hx_eq'
  exact ⟨hp2, hp1_neg, hx_gt1, hasymp⟩

/-- Existence of a global branch `μ̃ ↦ p μ̃` of `|v| ≥ 1` equilibria at `σ̃ = 0` for `μ̃ > 0`. -/
theorem exists_stuartLandauFreq_zero_sigma_large_branch :
    ∃ p : ℝ → ℝ × ℝ, ∀ muTilde : ℝ, 0 < muTilde →
      1 ≤ (p muTilde).1 ^ 2 + (p muTilde).2 ^ 2 ∧
      stuartLandauFreqPlanarField muTilde 0 (p muTilde) = 0 := by
  classical
  have hex : ∀ muTilde : ℝ, 0 < muTilde →
      ∃ q : ℝ × ℝ, 1 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ stuartLandauFreqPlanarField muTilde 0 q = 0 :=
    fun muTilde hmu ↦
      let ⟨q, hq, _⟩ := (stuartLandauFreq_unique_large_eq_stable hmu (by norm_num)).1
      ⟨q, hq⟩
  refine ⟨fun muTilde ↦ if h : 0 < muTilde then Classical.choose (hex muTilde h) else (0, 0),
    fun muTilde hmu ↦ ?_⟩
  dsimp only
  split_ifs
  exact Classical.choose_spec (hex muTilde hmu)

/-- Blow-up rate of `|v|` as `μ̃ → 0⁺` at `σ̃ = 0`: for any branch `μ̃ ↦ p μ̃` of `|v| ≥ 1`
equilibria, `Real.sqrt ((p μ̃).1^2 + (p μ̃).2^2) / μ̃ ^ (-1/3 : ℝ) → 1`. -/
theorem tendsto_stuartLandauFreq_zero_sigma_blowup {p : ℝ → ℝ × ℝ}
    (hp : ∀ᶠ muTilde in 𝓝[>] (0 : ℝ),
      1 ≤ (p muTilde).1 ^ 2 + (p muTilde).2 ^ 2 ∧
      stuartLandauFreqPlanarField muTilde 0 (p muTilde) = 0) :
    Tendsto (fun muTilde : ℝ ↦
        Real.sqrt ((p muTilde).1 ^ 2 + (p muTilde).2 ^ 2) / muTilde ^ (-1 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let x : ℝ → ℝ := fun muTilde ↦ (p muTilde).1 ^ 2 + (p muTilde).2 ^ 2
  have hev_eq : ∀ᶠ muTilde in 𝓝[>] (0 : ℝ),
      0 < muTilde ∧ 1 < x muTilde ∧
      muTilde ^ 2 * x muTilde * (x muTilde - 1) ^ 2 = 1 := by
    filter_upwards [self_mem_nhdsWithin, hp] with muTilde (hmu : 0 < muTilde) ⟨hp_norm, hp_eq⟩
    obtain ⟨hp2, _, hx1, hasymp⟩ := stuartLandauFreq_zero_sigma_large_eq_real hmu hp_norm hp_eq
    have hx_eq : x muTilde = (p muTilde).1 ^ 2 := by simp [x, hp2]
    refine ⟨hmu, hx_eq.symm ▸ hx1, ?_⟩
    rw [hx_eq]
    have hmul := congrArg (· * muTilde ^ 2) hasymp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hmu.ne')] at hmul
    linear_combination hmul
  have hinv_zero : Tendsto (fun muTilde : ℝ ↦ 1 / x muTilde) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hmu2_tend : Tendsto (fun muTilde : ℝ ↦ muTilde ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : ContinuousAt (fun r : ℝ ↦ r ^ 2) 0).tendsto.mono_left
        nhdsWithin_le_nhds)
    filter_upwards [hev_eq, hmu2_tend.eventually (Iio_mem_nhds (pow_pos hε 3))] with
      muTilde ⟨hmu, hx1, heq⟩ hmu2
    have hx_pos : 0 < x muTilde := zero_lt_one.trans hx1
    have hlt_x3 : x muTilde * (x muTilde - 1) ^ 2 < x muTilde ^ 3 := by
      have hsq : (x muTilde - 1) ^ 2 < x muTilde ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      nlinarith
    have h1_lt : 1 < muTilde ^ 2 * x muTilde ^ 3 := by
      calc (1 : ℝ) = muTilde ^ 2 * (x muTilde * (x muTilde - 1) ^ 2) := by linear_combination -heq
        _ < muTilde ^ 2 * x muTilde ^ 3 := mul_lt_mul_of_pos_left hlt_x3 (sq_pos_of_pos hmu)
    have hcube : (1 / x muTilde) ^ 3 < muTilde ^ 2 := by
      rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (pow_pos hx_pos 3)]
      exact h1_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hx_pos)]
    exact lt_of_pow_lt_pow_left₀ 3 hε.le (hcube.trans hmu2)
  have hu3 : Tendsto (fun muTilde : ℝ ↦ (muTilde ^ (2 / 3 : ℝ) * x muTilde) ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlim : Tendsto (fun muTilde : ℝ ↦ ((1 - 1 / x muTilde) ^ 2)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_zero).pow 2).inv₀ (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [hev_eq] with muTilde ⟨hmu, hx1, heq⟩
    have hx_ne : x muTilde ≠ 0 := (zero_lt_one.trans hx1).ne'
    have hxm1_ne : 1 - 1 / x muTilde ≠ 0 :=
      sub_ne_zero.mpr ((div_lt_one (zero_lt_one.trans hx1)).mpr hx1).ne'
    have hpow2 : (muTilde ^ (2 / 3 : ℝ)) ^ 3 = muTilde ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmu.le]; norm_num
    have hprod : muTilde ^ 2 * x muTilde ^ 3 * (1 - 1 / x muTilde) ^ 2 = 1 := by
      calc muTilde ^ 2 * x muTilde ^ 3 * (1 - 1 / x muTilde) ^ 2
          = muTilde ^ 2 * x muTilde * (x muTilde * (1 - 1 / x muTilde)) ^ 2 := by ring
        _ = muTilde ^ 2 * x muTilde * (x muTilde - 1) ^ 2 := by field_simp [hx_ne]
        _ = 1 := heq
    rw [mul_pow, hpow2, inv_eq_iff_eq_inv, inv_eq_one_div, eq_div_iff (by positivity), mul_comm]
    exact hprod
  have hsqrt6 : Tendsto (fun r : ℝ ↦ r ^ (1 / 6 : ℝ)) (𝓝 1) (𝓝 1) := by
    simpa only [Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1 / 6) (Or.inl one_ne_zero)).tendsto
  refine (hsqrt6.comp hu3).congr' ?_
  filter_upwards [hev_eq] with muTilde ⟨hmu, hx1, _⟩
  have hu_nn : 0 ≤ muTilde ^ (2 / 3 : ℝ) * x muTilde :=
    mul_nonneg (Real.rpow_nonneg hmu.le _) (zero_lt_one.trans hx1).le
  have h16 : ((muTilde ^ (2 / 3 : ℝ) * x muTilde) ^ 3) ^ (1 / 6 : ℝ) =
      (muTilde ^ (2 / 3 : ℝ) * x muTilde) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_nn]; norm_num
  have hsqrt_eq : (muTilde ^ (2 / 3 : ℝ) * x muTilde) ^ (1 / 2 : ℝ) =
      Real.sqrt (x muTilde) / muTilde ^ (-1 / 3 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (Real.rpow_nonneg hmu.le _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hmu.le, show (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 by norm_num,
      show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg hmu.le, div_inv_eq_mul, mul_comm]
  dsimp only [Function.comp_def]
  rw [h16, hsqrt_eq]

/-- Exact equilibrium equivalence between the co-rotating complex ODE and the reduced planar ODE
under `v = u / √μ`, `μ̃ = μ / lam`, `σ̃ = σ / lam` (`μ > 0`, `lam ≠ 0`). -/
theorem stuartLandauFreqCoRotField_eq_zero_iff {μ lam : ℝ} (hμ : 0 < μ) (hlam : lam ≠ 0)
    (σ : ℝ) (u : ℂ) :
    stuartLandauFreqCoRotField μ σ lam u = 0 ↔
      stuartLandauFreqPlanarField (μ / lam) (σ / lam) (u.re / Real.sqrt μ, u.im / Real.sqrt μ) =
        0 := by
  let s : ℝ := Real.sqrt μ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ
  let v : ℂ := ((s⁻¹ : ℝ) : ℂ) * u
  have hv_re : v.re = u.re / s := by
    dsimp [v]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      div_eq_inv_mul]
  have hv_im : v.im = u.im / s := by
    dsimp [v]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      div_eq_inv_mul]
  have hu_eq : ((s : ℂ) * v) = u := by
    dsimp [v]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne',
      Complex.ofReal_one, one_mul]
  have hnorm : ‖u‖ ^ 2 = μ * ‖v‖ ^ 2 := by
    rw [← hu_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    simp [s, Real.sq_sqrt hμ.le]
  have hrel : stuartLandauFreqCoRotField μ σ lam u =
      ((s : ℂ) * (lam : ℂ)) * stuartLandauFreqReducedField (μ / lam) (σ / lam) v := by
    rw [stuartLandauFreqCoRotField_apply, stuartLandauFreqReducedField_apply, hnorm, ← hu_eq]
    simp only [s]; push_cast; field_simp [hlam]; ring
  have hslam_ne : (s : ℂ) * (lam : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') (Complex.ofReal_ne_zero.mpr hlam)
  rw [hrel, mul_eq_zero, or_iff_right hslam_ne]
  have hconj := stuartLandauFreqPlanarField_conj_equivRealProd (μ / lam) (σ / lam) v
  have hv_pair : Complex.equivRealProdCLM v = (u.re / Real.sqrt μ, u.im / Real.sqrt μ) := by
    ext <;> simp [Complex.equivRealProdCLM_apply, hv_re, hv_im, s]
  rw [hv_pair] at hconj
  exact ⟨fun h ↦ by rw [← hconj, h, map_zero],
    fun h ↦ Complex.equivRealProdCLM.injective (by rw [hconj, h, map_zero])⟩

private lemma norm_sq_div_mu_eq_planar_norm_sq {μ : ℝ} (hμ : 0 < μ) (u : ℂ) :
    (u.re / Real.sqrt μ) ^ 2 + (u.im / Real.sqrt μ) ^ 2 = ‖u‖ ^ 2 / μ := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  rw [Complex.sq_norm, Complex.normSq_apply, div_pow, div_pow, hsq]; ring

/-- Scaling blow-up in co-rotating coordinates `u = √μ v`: for fixed `lam > 0` and any branch `μ ↦
u μ` of `|u|^2 ≥ μ` equilibria at `σ = 0`, `‖u μ‖ / (lam ^ (1/3 : ℝ) * μ ^ (1/6 : ℝ)) → 1` as
`μ → 0⁺`. -/
theorem tendsto_stuartLandauFreq_coRot_zero_sigma_blowup {lam : ℝ} (hlam : 0 < lam)
    {u : ℝ → ℂ} (hu : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      μ ≤ ‖u μ‖ ^ 2 ∧ stuartLandauFreqCoRotField μ 0 lam (u μ) = 0) :
    Tendsto (fun μ : ℝ ↦ ‖u μ‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let p : ℝ → ℝ × ℝ := fun muTilde ↦
    ((u (lam * muTilde)).re / Real.sqrt (lam * muTilde),
     (u (lam * muTilde)).im / Real.sqrt (lam * muTilde))
  have hscale : Tendsto (fun muTilde : ℝ ↦ lam * muTilde) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((by fun_prop : ContinuousAt (fun r : ℝ ↦ lam * r) 0).tendsto.mono_left
        nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with muTilde (hmu : 0 < muTilde)
      exact mul_pos hlam hmu
  have hp : ∀ᶠ muTilde in 𝓝[>] (0 : ℝ),
      1 ≤ (p muTilde).1 ^ 2 + (p muTilde).2 ^ 2 ∧
      stuartLandauFreqPlanarField muTilde 0 (p muTilde) = 0 := by
    filter_upwards [self_mem_nhdsWithin, hscale.eventually hu] with muTilde (hmuT : 0 < muTilde)
      ⟨hnorm, hco⟩
    have hμ : 0 < lam * muTilde := mul_pos hlam hmuT
    have hco' := (stuartLandauFreqCoRotField_eq_zero_iff hμ hlam.ne' 0 (u (lam * muTilde))).mp hco
    rw [mul_div_cancel_left₀ muTilde hlam.ne', zero_div] at hco'
    have hp_norm : 1 ≤ (p muTilde).1 ^ 2 + (p muTilde).2 ^ 2 := by
      dsimp [p]; rw [norm_sq_div_mu_eq_planar_norm_sq hμ, le_div_iff₀ hμ, one_mul]; exact hnorm
    exact ⟨hp_norm, hco'⟩
  have hblow := tendsto_stuartLandauFreq_zero_sigma_blowup hp
  have hdiv_tend : Tendsto (fun μ : ℝ ↦ μ / lam) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((by fun_prop : ContinuousAt (fun r : ℝ ↦ r / lam) 0).tendsto.mono_left
        nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      exact div_pos hμ hlam
  refine (hblow.comp hdiv_tend).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  dsimp only [Function.comp_def, p]
  rw [mul_div_cancel₀ μ hlam.ne', norm_sq_div_mu_eq_planar_norm_sq hμ,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow,
    Real.div_rpow hμ.le hlam.le, show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring,
    Real.rpow_neg hμ.le, Real.rpow_neg hlam.le]
  have h13 : μ ^ (1 / 2 : ℝ) * (μ ^ (1 / 3 : ℝ))⁻¹ = μ ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_neg hμ.le, ← Real.rpow_add hμ]; norm_num
  have hμ12_ne : μ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  have hμ13_ne : μ ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  have hlam13_ne : lam ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  calc (‖u μ‖ / μ ^ (1 / 2 : ℝ)) / ((μ ^ (1 / 3 : ℝ))⁻¹ / (lam ^ (1 / 3 : ℝ))⁻¹)
      = ‖u μ‖ / (lam ^ (1 / 3 : ℝ) * (μ ^ (1 / 2 : ℝ) * (μ ^ (1 / 3 : ℝ))⁻¹)) := by
        field_simp [hμ12_ne, hμ13_ne, hlam13_ne]
    _ = ‖u μ‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ)) := by rw [h13]

/-- Scaling blow-up for rotating solutions `z₂(μ, t) = u(μ) * exp(i ω t)` of: `‖z₂ μ t‖ / (lam ^
(1/3 : ℝ) * μ ^ (1/6 : ℝ)) → 1` as `μ → 0⁺`. -/
theorem tendsto_stuartLandauFreq_full_zero_sigma_blowup {lam : ℝ} (hlam : 0 < lam)
    (ω t : ℝ) {u : ℝ → ℂ} {z₂ : ℝ → ℝ → ℂ}
    (hu : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      μ ≤ ‖u μ‖ ^ 2 ∧ stuartLandauFreqCoRotField μ 0 lam (u μ) = 0 ∧
      z₂ μ t = u μ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :
    Tendsto (fun μ : ℝ ↦ ‖z₂ μ t‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine (tendsto_stuartLandauFreq_coRot_zero_sigma_blowup hlam
    (hu.mono fun _ h ↦ ⟨h.1, h.2.1⟩)).congr' ?_
  filter_upwards [hu] with μ ⟨_, _, hz₂⟩
  rw [hz₂, norm_mul, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Amplification upper bound in reduced coordinates: if `σ̃ ≠ 0`, every equilibrium `p` of
`stuartLandauFreqPlanarField μ̃ σ̃` satisfies `p.1^2 + p.2^2 ≤ σ̃ ^ (-2 : ℤ)`. -/
theorem stuartLandauFreq_amp_sq_le_inv_sq {muTilde sigmaTilde : ℝ} (hsigma : sigmaTilde ≠ 0)
    {p : ℝ × ℝ} (heq : stuartLandauFreqPlanarField muTilde sigmaTilde p = 0) :
    p.1 ^ 2 + p.2 ^ 2 ≤ sigmaTilde ^ (-2 : ℤ) := by
  obtain ⟨hx_eq, _⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mp heq
  have hw : witchOfAgnesi muTilde sigmaTilde (p.1 ^ 2 + p.2 ^ 2) = p.1 ^ 2 + p.2 ^ 2 :=
    (witchOfAgnesi_eq_self_iff (Or.inr hsigma)).mpr hx_eq
  rw [← hw]
  exact (witchOfAgnesi_le_max hsigma (p.1 ^ 2 + p.2 ^ 2)).1

/-- Amplification upper bound in original coordinates: if `μ > 0`, `σ ≠ 0`, and `lam ≠ 0`, every
equilibrium `u` of `stuartLandauFreqCoRotField μ σ lam` satisfies `‖u‖^2 / μ ≤ (lam / σ)^2`. -/
theorem stuartLandauFreq_coRot_amp_sq_le {μ σ lam : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0)
    (hlam : lam ≠ 0) {u : ℂ} (heq : stuartLandauFreqCoRotField μ σ lam u = 0) :
    ‖u‖ ^ 2 / μ ≤ (lam / σ) ^ 2 := by
  have hle := stuartLandauFreq_amp_sq_le_inv_sq (div_ne_zero hσ hlam)
    ((stuartLandauFreqCoRotField_eq_zero_iff hμ hlam σ u).mp heq)
  rw [norm_sq_div_mu_eq_planar_norm_sq hμ] at hle
  simpa [div_pow, _root_.zpow_neg, inv_div] using hle

/-- Amplitude lower bound in reduced coordinates: if `μ̃ > 0` and `(stuartLandauFreqJacobian μ̃ σ̃
p.1 p.2).trace < 0`, then `1/2 < p.1^2 + p.2^2`, `1 / √2 < √(p.1^2 + p.2^2)`, and `1/2 <
√(p.1^2 + p.2^2)`. -/
theorem stuartLandauFreq_amp_lower_bound_of_trace_neg {muTilde : ℝ} (hmu : 0 < muTilde)
    (sigmaTilde : ℝ) (p : ℝ × ℝ)
    (htr : (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0) :
    1 / 2 < p.1 ^ 2 + p.2 ^ 2 ∧
      1 / Real.sqrt 2 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∧
      1 / 2 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  rw [stuartLandauFreqJacobian_trace] at htr
  have h12 : 1 - 2 * (p.1 ^ 2 + p.2 ^ 2) < 0 :=
    (mul_neg_iff.mp htr).elim (fun ⟨_, h⟩ ↦ h) (fun ⟨h, _⟩ ↦ absurd h (by linarith))
  have hx_gt : 1 / 2 < p.1 ^ 2 + p.2 ^ 2 := by linarith
  have hsqrt_gt : 1 / Real.sqrt 2 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) hx_gt
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hx_gt, hsqrt_gt,
    (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hsqrt2_lt).trans hsqrt_gt⟩

/-- Amplitude lower bound in original coordinates (`|z₂| / |z₁| = |u| / √μ > 1/√2 > 1/2`) when the
Jacobian trace is negative (`μ > 0`, `lam > 0`). -/
theorem stuartLandauFreq_coRot_amp_lower_bound_of_trace_neg {μ lam : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) (σ : ℝ) (u : ℂ)
    (htr : (stuartLandauFreqJacobian (μ / lam) (σ / lam)
      (u.re / Real.sqrt μ) (u.im / Real.sqrt μ)).trace < 0) :
    1 / Real.sqrt 2 < ‖u‖ / Real.sqrt μ ∧ 1 / 2 < ‖u‖ / Real.sqrt μ := by
  have h := stuartLandauFreq_amp_lower_bound_of_trace_neg (div_pos hμ hlam) (σ / lam)
    (u.re / Real.sqrt μ, u.im / Real.sqrt μ) htr
  have hratio : Real.sqrt ((u.re / Real.sqrt μ) ^ 2 + (u.im / Real.sqrt μ) ^ 2) =
      ‖u‖ / Real.sqrt μ := by
    rw [norm_sq_div_mu_eq_planar_norm_sq hμ, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  rw [hratio] at h
  exact ⟨h.2.1, h.2.2⟩

end ZeroDetuningAndAmplitudeBounds

/-! ### 3. Bifurcation Cubic and Parametric Fold Curve Foundations -/

section BifurcationCubicAndFoldCurve

/-- Bifurcation cubic `x ↦ 2 x^2 (1 - x)` appearing in `\eqref{eq:mucond}` and
`\eqref{eq:mucond1}`. -/
def stuartLandauFreqCritCubic (x : ℝ) : ℝ := 2 * x ^ 2 * (1 - x)

theorem stuartLandauFreqCritCubic_def (x : ℝ) :
    stuartLandauFreqCritCubic x = 2 * x ^ 2 * (1 - x) := rfl

/-- Parametric fold-curve coordinate `σ̃(x) = √((3x - 1) / (2 x^2))`. -/
noncomputable def stuartLandauFreqCritSigma (x : ℝ) : ℝ :=
  Real.sqrt ((3 * x - 1) / (2 * x ^ 2))

theorem stuartLandauFreqCritSigma_def (x : ℝ) :
    stuartLandauFreqCritSigma x = Real.sqrt ((3 * x - 1) / (2 * x ^ 2)) := rfl

/-- Parametric fold-curve coordinate `μ̃(x) = 1 / (x √(2(1 - x)))`. -/
noncomputable def stuartLandauFreqCritMu (x : ℝ) : ℝ :=
  1 / (x * Real.sqrt (2 * (1 - x)))

theorem stuartLandauFreqCritMu_def (x : ℝ) :
    stuartLandauFreqCritMu x = 1 / (x * Real.sqrt (2 * (1 - x))) := rfl

private lemma hasDerivAt_stuartLandauFreqCritCubic (x : ℝ) :
    HasDerivAt stuartLandauFreqCritCubic (2 * x * (2 - 3 * x)) x := by
  have hfun : stuartLandauFreqCritCubic = fun t : ℝ ↦ 2 * t ^ 2 - 2 * t ^ 3 := by
    ext t; rw [stuartLandauFreqCritCubic_def]; ring
  rw [hfun]
  exact (((hasDerivAt_pow 2 x).const_mul 2).sub ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv
    (by push_cast; ring)

private lemma stuartLandauFreqCritCubic_cont : Continuous stuartLandauFreqCritCubic := by
  simp only [show stuartLandauFreqCritCubic = fun x : ℝ ↦ 2 * x ^ 2 * (1 - x) from
    funext stuartLandauFreqCritCubic_def]
  fun_prop

/-- `stuartLandauFreqCritCubic` is strictly increasing on `[0, 2/3]`. -/
theorem stuartLandauFreqCritCubic_strictMonoOn :
    StrictMonoOn stuartLandauFreqCritCubic (Icc 0 (2 / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (2 / 3))
    stuartLandauFreqCritCubic_cont.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_stuartLandauFreqCritCubic x).deriv]
  exact mul_pos (mul_pos two_pos hx.1) (by linarith [hx.2])

/-- `stuartLandauFreqCritCubic` is strictly decreasing on `[2/3, 1]`. -/
theorem stuartLandauFreqCritCubic_strictAntiOn :
    StrictAntiOn stuartLandauFreqCritCubic (Icc (2 / 3) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (2 / 3) 1)
    stuartLandauFreqCritCubic_cont.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_stuartLandauFreqCritCubic x).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos two_pos (by linarith [hx.1])) (by linarith [hx.1])

/-- `stuartLandauFreqCritCubic` attains its global maximum `8/27` on `[0, 1]` uniquely at `x =
2/3`. -/
theorem stuartLandauFreqCritCubic_le_max :
    stuartLandauFreqCritCubic (2 / 3) = 8 / 27 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, stuartLandauFreqCritCubic x ≤ 8 / 27 ∧
        (stuartLandauFreqCritCubic x = 8 / 27 ↔ x = 2 / 3) := by
  refine ⟨by rw [stuartLandauFreqCritCubic_def]; norm_num, fun x hx ↦ ?_⟩
  have hid : 8 / 27 - stuartLandauFreqCritCubic x = 2 * (x - 2 / 3) ^ 2 * (x + 1 / 3) := by
    rw [stuartLandauFreqCritCubic_def]; ring
  have hpos : 0 < x + 1 / 3 := by linarith [hx.1]
  refine ⟨by nlinarith [sq_nonneg (x - 2 / 3)], ?_⟩
  rw [eq_comm, ← sub_eq_zero, hid, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h2 | hsq) | hsum)
    · norm_num at h2
    · linarith [sq_eq_zero_iff.mp hsq]
    · linarith
  · rintro rfl; left; right; norm_num

private lemma inv_critMu_tip_sq :
    1 / (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) ^ 2 = (8 : ℝ) / 27 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp; rw [h2, h3]; norm_num

/-- When `0 < μ̃ < 3√3 / (2√2)`, `2 x^2 (1 - x) < μ̃⁻²` holds everywhere on `(0, 1)`. -/
theorem stuartLandauFreqCritCubic_lt_of_lt_critMu {muTilde : ℝ} (hmu : 0 < muTilde)
    (hlt : muTilde < 3 * Real.sqrt 3 / (2 * Real.sqrt 2)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, stuartLandauFreqCritCubic x < 1 / muTilde ^ 2 := by
  intro x hx
  have hmax := (stuartLandauFreqCritCubic_le_max.2 x (Ioo_subset_Icc_self hx)).1
  have hinv : 8 / 27 < 1 / muTilde ^ 2 := by
    rw [← inv_critMu_tip_sq]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos hmu) (sq_lt_sq₀ hmu.le (by positivity) |>.mpr hlt)
  linarith

/-- When `μ̃ = 3√3 / (2√2)`, `x = 2/3` is the unique solution of `2 x^2 (1 - x) = μ̃⁻²` in `(0,
1)`. -/
theorem stuartLandauFreqCritCubic_unique_of_eq_critMu {muTilde : ℝ}
    (heq : muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2)) :
    (∀ x ∈ Ioo (0 : ℝ) 1, stuartLandauFreqCritCubic x = 1 / muTilde ^ 2 ↔ x = 2 / 3) ∧
      ∃! x : ℝ, x ∈ Ioo (0 : ℝ) 1 ∧ stuartLandauFreqCritCubic x = 1 / muTilde ^ 2 := by
  rw [heq, inv_critMu_tip_sq]
  have hiff : ∀ x ∈ Ioo (0 : ℝ) 1, stuartLandauFreqCritCubic x = 8 / 27 ↔ x = 2 / 3 :=
    fun x hx ↦ (stuartLandauFreqCritCubic_le_max.2 x (Ioo_subset_Icc_self hx)).2
  exact ⟨hiff, 2 / 3, ⟨⟨by norm_num, by norm_num⟩, (hiff _ ⟨by norm_num, by norm_num⟩).mpr rfl⟩,
    fun x ⟨hx_mem, hx_eq⟩ ↦ (hiff x hx_mem).mp hx_eq⟩

/-- When `3√3 / (2√2) < μ̃`, `2 x^2 (1 - x) = μ̃⁻²` has exactly two roots `0 < x₁ < 2/3 < x₂ < 1`
in `(0, 1)`, and `x₁ < x ∧ x < x₂ ↔ μ̃⁻² < 2 x^2 (1 - x)` on `(0, 1)`. -/
theorem stuartLandauFreqCritCubic_two_roots_of_gt_critMu {muTilde : ℝ}
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < 2 / 3 ∧ 2 / 3 < x₂ ∧ x₂ < 1 ∧
      stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2 ∧
      stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, stuartLandauFreqCritCubic x = 1 / muTilde ^ 2 ↔ x = x₁ ∨ x = x₂) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, (x₁ < x ∧ x < x₂) ↔ 1 / muTilde ^ 2 < stuartLandauFreqCritCubic x) := by
  have hmu_pos : 0 < muTilde := lt_trans (by positivity) hgt
  have hinv_pos : 0 < 1 / muTilde ^ 2 := one_div_pos.mpr (sq_pos_of_pos hmu_pos)
  have hinv_lt : 1 / muTilde ^ 2 < 8 / 27 := by
    rw [← inv_critMu_tip_sq]
    exact one_div_lt_one_div_of_lt (by positivity) (sq_lt_sq₀ (by positivity) hmu_pos.le |>.mpr hgt)
  have h0 : stuartLandauFreqCritCubic 0 = 0 := by rw [stuartLandauFreqCritCubic_def]; norm_num
  have h1 : stuartLandauFreqCritCubic 1 = 0 := by rw [stuartLandauFreqCritCubic_def]; norm_num
  have h23 : stuartLandauFreqCritCubic (2 / 3) = 8 / 27 := stuartLandauFreqCritCubic_le_max.1
  let g : ℝ → ℝ := fun x ↦ stuartLandauFreqCritCubic x - 1 / muTilde ^ 2
  have hg_cont : Continuous g := stuartLandauFreqCritCubic_cont.sub continuous_const
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := exists_mem_Ioo_of_neg_pos (by norm_num : (0 : ℝ) < 2 / 3)
    hg_cont (by dsimp [g]; linarith) (by dsimp [g]; linarith)
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := exists_mem_Ioo_of_pos_neg (by norm_num : (2 / 3 : ℝ) < 1)
    hg_cont (by dsimp [g]; linarith) (by dsimp [g]; linarith)
  have hx₁_val : stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2 := sub_eq_zero.mp hx₁_eq
  have hx₂_val : stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2 := sub_eq_zero.mp hx₂_eq
  have hmono := stuartLandauFreqCritCubic_strictMonoOn
  have hanti := stuartLandauFreqCritCubic_strictAntiOn
  refine ⟨x₁, x₂, hx₁_mem.1, hx₁_mem.2, hx₂_mem.1, hx₂_mem.2, hx₁_val, hx₂_val, ?_, ?_⟩
  · intro x hx
    constructor
    · intro hxeq
      rcases le_or_gt x (2 / 3) with hx_le | hx_gt
      · left; exact hmono.injOn ⟨hx.1.le, hx_le⟩ ⟨hx₁_mem.1.le, hx₁_mem.2.le⟩
          (hxeq.trans hx₁_val.symm)
      · right; exact hanti.injOn ⟨hx_gt.le, hx.2.le⟩ ⟨hx₂_mem.1.le, hx₂_mem.2.le⟩
          (hxeq.trans hx₂_val.symm)
    · rintro (rfl | rfl) <;> assumption
  · intro x hx
    rcases le_or_gt x (2 / 3) with hx_le | hx_gt
    · rw [← hx₁_val]
      constructor
      · rintro ⟨hx1, _⟩; exact hmono ⟨hx₁_mem.1.le, hx₁_mem.2.le⟩ ⟨hx.1.le, hx_le⟩ hx1
      · intro hlt
        refine ⟨?_, hx_le.trans_lt hx₂_mem.1⟩
        by_contra hle
        exact hlt.not_ge
          (hmono.monotoneOn ⟨hx.1.le, hx_le⟩ ⟨hx₁_mem.1.le, hx₁_mem.2.le⟩ (not_lt.mp hle))
    · rw [← hx₂_val]
      constructor
      · rintro ⟨_, hx2⟩; exact hanti ⟨hx_gt.le, hx.2.le⟩ ⟨hx₂_mem.1.le, hx₂_mem.2.le⟩ hx2
      · intro hlt
        refine ⟨hx₁_mem.2.trans hx_gt, ?_⟩
        by_contra hle
        exact hlt.not_ge
          (hanti.antitoneOn ⟨hx₂_mem.1.le, hx₂_mem.2.le⟩ ⟨hx_gt.le, hx.2.le⟩ (not_lt.mp hle))

private lemma critCubic_mono_cmp_left {x c muTilde : ℝ} (hmu : 0 < muTilde)
    (hx : x ∈ Ioo (0 : ℝ) (2 / 3)) (hc : c ∈ Ioo (0 : ℝ) (2 / 3))
    (hx_eq : stuartLandauFreqCritCubic x = 1 / muTilde ^ 2)
    (M : ℝ) (hM_pos : 0 < M) (hMc : stuartLandauFreqCritCubic c = 1 / M ^ 2) :
    (x < c ↔ M < muTilde) ∧ (x = c ↔ muTilde = M) ∧ (c < x ↔ muTilde < M) := by
  have hmono := stuartLandauFreqCritCubic_strictMonoOn
  have hx_mem : x ∈ Icc (0 : ℝ) (2 / 3) := Ioo_subset_Icc_self hx
  have hc_mem : c ∈ Icc (0 : ℝ) (2 / 3) := Ioo_subset_Icc_self hc
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmono.lt_iff_lt hx_mem hc_mem, hx_eq, hMc,
      one_div_lt_one_div (sq_pos_of_pos hmu) (sq_pos_of_pos hM_pos), sq_lt_sq₀ hM_pos.le hmu.le]
  · constructor
    · rintro rfl
      exact (sq_eq_sq₀ hmu.le hM_pos.le).mp (by simpa using congrArg (·⁻¹) (hx_eq.symm.trans hMc))
    · rintro rfl; exact hmono.injOn hx_mem hc_mem (hx_eq.trans hMc.symm)
  · rw [← hmono.lt_iff_lt hc_mem hx_mem, hx_eq, hMc,
      one_div_lt_one_div (sq_pos_of_pos hM_pos) (sq_pos_of_pos hmu), sq_lt_sq₀ hmu.le hM_pos.le]

/-- Boundary comparisons of the smaller root `x₁ ∈ (0, 2/3)` of `2 x^2 (1 - x) = μ̃⁻²` against
`1/3` (`μ̃` vs `3√3/2`) and `1/2` (`μ̃` vs `2`). -/
theorem stuartLandauFreqCritCubic_root_one_comparisons {x₁ muTilde : ℝ} (hmu : 0 < muTilde)
    (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 / 3)) (hx₁_eq : stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2) :
    ((x₁ < 1 / 3 ↔ 3 * Real.sqrt 3 / 2 < muTilde) ∧
      (x₁ = 1 / 3 ↔ muTilde = 3 * Real.sqrt 3 / 2) ∧
      (1 / 3 < x₁ ↔ muTilde < 3 * Real.sqrt 3 / 2)) ∧
    ((x₁ < 1 / 2 ↔ 2 < muTilde) ∧ (x₁ = 1 / 2 ↔ muTilde = 2) ∧ (1 / 2 < x₁ ↔ muTilde < 2)) := by
  have hc1 : stuartLandauFreqCritCubic (1 / 3) = 1 / (3 * Real.sqrt 3 / 2) ^ 2 := by
    rw [stuartLandauFreqCritCubic_def]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc 2 * (1 / 3 : ℝ) ^ 2 * (1 - 1 / 3) = 4 / 27 := by norm_num
      _ = 1 / (3 * Real.sqrt 3 / 2) ^ 2 := by rw [div_pow, mul_pow, h3]; norm_num
  have hc2 : stuartLandauFreqCritCubic (1 / 2) = 1 / (2 : ℝ) ^ 2 := by
    rw [stuartLandauFreqCritCubic_def]; norm_num
  exact ⟨critCubic_mono_cmp_left hmu hx₁ ⟨by norm_num, by norm_num⟩ hx₁_eq
      (3 * Real.sqrt 3 / 2) (by positivity) hc1,
    critCubic_mono_cmp_left hmu hx₁ ⟨by norm_num, by norm_num⟩ hx₁_eq 2 (by norm_num) hc2⟩

/-- Boundary comparison of the larger root `x₂ ∈ (2/3, 1)` of `2 x^2 (1 - x) = μ̃⁻²` against `3/4`
(`μ̃` vs `4√2/3`). -/
theorem stuartLandauFreqCritCubic_root_two_comparisons {x₂ muTilde : ℝ} (hmu : 0 < muTilde)
    (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1) (hx₂_eq : stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2) :
    (3 / 4 < x₂ ↔ 4 * Real.sqrt 2 / 3 < muTilde) ∧
      (x₂ = 3 / 4 ↔ muTilde = 4 * Real.sqrt 2 / 3) ∧
      (x₂ < 3 / 4 ↔ muTilde < 4 * Real.sqrt 2 / 3) := by
  have hanti := stuartLandauFreqCritCubic_strictAntiOn
  have hc : stuartLandauFreqCritCubic (3 / 4) = 1 / (4 * Real.sqrt 2 / 3) ^ 2 := by
    rw [stuartLandauFreqCritCubic_def]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc 2 * (3 / 4 : ℝ) ^ 2 * (1 - 3 / 4) = 9 / 32 := by norm_num
      _ = 1 / (4 * Real.sqrt 2 / 3) ^ 2 := by rw [div_pow, mul_pow, h2]; norm_num
  let M : ℝ := 4 * Real.sqrt 2 / 3
  have hM_pos : 0 < M := by positivity
  have hx₂_mem : x₂ ∈ Icc (2 / 3 : ℝ) 1 := Ioo_subset_Icc_self hx₂
  have hc_mem : (3 / 4 : ℝ) ∈ Icc (2 / 3 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hanti.lt_iff_gt hx₂_mem hc_mem, hx₂_eq, hc,
      one_div_lt_one_div (sq_pos_of_pos hmu) (sq_pos_of_pos hM_pos), sq_lt_sq₀ hM_pos.le hmu.le]
  · constructor
    · rintro rfl
      exact (sq_eq_sq₀ hmu.le hM_pos.le).mp (by simpa using congrArg (·⁻¹) (hx₂_eq.symm.trans hc))
    · rintro rfl; exact hanti.injOn hx₂_mem hc_mem (hx₂_eq.trans hc.symm)
  · rw [← hanti.lt_iff_gt hc_mem hx₂_mem, hx₂_eq, hc,
      one_div_lt_one_div (sq_pos_of_pos hM_pos) (sq_pos_of_pos hmu), sq_lt_sq₀ hmu.le hM_pos.le]

/-- Exact values of `(critSigma, critMu)` at `x = 1/3`: `(0, 3√3 / 2)`. -/
theorem stuartLandauFreqCritCurve_at_one_third :
    stuartLandauFreqCritSigma (1 / 3) = 0 ∧
      stuartLandauFreqCritMu (1 / 3) = 3 * Real.sqrt 3 / 2 := by
  rw [stuartLandauFreqCritSigma_def, stuartLandauFreqCritMu_def]
  refine ⟨by norm_num, ?_⟩
  have h : Real.sqrt (2 * (1 - 1 / 3 : ℝ)) = 2 / Real.sqrt 3 := by
    rw [show (2 : ℝ) * (1 - 1 / 3) = 4 / 3 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

/-- Exact values of `(critSigma, critMu)` at `x = 1/2`: `(1, 2)`. -/
theorem stuartLandauFreqCritCurve_at_one_half :
    stuartLandauFreqCritSigma (1 / 2) = 1 ∧ stuartLandauFreqCritMu (1 / 2) = 2 := by
  rw [stuartLandauFreqCritSigma_def, stuartLandauFreqCritMu_def]
  constructor <;> norm_num

/-- Exact values of `(critSigma, critMu)` at `x = 2/3`: `(3 / (2√2), 3√3 / (2√2))`. -/
theorem stuartLandauFreqCritCurve_at_two_thirds :
    stuartLandauFreqCritSigma (2 / 3) = 3 / (2 * Real.sqrt 2) ∧
      stuartLandauFreqCritMu (2 / 3) = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) := by
  rw [stuartLandauFreqCritSigma_def, stuartLandauFreqCritMu_def]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [show (3 * (2 / 3 : ℝ) - 1) / (2 * (2 / 3) ^ 2) = 9 / 8 by norm_num,
      Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [show (2 : ℝ) * (1 - 2 / 3) = 2 / 3 by norm_num, Real.sqrt_div (by norm_num)]
    field_simp [hs2.ne', hs3.ne']

/-- Exact values of `(critSigma, critMu)` at `x = 3/4`: `(√10 / 3, 4√2 / 3)`. -/
theorem stuartLandauFreqCritCurve_at_three_fourths :
    stuartLandauFreqCritSigma (3 / 4) = Real.sqrt 10 / 3 ∧
      stuartLandauFreqCritMu (3 / 4) = 4 * Real.sqrt 2 / 3 := by
  rw [stuartLandauFreqCritSigma_def, stuartLandauFreqCritMu_def]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [show (3 * (3 / 4 : ℝ) - 1) / (2 * (3 / 4) ^ 2) = 10 / 9 by norm_num,
      Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [show (2 : ℝ) * (1 - 3 / 4) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_one]
    field_simp [hs2.ne']

private lemma critSigma_inside_diff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (3 * b - 1) / (2 * b ^ 2) - (3 * a - 1) / (2 * a ^ 2) =
      (b - a) * (1 - (3 * a - 1) * (3 * b - 1)) / (6 * a ^ 2 * b ^ 2) := by
  field_simp [ha, hb]; ring

/-- `stuartLandauFreqCritSigma` is strictly increasing on `[1/3, 2/3]`. -/
theorem stuartLandauFreqCritSigma_strictMonoOn :
    StrictMonoOn stuartLandauFreqCritSigma (Icc (1 / 3) (2 / 3)) := by
  intro a ha b hb hab
  rw [stuartLandauFreqCritSigma_def, stuartLandauFreqCritSigma_def]
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  have hga_nn : 0 ≤ (3 * a - 1) / (2 * a ^ 2) :=
    div_nonneg (by linarith [ha.1]) (by positivity)
  have hfac_pos : 0 < 1 - (3 * a - 1) * (3 * b - 1) := by
    have h1 : 0 ≤ 3 * a - 1 := by linarith [ha.1]
    have h2 : 3 * a - 1 < 1 := by linarith [hab, hb.2]
    have h3 : 0 < 3 * b - 1 := by linarith [ha.1, hab]
    have h4 : 3 * b - 1 ≤ 1 := by linarith [hb.2]
    nlinarith
  have hdiff_pos : 0 < (3 * b - 1) / (2 * b ^ 2) - (3 * a - 1) / (2 * a ^ 2) := by
    rw [critSigma_inside_diff ha_pos.ne' hb_pos.ne']
    exact div_pos (mul_pos (sub_pos.mpr hab) hfac_pos) (by positivity)
  exact Real.sqrt_lt_sqrt hga_nn (by linarith)

/-- `stuartLandauFreqCritSigma` is strictly decreasing on `[2/3, 1)`. -/
theorem stuartLandauFreqCritSigma_strictAntiOn :
    StrictAntiOn stuartLandauFreqCritSigma (Ico (2 / 3) 1) := by
  intro a ha b hb hab
  rw [stuartLandauFreqCritSigma_def, stuartLandauFreqCritSigma_def]
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  have hgb_nn : 0 ≤ (3 * b - 1) / (2 * b ^ 2) :=
    div_nonneg (by linarith [hb.1]) (by positivity)
  have hfac_neg : 1 - (3 * a - 1) * (3 * b - 1) < 0 := by
    have h1 : 1 ≤ 3 * a - 1 := by linarith [ha.1]
    have h2 : 1 < 3 * b - 1 := by linarith [ha.1, hab]
    nlinarith
  have hdiff_neg : (3 * b - 1) / (2 * b ^ 2) - (3 * a - 1) / (2 * a ^ 2) < 0 := by
    rw [critSigma_inside_diff ha_pos.ne' hb_pos.ne']
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hab) hfac_neg) (by positivity)
  exact Real.sqrt_lt_sqrt hgb_nn (by linarith)

/-- The fold-curve coordinate `stuartLandauFreqCritSigma` has derivative `0` at the cusp `x =
2/3`. -/
theorem hasDerivAt_stuartLandauFreqCritSigma_two_thirds :
    HasDerivAt stuartLandauFreqCritSigma 0 (2 / 3) := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 3 * x - 1) 3 (2 / 3) :=
    (((hasDerivAt_id (2 / 3 : ℝ)).const_mul 3).sub_const 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (2 * ((2 : ℕ) * (2 / 3 : ℝ) ^ 1)) (2 / 3) :=
    (hasDerivAt_pow 2 (2 / 3 : ℝ)).const_mul 2
  have hg : HasDerivAt (fun x : ℝ ↦ (3 * x - 1) / (2 * x ^ 2)) 0 (2 / 3) :=
    (hnum.div hden (by norm_num)).congr_deriv (by norm_num)
  have hfun : stuartLandauFreqCritSigma = fun x ↦ Real.sqrt ((3 * x - 1) / (2 * x ^ 2)) :=
    funext stuartLandauFreqCritSigma_def
  rw [hfun]
  simpa using hg.sqrt (by norm_num)

/-- As `x → 1⁻`, `stuartLandauFreqCritSigma x → 1`. -/
theorem tendsto_stuartLandauFreqCritSigma_nhdsLT_one :
    Tendsto stuartLandauFreqCritSigma (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hfun : stuartLandauFreqCritSigma = fun x ↦ Real.sqrt ((3 * x - 1) / (2 * x ^ 2)) :=
    funext stuartLandauFreqCritSigma_def
  have hcont : ContinuousAt stuartLandauFreqCritSigma 1 := by
    rw [hfun]
    exact Real.continuous_sqrt.continuousAt.comp
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  have hval : stuartLandauFreqCritSigma 1 = 1 := by rw [stuartLandauFreqCritSigma_def]; norm_num
  conv_rhs => rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma critMu_eq_inv_sqrt_critCubic {x : ℝ} (hx0 : 0 ≤ x) :
    stuartLandauFreqCritMu x = 1 / Real.sqrt (stuartLandauFreqCritCubic x) := by
  rw [stuartLandauFreqCritMu_def, stuartLandauFreqCritCubic_def]
  have hsqrt : x * Real.sqrt (2 * (1 - x)) = Real.sqrt (2 * x ^ 2 * (1 - x)) := by
    calc x * Real.sqrt (2 * (1 - x))
        = Real.sqrt (x ^ 2) * Real.sqrt (2 * (1 - x)) := by rw [Real.sqrt_sq hx0]
      _ = Real.sqrt (x ^ 2 * (2 * (1 - x))) := (Real.sqrt_mul (sq_nonneg x) _).symm
      _ = Real.sqrt (2 * x ^ 2 * (1 - x)) := by congr 1; ring
  rw [hsqrt]

private lemma critCubic_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < stuartLandauFreqCritCubic x := by
  rw [stuartLandauFreqCritCubic_def]
  exact mul_pos (mul_pos two_pos (sq_pos_of_pos hx0)) (sub_pos.mpr hx1)

/-- `stuartLandauFreqCritMu` is strictly decreasing on `[1/3, 2/3]`. -/
theorem stuartLandauFreqCritMu_strictAntiOn :
    StrictAntiOn stuartLandauFreqCritMu (Icc (1 / 3) (2 / 3)) := by
  intro a ha b hb hab
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  rw [critMu_eq_inv_sqrt_critCubic ha0.le, critMu_eq_inv_sqrt_critCubic hb0.le]
  have hfa_pos : 0 < Real.sqrt (stuartLandauFreqCritCubic a) :=
    Real.sqrt_pos.mpr (critCubic_pos_of_mem_Ioo ha0 (lt_of_le_of_lt ha.2 (by norm_num)))
  exact one_div_lt_one_div_of_lt hfa_pos (Real.sqrt_lt_sqrt
    (critCubic_pos_of_mem_Ioo ha0 (lt_of_le_of_lt ha.2 (by norm_num))).le
    (stuartLandauFreqCritCubic_strictMonoOn ⟨ha0.le, ha.2⟩ ⟨hb0.le, hb.2⟩ hab))

/-- `stuartLandauFreqCritMu` is strictly increasing on `[2/3, 1)`. -/
theorem stuartLandauFreqCritMu_strictMonoOn :
    StrictMonoOn stuartLandauFreqCritMu (Ico (2 / 3) 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  rw [critMu_eq_inv_sqrt_critCubic ha0.le, critMu_eq_inv_sqrt_critCubic hb0.le]
  have hfb_pos : 0 < Real.sqrt (stuartLandauFreqCritCubic b) :=
    Real.sqrt_pos.mpr (critCubic_pos_of_mem_Ioo hb0 hb.2)
  exact one_div_lt_one_div_of_lt hfb_pos (Real.sqrt_lt_sqrt
    (critCubic_pos_of_mem_Ioo hb0 hb.2).le
    (stuartLandauFreqCritCubic_strictAntiOn ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ hab))

/-- As `x → 1⁻`, `stuartLandauFreqCritMu x → +∞`. -/
theorem tendsto_stuartLandauFreqCritMu_nhdsLT_one :
    Tendsto stuartLandauFreqCritMu (𝓝[<] (1 : ℝ)) atTop := by
  let den : ℝ → ℝ := fun x ↦ x * Real.sqrt (2 * (1 - x))
  have hden_tend : Tendsto den (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous den := by dsimp [den]; fun_prop
      simpa [den] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x (hx1 : x < 1) hx0
      exact mul_pos hx0 (Real.sqrt_pos.mpr (by linarith))
  have hfun : stuartLandauFreqCritMu = den⁻¹ := funext fun x ↦ by
    rw [stuartLandauFreqCritMu_def, one_div]; rfl
  rw [hfun]
  exact hden_tend.inv_tendsto_nhdsGT_zero

private lemma critCurve_denom_eq {x sigmaTilde : ℝ} (hx0 : x ≠ 0) (hx1 : x < 1)
    (hs2 : sigmaTilde ^ 2 = (3 * x - 1) / (2 * x ^ 2)) :
    stuartLandauFreqCritMu x ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2 = 1 / x := by
  rw [stuartLandauFreqCritMu_def, div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith), hs2]
  field_simp [hx0, sub_ne_zero.mpr hx1.ne']; ring

private lemma critCurve_mu_sq {x : ℝ} (hx1 : x < 1) :
    stuartLandauFreqCritMu x ^ 2 = 1 / (2 * x ^ 2 * (1 - x)) := by
  rw [stuartLandauFreqCritMu_def, div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring

/-- Complete characterization of the tangency system for `μ̃ > 0`: `x = (μ̃^2 (1 - x)^2 + σ̃^2)⁻¹`
and `1 = 2 μ̃^2 (1 - x) / (μ̃^2 (1 - x)^2 + σ̃^2)^2` hold if and only if `x ∈ [1/3, 1)`, `μ̃ =
critMu x`, and `σ̃ = ±critSigma x`. -/
theorem stuartLandauFreqCritCurve_tangency_iff {muTilde sigmaTilde x : ℝ} (hmu : 0 < muTilde) :
    (x = 1 / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) ∧
      1 = 2 * muTilde ^ 2 * (1 - x) / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) ^ 2) ↔
      (x ∈ Ico (1 / 3 : ℝ) 1 ∧ muTilde = stuartLandauFreqCritMu x ∧
        (sigmaTilde = stuartLandauFreqCritSigma x ∨
          sigmaTilde = -stuartLandauFreqCritSigma x)) := by
  set D := muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2
  constructor
  · rintro ⟨h1, h2⟩
    have hD_ne : D ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, div_zero] at h2; norm_num at h2
    have hD_pos : 0 < D := lt_of_le_of_ne (by dsimp [D]; positivity) hD_ne.symm
    have hx_pos : 0 < x := by rw [h1]; exact one_div_pos.mpr hD_pos
    have hxD : x * D = 1 := by rw [h1, div_mul_cancel₀ _ hD_ne]
    have hD_eq : D = 1 / x := by rw [h1, one_div_one_div]
    have hmu_cond : 2 * muTilde ^ 2 * x ^ 2 * (1 - x) = 1 := by
      rw [hD_eq] at h2; field_simp [hx_pos.ne', pow_ne_zero 2 hx_pos.ne'] at h2; linarith
    have h1x_pos : 0 < 1 - x := by
      by_contra hle
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ 2 * muTilde ^ 2 * x ^ 2) (not_lt.mp hle)]
    have hmu_sq : muTilde ^ 2 = 1 / (2 * x ^ 2 * (1 - x)) := by
      field_simp [hx_pos.ne', h1x_pos.ne']; linarith
    have hmu_eq : muTilde = stuartLandauFreqCritMu x := by
      rw [stuartLandauFreqCritMu_def]
      refine (sq_eq_sq₀ hmu.le (by positivity)).mp ?_
      rw [hmu_sq, div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hs2 : sigmaTilde ^ 2 = (3 * x - 1) / (2 * x ^ 2) := by
      have hs' : sigmaTilde ^ 2 = 1 / x - muTilde ^ 2 * (1 - x) ^ 2 := by
        dsimp [D] at hD_eq; linarith
      rw [hs', hmu_sq]; field_simp [hx_pos.ne', h1x_pos.ne']; ring
    have hx_ge : 1 / 3 ≤ x := by
      have hnn : 0 ≤ (3 * x - 1) / (2 * x ^ 2) := hs2 ▸ sq_nonneg sigmaTilde
      by_contra hlt
      exact absurd hnn (not_le.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity)))
    have hs_pm : sigmaTilde = stuartLandauFreqCritSigma x ∨
        sigmaTilde = -stuartLandauFreqCritSigma x := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, stuartLandauFreqCritSigma_def,
        Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
      exact hs2
    exact ⟨⟨hx_ge, by linarith⟩, hmu_eq, hs_pm⟩
  · rintro ⟨⟨hx_ge, hx_lt1⟩, rfl, hs_pm⟩
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_ge
    have hs2 : sigmaTilde ^ 2 = (3 * x - 1) / (2 * x ^ 2) := by
      rcases hs_pm with rfl | rfl <;>
        simp only [even_two, Even.neg_pow, stuartLandauFreqCritSigma_def] <;>
        exact Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    change x = 1 / (stuartLandauFreqCritMu x ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) ∧
      1 = 2 * stuartLandauFreqCritMu x ^ 2 * (1 - x) /
        (stuartLandauFreqCritMu x ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) ^ 2
    rw [critCurve_denom_eq hx_pos.ne' hx_lt1 hs2, critCurve_mu_sq hx_lt1]
    refine ⟨by rw [one_div_one_div], ?_⟩
    field_simp [hx_pos.ne', (sub_pos.mpr hx_lt1).ne']

/-- Along `(±critSigma x, critMu x)` for `x ∈ [1/3, 1)`, `stuartLandauFreqEqParam μ̃ σ̃ x` is an
equilibrium of squared amplitude `x` solving with `det J = 0` and `tr J < 0 ↔ 1/2 < x`. -/
theorem stuartLandauFreqCritCurve_eq_det_zero_trace {x sigmaTilde : ℝ} (hx : x ∈ Ico (1 / 3 : ℝ) 1)
    (hs : sigmaTilde = stuartLandauFreqCritSigma x ∨
      sigmaTilde = -stuartLandauFreqCritSigma x) :
    let muTilde : ℝ := stuartLandauFreqCritMu x
    let p : ℝ × ℝ := stuartLandauFreqEqParam muTilde sigmaTilde x
    0 < muTilde ∧
      stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
      p.1 ^ 2 + p.2 ^ 2 = x ∧
      x = 1 / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) ∧
      1 = 2 * muTilde ^ 2 * (1 - x) / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) ^ 2 ∧
      (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det = 0 ∧
      ((stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 ↔ 1 / 2 < x) := by
  intro muTilde p
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hmu_pos : 0 < muTilde := by
    dsimp [muTilde]; rw [stuartLandauFreqCritMu_def]
    exact one_div_pos.mpr (mul_pos hx_pos (Real.sqrt_pos.mpr (by linarith)))
  obtain ⟨h1, h2⟩ := (stuartLandauFreqCritCurve_tangency_iff hmu_pos).mpr ⟨hx, rfl, hs⟩
  have hx_eq : x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1 := by
    have hD_pos : 0 < muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2 :=
      one_div_pos.mp (h1 ▸ hx_pos)
    rw [eq_comm]; exact (div_eq_iff hD_pos.ne').mp h1.symm
  obtain ⟨hp_eq, hp_norm⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse hx_eq
  have hdet : (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det = 0 := by
    rw [stuartLandauFreqJacobian_det_on_eq hp_eq, hp_norm, critCurve_mu_sq hx.2]
    have hnum : 1 - 2 * (1 / (2 * x ^ 2 * (1 - x))) * x ^ 2 * (1 - x) = 0 := by
      field_simp [hx_pos.ne', h1x_pos.ne']; ring
    rw [hnum, zero_div]
  have htr : (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 ↔ 1 / 2 < x := by
    rw [stuartLandauFreqJacobian_trace, hp_norm]
    exact ⟨fun hneg ↦ by
        have h12 := (mul_neg_iff.mp hneg).elim (fun ⟨_, h⟩ ↦ h)
          (fun ⟨h, _⟩ ↦ absurd h (by linarith))
        linarith,
      fun hgt ↦ mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
  exact ⟨hmu_pos, hp_eq, hp_norm, h1, h2, hdet, htr⟩

end BifurcationCubicAndFoldCurve

end Papers.arxiv_2602_12434

end
