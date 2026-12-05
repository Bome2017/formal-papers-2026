module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitris Bertsimas, Danique de Moor, Dick den Hertog, Federica Donnini, "Decision-Weighted Limit
Theorems: Less Conservative Robust Optimization", arXiv:2611.21944 (v2),
https://arxiv.org/abs/2611.21944v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2611_21944/README.md. -/

public import TauCeti.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Sign

/-!
# Dual-Norm Dominance of Decision-Weighted Uncertainty Sets

Formalization of Section 4 of
`sn-article-12pages.tex` (`arXiv:2611.21944v2`):
comparison of decision-weighted and unweighted limit-theorem uncertainty sets via
$\ell_p$--$\ell_{p^*}$ norm duality.

## Main declarations

- `Papers.arxiv_2611_21944.conjExp`,
  `Papers.arxiv_2611_21944.holderConjugate_ofReal_conjExp`:
  conjugate exponent $p^* = p / (p - 1)$ and `ENNReal.HolderConjugate` witness for $p > 1$.
- `Papers.arxiv_2611_21944.unweightedUncertaintySet`,
  `Papers.arxiv_2611_21944.weightedUncertaintySet`,
  `Papers.arxiv_2611_21944.isCompact_unweightedUncertaintySet`,
  `Papers.arxiv_2611_21944.unweightedUncertaintySet_nonempty`,
  `Papers.arxiv_2611_21944.weightedUncertaintySet_nonempty`:
  unweighted uncertainty set $\mathcal{U}_U^{(p)}$ and weighted dual-norm ball
  $\mathcal{U}_W^{(p)}$.
- `Papers.arxiv_2611_21944.isGreatest_dotProduct_weightedUncertaintySet`,
  `Papers.arxiv_2611_21944.sSup_dotProduct_weightedUncertaintySet`:
  exact dual-norm characterization $\max_{\bm a \in \mathcal{U}_W^{(p)}} \bm a^\top \bm x =
  \bm\mu^\top \bm x + C \lVert \bm D \bm x \rVert_p$.
- `Papers.arxiv_2611_21944.unweightedFeasibleRegion`,
  `Papers.arxiv_2611_21944.weightedFeasibleRegion`,
  `Papers.arxiv_2611_21944.mem_unweightedFeasibleRegion_iff_sSup_le`,
  `Papers.arxiv_2611_21944.mem_weightedFeasibleRegion_iff_forall`:
  robust feasible regions $\mathcal{F}_U^{(p)}$ and $\mathcal{F}_W^{(p)}$.
- `Papers.arxiv_2611_21944.weightedUncertaintySet_subset_unweightedUncertaintySet`,
  `Papers.arxiv_2611_21944.exists_unweighted_ge_weightedProtection`,
  `Papers.arxiv_2611_21944.weightedProtection_le_sSup_unweighted`:
  uncertainty-set and worst-case protection dominance.
- `Papers.arxiv_2611_21944.unweightedFeasibleRegion_subset_weightedFeasibleRegion`,
  `Papers.arxiv_2611_21944.sInf_weighted_le_sInf_unweighted`,
  `Papers.arxiv_2611_21944.sSup_unweighted_le_sSup_weighted`:
  feasible-region inclusion and optimal-value dominance for both minimization and maximization.
- `Papers.arxiv_2611_21944.exists_unweighted_not_mem_weighted_of_eta_lt`,
  `Papers.arxiv_2611_21944.isGreatest_dotProduct_single_unweighted_of_eta_lt`:
  sharpness of the individual-bound condition $\eta_j \ge C \sigma_j$.
- `Papers.arxiv_2611_21944.exampleOneVector`,
  `Papers.arxiv_2611_21944.exampleOneVector_mem_unweighted`,
  `Papers.arxiv_2611_21944.exampleOneVector_notMem_weighted`,
  `Papers.arxiv_2611_21944.exampleOne_isGreatest_unweighted`,
  `Papers.arxiv_2611_21944.exampleOne_decision_mem_weighted_not_unweighted`:
  strict-inclusion and compensation-mechanism example on $\mathbb{R}^3$.

## Source correspondence

`sn-article-12pages.tex` (`\label{sec:theoretical comparison}`,
`arXiv:2611.21944v2`):

- Lines 424--448: `conjExp`, `holderConjugate_ofReal_conjExp`, `unweightedUncertaintySet`,
  `weightedUncertaintySet`, `isGreatest_dotProduct_weightedUncertaintySet`,
  `sSup_dotProduct_weightedUncertaintySet`.
- `\label{thm:dominance}` (lines 450--498):
  `weightedUncertaintySet_subset_unweightedUncertaintySet`,
  `exists_unweighted_ge_weightedProtection`, `weightedProtection_le_sSup_unweighted`.
- `\label{cor:feasible-regions}` (lines 499--506):
  `unweightedFeasibleRegion`, `weightedFeasibleRegion`,
  `unweightedFeasibleRegion_subset_weightedFeasibleRegion`,
  `sInf_weighted_le_sInf_unweighted`, `sSup_unweighted_le_sSup_weighted`.
- Sharpness remark (line 507): `exists_unweighted_not_mem_weighted_of_eta_lt`,
  `isGreatest_dotProduct_single_unweighted_of_eta_lt`.
- Example 1 (lines 513--516): `exampleOneVector`, `exampleOneVector_mem_unweighted`,
  `exampleOneVector_notMem_weighted`, `exampleOne_uncompensated_notMem_unweighted`,
  `exampleOne_isGreatest_unweighted`, `exampleOne_decision_mem_weighted_not_unweighted`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2611_21944

open scoped ENNReal

/-! ### Conjugate exponents and uncertainty sets -/

section UncertaintySets

/-- Conjugate exponent `p / (p - 1)` of `p : ℝ`. -/
noncomputable def conjExp (p : ℝ) : ℝ :=
  p / (p - 1)

/-- Definitional unfolding of `conjExp`. -/
theorem conjExp_def (p : ℝ) : conjExp p = p / (p - 1) := by
  rfl

private lemma real_holderConjugate_conjExp {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (conjExp p) :=
  Real.HolderConjugate.conjExponent hp

/-- For `1 < p`, `ENNReal.ofReal p` and `ENNReal.ofReal (conjExp p)` are Hölder conjugate. -/
theorem holderConjugate_ofReal_conjExp {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (conjExp p)) :=
  (real_holderConjugate_conjExp hp).ennrealOfReal

/-- For `1 < p`, the conjugate exponent `conjExp p` satisfies `1 < conjExp p`. -/
theorem one_lt_conjExp {p : ℝ} (hp : 1 < p) : 1 < conjExp p :=
  (real_holderConjugate_conjExp hp).symm.lt

/-- For `1 < p`, the conjugate exponent `conjExp p` is positive. -/
theorem conjExp_pos {p : ℝ} (hp : 1 < p) : 0 < conjExp p :=
  (real_holderConjugate_conjExp hp).symm.pos

/-- The unweighted limit-theorem uncertainty set with individual bounds `|a j - μ j| ≤ η j` and
aggregate `p`-norm bound `|∑ j, (a j - μ j)| ≤ C * ‖σ‖_p`. -/
noncomputable def unweightedUncertaintySet {n : ℕ} (p : ℝ) (μ σ η : Fin n → ℝ) (C : ℝ) :
    Set (Fin n → ℝ) :=
  {a | (∀ j, |a j - μ j| ≤ η j) ∧
    |∑ j, (a j - μ j)| ≤ C * ‖WithLp.toLp (ENNReal.ofReal p) σ‖}

/-- Definitional unfolding of `unweightedUncertaintySet`. -/
theorem unweightedUncertaintySet_def {n : ℕ} (p : ℝ) (μ σ η : Fin n → ℝ) (C : ℝ) :
    unweightedUncertaintySet p μ σ η C =
      {a | (∀ j, |a j - μ j| ≤ η j) ∧
        |∑ j, (a j - μ j)| ≤ C * ‖WithLp.toLp (ENNReal.ofReal p) σ‖} := by
  rfl

/-- Membership characterization for `unweightedUncertaintySet`. -/
@[simp, grind =]
theorem mem_unweightedUncertaintySet_iff {n : ℕ} {p : ℝ} {μ σ η : Fin n → ℝ} {C : ℝ}
    {a : Fin n → ℝ} :
    a ∈ unweightedUncertaintySet p μ σ η C ↔
      (∀ j, |a j - μ j| ≤ η j) ∧
        |∑ j, (a j - μ j)| ≤ C * ‖WithLp.toLp (ENNReal.ofReal p) σ‖ :=
  Iff.rfl

/-- The decision-weighted dual-norm uncertainty set `{μ + D z | ‖z‖_{p*} ≤ C}`, where
`D = diag(σ)`. -/
noncomputable def weightedUncertaintySet {n : ℕ} (p : ℝ) (μ σ : Fin n → ℝ) (C : ℝ) :
    Set (Fin n → ℝ) :=
  {a | ∃ z : Fin n → ℝ, (∀ j, a j = μ j + σ j * z j) ∧
    ‖WithLp.toLp (ENNReal.ofReal (conjExp p)) z‖ ≤ C}

/-- Definitional unfolding of `weightedUncertaintySet`. -/
theorem weightedUncertaintySet_def {n : ℕ} (p : ℝ) (μ σ : Fin n → ℝ) (C : ℝ) :
    weightedUncertaintySet p μ σ C =
      {a | ∃ z : Fin n → ℝ, (∀ j, a j = μ j + σ j * z j) ∧
        ‖WithLp.toLp (ENNReal.ofReal (conjExp p)) z‖ ≤ C} := by
  rfl

/-- Membership characterization for `weightedUncertaintySet`. -/
@[simp, grind =]
theorem mem_weightedUncertaintySet_iff {n : ℕ} {p : ℝ} {μ σ : Fin n → ℝ} {C : ℝ}
    {a : Fin n → ℝ} :
    a ∈ weightedUncertaintySet p μ σ C ↔
      ∃ z : Fin n → ℝ, (∀ j, a j = μ j + σ j * z j) ∧
        ‖WithLp.toLp (ENNReal.ofReal (conjExp p)) z‖ ≤ C :=
  Iff.rfl

/-- The center `μ` belongs to `unweightedUncertaintySet p μ σ η C` whenever `0 ≤ η j` for all `j`
and `0 ≤ C`. -/
theorem mem_unweightedUncertaintySet_self {n : ℕ} (p : ℝ) (μ σ η : Fin n → ℝ) {C : ℝ}
    (hη : ∀ j, 0 ≤ η j) (hC : 0 ≤ C) :
    μ ∈ unweightedUncertaintySet p μ σ η C := by
  refine ⟨fun j ↦ by simpa using hη j, ?_⟩
  simpa using mul_nonneg hC (PiLp.norm_nonneg' _)

/-- `unweightedUncertaintySet p μ σ η C` is nonempty whenever `0 ≤ η j` for all `j` and `0 ≤ C`. -/
theorem unweightedUncertaintySet_nonempty {n : ℕ} (p : ℝ) (μ σ η : Fin n → ℝ) {C : ℝ}
    (hη : ∀ j, 0 ≤ η j) (hC : 0 ≤ C) :
    (unweightedUncertaintySet p μ σ η C).Nonempty :=
  ⟨μ, mem_unweightedUncertaintySet_self p μ σ η hη hC⟩

/-- `unweightedUncertaintySet p μ σ η C` is compact in `Fin n → ℝ`. -/
theorem isCompact_unweightedUncertaintySet {n : ℕ} (p : ℝ) (μ σ η : Fin n → ℝ) (C : ℝ) :
    IsCompact (unweightedUncertaintySet p μ σ η C) := by
  have hbox : IsCompact (Set.univ.pi fun j : Fin n ↦ Set.Icc (μ j - η j) (μ j + η j)) :=
    isCompact_univ_pi (X := fun _ : Fin n ↦ ℝ) fun _ ↦ isCompact_Icc
  have hclosed : IsClosed
      {a : Fin n → ℝ | |∑ j, (a j - μ j)| ≤ C * ‖WithLp.toLp (ENNReal.ofReal p) σ‖} := by
    refine isClosed_Iic.preimage (f := fun a : Fin n → ℝ ↦ |∑ j, (a j - μ j)|) ?_
    fun_prop
  have hsub : unweightedUncertaintySet p μ σ η C ⊆
      Set.univ.pi fun j : Fin n ↦ Set.Icc (μ j - η j) (μ j + η j) := by
    intro a ha j _
    have hj := abs_sub_le_iff.mp (ha.1 j)
    exact ⟨by linarith, by linarith⟩
  have hcl_box : IsClosed (unweightedUncertaintySet p μ σ η C) := by
    have heq : unweightedUncertaintySet p μ σ η C =
        (⋂ j : Fin n, {a : Fin n → ℝ | |a j - μ j| ≤ η j}) ∩
          {a : Fin n → ℝ | |∑ j, (a j - μ j)| ≤ C * ‖WithLp.toLp (ENNReal.ofReal p) σ‖} := by
      ext a
      simp [mem_unweightedUncertaintySet_iff]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) hclosed
    refine isClosed_Iic.preimage (f := fun a : Fin n → ℝ ↦ |a j - μ j|) ?_
    fun_prop
  exact hbox.of_isClosed_subset hcl_box hsub

private lemma norm_toLp_zero (q : ℝ≥0∞) {n : ℕ} :
    ‖WithLp.toLp q (0 : Fin n → ℝ)‖ = 0 := by
  rcases q.trichotomy with rfl | rfl | hq
  · simp [PiLp.norm_eq_card]
  · rw [PiLp.norm_eq_ciSup]
    simp
  · rw [PiLp.norm_eq_sum hq]
    simp [Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]

/-- The center `μ` belongs to `weightedUncertaintySet p μ σ C` whenever `0 ≤ C`. -/
theorem mem_weightedUncertaintySet_self {n : ℕ} (p : ℝ) (μ σ : Fin n → ℝ) {C : ℝ}
    (hC : 0 ≤ C) :
    μ ∈ weightedUncertaintySet p μ σ C :=
  ⟨0, fun j ↦ by simp, by rw [norm_toLp_zero]; exact hC⟩

/-- `weightedUncertaintySet p μ σ C` is nonempty whenever `0 ≤ C`. -/
theorem weightedUncertaintySet_nonempty {n : ℕ} (p : ℝ) (μ σ : Fin n → ℝ) {C : ℝ}
    (hC : 0 ≤ C) :
    (weightedUncertaintySet p μ σ C).Nonempty :=
  ⟨μ, mem_weightedUncertaintySet_self p μ σ hC⟩

/-- For every `x : Fin n → ℝ`, the linear functional `a ↦ ∑ j, a j * x j` is bounded above on
`unweightedUncertaintySet p μ σ η C`. -/
theorem bddAbove_dotProduct_unweightedUncertaintySet {n : ℕ} (p : ℝ) (μ σ η : Fin n → ℝ)
    (C : ℝ) (x : Fin n → ℝ) :
    BddAbove ((fun a ↦ ∑ j, a j * x j) '' unweightedUncertaintySet p μ σ η C) := by
  have hcont : Continuous (fun a : Fin n → ℝ ↦ ∑ j, a j * x j) := by fun_prop
  exact ((isCompact_unweightedUncertaintySet p μ σ η C).image hcont).bddAbove

end UncertaintySets

/-! ### Dual-norm characterization of `weightedUncertaintySet` -/

section DualNormCharacterization

private lemma real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  obtain h | rfl | h := lt_trichotomy r 0
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]

private lemma abs_dotProduct_le_piLp_norm_mul {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (u v : Fin n → ℝ) :
    |∑ j, u j * v j| ≤
      ‖WithLp.toLp (ENNReal.ofReal p) u‖ * ‖WithLp.toLp (ENNReal.ofReal q) v‖ := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hpE_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hqE_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hpE_pos : 0 < (ENNReal.ofReal p).toReal := hpE_toReal.symm ▸ hp_pos
  have hqE_pos : 0 < (ENNReal.ofReal q).toReal := hqE_toReal.symm ▸ hq_pos
  have hu : ‖WithLp.toLp (ENNReal.ofReal p) u‖ = (∑ j : Fin n, |u j| ^ p) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum hpE_pos, hpE_toReal]
    simp [Real.norm_eq_abs]
  have hv : ‖WithLp.toLp (ENNReal.ofReal q) v‖ = (∑ j : Fin n, |v j| ^ q) ^ (1 / q) := by
    rw [PiLp.norm_eq_sum hqE_pos, hqE_toReal]
    simp [Real.norm_eq_abs]
  rw [hu, hv, abs_le]
  refine ⟨neg_le.mp ?_, Real.inner_le_Lp_mul_Lq Finset.univ u v hpq⟩
  have hneg := Real.inner_le_Lp_mul_Lq Finset.univ (-u) v hpq
  simpa [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, abs_neg] using hneg

/-- Upper bound via Hölder's inequality for linear functionals over `weightedUncertaintySet`. -/
theorem dotProduct_le_weightedProtection {n : ℕ} {p : ℝ} (hp : 1 < p) {C : ℝ}
    {μ σ : Fin n → ℝ} (x : Fin n → ℝ) {a : Fin n → ℝ} (ha : a ∈ weightedUncertaintySet p μ σ C) :
    ∑ j, a j * x j ≤
      ∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ := by
  obtain ⟨z, ha_eq, hz⟩ := ha
  have hsum : ∑ j, a j * x j = ∑ j, μ j * x j + ∑ j, z j * (σ j * x j) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ha_eq j]
    ring
  have hholder :
      ∑ j, z j * (σ j * x j) ≤
        C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ := by
    refine (le_abs_self _).trans ?_
    refine (abs_dotProduct_le_piLp_norm_mul (real_holderConjugate_conjExp hp).symm z
      (fun j ↦ σ j * x j)).trans ?_
    exact mul_le_mul_of_nonneg_right hz (PiLp.norm_nonneg' _)
  linarith

/-- Dual-norm characterization of `weightedUncertaintySet`: for `1 < p` and `0 ≤ C`, the maximum
of `a ↦ ∑ j, a j * x j` over `weightedUncertaintySet p μ σ C` is attained and equals
`∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖`. -/
theorem isGreatest_dotProduct_weightedUncertaintySet {n : ℕ} {p : ℝ} (hp : 1 < p) {C : ℝ}
    (hC : 0 ≤ C) (μ σ x : Fin n → ℝ) :
    IsGreatest ((fun a ↦ ∑ j, a j * x j) '' weightedUncertaintySet p μ σ C)
      (∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖) := by
  refine ⟨?_, ?_⟩
  · let y : Fin n → ℝ := fun j ↦ σ j * x j
    let N : ℝ := ‖WithLp.toLp (ENNReal.ofReal p) y‖
    by_cases hN : N = 0
    · refine ⟨μ, mem_weightedUncertaintySet_self p μ σ hC, ?_⟩
      simp [N] at hN
      simp [y, hN]
    · have hN_pos : 0 < N := lt_of_le_of_ne (PiLp.norm_nonneg' _) (Ne.symm hN)
      have hp_pos : 0 < p := zero_lt_one.trans hp
      have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp
      have hq_pos : 0 < conjExp p := conjExp_pos hp
      have hpq_conj : p.HolderConjugate (conjExp p) := real_holderConjugate_conjExp hp
      have hp_sub_mul_q : (p - 1) * conjExp p = p := hpq_conj.sub_one_mul_conj
      let qE : ℝ≥0∞ := ENNReal.ofReal (conjExp p)
      let pE : ℝ≥0∞ := ENNReal.ofReal p
      have hqE_toReal : qE.toReal = conjExp p := ENNReal.toReal_ofReal hq_pos.le
      have hpE_toReal : pE.toReal = p := ENNReal.toReal_ofReal hp_pos.le
      have hqE_ne_zero : qE ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
      have hqE_ne_top : qE ≠ ⊤ := ENNReal.ofReal_ne_top
      have hpE_ne_zero : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      have hpE_ne_top : pE ≠ ⊤ := ENNReal.ofReal_ne_top
      let z : Fin n → ℝ := fun j ↦ C * Real.sign (y j) * |y j| ^ (p - 1) / N ^ (p - 1)
      let a : Fin n → ℝ := fun j ↦ μ j + σ j * z j
      have hN_rpow_p : ∑ j : Fin n, |y j| ^ p = N ^ p := by
        have hN_eq : N = (∑ j : Fin n, |y j| ^ p) ^ (1 / p) := by
          simp only [N, PiLp.norm_eq_sum (ENNReal.toReal_pos hpE_ne_zero hpE_ne_top),
            hpE_toReal, Real.norm_eq_abs, one_div]
        rw [hN_eq, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hz_abs_rpow : ∀ j : Fin n, |z j| ^ conjExp p = C ^ conjExp p * |y j| ^ p / N ^ p := by
        intro j
        have hN_rpow_pos : 0 < N ^ (p - 1) := Real.rpow_pos_of_pos hN_pos (p - 1)
        have h_abs_z : |z j| = C * |y j| ^ (p - 1) / N ^ (p - 1) := by
          rcases eq_or_ne (y j) 0 with hy0 | hy_ne
          · simp [z, hy0, Real.zero_rpow hp_sub_pos.ne']
          · have hsign_abs : |Real.sign (y j)| = 1 := by
              obtain hs | hs := Real.sign_apply_eq_of_ne_zero (y j) hy_ne <;> simp [hs]
            simp only [z, abs_div, abs_mul, abs_of_nonneg hC, hsign_abs, mul_one,
              abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hy_ne) (p - 1)),
              abs_of_pos hN_rpow_pos]
        rw [h_abs_z, Real.div_rpow (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
          hN_rpow_pos.le, Real.mul_rpow hC (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _) (p - 1) (conjExp p),
          ← Real.rpow_mul hN_pos.le (p - 1) (conjExp p), hp_sub_mul_q]
      have hz_norm : ‖WithLp.toLp (ENNReal.ofReal (conjExp p)) z‖ ≤ C := by
        rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hqE_ne_zero hqE_ne_top), hqE_toReal]
        simp only [Real.norm_eq_abs, hz_abs_rpow, ← Finset.sum_div, ← Finset.mul_sum,
          hN_rpow_p]
        rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hN_pos p).ne',
          ← Real.rpow_mul hC, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      have hdot : ∑ j : Fin n, a j * x j = ∑ j : Fin n, μ j * x j + C * N := by
        have h_term : ∀ j : Fin n, z j * y j = C * |y j| ^ p / N ^ (p - 1) := by
          intro j
          have h_prod : Real.sign (y j) * y j * |y j| ^ (p - 1) = |y j| ^ p := by
            rw [real_sign_mul_self]
            rcases eq_or_ne (y j) 0 with hy0 | hy_ne
            · simp [hy0, Real.zero_rpow hp_pos.ne']
            · have hy_abs_pos : 0 < |y j| := abs_pos.mpr hy_ne
              conv_lhs =>
                lhs
                rw [← Real.rpow_one |y j|]
              rw [← Real.rpow_add hy_abs_pos, add_sub_cancel]
          calc
            z j * y j = C * (Real.sign (y j) * y j * |y j| ^ (p - 1)) / N ^ (p - 1) := by
              simp only [z]
              ring
            _ = C * |y j| ^ p / N ^ (p - 1) := by rw [h_prod]
        have h_sum_zy : ∑ j : Fin n, z j * y j = C * N := by
          simp_rw [h_term, ← Finset.sum_div, ← Finset.mul_sum, hN_rpow_p]
          have hNp : N ^ p / N ^ (p - 1) = N := by
            rw [← Real.rpow_sub hN_pos, sub_sub_cancel, Real.rpow_one]
          rw [mul_div_assoc, hNp]
        calc
          ∑ j : Fin n, a j * x j
              = ∑ j : Fin n, (μ j * x j + z j * y j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [a, y]
                ring
          _ = ∑ j : Fin n, μ j * x j + ∑ j : Fin n, z j * y j := Finset.sum_add_distrib
          _ = ∑ j : Fin n, μ j * x j + C * N := by rw [h_sum_zy]
      exact ⟨a, mem_weightedUncertaintySet_iff.mpr ⟨z, fun _ ↦ rfl, hz_norm⟩, hdot⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact dotProduct_le_weightedProtection hp x ha

/-- The supremum of `a ↦ ∑ j, a j * x j` over `weightedUncertaintySet p μ σ C` equals
`∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖` for `1 < p` and
`0 ≤ C`. -/
theorem sSup_dotProduct_weightedUncertaintySet {n : ℕ} {p : ℝ} (hp : 1 < p) {C : ℝ}
    (hC : 0 ≤ C) (μ σ x : Fin n → ℝ) :
    sSup ((fun a ↦ ∑ j, a j * x j) '' weightedUncertaintySet p μ σ C) =
      ∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ :=
  (isGreatest_dotProduct_weightedUncertaintySet hp hC μ σ x).csSup_eq

end DualNormCharacterization

/-! ### Feasible regions -/

section FeasibleRegions

/-- The unweighted robust feasible region: decisions `x ∈ X` satisfying `∑ j, a j * x j ≤ b` for
every `a ∈ unweightedUncertaintySet p μ σ η C`. -/
noncomputable def unweightedFeasibleRegion {n : ℕ} (p : ℝ) (X : Set (Fin n → ℝ))
    (μ σ η : Fin n → ℝ) (C b : ℝ) : Set (Fin n → ℝ) :=
  {x ∈ X | ∀ a ∈ unweightedUncertaintySet p μ σ η C, ∑ j, a j * x j ≤ b}

/-- Definitional unfolding of `unweightedFeasibleRegion`. -/
theorem unweightedFeasibleRegion_def {n : ℕ} (p : ℝ) (X : Set (Fin n → ℝ)) (μ σ η : Fin n → ℝ)
    (C b : ℝ) :
    unweightedFeasibleRegion p X μ σ η C b =
      {x ∈ X | ∀ a ∈ unweightedUncertaintySet p μ σ η C, ∑ j, a j * x j ≤ b} := by
  rfl

/-- Membership characterization for `unweightedFeasibleRegion`. -/
@[simp, grind =]
theorem mem_unweightedFeasibleRegion_iff {n : ℕ} {p : ℝ} {X : Set (Fin n → ℝ)}
    {μ σ η : Fin n → ℝ} {C b : ℝ} {x : Fin n → ℝ} :
    x ∈ unweightedFeasibleRegion p X μ σ η C b ↔
      x ∈ X ∧ ∀ a ∈ unweightedUncertaintySet p μ σ η C, ∑ j, a j * x j ≤ b :=
  Iff.rfl

/-- Characterization of `unweightedFeasibleRegion` via `sSup` when `0 ≤ η j` for all `j` and
`0 ≤ C` (so `unweightedUncertaintySet` is nonempty and bounded). -/
theorem mem_unweightedFeasibleRegion_iff_sSup_le {n : ℕ} {p : ℝ} {X : Set (Fin n → ℝ)}
    {μ σ η : Fin n → ℝ} {C b : ℝ} (hη : ∀ j, 0 ≤ η j) (hC : 0 ≤ C) {x : Fin n → ℝ} :
    x ∈ unweightedFeasibleRegion p X μ σ η C b ↔
      x ∈ X ∧ sSup ((fun a ↦ ∑ j, a j * x j) '' unweightedUncertaintySet p μ σ η C) ≤ b := by
  have hne : ((fun a ↦ ∑ j, a j * x j) '' unweightedUncertaintySet p μ σ η C).Nonempty :=
    (unweightedUncertaintySet_nonempty p μ σ η hη hC).image _
  have hbdd : BddAbove ((fun a ↦ ∑ j, a j * x j) '' unweightedUncertaintySet p μ σ η C) :=
    bddAbove_dotProduct_unweightedUncertaintySet p μ σ η C x
  rw [mem_unweightedFeasibleRegion_iff, csSup_le_iff hbdd hne]
  exact and_congr_right fun _ ↦
    ⟨fun h y ⟨a, ha, hy⟩ ↦ hy ▸ h a ha, fun h a ha ↦ h _ ⟨a, ha, rfl⟩⟩

/-- The weighted robust feasible region: decisions `x ∈ X` satisfying
`∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ ≤ b`. -/
noncomputable def weightedFeasibleRegion {n : ℕ} (p : ℝ) (X : Set (Fin n → ℝ))
    (μ σ : Fin n → ℝ) (C b : ℝ) : Set (Fin n → ℝ) :=
  {x ∈ X | ∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ ≤ b}

/-- Definitional unfolding of `weightedFeasibleRegion`. -/
theorem weightedFeasibleRegion_def {n : ℕ} (p : ℝ) (X : Set (Fin n → ℝ)) (μ σ : Fin n → ℝ)
    (C b : ℝ) :
    weightedFeasibleRegion p X μ σ C b =
      {x ∈ X | ∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ ≤ b} := by
  rfl

/-- Membership characterization for `weightedFeasibleRegion`. -/
@[simp, grind =]
theorem mem_weightedFeasibleRegion_iff {n : ℕ} {p : ℝ} {X : Set (Fin n → ℝ)}
    {μ σ : Fin n → ℝ} {C b : ℝ} {x : Fin n → ℝ} :
    x ∈ weightedFeasibleRegion p X μ σ C b ↔
      x ∈ X ∧ ∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ ≤ b :=
  Iff.rfl

/-- Robust-counterpart equivalence for `weightedFeasibleRegion`: for `1 < p` and `0 ≤ C`,
membership in `weightedFeasibleRegion` is equivalent to `x ∈ X` and `∑ j, a j * x j ≤ b` for all
`a ∈ weightedUncertaintySet p μ σ C`. -/
theorem mem_weightedFeasibleRegion_iff_forall {n : ℕ} {p : ℝ} (hp : 1 < p)
    {X : Set (Fin n → ℝ)} {μ σ : Fin n → ℝ} {C b : ℝ} (hC : 0 ≤ C) {x : Fin n → ℝ} :
    x ∈ weightedFeasibleRegion p X μ σ C b ↔
      x ∈ X ∧ ∀ a ∈ weightedUncertaintySet p μ σ C, ∑ j, a j * x j ≤ b := by
  have hmax := isGreatest_dotProduct_weightedUncertaintySet hp hC μ σ x
  rw [mem_weightedFeasibleRegion_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a ha ↦ ?_, fun h ↦ ?_⟩
  · exact (dotProduct_le_weightedProtection hp x ha).trans h
  · obtain ⟨a, ha, h_eq⟩ := hmax.1
    exact h_eq ▸ h a ha

/-- Supremum characterization of `weightedFeasibleRegion` for `1 < p` and `0 ≤ C`. -/
theorem mem_weightedFeasibleRegion_iff_sSup_le {n : ℕ} {p : ℝ} (hp : 1 < p)
    {X : Set (Fin n → ℝ)} {μ σ : Fin n → ℝ} {C b : ℝ} (hC : 0 ≤ C) {x : Fin n → ℝ} :
    x ∈ weightedFeasibleRegion p X μ σ C b ↔
      x ∈ X ∧ sSup ((fun a ↦ ∑ j, a j * x j) '' weightedUncertaintySet p μ σ C) ≤ b := by
  rw [mem_weightedFeasibleRegion_iff, sSup_dotProduct_weightedUncertaintySet hp hC]

end FeasibleRegions

/-! ### Dominance theorems -/

section Dominance

/-- Uncertainty-set dominance: if `1 < p`, `0 ≤ σ j`, and `C * σ j ≤ η j` for all `j`,
then `weightedUncertaintySet p μ σ C ⊆ unweightedUncertaintySet p μ σ η C`. -/
theorem weightedUncertaintySet_subset_unweightedUncertaintySet {n : ℕ} {p : ℝ} (hp : 1 < p)
    {μ σ η : Fin n → ℝ} {C : ℝ} (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, C * σ j ≤ η j) :
    weightedUncertaintySet p μ σ C ⊆ unweightedUncertaintySet p μ σ η C := by
  intro a ha
  obtain ⟨z, ha_eq, hz⟩ := ha
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (conjExp p) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_lt_conjExp hp).le
  have : Fact (1 ≤ ENNReal.ofReal (conjExp p)) := ⟨hp_one⟩
  refine ⟨fun j ↦ ?_, ?_⟩
  · have h_coord : |z j| ≤ C := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal (conjExp p)) z) j).trans hz
    have h_diff : a j - μ j = σ j * z j := by linarith [ha_eq j]
    rw [h_diff, abs_mul, abs_of_nonneg (hσ j)]
    exact (mul_le_mul_of_nonneg_left h_coord (hσ j)).trans (by linarith [hη j])
  · have h_sum : ∑ j, (a j - μ j) = ∑ j, σ j * z j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      linarith [ha_eq j]
    rw [h_sum]
    have hholder :=
      abs_dotProduct_le_piLp_norm_mul (real_holderConjugate_conjExp hp) σ z
    refine hholder.trans ?_
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hz (PiLp.norm_nonneg' _)

/-- Witness form of worst-case dominance: under `1 < p`, `0 ≤ C`, `0 ≤ σ j`, and `C * σ j ≤ η j`,
for every `x` there exists `a ∈ unweightedUncertaintySet p μ σ η C` with
`∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ ≤ ∑ j, a j * x j`. -/
theorem exists_unweighted_ge_weightedProtection {n : ℕ} {p : ℝ} (hp : 1 < p)
    {μ σ η : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C) (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, C * σ j ≤ η j)
    (x : Fin n → ℝ) :
    ∃ a ∈ unweightedUncertaintySet p μ σ η C,
      ∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ ≤
        ∑ j, a j * x j := by
  obtain ⟨a, ha, h_eq⟩ := (isGreatest_dotProduct_weightedUncertaintySet hp hC μ σ x).1
  exact ⟨a, weightedUncertaintySet_subset_unweightedUncertaintySet hp hσ hη ha, h_eq.ge⟩

/-- Worst-case protection dominance: under `1 < p`, `0 ≤ C`, `0 ≤ σ j`, and `C * σ j ≤ η j`,
for every `x : Fin n → ℝ`,
`∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ ≤
  sSup ((fun a ↦ ∑ j, a j * x j) '' unweightedUncertaintySet p μ σ η C)`. -/
theorem weightedProtection_le_sSup_unweighted {n : ℕ} {p : ℝ} (hp : 1 < p)
    {μ σ η : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C) (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, C * σ j ≤ η j)
    (x : Fin n → ℝ) :
    ∑ j, μ j * x j + C * ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ σ j * x j)‖ ≤
      sSup ((fun a ↦ ∑ j, a j * x j) '' unweightedUncertaintySet p μ σ η C) := by
  obtain ⟨a, ha, hle⟩ := exists_unweighted_ge_weightedProtection hp hC hσ hη x
  exact hle.trans (le_csSup (bddAbove_dotProduct_unweightedUncertaintySet p μ σ η C x) ⟨a, ha, rfl⟩)

/-- Feasible-region dominance: if `1 < p`, `0 ≤ C`, `0 ≤ σ j`, and `C * σ j ≤ η j` for all `j`,
then `unweightedFeasibleRegion p X μ σ η C b ⊆ weightedFeasibleRegion p X μ σ C b` for every
`X : Set (Fin n → ℝ)` and `b : ℝ`. -/
theorem unweightedFeasibleRegion_subset_weightedFeasibleRegion {n : ℕ} {p : ℝ} (hp : 1 < p)
    (X : Set (Fin n → ℝ)) {μ σ η : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C) (hσ : ∀ j, 0 ≤ σ j)
    (hη : ∀ j, C * σ j ≤ η j) (b : ℝ) :
    unweightedFeasibleRegion p X μ σ η C b ⊆ weightedFeasibleRegion p X μ σ C b := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  obtain ⟨a, ha, hle⟩ := exists_unweighted_ge_weightedProtection hp hC hσ hη x
  exact hle.trans (hx.2 a ha)

/-- Optimal-value dominance (minimization): the infimum of any objective `obj` over
`weightedFeasibleRegion` is at most its infimum over `unweightedFeasibleRegion`, whenever the
unweighted feasible region is nonempty and `obj` is bounded below on `weightedFeasibleRegion`. -/
theorem sInf_weighted_le_sInf_unweighted {n : ℕ} {p : ℝ} (hp : 1 < p)
    (X : Set (Fin n → ℝ)) {μ σ η : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C) (hσ : ∀ j, 0 ≤ σ j)
    (hη : ∀ j, C * σ j ≤ η j) (b : ℝ) (obj : (Fin n → ℝ) → ℝ)
    (hne : (unweightedFeasibleRegion p X μ σ η C b).Nonempty)
    (hbdd : BddBelow (obj '' weightedFeasibleRegion p X μ σ C b)) :
    sInf (obj '' weightedFeasibleRegion p X μ σ C b) ≤
      sInf (obj '' unweightedFeasibleRegion p X μ σ η C b) :=
  csInf_le_csInf hbdd (hne.image obj)
    (Set.image_mono (unweightedFeasibleRegion_subset_weightedFeasibleRegion hp X hC hσ hη b))

/-- Optimal-value dominance (maximization): the supremum of any objective `obj` over
`unweightedFeasibleRegion` is at most its supremum over `weightedFeasibleRegion`, whenever the
unweighted feasible region is nonempty and `obj` is bounded above on `weightedFeasibleRegion`. -/
theorem sSup_unweighted_le_sSup_weighted {n : ℕ} {p : ℝ} (hp : 1 < p)
    (X : Set (Fin n → ℝ)) {μ σ η : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C) (hσ : ∀ j, 0 ≤ σ j)
    (hη : ∀ j, C * σ j ≤ η j) (b : ℝ) (obj : (Fin n → ℝ) → ℝ)
    (hne : (unweightedFeasibleRegion p X μ σ η C b).Nonempty)
    (hbdd : BddAbove (obj '' weightedFeasibleRegion p X μ σ C b)) :
    sSup (obj '' unweightedFeasibleRegion p X μ σ η C b) ≤
      sSup (obj '' weightedFeasibleRegion p X μ σ C b) :=
  csSup_le_csSup hbdd (hne.image obj)
    (Set.image_mono (unweightedFeasibleRegion_subset_weightedFeasibleRegion hp X hC hσ hη b))

end Dominance

/-! ### Sharpness and strict-inclusion example -/

section SharpnessAndExample

private lemma dotProduct_single_one {n : ℕ} (v : Fin n → ℝ) (j₀ : Fin n) :
    ∑ j : Fin n, v j * (Pi.single j₀ 1 : Fin n → ℝ) j = v j₀ := by
  classical
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hj₀
    exact (hj₀ (Finset.mem_univ j₀)).elim

private lemma norm_toLp_mul_single_one {n : ℕ} {p : ℝ} (hp : 1 < p) (σ : Fin n → ℝ)
    (j₀ : Fin n) (hσ : 0 ≤ σ j₀) :
    ‖WithLp.toLp (ENNReal.ofReal p)
      (fun j ↦ σ j * (Pi.single j₀ 1 : Fin n → ℝ) j)‖ = σ j₀ := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpE_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hsingle : (fun j : Fin n ↦ σ j * (Pi.single j₀ 1 : Fin n → ℝ) j) =
      Pi.single j₀ (σ j₀) := by
    ext j
    rcases eq_or_ne j j₀ with rfl | hj
    · simp
    · simp [Pi.single_eq_of_ne hj]
  have : Fact (ENNReal.ofReal p ≠ 0) := ⟨hpE_ne_zero⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  have htoLp : WithLp.toLp (ENNReal.ofReal p) (Pi.single j₀ (σ j₀)) =
      (PiLp.single (ENNReal.ofReal p) j₀ (σ j₀) :
        PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) := by
    ext j
    simp [PiLp.single_apply, Pi.single_apply]
  rw [hsingle, htoLp, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hσ]

/-- Sharpness of the condition `∀ j, C * σ j ≤ η j`: if `η j₀ < C * σ j₀` for some `j₀`,
then the standard basis vector `Pi.single j₀ 1` is feasible for the unweighted formulation with
`b = μ j₀ + η j₀` and `X = Set.univ`, yet infeasible for the weighted formulation. -/
theorem exists_unweighted_not_mem_weighted_of_eta_lt {n : ℕ} {p : ℝ} (hp : 1 < p)
    {μ σ η : Fin n → ℝ} {C : ℝ} (hσ : ∀ j, 0 ≤ σ j)
    (h_lt : ∃ j₀, η j₀ < C * σ j₀) :
    ∃ j₀, (Pi.single j₀ 1 : Fin n → ℝ) ∈
        unweightedFeasibleRegion p Set.univ μ σ η C (μ j₀ + η j₀) ∧
      (Pi.single j₀ 1 : Fin n → ℝ) ∉
        weightedFeasibleRegion p Set.univ μ σ C (μ j₀ + η j₀) := by
  classical
  obtain ⟨j₀, hj₀⟩ := h_lt
  refine ⟨j₀, ⟨Set.mem_univ _, fun a ha ↦ ?_⟩, ?_⟩
  · rw [dotProduct_single_one]
    have h_abs := abs_sub_le_iff.mp (ha.1 j₀)
    linarith
  · intro hmem
    rw [mem_weightedFeasibleRegion_iff, dotProduct_single_one,
      norm_toLp_mul_single_one hp σ j₀ (hσ j₀)] at hmem
    linarith

/-- Sharpness protection-level comparison: when `0 ≤ η j` for all `j` and `η j₀ < C * σ j₀`,
the maximum unweighted value at `Pi.single j₀ 1` equals `μ j₀ + η j₀`, strictly below the weighted
protection level `μ j₀ + C * σ j₀`. -/
theorem isGreatest_dotProduct_single_unweighted_of_eta_lt {n : ℕ} {p : ℝ} (hp : 1 < p)
    {μ σ η : Fin n → ℝ} {C : ℝ} (hC : 0 < C) (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j)
    {j₀ : Fin n} (h_lt : η j₀ < C * σ j₀) :
    IsGreatest ((fun a ↦ ∑ j, a j * (Pi.single j₀ 1 : Fin n → ℝ) j) ''
        unweightedUncertaintySet p μ σ η C) (μ j₀ + η j₀) ∧
      μ j₀ + η j₀ < ∑ j, μ j * (Pi.single j₀ 1 : Fin n → ℝ) j +
        C * ‖WithLp.toLp (ENNReal.ofReal p)
          (fun j ↦ σ j * (Pi.single j₀ 1 : Fin n → ℝ) j)‖ := by
  classical
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_one⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let a : Fin n → ℝ := Function.update μ j₀ (μ j₀ + η j₀)
    refine ⟨a, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · rcases eq_or_ne j j₀ with rfl | hj
      · simp [a, abs_of_nonneg (hη j)]
      · simp [a, hj, hη j]
    · have hsum : ∑ j : Fin n, (a j - μ j) = η j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [a]
        · intro j _ hj
          simp [a, hj]
        · intro hj₀
          exact (hj₀ (Finset.mem_univ j₀)).elim
      rw [hsum, abs_of_nonneg (hη j₀)]
      have hnorm : σ j₀ ≤ ‖WithLp.toLp (ENNReal.ofReal p) σ‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hσ j₀)] using
          PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) σ) j₀
      exact h_lt.le.trans (mul_le_mul_of_nonneg_left hnorm hC.le)
    · dsimp only
      rw [dotProduct_single_one]
      simp [a]
  · rintro _ ⟨a, ha, rfl⟩
    dsimp only
    rw [dotProduct_single_one]
    have h_abs := abs_sub_le_iff.mp (ha.1 j₀)
    linarith
  · rw [dotProduct_single_one, norm_toLp_mul_single_one hp σ j₀ (hσ j₀)]
    linarith

/-- The compensating uncertainty vector `![1, 1, -1]` from Example 1. -/
def exampleOneVector : Fin 3 → ℝ :=
  ![1, 1, -1]

/-- Definitional unfolding of `exampleOneVector`. -/
theorem exampleOneVector_def : exampleOneVector = ![1, 1, -1] := by
  rfl

private lemma norm_toLp_two_fin3 (v : Fin 3 → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal 2) v‖ = √(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2, PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

/-- `exampleOneVector = ![1, 1, -1]` belongs to `unweightedUncertaintySet 2 0 1 1 1`. -/
theorem exampleOneVector_mem_unweighted :
    exampleOneVector ∈ unweightedUncertaintySet 2 0 1 1 1 := by
  rw [mem_unweightedUncertaintySet_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp [exampleOneVector]
  · rw [norm_toLp_two_fin3]
    have hsum : |∑ j : Fin 3, (exampleOneVector j - (0 : Fin 3 → ℝ) j)| = 1 := by
      simp [exampleOneVector, Fin.sum_univ_three]
    have hsqrt : (1 : ℝ) ≤ √((1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    rw [hsum, one_mul]
    exact hsqrt

/-- `exampleOneVector = ![1, 1, -1]` does not belong to `weightedUncertaintySet 2 0 1 1`. -/
theorem exampleOneVector_notMem_weighted :
    exampleOneVector ∉ weightedUncertaintySet 2 0 1 1 := by
  rw [mem_weightedUncertaintySet_iff]
  rintro ⟨z, hz_eq, hz_norm⟩
  have hz : z = exampleOneVector := by
    ext j
    have hj := hz_eq j
    simp at hj
    exact hj.symm
  have hconj : conjExp 2 = 2 := by
    rw [conjExp_def]
    norm_num
  rw [hz, hconj, norm_toLp_two_fin3] at hz_norm
  simp only [exampleOneVector, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz_norm
  have hsq : (1 : ℝ) ^ 2 + 1 ^ 2 + (-1) ^ 2 ≤ 1 ^ 2 :=
    (Real.sqrt_le_iff.mp hz_norm).2
  norm_num at hsq

/-- Without the compensating third coordinate, `![1, 1, 0]` violates the aggregate bound of
`unweightedUncertaintySet 2 0 1 1 1`. -/
theorem exampleOne_uncompensated_notMem_unweighted :
    (![1, 1, 0] : Fin 3 → ℝ) ∉ unweightedUncertaintySet 2 0 1 1 1 := by
  rw [mem_unweightedUncertaintySet_iff]
  rintro ⟨_, hagg⟩
  rw [norm_toLp_two_fin3] at hagg
  have hsum : |∑ j : Fin 3, ((![1, 1, 0] : Fin 3 → ℝ) j - (0 : Fin 3 → ℝ) j)| = 2 := by
    simp [Fin.sum_univ_three]
    norm_num
  rw [hsum, one_mul] at hagg
  have hsq : (2 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mp hagg
  norm_num at hsq

/-- In Example 1, the maximum of `a ↦ ∑ j, a j * ![1, 1, 0] j` over
`unweightedUncertaintySet 2 0 1 1 1` is `2`, attained at `exampleOneVector`. -/
theorem exampleOne_isGreatest_unweighted :
    IsGreatest ((fun a ↦ ∑ j, a j * (![1, 1, 0] : Fin 3 → ℝ) j) ''
      unweightedUncertaintySet 2 0 1 1 1) 2 := by
  refine ⟨⟨exampleOneVector, exampleOneVector_mem_unweighted, ?_⟩, ?_⟩
  · simp [exampleOneVector, Fin.sum_univ_three]
    norm_num
  · rintro _ ⟨a, ha, rfl⟩
    have h0 : a 0 ≤ 1 := (abs_sub_le_iff.mp (ha.1 0)).1 |> fun h ↦ by simpa using h
    have h1 : a 1 ≤ 1 := (abs_sub_le_iff.mp (ha.1 1)).1 |> fun h ↦ by simpa using h
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one, mul_zero, add_zero]
    linarith

/-- In Example 1, with `X = {0, 1}^3` and `b = 3 / 2`, the decision `![1, 1, 0]` belongs to the
weighted feasible region but not to the unweighted feasible region. -/
theorem exampleOne_decision_mem_weighted_not_unweighted :
    let X : Set (Fin 3 → ℝ) := {x | ∀ j, x j = 0 ∨ x j = 1}
    (![1, 1, 0] : Fin 3 → ℝ) ∈ weightedFeasibleRegion 2 X 0 1 (1 : ℝ) (3 / 2) ∧
      (![1, 1, 0] : Fin 3 → ℝ) ∉ unweightedFeasibleRegion 2 X 0 1 1 (1 : ℝ) (3 / 2) := by
  intro X
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · fin_cases j <;> simp
  · have hsum0 : ∑ j : Fin 3, (0 : Fin 3 → ℝ) j * (![1, 1, 0] : Fin 3 → ℝ) j = 0 := by simp
    have hnorm : ‖WithLp.toLp (ENNReal.ofReal 2)
        (fun j ↦ (1 : Fin 3 → ℝ) j * (![1, 1, 0] : Fin 3 → ℝ) j)‖ = √2 := by
      rw [norm_toLp_two_fin3]
      simp [Fin.isValue]
      norm_num
    rw [hsum0, hnorm, zero_add, one_mul, Real.sqrt_le_iff]
    norm_num
  · intro hmem
    have hle := hmem.2 exampleOneVector exampleOneVector_mem_unweighted
    have hval : ∑ j : Fin 3, exampleOneVector j * (![1, 1, 0] : Fin 3 → ℝ) j = 2 := by
      simp [exampleOneVector, Fin.sum_univ_three]
      norm_num
    linarith

end SharpnessAndExample

end Papers.arxiv_2611_21944
