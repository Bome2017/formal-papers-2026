module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.EquivariantOpt

/-!
# Global Low-Budget Optimality Among Equivariant Channels and Ordered-Pair Orbits

Completes Section 11 of Alex Shvets, *"Growing Alphabets in
Canonical Shuffle Experiments"* (`arXiv:2603.18080v2`) under standard Lean axioms:
`TheoremEquivariantOpt` and `OrderedPairOrbits`.

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  Theorem 11.3, Remark 11.4.

## Formalization notes

- Remark 11.4 (`\label{rem:ordered-pairs}`, `04__.tex:3086-3110`) states that optimal ordered-pair
  slope occurs only at `u = w` or `v = w`. This holds for `4 ≤ d`
  (`orderedPair_slope_eq_iff_four_le`), whereas at `d = 3` the third branch `u = v` with
  `w / u = √2` also collapses to `singGRRTemplate 3` (`orderedPair_d3_third_collapse`); the
  sharp `3 ≤ d` repair is `orderedPair_slope_le_and_eq_iff`. See
  `Papers/arxiv_2603_18080/README.md` (`## Formalization Notes`).
-/

public section

open ProbabilityTheory InformationTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2603_18080

/-! ### Global Low-Budget Optimality Among Permutation-Equivariant Channels -/

section TheoremEquivariantOpt

private lemma tmplA_orbit {d : ℕ} {Y : Type*} (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) :
    tmplA (orbitTemplate W O hO) = orbitSumInv W O hO := by rw [tmplA_def, orbitSumInv_def]
private lemma tmplB_orbit {d : ℕ} {Y : Type*} (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) :
    tmplB (orbitTemplate W O hO) = orbitSumSq W O hO := by rw [tmplB_def, orbitSumSq_def]
private lemma orbit_rowAvgDist_pos {d : ℕ} {Y : Type*} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W)
    {O : Finset Y} (hO : O ∈ permOrbitsFinset d Y) {y : Y} (hy : y ∈ O)
    (hm : 0 < orbitMass W O) : 0 < rowAvgDist W y := by
  have : (0 : ℝ) < O.card := Nat.cast_pos.mpr (nonempty_of_mem_permOrbitsFinset hO).card_pos
  nlinarith [orbitMass_eq_card_mul_rowAvgDist heq hO hy]
private lemma orbit_rowAvgDist_eq_zero {d : ℕ} {Y : Type*} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W)
    {O : Finset Y} (hO : O ∈ permOrbitsFinset d Y) {y : Y} (hy : y ∈ O)
    (hm : orbitMass W O = 0) : rowAvgDist W y = 0 := by
  have : (0 : ℝ) < O.card := Nat.cast_pos.mpr (nonempty_of_mem_permOrbitsFinset hO).card_pos
  nlinarith [orbitMass_eq_card_mul_rowAvgDist heq hO hy]
private lemma orbit_excess_weighted_sum {d : ℕ} (hd : 3 ≤ d) {Y : Type*} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W)
    (hcs : HasCommonSupport W) (heq : IsPermEquivariant W) {a b : Fin d} (hab : a ≠ b) :
    pairwiseChiSq W a b - ((d : ℝ) + 2 * lambdaThreshold d) * orbitSignal W =
      ∑ O ∈ (permOrbitsFinset d Y).attach, orbitMass W O.1 * (tmplExcess d (orbitTemplate W O.1
        (nonempty_of_mem_permOrbitsFinset O.2)) / ((d : ℝ) * ((d : ℝ) - 1))) := by
  rw [orbit_pairwiseChiSq_eq (by omega) hW hcs heq hab, orbitSignal_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun O _ ↦
    by rw [← tmplA_orbit W O.1 _, ← tmplB_orbit W O.1 _, tmplExcess_eq_sub]; ring

/-- Universal pairwise signal-to-budget bound:
$S(W) \le \chi^2(W(\cdot\mid b)\,\|\,W(\cdot\mid a)) / (d + 2\sqrt{d - 1})$. -/
theorem orbitSignal_le_pairwiseChiSq_div {d : ℕ} (hd : 3 ≤ d) {Y : Type*} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W)
    (hcs : HasCommonSupport W) (heq : IsPermEquivariant W) {a b : Fin d} (hab : a ≠ b) :
    orbitSignal W ≤ pairwiseChiSq W a b / ((d : ℝ) + 2 * lambdaThreshold d) := by
  have hd3 : (3 : ℝ) ≤ d := (by exact_mod_cast hd); have hk1 := one_lt_lambdaThreshold hd
  rw [le_div_iff₀ (by linarith), mul_comm, ← sub_nonneg,
    orbit_excess_weighted_sum hd hW hcs heq hab]
  exact Finset.sum_nonneg fun O _ ↦ mul_nonneg (orbitMass_nonneg hW O.1) (div_nonneg
    (tmplExcess_nonneg hd (orbitTemplate_pos (by omega) hW hcs O.1 _)
      (sum_orbitTemplate_eq (by omega) W O.1 _)) (by nlinarith))

/-- Universal signal-to-budget bound: $S(W) \le \chi_\ast(W) / (d + 2\sqrt{d - 1})$. -/
theorem orbitSignal_le_maxPairwiseChiSq_div {d : ℕ} (hd : 3 ≤ d) {Y : Type*} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W)
    (hcs : HasCommonSupport W) (heq : IsPermEquivariant W) :
    orbitSignal W ≤ maxPairwiseChiSq W / ((d : ℝ) + 2 * lambdaThreshold d) :=
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let ⟨_, _, hab, hmax⟩ := exists_eq_maxPairwiseChiSq W
  hmax ▸ orbitSignal_le_pairwiseChiSq_div hd hW hcs heq hab

/-- Any symbol $y$ in an orbit whose template is a permutation of `singGRRTemplate d` also has
`symbolTemplate W y` equal to a permutation of `singGRRTemplate d`. -/
theorem symbolTemplate_perm_singGRRTemplate_of_orbit {d : ℕ} {Y : Type*} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W)
    {O : Finset Y} (hO_mem : O ∈ permOrbitsFinset d Y) (hgrr : ∃ σ : Equiv.Perm (Fin d),
      orbitTemplate W O (nonempty_of_mem_permOrbitsFinset hO_mem) = fun x ↦ singGRRTemplate d (σ x))
    {y : Y} (hy : y ∈ O) :
    ∃ τ : Equiv.Perm (Fin d), symbolTemplate W y = fun x ↦ singGRRTemplate d (τ x) := by
  rcases hgrr with ⟨σ, hσ⟩; set hO := nonempty_of_mem_permOrbitsFinset hO_mem
  rcases mem_permOrbitOf_iff.mp ((permOrbitOf_eq_self_of_mem hO_mem
    (orbitRep_mem O hO)).symm ▸ hy) with ⟨π, rfl⟩
  exact ⟨σ * π.symm, funext fun x ↦
    by rw [symbolTemplate_smul heq, ← orbitTemplate_apply W O hO, hσ]; rfl⟩

/-- Exact equality characterization on the signal-to-budget ratio: every positive-mass orbit is
either null ($B_{\mathcal O} = d$) or a coordinate permutation of `singGRRTemplate d`. -/
theorem orbitSignal_eq_maxPairwiseChiSq_div_iff {d : ℕ} (hd : 3 ≤ d) {Y : Type*} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W)
    (hcs : HasCommonSupport W) (heq : IsPermEquivariant W) :
    orbitSignal W = maxPairwiseChiSq W / ((d : ℝ) + 2 * lambdaThreshold d) ↔
      ∀ (O : Finset Y) (hO_mem : O ∈ permOrbitsFinset d Y), 0 < orbitMass W O →
        let hO := nonempty_of_mem_permOrbitsFinset hO_mem
        orbitSumSq W O hO = (d : ℝ) ∨
          ∃ σ : Equiv.Perm (Fin d), orbitTemplate W O hO = fun x ↦ singGRRTemplate d (σ x) := by
  have hd3 : (3 : ℝ) ≤ d := (by exact_mod_cast hd); have hk1 := one_lt_lambdaThreshold hd
  have hdk : 0 < (d : ℝ) + 2 * lambdaThreshold d := by linarith
  have hdd1 : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨_, _, hab, hmax⟩ := exists_eq_maxPairwiseChiSq W
  rw [← hmax, eq_div_iff hdk.ne', eq_comm, ← sub_eq_zero, mul_comm (orbitSignal W),
    orbit_excess_weighted_sum hd hW hcs heq hab, Finset.sum_eq_zero_iff_of_nonneg fun O _ ↦
      mul_nonneg (orbitMass_nonneg hW O.1) (div_nonneg (tmplExcess_nonneg hd (orbitTemplate_pos
        (by omega) hW hcs O.1 _) (sum_orbitTemplate_eq (by omega) W O.1 _)) hdd1.le)]
  refine ⟨fun hall O hO_mem hm ↦ ?_, fun hall ⟨O, hO_mem⟩ _ ↦ ?_⟩
  · have ht := hall ⟨O, hO_mem⟩ (Finset.mem_attach _ _); rw [mul_eq_zero, div_eq_zero_iff] at ht
    rcases eq_or_lt_of_le (le_orbitSumSq (by omega) W O _) with hBeq | hBgt
    · exact Or.inl hBeq.symm
    · rw [← tmplB_orbit] at hBgt
      exact Or.inr ((tmplExcess_eq_zero_iff_perm_singGRRTemplate hd (orbitTemplate_pos (by omega)
        hW hcs O _) (sum_orbitTemplate_eq (by omega) W O _) hBgt).mp
        ((ht.resolve_left hm.ne').resolve_right hdd1.ne'))
  · rcases eq_or_lt_of_le (orbitMass_nonneg hW O) with hm0 | hm_pos
    · rw [← hm0, zero_mul]
    · rcases hall O hO_mem hm_pos with hBeq | ⟨σ, hσ⟩
      · rw [show orbitTemplate W O _ = fun _ ↦ (1 : ℝ) from
          funext ((orbitSumSq_eq_iff_forall_eq_one (by omega) W O _).mp hBeq), tmplExcess_ones,
          zero_div, mul_zero]
      · rw [hσ, tmplExcess_perm, (singGRRTemplate_invariants hd).2.1, zero_div, mul_zero]

/-- Minimum exact fixed-composition projected risk among equivariant channels at budget $C$. -/
noncomputable def equivariantOptRisk (d n : ℕ) (C : ℝ) : ℝ :=
  (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (((d : ℝ) + 2 * lambdaThreshold d) / C - 1)
lemma equivariantOptRisk_def (d n : ℕ) (C : ℝ) : equivariantOptRisk d n C =
    (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (((d : ℝ) + 2 * lambdaThreshold d) / C - 1) := by rfl
@[simp, grind =] lemma equivariantOptRisk_apply (d n : ℕ) (C : ℝ) : equivariantOptRisk d n C =
    (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (((d : ℝ) + 2 * lambdaThreshold d) / C - 1) := by rfl

/-- Agreement between `equivariantOptRisk` and `optimalMixRisk` for $C \le C_\ast(d)$. -/
theorem equivariantOptRisk_eq_optimalMixRisk {d n : ℕ} {C : ℝ} (hCle : C ≤ criticalBudget d) :
    equivariantOptRisk d n C = optimalMixRisk d n C := by
  simp [optimalMixRisk_def, optimalSignalFrontier_def, hCle]

/-- Every equivariant channel with common support, $\chi_\ast(W) \le C$, and $S(W) > 0$ has
projected fixed-composition squared risk at least `equivariantOptRisk d n C`. -/
theorem equivariant_projected_risk_lower_bound {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {C : ℝ}
    (hC : 0 < C) {Y : Type*} [Fintype Y] [DecidableEq Y] [MulAction (Equiv.Perm (Fin d)) Y]
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W)
    (heq : IsPermEquivariant W) (hbud : maxPairwiseChiSq W ≤ C) (hS : 0 < orbitSignal W)
    (x : Fin n → Fin d) :
    equivariantOptRisk d n C ≤ fixedCompSqRisk W x (orbitProjectedEstimator W) := by
  have hd3 : (3 : ℝ) ≤ d := (by exact_mod_cast hd)
  have hdk : 0 < (d : ℝ) + 2 * lambdaThreshold d := by linarith [one_lt_lambdaThreshold hd]
  have hS_le := (orbitSignal_le_maxPairwiseChiSq_div hd hW hcs heq).trans
    (div_le_div_of_nonneg_right hbud hdk.le)
  rw [equivariantOptRisk_def, (orbitProjectedEstimator_properties (by omega) hn hW heq hS x).2.2]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right ((div_le_div_iff₀ hC hS).mpr
    (by nlinarith [(le_div_iff₀ hdk).mp hS_le])) 1) (div_nonneg (by linarith) (by positivity))

private lemma augGRRChannel_orbitSignal {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) : orbitSignal (augGRRChannel d p (lambdaThreshold d)) =
      p * (grrEta d (lambdaThreshold d)) ^ 2 := by
  set lam := lambdaThreshold d; set W := augGRRChannel d p lam
  have hd3 : (3 : ℝ) ≤ d := (by exact_mod_cast hd); have hlam := one_lt_lambdaThreshold hd
  have hden_ne : lam + (d : ℝ) - 1 ≠ 0 := by linarith
  have hW : IsDiscreteMarkovKernel W :=
    augGRRChannel_isDiscreteMarkovKernel (d := d) (by omega) hp0.le hp1 (by linarith)
  have hsm := sum_rowAvgDist_mul_sum_sq_orbitScoreVec (by omega : 2 ≤ d)
    (augGRRChannel_isPermEquivariant d p lam) (W := W)
  rw [Fintype.sum_option] at hsm
  have hnone_row : rowAvgDist W none = 1 - p :=
    by simp [rowAvgDist_apply, W, augGRRChannel_none]; field_simp
  have hnone_term : rowAvgDist W none * ∑ u : Fin d, (orbitScoreVec W none u) ^ 2 = 0 := by
    by_cases h0 : rowAvgDist W none = 0
    · rw [h0, zero_mul]
    · rw [Finset.sum_eq_zero fun u _ ↦ by
        rw [orbitScoreVec_apply, symbolTemplate_apply, ite_eq_right_iff.mpr (absurd · h0),
          show W u none = 1 - p from augGRRChannel_none d p lam u, hnone_row,
          div_self (hnone_row ▸ h0), sub_self, sq, mul_zero], mul_zero]
  have hsome_row (y : Fin d) : rowAvgDist W (some y) = p / (d : ℝ) := by
    have htot := hW.sum_eq_one y
    rw [Fintype.sum_option, show W y none = 1 - p from augGRRChannel_none d p lam y] at htot
    rw [rowAvgDist_apply, Finset.sum_congr rfl fun u _ ↦ show W u (some y) = W y (some u) by
      simp only [W, augGRRChannel_some, eq_comm], show ∑ x, W y (some x) = p by linarith,
      one_div_mul_eq_div]
  have hsome_norm (y : Fin d) : ∑ u : Fin d, (orbitScoreVec W (some y) u) ^ 2 =
      (d : ℝ) * ((d : ℝ) - 1) * (grrEta d lam) ^ 2 := by
    have hne : rowAvgDist W (some y) ≠ 0 := (hsome_row y).symm ▸ div_ne_zero hp0.ne' (by linarith)
    have hsc (u : Fin d) : (orbitScoreVec W (some y) u) ^ 2 = (grrEta d lam) ^ 2 +
        if u = y then (((d : ℝ) - 1) ^ 2 - 1) * (grrEta d lam) ^ 2 else 0 := by
      rw [orbitScoreVec_apply, symbolTemplate_apply, ite_eq_right_iff.mpr (absurd · hne),
        hsome_row y, show W u (some y) = augGRRChannel d p lam u (some y) from rfl,
        augGRRChannel_some, grrEta_def]
      by_cases huy : u = y
      · subst huy; simp only [↓reduceIte]; field_simp; ring
      · simp only [huy, Ne.symm huy, ↓reduceIte]; field_simp; ring
    simp_rw [hsc, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp_rw [hnone_term, zero_add, hsome_row, hsome_norm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsm
  exact mul_left_cancel₀ (by nlinarith : (d : ℝ) * ((d : ℝ) - 1) ≠ 0) (by rw [← hsm]; field_simp)

/-- Augmented GRR with $\lambda_\ast = \sqrt{d - 1}$ and $p = C / C_\ast(d)$ attains
`equivariantOptRisk d n C` for both `augGRREstimator` and `orbitProjectedEstimator`. -/
theorem augGRRChannel_attains_equivariant_opt {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {C : ℝ}
    (hC0 : 0 < C) (hCle : C ≤ criticalBudget d) (x : Fin n → Fin d) :
    let p := C / criticalBudget d; let lam := lambdaThreshold d; let W := augGRRChannel d p lam
    (0 < p ∧ p ≤ 1 ∧ 1 < lam) ∧ (IsDiscreteMarkovKernel W ∧ HasCommonSupport W ∧
      IsPermEquivariant W) ∧ (maxPairwiseChiSq W = C ∧ 0 < orbitSignal W) ∧
    fixedCompSqRisk W x (augGRREstimator d p lam) = equivariantOptRisk d n C ∧
    fixedCompSqRisk W x (orbitProjectedEstimator W) = equivariantOptRisk d n C := by
  intro p lam W; have hc_pos := criticalBudget_pos hd; have hp0 : 0 < p := div_pos hC0 hc_pos
  have hp1 : p ≤ 1 := (div_le_one hc_pos).mpr hCle; have hlam := one_lt_lambdaThreshold hd
  have hW : IsDiscreteMarkovKernel W :=
    augGRRChannel_isDiscreteMarkovKernel (d := d) (by omega) hp0.le hp1 (by linarith)
  have heq := augGRRChannel_isPermEquivariant d p lam
  have hatt := augGRRChannel_attains_optimal_low hd hn hC0 hCle x
  have hsig := augGRRChannel_orbitSignal hd hp0 hp1
  have hS : 0 < orbitSignal W := hsig ▸ mul_pos hp0 (sq_pos_of_pos (grrEta_pos (by omega) hlam))
  have hopt := equivariantOptRisk_eq_optimalMixRisk (n := n) hCle
  refine ⟨⟨hp0, hp1, hlam⟩, ⟨hW, augGRRChannel_hasCommonSupport (d := d) (by omega) p (by linarith),
    heq⟩, ⟨have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
      let ⟨a, b, hab, hmax⟩ := exists_eq_maxPairwiseChiSq W; hmax ▸ hatt.2.1 a b hab, hS⟩,
    hatt.2.2.2.trans hopt.symm, ?_⟩
  rw [(orbitProjectedEstimator_properties (by omega) hn hW heq hS x).2.2, hsig, hatt.2.2.1,
    ← optimalMixRisk_def, hopt]

/-- Necessary and sufficient equality characterization: `orbitProjectedEstimator W` attains
`equivariantOptRisk d n C` iff every positive-mass orbit is null or a permutation of
`singGRRTemplate d`. -/
theorem equivariant_opt_risk_eq_iff {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C)
    {Y : Type*} [Fintype Y] [DecidableEq Y] [MulAction (Equiv.Perm (Fin d)) Y]
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W)
    (heq : IsPermEquivariant W) (hbud : maxPairwiseChiSq W = C) (hS : 0 < orbitSignal W)
    (x : Fin n → Fin d) :
    fixedCompSqRisk W x (orbitProjectedEstimator W) = equivariantOptRisk d n C ↔
      ∀ (O : Finset Y) (hO_mem : O ∈ permOrbitsFinset d Y), 0 < orbitMass W O →
        let hO := nonempty_of_mem_permOrbitsFinset hO_mem
        (∀ i : Fin d, orbitTemplate W O hO i = 1) ∨
          (∃ σ : Equiv.Perm (Fin d), orbitTemplate W O hO = fun i ↦ singGRRTemplate d (σ i)) := by
  have hd3 : (3 : ℝ) ≤ d := (by exact_mod_cast hd)
  have hdk : 0 < (d : ℝ) + 2 * lambdaThreshold d := by linarith [one_lt_lambdaThreshold hd]
  have hpref : ((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ)) ≠ 0 := div_ne_zero (by linarith) (by positivity)
  rw [show (fixedCompSqRisk W x (orbitProjectedEstimator W) = equivariantOptRisk d n C) ↔
      orbitSignal W = maxPairwiseChiSq W / ((d : ℝ) + 2 * lambdaThreshold d) from by
    rw [(orbitProjectedEstimator_properties (by omega) hn hW heq hS x).2.2, equivariantOptRisk_def,
      hbud, mul_right_inj' hpref, sub_left_inj, div_eq_div_iff hS.ne' hC.ne', one_mul,
      eq_div_iff hdk.ne', mul_comm, eq_comm], orbitSignal_eq_maxPairwiseChiSq_div_iff hd hW hcs heq]
  exact forall₂_congr fun O _ ↦ forall_congr' fun _ ↦
    or_congr_left (orbitSumSq_eq_iff_forall_eq_one (by omega) W O _)

/-- Canonical classification of symbols $y \in Y$ into `Option (Fin d)`. -/
noncomputable def grrRefinementClass {d : ℕ} {Y : Type*} (W : Fin d → Y → ℝ)
    (y : Y) : Option (Fin d) :=
  @dite (Option (Fin d)) (∃ j : Fin d, 0 < rowAvgDist W y ∧ symbolTemplate W y = fun i ↦
    if j = i then (d : ℝ) * lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
    else (d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1))
    (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
lemma grrRefinementClass_def {d : ℕ} {Y : Type*} (W : Fin d → Y → ℝ) (y : Y) :
    grrRefinementClass W y = @dite (Option (Fin d)) (∃ j : Fin d, 0 < rowAvgDist W y ∧
      symbolTemplate W y = fun i ↦ if j = i
        then (d : ℝ) * lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
        else (d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1))
      (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none) := by rfl
private lemma grrRefinementClass_eq_some_iff {d : ℕ} (hd : 3 ≤ d) {Y : Type*}
    (W : Fin d → Y → ℝ) (y : Y) (j : Fin d) :
    grrRefinementClass W y = some j ↔ 0 < rowAvgDist W y ∧ symbolTemplate W y = fun i ↦
      if j = i then (d : ℝ) * lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
      else (d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1) := by
  have hd3 : (3 : ℝ) ≤ d := (by exact_mod_cast hd); have hlam := one_lt_lambdaThreshold hd
  have hden := grrDen_pos (d := d) (by omega) (zero_lt_one.trans hlam)
  rw [grrRefinementClass_def]; split_ifs with h
  · refine ⟨fun hs ↦ (Option.some.inj hs) ▸ h.choose_spec, fun hj ↦ congrArg some ?_⟩
    have hv := congr_fun (h.choose_spec.2.symm.trans hj.2) h.choose
    simp only [↓reduceIte] at hv; by_contra hne
    rw [ite_eq_right_iff.mpr (absurd ·.symm hne), div_eq_div_iff hden.ne' hden.ne'] at hv
    nlinarith [mul_right_cancel₀ hden.ne' hv, hlam]
  · exact ⟨fun hno ↦ (by simp at hno), fun hj ↦ absurd ⟨j, hj⟩ h⟩
private lemma singGRRTemplate_budget_eq {d : ℕ} (hd : 3 ≤ d) :
    (tmplA (singGRRTemplate d) * tmplB (singGRRTemplate d) - (d : ℝ) ^ 2) /
      ((d : ℝ) * ((d : ℝ) - 1)) = criticalBudget d := by
  have hd3 : (3 : ℝ) ≤ d := (by exact_mod_cast hd); have hk1 := one_lt_lambdaThreshold hd
  have hk0 : lambdaThreshold d ≠ 0 := by linarith
  have hk2 : (lambdaThreshold d) ^ 2 + 1 ≠ 0 := by positivity
  have hden_ne : lambdaThreshold d + (d : ℝ) - 1 ≠ 0 := by linarith
  have hsumB : tmplB (singGRRTemplate d) =
      ((d : ℝ) * lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)) ^ 2 +
      ((d : ℝ) - 1) * ((d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1)) ^ 2 := by
    rw [tmplB_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d)),
      Finset.sum_congr rfl (g := fun _ ↦ ((d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1)) ^ 2)
        fun i hi ↦ by simp [singGRRTemplate_apply, show i.1 ≠ 0 from fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h)]]
    simp [singGRRTemplate_apply, Nat.cast_sub (by omega : 1 ≤ d)]
  rw [show tmplA (singGRRTemplate d) * tmplB (singGRRTemplate d) - (d : ℝ) ^ 2 =
      ((d : ℝ) + 2 * lambdaThreshold d) * (tmplB (singGRRTemplate d) - (d : ℝ)) by
    linarith [(singGRRTemplate_invariants hd).2.1, tmplExcess_eq_sub d (singGRRTemplate d)],
    hsumB, criticalBudget_def, grrBudget_def]
  rw [show (d : ℝ) = (lambdaThreshold d) ^ 2 + 1 by
    linarith [sq_lambdaThreshold (d := d) (by omega)]] at hden_ne ⊢; field_simp; ring
private lemma perm_singGRRTemplate_eq_ite {d : ℕ} (hd : 3 ≤ d) (τ : Equiv.Perm (Fin d))
    (i : Fin d) : singGRRTemplate d (τ i) = (d : ℝ) *
      (if τ.symm ⟨0, by omega⟩ = i then lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
       else 1 / (lambdaThreshold d + (d : ℝ) - 1)) := by
  have heq0 : (τ i).1 = 0 ↔ τ.symm ⟨0, by omega⟩ = i :=
    ⟨fun h0 ↦ τ.symm_apply_eq.mpr (Fin.ext h0.symm), fun hij ↦ by rw [← hij, τ.apply_symm_apply]⟩
  rw [singGRRTemplate_apply]; by_cases h : τ.symm ⟨0, by omega⟩ = i
  · simp only [heq0.mpr h, h, ↓reduceIte]; ring
  · simp only [mt heq0.mp h, h, ↓reduceIte]; ring
private lemma grrRefinementClass_of_perm_singGRR {d : ℕ} (hd : 3 ≤ d) {Y : Type*}
    (W : Fin d → Y → ℝ) {y : Y} (hμ : 0 < rowAvgDist W y) {τ : Equiv.Perm (Fin d)}
    (hτ : symbolTemplate W y = fun x ↦ singGRRTemplate d (τ x)) :
    grrRefinementClass W y = some (τ.symm ⟨0, by omega⟩) := by
  rw [grrRefinementClass_eq_some_iff hd]; refine ⟨hμ, funext fun u ↦ ?_⟩
  rw [hτ]; dsimp only; rw [perm_singGRRTemplate_eq_ite hd]
  by_cases h : τ.symm ⟨0, by omega⟩ = u <;> simp only [h, ↓reduceIte] <;> ring
private lemma grrRefinementClass_smul {d : ℕ} (hd : 3 ≤ d) {Y : Type*}
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W)
    (π : Equiv.Perm (Fin d)) (y : Y) (k : Fin d) (hk : grrRefinementClass W y = some k) :
    grrRefinementClass W (π • y) = some (π k) := by
  have hspec := (grrRefinementClass_eq_some_iff hd W y k).mp hk
  rw [grrRefinementClass_eq_some_iff hd]
  refine ⟨by rw [rowAvgDist_smul heq]; exact hspec.1, funext fun u ↦ ?_⟩
  rw [symbolTemplate_smul heq, hspec.2]; by_cases hpu : π k = u <;> simp [π.eq_symm_apply, hpu]
private lemma null_orbit_symbol_props {d : ℕ} (hd : 3 ≤ d) {Y : Type*} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W)
    (heq : IsPermEquivariant W) {O : Finset Y} (hO_mem : O ∈ permOrbitsFinset d Y)
    (hall1 : ∀ u : Fin d, orbitTemplate W O (nonempty_of_mem_permOrbitsFinset hO_mem) u = 1)
    {y : Y} (hy : y ∈ O) :
    (∀ i : Fin d, W i y = rowAvgDist W y) ∧ grrRefinementClass W y = none := by
  have hd3 : (3 : ℝ) ≤ d := (by exact_mod_cast hd); have hlam := one_lt_lambdaThreshold hd
  have hden := grrDen_pos (d := d) (by omega) (zero_lt_one.trans hlam)
  set hO := nonempty_of_mem_permOrbitsFinset hO_mem
  rcases mem_permOrbitOf_iff.mp ((permOrbitOf_eq_self_of_mem hO_mem
    (orbitRep_mem O hO)).symm ▸ hy) with ⟨π, rfl⟩
  have hst (i : Fin d) : symbolTemplate W (π • orbitRep O hO) i = 1 :=
    by rw [symbolTemplate_smul heq, ← orbitTemplate_apply W O hO, hall1]
  refine ⟨fun i ↦ by rw [channel_eq_rowAvgDist_mul_symbolTemplate (by omega) hW i, hst i,
    mul_one], ?_⟩
  by_contra hne; obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
  have hval := congr_fun ((grrRefinementClass_eq_some_iff hd W _ j).mp hj).2 j
  rw [hst j] at hval; simp only [↓reduceIte] at hval
  nlinarith [(div_eq_iff hden.ne').mp hval.symm, hlam]
private lemma inf_orbit_fiber_sum {d : ℕ} (hd : 3 ≤ d) {Y : Type*} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W)
    (heq : IsPermEquivariant W) {O : Finset Y} (hO_mem : O ∈ permOrbitsFinset d Y)
    (hm : 0 < orbitMass W O) (hgrr : ∃ σ : Equiv.Perm (Fin d), orbitTemplate W O
      (nonempty_of_mem_permOrbitsFinset hO_mem) = fun u ↦ singGRRTemplate d (σ u))
    (i j : Fin d) :
    ∑ y ∈ O.filter (fun y ↦ grrRefinementClass W y = some j), W i y = orbitMass W O *
      (if j = i then lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
       else 1 / (lambdaThreshold d + (d : ℝ) - 1)) := by
  classical
  let fib (k : Fin d) := O.filter (fun y ↦ grrRefinementClass W y = some k)
  have hfib_card (k : Fin d) : (fib k).card = (fib j).card := by
    have hm {a b} (σ : Equiv.Perm (Fin d)) {z} (hz : z ∈ fib a) (h : σ a = b) : σ • z ∈ fib b :=
      Finset.mem_filter.mpr ⟨(permOrbitOf_eq_self_of_mem hO_mem (Finset.mem_filter.mp hz).1) ▸
        smul_mem_permOrbitOf _ z, h ▸ grrRefinementClass_smul hd heq σ z a
        (Finset.mem_filter.mp hz).2⟩
    exact Finset.card_bij (fun y _ ↦ Equiv.swap k j • y)
      (fun _ hy ↦ hm _ hy (Equiv.swap_apply_left k j)) (fun _ _ _ _ h ↦ MulAction.injective _ h)
      (fun z hz ↦ ⟨(Equiv.swap k j).symm • z, hm _ hz (by simp), smul_inv_smul _ z⟩)
  have hpart : O = Finset.univ.biUnion fib := by
    ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, fib, Finset.mem_filter, true_and]
    exact ⟨fun hy ↦ Exists.elim (symbolTemplate_perm_singGRRTemplate_of_orbit heq hO_mem hgrr hy)
      fun τ hτ ↦ ⟨τ.symm ⟨0, by omega⟩, hy, grrRefinementClass_of_perm_singGRR hd W
        (orbit_rowAvgDist_pos heq hO_mem hy hm) hτ⟩, fun ⟨_, hy, _⟩ ↦ hy⟩
  have hO_card : (O.card : ℝ) = (d : ℝ) * ((fib j).card : ℝ) := by exact_mod_cast
    (show O.card = d * (fib j).card by
      rw [hpart, Finset.card_biUnion fun _ _ _ _ h ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ h
        (Option.some.inj ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
      simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  set hO := nonempty_of_mem_permOrbitsFinset hO_mem
  rw [Finset.sum_congr rfl fun y hy ↦ by
    rw [channel_eq_rowAvgDist_mul_symbolTemplate (by omega) hW i,
      rowAvgDist_eq_on_orbit heq hO_mem (Finset.mem_filter.mp hy).1 (orbitRep_mem O hO),
      ((grrRefinementClass_eq_some_iff hd W y j).mp (Finset.mem_filter.mp hy).2).2],
    Finset.sum_const, nsmul_eq_mul,
    orbitMass_eq_card_mul_rowAvgDist heq hO_mem (orbitRep_mem O hO), hO_card]
  by_cases hji : j = i <;> simp only [hji, ↓reduceIte] <;> ring

/-- Refinement-class characterization of optimal equivariant channels: equality forces
$C \le C_\ast(d)$, mass $C / C_\ast(d)$ on informative GRR-refinement orbits (and
$1 - C / C_\ast(d)$ on null orbits), and fiber aggregation to `augGRRChannel`. -/
theorem equivariant_opt_refinement_characterization {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    {C : ℝ} (hC : 0 < C) {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W) (heq : IsPermEquivariant W)
    (hbud : maxPairwiseChiSq W = C) (hS : 0 < orbitSignal W) (x : Fin n → Fin d)
    (hopt : fixedCompSqRisk W x (orbitProjectedEstimator W) = equivariantOptRisk d n C) :
    let P : Finset Y → Prop := fun O ↦
      0 < orbitMass W O ∧ ∃ hO : O.Nonempty, (d : ℝ) < orbitSumSq W O hO
    let infOrbits := @Finset.filter _ P (Classical.decPred P) (permOrbitsFinset d Y)
    let nullOrbits :=
      @Finset.filter _ (fun O ↦ ¬ P O) (Classical.decPred _) (permOrbitsFinset d Y)
    C ≤ criticalBudget d ∧
    (∑ O ∈ infOrbits, orbitMass W O = C / criticalBudget d ∧
     ∑ O ∈ nullOrbits, orbitMass W O = 1 - C / criticalBudget d) ∧
    (∀ y : Y,
      (∀ i : Fin d, W i y = rowAvgDist W y) ∨
      (∃ j : Fin d, 0 < rowAvgDist W y ∧
        (∀ i : Fin d, W i y = ((d : ℝ) * rowAvgDist W y) *
          (if j = i then lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
           else 1 / (lambdaThreshold d + (d : ℝ) - 1))) ∧
        ∃ τ : Equiv.Perm (Fin d), symbolTemplate W y = fun i ↦ singGRRTemplate d (τ i))) ∧
    (∀ (i : Fin d) (o : Option (Fin d)),
      ∑ y ∈ Finset.univ.filter (fun y ↦ grrRefinementClass W y = o), W i y =
        augGRRChannel d (C / criticalBudget d) (lambdaThreshold d) i o) := by
  intro P infOrbits nullOrbits
  have mem_inf {O} : O ∈ infOrbits ↔ O ∈ permOrbitsFinset d Y ∧ P O := by simp [infOrbits]
  have mem_null {O} : O ∈ nullOrbits ↔ O ∈ permOrbitsFinset d Y ∧ ¬ P O := by simp [nullOrbits]
  have hinf_sub : infOrbits ⊆ permOrbitsFinset d Y := fun _ hO ↦ (mem_inf.mp hO).1
  have hnull_sub : nullOrbits ⊆ permOrbitsFinset d Y := fun _ hO ↦ (mem_null.mp hO).1
  have horb := (equivariant_opt_risk_eq_iff hd hn hC hW hcs heq hbud hS x).mp hopt
  have hd3 : (3 : ℝ) ≤ d := (by exact_mod_cast hd); have hc_pos := criticalBudget_pos hd
  have hnull_all1 {O : Finset Y} (hO : O ∈ permOrbitsFinset d Y) (hm : 0 < orbitMass W O)
      (hnot : ¬ P O) : ∀ u, orbitTemplate W O (nonempty_of_mem_permOrbitsFinset hO) u = 1 :=
    (horb _ hO hm).resolve_right fun ⟨σ, hσ⟩ ↦ hnot ⟨hm, _, by
      by_contra! hle; have hBeq := le_antisymm hle (le_orbitSumSq (by omega) W _ _)
      rw [← tmplB_orbit, hσ, tmplB_perm] at hBeq; linarith [(singGRRTemplate_invariants hd).1]⟩
  have hinf_grr {O : Finset Y} (hO : O ∈ permOrbitsFinset d Y) (hP : P O) :
      ∃ σ : Equiv.Perm (Fin d), orbitTemplate W O (nonempty_of_mem_permOrbitsFinset hO) =
        fun u ↦ singGRRTemplate d (σ u) := (horb _ hO hP.1).resolve_left fun h1 ↦
    hP.2.choose_spec.ne' ((orbitSumSq_eq_iff_forall_eq_one (by omega) W _ hP.2.choose).mpr h1)
  have hmass_inf : ∑ O ∈ infOrbits, orbitMass W O = C / criticalBudget d := by
    refine (eq_div_iff hc_pos.ne').mpr ?_
    rw [Finset.sum_mul, ← hbud, orbit_maxPairwiseChiSq_eq (by omega) hW hcs heq,
      Finset.sum_congr rfl (g := fun O : {x // x ∈ permOrbitsFinset d Y} ↦
        if O.1 ∈ infOrbits then orbitMass W O.1 * criticalBudget d else 0) fun O _ ↦ ?_,
      Finset.sum_attach (permOrbitsFinset d Y) (fun O ↦ if O ∈ infOrbits
        then orbitMass W O * criticalBudget d else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hinf_sub]
    by_cases hmem : O.1 ∈ infOrbits <;> simp only [hmem, ↓reduceIte]
    · rcases hinf_grr O.2 (mem_inf.mp hmem).2 with ⟨_, hσ⟩
      rw [← tmplA_orbit W O.1 _, ← tmplB_orbit W O.1 _, hσ, tmplA_perm, tmplB_perm,
        singGRRTemplate_budget_eq hd]
    · rcases eq_or_lt_of_le (orbitMass_nonneg hW O.1) with hm0 | hm_pos
      · rw [← hm0, zero_mul]
      · have h1 := hnull_all1 O.2 hm_pos fun hP ↦ hmem (mem_inf.mpr ⟨O.2, hP⟩)
        have hA : orbitSumInv W O.1 (nonempty_of_mem_permOrbitsFinset O.2) = (d : ℝ) :=
          by rw [orbitSumInv_def]; simp_rw [h1, div_one]; simp
        rw [hA, (orbitSumSq_eq_iff_forall_eq_one (by omega) W O.1 _).mpr h1]; ring
  have hmass_null : ∑ O ∈ nullOrbits, orbitMass W O = 1 - C / criticalBudget d := by
    have htot := Finset.sum_sdiff hinf_sub (f := orbitMass W)
    rw [show permOrbitsFinset d Y \ infOrbits = nullOrbits from by
      ext O; simp only [Finset.mem_sdiff, mem_inf, mem_null]; tauto,
      sum_orbitMass_eq_one (by omega) hW] at htot; linarith
  have hCle : C ≤ criticalBudget d := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hinf_sub (fun O _ _ ↦ orbitMass_nonneg hW O)
    rwa [hmass_inf, sum_orbitMass_eq_one (by omega) hW, div_le_one hc_pos] at hle
  refine ⟨hCle, ⟨hmass_inf, hmass_null⟩, fun y ↦ ?_, fun i o ↦ ?_⟩
  · rcases eq_or_lt_of_le (rowAvgDist_nonneg hW y) with hμ0 | hμ_pos
    · exact Or.inl fun i ↦ by rw [← hμ0, (rowAvgDist_eq_zero_iff (by omega) hW y).mp hμ0.symm i]
    · set O := permOrbitOf (d := d) y; have hO := permOrbitOf_mem_permOrbitsFinset (d := d) y
      have hm_pos : 0 < orbitMass W O := orbitMass_eq_card_mul_rowAvgDist heq hO
        (self_mem_permOrbitOf y) ▸ mul_pos (Nat.cast_pos.mpr (permOrbitOf_nonempty y).card_pos)
          hμ_pos
      rcases horb O hO hm_pos with hall1 | hgrr
      · exact Or.inl (null_orbit_symbol_props hd hW heq hO hall1 (self_mem_permOrbitOf y)).1
      · obtain ⟨τ, hτ⟩ :=
          symbolTemplate_perm_singGRRTemplate_of_orbit heq hO hgrr (self_mem_permOrbitOf y)
        refine Or.inr ⟨τ.symm ⟨0, by omega⟩, hμ_pos, fun i ↦ ?_, τ, hτ⟩
        rw [channel_eq_rowAvgDist_mul_symbolTemplate (by omega) hW i, hτ]
        dsimp only; rw [perm_singGRRTemplate_eq_ite hd]; ring
  · have horb_split : ∑ y ∈ Finset.univ.filter (fun y ↦ grrRefinementClass W y = o), W i y =
        ∑ O ∈ permOrbitsFinset d Y, ∑ y ∈ O.filter (fun y ↦ grrRefinementClass W y = o),
          W i y := by
      simpa only [Finset.sum_filter] using sum_univ_eq_sum_permOrbitsFinset (d := d)
        (fun y ↦ if grrRefinementClass W y = o then W i y else 0)
    rw [horb_split]; cases o with
    | none =>
      rw [Finset.sum_congr rfl (g := fun O ↦ if O ∈ nullOrbits then orbitMass W O else 0)
        fun O hO ↦ by
          by_cases hnull : O ∈ nullOrbits <;> simp only [hnull, ↓reduceIte]
          · rcases eq_or_lt_of_le (orbitMass_nonneg hW O) with hm0 | hm_pos
            · rw [← hm0]; exact Finset.sum_eq_zero fun y hy ↦ (rowAvgDist_eq_zero_iff (by omega) hW
                y).mp (orbit_rowAvgDist_eq_zero heq hO (Finset.mem_filter.mp hy).1 hm0.symm) i
            · have hp (y) (hy : y ∈ O) := null_orbit_symbol_props hd hW heq hO
                (hnull_all1 hO hm_pos (mem_null.mp hnull).2) hy
              rw [Finset.filter_true_of_mem fun y hy ↦ (hp y hy).2, orbitMass_apply]
              exact Finset.sum_congr rfl fun y hy ↦ (hp y hy).1 i
          · exact Finset.sum_eq_zero fun y hy ↦ by
              have hP : P O := by_contra fun hn ↦ hnull (mem_null.mpr ⟨hO, hn⟩)
              obtain ⟨τ, hτ⟩ := symbolTemplate_perm_singGRRTemplate_of_orbit heq hO (hinf_grr hO hP)
                (Finset.mem_filter.mp hy).1
              exact absurd (grrRefinementClass_of_perm_singGRR hd W (orbit_rowAvgDist_pos heq hO
                (Finset.mem_filter.mp hy).1 hP.1) hτ) (by simp [(Finset.mem_filter.mp hy).2]),
        Finset.sum_ite_mem _ nullOrbits _, Finset.inter_eq_right.mpr hnull_sub,
        hmass_null, augGRRChannel_none]
    | some j =>
      rw [Finset.sum_congr rfl (g := fun O ↦ if O ∈ infOrbits then orbitMass W O *
          (if j = i then lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
           else 1 / (lambdaThreshold d + (d : ℝ) - 1)) else 0) fun O hO ↦ by
        by_cases hinf : O ∈ infOrbits <;> simp only [hinf, ↓reduceIte]
        · exact inf_orbit_fiber_sum hd hW heq hO (mem_inf.mp hinf).2.1
            (hinf_grr hO (mem_inf.mp hinf).2) i j
        · refine Finset.sum_eq_zero fun y hy ↦ False.elim ?_
          have ⟨hyO, hycls⟩ := Finset.mem_filter.mp hy
          rcases eq_or_lt_of_le (orbitMass_nonneg hW O) with hm0 | hm_pos
          · linarith [((grrRefinementClass_eq_some_iff hd W y j).mp hycls).1,
              orbit_rowAvgDist_eq_zero heq hO hyO hm0.symm]
          · exact absurd (null_orbit_symbol_props hd hW heq hO (hnull_all1 hO hm_pos
              fun hP ↦ hinf (mem_inf.mpr ⟨hO, hP⟩)) hyO).2 (by simp [hycls]),
        Finset.sum_ite_mem _ infOrbits _, Finset.inter_eq_right.mpr hinf_sub,
        ← Finset.sum_mul, hmass_inf, augGRRChannel_some]

end TheoremEquivariantOpt

/-! ### Ordered-Pair Orbits and Three-Level Templates -/

section OrderedPairOrbits

/-- Canonical type of ordered distinct pairs $(i, j)$ with $i \ne j$ in $\mathrm{Fin}\,d$. -/
@[ext] structure OrderedPair (d : ℕ) where
  /-- First coordinate. -/ fst : Fin d
  /-- Second coordinate. -/ snd : Fin d
  /-- Distinctness $i \ne j$. -/ ne : fst ≠ snd
deriving DecidableEq
/-- Finiteness of `OrderedPair d` via its equivalence with `{p : Fin d × Fin d // p.1 ≠ p.2}`. -/
scoped instance instFintypeOrderedPair (d : ℕ) :
    Fintype (OrderedPair d) :=
  Fintype.ofEquiv {p : Fin d × Fin d // p.1 ≠ p.2}
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun p ↦ ⟨(p.fst, p.snd), p.ne⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Diagonal action of $S_d$ on `OrderedPair d`. -/
scoped instance instMulActionPermOrderedPair (d : ℕ) :
    MulAction (Equiv.Perm (Fin d)) (OrderedPair d) where
  smul π p := ⟨π p.fst, π p.snd, π.injective.ne p.ne⟩
  one_smul _ := OrderedPair.ext rfl rfl; mul_smul _ _ _ := OrderedPair.ext rfl rfl
@[simp, grind =] lemma orderedPair_smul_fst {d : ℕ} (π : Equiv.Perm (Fin d))
    (p : OrderedPair d) : (π • p).fst = π p.fst := by rfl
@[simp, grind =] lemma orderedPair_smul_snd {d : ℕ} (π : Equiv.Perm (Fin d))
    (p : OrderedPair d) : (π • p).snd = π p.snd := by rfl

/-- $S_d$ acts transitively on `OrderedPair d`. -/
theorem orderedPair_permOrbitOf_eq_univ {d : ℕ} (p : OrderedPair d) :
    permOrbitOf (d := d) p = Finset.univ := by
  ext q; simp only [mem_permOrbitOf_iff, Finset.mem_univ, iff_true]
  let σ₁ := Equiv.swap p.fst q.fst
  have hb' : σ₁ p.snd ≠ q.fst := by simpa [σ₁] using σ₁.injective.ne p.ne.symm
  refine ⟨Equiv.swap (σ₁ p.snd) q.snd * σ₁, OrderedPair.ext ?_ (Equiv.swap_apply_left _ _)⟩
  simp [σ₁, Equiv.swap_apply_of_ne_of_ne hb'.symm q.ne]

/-- For $d \ge 2$, `OrderedPair d` decomposes into the single $S_d$-orbit `Finset.univ`. -/
theorem permOrbitsFinset_orderedPair {d : ℕ} (hd : 2 ≤ d) :
    permOrbitsFinset d (OrderedPair d) = {Finset.univ} := by
  ext O; simp only [mem_permOrbitsFinset_iff, Finset.mem_singleton]
  let p₀ : OrderedPair d := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  exact ⟨fun ⟨p, hp⟩ ↦ hp.symm.trans (orderedPair_permOrbitOf_eq_univ p),
    fun hO ↦ ⟨p₀, (orderedPair_permOrbitOf_eq_univ p₀).trans hO.symm⟩⟩

/-- Three-level ordered-pair template $a = (u, v, w, \dots, w)$ on $\mathrm{Fin}\,d$. -/
def orderedPairTemplate (d : ℕ) (u v w : ℝ) (x : Fin d) : ℝ :=
  if x.1 = 0 then u else if x.1 = 1 then v else w
lemma orderedPairTemplate_def (d : ℕ) (u v w : ℝ) : orderedPairTemplate d u v w =
    fun x : Fin d ↦ if x.1 = 0 then u else if x.1 = 1 then v else w := by rfl
@[simp, grind =] lemma orderedPairTemplate_apply (d : ℕ) (u v w : ℝ) (x : Fin d) :
    orderedPairTemplate d u v w x = if x.1 = 0 then u else if x.1 = 1 then v else w := by rfl
/-- Ordered-pair signal $S_{\mathrm{op}} := (u^2 + v^2 + (d - 2)w^2 - d) / (d(d - 1))$. -/
noncomputable def orderedPairSignal (d : ℕ) (u v w : ℝ) : ℝ :=
  (u ^ 2 + v ^ 2 + ((d : ℝ) - 2) * w ^ 2 - (d : ℝ)) / ((d : ℝ) * ((d : ℝ) - 1))
lemma orderedPairSignal_def (d : ℕ) (u v w : ℝ) : orderedPairSignal d u v w =
    (u ^ 2 + v ^ 2 + ((d : ℝ) - 2) * w ^ 2 - (d : ℝ)) / ((d : ℝ) * ((d : ℝ) - 1)) := by rfl
/-- Ordered-pair budget $C_{\mathrm{op}}$. -/
noncomputable def orderedPairBudget (d : ℕ) (u v w : ℝ) : ℝ :=
  ((1 / u + 1 / v + ((d : ℝ) - 2) / w) * (u ^ 2 + v ^ 2 + ((d : ℝ) - 2) * w ^ 2) -
    (d : ℝ) ^ 2) / ((d : ℝ) * ((d : ℝ) - 1))
lemma orderedPairBudget_def (d : ℕ) (u v w : ℝ) : orderedPairBudget d u v w =
    ((1 / u + 1 / v + ((d : ℝ) - 2) / w) * (u ^ 2 + v ^ 2 + ((d : ℝ) - 2) * w ^ 2) -
      (d : ℝ) ^ 2) / ((d : ℝ) * ((d : ℝ) - 1)) := by rfl
private lemma sum_orderedPairTemplate_comp {d : ℕ} (hd : 3 ≤ d) (u v w : ℝ) (f : ℝ → ℝ) :
    ∑ x : Fin d, f (orderedPairTemplate d u v w x) = f u + f v + ((d : ℝ) - 2) * f w := by
  let z0 : Fin d := ⟨0, by omega⟩; let z1 : Fin d := ⟨1, by omega⟩
  have hterm (x : Fin d) : f (orderedPairTemplate d u v w x) =
      f w + (if x = z0 then f u - f w else 0) + if x = z1 then f v - f w else 0 := by
    rw [orderedPairTemplate_apply]; by_cases hx0 : x = z0
    · subst hx0; simp [z0, z1]
    · by_cases hx1 : x = z1
      · subst hx1; simp [z0, z1]
      · simp [show x.1 ≠ 0 from fun h ↦ hx0 (Fin.ext h),
          show x.1 ≠ 1 from fun h ↦ hx1 (Fin.ext h), hx0, hx1]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_orderedPairTemplate {d : ℕ} (hd : 3 ≤ d) (u v w : ℝ) :
    ∑ x : Fin d, orderedPairTemplate d u v w x = u + v + ((d : ℝ) - 2) * w :=
  sum_orderedPairTemplate_comp hd u v w id
lemma tmplB_orderedPairTemplate {d : ℕ} (hd : 3 ≤ d) (u v w : ℝ) :
    tmplB (orderedPairTemplate d u v w) = u ^ 2 + v ^ 2 + ((d : ℝ) - 2) * w ^ 2 :=
  (tmplB_def _).trans (sum_orderedPairTemplate_comp hd u v w (· ^ 2))
lemma tmplA_orderedPairTemplate {d : ℕ} (hd : 3 ≤ d) (u v w : ℝ) :
    tmplA (orderedPairTemplate d u v w) = 1 / u + 1 / v + ((d : ℝ) - 2) / w :=
  by rw [tmplA_def, sum_orderedPairTemplate_comp hd u v w (1 / ·), mul_one_div]
lemma orderedPairSignal_eq_tmplB {d : ℕ} (hd : 3 ≤ d) (u v w : ℝ) : orderedPairSignal d u v w =
    (tmplB (orderedPairTemplate d u v w) - (d : ℝ)) / ((d : ℝ) * ((d : ℝ) - 1)) :=
  by rw [orderedPairSignal_def, tmplB_orderedPairTemplate hd]
lemma orderedPairBudget_eq_tmplAB {d : ℕ} (hd : 3 ≤ d) (u v w : ℝ) :
    orderedPairBudget d u v w = (tmplA (orderedPairTemplate d u v w) *
      tmplB (orderedPairTemplate d u v w) - (d : ℝ) ^ 2) / ((d : ℝ) * ((d : ℝ) - 1)) :=
  by rw [orderedPairBudget_def, tmplA_orderedPairTemplate hd, tmplB_orderedPairTemplate hd]

/-- Any $S_d$-equivariant channel on `OrderedPair d` ($d \ge 3$) has three-level template
`orderedPairTemplate d u v w`, signal `orderedPairSignal`, and budget `orderedPairBudget`. -/
theorem orderedPair_channel_template_and_invariants {d : ℕ} (hd : 3 ≤ d)
    {W : Fin d → OrderedPair d → ℝ} (hW : IsDiscreteMarkovKernel W)
    (hcs : HasCommonSupport W) (heq : IsPermEquivariant W) :
    let p₀ : OrderedPair d := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    let u := symbolTemplate W p₀ ⟨0, by omega⟩; let v := symbolTemplate W p₀ ⟨1, by omega⟩
    let w := symbolTemplate W p₀ ⟨2, by omega⟩
    (0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + ((d : ℝ) - 2) * w = (d : ℝ)) ∧
    symbolTemplate W p₀ = orderedPairTemplate d u v w ∧
    orbitSignal W = orderedPairSignal d u v w ∧
    (∀ a b : Fin d, a ≠ b → pairwiseChiSq W a b = orderedPairBudget d u v w) ∧
    maxPairwiseChiSq W = orderedPairBudget d u v w := by
  intro p₀ u v w
  have hst_eq : symbolTemplate W p₀ = orderedPairTemplate d u v w := by
    ext x; rw [orderedPairTemplate_apply]; split_ifs with hx0 hx1
    · exact congrArg (symbolTemplate W p₀) (Fin.ext hx0)
    · exact congrArg (symbolTemplate W p₀) (Fin.ext hx1)
    · let π := Equiv.swap (⟨2, by omega⟩ : Fin d) x
      have hp : π • p₀ = p₀ := OrderedPair.ext
        (Equiv.swap_apply_of_ne_of_ne (by simp [p₀, Fin.ext_iff]) fun h ↦
          hx0 (congrArg Fin.val h).symm)
        (Equiv.swap_apply_of_ne_of_ne (by simp [p₀, Fin.ext_iff]) fun h ↦
          hx1 (congrArg Fin.val h).symm)
      simpa [w, π, hp, Equiv.symm_swap] using symbolTemplate_smul heq π p₀ x
  have hsum : u + v + ((d : ℝ) - 2) * w = (d : ℝ) := by
    rw [← sum_orderedPairTemplate hd u v w, ← hst_eq]
    exact sum_symbolTemplate_eq (by omega) W p₀
  have horb := permOrbitsFinset_orderedPair (d := d) (by omega)
  have huniv_ne : (Finset.univ : Finset (OrderedPair d)).Nonempty := ⟨p₀, Finset.mem_univ _⟩
  have hm1 : orbitMass W Finset.univ = 1 :=
    by simpa [horb] using sum_orbitMass_eq_one (by omega) hW (Y := OrderedPair d)
  obtain ⟨π, hπ⟩ := mem_permOrbitOf_iff.mp (show orbitRep Finset.univ huniv_ne ∈ permOrbitOf p₀
    by rw [orderedPair_permOrbitOf_eq_univ p₀]; exact Finset.mem_univ _)
  have hπ' : orbitTemplate W Finset.univ huniv_ne =
      fun x ↦ orderedPairTemplate d u v w (π.symm x) :=
    funext fun x ↦ by rw [orbitTemplate_apply, ← hπ, symbolTemplate_smul heq, hst_eq]
  have hatt : (permOrbitsFinset d (OrderedPair d)).attach =
      {⟨Finset.univ, horb ▸ Finset.mem_singleton_self _⟩} :=
    by ext ⟨O, hO⟩; simpa using Finset.mem_singleton.mp (horb ▸ hO)
  have hchi_eq (a b : Fin d) (hab : a ≠ b) : pairwiseChiSq W a b = orderedPairBudget d u v w := by
    rw [orbit_pairwiseChiSq_eq (by omega) hW hcs heq hab, orderedPairBudget_eq_tmplAB hd, hatt,
      Finset.sum_singleton, hm1, one_mul, ← tmplA_orbit, ← tmplB_orbit, hπ', tmplA_perm,
      tmplB_perm]
  refine ⟨⟨symbolTemplate_pos (by omega) hW hcs p₀ _, symbolTemplate_pos (by omega) hW hcs p₀ _,
    symbolTemplate_pos (by omega) hW hcs p₀ _, hsum⟩, hst_eq, ?_, hchi_eq,
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let ⟨a, b, hab, hmax⟩ := exists_eq_maxPairwiseChiSq W; hmax ▸ hchi_eq a b hab⟩
  rw [orbitSignal_def, orderedPairSignal_eq_tmplB hd, hatt, Finset.sum_singleton, hm1, one_mul,
    ← tmplB_orbit, hπ', tmplB_perm]

/-- Ordered-pair slope bound for $d \ge 3$ and GRR collapse characterization
($u = w$, $v = w$, or at $d = 3$ also $u = v$). -/
theorem orderedPair_slope_le_and_eq_iff {d : ℕ} (hd : 3 ≤ d) {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hsum : u + v + ((d : ℝ) - 2) * w = (d : ℝ)) (hS : 0 < orderedPairSignal d u v w) :
    orderedPairSignal d u v w / orderedPairBudget d u v w ≤
      1 / ((d : ℝ) + 2 * lambdaThreshold d) ∧
    (orderedPairSignal d u v w / orderedPairBudget d u v w =
      1 / ((d : ℝ) + 2 * lambdaThreshold d) ↔
      (u = w ∨ v = w ∨ (d = 3 ∧ u = v)) ∧ ∃ σ : Equiv.Perm (Fin d),
        orderedPairTemplate d u v w = fun x ↦ singGRRTemplate d (σ x)) := by
  let a := orderedPairTemplate d u v w
  have ha_pos (i : Fin d) : 0 < a i :=
    by dsimp [a]; rw [orderedPairTemplate_apply]; split_ifs <;> assumption
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd)
  have hdd1 : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  have hB_gt : (d : ℝ) < tmplB a :=
    by rw [orderedPairSignal_eq_tmplB hd] at hS; linarith [(div_pos_iff_of_pos_right hdd1).mp hS]
  have hslope :=
    template_slope_le_and_eq_iff hd ha_pos ((sum_orderedPairTemplate hd u v w).trans hsum) hB_gt
  rw [orderedPairSignal_eq_tmplB hd, orderedPairBudget_eq_tmplAB hd,
    div_div_div_cancel_right₀ hdd1.ne']
  refine ⟨hslope.1, hslope.2.trans ⟨fun ⟨σ, hσ⟩ ↦ ⟨?_, σ, hσ⟩, fun ⟨_, h⟩ ↦ h⟩⟩
  let x0 := σ.symm ⟨0, by omega⟩
  have hβ (k : ℕ) (hk : k < d := by omega) (hne : k ≠ x0.1 := by omega) :
      a ⟨k, hk⟩ = (d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1) := by
    rw [congr_fun hσ ⟨k, hk⟩, singGRRTemplate_apply, ite_eq_right_iff.mpr fun h0 ↦
      absurd (congrArg Fin.val (σ.symm_apply_eq.mpr
        (Fin.ext h0.symm : ⟨0, by omega⟩ = σ ⟨k, hk⟩))).symm hne]
  have ha0 : a ⟨0, by omega⟩ = u := by simp [a]
  have ha1 : a ⟨1, by omega⟩ = v := by simp [a]
  have ha2 : a ⟨2, by omega⟩ = w := by simp [a]
  by_cases h0 : x0.1 = 0
  · exact Or.inr (Or.inl (by rw [← ha1, ← ha2, hβ 1, hβ 2]))
  · by_cases h1 : x0.1 = 1
    · exact Or.inl (by rw [← ha0, ← ha2, hβ 0, hβ 2])
    · by_cases hd3_eq : d = 3
      · exact Or.inr (Or.inr ⟨hd3_eq, by rw [← ha0, ← ha1, hβ 0, hβ 1]⟩)
      · refine Or.inl ?_; rw [← ha0, hβ 0]
        by_cases h2 : x0.1 = 2
        · rw [← show a ⟨3, by omega⟩ = w by simp [a], hβ 3]
        · rw [← ha2, hβ 2]

/-- For $d \ge 4$, equality in `orderedPair_slope_le_and_eq_iff` forces $u = w \lor v = w$. -/
theorem orderedPair_slope_eq_iff_four_le {d : ℕ} (hd : 4 ≤ d) {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hsum : u + v + ((d : ℝ) - 2) * w = (d : ℝ)) (hS : 0 < orderedPairSignal d u v w) :
    orderedPairSignal d u v w / orderedPairBudget d u v w =
      1 / ((d : ℝ) + 2 * lambdaThreshold d) ↔ (u = w ∨ v = w) ∧ ∃ σ : Equiv.Perm (Fin d),
        orderedPairTemplate d u v w = fun x ↦ singGRRTemplate d (σ x) := by
  simpa [show d ≠ 3 by omega] using
    (orderedPair_slope_le_and_eq_iff (by omega) hu hv hw hsum hS).2

/-- At $d = 3$, the third collapse $u = v$ with $w / u = \sqrt{2}$ also attains optimal slope
while $u \ne w$ and $v \ne w$. -/
theorem orderedPair_d3_third_collapse :
    let u := singGRRTemplate 3 ⟨1, by omega⟩; let v := singGRRTemplate 3 ⟨1, by omega⟩
    let w := singGRRTemplate 3 ⟨0, by omega⟩
    (0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + ((3 : ℝ) - 2) * w = (3 : ℝ)) ∧
    0 < orderedPairSignal 3 u v w ∧ orderedPairSignal 3 u v w / orderedPairBudget 3 u v w =
      1 / ((3 : ℝ) + 2 * lambdaThreshold 3) ∧ (u = v ∧ u ≠ w ∧ v ≠ w) := by
  intro u v w; let σ : Equiv.Perm (Fin 3) := Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩
  have htmpl : orderedPairTemplate 3 u v w = fun x ↦ singGRRTemplate 3 (σ x) := by
    ext x; fin_cases x <;>
      simp [orderedPairTemplate_apply, u, v, w, σ, Equiv.swap_apply_of_ne_of_ne]
  have hinv := singGRRTemplate_invariants (d := 3) (by omega)
  have hsum : u + v + ((3 : ℝ) - 2) * w = (3 : ℝ) := by
    have hs := sum_orderedPairTemplate (d := 3) (by omega) u v w
    rw [htmpl, Equiv.sum_comp σ, sum_singGRRTemplate (by omega)] at hs
    norm_num at hs; linarith
  have hlam := one_lt_lambdaThreshold (by omega : 3 ≤ 3)
  have hden : lambdaThreshold 3 + (3 : ℝ) - 1 ≠ 0 := by linarith
  have hne : u ≠ w := fun heq ↦ by
    simp only [u, w, singGRRTemplate_apply, Nat.one_ne_zero, ↓reduceIte, Nat.cast_ofNat] at heq
    linarith [mul_right_cancel₀ hden ((div_eq_div_iff hden hden).mp heq)]
  refine ⟨⟨singGRRTemplate_pos (by omega) _, singGRRTemplate_pos (by omega) _,
    singGRRTemplate_pos (by omega) _, hsum⟩, ?_, ?_, rfl, hne, hne⟩
  · rw [orderedPairSignal_eq_tmplB (by omega), htmpl, tmplB_perm]
    exact div_pos (sub_pos.mpr hinv.1) (by norm_num)
  · rw [orderedPairSignal_eq_tmplB (by omega), orderedPairBudget_eq_tmplAB (by omega), htmpl,
      tmplA_perm, tmplB_perm, div_div_div_cancel_right₀ (by norm_num), hinv.2.2]; norm_num

end OrderedPairOrbits

end Papers.arxiv_2603_18080
