module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_30877.DualChainInstance
public import Papers.arxiv_2609_30877.OracleModel
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stochastic Dual Probability Zero-Chain Lower Bound

Formalizes Sections 4.3–4.5 and Appendix C of Qihao Zhou, "Tight Stochastic Condition-Number
Dependence in Nonconvex-Strongly-Concave Minimax Optimization" (`arXiv:2609.30877v1`), constructing
the Bernoulli dual-concealment oracle on `hardProblem L μ Δ ε` and proving the unconditional
$\Omega(L \Delta \varepsilon^{-2} + \kappa L \Delta \sigma^2 \varepsilon^{-4})$ primal-gradient
lower bound over `InClassF L μ Δ` under standard Lean axioms:

1. **Frontier coordinate and concealment vector**: `largestNonzeroPrimal`
   $j(x)$ and `concealVec` $v(x)$ isolating the dual gradient component at the active link.
2. **Bernoulli reveal probability and oracle**: `revealProb` $p = e^2 c^2 / (e^2 c^2 +
\sigma^2)$, `hardOracle`, and
   primal determinism `hardOracle_isPrimalDeterministic`.
3. **Dual probability zero-chain invariant**: `discoveredPrimalCount` $P_t(\omega)$ and the
trajectory bound
   `frontier_le_one_add_sum_bernoulli` $P_N(\omega) \le 1 + \sum_{t=0}^{N-1} \xi^t(\omega)$.
4. **Primal-gradient lower bound**: `c_lower`, `primal_grad_lower_bound`, and
   `worstCaseGradComplexity_inClassF_lower_bound`.

## Main declarations

* `Papers.arxiv_2609_30877.largestNonzeroPrimal`, `Papers.arxiv_2609_30877.concealVec`
* `Papers.arxiv_2609_30877.revealProb`, `Papers.arxiv_2609_30877.hardOracle`,
  `Papers.arxiv_2609_30877.hardOracle_isPrimalDeterministic`
* `Papers.arxiv_2609_30877.discoveredPrimalCount`,
  `Papers.arxiv_2609_30877.frontier_le_one_add_sum_bernoulli`
* `Papers.arxiv_2609_30877.c_lower`, `Papers.arxiv_2609_30877.primal_grad_lower_bound`,
  `Papers.arxiv_2609_30877.worstCaseGradComplexity_inClassF_lower_bound`

## Source correspondence

* `\label{eq:v}` (`main.tex`, lines 375–386): `largestNonzeroPrimal`, `concealVec`.
* `\label{eq:p}`, `\label{lem:oracle}` (`main.tex`, lines 387–413):
  `revealProb`, `hardOracle`, `hardOracle_isPrimalDeterministic`.
* `\label{lem:progress}`, `\label{app:progress}` (`main.tex`, lines 421–450
  and 716–741): `discoveredPrimalCount`, `frontier_le_one_add_sum_bernoulli`.
* `\label{thm:lower}`, `\label{eq:lower-budget}` (`main.tex`, lines 240–253
  and 451–476): `c_lower`, `primal_grad_lower_bound`,
  `worstCaseGradComplexity_inClassF_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2609_30877

/-! ### 1. Largest Nonzero Primal Coordinate and Dual Concealment Vector -/

section ConcealmentVector

/-- Largest 1-indexed nonzero primal coordinate `j(x) ∈ {0, ..., T}` (`0` if `x = 0`, else
`1 + max {i : Fin T | x i ≠ 0}`). -/
def largestNonzeroPrimal {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) : ℕ :=
  let S : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ x i ≠ 0
  if h : S.Nonempty then (S.max' h).1 + 1 else 0

@[simp] theorem largestNonzeroPrimal_zero {T : ℕ} :
    largestNonzeroPrimal (0 : EuclideanSpace ℝ (Fin T)) = 0 := by simp [largestNonzeroPrimal]

theorem largestNonzeroPrimal_le {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) :
    largestNonzeroPrimal x ≤ T := by
  dsimp only [largestNonzeroPrimal]; split_ifs with h
  · exact Nat.succ_le_of_lt ((Finset.univ.filter fun i : Fin T ↦ x i ≠ 0).max' h).2
  · exact Nat.zero_le T

theorem apply_eq_zero_of_largestNonzeroPrimal_le {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    {i : Fin T} (hi : largestNonzeroPrimal x ≤ i.1) : x i = 0 := by
  by_contra hne
  let S : Finset (Fin T) := Finset.univ.filter fun k : Fin T ↦ x k ≠ 0
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
  have hle : i.1 ≤ (S.max' hS).1 :=
    Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  have hval : largestNonzeroPrimal x = (S.max' hS).1 + 1 := by
    dsimp only [largestNonzeroPrimal]; exact dite_eq_left hS
  omega

theorem largestNonzeroPrimal_le_iff {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {P : ℕ} :
    largestNonzeroPrimal x ≤ P ↔ ∀ i : Fin T, P ≤ i.1 → x i = 0 := by
  refine ⟨fun hP i hi ↦ apply_eq_zero_of_largestNonzeroPrimal_le (hP.trans hi), fun hzero ↦ ?_⟩
  dsimp only [largestNonzeroPrimal]; split_ifs with h
  · have hmem := Finset.mem_filter.mp (Finset.max'_mem _ h)
    by_contra hlt; exact hmem.2 (hzero _ (by omega))
  · exact Nat.zero_le P

theorem apply_largestNonzeroPrimal_sub_one_ne_zero {T : ℕ} {x : EuclideanSpace ℝ (Fin T)}
    (hj : 1 ≤ largestNonzeroPrimal x) :
    x ⟨largestNonzeroPrimal x - 1, by have := largestNonzeroPrimal_le x; omega⟩ ≠ 0 := by
  let S : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ x i ≠ 0
  have hS : S.Nonempty := by
    by_contra hemp
    have h0 : largestNonzeroPrimal x = 0 := by
      dsimp only [largestNonzeroPrimal]; exact dite_eq_right hemp
    omega
  have hval : largestNonzeroPrimal x = (S.max' hS).1 + 1 := by
    dsimp only [largestNonzeroPrimal]; exact dite_eq_left hS
  have hidx : (⟨largestNonzeroPrimal x - 1, by have := largestNonzeroPrimal_le x; omega⟩ : Fin T) =
      S.max' hS := by ext; simp [hval]
  rw [hidx]; exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).2

theorem largestNonzeroPrimal_eq_of_ne_zero_of_forall {T j : ℕ}
    {x : EuclideanSpace ℝ (Fin T)} (hj1 : 1 ≤ j) (hjT : j ≤ T)
    (hne : x ⟨j - 1, by omega⟩ ≠ 0) (hzero : ∀ i : Fin T, j ≤ i.1 → x i = 0) :
    largestNonzeroPrimal x = j := by
  refine le_antisymm (largestNonzeroPrimal_le_iff.mpr hzero) ?_
  by_contra hlt; exact hne (apply_eq_zero_of_largestNonzeroPrimal_le (by dsimp; omega))

private lemma measurable_largestNonzeroPrimal {T : ℕ} : Measurable (@largestNonzeroPrimal T) := by
  have hle_meas (m : ℕ) :
      MeasurableSet {x : EuclideanSpace ℝ (Fin T) | largestNonzeroPrimal x ≤ m} := by
    have heq : {x : EuclideanSpace ℝ (Fin T) | largestNonzeroPrimal x ≤ m} =
        ⋂ (i : Fin T) (_ : m ≤ i.1), {x : EuclideanSpace ℝ (Fin T) | x i = 0} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; exact largestNonzeroPrimal_le_iff
    rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (isClosed_singleton.preimage (PiLp.continuous_apply (p := 2)
        (β := fun _ : Fin T ↦ ℝ) i)).measurableSet
  intro s _
  have heq : (@largestNonzeroPrimal T) ⁻¹' s =
      ⋃ k ∈ s, {x : EuclideanSpace ℝ (Fin T) | largestNonzeroPrimal x = k} := by ext x; simp
  rw [heq]; refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  rcases k with _ | k
  · convert hle_meas 0 using 1; ext x; simp
  · have heqk : {x : EuclideanSpace ℝ (Fin T) | largestNonzeroPrimal x = k + 1} =
        {x | largestNonzeroPrimal x ≤ k + 1} \ {x | largestNonzeroPrimal x ≤ k} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; omega
    rw [heqk]; exact (hle_meas (k + 1)).diff (hle_meas k)

/-- Concealment vector `v(x) ∈ ℝ^{2(T - 1)}`:
`c (ψ(u_j) e_{y_j^+} + ψ(-u_j) e_{y_j^-})` when `1 ≤ j = j(x) ≤ T - 1`, and `0` otherwise. -/
def concealVec (L μ Δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) :=
  let T := T_inst L Δ ε
  let j := largestNonzeroPrimal x
  if hj : 1 ≤ j ∧ j ≤ T - 1 then
    let u_j := ((lam_inst L ε)⁻¹ • x) ⟨j - 1, by omega⟩
    let idx : Fin (T - 1) := ⟨j - 1, by omega⟩
    c_inst L μ ε •
      (chainPsi u_j • EuclideanSpace.single (dualPlusIdx T idx) 1 +
        chainPsi (-u_j) • EuclideanSpace.single (dualMinusIdx T idx) 1)
  else 0

@[simp]
theorem concealVec_zero (L μ Δ ε : ℝ) :
    concealVec L μ Δ ε 0 = 0 := by
  simp [concealVec]

private lemma dualPlusIdx_inj {T : ℕ} {i j : Fin (T - 1)} :
    dualPlusIdx T i = dualPlusIdx T j ↔ i = j :=
  ⟨fun h ↦ by cases (dualEquiv T).injective h; rfl, congrArg _⟩

private lemma dualMinusIdx_inj {T : ℕ} {i j : Fin (T - 1)} :
    dualMinusIdx T i = dualMinusIdx T j ↔ i = j :=
  ⟨fun h ↦ by cases (dualEquiv T).injective h; rfl, congrArg _⟩

private lemma dualPlus_single_plus {T : ℕ} (i j : Fin (T - 1)) :
    dualPlus (EuclideanSpace.single (dualPlusIdx T j) (1 : ℝ)) i = if i = j then 1 else 0 := by
  change (EuclideanSpace.single (dualPlusIdx T j) (1 : ℝ)) (dualPlusIdx T i) = _
  simp only [PiLp.single_apply, dualPlusIdx_inj]

private lemma dualPlus_single_minus {T : ℕ} (i j : Fin (T - 1)) :
    dualPlus (EuclideanSpace.single (dualMinusIdx T j) (1 : ℝ)) i = 0 := by
  change (EuclideanSpace.single (dualMinusIdx T j) (1 : ℝ)) (dualPlusIdx T i) = 0
  have hne : dualPlusIdx T i ≠ dualMinusIdx T j := fun h ↦ by cases (dualEquiv T).injective h
  simp [hne]

private lemma dualMinus_single_plus {T : ℕ} (i j : Fin (T - 1)) :
    dualMinus (EuclideanSpace.single (dualPlusIdx T j) (1 : ℝ)) i = 0 := by
  change (EuclideanSpace.single (dualPlusIdx T j) (1 : ℝ)) (dualMinusIdx T i) = 0
  have hne : dualMinusIdx T i ≠ dualPlusIdx T j := fun h ↦ by cases (dualEquiv T).injective h
  simp [hne]

private lemma dualMinus_single_minus {T : ℕ} (i j : Fin (T - 1)) :
    dualMinus (EuclideanSpace.single (dualMinusIdx T j) (1 : ℝ)) i = if i = j then 1 else 0 := by
  change (EuclideanSpace.single (dualMinusIdx T j) (1 : ℝ)) (dualMinusIdx T i) = _
  simp only [PiLp.single_apply, dualMinusIdx_inj]

theorem dualPlus_concealVec_of_eq (L μ Δ ε : ℝ)
    {x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))}
    (hj1 : 1 ≤ largestNonzeroPrimal x) (hjT : largestNonzeroPrimal x ≤ T_inst L Δ ε - 1)
    {i : Fin (T_inst L Δ ε - 1)} (hi : i.1 = largestNonzeroPrimal x - 1) :
    dualPlus (concealVec L μ Δ ε x) i =
      c_inst L μ ε * chainPsi (((lam_inst L ε)⁻¹ • x) ⟨i.1, by omega⟩) := by
  have hj : 1 ≤ largestNonzeroPrimal x ∧ largestNonzeroPrimal x ≤ T_inst L Δ ε - 1 := ⟨hj1, hjT⟩
  have hidx : (⟨largestNonzeroPrimal x - 1, by omega⟩ : Fin (T_inst L Δ ε - 1)) = i :=
    Fin.ext hi.symm
  have hidxT : (⟨largestNonzeroPrimal x - 1, by omega⟩ : Fin (T_inst L Δ ε)) = ⟨i.1, by omega⟩ :=
    Fin.ext hi.symm
  simp [concealVec, hj, hidx, hidxT, dualPlus_single_plus, dualPlus_single_minus]

theorem dualMinus_concealVec_of_eq (L μ Δ ε : ℝ)
    {x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))}
    (hj1 : 1 ≤ largestNonzeroPrimal x) (hjT : largestNonzeroPrimal x ≤ T_inst L Δ ε - 1)
    {i : Fin (T_inst L Δ ε - 1)} (hi : i.1 = largestNonzeroPrimal x - 1) :
    dualMinus (concealVec L μ Δ ε x) i =
      c_inst L μ ε * chainPsi (-((lam_inst L ε)⁻¹ • x) ⟨i.1, by omega⟩) := by
  have hj : 1 ≤ largestNonzeroPrimal x ∧ largestNonzeroPrimal x ≤ T_inst L Δ ε - 1 := ⟨hj1, hjT⟩
  have hidx : (⟨largestNonzeroPrimal x - 1, by omega⟩ : Fin (T_inst L Δ ε - 1)) = i :=
    Fin.ext hi.symm
  have hidxT : (⟨largestNonzeroPrimal x - 1, by omega⟩ : Fin (T_inst L Δ ε)) = ⟨i.1, by omega⟩ :=
    Fin.ext hi.symm
  simp [concealVec, hj, hidx, hidxT, dualMinus_single_plus, dualMinus_single_minus]

theorem dualPlus_concealVec_of_ne (L μ Δ ε : ℝ)
    {x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))}
    {i : Fin (T_inst L Δ ε - 1)} (hi : i.1 ≠ largestNonzeroPrimal x - 1) :
    dualPlus (concealVec L μ Δ ε x) i = 0 := by
  dsimp only [concealVec]; split_ifs with hj
  · have hne : i ≠ ⟨largestNonzeroPrimal x - 1, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp [dualPlus_single_plus, dualPlus_single_minus, hne]
  · simp

theorem dualMinus_concealVec_of_ne (L μ Δ ε : ℝ)
    {x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))}
    {i : Fin (T_inst L Δ ε - 1)} (hi : i.1 ≠ largestNonzeroPrimal x - 1) :
    dualMinus (concealVec L μ Δ ε x) i = 0 := by
  dsimp only [concealVec]; split_ifs with hj
  · have hne : i ≠ ⟨largestNonzeroPrimal x - 1, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp [dualMinus_single_plus, dualMinus_single_minus, hne]
  · simp

theorem dualPlus_concealVec_of_le (L μ Δ ε : ℝ)
    {x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))}
    {i : Fin (T_inst L Δ ε - 1)} (hi : largestNonzeroPrimal x ≤ i.1) :
    dualPlus (concealVec L μ Δ ε x) i = 0 := by
  by_cases hj0 : largestNonzeroPrimal x = 0
  · dsimp only [concealVec]; rw [dite_eq_right (by omega)]; simp
  · exact dualPlus_concealVec_of_ne L μ Δ ε (by omega)

theorem dualMinus_concealVec_of_le (L μ Δ ε : ℝ)
    {x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))}
    {i : Fin (T_inst L Δ ε - 1)} (hi : largestNonzeroPrimal x ≤ i.1) :
    dualMinus (concealVec L μ Δ ε x) i = 0 := by
  by_cases hj0 : largestNonzeroPrimal x = 0
  · dsimp only [concealVec]; rw [dite_eq_right (by omega)]; simp
  · exact dualMinus_concealVec_of_ne L μ Δ ε (by omega)

/-- Squared Euclidean norm bound `‖v(x)‖^2 ≤ e^2 c^2`. -/
theorem norm_sq_concealVec_le (L μ Δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    ‖concealVec L μ Δ ε x‖ ^ 2 ≤ Real.exp 2 * c_inst L μ ε ^ 2 := by
  let T := T_inst L Δ ε
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hexp2]; dsimp only [concealVec]; split_ifs with hj
  · set u_j := ((lam_inst L ε)⁻¹ • x) ⟨largestNonzeroPrimal x - 1, by omega⟩
    set idx : Fin (T - 1) := ⟨largestNonzeroPrimal x - 1, by omega⟩
    have hne : dualPlusIdx T idx ≠ dualMinusIdx T idx := fun h ↦ by
      have hinj := (dualEquiv T).injective h; cases hinj
    have hpsi_bound : chainPsi u_j ^ 2 + chainPsi (-u_j) ^ 2 ≤ Real.exp 1 ^ 2 := by
      rcases chainPsi_eq_zero_or_neg_eq_zero u_j with h0 | h0
      · rw [h0, zero_pow two_ne_zero, zero_add]
        exact pow_le_pow_left₀ (chainPsi_nonneg _) (chainPsi_lt_exp_one _).le 2
      · rw [h0, zero_pow two_ne_zero, add_zero]
        exact pow_le_pow_left₀ (chainPsi_nonneg _) (chainPsi_lt_exp_one _).le 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hvec_sq :
        ‖chainPsi u_j • EuclideanSpace.single (dualPlusIdx T idx) (1 : ℝ) +
          chainPsi (-u_j) • EuclideanSpace.single (dualMinusIdx T idx) (1 : ℝ)‖ ^ 2 =
          chainPsi u_j ^ 2 + chainPsi (-u_j) ^ 2 := by
      rw [real_norm_sq_dual_eq, Finset.sum_eq_single idx]
      · simp [dualPlus_single_plus, dualPlus_single_minus,
          dualMinus_single_plus, dualMinus_single_minus]
      · intro i _ hi
        simp [dualPlus_single_plus, dualPlus_single_minus, dualMinus_single_plus,
          dualMinus_single_minus, hi]
      · intro h; exact absurd (Finset.mem_univ idx) h
    rw [hvec_sq]; nlinarith [sq_nonneg (c_inst L μ ε)]
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity

private lemma measurable_concealVec (L μ Δ ε : ℝ) : Measurable (concealVec L μ Δ ε) := by
  let T := T_inst L Δ ε
  let branch (j : ℕ) (x : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin (2 * (T - 1))) :=
    if hj : 1 ≤ j ∧ j ≤ T - 1 then
      let u_j := ((lam_inst L ε)⁻¹ • x) ⟨j - 1, by omega⟩
      c_inst L μ ε • (chainPsi u_j • EuclideanSpace.single (dualPlusIdx T ⟨j - 1, by omega⟩) 1 +
        chainPsi (-u_j) • EuclideanSpace.single (dualMinusIdx T ⟨j - 1, by omega⟩) 1)
    else 0
  have hbranch_meas (j : ℕ) : Measurable (branch j) := by
    dsimp only [branch]; split_ifs with hj
    · have hcoord := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin T ↦ ℝ)
        ⟨j - 1, by omega⟩).comp (continuous_const_smul (lam_inst L ε)⁻¹)
      have h1 := (contDiff_chainPsi.continuous.comp hcoord).smul
        (continuous_const (y := EuclideanSpace.single (dualPlusIdx T ⟨j - 1, by omega⟩) (1 : ℝ)))
      have h2 := (contDiff_chainPsi.continuous.comp hcoord.neg).smul
        (continuous_const (y := EuclideanSpace.single (dualMinusIdx T ⟨j - 1, by omega⟩) (1 : ℝ)))
      exact ((h1.add h2).const_smul (c_inst L μ ε)).measurable
    · exact measurable_const
  have heq : concealVec L μ Δ ε = fun x ↦ ∑ j ∈ Finset.range (T + 1),
      ({y : EuclideanSpace ℝ (Fin T) | largestNonzeroPrimal y = j}.indicator (branch j)) x := by
    ext x; rw [Finset.sum_eq_single (largestNonzeroPrimal x)]
    · simp [concealVec, branch, T]
    · intro j _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (largestNonzeroPrimal_le x))) hnot
  rw [heq]
  refine Finset.measurable_sum _ fun j _ ↦ (hbranch_meas j).indicator ?_
  exact measurable_largestNonzeroPrimal (measurableSet_singleton j)

end ConcealmentVector

/-! ### 2. Bernoulli Reveal Probability and Stochastic Oracle -/

section HardOracle

/-- Bernoulli link-discovery probability `p = e^2 c^2 / (e^2 c^2 + σ^2)`. -/
def revealProb (L μ ε σ : ℝ) : ℝ :=
  Real.exp 2 * c_inst L μ ε ^ 2 / (Real.exp 2 * c_inst L μ ε ^ 2 + σ ^ 2)

theorem revealProb_def (L μ ε σ : ℝ) :
    revealProb L μ ε σ =
      Real.exp 2 * c_inst L μ ε ^ 2 / (Real.exp 2 * c_inst L μ ε ^ 2 + σ ^ 2) := rfl

theorem revealProb_nonneg (L μ ε σ : ℝ) : 0 ≤ revealProb L μ ε σ := by
  rw [revealProb_def]; positivity

theorem revealProb_le_one (L μ ε σ : ℝ) : revealProb L μ ε σ ≤ 1 := by
  rw [revealProb_def]
  have ha : 0 ≤ Real.exp 2 * c_inst L μ ε ^ 2 := by positivity
  have hb : 0 ≤ σ ^ 2 := sq_nonneg σ
  by_cases hden : Real.exp 2 * c_inst L μ ε ^ 2 + σ ^ 2 = 0
  · rw [hden, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm hden))]; linarith

theorem revealProb_pos {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (σ : ℝ) :
    0 < revealProb L μ ε σ := by
  have hc := c_inst_pos hL hμ hε
  rw [revealProb_def]; positivity

theorem revealProb_eq_one_of_sigma_zero {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) :
    revealProb L μ ε 0 = 1 := by
  have hc := c_inst_pos hL hμ hε
  rw [revealProb_def, zero_pow two_ne_zero, add_zero, div_self (by positivity)]

/-- Reciprocal identity `1 / p = 1 + κ σ^2 / (4 e^2 C ε^2)`. -/
theorem inv_revealProb_eq {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (σ : ℝ) :
    (revealProb L μ ε σ)⁻¹ = 1 + (L / μ) * σ ^ 2 / (4 * Real.exp 2 * C_const * ε ^ 2) := by
  have hL0 := L0_inst_pos hL
  have hc := c_inst_pos hL hμ hε
  have hC : C_const ≠ 0 := C_const_pos.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hexp_ne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
  have hcsq : c_inst L μ ε ^ 2 = 4 * C_const * ε ^ 2 / (L / μ) := by
    have h1 := c_inst_sq_div_mu (ε := ε) hL hμ
    have h2 : c_inst L μ ε ^ 2 = μ * (L0_inst L * lam_inst L ε ^ 2) := by
      rw [← h1]; field_simp
    have h3 : L0_inst L * lam_inst L ε ^ 2 = (L / C_const) * (2 * ε / (L / C_const)) ^ 2 := rfl
    rw [h2, h3]; field_simp; norm_num
  rw [revealProb_def, inv_div]
  have hsplit : (Real.exp 2 * c_inst L μ ε ^ 2 + σ ^ 2) / (Real.exp 2 * c_inst L μ ε ^ 2) =
      1 + σ ^ 2 / (Real.exp 2 * c_inst L μ ε ^ 2) := by
    rw [add_div, div_self (by positivity)]
  rw [hsplit, hcsq]; field_simp

/-- Link-discovery probability `revealProb L μ ε σ` coerced into `unitInterval`. -/
def revealProbUnit (L μ ε σ : ℝ) : unitInterval :=
  ⟨revealProb L μ ε σ, ⟨revealProb_nonneg L μ ε σ, revealProb_le_one L μ ε σ⟩⟩

/-- Bernoulli dual-concealment stochastic first-order oracle for `hardProblem L μ Δ ε` with
variance at most `σ^2`. -/
def hardOracle (L μ Δ ε σ : ℝ) : StochOracle (hardProblem L μ Δ ε) σ where
  Ξ := Bool
  μΞ := ProbabilityTheory.bernoulliMeasure true false (revealProbUnit L μ ε σ)
  eval x y ξ :=
    (gradX (hardProblem L μ Δ ε).f x y,
      gradY (hardProblem L μ Δ ε).f x y +
        (((if ξ then (1 : ℝ) else 0) / revealProb L μ ε σ - 1) • concealVec L μ Δ ε x))
  measurable_eval := by
    have hcont_f : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (Function.uncurry (hardProblem L μ Δ ε).f) :=
      contDiff_uncurry_hardObj L μ Δ ε
    have hfderiv_cont :
        Continuous (fderiv ℝ (Function.uncurry (hardProblem L μ Δ ε).f)) :=
      hcont_f.continuous_fderiv (by simp)
    have hdiff : ∀ p, DifferentiableAt ℝ (Function.uncurry (hardProblem L μ Δ ε).f) p :=
      fun _ ↦ (hcont_f.differentiable (by simp)).differentiableAt
    let ιx := ContinuousLinearMap.inl ℝ
      (EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
      (EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))))
    let ιy := ContinuousLinearMap.inr ℝ
      (EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
      (EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))))
    have hgx : Continuous (fun p : EuclideanSpace ℝ (Fin (T_inst L Δ ε)) ×
        EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) ↦
        gradX (hardProblem L μ Δ ε).f p.1 p.2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin (T_inst L Δ ε)) ×
          EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) ↦
          gradX (hardProblem L μ Δ ε).f p.1 p.2) =
          fun p ↦ (InnerProductSpace.toDual ℝ _).symm
            ((fderiv ℝ (Function.uncurry (hardProblem L μ Δ ε).f) p).comp ιx) := by
        funext ⟨x, y⟩
        have h1 := hasGradientAt_iff_hasFDerivAt.mp
          (hasGradientAt_slices_and_jointGrad_eq (hdiff (x, y))).1
        have hpath : HasFDerivAt (fun w ↦ (w, y)) ιx x := by
          have hadd : (fun w ↦ (w, y)) = fun w ↦ ιx w + (0, y) := by funext w; simp [ιx]
          exact hadd ▸ ιx.hasFDerivAt.add_const (0, y)
        have h2 := (hdiff (x, y)).hasFDerivAt.comp x hpath
        rw [← LinearIsometryEquiv.symm_apply_apply (InnerProductSpace.toDual ℝ _)
          (gradX (hardProblem L μ Δ ε).f x y), h1.unique h2]
      rw [heq]; exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hfderiv_cont.clm_comp continuous_const)
    have hgy : Continuous (fun p : EuclideanSpace ℝ (Fin (T_inst L Δ ε)) ×
        EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) ↦
        gradY (hardProblem L μ Δ ε).f p.1 p.2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin (T_inst L Δ ε)) ×
          EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) ↦
          gradY (hardProblem L μ Δ ε).f p.1 p.2) =
          fun p ↦ (InnerProductSpace.toDual ℝ _).symm
            ((fderiv ℝ (Function.uncurry (hardProblem L μ Δ ε).f) p).comp ιy) := by
        funext ⟨x, y⟩
        have h1 := hasGradientAt_iff_hasFDerivAt.mp
          (hasGradientAt_slices_and_jointGrad_eq (hdiff (x, y))).2.1
        have hpath : HasFDerivAt (fun v ↦ (x, v)) ιy y := by
          have hadd : (fun v ↦ (x, v)) = fun v ↦ ιy v + (x, 0) := by funext v; simp [ιy]
          exact hadd ▸ ιy.hasFDerivAt.add_const (x, 0)
        have h2 := (hdiff (x, y)).hasFDerivAt.comp y hpath
        rw [← LinearIsometryEquiv.symm_apply_apply (InnerProductSpace.toDual ℝ _)
          (gradY (hardProblem L μ Δ ε).f x y), h1.unique h2]
      rw [heq]; exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hfderiv_cont.clm_comp continuous_const)
    have hbranch (ξ : Bool) : Measurable (fun p : (EuclideanSpace ℝ (Fin (T_inst L Δ ε)) ×
        EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) × Bool ↦
        (gradX (hardProblem L μ Δ ε).f p.1.1 p.1.2,
          gradY (hardProblem L μ Δ ε).f p.1.1 p.1.2 +
            (((if ξ then (1 : ℝ) else 0) / revealProb L μ ε σ - 1) •
              concealVec L μ Δ ε p.1.1))) :=
      (hgx.comp continuous_fst).measurable.prodMk
        ((hgy.comp continuous_fst).measurable.add
          (((measurable_concealVec L μ Δ ε).comp (measurable_fst.comp measurable_fst)).const_smul
            ((if ξ then (1 : ℝ) else 0) / revealProb L μ ε σ - 1)))
    have heq : (fun p : (EuclideanSpace ℝ (Fin (T_inst L Δ ε)) ×
        EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) × Bool ↦
        (gradX (hardProblem L μ Δ ε).f p.1.1 p.1.2,
          gradY (hardProblem L μ Δ ε).f p.1.1 p.1.2 +
            (((if p.2 then (1 : ℝ) else 0) / revealProb L μ ε σ - 1) •
              concealVec L μ Δ ε p.1.1))) =
        fun p ↦ if p.2 = true then
          (gradX (hardProblem L μ Δ ε).f p.1.1 p.1.2,
            gradY (hardProblem L μ Δ ε).f p.1.1 p.1.2 +
              (((if true then (1 : ℝ) else 0) / revealProb L μ ε σ - 1) •
                concealVec L μ Δ ε p.1.1))
        else
          (gradX (hardProblem L μ Δ ε).f p.1.1 p.1.2,
            gradY (hardProblem L μ Δ ε).f p.1.1 p.1.2 +
              (((if false then (1 : ℝ) else 0) / revealProb L μ ε σ - 1) •
                concealVec L μ Δ ε p.1.1)) := by
      ext ⟨⟨x, y⟩, b⟩ <;> cases b <;> rfl
    rw [heq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      (hbranch true) (hbranch false)
  integrable_fst _ _ _ := Integrable.of_finite
  integrable_snd _ _ _ := Integrable.of_finite
  integrable_err_sq _ _ _ := Integrable.of_finite
  unbiased_fst x y _ := by
    rw [integral_const, probReal_univ, one_smul]
  unbiased_snd x y _ := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [↓reduceIte, Bool.false_eq_true, zero_div, zero_sub, neg_one_smul]
    by_cases hc : c_inst L μ ε = 0
    · have hv0 : concealVec L μ Δ ε x = 0 := by
        dsimp only [concealVec]; split_ifs <;> simp [hc]
      simp only [hv0, smul_zero, neg_zero, add_zero, ← add_smul, add_sub_cancel, one_smul]
    · have hp_ne : revealProb L μ ε σ ≠ 0 := by rw [revealProb_def]; positivity
      have hcoeff : (revealProbUnit L μ ε σ : ℝ) * (1 / revealProb L μ ε σ - 1) +
          (1 - (revealProbUnit L μ ε σ : ℝ)) * (-1) = 0 := by
        change revealProb L μ ε σ * (1 / revealProb L μ ε σ - 1) +
          (1 - revealProb L μ ε σ) * (-1) = 0; field_simp; ring
      have hsum : (revealProbUnit L μ ε σ : ℝ) • (gradY (hardProblem L μ Δ ε).f x y +
            (1 / revealProb L μ ε σ - 1) • concealVec L μ Δ ε x) +
          (1 - (revealProbUnit L μ ε σ : ℝ)) •
            (gradY (hardProblem L μ Δ ε).f x y + -concealVec L μ Δ ε x) =
          gradY (hardProblem L μ Δ ε).f x y +
            ((revealProbUnit L μ ε σ : ℝ) * (1 / revealProb L μ ε σ - 1) +
              (1 - (revealProbUnit L μ ε σ : ℝ)) * (-1)) • concealVec L μ Δ ε x := by module
      rw [hsum, hcoeff, zero_smul, add_zero]
  variance_le x y _ := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_sub_cancel_left, zero_add, ↓reduceIte, Bool.false_eq_true, zero_div, zero_sub,
      neg_one_smul, norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs, smul_eq_mul]
    by_cases hc : c_inst L μ ε = 0
    · have hv0 : concealVec L μ Δ ε x = 0 := by
        dsimp only [concealVec]; split_ifs <;> simp [hc]
      simp [hv0, sq_nonneg σ]
    · have hp_pos : 0 < revealProb L μ ε σ := by rw [revealProb_def]; positivity
      have hp_ne : revealProb L μ ε σ ≠ 0 := hp_pos.ne'
      have hfactor : (revealProbUnit L μ ε σ : ℝ) * ((1 / revealProb L μ ε σ - 1) ^ 2 *
            ‖concealVec L μ Δ ε x‖ ^ 2) +
          (1 - (revealProbUnit L μ ε σ : ℝ)) * ‖concealVec L μ Δ ε x‖ ^ 2 =
          ((1 - revealProb L μ ε σ) / revealProb L μ ε σ) * ‖concealVec L μ Δ ε x‖ ^ 2 := by
        change revealProb L μ ε σ * ((1 / revealProb L μ ε σ - 1) ^ 2 *
            ‖concealVec L μ Δ ε x‖ ^ 2) +
          (1 - revealProb L μ ε σ) * ‖concealVec L μ Δ ε x‖ ^ 2 = _; field_simp; ring
      have hratio : (1 - revealProb L μ ε σ) / revealProb L μ ε σ =
          σ ^ 2 / (Real.exp 2 * c_inst L μ ε ^ 2) := by
        rw [revealProb_def]
        have hden_ne : Real.exp 2 * c_inst L μ ε ^ 2 + σ ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rw [hfactor, hratio]
      have h1 := mul_le_mul_of_nonneg_left (norm_sq_concealVec_le L μ Δ ε x)
        (show 0 ≤ σ ^ 2 / (Real.exp 2 * c_inst L μ ε ^ 2) by positivity)
      have h2 : (σ ^ 2 / (Real.exp 2 * c_inst L μ ε ^ 2)) *
          (Real.exp 2 * c_inst L μ ε ^ 2) = σ ^ 2 := by field_simp
      linarith

/-- The primal component of `hardOracle L μ Δ ε σ` is deterministic. -/
theorem hardOracle_isPrimalDeterministic (L μ Δ ε σ : ℝ) :
    (hardOracle L μ Δ ε σ).IsPrimalDeterministic := by
  intro _ _ _ _
  rfl

@[simp]
theorem hardOracle_eval_fst (L μ Δ ε σ : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))))
    (ξ : (hardOracle L μ Δ ε σ).Ξ) :
    ((hardOracle L μ Δ ε σ).eval x y ξ).1 = gradX (hardProblem L μ Δ ε).f x y := rfl

@[simp]
theorem hardOracle_eval_snd (L μ Δ ε σ : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))))
    (ξ : (hardOracle L μ Δ ε σ).Ξ) :
    ((hardOracle L μ Δ ε σ).eval x y ξ).2 =
      gradY (hardProblem L μ Δ ε).f x y +
        ((cond (ξ : Bool) (1 : ℝ) 0 / revealProb L μ ε σ - 1) •
          concealVec L μ Δ ε x) := by
  cases (ξ : Bool) <;> rfl

end HardOracle

/-! ### 3. Dual Probability Zero-Chain Invariant -/

section ChainProgress

/-- Number of discovered primal coordinates `P_t(ω) ∈ {0, ..., T}` after `t` oracle calls (`0` for
`t = 0`, else `1 + max` of discovered primal indices in `⋃ s < t, vecSupp (runTraj O A ω s).1`). -/
def discoveredPrimalCount (L μ Δ ε σ : ℝ) {N : ℕ}
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y)
    (ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ)) (t : ℕ) : ℕ :=
  let T := T_inst L Δ ε
  let O := hardOracle L μ Δ ε σ
  let S : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦
    ∃ (s : Fin N), s.1 < t ∧ (runTraj O A ω s).1 i ≠ 0
  if h : S.Nonempty then (S.max' h).1 + 1 else 0

@[simp] theorem discoveredPrimalCount_zero (L μ Δ ε σ : ℝ) {N : ℕ}
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y)
    (ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ)) :
    discoveredPrimalCount L μ Δ ε σ A ω 0 = 0 := by simp [discoveredPrimalCount]

theorem discoveredPrimalCount_le (L μ Δ ε σ : ℝ) {N : ℕ}
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y)
    (ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ)) (t : ℕ) :
    discoveredPrimalCount L μ Δ ε σ A ω t ≤ T_inst L Δ ε := by
  dsimp only [discoveredPrimalCount]; split_ifs with h
  · exact Nat.succ_le_of_lt ((Finset.univ.filter fun i : Fin (T_inst L Δ ε) ↦
      ∃ (s : Fin N), s.1 < t ∧ (runTraj (hardOracle L μ Δ ε σ) A ω s).1 i ≠ 0).max' h).2
  · exact Nat.zero_le _

theorem discoveredPrimalCount_mono (L μ Δ ε σ : ℝ) {N : ℕ}
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y)
    (ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ)) :
    Monotone (discoveredPrimalCount L μ Δ ε σ A ω) := by
  intro t₁ t₂ h12; dsimp only [discoveredPrimalCount]; split_ifs with h1 h2 h2
  · refine Nat.add_le_add_right (Fin.le_def.mp (Finset.le_max' _ _ ?_)) 1
    rcases Finset.mem_filter.mp (Finset.max'_mem _ h1) with ⟨_, s, hst, hne⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, lt_of_lt_of_le hst h12, hne⟩
  · exfalso; apply h2; rcases h1 with ⟨i, hi⟩
    rcases Finset.mem_filter.mp hi with ⟨_, s, hst, hne⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, lt_of_lt_of_le hst h12, hne⟩⟩
  · exact Nat.zero_le _
  · exact le_rfl

theorem discoveredPrimalCount_le_iff {L μ Δ ε σ : ℝ} {N : ℕ}
    {A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y}
    {ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ)} {t P : ℕ} :
    discoveredPrimalCount L μ Δ ε σ A ω t ≤ P ↔
      ∀ (k : Fin (T_inst L Δ ε)) (s : Fin N),
        s.1 < t → P ≤ k.1 → (runTraj (hardOracle L μ Δ ε σ) A ω s).1 k = 0 := by
  constructor
  · intro hP k s hst hk; by_contra hne
    let S : Finset (Fin (T_inst L Δ ε)) := Finset.univ.filter fun i : Fin (T_inst L Δ ε) ↦
      ∃ (r : Fin N), r.1 < t ∧ (runTraj (hardOracle L μ Δ ε σ) A ω r).1 i ≠ 0
    have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, s, hst, hne⟩⟩
    have hle : k.1 ≤ (S.max' hS).1 :=
      Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, s, hst, hne⟩)
    have hval : discoveredPrimalCount L μ Δ ε σ A ω t = (S.max' hS).1 + 1 := by
      dsimp only [discoveredPrimalCount]; exact dite_eq_left hS
    omega
  · intro hzero; dsimp only [discoveredPrimalCount]; split_ifs with h
    · rcases Finset.mem_filter.mp (Finset.max'_mem _ h) with ⟨_, s, hst, hne⟩
      by_contra hlt; exact hne (hzero _ s hst (by omega))
    · exact Nat.zero_le P

theorem trajQueryX_apply_eq_zero_of_discoveredPrimalCount_le {L μ Δ ε σ : ℝ} {N : ℕ}
    {A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y}
    {ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ)} {t : Fin N}
    {k : Fin (T_inst L Δ ε)} (hk : discoveredPrimalCount L μ Δ ε σ A ω t.1 ≤ k.1) :
    trajQueryX (hardOracle L μ Δ ε σ) A ω t k = 0 := by
  by_contra hne
  rcases mem_iUnion.mp (supp_trajQueryX_subset (hardOracle L μ Δ ε σ) A ω t hne) with ⟨s, hs⟩
  rcases mem_iUnion.mp hs with ⟨hst, hsp⟩
  exact hsp (discoveredPrimalCount_le_iff.mp hk k s hst le_rfl)

theorem largestNonzeroPrimal_trajQueryX_le {L μ Δ ε σ : ℝ} {N : ℕ}
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y)
    (ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ)) (t : Fin N) :
    largestNonzeroPrimal (trajQueryX (hardOracle L μ Δ ε σ) A ω t) ≤
      discoveredPrimalCount L μ Δ ε σ A ω t.1 :=
  largestNonzeroPrimal_le_iff.mpr fun _ hk ↦
    trajQueryX_apply_eq_zero_of_discoveredPrimalCount_le hk

theorem trajOutput_apply_eq_zero_of_discoveredPrimalCount_le {L μ Δ ε σ : ℝ} {N : ℕ}
    {A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y}
    {ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ)}
    {k : Fin (T_inst L Δ ε)} (hk : discoveredPrimalCount L μ Δ ε σ A ω N ≤ k.1) :
    trajOutput (hardOracle L μ Δ ε σ) A ω k = 0 := by
  by_contra hne
  rcases mem_iUnion.mp (supp_trajOutput_subset (hardOracle L μ Δ ε σ) A ω hne) with ⟨s, hs⟩
  exact hs (discoveredPrimalCount_le_iff.mp hk k s s.2 le_rfl)

private lemma measurable_discoveredPrimalCount (L μ Δ ε σ : ℝ) {N : ℕ}
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y)
    (t : ℕ) :
    Measurable (fun ω ↦ discoveredPrimalCount L μ Δ ε σ A ω t) := by
  have hle_meas (P : ℕ) :
      MeasurableSet {ω | discoveredPrimalCount L μ Δ ε σ A ω t ≤ P} := by
    have heq : {ω | discoveredPrimalCount L μ Δ ε σ A ω t ≤ P} =
        ⋂ (k : Fin (T_inst L Δ ε)) (s : Fin N) (_ : s.1 < t) (_ : P ≤ k.1),
          {ω | (runTraj (hardOracle L μ Δ ε σ) A ω s).1 k = 0} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; exact discoveredPrimalCount_le_iff
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun s ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hm : Measurable (fun ω ↦ (runTraj (hardOracle L μ Δ ε σ) A ω s).1 k) :=
      (PiLp.continuous_apply (p := 2)
        (β := fun _ : Fin (T_inst L Δ ε) ↦ ℝ) k).measurable.comp
        (measurable_fst.comp ((measurable_pi_apply s).comp
          (measurable_runTraj (hardOracle L μ Δ ε σ) A)))
    exact hm (measurableSet_singleton 0)
  intro s _
  have heq : (fun ω ↦ discoveredPrimalCount L μ Δ ε σ A ω t) ⁻¹' s =
      ⋃ P ∈ s, {ω | discoveredPrimalCount L μ Δ ε σ A ω t = P} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable s) fun P _ ↦ ?_
  rcases P with _ | P
  · convert hle_meas 0 using 1; ext ω; simp
  · have heqP : {ω | discoveredPrimalCount L μ Δ ε σ A ω t = P + 1} =
        {ω | discoveredPrimalCount L μ Δ ε σ A ω t ≤ P + 1} \
          {ω | discoveredPrimalCount L μ Δ ε σ A ω t ≤ P} := by
      ext ω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; omega
    rw [heqP]; exact (hle_meas (P + 1)).diff (hle_meas P)

private lemma gradX_hardObj_eq_zero_of_lam_eq_zero {L μ Δ ε : ℝ}
    (hlam : lam_inst L ε = 0)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    gradX (hardObj L μ Δ ε) x y = 0 := by
  have hconst : (fun w ↦ hardObj L μ Δ ε w y) = Function.const _ (hardObj L μ Δ ε 0 y) := by
    funext w
    change L0_inst L * lam_inst L ε ^ 2 * H_sep (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • w) +
        c_inst L μ ε * ⟪qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • w), y⟫_ℝ -
        (μ / 2) * ‖y‖ ^ 2 =
      L0_inst L * lam_inst L ε ^ 2 * H_sep (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • 0) +
        c_inst L μ ε * ⟪qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • 0), y⟫_ℝ -
        (μ / 2) * ‖y‖ ^ 2
    simp [hlam]
  rw [gradX_def, hconst, gradient_const]

private lemma hasGradientAt_evalCoord {T : ℕ} {g : ℝ → ℝ} {g' : ℝ} (k : Fin T)
    (u : EuclideanSpace ℝ (Fin T)) (hg : HasDerivAt g g' (u k)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin T) ↦ g (v k))
      (EuclideanSpace.single k g') u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T)) (EuclideanSpace.single k (1 : ℝ))
  have hproj : ∀ v : EuclideanSpace ℝ (Fin T), v k = L v := fun v ↦ by
    simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hg' : HasDerivAt g g' (L u) := hproj u ▸ hg
  simp_rw [hproj]
  refine (hg'.comp_hasFDerivAt u L.hasFDerivAt).congr_fderiv ?_
  ext v; simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma hasGradientAt_add_fn' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ u : E}
    (hf₁ : HasGradientAt f₁ g₁ u) (hf₂ : HasGradientAt f₂ g₂ u) :
    HasGradientAt (fun v ↦ f₁ v + f₂ v) (g₁ + g₂) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf₁.hasFDerivAt.add hf₂.hasFDerivAt

private lemma hasGradientAt_sub_fn' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ u : E}
    (hf₁ : HasGradientAt f₁ g₁ u) (hf₂ : HasGradientAt f₂ g₂ u) :
    HasGradientAt (fun v ↦ f₁ v - f₂ v) (g₁ - g₂) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf₁.hasFDerivAt.sub hf₂.hasFDerivAt

private lemma hasGradientAt_const_mul_fn' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) {f : E → ℝ} {g u : E}
    (hf : HasGradientAt f g u) : HasGradientAt (fun v ↦ c * f v) (c • g) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c

private lemma gradX_hardObj_of_lam_ne {L μ Δ ε : ℝ} (hlam : lam_inst L ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    gradX (hardObj L μ Δ ε) x y = hardObjGradX L μ Δ ε x y := by
  let T := T_inst L Δ ε
  let u := (lam_inst L ε)⁻¹ • x
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) ↦ (lam_inst L ε)⁻¹ • w)
      ((lam_inst L ε)⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    (ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul (lam_inst L ε)⁻¹
  have h1 : HasGradientAt (fun w ↦ H_sep T ((lam_inst L ε)⁻¹ • w))
      ((lam_inst L ε)⁻¹ • hSepGrad T u) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_H_sep T u)).comp x hlin).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.coe_comp, FunLike.coe_smul, Pi.smul_apply,
      Function.comp_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]; rfl
  let termFn (i : Fin (T - 1)) (v : EuclideanSpace ℝ (Fin T)) : ℝ :=
    (dualPlus y i * chainPsi (v ⟨i.1, by omega⟩) -
        dualPlus y i * chainBarPhi (v ⟨i.1 + 1, by omega⟩)) +
      (dualMinus y i * chainPsi (-v ⟨i.1, by omega⟩) +
        dualMinus y i * chainBarPhi (-v ⟨i.1 + 1, by omega⟩))
  let termGrad (i : Fin (T - 1)) : EuclideanSpace ℝ (Fin T) :=
    EuclideanSpace.single (⟨i.1, by omega⟩ : Fin T)
        (dualPlus y i * deriv chainPsi (u ⟨i.1, by omega⟩) -
          dualMinus y i * deriv chainPsi (-u ⟨i.1, by omega⟩)) +
      EuclideanSpace.single (⟨i.1 + 1, by omega⟩ : Fin T)
        (-dualPlus y i * deriv chainPhi (u ⟨i.1 + 1, by omega⟩) -
          dualMinus y i * deriv chainPhi (-u ⟨i.1 + 1, by omega⟩))
  have hq_grad : HasGradientAt (fun v : EuclideanSpace ℝ (Fin T) ↦ ⟪qVec T v, y⟫_ℝ)
      (WithLp.toLp 2 fun k : Fin T ↦ qInnerDerivCoord T y k (u k)) u := by
    have heq : (fun v : EuclideanSpace ℝ (Fin T) ↦ ⟪qVec T v, y⟫_ℝ) =
        fun v ↦ ∑ i : Fin (T - 1), termFn i v := by
      funext v; rw [real_inner_dual_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [termFn]; rw [dualPlus_qVec, dualMinus_qVec]; ring
    rw [heq]
    have hterm (i : Fin (T - 1)) : HasGradientAt (termFn i) (termGrad i) u := by
      have hd_phi1 : HasDerivAt chainBarPhi (deriv chainPhi (u ⟨i.1 + 1, by omega⟩))
          (u ⟨i.1 + 1, by omega⟩) := by rw [deriv_chainPhi]; exact hasDerivAt_chainBarPhi _
      have hd_phi2 : HasDerivAt (fun s : ℝ ↦ chainBarPhi (-s))
          (-deriv chainPhi (-u ⟨i.1 + 1, by omega⟩)) (u ⟨i.1 + 1, by omega⟩) := by
        rw [deriv_chainPhi]
        exact (hasDerivAt_chainBarPhi (-u ⟨i.1 + 1, by omega⟩)).comp _ (hasDerivAt_neg _)
          |>.congr_deriv (by ring)
      have hd_psi2 : HasDerivAt (fun s : ℝ ↦ chainPsi (-s))
          (-deriv chainPsi (-u ⟨i.1, by omega⟩)) (u ⟨i.1, by omega⟩) :=
        ((differentiable_chainPsi (-u ⟨i.1, by omega⟩)).hasDerivAt.comp _
          (hasDerivAt_neg _)).congr_deriv (by ring)
      have hcomb := hasGradientAt_add_fn'
        (hasGradientAt_sub_fn'
          (hasGradientAt_const_mul_fn' (dualPlus y i)
            (hasGradientAt_evalCoord ⟨i.1, by omega⟩ u (differentiable_chainPsi _).hasDerivAt))
          (hasGradientAt_const_mul_fn' (dualPlus y i)
            (hasGradientAt_evalCoord ⟨i.1 + 1, by omega⟩ u hd_phi1)))
        (hasGradientAt_add_fn'
          (hasGradientAt_const_mul_fn' (dualMinus y i)
            (hasGradientAt_evalCoord ⟨i.1, by omega⟩ u hd_psi2))
          (hasGradientAt_const_mul_fn' (dualMinus y i)
            (hasGradientAt_evalCoord ⟨i.1 + 1, by omega⟩ u hd_phi2)))
      have hgrad_eq :
          (dualPlus y i • EuclideanSpace.single (⟨i.1, by omega⟩ : Fin T)
              (deriv chainPsi (u ⟨i.1, by omega⟩)) -
            dualPlus y i • EuclideanSpace.single (⟨i.1 + 1, by omega⟩ : Fin T)
              (deriv chainPhi (u ⟨i.1 + 1, by omega⟩))) +
          (dualMinus y i • EuclideanSpace.single (⟨i.1, by omega⟩ : Fin T)
              (-deriv chainPsi (-u ⟨i.1, by omega⟩)) +
            dualMinus y i • EuclideanSpace.single (⟨i.1 + 1, by omega⟩ : Fin T)
              (-deriv chainPhi (-u ⟨i.1 + 1, by omega⟩))) = termGrad i := by
        ext k; simp only [termGrad, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply]; split_ifs <;> ring
      exact hgrad_eq ▸ hcomb
    have hsum : HasGradientAt (fun v ↦ ∑ i : Fin (T - 1), termFn i v)
        (∑ i : Fin (T - 1), termGrad i) u := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sum]
      exact (HasFDerivAt.sum fun i _ ↦ (hterm i).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by simp)
    have hsum_eq : (∑ i : Fin (T - 1), termGrad i) =
        WithLp.toLp 2 fun k : Fin T ↦ qInnerDerivCoord T y k (u k) := by
      ext k
      dsimp only [termGrad]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.single_apply, Fin.ext_iff]
      have hq_eq : qInnerDerivCoord T y k (u k) =
          (if hkT : k.1 + 1 < T then
            dualPlus y ⟨k.1, by omega⟩ * deriv chainPsi (u k) -
              dualMinus y ⟨k.1, by omega⟩ * deriv chainPsi (-u k)
           else 0) +
          (if hk0 : k.1 ≠ 0 then
            -dualPlus y ⟨k.1 - 1, by omega⟩ * deriv chainPhi (u k) -
              dualMinus y ⟨k.1 - 1, by omega⟩ * deriv chainPhi (-u k)
           else 0) := rfl
      rw [hq_eq, Finset.sum_add_distrib]
      have hfirst :
          (∑ i : Fin (T - 1), if k.1 = i.1 then
            dualPlus y i * deriv chainPsi (u ⟨i.1, by omega⟩) -
              dualMinus y i * deriv chainPsi (-u ⟨i.1, by omega⟩) else 0) =
          if hk : k.1 + 1 < T then
            dualPlus y ⟨k.1, by omega⟩ * deriv chainPsi (u k) -
              dualMinus y ⟨k.1, by omega⟩ * deriv chainPsi (-u k) else 0 := by
        split_ifs with hk
        · rw [Finset.sum_eq_single ⟨k.1, by omega⟩]
          · simp
          · intro i _ hne; split_ifs with hi
            · exact absurd (Fin.ext hi.symm) hne
            · rfl
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · exact Finset.sum_eq_zero fun i _ ↦ by split_ifs with hi <;> [omega; rfl]
      have hsecond :
          (∑ i : Fin (T - 1), if k.1 = i.1 + 1 then
            -dualPlus y i * deriv chainPhi (u ⟨i.1 + 1, by omega⟩) -
              dualMinus y i * deriv chainPhi (-u ⟨i.1 + 1, by omega⟩) else 0) =
          if hk : k.1 ≠ 0 then
            -dualPlus y ⟨k.1 - 1, by omega⟩ * deriv chainPhi (u k) -
              dualMinus y ⟨k.1 - 1, by omega⟩ * deriv chainPhi (-u k) else 0 := by
        split_ifs with hk
        · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
          · have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin T) = k := Fin.ext (by dsimp; omega)
            split_ifs with hi
            · rw [hk_eq]
            · dsimp at hi; omega
          · intro i _ hne; split_ifs with hi
            · exact absurd (Fin.ext (by dsimp at hi ⊢; omega)) hne
            · rfl
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · exact Finset.sum_eq_zero fun i _ ↦ by split_ifs with hi <;> [omega; rfl]
      rw [hfirst, hsecond]
    exact hsum_eq ▸ hsum
  have h2 : HasGradientAt (fun w ↦ ⟪qVec T ((lam_inst L ε)⁻¹ • w), y⟫_ℝ)
      ((lam_inst L ε)⁻¹ • WithLp.toLp 2 fun k : Fin T ↦ qInnerDerivCoord T y k (u k)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasGradientAt_iff_hasFDerivAt.mp hq_grad).comp x hlin).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.coe_comp, FunLike.coe_smul, Pi.smul_apply,
      Function.comp_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]; rfl
  have htot := hasGradientAt_sub_fn'
    (hasGradientAt_add_fn' (hasGradientAt_const_mul_fn' (L0_inst L * lam_inst L ε ^ 2) h1)
      (hasGradientAt_const_mul_fn' (c_inst L μ ε) h2))
    (hasGradientAt_const x ((μ / 2) * ‖y‖ ^ 2))
  have htot_eq :
      (L0_inst L * lam_inst L ε ^ 2) • ((lam_inst L ε)⁻¹ • hSepGrad T u) +
        c_inst L μ ε •
          ((lam_inst L ε)⁻¹ • WithLp.toLp 2 fun k : Fin T ↦ qInnerDerivCoord T y k (u k)) -
        0 = hardObjGradX L μ Δ ε x y := by
    ext k
    simp only [hardObjGradX_apply, hSepGrad_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, u]
    dsimp only [T]; field_simp
  exact (htot_eq ▸ htot).gradient

/-- Dual probability zero-chain progress bound: for every `N ≥ 1` and sample `ω`,
`P_N(ω) ≤ 1 + ∑_{t=0}^{N-1} ξ^t(ω)`. -/
theorem frontier_le_one_add_sum_bernoulli (L μ Δ ε σ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N
      (hardProblem L μ Δ ε).Y)
    (ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ)) :
    discoveredPrimalCount L μ Δ ε σ A ω N ≤
      1 + ∑ t : Fin N, cond (ω.2 t : Bool) (1 : ℕ) 0 := by
  let T := T_inst L Δ ε
  let O := hardOracle L μ Δ ε σ
  let P := discoveredPrimalCount L μ Δ ε σ A ω
  let xi : Fin N → ℕ := fun s ↦ cond (ω.2 s : Bool) 1 0
  by_cases hlam : lam_inst L ε = 0
  · have hP0 : P N = 0 := by
      refine Nat.eq_zero_of_le_zero (discoveredPrimalCount_le_iff.mpr fun k s _ _ ↦ ?_)
      rw [runTraj_apply]; dsimp only [O]
      rw [hardOracle_eval_fst, hardProblem_f,
        gradX_hardObj_eq_zero_of_lam_eq_zero hlam, PiLp.zero_apply]
    dsimp only [P] at hP0
    rw [hP0]; exact Nat.zero_le _
  · have hpsi0 : chainPsi 0 = 0 := chainPsi_of_le (by norm_num)
    have hdpsi0 : deriv chainPsi 0 = 0 := deriv_chainPsi_of_le (by norm_num)
    have hbphi0 : chainBarPhi 0 = 0 := by
      linarith [chainPhi_eq_chainBarPhi_add 0, chainPhi_zero]
    let dualDisc (t : ℕ) (i : Fin (T - 1)) : Prop :=
      ∃ s : Fin N, s.1 < t ∧
        (dualPlus (runTraj O A ω s).2 i ≠ 0 ∨ dualMinus (runTraj O A ω s).2 i ≠ 0)
    have hdualDisc_step (t : ℕ) (i : Fin (T - 1)) :
        dualDisc (t + 1) i ↔
          dualDisc t i ∨ ∃ (ht : t < N),
            dualPlus (runTraj O A ω ⟨t, ht⟩).2 i ≠ 0 ∨
              dualMinus (runTraj O A ω ⟨t, ht⟩).2 i ≠ 0 := by
      constructor
      · rintro ⟨s, hst, hne⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hst with hlt | heq
        · exact Or.inl ⟨s, hlt, hne⟩
        · right
          have hts : t < N := heq ▸ s.2
          have hs_eq : s = ⟨t, hts⟩ := Fin.ext heq
          exact ⟨hts, hs_eq ▸ hne⟩
      · rintro (⟨s, hst, hne⟩ | ⟨ht, hne⟩)
        · exact ⟨s, Nat.lt_succ_of_lt hst, hne⟩
        · exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, hne⟩
    have hP_step (t : ℕ) (Q : ℕ) (hPQ : P t ≤ Q) (htN : t < N)
        (hgx_zero : ∀ k : Fin T, Q ≤ k.1 → (runTraj O A ω ⟨t, htN⟩).1 k = 0) :
        P (t + 1) ≤ Q := by
      refine discoveredPrimalCount_le_iff.mpr fun k s hst hk ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hst with hlt | heq
      · exact discoveredPrimalCount_le_iff.mp hPQ k s hlt hk
      · have hs_eq : s = ⟨t, htN⟩ := Fin.ext heq
        rw [hs_eq]; exact hgx_zero k hk
    have hqueryY_zero (t : ℕ) (htN : t < N) (i : Fin (T - 1))
        (hnot : ¬ dualDisc t i) :
        dualPlus (trajQueryY O A ω ⟨t, htN⟩) i = 0 ∧
          dualMinus (trajQueryY O A ω ⟨t, htN⟩) i = 0 := by
      refine ⟨?_, ?_⟩
      · by_contra hne
        rcases mem_iUnion.mp (supp_trajQueryY_subset O A ω ⟨t, htN⟩ hne) with ⟨s, hs⟩
        rcases mem_iUnion.mp hs with ⟨hst, hsp⟩
        exact hnot ⟨s, hst, Or.inl hsp⟩
      · by_contra hne
        rcases mem_iUnion.mp (supp_trajQueryY_subset O A ω ⟨t, htN⟩ hne) with ⟨s, hs⟩
        rcases mem_iUnion.mp hs with ⟨hst, hsp⟩
        exact hnot ⟨s, hst, Or.inr hsp⟩
    have hgy_zero_of_ge (t : ℕ) (htN : t < N)
        (hinv : ∀ i : Fin (T - 1), dualDisc t i → i.1 < P t)
        (i : Fin (T - 1)) (hi : P t ≤ i.1) :
        dualPlus (runTraj O A ω ⟨t, htN⟩).2 i = 0 ∧
          dualMinus (runTraj O A ω ⟨t, htN⟩).2 i = 0 := by
      have hx0 : trajQueryX O A ω ⟨t, htN⟩ ⟨i.1, by omega⟩ = 0 :=
        trajQueryX_apply_eq_zero_of_discoveredPrimalCount_le hi
      have hx1 : trajQueryX O A ω ⟨t, htN⟩ ⟨i.1 + 1, by omega⟩ = 0 :=
        trajQueryX_apply_eq_zero_of_discoveredPrimalCount_le
          (show P t ≤ (⟨i.1 + 1, by omega⟩ : Fin T).1 by dsimp; omega)
      have hy0 := hqueryY_zero t htN i fun hd ↦ by have := hinv i hd; omega
      have hlj : largestNonzeroPrimal (trajQueryX O A ω ⟨t, htN⟩) ≤ i.1 :=
        (largestNonzeroPrimal_trajQueryX_le A ω ⟨t, htN⟩).trans hi
      rw [runTraj_apply]; dsimp only [O] at hx0 hx1 hy0 ⊢
      rw [hardOracle_eval_snd, hardProblem_f]
      refine ⟨?_, ?_⟩
      · rw [dualPlus_add, dualPlus_smul, dualPlus_gradY_hardObj,
          dualPlus_concealVec_of_le L μ Δ ε hlj]
        simp [hx0, hx1, hy0.1, hpsi0, hbphi0]
      · rw [dualMinus_add, dualMinus_smul, dualMinus_gradY_hardObj,
          dualMinus_concealVec_of_le L μ Δ ε hlj]
        simp [hx0, hx1, hy0.2, hpsi0, hbphi0]
    let pot (t : ℕ) : ℕ :=
      if h0 : P t = 0 then 0
      else (P t - 1) +
        (if hlt : P t < T then
          if dualDisc t ⟨P t - 1, by omega⟩ then 1 else 0
        else 0)
    have hmain : ∀ t : ℕ, t ≤ N →
        (∀ i : Fin (T - 1), dualDisc t i → i.1 < P t) ∧
          pot t ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.1 < t), xi s := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨fun i ⟨s, hst, _⟩ ↦ absurd hst (Nat.not_lt_zero _), ?_⟩
        simp [pot, P]
      | succ m ih =>
        obtain ⟨hinv_m, hpot_m⟩ := ih (Nat.le_of_succ_le ht)
        have hmN : m < N := ht
        have hsum_step :
            (∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.1 < m + 1), xi s) =
              (∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.1 < m), xi s) + xi ⟨m, hmN⟩ := by
          have hfilt : Finset.univ.filter (fun s : Fin N ↦ s.1 < m + 1) =
              insert ⟨m, hmN⟩ (Finset.univ.filter (fun s : Fin N ↦ s.1 < m)) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [hfilt, Finset.sum_insert (by simp)]; ring
        rcases eq_or_ne m 0 with rfl | hm_pos
        · have hgy0 : ∀ ht : 0 < N,
              (O.eval (trajQueryX O A ω ⟨0, ht⟩) (trajQueryY O A ω ⟨0, ht⟩)
                (ω.2 ⟨0, ht⟩)).2 = 0 := by
            intro ht
            rw [trajQueryX_zero, trajQueryY_zero]; dsimp only [O]
            rw [hardOracle_eval_snd, concealVec_zero, smul_zero, add_zero,
              hardProblem_f, gradY_hardObj]
            ext j
            simp only [PiLp.smul_apply, smul_eq_mul, smul_zero, sub_zero,
              PiLp.zero_apply, mul_eq_zero]
            right
            rw [← (dualEquiv T).apply_symm_apply j]
            rcases (dualEquiv T).symm j with i | i
            · change dualPlus (qVec T 0) i = 0; rw [dualPlus_qVec]; simp [hpsi0, hbphi0]
            · change dualMinus (qVec T 0) i = 0; rw [dualMinus_qVec]; simp [hpsi0, hbphi0]
          have hno_disc1 : ∀ i : Fin (T - 1), ¬ dualDisc 1 i := by
            intro i hd
            rcases (hdualDisc_step 0 i).mp hd with ⟨s, hlt, _⟩ | ⟨ht0, hne⟩
            · exact absurd hlt (Nat.not_lt_zero _)
            · rw [runTraj_apply, hgy0 ht0] at hne; simp [dualPlus_zero, dualMinus_zero] at hne
          have hP1 : P 1 ≤ 1 := by
            refine hP_step 0 1 (by simp [P]) hmN fun k hk ↦ ?_
            rw [runTraj_apply, trajQueryX_zero, trajQueryY_zero]; dsimp only [O]
            rw [hardOracle_eval_fst, hardProblem_f, gradX_hardObj_of_lam_ne hlam]
            have hsep0 : hSepDerivCoord (T_inst L Δ ε) k
                (((lam_inst L ε)⁻¹ • (0 : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))) k) = 0 := by
              change (if k.1 = 0 then _ else _) + (if k.1 + 1 < T then _ else 0) = 0
              simp [show k.1 ≠ 0 by omega, hpsi0, hdpsi0, hbphi0]
            have hq0 : qInnerDerivCoord (T_inst L Δ ε)
                (0 : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) k
                (((lam_inst L ε)⁻¹ • (0 : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))) k) = 0 := by
              change (if hkT : k.1 + 1 < T then _ else 0) + (if hk0 : k.1 ≠ 0 then _ else 0) = 0
              simp [dualPlus_zero, dualMinus_zero]
            rw [hardObjGradX_apply, hsep0, hq0]; ring
          refine ⟨fun i hd ↦ absurd hd (hno_disc1 i), ?_⟩
          simp only [pot, Nat.zero_add]
          split_ifs with h0 _hlt hd
          · exact Nat.zero_le _
          · exact absurd hd (hno_disc1 _)
          · omega
          · omega
        · by_cases hPT : P m = T
          · have hPm1 : P (m + 1) = T :=
              le_antisymm (discoveredPrimalCount_le L μ Δ ε σ A ω (m + 1))
                (hPT ▸ discoveredPrimalCount_mono L μ Δ ε σ A ω (Nat.le_succ m))
            refine ⟨fun i _ ↦ by have := i.2; omega, ?_⟩
            have hpot_eq : pot (m + 1) = pot m := by dsimp only [pot]; simp [hPT, hPm1]
            rw [hpot_eq, hsum_step]; exact hpot_m.trans (Nat.le_add_right _ _)
          · have hPm_lt : P m < T :=
              lt_of_le_of_ne (discoveredPrimalCount_le L μ Δ ε σ A ω m) hPT
            have hPm_pos : 1 ≤ P m := by
              by_contra h0
              have hP0 : P m = 0 := by omega
              have h1T : 1 ≤ T := by omega
              have hgx0 : (runTraj O A ω ⟨0, by omega⟩).1 ⟨0, h1T⟩ ≠ 0 := by
                rw [runTraj_apply, trajQueryX_zero, trajQueryY_zero]; dsimp only [O]
                rw [hardOracle_eval_fst, hardProblem_f, gradX_hardObj_of_lam_ne hlam]
                have hsep0 : hSepDerivCoord (T_inst L Δ ε) ⟨0, h1T⟩
                    (((lam_inst L ε)⁻¹ • (0 : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))) ⟨0, h1T⟩) =
                    -deriv chainPhi 0 := by
                  change (if (0 : ℕ) = 0 then _ else _) + (if (0 : ℕ) + 1 < T then _ else 0) = _
                  simp [hdpsi0]
                have hq0 : qInnerDerivCoord (T_inst L Δ ε)
                    (0 : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) ⟨0, h1T⟩
                    (((lam_inst L ε)⁻¹ • (0 : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))) ⟨0, h1T⟩) =
                    0 := by
                  change (if hkT : (0 : ℕ) + 1 < T then _ else 0) +
                    (if hk0 : (0 : ℕ) ≠ 0 then _ else 0) = 0
                  simp [dualPlus_zero, dualMinus_zero]
                rw [hardObjGradX_apply, hsep0, hq0, mul_zero, add_zero]
                have hL0_ne : L0_inst L ≠ 0 := fun hL0 ↦ hlam (by
                  change 2 * ε / L0_inst L = 0; rw [hL0, div_zero])
                have hdphi0 : deriv chainPhi 0 ≠ 0 := (deriv_chainPhi_pos 0).ne'
                exact mul_ne_zero (mul_ne_zero hL0_ne hlam) (neg_ne_zero.mpr hdphi0)
              have hle1 := discoveredPrimalCount_le_iff.mp (le_of_eq hP0) ⟨0, h1T⟩ ⟨0, by omega⟩
                (Nat.pos_of_ne_zero hm_pos) le_rfl
              exact hgx0 hle1
            let pIdx : Fin (T - 1) := ⟨P m - 1, by omega⟩
            have hinv_m1 : ∀ i : Fin (T - 1), dualDisc (m + 1) i → i.1 < P m := by
              intro i hd
              rcases (hdualDisc_step m i).mp hd with hd_old | ⟨_, hne⟩
              · exact hinv_m i hd_old
              · by_contra hge
                have hzero := hgy_zero_of_ge m hmN hinv_m i (by omega)
                rcases hne with h1 | h2
                · exact h1 hzero.1
                · exact h2 hzero.2
            by_cases hp_disc : dualDisc m pIdx
            · have hgx_le : ∀ k : Fin T, P m + 1 ≤ k.1 → (runTraj O A ω ⟨m, hmN⟩).1 k = 0 := by
                intro k hk
                have hxk : trajQueryX O A ω ⟨m, hmN⟩ k = 0 :=
                  trajQueryX_apply_eq_zero_of_discoveredPrimalCount_le (show P m ≤ k.1 by omega)
                have hy_prev : dualPlus (trajQueryY O A ω ⟨m, hmN⟩) ⟨k.1 - 1, by omega⟩ = 0 ∧
                    dualMinus (trajQueryY O A ω ⟨m, hmN⟩) ⟨k.1 - 1, by omega⟩ = 0 :=
                  hqueryY_zero m hmN ⟨k.1 - 1, by omega⟩ fun hd ↦ by
                    have := hinv_m ⟨k.1 - 1, by omega⟩ hd; dsimp at this; omega
                rw [runTraj_apply]; dsimp only [O] at hxk hy_prev ⊢
                rw [hardOracle_eval_fst, hardProblem_f, gradX_hardObj_of_lam_ne hlam]
                have hsep0 : hSepDerivCoord (T_inst L Δ ε) k
                    (((lam_inst L ε)⁻¹ •
                      trajQueryX (hardOracle L μ Δ ε σ) A ω ⟨m, hmN⟩) k) = 0 := by
                  change (if k.1 = 0 then _ else _) + (if k.1 + 1 < T then _ else 0) = 0
                  simp [PiLp.smul_apply, hxk, show k.1 ≠ 0 by omega, hpsi0, hdpsi0, hbphi0]
                have hq0 : qInnerDerivCoord (T_inst L Δ ε)
                    (trajQueryY (hardOracle L μ Δ ε σ) A ω ⟨m, hmN⟩) k
                    (((lam_inst L ε)⁻¹ •
                      trajQueryX (hardOracle L μ Δ ε σ) A ω ⟨m, hmN⟩) k) = 0 := by
                  change (if hkT : k.1 + 1 < T then _ else 0) + (if hk0 : k.1 ≠ 0 then _ else 0) = 0
                  simp [PiLp.smul_apply, hxk, show k.1 ≠ 0 by omega, hdpsi0, hy_prev.1, hy_prev.2]
                rw [hardObjGradX_apply, hsep0, hq0]; ring
              have hPm1_le : P (m + 1) ≤ P m + 1 :=
                hP_step m (P m + 1) (by omega) hmN hgx_le
              have hPm1_ge : P m ≤ P (m + 1) :=
                discoveredPrimalCount_mono L μ Δ ε σ A ω (Nat.le_succ m)
              have hpot_m_eq : pot m = P m := by
                dsimp only [pot]; split_ifs <;> omega
              have hpot_m1_le : pot (m + 1) ≤ P m := by
                rcases Nat.lt_or_eq_of_le hPm1_ge with hlt | heq
                · have hPm1_eq : P (m + 1) = P m + 1 := by omega
                  dsimp only [pot]
                  split_ifs with h0 _hlt1 hd1
                  · omega
                  · exfalso
                    have := hinv_m1 ⟨P (m + 1) - 1, by omega⟩ hd1
                    dsimp at this; omega
                  · omega
                  · omega
                · dsimp only [pot]; split_ifs <;> omega
              refine ⟨fun i hd ↦ (hinv_m1 i hd).trans_le hPm1_ge, ?_⟩
              rw [hsum_step]
              exact (hpot_m1_le.trans hpot_m_eq.symm.le).trans
                (hpot_m.trans (Nat.le_add_right _ _))
            · have hgx_le : ∀ k : Fin T, P m ≤ k.1 → (runTraj O A ω ⟨m, hmN⟩).1 k = 0 := by
                intro k hk
                have hxk : trajQueryX O A ω ⟨m, hmN⟩ k = 0 :=
                  trajQueryX_apply_eq_zero_of_discoveredPrimalCount_le hk
                have hy_ge : ∀ i : Fin (T - 1), P m - 1 ≤ i.1 →
                    dualPlus (trajQueryY O A ω ⟨m, hmN⟩) i = 0 ∧
                      dualMinus (trajQueryY O A ω ⟨m, hmN⟩) i = 0 := by
                  intro i hi
                  rcases eq_or_lt_of_le hi with heq | hlt
                  · have hip : i = pIdx := Fin.ext heq.symm
                    rw [hip]; exact hqueryY_zero m hmN pIdx hp_disc
                  · exact hqueryY_zero m hmN i fun hd ↦ by have := hinv_m i hd; omega
                have hy_prev := hy_ge ⟨k.1 - 1, by omega⟩ (by dsimp; omega)
                rw [runTraj_apply]; dsimp only [O] at hxk hy_prev ⊢
                rw [hardOracle_eval_fst, hardProblem_f, gradX_hardObj_of_lam_ne hlam]
                have hsep0 : hSepDerivCoord (T_inst L Δ ε) k
                    (((lam_inst L ε)⁻¹ •
                      trajQueryX (hardOracle L μ Δ ε σ) A ω ⟨m, hmN⟩) k) = 0 := by
                  change (if k.1 = 0 then _ else _) + (if k.1 + 1 < T then _ else 0) = 0
                  simp [PiLp.smul_apply, hxk, show k.1 ≠ 0 by omega, hpsi0, hdpsi0, hbphi0]
                have hq0 : qInnerDerivCoord (T_inst L Δ ε)
                    (trajQueryY (hardOracle L μ Δ ε σ) A ω ⟨m, hmN⟩) k
                    (((lam_inst L ε)⁻¹ •
                      trajQueryX (hardOracle L μ Δ ε σ) A ω ⟨m, hmN⟩) k) = 0 := by
                  change (if hkT : k.1 + 1 < T then _ else 0) + (if hk0 : k.1 ≠ 0 then _ else 0) = 0
                  simp [PiLp.smul_apply, hxk, show k.1 ≠ 0 by omega, hdpsi0, hy_prev.1, hy_prev.2]
                rw [hardObjGradX_apply, hsep0, hq0]; ring
              have hPm1_eq : P (m + 1) = P m :=
                le_antisymm (hP_step m (P m) le_rfl hmN hgx_le)
                  (discoveredPrimalCount_mono L μ Δ ε σ A ω (Nat.le_succ m))
              have hpot_m_eq : pot m = P m - 1 := by
                dsimp only [pot]; split_ifs <;> omega
              refine ⟨fun i hd ↦ hPm1_eq ▸ hinv_m1 i hd, ?_⟩
              by_cases hp_disc1 : dualDisc (m + 1) pIdx
              · have hxi_one : xi ⟨m, hmN⟩ = 1 := by
                  rcases (hdualDisc_step m pIdx).mp hp_disc1 with hd0 | ⟨_, hne⟩
                  · exact absurd hd0 hp_disc
                  · by_contra hxi0
                    have hfalse : (ω.2 ⟨m, hmN⟩ : Bool) = false := by
                      cases h : (ω.2 ⟨m, hmN⟩ : Bool)
                      · rfl
                      · exfalso; apply hxi0; dsimp only [xi]; rw [h]; rfl
                    have hy_p := hqueryY_zero m hmN pIdx hp_disc
                    have hxj : trajQueryX O A ω ⟨m, hmN⟩ ⟨P m, hPm_lt⟩ = 0 :=
                      trajQueryX_apply_eq_zero_of_discoveredPrimalCount_le le_rfl
                    have hlj_le : largestNonzeroPrimal (trajQueryX O A ω ⟨m, hmN⟩) ≤ P m :=
                      largestNonzeroPrimal_trajQueryX_le A ω ⟨m, hmN⟩
                    rw [runTraj_apply] at hne; dsimp only [O] at hne hy_p hxj
                    rw [hardOracle_eval_snd, hardProblem_f, hfalse] at hne
                    simp only [Bool.cond_false, zero_div, zero_sub] at hne
                    rcases eq_or_lt_of_le hlj_le with hlj_eq | hlj_lt
                    · have hplus_v := dualPlus_concealVec_of_eq L μ Δ ε (hlj_eq.symm ▸ hPm_pos)
                        (hlj_eq.symm ▸ Nat.le_pred_of_lt hPm_lt)
                        (i := pIdx) (by simp [pIdx, hlj_eq])
                      have hminus_v := dualMinus_concealVec_of_eq L μ Δ ε (hlj_eq.symm ▸ hPm_pos)
                        (hlj_eq.symm ▸ Nat.le_pred_of_lt hPm_lt)
                        (i := pIdx) (by simp [pIdx, hlj_eq])
                      dsimp only [O] at hplus_v hminus_v
                      have hidx1 : (⟨pIdx.1 + 1, by omega⟩ : Fin T) = ⟨P m, hPm_lt⟩ := by
                        ext; simp [pIdx]; omega
                      rcases hne with h1 | h2
                      · apply h1; rw [dualPlus_add, dualPlus_smul, dualPlus_gradY_hardObj,
                          hplus_v, hidx1]
                        simp [PiLp.smul_apply, hy_p.1, hxj, hbphi0]
                      · apply h2; rw [dualMinus_add, dualMinus_smul, dualMinus_gradY_hardObj,
                          hminus_v, hidx1]
                        simp [PiLp.smul_apply, hy_p.2, hxj, hbphi0]
                    · have hxm1 : trajQueryX O A ω ⟨m, hmN⟩ ⟨P m - 1, by omega⟩ = 0 :=
                        apply_eq_zero_of_largestNonzeroPrimal_le
                          (i := ⟨P m - 1, by omega⟩) (by dsimp; omega)
                      have hlj_p : largestNonzeroPrimal (trajQueryX O A ω ⟨m, hmN⟩) ≤ pIdx.1 := by
                        dsimp [pIdx]; omega
                      dsimp only [O] at hxm1 hlj_p
                      have hidx0 : (⟨pIdx.1, by omega⟩ : Fin T) = ⟨P m - 1, by omega⟩ := rfl
                      have hidx1 : (⟨pIdx.1 + 1, by omega⟩ : Fin T) = ⟨P m, hPm_lt⟩ := by
                        ext; simp [pIdx]; omega
                      rcases hne with h1 | h2
                      · apply h1; rw [dualPlus_add, dualPlus_smul, dualPlus_gradY_hardObj,
                          dualPlus_concealVec_of_le L μ Δ ε hlj_p, hidx0, hidx1]
                        simp [PiLp.smul_apply, hy_p.1, hxm1, hxj, hpsi0, hbphi0]
                      · apply h2; rw [dualMinus_add, dualMinus_smul, dualMinus_gradY_hardObj,
                          dualMinus_concealVec_of_le L μ Δ ε hlj_p, hidx0, hidx1]
                        simp [PiLp.smul_apply, hy_p.2, hxm1, hxj, hpsi0, hbphi0]
                have hpot_m1_eq : pot (m + 1) = P m := by
                  dsimp only [pot]
                  have hp_idx_eq : (⟨P (m + 1) - 1, by omega⟩ : Fin (T - 1)) = pIdx := by
                    ext; simp [pIdx, hPm1_eq]
                  split_ifs with h0 _hlt hd
                  · omega
                  · omega
                  · rw [hp_idx_eq] at hd; exact absurd hp_disc1 hd
                  · omega
                rw [hpot_m1_eq, hsum_step, hxi_one]; omega
              · have hpot_m1_eq : pot (m + 1) = P m - 1 := by
                  dsimp only [pot]
                  have hp_idx_eq : (⟨P (m + 1) - 1, by omega⟩ : Fin (T - 1)) = pIdx := by
                    ext; simp [pIdx, hPm1_eq]
                  split_ifs with h0 _hlt hd
                  · omega
                  · rw [hp_idx_eq] at hd; exact absurd hd hp_disc1
                  · omega
                  · omega
                rw [hpot_m1_eq, hsum_step]; omega
    have hfin := (hmain N le_rfl).2
    have hfilt_univ : Finset.univ.filter (fun s : Fin N ↦ s.1 < N) = Finset.univ := by ext s; simp
    rw [hfilt_univ] at hfin
    by_cases hPN0 : P N = 0
    · simp only [P] at hPN0; rw [hPN0]; exact Nat.zero_le _
    · have hpotN : P N - 1 ≤ pot N := by dsimp only [pot]; rw [dite_eq_right hPN0]; omega
      have := hpotN.trans hfin; dsimp only [P, xi] at this; omega

end ChainProgress

/-! ### 4. Primal-Gradient Lower Bound and Class Complexity -/

section LowerBound

/-- Explicit numerical prefactor `c_0 = 1 / (1536 e^2 C^2)`. -/
def c_lower : ℝ := 1 / (1536 * Real.exp 2 * C_const ^ 2)

theorem c_lower_def : c_lower = 1 / (1536 * Real.exp 2 * C_const ^ 2) := rfl

theorem c_lower_pos : 0 < c_lower := by
  rw [c_lower_def]; have := C_const_pos; positivity

private lemma two_mul_eps_lt_norm_gradient_primalFun_hardProblem {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (hT : 1 ≤ T_inst L Δ ε)
    {x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))}
    (hx_last : x ⟨T_inst L Δ ε - 1, by omega⟩ = 0) :
    2 * ε < ‖∇ (primalFun (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y) x‖ := by
  let P := hardProblem L μ Δ ε; let T := T_inst L Δ ε
  have hL0_pos := L0_inst_pos hL; have hlam_pos := lam_inst_pos hL hε
  have hL0_lam : L0_inst L * lam_inst L ε = 2 * ε := by
    change L0_inst L * (2 * ε / L0_inst L) = 2 * ε
    field_simp [hL0_pos.ne']
  have hfun : primalFun P.f P.Y = fun w : EuclideanSpace ℝ (Fin T) ↦
      L0_inst L * lam_inst L ε ^ 2 * chainF T ((lam_inst L ε)⁻¹ • w) :=
    funext (primalFun_hardProblem hL hμ hε hκ)
  let u := (lam_inst L ε)⁻¹ • x
  have hu_last : |u ⟨T - 1, by omega⟩| < 1 := by
    have h0 : x ⟨T - 1, by omega⟩ = 0 := hx_last; simp [u, h0]
  have hchain_gt : 1 < ‖gradient (chainF T) u‖ := one_lt_norm_gradient_chainF hT hu_last
  have hgrad_eq : gradient (primalFun P.f P.Y) x =
      (L0_inst L * lam_inst L ε) • gradient (chainF T) u := by
    rw [hfun]
    have hsc : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) ↦ (lam_inst L ε)⁻¹ • w)
        ((lam_inst L ε)⁻¹ • ContinuousLinearMap.id ℝ _) x :=
      (ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul (lam_inst L ε)⁻¹
    have hg : HasGradientAt (fun w : EuclideanSpace ℝ (Fin T) ↦
          L0_inst L * lam_inst L ε ^ 2 * chainF T ((lam_inst L ε)⁻¹ • w))
        ((L0_inst L * lam_inst L ε) • gradient (chainF T) u) x := by
      rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
      have hc := ((Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_chainF T u)).comp x hsc).const_mul (L0_inst L * lam_inst L ε ^ 2)
      refine hc.congr_fderiv ?_; ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, innerSL_apply_apply, (hasGradientAt_chainF T u).gradient]
      rw [real_inner_smul_right, real_inner_smul_left]; field_simp [hlam_pos.ne']; rfl
    exact hg.gradient
  rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg hL0_pos.le hlam_pos.le), hL0_lam]
  nlinarith

private lemma budget_lt_chain_sub_one_div_two_mul_revealProb {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    c_lower * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4) <
      ((T_inst L Δ ε : ℝ) - 1) / (2 * revealProb L μ ε σ) := by
  have hC := C_const_pos; have hC_ne : C_const ≠ 0 := hC.ne'
  have hL0 := L0_inst_pos hL; have hL0_ne : L0_inst L ≠ 0 := hL0.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'; have hε_ne : ε ≠ 0 := hε.ne'
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hexp_ne : Real.exp 2 ≠ 0 := hexp_pos.ne'
  have hT_ge2 : (2 : ℝ) ≤ (T_inst L Δ ε : ℝ) := by exact_mod_cast two_le_T_inst hε hε_dom
  have hfl : L0_inst L * Δ / (48 * ε ^ 2) < (T_inst L Δ ε : ℝ) + 1 := Nat.lt_floor_add_one _
  have hT_sub_one : L * Δ / (192 * C_const * ε ^ 2) < (T_inst L Δ ε : ℝ) - 1 := by
    have h1 : L0_inst L * Δ / (48 * ε ^ 2) < 4 * ((T_inst L Δ ε : ℝ) - 1) := by linarith
    have h2 : L0_inst L * Δ / (48 * ε ^ 2) / 4 = L * Δ / (192 * C_const * ε ^ 2) := by
      change (L / C_const) * Δ / (48 * ε ^ 2) / 4 = L * Δ / (192 * C_const * ε ^ 2)
      field_simp; ring
    linarith
  have hp_pos := revealProb_pos hL hμ hε σ
  have hdiv_eq : ((T_inst L Δ ε : ℝ) - 1) / (2 * revealProb L μ ε σ) =
      (((T_inst L Δ ε : ℝ) - 1) / 2) * (revealProb L μ ε σ)⁻¹ := by ring
  rw [hdiv_eq, inv_revealProb_eq hL hμ hε σ]
  have hhalf : L * Δ / (384 * C_const * ε ^ 2) < ((T_inst L Δ ε : ℝ) - 1) / 2 := by
    linarith [show L * Δ / (384 * C_const * ε ^ 2) = (L * Δ / (192 * C_const * ε ^ 2)) / 2 by ring]
  have hprod : (L * Δ / (384 * C_const * ε ^ 2)) *
      (1 + (L / μ) * σ ^ 2 / (4 * Real.exp 2 * C_const * ε ^ 2)) <
      (((T_inst L Δ ε : ℝ) - 1) / 2) *
        (1 + (L / μ) * σ ^ 2 / (4 * Real.exp 2 * C_const * ε ^ 2)) :=
    mul_lt_mul_of_pos_right hhalf (by positivity)
  have hexpand : (L * Δ / (384 * C_const * ε ^ 2)) *
      (1 + (L / μ) * σ ^ 2 / (4 * Real.exp 2 * C_const * ε ^ 2)) =
      L * Δ / (384 * C_const * ε ^ 2) + c_lower * ((L / μ) * L * Δ * σ ^ 2 / ε ^ 4) := by
    rw [c_lower_def]; field_simp; ring
  have hexp_ge_one : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hC_ge_one : (1 : ℝ) ≤ C_const := by change (1 : ℝ) ≤ 370; norm_num
  have hfirst_le : c_lower * (L * Δ / ε ^ 2) ≤ L * Δ / (384 * C_const * ε ^ 2) := by
    rw [c_lower_def]
    have hden : 384 * C_const * ε ^ 2 ≤ 1536 * Real.exp 2 * C_const ^ 2 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ε)
    have hrew : 1 / (1536 * Real.exp 2 * C_const ^ 2) * (L * Δ / ε ^ 2) =
        L * Δ / (1536 * Real.exp 2 * C_const ^ 2 * ε ^ 2) := by ring
    rw [hrew]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  linarith

private lemma integral_bernoulli_sum_eq (L μ Δ ε σ : ℝ) (N : ℕ)
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N (hardProblem L μ Δ ε).Y) :
    (∫ ω, (∑ t : Fin N, cond (ω.2 t : Bool) (1 : ℝ) 0)
      ∂(trajMeasure (hardOracle L μ Δ ε σ) A)) = (N : ℝ) * revealProb L μ ε σ := by
  let ν : Measure Bool := ProbabilityTheory.bernoulliMeasure true false (revealProbUnit L μ ε σ)
  have hmeas_term (t : Fin N) :
      Integrable (fun ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ) ↦
          cond (ω.2 t : Bool) (1 : ℝ) 0) (trajMeasure (hardOracle L μ Δ ε σ) A) := by
    refine Integrable.of_bound
      ((measurable_from_top (f := fun b : Bool ↦ cond b (1 : ℝ) 0)).comp
        ((measurable_pi_apply (a := t)).comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    cases (ω.2 t : Bool) <;> simp
  have hterm (t : Fin N) :
      (∫ ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ), cond (ω.2 t : Bool) (1 : ℝ) 0
        ∂(trajMeasure (hardOracle L μ Δ ε σ) A)) = revealProb L μ ε σ := by
    let g : Bool → ℝ := fun b ↦ cond b (1 : ℝ) 0
    have hg : StronglyMeasurable g := (measurable_from_top (f := g)).stronglyMeasurable
    have hgt : StronglyMeasurable (fun ξ : Fin N → Bool ↦ g (ξ t)) :=
      hg.comp_measurable (measurable_pi_apply t)
    have h1 := (MeasureTheory.measurePreserving_snd (μ := A.μ₀)
      (ν := Measure.pi fun _ : Fin N ↦ ν)).map_eq
    have h2 := (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ ν) t).map_eq
    change (∫ ω : A.Ω₀ × (Fin N → Bool), g (ω.2 t)
      ∂(A.μ₀.prod (Measure.pi fun _ : Fin N ↦ ν))) = revealProb L μ ε σ
    rw [← integral_map_of_stronglyMeasurable measurable_snd hgt, h1,
      ← integral_map_of_stronglyMeasurable (measurable_pi_apply t) hg, h2,
      ProbabilityTheory.integral_bernoulliMeasure]
    simp [g, revealProbUnit]
  have hsum_eq : ∀ s : Finset (Fin N),
      Integrable (fun ω ↦ ∑ t ∈ s, cond (ω.2 t : Bool) (1 : ℝ) 0)
        (trajMeasure (hardOracle L μ Δ ε σ) A) ∧
      (∫ ω, (∑ t ∈ s, cond (ω.2 t : Bool) (1 : ℝ) 0)
        ∂(trajMeasure (hardOracle L μ Δ ε σ) A)) = (s.card : ℝ) * revealProb L μ ε σ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      exact ⟨(hmeas_term a).add ih.1, by rw [integral_add (hmeas_term a) ih.1, hterm a, ih.2]; ring⟩
  simpa using (hsum_eq Finset.univ).2

/-- Primal-gradient lower bound: under `0 < L`, `0 < μ`, `0 < Δ`, `0 < ε`, `0 ≤ σ`,
`C ≤ L / μ`, and `ε^2 ≤ L Δ / (96 C)`, every zero-respecting algorithm with
`N ≤ ⌊c_0 (L Δ / ε^2 + (L / μ) L Δ σ^2 / ε^4)⌋` calls satisfies `𝔼[‖∇Φ(x̂^N)‖] > ε`. -/
theorem primal_grad_lower_bound {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hκ : C_const ≤ L / μ) (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) {N : ℕ}
    (hN : N ≤ Nat.floor (c_lower * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4)))
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N (hardProblem L μ Δ ε).Y) :
    ENNReal.ofReal ε < expectedGradNorm (hardOracle L μ Δ ε σ) A := by
  let P := hardProblem L μ Δ ε; let O := hardOracle L μ Δ ε σ; let T := T_inst L Δ ε
  have hσ2 : 0 ≤ σ ^ 2 := pow_nonneg hσ 2
  have hT2 : 2 ≤ T := two_le_T_inst hε hε_dom
  have hT1 : 1 ≤ T := by omega
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hlint_le : ENNReal.ofReal (2 * ε) ≤ expectedGradNorm O A := by
      calc ENNReal.ofReal (2 * ε) = ∫⁻ _, ENNReal.ofReal (2 * ε) ∂(trajMeasure O A) := by simp
        _ ≤ ∫⁻ ω, ENNReal.ofReal ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖
              ∂(trajMeasure O A) :=
            lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
              (two_mul_eps_lt_norm_gradient_primalFun_hardProblem hL hμ hε hκ hT1
                (by rw [trajOutput_zero, PiLp.zero_apply])).le
        _ = expectedGradNorm O A := rfl
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)) hlint_le
  · let μ_traj := trajMeasure O A
    let E : Set (A.Ω₀ × (Fin N → O.Ξ)) := {ω | T ≤ discoveredPrimalCount L μ Δ ε σ A ω N}
    have hE_meas : MeasurableSet E :=
      (measurable_discoveredPrimalCount L μ Δ ε σ A N) measurableSet_Ici
    let S_bern : A.Ω₀ × (Fin N → O.Ξ) → ℝ := fun ω ↦ ∑ t : Fin N, cond (ω.2 t : Bool) (1 : ℝ) 0
    have hS_meas : Measurable S_bern := Finset.measurable_sum _ fun t _ ↦
      (measurable_from_top (f := fun b : Bool ↦ cond b (1 : ℝ) 0)).comp
        ((measurable_pi_apply (a := t)).comp measurable_snd)
    have hS_nonneg : ∀ ω, 0 ≤ S_bern ω := fun ω ↦
      Finset.sum_nonneg fun t _ ↦ by cases (ω.2 t : Bool) <;> norm_num
    have hS_int : Integrable S_bern μ_traj := by
      refine Integrable.of_bound hS_meas.aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hS_nonneg ω)]
      exact (Finset.sum_le_sum (g := fun _ : Fin N ↦ (1 : ℝ)) fun t _ ↦ by
        cases (ω.2 t : Bool) <;> norm_num).trans_eq (by simp)
    have hE_sub : E ⊆ {ω | (T : ℝ) - 1 ≤ S_bern ω} := by
      intro ω hω
      have hT_le : T ≤ 1 + ∑ t : Fin N, cond (ω.2 t : Bool) (1 : ℕ) 0 :=
        hω.trans (frontier_le_one_add_sum_bernoulli L μ Δ ε σ hN_pos A ω)
      have hcast_sum : ((∑ t : Fin N, cond (ω.2 t : Bool) (1 : ℕ) 0 : ℕ) : ℝ) = S_bern ω := by
        simp only [S_bern, Nat.cast_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by cases (ω.2 t : Bool) <;> simp
      have h1 : (T : ℝ) ≤ 1 + S_bern ω :=
        (Nat.cast_le (α := ℝ).mpr hT_le).trans_eq (by rw [Nat.cast_add, Nat.cast_one, hcast_sum])
      change (T : ℝ) - 1 ≤ S_bern ω
      linarith
    have hT_sub_pos : (0 : ℝ) < (T : ℝ) - 1 :=
      sub_pos.mpr ((Nat.one_lt_cast (α := ℝ)).mpr (by omega))
    have hmarkov : ((T : ℝ) - 1) * μ_traj.real E ≤ (N : ℝ) * revealProb L μ ε σ := by
      have hmono := measureReal_mono (μ := μ_traj) hE_sub
      have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hS_nonneg) hS_int
        ((T : ℝ) - 1)
      rw [integral_bernoulli_sum_eq] at hmk; nlinarith
    have hN_real : (N : ℝ) ≤ c_lower * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4) :=
      (Nat.cast_le.mpr hN).trans (Nat.floor_le (by have := c_lower_pos; positivity))
    have hNp_lt : (N : ℝ) * revealProb L μ ε σ < ((T : ℝ) - 1) / 2 := by
      have hp_pos := revealProb_pos hL hμ hε σ
      have hmul := mul_lt_mul_of_pos_right
        (lt_of_le_of_lt hN_real (budget_lt_chain_sub_one_div_two_mul_revealProb hL hμ hΔ hε hε_dom))
        hp_pos
      have hcancel : (((T : ℝ) - 1) / (2 * revealProb L μ ε σ)) * revealProb L μ ε σ =
          ((T : ℝ) - 1) / 2 := by field_simp [hp_pos.ne']
      linarith
    have hE_real_lt : μ_traj.real E < 1 / 2 := lt_of_mul_lt_mul_left (by linarith) hT_sub_pos.le
    have hEc_meas : ENNReal.ofReal (1 / 2) < μ_traj Eᶜ := by
      rw [← ofReal_measureReal, probReal_compl_eq_one_sub hE_meas]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hgrad_Ec : ∀ ω ∈ Eᶜ, 2 * ε ≤ ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ := by
      intro ω hω
      have hlt : discoveredPrimalCount L μ Δ ε σ A ω N < T := not_le.mp hω
      exact (two_mul_eps_lt_norm_gradient_primalFun_hardProblem hL hμ hε hκ hT1
        (trajOutput_apply_eq_zero_of_discoveredPrimalCount_le
          (k := ⟨T - 1, by omega⟩) (by dsimp; omega))).le
    calc ENNReal.ofReal ε = ENNReal.ofReal (2 * ε * (1 / 2)) := by ring_nf
      _ = ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) := ENNReal.ofReal_mul (by positivity)
      _ < ENNReal.ofReal (2 * ε) * μ_traj Eᶜ :=
          ENNReal.mul_lt_mul_right (by positivity) ENNReal.ofReal_ne_top hEc_meas
      _ = ∫⁻ _ in Eᶜ, ENNReal.ofReal (2 * ε) ∂μ_traj := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in Eᶜ, ENNReal.ofReal ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ ∂μ_traj :=
          setLIntegral_mono' hE_meas.compl fun ω hω ↦ ENNReal.ofReal_le_ofReal (hgrad_Ec ω hω)
      _ ≤ ∫⁻ ω, ENNReal.ofReal ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ ∂μ_traj :=
          setLIntegral_le_lintegral _ _
      _ = expectedGradNorm O A := rfl

/-- Worst-case oracle complexity lower bound over `InClassF L μ Δ`:
`⌊c_0 (L Δ / ε^2 + (L / μ) L Δ σ^2 / ε^4)⌋ < worstCaseGradComplexity (InClassF L μ Δ) σ ε`. -/
theorem worstCaseGradComplexity_inClassF_lower_bound {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hκ : C_const ≤ L / μ) (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    (Nat.floor (c_lower * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4)) : ℕ∞) <
      worstCaseGradComplexity (InClassF L μ Δ) σ ε :=
  lt_worstCaseGradComplexity_of_hard_instance
    (hardProblem_inClassF hL hμ hΔ hε hκ hε_dom) (hardOracle L μ Δ ε σ)
    fun _ hN A ↦ primal_grad_lower_bound hL hμ hΔ hε hσ hκ hε_dom hN A

end LowerBound

end Papers.arxiv_2609_30877

end

end
