module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cavalagli, Alberto Bemporad, Mario
   Zanon, "Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted
   N-Player Linear Quadratic Games", arXiv:2606.13087 (v1), https://arxiv.org/abs/2606.13087.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13087.SymmetricMultiplicity

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Experiments, Parameter Regimes, and Rational Boundary Witnesses

Formalizes the numerical experiments, parameter sweeps, multi-branch equilibrium regimes,
finite-cost non-stabilizing equilibrium witnesses, and rational boundary counterexamples for
scalar discounted $N$-player LQ games under standard Lean axioms:

1. **Total FNE finiteness and cardinality**: `symmFNEEquivUnitSum`, `symmFNEFintype`,
   `symmStableFNEFintype`, and `card_isFNE_eq_one_add`.
2. **Symmetric 7-player multiplicity hierarchy**: `symmSevenGame`, `symmSevenMultiplicityTiers`
   ($1, 15, 57, 127$ for $\hat{p} = 0, 1, 2, 3$), `symmSevenGame_max_127` ($(10, 1, 1)$), and
   `symmSevenGame_unique_1` ($(4, 1, 1)$).
3. **7-player multi-branch curve family**: `figOneSevenGame_fifteen_fne` at $(7, 4, 1, 1/2)$
   (common pivot $3\sqrt{2} + \sqrt{3/2} - 4$, $\hat{p} = 1$, $15$ stable FNE).
4. **Heterogeneous 7-player family**: `heteroSevenSigma`, `heteroSevenGame`,
   `heteroSevenGame_max_127_distinct` ($127$ distinct stable FNE at $(1, 1, 15, 1)$), and
   `heteroSevenGame_feasible_strip` (strictly tighter strip $|S^\star + a| \le \sqrt{3} - \sqrt{2}$
   at $(2, 1/10, 7/2, 1)$ vs. the symmetric $(1/10, 7/2, 1)$ game attaining $127$ FNE).
5. **Discount sweep & non-stabilizing witnesses**: `gammaSweepSevenGame`,
   `gammaSweepSevenGame_not_stabilizing_of_le_half`,
   `gammaSweepSevenGame_stabilizing_of_ge_three_fifths`, `finiteCostExplosiveFNEWitness`, and
   `stabilizingConditionNotNecessaryWitness`.
6. **Rational boundary counterexamples & multi-root branch witness**:
   `eq23RationalTwoPlayerCounterexample`, `eq23RationalThreePlayerCounterexample`, and
   `alg1TwoRootsPerBranchWitness`.

## Source correspondence

Section 3 (Algorithm `\ref{alg:code}`), Section 4 (Assumption `\ref{ass:phi_roots}` and Eq.
`\ref{eq:N_even}`), and Section 5 (`\label{sec:numerical_results}`, Figures `\ref{fig:phi_p}`,
`\ref{fig:n_FNE}`, `\ref{fig:gammas}`) of `LQ_N_player.tex`
(`arXiv:2606.13087v1`).

## Formalization Notes

- **Boundary equality in Eq. (`\ref{eq:N_even}`)**: At $|a| = \sqrt{\sigma_0}(N - 1) +
  \sqrt{\sigma_0 + 1/\gamma}$, `eq23RationalTwoPlayerCounterexample` ($(29/11, 121/203, 1)$) and
  `eq23RationalThreePlayerCounterexample` ($(40/11, 121/203, 1)$, with explicit rational roots
  $-1, -11/5$ for $p = 1$ and $-1, -5/11$ for $p = 2$) satisfy all standing and branch
  assumptions yet yield $0$ and $3$ non-symmetric stable FNE instead of $2$ and $6$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13087

/-! ### Total FNE finiteness and cardinality helpers -/

section TotalFNEHelpers

/-- Canonical equivalence decomposing all FNE of a symmetric $N$-player game ($N \ge 2$, $a \ne 0$)
into the unique symmetric FNE and all non-symmetric FNE. -/
def symmFNEEquivUnitSum {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) :
    {kStar : Fin N → ℝ // G.IsFNE kStar} ≃
      Unit ⊕ {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} := by
  classical
  let hex := G.existsUnique_symm_isFNE (by omega) hσ ha; let ks := hex.exists.choose
  have hks : G.IsFNE (fun _ ↦ ks) := hex.exists.choose_spec
  exact
    { toFun := fun k ↦ if h : IsNonSymmProfile k.1 then Sum.inr ⟨k.1, k.2, h⟩ else Sum.inl ()
      invFun := fun s ↦ match s with
        | Sum.inl () => ⟨fun _ ↦ ks, hks⟩
        | Sum.inr k => ⟨k.1, k.2.1⟩
      left_inv := fun k ↦ by
        dsimp only; split_ifs with h
        · rfl
        · obtain ⟨c, hc⟩ := (not_isNonSymmProfile_iff_exists_const k.1).mp h
          have hc_eq : c = ks := hex.unique (by simpa [← hc] using k.2) hks
          ext i; rw [hc, hc_eq]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | k <;> dsimp only <;> split_ifs with h
        · exact absurd h (not_isNonSymmProfile_const N ks)
        · rfl
        · rfl
        · exact absurd k.2.2 h }

/-- Explicit `Fintype` instance for all feedback Nash equilibria of a symmetric $N$-player
discounted LQ game with $N \ge 2$ and $a \ne 0$. -/
@[instance_reducible]
def symmFNEFintype {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) :
    Fintype {kStar : Fin N → ℝ // G.IsFNE kStar} := let _ := nonSymmFNEFintype hN G hσ ha
  Fintype.ofEquiv _ (symmFNEEquivUnitSum hN G hσ ha).symm

/-- Explicit `Fintype` instance for all stable feedback Nash equilibria of a symmetric $N$-player
discounted LQ game with $N \ge 2$ and $a \ne 0$. -/
@[instance_reducible]
def symmStableFNEFintype {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) :
    Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar} := let _ := symmFNEFintype hN G hσ ha
  let _ : DecidablePred (fun k : {kStar : Fin N → ℝ // G.IsFNE kStar} ↦ G.IsStableFNE k.1) :=
    Classical.decPred _
  Fintype.ofEquiv {k : {kStar : Fin N → ℝ // G.IsFNE kStar} // G.IsStableFNE k.1}
    { toFun := fun k ↦ ⟨k.1.1, k.2⟩, invFun := fun k ↦ ⟨⟨k.1, k.2.1⟩, k.2⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For any symmetric $N$-player discounted LQ game ($N \ge 2$, $a \ne 0$), the total number of
feedback Nash equilibria equals `1` plus the number of non-symmetric feedback Nash equilibria. -/
theorem card_isFNE_eq_one_add {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    [Fintype {kStar : Fin N → ℝ // G.IsFNE kStar}]
    [Fintype {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsFNE kStar} =
      1 + Fintype.card {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} := by
  rw [Fintype.card_congr (symmFNEEquivUnitSum hN G hσ ha), Fintype.card_sum, Fintype.card_unit]

end TotalFNEHelpers

/-! ### Symmetric 7-player multiplicity hierarchy and multi-branch curve family -/

section SymmetricSevenBenchmarks

/-- Symmetric 7-player discounted LQ game with state parameter `a`, discount factor `γ`,
uniform state weight `σ₀`, and unit stage scaling weights `r_i = 1`. -/
def symmSevenGame (a γ σ₀ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ₀ : 0 < σ₀) :
    DiscountedLQGame 7 where
  a := a; γ := γ; γ_pos := hγ0; γ_le_one := hγ1
  σ := fun _ ↦ σ₀; σ_pos := fun _ ↦ hσ₀; r := fun _ ↦ 1; r_pos := fun _ ↦ zero_lt_one

@[simp] lemma symmSevenGame_a (a γ σ₀ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ₀ : 0 < σ₀) :
    (symmSevenGame a γ σ₀ hγ0 hγ1 hσ₀).a = a := rfl

@[simp] lemma symmSevenGame_γ (a γ σ₀ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ₀ : 0 < σ₀) :
    (symmSevenGame a γ σ₀ hγ0 hγ1 hσ₀).γ = γ := rfl

@[simp] lemma symmSevenGame_σ (a γ σ₀ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ₀ : 0 < σ₀)
    (i : Fin 7) : (symmSevenGame a γ σ₀ hγ0 hγ1 hσ₀).σ i = σ₀ := rfl

lemma symmSevenGame_isSymmetric (a γ σ₀ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ₀ : 0 < σ₀) :
    (symmSevenGame a γ σ₀ hγ0 hγ1 hσ₀).IsSymmetric σ₀ := fun _ ↦ rfl

/-- The four 7-player symmetric equilibrium multiplicity tiers
$1 + 2 \sum_{z=1}^{\hat{p}} \binom{7}{z}$ evaluate to $1, 15, 57, 127$ for
$\hat{p} = 0, 1, 2, 3$. -/
theorem symmSevenMultiplicityTiers :
    (let f : ℕ → ℕ := fun pHat ↦ 1 + 2 * ∑ z ∈ Finset.Icc 1 pHat, Nat.choose 7 z
     f 0 = 1 ∧ f 1 = 15 ∧ f 2 = 57 ∧ f 3 = 127) := by
  decide

/-- Maximal 7-player symmetric multiplicity benchmark at $(a, \gamma, \sigma_0) = (10, 1, 1)$:
the game is symmetric with stabilizing weights and admits $126$ non-symmetric stable FNE,
$127$ total stable FNE, and $127$ total FNE. -/
theorem symmSevenGame_max_127 :
    let G := symmSevenGame 10 1 1 zero_lt_one le_rfl zero_lt_one
    G.IsSymmetric 1 ∧ G.HasStabilizingWeights ∧
    (∀ [Fintype {kStar : Fin 7 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}],
      Fintype.card {kStar : Fin 7 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} = 126) ∧
    (∀ [Fintype {kStar : Fin 7 → ℝ // G.IsStableFNE kStar}],
      Fintype.card {kStar : Fin 7 → ℝ // G.IsStableFNE kStar} = 127) ∧
    (∀ [Fintype {kStar : Fin 7 → ℝ // G.IsFNE kStar}],
      Fintype.card {kStar : Fin 7 → ℝ // G.IsFNE kStar} = 127) := by
  intro G
  have hN : 2 ≤ 7 := by norm_num
  have hσ : G.IsSymmetric 1 := symmSevenGame_isSymmetric 10 1 1 zero_lt_one le_rfl zero_lt_one
  have ha : G.a ≠ 0 := by norm_num [G]
  have hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < 1 := by norm_num [G]
  have hbound : √1 * ((7 : ℝ) - 1) + √(1 + 1 / G.γ) < |G.a| := by
    have hsqrt2 : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hga : |G.a| = 10 := abs_of_pos (by norm_num [G])
    have hrhs : √1 * ((7 : ℝ) - 1) + √(1 + 1 / G.γ) = 6 + √2 := by
      simp only [G, symmSevenGame_γ, Real.sqrt_one, one_mul, one_div, inv_one]; norm_num
    linarith
  refine ⟨hσ, (G.hasStabilizingWeights_iff).mpr ⟨0, hstab⟩,
    fun [Fintype _] ↦ nonSymm_isStableFNE_card_eq_max_of_strict hN G hσ ha hstab hbound,
    fun [Fintype _] ↦ isStableFNE_card_eq_max_of_strict hN G hσ ha hstab hbound,
    fun [Fintype _] ↦ ?_⟩
  let _ := nonSymmFNEFintype hN G hσ ha
  rw [card_isFNE_eq_one_add hN G hσ ha, nonSymm_isFNE_card_eq_max_of_strict hN G hσ ha hbound]
  norm_num

private lemma symmSeven_unique_reduced_pos {t : ℝ} (ht : 0 < t) :
    √11 + √2 - 4 ≤ symmPhiReduced 7 1 4 1 1 t ∧ 0 < √11 + √2 - 4 := by
  have h11 : √11 ≤ (11 : ℝ) / (2 * t) + t / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by
    linarith [sq_nonneg ((11 : ℝ) / (2 * t) - t / 2),
      show ((11 : ℝ) / (2 * t) + t / 2) ^ 2 - 11 = ((11 : ℝ) / (2 * t) - t / 2) ^ 2 by
        field_simp [ht.ne']; ring]⟩
  have h2 : √2 ≤ √(t ^ 2 / 4 + 1 / 2 + 1 ^ 2 / (4 * t ^ 2) + 1 / 1) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg (t / 2 - 1 / (2 * t)),
      show t ^ 2 / 4 + 1 / 2 + 1 ^ 2 / (4 * t ^ 2) + 1 / 1 - 2 =
        (t / 2 - 1 / (2 * t)) ^ 2 by field_simp [ht.ne']; ring])
  have hred : symmPhiReduced 7 1 4 1 1 t =
      (11 : ℝ) / (2 * t) + t / 2 + √(t ^ 2 / 4 + 1 / 2 + 1 ^ 2 / (4 * t ^ 2) + 1 / 1) - 4 := by
    rw [symmPhiReduced_def, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
  have h11' : (3 : ℝ) < √11 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2' : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Unique-equilibrium 7-player symmetric benchmark at $(a, \gamma, \sigma_0) = (4, 1, 1)$:
$\mathrm{symmPhiReduced}$ is bounded below by $\sqrt{11} + \sqrt{2} - 4 > 0$, forcing
$\hat{p} = 0$ and a unique stable FNE. -/
theorem symmSevenGame_unique_1 :
    let G := symmSevenGame 4 1 1 zero_lt_one le_rfl zero_lt_one
    (∀ t : ℝ, 0 < t → √11 + √2 - 4 ≤ symmPhiReduced 7 1 4 1 1 t) ∧
    0 < √11 + √2 - 4 ∧ activeRootThreshold 7 4 1 1 = 0 ∧
    (∀ [Fintype {kStar : Fin 7 → ℝ // G.IsStableFNE kStar}],
      Fintype.card {kStar : Fin 7 → ℝ // G.IsStableFNE kStar} = 1) := by
  intro G
  have hN : 2 ≤ 7 := by norm_num
  have hσ : G.IsSymmetric 1 := symmSevenGame_isSymmetric 4 1 1 zero_lt_one le_rfl zero_lt_one
  have ha : G.a ≠ 0 := by norm_num [G]
  have hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < 1 := by norm_num [G]
  obtain ⟨tBar, htBar_pos, _, hkBar_eq⟩ := symmPhiCritPt_eq_neg_sign_mul (N := 7) (p := 1)
    le_rfl (by norm_num) (by norm_num : (4 : ℝ) ≠ 0) one_pos one_pos
  have hcrit1 : symmPhiCritVal 7 1 4 1 1 < 0 := by
    rw [symmPhiCritVal_eq_neg_reduced (by norm_num : (4 : ℝ) ≠ 0) one_pos one_pos
      htBar_pos hkBar_eq]
    linarith [(symmSeven_unique_reduced_pos htBar_pos).1,
      (symmSeven_unique_reduced_pos htBar_pos).2]
  have hpHat : activeRootThreshold 7 4 1 1 = 0 := by
    by_contra hne
    linarith [((le_activeRootThreshold_iff le_rfl (by norm_num : (4 : ℝ) ≠ 0) one_pos one_pos).mp
      (Nat.pos_of_ne_zero hne)).2]
  refine ⟨fun t ht ↦ (symmSeven_unique_reduced_pos ht).1,
    (symmSeven_unique_reduced_pos one_pos).2, hpHat, fun [Fintype _] ↦ ?_⟩
  let _ := nonSymmStableFNEFintype hN G hσ ha
  have hle0 := nonSymm_isStableFNE_card_le hN G hσ ha hstab
  rw [show paperMultiplicityFormula 7 G.a G.γ 1 = 0 by
    simp [G, paperMultiplicityFormula_def, hpHat]] at hle0
  rw [card_isStableFNE_eq_one_add hN G hσ ha hstab, Nat.eq_zero_of_le_zero hle0]

private lemma figOneSeven_p2_lower {t : ℝ} (ht : 0 < t) :
    √(27 / 2) - 3 ≤ symmPhiReduced 7 2 4 1 (1 / 2) t ∧ 0 < √(27 / 2) - 3 := by
  have h27 : √(27 / 2) ≤ (9 : ℝ) / (4 * t) + 3 * t / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by
    linarith [sq_nonneg ((9 : ℝ) / (4 * t) - 3 * t / 2),
      show ((9 : ℝ) / (4 * t) + 3 * t / 2) ^ 2 - 27 / 2 =
        ((9 : ℝ) / (4 * t) - 3 * t / 2) ^ 2 by field_simp [ht.ne']; ring]⟩
  have hrad1 : (1 : ℝ) ≤ √(t ^ 2 / 4 + (1 / 2) / 2 + (1 / 2) ^ 2 / (4 * t ^ 2) + 1 / 1) :=
    Real.one_le_sqrt.mpr
      (by linarith [show 0 ≤ t ^ 2 / 4 + (1 / 2) / 2 + (1 / 2) ^ 2 / (4 * t ^ 2) by positivity])
  have hred : symmPhiReduced 7 2 4 1 (1 / 2) t = (9 : ℝ) / (4 * t) + 3 * t / 2 +
      √(t ^ 2 / 4 + (1 / 2) / 2 + (1 / 2) ^ 2 / (4 * t ^ 2) + 1 / 1) - 4 := by
    rw [symmPhiReduced_def, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring_nf
  have hgt3 : (3 : ℝ) < √(27 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- 7-player multi-branch curve benchmark at $(N, a, \gamma, \sigma_0) = (7, 4, 1, 1/2)$:
all branches share the pivot value $3\sqrt{2} + \sqrt{3/2} - 4$, the $p = 1$ branch is active
with two outer roots (`symmPhiReduced 7 1 4 1 (1/2) 2 < 0`), the $p = 2$ branch is inactive
(`symmPhiReduced 7 2 4 1 (1/2) t ≥ √(27/2) - 3 > 0`), $\hat{p} = 1$, and the game has
$15$ stable FNE. -/
theorem figOneSevenGame_fifteen_fne :
    let G := symmSevenGame 4 1 (1 / 2) zero_lt_one le_rfl (by norm_num)
    (∀ p : ℕ, symmPhi 7 p 4 1 (1 / 2) (-√(1 / 2)) = 3 * √2 + √(3 / 2) - 4) ∧
    symmPhiReduced 7 1 4 1 (1 / 2) 2 < 0 ∧ symmOuterRootCount 7 1 4 1 (1 / 2) = 2 ∧
    (∀ t : ℝ, 0 < t → √(27 / 2) - 3 ≤ symmPhiReduced 7 2 4 1 (1 / 2) t) ∧
    0 < √(27 / 2) - 3 ∧ symmOuterRootCount 7 2 4 1 (1 / 2) = 0 ∧
    activeRootThreshold 7 4 1 (1 / 2) = 1 ∧
    (∀ [Fintype {kStar : Fin 7 → ℝ // G.IsStableFNE kStar}],
      Fintype.card {kStar : Fin 7 → ℝ // G.IsStableFNE kStar} = 15) := by
  intro G
  have hN : 2 ≤ 7 := by norm_num
  have hσ : G.IsSymmetric (1 / 2) :=
    symmSevenGame_isSymmetric 4 1 (1 / 2) zero_lt_one le_rfl (by norm_num)
  have ha : G.a ≠ 0 := by norm_num [G]
  have hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < 1 / 2 := by norm_num [G]
  have hσ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h6 : √(1 / 2) * 6 = 3 * √2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div,
      inv_mul_eq_iff_eq_mul₀ (by positivity), mul_left_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hpiv_val : ∀ p : ℕ, symmPhi 7 p 4 1 (1 / 2) (-√(1 / 2)) = 3 * √2 + √(3 / 2) - 4 :=
    fun p ↦ by
      rw [symmPhi_at_neg_sqrt_pos_a 7 p (by norm_num : (0 : ℝ) < 4) one_pos hσ₀,
        show ((7 : ℕ) : ℝ) - 1 = 6 by norm_num, h6, show (1 / 2 : ℝ) + 1 / 1 = 3 / 2 by norm_num]
      linarith
  have hpiv_neg : symmPivotVal 7 4 1 (1 / 2) < 0 := by
    rw [symmPivotVal_def, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      show ((7 : ℕ) : ℝ) - 1 = 6 by norm_num, h6, show (1 / 2 : ℝ) + 1 / 1 = 3 / 2 by norm_num]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (7 / 5 : ℝ) ^ 2 < 2),
      Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3 / 2)]
  have hred1_at_2 : symmPhiReduced 7 1 4 1 (1 / 2) 2 < 0 := by
    rw [symmPhiReduced_def, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      show (2 : ℝ) ^ 2 / 4 + (1 / 2) / 2 + (1 / 2) ^ 2 / (4 * 2 ^ 2) + 1 / 1 = 145 / 64 by norm_num]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (145 / 64 : ℝ) < (13 / 8) ^ 2)]
  have hcrit1_pos : 0 < symmPhiCritVal 7 1 4 1 (1 / 2) := by
    obtain ⟨tBar, htBar_pos, htBar_deriv, hkBar_eq⟩ := symmPhiCritPt_eq_neg_sign_mul (N := 7)
      (p := 1) le_rfl (by norm_num) (by norm_num : (4 : ℝ) ≠ 0) one_pos hσ₀
    rw [symmPhiCritVal_eq_neg_reduced (by norm_num : (4 : ℝ) ≠ 0) one_pos hσ₀ htBar_pos hkBar_eq]
    linarith [symmPhiReduced_crit_le (N := 7) (p := 1) le_rfl (by norm_num) (4 : ℝ)
      one_pos hσ₀ htBar_pos htBar_deriv (by norm_num : (0 : ℝ) < 2)]
  have hcrit2_neg : symmPhiCritVal 7 2 4 1 (1 / 2) < 0 := by
    obtain ⟨tBar, htBar_pos, _, hkBar_eq⟩ := symmPhiCritPt_eq_neg_sign_mul (N := 7) (p := 2)
      (by norm_num) (by norm_num) (by norm_num : (4 : ℝ) ≠ 0) one_pos hσ₀
    rw [symmPhiCritVal_eq_neg_reduced (by norm_num : (4 : ℝ) ≠ 0) one_pos hσ₀ htBar_pos hkBar_eq]
    linarith [(figOneSeven_p2_lower htBar_pos).1, (figOneSeven_p2_lower htBar_pos).2]
  have hcrit3_neg : symmPhiCritVal 7 3 4 1 (1 / 2) < 0 := by
    have hanti := symmPhi_crit_strictAnti (N := 7) (p := 2) (q := 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : (4 : ℝ) ≠ 0) one_pos hσ₀
    rw [← symmPhiCritVal_def, ← symmPhiCritVal_def] at hanti; linarith
  have hcount1 : symmOuterRootCount 7 1 4 1 (1 / 2) = 2 := by
    rw [symmOuterRootCount_def]
    simp only [Nat.reduceMul, Nat.reduceLT, ↓reduceIte, hcrit1_pos, hpiv_neg, and_self]
  have hcount2 : symmOuterRootCount 7 2 4 1 (1 / 2) = 0 := by
    rw [symmOuterRootCount_def]; simp only [Nat.reduceMul, Nat.reduceLT, ↓reduceIte,
      not_lt.mpr hcrit2_neg.le, not_le.mpr hcrit2_neg, false_and]
  have hcount3 : symmOuterRootCount 7 3 4 1 (1 / 2) = 0 := by
    rw [symmOuterRootCount_def]; simp only [Nat.reduceMul, Nat.reduceLT, ↓reduceIte,
      not_lt.mpr hcrit3_neg.le, not_le.mpr hcrit3_neg, false_and]
  have hpHat : activeRootThreshold 7 4 1 (1 / 2) = 1 := by
    have hge1 := (le_activeRootThreshold_iff le_rfl (by norm_num : (4 : ℝ) ≠ 0) one_pos hσ₀).mpr
      ⟨by norm_num, hcrit1_pos.le⟩
    have hlt2 : activeRootThreshold 7 4 1 (1 / 2) < 2 := by
      by_contra! hge2; linarith [((le_activeRootThreshold_iff (by norm_num : 1 ≤ 2)
        (by norm_num : (4 : ℝ) ≠ 0) one_pos hσ₀).mp hge2).2]
    omega
  refine ⟨hpiv_val, hred1_at_2, hcount1, fun t ht ↦ (figOneSeven_p2_lower ht).1,
    (figOneSeven_p2_lower one_pos).2, hcount2, hpHat, fun [Fintype _] ↦ ?_⟩
  let _ := nonSymmStableFNEFintype hN G hσ ha
  have hhigh : ∀ p : ℕ, 4 ≤ p → symmOuterRootCount 7 p G.a G.γ (1 / 2) = 0 := fun p hp ↦ by
    rw [symmOuterRootCount_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_lt.mpr hpiv_neg.le))]
  rw [card_isStableFNE_eq_one_add hN G hσ ha hstab, card_nonSymm_isStableFNE_eq hN G hσ ha hstab,
    show Finset.Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [hhigh 4 (by omega), hhigh 5 (by omega), hhigh 6 (by omega),
    show G.a = 4 from rfl, show G.γ = 1 from rfl, hcount1, hcount2, hcount3]; norm_num

end SymmetricSevenBenchmarks

/-! ### Heterogeneous 7-player game family -/

section HeterogeneousSevenBenchmarks

/-- Heterogeneous 7-player state weight profile
$(\hat{\sigma}, \hat{\sigma}, \hat{\sigma}, 1/2, \tilde{\sigma}, \tilde{\sigma},
\tilde{\sigma})$. -/
def heteroSevenSigma (σHat σTilde : ℝ) : Fin 7 → ℝ :=
  ![σHat, σHat, σHat, 1 / 2, σTilde, σTilde, σTilde]

/-- Definitional identity for `heteroSevenSigma`. -/
theorem heteroSevenSigma_def (σHat σTilde : ℝ) :
    heteroSevenSigma σHat σTilde = ![σHat, σHat, σHat, 1 / 2, σTilde, σTilde, σTilde] := rfl

/-- Heterogeneous 7-player discounted LQ game with state weights
`heteroSevenSigma σHat σTilde`, state parameter `a`, discount factor `γ`, and unit stage
scaling weights `r_i = 1`. -/
def heteroSevenGame (σHat σTilde a γ : ℝ) (hσHat : 0 < σHat) (hσTilde : 0 < σTilde)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : DiscountedLQGame 7 where
  a := a; γ := γ; γ_pos := hγ0; γ_le_one := hγ1
  σ := heteroSevenSigma σHat σTilde
  σ_pos := fun i ↦ by fin_cases i <;> dsimp [heteroSevenSigma] <;> positivity
  r := fun _ ↦ 1; r_pos := fun _ ↦ zero_lt_one

@[simp] lemma heteroSevenGame_a (σHat σTilde a γ : ℝ) (hσHat : 0 < σHat) (hσTilde : 0 < σTilde)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (heteroSevenGame σHat σTilde a γ hσHat hσTilde hγ0 hγ1).a = a := rfl

@[simp] lemma heteroSevenGame_γ (σHat σTilde a γ : ℝ) (hσHat : 0 < σHat) (hσTilde : 0 < σTilde)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (heteroSevenGame σHat σTilde a γ hσHat hσTilde hγ0 hγ1).γ = γ := rfl

@[simp] lemma heteroSevenGame_σ (σHat σTilde a γ : ℝ) (hσHat : 0 < σHat) (hσTilde : 0 < σTilde)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (heteroSevenGame σHat σTilde a γ hσHat hσTilde hγ0 hγ1).σ =
      heteroSevenSigma σHat σTilde := rfl

private noncomputable def heteroMax127Game : DiscountedLQGame 7 :=
  heteroSevenGame 1 1 15 1 one_pos one_pos one_pos le_rfl

private lemma heteroMax127Game_discr_eq (u : ℝ) (i : Fin 7) :
    heteroMax127Game.hyperbolicDiscr i (u - 15) =
      if i = 3 then (u ^ 2 - 1) ^ 2 - 2 * u ^ 2 else (u ^ 2 - 1) ^ 2 - 4 * u ^ 2 := by
  rw [hyperbolicDiscr_def, show heteroMax127Game.a = 15 from rfl,
    show heteroMax127Game.γ = 1 from rfl, sub_add_cancel]
  fin_cases i <;> dsimp [heteroMax127Game, heteroSevenGame, heteroSevenSigma] <;> ring_nf

private lemma heteroMax127Game_discr_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < √2 - 1) (i : Fin 7) :
    0 < heteroMax127Game.hyperbolicDiscr i (u - 15) := by
  rw [heteroMax127Game_discr_eq]
  have hsq_lt : (u + 1) ^ 2 < 2 :=
    (sq_lt_sq' (by linarith) (by linarith)).trans_eq (Real.sq_sqrt (by norm_num))
  have h4 : 0 < (u ^ 2 - 1) ^ 2 - 4 * u ^ 2 := by
    rw [show (u ^ 2 - 1) ^ 2 - 4 * u ^ 2 = (1 - u ^ 2 - 2 * u) * (1 - u ^ 2 + 2 * u) by ring]
    exact mul_pos (by linarith) (by linarith)
  split_ifs
  · linarith [sq_nonneg u]
  · exact h4

private lemma heteroMax127Game_roots_quarter_tenth (i : Fin 7) (b : Bool) :
    heteroMax127Game.hyperbolicRoot i b (1 / 40 - 15) < 0 ∧
      heteroMax127Game.hyperbolicRoot i false (1 / 40 - 15) ≤ -1599 / 80 := by
  rw [hyperbolicRoot_def, hyperbolicRoot_def, show heteroMax127Game.a = 15 from rfl,
    show heteroMax127Game.γ = 1 from rfl, sub_add_cancel]
  have hσ_pos : 0 < heteroMax127Game.σ i := heteroMax127Game.σ_pos i; have hdiscr_lt :
      heteroMax127Game.hyperbolicDiscr i (1 / 40 - 15) < (1 - (1 / 40 : ℝ) ^ 2) ^ 2 := by
    rw [hyperbolicDiscr_def, show heteroMax127Game.a = 15 from rfl,
      show heteroMax127Game.γ = 1 from rfl, sub_add_cancel]
    linarith [show (0 : ℝ) < 4 * 1 ^ 2 * heteroMax127Game.σ i * (1 / 40 : ℝ) ^ 2 by positivity]
  have hsqrt_lt : √(heteroMax127Game.hyperbolicDiscr i (1 / 40 - 15)) < 1 - (1 / 40 : ℝ) ^ 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr hdiscr_lt
  have hsqrt_nn : 0 ≤ √(heteroMax127Game.hyperbolicDiscr i (1 / 40 - 15)) := Real.sqrt_nonneg _
  refine ⟨div_neg_of_neg_of_pos ?_ (by norm_num), ?_⟩
  · cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> norm_num at hsqrt_lt ⊢ <;> linarith
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [div_le_iff₀ (by norm_num)]; linarith

private lemma heteroMax127Game_root_ge_at_pivot (i : Fin 7) (b : Bool) :
    (if i = 3 then -1 - √2 / 2 else -1) ≤ heteroMax127Game.hyperbolicRoot i b (√2 - 1 - 15) := by
  set u₁ : ℝ := √2 - 1; have hu₁_pos : 0 < u₁ := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hsqrt2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu₁_sq : u₁ ^ 2 = 3 - 2 * √2 := by dsimp [u₁]; linear_combination hsqrt2_sq
  have hquad : (u₁ ^ 2 - 1) ^ 2 = 4 * u₁ ^ 2 := by rw [hu₁_sq]; linear_combination 4 * hsqrt2_sq
  rw [hyperbolicRoot_def, show heteroMax127Game.a = 15 from rfl,
    show heteroMax127Game.γ = 1 from rfl, sub_add_cancel, heteroMax127Game_discr_eq u₁ i]
  by_cases hi : i = 3
  · simp only [hi, ↓reduceIte]
    rw [show (u₁ ^ 2 - 1) ^ 2 - 2 * u₁ ^ 2 = (√2 * u₁) ^ 2 by rw [hquad, mul_pow, hsqrt2_sq]; ring,
      Real.sqrt_sq (by positivity)]
    have hge_false : -1 - √2 / 2 ≤ (1 * u₁ ^ 2 - 1 + -1 * (√2 * u₁)) / (2 * 1 * u₁) := by
      rw [le_div_iff₀ (by positivity)]; dsimp [u₁]; ring_nf; rw [hsqrt2_sq]; linarith
    cases b
    · exact hge_false
    · simp only [↓reduceIte]
      have hnn : 0 ≤ √2 * u₁ := by positivity
      exact hge_false.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · simp only [hi, ↓reduceIte, hquad, sub_self, Real.sqrt_zero, mul_zero, add_zero]
    rw [le_div_iff₀ (by positivity)]; dsimp [u₁]; linear_combination -hsqrt2_sq

private noncomputable def heteroMax127ElimPoly (ε : Fin 7 → Bool) : Polynomial ℝ :=
  let s : Bool → ℝ := fun b ↦ if b then 1 else -1
  let c₁ := s (ε 0) + s (ε 1) + s (ε 2) + s (ε 4) + s (ε 5) + s (ε 6)
  let Q : Polynomial ℝ := Polynomial.C (-5) * .X ^ 2 - Polynomial.C 30 * .X + Polynomial.C 7
  let D₁ : Polynomial ℝ := (.X ^ 2 - 1) ^ 2 - Polynomial.C 4 * .X ^ 2
  let D₂ : Polynomial ℝ := (.X ^ 2 - 1) ^ 2 - Polynomial.C 2 * .X ^ 2
  (Q ^ 2 + D₂ - Polynomial.C (c₁ ^ 2) * D₁) ^ 2 - Polynomial.C 4 * Q ^ 2 * D₂

private lemma heteroMax127ElimPoly_ne_zero (ε : Fin 7 → Bool) : heteroMax127ElimPoly ε ≠ 0 := by
  intro hzero
  let s : Bool → ℝ := fun b ↦ if b then 1 else -1
  let c₁ := s (ε 0) + s (ε 1) + s (ε 2) + s (ε 4) + s (ε 5) + s (ε 6)
  have heval : (heteroMax127ElimPoly ε).eval (-1) = 0 := by rw [hzero, Polynomial.eval_zero]
  have hval : (heteroMax127ElimPoly ε).eval (-1) = (1022 + 4 * c₁ ^ 2) ^ 2 + 8192 := by
    simp only [heteroMax127ElimPoly, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]; ring
  linarith [show 0 < (1022 + 4 * c₁ ^ 2) ^ 2 + 8192 by positivity]

private lemma heteroMax127ElimPoly_isRoot_of_fixed (ε : Fin 7 → Bool) (S : ℝ)
    (hΔ : ∀ i : Fin 7, 0 ≤ heteroMax127Game.hyperbolicDiscr i S)
    (hSa : S + heteroMax127Game.a ≠ 0) (hfix : heteroMax127Game.canonAggregateMap ε S = S) :
    (heteroMax127ElimPoly ε).IsRoot (S + 15) := by
  rw [Polynomial.IsRoot.def]
  set u : ℝ := S + 15; have hu_ne : u ≠ 0 := hSa; have hS_sub : S = u - 15 := by dsimp [u]; ring
  set r₁ := √((u ^ 2 - 1) ^ 2 - 4 * u ^ 2); set r₂ := √((u ^ 2 - 1) ^ 2 - 2 * u ^ 2)
  have hr₁_sq : r₁ ^ 2 = (u ^ 2 - 1) ^ 2 - 4 * u ^ 2 := Real.sq_sqrt
    (by have h0 := hΔ 0; rw [hS_sub, heteroMax127Game_discr_eq u 0] at h0; simpa using h0)
  have hr₂_sq : r₂ ^ 2 = (u ^ 2 - 1) ^ 2 - 2 * u ^ 2 := Real.sq_sqrt
    (by have h3 := hΔ 3; rw [hS_sub, heteroMax127Game_discr_eq u 3] at h3; simpa using h3)
  set s : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hroot_eq : ∀ i : Fin 7, 2 * u * heteroMax127Game.hyperbolicRoot i (ε i) S =
      u ^ 2 - 1 + s (ε i) * if i = 3 then r₂ else r₁ := fun i ↦ by
    rw [hyperbolicRoot_def, show S + heteroMax127Game.a = u from rfl,
      show heteroMax127Game.γ = 1 from rfl, one_mul, hS_sub, heteroMax127Game_discr_eq u i]
    have hdiv : 2 * u * ((u ^ 2 - 1 + (if ε i then (1 : ℝ) else -1) *
        √(if i = 3 then (u ^ 2 - 1) ^ 2 - 2 * u ^ 2 else (u ^ 2 - 1) ^ 2 - 4 * u ^ 2)) /
        (2 * 1 * u)) = u ^ 2 - 1 + (if ε i then (1 : ℝ) else -1) *
          √(if i = 3 then (u ^ 2 - 1) ^ 2 - 2 * u ^ 2 else (u ^ 2 - 1) ^ 2 - 4 * u ^ 2) := by
      field_simp [hu_ne]
    rw [hdiv]; simp only [s, r₁, r₂]; split_ifs <;> ring
  have hsum2 : 2 * u * S = ∑ i : Fin 7, (u ^ 2 - 1 + s (ε i) * if i = 3 then r₂ else r₁) := by
    conv_lhs => rw [← hfix, canonAggregateMap_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hroot_eq i
  set c₁ := s (ε 0) + s (ε 1) + s (ε 2) + s (ε 4) + s (ε 5) + s (ε 6); set c₂ := s (ε 3)
  have hc₂_sq : c₂ ^ 2 = 1 := by dsimp [c₂, s]; cases ε 3 <;> norm_num
  have hlin : c₁ * r₁ + c₂ * r₂ = -5 * u ^ 2 - 30 * u + 7 := by
    have hsum_fin : (∑ i : Fin 7, (u ^ 2 - 1 + s (ε i) * if i = 3 then r₂ else r₁)) =
        7 * (u ^ 2 - 1) + c₁ * r₁ + c₂ * r₂ := by
      simp only [Fin.sum_univ_seven, Fin.isValue, Fin.reduceEq, ↓reduceIte, c₁, c₂]; ring
    linarith [show 2 * u * (u - 15) = 7 * (u ^ 2 - 1) + c₁ * r₁ + c₂ * r₂ by
      rw [← hS_sub, hsum2, hsum_fin]]
  rw [show (heteroMax127ElimPoly ε).eval u = ((-5 * u ^ 2 - 30 * u + 7) ^ 2 +
      ((u ^ 2 - 1) ^ 2 - 2 * u ^ 2) - c₁ ^ 2 * ((u ^ 2 - 1) ^ 2 - 4 * u ^ 2)) ^ 2 -
      4 * (-5 * u ^ 2 - 30 * u + 7) ^ 2 * ((u ^ 2 - 1) ^ 2 - 2 * u ^ 2) by
    simp only [heteroMax127ElimPoly, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]; ring, ← hlin, ← hr₁_sq, ← hr₂_sq,
    show ((c₁ * r₁ + c₂ * r₂) ^ 2 + r₂ ^ 2 - c₁ ^ 2 * r₁ ^ 2) ^ 2 -
      4 * (c₁ * r₁ + c₂ * r₂) ^ 2 * r₂ ^ 2 = (c₂ ^ 2 - 1) * (4 * c₁ ^ 2 * r₁ ^ 2 * r₂ ^ 2 +
        4 * c₁ * c₂ * r₁ * r₂ ^ 3 + (c₂ ^ 2 - 1) * r₂ ^ 4) by ring, hc₂_sq]
  ring

private lemma heteroMax127Game_finite :
    Finite {kStar : Fin 7 → ℝ // heteroMax127Game.IsStableFNE kStar} := by
  classical
  have hN : 0 < 7 := by norm_num
  have ha : heteroMax127Game.a ≠ 0 := by norm_num [heteroMax127Game]
  let epsOf : {kStar : Fin 7 → ℝ // heteroMax127Game.IsStableFNE kStar} → Fin 7 → Bool :=
    fun k ↦ (heteroMax127Game.exists_canonAggregateMap_eq_of_isFNE (by norm_num)
      (by norm_num [heteroMax127Game]) k.1 k.2.1).choose
  have hspec : ∀ k : {kStar : Fin 7 → ℝ // heteroMax127Game.IsStableFNE kStar},
      heteroMax127Game.canonAggregateMap (epsOf k) (policySum k.1) = policySum k.1 ∧
        ∀ i : Fin 7, k.1 i = heteroMax127Game.hyperbolicRoot i (epsOf k i) (policySum k.1) :=
    fun k ↦ (heteroMax127Game.exists_canonAggregateMap_eq_of_isFNE (by norm_num)
      (by norm_num [heteroMax127Game]) k.1 k.2.1).choose_spec
  let T := Σ ε : Fin 7 → Bool, {u : ℝ // (heteroMax127ElimPoly ε).IsRoot u}
  let _ : ∀ ε, Finite {u : ℝ // (heteroMax127ElimPoly ε).IsRoot u} :=
    fun ε ↦ (Polynomial.finite_setOfPred_isRoot (heteroMax127ElimPoly_ne_zero ε)).to_subtype
  let φ : {kStar : Fin 7 → ℝ // heteroMax127Game.IsStableFNE kStar} → T := fun k ↦
    have hSa : policySum k.1 + heteroMax127Game.a ≠ 0 := by
      have hcl := heteroMax127Game.closedLoopGain_ne_zero_of_isFNE_of_a_ne_zero hN ha k.1 k.2.1
      rwa [closedLoopGain_def, add_comm] at hcl
    have hΔ : ∀ i : Fin 7, 0 ≤ heteroMax127Game.hyperbolicDiscr i (policySum k.1) := fun i ↦ by
      refine heteroMax127Game.hyperbolicDiscr_nonneg_of_abs_le i (policySum k.1) ?_
      rw [show policySum k.1 + heteroMax127Game.a =
          heteroMax127Game.a + k.1 i + heteroMax127Game.branchHMinus i (k.1 i) by
        rw [policySum_eq_add_otherPolicySum k.1 i,
          heteroMax127Game.otherPolicySum_eq_branchHMinus_of_isFNE hN ha k.1 k.2.1 i]; ring]
      exact heteroMax127Game.abs_add_branchHMinus_le i (k.1 i)
        (heteroMax127Game.ne_zero_of_isFNE_of_a_ne_zero hN ha k.1 k.2.1 i)
    ⟨epsOf k, ⟨policySum k.1 + 15, heteroMax127ElimPoly_isRoot_of_fixed _ _ hΔ hSa (hspec k).1⟩⟩
  refine Finite.of_injective φ fun k₁ k₂ heq ↦ ?_
  have hε_eq : epsOf k₁ = epsOf k₂ := congrArg Sigma.fst heq
  have hS_eq : policySum k₁.1 = policySum k₂.1 := by linarith [congrArg (fun x : T ↦ x.2.1) heq]
  ext i; rw [(hspec k₁).2 i, (hspec k₂).2 i, hε_eq, hS_eq]

private lemma heteroMax127_branch_cont (ε : Fin 7 → Bool) :
    ContinuousOn (fun u ↦ heteroMax127Game.canonAggregateMap ε (u - 15) - (u - 15))
      (Set.Icc (1 / 40) (√2 - 1)) := by
  refine ContinuousOn.sub ?_ (continuous_id.sub continuous_const).continuousOn
  have hterm : ∀ i : Fin 7, ContinuousOn (fun u ↦ heteroMax127Game.hyperbolicRoot i (ε i) (u - 15))
      (Set.Icc (1 / 40) (√2 - 1)) := fun i ↦ by
    rw [show (fun u : ℝ ↦ heteroMax127Game.hyperbolicRoot i (ε i) (u - 15)) =
        fun u ↦ (1 * u ^ 2 - 1 + (if ε i then 1 else -1) *
          √(heteroMax127Game.hyperbolicDiscr i (u - 15))) / (2 * 1 * u) from
      funext fun u ↦ by rw [hyperbolicRoot_def, show heteroMax127Game.a = 15 from rfl,
        show heteroMax127Game.γ = 1 from rfl, sub_add_cancel]]
    refine ContinuousOn.div ?_ (by fun_prop) fun u hu ↦
      by have hu_pos : (0 : ℝ) < u := lt_of_lt_of_le (by norm_num) hu.1; positivity
    exact (by fun_prop : Continuous fun u : ℝ ↦ 1 * u ^ 2 - 1).continuousOn.add
      (continuous_const.mul (by simp only [hyperbolicDiscr_def]; fun_prop :
        Continuous fun u : ℝ ↦ heteroMax127Game.hyperbolicDiscr i (u - 15)).sqrt).continuousOn
  let f : Fin 7 → ℝ → ℝ := fun i u ↦ heteroMax127Game.hyperbolicRoot i (ε i) (u - 15)
  rw [show (fun u ↦ heteroMax127Game.canonAggregateMap ε (u - 15)) =
      fun u ↦ (((((f 0 u + f 1 u) + f 2 u) + f 3 u) + f 4 u) + f 5 u) + f 6 u from
    funext fun u ↦ by rw [canonAggregateMap_def, Fin.sum_univ_seven]]
  exact ((((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)).add
    (hterm 5)).add (hterm 6)

/-- Heterogeneous 7-player maximal-multiplicity benchmark at
$(\hat{\sigma}, \tilde{\sigma}, a, \gamma) = (1, 1, 15, 1)$: the game satisfies the
stabilizing-weight condition and admits an injection from the $127$ sign assignments
$\varepsilon \ne (\mathrm{true}, \dots, \mathrm{true})$ into stable FNE, establishing
$127 \le \mathrm{Nat.card}\ \{k^\star \mid G.\mathrm{IsStableFNE}\ k^\star\}$. -/
theorem heteroSevenGame_max_127_distinct :
    let G := heteroSevenGame 1 1 15 1 one_pos one_pos one_pos le_rfl
    G.HasStabilizingWeights ∧ (∃ f : {ε : Fin 7 → Bool // ε ≠ fun _ ↦ true} →
        {kStar : Fin 7 → ℝ // G.IsStableFNE kStar}, Function.Injective f) ∧
    127 ≤ Nat.card {kStar : Fin 7 → ℝ // G.IsStableFNE kStar} := by
  change heteroMax127Game.HasStabilizingWeights ∧ (∃ f : {ε : Fin 7 → Bool // ε ≠ fun _ ↦ true} →
        {kStar : Fin 7 → ℝ // heteroMax127Game.IsStableFNE kStar}, Function.Injective f) ∧
    127 ≤ Nat.card {kStar : Fin 7 → ℝ // heteroMax127Game.IsStableFNE kStar}
  have hN : 0 < 7 := by norm_num
  have ha : heteroMax127Game.a ≠ 0 := by norm_num [heteroMax127Game]
  have hstab_w : heteroMax127Game.HasStabilizingWeights :=
    (heteroMax127Game.hasStabilizingWeights_iff).mpr
      ⟨0, by simp [heteroMax127Game, heteroSevenSigma_def]⟩
  have hmax_eq : heteroMax127Game.maxSigma hN = 1 := by
    refine le_antisymm ?_ (by simpa [heteroMax127Game, heteroSevenSigma_def] using
      heteroMax127Game.le_maxSigma hN 0)
    rw [maxSigma_def]; refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> dsimp [heteroMax127Game, heteroSevenGame, heteroSevenSigma] <;> norm_num
  have hle_iv : (1 / 40 : ℝ) ≤ √2 - 1 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (41 / 40 : ℝ) ^ 2 < 2)]
  have hex_S : ∀ ε : {ε : Fin 7 → Bool // ε ≠ fun _ ↦ true},
      ∃ S : ℝ, 1 / 40 ≤ S + 15 ∧ S + 15 < √2 - 1 ∧
        heteroMax127Game.canonAggregateMap ε.1 S = S := by
    rintro ⟨ε, hε⟩
    obtain ⟨j, hj_false⟩ : ∃ j : Fin 7, ε j = false := by
      by_contra! hall; exact hε (funext fun j ↦ Bool.eq_true_of_not_eq_false (hall j))
    let g : ℝ → ℝ := fun u ↦ heteroMax127Game.canonAggregateMap ε (u - 15) - (u - 15)
    have hg_low : g (1 / 40) < 0 := by
      dsimp [g]; rw [canonAggregateMap_def]
      have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin 7)),
          heteroMax127Game.hyperbolicRoot i (ε i) (1 / 40 - 15) ≤
            if i = j then -1599 / 80 else 0 := fun i _ ↦ by
        split_ifs with hij
        · subst hij; rw [hj_false]; exact (heteroMax127Game_roots_quarter_tenth i false).2
        · exact (heteroMax127Game_roots_quarter_tenth i (ε i)).1.le
      linarith [(Finset.sum_le_sum hterm_le).trans_eq (by simp :
        (∑ i : Fin 7, (if i = j then (-1599 / 80 : ℝ) else 0)) = -1599 / 80)]
    have hg_high : 0 < g (√2 - 1) := by
      dsimp [g]; rw [canonAggregateMap_def]
      have hsum_ge : -7 - √2 / 2 ≤
          ∑ i : Fin 7, heteroMax127Game.hyperbolicRoot i (ε i) (√2 - 1 - 15) := by
        rw [← (by simp only [Fin.sum_univ_seven, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring :
          (∑ i : Fin 7, (if i = (3 : Fin 7) then (-1 - √2 / 2 : ℝ) else -1)) = -7 - √2 / 2)]
        exact Finset.sum_le_sum fun i _ ↦ heteroMax127Game_root_ge_at_pivot i (ε i)
      linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hle_iv (heteroMax127_branch_cont ε)
      ⟨hg_low.le, hg_high.le⟩
    have hu_ne : u ≠ √2 - 1 := fun heq ↦ by rw [heq] at hu_eq; linarith
    refine ⟨u - 15, by linarith [hu_mem.1], ?_, by dsimp [g] at hu_eq; linarith⟩
    rw [show u - 15 + 15 = u by ring]; exact lt_of_le_of_ne hu_mem.2 hu_ne
  let S_of : {ε : Fin 7 → Bool // ε ≠ fun _ ↦ true} → ℝ := fun ε ↦ (hex_S ε).choose
  let f : {ε : Fin 7 → Bool // ε ≠ fun _ ↦ true} →
      {kStar : Fin 7 → ℝ // heteroMax127Game.IsStableFNE kStar} := fun ε ↦
    ⟨fun i ↦ heteroMax127Game.hyperbolicRoot i (ε.1 i) (S_of ε), by
      have hspec := (hex_S ε).choose_spec
      have hS_le : |S_of ε + heteroMax127Game.a| ≤
          √(heteroMax127Game.maxSigma hN + 1 / heteroMax127Game.γ) -
            √(heteroMax127Game.maxSigma hN) := by
        rw [show heteroMax127Game.a = 15 from rfl, show heteroMax127Game.γ = 1 from rfl,
          hmax_eq, abs_of_pos (lt_of_lt_of_le (by norm_num) hspec.1)]; norm_num; exact hspec.2.1.le
      exact heteroMax127Game.isStableFNE_of_isFNE_of_hasStabilizingWeights hN hstab_w _
        (heteroMax127Game.isFNE_of_canonAggregateMap_eq hN ha ε.1 (S_of ε) hS_le hspec.2.2)⟩
  have hf_inj : Function.Injective f := by
    intro ε₁ ε₂ heq
    have hspec₁ := (hex_S ε₁).choose_spec; have hspec₂ := (hex_S ε₂).choose_spec
    have hk_eq : (f ε₁).1 = (f ε₂).1 := congrArg Subtype.val heq
    have hS_eq : S_of ε₁ = S_of ε₂ := by
      have h1 : policySum (f ε₁).1 = S_of ε₁ :=
        (policySum_def _).trans ((canonAggregateMap_def _ _ _).symm.trans hspec₁.2.2)
      have h2 : policySum (f ε₂).1 = S_of ε₂ :=
        (policySum_def _).trans ((canonAggregateMap_def _ _ _).symm.trans hspec₂.2.2)
      rw [← h1, ← h2, hk_eq]
    ext i
    have hi_eq : heteroMax127Game.hyperbolicRoot i (ε₁.1 i) (S_of ε₁) =
        heteroMax127Game.hyperbolicRoot i (ε₂.1 i) (S_of ε₁) := by
      have h1 : heteroMax127Game.hyperbolicRoot i (ε₁.1 i) (S_of ε₁) =
          heteroMax127Game.hyperbolicRoot i (ε₂.1 i) (S_of ε₂) := congr_fun hk_eq i
      rwa [← hS_eq] at h1
    have hdiscr_pos : 0 < heteroMax127Game.hyperbolicDiscr i (S_of ε₁) := by
      have h := heteroMax127Game_discr_pos (by linarith [hspec₁.1]) hspec₁.2.1 i
      rwa [show S_of ε₁ + 15 - 15 = S_of ε₁ by ring] at h
    have hne_branches : heteroMax127Game.hyperbolicRoot i false (S_of ε₁) ≠
        heteroMax127Game.hyperbolicRoot i true (S_of ε₁) := by
      rw [hyperbolicRoot_def, hyperbolicRoot_def]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hden_ne : 2 * heteroMax127Game.γ * (S_of ε₁ + heteroMax127Game.a) ≠ 0 := by
        rw [show heteroMax127Game.a = 15 from rfl, show heteroMax127Game.γ = 1 from rfl]; linarith
      rw [ne_eq, div_eq_div_iff hden_ne hden_ne]; intro hnum
      have hsqrt_pos := Real.sqrt_pos.mpr hdiscr_pos
      rcases mul_eq_zero.mp (show 2 * √(heteroMax127Game.hyperbolicDiscr i (S_of ε₁)) *
          (2 * heteroMax127Game.γ * (S_of ε₁ + heteroMax127Game.a)) = 0 by
        linear_combination -hnum) with h2 | hden0
      · linarith
      · exact hden_ne hden0
    cases h1 : ε₁.1 i <;> cases h2 : ε₂.1 i
    · rfl
    · rw [h1, h2] at hi_eq; exact absurd hi_eq hne_branches
    · rw [h1, h2] at hi_eq; exact absurd hi_eq.symm hne_branches
    · rfl
  refine ⟨hstab_w, ⟨f, hf_inj⟩, ?_⟩
  let _ := heteroMax127Game_finite
  rw [← (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_unique]; norm_num :
    Nat.card {ε : Fin 7 → Bool // ε ≠ fun _ ↦ true} = 127)]
  exact Nat.card_le_card_of_injective f hf_inj

/-- Feasible-strip comparison for heterogeneous vs. symmetric 7-player games:
for $G = \mathrm{heteroSevenGame}(2, 1/10, 7/2, 1)$, every FNE $k^\star$ satisfies
$|S^\star + a| \le \sqrt{3} - \sqrt{2}$, which is strictly tighter than the feasible strip
$|S^\star + a| \le \sqrt{11/10} - \sqrt{1/10}$ of the symmetric game
$\mathrm{symmSevenGame}(7/2, 1, 1/10)$ attaining $127$ FNE. -/
theorem heteroSevenGame_feasible_strip :
    let G := heteroSevenGame 2 (1 / 10) (7 / 2) 1 (by norm_num) (by norm_num) one_pos le_rfl
    let Gsymm := symmSevenGame (7 / 2) 1 (1 / 10) one_pos le_rfl (by norm_num)
    (∀ kStar : Fin 7 → ℝ, G.IsFNE kStar → |policySum kStar + G.a| ≤ √3 - √2) ∧
    √3 - √2 < √(1 / 10 + 1 / Gsymm.γ) - √(1 / 10) ∧
    Gsymm.IsSymmetric (1 / 10) ∧
    (∀ [Fintype {kStar : Fin 7 → ℝ // Gsymm.IsStableFNE kStar}],
      Fintype.card {kStar : Fin 7 → ℝ // Gsymm.IsStableFNE kStar} = 127) ∧
    (∀ [Fintype {kStar : Fin 7 → ℝ // Gsymm.IsFNE kStar}],
      Fintype.card {kStar : Fin 7 → ℝ // Gsymm.IsFNE kStar} = 127) := by
  intro G Gsymm
  have hN0 : 0 < 7 := by norm_num
  have hN2 : 2 ≤ 7 := by norm_num
  have ha : G.a ≠ 0 := by norm_num [G]
  have hstrip : ∀ kStar : Fin 7 → ℝ, G.IsFNE kStar → |policySum kStar + G.a| ≤ √3 - √2 :=
    fun kStar hfne ↦ by
      have hle := G.abs_add_branchHMinus_le 0 (kStar 0)
        (G.ne_zero_of_isFNE_of_a_ne_zero hN0 ha kStar hfne 0)
      rw [← (by rw [policySum_eq_add_otherPolicySum kStar 0,
          G.otherPolicySum_eq_branchHMinus_of_isFNE hN0 ha kStar hfne 0]; ring :
          policySum kStar + G.a = G.a + kStar 0 + G.branchHMinus 0 (kStar 0)),
        show G.σ 0 = 2 by simp [G, heteroSevenSigma_def], show G.γ = 1 from rfl] at hle
      norm_num at hle; exact hle
  have hlt_strip : √3 - √2 < √(1 / 10 + 1 / Gsymm.γ) - √(1 / 10) := by
    rw [show Gsymm.γ = 1 from rfl, show (3 : ℝ) = 2 + 1 / 1 by norm_num]
    exact strictAntiOn_sqrt_add_inv_sub_sqrt one_pos (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 / 10 : ℝ) < 2)
  have hσ_symm : Gsymm.IsSymmetric (1 / 10) :=
    symmSevenGame_isSymmetric (7 / 2) 1 (1 / 10) one_pos le_rfl (by norm_num)
  have ha_symm : Gsymm.a ≠ 0 := by norm_num [Gsymm]
  have hstab_symm : (1 - Gsymm.γ) ^ 2 / (4 * Gsymm.γ ^ 2) < 1 / 10 := by norm_num [Gsymm]
  have hbound_symm : √(1 / 10) * ((7 : ℝ) - 1) + √(1 / 10 + 1 / Gsymm.γ) < |Gsymm.a| := by
    have ha_abs : |Gsymm.a| = 7 / 2 := abs_of_pos (by norm_num [Gsymm])
    have h10_pos : (0 : ℝ) < √10 := Real.sqrt_pos.mpr (by norm_num)
    have h10_gt : (3 : ℝ) < √10 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h11_lt : √11 < 7 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [show √(1 / 10) * ((7 : ℝ) - 1) = 6 / √10 by rw [one_div, Real.sqrt_inv]; ring,
      show √(1 / 10 + 1 / Gsymm.γ) = √11 / √10 by
        rw [show Gsymm.γ = 1 from rfl, show (1 / 10 : ℝ) + 1 / 1 = 11 / 10 by norm_num,
          Real.sqrt_div (by norm_num)], ha_abs, ← add_div, div_lt_iff₀ h10_pos]
    nlinarith
  refine ⟨hstrip, hlt_strip, hσ_symm,
    fun [Fintype _] ↦ isStableFNE_card_eq_max_of_strict hN2 Gsymm hσ_symm ha_symm hstab_symm
      hbound_symm,
    fun [Fintype _] ↦ ?_⟩
  let _ := nonSymmFNEFintype hN2 Gsymm hσ_symm ha_symm
  rw [card_isFNE_eq_one_add hN2 Gsymm hσ_symm ha_symm,
    nonSymm_isFNE_card_eq_max_of_strict hN2 Gsymm hσ_symm ha_symm hbound_symm]; norm_num

end HeterogeneousSevenBenchmarks

/-! ### Discount-factor sweep and finite-cost non-stabilizing FNE witnesses -/

section DiscountSweepAndNonStabilizing

/-- 7-player discounted LQ game for the discount-factor sweep with $a = 5$, cost vector
$(1/10, 1/10, 1/10, 3/20, 1/5, 1/5, 1/5)$, and unit stage scaling weights $r_i = 1$. -/
def gammaSweepSevenGame (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : DiscountedLQGame 7 where
  a := 5; γ := γ; γ_pos := hγ0; γ_le_one := hγ1
  σ := ![1 / 10, 1 / 10, 1 / 10, 3 / 20, 1 / 5, 1 / 5, 1 / 5]
  σ_pos := fun i ↦ by fin_cases i <;> norm_num
  r := fun _ ↦ 1; r_pos := fun _ ↦ zero_lt_one

/-- For $\gamma \le 1/2$, `gammaSweepSevenGame` violates the stabilizing-weight condition
$\exists i,\, (1 - \gamma)^2 / (4\gamma^2) < \sigma_i$. -/
theorem gammaSweepSevenGame_not_stabilizing_of_le_half (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    ¬ (gammaSweepSevenGame γ hγ0 (by linarith)).HasStabilizingWeights := by
  rw [hasStabilizingWeights_iff]; rintro ⟨i, hi⟩
  have hσ_le : (gammaSweepSevenGame γ hγ0 (by linarith)).σ i ≤ 1 / 5 := by
    fin_cases i <;> simp [gammaSweepSevenGame] <;> norm_num
  rw [show (gammaSweepSevenGame γ hγ0 (by linarith)).γ = γ from rfl] at hi
  have hdiff : 0 ≤ (1 - γ) ^ 2 / (4 * γ ^ 2) - 1 / 4 := by
    rw [show (1 - γ) ^ 2 / (4 * γ ^ 2) - 1 / 4 = (1 - 2 * γ) / (4 * γ ^ 2) by
      field_simp [hγ0.ne']; ring]
    have h12 : 0 ≤ 1 - 2 * γ := by linarith
    positivity
  linarith

/-- For $3/5 \le \gamma \le 1$, `gammaSweepSevenGame` satisfies the stabilizing-weight condition
via player $4$ ($\sigma_4 = 1/5 > (1 - \gamma)^2 / (4\gamma^2)$). -/
theorem gammaSweepSevenGame_stabilizing_of_ge_three_fifths (γ : ℝ) (hγ0 : 3 / 5 ≤ γ)
    (hγ1 : γ ≤ 1) :
    (gammaSweepSevenGame γ (by linarith) hγ1).HasStabilizingWeights := by
  rw [hasStabilizingWeights_iff]; refine ⟨4, ?_⟩
  rw [show (gammaSweepSevenGame γ (by linarith) hγ1).σ 4 = 1 / 5 by simp [gammaSweepSevenGame],
    show (gammaSweepSevenGame γ (by linarith) hγ1).γ = γ from rfl]
  have hnum_le : (1 - γ) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hden_ge : 4 * (3 / 5 : ℝ) ^ 2 ≤ 4 * γ ^ 2 := by nlinarith
  linarith [div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge]

/-- Rational 2-player finite-cost explosive FNE witness ($a = 4$, $\gamma = 1/8$,
$\sigma_i = r_i = 1$, $k^\star = (-1, -1)$): $k^\star$ is an FNE with finite value function
$V_i(x_0; k^\star) = 4x_0^2$ for all $x_0$, closed-loop gain $a_{\mathrm{cl}}(k^\star) = 2$,
explosive state trajectory $x_t = 2^t$ from $x_0 = 1$, and no symmetric stable FNE exists. -/
theorem finiteCostExplosiveFNEWitness :
    let G : DiscountedLQGame 2 :=
      { a := 4, γ := 1 / 8, γ_pos := by norm_num, γ_le_one := by norm_num,
        σ := fun _ ↦ 1, σ_pos := fun _ ↦ zero_lt_one, r := fun _ ↦ 1,
        r_pos := fun _ ↦ zero_lt_one }
    let kStar : Fin 2 → ℝ := fun _ ↦ -1
    G.IsFNE kStar ∧ (∀ i x₀, G.valueFun x₀ i kStar = ENNReal.ofReal (4 * x₀ ^ 2)) ∧
    G.closedLoopGain kStar = 2 ∧ (∀ t : ℕ, G.feedbackRollout kStar 1 t = 2 ^ t) ∧
    ¬ G.IsStableFNE kStar ∧ ¬ ∃ ks : ℝ, G.IsStableFNE (fun _ ↦ ks) := by
  intro G kStar
  have hgain : G.closedLoopGain kStar = 2 := by
    simp [closedLoopGain_def, policySum_def, G, kStar]; norm_num
  have hconv : |G.closedLoopGain kStar| < 1 / √G.γ := by
    rw [hgain, abs_of_pos (by norm_num), show G.γ = 1 / 8 from rfl,
      Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_one_div]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hfne : G.IsFNE kStar := (G.isFNE_iff_forall_bestResponseFOC_of_abs_lt kStar hconv).mpr
    fun i ↦ by rw [bestResponseFOC_eq_closedLoopGain, hgain]; simp [G, kStar]; norm_num
  have hnot_stab : ¬ G.IsStableFNE kStar := fun hstab ↦ by
    have hlt := hstab.2; rw [hgain, abs_of_pos (by norm_num)] at hlt; norm_num at hlt
  refine ⟨hfne, fun i x₀ ↦ ?_, hgain,
    fun t ↦ by rw [G.feedbackRollout_eq_pow kStar 1 t, hgain, mul_one], hnot_stab, ?_⟩
  · rw [G.valueFun_eq_of_abs_lt x₀ i kStar hconv, hgain, show G.r i = 1 from rfl,
      show G.σ i = 1 from rfl, show G.γ = 1 / 8 from rfl, show kStar i = -1 from rfl]
    congr 1; ring
  · rintro ⟨ks, hks_stab⟩
    obtain ⟨_, _, huniq⟩ := G.existsUnique_symm_isFNE (by norm_num) (fun _ ↦ rfl) (by norm_num [G])
    rw [(huniq ks hks_stab.1).trans (huniq (-1) hfne).symm] at hks_stab
    exact hnot_stab hks_stab

private lemma nonStabilizingWeightsStableGame_root_abs_lt_one {k : ℝ}
    (habs : |1 + 2 * k| < 1 / √(1 / 10 : ℝ))
    (hcub : symmCubic 2 1 (1 / 10) 1 k = 0) :
    |1 + 2 * k| < 1 := by
  rw [show 1 / √(1 / 10 : ℝ) = √10 by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_one_div]] at habs
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp (habs.trans
    ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (10 : ℝ) < (16 / 5) ^ 2)))
  have hpoly : 2 * k ^ 3 + 3 * k ^ 2 - 11 * k - 1 = 0 := by
    rw [symmCubic_def] at hcub; norm_num at hcub; linarith
  have hk_neg : k < 0 := by
    by_contra! hk0
    rcases le_or_gt k 1 with hk1 | hk1
    · linarith [mul_nonpos_of_nonneg_of_nonpos hk0 (by nlinarith : 2 * k ^ 2 + 3 * k - 11 ≤ 0)]
    · linarith [mul_neg_of_pos_of_neg (by linarith : 0 < k)
        (by nlinarith : 2 * k ^ 2 + 3 * k - 11 < 0)]
  have hk_gt : -1 / 4 < k := by
    by_contra! hk_le
    set t : ℝ := -k
    have ht_poly : t * (11 + 3 * t - 2 * t ^ 2) - 1 = 0 := by dsimp [t]; linarith
    rcases le_or_gt t (3 / 2) with ht32 | ht32
    · have hinner : 11 ≤ 11 + 3 * t - 2 * t ^ 2 := by nlinarith
      linarith [show 11 / 4 ≤ t * (11 + 3 * t - 2 * t ^ 2) by nlinarith]
    · have hinner : 212 / 25 ≤ 11 + 3 * t - 2 * t ^ 2 := by nlinarith
      linarith [show (3 / 2 : ℝ) * (212 / 25) ≤ t * (11 + 3 * t - 2 * t ^ 2) by nlinarith]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Rational 2-player witness showing that `HasStabilizingWeights` is sufficient but not
necessary: for $a = 1$, $\gamma = 1/10$, $\sigma_i = r_i = 1$, `HasStabilizingWeights` fails
($(1 - \gamma)^2 / (4\gamma^2) = 81/4 > 1$), yet every FNE is a stable FNE and a stable FNE
exists. -/
theorem stabilizingConditionNotNecessaryWitness :
    let G : DiscountedLQGame 2 :=
      { a := 1, γ := 1 / 10, γ_pos := by norm_num, γ_le_one := by norm_num,
        σ := fun _ ↦ 1, σ_pos := fun _ ↦ zero_lt_one, r := fun _ ↦ 1,
        r_pos := fun _ ↦ zero_lt_one }
    ¬ G.HasStabilizingWeights ∧ (∀ kStar : Fin 2 → ℝ, G.IsFNE kStar ↔ G.IsStableFNE kStar) ∧
    ∃ kStar : Fin 2 → ℝ, G.IsStableFNE kStar := by
  intro G
  have hnot_stab_w : ¬ G.HasStabilizingWeights := by
    rw [hasStabilizingWeights_iff]; rintro ⟨i, hi⟩
    rw [show G.σ i = 1 from rfl, show G.γ = 1 / 10 from rfl] at hi; norm_num at hi
  have hN2 : 2 ≤ 2 := le_rfl; have hσ : G.IsSymmetric 1 := fun _ ↦ rfl
  have ha : G.a ≠ 0 := by norm_num [G]
  have hcrit_neg : symmPhiCritVal 2 1 G.a G.γ 1 < 0 := by
    obtain ⟨tBar, htBar_pos, _, hkBar_eq⟩ :=
      symmPhiCritPt_eq_neg_sign_mul (N := 2) (p := 1) le_rfl le_rfl ha G.γ_pos zero_lt_one
    rw [symmPhiCritVal_eq_neg_reduced ha G.γ_pos zero_lt_one htBar_pos hkBar_eq,
      symmPhiReduced_def, show G.a = 1 from rfl, show G.γ = 1 / 10 from rfl, abs_one]
    have h1 : (0 : ℝ) < ((2 * ((2 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) - 1) * 1) / (2 * tBar) := by
      positivity
    have h2 : (0 : ℝ) < ((2 * ((1 : ℕ) : ℝ) - 1) * tBar) / 2 := by positivity
    have h3 : (3 : ℝ) < √(tBar ^ 2 / 4 + 1 / 2 + 1 ^ 2 / (4 * tBar ^ 2) + 1 / (1 / 10)) :=
      Real.lt_sqrt_of_sq_lt
        (by linarith [show 0 ≤ tBar ^ 2 / 4 + 1 / 2 + 1 ^ 2 / (4 * tBar ^ 2) by positivity])
    linarith
  have hpHat : activeRootThreshold 2 G.a G.γ 1 = 0 := by
    by_contra hne
    linarith [((le_activeRootThreshold_iff le_rfl ha G.γ_pos zero_lt_one).mp
      (Nat.pos_of_ne_zero hne)).2]
  have hno_nonsymm : ∀ kStar : Fin 2 → ℝ, G.IsFNE kStar → ¬ IsNonSymmProfile kStar :=
    fun kStar hfne hnon ↦ by
      let _ := nonSymmFNEFintype hN2 G hσ ha
      have hle0 := nonSymm_isFNE_card_le hN2 G hσ ha
      rw [show paperMultiplicityFormula 2 G.a G.γ 1 = 0 by
        simp [paperMultiplicityFormula_def, hpHat]] at hle0
      have hpos : 0 < Fintype.card {k : Fin 2 → ℝ // G.IsFNE k ∧ IsNonSymmProfile k} :=
        Fintype.card_pos_iff.mpr ⟨⟨kStar, hfne, hnon⟩⟩
      omega
  have hconst_stab : ∀ ks : ℝ, G.IsFNE (fun _ ↦ ks) → G.IsStableFNE (fun _ ↦ ks) :=
    fun ks hks ↦ by
      have hks_fne := hks
      rw [G.isFNE_const_iff (by norm_num) hσ ks] at hks
      have ha_eq : G.a = 1 := rfl; have hγ_eq : G.γ = 1 / 10 := rfl
      have hcub : symmCubic 2 1 (1 / 10) 1 ks = 0 := by
        rw [symmCubic_def]; rw [ha_eq, hγ_eq] at hks; linarith [hks.2]
      refine (G.isStableFNE_iff _).mpr ⟨hks_fne, ?_⟩
      simp only [closedLoopGain_def, policySum_def, Fin.sum_univ_two, ha_eq, ← two_mul]
      exact nonStabilizingWeightsStableGame_root_abs_lt_one
        (by simpa [ha_eq, hγ_eq] using hks.1) hcub
  obtain ⟨ks, hks, _⟩ := G.existsUnique_symm_isFNE (by norm_num) hσ ha
  exact ⟨hnot_stab_w, fun kStar ↦ ⟨fun hfne ↦ by
    obtain ⟨c, rfl⟩ := (not_isNonSymmProfile_iff_exists_const kStar).mp (hno_nonsymm kStar hfne)
    exact hconst_stab c hfne, fun hstab ↦ hstab.1⟩, ⟨fun _ ↦ ks, hconst_stab ks hks⟩⟩

end DiscountSweepAndNonStabilizing

/-! ### Rational boundary counterexamples and multi-root branch witness -/

section RationalBoundaryAndMultiRoot

/-- Rational 2-player boundary counterexample to the non-strict maximal multiplicity condition:
at $(a, \gamma, \sigma_0) = (29/11, 121/203, 1)$, `HasStabilizingWeights` holds and
$|a| = \sqrt{\sigma_0}(2 - 1) + \sqrt{\sigma_0 + 1/\gamma} = 29/11$, yet there are $0$
non-symmetric stable FNE ($\ne 2^2 - 2$) and $1$ total stable FNE. -/
theorem eq23RationalTwoPlayerCounterexample :
    let G : DiscountedLQGame 2 :=
      { a := 29 / 11, γ := 121 / 203, γ_pos := by norm_num, γ_le_one := by norm_num,
        σ := fun _ ↦ 1, σ_pos := fun _ ↦ zero_lt_one, r := fun _ ↦ 1,
        r_pos := fun _ ↦ zero_lt_one }
    G.IsSymmetric 1 ∧ G.HasStabilizingWeights ∧ |G.a| = √1 * ((2 : ℝ) - 1) + √(1 + 1 / G.γ) ∧
    (∀ [Fintype {kStar : Fin 2 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}],
      Fintype.card {kStar : Fin 2 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} = 0 ∧
      Fintype.card {kStar : Fin 2 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} ≠
        2 ^ 2 - 2) ∧ (∀ [Fintype {kStar : Fin 2 → ℝ // G.IsStableFNE kStar}],
      Fintype.card {kStar : Fin 2 → ℝ // G.IsStableFNE kStar} = 1) := by
  intro G
  have hN : 2 ≤ 2 := le_rfl; have hσ : G.IsSymmetric 1 := fun _ ↦ rfl
  have ha : G.a ≠ 0 := by norm_num [G]
  have hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < 1 := by norm_num [G]
  have hsqrt_val : √(1 + 1 / G.γ) = 18 / 11 := by
    rw [show (1 : ℝ) + 1 / G.γ = (18 / 11) ^ 2 by norm_num [G], Real.sqrt_sq (by norm_num)]
  have hbound_eq : |G.a| = √1 * ((2 : ℝ) - 1) + √(1 + 1 / G.γ) := by
    rw [hsqrt_val, Real.sqrt_one, abs_of_pos (by norm_num [G])]; norm_num [G]
  have hcard0_fn : ∀ [Fintype {kStar : Fin 2 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}],
      Fintype.card {kStar : Fin 2 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} = 0 := by
    intro _; rw [card_nonSymm_isStableFNE_eq hN G hσ ha hstab]
    let _ := nonSymmFNEFintype hN G hσ ha
    rw [← card_nonSymm_isFNE_eq hN G hσ ha, nonSymm_isFNE_card_at_boundary hN G hσ ha hbound_eq,
      show Finset.Ico 1 ((2 + 1) / 2) = ∅ by decide, Finset.sum_empty]
  refine ⟨hσ, (G.hasStabilizingWeights_iff).mpr ⟨0, hstab⟩, hbound_eq,
    fun [Fintype _] ↦ ⟨hcard0_fn, by rw [hcard0_fn]; norm_num⟩, fun [Fintype _] ↦ ?_⟩
  let _ := nonSymmStableFNEFintype hN G hσ ha
  rw [card_isStableFNE_eq_one_add hN G hσ ha hstab, hcard0_fn]

/-- Rational 3-player boundary counterexample: at $(a, \gamma, \sigma_0) = (40/11, 121/203, 1)$,
`HasStabilizingWeights` holds, $|a| = \sqrt{\sigma_0}(3 - 1) + \sqrt{\sigma_0 + 1/\gamma} = 40/11$,
and the two-root branch assumption holds for every $p \in \{1, 2\}$ with explicit distinct
rational roots ($-1, -11/5$ for $p = 1$ and $-1, -5/11$ for $p = 2$), yet the game admits only
$3$ non-symmetric stable FNE ($\ne 2^3 - 2 = 6$) and $4$ total stable FNE. -/
theorem eq23RationalThreePlayerCounterexample :
    let G : DiscountedLQGame 3 :=
      { a := 40 / 11, γ := 121 / 203, γ_pos := by norm_num, γ_le_one := by norm_num,
        σ := fun _ ↦ 1, σ_pos := fun _ ↦ zero_lt_one, r := fun _ ↦ 1,
        r_pos := fun _ ↦ zero_lt_one }
    G.IsSymmetric 1 ∧ G.HasStabilizingWeights ∧ |G.a| = √1 * ((3 : ℝ) - 1) + √(1 + 1 / G.γ) ∧
    (∀ p ∈ Finset.Icc 1 (3 - 1), ∃ k₁ k₂ : ℚ, (k₁ : ℝ) ≠ 0 ∧ (k₂ : ℝ) ≠ 0 ∧ k₁ ≠ k₂ ∧
        symmPhi 3 p G.a G.γ 1 k₁ = 0 ∧ symmPhi 3 p G.a G.γ 1 k₂ = 0 ∧
        ∀ k : ℝ, k ≠ 0 → symmPhi 3 p G.a G.γ 1 k = 0 → k = k₁ ∨ k = k₂) ∧
    symmPhi 3 1 G.a G.γ 1 (-1) = 0 ∧ symmPhi 3 1 G.a G.γ 1 (-11 / 5) = 0 ∧
    symmPhi 3 2 G.a G.γ 1 (-1) = 0 ∧ symmPhi 3 2 G.a G.γ 1 (-5 / 11) = 0 ∧
    (∀ [Fintype {kStar : Fin 3 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}],
      Fintype.card {kStar : Fin 3 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} = 3 ∧
      Fintype.card {kStar : Fin 3 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} ≠
        2 ^ 3 - 2) ∧ (∀ [Fintype {kStar : Fin 3 → ℝ // G.IsStableFNE kStar}],
      Fintype.card {kStar : Fin 3 → ℝ // G.IsStableFNE kStar} = 4) := by
  intro G
  have hN : 2 ≤ 3 := by norm_num
  have hσ : G.IsSymmetric 1 := fun _ ↦ rfl
  have ha : G.a ≠ 0 := by norm_num [G]
  have hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < 1 := by norm_num [G]
  have hsqrt_val : √(1 + 1 / G.γ) = 18 / 11 := by
    rw [show (1 : ℝ) + 1 / G.γ = (18 / 11) ^ 2 by norm_num [G], Real.sqrt_sq (by norm_num)]
  have hbound_eq : |G.a| = √1 * ((3 : ℝ) - 1) + √(1 + 1 / G.γ) := by
    rw [hsqrt_val, Real.sqrt_one, abs_of_pos (by norm_num [G])]; norm_num [G]
  have hphi1_neg1 : symmPhi 3 1 G.a G.γ 1 (-1) = 0 := by
    have h1 := symmPhi_at_neg_sign_sqrt 3 1 ha G.γ_pos zero_lt_one
    have hsign_pos : Real.sign G.a = 1 := Real.sign_of_pos (by norm_num [G])
    rw [hsign_pos, Real.sign_neg, hsign_pos, Real.sqrt_one, hbound_eq] at h1; linarith
  have hphi1_rat : symmPhi 3 1 G.a G.γ 1 (-11 / 5) = 0 := by
    rw [symmPhi_def, show G.a = 40 / 11 from rfl, show G.γ = 121 / 203 from rfl,
      show (121 / 203 : ℝ) ^ 2 * ((-11 / 5 : ℝ) ^ 2 + 1) ^ 2 +
        4 * (121 / 203) * (-11 / 5) ^ 2 = ((121 * 204 : ℝ) / (203 * 25)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hphi2_neg1 : symmPhi 3 2 G.a G.γ 1 (-1) = 0 := by
    have hdiv := symmPhi_div_eq (N := 3) (p := 2) (by norm_num) G.a G.γ_pos zero_lt_one
      (by norm_num : (-1 : ℝ) ≠ 0); norm_num at hdiv; rwa [hdiv]
  have hphi2_rat : symmPhi 3 2 G.a G.γ 1 (-5 / 11) = 0 := by
    have hdiv := symmPhi_div_eq (N := 3) (p := 2) (by norm_num) G.a G.γ_pos zero_lt_one
      (by norm_num : (-11 / 5 : ℝ) ≠ 0)
    rwa [show 3 - 2 = 1 from rfl, show (1 : ℝ) / (-11 / 5) = -5 / 11 by norm_num, hphi1_rat] at hdiv
  have hcrit1_pos : 0 < symmPhiCritVal 3 1 G.a G.γ 1 := by
    have hpiv0 := (symmPivotVal_eq_zero_iff 3 G.a G.γ 1).mpr hbound_eq
    linarith [symmPivotVal_lt_critVal_of_two_mul_lt (N := 3) (p := 1) le_rfl (by norm_num)
      ha G.γ_pos zero_lt_one]
  have huniq1 : ∀ k : ℝ, k ≠ 0 → symmPhi 3 1 G.a G.γ 1 k = 0 →
      k = (-1 : ℚ) ∨ k = (-11 / 5 : ℚ) := by
    obtain ⟨r₁, r₂, _, _, _, _, _, _, _, hr_uniq⟩ := symmPhi_two_roots_of_crit_pos (N := 3) (p := 1)
      le_rfl (by norm_num) ha G.γ_pos zero_lt_one hcrit1_pos
    have h1_or := hr_uniq (-1) (by norm_num) hphi1_neg1
    have h2_or := hr_uniq (-11 / 5) (by norm_num) hphi1_rat
    intro k hk hphi; have hk_or := hr_uniq k hk hphi; push_cast
    rcases h1_or with h1 | h1 <;> rcases h2_or with h2 | h2
    · linarith
    · rw [← h1, ← h2] at hk_or; exact hk_or
    · rw [← h1, ← h2] at hk_or; exact hk_or.symm
    · linarith
  have huniq2 : ∀ k : ℝ, k ≠ 0 → symmPhi 3 2 G.a G.γ 1 k = 0 →
      k = (-1 : ℚ) ∨ k = (-5 / 11 : ℚ) := fun k hk hphi ↦ by
    have hdiv := symmPhi_div_eq (N := 3) (p := 1) (by norm_num) G.a G.γ_pos zero_lt_one hk
    rw [show 3 - 1 = 2 from rfl, hphi] at hdiv
    rcases huniq1 (1 / k) (one_div_ne_zero hk) hdiv with h_eq | h_eq
    · push_cast at h_eq ⊢; left
      rw [one_div, inv_eq_iff_eq_inv, inv_neg, inv_one] at h_eq; exact h_eq
    · push_cast at h_eq ⊢; right; rw [one_div, inv_eq_iff_eq_inv] at h_eq; rw [h_eq]; norm_num
  have hass1 : ∀ p ∈ Finset.Icc 1 (3 - 1), ∃ k₁ k₂ : ℚ, (k₁ : ℝ) ≠ 0 ∧ (k₂ : ℝ) ≠ 0 ∧ k₁ ≠ k₂ ∧
        symmPhi 3 p G.a G.γ 1 k₁ = 0 ∧ symmPhi 3 p G.a G.γ 1 k₂ = 0 ∧
        ∀ k : ℝ, k ≠ 0 → symmPhi 3 p G.a G.γ 1 k = 0 → k = k₁ ∨ k = k₂ := fun p hp ↦ by
    rcases (by rw [Finset.mem_Icc] at hp; omega : p = 1 ∨ p = 2) with rfl | rfl
    · exact ⟨-1, -11 / 5, by norm_num, by norm_num, by norm_num, by push_cast; exact hphi1_neg1,
        by push_cast; exact hphi1_rat, huniq1⟩
    · exact ⟨-1, -5 / 11, by norm_num, by norm_num, by norm_num, by push_cast; exact hphi2_neg1,
        by push_cast; exact hphi2_rat, huniq2⟩
  have hcard3_fn : ∀ [Fintype {kStar : Fin 3 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}],
      Fintype.card {kStar : Fin 3 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} = 3 := by
    intro _; rw [card_nonSymm_isStableFNE_eq hN G hσ ha hstab]
    let _ := nonSymmFNEFintype hN G hσ ha
    rw [← card_nonSymm_isFNE_eq hN G hσ ha,
      (odd_N_boundary_half_multiplicity (m := 1) le_rfl G hσ ha hbound_eq).2]; norm_num
  refine ⟨hσ, (G.hasStabilizingWeights_iff).mpr ⟨0, hstab⟩, hbound_eq, hass1, hphi1_neg1, hphi1_rat,
    hphi2_neg1, hphi2_rat, fun [Fintype _] ↦ ⟨hcard3_fn, by rw [hcard3_fn]; norm_num⟩,
    fun [Fintype _] ↦ ?_⟩
  let _ := nonSymmStableFNEFintype hN G hσ ha
  rw [card_isStableFNE_eq_one_add hN G hσ ha hstab, hcard3_fn]

private lemma alg1_branch_eval (G : DiscountedLQGame 2)
    (ha : G.a = 16 / 5) (hγ : G.γ = 1) (hσ0 : G.σ 0 = 1) (hσ1 : G.σ 1 = 1 / 4)
    {u : ℝ} (hu : u ≠ 0) :
    let ε : Fin 2 → Bool := ![true, false]
    G.canonAggregateMap ε (u - 16 / 5) - (u - 16 / 5) =
      (√((u ^ 2 - 1) ^ 2 - 4 * u ^ 2) - √((u ^ 2 - 1) ^ 2 - u ^ 2) - (2 - 32 / 5 * u)) /
        (2 * u) := by
  intro ε; rw [canonAggregateMap_def, Fin.sum_univ_two, hyperbolicRoot_def, hyperbolicRoot_def]
  have hd0 : G.hyperbolicDiscr 0 (u - 16 / 5) = (u ^ 2 - 1) ^ 2 - 4 * u ^ 2 := by
    rw [hyperbolicDiscr_def, ha, hγ, hσ0, sub_add_cancel]; ring
  have hd1 : G.hyperbolicDiscr 1 (u - 16 / 5) = (u ^ 2 - 1) ^ 2 - u ^ 2 := by
    rw [hyperbolicDiscr_def, ha, hγ, hσ1, sub_add_cancel]; ring
  rw [ha, hγ, show ε 0 = true from rfl, show ε 1 = false from rfl, hd0, hd1, sub_add_cancel]
  simp only [↓reduceIte, Bool.false_eq_true]; field_simp [hu]; ring

/-- Multi-root branch witness for the general aggregate fixed-point method: for the heterogeneous
2-player game $(a = 16/5, \gamma = 1, \sigma = (1, 1/4))$, `HasStabilizingWeights` holds and the
single sign branch $\varepsilon = (\mathrm{true}, \mathrm{false})$ admits two distinct feasible
fixed points $S_1 < S_2$ of $S_\varepsilon(S) = S$, yielding two distinct stable FNE
$k_1^\star \ne k_2^\star$. -/
theorem alg1TwoRootsPerBranchWitness :
    let G : DiscountedLQGame 2 :=
      { a := 16 / 5, γ := 1, γ_pos := zero_lt_one, γ_le_one := le_rfl,
        σ := ![1, 1 / 4], σ_pos := fun i ↦ by fin_cases i <;> norm_num,
        r := fun _ ↦ 1, r_pos := fun _ ↦ zero_lt_one }
    let ε : Fin 2 → Bool := ![true, false]
    G.HasStabilizingWeights ∧ ∃ S₁ S₂ : ℝ, S₁ < S₂ ∧
      |S₁ + G.a| ≤ √(G.maxSigma (by norm_num) + 1 / G.γ) - √(G.maxSigma (by norm_num)) ∧
      |S₂ + G.a| ≤ √(G.maxSigma (by norm_num) + 1 / G.γ) - √(G.maxSigma (by norm_num)) ∧
      G.canonAggregateMap ε S₁ = S₁ ∧ G.canonAggregateMap ε S₂ = S₂ ∧
      let k₁ : Fin 2 → ℝ := fun i ↦ G.hyperbolicRoot i (ε i) S₁
      let k₂ : Fin 2 → ℝ := fun i ↦ G.hyperbolicRoot i (ε i) S₂
      k₁ ≠ k₂ ∧ G.IsStableFNE k₁ ∧ G.IsStableFNE k₂ := by
  intro G ε
  have hN : 0 < 2 := by norm_num
  have ha : G.a ≠ 0 := by norm_num [G]
  have hstab_w : G.HasStabilizingWeights := (G.hasStabilizingWeights_iff).mpr ⟨0, by simp [G]⟩
  have hmax_eq : G.maxSigma hN = 1 := by
    refine le_antisymm ?_ (by simpa [G] using G.le_maxSigma hN 0)
    rw [maxSigma_def]; refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> dsimp [G] <;> norm_num
  let g : ℝ → ℝ := fun u ↦ G.canonAggregateMap ε (u - 16 / 5) - (u - 16 / 5)
  have hg_eval : ∀ {u : ℝ}, u ≠ 0 →
      g u = (√((u ^ 2 - 1) ^ 2 - 4 * u ^ 2) - √((u ^ 2 - 1) ^ 2 - u ^ 2) -
        (2 - 32 / 5 * u)) / (2 * u) := fun hu ↦ alg1_branch_eval G rfl rfl rfl rfl hu
  have hg_low : g (1 / 3) < 0 := by
    rw [hg_eval (by norm_num)]; refine div_neg_of_neg_of_pos ?_ (by norm_num)
    rw [show ((1 / 3 : ℝ) ^ 2 - 1) ^ 2 - 4 * (1 / 3 : ℝ) ^ 2 = 28 / 81 by norm_num,
      show ((1 / 3 : ℝ) ^ 2 - 1) ^ 2 - (1 / 3 : ℝ) ^ 2 = 55 / 81 by norm_num]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (28 / 81 : ℝ) < (3 / 5) ^ 2),
      Real.lt_sqrt_of_sq_lt (by norm_num : (37 / 45 : ℝ) ^ 2 < 55 / 81)]
  have hg_mid : 0 < g (3 / 8) := by
    rw [hg_eval (by norm_num)]; refine div_pos ?_ (by norm_num)
    rw [show ((3 / 8 : ℝ) ^ 2 - 1) ^ 2 - 4 * (3 / 8 : ℝ) ^ 2 = 721 / 4096 by norm_num,
      show ((3 / 8 : ℝ) ^ 2 - 1) ^ 2 - (3 / 8 : ℝ) ^ 2 = 2449 / 4096 by norm_num]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (67 / 160 : ℝ) ^ 2 < 721 / 4096),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2449 / 4096 : ℝ) < (31 / 40) ^ 2)]
  have hg_high : g (√2 - 1) < 0 := by
    set u₁ : ℝ := √2 - 1
    have hu₁_pos : 0 < u₁ := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
    rw [hg_eval hu₁_pos.ne']; refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hsqrt2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hu₁_sq : u₁ ^ 2 = 3 - 2 * √2 := by dsimp [u₁]; linear_combination hsqrt2_sq
    have hquad : (u₁ ^ 2 - 1) ^ 2 = 4 * u₁ ^ 2 := by rw [hu₁_sq]; linear_combination 4 * hsqrt2_sq
    have hd1 : (u₁ ^ 2 - 1) ^ 2 - 4 * u₁ ^ 2 = 0 := by linarith
    have hd2 : (u₁ ^ 2 - 1) ^ 2 - u₁ ^ 2 = (√3 * u₁) ^ 2 := by
      rw [hquad, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hd1, hd2, Real.sqrt_zero, Real.sqrt_sq (by positivity), zero_sub]
    have hsqrt3 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsqrt2 : √2 < 71 / 50 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hu₁_lt : u₁ < 21 / 50 := by dsimp [u₁]; linarith
    have hcoeff_pos : 0 < 32 / 5 - √3 := by
      linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (3 : ℝ) < 2 ^ 2)]
    linarith [show (32 / 5 - √3) * u₁ < (47 / 10) * (21 / 50) by nlinarith]
  have hcont : ContinuousOn g (Set.Icc (1 / 3) (√2 - 1)) := ContinuousOn.congr (ContinuousOn.div
    (((by fun_prop : Continuous fun u : ℝ ↦ √((u ^ 2 - 1) ^ 2 - 4 * u ^ 2)).sub
      (by fun_prop : Continuous fun u : ℝ ↦ √((u ^ 2 - 1) ^ 2 - u ^ 2))).sub
      (by fun_prop)).continuousOn (by fun_prop) fun u hu ↦
      by have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1; positivity)
    (fun u hu ↦ hg_eval (lt_of_lt_of_le (by norm_num) hu.1).ne')
  have h13_38 : (1 / 3 : ℝ) ≤ 3 / 8 := by norm_num
  have h38_hi : (3 / 8 : ℝ) ≤ √2 - 1 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (11 / 8 : ℝ) ^ 2 < 2)]
  obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := intermediate_value_Icc h13_38
    (hcont.mono (Set.Icc_subset_Icc_right h38_hi)) ⟨hg_low.le, hg_mid.le⟩
  obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ := intermediate_value_Icc' h38_hi
    (hcont.mono (Set.Icc_subset_Icc_left h13_38)) ⟨hg_high.le, hg_mid.le⟩
  have hu₁_lt : u₁ < 3 / 8 := lt_of_le_of_ne hu₁_mem.2 fun h ↦ by rw [h] at hu₁_eq; linarith
  have hu₂_gt : 3 / 8 < u₂ := lt_of_le_of_ne hu₂_mem.1 fun h ↦ by rw [← h] at hu₂_eq; linarith
  have hfeas_eq : √(G.maxSigma hN + 1 / G.γ) - √(G.maxSigma hN) = √2 - 1 := by
    rw [show G.γ = 1 from rfl, hmax_eq]; norm_num
  have hS₁ : |u₁ - 16 / 5 + G.a| ≤ √(G.maxSigma hN + 1 / G.γ) - √(G.maxSigma hN) := by
    rw [hfeas_eq, show G.a = 16 / 5 from rfl, show u₁ - 16 / 5 + 16 / 5 = u₁ by ring,
      abs_of_pos (lt_of_lt_of_le (by norm_num) hu₁_mem.1)]; exact hu₁_mem.2.trans h38_hi
  have hS₂ : |u₂ - 16 / 5 + G.a| ≤ √(G.maxSigma hN + 1 / G.γ) - √(G.maxSigma hN) := by
    rw [hfeas_eq, show G.a = 16 / 5 from rfl, show u₂ - 16 / 5 + 16 / 5 = u₂ by ring,
      abs_of_pos (lt_trans (by norm_num) hu₂_gt)]; exact hu₂_mem.2
  have hfix₁ : G.canonAggregateMap ε (u₁ - 16 / 5) = u₁ - 16 / 5 := by dsimp [g] at hu₁_eq; linarith
  have hfix₂ : G.canonAggregateMap ε (u₂ - 16 / 5) = u₂ - 16 / 5 := by dsimp [g] at hu₂_eq; linarith
  refine ⟨hstab_w, u₁ - 16 / 5, u₂ - 16 / 5, by linarith, hS₁, hS₂, hfix₁, hfix₂, ?_,
    G.isStableFNE_of_isFNE_of_hasStabilizingWeights hN hstab_w _
      (G.isFNE_of_canonAggregateMap_eq hN ha ε (u₁ - 16 / 5) hS₁ hfix₁),
    G.isStableFNE_of_isFNE_of_hasStabilizingWeights hN hstab_w _
      (G.isFNE_of_canonAggregateMap_eq hN ha ε (u₂ - 16 / 5) hS₂ hfix₂)⟩
  intro hkeq
  have hsum1 := (policySum_def _).trans ((canonAggregateMap_def _ _ _).symm.trans hfix₁)
  have hsum2 := (policySum_def _).trans ((canonAggregateMap_def _ _ _).symm.trans hfix₂)
  linarith [show u₁ - 16 / 5 = u₂ - 16 / 5 by rw [← hsum1, ← hsum2, hkeq]]

end RationalBoundaryAndMultiRoot

end Papers.arxiv_2606_13087
