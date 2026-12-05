module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2608_29756.AsymptoticsTime
public import Papers.arxiv_2608_29756.ChannelError
public import Papers.arxiv_2608_29756.Uniqueness

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

This module provides explicit, non-degenerate joint-hypothesis witnesses for the main theorems of
*Pathwise Random Hamiltonian Simulation* (`arXiv:2608.29756`), certifying that every headline
theorem's standing and local hypotheses are jointly satisfiable on intended-domain objects:

1. **Quasi-probability existence, uniqueness, signedness, and `ℓ¹` bound**: a 3-term non-uniform
   distribution `μ = (1/2, 1/3, 1/6)` at order `M = 3`, exhibiting a strictly negative weight
   `q_3(0, 0, 0) = -1/16` alongside `IsOrderMScheme`, `∑ q_3 = 1`, uniqueness, and
   `1 < ‖q_3‖₁ ≤ Nat.choose 5 3`.
2. **Non-commuting Banach-algebra channel error**: 2-term non-commuting Pauli generators
   `(σ_x, σ_z)` in `Matrix (Fin 2) (Fin 2) ℂ` under the `ℓ^∞` operator norm, jointly instantiating
   `prhsChannel_sub_exactChannel_norm_le`, `prhsChannel_sub_exactChannel_norm_le_choose`, and
   `prhsChannel_one_sub_exactChannel_norm_le`.
3. **Asymptotic `η`-ceiling (`Corollary 3.1`)**: a non-subsingleton 2-term alphabet (`Fin 2`)
   satisfying `‖q_M‖₁ ~ 1 ^ ((M - 1) / 2)`, instantiating `eta_mem_Icc_of_isEquivalent`.
4. **Continuous optimization (`Lemma 1`, `Proposition 1`)**: concrete parameters `(Λ T, ε, η) =
   (2, 1/10, 2)` with `1 < mMax 2 (1/10)`, jointly instantiating `existsUnique_Mmax`,
   `feasibleM_eq_Icc_and_strictAntiOn`, `exact_optimum_exists_and_characterization`, and
   `mMax_spec`.
5. **Long-time `η = 1` interior-optimum scaling**: existence of an eventual global minimizer
   function `Mstar : ℝ → ℝ` on `[1, mMax LT ε]` satisfying both the `hmin` hypothesis and the
   exact `(Λ T)^{2/3}`, `(Λ T)^{1/3}`, and linear-in-`Λ T` scaling conclusions of
   `eta_one_interior_optimum_scaling`.

## Main results

- `Papers.arxiv_2608_29756.witness_order3_signed_scheme`: joint witness on `Fin 3`, `M = 3`.
- `Papers.arxiv_2608_29756.witness_noncomm_pauli_channel_error`: non-commuting Pauli channel
  error witness.
- `Papers.arxiv_2608_29756.witness_eta_ceiling_fin2`: non-subsingleton Corollary 3.1 witness.
- `Papers.arxiv_2608_29756.witness_optimization_concrete`: non-degenerate `[1, mMax]` witness.
- `Papers.arxiv_2608_29756.exists_eta_one_minimizer_scaling`: unconditional existence and
  asymptotic scaling of `η = 1` global minimizers.
-/

namespace Papers.arxiv_2608_29756

open Asymptotics Filter Finset FormalNoncommSeries Set
open scoped Topology

public section

/-! ### 1. Signed Order-3 Quasi-Probability Scheme on a 3-Term Distribution -/

/-- Non-uniform 3-term generator distribution `μ = (1/2, 1/3, 1/6)` on `Fin 3`. -/
noncomputable def witnessMu3 : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 3, 1 / 6]

/-- Every entry of `witnessMu3` is nonnegative. -/
theorem witnessMu3_nonneg (γ : Fin 3) : 0 ≤ witnessMu3 γ := by
  fin_cases γ <;> norm_num [witnessMu3]

/-- `witnessMu3` is a normalized probability distribution. -/
theorem witnessMu3_sum : ∑ γ : Fin 3, witnessMu3 γ = 1 := by
  simp [Fin.sum_univ_three, witnessMu3]
  norm_num

/-- At order `M = 3`, the constant word `(0, 0, 0)` carries strictly negative quasi-probability
`q_3(0, 0, 0) = -1 / 16 < 0`, certifying genuine signedness. -/
theorem witness_qDist_three_neg :
    qDist 3 witnessMu3 (fun _ ↦ (0 : Fin 3)) = -(1 / 16 : ℝ) := by
  rw [qDist_const (by decide : 1 ≤ 3) witnessMu3 0]
  norm_num [witnessMu3, Finset.prod_range_succ, Nat.factorial]

/-- Joint non-degenerate witness for Theorems 1, 2, and 3 on `Fin 3` at `M = 3` with
`μ = (1/2, 1/3, 1/6)`: `q_3` is the unique order-3 scheme, sums to `1`, has a negative entry
(hence `1 < ‖q_3‖₁`), and satisfies `‖q_3‖₁ ≤ Nat.choose 5 3 = 10`. -/
theorem witness_order3_signed_scheme :
    IsOrderMScheme 3 witnessMu3 (qDist 3 witnessMu3) ∧
      (∑ α : Fin 3 → Fin 3, qDist 3 witnessMu3 α = 1) ∧
      (∀ q : (Fin 3 → Fin 3) → ℝ, IsOrderMScheme 3 witnessMu3 q → q = qDist 3 witnessMu3) ∧
      1 < qL1Norm 3 witnessMu3 ∧
      qL1Norm 3 witnessMu3 ≤ (Nat.choose 5 3 : ℝ) := by
  have hord := qDist_isOrderMScheme 3 witnessMu3_sum
  have hsum := sum_qDist_eq_one 3 witnessMu3_sum
  have huniq : ∀ q, IsOrderMScheme 3 witnessMu3 q → q = qDist 3 witnessMu3 :=
    fun q hq ↦ isOrderMScheme_eq_qDist witnessMu3_sum hq
  have hge1 : 1 ≤ qL1Norm 3 witnessMu3 := one_le_qL1Norm 3 witnessMu3_sum
  have hne1 : qL1Norm 3 witnessMu3 ≠ 1 := by
    intro heq
    have hnn := (qL1Norm_eq_one_iff 3 witnessMu3_sum).mp heq (fun _ ↦ 0)
    rw [witness_qDist_three_neg] at hnn
    norm_num at hnn
  have hub := qL1Norm_le_choose 3 (by decide : 1 ≤ 3) witnessMu3_nonneg witnessMu3_sum
  exact ⟨hord, hsum, huniq, lt_of_le_of_ne hge1 (Ne.symm hne1), hub⟩

/-! ### 2. Non-Commuting Pauli Channel Error Witness -/

/-- Non-commuting 2-term generator family `(σ_x, σ_z)` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def witnessPauliGen : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(0 : ℂ), 1; 1, 0], Matrix.diagonal ![(1 : ℂ), -1]]

/-- `σ_x` and `σ_z` genuinely fail to commute: `σ_x σ_z ≠ σ_z σ_x`. -/
theorem witnessPauliGen_noncomm :
    witnessPauliGen 0 * witnessPauliGen 1 ≠ witnessPauliGen 1 * witnessPauliGen 0 := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [witnessPauliGen, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

open scoped Matrix.Norms.Operator in
/-- Joint non-degenerate witness for the repaired Banach-algebra single-step PRHS error bounds
(`prhsChannel_sub_exactChannel_norm_le`, `prhsChannel_sub_exactChannel_norm_le_choose`, and
`prhsChannel_one_sub_exactChannel_norm_le`) on the non-commuting Pauli generators `(σ_x, σ_z)`
with `μ = (1/4, 3/4)`, `Λ = 1`, `t = 1/4`, `M = 3`. -/
theorem witness_noncomm_pauli_channel_error :
    (1 / 2) *
        ‖prhsChannel witnessPauliGen counterexampleMu 1 (1 / 4) 3 -
          exactChannel witnessPauliGen counterexampleMu 1 (1 / 4)‖ ≤
      ((1 + (Nat.choose 5 3 : ℝ)) / 2) *
        ((2 * 1 * (1 / 4 : ℝ)) ^ 4 / (Nat.factorial 4 : ℝ)) * Real.exp (2 * 1 * (1 / 4 : ℝ)) ∧
    (1 / 2) *
        ‖prhsChannel witnessPauliGen counterexampleMu 1 (1 / 4) 1 -
          exactChannel witnessPauliGen counterexampleMu 1 (1 / 4)‖ ≤
      2 * (1 * (1 / 4 : ℝ)) ^ 2 * Real.exp (2 * 1 * (1 / 4 : ℝ)) := by
  have hL : ∀ γ : Fin 2, ‖witnessPauliGen γ‖ ≤ 2 := by
    intro γ
    rw [Matrix.linfty_opNorm_def, show (2 : ℝ) = ((2 : NNReal) : ℝ) by norm_num,
      NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases γ <;> fin_cases i <;>
      simp [witnessPauliGen, Fin.sum_univ_two]
  have h3 := prhsChannel_sub_exactChannel_norm_le_choose witnessPauliGen
    counterexampleMu_nonneg counterexampleMu_sum zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hL (by decide : 1 ≤ 3)
  have h1 := prhsChannel_one_sub_exactChannel_norm_le witnessPauliGen
    counterexampleMu_nonneg counterexampleMu_sum zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) hL
  exact ⟨h3, h1⟩

/-! ### 3. Non-Subsingleton Corollary 3.1 Witness -/

/-- Point-mass distribution `![1, 0]` on the non-subsingleton 2-element alphabet `Fin 2`. -/
def witnessMuPoint : Fin 2 → ℝ := ![(1 : ℝ), 0]

private lemma witnessMuPoint_nonneg (γ : Fin 2) : 0 ≤ witnessMuPoint γ := by
  fin_cases γ <;> norm_num [witnessMuPoint]

private lemma witnessMuPoint_sum : ∑ γ : Fin 2, witnessMuPoint γ = 1 := by
  simp [Fin.sum_univ_two, witnessMuPoint]

private lemma qDist_witnessMuPoint_eq_zero {M : ℕ} {α : Fin M → Fin 2}
    (hne : α ≠ fun _ ↦ 0) : qDist M witnessMuPoint α = 0 := by
  have hex : ∃ i : Fin M, α i = 1 := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    have hi := hall i
    have hlt : (α i).val < 2 := (α i).isLt
    have hne1 : (α i).val ≠ 1 := fun hv ↦ hi (Fin.ext hv)
    exact Fin.ext (by omega)
  obtain ⟨i, hi⟩ := hex
  have hmem_word : (1 : Fin 2) ∈ wordOfFn α := by
    rw [List.mem_iff_getElem]
    refine ⟨i.val, by rw [length_wordOfFn]; exact i.isLt, ?_⟩
    rw [getElem_wordOfFn]
    exact hi
  have hmem_run : ∃ l : Fin (runDecompFn α).length, ((runDecompFn α).get l).1 = 1 := by
    have hmem_exp : (1 : Fin 2) ∈ expandRuns (runDecompFn α) := by
      rwa [expandRuns_runDecompFn]
    have hpair : ∀ r : List (Fin 2 × ℕ), (1 : Fin 2) ∈ expandRuns r → ∃ p ∈ r, p.1 = 1 := by
      intro r hr
      induction r with
      | nil => simp only [expandRuns_nil, List.not_mem_nil] at hr
      | cons hd tl ih =>
        rcases hd with ⟨g, c⟩
        simp only [expandRuns_cons, List.mem_append, List.mem_replicate] at hr
        rcases hr with ⟨_, rfl⟩ | htl
        · exact ⟨(1, c), List.mem_cons_self, rfl⟩
        · obtain ⟨p, hp, hp1⟩ := ih htl
          exact ⟨p, List.mem_cons_of_mem (g, c) hp, hp1⟩
    obtain ⟨p, hp, hp1⟩ := hpair (runDecompFn α) hmem_exp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨k, hk⟩, hp1⟩
  obtain ⟨l₀, hl₀⟩ := hmem_run
  rw [qDist_eq_qWeightOfRuns, qWeightOfRuns_eq_sum]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have hb_ge : 1 ≤ b l₀ := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb l₀)).1
  have hprod0 :
      (∏ l : Fin (runDecompFn α).length,
        witnessMuPoint ((runDecompFn α).get l).1 ^ b l *
          (((b l).factorial : ℝ) * (signedStirlingFirst ((runDecompFn α).get l).2 (b l) : ℝ) /
            (((runDecompFn α).get l).2.factorial : ℝ))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
    rw [hl₀]
    simp [witnessMuPoint, zero_pow (by omega : b l₀ ≠ 0)]
  rw [hprod0, mul_zero]

private lemma qL1Norm_witnessMuPoint (M : ℕ) : qL1Norm M witnessMuPoint = 1 := by
  have hsum := sum_qDist_eq_one M witnessMuPoint_sum
  have hzero : qDist M witnessMuPoint (fun _ ↦ 0) = 1 := by
    rw [← hsum]
    symm
    exact Finset.sum_eq_single (fun _ ↦ 0)
      (fun α _ hne ↦ qDist_witnessMuPoint_eq_zero hne) (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [qL1Norm_eq_sum]
  calc
    ∑ α : Fin M → Fin 2, |qDist M witnessMuPoint α|
      = |qDist M witnessMuPoint (fun _ ↦ 0)| :=
          Finset.sum_eq_single (fun _ ↦ 0)
            (fun α _ hne ↦ by rw [qDist_witnessMuPoint_eq_zero hne, abs_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h)
    _ = 1 := by rw [hzero, abs_one]

/-- Non-subsingleton (`Fin 2`) witness for Corollary 3.1 (`eta_mem_Icc_of_isEquivalent`):
`μ = ![1, 0]` satisfies `‖q_M‖₁ ~ 1 ^ ((M - 1) / 2)` as `M → ∞` with `η = 1 ∈ [1, 16]`. -/
theorem witness_eta_ceiling_fin2 :
    ((fun M : ℕ ↦ qL1Norm M witnessMuPoint) ~[atTop]
        fun M : ℕ ↦ (1 : ℝ) ^ (((M : ℝ) - 1) / 2)) ∧
      (1 : ℝ) ∈ Set.Icc (1 : ℝ) 16 := by
  have heq : (fun M : ℕ ↦ qL1Norm M witnessMuPoint) ~[atTop]
      fun M : ℕ ↦ (1 : ℝ) ^ (((M : ℝ) - 1) / 2) := by
    have hfun : (fun M : ℕ ↦ qL1Norm M witnessMuPoint) =
        fun M : ℕ ↦ (1 : ℝ) ^ (((M : ℝ) - 1) / 2) := by
      funext M
      rw [qL1Norm_witnessMuPoint M, Real.one_rpow]
    rw [hfun]
  exact ⟨heq, eta_mem_Icc_of_isEquivalent witnessMuPoint_nonneg witnessMuPoint_sum zero_lt_one heq⟩

/-! ### 4. Concrete Non-Degenerate Optimization Witness -/

/-- Concrete joint-hypothesis witness for Lemma 1 (`existsUnique_Mmax`,
`feasibleM_eq_Icc_and_strictAntiOn`) and Proposition 1 (`exact_optimum_exists_and_characterization`)
at `Λ T = 2`, `ε = 1 / 10`, `η = 2`, showing `80 ≤ N(1)` and a strictly non-trivial feasible
interval `[1, mMax 2 (1/10)]` with `1 < mMax 2 (1/10)`. -/
theorem witness_optimization_concrete :
    1 < mMax 2 (1 / 10) ∧
      segmentsN 2 (1 / 10) (mMax 2 (1 / 10)) = 1 ∧
      StrictAntiOn (segmentsN 2 (1 / 10)) (Icc 1 (mMax 2 (1 / 10))) ∧
      (∃ Mstar ∈ Icc 1 (mMax 2 (1 / 10)),
        IsMinOn (fun M ↦ totalCost 2 (segmentsN 2 (1 / 10) M) M)
          (Icc 1 (mMax 2 (1 / 10))) Mstar ∧
        (Mstar = 1 ∨ Mstar = mMax 2 (1 / 10) ∨
          (Mstar ∈ Ioo 1 (mMax 2 (1 / 10)) ∧
            stationarityEq 2 2 (segmentsN 2 (1 / 10) Mstar) Mstar))) := by
  have hLT : (0 : ℝ) < 2 := by norm_num
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hε_ub : (1 / 10 : ℝ) < 2 * Real.exp 2 := by
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    linarith
  have hN1_gt : (1 : ℝ) < segmentsN 2 (1 / 10) 1 := by
    rw [segmentsN_one]
    have hx_pos : (0 : ℝ) < (1 / 10 : ℝ) / 2 := by norm_num
    have hW_pos : 0 < lambertW0 ((1 / 10 : ℝ) / 2) := lambertW0_pos hx_pos
    have hW_le : lambertW0 ((1 / 10 : ℝ) / 2) ≤ (1 / 10 : ℝ) / 2 := by
      have hmul := lambertW0_mul_exp (le_of_lt hx_pos)
      have hexp : 1 ≤ Real.exp (lambertW0 ((1 / 10 : ℝ) / 2)) :=
        Real.one_le_exp (le_of_lt hW_pos)
      nlinarith
    rw [one_lt_div hW_pos]
    linarith
  have hN1_ge : (1 : ℝ) ≤ segmentsN 2 (1 / 10) 1 := le_of_lt hN1_gt
  obtain ⟨hMmax_ge, hMmax_eq⟩ := mMax_spec hLT hε hε_ub hN1_ge
  have hMmax_gt : 1 < mMax 2 (1 / 10) := by
    refine lt_of_le_of_ne hMmax_ge fun heq ↦ ?_
    rw [← heq] at hMmax_eq
    linarith
  have hanti := (feasibleM_eq_Icc_and_strictAntiOn hLT hε hε_ub hMmax_ge hMmax_eq).2
  obtain ⟨⟨Mstar, hmem, hmin⟩, hchar⟩ :=
    exact_optimum_exists_and_characterization hLT hε (by norm_num : (0 : ℝ) < 2) hMmax_ge
  exact ⟨hMmax_gt, hMmax_eq, hanti, ⟨Mstar, hmem, hmin, hchar Mstar hmem hmin⟩⟩

/-! ### 5. Unconditional Existence & Non-Vacuity for `η = 1` Long-Time Scaling -/

/-- Unconditional existential form of `eta_one_interior_optimum_scaling` (`main.tex:834-844`),
certifying that for every `0 < ε < 2 e²` there exists a function `Mstar : ℝ → ℝ` satisfying the
eventual-minimizer hypothesis `hmin` of `eta_one_interior_optimum_scaling` together with all three
asymptotic scaling laws (`M* ~ a (Λ T)^{2/3}`, `N(M*) ~ b (Λ T)^{1/3}`, `C* ~ (2/W₀(1/e)) Λ T`). -/
theorem exists_eta_one_minimizer_scaling {ε : ℝ} (hε : 0 < ε) (hε_ub : ε < 2 * Real.exp 2) :
    let a : ℝ := (2 * Real.exp (3 / 2) / (ε * Real.sqrt (2 * Real.pi))) ^ (2 / 3 : ℝ)
    let b : ℝ := (2 / lambertW0 (Real.exp (-1))) / a
    ∃ Mstar : ℝ → ℝ,
      (∀ᶠ LT : ℝ in atTop,
        Mstar LT ∈ Icc 1 (mMax LT ε) ∧
        IsMinOn (fun M ↦ totalCost 1 (segmentsN LT ε M) M) (Icc 1 (mMax LT ε)) (Mstar LT)) ∧
      Mstar ~[atTop] (fun LT : ℝ ↦ a * LT ^ (2 / 3 : ℝ)) ∧
      (fun LT : ℝ ↦ segmentsN LT ε (Mstar LT)) ~[atTop] (fun LT : ℝ ↦ b * LT ^ (1 / 3 : ℝ)) ∧
      (fun LT : ℝ ↦ totalCost 1 (segmentsN LT ε (Mstar LT)) (Mstar LT)) ~[atTop]
        (fun LT : ℝ ↦ (2 / lambertW0 (Real.exp (-1))) * LT) := by
  intro a b
  classical
  let Mstar : ℝ → ℝ := fun LT ↦
    if h : ∃ M ∈ Icc 1 (mMax LT ε),
        IsMinOn (fun M ↦ totalCost 1 (segmentsN LT ε M) M) (Icc 1 (mMax LT ε)) M
    then Classical.choose h else 1
  have hN1_ev : ∀ᶠ LT : ℝ in atTop, 1 ≤ segmentsN LT ε 1 := by
    have hrat := (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT; positivity)).mp
      (segmentsN_one_isEquivalent_atTop hε)
    filter_upwards [hrat.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop (Real.sqrt ε + 1)] with LT hgt hLT
    have hLT_pos : 0 < LT := by linarith [Real.sqrt_nonneg ε]
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * LT ^ 2 / ε)).mp hgt
    dsimp only at h1
    have hsq : ε ≤ LT ^ 2 := by
      simpa [Real.sq_sqrt (le_of_lt hε)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg ε) (by linarith : Real.sqrt ε ≤ LT) 2
    have h2 : 1 ≤ LT ^ 2 / ε := (one_le_div hε).mpr hsq
    linarith [show 1 / 2 * (2 * LT ^ 2 / ε) = LT ^ 2 / ε by ring]
  have hmin : ∀ᶠ LT : ℝ in atTop,
      Mstar LT ∈ Icc 1 (mMax LT ε) ∧
      IsMinOn (fun M ↦ totalCost 1 (segmentsN LT ε M) M) (Icc 1 (mMax LT ε)) (Mstar LT) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hN1_ev] with LT hLT hN1
    have hMmax_ge : 1 ≤ mMax LT ε := (mMax_spec hLT hε hε_ub hN1).1
    have hex : ∃ M ∈ Icc 1 (mMax LT ε),
        IsMinOn (fun M ↦ totalCost 1 (segmentsN LT ε M) M) (Icc 1 (mMax LT ε)) M :=
      (exact_optimum_exists_and_characterization hLT hε zero_lt_one hMmax_ge).1
    simp only [Mstar, dite_eq_left, hex]
    exact Classical.choose_spec hex
  obtain ⟨hM, hN, hC⟩ := eta_one_interior_optimum_scaling hε hε_ub Mstar hmin
  exact ⟨Mstar, hmin, hM, hN, hC⟩

end

end Papers.arxiv_2608_29756
