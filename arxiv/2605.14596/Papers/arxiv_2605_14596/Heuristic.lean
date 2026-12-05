module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "Uncovering latent consensus in heterogeneous
   populations: The Mixture Linear Ordering Problem", arXiv:2605.14596,
   https://arxiv.org/abs/2605.14596. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14596.Formulations
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Alternating-Direction Heuristic, Fit Metric, and Empirical Aggregation for $\mathrm{MLOP}_g$

Formalization of Sections 4, 5, and 6 of *Uncovering latent consensus in heterogeneous
populations: The Mixture Linear Ordering Problem* (Aledo, Domínguez, Jaime-Alcántara, Landete,
`arXiv:2605.14596`).

## Main declarations

- **Mixture $\ell_1$ discrepancy**: `altL1Cost`, `altL1Cost_eq_mlopL1Obj`, `altL1Cost_nonneg`,
  `altL1Cost_le_choose_two`, `continuous_altL1Cost`, `convexOn_univ_altL1Cost`,
  `convexOn_simplex_altL1Cost`, `mlopOptVal_eq_choose_two_of_altL1Cost_zero`.
- **Step 1 MILP subproblem**: `Step1Vars`, `IsStep1Feasible`, `step1Obj`, `IsStep1Optimal`,
  `step1EpigraphVars`, `altL1Cost_le_step1Obj`, `exists_isStep1Optimal`,
  `sInf_step1Obj_eq_sInf_altL1Cost`, `step1_monotone_descent`.
- **Step 2 LP subproblem**: `Step2Vars`, `IsStep2Feasible`, `step2Obj`, `IsStep2Optimal`,
  `step2EpigraphVars`, `altL1Cost_le_step2Obj`, `isCompact_simplexWeight`,
  `exists_isStep2Optimal`, `sInf_step2Obj_eq_sInf_altL1Cost`, `step2_monotone_descent`.
- **Alternating-direction algorithm**: `exactStep1Update`, `exactStep2Update`,
  `altDirectionStep`, `incumbentAltStep`, `altDirectionIter`, `altDirectionIter_feasible`,
  `altDirectionIter_cost_antitone`, `altDirectionIter_cost_tendsto`,
  `altDirectionIter_terminates_tol`, `altDirectionStep_zero_improvement_iff_blockOptimal`,
  `singleStartStep`, `singleStartLoop`, `singleStartRun`, `multiStartHeuristic`,
  `multiStartHeuristic_cost_le_run`, `mlopL1OptVal_le_multiStartHeuristic_cost`.
- **Dispersion, Kendall distance, and fit**: `kendallDist`, `kendallDist_comm`,
  `kendallDist_triangle`, `kendallDist_le_choose_two`, `kendallDist_mul_revPerm_eq_choose_two`,
  `kendallDist_cast_eq_sum_abs`, `dispersionParam`, `mlopFit`, `mlopFit_nonneg`, `mlopFit_le_one`,
  `mlopFit_eq_one_iff`, `mlopFit_eq_sum_one_sub_div`.
- **Empirical aggregation**: `pairwiseCountMatrix`, `pairwiseCountMatrix_add_symm`,
  `empiricalPrefMatrix`, `isNormalizedPrefMatrix_empiricalPrefMatrix`,
  `empirical_exact_realizability`, `empirical_exact_realizability_of_card_image_le`,
  `mlopOptVal_empiricalPrefMatrix_eq_choose_two`.

## Source correspondence

- `\label{sec:heuristic}`:
  `Step1Vars`, `IsStep1Feasible`, `step1Obj`, `Step2Vars`, `IsStep2Feasible`, `step2Obj`,
  `altDirectionStep`, `altDirectionIter`, `singleStartRun`, `multiStartHeuristic`,
  `mlopL1OptVal_le_multiStartHeuristic_cost`.
  In `\label{alg:heuristic}`, the prose specifies that Step 1 produces the updated rankings passed
  to Step 2 and Step 2 produces the updated weights passed to the next iteration, which
  `altDirectionStep` models directly.
- `\label{sec:exp_com}`: `kendallDist`, `dispersionParam`, `mlopFit`.
- `\label{sec:sushi}`: `pairwiseCountMatrix`, `empiricalPrefMatrix`,
  `isNormalizedPrefMatrix_empiricalPrefMatrix`, `empirical_exact_realizability`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_14596

open Finset Filter Topology

private lemma choose_two_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < (n.choose 2 : ℝ) := by
  exact_mod_cast Nat.choose_pos hn

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s hi ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; rw [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Mixture L1 discrepancy -/

section AltL1Cost

/-- The upper-triangular $\ell_1$ mixture discrepancy between an observed preference matrix `C`
and a weighted mixture `∑ i, ω i * x i r s` of group precedence matrices. -/
def altL1Cost {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin g → Fin n → Fin n → ℝ)
    (ω : Fin g → ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), |C r s - ∑ i : Fin g, ω i * x i r s|

lemma altL1Cost_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin g → Fin n → Fin n → ℝ)
    (ω : Fin g → ℝ) : altL1Cost C x ω =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
        |C r s - ∑ i : Fin g, ω i * x i r s| := rfl

/-- `altL1Cost` agrees definitionally with the compact $\ell_1$ objective `mlopL1Obj`. -/
@[simp] theorem altL1Cost_eq_mlopL1Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    altL1Cost C x ω = mlopL1Obj C x ω := by rw [altL1Cost_def, mlopL1Obj_def]

/-- `altL1Cost` is always nonnegative. -/
theorem altL1Cost_nonneg {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : 0 ≤ altL1Cost C x ω := by
  rw [altL1Cost_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For a normalized preference matrix `C`, upper binary orders `x`, and simplex weights `ω`,
`altL1Cost C x ω` is bounded above by `n.choose 2`. -/
theorem altL1Cost_le_choose_two {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (hC : IsNormalizedPrefMatrix C) (hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i))
    (hω : IsSimplexWeight ω) : altL1Cost C x ω ≤ (n.choose 2 : ℝ) := by
  rw [altL1Cost_def]
  have hle :
      (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
        |C r s - ∑ i : Fin g, ω i * x i r s|) ≤
        ∑ r : Fin n, ∑ _s ∈ Finset.univ.filter (fun s ↦ r < s), (1 : ℝ) := by
    refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
    have hrs : r < s := (Finset.mem_filter.mp hs).2
    have hC_ge : 0 ≤ C r s := hC.nonneg hrs.ne
    have hC_le : C r s ≤ 1 := hC.le_one hrs.ne
    have hx_ge : ∀ i : Fin g, 0 ≤ x i r s := fun i ↦ by
      rcases (hx i).2.2 r s hrs with h0 | h1 <;> linarith
    have hx_le : ∀ i : Fin g, x i r s ≤ 1 := fun i ↦ by
      rcases (hx i).2.2 r s hrs with h0 | h1 <;> linarith
    have hmix_ge : 0 ≤ ∑ i : Fin g, ω i * x i r s :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω.nonneg i) (hx_ge i)
    have hmix_le : ∑ i : Fin g, ω i * x i r s ≤ 1 := by
      calc
        ∑ i : Fin g, ω i * x i r s ≤ ∑ i : Fin g, ω i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx_le i) (hω.nonneg i)
        _ = 1 := by simpa using hω.sum_eq_one
    rw [abs_le]; constructor <;> linarith
  refine hle.trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast; exact sum_card_filter_lt_eq_choose_two n

/-- Continuity of `ω ↦ altL1Cost C x ω`. -/
theorem continuous_altL1Cost {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) : Continuous (altL1Cost C x) := by
  have heq : altL1Cost C x = fun ω ↦ ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
      |C r s - ∑ i : Fin g, ω i * x i r s| := rfl
  rw [heq]
  refine continuous_sum_finset _ _ fun r _ ↦ continuous_sum_finset _ _ fun s _ ↦ ?_
  refine Continuous.abs (continuous_const.sub (continuous_sum_finset _ _ fun i _ ↦ ?_))
  exact (continuous_apply i).mul continuous_const

/-- Convexity of `ω ↦ altL1Cost C x ω` on all of `Fin g → ℝ`. -/
theorem convexOn_univ_altL1Cost {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) : ConvexOn ℝ Set.univ (altL1Cost C x) := by
  refine ⟨convex_univ, fun ω₁ _ ω₂ _ a b ha hb hab ↦ ?_⟩
  simp only [altL1Cost_def, smul_eq_mul]
  calc
    ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
        |C r s - ∑ i : Fin g, (a • ω₁ + b • ω₂) i * x i r s|
      = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
          |a * (C r s - ∑ i : Fin g, ω₁ i * x i r s) +
            b * (C r s - ∑ i : Fin g, ω₂ i * x i r s)| := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        calc
          C r s - (a * ∑ i : Fin g, ω₁ i * x i r s + b * ∑ i : Fin g, ω₂ i * x i r s)
            = (a + b) * C r s -
                (a * ∑ i : Fin g, ω₁ i * x i r s + b * ∑ i : Fin g, ω₂ i * x i r s) := by
              rw [hab, one_mul]
          _ = a * (C r s - ∑ i : Fin g, ω₁ i * x i r s) +
                b * (C r s - ∑ i : Fin g, ω₂ i * x i r s) := by ring
    _ ≤ ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
          (a * |C r s - ∑ i : Fin g, ω₁ i * x i r s| +
            b * |C r s - ∑ i : Fin g, ω₂ i * x i r s|) := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
        calc
          |a * (C r s - ∑ i : Fin g, ω₁ i * x i r s) +
              b * (C r s - ∑ i : Fin g, ω₂ i * x i r s)|
            ≤ |a * (C r s - ∑ i : Fin g, ω₁ i * x i r s)| +
                |b * (C r s - ∑ i : Fin g, ω₂ i * x i r s)| := abs_add_le _ _
          _ = a * |C r s - ∑ i : Fin g, ω₁ i * x i r s| +
                b * |C r s - ∑ i : Fin g, ω₂ i * x i r s| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
          |C r s - ∑ i : Fin g, ω₁ i * x i r s|) +
        b * (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
          |C r s - ∑ i : Fin g, ω₂ i * x i r s|) := by
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- Convexity of `ω ↦ altL1Cost C x ω` on the probability simplex `{ω | IsSimplexWeight ω}`. -/
theorem convexOn_simplex_altL1Cost {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) :
    ConvexOn ℝ {ω : Fin g → ℝ | IsSimplexWeight ω} (altL1Cost C x) := by
  refine ⟨fun ω₁ h₁ ω₂ h₂ a b ha hb hab ↦ ?_, fun ω₁ _ ω₂ _ a b ha hb hab ↦
    (convexOn_univ_altL1Cost C x).2 (Set.mem_univ ω₁) (Set.mem_univ ω₂) ha hb hab⟩
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (h₁.nonneg i)) (mul_nonneg hb (h₂.nonneg i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    h₁.sum_eq_one, h₂.sum_eq_one, mul_one, hab]

/-- If `altL1Cost C x ω = 0` for upper binary orders `x` and simplex weights `ω`, then the induced
permutation mixture is feasible for $\mathrm{MLOP}_g$ and achieves `n.choose 2`. -/
theorem mlopObj_eq_choose_two_of_altL1Cost_zero {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) (hω : IsSimplexWeight ω)
    (h0 : altL1Cost C x ω = 0) (hC : IsNormalizedPrefMatrix C) :
    ∃ sol : MLOPSolution n g, IsMLOPFeasible C sol ∧ mlopObj sol = (n.choose 2 : ℝ) := by
  let σ : Fin g → Equiv.Perm (Fin n) := fun i ↦ (hx i).toPerm
  let latent : Fin g → Matrix (Fin n) (Fin n) ℝ := fun i ↦ Matrix.of (permPrecedence (σ i))
  let sol : MLOPSolution n g := ⟨σ, ω, latent⟩
  have hzero : ∀ r s : Fin n, r < s → C r s = ∑ i : Fin g, ω i * x i r s := by
    rw [altL1Cost_def] at h0
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp h0
    intro r s hrs
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
      (houter r (Finset.mem_univ r)) s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp hinner)
  have hlat_norm : ∀ i : Fin g, IsNormalizedPrefMatrix (latent i) := fun i ↦ by
    refine ⟨fun r s _ ↦ ?_, fun r s hrs ↦ ?_⟩
    · simp only [latent, Matrix.of_apply]
      rcases permPrecedence_eq_zero_or_one (σ i) r s with h | h <;> linarith
    · simp only [latent, Matrix.of_apply]; exact permPrecedence_add_swap (σ i) hrs
  have hfeas : IsMLOPFeasible C sol := by
    refine ⟨hω, hlat_norm, fun r s hrs ↦ ?_⟩
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · rw [hzero r s hlt]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [sol, latent, Matrix.of_apply, σ]; rw [(hx i).permPrecedence_toPerm hlt]
    · rw [hC.symm_eq_one_sub hgt.ne, hzero s r hgt]
      calc
        1 - ∑ i : Fin g, ω i * x i s r
          = ∑ i : Fin g, ω i * 1 - ∑ i : Fin g, ω i * permPrecedence (σ i) s r := by
            congr 1
            · simpa using hω.sum_eq_one.symm
            · exact Finset.sum_congr rfl fun i _ ↦ by rw [(hx i).permPrecedence_toPerm hgt]
        _ = ∑ i : Fin g, ω i * (1 - permPrecedence (σ i) s r) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin g, ω i * sol.latent i r s := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [sol, latent, Matrix.of_apply]
            have hsw := permPrecedence_add_swap (σ i) hgt.ne
            have h1 : 1 - permPrecedence (σ i) s r = permPrecedence (σ i) r s := by linarith
            rw [h1]
  have hscore : ∀ i : Fin g, lopScore (sol.σ i) (sol.latent i) = (n.choose 2 : ℝ) := by
    intro i
    rw [lopScore_def]
    have hsum :
        (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
          sol.latent i (sol.σ i r) (sol.σ i s)) =
          ∑ r : Fin n, ∑ _s ∈ Finset.univ.filter (fun s ↦ r < s), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
      have hrs : r < s := (Finset.mem_filter.mp hs).2
      simp only [sol, latent, Matrix.of_apply]
      rw [permPrecedence_apply_of_lt (by simp [hrs])]
    rw [hsum]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast; exact sum_card_filter_lt_eq_choose_two n
  refine ⟨sol, hfeas, ?_⟩
  rw [mlopObj_def]
  calc
    ∑ i : Fin g, sol.ω i * lopScore (sol.σ i) (sol.latent i)
      = ∑ i : Fin g, sol.ω i * (n.choose 2 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hscore i]
    _ = (n.choose 2 : ℝ) := by rw [← Finset.sum_mul, hω.sum_eq_one, one_mul]

/-- Exact zero-discrepancy realizability implies `mlopOptVal g C = n.choose 2`. -/
theorem mlopOptVal_eq_choose_two_of_altL1Cost_zero {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) (hω : IsSimplexWeight ω)
    (h0 : altL1Cost C x ω = 0) (hC : IsNormalizedPrefMatrix C) :
    mlopOptVal g C = (n.choose 2 : ℝ) := by
  obtain ⟨sol, hfeas, hobj⟩ := mlopObj_eq_choose_two_of_altL1Cost_zero hx hω h0 hC
  refine le_antisymm (mlopOptVal_le_choose_two hω.pos_g hC) ?_
  rw [← hobj]; exact mlopObj_le_mlopOptVal hfeas

end AltL1Cost

/-! ### Step 1 MILP subproblem (ranking update for fixed weights) -/

section Step1

/-- Decision variables `(x, v)` for the Step 1 ranking-update MILP subproblem. -/
@[ext]
structure Step1Vars (n g : ℕ) where
  /-- Binary upper-triangular precedence variables `x i r s`. -/
  x : Fin g → Fin n → Fin n → ℝ
  /-- Epigraph auxiliary variables `v r s` bounding `|C r s - ∑ i, ωHat i * x i r s|`. -/
  v : Fin n → Fin n → ℝ

/-- Feasibility predicate for Step 1 with fixed weight vector `ωHat`. -/
def IsStep1Feasible {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ωHat : Fin g → ℝ)
    (vars : Step1Vars n g) : Prop :=
  (∀ i : Fin g, IsUpperLOPBinaryOrder (vars.x i)) ∧
  (∀ r s : Fin n, r < s → C r s - ∑ i : Fin g, ωHat i * vars.x i r s ≤ vars.v r s) ∧
  (∀ r s : Fin n, r < s → ∑ i : Fin g, ωHat i * vars.x i r s - C r s ≤ vars.v r s)

lemma isStep1Feasible_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ωHat : Fin g → ℝ)
    (vars : Step1Vars n g) :
    IsStep1Feasible C ωHat vars =
      ((∀ i : Fin g, IsUpperLOPBinaryOrder (vars.x i)) ∧
      (∀ r s : Fin n, r < s → C r s - ∑ i : Fin g, ωHat i * vars.x i r s ≤ vars.v r s) ∧
      (∀ r s : Fin n, r < s → ∑ i : Fin g, ωHat i * vars.x i r s - C r s ≤ vars.v r s)) := rfl

@[simp, grind =] lemma isStep1Feasible_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {ωHat : Fin g → ℝ} {vars : Step1Vars n g} :
    IsStep1Feasible C ωHat vars ↔
      (∀ i : Fin g, IsUpperLOPBinaryOrder (vars.x i)) ∧
      (∀ r s : Fin n, r < s → C r s - ∑ i : Fin g, ωHat i * vars.x i r s ≤ vars.v r s) ∧
      (∀ r s : Fin n, r < s → ∑ i : Fin g, ωHat i * vars.x i r s - C r s ≤ vars.v r s) :=
  Iff.rfl

/-- Objective function of Step 1: sum of epigraph variables `v r s` over `r < s`. -/
def step1Obj {n g : ℕ} (vars : Step1Vars n g) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), vars.v r s

lemma step1Obj_def {n g : ℕ} (vars : Step1Vars n g) :
    step1Obj vars = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), vars.v r s := rfl

@[simp] lemma step1Obj_mk {n g : ℕ} (x : Fin g → Fin n → Fin n → ℝ) (v : Fin n → Fin n → ℝ) :
    step1Obj (Step1Vars.mk x v) =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), v r s := rfl

/-- Canonical epigraph lifting of rankings `x` into `Step1Vars n g` with exact absolute values. -/
noncomputable def step1EpigraphVars {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ωHat : Fin g → ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) : Step1Vars n g where
  x := x
  v r s := |C r s - ∑ i : Fin g, ωHat i * x i r s|

@[simp] lemma step1EpigraphVars_x {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ωHat : Fin g → ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) : (step1EpigraphVars C ωHat x).x = x := rfl

@[simp] lemma step1EpigraphVars_v {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ωHat : Fin g → ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (r s : Fin n) :
    (step1EpigraphVars C ωHat x).v r s = |C r s - ∑ i : Fin g, ωHat i * x i r s| := rfl

lemma isStep1Feasible_step1EpigraphVars {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (ωHat : Fin g → ℝ) {x : Fin g → Fin n → Fin n → ℝ}
    (hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) :
    IsStep1Feasible C ωHat (step1EpigraphVars C ωHat x) := by
  refine ⟨hx, fun r s _ ↦ ?_, fun r s _ ↦ ?_⟩
  · simpa using le_abs_self (C r s - ∑ i : Fin g, ωHat i * x i r s)
  · simpa [abs_sub_comm] using neg_le_abs (C r s - ∑ i : Fin g, ωHat i * x i r s)

@[simp] lemma step1Obj_step1EpigraphVars {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (ωHat : Fin g → ℝ) (x : Fin g → Fin n → Fin n → ℝ) :
    step1Obj (step1EpigraphVars C ωHat x) = altL1Cost C x ωHat := by
  rw [step1Obj_def, altL1Cost_def]; rfl

/-- Any feasible Step 1 solution satisfies `altL1Cost C vars.x ωHat ≤ step1Obj vars`. -/
theorem altL1Cost_le_step1Obj {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {ωHat : Fin g → ℝ}
    {vars : Step1Vars n g} (hvars : IsStep1Feasible C ωHat vars) :
    altL1Cost C vars.x ωHat ≤ step1Obj vars := by
  rw [altL1Cost_def, step1Obj_def]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
  have hrs : r < s := (Finset.mem_filter.mp hs).2
  exact abs_le.mpr ⟨by linarith [hvars.2.2 r s hrs], hvars.2.1 r s hrs⟩

/-- Tight epigraph characterization for Step 1. -/
theorem step1Obj_eq_altL1Cost_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {ωHat : Fin g → ℝ}
    {vars : Step1Vars n g} (hvars : IsStep1Feasible C ωHat vars) :
    step1Obj vars = altL1Cost C vars.x ωHat ↔
      ∀ r s : Fin n, r < s → vars.v r s = |C r s - ∑ i : Fin g, ωHat i * vars.x i r s| := by
  constructor
  · intro heq r s hrs
    have hterm : ∀ r' s' : Fin n, r' < s' →
        |C r' s' - ∑ i : Fin g, ωHat i * vars.x i r' s'| ≤ vars.v r' s' := fun r' s' hlt ↦
      abs_le.mpr ⟨by linarith [hvars.2.2 r' s' hlt], hvars.2.1 r' s' hlt⟩
    have hdiff_zero :
        (∑ r' : Fin n, ∑ s' ∈ Finset.univ.filter (fun s' ↦ r' < s'),
          (vars.v r' s' - |C r' s' - ∑ i : Fin g, ωHat i * vars.x i r' s'|)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]; rw [← step1Obj_def, ← altL1Cost_def, heq, sub_self]
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ Finset.sum_nonneg fun s' hs' ↦
      sub_nonneg.mpr (hterm r' s' (Finset.mem_filter.mp hs').2)).mp hdiff_zero
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun s' hs' ↦
      sub_nonneg.mpr (hterm r s' (Finset.mem_filter.mp hs').2)).mp
      (houter r (Finset.mem_univ r)) s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs⟩)
    exact sub_eq_zero.mp hinner
  · intro heq; rw [step1Obj_def, altL1Cost_def]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦
      heq r s (Finset.mem_filter.mp hs).2

/-- Optimality predicate for Step 1 with fixed `ωHat`. -/
def IsStep1Optimal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ωHat : Fin g → ℝ)
    (vars : Step1Vars n g) : Prop :=
  IsStep1Feasible C ωHat vars ∧
  ∀ vars' : Step1Vars n g, IsStep1Feasible C ωHat vars' → step1Obj vars ≤ step1Obj vars'

lemma isStep1Optimal_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ωHat : Fin g → ℝ)
    (vars : Step1Vars n g) :
    IsStep1Optimal C ωHat vars =
      (IsStep1Feasible C ωHat vars ∧
      ∀ vars' : Step1Vars n g, IsStep1Feasible C ωHat vars' → step1Obj vars ≤ step1Obj vars') :=
  rfl

@[simp, grind =] lemma isStep1Optimal_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {ωHat : Fin g → ℝ} {vars : Step1Vars n g} :
    IsStep1Optimal C ωHat vars ↔
      IsStep1Feasible C ωHat vars ∧
      ∀ vars' : Step1Vars n g, IsStep1Feasible C ωHat vars' → step1Obj vars ≤ step1Obj vars' :=
  Iff.rfl

private lemma altL1Cost_eq_perm_of_isUpperLOPBinaryOrder {n g : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (ωHat : Fin g → ℝ) {x : Fin g → Fin n → Fin n → ℝ}
    (hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) :
    altL1Cost C x ωHat = altL1Cost C (fun i ↦ permPrecedence (hx i).toPerm) ωHat := by
  rw [altL1Cost_def, altL1Cost_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hrs : r < s := (Finset.mem_filter.mp hs).2
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [(hx i).permPrecedence_toPerm hrs]

/-- Existence of an exact optimal Step 1 solution for every `C` and `ωHat`. -/
theorem exists_isStep1Optimal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (ωHat : Fin g → ℝ) :
    ∃ vars : Step1Vars n g, IsStep1Optimal C ωHat vars := by
  classical
  have hne : (Finset.univ : Finset (Fin g → Equiv.Perm (Fin n))).Nonempty :=
    ⟨fun _ ↦ Equiv.refl (Fin n), Finset.mem_univ _⟩
  obtain ⟨σ0, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Fin g → Equiv.Perm (Fin n) ↦ altL1Cost C (fun i ↦ permPrecedence (σ i)) ωHat) hne
  let x0 : Fin g → Fin n → Fin n → ℝ := fun i ↦ permPrecedence (σ0 i)
  have hx0 : ∀ i : Fin g, IsUpperLOPBinaryOrder (x0 i) :=
    fun i ↦ isUpperLOPBinaryOrder_permPrecedence (σ0 i)
  refine ⟨step1EpigraphVars C ωHat x0, isStep1Feasible_step1EpigraphVars C ωHat hx0, ?_⟩
  intro vars' hvars'; rw [step1Obj_step1EpigraphVars]
  have h1 : altL1Cost C x0 ωHat ≤ altL1Cost C vars'.x ωHat := by
    rw [altL1Cost_eq_perm_of_isUpperLOPBinaryOrder C ωHat hvars'.1]
    exact hmin (fun i ↦ (hvars'.1 i).toPerm) (Finset.mem_univ _)
  exact h1.trans (altL1Cost_le_step1Obj hvars')

/-- Any optimal Step 1 solution attains the exact `altL1Cost` at its own rankings. -/
theorem IsStep1Optimal.step1Obj_eq_altL1Cost {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {ωHat : Fin g → ℝ} {vars : Step1Vars n g} (hopt : IsStep1Optimal C ωHat vars) :
    step1Obj vars = altL1Cost C vars.x ωHat := by
  refine le_antisymm ?_ (altL1Cost_le_step1Obj hopt.1)
  rw [← step1Obj_step1EpigraphVars C ωHat vars.x]
  exact hopt.2 _ (isStep1Feasible_step1EpigraphVars C ωHat hopt.1.1)

/-- The infimum of Step 1 objectives equals the infimum of `altL1Cost C x ωHat` over upper
binary orders. -/
theorem sInf_step1Obj_eq_sInf_altL1Cost {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (ωHat : Fin g → ℝ) :
    sInf (step1Obj '' {vars : Step1Vars n g | IsStep1Feasible C ωHat vars}) =
      sInf ((fun x ↦ altL1Cost C x ωHat) ''
        {x : Fin g → Fin n → Fin n → ℝ | ∀ i : Fin g, IsUpperLOPBinaryOrder (x i)}) := by
  obtain ⟨vars0, hopt⟩ := exists_isStep1Optimal C ωHat
  have hleft : sInf (step1Obj '' {vars : Step1Vars n g | IsStep1Feasible C ωHat vars}) =
      step1Obj vars0 := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨vars0, hopt.1, rfl⟩)
      (le_csInf ⟨step1Obj vars0, vars0, hopt.1, rfl⟩ ?_)
    · rintro y ⟨v, hv, rfl⟩; exact (altL1Cost_nonneg _ _ _).trans (altL1Cost_le_step1Obj hv)
    · rintro y ⟨v, hv, rfl⟩; exact hopt.2 v hv
  have hright : sInf ((fun x ↦ altL1Cost C x ωHat) ''
      {x : Fin g → Fin n → Fin n → ℝ | ∀ i : Fin g, IsUpperLOPBinaryOrder (x i)}) =
      step1Obj vars0 := by
    refine le_antisymm ?_ (le_csInf ⟨altL1Cost C vars0.x ωHat, vars0.x, hopt.1.1, rfl⟩ ?_)
    · rw [hopt.step1Obj_eq_altL1Cost]
      refine csInf_le ⟨0, ?_⟩ ⟨vars0.x, hopt.1.1, rfl⟩
      rintro y ⟨x, _, rfl⟩; exact altL1Cost_nonneg _ _ _
    · rintro y ⟨x, hx, rfl⟩; dsimp only
      rw [← step1Obj_step1EpigraphVars C ωHat x]
      exact hopt.2 _ (isStep1Feasible_step1EpigraphVars C ωHat hx)
  rw [hleft, hright]

/-- Monotone descent for Step 1. -/
theorem step1_monotone_descent {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {ωHat : Fin g → ℝ}
    {x : Fin g → Fin n → Fin n → ℝ} (hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i))
    {vars : Step1Vars n g} (hopt : IsStep1Optimal C ωHat vars) :
    altL1Cost C vars.x ωHat ≤ altL1Cost C x ωHat := by
  rw [← hopt.step1Obj_eq_altL1Cost, ← step1Obj_step1EpigraphVars C ωHat x]
  exact hopt.2 _ (isStep1Feasible_step1EpigraphVars C ωHat hx)

end Step1

/-! ### Step 2 LP subproblem (weight update for fixed rankings) -/

section Step2

/-- Decision variables `(ω, v)` for the Step 2 weight-update LP subproblem. -/
@[ext]
structure Step2Vars (n g : ℕ) where
  /-- Simplex weight vector `ω : Fin g → ℝ`. -/
  ω : Fin g → ℝ
  /-- Epigraph auxiliary variables `v r s` bounding `|C r s - ∑ i, ω i * xHat i r s|`. -/
  v : Fin n → Fin n → ℝ

/-- Feasibility predicate for Step 2 with fixed rankings `xHat`. -/
def IsStep2Feasible {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) (vars : Step2Vars n g) : Prop :=
  IsSimplexWeight vars.ω ∧
  (∀ r s : Fin n, r < s → C r s - ∑ i : Fin g, vars.ω i * xHat i r s ≤ vars.v r s) ∧
  (∀ r s : Fin n, r < s → ∑ i : Fin g, vars.ω i * xHat i r s - C r s ≤ vars.v r s)

lemma isStep2Feasible_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) (vars : Step2Vars n g) :
    IsStep2Feasible C xHat vars =
      (IsSimplexWeight vars.ω ∧
      (∀ r s : Fin n, r < s → C r s - ∑ i : Fin g, vars.ω i * xHat i r s ≤ vars.v r s) ∧
      (∀ r s : Fin n, r < s → ∑ i : Fin g, vars.ω i * xHat i r s - C r s ≤ vars.v r s)) := rfl

@[simp, grind =] lemma isStep2Feasible_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {xHat : Fin g → Fin n → Fin n → ℝ} {vars : Step2Vars n g} :
    IsStep2Feasible C xHat vars ↔
      IsSimplexWeight vars.ω ∧
      (∀ r s : Fin n, r < s → C r s - ∑ i : Fin g, vars.ω i * xHat i r s ≤ vars.v r s) ∧
      (∀ r s : Fin n, r < s → ∑ i : Fin g, vars.ω i * xHat i r s - C r s ≤ vars.v r s) :=
  Iff.rfl

/-- Objective function of Step 2: sum of epigraph variables `v r s` over `r < s`. -/
def step2Obj {n g : ℕ} (vars : Step2Vars n g) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), vars.v r s

lemma step2Obj_def {n g : ℕ} (vars : Step2Vars n g) :
    step2Obj vars = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), vars.v r s := rfl

@[simp] lemma step2Obj_mk {n g : ℕ} (ω : Fin g → ℝ) (v : Fin n → Fin n → ℝ) :
    step2Obj (Step2Vars.mk ω v) =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), v r s := rfl

/-- Canonical epigraph lifting of simplex weights `ω` into `Step2Vars n g`. -/
noncomputable def step2EpigraphVars {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : Step2Vars n g where
  ω := ω
  v r s := |C r s - ∑ i : Fin g, ω i * xHat i r s|

@[simp] lemma step2EpigraphVars_ω {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    (step2EpigraphVars C xHat ω).ω = ω := rfl

@[simp] lemma step2EpigraphVars_v {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) (r s : Fin n) :
    (step2EpigraphVars C xHat ω).v r s = |C r s - ∑ i : Fin g, ω i * xHat i r s| := rfl

lemma isStep2Feasible_step2EpigraphVars {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) {ω : Fin g → ℝ} (hω : IsSimplexWeight ω) :
    IsStep2Feasible C xHat (step2EpigraphVars C xHat ω) := by
  refine ⟨hω, fun r s _ ↦ ?_, fun r s _ ↦ ?_⟩
  · simpa using le_abs_self (C r s - ∑ i : Fin g, ω i * xHat i r s)
  · simpa [abs_sub_comm] using neg_le_abs (C r s - ∑ i : Fin g, ω i * xHat i r s)

@[simp] lemma step2Obj_step2EpigraphVars {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    step2Obj (step2EpigraphVars C xHat ω) = altL1Cost C xHat ω := by
  rw [step2Obj_def, altL1Cost_def]; rfl

/-- Any feasible Step 2 solution satisfies `altL1Cost C xHat vars.ω ≤ step2Obj vars`. -/
theorem altL1Cost_le_step2Obj {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {xHat : Fin g → Fin n → Fin n → ℝ} {vars : Step2Vars n g}
    (hvars : IsStep2Feasible C xHat vars) :
    altL1Cost C xHat vars.ω ≤ step2Obj vars := by
  rw [altL1Cost_def, step2Obj_def]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
  have hrs : r < s := (Finset.mem_filter.mp hs).2
  exact abs_le.mpr ⟨by linarith [hvars.2.2 r s hrs], hvars.2.1 r s hrs⟩

/-- Tight epigraph characterization for Step 2. -/
theorem step2Obj_eq_altL1Cost_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {xHat : Fin g → Fin n → Fin n → ℝ} {vars : Step2Vars n g}
    (hvars : IsStep2Feasible C xHat vars) :
    step2Obj vars = altL1Cost C xHat vars.ω ↔
      ∀ r s : Fin n, r < s → vars.v r s = |C r s - ∑ i : Fin g, vars.ω i * xHat i r s| := by
  constructor
  · intro heq r s hrs
    have hterm : ∀ r' s' : Fin n, r' < s' →
        |C r' s' - ∑ i : Fin g, vars.ω i * xHat i r' s'| ≤ vars.v r' s' := fun r' s' hlt ↦
      abs_le.mpr ⟨by linarith [hvars.2.2 r' s' hlt], hvars.2.1 r' s' hlt⟩
    have hdiff_zero :
        (∑ r' : Fin n, ∑ s' ∈ Finset.univ.filter (fun s' ↦ r' < s'),
          (vars.v r' s' - |C r' s' - ∑ i : Fin g, vars.ω i * xHat i r' s'|)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]; rw [← step2Obj_def, ← altL1Cost_def, heq, sub_self]
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ Finset.sum_nonneg fun s' hs' ↦
      sub_nonneg.mpr (hterm r' s' (Finset.mem_filter.mp hs').2)).mp hdiff_zero
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun s' hs' ↦
      sub_nonneg.mpr (hterm r s' (Finset.mem_filter.mp hs').2)).mp
      (houter r (Finset.mem_univ r)) s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs⟩)
    exact sub_eq_zero.mp hinner
  · intro heq; rw [step2Obj_def, altL1Cost_def]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦
      heq r s (Finset.mem_filter.mp hs).2

/-- Optimality predicate for Step 2 with fixed `xHat`. -/
def IsStep2Optimal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) (vars : Step2Vars n g) : Prop :=
  IsStep2Feasible C xHat vars ∧
  ∀ vars' : Step2Vars n g, IsStep2Feasible C xHat vars' → step2Obj vars ≤ step2Obj vars'

lemma isStep2Optimal_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) (vars : Step2Vars n g) :
    IsStep2Optimal C xHat vars =
      (IsStep2Feasible C xHat vars ∧
      ∀ vars' : Step2Vars n g, IsStep2Feasible C xHat vars' → step2Obj vars ≤ step2Obj vars') :=
  rfl

@[simp, grind =] lemma isStep2Optimal_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {xHat : Fin g → Fin n → Fin n → ℝ} {vars : Step2Vars n g} :
    IsStep2Optimal C xHat vars ↔
      IsStep2Feasible C xHat vars ∧
      ∀ vars' : Step2Vars n g, IsStep2Feasible C xHat vars' → step2Obj vars ≤ step2Obj vars' :=
  Iff.rfl

/-- The standard probability simplex `{ω : Fin g → ℝ | IsSimplexWeight ω}` is compact. -/
theorem isCompact_simplexWeight (g : ℕ) :
    IsCompact {ω : Fin g → ℝ | IsSimplexWeight ω} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin g ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {ω : Fin g → ℝ | ∑ i : Fin g, ω i = 1} :=
    isClosed_eq (continuous_sum_finset _ _ fun i _ ↦ continuous_apply i) continuous_const
  have heq : {ω : Fin g → ℝ | IsSimplexWeight ω} =
      (Set.pi Set.univ fun _ : Fin g ↦ Set.Icc (0 : ℝ) 1) ∩
        {ω : Fin g → ℝ | ∑ i : Fin g, ω i = 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left, isSimplexWeight_iff]
    refine ⟨fun h ↦ ⟨fun i ↦ ⟨h.1 i, ?_⟩, h.2⟩, fun h ↦ ⟨fun i ↦ (h.1 i).1, h.2⟩⟩
    exact (Finset.single_le_sum (fun j _ ↦ h.1 j) (Finset.mem_univ i)).trans_eq h.2
  rw [heq]; exact hbox.inter_right hclosed

private lemma simplexWeight_nonempty {g : ℕ} (hg : 1 ≤ g) :
    {ω : Fin g → ℝ | IsSimplexWeight ω}.Nonempty := by
  let i0 : Fin g := ⟨0, by omega⟩
  refine ⟨fun i ↦ if i = i0 then 1 else 0, fun i ↦ ?_, ?_⟩
  · dsimp; split_ifs <;> norm_num
  · simp [Finset.sum_ite_eq']

/-- Existence of an exact optimal Step 2 solution whenever `1 ≤ g`. -/
theorem exists_isStep2Optimal {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) :
    ∃ vars : Step2Vars n g, IsStep2Optimal C xHat vars := by
  obtain ⟨ω0, hω0_mem, hω0_min⟩ := (isCompact_simplexWeight g).exists_isMinOn
    (simplexWeight_nonempty hg) (continuous_altL1Cost C xHat).continuousOn
  refine ⟨step2EpigraphVars C xHat ω0, isStep2Feasible_step2EpigraphVars C xHat hω0_mem, ?_⟩
  intro vars' hvars'; rw [step2Obj_step2EpigraphVars]
  exact (hω0_min hvars'.1).trans (altL1Cost_le_step2Obj hvars')

/-- Any optimal Step 2 solution attains `altL1Cost` at its own weight vector. -/
theorem IsStep2Optimal.step2Obj_eq_altL1Cost {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {xHat : Fin g → Fin n → Fin n → ℝ} {vars : Step2Vars n g}
    (hopt : IsStep2Optimal C xHat vars) :
    step2Obj vars = altL1Cost C xHat vars.ω := by
  refine le_antisymm ?_ (altL1Cost_le_step2Obj hopt.1)
  rw [← step2Obj_step2EpigraphVars C xHat vars.ω]
  exact hopt.2 _ (isStep2Feasible_step2EpigraphVars C xHat hopt.1.1)

/-- The infimum of Step 2 objectives equals the infimum of `altL1Cost C xHat ω` over simplex
weights. -/
theorem sInf_step2Obj_eq_sInf_altL1Cost {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (xHat : Fin g → Fin n → Fin n → ℝ) :
    sInf (step2Obj '' {vars : Step2Vars n g | IsStep2Feasible C xHat vars}) =
      sInf ((fun ω ↦ altL1Cost C xHat ω) '' {ω : Fin g → ℝ | IsSimplexWeight ω}) := by
  obtain ⟨vars0, hopt⟩ := exists_isStep2Optimal hg C xHat
  have hleft : sInf (step2Obj '' {vars : Step2Vars n g | IsStep2Feasible C xHat vars}) =
      step2Obj vars0 := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨vars0, hopt.1, rfl⟩)
      (le_csInf ⟨step2Obj vars0, vars0, hopt.1, rfl⟩ ?_)
    · rintro y ⟨v, hv, rfl⟩; exact (altL1Cost_nonneg _ _ _).trans (altL1Cost_le_step2Obj hv)
    · rintro y ⟨v, hv, rfl⟩; exact hopt.2 v hv
  have hright : sInf ((fun ω ↦ altL1Cost C xHat ω) '' {ω : Fin g → ℝ | IsSimplexWeight ω}) =
      step2Obj vars0 := by
    refine le_antisymm ?_ (le_csInf ⟨altL1Cost C xHat vars0.ω, vars0.ω, hopt.1.1, rfl⟩ ?_)
    · rw [hopt.step2Obj_eq_altL1Cost]
      refine csInf_le ⟨0, ?_⟩ ⟨vars0.ω, hopt.1.1, rfl⟩
      rintro y ⟨ω, _, rfl⟩; exact altL1Cost_nonneg _ _ _
    · rintro y ⟨ω, hω, rfl⟩; dsimp only
      rw [← step2Obj_step2EpigraphVars C xHat ω]
      exact hopt.2 _ (isStep2Feasible_step2EpigraphVars C xHat hω)
  rw [hleft, hright]

/-- Monotone descent for Step 2. -/
theorem step2_monotone_descent {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {xHat : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} (hω : IsSimplexWeight ω)
    {vars : Step2Vars n g} (hopt : IsStep2Optimal C xHat vars) :
    altL1Cost C xHat vars.ω ≤ altL1Cost C xHat ω := by
  rw [← hopt.step2Obj_eq_altL1Cost, ← step2Obj_step2EpigraphVars C xHat ω]
  exact hopt.2 _ (isStep2Feasible_step2EpigraphVars C xHat hω)

end Step2

/-! ### Algorithm 1: Alternating-direction trajectory and multi-start guarantees -/

section AlternatingDirection

/-- Exact Step 1 update with incumbent-preserving tie-breaking. -/
noncomputable def exactStep1Update {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : Fin g → Fin n → Fin n → ℝ :=
  let v := Classical.choose (exists_isStep1Optimal C ω)
  if altL1Cost C v.x ω < altL1Cost C x ω then v.x else x

lemma exactStep1Update_feasible {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin g → Fin n → Fin n → ℝ} (hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i))
    (ω : Fin g → ℝ) (i : Fin g) :
    IsUpperLOPBinaryOrder (exactStep1Update C x ω i) := by
  dsimp [exactStep1Update]; split_ifs
  · exact (Classical.choose_spec (exists_isStep1Optimal C ω)).1.1 i
  · exact hx i

lemma exactStep1Update_cost_le {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    altL1Cost C (exactStep1Update C x ω) ω ≤ altL1Cost C x ω := by
  dsimp [exactStep1Update]; split_ifs with hlt
  · exact le_of_lt hlt
  · exact le_rfl

lemma exactStep1Update_optimal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) {x' : Fin g → Fin n → Fin n → ℝ}
    (hx' : ∀ i : Fin g, IsUpperLOPBinaryOrder (x' i)) :
    altL1Cost C (exactStep1Update C x ω) ω ≤ altL1Cost C x' ω := by
  dsimp [exactStep1Update]
  have hmin := step1_monotone_descent hx' (Classical.choose_spec (exists_isStep1Optimal C ω))
  split_ifs with hlt
  · exact hmin
  · exact (le_of_not_gt hlt).trans hmin

/-- Exact Step 2 update with incumbent-preserving tie-breaking. -/
noncomputable def exactStep2Update {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : Fin g → ℝ :=
  let v := Classical.choose (exists_isStep2Optimal hg C x)
  if altL1Cost C x v.ω < altL1Cost C x ω then v.ω else ω

lemma exactStep2Update_feasible {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) {ω : Fin g → ℝ} (hω : IsSimplexWeight ω) :
    IsSimplexWeight (exactStep2Update hg C x ω) := by
  dsimp [exactStep2Update]; split_ifs
  · exact (Classical.choose_spec (exists_isStep2Optimal hg C x)).1.1
  · exact hω

lemma exactStep2Update_cost_le {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    altL1Cost C x (exactStep2Update hg C x ω) ≤ altL1Cost C x ω := by
  dsimp [exactStep2Update]; split_ifs with hlt
  · exact le_of_lt hlt
  · exact le_rfl

lemma exactStep2Update_optimal {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ)
    {ω' : Fin g → ℝ} (hω' : IsSimplexWeight ω') :
    altL1Cost C x (exactStep2Update hg C x ω) ≤ altL1Cost C x ω' := by
  dsimp [exactStep2Update]
  have hmin := step2_monotone_descent hω' (Classical.choose_spec (exists_isStep2Optimal hg C x))
  split_ifs with hlt
  · exact hmin
  · exact (le_of_not_gt hlt).trans hmin

/-- One full exact alternating-direction step: update `x` for fixed `ω`, then update `ω` for
the updated rankings. -/
noncomputable def altDirectionStep {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (cur : (Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ)) :
    (Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ) :=
  let x₁ := exactStep1Update C cur.1 cur.2
  let ω₁ := exactStep2Update hg C x₁ cur.2
  (x₁, ω₁)

/-- General incumbent-improving alternating-direction step accommodating time-limited MILP
solves. -/
noncomputable def incumbentAltStep {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xCand : (Fin g → ℝ) → (Fin g → Fin n → Fin n → ℝ))
    (ωCand : (Fin g → Fin n → Fin n → ℝ) → (Fin g → ℝ))
    (cur : (Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ)) :
    (Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ) :=
  let xc := xCand cur.2
  let x₁ := if altL1Cost C xc cur.2 < altL1Cost C cur.1 cur.2 then xc else cur.1
  let ωc := ωCand x₁
  let ω₁ := if altL1Cost C x₁ ωc < altL1Cost C x₁ cur.2 then ωc else cur.2
  (x₁, ω₁)

/-- Feasibility and monotonic descent across both half-steps of `incumbentAltStep`. -/
theorem incumbentAltStep_feasible_and_descent {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {xCand : (Fin g → ℝ) → (Fin g → Fin n → Fin n → ℝ)}
    {ωCand : (Fin g → Fin n → Fin n → ℝ) → (Fin g → ℝ)}
    (hxCand : ∀ ω i, IsUpperLOPBinaryOrder (xCand ω i))
    (hωCand : ∀ x, IsSimplexWeight (ωCand x))
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (hx : ∀ i, IsUpperLOPBinaryOrder (x i)) (hω : IsSimplexWeight ω) :
    let res := incumbentAltStep C xCand ωCand (x, ω)
    (∀ i, IsUpperLOPBinaryOrder (res.1 i)) ∧
    IsSimplexWeight res.2 ∧
    altL1Cost C res.1 res.2 ≤ altL1Cost C res.1 ω ∧
    altL1Cost C res.1 ω ≤ altL1Cost C x ω := by
  dsimp [incumbentAltStep]
  let x₁ := if altL1Cost C (xCand ω) ω < altL1Cost C x ω then xCand ω else x
  have hx₁ : ∀ i, IsUpperLOPBinaryOrder (x₁ i) := fun i ↦ by
    dsimp [x₁]; split_ifs
    · exact hxCand ω i
    · exact hx i
  have h1 : altL1Cost C x₁ ω ≤ altL1Cost C x ω := by
    dsimp [x₁]; split_ifs with hlt
    · exact le_of_lt hlt
    · exact le_rfl
  let ω₁ := if altL1Cost C x₁ (ωCand x₁) < altL1Cost C x₁ ω then ωCand x₁ else ω
  have hω₁ : IsSimplexWeight ω₁ := by
    dsimp [ω₁]; split_ifs
    · exact hωCand x₁
    · exact hω
  have h2 : altL1Cost C x₁ ω₁ ≤ altL1Cost C x₁ ω := by
    dsimp [ω₁]; split_ifs with hlt
    · exact le_of_lt hlt
    · exact le_rfl
  exact ⟨hx₁, hω₁, h2, h1⟩

/-- `altDirectionStep` preserves feasibility and monotonically decreases `altL1Cost`. -/
theorem altDirectionStep_feasible_and_descent {n g : ℕ} (hg : 1 ≤ g)
    (C : Matrix (Fin n) (Fin n) ℝ) {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) (hω : IsSimplexWeight ω) :
    let res := altDirectionStep hg C (x, ω)
    (∀ i : Fin g, IsUpperLOPBinaryOrder (res.1 i)) ∧
    IsSimplexWeight res.2 ∧
    altL1Cost C res.1 res.2 ≤ altL1Cost C res.1 ω ∧
    altL1Cost C res.1 ω ≤ altL1Cost C x ω :=
  ⟨exactStep1Update_feasible C hx ω,
    exactStep2Update_feasible hg C _ hω,
    exactStep2Update_cost_le hg C _ ω,
    exactStep1Update_cost_le C x ω⟩

/-- Iterated alternating-direction trajectory starting from `(x₀, ω₀)`. -/
noncomputable def altDirectionIter {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin g → Fin n → Fin n → ℝ) (ω₀ : Fin g → ℝ) :
    ℕ → (Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ)
  | 0 => (x₀, ω₀)
  | k + 1 => altDirectionStep hg C (altDirectionIter hg C x₀ ω₀ k)

@[simp] lemma altDirectionIter_zero {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin g → Fin n → Fin n → ℝ) (ω₀ : Fin g → ℝ) :
    altDirectionIter hg C x₀ ω₀ 0 = (x₀, ω₀) := rfl

@[simp] lemma altDirectionIter_succ {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin g → Fin n → Fin n → ℝ) (ω₀ : Fin g → ℝ) (k : ℕ) :
    altDirectionIter hg C x₀ ω₀ (k + 1) =
      altDirectionStep hg C (altDirectionIter hg C x₀ ω₀ k) := rfl

/-- Every iterate along `altDirectionIter` remains feasible. -/
theorem altDirectionIter_feasible {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    {x₀ : Fin g → Fin n → Fin n → ℝ} {ω₀ : Fin g → ℝ}
    (hx₀ : ∀ i : Fin g, IsUpperLOPBinaryOrder (x₀ i)) (hω₀ : IsSimplexWeight ω₀) (k : ℕ) :
    (∀ i : Fin g, IsUpperLOPBinaryOrder ((altDirectionIter hg C x₀ ω₀ k).1 i)) ∧
    IsSimplexWeight (altDirectionIter hg C x₀ ω₀ k).2 := by
  induction k with
  | zero => exact ⟨hx₀, hω₀⟩
  | succ k ih =>
    have hstep := altDirectionStep_feasible_and_descent hg C ih.1 ih.2
    exact ⟨hstep.1, hstep.2.1⟩

/-- The `altL1Cost` sequence along `altDirectionIter` is monotonically non-increasing. -/
theorem altDirectionIter_cost_antitone {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    {x₀ : Fin g → Fin n → Fin n → ℝ} {ω₀ : Fin g → ℝ}
    (hx₀ : ∀ i : Fin g, IsUpperLOPBinaryOrder (x₀ i)) (hω₀ : IsSimplexWeight ω₀) :
    Antitone (fun k ↦
      altL1Cost C (altDirectionIter hg C x₀ ω₀ k).1 (altDirectionIter hg C x₀ ω₀ k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hfeas := altDirectionIter_feasible hg C hx₀ hω₀ k
  have hstep := altDirectionStep_feasible_and_descent hg C hfeas.1 hfeas.2
  exact hstep.2.2.1.trans hstep.2.2.2

/-- The `altL1Cost` sequence along `altDirectionIter` converges to its infimum. -/
theorem altDirectionIter_cost_tendsto {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    {x₀ : Fin g → Fin n → Fin n → ℝ} {ω₀ : Fin g → ℝ}
    (hx₀ : ∀ i : Fin g, IsUpperLOPBinaryOrder (x₀ i)) (hω₀ : IsSimplexWeight ω₀) :
    Tendsto
      (fun k ↦ altL1Cost C (altDirectionIter hg C x₀ ω₀ k).1 (altDirectionIter hg C x₀ ω₀ k).2)
      atTop
      (𝓝 (⨅ k, altL1Cost C (altDirectionIter hg C x₀ ω₀ k).1 (altDirectionIter hg C x₀ ω₀ k).2)) :=
  tendsto_atTop_ciInf (altDirectionIter_cost_antitone hg C hx₀ hω₀)
    ⟨0, by rintro y ⟨k, rfl⟩; exact altL1Cost_nonneg _ _ _⟩

/-- For every tolerance `ε > 0`, `altDirectionIter` reaches improvement `< ε` in finitely many
steps. -/
theorem altDirectionIter_terminates_tol {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin g → Fin n → Fin n → ℝ) (ω₀ : Fin g → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      altL1Cost C (altDirectionIter hg C x₀ ω₀ k).1 (altDirectionIter hg C x₀ ω₀ k).2 -
        altL1Cost C (altDirectionIter hg C x₀ ω₀ (k + 1)).1
          (altDirectionIter hg C x₀ ω₀ (k + 1)).2 < ε := by
  by_contra hno; push Not at hno
  let f : ℕ → ℝ := fun k ↦
    altL1Cost C (altDirectionIter hg C x₀ ω₀ k).1 (altDirectionIter hg C x₀ ω₀ k).2
  have hle : ∀ k : ℕ, f k ≤ f 0 - (k : ℝ) * ε := by
    intro k; induction k with
    | zero => simp [f]
    | succ k ih =>
      have hk : ε ≤ f k - f (k + 1) := hno k
      have hcast : ((k + 1 : ℕ) : ℝ) * ε = (k : ℝ) * ε + ε := by push_cast; ring
      linarith [ih, hk, hcast]
  obtain ⟨k, hk⟩ := exists_nat_gt (f 0 / ε)
  have h1 : f 0 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have h2 : f k < 0 := by linarith [hle k, h1]
  linarith [altL1Cost_nonneg C (altDirectionIter hg C x₀ ω₀ k).1
    (altDirectionIter hg C x₀ ω₀ k).2, h2]

/-- Zero improvement under `altDirectionStep` is equivalent to blockwise (coordinatewise Nash)
optimality: `x` is optimal for `ω` and `ω` is optimal for `x`. -/
theorem altDirectionStep_zero_improvement_iff_blockOptimal {n g : ℕ} (hg : 1 ≤ g)
    (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin g → Fin n → Fin n → ℝ) {ω : Fin g → ℝ}
    (hω : IsSimplexWeight ω) :
    (let res := altDirectionStep hg C (x, ω)
     altL1Cost C res.1 res.2 = altL1Cost C x ω) ↔
    ((∀ x' : Fin g → Fin n → Fin n → ℝ,
        (∀ i : Fin g, IsUpperLOPBinaryOrder (x' i)) → altL1Cost C x ω ≤ altL1Cost C x' ω) ∧
      (∀ ω' : Fin g → ℝ, IsSimplexWeight ω' → altL1Cost C x ω ≤ altL1Cost C x ω')) := by
  dsimp [altDirectionStep]
  have h1 := exactStep1Update_cost_le C x ω
  have h2 := exactStep2Update_cost_le hg C (exactStep1Update C x ω) ω
  constructor
  · intro heq
    have heq1 : altL1Cost C (exactStep1Update C x ω) ω = altL1Cost C x ω := by linarith
    have hx1_eq : exactStep1Update C x ω = x := by
      dsimp [exactStep1Update] at heq1 ⊢
      split_ifs with hlt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at heq1; exact False.elim (hlt.ne heq1)
      · rfl
    refine ⟨fun x' hx' ↦ ?_, fun ω' hω' ↦ ?_⟩
    · rw [← heq1]; exact exactStep1Update_optimal C x ω hx'
    · rw [← heq, hx1_eq]; exact exactStep2Update_optimal hg C x ω hω'
  · rintro ⟨hxopt, hωopt⟩
    have hx1_eq : exactStep1Update C x ω = x := by
      dsimp [exactStep1Update]
      have hmin := hxopt _ (Classical.choose_spec (exists_isStep1Optimal C ω)).1.1
      split_ifs with hlt
      · linarith
      · rfl
    have hge : altL1Cost C x ω ≤ altL1Cost C (exactStep1Update C x ω)
        (exactStep2Update hg C (exactStep1Update C x ω) ω) := by
      rw [hx1_eq]; exact hωopt _ (exactStep2Update_feasible hg C x hω)
    linarith

/-- One stopping-aware step of a single-start run: keeps `state` once the stopping flag is `true`,
and otherwise takes one `altDirectionStep` and sets the flag when the improvement is `< ε`. -/
noncomputable def singleStartStep {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (state : ((Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ)) × Bool) :
    ((Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ)) × Bool :=
  if state.2 then state
  else
    let nxt := altDirectionStep hg C state.1
    if altL1Cost C state.1.1 state.1.2 - altL1Cost C nxt.1 nxt.2 < ε then (nxt, true)
    else (nxt, false)

/-- Iterated stopping-aware single-start state sequence starting from identity rankings and `ω₀`. -/
noncomputable def singleStartLoop {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (ω₀ : Fin g → ℝ) (ε : ℝ) :
    ℕ → ((Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ)) × Bool
  | 0 => ((fun _ ↦ permPrecedence (Equiv.refl (Fin n)), ω₀), false)
  | k + 1 => singleStartStep hg C ε (singleStartLoop hg C ω₀ ε k)

/-- Stopping-aware single-start loop returning the first iterate where improvement drops below
`ε`, or the iterate after `itMax` steps. -/
noncomputable def singleStartRun {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    (ω₀ : Fin g → ℝ) (itMax : ℕ) (ε : ℝ) :
    (Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ) :=
  (singleStartLoop hg C ω₀ ε itMax).1

private lemma singleStartLoop_invariant {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    {ω₀ : Fin g → ℝ} (hω₀ : IsSimplexWeight ω₀) (ε : ℝ) (k : ℕ) :
    let st := singleStartLoop hg C ω₀ ε k
    (∀ i : Fin g, IsUpperLOPBinaryOrder (st.1.1 i)) ∧ IsSimplexWeight st.1.2 ∧
    altL1Cost C st.1.1 st.1.2 ≤
      altL1Cost C (fun _ ↦ permPrecedence (Equiv.refl (Fin n))) ω₀ := by
  induction k with
  | zero => exact ⟨fun _ ↦ isUpperLOPBinaryOrder_permPrecedence _, hω₀, le_rfl⟩
  | succ k ih =>
    dsimp [singleStartLoop, singleStartStep]; split_ifs
    · exact ih
    · have hstep := altDirectionStep_feasible_and_descent hg C ih.1 ih.2.1
      exact ⟨hstep.1, hstep.2.1, (hstep.2.2.1.trans hstep.2.2.2).trans ih.2.2⟩
    · have hstep := altDirectionStep_feasible_and_descent hg C ih.1 ih.2.1
      exact ⟨hstep.1, hstep.2.1, (hstep.2.2.1.trans hstep.2.2.2).trans ih.2.2⟩

lemma singleStartRun_feasible {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    {ω₀ : Fin g → ℝ} (hω₀ : IsSimplexWeight ω₀) (itMax : ℕ) (ε : ℝ) :
    let res := singleStartRun hg C ω₀ itMax ε
    (∀ i : Fin g, IsUpperLOPBinaryOrder (res.1 i)) ∧ IsSimplexWeight res.2 := by
  have h := singleStartLoop_invariant hg C hω₀ ε itMax; exact ⟨h.1, h.2.1⟩

lemma singleStartRun_cost_le_init {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ)
    {ω₀ : Fin g → ℝ} (hω₀ : IsSimplexWeight ω₀) (itMax : ℕ) (ε : ℝ) :
    let res := singleStartRun hg C ω₀ itMax ε
    altL1Cost C res.1 res.2 ≤
      altL1Cost C (fun _ ↦ permPrecedence (Equiv.refl (Fin n))) ω₀ :=
  (singleStartLoop_invariant hg C hω₀ ε itMax).2.2

/-- Multi-start alternating-direction heuristic: runs `singleStartRun` from `nStarts ≥ 1`
initial simplex weight vectors and selects a run attaining the minimum `altL1Cost`. -/
noncomputable def multiStartHeuristic {n g nStarts : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ nStarts)
    (C : Matrix (Fin n) (Fin n) ℝ) (starts : Fin nStarts → Fin g → ℝ)
    (itMax : ℕ) (ε : ℝ) : (Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ) :=
  let run : Fin nStarts → (Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ) :=
    fun j ↦ singleStartRun hg C (starts j) itMax ε
  let hne : (Finset.univ : Finset (Fin nStarts)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let jBest := Classical.choose
    (Finset.exists_min_image Finset.univ (fun j ↦ altL1Cost C (run j).1 (run j).2) hne)
  run jBest

/-- The multi-start heuristic preserves feasibility whenever every starting weight is a simplex
weight. -/
theorem multiStartHeuristic_feasible {n g nStarts : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ nStarts)
    (C : Matrix (Fin n) (Fin n) ℝ) {starts : Fin nStarts → Fin g → ℝ}
    (hstarts : ∀ j : Fin nStarts, IsSimplexWeight (starts j)) (itMax : ℕ) (ε : ℝ) :
    let res := multiStartHeuristic hg hn C starts itMax ε
    (∀ i : Fin g, IsUpperLOPBinaryOrder (res.1 i)) ∧ IsSimplexWeight res.2 := by
  dsimp [multiStartHeuristic]; exact singleStartRun_feasible hg C (hstarts _) itMax ε

/-- The multi-start heuristic returns a solution whose `altL1Cost` is at most that of every
individual run. -/
theorem multiStartHeuristic_cost_le_run {n g nStarts : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ nStarts)
    (C : Matrix (Fin n) (Fin n) ℝ) (starts : Fin nStarts → Fin g → ℝ)
    (itMax : ℕ) (ε : ℝ) (j : Fin nStarts) :
    let res := multiStartHeuristic hg hn C starts itMax ε
    let run_j := singleStartRun hg C (starts j) itMax ε
    altL1Cost C res.1 res.2 ≤ altL1Cost C run_j.1 run_j.2 := by
  dsimp [multiStartHeuristic]
  let run : Fin nStarts → (Fin g → Fin n → Fin n → ℝ) × (Fin g → ℝ) :=
    fun k ↦ singleStartRun hg C (starts k) itMax ε
  have hne : (Finset.univ : Finset (Fin nStarts)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun k ↦ altL1Cost C (run k).1 (run k).2) hne)).2
    j (Finset.mem_univ j)

/-- The multi-start heuristic produces a valid upper bound on the exact $L_1$ optimum
`mlopL1OptVal g C`. -/
theorem mlopL1OptVal_le_multiStartHeuristic_cost {n g nStarts : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ nStarts)
    (C : Matrix (Fin n) (Fin n) ℝ) {starts : Fin nStarts → Fin g → ℝ}
    (hstarts : ∀ j : Fin nStarts, IsSimplexWeight (starts j)) (itMax : ℕ) (ε : ℝ) :
    let res := multiStartHeuristic hg hn C starts itMax ε
    mlopL1OptVal g C ≤ altL1Cost C res.1 res.2 := by
  have hfeas := multiStartHeuristic_feasible hg hn C hstarts itMax ε
  dsimp at hfeas ⊢
  rw [altL1Cost_eq_mlopL1Obj]
  exact mlopL1OptVal_le_mlopL1Obj C ⟨hfeas.1, hfeas.2⟩

end AlternatingDirection

/-! ### Section 5: Kendall distance, dispersion parameter, and normalized fit metric -/

section FitAndKendall

/-- Kendall-$\tau$ distance between two permutations `σ` and `τ` on `Fin n`. -/
def kendallDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ (σ.symm p.1 < σ.symm p.2) ≠ (τ.symm p.1 < τ.symm p.2)).card

lemma kendallDist_def {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    kendallDist σ τ =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (σ.symm p.1 < σ.symm p.2) ≠ (τ.symm p.1 < τ.symm p.2)).card := rfl

@[simp] lemma kendallDist_self {n : ℕ} (σ : Equiv.Perm (Fin n)) : kendallDist σ σ = 0 := by
  simp [kendallDist_def]

/-- Symmetry of Kendall-$\tau$ distance on `Equiv.Perm (Fin n)`. -/
lemma kendallDist_comm {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    kendallDist σ τ = kendallDist τ σ := by
  simp only [kendallDist_def]; congr 2; ext p; simp [eq_comm]

/-- Kendall-$\tau$ distance vanishes if and only if the two permutations are equal. -/
theorem kendallDist_eq_zero_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    kendallDist σ τ = 0 ↔ σ = τ := by
  constructor
  · intro h0
    rw [kendallDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hlt_iff : ∀ r s : Fin n, σ.symm r < σ.symm s ↔ τ.symm r < τ.symm s := by
      intro r s
      rcases lt_trichotomy r s with hlt | rfl | hgt
      · have h := h0 (Finset.mem_univ (r, s)); simpa [hlt] using h
      · simp
      · have h := h0 (Finset.mem_univ (s, r))
        have hsr : (σ.symm s < σ.symm r) = (τ.symm s < τ.symm r) := by simpa [hgt] using h
        constructor <;> intro hrs <;> by_contra hnot
        · have hlt2 := lt_of_le_of_ne (le_of_not_gt hnot) (fun hEq ↦ hgt.ne (τ.symm.injective hEq))
          rw [← hsr] at hlt2; exact lt_asymm hrs hlt2
        · have hlt2 := lt_of_le_of_ne (le_of_not_gt hnot) (fun hEq ↦ hgt.ne (σ.symm.injective hEq))
          rw [hsr] at hlt2; exact lt_asymm hrs hlt2
    have hpos : ∀ r : Fin n, (σ.symm r).val = (τ.symm r).val := by
      intro r
      have hcard : ∀ π : Equiv.Perm (Fin n),
          (Finset.univ.filter fun s : Fin n ↦ π.symm s < π.symm r).card = (π.symm r).val := by
        intro π
        have himg : Finset.univ.filter (fun s : Fin n ↦ π.symm s < π.symm r) =
            (Finset.Iio (π.symm r)).image π := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_Iio]
          exact ⟨fun hs ↦ ⟨π.symm s, hs, by simp⟩, by rintro ⟨k, hk, rfl⟩; simpa using hk⟩
        rw [himg, Finset.card_image_of_injective _ π.injective, Fin.card_Iio]
      rw [← hcard σ, ← hcard τ]; congr 1; ext s; simp [hlt_iff s r]
    exact Equiv.symm_bijective.injective (by ext r; exact hpos r)
  · rintro rfl; exact kendallDist_self σ

/-- Triangle inequality for Kendall-$\tau$ distance on `Equiv.Perm (Fin n)`. -/
theorem kendallDist_triangle {n : ℕ} (σ τ ρ : Equiv.Perm (Fin n)) :
    kendallDist σ ρ ≤ kendallDist σ τ + kendallDist τ ρ := by
  rw [kendallDist_def, kendallDist_def, kendallDist_def]
  set A := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ (σ.symm p.1 < σ.symm p.2) ≠ (ρ.symm p.1 < ρ.symm p.2)
  set B := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ (σ.symm p.1 < σ.symm p.2) ≠ (τ.symm p.1 < τ.symm p.2)
  set C' := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ (τ.symm p.1 < τ.symm p.2) ≠ (ρ.symm p.1 < ρ.symm p.2)
  have hsub : A ⊆ B ∪ C' := by
    intro p hp; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_union, B, C', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : (σ.symm p.1 < σ.symm p.2) = (τ.symm p.1 < τ.symm p.2)
    · right; exact ⟨hp.1, fun h2 ↦ hp.2 (h.trans h2)⟩
    · left; exact ⟨hp.1, h⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le B C')

/-- Kendall-$\tau$ distance on `Fin n` is bounded above by `n.choose 2`. -/
theorem kendallDist_le_choose_two {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    kendallDist σ τ ≤ n.choose 2 := by
  rw [kendallDist_def]
  have hsub : Finset.univ.filter (fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ (σ.symm p.1 < σ.symm p.2) ≠ (τ.symm p.1 < τ.symm p.2)) ⊆
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) :=
    fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Finset.card_filter, Fintype.sum_prod_type]; simp_rw [← Finset.card_filter]
  exact sum_card_filter_lt_eq_choose_two n

/-- Reversing a permutation `σ` via `σ * revPerm n` maximizes Kendall-$\tau$ distance. -/
theorem kendallDist_mul_revPerm_eq_choose_two {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    kendallDist σ (σ * revPerm n) = n.choose 2 := by
  rw [kendallDist_def]
  have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧
        (σ.symm p.1 < σ.symm p.2) ≠ ((σ * revPerm n).symm p.1 < (σ * revPerm n).symm p.2)) =
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hlt
    have hne : σ.symm p.1 ≠ σ.symm p.2 := fun h ↦ hlt.ne (σ.symm.injective h)
    have hrev : (σ * revPerm n).symm p.1 = Fin.rev (σ.symm p.1) ∧
        (σ * revPerm n).symm p.2 = Fin.rev (σ.symm p.2) := by simp [Equiv.Perm.mul_def]
    rw [hrev.1, hrev.2, Fin.rev_lt_rev]
    intro heqv
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd (heqv ▸ h1) (lt_asymm h1)
    · exact absurd (heqv.symm ▸ h1) (lt_asymm h1)
  rw [heq, Finset.card_filter, Fintype.sum_prod_type]; simp_rw [← Finset.card_filter]
  exact sum_card_filter_lt_eq_choose_two n

/-- The identity permutation and its reversal `revPerm n` are at distance `n.choose 2`. -/
theorem kendallDist_revPerm_eq_choose_two (n : ℕ) :
    kendallDist (Equiv.refl (Fin n)) (revPerm n) = n.choose 2 := by
  have h := kendallDist_mul_revPerm_eq_choose_two (Equiv.refl (Fin n))
  have hid : Equiv.refl (Fin n) * revPerm n = revPerm n := by ext i; rfl
  rwa [hid] at h

/-- Casting `kendallDist σ τ` to `ℝ` equals the upper-triangular $\ell_1$ discrepancy between
their binary precedence matrices. -/
theorem kendallDist_cast_eq_sum_abs {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (kendallDist σ τ : ℝ) =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
        |permPrecedence σ r s - permPrecedence τ r s| := by
  rw [kendallDist_def]
  have hcard :
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (σ.symm p.1 < σ.symm p.2) ≠ (τ.symm p.1 < τ.symm p.2)).card =
        ∑ r : Fin n, (Finset.univ.filter fun s : Fin n ↦
          r < s ∧ (σ.symm r < σ.symm s) ≠ (τ.symm r < τ.symm s)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]; simp_rw [← Finset.card_filter]
  rw [hcard]; push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.card_filter]; push_cast
  have hsplit :
      (∑ s : Fin n, if r < s ∧ (σ.symm r < σ.symm s) ≠ (τ.symm r < τ.symm s) then (1 : ℝ)
        else 0) =
        ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
          if (σ.symm r < σ.symm s) ≠ (τ.symm r < τ.symm s) then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrs : r < s <;> simp [hrs]
  rw [hsplit]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h1 : σ.symm r < σ.symm s <;> by_cases h2 : τ.symm r < τ.symm s <;>
    simp [permPrecedence_def, h1, h2]

/-- Dispersion parameter `D = ⌈p * choose n 2⌉` for synthetic instance generation. -/
noncomputable def dispersionParam (p : ℝ) (n : ℕ) : ℕ := Int.toNat ⌈p * (n.choose 2 : ℝ)⌉

lemma dispersionParam_def (p : ℝ) (n : ℕ) :
    dispersionParam p n = Int.toNat ⌈p * (n.choose 2 : ℝ)⌉ := rfl

lemma dispersionParam_le_choose_two {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    dispersionParam p n ≤ n.choose 2 := by
  rw [dispersionParam_def]
  have hle : p * (n.choose 2 : ℝ) ≤ ((n.choose 2 : ℕ) : ℤ) := by
    calc p * (n.choose 2 : ℝ) ≤ 1 * (n.choose 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg _)
      _ = ((n.choose 2 : ℕ) : ℤ) := by norm_num
  exact Int.toNat_le.mpr (Int.ceil_le.mpr hle)

lemma dispersionParam_mono {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) (n : ℕ) :
    dispersionParam p₁ n ≤ dispersionParam p₂ n := by
  rw [dispersionParam_def, dispersionParam_def]
  exact Int.toNat_le_toNat (Int.ceil_mono (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))

/-- Normalized fit metric `mlopFit C x ω = 1 - altL1Cost C x ω / choose n 2`. -/
noncomputable def mlopFit {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : ℝ :=
  1 - altL1Cost C x ω / (n.choose 2 : ℝ)

lemma mlopFit_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    mlopFit C x ω = 1 - altL1Cost C x ω / (n.choose 2 : ℝ) := rfl

/-- For `2 ≤ n`, `mlopFit C x ω ≥ 0`. -/
theorem mlopFit_nonneg {n g : ℕ} (hn : 2 ≤ n) {C : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (hC : IsNormalizedPrefMatrix C) (hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i))
    (hω : IsSimplexWeight ω) : 0 ≤ mlopFit C x ω := by
  rw [mlopFit_def, sub_nonneg, div_le_one (choose_two_pos_of_two_le hn)]
  exact altL1Cost_le_choose_two hC hx hω

/-- `mlopFit C x ω ≤ 1` for every `C`, `x`, and `ω`. -/
theorem mlopFit_le_one {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : mlopFit C x ω ≤ 1 := by
  rw [mlopFit_def, sub_le_self_iff]; exact div_nonneg (altL1Cost_nonneg C x ω) (Nat.cast_nonneg _)

/-- Exact recovery characterization: `mlopFit C x ω = 1` iff the mixture matches `C` on `r < s`. -/
theorem mlopFit_eq_one_iff {n g : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    mlopFit C x ω = 1 ↔ ∀ r s : Fin n, r < s → C r s = ∑ i : Fin g, ω i * x i r s := by
  have hpos : (n.choose 2 : ℝ) ≠ 0 := (choose_two_pos_of_two_le hn).ne'
  rw [mlopFit_def]
  constructor
  · intro h1 r s hrs
    have hzero : altL1Cost C x ω = 0 := by
      have hdiv : altL1Cost C x ω / (n.choose 2 : ℝ) = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right hpos
    rw [altL1Cost_def] at hzero
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp hzero
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
      (houter r (Finset.mem_univ r)) s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp hinner)
  · intro heq
    have hzero : altL1Cost C x ω = 0 := by
      rw [altL1Cost_def]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s hs ↦ ?_
      simp [heq r s (Finset.mem_filter.mp hs).2]
    rw [hzero, zero_div, sub_zero]

/-- Connection between `mlopFit` and the compact maximization objective `∑_{r<s} (1 - |...|)`. -/
theorem mlopFit_eq_sum_one_sub_div {n g : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    mlopFit C x ω =
      (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
        (1 - |C r s - ∑ i : Fin g, ω i * x i r s|)) / (n.choose 2 : ℝ) := by
  have hpos : (n.choose 2 : ℝ) ≠ 0 := (choose_two_pos_of_two_le hn).ne'
  have hcard :
      (∑ r : Fin n, ∑ _s ∈ Finset.univ.filter (fun s ↦ r < s), (1 : ℝ)) = (n.choose 2 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast; exact sum_card_filter_lt_eq_choose_two n
  simp_rw [Finset.sum_sub_distrib]
  rw [hcard, ← altL1Cost_def, mlopFit_def, sub_div, div_self hpos]

end FitAndKendall

/-! ### Section 6: Empirical pairwise count aggregation -/

section EmpiricalAggregation

/-- Pairwise preference count matrix `A = (a_{rs})_{n × n}` from `m` individual rankings. -/
def pairwiseCountMatrix {m n : ℕ} (rankings : Fin m → Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ ∑ k : Fin m, permPrecedence (rankings k) r s

lemma pairwiseCountMatrix_def {m n : ℕ} (rankings : Fin m → Equiv.Perm (Fin n)) :
    pairwiseCountMatrix rankings =
      Matrix.of fun r s ↦ ∑ k : Fin m, permPrecedence (rankings k) r s := rfl

lemma pairwiseCountMatrix_nonneg {m n : ℕ} (rankings : Fin m → Equiv.Perm (Fin n))
    (r s : Fin n) : 0 ≤ pairwiseCountMatrix rankings r s := by
  rw [pairwiseCountMatrix_def, Matrix.of_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rcases permPrecedence_eq_zero_or_one (rankings k) r s with h | h <;> linarith

lemma pairwiseCountMatrix_diag {m n : ℕ} (rankings : Fin m → Equiv.Perm (Fin n)) (r : Fin n) :
    pairwiseCountMatrix rankings r r = 0 := by simp [pairwiseCountMatrix_def]

/-- For every distinct pair `r ≠ s`, the pairwise counts satisfy `a_{rs} + a_{sr} = m`. -/
theorem pairwiseCountMatrix_add_symm {m n : ℕ} (rankings : Fin m → Equiv.Perm (Fin n))
    {r s : Fin n} (hrs : r ≠ s) :
    pairwiseCountMatrix rankings r s + pairwiseCountMatrix rankings s r = (m : ℝ) := by
  simp only [pairwiseCountMatrix_def, Matrix.of_apply, ← Finset.sum_add_distrib]
  have hsum :
      (∑ k : Fin m, (permPrecedence (rankings k) r s + permPrecedence (rankings k) s r)) =
        ∑ _k : Fin m, (1 : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ permPrecedence_add_swap (rankings k) hrs
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- When `1 ≤ m`, the denominator `a_{rs} + a_{sr}` is strictly positive for all `r ≠ s`. -/
theorem pairwiseCountMatrix_add_symm_pos {m n : ℕ} (hm : 1 ≤ m)
    (rankings : Fin m → Equiv.Perm (Fin n)) {r s : Fin n} (hrs : r ≠ s) :
    0 < pairwiseCountMatrix rankings r s + pairwiseCountMatrix rankings s r := by
  rw [pairwiseCountMatrix_add_symm rankings hrs]
  exact_mod_cast (by omega : 0 < m)

/-- Empirical normalized preference matrix constructed from pairwise counts. -/
noncomputable def empiricalPrefMatrix {m n : ℕ} (rankings : Fin m → Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦
    if r = s then 0
    else pairwiseCountMatrix rankings r s /
      (pairwiseCountMatrix rankings r s + pairwiseCountMatrix rankings s r)

lemma empiricalPrefMatrix_def {m n : ℕ} (rankings : Fin m → Equiv.Perm (Fin n)) :
    empiricalPrefMatrix rankings =
      Matrix.of fun r s ↦
        if r = s then 0
        else pairwiseCountMatrix rankings r s /
          (pairwiseCountMatrix rankings r s + pairwiseCountMatrix rankings s r) := rfl

lemma empiricalPrefMatrix_offDiag_eq_div_m {m n : ℕ} (rankings : Fin m → Equiv.Perm (Fin n))
    {r s : Fin n} (hrs : r ≠ s) :
    empiricalPrefMatrix rankings r s = pairwiseCountMatrix rankings r s / (m : ℝ) := by
  rw [empiricalPrefMatrix_def, Matrix.of_apply]
  have hite :
      (if r = s then (0 : ℝ)
        else pairwiseCountMatrix rankings r s /
          (pairwiseCountMatrix rankings r s + pairwiseCountMatrix rankings s r)) =
        pairwiseCountMatrix rankings r s /
          (pairwiseCountMatrix rankings r s + pairwiseCountMatrix rankings s r) :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hrs
  rw [hite, pairwiseCountMatrix_add_symm rankings hrs]

/-- For `1 ≤ m`, `empiricalPrefMatrix rankings` is a normalized preference matrix. -/
theorem isNormalizedPrefMatrix_empiricalPrefMatrix {m n : ℕ} (hm : 1 ≤ m)
    (rankings : Fin m → Equiv.Perm (Fin n)) :
    IsNormalizedPrefMatrix (empiricalPrefMatrix rankings) := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
  · rw [empiricalPrefMatrix_offDiag_eq_div_m rankings hrs]
    exact div_nonneg (pairwiseCountMatrix_nonneg rankings r s) (Nat.cast_nonneg m)
  · rw [empiricalPrefMatrix_offDiag_eq_div_m rankings hrs,
      empiricalPrefMatrix_offDiag_eq_div_m rankings hrs.symm, ← add_div,
      pairwiseCountMatrix_add_symm rankings hrs]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    exact div_self hm_ne

/-- Sharp realizability by distinct rankings: if `rankings` takes at most `g` distinct
permutations (`d ≤ g`), then `empiricalPrefMatrix rankings` is an exact mixture with zero
`altL1Cost` and `mlopFit = 1` (for `2 ≤ n`). -/
theorem empirical_exact_realizability_of_card_image_le {m n g : ℕ} (hm : 1 ≤ m)
    (rankings : Fin m → Equiv.Perm (Fin n))
    (hcard : (Finset.univ.image rankings).card ≤ g) :
    ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      (∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) ∧
      IsSimplexWeight ω ∧
      altL1Cost (empiricalPrefMatrix rankings) x ω = 0 ∧
      (2 ≤ n → mlopFit (empiricalPrefMatrix rankings) x ω = 1) := by
  classical
  let img := (Finset.univ.image rankings).toList
  have hlen : img.length = (Finset.univ.image rankings).card := Finset.length_toList _
  have hlen_le : img.length ≤ g := hlen.symm ▸ hcard
  let x : Fin g → Fin n → Fin n → ℝ := fun i ↦
    if hi : i.val < img.length then permPrecedence (img.get ⟨i.val, hi⟩)
    else permPrecedence (Equiv.refl (Fin n))
  let countOf : Equiv.Perm (Fin n) → ℝ := fun σ ↦
    ((Finset.univ.filter fun k : Fin m ↦ rankings k = σ).card : ℝ) / (m : ℝ)
  let ω : Fin g → ℝ := fun i ↦
    if hi : i.val < img.length then countOf (img.get ⟨i.val, hi⟩) else 0
  have hx : ∀ i : Fin g, IsUpperLOPBinaryOrder (x i) := fun i ↦ by
    dsimp [x]; split_ifs <;> exact isUpperLOPBinaryOrder_permPrecedence _
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hnodup : img.Nodup := Finset.nodup_toList _
  have hsum_img : ∀ f : Equiv.Perm (Fin n) → ℝ,
      (∑ i : Fin g, (if hi : i.val < img.length then f (img.get ⟨i.val, hi⟩) else 0)) =
        ∑ σ ∈ Finset.univ.image rankings, f σ := by
    intro f
    have hsplit :
        (∑ i : Fin g, if hi : i.val < img.length then f (img.get ⟨i.val, hi⟩) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin g ↦ i.val < img.length),
            if hi : i.val < img.length then f (img.get ⟨i.val, hi⟩) else 0 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hi
    rw [hsplit]
    refine Finset.sum_bij (fun i hi ↦ img.get ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_toList.mp (List.get_mem img ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    · intro i₁ hi₁ i₂ hi₂ heq
      have hidx := (List.nodup_iff_injective_get.mp hnodup) heq
      exact Fin.ext (Fin.mk.inj hidx)
    · intro σ hσ
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hσ)
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hlen_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.isLt⟩, hidx⟩
    · intro i hi
      have hi' : i.val < img.length := (Finset.mem_filter.mp hi).2
      simp only [hi', ↓reduceDIte]
  have hω : IsSimplexWeight ω := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp [ω, countOf]; split_ifs <;> positivity
    · have hite : (∑ i : Fin g, ω i) =
          ∑ i : Fin g, if hi : i.val < img.length then countOf (img.get ⟨i.val, hi⟩) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hite, hsum_img countOf]; simp only [countOf, ← Finset.sum_div]
      have hcard_sum :
          (∑ σ ∈ Finset.univ.image rankings,
            ((Finset.univ.filter fun k : Fin m ↦ rankings k = σ).card : ℝ)) = (m : ℝ) := by
        norm_cast
        have hpart := Finset.card_eq_sum_card_fiberwise
          (f := rankings) (s := (Finset.univ : Finset (Fin m)))
          (t := Finset.univ.image rankings)
          (fun k _ ↦ Finset.mem_image_of_mem rankings (Finset.mem_univ k))
        simpa using hpart.symm
      rw [hcard_sum, div_self hm_ne]
  have hmix : ∀ r s : Fin n, r ≠ s →
      empiricalPrefMatrix rankings r s = ∑ i : Fin g, ω i * x i r s := by
    intro r s hrs
    rw [empiricalPrefMatrix_offDiag_eq_div_m rankings hrs, pairwiseCountMatrix_def, Matrix.of_apply]
    have hprod :
        (∑ i : Fin g, ω i * x i r s) =
          ∑ σ ∈ Finset.univ.image rankings, countOf σ * permPrecedence σ r s := by
      have hite : (∑ i : Fin g, ω i * x i r s) =
          ∑ i : Fin g, if hi : i.val < img.length then
            countOf (img.get ⟨i.val, hi⟩) * permPrecedence (img.get ⟨i.val, hi⟩) r s
          else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [ω, x]; split_ifs <;> simp
      rw [hite]; exact hsum_img (fun σ ↦ countOf σ * permPrecedence σ r s)
    rw [hprod]
    have hfiber :
        (∑ k : Fin m, permPrecedence (rankings k) r s) =
          ∑ σ ∈ Finset.univ.image rankings,
            ((Finset.univ.filter fun k : Fin m ↦ rankings k = σ).card : ℝ) *
              permPrecedence σ r s := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := rankings)
        (s := (Finset.univ : Finset (Fin m))) (t := Finset.univ.image rankings)
        (fun k _ ↦ Finset.mem_image_of_mem rankings (Finset.mem_univ k))]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hconst :
          (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ rankings k = σ),
            permPrecedence (rankings k) r s) =
            ∑ _k ∈ Finset.univ.filter (fun k : Fin m ↦ rankings k = σ),
              permPrecedence σ r s :=
        Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hfiber, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; dsimp [countOf]; ring
  have h0 : altL1Cost (empiricalPrefMatrix rankings) x ω = 0 := by
    rw [altL1Cost_def]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s hs ↦ ?_
    rw [hmix r s (Finset.mem_filter.mp hs).2.ne, sub_self, abs_zero]
  refine ⟨x, ω, hx, hω, h0, fun hn ↦ ?_⟩
  exact (mlopFit_eq_one_iff hn _ _ _).mpr fun r s hrs ↦ hmix r s hrs.ne

/-- Exact latent realizability when `m ≤ g`. -/
theorem empirical_exact_realizability {m n g : ℕ} (hm : 1 ≤ m) (hmg : m ≤ g)
    (rankings : Fin m → Equiv.Perm (Fin n)) :
    ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      (∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) ∧
      IsSimplexWeight ω ∧
      altL1Cost (empiricalPrefMatrix rankings) x ω = 0 ∧
      (2 ≤ n → mlopFit (empiricalPrefMatrix rankings) x ω = 1) :=
  empirical_exact_realizability_of_card_image_le hm rankings
    ((Finset.card_image_le.trans (by rw [Finset.card_fin])).trans hmg)

/-- For any nonempty ranking collection taking at most `g` distinct permutations, the exact
$\mathrm{MLOP}_g$ optimum of `empiricalPrefMatrix rankings` equals `n.choose 2`. -/
theorem mlopOptVal_empiricalPrefMatrix_eq_choose_two {m n g : ℕ} (hm : 1 ≤ m)
    (rankings : Fin m → Equiv.Perm (Fin n))
    (hcard : (Finset.univ.image rankings).card ≤ g) :
    mlopOptVal g (empiricalPrefMatrix rankings) = (n.choose 2 : ℝ) := by
  obtain ⟨x, ω, hx, hω, h0, _⟩ := empirical_exact_realizability_of_card_image_le hm rankings hcard
  exact mlopOptVal_eq_choose_two_of_altL1Cost_zero hx hω h0
    (isNormalizedPrefMatrix_empiricalPrefMatrix hm rankings)

end EmpiricalAggregation

end Papers.arxiv_2605_14596
