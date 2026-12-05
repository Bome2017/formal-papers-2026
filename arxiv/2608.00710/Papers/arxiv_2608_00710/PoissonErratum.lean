module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dudley Stark, "Poisson approximations of
   the number of fixed points in random multiset permutations", arXiv:2608.00710,
   https://arxiv.org/abs/2608.00710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2608_00710.Derangements
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Counterexample to the Literal `(\ref{mono})` Monotonicity Typo

Disproof on a finite probability space `Fin 18` over `Bool` showing that replacing $I_\beta$ by
$I_\alpha$ on the right-hand sides of the monotonicity inequalities in Eq. `\label{mono}`
(`lines 537–538`, `arXiv:2608.00710`) does not imply the Poisson approximation bound of
Theorem `\label{SC}`.

## Main declarations

- `Papers.arxiv_2608_00710.literal_mono_counterexample`: concrete uniform space on `Fin 18` with
  indicators over `Bool` (`π false = 1/3`, `π true = 2/3`, `E[I false I true] = 1/9`)
  satisfying every literal inequality `J β α ≤ I α` on `Γ⁻` and `I α ≤ J β α` on `Γ⁺`, while
  `tvDist (L(W), Po(1)) / 2 ≥ 7/9 - exp (-1) > (1 - exp (-1)) * (5 / 9) = rhs`.

## Source correspondence

- `multiset_fixed-f2.tex` (`arXiv:2608.00710`):
  - Section 3 Eq. `\label{mono}` (`lines 535–541`) and Theorem `\label{SC}` (`lines 545–554`).

## Formalization Notes

- In Eq. `\label{mono}` (`lines 537–538`, `arXiv:2608.00710`), the printed inequalities write
  $I_\alpha$ rather than $I_\beta$ on the right-hand side (`J_{βα} ≥ I_α` on `Γ_α^+` and
  `J_{βα} ≤ I_α` on `Γ_α^-`); `Papers.arxiv_2608_00710.literal_mono_counterexample` refutes
  the literal statement.
-/

@[expose] public section

namespace Papers.arxiv_2608_00710

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Finset

section LiteralMonoErratum

private def literalMonoI (α : Bool) (ω : Fin 18) : ℕ :=
  if α then (if ω.1 < 12 then 1 else 0)
  else (if ω.1 < 2 ∨ 12 ≤ ω.1 ∧ ω.1 < 16 then 1 else 0)

private def literalMonoJ (β α : Bool) (ω : Fin 18) : ℕ :=
  if β = α then 1
  else if α then (if ω.1 < 3 then 1 else 0)
  else literalMonoI false ω

/-- Disproof of the literal `(\ref{mono})` typo (`lines 537–538`): writing `I α` on the
right-hand side of `J β α ≥ I α` on `Γ⁺` and `J β α ≤ I α` on `Γ⁻` (rather than `I β`) allows
a uniform space on `Fin 18` with marginals `π false = 1/3`, `π true = 2/3`, and
`E[I false I true] = 1/9` to satisfy every literal condition of `(\ref{coupling})` and
`(\ref{mono})` with `Γ⁺ false = {true}` and `Γ⁻ true = {false}` while
`tvDist (L(W), Po(1)) / 2 ≥ 7/9 - exp(-1) > 5/9 * (1 - exp(-1)) = rhs`. -/
theorem literal_mono_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (I : Bool → Ω → ℕ) (J : Bool → Bool → Ω → ℕ)
      (ΓNeg ΓPos ΓZero : Bool → Finset Bool),
      (∀ α, Measurable (I α)) ∧
      (∀ α ω, I α ω = 0 ∨ I α ω = 1) ∧
      (∀ α β, Measurable (J β α)) ∧
      (∀ α, P {ω | I α ω = 1} ≠ 0 →
        P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω)) ∧
      (∀ α, ΓNeg α ∪ ΓPos α ∪ ΓZero α = Finset.univ.erase α) ∧
      (∀ α, Disjoint (ΓNeg α) (ΓPos α)) ∧
      (∀ α, Disjoint (ΓNeg α ∪ ΓPos α) (ΓZero α)) ∧
      (∀ α, ∀ β ∈ ΓNeg α, ∀ᵐ ω ∂P, J β α ω ≤ I α ω) ∧
      (∀ α, ∀ β ∈ ΓPos α, ∀ᵐ ω ∂P, I α ω ≤ J β α ω) ∧
      let π : Bool → ℝ := fun α ↦ ∫ ω, (I α ω : ℝ) ∂P
      let lam : ℝ := ∑ α, π α
      let rhs := ((1 - Real.exp (-lam)) / lam) *
        (∑ α, π α ^ 2 +
          ∑ α, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
          ∑ α, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
          ∑ α, ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P))
      ¬ (tvDist (P.map (fun ω ↦ ∑ α, I α ω)) (poissonMeasure lam.toNNReal) / 2 ≤ rhs) := by
  let _ : MeasurableSpace (Fin 18) := ⊤
  let _ : DiscreteMeasurableSpace (Fin 18) := ⟨fun _ ↦ trivial⟩
  let P : Measure (Fin 18) := uniformOn Set.univ
  let I : Bool → Fin 18 → ℕ := literalMonoI
  let J : Bool → Bool → Fin 18 → ℕ := literalMonoJ
  let ΓNeg : Bool → Finset Bool := fun α ↦ if α then {false} else ∅
  let ΓPos : Bool → Finset Bool := fun α ↦ if α then ∅ else {true}
  let ΓZero : Bool → Finset Bool := fun _ ↦ ∅
  have hP_real (S : Finset (Fin 18)) : P.real S = (S.card : ℝ) / 18 := by
    rw [Finset.uniformOn_univ_real_finset, Fintype.card_fin]; norm_num
  have hE0_card : (Finset.univ.filter (fun ω : Fin 18 ↦ I false ω = 1)).card = 6 := by decide
  have hE1_card : (Finset.univ.filter (fun ω : Fin 18 ↦ I true ω = 1)).card = 12 := by decide
  have hcoupl (α : Bool) (_ : P {ω | I α ω = 1} ≠ 0) :
      P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω) := by
    apply Measure.ext_of_singleton
    intro f
    have ht1 : (P.map (fun ω β ↦ J β α ω)) {f} ≠ ⊤ := measure_ne_top _ _
    have ht2 : ((P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω)) {f} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal ht1, ← ENNReal.ofReal_toReal ht2]
    congr 1
    change (P.map (fun ω β ↦ J β α ω)).real {f} =
      ((P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω)).real {f}
    have hP_eq : P = uniformOn ((Finset.univ : Finset (Fin 18)) : Set (Fin 18)) := by
      simp [P]
    rw [hP_eq, Finset.measureReal_map_uniformOn_finset_apply _ _ (measurableSet_singleton f)]
    rw [measureReal_def, Measure.map_apply .of_discrete (measurableSet_singleton f),
      cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, Set.inter_comm]
    have hpre_eq : ((fun ω β ↦ I β ω) ⁻¹' {f}) ∩ {ω | I α ω = 1} =
        ((Finset.univ.filter (fun ω : Fin 18 ↦
          (fun β ↦ I β ω) = f ∧ I α ω = 1) : Finset (Fin 18)) : Set (Fin 18)) := by
      ext ω; simp
    rw [hpre_eq, ← hP_eq, hP_real, Finset.card_univ, Fintype.card_fin]
    have hratio_count : ∀ α' : Bool, ∀ f : Bool → ℕ,
        (Finset.filter (fun ω : Fin 18 ↦ (fun β ↦ J β α' ω) = f) Finset.univ).card *
          (Finset.filter (fun ω : Fin 18 ↦ I α' ω = 1) Finset.univ).card =
        18 * (Finset.filter (fun ω : Fin 18 ↦ (fun β ↦ I β ω) = f ∧ I α' ω = 1)
          Finset.univ).card := by
      intro α' f
      have hf_eq : f = fun β ↦ if β then f true else f false := funext fun β ↦ by cases β <;> rfl
      rw [hf_eq]
      have h01 : ∀ α'' : Bool, ∀ ω : Fin 18, (∀ b, (I b ω = 0 ∨ I b ω = 1) ∧
          (J b α'' ω = 0 ∨ J b α'' ω = 1)) := fun α'' ω b ↦ by
        cases α'' <;> cases b <;> dsimp [I, J, literalMonoI, literalMonoJ] <;> split_ifs <;> simp
      rcases eq_or_ne (f false) 0 with hf0 | hf0
      · rw [hf0]
        rcases eq_or_ne (f true) 0 with hf1 | hf1
        · rw [hf1]; cases α' <;> decide
        · rcases eq_or_ne (f true) 1 with hf1' | hf1'
          · rw [hf1']; cases α' <;> decide
          · have hzeroL : (Finset.filter (fun ω : Fin 18 ↦ (fun β ↦ J β α' ω) =
                fun β ↦ if β then f true else 0) Finset.univ) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro ω _ h
              have ht := congr_fun h true; simp only [ite_true] at ht
              rcases (h01 α' ω true).2 with h0 | h1 <;> omega
            have hzeroR : (Finset.filter (fun ω : Fin 18 ↦ (fun β ↦ I β ω) =
                (fun β ↦ if β then f true else 0) ∧ I α' ω = 1) Finset.univ) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro ω _ h
              have ht := congr_fun h.1 true; simp only [ite_true] at ht
              rcases (h01 α' ω true).1 with h0 | h1 <;> omega
            rw [hzeroL, hzeroR]; simp
      · rcases eq_or_ne (f false) 1 with hf0' | hf0'
        · rw [hf0']
          rcases eq_or_ne (f true) 0 with hf1 | hf1
          · rw [hf1]; cases α' <;> decide
          · rcases eq_or_ne (f true) 1 with hf1' | hf1'
            · rw [hf1']; cases α' <;> decide
            · have hzeroL : (Finset.filter (fun ω : Fin 18 ↦ (fun β ↦ J β α' ω) =
                  fun β ↦ if β then f true else 1) Finset.univ) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro ω _ h
                have ht := congr_fun h true; simp only [ite_true] at ht
                rcases (h01 α' ω true).2 with h0 | h1 <;> omega
              have hzeroR : (Finset.filter (fun ω : Fin 18 ↦ (fun β ↦ I β ω) =
                  (fun β ↦ if β then f true else 1) ∧ I α' ω = 1) Finset.univ) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro ω _ h
                have ht := congr_fun h.1 true; simp only [ite_true] at ht
                rcases (h01 α' ω true).1 with h0 | h1 <;> omega
              rw [hzeroL, hzeroR]; simp
        · have hzeroL : (Finset.filter (fun ω : Fin 18 ↦ (fun β ↦ J β α' ω) =
              fun β ↦ if β then f true else f false) Finset.univ) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro ω _ h
            have ht := congr_fun h false; simp only [Bool.false_eq_true, ite_false] at ht
            rcases (h01 α' ω false).2 with h0 | h1 <;> omega
          have hzeroR : (Finset.filter (fun ω : Fin 18 ↦ (fun β ↦ I β ω) =
              (fun β ↦ if β then f true else f false) ∧ I α' ω = 1) Finset.univ) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro ω _ h
            have ht := congr_fun h.1 false; simp only [Bool.false_eq_true, ite_false] at ht
            rcases (h01 α' ω false).1 with h0 | h1 <;> omega
          rw [hzeroL, hzeroR]; simp
    have hc_pos : ((Finset.filter (fun ω : Fin 18 ↦ I α ω = 1) Finset.univ).card : ℝ) ≠ 0 := by
      cases α <;> [rw [hE0_card]; rw [hE1_card]] <;> norm_num
    have hE_eq : P.real {ω : Fin 18 | I α ω = 1} =
        ((Finset.filter (fun ω : Fin 18 ↦ I α ω = 1) Finset.univ).card : ℝ) / 18 := by
      rw [show ({ω : Fin 18 | I α ω = 1} : Set (Fin 18)) =
          (Finset.univ.filter (fun ω : Fin 18 ↦ I α ω = 1) : Finset (Fin 18)) from by ext; simp,
        hP_real]
    rw [hE_eq]
    have hm := congrArg (Nat.cast : ℕ → ℝ) (hratio_count α f)
    push_cast at hm
    simp only [Nat.cast_ofNat, Set.mem_singleton_iff] at hm ⊢
    field_simp
    linarith
  have hI_meas : ∀ α, Measurable (I α) := fun _ ↦ .of_discrete
  have hI_ind : ∀ α ω, I α ω = 0 ∨ I α ω = 1 := fun α ω ↦ by
    cases α <;> dsimp [I, literalMonoI] <;> split_ifs <;> simp
  have hJ_meas : ∀ α β, Measurable (J β α) := fun _ _ ↦ .of_discrete
  have hpart_union : ∀ α, ΓNeg α ∪ ΓPos α ∪ ΓZero α = Finset.univ.erase α := fun α ↦ by
    cases α <;> decide
  have hpart_disj1 : ∀ α, Disjoint (ΓNeg α) (ΓPos α) := fun α ↦ by cases α <;> decide
  have hpart_disj2 : ∀ α, Disjoint (ΓNeg α ∪ ΓPos α) (ΓZero α) := fun α ↦ by cases α <;> decide
  have hmono_neg : ∀ α, ∀ β ∈ ΓNeg α, ∀ᵐ ω ∂P, J β α ω ≤ I α ω := fun α β hβ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      cases α <;> cases β <;> simp [ΓNeg] at hβ ⊢
      dsimp [I, J, literalMonoI, literalMonoJ]
      split_ifs <;> omega
  have hmono_pos : ∀ α, ∀ β ∈ ΓPos α, ∀ᵐ ω ∂P, I α ω ≤ J β α ω := fun α β hβ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      cases α <;> cases β <;> simp [ΓPos] at hβ ⊢
      dsimp [I, J, literalMonoI, literalMonoJ]
      simp
  refine ⟨Fin 18, inferInstance, P, inferInstance, I, J, ΓNeg, ΓPos, ΓZero,
    hI_meas, hI_ind, hJ_meas, hcoupl, hpart_union, hpart_disj1, hpart_disj2, hmono_neg,
    hmono_pos, ?_⟩
  have hint_fn (f : Fin 18 → ℝ) : ∫ ω, f ω ∂P = (∑ ω : Fin 18, f ω) / 18 := by
    have hP_eq : P = uniformOn ((Finset.univ : Finset (Fin 18)) : Set (Fin 18)) := by
      simp [P]
    rw [hP_eq, Finset.integral_uniformOn_finset, Finset.card_univ, Fintype.card_fin]
    simp [smul_eq_mul, div_eq_inv_mul]
  have hpi0 : ∫ ω, (I false ω : ℝ) ∂P = 1 / 3 := by
    rw [hint_fn]
    have hcard : (∑ ω : Fin 18, I false ω) = 6 := by decide
    have hs : (∑ ω : Fin 18, (I false ω : ℝ)) = 6 := by exact_mod_cast hcard
    rw [hs]; norm_num
  have hpi1 : ∫ ω, (I true ω : ℝ) ∂P = 2 / 3 := by
    rw [hint_fn]
    have hcard : (∑ ω : Fin 18, I true ω) = 12 := by decide
    have hs : (∑ ω : Fin 18, (I true ω : ℝ)) = 12 := by exact_mod_cast hcard
    rw [hs]; norm_num
  have hprod : ∫ ω, (I false ω : ℝ) * (I true ω : ℝ) ∂P = 1 / 9 := by
    rw [hint_fn]
    have hcard : (∑ ω : Fin 18, I false ω * I true ω) = 2 := by decide
    have hs : (∑ ω : Fin 18, (I false ω : ℝ) * (I true ω : ℝ)) = 2 := by exact_mod_cast hcard
    rw [hs]; norm_num
  have hlam : (∑ α : Bool, ∫ ω, (I α ω : ℝ) ∂P) = 1 := by
    rw [Fintype.sum_bool, hpi0, hpi1]; norm_num
  have hcov01 : cov[fun ω ↦ (I false ω : ℝ), fun ω ↦ (I true ω : ℝ); P] = -(1 / 9 : ℝ) := by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    change (∫ ω, (I false ω : ℝ) * (I true ω : ℝ) ∂P) -
      (∫ ω, (I false ω : ℝ) ∂P) * (∫ ω, (I true ω : ℝ) ∂P) = _
    rw [hprod, hpi0, hpi1]; norm_num
  have hcov10 : cov[fun ω ↦ (I true ω : ℝ), fun ω ↦ (I false ω : ℝ); P] = -(1 / 9 : ℝ) := by
    rw [covariance_comm]; exact hcov01
  have hrhs_eq :
      let π : Bool → ℝ := fun α ↦ ∫ ω, (I α ω : ℝ) ∂P
      let lam : ℝ := ∑ α, π α
      ((1 - Real.exp (-lam)) / lam) *
        (∑ α, π α ^ 2 +
          ∑ α, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
          ∑ α, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
          ∑ α, ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) =
        (1 - Real.exp (-1)) * (5 / 9 : ℝ) := by
    dsimp only
    rw [hlam, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [ΓNeg, ΓPos, ΓZero, ite_true, ite_false, Bool.false_eq_true, Finset.sum_empty,
      Finset.sum_singleton, hpi0, hpi1, hcov01, hcov10]
    norm_num
  have hW1_card : (Finset.univ.filter (fun ω : Fin 18 ↦ ∑ α : Bool, I α ω = 1)).card = 14 := by
    decide
  have hW1 : (P.map fun ω ↦ ∑ α, I α ω).real {1} = 7 / 9 := by
    have hP_eq : P = uniformOn ((Finset.univ : Finset (Fin 18)) : Set (Fin 18)) := by
      simp [P]
    rw [hP_eq, Finset.measureReal_map_uniformOn_finset_apply _ _ (measurableSet_singleton 1)]
    simp only [Set.mem_singleton_iff]
    rw [hW1_card, Finset.card_univ, Fintype.card_fin]; norm_num
  have htv_ge : 7 / 9 - Real.exp (-1) ≤
      tvDist (P.map fun ω ↦ ∑ α, I α ω) (poissonMeasure 1) / 2 := by
    have hW_meas : Measurable (fun ω : Fin 18 ↦ ∑ α : Bool, I α ω) := .of_discrete
    have hW_prob : IsProbabilityMeasure (P.map fun ω ↦ ∑ α : Bool, I α ω) :=
      ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ]; simp⟩
    rw [tvDist_div_two_eq_iSup_abs_measureReal]
    have hbdd : BddAbove (Set.range fun A : Set ℕ ↦
        |(P.map fun ω ↦ ∑ α, I α ω).real A - (poissonMeasure 1).real A|) := by
      refine ⟨1, ?_⟩; rintro _ ⟨A, rfl⟩
      have h1 : 0 ≤ (P.map fun ω ↦ ∑ α, I α ω).real A ∧
          (P.map fun ω ↦ ∑ α, I α ω).real A ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
      have h2 : 0 ≤ (poissonMeasure 1).real A ∧ (poissonMeasure 1).real A ≤ 1 :=
        ⟨measureReal_nonneg, measureReal_le_one⟩
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hle := le_ciSup hbdd {1}
    change |(P.map fun ω ↦ ∑ α, I α ω).real {1} - (poissonMeasure 1).real {1}| ≤ _ at hle
    rw [hW1, poissonMeasure_real_singleton] at hle
    simp only [NNReal.coe_one, pow_one, mul_one, Nat.factorial_one, Nat.cast_one, div_one] at hle
    exact (le_abs_self _).trans hle
  change ¬ (tvDist (P.map fun ω ↦ ∑ α, I α ω)
      (poissonMeasure (∑ α : Bool, ∫ ω, (I α ω : ℝ) ∂P).toNNReal) / 2 ≤ _)
  rw [hrhs_eq, hlam, Real.toNNReal_one]
  linarith [Real.exp_neg_one_lt_half]

end LiteralMonoErratum

end Papers.arxiv_2608_00710
