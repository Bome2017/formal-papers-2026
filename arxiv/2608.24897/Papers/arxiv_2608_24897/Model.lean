module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano G. Sabiu, "Exact topology of
   conservative multiplicative cascades: An ultrametric transfer-operator genus",
   arXiv:2608.24897 (v1), https://arxiv.org/abs/2608.24897. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.MultiplicativeCascade
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Conservative Random-Permutation Multiplicative Cascade Model

Formalizes Section II.A of `arXiv:2608.24897v1` on top of the rooted-tree
product measure `ProbabilityTheory.treeProductMeasure` and `ProbabilityTheory.cascadeWordWeight`
from `PaperLib.Probability.MultiplicativeCascade.Basic`:

1. **Conservative random-permutation split**: at each internal node of a tree with finite
   branching alphabet `β` (`n = Fintype.card β = b ^ d`), an independent uniform permutation
   `σ : Equiv.Perm β` assigns weights `p (σ b)` to the child branches, guaranteeing exact local
   mass conservation and total level-`j` mass `cascadeMass = 1` on every realization.
2. **Normalized cell density and log-density**: `cascadeDensity p j u ω = n ^ j * M_u(ω)` has
   deterministic spatial mean `1` and probabilistic expectation `1`; for positive weights,
   `cascadeDensity p j u ω = Real.exp (cascadeLogDensity p j u ω)`.
3. **Microcanonical sibling anticorrelation**: under a uniform random permutation of `n ≥ 2`
   weights, any two distinct siblings `a ≠ b` satisfy
   `cov[f ∘ w_a, f ∘ w_b] = -(1 / (n - 1)) * Var[f ∘ w_a]` and, for non-constant positive weights,
   `cov[log ∘ w_a, log ∘ w_b] / Var[log ∘ w_a] = -1 / (n - 1)` (`-1/3` for `n = 4`), contrasting
   with zero covariance in canonical (i.i.d.) cascades.

## Main declarations

- `Papers.arxiv_2608_24897.cascadePermWeight`,
  `Papers.arxiv_2608_24897.cascadePermMeasure`,
  `Papers.arxiv_2608_24897.uniformPermMeasure`: single-node permutation weight map, tree
  cascade probability measure, and uniform node permutation measure.
- `Papers.arxiv_2608_24897.cascadeDensity`,
  `Papers.arxiv_2608_24897.cascadeLogDensity`: normalized cell mass `ρ` and log-density `ln ρ`.
- `Papers.arxiv_2608_24897.cascadeMass_perm_eq_one`,
  `Papers.arxiv_2608_24897.spatialMean_cascadeDensity_eq_one`,
  `Papers.arxiv_2608_24897.integral_cascadeDensity_eq_one`: exact local and global mass
  conservation.
- `Papers.arxiv_2608_24897.integral_uniformPermMeasure_eval`,
  `Papers.arxiv_2608_24897.integral_uniformPermMeasure_pair`: exact marginal and
  without-replacement pair expectation laws over `Equiv.Perm β`.
- `Papers.arxiv_2608_24897.covariance_perm_pair`,
  `Papers.arxiv_2608_24897.covariance_log_perm_div_variance`: microcanonical sibling
  covariance ratio `-1 / (n - 1)` and `-1 / 3` specialization for `n = 4`.

## Source correspondence

- `paper1_letter.tex` (, lines 152–173):
  - Conservative cascade construction and local mass conservation (`cascadePermWeight`,
    `cascadePermMeasure`, `cascadeMass_perm_eq_one`, `cascadeDensity`,
    `spatialMean_cascadeDensity_eq_one`).
  - Microcanonical log-weight covariance ratio `-1/(n-1)` (`covariance_perm_pair`,
    `covariance_log_perm_div_variance`, `covariance_log_perm_div_variance_four`) and canonical
    independence contrast (`covariance_canonical_indep_eq_zero`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_24897

noncomputable section

open PaperLib
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

section Definitions

/-- Uniform probability measure on permutations `Equiv.Perm β`. -/
def uniformPermMeasure (β : Type*) [MeasurableSpace (Equiv.Perm β)] :
    Measure (Equiv.Perm β) :=
  ProbabilityTheory.uniformOn Set.univ

lemma uniformPermMeasure_def (β : Type*) [MeasurableSpace (Equiv.Perm β)] :
    uniformPermMeasure β = ProbabilityTheory.uniformOn Set.univ := rfl

/-- `uniformPermMeasure β` is a probability measure for any finite nonempty `β`. -/
instance instIsProbabilityMeasureUniformPermMeasure (β : Type*) [Finite β]
    [MeasurableSpace (Equiv.Perm β)] :
    IsProbabilityMeasure (uniformPermMeasure β) := by
  rw [uniformPermMeasure_def]
  infer_instance

/-- Tree product probability measure on `List β → Equiv.Perm β` for an independent
random-permutation cascade with branching alphabet `β`. -/
def cascadePermMeasure (β : Type*) [MeasurableSpace (Equiv.Perm β)] :
    Measure (List β → Equiv.Perm β) :=
  ProbabilityTheory.treeProductMeasure β (uniformPermMeasure β)

lemma cascadePermMeasure_def (β : Type*) [MeasurableSpace (Equiv.Perm β)] :
    cascadePermMeasure β = ProbabilityTheory.treeProductMeasure β (uniformPermMeasure β) := rfl

/-- `cascadePermMeasure β` is a probability measure for any finite nonempty `β`. -/
instance instIsProbabilityMeasureCascadePermMeasure (β : Type*) [Finite β]
    [MeasurableSpace (Equiv.Perm β)] :
    IsProbabilityMeasure (cascadePermMeasure β) := by
  rw [cascadePermMeasure_def]
  infer_instance

/-- Single-node conservative weight assigned to child `b : β` under node permutation
`σ : Equiv.Perm β`. -/
def cascadePermWeight {β : Type*} (p : β → ℝ) (b : β) (σ : Equiv.Perm β) : ℝ :=
  p (σ b)

lemma cascadePermWeight_def {β : Type*} (p : β → ℝ) (b : β) (σ : Equiv.Perm β) :
    cascadePermWeight p b σ = p (σ b) := rfl

@[simp]
lemma cascadePermWeight_apply {β : Type*} (p : β → ℝ) (b : β) (σ : Equiv.Perm β) :
    cascadePermWeight p b σ = p (σ b) := rfl

/-- Normalized level-`j` cell density `ρ = n ^ j * M_u(ω)` (unit mean) along word
`u : Fin j → β` in realization `ω : List β → Equiv.Perm β`. -/
def cascadeDensity {β : Type*} [Fintype β] (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    (ω : List β → Equiv.Perm β) : ℝ :=
  (Fintype.card β : ℝ) ^ j *
    ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω

lemma cascadeDensity_def {β : Type*} [Fintype β] (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    (ω : List β → Equiv.Perm β) :
    cascadeDensity p j u ω =
      (Fintype.card β : ℝ) ^ j *
        ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω := rfl

/-- Level-`j` log-density `ln ρ = ∑_{k=1}^j ln(n * w_k)` along word `u : Fin j → β` in
realization `ω : List β → Equiv.Perm β` (when weights are strictly positive). -/
def cascadeLogDensity {β : Type*} [Fintype β] (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    (ω : List β → Equiv.Perm β) : ℝ :=
  ∑ r : Fin j, Real.log ((Fintype.card β : ℝ) *
    cascadePermWeight p (u r) (ω (List.ofFn (fun k : Fin r.1 ↦ u ⟨k.1, k.2.trans r.2⟩))))

lemma cascadeLogDensity_def {β : Type*} [Fintype β] (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    (ω : List β → Equiv.Perm β) :
    cascadeLogDensity p j u ω =
      ∑ r : Fin j, Real.log ((Fintype.card β : ℝ) *
        cascadePermWeight p (u r)
          (ω (List.ofFn (fun k : Fin r.1 ↦ u ⟨k.1, k.2.trans r.2⟩)))) := rfl

end Definitions

section MassConservation

variable {β : Type*} [Fintype β]

lemma sum_cascadePermWeight_eq_one {p : β → ℝ} (hp : ∑ b : β, p b = 1) (σ : Equiv.Perm β) :
    ∑ b : β, cascadePermWeight p b σ = 1 := by
  simp_rw [cascadePermWeight_apply]
  exact (Equiv.sum_comp σ p).trans hp

/-- Exact local and global mass conservation: at every depth `j` and on every realization `ω`,
the total level-`j` cascade mass `cascadeMass` equals `1`. -/
theorem cascadeMass_perm_eq_one {p : β → ℝ} (hp : ∑ b : β, p b = 1) (j : ℕ)
    (ω : List β → Equiv.Perm β) :
    ProbabilityTheory.cascadeMass (cascadePermWeight p) j ω = 1 := by
  induction j generalizing ω with
  | zero => simp
  | succ j ih =>
    rw [ProbabilityTheory.cascadeMass_succ]
    simp_rw [ih, mul_one]
    exact sum_cascadePermWeight_eq_one hp (ω [])

/-- Nonnegativity of normalized cell density for nonnegative weights. -/
theorem cascadeDensity_nonneg {p : β → ℝ} (hp0 : ∀ b, 0 ≤ p b) (j : ℕ) (u : Fin j → β)
    (ω : List β → Equiv.Perm β) : 0 ≤ cascadeDensity p j u ω := by
  rw [cascadeDensity_def]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j)
    (ProbabilityTheory.cascadeWordWeight_nonneg (W := cascadePermWeight p)
      (fun b σ ↦ hp0 (σ b)) j u ω)

/-- Positivity of normalized cell density for strictly positive weights on nonempty `β`. -/
theorem cascadeDensity_pos [Nonempty β] {p : β → ℝ} (hp0 : ∀ b, 0 < p b) (j : ℕ)
    (u : Fin j → β) (ω : List β → Equiv.Perm β) : 0 < cascadeDensity p j u ω := by
  rw [cascadeDensity_def, ProbabilityTheory.cascadeWordWeight_def]
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos (pow_pos hβ j) (Finset.prod_pos fun r _ ↦ hp0 _)

/-- Normalized cell density equals `exp` of the log-density sum when all weights are positive. -/
theorem cascadeDensity_eq_exp_cascadeLogDensity [Nonempty β] {p : β → ℝ} (hp0 : ∀ b, 0 < p b)
    (j : ℕ) (u : Fin j → β) (ω : List β → Equiv.Perm β) :
    cascadeDensity p j u ω = Real.exp (cascadeLogDensity p j u ω) := by
  rw [cascadeDensity_def, cascadeLogDensity_def, ProbabilityTheory.cascadeWordWeight_def,
    Real.exp_sum]
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hprod : ∏ r : Fin j, Real.exp (Real.log ((Fintype.card β : ℝ) *
      cascadePermWeight p (u r)
        (ω (List.ofFn (fun k : Fin r.1 ↦ u ⟨k.1, k.2.trans r.2⟩))))) =
      ∏ r : Fin j, (Fintype.card β : ℝ) *
        cascadePermWeight p (u r)
          (ω (List.ofFn (fun k : Fin r.1 ↦ u ⟨k.1, k.2.trans r.2⟩))) := by
    refine Finset.prod_congr rfl fun r _ ↦ Real.exp_log (mul_pos hβ (hp0 _))
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- At level `0`, `cascadeDensity` is identically `1`. -/
@[simp]
theorem cascadeDensity_zero (p : β → ℝ) (u : Fin 0 → β) (ω : List β → Equiv.Perm β) :
    cascadeDensity p 0 u ω = 1 := by
  simp [cascadeDensity_def]

/-- Top-down recursion for `cascadeDensity` from root split `u 0` and subtree shift. -/
theorem cascadeDensity_succ (p : β → ℝ) (j : ℕ) (u : Fin (j + 1) → β)
    (ω : List β → Equiv.Perm β) :
    cascadeDensity p (j + 1) u ω =
      (Fintype.card β : ℝ) * cascadePermWeight p (u 0) (ω []) *
        cascadeDensity p j (fun r ↦ u r.succ) (ProbabilityTheory.subtreeShift [u 0] ω) := by
  rw [cascadeDensity_def, cascadeDensity_def, ProbabilityTheory.cascadeWordWeight_succ, pow_succ']
  ring

/-- Top-down additive recursion for `cascadeLogDensity`. -/
theorem cascadeLogDensity_succ (p : β → ℝ) (j : ℕ) (u : Fin (j + 1) → β)
    (ω : List β → Equiv.Perm β) :
    cascadeLogDensity p (j + 1) u ω =
      Real.log ((Fintype.card β : ℝ) * cascadePermWeight p (u 0) (ω [])) +
        cascadeLogDensity p j (fun r ↦ u r.succ)
          (ProbabilityTheory.subtreeShift [u 0] ω) := by
  rw [cascadeLogDensity_def, Fin.sum_univ_succ, cascadeLogDensity_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ProbabilityTheory.subtreeShift_apply, List.singleton_append]
  have hlist : (List.ofFn fun k : Fin (r.succ).1 ↦ u ⟨k.1, k.2.trans (r.succ).2⟩) =
      u 0 :: List.ofFn fun k : Fin r.1 ↦ u (⟨k.1, k.2.trans r.2⟩ : Fin j).succ := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    cases i with
    | zero => simp only [List.getElem_ofFn, List.getElem_cons_zero]; rfl
    | succ m => simp only [List.getElem_ofFn, List.getElem_cons_succ]; rfl
  rw [hlist]

private lemma cascadeWordWeight_snoc {γ : Type*} (p : γ → ℝ) (j : ℕ) (u : Fin j → γ) (c : γ)
    (ω : List γ → Equiv.Perm γ) :
    ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) (j + 1) (Fin.snoc u c) ω =
      ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω *
        cascadePermWeight p c (ω (List.ofFn u)) := by
  rw [ProbabilityTheory.cascadeWordWeight_def, Fin.prod_univ_castSucc,
    ProbabilityTheory.cascadeWordWeight_def]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fin.snoc_castSucc]
    congr 2
    refine List.ext_getElem (by simp only [List.length_ofFn, Fin.val_castSucc]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hlt : i < j := lt_trans (by simpa only [List.length_ofFn] using hi₂) r.2
    have heq : (⟨i, lt_trans (by simpa only [List.length_ofFn] using hi₁) r.castSucc.2⟩ :
        Fin (j + 1)) = (⟨i, hlt⟩ : Fin j).castSucc := rfl
    rw [heq, Fin.snoc_castSucc]
  · rw [Fin.snoc_last]
    congr 2
    refine List.ext_getElem (by simp only [List.length_ofFn, Fin.val_last]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hlt : i < j := by simpa only [List.length_ofFn] using hi₂
    have heq : (⟨i, lt_trans (by simpa only [List.length_ofFn] using hi₁) (Fin.last j).2⟩ :
        Fin (j + 1)) = (⟨i, hlt⟩ : Fin j).castSucc := rfl
    rw [heq, Fin.snoc_castSucc]

/-- Exact local mass conservation at every internal node `u`: the sum of the masses of all child
cells `Fin.snoc u c` (`c : β`) equals the mass of the parent cell `u` on every realization `ω`. -/
theorem sum_children_cascadeWordWeight_eq {p : β → ℝ} (hp : ∑ b : β, p b = 1) (j : ℕ)
    (u : Fin j → β) (ω : List β → Equiv.Perm β) :
    ∑ c : β,
      ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) (j + 1) (Fin.snoc u c) ω =
      ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω := by
  simp_rw [cascadeWordWeight_snoc, ← Finset.mul_sum,
    sum_cascadePermWeight_eq_one hp (ω (List.ofFn u)), mul_one]

/-- Bottom-up parent-to-child recursion for normalized density `cascadeDensity` along
`Fin.snoc u c`. -/
theorem cascadeDensity_snoc (p : β → ℝ) (j : ℕ) (u : Fin j → β) (c : β)
    (ω : List β → Equiv.Perm β) :
    cascadeDensity p (j + 1) (Fin.snoc u c) ω =
      cascadeDensity p j u ω *
        ((Fintype.card β : ℝ) * cascadePermWeight p c (ω (List.ofFn u))) := by
  rw [cascadeDensity_def, cascadeDensity_def, cascadeWordWeight_snoc, pow_succ]
  ring

/-- Bottom-up parent-to-child additive recursion for `cascadeLogDensity` along `Fin.snoc u c`. -/
theorem cascadeLogDensity_snoc (p : β → ℝ) (j : ℕ) (u : Fin j → β) (c : β)
    (ω : List β → Equiv.Perm β) :
    cascadeLogDensity p (j + 1) (Fin.snoc u c) ω =
      cascadeLogDensity p j u ω +
        Real.log ((Fintype.card β : ℝ) * cascadePermWeight p c (ω (List.ofFn u))) := by
  rw [cascadeLogDensity_def, Fin.sum_univ_castSucc, cascadeLogDensity_def]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.snoc_castSucc]
    congr 4
    refine List.ext_getElem (by simp only [List.length_ofFn, Fin.val_castSucc]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hlt : i < j := lt_trans (by simpa only [List.length_ofFn] using hi₂) r.2
    have heq : (⟨i, lt_trans (by simpa only [List.length_ofFn] using hi₁) r.castSucc.2⟩ :
        Fin (j + 1)) = (⟨i, hlt⟩ : Fin j).castSucc := rfl
    rw [heq, Fin.snoc_castSucc]
  · rw [Fin.snoc_last]
    congr 4
    refine List.ext_getElem (by simp only [List.length_ofFn, Fin.val_last]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hlt : i < j := by simpa only [List.length_ofFn] using hi₂
    have heq : (⟨i, lt_trans (by simpa only [List.length_ofFn] using hi₁) (Fin.last j).2⟩ :
        Fin (j + 1)) = (⟨i, hlt⟩ : Fin j).castSucc := rfl
    rw [heq, Fin.snoc_castSucc]

/-- Exact spatial unit mean of normalized density `ρ` on every realization `ω`. -/
theorem spatialMean_cascadeDensity_eq_one [Nonempty β] {p : β → ℝ} (hp : ∑ b : β, p b = 1)
    (j : ℕ) (ω : List β → Equiv.Perm β) :
    ((Fintype.card β : ℝ) ^ j)⁻¹ * ∑ u : Fin j → β, cascadeDensity p j u ω = 1 := by
  have hβ : (Fintype.card β : ℝ) ^ j ≠ 0 :=
    pow_ne_zero j (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp_rw [cascadeDensity_def, ← Finset.mul_sum]
  rw [← ProbabilityTheory.cascadeMass_def, cascadeMass_perm_eq_one hp j ω, mul_one,
    inv_mul_cancel₀ hβ]

/-- Measurability of `cascadeDensity p j u` under discrete measurable space on `Equiv.Perm β`. -/
@[fun_prop]
theorem measurable_cascadeDensity (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    Measurable (cascadeDensity p j u) := by
  unfold cascadeDensity
  exact (ProbabilityTheory.measurable_cascadeWordWeight
    (fun b ↦ measurable_of_finite (cascadePermWeight p b)) j u).const_mul _

/-- Measurability of `cascadeLogDensity p j u` under discrete measurable space on `Equiv.Perm β`. -/
@[fun_prop]
theorem measurable_cascadeLogDensity (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    Measurable (cascadeLogDensity p j u) := by
  unfold cascadeLogDensity
  refine Finset.measurable_sum _ fun r _ ↦ ?_
  exact Real.measurable_log.comp
    (((measurable_of_finite (cascadePermWeight p (u r))).const_mul _).comp
      (measurable_pi_apply _))

end MassConservation

section UniformPermExpectations

variable {β : Type*} [Fintype β]

private lemma card_perm_eval_eq [DecidableEq β] (a i j : β) :
    (Finset.univ.filter fun σ : Equiv.Perm β ↦ σ a = i).card =
      (Finset.univ.filter fun σ : Equiv.Perm β ↦ σ a = j).card := by
  refine Finset.card_bij (fun σ _ ↦ Equiv.swap i j * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, Equiv.Perm.coe_mul, Function.comp_apply,
      true_and] at hσ ⊢
    rw [hσ, Equiv.swap_apply_left]
  · intro σ₁ _ σ₂ _ h
    exact (Equiv.mulLeft (Equiv.swap i j)).injective h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨Equiv.swap i j * τ, ?_, ?_⟩
    · simp [hτ]
    · ext x
      simp

private lemma sum_perm_eval_eq [DecidableEq β] (a : β) (g : β → ℝ) :
    (Fintype.card β : ℝ) * ∑ σ : Equiv.Perm β, g (σ a) =
      (Fintype.card (Equiv.Perm β) : ℝ) * ∑ i : β, g i := by
  have hfib : ∑ σ : Equiv.Perm β, g (σ a) =
      ∑ i : β, ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm β ↦ σ a = i), g i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : Equiv.Perm β ↦ σ a) (fun _ _ ↦ Finset.mem_univ _) (fun σ ↦ g (σ a))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [(Finset.mem_filter.mp hσ).2]
  rcases isEmpty_or_nonempty β with hEmp | ⟨⟨i₀⟩⟩
  · simp [Fintype.card_eq_zero]
  · set c : ℕ := (Finset.univ.filter fun σ : Equiv.Perm β ↦ σ a = i₀).card
    have hc_eq : ∀ i : β, (Finset.univ.filter fun σ : Equiv.Perm β ↦ σ a = i).card = c :=
      fun i ↦ card_perm_eval_eq a i i₀
    have hcard_sum : Fintype.card β * c = Fintype.card (Equiv.Perm β) := by
      calc Fintype.card β * c = ∑ _i : β, c := by simp
        _ = ∑ i : β, (Finset.univ.filter fun σ : Equiv.Perm β ↦ σ a = i).card :=
          Finset.sum_congr rfl fun i _ ↦ (hc_eq i).symm
        _ = Fintype.card (Equiv.Perm β) := by
          rw [← Finset.card_univ]
          exact (Finset.card_eq_sum_card_fiberwise
            (f := fun σ : Equiv.Perm β ↦ σ a) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)).symm
    have hsum : ∑ σ : Equiv.Perm β, g (σ a) = (c : ℝ) * ∑ i : β, g i := by
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_const, hc_eq i, nsmul_eq_mul]
    rw [hsum, ← mul_assoc, ← Nat.cast_mul, hcard_sum]

private lemma card_perm_pair_eq [DecidableEq β] {a b : β} {i₁ i₂ j₁ j₂ : β}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    (Finset.univ.filter fun σ : Equiv.Perm β ↦ (σ a, σ b) = (i₁, i₂)).card =
      (Finset.univ.filter fun σ : Equiv.Perm β ↦ (σ a, σ b) = (j₁, j₂)).card := by
  let s : Equiv.Perm β := Equiv.swap i₁ j₁
  let τ : Equiv.Perm β := Equiv.swap (s i₂) j₂ * s
  have hs2_ne : s i₂ ≠ j₁ := by
    intro h
    apply hi
    exact (s.injective (h.trans (Equiv.swap_apply_left i₁ j₁).symm)).symm
  have hτ1 : τ i₁ = j₁ := by
    change Equiv.swap (s i₂) j₂ (s i₁) = j₁
    dsimp [s]
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hs2_ne.symm hj
  have hτ2 : τ i₂ = j₂ := by
    change Equiv.swap (s i₂) j₂ (s i₂) = j₂
    exact Equiv.swap_apply_left _ _
  refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, Prod.mk.injEq, Equiv.Perm.coe_mul,
      Function.comp_apply, true_and] at hσ ⊢
    exact ⟨by rw [hσ.1, hτ1], by rw [hσ.2, hτ2]⟩
  · intro σ₁ _ σ₂ _ h
    exact (Equiv.mulLeft τ).injective h
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, Prod.mk.injEq, true_and] at hρ
    refine ⟨τ⁻¹ * ρ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, Prod.mk.injEq, Equiv.Perm.coe_mul,
        Function.comp_apply, true_and]
      have h1 : τ⁻¹ j₁ = i₁ := by rw [← hτ1]; simp
      have h2 : τ⁻¹ j₂ = i₂ := by rw [← hτ2]; simp
      exact ⟨by rw [hρ.1, h1], by rw [hρ.2, h2]⟩
    · simp

private lemma sum_perm_pair_eq [DecidableEq β] {a b : β} (hab : a ≠ b) (h : β → β → ℝ) :
    ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1)) * ∑ σ : Equiv.Perm β, h (σ a) (σ b) =
      (Fintype.card (Equiv.Perm β) : ℝ) *
        ∑ i : β, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), h i j := by
  let offDiag : Finset (β × β) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun q : β × β ↦ q.1 ≠ q.2)
  have hmem : ∀ σ : Equiv.Perm β, (σ a, σ b) ∈ offDiag := fun σ ↦ by
    simp [offDiag, hab]
  have hfib : ∑ σ : Equiv.Perm β, h (σ a) (σ b) =
      ∑ q ∈ offDiag, ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm β ↦ (σ a, σ b) = q),
        h q.1 q.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := offDiag)
      (g := fun σ : Equiv.Perm β ↦ (σ a, σ b)) (fun σ _ ↦ hmem σ) (fun σ ↦ h (σ a) (σ b))]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.mp hσ).2
    rw [h1, h2]
  have hcard_off : offDiag.card = Fintype.card β * (Fintype.card β - 1) := by
    have hsplit : (Finset.univ ×ˢ Finset.univ : Finset (β × β)).card =
        offDiag.card +
          ((Finset.univ ×ˢ Finset.univ).filter (fun q : β × β ↦ q.1 = q.2)).card := by
      have h0 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ ×ˢ Finset.univ : Finset (β × β))) (fun q : β × β ↦ q.1 ≠ q.2)
      simpa [offDiag, not_not] using h0.symm
    have hdiag : ((Finset.univ ×ˢ Finset.univ).filter (fun q : β × β ↦ q.1 = q.2)).card =
        Fintype.card β := by
      refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
      · intro q _; exact Finset.mem_univ _
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq₁ hq₂
        exact Prod.ext heq (hq₁.symm.trans (heq.trans hq₂))
      · intro x _
        exact ⟨(x, x), by simp, rfl⟩
    rw [Finset.card_product, Finset.card_univ, hdiag] at hsplit
    have hmul : Fintype.card β * Fintype.card β - Fintype.card β =
        Fintype.card β * (Fintype.card β - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  set c₂ : ℕ := (Finset.univ.filter fun σ : Equiv.Perm β ↦ (σ a, σ b) = (a, b)).card
  have hc₂_eq : ∀ q ∈ offDiag,
      (Finset.univ.filter fun σ : Equiv.Perm β ↦ (σ a, σ b) = q).card = c₂ := by
    intro q hq
    simp only [offDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    exact card_perm_pair_eq hq hab
  have hcard_tot : offDiag.card * c₂ = Fintype.card (Equiv.Perm β) := by
    calc offDiag.card * c₂ = ∑ _q ∈ offDiag, c₂ := by simp
      _ = ∑ q ∈ offDiag, (Finset.univ.filter fun σ : Equiv.Perm β ↦ (σ a, σ b) = q).card :=
        Finset.sum_congr rfl fun q hq ↦ (hc₂_eq q hq).symm
      _ = Fintype.card (Equiv.Perm β) := by
        rw [← Finset.card_univ]
        exact (Finset.card_eq_sum_card_fiberwise
          (f := fun σ : Equiv.Perm β ↦ (σ a, σ b)) (s := Finset.univ) (t := offDiag)
          (fun σ _ ↦ hmem σ)).symm
  have hsum : ∑ σ : Equiv.Perm β, h (σ a) (σ b) = (c₂ : ℝ) * ∑ q ∈ offDiag, h q.1 q.2 := by
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.sum_const, hc₂_eq q hq, nsmul_eq_mul]
  have hdouble : ∑ q ∈ offDiag, h q.1 q.2 =
      ∑ i : β, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), h i j := by
    have hoff_eq : offDiag = Finset.univ.filter (fun q : β × β ↦ q.1 ≠ q.2) := by
      ext q; simp [offDiag]
    rw [hoff_eq, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  have hpos_card : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨a⟩
  have hcast : (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1) = (offDiag.card : ℝ) := by
    rw [hcard_off, Nat.cast_mul, Nat.cast_sub hpos_card, Nat.cast_one]
  rw [hsum, ← hdouble, ← mul_assoc, hcast, ← Nat.cast_mul, hcard_tot]

private lemma integral_uniformPermMeasure_eq_avg [DecidableEq β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)]
    (F : Equiv.Perm β → ℝ) :
    ∫ σ : Equiv.Perm β, F σ ∂(uniformPermMeasure β) =
      (Fintype.card (Equiv.Perm β) : ℝ)⁻¹ * ∑ σ : Equiv.Perm β, F σ := by
  have hf : Integrable F (uniformPermMeasure β) := .of_finite
  rw [integral_fintype hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [uniformPermMeasure_def, Measure.real_def,
    ProbabilityTheory.uniformOn_univ, Measure.count_singleton',
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div, smul_eq_mul]
  exact measurableSet_singleton σ

/-- Exact marginal expectation of `g (σ a)` under `uniformPermMeasure β`. -/
theorem integral_uniformPermMeasure_eval (a : β) (g : β → ℝ) [Nonempty β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    ∫ σ : Equiv.Perm β, g (σ a) ∂(uniformPermMeasure β) =
      (Fintype.card β : ℝ)⁻¹ * ∑ i : β, g i := by
  classical
  rw [integral_uniformPermMeasure_eq_avg]
  have hperm : (Fintype.card (Equiv.Perm β) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := sum_perm_eval_eq a g
  field_simp [hperm, hβ] at h ⊢
  linarith

/-- Exact without-replacement pair expectation of `h (σ a) (σ b)` (`a ≠ b`) under
`uniformPermMeasure β`: equals the uniform average over all ordered distinct pairs `i ≠ j`
(equivalently `(∑_{i, j} h i j - ∑_i h i i) / (n (n - 1))`). -/
theorem integral_uniformPermMeasure_pair {a b : β} (hab : a ≠ b)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] (h : β → β → ℝ) :
    ∫ σ : Equiv.Perm β, h (σ a) (σ b) ∂(uniformPermMeasure β) =
      ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ *
        ((∑ i : β, ∑ j : β, h i j) - ∑ i : β, h i i) := by
  classical
  have : Nonempty β := ⟨a⟩
  rw [integral_uniformPermMeasure_eq_avg]
  have hcard : 2 ≤ Fintype.card β :=
    Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by positivity
  have hβ1 : (Fintype.card β : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hcard
    linarith
  have hperm : (Fintype.card (Equiv.Perm β) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hoff : ∑ i : β, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), h i j =
      (∑ i : β, ∑ j : β, h i j) - ∑ i : β, h i i := by
    have hsplit : ∀ i : β,
        (∑ j : β, h i j) = h i i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), h i j := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ h i j) (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
    ring
  have heq := sum_perm_pair_eq hab h
  rw [hoff] at heq
  field_simp [hperm, hβ, hβ1] at heq ⊢
  linarith

/-- Explicit filtered-sum version of `integral_uniformPermMeasure_pair` when `[DecidableEq β]`
is available. -/
theorem integral_uniformPermMeasure_pair_filter [DecidableEq β] {a b : β} (hab : a ≠ b)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] (h : β → β → ℝ) :
    ∫ σ : Equiv.Perm β, h (σ a) (σ b) ∂(uniformPermMeasure β) =
      ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ *
        ∑ i : β, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), h i j := by
  rw [integral_uniformPermMeasure_pair hab h]
  congr 1
  have hsplit : ∀ i : β,
      (∑ j : β, h i j) = h i i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), h i j := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ h i j) (Finset.mem_univ i)]
    congr 1
    refine Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  ring

/-- Marginal expectation of a single-level cascade weight `f (cascadePermWeight p a σ)`
equals the uniform average over `β`. -/
theorem integral_cascadePermWeight_comp (p : β → ℝ) (f : ℝ → ℝ) (a : β) [Nonempty β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    ∫ σ : Equiv.Perm β, f (cascadePermWeight p a σ) ∂(uniformPermMeasure β) =
      (Fintype.card β : ℝ)⁻¹ * ∑ i : β, f (p i) := by
  simpa only [cascadePermWeight_apply] using integral_uniformPermMeasure_eval a (fun i ↦ f (p i))

/-- Norm bound for `cascadeDensity` from the maximum absolute weight. -/
lemma norm_cascadeDensity_le (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    (ω : List β → Equiv.Perm β) :
    ‖cascadeDensity p j u ω‖ ≤ ((Fintype.card β : ℝ) * ∑ b : β, |p b|) ^ j := by
  rw [cascadeDensity_def, ProbabilityTheory.cascadeWordWeight_def, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) j), Finset.abs_prod, mul_pow]
  have hterm : ∀ r : Fin j, |cascadePermWeight p (u r)
      (ω (List.ofFn (fun k : Fin r.1 ↦ u ⟨k.1, k.2.trans r.2⟩)))| ≤ ∑ b : β, |p b| := by
    intro r
    rw [cascadePermWeight_apply]
    exact Finset.single_le_sum (f := fun b : β ↦ |p b|) (fun b _ ↦ abs_nonneg (p b))
      (Finset.mem_univ _)
  have hprod : (∏ r : Fin j, |cascadePermWeight p (u r)
      (ω (List.ofFn (fun k : Fin r.1 ↦ u ⟨k.1, k.2.trans r.2⟩)))|) ≤
      ∏ _r : Fin j, (∑ b : β, |p b|) := by
    gcongr with r
    exact hterm r
  have hmul := mul_le_mul_of_nonneg_left hprod (pow_nonneg (Nat.cast_nonneg (α := ℝ)
    (Fintype.card β)) j)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hmul

/-- `cascadeDensity p j u` is integrable under `cascadePermMeasure β`. -/
theorem integrable_cascadeDensity (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    Integrable (cascadeDensity p j u) (cascadePermMeasure β) :=
  Integrable.of_bound (measurable_cascadeDensity p j u).aestronglyMeasurable
    (((Fintype.card β : ℝ) * ∑ b : β, |p b|) ^ j)
    (ae_of_all _ (norm_cascadeDensity_le p j u))

private lemma integral_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f μ₁ μ₂) {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g μ₂) :
    ∫ ω, g (f ω) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  rw [← integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg), hf.map_eq]

/-- Mean-one property for single-level conservative weights and unit expectation of `cascadeDensity`
at any depth `j`. -/
theorem integral_cascadeDensity_eq_one {p : β → ℝ} (hp : ∑ b : β, p b = 1)
    (j : ℕ) (u : Fin j → β) [Nonempty β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    ∫ ω, cascadeDensity p j u ω ∂(cascadePermMeasure β) = 1 := by
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  induction j with
  | zero =>
    simp [cascadeDensity_zero]
  | succ j ih =>
    simp_rw [cascadeDensity_succ]
    let g₀ : Equiv.Perm β → ℝ := fun σ ↦ (Fintype.card β : ℝ) * cascadePermWeight p (u 0) σ
    let f₀ : (List β → Equiv.Perm β) → ℝ := cascadeDensity p j (fun r ↦ u r.succ)
    have hg₀ : Measurable g₀ :=
      (measurable_of_finite (cascadePermWeight p (u 0))).const_mul (Fintype.card β : ℝ)
    have hf₀ : Measurable f₀ := measurable_cascadeDensity p j (fun r ↦ u r.succ)
    let X : (List β → Equiv.Perm β) → ℝ := fun ω ↦ g₀ (ω [])
    let Y : (List β → Equiv.Perm β) → ℝ := fun ω ↦ f₀ (ProbabilityTheory.subtreeShift [u 0] ω)
    have hX_meas : Measurable X := hg₀.comp (measurable_pi_apply [])
    have hY_meas : Measurable Y := hf₀.comp (ProbabilityTheory.measurable_subtreeShift [u 0])
    have hInd : IndepFun X Y (cascadePermMeasure β) := by
      rw [cascadePermMeasure_def]
      exact ProbabilityTheory.indepFun_eval_nil_subtreeShift_singleton
        (uniformPermMeasure β) hg₀ hf₀ (u 0)
    rw [show (fun ω ↦ (Fintype.card β : ℝ) * cascadePermWeight p (u 0) (ω []) *
        cascadeDensity p j (fun r ↦ u r.succ) (ProbabilityTheory.subtreeShift [u 0] ω)) =
        fun ω ↦ X ω * Y ω from rfl,
      ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hInd
        hX_meas.aestronglyMeasurable hY_meas.aestronglyMeasurable]
    have hEX : ∫ ω, X ω ∂(cascadePermMeasure β) = 1 := by
      have hmp := ProbabilityTheory.measurePreserving_eval_treeProductMeasure β
        (uniformPermMeasure β) []
      have heq : ∫ ω, X ω ∂(cascadePermMeasure β) = ∫ σ, g₀ σ ∂(uniformPermMeasure β) := by
        rw [cascadePermMeasure_def]
        exact integral_comp_measurePreserving hmp hg₀.aestronglyMeasurable
      rw [heq]
      change ∫ σ, (Fintype.card β : ℝ) * p (σ (u 0)) ∂(uniformPermMeasure β) = 1
      rw [integral_const_mul, integral_uniformPermMeasure_eval (u 0) p, hp]
      field_simp [hβ]
    have hEY : ∫ ω, Y ω ∂(cascadePermMeasure β) = 1 := by
      have hmp := ProbabilityTheory.measurePreserving_subtreeShift (β := β)
        (uniformPermMeasure β) [u 0]
      have heq : ∫ ω, Y ω ∂(cascadePermMeasure β) = ∫ ω', f₀ ω' ∂(cascadePermMeasure β) := by
        rw [cascadePermMeasure_def]
        exact integral_comp_measurePreserving hmp hf₀.aestronglyMeasurable
      rw [heq]
      exact ih (fun r ↦ u r.succ)
    rw [hEX, hEY, mul_one]

end UniformPermExpectations

section MicrocanonicalCovariance

variable {β : Type*} [Fintype β]

/-- Microcanonical sibling covariance identity: under uniform permutation of `n = Fintype.card β`
weights, any two distinct siblings `a ≠ b` and any observable `f : ℝ → ℝ` satisfy
`cov[f (p (σ a)), f (p (σ b))] = -(n - 1)⁻¹ * Var[f (p (σ a))]`. -/
theorem covariance_perm_pair {a b : β} (hab : a ≠ b)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)]
    (p : β → ℝ) (f : ℝ → ℝ) :
    cov[fun σ : Equiv.Perm β ↦ f (cascadePermWeight p a σ),
        fun σ : Equiv.Perm β ↦ f (cascadePermWeight p b σ); uniformPermMeasure β] =
      -((Fintype.card β : ℝ) - 1)⁻¹ *
        Var[fun σ : Equiv.Perm β ↦ f (cascadePermWeight p a σ); uniformPermMeasure β] := by
  have : Nonempty β := ⟨a⟩
  let μ := uniformPermMeasure β
  let X : Equiv.Perm β → ℝ := fun σ ↦ f (cascadePermWeight p a σ)
  let Y : Equiv.Perm β → ℝ := fun σ ↦ f (cascadePermWeight p b σ)
  have hX2 : MemLp X 2 μ := .of_discrete
  have hY2 : MemLp Y 2 μ := .of_discrete
  rw [ProbabilityTheory.covariance_eq_sub hX2 hY2,
    ProbabilityTheory.variance_eq_sub hX2]
  have hEX : ∫ σ, X σ ∂μ = (Fintype.card β : ℝ)⁻¹ * ∑ i : β, f (p i) :=
    integral_cascadePermWeight_comp p f a
  have hEY : ∫ σ, Y σ ∂μ = (Fintype.card β : ℝ)⁻¹ * ∑ i : β, f (p i) :=
    integral_cascadePermWeight_comp p f b
  have hEX2 : ∫ σ, (X ^ 2) σ ∂μ = (Fintype.card β : ℝ)⁻¹ * ∑ i : β, f (p i) ^ 2 := by
    simpa [X, Pi.pow_apply] using integral_cascadePermWeight_comp p (fun x ↦ f x ^ 2) a
  have hEXY : ∫ σ, (X * Y) σ ∂μ =
      ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ *
        ((∑ i : β, ∑ j : β, f (p i) * f (p j)) - ∑ i : β, f (p i) * f (p i)) := by
    simpa [X, Y, Pi.mul_apply, cascadePermWeight_apply] using
      integral_uniformPermMeasure_pair hab (fun i j ↦ f (p i) * f (p j))
  have htot : (∑ i : β, ∑ j : β, f (p i) * f (p j)) = (∑ i : β, f (p i)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hdiag : (∑ i : β, f (p i) * f (p i)) = ∑ i : β, f (p i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (f (p i))).symm
  have hcard : 2 ≤ Fintype.card β := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by positivity
  have hβ1 : (Fintype.card β : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hcard
    linarith
  rw [hEX, hEY, hEX2, hEXY, htot, hdiag]
  field_simp [hβ, hβ1]
  ring

/-- Strict positivity of single-branch observable variance whenever `f ∘ p` is non-constant. -/
theorem variance_perm_pos {γ : Type*} [Finite γ] {a : γ} {p : γ → ℝ} {f : ℝ → ℝ}
    (hnc : ∃ i j : γ, f (p i) ≠ f (p j)) [MeasurableSpace (Equiv.Perm γ)]
    [MeasurableSingletonClass (Equiv.Perm γ)] :
    0 < Var[fun σ : Equiv.Perm γ ↦ f (cascadePermWeight p a σ); uniformPermMeasure γ] := by
  classical
  cases nonempty_fintype γ
  rcases hnc with ⟨i₀, j₀, hij⟩
  have : Nonempty γ := ⟨a⟩
  let μ := uniformPermMeasure γ
  let X : Equiv.Perm γ → ℝ := fun σ ↦ f (cascadePermWeight p a σ)
  have hX2 : MemLp X 2 μ := .of_discrete
  rw [ProbabilityTheory.variance_eq_integral hX2.aemeasurable, integral_uniformPermMeasure_eq_avg]
  set m : ℝ := ∫ σ, X σ ∂μ
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm γ) := Nat.cast_pos.mpr Fintype.card_pos
  refine mul_pos (inv_pos.mpr hperm_pos) ?_
  obtain ⟨k₀, hk₀⟩ : ∃ k : γ, f (p k) ≠ m := by
    by_contra! hall
    exact hij ((hall i₀).trans (hall j₀).symm)
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : Equiv.Perm γ, σ a = k₀ := ⟨Equiv.swap a k₀, Equiv.swap_apply_left a k₀⟩
  refine Finset.sum_pos' (fun σ _ ↦ sq_nonneg (X σ - m)) ⟨σ₀, Finset.mem_univ σ₀, ?_⟩
  refine sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)
  change f (cascadePermWeight p a σ₀) ≠ m
  rwa [cascadePermWeight_apply, hσ₀]

/-- Microcanonical log-weight correlation signature: for strictly positive non-constant weights
`p : β → ℝ` (`∀ i, 0 < p i` and `∃ i j, p i ≠ p j`), distinct siblings `a ≠ b` satisfy
`cov[ln w_a, ln w_b] / Var[ln w_a] = -1 / (n - 1)`. -/
theorem covariance_log_perm_div_variance {a b : β} (hab : a ≠ b)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)]
    {p : β → ℝ} (hp : ∀ i, 0 < p i) (hnc : ∃ i j : β, p i ≠ p j) :
    cov[fun σ : Equiv.Perm β ↦ Real.log (cascadePermWeight p a σ),
        fun σ : Equiv.Perm β ↦ Real.log (cascadePermWeight p b σ);
        uniformPermMeasure β] /
      Var[fun σ : Equiv.Perm β ↦ Real.log (cascadePermWeight p a σ);
        uniformPermMeasure β] = -1 / ((Fintype.card β : ℝ) - 1) := by
  rcases hnc with ⟨i₀, j₀, hij⟩
  have hlog_nc : ∃ i j : β, Real.log (p i) ≠ Real.log (p j) :=
    ⟨i₀, j₀, fun heq ↦ hij (Real.log_injOn_pos (hp i₀) (hp j₀) heq)⟩
  have hvar : Var[fun σ : Equiv.Perm β ↦ Real.log (cascadePermWeight p a σ);
      uniformPermMeasure β] ≠ 0 :=
    (variance_perm_pos (a := a) hlog_nc).ne'
  rw [covariance_perm_pair hab p Real.log]
  field_simp [hvar]

/-- Two-dimensional binary specialization (`n = 4`): `cov[ln w_a, ln w_b] / Var[ln w_a] = -1 / 3`
for distinct siblings `a ≠ b` and strictly positive non-constant weights when
`Fintype.card β = 4`. -/
theorem covariance_log_perm_div_variance_four {a b : β} (hab : a ≠ b)
    (hcard : Fintype.card β = 4)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)]
    {p : β → ℝ} (hp : ∀ i, 0 < p i) (hnc : ∃ i j : β, p i ≠ p j) :
    cov[fun σ : Equiv.Perm β ↦ Real.log (cascadePermWeight p a σ),
        fun σ : Equiv.Perm β ↦ Real.log (cascadePermWeight p b σ);
        uniformPermMeasure β] /
      Var[fun σ : Equiv.Perm β ↦ Real.log (cascadePermWeight p a σ);
        uniformPermMeasure β] = -1 / 3 := by
  have h := covariance_log_perm_div_variance hab hp hnc
  rw [hcard] at h
  norm_num at h
  exact h.trans (by norm_num)

end MicrocanonicalCovariance

/-- Contrast with the canonical (i.i.d.) Mandelbrot cascade: independent positive sibling weights
bounded in `[c₁, c₂]` (`0 < c₁`) on a finite-measure space have zero log-weight covariance. -/
theorem covariance_canonical_indep_eq_zero {β Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : β → Ω → ℝ} {a b : β} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (ha_meas : Measurable (W a)) (hb_meas : Measurable (W b))
    (ha_bdd : ∀ ω, c₁ ≤ W a ω ∧ W a ω ≤ c₂)
    (hb_bdd : ∀ ω, c₁ ≤ W b ω ∧ W b ω ≤ c₂)
    (hind : IndepFun (W a) (W b) μ) :
    cov[fun ω ↦ Real.log (W a ω), fun ω ↦ Real.log (W b ω); μ] = 0 := by
  have hind_log : IndepFun (fun ω ↦ Real.log (W a ω)) (fun ω ↦ Real.log (W b ω)) μ :=
    hind.comp Real.measurable_log Real.measurable_log
  let M : ℝ := max |Real.log c₁| |Real.log c₂|
  have hbound : ∀ {f : Ω → ℝ}, (∀ ω, c₁ ≤ f ω ∧ f ω ≤ c₂) → ∀ ω, ‖Real.log (f ω)‖ ≤ M := by
    intro f hf ω
    have hpos : 0 < f ω := lt_of_lt_of_le hc₁ (hf ω).1
    have hlo : Real.log c₁ ≤ Real.log (f ω) := Real.log_le_log hc₁ (hf ω).1
    have hhi : Real.log (f ω) ≤ Real.log c₂ := Real.log_le_log hpos (hf ω).2
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log c₁), le_max_left |Real.log c₁| |Real.log c₂|]
    · linarith [le_abs_self (Real.log c₂), le_max_right |Real.log c₁| |Real.log c₂|]
  have ha : MemLp (fun ω ↦ Real.log (W a ω)) 2 μ :=
    MemLp.of_bound (Real.measurable_log.comp ha_meas).aestronglyMeasurable M
      (ae_of_all μ (hbound ha_bdd))
  have hb : MemLp (fun ω ↦ Real.log (W b ω)) 2 μ :=
    MemLp.of_bound (Real.measurable_log.comp hb_meas).aestronglyMeasurable M
      (ae_of_all μ (hbound hb_bdd))
  exact hind_log.covariance_eq_zero ha hb

end

end Papers.arxiv_2608_24897

end
