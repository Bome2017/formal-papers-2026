module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00201.AsymptoticConsistency

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# R1 Item-Pool Operational Realization, Spanning Equivalences, and Conditions B.1--B.9

This module builds on `Papers.«arxiv-2608.00201».AsymptoticConsistency` to formalize spanning
characterizations of `AssDimension`, operational item-pool no-reuse realization under `AssR1`,
regularity Conditions B.1--B.9, and Lemma B.2 verifying Conditions B.1--B.9 for the
multidimensional two-parameter logistic (M2PL) model paired with weighted A-optimality.

## Main declarations

- **Spanning equivalences and operational pool**:
  `Papers.«arxiv-2608.00201».assDimension_iff_finrank`,
  `Papers.«arxiv-2608.00201».assDimension_iff_posDef_sum_vecMulVec`,
  `Papers.«arxiv-2608.00201».assDimension_iff_posDef_sum_m2plItemInfo`,
  `Papers.«arxiv-2608.00201».exists_injective_operationalItems_of_r1`.
- **Real-supported M2PL density and Conditions B.1--B.9**:
`Papers.«arxiv-2608.00201».m2plRealDensity`,
  `Papers.«arxiv-2608.00201».m2plScalarDensity`, `Papers.«arxiv-2608.00201».m2plBernoulliMeasure`,
  `Papers.«arxiv-2608.00201».CondB1` through `Papers.«arxiv-2608.00201».CondB9`,
  `Papers.«arxiv-2608.00201».lemma2_conditions_satisfied`.

## Source correspondence

From `main.tex` (`arXiv:2608.00201`):
- `\label{e:r1}`: `Papers.«arxiv-2608.00201».exists_injective_operationalItems_of_r1`.
- `\label{ass:dimension}`: `Papers.«arxiv-2608.00201».assDimension_iff_finrank`,
  `Papers.«arxiv-2608.00201».assDimension_iff_posDef_sum_vecMulVec`,
  `Papers.«arxiv-2608.00201».assDimension_iff_posDef_sum_m2plItemInfo`.
- `\label{c:c1}`--`\label{c:c7b}`, `\label{lemma:lemma2}`:
`Papers.«arxiv-2608.00201».CondB1`--`CondB9`
  and `Papers.«arxiv-2608.00201».lemma2_conditions_satisfied`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators Gradient InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00201

open ProbabilityTheory

/-! ### 1. Spanning Equivalences and Operational Pool Realization -/

section AssumptionsAndPool

/-- Dimension characterization of `AssDimension`: `span (range α) = ⊤` iff its `finrank` equals
`d_I + d_N`. -/
theorem assDimension_iff_finrank {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    AssDimension α ↔ Module.finrank ℝ (Submodule.span ℝ (Set.range α)) = d_I + d_N := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) = d_I + d_N := by simp
  rw [assDimension_iff, ← hfin]
  exact ⟨fun h ↦ by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

private theorem sum_weighted_vecMulVec_posDef_iff_span {ι : Type*} [Finite ι] {M : ℕ}
    (α : Fin M → EuclideanSpace ℝ ι) {w : Fin M → ℝ} (hw : ∀ a, 0 < w a) :
    (∑ a : Fin M, w a • Matrix.vecMulVec (α a).ofLp (α a).ofLp).PosDef ↔
      Submodule.span ℝ (Set.range α) = ⊤ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  set S : Matrix ι ι ℝ := ∑ a : Fin M, w a • Matrix.vecMulVec (α a).ofLp (α a).ofLp
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.conjTranspose_smul, star_trivial]
    congr 1; ext i k; simp [Matrix.vecMulVec_apply, mul_comm]
  have hS_quad : ∀ v : EuclideanSpace ℝ ι,
      v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) = ∑ a : Fin M, w a * ⟪α a, v⟫_ℝ ^ 2 := fun v ↦ by
    simp only [S, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdot : v.ofLp ⬝ᵥ (Matrix.vecMulVec (α a).ofLp (α a).ofLp *ᵥ v.ofLp) =
        ⟪α a, v⟫_ℝ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.mul_sum, Finset.sum_mul,
        pow_two]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdot]
  have horth : (∀ v : EuclideanSpace ℝ ι, (∀ a : Fin M, ⟪α a, v⟫_ℝ = 0) → v = 0) ↔
      Submodule.span ℝ (Set.range α) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    refine ⟨fun h v hv ↦ h v fun a ↦
        (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨a, rfl⟩),
      fun h v hv ↦ h v ?_⟩
    rw [Submodule.mem_orthogonal]; rintro _ hz
    refine Submodule.span_induction ?_ (inner_zero_left v)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hz
    rintro _ ⟨a, rfl⟩; exact hv a
  rw [← horth, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_, fun h ↦ ⟨hS_herm, fun {u} hu ↦ ?_⟩⟩
  · by_contra hv0
    have hgt := hpos (fun h0 ↦ hv0 (WithLp.ofLp_injective 2 h0))
    simp only [star_trivial, hS_quad] at hgt
    have hz : ∑ a : Fin M, w a * ⟪α a, v⟫_ℝ ^ 2 = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [hv a]
    linarith
  · set v : EuclideanSpace ℝ ι := WithLp.toLp 2 u
    obtain ⟨a₀, ha₀⟩ : ∃ a : Fin M, ⟪α a, v⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (congrArg WithLp.ofLp (h v hall))
    have hle := Finset.single_le_sum (f := fun a ↦ w a * ⟪α a, v⟫_ℝ ^ 2)
      (fun a _ ↦ mul_nonneg (hw a).le (sq_nonneg _)) (Finset.mem_univ a₀)
    simpa only [star_trivial, hS_quad] using lt_of_lt_of_le
      (mul_pos (hw a₀) (sq_pos_of_ne_zero ha₀)) hle

/-- `AssDimension α` holds iff the unweighted sum `∑ a, α a (α a)ᵀ` is positive definite. -/
theorem assDimension_iff_posDef_sum_vecMulVec {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    AssDimension α ↔ (∑ a : Fin M, Matrix.vecMulVec (α a).ofLp (α a).ofLp).PosDef := by
  simpa only [one_smul, assDimension_iff] using
    (sum_weighted_vecMulVec_posDef_iff_span α (w := fun _ ↦ (1 : ℝ)) fun _ ↦ one_pos).symm

/-- `AssDimension α` holds iff the type-summed Fisher information `∑ a, m2plItemInfo α b a θ` is
positive definite at any (equivalently every) ability parameter `θ`. -/
theorem assDimension_iff_posDef_sum_m2plItemInfo {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    AssDimension α ↔ (∑ a : Fin M, m2plItemInfo α b a θ).PosDef := by
  have heq : ∑ a : Fin M, m2plItemInfo α b a θ =
      ∑ a : Fin M, m2plScalarFisher α b a θ • Matrix.vecMulVec (α a).ofLp (α a).ofLp :=
    Finset.sum_congr rfl fun a _ ↦ m2plItemInfo_def α b a θ
  rw [heq, assDimension_iff]
  exact (sum_weighted_vecMulVec_posDef_iff_span α fun a ↦ m2plScalarFisher_pos α b a θ).symm

/-- **Operational pool realization under R1 (`\eqref{e:r1}`)**: whenever `AssR1 M T J` holds, any
type sequence `seq : ℕ → Fin M` can be realized on `Finset.Icc 1 (T r)` by an injective map into
the operational item pool `Fin (J r / M) × Fin M` preserving item types in the second coordinate
(so each operational item is administered at most once). -/
theorem exists_injective_operationalItems_of_r1 {M : ℕ} {J T : ℕ → ℕ}
    (hr1 : AssR1 M J T) (r : ℕ) (seq : ℕ → Fin M) :
    ∃ op : ℕ → Fin (J r / M) × Fin M,
      Set.InjOn op (Finset.Icc 1 (T r)) ∧
      ∀ s ∈ Finset.Icc 1 (T r), (op s).2 = seq s := by
  classical
  rcases hr1 with ⟨hM_pos, hpool, _⟩
  obtain ⟨hJr_pos, hdiv, hle⟩ := hpool r
  have hQ_pos : 0 < J r / M := Nat.div_pos (Nat.le_of_dvd hJr_pos hdiv) hM_pos
  let occ : ℕ → ℕ := fun s ↦ ((Finset.Ico 1 s).filter (fun i ↦ seq i = seq s)).card
  have hocc_lt : ∀ s ∈ Finset.Icc 1 (T r), occ s < J r / M := by
    intro s hs
    have hs_mem := Finset.mem_Icc.mp hs
    have hsub : insert s ((Finset.Ico 1 s).filter (fun i ↦ seq i = seq s)) ⊆
        Finset.Icc 1 (T r) := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi_f
      · exact hs
      · have hi_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hi_f).1
        exact Finset.mem_Icc.mpr ⟨hi_ico.1, hi_ico.2.le.trans hs_mem.2⟩
    have hnot : s ∉ (Finset.Ico 1 s).filter (fun i ↦ seq i = seq s) := by
      intro hmem
      exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2.ne rfl
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc] at hcard_le
    have h1 : occ s + 1 ≤ T r := by dsimp only [occ]; omega
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (h1.trans hle)
  refine ⟨fun s ↦ if hs : s ∈ Finset.Icc 1 (T r)
      then (⟨occ s, hocc_lt s hs⟩, seq s) else (⟨0, hQ_pos⟩, seq s), ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hs₁' : s₁ ∈ Finset.Icc 1 (T r) := hs₁
    have hs₂' : s₂ ∈ Finset.Icc 1 (T r) := hs₂
    simp only [hs₁', hs₂', ↓reduceDIte, Prod.mk.injEq] at heq
    rcases heq with ⟨hocc_fin, htype_eq⟩
    have hocc_eq : occ s₁ = occ s₂ := congrArg Fin.val hocc_fin
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hssub : (Finset.Ico 1 s₁).filter (fun i ↦ seq i = seq s₁) ⊂
          (Finset.Ico 1 s₂).filter (fun i ↦ seq i = seq s₂) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hs₁').1, hlt⟩,
            htype_eq⟩, fun hmem ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2.ne rfl⟩
        · intro i hi
          have hi' := Finset.mem_filter.mp hi
          have hi_ico := Finset.mem_Ico.mp hi'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi_ico.1, hi_ico.2.trans hlt⟩,
            hi'.2.trans htype_eq⟩
      exact (Finset.card_lt_card hssub).ne hocc_eq
    · have hssub : (Finset.Ico 1 s₂).filter (fun i ↦ seq i = seq s₂) ⊂
          (Finset.Ico 1 s₁).filter (fun i ↦ seq i = seq s₁) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hs₂').1, hlt⟩,
            htype_eq.symm⟩, fun hmem ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2.ne rfl⟩
        · intro i hi
          have hi' := Finset.mem_filter.mp hi
          have hi_ico := Finset.mem_Ico.mp hi'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi_ico.1, hi_ico.2.trans hlt⟩,
            hi'.2.trans htype_eq.symm⟩
      exact (Finset.card_lt_card hssub).ne hocc_eq.symm
  · intro s hs; simp only [hs, ↓reduceDIte]

end AssumptionsAndPool

/-! ### 2. Regularity Conditions B.1--B.9 and Lemma B.2 -/

section ConditionsB1toB9

section RealDensityModel

variable {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)

/-- Real-supported M2PL response density `f_{θ, j}(y)` supported on `{0, 1} ⊆ ℝ`. -/
def m2plRealDensity (θ : EuclideanSpace ℝ ι) (j : J) (y : ℝ) : ℝ :=
  if y = 1 then m2plProb α b j θ else if y = 0 then 1 - m2plProb α b j θ else 0

theorem m2plRealDensity_def (θ : EuclideanSpace ℝ ι) (j : J) (y : ℝ) :
    m2plRealDensity α b θ j y =
      if y = 1 then m2plProb α b j θ else if y = 0 then 1 - m2plProb α b j θ else 0 := rfl

@[simp, grind =]
theorem m2plRealDensity_one (θ : EuclideanSpace ℝ ι) (j : J) :
    m2plRealDensity α b θ j 1 = m2plProb α b j θ := by simp [m2plRealDensity_def]

@[simp, grind =]
theorem m2plRealDensity_zero (θ : EuclideanSpace ℝ ι) (j : J) :
    m2plRealDensity α b θ j 0 = 1 - m2plProb α b j θ := by simp [m2plRealDensity_def]

theorem m2plRealDensity_of_ne (θ : EuclideanSpace ℝ ι) (j : J) {y : ℝ} (hy1 : y ≠ 1)
    (hy0 : y ≠ 0) : m2plRealDensity α b θ j y = 0 := by simp [m2plRealDensity_def, hy1, hy0]

theorem m2plRealDensity_pos_iff (θ : EuclideanSpace ℝ ι) (j : J) (y : ℝ) :
    0 < m2plRealDensity α b θ j y ↔ y = 1 ∨ y = 0 := by
  by_cases hy1 : y = 1
  · subst hy1; simp [m2plProb_pos]
  · by_cases hy0 : y = 0
    · subst hy0; simp [m2plProb_lt_one]
    · simp [m2plRealDensity_of_ne α b θ j hy1 hy0, hy1, hy0]

/-- Single-index scalar M2PL density `h_j(ξ, y)` supported on `{0, 1} ⊆ ℝ`. -/
def m2plScalarDensity {M : ℕ} (b : Fin M → ℝ) (a : Fin M) (t y : ℝ) : ℝ :=
  if y = 1 then Real.sigmoid (t - b a) else if y = 0 then 1 - Real.sigmoid (t - b a) else 0

theorem m2plScalarDensity_def {M : ℕ} (b : Fin M → ℝ) (a : Fin M) (t y : ℝ) :
    m2plScalarDensity b a t y =
      if y = 1 then Real.sigmoid (t - b a) else if y = 0 then 1 - Real.sigmoid (t - b a) else 0 :=
  rfl

@[simp, grind =]
theorem m2plScalarDensity_one {M : ℕ} (b : Fin M → ℝ) (a : Fin M) (t : ℝ) :
    m2plScalarDensity b a t 1 = Real.sigmoid (t - b a) := by simp [m2plScalarDensity_def]

@[simp, grind =]
theorem m2plScalarDensity_zero {M : ℕ} (b : Fin M → ℝ) (a : Fin M) (t : ℝ) :
    m2plScalarDensity b a t 0 = 1 - Real.sigmoid (t - b a) := by simp [m2plScalarDensity_def]

/-- Bernoulli probability measure on `ℝ` corresponding to `m2plRealDensity α b θ j`. -/
def m2plBernoulliMeasure (θ : EuclideanSpace ℝ ι) (j : J) : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) 0
    ⟨m2plProb α b j θ, (m2plProb_pos α b j θ).le, (m2plProb_lt_one α b j θ).le⟩

theorem m2plBernoulliMeasure_def (θ : EuclideanSpace ℝ ι) (j : J) :
    m2plBernoulliMeasure α b θ j = bernoulliMeasure (1 : ℝ) 0
      ⟨m2plProb α b j θ, (m2plProb_pos α b j θ).le, (m2plProb_lt_one α b j θ).le⟩ := rfl

instance instIsProbabilityMeasure_m2plBernoulliMeasure (θ : EuclideanSpace ℝ ι) (j : J) :
    IsProbabilityMeasure (m2plBernoulliMeasure α b θ j) := by
  rw [m2plBernoulliMeasure_def]; infer_instance

theorem integral_m2plBernoulliMeasure (θ : EuclideanSpace ℝ ι) (j : J) (g : ℝ → ℝ) :
    ∫ y, g y ∂(m2plBernoulliMeasure α b θ j) =
      m2plProb α b j θ * g 1 + (1 - m2plProb α b j θ) * g 0 := by
  rw [m2plBernoulliMeasure_def, integral_bernoulliMeasure]; simp [smul_eq_mul]

end RealDensityModel

section ConditionPredicates

variable {d_I d_N M : ℕ}

/-- **Condition B.1 (`\label{c:c1}`)**: `Θ` is nonempty, compact, and convex with
`θ_star ∈ interior Θ`. -/
def CondB1 (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : Prop :=
  Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧ θ_star ∈ interior Θ

/-- **Condition B.2 (`\label{c:c2}`)**: common support, differentiability of score and Hessian
on the support, `L²`-integrable Lipschitz moduli `Ψ₁, Ψ₂`, and uniform second/operator moment
bounds under `θ_star`. -/
def CondB2 (f : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → Measure ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : Prop :=
  (∀ θ₁ θ₂ a, closure {y : ℝ | 0 < f θ₁ a y} = closure {y : ℝ | 0 < f θ₂ a y}) ∧
  (∀ a, ∀ y ∈ closure {y : ℝ | 0 < f θ_star a y},
    ∀ θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N),
    DifferentiableAt ℝ (fun v ↦ Real.log (f v a y)) θ ∧
    DifferentiableAt ℝ (fun v ↦ ∇ (fun w ↦ Real.log (f w a y)) v) θ) ∧
  ∃ Ψ₁ Ψ₂ : Fin M → ℝ → ℝ,
    (∀ a, ∃ C₁ : ℝ, ∀ θ ∈ Θ,
      Integrable (fun y ↦ Ψ₁ a y ^ 2) (μ θ a) ∧ ∫ y, Ψ₁ a y ^ 2 ∂(μ θ a) ≤ C₁) ∧
    (∀ a, ∃ C₂ : ℝ, ∀ θ ∈ Θ,
      Integrable (fun y ↦ Ψ₂ a y ^ 2) (μ θ a) ∧ ∫ y, Ψ₂ a y ^ 2 ∂(μ θ a) ≤ C₂) ∧
    (∀ a, ∀ y ∈ closure {y : ℝ | 0 < f θ_star a y}, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      ‖∇ (fun v ↦ Real.log (f v a y)) θ₁ - ∇ (fun v ↦ Real.log (f v a y)) θ₂‖ ≤
        Ψ₁ a y * ‖θ₁ - θ₂‖ ∧
      ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ Real.log (f w a y)) v) θ₁ -
        fderiv ℝ (fun v ↦ ∇ (fun w ↦ Real.log (f w a y)) v) θ₂‖ ≤ Ψ₂ a y * ‖θ₁ - θ₂‖) ∧
    (∀ a, ∃ M₁ : ℝ, ∀ θ ∈ Θ,
      Integrable (fun y ↦ ‖∇ (fun v ↦ Real.log (f v a y)) θ‖ ^ 2) (μ θ_star a) ∧
      ∫ y, ‖∇ (fun v ↦ Real.log (f v a y)) θ‖ ^ 2 ∂(μ θ_star a) ≤ M₁) ∧
    (∀ a, ∃ M₂ : ℝ, ∀ θ ∈ Θ,
      Integrable (fun y ↦ ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ Real.log (f w a y)) v) θ‖)
        (μ θ_star a) ∧
      ∫ y, ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ Real.log (f w a y)) v) θ‖ ∂(μ θ_star a) ≤ M₂)

/-- **Condition B.3 (`\label{c:c3}`)**: Fisher information Bartlett identities, continuous
differentiability of `I_a(θ)`, and positive definiteness of `∑ a, I_a(θ)` for all `θ ∈ Θ`. -/
def CondB3 (f : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → Measure ℝ)
    (info : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) →
      Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))) : Prop :=
  (∀ a θ i k,
    info a θ i k = ∫ y, ∇ (fun v ↦ Real.log (f v a y)) θ i *
      ∇ (fun v ↦ Real.log (f v a y)) θ k ∂(μ θ a) ∧
    info a θ i k = -∫ y, Matrix.toEuclideanLin.symm
      ((fderiv ℝ (fun v ↦ ∇ (fun w ↦ Real.log (f w a y)) v) θ).toLinearMap) i k ∂(μ θ a)) ∧
  (∀ a, Differentiable ℝ (info a) ∧ Continuous (fderiv ℝ (info a))) ∧
  ∀ θ ∈ Θ, (∑ a : Fin M, info a θ).PosDef

/-- **Condition B.4 (`\label{c:c4}`)**: uniform adaptive martingale law of large numbers over
`Θ` along `T r` with regular conditional law `μ θ_star (j s ω)` given `ℱ (s - 1)`. -/
def CondB4.{u} (f : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → Measure ℝ)
    (T : ℕ → ℕ) (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : Prop :=
  ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (j : ℕ → Ω → Fin M) (Y : ℕ → Ω → ℝ),
    (∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s)) →
    (∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (Y s)) →
    (∀ s, 1 ≤ s → ∀ g : ℝ → ℝ, Measurable g → (∃ B, ∀ y, |g y| ≤ B) →
      P[fun ω ↦ g (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, g y ∂(μ θ_star (j s ω))) →
    ∀ᵐ ω ∂P, Tendsto (fun r : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      |((T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r), Real.log (f θ.1 (j s ω) (Y s ω))) -
        ∑ a : Fin M, ((T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
          if j s ω = a then (1 : ℝ) else 0) * ∫ y, Real.log (f θ.1 a y) ∂(μ θ_star a)|))
      atTop (𝓝 0)

/-- **Condition B.5 (`\label{c:c5}`)**: convexity, `C²` smoothness on symmetric matrices,
Loewner monotonicity, bounded gradient condition number, and `λ_max` coercivity of `Φ`. -/
def CondB5 (Φ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ → ℝ) : Prop :=
  ConvexOn ℝ {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ | S.PosDef} Φ ∧
  ContinuousOn (fderiv ℝ fun X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
    Φ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ))
    {X | (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef} ∧
  ContinuousOn (fderiv ℝ (fderiv ℝ fun X :
      selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
      Φ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)))
    {X | (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef} ∧
  (∀ S₁ S₂, S₁.PosDef → S₂.PosDef → S₁ ≤ S₂ → Φ S₁ ≤ Φ S₂) ∧
  (∃ C_κ : ℝ, ∀ S : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ),
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef →
    ∃ G : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ, G.PosDef ∧
      (∀ H : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ),
        fderiv ℝ (fun X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
          Φ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)) S H =
          (G * (H : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)).trace) ∧
      TauCeti.conditionNumber G ≤ C_κ) ∧
  (∀ R : ℝ, ∃ B : ℝ, ∀ S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ,
    S.PosDef → B ≤ ‖S‖ → R ≤ Φ S)

/-- **Condition B.6 (`\label{c:c6a}`)**: single-index reparametrization `f_{θ, a}(y) =
h_a(⟨α_a, θ⟩, y)` with strictly positive scalar Fisher information at every `θ ∈ Θ`. -/
def CondB6 (f : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → Measure ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))) : Prop :=
  ∃ (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (h : Fin M → ℝ → ℝ → ℝ),
    (∀ θ a y, f θ a y = h a ⟪α a, θ⟫_ℝ y) ∧
    ∀ a, ∀ θ ∈ Θ, 0 < ∫ y, (deriv (fun t ↦ Real.log (h a t y)) ⟪α a, θ⟫_ℝ) ^ 2 ∂(μ θ a) ∧
      ∫ y, (deriv (fun t ↦ Real.log (h a t y)) ⟪α a, θ⟫_ℝ) ^ 2 ∂(μ θ a) =
        -∫ y, deriv (deriv (fun t ↦ Real.log (h a t y))) ⟪α a, θ⟫_ℝ ∂(μ θ a)

/-- **Condition B.7 (`\label{c:c7a}`)**: quadratic KL lower bound in the scalar linear predictor
`ξ_a = ⟨α_a, θ⟩` around `θ_star`. -/
def CondB7 (μ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → Measure ℝ)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (h : Fin M → ℝ → ℝ → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : Prop :=
  ∃ C_ξ : ℝ, 0 < C_ξ ∧ ∀ a, ∀ θ ∈ Θ,
    C_ξ * (⟪α a, θ_star⟫_ℝ - ⟪α a, θ⟫_ℝ) ^ 2 ≤
      ∫ y, Real.log (h a ⟪α a, θ_star⟫_ℝ y / h a ⟪α a, θ⟫_ℝ y) ∂(μ θ_star a)

/-- **Condition B.8 (`\label{c:c6b}`)**: for every subset `Q ⊆ Fin M`, the column span
`V_Q(θ) = ∑_{a ∈ Q} range(I_a(θ))` has dimension independent of `θ`, and `∑_{a ∈ Q} I_a(θ)` is
uniformly two-sided Loewner equivalent to the orthogonal projection onto `V_Q(θ)`. -/
def CondB8 (info : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) →
      Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))) : Prop :=
  (∀ Q : Finset (Fin M), ∀ θ₁ θ₂,
    Module.finrank ℝ (⨆ a ∈ Q, LinearMap.range (info a θ₁).toEuclideanLin :
      Submodule ℝ (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))) =
      Module.finrank ℝ (⨆ a ∈ Q, LinearMap.range (info a θ₂).toEuclideanLin :
        Submodule ℝ (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))) ∧
  ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
    ∀ Q : Finset (Fin M), ∀ θ ∈ Θ,
      c_lo • Matrix.toEuclideanLin.symm
          (((⨆ a ∈ Q, LinearMap.range (info a θ).toEuclideanLin :
            Submodule ℝ (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))).starProjection :
            EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))) ≤ ∑ a ∈ Q, info a θ ∧
        ∑ a ∈ Q, info a θ ≤
          c_hi • Matrix.toEuclideanLin.symm
            (((⨆ a ∈ Q, LinearMap.range (info a θ).toEuclideanLin :
              Submodule ℝ (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))).starProjection :
              EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) →ₗ[ℝ]
                EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))

/-- **Condition B.9 (`\label{c:c7b}`)**: uniform quadratic Fisher-information lower bound for the
mixture KL divergence across the probability simplex on `Fin M`. -/
def CondB9 (f : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → Fin M → Measure ℝ)
    (info : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) →
      Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : Prop :=
  ∃ C_KL : ℝ, 0 < C_KL ∧ ∀ π : Fin M → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 → ∀ θ ∈ Θ,
    C_KL * ∑ a : Fin M, π a * ((θ - θ_star).ofLp ⬝ᵥ (info a θ_star *ᵥ (θ - θ_star).ofLp)) ≤
      ∑ a : Fin M, π a * ∫ y, Real.log (f θ_star a y / f θ a y) ∂(μ θ_star a)

end ConditionPredicates

section LemmaB2Helpers

private lemma log_m2plRealDensity_eq_of_mem_pair {ι : Type*} [Fintype ι] {M : ℕ}
    (α : Fin M → EuclideanSpace ℝ ι) (b : Fin M → ℝ) (a : Fin M) {y : ℝ}
    (hy : y = 1 ∨ y = 0) :
    (fun v : EuclideanSpace ℝ ι ↦ Real.log (m2plRealDensity α b v a y)) =
      fun v ↦ m2plLogLik α b a v (decide (y = 1)) := by
  ext v
  rcases hy with rfl | rfl
  · simp [← log_m2plDensity_eq_m2plLogLik]
  · simp [← log_m2plDensity_eq_m2plLogLik]

private lemma m2plScalarFisher_hasFDerivAt {ι : Type*} [Fintype ι] {M : ℕ}
    (α : Fin M → EuclideanSpace ℝ ι) (b : Fin M → ℝ) (a : Fin M)
    (θ : EuclideanSpace ℝ ι) :
    let p := m2plProb α b a θ
    HasFDerivAt (fun x ↦ m2plScalarFisher α b a x)
      ((p * (1 - p) * (1 - 2 * p)) • innerSL ℝ (α a)) θ := by
  intro p
  have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ ⟪α a, v⟫_ℝ - b a)
      (innerSL ℝ (α a)) θ :=
    ((innerSL ℝ (α a)).hasFDerivAt.sub (hasFDerivAt_const (b a) θ)).congr_fderiv (by simp)
  have hsig : HasDerivAt (fun x : ℝ ↦ Real.sigmoid x * (1 - Real.sigmoid x))
      (p * (1 - p) * (1 - 2 * p)) (⟪α a, θ⟫_ℝ - b a) := by
    have h1 := Real.hasDerivAt_sigmoid (⟪α a, θ⟫_ℝ - b a)
    have h2 := h1.const_sub (1 : ℝ)
    exact (h1.mul h2).congr_deriv (by dsimp only [p, m2plProb_def]; ring)
  have hcomp := hsig.comp_hasFDerivAt θ hlin
  have hfun : (fun x ↦ Real.sigmoid (⟪α a, x⟫_ℝ - b a) *
      (1 - Real.sigmoid (⟪α a, x⟫_ℝ - b a))) = fun x ↦ m2plScalarFisher α b a x := rfl
  change HasFDerivAt (fun x ↦ Real.sigmoid (⟪α a, x⟫_ℝ - b a) *
      (1 - Real.sigmoid (⟪α a, x⟫_ℝ - b a))) _ θ at hcomp
  rw [hfun] at hcomp
  exact hcomp.congr_fderiv (by ext v; simp [smul_apply])

private lemma m2plItemInfo_differentiable_and_continuous_fderiv {ι : Type*} [Fintype ι] {M : ℕ}
    (α : Fin M → EuclideanSpace ℝ ι) (b : Fin M → ℝ) (a : Fin M) :
    Differentiable ℝ (m2plItemInfo α b a) ∧ Continuous (fderiv ℝ (m2plItemInfo α b a)) := by
  let V : Matrix ι ι ℝ := Matrix.vecMulVec (α a).ofLp (α a).ofLp
  let L : ℝ →L[ℝ] Matrix ι ι ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight V
  let T₀ : EuclideanSpace ℝ ι →L[ℝ] Matrix ι ι ℝ := L.comp (innerSL ℝ (α a))
  let c : EuclideanSpace ℝ ι → ℝ := fun θ ↦
    m2plProb α b a θ * (1 - m2plProb α b a θ) * (1 - 2 * m2plProb α b a θ)
  have hderiv : ∀ θ, HasFDerivAt (m2plItemInfo α b a) (c θ • T₀) θ := fun θ ↦ by
    have hL : HasFDerivAt L L (m2plScalarFisher α b a θ) := L.hasFDerivAt
    have hcomp := hL.comp θ (m2plScalarFisher_hasFDerivAt α b a θ)
    have hfun : (L ∘ fun x ↦ m2plScalarFisher α b a x) = m2plItemInfo α b a := by
      ext x i k
      simp [L, V, ContinuousLinearMap.smulRight_apply, Matrix.vecMulVec_apply]
    have hmap : L.comp ((c θ) • innerSL ℝ (α a)) = c θ • T₀ := by
      ext h i k; simp [T₀, L, c, ContinuousLinearMap.smulRight_apply]
    rw [hfun] at hcomp
    rwa [← hmap]
  refine ⟨fun θ ↦ (hderiv θ).differentiableAt, ?_⟩
  rw [show fderiv ℝ (m2plItemInfo α b a) = fun θ ↦ c θ • T₀ from
    funext fun θ ↦ (hderiv θ).fderiv]
  have hp_cont : Continuous (m2plProb α b a) := continuous_m2plProb α b a
  have hc_cont : Continuous c := by dsimp only [c]; fun_prop
  exact hc_cont.smul continuous_const

private lemma m2pl_condB2 {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    CondB2 (m2plRealDensity α b) (m2plBernoulliMeasure α b) Θ θ_star := by
  have hsupp_eq : ∀ θ a, closure {y : ℝ | 0 < m2plRealDensity α b θ a y} = {(1 : ℝ), 0} := by
    intro θ a
    have hset : {y : ℝ | 0 < m2plRealDensity α b θ a y} = {(1 : ℝ), 0} := by
      ext y; simp [m2plRealDensity_pos_iff]
    rw [hset, ({(1 : ℝ), 0} : Set ℝ).toFinite.isClosed.closure_eq]
  have hlog_eq : ∀ a, ∀ y ∈ closure {z : ℝ | 0 < m2plRealDensity α b θ_star a z},
      (fun v ↦ Real.log (m2plRealDensity α b v a y)) =
        fun v ↦ m2plLogLik α b a v (decide (y = 1)) := fun a y hy ↦ by
    rw [hsupp_eq] at hy
    exact log_m2plRealDensity_eq_of_mem_pair α b a (by simpa using hy)
  refine ⟨fun θ₁ θ₂ a ↦ by rw [hsupp_eq, hsupp_eq], fun a y hy θ ↦ ?_,
    fun a _ ↦ (1 / 4 : ℝ) * ‖α a‖ ^ 2, fun a _ ↦ (1 / 4 : ℝ) * ‖α a‖ ^ 3, ?_⟩
  · rw [hlog_eq a y hy]
    exact ⟨(m2plLogLik_hasGradientAt α b a θ (decide (y = 1))).differentiableAt,
      (m2plLogLik_hasFDerivAt_grad α b a θ (decide (y = 1))).differentiableAt⟩
  refine ⟨fun a ↦ ⟨((1 / 4 : ℝ) * ‖α a‖ ^ 2) ^ 2, fun θ _ ↦
      ⟨integrable_const _, by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]⟩⟩,
    fun a ↦ ⟨((1 / 4 : ℝ) * ‖α a‖ ^ 3) ^ 2, fun θ _ ↦
      ⟨integrable_const _, by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]⟩⟩,
    fun a y hy θ₁ _ θ₂ _ ↦ ?_, fun a ↦ ⟨‖α a‖ ^ 2, fun θ _ ↦ ?_⟩,
    fun a ↦ ⟨(1 / 4 : ℝ) * ‖α a‖ ^ 2, fun θ _ ↦ ?_⟩⟩
  · rw [hlog_eq a y hy]
    have hgrad_lip := norm_grad_m2plLogLik_sub_le α b a θ₁ θ₂ (decide (y = 1))
    have hf1 : fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b a w (decide (y = 1))) v) θ₁ =
        -(Matrix.toEuclideanCLM (𝕜 := ℝ) (m2plItemInfo α b a θ₁)) :=
      (m2plLogLik_hasFDerivAt_grad α b a θ₁ (decide (y = 1))).fderiv
    have hf2 : fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b a w (decide (y = 1))) v) θ₂ =
        -(Matrix.toEuclideanCLM (𝕜 := ℝ) (m2plItemInfo α b a θ₂)) :=
      (m2plLogLik_hasFDerivAt_grad α b a θ₂ (decide (y = 1))).fderiv
    have hhess_lip : ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b a w (decide (y = 1))) v) θ₁ -
        fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b a w (decide (y = 1))) v) θ₂‖ ≤
        (1 / 4 : ℝ) * ‖α a‖ ^ 3 * ‖θ₁ - θ₂‖ := by
      rw [hf1, hf2, neg_sub_neg, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
      simpa only [neg_sub] using (l2_opNorm_m2plItemInfo_sub_le α b a θ₂ θ₁).trans_eq
        (by rw [norm_sub_rev])
    exact ⟨hgrad_lip, hhess_lip⟩
  · refine ⟨integrable_bernoulliMeasure _ _ _ _, ?_⟩
    rw [integral_m2plBernoulliMeasure]
    have h1 : ‖∇ (fun v ↦ Real.log (m2plRealDensity α b v a 1)) θ‖ ≤ ‖α a‖ := by
      rw [log_m2plRealDensity_eq_of_mem_pair α b a (Or.inl rfl)]
      simpa using norm_grad_m2plLogLik_le α b a θ true
    have h0 : ‖∇ (fun v ↦ Real.log (m2plRealDensity α b v a 0)) θ‖ ≤ ‖α a‖ := by
      rw [log_m2plRealDensity_eq_of_mem_pair α b a (Or.inr rfl)]
      simpa using norm_grad_m2plLogLik_le α b a θ false
    have hp0 := (m2plProb_pos α b a θ_star).le
    have hp1 := (one_sub_m2plProb_pos α b a θ_star).le
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h0 2]
  · refine ⟨integrable_bernoulliMeasure _ _ _ _, ?_⟩
    rw [integral_m2plBernoulliMeasure]
    have hbd : ∀ y : ℝ, y = 1 ∨ y = 0 →
        ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ Real.log (m2plRealDensity α b w a y)) v) θ‖ ≤
          (1 / 4 : ℝ) * ‖α a‖ ^ 2 := fun y hy ↦ by
      rw [log_m2plRealDensity_eq_of_mem_pair α b a hy,
        (m2plLogLik_hasFDerivAt_grad α b a θ (decide (y = 1))).fderiv,
        norm_neg, Matrix.l2_opNorm_toEuclideanCLM, l2_opNorm_m2plItemInfo]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right (m2plScalarFisher_le_quarter α b a θ) (sq_nonneg ‖α a‖)
    have hp0 := (m2plProb_pos α b a θ_star).le
    have hp1 := (one_sub_m2plProb_pos α b a θ_star).le
    nlinarith [hbd 1 (Or.inl rfl), hbd 0 (Or.inr rfl)]

private lemma m2pl_condB3 {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))) (hdim : AssDimension α) :
    CondB3 (m2plRealDensity α b) (m2plBernoulliMeasure α b) (m2plItemInfo α b) Θ := by
  refine ⟨fun a θ i k ↦ ?_, fun a ↦ m2plItemInfo_differentiable_and_continuous_fderiv α b a,
    fun θ _ ↦ (assDimension_iff_posDef_sum_m2plItemInfo α b θ).mp hdim⟩
  have hgrad1 : ∇ (fun v ↦ Real.log (m2plRealDensity α b v a 1)) θ =
      (1 - m2plProb α b a θ) • α a := by
    rw [log_m2plRealDensity_eq_of_mem_pair α b a (Or.inl rfl), m2plLogLik_gradient]; simp
  have hgrad0 : ∇ (fun v ↦ Real.log (m2plRealDensity α b v a 0)) θ =
      (-m2plProb α b a θ) • α a := by
    rw [log_m2plRealDensity_eq_of_mem_pair α b a (Or.inr rfl), m2plLogLik_gradient]; simp
  have hhess : ∀ y : ℝ, y = 1 ∨ y = 0 →
      Matrix.toEuclideanLin.symm
        ((fderiv ℝ (fun v ↦ ∇ (fun w ↦ Real.log (m2plRealDensity α b w a y)) v) θ).toLinearMap) =
        -(m2plItemInfo α b a θ) := fun y hy ↦ by
    rw [log_m2plRealDensity_eq_of_mem_pair α b a hy,
      (m2plLogLik_hasFDerivAt_grad α b a θ (decide (y = 1))).fderiv]
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin.apply_symm_apply, map_neg]
    ext v r; simp [Matrix.toEuclideanCLM_apply]
  constructor
  · rw [integral_m2plBernoulliMeasure, hgrad1, hgrad0]
    simp only [PiLp.smul_apply, smul_eq_mul, m2plItemInfo_apply, m2plScalarFisher_def]
    ring
  · rw [integral_m2plBernoulliMeasure, hhess 1 (Or.inl rfl), hhess 0 (Or.inr rfl)]
    simp only [Matrix.neg_apply]; ring

private lemma m2pl_condB4_of_assR1.{u} {d_I d_N M : ℕ} {J T : ℕ → ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (hr1 : AssR1 M J T) (hT_atTop : Tendsto T atTop atTop)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    (hΘ_comp : IsCompact Θ) (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    CondB4.{u} (m2plRealDensity α b) (m2plBernoulliMeasure α b) T Θ θ_star := by
  classical
  have hM_pos : 0 < M := hr1.1
  intro Ω m0 P _ ℱ j Y hj_meas hY_sm h_law
  let a₀ : Fin M := ⟨0, hM_pos⟩
  let jNat : ℕ → Ω → ℕ := fun s ω ↦ (j s ω).1
  have hjNat_meas : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (jNat s) := fun s hs ↦
    measurable_from_top.comp (hj_meas s hs)
  let μNat : ℕ → Measure ℝ := fun k ↦
    if hk : k < M then m2plBernoulliMeasure α b θ_star ⟨k, hk⟩
    else m2plBernoulliMeasure α b θ_star a₀
  have hμNat_prob : ∀ k, IsProbabilityMeasure (μNat k) := fun k ↦ by
    dsimp only [μNat]; split_ifs <;> infer_instance
  have h_law_nat : ∀ s, 1 ≤ s → ∀ g : ℝ → ℝ, Measurable g → (∃ B, ∀ y, |g y| ≤ B) →
      P[fun ω ↦ g (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, g y ∂(μNat (jNat s ω)) := by
    intro s hs g hg ⟨B, hB⟩
    filter_upwards [h_law s hs g hg ⟨B, hB⟩] with ω hω
    simpa only [μNat, jNat, (j s ω).isLt, ↓reduceDIte, Fin.eta] using hω
  let h : ℕ → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → ℝ → ℝ := fun k θ y ↦
    if hk : k < M then m2plLogLik α b ⟨k, hk⟩ θ (decide (y = 1)) else 0
  let C_α : ℝ := ∑ a : Fin M, ‖α a‖
  let C_b : ℝ := ∑ a : Fin M, |b a|
  have hα_bdd : ∀ a : Fin M, ‖α a‖ ≤ C_α := fun a ↦
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (α k)) (Finset.mem_univ a)
  have hb_bdd : ∀ a : Fin M, |b a| ≤ C_b := fun a ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_univ a)
  obtain ⟨C_ℓ, hCℓ_pos, hCℓ_bdd⟩ := m2plLogLik_abs_le_of_compact α b hΘ_comp hα_bdd hb_bdd
  have h_ae_01_step : ∀ s : ℕ, 1 ≤ s → ∀ᵐ ω ∂P, Y s ω = 0 ∨ Y s ω = 1 := by
    intro s hs
    let ind : ℝ → ℝ := fun y ↦ if y = 0 ∨ y = 1 then 0 else 1
    have hind_meas : Measurable ind :=
      measurable_const.ite ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1))
        measurable_const
    have hce := h_law s hs ind hind_meas ⟨1, fun y ↦ by dsimp only [ind]; split_ifs <;> norm_num⟩
    have hZ_int : Integrable (fun ω ↦ ind (Y s ω)) P :=
      Integrable.of_bound ((hind_meas.comp (hY_sm s hs).measurable).mono (ℱ.le s)
        le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; dsimp only [ind]; split_ifs <;> norm_num)
    have h_int_0 : ∫ ω, ind (Y s ω) ∂P = 0 := by
      rw [← integral_condExp (ℱ.le (s - 1)), integral_congr_ae hce]
      have hzero : (fun ω ↦ ∫ y, ind y ∂(m2plBernoulliMeasure α b θ_star (j s ω))) = 0 := by
        ext ω; rw [integral_m2plBernoulliMeasure]; simp [ind]
      rw [hzero]; simp
    exact ((integral_eq_zero_iff_of_nonneg (fun ω ↦ by
      dsimp only [ind]; split_ifs <;> norm_num) hZ_int).mp h_int_0).mono fun ω hω ↦ by
        by_contra hnot; simp only [ind, hnot, ↓reduceIte, Pi.zero_apply] at hω; norm_num at hω
  have h_ae_01 : ∀ᵐ ω ∂P, ∀ s : ℕ, 1 ≤ s → Y s ω = 0 ∨ Y s ω = 1 :=
    ae_all_iff.mpr fun s ↦ by
      by_cases hs : 1 ≤ s
      · exact (h_ae_01_step s hs).mono fun ω hω _ ↦ hω
      · exact ae_of_all _ fun _ h ↦ (hs h).elim
  have h_ulln := ae_tendsto_sSup_avg_sub_condExp_zero_of_compact
    (h := h) (η := (1 : ℝ)) (C_F := C_ℓ ^ 3 + 1) (C_Ψ := C_α)
    (F := fun _ ↦ C_ℓ) (Ψ := fun _ ↦ C_α)
    one_pos (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hΘ_comp
    hY_sm hjNat_meas hμNat_prob h_law_nat
    (fun k θ _ ↦ by
      by_cases hk : k < M
      · rw [show h k θ = fun y ↦ if y = 1 then m2plLogLik α b ⟨k, hk⟩ θ true
            else m2plLogLik α b ⟨k, hk⟩ θ false by
          ext y; by_cases hy : y = 1 <;> simp [h, hk, hy]]
        exact measurable_const.ite (measurableSet_singleton 1) measurable_const
      · rw [show h k θ = fun _ ↦ (0 : ℝ) by ext y; simp [h, hk]]
        exact measurable_const)
    (fun k y ↦ by
      by_cases hk : k < M
      · rw [show (fun θ ↦ h k θ y) = fun θ ↦ m2plLogLik α b ⟨k, hk⟩ θ (decide (y = 1)) by
          ext θ; simp [h, hk]]
        exact (continuous_m2plLogLik α b _ _).continuousOn
      · rw [show (fun θ ↦ h k θ y) = fun _ ↦ (0 : ℝ) by ext θ; simp [h, hk]]
        exact continuousOn_const)
    (fun k θ hθ y ↦ by
      by_cases hk : k < M
      · simpa only [h, hk, ↓reduceDIte] using hCℓ_bdd ⟨k, hk⟩ θ hθ (decide (y = 1))
      · simp [h, hk, hCℓ_pos.le])
    (fun k ↦ integrable_const _)
    (fun k ↦ by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul, abs_of_pos hCℓ_pos]
      norm_num)
    (fun k θ₁ _ θ₂ _ y ↦ by
      rw [dist_eq_norm]
      by_cases hk : k < M
      · simpa only [h, hk, ↓reduceDIte] using
          (abs_m2plLogLik_sub_le α b ⟨k, hk⟩ θ₁ θ₂ (decide (y = 1))).trans
            (mul_le_mul_of_nonneg_right (hα_bdd ⟨k, hk⟩) (norm_nonneg _))
      · simp only [h, hk, ↓reduceDIte, sub_self, abs_zero]
        exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
    (fun k ↦ integrable_const _)
    (fun k ↦ by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)])
  filter_upwards [h_ulln, h_ae_01] with ω hω_tend hω_01
  refine (hω_tend.comp hT_atTop).congr fun r ↦ ?_
  dsimp only [Function.comp_def]
  have hterm : ∀ θ : Θ,
      ((T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
          (h (jNat s ω) θ.1 (Y s ω) - ∫ y, h (jNat s ω) θ.1 y ∂(μNat (jNat s ω)))) =
        ((T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
            Real.log (m2plRealDensity α b θ.1 (j s ω) (Y s ω))) -
          ∑ a : Fin M, ((T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
            if j s ω = a then (1 : ℝ) else 0) *
              ∫ y, Real.log (m2plRealDensity α b θ.1 a y) ∂(m2plBernoulliMeasure α b θ_star a) := by
    intro θ
    have hsum1 : ∑ s ∈ Finset.Icc 1 (T r), h (jNat s ω) θ.1 (Y s ω) =
        ∑ s ∈ Finset.Icc 1 (T r), Real.log (m2plRealDensity α b θ.1 (j s ω) (Y s ω)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rcases hω_01 s (Finset.mem_Icc.mp hs).1 with h0 | h1
        · simp [h, jNat, h0, ← log_m2plDensity_eq_m2plLogLik]
        · simp [h, jNat, h1, ← log_m2plDensity_eq_m2plLogLik]
    have hint_eq : ∀ a : Fin M,
        ∫ y, Real.log (m2plRealDensity α b θ.1 a y) ∂(m2plBernoulliMeasure α b θ_star a) =
        ∫ y, h a.1 θ.1 y ∂(μNat a.1) := fun a ↦ by
      rw [integral_m2plBernoulliMeasure]
      simp only [μNat, a.isLt, ↓reduceDIte, Fin.eta, integral_m2plBernoulliMeasure, h]
      simp [← log_m2plDensity_eq_m2plLogLik]
    have hsum2 : ∑ a : Fin M, ((T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
          if j s ω = a then (1 : ℝ) else 0) *
            ∫ y, Real.log (m2plRealDensity α b θ.1 a y) ∂(m2plBernoulliMeasure α b θ_star a) =
        (T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
          ∫ y, h (jNat s ω) θ.1 y ∂(μNat (jNat s ω)) := by
      simp_rw [hint_eq]
      calc ∑ a : Fin M, ((T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
            if j s ω = a then (1 : ℝ) else 0) * ∫ y, h a.1 θ.1 y ∂(μNat a.1)
          = (T r : ℝ)⁻¹ * ∑ a : Fin M, ∑ s ∈ Finset.Icc 1 (T r),
              (if j s ω = a then (1 : ℝ) else 0) * ∫ y, h a.1 θ.1 y ∂(μNat a.1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul]
        _ = (T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r), ∑ a : Fin M,
              (if j s ω = a then (1 : ℝ) else 0) * ∫ y, h a.1 θ.1 y ∂(μNat a.1) := by
            rw [Finset.sum_comm]
        _ = (T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
              ∫ y, h (jNat s ω) θ.1 y ∂(μNat (jNat s ω)) := by
            congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_; simp [jNat]
    rw [hsum2, ← hsum1, Finset.sum_sub_distrib, mul_sub]
  simp_rw [hterm]

private lemma m2pl_condB5 {d_I d_N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    CondB5 (weightedAOptCriterion (d_I := d_I) (d_N := d_N) δ) := by
  refine ⟨weightedAOpt_convexOn_posDef δ, continuousOn_fderiv_weightedAOpt δ,
    continuousOn_fderiv_fderiv_weightedAOpt δ,
    fun S₁ S₂ hS₁ _ hle ↦ weightedAOpt_monotone hδ0.le hS₁.posSemidef hle,
    ⟨δ⁻¹, fun S hS ↦ ⟨weightSqDiag d_I d_N δ, weightSqDiag_posDef hδ0, fun H ↦ ?_,
      conditionNumber_weightSqDiag_le d_I d_N hδ0 hδ1⟩⟩,
    fun R ↦ ⟨R / δ, fun S hS hnorm ↦ ?_⟩⟩
  · rw [weightedAOpt_fderiv_eq δ hS, weightedAOptDerivCLM_apply]
  · have hmul : R ≤ δ * ‖S‖ := by
      simpa only [mul_comm] using (div_le_iff₀ hδ0).mp hnorm
    exact hmul.trans (weightedAOpt_coercive_l2OpNorm hδ0.le hδ1 hS)

private lemma m2pl_condB6_and_B7 {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))} (hΘ_comp : IsCompact Θ)
    (hΘ_conv : Convex ℝ Θ) {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hθ_mem : θ_star ∈ Θ) :
    CondB6 (m2plRealDensity α b) (m2plBernoulliMeasure α b) Θ ∧
      CondB7 (m2plBernoulliMeasure α b) α (m2plScalarDensity b) Θ θ_star := by
  have hb6 : CondB6 (m2plRealDensity α b) (m2plBernoulliMeasure α b) Θ := by
    refine ⟨α, m2plScalarDensity b, fun θ a y ↦ rfl, fun a θ _ ↦ ?_⟩
    have hlog1 : (fun t ↦ Real.log (m2plScalarDensity b a t 1)) =
        fun t ↦ (t - b a) - Real.log (1 + Real.exp (t - b a)) := by
      ext t; simp only [m2plScalarDensity_one]
      have h1pe : 0 < 1 + Real.exp (t - b a) := by positivity
      have hrew : Real.sigmoid (t - b a) =
          Real.exp (t - b a) / (1 + Real.exp (t - b a)) := by
        rw [Real.sigmoid_def, Real.exp_neg]; field_simp [Real.exp_ne_zero (t - b a)]; ring
      rw [hrew, Real.log_div (Real.exp_ne_zero _) h1pe.ne', Real.log_exp]
    have hlog0 : (fun t ↦ Real.log (m2plScalarDensity b a t 0)) =
        fun t ↦ -Real.log (1 + Real.exp (t - b a)) := by
      ext t; simp only [m2plScalarDensity_zero]
      have hrew : 1 - Real.sigmoid (t - b a) = (1 + Real.exp (t - b a))⁻¹ := by
        rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
      rw [hrew, Real.log_inv]
    have hd1 : ∀ t, deriv (fun s ↦ Real.log (m2plScalarDensity b a s 1)) t =
        1 - Real.sigmoid (t - b a) := fun t ↦ by
      rw [hlog1]
      have hs1 : HasDerivAt (fun s ↦ s - b a) 1 t := (hasDerivAt_id t).sub_const (b a)
      have hs2 : HasDerivAt (fun s ↦ Real.log (1 + Real.exp (s - b a)))
          (Real.sigmoid (t - b a)) t := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_log_one_add_exp (t - b a)).comp t hs1
      exact (hs1.sub hs2).deriv
    have hd0 : ∀ t, deriv (fun s ↦ Real.log (m2plScalarDensity b a s 0)) t =
        -Real.sigmoid (t - b a) := fun t ↦ by
      rw [hlog0]
      have hs1 : HasDerivAt (fun s ↦ s - b a) 1 t := (hasDerivAt_id t).sub_const (b a)
      have hs2 : HasDerivAt (fun s ↦ Real.log (1 + Real.exp (s - b a)))
          (Real.sigmoid (t - b a)) t := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_log_one_add_exp (t - b a)).comp t hs1
      exact hs2.neg.deriv
    have hdd1 : ∀ t, deriv (deriv (fun s ↦ Real.log (m2plScalarDensity b a s 1))) t =
        -(Real.sigmoid (t - b a) * (1 - Real.sigmoid (t - b a))) := fun t ↦ by
      rw [show deriv (fun s ↦ Real.log (m2plScalarDensity b a s 1)) =
        fun s ↦ 1 - Real.sigmoid (s - b a) from funext hd1]
      simpa only [Function.comp_def, id_eq, mul_one] using
        (((Real.hasDerivAt_sigmoid (t - b a)).comp t
          ((hasDerivAt_id t).sub_const (b a))).const_sub 1).deriv
    have hdd0 : ∀ t, deriv (deriv (fun s ↦ Real.log (m2plScalarDensity b a s 0))) t =
        -(Real.sigmoid (t - b a) * (1 - Real.sigmoid (t - b a))) := fun t ↦ by
      rw [show deriv (fun s ↦ Real.log (m2plScalarDensity b a s 0)) =
        fun s ↦ -Real.sigmoid (s - b a) from funext hd0]
      simpa only [Function.comp_def, Pi.neg_def, id_eq, mul_one] using
        (((Real.hasDerivAt_sigmoid (t - b a)).comp t
          ((hasDerivAt_id t).sub_const (b a))).neg).deriv
    rw [integral_m2plBernoulliMeasure, integral_m2plBernoulliMeasure, hd1, hd0, hdd1, hdd0]
    simp only [m2plProb_def]
    set p := Real.sigmoid (⟪α a, θ⟫_ℝ - b a)
    have hpos : 0 < p * (1 - p) := by
      simpa only [m2plScalarFisher_def, m2plProb_def] using m2plScalarFisher_pos α b a θ
    have heq1 : p * (1 - p) ^ 2 + (1 - p) * (-p) ^ 2 = p * (1 - p) := by ring
    have heq2 : -(p * -(p * (1 - p)) + (1 - p) * -(p * (1 - p))) = p * (1 - p) := by ring
    exact ⟨by linarith, by linarith⟩
  have hα_bdd : ∀ a : Fin M, ‖α a‖ ≤ ∑ k : Fin M, ‖α k‖ := fun a ↦
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (α k)) (Finset.mem_univ a)
  have hb_bdd : ∀ a : Fin M, |b a| ≤ ∑ k : Fin M, |b k| := fun a ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_univ a)
  obtain ⟨m₁, _, hm₁_pos, _, _, hm_bounds⟩ :=
    exists_m2plScalarFisher_bounds_of_compact α b hΘ_comp hα_bdd hb_bdd
  have hb7 : CondB7 (m2plBernoulliMeasure α b) α (m2plScalarDensity b) Θ θ_star := by
    refine ⟨m₁ / 2, half_pos hm₁_pos, fun a θ hθ ↦ ?_⟩
    have hkl_eq : ∫ y, Real.log (m2plScalarDensity b a ⟪α a, θ_star⟫_ℝ y /
        m2plScalarDensity b a ⟪α a, θ⟫_ℝ y) ∂(m2plBernoulliMeasure α b θ_star a) =
        m2plKL α b a θ_star θ := by
      rw [integral_m2plBernoulliMeasure, m2plKL_def]; simp [m2plProb_def]
    rw [hkl_eq, show (⟪α a, θ_star⟫_ℝ - ⟪α a, θ⟫_ℝ) ^ 2 = ⟪α a, θ - θ_star⟫_ℝ ^ 2 by
      rw [inner_sub_right]; ring]
    exact m2plKL_ge_half_mul_sq α b a hΘ_conv hθ_mem hθ fun τ hτ ↦ (hm_bounds a τ hτ).1
  exact ⟨hb6, hb7⟩

private lemma m2pl_condB8 {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))} (hΘ_comp : IsCompact Θ) :
    CondB8 (m2plItemInfo α b) Θ := by
  have hV_eq : ∀ Q : Finset (Fin M), ∀ θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N),
      (⨆ a ∈ Q, LinearMap.range (m2plItemInfo α b a θ).toEuclideanLin) =
        Submodule.span ℝ (α '' (Q : Set (Fin M))) := fun Q θ ↦ by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun a ha ↦ ?_
      rintro _ ⟨x, rfl⟩
      rw [toEuclideanLin_m2plItemInfo_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      rcases eq_or_ne (α a) 0 with h0 | hne
      · rw [h0]; exact Submodule.zero_mem _
      · have hmul : (m2plScalarFisher α b a θ * ⟪α a, α a⟫_ℝ) • α a ∈
            ⨆ j ∈ Q, LinearMap.range (m2plItemInfo α b j θ).toEuclideanLin :=
          Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha
            ⟨α a, toEuclideanLin_m2plItemInfo_apply α b a θ (α a)⟩)
        have hc : m2plScalarFisher α b a θ * ⟪α a, α a⟫_ℝ ≠ 0 :=
          (mul_pos (m2plScalarFisher_pos α b a θ)
            (lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hne)))).ne'
        have hsm := Submodule.smul_mem _ (m2plScalarFisher α b a θ * ⟪α a, α a⟫_ℝ)⁻¹ hmul
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
        exact hsm
  obtain ⟨c_lo, c_hi, hc_lo, hclo_hi, hproj⟩ :=
    exists_finite_pool_subset_proj_bounds α b hΘ_comp
  refine ⟨fun Q θ₁ θ₂ ↦ ?_, c_lo, c_hi, hc_lo, hclo_hi, fun Q θ hθ ↦ ?_⟩
  · rw [hV_eq Q θ₁, hV_eq Q θ₂]
  · have hP_eq : Matrix.toEuclideanLin.symm
        (((⨆ a ∈ Q, LinearMap.range (m2plItemInfo α b a θ).toEuclideanLin).starProjection :
          EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))) =
        m2plSpanProjMatrix α Q := by
      simp_rw [hV_eq]; rw [m2plSpanProjMatrix_def]
    rw [hP_eq]; exact hproj Q θ hθ

private lemma m2pl_condB9 {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))} (hΘ_comp : IsCompact Θ)
    (hΘ_conv : Convex ℝ Θ) {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hθ_mem : θ_star ∈ Θ) :
    CondB9 (m2plRealDensity α b) (m2plBernoulliMeasure α b) (m2plItemInfo α b) Θ θ_star := by
  have hα_bdd : ∀ a : Fin M, ‖α a‖ ≤ ∑ k : Fin M, ‖α k‖ := fun a ↦
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (α k)) (Finset.mem_univ a)
  have hb_bdd : ∀ a : Fin M, |b a| ≤ ∑ k : Fin M, |b k| := fun a ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_univ a)
  obtain ⟨m₁, m₂, hm₁_pos, hm₁₂, _, hm_bounds⟩ :=
    exists_m2plScalarFisher_bounds_of_compact α b hΘ_comp hα_bdd hb_bdd
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos hm₁₂
  refine ⟨m₁ / (2 * m₂), by positivity, fun π hπ0 _ θ hθ ↦ ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hkl := m2plKL_ge_quadratic α b a hΘ_conv hθ_mem hθ hm₂_pos fun τ hτ ↦ hm_bounds a τ hτ
  have hrew : ∫ y, Real.log (m2plRealDensity α b θ_star a y / m2plRealDensity α b θ a y)
      ∂(m2plBernoulliMeasure α b θ_star a) = m2plKL α b a θ_star θ := by
    rw [integral_m2plBernoulliMeasure, m2plKL_def]; simp
  rw [hrew, ← mul_assoc, mul_comm (m₁ / (2 * m₂)) (π a), mul_assoc]
  exact mul_le_mul_of_nonneg_left hkl (hπ0 a)

end LemmaB2Helpers

/-- **Lemma B.2 (`\label{lemma:lemma2}`)**: under Assumptions 1 (`AssR1`), 3 (`AssCompact`),
and 4 (`AssDimension`) with `0 < d_I` and `0 < δ ≤ 1`, the M2PL model paired with
`weightedAOptCriterion δ` satisfies all nine regularity Conditions B.1--B.9. -/
theorem lemma2_conditions_satisfied {d_I d_N M : ℕ} (hdI : 0 < d_I) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {J T : ℕ → ℕ} (hr1 : AssR1 M J T) (hT_top : Tendsto T atTop atTop)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hcomp : AssCompact Θ θ_star) (hdim : AssDimension α) :
    CondB1 Θ θ_star ∧
    CondB2 (m2plRealDensity α b) (m2plBernoulliMeasure α b) Θ θ_star ∧
    CondB3 (m2plRealDensity α b) (m2plBernoulliMeasure α b) (m2plItemInfo α b) Θ ∧
    CondB4 (m2plRealDensity α b) (m2plBernoulliMeasure α b) T Θ θ_star ∧
    CondB5 (weightedAOptCriterion (d_I := d_I) (d_N := d_N) δ) ∧
    CondB6 (m2plRealDensity α b) (m2plBernoulliMeasure α b) Θ ∧
    CondB7 (m2plBernoulliMeasure α b) α (m2plScalarDensity b) Θ θ_star ∧
    CondB8 (m2plItemInfo α b) Θ ∧
    CondB9 (m2plRealDensity α b) (m2plBernoulliMeasure α b) (m2plItemInfo α b) Θ θ_star := by
  have _ : Nonempty (Fin d_I ⊕ Fin d_N) := ⟨Sum.inl ⟨0, hdI⟩⟩
  rcases hcomp with ⟨hΘ_ne, hΘ_comp, hΘ_conv, hθ_int⟩
  have hθ_mem : θ_star ∈ Θ := interior_subset hθ_int
  have h67 := m2pl_condB6_and_B7 α b hΘ_comp hΘ_conv hθ_mem
  exact ⟨⟨hΘ_ne, hΘ_comp, hΘ_conv, hθ_int⟩, m2pl_condB2 α b Θ θ_star,
    m2pl_condB3 α b Θ hdim, m2pl_condB4_of_assR1 α b hr1 hT_top hΘ_comp θ_star,
    m2pl_condB5 (d_I := d_I) (d_N := d_N) hδ0 hδ1, h67.1, h67.2,
    m2pl_condB8 α b hΘ_comp, m2pl_condB9 α b hΘ_comp hΘ_conv hθ_mem⟩

end ConditionsB1toB9

end Papers.arxiv_2608_00201
