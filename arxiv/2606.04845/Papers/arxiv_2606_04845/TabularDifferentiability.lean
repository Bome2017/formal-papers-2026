module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo,
   "Bayesian learning for the stochastic shortest path problem", arXiv:2606.04845 (v1),
   https://arxiv.org/abs/2606.04845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04845.TabularModel
public import Mathlib.Analysis.Calculus.FDeriv.Linear

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Differentiability of Tabular Constraint Maps and Proper-Policy Bellman Uniqueness

Exact gradient and differentiability characterization of `G_τ = M.constraintMap D T.qVal`
(`sections/appendix.tex:140-163`), repaired differentiability characterization over the dataset
next-state support `\mathcal{S}^{\mathcal{D}_\tau} \setminus \{s^g\}` together with an
explicit counterexample to the overstatement in `sections/appendix.tex:147,242`, openness of the
differentiable locus, and Lemma 5 (`\label{lem:bellmanfirstpart}`) under standard Lean axioms for
`arXiv:2606.04845v1`.

## Main declarations

- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.qCLM`,
  `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.linearConstraintCLM`: linearizations of tabular
  action-values and Bellman constraints (`sections/appendix.tex:140-163`).
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.hasStrictFDerivAt_constraintMap`,
  `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.differentiableAt_constraintMap_iff`,
  `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.isOpen_differentiableAt_constraintMap`:
  strict differentiability, repaired exact iff characterization on
  `M.nextStateSupport D \ {sg}`, partial-derivative Jacobian formula (`apd:gradq`), and openness
  of `N^c`.
- `Papers.«arxiv-2606.04845».erratumMDP`,
  `Papers.«arxiv-2606.04845».erratumMDP_differentiable_at_theta_with_nonSingleton_argmax`:
  explicit 3-state SSP counterexample satisfying Assumptions 1 and 2 to
  `sections/appendix.tex:147,242`.
- `Papers.«arxiv-2606.04845».FiniteMDP.unique_zero_of_proper_bellman`: Lemma 5
  (`\label{lem:bellmanfirstpart}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Module Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_04845

section TabularGradientAndDifferentiability

namespace FiniteMDP

namespace TabularQ

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] {M : FiniteMDP S A}
variable {sg : S} {ag : A} {dΘ : ℕ} (T : M.TabularQ sg ag dΘ)

/-- Tabular action-value evaluation `(s, a)` as a continuous linear functional on parameter
space. -/
def qCLM [DecidableEq S] [DecidableEq A] (s : S) (a : A) :
    EuclideanSpace ℝ (Fin dΘ) →L[ℝ] ℝ :=
  if h : s ≠ sg ∧ a ∈ M.admissible s then EuclideanSpace.proj (T.idx h.1 h.2) else 0

lemma qCLM_apply [DecidableEq S] [DecidableEq A] (s : S) (a : A)
    (θ : EuclideanSpace ℝ (Fin dΘ)) :
    T.qCLM s a θ = T.qVal θ s a := by
  rw [qCLM, TabularQ.qVal_def]
  split_ifs with h <;> rfl

/-- Linearization of the Bellman constraint map `G_τ` obtained by fixing a decision rule `μ` on
next states. -/
def linearConstraintCLM [DecidableEq S] [DecidableEq A] {n : ℕ}
    (D : M.UniqueDataset sg n) (μ : S → A) :
    EuclideanSpace ℝ (Fin dΘ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ T.qCLM (D.state i) (D.action i) -
      ∑ s' : S, (M.trans (D.state i) (D.action i) s').toReal • T.qCLM s' (μ s'))

lemma linearConstraintCLM_apply [DecidableEq S] [DecidableEq A] {n : ℕ}
    (D : M.UniqueDataset sg n) (μ : S → A) (θ : EuclideanSpace ℝ (Fin dΘ)) (i : Fin n) :
    T.linearConstraintCLM D μ θ i = T.qVal θ (D.state i) (D.action i) -
      ∑ s' : S, (M.trans (D.state i) (D.action i) s').toReal * T.qVal θ s' (μ s') := by
  simp only [linearConstraintCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.coe_symm_continuousLinearEquiv,
    ContinuousLinearMap.pi_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, qCLM_apply]

lemma constraintMap_eventuallyEq_linearConstraintCLM [DecidableEq S] [DecidableEq A] {n : ℕ}
    (D : M.UniqueDataset sg n) {θ₀ : EuclideanSpace ℝ (Fin dΘ)} {μ : S → A}
    (huniq : ∀ s' ∈ M.nextStateSupport D, s' ≠ sg →
      ∀ a' ∈ M.admissible s', a' ≠ μ s' → T.qVal θ₀ s' a' < T.qVal θ₀ s' (μ s'))
    (hμ_adm : ∀ s' ∈ M.nextStateSupport D, s' ≠ sg → μ s' ∈ M.admissible s') :
    ∀ᶠ θ in 𝓝 θ₀, M.constraintMap D T.qVal θ = T.linearConstraintCLM D μ θ := by
  have hcond : ∀ s' ∈ M.nextStateSupport D, s' ≠ sg → ∀ a' ∈ M.admissible s', a' ≠ μ s' →
      ∀ᶠ θ in 𝓝 θ₀, T.qVal θ s' a' < T.qVal θ s' (μ s') := by
    intro s' hs' hns a' ha' hne
    have hcont : Continuous (fun θ ↦ T.qVal θ s' (μ s') - T.qVal θ s' a') :=
      (T.continuous_qVal s' (μ s')).sub (T.continuous_qVal s' a')
    have hlt : 0 < T.qVal θ₀ s' (μ s') - T.qVal θ₀ s' a' :=
      sub_pos.2 (huniq s' hs' hns a' ha' hne)
    exact (hcont.continuousAt.eventually (Ioi_mem_nhds hlt)).mono fun θ hθ ↦ sub_pos.1 hθ
  have hall : ∀ᶠ θ in 𝓝 θ₀, ∀ s' : S, s' ∈ M.nextStateSupport D → s' ≠ sg →
      ∀ a' ∈ M.admissible s', a' ≠ μ s' → T.qVal θ s' a' < T.qVal θ s' (μ s') := by
    rw [eventually_all]
    intro s'
    by_cases hs' : s' ∈ M.nextStateSupport D
    · by_cases hns : s' ≠ sg
      · have hfor : ∀ᶠ θ in 𝓝 θ₀, ∀ a' : A, a' ∈ M.admissible s' → a' ≠ μ s' →
            T.qVal θ s' a' < T.qVal θ s' (μ s') := by
          rw [eventually_all]
          intro a'
          by_cases ha' : a' ∈ M.admissible s'
          · by_cases hne : a' ≠ μ s'
            · exact (hcond s' hs' hns a' ha' hne).mono fun θ h _ _ ↦ h
            · exact Eventually.of_forall fun _ _ hbad ↦ False.elim (hne hbad)
          · exact Eventually.of_forall fun _ hbad _ ↦ False.elim (ha' hbad)
        exact hfor.mono fun θ h _ _ a' ha' hne' ↦ h a' ha' hne'
      · exact Eventually.of_forall fun _ _ hbad _ _ _ ↦ False.elim (hns hbad)
    · exact Eventually.of_forall fun _ hbad _ _ _ _ ↦ False.elim (hs' hbad)
  refine hall.mono fun θ hθ ↦ ?_
  ext i
  rw [M.constraintMap_apply, M.bellmanResidual_def, T.linearConstraintCLM_apply]
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases hp : (M.trans (D.state i) (D.action i) s').toReal = 0
  · simp [hp]
  · have hpos : 0 < (M.trans (D.state i) (D.action i) s').toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hs'_supp : s' ∈ M.nextStateSupport D :=
      (M.mem_nextStateSupport_iff D).2 ⟨i, hpos⟩
    by_cases hsg : s' = sg
    · subst hsg
      have hmax0 : finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s') = 0 := by
        refine le_antisymm ((finsetMax_le_iff _).2 fun a' _ ↦ by simp) ?_
        obtain ⟨a₀, ha₀⟩ := M.nonempty_admissible s'
        have := le_finsetMax_iff (M.nonempty_admissible s') (f := T.qVal θ s') ha₀
        simpa using this
      simp [hmax0]
    · have hmax : finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s') =
          T.qVal θ s' (μ s') := by
        refine le_antisymm ((finsetMax_le_iff _).2 fun a' ha' ↦ ?_)
          (le_finsetMax_iff _ (hμ_adm s' hs'_supp hsg))
        by_cases heq : a' = μ s'
        · rw [heq]
        · exact (hθ s' hs'_supp hsg a' ha' heq).le
      rw [hmax]

/-- **Gradient & strict differentiability (`\label{apd:gradq}`)**: when every non-goal state in
`M.nextStateSupport D` has a unique maximizer `μ s'` under `θ₀`, `G_τ` has strict Fréchet
derivative `T.linearConstraintCLM D μ` at `θ₀`. -/
theorem hasStrictFDerivAt_constraintMap [DecidableEq S] [DecidableEq A] {n : ℕ}
    (D : M.UniqueDataset sg n) {θ₀ : EuclideanSpace ℝ (Fin dΘ)} {μ : S → A}
    (huniq : ∀ s' ∈ M.nextStateSupport D, s' ≠ sg →
      ∀ a' ∈ M.admissible s', a' ≠ μ s' → T.qVal θ₀ s' a' < T.qVal θ₀ s' (μ s'))
    (hμ_adm : ∀ s' ∈ M.nextStateSupport D, s' ≠ sg → μ s' ∈ M.admissible s') :
    HasStrictFDerivAt (M.constraintMap D T.qVal) (T.linearConstraintCLM D μ) θ₀ :=
  (T.linearConstraintCLM D μ).hasStrictFDerivAt.congr_of_eventuallyEq
    ((T.constraintMap_eventuallyEq_linearConstraintCLM D huniq hμ_adm).mono fun _ h ↦ h.symm)

/-- **Repaired exact differentiability characterization (`sections/appendix.tex:147,242`)**:
`G_τ = M.constraintMap D T.qVal` is differentiable at `θ₀` if and only if every non-goal state
`s' ∈ M.nextStateSupport D \ {sg}` has a unique greedy action at `θ₀`. -/
theorem differentiableAt_constraintMap_iff [DecidableEq S] [DecidableEq A] {n : ℕ}
    (D : M.UniqueDataset sg n) (θ₀ : EuclideanSpace ℝ (Fin dΘ)) :
    DifferentiableAt ℝ (M.constraintMap D T.qVal) θ₀ ↔
      ∀ s' ∈ M.nextStateSupport D, s' ≠ sg →
        (finsetArgmax (M.admissible s') (T.qVal θ₀ s')).Subsingleton := by
  classical
  constructor
  · intro hdiff s' hs'_supp hs'_ne a₁ ha₁ a₂ ha₂
    by_contra ha_ne
    have h₁_adm : a₁ ∈ M.admissible s' := ha₁.1
    have h₂_adm : a₂ ∈ M.admissible s' := ha₂.1
    have hq_eq : T.qVal θ₀ s' a₂ = T.qVal θ₀ s' a₁ :=
      le_antisymm (ha₁.2 a₂ h₂_adm) (ha₂.2 a₁ h₁_adm)
    obtain ⟨i, hi_pos⟩ := (M.mem_nextStateSupport_iff D).1 hs'_supp
    let k₁ : Fin dΘ := T.idx hs'_ne h₁_adm
    let e : EuclideanSpace ℝ (Fin dΘ) := EuclideanSpace.single k₁ 1
    let φ : ℝ → ℝ := fun t ↦ M.constraintMap D T.qVal (θ₀ + t • e) i
    have hφ_diff : DifferentiableAt ℝ φ 0 := by
      have hcoord : HasFDerivAt (fun θ ↦ M.constraintMap D T.qVal θ i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (fderiv ℝ (M.constraintMap D T.qVal) θ₀)) θ₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp θ₀ hdiff.hasFDerivAt
      have hcoord' : HasFDerivAt (fun θ ↦ M.constraintMap D T.qVal θ i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (fderiv ℝ (M.constraintMap D T.qVal) θ₀)) (θ₀ + (0 : ℝ) • e) := by
        simpa using hcoord
      have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ₀
      have hcomp := hcoord'.comp_hasDerivAt 0 hline
      exact hcomp.differentiableAt
    have hidx_ne : ∀ {s'' : S} {a'' : A} (hs'' : s'' ≠ sg) (ha'' : a'' ∈ M.admissible s''),
        (s'' ≠ s' ∨ a'' ≠ a₁) → T.idx hs'' ha'' ≠ k₁ := by
      intro s'' a'' hs'' ha'' hdis heq
      have ⟨hs_eq, ha_eq⟩ := T.idx_injective hs'' hs'_ne ha'' h₁_adm heq
      rcases hdis with h | h
      · exact h hs_eq
      · exact h ha_eq
    have hq_shift : ∀ (t : ℝ) (s'' : S) (a'' : A),
        T.qVal (θ₀ + t • e) s'' a'' =
          T.qVal θ₀ s'' a'' + (if s'' = s' ∧ a'' = a₁ then t else 0) := by
      intro t s'' a''
      by_cases hcond : s'' ≠ sg ∧ a'' ∈ M.admissible s''
      · rw [T.qVal_of_ne _ hcond.1 hcond.2, T.qVal_of_ne _ hcond.1 hcond.2]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, EuclideanSpace.single,
          PiLp.single_apply]
        by_cases hsa : s'' = s' ∧ a'' = a₁
        · have hs_eq : s'' = s' := hsa.1
          have ha_eq : a'' = a₁ := hsa.2
          subst hs_eq; subst ha_eq
          have hid : T.idx hcond.1 hcond.2 = k₁ := rfl
          simp [hid]
        · have hne_idx : T.idx hcond.1 hcond.2 ≠ k₁ :=
            hidx_ne hcond.1 hcond.2 (not_and_or.1 hsa)
          rw [ite_eq_right hne_idx, ite_eq_right hsa, mul_zero, add_zero]
      · have h0a : T.qVal (θ₀ + t • e) s'' a'' = 0 := by
          rw [TabularQ.qVal_def]; split_ifs; rfl
        have h0b : T.qVal θ₀ s'' a'' = 0 := by
          rw [TabularQ.qVal_def]; split_ifs; rfl
        have hne : ¬ (s'' = s' ∧ a'' = a₁) := by
          rintro ⟨rfl, rfl⟩
          exact hcond ⟨hs'_ne, h₁_adm⟩
        rw [h0a, h0b, ite_eq_right hne, zero_add]
    have hmax_ne : ∀ (t : ℝ) {s'' : S}, s'' ≠ s' →
        finsetMax (M.admissible s'') (M.nonempty_admissible s'') (T.qVal (θ₀ + t • e) s'') =
          finsetMax (M.admissible s'') (M.nonempty_admissible s'') (T.qVal θ₀ s'') := by
      intro t s'' hs''
      congr 1
      ext a''
      rw [hq_shift]
      split_ifs with h
      · exact False.elim (hs'' h.1)
      · rw [add_zero]
    have hmax_le : ∀ t ≤ (0 : ℝ),
        finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal (θ₀ + t • e) s') =
          T.qVal θ₀ s' a₁ := by
      intro t ht
      refine le_antisymm ((finsetMax_le_iff _).2 fun a'' ha'' ↦ ?_) ?_
      · rw [hq_shift]
        by_cases ha''1 : a'' = a₁
        · subst ha''1; simp [ht]
        · split_ifs with h
          · exact False.elim (ha''1 h.2)
          · rw [add_zero]; exact ha₁.2 a'' ha''
      · have hle := le_finsetMax_iff (M.nonempty_admissible s')
          (f := T.qVal (θ₀ + t • e) s') h₂_adm
        rw [hq_shift] at hle
        split_ifs at hle with h
        · exact False.elim (ha_ne h.2.symm)
        · rw [add_zero, hq_eq] at hle; exact hle
    have hmax_ge : ∀ t ≥ (0 : ℝ),
        finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal (θ₀ + t • e) s') =
          T.qVal θ₀ s' a₁ + t := by
      intro t ht
      refine le_antisymm ((finsetMax_le_iff _).2 fun a'' ha'' ↦ ?_) ?_
      · rw [hq_shift]
        by_cases ha''1 : a'' = a₁
        · subst ha''1; simp
        · split_ifs with h
          · exact False.elim (ha''1 h.2)
          · rw [add_zero]; exact (ha₁.2 a'' ha'').trans (le_add_of_nonneg_right ht)
      · have hle := le_finsetMax_iff (M.nonempty_admissible s')
          (f := T.qVal (θ₀ + t • e) s') h₁_adm
        simpa [hq_shift] using hle
    let c₀ : ℝ := φ 0
    let α : ℝ := if D.state i = s' ∧ D.action i = a₁ then 1 else 0
    let p : ℝ := (M.trans (D.state i) (D.action i) s').toReal
    have hc₀ : φ 0 = T.qVal θ₀ (D.state i) (D.action i) -
        ∑ s'' : S, (M.trans (D.state i) (D.action i) s'').toReal *
          finsetMax (M.admissible s'') (M.nonempty_admissible s'') (T.qVal θ₀ s'') := by
      simp [φ, M.constraintMap_apply, M.bellmanResidual_def]
    have hφ_split (t : ℝ) : φ t - φ 0 = α * t - p *
        (finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal (θ₀ + t • e) s') -
          finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ₀ s')) := by
      simp only [φ, M.constraintMap_apply, M.bellmanResidual_def, zero_smul, add_zero]
      rw [hq_shift t (D.state i) (D.action i)]
      have hα_ite : (if D.state i = s' ∧ D.action i = a₁ then t else 0) = α * t := by
        dsimp [α]; split_ifs <;> ring
      rw [hα_ite]
      have hsum_diff :
          (∑ s'' : S, (M.trans (D.state i) (D.action i) s'').toReal *
            finsetMax (M.admissible s'') (M.nonempty_admissible s'') (T.qVal (θ₀ + t • e) s'')) -
          (∑ s'' : S, (M.trans (D.state i) (D.action i) s'').toReal *
            finsetMax (M.admissible s'') (M.nonempty_admissible s'') (T.qVal θ₀ s'')) =
          p * (finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal (θ₀ + t • e) s') -
            finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ₀ s')) := by
        rw [← Finset.sum_sub_distrib,
          Finset.sum_eq_single s' (fun s'' _ hs'' ↦ by rw [hmax_ne t hs'', sub_self])
            (fun h ↦ absurd (Finset.mem_univ s') h),
          mul_sub]
      linarith
    have hleft_eq : ∀ t ∈ Iic (0 : ℝ), φ t = c₀ + α * t := by
      intro t ht
      have hs0 := hφ_split t
      have hm0 : finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ₀ s') =
          T.qVal θ₀ s' a₁ := by
        simpa using hmax_le 0 le_rfl
      rw [hmax_le t ht, hm0, sub_self, mul_zero, sub_zero] at hs0
      linarith
    have hright_eq : ∀ t ∈ Ici (0 : ℝ), φ t = c₀ + (α - p) * t := by
      intro t ht
      have hs0 := hφ_split t
      have hm0 : finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ₀ s') =
          T.qVal θ₀ s' a₁ := by
        simpa using hmax_le 0 le_rfl
      rw [hmax_ge t ht, hm0, add_sub_cancel_left] at hs0
      linarith
    have hd_left : HasDerivWithinAt φ α (Iic 0) 0 := by
      have hl : HasDerivWithinAt (fun t : ℝ ↦ c₀ + α * t) α (Iic 0) 0 := by
        simpa using ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).const_mul α).const_add c₀
      exact hl.congr_of_mem hleft_eq (Set.mem_Iic.2 le_rfl)
    have hd_right : HasDerivWithinAt φ (α - p) (Ici 0) 0 := by
      have hr : HasDerivWithinAt (fun t : ℝ ↦ c₀ + (α - p) * t) (α - p) (Ici 0) 0 := by
        simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_mul (α - p)).const_add c₀
      exact hr.congr_of_mem hright_eq (Set.mem_Ici.2 le_rfl)
    have heq_l : deriv φ 0 = α := by
      rw [← hφ_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0),
        hd_left.derivWithin (uniqueDiffWithinAt_Iic 0)]
    have heq_r : deriv φ 0 = α - p := by
      rw [← hφ_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
        hd_right.derivWithin (uniqueDiffWithinAt_Ici 0)]
    have hp0 : p = 0 := by linarith
    exact hi_pos.ne' hp0
  · intro hsub
    have hex : ∀ s' : S, ∃ a : A, a ∈ finsetArgmax (M.admissible s') (T.qVal θ₀ s') :=
      fun s' ↦ finsetArgmax_nonempty (M.nonempty_admissible s') (T.qVal θ₀ s')
    choose μ hμ using hex
    have huniq : ∀ s' ∈ M.nextStateSupport D, s' ≠ sg →
        ∀ a' ∈ M.admissible s', a' ≠ μ s' → T.qVal θ₀ s' a' < T.qVal θ₀ s' (μ s') := by
      intro s' hs' hns a' ha' hne
      have hle : T.qVal θ₀ s' a' ≤ T.qVal θ₀ s' (μ s') := (hμ s').2 a' ha'
      refine lt_of_le_of_ne hle fun heq ↦ hne ?_
      have ha'_max : a' ∈ finsetArgmax (M.admissible s') (T.qVal θ₀ s') :=
        ⟨ha', fun b hb ↦ by rw [heq]; exact (hμ s').2 b hb⟩
      exact hsub s' hs' hns ha'_max (hμ s')
    exact (T.hasStrictFDerivAt_constraintMap D huniq (fun s' _ _ ↦ (hμ s').1)).differentiableAt

/-- Explicit Jacobian formula (`\label{apd:gradq}`) at any parameter `θ₀` where `G_τ` is
differentiable and `μ` is greedy with respect to `T.qVal θ₀`. -/
theorem fderiv_constraintMap_apply [DecidableEq S] [DecidableEq A] {n : ℕ}
    (D : M.UniqueDataset sg n) {θ₀ : EuclideanSpace ℝ (Fin dΘ)} {μ : S → A}
    (hdiff : DifferentiableAt ℝ (M.constraintMap D T.qVal) θ₀)
    (hμ : ∀ s : S, μ s ∈ finsetArgmax (M.admissible s) (T.qVal θ₀ s)) :
    fderiv ℝ (M.constraintMap D T.qVal) θ₀ = T.linearConstraintCLM D μ := by
  have hsub := (T.differentiableAt_constraintMap_iff D θ₀).1 hdiff
  have huniq : ∀ s' ∈ M.nextStateSupport D, s' ≠ sg →
      ∀ a' ∈ M.admissible s', a' ≠ μ s' → T.qVal θ₀ s' a' < T.qVal θ₀ s' (μ s') := by
    intro s' hs' hns a' ha' hne
    refine lt_of_le_of_ne ((hμ s').2 a' ha') fun heq ↦ hne ?_
    have ha'_max : a' ∈ finsetArgmax (M.admissible s') (T.qVal θ₀ s') :=
      ⟨ha', fun b hb ↦ by rw [heq]; exact (hμ s').2 b hb⟩
    exact hsub s' hs' hns ha'_max (hμ s')
  exact (T.hasStrictFDerivAt_constraintMap D huniq (fun s' _ _ ↦ (hμ s').1)).hasFDerivAt.fderiv

/-- Coordinatewise partial-derivative formula (`\label{apd:gradq}`, `appendix.tex:157`) under
Assumption 1. -/
theorem jacobianMatrix_constraintMap_apply [DecidableEq S] [DecidableEq A] {n : ℕ}
    (hSSP : M.IsSSP sg ag) (D : M.UniqueDataset sg n) {θ₀ : EuclideanSpace ℝ (Fin dΘ)} {μ : S → A}
    (hdiff : DifferentiableAt ℝ (M.constraintMap D T.qVal) θ₀)
    (hμ : ∀ s : S, μ s ∈ finsetArgmax (M.admissible s) (T.qVal θ₀ s))
    (i : Fin n) (k : Fin dΘ) :
    let p := (T.invIdx hSSP k).1.1
    jacobianMatrix (M.constraintMap D T.qVal) θ₀ i k =
      (if k = T.idx (D.ne_goal i) (D.admissible i) then 1 else 0) -
        (M.trans (D.state i) (D.action i) p.1).toReal * (if p.2 = μ p.1 then 1 else 0) := by
  intro p
  rw [jacobianMatrix_apply, T.fderiv_constraintMap_apply D hdiff hμ, T.linearConstraintCLM_apply]
  have hfirst : T.qVal (EuclideanSpace.basisFun (Fin dΘ) ℝ k) (D.state i) (D.action i) =
      if k = T.idx (D.ne_goal i) (D.admissible i) then 1 else 0 := by
    rw [T.qVal_of_ne _ (D.ne_goal i) (D.admissible i)]
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  have hp_ne : p.1 ≠ sg := (T.invIdx hSSP k).2
  have hp_adm : p.2 ∈ M.admissible p.1 := (T.invIdx hSSP k).1.2
  have hsum : (∑ s' : S, (M.trans (D.state i) (D.action i) s').toReal *
        T.qVal (EuclideanSpace.basisFun (Fin dΘ) ℝ k) s' (μ s')) =
      (M.trans (D.state i) (D.action i) p.1).toReal * (if p.2 = μ p.1 then 1 else 0) := by
    rw [Finset.sum_eq_single p.1 (fun s' _ hs' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ p.1) h)]
    · by_cases hact : p.2 = μ p.1
      · rw [ite_eq_left hact, mul_one, ← hact, T.qVal_of_ne _ hp_ne hp_adm]
        have hidx : T.idx hp_ne hp_adm = k := T.idx_invIdx hSSP k
        simp [EuclideanSpace.basisFun_apply]
      · rw [ite_eq_right hact, mul_zero]
        by_cases hμ_adm : μ p.1 ∈ M.admissible p.1
        · rw [T.qVal_of_ne _ hp_ne hμ_adm]
          have hidx_ne : T.idx hp_ne hμ_adm ≠ k := by
            intro heq
            have heq' : T.idx hp_ne hμ_adm = T.idx hp_ne hp_adm :=
              heq.trans (T.idx_invIdx hSSP k).symm
            exact hact (T.idx_injective hp_ne hp_ne hμ_adm hp_adm heq').2.symm
          simp [EuclideanSpace.basisFun_apply, hidx_ne]
        · have h0 : T.qVal (EuclideanSpace.basisFun (Fin dΘ) ℝ k) p.1 (μ p.1) = 0 := by
            rw [T.qVal_def]
            split_ifs with hbad
            · exact False.elim (hμ_adm hbad.2)
            · rfl
          rw [h0, mul_zero]
    · by_cases hs'c : s' ≠ sg ∧ μ s' ∈ M.admissible s'
      · rw [T.qVal_of_ne _ hs'c.1 hs'c.2]
        have hidx_ne : T.idx hs'c.1 hs'c.2 ≠ k := by
          intro heq
          have heq' : T.idx hs'c.1 hs'c.2 = T.idx hp_ne hp_adm :=
            heq.trans (T.idx_invIdx hSSP k).symm
          exact hs' (T.idx_injective hs'c.1 hp_ne hs'c.2 hp_adm heq').1
        simp [EuclideanSpace.basisFun_apply, hidx_ne]
      · have h0 : T.qVal (EuclideanSpace.basisFun (Fin dΘ) ℝ k) s' (μ s') = 0 := by
          rw [T.qVal_def]; split_ifs; rfl
        rw [h0, mul_zero]
  rw [hfirst, hsum]

/-- Special-case check (`appendix.tex:162`): under Assumption 1, the goal Bellman residual
`g_{sg, ag}(θ)` vanishes identically, so its Fréchet derivative at every `θ` is zero. -/
lemma fderiv_bellmanResidual_goal [DecidableEq S] [DecidableEq A]
    (hSSP : M.IsSSP sg ag) (θ : EuclideanSpace ℝ (Fin dΘ)) :
    fderiv ℝ (fun ϑ ↦ M.bellmanResidual T.qVal ϑ sg ag) θ = 0 := by
  have hzero : (fun ϑ ↦ M.bellmanResidual T.qVal ϑ sg ag) = 0 := by
    ext ϑ
    rw [Pi.zero_apply, M.bellmanResidual_def, T.qVal_goal, hSSP.trans_goal]
    have hsum : (∑ s' : S, (PMF.pure sg s').toReal *
        finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal ϑ s')) = 0 := by
      rw [Finset.sum_eq_single sg (fun s' _ hs' ↦ by simp [PMF.pure_apply, hs'])
        (fun h ↦ absurd (Finset.mem_univ sg) h)]
      have hmax0 : finsetMax (M.admissible sg) (M.nonempty_admissible sg) (T.qVal ϑ sg) = 0 := by
        refine le_antisymm ((finsetMax_le_iff _).2 fun a _ ↦ by simp) ?_
        obtain ⟨a₀, ha₀⟩ := M.nonempty_admissible sg
        simpa using le_finsetMax_iff (M.nonempty_admissible sg) (f := T.qVal ϑ sg) ha₀
      simp [hmax0]
    linarith
  rw [hzero]
  simp

/-- The differentiable locus `N^c = {θ | DifferentiableAt ℝ G_τ θ}` is open
(`sections/appendix.tex:305`). -/
theorem isOpen_differentiableAt_constraintMap [DecidableEq S] [DecidableEq A] {n : ℕ}
    (D : M.UniqueDataset sg n) :
    IsOpen {θ : EuclideanSpace ℝ (Fin dΘ) | DifferentiableAt ℝ (M.constraintMap D T.qVal) θ} := by
  rw [isOpen_iff_mem_nhds]
  intro θ₀ hdiff
  have hsub := (T.differentiableAt_constraintMap_iff D θ₀).1 hdiff
  have hex : ∀ s' : S, ∃ a : A, a ∈ finsetArgmax (M.admissible s') (T.qVal θ₀ s') :=
    fun s' ↦ finsetArgmax_nonempty (M.nonempty_admissible s') (T.qVal θ₀ s')
  choose μ hμ using hex
  have huniq : ∀ s' ∈ M.nextStateSupport D, s' ≠ sg →
      ∀ a' ∈ M.admissible s', a' ≠ μ s' → T.qVal θ₀ s' a' < T.qVal θ₀ s' (μ s') := by
    intro s' hs' hns a' ha' hne
    refine lt_of_le_of_ne ((hμ s').2 a' ha') fun heq ↦ hne ?_
    exact hsub s' hs' hns ⟨ha', fun b hb ↦ by rw [heq]; exact (hμ s').2 b hb⟩ (hμ s')
  have hev := T.constraintMap_eventuallyEq_linearConstraintCLM D huniq (fun s' _ _ ↦ (hμ s').1)
  obtain ⟨U, hU_sub, hU_open, hθ₀_U⟩ := eventually_nhds_iff.1 hev
  refine Filter.mem_of_superset (hU_open.mem_nhds hθ₀_U) fun θ hθU ↦ ?_
  have hevθ : M.constraintMap D T.qVal =ᶠ[𝓝 θ] T.linearConstraintCLM D μ :=
    Filter.mem_of_superset (hU_open.mem_nhds hθU) hU_sub
  exact ((T.linearConstraintCLM D μ).hasStrictFDerivAt.congr_of_eventuallyEq
    hevθ.symm).differentiableAt

end TabularQ

end FiniteMDP

end TabularGradientAndDifferentiability

section CompiledErratumCounterexample

/-- Concrete 3-state, 2-action SSP witnessing the overstatement in `sections/appendix.tex:147,242`:
state `2` is the goal state, state `0` transitions to goal `2` with reward `-1` under unique
admissible action `0`, and state `1` is a non-goal state outside `\mathcal{S}^{\mathcal{D}_\tau}`
with two admissible actions `{0, 1}` both transitioning to goal `2` with reward `-1`. -/
def erratumMDP : FiniteMDP (Fin 3) (Fin 2) where
  admissible s := match s with
    | 0 => {0}
    | 1 => {0, 1}
    | 2 => {0}
  nonempty_admissible s := by fin_cases s <;> decide
  trans _ _ := PMF.pure 2
  reward s _ := if s = 2 then Measure.dirac 0 else Measure.dirac (-1)
  reward_isProb s _ := by split_ifs <;> infer_instance
  reward_integrable s _ := by
    split_ifs <;> exact integrable_dirac (f := (id : ℝ → ℝ)) (by simp)
  init := PMF.pure 0

lemma erratumMDP_isSSP : erratumMDP.IsSSP 2 0 where
  admissible_goal := rfl
  trans_goal := rfl
  reward_goal := by simp [erratumMDP]
  unique_goal s' _ htrans _ := by
    fin_cases s'
    · exfalso
      have h1 : (PMF.pure (2 : Fin 3)) 2 = (PMF.pure (0 : Fin 3)) 2 :=
        congrFun (congrArg (⇑) htrans) 2
      simp [PMF.pure_apply] at h1
    · exfalso
      have h1 : (PMF.pure (2 : Fin 3)) 2 = (PMF.pure (1 : Fin 3)) 2 :=
        congrFun (congrArg (⇑) htrans) 2
      simp [PMF.pure_apply] at h1
    · rfl

lemma erratumMDP_hasAssumption2 : erratumMDP.HasAssumption2 2 := by
  have hall_prop : ∀ μ : Fin 3 → Fin 2, erratumMDP.IsAdmissibleDetPolicy μ →
      erratumMDP.IsProperDetPolicy 2 μ := by
    intro μ hμ
    refine ⟨hμ, fun s₀ ↦ tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ ?_⟩
    have h1 : (erratumMDP.stateKernel (detPolicy μ) ^ 1) s₀ {2} = 1 := by
      rw [pow_one, FiniteMDP.stateKernel_detPolicy_apply_singleton]
      simp [erratumMDP, PMF.pure_apply]
    have hle := erratumMDP_isSSP.stateKernel_pow_goal_le_of_le
      ((erratumMDP.isAdmissiblePolicy_detPolicy_iff μ).2 hμ) ht s₀
    rw [h1] at hle
    have hprob : (erratumMDP.stateKernel (detPolicy μ) ^ t) s₀ {2} = 1 :=
      le_antisymm prob_le_one hle
    simp [hprob]
  refine ⟨⟨fun _ ↦ 0, hall_prop _ fun s ↦ by fin_cases s <;> decide⟩, ?_⟩
  intro μ ⟨hμ, hnp⟩
  exact False.elim (hnp (hall_prop μ hμ))

/-- Dataset containing only `(0, 0)`, so `nextStateSupport = {2}` and state `1` is unvisited. -/
def erratumDataset : erratumMDP.UniqueDataset 2 1 where
  state _ := 0
  action _ := 0
  ne_goal _ := by decide
  admissible _ := by decide
  pairwise_ne _ _ _ := Subsingleton.elim _ _

/-- Index map from admissible pairs of `erratumMDP` to `Fin 4`. -/
def erratumPairToFin (p : erratumMDP.AdmissiblePair) : Fin 4 :=
  match p.1 with
  | (0, 0) => 0
  | (1, 0) => 1
  | (1, 1) => 2
  | _ => 3

/-- Inverse map from `Fin 4` to admissible pairs of `erratumMDP`. -/
def erratumFinToPair (k : Fin 4) : erratumMDP.AdmissiblePair :=
  match k with
  | 0 => ⟨(0, 0), by decide⟩
  | 1 => ⟨(1, 0), by decide⟩
  | 2 => ⟨(1, 1), by decide⟩
  | 3 => ⟨(2, 0), by decide⟩

/-- Explicit tabular index bijection for `erratumMDP` mapping `(2, 0)` to `Fin.last 3`. -/
def erratumTabularQ : erratumMDP.TabularQ 2 0 3 where
  ν :=
    { toFun := erratumPairToFin
      invFun := erratumFinToPair
      left_inv := by
        rintro ⟨⟨s, a⟩, ha⟩
        fin_cases s <;> fin_cases a
        · rfl
        · exfalso; simp [erratumMDP] at ha
        · rfl
        · rfl
        · rfl
        · exfalso; simp [erratumMDP] at ha
      right_inv := by
        intro k
        fin_cases k <;> rfl }
  ag_admissible := by decide
  ν_goal := rfl

/-- Parameter `θ = (-1, 0, 0)` in `bellmanFiber G_τ \bar{r}` at which `G_τ` is differentiable
despite a non-singleton `argmax` at state `1 ∉ \mathcal{S}^{\mathcal{D}_\tau}`. -/
def erratumTheta : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-1, 0, 0]

/-- Counterexample to `sections/appendix.tex:147,242` (`arXiv:2606.04845v1`): `erratumMDP` satisfies
Assumptions 1 and 2, `erratumTheta ∈ \mathcal{O}_τ^{\bar{r}}`, and `G_τ` is differentiable at
`erratumTheta`, yet `\argmax_{a ∈ A_1} Q_{erratumTheta}(1, a) = {0, 1}` is not a singleton. -/
theorem erratumMDP_differentiable_at_theta_with_nonSingleton_argmax :
    erratumMDP.IsSSP 2 0 ∧
      erratumMDP.HasAssumption2 2 ∧
      erratumTheta ∈ bellmanFiber
        (erratumMDP.constraintMap erratumDataset erratumTabularQ.qVal)
        (erratumMDP.datasetMeanReward erratumDataset) ∧
      DifferentiableAt ℝ
        (erratumMDP.constraintMap erratumDataset erratumTabularQ.qVal) erratumTheta ∧
      ¬ (finsetArgmax (erratumMDP.admissible 1)
        (erratumTabularQ.qVal erratumTheta 1)).Subsingleton := by
  refine ⟨erratumMDP_isSSP, erratumMDP_hasAssumption2, ?_, ?_, ?_⟩
  · have hfib : erratumMDP.constraintMap erratumDataset erratumTabularQ.qVal erratumTheta =
        erratumMDP.datasetMeanReward erratumDataset := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [FiniteMDP.constraintMap_apply, FiniteMDP.bellmanResidual_def,
        erratumTabularQ.qVal_of_ne _ (erratumDataset.ne_goal 0) (erratumDataset.admissible 0)]
      have hsum : (∑ s' : Fin 3, (erratumMDP.trans (erratumDataset.state 0)
            (erratumDataset.action 0) s').toReal *
          finsetMax (erratumMDP.admissible s') (erratumMDP.nonempty_admissible s')
            (erratumTabularQ.qVal erratumTheta s')) = 0 := by
        rw [Finset.sum_eq_single 2 (fun s' _ hs' ↦ by
            simp [erratumMDP, PMF.pure_apply, hs'])
          (fun h ↦ absurd (Finset.mem_univ (2 : Fin 3)) h)]
        have hmax0 : finsetMax (erratumMDP.admissible 2) (erratumMDP.nonempty_admissible 2)
            (erratumTabularQ.qVal erratumTheta 2) = 0 := by
          refine le_antisymm ((finsetMax_le_iff _).2 fun a _ ↦ by simp) ?_
          obtain ⟨a₀, ha₀⟩ := erratumMDP.nonempty_admissible 2
          simpa using le_finsetMax_iff (erratumMDP.nonempty_admissible 2)
            (f := erratumTabularQ.qVal erratumTheta 2) ha₀
        simp [hmax0]
      have hidx0 : erratumTabularQ.idx (erratumDataset.ne_goal 0) (erratumDataset.admissible 0) =
          0 := by
        ext; rfl
      have hmean :
          erratumMDP.meanReward (erratumDataset.state 0) (erratumDataset.action 0) = -1 := by
        rw [FiniteMDP.meanReward_def]
        simp [erratumMDP, erratumDataset]
      rw [hsum, sub_zero, hidx0]
      change (erratumTheta 0 : ℝ) = erratumMDP.meanReward _ _
      rw [hmean]
      rfl
    exact hfib
  · rw [erratumTabularQ.differentiableAt_constraintMap_iff erratumDataset]
    intro s' hs' hns
    obtain ⟨i, hi⟩ := (erratumMDP.mem_nextStateSupport_iff erratumDataset).1 hs'
    exfalso
    apply hns
    by_contra hne
    have h0 : (erratumMDP.trans (erratumDataset.state i) (erratumDataset.action i) s').toReal =
        0 := by
      simp [erratumMDP, PMF.pure_apply, hne]
    linarith
  · intro hsub
    have hidx10 : erratumTabularQ.idx (s := (1 : Fin 3)) (a := (0 : Fin 2))
        (by decide) (by decide) = 1 := by
      ext; rfl
    have hidx11 : erratumTabularQ.idx (s := (1 : Fin 3)) (a := (1 : Fin 2))
        (by decide) (by decide) = 2 := by
      ext; rfl
    have h10 : erratumTabularQ.qVal erratumTheta 1 0 = 0 := by
      rw [erratumTabularQ.qVal_of_ne _ (by decide) (by decide), hidx10]
      rfl
    have h11 : erratumTabularQ.qVal erratumTheta 1 1 = 0 := by
      rw [erratumTabularQ.qVal_of_ne _ (by decide) (by decide), hidx11]
      rfl
    have h0 : (0 : Fin 2) ∈
        finsetArgmax (erratumMDP.admissible 1) (erratumTabularQ.qVal erratumTheta 1) := by
      refine ⟨by decide, fun b hb ↦ ?_⟩
      fin_cases b <;> simp [h10, h11]
    have h1 : (1 : Fin 2) ∈
        finsetArgmax (erratumMDP.admissible 1) (erratumTabularQ.qVal erratumTheta 1) := by
      refine ⟨by decide, fun b hb ↦ ?_⟩
      fin_cases b <;> simp [h10, h11]
    exact absurd (hsub h0 h1) (by decide)

end CompiledErratumCounterexample

section Lemma6BellmanHomogeneousUniqueness

private lemma tendsto_sum_finset {ι : Type*} (t : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ t, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ t, f i n) atTop (𝓝 (∑ i ∈ t, l i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Lemma 5 (`\label{lem:bellmanfirstpart}`)**: for any proper deterministic stationary policy `μ`
in an SSP satisfying Assumption 1, the homogeneous fixed-point equation
`Q(s, a) = ∑_{s' ≠ s^g} p^S(s' | s, a) Q(s', μ(s'))` on `(S \ {s^g}) ⊗ A` has the unique
solution `Q ≡ 0`. -/
theorem unique_zero_of_proper_bellman [DecidableEq S] {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) (Q : S → A → ℝ)
    (hQ : ∀ s : S, s ≠ sg → ∀ a ∈ M.admissible s,
      Q s a = ∑ s' ∈ Finset.univ.erase sg, (M.trans s a s').toReal * Q s' (μ s')) :
    ∀ s : S, s ≠ sg → ∀ a ∈ M.admissible s, Q s a = 0 := by
  let V : S → ℝ := fun s ↦ if s = sg then 0 else Q s (μ s)
  have hV_step : ∀ s : S, V s = ∑ s' : S, (M.trans s (μ s) s').toReal * V s' := by
    intro s
    by_cases hs : s = sg
    · subst hs
      have hμg : μ s = ag := by
        have hm := hμ.1 s
        rw [hSSP.admissible_goal, Finset.mem_singleton] at hm
        exact hm
      simp only [V, ↓reduceIte, hμg, hSSP.trans_goal]
      rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [PMF.pure_apply, hs'])
        (fun h ↦ absurd (Finset.mem_univ s) h)]
      simp
    · rw [← Finset.sum_erase_add (Finset.univ : Finset S)
        (fun s' ↦ (M.trans s (μ s) s').toReal * V s') (Finset.mem_univ sg)]
      have hsg : (M.trans s (μ s) sg).toReal * V sg = 0 := by simp [V]
      rw [hsg, add_zero]
      have hVs : V s = Q s (μ s) := ite_eq_right hs
      rw [hVs, hQ s hs (μ s) (hμ.1 s)]
      refine Finset.sum_congr rfl fun s' hs' ↦ ?_
      dsimp only [V]
      rw [ite_eq_right (Finset.mem_erase.1 hs').1]
  have hV_iter : ∀ (k : ℕ) (s : S),
      V s = ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ k) s {s'}).toReal * V s' := by
    intro k
    induction k with
    | zero =>
      intro s
      exact (M.sum_stateKernel_pow_zero (detPolicy μ) s V).symm
    | succ k ih =>
      intro s
      rw [hV_step s]
      have ih_rw : (∑ s' : S, (M.trans s (μ s) s').toReal * V s') =
          ∑ s' : S, (M.trans s (μ s) s').toReal *
            ∑ s'' : S, ((M.stateKernel (detPolicy μ) ^ k) s' {s''}).toReal * V s'' :=
        Finset.sum_congr rfl fun s' _ ↦ congrArg _ (ih s')
      rw [ih_rw]
      calc ∑ s' : S, (M.trans s (μ s) s').toReal *
            ∑ s'' : S, ((M.stateKernel (detPolicy μ) ^ k) s' {s''}).toReal * V s''
          = ∑ s' : S, ∑ s'' : S, (M.trans s (μ s) s').toReal *
              ((M.stateKernel (detPolicy μ) ^ k) s' {s''}).toReal * V s'' := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s'' _ ↦ by ring
        _ = ∑ s'' : S, (∑ s' : S, (M.trans s (μ s) s').toReal *
              ((M.stateKernel (detPolicy μ) ^ k) s' {s''}).toReal) * V s'' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s'' _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ∑ s'' : S, ((M.stateKernel (detPolicy μ) ^ (k + 1)) s {s''}).toReal * V s'' := by
            refine Finset.sum_congr rfl fun s'' _ ↦ ?_
            rw [stateKernel_pow_succ_apply, statePMF_detPolicy]
  have hV_zero : ∀ s : S, V s = 0 := by
    intro s
    have htail : Tendsto (fun k : ℕ ↦
        ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ k) s {s'}).toReal * V s') atTop (𝓝 0) := by
      have heach : ∀ s' : S, Tendsto (fun k : ℕ ↦
          ((M.stateKernel (detPolicy μ) ^ k) s {s'}).toReal * V s') atTop (𝓝 0) := by
        intro s'
        by_cases hs' : s' = sg
        · subst hs'; simp [V]
        · have hzero : Tendsto (fun k : ℕ ↦
              ((M.stateKernel (detPolicy μ) ^ k) s {s'}).toReal) atTop (𝓝 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hμ.2 s))
              (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
            have htot : ∑ x : S, ((M.stateKernel (detPolicy μ) ^ k) s {x}).toReal = 1 := by
              rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
              simp [measure_univ]
            have hsub : ({s', sg} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (f := fun x ↦ ((M.stateKernel (detPolicy μ) ^ k) s {x}).toReal)
              (fun _ _ _ ↦ ENNReal.toReal_nonneg)
            rw [Finset.sum_pair hs', htot] at hle
            linarith
          simpa using hzero.mul_const (V s')
      simpa using tendsto_sum_finset Finset.univ fun s' _ ↦ heach s'
    have hconst : Tendsto (fun _ : ℕ ↦ V s) atTop (𝓝 (V s)) := tendsto_const_nhds
    have hlim : Tendsto (fun _ : ℕ ↦ V s) atTop (𝓝 0) := by
      simpa only [← hV_iter _ s] using htail
    exact tendsto_nhds_unique hconst hlim
  intro s hs a ha
  rw [hQ s hs a ha]
  refine Finset.sum_eq_zero fun s' hs' ↦ ?_
  have hs'_ne : s' ≠ sg := (Finset.mem_erase.1 hs').1
  have hQ0 : Q s' (μ s') = 0 := by
    have h0 := hV_zero s'
    dsimp only [V] at h0
    rwa [ite_eq_right hs'_ne] at h0
  simp [hQ0]

end FiniteMDP

end Lemma6BellmanHomogeneousUniqueness

end Papers.arxiv_2606_04845

end
end
