module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.PolicyEvaluationMDP
public import Papers.arxiv_2601_00151.QLearningDiscretization

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Tabular Q-Learning Convergence under Discretization (Section 3.2, Theorem 2)

Formalizes the quantization equivalence between linear Q-learning (`qLearningLinearIter`) on
indicator bases (`discBasis`) and discretized tabular Q-learning (`tabularQIter`) with
`visitStepSize`, the $\ell^\infty$ contraction and unique fixed point `optQValue` of the
stationary regime optimal Q-Bellman operator, and Theorem 2 (`tabularQIter_ae_tendsto`) under
bounded stage costs from Section 3.2 of `arXiv:2601.00151v1`, under standard Lean axioms.
Counterexamples and the concrete non-Markov 6-cycle witness live in `QLearningTabularWitness`.

## Main declarations

- `Papers.«arxiv-2601.00151».quantizeIndex`,
  `Papers.«arxiv-2601.00151».qLearningLinearIter_discBasis_eq_tabularQIter`,
  `Papers.«arxiv-2601.00151».qLearningLinearIter_discBasis_visitStepSize_eq_tabularQIter`:
  bin quantization map and coordinatewise equivalence of discretized linear Q-learning and
  `tabularQIter`.
- `Papers.«arxiv-2601.00151».contractingWith_optQBellmanFun`,
  `Papers.«arxiv-2601.00151».optQValue`: $\ell^\infty$ contraction and unique optimal Q-value
  function on finite state-action spaces.
- `Papers.«arxiv-2601.00151».tabularQIter_ae_tendsto`: Theorem 2 almost-sure convergence of
  discretized tabular Q-learning to the stationary regime optimal Q-values under bounded costs.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 3.2
  (`\label{disc_sec}`).

## Formalization notes

Theorem 2 states Cesàro convergence only for bounded measurable test functions without assuming
boundedness (or uniform integrability) of $C_t$; see `QLearningTabularWitness` and
`Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Quantization Map and Equivalence with Linear Q-Learning -/

section QuantizationEquivalence

/-- Bin index assigned to `x : X` by a covering partition `{B i}_{i < M}`. -/
noncomputable def quantizeIndex {X : Type*} {M : ℕ} (B : Fin M → Set X)
    (hcov : (⋃ i, B i) = Set.univ) (x : X) : Fin M :=
  Classical.choose (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x))

theorem mem_quantizeIndex {X : Type*} {M : ℕ} (B : Fin M → Set X)
    (hcov : (⋃ i, B i) = Set.univ) (x : X) :
    x ∈ B (quantizeIndex B hcov x) :=
  Classical.choose_spec (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x))

theorem quantizeIndex_eq_iff {X : Type*} {M : ℕ} {B : Fin M → Set X}
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hcov : (⋃ i, B i) = Set.univ) {x : X} {i : Fin M} :
    quantizeIndex B hcov x = i ↔ x ∈ B i := by
  refine ⟨fun h ↦ h ▸ mem_quantizeIndex B hcov x, fun hxi ↦ ?_⟩
  by_contra hne
  exact (hdisj hne).le_bot ⟨mem_quantizeIndex B hcov x, hxi⟩

private lemma tabularQIter_congr_at {Ω S_hat U_hat : Type*} [Fintype U_hat] [Nonempty U_hat]
    {α₁ α₂ : ℕ → S_hat × U_hat → Ω → ℝ} {β : ℝ} {Q₀ : Ω → S_hat → U_hat → ℝ}
    {sHat : ℕ → Ω → S_hat} {uHat : ℕ → Ω → U_hat} {cProc : ℕ → Ω → ℝ} {ω : Ω}
    (hα : ∀ t xu, α₁ t xu ω = α₂ t xu ω) (t : ℕ) :
    tabularQIter α₁ β Q₀ sHat uHat cProc t ω = tabularQIter α₂ β Q₀ sHat uHat cProc t ω := by
  induction t with
  | zero => rw [tabularQIter_zero, tabularQIter_zero]
  | succ t ih =>
    ext s_i u_j
    rw [tabularQIter_succ, tabularQIter_succ]
    dsimp only
    rw [ih, hα t (s_i, u_j)]

/-- Equivalence between `qLearningLinearIter` on rectangular partition indicator features
`discBasis A` and `tabularQIter` on the quantized index processes `(sHat, uHat)`. -/
theorem qLearningLinearIter_discBasis_eq_tabularQIter {Ω S U : Type*} [MeasurableSpace S]
    [MeasurableSpace U] {M_s M_u : ℕ} [NeZero M_u] {Bs : Fin M_s → Set S}
    {Bu : Fin M_u → Set U} (hBs : IsMeasurablePartition Bs) (hBu : IsMeasurablePartition Bu)
    (hBu_ne : ∀ j : Fin M_u, (Bu j).Nonempty) {A : Fin (M_s * M_u) → Set (S × U)}
    (hA : ∀ i j, A (finProdFinEquiv (i, j)) = Bs i ×ˢ Bu j)
    (β : ℝ) (αSeq : ℕ → ℝ) (θ₀ : Ω → EuclideanSpace ℝ (Fin (M_s * M_u)))
    (sProc : ℕ → Ω → S) (uProc : ℕ → Ω → U) (cProc : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (i : Fin M_s) (j : Fin M_u) :
    let hcovS := (isMeasurablePartition_iff.mp hBs).2.2
    let hcovU := (isMeasurablePartition_iff.mp hBu).2.2
    let sHat : ℕ → Ω → Fin M_s := fun k ω' ↦ quantizeIndex Bs hcovS (sProc k ω')
    let uHat : ℕ → Ω → Fin M_u := fun k ω' ↦ quantizeIndex Bu hcovU (uProc k ω')
    let αRate : ℕ → Fin M_s × Fin M_u → Ω → ℝ :=
      fun k xu ω' ↦ if (sHat k ω', uHat k ω') = xu then αSeq k else 0
    let Q₀ : Ω → Fin M_s → Fin M_u → ℝ := fun ω' i' j' ↦ (θ₀ ω').ofLp (finProdFinEquiv (i', j'))
    (qLearningLinearIter (discBasis A) β αSeq θ₀ sProc uProc cProc t ω).ofLp
        (finProdFinEquiv (i, j)) =
      tabularQIter αRate β Q₀ sHat uHat cProc t ω i j := by
  classical
  have hdisjS := (isMeasurablePartition_iff.mp hBs).2.1
  have hcovS := (isMeasurablePartition_iff.mp hBs).2.2
  have hdisjU := (isMeasurablePartition_iff.mp hBu).2.1
  have hcovU := (isMeasurablePartition_iff.mp hBu).2.2
  let sHat : ℕ → Ω → Fin M_s := fun k ω' ↦ quantizeIndex Bs hcovS (sProc k ω')
  let uHat : ℕ → Ω → Fin M_u := fun k ω' ↦ quantizeIndex Bu hcovU (uProc k ω')
  let αRate : ℕ → Fin M_s × Fin M_u → Ω → ℝ :=
    fun k xu ω' ↦ if (sHat k ω', uHat k ω') = xu then αSeq k else 0
  let Q₀ : Ω → Fin M_s → Fin M_u → ℝ := fun ω' i' j' ↦ (θ₀ ω').ofLp (finProdFinEquiv (i', j'))
  have hmemA : ∀ (s : S) (u : U) (k : Fin (M_s * M_u)),
      (s, u) ∈ A k ↔ k = finProdFinEquiv (quantizeIndex Bs hcovS s, quantizeIndex Bu hcovU u) := by
    intro s u k; obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective k
    rw [hA p.1 p.2, Set.mem_prod, ← quantizeIndex_eq_iff hdisjS hcovS,
      ← quantizeIndex_eq_iff hdisjU hcovU, finProdFinEquiv.apply_eq_iff_eq, Prod.ext_iff,
      eq_comm (a := p.1), eq_comm (a := p.2)]
  have hlin : ∀ (θ : EuclideanSpace ℝ (Fin (M_s * M_u))) (s : S) (u : U),
      linearApprox (discBasis A) θ (s, u) =
        θ.ofLp (finProdFinEquiv (quantizeIndex Bs hcovS s, quantizeIndex Bu hcovU u)) := by
    intro θ s u
    rw [linearApprox_eq_sum,
      Finset.sum_eq_single (finProdFinEquiv (quantizeIndex Bs hcovS s, quantizeIndex Bu hcovU u))]
    · rw [discBasis_apply, Set.indicator_of_mem ((hmemA s u _).mpr rfl), mul_one]
    · intro k _ hk; rw [discBasis_apply, Set.indicator_of_notMem (fun h ↦ hk ((hmemA s u k).mp h)),
        mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hmin : ∀ (θ : EuclideanSpace ℝ (Fin (M_s * M_u))) (s : S),
      sInf (Set.range fun v : U ↦ linearApprox (discBasis A) θ (s, v)) =
        Finset.univ.inf' Finset.univ_nonempty fun j' : Fin M_u ↦
          θ.ofLp (finProdFinEquiv (quantizeIndex Bs hcovS s, j')) := by
    intro θ s
    have hrange : (Set.range fun v : U ↦ linearApprox (discBasis A) θ (s, v)) =
        Set.range fun j' : Fin M_u ↦ θ.ofLp (finProdFinEquiv (quantizeIndex Bs hcovS s, j')) := by
      ext y; constructor
      · rintro ⟨v, rfl⟩; exact ⟨quantizeIndex Bu hcovU v, (hlin θ s v).symm⟩
      · rintro ⟨j', rfl⟩; obtain ⟨v, hv⟩ := hBu_ne j'
        refine ⟨v, (hlin θ s v).trans ?_⟩; rw [(quantizeIndex_eq_iff hdisjU hcovU).mpr hv]
    rw [hrange]
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨j', rfl⟩; exact Finset.inf'_le _ (Finset.mem_univ j')))
    exact (Finset.le_inf'_iff _ _).mpr fun j' _ ↦
      csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨j', rfl⟩
  suffices hforall : ∀ t i' j',
      (qLearningLinearIter (discBasis A) β αSeq θ₀ sProc uProc cProc t ω).ofLp
          (finProdFinEquiv (i', j')) =
        tabularQIter αRate β Q₀ sHat uHat cProc t ω i' j' from hforall t i j
  intro t; induction t with
  | zero => intro i' j'; simp [Q₀]
  | succ t ih =>
    intro i' j'; rw [qLearningLinearIter_succ, tabularQIter_succ]; dsimp only
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, featureVec_ofLp, discBasis_apply]
    rw [hlin, hmin]
    have hV : (Finset.univ.inf' Finset.univ_nonempty fun j'' ↦
        (qLearningLinearIter (discBasis A) β αSeq θ₀ sProc uProc cProc t ω).ofLp
          (finProdFinEquiv (sHat (t + 1) ω, j''))) =
        Finset.univ.inf' Finset.univ_nonempty fun j'' ↦
          tabularQIter αRate β Q₀ sHat uHat cProc t ω (sHat (t + 1) ω) j'' := by
      congr 1; ext j''; exact ih (sHat (t + 1) ω) j''
    rw [hV, ih (sHat t ω) (uHat t ω), ih i' j']
    by_cases hhit : (sHat t ω, uHat t ω) = (i', j')
    · rw [Set.indicator_of_mem ((hmemA _ _ _).mpr (congrArg finProdFinEquiv hhit.symm)), mul_one]
      simp [αRate, hhit]
    · have hnmem : (sProc t ω, uProc t ω) ∉ A (finProdFinEquiv (i', j')) := by
        rw [hmemA, finProdFinEquiv.apply_eq_iff_eq]; exact Ne.symm hhit
      simp [αRate, hhit, Set.indicator_of_notMem hnmem]

/-- Pathwise specialization of `qLearningLinearIter_discBasis_eq_tabularQIter` to the visit-count
learning rate `visitStepSize`. -/
theorem qLearningLinearIter_discBasis_visitStepSize_eq_tabularQIter {Ω S U : Type*}
    [MeasurableSpace S] [MeasurableSpace U] {M_s M_u : ℕ} [NeZero M_u]
    {Bs : Fin M_s → Set S} {Bu : Fin M_u → Set U} (hBs : IsMeasurablePartition Bs)
    (hBu : IsMeasurablePartition Bu) (hBu_ne : ∀ j : Fin M_u, (Bu j).Nonempty)
    {A : Fin (M_s * M_u) → Set (S × U)}
    (hA : ∀ i j, A (finProdFinEquiv (i, j)) = Bs i ×ˢ Bu j)
    (β : ℝ) (θ₀ : Ω → EuclideanSpace ℝ (Fin (M_s * M_u)))
    (sProc : ℕ → Ω → S) (uProc : ℕ → Ω → U) (cProc : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (i : Fin M_s) (j : Fin M_u) :
    let hcovS := (isMeasurablePartition_iff.mp hBs).2.2
    let hcovU := (isMeasurablePartition_iff.mp hBu).2.2
    let sHat : ℕ → Ω → Fin M_s := fun k ω' ↦ quantizeIndex Bs hcovS (sProc k ω')
    let uHat : ℕ → Ω → Fin M_u := fun k ω' ↦ quantizeIndex Bu hcovU (uProc k ω')
    let αSeq_ω : ℕ → ℝ := fun k ↦ visitStepSize sHat uHat k (sHat k ω, uHat k ω) ω
    let Q₀ : Ω → Fin M_s → Fin M_u → ℝ := fun ω' i' j' ↦ (θ₀ ω').ofLp (finProdFinEquiv (i', j'))
    (qLearningLinearIter (discBasis A) β αSeq_ω θ₀ sProc uProc cProc t ω).ofLp
        (finProdFinEquiv (i, j)) =
      tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω i j := by
  intro hcovS hcovU sHat uHat αSeq_ω Q₀
  rw [qLearningLinearIter_discBasis_eq_tabularQIter hBs hBu hBu_ne hA]
  refine congrFun (congrFun (tabularQIter_congr_at (fun k xu ↦ ?_) t) i) j
  dsimp only [αSeq_ω]
  change (if (sHat k ω, uHat k ω) = xu then
    visitStepSize sHat uHat k (sHat k ω, uHat k ω) ω else 0) = visitStepSize sHat uHat k xu ω
  rw [visitStepSize_def (t := k) (xu := xu)]
  split_ifs with h
  · rw [visitStepSize_def]; split_ifs with h2
    · rw [h]
    · exact False.elim (h2 rfl)
  · rfl

end QuantizationEquivalence

/-! ### Stationary Optimal Q-Bellman Contraction on Finite Discretized Spaces -/

section DiscretizedBellmanFixedPoint

private lemma sInf_range_eq_finset_inf' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    sInf (Set.range f) = Finset.univ.inf' Finset.univ_nonempty f := by
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty f) ?_)
  · exact (Finset.le_inf'_iff _ _).mpr fun v _ ↦
      csInf_le (Set.Finite.bddBelow (Set.finite_range f)) ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩; exact Finset.inf'_le f (Finset.mem_univ v)

/-- On finite state-action spaces `S_hat × U_hat` (`Nonempty U_hat`), `optQBellmanFun` is a
`β`-contraction in the supremum norm on `S_hat × U_hat → ℝ` for `0 ≤ β < 1`. -/
theorem contractingWith_optQBellmanFun {S_hat U_hat : Type*} [Fintype S_hat] [Fintype U_hat]
    [Nonempty U_hat] [MeasurableSpace S_hat] [MeasurableSingletonClass S_hat]
    [MeasurableSpace U_hat]
    (c : S_hat → U_hat → ℝ) (η : Kernel (S_hat × U_hat) S_hat) [IsMarkovKernel η]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith (⟨β, hβ₀⟩ : ℝ≥0) (optQBellmanFun c η β) := by
  refine ⟨Subtype.mk_lt_mk.mpr hβ₁, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  change ‖optQBellmanFun c η β g₁ - optQBellmanFun c η β g₂‖ ≤ β * ‖g₁ - g₂‖
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hβ₀ (norm_nonneg (g₁ - g₂)))).mpr fun su ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_optQBellmanFun_sub_le c η hβ₀
    (fun s₁ ↦ Set.Finite.bddBelow (Set.finite_range _))
    (fun s₁ ↦ Set.Finite.bddBelow (Set.finite_range _))
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun su' ↦ by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (g₁ - g₂) su') su

/-- Unique optimal Q-value function $Q^* : \hat{S} \times \hat{U} \to \mathbb{R}$ as the Banach
fixed point of `optQBellmanFun c η β`. -/
noncomputable def optQValue {S_hat U_hat : Type*} [Fintype S_hat] [Fintype U_hat] [Nonempty U_hat]
    [MeasurableSpace S_hat] [MeasurableSingletonClass S_hat] [MeasurableSpace U_hat]
    (c : S_hat → U_hat → ℝ) (η : Kernel (S_hat × U_hat) S_hat) [IsMarkovKernel η]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : S_hat) (u : U_hat) : ℝ :=
  (contractingWith_optQBellmanFun c η hβ₀ hβ₁).fixedPoint (optQBellmanFun c η β) (s, u)

theorem optQValue_def {S_hat U_hat : Type*} [Fintype S_hat] [Fintype U_hat] [Nonempty U_hat]
    [MeasurableSpace S_hat] [MeasurableSingletonClass S_hat] [MeasurableSpace U_hat]
    (c : S_hat → U_hat → ℝ) (η : Kernel (S_hat × U_hat) S_hat) [IsMarkovKernel η]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : S_hat) (u : U_hat) :
    optQValue c η hβ₀ hβ₁ s u =
      (contractingWith_optQBellmanFun c η hβ₀ hβ₁).fixedPoint (optQBellmanFun c η β) (s, u) := by
  rfl

/-- Fixed-point equation $T Q^* = Q^*$ for `optQValue`. -/
theorem optQBellmanFun_optQValue {S_hat U_hat : Type*} [Fintype S_hat] [Fintype U_hat]
    [Nonempty U_hat] [MeasurableSpace S_hat] [MeasurableSingletonClass S_hat]
    [MeasurableSpace U_hat] (c : S_hat → U_hat → ℝ)
    (η : Kernel (S_hat × U_hat) S_hat) [IsMarkovKernel η] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    optQBellmanFun c η β (Function.uncurry (optQValue c η hβ₀ hβ₁)) =
      Function.uncurry (optQValue c η hβ₀ hβ₁) := by
  have hun : Function.uncurry (optQValue c η hβ₀ hβ₁) =
      (contractingWith_optQBellmanFun c η hβ₀ hβ₁).fixedPoint (optQBellmanFun c η β) := by
    ext ⟨s, u⟩; exact optQValue_def c η hβ₀ hβ₁ s u
  rw [hun]
  exact (contractingWith_optQBellmanFun c η hβ₀ hβ₁).fixedPoint_isFixedPt

/-- Pointwise optimal Bellman equation for `optQValue` written as a finite sum over next states. -/
theorem optQValue_eq {S_hat U_hat : Type*} [Fintype S_hat] [Fintype U_hat] [Nonempty U_hat]
    [MeasurableSpace S_hat] [MeasurableSingletonClass S_hat] [MeasurableSpace U_hat]
    (c : S_hat → U_hat → ℝ) (η : Kernel (S_hat × U_hat) S_hat) [IsMarkovKernel η]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : S_hat) (u : U_hat) :
    optQValue c η hβ₀ hβ₁ s u = c s u + β * ∑ s₁ : S_hat, (η (s, u)).real {s₁} *
      Finset.univ.inf' Finset.univ_nonempty (fun v ↦ optQValue c η hβ₀ hβ₁ s₁ v) := by
  have hfix := congrFun (optQBellmanFun_optQValue c η hβ₀ hβ₁) (s, u)
  rw [optQBellmanFun_apply] at hfix
  simp only [Function.uncurry_apply_pair, sInf_range_eq_finset_inf'] at hfix
  rw [← hfix, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- Uniqueness of `optQValue` among fixed points of `optQBellmanFun c η β`. -/
theorem optQValue_unique {S_hat U_hat : Type*} [Fintype S_hat] [Fintype U_hat] [Nonempty U_hat]
    [MeasurableSpace S_hat] [MeasurableSingletonClass S_hat] [MeasurableSpace U_hat]
    (c : S_hat → U_hat → ℝ) (η : Kernel (S_hat × U_hat) S_hat) [IsMarkovKernel η]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {Q : S_hat → U_hat → ℝ}
    (hQ : optQBellmanFun c η β (Function.uncurry Q) = Function.uncurry Q) :
    Q = optQValue c η hβ₀ hβ₁ := by
  have hfp := (contractingWith_optQBellmanFun c η hβ₀ hβ₁).fixedPoint_unique hQ
  ext s u
  exact (congrFun hfp (s, u)).trans (optQValue_def c η hβ₀ hβ₁ s u).symm

end DiscretizedBellmanFixedPoint

/-! ### Theorem 2: Pathwise Convergence of Discretized Tabular Q-Learning -/

section Theorem2Convergence

private lemma tendsto_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def visitCount {S_hat U_hat : Type*} [DecidableEq S_hat] [DecidableEq U_hat]
    (sPath : ℕ → S_hat) (uPath : ℕ → U_hat) (s : S_hat) (u : U_hat) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if (sPath k, uPath k) = (s, u) then 1 else 0

private lemma visitCount_succ {S_hat U_hat : Type*} [DecidableEq S_hat] [DecidableEq U_hat]
    (sPath : ℕ → S_hat) (uPath : ℕ → U_hat) (s : S_hat) (u : U_hat) (t : ℕ) :
    visitCount sPath uPath s u (t + 1) =
      visitCount sPath uPath s u t + if (sPath t, uPath t) = (s, u) then 1 else 0 := by
  dsimp only [visitCount]; rw [Finset.sum_range_succ]

private lemma visitCount_sub_eq_sum_Ico {S_hat U_hat : Type*} [DecidableEq S_hat]
    [DecidableEq U_hat] (sPath : ℕ → S_hat) (uPath : ℕ → U_hat) (s : S_hat) (u : U_hat)
    {N T : ℕ} (hNT : N ≤ T) :
    (visitCount sPath uPath s u T : ℝ) - (visitCount sPath uPath s u N : ℝ) =
      ∑ t ∈ Finset.Ico N T, if (sPath t, uPath t) = (s, u) then (1 : ℝ) else 0 := by
  have hcast : ∀ m : ℕ, (visitCount sPath uPath s u m : ℝ) =
      ∑ k ∈ Finset.range m, if (sPath k, uPath k) = (s, u) then (1 : ℝ) else 0 := fun m ↦ by
    simp [visitCount]
  rw [hcast T, hcast N, ← Finset.sum_Ico_eq_sub _ hNT]

private lemma visitStepSize_path_eq {Ω S_hat U_hat : Type*} [DecidableEq S_hat] [DecidableEq U_hat]
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (ω : Ω) (t : ℕ) (s : S_hat) (u : U_hat) :
    visitStepSize sHat uHat t (s, u) ω =
      if (sHat t ω, uHat t ω) = (s, u) then
        (1 + (visitCount (fun k ↦ sHat k ω) (fun k ↦ uHat k ω) s u (t + 1) : ℝ))⁻¹
      else 0 := by
  rw [visitStepSize_def]; congr 1; congr 1; congr 1; simp [visitCount]

private lemma abs_inf'_sub_inf'_le {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → ℝ)
    {M : ℝ} (hM : ∀ v : ι, |f v - g v| ≤ M) :
    |Finset.univ.inf' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty g| ≤ M := by
  refine abs_sub_le_iff.mpr ⟨sub_le_comm.mp ?_, sub_le_comm.mp ?_⟩
  · exact (Finset.le_inf'_iff _ _).mpr fun v _ ↦ by
      linarith [Finset.inf'_le f (Finset.mem_univ v), (abs_le.mp (hM v)).2]
  · exact (Finset.le_inf'_iff _ _).mpr fun v _ ↦ by
      linarith [Finset.inf'_le g (Finset.mem_univ v), (abs_le.mp (hM v)).1]

private lemma abs_inf'_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) {R : ℝ}
    (hR : ∀ v : ι, |f v| ≤ R) : |Finset.univ.inf' Finset.univ_nonempty f| ≤ R := by
  refine abs_le.mpr ⟨(Finset.le_inf'_iff _ _).mpr fun v _ ↦ (abs_le.mp (hR v)).1, ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  exact (Finset.inf'_le f (Finset.mem_univ v₀)).trans (abs_le.mp (hR v₀)).2

private lemma tabularQIter_bound {Ω S_hat U_hat : Type*} [Fintype S_hat] [DecidableEq S_hat]
    [Nonempty S_hat] [Fintype U_hat] [DecidableEq U_hat] [Nonempty U_hat]
    {β M_c : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (Q₀ : Ω → S_hat → U_hat → ℝ)
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (cProc : ℕ → Ω → ℝ)
    (hc_bdd : ∀ t ω, |cProc t ω| ≤ M_c) (ω : Ω) :
    let R₀ := Finset.univ.sup' Finset.univ_nonempty fun p : S_hat × U_hat ↦ |Q₀ ω p.1 p.2|
    let R := max R₀ (M_c / (1 - β))
    ∀ (t : ℕ) (s : S_hat) (u : U_hat),
      |tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω s u| ≤ R := by
  intro R₀ R t
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ₁
  have hMc_le : M_c + β * R ≤ R := by
    linarith [(div_le_iff₀ h1mβ).mp (le_max_right R₀ (M_c / (1 - β)))]
  induction t with
  | zero =>
    intro s u; rw [tabularQIter_zero]
    exact (Finset.le_sup' (fun p : S_hat × U_hat ↦ |Q₀ ω p.1 p.2|)
      (Finset.mem_univ (s, u))).trans (le_max_left _ _)
  | succ t ih =>
    intro s u; rw [tabularQIter_succ, visitStepSize_path_eq]; dsimp only
    by_cases hhit : (sHat t ω, uHat t ω) = (s, u)
    · obtain ⟨hs, hu⟩ := Prod.ext_iff.mp hhit
      dsimp at hs hu
      simp only [hhit, ↓reduceIte]
      let α : ℝ :=
        (1 + (visitCount (fun k ↦ sHat k ω) (fun k ↦ uHat k ω) s u (t + 1) : ℝ))⁻¹
      have hα₀ : 0 ≤ α := by positivity
      have hα₁ : α ≤ 1 := inv_le_one_of_one_le₀ <| by
        linarith [(Nat.cast_nonneg _ :
          (0 : ℝ) ≤ visitCount (fun k ↦ sHat k ω) (fun k ↦ uHat k ω) s u (t + 1))]
      have hV : |Finset.univ.inf' Finset.univ_nonempty fun v ↦
          tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω (sHat (t + 1) ω) v| ≤ R :=
        abs_inf'_le _ fun v ↦ ih (sHat (t + 1) ω) v
      have hT : |cProc t ω + β * Finset.univ.inf' Finset.univ_nonempty fun v ↦
          tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω (sHat (t + 1) ω) v| ≤ R :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul, abs_of_nonneg hβ₀]
          exact (add_le_add (hc_bdd t ω) (mul_le_mul_of_nonneg_left hV hβ₀)).trans hMc_le
      have hEq : tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω s u -
          α * (tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω
            (sHat t ω) (uHat t ω) - cProc t ω -
            β * Finset.univ.inf' Finset.univ_nonempty fun v ↦
              tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω (sHat (t + 1) ω) v) =
          (1 - α) * tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω s u +
            α * (cProc t ω + β * Finset.univ.inf' Finset.univ_nonempty fun v ↦
              tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω
                (sHat (t + 1) ω) v) := by
        rw [hs, hu]; ring
      rw [hEq]
      calc |(1 - α) * tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω s u + _|
          ≤ (1 - α) * |tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω s u| +
            α * |_| := (abs_add_le _ _).trans_eq (by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα₁), abs_of_nonneg hα₀])
        _ ≤ (1 - α) * R + α * R := add_le_add
            (mul_le_mul_of_nonneg_left (ih s u) (sub_nonneg.mpr hα₁))
            (mul_le_mul_of_nonneg_left hT hα₀)
        _ = R := by ring
    · simp only [hhit, ↓reduceIte, zero_mul, sub_zero]; exact ih s u

private lemma tabularQIter_telescoping {Ω S_hat U_hat : Type*} [Fintype S_hat] [DecidableEq S_hat]
    [Fintype U_hat] [DecidableEq U_hat] [Nonempty U_hat] {β : ℝ}
    (Q₀ : Ω → S_hat → U_hat → ℝ) (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat)
    (cProc : ℕ → Ω → ℝ) (cBar : S_hat → U_hat → ℝ) (trans : S_hat × U_hat → S_hat → ℝ)
    (QStar : S_hat → U_hat → ℝ)
    (hQStar : ∀ s u, QStar s u = cBar s u + β * ∑ s₁ : S_hat, trans (s, u) s₁ *
      Finset.univ.inf' Finset.univ_nonempty (fun v ↦ QStar s₁ v))
    (ω : Ω) (s : S_hat) (u : U_hat) {N T : ℕ} (hNT : N ≤ T) :
    let q := tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc
    let sPath := fun k ↦ sHat k ω
    let uPath := fun k ↦ uHat k ω
    let cnt := visitCount sPath uPath s u
    let V := fun t s₁ ↦ Finset.univ.inf' Finset.univ_nonempty (fun v ↦ q t ω s₁ v)
    let VStar := fun s₁ ↦ Finset.univ.inf' Finset.univ_nonempty (fun v ↦ QStar s₁ v)
    let g := fun t ↦ (cProc t ω - cBar s u) +
      β * (VStar (sPath (t + 1)) - ∑ s₁ : S_hat, trans (s, u) s₁ * VStar s₁)
    q T ω s u - QStar s u =
      ((1 + (cnt N : ℝ)) / (1 + (cnt T : ℝ))) * (q N ω s u - QStar s u) +
      (1 + (cnt T : ℝ))⁻¹ * ∑ t ∈ Finset.Ico N T,
        if (sPath t, uPath t) = (s, u) then
          β * (V t (sPath (t + 1)) - VStar (sPath (t + 1))) + g t
        else 0 := by
  intro q sPath uPath cnt V VStar g
  induction T, hNT using Nat.le_induction with
  | base =>
    have hpos : (1 + (cnt N : ℝ)) ≠ 0 := by positivity
    simp [div_self hpos]
  | succ T hNT ih =>
    rw [Finset.sum_Ico_succ_top hNT]; dsimp only [q]
    rw [tabularQIter_succ, visitStepSize_path_eq]; dsimp only
    by_cases hhit : (sPath T, uPath T) = (s, u)
    · have hhit' : (sHat T ω, uHat T ω) = (s, u) := hhit
      obtain ⟨hs, hu⟩ := Prod.ext_iff.mp hhit
      dsimp only [sPath, uPath] at hs hu
      simp only [hhit, hhit', ↓reduceIte]
      have hcnt : (cnt (T + 1) : ℝ) = (cnt T : ℝ) + 1 := by
        simp [cnt, visitCount_succ, sPath, uPath, hhit]
      let α : ℝ := (1 + (cnt (T + 1) : ℝ))⁻¹
      have hstep : q T ω s u - α * (q T ω (sHat T ω) (uHat T ω) - cProc T ω -
          β * V T (sPath (T + 1))) - QStar s u =
          (1 - α) * (q T ω s u - QStar s u) +
          α * (β * (V T (sPath (T + 1)) - VStar (sPath (T + 1))) + g T) := by
        dsimp only [q, V, VStar, g]
        rw [hs, hu, hQStar s u]; ring
      change q T ω s u - α * (q T ω (sHat T ω) (uHat T ω) - cProc T ω -
          β * V T (sPath (T + 1))) - QStar s u = _
      rw [hstep, ih]
      have h1T : (1 + (cnt T : ℝ)) ≠ 0 := by positivity
      have h1T1 : (1 + (cnt (T + 1) : ℝ)) ≠ 0 := by positivity
      have h1mα : 1 - α = (1 + (cnt T : ℝ)) / (1 + (cnt (T + 1) : ℝ)) := by
        dsimp only [α]; rw [hcnt]; field_simp [h1T1]; ring
      rw [h1mα]
      change ((1 + (cnt T : ℝ)) / (1 + (cnt (T + 1) : ℝ))) *
          (((1 + (cnt N : ℝ)) / (1 + (cnt T : ℝ))) * (q N ω s u - QStar s u) +
            (1 + (cnt T : ℝ))⁻¹ * _) + α * _ =
        ((1 + (cnt N : ℝ)) / (1 + (cnt (T + 1) : ℝ))) * (q N ω s u - QStar s u) + α * (_ + _)
      dsimp only [α]; field_simp [h1T, h1T1]; ring
    · have hhit' : (sHat T ω, uHat T ω) ≠ (s, u) := hhit
      simp only [hhit, hhit', ↓reduceIte, zero_mul, sub_zero, add_zero]
      have hcnt : cnt (T + 1) = cnt T := by simp [cnt, visitCount_succ, sPath, uPath, hhit]
      change q T ω s u - QStar s u = _; rw [ih]; simp only [hcnt, q]

private lemma deterministic_tabularQ_tendsto {Ω S_hat U_hat : Type*} [Fintype S_hat]
    [DecidableEq S_hat] [Nonempty S_hat] [Fintype U_hat] [DecidableEq U_hat] [Nonempty U_hat]
    {β M_c : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (Q₀ : Ω → S_hat → U_hat → ℝ)
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (cProc : ℕ → Ω → ℝ)
    (hc_bdd : ∀ t ω, |cProc t ω| ≤ M_c)
    (cBar : S_hat → U_hat → ℝ) (trans : S_hat × U_hat → S_hat → ℝ)
    (QStar : S_hat → U_hat → ℝ)
    (hQStar : ∀ s u, QStar s u = cBar s u + β * ∑ s₁ : S_hat, trans (s, u) s₁ *
      Finset.univ.inf' Finset.univ_nonempty (fun v ↦ QStar s₁ v))
    (p : S_hat × U_hat → ℝ) (hp_pos : ∀ s u, 0 < p (s, u)) (ω : Ω)
    (hfreq : ∀ s u, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      if (sHat t ω, uHat t ω) = (s, u) then (1 : ℝ) else 0) atTop (𝓝 (p (s, u))))
    (htrans : ∀ s₁ s u, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      if (sHat (t + 1) ω, sHat t ω, uHat t ω) = (s₁, s, u) then (1 : ℝ) else 0)
      atTop (𝓝 (p (s, u) * trans (s, u) s₁)))
    (hcost : ∀ s u, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      if (sHat t ω, uHat t ω) = (s, u) then cProc t ω else 0)
      atTop (𝓝 (p (s, u) * cBar s u))) :
    ∀ s u, Tendsto (fun t ↦ tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω s u)
      atTop (𝓝 (QStar s u)) := by
  let q := tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc
  let sPath := fun k ↦ sHat k ω
  let uPath := fun k ↦ uHat k ω
  let VStar := fun s₁ ↦ Finset.univ.inf' Finset.univ_nonempty (fun v ↦ QStar s₁ v)
  let D : ℕ → ℝ := fun t ↦
    Finset.univ.sup' Finset.univ_nonempty fun x : S_hat × U_hat ↦ |q t ω x.1 x.2 - QStar x.1 x.2|
  have hD_le : ∀ t s u, |q t ω s u - QStar s u| ≤ D t := fun t s u ↦
    Finset.le_sup' (fun x : S_hat × U_hat ↦ |q t ω x.1 x.2 - QStar x.1 x.2|)
      (Finset.mem_univ (s, u))
  let R₀ := Finset.univ.sup' Finset.univ_nonempty fun x : S_hat × U_hat ↦ |Q₀ ω x.1 x.2|
  let B_max := max R₀ (M_c / (1 - β)) +
    Finset.univ.sup' Finset.univ_nonempty fun x : S_hat × U_hat ↦ |QStar x.1 x.2|
  have hB_nn : 0 ≤ B_max := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (S_hat × U_hat))
    exact add_nonneg ((abs_nonneg _).trans ((Finset.le_sup'
      (fun x : S_hat × U_hat ↦ |Q₀ ω x.1 x.2|) (Finset.mem_univ x₀)).trans (le_max_left _ _)))
      ((abs_nonneg _).trans (Finset.le_sup'
        (fun x : S_hat × U_hat ↦ |QStar x.1 x.2|) (Finset.mem_univ x₀)))
  have hD_bdd : ∀ t, D t ≤ B_max := fun t ↦ Finset.sup'_le _ _ fun x _ ↦
    (abs_sub _ _).trans (add_le_add
      (tabularQIter_bound hβ₀ hβ₁ Q₀ sHat uHat cProc hc_bdd ω t x.1 x.2)
      (Finset.le_sup' (fun y : S_hat × U_hat ↦ |QStar y.1 y.2|) (Finset.mem_univ x)))
  have hfreq' : ∀ s u, Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * (visitCount sPath uPath s u T : ℝ))
      atTop (𝓝 (p (s, u))) := fun s u ↦ (hfreq s u).congr fun T ↦ by
    dsimp only [visitCount, sPath, uPath]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hcnt_tendsto : ∀ s u,
      Tendsto (fun T : ℕ ↦ 1 + (visitCount sPath uPath s u T : ℝ)) atTop atTop := by
    intro s u
    have hmul := Filter.Tendsto.atTop_mul_pos (hp_pos s u) tendsto_natCast_atTop_atTop
      (hfreq' s u)
    refine tendsto_const_nhds.add_atTop (tendsto_atTop_atTop.mpr fun b ↦ ?_)
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hmul (max b 0)
    refine ⟨max N 1, fun T hT ↦ ?_⟩
    have hle := hN T ((le_max_left _ _).trans hT)
    rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))] at hle
    exact (le_max_left b 0).trans hle
  have hinv_cnt_tendsto : ∀ s u,
      Tendsto (fun T : ℕ ↦ (1 + (visitCount sPath uPath s u T : ℝ))⁻¹) atTop (𝓝 0) :=
    fun s u ↦ tendsto_inv_atTop_zero.comp (hcnt_tendsto s u)
  have hdiv_cnt_tendsto : ∀ s u,
      Tendsto (fun T : ℕ ↦ (T : ℝ) / (1 + (visitCount sPath uPath s u T : ℝ)))
        atTop (𝓝 (p (s, u))⁻¹) := by
    intro s u
    have hrat := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
      (hfreq' s u)).inv₀ (by simpa using (hp_pos s u).ne')
    rw [zero_add] at hrat
    refine hrat.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]; field_simp [hT0]
  let g : S_hat → U_hat → ℕ → ℝ := fun s u t ↦
    (cProc t ω - cBar s u) + β * (VStar (sPath (t + 1)) - ∑ s₁ : S_hat, trans (s, u) s₁ * VStar s₁)
  have hg_zero : ∀ s u, Tendsto (fun T : ℕ ↦ (1 + (visitCount sPath uPath s u T : ℝ))⁻¹ *
      ∑ t ∈ Finset.range T, if (sPath t, uPath t) = (s, u) then g s u t else 0)
      atTop (𝓝 0) := by
    intro s u
    have hc_diff : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        if (sPath t, uPath t) = (s, u) then cProc t ω - cBar s u else 0) atTop (𝓝 0) := by
      have hsub := (hcost s u).sub ((hfreq s u).const_mul (cBar s u))
      rw [mul_comm (cBar s u) (p (s, u)), sub_self] at hsub
      refine hsub.congr fun T ↦ ?_
      rw [mul_left_comm (cBar s u) (T : ℝ)⁻¹, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ by
        by_cases h : (sPath t, uPath t) = (s, u) <;> simp [h, sPath, uPath]
    have hv_sum : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        if (sPath t, uPath t) = (s, u) then VStar (sPath (t + 1)) else 0)
        atTop (𝓝 (∑ s₁ : S_hat, VStar s₁ * (p (s, u) * trans (s, u) s₁))) := by
      refine (tendsto_finset_sum_fun Finset.univ fun s₁ _ ↦
        (htrans s₁ s u).const_mul (VStar s₁)).congr fun T ↦ ?_
      simp_rw [mul_left_comm (VStar _) (T : ℝ)⁻¹, ← Finset.mul_sum]; congr 1
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : (sPath t, uPath t) = (s, u)
      · have hs' : sHat t ω = s := congrArg Prod.fst h
        have hu' : uHat t ω = u := congrArg Prod.snd h
        simp only [h, ↓reduceIte]
        rw [Finset.sum_eq_single (sHat (t + 1) ω)]
        · simp [sPath, hs', hu']
        · intro s₁ _ hs₁; simp [hs₁.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun s₁ _ ↦ ?_
        have hne : (sHat (t + 1) ω, sHat t ω, uHat t ω) ≠ (s₁, s, u) := fun heq ↦
          h (Prod.ext (congrArg (fun q ↦ q.2.1) heq) (congrArg (fun q ↦ q.2.2) heq))
        change VStar s₁ * (if (sHat (t + 1) ω, sHat t ω, uHat t ω) = (s₁, s, u) then 1 else 0) = 0
        simp [hne]
    have hv_diff : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        if (sPath t, uPath t) = (s, u) then
          VStar (sPath (t + 1)) - ∑ s₁ : S_hat, trans (s, u) s₁ * VStar s₁
        else 0) atTop (𝓝 0) := by
      let m := ∑ s₁ : S_hat, trans (s, u) s₁ * VStar s₁
      have hsub := hv_sum.sub ((hfreq s u).const_mul m)
      have hzero_lim : (∑ s₁ : S_hat, VStar s₁ * (p (s, u) * trans (s, u) s₁)) -
          m * p (s, u) = 0 := by
        dsimp only [m]; rw [Finset.sum_mul, sub_eq_zero]
        exact Finset.sum_congr rfl fun s₁ _ ↦ by ring
      rw [hzero_lim] at hsub
      refine hsub.congr fun T ↦ ?_
      rw [mul_left_comm m (T : ℝ)⁻¹, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ by
        by_cases h : (sPath t, uPath t) = (s, u) <;> simp [h, m, sPath, uPath]
    have hg_avg : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        if (sPath t, uPath t) = (s, u) then g s u t else 0) atTop (𝓝 0) := by
      have hcomb := hc_diff.add (hv_diff.const_mul β); rw [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun T ↦ ?_
      rw [mul_left_comm β (T : ℝ)⁻¹, ← mul_add, Finset.mul_sum (s := Finset.range T) _ β,
        ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ by
        by_cases h : (sPath t, uPath t) = (s, u) <;> simp [g, h]
    have hprod := (hdiv_cnt_tendsto s u).mul hg_avg; rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hT0]
  have hstep : ∀ (r : ℝ), 0 ≤ r → (∃ N : ℕ, ∀ t ≥ N, D t ≤ r) →
      ∀ δ : ℝ, 0 < δ → ∃ N' : ℕ, ∀ t ≥ N', D t ≤ β * r + δ := by
    intro r hr ⟨N, hN⟩ δ hδ
    have hpair : ∀ su : S_hat × U_hat,
        ∃ T_su : ℕ, N ≤ T_su ∧ ∀ T ≥ T_su, |q T ω su.1 su.2 - QStar su.1 su.2| ≤ β * r + δ := by
      rintro ⟨s, u⟩; dsimp only
      have h1_lim : Tendsto (fun T : ℕ ↦ ((1 + (visitCount sPath uPath s u N : ℝ)) /
          (1 + (visitCount sPath uPath s u T : ℝ))) * |q N ω s u - QStar s u|)
          atTop (𝓝 0) := by
        have hmul := (hinv_cnt_tendsto s u).const_mul (1 + (visitCount sPath uPath s u N : ℝ))
        have hmul2 := hmul.mul_const |q N ω s u - QStar s u|
        rw [mul_zero, zero_mul] at hmul2
        simpa [div_eq_mul_inv] using hmul2
      have h3_lim : Tendsto (fun T : ℕ ↦ (1 + (visitCount sPath uPath s u T : ℝ))⁻¹ *
          ∑ t ∈ Finset.Ico N T, if (sPath t, uPath t) = (s, u) then g s u t else 0)
          atTop (𝓝 0) := by
        have hconst := (hinv_cnt_tendsto s u).mul_const
          (∑ t ∈ Finset.range N, if (sPath t, uPath t) = (s, u) then g s u t else 0)
        rw [zero_mul] at hconst
        have hsub := (hg_zero s u).sub hconst
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop N] with T hNT
        rw [← mul_sub, ← Finset.sum_Ico_eq_sub _ hNT]
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp h1_lim (δ / 2) (by positivity)
      obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp h3_lim (δ / 2) (by positivity)
      refine ⟨max N (max T₁ T₃), le_max_left _ _, fun T hT ↦ ?_⟩
      have hNT : N ≤ T := (le_max_left _ _).trans hT
      have htele := tabularQIter_telescoping Q₀ sHat uHat cProc cBar trans QStar hQStar ω s u hNT
      dsimp only at htele
      have hsum_split : (∑ t ∈ Finset.Ico N T, if (sPath t, uPath t) = (s, u) then
            β * (Finset.univ.inf' Finset.univ_nonempty (fun v ↦ q t ω (sPath (t + 1)) v) -
              VStar (sPath (t + 1))) + g s u t else 0) =
          (∑ t ∈ Finset.Ico N T, if (sPath t, uPath t) = (s, u) then
            β * (Finset.univ.inf' Finset.univ_nonempty (fun v ↦ q t ω (sPath (t + 1)) v) -
              VStar (sPath (t + 1))) else 0) +
          ∑ t ∈ Finset.Ico N T, if (sPath t, uPath t) = (s, u) then g s u t else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by
          by_cases h : (sPath t, uPath t) = (s, u) <;> simp [h]
      rw [htele, hsum_split, mul_add]
      have hB_pos : 0 ≤ (1 + (visitCount sPath uPath s u T : ℝ)) := by positivity
      have hterm1 : |((1 + (visitCount sPath uPath s u N : ℝ)) /
          (1 + (visitCount sPath uPath s u T : ℝ))) * (q N ω s u - QStar s u)| < δ / 2 := by
        have h := hT₁ T (((le_max_left _ _).trans (le_max_right _ _)).trans hT)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        rwa [abs_mul, abs_of_nonneg (by positivity)]
      have hterm2 : |(1 + (visitCount sPath uPath s u T : ℝ))⁻¹ *
          ∑ t ∈ Finset.Ico N T, if (sPath t, uPath t) = (s, u) then
            β * (Finset.univ.inf' Finset.univ_nonempty (fun v ↦ q t ω (sPath (t + 1)) v) -
              VStar (sPath (t + 1))) else 0| ≤ β * r := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hB_pos)]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr hB_pos)).trans ?_
        have hle_sum : (∑ t ∈ Finset.Ico N T, |if (sPath t, uPath t) = (s, u) then
              β * (Finset.univ.inf' Finset.univ_nonempty (fun v ↦ q t ω (sPath (t + 1)) v) -
                VStar (sPath (t + 1))) else 0|) ≤
            ((visitCount sPath uPath s u T : ℝ) -
              (visitCount sPath uPath s u N : ℝ)) * (β * r) := by
          rw [visitCount_sub_eq_sum_Ico sPath uPath s u hNT, Finset.sum_mul]
          refine Finset.sum_le_sum fun t ht ↦ ?_
          by_cases h : (sPath t, uPath t) = (s, u)
          · simp only [h, ↓reduceIte, one_mul, abs_mul, abs_of_nonneg hβ₀]
            exact mul_le_mul_of_nonneg_left ((abs_inf'_sub_inf'_le _ _ fun v ↦
              hD_le t (sPath (t + 1)) v).trans (hN t (Finset.mem_Ico.mp ht).1)) hβ₀
          · simp [h]
        refine (mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hB_pos)).trans ?_
        rw [← mul_assoc]
        refine mul_le_of_le_one_left (mul_nonneg hβ₀ hr) ?_
        rw [inv_mul_le_one₀ (by positivity)]
        linarith [show (0 : ℝ) ≤ (visitCount sPath uPath s u N : ℝ) from Nat.cast_nonneg _]
      have hterm3 : |(1 + (visitCount sPath uPath s u T : ℝ))⁻¹ *
          ∑ t ∈ Finset.Ico N T, if (sPath t, uPath t) = (s, u) then g s u t else 0| < δ / 2 := by
        simpa [Real.dist_eq] using hT₃ T (((le_max_right _ _).trans (le_max_right _ _)).trans hT)
      exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans
        (by linarith [hterm1, hterm2, hterm3])
    choose T_su _ hT_su using hpair
    exact ⟨Finset.univ.sup T_su, fun T hT ↦ Finset.sup'_le _ _ fun su _ ↦
      hT_su su T ((Finset.le_sup (Finset.mem_univ su)).trans hT)⟩
  have hD_eps : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t ≥ N, D t ≤ ε := by
    intro ε hε
    have h1mβ : 0 < 1 - β := sub_pos.mpr hβ₁
    have hpow : Tendsto (fun k : ℕ ↦ β ^ k * B_max) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const B_max
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.mp hpow).2 (ε / 2) (by positivity))
    let rseq : ℕ → ℝ := Nat.rec B_max (fun _ r ↦ β * r + (1 - β) * ε / 2)
    have hr_nn : ∀ j : ℕ, 0 ≤ rseq j := fun j ↦ by
      induction j with | zero => exact hB_nn | succ j _ => dsimp only [rseq]; positivity
    have hr_ev : ∀ j : ℕ, ∃ N : ℕ, ∀ t ≥ N, D t ≤ rseq j := fun j ↦ by
      induction j with
      | zero => exact ⟨0, fun t _ ↦ hD_bdd t⟩
      | succ j ih => exact hstep (rseq j) (hr_nn j) ih ((1 - β) * ε / 2) (by positivity)
    have hr_le : ∀ j : ℕ, rseq j ≤ β ^ j * B_max + ε / 2 * (1 - β ^ j) := fun j ↦ by
      induction j with
      | zero => simp [rseq]
      | succ j ih =>
        calc rseq (j + 1) = β * rseq j + (1 - β) * ε / 2 := rfl
          _ ≤ β * (β ^ j * B_max + ε / 2 * (1 - β ^ j)) + (1 - β) * ε / 2 := by gcongr
          _ = β ^ (j + 1) * B_max + ε / 2 * (1 - β ^ (j + 1)) := by rw [pow_succ']; ring
    obtain ⟨N, hN⟩ := hr_ev k
    refine ⟨N, fun t ht ↦ (hN t ht).trans ((hr_le k).trans ?_)⟩
    have h1m : 1 - β ^ k ≤ 1 := by linarith [pow_nonneg hβ₀ k]
    have hk' := hk k le_rfl
    nlinarith [mul_le_mul_of_nonneg_left h1m (by positivity : 0 ≤ ε / 2)]
  intro s u; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := hD_eps (ε / 2) (by positivity)
  exact ⟨N, fun t ht ↦ by
    rw [Real.dist_eq]; exact ((hD_le t s u).trans (hN t ht)).trans_lt (by linarith)⟩

/-- Measurability of `discJointSwap`. -/
theorem measurable_discJointSwap {S_hat U_hat : Type*} [MeasurableSpace S_hat]
    [MeasurableSpace U_hat] :
    Measurable (discJointSwap (S_hat := S_hat) (U_hat := U_hat)) := by
  have heq : (discJointSwap (S_hat := S_hat) (U_hat := U_hat)) =
      fun z ↦ (z.1, z.2.1, z.2.2.2, z.2.2.1) := funext fun z ↦ discJointSwap_apply z
  rw [heq]
  exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))

/-- Uniform cost bound implies `π`-almost-everywhere cost bound via Cesàro averaging. -/
theorem tabularQ_ae_abs_cost_le_of_cesaro {Ω S_hat U_hat : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S_hat] [MeasurableSpace U_hat] {P : Measure Ω} [IsProbabilityMeasure P]
    {π : Measure (S_hat × S_hat × U_hat × ℝ)} [IsFiniteMeasure π]
    {sHat : ℕ → Ω → S_hat} {uHat : ℕ → Ω → U_hat} {cProc : ℕ → Ω → ℝ} {M_c : ℝ}
    (hc_bdd : ∀ t ω, |cProc t ω| ≤ M_c)
    (hcesaro : ∀ f : S_hat × S_hat × U_hat × ℝ → ℝ, Measurable f → (∃ M_f : ℝ, ∀ z, |f z| ≤ M_f) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        f (sHat (t + 1) ω, sHat t ω, uHat t ω, cProc t ω)) atTop (𝓝 (∫ z, f z ∂π))) :
    ∀ᵐ z ∂π, |z.2.2.2| ≤ M_c := by
  let bad : Set (S_hat × S_hat × U_hat × ℝ) := {z | M_c < |z.2.2.2|}
  have hbad_meas : MeasurableSet bad := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  let f_bad : S_hat × S_hat × U_hat × ℝ → ℝ := bad.indicator 1
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω₀, hω₀⟩ := (hcesaro f_bad (measurable_const.indicator hbad_meas)
    ⟨1, fun z ↦ by by_cases hz : z ∈ bad <;> simp [f_bad, hz]⟩).exists
  have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
      f_bad (sHat (t + 1) ω₀, sHat t ω₀, uHat t ω₀, cProc t ω₀)) atTop (𝓝 0) := by
    have hzero : ∀ t, f_bad (sHat (t + 1) ω₀, sHat t ω₀, uHat t ω₀, cProc t ω₀) = 0 := fun t ↦
      Set.indicator_of_notMem (by simp [bad, hc_bdd t ω₀]) _
    have heq : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        f_bad (sHat (t + 1) ω₀, sHat t ω₀, uHat t ω₀, cProc t ω₀)) = fun _ ↦ 0 := by
      ext N; simp_rw [hzero]; simp
    rw [heq]; exact tendsto_const_nhds
  have hint0 : ∫ z, f_bad z ∂π = 0 := tendsto_nhds_unique hω₀ h0
  rw [integral_indicator_one hbad_meas] at hint0
  have hmeas0 : π bad = 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top π bad)]
    exact congrArg ENNReal.ofReal hint0 |>.trans ENNReal.ofReal_zero
  rw [ae_iff]; convert hmeas0 using 2; ext z; simp [bad]

/-- Stationary regime transition probability on a finite discretized bin under `discJointSwap`. -/
theorem statTransKernel_discJointSwap_real_singleton {S_hat U_hat : Type*}
    [Nonempty S_hat] [MeasurableSpace S_hat] [StandardBorelSpace S_hat]
    [MeasurableSingletonClass S_hat] [MeasurableSpace U_hat] [MeasurableSingletonClass U_hat]
    {π : Measure (S_hat × S_hat × U_hat × ℝ)} [IsFiniteMeasure π]
    {s s₁ : S_hat} {u : U_hat}
    (hpos : 0 < π (Set.univ ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ)) :
    (statTransKernel (π.map discJointSwap) (s, u)).real {s₁} =
      π.real (({s₁} : Set S_hat) ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ) /
        π.real (Set.univ ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ) := by
  let π' := π.map discJointSwap
  let X : S_hat × S_hat × ℝ × U_hat → S_hat × U_hat := fun z ↦ (z.2.1, z.2.2.2)
  let Y : S_hat × S_hat × ℝ × U_hat → S_hat := fun z ↦ z.1
  have hX : Measurable X := by fun_prop
  have hY : Measurable Y := measurable_fst
  have hpre_su : (X ∘ discJointSwap) ⁻¹' {(s, u)} =
      Set.univ ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ := by
    ext ⟨a, b, c, d⟩; simp [X, discJointSwap_apply, Set.mem_prod, and_comm]
  have hmap_su : π'.map X {(s, u)} =
      π (Set.univ ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ) := by
    rw [Measure.map_map hX measurable_discJointSwap,
      Measure.map_apply (hX.comp measurable_discJointSwap) (measurableSet_singleton _), hpre_su]
  have hpre_full : ((fun z ↦ (X z, Y z)) ∘ discJointSwap) ⁻¹' ({(s, u)} ×ˢ ({s₁} : Set S_hat)) =
      ({s₁} : Set S_hat) ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ := by
    ext ⟨a, b, c, d⟩; simp [X, Y, discJointSwap_apply, Set.mem_prod]; tauto
  rw [statTransKernel_def]
  change (condDistrib Y X π' (s, u)).real {s₁} = _
  rw [Measure.real,
    condDistrib_apply_of_ne_zero hX hY (s, u) (by rw [hmap_su]; exact hpos.ne') {s₁},
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, hmap_su]
  congr 1
  rw [Measure.map_map (hX.prodMk hY) measurable_discJointSwap,
    Measure.map_apply ((hX.prodMk hY).comp measurable_discJointSwap) (by measurability), hpre_full]
  rfl

/-- Stationary regime stage cost multiplied by state-action bin mass under `discJointSwap`. -/
theorem statStateActionMarginal_discJointSwap_real_mul_statStageCost {S_hat U_hat : Type*}
    [DecidableEq S_hat] [DecidableEq U_hat]
    [MeasurableSpace S_hat] [MeasurableSingletonClass S_hat] [MeasurableSpace U_hat]
    [MeasurableSingletonClass U_hat]
    {π : Measure (S_hat × S_hat × U_hat × ℝ)} [IsFiniteMeasure π]
    {M_c : ℝ} (hc_ae : ∀ᵐ z ∂π, |z.2.2.2| ≤ M_c) (s : S_hat) (u : U_hat) :
    π.real (Set.univ ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ) *
        statStageCost (π.map discJointSwap) s u =
      ∫ z, (if z.2.1 = s ∧ z.2.2.1 = u then max (-M_c) (min M_c z.2.2.2) else 0) ∂π := by
  let π' := π.map discJointSwap
  let X : S_hat × S_hat × ℝ × U_hat → S_hat × U_hat := fun z ↦ (z.2.1, z.2.2.2)
  let Y : S_hat × S_hat × ℝ × U_hat → ℝ := fun z ↦ z.2.2.1
  have hX : Measurable X := by fun_prop
  have hY : Measurable Y := by fun_prop
  let g : (S_hat × U_hat) × ℝ → ℝ := fun p ↦ if p.1 = (s, u) then p.2 else 0
  have hg_meas : Measurable g :=
    Measurable.ite ((measurableSet_singleton (s, u)).preimage measurable_fst)
      measurable_snd measurable_const
  have hc_ae' : ∀ᵐ z ∂π', |z.2.2.1| ≤ M_c := by
    have hp : ∀ᵐ y ∂(π.map discJointSwap),
        (fun z : S_hat × S_hat × ℝ × U_hat ↦ |z.2.2.1| ≤ M_c) y :=
      (ae_map_iff measurable_discJointSwap.aemeasurable
        (measurableSet_le (continuous_abs.measurable.comp hY) measurable_const)).mpr
        (hc_ae.mono fun z hz ↦ by simpa [discJointSwap_apply] using hz)
    exact hp
  have hg_int_map : Integrable g (π'.map fun z ↦ (X z, Y z)) := by
    rw [integrable_map_measure hg_meas.aestronglyMeasurable (hX.prodMk hY).aemeasurable]
    refine Integrable.mono' (integrable_const (max M_c 0))
      (hg_meas.comp (hX.prodMk hY)).aestronglyMeasurable ?_
    filter_upwards [hc_ae'] with z hz
    dsimp only [Function.comp_apply, g, X, Y]; rw [Real.norm_eq_abs]
    split_ifs
    · exact hz.trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hg_int_cp : Integrable g ((π'.map X) ⊗ₘ condDistrib Y X π') := by
    rwa [compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
  have hlhs : ∫ p, g p ∂((π'.map X) ⊗ₘ condDistrib Y X π') =
      π.real (Set.univ ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ) *
        statStageCost π' s u := by
    rw [Measure.integral_compProd hg_int_cp]
    have hinner : (fun su : S_hat × U_hat ↦ ∫ r, g (su, r) ∂(condDistrib Y X π' su)) =
        ({(s, u)} : Set (S_hat × U_hat)).indicator (fun _ ↦ statStageCost π' s u) := by
      ext su; by_cases hsu : su = (s, u)
      · subst hsu; simp [g, statStageCost_def, X, Y]
      · simp [g, hsu]
    rw [hinner, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]; congr 1
    have hpre : (X ∘ discJointSwap) ⁻¹' {(s, u)} =
        Set.univ ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ := by
      ext ⟨a, b, c, d⟩; simp [X, discJointSwap_apply, Set.mem_prod, and_comm]
    rw [Measure.real, Measure.map_map hX measurable_discJointSwap,
      Measure.map_apply (hX.comp measurable_discJointSwap) (measurableSet_singleton _), hpre]
    rfl
  have hrhs : ∫ p, g p ∂(π'.map fun z ↦ (X z, Y z)) =
      ∫ z, (if z.2.1 = s ∧ z.2.2.1 = u then max (-M_c) (min M_c z.2.2.2) else 0) ∂π := by
    rw [integral_map (hX.prodMk hY).aemeasurable hg_meas.aestronglyMeasurable]
    change ∫ x, (g ∘ fun a ↦ (X a, Y a)) x ∂(π.map discJointSwap) = _
    rw [integral_map measurable_discJointSwap.aemeasurable
      (hg_meas.comp (hX.prodMk hY)).aestronglyMeasurable]
    refine integral_congr_ae (hc_ae.mono fun ⟨a, b, c, d⟩ hz ↦ ?_)
    dsimp only [Function.comp_apply, g, X, Y]; rw [discJointSwap_apply]
    have hclamp : max (-M_c) (min M_c d) = d := by
      rw [min_eq_right (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1]
    simp only [Prod.mk.injEq, hclamp]
  rw [← hlhs, ← hrhs, compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]

/-- **Theorem 2 (`linear_pomdp_arxiv.tex`, Section 3.2)**: Under almost-sure Cesàro averaging of
the discretized joint process $(\hat{S}_{t+1}, \hat{S}_t, \hat{U}_t, C_t)$ against a finite
measure $\pi$ giving positive mass to every $(\hat{s}, \hat{u})$ bin, uniformly bounded costs
$|C_t| \le M_c$, and visit-count learning rates `visitStepSize`, `tabularQIter` converges almost
surely to `optQValue` for the stationary regime MDP induced by $\pi$. -/
theorem tabularQIter_ae_tendsto {Ω S_hat U_hat : Type*} [MeasurableSpace Ω]
    [Fintype S_hat] [DecidableEq S_hat] [Nonempty S_hat]
    [MeasurableSpace S_hat] [MeasurableSingletonClass S_hat]
    [Fintype U_hat] [DecidableEq U_hat] [Nonempty U_hat]
    [MeasurableSpace U_hat] [MeasurableSingletonClass U_hat]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {π : Measure (S_hat × S_hat × U_hat × ℝ)} [IsFiniteMeasure π]
    {β M_c : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (Q₀ : Ω → S_hat → U_hat → ℝ)
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (cProc : ℕ → Ω → ℝ)
    (hc_bdd : ∀ t ω, |cProc t ω| ≤ M_c)
    (hπ_pos : ∀ (s : S_hat) (u : U_hat),
      0 < π (Set.univ ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ Set.univ))
    (hcesaro : ∀ f : S_hat × S_hat × U_hat × ℝ → ℝ,
      Measurable f → (∃ M_f : ℝ, ∀ z, |f z| ≤ M_f) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        f (sHat (t + 1) ω, sHat t ω, uHat t ω, cProc t ω)) atTop (𝓝 (∫ z, f z ∂π))) :
    ∀ᵐ ω ∂P, ∀ (s : S_hat) (u : U_hat),
      Tendsto (fun t ↦ tabularQIter (visitStepSize sHat uHat) β Q₀ sHat uHat cProc t ω s u)
        atTop (𝓝 (optQValue (statStageCost (π.map discJointSwap))
          (statTransKernel (π.map discJointSwap)) hβ₀ hβ₁ s u)) := by
  let π' := π.map discJointSwap
  have hc_ae : ∀ᵐ z ∂π, |z.2.2.2| ≤ M_c := tabularQ_ae_abs_cost_le_of_cesaro hc_bdd hcesaro
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω₀, _⟩ := (ae_of_all P fun _ ↦ True.intro).exists
  have hM_nn : 0 ≤ M_c := (abs_nonneg _).trans (hc_bdd 0 ω₀)
  let fFreq : S_hat × U_hat → S_hat × S_hat × U_hat × ℝ → ℝ :=
    fun xu z ↦ if (z.2.1, z.2.2.1) = xu then 1 else 0
  let fTrans : S_hat × S_hat × U_hat → S_hat × S_hat × U_hat × ℝ → ℝ :=
    fun q z ↦ if (z.1, z.2.1, z.2.2.1) = q then 1 else 0
  let fCost : S_hat × U_hat → S_hat × S_hat × U_hat × ℝ → ℝ :=
    fun xu z ↦ if z.2.1 = xu.1 ∧ z.2.2.1 = xu.2 then max (-M_c) (min M_c z.2.2.2) else 0
  have hae_freq : ∀ xu : S_hat × U_hat, ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.range N, fFreq xu (sHat (t + 1) ω, sHat t ω, uHat t ω, cProc t ω))
      atTop (𝓝 (∫ z, fFreq xu z ∂π)) := fun ⟨s, u⟩ ↦ hcesaro (fFreq (s, u))
    (Measurable.ite ((measurableSet_singleton (s, u)).preimage (by fun_prop))
      measurable_const measurable_const) ⟨1, fun z ↦ by dsimp only [fFreq]; split_ifs <;> norm_num⟩
  have hae_trans : ∀ q : S_hat × S_hat × U_hat, ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.range N, fTrans q (sHat (t + 1) ω, sHat t ω, uHat t ω, cProc t ω))
      atTop (𝓝 (∫ z, fTrans q z ∂π)) := fun ⟨s₁, s, u⟩ ↦ hcesaro (fTrans (s₁, s, u))
    (Measurable.ite ((measurableSet_singleton (s₁, s, u)).preimage (by fun_prop))
      measurable_const measurable_const) ⟨1, fun z ↦ by dsimp only [fTrans]; split_ifs <;> norm_num⟩
  have hae_cost : ∀ xu : S_hat × U_hat, ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.range N, fCost xu (sHat (t + 1) ω, sHat t ω, uHat t ω, cProc t ω))
      atTop (𝓝 (∫ z, fCost xu z ∂π)) := fun ⟨s, u⟩ ↦ hcesaro (fCost (s, u))
    (Measurable.ite (((measurableSet_singleton s).preimage (by fun_prop)).inter
        ((measurableSet_singleton u).preimage (by fun_prop)))
      (measurable_const.max (measurable_const.min (by fun_prop))) measurable_const)
    ⟨M_c, fun z ↦ by
      dsimp only [fCost]; split_ifs
      · exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le.mpr (by linarith)) (min_le_left _ _)⟩
      · rwa [abs_zero]⟩
  filter_upwards [ae_all_iff.mpr hae_freq, ae_all_iff.mpr hae_trans, ae_all_iff.mpr hae_cost]
    with ω hω_f hω_t hω_c
  let p : S_hat × U_hat → ℝ :=
    fun xu ↦ π.real (Set.univ ×ˢ ({xu.1} : Set S_hat) ×ˢ ({xu.2} : Set U_hat) ×ˢ Set.univ)
  let trans : S_hat × U_hat → S_hat → ℝ := fun xu s₁ ↦ (statTransKernel π' xu).real {s₁}
  have hp_pos : ∀ s u, 0 < p (s, u) := fun s u ↦
    ENNReal.toReal_pos (hπ_pos s u).ne' (measure_ne_top π _)
  have hint_freq : ∀ s u, ∫ z, fFreq (s, u) z ∂π = p (s, u) := fun s u ↦ by
    have hset : {z : S_hat × S_hat × U_hat × ℝ | (z.2.1, z.2.2.1) = (s, u)} =
        (Set.univ : Set S_hat) ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ
          (Set.univ : Set ℝ) := by ext ⟨a, b, c, d⟩; simp [Set.mem_prod, and_comm]
    have hind : fFreq (s, u) = ((Set.univ : Set S_hat) ×ˢ ({s} : Set S_hat) ×ˢ
        ({u} : Set U_hat) ×ˢ (Set.univ : Set ℝ)).indicator 1 := by
      ext z; simp [fFreq, Set.indicator_apply, ← hset]
    rw [hind, integral_indicator_one (by measurability)]
  have hint_trans : ∀ s₁ s u, ∫ z, fTrans (s₁, s, u) z ∂π = p (s, u) * trans (s, u) s₁ := by
    intro s₁ s u
    have hset : {z : S_hat × S_hat × U_hat × ℝ | (z.1, z.2.1, z.2.2.1) = (s₁, s, u)} =
        ({s₁} : Set S_hat) ×ˢ ({s} : Set S_hat) ×ˢ ({u} : Set U_hat) ×ˢ
          (Set.univ : Set ℝ) := by ext ⟨a, b, c, d⟩; simp [Set.mem_prod]
    have hind : fTrans (s₁, s, u) = (({s₁} : Set S_hat) ×ˢ ({s} : Set S_hat) ×ˢ
        ({u} : Set U_hat) ×ˢ (Set.univ : Set ℝ)).indicator 1 := by
      ext z; simp [fTrans, Set.indicator_apply, ← hset]
    rw [hind, integral_indicator_one (by measurability)]
    dsimp only [trans, p, π']
    rw [statTransKernel_discJointSwap_real_singleton (hπ_pos s u),
      mul_div_cancel₀ _ (hp_pos s u).ne']
  refine deterministic_tabularQ_tendsto hβ₀ hβ₁ Q₀ sHat uHat cProc hc_bdd
    (statStageCost π') trans (optQValue (statStageCost π') (statTransKernel π') hβ₀ hβ₁)
    (fun s u ↦ optQValue_eq (statStageCost π') (statTransKernel π') hβ₀ hβ₁ s u) p hp_pos ω
    (fun s u ↦ by have h := hω_f (s, u); rwa [hint_freq s u] at h)
    (fun s₁ s u ↦ by have h := hω_t (s₁, s, u); rwa [hint_trans s₁ s u] at h) fun s u ↦ ?_
  refine ((hω_c (s, u)).congr fun N ↦ ?_).trans_eq
    (congrArg 𝓝 (statStateActionMarginal_discJointSwap_real_mul_statStageCost hc_ae s u).symm)
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hc_le := abs_le.mp (hc_bdd t ω)
  have hclamp : max (-M_c) (min M_c (cProc t ω)) = cProc t ω := by
    rw [min_eq_right hc_le.2, max_eq_right hc_le.1]
  dsimp only [fCost]; simp only [Prod.mk.injEq, hclamp]

end Theorem2Convergence

end Papers.arxiv_2601_00151
