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

public import Papers.arxiv_2606_04845.HausdorffPosterior
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Approximate Posteriors, Tabular Parametrisation, and Lipschitz Continuity

Approximate likelihoods and posteriors (`\label{eqn:abcpos}`), tabular action-value
parametrisations (`\label{def:tabular}`), dataset next-state support
`\mathcal{S}^{\mathcal{D}_\tau}`, and Lemma 4 (`\label{lem:lipschitz}`) under standard Lean
axioms for `arXiv:2606.04845v1`.

## Main declarations

- `Papers.«arxiv-2606.04845».gaussianKernel`, `Papers.«arxiv-2606.04845».uniformKernel`: Gaussian
  and uniform ABC relaxation kernels (`sections/theoretical_results.tex:50`).
- `Papers.«arxiv-2606.04845».FiniteMDP.approxLikelihood`,
  `Papers.«arxiv-2606.04845».FiniteMDP.approxPosterior`,
  `Papers.«arxiv-2606.04845».FiniteMDP.gaussianApproxLikelihood`,
  `Papers.«arxiv-2606.04845».FiniteMDP.gaussianApproxPosterior`: relaxed ABC likelihoods and
  posteriors (`\label{eqn:abcpos}`).
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ`,
  `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.qVal`,
  `Papers.«arxiv-2606.04845».FiniteMDP.nextStateSupport`: tabular parametrisation
  (`\label{def:tabular}`) and dataset next-state support (`sections/theoretical_results.tex:87`).
- `Papers.«arxiv-2606.04845».FiniteMDP.lipschitzWith_constraintMap`,
  `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.lipschitzWith_constraintMap`: Lemma 4
  (`\label{lem:lipschitz}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Module Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_04845

section ApproximateLikelihoodAndPosterior

/-- Gaussian smoothing kernel `K_ε(x, y) := 𝒩(y; x, ε^2)` (`theoretical_results.tex:50`). -/
def gaussianKernel (ε x y : ℝ) : ℝ :=
  gaussianPDFReal x ⟨ε ^ 2, sq_nonneg ε⟩ y

lemma gaussianKernel_def (ε x y : ℝ) :
    gaussianKernel ε x y = gaussianPDFReal x ⟨ε ^ 2, sq_nonneg ε⟩ y := rfl

lemma gaussianKernel_nonneg (ε x y : ℝ) : 0 ≤ gaussianKernel ε x y :=
  gaussianPDFReal_nonneg x ⟨ε ^ 2, sq_nonneg ε⟩ y

lemma gaussianKernel_pos {ε : ℝ} (hε : ε ≠ 0) (x y : ℝ) : 0 < gaussianKernel ε x y :=
  gaussianPDFReal_pos x ⟨ε ^ 2, sq_nonneg ε⟩ y (NNReal.coe_ne_zero.1 (pow_ne_zero 2 hε))

lemma gaussianKernel_symm (ε x y : ℝ) : gaussianKernel ε x y = gaussianKernel ε y x := by
  simp only [gaussianKernel_def, gaussianPDFReal]
  rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]

/-- Uniform box kernel `K_ε(x, y) := (2ε)⁻¹ 𝟙(|x - y| < ε)` (`theoretical_results.tex:50`). -/
def uniformKernel (ε x y : ℝ) : ℝ :=
  if |x - y| < ε then (2 * ε)⁻¹ else 0

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Approximate Bellman-residual likelihood `\hat{L}_ε(θ | D_τ)` (`eqn:abcpos`). -/
def approxLikelihood {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (Kε : ℝ → ℝ → ℝ) (θ : Θ) : ℝ :=
  ∏ i : Fin n, Kε (M.bellmanResidual Qparam θ (D.state i) (D.action i))
    (M.meanReward (D.state i) (D.action i))

lemma approxLikelihood_def {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (Kε : ℝ → ℝ → ℝ) (θ : Θ) :
    M.approxLikelihood D Qparam Kε θ =
      ∏ i : Fin n, Kε (M.bellmanResidual Qparam θ (D.state i) (D.action i))
        (M.meanReward (D.state i) (D.action i)) := rfl

/-- Unnormalized approximate posterior density `p^Θ(θ) \hat{L}_ε(θ | D_τ)` (`eqn:abcpos`). -/
def approxPosteriorDensity {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (Kε : ℝ → ℝ → ℝ) (pPrior : Θ → ℝ) (θ : Θ) : ℝ :=
  pPrior θ * M.approxLikelihood D Qparam Kε θ

lemma approxPosteriorDensity_def {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (Kε : ℝ → ℝ → ℝ) (pPrior : Θ → ℝ) (θ : Θ) :
    M.approxPosteriorDensity D Qparam Kε pPrior θ =
      pPrior θ * M.approxLikelihood D Qparam Kε θ := rfl

/-- Normalizing constant of the approximate posterior (`eqn:abcpos`). -/
def approxPosteriorNormalizing {Θ : Type*} [MeasurableSpace Θ] {sg : S} {n : ℕ}
    (D : M.UniqueDataset sg n) (Qparam : Θ → S → A → ℝ) (Kε : ℝ → ℝ → ℝ) (pPrior : Θ → ℝ)
    (μ : Measure Θ) : ℝ≥0∞ :=
  ∫⁻ θ : Θ, ENNReal.ofReal (M.approxPosteriorDensity D Qparam Kε pPrior θ) ∂μ

/-- Approximate posterior probability measure `\hat{p}_ε(· | D_τ)` (`eqn:abcpos`). -/
def approxPosterior {Θ : Type*} [MeasurableSpace Θ] {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (Kε : ℝ → ℝ → ℝ) (pPrior : Θ → ℝ) (μ : Measure Θ) : Measure Θ :=
  (M.approxPosteriorNormalizing D Qparam Kε pPrior μ)⁻¹ •
    μ.withDensity (fun θ ↦ ENNReal.ofReal (M.approxPosteriorDensity D Qparam Kε pPrior θ))

lemma approxPosterior_apply {Θ : Type*} [MeasurableSpace Θ] {sg : S} {n : ℕ}
    (D : M.UniqueDataset sg n) (Qparam : Θ → S → A → ℝ) (Kε : ℝ → ℝ → ℝ) (pPrior : Θ → ℝ)
    (μ : Measure Θ) {E : Set Θ} (hE : MeasurableSet E) :
    M.approxPosterior D Qparam Kε pPrior μ E =
      (M.approxPosteriorNormalizing D Qparam Kε pPrior μ)⁻¹ *
        ∫⁻ θ in E, ENNReal.ofReal (M.approxPosteriorDensity D Qparam Kε pPrior θ) ∂μ := by
  rw [approxPosterior, smul_apply, smul_eq_mul, withDensity_apply _ hE]

/-- Gaussian-kernel approximate likelihood (`eqn:abcpos`, `lem:loopthm`). -/
def gaussianApproxLikelihood {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (ε : ℝ) (θ : Θ) : ℝ :=
  M.approxLikelihood D Qparam (gaussianKernel ε) θ

lemma gaussianApproxLikelihood_def {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (ε : ℝ) (θ : Θ) :
    M.gaussianApproxLikelihood D Qparam ε θ =
      M.approxLikelihood D Qparam (gaussianKernel ε) θ := rfl

lemma gaussianApproxLikelihood_nonneg {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (ε : ℝ) (θ : Θ) :
    0 ≤ M.gaussianApproxLikelihood D Qparam ε θ := by
  rw [gaussianApproxLikelihood_def, approxLikelihood_def]
  exact Finset.prod_nonneg fun _ _ ↦ gaussianKernel_nonneg _ _ _

lemma gaussianApproxLikelihood_pos {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) {ε : ℝ} (hε : ε ≠ 0) (θ : Θ) :
    0 < M.gaussianApproxLikelihood D Qparam ε θ := by
  rw [gaussianApproxLikelihood_def, approxLikelihood_def]
  exact Finset.prod_pos fun _ _ ↦ gaussianKernel_pos hε _ _

/-- Gaussian-kernel approximate posterior measure `\hat{p}_ε(· | D_τ)` on `EuclideanSpace`. -/
def gaussianApproxPosterior {dΘ : ℕ} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ) (ε : ℝ)
    (pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ) : Measure (EuclideanSpace ℝ (Fin dΘ)) :=
  M.approxPosterior D Qparam (gaussianKernel ε) pPrior volume

lemma gaussianApproxPosterior_def {dΘ : ℕ} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ) (ε : ℝ)
    (pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ) :
    M.gaussianApproxPosterior D Qparam ε pPrior =
      M.approxPosterior D Qparam (gaussianKernel ε) pPrior volume := rfl

end FiniteMDP

end ApproximateLikelihoodAndPosterior

section TabularParametrization

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- **Tabular parametrisation (`\label{def:tabular}`)**: an index bijection
`ν : M.AdmissiblePair ≃ Fin (dΘ + 1)` assigning `(sg, ag)` to the final index `dΘ`, so that
`Q_θ(s, a) = θ_{ν(s, a)}` for `s ≠ sg`, `a ∈ A_s`, and `Q_θ(sg, ag) = 0`. -/
structure TabularQ (sg : S) (ag : A) (dΘ : ℕ) where
  /-- Index bijection from admissible pairs to `Fin (dΘ + 1)`. -/
  ν : M.AdmissiblePair ≃ Fin (dΘ + 1)
  /-- Admissibility witness for the goal state-action pair `(sg, ag)`. -/
  ag_admissible : ag ∈ M.admissible sg
  /-- The goal pair `(sg, ag)` is assigned index `dΘ` (`Fin.last dΘ`). -/
  ν_goal : ν ⟨(sg, ag), ag_admissible⟩ = Fin.last dΘ

namespace TabularQ

variable {M} {sg : S} {ag : A} {dΘ : ℕ} (T : M.TabularQ sg ag dΘ)

lemma nonGoal_lt {s : S} {a : A} (hs : s ≠ sg) (ha : a ∈ M.admissible s) :
    (T.ν ⟨(s, a), ha⟩).1 < dΘ := by
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (T.ν ⟨(s, a), ha⟩).2) with hlt | heq
  · exact hlt
  · exfalso
    have hfin : T.ν ⟨(s, a), ha⟩ = Fin.last dΘ := Fin.ext heq
    have hinj := T.ν.injective (hfin.trans T.ν_goal.symm)
    exact hs (congrArg (fun p : M.AdmissiblePair ↦ p.1.1) hinj)

/-- Parameter coordinate index `ν(s, a) ∈ Fin dΘ` for a non-goal admissible pair. -/
def idx {s : S} {a : A} (hs : s ≠ sg) (ha : a ∈ M.admissible s) : Fin dΘ :=
  ⟨(T.ν ⟨(s, a), ha⟩).1, T.nonGoal_lt hs ha⟩

lemma idx_injective {s₁ s₂ : S} {a₁ a₂ : A} (hs₁ : s₁ ≠ sg) (hs₂ : s₂ ≠ sg)
    (ha₁ : a₁ ∈ M.admissible s₁) (ha₂ : a₂ ∈ M.admissible s₂)
    (heq : T.idx hs₁ ha₁ = T.idx hs₂ ha₂) : s₁ = s₂ ∧ a₁ = a₂ := by
  have hv : (T.ν ⟨(s₁, a₁), ha₁⟩).1 = (T.ν ⟨(s₂, a₂), ha₂⟩).1 :=
    congrArg (Fin.val : Fin dΘ → ℕ) heq
  have hfin : T.ν ⟨(s₁, a₁), ha₁⟩ = T.ν ⟨(s₂, a₂), ha₂⟩ := Fin.ext hv
  have hinj := T.ν.injective hfin
  exact ⟨congrArg (fun p : M.AdmissiblePair ↦ p.1.1) hinj,
    congrArg (fun p : M.AdmissiblePair ↦ p.1.2) hinj⟩

/-- Inverse indexing map `Fin dΘ → {p : M.AdmissiblePair // p.1.1 ≠ sg}` under Assumption 1. -/
def invIdx (hSSP : M.IsSSP sg ag) (j : Fin dΘ) : {p : M.AdmissiblePair // p.1.1 ≠ sg} :=
  ⟨T.ν.symm (Fin.castSucc j), fun hsg ↦ by
    have hadm : (T.ν.symm (Fin.castSucc j)).1.2 = ag := by
      have hm := (T.ν.symm (Fin.castSucc j)).2
      rw [hsg, hSSP.admissible_goal, Finset.mem_singleton] at hm
      exact hm
    have hp : T.ν.symm (Fin.castSucc j) = ⟨(sg, ag), T.ag_admissible⟩ :=
      Subtype.ext (Prod.ext hsg hadm)
    have hν := congrArg T.ν hp
    rw [T.ν.apply_symm_apply, T.ν_goal] at hν
    exact absurd (congrArg Fin.val hν) (Nat.ne_of_lt j.2)⟩

@[simp]
lemma idx_invIdx (hSSP : M.IsSSP sg ag) (j : Fin dΘ) :
    let p := T.invIdx hSSP j
    T.idx p.2 p.1.2 = j := by
  ext
  simp [idx, invIdx]

@[simp]
lemma invIdx_idx (hSSP : M.IsSSP sg ag) {s : S} {a : A} (hs : s ≠ sg)
    (ha : a ∈ M.admissible s) :
    (T.invIdx hSSP (T.idx hs ha)).1 = ⟨(s, a), ha⟩ := by
  apply T.ν.injective
  ext
  simp [invIdx, idx]

/-- Canonical tabular action-value function `Q_θ(s, a)` on `EuclideanSpace ℝ (Fin dΘ)`. -/
def qVal [DecidableEq S] [DecidableEq A] (θ : EuclideanSpace ℝ (Fin dΘ)) (s : S) (a : A) : ℝ :=
  if h : s ≠ sg ∧ a ∈ M.admissible s then θ (T.idx h.1 h.2) else 0

lemma qVal_def [DecidableEq S] [DecidableEq A] (θ : EuclideanSpace ℝ (Fin dΘ)) (s : S) (a : A) :
    T.qVal θ s a =
      if h : s ≠ sg ∧ a ∈ M.admissible s then θ (T.idx h.1 h.2) else 0 := rfl

lemma qVal_of_ne [DecidableEq S] [DecidableEq A] (θ : EuclideanSpace ℝ (Fin dΘ)) {s : S} {a : A}
    (hs : s ≠ sg) (ha : a ∈ M.admissible s) :
    T.qVal θ s a = θ (T.idx hs ha) := by
  rw [qVal_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hs, ha⟩)

@[simp]
lemma qVal_goal [DecidableEq S] [DecidableEq A] (θ : EuclideanSpace ℝ (Fin dΘ)) (a : A) :
    T.qVal θ sg a = 0 := by
  rw [qVal_def]
  split_ifs with h
  · exact False.elim (h.1 rfl)
  · rfl

lemma continuous_qVal [DecidableEq S] [DecidableEq A] (s : S) (a : A) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦ T.qVal θ s a) := by
  by_cases h : s ≠ sg ∧ a ∈ M.admissible s
  · have hq : (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦ T.qVal θ s a) = fun θ ↦ θ (T.idx h.1 h.2) :=
      funext fun θ ↦ T.qVal_of_ne θ h.1 h.2
    rw [hq]
    exact (EuclideanSpace.proj (T.idx h.1 h.2)).continuous
  · have hq : (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦ T.qVal θ s a) = fun _ ↦ 0 :=
      funext fun θ ↦ by rw [qVal_def]; split_ifs; rfl
    rw [hq]
    exact continuous_const

end TabularQ

/-- Set of next states reachable with positive transition probability from the dataset
`\mathcal{S}^{\mathcal{D}_\tau} := \bigcup_{i=1}^n \mathrm{supp}(p^S(\cdot | s_i, a_i))`
(`sections/theoretical_results.tex:87`). -/
def nextStateSupport {sg : S} {n : ℕ} (D : M.UniqueDataset sg n) : Set S :=
  {s' : S | ∃ i : Fin n, s' ∈ (M.trans (D.state i) (D.action i)).support}

lemma mem_nextStateSupport_iff {sg : S} {n : ℕ} (D : M.UniqueDataset sg n) {s' : S} :
    s' ∈ M.nextStateSupport D ↔
      ∃ i : Fin n, 0 < (M.trans (D.state i) (D.action i) s').toReal := by
  simp only [nextStateSupport, Set.mem_ofPred_eq, PMF.mem_support_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ENNReal.toReal_pos hi (PMF.apply_ne_top _ _)⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, fun h0 ↦ by simp [h0] at hi⟩⟩

end FiniteMDP

end TabularParametrization

section LipschitzLemma

private lemma abs_finsetMax_sub_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f g : α → ℝ) :
    |finsetMax s hs f - finsetMax s hs g| ≤ finsetMax s hs (fun a ↦ |f a - g a|) := by
  let M := finsetMax s hs (fun a ↦ |f a - g a|)
  have h1 : finsetMax s hs f ≤ finsetMax s hs g + M :=
    (finsetMax_le_iff hs).2 fun a ha ↦ by
      have hfg : f a ≤ g a + |f a - g a| := by linarith [le_abs_self (f a - g a)]
      exact hfg.trans (add_le_add (le_finsetMax_iff hs (f := g) ha)
        (le_finsetMax_iff hs (f := fun a ↦ |f a - g a|) ha))
  have h2 : finsetMax s hs g ≤ finsetMax s hs f + M :=
    (finsetMax_le_iff hs).2 fun a ha ↦ by
      have hgf : g a ≤ f a + |f a - g a| := by
        rw [abs_sub_comm]; linarith [le_abs_self (g a - f a)]
      exact hgf.trans (add_le_add (le_finsetMax_iff hs (f := f) ha)
        (le_finsetMax_iff hs (f := fun a ↦ |f a - g a|) ha))
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- **Lemma 4 (`\label{lem:lipschitz}`)**: if `θ ↦ Q_θ(s, a)` is `L`-Lipschitz for all admissible
`(s, a)`, then `G_τ = M.constraintMap D Qparam` is `(2 * √n * L)`-Lipschitz on
`EuclideanSpace ℝ (Fin dΘ)`. -/
theorem lipschitzWith_constraintMap {dΘ n : ℕ} {sg : S} (D : M.UniqueDataset sg n)
    (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ) {L : ℝ≥0}
    (hQ : ∀ s : S, ∀ a ∈ M.admissible s, LipschitzWith L (fun θ ↦ Qparam θ s a)) :
    LipschitzWith (⟨2 * √n * (L : ℝ), by positivity⟩ : ℝ≥0)
      (M.constraintMap D Qparam) := by
  refine LipschitzWith.of_dist_le_mul fun θ θ' ↦ ?_
  have hcoord : ∀ i : Fin n,
      |M.constraintMap D Qparam θ i - M.constraintMap D Qparam θ' i| ≤
        2 * (L : ℝ) * dist θ θ' := by
    intro i
    let s := D.state i
    let a := D.action i
    rw [M.constraintMap_apply, M.constraintMap_apply, M.bellmanResidual_def,
      M.bellmanResidual_def]
    have hq1 : |Qparam θ s a - Qparam θ' s a| ≤ (L : ℝ) * dist θ θ' := by
      simpa [Real.dist_eq] using (hQ s a (D.admissible i)).dist_le_mul θ θ'
    have hq2 : |∑ s' : S, (M.trans s a s').toReal *
          finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ s') -
        ∑ s' : S, (M.trans s a s').toReal *
          finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ' s')| ≤
        (L : ℝ) * dist θ θ' := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ s' : S, ((M.trans s a s').toReal *
              finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ s') -
            (M.trans s a s').toReal *
              finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ' s'))|
          ≤ ∑ s' : S, |(M.trans s a s').toReal *
              (finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ s') -
               finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ' s'))| := by
            simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s' : S, (M.trans s a s').toReal * ((L : ℝ) * dist θ θ') := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            refine (abs_finsetMax_sub_le _ _ _).trans ?_
            exact (finsetMax_le_iff _).2 fun a' ha' ↦ by
              simpa [Real.dist_eq] using (hQ s' a' ha').dist_le_mul θ θ'
        _ = (L : ℝ) * dist θ θ' := by
            have htot : ∑ s' : S, M.trans s a s' = 1 := by
              have h := (M.trans s a).tsum_coe
              rwa [tsum_fintype] at h
            rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), htot,
              ENNReal.toReal_one, one_mul]
    calc |(Qparam θ s a - ∑ s' : S, (M.trans s a s').toReal *
            finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ s')) -
          (Qparam θ' s a - ∑ s' : S, (M.trans s a s').toReal *
            finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ' s'))|
        = |(Qparam θ s a - Qparam θ' s a) -
            (∑ s' : S, (M.trans s a s').toReal *
              finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ s') -
             ∑ s' : S, (M.trans s a s').toReal *
              finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ' s'))| := by
            ring_nf
      _ ≤ |Qparam θ s a - Qparam θ' s a| +
            |∑ s' : S, (M.trans s a s').toReal *
              finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ s') -
             ∑ s' : S, (M.trans s a s').toReal *
              finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ' s')| :=
            abs_sub _ _
      _ ≤ 2 * (L : ℝ) * dist θ θ' := by linarith
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin n,
      (dist (M.constraintMap D Qparam θ i) (M.constraintMap D Qparam θ' i)) ^ 2 ≤
      (n : ℝ) * (2 * (L : ℝ) * dist θ θ') ^ 2 := by
    calc ∑ i : Fin n,
          (dist (M.constraintMap D Qparam θ i) (M.constraintMap D Qparam θ' i)) ^ 2
        ≤ ∑ _ : Fin n, (2 * (L : ℝ) * dist θ θ') ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.dist_eq]
          exact sq_le_sq' (by linarith [abs_nonneg (M.constraintMap D Qparam θ i -
            M.constraintMap D Qparam θ' i), hcoord i]) (hcoord i)
      _ = (n : ℝ) * (2 * (L : ℝ) * dist θ θ') ^ 2 := by simp
  calc √(∑ i : Fin n,
          (dist (M.constraintMap D Qparam θ i) (M.constraintMap D Qparam θ' i)) ^ 2)
      ≤ √((n : ℝ) * (2 * (L : ℝ) * dist θ θ') ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √n * (2 * (L : ℝ) * dist θ θ') := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
    _ = (2 * √n * (L : ℝ)) * dist θ θ' := by ring

/-- Tabular specialization of Lemma 4 (`\label{lem:lipschitz}`): `G_τ` is `2√n`-Lipschitz. -/
theorem TabularQ.lipschitzWith_constraintMap [DecidableEq S] [DecidableEq A] {dΘ n : ℕ}
    {sg : S} {ag : A} (T : M.TabularQ sg ag dΘ) (D : M.UniqueDataset sg n) :
    LipschitzWith (⟨2 * √n, by positivity⟩ : ℝ≥0) (M.constraintMap D T.qVal) := by
  simpa using M.lipschitzWith_constraintMap D T.qVal (L := 1) fun s a _ ↦ by
    by_cases h : s ≠ sg ∧ a ∈ M.admissible s
    · have hq : (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦ T.qVal θ s a) = fun θ ↦ θ (T.idx h.1 h.2) :=
        funext fun θ ↦ T.qVal_of_ne θ h.1 h.2
      rw [hq]
      exact LipschitzWith.of_dist_le_mul fun θ θ' ↦ by
        simpa [Real.dist_eq, one_mul, dist_eq_norm] using
          PiLp.norm_apply_le (θ - θ') (T.idx h.1 h.2)
    · have hq : (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦ T.qVal θ s a) = fun _ ↦ 0 :=
        funext fun θ ↦ by rw [TabularQ.qVal_def]; split_ifs; rfl
      rw [hq]
      exact (LipschitzWith.const 0).weaken (by norm_num)

end FiniteMDP

end LipschitzLemma

end Papers.arxiv_2606_04845

end
end
