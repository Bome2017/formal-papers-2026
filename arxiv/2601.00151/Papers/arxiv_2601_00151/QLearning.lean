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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2601_00151.MDPDefs

/-!
# Q-Learning Gain Matrix, Uniform Gordin Ergodicity (Remark 3), and Linear MDPs

Formalizes Section 3 (intro, Remark 3 uniform Gordin ergodicity implication, and Case 1 exact
Linear MDP $\ell^\infty$-contraction) of `arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 3
  (`\label{q_learn_sec}`, `\label{opt_iter}`, `\label{gain_mat_q}`).

## Formalization notes

See `Papers/arxiv-2601.00151/README.md#formalization-notes` for Proposition 5 (Section 3.1) notes.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Section 3 Intro: Greedy Action Selection, Gain Matrix, Remark 3, and Linear MDPs -/

section IntroAndRemark3

variable {Ω α S U : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace S] [MeasurableSpace U] {d : ℕ}

/-- Measurable greedy action selector $\gamma_\theta : S \to U$ achieving
$\theta^\intercal \Phi(s, \gamma_\theta(s)) = \inf_{v \in U} \theta^\intercal \Phi(s, v)$. -/
def IsGreedySelector (φ : Fin d → S × U → ℝ) (γSel : EuclideanSpace ℝ (Fin d) → S → U) : Prop :=
  (∀ θ : EuclideanSpace ℝ (Fin d), Measurable (γSel θ)) ∧
    ∀ (θ : EuclideanSpace ℝ (Fin d)) (s : S),
      linearApprox φ θ (s, γSel θ s) = sInf (Set.range fun v : U ↦ linearApprox φ θ (s, v))

theorem isGreedySelector_def (φ : Fin d → S × U → ℝ) (γSel : EuclideanSpace ℝ (Fin d) → S → U) :
    IsGreedySelector φ γSel =
      ((∀ θ : EuclideanSpace ℝ (Fin d), Measurable (γSel θ)) ∧
        ∀ (θ : EuclideanSpace ℝ (Fin d)) (s : S),
          linearApprox φ θ (s, γSel θ s) =
            sInf (Set.range fun v : U ↦ linearApprox φ θ (s, v))) := by rfl

@[simp]
theorem isGreedySelector_iff {φ : Fin d → S × U → ℝ} {γSel : EuclideanSpace ℝ (Fin d) → S → U} :
    IsGreedySelector φ γSel ↔
      (∀ θ : EuclideanSpace ℝ (Fin d), Measurable (γSel θ)) ∧
        ∀ (θ : EuclideanSpace ℝ (Fin d)) (s : S),
          linearApprox φ θ (s, γSel θ s) =
            sInf (Set.range fun v : U ↦ linearApprox φ θ (s, v)) := by rfl

theorem linearApprox_eq_sum {X : Type*} (φ : Fin d → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    linearApprox φ θ x = ∑ i : Fin d, θ.ofLp i * φ i x := by
  rw [linearApprox_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [featureVec_ofLp, mul_comm]

theorem abs_linearApprox_le_sum {X : Type*} [MeasurableSpace X]
    {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    |linearApprox φ θ x| ≤ ∑ i : Fin d, |θ.ofLp i| := by
  rw [linearApprox_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i : Fin d, |θ.ofLp i * φ i x| = ∑ i : Fin d, |θ.ofLp i| * |φ i x| :=
      Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin d, |θ.ofLp i| * 1 := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ((isUnitBoundedBasis_iff.mp hφ).2 i x) (abs_nonneg _)
    _ = ∑ i : Fin d, |θ.ofLp i| := by simp

theorem bddBelow_range_linearApprox {φ : Fin d → S × U → ℝ} (hφ : IsUnitBoundedBasis φ)
    (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    BddBelow (Set.range fun v : U ↦ linearApprox φ θ (s, v)) :=
  ⟨-(∑ i : Fin d, |θ.ofLp i|), by
    rintro _ ⟨v, rfl⟩; exact neg_le_of_abs_le (abs_linearApprox_le_sum hφ θ (s, v))⟩

private lemma IsGreedySelector.le {φ : Fin d → S × U → ℝ}
    {γSel : EuclideanSpace ℝ (Fin d) → S → U} (hγ : IsGreedySelector φ γSel)
    (hφ : IsUnitBoundedBasis φ) (θ : EuclideanSpace ℝ (Fin d)) (s : S) (v : U) :
    linearApprox φ θ (s, γSel θ s) ≤ linearApprox φ θ (s, v) := by
  rw [(isGreedySelector_iff.mp hγ).2 θ s]
  exact csInf_le (bddBelow_range_linearApprox hφ θ s) ⟨v, rfl⟩

/-- Parameter-dependent Q-learning gain matrix
$A(s, s_1, u, \theta) := \Phi(s, u)\Phi(s, u)^\intercal -
\beta \Phi(s, u)\Phi(s_1, \gamma_\theta(s_1))^\intercal$. -/
noncomputable def qGainMatrix {S' U' : Type*} (φ : Fin d → S' × U' → ℝ) (β : ℝ)
    (s s₁ : S') (u : U') (γ_θ : S' → U') : Matrix (Fin d) (Fin d) ℝ :=
  outerProd (featureVec φ (s, u)) (featureVec φ (s, u)) -
    β • outerProd (featureVec φ (s, u)) (featureVec φ (s₁, γ_θ s₁))

theorem qGainMatrix_def {S' U' : Type*} (φ : Fin d → S' × U' → ℝ) (β : ℝ)
    (s s₁ : S') (u : U') (γ_θ : S' → U') :
    qGainMatrix φ β s s₁ u γ_θ = outerProd (featureVec φ (s, u)) (featureVec φ (s, u)) -
      β • outerProd (featureVec φ (s, u)) (featureVec φ (s₁, γ_θ s₁)) := by rfl

@[simp]
theorem qGainMatrix_apply {S' U' : Type*} (φ : Fin d → S' × U' → ℝ) (β : ℝ)
    (s s₁ : S') (u : U') (γ_θ : S' → U') (i j : Fin d) :
    qGainMatrix φ β s s₁ u γ_θ i j =
      φ i (s, u) * φ j (s, u) - β * (φ i (s, u) * φ j (s₁, γ_θ s₁)) := by simp [qGainMatrix_def]

@[simp]
theorem toEuclideanLin_qGainMatrix {S' U' : Type*} (φ : Fin d → S' × U' → ℝ) (β : ℝ)
    (s s₁ : S') (u : U') (γ_θ : S' → U') (θ : EuclideanSpace ℝ (Fin d)) :
    (qGainMatrix φ β s s₁ u γ_θ).toEuclideanLin θ =
      (linearApprox φ θ (s, u) - β * linearApprox φ θ (s₁, γ_θ s₁)) • featureVec φ (s, u) := by
  ext i
  change ((qGainMatrix φ β s s₁ u γ_θ).mulVec θ.ofLp) i =
    ((linearApprox φ θ (s, u) - β * linearApprox φ θ (s₁, γ_θ s₁)) • featureVec φ (s, u)).ofLp i
  simp only [Matrix.mulVec, dotProduct, qGainMatrix_apply, PiLp.smul_apply, smul_eq_mul,
    featureVec_ofLp, linearApprox_eq_sum]
  rw [sub_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Equivalence between `qLearningLinearIter` and the nonlinear gain-matrix recursion using
`qGainMatrix` whenever `γSel` selects a greedy action at every state. -/
theorem qLearningLinearIter_succ_eq_gain {Ω' S' U' : Type*}
    (φ : Fin d → S' × U' → ℝ) (β : ℝ) (αSeq : ℕ → ℝ) (θ₀ : Ω' → EuclideanSpace ℝ (Fin d))
    (sProc : ℕ → Ω' → S') (uProc : ℕ → Ω' → U') (cProc : ℕ → Ω' → ℝ)
    (γSel : EuclideanSpace ℝ (Fin d) → S' → U')
    (hγ : ∀ θ s, linearApprox φ θ (s, γSel θ s) = sInf (Set.range fun v ↦ linearApprox φ θ (s, v)))
    (t : ℕ) (ω : Ω') :
    qLearningLinearIter φ β αSeq θ₀ sProc uProc cProc (t + 1) ω =
      let θ := qLearningLinearIter φ β αSeq θ₀ sProc uProc cProc t ω
      θ + αSeq t •
        (-(qGainMatrix φ β (sProc t ω) (sProc (t + 1) ω) (uProc t ω) (γSel θ)).toEuclideanLin θ +
          cProc t ω • featureVec φ (sProc t ω, uProc t ω)) := by
  rw [qLearningLinearIter_succ]; dsimp only
  set θ := qLearningLinearIter φ β αSeq θ₀ sProc uProc cProc t ω
  rw [← hγ θ (sProc (t + 1) ω), toEuclideanLin_qGainMatrix]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- Extended non-negative scalar Gordin/Poisson series
$Y_t^f := \sum_{k=0}^\infty |E[f(Z_{t+k}) \mid \mathcal{F}_t] - \int f\,d\pi|$ (Remark 3). -/
noncomputable def ennrealUniformGordinSum (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (π : Measure α)
    (f : α → ℝ) (Z : ℕ → Ω → α) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal
    |MeasureTheory.condExp (ℱ t) P (fun ω' ↦ f (Z (t + k) ω')) ω - ∫ z, f z ∂π|

theorem ennrealUniformGordinSum_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (π : Measure α)
    (f : α → ℝ) (Z : ℕ → Ω → α) (t : ℕ) (ω : Ω) :
    ennrealUniformGordinSum P ℱ π f Z t ω = ∑' k : ℕ, ENNReal.ofReal
      |MeasureTheory.condExp (ℱ t) P (fun ω' ↦ f (Z (t + k) ω')) ω - ∫ z, f z ∂π| := by rfl

/-- Uniform Gordin/Poisson $L^2$ bound $\sup_{\|f\|_\infty \le 1,\, t} \|Y_t^f\|_2 < \infty$
(Remark 3). -/
def HasUniformGordinBound (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (π : Measure α)
    (Z : ℕ → Ω → α) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ f : α → ℝ, Measurable f → (∀ z : α, |f z| ≤ 1) →
    ∀ t : ℕ, ∫⁻ ω, (ennrealUniformGordinSum P ℱ π f Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)

theorem hasUniformGordinBound_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (π : Measure α)
    (Z : ℕ → Ω → α) :
    HasUniformGordinBound P ℱ π Z = ∃ B : ℝ, 0 ≤ B ∧ ∀ f : α → ℝ, Measurable f →
      (∀ z : α, |f z| ≤ 1) → ∀ t : ℕ,
        ∫⁻ ω, (ennrealUniformGordinSum P ℱ π f Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2) := by rfl

@[simp]
theorem hasUniformGordinBound_iff {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {π : Measure α}
    {Z : ℕ → Ω → α} :
    HasUniformGordinBound P ℱ π Z ↔ ∃ B : ℝ, 0 ≤ B ∧ ∀ f : α → ℝ, Measurable f →
      (∀ z : α, |f z| ≤ 1) → ∀ t : ℕ,
        ∫⁻ ω, (ennrealUniformGordinSum P ℱ π f Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2) := by rfl

private lemma euclid_eq_sum_single (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v.ofLp i • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
  apply (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective
  rw [map_sum]
  ext j
  simp [Pi.single_apply]

private lemma norm_euclid_le_sum_abs (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v.ofLp i| := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  simp_rw [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (f := fun i ↦ |v.ofLp i|) fun _ _ ↦ abs_nonneg _

private lemma spectralNorm_le_sum_abs (M : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm M ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  refine (norm_euclid_le_sum_abs _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change |(M.mulVec v.ofLp) i| ≤ (∑ j : Fin d, |M i j|) * ‖v‖
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j) (abs_nonneg _)

private lemma abs_entry_le_spectralNorm (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |M i j| ≤ spectralNorm M := by
  let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j 1)
  have hej : ‖ej‖ ≤ 1 := by
    refine (norm_euclid_le_sum_abs ej).trans ?_
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hkj; simp [ej, Pi.single_eq_of_ne hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have h := PiLp.norm_apply_le (M.toEuclideanLin ej) i
  have hval : (M.toEuclideanLin ej).ofLp i = M i j := by
    change (M.mulVec ej.ofLp) i = M i j; simp only [Matrix.mulVec, dotProduct, ej]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hval, Real.norm_eq_abs] at h
  exact h.trans ((norm_toEuclideanLin_le_spectralNorm M ej).trans
    (mul_le_of_le_one_right (spectralNorm_nonneg M) hej))

private lemma lintegral_finset_sum_fun {ι : Type*} (s : Finset ι) {P : Measure Ω}
    {g : ι → Ω → ℝ≥0∞} (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ ω, ∑ i ∈ s, g i ω ∂P = ∑ i ∈ s, ∫⁻ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hg a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_sq_le_of_uniformGordin {ι : Type*} [Fintype ι]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {π : Measure α} {Z : ℕ → Ω → α}
    {B M : ℝ} (_hB₀ : 0 ≤ B) (hM₀ : 0 ≤ M)
    (hB : ∀ f : α → ℝ, Measurable f → (∀ z : α, |f z| ≤ 1) →
      ∀ t : ℕ, ∫⁻ ω, (ennrealUniformGordinSum P ℱ π f Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2))
    (f : ι → α → ℝ) (hf_meas : ∀ i, Measurable (f i)) (hf_bdd : ∀ i z, |f i z| ≤ 1)
    (t : ℕ) (S : Ω → ℝ≥0∞)
    (hS : ∀ᵐ ω ∂P, S ω ≤ ∑ i : ι, ENNReal.ofReal M * ennrealUniformGordinSum P ℱ π (f i) Z t ω) :
    ∫⁻ ω, S ω ^ 2 ∂P ≤ ENNReal.ofReal (((Fintype.card ι : ℕ) * M * B) ^ 2) := by
  have hm : ∀ i : ι, Measurable (ennrealUniformGordinSum P ℱ π (f i) Z t) := fun i ↦
    Measurable.tsum fun k ↦ Measurable.ennreal_ofReal (continuous_abs.measurable.comp
      (((stronglyMeasurable_condExp.mono (ℱ.le t)).measurable).sub measurable_const))
  have hsq : ∀ x : ι → ℝ≥0∞, (∑ i : ι, x i) ^ 2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i : ι, x i ^ 2 := by
    intro x
    have hpair : ∀ i j : ι, 2 * (x i * x j) ≤ x i ^ 2 + x j ^ 2 := by
      intro i j
      rcases eq_or_ne (x i) ⊤ with hi | hi; · simp [hi]
      rcases eq_or_ne (x j) ⊤ with hj | hj; · simp [hj]
      lift x i to ℝ≥0 using hi with xi; lift x j to ℝ≥0 using hj with xj
      norm_cast
      exact NNReal.coe_le_coe.mp (by
        have h0 : 0 ≤ ((xi : ℝ) - (xj : ℝ)) ^ 2 := sq_nonneg _; push_cast; linarith)
    refine (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp ?_
    calc
      2 * ((∑ i : ι, x i) ^ 2) = ∑ i : ι, ∑ j : ι, 2 * (x i * x j) := by
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ ≤ ∑ i : ι, ∑ j : ι, (x i ^ 2 + x j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
      _ = 2 * ((Fintype.card ι : ℝ≥0∞) * ∑ i : ι, x i ^ 2) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]; ring
  calc
    ∫⁻ ω, S ω ^ 2 ∂P
      ≤ ∫⁻ ω, (Fintype.card ι : ℝ≥0∞) * ∑ i : ι,
          (ENNReal.ofReal M) ^ 2 * (ennrealUniformGordinSum P ℱ π (f i) Z t ω) ^ 2 ∂P := by
        refine (lintegral_mono_ae (hS.mono fun ω hω ↦ pow_le_pow_left' hω 2)).trans ?_
        refine lintegral_mono fun ω ↦ (hsq _).trans ?_
        gcongr with i
        rw [mul_pow]
    _ = (Fintype.card ι : ℝ≥0∞) * ∑ i : ι, (ENNReal.ofReal M) ^ 2 *
          ∫⁻ ω, (ennrealUniformGordinSum P ℱ π (f i) Z t ω) ^ 2 ∂P := by
        have hm_t : ∀ i : ι, Measurable fun ω ↦
            (ENNReal.ofReal M) ^ 2 * (ennrealUniformGordinSum P ℱ π (f i) Z t ω) ^ 2 :=
          fun i ↦ measurable_const.mul ((hm i).pow_const 2)
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ ↦ hm_t i),
          lintegral_finset_sum_fun _ fun i _ ↦ hm_t i]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul _ ((hm i).pow_const 2)
    _ ≤ (Fintype.card ι : ℝ≥0∞) * ∑ _i : ι, (ENNReal.ofReal M) ^ 2 * ENNReal.ofReal (B ^ 2) := by
        gcongr with i; exact hB (f i) (hf_meas i) (hf_bdd i) t
    _ = ENNReal.ofReal (((Fintype.card ι : ℕ) * M * B) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hc : (Fintype.card ι : ℝ≥0∞) = ENNReal.ofReal ((Fintype.card ι : ℕ) : ℝ) := by
          simp [ENNReal.ofReal_natCast]
        rw [hc, ← ENNReal.ofReal_pow hM₀]
        repeat rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Remark 3 (matrix bound): `HasUniformGordinBound` implies `bdd_l2_A` for bounded measurable
`A_fn`. -/
theorem HasUniformGordinBound.bdd_l2_A {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {π : Measure α}
    {Z : ℕ → Ω → α} (hG : HasUniformGordinBound P ℱ π Z)
    (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (hmeasA : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    {K : ℝ} (hK₀ : 0 ≤ K) (hKA : ∀ z : α, spectralNorm (A_fn z) ≤ K) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ t : ℕ,
      ∫⁻ ω, (ennrealGordinMatrixSum P ℱ π A_fn Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B' ^ 2) := by
  obtain ⟨B, hB₀, hB⟩ := hasUniformGordinBound_iff.mp hG
  let M : ℝ := K + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨(Fintype.card (Fin d × Fin d) : ℕ) * M * B, by positivity, fun t ↦ ?_⟩
  let f : Fin d × Fin d → α → ℝ := fun p z ↦ M⁻¹ * A_fn z p.1 p.2
  refine lintegral_sq_le_of_uniformGordin hB₀ hM_pos.le hB f
    (fun p ↦ measurable_const.mul (hmeasA p.1 p.2))
    (fun p z ↦ by
      rw [abs_mul, abs_inv, abs_of_pos hM_pos]
      exact inv_mul_le_iff₀ hM_pos |>.mpr ((abs_entry_le_spectralNorm (A_fn z) p.1 p.2).trans
        ((hKA z).trans (by linarith)))) t _ ?_
  have hae_step : ∀ q : (Fin d × Fin d) × ℕ, ∀ᵐ ω ∂P,
      |MeasureTheory.condExp (ℱ t) P (fun ω' ↦ A_fn (Z (t + q.2) ω') q.1.1 q.1.2) ω -
          ∫ z, A_fn z q.1.1 q.1.2 ∂π| =
        M * |MeasureTheory.condExp (ℱ t) P (fun ω' ↦ f q.1 (Z (t + q.2) ω')) ω -
          ∫ z, f q.1 z ∂π| := by
    intro ⟨p, k⟩
    filter_upwards [MeasureTheory.condExp_smul (μ := P) M⁻¹
      (fun ω' ↦ A_fn (Z (t + k) ω') p.1 p.2) (ℱ t)] with ω hω
    have hint : ∫ z, f p z ∂π = M⁻¹ * ∫ z, A_fn z p.1 p.2 ∂π := integral_const_mul M⁻¹ _
    change |MeasureTheory.condExp (ℱ t) P (fun ω' ↦ A_fn (Z (t + k) ω') p.1 p.2) ω - _| =
      M * |MeasureTheory.condExp (ℱ t) P (M⁻¹ • fun ω' ↦ A_fn (Z (t + k) ω') p.1 p.2) ω - _|
    rw [hω, Pi.smul_apply, smul_eq_mul, hint, ← mul_sub, abs_mul, abs_inv, abs_of_pos hM_pos,
      ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
  filter_upwards [ae_all_iff.mpr hae_step] with ω hω
  have hrhs : ∑ p : Fin d × Fin d, ENNReal.ofReal M * ennrealUniformGordinSum P ℱ π (f p) Z t ω =
      ∑' k : ℕ, ∑ p : Fin d × Fin d, ENNReal.ofReal M * ENNReal.ofReal
        |MeasureTheory.condExp (ℱ t) P (fun ω' ↦ f p (Z (t + k) ω')) ω - ∫ z, f p z ∂π| := by
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [ENNReal.tsum_mul_left, ennrealUniformGordinSum_def]
  rw [ennrealGordinMatrixSum_def, hrhs]
  refine tsum_le_tsum fun k ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (spectralNorm_le_sum_abs _)).trans ?_
  rw [← Fintype.sum_prod_type', ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact Finset.sum_le_sum fun p _ ↦ by
    simp only [Matrix.sub_apply, condExpMatrix_apply, statMeanMatrix_apply, hω (p, k),
      ENNReal.ofReal_mul hM_pos.le, le_rfl]

private lemma integrable_euclidean_of_bdd {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (g : X → EuclideanSpace ℝ (Fin d))
    (hg_meas : ∀ i : Fin d, Measurable fun x ↦ (g x).ofLp i) {K : ℝ} (hg_bdd : ∀ x, ‖g x‖ ≤ K) :
    Integrable g μ := by
  have hsm : StronglyMeasurable g := by
    have hEq : g = fun x ↦ ∑ i : Fin d, (g x).ofLp i • WithLp.toLp 2 (Pi.single i (1 : ℝ)) :=
      funext fun x ↦ euclid_eq_sum_single (g x)
    rw [hEq]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hg_meas i).stronglyMeasurable.smul_const _
  exact Integrable.of_bound hsm.aestronglyMeasurable K (Filter.Eventually.of_forall hg_bdd)

/-- Remark 3 (vector bound): `HasUniformGordinBound` implies `bdd_l2_b` for bounded measurable
`b_fn`. -/
theorem HasUniformGordinBound.bdd_l2_b {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {π : Measure α} [IsFiniteMeasure π]
    {Z : ℕ → Ω → α} (hZ : ∀ t : ℕ, Measurable (Z t)) (hG : HasUniformGordinBound P ℱ π Z)
    (b_fn : α → EuclideanSpace ℝ (Fin d))
    (hmeasb : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    {K : ℝ} (hK₀ : 0 ≤ K) (hKb : ∀ z : α, ‖b_fn z‖ ≤ K) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ t : ℕ,
      ∫⁻ ω, (ennrealGordinVecSum P ℱ π b_fn Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B' ^ 2) := by
  obtain ⟨B, hB₀, hB⟩ := hasUniformGordinBound_iff.mp hG
  let M : ℝ := K + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨(Fintype.card (Fin d) : ℕ) * M * B, by positivity, fun t ↦ ?_⟩
  let f : Fin d → α → ℝ := fun i z ↦ M⁻¹ * (b_fn z).ofLp i
  refine lintegral_sq_le_of_uniformGordin hB₀ hM_pos.le hB f
    (fun i ↦ measurable_const.mul (hmeasb i))
    (fun i z ↦ by
      rw [abs_mul, abs_inv, abs_of_pos hM_pos]
      have hi : |(b_fn z).ofLp i| ≤ ‖b_fn z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b_fn z) i
      exact inv_mul_le_iff₀ hM_pos |>.mpr (hi.trans ((hKb z).trans (by linarith)))) t _ ?_
  have hb_int_π : Integrable b_fn π := integrable_euclidean_of_bdd b_fn hmeasb hKb
  have hae_step : ∀ q : Fin d × ℕ, ∀ᵐ ω ∂P,
      |((MeasureTheory.condExp (ℱ t) P (fun ω' ↦ b_fn (Z (t + q.2) ω')) ω) -
          statMeanVec π b_fn).ofLp q.1| =
        M * |MeasureTheory.condExp (ℱ t) P (fun ω' ↦ f q.1 (Z (t + q.2) ω')) ω -
          ∫ z, f q.1 z ∂π| := by
    intro ⟨i, k⟩
    have hb_int_P : Integrable (fun ω' ↦ b_fn (Z (t + k) ω')) P :=
      integrable_euclidean_of_bdd _ (fun j ↦ (hmeasb j).comp (hZ (t + k))) fun _ ↦ hKb _
    have hint_proj : (statMeanVec π b_fn).ofLp i = ∫ z, (b_fn z).ofLp i ∂π := by
      rw [statMeanVec_def]
      exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hb_int_π).symm
    have hint_f : ∫ z, f i z ∂π = M⁻¹ * ∫ z, (b_fn z).ofLp i ∂π := integral_const_mul M⁻¹ _
    filter_upwards [ContinuousLinearMap.comp_condExp_comm (m := ℱ t) hb_int_P
        (EuclideanSpace.proj i),
      MeasureTheory.condExp_smul (μ := P) M⁻¹
        (fun ω' ↦ (b_fn (Z (t + k) ω')).ofLp i) (ℱ t)] with ω hω_comp hω_smul
    have hproj_ω : (MeasureTheory.condExp (ℱ t) P (fun ω' ↦ b_fn (Z (t + k) ω')) ω).ofLp i =
        MeasureTheory.condExp (ℱ t) P (fun ω' ↦ (b_fn (Z (t + k) ω')).ofLp i) ω := hω_comp
    change |(MeasureTheory.condExp (ℱ t) P (fun ω' ↦ b_fn (Z (t + k) ω')) ω).ofLp i -
        (statMeanVec π b_fn).ofLp i| =
      M * |MeasureTheory.condExp (ℱ t) P (M⁻¹ • fun ω' ↦ (b_fn (Z (t + k) ω')).ofLp i) ω - _|
    rw [hproj_ω, hint_proj, hω_smul, Pi.smul_apply, smul_eq_mul, hint_f, ← mul_sub, abs_mul,
      abs_inv, abs_of_pos hM_pos, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
  filter_upwards [ae_all_iff.mpr hae_step] with ω hω
  have hrhs : ∑ i : Fin d, ENNReal.ofReal M * ennrealUniformGordinSum P ℱ π (f i) Z t ω =
      ∑' k : ℕ, ∑ i : Fin d, ENNReal.ofReal M * ENNReal.ofReal
        |MeasureTheory.condExp (ℱ t) P (fun ω' ↦ f i (Z (t + k) ω')) ω - ∫ z, f i z ∂π| := by
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.tsum_mul_left, ennrealUniformGordinSum_def]
  rw [ennrealGordinVecSum_def, hrhs]
  refine tsum_le_tsum fun k ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (norm_euclid_le_sum_abs _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact Finset.sum_le_sum fun i _ ↦ by rw [hω (i, k), ENNReal.ofReal_mul hM_pos.le]

/-- Remark 3: `HasUniformGordinBound` plus Cesàro averaging and bounded measurable `A_fn, b_fn`
yields `IsPoissonErgodic`. -/
theorem HasUniformGordinBound.isPoissonErgodic {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {π : Measure α} [IsFiniteMeasure π]
    {Z : ℕ → Ω → α} (hZ : ∀ t : ℕ, Measurable (Z t)) (hG : HasUniformGordinBound P ℱ π Z)
    (hcesaro : ∀ f : α → ℝ, Measurable f → (∃ M : ℝ, ∀ z, |f z| ≤ M) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, f (Z (t + 1) ω))
        atTop (𝓝 (∫ z, f z ∂π)))
    (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (b_fn : α → EuclideanSpace ℝ (Fin d))
    (hmeasA : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hmeasb : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    (hbdd : ∃ K : ℝ, 0 ≤ K ∧ (∀ z : α, spectralNorm (A_fn z) ≤ K) ∧ (∀ z : α, ‖b_fn z‖ ≤ K)) :
    IsPoissonErgodic P ℱ π A_fn b_fn Z := by
  obtain ⟨K, hK₀, hKA, hKb⟩ := hbdd
  exact ⟨hcesaro, hG.bdd_l2_A A_fn hmeasA hK₀ hKA, hG.bdd_l2_b hZ b_fn hmeasb hK₀ hKb,
    hmeasA, hmeasb, ⟨K, hK₀, hKA, hKb⟩⟩

/-- Linear MDP structure (Section 3, Case 1): $c(s, u)$ and $\int h(s_1)\,\eta(ds_1 \mid s, u)$
for bounded measurable $h : S \to \mathbb{R}$ lie in $\mathrm{span}(\Phi)$. -/
def IsLinearMDP (φ : Fin d → S × U → ℝ) (c : S → U → ℝ) (η : Kernel (S × U) S) : Prop :=
  (∃ θ_c : EuclideanSpace ℝ (Fin d), ∀ s u, c s u = linearApprox φ θ_c (s, u)) ∧
    ∀ h : S → ℝ, Measurable h → (∃ M : ℝ, ∀ s : S, |h s| ≤ M) →
      ∃ θ_h : EuclideanSpace ℝ (Fin d), ∀ s u, ∫ s₁, h s₁ ∂(η (s, u)) = linearApprox φ θ_h (s, u)

theorem isLinearMDP_def (φ : Fin d → S × U → ℝ) (c : S → U → ℝ) (η : Kernel (S × U) S) :
    IsLinearMDP φ c η =
      ((∃ θ_c : EuclideanSpace ℝ (Fin d), ∀ s u, c s u = linearApprox φ θ_c (s, u)) ∧
        ∀ h : S → ℝ, Measurable h → (∃ M : ℝ, ∀ s : S, |h s| ≤ M) →
          ∃ θ_h : EuclideanSpace ℝ (Fin d),
            ∀ s u, ∫ s₁, h s₁ ∂(η (s, u)) = linearApprox φ θ_h (s, u)) := by rfl

@[simp]
theorem isLinearMDP_iff {φ : Fin d → S × U → ℝ} {c : S → U → ℝ} {η : Kernel (S × U) S} :
    IsLinearMDP φ c η ↔
      (∃ θ_c : EuclideanSpace ℝ (Fin d), ∀ s u, c s u = linearApprox φ θ_c (s, u)) ∧
        ∀ h : S → ℝ, Measurable h → (∃ M : ℝ, ∀ s : S, |h s| ≤ M) →
          ∃ θ_h : EuclideanSpace ℝ (Fin d),
            ∀ s u, ∫ s₁, h s₁ ∂(η (s, u)) = linearApprox φ θ_h (s, u) := by rfl

theorem measurable_greedyMin {φ : Fin d → S × U → ℝ} (hφ : IsUnitBoundedBasis φ)
    {γSel : EuclideanSpace ℝ (Fin d) → S → U} (hγ : IsGreedySelector φ γSel)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun s₁ : S ↦ sInf (Set.range fun v : U ↦ linearApprox φ θ (s₁, v))) := by
  have hEq : (fun s₁ : S ↦ sInf (Set.range fun v : U ↦ linearApprox φ θ (s₁, v))) =
      fun s₁ ↦ ∑ i : Fin d, θ.ofLp i * φ i (s₁, γSel θ s₁) :=
    funext fun s₁ ↦ by rw [← (isGreedySelector_iff.mp hγ).2 θ s₁, linearApprox_eq_sum]
  rw [hEq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
    (((isUnitBoundedBasis_iff.mp hφ).1 i).comp
      (measurable_id.prodMk ((isGreedySelector_iff.mp hγ).1 θ)))

theorem abs_greedyMin_le {φ : Fin d → S × U → ℝ} (hφ : IsUnitBoundedBasis φ)
    {γSel : EuclideanSpace ℝ (Fin d) → S → U} (hγ : IsGreedySelector φ γSel)
    (θ : EuclideanSpace ℝ (Fin d)) (s₁ : S) :
    |sInf (Set.range fun v : U ↦ linearApprox φ θ (s₁, v))| ≤ ∑ i : Fin d, |θ.ofLp i| := by
  rw [← (isGreedySelector_iff.mp hγ).2 θ s₁]
  exact abs_linearApprox_le_sum hφ θ (s₁, γSel θ s₁)

/-- Case 1 (Linear MDP invariance): `optQBellmanFun` preserves $\mathrm{span}(\Phi)$ pointwise
and `featureProj` fixes its $L^2(\pi_{SU})$ class. -/
theorem IsLinearMDP.exists_optQBellmanFun_eq_linearApprox {φ : Fin d → S × U → ℝ}
    (hφ : IsUnitBoundedBasis φ) {γSel : EuclideanSpace ℝ (Fin d) → S → U}
    (hγ : IsGreedySelector φ γSel) {c : S → U → ℝ} {η : Kernel (S × U) S}
    (hLin : IsLinearMDP φ c η) (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∃ θ' : EuclideanSpace ℝ (Fin d),
      optQBellmanFun c η β (linearApprox φ θ) = linearApprox φ θ' ∧
        ∀ (π_SU : Measure (S × U)) [IsFiniteMeasure π_SU],
          featureProj π_SU hφ (featureToLp π_SU hφ θ') = featureToLp π_SU hφ θ' := by
  obtain ⟨⟨θ_c, hθ_c⟩, hη⟩ := isLinearMDP_iff.mp hLin
  obtain ⟨θ_g, hθ_g⟩ := hη _ (measurable_greedyMin hφ hγ θ)
    ⟨∑ i : Fin d, |θ.ofLp i|, abs_greedyMin_le hφ hγ θ⟩
  refine ⟨θ_c + β • θ_g, funext fun ⟨s, u⟩ ↦ ?_, fun π_SU _ ↦ ?_⟩
  · rw [optQBellmanFun_apply, hθ_c s u, hθ_g s u, linearApprox_apply, linearApprox_apply,
      linearApprox_apply, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
  · rw [featureProj_def, Submodule.starProjection_eq_self_iff, featureSubspace_def]
    exact ⟨θ_c + β • θ_g, rfl⟩

/-- Pointwise supremum-norm contraction bound $|T g_1(s, u) - T g_2(s, u)| \le \beta M$ when
$|g_1 - g_2| \le M$. -/
theorem abs_optQBellmanFun_sub_le [Nonempty U] (c : S → U → ℝ) (η : Kernel (S × U) S)
    [IsMarkovKernel η] {β : ℝ} (hβ₀ : 0 ≤ β) {g₁ g₂ : S × U → ℝ}
    (hbdd₁ : ∀ s₁ : S, BddBelow (Set.range fun v : U ↦ g₁ (s₁, v)))
    (hbdd₂ : ∀ s₁ : S, BddBelow (Set.range fun v : U ↦ g₂ (s₁, v)))
    (hint₁ : ∀ su : S × U, Integrable (fun s₁ ↦ sInf (Set.range fun v : U ↦ g₁ (s₁, v))) (η su))
    (hint₂ : ∀ su : S × U, Integrable (fun s₁ ↦ sInf (Set.range fun v : U ↦ g₂ (s₁, v))) (η su))
    {M : ℝ} (hdiff : ∀ su : S × U, |g₁ su - g₂ su| ≤ M) (su : S × U) :
    |optQBellmanFun c η β g₁ su - optQBellmanFun c η β g₂ su| ≤ β * M := by
  have hmin_diff : ∀ s₁ : S,
      |sInf (Set.range fun v : U ↦ g₁ (s₁, v)) -
        sInf (Set.range fun v : U ↦ g₂ (s₁, v))| ≤ M := fun s₁ ↦ abs_sub_le_iff.mpr
    ⟨sub_le_comm.mp <| le_csInf (Set.range_nonempty fun v : U ↦ g₂ (s₁, v)) fun _ ⟨v, hv⟩ ↦ by
        subst hv; linarith [csInf_le (hbdd₁ s₁) ⟨v, rfl⟩, (abs_le.mp (hdiff (s₁, v))).2],
      sub_le_comm.mp <| le_csInf (Set.range_nonempty fun v : U ↦ g₁ (s₁, v)) fun _ ⟨v, hv⟩ ↦ by
        subst hv; linarith [csInf_le (hbdd₂ s₁) ⟨v, rfl⟩, (abs_le.mp (hdiff (s₁, v))).1]⟩
  rw [optQBellmanFun_apply, optQBellmanFun_apply, add_sub_add_left_eq_sub, ← mul_sub,
    ← integral_sub (hint₁ su) (hint₂ su), abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  have hnorm := norm_integral_le_integral_norm (μ := η su)
    (fun s₁ ↦ sInf (Set.range fun v : U ↦ g₁ (s₁, v)) - sInf (Set.range fun v : U ↦ g₂ (s₁, v)))
  simp only [Real.norm_eq_abs] at hnorm
  exact hnorm.trans ((integral_mono_ae ((hint₁ su).sub (hint₂ su)).norm (integrable_const M)
    (Filter.Eventually.of_forall hmin_diff)).trans (by simp))

/-- Embedding of linear basis approximations into $\ell^\infty(X, \mathbb{R})$. -/
noncomputable def linearApproxLpInfty {X : Type*} [MeasurableSpace X]
    {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] lp (fun _ : X ↦ ℝ) ∞ where
  toFun θ := ⟨linearApprox φ θ, memℓp_infty ⟨∑ i : Fin d, |θ.ofLp i|, by
    rintro _ ⟨x, rfl⟩; simpa [Real.norm_eq_abs] using abs_linearApprox_le_sum hφ θ x⟩⟩
  map_add' θ₁ θ₂ := by
    ext x; change linearApprox φ (θ₁ + θ₂) x = linearApprox φ θ₁ x + linearApprox φ θ₂ x
    simp [linearApprox_apply, inner_add_left]
  map_smul' r θ := by
    ext x; change linearApprox φ (r • θ) x = r * linearApprox φ θ x
    simp [linearApprox_apply, inner_smul_left]

@[simp]
theorem linearApproxLpInfty_apply {X : Type*} [MeasurableSpace X]
    {φ : Fin d → X → ℝ} (hφ : IsUnitBoundedBasis φ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    linearApproxLpInfty hφ θ x = linearApprox φ θ x := by rfl

/-- Case 1 (Linear MDP supremum-norm contraction): `optQBellmanFun` induces a `ContractingWith`
self-map on $\mathrm{span}(\Phi) \subseteq \ell^\infty(S \times U, \mathbb{R})$ for $0 \le \beta
< 1$. -/
theorem IsLinearMDP.exists_contractingWith_sup [Nonempty U] {φ : Fin d → S × U → ℝ}
    (hφ : IsUnitBoundedBasis φ) {γSel : EuclideanSpace ℝ (Fin d) → S → U}
    (hγ : IsGreedySelector φ γSel) {c : S → U → ℝ} {η : Kernel (S × U) S} [IsMarkovKernel η]
    (hLin : IsLinearMDP φ c η) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ T_lin : LinearMap.range (linearApproxLpInfty hφ) →
        LinearMap.range (linearApproxLpInfty hφ),
      (∀ f su, (T_lin f).1 su = optQBellmanFun c η β f.1 su) ∧
      ContractingWith ⟨β, hβ₀⟩ T_lin := by
  have hclosed : ∀ f : LinearMap.range (linearApproxLpInfty hφ),
      ∃ g : LinearMap.range (linearApproxLpInfty hφ),
        ∀ su, g.1 su = optQBellmanFun c η β f.1 su := by
    rintro ⟨_, θ, rfl⟩
    obtain ⟨θ', hθ', -⟩ := hLin.exists_optQBellmanFun_eq_linearApprox hφ hγ β θ
    exact ⟨⟨linearApproxLpInfty hφ θ', θ', rfl⟩, fun su ↦ by
      have hf : (linearApproxLpInfty hφ θ : S × U → ℝ) = linearApprox φ θ := rfl
      rw [linearApproxLpInfty_apply, hf, ← hθ']⟩
  choose T_lin hT_lin using hclosed
  refine ⟨T_lin, hT_lin, NNReal.coe_lt_coe.mp hβ₁, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  change ‖(T_lin f₁).1 - (T_lin f₂).1‖ ≤ β * ‖f₁.1 - f₂.1‖
  refine lp.norm_le_of_forall_le (mul_nonneg hβ₀ (norm_nonneg _)) fun su ↦ ?_
  obtain ⟨θ₁, hθ₁⟩ := f₁.2; obtain ⟨θ₂, hθ₂⟩ := f₂.2
  have hf₁ : (f₁.1 : S × U → ℝ) = linearApprox φ θ₁ := by rw [← hθ₁]; rfl
  have hf₂ : (f₂.1 : S × U → ℝ) = linearApprox φ θ₂ := by rw [← hθ₂]; rfl
  change |(T_lin f₁).1 su - (T_lin f₂).1 su| ≤ β * ‖f₁.1 - f₂.1‖
  rw [hT_lin f₁ su, hT_lin f₂ su, hf₁, hf₂]
  refine abs_optQBellmanFun_sub_le c η hβ₀ (bddBelow_range_linearApprox hφ θ₁)
    (bddBelow_range_linearApprox hφ θ₂)
    (fun _ ↦ Integrable.of_bound (measurable_greedyMin hφ hγ θ₁).aestronglyMeasurable _
      (Filter.Eventually.of_forall (abs_greedyMin_le hφ hγ θ₁)))
    (fun _ ↦ Integrable.of_bound (measurable_greedyMin hφ hγ θ₂).aestronglyMeasurable _
      (Filter.Eventually.of_forall (abs_greedyMin_le hφ hγ θ₂))) (fun su' ↦ ?_) su
  simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, hf₁, hf₂] using
    lp.norm_apply_le_norm (by norm_num : (∞ : ℝ≥0∞) ≠ 0) (f₁.1 - f₂.1) su'

end IntroAndRemark3

end Papers.arxiv_2601_00151
