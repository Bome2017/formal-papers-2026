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

public import Papers.arxiv_2601_00151.QLearningCovariance

/-!
# Discretization Contraction and Tabular Q-Learning Convergence (Section 3.2, Theorem 2)

Formalizes discretization indicator basis functions, diagonal Gram matrix, conditional-average
projection, $\ell^\infty$ contraction (`exists_contractingWith_discProj_sup`), and tabular
Q-learning definitions from Section 3.2 of `arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 3.2
  (`\label{disc_sec}`).

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Section 3.2: Discretization Contraction and Tabular Q-Learning (Theorem 2) -/

section DiscretizationAndTheorem2

private lemma integrable_bdd_of_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Measurable partition $\{A_i\}_{i=1}^M$ of a measurable space $X$. -/
def IsMeasurablePartition {X : Type*} [MeasurableSpace X] {M : ℕ} (A : Fin M → Set X) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ i, A i) = Set.univ

@[simp]
theorem isMeasurablePartition_iff {X : Type*} [MeasurableSpace X] {M : ℕ} {A : Fin M → Set X} :
    IsMeasurablePartition A ↔
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        (⋃ i, A i) = Set.univ := by rfl

/-- Partition indicator basis $\phi_{\mathrm{disc}}^i(s, u) := \mathbf{1}_{A_i}(s, u)$. -/
noncomputable def discBasis {S U : Type*} {M : ℕ} (A : Fin M → Set (S × U)) (i : Fin M)
    (su : S × U) : ℝ :=
  (A i).indicator (fun _ ↦ 1) su

@[simp]
theorem discBasis_apply {S U : Type*} {M : ℕ} (A : Fin M → Set (S × U)) (i : Fin M) (su : S × U) :
    discBasis A i su = (A i).indicator (fun _ ↦ 1) su := by rfl

theorem isUnitBoundedBasis_discBasis {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {M : ℕ} {A : Fin M → Set (S × U)} (hA : IsMeasurablePartition A) :
    IsUnitBoundedBasis (discBasis A) := by
  refine isUnitBoundedBasis_iff.mpr ⟨fun i ↦ measurable_const.indicator (hA.1 i), fun i su ↦ ?_⟩
  by_cases h : su ∈ A i <;> simp [discBasis_apply, h]

theorem featureGramMatrix_discBasis {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {M : ℕ} (π_SU : Measure (S × U)) {A : Fin M → Set (S × U)} (hA : IsMeasurablePartition A) :
    featureGramMatrix π_SU (discBasis A) = Matrix.diagonal fun i ↦ π_SU.real (A i) := by
  ext i j
  rw [featureGramMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    have hmul : (fun x ↦ discBasis A i x * discBasis A i x) = (A i).indicator 1 := by
      ext x; by_cases hx : x ∈ A i <;> simp [hx]
    simp_rw [hmul]
    simp [integral_indicator_one (hA.1 i)]
  · have hmul : (fun x ↦ discBasis A i x * discBasis A j x) = 0 := by
      ext x; by_cases hx : x ∈ A i
      · have hnx : x ∉ A j := fun hj ↦ (hA.2.1 hij).le_bot ⟨hx, hj⟩
        simp [hx, hnx]
      · simp [hx]
    simp_rw [hmul]
    simp [hij]

theorem inv_featureGramMatrix_discBasis {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {M : ℕ} (π_SU : Measure (S × U)) [IsFiniteMeasure π_SU] {A : Fin M → Set (S × U)}
    (hA : IsMeasurablePartition A) (hpos : ∀ i, 0 < π_SU (A i)) :
    (featureGramMatrix π_SU (discBasis A))⁻¹ = Matrix.diagonal fun i ↦ (π_SU.real (A i))⁻¹ := by
  rw [featureGramMatrix_discBasis π_SU hA]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hp : 0 < π_SU.real (A i) := ENNReal.toReal_pos (hpos i).ne' (measure_ne_top π_SU _)
    simp [mul_inv_cancel₀ hp.ne']
  · simp [hij]

theorem isBasisL2Independent_discBasis {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {M : ℕ} (π_SU : Measure (S × U)) [IsFiniteMeasure π_SU] {A : Fin M → Set (S × U)}
    (hA : IsMeasurablePartition A) (hpos : ∀ i, 0 < π_SU (A i)) :
    IsBasisL2Independent π_SU (discBasis A) := by
  rw [isBasisL2Independent_iff, featureGramMatrix_discBasis π_SU hA, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_diagonal]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  exact (ENNReal.toReal_pos (hpos i).ne' (measure_ne_top π_SU _)).ne'

/-- Conditional-average projection onto piecewise-constant functions on partition `{A i}`:
$(\Pi_{\mathrm{disc}} f)(s, u) = \sum_i \frac{\int_{A_i} f\,d\pi_{SU}}{\pi_{SU}(A_i)}\,
\mathbf{1}_{A_i}(s, u)$. -/
noncomputable def discProjFun {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {M : ℕ}
    (π_SU : Measure (S × U)) (A : Fin M → Set (S × U)) (f : S × U → ℝ) (su : S × U) : ℝ :=
  ∑ i : Fin M, ((∫ x in A i, f x ∂π_SU) / π_SU.real (A i)) * discBasis A i su

theorem discProjFun_apply_of_mem {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {M : ℕ}
    (π_SU : Measure (S × U)) {A : Fin M → Set (S × U)} (hA : IsMeasurablePartition A)
    (f : S × U → ℝ) {i : Fin M} {su : S × U} (hsu : su ∈ A i) :
    discProjFun π_SU A f su = (∫ x in A i, f x ∂π_SU) / π_SU.real (A i) := by
  rw [discProjFun, Finset.sum_eq_single i]
  · simp [hsu]
  · intro j _ hji
    have hnj : su ∉ A j := fun hj ↦ (hA.2.1 hji.symm).le_bot ⟨hsu, hj⟩
    simp [hnj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem featureProj_discBasis_eq {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {M : ℕ}
    (π_SU : Measure (S × U)) [IsFiniteMeasure π_SU] {A : Fin M → Set (S × U)}
    (hA : IsMeasurablePartition A) {f : S × U → ℝ} (hf : MemLp f 2 π_SU) :
    featureProj π_SU (isUnitBoundedBasis_discBasis hA) (hf.toLp f) =
      featureToLp π_SU (isUnitBoundedBasis_discBasis hA)
        (WithLp.toLp 2 fun i ↦ (∫ x in A i, f x ∂π_SU) / π_SU.real (A i)) := by
  let hdisc := isUnitBoundedBasis_discBasis hA
  let θ : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 fun i ↦ (∫ x in A i, f x ∂π_SU) / π_SU.real (A i)
  rw [featureProj_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (by rw [featureSubspace_def]; exact ⟨θ, rfl⟩) fun w hw ↦ ?_
  rw [featureSubspace_def] at hw
  obtain ⟨η, rfl⟩ := hw
  rw [L2.inner_def]
  have hf_int : Integrable f π_SU := hf.integrable one_le_two
  have hθ_ae : (featureToLp π_SU hdisc θ : S × U → ℝ) =ᵐ[π_SU] linearApprox (discBasis A) θ := by
    rw [featureToLp_apply]; exact (memLp_two_linearApprox hdisc θ).coeFn_toLp
  have hη_ae : (featureToLp π_SU hdisc η : S × U → ℝ) =ᵐ[π_SU] linearApprox (discBasis A) η := by
    rw [featureToLp_apply]; exact (memLp_two_linearApprox hdisc η).coeFn_toLp
  have hsub_ae := (Lp.coeFn_sub (hf.toLp f) (featureToLp π_SU hdisc θ)).mono fun x hx ↦ hx
  have hlin_eq : (fun x ↦ ⟪((hf.toLp f - featureToLp π_SU hdisc θ : Lp ℝ 2 π_SU) x),
      (featureToLp π_SU hdisc η : Lp ℝ 2 π_SU) x⟫) =ᵐ[π_SU]
      fun x ↦ ∑ i : Fin M, η.ofLp i * ((f x - θ.ofLp i) * discBasis A i x) := by
    filter_upwards [hf.coeFn_toLp, hθ_ae, hη_ae, hsub_ae] with x hfx hθx hηx hsubx
    rw [real_inner_comm, RCLike.inner_apply, starRingEnd_apply, star_trivial, hsubx]
    change (((hf.toLp f : Lp ℝ 2 π_SU) : S × U → ℝ) x -
      ((featureToLp π_SU hdisc θ : Lp ℝ 2 π_SU) : S × U → ℝ) x) *
      ((featureToLp π_SU hdisc η : Lp ℝ 2 π_SU) : S × U → ℝ) x = _
    rw [hfx, hθx, hηx]
    rw [mul_comm]
    simp only [linearApprox_eq_sum]
    have hpt : (∑ i : Fin M, η.ofLp i * discBasis A i x) *
        (∑ i : Fin M, θ.ofLp i * discBasis A i x) =
        ∑ i : Fin M, η.ofLp i * (θ.ofLp i * discBasis A i x) := by
      have hx_mem : ∃ i, x ∈ A i := Set.mem_iUnion.mp (hA.2.2.symm ▸ Set.mem_univ x)
      obtain ⟨i₀, hi₀⟩ := hx_mem
      rw [Finset.sum_eq_single i₀ _ fun hi ↦ False.elim (hi (Finset.mem_univ i₀)),
        Finset.sum_eq_single i₀ _ fun hi ↦ False.elim (hi (Finset.mem_univ i₀)),
        Finset.sum_eq_single i₀ _ fun hi ↦ False.elim (hi (Finset.mem_univ i₀))]
      · simp [hi₀]
      all_goals
        intro j _ hji
        have hnj : x ∉ A j := fun hj ↦ (hA.2.1 hji.symm).le_bot ⟨hi₀, hj⟩
        simp [hnj]
    have hηf : (∑ i : Fin M, η.ofLp i * discBasis A i x) * f x =
        ∑ i : Fin M, η.ofLp i * (f x * discBasis A i x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mul_sub, hηf, hpt, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [integral_congr_ae hlin_eq]
  have hterm_eq : ∀ i : Fin M, (fun x ↦ (f x - θ.ofLp i) * discBasis A i x) =
      (A i).indicator (fun x ↦ f x - θ.ofLp i) := fun i ↦ by
    ext x; by_cases hx : x ∈ A i <;> simp [hx]
  have hint_term : ∀ i : Fin M,
      Integrable (fun x ↦ η.ofLp i * ((f x - θ.ofLp i) * discBasis A i x)) π_SU := fun i ↦ by
    change Integrable (fun x ↦ η.ofLp i * ((fun x ↦ (f x - θ.ofLp i) * discBasis A i x) x)) π_SU
    rw [hterm_eq i]
    exact ((hf_int.sub (integrable_const _)).indicator (hA.1 i)).const_mul _
  rw [integral_finset_sum_fun Finset.univ fun i _ ↦ hint_term i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul]
  have hmul_eq : (fun x ↦ (f x - θ.ofLp i) * discBasis A i x) =
      (A i).indicator (fun x ↦ f x - θ.ofLp i) := hterm_eq i
  rw [hmul_eq]
  rw [integral_indicator (hA.1 i),
    integral_sub hf_int.integrableOn (integrable_const _).integrableOn, setIntegral_const,
    smul_eq_mul]
  by_cases hμ : π_SU.real (A i) = 0
  · have hzero : π_SU (A i) = 0 := by
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top π_SU _] using hμ
    have hf0 : ∫ x in A i, f x ∂π_SU = 0 := by simp [Measure.restrict_eq_zero.mpr hzero]
    simp [hμ, hf0]
  · have hθi : θ.ofLp i = (∫ x in A i, f x ∂π_SU) / π_SU.real (A i) := rfl
    rw [hθi, mul_comm (π_SU.real (A i)) _, div_mul_cancel₀ _ hμ, sub_self, mul_zero]

theorem abs_discProjFun_le {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {M : ℕ}
    (π_SU : Measure (S × U)) [IsFiniteMeasure π_SU] {A : Fin M → Set (S × U)}
    (hA : IsMeasurablePartition A) {f : S × U → ℝ} (_hf : Integrable f π_SU)
    {M_f : ℝ} (hM₀ : 0 ≤ M_f) (hbdd : ∀ su, |f su| ≤ M_f) (su : S × U) :
    |discProjFun π_SU A f su| ≤ M_f := by
  have hx : ∃ i, su ∈ A i := Set.mem_iUnion.mp (hA.2.2.symm ▸ Set.mem_univ su)
  obtain ⟨i, hi⟩ := hx
  rw [discProjFun_apply_of_mem π_SU hA f hi]
  by_cases hμ : π_SU.real (A i) = 0
  · simp [hμ, hM₀]
  · have hμ_pos : 0 < π_SU.real (A i) := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
    rw [abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
    have hn := norm_setIntegral_le_of_norm_le_const (measure_lt_top π_SU (A i))
      (fun x _ ↦ show ‖f x‖ ≤ M_f by simpa [Real.norm_eq_abs] using hbdd x)
    simpa [Real.norm_eq_abs] using hn

theorem abs_discProjFun_optQBellmanFun_sub_le {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [Nonempty U] {M : ℕ} (π_SU : Measure (S × U)) [IsFiniteMeasure π_SU]
    {A : Fin M → Set (S × U)} (hA : IsMeasurablePartition A) (c : S → U → ℝ)
    (η : Kernel (S × U) S) [IsMarkovKernel η] {β : ℝ} (hβ₀ : 0 ≤ β) {g₁ g₂ : S × U → ℝ}
    (hbdd₁ : ∀ s₁ : S, BddBelow (Set.range fun v : U ↦ g₁ (s₁, v)))
    (hbdd₂ : ∀ s₁ : S, BddBelow (Set.range fun v : U ↦ g₂ (s₁, v)))
    (hint₁ : ∀ su, Integrable (fun s₁ ↦ sInf (Set.range fun v : U ↦ g₁ (s₁, v))) (η su))
    (hint₂ : ∀ su, Integrable (fun s₁ ↦ sInf (Set.range fun v : U ↦ g₂ (s₁, v))) (η su))
    (hT₁ : Integrable (optQBellmanFun c η β g₁) π_SU)
    (hT₂ : Integrable (optQBellmanFun c η β g₂) π_SU)
    {M_g : ℝ} (hM₀ : 0 ≤ M_g) (hdiff : ∀ su, |g₁ su - g₂ su| ≤ M_g) (su : S × U) :
    |discProjFun π_SU A (optQBellmanFun c η β g₁) su -
        discProjFun π_SU A (optQBellmanFun c η β g₂) su| ≤ β * M_g := by
  have hx : ∃ i, su ∈ A i := Set.mem_iUnion.mp (hA.2.2.symm ▸ Set.mem_univ su)
  obtain ⟨i, hi⟩ := hx
  rw [discProjFun_apply_of_mem π_SU hA _ hi, discProjFun_apply_of_mem π_SU hA _ hi,
    ← sub_div, ← integral_sub hT₁.integrableOn hT₂.integrableOn]
  by_cases hμ : π_SU.real (A i) = 0
  · simp [hμ, mul_nonneg hβ₀ hM₀]
  · have hμ_pos : 0 < π_SU.real (A i) := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
    rw [abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
    have hn := norm_setIntegral_le_of_norm_le_const (measure_lt_top π_SU (A i))
      (fun x _ ↦ show ‖optQBellmanFun c η β g₁ x - optQBellmanFun c η β g₂ x‖ ≤ β * M_g by
        simpa [Real.norm_eq_abs] using
          abs_optQBellmanFun_sub_le c η hβ₀ hbdd₁ hbdd₂ hint₁ hint₂ hdiff x)
    simpa [Real.norm_eq_abs] using hn

/-- Rectangular discretization partition $\{B_i^s \times B_j^u\}$ of $S \times U$. -/
def IsRectMeasurablePartition {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {M_s M_u : ℕ} (Bs : Fin M_s → Set S) (Bu : Fin M_u → Set U) : Prop :=
  IsMeasurablePartition Bs ∧ IsMeasurablePartition Bu

/-- Product bin $A_{(i, j)} := B_i^s \times B_j^u$ indexed by `Fin (M_s * M_u)` via
`finProdFinEquiv`. -/
def rectBin {S U : Type*} {M_s M_u : ℕ} (Bs : Fin M_s → Set S) (Bu : Fin M_u → Set U)
    (k : Fin (M_s * M_u)) : Set (S × U) :=
  let ij := finProdFinEquiv.symm k
  Bs ij.1 ×ˢ Bu ij.2

theorem isMeasurablePartition_rectBin {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {M_s M_u : ℕ} {Bs : Fin M_s → Set S} {Bu : Fin M_u → Set U}
    (hRect : IsRectMeasurablePartition Bs Bu) :
    IsMeasurablePartition (rectBin Bs Bu) := by
  refine ⟨fun k ↦ (hRect.1.1 _).prod (hRect.2.1 _), ?_, ?_⟩
  · intro k₁ k₂ hk
    rw [Set.disjoint_iff]
    intro su hmem
    rcases hmem with ⟨hmem₁, hmem₂⟩
    have hs₁ : su.1 ∈ Bs (finProdFinEquiv.symm k₁).1 := hmem₁.1
    have hu₁ : su.2 ∈ Bu (finProdFinEquiv.symm k₁).2 := hmem₁.2
    have hs₂ : su.1 ∈ Bs (finProdFinEquiv.symm k₂).1 := hmem₂.1
    have hu₂ : su.2 ∈ Bu (finProdFinEquiv.symm k₂).2 := hmem₂.2
    have hne : finProdFinEquiv.symm k₁ ≠ finProdFinEquiv.symm k₂ :=
      fun h ↦ hk (finProdFinEquiv.symm.injective h)
    rcases ne_or_eq (finProdFinEquiv.symm k₁).1 (finProdFinEquiv.symm k₂).1 with hs | hs
    · exact (hRect.1.2.1 hs).le_bot ⟨hs₁, hs₂⟩
    · have hu : (finProdFinEquiv.symm k₁).2 ≠ (finProdFinEquiv.symm k₂).2 :=
        fun h2 ↦ hne (Prod.ext hs h2)
      exact (hRect.2.2.1 hu).le_bot ⟨hu₁, hu₂⟩
  · ext ⟨s, u⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hRect.1.2.2.symm ▸ Set.mem_univ s)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hRect.2.2.2.symm ▸ Set.mem_univ u)
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    simp [rectBin, hi, hj]

/-- On rectangular discretization bins $A_{(i,j)} = B_i^s \times B_j^u$ where each $B_j^u$ is
nonempty, $\Pi_{\mathrm{disc}} \circ T$ preserves the finite-dimensional piecewise-constant
subspace in $\ell^\infty(S \times U, \mathbb{R})$ and is `ContractingWith ⟨β, hβ₀⟩`. -/
theorem exists_contractingWith_discProj_sup {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    [Nonempty U] {M_s M_u : ℕ} (π_SU : Measure (S × U)) [IsFiniteMeasure π_SU]
    {Bs : Fin M_s → Set S} {Bu : Fin M_u → Set U} (hRect : IsRectMeasurablePartition Bs Bu)
    (hBu_ne : ∀ j : Fin M_u, (Bu j).Nonempty) (c : S → U → ℝ)
    (hc_meas : Measurable (Function.uncurry c)) {M_c : ℝ}
    (hMc : ∀ su : S × U, |c su.1 su.2| ≤ M_c) (η : Kernel (S × U) S) [IsMarkovKernel η]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ T_disc : LinearMap.range (linearApproxLpInfty
          (isUnitBoundedBasis_discBasis (isMeasurablePartition_rectBin hRect))) →
        LinearMap.range (linearApproxLpInfty
          (isUnitBoundedBasis_discBasis (isMeasurablePartition_rectBin hRect))),
      (∀ f su, (T_disc f).1 su =
        discProjFun π_SU (rectBin Bs Bu) (optQBellmanFun c η β f.1) su) ∧
      ContractingWith ⟨β, hβ₀⟩ T_disc := by
  let A := rectBin Bs Bu
  have hA := isMeasurablePartition_rectBin hRect
  let hdisc := isUnitBoundedBasis_discBasis hA
  have hBu_pick : ∀ j : Fin M_u, ∃ u_j : U, u_j ∈ Bu j := fun j ↦ hBu_ne j
  choose uPick huPick using hBu_pick
  have hpiece_val : ∀ (θ : EuclideanSpace ℝ (Fin (M_s * M_u))) (s : S) (v : U),
      ∃ i : Fin M_s, ∃ j : Fin M_u, s ∈ Bs i ∧ v ∈ Bu j ∧
        linearApprox (discBasis A) θ (s, v) = θ.ofLp (finProdFinEquiv (i, j)) := by
    intro θ s v
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hRect.1.2.2.symm ▸ Set.mem_univ s)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hRect.2.2.2.symm ▸ Set.mem_univ v)
    refine ⟨i, j, hi, hj, ?_⟩
    rw [linearApprox_eq_sum, Finset.sum_eq_single (finProdFinEquiv (i, j))]
    · simp [A, rectBin, hi, hj]
    · intro k _ hk
      have hnk : (s, v) ∉ A k := fun hmem ↦ by
        rcases hmem with ⟨hs', hv'⟩
        have h1 : (finProdFinEquiv.symm k).1 = i := by
          by_contra hne; exact (hRect.1.2.1 hne).le_bot ⟨hs', hi⟩
        have h2 : (finProdFinEquiv.symm k).2 = j := by
          by_contra hne; exact (hRect.2.2.1 hne).le_bot ⟨hv', hj⟩
        exact hk (by
          have hp : finProdFinEquiv.symm k = (i, j) := Prod.ext h1 h2
          exact (finProdFinEquiv.apply_symm_apply k).symm.trans (congrArg finProdFinEquiv hp))
      simp [hnk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hm_u : 0 < M_u := by
    obtain ⟨j, _⟩ := Set.mem_iUnion.mp (hRect.2.2.2.symm ▸ Set.mem_univ (Classical.arbitrary U))
    exact Fin.pos j
  let : Nonempty (Fin M_u) := ⟨⟨0, hm_u⟩⟩
  have hinf_eq : ∀ (θ : EuclideanSpace ℝ (Fin (M_s * M_u))) (s : S),
      sInf (Set.range fun v : U ↦ linearApprox (discBasis A) θ (s, v)) =
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin M_u ↦
          linearApprox (discBasis A) θ (s, uPick j) := by
    intro θ s
    have hbdd := bddBelow_range_linearApprox hdisc θ s
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
    · refine (Finset.le_inf'_iff _ _).mpr fun j _ ↦ ?_
      exact csInf_le hbdd ⟨uPick j, rfl⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨i, j, hi, _, hv⟩ := hpiece_val θ s v
      obtain ⟨i', j', hi', hu', hpu⟩ := hpiece_val θ s (uPick j)
      have hii : i' = i := by by_contra hne; exact (hRect.1.2.1 hne).le_bot ⟨hi', hi⟩
      have hjj : j' = j := by by_contra hne; exact (hRect.2.2.1 hne).le_bot ⟨hu', huPick j⟩
      change (Finset.univ.inf' Finset.univ_nonempty fun k : Fin M_u ↦
        linearApprox (discBasis A) θ (s, uPick k)) ≤ linearApprox (discBasis A) θ (s, v)
      have hpu' : linearApprox (discBasis A) θ (s, uPick j) = θ.ofLp (finProdFinEquiv (i, j)) :=
        hpu.trans (by rw [hii, hjj])
      rw [hv, ← hpu']
      exact Finset.inf'_le (fun k : Fin M_u ↦ linearApprox (discBasis A) θ (s, uPick k))
        (Finset.mem_univ j)
  have hbdd_lin : ∀ (θ : EuclideanSpace ℝ (Fin (M_s * M_u))) (s₁ : S),
      BddBelow (Set.range fun v : U ↦ linearApprox (discBasis A) θ (s₁, v)) :=
    fun θ s₁ ↦ bddBelow_range_linearApprox hdisc θ s₁
  have hmeas_inf : ∀ θ : EuclideanSpace ℝ (Fin (M_s * M_u)),
      Measurable fun s₁ ↦ sInf (Set.range fun v : U ↦ linearApprox (discBasis A) θ (s₁, v)) := by
    intro θ; simp_rw [hinf_eq θ]
    have hmeas_fin : ∀ j : Fin M_u,
        Measurable fun s₁ ↦ linearApprox (discBasis A) θ (s₁, uPick j) := fun j ↦ by
      have hEq : (fun s₁ ↦ linearApprox (discBasis A) θ (s₁, uPick j)) =
          fun s₁ ↦ ∑ k : Fin (M_s * M_u), θ.ofLp k * discBasis A k (s₁, uPick j) :=
        funext fun s₁ ↦ linearApprox_eq_sum _ _ _
      rw [hEq]
      exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
        (((isUnitBoundedBasis_iff.mp hdisc).1 k).comp (measurable_id.prodMk measurable_const))
    classical
    let P_set : Finset (Fin M_u) → Prop := fun S_u ↦
      ∀ hne : S_u.Nonempty, Measurable fun s₁ ↦ S_u.inf' hne fun j ↦
        linearApprox (discBasis A) θ (s₁, uPick j)
    have hP : P_set Finset.univ := by
      refine Finset.induction_on Finset.univ
        (fun hne ↦ False.elim (Finset.not_nonempty_empty hne)) ?_
      intro a s ha ih hne
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using hmeas_fin a
      · have hEq : (fun s₁ ↦ (insert a s).inf' hne
            (fun j ↦ linearApprox (discBasis A) θ (s₁, uPick j))) =
            fun s₁ ↦ min (linearApprox (discBasis A) θ (s₁, uPick a))
              (s.inf' hs fun j ↦ linearApprox (discBasis A) θ (s₁, uPick j)) :=
          funext fun s₁ ↦ Finset.inf'_insert hs (fun j ↦ linearApprox (discBasis A) θ (s₁, uPick j))
        rw [hEq]; exact (hmeas_fin a).min (ih hs)
    exact hP Finset.univ_nonempty
  have hint_inf : ∀ (θ : EuclideanSpace ℝ (Fin (M_s * M_u))) (su : S × U),
      Integrable (fun s₁ ↦ sInf (Set.range fun v : U ↦
        linearApprox (discBasis A) θ (s₁, v))) (η su) := fun θ su ↦
    integrable_bdd_of_measurable (hmeas_inf θ) fun s₁ ↦ abs_le.mpr
      ⟨le_csInf (Set.range_nonempty _) fun _ ⟨v, hv⟩ ↦
        hv ▸ (abs_le.mp (abs_linearApprox_le_sum hdisc θ (s₁, v))).1,
      (csInf_le (hbdd_lin θ s₁) (Set.mem_range_self (Classical.arbitrary U))).trans
        (abs_le.mp (abs_linearApprox_le_sum hdisc θ (s₁, Classical.arbitrary U))).2⟩
  have hT_int : ∀ θ : EuclideanSpace ℝ (Fin (M_s * M_u)),
      Integrable (optQBellmanFun c η β (linearApprox (discBasis A) θ)) π_SU := by
    intro θ
    have hV_sm : StronglyMeasurable fun s₁ ↦ sInf (Set.range fun v : U ↦
        linearApprox (discBasis A) θ (s₁, v)) := (hmeas_inf θ).stronglyMeasurable
    have hc_int : Integrable (fun su : S × U ↦ c su.1 su.2) π_SU :=
      integrable_bdd_of_measurable hc_meas hMc
    have hK_int : Integrable (fun su : S × U ↦ β * ∫ s₁, sInf (Set.range fun v : U ↦
        linearApprox (discBasis A) θ (s₁, v)) ∂(η su)) π_SU := by
      refine integrable_bdd_of_measurable (measurable_const.mul hV_sm.integral_kernel.measurable)
        (C := |β| * ∑ i : Fin (M_s * M_u), |θ.ofLp i|) fun su ↦ ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
      have hnorm := norm_integral_le_integral_norm (μ := η su)
        fun s₁ ↦ sInf (Set.range fun v : U ↦ linearApprox (discBasis A) θ (s₁, v))
      simp only [Real.norm_eq_abs] at hnorm
      exact hnorm.trans ((integral_mono (hint_inf θ su).norm (integrable_const _) fun s₁ ↦
        abs_le.mpr ⟨le_csInf (Set.range_nonempty _) fun _ ⟨v, hv⟩ ↦
          hv ▸ (abs_le.mp (abs_linearApprox_le_sum hdisc θ (s₁, v))).1,
        (csInf_le (hbdd_lin θ s₁) (Set.mem_range_self (Classical.arbitrary U))).trans
          (abs_le.mp (abs_linearApprox_le_sum hdisc θ (s₁, Classical.arbitrary U))).2⟩).trans_eq
        (by simp))
    rw [optQBellmanFun_def]
    exact hc_int.add hK_int
  have hclosed : ∀ f : LinearMap.range (linearApproxLpInfty hdisc),
      ∃ g : LinearMap.range (linearApproxLpInfty hdisc),
        ∀ su, g.1 su = discProjFun π_SU A (optQBellmanFun c η β f.1) su := by
    rintro ⟨_, θ, rfl⟩
    let θ' : EuclideanSpace ℝ (Fin (M_s * M_u)) :=
      WithLp.toLp 2 fun k ↦
        (∫ x in A k, optQBellmanFun c η β (linearApprox (discBasis A) θ) x ∂π_SU) /
          π_SU.real (A k)
    refine ⟨⟨linearApproxLpInfty hdisc θ', θ', rfl⟩, fun su ↦ ?_⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hA.2.2.symm ▸ Set.mem_univ su)
    have hf : (linearApproxLpInfty hdisc θ : S × U → ℝ) = linearApprox (discBasis A) θ :=
      funext (linearApproxLpInfty_apply hdisc θ)
    rw [linearApproxLpInfty_apply, linearApprox_eq_sum, Finset.sum_eq_single k]
    · rw [discProjFun_apply_of_mem π_SU hA _ hk, hf]
      have hkA : su ∈ rectBin Bs Bu k := hk
      rw [discBasis_apply, Set.indicator_of_mem hkA, mul_one]
    · intro k' _ hne
      have hnk : su ∉ rectBin Bs Bu k' := fun hk' ↦ (hA.2.1 hne.symm).le_bot ⟨hk, hk'⟩
      rw [discBasis_apply, Set.indicator_of_notMem hnk, mul_zero]
    · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k))
  choose T_disc hT_disc using hclosed
  refine ⟨T_disc, hT_disc, NNReal.coe_lt_coe.mp hβ₁, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  change ‖(T_disc f₁).1 - (T_disc f₂).1‖ ≤ β * ‖f₁.1 - f₂.1‖
  refine lp.norm_le_of_forall_le (mul_nonneg hβ₀ (norm_nonneg _)) fun su ↦ ?_
  obtain ⟨θ₁, hθ₁⟩ := f₁.2; obtain ⟨θ₂, hθ₂⟩ := f₂.2
  have hf₁ : (f₁.1 : S × U → ℝ) = linearApprox (discBasis A) θ₁ := by
    rw [← hθ₁]; exact funext (linearApproxLpInfty_apply hdisc θ₁)
  have hf₂ : (f₂.1 : S × U → ℝ) = linearApprox (discBasis A) θ₂ := by
    rw [← hθ₂]; exact funext (linearApproxLpInfty_apply hdisc θ₂)
  change |(T_disc f₁).1 su - (T_disc f₂).1 su| ≤ β * ‖f₁.1 - f₂.1‖
  rw [hT_disc f₁ su, hT_disc f₂ su, hf₁, hf₂]
  refine abs_discProjFun_optQBellmanFun_sub_le π_SU hA c η hβ₀ (hbdd_lin θ₁) (hbdd_lin θ₂)
    (hint_inf θ₁) (hint_inf θ₂) (hT_int θ₁) (hT_int θ₂) (norm_nonneg _) (fun su' ↦ ?_) su
  simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, hf₁, hf₂] using
    lp.norm_apply_le_norm (by norm_num : (∞ : ℝ≥0∞) ≠ 0) (f₁.1 - f₂.1) su'

/-! #### Theorem 2: Pathwise Almost-Sure Convergence of Discretized Tabular Q-Learning -/

/-- Visit-count learning rate
$\alpha_t(s^i, u^j) := \mathbf{1}_{\{(\hat{S}_t, \hat{U}_t) = (s^i, u^j)\}} \cdot
\bigl(1 + \sum_{k=0}^t \mathbf{1}_{\{(\hat{S}_k, \hat{U}_k) = (s^i, u^j)\}}\bigr)^{-1}$. -/
noncomputable def visitStepSize {Ω S_hat U_hat : Type*} [DecidableEq S_hat] [DecidableEq U_hat]
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (t : ℕ) (xu : S_hat × U_hat) (ω : Ω) : ℝ :=
  if (sHat t ω, uHat t ω) = xu then
    (1 + ∑ k ∈ Finset.range (t + 1), if (sHat k ω, uHat k ω) = xu then (1 : ℝ) else 0)⁻¹
  else 0

theorem visitStepSize_def {Ω S_hat U_hat : Type*} [DecidableEq S_hat] [DecidableEq U_hat]
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (t : ℕ) (xu : S_hat × U_hat) (ω : Ω) :
    visitStepSize sHat uHat t xu ω = if (sHat t ω, uHat t ω) = xu then
      (1 + ∑ k ∈ Finset.range (t + 1), if (sHat k ω, uHat k ω) = xu then (1 : ℝ) else 0)⁻¹
    else 0 := by rfl

/-- Tabular Q-learning iteration on discretized state-action spaces $\hat{S} \times \hat{U}$:
$Q_{t+1}(s^i, u^j) = Q_t(s^i, u^j) - \alpha_t(s^i, u^j)[Q_t(\hat{S}_t, \hat{U}_t) - C_t - \beta
\min_v Q_t(\hat{S}_{t+1}, v)]$. -/
noncomputable def tabularQIter {Ω S_hat U_hat : Type*} [Fintype U_hat] [Nonempty U_hat]
    (αRate : ℕ → S_hat × U_hat → Ω → ℝ) (β : ℝ) (Q₀ : Ω → S_hat → U_hat → ℝ)
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (cProc : ℕ → Ω → ℝ) :
    ℕ → Ω → S_hat → U_hat → ℝ
  | 0 => Q₀
  | t + 1 => fun ω s_i u_j ↦
      let Q := tabularQIter αRate β Q₀ sHat uHat cProc t ω
      let Vnext := Finset.univ.inf' Finset.univ_nonempty fun v ↦ Q (sHat (t + 1) ω) v
      Q s_i u_j - αRate t (s_i, u_j) ω * (Q (sHat t ω) (uHat t ω) - cProc t ω - β * Vnext)

@[simp]
theorem tabularQIter_zero {Ω S_hat U_hat : Type*} [Fintype U_hat] [Nonempty U_hat]
    (αRate : ℕ → S_hat × U_hat → Ω → ℝ) (β : ℝ) (Q₀ : Ω → S_hat → U_hat → ℝ)
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (cProc : ℕ → Ω → ℝ) :
    tabularQIter αRate β Q₀ sHat uHat cProc 0 = Q₀ := by rfl

@[simp]
theorem tabularQIter_succ {Ω S_hat U_hat : Type*} [Fintype U_hat] [Nonempty U_hat]
    (αRate : ℕ → S_hat × U_hat → Ω → ℝ) (β : ℝ) (Q₀ : Ω → S_hat → U_hat → ℝ)
    (sHat : ℕ → Ω → S_hat) (uHat : ℕ → Ω → U_hat) (cProc : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (s_i : S_hat) (u_j : U_hat) :
    tabularQIter αRate β Q₀ sHat uHat cProc (t + 1) ω s_i u_j =
      let Q := tabularQIter αRate β Q₀ sHat uHat cProc t ω
      let Vnext := Finset.univ.inf' Finset.univ_nonempty fun v ↦ Q (sHat (t + 1) ω) v
      Q s_i u_j - αRate t (s_i, u_j) ω * (Q (sHat t ω) (uHat t ω) - cProc t ω - β * Vnext) := by rfl

/-- Coordinate swap mapping $(s_1, s, u, c) \mapsto (s_1, s, c, u)$ aligning the order in Theorem 2
with `statStageCost` and `statTransKernel` from `MDPDefs.lean`. -/
def discJointSwap {S_hat U_hat : Type*} (z : S_hat × S_hat × U_hat × ℝ) :
    S_hat × S_hat × ℝ × U_hat :=
  (z.1, z.2.1, z.2.2.2, z.2.2.1)

@[simp]
theorem discJointSwap_apply {S_hat U_hat : Type*} (z : S_hat × S_hat × U_hat × ℝ) :
    discJointSwap z = (z.1, z.2.1, z.2.2.2, z.2.2.1) := by rfl

end DiscretizationAndTheorem2

end Papers.arxiv_2601_00151
