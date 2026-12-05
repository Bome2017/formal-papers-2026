module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Reiter Sørensen, Heidi Søgaard
   Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted, "Bounds on the Posterior-to-Prior
   Ratios for Inclusion Belief under Bounded Differential Privacy", arXiv:2608.30473,
   https://arxiv.org/abs/2608.30473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanismExt
public import Mathlib.Probability.Moments.CovarianceBilin
public import Papers.arxiv_2608_30473.Defs
public import Papers.arxiv_2608_30473.InclusionBelief
public import Papers.arxiv_2608_30473.ProbabilisticDP
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# The Risk of Failing the Ratio Bounds under the Gaussian Mechanism

Formalization of Section 5 (`failingRisk.tex`, `\label{sec:failurerate}`) of Sørensen,
Christensen, Jørgensen, and Bøgsted (`arXiv:2608.30473`) under standard Lean axioms:

- Disjoint telescoping union decomposition and additive measure identity
  (`\label{eq:disjointFamily}`): `iUnion_eq_iUnion_diff_lt`,
  `pairwise_disjoint_diff_iUnion_lt`, and `measureReal_iUnion_eq_sum_inter_compl`.
- Cardinality of the complement slice $X(I_i^c \cap \mathcal{A})$
  (`card_compl_inclusion_aux_datasets`, `card_image_compl_inclusionEvent_inter_auxEvent_le`).
- Directional projections, expectations, variances, standardized normal projections, and
  threshold splitting (`\label{eq:simplifiedExpression}`): `gaussMidpoint`, `gaussDiff`,
  `gaussDist`, `gaussUnitDir`, `gaussProjW`, `gaussStdN`, `gaussLowerThreshold`,
  `gaussUpperThreshold`, `integral_gaussProjW`, `variance_gaussProjW`, `integral_gaussStdN`,
  `variance_gaussStdN`, and `law_gaussianBadRegion_inter_compl_eq_simplified`.
- Covariances, positive-semidefinite Gram matrices $\Sigma_i^{(1)}, \Sigma_i^{(2)}$, joint
  zero-mean multivariate Gaussian pushforwards, box-tail CDF `mvnBoxTailCDF`, and exact
  closed-form union bad-region probability (`\label{eq:exactGaussianFormula}`):
  `covariance_gaussStdN`, `covariance_gaussProjW`, `gaussCovMatrix1`, `gaussCovMatrix2`,
  `posSemidef_gaussCovMatrix1`, `posSemidef_gaussCovMatrix2`,
  `map_gaussStdN_prefix_eq_multivariateGaussian1`,
  `map_gaussStdN_signed_prefix_eq_multivariateGaussian2`, `mvnBoxTailCDF_eq_lt`,
  `law_iUnion_gaussianBadRegion_eq_sum_mvnBoxTailCDF`,
  `law_iUnion_minimalBadRegion_eq_sum_mvnBoxTailCDF`, and unfiltered generalizations.

## Cardinality Note

In `failingRisk.tex` (L5, `arXiv:2608.30473v1`), the prose states that $X(I_i^c \cap \mathcal{A})$
contains $p := n - m + 1$ elements. Because $x^- \subseteq \mathrm{Fin}\, n$ has $|x^-| = m - 1$
and $i \notin x^-$, datasets $x' \in 2^P|_m$ satisfying $x^- \subseteq x'$ and $i \notin x'$ have
the form $x^- \cup \{j\}$ for $j \in P \setminus (x^- \cup \{i\})$, of which there are $n - m$
possible datasets (`card_compl_inclusion_aux_datasets`), so $|X(I_i^c \cap \mathcal{A})| \le
n - m$ with equality under a full-support prior. All union and multivariate Gaussian formulas in
Section 5 (`\eqref{eq:disjointFamily}`, `\eqref{eq:simplifiedExpression}`,
`\eqref{eq:exactGaussianFormula}`) hold verbatim for any enumeration size $p \in \mathbb{N}$
(including $p = |X(I_i^c \cap \mathcal{A})|$).
-/

public section

namespace Papers.arxiv_2608_30473

open MeasureTheory ProbabilityTheory
open scoped Function NNReal ENNReal RealInnerProductSpace Matrix

/-! ## 1. Disjoint Telescoping Union Formula and Complement-Slice Cardinality
(`\label{eq:disjointFamily}`) -/

section DisjointTelescopingUnion

/-- Finite union decomposed as a telescoping union of relative complements
$\bigcup_{k} B_k = \bigcup_{k} \bigl(B_k \setminus \bigcup_{j < k} B_j\bigr)$. -/
theorem iUnion_eq_iUnion_diff_lt {T : Type*} (p : ℕ) (B : Fin p → Set T) :
    (⋃ k : Fin p, B k) = ⋃ k : Fin p, (B k \ ⋃ j ∈ {j : Fin p | j < k}, B j) := by
  classical
  ext y
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩⟩
  have hex : ∃ r : ℕ, ∃ hr : r < p, y ∈ B ⟨r, hr⟩ := ⟨k.1, k.2, hk⟩
  let r₀ := Nat.find hex
  obtain ⟨hr₀, hy₀⟩ := Nat.find_spec hex
  refine ⟨⟨r₀, hr₀⟩, hy₀, fun ⟨j, ⟨hj_lt, hj_mem⟩⟩ ↦ ?_⟩
  exact Nat.find_min hex hj_lt ⟨j.2, hj_mem⟩

/-- The telescoping pieces $B_k \setminus \bigcup_{j < k} B_j$ are pairwise disjoint. -/
theorem pairwise_disjoint_diff_iUnion_lt {T : Type*} (p : ℕ) (B : Fin p → Set T) :
    Pairwise (Disjoint on (fun k : Fin p ↦ B k \ ⋃ j ∈ {j : Fin p | j < k}, B j)) := by
  intro k₁ k₂ hk_ne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · exact hy₂.2 (Set.mem_biUnion hlt hy₁.1)
  · exact hy₁.2 (Set.mem_biUnion hgt hy₂.1)

/-- Set identity $B_k \setminus \bigcup_{j < k} B_j = B_k \cap \bigcap_{j < k} B_j^c$. -/
theorem sdiff_biUnion_eq_inter_biInter_compl {T : Type*} {p : ℕ} (B : Fin p → Set T)
    (k : Fin p) :
    (B k \ ⋃ j ∈ {j : Fin p | j < k}, B j) =
      B k ∩ ⋂ j ∈ {j : Fin p | j < k}, (B j)ᶜ := by
  ext y
  simp

/-- For any finite measure $\mu$ and measurable sets $B_0, \dots, B_{p - 1}$,
$\mu\bigl(\bigcup_k B_k\bigr) = \sum_k \mu\bigl(B_k \cap \bigcap_{j < k} B_j^c\bigr)$. -/
theorem measureReal_iUnion_eq_sum_inter_compl {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasure μ] (p : ℕ) {B : Fin p → Set T}
    (hB : ∀ k : Fin p, MeasurableSet (B k)) :
    μ.real (⋃ k : Fin p, B k) =
      ∑ k : Fin p, μ.real (B k ∩ ⋂ j ∈ {j : Fin p | j < k}, (B j)ᶜ) := by
  have hm_piece : ∀ k : Fin p, MeasurableSet (B k \ ⋃ j ∈ {j : Fin p | j < k}, B j) := fun k ↦
    (hB k).diff (MeasurableSet.biUnion (Set.toFinite _).countable fun j _ ↦ hB j)
  rw [iUnion_eq_iUnion_diff_lt p B,
    measureReal_iUnion_fintype (pairwise_disjoint_diff_iUnion_lt p B) hm_piece]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sdiff_biUnion_eq_inter_biInter_compl]

/-- Exact cardinality of datasets $x' \in 2^P|_m$ containing $x^-$ (`|x^-| = m - 1`) and excluding
$i \notin x^-$: there are $n - m$ such datasets. -/
theorem card_compl_inclusion_aux_datasets {n m : ℕ} (i : Fin n) (xminus : Finset (Fin n))
    (hcard : xminus.card + 1 = m) (hi : i ∉ xminus) :
    (Finset.univ.filter fun x' : PopulationDataset n m ↦ i ∉ x'.1 ∧ xminus ⊆ x'.1).card =
      n - m := by
  let S_cand := Finset.univ \ insert i xminus
  have hS_card : S_cand.card = n - m := by
    have hsub : insert i xminus ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hi, hcard]
  rw [← hS_card]
  symm
  refine Finset.card_bij
    (fun j hj ↦ ⟨insert j xminus, by
      have hj_not : j ∉ xminus := fun h ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem h)
      rw [Finset.card_insert_of_notMem hj_not, hcard]⟩)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun x' hx' ↦ ?_)
  · rw [Finset.mem_filter]
    have hj_not_ins : j ∉ insert i xminus := (Finset.mem_sdiff.mp hj).2
    have hji : i ≠ j := fun h ↦ hj_not_ins (h ▸ Finset.mem_insert_self i xminus)
    refine ⟨Finset.mem_univ _, ?_, Finset.subset_insert j xminus⟩
    simp [hji, hi]
  · have hval : insert j₁ xminus = insert j₂ xminus := Subtype.mk.inj heq
    have hj₁_not : j₁ ∉ xminus := fun h ↦
      (Finset.mem_sdiff.mp hj₁).2 (Finset.mem_insert_of_mem h)
    have hmem : j₁ ∈ insert j₂ xminus := hval ▸ Finset.mem_insert_self j₁ xminus
    rcases Finset.mem_insert.mp hmem with rfl | h_in
    · rfl
    · exact absurd h_in hj₁_not
  · rw [Finset.mem_filter] at hx'
    rcases hx' with ⟨_, hi_not, hsub⟩
    have hdiff_card : (x'.1 \ xminus).card = 1 := by
      have hsum := Finset.card_sdiff_add_card_eq_card hsub
      have hx_card : x'.1.card = m := x'.2
      omega
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hj_mem_sdiff : j ∈ x'.1 \ xminus := hj_eq ▸ Finset.mem_singleton_self j
    obtain ⟨hj_in_x', hj_not_xminus⟩ := Finset.mem_sdiff.mp hj_mem_sdiff
    have hj_ne_i : j ≠ i := fun h ↦ hi_not (h ▸ hj_in_x')
    have hj_cand : j ∈ S_cand := by
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ j, by simp [hj_ne_i, hj_not_xminus]⟩
    refine ⟨j, hj_cand, Subtype.ext ?_⟩
    have hunion := Finset.sdiff_union_of_subset hsub
    rw [hj_eq, Finset.singleton_union] at hunion
    exact hunion

/-- For any dataset random variable $X : \Omega \to 2^P|_m$, any finite set of datasets realized
in $X(I_i^c \cap \mathcal{A})$ has cardinality at most $n - m$ when $|x^-| = m - 1$ and
$i \notin x^-$. -/
theorem card_image_compl_inclusionEvent_inter_auxEvent_le {Ω : Type*} {n m : ℕ}
    (X : Ω → PopulationDataset n m) (i : Fin n) (xminus : Finset (Fin n))
    (hcard : xminus.card + 1 = m) (hi : i ∉ xminus)
    {s : Finset (PopulationDataset n m)}
    (hs : (↑s : Set (PopulationDataset n m)) ⊆
      X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus)) :
    s.card ≤ n - m := by
  rw [← card_compl_inclusion_aux_datasets i xminus hcard hi]
  refine Finset.card_le_card fun x' hx' ↦ ?_
  obtain ⟨ω, ⟨hω_not, hω_aux⟩, rfl⟩ := hs hx'
  rw [Set.mem_compl_iff, mem_inclusionEvent] at hω_not
  rw [mem_auxEvent] at hω_aux
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω_not, hω_aux⟩

end DisjointTelescopingUnion

/-! ## 2. Gaussian Projections, Expectations, Variances, and Threshold Splitting
(`\label{eq:simplifiedExpression}`) -/

section GaussianProjections

variable {X₀ : Type*} {q p : ℕ}

/-- Midpoint $m_j = \frac{1}{2}(f(x) + f(x_j))$. -/
noncomputable def gaussMidpoint (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) : EuclideanSpace ℝ (Fin q) :=
  (2⁻¹ : ℝ) • (f x + f (x_enum j))

/-- Unfolding formula for `gaussMidpoint`. -/
theorem gaussMidpoint_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) :
    gaussMidpoint f x x_enum = fun j ↦ (2⁻¹ : ℝ) • (f x + f (x_enum j)) := by rfl

/-- Pointwise evaluation of `gaussMidpoint`. -/
@[simp] theorem gaussMidpoint_apply (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) :
    gaussMidpoint f x x_enum j = (2⁻¹ : ℝ) • (f x + f (x_enum j)) := by rfl

/-- Query difference $\Delta f_j = f(x) - f(x_j)$. -/
noncomputable def gaussDiff (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) : EuclideanSpace ℝ (Fin q) :=
  f x - f (x_enum j)

/-- Unfolding formula for `gaussDiff`. -/
theorem gaussDiff_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀) (x_enum : Fin p → X₀) :
    gaussDiff f x x_enum = fun j ↦ f x - f (x_enum j) := by rfl

/-- Pointwise evaluation of `gaussDiff`. -/
@[simp] theorem gaussDiff_apply (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) :
    gaussDiff f x x_enum j = f x - f (x_enum j) := by rfl

/-- Euclidean distance $\Delta_j = \|\Delta f_j\|_2$. -/
noncomputable def gaussDist (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) : ℝ :=
  ‖gaussDiff f x x_enum j‖

/-- Unfolding formula for `gaussDist`. -/
theorem gaussDist_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀) (x_enum : Fin p → X₀) :
    gaussDist f x x_enum = fun j ↦ ‖gaussDiff f x x_enum j‖ := by rfl

/-- Pointwise evaluation of `gaussDist`. -/
@[simp] theorem gaussDist_apply (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) :
    gaussDist f x x_enum j = ‖f x - f (x_enum j)‖ := by rfl

/-- Unit difference direction $\tilde{u}_j = \Delta_j^{-1} \Delta f_j$. -/
noncomputable def gaussUnitDir (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) : EuclideanSpace ℝ (Fin q) :=
  (gaussDist f x x_enum j)⁻¹ • gaussDiff f x x_enum j

/-- Unfolding formula for `gaussUnitDir`. -/
theorem gaussUnitDir_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀) (x_enum : Fin p → X₀) :
    gaussUnitDir f x x_enum =
      fun j ↦ (gaussDist f x x_enum j)⁻¹ • gaussDiff f x x_enum j := by rfl

/-- Pointwise evaluation of `gaussUnitDir`. -/
@[simp] theorem gaussUnitDir_apply (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) :
    gaussUnitDir f x x_enum j = ‖f x - f (x_enum j)‖⁻¹ • (f x - f (x_enum j)) := by rfl

/-- Centered directional projection $W_j(u) = \langle M(x, u) - m_j, \tilde{u}_j \rangle$. -/
noncomputable def gaussProjW (f : X₀ → EuclideanSpace ℝ (Fin q)) (σ : ℝ) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) (u : unitInterval) : ℝ :=
  ⟪gaussianMechanism f σ x u - gaussMidpoint f x x_enum j, gaussUnitDir f x x_enum j⟫

/-- Unfolding formula for `gaussProjW`. -/
theorem gaussProjW_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (σ : ℝ) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) :
    gaussProjW f σ x x_enum j =
      fun u ↦ ⟪gaussianMechanism f σ x u - gaussMidpoint f x x_enum j,
        gaussUnitDir f x x_enum j⟫ := by rfl

/-- Pointwise evaluation of `gaussProjW`. -/
@[simp] theorem gaussProjW_apply (f : X₀ → EuclideanSpace ℝ (Fin q)) (σ : ℝ) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) (u : unitInterval) :
    gaussProjW f σ x x_enum j u =
      ⟪gaussianMechanism f σ x u - gaussMidpoint f x x_enum j,
        gaussUnitDir f x x_enum j⟫ := by rfl

/-- Standardized normal seed projection $N_j(u) = \langle \Phi^{-1}(u), \tilde{u}_j \rangle$. -/
noncomputable def gaussStdN (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) (u : unitInterval) : ℝ :=
  ⟪stdNormalSeed q u, gaussUnitDir f x x_enum j⟫

/-- Unfolding formula for `gaussStdN`. -/
theorem gaussStdN_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) :
    gaussStdN f x x_enum j = fun u ↦ ⟪stdNormalSeed q u, gaussUnitDir f x x_enum j⟫ := by rfl

/-- Pointwise evaluation of `gaussStdN`. -/
@[simp] theorem gaussStdN_apply (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) (u : unitInterval) :
    gaussStdN f x x_enum j u = ⟪stdNormalSeed q u, gaussUnitDir f x x_enum j⟫ := by rfl

/-- Lower threshold
$t_j^{(1)} = -\frac{\varepsilon \sigma}{\Delta_j} - \frac{\Delta_j}{2\sigma}$. -/
noncomputable def gaussLowerThreshold (ε σ Δ : ℝ) : ℝ :=
  -(ε * σ / Δ) - Δ / (2 * σ)

/-- Unfolding formula for `gaussLowerThreshold`. -/
theorem gaussLowerThreshold_def (ε σ : ℝ) :
    gaussLowerThreshold ε σ = fun Δ ↦ -(ε * σ / Δ) - Δ / (2 * σ) := by rfl

/-- Pointwise evaluation of `gaussLowerThreshold`. -/
@[simp] theorem gaussLowerThreshold_apply (ε σ Δ : ℝ) :
    gaussLowerThreshold ε σ Δ = -(ε * σ / Δ) - Δ / (2 * σ) := by rfl

/-- Upper threshold
$t_j^{(2)} = \frac{\varepsilon \sigma}{\Delta_j} - \frac{\Delta_j}{2\sigma}$. -/
noncomputable def gaussUpperThreshold (ε σ Δ : ℝ) : ℝ :=
  ε * σ / Δ - Δ / (2 * σ)

/-- Unfolding formula for `gaussUpperThreshold`. -/
theorem gaussUpperThreshold_def (ε σ : ℝ) :
    gaussUpperThreshold ε σ = fun Δ ↦ ε * σ / Δ - Δ / (2 * σ) := by rfl

/-- Pointwise evaluation of `gaussUpperThreshold`. -/
@[simp] theorem gaussUpperThreshold_apply (ε σ Δ : ℝ) :
    gaussUpperThreshold ε σ Δ = ε * σ / Δ - Δ / (2 * σ) := by rfl

/-- Unit norm $\|\tilde{u}_j\|_2 = 1$ whenever $f(x) \ne f(x_j)$. -/
theorem norm_gaussUnitDir {f : X₀ → EuclideanSpace ℝ (Fin q)} {x : X₀}
    {x_enum : Fin p → X₀} {j : Fin p} (hfj : f x ≠ f (x_enum j)) :
    ‖gaussUnitDir f x x_enum j‖ = 1 := by
  have hpos : 0 < ‖f x - f (x_enum j)‖ := norm_sub_pos_iff.mpr hfj
  rw [gaussUnitDir_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Decomposition $W_j(u) = \frac{\Delta_j}{2} + \sigma N_j(u)$. -/
theorem gaussProjW_eq_add_mul_gaussStdN {f : X₀ → EuclideanSpace ℝ (Fin q)} (σ : ℝ)
    {x : X₀} {x_enum : Fin p → X₀} {j : Fin p} (hfj : f x ≠ f (x_enum j)) (u : unitInterval) :
    gaussProjW f σ x x_enum j u =
      gaussDist f x x_enum j / 2 + σ * gaussStdN f x x_enum j u := by
  have hinner := inner_gaussianMechanism_unitDir f σ hfj u
  rw [gaussProjW_apply, inner_sub_left, gaussMidpoint_apply, gaussUnitDir_apply,
    gaussDist_apply, gaussStdN_apply, gaussUnitDir_apply]
  linarith

/-- Standardization identity $N_j(u) = \frac{W_j(u) - \Delta_j / 2}{\sigma}$ for $\sigma > 0$ and
$f(x) \ne f(x_j)$. -/
theorem gaussStdN_eq_div_gaussProjW {f : X₀ → EuclideanSpace ℝ (Fin q)} {σ : ℝ} (hσ : 0 < σ)
    {x : X₀} {x_enum : Fin p → X₀} {j : Fin p} (hfj : f x ≠ f (x_enum j)) (u : unitInterval) :
    gaussStdN f x x_enum j u =
      (gaussProjW f σ x x_enum j u - gaussDist f x x_enum j / 2) / σ := by
  rw [gaussProjW_eq_add_mul_gaussStdN σ hfj u, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hσ.ne']

/-- When $f(x) \ne f(x_j)$, $N_j$ has standard normal law $\mathcal{N}(0, 1)$ on
`unitInterval`. -/
theorem hasLaw_gaussStdN {f : X₀ → EuclideanSpace ℝ (Fin q)} {x : X₀}
    {x_enum : Fin p → X₀} {j : Fin p} (hfj : f x ≠ f (x_enum j)) :
    HasLaw (gaussStdN f x x_enum j) (gaussianReal 0 1) (volume : Measure unitInterval) :=
  hasLaw_inner_stdNormalSeed (norm_gaussUnitDir hfj)

/-- When $f(x) \ne f(x_j)$, $W_j$ has Gaussian law $\mathcal{N}(\Delta_j / 2, \sigma^2)$ on
`unitInterval`. -/
theorem hasLaw_gaussProjW {f : X₀ → EuclideanSpace ℝ (Fin q)} (σ : ℝ) {x : X₀}
    {x_enum : Fin p → X₀} {j : Fin p} (hfj : f x ≠ f (x_enum j)) :
    HasLaw (gaussProjW f σ x x_enum j)
      (gaussianReal (gaussDist f x x_enum j / 2) (σ ^ 2).toNNReal)
      (volume : Measure unitInterval) := by
  have hfun : gaussProjW f σ x x_enum j =
      fun u ↦ gaussDist f x x_enum j / 2 + σ * gaussStdN f x x_enum j u :=
    funext (gaussProjW_eq_add_mul_gaussStdN σ hfj)
  rw [hfun]
  have hmul := gaussianReal_const_mul (hasLaw_gaussStdN hfj) σ
  have hadd := gaussianReal_const_add hmul (gaussDist f x x_enum j / 2)
  have hmean : σ * 0 + gaussDist f x x_enum j / 2 = gaussDist f x x_enum j / 2 := by ring
  have hvar : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = (σ ^ 2).toNNReal := by
    ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  rwa [hmean, hvar] at hadd

/-- Expectation $\mathbb{E}[W_j] = \Delta_j / 2$ for $f(x) \ne f(x_j)$. -/
theorem integral_gaussProjW {f : X₀ → EuclideanSpace ℝ (Fin q)} (σ : ℝ) {x : X₀}
    {x_enum : Fin p → X₀} {j : Fin p} (hfj : f x ≠ f (x_enum j)) :
    ∫ u, gaussProjW f σ x x_enum j u ∂(volume : Measure unitInterval) =
      gaussDist f x x_enum j / 2 :=
  (hasLaw_gaussProjW σ hfj).integral_eq.trans integral_id_gaussianReal

/-- Variance $\mathrm{Var}[W_j] = \sigma^2$ for $f(x) \ne f(x_j)$. -/
theorem variance_gaussProjW {f : X₀ → EuclideanSpace ℝ (Fin q)} (σ : ℝ) {x : X₀}
    {x_enum : Fin p → X₀} {j : Fin p} (hfj : f x ≠ f (x_enum j)) :
    variance (gaussProjW f σ x x_enum j) (volume : Measure unitInterval) = σ ^ 2 := by
  rw [(hasLaw_gaussProjW σ hfj).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg σ)]

/-- Expectation $\mathbb{E}[N_j] = 0$. -/
theorem integral_gaussStdN (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) :
    ∫ u, gaussStdN f x x_enum j u ∂(volume : Measure unitInterval) = 0 := by
  by_cases hfj : f x = f (x_enum j)
  · simp [hfj]
  · exact (hasLaw_gaussStdN hfj).integral_eq.trans integral_id_gaussianReal

/-- Variance $\mathrm{Var}[N_j] = 1$ for $f(x) \ne f(x_j)$. -/
theorem variance_gaussStdN {f : X₀ → EuclideanSpace ℝ (Fin q)} {x : X₀}
    {x_enum : Fin p → X₀} {j : Fin p} (hfj : f x ≠ f (x_enum j)) :
    variance (gaussStdN f x x_enum j) (volume : Measure unitInterval) = 1 := by
  rw [(hasLaw_gaussStdN hfj).variance_eq, variance_id_gaussianReal, NNReal.coe_one]

private lemma mem_gaussianBadRegion_gaussianMechanism_iff {f : X₀ → EuclideanSpace ℝ (Fin q)}
    {ε σ : ℝ} (hσ : 0 < σ) {x : X₀} {x_enum : Fin p → X₀} {j : Fin p}
    (hfj : f x ≠ f (x_enum j)) (u : unitInterval) :
    gaussianMechanism f σ x u ∈
        InformationTheory.gaussianBadRegion ε (f x) (f (x_enum j)) σ ↔
      gaussStdN f x x_enum j u < gaussLowerThreshold ε σ (gaussDist f x x_enum j) ∨
        gaussUpperThreshold ε σ (gaussDist f x x_enum j) < gaussStdN f x x_enum j u := by
  have hΔ : 0 < gaussDist f x x_enum j := norm_sub_pos_iff.mpr hfj
  rw [InformationTheory.gaussianBadRegion_eq_unit_inner hfj hσ, Set.mem_ofPred_eq]
  change ε * σ ^ 2 / gaussDist f x x_enum j < |gaussProjW f σ x x_enum j u| ↔ _
  rw [gaussProjW_eq_add_mul_gaussStdN σ hfj u, lt_abs, or_comm]
  refine or_congr ?_ ?_
  · rw [lt_neg, gaussLowerThreshold_apply]
    have heq : (-(ε * σ ^ 2 / gaussDist f x x_enum j) - gaussDist f x x_enum j / 2) / σ =
        -(ε * σ / gaussDist f x x_enum j) - gaussDist f x x_enum j / (2 * σ) := by
      field_simp [hσ.ne', hΔ.ne']
    rw [← heq, lt_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  · rw [gaussUpperThreshold_apply]
    have heq : (ε * σ ^ 2 / gaussDist f x x_enum j - gaussDist f x x_enum j / 2) / σ =
        ε * σ / gaussDist f x x_enum j - gaussDist f x x_enum j / (2 * σ) := by
      field_simp [hσ.ne', hΔ.ne']
    rw [← heq, div_lt_iff₀ hσ]
    constructor <;> intro h <;> linarith

/-- Seed-space Lebesgue formula $P_x(S^\delta_{x, x_j}) =
\lambda(\{|\Delta_j / 2 + \sigma N_j| > \varepsilon \sigma^2 / \Delta_j\})$. -/
theorem law_gaussianBadRegion_eq_volume_abs_add {f : X₀ → EuclideanSpace ℝ (Fin q)}
    (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : X₀} {x_enum : Fin p → X₀} {j : Fin p}
    (hfj : f x ≠ f (x_enum j)) :
    ((gaussianMechanism f σ).law x).real
        (InformationTheory.gaussianBadRegion ε (f x) (f (x_enum j)) σ) =
      (volume : Measure unitInterval).real
        {u : unitInterval | ε * σ ^ 2 / gaussDist f x x_enum j <
          |gaussDist f x x_enum j / 2 + σ * gaussStdN f x x_enum j u|} := by
  rw [DataReleaseMechanism.law_real_apply _ x
    (InformationTheory.measurableSet_gaussianBadRegion ε (f x) (f (x_enum j)) σ)]
  congr 1
  ext u
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    InformationTheory.gaussianBadRegion_eq_unit_inner hfj hσ, Set.mem_ofPred_eq]
  change ε * σ ^ 2 / gaussDist f x x_enum j < |gaussProjW f σ x x_enum j u| ↔ _
  rw [gaussProjW_eq_add_mul_gaussStdN σ hfj u]

/-- Seed-space interval and tail decomposition of
$P_x\bigl(S^\delta_{x, x_k} \cap \bigcap_{j < k} (S^\delta_{x, x_j})^c\bigr)$. -/
theorem law_gaussianBadRegion_inter_compl_eq_simplified {f : X₀ → EuclideanSpace ℝ (Fin q)}
    {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) {x : X₀} {x_enum : Fin p → X₀}
    (hf : ∀ j : Fin p, f x ≠ f (x_enum j)) (k : Fin p) :
    ((gaussianMechanism f σ).law x).real
        (InformationTheory.gaussianBadRegion ε (f x) (f (x_enum k)) σ ∩
          ⋂ j ∈ {j : Fin p | j < k},
            (InformationTheory.gaussianBadRegion ε (f x) (f (x_enum j)) σ)ᶜ) =
      (volume : Measure unitInterval).real
        ({u : unitInterval |
            gaussStdN f x x_enum k u < gaussLowerThreshold ε σ (gaussDist f x x_enum k)} ∩
          ⋂ j ∈ {j : Fin p | j < k},
            {u : unitInterval | gaussStdN f x x_enum j u ∈
              Set.Icc (gaussLowerThreshold ε σ (gaussDist f x x_enum j))
                (gaussUpperThreshold ε σ (gaussDist f x x_enum j))}) +
      (volume : Measure unitInterval).real
        ({u : unitInterval |
            gaussUpperThreshold ε σ (gaussDist f x x_enum k) < gaussStdN f x x_enum k u} ∩
          ⋂ j ∈ {j : Fin p | j < k},
            {u : unitInterval | gaussStdN f x x_enum j u ∈
              Set.Icc (gaussLowerThreshold ε σ (gaussDist f x x_enum j))
                (gaussUpperThreshold ε σ (gaussDist f x x_enum j))}) := by
  let B := fun j : Fin p ↦ InformationTheory.gaussianBadRegion ε (f x) (f (x_enum j)) σ
  have hBm : ∀ j : Fin p, MeasurableSet (B j) := fun j ↦
    InformationTheory.measurableSet_gaussianBadRegion ε (f x) (f (x_enum j)) σ
  have hm_inter : MeasurableSet (B k ∩ ⋂ j ∈ {j : Fin p | j < k}, (B j)ᶜ) :=
    (hBm k).inter (MeasurableSet.biInter (Set.toFinite _).countable fun j _ ↦ (hBm j).compl)
  rw [DataReleaseMechanism.law_real_apply _ x hm_inter]
  let L_k : Set unitInterval :=
    {u | gaussStdN f x x_enum k u < gaussLowerThreshold ε σ (gaussDist f x x_enum k)}
  let U_k : Set unitInterval :=
    {u | gaussUpperThreshold ε σ (gaussDist f x x_enum k) < gaussStdN f x x_enum k u}
  let C_k : Set unitInterval :=
    ⋂ j ∈ {j : Fin p | j < k},
      {u : unitInterval | gaussStdN f x x_enum j u ∈
        Set.Icc (gaussLowerThreshold ε σ (gaussDist f x x_enum j))
          (gaussUpperThreshold ε σ (gaussDist f x x_enum j))}
  have hmN : ∀ j : Fin p, Measurable (gaussStdN f x x_enum j) := fun j ↦
    ((continuous_id.inner continuous_const).measurable).comp (measurable_stdNormalSeed q)
  have hmU : MeasurableSet U_k := measurableSet_lt measurable_const (hmN k)
  have hmC : MeasurableSet C_k :=
    MeasurableSet.biInter (Set.toFinite _).countable fun j _ ↦ (hmN j) measurableSet_Icc
  have hset_eq : {u : unitInterval |
      gaussianMechanism f σ x u ∈ B k ∩ ⋂ j ∈ {j : Fin p | j < k}, (B j)ᶜ} =
      (L_k ∩ C_k) ∪ (U_k ∩ C_k) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_union, L_k, U_k, C_k, Set.mem_Icc]
    rw [mem_gaussianBadRegion_gaussianMechanism_iff hσ (hf k) u, ← or_and_right]
    refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
    rw [mem_gaussianBadRegion_gaussianMechanism_iff hσ (hf j) u, not_or, not_lt, not_lt]
  have hle_thresh : gaussLowerThreshold ε σ (gaussDist f x x_enum k) ≤
      gaussUpperThreshold ε σ (gaussDist f x x_enum k) := by
    have hΔ : 0 < gaussDist f x x_enum k := norm_sub_pos_iff.mpr (hf k)
    have hnn : 0 ≤ ε * σ / gaussDist f x x_enum k := div_nonneg (mul_nonneg hε hσ.le) hΔ.le
    rw [gaussLowerThreshold_apply, gaussUpperThreshold_apply]
    linarith
  have hdisj : Disjoint (L_k ∩ C_k) (U_k ∩ C_k) := by
    rw [Set.disjoint_left]
    rintro u ⟨huL, _⟩ ⟨huU, _⟩
    simp only [L_k, U_k, Set.mem_ofPred_eq] at huL huU
    linarith
  rw [hset_eq, measureReal_union hdisj (hmU.inter hmC)]

end GaussianProjections

/-! ## 3. Covariances, Gram Matrices $\Sigma_i^{(1)}, \Sigma_i^{(2)}$, and Exact Union Formula
(`\label{eq:exactGaussianFormula}`) -/

section ExactMultivariateGaussianFormula

variable {X₀ : Type*} {q p : ℕ}

/-- Covariance of two seed inner-product projections:
$\mathrm{Cov}[\langle \Phi^{-1}(U), v_1 \rangle, \langle \Phi^{-1}(U), v_2 \rangle] =
\langle v_1, v_2 \rangle$. -/
theorem covariance_inner_stdNormalSeed (v₁ v₂ : EuclideanSpace ℝ (Fin q)) :
    covariance (fun u : unitInterval ↦ ⟪stdNormalSeed q u, v₁⟫)
      (fun u : unitInterval ↦ ⟪stdNormalSeed q u, v₂⟫)
      (volume : Measure unitInterval) = ⟪v₁, v₂⟫ := by
  have hLaw := (measurePreserving_stdNormalSeed q).hasLaw
  have hm₁ : AEMeasurable (fun z : EuclideanSpace ℝ (Fin q) ↦ ⟪z, v₁⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin q))) :=
    (continuous_id.inner continuous_const).measurable.aemeasurable
  have hm₂ : AEMeasurable (fun z : EuclideanSpace ℝ (Fin q) ↦ ⟪z, v₂⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin q))) :=
    (continuous_id.inner continuous_const).measurable.aemeasurable
  rw [hLaw.covariance_fun_comp hm₁ hm₂]
  have hcomm₁ : (fun z : EuclideanSpace ℝ (Fin q) ↦ ⟪z, v₁⟫) = fun z ↦ ⟪v₁, z⟫ := by
    ext z; exact real_inner_comm v₁ z
  have hcomm₂ : (fun z : EuclideanSpace ℝ (Fin q) ↦ ⟪z, v₂⟫) = fun z ↦ ⟪v₂, z⟫ := by
    ext z; exact real_inner_comm v₂ z
  rw [hcomm₁, hcomm₂, ← covarianceBilin_apply_eq_cov
    (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin q))) 2 (by norm_num)) v₁ v₂,
    covarianceBilin_stdGaussian]
  rfl

/-- Standardized projection covariance identity $\rho_{i, j} := \mathrm{Cov}[N_i, N_j] =
\langle \tilde{u}_i, \tilde{u}_j \rangle$. -/
theorem covariance_gaussStdN (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (i j : Fin p) :
    covariance (gaussStdN f x x_enum i) (gaussStdN f x x_enum j)
      (volume : Measure unitInterval) =
      ⟪gaussUnitDir f x x_enum i, gaussUnitDir f x x_enum j⟫ :=
  covariance_inner_stdNormalSeed _ _

/-- Projection covariance identity $\mathrm{Cov}[W_i, W_j] = \sigma^2 \langle \tilde{u}_i,
\tilde{u}_j \rangle$ and $\sigma^{-2} \mathrm{Cov}[W_i, W_j] = \langle \tilde{u}_i,
\tilde{u}_j \rangle$. -/
theorem covariance_gaussProjW {f : X₀ → EuclideanSpace ℝ (Fin q)} {σ : ℝ} (hσ : 0 < σ)
    {x : X₀} {x_enum : Fin p → X₀} {i j : Fin p}
    (hfi : f x ≠ f (x_enum i)) (hfj : f x ≠ f (x_enum j)) :
    covariance (gaussProjW f σ x x_enum i) (gaussProjW f σ x x_enum j)
        (volume : Measure unitInterval) =
      σ ^ 2 * ⟪gaussUnitDir f x x_enum i, gaussUnitDir f x x_enum j⟫ ∧
    (σ ^ 2)⁻¹ * covariance (gaussProjW f σ x x_enum i) (gaussProjW f σ x x_enum j)
        (volume : Measure unitInterval) =
      ⟪gaussUnitDir f x x_enum i, gaussUnitDir f x x_enum j⟫ := by
  have hWi : gaussProjW f σ x x_enum i =
      fun u ↦ gaussDist f x x_enum i / 2 + σ * gaussStdN f x x_enum i u :=
    funext (gaussProjW_eq_add_mul_gaussStdN σ hfi)
  have hWj : gaussProjW f σ x x_enum j =
      fun u ↦ gaussDist f x x_enum j / 2 + σ * gaussStdN f x x_enum j u :=
    funext (gaussProjW_eq_add_mul_gaussStdN σ hfj)
  have hint_id : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  have hint_i : Integrable (fun u ↦ σ * gaussStdN f x x_enum i u)
      (volume : Measure unitInterval) :=
    ((hasLaw_gaussStdN hfi).integrable hint_id).const_mul σ
  have hint_j : Integrable (fun u ↦ σ * gaussStdN f x x_enum j u)
      (volume : Measure unitInterval) :=
    ((hasLaw_gaussStdN hfj).integrable hint_id).const_mul σ
  have hcov : covariance (gaussProjW f σ x x_enum i) (gaussProjW f σ x x_enum j)
      (volume : Measure unitInterval) =
      σ ^ 2 * ⟪gaussUnitDir f x x_enum i, gaussUnitDir f x x_enum j⟫ := by
    rw [hWi, hWj, covariance_const_add_left hint_i, covariance_const_add_right hint_j,
      covariance_const_mul_left, covariance_const_mul_right, covariance_gaussStdN,
      ← mul_assoc, sq]
  refine ⟨hcov, ?_⟩
  rw [hcov, inv_mul_cancel_left₀ (pow_ne_zero 2 hσ.ne')]

private lemma posSemidef_gramMatrix {ι : Type*} [Finite ι]
    (v : ι → EuclideanSpace ℝ (Fin q)) :
    (Matrix.of fun r s : ι ↦ ⟪v r, v s⟫).PosSemidef := by
  let A : Matrix ι (Fin q) ℝ := Matrix.of fun r l ↦ (v r) l
  have hAA : A * Aᴴ = Matrix.of fun r s : ι ↦ ⟪v r, v s⟫ := by
    ext r s
    simp [A, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [← hAA]
  exact Matrix.posSemidef_self_mul_conjTranspose A

private lemma map_inner_family_stdNormalSeed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → EuclideanSpace ℝ (Fin q)) :
    (volume : Measure unitInterval).map
        (fun u ↦ (EuclideanSpace.equiv ι ℝ).symm fun r ↦ ⟪stdNormalSeed q u, v r⟫) =
      multivariateGaussian 0 (Matrix.of fun r s : ι ↦ ⟪v r, v s⟫) := by
  let S : Matrix ι ι ℝ := Matrix.of fun r s : ι ↦ ⟪v r, v s⟫
  have hS : S.PosSemidef := posSemidef_gramMatrix v
  let Y : unitInterval → EuclideanSpace ℝ ι :=
    fun u ↦ (EuclideanSpace.equiv ι ℝ).symm fun r ↦ ⟪stdNormalSeed q u, v r⟫
  have hY_meas : Measurable Y :=
    ((EuclideanSpace.equiv ι ℝ).symm.continuous.measurable).comp
      (measurable_pi_iff.mpr fun r ↦
        ((continuous_id.inner continuous_const).measurable).comp (measurable_stdNormalSeed q))
  have _ : IsProbabilityMeasure ((volume : Measure unitInterval).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_eq_charFun_map_inner_one hY_meas.aemeasurable t,
    charFun_multivariateGaussian hS t]
  let w : EuclideanSpace ℝ (Fin q) := ∑ r : ι, t r • v r
  have hinner_eq : (fun u : unitInterval ↦ ⟪Y u, t⟫) = fun u ↦ ⟪w, stdNormalSeed q u⟫ := by
    ext u
    have hYt : ⟪Y u, t⟫ = ∑ r : ι, t r * ⟪stdNormalSeed q u, v r⟫ := by
      simp [Y, PiLp.inner_apply]
    have hw : ⟪w, stdNormalSeed q u⟫ = ∑ r : ι, t r * ⟪stdNormalSeed q u, v r⟫ := by
      rw [real_inner_comm, inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_smul_right]
    exact hYt.trans hw.symm
  have hmap_w : (volume : Measure unitInterval).map (fun u ↦ ⟪w, stdNormalSeed q u⟫) =
      gaussianReal 0 (‖w‖ ^ 2).toNNReal := by
    have hm_w : Measurable (fun z : EuclideanSpace ℝ (Fin q) ↦ ⟪w, z⟫) :=
      (continuous_const.inner continuous_id).measurable
    change ((volume : Measure unitInterval).map ((fun z ↦ ⟪w, z⟫) ∘ stdNormalSeed q)) = _
    rw [← Measure.map_map hm_w (measurable_stdNormalSeed q), map_stdNormalSeed q,
      ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_inner_multivariateGaussian 0 w Matrix.PosSemidef.one]
    congr 2
    · exact inner_zero_right w
    · have hone : (1 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin w = w := by
        simp [Matrix.toEuclideanLin]
      rw [hone, real_inner_self_eq_norm_sq]
  have hnorm_sq : ‖w‖ ^ 2 = t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, S, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
      Finset.mul_sum, dotProduct, Matrix.mulVec, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [real_inner_comm (v r) (v s)]
    ring
  rw [hinner_eq, hmap_w, charFun_gaussianReal 1, Real.coe_toNNReal _ (sq_nonneg ‖w‖),
    hnorm_sq, inner_zero_right]
  simp

/-- Prefix covariance matrix $\Sigma_{k+1}^{(1)}$ of $(N_1, \dots, N_{k+1})$. -/
noncomputable def gaussCovMatrix1 (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) ℝ :=
  Matrix.of fun r s ↦
    ⟪gaussUnitDir f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩,
      gaussUnitDir f x x_enum ⟨s.1, Nat.lt_of_lt_of_le s.2 k.2⟩⟫

/-- Unfolding formula for `gaussCovMatrix1`. -/
theorem gaussCovMatrix1_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) :
    gaussCovMatrix1 f x x_enum k = Matrix.of fun r s ↦
      ⟪gaussUnitDir f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩,
        gaussUnitDir f x x_enum ⟨s.1, Nat.lt_of_lt_of_le s.2 k.2⟩⟫ := by rfl

/-- Entrywise evaluation of `gaussCovMatrix1`. -/
@[simp] theorem gaussCovMatrix1_apply (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) (r s : Fin (k.1 + 1)) :
    gaussCovMatrix1 f x x_enum k r s =
      ⟪gaussUnitDir f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩,
        gaussUnitDir f x x_enum ⟨s.1, Nat.lt_of_lt_of_le s.2 k.2⟩⟫ := by rfl

/-- Unit diagonal of `gaussCovMatrix1` when $f(x) \ne f(x_r)$. -/
theorem gaussCovMatrix1_diag {f : X₀ → EuclideanSpace ℝ (Fin q)} {x : X₀}
    {x_enum : Fin p → X₀} {k : Fin p} {r : Fin (k.1 + 1)}
    (hfr : f x ≠ f (x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩)) :
    gaussCovMatrix1 f x x_enum k r r = 1 := by
  rw [gaussCovMatrix1_apply, real_inner_self_eq_norm_sq, norm_gaussUnitDir hfr, one_pow]

/-- Signed prefix unit-vector family $(+\tilde{u}_1, \dots, +\tilde{u}_k, -\tilde{u}_{k+1})$
generating $\Sigma_{k+1}^{(2)}$. -/
noncomputable def gaussSignedPrefixDir (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) (r : Fin (k.1 + 1)) : EuclideanSpace ℝ (Fin q) :=
  if r = Fin.last k.1 then -gaussUnitDir f x x_enum k
  else gaussUnitDir f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩

/-- Unfolding formula for `gaussSignedPrefixDir`. -/
theorem gaussSignedPrefixDir_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) :
    gaussSignedPrefixDir f x x_enum k = fun r ↦
      if r = Fin.last k.1 then -gaussUnitDir f x x_enum k
      else gaussUnitDir f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩ := by rfl

/-- Signed prefix covariance matrix $\Sigma_{k+1}^{(2)}$ of $(N_1, \dots, N_k, -N_{k+1})$. -/
noncomputable def gaussCovMatrix2 (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) ℝ :=
  Matrix.of fun r s ↦
    ⟪gaussSignedPrefixDir f x x_enum k r, gaussSignedPrefixDir f x x_enum k s⟫

/-- Unfolding formula for `gaussCovMatrix2`. -/
theorem gaussCovMatrix2_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) :
    gaussCovMatrix2 f x x_enum k = Matrix.of fun r s ↦
      ⟪gaussSignedPrefixDir f x x_enum k r, gaussSignedPrefixDir f x x_enum k s⟫ := by rfl

/-- Block entries of `gaussCovMatrix2`: $\Sigma_{k+1}^{(2)}$ agrees with $\rho_{r, s}$ on the
$(k \times k)$ upper-left block, equals $-\rho_{r, k+1}$ on the last column and row off-diagonal,
and equals $1$ at $(k+1, k+1)$. -/
theorem gaussCovMatrix2_entries (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) :
    (∀ r s : Fin k.1, gaussCovMatrix2 f x x_enum k r.castSucc s.castSucc =
      ⟪gaussUnitDir f x x_enum ⟨r.1, r.2.trans k.2⟩,
        gaussUnitDir f x x_enum ⟨s.1, s.2.trans k.2⟩⟫) ∧
    (∀ r : Fin k.1, gaussCovMatrix2 f x x_enum k r.castSucc (Fin.last k.1) =
      -⟪gaussUnitDir f x x_enum ⟨r.1, r.2.trans k.2⟩, gaussUnitDir f x x_enum k⟫) ∧
    (∀ r : Fin k.1, gaussCovMatrix2 f x x_enum k (Fin.last k.1) r.castSucc =
      -⟪gaussUnitDir f x x_enum k, gaussUnitDir f x x_enum ⟨r.1, r.2.trans k.2⟩⟫) ∧
    (f x ≠ f (x_enum k) →
      gaussCovMatrix2 f x x_enum k (Fin.last k.1) (Fin.last k.1) = 1) := by
  refine ⟨fun r s ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun hfk ↦ ?_⟩
  · simp [gaussCovMatrix2_def, gaussSignedPrefixDir_def, Fin.castSucc_ne_last]
  · simp [gaussCovMatrix2_def, gaussSignedPrefixDir_def, Fin.castSucc_ne_last]
  · simp [gaussCovMatrix2_def, gaussSignedPrefixDir_def, Fin.castSucc_ne_last]
  · rw [gaussCovMatrix2_def, Matrix.of_apply, gaussSignedPrefixDir_def]
    simp only [↓reduceIte, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, norm_gaussUnitDir hfk, one_pow]

/-- Positive semidefiniteness of $\Sigma_{k+1}^{(1)}$. -/
theorem posSemidef_gaussCovMatrix1 (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) :
    (gaussCovMatrix1 f x x_enum k).PosSemidef :=
  posSemidef_gramMatrix _

/-- Positive semidefiniteness of $\Sigma_{k+1}^{(2)}$. -/
theorem posSemidef_gaussCovMatrix2 (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (k : Fin p) :
    (gaussCovMatrix2 f x x_enum k).PosSemidef :=
  posSemidef_gramMatrix _

/-- Joint Gaussian law of $(N_1, \dots, N_{k+1})$: pushforward of Lebesgue measure on
`unitInterval` equals $\mathcal{N}(0, \Sigma_{k+1}^{(1)})$. -/
theorem map_gaussStdN_prefix_eq_multivariateGaussian1 (f : X₀ → EuclideanSpace ℝ (Fin q))
    (x : X₀) (x_enum : Fin p → X₀) (k : Fin p) :
    (volume : Measure unitInterval).map
        (fun u ↦ (EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm
          fun r ↦ gaussStdN f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩ u) =
      multivariateGaussian 0 (gaussCovMatrix1 f x x_enum k) :=
  map_inner_family_stdNormalSeed
    (fun r : Fin (k.1 + 1) ↦ gaussUnitDir f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩)

/-- Joint Gaussian law of $(N_1, \dots, N_k, -N_{k+1})$: pushforward of Lebesgue measure on
`unitInterval` equals $\mathcal{N}(0, \Sigma_{k+1}^{(2)})$. -/
theorem map_gaussStdN_signed_prefix_eq_multivariateGaussian2 (f : X₀ → EuclideanSpace ℝ (Fin q))
    (x : X₀) (x_enum : Fin p → X₀) (k : Fin p) :
    (volume : Measure unitInterval).map
        (fun u ↦ (EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm fun r ↦
          if r = Fin.last k.1 then -gaussStdN f x x_enum k u
          else gaussStdN f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩ u) =
      multivariateGaussian 0 (gaussCovMatrix2 f x x_enum k) := by
  have hfun : (fun u : unitInterval ↦ (EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm fun r ↦
      if r = Fin.last k.1 then -gaussStdN f x x_enum k u
      else gaussStdN f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩ u) =
      fun u ↦ (EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm fun r ↦
        ⟪stdNormalSeed q u, gaussSignedPrefixDir f x x_enum k r⟫ := by
    ext u r
    simp only [PiLp.continuousLinearEquiv_symm_apply, gaussSignedPrefixDir_def, gaussStdN_apply]
    split_ifs <;> simp [inner_neg_right]
  rw [hfun, gaussCovMatrix2_def]
  exact map_inner_family_stdNormalSeed (gaussSignedPrefixDir f x x_enum k)

/-- Zero-mean multivariate normal box-tail CDF
$\Phi\bigl([a_1, b_1], \dots, [a_m, b_m], c; S\bigr)$. -/
noncomputable def mvnBoxTailCDF {m_dim : ℕ} (a b : Fin m_dim → ℝ) (c : ℝ)
    (S : Matrix (Fin (m_dim + 1)) (Fin (m_dim + 1)) ℝ) : ℝ :=
  (multivariateGaussian 0 S).real
    {z : EuclideanSpace ℝ (Fin (m_dim + 1)) |
      (∀ r : Fin m_dim, z r.castSucc ∈ Set.Icc (a r) (b r)) ∧ z (Fin.last m_dim) ≤ c}

/-- Unfolding formula for `mvnBoxTailCDF`. -/
theorem mvnBoxTailCDF_def {m_dim : ℕ} (a b : Fin m_dim → ℝ) (c : ℝ)
    (S : Matrix (Fin (m_dim + 1)) (Fin (m_dim + 1)) ℝ) :
    mvnBoxTailCDF a b c S =
      (multivariateGaussian 0 S).real
        {z : EuclideanSpace ℝ (Fin (m_dim + 1)) |
          (∀ r : Fin m_dim, z r.castSucc ∈ Set.Icc (a r) (b r)) ∧
            z (Fin.last m_dim) ≤ c} := by rfl

private lemma measurableSet_boxTailLt {m_dim : ℕ} (a b : Fin m_dim → ℝ) (c : ℝ) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin (m_dim + 1)) |
      (∀ r : Fin m_dim, z r.castSucc ∈ Set.Icc (a r) (b r)) ∧ z (Fin.last m_dim) < c} := by
  have heq : {z : EuclideanSpace ℝ (Fin (m_dim + 1)) |
      (∀ r : Fin m_dim, z r.castSucc ∈ Set.Icc (a r) (b r)) ∧ z (Fin.last m_dim) < c} =
      (⋂ r : Fin m_dim, (EuclideanSpace.proj r.castSucc) ⁻¹' Set.Icc (a r) (b r)) ∩
        {z | (EuclideanSpace.proj (Fin.last m_dim)) z < c} := by
    ext z; simp
  rw [heq]
  exact (MeasurableSet.iInter fun r : Fin m_dim ↦
    ((EuclideanSpace.proj r.castSucc).continuous.measurable) measurableSet_Icc).inter
    (measurableSet_lt (EuclideanSpace.proj (Fin.last m_dim)).continuous.measurable
      measurable_const)

/-- When $S$ is positive semidefinite with strictly positive last diagonal entry
(in particular $S_{m+1, m+1} = 1$), the weak tail $z_{m+1} \le c$ and strict tail
$z_{m+1} < c$ have identical $\mathcal{N}(0, S)$-probability. -/
theorem mvnBoxTailCDF_eq_lt {m_dim : ℕ} (a b : Fin m_dim → ℝ) (c : ℝ)
    {S : Matrix (Fin (m_dim + 1)) (Fin (m_dim + 1)) ℝ} (hS : S.PosSemidef)
    (hlast : 0 < S (Fin.last m_dim) (Fin.last m_dim)) :
    mvnBoxTailCDF a b c S =
      (multivariateGaussian 0 S).real
        {z : EuclideanSpace ℝ (Fin (m_dim + 1)) |
          (∀ r : Fin m_dim, z r.castSucc ∈ Set.Icc (a r) (b r)) ∧
            z (Fin.last m_dim) < c} := by
  let μ := multivariateGaussian 0 S
  let E_le : Set (EuclideanSpace ℝ (Fin (m_dim + 1))) :=
    {z | (∀ r : Fin m_dim, z r.castSucc ∈ Set.Icc (a r) (b r)) ∧ z (Fin.last m_dim) ≤ c}
  let E_lt : Set (EuclideanSpace ℝ (Fin (m_dim + 1))) :=
    {z | (∀ r : Fin m_dim, z r.castSucc ∈ Set.Icc (a r) (b r)) ∧ z (Fin.last m_dim) < c}
  have hm_lt : MeasurableSet E_lt := measurableSet_boxTailLt a b c
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := Fin.last m_dim)
  have hv_ne : (S (Fin.last m_dim) (Fin.last m_dim)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hlast).ne'
  have _ : NullSingletonClass
      (gaussianReal ((0 : EuclideanSpace ℝ (Fin (m_dim + 1))) (Fin.last m_dim))
        (S (Fin.last m_dim) (Fin.last m_dim)).toNNReal) :=
    nullSingletonClass_gaussianReal hv_ne
  have hnull_eq : μ {z | z (Fin.last m_dim) = c} = 0 := by
    have hpre : {z : EuclideanSpace ℝ (Fin (m_dim + 1)) | z (Fin.last m_dim) = c} =
        (fun z ↦ z (Fin.last m_dim)) ⁻¹' {c} := rfl
    rw [hpre, hmp.measure_preimage (measurableSet_singleton c).nullMeasurableSet,
      measure_singleton]
  have hdiff_sub : E_le \ E_lt ⊆ {z | z (Fin.last m_dim) = c} := by
    rintro z ⟨⟨hbox, hle⟩, hnot⟩
    simp only [E_lt, Set.mem_ofPred_eq, not_and, not_lt] at hnot
    exact le_antisymm hle (hnot hbox)
  have hdiff_zero : μ.real (E_le \ E_lt) = 0 := by
    simp [Measure.real, measure_mono_null hdiff_sub hnull_eq]
  have hsub : E_lt ⊆ E_le := fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩
  have hsplit := measureReal_sdiff_add_inter (μ := μ) (s := E_le) hm_lt (measure_ne_top μ E_le)
  rw [Set.inter_eq_self_of_subset_right hsub, hdiff_zero, zero_add] at hsplit
  exact hsplit.symm

/-- Summand evaluation for the disjointed failure-risk decomposition: each intersection
probability equals the sum of two `mvnBoxTailCDF` terms with covariance matrices
$\Sigma_{k+1}^{(1)}$ and $\Sigma_{k+1}^{(2)}$. -/
theorem law_gaussianBadRegion_inter_compl_eq_mvnBoxTailCDF
    {f : X₀ → EuclideanSpace ℝ (Fin q)} {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    {x : X₀} {x_enum : Fin p → X₀} (hf : ∀ j : Fin p, f x ≠ f (x_enum j)) (k : Fin p) :
    ((gaussianMechanism f σ).law x).real
        (InformationTheory.gaussianBadRegion ε (f x) (f (x_enum k)) σ ∩
          ⋂ j ∈ {j : Fin p | j < k},
            (InformationTheory.gaussianBadRegion ε (f x) (f (x_enum j)) σ)ᶜ) =
      mvnBoxTailCDF
        (fun r : Fin k.1 ↦
          gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
        (fun r : Fin k.1 ↦
          gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
        (gaussLowerThreshold ε σ (gaussDist f x x_enum k))
        (gaussCovMatrix1 f x x_enum k) +
      mvnBoxTailCDF
        (fun r : Fin k.1 ↦
          gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
        (fun r : Fin k.1 ↦
          gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
        (-gaussUpperThreshold ε σ (gaussDist f x x_enum k))
        (gaussCovMatrix2 f x x_enum k) := by
  rw [law_gaussianBadRegion_inter_compl_eq_simplified hε hσ hf k]
  let a : Fin k.1 → ℝ := fun r ↦
    gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩)
  let b : Fin k.1 → ℝ := fun r ↦
    gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩)
  let c₁ : ℝ := gaussLowerThreshold ε σ (gaussDist f x x_enum k)
  let c₂ : ℝ := -gaussUpperThreshold ε σ (gaussDist f x x_enum k)
  have hlast1 : 0 < gaussCovMatrix1 f x x_enum k (Fin.last k.1) (Fin.last k.1) := by
    have hdiag := gaussCovMatrix1_diag (f := f) (x := x) (x_enum := x_enum) (k := k)
      (r := Fin.last k.1) (hf k)
    linarith
  have hlast2 : 0 < gaussCovMatrix2 f x x_enum k (Fin.last k.1) (Fin.last k.1) := by
    have hdiag := (gaussCovMatrix2_entries f x x_enum k).2.2.2 (hf k)
    linarith
  rw [mvnBoxTailCDF_eq_lt a b c₁ (posSemidef_gaussCovMatrix1 f x x_enum k) hlast1,
    mvnBoxTailCDF_eq_lt a b c₂ (posSemidef_gaussCovMatrix2 f x x_enum k) hlast2,
    ← map_gaussStdN_prefix_eq_multivariateGaussian1 f x x_enum k,
    ← map_gaussStdN_signed_prefix_eq_multivariateGaussian2 f x x_enum k]
  let E₁ : Set (EuclideanSpace ℝ (Fin (k.1 + 1))) :=
    {z | (∀ r : Fin k.1, z r.castSucc ∈ Set.Icc (a r) (b r)) ∧ z (Fin.last k.1) < c₁}
  let E₂ : Set (EuclideanSpace ℝ (Fin (k.1 + 1))) :=
    {z | (∀ r : Fin k.1, z r.castSucc ∈ Set.Icc (a r) (b r)) ∧ z (Fin.last k.1) < c₂}
  have hmE₁ : MeasurableSet E₁ := measurableSet_boxTailLt a b c₁
  have hmE₂ : MeasurableSet E₂ := measurableSet_boxTailLt a b c₂
  have hmY₁ : Measurable
      (fun u : unitInterval ↦ (EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm
        fun r ↦ gaussStdN f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩ u) :=
    ((EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm.continuous.measurable).comp
      (measurable_pi_iff.mpr fun r ↦
        ((continuous_id.inner continuous_const).measurable).comp
          (measurable_stdNormalSeed q))
  have hmY₂ : Measurable
      (fun u : unitInterval ↦ (EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm fun r ↦
        if r = Fin.last k.1 then -gaussStdN f x x_enum k u
        else gaussStdN f x x_enum ⟨r.1, Nat.lt_of_lt_of_le r.2 k.2⟩ u) :=
    ((EuclideanSpace.equiv (Fin (k.1 + 1)) ℝ).symm.continuous.measurable).comp
      (measurable_pi_iff.mpr fun r ↦ by
        split_ifs
        · exact (((continuous_id.inner continuous_const).measurable).comp
            (measurable_stdNormalSeed q)).neg
        · exact ((continuous_id.inner continuous_const).measurable).comp
            (measurable_stdNormalSeed q))
  rw [map_measureReal_apply hmY₁ hmE₁, map_measureReal_apply hmY₂ hmE₂]
  congr 2
  · ext u
    simp only [E₁, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      PiLp.continuousLinearEquiv_symm_apply, Fin.val_last]
    have hk_eq : (⟨k.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self k.1) k.2⟩ : Fin p) = k :=
      Fin.ext rfl
    rw [hk_eq, and_comm]
    refine and_congr_left fun _ ↦ ?_
    constructor
    · intro h r
      exact h ⟨r.1, r.2.trans k.2⟩ r.2
    · intro h j hj
      exact h ⟨j.1, hj⟩
  · ext u
    simp only [E₂, c₂, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      PiLp.continuousLinearEquiv_symm_apply, Fin.castSucc_ne_last, ↓reduceIte, neg_lt_neg_iff]
    rw [and_comm]
    refine and_congr_left fun _ ↦ ?_
    constructor
    · intro h r
      exact h ⟨r.1, r.2.trans k.2⟩ r.2
    · intro h j hj
      exact h ⟨j.1, hj⟩

/-- Exact closed-form probability of the union of Gaussian bad regions
$\bigcup_{k} S^\delta_{x, x_k}$ in terms of zero-mean multivariate normal box-tail CDFs. -/
theorem law_iUnion_gaussianBadRegion_eq_sum_mvnBoxTailCDF
    {f : X₀ → EuclideanSpace ℝ (Fin q)} {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    {x : X₀} {x_enum : Fin p → X₀} (hf : ∀ j : Fin p, f x ≠ f (x_enum j)) :
    ((gaussianMechanism f σ).law x).real
        (⋃ k : Fin p, InformationTheory.gaussianBadRegion ε (f x) (f (x_enum k)) σ) =
      ∑ k : Fin p,
        (mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (gaussLowerThreshold ε σ (gaussDist f x x_enum k))
          (gaussCovMatrix1 f x x_enum k) +
        mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (-gaussUpperThreshold ε σ (gaussDist f x x_enum k))
          (gaussCovMatrix2 f x x_enum k)) := by
  rw [measureReal_iUnion_eq_sum_inter_compl ((gaussianMechanism f σ).law x) p
    (fun k ↦ InformationTheory.measurableSet_gaussianBadRegion ε (f x) (f (x_enum k)) σ)]
  exact Finset.sum_congr rfl fun k _ ↦
    law_gaussianBadRegion_inter_compl_eq_mvnBoxTailCDF hε hσ hf k

/-- Union measure equivalence between canonical `minimalBadRegion` and `gaussianBadRegion` for
`gaussianMechanism f σ` ($\sigma > 0$). -/
theorem law_iUnion_minimalBadRegion_eq_iUnion_gaussianBadRegion
    (f : X₀ → EuclideanSpace ℝ (Fin q)) (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : X₀) (x_enum : Fin p → X₀) :
    ((gaussianMechanism f σ).law x).real
        (⋃ k : Fin p, InformationTheory.minimalBadRegion ε
          ((gaussianMechanism f σ).law x) ((gaussianMechanism f σ).law (x_enum k))) =
      ((gaussianMechanism f σ).law x).real
        (⋃ k : Fin p, InformationTheory.gaussianBadRegion ε (f x) (f (x_enum k)) σ) := by
  simp_rw [law_gaussianMechanism_eq_isotropicGaussian]
  let μ := InformationTheory.isotropicGaussian (f x) σ
  have habs : μ ≪ volume := by
    change InformationTheory.isotropicGaussian (f x) σ ≪ volume
    rw [InformationTheory.isotropicGaussian_eq_withDensity hσ (f x)]
    exact withDensity_absolutelyContinuous _ _
  have hreal_eq : ∀ (y : X₀) (S : Set (EuclideanSpace ℝ (Fin q))),
      (InformationTheory.isotropicGaussian (f y) σ).real S =
        ∫ v in S, InformationTheory.isotropicGaussianPDFReal (f y) σ v ∂volume := fun y S ↦ by
    rw [← law_gaussianMechanism_eq_isotropicGaussian f σ y]
    exact law_gaussianMechanism_real_eq_setIntegral_isotropicGaussianPDFReal f hσ y S
  have hint_eq : ∀ (y : X₀) (S : Set (EuclideanSpace ℝ (Fin q))),
      IntegrableOn (InformationTheory.isotropicGaussianPDFReal (f y) σ) S volume := fun y S ↦ by
    have hlaw_eq : InformationTheory.isotropicGaussian (f y) σ =
        volume.withDensity (fun v ↦ ENNReal.ofReal
          (InformationTheory.isotropicGaussianPDFReal (f y) σ v)) :=
      InformationTheory.isotropicGaussian_eq_withDensity hσ (f y)
    have hrn : (InformationTheory.isotropicGaussian (f y) σ).rnDeriv volume =ᵐ[volume]
        fun v ↦ ENNReal.ofReal (InformationTheory.isotropicGaussianPDFReal (f y) σ v) := by
      rw [hlaw_eq]
      exact Measure.rnDeriv_withDensity volume
        (InformationTheory.measurable_isotropicGaussianPDFReal (f y) σ).ennreal_ofReal
    have hint_rn : IntegrableOn
        (fun v ↦ ((InformationTheory.isotropicGaussian (f y) σ).rnDeriv volume v).toReal)
        S volume :=
      Measure.integrableOn_toReal_rnDeriv
        (measure_ne_top (InformationTheory.isotropicGaussian (f y) σ) S)
    refine hint_rn.congr (ae_restrict_of_ae (hrn.mono fun v hv ↦ ?_))
    dsimp only
    rw [hv, ENNReal.toReal_ofReal (InformationTheory.isotropicGaussianPDFReal_nonneg (f y) σ v)]
  have hnull_of_strict : ∀ (E : Set (EuclideanSpace ℝ (Fin q))) (hEm : MeasurableSet E)
      (g₁ g₂ : EuclideanSpace ℝ (Fin q) → ℝ)
      (hg₁ : IntegrableOn g₁ E volume) (hg₂ : IntegrableOn g₂ E volume)
      (hlt : ∀ v ∈ E, g₁ v < g₂ v)
      (hle : ∫ v in E, g₂ v ∂volume ≤ ∫ v in E, g₁ v ∂volume),
      volume E = 0 := fun E hEm g₁ g₂ hg₁ hg₂ hlt hle ↦ by
    have hnonneg : ∀ᵐ v ∂(volume.restrict E), 0 ≤ g₂ v - g₁ v :=
      ae_restrict_of_forall_mem hEm fun v hv ↦ sub_nonneg.mpr (hlt v hv).le
    have hint_zero : ∫ v, (g₂ v - g₁ v) ∂(volume.restrict E) = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hnonneg)
      rw [integral_sub hg₂ hg₁]
      exact sub_nonpos.mpr hle
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hg₂.sub hg₁)).mp hint_zero
    have hae_false : ∀ᵐ v ∂(volume.restrict E), False := by
      filter_upwards [ae_restrict_mem hEm, hae_zero] with v hv hzero
      exact (sub_pos.mpr (hlt v hv)).ne' hzero
    rw [ae_iff] at hae_false
    simpa [Measure.restrict_apply_univ] using hae_false
  have hae_each : ∀ k : Fin p, ∀ᵐ v ∂μ,
      (v ∈ InformationTheory.minimalBadRegion ε μ
          (InformationTheory.isotropicGaussian (f (x_enum k)) σ) ↔
        v ∈ InformationTheory.gaussianBadRegion ε (f x) (f (x_enum k)) σ) := by
    intro k
    let μ' := InformationTheory.isotropicGaussian (f (x_enum k)) σ
    let A := InformationTheory.minimalBadRegion ε μ μ'
    let B := InformationTheory.gaussianBadRegion ε (f x) (f (x_enum k)) σ
    have hAm : MeasurableSet A := InformationTheory.measurableSet_minimalBadRegion ε μ μ'
    have hBad : InformationTheory.IsProbabilisticBadRegion ε μ μ' A :=
      InformationTheory.isProbabilisticBadRegion_minimalBadRegion ε μ μ'
    have hp_m : Measurable (InformationTheory.isotropicGaussianPDFReal (f x) σ) :=
      InformationTheory.measurable_isotropicGaussianPDFReal (f x) σ
    have hq_m : Measurable (InformationTheory.isotropicGaussianPDFReal (f (x_enum k)) σ) :=
      InformationTheory.measurable_isotropicGaussianPDFReal (f (x_enum k)) σ
    let B₁ : Set (EuclideanSpace ℝ (Fin q)) :=
      {v | InformationTheory.isotropicGaussianPDFReal (f x) σ v <
        Real.exp (-ε) * InformationTheory.isotropicGaussianPDFReal (f (x_enum k)) σ v}
    let B₂ : Set (EuclideanSpace ℝ (Fin q)) :=
      {v | Real.exp ε * InformationTheory.isotropicGaussianPDFReal (f (x_enum k)) σ v <
        InformationTheory.isotropicGaussianPDFReal (f x) σ v}
    have hB₁m : MeasurableSet B₁ := measurableSet_lt hp_m (hq_m.const_mul (Real.exp (-ε)))
    have hB₂m : MeasurableSet B₂ := measurableSet_lt (hq_m.const_mul (Real.exp ε)) hp_m
    have hB_eq : B = B₁ ∪ B₂ := (gaussianBadRegion_eq_density_violation f ε hσ x (x_enum k)).1
    have hE₁_null : volume (B₁ \ A) = 0 := by
      have hE₁m : MeasurableSet (B₁ \ A) := hB₁m.diff hAm
      have hle := hBad.exp_neg_mul_le hE₁m
      have hsdiff : (B₁ \ A) \ A = B₁ \ A := by ext v; simp only [Set.mem_sdiff]; tauto
      rw [hsdiff, hreal_eq x (B₁ \ A), hreal_eq (x_enum k) (B₁ \ A), ← integral_const_mul] at hle
      exact hnull_of_strict (B₁ \ A) hE₁m
        (InformationTheory.isotropicGaussianPDFReal (f x) σ)
        (fun v ↦ Real.exp (-ε) * InformationTheory.isotropicGaussianPDFReal (f (x_enum k)) σ v)
        (hint_eq x (B₁ \ A)) ((hint_eq (x_enum k) (B₁ \ A)).const_mul (Real.exp (-ε)))
        (fun v hv ↦ hv.1) hle
    have hE₂_null : volume (B₂ \ A) = 0 := by
      have hE₂m : MeasurableSet (B₂ \ A) := hB₂m.diff hAm
      have hle := hBad.le_exp_mul hE₂m
      have hsdiff : (B₂ \ A) \ A = B₂ \ A := by ext v; simp only [Set.mem_sdiff]; tauto
      rw [hsdiff, hreal_eq x (B₂ \ A), hreal_eq (x_enum k) (B₂ \ A), ← integral_const_mul] at hle
      exact hnull_of_strict (B₂ \ A) hE₂m
        (fun v ↦ Real.exp ε * InformationTheory.isotropicGaussianPDFReal (f (x_enum k)) σ v)
        (InformationTheory.isotropicGaussianPDFReal (f x) σ)
        ((hint_eq (x_enum k) (B₂ \ A)).const_mul (Real.exp ε)) (hint_eq x (B₂ \ A))
        (fun v hv ↦ hv.1) hle
    have hBA_vol : volume (B \ A) = 0 := by
      rw [hB_eq, Set.union_sdiff_distrib]
      exact measure_union_null hE₁_null hE₂_null
    have hBA_null : μ (B \ A) = 0 := habs hBA_vol
    have hBA_real : μ.real (B \ A) = 0 := by simp [Measure.real, hBA_null]
    have hBm : MeasurableSet B :=
      InformationTheory.measurableSet_gaussianBadRegion ε (f x) (f (x_enum k)) σ
    have heq_real : μ.real A = μ.real B :=
      InformationTheory.measureReal_minimalBadRegion_eq_gaussianBadRegion ε hσ (f x) (f (x_enum k))
    have hsp1 := measureReal_sdiff_add_inter (μ := μ) (s := A) hBm (measure_ne_top μ A)
    have hsp2 := measureReal_sdiff_add_inter (μ := μ) (s := B) hAm (measure_ne_top μ B)
    rw [Set.inter_comm] at hsp2
    have hAB_real : μ.real (A \ B) = 0 := by linarith
    have hAB_null : μ (A \ B) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hAB_real).resolve_right (measure_ne_top μ (A \ B))
    have h1 : ∀ᵐ v ∂μ, v ∉ A \ B := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact hAB_null
    have h2 : ∀ᵐ v ∂μ, v ∉ B \ A := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact hBA_null
    filter_upwards [h1, h2] with v hv1 hv2
    exact ⟨fun h ↦ by_contra fun hn ↦ hv1 ⟨h, hn⟩, fun h ↦ by_contra fun hn ↦ hv2 ⟨h, hn⟩⟩
  refine measureReal_congr ?_
  have hall := ae_all_iff.mpr hae_each
  filter_upwards [hall] with v hv
  simp only [Set.mem_iUnion]
  exact exists_congr fun k ↦ hv k

/-- Exact closed-form probability of the union of canonical Radon–Nikodym minimal bad regions
in terms of zero-mean multivariate normal box-tail CDFs. -/
theorem law_iUnion_minimalBadRegion_eq_sum_mvnBoxTailCDF
    {f : X₀ → EuclideanSpace ℝ (Fin q)} {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    {x : X₀} {x_enum : Fin p → X₀} (hf : ∀ j : Fin p, f x ≠ f (x_enum j)) :
    ((gaussianMechanism f σ).law x).real
        (⋃ k : Fin p, InformationTheory.minimalBadRegion ε
          ((gaussianMechanism f σ).law x) ((gaussianMechanism f σ).law (x_enum k))) =
      ∑ k : Fin p,
        (mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (gaussLowerThreshold ε σ (gaussDist f x x_enum k))
          (gaussCovMatrix1 f x x_enum k) +
        mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (-gaussUpperThreshold ε σ (gaussDist f x x_enum k))
          (gaussCovMatrix2 f x x_enum k)) := by
  rw [law_iUnion_minimalBadRegion_eq_iUnion_gaussianBadRegion f ε hσ x x_enum,
    law_iUnion_gaussianBadRegion_eq_sum_mvnBoxTailCDF hε hσ hf]

/-- Active index subset $\{j \in \{0, \dots, p - 1\} \mid f(x) \ne f(x_j)\}$ where query outputs
differ. -/
noncomputable def gaussActiveIndices (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) : Finset (Fin p) :=
  @Finset.filter (Fin p) (fun j ↦ f x ≠ f (x_enum j))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Unfolding formula for `gaussActiveIndices`. -/
theorem gaussActiveIndices_def (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) :
    gaussActiveIndices f x x_enum =
      @Finset.filter (Fin p) (fun j ↦ f x ≠ f (x_enum j))
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

/-- Membership characterization for `gaussActiveIndices`. -/
@[simp] theorem mem_gaussActiveIndices_iff (f : X₀ → EuclideanSpace ℝ (Fin q)) (x : X₀)
    (x_enum : Fin p → X₀) (j : Fin p) :
    j ∈ gaussActiveIndices f x x_enum ↔ f x ≠ f (x_enum j) := by
  rw [gaussActiveIndices_def, @Finset.mem_filter]
  simp

/-- Unfiltered closed-form union probability for `gaussianBadRegion`: for any enumeration
`x_enum : Fin p → X₀` (even if $f(x) = f(x_j)$ for some $j$), filtering to `gaussActiveIndices`
yields the exact multivariate normal box-tail CDF sum. -/
theorem law_iUnion_gaussianBadRegion_eq_sum_mvnBoxTailCDF_filter
    (f : X₀ → EuclideanSpace ℝ (Fin q)) {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    (x : X₀) (x_enum : Fin p → X₀) :
    let S_ne := gaussActiveIndices f x x_enum
    let x_act : Fin S_ne.card → X₀ := fun k ↦ x_enum (S_ne.orderEmbOfFin rfl k)
    ((gaussianMechanism f σ).law x).real
        (⋃ k : Fin p, InformationTheory.gaussianBadRegion ε (f x) (f (x_enum k)) σ) =
      ∑ k : Fin S_ne.card,
        (mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_act ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_act ⟨r.1, r.2.trans k.2⟩))
          (gaussLowerThreshold ε σ (gaussDist f x x_act k))
          (gaussCovMatrix1 f x x_act k) +
        mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_act ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_act ⟨r.1, r.2.trans k.2⟩))
          (-gaussUpperThreshold ε σ (gaussDist f x x_act k))
          (gaussCovMatrix2 f x x_act k)) := by
  intro S_ne x_act
  have hunion_eq : (⋃ k : Fin p, InformationTheory.gaussianBadRegion ε (f x) (f (x_enum k)) σ) =
      ⋃ k : Fin S_ne.card, InformationTheory.gaussianBadRegion ε (f x) (f (x_act k)) σ := by
    ext v
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨S_ne.orderEmbOfFin rfl k, hk⟩⟩
    by_cases hfj : f x = f (x_enum j)
    · rw [hfj, InformationTheory.gaussianBadRegion_self hε] at hj
      exact False.elim hj
    · have hj_mem : j ∈ S_ne := (mem_gaussActiveIndices_iff f x x_enum j).mpr hfj
      have hj_range : j ∈ Set.range (S_ne.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj_mem
      rcases hj_range with ⟨k, rfl⟩
      exact ⟨k, hj⟩
  have hf_act : ∀ k : Fin S_ne.card, f x ≠ f (x_act k) := fun k ↦
    (mem_gaussActiveIndices_iff f x x_enum _).mp (S_ne.orderEmbOfFin_mem rfl k)
  rw [hunion_eq, law_iUnion_gaussianBadRegion_eq_sum_mvnBoxTailCDF hε hσ hf_act]

/-- Unfiltered closed-form union probability on canonical `minimalBadRegion`s. -/
theorem law_iUnion_minimalBadRegion_eq_sum_mvnBoxTailCDF_filter
    (f : X₀ → EuclideanSpace ℝ (Fin q)) {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    (x : X₀) (x_enum : Fin p → X₀) :
    let S_ne := gaussActiveIndices f x x_enum
    let x_act : Fin S_ne.card → X₀ := fun k ↦ x_enum (S_ne.orderEmbOfFin rfl k)
    ((gaussianMechanism f σ).law x).real
        (⋃ k : Fin p, InformationTheory.minimalBadRegion ε
          ((gaussianMechanism f σ).law x) ((gaussianMechanism f σ).law (x_enum k))) =
      ∑ k : Fin S_ne.card,
        (mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_act ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_act ⟨r.1, r.2.trans k.2⟩))
          (gaussLowerThreshold ε σ (gaussDist f x x_act k))
          (gaussCovMatrix1 f x x_act k) +
        mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_act ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_act ⟨r.1, r.2.trans k.2⟩))
          (-gaussUpperThreshold ε σ (gaussDist f x x_act k))
          (gaussCovMatrix2 f x x_act k)) := by
  intro S_ne x_act
  rw [law_iUnion_minimalBadRegion_eq_iUnion_gaussianBadRegion f ε hσ x x_enum]
  exact law_iUnion_gaussianBadRegion_eq_sum_mvnBoxTailCDF_filter f hε hσ x x_enum

end ExactMultivariateGaussianFormula

section EndToEndFailureBound

variable {Ω : Type*} {n m q p : ℕ}

/-- Exact closed-form probability of Section 4's `unionBadRegion` $S_x^\delta$ under the Gaussian
mechanism (`\label{eq:exactGaussianFormula}`) for any enumeration `x_enum` of
$X(I_i^c \cap \mathcal{A})$ with $f(x) \ne f(x_k)$. -/
theorem law_unionBadRegion_gaussianMechanism_eq_sum_mvnBoxTailCDF
    {X : Ω → PopulationDataset n m} {i : Fin n} {xminus : Finset (Fin n)}
    {f : PopulationDataset n m → EuclideanSpace ℝ (Fin q)} {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    {x : PopulationDataset n m} {x_enum : Fin p → PopulationDataset n m}
    (hrange : Set.range x_enum = X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (hf : ∀ k : Fin p, f x ≠ f (x_enum k)) :
    ((gaussianMechanism f σ).law x).real
        (unionBadRegion ε (gaussianMechanism f σ) X i xminus x) =
      ∑ k : Fin p,
        (mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (gaussLowerThreshold ε σ (gaussDist f x x_enum k))
          (gaussCovMatrix1 f x x_enum k) +
        mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (-gaussUpperThreshold ε σ (gaussDist f x x_enum k))
          (gaussCovMatrix2 f x x_enum k)) := by
  have hunion : unionBadRegion ε (gaussianMechanism f σ) X i xminus x =
      ⋃ k : Fin p, InformationTheory.minimalBadRegion ε
        ((gaussianMechanism f σ).law x) ((gaussianMechanism f σ).law (x_enum k)) := by
    rw [unionBadRegion_def, ← hrange, Set.biUnion_range]
  rw [hunion, law_iUnion_minimalBadRegion_eq_sum_mvnBoxTailCDF hε hσ hf]

/-- End-to-end Gaussian failure-probability bound (`failingRisk.tex` L108–111): the probability
under $P_x$ that $\mathscr{R}(t)$ violates the posterior-to-prior ratio bounds is bounded above by
the closed-form multivariate normal box-tail CDF sum `\eqref{eq:exactGaussianFormula}`. -/
theorem law_posteriorToPriorRatio_failure_gaussianMechanism_le_sum_mvnBoxTailCDF
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → PopulationDataset n m} (hX : Measurable X)
    (hm : 1 ≤ m) {i : Fin n} {xminus : Finset (Fin n)} (hi : i ∉ xminus)
    (hcard : xminus.card = m - 1)
    (hinc : 0 < P.real (inclusionEvent X i ∩ auxEvent X xminus))
    (hcompl : 0 < P.real ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    {f : PopulationDataset n m → EuclideanSpace ℝ (Fin q)} {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    {x : PopulationDataset n m} (hx : x ∈ X '' (inclusionEvent X i ∩ auxEvent X xminus))
    {x_enum : Fin p → PopulationDataset n m}
    (hrange : Set.range x_enum = X '' ((inclusionEvent X i)ᶜ ∩ auxEvent X xminus))
    (hf : ∀ k : Fin p, f x ≠ f (x_enum k)) :
    ((gaussianMechanism f σ).law x).real
        {t : EuclideanSpace ℝ (Fin q) |
          ¬ (pdpRatioLowerBound (priorInclusionProb P X i xminus) ε ≤
              posteriorToPriorRatio P X (gaussianMechanism f σ) volume i xminus t ∧
            posteriorToPriorRatio P X (gaussianMechanism f σ) volume i xminus t ≤
              pdpRatioUpperBound (priorInclusionProb P X i xminus) ε)} ≤
      ∑ k : Fin p,
        (mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (gaussLowerThreshold ε σ (gaussDist f x x_enum k))
          (gaussCovMatrix1 f x x_enum k) +
        mvnBoxTailCDF
          (fun r : Fin k.1 ↦
            gaussLowerThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (fun r : Fin k.1 ↦
            gaussUpperThreshold ε σ (gaussDist f x x_enum ⟨r.1, r.2.trans k.2⟩))
          (-gaussUpperThreshold ε σ (gaussDist f x x_enum k))
          (gaussCovMatrix2 f x x_enum k)) := by
  have hdom : ∀ x' : PopulationDataset n m, (gaussianMechanism f σ).law x' ≪ volume := fun x' ↦ by
    rw [law_gaussianMechanism_eq_isotropicGaussian f σ x']
    exact InformationTheory.absolutelyContinuous_isotropicGaussian_volume hσ (f x')
  have hle := law_posteriorToPriorRatio_failure_le_biUnion P hX hm hi hcard hinc hcompl
    (gaussianMechanism f σ) ε volume hdom hx fun x' _ ↦
      InformationTheory.isProbabilisticBadRegion_minimalBadRegion ε
        ((gaussianMechanism f σ).law x) ((gaussianMechanism f σ).law x')
  rw [← unionBadRegion_def,
    law_unionBadRegion_gaussianMechanism_eq_sum_mvnBoxTailCDF hε hσ hrange hf] at hle
  exact hle

end EndToEndFailureBound

end Papers.arxiv_2608_30473

end
