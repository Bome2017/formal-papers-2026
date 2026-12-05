module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "A Smooth Nonnegatively Curved
   Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2", arXiv:2609.27898,
   https://arxiv.org/abs/2609.27898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.QuantitativeSard.SharpExamples
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson

/-!
# Self-Similar Cantor Set of Hausdorff Dimension 1/2

This module formalizes the self-similar Cantor set $C \subset [0, 1]$ with contraction ratio $1/4$,
its centered and rescaled copy $E = \frac{1}{8}(C - \frac{1}{2}) \subset [-1/16, 1/16]$, and the
general contraction-ratio family $K_\rho$ for $\rho \in (0, 1/2)$ with prescribed Hausdorff
dimension $\alpha \in (0, 1)$ via $\rho = 2^{-1/\alpha}$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27898

open scoped Pointwise NNReal ENNReal

/-! ### Definitions -/

/-- The binary self-similar Cantor set $K_\rho \subseteq [0, 1]$ with contraction ratio $\rho$. -/
def cantorSetRatio (ρ : ℝ) : Set ℝ :=
  selfSimilarCantorSet ρ

/-- Definitional unfolding of `cantorSetRatio`. -/
theorem cantorSetRatio_def (ρ : ℝ) : cantorSetRatio ρ = selfSimilarCantorSet ρ := by rfl

/-- The quarter-ratio self-similar Cantor set $C \subseteq [0, 1]$ satisfying
$C = \frac{1}{4} C \cup (\frac{3}{4} + \frac{1}{4} C)$. -/
def cantorQuarter : Set ℝ :=
  selfSimilarCantorSet (1 / 4)

/-- Definitional unfolding of `cantorQuarter`. -/
theorem cantorQuarter_def : cantorQuarter = selfSimilarCantorSet (1 / 4) := by rfl

/-- The centered and rescaled Cantor set $\frac{1}{8}(K_\rho - \frac{1}{2}) \subseteq
[-1/16, 1/16]$. -/
def scaledCantorSet (ρ : ℝ) : Set ℝ :=
  (fun x : ℝ ↦ (1 / 8 : ℝ) * (x - 1 / 2)) '' selfSimilarCantorSet ρ

/-- Definitional unfolding of `scaledCantorSet`. -/
theorem scaledCantorSet_def (ρ : ℝ) :
    scaledCantorSet ρ = (fun x : ℝ ↦ (1 / 8 : ℝ) * (x - 1 / 2)) '' selfSimilarCantorSet ρ := by
  rfl

/-- Membership characterization of `scaledCantorSet` in terms of the inverse affine map. -/
@[simp]
theorem mem_scaledCantorSet_iff {ρ y : ℝ} :
    y ∈ scaledCantorSet ρ ↔ 8 * y + 1 / 2 ∈ selfSimilarCantorSet ρ := by
  rw [scaledCantorSet_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    convert hx using 1
    ring
  · intro hy
    refine ⟨8 * y + 1 / 2, hy, ?_⟩
    ring

/-- Existential membership characterization of `scaledCantorSet`. -/
theorem mem_scaledCantorSet_iff_exists {ρ y : ℝ} :
    y ∈ scaledCantorSet ρ ↔ ∃ x ∈ selfSimilarCantorSet ρ, (1 / 8 : ℝ) * (x - 1 / 2) = y := by
  rfl

/-- The centered and rescaled quarter-ratio Cantor set
$E = \frac{1}{8}(C - \frac{1}{2}) \subseteq [-1/16, 1/16]$. -/
def cantorE : Set ℝ :=
  scaledCantorSet (1 / 4)

/-- Definitional unfolding of `cantorE`. -/
theorem cantorE_def : cantorE = scaledCantorSet (1 / 4) := by rfl

/-- The contraction ratio $\lambda = 2^{-1/\alpha}$ realizing Hausdorff dimension $\alpha \in
(0, 1)$. -/
def cantorRatioOfDim (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / α))

/-- Definitional unfolding of `cantorRatioOfDim`. -/
theorem cantorRatioOfDim_def (α : ℝ) : cantorRatioOfDim α = (2 : ℝ) ^ (-(1 / α)) := by rfl

/-- The explicit affine bijection $x \mapsto \frac{1}{8}(x - \frac{1}{2})$ from
`selfSimilarCantorSet ρ` onto `scaledCantorSet ρ`. -/
def cantorToScaled (ρ : ℝ) (x : selfSimilarCantorSet ρ) : scaledCantorSet ρ :=
  ⟨(1 / 8 : ℝ) * (x.1 - 1 / 2), mem_scaledCantorSet_iff_exists.mpr ⟨x.1, x.2, rfl⟩⟩

/-- Definitional unfolding of `cantorToScaled`. -/
theorem cantorToScaled_def (ρ : ℝ) :
    cantorToScaled ρ =
      fun x ↦ ⟨(1 / 8 : ℝ) * (x.1 - 1 / 2),
        mem_scaledCantorSet_iff_exists.mpr ⟨x.1, x.2, rfl⟩⟩ := by
  rfl

/-- Underlying real value of `cantorToScaled`. -/
@[simp]
theorem cantorToScaled_coe (ρ : ℝ) (x : selfSimilarCantorSet ρ) :
    (cantorToScaled ρ x : ℝ) = (1 / 8 : ℝ) * ((x : ℝ) - 1 / 2) := by
  rfl

/-- The explicit affine equivalence between `selfSimilarCantorSet ρ` and `scaledCantorSet ρ`. -/
def cantorToScaledEquiv (ρ : ℝ) : selfSimilarCantorSet ρ ≃ scaledCantorSet ρ where
  toFun := cantorToScaled ρ
  invFun y := ⟨8 * y.1 + 1 / 2, mem_scaledCantorSet_iff.mp y.2⟩
  left_inv x := by
    ext
    simp only [cantorToScaled_coe]
    ring
  right_inv y := by
    ext
    simp only [cantorToScaled_coe]
    ring

/-- Forward evaluation of `cantorToScaledEquiv`. -/
@[simp]
theorem cantorToScaledEquiv_apply (ρ : ℝ) (x : selfSimilarCantorSet ρ) :
    cantorToScaledEquiv ρ x = cantorToScaled ρ x := by
  rfl

/-- Underlying real value of the inverse of `cantorToScaledEquiv`. -/
@[simp]
theorem cantorToScaledEquiv_symm_coe (ρ : ℝ) (y : scaledCantorSet ρ) :
    ((cantorToScaledEquiv ρ).symm y : ℝ) = 8 * (y : ℝ) + 1 / 2 := by
  rfl

/-! ### Self-similar IFS characterization and uniqueness -/

private lemma summable_cantorTerm {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : ℕ → Bool) :
    Summable (fun k : ℕ ↦ if s k then (1 - ρ) * ρ ^ k else 0) :=
  Summable.of_nonneg_of_le
    (fun k ↦ by
      split_ifs
      · exact mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ₀ k)
      · rfl)
    (fun k ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ₀ k))
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (1 - ρ))

private lemma selfSimilarCantorEval_shift {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : ℕ → Bool) :
    selfSimilarCantorEval ρ s =
      (if s 0 then 1 - ρ else 0) + ρ * selfSimilarCantorEval ρ (fun k ↦ s (k + 1)) := by
  rw [selfSimilarCantorEval_def, (summable_cantorTerm hρ₀ hρ₁ s).tsum_eq_zero_add]
  congr 1
  · simp
  · rw [selfSimilarCantorEval_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    cases s (k + 1)
    · simp
    · simp only [↓reduceIte, pow_succ]
      ring

/-- For $0 \le \rho < 1$, `selfSimilarCantorSet ρ` satisfies the two-branch self-similar IFS
equation $K_\rho = \rho K_\rho \cup ((1 - \rho) + \rho K_\rho)$. -/
theorem selfSimilarCantorSet_ifs_eq {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    selfSimilarCantorSet ρ =
      (fun x ↦ ρ * x) '' selfSimilarCantorSet ρ ∪
        (fun x ↦ (1 - ρ) + ρ * x) '' selfSimilarCantorSet ρ := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    rw [selfSimilarCantorEval_shift hρ₀ hρ₁ s]
    cases hs : s 0
    · left
      refine ⟨selfSimilarCantorEval ρ (fun k ↦ s (k + 1)), ⟨fun k ↦ s (k + 1), rfl⟩, ?_⟩
      simp
    · right
      refine ⟨selfSimilarCantorEval ρ (fun k ↦ s (k + 1)), ⟨fun k ↦ s (k + 1), rfl⟩, ?_⟩
      simp
  · rintro (⟨x, ⟨t, rfl⟩, rfl⟩ | ⟨x, ⟨t, rfl⟩, rfl⟩)
    · refine ⟨fun k ↦ match k with | 0 => false | k + 1 => t k, ?_⟩
      rw [selfSimilarCantorEval_shift hρ₀ hρ₁]
      simp
    · refine ⟨fun k ↦ match k with | 0 => true | k + 1 => t k, ?_⟩
      rw [selfSimilarCantorEval_shift hρ₀ hρ₁]
      simp

/-- For $0 \le \rho < 1$, `selfSimilarCantorSet ρ` is compact. -/
theorem isCompact_selfSimilarCantorSet {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    IsCompact (selfSimilarCantorSet ρ) := by
  rw [selfSimilarCantorSet_def]
  exact isCompact_range (continuous_selfSimilarCantorEval hρ₀ hρ₁)

/-- For $0 \le \rho < 1$, `selfSimilarCantorSet ρ` is closed. -/
theorem isClosed_selfSimilarCantorSet {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    IsClosed (selfSimilarCantorSet ρ) :=
  (isCompact_selfSimilarCantorSet hρ₀ hρ₁).isClosed

/-- `selfSimilarCantorSet ρ` is nonempty for every $\rho \in \mathbb{R}$. -/
theorem nonempty_selfSimilarCantorSet (ρ : ℝ) : (selfSimilarCantorSet ρ).Nonempty :=
  ⟨0, zero_mem_selfSimilarCantorSet ρ⟩

/-- Any nonempty compact solution to $K = \rho K \cup ((1 - \rho) + \rho K)$ for $0 \le \rho < 1$
equals `selfSimilarCantorSet ρ`. -/
theorem eq_selfSimilarCantorSet_of_ifs {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) {K : Set ℝ}
    (hKc : IsCompact K) (hKne : K.Nonempty)
    (hK : K = (fun x ↦ ρ * x) '' K ∪ (fun x ↦ (1 - ρ) + ρ * x) '' K) :
    K = selfSimilarCantorSet ρ := by
  let w : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then ρ * x else (1 - ρ) + ρ * x
  have hw : Dynamics.IsHyperbolicIFSWith ⟨ρ, hρ₀⟩ w :=
    Dynamics.isHyperbolicIFSWith_of_dist_le hρ₀ hρ₁ fun i x y ↦ by
      fin_cases i
      · simp only [w, ↓reduceIte, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hρ₀, le_refl]
      · simp only [w, Nat.one_ne_zero, ↓reduceIte, Real.dist_eq]
        have hsub : (1 - ρ) + ρ * x - ((1 - ρ) + ρ * y) = ρ * (x - y) := by ring
        rw [hsub, abs_mul, abs_of_nonneg hρ₀]
  have hw_ifs : Dynamics.IsHyperbolicIFS w := hw.isHyperbolicIFS
  have hiUnion : ∀ S : Set ℝ,
      (⋃ i : Fin 2, w i '' S) = (fun x ↦ ρ * x) '' S ∪ (fun x ↦ (1 - ρ) + ρ * x) '' S := by
    intro S
    ext z
    simp [Fin.exists_fin_two, w]
  let BK : TopologicalSpace.NonemptyCompacts ℝ := ⟨⟨K, hKc⟩, hKne⟩
  let BC : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨selfSimilarCantorSet ρ, isCompact_selfSimilarCantorSet hρ₀ hρ₁⟩,
      nonempty_selfSimilarCantorSet ρ⟩
  have hBK : BK = hw_ifs.attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq hw_ifs (by simpa [BK, hiUnion] using hK.symm)
  have hBC : BC = hw_ifs.attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq hw_ifs
      (by simpa [BC, hiUnion] using (selfSimilarCantorSet_ifs_eq hρ₀ hρ₁).symm)
  exact congrArg (fun A : TopologicalSpace.NonemptyCompacts ℝ ↦ (A : Set ℝ)) (hBK.trans hBC.symm)

/-- For $0 \le \rho < 1$, there exists a unique nonempty compact subset $K \subseteq \mathbb{R}$
satisfying $K = \rho K \cup ((1 - \rho) + \rho K)$, namely `selfSimilarCantorSet ρ`. -/
theorem existsUnique_compact_nonempty_ifs {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃! K : Set ℝ, IsCompact K ∧ K.Nonempty ∧
      K = (fun x ↦ ρ * x) '' K ∪ (fun x ↦ (1 - ρ) + ρ * x) '' K :=
  ⟨selfSimilarCantorSet ρ,
    ⟨isCompact_selfSimilarCantorSet hρ₀ hρ₁, nonempty_selfSimilarCantorSet ρ,
      selfSimilarCantorSet_ifs_eq hρ₀ hρ₁⟩,
    fun _ ⟨hKc, hKne, hK⟩ ↦ eq_selfSimilarCantorSet_of_ifs hρ₀ hρ₁ hKc hKne hK⟩

/-- The quarter-ratio Cantor set satisfies $C = \frac{1}{4} C \cup (\frac{3}{4} + \frac{1}{4} C)$.
-/
theorem cantorQuarter_ifs_eq :
    cantorQuarter =
      (fun x : ℝ ↦ (1 / 4 : ℝ) * x) '' cantorQuarter ∪
        (fun x : ℝ ↦ (3 / 4 : ℝ) + (1 / 4 : ℝ) * x) '' cantorQuarter := by
  have h := selfSimilarCantorSet_ifs_eq (ρ := 1 / 4) (by norm_num) (by norm_num)
  norm_num at h
  simpa [cantorQuarter_def] using h

/-- Any nonempty compact solution to $K = \frac{1}{4} K \cup (\frac{3}{4} + \frac{1}{4} K)$ equals
`cantorQuarter`. -/
theorem eq_cantorQuarter_of_ifs {K : Set ℝ} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hK : K = (fun x : ℝ ↦ (1 / 4 : ℝ) * x) '' K ∪
      (fun x : ℝ ↦ (3 / 4 : ℝ) + (1 / 4 : ℝ) * x) '' K) :
    K = cantorQuarter := by
  rw [cantorQuarter_def]
  refine eq_selfSimilarCantorSet_of_ifs (ρ := 1 / 4) (by norm_num) (by norm_num) hKc hKne ?_
  rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]

/-- Uniqueness of `cantorQuarter` as a nonempty compact fixed point of the quarter-ratio IFS. -/
theorem cantorQuarter_unique_ifs :
    ∃! K : Set ℝ, IsCompact K ∧ K.Nonempty ∧
      K = (fun x : ℝ ↦ (1 / 4 : ℝ) * x) '' K ∪
        (fun x : ℝ ↦ (3 / 4 : ℝ) + (1 / 4 : ℝ) * x) '' K :=
  ⟨cantorQuarter,
    ⟨by rw [cantorQuarter_def]; exact isCompact_selfSimilarCantorSet (by norm_num) (by norm_num),
      by rw [cantorQuarter_def]; exact nonempty_selfSimilarCantorSet _,
      cantorQuarter_ifs_eq⟩,
    fun _ ⟨hKc, hKne, hK⟩ ↦ eq_cantorQuarter_of_ifs hKc hKne hK⟩

/-! ### Symmetry of `selfSimilarCantorSet` -/

/-- Bit-flipping a binary sequence reflects its evaluation across $1/2$:
$\mathrm{eval}_\rho(s) + \mathrm{eval}_\rho(\neg s) = 1$. -/
theorem selfSimilarCantorEval_add_not {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : ℕ → Bool) :
    selfSimilarCantorEval ρ s + selfSimilarCantorEval ρ (fun k ↦ !s k) = 1 := by
  rw [selfSimilarCantorEval_def, selfSimilarCantorEval_def,
    ← (summable_cantorTerm hρ₀ hρ₁ s).tsum_add (summable_cantorTerm hρ₀ hρ₁ (fun k ↦ !s k))]
  have hsum : (∑' k : ℕ, ((if s k then (1 - ρ) * ρ ^ k else 0) +
      (if (!s k) then (1 - ρ) * ρ ^ k else 0))) = ∑' k : ℕ, (1 - ρ) * ρ ^ k := by
    refine tsum_congr fun k ↦ ?_
    cases s k <;> simp
  rw [hsum, tsum_mul_left, tsum_geometric_of_lt_one hρ₀ hρ₁]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hρ₁.ne')

/-- For $0 \le \rho < 1$, `selfSimilarCantorSet ρ` is symmetric under $x \mapsto 1 - x$. -/
theorem one_sub_mem_selfSimilarCantorSet {ρ x : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hx : x ∈ selfSimilarCantorSet ρ) : 1 - x ∈ selfSimilarCantorSet ρ := by
  obtain ⟨s, rfl⟩ := hx
  refine ⟨fun k ↦ !s k, ?_⟩
  linarith [selfSimilarCantorEval_add_not hρ₀ hρ₁ s]

/-- Membership equivalence for reflection $x \mapsto 1 - x$ on `selfSimilarCantorSet ρ`. -/
theorem one_sub_mem_selfSimilarCantorSet_iff {ρ x : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    1 - x ∈ selfSimilarCantorSet ρ ↔ x ∈ selfSimilarCantorSet ρ :=
  ⟨fun h ↦ by simpa using one_sub_mem_selfSimilarCantorSet hρ₀ hρ₁ h,
    one_sub_mem_selfSimilarCantorSet hρ₀ hρ₁⟩

/-! ### Properties of `scaledCantorSet` and bi-Lipschitz equivalence -/

/-- For $0 \le \rho < 1$, `scaledCantorSet ρ` is contained in $[-1/16, 1/16]$. -/
theorem scaledCantorSet_subset_Icc {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    scaledCantorSet ρ ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16) := by
  rintro _ ⟨x, hx, rfl⟩
  have hmem := selfSimilarCantorSet_subset_Icc hρ₀ hρ₁ hx
  constructor <;> linarith [hmem.1, hmem.2]

/-- For $0 \le \rho < 1$, `scaledCantorSet ρ` is compact. -/
theorem isCompact_scaledCantorSet {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    IsCompact (scaledCantorSet ρ) := by
  rw [scaledCantorSet_def]
  exact (isCompact_selfSimilarCantorSet hρ₀ hρ₁).image (by fun_prop)

/-- For $0 \le \rho < 1$, `scaledCantorSet ρ` is closed. -/
theorem isClosed_scaledCantorSet {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    IsClosed (scaledCantorSet ρ) :=
  (isCompact_scaledCantorSet hρ₀ hρ₁).isClosed

/-- `scaledCantorSet ρ` is nonempty for every $\rho \in \mathbb{R}$. -/
theorem nonempty_scaledCantorSet (ρ : ℝ) : (scaledCantorSet ρ).Nonempty :=
  (nonempty_selfSimilarCantorSet ρ).image _

/-- For $0 \le \rho < 1$, membership in `scaledCantorSet ρ` is invariant under negation. -/
theorem neg_mem_scaledCantorSet_iff {ρ x : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    -x ∈ scaledCantorSet ρ ↔ x ∈ scaledCantorSet ρ := by
  rw [mem_scaledCantorSet_iff, mem_scaledCantorSet_iff]
  have hring : 8 * -x + 1 / 2 = 1 - (8 * x + 1 / 2) := by ring
  rw [hring, one_sub_mem_selfSimilarCantorSet_iff hρ₀ hρ₁]

/-- For $0 \le \rho < 1$, `scaledCantorSet ρ` is symmetric under $t \mapsto -t$. -/
theorem neg_scaledCantorSet {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    -scaledCantorSet ρ = scaledCantorSet ρ := by
  ext x
  exact neg_mem_scaledCantorSet_iff hρ₀ hρ₁

/-- The affine map $x \mapsto \frac{1}{8}(x - \frac{1}{2})$ on $\mathbb{R}$ is
$(8, 1/8)$-bi-Lipschitz. -/
theorem biLipschitzWith_cantorScaleMap :
    BiLipschitzWith 8 (1 / 8) (fun x : ℝ ↦ (1 / 8 : ℝ) * (x - 1 / 2)) := by
  rw [biLipschitzWith_iff_dist]
  intro x y
  have hdist : dist ((1 / 8 : ℝ) * (x - 1 / 2)) ((1 / 8 : ℝ) * (y - 1 / 2)) =
      (1 / 8 : ℝ) * dist x y := by
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : (1 / 8 : ℝ) * (x - 1 / 2) - (1 / 8 : ℝ) * (y - 1 / 2) =
        (1 / 8 : ℝ) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num)]
  rw [hdist]
  push_cast
  constructor <;> linarith

/-- The affine map `cantorToScaled ρ` from `selfSimilarCantorSet ρ` to `scaledCantorSet ρ` is
bijective. -/
theorem bijective_cantorToScaled (ρ : ℝ) : Function.Bijective (cantorToScaled ρ) := by
  constructor
  · intro x y hxy
    have hval : (1 / 8 : ℝ) * ((x : ℝ) - 1 / 2) = (1 / 8 : ℝ) * ((y : ℝ) - 1 / 2) :=
      congrArg Subtype.val hxy
    exact Subtype.ext (by linarith)
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The affine bijection `cantorToScaled ρ` is $(8, 1/8)$-bi-Lipschitz. -/
theorem biLipschitzWith_cantorToScaled (ρ : ℝ) :
    BiLipschitzWith 8 (1 / 8) (cantorToScaled ρ) := by
  rw [biLipschitzWith_iff_dist]
  intro x y
  exact (biLipschitzWith_iff_dist.mp biLipschitzWith_cantorScaleMap) x.1 y.1

/-- The affine equivalence `cantorToScaledEquiv ρ` is $(8, 1/8)$-bi-Lipschitz. -/
theorem biLipschitzWith_cantorToScaledEquiv (ρ : ℝ) :
    BiLipschitzWith 8 (1 / 8) (cantorToScaledEquiv ρ) :=
  biLipschitzWith_cantorToScaled ρ

/-- The inverse of `cantorToScaledEquiv ρ` is $(1/8, 8)$-bi-Lipschitz. -/
theorem biLipschitzWith_cantorToScaledEquiv_symm (ρ : ℝ) :
    BiLipschitzWith (1 / 8) 8 (cantorToScaledEquiv ρ).symm :=
  Equiv.biLipschitzWith_symm (biLipschitzWith_cantorToScaledEquiv ρ)

/-- `scaledCantorSet ρ` has the same Hausdorff dimension as `selfSimilarCantorSet ρ`. -/
theorem dimH_scaledCantorSet_eq (ρ : ℝ) :
    dimH (scaledCantorSet ρ) = dimH (selfSimilarCantorSet ρ) := by
  rw [scaledCantorSet_def]
  exact le_antisymm
    (biLipschitzWith_cantorScaleMap.lipschitzWith.dimH_image_le _)
    (biLipschitzWith_cantorScaleMap.antilipschitzWith.le_dimH_image _)

/-- For $0 < \rho < 1/2$, the Hausdorff dimension of `scaledCantorSet ρ` equals
$\log 2 / \log(\rho^{-1})$. -/
theorem dimH_scaledCantorSet {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    dimH (scaledCantorSet ρ) = ENNReal.ofReal (selfSimilarCantorDim ρ) := by
  rw [dimH_scaledCantorSet_eq, dimH_selfSimilarCantorSet hρ₀ hρ]

/-- For $0 < \rho < 1/2$, `selfSimilarCantorSet ρ` has empty interior. -/
theorem interior_selfSimilarCantorSet_eq_empty {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    interior (selfSimilarCantorSet ρ) = ∅ := by
  by_contra hne
  have hnonempty : (interior (selfSimilarCantorSet ρ)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hne
  have hdim1 : dimH (selfSimilarCantorSet ρ) = 1 := by
    simpa using Real.dimH_of_nonempty_interior hnonempty
  have hdim_lt : dimH (selfSimilarCantorSet ρ) < 1 := by
    rw [dimH_selfSimilarCantorSet hρ₀ hρ, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (selfSimilarCantorDim_lt_one hρ₀ hρ)
  exact hdim_lt.ne hdim1

/-- For $0 < \rho < 1/2$, `selfSimilarCantorSet ρ` is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_selfSimilarCantorSet {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    IsNowhereDense (selfSimilarCantorSet ρ) := by
  rw [IsNowhereDense, (isClosed_selfSimilarCantorSet hρ₀.le (by linarith)).closure_eq]
  exact interior_selfSimilarCantorSet_eq_empty hρ₀ hρ

/-- For $0 < \rho < 1/2$, `scaledCantorSet ρ` has empty interior. -/
theorem interior_scaledCantorSet_eq_empty {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    interior (scaledCantorSet ρ) = ∅ := by
  by_contra hne
  have hnonempty : (interior (scaledCantorSet ρ)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hne
  have hdim1 : dimH (scaledCantorSet ρ) = 1 := by
    simpa using Real.dimH_of_nonempty_interior hnonempty
  have hdim_lt : dimH (scaledCantorSet ρ) < 1 := by
    rw [dimH_scaledCantorSet hρ₀ hρ, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (selfSimilarCantorDim_lt_one hρ₀ hρ)
  exact hdim_lt.ne hdim1

/-- For $0 < \rho < 1/2$, `scaledCantorSet ρ` is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_scaledCantorSet {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    IsNowhereDense (scaledCantorSet ρ) := by
  rw [IsNowhereDense, (isClosed_scaledCantorSet hρ₀.le (by linarith)).closure_eq]
  exact interior_scaledCantorSet_eq_empty hρ₀ hρ

/-! ### Quarter-ratio specialization (`cantorQuarter` and `cantorE`) -/

/-- `cantorQuarter` is contained in $[0, 1]$. -/
theorem cantorQuarter_subset_Icc : cantorQuarter ⊆ Set.Icc (0 : ℝ) 1 :=
  selfSimilarCantorSet_subset_Icc (by norm_num) (by norm_num)

/-- `cantorQuarter` is compact. -/
theorem isCompact_cantorQuarter : IsCompact cantorQuarter :=
  isCompact_selfSimilarCantorSet (by norm_num) (by norm_num)

/-- `cantorQuarter` is closed. -/
theorem isClosed_cantorQuarter : IsClosed cantorQuarter :=
  isClosed_selfSimilarCantorSet (by norm_num) (by norm_num)

/-- `cantorQuarter` is nonempty. -/
theorem nonempty_cantorQuarter : cantorQuarter.Nonempty :=
  nonempty_selfSimilarCantorSet (1 / 4)

/-- The similarity dimension of the quarter-ratio Cantor set equals $1/2$. -/
theorem selfSimilarCantorDim_quarter : selfSimilarCantorDim (1 / 4) = 1 / 2 := by
  rw [selfSimilarCantorDim_def]
  have h4 : (1 / 4 : ℝ)⁻¹ = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  push_cast
  field_simp

/-- The Hausdorff dimension of `cantorQuarter` is `ENNReal.ofReal (1 / 2)`. -/
theorem dimH_cantorQuarter : dimH cantorQuarter = ENNReal.ofReal (1 / 2) := by
  rw [cantorQuarter_def, dimH_selfSimilarCantorSet (by norm_num) (by norm_num),
    selfSimilarCantorDim_quarter]

/-- The Hausdorff dimension of `cantorQuarter` is $1/2$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem dimH_cantorQuarter_eq_half : dimH cantorQuarter = 1 / 2 := by
  rw [dimH_cantorQuarter, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat, one_div]

/-- The Hausdorff dimension of `cantorE` is `ENNReal.ofReal (1 / 2)`. -/
theorem dimH_cantorE : dimH cantorE = ENNReal.ofReal (1 / 2) := by
  rw [cantorE_def, dimH_scaledCantorSet (by norm_num) (by norm_num),
    selfSimilarCantorDim_quarter]

/-- The Hausdorff dimension of `cantorE` is $1/2$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem dimH_cantorE_eq_half : dimH cantorE = 1 / 2 := by
  rw [dimH_cantorE, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat, one_div]

/-- `cantorE` is contained in $[-1/16, 1/16]$. -/
theorem cantorE_subset_Icc : cantorE ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16) :=
  scaledCantorSet_subset_Icc (by norm_num) (by norm_num)

/-- `cantorE` is compact. -/
theorem isCompact_cantorE : IsCompact cantorE :=
  isCompact_scaledCantorSet (by norm_num) (by norm_num)

/-- `cantorE` is closed. -/
theorem isClosed_cantorE : IsClosed cantorE :=
  isClosed_scaledCantorSet (by norm_num) (by norm_num)

/-- `cantorE` is nonempty. -/
theorem nonempty_cantorE : cantorE.Nonempty :=
  nonempty_scaledCantorSet (1 / 4)

/-- `cantorE` is symmetric under negation. -/
theorem neg_cantorE : -cantorE = cantorE :=
  neg_scaledCantorSet (by norm_num) (by norm_num)

/-- Negation invariance of membership in `cantorE`. -/
theorem neg_mem_cantorE_iff {x : ℝ} : -x ∈ cantorE ↔ x ∈ cantorE :=
  neg_mem_scaledCantorSet_iff (by norm_num) (by norm_num)

/-- `cantorE` has empty interior. -/
theorem interior_cantorE_eq_empty : interior cantorE = ∅ :=
  interior_scaledCantorSet_eq_empty (by norm_num) (by norm_num)

/-- `cantorE` is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_cantorE : IsNowhereDense cantorE :=
  isNowhereDense_scaledCantorSet (by norm_num) (by norm_num)

/-! ### Prescribed Hausdorff dimension in $(0, 1)$ -/

/-- The contraction ratio $2^{-1/\alpha}$ is strictly positive for all $\alpha \in \mathbb{R}$. -/
theorem cantorRatioOfDim_pos (α : ℝ) : 0 < cantorRatioOfDim α := by
  rw [cantorRatioOfDim_def]
  exact Real.rpow_pos_of_pos zero_lt_two _

/-- For $0 < \alpha < 1$, the contraction ratio $2^{-1/\alpha}$ lies strictly below $1/2$. -/
theorem cantorRatioOfDim_lt_half {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    cantorRatioOfDim α < 1 / 2 := by
  rw [cantorRatioOfDim_def]
  have h1 : (1 : ℝ) < 1 / α := (one_lt_div hα₀).mpr hα₁
  have hexp : -(1 / α) < (-1 : ℝ) := by linarith
  calc
    (2 : ℝ) ^ (-(1 / α)) < (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
    _ = 1 / 2 := by norm_num

/-- At $\alpha = 1/2$, the prescribed-dimension contraction ratio equals $1/4$. -/
theorem cantorRatioOfDim_half : cantorRatioOfDim (1 / 2) = 1 / 4 := by
  rw [cantorRatioOfDim_def]
  have hexp : -(1 / (1 / 2 : ℝ)) = (-2 : ℤ) := by norm_num
  rw [hexp, Real.rpow_intCast]
  norm_num

/-- For $\alpha \ne 0$, the similarity dimension of the Cantor set with contraction ratio
$2^{-1/\alpha}$ equals $\alpha$. -/
theorem selfSimilarCantorDim_cantorRatioOfDim {α : ℝ} (hα : α ≠ 0) :
    selfSimilarCantorDim (cantorRatioOfDim α) = α := by
  rw [selfSimilarCantorDim_def, cantorRatioOfDim_def, ← Real.rpow_neg zero_le_two, neg_neg,
    Real.log_rpow zero_lt_two]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  field_simp

/-- For $0 < \alpha < 1$, the self-similar Cantor set with contraction ratio $2^{-1/\alpha}$ has
Hausdorff dimension $\alpha$. -/
theorem dimH_selfSimilarCantorSet_cantorRatioOfDim {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    dimH (selfSimilarCantorSet (cantorRatioOfDim α)) = ENNReal.ofReal α := by
  rw [dimH_selfSimilarCantorSet (cantorRatioOfDim_pos α) (cantorRatioOfDim_lt_half hα₀ hα₁),
    selfSimilarCantorDim_cantorRatioOfDim hα₀.ne']

/-- For $0 < \alpha < 1$, the scaled Cantor set with contraction ratio $2^{-1/\alpha}$ has
Hausdorff dimension $\alpha$. -/
theorem dimH_scaledCantorSet_cantorRatioOfDim {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    dimH (scaledCantorSet (cantorRatioOfDim α)) = ENNReal.ofReal α := by
  rw [dimH_scaledCantorSet (cantorRatioOfDim_pos α) (cantorRatioOfDim_lt_half hα₀ hα₁),
    selfSimilarCantorDim_cantorRatioOfDim hα₀.ne']

end Papers.arxiv_2609_27898

end

end
