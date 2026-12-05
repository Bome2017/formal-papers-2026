module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Molodtsov, Alexander Miasnikov,
   Aleksandr Beznosikov, "Hierarchical Mixture-of-Experts with Two-Stage Optimization",
   arXiv:2605.08292 (v1), https://arxiv.org/abs/2605.08292v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_08292.Routing
import Mathlib.MeasureTheory.Measure.Real

/-!
# Soft Co-Activation Overlap and Cross-Expert Gradient Coupling

Soft expert co-activation overlap on the probability simplex, exact i.i.d. expert collision and
non-collision probability identities, and cross-expert gradient coupling bounds with intra-group
anti-concentration monotonicity and worst-case tightness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_08292.coactivationOverlap`,
  `Papers.arxiv_2605_08292.coactivationOverlap_eq_offDiag_sum`,
  `Papers.arxiv_2605_08292.coactivationOverlap_eq_one_sub_norm_sq`,
  `Papers.arxiv_2605_08292.coactivationOverlap_eq_zero_iff`: soft co-activation overlap
  `∑_{i ≠ j} π_i π_j = 1 - ‖π‖₂²`, simplex bounds, and vertex characterization.
* `Papers.arxiv_2605_08292.probReal_ne_eq_coactivationOverlap`,
  `Papers.arxiv_2605_08292.probReal_ne_eq_one_sub_norm_sq`,
  `Papers.arxiv_2605_08292.probReal_eq_eq_norm_sq`: exact non-collision and collision
  probabilities for independent identically distributed expert draws from `π`.
* `Papers.arxiv_2605_08292.crossExpertCoupling`,
  `Papers.arxiv_2605_08292.crossExpertCoupling_le_mul_overlap`,
  `Papers.arxiv_2605_08292.crossExpertCoupling_le_one_sub_norm_sq`,
  `Papers.arxiv_2605_08292.crossExpertCoupling_gradient_le_one_sub_norm_sq`: soft cross-expert
  gradient coupling and upper bound `G² (1 - ‖π(x)‖₂²)` under `G`-clipped expert gradients.
* `Papers.arxiv_2605_08292.intraGroupReg_le_iff_coactivationOverlap_le`,
  `Papers.arxiv_2605_08292.coupling_bound_le_of_intraGroupReg_le`,
  `Papers.arxiv_2605_08292.crossExpertCoupling_tight_of_unit`,
  `Papers.arxiv_2605_08292.exists_grad_achieving_coupling_bound`: monotonicity of the gradient
  coupling upper bound with respect to `intraGroupReg` and sharpness along aligned unit gradients.

## Source correspondence

* `arXiv:2605.08292v1` (`main_arxiv.tex` Section 4.2 and Appendix B): soft co-activation overlap
  identity and i.i.d. non-collision interpretation `\label{lem:overlap}`
  (`main_arxiv.tex:1263-1273`), and cross-expert gradient coupling bound with `ℛ_intra`
  monotonicity `\label{thm:main:grad-coupling}` (`main_arxiv.tex:476-502`) and
  `\label{thm:grad-coupling}` (`main_arxiv.tex:1281-1319`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_08292

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

/-! ### Soft co-activation overlap on the probability simplex -/

/-- Soft co-activation overlap `∑_{i=1}^N ∑_{j ≠ i} π_i π_j` of a routing vector `π : Fin N → ℝ`. -/
def coactivationOverlap {N : ℕ} (π : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, π i * π j

/-- Unfolded sum representation of `coactivationOverlap`. -/
theorem coactivationOverlap_def {N : ℕ} (π : Fin N → ℝ) :
    coactivationOverlap π = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, π i * π j := by rfl

private theorem sum_erase_eq_sum_offDiag {N : ℕ} (f : Fin N × Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f (i, j)) =
      ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, f p := by
  let emb : Fin N → Fin N ↪ Fin N × Fin N := fun i ↦ ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let fiber : Fin N → Finset (Fin N × Fin N) := fun i ↦ (Finset.univ.erase i).map (emb i)
  have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fiber := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hbiUnion : Finset.univ.biUnion fiber = (Finset.univ : Finset (Fin N)).offDiag := by
    ext ⟨i, j⟩
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp hmem with ⟨a, _, ha⟩
      rcases Finset.mem_map.mp ha with ⟨b, hb, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b,
        (Finset.mem_erase.mp hb).1.symm⟩
    · have hij : i ≠ j := (Finset.mem_offDiag.mp hmem).2.2
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, rfl⟩⟩
  rw [← hbiUnion, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_map _ (emb i) f).symm

/-- `coactivationOverlap π` equals the off-diagonal sum `∑_{(i, j) ∈ offDiag} π_i π_j`. -/
theorem coactivationOverlap_eq_offDiag_sum {N : ℕ} (π : Fin N → ℝ) :
    coactivationOverlap π = ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, π p.1 * π p.2 := by
  rw [coactivationOverlap_def]; exact sum_erase_eq_sum_offDiag fun p ↦ π p.1 * π p.2

/-- Algebraic decomposition `∑_{i ≠ j} π_i π_j = (∑_i π_i)² - ∑_i π_i²` for `π : Fin N → ℝ`. -/
theorem coactivationOverlap_eq_sq_sum_sub_sum_sq {N : ℕ} (π : Fin N → ℝ) :
    coactivationOverlap π = (∑ i : Fin N, π i) ^ 2 - ∑ i : Fin N, π i ^ 2 := by
  rw [coactivationOverlap_def]
  have hrow : ∀ i : Fin N,
      π i ^ 2 + ∑ j ∈ Finset.univ.erase i, π i * π j = π i * ∑ j : Fin N, π j := fun i ↦ by
    rw [sq, Finset.add_sum_erase Finset.univ (fun j ↦ π i * π j) (Finset.mem_univ i),
      ← Finset.mul_sum]
  have htot : (∑ i : Fin N, π i ^ 2) + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, π i * π j =
      (∑ i : Fin N, π i) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.sum_mul, sq]
  linarith

/-- On `Convexity.StdSimplex ℝ (Fin N)`, `coactivationOverlap` equals `1 - ‖π‖₂²`. -/
theorem coactivationOverlap_eq_one_sub_norm_sq {N : ℕ} (π : Convexity.StdSimplex ℝ (Fin N)) :
    coactivationOverlap ⇑π.weights =
      1 - ‖(WithLp.toLp 2 ⇑π.weights : EuclideanSpace ℝ (Fin N))‖ ^ 2 := by
  rw [coactivationOverlap_eq_sq_sum_sub_sum_sq, π.total_of_fintype, one_pow,
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ⇑π.weights)]

/-- Nonnegativity of `coactivationOverlap π` for entrywise nonnegative vectors `π`. -/
theorem coactivationOverlap_nonneg_of_nonneg {N : ℕ} {π : Fin N → ℝ} (hπ : ∀ i : Fin N, 0 ≤ π i) :
    0 ≤ coactivationOverlap π := by
  rw [coactivationOverlap_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπ i) (hπ j)

/-- On `Convexity.StdSimplex ℝ (Fin N)`, the soft co-activation overlap is nonnegative. -/
theorem coactivationOverlap_nonneg {N : ℕ} (π : Convexity.StdSimplex ℝ (Fin N)) :
    0 ≤ coactivationOverlap ⇑π.weights := coactivationOverlap_nonneg_of_nonneg π.weights_nonneg

/-- On `Convexity.StdSimplex ℝ (Fin N)`, the soft co-activation overlap is at most `1 - N⁻¹`. -/
theorem coactivationOverlap_le_one_sub_inv_card {N : ℕ} (π : Convexity.StdSimplex ℝ (Fin N)) :
    coactivationOverlap ⇑π.weights ≤ 1 - (N : ℝ)⁻¹ := by
  rw [coactivationOverlap_eq_one_sub_norm_sq]
  have hle := inv_card_le_norm_sq_of_stdSimplex π; rw [Fintype.card_fin] at hle; linarith

/-- On `StdSimplex ℝ (Fin N)`, `coactivationOverlap` equals `1 - N⁻¹` iff `π` is uniform. -/
theorem coactivationOverlap_eq_one_sub_inv_card_iff {N : ℕ} (π : Convexity.StdSimplex ℝ (Fin N)) :
    coactivationOverlap ⇑π.weights = 1 - (N : ℝ)⁻¹ ↔ ∀ i : Fin N, π.weights i = (N : ℝ)⁻¹ := by
  rw [coactivationOverlap_eq_one_sub_norm_sq]
  have hiff := norm_sq_eq_inv_card_iff π; rw [Fintype.card_fin] at hiff
  exact ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ by have hnorm := hiff.mpr h; linarith⟩

/-- On `Convexity.StdSimplex ℝ (Fin N)`, the soft co-activation overlap vanishes if and only if
`π` concentrates on a single expert vertex `Convexity.StdSimplex.single i`. -/
theorem coactivationOverlap_eq_zero_iff {N : ℕ} (π : Convexity.StdSimplex ℝ (Fin N)) :
    coactivationOverlap ⇑π.weights = 0 ↔ ∃ i : Fin N, π = Convexity.StdSimplex.single i := by
  constructor
  · intro hzero
    rw [coactivationOverlap_def] at hzero
    have hpair : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i, π.weights i * π.weights j = 0 := by
      intro i j hj
      have hrow : ∑ k ∈ Finset.univ.erase i, π.weights i * π.weights k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg (π.weights_nonneg a) (π.weights_nonneg b)).mp hzero i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (π.weights_nonneg i) (π.weights_nonneg k)).mp hrow j hj
    rcases π.support_weights_nonempty with ⟨i₀, hi₀⟩
    refine ⟨i₀, Convexity.StdSimplex.support_weights_eq_singleton.mp ?_⟩
    ext j
    simp only [Finset.mem_singleton]
    refine ⟨fun hj ↦ ?_, fun h ↦ h ▸ hi₀⟩
    by_contra hne
    rcases mul_eq_zero.mp (hpair i₀ j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)) with h0 | h0
    · exact (Finsupp.mem_support_iff.mp hi₀) h0
    · exact (Finsupp.mem_support_iff.mp hj) h0
  · rintro ⟨i₀, rfl⟩
    have hsupp : (Convexity.StdSimplex.single (R := ℝ) i₀).weights.support = {i₀} :=
      Convexity.StdSimplex.support_weights_eq_singleton.mpr rfl
    rw [coactivationOverlap_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    by_contra hne
    rcases mul_ne_zero_iff.mp hne with ⟨hi, hj0⟩
    rw [← Finsupp.mem_support_iff, hsupp, Finset.mem_singleton] at hi hj0
    exact (Finset.mem_erase.mp hj).1 (hj0.trans hi.symm)

/-! ### Probabilistic collision and non-collision identities for i.i.d. expert draws -/

private theorem setOf_ne_eq_biUnion_offDiag {Ω : Type*} {N : ℕ} (E₁ E₂ : Ω → Fin N) :
    {ω : Ω | E₁ ω ≠ E₂ ω} =
      ⋃ p ∈ (Finset.univ : Finset (Fin N)).offDiag, (E₁ ⁻¹' {p.1} ∩ E₂ ⁻¹' {p.2}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_offDiag, Finset.mem_univ, true_and,
    Prod.exists, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun hne ↦ ⟨E₁ ω, E₂ ω, hne, rfl, rfl⟩, fun ⟨_, _, hij, h1, h2⟩ ↦ h1 ▸ h2 ▸ hij⟩

private theorem measureReal_inter_preimage_singleton {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} {E₁ E₂ : Ω → Fin N} (hindep : IndepFun E₁ E₂ μ) (i j : Fin N) :
    μ.real (E₁ ⁻¹' {i} ∩ E₂ ⁻¹' {j}) = μ.real (E₁ ⁻¹' {i}) * μ.real (E₂ ⁻¹' {j}) := by
  simp only [measureReal_def]
  rw [hindep.measure_inter_preimage_eq_mul {i} {j} (measurableSet_singleton i)
    (measurableSet_singleton j), ENNReal.toReal_mul]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
  (π : Convexity.StdSimplex ℝ (Fin N)) {E₁ E₂ : Ω → Fin N}

/-- For two independent expert draws `E₁, E₂ : Ω → Fin N` with marginal law `π` on `(Ω, μ)`,
`μ.real {ω | E₁ ω ≠ E₂ ω}` equals `coactivationOverlap ⇑π.weights`. -/
theorem probReal_ne_eq_coactivationOverlap (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    (hindep : IndepFun E₁ E₂ μ) (hdist₁ : ∀ i : Fin N, μ.real (E₁ ⁻¹' {i}) = π.weights i)
    (hdist₂ : ∀ i : Fin N, μ.real (E₂ ⁻¹' {i}) = π.weights i) :
    μ.real {ω | E₁ ω ≠ E₂ ω} = coactivationOverlap ⇑π.weights := by
  let cell : Fin N × Fin N → Set Ω := fun p ↦ E₁ ⁻¹' {p.1} ∩ E₂ ⁻¹' {p.2}
  have hdisj : Set.PairwiseDisjoint
      (((Finset.univ : Finset (Fin N)).offDiag : Finset (Fin N × Fin N)) : Set (Fin N × Fin N))
      cell := fun _ _ _ _ hpq ↦ Set.disjoint_left.mpr fun _ hωp hωq ↦
    hpq (Prod.ext (hωp.1.symm.trans hωq.1) (hωp.2.symm.trans hωq.2))
  have hmeas : ∀ p ∈ (Finset.univ : Finset (Fin N)).offDiag, MeasurableSet (cell p) := fun p _ ↦
    (hE₁ (measurableSet_singleton p.1)).inter (hE₂ (measurableSet_singleton p.2))
  rw [setOf_ne_eq_biUnion_offDiag E₁ E₂, measureReal_biUnion_finset hdisj hmeas,
    coactivationOverlap_eq_offDiag_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [measureReal_inter_preimage_singleton μ hindep p.1 p.2, hdist₁ p.1, hdist₂ p.2]

/-- For two independent expert draws `E₁, E₂ : Ω → Fin N` with marginal law `π` on `(Ω, μ)`,
the non-collision probability satisfies `ℙ(E₁ ≠ E₂) = 1 - ‖π‖₂²`. -/
theorem probReal_ne_eq_one_sub_norm_sq (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    (hindep : IndepFun E₁ E₂ μ) (hdist₁ : ∀ i : Fin N, μ.real (E₁ ⁻¹' {i}) = π.weights i)
    (hdist₂ : ∀ i : Fin N, μ.real (E₂ ⁻¹' {i}) = π.weights i) :
    μ.real {ω | E₁ ω ≠ E₂ ω} =
      1 - ‖(WithLp.toLp 2 ⇑π.weights : EuclideanSpace ℝ (Fin N))‖ ^ 2 := by
  rw [probReal_ne_eq_coactivationOverlap μ π hE₁ hE₂ hindep hdist₁ hdist₂,
    coactivationOverlap_eq_one_sub_norm_sq]

/-- For two independent expert draws `E₁, E₂ : Ω → Fin N` with marginal law `π` on `(Ω, μ)`,
the collision probability satisfies `ℙ(E₁ = E₂) = ‖π‖₂²`. -/
theorem probReal_eq_eq_norm_sq (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    (hindep : IndepFun E₁ E₂ μ) (hdist₁ : ∀ i : Fin N, μ.real (E₁ ⁻¹' {i}) = π.weights i)
    (hdist₂ : ∀ i : Fin N, μ.real (E₂ ⁻¹' {i}) = π.weights i) :
    μ.real {ω | E₁ ω = E₂ ω} =
      ‖(WithLp.toLp 2 ⇑π.weights : EuclideanSpace ℝ (Fin N))‖ ^ 2 := by
  have hmeas_ne : MeasurableSet {ω : Ω | E₁ ω ≠ E₂ ω} := by
    rw [setOf_ne_eq_biUnion_offDiag E₁ E₂]
    exact Finset.measurableSet_biUnion _ fun p _ ↦
      (hE₁ (measurableSet_singleton p.1)).inter (hE₂ (measurableSet_singleton p.2))
  have hcompl : {ω : Ω | E₁ ω = E₂ ω} = ({ω : Ω | E₁ ω ≠ E₂ ω})ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub hmeas_ne,
    probReal_ne_eq_one_sub_norm_sq μ π hE₁ hE₂ hindep hdist₁ hdist₂, sub_sub_cancel]

end Probability

/-! ### Cross-expert gradient coupling and clipping upper bound -/

/-- Identity rewriting `G² · coactivationOverlap (π(x))` as `G² (1 - ‖π(x)‖₂²)`. -/
theorem crossExpertCoupling_bound_eq {X : Type*} {N : ℕ}
    (π : X → Convexity.StdSimplex ℝ (Fin N)) (G : ℝ) (x : X) :
    G ^ 2 * coactivationOverlap ⇑(π x).weights =
      G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑(π x).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) := by
  rw [coactivationOverlap_eq_one_sub_norm_sq]

section Coupling

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

/-- Total soft cross-expert gradient coupling
`C(x) = ∑_{i=1}^N ∑_{j ≠ i} |⟪π_i(x) g_i(x), π_j(x) g_j(x)⟫_ℝ|` on a token `x` in `E`. -/
def crossExpertCoupling (π : X → Fin N → ℝ) (g : Fin N → X → E) (x : X) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, |⟪π x i • g i x, π x j • g j x⟫_ℝ|

/-- Unfolded sum representation of `crossExpertCoupling`. -/
theorem crossExpertCoupling_def (π : X → Fin N → ℝ) (g : Fin N → X → E) (x : X) :
    crossExpertCoupling π g x =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, |⟪π x i • g i x, π x j • g j x⟫_ℝ| := by rfl

/-- Off-diagonal pair sum representation of `crossExpertCoupling`. -/
theorem crossExpertCoupling_eq_offDiag_sum (π : X → Fin N → ℝ) (g : Fin N → X → E) (x : X) :
    crossExpertCoupling π g x =
      ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, |⟪π x p.1 • g p.1 x, π x p.2 • g p.2 x⟫_ℝ| := by
  rw [crossExpertCoupling_def]
  exact sum_erase_eq_sum_offDiag fun p ↦ |⟪π x p.1 • g p.1 x, π x p.2 • g p.2 x⟫_ℝ|

/-- For nonnegative routing weights at `x`, `crossExpertCoupling` equals
`∑_{i ≠ j} π_i(x) π_j(x) |⟪g_i(x), g_j(x)⟫_ℝ|`. -/
theorem crossExpertCoupling_eq_sum_mul_abs_inner {π : X → Fin N → ℝ} (g : Fin N → X → E)
    {x : X} (hπ : ∀ i : Fin N, 0 ≤ π x i) :
    crossExpertCoupling π g x =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, π x i * π x j * |⟪g i x, g j x⟫_ℝ| := by
  rw [crossExpertCoupling_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, abs_mul,
    abs_of_nonneg (mul_nonneg (hπ i) (hπ j))]

/-- Nonnegativity of `crossExpertCoupling`. -/
theorem crossExpertCoupling_nonneg (π : X → Fin N → ℝ) (g : Fin N → X → E) (x : X) :
    0 ≤ crossExpertCoupling π g x := by
  rw [crossExpertCoupling_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Pointwise cross-expert gradient coupling bound at token `x`: if `‖g_i(x)‖ ≤ G` for all
experts `i`, then `C(x) ≤ G² · coactivationOverlap (π(x))`. -/
theorem crossExpertCoupling_le_mul_overlap_at (π : X → Convexity.StdSimplex ℝ (Fin N))
    (g : Fin N → X → E) {G : ℝ} (x : X) (hGx : ∀ i : Fin N, ‖g i x‖ ≤ G) :
    crossExpertCoupling (fun y ↦ ⇑(π y).weights) g x ≤
      G ^ 2 * coactivationOverlap ⇑(π x).weights := by
  rcases (π x).nonempty with ⟨i₀⟩
  have hG0 : 0 ≤ G := (norm_nonneg (g i₀ x)).trans (hGx i₀)
  rw [crossExpertCoupling_eq_sum_mul_abs_inner g (π x).weights_nonneg, coactivationOverlap_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcs : |⟪g i x, g j x⟫_ℝ| ≤ G ^ 2 := (abs_real_inner_le_norm (g i x) (g j x)).trans <|
    (mul_le_mul (hGx i) (hGx j) (norm_nonneg _) hG0).trans_eq (sq G).symm
  exact (mul_le_mul_of_nonneg_left hcs
    (mul_nonneg ((π x).weights_nonneg i) ((π x).weights_nonneg j))).trans_eq (mul_comm _ _)

/-- Uniform-clipping cross-expert gradient coupling bound: if `‖g_i(x)‖ ≤ G` for all `i` and `x`,
then `C(x) ≤ G² · coactivationOverlap (π(x))` for every token `x`. -/
theorem crossExpertCoupling_le_mul_overlap (π : X → Convexity.StdSimplex ℝ (Fin N))
    {g : Fin N → X → E} {G : ℝ} (hG : ∀ i : Fin N, ∀ x : X, ‖g i x‖ ≤ G) (x : X) :
    crossExpertCoupling (fun y ↦ ⇑(π y).weights) g x ≤ G ^ 2 * coactivationOverlap ⇑(π x).weights :=
  crossExpertCoupling_le_mul_overlap_at π g x fun i ↦ hG i x

/-- Pointwise cross-expert gradient coupling bound in `ℓ₂` concentration form: if `‖g_i(x)‖ ≤ G`
for all `i`, then `C(x) ≤ G² (1 - ‖π(x)‖₂²)`. -/
theorem crossExpertCoupling_le_one_sub_norm_sq_at (π : X → Convexity.StdSimplex ℝ (Fin N))
    (g : Fin N → X → E) {G : ℝ} (x : X) (hGx : ∀ i : Fin N, ‖g i x‖ ≤ G) :
    crossExpertCoupling (fun y ↦ ⇑(π y).weights) g x ≤
      G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑(π x).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) := by
  rw [← crossExpertCoupling_bound_eq]; exact crossExpertCoupling_le_mul_overlap_at π g x hGx

/-- Cross-expert gradient coupling bound in `ℓ₂` concentration form under uniform gradient
clipping `‖g_i(x)‖ ≤ G`: `C(x) ≤ G² (1 - ‖π(x)‖₂²)`. -/
theorem crossExpertCoupling_le_one_sub_norm_sq (π : X → Convexity.StdSimplex ℝ (Fin N))
    {g : Fin N → X → E} {G : ℝ} (hG : ∀ i : Fin N, ∀ x : X, ‖g i x‖ ≤ G) (x : X) :
    crossExpertCoupling (fun y ↦ ⇑(π y).weights) g x ≤
      G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑(π x).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) :=
  crossExpertCoupling_le_one_sub_norm_sq_at π g x fun i ↦ hG i x

/-- When routing at token `x` concentrates on a single expert vertex `StdSimplex.single i₀`,
cross-expert gradient coupling vanishes identically regardless of expert gradients. -/
theorem crossExpertCoupling_eq_zero_of_single (π : X → Convexity.StdSimplex ℝ (Fin N))
    (g : Fin N → X → E) {x : X} {i₀ : Fin N} (hx : π x = Convexity.StdSimplex.single i₀) :
    crossExpertCoupling (fun y ↦ ⇑(π y).weights) g x = 0 := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let G : ℝ := Finset.univ.sup' hne fun i ↦ ‖g i x‖
  have hle := crossExpertCoupling_le_mul_overlap_at π g x (G := G) fun i ↦
    Finset.le_sup' (fun j ↦ ‖g j x‖) (Finset.mem_univ i)
  rw [(coactivationOverlap_eq_zero_iff (π x)).mpr ⟨i₀, hx⟩, mul_zero] at hle
  exact le_antisymm hle (crossExpertCoupling_nonneg (fun y ↦ ⇑(π y).weights) g x)

/-- Tightness of the cross-expert gradient coupling bound when all expert gradients equal `G • u`
for a unit vector `u` (`‖u‖ = 1`) and `0 ≤ G`: every expert gradient has norm `G` and
`crossExpertCoupling` equals `G² (1 - ‖π(x)‖₂²)` with equality. -/
theorem crossExpertCoupling_tight_of_unit (π : X → Convexity.StdSimplex ℝ (Fin N))
    {u : E} (hu : ‖u‖ = 1) {G : ℝ} (hG : 0 ≤ G) (x : X) :
    ‖(G • u : E)‖ = G ∧
      crossExpertCoupling (fun y ↦ ⇑(π y).weights) (fun _ _ ↦ G • u) x =
        G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑(π x).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) := by
  have hnorm : ‖(G • u : E)‖ = G := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hG, hu, mul_one]
  refine ⟨hnorm, ?_⟩
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [crossExpertCoupling_eq_sum_mul_abs_inner (π := fun y ↦ ⇑(π y).weights) (fun _ _ ↦ G • u)
      (π x).weights_nonneg,
    ← coactivationOverlap_eq_one_sub_norm_sq, coactivationOverlap_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, hu_inner, mul_one, ← sq,
    abs_of_nonneg (sq_nonneg G), mul_comm]

end Coupling

/-! ### Parameter-space `gradient` specializations, `intraGroupReg` monotonicity, and sharpness -/

/-- Specialization of the cross-expert gradient coupling bound to `EuclideanSpace ℝ (Fin P)`. -/
theorem crossExpertCoupling_euclidean_le_one_sub_norm_sq {X : Type*} {N P : ℕ}
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    {g : Fin N → X → EuclideanSpace ℝ (Fin P)} {G : ℝ}
    (hG : ∀ i : Fin N, ∀ x : X, ‖g i x‖ ≤ G) (x : X) :
    crossExpertCoupling (fun y ↦ ⇑(π y).weights) g x ≤
      G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑(π x).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) :=
  crossExpertCoupling_le_one_sub_norm_sq π hG x

/-- Cross-expert gradient coupling bound for Hilbert-space loss gradients
`g_i(x) = gradient (fun θ ↦ loss i x θ) (θParam i)` under `G`-clipping. -/
theorem crossExpertCoupling_gradient_le_one_sub_norm_sq {X Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {N : ℕ}
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (loss : Fin N → X → Θ → ℝ) (θParam : Fin N → Θ) {G : ℝ}
    (hG : ∀ i : Fin N, ∀ x : X, ‖gradient (fun θ ↦ loss i x θ) (θParam i)‖ ≤ G) (x : X) :
    crossExpertCoupling (fun y ↦ ⇑(π y).weights)
        (fun i y ↦ gradient (fun θ ↦ loss i y θ) (θParam i)) x ≤
      G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑(π x).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) :=
  crossExpertCoupling_le_one_sub_norm_sq π hG x

/-- Cross-expert coupling bound for differentiable expert losses certified by `HasGradientAt` on
`EuclideanSpace ℝ (Fin P)` with parameter vectors `θParam : Fin N → EuclideanSpace ℝ (Fin P)`. -/
theorem crossExpertCoupling_of_hasGradientAt_le_one_sub_norm_sq {X : Type*} {N P : ℕ}
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (loss : Fin N → X → EuclideanSpace ℝ (Fin P) → ℝ)
    (θParam : Fin N → EuclideanSpace ℝ (Fin P))
    {g : Fin N → X → EuclideanSpace ℝ (Fin P)} {G : ℝ}
    (hgrad : ∀ i : Fin N, ∀ x : X, HasGradientAt (fun θ ↦ loss i x θ) (g i x) (θParam i))
    (hG : ∀ i : Fin N, ∀ x : X, ‖g i x‖ ≤ G) (x : X) :
    crossExpertCoupling (fun y ↦ ⇑(π y).weights)
        (fun i y ↦ gradient (fun θ ↦ loss i y θ) (θParam i)) x ≤
      G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑(π x).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) := by
  refine crossExpertCoupling_gradient_le_one_sub_norm_sq π loss θParam (fun i y ↦ ?_) x
  rw [(hgrad i y).gradient]
  exact hG i y

/-- For `lamIntra ≠ 0`, `coactivationOverlap ⇑π.weights` equals
`1 + intraGroupReg lamIntra ⇑π.weights / lamIntra`. -/
theorem coactivationOverlap_eq_one_add_intraGroupReg_div {N : ℕ} {lamIntra : ℝ}
    (hlam : lamIntra ≠ 0) (π : Convexity.StdSimplex ℝ (Fin N)) :
    coactivationOverlap ⇑π.weights = 1 + intraGroupReg lamIntra ⇑π.weights / lamIntra := by
  rw [coactivationOverlap_eq_one_sub_norm_sq, intraGroupReg_def]
  field_simp [hlam]
  ring

/-- For `0 < lamIntra`, decreasing `intraGroupReg lamIntra` on the probability simplex is
equivalent to decreasing `coactivationOverlap`. -/
theorem intraGroupReg_le_iff_coactivationOverlap_le {N : ℕ} {lamIntra : ℝ}
    (hlam : 0 < lamIntra) (π₁ π₂ : Convexity.StdSimplex ℝ (Fin N)) :
    intraGroupReg lamIntra ⇑π₁.weights ≤ intraGroupReg lamIntra ⇑π₂.weights ↔
      coactivationOverlap ⇑π₁.weights ≤ coactivationOverlap ⇑π₂.weights := by
  rw [intraGroupReg_def, intraGroupReg_def, coactivationOverlap_eq_one_sub_norm_sq,
    coactivationOverlap_eq_one_sub_norm_sq]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Decreasing `intraGroupReg lamIntra` (`0 < lamIntra`) decreases the gradient-coupling upper
bound `G² (1 - ‖π‖₂²)`. -/
theorem coupling_bound_le_of_intraGroupReg_le {N : ℕ} {lamIntra : ℝ} (hlam : 0 < lamIntra)
    (G : ℝ) {π₁ π₂ : Convexity.StdSimplex ℝ (Fin N)}
    (hreg : intraGroupReg lamIntra ⇑π₁.weights ≤ intraGroupReg lamIntra ⇑π₂.weights) :
    G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑π₁.weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) ≤
      G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑π₂.weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) := by
  rw [← coactivationOverlap_eq_one_sub_norm_sq, ← coactivationOverlap_eq_one_sub_norm_sq]
  exact mul_le_mul_of_nonneg_left
    ((intraGroupReg_le_iff_coactivationOverlap_le hlam π₁ π₂).mp hreg) (sq_nonneg G)

/-- On any nontrivial real inner product space `E`, the upper bound `G² (1 - ‖π(x)‖₂²)` is
sharp: for every `0 ≤ G`, routing map `π`, and token `x`, there exists a `G`-clipped gradient
family achieving equality. -/
theorem exists_grad_achieving_coupling_bound {X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] {N : ℕ}
    (π : X → Convexity.StdSimplex ℝ (Fin N)) {G : ℝ} (hG : 0 ≤ G) (x : X) :
    ∃ g : Fin N → X → E,
      (∀ i : Fin N, ∀ y : X, ‖g i y‖ ≤ G) ∧
        crossExpertCoupling (fun y ↦ ⇑(π y).weights) g x =
          G ^ 2 * (1 - ‖(WithLp.toLp 2 ⇑(π x).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨hnorm, heq⟩ := crossExpertCoupling_tight_of_unit π hu hG x
  exact ⟨fun _ _ ↦ G • u, fun _ _ ↦ hnorm.le, heq⟩

end Papers.arxiv_2605_08292
