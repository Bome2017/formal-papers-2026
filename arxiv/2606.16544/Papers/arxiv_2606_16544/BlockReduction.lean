module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_16544.SobolevSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Spectral Block Reduction for Nonlinear and Linearized $N$-Component Cubic NLS Systems

This module formalizes under standard Lean axioms the multiplicity block indexing, unit-sphere
block lifting, nonlinear Wronskian block-locking reduction, and linearized parallel/orthogonal
kernel decomposition for the one-dimensional $N$-component cubic nonlinear Schrödinger system with
repeated spectral parameters $\nu_1, \dots, \nu_N$:

$$-u_i'' - 2\left(\sum_{j=1}^N u_j^2\right) u_i = \nu_i u_i \quad \text{in } \mathbb{R},
  \qquad i = 1, \dots, N.$$

Given $K$ distinct spectral parameters $\mu_1, \dots, \mu_K$ with multiplicities
$k_1, \dots, k_K$ summing to $N$:

1. **Spectral block partition (`blockOffset`, `spectralBlock`, `blockOfIndex`,
   `multiSpectralParams`)**: Partition of $\mathrm{Fin}\,N$ into $K$ contiguous blocks $I_\alpha$
   of cardinalities $k_\alpha$, block-lookup map `blockOfIndex`, and repeated spectral parameter
   vector $\nu_i = \mu_\alpha$ for $i \in I_\alpha$.
2. **Unit-sphere block lifting (`BlockVec`, `blockLiftH1`)**: Euclidean block carrier
   $\mathbb{R}^{I_\alpha} = \mathrm{EuclideanSpace}\,\mathbb{R}\,I_\alpha$, unit-sphere lifting
   $U_i = n_i^{(\alpha)} V_\alpha$ from $H^1(\mathbb{R})^K$ to $H^1(\mathbb{R})^N$, invariance of
   blockwise quadratic sums and the nonlinear density $S$, and equivalence between the full
   $N$-component NLS system for $U$ and the reduced $K$-component NLS system for $V$.
3. **Nonlinear block-locking reduction (`IsNLSSolution.exists_smul_eq_of_eq`,
   `exists_blockLiftH1_of_isNLSSolution`)**: Any two components solving the NLS system with the
   same spectral parameter have vanishing Wronskian and are scalar multiples by global second-order
   Cauchy uniqueness; consequently, every $H^1(\mathbb{R})^N$ solution with nontrivial spectral
   blocks arises via `blockLiftH1` from unit vectors $n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$
   and a componentwise nonzero reduced $H^1(\mathbb{R})^K$ solution $V$.
4. **Linearized parallel/orthogonal kernel reduction (`blockRotLiftH1`, `blockParallelProj`,
   `mem_h1KernelSubmodule_blockLiftH1_iff`, `h1KernelSubmoduleBlockLiftEquiv`,
   `finrank_h1KernelSubmodule_blockLiftH1`)**: Decomposition of $\ker_{H^1(\mathbb{R})^N}
   \mathcal{L}_U$ into parallel lifts of $\ker_{H^1(\mathbb{R})^K} \mathcal{L}_V$ and internal
   block-rotational directions orthogonal to $n^{(\alpha)}$, yielding a canonical linear
   equivalence
   $$\ker_{H^1(\mathbb{R})^N} \mathcal{L}_U
     \simeq_{\mathbb{R}} \ker_{H^1(\mathbb{R})^K} \mathcal{L}_V
       \times \prod_{\alpha=1}^K (\mathbb{R} \cdot n^{(\alpha)})^\perp$$
   and the dimension identity $\dim \ker_{H^1(\mathbb{R})^N} \mathcal{L}_U = N$ whenever
   $\dim \ker_{H^1(\mathbb{R})^K} \mathcal{L}_V = K$.

## Main declarations

* `Papers.arxiv_2606_16544.blockOffset`, `Papers.arxiv_2606_16544.spectralBlock`,
  `Papers.arxiv_2606_16544.blockOfIndex`, `Papers.arxiv_2606_16544.multiSpectralParams`:
  spectral block partition of `Fin N` and repeated spectral parameter vector.
* `Papers.arxiv_2606_16544.BlockVec`, `Papers.arxiv_2606_16544.blockLiftH1`,
  `Papers.arxiv_2606_16544.nlsDensity_blockLiftH1`,
  `Papers.arxiv_2606_16544.isNLSSolution_blockLiftH1_iff`:
  Euclidean block carrier, unit-sphere Sobolev lift, density invariance, and NLS reduction.
* `Papers.arxiv_2606_16544.IsNLSSolution.exists_smul_eq_of_eq`,
  `Papers.arxiv_2606_16544.IsNLSSolution.ne_of_integral_mul_eq_zero`,
  `Papers.arxiv_2606_16544.exists_blockLiftH1_of_isNLSSolution`:
  equal-parameter proportionality, non-orthogonality of equal-parameter nonzero components, and
  nonlinear block-locking reduction to $H^1(\mathbb{R})^K$.
* `Papers.arxiv_2606_16544.blockRotLiftH1`, `Papers.arxiv_2606_16544.blockParallelProj`,
  `Papers.arxiv_2606_16544.mem_h1KernelSubmodule_blockLiftH1_iff`,
  `Papers.arxiv_2606_16544.h1KernelSubmoduleBlockLiftEquiv`,
  `Papers.arxiv_2606_16544.finrank_h1KernelSubmodule_blockLiftH1`:
  rotational block lift, parallel block projection, kernel characterization, linear equivalence,
  and dimension formula $\dim \ker \mathcal{L}_U = N$.

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  * Equations `\label{eq:multi-index}` and `\label{eq:multi-nu}`:
    `Papers.arxiv_2606_16544.blockOffset`, `Papers.arxiv_2606_16544.spectralBlock`,
    `Papers.arxiv_2606_16544.blockOfIndex`, `Papers.arxiv_2606_16544.multiSpectralParams`.
  * Equations `\label{eq:multi-lift}`, and `\label{eq:mul-S}`:
    `Papers.arxiv_2606_16544.BlockVec`, `Papers.arxiv_2606_16544.blockLiftH1`,
    `Papers.arxiv_2606_16544.nlsDensity_blockLiftH1`,
    `Papers.arxiv_2606_16544.isNLSSolution_blockLiftH1_iff`.
  * Subsection `\label{sub4.1}` (block-locking reduction in the proof of
    `\label{thm:completeness-multiple-root}`):
    `Papers.arxiv_2606_16544.IsNLSSolution.exists_smul_eq_of_eq`,
    `Papers.arxiv_2606_16544.exists_blockLiftH1_of_isNLSSolution`.
  * Equations `\label{eq:tangent-a-direction}`, and Subsection `\label{sub4.2}` (linearized
    block reduction in the
    proof of `\label{prop:nondegeneracy-multiple-roots}`):
    `Papers.arxiv_2606_16544.blockRotLiftH1`, `Papers.arxiv_2606_16544.blockParallelProj`,
    `Papers.arxiv_2606_16544.mem_h1KernelSubmodule_blockLiftH1_iff`,
    `Papers.arxiv_2606_16544.h1KernelSubmoduleBlockLiftEquiv`,
    `Papers.arxiv_2606_16544.h1KernelSubmodule_blockLiftH1_eq_span`,
    `Papers.arxiv_2606_16544.finrank_h1KernelSubmodule_blockLiftH1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open MeasureTheory Set Submodule
open scoped ContDiff InnerProductSpace

/-! ### Section 1: Spectral block partition and multiplicity indexing -/

/-- Cumulative multiplicity offset $N_{\alpha - 1} = \sum_{\beta < \alpha} k_\beta$ preceding the
$\alpha$-th spectral block. -/
def blockOffset {K : ℕ} (mult : Fin K → ℕ) (α : Fin K) : ℕ :=
  ∑ β ∈ Finset.Iio α, mult β

/-- Definitional unfolding of `blockOffset`. -/
theorem blockOffset_def {K : ℕ} (mult : Fin K → ℕ) (α : Fin K) :
    blockOffset mult α = ∑ β ∈ Finset.Iio α, mult β := by
  rfl

@[simp, grind =]
theorem blockOffset_apply {K : ℕ} (mult : Fin K → ℕ) (α : Fin K) :
    blockOffset mult α = ∑ β ∈ Finset.Iio α, mult β := by
  rfl

/-- Monotonicity of `blockOffset mult` with respect to the block index `α`. -/
theorem monotone_blockOffset {K : ℕ} (mult : Fin K → ℕ) :
    Monotone (blockOffset mult) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset (Finset.Iio_subset_Iio h)

/-- If $\alpha < \beta$, the interval $[N_{\alpha - 1}, N_{\alpha - 1} + k_\alpha)$ lies strictly
to the left of $N_{\beta - 1}$. -/
theorem blockOffset_add_le_of_lt {K : ℕ} (mult : Fin K → ℕ) {α β : Fin K} (h : α < β) :
    blockOffset mult α + mult α ≤ blockOffset mult β := by
  have hsub : insert α (Finset.Iio α) ⊆ Finset.Iio β := by
    intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl | hlt
    · exact Finset.mem_Iio.mpr h
    · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hlt).trans h)
  have hnotMem : α ∉ Finset.Iio α := by simp
  calc blockOffset mult α + mult α
      = mult α + ∑ γ ∈ Finset.Iio α, mult γ := by rw [blockOffset_def, add_comm]
    _ = ∑ γ ∈ insert α (Finset.Iio α), mult γ := (Finset.sum_insert hnotMem).symm
    _ ≤ ∑ γ ∈ Finset.Iio β, mult γ := Finset.sum_le_sum_of_subset hsub
    _ = blockOffset mult β := (blockOffset_def mult β).symm

/-- Upper bound $N_{\alpha - 1} + k_\alpha \le \sum_\beta k_\beta$ for every block $\alpha$. -/
theorem blockOffset_add_le_sum {K : ℕ} (mult : Fin K → ℕ) (α : Fin K) :
    blockOffset mult α + mult α ≤ ∑ β : Fin K, mult β := by
  have hnotMem : α ∉ Finset.Iio α := by simp
  calc blockOffset mult α + mult α
      = mult α + ∑ γ ∈ Finset.Iio α, mult γ := by rw [blockOffset_def, add_comm]
    _ = ∑ γ ∈ insert α (Finset.Iio α), mult γ := (Finset.sum_insert hnotMem).symm
    _ ≤ ∑ β : Fin K, mult β := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The $\alpha$-th spectral index block
$I_\alpha = \{i \in \mathrm{Fin}\,N \mid N_{\alpha - 1} \le i < N_{\alpha - 1} + k_\alpha\}$. -/
def spectralBlock {K N : ℕ} (mult : Fin K → ℕ) (α : Fin K) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦
    blockOffset mult α ≤ i.1 ∧ i.1 < blockOffset mult α + mult α

/-- Definitional unfolding of `spectralBlock`. -/
theorem spectralBlock_def {K N : ℕ} (mult : Fin K → ℕ) (α : Fin K) :
    spectralBlock (N := N) mult α =
      Finset.univ.filter fun i : Fin N ↦
        blockOffset mult α ≤ i.1 ∧ i.1 < blockOffset mult α + mult α := by
  rfl

@[simp, grind =]
theorem mem_spectralBlock {K N : ℕ} {mult : Fin K → ℕ} {α : Fin K} {i : Fin N} :
    i ∈ spectralBlock (N := N) mult α ↔
      blockOffset mult α ≤ i.1 ∧ i.1 < blockOffset mult α + mult α := by
  simp [spectralBlock_def]

/-- When $\sum_\alpha k_\alpha = N$, the $\alpha$-th spectral block has cardinality $k_\alpha$. -/
theorem card_spectralBlock {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) (α : Fin K) :
    (spectralBlock (N := N) mult α).card = mult α := by
  have hbound : blockOffset mult α + mult α ≤ N :=
    (blockOffset_add_le_sum mult α).trans hsum.le
  symm
  rw [← Finset.card_fin (mult α)]
  refine Finset.card_bij (fun (j : Fin (mult α)) _ ↦ ⟨blockOffset mult α + j.1, by omega⟩)
    (fun j _ ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun i hi ↦ ?_)
  · rw [mem_spectralBlock]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩
  · apply Fin.ext
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  · rw [mem_spectralBlock] at hi
    refine ⟨⟨i.1 - blockOffset mult α, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only
    omega

/-- Distinct spectral blocks $I_\alpha$ and $I_\beta$ ($\alpha \ne \beta$) are disjoint. -/
theorem disjoint_spectralBlock {K N : ℕ} {mult : Fin K → ℕ} {α β : Fin K} (h : α ≠ β) :
    Disjoint (spectralBlock (N := N) mult α) (spectralBlock (N := N) mult β) := by
  rw [Finset.disjoint_left]
  intro i hiα hiβ
  rw [mem_spectralBlock] at hiα hiβ
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle := blockOffset_add_le_of_lt mult hlt
    omega
  · have hle := blockOffset_add_le_of_lt mult hgt
    omega

/-- When $\sum_\alpha k_\alpha = N$, the disjoint union $\bigsqcup_{\alpha} I_\alpha$ covers
`Finset.univ : Finset (Fin N)`. -/
theorem biUnion_spectralBlock {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) :
    Finset.univ.biUnion (spectralBlock (N := N) mult) = (Finset.univ : Finset (Fin N)) := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_biUnion (fun α _ β _ h ↦ disjoint_spectralBlock h)]
  simp_rw [card_spectralBlock hsum]
  rw [hsum, Finset.card_fin]

/-- Blockwise sum decomposition $\sum_{i=1}^N f(i) = \sum_{\alpha=1}^K \sum_{i \in I_\alpha} f(i)$
whenever $\sum_\alpha k_\alpha = N$. -/
theorem sum_biUnion_spectralBlock {K N : ℕ} {M : Type*} [AddCommMonoid M]
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N) (f : Fin N → M) :
    ∑ i : Fin N, f i = ∑ α : Fin K, ∑ i ∈ spectralBlock (N := N) mult α, f i := by
  rw [← biUnion_spectralBlock hsum,
    Finset.sum_biUnion (fun α _ β _ h ↦ disjoint_spectralBlock h)]

/-- When $\sum_\alpha k_\alpha = N$, every component index $i \in \mathrm{Fin}\,N$ belongs to some
spectral block $I_\alpha$. -/
theorem exists_mem_spectralBlock {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) (i : Fin N) :
    ∃ α : Fin K, i ∈ spectralBlock (N := N) mult α := by
  have hi : i ∈ Finset.univ.biUnion (spectralBlock (N := N) mult) := by
    rw [biUnion_spectralBlock hsum]
    exact Finset.mem_univ i
  rcases Finset.mem_biUnion.mp hi with ⟨α, -, hα⟩
  exact ⟨α, hα⟩

/-- Unique spectral block index $\alpha \in \mathrm{Fin}\,K$ containing a component index
$i \in \mathrm{Fin}\,N$ when $\sum_\alpha k_\alpha = N$. -/
def blockOfIndex {K N : ℕ} (mult : Fin K → ℕ) (hsum : ∑ α : Fin K, mult α = N)
    (i : Fin N) : Fin K :=
  (exists_mem_spectralBlock hsum i).choose

/-- Definitional unfolding of `blockOfIndex`. -/
theorem blockOfIndex_def {K N : ℕ} (mult : Fin K → ℕ) (hsum : ∑ α : Fin K, mult α = N)
    (i : Fin N) :
    blockOfIndex mult hsum i = (exists_mem_spectralBlock hsum i).choose := by
  rfl

/-- Every component index $i$ belongs to its assigned spectral block `blockOfIndex mult hsum i`. -/
theorem blockOfIndex_mem {K N : ℕ} (mult : Fin K → ℕ) (hsum : ∑ α : Fin K, mult α = N)
    (i : Fin N) :
    i ∈ spectralBlock (N := N) mult (blockOfIndex mult hsum i) :=
  (exists_mem_spectralBlock hsum i).choose_spec

/-- Characterization of membership in $I_\alpha$: $i \in I_\alpha$ if and only if
`blockOfIndex mult hsum i = α`. -/
theorem mem_spectralBlock_iff_blockOfIndex {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {α : Fin K} {i : Fin N} :
    i ∈ spectralBlock (N := N) mult α ↔ blockOfIndex mult hsum i = α := by
  refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ blockOfIndex_mem mult hsum i⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_spectralBlock hne) (blockOfIndex_mem mult hsum i) hi

/-- The block assignment `blockOfIndex mult hsum` is order-preserving from `Fin N` to `Fin K`. -/
theorem monotone_blockOfIndex {K N : ℕ} (mult : Fin K → ℕ) (hsum : ∑ α : Fin K, mult α = N) :
    Monotone (blockOfIndex mult hsum) := by
  intro i j hij
  by_contra hnotle
  have hlt : blockOfIndex mult hsum j < blockOfIndex mult hsum i := lt_of_not_ge hnotle
  have hi := (mem_spectralBlock.mp (blockOfIndex_mem mult hsum i)).1
  have hj := (mem_spectralBlock.mp (blockOfIndex_mem mult hsum j)).2
  have hle := blockOffset_add_le_of_lt mult hlt
  have hij_val : i.1 ≤ j.1 := hij
  omega

/-- Full list of spectral parameters $\nu_1, \dots, \nu_N$ counted with multiplicities:
$\nu_i = \mu_\alpha$ for $i \in I_\alpha$. -/
def multiSpectralParams {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N) (i : Fin N) : ℝ :=
  μ (blockOfIndex mult hsum i)

/-- Definitional unfolding of `multiSpectralParams`. -/
theorem multiSpectralParams_def {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N) (i : Fin N) :
    multiSpectralParams μ mult hsum i = μ (blockOfIndex mult hsum i) := by
  rfl

@[simp, grind =]
theorem multiSpectralParams_apply {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N) (i : Fin N) :
    multiSpectralParams μ mult hsum i = μ (blockOfIndex mult hsum i) := by
  rfl

/-- Evaluation of `multiSpectralParams` on any index $i \in I_\alpha$ gives $\mu_\alpha$. -/
theorem multiSpectralParams_eq_of_mem {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {i : Fin N} {α : Fin K}
    (hi : i ∈ spectralBlock (N := N) mult α) :
    multiSpectralParams μ mult hsum i = μ α := by
  rw [multiSpectralParams_apply, (mem_spectralBlock_iff_blockOfIndex hsum).mp hi]

/-- If the reduced spectral parameters $\mu$ are monotone, then the repeated spectral parameter
list `multiSpectralParams μ mult hsum` is monotone. -/
theorem monotone_multiSpectralParams {K N : ℕ} {μ : Fin K → ℝ} (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N) (hμ : Monotone μ) :
    Monotone (multiSpectralParams μ mult hsum) :=
  hμ.comp (monotone_blockOfIndex mult hsum)

/-! ### Section 2: Unit-sphere block lifting `blockLiftH1` -/

/-- Canonical Euclidean vector space $\mathbb{R}^{I_\alpha}$ indexed by the $\alpha$-th spectral
block `spectralBlock mult α`. -/
abbrev BlockVec {K : ℕ} (N : ℕ) (mult : Fin K → ℕ) (α : Fin K) : Type :=
  EuclideanSpace ℝ (spectralBlock (N := N) mult α)

/-- Membership in the unit sphere $\mathbb{S}^{k_\alpha - 1} \subset \mathbb{R}^{I_\alpha}$ is
equivalent to $\sum_{i \in I_\alpha} v_i^2 = 1$. -/
theorem mem_sphere_zero_one_iff_sum_sq {K N : ℕ} {mult : Fin K → ℕ} {α : Fin K}
    {v : BlockVec N mult α} :
    v ∈ Metric.sphere (0 : BlockVec N mult α) 1 ↔
      ∑ i : spectralBlock (N := N) mult α, (v i) ^ 2 = 1 := by
  have h := Set.ext_iff.mp
    (EuclideanSpace.sphere_zero_eq (n := spectralBlock (N := N) mult α) 1 zero_le_one) v
  simpa only [Set.mem_ofPred_eq, one_pow] using h

/-- If the unit sphere $\mathbb{S}^{k_\alpha - 1}$ in block $\alpha$ is nonempty and
$\sum_\beta k_\beta = N$, then the multiplicity $k_\alpha$ is strictly positive. -/
theorem pos_mult_of_mem_sphere_zero_one {K N : ℕ} {mult : Fin K → ℕ} {α : Fin K}
    {v : BlockVec N mult α} (hsum : ∑ β : Fin K, mult β = N)
    (hv : v ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    0 < mult α := by
  apply Nat.pos_of_ne_zero
  intro h0
  have hcard : (spectralBlock (N := N) mult α).card = 0 := by
    rw [card_spectralBlock hsum α, h0]
  have hempty : spectralBlock (N := N) mult α = ∅ := Finset.card_eq_zero.mp hcard
  have hsum_sq := mem_sphere_zero_one_iff_sum_sq.mp hv
  have hzero : ∑ i : spectralBlock (N := N) mult α, (v i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun ⟨i, hi⟩ _ ↦ by
      rw [hempty] at hi
      exact absurd hi (Finset.notMem_empty i)
  linarith

/-- Block lifting operator from $H^1(\mathbb{R})^K$ to $H^1(\mathbb{R})^N$: given block vectors
$n^{(\alpha)} \in \mathbb{R}^{I_\alpha}$ and a reduced profile $V \in H^1(\mathbb{R})^K$, sets
$U_i = n_i^{(\alpha)} V_\alpha$ for $i \in I_\alpha$. -/
def blockLiftH1 {K N : ℕ} (mult : Fin K → ℕ) (hsum : ∑ α : Fin K, mult α = N)
    (n : (α : Fin K) → BlockVec N mult α) (V : H1RN K) : H1RN N :=
  fun i ↦ (n (blockOfIndex mult hsum i) ⟨i, blockOfIndex_mem mult hsum i⟩) •
    V (blockOfIndex mult hsum i)

/-- Definitional unfolding of `blockLiftH1`. -/
theorem blockLiftH1_def {K N : ℕ} (mult : Fin K → ℕ) (hsum : ∑ α : Fin K, mult α = N)
    (n : (α : Fin K) → BlockVec N mult α) (V : H1RN K) :
    blockLiftH1 mult hsum n V =
      fun i ↦ (n (blockOfIndex mult hsum i) ⟨i, blockOfIndex_mem mult hsum i⟩) •
        V (blockOfIndex mult hsum i) := by
  rfl

@[simp, grind =]
theorem blockLiftH1_apply {K N : ℕ} (mult : Fin K → ℕ) (hsum : ∑ α : Fin K, mult α = N)
    (n : (α : Fin K) → BlockVec N mult α) (V : H1RN K) (i : Fin N) :
    blockLiftH1 mult hsum n V i =
      (n (blockOfIndex mult hsum i) ⟨i, blockOfIndex_mem mult hsum i⟩) •
        V (blockOfIndex mult hsum i) := by
  rfl

/-- Component evaluation of `blockLiftH1` on $i \in I_\alpha$:
$(U)_i = n_i^{(\alpha)} V_\alpha$. -/
theorem blockLiftH1_apply_of_mem {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) (n : (α : Fin K) → BlockVec N mult α)
    (V : H1RN K) {α : Fin K} {i : Fin N}
    (hi : i ∈ spectralBlock (N := N) mult α) :
    blockLiftH1 mult hsum n V i = (n α ⟨i, hi⟩) • V α := by
  have hα : blockOfIndex mult hsum i = α := (mem_spectralBlock_iff_blockOfIndex hsum).mp hi
  subst hα
  rfl

/-- Bundled $\mathbb{R}$-linear map `V ↦ blockLiftH1 mult hsum n V`. -/
def blockLiftH1Linear {K N : ℕ} (mult : Fin K → ℕ) (hsum : ∑ α : Fin K, mult α = N)
    (n : (α : Fin K) → BlockVec N mult α) : H1RN K →ₗ[ℝ] H1RN N where
  toFun := blockLiftH1 mult hsum n
  map_add' V₁ V₂ := by
    ext i
    simp [smul_add]
  map_smul' c V := by
    ext i
    simp only [blockLiftH1_apply, Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm]

@[simp, grind =]
theorem blockLiftH1Linear_apply {K N : ℕ} (mult : Fin K → ℕ) (hsum : ∑ α : Fin K, mult α = N)
    (n : (α : Fin K) → BlockVec N mult α) (V : H1RN K) :
    blockLiftH1Linear mult hsum n V = blockLiftH1 mult hsum n V := by
  rfl

private lemma deriv_const_mul_of_contDiff_one (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    deriv (fun x ↦ c * f x) = fun x ↦ c * deriv f x := by
  ext x
  exact deriv_const_mul c (hf.differentiable one_ne_zero x)

private lemma deriv_deriv_const_mul_of_contDiff_two (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : ℝ) :
    deriv (deriv (fun t ↦ c * f t)) x = c * deriv (deriv f) x := by
  rw [deriv_const_mul_of_contDiff_one c (hf.of_le (by norm_num))]
  exact deriv_const_mul c (hf.deriv'.differentiable one_ne_zero x)

/-- Blockwise sum of squares of `h1Rep` for a unit-sphere block lift:
$\sum_{i \in I_\alpha} U_i(x)^2 = V_\alpha(x)^2$. -/
theorem sum_sq_h1Rep_blockLiftH1_block {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    (V : H1RN K) (α : Fin K) (x : ℝ) :
    ∑ i ∈ spectralBlock (N := N) mult α,
      (h1Rep (blockLiftH1 mult hsum n V i) x) ^ 2 = (h1Rep (V α) x) ^ 2 := by
  rw [← (spectralBlock (N := N) mult α).sum_attach
    (fun i ↦ (h1Rep (blockLiftH1 mult hsum n V i) x) ^ 2)]
  have hcongr : ∑ j ∈ (spectralBlock (N := N) mult α).attach,
      (h1Rep (blockLiftH1 mult hsum n V j.1) x) ^ 2 =
      ∑ j : spectralBlock (N := N) mult α, (n α j) ^ 2 * (h1Rep (V α) x) ^ 2 := by
    rw [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockLiftH1_apply_of_mem hsum n V j.2, h1Rep_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hcongr, ← Finset.sum_mul, mem_sphere_zero_one_iff_sum_sq.mp (hn α), one_mul]

/-- Blockwise sum of squares of classical derivatives for a $C^1$ unit-sphere block lift:
$\sum_{i \in I_\alpha} U_i'(x)^2 = V_\alpha'(x)^2$. -/
theorem sum_sq_deriv_h1Rep_blockLiftH1_block {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV : ∀ α : Fin K, ContDiff ℝ 1 (h1Rep (V α)))
    (α : Fin K) (x : ℝ) :
    ∑ i ∈ spectralBlock (N := N) mult α,
      (deriv (h1Rep (blockLiftH1 mult hsum n V i)) x) ^ 2 =
        (deriv (h1Rep (V α)) x) ^ 2 := by
  rw [← (spectralBlock (N := N) mult α).sum_attach
    (fun i ↦ (deriv (h1Rep (blockLiftH1 mult hsum n V i)) x) ^ 2)]
  have hcongr : ∑ j ∈ (spectralBlock (N := N) mult α).attach,
      (deriv (h1Rep (blockLiftH1 mult hsum n V j.1)) x) ^ 2 =
      ∑ j : spectralBlock (N := N) mult α, (n α j) ^ 2 * (deriv (h1Rep (V α)) x) ^ 2 := by
    rw [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrep : h1Rep (blockLiftH1 mult hsum n V j.1) = fun t ↦ n α j * h1Rep (V α) t := by
      ext t
      rw [blockLiftH1_apply_of_mem hsum n V j.2, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
    rw [hrep, deriv_const_mul_of_contDiff_one (n α j) (hV α), mul_pow]
  rw [hcongr, ← Finset.sum_mul, mem_sphere_zero_one_iff_sum_sq.mp (hn α), one_mul]

/-- Invariance of the cubic NLS nonlinear density under unit-sphere block lifting:
$\sum_{i=1}^N U_i(x)^2 = \sum_{\alpha=1}^K V_\alpha(x)^2$. -/
theorem nlsDensity_blockLiftH1 {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    (V : H1RN K) (x : ℝ) :
    nlsDensity (fun i ↦ h1Rep (blockLiftH1 mult hsum n V i)) x =
      nlsDensity (fun α ↦ h1Rep (V α)) x := by
  rw [nlsDensity_apply, nlsDensity_apply, sum_biUnion_spectralBlock hsum]
  exact Finset.sum_congr rfl fun α _ ↦ sum_sq_h1Rep_blockLiftH1_block hsum hn V α x

private lemma exists_coord_ne_zero_of_mem_sphere_zero_one {K N : ℕ} {mult : Fin K → ℕ}
    {α : Fin K} {v : BlockVec N mult α}
    (hv : v ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    ∃ j : spectralBlock (N := N) mult α, v j ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 := mem_sphere_zero_one_iff_sum_sq.mp hv
  have h0 : ∑ j : spectralBlock (N := N) mult α, (v j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_pow two_ne_zero]
  linarith

/-- Equivalence between the full $N$-component NLS system for a unit-sphere block lift
`blockLiftH1 mult hsum n V` and the reduced $K$-component NLS system for `V`. -/
theorem isNLSSolution_blockLiftH1_iff {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} :
    IsNLSSolution (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V) ↔
      IsNLSSolution μ V := by
  rw [isNLSSolution_iff_classical_h1Rep, isNLSSolution_iff_classical_h1Rep,
    isClassicalNLSSolution_iff, isClassicalNLSSolution_iff]
  refine ⟨fun ⟨hc2, heq⟩ ↦ ⟨fun α ↦ ?_, fun α x ↦ ?_⟩,
    fun ⟨hc2, heq⟩ ↦ ⟨fun i ↦ ?_, fun i x ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := exists_coord_ne_zero_of_mem_sphere_zero_one (hn α)
    have hV_eq : h1Rep (V α) = fun t ↦ (n α j)⁻¹ * h1Rep (blockLiftH1 mult hsum n V j.1) t := by
      ext t
      rw [blockLiftH1_apply_of_mem hsum n V j.2, h1Rep_smul, Pi.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ hj]
    rw [hV_eq]
    exact contDiff_const.mul (hc2 j.1)
  · obtain ⟨j, hj⟩ := exists_coord_ne_zero_of_mem_sphere_zero_one (hn α)
    have hU_eq : h1Rep (blockLiftH1 mult hsum n V j.1) = fun t ↦ n α j * h1Rep (V α) t := by
      ext t
      rw [blockLiftH1_apply_of_mem hsum n V j.2, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
    have hc2_V : ContDiff ℝ 2 (h1Rep (V α)) := by
      have hV_eq : h1Rep (V α) = fun t ↦ (n α j)⁻¹ * h1Rep (blockLiftH1 mult hsum n V j.1) t := by
        ext t; rw [hU_eq]; exact (inv_mul_cancel_left₀ hj _).symm
      rw [hV_eq]
      exact contDiff_const.mul (hc2 j.1)
    have hj_ode := heq j.1 x
    rw [nlsDensity_blockLiftH1 hsum hn V x, multiSpectralParams_eq_of_mem hsum j.2,
      iteratedDeriv_succ, iteratedDeriv_one, hU_eq,
      deriv_deriv_const_mul_of_contDiff_two (n α j) hc2_V x] at hj_ode
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hmul : n α j * (-deriv (deriv (h1Rep (V α))) x -
        2 * nlsDensity (fun β ↦ h1Rep (V β)) x * h1Rep (V α) x -
        μ α * h1Rep (V α) x) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hj
    · linarith
  · have hU_eq : h1Rep (blockLiftH1 mult hsum n V i) =
        fun t ↦ n (blockOfIndex mult hsum i) ⟨i, blockOfIndex_mem mult hsum i⟩ *
          h1Rep (V (blockOfIndex mult hsum i)) t := by
      ext t
      rw [blockLiftH1_apply, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
    rw [hU_eq]
    exact contDiff_const.mul (hc2 (blockOfIndex mult hsum i))
  · set α := blockOfIndex mult hsum i
    set c := n α ⟨i, blockOfIndex_mem mult hsum i⟩
    have hU_eq : h1Rep (blockLiftH1 mult hsum n V i) = fun t ↦ c * h1Rep (V α) t := by
      ext t
      rw [blockLiftH1_apply, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
    have hα_ode := heq α x
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hα_ode ⊢
    rw [nlsDensity_blockLiftH1 hsum hn V x, multiSpectralParams_apply, hU_eq,
      deriv_deriv_const_mul_of_contDiff_two c (hc2 α) x]
    linear_combination c * hα_ode

/-! ### Section 3: Nonlinear block-locking reduction -/

private lemma exists_smul_eq_of_same_potential_h1 {q : ℝ → ℝ} (hq : Continuous q)
    {u v : H1R} (hu2 : ContDiff ℝ 2 (h1Rep u)) (hv2 : ContDiff ℝ 2 (h1Rep v))
    (hu_eq : ∀ x, deriv (deriv (h1Rep u)) x = q x * h1Rep u x)
    (hv_eq : ∀ x, deriv (deriv (h1Rep v)) x = q x * h1Rep v x)
    (hv_ne : v ≠ 0) :
    ∃ c : ℝ, u = c • v := by
  have hW := wronskian_eq_zero_of_same_potential_h1 hu2 hv2 hu_eq hv_eq
  have hv_rep_ne : h1Rep v ≠ 0 := mt h1Rep_eq_zero_iff.mp hv_ne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, h1Rep v x₀ ≠ 0 := Function.ne_iff.mp hv_rep_ne
  let c : ℝ := h1Rep u x₀ / h1Rep v x₀
  refine ⟨c, h1_ext fun x ↦ ?_⟩
  let y : ℝ → ℝ := fun t ↦ h1Rep u t - c * h1Rep v t
  have hy_deriv : deriv y = fun t ↦ deriv (h1Rep u) t - c * deriv (h1Rep v) t := by
    ext t
    have hdu := (hu2.differentiable (by norm_num) t).hasDerivAt
    have hdv := ((hv2.differentiable (by norm_num) t).hasDerivAt).const_mul c
    exact (hdu.sub hdv).deriv
  have hy1 : Differentiable ℝ y :=
    (hu2.differentiable (by norm_num)).sub ((hv2.differentiable (by norm_num)).const_mul c)
  have hy2 : Differentiable ℝ (deriv y) := by
    rw [hy_deriv]
    exact (hu2.deriv'.differentiable one_ne_zero).sub
      ((hv2.deriv'.differentiable one_ne_zero).const_mul c)
  have hy_eq : ∀ t, deriv (deriv y) t = q t * y t := fun t ↦ by
    rw [hy_deriv]
    have hdu2 := (hu2.deriv'.differentiable one_ne_zero t).hasDerivAt
    have hdv2 := ((hv2.deriv'.differentiable one_ne_zero t).hasDerivAt).const_mul c
    change deriv (deriv (h1Rep u) - fun s ↦ c * deriv (h1Rep v) s) t = q t * y t
    rw [(hdu2.sub hdv2).deriv, hu_eq t, hv_eq t]
    dsimp only [y]
    ring
  have hy0 : y x₀ = 0 := by
    dsimp only [y, c]
    rw [div_mul_cancel₀ _ hx₀, sub_self]
  have hyd0 : deriv y x₀ = 0 := by
    rw [hy_deriv]
    have hWx₀ := hW x₀
    dsimp only [c]
    field_simp [hx₀]
    linarith
  have hy_zero := eq_zero_of_scalar_second_order_linear_of_cauchy hq hy1 hy2 hy_eq hy0 hyd0 x
  dsimp only [y] at hy_zero
  rw [h1Rep_smul, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **Equal-parameter proportionality for $H^1(\mathbb{R})^N$ NLS solutions**: if `u` solves the
$N$-component cubic NLS system with spectral parameters $\nu$, $\nu_i = \nu_j$, and $u_j \ne 0$,
then $u_i$ is a constant scalar multiple of $u_j$. -/
theorem IsNLSSolution.exists_smul_eq_of_eq {N : ℕ} {ν : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution ν u) {i j : Fin N} (hν : ν i = ν j) (hj : u j ≠ 0) :
    ∃ c : ℝ, u i = c • u j := by
  have hcl := hu.isClassicalNLSSolution_h1Rep
  obtain ⟨hcl_c2, -⟩ := isClassicalNLSSolution_iff.mp hcl
  let q : ℝ → ℝ := fun x ↦ -(2 * nlsDensity (fun k ↦ h1Rep (u k)) x + ν j)
  have hq : Continuous q := by
    have hS := continuous_nlsDensity_h1Rep u
    fun_prop
  have hi_eq : ∀ x, deriv (deriv (h1Rep (u i))) x = q x * h1Rep (u i) x := fun x ↦ by
    rw [hcl.deriv_deriv_eq i x, hν]
    dsimp only [q]
    ring
  have hj_eq : ∀ x, deriv (deriv (h1Rep (u j))) x = q x * h1Rep (u j) x := fun x ↦ by
    rw [hcl.deriv_deriv_eq j x]
    dsimp only [q]
    ring
  exact exists_smul_eq_of_same_potential_h1 hq (hcl_c2 i) (hcl_c2 j) hi_eq hj_eq hj

/-- Strict positivity of $\int_{\mathbb{R}} u(x)^2\,dx$ for any nonzero $u \in H^1(\mathbb{R})$. -/
theorem integral_sq_h1Rep_pos_of_ne_zero {u : H1R} (hu : u ≠ 0) :
    0 < ∫ x, (h1Rep u x) ^ 2 := by
  rw [integral_sq_h1Rep_eq_norm_sq]
  apply sq_pos_of_ne_zero
  intro hnorm
  have hval0 : TauCeti.h1ValueL u = 0 := norm_eq_zero.mp hnorm
  have hae : (TauCeti.h1ValueL u : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [hval0]
    exact Lp.coeFn_zero ℝ 2 volume
  have hrep0 : h1Rep u = 0 := h1Rep_eq_of_continuous_of_ae_eq continuous_const hae
  exact hu (h1Rep_eq_zero_iff.mp hrep0)

/-- Nonzero $L^2(\mathbb{R})$-orthogonal components of an $H^1(\mathbb{R})^N$ NLS solution must
have distinct spectral parameters $\nu_i \ne \nu_j$. -/
theorem IsNLSSolution.ne_of_integral_mul_eq_zero {N : ℕ} {ν : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution ν u) {i j : Fin N} (hi : u i ≠ 0) (hj : u j ≠ 0)
    (horth : ∫ x, h1Rep (u i) x * h1Rep (u j) x = 0) :
    ν i ≠ ν j := by
  intro hν
  obtain ⟨c, hc⟩ := hu.exists_smul_eq_of_eq hν hj
  have hc_ne : c ≠ 0 := by
    rintro rfl
    simp [hc] at hi
  have hint : ∫ x, h1Rep (u i) x * h1Rep (u j) x = c * ∫ x, (h1Rep (u j) x) ^ 2 := by
    have hfun : (fun x ↦ h1Rep (u i) x * h1Rep (u j) x) =
        fun x ↦ c * (h1Rep (u j) x) ^ 2 := by
      ext x
      rw [hc, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun, integral_const_mul]
  rw [horth] at hint
  have hpos := integral_sq_h1Rep_pos_of_ne_zero hj
  rcases mul_eq_zero.mp hint.symm with rfl | h0
  · exact hc_ne rfl
  · linarith

/-- **Nonlinear spectral block-locking reduction**: every $H^1(\mathbb{R})^N$ solution `u` of the
repeated-parameter cubic NLS system whose spectral blocks are all nontrivial factors as
`u = blockLiftH1 mult hsum n V` for unit sphere vectors $n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$
and a componentwise nonzero solution $V \in H^1(\mathbb{R})^K$ of the reduced system. -/
theorem exists_blockLiftH1_of_isNLSSolution {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {u : H1RN N}
    (hu : IsNLSSolution (multiSpectralParams μ mult hsum) u)
    (hblock : ∀ α : Fin K,
      (fun x : ℝ ↦ ∑ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x) ^ 2) ≠ 0) :
    ∃ (n : (α : Fin K) → BlockVec N mult α) (V : H1RN K),
      (∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) ∧
      IsNLSSolution μ V ∧
      (∀ α : Fin K, V α ≠ 0) ∧
      u = blockLiftH1 mult hsum n V := by
  have hex_piv : ∀ α : Fin K, ∃ j : spectralBlock (N := N) mult α, u j.1 ≠ 0 := fun α ↦ by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp (hblock α)
    have hex : ∃ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x₀) ^ 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx₀ (Finset.sum_eq_zero hall)
    obtain ⟨i, hi, hne⟩ := hex
    refine ⟨⟨i, hi⟩, fun hu0 ↦ hne ?_⟩
    rw [hu0, h1Rep_zero, Pi.zero_apply, zero_pow two_ne_zero]
  let piv : (α : Fin K) → spectralBlock (N := N) mult α := fun α ↦ (hex_piv α).choose
  have hpiv_ne : ∀ α : Fin K, u (piv α).1 ≠ 0 := fun α ↦ (hex_piv α).choose_spec
  have hex_coeff : ∀ (α : Fin K) (j : spectralBlock (N := N) mult α),
      ∃ c : ℝ, u j.1 = c • u (piv α).1 := fun α j ↦ by
    refine hu.exists_smul_eq_of_eq ?_ (hpiv_ne α)
    rw [multiSpectralParams_eq_of_mem hsum j.2, multiSpectralParams_eq_of_mem hsum (piv α).2]
  let coeff : (α : Fin K) → spectralBlock (N := N) mult α → ℝ :=
    fun α j ↦ (hex_coeff α j).choose
  have hcoeff : ∀ (α : Fin K) (j : spectralBlock (N := N) mult α),
      u j.1 = (coeff α j) • u (piv α).1 := fun α j ↦ (hex_coeff α j).choose_spec
  have hcoeff_piv : ∀ α : Fin K, coeff α (piv α) = 1 := fun α ↦ by
    have h1 := hcoeff α (piv α)
    have hsub : (coeff α (piv α) - 1) • u (piv α).1 = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hpiv_ne α))
  let d : Fin K → ℝ := fun α ↦
    Real.sqrt (∑ j : spectralBlock (N := N) mult α, (coeff α j) ^ 2)
  have hsum_coeff_pos : ∀ α : Fin K,
      0 < ∑ j : spectralBlock (N := N) mult α, (coeff α j) ^ 2 := fun α ↦ by
    have hle : (coeff α (piv α)) ^ 2 ≤
        ∑ j : spectralBlock (N := N) mult α, (coeff α j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (piv α))
    rw [hcoeff_piv α, one_pow] at hle
    linarith
  have hd_pos : ∀ α : Fin K, 0 < d α := fun α ↦ Real.sqrt_pos.mpr (hsum_coeff_pos α)
  have hd_sq : ∀ α : Fin K,
      (d α) ^ 2 = ∑ j : spectralBlock (N := N) mult α, (coeff α j) ^ 2 := fun α ↦
    Real.sq_sqrt (hsum_coeff_pos α).le
  let n : (α : Fin K) → BlockVec N mult α :=
    fun α ↦ WithLp.toLp 2 fun j ↦ coeff α j / d α
  let V : H1RN K := fun α ↦ (d α) • u (piv α).1
  have hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1 := fun α ↦ by
    rw [mem_sphere_zero_one_iff_sum_sq]
    have hdiv : (∑ j : spectralBlock (N := N) mult α, (n α j) ^ 2) =
        (∑ j : spectralBlock (N := N) mult α, (coeff α j) ^ 2) / (d α) ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ div_pow _ _ 2
    rw [hdiv, ← hd_sq α, div_self (pow_ne_zero 2 (hd_pos α).ne')]
  have hu_eq : u = blockLiftH1 mult hsum n V := by
    ext i : 1
    set α := blockOfIndex mult hsum i
    set j : spectralBlock (N := N) mult α := ⟨i, blockOfIndex_mem mult hsum i⟩
    change u j.1 = (coeff α j / d α) • ((d α) • u (piv α).1)
    rw [smul_smul, div_mul_cancel₀ _ (hd_pos α).ne', ← hcoeff α j]
  have hV_ne : ∀ α : Fin K, V α ≠ 0 := fun α ↦
    smul_ne_zero (hd_pos α).ne' (hpiv_ne α)
  have hV_sol : IsNLSSolution μ V := by
    rw [← isNLSSolution_blockLiftH1_iff hsum hn, ← hu_eq]
    exact hu
  exact ⟨n, V, hn, hV_sol, hV_ne, hu_eq⟩

/-! ### Section 4: Linearized parallel/orthogonal block reduction -/

/-- Rotational block lift $\Psi^{(\alpha,\xi)} \in H^1(\mathbb{R})^N$ supported on spectral block
$I_\alpha$: $(\Psi^{(\alpha,\xi)})_i = \xi_i V_\alpha$ for $i \in I_\alpha$ and $0$ otherwise. -/
def blockRotLiftH1 {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K) (α : Fin K)
    (ξ : BlockVec N mult α) : H1RN N :=
  fun i ↦ if hi : i ∈ spectralBlock (N := N) mult α then (ξ ⟨i, hi⟩) • V α else 0

/-- Definitional unfolding of `blockRotLiftH1`. -/
theorem blockRotLiftH1_def {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K) (α : Fin K)
    (ξ : BlockVec N mult α) :
    blockRotLiftH1 mult V α ξ =
      fun i ↦ if hi : i ∈ spectralBlock (N := N) mult α then (ξ ⟨i, hi⟩) • V α else 0 := by
  rfl

@[simp, grind =]
theorem blockRotLiftH1_apply {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K) (α : Fin K)
    (ξ : BlockVec N mult α) (i : Fin N) :
    blockRotLiftH1 mult V α ξ i =
      if hi : i ∈ spectralBlock (N := N) mult α then (ξ ⟨i, hi⟩) • V α else 0 := by
  rfl

/-- Evaluation of `blockRotLiftH1` inside block $I_\alpha$. -/
theorem blockRotLiftH1_apply_of_mem {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K)
    {α : Fin K} (ξ : BlockVec N mult α) {i : Fin N}
    (hi : i ∈ spectralBlock (N := N) mult α) :
    blockRotLiftH1 mult V α ξ i = (ξ ⟨i, hi⟩) • V α := by
  simp only [blockRotLiftH1_apply, hi, ↓reduceDIte]

/-- Evaluation of `blockRotLiftH1` outside block $I_\alpha$. -/
theorem blockRotLiftH1_apply_of_notMem {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K)
    {α : Fin K} (ξ : BlockVec N mult α) {i : Fin N}
    (hi : i ∉ spectralBlock (N := N) mult α) :
    blockRotLiftH1 mult V α ξ i = 0 := by
  simp only [blockRotLiftH1_apply, hi, ↓reduceDIte]

/-- Bundled $\mathbb{R}$-linear map `ξ ↦ blockRotLiftH1 mult V α ξ`. -/
def blockRotLiftH1Linear {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K) (α : Fin K) :
    BlockVec N mult α →ₗ[ℝ] H1RN N where
  toFun := blockRotLiftH1 mult V α
  map_add' ξ₁ ξ₂ := by
    ext i
    by_cases hi : i ∈ spectralBlock (N := N) mult α
    · simp [hi, add_smul]
    · simp [hi]
  map_smul' c ξ := by
    ext i
    by_cases hi : i ∈ spectralBlock (N := N) mult α
    · simp [hi, mul_smul]
    · simp [hi]

@[simp, grind =]
theorem blockRotLiftH1Linear_apply {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K) (α : Fin K)
    (ξ : BlockVec N mult α) :
    blockRotLiftH1Linear mult V α ξ = blockRotLiftH1 mult V α ξ := by
  rfl

@[simp]
theorem blockRotLiftH1_zero {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K) (α : Fin K) :
    blockRotLiftH1 mult V α (0 : BlockVec N mult α) = 0 :=
  (blockRotLiftH1Linear mult V α).map_zero

theorem blockRotLiftH1_add {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K) (α : Fin K)
    (ξ₁ ξ₂ : BlockVec N mult α) :
    blockRotLiftH1 mult V α (ξ₁ + ξ₂) =
      blockRotLiftH1 mult V α ξ₁ + blockRotLiftH1 mult V α ξ₂ :=
  (blockRotLiftH1Linear mult V α).map_add ξ₁ ξ₂

theorem blockRotLiftH1_smul {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K) (α : Fin K)
    (c : ℝ) (ξ : BlockVec N mult α) :
    blockRotLiftH1 mult V α (c • ξ) = c • blockRotLiftH1 mult V α ξ :=
  (blockRotLiftH1Linear mult V α).map_smul c ξ

/-- Parallel block projection operator from $H^1(\mathbb{R})^N$ to $H^1(\mathbb{R})^K$:
$(P_n \phi)_\alpha = \sum_{i \in I_\alpha} n_i^{(\alpha)} \phi_i$. -/
def blockParallelProj {K N : ℕ} (mult : Fin K → ℕ)
    (n : (α : Fin K) → BlockVec N mult α) (φ : H1RN N) : H1RN K :=
  fun α ↦ ∑ i : spectralBlock (N := N) mult α, (n α i) • φ i.1

/-- Definitional unfolding of `blockParallelProj`. -/
theorem blockParallelProj_def {K N : ℕ} (mult : Fin K → ℕ)
    (n : (α : Fin K) → BlockVec N mult α) (φ : H1RN N) :
    blockParallelProj mult n φ =
      fun α ↦ ∑ i : spectralBlock (N := N) mult α, (n α i) • φ i.1 := by
  rfl

@[simp, grind =]
theorem blockParallelProj_apply {K N : ℕ} (mult : Fin K → ℕ)
    (n : (α : Fin K) → BlockVec N mult α) (φ : H1RN N) (α : Fin K) :
    blockParallelProj mult n φ α =
      ∑ i : spectralBlock (N := N) mult α, (n α i) • φ i.1 := by
  rfl

/-- Bundled $\mathbb{R}$-linear map `φ ↦ blockParallelProj mult n φ`. -/
def blockParallelProjLinear {K N : ℕ} (mult : Fin K → ℕ)
    (n : (α : Fin K) → BlockVec N mult α) : H1RN N →ₗ[ℝ] H1RN K where
  toFun := blockParallelProj mult n
  map_add' φ₁ φ₂ := by
    funext α
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext α
    rw [blockParallelProj_apply, Pi.smul_apply, blockParallelProj_apply, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_comm]

@[simp, grind =]
theorem blockParallelProjLinear_apply {K N : ℕ} (mult : Fin K → ℕ)
    (n : (α : Fin K) → BlockVec N mult α) (φ : H1RN N) :
    blockParallelProjLinear mult n φ = blockParallelProj mult n φ := by
  rfl

/-- For unit-sphere block vectors $n^{(\alpha)}$, `blockParallelProj mult n` is a left inverse to
`blockLiftH1 mult hsum n`. -/
theorem blockParallelProj_blockLiftH1 {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    (p : H1RN K) :
    blockParallelProj mult n (blockLiftH1 mult hsum n p) = p := by
  funext α
  rw [blockParallelProj_apply]
  have hcongr : ∑ j : spectralBlock (N := N) mult α,
      (n α j) • blockLiftH1 mult hsum n p j.1 =
      ∑ j : spectralBlock (N := N) mult α, ((n α j) ^ 2) • p α := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockLiftH1_apply_of_mem hsum n p j.2, smul_smul, sq]
  rw [hcongr, ← Finset.sum_smul, mem_sphere_zero_one_iff_sum_sq.mp (hn α), one_smul]

/-- For $\xi \perp n^{(\alpha)}$, the parallel projection of `blockRotLiftH1 mult V α ξ`
vanishes. -/
theorem blockParallelProj_blockRotLiftH1_of_inner_eq_zero {K N : ℕ} {mult : Fin K → ℕ}
    (n : (α : Fin K) → BlockVec N mult α) (V : H1RN K) {α : Fin K}
    {ξ : BlockVec N mult α} (hξ : inner ℝ ξ (n α) = 0) :
    blockParallelProj mult n (blockRotLiftH1 mult V α ξ) = 0 := by
  funext β
  rw [blockParallelProj_apply, Pi.zero_apply]
  by_cases hβα : β = α
  · subst hβα
    have hcongr : ∑ j : spectralBlock (N := N) mult β,
        (n β j) • blockRotLiftH1 mult V β ξ j.1 =
        ∑ j : spectralBlock (N := N) mult β, (ξ j * n β j) • V β := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [blockRotLiftH1_apply_of_mem mult V ξ j.2, smul_smul, mul_comm]
    have hsum0 : ∑ j : spectralBlock (N := N) mult β, ξ j * n β j = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hξ
    rw [hcongr, ← Finset.sum_smul, hsum0, zero_smul]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnotMem : j.1 ∉ spectralBlock (N := N) mult α :=
      Finset.disjoint_left.mp (disjoint_spectralBlock hβα) j.2
    rw [blockRotLiftH1_apply_of_notMem mult V ξ hnotMem, smul_zero]

/-- Pointwise inner-product contraction identity:
$\sum_{\ell=1}^N U_\ell(x) \phi_\ell(x) = \sum_{\beta=1}^K V_\beta(x) (P_n \phi)_\beta(x)$. -/
theorem sum_h1Rep_blockLiftH1_mul {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) (n : (α : Fin K) → BlockVec N mult α)
    (V : H1RN K) (φ : H1RN N) (x : ℝ) :
    ∑ i : Fin N, h1Rep (blockLiftH1 mult hsum n V i) x * h1Rep (φ i) x =
      ∑ β : Fin K, h1Rep (V β) x * h1Rep (blockParallelProj mult n φ β) x := by
  rw [sum_biUnion_spectralBlock hsum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← (spectralBlock (N := N) mult β).sum_attach
    (fun i ↦ h1Rep (blockLiftH1 mult hsum n V i) x * h1Rep (φ i) x),
    blockParallelProj_apply, h1Rep_sum, Finset.mul_sum, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockLiftH1_apply_of_mem hsum n V j.2, h1Rep_smul, h1Rep_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma deriv_sum_of_contDiff_one {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    deriv (fun x ↦ ∑ i ∈ s, f i x) = fun x ↦ ∑ i ∈ s, deriv (f i) x := by
  have hfn : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  ext x
  rw [hfn]
  exact deriv_sum fun i hi ↦ (hf i hi).differentiable one_ne_zero x

private lemma deriv_deriv_sum_of_contDiff_two {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x : ℝ) :
    deriv (deriv (fun t ↦ ∑ i ∈ s, f i t)) x = ∑ i ∈ s, deriv (deriv (f i)) x := by
  rw [deriv_sum_of_contDiff_one s fun i hi ↦ (hf i hi).of_le (by norm_num)]
  have hfn : (fun t ↦ ∑ i ∈ s, deriv (f i) t) = ∑ i ∈ s, deriv (f i) := by ext t; simp
  rw [hfn]
  exact deriv_sum fun i hi ↦ (hf i hi).deriv'.differentiable one_ne_zero x

/-- **First forward kernel inclusion**: if $p \in \ker_{H^1(\mathbb{R})^K} \mathcal{L}_V$ and
$n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$, then the parallel lift `blockLiftH1 mult hsum n p`
belongs to $\ker_{H^1(\mathbb{R})^N} \mathcal{L}_U$ around $U = \text{blockLiftH1}\,n\,V$. -/
theorem blockLiftH1_mem_h1KernelSubmodule {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V p : H1RN K} (hp : p ∈ h1KernelSubmodule μ V) :
    blockLiftH1 mult hsum n p ∈
      h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V) := by
  rw [mem_h1KernelSubmodule_iff, isLinearizedKernel_iff_linearizedOp_eq_zero] at hp ⊢
  obtain ⟨hc2, hop⟩ := hp
  refine ⟨fun i ↦ ?_, fun i x ↦ ?_⟩
  · have h_eq : h1Rep (blockLiftH1 mult hsum n p i) =
        fun t ↦ n (blockOfIndex mult hsum i) ⟨i, blockOfIndex_mem mult hsum i⟩ *
          h1Rep (p (blockOfIndex mult hsum i)) t := by
      ext t
      rw [blockLiftH1_apply, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
    rw [h_eq]
    exact contDiff_const.mul (hc2 (blockOfIndex mult hsum i))
  · set α := blockOfIndex mult hsum i
    set c := n α ⟨i, blockOfIndex_mem mult hsum i⟩
    have h_eq : h1Rep (blockLiftH1 mult hsum n p i) = fun t ↦ c * h1Rep (p α) t := by
      ext t
      rw [blockLiftH1_apply, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
    have hU_eq : h1Rep (blockLiftH1 mult hsum n V i) x = c * h1Rep (V α) x := by
      rw [blockLiftH1_apply, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
    have hop_α := hop α x
    rw [linearizedOp_apply, iteratedDeriv_succ, iteratedDeriv_one] at hop_α ⊢
    rw [multiSpectralParams_apply, nlsDensity_blockLiftH1 hsum hn V x,
      sum_h1Rep_blockLiftH1_mul hsum n V (blockLiftH1 mult hsum n p) x,
      blockParallelProj_blockLiftH1 hsum hn p, hU_eq, h_eq,
      deriv_deriv_const_mul_of_contDiff_two c (hc2 α) x]
    linear_combination c * hop_α

/-- **Second forward kernel inclusion**: if $V$ solves the reduced $K$-component NLS system,
$n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$, and $\xi \in (\mathbb{R} \cdot n^{(\alpha)})^\perp$,
then the rotational block lift `blockRotLiftH1 mult V α ξ` belongs to
$\ker_{H^1(\mathbb{R})^N} \mathcal{L}_U$ around $U = \text{blockLiftH1}\,n\,V$. -/
theorem blockRotLiftH1_mem_h1KernelSubmodule {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V) (α : Fin K)
    {ξ : BlockVec N mult α} (hξ : inner ℝ ξ (n α) = 0) :
    blockRotLiftH1 mult V α ξ ∈
      h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V) := by
  have hcl := hV_sol.isClassicalNLSSolution_h1Rep
  obtain ⟨hcl_c2, -⟩ := isClassicalNLSSolution_iff.mp hcl
  rw [mem_h1KernelSubmodule_iff, isLinearizedKernel_iff_linearizedOp_eq_zero]
  refine ⟨fun i ↦ ?_, fun i x ↦ ?_⟩
  · by_cases hi : i ∈ spectralBlock (N := N) mult α
    · have h_eq : h1Rep (blockRotLiftH1 mult V α ξ i) =
          fun t ↦ ξ ⟨i, hi⟩ * h1Rep (V α) t := by
        ext t
        rw [blockRotLiftH1_apply_of_mem mult V ξ hi, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
      rw [h_eq]
      exact contDiff_const.mul (hcl_c2 α)
    · rw [blockRotLiftH1_apply_of_notMem mult V ξ hi, h1Rep_zero]
      exact contDiff_const
  · rw [linearizedOp_apply, iteratedDeriv_succ, iteratedDeriv_one,
      nlsDensity_blockLiftH1 hsum hn V x,
      sum_h1Rep_blockLiftH1_mul hsum n V (blockRotLiftH1 mult V α ξ) x,
      blockParallelProj_blockRotLiftH1_of_inner_eq_zero n V hξ]
    have hsum0 : ∑ β : Fin K, h1Rep (V β) x * h1Rep ((0 : H1RN K) β) x = 0 := by
      simp
    rw [hsum0, mul_zero, sub_zero]
    by_cases hi : i ∈ spectralBlock (N := N) mult α
    · have h_eq : h1Rep (blockRotLiftH1 mult V α ξ i) =
          fun t ↦ ξ ⟨i, hi⟩ * h1Rep (V α) t := by
        ext t
        rw [blockRotLiftH1_apply_of_mem mult V ξ hi, h1Rep_smul, Pi.smul_apply, smul_eq_mul]
      rw [multiSpectralParams_eq_of_mem hsum hi, h_eq,
        deriv_deriv_const_mul_of_contDiff_two (ξ ⟨i, hi⟩) (hcl_c2 α) x, hcl.deriv_deriv_eq α x]
      ring
    · rw [blockRotLiftH1_apply_of_notMem mult V ξ hi, h1Rep_zero]
      have hd0 : deriv (deriv (0 : ℝ → ℝ)) x = 0 := by simp
      rw [hd0, Pi.zero_apply]
      ring

/-- **Parallel kernel projection**: for every $\phi \in \ker_{H^1(\mathbb{R})^N} \mathcal{L}_U$
around $U = \text{blockLiftH1}\,n\,V$ with $n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$, the
parallel projection `blockParallelProj mult n φ` belongs to
$\ker_{H^1(\mathbb{R})^K} \mathcal{L}_V$. -/
theorem blockParallelProj_mem_h1KernelSubmodule {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} {φ : H1RN N}
    (hφ : φ ∈ h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V)) :
    blockParallelProj mult n φ ∈ h1KernelSubmodule μ V := by
  rw [mem_h1KernelSubmodule_iff, isLinearizedKernel_iff_linearizedOp_eq_zero] at hφ ⊢
  obtain ⟨hc2, hop⟩ := hφ
  have hp_rep : ∀ α : Fin K, h1Rep (blockParallelProj mult n φ α) =
      fun t ↦ ∑ j : spectralBlock (N := N) mult α, n α j * h1Rep (φ j.1) t := fun α ↦ by
    ext t
    rw [blockParallelProj_apply, h1Rep_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h1Rep_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun α ↦ ?_, fun α x ↦ ?_⟩
  · rw [hp_rep α]
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul (hc2 j.1)
  · rw [linearizedOp_apply, iteratedDeriv_succ, iteratedDeriv_one]
    have hd2 : deriv (deriv (h1Rep (blockParallelProj mult n φ α))) x =
        ∑ j : spectralBlock (N := N) mult α, n α j * deriv (deriv (h1Rep (φ j.1))) x := by
      rw [hp_rep α, deriv_deriv_sum_of_contDiff_two Finset.univ
        (fun j _ ↦ contDiff_const.mul (hc2 j.1)) x]
      exact Finset.sum_congr rfl fun j _ ↦
        deriv_deriv_const_mul_of_contDiff_two (n α j) (hc2 j.1) x
    have hcomb : ∑ j : spectralBlock (N := N) mult α,
        n α j * linearizedOp (multiSpectralParams μ mult hsum)
          (fun i ↦ h1Rep (blockLiftH1 mult hsum n V i)) (fun i ↦ h1Rep (φ i)) j.1 x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hop j.1 x, mul_zero]
    have hcomb_expand : ∑ j : spectralBlock (N := N) mult α,
        n α j * linearizedOp (multiSpectralParams μ mult hsum)
          (fun i ↦ h1Rep (blockLiftH1 mult hsum n V i)) (fun i ↦ h1Rep (φ i)) j.1 x =
        -deriv (deriv (h1Rep (blockParallelProj mult n φ α))) x -
          μ α * h1Rep (blockParallelProj mult n φ α) x -
          2 * nlsDensity (fun β ↦ h1Rep (V β)) x * h1Rep (blockParallelProj mult n φ α) x -
          4 * (∑ j : spectralBlock (N := N) mult α, (n α j) ^ 2) * h1Rep (V α) x *
            ∑ β : Fin K, h1Rep (V β) x * h1Rep (blockParallelProj mult n φ β) x := by
      have hp_val : h1Rep (blockParallelProj mult n φ α) x =
          ∑ j : spectralBlock (N := N) mult α, n α j * h1Rep (φ j.1) x :=
        congrFun (hp_rep α) x
      have h4 : 4 * (∑ j : spectralBlock (N := N) mult α, (n α j) ^ 2) * h1Rep (V α) x *
          (∑ β : Fin K, h1Rep (V β) x * h1Rep (blockParallelProj mult n φ β) x) =
          ∑ j : spectralBlock (N := N) mult α,
            4 * (n α j) ^ 2 * h1Rep (V α) x *
              (∑ β : Fin K, h1Rep (V β) x * h1Rep (blockParallelProj mult n φ β) x) := by
        generalize (∑ β : Fin K, h1Rep (V β) x * h1Rep (blockParallelProj mult n φ β) x) = C
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      rw [hd2, hp_val, Finset.mul_sum, Finset.mul_sum, h4]
      simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [linearizedOp_apply, iteratedDeriv_succ, iteratedDeriv_one,
        multiSpectralParams_eq_of_mem hsum j.2, nlsDensity_blockLiftH1 hsum hn V x,
        sum_h1Rep_blockLiftH1_mul hsum n V φ x, blockLiftH1_apply_of_mem hsum n V j.2,
        h1Rep_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcomb_expand, mem_sphere_zero_one_iff_sum_sq.mp (hn α), mul_one] at hcomb
    exact hcomb

/-- Evaluation of a sum over all blocks of rotational lifts `blockRotLiftH1` at an index
$i \in I_\beta$. -/
theorem sum_blockRotLiftH1_apply_of_mem {K N : ℕ} (mult : Fin K → ℕ) (V : H1RN K)
    (ξ : (α : Fin K) → BlockVec N mult α) {β : Fin K} {i : Fin N}
    (hi : i ∈ spectralBlock (N := N) mult β) :
    (∑ α : Fin K, blockRotLiftH1 mult V α (ξ α)) i = (ξ β ⟨i, hi⟩) • V β := by
  rw [Finset.sum_apply, Finset.sum_eq_single β]
  · exact blockRotLiftH1_apply_of_mem mult V (ξ β) hi
  · intro α _ hαβ
    have hnotMem : i ∉ spectralBlock (N := N) mult α :=
      Finset.disjoint_left.mp (disjoint_spectralBlock hαβ.symm) hi
    exact blockRotLiftH1_apply_of_notMem mult V (ξ α) hnotMem
  · intro hnotMem
    exact absurd (Finset.mem_univ β) hnotMem

/-- **Reverse & full linearized kernel decomposition**: $\phi \in \ker_{H^1(\mathbb{R})^N}
\mathcal{L}_U$ around $U = \text{blockLiftH1}\,n\,V$ if and only if its parallel projection
`blockParallelProj mult n φ` belongs to $\ker_{H^1(\mathbb{R})^K} \mathcal{L}_V$ and there exist
unique orthogonal block vectors $\xi^{(\alpha)} \in (\mathbb{R} \cdot n^{(\alpha)})^\perp$ such
that $\phi = \text{blockLiftH1}\,n\,(P_n \phi) + \sum_{\alpha=1}^K \Psi^{(\alpha,\xi^{(\alpha)})}$.
-/
theorem mem_h1KernelSubmodule_blockLiftH1_iff {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V) (hV_ne : ∀ α : Fin K, V α ≠ 0)
    {φ : H1RN N} :
    φ ∈ h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V) ↔
      blockParallelProj mult n φ ∈ h1KernelSubmodule μ V ∧
        ∃! ξ : (α : Fin K) → BlockVec N mult α,
          (∀ α : Fin K, inner ℝ (ξ α) (n α) = 0) ∧
            φ = blockLiftH1 mult hsum n (blockParallelProj mult n φ) +
              ∑ α : Fin K, blockRotLiftH1 mult V α (ξ α) := by
  refine ⟨fun hφ ↦ ?_, fun ⟨hp, hξ_ex⟩ ↦ ?_⟩
  · have hp : blockParallelProj mult n φ ∈ h1KernelSubmodule μ V :=
      blockParallelProj_mem_h1KernelSubmodule hsum hn hφ
    have hp_lift : blockLiftH1 mult hsum n (blockParallelProj mult n φ) ∈
        h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V) :=
      blockLiftH1_mem_h1KernelSubmodule hsum hn hp
    let r : H1RN N := φ - blockLiftH1 mult hsum n (blockParallelProj mult n φ)
    have hr_ker : r ∈ h1KernelSubmodule (multiSpectralParams μ mult hsum)
        (blockLiftH1 mult hsum n V) :=
      (h1KernelSubmodule _ _).sub_mem hφ hp_lift
    have hr_proj : blockParallelProj mult n r = 0 := by
      change blockParallelProjLinear mult n
        (φ - blockLiftH1 mult hsum n (blockParallelProj mult n φ)) = 0
      rw [map_sub, blockParallelProjLinear_apply, blockParallelProjLinear_apply,
        blockParallelProj_blockLiftH1 hsum hn, sub_self]
    rw [mem_h1KernelSubmodule_iff, isLinearizedKernel_iff_linearizedOp_eq_zero] at hr_ker
    obtain ⟨hr_c2, hr_op⟩ := hr_ker
    have hcl_V := hV_sol.isClassicalNLSSolution_h1Rep
    obtain ⟨hcl_V_c2, -⟩ := isClassicalNLSSolution_iff.mp hcl_V
    have hex_coord : ∀ (α : Fin K) (j : spectralBlock (N := N) mult α),
        ∃ c : ℝ, r j.1 = c • V α := fun α j ↦ by
      let q : ℝ → ℝ := fun x ↦ -(2 * nlsDensity (fun β ↦ h1Rep (V β)) x + μ α)
      have hq : Continuous q := by
        have hS := continuous_nlsDensity_h1Rep V
        fun_prop
      have hr_eq : ∀ x, deriv (deriv (h1Rep (r j.1))) x = q x * h1Rep (r j.1) x := fun x ↦ by
        have hx := hr_op j.1 x
        rw [linearizedOp_apply, iteratedDeriv_succ, iteratedDeriv_one,
          multiSpectralParams_eq_of_mem hsum j.2, nlsDensity_blockLiftH1 hsum hn V x,
          sum_h1Rep_blockLiftH1_mul hsum n V r x, hr_proj] at hx
        have hsum0 : ∑ β : Fin K, h1Rep (V β) x * h1Rep ((0 : H1RN K) β) x = 0 := by simp
        rw [hsum0, mul_zero, sub_zero] at hx
        dsimp only [q]
        linarith
      have hV_eq : ∀ x, deriv (deriv (h1Rep (V α))) x = q x * h1Rep (V α) x := fun x ↦ by
        rw [hcl_V.deriv_deriv_eq α x]
        dsimp only [q]
        ring
      exact exists_smul_eq_of_same_potential_h1 hq (hr_c2 j.1) (hcl_V_c2 α) hr_eq hV_eq (hV_ne α)
    let ξ : (α : Fin K) → BlockVec N mult α :=
      fun α ↦ WithLp.toLp 2 fun j ↦ (hex_coord α j).choose
    have hξ_eq : ∀ (α : Fin K) (j : spectralBlock (N := N) mult α),
        r j.1 = (ξ α j) • V α := fun α j ↦ (hex_coord α j).choose_spec
    have hξ_orth : ∀ α : Fin K, inner ℝ (ξ α) (n α) = 0 := fun α ↦ by
      have hproj_α : blockParallelProj mult n r α = 0 := by rw [hr_proj]; rfl
      rw [blockParallelProj_apply] at hproj_α
      have hcongr : ∑ j : spectralBlock (N := N) mult α, (n α j) • r j.1 =
          (∑ j : spectralBlock (N := N) mult α, ξ α j * n α j) • V α := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hξ_eq α j, smul_smul, mul_comm]
      rw [hcongr] at hproj_α
      have hsum0 : ∑ j : spectralBlock (N := N) mult α, ξ α j * n α j = 0 :=
        (smul_eq_zero.mp hproj_α).resolve_right (hV_ne α)
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hsum0
    have hφ_decomp : φ = blockLiftH1 mult hsum n (blockParallelProj mult n φ) +
        ∑ α : Fin K, blockRotLiftH1 mult V α (ξ α) := by
      ext i : 1
      set α := blockOfIndex mult hsum i
      have hi : i ∈ spectralBlock (N := N) mult α := blockOfIndex_mem mult hsum i
      rw [Pi.add_apply, sum_blockRotLiftH1_apply_of_mem mult V ξ hi, ← hξ_eq α ⟨i, hi⟩]
      dsimp only [r]
      rw [Pi.sub_apply, add_sub_cancel]
    refine ⟨hp, ξ, ⟨hξ_orth, hφ_decomp⟩, fun ξ' ⟨_, hφ_decomp'⟩ ↦ ?_⟩
    funext α
    ext j
    have heval := congrFun (hφ_decomp'.symm.trans hφ_decomp) j.1
    rw [Pi.add_apply, Pi.add_apply, add_right_inj,
      sum_blockRotLiftH1_apply_of_mem mult V ξ' j.2,
      sum_blockRotLiftH1_apply_of_mem mult V ξ j.2] at heval
    have hsub : (ξ' α j - ξ α j) • V α = 0 := by
      rw [sub_smul, heval, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hV_ne α))
  · obtain ⟨ξ, ⟨hξ_orth, hφ_eq⟩, -⟩ := hξ_ex
    rw [hφ_eq]
    refine (h1KernelSubmodule _ _).add_mem (blockLiftH1_mem_h1KernelSubmodule hsum hn hp) ?_
    exact (h1KernelSubmodule _ _).sum_mem fun α _ ↦
      blockRotLiftH1_mem_h1KernelSubmodule hsum hn hV_sol α (hξ_orth α)

/-- Bundled $\mathbb{R}$-linear synthesis map from
$\ker_{H^1(\mathbb{R})^K} \mathcal{L}_V \times \prod_{\alpha=1}^K
(\mathbb{R} \cdot n^{(\alpha)})^\perp$ into $\ker_{H^1(\mathbb{R})^N} \mathcal{L}_U$. -/
def h1KernelBlockSynthesisLinear {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V) :
    (h1KernelSubmodule μ V × ((α : Fin K) → ↥(ℝ ∙ n α)ᗮ)) →ₗ[ℝ]
      h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V) where
  toFun pair :=
    ⟨blockLiftH1 mult hsum n pair.1.1 +
        ∑ α : Fin K, blockRotLiftH1 mult V α (pair.2 α).1,
      (h1KernelSubmodule _ _).add_mem
        (blockLiftH1_mem_h1KernelSubmodule hsum hn pair.1.2)
        ((h1KernelSubmodule _ _).sum_mem fun α _ ↦
          blockRotLiftH1_mem_h1KernelSubmodule hsum hn hV_sol α
            (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (pair.2 α).2))⟩
  map_add' q₁ q₂ := by
    apply Subtype.ext
    change blockLiftH1Linear mult hsum n (q₁.1.1 + q₂.1.1) +
        ∑ α : Fin K, blockRotLiftH1Linear mult V α ((q₁.2 α).1 + (q₂.2 α).1) =
      (blockLiftH1Linear mult hsum n q₁.1.1 +
          ∑ α : Fin K, blockRotLiftH1Linear mult V α (q₁.2 α).1) +
        (blockLiftH1Linear mult hsum n q₂.1.1 +
          ∑ α : Fin K, blockRotLiftH1Linear mult V α (q₂.2 α).1)
    simp only [map_add, Finset.sum_add_distrib]
    abel
  map_smul' c q := by
    apply Subtype.ext
    change blockLiftH1Linear mult hsum n (c • q.1.1) +
        ∑ α : Fin K, blockRotLiftH1Linear mult V α (c • (q.2 α).1) =
      c • (blockLiftH1Linear mult hsum n q.1.1 +
        ∑ α : Fin K, blockRotLiftH1Linear mult V α (q.2 α).1)
    simp only [map_smul, Finset.smul_sum, smul_add]

@[simp, grind =]
theorem coe_h1KernelBlockSynthesisLinear_apply {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V)
    (pair : h1KernelSubmodule μ V × ((α : Fin K) → ↥(ℝ ∙ n α)ᗮ)) :
    (h1KernelBlockSynthesisLinear hsum hn hV_sol pair : H1RN N) =
      blockLiftH1 mult hsum n pair.1.1 +
        ∑ α : Fin K, blockRotLiftH1 mult V α (pair.2 α).1 := by
  rfl

/-- **Canonical linear equivalence for the repeated-parameter linearized kernel**:
$$\ker_{H^1(\mathbb{R})^N} \mathcal{L}_U
  \simeq_{\mathbb{R}} \ker_{H^1(\mathbb{R})^K} \mathcal{L}_V
    \times \prod_{\alpha=1}^K (\mathbb{R} \cdot n^{(\alpha)})^\perp.$$ -/
def h1KernelSubmoduleBlockLiftEquiv {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V) (hV_ne : ∀ α : Fin K, V α ≠ 0) :
    h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V) ≃ₗ[ℝ]
      h1KernelSubmodule μ V × ((α : Fin K) → ↥(ℝ ∙ n α)ᗮ) :=
  (LinearEquiv.ofBijective (h1KernelBlockSynthesisLinear hsum hn hV_sol) <| by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      have hval : (h1KernelBlockSynthesisLinear hsum hn hV_sol (q₁ - q₂) : H1RN N) = 0 := by
        rw [map_sub, hq, sub_self, ZeroMemClass.coe_zero]
      rw [coe_h1KernelBlockSynthesisLinear_apply] at hval
      have hp0 : (q₁ - q₂).1.1 = 0 := by
        have hproj := congrArg (blockParallelProjLinear mult n) hval
        rw [map_zero, map_add, map_sum] at hproj
        have hrot0 : ∑ α : Fin K, blockParallelProjLinear mult n
            (blockRotLiftH1 mult V α ((q₁ - q₂).2 α).1) = 0 :=
          Finset.sum_eq_zero fun α _ ↦
            blockParallelProj_blockRotLiftH1_of_inner_eq_zero n V
              (Submodule.mem_orthogonal_singleton_iff_inner_left.mp ((q₁ - q₂).2 α).2)
        rw [hrot0, add_zero, blockParallelProjLinear_apply,
          blockParallelProj_blockLiftH1 hsum hn] at hproj
        exact hproj
      have hrot_sum : ∑ α : Fin K, blockRotLiftH1 mult V α ((q₁ - q₂).2 α).1 = 0 := by
        have h1 : blockLiftH1 mult hsum n (q₁ - q₂).1.1 = 0 := by
          rw [hp0]; exact (blockLiftH1Linear mult hsum n).map_zero
        rwa [h1, zero_add] at hval
      have hξ0 : (q₁ - q₂).2 = 0 := by
        funext α
        apply Subtype.ext
        ext j
        have heval := congrFun hrot_sum j.1
        rw [sum_blockRotLiftH1_apply_of_mem mult V (fun β ↦ ((q₁ - q₂).2 β).1) j.2,
          Pi.zero_apply] at heval
        exact (smul_eq_zero.mp heval).resolve_right (hV_ne α)
      have hsub0 : q₁ - q₂ = 0 := Prod.ext (Subtype.ext hp0) hξ0
      exact sub_eq_zero.mp hsub0
    · rintro ⟨φ, hφ⟩
      obtain ⟨hp, ξ, ⟨hξ_orth, hφ_eq⟩, -⟩ :=
        (mem_h1KernelSubmodule_blockLiftH1_iff hsum hn hV_sol hV_ne).mp hφ
      refine ⟨(⟨blockParallelProj mult n φ, hp⟩, fun α ↦
          ⟨ξ α, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hξ_orth α)⟩), ?_⟩
      apply Subtype.ext
      exact hφ_eq.symm).symm

@[simp, grind =]
theorem coe_h1KernelSubmoduleBlockLiftEquiv_symm_apply {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V) (hV_ne : ∀ α : Fin K, V α ≠ 0)
    (pair : h1KernelSubmodule μ V × ((α : Fin K) → ↥(ℝ ∙ n α)ᗮ)) :
    ((h1KernelSubmoduleBlockLiftEquiv hsum hn hV_sol hV_ne).symm pair : H1RN N) =
      blockLiftH1 mult hsum n pair.1.1 +
        ∑ α : Fin K, blockRotLiftH1 mult V α (pair.2 α).1 := by
  rfl

/-- The first component of `h1KernelSubmoduleBlockLiftEquiv` coincides with `blockParallelProj`. -/
@[simp, grind =]
theorem coe_fst_h1KernelSubmoduleBlockLiftEquiv_apply {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V) (hV_ne : ∀ α : Fin K, V α ≠ 0)
    (φ : h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V)) :
    ((h1KernelSubmoduleBlockLiftEquiv hsum hn hV_sol hV_ne φ).1 : H1RN K) =
      blockParallelProj mult n φ.1 := by
  set pair := h1KernelSubmoduleBlockLiftEquiv hsum hn hV_sol hV_ne φ
  have hsymm : (h1KernelSubmoduleBlockLiftEquiv hsum hn hV_sol hV_ne).symm pair = φ :=
    (h1KernelSubmoduleBlockLiftEquiv hsum hn hV_sol hV_ne).symm_apply_apply φ
  have hval : (φ : H1RN N) =
      blockLiftH1 mult hsum n pair.1.1 +
        ∑ α : Fin K, blockRotLiftH1 mult V α (pair.2 α).1 := by
    rw [← hsymm, coe_h1KernelSubmoduleBlockLiftEquiv_symm_apply]
  have hproj := congrArg (blockParallelProjLinear mult n) hval
  rw [map_add, map_sum] at hproj
  have hrot0 : ∑ α : Fin K, blockParallelProjLinear mult n
      (blockRotLiftH1 mult V α (pair.2 α).1) = 0 :=
    Finset.sum_eq_zero fun α _ ↦
      blockParallelProj_blockRotLiftH1_of_inner_eq_zero n V
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (pair.2 α).2)
  rw [hrot0, add_zero, blockParallelProjLinear_apply, blockParallelProjLinear_apply,
    blockParallelProj_blockLiftH1 hsum hn] at hproj
  exact hproj.symm

/-- Submodule span characterization of $\ker_{H^1(\mathbb{R})^N} \mathcal{L}_U$: whenever a set
`S : Set (H1RN K)` spans the reduced kernel `h1KernelSubmodule μ V`, the full kernel
`h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V)` is spanned by the
parallel lifts `blockLiftH1 mult hsum n '' S` together with the rotational block lifts
`⋃ α, blockRotLiftH1 mult V α '' (ℝ ∙ n α)ᗮ`. -/
theorem h1KernelSubmodule_blockLiftH1_eq_span {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V) (hV_ne : ∀ α : Fin K, V α ≠ 0)
    {S : Set (H1RN K)} (hS : Submodule.span ℝ S = h1KernelSubmodule μ V) :
    h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V) =
      Submodule.span ℝ ((blockLiftH1 mult hsum n '' S) ∪
        ⋃ α : Fin K, blockRotLiftH1 mult V α '' ((ℝ ∙ n α)ᗮ : Set (BlockVec N mult α))) := by
  apply le_antisymm
  · intro φ hφ
    obtain ⟨hp, ξ, ⟨hξ_orth, hφ_eq⟩, -⟩ :=
      (mem_h1KernelSubmodule_blockLiftH1_iff hsum hn hV_sol hV_ne).mp hφ
    rw [hφ_eq]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun α _ ↦ ?_)
    · have hpS : blockParallelProj mult n φ ∈ Submodule.span ℝ S := hS.symm ▸ hp
      have hmap : blockLiftH1Linear mult hsum n (blockParallelProj mult n φ) ∈
          (Submodule.span ℝ S).map (blockLiftH1Linear mult hsum n) :=
        Submodule.mem_map_of_mem hpS
      rw [LinearMap.map_span] at hmap
      exact Submodule.span_mono Set.subset_union_left hmap
    · refine Submodule.subset_span (Set.mem_union_right _ ?_)
      exact Set.mem_iUnion.mpr ⟨α, ξ α,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hξ_orth α), rfl⟩
  · rw [Submodule.span_le]
    rintro ψ (⟨p, hpS, rfl⟩ | hrot)
    · exact blockLiftH1_mem_h1KernelSubmodule hsum hn (hS ▸ Submodule.subset_span hpS)
    · rcases Set.mem_iUnion.mp hrot with ⟨α, ξ, hξ, rfl⟩
      exact blockRotLiftH1_mem_h1KernelSubmodule hsum hn hV_sol α
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hξ)

/-- The tangent space $(\mathbb{R} \cdot v)^\perp$ to the unit sphere
$\mathbb{S}^{k_\alpha - 1} \subset \mathbb{R}^{I_\alpha}$ at any $v \in \mathbb{S}^{k_\alpha - 1}$
has dimension $k_\alpha - 1$. -/
theorem finrank_orthogonal_span_blockVec {K N : ℕ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {α : Fin K} {v : BlockVec N mult α}
    (hv : v ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    Module.finrank ℝ ↥(ℝ ∙ v)ᗮ = mult α - 1 := by
  have hpos : 0 < mult α := pos_mult_of_mem_sphere_zero_one hsum hv
  have hv_ne : v ≠ 0 := by
    rintro rfl
    have h1 := mem_sphere_zero_one_iff_sum_sq.mp hv
    simp at h1
  refine Submodule.finrank_add_finrank_orthogonal' ?_
  rw [finrank_span_singleton hv_ne, finrank_euclideanSpace, Fintype.card_coe,
    card_spectralBlock hsum α]
  omega

/-- Finite-dimensionality transfer: if the reduced linearized kernel `h1KernelSubmodule μ V` is
finite-dimensional over $\mathbb{R}$, then so is the full repeated-parameter kernel
`h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V)`. -/
theorem finiteDimensional_h1KernelSubmodule_blockLiftH1 {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V) (hV_ne : ∀ α : Fin K, V α ≠ 0)
    [FiniteDimensional ℝ (h1KernelSubmodule μ V)] :
    FiniteDimensional ℝ
      (h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V)) :=
  Module.Finite.equiv (h1KernelSubmoduleBlockLiftEquiv hsum hn hV_sol hV_ne).symm

/-- **Dimension formula for the repeated-parameter linearized kernel**: if the reduced kernel
$\ker_{H^1(\mathbb{R})^K} \mathcal{L}_V$ is finite-dimensional of dimension $K$, then the full
kernel $\ker_{H^1(\mathbb{R})^N} \mathcal{L}_U$ around $U = \text{blockLiftH1}\,n\,V$ has dimension
$K + \sum_{\alpha=1}^K (k_\alpha - 1) = N$. -/
theorem finrank_h1KernelSubmodule_blockLiftH1 {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    {V : H1RN K} (hV_sol : IsNLSSolution μ V) (hV_ne : ∀ α : Fin K, V α ≠ 0)
    [FiniteDimensional ℝ (h1KernelSubmodule μ V)]
    (hdim : Module.finrank ℝ (h1KernelSubmodule μ V) = K) :
    Module.finrank ℝ
      (h1KernelSubmodule (multiSpectralParams μ mult hsum) (blockLiftH1 mult hsum n V)) = N := by
  rw [(h1KernelSubmoduleBlockLiftEquiv hsum hn hV_sol hV_ne).finrank_eq,
    Module.finrank_prod, hdim, Module.finrank_pi_fintype ℝ]
  have horth : ∑ α : Fin K, Module.finrank ℝ ↥(ℝ ∙ n α)ᗮ = ∑ α : Fin K, (mult α - 1) :=
    Finset.sum_congr rfl fun α _ ↦ finrank_orthogonal_span_blockVec hsum (hn α)
  rw [horth]
  calc K + ∑ α : Fin K, (mult α - 1)
      = (∑ _α : Fin K, 1) + ∑ α : Fin K, (mult α - 1) := by simp
    _ = ∑ α : Fin K, (1 + (mult α - 1)) := Finset.sum_add_distrib.symm
    _ = ∑ α : Fin K, mult α := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hpos := pos_mult_of_mem_sphere_zero_one hsum (hn α)
        omega
    _ = N := hsum

/-! ### Section 5: Concrete $N$-component hyperbolic secant benchmark witness -/

/-- Non-vacuity benchmark for arbitrary $N \ge 1$: lifting the scalar hyperbolic secant soliton
`sechH1 η hη` along any unit vector $n^{(0)} \in \mathbb{S}^{N - 1}$ produces a nonzero weak and
classical $H^1(\mathbb{R})^N$ solution of the $N$-component Manakov cubic NLS system with equal
spectral parameters $\nu_i = -\eta^2$. -/
theorem isNLSSolution_singleBlock_sechH1 {N : ℕ} {η : ℝ} (hη : 0 < η)
    (hsum : ∑ _α : Fin 1, N = N)
    {n : (α : Fin 1) → BlockVec N (fun _ ↦ N) α}
    (hn : ∀ α : Fin 1, n α ∈ Metric.sphere (0 : BlockVec N (fun _ ↦ N) α) 1) :
    IsNLSSolution (multiSpectralParams (fun _ : Fin 1 ↦ -η ^ 2) (fun _ ↦ N) hsum)
      (blockLiftH1 (fun _ : Fin 1 ↦ N) hsum n (fun _ : Fin 1 ↦ sechH1 η hη)) :=
  (isNLSSolution_blockLiftH1_iff hsum hn).mpr (isNLSSolution_single_sechH1 hη)

end Papers.arxiv_2606_16544
