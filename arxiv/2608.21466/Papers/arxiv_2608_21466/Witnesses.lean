module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Youjia Wang, "Spectral
   partitioning for $k$-block averaging kernels of finite Markov chains", arXiv:2608.21466 (v1),
   https://arxiv.org/abs/2608.21466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21466.AdditiveMixture
public import Papers.arxiv_2608_21466.MultiHorizon
public import Papers.arxiv_2608_21466.TwoBlockSweep

/-!
# Joint Non-Vacuity Witnesses and Concrete Structural Separations

Concrete witness on $X = \mathrm{Fin}\,4$ with the lazy 4-cycle Markov kernel
$P = \frac{1}{4} I_4 + \frac{3}{4} C_4$ and uniform $\pi \equiv \frac{1}{4}$:

1. **Primitive reversible Markov chain**: `lazyCycle4` is row-stochastic, $\pi$-reversible, and
   primitive (`0 < (lazyCycle4 ^ 2) x y` everywhere).
2. **Exact spectrum of $P$ and $P^2$**: explicit $\pi$-orthonormal centered eigenbases showing
   `signedEigVal = ![-1/2, 1/4, 1/4]` while `sqEigVal = ![1/16, 1/16, 1/4]`, realizing the
   reversal between signed eigenvalue order (`-1/2 < 1/4`) and squared magnitude order
   (`1/16 < 1/4`).
3. **Structural separations from Sections 5.4 and 6.1**:
   * $G_{\mathcal O} P^2 \ne (G_{\mathcal O} P)^2$ on the singleton cut $S_0 = \{0\}$.
   * Opposite cut rankings between $F$ and $H$: $F(\{0,1\}) = 1/16 < 1/4 = F(\{0,2\})$,
     whereas $H(\{0,2\}) = 3/32 < 15/32 = H(\{0,1\})$.
4. **Joint satisfiability of main theorems**: non-vacuous instantiations of
   `relaxedLowerBound_le_frobeniusObj`, `frobeniusObj_eq_fMutualInfo`, `twoBlockSweep_chain`,
   `twoBlockSweep_of_card_image_eq_two`, `kSandwich`, `hSandwich`, `finiteHorizon_sandwich`, and
   `discountedHorizon_sandwich` on `lazyCycle4`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2608_21466

/-! ### 1. Eigenvalue Uniqueness via Ky Fan Variational Sums -/

section EigenvalueUniqueness

private lemma sumBottomEigVals_succ {X : Type*} [Fintype X]
    (μ : Fin (Fintype.card X - 1) → ℝ) {m : ℕ} (hm : m < Fintype.card X - 1) :
    sumBottomEigVals μ (m + 1) - sumBottomEigVals μ m = μ ⟨m, hm⟩ := by
  rw [sumBottomEigVals_eq_sum_fin (by omega), sumBottomEigVals_eq_sum_fin (by omega),
    Fin.sum_univ_castSucc]
  simp

/-- Any two monotone eigenvalue lists admitting $\pi$-orthonormal eigenbases of the same
reversible matrix `B` agree identically, by Ky Fan variational uniqueness. -/
lemma eigVal_eq_of_isEigenbasisFor {X : Type*} [Fintype X] {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {μ₁ μ₂ : Fin (Fintype.card X - 1) → ℝ}
    (hmono₁ : Monotone μ₁) (hmono₂ : Monotone μ₂) {u₁ u₂ : Fin (Fintype.card X - 1) → X → ℝ}
    (hu₁ : IsEigenbasisFor B π μ₁ u₁) (hu₂ : IsEigenbasisFor B π μ₂ u₂) : μ₁ = μ₂ := by
  have hsum (m : ℕ) (hm : m ≤ Fintype.card X - 1) :
      sumBottomEigVals μ₁ m = sumBottomEigVals μ₂ m := by
    rw [sumBottomEigVals_eq_sInf_frame hπ hπ_pos hmono₁ hu₁ hm,
      sumBottomEigVals_eq_sInf_frame hπ hπ_pos hmono₂ hu₂ hm]
  ext j
  rw [← sumBottomEigVals_succ μ₁ j.2, hsum (j.1 + 1) (by omega), hsum j.1 (by omega),
    sumBottomEigVals_succ μ₂ j.2]

end EigenvalueUniqueness

/-! ### 2. Lazy 4-Cycle Kernel, Uniform Measure, and Primitivity -/

section LazyCycleWitness

/-- Lazy 4-cycle transition matrix $P = \frac{1}{4} I_4 + \frac{3}{4} C_4$ on `Fin 4`. -/
noncomputable def lazyCycle4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun x y ↦ if x = y then 1 / 4 else if y - x = 1 ∨ y - x = 3 then 3 / 8 else 0

lemma lazyCycle4_def : lazyCycle4 = Matrix.of fun x y : Fin 4 ↦
    if x = y then 1 / 4 else if y - x = 1 ∨ y - x = 3 then 3 / 8 else 0 := by rfl

@[simp, grind =]
lemma lazyCycle4_apply (x y : Fin 4) : lazyCycle4 x y =
    if x = y then 1 / 4 else if y - x = 1 ∨ y - x = 3 then 3 / 8 else 0 := by rfl

private lemma fin4_adj_iff (x y : Fin 4) :
    (y - x = 1 ∨ y - x = 3) ↔ ((y.1 + 4 - x.1) % 4 = 1 ∨ (y.1 + 4 - x.1) % 4 = 3) := by
  revert x y; decide

private lemma lazyCycle4_eq_nat (x y : Fin 4) : lazyCycle4 x y =
    if x.1 = y.1 then 1 / 4
    else if (y.1 + 4 - x.1) % 4 = 1 ∨ (y.1 + 4 - x.1) % 4 = 3 then 3 / 8 else 0 := by
  rw [lazyCycle4_apply]
  simp only [fin4_adj_iff]
  simp only [Fin.ext_iff]

/-- Uniform probability distribution $\pi \equiv \frac{1}{4}$ on `Fin 4`. -/
noncomputable def uniformFourProb : Fin 4 → ℝ := fun _ ↦ 1 / 4

lemma uniformFourProb_def : uniformFourProb = fun _ : Fin 4 ↦ (1 / 4 : ℝ) := by rfl

@[simp, grind =]
lemma uniformFourProb_apply (x : Fin 4) : uniformFourProb x = 1 / 4 := by rfl

lemma isProbDist_uniformFourProb : IsProbDist uniformFourProb := by
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  norm_num [uniformFourProb_apply]

lemma uniformFourProb_pos (x : Fin 4) : 0 < uniformFourProb x := by
  norm_num [uniformFourProb_apply]

lemma isStochasticMatrix_lazyCycle4 : IsStochasticMatrix lazyCycle4 := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> · simp only [lazyCycle4_eq_nat]; norm_num
  · fin_cases x <;> · simp only [Fin.sum_univ_four, lazyCycle4_eq_nat]; norm_num

lemma isReversibleMeasure_lazyCycle4 : IsReversibleMeasure lazyCycle4 uniformFourProb := by
  intro x y
  fin_cases x <;> fin_cases y <;> rfl

lemma lazyCycle4_sq_apply_pos (x y : Fin 4) : 0 < (lazyCycle4 ^ 2) x y := by
  fin_cases x <;> fin_cases y <;>
    · simp only [sq, Matrix.mul_apply, Fin.sum_univ_four, lazyCycle4_eq_nat]; norm_num

/-- `lazyCycle4` is primitive (hence irreducible and aperiodic) because every entry of
`lazyCycle4 ^ 2` is strictly positive. -/
theorem isPrimitive_lazyCycle4 : lazyCycle4.IsPrimitive :=
  ⟨isStochasticMatrix_lazyCycle4.nonneg, 2, by norm_num, lazyCycle4_sq_apply_pos⟩

end LazyCycleWitness

/-! ### 3. Explicit Eigenbases and Spectrum Reversal between $P$ and $P^2$ -/

section LazyCycleSpectrum

private lemma fin3_surj (j : Fin (Fintype.card (Fin 4) - 1)) :
    ∃ k : Fin 3, Fin.cast (by simp : 3 = Fintype.card (Fin 4) - 1) k = j :=
  ⟨j.cast (by simp), by ext; rfl⟩

private lemma fin3_cast_cancel (k : Fin 3) {h₁ : 3 = Fintype.card (Fin 4) - 1}
    {h₂ : Fintype.card (Fin 4) - 1 = 3} :
    Fin.cast h₂ (Fin.cast h₁ k) = k := by
  ext; simp

/-- Centered eigenfunction $(1, 1, -1, -1)$ of `lazyCycle4` with eigenvalue `1/4`. -/
def cycleEigAdjacent : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- Centered eigenfunction $(1, -1, -1, 1)$ of `lazyCycle4` with eigenvalue `1/4`. -/
def cycleEigDiag : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- Centered eigenfunction $(1, -1, 1, -1)$ of `lazyCycle4` with eigenvalue `-1/2`. -/
def cycleEigAlternating : Fin 4 → ℝ := ![1, -1, 1, -1]

lemma cycleEigAdjacent_def : cycleEigAdjacent = ![1, 1, -1, -1] := by rfl
lemma cycleEigDiag_def : cycleEigDiag = ![1, -1, -1, 1] := by rfl
lemma cycleEigAlternating_def : cycleEigAlternating = ![1, -1, 1, -1] := by rfl

/-- Ordered $\pi$-orthonormal eigenbasis of `lazyCycle4` for `![-1/2, 1/4, 1/4]`. -/
def lazyCycle4SignedBasis : Fin (Fintype.card (Fin 4) - 1) → Fin 4 → ℝ :=
  ![cycleEigAlternating, cycleEigAdjacent, cycleEigDiag] ∘
    Fin.cast (by simp : Fintype.card (Fin 4) - 1 = 3)

/-- Ordered $\pi$-orthonormal eigenbasis of `lazyCycle4 ^ 2` for `![1/16, 1/16, 1/4]`. -/
def lazyCycle4SqBasis : Fin (Fintype.card (Fin 4) - 1) → Fin 4 → ℝ :=
  ![cycleEigAdjacent, cycleEigDiag, cycleEigAlternating] ∘
    Fin.cast (by simp : Fintype.card (Fin 4) - 1 = 3)

/-- Monotone signed eigenvalue list `![-1/2, 1/4, 1/4]` of `lazyCycle4` on $\ell^2_0(\pi)$. -/
noncomputable def lazyCycle4SignedEigVals : Fin (Fintype.card (Fin 4) - 1) → ℝ :=
  ![(-1 / 2 : ℝ), 1 / 4, 1 / 4] ∘ Fin.cast (by simp : Fintype.card (Fin 4) - 1 = 3)

/-- Monotone squared eigenvalue list `![1/16, 1/16, 1/4]` of `lazyCycle4 ^ 2` on
$\ell^2_0(\pi)$. -/
noncomputable def lazyCycle4SqEigVals : Fin (Fintype.card (Fin 4) - 1) → ℝ :=
  ![(1 / 16 : ℝ), 1 / 16, 1 / 4] ∘ Fin.cast (by simp : Fintype.card (Fin 4) - 1 = 3)

lemma lazyCycle4SignedBasis_def : lazyCycle4SignedBasis =
    ![cycleEigAlternating, cycleEigAdjacent, cycleEigDiag] ∘
      Fin.cast (by simp : Fintype.card (Fin 4) - 1 = 3) := by rfl

lemma lazyCycle4SqBasis_def : lazyCycle4SqBasis =
    ![cycleEigAdjacent, cycleEigDiag, cycleEigAlternating] ∘
      Fin.cast (by simp : Fintype.card (Fin 4) - 1 = 3) := by rfl

lemma lazyCycle4SignedEigVals_def : lazyCycle4SignedEigVals =
    ![(-1 / 2 : ℝ), 1 / 4, 1 / 4] ∘ Fin.cast (by simp : Fintype.card (Fin 4) - 1 = 3) := by rfl

lemma lazyCycle4SqEigVals_def : lazyCycle4SqEigVals =
    ![(1 / 16 : ℝ), 1 / 16, 1 / 4] ∘ Fin.cast (by simp : Fintype.card (Fin 4) - 1 = 3) := by rfl

private lemma lazyCycle4_mulVec_adjacent :
    lazyCycle4 *ᵥ cycleEigAdjacent = (1 / 4 : ℝ) • cycleEigAdjacent := by
  ext x; fin_cases x <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, lazyCycle4_eq_nat,
        cycleEigAdjacent_def]
      norm_num

private lemma lazyCycle4_mulVec_diag :
    lazyCycle4 *ᵥ cycleEigDiag = (1 / 4 : ℝ) • cycleEigDiag := by
  ext x; fin_cases x <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, lazyCycle4_eq_nat, cycleEigDiag_def]
      norm_num

private lemma lazyCycle4_mulVec_alternating :
    lazyCycle4 *ᵥ cycleEigAlternating = (-1 / 2 : ℝ) • cycleEigAlternating := by
  ext x; fin_cases x <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, lazyCycle4_eq_nat,
        cycleEigAlternating_def]
      norm_num

lemma lazyCycle4_sq_mulVec_adjacent :
    (lazyCycle4 ^ 2) *ᵥ cycleEigAdjacent = (1 / 16 : ℝ) • cycleEigAdjacent := by
  rw [sq, ← Matrix.mulVec_mulVec, lazyCycle4_mulVec_adjacent, Matrix.mulVec_smul,
    lazyCycle4_mulVec_adjacent, smul_smul]; norm_num

lemma lazyCycle4_sq_mulVec_diag :
    (lazyCycle4 ^ 2) *ᵥ cycleEigDiag = (1 / 16 : ℝ) • cycleEigDiag := by
  rw [sq, ← Matrix.mulVec_mulVec, lazyCycle4_mulVec_diag, Matrix.mulVec_smul,
    lazyCycle4_mulVec_diag, smul_smul]; norm_num

lemma lazyCycle4_sq_mulVec_alternating :
    (lazyCycle4 ^ 2) *ᵥ cycleEigAlternating = (1 / 4 : ℝ) • cycleEigAlternating := by
  rw [sq, ← Matrix.mulVec_mulVec, lazyCycle4_mulVec_alternating, Matrix.mulVec_smul,
    lazyCycle4_mulVec_alternating, smul_smul]; norm_num

lemma isEigenbasisFor_lazyCycle4SignedBasis :
    IsEigenbasisFor lazyCycle4 uniformFourProb lazyCycle4SignedEigVals lazyCycle4SignedBasis := by
  rw [isEigenbasisFor_def]
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_⟩
  · rcases fin3_surj j with ⟨j, rfl⟩
    simp only [mem_centeredSubspace_iff, l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply,
      lazyCycle4SignedBasis_def, Function.comp_apply, fin3_cast_cancel]
    fin_cases j <;> norm_num [cycleEigAlternating_def, cycleEigAdjacent_def, cycleEigDiag_def]
  · rcases fin3_surj i with ⟨i, rfl⟩
    rcases fin3_surj j with ⟨j, rfl⟩
    simp only [l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply, lazyCycle4SignedBasis_def,
      Function.comp_apply, fin3_cast_cancel, Fin.ext_iff, Fin.val_cast]
    fin_cases i <;> fin_cases j <;>
      norm_num [cycleEigAlternating_def, cycleEigAdjacent_def, cycleEigDiag_def]
  · rcases fin3_surj j with ⟨j, rfl⟩
    simp only [lazyCycle4SignedBasis_def, lazyCycle4SignedEigVals_def, Function.comp_apply,
      fin3_cast_cancel]
    fin_cases j
    · simpa using lazyCycle4_mulVec_alternating
    · simpa using lazyCycle4_mulVec_adjacent
    · simpa using lazyCycle4_mulVec_diag

lemma isEigenbasisFor_lazyCycle4SqBasis :
    IsEigenbasisFor (lazyCycle4 ^ 2) uniformFourProb lazyCycle4SqEigVals lazyCycle4SqBasis := by
  rw [isEigenbasisFor_def]
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_⟩
  · rcases fin3_surj j with ⟨j, rfl⟩
    simp only [mem_centeredSubspace_iff, l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply,
      lazyCycle4SqBasis_def, Function.comp_apply, fin3_cast_cancel]
    fin_cases j <;> norm_num [cycleEigAdjacent_def, cycleEigDiag_def, cycleEigAlternating_def]
  · rcases fin3_surj i with ⟨i, rfl⟩
    rcases fin3_surj j with ⟨j, rfl⟩
    simp only [l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply, lazyCycle4SqBasis_def,
      Function.comp_apply, fin3_cast_cancel, Fin.ext_iff, Fin.val_cast]
    fin_cases i <;> fin_cases j <;>
      norm_num [cycleEigAdjacent_def, cycleEigDiag_def, cycleEigAlternating_def]
  · rcases fin3_surj j with ⟨j, rfl⟩
    simp only [lazyCycle4SqBasis_def, lazyCycle4SqEigVals_def, Function.comp_apply,
      fin3_cast_cancel]
    fin_cases j
    · simpa using lazyCycle4_sq_mulVec_adjacent
    · simpa using lazyCycle4_sq_mulVec_diag
    · simpa using lazyCycle4_sq_mulVec_alternating

/-- Exact signed eigenvalues of `lazyCycle4` on $\ell^2_0(\pi)$: `![-1/2, 1/4, 1/4]`. -/
theorem signedEigVal_lazyCycle4 :
    signedEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos = lazyCycle4SignedEigVals := by
  refine eigVal_eq_of_isEigenbasisFor isProbDist_uniformFourProb uniformFourProb_pos
    (monotone_signedEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos)
    (fun i j hij ↦ by
      rcases fin3_surj i with ⟨i, rfl⟩
      rcases fin3_surj j with ⟨j, rfl⟩
      have hij' : i ≤ j := by simpa only [Fin.le_def, Fin.val_cast] using hij
      simp only [lazyCycle4SignedEigVals_def, Function.comp_apply, fin3_cast_cancel]
      fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | norm_num)
    (isEigenbasisFor_signedEigFun isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos)
    isEigenbasisFor_lazyCycle4SignedBasis

/-- Exact squared eigenvalues of `lazyCycle4 ^ 2` on $\ell^2_0(\pi)$: `![1/16, 1/16, 1/4]`. -/
theorem sqEigVal_lazyCycle4 :
    sqEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos = lazyCycle4SqEigVals := by
  refine eigVal_eq_of_isEigenbasisFor isProbDist_uniformFourProb uniformFourProb_pos
    (monotone_sqEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos)
    (fun i j hij ↦ by
      rcases fin3_surj i with ⟨i, rfl⟩
      rcases fin3_surj j with ⟨j, rfl⟩
      have hij' : i ≤ j := by simpa only [Fin.le_def, Fin.val_cast] using hij
      simp only [lazyCycle4SqEigVals_def, Function.comp_apply, fin3_cast_cancel]
      fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | norm_num)
    (isEigenbasisFor_sqEigFun isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos)
    isEigenbasisFor_lazyCycle4SqBasis

/-- Spectrum order reversal between `signedEigVal` and `sqEigVal` on `lazyCycle4`:
the lowest signed eigenvalue `-1/2` moves to the top of `sqEigVal` (`1/4 > 1/16`). -/
theorem signedEigVal_vs_sqEigVal_reversal :
    signedEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
        isProbDist_uniformFourProb uniformFourProb_pos ⟨0, by simp⟩ <
      signedEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
        isProbDist_uniformFourProb uniformFourProb_pos ⟨2, by simp⟩ ∧
    (signedEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
        isProbDist_uniformFourProb uniformFourProb_pos ⟨2, by simp⟩) ^ 2 <
      (signedEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
        isProbDist_uniformFourProb uniformFourProb_pos ⟨0, by simp⟩) ^ 2 := by
  rw [signedEigVal_lazyCycle4, lazyCycle4SignedEigVals_def]; norm_num

end LazyCycleSpectrum

/-! ### 4. Explicit Partitions, $G_{\mathcal O} P^2 \ne (G_{\mathcal O} P)^2$, and $F$ vs $H$ -/

section ConcretePartitions

/-- Adjacent two-block subset $S = \{0, 1\} \subset \mathrm{Fin}\,4$. -/
def adjacentTwoBlock : Finset (Fin 4) := {0, 1}

/-- Bipartite two-block subset $S' = \{0, 2\} \subset \mathrm{Fin}\,4$. -/
def bipartiteTwoBlock : Finset (Fin 4) := {0, 2}

/-- Singleton two-block subset $S_0 = \{0\} \subset \mathrm{Fin}\,4$. -/
def singletonTwoBlock : Finset (Fin 4) := {0}

lemma adjacentTwoBlock_nonempty : adjacentTwoBlock.Nonempty := ⟨0, by simp [adjacentTwoBlock]⟩
lemma adjacentTwoBlock_compl_nonempty : adjacentTwoBlockᶜ.Nonempty :=
  ⟨2, by simp [adjacentTwoBlock]⟩
lemma bipartiteTwoBlock_nonempty : bipartiteTwoBlock.Nonempty := ⟨0, by simp [bipartiteTwoBlock]⟩
lemma bipartiteTwoBlock_compl_nonempty : bipartiteTwoBlockᶜ.Nonempty :=
  ⟨1, by simp [bipartiteTwoBlock]⟩
lemma singletonTwoBlock_nonempty : singletonTwoBlock.Nonempty := ⟨0, by simp [singletonTwoBlock]⟩
lemma singletonTwoBlock_compl_nonempty : singletonTwoBlockᶜ.Nonempty :=
  ⟨1, by simp [singletonTwoBlock]⟩

/-- Two-block partition $\{\{0, 1\}, \{2, 3\}\}$. -/
def adjacentTwoBlockPart : Finpartition (Finset.univ : Finset (Fin 4)) :=
  twoBlockPart adjacentTwoBlock_nonempty adjacentTwoBlock_compl_nonempty

/-- Two-block partition $\{\{0, 2\}, \{1, 3\}\}$. -/
def bipartiteTwoBlockPart : Finpartition (Finset.univ : Finset (Fin 4)) :=
  twoBlockPart bipartiteTwoBlock_nonempty bipartiteTwoBlock_compl_nonempty

/-- Two-block partition $\{\{0\}, \{1, 2, 3\}\}$. -/
def singletonTwoBlockPart : Finpartition (Finset.univ : Finset (Fin 4)) :=
  twoBlockPart singletonTwoBlock_nonempty singletonTwoBlock_compl_nonempty

lemma adjacentTwoBlockPart_def :
    adjacentTwoBlockPart =
      twoBlockPart adjacentTwoBlock_nonempty adjacentTwoBlock_compl_nonempty := by rfl

lemma bipartiteTwoBlockPart_def :
    bipartiteTwoBlockPart =
      twoBlockPart bipartiteTwoBlock_nonempty bipartiteTwoBlock_compl_nonempty := by rfl

lemma singletonTwoBlockPart_def :
    singletonTwoBlockPart =
      twoBlockPart singletonTwoBlock_nonempty singletonTwoBlock_compl_nonempty := by rfl

/-- Three-block partition $\{\{0, 1\}, \{2\}, \{3\}\}$ of `Fin 4`. -/
def threeBlockFourPart : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2}, {3}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    simp only [mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact absurd rfl hAB | decide
  sup_parts := by decide
  bot_notMem := by decide

@[simp]
lemma card_threeBlockFourPart : threeBlockFourPart.parts.card = 3 := by decide

private lemma lazyCycle4_sq_trace : (lazyCycle4 ^ 2).trace = 11 / 8 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, sq, Matrix.mul_apply,
    lazyCycle4_eq_nat]
  norm_num

/-- Section 6.1 non-commutation witness: $G_{\{0\}} P^2 \ne (G_{\{0\}} P)^2$, checked at
entry `(0, 0)` where $(G_{\{0\}} P^2)_{0,0} = 11/32 \ne 1/4 = ((G_{\{0\}} P)^2)_{0,0}$. -/
theorem gibbs_mul_sq_ne_sq_mul_lazyCycle4 :
    gibbsKernelOfPart uniformFourProb singletonTwoBlockPart * lazyCycle4 ^ 2 ≠
      (gibbsKernelOfPart uniformFourProb singletonTwoBlockPart * lazyCycle4) ^ 2 := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) heq
  have hG00 : gibbsKernelOfPart uniformFourProb singletonTwoBlockPart 0 0 = 1 := by
    rw [singletonTwoBlockPart_def, gibbsKernelOfPart_apply,
      twoBlockPart_part_of_mem singletonTwoBlock_nonempty singletonTwoBlock_compl_nonempty
        (by decide : (0 : Fin 4) ∈ singletonTwoBlock)]
    simp [singletonTwoBlock, uniformFourProb_apply]
  have hG0y (y : Fin 4) (hy : y ≠ 0) :
      gibbsKernelOfPart uniformFourProb singletonTwoBlockPart 0 y = 0 := by
    rw [singletonTwoBlockPart_def, gibbsKernelOfPart_apply,
      twoBlockPart_part_of_mem singletonTwoBlock_nonempty singletonTwoBlock_compl_nonempty
        (by decide : (0 : Fin 4) ∈ singletonTwoBlock),
      twoBlockPart_part_of_notMem (x := y) singletonTwoBlock_nonempty
        singletonTwoBlock_compl_nonempty (by simpa [singletonTwoBlock] using hy),
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm (ne_compl_of_nonempty singletonTwoBlock_nonempty)]
  have hGx0 (x : Fin 4) (hx : x ≠ 0) :
      gibbsKernelOfPart uniformFourProb singletonTwoBlockPart x 0 = 0 := by
    rw [singletonTwoBlockPart_def, gibbsKernelOfPart_apply,
      twoBlockPart_part_of_notMem (x := x) singletonTwoBlock_nonempty
        singletonTwoBlock_compl_nonempty (by simpa [singletonTwoBlock] using hx),
      twoBlockPart_part_of_mem singletonTwoBlock_nonempty singletonTwoBlock_compl_nonempty
        (by decide : (0 : Fin 4) ∈ singletonTwoBlock),
      ite_eq_right_iff.mpr fun h ↦ absurd h (ne_compl_of_nonempty singletonTwoBlock_nonempty)]
  have hGxy (x y : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0) :
      gibbsKernelOfPart uniformFourProb singletonTwoBlockPart x y = 1 / 3 := by
    rw [singletonTwoBlockPart_def, gibbsKernelOfPart_apply,
      twoBlockPart_part_of_notMem (x := x) singletonTwoBlock_nonempty
        singletonTwoBlock_compl_nonempty (by simpa [singletonTwoBlock] using hx),
      twoBlockPart_part_of_notMem (x := y) singletonTwoBlock_nonempty
        singletonTwoBlock_compl_nonempty (by simpa [singletonTwoBlock] using hy),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      show (singletonTwoBlockᶜ : Finset (Fin 4)) = {1, 2, 3} from by decide]
    norm_num [uniformFourProb_apply]
  have hGP0y (y : Fin 4) :
      (gibbsKernelOfPart uniformFourProb singletonTwoBlockPart * lazyCycle4) 0 y =
        lazyCycle4 0 y := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, hG00, hG0y 1 (by decide), hG0y 2 (by decide),
      hG0y 3 (by decide), one_mul, zero_mul, add_zero]
  have hGPy0 (y : Fin 4) :
      (gibbsKernelOfPart uniformFourProb singletonTwoBlockPart * lazyCycle4) y 0 = 1 / 4 := by
    by_cases hy : y = 0
    · subst hy; refine (hGP0y 0).trans ?_; simp only [lazyCycle4_eq_nat]; norm_num
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, hGx0 y hy, hGxy y 1 hy (by decide),
        hGxy y 2 hy (by decide), hGxy y 3 hy (by decide), lazyCycle4_eq_nat]
      fin_cases y <;> first | exact absurd rfl hy | norm_num
  have hlhs : (gibbsKernelOfPart uniformFourProb singletonTwoBlockPart * lazyCycle4 ^ 2) 0 0 =
      11 / 32 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, hG00, hG0y 1 (by decide), hG0y 2 (by decide),
      hG0y 3 (by decide), sq, lazyCycle4_eq_nat]
    norm_num
  have hrhs : ((gibbsKernelOfPart uniformFourProb singletonTwoBlockPart * lazyCycle4) ^ 2) 0 0 =
      1 / 4 := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_four, hGP0y, hGPy0, lazyCycle4_eq_nat]
    norm_num
  linarith

private lemma twoBlockVec_adjacent_eq :
    twoBlockVec uniformFourProb adjacentTwoBlock = cycleEigAdjacent := by
  ext x; fin_cases x <;> norm_num [twoBlockVec_apply, adjacentTwoBlock, uniformFourProb_apply,
    cycleEigAdjacent_def]

private lemma twoBlockVec_bipartite_eq :
    twoBlockVec uniformFourProb bipartiteTwoBlock = cycleEigAlternating := by
  ext x; fin_cases x <;> norm_num [twoBlockVec_apply, bipartiteTwoBlock, uniformFourProb_apply,
    cycleEigAlternating_def]

lemma frobeniusObj_adjacentTwoBlockPart :
    frobeniusObj lazyCycle4 uniformFourProb adjacentTwoBlockPart = 1 / 16 := by
  rw [adjacentTwoBlockPart_def, ← twoBlockObj_def, twoBlockObj_eq_l2Inner
      isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4 isProbDist_uniformFourProb
      uniformFourProb_pos,
    twoBlockVec_adjacent_eq, lazyCycle4_sq_mulVec_adjacent, l2Inner_comm, l2Inner_smul_left,
    l2Inner_comm]
  have hnorm : l2Inner uniformFourProb cycleEigAdjacent cycleEigAdjacent = 1 := by
    norm_num [l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply, cycleEigAdjacent_def]
  rw [hnorm, mul_one]

lemma frobeniusObj_bipartiteTwoBlockPart :
    frobeniusObj lazyCycle4 uniformFourProb bipartiteTwoBlockPart = 1 / 4 := by
  rw [bipartiteTwoBlockPart_def, ← twoBlockObj_def, twoBlockObj_eq_l2Inner
      isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4 isProbDist_uniformFourProb
      uniformFourProb_pos,
    twoBlockVec_bipartite_eq, lazyCycle4_sq_mulVec_alternating, l2Inner_comm, l2Inner_smul_left,
    l2Inner_comm]
  have hnorm : l2Inner uniformFourProb cycleEigAlternating cycleEigAlternating = 1 := by
    norm_num [l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply, cycleEigAlternating_def]
  rw [hnorm, mul_one]

lemma additiveMixtureObj_adjacentTwoBlockPart :
    additiveMixtureObj lazyCycle4 uniformFourProb adjacentTwoBlockPart = 15 / 32 := by
  have hcard : adjacentTwoBlockPart.parts.card = 2 := by
    rw [adjacentTwoBlockPart_def, card_parts_twoBlockPart]
  rw [additiveMixtureObj_eq_reduction isStochasticMatrix_lazyCycle4
      isReversibleMeasure_lazyCycle4 isProbDist_uniformFourProb uniformFourProb_pos
      adjacentTwoBlockPart hcard,
    adjacentTwoBlockPart_def, centeredGibbs_twoBlockPart isProbDist_uniformFourProb
      uniformFourProb_pos,
    trace_rankOneOp_mul, twoBlockVec_adjacent_eq, lazyCycle4_mulVec_adjacent, l2Inner_comm,
    l2Inner_smul_left, additiveMixtureConst_def]
  have hnorm : l2Inner uniformFourProb cycleEigAdjacent cycleEigAdjacent = 1 := by
    norm_num [l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply, cycleEigAdjacent_def]
  rw [l2Inner_comm, hnorm, mul_one, lazyCycle4_sq_trace]; norm_num

lemma additiveMixtureObj_bipartiteTwoBlockPart :
    additiveMixtureObj lazyCycle4 uniformFourProb bipartiteTwoBlockPart = 3 / 32 := by
  have hcard : bipartiteTwoBlockPart.parts.card = 2 := by
    rw [bipartiteTwoBlockPart_def, card_parts_twoBlockPart]
  rw [additiveMixtureObj_eq_reduction isStochasticMatrix_lazyCycle4
      isReversibleMeasure_lazyCycle4 isProbDist_uniformFourProb uniformFourProb_pos
      bipartiteTwoBlockPart hcard,
    bipartiteTwoBlockPart_def, centeredGibbs_twoBlockPart isProbDist_uniformFourProb
      uniformFourProb_pos,
    trace_rankOneOp_mul, twoBlockVec_bipartite_eq, lazyCycle4_mulVec_alternating, l2Inner_comm,
    l2Inner_smul_left, additiveMixtureConst_def]
  have hnorm : l2Inner uniformFourProb cycleEigAlternating cycleEigAlternating = 1 := by
    norm_num [l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply, cycleEigAlternating_def]
  rw [l2Inner_comm, hnorm, mul_one, lazyCycle4_sq_trace]; norm_num

/-- Strict reversal of partition rankings between $F$ and $H$ (Section 5.4):
$F(\{0,1\}) < F(\{0,2\})$ whereas $H(\{0,2\}) < H(\{0,1\})$. -/
theorem frobeniusObj_vs_additiveMixtureObj_reversal :
    frobeniusObj lazyCycle4 uniformFourProb adjacentTwoBlockPart <
        frobeniusObj lazyCycle4 uniformFourProb bipartiteTwoBlockPart ∧
      additiveMixtureObj lazyCycle4 uniformFourProb bipartiteTwoBlockPart <
        additiveMixtureObj lazyCycle4 uniformFourProb adjacentTwoBlockPart := by
  rw [frobeniusObj_adjacentTwoBlockPart, frobeniusObj_bipartiteTwoBlockPart,
    additiveMixtureObj_adjacentTwoBlockPart, additiveMixtureObj_bipartiteTwoBlockPart]
  norm_num

end ConcretePartitions

/-! ### 5. Joint Non-Vacuous Instantiations of Main Theorems on `lazyCycle4` -/

section MainTheoremInstantiations

private lemma cycleEigAdjacent_cent : cycleEigAdjacent ∈ centeredSubspace uniformFourProb := by
  norm_num [mem_centeredSubspace_iff, l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply,
    cycleEigAdjacent_def]

private lemma cycleEigAdjacent_norm :
    l2Inner uniformFourProb cycleEigAdjacent cycleEigAdjacent = 1 := by
  norm_num [l2Inner_def, Fin.sum_univ_four, uniformFourProb_apply, cycleEigAdjacent_def]

/-- Instantiation of `twoBlockSweep_of_card_image_eq_two` (`\label{cor:two-valued}`) on
`lazyCycle4` with the two-valued bottom eigenfunction `cycleEigAdjacent = ![1, 1, -1, -1]`. -/
theorem witness_twoBlockSweep_two_valued :
    twoBlockMinRoundingErr uniformFourProb cycleEigAdjacent = 0 ∧
      twoBlockObj lazyCycle4 uniformFourProb
          (twoBlockSweepOpt_nonempty lazyCycle4 uniformFourProb cycleEigAdjacent)
          (twoBlockSweepOpt_compl_nonempty lazyCycle4 uniformFourProb cycleEigAdjacent) =
        twoBlockOpt lazyCycle4 uniformFourProb ∧
      twoBlockOpt lazyCycle4 uniformFourProb =
        sqEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
          isProbDist_uniformFourProb uniformFourProb_pos ⟨0, by simp⟩ := by
  have heig : (lazyCycle4 ^ 2) *ᵥ cycleEigAdjacent =
      sqEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
        isProbDist_uniformFourProb uniformFourProb_pos ⟨0, by simp⟩ • cycleEigAdjacent := by
    rw [sqEigVal_lazyCycle4, lazyCycle4SqEigVals_def]
    simpa using lazyCycle4_sq_mulVec_adjacent
  have himg_eq : Finset.univ.image cycleEigAdjacent = {(1 : ℝ), -1} := by
    ext r
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
    · subst hx; fin_cases x <;> norm_num [cycleEigAdjacent_def]
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num [cycleEigAdjacent_def]⟩
      · exact ⟨2, by norm_num [cycleEigAdjacent_def]⟩
  have himg : (Finset.univ.image cycleEigAdjacent).card = 2 := by
    rw [himg_eq, Finset.card_pair (by norm_num)]
  exact twoBlockSweep_of_card_image_eq_two isStochasticMatrix_lazyCycle4
    isReversibleMeasure_lazyCycle4 isProbDist_uniformFourProb uniformFourProb_pos
    cycleEigAdjacent_cent cycleEigAdjacent_norm heig himg

/-- Joint non-vacuous instantiation of `relaxedLowerBound_le_frobeniusObj`,
`frobeniusObj_eq_fMutualInfo`, `twoBlockSweep_chain`, `kSandwich`, `hSandwich`,
`finiteHorizon_sandwich`, and `discountedHorizon_sandwich` on the primitive reversible chain
`lazyCycle4` ($n = 4 \ge 3$). -/
theorem witness_main_theorems_on_lazyCycle4 :
    relaxedLowerBound isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
        isProbDist_uniformFourProb uniformFourProb_pos threeBlockFourPart.parts.card ≤
      frobeniusObj lazyCycle4 uniformFourProb threeBlockFourPart ∧
    ENNReal.ofReal (frobeniusObj lazyCycle4 uniformFourProb adjacentTwoBlockPart) =
      InformationTheory.fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
        (fun ω ↦ blockLabel adjacentTwoBlockPart (ω 0)) (fun ω ↦ ω 1)
        (TauCeti.Probability.markovChainLaw
          (probVecMeasure uniformFourProb isProbDist_uniformFourProb.nonneg
            isProbDist_uniformFourProb.sum_eq_one)
          (stochasticMatrixKernel lazyCycle4 isStochasticMatrix_lazyCycle4.nonneg
            isStochasticMatrix_lazyCycle4.row_sum)) ∧
    twoBlockOpt lazyCycle4 uniformFourProb ≤
      twoBlockObj lazyCycle4 uniformFourProb
        (twoBlockSweepOpt_nonempty lazyCycle4 uniformFourProb cycleEigAdjacent)
        (twoBlockSweepOpt_compl_nonempty lazyCycle4 uniformFourProb cycleEigAdjacent) ∧
    (relaxedLowerBound isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
          isProbDist_uniformFourProb uniformFourProb_pos 3 +
        spectralGap isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
          isProbDist_uniformFourProb uniformFourProb_pos 3 *
        spectralRoundingErr uniformFourProb lazyCycle4SqBasis 3 threeBlockFourPart ≤
      frobeniusObj lazyCycle4 uniformFourProb threeBlockFourPart) ∧
    (additiveMixtureLowerBound isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
          isProbDist_uniformFourProb uniformFourProb_pos 3 +
        additiveSpectralGap isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
          isProbDist_uniformFourProb uniformFourProb_pos 3 / 2 *
        additiveRoundingErr uniformFourProb lazyCycle4SignedBasis 3 threeBlockFourPart ≤
      additiveMixtureObj lazyCycle4 uniformFourProb threeBlockFourPart) ∧
    (finiteHorizonObj lazyCycle4 uniformFourProb ![1, 1 / 2] threeBlockFourPart ≤
      multiHorizonLowerBound
          (finiteFilteredEigVals isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
            isProbDist_uniformFourProb uniformFourProb_pos ![1, 1 / 2]) 3 +
        multiHorizonWidth
          (finiteFilteredEigVals isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
            isProbDist_uniformFourProb uniformFourProb_pos ![1, 1 / 2]) *
        spectralRoundingErr uniformFourProb lazyCycle4SqBasis 3 threeBlockFourPart) ∧
    (discountedHorizonObj lazyCycle4 uniformFourProb (1 / 2) threeBlockFourPart ≤
      multiHorizonLowerBound
          (discountedFilteredEigVals isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
            isProbDist_uniformFourProb uniformFourProb_pos (1 / 2)) 3 +
        multiHorizonWidth
          (discountedFilteredEigVals isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
            isProbDist_uniformFourProb uniformFourProb_pos (1 / 2)) *
        spectralRoundingErr uniformFourProb lazyCycle4SqBasis 3 threeBlockFourPart) := by
  have heig : (lazyCycle4 ^ 2) *ᵥ cycleEigAdjacent =
      sqEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
        isProbDist_uniformFourProb uniformFourProb_pos ⟨0, by simp⟩ • cycleEigAdjacent := by
    rw [sqEigVal_lazyCycle4, lazyCycle4SqEigVals_def]
    simpa using lazyCycle4_sq_mulVec_adjacent
  have hu_sq : IsEigenbasisFor (lazyCycle4 ^ 2) uniformFourProb
      (sqEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
        isProbDist_uniformFourProb uniformFourProb_pos) lazyCycle4SqBasis := by
    rw [sqEigVal_lazyCycle4]; exact isEigenbasisFor_lazyCycle4SqBasis
  have hu_sg : IsEigenbasisFor lazyCycle4 uniformFourProb
      (signedEigVal isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
        isProbDist_uniformFourProb uniformFourProb_pos) lazyCycle4SignedBasis := by
    rw [signedEigVal_lazyCycle4]; exact isEigenbasisFor_lazyCycle4SignedBasis
  refine ⟨relaxedLowerBound_le_frobeniusObj _ _ _ _ _,
    frobeniusObj_eq_fMutualInfo isStochasticMatrix_lazyCycle4
      (isReversibleMeasure_lazyCycle4.isStationaryMeasure isStochasticMatrix_lazyCycle4)
      isProbDist_uniformFourProb uniformFourProb_pos adjacentTwoBlockPart,
    (twoBlockSweep_chain (by norm_num) isStochasticMatrix_lazyCycle4
      isReversibleMeasure_lazyCycle4 isProbDist_uniformFourProb uniformFourProb_pos
      cycleEigAdjacent_cent cycleEigAdjacent_norm heig).2.1,
    (kSandwich isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos hu_sq (by norm_num) (by norm_num)
      threeBlockFourPart card_threeBlockFourPart).1,
    (hSandwich isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos hu_sg (by norm_num) (by norm_num)
      threeBlockFourPart card_threeBlockFourPart).1,
    (finiteHorizon_sandwich isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos (w := ![1, (1 / 2 : ℝ)])
      (fun t ↦ by fin_cases t <;> norm_num) hu_sq (by norm_num) (by norm_num)
      threeBlockFourPart card_threeBlockFourPart).2,
    (discountedHorizon_sandwich isStochasticMatrix_lazyCycle4 isReversibleMeasure_lazyCycle4
      isProbDist_uniformFourProb uniformFourProb_pos (γ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      hu_sq (by norm_num) (by norm_num) threeBlockFourPart card_threeBlockFourPart).2⟩

end MainTheoremInstantiations

end Papers.arxiv_2608_21466
