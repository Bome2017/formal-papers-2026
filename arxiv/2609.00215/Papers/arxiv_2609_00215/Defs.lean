module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Orinda, Geoffrey Mboya, Arvince
   Ogendi, "Hom--Lie Algebras and Explicit MSS Partition Bounds for $(6,3)$ Biangular Frames",
   arXiv:2609.00215, https://arxiv.org/abs/2609.00215. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.AdjacencyAlgebra
public import PaperLib.Algebra.HomLie.Basic
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Analysis.InnerProductSpace.Frame

/-!
# Definitions for `arxiv-2609.00215`

Core definitions, standing structures, Figure 1 graph, and piecewise bound functions for
Abraham Orinda, Geoffrey Mboya, and Arvince Ogendi, *Hom--Lie Algebras and Explicit MSS Partition
Bounds for $(6,3)$ Biangular Frames* (`arXiv:2609.00215`).
-/

public section
noncomputable section

open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2609_00215

/-! ### Biangular Tight Frames and Two-Distance Graphs -/

/-- A finite family `Φ : Fin M → EuclideanSpace ℂ (Fin m)` is an `(M/m)`-tight frame if
`∑ j, v_j v_j^* = (M/m) I_m` (`HomLieMSS.tex:96-101`). -/
abbrev IsRatioTightFrame {M m : ℕ} (Φ : Fin M → EuclideanSpace ℂ (Fin m)) : Prop :=
  TauCeti.frameOperator ℂ Φ =
    (((M : ℝ) / (m : ℝ) : ℝ) : ℂ) •
      (LinearMap.id : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m))

/-- Definitional equation for `IsRatioTightFrame`. -/
theorem isRatioTightFrame_def {M m : ℕ} (Φ : Fin M → EuclideanSpace ℂ (Fin m)) :
    IsRatioTightFrame Φ =
      (TauCeti.frameOperator ℂ Φ =
        (((M : ℝ) / (m : ℝ) : ℝ) : ℂ) •
          (LinearMap.id : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m))) :=
  rfl

/-- A frame `Φ : ι → E` is biangular with angles `c₁, c₂ ≥ 0` if every pair of distinct
vectors satisfies `‖⟪Φ i, Φ j⟫_𝕜‖ ∈ {c₁, c₂}` (`HomLieMSS.tex:104-106`). -/
def IsBiangularWith (𝕜 : Type*) {E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (Φ : ι → E) (c₁ c₂ : ℝ) : Prop :=
  0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ = c₁ ∨ ‖⟪Φ i, Φ j⟫_𝕜‖ = c₂

@[simp]
theorem isBiangularWith_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {Φ : ι → E} {c₁ c₂ : ℝ} :
    IsBiangularWith 𝕜 Φ c₁ c₂ ↔
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ = c₁ ∨ ‖⟪Φ i, Φ j⟫_𝕜‖ = c₂ :=
  Iff.rfl

/-- A frame `Φ` is biangular if there exist `c₁, c₂ ≥ 0` with `IsBiangularWith 𝕜 Φ c₁ c₂`
(`HomLieMSS.tex:104-106`). -/
def IsBiangular (𝕜 : Type*) {E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (Φ : ι → E) : Prop :=
  ∃ c₁ c₂ : ℝ, IsBiangularWith 𝕜 Φ c₁ c₂

@[simp]
theorem isBiangular_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {Φ : ι → E} :
    IsBiangular 𝕜 Φ ↔ ∃ c₁ c₂ : ℝ, IsBiangularWith 𝕜 Φ c₁ c₂ :=
  Iff.rfl

/-- All-ones `n × n` matrix over `R` (alias for `SimpleGraph.allOnesMatrix`). -/
abbrev allOnesMat (n : ℕ) (R : Type*) [One R] : Matrix (Fin n) (Fin n) R :=
  SimpleGraph.allOnesMatrix (Fin n) R

theorem allOnesMat_apply (n : ℕ) (R : Type*) [One R] (i j : Fin n) :
    allOnesMat n R i j = 1 := rfl

/-- Two-distance type-1 graph `i ~₁ j ↔ i ≠ j ∧ ‖⟪Φ i, Φ j⟫_ℂ‖ = c₁` (`HomLieMSS.tex:117`). -/
@[expose] def twoDistanceGraph₁ {M m : ℕ} (Φ : Fin M → EuclideanSpace ℂ (Fin m)) (c₁ : ℝ) :
    SimpleGraph (Fin M) where
  Adj i j := i ≠ j ∧ ‖⟪Φ i, Φ j⟫_ℂ‖ = c₁
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [norm_inner_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem twoDistanceGraph₁_adj {M m : ℕ} (Φ : Fin M → EuclideanSpace ℂ (Fin m)) (c₁ : ℝ)
    {i j : Fin M} :
    (twoDistanceGraph₁ Φ c₁).Adj i j ↔ i ≠ j ∧ ‖⟪Φ i, Φ j⟫_ℂ‖ = c₁ :=
  Iff.rfl

/-- Standing `(6,3)` biangular unit-norm tight frame setup (`HomLieMSS.tex:96-125`) with real
Gram decomposition `G = I + c₁ A₁ + c₂ A₂` (`eq:gram-matrix`). -/
structure BiangularRealGram63 where
  /-- Frame vectors `Φ = {v₁, ..., v₆} ⊂ ℂ³`. -/
  frame : Fin 6 → EuclideanSpace ℂ (Fin 3)
  /-- First off-diagonal inner-product modulus `c₁`. -/
  c₁ : ℝ
  /-- Second off-diagonal inner-product modulus `c₂`. -/
  c₂ : ℝ
  /-- Nonnegativity `0 ≤ c₁`. -/
  hc₁ : 0 ≤ c₁
  /-- Nonnegativity `0 ≤ c₂`. -/
  hc₂ : 0 ≤ c₂
  /-- Distinctness `c₁ ≠ c₂` of the two angles. -/
  hc_ne : c₁ ≠ c₂
  /-- Unit-norm condition `‖vᵢ‖ = 1` for each frame vector. -/
  isUnitNorm : ∀ i : Fin 6, ‖frame i‖ = 1
  /-- `(6/3) = 2`-tightness of the frame (`HomLieMSS.tex:96-101`). -/
  isTight :
    TauCeti.frameOperator ℂ frame =
      (2 : ℂ) • (LinearMap.id : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  /-- Biangularity condition `‖⟪vᵢ, vⱼ⟫‖ ∈ {c₁, c₂}` for `i ≠ j`. -/
  isBiangular : IsBiangularWith ℂ frame c₁ c₂
  /-- Real Gram-matrix decomposition `G = I + c₁ A₁ + c₂ A₂` (`eq:gram-matrix`). -/
  gram_eq :
    let _ := Classical.decRel (twoDistanceGraph₁ frame c₁).Adj
    Matrix.gram ℂ frame =
      (1 : Matrix (Fin 6) (Fin 6) ℂ) +
        (c₁ : ℂ) • ((twoDistanceGraph₁ frame c₁).adjMatrix ℂ) +
        (c₂ : ℂ) • ((twoDistanceGraph₁ frame c₁)ᶜ.adjMatrix ℂ)

namespace BiangularRealGram63

/-- Type-1 adjacency graph `G₁` of a `(6,3)` biangular frame. -/
@[expose] def graph₁ (Φ : BiangularRealGram63) : SimpleGraph (Fin 6) :=
  twoDistanceGraph₁ Φ.frame Φ.c₁

/-- Type-2 complementary adjacency graph `G₂ = G₁ᶜ`. -/
@[expose] def graph₂ (Φ : BiangularRealGram63) : SimpleGraph (Fin 6) :=
  Φ.graph₁ᶜ

/-- Real adjacency matrix `A₁` of `G₁`. -/
@[expose] def adjMat₁ (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj] :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Φ.graph₁.adjMatrix ℝ

/-- Definitional equation for `BiangularRealGram63.adjMat₁`. -/
theorem adjMat₁_def (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj] :
    Φ.adjMat₁ = Φ.graph₁.adjMatrix ℝ := rfl

/-- Real adjacency matrix `A₂` of `G₂`. -/
@[expose] def adjMat₂ (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj] :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Φ.graph₁ᶜ.adjMatrix ℝ

/-- Definitional equation for `BiangularRealGram63.adjMat₂`. -/
theorem adjMat₂_def (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj] :
    Φ.adjMat₂ = Φ.graph₁ᶜ.adjMatrix ℝ := rfl

/-- Real matrix `I + c₁ A₁ + c₂ A₂`. -/
@[expose] def realGram (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj] :
    Matrix (Fin 6) (Fin 6) ℝ :=
  1 + Φ.c₁ • Φ.adjMat₁ + Φ.c₂ • Φ.adjMat₂

/-- Definitional equation for `BiangularRealGram63.realGram`. -/
theorem realGram_def (Φ : BiangularRealGram63) [DecidableRel Φ.graph₁.Adj] :
    Φ.realGram = 1 + Φ.c₁ • Φ.adjMat₁ + Φ.c₂ • Φ.adjMat₂ := rfl

end BiangularRealGram63

/-! ### Matrix Brackets and Spans -/

/-- Matrix commutator bracket `[X, Y] = X * Y - Y * X` (`HomLieMSS.tex:211`). -/
@[expose] def matComm {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * Y - Y * X

@[simp]
theorem matComm_apply {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matComm X Y = X * Y - Y * X := rfl

/-- The real vector space `𝒜 = span {I, A₁, A₂}` (`HomLieMSS.tex:125`). -/
@[expose] def adjAlgebraSpan {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Submodule.span ℝ {1, A₁, A₂}

theorem adjAlgebraSpan_def {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    adjAlgebraSpan A₁ A₂ = Submodule.span ℝ {1, A₁, A₂} := rfl

/-- The candidate Lie algebra `𝔤 = span {A₁, A₂, [A₁, A₂]}` (`HomLieMSS.tex:207-210`). -/
@[expose] def lieCandidateSpan {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Submodule.span ℝ {A₁, A₂, matComm A₁ A₂}

theorem lieCandidateSpan_def {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    lieCandidateSpan A₁ A₂ = Submodule.span ℝ {A₁, A₂, matComm A₁ A₂} := rfl

/-! ### Figure 1 Graph (`fig:srg`, `HomLieMSS.tex:148-184`) -/

/-- Decidable adjacency relation of Figure 1's type-1 graph on `Fin 6` (0-indexed:
`{0,2}, {0,3}, {1,4}, {1,5}, {2,4}, {3,5}`, i.e. the 6-cycle `0-2-4-1-5-3-0`). -/
@[expose] def figSrgAdjBool (i j : Fin 6) : Bool :=
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 0 && j == 3) || (i == 3 && j == 0) ||
  (i == 1 && j == 4) || (i == 4 && j == 1) ||
  (i == 1 && j == 5) || (i == 5 && j == 1) ||
  (i == 2 && j == 4) || (i == 4 && j == 2) ||
  (i == 3 && j == 5) || (i == 5 && j == 3)

/-- Figure 1's type-1 graph (`fig:srg`, `HomLieMSS.tex:148-184`). -/
@[expose] def figSrgGraph : SimpleGraph (Fin 6) where
  Adj i j := figSrgAdjBool i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

instance : DecidableRel figSrgGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (figSrgAdjBool i j = true))

/-- Type-1 adjacency matrix `A₁` of Figure 1 (`HomLieMSS.tex:159-164`). -/
@[expose] def figA₁ : Matrix (Fin 6) (Fin 6) ℝ :=
  figSrgGraph.adjMatrix ℝ

theorem figA₁_def : figA₁ = figSrgGraph.adjMatrix ℝ := rfl

/-- Type-2 complementary adjacency matrix `A₂` of Figure 1 (`HomLieMSS.tex:165-173`). -/
@[expose] def figA₂ : Matrix (Fin 6) (Fin 6) ℝ :=
  figSrgGraphᶜ.adjMatrix ℝ

theorem figA₂_def : figA₂ = figSrgGraphᶜ.adjMatrix ℝ := rfl

/-! ### Piecewise Subset Bounds and MSS Comparison Functions (`HomLieMSS.tex:331-407`) -/

/-- Piecewise upper bound `α(m)` from Lemma `lem:subset-norms` (`HomLieMSS.tex:331-336`). -/
@[expose] def homAlphaBound (m : ℕ) : ℝ :=
  if 3 ≤ m then 2 else if m = 2 then 1 else 0

/-- Definitional equation for `homAlphaBound`. -/
theorem homAlphaBound_def (m : ℕ) :
    homAlphaBound m = if 3 ≤ m then 2 else if m = 2 then 1 else 0 := rfl

/-- Piecewise upper bound `β(m)` from Lemma `lem:subset-norms` (`HomLieMSS.tex:338-344`). -/
@[expose] def homBetaBound (m : ℕ) : ℝ :=
  if 4 ≤ m then 3 else if m = 3 then 2 else if m = 2 then 1 else 0

/-- Definitional equation for `homBetaBound`. -/
theorem homBetaBound_def (m : ℕ) :
    homBetaBound m = if 4 ≤ m then 3 else if m = 3 then 2 else if m = 2 then 1 else 0 := rfl

/-- Explicit Hom--Lie bound formula `1 + α(m)/2 + β(m)/4 + α(m)β(m)/8` (`eq:main-bound`). -/
@[expose] def homLieSubsetBound (m : ℕ) : ℝ :=
  1 + (1 / 2 : ℝ) * homAlphaBound m + (1 / 4 : ℝ) * homBetaBound m +
    (1 / 8 : ℝ) * homAlphaBound m * homBetaBound m

/-- Definitional equation for `homLieSubsetBound`. -/
theorem homLieSubsetBound_def (m : ℕ) :
    homLieSubsetBound m =
      1 + (1 / 2 : ℝ) * homAlphaBound m + (1 / 4 : ℝ) * homBetaBound m +
        (1 / 8 : ℝ) * homAlphaBound m * homBetaBound m := rfl

/-- Worst-case subset size `⌈6 / r⌉` for `r`-partitions of `6` (`tab:comparison`). -/
@[expose] def worstSubsetSize (r : ℕ) : ℕ :=
  (6 + r - 1) / r

/-- Definitional equation for `worstSubsetSize`. -/
theorem worstSubsetSize_def (r : ℕ) : worstSubsetSize r = (6 + r - 1) / r := rfl

/-- Hom--Lie bound for `r`-partitions (`tab:comparison`, `HomLieMSS.tex:394-400`). -/
@[expose] def homLiePartitionBound (r : ℕ) : ℝ :=
  homLieSubsetBound (worstSubsetSize r)

/-- Definitional equation for `homLiePartitionBound`. -/
theorem homLiePartitionBound_def (r : ℕ) :
    homLiePartitionBound r = homLieSubsetBound (worstSubsetSize r) := rfl

/-- Universal MSS bound `(√(1/r) + 1/√2)²` for `δ = 1/2` (`HomLieMSS.tex:387`). -/
@[expose] def universalMssBound (r : ℕ) : ℝ :=
  (Real.sqrt (1 / (r : ℝ)) + 1 / Real.sqrt 2) ^ 2

/-- Definitional equation for `universalMssBound`. -/
theorem universalMssBound_def (r : ℕ) :
    universalMssBound r = (Real.sqrt (1 / (r : ℝ)) + 1 / Real.sqrt 2) ^ 2 := rfl

end Papers.arxiv_2609_00215
end
end
