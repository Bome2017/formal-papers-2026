module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pete Rigas, "Multiplayer parallel
   repetition without dependency-breaking and anchoring variables: monotonic, concave
   amplification", arXiv:2605.08259 (v1), https://arxiv.org/abs/2605.08259. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Definitions for Multiplayer Nonlocal Games, Quantum Values, and Concave Amplification

Canonical definitions for `arXiv:2605.08259v1`: multiplayer nonlocal games
(`MultiplayerGame`), quantum entangled strategies (`QuantumStrategy`) on `Matrix.IsDensityMatrix`,
`Matrix.IsPOVM`, and `Matrix.piKronecker`, parallel repetition (`parallelRepetition`),
$\alpha$-anchored games (`anchoredGame`), two-player and multiplayer product expectations,
the multiplayer concave amplification function $\Psi_{\mathrm{Mult}}$ (`multConcave`,
`diagMultConcave`), combinatorial factor $C(N, n)$ (`amplificationConstant`), parameter conditions
(`ParamConditions`), and the displayed expressions `(1)`–`(6)`.

## Main declarations

- `Papers.arxiv_2605_08259.MultiplayerGame`, `Papers.arxiv_2605_08259.QuantumStrategy`,
  `Papers.arxiv_2605_08259.quantumWinProb`, `Papers.arxiv_2605_08259.quantumOptimalValue`,
  `Papers.arxiv_2605_08259.parallelRepetition`, `Papers.arxiv_2605_08259.anchoredGame`:
  multiplayer nonlocal game carrier, quantum strategies, optimal value, and transformations.
- `Papers.arxiv_2605_08259.twoPlayerJointExp`, `Papers.arxiv_2605_08259.leftMarginalExp`,
  `Papers.arxiv_2605_08259.rightMarginalExp`, `Papers.arxiv_2605_08259.multJointExp`,
  `Papers.arxiv_2605_08259.coordInnerExp`: product expectations on `PMF` and
  `ProbabilityTheory.prodPMF`.
- `Papers.arxiv_2605_08259.multConcave`, `Papers.arxiv_2605_08259.diagMultConcave`,
  `Papers.arxiv_2605_08259.diagMultConcaveInv`, `Papers.arxiv_2605_08259.explicitLogInv`,
  `Papers.arxiv_2605_08259.explicitLogInvCorrected`,
  `Papers.arxiv_2605_08259.amplificationConstant`: $\Psi_{\mathrm{Mult}}$, inverse candidates,
  and $C(N, n)$.
- `Papers.arxiv_2605_08259.ParamConditions`, `Papers.arxiv_2605_08259.AmplificationSystemOne`,
  `Papers.arxiv_2605_08259.SingleCoordAmplification`,
  `Papers.arxiv_2605_08259.ineqTwoSup`, `Papers.arxiv_2605_08259.ineqThreeSup`,
  `Papers.arxiv_2605_08259.ineqFourRhs`, `Papers.arxiv_2605_08259.ineqFourRhsAdj`,
  `Papers.arxiv_2605_08259.ineqFiveRhs`: standing assumptions and displayed expressions
  `(1)`–`(6)`.

## Source correspondence

Corresponds to `sn-article.tex`:
- Section 1.1 (L181–392): `multConcave`, `amplificationConstant`, `AmplificationSystemOne`,
  `SingleCoordAmplification`, `ineqTwoSup`, `ineqThreeSup`, `ineqFourRhs`, `ineqFiveRhs`.
- Section 1.4.1–1.4.2 (L449–655): `twoPlayerJointExp`, `leftMarginalExp`, `rightMarginalExp`,
  `anchoredGame`.
- Section 2.1 (L1127–1170): `ParamConditions`, `MultiplayerGame`, `QuantumStrategy`,
  `quantumOptimalValue`, `parallelRepetition`.
- Section 2.2 (L1624, L1688): `explicitLogInv`, `explicitLogInvCorrected`.

## Formalization Notes

None in definitions; statement and proof discrepancies are recorded in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08259

open scoped BigOperators ENNReal MatrixOrder
open ProbabilityTheory

/-! ### 1. Two-player and multiplayer product expectations -/

section Expectations

/-- Two-player joint expectation $\mathbf{E}_{XY}[\mu(X, Y)]$ under independent distributions. -/
def twoPlayerJointExp {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (μ : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, (pX x).toReal * (pY y).toReal * μ x y

/-- Unfolding formula for `twoPlayerJointExp`. -/
lemma twoPlayerJointExp_def {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (pY : PMF Y) (μ : X → Y → ℝ) :
    twoPlayerJointExp pX pY μ =
      ∑ x : X, ∑ y : Y, (pX x).toReal * (pY y).toReal * μ x y := by
  rfl

/-- Expectation of a real function against a finite `PMF`. -/
def pmfExp {X : Type*} [Fintype X] (p : PMF X) (f : X → ℝ) : ℝ :=
  ∑ x : X, (p x).toReal * f x

/-- Unfolding formula for `pmfExp`. -/
lemma pmfExp_def {X : Type*} [Fintype X] (p : PMF X) (f : X → ℝ) :
    pmfExp p f = ∑ x : X, (p x).toReal * f x := by
  rfl

/-- Conditional expectation $\mathbf{E}_Y[\mu(x, Y)]$ for fixed `x : X`. -/
def leftMarginalExp {X Y : Type*} [Fintype Y] (pY : PMF Y) (μ : X → Y → ℝ) (x : X) : ℝ :=
  ∑ y : Y, (pY y).toReal * μ x y

/-- Unfolding formula for `leftMarginalExp`. -/
lemma leftMarginalExp_def {X Y : Type*} [Fintype Y]
    (pY : PMF Y) (μ : X → Y → ℝ) (x : X) :
    leftMarginalExp pY μ x = ∑ y : Y, (pY y).toReal * μ x y := by
  rfl

/-- Conditional expectation $\mathbf{E}_X[\mu(X, y)]$ for fixed `y : Y`. -/
def rightMarginalExp {X Y : Type*} [Fintype X] (pX : PMF X) (μ : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, (pX x).toReal * μ x y

/-- Unfolding formula for `rightMarginalExp`. -/
lemma rightMarginalExp_def {X Y : Type*} [Fintype X]
    (pX : PMF X) (μ : X → Y → ℝ) (y : Y) :
    rightMarginalExp pX μ y = ∑ x : X, (pX x).toReal * μ x y := by
  rfl

/-- If `0 ≤ μ x y ≤ 1`, then `leftMarginalExp pY μ x ∈ Set.Icc 0 1`. -/
lemma leftMarginalExp_mem_Icc {X Y : Type*} [Fintype Y] (pY : PMF Y) {μ : X → Y → ℝ}
    (h0 : ∀ x y, 0 ≤ μ x y) (h1 : ∀ x y, μ x y ≤ 1) (x : X) :
    leftMarginalExp pY μ x ∈ Set.Icc 0 1 := by
  rw [leftMarginalExp_def]
  refine ⟨Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (h0 x y), ?_⟩
  calc ∑ y : Y, (pY y).toReal * μ x y
      ≤ ∑ y : Y, (pY y).toReal * 1 := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (h1 x y) ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]

/-- If `0 ≤ μ x y ≤ 1`, then `rightMarginalExp pX μ y ∈ Set.Icc 0 1`. -/
lemma rightMarginalExp_mem_Icc {X Y : Type*} [Fintype X] (pX : PMF X) {μ : X → Y → ℝ}
    (h0 : ∀ x y, 0 ≤ μ x y) (h1 : ∀ x y, μ x y ≤ 1) (y : Y) :
    rightMarginalExp pX μ y ∈ Set.Icc 0 1 := by
  rw [rightMarginalExp_def]
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (h0 x y), ?_⟩
  calc ∑ x : X, (pX x).toReal * μ x y
      ≤ ∑ x : X, (pX x).toReal * 1 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (h1 x y) ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]

end Expectations

section MultExpectations

variable {N : ℕ} {Q : Fin N → Type*} [∀ i, Fintype (Q i)]

/-- Joint expectation $\mathbf{E}_{\mathcal{Q}_1 \times \cdots \times \mathcal{Q}_N}[\mu]$
under the product distribution `ProbabilityTheory.prodPMF p`. -/
def multJointExp (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ) : ℝ :=
  ∑ q : ∀ i, Q i, (prodPMF p q).toReal * μ q

/-- Unfolding formula for `multJointExp`. -/
lemma multJointExp_def (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ) :
    multJointExp p μ = ∑ q : ∀ i, Q i, (prodPMF p q).toReal * μ q := by
  rfl

/-- Constant functions have joint expectation equal to the constant. -/
@[simp]
lemma multJointExp_const (p : ∀ i, PMF (Q i)) (c : ℝ) :
    multJointExp p (fun _ ↦ c) = c := by
  rw [multJointExp_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Inner coordinate expectation $\mathbf{E}_{\mathcal{Q}_i}[\mu]$ holding all other coordinates
`qo : OtherTypes Q i` fixed. -/
def coordInnerExp (p : ∀ i, PMF (Q i)) (i : Fin N) (μ : (∀ j, Q j) → ℝ)
    (qo : OtherTypes Q i) : ℝ :=
  ∑ qi : Q i, (p i qi).toReal * μ (extendProfile i qi qo)

/-- Unfolding formula for `coordInnerExp`. -/
lemma coordInnerExp_def (p : ∀ i, PMF (Q i)) (i : Fin N) (μ : (∀ j, Q j) → ℝ)
    (qo : OtherTypes Q i) :
    coordInnerExp p i μ qo = ∑ qi : Q i, (p i qi).toReal * μ (extendProfile i qi qo) := by
  rfl

/-- Constant functions have inner coordinate expectation equal to the constant. -/
@[simp]
lemma coordInnerExp_const (p : ∀ i, PMF (Q i)) (i : Fin N) (c : ℝ) (qo : OtherTypes Q i) :
    coordInnerExp p i (fun _ ↦ c) qo = c := by
  rw [coordInnerExp_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- If `0 ≤ μ q ≤ 1`, then `coordInnerExp p i μ qo ∈ Set.Icc 0 1`. -/
lemma coordInnerExp_mem_Icc (p : ∀ i, PMF (Q i)) (i : Fin N) {μ : (∀ j, Q j) → ℝ}
    (h0 : ∀ q, 0 ≤ μ q) (h1 : ∀ q, μ q ≤ 1) (qo : OtherTypes Q i) :
    coordInnerExp p i μ qo ∈ Set.Icc 0 1 := by
  rw [coordInnerExp_def]
  refine ⟨Finset.sum_nonneg fun qi _ ↦ mul_nonneg ENNReal.toReal_nonneg (h0 _), ?_⟩
  calc ∑ qi : Q i, (p i qi).toReal * μ (extendProfile i qi qo)
      ≤ ∑ qi : Q i, (p i qi).toReal * 1 := by
        refine Finset.sum_le_sum fun qi _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (h1 _) ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]

/-- Marginal expectation $\mathbf{E}_{\mathcal{Q}_{-i}}[\mu]$ as a function of coordinate `qi`. -/
def coordOuterExp (p : ∀ i, PMF (Q i)) (i : Fin N) (μ : (∀ j, Q j) → ℝ) (qi : Q i) : ℝ :=
  ∑ qo : OtherTypes Q i,
    otherTypeDist (fun j ↦ (p j).toProbDist) i qo * μ (extendProfile i qi qo)

/-- Unfolding formula for `coordOuterExp`. -/
lemma coordOuterExp_def (p : ∀ i, PMF (Q i)) (i : Fin N) (μ : (∀ j, Q j) → ℝ) (qi : Q i) :
    coordOuterExp p i μ qi =
      ∑ qo : OtherTypes Q i,
        otherTypeDist (fun j ↦ (p j).toProbDist) i qo * μ (extendProfile i qi qo) := by
  rfl

/-- Constant functions have outer coordinate expectation equal to the constant. -/
@[simp]
lemma coordOuterExp_const (p : ∀ i, PMF (Q i)) (i : Fin N) (c : ℝ) (qi : Q i) :
    coordOuterExp p i (fun _ ↦ c) qi = c := by
  rw [coordOuterExp_def, ← Finset.sum_mul]
  have hsum := sum_otherTypeDist (fun j ↦ (p j).isProbDist_toProbDist) i
  rw [hsum, one_mul]

/-- If `0 ≤ μ q ≤ 1`, then `coordOuterExp p i μ qi ∈ Set.Icc 0 1`. -/
lemma coordOuterExp_mem_Icc (p : ∀ i, PMF (Q i)) (i : Fin N) {μ : (∀ j, Q j) → ℝ}
    (h0 : ∀ q, 0 ≤ μ q) (h1 : ∀ q, μ q ≤ 1) (qi : Q i) :
    coordOuterExp p i μ qi ∈ Set.Icc 0 1 := by
  rw [coordOuterExp_def]
  have hnn : ∀ qo, 0 ≤ otherTypeDist (fun j ↦ (p j).toProbDist) i qo :=
    otherTypeDist_nonneg (fun j qj ↦ (p j).toProbDist_nonneg qj) i
  refine ⟨Finset.sum_nonneg fun qo _ ↦ mul_nonneg (hnn qo) (h0 _), ?_⟩
  calc ∑ qo : OtherTypes Q i,
          otherTypeDist (fun j ↦ (p j).toProbDist) i qo * μ (extendProfile i qi qo)
      ≤ ∑ qo : OtherTypes Q i, otherTypeDist (fun j ↦ (p j).toProbDist) i qo * 1 := by
        refine Finset.sum_le_sum fun qo _ ↦ mul_le_mul_of_nonneg_left (h1 _) (hnn qo)
    _ = 1 := by
        simpa using sum_otherTypeDist (fun j ↦ (p j).isProbDist_toProbDist) i

end MultExpectations

/-! ### 2. Multiplayer nonlocal games, quantum strategies, parallel repetition, and anchoring -/

section NonlocalGames

/-- A finite `N`-player nonlocal game with independent marginal question distributions `dist` and
Boolean verifier acceptance predicate `pred`. -/
structure MultiplayerGame (N : ℕ) where
  /-- Question alphabet for player `i`. -/
  Q : Fin N → Type*
  /-- Answer alphabet for player `i`. -/
  A : Fin N → Type*
  /-- Fintype instance on each player's question alphabet. -/
  [fintypeQ : ∀ i, Fintype (Q i)]
  /-- Fintype instance on each player's answer alphabet. -/
  [fintypeA : ∀ i, Fintype (A i)]
  /-- Nonemptiness of each player's question alphabet. -/
  [nonemptyQ : ∀ i, Nonempty (Q i)]
  /-- Nonemptiness of each player's answer alphabet. -/
  [nonemptyA : ∀ i, Nonempty (A i)]
  /-- Marginal probability distribution over player `i`'s questions. -/
  dist : ∀ i, PMF (Q i)
  /-- Verifier acceptance predicate mapping question and answer profiles to `{false, true}`. -/
  pred : (∀ i, Q i) → (∀ i, A i) → Bool

/-- Typeclass instance providing finiteness of player `i`'s question alphabet. -/
instance instFintypeQ {N : ℕ} (G : MultiplayerGame N) (i : Fin N) : Fintype (G.Q i) :=
  G.fintypeQ i

/-- Typeclass instance providing finiteness of player `i`'s answer alphabet. -/
instance instFintypeA {N : ℕ} (G : MultiplayerGame N) (i : Fin N) : Fintype (G.A i) :=
  G.fintypeA i

/-- Typeclass instance providing nonemptiness of player `i`'s question alphabet. -/
instance instNonemptyQ {N : ℕ} (G : MultiplayerGame N) (i : Fin N) : Nonempty (G.Q i) :=
  G.nonemptyQ i

/-- Typeclass instance providing nonemptiness of player `i`'s answer alphabet. -/
instance instNonemptyA {N : ℕ} (G : MultiplayerGame N) (i : Fin N) : Nonempty (G.A i) :=
  G.nonemptyA i

/-- Finite-dimensional entangled quantum strategy for an `N`-player game `G`: a shared density
matrix `ρ` on `⨂ i, ℂ^{d i}` and local POVMs `povm i q` for each player and question. -/
structure QuantumStrategy {N : ℕ} (G : MultiplayerGame N) where
  /-- Local Hilbert space dimensions `d i`. -/
  dim : Fin N → ℕ
  /-- Shared multipartite quantum state on `∀ i, Fin (dim i)`. -/
  rho : Matrix (∀ i, Fin (dim i)) (∀ i, Fin (dim i)) ℂ
  /-- Local POVMs indexed by player `i` and question `q : G.Q i`. -/
  povm : ∀ i, G.Q i → G.A i → Matrix (Fin (dim i)) (Fin (dim i)) ℂ
  /-- `rho` is a valid density matrix (`PosSemidef` with unit trace). -/
  isDensity : rho.IsDensityMatrix
  /-- Each `povm i q` is a valid POVM over `G.A i`. -/
  isPOVM : ∀ i q, Matrix.IsPOVM (povm i q)

/-- Question-conditioned winning probability $\mu_S(q)$ of a quantum strategy `S` on `G`. -/
def quantumCondWinProb {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G)
    (q : ∀ i, G.Q i) : ℝ :=
  ∑ a : ∀ i, G.A i,
    if G.pred q a then
      RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace)
    else 0

/-- Unfolding formula for `quantumCondWinProb`. -/
lemma quantumCondWinProb_def {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G)
    (q : ∀ i, G.Q i) :
    quantumCondWinProb G S q =
      ∑ a : ∀ i, G.A i,
        if G.pred q a then
          RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace)
        else 0 := by
  rfl

/-- Total winning probability of a quantum strategy `S` on `G`. -/
def quantumWinProb {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G) : ℝ :=
  multJointExp G.dist (quantumCondWinProb G S)

/-- Unfolding formula for `quantumWinProb`. -/
lemma quantumWinProb_def {N : ℕ} (G : MultiplayerGame N) (S : QuantumStrategy G) :
    quantumWinProb G S = multJointExp G.dist (quantumCondWinProb G S) := by
  rfl

/-- Quantum optimal value $\omega_{\mathrm{Multiplayer}}(G) = \sup_S \mathrm{Win}(G, S)$. -/
def quantumOptimalValue {N : ℕ} (G : MultiplayerGame N) : ℝ :=
  sSup {p : ℝ | ∃ S : QuantumStrategy G, quantumWinProb G S = p}

/-- Unfolding formula for `quantumOptimalValue`. -/
lemma quantumOptimalValue_def {N : ℕ} (G : MultiplayerGame N) :
    quantumOptimalValue G = sSup {p : ℝ | ∃ S : QuantumStrategy G, quantumWinProb G S = p} := by
  rfl

/-- The `n`-fold parallel repetition $G^{\otimes n}$ of a multiplayer game `G`. -/
@[expose] def parallelRepetition {N : ℕ} (G : MultiplayerGame N) (n : ℕ) : MultiplayerGame N where
  Q i := Fin n → G.Q i
  A i := Fin n → G.A i
  fintypeQ _ := inferInstance
  fintypeA _ := inferInstance
  nonemptyQ _ := inferInstance
  nonemptyA _ := inferInstance
  dist i := prodPMF (fun _ : Fin n ↦ G.dist i)
  pred q a := decide (∀ r : Fin n, G.pred (fun i ↦ q i r) (fun i ↦ a i r) = true)

/-- Distribution of `parallelRepetition G n`. -/
lemma parallelRepetition_dist {N : ℕ} (G : MultiplayerGame N) (n : ℕ) (i : Fin N) :
    (parallelRepetition G n).dist i = prodPMF (fun _ : Fin n ↦ G.dist i) :=
  rfl

/-- Verifier predicate of `parallelRepetition G n`. -/
lemma parallelRepetition_pred {N : ℕ} (G : MultiplayerGame N) (n : ℕ)
    (q : ∀ i, Fin n → G.Q i) (a : ∀ i, Fin n → G.A i) :
    (parallelRepetition G n).pred q a =
      decide (∀ r : Fin n, G.pred (fun i ↦ q i r) (fun i ↦ a i r) = true) :=
  rfl

private lemma anchoredPMF_sum {Q : Type*} [Fintype Q] (p : PMF Q) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∑ o : Option Q,
      (match o with
        | none => ENNReal.ofReal α
        | some q => ENNReal.ofReal ((1 - α) * (p q).toReal)) = 1 := by
  have hsub : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  rw [Fintype.sum_option, ← ENNReal.ofReal_sum_of_nonneg
    (fun q _ ↦ mul_nonneg hsub ENNReal.toReal_nonneg)]
  simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [← ENNReal.ofReal_add hα0 hsub, add_sub_cancel, ENNReal.ofReal_one]

/-- The `α`-anchored distribution on `Option Q` placing mass `α` on `none` (the anchor $\bot$)
and `(1 - α) * p q` on `some q`. -/
def anchoredPMF {Q : Type*} [Fintype Q] (p : PMF Q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    PMF (Option Q) :=
  PMF.ofFintype
    (fun o ↦ match o with
      | none => ENNReal.ofReal α
      | some q => ENNReal.ofReal ((1 - α) * (p q).toReal))
    (anchoredPMF_sum p hα0 hα1)

/-- Pointwise evaluation formula for `anchoredPMF`. -/
lemma anchoredPMF_apply {Q : Type*} [Fintype Q] (p : PMF Q) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (o : Option Q) :
    anchoredPMF p hα0 hα1 o =
      match o with
      | none => ENNReal.ofReal α
      | some q => ENNReal.ofReal ((1 - α) * (p q).toReal) := by
  rw [anchoredPMF, PMF.ofFintype_apply]
  cases o <;> rfl

/-- Evaluation of `anchoredPMF` at `none`. -/
@[simp]
lemma toReal_anchoredPMF_none {Q : Type*} [Fintype Q] (p : PMF Q) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    (anchoredPMF p hα0 hα1 none).toReal = α := by
  rw [anchoredPMF_apply, ENNReal.toReal_ofReal hα0]

/-- Evaluation of `anchoredPMF` at `some q`. -/
@[simp]
lemma toReal_anchoredPMF_some {Q : Type*} [Fintype Q] (p : PMF Q) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (q : Q) :
    (anchoredPMF p hα0 hα1 (some q)).toReal = (1 - α) * (p q).toReal := by
  rw [anchoredPMF_apply,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hα1) ENNReal.toReal_nonneg)]

/-- The $\alpha$-anchored game $G_\bot$ corresponding to `G`: each player independently receives
`none` ($\bot$) with probability $\alpha$ and wins automatically whenever any player receives
`none`. -/
@[expose] def anchoredGame {N : ℕ} (G : MultiplayerGame N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    MultiplayerGame N where
  Q i := Option (G.Q i)
  A i := G.A i
  fintypeQ _ := inferInstance
  fintypeA _ := inferInstance
  nonemptyQ _ := ⟨none⟩
  nonemptyA _ := inferInstance
  dist i := anchoredPMF (G.dist i) hα0 hα1
  pred q a :=
    if h : ∀ i, (q i).isSome = true then
      G.pred (fun i ↦ Option.get (q i) (h i)) a
    else true

/-- Distribution of `anchoredGame`. -/
lemma anchoredGame_dist {N : ℕ} (G : MultiplayerGame N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (i : Fin N) :
    (anchoredGame G hα0 hα1).dist i = anchoredPMF (G.dist i) hα0 hα1 :=
  rfl

/-- Verifier predicate of `anchoredGame`. -/
lemma anchoredGame_pred {N : ℕ} (G : MultiplayerGame N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (q : ∀ i, Option (G.Q i)) (a : ∀ i, G.A i) :
    (anchoredGame G hα0 hα1).pred q a =
      if h : ∀ i, (q i).isSome = true then
        G.pred (fun i ↦ Option.get (q i) (h i)) a
      else true :=
  rfl

end NonlocalGames

/-! ### 3. Concave amplification functions, combinatorial factor, and displayed expressions -/

section AmplificationExpressions

/-- Multiplayer concave function $\Psi_{\mathrm{Mult}}(q, x) = N - \prod_{i} \exp(-q_i x_i)$
from `sn-article.tex` (L150, L334). -/
def multConcave {N : ℕ} (q x : Fin N → ℝ) : ℝ :=
  (N : ℝ) - ∏ i : Fin N, Real.exp (-q i * x i)

/-- Unfolding formula for `multConcave`. -/
lemma multConcave_def {N : ℕ} (q x : Fin N → ℝ) :
    multConcave q x = (N : ℝ) - ∏ i : Fin N, Real.exp (-q i * x i) := by
  rfl

/-- Diagonal restriction $\Psi(x) = N - \prod_i \exp(-q_i x) = N - \exp(-(\sum_i q_i) x)$
used in Section 2 (`sn-article.tex`, L1190, L1624). -/
def diagMultConcave {N : ℕ} (q : Fin N → ℝ) (x : ℝ) : ℝ :=
  multConcave q (fun _ ↦ x)

/-- Unfolding formula for `diagMultConcave`. -/
lemma diagMultConcave_def {N : ℕ} (q : Fin N → ℝ) (x : ℝ) :
    diagMultConcave q x = (N : ℝ) - ∏ i : Fin N, Real.exp (-q i * x) := by
  rfl

/-- Closed-form exponential representation of `diagMultConcave`. -/
lemma diagMultConcave_eq_sub_exp {N : ℕ} (q : Fin N → ℝ) (x : ℝ) :
    diagMultConcave q x = (N : ℝ) - Real.exp (-(∑ i : Fin N, q i) * x) := by
  rw [diagMultConcave_def, ← Real.exp_sum]
  congr 2
  simp [Finset.sum_mul]

/-- Extended real inverse $\Psi_{\mathrm{diag}}^{-1}(y) = -\ln(N - y) / \sum_i q_i$ on
`(-∞, N)`. -/
def diagMultConcaveInv {N : ℕ} (q : Fin N → ℝ) (y : ℝ) : ℝ :=
  -(Real.log ((N : ℝ) - y) / ∑ i : Fin N, q i)

/-- Unfolding formula for `diagMultConcaveInv`. -/
lemma diagMultConcaveInv_def {N : ℕ} (q : Fin N → ℝ) (y : ℝ) :
    diagMultConcaveInv q y = -(Real.log ((N : ℝ) - y) / ∑ i : Fin N, q i) := by
  rfl

/-- Explicit inverse formula written in `sn-article.tex` (L1624, L1688):
$\prod_i (-q_i^{-1} \log_2(-N + y))$. -/
def explicitLogInv {N : ℕ} (q : Fin N → ℝ) (y : ℝ) : ℝ :=
  ∏ i : Fin N, (-(q i)⁻¹ * Real.logb 2 (-(N : ℝ) + y))

/-- Unfolding formula for `explicitLogInv`. -/
lemma explicitLogInv_def {N : ℕ} (q : Fin N → ℝ) (y : ℝ) :
    explicitLogInv q y = ∏ i : Fin N, (-(q i)⁻¹ * Real.logb 2 (-(N : ℝ) + y)) := by
  rfl

/-- Sign-corrected explicit log formula $\prod_i (-q_i^{-1} \log_2(N - y))$. -/
def explicitLogInvCorrected {N : ℕ} (q : Fin N → ℝ) (y : ℝ) : ℝ :=
  ∏ i : Fin N, (-(q i)⁻¹ * Real.logb 2 ((N : ℝ) - y))

/-- Unfolding formula for `explicitLogInvCorrected`. -/
lemma explicitLogInvCorrected_def {N : ℕ} (q : Fin N → ℝ) (y : ℝ) :
    explicitLogInvCorrected q y = ∏ i : Fin N, (-(q i)⁻¹ * Real.logb 2 ((N : ℝ) - y)) := by
  rfl

/-- Combinatorial amplification constant $C(N, n) = N \sum_{i=1}^n \binom{N}{i}$ (`L352`). -/
def amplificationConstant (N n : ℕ) : ℝ :=
  (N : ℝ) * ∑ i ∈ Finset.Icc 1 n, (Nat.choose N i : ℝ)

/-- Unfolding formula for `amplificationConstant`. -/
lemma amplificationConstant_def (N n : ℕ) :
    amplificationConstant N n = (N : ℝ) * ∑ i ∈ Finset.Icc 1 n, (Nat.choose N i : ℝ) := by
  rfl

/-- Upper bound for `q i` in Theorem 1 (`sn-article.tex`, L1131). -/
def qUpperBound (N n : ℕ) (ε δ : Fin n → ℝ) (i : Fin N) (hi : i.1 < n) : ℝ :=
  (Nat.factorial n : ℝ) * Real.log (ε ⟨i.1, hi⟩)⁻¹ *
    (∏ j : Fin n, if j.1 ≠ i.1 then δ j else 1) ^ N

/-- Unfolding formula for `qUpperBound`. -/
lemma qUpperBound_def (N n : ℕ) (ε δ : Fin n → ℝ) (i : Fin N) (hi : i.1 < n) :
    qUpperBound N n ε δ i hi =
      (Nat.factorial n : ℝ) * Real.log (ε ⟨i.1, hi⟩)⁻¹ *
        (∏ j : Fin n, if j.1 ≠ i.1 then δ j else 1) ^ N := by
  rfl

/-- Parameter hypotheses from Theorem 1 (`sn-article.tex`, L150, L380, L1131): strictly
positive, pairwise distinct parameters `ε, δ ∈ (0, 1]` and `0 < q i < qUpperBound`. -/
structure ParamConditions (N n : ℕ) (ε δ : Fin n → ℝ) (q : Fin N → ℝ) : Prop where
  N_pos : 0 < N
  n_pos : 0 < n
  N_le_n : N ≤ n
  eps_pos : ∀ k, 0 < ε k
  eps_le_one : ∀ k, ε k ≤ 1
  delta_pos : ∀ k, 0 < δ k
  delta_le_one : ∀ k, δ k ≤ 1
  eps_inj : Function.Injective ε
  delta_inj : Function.Injective δ
  eps_ne_delta : ∀ j k, ε j ≠ δ k
  q_pos : ∀ i, 0 < q i
  q_lt : ∀ i : Fin N, q i < qUpperBound N n ε δ i (lt_of_lt_of_le i.2 N_le_n)

/-- Single-coordinate concave amplification inequality from `sn-article.tex` (L190). -/
def SingleCoordAmplification {N n : ℕ} {Q : Fin N → Type*} [∀ i, Fintype (Q i)]
    (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ) (ψ : Fin N → ℝ → ℝ)
    (ε δ : Fin n → ℝ) (hN : N ≤ n) : Prop :=
  ∀ i : Fin N,
    multJointExp p (fun q ↦ ψ i (coordInnerExp p i μ (restrictOther i q))) ≤
      ε ⟨i.1, lt_of_lt_of_le i.2 hN⟩ *
        ψ i (∏ j : Fin n, if j.1 ≠ i.1 then δ j else 1)

/-- Characterization of `SingleCoordAmplification`. -/
lemma singleCoordAmplification_iff {N n : ℕ} {Q : Fin N → Type*} [∀ i, Fintype (Q i)]
    (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ) (ψ : Fin N → ℝ → ℝ)
    (ε δ : Fin n → ℝ) (hN : N ≤ n) :
    SingleCoordAmplification p μ ψ ε δ hN ↔
      ∀ i : Fin N,
        multJointExp p (fun q ↦ ψ i (coordInnerExp p i μ (restrictOther i q))) ≤
          ε ⟨i.1, lt_of_lt_of_le i.2 hN⟩ *
            ψ i (∏ j : Fin n, if j.1 ≠ i.1 then δ j else 1) :=
  Iff.rfl

/-- System `(1)` (`sn-article.tex`, L203–214) over `k`-tuples of distinct players (`2 ≤ k ≤ N`).
Includes both the literal `k = 2` (`1 / √2`), `k = 3` (`1 / √3`), and general `k`-player
inequalities from `(1)`. -/
def AmplificationSystemOne {N n : ℕ} {Q : Fin N → Type*} [∀ i, Fintype (Q i)]
    (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ) (ψ : Fin N → ℝ → ℝ)
    (ε δ : Fin n → ℝ) (hN : N ≤ n) : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → k ≤ N → ∀ idx : Fin k → Fin N,
    Function.Injective idx →
    multJointExp p
      (fun q ↦ ∏ r : Fin k, ψ (idx r) (coordInnerExp p (idx r) μ (restrictOther (idx r) q))) ≤
      (Real.sqrt (k : ℝ))⁻¹ *
        ∑ r : Fin k,
          ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 hN⟩ *
            ψ (idx r)
              (∏ l : Fin n, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1)

/-- Characterization of `AmplificationSystemOne`. -/
lemma amplificationSystemOne_iff {N n : ℕ} {Q : Fin N → Type*} [∀ i, Fintype (Q i)]
    (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ) (ψ : Fin N → ℝ → ℝ)
    (ε δ : Fin n → ℝ) (hN : N ≤ n) :
    AmplificationSystemOne p μ ψ ε δ hN ↔
      ∀ {k : ℕ}, 2 ≤ k → k ≤ N → ∀ idx : Fin k → Fin N,
        Function.Injective idx →
        multJointExp p
          (fun q ↦ ∏ r : Fin k,
            ψ (idx r) (coordInnerExp p (idx r) μ (restrictOther (idx r) q))) ≤
          (Real.sqrt (k : ℝ))⁻¹ *
            ∑ r : Fin k,
              ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 hN⟩ *
                ψ (idx r)
                  (∏ l : Fin n, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1) :=
  Iff.rfl

/-- Supremum term on the right-hand side of `(2)` (`sn-article.tex`, L312): supremum over
all nonempty `ε`-products of length `2 ≤ |S| ≤ N` and `∑ ε_i δ_i` sums of length `1 ≤ |S| ≤ N`. -/
def ineqTwoSup {n : ℕ} (N : ℕ) (ε δ : Fin n → ℝ) : ℝ :=
  max
    (Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset (Fin n) ↦
      if 2 ≤ S.card ∧ S.card ≤ N then ∏ i ∈ S, ε i else 0)
    (Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset (Fin n) ↦
      if 1 ≤ S.card ∧ S.card ≤ N then ∑ i ∈ S, ε i * δ i else 0)

/-- Unfolding formula for `ineqTwoSup`. -/
lemma ineqTwoSup_def {n : ℕ} (N : ℕ) (ε δ : Fin n → ℝ) :
    ineqTwoSup N ε δ =
      max
        (Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset (Fin n) ↦
          if 2 ≤ S.card ∧ S.card ≤ N then ∏ i ∈ S, ε i else 0)
        (Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset (Fin n) ↦
          if 1 ≤ S.card ∧ S.card ≤ N then ∑ i ∈ S, ε i * δ i else 0) := by
  rfl

/-- Positivity of `ineqTwoSup` when `1 ≤ N`, `0 < n`, and `ε, δ` are positive. -/
lemma ineqTwoSup_pos {N n : ℕ} {ε δ : Fin n → ℝ} (hN : 1 ≤ N) (hn : 0 < n)
    (hε : ∀ i, 0 < ε i) (hδ : ∀ i, 0 < δ i) :
    0 < ineqTwoSup N ε δ := by
  rw [ineqTwoSup_def]
  refine lt_max_of_lt_right ?_
  let i₀ : Fin n := ⟨0, hn⟩
  let f : Finset (Fin n) → ℝ := fun S ↦ if 1 ≤ S.card ∧ S.card ≤ N then ∑ i ∈ S, ε i * δ i else 0
  have hle : f {i₀} ≤ Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ f :=
    Finset.le_sup' f (Finset.mem_univ {i₀})
  have hf : f {i₀} = ε i₀ * δ i₀ := by
    simp [f, hN]
  rw [hf] at hle
  exact lt_of_lt_of_le (mul_pos (hε i₀) (hδ i₀)) hle

/-- Supremum term inside $\Psi^{-1}[\cdot]$ in `(3)` (`sn-article.tex`, L344). -/
def ineqThreeSup {N : ℕ} [NeZero N] {Q : Fin N → Type*} [∀ i, Fintype (Q i)]
    (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ) (ψ : Fin N → ℝ → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun i : Fin N ↦
    multJointExp p (fun q ↦ ψ i (coordInnerExp p i μ (restrictOther i q)))

/-- Unfolding formula for `ineqThreeSup`. -/
lemma ineqThreeSup_def {N : ℕ} [NeZero N] {Q : Fin N → Type*} [∀ i, Fintype (Q i)]
    (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ) (ψ : Fin N → ℝ → ℝ) :
    ineqThreeSup p μ ψ =
      Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun i : Fin N ↦
        multJointExp p (fun q ↦ ψ i (coordInnerExp p i μ (restrictOther i q))) := by
  rfl

/-- Right-hand side `(4)` (`sn-article.tex`, L374, L1858) over injective `N`-tuples in `Fin n`. -/
def ineqFourRhs (N n : ℕ) (ε δ : Fin n → ℝ) : ℝ :=
  ((Finset.univ.filter fun t : Fin N → Fin n ↦ Function.Injective t).prod fun t ↦
      ∑ r : Fin N, ε (t r)) +
    ((Finset.univ.filter fun t : Fin N → Fin n ↦ Function.Injective t).sum fun t ↦
      ∑ r : Fin N, δ (t r))

/-- Unfolding formula for `ineqFourRhs`. -/
lemma ineqFourRhs_def (N n : ℕ) (ε δ : Fin n → ℝ) :
    ineqFourRhs N n ε δ =
      ((Finset.univ.filter fun t : Fin N → Fin n ↦ Function.Injective t).prod fun t ↦
          ∑ r : Fin N, ε (t r)) +
        ((Finset.univ.filter fun t : Fin N → Fin n ↦ Function.Injective t).sum fun t ↦
          ∑ r : Fin N, δ (t r)) := by
  rfl

/-- Adjacent-distinct variant of `(4)` where consecutive indices `t r ≠ t (r + 1)` differ. -/
def ineqFourRhsAdj (N n : ℕ) (ε δ : Fin n → ℝ) : ℝ :=
  ((Finset.univ.filter fun t : Fin N → Fin n ↦
      ∀ r : Fin N, (h : r.1 + 1 < N) → t r ≠ t ⟨r.1 + 1, h⟩).prod fun t ↦
      ∑ r : Fin N, ε (t r)) +
    ((Finset.univ.filter fun t : Fin N → Fin n ↦
      ∀ r : Fin N, (h : r.1 + 1 < N) → t r ≠ t ⟨r.1 + 1, h⟩).sum fun t ↦
      ∑ r : Fin N, δ (t r))

/-- Unfolding formula for `ineqFourRhsAdj`. -/
lemma ineqFourRhsAdj_def (N n : ℕ) (ε δ : Fin n → ℝ) :
    ineqFourRhsAdj N n ε δ =
      ((Finset.univ.filter fun t : Fin N → Fin n ↦
          ∀ r : Fin N, (h : r.1 + 1 < N) → t r ≠ t ⟨r.1 + 1, h⟩).prod fun t ↦
          ∑ r : Fin N, ε (t r)) +
        ((Finset.univ.filter fun t : Fin N → Fin n ↦
          ∀ r : Fin N, (h : r.1 + 1 < N) → t r ≠ t ⟨r.1 + 1, h⟩).sum fun t ↦
          ∑ r : Fin N, δ (t r)) := by
  rfl

/-- Right-hand side `(5)` (`sn-article.tex`, L377, L1905) over injective `N`-tuples in `Fin n`. -/
def ineqFiveRhs (N n : ℕ) [NeZero n] (ε δ : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun t : Fin N → Fin n ↦
    if Function.Injective t then (∏ r₁ : Fin N, ∏ r₂ : Fin N, δ (t r₁) * ε (t r₂)) ^ N else 0

/-- Unfolding formula for `ineqFiveRhs`. -/
lemma ineqFiveRhs_def (N n : ℕ) [NeZero n] (ε δ : Fin n → ℝ) :
    ineqFiveRhs N n ε δ =
      Finset.univ.sup' Finset.univ_nonempty fun t : Fin N → Fin n ↦
        if Function.Injective t then
          (∏ r₁ : Fin N, ∏ r₂ : Fin N, δ (t r₁) * ε (t r₂)) ^ N
        else 0 := by
  rfl

end AmplificationExpressions

end Papers.arxiv_2605_08259

end
