module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxiao Chen, Jiashuo Jiang, Stefanus Jasin,
   "Decentralized Multi-product Pricing: Diagonal Dominance, Nash Equilibrium, and Price of
   Anarchy", arXiv:2601.18117 (v2), https://arxiv.org/abs/2601.18117. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Optimization.GameTheory.Basic

/-!
# Definitions for Decentralized Multi-Product Pricing and Price of Anarchy

Core definitions for the linear multi-product demand model with possibly asymmetric cross-price
effects, centralized revenue maximization, the decentralized pricing game
(`GameTheory.IsNashEquilibrium`), the Price of Anarchy ratio, positive-definite matrices
(`CFC.sqrt`), the normalized interaction matrix, and the externality matrix `Q` from
Chen–Jiang–Jasin (`arXiv:2601.18117v2`).

## Source correspondence

Formalizes the definitions in `paper.tex` (`arXiv:2601.18117v2`):
- `\label{assump:linear-demand}`, `\label{assump:diagdom}`:
  `expectedDemand`, `revenue`, `symmPart`, `ownPriceDiag`.
- `\label{def:pricing-game}`, `\label{def:Nash-equilibrium}`: `pricingPayoff`,
  `IsPricingNashEquilibrium`.
- `\label{def:A-NE}`, `\label{eq:p-NE}`: `nashMatrix`,
  `centralOptimalPrice`, `nashEquilibriumPrice`.
- `\label{def:K-matrix}`, `\label{def:PoA}`: `nashRevenueMatrix`, `priceOfAnarchy`,
  `minPriceOfAnarchy`, `maxPriceOfAnarchy`.
- `\label{def:Ltilde-Ktilde}`,
  `\label{def:Y-matrix}`: `posDefRevL`, `posDefRevK`, `poaMatrix`, `demandPosH`, `demandPosG`,
  `auxMatrixY`.
- `\label{lem:interaction-norm}`, `\label{eq:PoA-mu-bound}`: `offDiagPart`, `poaBoundFun`.
- `\label{def:M-norm}`,
  `\label{eq:externality-matrix}`: `normInteractionMatrix`, `normInteractionSymm`,
  `externalityMatrix`, `localDiagDomTwoSided`, `spectralInteractionParam`.
-/

public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2601_18117

/-! ### Symmetric Part, Linear Demand, Revenue, and Decentralized Pricing Game -/

section DemandAndGame

variable {ι : Type*}

/-- Symmetric part `B_s = (B + Bᵀ) / 2` of a real matrix `B`. -/
noncomputable def symmPart (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (B + Bᵀ)

theorem symmPart_def (B : Matrix ι ι ℝ) :
    symmPart B = (1 / 2 : ℝ) • (B + Bᵀ) := by rfl

@[simp]
theorem symmPart_apply (B : Matrix ι ι ℝ) (i j : ι) :
    symmPart B i j = (B i j + B j i) / 2 := by
  rw [symmPart_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

theorem isSymm_symmPart (B : Matrix ι ι ℝ) : (symmPart B).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, symmPart_apply, symmPart_apply, add_comm]

theorem isHermitian_symmPart (B : Matrix ι ι ℝ) : (symmPart B).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmPart B)

theorem symmPart_eq_self {B : Matrix ι ι ℝ} (hB : B.IsSymm) : symmPart B = B := by
  ext i j
  rw [symmPart_apply, hB.apply i j]
  ring

variable [Fintype ι]

theorem dotProduct_symmPart_mulVec (B : Matrix ι ι ℝ) (p : ι → ℝ) :
    p ⬝ᵥ (symmPart B *ᵥ p) = p ⬝ᵥ (B *ᵥ p) := by
  have hT : p ⬝ᵥ (Bᵀ *ᵥ p) = p ⬝ᵥ (B *ᵥ p) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [symmPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    hT, smul_eq_mul]
  ring

/-- Expected demand vector `F(p) = a + B *ᵥ p` for linear demand with baseline intercept `a` and
price sensitivity matrix `B`. -/
noncomputable def expectedDemand (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) : ι → ℝ :=
  a + B *ᵥ p

theorem expectedDemand_def (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) :
    expectedDemand a B p = a + B *ᵥ p := by rfl

@[simp]
theorem expectedDemand_apply (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) (i : ι) :
    expectedDemand a B p i = a i + ∑ j, B i j * p j := by
  rw [expectedDemand_def]; rfl

/-- Aggregate expected revenue `R(p) = a ⬝ᵥ p + p ⬝ᵥ (B *ᵥ p)`. -/
noncomputable def revenue (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) : ℝ :=
  a ⬝ᵥ p + p ⬝ᵥ (B *ᵥ p)

theorem revenue_def (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) :
    revenue a B p = a ⬝ᵥ p + p ⬝ᵥ (B *ᵥ p) := by rfl

theorem revenue_eq_symmPart (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) :
    revenue a B p = a ⬝ᵥ p + p ⬝ᵥ (symmPart B *ᵥ p) := by
  rw [revenue_def, dotProduct_symmPart_mulVec]

theorem revenue_eq_sum_mul_expectedDemand (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) :
    revenue a B p = ∑ i, p i * expectedDemand a B p i := by
  simp only [revenue_def, expectedDemand_apply, dotProduct, Matrix.mulVec, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (a i) (p i)

/-- Payoff `u_i(p) = p_i * F_i(p)` of product `i` in the decentralized pricing game. -/
noncomputable def pricingPayoff (a : ι → ℝ) (B : Matrix ι ι ℝ) (i : ι) (p : ι → ℝ) : ℝ :=
  p i * expectedDemand a B p i

theorem pricingPayoff_def (a : ι → ℝ) (B : Matrix ι ι ℝ) (i : ι) (p : ι → ℝ) :
    pricingPayoff a B i p = p i * expectedDemand a B p i := by rfl

@[simp]
theorem pricingPayoff_apply (a : ι → ℝ) (B : Matrix ι ι ℝ) (i : ι) (p : ι → ℝ) :
    pricingPayoff a B i p = p i * (a i + ∑ j, B i j * p j) := by
  simp [pricingPayoff_def]

theorem sum_pricingPayoff_eq_revenue (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) :
    ∑ i, pricingPayoff a B i p = revenue a B p := by
  rw [revenue_eq_sum_mul_expectedDemand]
  rfl

theorem pricingPayoff_expanded [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℝ) (i : ι)
    (p : ι → ℝ) :
    pricingPayoff a B i p =
      a i * p i + B i i * (p i) ^ 2 + p i * ∑ j ∈ Finset.univ.erase i, B i j * p j := by
  rw [pricingPayoff_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- A price vector `p` is a pure-strategy Nash equilibrium of the decentralized pricing game iff it
is a `GameTheory.IsNashEquilibrium` for `pricingPayoff a B`. -/
def IsPricingNashEquilibrium [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  GameTheory.IsNashEquilibrium (pricingPayoff a B) p

theorem isPricingNashEquilibrium_def [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℝ)
    (p : ι → ℝ) :
    IsPricingNashEquilibrium a B p = GameTheory.IsNashEquilibrium (pricingPayoff a B) p := by rfl

@[simp]
theorem isPricingNashEquilibrium_iff [DecidableEq ι] {a : ι → ℝ} {B : Matrix ι ι ℝ}
    {p : ι → ℝ} :
    IsPricingNashEquilibrium a B p ↔
      ∀ i (p' : ℝ), pricingPayoff a B i (Function.update p i p') ≤ pricingPayoff a B i p := by
  rw [isPricingNashEquilibrium_def, GameTheory.isNashEquilibrium_iff]

end DemandAndGame

/-! ### Equilibrium Matrices, Price Vectors, and Price of Anarchy -/

section MatrixAndPoADefs

variable {ι : Type*}

/-- Diagonal matrix `D = diag(-b_11, ..., -b_NN)` of own-price effect magnitudes. -/
def ownPriceDiag [DecidableEq ι] (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ -B i i)

theorem ownPriceDiag_def [DecidableEq ι] (B : Matrix ι ι ℝ) :
    ownPriceDiag B = Matrix.diagonal (fun i ↦ -B i i) := by rfl

@[simp]
theorem ownPriceDiag_apply [DecidableEq ι] (B : Matrix ι ι ℝ) (i j : ι) :
    ownPriceDiag B i j = if i = j then -B i i else 0 := by
  rw [ownPriceDiag_def, Matrix.diagonal_apply]

/-- Off-diagonal part `C = B + D` of the price sensitivity matrix `B`. -/
def offDiagPart [DecidableEq ι] (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  B + ownPriceDiag B

theorem offDiagPart_def [DecidableEq ι] (B : Matrix ι ι ℝ) :
    offDiagPart B = B + ownPriceDiag B := by rfl

@[simp]
theorem offDiagPart_apply [DecidableEq ι] (B : Matrix ι ι ℝ) (i j : ι) :
    offDiagPart B i j = if i = j then 0 else B i j := by
  rw [offDiagPart_def, Matrix.add_apply, ownPriceDiag_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- Nash equilibrium matrix `A^NE = B + diag(b_ii)`, obtained by doubling the diagonal of `B`. -/
noncomputable def nashMatrix [DecidableEq ι] (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  B + Matrix.diagonal (fun i ↦ B i i)

theorem nashMatrix_def [DecidableEq ι] (B : Matrix ι ι ℝ) :
    nashMatrix B = B + Matrix.diagonal (fun i ↦ B i i) := by rfl

@[simp]
theorem nashMatrix_apply [DecidableEq ι] (B : Matrix ι ι ℝ) (i j : ι) :
    nashMatrix B i j = if i = j then 2 * B i i else B i j := by
  rw [nashMatrix_def, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; ring
  · simp

theorem nashMatrix_eq_sub_ownPriceDiag [DecidableEq ι] (B : Matrix ι ι ℝ) :
    nashMatrix B = B - ownPriceDiag B := by
  ext i j
  rw [nashMatrix_apply, Matrix.sub_apply, ownPriceDiag_apply]
  split_ifs with h
  · subst h; ring
  · ring

theorem isSymm_nashMatrix [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    (nashMatrix B).IsSymm := by
  rw [nashMatrix_def]
  exact hB.add (Matrix.isSymm_diagonal _)

variable [Fintype ι] [DecidableEq ι]

/-- Centralized optimal price vector `p* = -(1/2) B_s⁻¹ a`. -/
noncomputable def centralOptimalPrice (B : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  (-(1 / 2 : ℝ)) • ((symmPart B)⁻¹ *ᵥ a)

theorem centralOptimalPrice_def (B : Matrix ι ι ℝ) (a : ι → ℝ) :
    centralOptimalPrice B a = (-(1 / 2 : ℝ)) • ((symmPart B)⁻¹ *ᵥ a) := by rfl

/-- Decentralized Nash equilibrium price vector `p^NE = -(A^NE)⁻¹ a`. -/
noncomputable def nashEquilibriumPrice (B : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  -((nashMatrix B)⁻¹ *ᵥ a)

theorem nashEquilibriumPrice_def (B : Matrix ι ι ℝ) (a : ι → ℝ) :
    nashEquilibriumPrice B a = -((nashMatrix B)⁻¹ *ᵥ a) := by rfl

/-- Nash revenue matrix `K = -4 (A^NE)⁻ᵀ D (A^NE)⁻¹`. -/
noncomputable def nashRevenueMatrix (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (-4 : ℝ) • ((nashMatrix B)⁻¹ᵀ * ownPriceDiag B * (nashMatrix B)⁻¹)

theorem nashRevenueMatrix_def (B : Matrix ι ι ℝ) :
    nashRevenueMatrix B =
      (-4 : ℝ) • ((nashMatrix B)⁻¹ᵀ * ownPriceDiag B * (nashMatrix B)⁻¹) := by rfl

/-- Price of anarchy `PoA(a) = R(p^NE) / R(p*)` at baseline demand vector `a`. -/
noncomputable def priceOfAnarchy (B : Matrix ι ι ℝ) (a : ι → ℝ) : ℝ :=
  revenue a B (nashEquilibriumPrice B a) / revenue a B (centralOptimalPrice B a)

theorem priceOfAnarchy_def (B : Matrix ι ι ℝ) (a : ι → ℝ) :
    priceOfAnarchy B a =
      revenue a B (nashEquilibriumPrice B a) / revenue a B (centralOptimalPrice B a) := by rfl

/-- Worst-case price of anarchy `inf_{a ≠ 0} PoA(a)` for a demand sensitivity matrix `B`. -/
noncomputable def minPriceOfAnarchy (B : Matrix ι ι ℝ) : ℝ :=
  sInf {r : ℝ | ∃ a : ι → ℝ, a ≠ 0 ∧ priceOfAnarchy B a = r}

theorem minPriceOfAnarchy_def (B : Matrix ι ι ℝ) :
    minPriceOfAnarchy B = sInf {r : ℝ | ∃ a : ι → ℝ, a ≠ 0 ∧ priceOfAnarchy B a = r} := by rfl

/-- Best-case price of anarchy `sup_{a ≠ 0} PoA(a)` for a demand sensitivity matrix `B`. -/
noncomputable def maxPriceOfAnarchy (B : Matrix ι ι ℝ) : ℝ :=
  sSup {r : ℝ | ∃ a : ι → ℝ, a ≠ 0 ∧ priceOfAnarchy B a = r}

theorem maxPriceOfAnarchy_def (B : Matrix ι ι ℝ) :
    maxPriceOfAnarchy B = sSup {r : ℝ | ∃ a : ι → ℝ, a ≠ 0 ∧ priceOfAnarchy B a = r} := by rfl

end MatrixAndPoADefs

/-! ### Curvature, Auxiliary Spectral Matrices, and Scalar Bound -/

section SpectralMatrixDefs

variable {ι : Type*}

/-- Positive definite revenue curvature matrix `H = -B_s`. -/
noncomputable def demandPosH (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -symmPart B

theorem demandPosH_def (B : Matrix ι ι ℝ) : demandPosH B = -symmPart B := by rfl

@[simp]
theorem demandPosH_apply (B : Matrix ι ι ℝ) (i j : ι) :
    demandPosH B i j = -((B i j + B j i) / 2) := by
  rw [demandPosH_def, Matrix.neg_apply, symmPart_apply]

/-- Negated Nash equilibrium matrix `G = -A^NE = D - B`. -/
noncomputable def demandPosG [DecidableEq ι] (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -(nashMatrix B)

theorem demandPosG_def [DecidableEq ι] (B : Matrix ι ι ℝ) :
    demandPosG B = -(nashMatrix B) := by rfl

@[simp]
theorem demandPosG_apply [DecidableEq ι] (B : Matrix ι ι ℝ) (i j : ι) :
    demandPosG B i j = if i = j then -(2 * B i i) else -B i j := by
  rw [demandPosG_def, Matrix.neg_apply, nashMatrix_apply]
  split_ifs <;> rfl

theorem demandPosG_eq_ownPriceDiag_sub [DecidableEq ι] (B : Matrix ι ι ℝ) :
    demandPosG B = ownPriceDiag B - B := by
  rw [demandPosG_def, nashMatrix_eq_sub_ownPriceDiag, neg_sub]

theorem symmPart_demandPosG_eq [DecidableEq ι] (B : Matrix ι ι ℝ) :
    symmPart (demandPosG B) = demandPosH B + ownPriceDiag B := by
  ext i j
  rw [symmPart_apply, Matrix.add_apply, demandPosG_apply, demandPosG_apply, demandPosH_apply,
    ownPriceDiag_apply]
  split_ifs with h
  · subst h; ring
  · rw [eq_comm] at h; contradiction
  · rw [eq_comm] at h; contradiction
  · ring

/-- Normalized interaction matrix `M_norm` with `(M_norm)_ij = b_ij / sqrt((-b_ii)(-b_jj))` for
`i ≠ j` and `0` on the diagonal. -/
noncomputable def normInteractionMatrix [DecidableEq ι] (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else B i j / Real.sqrt ((-B i i) * (-B j j))

theorem normInteractionMatrix_def [DecidableEq ι] (B : Matrix ι ι ℝ) :
    normInteractionMatrix B =
      Matrix.of fun i j ↦ if i = j then 0 else B i j / Real.sqrt ((-B i i) * (-B j j)) := by rfl

@[simp]
theorem normInteractionMatrix_apply [DecidableEq ι] (B : Matrix ι ι ℝ) (i j : ι) :
    normInteractionMatrix B i j =
      if i = j then 0 else B i j / Real.sqrt ((-B i i) * (-B j j)) := by rfl

/-- Symmetric part `S = (M_norm + M_normᵀ) / 2` of the normalized interaction matrix. -/
noncomputable def normInteractionSymm [DecidableEq ι] (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  symmPart (normInteractionMatrix B)

theorem normInteractionSymm_def [DecidableEq ι] (B : Matrix ι ι ℝ) :
    normInteractionSymm B = symmPart (normInteractionMatrix B) := by rfl

variable [Fintype ι] [DecidableEq ι]

/-- Positive definite centralized revenue matrix `L̃ = -B_s⁻¹`. -/
noncomputable def posDefRevL (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -(symmPart B)⁻¹

theorem posDefRevL_def (B : Matrix ι ι ℝ) : posDefRevL B = -(symmPart B)⁻¹ := by rfl

/-- Positive definite Nash revenue matrix `K̃ = -K`. -/
noncomputable def posDefRevK (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -(nashRevenueMatrix B)

theorem posDefRevK_def (B : Matrix ι ι ℝ) : posDefRevK B = -(nashRevenueMatrix B) := by rfl

/-- Price-of-anarchy matrix `M = L̃^{-1/2} K̃ L̃^{-1/2}`. -/
noncomputable def poaMatrix (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (posDefRevL B)⁻¹ * posDefRevK B * CFC.sqrt (posDefRevL B)⁻¹

theorem poaMatrix_def (B : Matrix ι ι ℝ) :
    poaMatrix B = CFC.sqrt (posDefRevL B)⁻¹ * posDefRevK B * CFC.sqrt (posDefRevL B)⁻¹ := by rfl

/-- Auxiliary matrix `Y = H^{1/2} G⁻¹ H^{1/2}`. -/
noncomputable def auxMatrixY (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (demandPosH B) * (demandPosG B)⁻¹ * CFC.sqrt (demandPosH B)

theorem auxMatrixY_def (B : Matrix ι ι ℝ) :
    auxMatrixY B = CFC.sqrt (demandPosH B) * (demandPosG B)⁻¹ * CFC.sqrt (demandPosH B) := by rfl

/-- Externality matrix `Q = M_norm (I - S)⁻¹ M_normᵀ`. -/
noncomputable def externalityMatrix (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  normInteractionMatrix B * (1 - normInteractionSymm B)⁻¹ * (normInteractionMatrix B)ᵀ

theorem externalityMatrix_def (B : Matrix ι ι ℝ) :
    externalityMatrix B =
      normInteractionMatrix B * (1 - normInteractionSymm B)⁻¹ * (normInteractionMatrix B)ᵀ := by
  rfl

/-- Local row diagonal-dominance parameter `∑_{j ≠ i} |b_ij| / (-b_ii)`. -/
noncomputable def localDiagDomAbs (B : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, |B i j|) / (-B i i)

theorem localDiagDomAbs_def (B : Matrix ι ι ℝ) (i : ι) :
    localDiagDomAbs B i = (∑ j ∈ Finset.univ.erase i, |B i j|) / (-B i i) := by rfl

/-- Local two-sided diagonal-dominance parameter
`μ_i = max (∑_{j ≠ i} |b_ij|, ∑_{j ≠ i} |b_ji|) / (-b_ii)`. -/
noncomputable def localDiagDomTwoSided (B : Matrix ι ι ℝ) (i : ι) : ℝ :=
  max (∑ j ∈ Finset.univ.erase i, |B i j|) (∑ j ∈ Finset.univ.erase i, |B j i|) / (-B i i)

theorem localDiagDomTwoSided_def (B : Matrix ι ι ℝ) (i : ι) :
    localDiagDomTwoSided B i =
      max (∑ j ∈ Finset.univ.erase i, |B i j|) (∑ j ∈ Finset.univ.erase i, |B j i|) /
        (-B i i) := by rfl

/-- Signed row interaction sum `∑_{j ≠ i} b_ij / (-b_ii)`. -/
noncomputable def localDiagDomSigned (B : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, B i j) / (-B i i)

theorem localDiagDomSigned_def (B : Matrix ι ι ℝ) (i : ι) :
    localDiagDomSigned B i = (∑ j ∈ Finset.univ.erase i, B i j) / (-B i i) := by rfl

/-- Spectral interaction parameter `μ_spectral = ‖M_norm‖_2` (largest singular value). -/
noncomputable def spectralInteractionParam (B : Matrix ι ι ℝ) : ℝ :=
  ‖normInteractionMatrix B‖

theorem spectralInteractionParam_def (B : Matrix ι ι ℝ) :
    spectralInteractionParam B = ‖normInteractionMatrix B‖ := by rfl

/-- Worst-case Price of Anarchy bound function `f(μ) = 4(1 - μ) / (2 - μ)^2`. -/
noncomputable def poaBoundFun (μ : ℝ) : ℝ :=
  4 * (1 - μ) / (2 - μ) ^ 2

theorem poaBoundFun_def (μ : ℝ) : poaBoundFun μ = 4 * (1 - μ) / (2 - μ) ^ 2 := by rfl

end SpectralMatrixDefs

end Papers.arxiv_2601_18117
