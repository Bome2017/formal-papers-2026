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

public import Papers.arxiv_2601_18117.Defs
public import PaperLib.Optimization.Convex.DifferentiableConvex
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Definitions for the Nonlinear Demand Extension

Core definitions for Section 6 (`sec:nonlinear`) and Appendix F (`app:nonlinear`) of
Chen–Jiang–Jasin (`arXiv:2601.18117v2`): the compact price box `𝒫 = ∏_i [0, p̄_i]`, aggregate
nonlinear revenue `R(p) = ∑_i p_i F_i(p)`, player payoffs, constrained pure-strategy Nash
equilibrium (`GameTheory.IsNashEquilibriumOn`), centralized benchmark `R*` and Price of Anarchy
`PoA(F, 𝒫)`, price-dependent Jacobian `B(p)` and spectral objects (`H(p)`, `D(p)`, `C(p)`,
`M_norm(p)`, `S(p)`, `Q(p)`, `μ_spectral(p)`), marginal revenue `g(p)`, and the curvature-adjusted
tangent remainder `E_x(p)` and minimum diagonal matrix `D_under`.

## Source correspondence

Formalizes the definitions in Section 6 (`paper.tex`):
- `\label{subsec:nl-model}`: `priceBox`, `nlRevenue`, `nlPricingPayoff`,
  `IsNLPricingNashEquilibrium`, `nlNashEquilibria`, `nlCentralOptimalRevenue`,
  `nlPriceOfAnarchy`, `nlJacobian`, `nlJacobianSymm`, `nlOwnPriceDiag`, `nlPosH`, `nlOffDiag`,
  `nlMarginalRevenue`.
- `\label{subsec:nl-poa}`: `nlNormInteractionMatrix`, `nlNormInteractionSymm`,
  `nlExternalityMatrix`, `nlSpectralInteractionParam`.
- `\label{subsec:nl-curvature}`: `nlTangentRemainder`, `nlOwnPriceMinDiag`.
-/

public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2601_18117

section NonlinearModelDefs

variable {ι : Type*}

/-- Common compact price box `𝒫 = ∏_i [0, p̄_i]`. -/
def priceBox (pBar : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (0 : ℝ) (pBar i)

theorem priceBox_def (pBar : ι → ℝ) :
    priceBox pBar = Set.pi Set.univ fun i ↦ Set.Icc (0 : ℝ) (pBar i) := by rfl

@[simp]
theorem mem_priceBox_iff {pBar p : ι → ℝ} :
    p ∈ priceBox pBar ↔ ∀ i, 0 ≤ p i ∧ p i ≤ pBar i := by
  simp only [priceBox_def, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

/-- Payoff `u_i(p) = p_i F_i(p)` of product `i` in the nonlinear pricing game. -/
noncomputable def nlPricingPayoff (F : ι → (ι → ℝ) → ℝ) (i : ι) (p : ι → ℝ) : ℝ :=
  p i * F i p

theorem nlPricingPayoff_def (F : ι → (ι → ℝ) → ℝ) (i : ι) (p : ι → ℝ) :
    nlPricingPayoff F i p = p i * F i p := by rfl

section DecidableDefs

variable [DecidableEq ι]

/-- Price-dependent Jacobian matrix `B(p) = (∂F_i / ∂p_j (p))`. -/
noncomputable def nlJacobian (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (F i) p (Pi.single j 1)

theorem nlJacobian_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlJacobian F p = Matrix.of fun i j ↦ fderiv ℝ (F i) p (Pi.single j 1) := by rfl

@[simp]
theorem nlJacobian_apply (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) (i j : ι) :
    nlJacobian F p i j = fderiv ℝ (F i) p (Pi.single j 1) := by rfl

/-- Symmetric part `B_s(p) = (B(p) + B(p)ᵀ) / 2` of the price-dependent Jacobian. -/
noncomputable def nlJacobianSymm (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  symmPart (nlJacobian F p)

theorem nlJacobianSymm_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlJacobianSymm F p = symmPart (nlJacobian F p) := by rfl

/-- Price-dependent diagonal own-price matrix `D(p) = diag(-b_11(p), ..., -b_NN(p))`. -/
noncomputable def nlOwnPriceDiag (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  ownPriceDiag (nlJacobian F p)

theorem nlOwnPriceDiag_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlOwnPriceDiag F p = ownPriceDiag (nlJacobian F p) := by rfl

/-- Price-dependent revenue curvature matrix `H(p) = -B_s(p)`. -/
noncomputable def nlPosH (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  demandPosH (nlJacobian F p)

theorem nlPosH_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlPosH F p = demandPosH (nlJacobian F p) := by rfl

/-- Price-dependent off-diagonal interaction matrix `C(p) = B(p) + D(p)`. -/
noncomputable def nlOffDiag (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  offDiagPart (nlJacobian F p)

theorem nlOffDiag_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlOffDiag F p = offDiagPart (nlJacobian F p) := by rfl

/-- Marginal revenue vector `g_i(p) = F_i(p) + p_i b_ii(p)`. -/
noncomputable def nlMarginalRevenue (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  F i p + p i * nlJacobian F p i i

theorem nlMarginalRevenue_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) (i : ι) :
    nlMarginalRevenue F p i = F i p + p i * nlJacobian F p i i := by rfl

/-- Price-dependent normalized interaction matrix `M_norm(p)`. -/
noncomputable def nlNormInteractionMatrix (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  normInteractionMatrix (nlJacobian F p)

theorem nlNormInteractionMatrix_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlNormInteractionMatrix F p = normInteractionMatrix (nlJacobian F p) := by rfl

/-- Price-dependent symmetric normalized matrix `S(p)`. -/
noncomputable def nlNormInteractionSymm (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  normInteractionSymm (nlJacobian F p)

theorem nlNormInteractionSymm_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlNormInteractionSymm F p = normInteractionSymm (nlJacobian F p) := by rfl

/-- Pure-strategy Nash equilibrium on the common price box `𝒫 = ∏_i [0, p̄_i]`. -/
def IsNLPricingNashEquilibrium (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc (0 : ℝ) (pBar i)) (nlPricingPayoff F) x

theorem isNLPricingNashEquilibrium_def (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    IsNLPricingNashEquilibrium pBar F x =
      GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc (0 : ℝ) (pBar i))
        (nlPricingPayoff F) x := by rfl

@[simp]
theorem isNLPricingNashEquilibrium_iff {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {x : ι → ℝ} :
    IsNLPricingNashEquilibrium pBar F x ↔
      x ∈ priceBox pBar ∧
        ∀ i, ∀ q ∈ Set.Icc (0 : ℝ) (pBar i),
          nlPricingPayoff F i (Function.update x i q) ≤ nlPricingPayoff F i x := by
  rw [isNLPricingNashEquilibrium_def, GameTheory.isNashEquilibriumOn_iff, mem_priceBox_iff]
  rfl

/-- Set of pure-strategy Nash equilibria `ℰ(F, 𝒫)`. -/
def nlNashEquilibria (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  {x | IsNLPricingNashEquilibrium pBar F x}

theorem nlNashEquilibria_def (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) :
    nlNashEquilibria pBar F = {x | IsNLPricingNashEquilibrium pBar F x} := by rfl

/-- Minimum diagonal matrix `D_under = diag(inf_{p ∈ 𝒫} (-b_11(p)), ..., inf_{p ∈ 𝒫} (-b_NN(p)))`.
-/
noncomputable def nlOwnPriceMinDiag (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ sInf ((fun p ↦ -nlJacobian F p i i) '' priceBox pBar)

theorem nlOwnPriceMinDiag_def (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) :
    nlOwnPriceMinDiag pBar F =
      Matrix.diagonal fun i ↦ sInf ((fun p ↦ -nlJacobian F p i i) '' priceBox pBar) := by rfl

end DecidableDefs

section FintypeDefs

variable [Fintype ι]

/-- Aggregate revenue `R(p) = ∑_i p_i F_i(p)` for nonlinear demand `F`. -/
noncomputable def nlRevenue (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i, p i * F i p

theorem nlRevenue_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlRevenue F p = ∑ i, p i * F i p := by rfl

theorem sum_nlPricingPayoff_eq_nlRevenue (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    ∑ i, nlPricingPayoff F i p = nlRevenue F p := by rfl

/-- Centralized optimal revenue `R* = sup_{p ∈ 𝒫} R(p)` on the price box. -/
noncomputable def nlCentralOptimalRevenue (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) : ℝ :=
  sSup (nlRevenue F '' priceBox pBar)

theorem nlCentralOptimalRevenue_def (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) :
    nlCentralOptimalRevenue pBar F = sSup (nlRevenue F '' priceBox pBar) := by rfl

/-- Nonlinear Price of Anarchy `PoA(F, 𝒫) = inf_{x ∈ ℰ(F, 𝒫)} R(x) / R*`. -/
noncomputable def nlPriceOfAnarchy [DecidableEq ι] (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) : ℝ :=
  sInf ((fun x ↦ nlRevenue F x / nlCentralOptimalRevenue pBar F) '' nlNashEquilibria pBar F)

theorem nlPriceOfAnarchy_def [DecidableEq ι] (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) :
    nlPriceOfAnarchy pBar F =
      sInf ((fun x ↦ nlRevenue F x / nlCentralOptimalRevenue pBar F) ''
        nlNashEquilibria pBar F) := by rfl

section BothDefs

variable [DecidableEq ι]

/-- Price-dependent externality matrix `Q(p) = M_norm(p) (I - S(p))⁻¹ M_norm(p)ᵀ`. -/
noncomputable def nlExternalityMatrix (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  externalityMatrix (nlJacobian F p)

theorem nlExternalityMatrix_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlExternalityMatrix F p = externalityMatrix (nlJacobian F p) := by rfl

/-- Price-dependent spectral interaction parameter `μ_spectral(p) = ‖M_norm(p)‖_2`. -/
noncomputable def nlSpectralInteractionParam (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) : ℝ :=
  spectralInteractionParam (nlJacobian F p)

theorem nlSpectralInteractionParam_def (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) :
    nlSpectralInteractionParam F p = spectralInteractionParam (nlJacobian F p) := by rfl

/-- Tangent remainder revenue term `E_x(p) = ∑_i p_i (F_i(p) - F_i(x) - ∇F_i(x)ᵀ (p - x))`. -/
noncomputable def nlTangentRemainder (F : ι → (ι → ℝ) → ℝ) (x p : ι → ℝ) : ℝ :=
  ∑ i, p i * (F i p - F i x - ∑ j, nlJacobian F x i j * (p j - x j))

theorem nlTangentRemainder_def (F : ι → (ι → ℝ) → ℝ) (x p : ι → ℝ) :
    nlTangentRemainder F x p =
      ∑ i, p i * (F i p - F i x - ∑ j, nlJacobian F x i j * (p j - x j)) := by rfl

/-- Exact algebraic revenue-difference identity around any price vector `x` (without assuming
joint demand concavity). -/
theorem nlRevenue_sub_eq (F : ι → (ι → ℝ) → ℝ) (x p : ι → ℝ) :
    nlRevenue F p - nlRevenue F x =
      nlMarginalRevenue F x ⬝ᵥ (p - x) + ((nlOffDiag F x)ᵀ *ᵥ x) ⬝ᵥ (p - x) -
        (p - x) ⬝ᵥ (nlPosH F x *ᵥ (p - x)) + nlTangentRemainder F x p := by
  have hH : -((p - x) ⬝ᵥ (nlPosH F x *ᵥ (p - x))) =
      (p - x) ⬝ᵥ (nlJacobian F x *ᵥ (p - x)) := by
    rw [nlPosH_def, demandPosH_def, Matrix.neg_mulVec, dotProduct_neg, neg_neg,
      dotProduct_symmPart_mulVec]
  have hC : ((nlOffDiag F x)ᵀ *ᵥ x) ⬝ᵥ (p - x) =
      x ⬝ᵥ (nlJacobian F x *ᵥ (p - x)) + ∑ i, x i * (-nlJacobian F x i i * (p i - x i)) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      nlOffDiag_def, offDiagPart_def, Matrix.add_mulVec, dotProduct_add, ownPriceDiag_def]
    simp only [dotProduct, Matrix.mulVec_diagonal]; rfl
  rw [sub_eq_add_neg _ ((p - x) ⬝ᵥ (nlPosH F x *ᵥ (p - x))), hH, hC,
    nlRevenue_def, nlRevenue_def, nlTangentRemainder_def]
  simp only [dotProduct, Matrix.mulVec, nlMarginalRevenue_def, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end BothDefs

end FintypeDefs

end NonlinearModelDefs

end Papers.arxiv_2601_18117
