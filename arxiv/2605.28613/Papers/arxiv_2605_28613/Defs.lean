module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613
   (v2), https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

/-!
# Core Definitions for Perturbed Deep Matrix Factorization (`arXiv:2605.28613v2`)

Defines the canonical spectral decompositions, best rank-`L` truncations, nuclear-to-spectral
effective rank `r(W) = ‖W‖_* / ‖W‖`, deep matrix factorization (DMF) gradient descent dynamics,
scalar eigenvalue recurrence `d(k)`, and low-rank interval thresholds `T₀`, `T₁`, `T₂^{Id}`,
`T_N^+`, `T_N^{Id}` from Wang and Chou (2026), *Stability of Low-Rank Implicit Regularization
in Perturbed Deep Matrix Factorization* (`arXiv:2605.28613v2`, `main_ACHA.tex`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2605_28613

/-! ### 1. Matrix Products, DMF Loss, and Gradient Descent Dynamics -/

/-- Ordered matrix product `W (N - 1) * ... * W 0` of `N` square matrices in `ℝ^{n × n}`. -/
def matrixProd {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  match N with
  | 0 => 1
  | N + 1 => W ⟨N, Nat.lt_succ_self N⟩ * matrixProd (fun j : Fin N ↦ W j.castSucc)

/-- Prefix matrix product `W (j - 1) * ... * W 0` for `j ≤ N`. -/
def prefixProd {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | j + 1 =>
      if hj : j < N then W ⟨j, hj⟩ * prefixProd W j else prefixProd W j

/-- Auxiliary backward product `W (k - 1) * ... * W (j + 1)` for `suffixProd`. -/
def suffixProdGo {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 =>
      if h : j < k ∧ k < N then W ⟨k, h.2⟩ * suffixProdGo W j k else suffixProdGo W j k

/-- Suffix matrix product `W (N - 1) * ... * W (j + 1)` for `j < N`. -/
def suffixProd {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  suffixProdGo W j N

/-- Deep matrix factorization Frobenius objective `(1 / 2) * ‖W_{N-1} ⋯ W_0 - Target‖_F^2`. -/
def dmfLoss {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Target : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖matrixProd W - Target‖ ^ 2

/-- Gradient of `dmfLoss` with respect to the `j`-th factor matrix `W j`. -/
def dmfGrad {N n : ℕ} (Target : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : Fin N) : Matrix (Fin n) (Fin n) ℝ :=
  (suffixProd W j.1)ᵀ * (matrixProd W - Target) * (prefixProd W j.1)ᵀ

/-- Identical-initialization gradient descent trajectory `W_j(k)` (`W_j(0) = α I_n`) for DMF. -/
def dmfTraj (N n : ℕ) (α η : ℝ) (Target : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Fin N → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => α • (1 : Matrix (Fin n) (Fin n) ℝ)
  | k + 1, j => dmfTraj N n α η Target k j - η • dmfGrad Target (dmfTraj N n α η Target k) j

/-- Product matrix trajectory `W(k) = W_{N-1}(k) ⋯ W_0(k)` along DMF gradient descent. -/
def dmfProdTraj (N n : ℕ) (α η : ℝ) (Target : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  matrixProd (dmfTraj N n α η Target k)

/-! ### 2. Spectral Truncations, Positive Part, and Nuclear Effective Rank -/

/-- Canonical decreasingly sorted eigenvalues `(λ_0 ≥ ⋯ ≥ λ_{n-1})` of a symmetric real matrix
`A : Matrix (Fin n) (Fin n) ℝ`. -/
def sortedEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : Fin n → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin

/-- Canonical orthonormal eigenbasis of `EuclideanSpace ℝ (Fin n)` ordered compatibly with
`sortedEig hA`. -/
def sortedEigBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace_fin

/-- Orthogonal eigenmatrix `V` of a symmetric real matrix `A` whose columns are
`sortedEigBasis hA` (in decreasing eigenvalue order `sortedEig hA`). -/
def eigMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (sortedEigBasis hA)

/-- Positive spectral part `W^+ = V diag((λ_i)_+) Vᵀ` of a symmetric real matrix `W`. -/
def posPart {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  eigMatrix hW * Matrix.diagonal (fun i : Fin n ↦ max (sortedEig hW i) 0) * (eigMatrix hW)ᵀ

/-- Spectral rank-`L` truncation `W_L = V diag(λ_0, ..., λ_{L-1}, 0, ..., 0) Vᵀ` of a symmetric
real matrix `W` (keeping the `L` largest eigenvalues). -/
def rankLTrunc {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) (L : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  eigMatrix hW *
    Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < L then sortedEig hW i else 0) *
    (eigMatrix hW)ᵀ

/-- Nuclear-to-spectral effective rank `r(W) = ‖W‖_* / ‖W‖` (`eq:effective-rank`). -/
def nuclearEffectiveRank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
    W.toEuclideanLin / Matrix.spectralNorm W

/-- Minimum pairwise eigenvalue separation `δ_s = inf_{i ≠ j} |λ_i - λ_j|`. -/
def spectralGap {n : ℕ} (lams : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (i j : Fin n), i ≠ j ∧ r = |lams i - lams j|}

/-! ### 3. Scalar Eigenvalue Recurrence and Iteration Thresholds -/

/-- One-dimensional DMF scalar recurrence `d(k+1) = d(k) - η d(k)^{N-1}(d(k)^N - μ)` with
`d(0) = α` (`main_ACHA.tex`, `eq:dp-diag-evol`). -/
def scalarRec (N : ℕ) (α η μ : ℝ) : ℕ → ℝ
  | 0 => α
  | k + 1 =>
      let d := scalarRec N α η μ k
      d - η * d ^ (N - 1) * (d ^ N - μ)

/-- Inflection ratio `c_N = (N - 1) / (2N - 1)`. -/
def cConst (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) / (2 * (N : ℝ) - 1)

/-- Boundary constant `b_N = |ln(1 / (2 c_N) - c_N^{1/N})|`
(`main_ACHA.tex`, `thm:iter-complexity`). -/
def bConst (N : ℕ) : ℝ :=
  |Real.log (1 / (2 * cConst N) - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|

/-- Constant `K_ε = ln(8 / ε) - |ln(1 - √(1/3))|` (`main_ACHA.tex`, `eq:K`). -/
def kEps (ε : ℝ) : ℝ :=
  Real.log (8 / ε) - |Real.log (1 - Real.sqrt (1 / 3))|

/-- Explicit `N = 2` convergence time `T_2^{Id}(λ, ε, α, η)` (`main_ACHA.tex`, `eq:T2Id`). -/
def t2Id (lam eps α η : ℝ) : ℝ :=
  1 / (2 * η * lam) * (Real.log (lam / α ^ 2 - 1) - Real.log 2) +
    (⌈Real.sqrt (lam / 3) * (1 / α)⌉ : ℝ) +
    (Real.log (Real.sqrt lam / eps) - |Real.log (1 - Real.sqrt (1 / 3))|) /
      |Real.log (1 - 2 * η * lam / 3)|

/-- Upper endpoint `T_1(λ_{L+1}, ε', α, η)` of the `N = 2` low-rank interval
(`main_ACHA.tex`, `eq:T1`). -/
def t1Threshold (lamNext eps' α η : ℝ) : ℝ :=
  1 / (2 * η * lamNext) * (Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / eps' - 1))

/-- Lower endpoint `T_0({λ_ℓ}_{ℓ=1}^L, ε, α, η)` of the `N = 2` low-rank interval
(`main_ACHA.tex`, `eq:T0`). -/
def t0Threshold {L : ℕ} (hL : 0 < L) (lams : Fin L → ℝ) (ε α η : ℝ) : ℝ :=
  max (t2Id (lams ⟨0, hL⟩) (lams ⟨0, hL⟩ / 2) α η)
    (Finset.sup' Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩
      fun l : Fin L ↦ t2Id (lams l) (Real.sqrt (lams l) / 8 * ε) α η)

/-- Continuous gradient-flow transition integral `T_N^+(μ, y, α)` (Chou et al. 2024). -/
def tNPlus (N : ℕ) (μ y α : ℝ) : ℝ :=
  ∫ x in α..y, 1 / (x ^ (N - 1) * (μ - x ^ N))

/-- General-depth `N ≥ 2` convergence time `T_N^{Id}(μ, ε, α, η)` (Chou et al. 2024). -/
def tNId (N : ℕ) (μ eps α η : ℝ) : ℝ :=
  if α ^ N < μ then
    (if α ^ N < cConst N * μ then
      (1 / η) * tNPlus N μ ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) α +
        (⌈((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) - α) /
          (η * α ^ (N - 1) * (1 - cConst N) * μ)⌉ : ℝ)
    else 0) +
      (Real.log (μ ^ ((1 : ℝ) / (N : ℝ)) / eps) -
        |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|) /
        |Real.log (1 - η * (N : ℝ) * cConst N * μ ^ (2 - 2 / (N : ℝ)))|
  else if 0 < μ then
    Real.log (α / eps) / |Real.log (1 - η * (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)))| + 1
  else
    (⌈1 / ((2 * (N : ℝ) - 2) * η * eps ^ (2 * N - 2))⌉ : ℝ) + 1

/-- General-`N` upper endpoint `T_1(λ_{L+1}, ε', α, η)` of the low-rank interval
`(1 / η) T_N^+(λ_{L+1}, (ε' λ_{L+1})^{1/N}, α)` (equals `t1Threshold` when `N = 2`). -/
def t1ThresholdN (N : ℕ) (lamNext eps' α η : ℝ) : ℝ :=
  (1 / η) * tNPlus N lamNext ((eps' * lamNext) ^ ((1 : ℝ) / (N : ℝ))) α

/-- General-`N` lower endpoint `T_0({λ_ℓ}_{ℓ=1}^L, ε, α, η)` of the low-rank interval
(`main_ACHA.tex`, `prop:EffectiveRankDiscretePSD`). -/
def t0ThresholdN (N : ℕ) {L : ℕ} (hL : 0 < L) (lams : Fin L → ℝ) (ε α η : ℝ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    fun l : Fin L ↦ tNId N (lams l) ((lams l) ^ ((1 : ℝ) / (N : ℝ)) / (4 * (N : ℝ)) * ε) α η

/-- Minimal iteration index `min {k : |d(k) - target| ≤ tol}` (with `sInf ∅ = 0` when empty). -/
def minHitTime (d : ℕ → ℝ) (target tol : ℝ) : ℕ :=
  sInf {k : ℕ | |d k - target| ≤ tol}

/-! ### 4. Section 3 Auxiliary Functions and Thresholds -/

/-- `T(x) = T_2^{Id}(x, (√x / 8) ε, α, η)` (`main_ACHA.tex`, `eq: Tx`). -/
def tFun (ε α η x : ℝ) : ℝ :=
  t2Id x (Real.sqrt x / 8 * ε) α η

/-- Smooth decay component `A(x) = (1 / (2 η x))(ln(x / α^2 - 1) - ln 2)` (`eq:Tx-deco-2`). -/
def aFun (α η x : ℝ) : ℝ :=
  1 / (2 * η * x) * (Real.log (x / α ^ 2 - 1) - Real.log 2)

/-- Step-jump component `B(x) = ⌈√(x / 3) / α⌉` (`main_ACHA.tex`, `eq:Tx-deco-2`). -/
def bFun (α x : ℝ) : ℝ :=
  (⌈Real.sqrt (x / 3) * (1 / α)⌉ : ℝ)

/-- Smooth decay component `C(x) = K_ε / |ln(1 - (2/3) η x)|` (`main_ACHA.tex`, `eq:Tx-deco-2`). -/
def cFun (ε η x : ℝ) : ℝ :=
  kEps ε / |Real.log (1 - 2 / 3 * η * x)|

/-- Derivative numerator `φ(t) = ln(t / 2) - 1 / t - 1` (`main_ACHA.tex`, `lemma:t_root`). -/
def phiFun (t : ℝ) : ℝ :=
  Real.log (t / 2) - 1 / t - 1

/-- Lower bound `κ(x₁, x₂)` on `-(A'(x) + C'(x))` over `[x₁, x₂]` (`eq:A+C_max`). -/
def kappaBound (ε η x₁ x₂ : ℝ) : ℝ :=
  2 * η * kEps ε / (3 * (1 - 2 / 3 * η * x₁) * (Real.log (1 - 2 / 3 * η * x₂)) ^ 2)

/-- Initialization scale threshold `α*` (`main_ACHA.tex`, `eq:alpha-bound`). -/
def alphaStar (lamL lamNext ε ε' : ℝ) : ℝ :=
  Real.exp (1 / (2 * (lamL - lamNext)) *
    (lamL * Real.log (ε' * lamNext) - lamNext * (Real.log lamL - Real.log 2 - 3 * kEps ε)))

/-- Step-size threshold `η*` (`main_ACHA.tex`, `eq:eta-bound`). -/
def etaStar (lamL lamNext ε ε' α : ℝ) : ℝ :=
  ((1 / lamNext) * (Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / ε' - 1)) -
    (1 / lamL) * (Real.log (lamL / α ^ 2 - 1) - Real.log 2 - 3 * kEps ε)) /
    (2 * (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ))

/-- `H(λ) = ln(λ / α^2 - 1)` (`main_ACHA.tex`, `eq:B-C`). -/
def hFun (α lam : ℝ) : ℝ :=
  Real.log (lam / α ^ 2 - 1)

/-! ### 5. Equation Lemmas -/

@[simp] theorem matrixProd_zero {n : ℕ} (W : Fin 0 → Matrix (Fin n) (Fin n) ℝ) :
    matrixProd W = 1 := rfl

@[simp] theorem matrixProd_succ {N n : ℕ} (W : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ) :
    matrixProd W = W ⟨N, Nat.lt_succ_self N⟩ * matrixProd (fun j : Fin N ↦ W j.castSucc) := rfl

@[simp] theorem prefixProd_zero {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    prefixProd W 0 = 1 := rfl

@[simp] theorem prefixProd_succ {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    prefixProd W (j + 1) =
      if hj : j < N then W ⟨j, hj⟩ * prefixProd W j else prefixProd W j := rfl

@[simp] theorem suffixProdGo_zero {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    suffixProdGo W j 0 = 1 := rfl

@[simp] theorem suffixProdGo_succ {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) :
    suffixProdGo W j (k + 1) =
      if h : j < k ∧ k < N then W ⟨k, h.2⟩ * suffixProdGo W j k else suffixProdGo W j k := rfl

theorem suffixProd_def {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    suffixProd W j = suffixProdGo W j N := rfl

theorem dmfLoss_def {N n : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Target : Matrix (Fin n) (Fin n) ℝ) :
    dmfLoss W Target = (1 / 2 : ℝ) * ‖matrixProd W - Target‖ ^ 2 := rfl

theorem dmfGrad_def {N n : ℕ} (Target : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : Fin N) :
    dmfGrad Target W j =
      (suffixProd W j.1)ᵀ * (matrixProd W - Target) * (prefixProd W j.1)ᵀ := rfl

@[simp] theorem dmfTraj_zero (N n : ℕ) (α η : ℝ) (Target : Matrix (Fin n) (Fin n) ℝ) (j : Fin N) :
    dmfTraj N n α η Target 0 j = α • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

@[simp] theorem dmfTraj_succ (N n : ℕ) (α η : ℝ) (Target : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (j : Fin N) :
    dmfTraj N n α η Target (k + 1) j =
      dmfTraj N n α η Target k j - η • dmfGrad Target (dmfTraj N n α η Target k) j := rfl

theorem dmfProdTraj_def (N n : ℕ) (α η : ℝ) (Target : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    dmfProdTraj N n α η Target k = matrixProd (dmfTraj N n α η Target k) := rfl

theorem sortedEig_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    sortedEig hA =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin :=
  rfl

theorem sortedEigBasis_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    sortedEigBasis hA =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
        finrank_euclideanSpace_fin :=
  rfl

theorem eigMatrix_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    eigMatrix hA = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (sortedEigBasis hA) :=
  rfl

theorem posPart_def {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    posPart hW =
      eigMatrix hW * Matrix.diagonal (fun i : Fin n ↦ max (sortedEig hW i) 0) *
        (eigMatrix hW)ᵀ := rfl

theorem rankLTrunc_def {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) (L : ℕ) :
    rankLTrunc hW L =
      eigMatrix hW *
        Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < L then sortedEig hW i else 0) *
        (eigMatrix hW)ᵀ := rfl

theorem nuclearEffectiveRank_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) :
    nuclearEffectiveRank W =
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
        W.toEuclideanLin / Matrix.spectralNorm W := rfl

theorem spectralGap_def {n : ℕ} (lams : Fin n → ℝ) :
    spectralGap lams = sInf {r : ℝ | ∃ (i j : Fin n), i ≠ j ∧ r = |lams i - lams j|} := rfl

@[simp] theorem scalarRec_zero (N : ℕ) (α η μ : ℝ) : scalarRec N α η μ 0 = α := rfl

@[simp] theorem scalarRec_succ (N : ℕ) (α η μ : ℝ) (k : ℕ) :
    scalarRec N α η μ (k + 1) =
      scalarRec N α η μ k - η * scalarRec N α η μ k ^ (N - 1) * (scalarRec N α η μ k ^ N - μ) :=
  rfl

theorem cConst_def (N : ℕ) : cConst N = ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) := rfl

theorem bConst_def (N : ℕ) :
    bConst N = |Real.log (1 / (2 * cConst N) - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))| := rfl

theorem kEps_def (ε : ℝ) :
    kEps ε = Real.log (8 / ε) - |Real.log (1 - Real.sqrt (1 / 3))| := rfl

theorem t2Id_def (lam eps α η : ℝ) :
    t2Id lam eps α η =
      1 / (2 * η * lam) * (Real.log (lam / α ^ 2 - 1) - Real.log 2) +
        (⌈Real.sqrt (lam / 3) * (1 / α)⌉ : ℝ) +
        (Real.log (Real.sqrt lam / eps) - |Real.log (1 - Real.sqrt (1 / 3))|) /
          |Real.log (1 - 2 * η * lam / 3)| := rfl

theorem t1Threshold_def (lamNext eps' α η : ℝ) :
    t1Threshold lamNext eps' α η =
      1 / (2 * η * lamNext) * (Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / eps' - 1)) := rfl

theorem t0Threshold_def {L : ℕ} (hL : 0 < L) (lams : Fin L → ℝ) (ε α η : ℝ) :
    t0Threshold hL lams ε α η =
      max (t2Id (lams ⟨0, hL⟩) (lams ⟨0, hL⟩ / 2) α η)
        (Finset.sup' Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩
          fun l : Fin L ↦ t2Id (lams l) (Real.sqrt (lams l) / 8 * ε) α η) := rfl

theorem tNPlus_def (N : ℕ) (μ y α : ℝ) :
    tNPlus N μ y α = ∫ x in α..y, 1 / (x ^ (N - 1) * (μ - x ^ N)) := rfl

theorem tNId_def (N : ℕ) (μ eps α η : ℝ) :
    tNId N μ eps α η =
      if α ^ N < μ then
        (if α ^ N < cConst N * μ then
          (1 / η) * tNPlus N μ ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) α +
            (⌈((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) - α) /
              (η * α ^ (N - 1) * (1 - cConst N) * μ)⌉ : ℝ)
        else 0) +
          (Real.log (μ ^ ((1 : ℝ) / (N : ℝ)) / eps) -
            |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|) /
            |Real.log (1 - η * (N : ℝ) * cConst N * μ ^ (2 - 2 / (N : ℝ)))|
      else if 0 < μ then
        Real.log (α / eps) / |Real.log (1 - η * (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)))| + 1
      else
        (⌈1 / ((2 * (N : ℝ) - 2) * η * eps ^ (2 * N - 2))⌉ : ℝ) + 1 := rfl

theorem t1ThresholdN_def (N : ℕ) (lamNext eps' α η : ℝ) :
    t1ThresholdN N lamNext eps' α η =
      (1 / η) * tNPlus N lamNext ((eps' * lamNext) ^ ((1 : ℝ) / (N : ℝ))) α := rfl

theorem t0ThresholdN_def (N : ℕ) {L : ℕ} (hL : 0 < L) (lams : Fin L → ℝ) (ε α η : ℝ) :
    t0ThresholdN N hL lams ε α η =
      Finset.sup' Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        fun l : Fin L ↦ tNId N (lams l) ((lams l) ^ ((1 : ℝ) / (N : ℝ)) / (4 * (N : ℝ)) * ε) α η :=
  rfl

theorem minHitTime_def (d : ℕ → ℝ) (target tol : ℝ) :
    minHitTime d target tol = sInf {k : ℕ | |d k - target| ≤ tol} := rfl

theorem tFun_def (ε α η x : ℝ) : tFun ε α η x = t2Id x (Real.sqrt x / 8 * ε) α η := rfl

theorem aFun_def (α η x : ℝ) :
    aFun α η x = 1 / (2 * η * x) * (Real.log (x / α ^ 2 - 1) - Real.log 2) := rfl

theorem bFun_def (α x : ℝ) : bFun α x = (⌈Real.sqrt (x / 3) * (1 / α)⌉ : ℝ) := rfl

theorem cFun_def (ε η x : ℝ) : cFun ε η x = kEps ε / |Real.log (1 - 2 / 3 * η * x)| := rfl

theorem phiFun_def (t : ℝ) : phiFun t = Real.log (t / 2) - 1 / t - 1 := rfl

theorem kappaBound_def (ε η x₁ x₂ : ℝ) :
    kappaBound ε η x₁ x₂ =
      2 * η * kEps ε / (3 * (1 - 2 / 3 * η * x₁) * (Real.log (1 - 2 / 3 * η * x₂)) ^ 2) := rfl

theorem alphaStar_def (lamL lamNext ε ε' : ℝ) :
    alphaStar lamL lamNext ε ε' =
      Real.exp (1 / (2 * (lamL - lamNext)) *
        (lamL * Real.log (ε' * lamNext) - lamNext * (Real.log lamL - Real.log 2 - 3 * kEps ε))) :=
  rfl

theorem etaStar_def (lamL lamNext ε ε' α : ℝ) :
    etaStar lamL lamNext ε ε' α =
      ((1 / lamNext) * (Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / ε' - 1)) -
        (1 / lamL) * (Real.log (lamL / α ^ 2 - 1) - Real.log 2 - 3 * kEps ε)) /
        (2 * (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ)) := rfl

theorem hFun_def (α lam : ℝ) : hFun α lam = Real.log (lam / α ^ 2 - 1) := rfl

end Papers.arxiv_2605_28613
