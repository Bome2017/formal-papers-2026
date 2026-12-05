module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Convergence Rate
   Analysis of SOAP with Arbitrary Orthogonal Projection Matrices", arXiv:2604.21616,
   https://arxiv.org/abs/2604.21616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Definitions for SOAP and Generalized SOAP

Elementwise matrix operations, ambiguity-free Frobenius and spectral operator norm wrappers,
Frobenius smoothness, and recursive state trajectories for Algorithm 1 (SOAP) and Algorithm 2
(Generalized SOAP).

## Main declarations

- **Elementwise matrix operations**: `Papers.arxiv_2604_21616.entryDiv`,
  `Papers.arxiv_2604_21616.entrySq`, `Papers.arxiv_2604_21616.entrySqrt`,
  `Papers.arxiv_2604_21616.entryFourthRoot`, `Papers.arxiv_2604_21616.entryAddConst`.
- **Norms, inner product, and smoothness**: `Papers.arxiv_2604_21616.frobeniusNorm`,
  `Papers.arxiv_2604_21616.opNorm`, `Papers.arxiv_2604_21616.frobeniusInner`,
  `Papers.arxiv_2604_21616.IsFrobeniusSmooth`.
- **Generalized SOAP (Algorithm 2)**: `Papers.arxiv_2604_21616.GSOAP`,
  `Papers.arxiv_2604_21616.gsoapX`, `Papers.arxiv_2604_21616.gsoapM`,
  `Papers.arxiv_2604_21616.gsoapV`, `Papers.arxiv_2604_21616.gsoapG`,
  `Papers.arxiv_2604_21616.gsoapGProj`, `Papers.arxiv_2604_21616.gsoapMProj`,
  `Papers.arxiv_2604_21616.gsoapTildeV`.
- **SOAP (Algorithm 1)**: `Papers.arxiv_2604_21616.SOAP`,
  `Papers.arxiv_2604_21616.SOAP.toGSOAP`,
  `Papers.arxiv_2604_21616.soapL`, `Papers.arxiv_2604_21616.soapR`,
  `Papers.arxiv_2604_21616.soapP`, `Papers.arxiv_2604_21616.soapQ`,
  `Papers.arxiv_2604_21616.soapX`, `Papers.arxiv_2604_21616.soapM`,
  `Papers.arxiv_2604_21616.soapV`, `Papers.arxiv_2604_21616.soapG`.

## Source correspondence

- `SOAP.tex`: Section `\label{sec:assumption}`, Algorithm
  `\label{soap}`, Algorithm `\label{gsoap}`, and equation `\label{wide-v-def}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_21616

/-! ### 1. Elementwise Matrix Operations -/

section Elementwise

variable {m n : Type*}

/-- Entrywise division of two real matrices: `(entryDiv X Y) i j = X i j / Y i j`. -/
def entryDiv (X Y : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ X i j / Y i j

/-- Definitional unfolding of `entryDiv`. -/
theorem entryDiv_def (X Y : Matrix m n ℝ) :
    entryDiv X Y = Matrix.of fun i j ↦ X i j / Y i j := rfl

@[simp, grind =]
theorem entryDiv_apply (X Y : Matrix m n ℝ) (i : m) (j : n) :
    entryDiv X Y i j = X i j / Y i j := rfl

/-- Entrywise square of a real matrix: `(entrySq X) i j = (X i j) ^ 2`. -/
def entrySq (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (X i j) ^ 2

/-- Definitional unfolding of `entrySq`. -/
theorem entrySq_def (X : Matrix m n ℝ) :
    entrySq X = Matrix.of fun i j ↦ (X i j) ^ 2 := rfl

@[simp, grind =]
theorem entrySq_apply (X : Matrix m n ℝ) (i : m) (j : n) :
    entrySq X i j = (X i j) ^ 2 := rfl

/-- Entrywise square root of a real matrix: `(entrySqrt X) i j = Real.sqrt (X i j)`. -/
def entrySqrt (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (X i j)

/-- Definitional unfolding of `entrySqrt`. -/
theorem entrySqrt_def (X : Matrix m n ℝ) :
    entrySqrt X = Matrix.of fun i j ↦ Real.sqrt (X i j) := rfl

@[simp, grind =]
theorem entrySqrt_apply (X : Matrix m n ℝ) (i : m) (j : n) :
    entrySqrt X i j = Real.sqrt (X i j) := rfl

/-- Entrywise fourth root of a real matrix:
`(entryFourthRoot X) i j = Real.sqrt (Real.sqrt (X i j))`. -/
def entryFourthRoot (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (Real.sqrt (X i j))

/-- Definitional unfolding of `entryFourthRoot`. -/
theorem entryFourthRoot_def (X : Matrix m n ℝ) :
    entryFourthRoot X = Matrix.of fun i j ↦ Real.sqrt (Real.sqrt (X i j)) := rfl

@[simp, grind =]
theorem entryFourthRoot_apply (X : Matrix m n ℝ) (i : m) (j : n) :
    entryFourthRoot X i j = Real.sqrt (Real.sqrt (X i j)) := rfl

/-- Entrywise addition of a scalar constant to a real matrix:
`(entryAddConst X c) i j = X i j + c`. -/
def entryAddConst (X : Matrix m n ℝ) (c : ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ X i j + c

/-- Definitional unfolding of `entryAddConst`. -/
theorem entryAddConst_def (X : Matrix m n ℝ) (c : ℝ) :
    entryAddConst X c = Matrix.of fun i j ↦ X i j + c := rfl

@[simp, grind =]
theorem entryAddConst_apply (X : Matrix m n ℝ) (c : ℝ) (i : m) (j : n) :
    entryAddConst X c i j = X i j + c := rfl

end Elementwise

/-! ### 2. Ambiguity-Free Matrix Norms, Inner Product, and Smoothness -/

section NormsAndSmoothness

open scoped Matrix InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Frobenius norm of a real matrix, fixing `Matrix.frobeniusSeminormedAddCommGroup` without
scoped instance ambiguity. -/
def frobeniusNorm (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A

/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def (A : Matrix m n ℝ) :
    frobeniusNorm A =
      @Norm.norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := rfl

open scoped Matrix.Norms.Frobenius in
@[simp]
theorem frobeniusNorm_eq_norm (A : Matrix m n ℝ) : frobeniusNorm A = ‖A‖ := rfl

/-- Spectral (`L^2` operator) norm of a real matrix, fixing
`Matrix.instL2OpNormedAddCommGroup` without scoped instance ambiguity. -/
def opNorm [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Definitional unfolding of `opNorm`. -/
theorem opNorm_def [DecidableEq n] (A : Matrix m n ℝ) :
    opNorm A = @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := rfl

open scoped Matrix.Norms.L2Operator in
@[simp]
theorem opNorm_eq_norm [DecidableEq n] (A : Matrix m n ℝ) : opNorm A = ‖A‖ := rfl

/-- Real Frobenius inner product `⟪A, B⟫_F = ∑ i, ∑ j, A i j * B i j`. -/
def frobeniusInner (A B : Matrix m n ℝ) : ℝ :=
  @Inner.inner ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toInner A B

/-- Definitional unfolding of `frobeniusInner`. -/
theorem frobeniusInner_def (A B : Matrix m n ℝ) :
    frobeniusInner A B =
      @Inner.inner ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toInner A B := rfl

open scoped Matrix.Norms.Frobenius in
@[simp]
theorem frobeniusInner_eq_inner (A B : Matrix m n ℝ) :
    frobeniusInner A B = ⟪A, B⟫_ℝ := rfl

section SmoothnessDef

open scoped Matrix.Norms.Frobenius

/-- `L`-smoothness of `f : Matrix m n ℝ → ℝ` with gradient `gradF` with respect to the
Frobenius inner product and Frobenius norm. -/
def IsFrobeniusSmooth (L : ℝ) (f : Matrix m n ℝ → ℝ)
    (gradF : Matrix m n ℝ → Matrix m n ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L f gradF

/-- Definitional unfolding of `IsFrobeniusSmooth`. -/
theorem isFrobeniusSmooth_def (L : ℝ) (f : Matrix m n ℝ → ℝ)
    (gradF : Matrix m n ℝ → Matrix m n ℝ) :
    IsFrobeniusSmooth L f gradF = TauCeti.HasLipschitzGrad L f gradF := rfl

@[simp, grind =]
theorem isFrobeniusSmooth_iff {L : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} :
    IsFrobeniusSmooth L f gradF ↔ TauCeti.HasLipschitzGrad L f gradF := Iff.rfl

end SmoothnessDef

end NormsAndSmoothness

end Papers.arxiv_2604_21616

end

end

public section

noncomputable section

namespace Papers.arxiv_2604_21616

/-! ### 3. Generalized SOAP (Algorithm 2) -/

section GeneralizedSOAP

open scoped Matrix

/-- Hyperparameters `(η, θ, β, ε)` of Generalized SOAP. -/
@[ext]
structure GSOAP where
  /-- Step size `η`. -/
  eta : ℝ
  /-- First-moment decay parameter `θ`. -/
  theta : ℝ
  /-- Second-moment decay parameter `β`. -/
  beta : ℝ
  /-- Denominator stabilization offset `ε`. -/
  eps : ℝ

private def gsoapTriple {m n : ℕ} {Ω : Type*} (cfg : GSOAP)
    (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ) :
    ℕ → Ω → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ
  | 0, _ => (X₁, 0, 0)
  | k + 1, ω =>
    let st := gsoapTriple cfg X₁ gradOracle P Q k ω
    let Xk := st.1
    let Mk := st.2.1
    let Vk := st.2.2
    let Pk : Matrix (Fin m) (Fin m) ℝ := (P k ω : Matrix (Fin m) (Fin m) ℝ)
    let Qk : Matrix (Fin n) (Fin n) ℝ := (Q k ω : Matrix (Fin n) (Fin n) ℝ)
    let Gk1 := gradOracle (k + 1) Xk ω
    let Mk1 := cfg.theta • Mk + (1 - cfg.theta) • Gk1
    let Gproj := Pkᵀ * Gk1 * Qk
    let Mproj := Pkᵀ * Mk1 * Qk
    let Vk1 := cfg.beta • Vk + (1 - cfg.beta) • entrySq Gproj
    let Xk1 := Xk - cfg.eta • (Pk * entryDiv Mproj (entrySqrt (entryAddConst Vk1 cfg.eps)) * Qkᵀ)
    (Xk1, Mk1, Vk1)

private lemma gsoapTriple_congr {m n : ℕ} {Ω : Type*} (cfg : GSOAP)
    (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {gradOracle gradOracle' : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {P P' : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q Q' : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {K s : ℕ} (hs : s ≤ K)
    (hP : ∀ r < K, P' r = P r) (hQ : ∀ r < K, Q' r = Q r)
    (hGrad : ∀ r, 1 ≤ r → r ≤ K → gradOracle' r = gradOracle r) (ω : Ω) :
    gsoapTriple cfg X₁ gradOracle' P' Q' s ω = gsoapTriple cfg X₁ gradOracle P Q s ω := by
  induction s with
  | zero => rfl
  | succ r ih =>
    have ihr := ih (Nat.le_of_succ_le hs)
    simp only [gsoapTriple, ihr, hP r hs, hQ r hs, hGrad (r + 1) (Nat.succ_pos r) hs]

variable {m n : ℕ} {Ω : Type*} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
  (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
  (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
  (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)

/-- Primal matrix iterate `X_k` (`k ≥ 1`, with `X_1 = X₁` and `X_0 = X₁`) of Generalized SOAP. -/
def gsoapX (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  match k with
  | 0 => X₁
  | s + 1 => (gsoapTriple cfg X₁ gradOracle P Q s ω).1

/-- Primal first-moment matrix iterate `M_k` (`M_0 = 0`) of Generalized SOAP. -/
def gsoapM (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  (gsoapTriple cfg X₁ gradOracle P Q k ω).2.1

/-- Projected second-moment accumulator `V_k` (`V_0 = 0`) of Generalized SOAP. -/
def gsoapV (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  (gsoapTriple cfg X₁ gradOracle P Q k ω).2.2

/-- Stochastic gradient evaluation `G_k = GradOracle_k(X_k)` (`k ≥ 1`) of Generalized SOAP. -/
def gsoapG (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  gradOracle k (gsoapX cfg X₁ gradOracle P Q k ω) ω

/-- Projected stochastic gradient `G'_k = P_{k-1}ᵀ G_k Q_{k-1}` (`k ≥ 1`) of Generalized SOAP. -/
def gsoapGProj (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gsoapG cfg X₁ gradOracle P Q k ω *
    (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)

/-- Projected first moment `M'_k = P_{k-1}ᵀ M_k Q_{k-1}` (`k ≥ 1`) of Generalized SOAP. -/
def gsoapMProj (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gsoapM cfg X₁ gradOracle P Q k ω *
    (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)

/-- Conditional second-moment majorant `Ṽ_k` (`k ≥ 1`):
`Ṽ_k = β V_{k-1} + (1 - β) ((P_{k-1}ᵀ ∇f(X_k) Q_{k-1})² + σ_{op}²)`. -/
def gsoapTildeV (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  cfg.beta • gsoapV cfg X₁ gradOracle P Q (k - 1) ω +
    (1 - cfg.beta) • entryAddConst (entrySq
      ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))) (σ_op ^ 2)

@[simp]
theorem gsoapX_zero (ω : Ω) : gsoapX cfg X₁ gradOracle P Q 0 ω = X₁ := by rfl

@[simp]
theorem gsoapX_one (ω : Ω) : gsoapX cfg X₁ gradOracle P Q 1 ω = X₁ := by rfl

@[simp]
theorem gsoapM_zero (ω : Ω) : gsoapM cfg X₁ gradOracle P Q 0 ω = 0 := by rfl

@[simp]
theorem gsoapV_zero (ω : Ω) : gsoapV cfg X₁ gradOracle P Q 0 ω = 0 := by rfl

/-- Step recurrence for `gsoapM` at index `k ≥ 1`:
`M_k = θ M_{k-1} + (1 - θ) G_k`. -/
theorem gsoapM_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    gsoapM cfg X₁ gradOracle P Q k ω =
      cfg.theta • gsoapM cfg X₁ gradOracle P Q (k - 1) ω +
        (1 - cfg.theta) • gsoapG cfg X₁ gradOracle P Q k ω := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step recurrence for `gsoapV` at index `k ≥ 1`:
`V_k = β V_{k-1} + (1 - β) (G'_k)²`. -/
theorem gsoapV_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    gsoapV cfg X₁ gradOracle P Q k ω =
      cfg.beta • gsoapV cfg X₁ gradOracle P Q (k - 1) ω +
        (1 - cfg.beta) • entrySq (gsoapGProj cfg X₁ gradOracle P Q k ω) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step recurrence for `gsoapX` at index `k ≥ 1`:
`X_{k+1} = X_k - η P_{k-1} (M'_k / √(V_k + ε)) Q_{k-1}ᵀ`. -/
theorem gsoapX_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    gsoapX cfg X₁ gradOracle P Q (k + 1) ω =
      gsoapX cfg X₁ gradOracle P Q k ω -
        cfg.eta • ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ) *
          entryDiv (gsoapMProj cfg X₁ gradOracle P Q k ω)
            (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps)) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Definitional unfolding of `gsoapG`. -/
theorem gsoapG_def (k : ℕ) (ω : Ω) :
    gsoapG cfg X₁ gradOracle P Q k ω =
      gradOracle k (gsoapX cfg X₁ gradOracle P Q k ω) ω := by rfl

/-- Definitional unfolding of `gsoapGProj`. -/
theorem gsoapGProj_def (k : ℕ) (ω : Ω) :
    gsoapGProj cfg X₁ gradOracle P Q k ω =
      (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gsoapG cfg X₁ gradOracle P Q k ω *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Definitional unfolding of `gsoapMProj`. -/
theorem gsoapMProj_def (k : ℕ) (ω : Ω) :
    gsoapMProj cfg X₁ gradOracle P Q k ω =
      (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gsoapM cfg X₁ gradOracle P Q k ω *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Definitional unfolding of `gsoapTildeV`. -/
theorem gsoapTildeV_def
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) (k : ℕ) (ω : Ω) :
    gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω =
      cfg.beta • gsoapV cfg X₁ gradOracle P Q (k - 1) ω +
        (1 - cfg.beta) • entryAddConst (entrySq
          ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
            (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))) (σ_op ^ 2) := by rfl

end GeneralizedSOAP

section GeneralizedSOAPCongr

open scoped Matrix

/-- Finite-horizon congruence for `gsoapX`: `X_s` (`s ≤ K + 1`) depends only on `P_r, Q_r`
for `r < K` and `gradOracle_r` for `1 ≤ r ≤ K`. -/
theorem gsoapX_congr {m n : ℕ} {Ω : Type*} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {gradOracle gradOracle' : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {P P' : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q Q' : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {K s : ℕ} (hs : s ≤ K + 1)
    (hP : ∀ r < K, P' r = P r) (hQ : ∀ r < K, Q' r = Q r)
    (hGrad : ∀ r, 1 ≤ r → r ≤ K → gradOracle' r = gradOracle r) :
    gsoapX cfg X₁ gradOracle' P' Q' s = gsoapX cfg X₁ gradOracle P Q s := by
  ext ω
  cases s with
  | zero => rfl
  | succ r =>
    simp only [gsoapX, gsoapTriple_congr cfg X₁ (Nat.succ_le_succ_iff.mp hs) hP hQ hGrad ω]

/-- Finite-horizon congruence for `gsoapM`: `M_s` (`s ≤ K`) depends only on `P_r, Q_r`
for `r < K` and `gradOracle_r` for `1 ≤ r ≤ K`. -/
theorem gsoapM_congr {m n : ℕ} {Ω : Type*} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {gradOracle gradOracle' : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {P P' : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q Q' : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {K s : ℕ} (hs : s ≤ K)
    (hP : ∀ r < K, P' r = P r) (hQ : ∀ r < K, Q' r = Q r)
    (hGrad : ∀ r, 1 ≤ r → r ≤ K → gradOracle' r = gradOracle r) :
    gsoapM cfg X₁ gradOracle' P' Q' s = gsoapM cfg X₁ gradOracle P Q s := by
  ext ω
  simp only [gsoapM, gsoapTriple_congr cfg X₁ hs hP hQ hGrad ω]

/-- Finite-horizon congruence for `gsoapV`: `V_s` (`s ≤ K`) depends only on `P_r, Q_r`
for `r < K` and `gradOracle_r` for `1 ≤ r ≤ K`. -/
theorem gsoapV_congr {m n : ℕ} {Ω : Type*} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {gradOracle gradOracle' : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {P P' : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q Q' : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {K s : ℕ} (hs : s ≤ K)
    (hP : ∀ r < K, P' r = P r) (hQ : ∀ r < K, Q' r = Q r)
    (hGrad : ∀ r, 1 ≤ r → r ≤ K → gradOracle' r = gradOracle r) :
    gsoapV cfg X₁ gradOracle' P' Q' s = gsoapV cfg X₁ gradOracle P Q s := by
  ext ω
  simp only [gsoapV, gsoapTriple_congr cfg X₁ hs hP hQ hGrad ω]

/-- Finite-horizon congruence for `gsoapG` (`1 ≤ s ≤ K`). -/
theorem gsoapG_congr {m n : ℕ} {Ω : Type*} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {gradOracle gradOracle' : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {P P' : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q Q' : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {K s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ K)
    (hP : ∀ r < K, P' r = P r) (hQ : ∀ r < K, Q' r = Q r)
    (hGrad : ∀ r, 1 ≤ r → r ≤ K → gradOracle' r = gradOracle r) :
    gsoapG cfg X₁ gradOracle' P' Q' s = gsoapG cfg X₁ gradOracle P Q s := by
  ext ω
  simp only [gsoapG, hGrad s hs1 hs2,
    gsoapX_congr cfg X₁ (hs2.trans (Nat.le_succ K)) hP hQ hGrad]

/-- Finite-horizon congruence for `gsoapTildeV` (`1 ≤ s ≤ K`). -/
theorem gsoapTildeV_congr {m n : ℕ} {Ω : Type*} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (σ_op : ℝ)
    {gradOracle gradOracle' : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {P P' : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q Q' : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {K s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ K)
    (hP : ∀ r < K, P' r = P r) (hQ : ∀ r < K, Q' r = Q r)
    (hGrad : ∀ r, 1 ≤ r → r ≤ K → gradOracle' r = gradOracle r) :
    gsoapTildeV cfg X₁ gradOracle' P' Q' gradF σ_op s =
      gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op s := by
  ext ω
  simp only [gsoapTildeV,
    gsoapV_congr cfg X₁ (by omega : s - 1 ≤ K) hP hQ hGrad,
    hP (s - 1) (by omega), hQ (s - 1) (by omega),
    gsoapX_congr cfg X₁ (hs2.trans (Nat.le_succ K)) hP hQ hGrad]

end GeneralizedSOAPCongr

/-! ### 4. Original SOAP (Algorithm 1) -/

section OriginalSOAP

open scoped Matrix

/-- Hyperparameters `(η, θ, β, ε, T)` of SOAP. -/
@[ext]
structure SOAP where
  /-- Step size `η`. -/
  eta : ℝ
  /-- First-moment decay parameter `θ`. -/
  theta : ℝ
  /-- Second-moment decay parameter `β`. -/
  beta : ℝ
  /-- Denominator stabilization offset `ε`. -/
  eps : ℝ
  /-- Preconditioner update frequency `T`. -/
  freq : ℕ

/-- Project `SOAP` onto `GSOAP`. -/
@[expose]
def SOAP.toGSOAP (cfg : SOAP) : GSOAP :=
  ⟨cfg.eta, cfg.theta, cfg.beta, cfg.eps⟩

private def soapState {m n : ℕ} {Ω : Type*} (cfg : SOAP)
    (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (R₀ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix.orthogonalGroup (Fin m) ℝ) (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (eigL : Matrix (Fin m) (Fin m) ℝ → Matrix.orthogonalGroup (Fin m) ℝ)
    (eigR : Matrix (Fin n) (Fin n) ℝ → Matrix.orthogonalGroup (Fin n) ℝ) :
    ℕ → Ω →
      Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin m) ℝ × Matrix (Fin n) (Fin n) ℝ ×
      Matrix.orthogonalGroup (Fin m) ℝ × Matrix.orthogonalGroup (Fin n) ℝ
  | 0, _ => (X₁, 0, 0, L₀, R₀, P₀, Q₀)
  | k + 1, ω =>
    let st := soapState cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω
    let Xk := st.1
    let Mk := st.2.1
    let Vk := st.2.2.1
    let Lk := st.2.2.2.1
    let Rk := st.2.2.2.2.1
    let Pk := st.2.2.2.2.2.1
    let Qk := st.2.2.2.2.2.2
    let Pm : Matrix (Fin m) (Fin m) ℝ := (Pk : Matrix (Fin m) (Fin m) ℝ)
    let Qm : Matrix (Fin n) (Fin n) ℝ := (Qk : Matrix (Fin n) (Fin n) ℝ)
    let Gk1 := gradOracle (k + 1) Xk ω
    let Mk1 := cfg.theta • Mk + (1 - cfg.theta) • Gk1
    let Gproj := Pmᵀ * Gk1 * Qm
    let Mproj := Pmᵀ * Mk1 * Qm
    let Vk1 := cfg.beta • Vk + (1 - cfg.beta) • entrySq Gproj
    let Xk1 := Xk - cfg.eta • (Pm * entryDiv Mproj (entrySqrt (entryAddConst Vk1 cfg.eps)) * Qmᵀ)
    let Lk1 := cfg.beta • Lk + (1 - cfg.beta) • (Gk1 * Gk1ᵀ)
    let Rk1 := cfg.beta • Rk + (1 - cfg.beta) • (Gk1ᵀ * Gk1)
    let Pk1 := if (k + 1) % cfg.freq = 0 then eigL Lk1 else Pk
    let Qk1 := if (k + 1) % cfg.freq = 0 then eigR Rk1 else Qk
    (Xk1, Mk1, Vk1, Lk1, Rk1, Pk1, Qk1)

variable {m n : ℕ} {Ω : Type*} (cfg : SOAP)
  (X₁ : Matrix (Fin m) (Fin n) ℝ)
  (L₀ : Matrix (Fin m) (Fin m) ℝ) (R₀ : Matrix (Fin n) (Fin n) ℝ)
  (P₀ : Matrix.orthogonalGroup (Fin m) ℝ) (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ)
  (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
  (eigL : Matrix (Fin m) (Fin m) ℝ → Matrix.orthogonalGroup (Fin m) ℝ)
  (eigR : Matrix (Fin n) (Fin n) ℝ → Matrix.orthogonalGroup (Fin n) ℝ)

/-- Primal matrix iterate `X_k` (`k ≥ 1`) of SOAP. -/
def soapX (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  match k with
  | 0 => X₁
  | s + 1 => (soapState cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω).1

/-- First-moment iterate `M_k` of SOAP. -/
def soapM (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  (soapState cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).2.1

/-- Second-moment iterate `V_k` of SOAP. -/
def soapV (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  (soapState cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).2.2.1

/-- Left Kronecker preconditioner `L_k` of SOAP. -/
def soapL (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  (soapState cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).2.2.2.1

/-- Right Kronecker preconditioner `R_k` of SOAP. -/
def soapR (k : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  (soapState cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).2.2.2.2.1

/-- Left orthogonal projection matrix `P_k` of SOAP. -/
def soapP (k : ℕ) (ω : Ω) : Matrix.orthogonalGroup (Fin m) ℝ :=
  (soapState cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).2.2.2.2.2.1

/-- Right orthogonal projection matrix `Q_k` of SOAP. -/
def soapQ (k : ℕ) (ω : Ω) : Matrix.orthogonalGroup (Fin n) ℝ :=
  (soapState cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).2.2.2.2.2.2

/-- Stochastic gradient evaluation `G_k = GradOracle_k(X_k)` (`k ≥ 1`) of SOAP. -/
def soapG (k : ℕ) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  gradOracle k (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω) ω

/-- Definitional unfolding of `soapG`. -/
theorem soapG_def (k : ℕ) (ω : Ω) :
    soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω =
      gradOracle k (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω) ω := by rfl

@[simp]
theorem soapX_zero (ω : Ω) :
    soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 ω = X₁ := by rfl

@[simp]
theorem soapX_one (ω : Ω) :
    soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 1 ω = X₁ := by rfl

@[simp]
theorem soapM_zero (ω : Ω) :
    soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 ω = 0 := by rfl

@[simp]
theorem soapV_zero (ω : Ω) :
    soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 ω = 0 := by rfl

@[simp]
theorem soapL_zero (ω : Ω) :
    soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 ω = L₀ := by rfl

@[simp]
theorem soapR_zero (ω : Ω) :
    soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 ω = R₀ := by rfl

@[simp]
theorem soapP_zero (ω : Ω) :
    soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 ω = P₀ := by rfl

@[simp]
theorem soapQ_zero (ω : Ω) :
    soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 ω = Q₀ := by rfl

/-- Step recurrence for `soapM` at `k ≥ 1`: `M_k = θ M_{k-1} + (1 - θ) G_k`. -/
theorem soapM_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω =
      cfg.theta • soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω +
        (1 - cfg.theta) • soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step recurrence for `soapV` at `k ≥ 1`:
`V_k = β V_{k-1} + (1 - β) (P_{k-1}ᵀ G_k Q_{k-1})²`. -/
theorem soapV_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω =
      cfg.beta • soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω +
        (1 - cfg.beta) • entrySq
          ((soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω *
            (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω :
              Matrix (Fin n) (Fin n) ℝ)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step recurrence for `soapX` at `k ≥ 1`:
`X_{k+1} = X_k - η P_{k-1} ((P_{k-1}ᵀ M_k Q_{k-1}) / √(V_k + ε)) Q_{k-1}ᵀ`. -/
theorem soapX_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k + 1) ω =
      soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω -
        cfg.eta •
          ((soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω : Matrix (Fin m) (Fin m) ℝ) *
            entryDiv
              ((soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω :
                Matrix (Fin m) (Fin m) ℝ)ᵀ *
                soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω *
                (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω :
                  Matrix (Fin n) (Fin n) ℝ))
              (entrySqrt (entryAddConst
                (soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω) cfg.eps)) *
            (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω :
              Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step recurrence for `soapL` at `k ≥ 1`: `L_k = β L_{k-1} + (1 - β) G_k G_kᵀ`. -/
theorem soapL_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω =
      cfg.beta • soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω +
        (1 - cfg.beta) • (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω *
          (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω)ᵀ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step recurrence for `soapR` at `k ≥ 1`: `R_k = β R_{k-1} + (1 - β) G_kᵀ G_k`. -/
theorem soapR_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω =
      cfg.beta • soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω +
        (1 - cfg.beta) • ((soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω)ᵀ *
          soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step recurrence for `soapP` at `k ≥ 1`: updates every `cfg.freq` iterations via `eigL`. -/
theorem soapP_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω =
      if k % cfg.freq = 0 then
        eigL (soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω)
      else
        soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Step recurrence for `soapQ` at `k ≥ 1`: updates every `cfg.freq` iterations via `eigR`. -/
theorem soapQ_step {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω =
      if k % cfg.freq = 0 then
        eigR (soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω)
      else
        soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k - 1) ω := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

end OriginalSOAP

end Papers.arxiv_2604_21616

end

