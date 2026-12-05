module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Yinjun-Wang, Madeleine Udell,
   "Convex Modeling of Price Cross-Impact over Time", arXiv:2609.04712,
   https://arxiv.org/abs/2609.04712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Multi-Period Holdings and Single-Period Cross-Impact

Formalizes the multi-period trade/holdings dynamics and the single-period
cross-impact matrix construction (`\label{s-inst}`, Equation `\eqref{e-single-impact}`) from
Vincent Yinjun-Wang and Madeleine Udell, *Convex Modeling of Price Cross-Impact over Time*
(`arXiv:2609.04712`).

## Main declarations

* `holdings`: cumulative dollar holdings $\mathbf{x}_t = \mathbf{x}_{t-1} + \mathbf{u}_t$ over
  $T$ trading periods.
* `IsRoundTrip`: round-trip trade condition $\sum_{t=1}^T \mathbf{u}_t = \mathbf{0}$.
* `selfImpactCoeff` and `selfImpactMatrix`: single-contract impact coefficients
  $\gamma_{t,i} = \ell_i \sigma_{t,i} / v_{t,i}$ and diagonal self-impact matrix
  $\mathbf{\Gamma}_t = \mathrm{diag}(\gamma_{t,1}, \dots, \gamma_{t,n})$.
* `crossImpactMatrix`: single-period cross-impact matrix
  $\mathbf{\Lambda}_t = \mathbf{\Gamma}_t^{1/2} \mathbf{C}_t \mathbf{\Gamma}_t^{1/2}$.
* `crossImpactMatrix_posSemidef` and `crossImpactMatrix_diag`: positive semidefiniteness of
  $\mathbf{\Lambda}_t$ and preservation of the self-impact diagonal $\gamma_{t,i}$.
* `singlePeriodCost_nonneg` and `singlePeriodCost_convex`: nonnegativity and convexity of the
  single-period quadratic impact cost $\mathbf{u}_t^\top \mathbf{\Lambda}_t \mathbf{u}_t$.

## Source correspondence

* `Introduction.tex`, Section 3 and
  Section 3.1 (`\label{s-inst}`, `\eqref{e-single-impact}`).

## Formalization Notes

* In Section 3.1 (`Introduction.tex:133`), $\ell_i$ is written as $\ell_i \in \mathbb{R}$,
  whereas the square root $\mathbf{\Gamma}_t^{1/2}$ (`Introduction.tex:142`) and the positive
  semidefiniteness claim $\mathbf{\Lambda}_t \succeq 0$ (`Introduction.tex:222`) require
  $\ell_i \ge 0$ (given $v_{t,i}, \sigma_{t,i} > 0$). We state `selfImpactMatrix_posSemidef`
  under `0 ≤ ℓ i` and record the negative-$\ell_i$ counterexample in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_04712

open Matrix BigOperators

section Holdings

variable {T n : ℕ}

/-- Dollar holdings trajectory $\mathbf{x}_0, \mathbf{x}_1, \dots, \mathbf{x}_T \in \mathbb{R}^n$
defined recursively by $\mathbf{x}_t = \mathbf{x}_{t-1} + \mathbf{u}_t$ from initial holdings
`x₀` and period trades `u`. -/
@[expose]
def holdings (x₀ : Fin n → ℝ) (u : Fin T → Fin n → ℝ) : Fin (T + 1) → Fin n → ℝ :=
  Fin.induction x₀ (fun t acc => acc + u t)

lemma holdings_def (x₀ : Fin n → ℝ) (u : Fin T → Fin n → ℝ) :
    holdings x₀ u = Fin.induction x₀ (fun t acc => acc + u t) :=
  rfl

@[simp]
lemma holdings_zero (x₀ : Fin n → ℝ) (u : Fin T → Fin n → ℝ) :
    holdings x₀ u 0 = x₀ := by
  simp [holdings_def]

@[simp]
lemma holdings_succ (x₀ : Fin n → ℝ) (u : Fin T → Fin n → ℝ) (t : Fin T) :
    holdings x₀ u t.succ = holdings x₀ u t.castSucc + u t := by
  simp [holdings_def]

/-- Closed-form cumulative sum expression for dollar holdings at step `k : Fin (T + 1)`. -/
theorem holdings_eq_add_sum (x₀ : Fin n → ℝ) (u : Fin T → Fin n → ℝ) (k : Fin (T + 1)) :
    holdings x₀ u k =
      x₀ + ∑ t ∈ Finset.univ.filter (fun t : Fin T => (t : ℕ) < (k : ℕ)), u t := by
  refine Fin.inductionOn k ?_ ?_
  · simp
  · intro t ih
    rw [holdings_succ, ih, add_assoc]
    congr 1
    have hset :
        Finset.univ.filter (fun s : Fin T => (s : ℕ) < (t.succ : ℕ)) =
          insert t (Finset.univ.filter (fun s : Fin T => (s : ℕ) < (t.castSucc : ℕ))) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
        Finset.mem_insert, Nat.lt_succ_iff]
      constructor
      · intro hs
        rcases eq_or_lt_of_le hs with h | h
        · left; exact Fin.ext h
        · right; exact h
      · rintro (rfl | hs)
        · exact le_rfl
        · exact le_of_lt hs
    have hnotmem :
        t ∉ Finset.univ.filter (fun s : Fin T => (s : ℕ) < (t.castSucc : ℕ)) := by
      simp
    rw [hset, Finset.sum_insert hnotmem, add_comm]

/-- Terminal holdings at the end of the planning horizon equal initial holdings plus total
trades. -/
theorem holdings_last (x₀ : Fin n → ℝ) (u : Fin T → Fin n → ℝ) :
    holdings x₀ u (Fin.last T) = x₀ + ∑ t : Fin T, u t := by
  rw [holdings_eq_add_sum]
  congr 1
  have huniv :
      Finset.univ.filter (fun t : Fin T => (t : ℕ) < (Fin.last T : ℕ)) = Finset.univ := by
    ext t
    simp [Fin.is_lt]
  rw [huniv]

/-- A multi-period trade sequence `u` is a round trip if its cumulative net trade across all
periods vanishes ($\sum_{t=1}^T \mathbf{u}_t = \mathbf{0}$). -/
@[expose]
def IsRoundTrip (u : Fin T → Fin n → ℝ) : Prop :=
  ∑ t : Fin T, u t = 0

lemma isRoundTrip_def (u : Fin T → Fin n → ℝ) :
    IsRoundTrip u ↔ ∑ t : Fin T, u t = 0 :=
  Iff.rfl

/-- Starting from zero inventory, a trade sequence is a round trip if and only if terminal
holdings return to zero ($\mathbf{x}_T = \mathbf{0}$). -/
theorem isRoundTrip_iff_holdings_last_eq_zero (u : Fin T → Fin n → ℝ) :
    IsRoundTrip u ↔ holdings 0 u (Fin.last T) = 0 := by
  rw [isRoundTrip_def, holdings_last, zero_add]

end Holdings

section SinglePeriod

variable {n : ℕ}

/-- Single-contract, single-period self-impact coefficient
$\gamma_{t,i} = \ell_i \frac{\sigma_{t,i}}{v_{t,i}}$ (`\eqref{e-single-impact}`). -/
@[expose]
noncomputable def selfImpactCoeff (ℓ v σ : ℝ) : ℝ :=
  ℓ * (σ / v)

lemma selfImpactCoeff_def :
    selfImpactCoeff = fun ℓ v σ => ℓ * (σ / v) :=
  rfl

@[simp]
lemma selfImpactCoeff_apply (ℓ v σ : ℝ) :
    selfImpactCoeff ℓ v σ = ℓ * (σ / v) :=
  rfl

lemma selfImpactCoeff_nonneg {ℓ v σ : ℝ} (hℓ : 0 ≤ ℓ) (hv : 0 < v) (hσ : 0 < σ) :
    0 ≤ selfImpactCoeff ℓ v σ := by
  rw [selfImpactCoeff_apply]
  exact mul_nonneg hℓ (div_nonneg hσ.le hv.le)

/-- Diagonal single-period self-impact matrix
$\mathbf{\Gamma}_t = \mathrm{diag}(\gamma_{t,1}, \dots, \gamma_{t,n})$. -/
@[expose]
noncomputable def selfImpactMatrix (ℓ v σ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => selfImpactCoeff (ℓ i) (v i) (σ i))

lemma selfImpactMatrix_def (ℓ v σ : Fin n → ℝ) :
    selfImpactMatrix ℓ v σ = Matrix.diagonal (fun i => selfImpactCoeff (ℓ i) (v i) (σ i)) :=
  rfl

@[simp]
lemma selfImpactMatrix_apply_same (ℓ v σ : Fin n → ℝ) (i : Fin n) :
    selfImpactMatrix ℓ v σ i i = selfImpactCoeff (ℓ i) (v i) (σ i) := by
  simp [selfImpactMatrix_def]

@[simp]
lemma selfImpactMatrix_apply_ne (ℓ v σ : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    selfImpactMatrix ℓ v σ i j = 0 := by
  simp [selfImpactMatrix_def, hij]

/-- When impact multipliers are nonnegative and volumes and volatilities are positive,
$\mathbf{\Gamma}_t$ is positive semidefinite. -/
theorem selfImpactMatrix_posSemidef {ℓ v σ : Fin n → ℝ}
    (hℓ : ∀ i, 0 ≤ ℓ i) (hv : ∀ i, 0 < v i) (hσ : ∀ i, 0 < σ i) :
    (selfImpactMatrix ℓ v σ).PosSemidef := by
  rw [selfImpactMatrix_def]
  exact Matrix.PosSemidef.diagonal (fun i => selfImpactCoeff_nonneg (hℓ i) (hv i) (hσ i))

/-- Entrywise square root of a nonnegative diagonal vector:
$\mathbf{\Gamma}_t^{1/2} = \mathrm{diag}(\sqrt{\gamma_{t,1}}, \dots, \sqrt{\gamma_{t,n}})$. -/
@[expose]
noncomputable def diagSqrtMatrix (γ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => Real.sqrt (γ i))

lemma diagSqrtMatrix_def (γ : Fin n → ℝ) :
    diagSqrtMatrix γ = Matrix.diagonal (fun i => Real.sqrt (γ i)) :=
  rfl

@[simp]
lemma diagSqrtMatrix_apply_same (γ : Fin n → ℝ) (i : Fin n) :
    diagSqrtMatrix γ i i = Real.sqrt (γ i) := by
  simp [diagSqrtMatrix_def]

@[simp]
lemma diagSqrtMatrix_apply_ne (γ : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    diagSqrtMatrix γ i j = 0 := by
  simp [diagSqrtMatrix_def, hij]

@[simp]
lemma diagSqrtMatrix_transpose (γ : Fin n → ℝ) :
    (diagSqrtMatrix γ)ᵀ = diagSqrtMatrix γ := by
  simp [diagSqrtMatrix_def]

/-- For nonnegative self-impact coefficients $\gamma_i \ge 0$,
$\mathbf{\Gamma}_t^{1/2} \mathbf{\Gamma}_t^{1/2} = \mathbf{\Gamma}_t$. -/
theorem diagSqrtMatrix_mul_self {γ : Fin n → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    diagSqrtMatrix γ * diagSqrtMatrix γ = Matrix.diagonal γ := by
  ext i j
  rw [diagSqrtMatrix_def, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp [Real.mul_self_sqrt (hγ i)]
  · simp [hij]

/-- Single-period cross-impact matrix
$\mathbf{\Lambda}_t = \mathbf{\Gamma}_t^{1/2} \mathbf{C}_t \mathbf{\Gamma}_t^{1/2}$. -/
@[expose]
noncomputable def crossImpactMatrix (γ : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagSqrtMatrix γ * C * diagSqrtMatrix γ

lemma crossImpactMatrix_def (γ : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    crossImpactMatrix γ C = diagSqrtMatrix γ * C * diagSqrtMatrix γ :=
  rfl

@[simp]
lemma crossImpactMatrix_apply (γ : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    crossImpactMatrix γ C i j = Real.sqrt (γ i) * C i j * Real.sqrt (γ j) := by
  simp [crossImpactMatrix_def, diagSqrtMatrix_def]

/-- For any positive semidefinite impact correlation matrix $\mathbf{C}_t$ and diagonal
self-impact weights $\gamma$, $\mathbf{\Lambda}_t = \mathbf{\Gamma}_t^{1/2} \mathbf{C}_t
\mathbf{\Gamma}_t^{1/2}$ is positive semidefinite. -/
theorem crossImpactMatrix_posSemidef (γ : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) :
    (crossImpactMatrix γ C).PosSemidef := by
  rw [crossImpactMatrix_def]
  have hconj :
      diagSqrtMatrix γ * C * diagSqrtMatrix γ =
        (diagSqrtMatrix γ)ᴴ * C * diagSqrtMatrix γ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, diagSqrtMatrix_transpose]
  rw [hconj]
  exact hC.conjTranspose_mul_mul_same (diagSqrtMatrix γ)

/-- When $\gamma_{t,i} \ge 0$ and $\mathbf{C}_t$ has unit diagonal, constructing
$\mathbf{\Lambda}_t = \mathbf{\Gamma}_t^{1/2} \mathbf{C}_t \mathbf{\Gamma}_t^{1/2}$ adds
cross-impact without disturbing the single-contract self-impact diagonal $\gamma_{t,i}$. -/
theorem crossImpactMatrix_diag {γ : Fin n → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i, C i i = 1) (i : Fin n) :
    crossImpactMatrix γ C i i = γ i := by
  rw [crossImpactMatrix_apply, hC i, mul_one, Real.mul_self_sqrt (hγ i)]

/-- Return covariance matrix $\mathbf{\Sigma}_t = \mathrm{diag}(\sigma) \mathbf{C}_t
\mathrm{diag}(\sigma)$ sharing the correlation structure $\mathbf{C}_t$. -/
@[expose]
def riskMatrix (σ : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal σ * C * Matrix.diagonal σ

lemma riskMatrix_def (σ : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    riskMatrix σ C = Matrix.diagonal σ * C * Matrix.diagonal σ :=
  rfl

@[simp]
lemma riskMatrix_apply (σ : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    riskMatrix σ C i j = σ i * C i j * σ j := by
  simp [riskMatrix_def]

/-- When $\mathbf{C}_t$ has unit diagonal, the diagonal entries of $\mathbf{\Sigma}_t$ equal
the return variances $\sigma_{t,i}^2$. -/
theorem riskMatrix_diag (σ : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i, C i i = 1) (i : Fin n) :
    riskMatrix σ C i i = σ i ^ 2 := by
  rw [riskMatrix_apply, hC i, mul_one, sq]

/-- Single-period quadratic cross-impact cost
$\mathbf{u}_t^\top \mathbf{\Lambda}_t \mathbf{u}_t$. -/
@[expose]
def singlePeriodCost (Λ : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  u ⬝ᵥ (Λ *ᵥ u)

lemma singlePeriodCost_def (Λ : Matrix (Fin n) (Fin n) ℝ) :
    singlePeriodCost Λ = fun u => u ⬝ᵥ (Λ *ᵥ u) :=
  rfl

@[simp]
lemma singlePeriodCost_apply (Λ : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    singlePeriodCost Λ u = u ⬝ᵥ (Λ *ᵥ u) :=
  rfl

/-- For positive semidefinite $\mathbf{\Lambda}_t$, single-period impact cost is nonnegative. -/
theorem singlePeriodCost_nonneg {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : Λ.PosSemidef)
    (u : Fin n → ℝ) :
    0 ≤ singlePeriodCost Λ u := by
  simpa [singlePeriodCost_apply] using hΛ.dotProduct_mulVec_nonneg u

/-- For positive semidefinite $\mathbf{\Lambda}_t$, the single-period quadratic cost
$\mathbf{u}_t \mapsto \mathbf{u}_t^\top \mathbf{\Lambda}_t \mathbf{u}_t$ is convex on
$\mathbb{R}^n$. -/
theorem singlePeriodCost_convex {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : Λ.PosSemidef) :
    ConvexOn ℝ Set.univ (singlePeriodCost Λ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have hsymm : Λᵀ = Λ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΛ.isHermitian.eq
  have hcross : u ⬝ᵥ (Λ *ᵥ v) = v ⬝ᵥ (Λ *ᵥ u) := by
    calc
      u ⬝ᵥ (Λ *ᵥ v) = (u ᵥ* Λ) ⬝ᵥ v := Matrix.dotProduct_mulVec u Λ v
      _ = (Λᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (Λ *ᵥ u) ⬝ᵥ v := by rw [hsymm]
      _ = v ⬝ᵥ (Λ *ᵥ u) := dotProduct_comm _ _
  have hdiff : 0 ≤ (u - v) ⬝ᵥ (Λ *ᵥ (u - v)) := hΛ.dotProduct_mulVec_nonneg (u - v)
  have hexp_combo :
      (a • u + b • v) ⬝ᵥ (Λ *ᵥ (a • u + b • v)) =
        a ^ 2 * (u ⬝ᵥ (Λ *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (Λ *ᵥ v)) +
          b ^ 2 * (v ⬝ᵥ (Λ *ᵥ v)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
    ring
  have hexp_diff :
      (u - v) ⬝ᵥ (Λ *ᵥ (u - v)) =
        u ⬝ᵥ (Λ *ᵥ u) - 2 * (u ⬝ᵥ (Λ *ᵥ v)) + v ⬝ᵥ (Λ *ᵥ v) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hcross]
    ring
  have hid :
      a * (u ⬝ᵥ (Λ *ᵥ u)) + b * (v ⬝ᵥ (Λ *ᵥ v)) -
          (a • u + b • v) ⬝ᵥ (Λ *ᵥ (a • u + b • v)) =
        a * b * ((u - v) ⬝ᵥ (Λ *ᵥ (u - v))) := by
    rw [hexp_combo, hexp_diff]
    calc
      a * (u ⬝ᵥ (Λ *ᵥ u)) + b * (v ⬝ᵥ (Λ *ᵥ v)) -
          (a ^ 2 * (u ⬝ᵥ (Λ *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (Λ *ᵥ v)) +
            b ^ 2 * (v ⬝ᵥ (Λ *ᵥ v))) =
          a * (1 - a) * (u ⬝ᵥ (Λ *ᵥ u)) - 2 * a * b * (u ⬝ᵥ (Λ *ᵥ v)) +
            b * (1 - b) * (v ⬝ᵥ (Λ *ᵥ v)) := by ring
      _ = a * b * (u ⬝ᵥ (Λ *ᵥ u) - 2 * (u ⬝ᵥ (Λ *ᵥ v)) + v ⬝ᵥ (Λ *ᵥ v)) := by
          have hb1 : 1 - a = b := by linarith
          have ha1 : 1 - b = a := by linarith
          rw [hb1, ha1]
          ring
  simp only [singlePeriodCost_apply, smul_eq_mul]
  have hab_nonneg : 0 ≤ a * b * ((u - v) ⬝ᵥ (Λ *ᵥ (u - v))) :=
    mul_nonneg (mul_nonneg ha hb) hdiff
  linarith

end SinglePeriod

end Papers.arxiv_2609_04712
