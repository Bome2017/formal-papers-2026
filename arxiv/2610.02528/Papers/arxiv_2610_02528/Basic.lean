module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Optimization.IntegerProgramming.BinaryKnapsack.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import TauCeti.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Autoregressive Differentiable Integer Programming (ADIP)

This module formalizes the foundational mathematical objects and equations of Ouns El Harzli and
Yudong Cao, *Autoregressive Differentiable Method for Integer Programming* (`arXiv:2610.02528v1`):

1. **Binary Quadratic Integer Programming (BQIP) and Quadratic Knapsack Problem (QKP)**:
   - Quadratic objective `bqipObj Q x = x ⬝ᵥ (Q *ᵥ x)`.
   - Feasible binary set `IsBQIPFeasible A b x` (`Optimization.IsBinaryVec x` and
     `x ∈ A.halfspacePolyhedron b`), continuous unit-hypercube relaxation
     `Optimization.IsUnitIntervalVec`, and QKP feasibility `IsQKPFeasible w C x`.
2. **Autoregressive Factorization, Relaxed Token Embeddings, and Gumbel--Softmax**:
   - Causal autoregressive probability factorization `autoregressiveProb p x = ∏ i, p i x` and
     total probability normalization.
   - Differentiable relaxed token embedding `relaxedTokenEmbed e₀ e₁ x = (1 - x) • e₀ + x • e₁`.
   - Binary Gumbel--softmax relaxation `gumbelSoftmaxBit`, its
     sigmoid reduction `gumbelSoftmaxBit_eq_sigmoid`, and straight-through threshold decoding
     `hardDecodeBit` / `hardDecodeVec`.
3. **Phase 1 Teacher-Forcing Imitation and Phase 2 Lagrangian Penalty**:
   - Smoothed binary targets `smoothedBinaryTarget` and cross-entropy loss `phase1InitLoss`,
     together with the Gibbs--Shannon lower bound showing global
     optimality at `p i = y_i^{\mathrm{inc}}` and threshold-decoding recovery of the incumbent.
   - Constraint violation penalty `violationPenalty A b x = ∑ j, Real.relu ((A *ᵥ x - b) j)` and
     penalized objective `penalizedBQIPObj Q A b lam x = bqipObj Q x - lam * violationPenalty A
     b x`.

## Main declarations

- `bqipObj`, `IsBQIPFeasible`, `bqipFeasibleSet`, `IsQKPFeasible`: BQIP and QKP objectives and
  feasible sets on canonical `Optimization.IsBinaryVec` and `Matrix.halfspacePolyhedron` carriers.
- `autoregressiveProb`, `sum_autoregressiveProb_eq_one`: causal autoregressive product
  distribution and normalization over `{0, 1}^n`.
- `relaxedTokenEmbed`: continuous convex interpolation of binary token embeddings.
- `gumbelSoftmaxBit`, `gumbelSoftmaxBit_eq_sigmoid`, `hardDecodeBit`, `hardDecodeVec`: binary
  Gumbel--softmax bit relaxation and threshold decoding at `1/2`.
- `smoothedBinaryTarget`, `phase1InitLoss`, `phase1InitLoss_ge_optimal`,
  `hardDecodeBit_eq_of_side_half`: Phase 1 smoothed teacher-forcing objective and incumbent
  recovery.
- `violationPenalty`, `penalizedBQIPObj`, `violationPenalty_eq_zero_iff`: Phase 2 $\mathrm{ReLU}$
  constraint-violation penalty and Lagrangian objective.

## Source correspondence

- `iclr2027_conference.tex`:
  `bqipObj`, `IsBQIPFeasible`, `penalizedBQIPObj`.
- `iclr2027_conference.tex`: `autoregressiveProb`,
  `relaxedTokenEmbed`, `gumbelSoftmaxBit`, `hardDecodeBit`, `hardDecodeVec`.
- `iclr2027_conference.tex`: `smoothedBinaryTarget`, `phase1InitLoss`, `violationPenalty`,
  `penalizedBQIPObj`, `IsQKPFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix Optimization Real Set
open scoped BigOperators

/-! ### Binary Quadratic Integer Programming and Quadratic Knapsack -/

section BQIPDefs

variable {n m : ℕ}

/-- The quadratic objective $x^\top Q x$ of a binary quadratic integer program. -/
def bqipObj (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x)

/-- Definitional unfolding of `bqipObj`. -/
lemma bqipObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    bqipObj Q x = x ⬝ᵥ (Q *ᵥ x) := by rfl

/-- Evaluating `bqipObj` at the zero vector gives `0`. -/
@[simp, grind =]
lemma bqipObj_zero (Q : Matrix (Fin n) (Fin n) ℝ) : bqipObj Q 0 = 0 := by
  simp [bqipObj_def]

/-- Expanding `bqipObj Q x` as a double sum `∑ i, ∑ j, Q i j * (x i * x j)`. -/
theorem bqipObj_eq_sum (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    bqipObj Q x = ∑ i : Fin n, ∑ j : Fin n, Q i j * (x i * x j) := by
  simp only [bqipObj_def, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Feasibility predicate for the binary quadratic integer program:
$x \in \{0, 1\}^n$ and $A x \le b$. -/
def IsBQIPFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  IsBinaryVec x ∧ x ∈ A.halfspacePolyhedron b

/-- Definitional unfolding of `IsBQIPFeasible`. -/
lemma isBQIPFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsBQIPFeasible A b x = (IsBinaryVec x ∧ x ∈ A.halfspacePolyhedron b) := by rfl

/-- Coordinatewise characterization of `IsBQIPFeasible`. -/
@[simp, grind =]
lemma isBQIPFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    IsBQIPFeasible A b x ↔ IsBinaryVec x ∧ ∀ j : Fin m, (A *ᵥ x) j ≤ b j := by
  rfl

/-- The feasible set $\mathcal{F} = \{x \in \{0, 1\}^n : A x \le b\}$ of a BQIP. -/
def bqipFeasibleSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | IsBQIPFeasible A b x}

/-- Membership characterization of `bqipFeasibleSet`. -/
@[simp, grind =]
lemma mem_bqipFeasibleSet_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ bqipFeasibleSet A b ↔ IsBQIPFeasible A b x := by rfl

/-- Every BQIP-feasible vector belongs to the unit-hypercube relaxation $[0, 1]^n$. -/
theorem IsBQIPFeasible.isUnitIntervalVec {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} (hx : IsBQIPFeasible A b x) : IsUnitIntervalVec x :=
  hx.1.isUnitIntervalVec

/-- Feasibility predicate for the quadratic knapsack problem:
$x \in \{0, 1\}^n$ and $w^\top x \le C$. -/
def IsQKPFeasible (w : Fin n → ℝ) (C : ℝ) (x : Fin n → ℝ) : Prop :=
  IsBinaryVec x ∧ w ⬝ᵥ x ≤ C

/-- Definitional unfolding of `IsQKPFeasible`. -/
lemma isQKPFeasible_def (w : Fin n → ℝ) (C : ℝ) (x : Fin n → ℝ) :
    IsQKPFeasible w C x = (IsBinaryVec x ∧ w ⬝ᵥ x ≤ C) := by rfl

/-- Characterization of `IsQKPFeasible`. -/
@[simp, grind =]
lemma isQKPFeasible_iff {w : Fin n → ℝ} {C : ℝ} {x : Fin n → ℝ} :
    IsQKPFeasible w C x ↔ IsBinaryVec x ∧ w ⬝ᵥ x ≤ C := by rfl

/-- QKP feasibility is equivalent to BQIP feasibility with the $1 \times n$ row matrix of weights
and capacity vector `fun _ ↦ C`. -/
theorem isQKPFeasible_iff_isBQIPFeasible (w : Fin n → ℝ) (C : ℝ) (x : Fin n → ℝ) :
    IsQKPFeasible w C x ↔ IsBQIPFeasible (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) x := by
  simp only [isQKPFeasible_iff, isBQIPFeasible_iff, mulVec, dotProduct, Matrix.of_apply,
    Fin.forall_fin_one]

end BQIPDefs

/-! ### Autoregressive Factorization, Relaxed Embeddings, and Gumbel--Softmax -/

section AutoregressiveAndGumbel

/-- Autoregressive probability factorization $p_\theta(x) = \prod_{i=1}^n p_\theta(x_i \mid x_{<i})$
for a binary sequence `x : Fin n → Bool`, where
`condProb i b prefix` gives $p_\theta(x_i = b \mid x_{<i} = \mathrm{prefix})$. -/
def autoregressiveProb {n : ℕ}
    (condProb : (i : Fin n) → Bool → (Fin i.1 → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, condProb i (x i) (fun j ↦ x ⟨j.1, lt_trans j.2 i.2⟩)

/-- Definitional unfolding of `autoregressiveProb`. -/
lemma autoregressiveProb_def {n : ℕ}
    (condProb : (i : Fin n) → Bool → (Fin i.1 → Bool) → ℝ) (x : Fin n → Bool) :
    autoregressiveProb condProb x =
      ∏ i : Fin n, condProb i (x i) (fun j ↦ x ⟨j.1, lt_trans j.2 i.2⟩) := by rfl

/-- If each conditional factor is nonnegative, then `autoregressiveProb` is nonnegative. -/
theorem autoregressiveProb_nonneg {n : ℕ}
    {condProb : (i : Fin n) → Bool → (Fin i.1 → Bool) → ℝ}
    (hnonneg : ∀ i b pref, 0 ≤ condProb i b pref) (x : Fin n → Bool) :
    0 ≤ autoregressiveProb condProb x :=
  Finset.prod_nonneg fun i _ ↦ hnonneg i _ _

private def prependPref {k : ℕ} (b : Bool) (pref : Fin k → Bool) : Fin (k + 1) → Bool :=
  Fin.cases b pref

private lemma prependPref_eq {n k : ℕ} (hk : k < n) (b : Bool) (y : Fin n → Bool) :
    (fun j : Fin (k + 1) ↦
      Fin.cons (α := fun _ : Fin (n + 1) ↦ Bool) b y ⟨j.1, by omega⟩) =
      prependPref b (fun j : Fin k ↦ y ⟨j.1, lt_trans j.2 hk⟩) := by
  ext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro j'
    rfl

private lemma emptyPref_eq (p₁ p₂ : Fin 0 → Bool) : p₁ = p₂ := by
  ext j
  exact Fin.elim0 j

/-- If each conditional distribution sums to `1` over `{false, true}` for every prefix, then
`autoregressiveProb` sums to `1` over all `2^n` binary sequences. -/
theorem sum_autoregressiveProb_eq_one : ∀ (n : ℕ)
    (condProb : (i : Fin n) → Bool → (Fin i.1 → Bool) → ℝ),
    (∀ i pref, condProb i false pref + condProb i true pref = 1) →
    ∑ x : Fin n → Bool, autoregressiveProb condProb x = 1
  | 0, _, _ => by
    simp [autoregressiveProb_def]
  | n + 1, condProb, hsum => by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool))]
    simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (y : Fin n → Bool),
        autoregressiveProb condProb (Fin.cons b y) =
          condProb 0 b (fun j : Fin 0 ↦ Fin.elim0 j) *
            autoregressiveProb (fun i c pref ↦ condProb i.succ c (prependPref b pref)) y := by
      intro b y
      rw [autoregressiveProb_def, Fin.prod_univ_succ, autoregressiveProb_def]
      simp only [Fin.cons_zero, Fin.cons_succ]
      congr 1
      · congr 1
        exact emptyPref_eq _ _
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1
        exact prependPref_eq i.2 b y
    simp_rw [hsplit, ← Finset.mul_sum]
    have hrec : ∀ b : Bool,
        ∑ y : Fin n → Bool,
          autoregressiveProb (fun i c pref ↦ condProb i.succ c (prependPref b pref)) y = 1 :=
      fun b ↦ sum_autoregressiveProb_eq_one n
        (fun i c pref ↦ condProb i.succ c (prependPref b pref))
        (fun i pref ↦ hsum i.succ (prependPref b pref))
    simp_rw [hrec, mul_one, Fintype.sum_bool]
    simpa [add_comm] using hsum 0 (fun j : Fin 0 ↦ Fin.elim0 j)

/-- Differentiable relaxed token embedding $e(\tilde{x}) = (1 - \tilde{x}) e_0 + \tilde{x} e_1$
interpolating between binary token embeddings $e_0, e_1$. -/
def relaxedTokenEmbed {E : Type*} [AddCommGroup E] [Module ℝ E] (e₀ e₁ : E) (x : ℝ) : E :=
  (1 - x) • e₀ + x • e₁

/-- Definitional unfolding of `relaxedTokenEmbed`. -/
lemma relaxedTokenEmbed_def {E : Type*} [AddCommGroup E] [Module ℝ E] (e₀ e₁ : E) (x : ℝ) :
    relaxedTokenEmbed e₀ e₁ x = (1 - x) • e₀ + x • e₁ := by rfl

/-- At `x = 0`, `relaxedTokenEmbed e₀ e₁ 0` recovers the `0`-token embedding `e₀`. -/
@[simp, grind =]
lemma relaxedTokenEmbed_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (e₀ e₁ : E) :
    relaxedTokenEmbed e₀ e₁ 0 = e₀ := by
  simp [relaxedTokenEmbed_def]

/-- At `x = 1`, `relaxedTokenEmbed e₀ e₁ 1` recovers the `1`-token embedding `e₁`. -/
@[simp, grind =]
lemma relaxedTokenEmbed_one {E : Type*} [AddCommGroup E] [Module ℝ E] (e₀ e₁ : E) :
    relaxedTokenEmbed e₀ e₁ 1 = e₁ := by
  simp [relaxedTokenEmbed_def]

/-- Affine expansion `relaxedTokenEmbed e₀ e₁ x = e₀ + x • (e₁ - e₀)`. -/
theorem relaxedTokenEmbed_eq_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e₀ e₁ : E) (x : ℝ) :
    relaxedTokenEmbed e₀ e₁ x = e₀ + x • (e₁ - e₀) := by
  rw [relaxedTokenEmbed_def, sub_smul, one_smul, smul_sub]
  abel

/-- Binary Gumbel--softmax probability $\pi_{1} =
\exp((\ell_1 + g_1)/\tau) / (\exp((\ell_0 + g_0)/\tau) + \exp((\ell_1 + g_1)/\tau))$. -/
noncomputable def gumbelSoftmaxBit (l₀ l₁ g₀ g₁ τ : ℝ) : ℝ :=
  Real.exp ((l₁ + g₁) / τ) / (Real.exp ((l₀ + g₀) / τ) + Real.exp ((l₁ + g₁) / τ))

/-- Definitional unfolding of `gumbelSoftmaxBit`. -/
lemma gumbelSoftmaxBit_def (l₀ l₁ g₀ g₁ τ : ℝ) :
    gumbelSoftmaxBit l₀ l₁ g₀ g₁ τ =
      Real.exp ((l₁ + g₁) / τ) / (Real.exp ((l₀ + g₀) / τ) + Real.exp ((l₁ + g₁) / τ)) := by rfl

/-- Binary Gumbel--softmax reduces to the logistic sigmoid $\sigma((\Delta + G)/\tau)$ where
$\Delta = \ell_1 - \ell_0$ and $G = g_1 - g_0$. -/
theorem gumbelSoftmaxBit_eq_sigmoid (l₀ l₁ g₀ g₁ τ : ℝ) :
    gumbelSoftmaxBit l₀ l₁ g₀ g₁ τ = Real.sigmoid (((l₁ - l₀) + (g₁ - g₀)) / τ) := by
  rw [gumbelSoftmaxBit_def, Real.sigmoid_def]
  have h1 : Real.exp ((l₀ + g₀) / τ) =
      Real.exp ((l₁ + g₁) / τ) * Real.exp (-(((l₁ - l₀) + (g₁ - g₀)) / τ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, add_comm (Real.exp ((l₁ + g₁) / τ) * _), ← mul_one_add,
    mul_comm (Real.exp ((l₁ + g₁) / τ)), div_mul_cancel_right₀ (Real.exp_ne_zero _)]

/-- For any finite logits, noises, and temperature `τ`, `gumbelSoftmaxBit` lies strictly in
`(0, 1)`. -/
theorem gumbelSoftmaxBit_mem_Ioo (l₀ l₁ g₀ g₁ τ : ℝ) :
    gumbelSoftmaxBit l₀ l₁ g₀ g₁ τ ∈ Ioo 0 1 := by
  rw [gumbelSoftmaxBit_eq_sigmoid]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Hard threshold decoding of a relaxed bit at threshold `1/2`: returns `1` if `1/2 ≤ x` and
`0` otherwise. -/
noncomputable def hardDecodeBit (x : ℝ) : ℝ :=
  if (1 / 2 : ℝ) ≤ x then 1 else 0

/-- Definitional unfolding of `hardDecodeBit`. -/
lemma hardDecodeBit_def (x : ℝ) : hardDecodeBit x = if (1 / 2 : ℝ) ≤ x then 1 else 0 := by rfl

/-- Hard decoding always produces a binary value in `{0, 1}`. -/
theorem isBinary_hardDecodeBit (x : ℝ) : IsBinary (hardDecodeBit x) := by
  rw [hardDecodeBit_def]
  split_ifs
  · exact isBinary_one
  · exact isBinary_zero

/-- Hard decoding of `gumbelSoftmaxBit` equals `1` if and only if
`(l₀ + g₀) / τ ≤ (l₁ + g₁) / τ`. -/
theorem hardDecodeBit_gumbelSoftmaxBit_eq_one_iff (l₀ l₁ g₀ g₁ τ : ℝ) :
    hardDecodeBit (gumbelSoftmaxBit l₀ l₁ g₀ g₁ τ) = 1 ↔
      (l₀ + g₀) / τ ≤ (l₁ + g₁) / τ := by
  have hden : 0 < Real.exp ((l₀ + g₀) / τ) + Real.exp ((l₁ + g₁) / τ) := by positivity
  have hiff : (1 / 2 : ℝ) ≤ gumbelSoftmaxBit l₀ l₁ g₀ g₁ τ ↔ (l₀ + g₀) / τ ≤ (l₁ + g₁) / τ := by
    rw [gumbelSoftmaxBit_def, le_div_iff₀ hden]
    have hexp : (1 / 2 : ℝ) * (Real.exp ((l₀ + g₀) / τ) + Real.exp ((l₁ + g₁) / τ)) ≤
        Real.exp ((l₁ + g₁) / τ) ↔
        Real.exp ((l₀ + g₀) / τ) ≤ Real.exp ((l₁ + g₁) / τ) := by
      constructor <;> intro h <;> linarith
    exact hexp.trans Real.exp_le_exp
  rw [hardDecodeBit_def]
  split_ifs with h
  · exact ⟨fun _ ↦ hiff.mp h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun hle ↦ False.elim (h (hiff.mpr hle))⟩

/-- Coordinatewise hard threshold decoding of a relaxed vector `x : Fin n → ℝ` into `{0, 1}^n`. -/
noncomputable def hardDecodeVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ hardDecodeBit (x i)

/-- Definitional unfolding of `hardDecodeVec`. -/
lemma hardDecodeVec_def {n : ℕ} (x : Fin n → ℝ) :
    hardDecodeVec x = fun i ↦ hardDecodeBit (x i) := by rfl

/-- Coordinatewise evaluation of `hardDecodeVec`. -/
@[simp, grind =]
lemma hardDecodeVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    hardDecodeVec x i = hardDecodeBit (x i) := by rfl

/-- Every hard-decoded vector is binary (`Optimization.IsBinaryVec`). -/
theorem isBinaryVec_hardDecodeVec {n : ℕ} (x : Fin n → ℝ) : IsBinaryVec (hardDecodeVec x) :=
  fun i ↦ isBinary_hardDecodeBit (x i)

end AutoregressiveAndGumbel

/-! ### Phase 1 Teacher-Forcing Imitation and Phase 2 Lagrangian Penalty -/

section Phase1AndPhase2

/-- Smoothed binary target $y^{\mathrm{inc}}$ for Phase 1 teacher-forcing:
$1 - \varepsilon$ when $x^{\mathrm{inc}} = 1$, and $\varepsilon$ otherwise. -/
noncomputable def smoothedBinaryTarget (ε xInc : ℝ) : ℝ :=
  if xInc = 1 then 1 - ε else ε

/-- Definitional unfolding of `smoothedBinaryTarget`. -/
lemma smoothedBinaryTarget_def (ε xInc : ℝ) :
    smoothedBinaryTarget ε xInc = if xInc = 1 then 1 - ε else ε := by rfl

/-- When `xInc = 1`, `smoothedBinaryTarget ε xInc = 1 - ε`. -/
@[simp, grind =]
lemma smoothedBinaryTarget_one (ε : ℝ) : smoothedBinaryTarget ε 1 = 1 - ε := by
  simp [smoothedBinaryTarget_def]

/-- When `xInc = 0`, `smoothedBinaryTarget ε xInc = ε`. -/
@[simp, grind =]
lemma smoothedBinaryTarget_zero (ε : ℝ) : smoothedBinaryTarget ε 0 = ε := by
  simp [smoothedBinaryTarget_def]

/-- For `ε ∈ (0, 1/2)` and binary `xInc ∈ {0, 1}`, `smoothedBinaryTarget ε xInc` lies in
`(0, 1)`. -/
theorem smoothedBinaryTarget_mem_Ioo {ε xInc : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hx : IsBinary xInc) : smoothedBinaryTarget ε xInc ∈ Ioo 0 1 := by
  rcases hx with rfl | rfl
  · simp only [smoothedBinaryTarget_zero, mem_Ioo]
    exact ⟨hε0, by linarith⟩
  · simp only [smoothedBinaryTarget_one, mem_Ioo]
    exact ⟨by linarith, by linarith⟩

/-- Phase 1 smoothed teacher-forcing cross-entropy loss:
$$\mathcal{L}_{\mathrm{init}} = -\frac{1}{n} \sum_{i=1}^n \bigl[y_i^{\mathrm{inc}} \log p_i +
(1 - y_i^{\mathrm{inc}}) \log(1 - p_i)\bigr].$$ -/
noncomputable def phase1InitLoss {n : ℕ} (ε : ℝ) (xInc p : Fin n → ℝ) : ℝ :=
  -(1 / (n : ℝ)) * ∑ i : Fin n,
    (smoothedBinaryTarget ε (xInc i) * Real.log (p i) +
      (1 - smoothedBinaryTarget ε (xInc i)) * Real.log (1 - p i))

/-- Definitional unfolding of `phase1InitLoss`. -/
lemma phase1InitLoss_def {n : ℕ} (ε : ℝ) (xInc p : Fin n → ℝ) :
    phase1InitLoss ε xInc p =
      -(1 / (n : ℝ)) * ∑ i : Fin n,
        (smoothedBinaryTarget ε (xInc i) * Real.log (p i) +
          (1 - smoothedBinaryTarget ε (xInc i)) * Real.log (1 - p i)) := by rfl

private lemma binary_cross_entropy_ge_entropy {y q : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    -(y * Real.log y + (1 - y) * Real.log (1 - y)) ≤
      -(y * Real.log q + (1 - y) * Real.log (1 - q)) := by
  have h1 : Real.log (q / y) ≤ q / y - 1 := Real.log_le_sub_one_of_pos (div_pos hq0 hy0)
  have h2 : Real.log ((1 - q) / (1 - y)) ≤ (1 - q) / (1 - y) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq1) (sub_pos.mpr hy1))
  rw [Real.log_div hq0.ne' hy0.ne'] at h1
  rw [Real.log_div (sub_pos.mpr hq1).ne' (sub_pos.mpr hy1).ne'] at h2
  have hm1 : y * (Real.log q - Real.log y) ≤ y * (q / y - 1) :=
    mul_le_mul_of_nonneg_left h1 hy0.le
  have hm2 : (1 - y) * (Real.log (1 - q) - Real.log (1 - y)) ≤
      (1 - y) * ((1 - q) / (1 - y) - 1) :=
    mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hy1).le
  have hc1 : y * (q / y - 1) = q - y := by field_simp [hy0.ne']
  have hc2 : (1 - y) * ((1 - q) / (1 - y) - 1) = y - q := by
    field_simp [(sub_pos.mpr hy1).ne']
    ring
  linarith

/-- Gibbs' inequality for Phase 1 teacher-forcing: `phase1InitLoss ε xInc p` is globally minimized
at the smoothed target probabilities `p i = smoothedBinaryTarget ε (xInc i)`. -/
theorem phase1InitLoss_ge_optimal {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {xInc p : Fin n → ℝ} (hx : IsBinaryVec xInc) (hp : ∀ i, p i ∈ Ioo 0 1) :
    phase1InitLoss ε xInc (fun i ↦ smoothedBinaryTarget ε (xInc i)) ≤
      phase1InitLoss ε xInc p := by
  rw [phase1InitLoss_def, phase1InitLoss_def, neg_mul, neg_mul, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hy0, hy1⟩ := smoothedBinaryTarget_mem_Ioo hε0 hε1 (hx i)
  have hce := binary_cross_entropy_ge_entropy hy0 hy1 (hp i).1 (hp i).2
  linarith

/-- If `p` lies on the `xInc`-side of `1/2`, then hard threshold decoding at `1/2` reproduces
`xInc` exactly. -/
theorem hardDecodeBit_eq_of_side_half {xInc p : ℝ}
    (hside : (xInc = 0 ∧ p < 1 / 2) ∨ (xInc = 1 ∧ 1 / 2 ≤ p)) :
    hardDecodeBit p = xInc := by
  rcases hside with ⟨rfl, hlt⟩ | ⟨rfl, hle⟩
  · simp only [hardDecodeBit_def, ite_eq_right_iff]
    intro hge
    linarith
  · simp only [hardDecodeBit_def, ite_eq_left_iff]
    intro hnle
    exact False.elim (hnle hle)

/-- Constraint-violation penalty $\Phi(\tilde{x}) = \sum_{j=1}^m \mathrm{ReLU}((A \tilde{x} -
b)_j)$. -/
def violationPenalty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin m, Real.relu ((A *ᵥ x - b) j)

/-- Definitional unfolding of `violationPenalty`. -/
lemma violationPenalty_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    violationPenalty A b x = ∑ j : Fin m, Real.relu ((A *ᵥ x - b) j) := by rfl

/-- The violation penalty $\Phi(\tilde{x})$ is always nonnegative. -/
theorem violationPenalty_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : 0 ≤ violationPenalty A b x :=
  Finset.sum_nonneg fun _ _ ↦ Real.relu_nonneg _

/-- The violation penalty vanishes if and only if all linear constraints $A x \le b$ hold. -/
theorem violationPenalty_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    violationPenalty A b x = 0 ↔ ∀ j : Fin m, (A *ᵥ x) j ≤ b j := by
  rw [violationPenalty_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.relu_nonneg _)]
  refine forall_congr' fun j ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, Pi.sub_apply, Real.relu_def, max_eq_left_iff,
    sub_nonpos]

/-- Phase 2 Lagrangian penalized objective
$F_\lambda(\tilde{x}) = \tilde{x}^\top Q \tilde{x} - \lambda \Phi(\tilde{x})$. -/
def penalizedBQIPObj {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) (x : Fin n → ℝ) : ℝ :=
  bqipObj Q x - lam * violationPenalty A b x

/-- Definitional unfolding of `penalizedBQIPObj`. -/
lemma penalizedBQIPObj_def {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    penalizedBQIPObj Q A b lam x = bqipObj Q x - lam * violationPenalty A b x := by rfl

/-- On any BQIP-feasible point `x`, the penalized objective equals the exact BQIP objective
$x^\top Q x$. -/
theorem penalizedBQIPObj_eq_of_isBQIPFeasible {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ}
    (hx : IsBQIPFeasible A b x) (lam : ℝ) :
    penalizedBQIPObj Q A b lam x = bqipObj Q x := by
  have hpen : violationPenalty A b x = 0 := (violationPenalty_eq_zero_iff A b x).mpr hx.2
  simp [penalizedBQIPObj_def, hpen]

/-- Concrete `Fin 2` non-vacuity sanity witness: a feasible QKP/BQIP instance with distinct
incumbent `(1, 0)` and optimal solution `(0, 1)`. -/
theorem exists_nontrivial_bqip_witness :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ)
      (xInc xOpt : Fin 2 → ℝ),
      IsBQIPFeasible A b xInc ∧ IsBQIPFeasible A b xOpt ∧ bqipObj Q xInc < bqipObj Q xOpt := by
  refine ⟨Matrix.of (fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 5 else 0),
    Matrix.of (fun _ j ↦ if j = 0 then 3 else 4), ![5], ![1, 0], ![0, 1], ?_, ?_, ?_⟩
  · rw [isBQIPFeasible_iff]
    refine ⟨isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> simp [isBinary_iff], fun j ↦ ?_⟩
    fin_cases j
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [isBQIPFeasible_iff]
    refine ⟨isBinaryVec_iff.mpr fun i ↦ by fin_cases i <;> simp [isBinary_iff], fun j ↦ ?_⟩
    fin_cases j
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · simp [bqipObj_def, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

end Phase1AndPhase2

end Papers.arxiv_2610_02528
