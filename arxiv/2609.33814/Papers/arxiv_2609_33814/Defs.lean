module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel J. K. Chin, Maximilian Schiffer,
   "Annealed Sinkhorn with Momentum: Certified Unregularized Optimal Transport in Linear
   Memory", arXiv:2609.33814 (v1), https://arxiv.org/abs/2609.33814. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.PlanRounding
public import TauCeti.Data.Matrix.Sinkhorn.Log

/-!
# Optimal Transport Preliminaries, Gibbs Kernels, and Primal--Dual BDRS

This module formalizes the discrete optimal transport preliminaries, Gibbs kernels, inverse-linear
and overrelaxed cooling schedules, entrywise Hadamard matrix and vector powers, the primal--dual
Bregman Douglas--Rachford splitting (BDRS) iteration, and the non-recursive primal factorization
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_33814.shannonEntropy`, `Papers.arxiv_2609_33814.entropicRegObjective`,
  `Papers.arxiv_2609_33814.entropicRegObjective_eq_entropicTransportObjective_add`,
  `Papers.arxiv_2609_33814.unregularizedOt_strongDuality`: Shannon entropy, unnormalized
  entropic transport objective, bridge to `Matrix.entropicTransportObjective`, and Kantorovich
  strong primal--dual attainment.
- `Papers.arxiv_2609_33814.gibbsKernel`, `Papers.arxiv_2609_33814.invLinearTemp`,
  `Papers.arxiv_2609_33814.overrelaxedTemp`, `Papers.arxiv_2609_33814.hadamardPow`,
  `Papers.arxiv_2609_33814.hadamardRpow`, `Papers.arxiv_2609_33814.vecRpow`,
  `Papers.arxiv_2609_33814.gibbsKernel_hadamardPow_succ_eq_invLinearTemp`,
  `Papers.arxiv_2609_33814.gibbsKernel_hadamardRpow_overrelaxedTemp`: Gibbs kernels, cooling
  schedules, natural/real Hadamard powers, and effective-temperature kernel identities.
- `Papers.arxiv_2609_33814.bdrsState`, `Papers.arxiv_2609_33814.bdrsX`,
  `Papers.arxiv_2609_33814.bdrsVPrev`, `Papers.arxiv_2609_33814.bdrsU`,
  `Papers.arxiv_2609_33814.bdrsV`, `Papers.arxiv_2609_33814.bdrsA`,
  `Papers.arxiv_2609_33814.bdrsAPrev`, `Papers.arxiv_2609_33814.bdrsB`,
  `Papers.arxiv_2609_33814.bdrsBPrev`, `Papers.arxiv_2609_33814.bdrsBPrev2`: primal--dual
  BDRS iterates, `Matrix.sinkhornUpdate` bridges, cumulative scaling vectors, positivity, and
  column marginal feasibility (`Papers.arxiv_2609_33814.sum_bdrsX_succ_eq_col`).
- `Papers.arxiv_2609_33814.bdrsX_eq_diag_hadamardPow_diag`,
  `Papers.arxiv_2609_33814.bdrsX_eq_diagonal_mul_hadamardPow`,
  `Papers.arxiv_2609_33814.bdrsX_succ_eq_diag_hadamardPow_diag`,
  `Papers.arxiv_2609_33814.bdrsX_succ_eq_diagonal_mul_hadamardPow`,
  `Papers.arxiv_2609_33814.bdrsX_succ_apply_eq_exp`: non-recursive primal update factorization
  in entrywise, diagonal-matrix, and log-domain exponential forms.

## Source correspondence

- Paper: `arXiv:2609.33814v1`.
- `main_content.tex` (§2):
  - `\eqref{eq:unregularized_ot_primal}`, `\eqref{eq:unregularized_ot_dual}`: `shannonEntropy`,
    `entropicRegObjective`, `entropicRegObjective_eq_entropicTransportObjective_add`,
    `unregularizedOt_strongDuality`.
  - `\eqref{eq:bdrs}`, `\eqref{eq:bdrs_u}`, `\eqref{eq:bdrs_v}`, `\eqref{eq:bdrs_x}`:
    `gibbsKernel`, `invLinearTemp`, `overrelaxedTemp`, `hadamardPow`, `hadamardRpow`, `bdrsState`,
    `bdrsX`, `bdrsVPrev`, `bdrsU`, `bdrsV`, `bdrsA`, `bdrsAPrev`, `bdrsB`, `bdrsBPrev`,
    `bdrsBPrev2`, `sum_bdrsX_succ_eq_col`.
  - , `\eqref{eq:bdrs_x_non_recursive}` and
    `appendices/app_non_recursive_primal_update.tex`:
    `bdrsX_eq_diag_hadamardPow_diag`, `bdrsX_eq_diagonal_mul_hadamardPow`,
    `bdrsX_succ_eq_diag_hadamardPow_diag`, `bdrsX_succ_eq_diagonal_mul_hadamardPow`,
    `bdrsX_succ_apply_eq_exp`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_33814

open Matrix Set
open scoped BigOperators Matrix

/-! ### 1. Unregularized and entropic optimal transport preliminaries -/

section EntropicPreliminaries
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Shannon entropy `H(X) = -∑ i, ∑ j, X i j * Real.log (X i j)` of a real matrix `X`, using
the convention `0 * Real.log 0 = 0`. -/
def shannonEntropy (X : Matrix ι κ ℝ) : ℝ := -∑ i, ∑ j, X i j * Real.log (X i j)
theorem shannonEntropy_def (X : Matrix ι κ ℝ) :
    shannonEntropy X = -∑ i, ∑ j, X i j * Real.log (X i j) := by rfl
@[simp, grind =] theorem shannonEntropy_zero : shannonEntropy (0 : Matrix ι κ ℝ) = 0 := by
  simp [shannonEntropy_def]

/-- The entropically regularized optimal transport objective `⟨C, X⟩ - η * H(X)` at temperature
`η`. -/
def entropicRegObjective (C : Matrix ι κ ℝ) (η : ℝ) (X : Matrix ι κ ℝ) : ℝ :=
  C.unregularizedTransportCost X - η * shannonEntropy X
theorem entropicRegObjective_def (C : Matrix ι κ ℝ) (η : ℝ) (X : Matrix ι κ ℝ) :
    entropicRegObjective C η X = C.unregularizedTransportCost X - η * shannonEntropy X := by rfl
@[simp, grind =] theorem entropicRegObjective_zero_right (C : Matrix ι κ ℝ) (η : ℝ) :
    entropicRegObjective C η 0 = 0 := by simp [entropicRegObjective_def]

/-- On `Matrix.transportPolytope r c`, the unnormalized entropic objective `entropicRegObjective`
agrees with `Matrix.entropicTransportObjective` up to the marginal entropy constant
`η * (∑ i, r i * Real.log (r i) + ∑ j, c j * Real.log (c j))`. -/
theorem entropicRegObjective_eq_entropicTransportObjective_add (C : Matrix ι κ ℝ) (η : ℝ)
    {r : ι → ℝ} {c : κ → ℝ} {X : Matrix ι κ ℝ} (hX : X ∈ transportPolytope r c) :
    entropicRegObjective C η X =
      C.entropicTransportObjective η r c X +
        η * (∑ i, r i * Real.log (r i) + ∑ j, c j * Real.log (c j)) := by
  obtain ⟨hX0, hXm⟩ := mem_transportPolytope.1 hX
  have hcell (i : ι) (j : κ) :
      X i j * Real.log (vecMulVec r c i j) = X i j * (Real.log (r i) + Real.log (c j)) := by
    rcases (hX0 i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    have hri : 0 < r i := hpos.trans_le (hXm.apply_le hX0 i j).1
    have hcj : 0 < c j := hpos.trans_le (hXm.apply_le hX0 i j).2
    rw [vecMulVec_apply, Real.log_mul hri.ne' hcj.ne']
  have hsum_log :
      ∑ i, ∑ j, X i j * Real.log (vecMulVec r c i j) =
        ∑ i, r i * Real.log (r i) + ∑ j, c j * Real.log (c j) := by
    simp_rw [hcell]
    exact hXm.sum_sum_mul_add (fun i ↦ Real.log (r i)) (fun j ↦ Real.log (c j))
  rw [entropicRegObjective_def, unregularizedTransportCost_def, shannonEntropy_def,
    entropicTransportObjective_def, relEntropy_def]
  simp only [Finset.sum_sub_distrib, hsum_log]
  ring

/-- **Strong Kantorovich duality for unregularized discrete optimal transport.** For nonnegative
marginals `r` and `c` of equal total mass `∑ i, r i = ∑ j, c j`, the optimal primal value
`C.unregularizedTransportValue r c` equals the supremum of `unregularizedDualValue r c f g` over
all dual-feasible potential pairs `f i + g j ≤ C i j`, and both optima are attained. -/
theorem unregularizedOt_strongDuality (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j) :
    C.unregularizedTransportValue r c =
      sSup ((fun p : (ι → ℝ) × (κ → ℝ) ↦ unregularizedDualValue r c p.1 p.2) ''
        {p | ∀ i j, p.1 i + p.2 j ≤ C i j}) ∧
    ∃ (P : Matrix ι κ ℝ) (f : ι → ℝ) (g : κ → ℝ),
      P ∈ transportPolytope r c ∧
      IsMinOn C.unregularizedTransportCost (transportPolytope r c) P ∧
      (∀ i j, f i + g j ≤ C i j) ∧
      IsMaxOn (fun p : (ι → ℝ) × (κ → ℝ) ↦ unregularizedDualValue r c p.1 p.2)
        {p | ∀ i j, p.1 i + p.2 j ≤ C i j} (f, g) ∧
      C.unregularizedTransportValue r c = C.unregularizedTransportCost P ∧
      C.unregularizedTransportValue r c = unregularizedDualValue r c f g := by
  obtain ⟨P, f, g, hPmem, hPmin, hfg, hval_fg, hP_fg⟩ :=
    exists_unregularizedTransportValue_eq_dual C hr hc hmass
  have hmax : IsMaxOn (fun p : (ι → ℝ) × (κ → ℝ) ↦ unregularizedDualValue r c p.1 p.2)
      {p | ∀ i j, p.1 i + p.2 j ≤ C i j} (f, g) := by
    refine isMaxOn_iff.2 fun p hp ↦ ?_
    rw [← hval_fg]
    exact unregularizedDualValue_le_unregularizedTransportValue hr hc hmass hp
  have hgreatest :
      IsGreatest ((fun p : (ι → ℝ) × (κ → ℝ) ↦ unregularizedDualValue r c p.1 p.2) ''
        {p | ∀ i j, p.1 i + p.2 j ≤ C i j}) (unregularizedDualValue r c f g) :=
    ⟨⟨(f, g), hfg, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact isMaxOn_iff.1 hmax p hp⟩
  refine ⟨hval_fg.trans hgreatest.csSup_eq.symm,
    P, f, g, hPmem, hPmin, hfg, hmax, hval_fg.trans hP_fg.symm, hval_fg⟩

end EntropicPreliminaries

/-! ### 2. Gibbs kernels, cooling schedules, and Hadamard powers -/

section KernelPowers
variable {ι κ : Type*}

/-- The Gibbs kernel `K i j = Real.exp (-C i j / η)` associated with cost matrix `C` and
temperature `η`. -/
def gibbsKernel (C : Matrix ι κ ℝ) (η : ℝ) : Matrix ι κ ℝ := of fun i j ↦ Real.exp (-C i j / η)
theorem gibbsKernel_def (C : Matrix ι κ ℝ) (η : ℝ) :
    gibbsKernel C η = of fun i j ↦ Real.exp (-C i j / η) := by rfl
@[simp, grind =] theorem gibbsKernel_apply (C : Matrix ι κ ℝ) (η : ℝ) (i : ι) (j : κ) :
    gibbsKernel C η i j = Real.exp (-C i j / η) := by rfl

/-- Every entry of `gibbsKernel C η` is strictly positive. -/
theorem gibbsKernel_pos (C : Matrix ι κ ℝ) (η : ℝ) (i : ι) (j : κ) :
    0 < gibbsKernel C η i j := Real.exp_pos _

/-- Transpose commutes with forming the Gibbs kernel. -/
theorem gibbsKernel_transpose (C : Matrix ι κ ℝ) (η : ℝ) :
    (gibbsKernel C η)ᵀ = gibbsKernel Cᵀ η := by ext i j; simp

/-- Inverse-linear cooling schedule `η_k = η / (k + 1)` at 0-indexed step `k`. -/
def invLinearTemp (η : ℝ) (k : ℕ) : ℝ := η / (k + 1 : ℝ)
theorem invLinearTemp_def (η : ℝ) (k : ℕ) : invLinearTemp η k = η / (k + 1 : ℝ) := by rfl
@[simp, grind =] theorem invLinearTemp_zero (η : ℝ) : invLinearTemp η 0 = η := by
  simp [invLinearTemp_def]

/-- Strict positivity of the inverse-linear temperature schedule for `0 < η`. -/
theorem invLinearTemp_pos {η : ℝ} (hη : 0 < η) (k : ℕ) : 0 < invLinearTemp η k := by
  rw [invLinearTemp_def]; positivity

/-- Overrelaxed inverse-linear cooling schedule `η_k = η / (lam * k + 1)` at step `k`. -/
def overrelaxedTemp (η lam : ℝ) (k : ℕ) : ℝ := η / (lam * (k : ℝ) + 1)
theorem overrelaxedTemp_def (η lam : ℝ) (k : ℕ) :
    overrelaxedTemp η lam k = η / (lam * (k : ℝ) + 1) := by rfl
@[simp, grind =] theorem overrelaxedTemp_zero (η lam : ℝ) : overrelaxedTemp η lam 0 = η := by
  simp [overrelaxedTemp_def]
@[simp] theorem overrelaxedTemp_one (η : ℝ) (k : ℕ) :
    overrelaxedTemp η 1 k = invLinearTemp η k := by
  simp [overrelaxedTemp_def, invLinearTemp_def]

/-- Strict positivity of the overrelaxed cooling schedule for `0 < η` and `0 ≤ lam`. -/
theorem overrelaxedTemp_pos {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (k : ℕ) :
    0 < overrelaxedTemp η lam k := by rw [overrelaxedTemp_def]; positivity

/-- Entrywise (Hadamard) natural-number power `K^{\odot n}` of a real matrix `K`. -/
def hadamardPow (K : Matrix ι κ ℝ) (n : ℕ) : Matrix ι κ ℝ := of fun i j ↦ (K i j) ^ n
theorem hadamardPow_def (K : Matrix ι κ ℝ) (n : ℕ) :
    hadamardPow K n = of fun i j ↦ (K i j) ^ n := by rfl
@[simp, grind =] theorem hadamardPow_apply (K : Matrix ι κ ℝ) (n : ℕ) (i : ι) (j : κ) :
    hadamardPow K n i j = (K i j) ^ n := by rfl
@[simp] theorem hadamardPow_zero (K : Matrix ι κ ℝ) : hadamardPow K 0 = of fun _ _ ↦ 1 := by
  ext i j; simp
@[simp] theorem hadamardPow_one (K : Matrix ι κ ℝ) : hadamardPow K 1 = K := by ext i j; simp

/-- Successor identity `K^{\odot (n + 1)} = K^{\odot n} ⊙ K` for Hadamard natural powers. -/
theorem hadamardPow_succ (K : Matrix ι κ ℝ) (n : ℕ) :
    hadamardPow K (n + 1) = hadamardPow K n ⊙ K := by ext i j; simp [pow_succ]

/-- Entrywise positivity of `hadamardPow K n` for strictly positive `K`. -/
theorem hadamardPow_pos {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) (n : ℕ) (i : ι) (j : κ) :
    0 < hadamardPow K n i j := pow_pos (hK i j) n

/-- Transpose commutes with natural-number Hadamard powers. -/
theorem hadamardPow_transpose (K : Matrix ι κ ℝ) (n : ℕ) :
    (hadamardPow K n)ᵀ = hadamardPow Kᵀ n := by ext i j; simp

/-- Entrywise (Hadamard) real power `K^{\odot p}` of a real matrix `K`. -/
def hadamardRpow (K : Matrix ι κ ℝ) (p : ℝ) : Matrix ι κ ℝ := of fun i j ↦ (K i j) ^ p
theorem hadamardRpow_def (K : Matrix ι κ ℝ) (p : ℝ) :
    hadamardRpow K p = of fun i j ↦ (K i j) ^ p := by rfl
@[simp, grind =] theorem hadamardRpow_apply (K : Matrix ι κ ℝ) (p : ℝ) (i : ι) (j : κ) :
    hadamardRpow K p i j = (K i j) ^ p := by rfl
@[simp] theorem hadamardRpow_zero (K : Matrix ι κ ℝ) : hadamardRpow K 0 = of fun _ _ ↦ 1 := by
  ext i j; simp
@[simp] theorem hadamardRpow_one (K : Matrix ι κ ℝ) : hadamardRpow K 1 = K := by ext i j; simp

/-- At a natural-number exponent, `hadamardRpow` agrees with `hadamardPow`. -/
theorem hadamardRpow_natCast (K : Matrix ι κ ℝ) (n : ℕ) :
    hadamardRpow K (n : ℝ) = hadamardPow K n := by ext i j; simp [Real.rpow_natCast]

/-- Entrywise positivity of `hadamardRpow K p` for strictly positive `K`. -/
theorem hadamardRpow_pos {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) (p : ℝ) (i : ι) (j : κ) :
    0 < hadamardRpow K p i j := Real.rpow_pos_of_pos (hK i j) p

/-- Exponent addition law `K^{\odot (p + q)} = K^{\odot p} ⊙ K^{\odot q}` for strictly positive
`K`. -/
theorem hadamardRpow_add {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) (p q : ℝ) :
    hadamardRpow K (p + q) = hadamardRpow K p ⊙ hadamardRpow K q := by
  ext i j; simp [Real.rpow_add (hK i j)]

/-- Iterated power law `(K^{\odot p})^{\odot q} = K^{\odot (p * q)}` for entrywise nonnegative
`K`. -/
theorem hadamardRpow_mul {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 ≤ K i j) (p q : ℝ) :
    hadamardRpow (hadamardRpow K p) q = hadamardRpow K (p * q) := by
  ext i j; simp [Real.rpow_mul (hK i j)]

/-- Transpose commutes with real Hadamard powers. -/
theorem hadamardRpow_transpose (K : Matrix ι κ ℝ) (p : ℝ) :
    (hadamardRpow K p)ᵀ = hadamardRpow Kᵀ p := by ext i j; simp

/-- Entrywise real power `v^{\odot p}` of a real vector `v`. -/
def vecRpow {α : Type*} (v : α → ℝ) (p : ℝ) : α → ℝ := fun j ↦ (v j) ^ p
theorem vecRpow_def {α : Type*} (v : α → ℝ) (p : ℝ) : vecRpow v p = fun j ↦ (v j) ^ p := by rfl
@[simp, grind =] theorem vecRpow_apply {α : Type*} (v : α → ℝ) (p : ℝ) (j : α) :
    vecRpow v p j = (v j) ^ p := by rfl
@[simp] theorem vecRpow_zero {α : Type*} (v : α → ℝ) : vecRpow v 0 = fun _ ↦ 1 := by ext j; simp
@[simp] theorem vecRpow_one {α : Type*} (v : α → ℝ) : vecRpow v 1 = v := by ext j; simp

/-- Entrywise positivity of `vecRpow v p` for strictly positive `v`. -/
theorem vecRpow_pos {α : Type*} {v : α → ℝ} (hv : ∀ j, 0 < v j) (p : ℝ) (j : α) :
    0 < vecRpow v p j := Real.rpow_pos_of_pos (hv j) p

/-- Entrywise exponential formula for natural Hadamard powers of the Gibbs kernel. -/
theorem gibbsKernel_hadamardPow_apply (C : Matrix ι κ ℝ) (η : ℝ) (n : ℕ) (i : ι) (j : κ) :
    hadamardPow (gibbsKernel C η) n i j = Real.exp (-((n : ℝ) * C i j) / η) := by
  rw [hadamardPow_apply, gibbsKernel_apply, ← Real.exp_nat_mul]; congr 1; ring

/-- For `0 < η` and `1 ≤ n`, raising the Gibbs kernel at temperature `η` to the `n`-th Hadamard
power yields the Gibbs kernel at the cooled temperature `η / n`. -/
theorem gibbsKernel_hadamardPow_eq (C : Matrix ι κ ℝ) {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : 1 ≤ n) :
    hadamardPow (gibbsKernel C η) n = gibbsKernel C (η / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)
  ext i j
  rw [gibbsKernel_hadamardPow_apply, gibbsKernel_apply]
  congr 1
  rw [div_eq_div_iff hη.ne' (div_ne_zero hη.ne' hn0)]
  calc -((n : ℝ) * C i j) * (η / n)
      = -(C i j * ((n : ℝ) * (η / n))) := by ring
    _ = -C i j * η := by rw [mul_div_cancel₀ _ hn0]; ring

/-- At step `k`, `(gibbsKernel C η)^{\odot (k + 1)}` equals the Gibbs kernel at the inverse-linear
temperature `invLinearTemp η k`. -/
theorem gibbsKernel_hadamardPow_succ_eq_invLinearTemp (C : Matrix ι κ ℝ) {η : ℝ} (hη : 0 < η)
    (k : ℕ) :
    hadamardPow (gibbsKernel C η) (k + 1) = gibbsKernel C (invLinearTemp η k) := by
  simpa [invLinearTemp_def, Nat.cast_add, Nat.cast_one] using
    gibbsKernel_hadamardPow_eq C hη (Nat.succ_le_succ (Nat.zero_le k))

/-- Entrywise exponential formula for real Hadamard powers of the Gibbs kernel. -/
theorem gibbsKernel_hadamardRpow_apply (C : Matrix ι κ ℝ) (η p : ℝ) (i : ι) (j : κ) :
    hadamardRpow (gibbsKernel C η) p i j = Real.exp (-(p * C i j) / η) := by
  rw [hadamardRpow_apply, gibbsKernel_apply, ← Real.exp_mul]; congr 1; ring

/-- For `0 < η` and `0 < p`, raising the Gibbs kernel at temperature `η` to the real Hadamard
power `p` yields the Gibbs kernel at temperature `η / p`. -/
theorem gibbsKernel_hadamardRpow_eq (C : Matrix ι κ ℝ) {η : ℝ} (hη : 0 < η) {p : ℝ}
    (hp : 0 < p) :
    hadamardRpow (gibbsKernel C η) p = gibbsKernel C (η / p) := by
  ext i j
  rw [gibbsKernel_hadamardRpow_apply, gibbsKernel_apply]
  congr 1
  rw [div_eq_div_iff hη.ne' (div_ne_zero hη.ne' hp.ne')]
  calc -(p * C i j) * (η / p)
      = -(C i j * (p * (η / p))) := by ring
    _ = -C i j * η := by rw [mul_div_cancel₀ _ hp.ne']; ring

/-- At step `k`, `(gibbsKernel C η)^{\odot (lam * k + 1)}` equals the Gibbs kernel at the
overrelaxed temperature `overrelaxedTemp η lam k`. -/
theorem gibbsKernel_hadamardRpow_overrelaxedTemp (C : Matrix ι κ ℝ) {η lam : ℝ} (hη : 0 < η)
    (hlam : 0 ≤ lam) (k : ℕ) :
    hadamardRpow (gibbsKernel C η) (lam * (k : ℝ) + 1) =
      gibbsKernel C (overrelaxedTemp η lam k) := by
  rw [overrelaxedTemp_def]; exact gibbsKernel_hadamardRpow_eq C hη (by positivity)

end KernelPowers

/-! ### 3. Primal--dual BDRS iteration and non-recursive primal update -/

section BDRS
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Primal--dual BDRS state `(X^k, v^{k-1})` at iteration `k : ℕ`, initialized at
`(of fun _ _ ↦ 1, fun _ ↦ 1)`. -/
def bdrsState (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    ℕ → Matrix ι κ ℝ × (κ → ℝ)
  | 0 => (of fun _ _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let st := bdrsState C r c η k
    let Xk := st.1
    let vPrev := st.2
    let K := gibbsKernel C η
    let uk : ι → ℝ := fun i ↦ r i / ∑ j, (Xk i j * K i j) * vPrev j
    let vk : κ → ℝ := fun j ↦ c j / ∑ i, (Xk i j * K i j) * uk i
    (of fun i j ↦ uk i * (Xk i j * K i j) * vk j, vk)
@[simp, grind =] theorem bdrsState_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    bdrsState C r c η 0 = (of fun _ _ ↦ 1, fun _ ↦ 1) := by rfl

/-- The primal transport matrix `X^k` at the start of BDRS iteration `k`. -/
def bdrsX (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : Matrix ι κ ℝ :=
  (bdrsState C r c η k).1
theorem bdrsX_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsX C r c η k = (bdrsState C r c η k).1 := by rfl

/-- The previous column scaling vector `v^{k-1}` stored in BDRS state `k` (`v^{-1} = 1`). -/
def bdrsVPrev (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : κ → ℝ :=
  (bdrsState C r c η k).2
theorem bdrsVPrev_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsVPrev C r c η k = (bdrsState C r c η k).2 := by rfl

/-- The step-`k` row scaling vector `u^k = r / ((X^k ⊙ K) v^{k-1})` of primal--dual BDRS. -/
def bdrsU (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : ι → ℝ :=
  fun i ↦ r i / ∑ j, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsVPrev C r c η k j
theorem bdrsU_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsU C r c η k =
      fun i ↦ r i / ∑ j, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsVPrev C r c η k j := by
  rfl
@[simp, grind =] theorem bdrsU_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (i : ι) :
    bdrsU C r c η k i =
      r i / ∑ j, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsVPrev C r c η k j := by rfl

/-- Matrix-vector form of the BDRS row scaling update `u^k = r / ((X^k ⊙ K) *ᵥ v^{k-1})`. -/
theorem bdrsU_eq_div_mulVec (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsU C r c η k =
      r / ((bdrsX C r c η k ⊙ gibbsKernel C η) *ᵥ bdrsVPrev C r c η k) := by
  ext i; simp [bdrsU_apply, mulVec_apply_eq_sum]

/-- Bridge expressing the BDRS row update `bdrsU` via `Matrix.sinkhornUpdate`. -/
theorem bdrsU_eq_sinkhornUpdate (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsU C r c η k =
      (bdrsX C r c η k ⊙ gibbsKernel C η).sinkhornUpdate r (bdrsVPrev C r c η k) := by
  rw [sinkhornUpdate_def, bdrsU_eq_div_mulVec]

/-- The step-`k` column scaling vector `v^k = c / ((X^k ⊙ K)ᵀ u^k)` of primal--dual BDRS. -/
def bdrsV (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) : κ → ℝ :=
  fun j ↦ c j / ∑ i, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsU C r c η k i
theorem bdrsV_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsV C r c η k =
      fun j ↦ c j / ∑ i, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsU C r c η k i := by rfl
@[simp, grind =] theorem bdrsV_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (j : κ) :
    bdrsV C r c η k j =
      c j / ∑ i, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsU C r c η k i := by rfl

/-- Matrix-vector form of the BDRS column scaling update `v^k = c / ((X^k ⊙ K)ᵀ *ᵥ u^k)`. -/
theorem bdrsV_eq_div_mulVec_transpose (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) :
    bdrsV C r c η k = c / ((bdrsX C r c η k ⊙ gibbsKernel C η)ᵀ *ᵥ bdrsU C r c η k) := by
  ext j; simp [bdrsV_apply, mulVec_apply_eq_sum]

/-- Bridge expressing the BDRS column update `bdrsV` via `Matrix.sinkhornUpdate`. -/
theorem bdrsV_eq_sinkhornUpdate (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsV C r c η k = (bdrsX C r c η k ⊙ gibbsKernel C η)ᵀ.sinkhornUpdate c (bdrsU C r c η k) := by
  rw [sinkhornUpdate_def, bdrsV_eq_div_mulVec_transpose]

theorem bdrsState_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsState C r c η (k + 1) =
      (of fun i j ↦
          bdrsU C r c η k i * (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsV C r c η k j,
        bdrsV C r c η k) := by rfl
@[simp, grind =] theorem bdrsX_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    bdrsX C r c η 0 = of fun _ _ ↦ 1 := by rfl
theorem bdrsX_zero_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (i : ι) (j : κ) :
    bdrsX C r c η 0 i j = 1 := by rfl
theorem bdrsX_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsX C r c η (k + 1) =
      of fun i j ↦
        bdrsU C r c η k i * (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsV C r c η k j := by
  rfl
theorem bdrsX_succ_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (i : ι)
    (j : κ) :
    bdrsX C r c η (k + 1) i j =
      bdrsU C r c η k i * (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsV C r c η k j := by
  rfl

/-- Diagonal-matrix form `X^{k+1} = \mathrm{diag}(u^k) (X^k ⊙ K) \mathrm{diag}(v^k)` of the
recursive BDRS primal update. -/
theorem bdrsX_succ_eq_diagonal_mul [DecidableEq ι] [DecidableEq κ] (C : Matrix ι κ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsX C r c η (k + 1) =
      diagonal (bdrsU C r c η k) * (bdrsX C r c η k ⊙ gibbsKernel C η) *
        diagonal (bdrsV C r c η k) := by
  ext i j; simp [bdrsX_succ_apply, diagonal_mul, mul_diagonal]

@[simp, grind =] theorem bdrsVPrev_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    bdrsVPrev C r c η 0 = fun _ ↦ 1 := by rfl
theorem bdrsVPrev_zero_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (j : κ) :
    bdrsVPrev C r c η 0 j = 1 := by rfl
@[simp, grind =] theorem bdrsVPrev_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) : bdrsVPrev C r c η (k + 1) = bdrsV C r c η k := by rfl
theorem bdrsVPrev_succ_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ)
    (j : κ) : bdrsVPrev C r c η (k + 1) j = bdrsV C r c η k j := by rfl

/-- Cumulative row scaling vector `a^k = ∏_{t=0}^k u^t` of BDRS. -/
def bdrsA (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (i : ι) : ℝ :=
  ∏ t ∈ Finset.range (k + 1), bdrsU C r c η t i
theorem bdrsA_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (i : ι) :
    bdrsA C r c η k i = ∏ t ∈ Finset.range (k + 1), bdrsU C r c η t i := by rfl
theorem bdrsA_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (i : ι) :
    bdrsA C r c η 0 i = bdrsU C r c η 0 i := by rw [bdrsA_def, Finset.prod_range_one]
theorem bdrsA_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (i : ι) :
    bdrsA C r c η (k + 1) i = bdrsA C r c η k i * bdrsU C r c η (k + 1) i := by
  rw [bdrsA_def, bdrsA_def, Finset.prod_range_succ]

/-- Shifted cumulative row scaling vector `a^{k-1} = ∏_{t=0}^{k-1} u^t`, with `a^{-1} = 1`. -/
def bdrsAPrev (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (i : ι) : ℝ :=
  ∏ t ∈ Finset.range k, bdrsU C r c η t i
theorem bdrsAPrev_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (i : ι) :
    bdrsAPrev C r c η k i = ∏ t ∈ Finset.range k, bdrsU C r c η t i := by rfl
@[simp, grind =] theorem bdrsAPrev_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    bdrsAPrev C r c η 0 = fun _ ↦ 1 := by ext i; simp [bdrsAPrev_def]
@[simp, grind =] theorem bdrsAPrev_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) : bdrsAPrev C r c η (k + 1) = bdrsA C r c η k := by rfl

/-- Step factorization `a^k = a^{k-1} ⊙ u^k` for the cumulative row scaling vector. -/
theorem bdrsA_eq_bdrsAPrev_mul_bdrsU (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (i : ι) :
    bdrsA C r c η k i = bdrsAPrev C r c η k i * bdrsU C r c η k i := by
  rw [bdrsA_def, bdrsAPrev_def, Finset.prod_range_succ]

/-- Cumulative column scaling vector `b^k = ∏_{t=0}^k v^t` of BDRS. -/
def bdrsB (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (j : κ) : ℝ :=
  ∏ t ∈ Finset.range (k + 1), bdrsV C r c η t j
theorem bdrsB_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (j : κ) :
    bdrsB C r c η k j = ∏ t ∈ Finset.range (k + 1), bdrsV C r c η t j := by rfl
theorem bdrsB_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (j : κ) :
    bdrsB C r c η 0 j = bdrsV C r c η 0 j := by rw [bdrsB_def, Finset.prod_range_one]
theorem bdrsB_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (j : κ) :
    bdrsB C r c η (k + 1) j = bdrsB C r c η k j * bdrsV C r c η (k + 1) j := by
  rw [bdrsB_def, bdrsB_def, Finset.prod_range_succ]

/-- Shifted cumulative column scaling vector `b^{k-1} = ∏_{t=0}^{k-1} v^t`, with `b^{-1} = 1`. -/
def bdrsBPrev (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (j : κ) : ℝ :=
  ∏ t ∈ Finset.range k, bdrsV C r c η t j
theorem bdrsBPrev_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (j : κ) :
    bdrsBPrev C r c η k j = ∏ t ∈ Finset.range k, bdrsV C r c η t j := by rfl
@[simp, grind =] theorem bdrsBPrev_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    bdrsBPrev C r c η 0 = fun _ ↦ 1 := by ext j; simp [bdrsBPrev_def]
@[simp, grind =] theorem bdrsBPrev_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) : bdrsBPrev C r c η (k + 1) = bdrsB C r c η k := by rfl

/-- Step factorization `b^k = b^{k-1} ⊙ v^k` for the cumulative column scaling vector. -/
theorem bdrsB_eq_bdrsBPrev_mul_bdrsV (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (j : κ) :
    bdrsB C r c η k j = bdrsBPrev C r c η k j * bdrsV C r c η k j := by
  rw [bdrsB_def, bdrsBPrev_def, Finset.prod_range_succ]

/-- Twice-shifted cumulative column scaling vector `b^{k-2} = ∏_{t=0}^{k-2} v^t`, with
`b^{-2} = b^{-1} = 1`. -/
def bdrsBPrev2 (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (j : κ) : ℝ :=
  ∏ t ∈ Finset.range (k - 1), bdrsV C r c η t j
theorem bdrsBPrev2_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) (j : κ) :
    bdrsBPrev2 C r c η k j = ∏ t ∈ Finset.range (k - 1), bdrsV C r c η t j := by rfl
@[simp, grind =] theorem bdrsBPrev2_zero (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    bdrsBPrev2 C r c η 0 = fun _ ↦ 1 := by ext j; simp [bdrsBPrev2_def]
theorem bdrsBPrev2_one (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    bdrsBPrev2 C r c η 1 = fun _ ↦ 1 := by ext j; simp [bdrsBPrev2_def]
@[simp, grind =] theorem bdrsBPrev2_succ (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) : bdrsBPrev2 C r c η (k + 1) = bdrsBPrev C r c η k := by rfl
theorem bdrsBPrev2_add_two (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsBPrev2 C r c η (k + 2) = bdrsB C r c η k := by rfl

/-- Factorization `b^{k-1} = b^{k-2} ⊙ v^{k-1}` relating the shifted cumulative column scalings to
the previous step scaling `v^{k-1}`. -/
theorem bdrsBPrev_eq_bdrsBPrev2_mul_bdrsVPrev (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) (k : ℕ) (j : κ) :
    bdrsBPrev C r c η k j = bdrsBPrev2 C r c η k j * bdrsVPrev C r c η k j := by
  cases k with
  | zero => simp
  | succ k => rw [bdrsBPrev_succ, bdrsBPrev2_succ, bdrsVPrev_succ, bdrsB_eq_bdrsBPrev_mul_bdrsV]

/-- **Non-recursive primal update (index-shifted entrywise form).** For all `k : ℕ`, the BDRS
primal matrix `X^k` satisfies `X^k_{ij} = a^{k-1}_i * (K^{\odot k})_{ij} * b^{k-1}_j`. -/
theorem bdrsX_eq_diag_hadamardPow_diag (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (i : ι) (j : κ) :
    bdrsX C r c η k i j =
      bdrsAPrev C r c η k i * hadamardPow (gibbsKernel C η) k i j * bdrsBPrev C r c η k j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bdrsX_succ_apply, ih, bdrsAPrev_succ, bdrsBPrev_succ, bdrsA_eq_bdrsAPrev_mul_bdrsU,
      bdrsB_eq_bdrsBPrev_mul_bdrsV, hadamardPow_succ, hadamard_apply]
    ring

/-- **Non-recursive primal update (index-shifted matrix form).** For all `k : ℕ`,
`X^k = \mathrm{diag}(a^{k-1}) K^{\odot k} \mathrm{diag}(b^{k-1})`. -/
theorem bdrsX_eq_diagonal_mul_hadamardPow [DecidableEq ι] [DecidableEq κ] (C : Matrix ι κ ℝ)
    (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsX C r c η k =
      diagonal (bdrsAPrev C r c η k) * hadamardPow (gibbsKernel C η) k *
        diagonal (bdrsBPrev C r c η k) := by
  ext i j; simp [bdrsX_eq_diag_hadamardPow_diag, diagonal_mul, mul_diagonal]

/-- Entrywise factorization of the intermediate core matrix
`X^k ⊙ K = \mathrm{diag}(a^{k-1}) K^{\odot (k + 1)} \mathrm{diag}(b^{k-1})`. -/
theorem bdrsX_hadamard_gibbsKernel_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (i : ι) (j : κ) :
    (bdrsX C r c η k ⊙ gibbsKernel C η) i j =
      bdrsAPrev C r c η k i * hadamardPow (gibbsKernel C η) (k + 1) i j *
        bdrsBPrev C r c η k j := by
  rw [hadamard_apply, bdrsX_eq_diag_hadamardPow_diag, hadamardPow_succ, hadamard_apply]; ring

/-- **Non-recursive primal update (entrywise form).** For all `k : ℕ`, the updated BDRS primal
matrix `X^{k+1}` satisfies `X^{k+1}_{ij} = a^k_i * (K^{\odot (k+1)})_{ij} * b^k_j`. -/
theorem bdrsX_succ_eq_diag_hadamardPow_diag (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (k : ℕ) (i : ι) (j : κ) :
    bdrsX C r c η (k + 1) i j =
      bdrsA C r c η k i * hadamardPow (gibbsKernel C η) (k + 1) i j * bdrsB C r c η k j := by
  simpa [bdrsAPrev_succ, bdrsBPrev_succ] using
    bdrsX_eq_diag_hadamardPow_diag C r c η (k + 1) i j

/-- **Non-recursive primal update (matrix form).** For all `k : ℕ`,
`X^{k+1} = \mathrm{diag}(a^k) K^{\odot (k + 1)} \mathrm{diag}(b^k)`. -/
theorem bdrsX_succ_eq_diagonal_mul_hadamardPow [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (k : ℕ) :
    bdrsX C r c η (k + 1) =
      diagonal (bdrsA C r c η k) * hadamardPow (gibbsKernel C η) (k + 1) *
        diagonal (bdrsB C r c η k) := by
  simpa [bdrsAPrev_succ, bdrsBPrev_succ] using
    bdrsX_eq_diagonal_mul_hadamardPow C r c η (k + 1)

section BDRSPositivity
variable [Nonempty ι] [Nonempty κ]

private theorem bdrsState_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) :
    (∀ i j, 0 < bdrsX C r c η k i j) ∧ (∀ j, 0 < bdrsVPrev C r c η k j) := by
  induction k with
  | zero => exact ⟨fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩
  | succ k ih =>
    rcases ih with ⟨hX, hvPrev⟩
    have hu : ∀ i, 0 < bdrsU C r c η k i := fun i ↦ by
      rw [bdrsU_apply]
      refine div_pos (hr i) (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
      exact mul_pos (mul_pos (hX i j) (gibbsKernel_pos C η i j)) (hvPrev j)
    have hv : ∀ j, 0 < bdrsV C r c η k j := fun j ↦ by
      rw [bdrsV_apply]
      refine div_pos (hc j) (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
      exact mul_pos (mul_pos (hX i j) (gibbsKernel_pos C η i j)) (hu i)
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · rw [bdrsX_succ_apply]
      exact mul_pos (mul_pos (hu i) (mul_pos (hX i j) (gibbsKernel_pos C η i j))) (hv j)
    · rw [bdrsVPrev_succ]; exact hv j

/-- Strict positivity of every entry of the BDRS primal matrix `bdrsX C r c η k`. -/
theorem bdrsX_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (i : ι) (j : κ) :
    0 < bdrsX C r c η k i j := (bdrsState_pos C hr hc η k).1 i j

/-- Strict positivity of the previous column scaling vector `bdrsVPrev C r c η k`. -/
theorem bdrsVPrev_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    0 < bdrsVPrev C r c η k j := (bdrsState_pos C hr hc η k).2 j

/-- Strict positivity of the step-`k` row scaling vector `bdrsU C r c η k`. -/
theorem bdrsU_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (i : ι) :
    0 < bdrsU C r c η k i := by
  rw [bdrsU_apply]
  refine div_pos (hr i) (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
  exact mul_pos (mul_pos (bdrsX_pos C hr hc η k i j) (gibbsKernel_pos C η i j))
    (bdrsVPrev_pos C hr hc η k j)

/-- Strict positivity of the step-`k` column scaling vector `bdrsV C r c η k`. -/
theorem bdrsV_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    0 < bdrsV C r c η k j := by
  rw [bdrsV_apply]
  refine div_pos (hc j) (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
  exact mul_pos (mul_pos (bdrsX_pos C hr hc η k i j) (gibbsKernel_pos C η i j))
    (bdrsU_pos C hr hc η k i)

/-- Strict positivity of the cumulative row scaling vector `bdrsA C r c η k`. -/
theorem bdrsA_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (i : ι) :
    0 < bdrsA C r c η k i := Finset.prod_pos fun t _ ↦ bdrsU_pos C hr hc η t i

/-- Strict positivity of the shifted cumulative row scaling vector `bdrsAPrev C r c η k`. -/
theorem bdrsAPrev_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (i : ι) :
    0 < bdrsAPrev C r c η k i := Finset.prod_pos fun t _ ↦ bdrsU_pos C hr hc η t i

/-- Strict positivity of the cumulative column scaling vector `bdrsB C r c η k`. -/
theorem bdrsB_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    0 < bdrsB C r c η k j := Finset.prod_pos fun t _ ↦ bdrsV_pos C hr hc η t j

/-- Strict positivity of the shifted cumulative column scaling vector `bdrsBPrev C r c η k`. -/
theorem bdrsBPrev_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    0 < bdrsBPrev C r c η k j := Finset.prod_pos fun t _ ↦ bdrsV_pos C hr hc η t j

/-- Strict positivity of the twice-shifted cumulative column scaling vector
`bdrsBPrev2 C r c η k`. -/
theorem bdrsBPrev2_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    0 < bdrsBPrev2 C r c η k j := Finset.prod_pos fun t _ ↦ bdrsV_pos C hr hc η t j

/-- **Column feasibility of BDRS iterates.** Every updated matrix `bdrsX C r c η (k + 1)` has
exact column sums equal to `c`. -/
theorem sum_bdrsX_succ_eq_col (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η : ℝ) (k : ℕ) (j : κ) :
    ∑ i, bdrsX C r c η (k + 1) i j = c j := by
  have hden : 0 < ∑ i, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsU C r c η k i :=
    Finset.sum_pos (fun i _ ↦
      mul_pos (mul_pos (bdrsX_pos C hr hc η k i j) (gibbsKernel_pos C η i j))
        (bdrsU_pos C hr hc η k i)) Finset.univ_nonempty
  simp_rw [bdrsX_succ_apply, ← Finset.sum_mul]
  rw [bdrsV_apply]
  have hcomm :
      (∑ i, bdrsU C r c η k i * (bdrsX C r c η k i j * gibbsKernel C η i j)) =
        ∑ i, (bdrsX C r c η k i j * gibbsKernel C η i j) * bdrsU C r c η k i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm, mul_div_cancel₀ _ hden.ne']

/-- **Exponential entrywise form of the non-recursive primal update.** For strictly positive
marginals and positive temperature `0 < η` on a nonempty finite grid,
`X^{k+1}_{ij} = Real.exp (Real.log a^k_i + Real.log b^k_j - ((k + 1) / η) * C_{ij})`. -/
theorem bdrsX_succ_apply_eq_exp (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hη : 0 < η) (k : ℕ) (i : ι) (j : κ) :
    bdrsX C r c η (k + 1) i j =
      Real.exp (Real.log (bdrsA C r c η k i) + Real.log (bdrsB C r c η k j) -
        ((k + 1 : ℝ) / η) * C i j) := by
  have ha : 0 < bdrsA C r c η k i := bdrsA_pos C hr hc η k i
  have hb : 0 < bdrsB C r c η k j := bdrsB_pos C hr hc η k j
  rw [bdrsX_succ_eq_diag_hadamardPow_diag, gibbsKernel_hadamardPow_succ_eq_invLinearTemp C hη k,
    gibbsKernel_apply, invLinearTemp_def]
  conv_lhs => rw [← Real.exp_log ha, ← Real.exp_log hb]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; rw [div_div_eq_mul_div]; ring

end BDRSPositivity
end BDRS

end Papers.arxiv_2609_33814
