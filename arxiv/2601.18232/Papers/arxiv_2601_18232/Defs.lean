module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# NFG, DE-NFG, and Cycle Index Foundations for arXiv:2601.18232

This module defines the normal factor graph (NFG) $\mathsf{N}(\boldsymbol{\theta})$ and
double-edge normal factor graph (DE-NFG) $\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta},
\boldsymbol{\epsilon})$ representations of complex-matrix permanents from Section 2 of
Zhou and Vontobel (`arXiv:2601.18232v1`), proves their partition-sum identities
($Z(\mathsf{N}(\boldsymbol{\theta})) = \mathrm{perm}(\boldsymbol{\theta})$,
$Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})) = |\mathrm{perm}(\boldsymbol{\theta})|^2$,
and $Z(\mathsf{N}_{\mathrm{DE}}(\mathbf{0}_n, \boldsymbol{\epsilon})) =
\mathrm{perm}(\boldsymbol{\epsilon})$), and defines the symmetric-group cycle index
$Z_n$ and auxiliary functions $\psi_n$ and $\Psi_n$ (Section 5).

## Main declarations

* `Papers.arxiv_2601_18232.nfgPartitionSum`: partition sum $Z(\mathsf{N}(\boldsymbol{\theta}))$.
* `Papers.arxiv_2601_18232.nfgPartitionSum_eq_permanent`:
  $Z(\mathsf{N}(\boldsymbol{\theta})) = \mathrm{perm}(\boldsymbol{\theta})$.
* `Papers.arxiv_2601_18232.denfgPartitionSum`:
  partition sum $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}, \boldsymbol{\epsilon}))$.
* `Papers.arxiv_2601_18232.denfgPartitionSum₀_eq_normSq_permanent`:
  $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})) = |\mathrm{perm}(\boldsymbol{\theta})|^2$.
* `Papers.arxiv_2601_18232.denfgPartitionSum_zero_eq_permanent`:
  $Z(\mathsf{N}_{\mathrm{DE}}(\mathbf{0}_n, \boldsymbol{\epsilon})) =
  \mathrm{perm}(\boldsymbol{\epsilon})$.
* `Papers.arxiv_2601_18232.cycleIndex`, `psiFun`, `PsiFun`: cycle index $Z_n$ and
  specialized functions $\psi_n(a, b, m, c)$ and $\Psi_n(a, b, m)$.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate

/-! ### Section 2: NFG and DE-NFG Representations -/

/-- Row-indexed expansion of the matrix permanent:
$\mathrm{perm}(M) = \sum_{\sigma \in \mathcal{S}_n} \prod_i M_{i, \sigma(i)}$. -/
lemma permanent_eq_sum_row {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) :
    M.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) := by
  change ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) i =
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i)
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp

/-- All-one $n \times n$ matrix over a ring `R`. -/
def allOneMatrix (n : ℕ) (R : Type*) [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ => 1

@[simp]
lemma allOneMatrix_apply {n : ℕ} {R : Type*} [One R] (i j : Fin n) :
    allOneMatrix n R i j = 1 := by rfl

/-- Left check node function $f^{\mathrm{L}}_i$ of $\mathsf{N}(\boldsymbol{\theta})$:
equals `1` if exactly one coordinate equals `1`, and `0` otherwise. -/
def leftCheck {n : ℕ} (x : Fin n → Fin 2) : ℂ :=
  if (Finset.univ.filter fun j => x j = 1).card = 1 then 1 else 0

lemma leftCheck_def {n : ℕ} (x : Fin n → Fin 2) :
    leftCheck x = if (Finset.univ.filter fun j => x j = 1).card = 1 then 1 else 0 := by rfl

/-- Right check node function $f^{\mathrm{R}}_j$ of $\mathsf{N}(\boldsymbol{\theta})$:
equals `1` if exactly one coordinate equals `1`, and `0` otherwise. -/
def rightCheck {n : ℕ} (x : Fin n → Fin 2) : ℂ :=
  if (Finset.univ.filter fun i => x i = 1).card = 1 then 1 else 0

lemma rightCheck_def {n : ℕ} (x : Fin n → Fin 2) :
    rightCheck x = if (Finset.univ.filter fun i => x i = 1).card = 1 then 1 else 0 := by rfl

lemma rightCheck_eq_leftCheck {n : ℕ} (x : Fin n → Fin 2) :
    rightCheck x = leftCheck x := by rfl

/-- Edge weight function $f_{i,j}(x^{\mathrm{L}}_{i,j}, x^{\mathrm{R}}_{i,j}) =
[x^{\mathrm{L}}_{i,j} = x^{\mathrm{R}}_{i,j}] \cdot w_{i,j}(x^{\mathrm{L}}_{i,j})$. -/
def edgeWeight (θ : ℂ) (xL xR : Fin 2) : ℂ :=
  if xL = xR then (if xL = 1 then θ else 1) else 0

lemma edgeWeight_def (θ : ℂ) (xL xR : Fin 2) :
    edgeWeight θ xL xR = if xL = xR then (if xL = 1 then θ else 1) else 0 := by rfl

@[simp]
lemma edgeWeight_zero_zero (θ : ℂ) : edgeWeight θ 0 0 = 1 := by
  simp [edgeWeight]

@[simp]
lemma edgeWeight_one_one (θ : ℂ) : edgeWeight θ 1 1 = θ := by
  simp [edgeWeight]

@[simp]
lemma edgeWeight_zero_one (θ : ℂ) : edgeWeight θ 0 1 = 0 := by
  simp [edgeWeight]

@[simp]
lemma edgeWeight_one_zero (θ : ℂ) : edgeWeight θ 1 0 = 0 := by
  simp [edgeWeight]

/-- Global function $g(\{x^{\mathrm{L}}_{i,j}, x^{\mathrm{R}}_{i,j}\})$ of
$\mathsf{N}(\boldsymbol{\theta})$. -/
def nfgGlobal {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (xL xR : Fin n → Fin n → Fin 2) : ℂ :=
  (∏ i : Fin n, leftCheck (xL i)) *
  (∏ i : Fin n, ∏ j : Fin n, edgeWeight (θ i j) (xL i j) (xR i j)) *
  (∏ j : Fin n, rightCheck (fun i => xR i j))

lemma nfgGlobal_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (xL xR : Fin n → Fin n → Fin 2) :
    nfgGlobal θ xL xR =
      (∏ i : Fin n, leftCheck (xL i)) *
      (∏ i : Fin n, ∏ j : Fin n, edgeWeight (θ i j) (xL i j) (xR i j)) *
      (∏ j : Fin n, rightCheck (fun i => xR i j)) := by rfl

/-- Partition sum $Z(\mathsf{N}(\boldsymbol{\theta}))$ of the NFG
$\mathsf{N}(\boldsymbol{\theta})$. -/
def nfgPartitionSum {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ xL : Fin n → Fin n → Fin 2, ∑ xR : Fin n → Fin n → Fin 2, nfgGlobal θ xL xR

lemma nfgPartitionSum_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    nfgPartitionSum θ =
      ∑ xL : Fin n → Fin n → Fin 2, ∑ xR : Fin n → Fin n → Fin 2, nfgGlobal θ xL xR := by rfl

/-- Permutation-matrix indicator configuration associated to $\sigma \in \mathcal{S}_n$. -/
def permConfig {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n → Fin n → Fin 2 :=
  fun i j => if j = σ i then 1 else 0

@[simp]
lemma permConfig_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permConfig σ i j = if j = σ i then 1 else 0 := by rfl

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma permConfig_injective {n : ℕ} :
    Function.Injective (permConfig (n := n)) := by
  intro σ τ h
  refine Equiv.ext fun i => ?_
  have hi : permConfig σ i (σ i) = permConfig τ i (σ i) := by rw [h]
  simp only [permConfig_apply, ↓reduceIte] at hi
  by_contra hne
  simp [hne] at hi

lemma leftCheck_permConfig {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    leftCheck (permConfig σ i) = 1 := by
  have hfilt : (Finset.univ.filter fun j => permConfig σ i j = 1) = {σ i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      permConfig_apply]
    by_cases h : j = σ i <;> simp [h]
  rw [leftCheck_def, hfilt]; simp

lemma rightCheck_permConfig {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    rightCheck (fun i => permConfig σ i j) = 1 := by
  have hfilt : (Finset.univ.filter fun i => permConfig σ i j = 1) = {σ.symm j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      permConfig_apply]
    constructor
    · intro h
      by_cases hj : j = σ i
      · exact σ.eq_symm_apply.mpr hj.symm
      · simp [hj] at h
    · intro hi
      subst hi
      simp
  rw [rightCheck_def, hfilt]; simp

private lemma nfgGlobal_permConfig {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin n)) :
    nfgGlobal θ (permConfig σ) (permConfig σ) = ∏ i : Fin n, θ i (σ i) := by
  rw [nfgGlobal_def]
  have hL : (∏ i : Fin n, leftCheck (permConfig σ i)) = 1 :=
    Finset.prod_eq_one fun i _ => leftCheck_permConfig σ i
  have hR : (∏ j : Fin n, rightCheck (fun i => permConfig σ i j)) = 1 :=
    Finset.prod_eq_one fun j _ => rightCheck_permConfig σ j
  rw [hL, hR, one_mul, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single (σ i)]
  · simp [permConfig_apply, edgeWeight_one_one]
  · intro j _ hj
    simp [permConfig_apply, hj, edgeWeight_zero_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma exists_perm_of_checks {n : ℕ} (x : Fin n → Fin n → Fin 2)
    (hL : ∀ i, (Finset.univ.filter fun j => x i j = 1).card = 1)
    (hR : ∀ j, (Finset.univ.filter fun i => x i j = 1).card = 1) :
    ∃ σ : Equiv.Perm (Fin n), x = permConfig σ := by
  have hL' : ∀ i, ∃! j, x i j = 1 := fun i => by
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hL i)
    refine ⟨j, ?_, ?_⟩
    · have : j ∈ Finset.univ.filter (fun j => x i j = 1) := by rw [hj]; simp
      exact (Finset.mem_filter.mp this).2
    · intro j' hj'
      have : j' ∈ Finset.univ.filter (fun j => x i j = 1) := Finset.mem_filter.mpr ⟨by simp, hj'⟩
      rw [hj, Finset.mem_singleton] at this
      exact this
  have hR' : ∀ j, ∃! i, x i j = 1 := fun j => by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hR j)
    refine ⟨i, ?_, ?_⟩
    · have : i ∈ Finset.univ.filter (fun i => x i j = 1) := by rw [hi]; simp
      exact (Finset.mem_filter.mp this).2
    · intro i' hi'
      have : i' ∈ Finset.univ.filter (fun i => x i j = 1) := Finset.mem_filter.mpr ⟨by simp, hi'⟩
      rw [hi, Finset.mem_singleton] at this
      exact this
  choose f hf hf_uniq using hL'
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    obtain ⟨i, _, hi_uniq⟩ := hR' (f i₂)
    have h1 : i₁ = i := hi_uniq i₁ (heq ▸ hf i₁)
    have h2 : i₂ = i := hi_uniq i₂ (hf i₂)
    exact h1.trans h2.symm
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  funext i j
  simp only [permConfig_apply]
  by_cases hj : j = σ i
  · subst hj; simpa [σ] using hf i
  · simp only [hj, ↓reduceIte]
    rcases fin2_eq_zero_or_one (x i j) with h0 | h1
    · exact h0
    · exfalso; exact hj (hf_uniq i j h1)

private lemma nfgGlobal_eq_zero_of_ne {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    {xL xR : Fin n → Fin n → Fin 2} (hne : xL ≠ xR) :
    nfgGlobal θ xL xR = 0 := by
  have ⟨i, j, hij⟩ : ∃ i j, xL i j ≠ xR i j := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i => funext fun j => hall i j)
  rw [nfgGlobal_def]
  have hprod : (∏ i' : Fin n, ∏ j' : Fin n, edgeWeight (θ i' j') (xL i' j') (xR i' j')) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [edgeWeight_def, hij]
  simp [hprod]

/-- Section 2 identity: $Z(\mathsf{N}(\boldsymbol{\theta})) =
\mathrm{perm}(\boldsymbol{\theta})$. -/
theorem nfgPartitionSum_eq_permanent {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    nfgPartitionSum θ = θ.permanent := by
  rw [nfgPartitionSum_def, permanent_eq_sum_row]
  have hdiag : ∀ xL : Fin n → Fin n → Fin 2,
      (∑ xR : Fin n → Fin n → Fin 2, nfgGlobal θ xL xR) = nfgGlobal θ xL xL := by
    intro xL
    refine Finset.sum_eq_single xL ?_ ?_
    · intro xR _ hne; exact nfgGlobal_eq_zero_of_ne θ (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hdiag]
  symm
  refine Finset.sum_of_injOn (fun σ => permConfig σ)
    (fun σ _ τ _ h => permConfig_injective h)
    (fun _ _ => Finset.mem_univ _)
    (fun x _ hx => ?_)
    (fun σ _ => (nfgGlobal_permConfig θ σ).symm)
  by_contra hne
  rw [nfgGlobal_def] at hne
  have hLprod : (∏ i : Fin n, leftCheck (x i)) ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  have hRprod : (∏ j : Fin n, rightCheck (fun i => x i j)) ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  have hL : ∀ i, (Finset.univ.filter fun j => x i j = 1).card = 1 := by
    intro i
    by_contra hi
    exact hLprod (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [leftCheck_def, hi]))
  have hR : ∀ j, (Finset.univ.filter fun i => x i j = 1).card = 1 := by
    intro j
    by_contra hj
    exact hRprod (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [rightCheck_def, hj]))
  obtain ⟨σ, rfl⟩ := exists_perm_of_checks x hL hR
  exact hx ⟨σ, Finset.mem_univ _, rfl⟩

/-- Left check node function $\tilde{f}^{\mathrm{L}}_i$ of
$\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}, \boldsymbol{\epsilon})$. -/
def deLeftCheck {n : ℕ} (x : Fin n → Fin 2 × Fin 2) : ℂ :=
  leftCheck (fun j => (x j).1) * leftCheck (fun j => (x j).2)

lemma deLeftCheck_def {n : ℕ} (x : Fin n → Fin 2 × Fin 2) :
    deLeftCheck x = leftCheck (fun j => (x j).1) * leftCheck (fun j => (x j).2) := by rfl

/-- Right check node function $\tilde{f}^{\mathrm{R}}_j$ of
$\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}, \boldsymbol{\epsilon})$. -/
def deRightCheck {n : ℕ} (x : Fin n → Fin 2 × Fin 2) : ℂ :=
  rightCheck (fun i => (x i).1) * rightCheck (fun i => (x i).2)

lemma deRightCheck_def {n : ℕ} (x : Fin n → Fin 2 × Fin 2) :
    deRightCheck x = rightCheck (fun i => (x i).1) * rightCheck (fun i => (x i).2) := by rfl

/-- Edge-weight matrix $\mathbf{W}_{i,j} = \begin{bmatrix} 1 & \overline{\theta} \\
\theta & |\theta|^2 + \epsilon \end{bmatrix}$ of $\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta},
\boldsymbol{\epsilon})$. -/
def deEdgeWeightMat (θ : ℂ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, star θ], ![θ, θ * star θ + (ε : ℂ)]]

@[simp]
lemma deEdgeWeightMat_zero_zero (θ : ℂ) (ε : ℝ) : deEdgeWeightMat θ ε 0 0 = 1 := by rfl

@[simp]
lemma deEdgeWeightMat_zero_one (θ : ℂ) (ε : ℝ) : deEdgeWeightMat θ ε 0 1 = star θ := by rfl

@[simp]
lemma deEdgeWeightMat_one_zero (θ : ℂ) (ε : ℝ) : deEdgeWeightMat θ ε 1 0 = θ := by rfl

@[simp]
lemma deEdgeWeightMat_one_one (θ : ℂ) (ε : ℝ) :
    deEdgeWeightMat θ ε 1 1 = θ * star θ + (ε : ℂ) := by rfl

lemma deEdgeWeightMat_one_one_normSq (θ : ℂ) (ε : ℝ) :
    deEdgeWeightMat θ ε 1 1 = ((‖θ‖ ^ 2 + ε : ℝ) : ℂ) := by
  simp only [deEdgeWeightMat_one_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_pow]

lemma deEdgeWeightMat_zero_eq_mul (θ : ℂ) (x x' : Fin 2) :
    deEdgeWeightMat θ 0 x x' = (if x = 1 then θ else 1) * (if x' = 1 then star θ else 1) := by
  fin_cases x <;> fin_cases x' <;> simp [deEdgeWeightMat]

/-- Edge weight function $\tilde{f}_{i,j}(\tilde{x}^{\mathrm{L}}_{i,j},
\tilde{x}^{\mathrm{R}}_{i,j})$ of
$\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}, \boldsymbol{\epsilon})$. -/
def deEdgeWeight (θ : ℂ) (ε : ℝ) (xL xR : Fin 2 × Fin 2) : ℂ :=
  if xL = xR then deEdgeWeightMat θ ε xL.1 xL.2 else 0

lemma deEdgeWeight_def (θ : ℂ) (ε : ℝ) (xL xR : Fin 2 × Fin 2) :
    deEdgeWeight θ ε xL xR = if xL = xR then deEdgeWeightMat θ ε xL.1 xL.2 else 0 := by rfl

lemma deEdgeWeight_zero_eq_mul (θ : ℂ) (xL xR : Fin 2 × Fin 2) :
    deEdgeWeight θ 0 xL xR = edgeWeight θ xL.1 xR.1 * edgeWeight (star θ) xL.2 xR.2 := by
  rcases xL with ⟨a, b⟩
  rcases xR with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [deEdgeWeight, edgeWeight, deEdgeWeightMat]

/-- Global function of $\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}, \boldsymbol{\epsilon})$. -/
def denfgGlobal {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (ε : Matrix (Fin n) (Fin n) ℝ)
    (xL xR : Fin n → Fin n → Fin 2 × Fin 2) : ℂ :=
  (∏ i : Fin n, deLeftCheck (xL i)) *
  (∏ i : Fin n, ∏ j : Fin n, deEdgeWeight (θ i j) (ε i j) (xL i j) (xR i j)) *
  (∏ j : Fin n, deRightCheck (fun i => xR i j))

lemma denfgGlobal_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (ε : Matrix (Fin n) (Fin n) ℝ)
    (xL xR : Fin n → Fin n → Fin 2 × Fin 2) :
    denfgGlobal θ ε xL xR =
      (∏ i : Fin n, deLeftCheck (xL i)) *
      (∏ i : Fin n, ∏ j : Fin n, deEdgeWeight (θ i j) (ε i j) (xL i j) (xR i j)) *
      (∏ j : Fin n, deRightCheck (fun i => xR i j)) := by rfl

/-- Partition sum $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}, \boldsymbol{\epsilon}))$. -/
def denfgPartitionSum {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (ε : Matrix (Fin n) (Fin n) ℝ) : ℂ :=
  ∑ xL : Fin n → Fin n → Fin 2 × Fin 2, ∑ xR : Fin n → Fin n → Fin 2 × Fin 2,
    denfgGlobal θ ε xL xR

lemma denfgPartitionSum_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (ε : Matrix (Fin n) (Fin n) ℝ) :
    denfgPartitionSum θ ε =
      ∑ xL : Fin n → Fin n → Fin 2 × Fin 2, ∑ xR : Fin n → Fin n → Fin 2 × Fin 2,
        denfgGlobal θ ε xL xR := by rfl

/-- Partition sum $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})) =
Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}, \mathbf{0}_n))$. -/
def denfgPartitionSum₀ {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  denfgPartitionSum θ 0

lemma denfgPartitionSum₀_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgPartitionSum₀ θ = denfgPartitionSum θ 0 := by rfl

/-- Real-valued partition sum $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})) =
|\mathrm{perm}(\boldsymbol{\theta})|^2 \in \mathbb{R}_{\ge 0}$. -/
noncomputable def denfgPartitionSumReal {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (denfgPartitionSum₀ θ).re

lemma denfgPartitionSumReal_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgPartitionSumReal θ = (denfgPartitionSum₀ θ).re := by rfl

private lemma denfgGlobal_zero_eq_mul {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (xL xR : Fin n → Fin n → Fin 2 × Fin 2) :
    denfgGlobal θ 0 xL xR =
      nfgGlobal θ (fun i j => (xL i j).1) (fun i j => (xR i j).1) *
      nfgGlobal (θ.map star) (fun i j => (xL i j).2) (fun i j => (xR i j).2) := by
  rw [denfgGlobal_def, nfgGlobal_def, nfgGlobal_def]
  simp only [deLeftCheck_def, deRightCheck_def, Matrix.zero_apply, deEdgeWeight_zero_eq_mul,
    Matrix.map_apply, Finset.prod_mul_distrib]
  ring

private lemma permanent_map_star {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    (θ.map star).permanent = star θ.permanent := by
  simp only [permanent_eq_sum_row, Matrix.map_apply, star_sum, star_prod]

private lemma sum_mat_prod_mul {n : ℕ}
    (F G : (Fin n → Fin n → Fin 2) → ℂ) :
    (∑ x : Fin n → Fin n → Fin 2 × Fin 2,
      F (fun i j => (x i j).1) * G (fun i j => (x i j).2)) =
    (∑ y : Fin n → Fin n → Fin 2, F y) * (∑ z : Fin n → Fin n → Fin 2, G z) := by
  let e : (Fin n → Fin n → Fin 2 × Fin 2) ≃
      (Fin n → Fin n → Fin 2) × (Fin n → Fin n → Fin 2) :=
    { toFun := fun x => (fun i j => (x i j).1, fun i j => (x i j).2)
      invFun := fun p i j => (p.1 i j, p.2 i j)
      left_inv := fun x => by funext i j; simp
      right_inv := fun p => by rcases p with ⟨a, b⟩; rfl }
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Section 2 identity: $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})) =
\mathrm{perm}(\boldsymbol{\theta}) \overline{\mathrm{perm}(\boldsymbol{\theta})}$. -/
theorem denfgPartitionSum₀_eq_mul_conj {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgPartitionSum₀ θ = θ.permanent * star θ.permanent := by
  rw [denfgPartitionSum₀_def, denfgPartitionSum_def]
  have hinner : ∀ xL : Fin n → Fin n → Fin 2 × Fin 2,
      (∑ xR : Fin n → Fin n → Fin 2 × Fin 2, denfgGlobal θ 0 xL xR) =
        (∑ xR1, nfgGlobal θ (fun i j => (xL i j).1) xR1) *
        (∑ xR2, nfgGlobal (θ.map star) (fun i j => (xL i j).2) xR2) := by
    intro xL
    simp_rw [denfgGlobal_zero_eq_mul]
    exact sum_mat_prod_mul
      (fun xR1 => nfgGlobal θ (fun i j => (xL i j).1) xR1)
      (fun xR2 => nfgGlobal (θ.map star) (fun i j => (xL i j).2) xR2)
  simp_rw [hinner]
  rw [sum_mat_prod_mul
    (fun xL1 => ∑ xR1, nfgGlobal θ xL1 xR1)
    (fun xL2 => ∑ xR2, nfgGlobal (θ.map star) xL2 xR2)]
  rw [← nfgPartitionSum_def, ← nfgPartitionSum_def,
    nfgPartitionSum_eq_permanent, nfgPartitionSum_eq_permanent, permanent_map_star]

/-- Section 2 identity: $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})) =
|\mathrm{perm}(\boldsymbol{\theta})|^2$. -/
theorem denfgPartitionSum₀_eq_normSq_permanent {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgPartitionSum₀ θ = ((‖θ.permanent‖ ^ 2 : ℝ) : ℂ) := by
  rw [denfgPartitionSum₀_eq_mul_conj, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem denfgPartitionSumReal_eq_normSq_permanent {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgPartitionSumReal θ = ‖θ.permanent‖ ^ 2 := by
  rw [denfgPartitionSumReal_def, denfgPartitionSum₀_eq_normSq_permanent, Complex.ofReal_re]

/-- Section 2 identity: $Z(\mathsf{N}_{\mathrm{DE}}(\mathbf{0}_n, \boldsymbol{\epsilon})) =
\mathrm{perm}(\boldsymbol{\epsilon})$. -/
theorem denfgPartitionSum_zero_eq_permanent {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) :
    denfgPartitionSum (0 : Matrix (Fin n) (Fin n) ℂ) ε = (ε.permanent : ℂ) := by
  rw [denfgPartitionSum_def, permanent_eq_sum_row]
  push_cast
  have hdiag : ∀ xL : Fin n → Fin n → Fin 2 × Fin 2,
      (∑ xR : Fin n → Fin n → Fin 2 × Fin 2, denfgGlobal 0 ε xL xR) =
        denfgGlobal 0 ε xL xL := by
    intro xL
    refine Finset.sum_eq_single xL ?_ ?_
    · intro xR _ hne
      have ⟨i, j, hij⟩ : ∃ i j, xL i j ≠ xR i j := by
        by_contra hall; push Not at hall
        exact hne (funext fun i => funext fun j => (hall i j).symm)
      rw [denfgGlobal_def]
      have hp : (∏ i' : Fin n, ∏ j' : Fin n,
          deEdgeWeight (0 : ℂ) (ε i' j') (xL i' j') (xR i' j')) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [deEdgeWeight_def, hij]
      simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hdiag]
  let diagPerm : Equiv.Perm (Fin n) → (Fin n → Fin n → Fin 2 × Fin 2) :=
    fun σ i j => (permConfig σ i j, permConfig σ i j)
  have hInj : Function.Injective diagPerm := by
    intro σ τ h
    apply permConfig_injective
    funext i j
    have hij := congrFun (congrFun h i) j
    exact congrArg Prod.fst hij
  symm
  refine Finset.sum_of_injOn diagPerm (fun σ _ τ _ h => hInj h)
    (fun _ _ => Finset.mem_univ _) (fun x _ hx => ?_) (fun σ _ => ?_)
  · by_contra hne
    rw [denfgGlobal_def] at hne
    have hLprod : (∏ i : Fin n, deLeftCheck (x i)) ≠ 0 := fun h0 => hne (by simp [h0])
    have hRprod : (∏ j : Fin n, deRightCheck (fun i => x i j)) ≠ 0 := fun h0 => hne (by simp [h0])
    have hEprod : (∏ i : Fin n, ∏ j : Fin n,
        deEdgeWeight (0 : ℂ) (ε i j) (x i j) (x i j)) ≠ 0 := fun h0 => hne (by simp [h0])
    have hEq : ∀ i j, (x i j).1 = (x i j).2 := by
      intro i j
      by_contra hij
      apply hEprod
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rcases hxij : x i j with ⟨a, b⟩
      rw [hxij] at hij
      fin_cases a <;> fin_cases b <;> simp_all [deEdgeWeight, deEdgeWeightMat]
    have hL : ∀ i, (Finset.univ.filter fun j => (x i j).1 = 1).card = 1 := by
      intro i
      by_contra hi
      exact hLprod (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [deLeftCheck_def, leftCheck_def, hi]))
    have hR : ∀ j, (Finset.univ.filter fun i => (x i j).1 = 1).card = 1 := by
      intro j
      by_contra hj
      exact hRprod (Finset.prod_eq_zero (Finset.mem_univ j)
        (by simp [deRightCheck_def, rightCheck_def, hj]))
    obtain ⟨σ, hσ⟩ := exists_perm_of_checks (fun i j => (x i j).1) hL hR
    refine hx ⟨σ, Finset.mem_univ _, ?_⟩
    funext i j
    refine Prod.ext ?_ ?_
    · exact (congrFun (congrFun hσ i) j).symm
    · rw [← hEq i j]; exact (congrFun (congrFun hσ i) j).symm
  · rw [denfgGlobal_def]
    have hL : (∏ i : Fin n, deLeftCheck (diagPerm σ i)) = 1 :=
      Finset.prod_eq_one fun i _ => by
        simp only [deLeftCheck_def, diagPerm, leftCheck_permConfig, mul_one]
    have hR : (∏ j : Fin n, deRightCheck (fun i => diagPerm σ i j)) = 1 :=
      Finset.prod_eq_one fun j _ => by
        simp only [deRightCheck_def, diagPerm, rightCheck_permConfig, mul_one]
    rw [hL, hR, one_mul, mul_one]
    symm
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_eq_single (σ i)]
    · simp [diagPerm, permConfig_apply, deEdgeWeight_def, deEdgeWeightMat]
    · intro j _ hj
      simp [diagPerm, permConfig_apply, hj, deEdgeWeight_def, deEdgeWeightMat]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 5: Cycle Counts, Cycle Index $Z_n$, $\psi_n$, and $\Psi_n$ -/

/-- Number $c_k(\sigma)$ of cycles of length $k$ in $\sigma \in \mathcal{S}_n$.
For $k = 1$, counts fixed points; for $k \ge 2$, counts multiplicity of $k$ in
`Equiv.Perm.cycleType σ`. -/
def cycleCount {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  if k = 1 then (Finset.univ.filter fun i : Fin n => σ i = i).card
  else σ.cycleType.count k

lemma cycleCount_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cycleCount 1 σ = (Finset.univ.filter fun i : Fin n => σ i = i).card := by
  simp [cycleCount]

lemma cycleCount_of_ne_one {n : ℕ} {k : ℕ} (hk : k ≠ 1) (σ : Equiv.Perm (Fin n)) :
    cycleCount k σ = σ.cycleType.count k := by
  simp [cycleCount, hk]

lemma cycleCount_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : cycleCount 0 σ = 0 := by
  rw [cycleCount_of_ne_one (by decide)]
  exact Multiset.count_eq_zero.mpr fun h =>
    absurd (Equiv.Perm.two_le_of_mem_cycleType h) (by omega)

/-- Number $c(\sigma)$ of nontrivial cycles (cycles of length $\ge 2$) of $\sigma$. -/
def nontrivialCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  σ.cycleType.card

lemma nontrivialCycleCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    nontrivialCycleCount σ = σ.cycleType.card := by rfl

lemma nontrivialCycleCount_eq_card_cycleFactorsFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    nontrivialCycleCount σ = σ.cycleFactorsFinset.card := by
  rw [nontrivialCycleCount_def, Equiv.Perm.cycleType_def, Multiset.card_map, Finset.card_def]

lemma cycleCount_conj {n : ℕ} (k : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    cycleCount k (τ * σ * τ⁻¹) = cycleCount k σ := by
  by_cases hk : k = 1
  · subst hk
    simp only [cycleCount_one]
    refine Finset.card_bij (fun i _ => τ⁻¹ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h1 : τ (σ (τ⁻¹ i)) = i := hi
      exact τ.injective (by simpa using h1)
    · intro i₁ _ i₂ _ h; exact τ⁻¹.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      change τ (σ (τ.symm (τ j))) = τ j
      rw [Equiv.symm_apply_apply, hj]
  · simp only [cycleCount_of_ne_one hk, Equiv.Perm.cycleType_conj]

lemma nontrivialCycleCount_conj {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    nontrivialCycleCount (τ * σ * τ⁻¹) = nontrivialCycleCount σ := by
  simp only [nontrivialCycleCount_def, Equiv.Perm.cycleType_conj]

lemma cycleCount_inv {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    cycleCount k σ⁻¹ = cycleCount k σ := by
  by_cases hk : k = 1
  · subst hk
    simp only [cycleCount_one]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by simpa using congrArg (⇑σ) h.symm,
      fun h => by simpa using congrArg (⇑(σ⁻¹)) h.symm⟩
  · simp [cycleCount_of_ne_one hk, Equiv.Perm.cycleType_inv]

lemma nontrivialCycleCount_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    nontrivialCycleCount σ⁻¹ = nontrivialCycleCount σ := by
  simp [nontrivialCycleCount_def, Equiv.Perm.cycleType_inv]

lemma nontrivialCycleCount_eq_sum_cycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    nontrivialCycleCount σ = ∑ k ∈ Finset.Icc 2 n, cycleCount k σ := by
  rw [nontrivialCycleCount_def]
  have hsub : ∀ m ∈ σ.cycleType, m ∈ Finset.Icc 2 n := by
    intro m hm
    refine Finset.mem_Icc.mpr ⟨Equiv.Perm.two_le_of_mem_cycleType hm, ?_⟩
    have hle : m ≤ σ.cycleType.sum := Multiset.le_sum_of_mem hm
    have hsum : σ.cycleType.sum = σ.support.card := Equiv.Perm.sum_cycleType σ
    have hcard : σ.support.card ≤ n := by simpa using σ.support.card_le_univ
    omega
  calc σ.cycleType.card
      = ∑ m ∈ σ.cycleType.toFinset, σ.cycleType.count m := by
        rw [Multiset.toFinset_sum_count_eq]
    _ = ∑ m ∈ Finset.Icc 2 n, σ.cycleType.count m := by
        refine Finset.sum_subset (fun m hm => hsub m (Multiset.mem_toFinset.mp hm)) ?_
        intro m _ hm
        exact Multiset.count_eq_zero.mpr (by simpa using hm)
    _ = ∑ k ∈ Finset.Icc 2 n, cycleCount k σ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [cycleCount_of_ne_one hk1]

lemma sum_mul_cycleCount_nontrivial {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ k ∈ Finset.Icc 2 n, k * cycleCount k σ = n - cycleCount 1 σ := by
  have hsub : ∀ m ∈ σ.cycleType, m ∈ Finset.Icc 2 n := by
    intro m hm
    refine Finset.mem_Icc.mpr ⟨Equiv.Perm.two_le_of_mem_cycleType hm, ?_⟩
    have hle : m ≤ σ.cycleType.sum := Multiset.le_sum_of_mem hm
    have hsum : σ.cycleType.sum = σ.support.card := Equiv.Perm.sum_cycleType σ
    have hcard : σ.support.card ≤ n := by simpa using σ.support.card_le_univ
    omega
  have hsum_eq : ∑ k ∈ Finset.Icc 2 n, k * cycleCount k σ = σ.cycleType.sum := by
    calc ∑ k ∈ Finset.Icc 2 n, k * cycleCount k σ
        = ∑ k ∈ Finset.Icc 2 n, σ.cycleType.count k * k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [cycleCount_of_ne_one hk1, mul_comm]
      _ = ∑ k ∈ σ.cycleType.toFinset, σ.cycleType.count k * k := by
          symm
          refine Finset.sum_subset (fun m hm => hsub m (Multiset.mem_toFinset.mp hm)) ?_
          intro m _ hm
          simp [Multiset.count_eq_zero.mpr (by simpa using hm)]
      _ = σ.cycleType.sum := by
          have hsum_add : ∀ (s : Finset ℕ) (f : ℕ → Multiset ℕ),
              (∑ k ∈ s, f k).sum = ∑ k ∈ s, (f k).sum := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp [Finset.sum_insert ha, ih]
          conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq σ.cycleType]
          rw [hsum_add]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul]
  rw [hsum_eq, Equiv.Perm.sum_cycleType, cycleCount_one]
  have hcompl : (Finset.univ.filter fun i : Fin n => σ i = i) = σ.supportᶜ := by
    ext i; simp [Equiv.Perm.mem_support]
  rw [hcompl, Finset.card_compl, Fintype.card_fin]
  have hle : σ.support.card ≤ n := by simpa using σ.support.card_le_univ
  omega

/-- Definition (Section 5, `main_long.tex:733`): Cycle index $Z_n$ of $\mathcal{S}_n$,
with $Z_0 = 1$. -/
noncomputable def cycleIndex (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  ((n.factorial : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin n), ∏ k ∈ Finset.Icc 1 n, (z k) ^ (cycleCount k σ)

lemma cycleIndex_def (n : ℕ) (z : ℕ → ℝ) :
    cycleIndex n z =
      ((n.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin n), ∏ k ∈ Finset.Icc 1 n, (z k) ^ (cycleCount k σ) := by rfl

@[simp]
lemma cycleIndex_zero (z : ℕ → ℝ) : cycleIndex 0 z = 1 := by
  simp [cycleIndex]

@[simp]
lemma cycleIndex_one (z : ℕ → ℝ) : cycleIndex 1 z = z 1 := by
  rw [cycleIndex_def]
  have h1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [h1]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Finset.prod_singleton]
  have hperm : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ => Subsingleton.elim σ 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
  · have hc : cycleCount 1 (1 : Equiv.Perm (Fin 1)) = 1 := by simp [cycleCount_one]
    simp [hc]
  · intro σ _ hne; exact absurd (hperm σ) hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Definition (Section 5, `main_long.tex:746`): Auxiliary function
$\psi_n(a, b, m, c) = (n!)^2 Z_n$ with $z_1 = a$ and $z_k = m b^k + c^k$ for $k \ge 2$. -/
noncomputable def psiFun (n : ℕ) (a b m c : ℝ) : ℝ :=
  ((n.factorial : ℝ) ^ 2) * cycleIndex n (fun k => if k = 1 then a else m * b ^ k + c ^ k)

lemma psiFun_def (n : ℕ) (a b m c : ℝ) :
    psiFun n a b m c =
      ((n.factorial : ℝ) ^ 2) *
        cycleIndex n (fun k => if k = 1 then a else m * b ^ k + c ^ k) := by rfl

/-- Definition (Section 5, `main_long.tex:746`): Auxiliary function
$\Psi_n(a, b, m) = (n!)^2 Z_n$ with $z_1 = a$ and $z_k = m b^k$ for $k \ge 2$. -/
noncomputable def PsiFun (n : ℕ) (a b m : ℝ) : ℝ :=
  ((n.factorial : ℝ) ^ 2) * cycleIndex n (fun k => if k = 1 then a else m * b ^ k)

lemma PsiFun_def (n : ℕ) (a b m : ℝ) :
    PsiFun n a b m =
      ((n.factorial : ℝ) ^ 2) *
        cycleIndex n (fun k => if k = 1 then a else m * b ^ k) := by rfl

@[simp]
lemma psiFun_zero (a b m c : ℝ) : psiFun 0 a b m c = 1 := by
  simp [psiFun]

@[simp]
lemma PsiFun_zero (a b m : ℝ) : PsiFun 0 a b m = 1 := by
  simp [PsiFun]

@[simp]
lemma psiFun_one (a b m c : ℝ) : psiFun 1 a b m c = a := by
  simp [psiFun]

@[simp]
lemma PsiFun_one (a b m : ℝ) : PsiFun 1 a b m = a := by
  simp [PsiFun]

lemma PsiFun_eq_psiFun_zero (n : ℕ) (a b m : ℝ) :
    PsiFun n a b m = psiFun n a b m 0 := by
  rw [PsiFun_def, psiFun_def]
  congr 1
  rw [cycleIndex_def, cycleIndex_def]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun k hk => ?_
  by_cases hk1 : k = 1
  · simp [hk1]
  · have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [hk1, zero_pow hk0]

lemma psiFun_eq_PsiFun_add_one (n : ℕ) (a b m : ℝ) :
    psiFun n a b m b = PsiFun n a b (m + 1) := by
  rw [psiFun_def, PsiFun_def]
  congr 1
  rw [cycleIndex_def, cycleIndex_def]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun k _ => ?_
  by_cases hk1 : k = 1
  · simp [hk1]
  · simp only [hk1, ↓reduceIte]
    ring

end

end Papers.arxiv_2601_18232
