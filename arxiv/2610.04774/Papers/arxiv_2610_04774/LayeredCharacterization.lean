module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matteo Nerini, Xuekang Liu, Bruno Clerckx, "Toward a Lean Formalization of Analog Computing with
Microwaves", arXiv:2610.04774 (v1), https://arxiv.org/abs/2610.04774. Original paper copyright (c)
2026 Matteo Nerini, Xuekang Liu, Bruno Clerckx, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_04774.Defs
public import Papers.arxiv_2610_04774.Scattering

import Mathlib.Data.Matrix.PEquiv

/-!
# Layered Characterization of Microwave Networks

This module formalizes Theorem 1 (`\label{the:1}`) and Section IV of Matteo Nerini, Xuekang Liu,
and Bruno Clerckx, *Toward a Lean Formalization of Analog Computing with Microwaves*
(`arXiv:2610.04774v1`), proving that an $n$-port microwave network is implementable with hybrid
couplers and phase shifters if and only if its transmission scattering matrix decomposes into a
layered cascade $\bar{\mathbf{S}} = \mathbf{P}_L \mathbf{D}_L \cdots \mathbf{P}_1 \mathbf{D}_1
\mathbf{P}_0$ of permutation matrices $\mathbf{P}_\ell$ and block-diagonal matrices
$\mathbf{D}_\ell$ built from $2 \times 2$ blocks and $1 \times 1$ phase shifts.

## Main declarations

* `Papers.«arxiv-2610.04774».block_eq_series`: three-stage series decomposition of a $2 \times 2$
  transmission block.
* `Papers.«arxiv-2610.04774».implementable_block`,
  `Papers.«arxiv-2610.04774».implementable_phaseDiagonal`,
  `Papers.«arxiv-2610.04774».implementable_blockDiagonal`,
  `Papers.«arxiv-2610.04774».implementable_if_layered`:
  sufficient condition of Theorem 1.
* `Papers.«arxiv-2610.04774».exists_layered_permutationNetwork`,
  `Papers.«arxiv-2610.04774».exists_layered_phaseShifter`,
  `Papers.«arxiv-2610.04774».exists_layered_interconnection`,
  `Papers.«arxiv-2610.04774».exists_layered_hybridCoupler`,
  `Papers.«arxiv-2610.04774».exists_layered_series`,
  `Papers.«arxiv-2610.04774».exists_layered_parallel`,
  `Papers.«arxiv-2610.04774».implementable_only_if_layered`:
  necessary condition of Theorem 1 by structural induction on `Implementable`.
* `Papers.«arxiv-2610.04774».implementable_iff_layered`:
  Theorem 1 (`\label{the:1}`, Section IV statement).
* `Papers.«arxiv-2610.04774».implementable_iff_layered_canonical`:
  Theorem 1 with all block and phase parameters in $[0, 2\pi)$.
* `Papers.«arxiv-2610.04774».implementable_iff_layeredAdjacent_canonical`,
  `Papers.«arxiv-2610.04774».isMatched_isReciprocal_implementable_iff_exists_layered`:
  literal Section II-B Theorem 1 (`\label{the:1}`, `\label{eq:Dell}`) using adjacent-port blocks,
  canonical $[0, 2\pi)$ phases, and the full $2n \times 2n$ scattering matrix.

## Source correspondence

* Section IV (`main.tex`, lines 396–446): `block_eq_series`, `implementable_if_layered`,
  `implementable_only_if_layered`, `implementable_iff_layered`.
* Section II-B (`main.tex`, Theorem 1 `\label{the:1}`, `\label{eq:theor}`–`\label{eq:Dellc}`) and
  Section IV port-ordering remark (lines 365–366): `implementable_iff_layered_canonical`,
  `blockDiagonalAdjacent_eq_reindex_blockDiagonal`, `implementable_iff_layeredAdjacent_canonical`,
  `isMatched_isReciprocal_implementable_iff_exists_layered`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_04774

/-! ### Section IV-A: Sufficient Condition (`implementable_if_layered`) -/

/-- A $2 \times 2$ block with parameters $\theta_{11} = \pi / 2$ and $\theta_{12} = \theta_{21} = 0$
coincides with the hybrid coupler transmission matrix. -/
lemma block_pi_div_two_zero_zero :
    block (Real.pi / 2) 0 0 = hybridCoupler := by
  have hpi : ((Real.pi : ℂ) - (Real.pi : ℂ) / 2) * Complex.I =
      (Real.pi : ℂ) / 2 * Complex.I := by ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Complex.exp_pi_div_two_mul_I]
  · simp
  · simp
  · simp [hpi, Complex.exp_pi_div_two_mul_I]

@[simp]
private lemma parallel_one_zero_zero (A B : Network 1) :
    parallel A B 0 0 = A 0 0 :=
  parallel_castAdd_castAdd A B 0 0

@[simp]
private lemma parallel_one_zero_one (A B : Network 1) :
    parallel A B 0 1 = 0 :=
  parallel_castAdd_natAdd A B 0 0

@[simp]
private lemma parallel_one_one_zero (A B : Network 1) :
    parallel A B 1 0 = 0 :=
  parallel_natAdd_castAdd A B 0 0

@[simp]
private lemma parallel_one_one_one (A B : Network 1) :
    parallel A B 1 1 = B 0 0 :=
  parallel_natAdd_natAdd A B 0 0

@[simp]
private lemma sum_fin_one_add_one {α : Type*} [AddCommMonoid α] (f : Fin (1 + 1) → α) :
    ∑ i : Fin (1 + 1), f i = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- Each $2 \times 2$ block decomposes as a three-stage series cascade: the parallel connection of
a phase shifter and an interconnection, followed by a hybrid coupler, followed by the parallel
connection of two phase shifters (Section IV, lines 406–407). -/
lemma block_eq_series (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    block θ₁₁ θ₁₂ θ₂₁ =
      series
        (parallel (phaseShifter (θ₁₁ - θ₁₂ - Real.pi / 2)) interconnection)
        (series hybridCoupler
          (parallel (phaseShifter θ₁₂)
            (phaseShifter (θ₂₁ - θ₁₁ + θ₁₂ + Real.pi / 2)))) := by
  have h00 :
      Complex.exp ((θ₁₂ : ℂ) * Complex.I) *
        (Complex.I *
          Complex.exp (((θ₁₁ - θ₁₂ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((θ₁₁ : ℂ) * Complex.I) := by
    calc
      Complex.exp ((θ₁₂ : ℂ) * Complex.I) *
          (Complex.I *
            Complex.exp (((θ₁₁ - θ₁₂ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((θ₁₂ : ℂ) * Complex.I) *
          (Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) *
            Complex.exp (((θ₁₁ - θ₁₂ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.exp_pi_div_two_mul_I]
      _ = Complex.exp ((θ₁₁ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
  have h10 :
      Complex.exp (((θ₂₁ - θ₁₁ + θ₁₂ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((θ₁₁ - θ₁₂ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ₂₁ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h11 :
      Complex.exp (((θ₂₁ - θ₁₁ + θ₁₂ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.I =
        Complex.exp (((Real.pi : ℂ) - θ₁₁ + θ₁₂ + θ₂₁) * Complex.I) := by
    calc
      Complex.exp (((θ₂₁ - θ₁₁ + θ₁₂ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) * Complex.I =
        Complex.exp (((θ₂₁ - θ₁₁ + θ₁₂ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) := by
        rw [Complex.exp_pi_div_two_mul_I]
      _ = Complex.exp (((Real.pi : ℂ) - θ₁₁ + θ₁₂ + θ₂₁) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
  ext i j
  change block θ₁₁ θ₁₂ θ₂₁ i j =
    (series
      (parallel (phaseShifter (θ₁₁ - θ₁₂ - Real.pi / 2)) interconnection)
      (series hybridCoupler
        (parallel (phaseShifter θ₁₂)
          (phaseShifter (θ₂₁ - θ₁₁ + θ₁₂ + Real.pi / 2)))) : Network 2) i j
  fin_cases i <;> fin_cases j <;>
    simp only [series_def, Matrix.mul_apply, sum_fin_one_add_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, block_zero_zero, block_zero_one, block_one_zero, block_one_one,
      hybridCoupler_zero_zero, hybridCoupler_zero_one, hybridCoupler_one_zero,
      hybridCoupler_one_one, parallel_one_zero_zero, parallel_one_zero_one,
      parallel_one_one_zero, parallel_one_one_one, phaseShifter_apply, interconnection_apply,
      add_zero, zero_add, mul_zero, zero_mul, mul_one]
  · rw [← h00]
    ring
  · ring
  · rw [← h10]
    ring
  · rw [← h11]
    ring

/-- Every $2 \times 2$ block $\mathbf{D}_{\ell,c}$ is implementable with hybrid couplers and phase
shifters. -/
theorem implementable_block (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    Implementable (block θ₁₁ θ₁₂ θ₂₁) := by
  rw [block_eq_series]
  exact Implementable.series
    (Implementable.parallel (Implementable.ps _) Implementable.ic)
    (Implementable.series Implementable.hc
      (Implementable.parallel (Implementable.ps _) (Implementable.ps _)))

private lemma phaseDiagonal_succ {n : ℕ} (φ : Fin (n + 1) → ℝ) :
    phaseDiagonal φ =
      parallel (phaseDiagonal (fun i : Fin n ↦ φ i.castSucc))
        (phaseShifter (φ (Fin.last n))) := by
  have hne (a : Fin n) (b : Fin 1) : Fin.castAdd 1 a ≠ Fin.natAdd n b := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with i | i <;> rcases y with j | j
  · simp only [finSumFinEquiv_apply_left, parallel_castAdd_castAdd]
    by_cases hij : i = j
    · subst hij
      simp only [phaseDiagonal_apply_same]
      rfl
    · have hij' : Fin.castAdd 1 i ≠ Fin.castAdd 1 j := fun h ↦ hij (Fin.castAdd_injective _ _ h)
      rw [phaseDiagonal_apply_ne _ hij', phaseDiagonal_apply_ne _ hij]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, parallel_castAdd_natAdd]
    exact phaseDiagonal_apply_ne φ (hne i j)
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, parallel_natAdd_castAdd]
    exact phaseDiagonal_apply_ne φ (hne j i).symm
  · simp only [finSumFinEquiv_apply_right, parallel_natAdd_natAdd]
    fin_cases i
    fin_cases j
    have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by
      ext
      simp
    simp [hlast]

/-- Every $n \times n$ diagonal matrix of phases is implementable with hybrid couplers and phase
shifters. -/
theorem implementable_phaseDiagonal {n : ℕ} (φ : Fin n → ℝ) :
    Implementable (phaseDiagonal φ) := by
  induction n with
  | zero =>
    have h0 : phaseDiagonal φ = (1 : Network 0) := by
      ext i
      exact Fin.elim0 i
    rw [h0]
    exact implementable_one 0
  | succ n ih =>
    rw [phaseDiagonal_succ]
    exact Implementable.parallel (ih _) (Implementable.ps _)

private def finTwoProdOneEquiv : Fin 2 × Fin 1 ≃ Fin 2 where
  toFun p := p.1
  invFun i := (i, 0)
  left_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases j
    rfl
  right_inv _ := rfl

private def splitBlockEquiv (C : ℕ) : Fin 2 × Fin (C + 1) ≃ Fin (2 * C + 2) :=
  ((Equiv.prodCongr (Equiv.refl (Fin 2)) finSumFinEquiv.symm).trans
    (Equiv.prodSumDistrib (Fin 2) (Fin C) (Fin 1))).trans
    ((Equiv.sumCongr finProdFinEquiv finTwoProdOneEquiv).trans finSumFinEquiv)

private lemma reindex_splitBlockEquiv_blockDiagonal (C : ℕ) (B : Fin (C + 1) → Network 2) :
    Matrix.reindex (splitBlockEquiv C) (splitBlockEquiv C) (Matrix.blockDiagonal B) =
      parallel
        (Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.blockDiagonal (fun c : Fin C ↦ B c.castSucc)))
        (B (Fin.last C)) := by
  have hInl (i : Fin 2) (c : Fin C) :
      (splitBlockEquiv C).symm (Fin.castAdd 2 (finProdFinEquiv (i, c))) =
        (i, c.castSucc) := by
    simp [splitBlockEquiv, finTwoProdOneEquiv]
    rfl
  have hInr (i : Fin 2) :
      (splitBlockEquiv C).symm (Fin.natAdd (2 * C) i) =
        (i, Fin.last C) := by
    ext
    · simp [splitBlockEquiv, finTwoProdOneEquiv]
    · simp [splitBlockEquiv, finTwoProdOneEquiv]
  have hne (c : Fin C) : c.castSucc ≠ Fin.last C := Fin.castSucc_ne_last c
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with x | i <;> rcases y with y | j
  · obtain ⟨⟨i, c₁⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j, c₂⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp [hInl, Matrix.blockDiagonal_apply]
  · obtain ⟨⟨i, c₁⟩, rfl⟩ := finProdFinEquiv.surjective x
    simp [hInl, hInr, Matrix.blockDiagonal_apply, hne]
  · obtain ⟨⟨j, c₂⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp [hInl, hInr, Matrix.blockDiagonal_apply, (hne c₂).symm]
  · simp [hInr, Matrix.blockDiagonal_apply]

private theorem implementable_reindex_blockDiagonal :
    ∀ (C : ℕ) (B : Fin C → Network 2),
      (∀ c, Implementable (B c)) →
      Implementable (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal B))
  | 0, B, _ => by
    have h0 :
        Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal B) =
          (1 : Network (2 * 0)) := by
      ext i
      exact Fin.elim0 i
    rw [h0]
    exact implementable_one 0
  | C + 1, B, hB => by
    have hPar :
        Implementable
          (Matrix.reindex (splitBlockEquiv C) (splitBlockEquiv C) (Matrix.blockDiagonal B)) := by
      rw [reindex_splitBlockEquiv_blockDiagonal]
      exact Implementable.parallel
        (implementable_reindex_blockDiagonal C (fun c ↦ B c.castSucc) (fun c ↦ hB c.castSucc))
        (hB (Fin.last C))
    have hEq :
        Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal B) =
          Matrix.reindex ((splitBlockEquiv C).symm.trans finProdFinEquiv)
            ((splitBlockEquiv C).symm.trans finProdFinEquiv)
            (Matrix.reindex (splitBlockEquiv C) (splitBlockEquiv C) (Matrix.blockDiagonal B)) := by
      ext i j
      simp
    rw [hEq]
    exact Implementable.reindex_equiv
      ((splitBlockEquiv C).symm.trans finProdFinEquiv) (by ring) hPar

/-- Every $(2C + S) \times (2C + S)$ layer block-diagonal matrix $\mathbf{D}_\ell$ is implementable
with hybrid couplers and phase shifters. -/
theorem implementable_blockDiagonal {C S : ℕ}
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (φ : Fin S → ℝ) :
    Implementable (blockDiagonal θ₁₁ θ₁₂ θ₂₁ φ) := by
  rw [blockDiagonal_def]
  exact Implementable.parallel
    (implementable_reindex_blockDiagonal C _ (fun c ↦ implementable_block (θ₁₁ c) (θ₁₂ c) (θ₂₁ c)))
    (implementable_phaseDiagonal φ)

/-- Sufficient condition of Theorem 1: every layered microwave network is implementable with hybrid
couplers and phase shifters. -/
theorem implementable_if_layered {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) (layers : List (Layer n)) :
    Implementable (layered σ₀ layers) := by
  induction layers with
  | nil =>
    rw [layered_nil]
    exact Implementable.pn σ₀
  | cons layer layers ih =>
    simp only [layered_cons]
    exact ((Implementable.pn layer.σ).mul
      ((implementable_blockDiagonal layer.θ₁₁ layer.θ₁₂ layer.θ₂₁ layer.φ).reindex_finCongr
        layer.size)).mul ih

/-! ### Section IV-B: Necessary Condition (`implementable_only_if_layered`) and Theorem 1 -/

/-- A permutation network is a layered network with zero layers. -/
theorem exists_layered_permutationNetwork {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ σ₀ : Equiv.Perm (Fin n), ∃ layers : List (Layer n),
      permutationNetwork σ = layered σ₀ layers :=
  ⟨σ, [], (layered_nil σ).symm⟩

/-- A phase shifter is a layered network with a single layer containing one phase shift and zero
$2 \times 2$ blocks. -/
theorem exists_layered_phaseShifter (φ : ℝ) :
    ∃ σ₀ : Equiv.Perm (Fin 1), ∃ layers : List (Layer 1),
      phaseShifter φ = layered σ₀ layers := by
  refine ⟨1, [⟨0, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ φ, rfl, 1⟩], ?_⟩
  rw [layered_cons, layered_nil]
  ext i j
  fin_cases i
  fin_cases j
  simp only [permutationNetwork_one, Matrix.one_mul, Matrix.mul_one, Matrix.reindex_apply,
    Matrix.submatrix_apply, finCongr_refl, Equiv.refl_symm, Equiv.refl_apply,
    blockDiagonal_def, phaseShifter_apply]
  rw [← phaseDiagonal_apply_same (fun _ : Fin 1 ↦ φ) 0]
  exact (parallel_natAdd_natAdd _ (phaseDiagonal (fun _ : Fin 1 ↦ φ)) 0 0).symm

/-- An interconnection is a layered network, as a phase shifter with zero phase shift. -/
theorem exists_layered_interconnection :
    ∃ σ₀ : Equiv.Perm (Fin 1), ∃ layers : List (Layer 1),
      interconnection = layered σ₀ layers := by
  rw [← phaseShifter_zero]
  exact exists_layered_phaseShifter 0

/-- A hybrid coupler is a layered network with a single layer containing one $2 \times 2$ block
with parameters $(\pi / 2, 0, 0)$ and zero phase shifts. -/
theorem exists_layered_hybridCoupler :
    ∃ σ₀ : Equiv.Perm (Fin 2), ∃ layers : List (Layer 2),
      hybridCoupler = layered σ₀ layers := by
  refine ⟨1, [⟨1, 0, fun _ ↦ Real.pi / 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, rfl, 1⟩], ?_⟩
  rw [layered_cons, layered_nil]
  ext i j
  simp only [permutationNetwork_one, Matrix.one_mul, Matrix.mul_one, Matrix.reindex_apply,
    Matrix.submatrix_apply, finCongr_refl, Equiv.refl_symm, Equiv.refl_apply]
  have hi : (i : Fin (2 * 1 + 0)) = Fin.castAdd 0 i := rfl
  have hj : (j : Fin (2 * 1 + 0)) = Fin.castAdd 0 j := rfl
  rw [← block_pi_div_two_zero_zero, blockDiagonal_def, hi, hj, parallel_castAdd_castAdd]
  fin_cases i <;> fin_cases j <;> rfl

/-- Multiplying a layered network on the right by a permutation network absorbs the permutation
into the initial permutation $\sigma_0$. -/
theorem layered_mul_permutationNetwork {n : ℕ}
    (σ₀ τ : Equiv.Perm (Fin n)) (layers : List (Layer n)) :
    layered σ₀ layers * permutationNetwork τ = layered (τ * σ₀) layers := by
  induction layers with
  | nil =>
    simp [← permutationNetwork_mul]
  | cons layer layers ih =>
    simp [layered_cons, Matrix.mul_assoc, ih]

/-- Multiplying a layered network on the left by a permutation network absorbs the permutation into
the head layer (or into $\sigma_0$ if there are no layers). -/
theorem permutationNetwork_mul_layered {n : ℕ}
    (τ σ₀ : Equiv.Perm (Fin n)) (layers : List (Layer n)) :
    ∃ σ₀' : Equiv.Perm (Fin n), ∃ layers' : List (Layer n),
      permutationNetwork τ * layered σ₀ layers = layered σ₀' layers' := by
  cases layers with
  | nil =>
    refine ⟨σ₀ * τ, [], ?_⟩
    simp [← permutationNetwork_mul]
  | cons layer layers =>
    refine ⟨σ₀, { layer with σ := layer.σ * τ } :: layers, ?_⟩
    simp [layered_cons, ← Matrix.mul_assoc, ← permutationNetwork_mul]

/-- The matrix product of two layered networks is a layered network. -/
theorem layered_mul_layered {n : ℕ}
    (σB : Equiv.Perm (Fin n)) (layersB : List (Layer n))
    (σA : Equiv.Perm (Fin n)) (layersA : List (Layer n)) :
    ∃ σ₀ : Equiv.Perm (Fin n), ∃ layers : List (Layer n),
      layered σB layersB * layered σA layersA = layered σ₀ layers := by
  induction layersB with
  | nil =>
    simpa using permutationNetwork_mul_layered σB σA layersA
  | cons layer layersB ih =>
    obtain ⟨σ₀, layers, hEq⟩ := ih
    refine ⟨σ₀, layer :: layers, ?_⟩
    simp [layered_cons, Matrix.mul_assoc, ← hEq]

/-- The series connection of two layered networks is a layered network. -/
theorem exists_layered_series {n : ℕ} {A B : Network n}
    (hA : ∃ σ₀ layers, A = layered σ₀ layers)
    (hB : ∃ σ₀ layers, B = layered σ₀ layers) :
    ∃ σ₀ : Equiv.Perm (Fin n), ∃ layers : List (Layer n),
      series A B = layered σ₀ layers := by
  rcases hA with ⟨σA, layersA, rfl⟩
  rcases hB with ⟨σB, layersB, rfl⟩
  rw [series_def]
  exact layered_mul_layered σB layersB σA layersA

/-- Reindexing a layered network along an equivalence `e : Fin n ≃ Fin k` (with `h : n = k`)
produces a layered network. -/
theorem exists_layered_reindex_equiv {n k : ℕ} (e : Fin n ≃ Fin k) (h : n = k)
    (σ₀ : Equiv.Perm (Fin n)) (layers : List (Layer n)) :
    ∃ σ₀' : Equiv.Perm (Fin k), ∃ layers' : List (Layer k),
      Matrix.reindex e e (layered σ₀ layers) = layered σ₀' layers' := by
  subst h
  have hEq :
      Matrix.reindex e e (layered σ₀ layers) =
        permutationNetwork e⁻¹ * (layered σ₀ layers * permutationNetwork e) := by
    rw [permutationNetwork_def, permutationNetwork_def, ← Matrix.mul_assoc,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    rfl
  rw [hEq, layered_mul_permutationNetwork]
  exact permutationNetwork_mul_layered e⁻¹ (e * σ₀) layers

private lemma parallel_assoc {a b c : ℕ} (A : Network a) (B : Network b) (C : Network c) :
    parallel (parallel A B) C =
      Matrix.reindex (finCongr (Nat.add_assoc a b c).symm)
        (finCongr (Nat.add_assoc a b c).symm) (parallel A (parallel B C)) := by
  have hL (i : Fin a) :
      Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.castAdd b i)) =
        Fin.castAdd (b + c) i := by
    ext; simp
  have hM (i : Fin b) :
      Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.natAdd a i)) =
        Fin.natAdd a (Fin.castAdd c i) := by
    ext; simp
  have hR (i : Fin c) :
      Fin.cast (Nat.add_assoc a b c) (Fin.natAdd (a + b) i) =
        Fin.natAdd a (Fin.natAdd b i) := by
    ext; simp [Nat.add_assoc]
  ext x y
  obtain ⟨x', rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y', rfl⟩ := finSumFinEquiv.surjective y
  rcases x' with xab | xc <;> rcases y' with yab | yc
  · obtain ⟨xa | xb, rfl⟩ := finSumFinEquiv.surjective xab <;>
      obtain ⟨ya | yb, rfl⟩ := finSumFinEquiv.surjective yab <;>
      simp [hL, hM]
  · obtain ⟨xa | xb, rfl⟩ := finSumFinEquiv.surjective xab <;>
      simp [hL, hM, hR]
  · obtain ⟨ya | yb, rfl⟩ := finSumFinEquiv.surjective yab <;>
      simp [hL, hM, hR]
  · simp [hR]

private lemma parallel_phaseDiagonal_one {S : ℕ} (φ : Fin S → ℝ) (m : ℕ) :
    parallel (phaseDiagonal φ) (1 : Network m) =
      phaseDiagonal (fun s : Fin (S + m) ↦ (finSumFinEquiv.symm s).elim φ 0) := by
  have hne (a : Fin S) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd S b := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with i | i <;> rcases y with j | j
  · simp only [finSumFinEquiv_apply_left, parallel_castAdd_castAdd]
    by_cases hij : i = j
    · subst hij
      have hsymm : finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i :=
        finSumFinEquiv.symm_apply_apply (Sum.inl i)
      simp [hsymm]
    · have hij' : Fin.castAdd m i ≠ Fin.castAdd m j := fun h ↦ hij (Fin.castAdd_injective _ _ h)
      rw [phaseDiagonal_apply_ne _ hij, phaseDiagonal_apply_ne _ hij']
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, parallel_castAdd_natAdd]
    exact (phaseDiagonal_apply_ne _ (hne i j)).symm
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, parallel_natAdd_castAdd]
    exact (phaseDiagonal_apply_ne _ (hne j i).symm).symm
  · simp only [finSumFinEquiv_apply_right, parallel_natAdd_natAdd]
    by_cases hij : i = j
    · subst hij
      have hsymm : finSumFinEquiv.symm (Fin.natAdd S i) = Sum.inr i :=
        finSumFinEquiv.symm_apply_apply (Sum.inr i)
      simp [hsymm]
    · have hij' : Fin.natAdd S i ≠ Fin.natAdd S j := fun h ↦ hij (Fin.natAdd_injective _ _ h)
      rw [phaseDiagonal_apply_ne _ hij']
      simp [hij]

/-- Extend a layer `l : Layer n` on the right with `m` zero phase shifts to obtain a layer of size
`n + m`. -/
def Layer.extendRight {n : ℕ} (m : ℕ) (l : Layer n) : Layer (n + m) where
  C := l.C
  S := l.S + m
  θ₁₁ := l.θ₁₁
  θ₁₂ := l.θ₁₂
  θ₂₁ := l.θ₂₁
  φ := fun s ↦ (finSumFinEquiv.symm s).elim l.φ 0
  size := by have := l.size; omega
  σ := finSumFinEquiv.symm.permCongr.symm (Equiv.Perm.sumCongr l.σ 1)

private lemma parallel_layer_blockDiagonal {n : ℕ} (m : ℕ) (l : Layer n) :
    parallel
      (Matrix.reindex (finCongr l.size) (finCongr l.size)
        (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ))
      (1 : Network m) =
      Matrix.reindex (finCongr (l.extendRight m).size) (finCongr (l.extendRight m).size)
        (blockDiagonal (l.extendRight m).θ₁₁ (l.extendRight m).θ₁₂
          (l.extendRight m).θ₂₁ (l.extendRight m).φ) := by
  have hRefl {k : ℕ} (M : Network k) :
      Matrix.reindex (finCongr (rfl : k = k)) (finCongr (rfl : k = k)) M = M := by
    ext i j
    rfl
  rcases l with ⟨C, S, θ₁₁, θ₁₂, θ₂₁, φ, size, σ⟩
  subst size
  dsimp only [Layer.extendRight]
  rw [hRefl, blockDiagonal_def, blockDiagonal_def, ← parallel_phaseDiagonal_one φ m, parallel_assoc]
  rfl

/-- The parallel connection of a layered network with an identity network on the right is a layered
network. -/
theorem parallel_layered_one {n m : ℕ} (σ₀ : Equiv.Perm (Fin n)) (layers : List (Layer n)) :
    parallel (layered σ₀ layers) (1 : Network m) =
      layered (finSumFinEquiv.symm.permCongr.symm (Equiv.Perm.sumCongr σ₀ 1))
        (layers.map (Layer.extendRight m)) := by
  induction layers with
  | nil =>
    rw [layered_nil, List.map_nil, layered_nil, ← permutationNetwork_one m, parallel_permMatrix]
  | cons l layers ih =>
    simp only [layered_cons, List.map_cons]
    have hSplit :
        parallel
          (permutationNetwork l.σ *
            Matrix.reindex (finCongr l.size) (finCongr l.size)
              (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) *
            layered σ₀ layers)
          (1 : Network m) =
          parallel (permutationNetwork l.σ) (1 : Network m) *
          parallel
            (Matrix.reindex (finCongr l.size) (finCongr l.size)
              (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ))
            (1 : Network m) *
          parallel (layered σ₀ layers) (1 : Network m) := by
      simp [parallel_mul_parallel]
    rw [hSplit, ih, parallel_layer_blockDiagonal]
    congr 2
    rw [← permutationNetwork_one m, parallel_permMatrix]
    rfl

private lemma parallel_one_eq_reindex_parallel_one {n m : ℕ} (B : Network m) :
    parallel (1 : Network n) B =
      Matrix.reindex
        (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv))
        (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv))
        (parallel B (1 : Network n)) := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with i | i <;> rcases y with j | j <;>
    simp [parallel_def]

/-- The parallel connection of two layered networks is a layered network. -/
theorem exists_layered_parallel {n m : ℕ} {A : Network n} {B : Network m}
    (hA : ∃ σ₀ layers, A = layered σ₀ layers)
    (hB : ∃ σ₀ layers, B = layered σ₀ layers) :
    ∃ σ₀ : Equiv.Perm (Fin (n + m)), ∃ layers : List (Layer (n + m)),
      parallel A B = layered σ₀ layers := by
  rcases hA with ⟨σA, layersA, rfl⟩
  rcases hB with ⟨σB, layersB, rfl⟩
  rw [parallel_eq_series_parallel_one]
  refine exists_layered_series ?_ ⟨_, _, parallel_layered_one σA layersA⟩
  rw [parallel_one_eq_reindex_parallel_one, parallel_layered_one]
  exact exists_layered_reindex_equiv
    (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv))
    (Nat.add_comm m n) _ _

/-- Necessary condition of Theorem 1: every microwave network implementable with hybrid couplers
and phase shifters has a layered decomposition. -/
theorem implementable_only_if_layered {n : ℕ} {S : Network n} (hS : Implementable S) :
    ∃ σ₀ : Equiv.Perm (Fin n), ∃ layers : List (Layer n),
      S = layered σ₀ layers := by
  induction hS with
  | ic => exact exists_layered_interconnection
  | ps φ => exact exists_layered_phaseShifter φ
  | pn σ => exact exists_layered_permutationNetwork σ
  | hc => exact exists_layered_hybridCoupler
  | series _ _ ihA ihB => exact exists_layered_series ihA ihB
  | parallel _ _ ihA ihB => exact exists_layered_parallel ihA ihB

/-- **Theorem 1** (`\label{the:1}`): an $n$-port microwave network is implementable with hybrid
couplers and phase shifters if and only if its transmission scattering matrix decomposes into a
layered cascade $\bar{\mathbf{S}} = \mathbf{P}_L \mathbf{D}_L \cdots \mathbf{P}_1 \mathbf{D}_1
\mathbf{P}_0$. -/
theorem implementable_iff_layered {n : ℕ} {S : Network n} :
    Implementable S ↔
      ∃ σ₀ : Equiv.Perm (Fin n), ∃ layers : List (Layer n),
        S = layered σ₀ layers := by
  constructor
  · exact implementable_only_if_layered
  · rintro ⟨σ₀, layers, rfl⟩
    exact implementable_if_layered σ₀ layers

/-! ### Section II-B: Canonical Phase Range $[0, 2\pi)$ and Adjacent-Port Block Equivalence -/

@[simp]
lemma block_canonicalPhase (θ₁₁ θ₁₂ θ₂₁ : ℝ) :
    block (canonicalPhase θ₁₁) (canonicalPhase θ₁₂) (canonicalPhase θ₂₁) =
      block θ₁₁ θ₁₂ θ₂₁ := by
  have h22 :
      Real.pi - canonicalPhase θ₁₁ + canonicalPhase θ₁₂ + canonicalPhase θ₂₁ =
        (Real.pi - θ₁₁ + θ₁₂ + θ₂₁) +
          (⌊θ₁₁ / (2 * Real.pi)⌋ - ⌊θ₁₂ / (2 * Real.pi)⌋ -
            ⌊θ₂₁ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    rw [canonicalPhase_def, canonicalPhase_def, canonicalPhase_def]
    push_cast
    ring
  have hexp22 :
      Complex.exp
        (((Real.pi : ℂ) - canonicalPhase θ₁₁ + canonicalPhase θ₁₂ +
          canonicalPhase θ₂₁) * Complex.I) =
        Complex.exp (((Real.pi : ℂ) - θ₁₁ + θ₁₂ + θ₂₁) * Complex.I) := by
    have hCast :
        ((Real.pi : ℂ) - canonicalPhase θ₁₁ + canonicalPhase θ₁₂ +
          canonicalPhase θ₂₁) * Complex.I =
          ((Real.pi - canonicalPhase θ₁₁ + canonicalPhase θ₁₂ +
            canonicalPhase θ₂₁ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hCast, h22, exp_add_int_mul_two_pi_mul_I]
    congr 1
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp [block_zero_zero]
  · simp [block_zero_one]
  · simp [block_one_zero]
  · simp [block_one_one, hexp22]

@[simp]
lemma phaseDiagonal_canonicalPhase {n : ℕ} (φ : Fin n → ℝ) :
    phaseDiagonal (fun i ↦ canonicalPhase (φ i)) = phaseDiagonal φ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [phaseDiagonal_apply_ne, hij]

lemma Layer.inCanonicalRange_toCanonical {n : ℕ} (l : Layer n) :
    l.toCanonical.InCanonicalRange := by
  rw [Layer.inCanonicalRange_iff, Layer.toCanonical_def]
  exact ⟨fun c ↦ canonicalPhase_mem_Ico (l.θ₁₁ c),
    fun c ↦ canonicalPhase_mem_Ico (l.θ₁₂ c),
    fun c ↦ canonicalPhase_mem_Ico (l.θ₂₁ c),
    fun s ↦ canonicalPhase_mem_Ico (l.φ s)⟩

@[simp]
lemma layered_map_toCanonical {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) (layers : List (Layer n)) :
    layered σ₀ (layers.map Layer.toCanonical) = layered σ₀ layers := by
  induction layers with
  | nil => rfl
  | cons l layers ih =>
    simp [layered_cons, Layer.toCanonical_def, blockDiagonal_def, ih]

/-- **Theorem 1 with canonical phase range $[0, 2\pi)$** (`\label{the:1}`, Section II-B): an
$n$-port microwave network is implementable with hybrid couplers and phase shifters if and only if
it admits a layered decomposition whose block and phase angles all lie in $[0, 2\pi)$. -/
theorem implementable_iff_layered_canonical {n : ℕ} {S : Network n} :
    Implementable S ↔
      ∃ σ₀ : Equiv.Perm (Fin n), ∃ layers : List (Layer n),
        (∀ l ∈ layers, l.InCanonicalRange) ∧ S = layered σ₀ layers := by
  rw [implementable_iff_layered]
  constructor
  · rintro ⟨σ₀, layers, rfl⟩
    refine ⟨σ₀, layers.map Layer.toCanonical, ?_, (layered_map_toCanonical σ₀ layers).symm⟩
    intro l hl
    rcases List.mem_map.mp hl with ⟨l₀, _, rfl⟩
    exact l₀.inCanonicalRange_toCanonical
  · rintro ⟨σ₀, layers, _, rfl⟩
    exact ⟨σ₀, layers, rfl⟩

/-- Port permutation converting strided block indexing `(c, C + c)` to adjacent block indexing
`(2c, 2c + 1)` while fixing the `S` phase-shifter ports (Section IV, lines 365–366). -/
def blockOrderPerm (C S : ℕ) : Equiv.Perm (Fin (2 * C + S)) :=
  finSumFinEquiv.symm.permCongr.symm
    (Equiv.Perm.sumCongr (finProdFinEquiv.symm.trans (adjacentBlockEquiv C)) 1)

/-- The adjacent-port block-diagonal matrix `\label{eq:Dell}` is conjugate to the strided
Section IV `blockDiagonal` matrix via `blockOrderPerm C S` (Section IV, lines 365–366). -/
theorem blockDiagonalAdjacent_eq_reindex_blockDiagonal {C S : ℕ}
    (θ₁₁ θ₁₂ θ₂₁ : Fin C → ℝ) (φ : Fin S → ℝ) :
    blockDiagonalAdjacent θ₁₁ θ₁₂ θ₂₁ φ =
      Matrix.reindex (blockOrderPerm C S) (blockOrderPerm C S)
        (blockDiagonal θ₁₁ θ₁₂ θ₂₁ φ) := by
  have hSymmL (x : Fin (2 * C)) :
      (blockOrderPerm C S).symm (Fin.castAdd S x) =
        Fin.castAdd S (finProdFinEquiv ((adjacentBlockEquiv C).symm x)) := by
    rw [Equiv.symm_apply_eq]
    simp [blockOrderPerm]
  have hSymmR (s : Fin S) :
      (blockOrderPerm C S).symm (Fin.natAdd (2 * C) s) = Fin.natAdd (2 * C) s := by
    rw [Equiv.symm_apply_eq]
    simp [blockOrderPerm]
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with x | x <;> rcases y with y | y <;>
    simp [blockDiagonalAdjacent_def, blockDiagonal_def, hSymmL, hSymmR]

private lemma reindex_eq_perm_conj {n : ℕ} (e : Equiv.Perm (Fin n)) (M : Network n) :
    Matrix.reindex e e M = permutationNetwork e⁻¹ * M * permutationNetwork e := by
  rw [permutationNetwork_def, permutationNetwork_def, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  rfl

private lemma permutationNetwork_mul_layeredAdjacent_canonical {n : ℕ}
    (τ σ₀ : Equiv.Perm (Fin n)) (layers : List (Layer n))
    (hCan : ∀ l ∈ layers, l.InCanonicalRange) :
    ∃ σ₀' : Equiv.Perm (Fin n), ∃ layers' : List (Layer n),
      (∀ l ∈ layers', l.InCanonicalRange) ∧
      permutationNetwork τ * layeredAdjacent σ₀ layers = layeredAdjacent σ₀' layers' := by
  cases layers with
  | nil =>
    refine ⟨σ₀ * τ, [], by simp, ?_⟩
    simp [← permutationNetwork_mul]
  | cons layer layers =>
    refine ⟨σ₀, { layer with σ := layer.σ * τ } :: layers, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · simpa only [Layer.inCanonicalRange_iff] using hCan layer List.mem_cons_self
      · exact hCan l (List.mem_cons_of_mem _ hl')
    · simp [layeredAdjacent_cons, ← Matrix.mul_assoc, ← permutationNetwork_mul]

private lemma permutationNetwork_mul_layered_canonical {n : ℕ}
    (τ σ₀ : Equiv.Perm (Fin n)) (layers : List (Layer n))
    (hCan : ∀ l ∈ layers, l.InCanonicalRange) :
    ∃ σ₀' : Equiv.Perm (Fin n), ∃ layers' : List (Layer n),
      (∀ l ∈ layers', l.InCanonicalRange) ∧
      permutationNetwork τ * layered σ₀ layers = layered σ₀' layers' := by
  cases layers with
  | nil =>
    refine ⟨σ₀ * τ, [], by simp, ?_⟩
    simp [← permutationNetwork_mul]
  | cons layer layers =>
    refine ⟨σ₀, { layer with σ := layer.σ * τ } :: layers, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · simpa only [Layer.inCanonicalRange_iff] using hCan layer List.mem_cons_self
      · exact hCan l (List.mem_cons_of_mem _ hl')
    · simp [layered_cons, ← Matrix.mul_assoc, ← permutationNetwork_mul]

private lemma reindex_blockDiagonal_eq_perm_conj_adjacent {n : ℕ} (l : Layer n) :
    let p : Equiv.Perm (Fin n) := (finCongr l.size).permCongr (blockOrderPerm l.C l.S)
    Matrix.reindex (finCongr l.size) (finCongr l.size)
        (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) =
      permutationNetwork p *
        Matrix.reindex (finCongr l.size) (finCongr l.size)
          (blockDiagonalAdjacent l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) *
        permutationNetwork p⁻¹ := by
  intro p
  have hInv :
      Matrix.reindex (finCongr l.size) (finCongr l.size)
          (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) =
        Matrix.reindex p⁻¹ p⁻¹
          (Matrix.reindex (finCongr l.size) (finCongr l.size)
            (blockDiagonalAdjacent l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ)) := by
    rw [blockDiagonalAdjacent_eq_reindex_blockDiagonal]
    ext i j
    simp [p, Equiv.permCongr_apply, Equiv.Perm.inv_def]
  rw [hInv, reindex_eq_perm_conj p⁻¹, inv_inv]

private lemma reindex_blockDiagonalAdjacent_eq_perm_conj {n : ℕ} (l : Layer n) :
    let p : Equiv.Perm (Fin n) := (finCongr l.size).permCongr (blockOrderPerm l.C l.S)
    Matrix.reindex (finCongr l.size) (finCongr l.size)
        (blockDiagonalAdjacent l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) =
      permutationNetwork p⁻¹ *
        Matrix.reindex (finCongr l.size) (finCongr l.size)
          (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) *
        permutationNetwork p := by
  intro p
  have hFwd :
      Matrix.reindex (finCongr l.size) (finCongr l.size)
          (blockDiagonalAdjacent l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) =
        Matrix.reindex p p
          (Matrix.reindex (finCongr l.size) (finCongr l.size)
            (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ)) := by
    rw [blockDiagonalAdjacent_eq_reindex_blockDiagonal]
    ext i j
    simp [p, Equiv.permCongr_def]
  rw [hFwd, reindex_eq_perm_conj p]

/-- Every canonical strided layered network admits a canonical adjacent-port layered decomposition
of the form `\label{eq:theor}`–`\label{eq:Dell}`. -/
theorem exists_layeredAdjacent_of_layered {n : ℕ}
    (σ₀ : Equiv.Perm (Fin n)) (layers : List (Layer n))
    (hCan : ∀ l ∈ layers, l.InCanonicalRange) :
    ∃ σ₀' : Equiv.Perm (Fin n), ∃ layers' : List (Layer n),
      (∀ l ∈ layers', l.InCanonicalRange) ∧ layered σ₀ layers = layeredAdjacent σ₀' layers' := by
  induction layers with
  | nil =>
    exact ⟨σ₀, [], by simp, by simp⟩
  | cons l layers ih =>
    have hCanTail : ∀ x ∈ layers, x.InCanonicalRange :=
      fun x hx ↦ hCan x (List.mem_cons_of_mem _ hx)
    obtain ⟨σ₁, layers₁, hCan₁, hEq₁⟩ := ih hCanTail
    set p : Equiv.Perm (Fin n) := (finCongr l.size).permCongr (blockOrderPerm l.C l.S)
    obtain ⟨σ₂, layers₂, hCan₂, hEq₂⟩ :=
      permutationNetwork_mul_layeredAdjacent_canonical p⁻¹ σ₁ layers₁ hCan₁
    refine ⟨σ₂, { l with σ := p * l.σ } :: layers₂, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simpa only [Layer.inCanonicalRange_iff] using hCan l List.mem_cons_self
      · exact hCan₂ x hx'
    · rw [layered_cons, hEq₁, reindex_blockDiagonal_eq_perm_conj_adjacent l, layeredAdjacent_cons]
      dsimp only
      rw [permutationNetwork_mul]
      calc
        permutationNetwork l.σ *
            (permutationNetwork p *
              Matrix.reindex (finCongr l.size) (finCongr l.size)
                (blockDiagonalAdjacent l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) *
              permutationNetwork p⁻¹) *
            layeredAdjacent σ₁ layers₁
          = (permutationNetwork l.σ * permutationNetwork p) *
              Matrix.reindex (finCongr l.size) (finCongr l.size)
                (blockDiagonalAdjacent l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) *
              (permutationNetwork p⁻¹ * layeredAdjacent σ₁ layers₁) := by
            simp only [Matrix.mul_assoc]
        _ = (permutationNetwork l.σ * permutationNetwork p) *
              Matrix.reindex (finCongr l.size) (finCongr l.size)
                (blockDiagonalAdjacent l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) *
              layeredAdjacent σ₂ layers₂ := by
            rw [hEq₂]

/-- Every canonical adjacent-port layered network admits a canonical strided layered
decomposition. -/
theorem exists_layered_of_layeredAdjacent {n : ℕ}
    (σ₀ : Equiv.Perm (Fin n)) (layers : List (Layer n))
    (hCan : ∀ l ∈ layers, l.InCanonicalRange) :
    ∃ σ₀' : Equiv.Perm (Fin n), ∃ layers' : List (Layer n),
      (∀ l ∈ layers', l.InCanonicalRange) ∧ layeredAdjacent σ₀ layers = layered σ₀' layers' := by
  induction layers with
  | nil =>
    exact ⟨σ₀, [], by simp, by simp⟩
  | cons l layers ih =>
    have hCanTail : ∀ x ∈ layers, x.InCanonicalRange :=
      fun x hx ↦ hCan x (List.mem_cons_of_mem _ hx)
    obtain ⟨σ₁, layers₁, hCan₁, hEq₁⟩ := ih hCanTail
    set p : Equiv.Perm (Fin n) := (finCongr l.size).permCongr (blockOrderPerm l.C l.S)
    obtain ⟨σ₂, layers₂, hCan₂, hEq₂⟩ :=
      permutationNetwork_mul_layered_canonical p σ₁ layers₁ hCan₁
    refine ⟨σ₂, { l with σ := p⁻¹ * l.σ } :: layers₂, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simpa only [Layer.inCanonicalRange_iff] using hCan l List.mem_cons_self
      · exact hCan₂ x hx'
    · rw [layeredAdjacent_cons, hEq₁, reindex_blockDiagonalAdjacent_eq_perm_conj l, layered_cons]
      dsimp only
      rw [permutationNetwork_mul]
      calc
        permutationNetwork l.σ *
            (permutationNetwork p⁻¹ *
              Matrix.reindex (finCongr l.size) (finCongr l.size)
                (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) *
              permutationNetwork p) *
            layered σ₁ layers₁
          = (permutationNetwork l.σ * permutationNetwork p⁻¹) *
              Matrix.reindex (finCongr l.size) (finCongr l.size)
                (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) *
              (permutationNetwork p * layered σ₁ layers₁) := by
            simp only [Matrix.mul_assoc]
        _ = (permutationNetwork l.σ * permutationNetwork p⁻¹) *
              Matrix.reindex (finCongr l.size) (finCongr l.size)
                (blockDiagonal l.θ₁₁ l.θ₁₂ l.θ₂₁ l.φ) *
              layered σ₂ layers₂ := by
            rw [hEq₂]

/-- **Theorem 1 with literal adjacent-port blocks and canonical $[0, 2\pi)$ phases**
(`\label{the:1}`, `\label{eq:theor}`–`\label{eq:Dellc}`, Section II-B): an $n$-port network is
implementable with hybrid couplers and phase shifters if and only if it decomposes as a layered
cascade using adjacent $2 \times 2$ blocks and phase angles in $[0, 2\pi)$. -/
theorem implementable_iff_layeredAdjacent_canonical {n : ℕ} {S : Network n} :
    Implementable S ↔
      ∃ σ₀ : Equiv.Perm (Fin n), ∃ layers : List (Layer n),
        (∀ l ∈ layers, l.InCanonicalRange) ∧ S = layeredAdjacent σ₀ layers := by
  rw [implementable_iff_layered_canonical]
  constructor
  · rintro ⟨σ₀, layers, hCan, rfl⟩
    exact exists_layeredAdjacent_of_layered σ₀ layers hCan
  · rintro ⟨σ₀, layers, hCan, rfl⟩
    exact exists_layered_of_layeredAdjacent σ₀ layers hCan

/-- Full $2n \times 2n$ scattering-matrix formulation of **Theorem 1** (`\label{the:1}`,
Section II-B): a $2n$-port network with scattering matrix $\mathbf{S}$ is matched, reciprocal, and
has an implementable transmission scattering matrix $\mathbf{S}_{21}$ if and only if
$\mathbf{S} = \begin{bmatrix} \mathbf{0} & \bar{\mathbf{S}}^T \\ \bar{\mathbf{S}} & \mathbf{0}
\end{bmatrix}$ for an adjacent-port canonical layered transmission matrix $\bar{\mathbf{S}}$. -/
theorem isMatched_isReciprocal_implementable_iff_exists_layered {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    (IsMatched S ∧ IsReciprocal S ∧ Implementable S.toBlocks₂₁) ↔
      ∃ σ₀ : Equiv.Perm (Fin n), ∃ layers : List (Layer n),
        (∀ l ∈ layers, l.InCanonicalRange) ∧
        S = matchedReciprocalScattering (layeredAdjacent σ₀ layers) := by
  constructor
  · rintro ⟨hM, hR, hI⟩
    have hEq := (eq_matchedReciprocalScattering_iff S).mp ⟨hM, hR⟩
    obtain ⟨σ₀, layers, hCan, hLay⟩ := implementable_iff_layeredAdjacent_canonical.mp hI
    exact ⟨σ₀, layers, hCan, hLay ▸ hEq⟩
  · rintro ⟨σ₀, layers, hCan, rfl⟩
    refine ⟨isMatched_matchedReciprocalScattering _, isReciprocal_matchedReciprocalScattering _, ?_⟩
    rw [toBlocks₂₁_matchedReciprocalScattering]
    exact implementable_iff_layeredAdjacent_canonical.mpr ⟨σ₀, layers, hCan, rfl⟩

end Papers.arxiv_2610_04774
