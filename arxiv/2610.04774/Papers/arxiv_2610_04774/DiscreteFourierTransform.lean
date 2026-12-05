module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matteo Nerini, Xuekang Liu, Bruno Clerckx, "Toward a Lean Formalization of Analog Computing with
Microwaves", arXiv:2610.04774 (v1), https://arxiv.org/abs/2610.04774. Original paper copyright (c)
2026 Matteo Nerini, Xuekang Liu, Bruno Clerckx, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Papers.arxiv_2610_04774.Defs
public import Papers.arxiv_2610_04774.Scattering
public import Papers.arxiv_2610_04774.LayeredCharacterization

/-!
# Implementing the Discrete Fourier Transform with Hybrid Couplers and Phase Shifters

This module formalizes Section V of Matteo Nerini, Xuekang Liu, and Bruno Clerckx,
*Toward a Lean Formalization of Analog Computing with Microwaves* (`arXiv:2610.04774v1`), proving
that the $N \times N$ discrete Fourier transform (DFT) transmission scattering matrix $\mathbf{F}_N$
(reusing the canonical `Matrix.dftMatrix` carrier from `PaperLib.LinearAlgebra.Matrix.Spark`)
is implementable by a microwave linear analog computer (MiLAC) composed of interconnections,
phase shifters, permutation networks, and hybrid couplers whenever $N = 2^L$ is a power of two,
and consequently admits a layered cascade decomposition of the form `\label{eq:theor}`.

## Main declarations

* `Papers.«arxiv-2610.04774».dft`: the $N \times N$ discrete Fourier transform transmission
  scattering matrix $\mathbf{F}_N = \mathrm{Matrix.dftMatrix}\ N$.
* `Papers.«arxiv-2610.04774».dft_apply_eq`: entrywise formula matching Section V verbatim.
* `Papers.«arxiv-2610.04774».dft_isSymm`, `Papers.«arxiv-2610.04774».isReciprocal_dft`:
  symmetry (reciprocity) of $\mathbf{F}_N$.
* `Papers.«arxiv-2610.04774».dft_one`, `Papers.«arxiv-2610.04774».implementable_dft_one`:
  the $1 \times 1$ DFT matrix coincides with an ideal interconnection and is implementable.
* `Papers.«arxiv-2610.04774».butterfly`, `Papers.«arxiv-2610.04774».butterfly_eq_block`,
  `Papers.«arxiv-2610.04774».implementable_butterfly`:
  the $2 \times 2$ radix-2 butterfly transmission matrix and its implementability via `block 0 θ 0`.
* `Papers.«arxiv-2610.04774».dft_two`: identification of $\mathbf{F}_2$ with `butterfly 0`.
* `Papers.«arxiv-2610.04774».parallelBlocks`,
  `Papers.«arxiv-2610.04774».implementable_parallelBlocks`,
  `Papers.«arxiv-2610.04774».butterflyStage`,
  `Papers.«arxiv-2610.04774».implementable_butterflyStage`,
  `Papers.«arxiv-2610.04774».dft_add_self_eq`:
  radix-2 Cooley–Tukey factorization of $\mathbf{F}_{2M}$.
* `Papers.«arxiv-2610.04774».implementable_dft`: for every $L \in \mathbb{N}$,
  `Implementable (dft (2 ^ L))`.
* `Papers.«arxiv-2610.04774».exists_layered_dft`,
  `Papers.«arxiv-2610.04774».exists_layered_canonical_dft`,
  `Papers.«arxiv-2610.04774».exists_layeredAdjacent_canonical_dft`,
  `Papers.«arxiv-2610.04774».isLossless_dft_two_pow`,
  `Papers.«arxiv-2610.04774».implementable_dft_four`:
  layered decompositions, unitarity, and concrete $4 \times 4$ non-vacuity check.

## Source correspondence

* Section V (`main.tex`, Equation (13) and Lean definition `dft`): `dft`, `dft_apply_eq`.
* Section V (`main.tex`, line 474–476, radix-2 butterfly blocks and Cooley–Tukey recursion):
  `butterfly`, `butterfly_eq_block`, `implementable_butterfly`, `parallelBlocks`,
  `implementable_parallelBlocks`, `butterflyStage`, `dft_add_self_eq`.
* Section V (`main.tex`, Theorem `implementable_dft` and line 477 layered decomposition remark):
  `implementable_dft`, `exists_layered_dft`, `exists_layered_canonical_dft`,
  `exists_layeredAdjacent_canonical_dft`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_04774

/-! ### Section V: Discrete Fourier Transform Matrix -/

/-- The $N \times N$ discrete Fourier transform (DFT) transmission scattering matrix
$\mathbf{F}_N$ with entries
$[\mathbf{F}_N]_{i, k} = \frac{1}{\sqrt{N}} e^{-j 2\pi i k / N}$, reusing the canonical
`Matrix.dftMatrix` carrier. -/
noncomputable abbrev dft (N : ℕ) : Network N :=
  Matrix.dftMatrix N

/-- Entrywise formula for `dft N` matching the paper's Section V definition verbatim. -/
lemma dft_apply_eq (N : ℕ) (i k : Fin N) :
    dft N i k = (1 / Real.sqrt N : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (i : ℕ) * (k : ℕ) / N) := by
  simp [dft, one_div]

/-- Reindexing the $n \times n$ DFT matrix along `finCongr h` for an equality of sizes `h : n = m`
yields the $m \times m$ DFT matrix. -/
lemma dft_reindex_finCongr {n m : ℕ} (h : n = m) :
    Matrix.reindex (finCongr h) (finCongr h) (dft n) = dft m := by
  subst h
  simp

/-- The $N \times N$ DFT transmission scattering matrix is symmetric
($\mathbf{F}_N^T = \mathbf{F}_N$). -/
theorem dft_isSymm (N : ℕ) : (dft N).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, dft_apply_eq]
  congr 2
  ring

/-- The $N \times N$ DFT transmission scattering matrix is reciprocal. -/
theorem isReciprocal_dft (N : ℕ) : IsReciprocal (dft N) :=
  (isReciprocal_iff _).mpr (dft_isSymm N)

/-- The $1 \times 1$ DFT matrix is the $1 \times 1$ identity interconnection. -/
theorem dft_one : dft 1 = interconnection := by
  ext i k
  fin_cases i
  fin_cases k
  simp

/-- The $1 \times 1$ DFT matrix is implementable as an ideal interconnection. -/
theorem implementable_dft_one : Implementable (dft 1) :=
  dft_one ▸ Implementable.ic

/-! ### Radix-2 Butterfly Matrix and Implementability -/

/-- The $2 \times 2$ radix-2 butterfly transmission scattering matrix
$\frac{1}{\sqrt{2}} \begin{bmatrix} 1 & e^{j\theta} \\ 1 & -e^{j\theta} \end{bmatrix}$
with twiddle phase $\theta \in \mathbb{R}$. -/
noncomputable def butterfly (θ : ℝ) : Network 2 :=
  (1 / Real.sqrt 2 : ℂ) • Matrix.of
    ![![(1 : ℂ), Complex.exp (θ * Complex.I)],
      ![(1 : ℂ), -Complex.exp (θ * Complex.I)]]

lemma butterfly_def (θ : ℝ) :
    butterfly θ =
      (1 / Real.sqrt 2 : ℂ) • Matrix.of
        ![![(1 : ℂ), Complex.exp (θ * Complex.I)],
          ![(1 : ℂ), -Complex.exp (θ * Complex.I)]] := by
  rfl

@[simp, grind =]
lemma butterfly_zero_zero (θ : ℝ) :
    butterfly θ 0 0 = (1 / Real.sqrt 2 : ℂ) := by
  simp [butterfly]

@[simp, grind =]
lemma butterfly_zero_one (θ : ℝ) :
    butterfly θ 0 1 = (1 / Real.sqrt 2 : ℂ) * Complex.exp (θ * Complex.I) := by
  simp [butterfly]

@[simp, grind =]
lemma butterfly_one_zero (θ : ℝ) :
    butterfly θ 1 0 = (1 / Real.sqrt 2 : ℂ) := by
  simp [butterfly]

@[simp, grind =]
lemma butterfly_one_one (θ : ℝ) :
    butterfly θ 1 1 = -(1 / Real.sqrt 2 : ℂ) * Complex.exp (θ * Complex.I) := by
  simp [butterfly]

/-- Each $2 \times 2$ radix-2 butterfly matrix with twiddle phase $\theta$ is the Section IV
$2 \times 2$ block `block 0 θ 0` with parameters $\theta_{11} = 0$, $\theta_{12} = \theta$, and
$\theta_{21} = 0$ (Section V, line 475). -/
theorem butterfly_eq_block (θ : ℝ) : butterfly θ = block 0 θ 0 := by
  have h11 :
      Complex.exp (((Real.pi : ℂ) + θ) * Complex.I) =
        -Complex.exp ((θ : ℂ) * Complex.I) := by
    have hSplit :
        ((Real.pi : ℂ) + θ) * Complex.I =
          (θ : ℂ) * Complex.I + Real.pi * Complex.I := by
      ring
    rw [hSplit, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp [butterfly_zero_zero, block_zero_zero]
  · simp [butterfly_zero_one, block_zero_one]
  · simp [butterfly_one_zero, block_one_zero]
  · simp [butterfly_one_one, block_one_one, h11]

/-- Every $2 \times 2$ radix-2 butterfly matrix is implementable, since it is a Section IV
$2 \times 2$ block `block 0 θ 0` (Section V, line 475). -/
theorem implementable_butterfly (θ : ℝ) : Implementable (butterfly θ) :=
  butterfly_eq_block θ ▸ implementable_block 0 θ 0

private lemma exp_neg_pi_mul_I :
    Complex.exp (-Real.pi * Complex.I) = -1 := by
  have h : -Real.pi * Complex.I = -(Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- The $2 \times 2$ DFT matrix coincides with the zero-phase radix-2 butterfly (Hadamard)
matrix. -/
theorem dft_two : dft 2 = butterfly 0 := by
  ext i k
  fin_cases i <;> fin_cases k
  · simp
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.isValue, dft_apply_eq, Fin.val_one, Nat.cast_one, mul_one,
      Nat.cast_ofNat, butterfly_one_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have hArg : -2 * (Real.pi : ℂ) * Complex.I / 2 = -Real.pi * Complex.I := by ring
    rw [hArg, exp_neg_pi_mul_I]
    ring

/-! ### Parallel Two-Port Blocks and Radix-2 FFT Factorization -/

/-- The $(C + C) \times (C + C)$ transmission scattering matrix placing $C$ two-port networks
$B_0, \ldots, B_{C-1}$ in parallel, with the $c$-th two-port network acting on paired ports
`Fin.castAdd C c` (port $c$) and `Fin.natAdd C c` (port $C + c$). -/
def parallelBlocks {C : ℕ} (B : Fin C → Network 2) : Network (C + C) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks
      (Matrix.diagonal fun c ↦ B c 0 0)
      (Matrix.diagonal fun c ↦ B c 0 1)
      (Matrix.diagonal fun c ↦ B c 1 0)
      (Matrix.diagonal fun c ↦ B c 1 1))

lemma parallelBlocks_def {C : ℕ} (B : Fin C → Network 2) :
    parallelBlocks B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (Matrix.diagonal fun c ↦ B c 0 0)
          (Matrix.diagonal fun c ↦ B c 0 1)
          (Matrix.diagonal fun c ↦ B c 1 0)
          (Matrix.diagonal fun c ↦ B c 1 1)) := by
  rfl

/-- Port equivalence reindexing the parallel connection of `C` paired blocks and one additional
$2 \times 2$ block into `C + 1` paired blocks. -/
def parallelBlocksStepEquiv (C : ℕ) : Fin ((C + C) + (1 + 1)) ≃ Fin ((C + 1) + (C + 1)) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans <|
      (Equiv.sumSumSumComm (Fin C) (Fin C) (Fin 1) (Fin 1)).trans <|
        (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

lemma parallelBlocks_succ {C : ℕ} (B : Fin (C + 1) → Network 2) :
    parallelBlocks B =
      Matrix.reindex (parallelBlocksStepEquiv C) (parallelBlocksStepEquiv C)
        (parallel (parallelBlocks (fun c : Fin C ↦ B (Fin.castAdd 1 c)))
          (B (Fin.natAdd C 0))) := by
  have hne (c : Fin C) (d : Fin 1) : Fin.castAdd 1 c ≠ Fin.natAdd C d := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hAddNat (c : Fin C) :
      (finSumFinEquiv (m := C) (n := C)).symm (c.addNat C) = Sum.inr c := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [add_comm]
  have hInl0 : finSumFinEquiv (m := 1) (n := 1) (Sum.inl (0 : Fin 1)) = (0 : Fin 2) := rfl
  have hInr0 : finSumFinEquiv (m := 1) (n := 1) (Sum.inr (0 : Fin 1)) = (1 : Fin 2) := rfl
  ext i j
  obtain ⟨x, rfl⟩ :=
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv).surjective i
  obtain ⟨y, rfl⟩ :=
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv).surjective j
  simp only [parallelBlocksStepEquiv, parallelBlocks, parallel_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
  rcases x with (c₁ | d₁) | (c₁ | d₁) <;> rcases y with (c₂ | d₂) | (c₂ | d₂)
  all_goals
    try fin_cases d₁
    try fin_cases d₂
    simp [Matrix.diagonal_apply, hne, (hne _ _).symm, hAddNat, hInl0, hInr0]

/-- Placing $C$ implementable two-port networks in parallel on paired ports $(c, C + c)$ yields
an implementable $(C + C)$-port network. -/
theorem implementable_parallelBlocks {C : ℕ} (B : Fin C → Network 2)
    (hB : ∀ c, Implementable (B c)) : Implementable (parallelBlocks B) := by
  induction C with
  | zero =>
    have hEq : parallelBlocks B = (1 : Network 0) := by
      ext i
      exact i.elim0
    rw [hEq]
    exact implementable_one 0
  | succ C ih =>
    rw [parallelBlocks_succ B]
    have hInit : Implementable (parallelBlocks (fun c : Fin C ↦ B (Fin.castAdd 1 c))) :=
      ih (fun c ↦ B (Fin.castAdd 1 c)) (fun c ↦ hB (Fin.castAdd 1 c))
    have hLast : Implementable (B (Fin.natAdd C 0)) := hB (Fin.natAdd C 0)
    exact (hInit.parallel hLast).reindex_equiv (parallelBlocksStepEquiv C) (by omega)

/-- Equivalence splitting `Fin (M + M)` into its even indices `2 * q` (on `Sum.inl q`) and odd
indices `2 * q + 1` (on `Sum.inr q`). -/
def sumEvenOddEquiv (M : ℕ) : Fin M ⊕ Fin M ≃ Fin (M + M) where
  toFun := Sum.elim (fun q ↦ ⟨2 * q.val, by omega⟩) (fun q ↦ ⟨2 * q.val + 1, by omega⟩)
  invFun k :=
    if k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv := by
    rintro (q | q) <;> dsimp <;> split_ifs <;> first | (congr 1; ext; dsimp; omega) | omega
  right_inv k := by
    dsimp
    split_ifs <;> ext <;> dsimp <;> omega

@[simp]
lemma val_sumEvenOddEquiv_inl (M : ℕ) (q : Fin M) :
    (sumEvenOddEquiv M (Sum.inl q) : ℕ) = 2 * (q : ℕ) := by
  rfl

@[simp]
lemma val_sumEvenOddEquiv_inr (M : ℕ) (q : Fin M) :
    (sumEvenOddEquiv M (Sum.inr q) : ℕ) = 2 * (q : ℕ) + 1 := by
  rfl

/-- Port permutation on `Fin (M + M)` mapping the first $M$ ports `Fin.castAdd M q` to the even
ports `2 * q` and the last $M$ ports `Fin.natAdd M q` to the odd ports `2 * q + 1`. -/
def evenOddEquiv (M : ℕ) : Fin (M + M) ≃ Fin (M + M) :=
  finSumFinEquiv.symm.trans (sumEvenOddEquiv M)

/-- The radix-2 twiddle phase $\theta_p = -2\pi p / (2M)$ for the $p$-th butterfly in an
$(M + M)$-point DFT. -/
noncomputable def twiddlePhase (M : ℕ) (p : Fin M) : ℝ :=
  -2 * Real.pi * (p : ℕ) / (2 * M : ℕ)

/-- The $(M + M) \times (M + M)$ parallel butterfly stage placing the $M$ radix-2 butterfly
matrices `butterfly (twiddlePhase M p)` in parallel on paired ports $(p, M + p)$. -/
noncomputable def butterflyStage (M : ℕ) : Network (M + M) :=
  parallelBlocks (fun p : Fin M ↦ butterfly (twiddlePhase M p))

/-- The $(M + M)$-port parallel radix-2 butterfly stage is implementable for every
$M \in \mathbb{N}$. -/
theorem implementable_butterflyStage (M : ℕ) : Implementable (butterflyStage M) :=
  implementable_parallelBlocks _ (fun p ↦ implementable_butterfly (twiddlePhase M p))

private lemma butterflyStage_mul_parallel_dft (M : ℕ) :
    butterflyStage M * parallel (dft M) (dft M) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (Matrix.diagonal (fun p : Fin M ↦ butterfly (twiddlePhase M p) 0 0) * dft M)
          (Matrix.diagonal (fun p : Fin M ↦ butterfly (twiddlePhase M p) 0 1) * dft M)
          (Matrix.diagonal (fun p : Fin M ↦ butterfly (twiddlePhase M p) 1 0) * dft M)
          (Matrix.diagonal (fun p : Fin M ↦ butterfly (twiddlePhase M p) 1 1) * dft M)) := by
  simp [butterflyStage, parallelBlocks, parallel_def, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]

private lemma inv_sqrt_add_self (M : ℕ) :
    (1 / Real.sqrt (M + M : ℕ) : ℂ) = (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt M : ℂ) := by
  have hEq : ((M + M : ℕ) : ℝ) = 2 * (M : ℝ) := by
    push_cast
    ring
  rw [hEq, Real.sqrt_mul (by positivity)]
  push_cast
  ring

private lemma exp_neg_two_pi_mul_I_mul_nat (q : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (q : ℂ)) = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) =
      (q : ℕ) * (-(2 * Real.pi * Complex.I)) := by
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_pow]

/-- Radix-2 Cooley–Tukey decomposition of the $(M + M) \times (M + M)$ DFT matrix into two parallel
$M \times M$ DFT matrices followed by $M$ parallel butterfly matrices and an even-odd column
permutation. -/
theorem dft_add_self_eq (M : ℕ) (hM : 0 < M) :
    dft (M + M) =
      Matrix.reindex (Equiv.refl (Fin (M + M))) (evenOddEquiv M)
        (butterflyStage M * parallel (dft M) (dft M)) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2MC : (M : ℂ) + (M : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : M + M ≠ 0)
  rw [butterflyStage_mul_parallel_dft]
  ext i k
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := (finSumFinEquiv.trans (evenOddEquiv M)).surjective k
  simp only [evenOddEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]
  rcases x with p | p <;> rcases y with q | q
  · rw [dft_apply_eq, inv_sqrt_add_self]
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, val_sumEvenOddEquiv_inl,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_mul, butterfly_zero_zero, dft_apply_eq]
    have hExp :
        -2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) * (2 * (q : ℂ)) / ((M : ℂ) + (M : ℂ)) =
          -2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) * (q : ℂ) / (M : ℂ) := by
      field_simp
      ring
    rw [hExp, mul_assoc]
  · rw [dft_apply_eq, inv_sqrt_add_self]
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, val_sumEvenOddEquiv_inr,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Matrix.fromBlocks_apply₁₂,
      Matrix.diagonal_mul, butterfly_zero_one, twiddlePhase, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      dft_apply_eq]
    have hExp :
        -2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) * (2 * (q : ℂ) + 1) / ((M : ℂ) + (M : ℂ)) =
          -2 * (Real.pi : ℂ) * (p : ℂ) / (2 * (M : ℂ)) * Complex.I +
            (-2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) * (q : ℂ) / (M : ℂ)) := by
      field_simp
      ring
    rw [hExp, Complex.exp_add]
    ring
  · rw [dft_apply_eq, inv_sqrt_add_self]
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, val_sumEvenOddEquiv_inl,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Matrix.fromBlocks_apply₂₁,
      Matrix.diagonal_mul, butterfly_one_zero, dft_apply_eq]
    have hExp :
        -2 * (Real.pi : ℂ) * Complex.I * ((M : ℂ) + (p : ℂ)) * (2 * (q : ℂ)) /
            ((M : ℂ) + (M : ℂ)) =
          (-2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) * (q : ℂ) / (M : ℂ)) +
            (-2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)) := by
      field_simp
      ring
    rw [hExp, Complex.exp_add, exp_neg_two_pi_mul_I_mul_nat, mul_one, mul_assoc]
  · rw [dft_apply_eq, inv_sqrt_add_self]
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, val_sumEvenOddEquiv_inr,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Matrix.fromBlocks_apply₂₂,
      Matrix.diagonal_mul, butterfly_one_one, twiddlePhase, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      dft_apply_eq]
    have hExp :
        -2 * (Real.pi : ℂ) * Complex.I * ((M : ℂ) + (p : ℂ)) * (2 * (q : ℂ) + 1) /
            ((M : ℂ) + (M : ℂ)) =
          (-2 * (Real.pi : ℂ) * (p : ℂ) / (2 * (M : ℂ)) * Complex.I +
            (-2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) * (q : ℂ) / (M : ℂ))) +
            (-2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)) +
            (-(Real.pi : ℂ) * Complex.I) := by
      field_simp
      ring
    rw [hExp, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      exp_neg_two_pi_mul_I_mul_nat, exp_neg_pi_mul_I]
    ring

/-- For every $L \in \mathbb{N}$, the $2^L \times 2^L$ discrete Fourier transform transmission
scattering matrix $\mathbf{F}_{2^L}$ is implementable with hybrid couplers and phase shifters. -/
theorem implementable_dft (L : ℕ) :
    Implementable (dft (2 ^ L)) := by
  induction L with
  | zero =>
    simpa using implementable_dft_one
  | succ L ih =>
    have hPow : 2 ^ L + 2 ^ L = 2 ^ (L + 1) := by ring
    rw [← dft_reindex_finCongr hPow, dft_add_self_eq (2 ^ L) (by positivity)]
    have hStage : Implementable (butterflyStage (2 ^ L) * parallel (dft (2 ^ L)) (dft (2 ^ L))) :=
      (implementable_butterflyStage (2 ^ L)).mul (ih.parallel ih)
    exact (hStage.reindex_equiv_left_right
      (Equiv.refl (Fin (2 ^ L + 2 ^ L))) (evenOddEquiv (2 ^ L)) rfl).reindex_finCongr hPow

/-- Every $2^L \times 2^L$ discrete Fourier transform matrix admits a layered cascade decomposition
of the form `\label{eq:theor}` (Section V, line 477). -/
theorem exists_layered_dft (L : ℕ) :
    ∃ σ₀ : Equiv.Perm (Fin (2 ^ L)), ∃ layers : List (Layer (2 ^ L)),
      dft (2 ^ L) = layered σ₀ layers :=
  implementable_only_if_layered (implementable_dft L)

/-- Every $2^L \times 2^L$ discrete Fourier transform matrix admits a layered cascade decomposition
of the form `\label{eq:theor}` with all block and phase angles in $[0, 2\pi)$. -/
theorem exists_layered_canonical_dft (L : ℕ) :
    ∃ σ₀ : Equiv.Perm (Fin (2 ^ L)), ∃ layers : List (Layer (2 ^ L)),
      (∀ l ∈ layers, l.InCanonicalRange) ∧ dft (2 ^ L) = layered σ₀ layers :=
  implementable_iff_layered_canonical.mp (implementable_dft L)

/-- Every $2^L \times 2^L$ discrete Fourier transform matrix admits a literal adjacent-port layered
cascade decomposition `\label{eq:theor}`–`\label{eq:Dell}` with all angles in $[0, 2\pi)$. -/
theorem exists_layeredAdjacent_canonical_dft (L : ℕ) :
    ∃ σ₀ : Equiv.Perm (Fin (2 ^ L)), ∃ layers : List (Layer (2 ^ L)),
      (∀ l ∈ layers, l.InCanonicalRange) ∧ dft (2 ^ L) = layeredAdjacent σ₀ layers :=
  implementable_iff_layeredAdjacent_canonical.mp (implementable_dft L)

/-- For every $L \in \mathbb{N}$, the $2^L \times 2^L$ discrete Fourier transform transmission
scattering matrix $\mathbf{F}_{2^L}$ is lossless (unitary). -/
theorem isLossless_dft_two_pow (L : ℕ) : IsLossless (dft (2 ^ L)) :=
  (implementable_dft L).isLossless

/-- Non-vacuity witness on a non-trivial $4$-port intended-domain matrix: $\mathbf{F}_4$ is
implementable with hybrid couplers and phase shifters. -/
theorem implementable_dft_four : Implementable (dft 4) :=
  implementable_dft 2

end Papers.arxiv_2610_04774
