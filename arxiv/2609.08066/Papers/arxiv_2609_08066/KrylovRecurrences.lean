module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.FloatModel
public import Papers.arxiv_2609_08066.MatrixNorms
public import Papers.arxiv_2609_08066.FloatVectorOps

/-!
# Stored Finite-Precision Krylov Recurrences

This module defines the stored floating-point Krylov recurrences studied in `arXiv:2609.08066`:

1. **Algorithm 1 steepest descent with a recursively updated residual**:
   `sdInitRes`, `sdStepCoeff`, `sdStepRaw`, `sdStep`, `sdIterFrom`, `sdIter`.
2. **Hestenes–Stiefel conjugate gradient**:
   `hscgInitRes`, `hscgAlpha`, `hscgBeta`, `hscgStepRaw`, `hscgStep`, `hscgIterFrom`,
   `hscgIterRawFrom`, `hscgIter`.
3. **Direct scalar Lanczos–Galerkin (Paige ordering) and $\nu$-pass MGS reorthogonalization**:
   `lanczosInit`, `lanczosStep`, `lanczosTridiag`, `lanczosMGSReorthPass`,
   `lanczosMGSReorthStep`.

## Main declarations

- `Papers.«arxiv-2609.08066».sdInitRes`, `Papers.«arxiv-2609.08066».sdStepCoeff`,
  `Papers.«arxiv-2609.08066».sdStepRaw`, `Papers.«arxiv-2609.08066».sdStep`,
  `Papers.«arxiv-2609.08066».sdIterFrom`, `Papers.«arxiv-2609.08066».sdIter`.
- `Papers.«arxiv-2609.08066».hscgInitRes`, `Papers.«arxiv-2609.08066».hscgAlpha`,
  `Papers.«arxiv-2609.08066».hscgBeta`, `Papers.«arxiv-2609.08066».hscgStepRaw`,
  `Papers.«arxiv-2609.08066».hscgStep`, `Papers.«arxiv-2609.08066».hscgIterFrom`,
  `Papers.«arxiv-2609.08066».hscgIterRawFrom`, `Papers.«arxiv-2609.08066».hscgIter`.
- `Papers.«arxiv-2609.08066».lanczosInit`, `Papers.«arxiv-2609.08066».lanczosStep`,
  `Papers.«arxiv-2609.08066».lanczosTridiag`, `Papers.«arxiv-2609.08066».lanczosTridiag_isSymm`,
  `Papers.«arxiv-2609.08066».lanczosMGSReorthPass`,
  `Papers.«arxiv-2609.08066».lanczosMGSReorthStep`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - Section `\label{sec:arithmetic-model}` (`\label{alg:sd}`, `\label{eq:hscg}`,
    `\label{eq:scalar-lanczos-order}`): `sdIter`, `hscgIter`, `lanczosStep`, `lanczosTridiag`,
    `lanczosMGSReorthStep`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

/-! ### Steepest descent with a recursively updated residual -/

section SteepestDescent

/-- Initial stored residual `r₀ = fl(b - A x₀)` with accumulation order `σ`. -/
def sdInitRes (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) : Fin n → ℝ :=
  flSubVecOp fl b (flMulVecPermOp fl σ A x0)

theorem sdInitRes_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    sdInitRes fl σ A b x0 = flSubVecOp fl b (flMulVecPermOp fl σ A x0) := by rfl

/-- Stored steepest-descent step coefficient `a = fl(fl(⟨r, r⟩) / fl(⟨fl(A r), r⟩))`. -/
noncomputable def sdStepCoeff (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : ℝ :=
  fl (flDotPermOp fl σ r r / flDotPermOp fl σ (flMulVecPermOp fl σ A r) r)

theorem sdStepCoeff_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    sdStepCoeff fl σ A r =
      fl (flDotPermOp fl σ r r / flDotPermOp fl σ (flMulVecPermOp fl σ A r) r) := by rfl

/-- One unguarded steepest-descent update `(x⁺, r⁺)` in accumulation order `σ`. -/
noncomputable def sdStepRaw (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  let q := flMulVecPermOp fl σ A r
  let a := fl (flDotPermOp fl σ r r / flDotPermOp fl σ q r)
  (flAxpyOp fl a x r, flSubAxpyOp fl a r q)

theorem sdStepRaw_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r : Fin n → ℝ) :
    sdStepRaw fl σ A x r =
      (flAxpyOp fl (sdStepCoeff fl σ A r) x r,
        flSubAxpyOp fl (sdStepCoeff fl σ A r) r (flMulVecPermOp fl σ A r)) := by rfl

@[simp, grind =] theorem sdStepRaw_fst (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r : Fin n → ℝ) :
    (sdStepRaw fl σ A x r).1 = flAxpyOp fl (sdStepCoeff fl σ A r) x r := by rfl

@[simp, grind =] theorem sdStepRaw_snd (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r : Fin n → ℝ) :
    (sdStepRaw fl σ A x r).2 =
      flSubAxpyOp fl (sdStepCoeff fl σ A r) r (flMulVecPermOp fl σ A r) := by rfl

/-- One step of Algorithm 1 steepest descent, terminating when `r = 0`. -/
noncomputable def sdStep (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  if r = 0 then (x, 0) else sdStepRaw fl σ A x r

theorem sdStep_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r : Fin n → ℝ) :
    sdStep fl σ A x r = if r = 0 then (x, 0) else sdStepRaw fl σ A x r := by rfl

@[simp, grind =] theorem sdStep_zero_res (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : sdStep fl σ A x 0 = (x, 0) := by
  simp [sdStep_def]

theorem sdStep_of_ne_zero (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) {r : Fin n → ℝ} (hr : r ≠ 0) :
    sdStep fl σ A x r = sdStepRaw fl σ A x r := by
  simp [sdStep_def, hr]

/-- Trajectory of Algorithm 1 starting from an explicit stored pair `(x0, r0)`. -/
noncomputable def sdIterFrom (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 r0 : Fin n → ℝ) : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (x0, r0)
  | j + 1 =>
    let s := sdIterFrom fl σ A x0 r0 j
    sdStep fl σ A s.1 s.2

@[simp, grind =] theorem sdIterFrom_zero (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 r0 : Fin n → ℝ) :
    sdIterFrom fl σ A x0 r0 0 = (x0, r0) := by rfl

@[simp, grind =] theorem sdIterFrom_succ (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 r0 : Fin n → ℝ) (j : ℕ) :
    sdIterFrom fl σ A x0 r0 (j + 1) =
      sdStep fl σ A (sdIterFrom fl σ A x0 r0 j).1 (sdIterFrom fl σ A x0 r0 j).2 := by rfl

/-- Trajectory of Algorithm 1 initialized with `r₀ = fl(b - A x₀)`. -/
noncomputable def sdIter (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (j : ℕ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  sdIterFrom fl σ A x0 (sdInitRes fl σ A b x0) j

theorem sdIter_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (j : ℕ) :
    sdIter fl σ A b x0 j = sdIterFrom fl σ A x0 (sdInitRes fl σ A b x0) j := by rfl

@[simp, grind =] theorem sdIter_zero (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    sdIter fl σ A b x0 0 = (x0, sdInitRes fl σ A b x0) := by rfl

@[simp, grind =] theorem sdIter_succ (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (j : ℕ) :
    sdIter fl σ A b x0 (j + 1) =
      sdStep fl σ A (sdIter fl σ A b x0 j).1 (sdIter fl σ A b x0 j).2 := by rfl

end SteepestDescent

/-! ### Hestenes–Stiefel conjugate gradient -/

section HestenesStiefelCG

/-- Initial stored CG residual `r₀ = fl(b - A x₀)` with accumulation order `σ`. -/
def hscgInitRes (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) : Fin n → ℝ :=
  flSubVecOp fl b (flMulVecPermOp fl σ A x0)

theorem hscgInitRes_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    hscgInitRes fl σ A b x0 = flSubVecOp fl b (flMulVecPermOp fl σ A x0) := by rfl

/-- Stored Hestenes–Stiefel CG step length `a_j = fl(fl(⟨r, r⟩) / fl(⟨fl(A p), p⟩))`. -/
noncomputable def hscgAlpha (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) : ℝ :=
  fl (flDotPermOp fl σ r r / flDotPermOp fl σ (flMulVecPermOp fl σ A p) p)

theorem hscgAlpha_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) :
    hscgAlpha fl σ A r p =
      fl (flDotPermOp fl σ r r / flDotPermOp fl σ (flMulVecPermOp fl σ A p) p) := by rfl

/-- Stored Hestenes–Stiefel CG direction coefficient
`b_{j+1} = fl(fl(⟨r⁺, r⁺⟩) / fl(⟨r, r⟩))`. -/
noncomputable def hscgBeta (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) : ℝ :=
  let q := flMulVecPermOp fl σ A p
  let rr := flDotPermOp fl σ r r
  let a := fl (rr / flDotPermOp fl σ q p)
  let rNext := flSubAxpyOp fl a r q
  fl (flDotPermOp fl σ rNext rNext / rr)

theorem hscgBeta_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) :
    hscgBeta fl σ A r p =
      fl (flDotPermOp fl σ
            (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p))
            (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p)) /
          flDotPermOp fl σ r r) := by rfl

/-- One unguarded Hestenes–Stiefel CG update `(x⁺, r⁺, p⁺)` in accumulation order `σ`. -/
noncomputable def hscgStepRaw (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r p : Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  let q := flMulVecPermOp fl σ A p
  let rr := flDotPermOp fl σ r r
  let a := fl (rr / flDotPermOp fl σ q p)
  let xNext := flAxpyOp fl a x p
  let rNext := flSubAxpyOp fl a r q
  let b := fl (flDotPermOp fl σ rNext rNext / rr)
  let pNext := flAxpyOp fl b rNext p
  (xNext, rNext, pNext)

theorem hscgStepRaw_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r p : Fin n → ℝ) :
    hscgStepRaw fl σ A x r p =
      (flAxpyOp fl (hscgAlpha fl σ A r p) x p,
        flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p),
        flAxpyOp fl (hscgBeta fl σ A r p)
          (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p)) p) := by rfl

@[simp, grind =] theorem hscgStepRaw_fst (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r p : Fin n → ℝ) :
    (hscgStepRaw fl σ A x r p).1 = flAxpyOp fl (hscgAlpha fl σ A r p) x p := by rfl

@[simp, grind =] theorem hscgStepRaw_snd_fst (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r p : Fin n → ℝ) :
    (hscgStepRaw fl σ A x r p).2.1 =
      flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p) := by rfl

@[simp, grind =] theorem hscgStepRaw_snd_snd (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r p : Fin n → ℝ) :
    (hscgStepRaw fl σ A x r p).2.2 =
      flAxpyOp fl (hscgBeta fl σ A r p)
        (flSubAxpyOp fl (hscgAlpha fl σ A r p) r (flMulVecPermOp fl σ A p)) p := by rfl

/-- One step of Hestenes–Stiefel CG, terminating when `r = 0`. -/
noncomputable def hscgStep (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r p : Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  if r = 0 then (x, 0, p) else hscgStepRaw fl σ A x r p

theorem hscgStep_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r p : Fin n → ℝ) :
    hscgStep fl σ A x r p = if r = 0 then (x, 0, p) else hscgStepRaw fl σ A x r p := by rfl

@[simp, grind =] theorem hscgStep_zero_res (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x p : Fin n → ℝ) :
    hscgStep fl σ A x 0 p = (x, 0, p) := by simp [hscgStep_def]

theorem hscgStep_of_ne_zero (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) {r : Fin n → ℝ} (p : Fin n → ℝ)
    (hr : r ≠ 0) : hscgStep fl σ A x r p = hscgStepRaw fl σ A x r p := by
  simp [hscgStep_def, hr]

/-- Trajectory of Hestenes–Stiefel CG starting from an explicit stored triple `(x0, r0, p0)`. -/
noncomputable def hscgIterFrom (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 r0 p0 : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (x0, r0, p0)
  | j + 1 =>
    let s := hscgIterFrom fl σ A x0 r0 p0 j
    hscgStep fl σ A s.1 s.2.1 s.2.2

@[simp, grind =] theorem hscgIterFrom_zero (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 r0 p0 : Fin n → ℝ) :
    hscgIterFrom fl σ A x0 r0 p0 0 = (x0, r0, p0) := by rfl

@[simp, grind =] theorem hscgIterFrom_succ (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 r0 p0 : Fin n → ℝ) (j : ℕ) :
    hscgIterFrom fl σ A x0 r0 p0 (j + 1) =
      hscgStep fl σ A (hscgIterFrom fl σ A x0 r0 p0 j).1
        (hscgIterFrom fl σ A x0 r0 p0 j).2.1 (hscgIterFrom fl σ A x0 r0 p0 j).2.2 := by rfl

/-- Unguarded Hestenes–Stiefel CG trajectory taking every update unconditionally. -/
noncomputable def hscgIterRawFrom (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 r0 p0 : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (x0, r0, p0)
  | j + 1 =>
    let s := hscgIterRawFrom fl σ A x0 r0 p0 j
    hscgStepRaw fl σ A s.1 s.2.1 s.2.2

@[simp, grind =] theorem hscgIterRawFrom_zero (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 r0 p0 : Fin n → ℝ) :
    hscgIterRawFrom fl σ A x0 r0 p0 0 = (x0, r0, p0) := by rfl

@[simp, grind =] theorem hscgIterRawFrom_succ (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x0 r0 p0 : Fin n → ℝ) (j : ℕ) :
    hscgIterRawFrom fl σ A x0 r0 p0 (j + 1) =
      hscgStepRaw fl σ A (hscgIterRawFrom fl σ A x0 r0 p0 j).1
        (hscgIterRawFrom fl σ A x0 r0 p0 j).2.1 (hscgIterRawFrom fl σ A x0 r0 p0 j).2.2 := by rfl

/-- Trajectory of Hestenes–Stiefel CG initialized with `r₀ = fl(b - A x₀)` and `p₀ = r₀`. -/
noncomputable def hscgIter (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (j : ℕ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  let r0 := hscgInitRes fl σ A b x0
  hscgIterFrom fl σ A x0 r0 r0 j

theorem hscgIter_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (j : ℕ) :
    hscgIter fl σ A b x0 j =
      hscgIterFrom fl σ A x0 (hscgInitRes fl σ A b x0) (hscgInitRes fl σ A b x0) j := by rfl

@[simp, grind =] theorem hscgIter_zero (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    hscgIter fl σ A b x0 0 = (x0, hscgInitRes fl σ A b x0, hscgInitRes fl σ A b x0) := by rfl

@[simp, grind =] theorem hscgIter_succ (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (j : ℕ) :
    hscgIter fl σ A b x0 (j + 1) =
      hscgStep fl σ A (hscgIter fl σ A b x0 j).1
        (hscgIter fl σ A b x0 j).2.1 (hscgIter fl σ A b x0 j).2.2 := by rfl

end HestenesStiefelCG

/-! ### Direct Lanczos–Galerkin (Paige ordering) and MGS reorthogonalization -/

section DirectLanczos

/-- Initial direct Lanczos normalization: computes `ρ₀ = fl(⟨r₀, r₀⟩)`, `β₁ = fl(√ρ₀)`, and
`v₁ = fl(r₀ / β₁)`. -/
noncomputable def lanczosInit (fl : ℝ → ℝ) {n : ℕ} (r0 : Fin n → ℝ) : ℝ × (Fin n → ℝ) :=
  let rho0 := flDotOp fl r0 r0
  let beta1 := fl (Real.sqrt rho0)
  (beta1, if beta1 = 0 then 0 else flDivVecOp fl r0 beta1)

theorem lanczosInit_def (fl : ℝ → ℝ) {n : ℕ} (r0 : Fin n → ℝ) :
    lanczosInit fl r0 =
      (fl (Real.sqrt (flDotOp fl r0 r0)),
        if fl (Real.sqrt (flDotOp fl r0 r0)) = 0 then 0
        else flDivVecOp fl r0 (fl (Real.sqrt (flDotOp fl r0 r0)))) := by rfl

@[simp, grind =] theorem lanczosInit_fst (fl : ℝ → ℝ) {n : ℕ} (r0 : Fin n → ℝ) :
    (lanczosInit fl r0).1 = fl (Real.sqrt (flDotOp fl r0 r0)) := by rfl

/-- One step of the direct Lanczos recurrence (Paige ordering), returning
`(α_j, β_{j+1}, z_j, v_{j+1})` with `v_{j+1} = 0` if `β_{j+1} = 0`. -/
noncomputable def lanczosStep (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vPrev v : Fin n → ℝ) (beta : ℝ) : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) :=
  let q := flMulVecOp fl A v
  let w := flSubAxpyOp fl beta q vPrev
  let alpha := flDotOp fl v w
  let z := flSubAxpyOp fl alpha w v
  let rho := flDotOp fl z z
  let betaNext := fl (Real.sqrt rho)
  let vNext := if betaNext = 0 then 0 else flDivVecOp fl z betaNext
  (alpha, betaNext, z, vNext)

theorem lanczosStep_def (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vPrev v : Fin n → ℝ) (beta : ℝ) :
    lanczosStep fl A vPrev v beta =
      let q := flMulVecOp fl A v
      let w := flSubAxpyOp fl beta q vPrev
      let alpha := flDotOp fl v w
      let z := flSubAxpyOp fl alpha w v
      let betaNext := fl (Real.sqrt (flDotOp fl z z))
      (alpha, betaNext, z, if betaNext = 0 then 0 else flDivVecOp fl z betaNext) := by rfl

/-- Symmetric tridiagonal matrix `T_m` with diagonal entries `alpha 0, ..., alpha (m - 1)` and
sub/super-diagonal entries `beta 1, ..., beta (m - 1)`. -/
def lanczosTridiag {m : ℕ} (alpha beta : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then alpha i
    else if j.val = i.val + 1 then beta j
    else if i.val = j.val + 1 then beta i
    else 0

theorem lanczosTridiag_def {m : ℕ} (alpha beta : Fin m → ℝ) :
    lanczosTridiag alpha beta =
      Matrix.of fun i j ↦
        if i = j then alpha i
        else if j.val = i.val + 1 then beta j
        else if i.val = j.val + 1 then beta i
        else 0 := by rfl

@[simp, grind =] theorem lanczosTridiag_apply {m : ℕ} (alpha beta : Fin m → ℝ) (i j : Fin m) :
    lanczosTridiag alpha beta i j =
      if i = j then alpha i
      else if j.val = i.val + 1 then beta j
      else if i.val = j.val + 1 then beta i
      else 0 := by rfl

/-- `lanczosTridiag alpha beta` is always symmetric. -/
theorem lanczosTridiag_isSymm {m : ℕ} (alpha beta : Fin m → ℝ) :
    (lanczosTridiag alpha beta).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, lanczosTridiag_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hji h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
    by_cases h1 : i.val = j.val + 1
    · have h2 : ¬ j.val = i.val + 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h1),
        ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)]
    · by_cases h2 : j.val = i.val + 1
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h2),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)]

/-- Explicit `2 × 2` entries of `lanczosTridiag`. -/
theorem lanczosTridiag_fin_two (a1 a2 b2 : ℝ) :
    lanczosTridiag ![a1, a2] ![0, b2] =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a1
        | 0, 1 => b2
        | 1, 0 => b2
        | 1, 1 => a2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lanczosTridiag_apply]

/-- One modified Gram–Schmidt reorthogonalization pass of `z` against `v₁`:
`c = fl(v₁ᵀ z)`, `z⁺ = fl(z - c v₁)`. -/
def lanczosMGSReorthPass (fl : ℝ → ℝ) {n : ℕ} (v1 z : Fin n → ℝ) : Fin n → ℝ :=
  flSubAxpyOp fl (flDotOp fl v1 z) z v1

theorem lanczosMGSReorthPass_def (fl : ℝ → ℝ) {n : ℕ} (v1 z : Fin n → ℝ) :
    lanczosMGSReorthPass fl v1 z = flSubAxpyOp fl (flDotOp fl v1 z) z v1 := by rfl

/-- `ν`-pass MGS reorthogonalization after forming `z₁` in the first Lanczos step: iterates
`lanczosMGSReorthPass` `ν` times, normalizes to obtain `v₂^(ν)`, recomputes
`t₁₂^(ν) = fl(v₁ᵀ fl(A v₂^(ν)))` and `t₂₂^(ν) = fl((v₂^(ν))ᵀ fl(A v₂^(ν)))`, and forms
`T₂^(ν)`. -/
noncomputable def lanczosMGSReorthStep (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v1 z1 : Fin n → ℝ) (alpha1 : ℝ) (nu : ℕ) :
    (Fin n → ℝ) × Matrix (Fin 2) (Fin 2) ℝ :=
  let zNu := (lanczosMGSReorthPass fl v1)^[nu] z1
  let beta := fl (Real.sqrt (flDotOp fl zNu zNu))
  let v2 := if beta = 0 then 0 else flDivVecOp fl zNu beta
  let Av2 := flMulVecOp fl A v2
  let t12 := flDotOp fl v1 Av2
  let t22 := flDotOp fl v2 Av2
  (v2, lanczosTridiag ![alpha1, t22] ![0, t12])

theorem lanczosMGSReorthStep_def (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v1 z1 : Fin n → ℝ) (alpha1 : ℝ) (nu : ℕ) :
    lanczosMGSReorthStep fl A v1 z1 alpha1 nu =
      let zNu := (lanczosMGSReorthPass fl v1)^[nu] z1
      let beta := fl (Real.sqrt (flDotOp fl zNu zNu))
      let v2 := if beta = 0 then 0 else flDivVecOp fl zNu beta
      let Av2 := flMulVecOp fl A v2
      (v2, lanczosTridiag ![alpha1, flDotOp fl v2 Av2] ![0, flDotOp fl v1 Av2]) := by rfl

end DirectLanczos

end Papers.arxiv_2609_08066
