module

/- Source paper attribution (adapted work):
   Adapted from: Lili Wang, Jiewei Zhang, Aifa Wang,
   "A separating identity for matrix semirings over S_7", arXiv:2610.13981 (v1),
   https://arxiv.org/abs/2610.13981. Copyright (c) 2026 Lili Wang, Jiewei Zhang, Aifa Wang;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied. -/

public import PaperLib.Algebra.Semiring.IdempotentMatrix
public import Papers.arxiv_2610_13981.Defs

/-!
# Elementary Properties of Matrix Semirings Over `S₇`

This module develops the structural and multiplicative properties of finite square matrix semirings
`MatrixSemiring (Fin n) S7` (`M_n(S₇)`) over the three-element flat additively idempotent semiring
`S7`:

- constant matrices `S7.constMat n c` (`[c]_n`) and the distinguished constant matrices
  `S7.matJ n` (`J_n = [1]_n`), `S7.matK n` (`K_n = [a]_n`), and `S7.matOmega n`
  (`Ω_n = [∞]_n`), including double absorption of `Ω_n`, multiplicative idempotence of `J_n`, and
  absence of one- or two-sided multiplicative identities when `2 ≤ n`;
- the cubic-power dichotomy `A³ = J_n` if `A = J_n` and `A³ = Ω_n` otherwise;
- exact factorizations of `J_n` (`X * Y = J_n ↔ X = J_n ∧ Y = J_n`) and of `K_n` via column
  profile matrices `S7.colProfile u` and complemented row profile matrices `S7.rowCompProfile u`;
- the constant-matrix sandwich formula `J_n * A * J_n = [∑_{r,s} A_{r,s}]_n` and entry reflection
  forcing `A = [c]_n` whenever `(J_n * A * J_n)_{i,j} = c ∈ {1, a}`;
- injective `addIdempSemiring`-embeddings `M_m(S) ↪ M_n(S)` for `2 ≤ m ≤ n`;
- the subsemiring `M_n(S₇) \ {J_n}` (`S7.nonAllOnesSubsemiring`) and its sharp `5`-nilpotency
  (every `5`-fold product equals `Ω_n`, whereas `4`-fold products need not equal `Ω_n`).

## Main declarations

- `AddIdempSemiring.S7.constMat`, `AddIdempSemiring.S7.matJ`, `AddIdempSemiring.S7.matK`,
  `AddIdempSemiring.S7.matOmega`, `AddIdempSemiring.S7.isAbsorbingTop_matOmega`,
  `AddIdempSemiring.S7.matJ_mul_matJ`, `AddIdempSemiring.S7.matK_mul_matK`,
  `AddIdempSemiring.S7.not_forall_matJ_mul`, `AddIdempSemiring.S7.not_forall_mul_matJ`,
  `AddIdempSemiring.S7.not_exists_mul_identity`.
- `AddIdempSemiring.S7.mul_self_diag_ne_a`, `AddIdempSemiring.S7.mat_cube_eq_of_pos`,
  `AddIdempSemiring.S7.mat_cube_eq`, `AddIdempSemiring.S7.mat_powSucc_two_eq`.
- `AddIdempSemiring.S7.colProfile`, `AddIdempSemiring.S7.rowCompProfile`,
  `AddIdempSemiring.S7.colProfile_mul_rowCompProfile`,
  `AddIdempSemiring.S7.eq_matJ_of_mul_eq_matJ`, `AddIdempSemiring.S7.mul_eq_matJ_iff`,
  `AddIdempSemiring.S7.mul_eq_matK_iff`.
- `AddIdempSemiring.S7.matJ_mul_mul_matJ`,
  `AddIdempSemiring.S7.eq_constMat_of_matJ_mul_mul_matJ_apply`.
- `AddIdempSemiring.matrixSemiring_fin_nonempty_embedding`.
- `AddIdempSemiring.S7.nonAllOnesSubsemiring`,
  `AddIdempSemiring.S7.mul5_eq_matOmega_of_second_fourth_ne_matJ`,
  `AddIdempSemiring.S7.nonAllOnesSubsemiring_mul5_eq`,
  `AddIdempSemiring.S7.mul5_eq_matOmega_of_ne_matJ`,
  `AddIdempSemiring.S7.exists_mul4_ne_matOmega_of_ne_matJ`.

## Source correspondence

- Source file: `s7-matrix-varieties.tex` (`arXiv:2610.13981v1`).
- Section 1 constant matrices (`[c]_n`, `J_n`, `K_n`, `Ω_n`) and non-identity remarks:
  `AddIdempSemiring.S7.constMat`, `AddIdempSemiring.S7.matJ`, `AddIdempSemiring.S7.matK`,
  `AddIdempSemiring.S7.matOmega`, `AddIdempSemiring.S7.isAbsorbingTop_matOmega`,
  `AddIdempSemiring.S7.matJ_mul_matJ`, `AddIdempSemiring.S7.not_forall_matJ_mul`,
  `AddIdempSemiring.S7.not_forall_mul_matJ`, `AddIdempSemiring.S7.not_exists_mul_identity`.
-  and : `AddIdempSemiring.S7.mat_cube_eq`,
  `AddIdempSemiring.S7.mat_powSucc_two_eq`, `AddIdempSemiring.S7.mat_cube_eq_of_pos`.
-  and : `AddIdempSemiring.S7.colProfile`,
  `AddIdempSemiring.S7.rowCompProfile`, `AddIdempSemiring.S7.eq_matJ_of_mul_eq_matJ`,
  `AddIdempSemiring.S7.mul_eq_matJ_iff`, `AddIdempSemiring.S7.mul_eq_matK_iff`,
  `AddIdempSemiring.S7.colProfile_mul_rowCompProfile`.
- : `AddIdempSemiring.S7.matJ_mul_mul_matJ`,
  `AddIdempSemiring.S7.eq_constMat_of_matJ_mul_mul_matJ_apply`.
- : `AddIdempSemiring.matrixSemiring_fin_nonempty_embedding`.
- Sections 1 and 4 `5`-nilpotency of `M_n(S₇) \ {J_n}`:
  `AddIdempSemiring.S7.nonAllOnesSubsemiring`,
  `AddIdempSemiring.S7.nonAllOnesSubsemiring_mul5_eq`,
  `AddIdempSemiring.S7.mul5_eq_matOmega_of_ne_matJ`,
  `AddIdempSemiring.S7.exists_mul4_ne_matOmega_of_ne_matJ`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace AddIdempSemiring

/-! ### Constant Matrices `J_n`, `K_n`, and `Ω_n` Over `S₇` -/

/-- Constant `n × n` matrix `[c]_n` over `S7` with every entry equal to `c`. -/
def S7.constMat (n : ℕ) (c : S7) : MatrixSemiring (Fin n) S7 :=
  MatrixSemiring.const (Fin n) c

/-- Definitional equality between `S7.constMat n c` and `MatrixSemiring.const (Fin n) c`. -/
theorem S7.constMat_def (n : ℕ) (c : S7) :
    S7.constMat n c = MatrixSemiring.const (Fin n) c := rfl

@[simp, grind =] theorem S7.constMat_apply (n : ℕ) (c : S7) (i j : Fin n) :
    S7.constMat n c i j = c := rfl

@[simp] theorem S7.constMat_add (n : ℕ) (x y : S7) :
    S7.constMat n x + S7.constMat n y = S7.constMat n (x + y) :=
  MatrixSemiring.const_add x y

@[simp] theorem S7.constMat_mul (n : ℕ) (x y : S7) :
    S7.constMat n x * S7.constMat n y = S7.constMat n (x * y) :=
  MatrixSemiring.const_mul x y

/-- For `0 < n`, the constant-matrix map `S7.constMat n : S7 → MatrixSemiring (Fin n) S7` is
injective. -/
theorem S7.constMat_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (S7.constMat n) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact MatrixSemiring.const_injective (Fin n)

/-- For `0 < n`, two constant matrices over `S7` are equal if and only if their scalar entries are
equal. -/
theorem S7.constMat_eq_constMat_iff {n : ℕ} (hn : 0 < n) {x y : S7} :
    S7.constMat n x = S7.constMat n y ↔ x = y :=
  (S7.constMat_injective hn).eq_iff

/-- All-ones `n × n` matrix `J_n = [1]_n` over `S7`. -/
def S7.matJ (n : ℕ) : MatrixSemiring (Fin n) S7 :=
  S7.constMat n .one

/-- Definitional unfolding of `S7.matJ`. -/
theorem S7.matJ_def (n : ℕ) : S7.matJ n = S7.constMat n .one := rfl

@[simp, grind =] theorem S7.matJ_apply (n : ℕ) (i j : Fin n) :
    S7.matJ n i j = .one := rfl

/-- Constant-`a` `n × n` matrix `K_n = [a]_n` over `S7`. -/
def S7.matK (n : ℕ) : MatrixSemiring (Fin n) S7 :=
  S7.constMat n .a

/-- Definitional unfolding of `S7.matK`. -/
theorem S7.matK_def (n : ℕ) : S7.matK n = S7.constMat n .a := rfl

@[simp, grind =] theorem S7.matK_apply (n : ℕ) (i j : Fin n) :
    S7.matK n i j = .a := rfl

/-- Constant-`∞` `n × n` matrix `Ω_n = [∞]_n` over `S7`. -/
def S7.matOmega (n : ℕ) : MatrixSemiring (Fin n) S7 :=
  S7.constMat n .infty

/-- Definitional unfolding of `S7.matOmega`. -/
theorem S7.matOmega_def (n : ℕ) : S7.matOmega n = S7.constMat n .infty := rfl

@[simp, grind =] theorem S7.matOmega_apply (n : ℕ) (i j : Fin n) :
    S7.matOmega n i j = .infty := rfl

/-- For `0 < n`, `J_n` and `K_n` are distinct. -/
theorem S7.matJ_ne_matK {n : ℕ} (hn : 0 < n) : S7.matJ n ≠ S7.matK n := by
  rw [S7.matJ_def, S7.matK_def, ne_eq, S7.constMat_eq_constMat_iff hn]
  decide

/-- For `0 < n`, `J_n` and `Ω_n` are distinct. -/
theorem S7.matJ_ne_matOmega {n : ℕ} (hn : 0 < n) : S7.matJ n ≠ S7.matOmega n := by
  rw [S7.matJ_def, S7.matOmega_def, ne_eq, S7.constMat_eq_constMat_iff hn]
  decide

/-- For `0 < n`, `K_n` and `Ω_n` are distinct. -/
theorem S7.matK_ne_matOmega {n : ℕ} (hn : 0 < n) : S7.matK n ≠ S7.matOmega n := by
  rw [S7.matK_def, S7.matOmega_def, ne_eq, S7.constMat_eq_constMat_iff hn]
  decide

/-- The constant-`∞` matrix `Ω_n` is the additive maximum and two-sided multiplicative zero of
`MatrixSemiring (Fin n) S7`. -/
theorem S7.isAbsorbingTop_matOmega (n : ℕ) : IsAbsorbingTop (S7.matOmega n) :=
  MatrixSemiring.isAbsorbingTop_const (Fin n) S7.isAbsorbingTop_infty

@[simp, grind =] theorem S7.add_matOmega {n : ℕ} (A : MatrixSemiring (Fin n) S7) :
    A + S7.matOmega n = S7.matOmega n :=
  (S7.isAbsorbingTop_matOmega n).add_top A

@[simp, grind =] theorem S7.matOmega_add {n : ℕ} (A : MatrixSemiring (Fin n) S7) :
    S7.matOmega n + A = S7.matOmega n :=
  (S7.isAbsorbingTop_matOmega n).top_add A

@[simp, grind =] theorem S7.mul_matOmega {n : ℕ} (A : MatrixSemiring (Fin n) S7) :
    A * S7.matOmega n = S7.matOmega n :=
  (S7.isAbsorbingTop_matOmega n).mul_top A

@[simp, grind =] theorem S7.matOmega_mul {n : ℕ} (A : MatrixSemiring (Fin n) S7) :
    S7.matOmega n * A = S7.matOmega n :=
  (S7.isAbsorbingTop_matOmega n).top_mul A

/-- Every `n × n` matrix over `S7` lies below `Ω_n` in the natural partial order `natLE`. -/
theorem S7.natLE_matOmega {n : ℕ} (A : MatrixSemiring (Fin n) S7) :
    natLE A (S7.matOmega n) := by
  rw [natLE_iff, S7.add_matOmega]

/-- The all-ones matrix `J_n` is multiplicatively idempotent (`J_n * J_n = J_n`). -/
@[simp, grind =] theorem S7.matJ_mul_matJ (n : ℕ) :
    S7.matJ n * S7.matJ n = S7.matJ n := by
  rw [S7.matJ_def, S7.constMat_mul, S7.one_mul]

/-- The square of `K_n` equals `Ω_n` (`K_n * K_n = Ω_n`). -/
@[simp, grind =] theorem S7.matK_mul_matK (n : ℕ) :
    S7.matK n * S7.matK n = S7.matOmega n := by
  rw [S7.matK_def, S7.matOmega_def, S7.constMat_mul, S7.a_mul_a]

@[simp, grind =] theorem S7.matJ_mul_matK (n : ℕ) :
    S7.matJ n * S7.matK n = S7.matK n := by
  rw [S7.matJ_def, S7.matK_def, S7.constMat_mul, S7.one_mul]

@[simp, grind =] theorem S7.matK_mul_matJ (n : ℕ) :
    S7.matK n * S7.matJ n = S7.matK n := by
  rw [S7.matK_def, S7.matJ_def, S7.constMat_mul, S7.mul_one]

/-- When `2 ≤ n`, `J_n` is not a left multiplicative identity of `MatrixSemiring (Fin n) S7`. -/
theorem S7.not_forall_matJ_mul {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ A : MatrixSemiring (Fin n) S7, S7.matJ n * A = A := by
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by simp [i₀, i₁]
  let A : MatrixSemiring (Fin n) S7 := MatrixSemiring.of fun i _ ↦ if i = i₀ then .one else .infty
  have hentry : (S7.matJ n * A) i₀ i₀ = A i₀ i₀ :=
    congrArg (fun M : MatrixSemiring (Fin n) S7 ↦ M i₀ i₀) (h A)
  have hsum : (S7.matJ n * A) i₀ i₀ = .infty := by
    rw [MatrixSemiring.mul_apply]
    exact S7.finsetSum_eq_infty_of_mem _ (Finset.mem_univ i₁) (by simp [A, hi])
  have ha0 : A i₀ i₀ = .one := by simp [A]
  rw [hsum, ha0] at hentry
  cases hentry

/-- When `2 ≤ n`, `J_n` is not a right multiplicative identity of `MatrixSemiring (Fin n) S7`. -/
theorem S7.not_forall_mul_matJ {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ A : MatrixSemiring (Fin n) S7, A * S7.matJ n = A := by
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by simp [i₀, i₁]
  let A : MatrixSemiring (Fin n) S7 := MatrixSemiring.of fun _ j ↦ if j = i₀ then .one else .infty
  have hentry : (A * S7.matJ n) i₀ i₀ = A i₀ i₀ :=
    congrArg (fun M : MatrixSemiring (Fin n) S7 ↦ M i₀ i₀) (h A)
  have hsum : (A * S7.matJ n) i₀ i₀ = .infty := by
    rw [MatrixSemiring.mul_apply]
    exact S7.finsetSum_eq_infty_of_mem _ (Finset.mem_univ i₁) (by simp [A, hi])
  have ha0 : A i₀ i₀ = .one := by simp [A]
  rw [hsum, ha0] at hentry
  cases hentry

/-- When `2 ≤ n`, `MatrixSemiring (Fin n) S7` has no two-sided multiplicative identity. -/
theorem S7.not_exists_mul_identity {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ I : MatrixSemiring (Fin n) S7, ∀ A, I * A = A ∧ A * I = A := by
  rintro ⟨I, hI⟩
  have hIJ : I * S7.matJ n = S7.matJ n := (hI (S7.matJ n)).1
  have hI_eq : I = S7.matJ n := by
    ext i k
    have hentry : (I * S7.matJ n) i i = .one := by rw [hIJ, S7.matJ_apply]
    rw [MatrixSemiring.mul_apply, S7.finsetSum_eq_iff _ (Or.inl rfl)] at hentry
    have hk := hentry k (Finset.mem_univ k)
    simpa using hk
  exact S7.not_forall_matJ_mul hn fun A ↦ by rw [← hI_eq]; exact (hI A).1

/-! ### Cubic-Power Property and Diagonal Squares -/

private lemma mul_entry_natLE {n : ℕ} (A B : MatrixSemiring (Fin n) S7) (i k j : Fin n) :
    natLE (A i k * B k j) ((A * B) i j) := by
  rw [MatrixSemiring.mul_apply]
  exact natLE_finsetSum (@Finset.univ_nonempty (Fin n) _ ⟨i⟩)
    (fun m ↦ A i m * B m j) (Finset.mem_univ k)

private lemma exists_ne_one_of_ne_matJ {n : ℕ} {A : MatrixSemiring (Fin n) S7}
    (hA : A ≠ S7.matJ n) : ∃ i j : Fin n, A i j ≠ .one := by
  by_contra hall
  push Not at hall
  exact hA (MatrixSemiring.ext hall)

/-- No diagonal entry of a matrix square `Z * Z` over `S7` equals `a`. -/
theorem S7.mul_self_diag_ne_a {n : ℕ} (Z : MatrixSemiring (Fin n) S7) (i : Fin n) :
    (Z * Z) i i ≠ .a := by
  intro h
  rw [MatrixSemiring.mul_apply, S7.finsetSum_eq_iff _ (Or.inr rfl)] at h
  exact S7.mul_self_ne_a (Z i i) (h i (Finset.mem_univ i))

/-- **Cubic-power dichotomy (`1 ≤ n`)**: for every `A : MatrixSemiring (Fin n) S7` (`1 ≤ n`),
`A * A * A` equals `J_n` if `A = J_n` and `Ω_n` otherwise. -/
theorem S7.mat_cube_eq_of_pos {n : ℕ} (hn : 1 ≤ n) (A : MatrixSemiring (Fin n) S7) :
    A * A * A = if A = S7.matJ n then S7.matJ n else S7.matOmega n := by
  by_cases hA : A = S7.matJ n
  · simp [hA]
  · simp only [hA, ↓reduceIte]
    let hu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    ext i j
    rw [S7.matOmega_apply]
    have hdom : ∀ k l : Fin n, natLE (A i k * A k l * A l j) ((A * A * A) i j) := by
      intro k l
      rw [MatrixSemiring.mul_apply_finsetSum hu (A * A) A i j]
      refine natLE_trans (mul_natLE_mul_right ?_ (A l j))
        (natLE_finsetSum hu (fun m ↦ (A * A) i m * A m j) (Finset.mem_univ l))
      rw [MatrixSemiring.mul_apply_finsetSum hu A A i l]
      exact natLE_finsetSum hu (fun m ↦ A i m * A m l) (Finset.mem_univ k)
    cases hval : (A * A * A) i j with
    | infty => rfl
    | one =>
      exfalso
      apply hA
      ext k l
      have hkl := (S7.natLE_iff_of_ne_infty (by decide : S7.one ≠ .infty)).mp
        (hval ▸ hdom k l)
      exact (S7.mul3_eq_one_iff.mp hkl).2.1
    | a =>
      exfalso
      have hii : A i i * A i i * A i j = .a :=
        (S7.natLE_iff_of_ne_infty (by decide : S7.a ≠ .infty)).mp (hval ▸ hdom i i)
      have haij : A i j = .a := by
        rcases S7.mul3_eq_a_iff.mp hii with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
        · exact absurd h2 (by rw [h1]; decide)
        · exact absurd h1 (by rw [h2]; decide)
        · exact h3
      have hiji : A i j * A j i * A i j = .a :=
        (S7.natLE_iff_of_ne_infty (by decide : S7.a ≠ .infty)).mp (hval ▸ hdom j i)
      rw [haij] at hiji
      exact absurd hiji (by cases A j i <;> decide)

/-- **Cubic-power dichotomy**: for `2 ≤ n` and every `A : MatrixSemiring (Fin n) S7`, `A * A * A`
equals `J_n` if `A = J_n` and `Ω_n` otherwise. -/
theorem S7.mat_cube_eq {n : ℕ} (hn : 2 ≤ n) (A : MatrixSemiring (Fin n) S7) :
    A * A * A = if A = S7.matJ n then S7.matJ n else S7.matOmega n :=
  S7.mat_cube_eq_of_pos (by omega) A

/-- Positive-power form of `S7.mat_cube_eq`: for `2 ≤ n` and `A : MatrixSemiring (Fin n) S7`,
`powSucc A 2` equals `J_n` if `A = J_n` and `Ω_n` otherwise. -/
theorem S7.mat_powSucc_two_eq {n : ℕ} (hn : 2 ≤ n) (A : MatrixSemiring (Fin n) S7) :
    powSucc A 2 = if A = S7.matJ n then S7.matJ n else S7.matOmega n :=
  S7.mat_cube_eq hn A

/-! ### Factorizations of `J_n` and `K_n` via Profile Matrices -/

/-- Column profile matrix over `S7` whose `(r, k)`-entry is `u k`. -/
def S7.colProfile {n : ℕ} (u : Fin n → S7) : MatrixSemiring (Fin n) S7 :=
  MatrixSemiring.of fun _ k ↦ u k

/-- Definitional unfolding of `S7.colProfile`. -/
theorem S7.colProfile_def {n : ℕ} (u : Fin n → S7) :
    S7.colProfile u = MatrixSemiring.of fun _ k ↦ u k := rfl

@[simp, grind =] theorem S7.colProfile_apply {n : ℕ} (u : Fin n → S7) (r k : Fin n) :
    S7.colProfile u r k = u k := rfl

/-- Complemented row profile matrix over `S7` whose `(k, s)`-entry is `(u k).comp`. -/
def S7.rowCompProfile {n : ℕ} (u : Fin n → S7) : MatrixSemiring (Fin n) S7 :=
  MatrixSemiring.of fun k _ ↦ (u k).comp

/-- Definitional unfolding of `S7.rowCompProfile`. -/
theorem S7.rowCompProfile_def {n : ℕ} (u : Fin n → S7) :
    S7.rowCompProfile u = MatrixSemiring.of fun k _ ↦ (u k).comp := rfl

@[simp, grind =] theorem S7.rowCompProfile_apply {n : ℕ} (u : Fin n → S7) (k s : Fin n) :
    S7.rowCompProfile u k s = (u k).comp := rfl

@[simp, grind =] theorem S7.matJ_mul_colProfile {n : ℕ} (u : Fin n → S7) :
    S7.matJ n * S7.colProfile u = S7.colProfile u := by
  ext i j
  simp

@[simp, grind =] theorem S7.matK_mul_colProfile {n : ℕ} (u : Fin n → S7) :
    S7.matK n * S7.colProfile u = S7.colProfile (fun j ↦ .a * u j) := by
  ext i j
  simp

@[simp, grind =] theorem S7.rowCompProfile_mul_matJ {n : ℕ} (u : Fin n → S7) :
    S7.rowCompProfile u * S7.matJ n = S7.rowCompProfile u := by
  ext i j
  simp

/-- For any profile `u : Fin n → S7` with entries in `{1, a}`, multiplying `S7.colProfile u` by
`S7.rowCompProfile u` yields `K_n`. -/
theorem S7.colProfile_mul_rowCompProfile {n : ℕ} {u : Fin n → S7}
    (hu : ∀ k, u k = .one ∨ u k = .a) :
    S7.colProfile u * S7.rowCompProfile u = S7.matK n := by
  ext r s
  let hr : (Finset.univ : Finset (Fin n)).Nonempty := @Finset.univ_nonempty (Fin n) _ ⟨r⟩
  rw [MatrixSemiring.mul_apply_finsetSum hr, S7.matK_apply]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      S7.colProfile u r k * S7.rowCompProfile u k s = .a := by
    intro k _
    rw [S7.colProfile_apply, S7.rowCompProfile_apply]
    exact S7.mul_comp_of_ne_infty (S7.eq_one_or_eq_a_iff_ne_infty.mp (hu k))
  rw [finsetSum_congr hr hr rfl hterm, finsetSum_const]

/-- For `1 ≤ n`, if `X * Y = J_n` in `MatrixSemiring (Fin n) S7`, then `X = J_n` and `Y = J_n`. -/
theorem S7.eq_matJ_of_mul_eq_matJ_of_pos {n : ℕ} (hn : 1 ≤ n)
    {X Y : MatrixSemiring (Fin n) S7} (h : X * Y = S7.matJ n) :
    X = S7.matJ n ∧ Y = S7.matJ n := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hpair : ∀ r k s : Fin n, X r k * Y k s = .one := by
    intro r k s
    have hrs : (X * Y) r s = .one := by rw [h, S7.matJ_apply]
    rw [MatrixSemiring.mul_apply, S7.finsetSum_eq_iff _ (Or.inl rfl)] at hrs
    exact hrs k (Finset.mem_univ k)
  exact ⟨MatrixSemiring.ext fun r k ↦ (S7.mul_eq_one_iff.mp (hpair r k i₀)).1,
    MatrixSemiring.ext fun k s ↦ (S7.mul_eq_one_iff.mp (hpair i₀ k s)).2⟩

/-- For `2 ≤ n`, if `X * Y = J_n` in `MatrixSemiring (Fin n) S7`, then `X = J_n` and `Y = J_n`. -/
theorem S7.eq_matJ_of_mul_eq_matJ {n : ℕ} (hn : 2 ≤ n)
    {X Y : MatrixSemiring (Fin n) S7} (h : X * Y = S7.matJ n) :
    X = S7.matJ n ∧ Y = S7.matJ n :=
  S7.eq_matJ_of_mul_eq_matJ_of_pos (by omega) h

/-- For `1 ≤ n`, `X * Y = J_n` holds in `MatrixSemiring (Fin n) S7` if and only if `X = J_n` and
`Y = J_n`. -/
theorem S7.mul_eq_matJ_iff_of_pos {n : ℕ} (hn : 1 ≤ n)
    {X Y : MatrixSemiring (Fin n) S7} :
    X * Y = S7.matJ n ↔ X = S7.matJ n ∧ Y = S7.matJ n :=
  ⟨S7.eq_matJ_of_mul_eq_matJ_of_pos hn, by rintro ⟨rfl, rfl⟩; exact S7.matJ_mul_matJ n⟩

/-- For `2 ≤ n`, `X * Y = J_n` holds in `MatrixSemiring (Fin n) S7` if and only if `X = J_n` and
`Y = J_n`. -/
theorem S7.mul_eq_matJ_iff {n : ℕ} (hn : 2 ≤ n)
    {X Y : MatrixSemiring (Fin n) S7} :
    X * Y = S7.matJ n ↔ X = S7.matJ n ∧ Y = S7.matJ n :=
  S7.mul_eq_matJ_iff_of_pos (by omega)

/-- **Factorization of `K_n` (`1 ≤ n`)**: `X * Y = K_n` holds in `MatrixSemiring (Fin n) S7` if
and only if there exists `u : Fin n → S7` with values in `{1, a}` such that `X r k = u k` and
`Y k s = (u k).comp` for all `r, k, s : Fin n`. -/
theorem S7.mul_eq_matK_iff_of_pos {n : ℕ} (hn : 1 ≤ n)
    {X Y : MatrixSemiring (Fin n) S7} :
    X * Y = S7.matK n ↔
      ∃ u : Fin n → S7, (∀ k, u k = .one ∨ u k = .a) ∧
        (∀ r k, X r k = u k) ∧ (∀ k s, Y k s = (u k).comp) := by
  constructor
  · intro h
    let i₀ : Fin n := ⟨0, hn⟩
    have hpair : ∀ r k s : Fin n, X r k * Y k s = .a := by
      intro r k s
      have hrs : (X * Y) r s = .a := by rw [h, S7.matK_apply]
      rw [MatrixSemiring.mul_apply, S7.finsetSum_eq_iff _ (Or.inr rfl)] at hrs
      exact hrs k (Finset.mem_univ k)
    let u : Fin n → S7 := fun k ↦ X i₀ k
    have hu : ∀ k, u k = .one ∨ u k = .a := by
      intro k
      rcases S7.mul_eq_a_iff.mp (hpair i₀ k i₀) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hY : ∀ k s, Y k s = (u k).comp := by
      intro k s
      have hks : u k * Y k s = .a := hpair i₀ k s
      rcases hu k with hk | hk
      · rw [hk] at hks ⊢
        simpa using hks
      · rw [hk] at hks ⊢
        rcases S7.mul_eq_a_iff.mp hks with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · simpa using h2
    have hX : ∀ r k, X r k = u k := by
      intro r k
      have hrk : X r k * (u k).comp = .a := by
        rw [← hY k i₀]
        exact hpair r k i₀
      rcases hu k with hk | hk
      · rw [hk, S7.comp_one] at hrk
        rcases S7.mul_eq_a_iff.mp hrk with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1.trans hk.symm
        · cases h2
      · rw [hk, S7.comp_a, S7.mul_one] at hrk
        exact hrk.trans hk.symm
    exact ⟨u, hu, hX, hY⟩
  · rintro ⟨u, hu, hX, hY⟩
    have hX' : X = S7.colProfile u := MatrixSemiring.ext hX
    have hY' : Y = S7.rowCompProfile u := MatrixSemiring.ext hY
    rw [hX', hY', S7.colProfile_mul_rowCompProfile hu]

/-- **Factorization of `K_n`**: for `2 ≤ n`, `X * Y = K_n` holds in `MatrixSemiring (Fin n) S7` if
and only if there exists `u : Fin n → S7` with values in `{1, a}` such that `X r k = u k` and
`Y k s = (u k).comp` for all `r, k, s : Fin n`. -/
theorem S7.mul_eq_matK_iff {n : ℕ} (hn : 2 ≤ n)
    {X Y : MatrixSemiring (Fin n) S7} :
    X * Y = S7.matK n ↔
      ∃ u : Fin n → S7, (∀ k, u k = .one ∨ u k = .a) ∧
        (∀ r k, X r k = u k) ∧ (∀ k s, Y k s = (u k).comp) :=
  S7.mul_eq_matK_iff_of_pos (by omega)

/-! ### Sandwich Identity and Matrix Embeddings -/

/-- **Sandwich identity over `S7`**: for `1 ≤ n` and any `A : MatrixSemiring (Fin n) S7`,
`J_n * A * J_n` is the constant matrix whose entry is the sum of all entries of `A`. -/
theorem S7.matJ_mul_mul_matJ {n : ℕ} (hn : 1 ≤ n) (A : MatrixSemiring (Fin n) S7) :
    S7.matJ n * A * S7.matJ n =
      S7.constMat n (finsetSum Finset.univ
        (by have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; exact Finset.univ_nonempty)
        fun p : Fin n × Fin n ↦ A p.1 p.2) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [S7.matJ_def, S7.constMat_def, S7.constMat_def]
  exact MatrixSemiring.const_mul_mul_const_of_mul_id S7.one_mul S7.mul_one A

/-- If any entry `(i, j)` of `J_n * A * J_n` equals `c ∈ {1, a}`, then `A` equals the constant
matrix `[c]_n`. -/
theorem S7.eq_constMat_of_matJ_mul_mul_matJ_apply {n : ℕ} {A : MatrixSemiring (Fin n) S7}
    {i j : Fin n} {c : S7} (hc : c = .one ∨ c = .a)
    (h : (S7.matJ n * A * S7.matJ n) i j = c) :
    A = S7.constMat n c := by
  have hn : 1 ≤ n := by have := i.2; omega
  rw [S7.matJ_mul_mul_matJ hn A, S7.constMat_apply, S7.finsetSum_eq_iff _ hc] at h
  exact MatrixSemiring.ext fun r s ↦ h (r, s) (Finset.mem_univ (r, s))

/-- **Matrix semiring embedding**: for any constant-free additively idempotent semiring `S` and
integers `2 ≤ m ≤ n`, `MatrixSemiring (Fin m) S` embeds into `MatrixSemiring (Fin n) S` in the
signature `FirstOrder.Language.addIdempSemiring`. -/
theorem matrixSemiring_fin_nonempty_embedding (S : Type u) [AddIdempSemiring S] {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    Nonempty (MatrixSemiring (Fin m) S ↪[FirstOrder.Language.addIdempSemiring]
      MatrixSemiring (Fin n) S) :=
  ⟨MatrixSemiring.finEmbedding S (by omega) hmn⟩

/-! ### The Non-All-Ones Subsemiring `M_n(S₇) \ {J_n}` and Sharp `5`-Nilpotency -/

/-- The complement `M_n(S₇) \ {J_n}` (`2 ≤ n`) as an `addIdempSemiring`-substructure of
`MatrixSemiring (Fin n) S7`. -/
def S7.nonAllOnesSubsemiring (n : ℕ) (hn : 2 ≤ n) :
    FirstOrder.Language.addIdempSemiring.Substructure (MatrixSemiring (Fin n) S7) where
  carrier := {A | A ≠ S7.matJ n}
  fun_mem := fun {_} f xs hx ↦ by
    cases f with
    | add =>
      change xs 0 + xs 1 ≠ S7.matJ n
      intro hadd
      obtain ⟨r, s, hrs⟩ := exists_ne_one_of_ne_matJ (hx 0)
      have hentry : xs 0 r s + xs 1 r s = .one := by
        simpa using congrArg (fun M : MatrixSemiring (Fin n) S7 ↦ M r s) hadd
      exact hrs ((S7.add_eq_iff_of_ne_infty (by decide : S7.one ≠ .infty)).mp hentry).1
    | mul =>
      change xs 0 * xs 1 ≠ S7.matJ n
      intro hmul
      exact hx 0 (S7.eq_matJ_of_mul_eq_matJ hn hmul).1

/-- Definitional carrier of `S7.nonAllOnesSubsemiring`. -/
theorem S7.nonAllOnesSubsemiring_def (n : ℕ) (hn : 2 ≤ n) :
    (S7.nonAllOnesSubsemiring n hn : Set (MatrixSemiring (Fin n) S7)) =
      {A | A ≠ S7.matJ n} := rfl

@[simp, grind =] theorem S7.mem_nonAllOnesSubsemiring_iff {n : ℕ} (hn : 2 ≤ n)
    {A : MatrixSemiring (Fin n) S7} :
    A ∈ S7.nonAllOnesSubsemiring n hn ↔ A ≠ S7.matJ n := Iff.rfl

/-- For `2 ≤ n`, `Ω_n` belongs to `S7.nonAllOnesSubsemiring n hn`. -/
theorem S7.matOmega_mem_nonAllOnesSubsemiring {n : ℕ} (hn : 2 ≤ n) :
    S7.matOmega n ∈ S7.nonAllOnesSubsemiring n hn :=
  (S7.matJ_ne_matOmega (by omega)).symm

/-- For `2 ≤ n`, `K_n` belongs to `S7.nonAllOnesSubsemiring n hn`. -/
theorem S7.matK_mem_nonAllOnesSubsemiring {n : ℕ} (hn : 2 ≤ n) :
    S7.matK n ∈ S7.nonAllOnesSubsemiring n hn :=
  (S7.matJ_ne_matK (by omega)).symm

private lemma mul5_eq_infty_of_second_fourth_ne_one {x₁ x₂ x₃ x₄ x₅ : S7}
    (h₂ : x₂ ≠ .one) (h₄ : x₄ ≠ .one) : x₁ * x₂ * x₃ * x₄ * x₅ = .infty := by
  have h24 : x₂ * x₄ = .infty := by
    cases x₂ <;> cases x₄ <;> first | exact (h₂ rfl).elim | exact (h₄ rfl).elim | rfl
  calc x₁ * x₂ * x₃ * x₄ * x₅
      = (x₁ * x₃ * x₅) * (x₂ * x₄) := by ac_rfl
    _ = .infty := by rw [h24, S7.mul_infty]

/-- In `MatrixSemiring (Fin n) S7`, any `5`-fold product `A₁ * A₂ * A₃ * A₄ * A₅` with
`A₂ ≠ J_n` and `A₄ ≠ J_n` equals `Ω_n`. -/
theorem S7.mul5_eq_matOmega_of_second_fourth_ne_matJ {n : ℕ}
    (A₁ : MatrixSemiring (Fin n) S7) {A₂ : MatrixSemiring (Fin n) S7} (h₂ : A₂ ≠ S7.matJ n)
    (A₃ : MatrixSemiring (Fin n) S7) {A₄ : MatrixSemiring (Fin n) S7} (h₄ : A₄ ≠ S7.matJ n)
    (A₅ : MatrixSemiring (Fin n) S7) :
    A₁ * A₂ * A₃ * A₄ * A₅ = S7.matOmega n := by
  obtain ⟨r₂, s₂, hr₂⟩ := exists_ne_one_of_ne_matJ h₂
  obtain ⟨r₄, s₄, hr₄⟩ := exists_ne_one_of_ne_matJ h₄
  ext i₀ i₅
  have hle₁ : natLE (A₁ i₀ r₂ * A₂ r₂ s₂) ((A₁ * A₂) i₀ s₂) :=
    mul_entry_natLE A₁ A₂ i₀ r₂ s₂
  have hle₂ : natLE (A₁ i₀ r₂ * A₂ r₂ s₂ * A₃ s₂ r₄) ((A₁ * A₂ * A₃) i₀ r₄) :=
    natLE_trans (mul_natLE_mul_right hle₁ (A₃ s₂ r₄))
      (mul_entry_natLE (A₁ * A₂) A₃ i₀ s₂ r₄)
  have hle₃ : natLE (A₁ i₀ r₂ * A₂ r₂ s₂ * A₃ s₂ r₄ * A₄ r₄ s₄)
      ((A₁ * A₂ * A₃ * A₄) i₀ s₄) :=
    natLE_trans (mul_natLE_mul_right hle₂ (A₄ r₄ s₄))
      (mul_entry_natLE (A₁ * A₂ * A₃) A₄ i₀ r₄ s₄)
  have hle₄ : natLE (A₁ i₀ r₂ * A₂ r₂ s₂ * A₃ s₂ r₄ * A₄ r₄ s₄ * A₅ s₄ i₅)
      ((A₁ * A₂ * A₃ * A₄ * A₅) i₀ i₅) :=
    natLE_trans (mul_natLE_mul_right hle₃ (A₅ s₄ i₅))
      (mul_entry_natLE (A₁ * A₂ * A₃ * A₄) A₅ i₀ s₄ i₅)
  rw [mul5_eq_infty_of_second_fourth_ne_one hr₂ hr₄, natLE_iff, S7.infty_add] at hle₄
  exact hle₄.symm

/-- The multiplicative reduct of the subsemiring `S7.nonAllOnesSubsemiring n hn` (`2 ≤ n`) is
`5`-nilpotent with absorbing element `Ω_n`. -/
theorem S7.nonAllOnesSubsemiring_mul5_eq {n : ℕ} (hn : 2 ≤ n)
    (X₁ X₂ X₃ X₄ X₅ : S7.nonAllOnesSubsemiring n hn) :
    X₁ * X₂ * X₃ * X₄ * X₅ =
      ⟨S7.matOmega n, S7.matOmega_mem_nonAllOnesSubsemiring hn⟩ :=
  Subtype.ext (S7.mul5_eq_matOmega_of_second_fourth_ne_matJ X₁.1 X₂.2 X₃.1 X₄.2 X₅.1)

/-- **`5`-nilpotency of `M_n(S₇) \ {J_n}`**: for `2 ≤ n`, the product of any five matrices in
`MatrixSemiring (Fin n) S7` distinct from `J_n` equals `Ω_n`. -/
theorem S7.mul5_eq_matOmega_of_ne_matJ {n : ℕ} (hn : 2 ≤ n)
    {A₁ A₂ A₃ A₄ A₅ : MatrixSemiring (Fin n) S7}
    (h₁ : A₁ ≠ S7.matJ n) (h₂ : A₂ ≠ S7.matJ n) (h₃ : A₃ ≠ S7.matJ n)
    (h₄ : A₄ ≠ S7.matJ n) (h₅ : A₅ ≠ S7.matJ n) :
    A₁ * A₂ * A₃ * A₄ * A₅ = S7.matOmega n :=
  congrArg Subtype.val
    (S7.nonAllOnesSubsemiring_mul5_eq hn ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩ ⟨A₄, h₄⟩ ⟨A₅, h₅⟩)

/-- **Sharpness of nilpotency index `5`**: for every `2 ≤ n`, there exist four matrices in
`MatrixSemiring (Fin n) S7` distinct from `J_n` whose product is distinct from `Ω_n`. -/
theorem S7.exists_mul4_ne_matOmega_of_ne_matJ {n : ℕ} (hn : 2 ≤ n) :
    ∃ A₁ A₂ A₃ A₄ : MatrixSemiring (Fin n) S7,
      A₁ ≠ S7.matJ n ∧ A₂ ≠ S7.matJ n ∧ A₃ ≠ S7.matJ n ∧ A₄ ≠ S7.matJ n ∧
        A₁ * A₂ * A₃ * A₄ ≠ S7.matOmega n := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by simp [i₀, i₁]
  let hu₀ : (Finset.univ : Finset (Fin n)).Nonempty := @Finset.univ_nonempty (Fin n) _ ⟨i₀⟩
  let u : Fin n → S7 := fun k ↦ if k = i₀ then .one else .a
  have hu : ∀ k, u k = .one ∨ u k = .a := by
    intro k
    by_cases hk : k = i₀ <;> simp [u, hk]
  let A₁ : MatrixSemiring (Fin n) S7 :=
    MatrixSemiring.of fun r _ ↦ if r = i₀ then .one else .a
  let A₂ : MatrixSemiring (Fin n) S7 := S7.colProfile u
  let A₃ : MatrixSemiring (Fin n) S7 := S7.rowCompProfile u
  have hA₁ : A₁ ≠ S7.matJ n := by
    intro h
    have hentry := congrArg (fun M : MatrixSemiring (Fin n) S7 ↦ M i₁ i₀) h
    simp [A₁, hi] at hentry
  have hA₂ : A₂ ≠ S7.matJ n := by
    intro h
    have hentry := congrArg (fun M : MatrixSemiring (Fin n) S7 ↦ M i₀ i₁) h
    simp [A₂, u, hi] at hentry
  have hA₃ : A₃ ≠ S7.matJ n := by
    intro h
    have hentry := congrArg (fun M : MatrixSemiring (Fin n) S7 ↦ M i₀ i₀) h
    simp [A₃, u] at hentry
  refine ⟨A₁, A₂, A₃, A₂, hA₁, hA₂, hA₃, hA₂, ?_⟩
  intro hprod
  have h23 : A₂ * A₃ = S7.matK n := S7.colProfile_mul_rowCompProfile hu
  have h123 : ∀ k : Fin n, (A₁ * S7.matK n) i₀ k = .a := by
    intro k
    rw [MatrixSemiring.mul_apply_finsetSum hu₀]
    have hterm : ∀ m ∈ (Finset.univ : Finset (Fin n)),
        A₁ i₀ m * S7.matK n m k = .a := by
      intro m _
      simp [A₁]
    rw [finsetSum_congr hu₀ hu₀ rfl hterm, finsetSum_const]
  have hval : (A₁ * A₂ * A₃ * A₂) i₀ i₀ = .a := by
    have hassoc : A₁ * A₂ * A₃ * A₂ = (A₁ * (A₂ * A₃)) * A₂ := by
      rw [mul_assoc A₁ A₂ A₃]
    rw [hassoc, h23, MatrixSemiring.mul_apply_finsetSum hu₀]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        (A₁ * S7.matK n) i₀ k * A₂ k i₀ = .a := by
      intro k _
      rw [h123 k]
      simp [A₂, u]
    rw [finsetSum_congr hu₀ hu₀ rfl hterm, finsetSum_const]
  have hom : (A₁ * A₂ * A₃ * A₂) i₀ i₀ = .infty := by
    rw [hprod, S7.matOmega_apply]
  rw [hval] at hom
  cases hom

end AddIdempSemiring
