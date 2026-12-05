module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhide Matsuda, "Analogue of the theta
   group $\Gamma_\theta$", arXiv:2602.22471, https://arxiv.org/abs/2602.22471v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import PaperLib.NumberTheory.Modular.LevelTwoDomain

import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Higher-Level Theta Groups and Congruence Reduction Notation

This module formalizes the foundational definitions and congruence-subgroup properties from
Section 1 and the reduction notation of Section 5 of Kazuhide Matsuda, "Analogue of the theta
group $\Gamma_\theta$" (`arXiv:2602.22471v3`), proved under standard Lean axioms.

For any level $N \in \mathbb{N}$, the higher-level theta group $\Gamma_{\theta, N}$ is defined
as the subgroup of $\mathrm{SL}_2(\mathbb{Z})$ consisting of matrices $\begin{pmatrix} a & b \\
c & d \end{pmatrix}$ satisfying $a \equiv d \pmod N$ and $b \equiv -c \pmod N$. At $N = 2$,
this agrees with the classical theta group `ModularGroup.GammaTheta`.

Note on generator conventions: Matsuda's paper denotes $\begin{pmatrix} 0 & -1 \\ 1 & 0
\end{pmatrix}$ by $T$ and $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ by $S$ in later
sections, whereas Mathlib denotes them by `ModularGroup.S` and `ModularGroup.T` respectively.
This module uses Mathlib's `ModularGroup.S` and `ModularGroup.T` throughout.

## Main declarations

- `gammaThetaLevel`: the subgroup $\Gamma_{\theta, N} \le \mathrm{SL}_2(\mathbb{Z})$, with
  `gammaThetaLevel_def`, `mem_gammaThetaLevel_iff`, and `mem_gammaThetaLevel_iff_modEq`.
- `neg_mem_gammaThetaLevel_iff`, `S_mem_gammaThetaLevel`, `T_pow_mem_gammaThetaLevel`: closure
  under negation and membership of `ModularGroup.S` and `ModularGroup.T ^ (N : ℤ)`.
- `Gamma_le_gammaThetaLevel`, `isCongruenceSubgroup_gammaThetaLevel`,
  `instFiniteIndexGammaThetaLevel`: containment of $\Gamma(N)$, congruence-subgroup property,
  and finite index for $N \ne 0$.
- `gammaThetaLevel_two_eq_GammaTheta`: equality $\Gamma_{\theta, 2} = \Gamma_\theta$ with
  `ModularGroup.GammaTheta`.
- `lambdaHom`, `lambdaHom_apply`, `mem_ker_lambdaHom_iff_mem_Gamma`, `mkSLZMod`,
  `lambdaHom_eq_mkSLZMod_iff`, `lambdaHom_eq_pm_mkSLZMod_iff`: the reduction homomorphism
  $\lambda_N : \mathrm{SL}_2(\mathbb{Z}) \to \mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})$ with kernel
  $\Gamma(N)$ and explicit matrix constructor in $\mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})$.
- `shiftDiv`: the upper-half-plane transformation $\tau \mapsto (\tau + k) / N$ for $k \in
  \mathbb{Z}$ and $0 < N$, used to evaluate shifted Dedekind eta arguments such as
  $\eta((\tau \pm 1)/3)$ and $\eta((\tau \pm 1)/4)$.

## Source correspondence

- Section 1 (Introduction): `gammaThetaLevel`, `gammaThetaLevel_two_eq_GammaTheta`,
  `isCongruenceSubgroup_gammaThetaLevel`, `instFiniteIndexGammaThetaLevel`, `shiftDiv`.
- Section 5 (Coset decompositions, opening definitions): `lambdaHom`, `lambdaHom_apply`,
  `mem_ker_lambdaHom_iff_mem_Gamma`.

## Formalization notes

None for the definitions and basic properties formalized in this module.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups

namespace Papers.arxiv_2602_22471

/-! ### Higher-Level Theta Group `gammaThetaLevel` -/

section GammaThetaLevel

/-- The higher-level theta group `\Gamma_{\theta, N} \le \mathrm{SL}_2(\mathbb{Z})`,
consisting of matrices `[[a, b], [c, d]]` satisfying `a ≡ d (mod N)` and `b ≡ -c (mod N)`. -/
def gammaThetaLevel (N : ℕ) : Subgroup SL(2, ℤ) where
  carrier :=
    { M : SL(2, ℤ) | (M 0 0 : ZMod N) = (M 1 1 : ZMod N) ∧
      (M 0 1 : ZMod N) = -(M 1 0 : ZMod N) }
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq] at hA hB ⊢
    rcases hA with ⟨hA0, hA1⟩
    rcases hB with ⟨hB0, hB1⟩
    have hB1' : (B 1 0 : ZMod N) = -(B 0 1 : ZMod N) := by rw [hB1, neg_neg]
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    constructor
    · rw [hA0, hA1, hB0, hB1']
      ring
    · rw [hA0, hA1, hB0, hB1']
      ring
  inv_mem' {A} hA := by
    rw [Set.mem_ofPred_eq] at hA ⊢
    rcases hA with ⟨hA0, hA1⟩
    simp only [inv_apply_zero_zero, inv_apply_one_one, inv_apply_zero_one, inv_apply_one_zero,
      Int.cast_neg]
    exact ⟨hA0.symm, by rw [hA1, neg_neg]⟩

/-- Explicit carrier definition of `gammaThetaLevel`. -/
theorem gammaThetaLevel_def (N : ℕ) :
    (gammaThetaLevel N : Set SL(2, ℤ)) =
      { M : SL(2, ℤ) | (M 0 0 : ZMod N) = (M 1 1 : ZMod N) ∧
        (M 0 1 : ZMod N) = -(M 1 0 : ZMod N) } := by
  rfl

@[simp, grind =]
theorem mem_gammaThetaLevel_iff {N : ℕ} {M : SL(2, ℤ)} :
    M ∈ gammaThetaLevel N ↔
      (M 0 0 : ZMod N) = (M 1 1 : ZMod N) ∧ (M 0 1 : ZMod N) = -(M 1 0 : ZMod N) := by
  rfl

/-- Congruence characterization of `gammaThetaLevel N` in terms of `Int.ModEq`. -/
theorem mem_gammaThetaLevel_iff_modEq {N : ℕ} {M : SL(2, ℤ)} :
    M ∈ gammaThetaLevel N ↔ M 0 0 ≡ M 1 1 [ZMOD N] ∧ M 0 1 ≡ -M 1 0 [ZMOD N] := by
  simp only [mem_gammaThetaLevel_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_neg]

/-- Membership in `gammaThetaLevel N` is invariant under negation `-M`. -/
theorem neg_mem_gammaThetaLevel_iff {N : ℕ} {M : SL(2, ℤ)} :
    -M ∈ gammaThetaLevel N ↔ M ∈ gammaThetaLevel N := by
  simp only [mem_gammaThetaLevel_iff, coe_neg, Matrix.neg_apply, Int.cast_neg, neg_inj]

/-- The negative identity `-1` belongs to `gammaThetaLevel N` for every `N`. -/
theorem neg_one_mem_gammaThetaLevel (N : ℕ) : (-1 : SL(2, ℤ)) ∈ gammaThetaLevel N :=
  neg_mem_gammaThetaLevel_iff.mpr (one_mem _)

/-- The inversion matrix `ModularGroup.S = [[0, -1], [1, 0]]` belongs to `gammaThetaLevel N`
for every `N`. -/
theorem S_mem_gammaThetaLevel (N : ℕ) : ModularGroup.S ∈ gammaThetaLevel N := by
  simp [ModularGroup.coe_S]

/-- Characterization of integer powers of `ModularGroup.T` lying in `gammaThetaLevel N`. -/
theorem T_zpow_mem_gammaThetaLevel_iff {N : ℕ} {n : ℤ} :
    ModularGroup.T ^ n ∈ gammaThetaLevel N ↔ (N : ℤ) ∣ n := by
  simp [ModularGroup.coe_T_zpow, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The `N`-th power `ModularGroup.T ^ (N : ℤ) = [[1, N], [0, 1]]` belongs to `gammaThetaLevel N`
for every `N`. -/
theorem T_pow_mem_gammaThetaLevel (N : ℕ) : ModularGroup.T ^ (N : ℤ) ∈ gammaThetaLevel N :=
  T_zpow_mem_gammaThetaLevel_iff.mpr dvd_rfl

/-- For `N ≥ 2`, the unit translation `ModularGroup.T` does not belong to `gammaThetaLevel N`. -/
theorem T_notMem_gammaThetaLevel {N : ℕ} (hN : 2 ≤ N) :
    ModularGroup.T ∉ gammaThetaLevel N := by
  rw [← zpow_one ModularGroup.T, T_zpow_mem_gammaThetaLevel_iff]
  intro hdvd
  have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd Int.zero_lt_one hdvd
  omega

/-- At level `1`, `gammaThetaLevel 1` is the full modular group `SL(2, ℤ)`. -/
theorem gammaThetaLevel_one_eq_top : gammaThetaLevel 1 = ⊤ := by
  ext M
  simp [eq_iff_true_of_subsingleton]

/-- `gammaThetaLevel` is antitone in the level with respect to divisibility. -/
theorem gammaThetaLevel_antitone {M N : ℕ} (h : M ∣ N) :
    gammaThetaLevel N ≤ gammaThetaLevel M := by
  intro A hA
  rw [mem_gammaThetaLevel_iff_modEq] at hA ⊢
  exact ⟨hA.1.of_dvd (Int.natCast_dvd_natCast.mpr h),
    hA.2.of_dvd (Int.natCast_dvd_natCast.mpr h)⟩

/-- The principal congruence subgroup `Γ(N)` is contained in `gammaThetaLevel N` for every `N`. -/
theorem Gamma_le_gammaThetaLevel (N : ℕ) :
    CongruenceSubgroup.Gamma N ≤ gammaThetaLevel N := by
  intro M hM
  rw [CongruenceSubgroup.Gamma_mem] at hM
  rw [mem_gammaThetaLevel_iff]
  exact ⟨hM.1.trans hM.2.2.2.symm, by simp [hM.2.1, hM.2.2.1]⟩

/-- For any nonzero level `N`, `gammaThetaLevel N` is a congruence subgroup of `SL(2, ℤ)`. -/
theorem isCongruenceSubgroup_gammaThetaLevel {N : ℕ} (hN : N ≠ 0) :
    CongruenceSubgroup.IsCongruenceSubgroup (gammaThetaLevel N) :=
  ⟨N, hN, Gamma_le_gammaThetaLevel N⟩

/-- For any `[NeZero N]`, `gammaThetaLevel N` has finite index in `SL(2, ℤ)`. -/
scoped instance instFiniteIndexGammaThetaLevel (N : ℕ) [NeZero N] :
    (gammaThetaLevel N).FiniteIndex :=
  (isCongruenceSubgroup_gammaThetaLevel (NeZero.ne N)).finiteIndex

/-- At level `2`, `gammaThetaLevel 2` coincides with `ModularGroup.GammaTheta`. -/
theorem gammaThetaLevel_two_eq_GammaTheta : gammaThetaLevel 2 = ModularGroup.GammaTheta := by
  ext M
  have hdvd (n : ℤ) : (n : ZMod 2) = 0 ↔ 2 ∣ n := ZMod.intCast_zmod_eq_zero_iff_dvd n 2
  rw [mem_gammaThetaLevel_iff, ModularGroup.mem_GammaTheta_iff]
  simp_rw [← hdvd]
  have hdet : (M 0 0 : ZMod 2) * (M 1 1 : ZMod 2) - (M 0 1 : ZMod 2) * (M 1 0 : ZMod 2) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod 2) (fin_two_mul_sub_mul_eq_one M)
    simpa using h
  have haux : ∀ a b c d : ZMod 2,
      a * d - b * c = 1 → ((a = d ∧ b = -c) ↔ (a = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 0)) := by
    decide
  exact haux _ _ _ _ hdet

/-- The index of `gammaThetaLevel 2` in `SL(2, ℤ)` is `3`. -/
theorem index_gammaThetaLevel_two : (gammaThetaLevel 2).index = 3 := by
  rw [gammaThetaLevel_two_eq_GammaTheta, ModularGroup.index_GammaTheta]

end GammaThetaLevel

/-! ### Modulo-`N` Reduction Homomorphism `lambdaHom` -/

section ReductionHom

/-- The modulo-`N` reduction homomorphism `\lambda_N : \mathrm{SL}_2(\mathbb{Z}) \to
\mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})`. -/
def lambdaHom (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

/-- Definitional equation for `lambdaHom`. -/
theorem lambdaHom_def (N : ℕ) :
    lambdaHom N = Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) := by
  rfl

/-- Evaluation of `lambdaHom N` on a matrix `M : SL(2, ℤ)`. -/
theorem lambdaHom_apply (N : ℕ) (M : SL(2, ℤ)) :
    lambdaHom N M = Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) M := by
  rfl

@[simp, grind =]
theorem coe_lambdaHom (N : ℕ) (M : SL(2, ℤ)) (i j : Fin 2) :
    lambdaHom N M i j = (M i j : ZMod N) := by
  rfl

@[simp]
theorem lambdaHom_neg (N : ℕ) (M : SL(2, ℤ)) : lambdaHom N (-M) = -(lambdaHom N M) := by
  ext i j
  simp

/-- The kernel of `lambdaHom N` is the principal congruence subgroup `CongruenceSubgroup.Gamma N`.
-/
theorem ker_lambdaHom_eq_Gamma (N : ℕ) :
    MonoidHom.ker (lambdaHom N) = CongruenceSubgroup.Gamma N := by
  rfl

/-- Membership in the kernel of `lambdaHom N` is equivalent to membership in
`CongruenceSubgroup.Gamma N`. -/
theorem mem_ker_lambdaHom_iff_mem_Gamma {N : ℕ} {M : SL(2, ℤ)} :
    M ∈ MonoidHom.ker (lambdaHom N) ↔ M ∈ CongruenceSubgroup.Gamma N := by
  rfl

/-- Surjectivity of the modulo-`N` reduction map `lambdaHom N`. -/
theorem lambdaHom_surjective (N : ℕ) : Function.Surjective (lambdaHom N) :=
  map_intCast_zmod_surjective

/-- Characterization of `gammaThetaLevel N` membership via the entries of `lambdaHom N M`. -/
theorem mem_gammaThetaLevel_iff_lambdaHom {N : ℕ} {M : SL(2, ℤ)} :
    M ∈ gammaThetaLevel N ↔
      lambdaHom N M 0 0 = lambdaHom N M 1 1 ∧ lambdaHom N M 0 1 = -(lambdaHom N M 1 0) := by
  rfl

/-- Membership in `gammaThetaLevel N` depends only on `lambdaHom N M` up to sign. -/
theorem mem_gammaThetaLevel_of_lambdaHom_eq {N : ℕ} {M₁ M₂ : SL(2, ℤ)}
    (h : lambdaHom N M₁ = lambdaHom N M₂ ∨ lambdaHom N M₁ = -(lambdaHom N M₂)) :
    M₁ ∈ gammaThetaLevel N ↔ M₂ ∈ gammaThetaLevel N := by
  rcases h with h | h
  · have h00 : lambdaHom N M₁ 0 0 = lambdaHom N M₂ 0 0 := congrArg (fun A ↦ A 0 0) h
    have h01 : lambdaHom N M₁ 0 1 = lambdaHom N M₂ 0 1 := congrArg (fun A ↦ A 0 1) h
    have h10 : lambdaHom N M₁ 1 0 = lambdaHom N M₂ 1 0 := congrArg (fun A ↦ A 1 0) h
    have h11 : lambdaHom N M₁ 1 1 = lambdaHom N M₂ 1 1 := congrArg (fun A ↦ A 1 1) h
    simp only [mem_gammaThetaLevel_iff_lambdaHom, h00, h01, h10, h11]
  · rw [← neg_mem_gammaThetaLevel_iff (M := M₂)]
    have h00 : lambdaHom N M₁ 0 0 = lambdaHom N (-M₂) 0 0 := by
      rw [lambdaHom_neg]; exact congrArg (fun A ↦ A 0 0) h
    have h01 : lambdaHom N M₁ 0 1 = lambdaHom N (-M₂) 0 1 := by
      rw [lambdaHom_neg]; exact congrArg (fun A ↦ A 0 1) h
    have h10 : lambdaHom N M₁ 1 0 = lambdaHom N (-M₂) 1 0 := by
      rw [lambdaHom_neg]; exact congrArg (fun A ↦ A 1 0) h
    have h11 : lambdaHom N M₁ 1 1 = lambdaHom N (-M₂) 1 1 := by
      rw [lambdaHom_neg]; exact congrArg (fun A ↦ A 1 1) h
    simp only [mem_gammaThetaLevel_iff_lambdaHom, h00, h01, h10, h11]

/-- Construct an element of `SL(2, ZMod N)` from four entries satisfying `a * d - b * c = 1`. -/
@[expose]
def mkSLZMod (N : ℕ) (a b c d : ZMod N) (h : a * d - b * c = 1) : SL(2, ZMod N) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d,
    by simpa [Matrix.det_fin_two] using h⟩

/-- Matrix-level definition of `mkSLZMod`. -/
theorem mkSLZMod_def (N : ℕ) (a b c d : ZMod N) (h : a * d - b * c = 1) :
    (mkSLZMod N a b c d h : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => d := rfl

/-- `(0, 0)` entry of `mkSLZMod`. -/
@[simp]
theorem mkSLZMod_apply_zero_zero (N : ℕ) (a b c d : ZMod N) (h : a * d - b * c = 1) :
    mkSLZMod N a b c d h 0 0 = a := rfl

/-- `(0, 1)` entry of `mkSLZMod`. -/
@[simp]
theorem mkSLZMod_apply_zero_one (N : ℕ) (a b c d : ZMod N) (h : a * d - b * c = 1) :
    mkSLZMod N a b c d h 0 1 = b := rfl

/-- `(1, 0)` entry of `mkSLZMod`. -/
@[simp]
theorem mkSLZMod_apply_one_zero (N : ℕ) (a b c d : ZMod N) (h : a * d - b * c = 1) :
    mkSLZMod N a b c d h 1 0 = c := rfl

/-- `(1, 1)` entry of `mkSLZMod`. -/
@[simp]
theorem mkSLZMod_apply_one_one (N : ℕ) (a b c d : ZMod N) (h : a * d - b * c = 1) :
    mkSLZMod N a b c d h 1 1 = d := rfl

/-- `mkSLZMod N 1 0 0 1 _ = 1`. -/
@[simp]
theorem mkSLZMod_one (N : ℕ) :
    mkSLZMod N 1 0 0 1 (by simp) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Characterization of `lambdaHom N M = mkSLZMod N a b c d h` in terms of matrix entries. -/
theorem lambdaHom_eq_mkSLZMod_iff {N : ℕ} {M : SL(2, ℤ)} {a b c d : ZMod N}
    {h : a * d - b * c = 1} :
    lambdaHom N M = mkSLZMod N a b c d h ↔
      (M 0 0 : ZMod N) = a ∧ (M 0 1 : ZMod N) = b ∧
        (M 1 0 : ZMod N) = c ∧ (M 1 1 : ZMod N) = d := by
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod N) ↦ X 0 0) heq
    · simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod N) ↦ X 0 1) heq
    · simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod N) ↦ X 1 0) heq
    · simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod N) ↦ X 1 1) heq
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simpa [coe_lambdaHom]

/-- Characterization of `lambdaHom N M = ± mkSLZMod N a b c d h` in terms of matrix entries. -/
theorem lambdaHom_eq_pm_mkSLZMod_iff {N : ℕ} {M : SL(2, ℤ)} {a b c d : ZMod N}
    {h : a * d - b * c = 1} :
    (lambdaHom N M = mkSLZMod N a b c d h ∨ lambdaHom N M = -(mkSLZMod N a b c d h)) ↔
      ((M 0 0 : ZMod N) = a ∧ (M 0 1 : ZMod N) = b ∧
          (M 1 0 : ZMod N) = c ∧ (M 1 1 : ZMod N) = d) ∨
        ((M 0 0 : ZMod N) = -a ∧ (M 0 1 : ZMod N) = -b ∧
          (M 1 0 : ZMod N) = -c ∧ (M 1 1 : ZMod N) = -d) := by
  have hneg : -(mkSLZMod N a b c d h) =
      mkSLZMod N (-a) (-b) (-c) (-d) (by linear_combination h) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hneg, lambdaHom_eq_mkSLZMod_iff, lambdaHom_eq_mkSLZMod_iff]

/-- Characterization of `lambdaHom N M = 1` in terms of matrix entries. -/
theorem lambdaHom_eq_one_iff {N : ℕ} {M : SL(2, ℤ)} :
    lambdaHom N M = 1 ↔
      (M 0 0 : ZMod N) = 1 ∧ (M 0 1 : ZMod N) = 0 ∧
        (M 1 0 : ZMod N) = 0 ∧ (M 1 1 : ZMod N) = 1 := by
  rw [← mkSLZMod_one N, lambdaHom_eq_mkSLZMod_iff]

/-- Characterization of `lambdaHom N M = -1` in terms of matrix entries. -/
theorem lambdaHom_eq_neg_one_iff {N : ℕ} {M : SL(2, ℤ)} :
    lambdaHom N M = -1 ↔
      (M 0 0 : ZMod N) = -1 ∧ (M 0 1 : ZMod N) = 0 ∧
        (M 1 0 : ZMod N) = 0 ∧ (M 1 1 : ZMod N) = -1 := by
  have hneg : (-1 : SL(2, ZMod N)) = mkSLZMod N (-1) 0 0 (-1) (by simp) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hneg, lambdaHom_eq_mkSLZMod_iff]

end ReductionHom

/-! ### Upper-Half-Plane Shift-and-Scale Helper `shiftDiv` -/

section ShiftDiv

private lemma shiftDiv_im_pos (k : ℤ) {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    0 < (((τ : ℂ) + k) / N).im := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im,
    add_zero, coe_im]
  exact div_pos τ.im_pos hNr

/-- The upper-half-plane transformation `\tau \mapsto (\tau + k) / N` for `k : \mathbb{Z}` and
a positive natural number `N : \mathbb{N}` (`0 < N`). -/
noncomputable def shiftDiv (k : ℤ) {N : ℕ} (hN : 0 < N) (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + k) / N, shiftDiv_im_pos k hN τ⟩

@[simp, grind =]
theorem coe_shiftDiv (k : ℤ) {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    (shiftDiv k hN τ : ℂ) = ((τ : ℂ) + k) / N := by
  rfl

/-- Constructor-level definition of `shiftDiv`. -/
theorem shiftDiv_def (k : ℤ) {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    shiftDiv k hN τ =
      UpperHalfPlane.mk (((τ : ℂ) + k) / N) (coe_shiftDiv k hN τ ▸ (shiftDiv k hN τ).im_pos) := by
  ext
  rfl

@[simp]
theorem shiftDiv_re (k : ℤ) {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    (shiftDiv k hN τ).re = (τ.re + k) / N := by
  rw [← coe_re, coe_shiftDiv, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.add_re,
    Complex.intCast_re, coe_re]

@[simp]
theorem shiftDiv_im (k : ℤ) {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    (shiftDiv k hN τ).im = τ.im / N := by
  rw [← coe_im, coe_shiftDiv, ← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.add_im,
    Complex.intCast_im, add_zero, coe_im]

/-- For fixed `k` and `N > 0`, `shiftDiv k hN` is injective on `ℍ`. -/
theorem shiftDiv_injective (k : ℤ) {N : ℕ} (hN : 0 < N) :
    Function.Injective (shiftDiv k hN) := by
  intro τ₁ τ₂ h
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply UpperHalfPlane.ext
  have hc := congrArg UpperHalfPlane.coe h
  simp only [coe_shiftDiv] at hc
  have hadd := (div_left_inj₀ hN0).mp hc
  exact add_right_cancel hadd

@[simp]
theorem shiftDiv_zero_one (τ : ℍ) : shiftDiv 0 Nat.one_pos τ = τ := by
  ext
  simp

/-- Shifting `τ` by `m * N` via `ModularGroup.T ^ (m * N)` shifts `shiftDiv k hN τ` by `m` via
`ModularGroup.T ^ m`. -/
theorem shiftDiv_T_zpow_mul (k m : ℤ) {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    shiftDiv k hN (ModularGroup.T ^ (m * (N : ℤ)) • τ) = ModularGroup.T ^ m • shiftDiv k hN τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext
  rw [coe_shiftDiv, ModularGroup.coe_T_zpow_smul_eq, ModularGroup.coe_T_zpow_smul_eq,
    coe_shiftDiv]
  push_cast
  field_simp [hN0]
  ring

end ShiftDiv

end Papers.arxiv_2602_22471
