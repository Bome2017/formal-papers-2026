module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03849.StateSpace

import Mathlib.Data.Fintype.BigOperators

/-!
# Linear Parameter-Varying and Linear Switched Systems: Basics and SLS Reduction

Formalizes discrete-time linear parameter-varying state-space representations with affine
parameter dependence (`LPVSSA`) and linear switched systems (`LSS`), impulse response
representations (`IRR`) and sub-Markov parameters, and the rollout/realization reduction to
associated state-linear systems (`SLS`).

## Main declarations

- `Papers.arxiv_2607_03849.stdSimplexSet`, `Papers.arxiv_2607_03849.lssSchedulingSet`,
  `Papers.arxiv_2607_03849.IsAdmissibleScheduling`: standard simplex and switched scheduling sets.
- `Papers.arxiv_2607_03849.LPVSSA`: affine LPV state-space model with `LPVSSA.toSSR`,
  `LPVSSA.Realizes`, `LPVSSA.IsMinimal`, and `LPVSSA.IsIsomorphic`.
- `Papers.arxiv_2607_03849.impulseWindow`, `Papers.arxiv_2607_03849.IsIRRWith`,
  `Papers.arxiv_2607_03849.lpvAssocΨ`, `Papers.arxiv_2607_03849.LPVSSA.lpvAssocSLS`,
  `Papers.arxiv_2607_03849.lpvOfSLS`: IRR, sub-Markov parameters, and SLS correspondence.
- `Papers.arxiv_2607_03849.LPVSSA.realizes_subMarkov`,
  `Papers.arxiv_2607_03849.LPVSSA.realizes_of_assocSLS`: one-way realization bridges.

## Source correspondence

Corresponds to Section 2 (`LPVSSA` isomorphism) and Section 4.2 (`\label{eq1:lpv}`, IRR,
sub-Markov parameters, and associated SLS construction) of `arXiv:2607.03849`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. Simplex, Scheduling Sets, LPV-SSA, and LSS -/

/-- Standard unit simplex in `ℝ^{n_p}`. -/
def stdSimplexSet (np : ℕ) : Set (Fin np → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Unfolded definition of `stdSimplexSet`. -/
theorem stdSimplexSet_def (np : ℕ) :
    stdSimplexSet np = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by rfl

/-- Membership characterization for `stdSimplexSet`. -/
@[simp, grind =]
theorem mem_stdSimplexSet_iff {np : ℕ} (p : Fin np → ℝ) :
    p ∈ stdSimplexSet np ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := Iff.rfl

/-- Every coordinate of a point in `stdSimplexSet` is at most `1`. -/
theorem apply_le_one_of_mem_stdSimplexSet {np : ℕ} {p : Fin np → ℝ}
    (hp : p ∈ stdSimplexSet np) (i : Fin np) : p i ≤ 1 := by
  have h1 : p i ≤ ∑ j : Fin np, p j := Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
  linarith [hp.2]

/-- Standard unit vector belongs to `stdSimplexSet`. -/
theorem single_mem_stdSimplexSet {np : ℕ} (i : Fin np) :
    Pi.single i (1 : ℝ) ∈ stdSimplexSet np := by
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases h : j = i <;> simp [h]

/-- Switched scheduling set `{e₁, ..., e_{n_p}} ⊆ ℝ^{n_p}`. -/
def lssSchedulingSet (np : ℕ) : Set (Fin np → ℝ) :=
  Set.range (fun i : Fin np ↦ Pi.single i (1 : ℝ))

/-- Unfolded definition of `lssSchedulingSet`. -/
theorem lssSchedulingSet_def (np : ℕ) :
    lssSchedulingSet np = Set.range (fun i : Fin np ↦ Pi.single i (1 : ℝ)) := by rfl

/-- Membership characterization for `lssSchedulingSet`. -/
@[simp, grind =]
theorem mem_lssSchedulingSet_iff {np : ℕ} (p : Fin np → ℝ) :
    p ∈ lssSchedulingSet np ↔ ∃ i : Fin np, Pi.single i (1 : ℝ) = p := Iff.rfl

/-- Admissibility of an LPV scheduling set `P ⊆ Δ` containing all standard unit vectors
`e₁, ..., e_{n_p}`. -/
def IsAdmissibleScheduling {np : ℕ} (P : Set (Fin np → ℝ)) : Prop :=
  P ⊆ stdSimplexSet np ∧ ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P

/-- Unfolded definition of `IsAdmissibleScheduling`. -/
theorem isAdmissibleScheduling_def {np : ℕ} (P : Set (Fin np → ℝ)) :
    IsAdmissibleScheduling P ↔ P ⊆ stdSimplexSet np ∧ ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P :=
  Iff.rfl

/-- Subset property extracted from `IsAdmissibleScheduling`. -/
theorem IsAdmissibleScheduling.subset {np : ℕ} {P : Set (Fin np → ℝ)}
    (hP : IsAdmissibleScheduling P) : P ⊆ stdSimplexSet np := hP.1

/-- Unit-vector containment extracted from `IsAdmissibleScheduling`. -/
theorem IsAdmissibleScheduling.single_mem {np : ℕ} {P : Set (Fin np → ℝ)}
    (hP : IsAdmissibleScheduling P) (i : Fin np) : Pi.single i (1 : ℝ) ∈ P := hP.2 i

/-- The full standard simplex is an admissible scheduling set. -/
theorem isAdmissibleScheduling_stdSimplexSet (np : ℕ) :
    IsAdmissibleScheduling (stdSimplexSet np) :=
  ⟨Set.Subset.rfl, fun i ↦ single_mem_stdSimplexSet i⟩

/-- The finite unit-vector set `lssSchedulingSet np` is an admissible scheduling set. -/
theorem isAdmissibleScheduling_lssSchedulingSet (np : ℕ) :
    IsAdmissibleScheduling (lssSchedulingSet np) :=
  ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ single_mem_stdSimplexSet i, fun i ↦ ⟨i, rfl⟩⟩

/-- Discrete-time LPV state-space representation with affine parameter dependence (LPV-SSA)
`x(t+1) = A(p(t)) x(t) + B(p(t)) v(t)`, `x(0) = 0`, `y(t) = C(p(t)) x(t)`, where
`X(p) = ∑ i, p i • X_i`. An LSS is an `LPVSSA` evaluated on `lssSchedulingSet np`. -/
@[ext]
structure LPVSSA (np m n ny : ℕ) where
  /-- Vertex state-transition matrices `{A_i}_{i ∈ Fin np}`. -/
  A : Fin np → Matrix (Fin n) (Fin n) ℝ
  /-- Vertex input matrices `{B_i}_{i ∈ Fin np}`. -/
  B : Fin np → Matrix (Fin n) (Fin m) ℝ
  /-- Vertex output matrices `{C_i}_{i ∈ Fin np}`. -/
  C : Fin np → Matrix (Fin ny) (Fin n) ℝ

namespace LPVSSA

section Basics

variable {np m n ny : ℕ}

/-- Parameter-dependent state matrix `A(p) = ∑ i, p i • A_i`. -/
def evalA (S : LPVSSA np m n ny) (p : Fin np → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin np, p i • S.A i

/-- Parameter-dependent input matrix `B(p) = ∑ i, p i • B_i`. -/
def evalB (S : LPVSSA np m n ny) (p : Fin np → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  ∑ i : Fin np, p i • S.B i

/-- Parameter-dependent readout matrix `C(p) = ∑ i, p i • C_i`. -/
def evalC (S : LPVSSA np m n ny) (p : Fin np → ℝ) : Matrix (Fin ny) (Fin n) ℝ :=
  ∑ i : Fin np, p i • S.C i

/-- Unfolded definition of `LPVSSA.evalA`. -/
theorem evalA_def (S : LPVSSA np m n ny) (p : Fin np → ℝ) : S.evalA p = ∑ i, p i • S.A i := by rfl

/-- Unfolded definition of `LPVSSA.evalB`. -/
theorem evalB_def (S : LPVSSA np m n ny) (p : Fin np → ℝ) : S.evalB p = ∑ i, p i • S.B i := by rfl

/-- Unfolded definition of `LPVSSA.evalC`. -/
theorem evalC_def (S : LPVSSA np m n ny) (p : Fin np → ℝ) : S.evalC p = ∑ i, p i • S.C i := by rfl

@[simp, grind =]
theorem evalA_single (S : LPVSSA np m n ny) (i : Fin np) :
    S.evalA (Pi.single i (1 : ℝ)) = S.A i := by simp [evalA_def, Pi.single_apply]

@[simp, grind =]
theorem evalB_single (S : LPVSSA np m n ny) (i : Fin np) :
    S.evalB (Pi.single i (1 : ℝ)) = S.B i := by simp [evalB_def, Pi.single_apply]

@[simp, grind =]
theorem evalC_single (S : LPVSSA np m n ny) (i : Fin np) :
    S.evalC (Pi.single i (1 : ℝ)) = S.C i := by simp [evalC_def, Pi.single_apply]

/-- View an `LPVSSA` over scheduling set `P` as a general discrete-time `SSR` with singleton
initial state `{0}` and input alphabet `↥P × ℝ^m`. -/
def toSSR (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ)) :
    SSR (↥P × (Fin m → ℝ)) n ny Unit where
  f x u := S.evalA u.1.1 *ᵥ x + S.evalB u.1.1 *ᵥ u.2
  B _ := 0
  h x u := S.evalC u.1.1 *ᵥ x

@[simp, grind =]
theorem toSSR_f (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ)) (x : Fin n → ℝ)
    (u : ↥P × (Fin m → ℝ)) :
    (S.toSSR P).f x u = S.evalA u.1.1 *ᵥ x + S.evalB u.1.1 *ᵥ u.2 := by rfl

@[simp, grind =]
theorem toSSR_B (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ)) (j : Unit) :
    (S.toSSR P).B j = 0 := by rfl

@[simp, grind =]
theorem toSSR_h (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ)) (x : Fin n → ℝ)
    (u : ↥P × (Fin m → ℝ)) : (S.toSSR P).h x u = S.evalC u.1.1 *ᵥ x := by rfl

/-- Realization of a response map `H : (P × ℝ^m)⁺ → ℝ^{n_y}` by an `LPVSSA` over `P`. -/
def Realizes (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) : Prop :=
  (S.toSSR P).RealizesGen (fun _ ↦ H)

/-- Unfolded definition of `LPVSSA.Realizes`. -/
theorem realizes_def (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) :
    S.Realizes P H ↔ (S.toSSR P).RealizesGen (fun _ ↦ H) := Iff.rfl

/-- Minimality of an `LPVSSA` realization `S` of `H` over `P`. -/
def IsMinimal (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) : Prop :=
  S.Realizes P H ∧ ∀ {n' : ℕ} (S' : LPVSSA np m n' ny), S'.Realizes P H → n ≤ n'

/-- Unfolded definition of `LPVSSA.IsMinimal`. -/
theorem isMinimal_def (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) :
    S.IsMinimal P H ↔
      S.Realizes P H ∧ ∀ {n' : ℕ} (S' : LPVSSA np m n' ny), S'.Realizes P H → n ≤ n' :=
  Iff.rfl

/-- Realization property extracted from `LPVSSA.IsMinimal`. -/
theorem IsMinimal.realizes {S : LPVSSA np m n ny} {P : Set (Fin np → ℝ)}
    {H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ}
    (hmin : S.IsMinimal P H) : S.Realizes P H := hmin.1

/-- Dimension-minimality inequality extracted from `LPVSSA.IsMinimal`. -/
theorem IsMinimal.dim_le {S : LPVSSA np m n ny} {P : Set (Fin np → ℝ)}
    {H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ}
    (hmin : S.IsMinimal P H) {n' : ℕ} (S' : LPVSSA np m n' ny) (hS' : S'.Realizes P H) :
    n ≤ n' := hmin.2 S' hS'

/-- Linear isomorphism between two `LPVSSA`s of the same state dimension `n`. -/
def IsIsomorphic (S₁ S₂ : LPVSSA np m n ny) : Prop :=
  ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T ∧
    (∀ i, T * S₁.A i = S₂.A i * T) ∧ (∀ i, T * S₁.B i = S₂.B i) ∧ (∀ i, S₁.C i = S₂.C i * T)

/-- Unfolded definition of `LPVSSA.IsIsomorphic`. -/
theorem isIsomorphic_def (S₁ S₂ : LPVSSA np m n ny) : S₁.IsIsomorphic S₂ ↔
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T ∧
      (∀ i, T * S₁.A i = S₂.A i * T) ∧ (∀ i, T * S₁.B i = S₂.B i) ∧
      (∀ i, S₁.C i = S₂.C i * T) := Iff.rfl

/-- Reflexivity of `LPVSSA.IsIsomorphic`. -/
theorem isIsomorphic_refl (S : LPVSSA np m n ny) : S.IsIsomorphic S :=
  ⟨1, isUnit_one, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Symmetry of `LPVSSA.IsIsomorphic`. -/
theorem isIsomorphic_symm {S₁ S₂ : LPVSSA np m n ny} (h : S₁.IsIsomorphic S₂) :
    S₂.IsIsomorphic S₁ := by
  obtain ⟨T, ⟨uT, rfl⟩, hA, hB, hC⟩ := h
  let Minv : Matrix (Fin n) (Fin n) ℝ := ↑uT⁻¹
  refine ⟨Minv, uT⁻¹.isUnit, fun i ↦ ?_,
    fun i ↦ by rw [← hB i, ← Matrix.mul_assoc, uT.inv_mul, Matrix.one_mul],
    fun i ↦ by rw [← Matrix.mul_one (S₂.C i), ← uT.mul_inv, ← Matrix.mul_assoc, ← hC i]⟩
  simpa [Matrix.mul_assoc, Minv] using (congrArg (fun X ↦ Minv * X * Minv) (hA i)).symm

/-- Linear SSR isomorphism on `LPVSSA.toSSR P` coincides with `LPVSSA.IsIsomorphic` whenever
`P` contains all standard unit vectors `e_i`. -/
theorem isIsomorphic_iff_linearEquiv {P : Set (Fin np → ℝ)}
    (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P) (S₁ S₂ : LPVSSA np m n ny) :
    S₁.IsIsomorphic S₂ ↔
      ∃ T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
        (∀ x u, T ((S₁.toSSR P).f x u) = (S₂.toSSR P).f (T x) u) ∧
        (∀ j, T ((S₁.toSSR P).B j) = (S₂.toSSR P).B j) ∧
        (∀ x u, (S₁.toSSR P).h x u = (S₂.toSSR P).h (T x) u) := by
  constructor
  · rintro ⟨T, ⟨uT, hT⟩, hA, hB, hC⟩
    let E : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toLinearMap := T.mulVecLin
        invFun := fun y ↦ (↑uT⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ y
        left_inv := fun x ↦ by
          change (↑uT⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ (T *ᵥ x) = x
          rw [← hT, Matrix.mulVec_mulVec, uT.inv_mul, Matrix.one_mulVec]
        right_inv := fun y ↦ by
          change T *ᵥ ((↑uT⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) = y
          rw [← hT, Matrix.mulVec_mulVec, uT.mul_inv, Matrix.one_mulVec] }
    refine ⟨E, fun x u ↦ ?_, fun _ ↦ by simp, fun x u ↦ ?_⟩
    · have hevalA : T * S₁.evalA u.1.1 = S₂.evalA u.1.1 * T := by
        simp only [evalA_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (u.1.1 i • ·) (hA i)
      have hevalB : T * S₁.evalB u.1.1 = S₂.evalB u.1.1 := by
        simp only [evalB_def, Matrix.mul_sum, Matrix.mul_smul]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (u.1.1 i • ·) (hB i)
      change T *ᵥ (S₁.evalA u.1.1 *ᵥ x + S₁.evalB u.1.1 *ᵥ u.2) =
        S₂.evalA u.1.1 *ᵥ (T *ᵥ x) + S₂.evalB u.1.1 *ᵥ u.2
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hevalA, hevalB, ← Matrix.mulVec_mulVec]
    · have hevalC : S₁.evalC u.1.1 = S₂.evalC u.1.1 * T := by
        simp only [evalC_def, Matrix.sum_mul, Matrix.smul_mul]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (u.1.1 i • ·) (hC i)
      change S₁.evalC u.1.1 *ᵥ x = S₂.evalC u.1.1 *ᵥ (T *ᵥ x)
      rw [hevalC, Matrix.mulVec_mulVec]
  · rintro ⟨E, hf, _, hh⟩
    let T := LinearMap.toMatrix' E.toLinearMap
    let M := LinearMap.toMatrix' E.symm.toLinearMap
    have hTmul : ∀ x, T *ᵥ x = E x :=
      fun x ↦ DFunLike.congr_fun (Matrix.toLin'_toMatrix' E.toLinearMap) x
    have hunit : IsUnit T := ⟨⟨T, M,
      (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective (by
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix',
          Matrix.toLin'_toMatrix']; ext v; simp),
      (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective (by
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix',
          Matrix.toLin'_toMatrix']; ext v; simp)⟩, rfl⟩
    refine ⟨T, hunit, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · refine (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective (by
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul]; refine LinearMap.ext fun x ↦ ?_
        have hfx := hf x (⟨Pi.single i 1, hP i⟩, 0)
        simp only [toSSR_f, evalA_single, Matrix.mulVec_zero, add_zero] at hfx
        change T *ᵥ (S₁.A i *ᵥ x) = S₂.A i *ᵥ (T *ᵥ x); rw [hTmul, hTmul, hfx])
    · ext r l
      have hfu := hf 0 (⟨Pi.single i 1, hP i⟩, Pi.single l 1)
      simp only [toSSR_f, evalA_single, evalB_single, Matrix.mulVec_zero, zero_add] at hfu
      have hcol := congrFun hfu r; rw [← hTmul] at hcol
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
    · refine (Matrix.toLin' : Matrix (Fin ny) (Fin n) ℝ ≃ₗ[ℝ] _).injective (by
        rw [Matrix.toLin'_mul]; refine LinearMap.ext fun x ↦ ?_
        have hhx := hh x (⟨Pi.single i 1, hP i⟩, 0)
        simp only [toSSR_h, evalC_single] at hhx
        change S₁.C i *ᵥ x = S₂.C i *ᵥ (T *ᵥ x); rw [hTmul, hhx])

end Basics

end LPVSSA

/-! ### 2. Impulse Response Representation (IRR) and SLS Correspondence -/

section IRRAndSLS

/-- Prefix of the first `t - 1` input pairs `(p(0), v(0)), ..., (p(t - 2), v(t - 2))`. -/
def seqPrefix {np m : ℕ} {P : Set (Fin np → ℝ)} (t : ℕ)
    (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ) : List (↥P × (Fin m → ℝ)) :=
  List.ofFn fun i : Fin (t - 1) ↦ (p ⟨i.1, by omega⟩, v ⟨i.1, by omega⟩)

/-- Unfolded definition of `seqPrefix`. -/
theorem seqPrefix_def {np m : ℕ} {P : Set (Fin np → ℝ)} (t : ℕ)
    (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ) :
    seqPrefix t p v = List.ofFn fun i : Fin (t - 1) ↦ (p ⟨i.1, by omega⟩, v ⟨i.1, by omega⟩) := by
  rfl

/-- Final input pair `(p(t - 1), v(t - 1))` of a nonempty length-`t` input sequence. -/
def seqLast {np m : ℕ} {P : Set (Fin np → ℝ)} (t : ℕ)
    (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ) (ht : 0 < t := by omega) : ↥P × (Fin m → ℝ) :=
  (p ⟨t - 1, by omega⟩, v ⟨t - 1, by omega⟩)

/-- Unfolded definition of `seqLast`. -/
theorem seqLast_def {np m : ℕ} {P : Set (Fin np → ℝ)} (t : ℕ)
    (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ) (ht : 0 < t) :
    seqLast t p v ht = (p ⟨t - 1, by omega⟩, v ⟨t - 1, by omega⟩) := by rfl

@[simp, grind =]
theorem seqPrefix_length {np m : ℕ} {P : Set (Fin np → ℝ)} (t : ℕ)
    (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ) : (seqPrefix t p v).length = t - 1 := by
  simp [seqPrefix]

@[simp, grind =]
theorem seqPrefix_getElem {np m : ℕ} {P : Set (Fin np → ℝ)} (t : ℕ)
    (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ) (i : ℕ) (hi : i < (seqPrefix t p v).length) :
    (seqPrefix t p v)[i] = (p ⟨i, by rw [seqPrefix_length] at hi; omega⟩,
      v ⟨i, by rw [seqPrefix_length] at hi; omega⟩) := by
  simp [seqPrefix]

/-- Any prefix-last pair `(pref, last)` arises as `(seqPrefix t p v, seqLast t p v)` for
`t = pref.length + 1`. -/
theorem exists_seq_eq_prefix_last {np m : ℕ} {P : Set (Fin np → ℝ)}
    (pref : List (↥P × (Fin m → ℝ))) (last : ↥P × (Fin m → ℝ)) :
    ∃ (t : ℕ) (ht : 0 < t) (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ),
      seqPrefix t p v = pref ∧ seqLast t p v ht = last := by
  refine ⟨pref.length + 1, Nat.succ_pos _,
    fun i ↦ if h : i.1 < pref.length then (pref[i.1]).1 else last.1,
    fun i ↦ if h : i.1 < pref.length then (pref[i.1]).2 else last.2, ?_, ?_⟩
  · apply List.ext_getElem <;> simp [seqPrefix]
  · simp [seqLast]

/-- Impulse response matrix `(h ⋄ p)(N + τ, τ) = ∑_{s ∈ Q^{N+1}} (∏ i, p i (s i)) • S_sub s`
for a scheduling window `p : Fin (N + 1) → Fin np → ℝ`. -/
def impulseWindow {np m ny : ℕ}
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (N : ℕ) (p : Fin (N + 1) → Fin np → ℝ) : Matrix (Fin ny) (Fin m) ℝ :=
  ∑ s : (Fin (N + 1) → Fin np), (∏ i : Fin (N + 1), p i (s i)) • S_sub (List.ofFn s)

/-- Unfolded definition of `impulseWindow`. -/
theorem impulseWindow_def {np m ny : ℕ}
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (N : ℕ) (p : Fin (N + 1) → Fin np → ℝ) :
    impulseWindow S_sub N p =
      ∑ s : (Fin (N + 1) → Fin np), (∏ i : Fin (N + 1), p i (s i)) • S_sub (List.ofFn s) := by
  rfl

/-- Evaluating `impulseWindow` on a sequence of standard unit vectors extracts `S_sub s`. -/
theorem impulseWindow_single {np m ny : ℕ}
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (N : ℕ) (s : Fin (N + 1) → Fin np) :
    impulseWindow S_sub N (fun i ↦ Pi.single (s i) (1 : ℝ)) = S_sub (List.ofFn s) := by
  rw [impulseWindow_def]
  have hterm : ∀ s' : Fin (N + 1) → Fin np,
      (∏ i : Fin (N + 1), (Pi.single (s i) (1 : ℝ) : Fin np → ℝ) (s' i)) •
        S_sub (List.ofFn s') = if s' = s then S_sub (List.ofFn s) else 0 := fun s' ↦ by
    by_cases hs : s' = s
    · subst hs; simp
    · obtain ⟨i₀, hi₀⟩ : ∃ i, s' i ≠ s i := by
        by_contra hall; push Not at hall; exact hs (funext hall)
      have hp : (∏ i : Fin (N + 1), (Pi.single (s i) (1 : ℝ) : Fin np → ℝ) (s' i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp [hs, hp]
  simp_rw [hterm]; simp

/-- Impulse response representation (`IRR`) of `H` over scheduling set `P` with sub-Markov
parameter map `S_sub : Q⁺ → ℝ^{n_y × m}`. -/
def IsIRRWith {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) : Prop :=
  ∀ (t : ℕ) (ht : 0 < t) (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ),
    H (seqPrefix t p v) (seqLast t p v ht) =
      ∑ τ : Fin (t - 1),
        impulseWindow S_sub (t - 1 - τ.1) (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) *ᵥ
          v ⟨τ.1, by omega⟩

/-- Unfolded definition of `IsIRRWith`. -/
theorem isIRRWith_def {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) :
    IsIRRWith P H S_sub ↔
      ∀ (t : ℕ) (ht : 0 < t) (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ),
        H (seqPrefix t p v) (seqLast t p v ht) =
          ∑ τ : Fin (t - 1),
            impulseWindow S_sub (t - 1 - τ.1) (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) *ᵥ
              v ⟨τ.1, by omega⟩ := Iff.rfl

/-- Associated family of SO response maps `Ψ_H = {M_{q, l}}_{(q, l) ∈ Q × {1, ..., m}}`. -/
def lpvAssocΨ {np m ny : ℕ} (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) :
    (Fin np × Fin m) → List (Fin np) → Fin (np * ny) → ℝ :=
  fun j w row ↦ let p := finProdFinEquiv.symm row; S_sub ([j.1] ++ w ++ [p.1]) p.2 j.2

@[simp, grind =]
theorem lpvAssocΨ_apply {np m ny : ℕ}
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (q : Fin np) (l : Fin m) (w : List (Fin np)) (σ : Fin np) (r : Fin ny) :
    lpvAssocΨ S_sub (q, l) w (finProdFinEquiv (σ, r)) = S_sub ([q] ++ w ++ [σ]) r l := by
  simp [lpvAssocΨ]

/-- Associated SLS `R_Σ` of an `LPVSSA` `S`. -/
def LPVSSA.lpvAssocSLS {np m n ny : ℕ} (S : LPVSSA np m n ny) :
    SLS (Fin np) n (np * ny) (Fin np × Fin m) where
  A := S.A
  B := fun j i ↦ S.B j.1 i j.2
  C := Matrix.of fun row c ↦ let p := finProdFinEquiv.symm row; S.C p.1 p.2 c

@[simp, grind =]
theorem LPVSSA.lpvAssocSLS_A {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (q : Fin np) : S.lpvAssocSLS.A q = S.A q := by rfl

/-- Functional equality `S.lpvAssocSLS.A = S.A`. -/
@[simp, grind =]
theorem LPVSSA.lpvAssocSLS_A_eq {np m n ny : ℕ} (S : LPVSSA np m n ny) :
    S.lpvAssocSLS.A = S.A := by rfl

@[simp, grind =]
theorem LPVSSA.lpvAssocSLS_B {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (q : Fin np) (l : Fin m) (i : Fin n) : S.lpvAssocSLS.B (q, l) i = S.B q i l := by rfl

@[simp, grind =]
theorem LPVSSA.lpvAssocSLS_C_apply {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (σ : Fin np) (r : Fin ny) (c : Fin n) :
    S.lpvAssocSLS.C (finProdFinEquiv (σ, r)) c = S.C σ r c := by
  dsimp [LPVSSA.lpvAssocSLS]; rw [finProdFinEquiv.symm_apply_apply]

/-- Inverse correspondence `R ↦ Σ_R` from an SLS over `Fin np` to an `LPVSSA`. -/
def lpvOfSLS {np m n ny : ℕ} (R : SLS (Fin np) n (np * ny) (Fin np × Fin m)) :
    LPVSSA np m n ny where
  A := R.A
  B := fun q ↦ Matrix.of fun i l ↦ R.B (q, l) i
  C := fun σ ↦ Matrix.of fun r c ↦ R.C (finProdFinEquiv (σ, r)) c

@[simp, grind =]
theorem lpvOfSLS_A {np m n ny : ℕ}
    (R : SLS (Fin np) n (np * ny) (Fin np × Fin m)) : (lpvOfSLS R).A = R.A := by rfl

@[simp, grind =]
theorem lpvOfSLS_lpvAssocSLS {np m n ny : ℕ} (S : LPVSSA np m n ny) :
    lpvOfSLS S.lpvAssocSLS = S := by
  ext q i l <;> [rfl; rfl; (dsimp [lpvOfSLS]; rw [LPVSSA.lpvAssocSLS_C_apply])]

@[simp, grind =]
theorem lpvAssocSLS_lpvOfSLS {np m n ny : ℕ}
    (R : SLS (Fin np) n (np * ny) (Fin np × Fin m)) : (lpvOfSLS R).lpvAssocSLS = R := by
  ext x y
  · rfl
  · rfl
  · obtain ⟨⟨σ, r⟩, rfl⟩ := finProdFinEquiv.surjective x
    rw [LPVSSA.lpvAssocSLS_C_apply]; rfl

/-- Sub-Markov parameters of an `LPVSSA` `S`: `S([q₁] ++ v ++ [q₂]) = C_{q₂} A_v B_{q₁}`. -/
def LPVSSA.subMarkov {np m n ny : ℕ} (S : LPVSSA np m n ny) :
    List (Fin np) → Matrix (Fin ny) (Fin m) ℝ
  | [] => 0
  | q₁ :: rest => match rest.reverse with
    | [] => 0
    | q₂ :: midRev => S.C q₂ * wordProd S.A midRev.reverse * S.B q₁

/-- Simplification of `LPVSSA.subMarkov` on `q₁ :: (v ++ [q₂])`. -/
@[simp, grind =]
theorem LPVSSA.subMarkov_cons_concat {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (q₁ q₂ : Fin np) (v : List (Fin np)) :
    S.subMarkov (q₁ :: (v ++ [q₂])) = S.C q₂ * wordProd S.A v * S.B q₁ := by
  simp [LPVSSA.subMarkov]

/-- Sub-Markov parameter identity on `[q₁] ++ v ++ [q₂]`. -/
theorem LPVSSA.subMarkov_word {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (q₁ q₂ : Fin np) (v : List (Fin np)) :
    S.subMarkov ([q₁] ++ v ++ [q₂]) = S.C q₂ * wordProd S.A v * S.B q₁ := by
  simp [LPVSSA.subMarkov]

/-- Multilinear expansion of `wordProd` along `S.evalA`. -/
theorem wordProd_evalA_ofFn {np m n ny : ℕ} (S : LPVSSA np m n ny) :
    ∀ {k : ℕ} (p : Fin k → Fin np → ℝ),
      wordProd (fun x ↦ S.evalA x) (List.ofFn p) =
        ∑ s : (Fin k → Fin np), (∏ i : Fin k, p i (s i)) • wordProd S.A (List.ofFn s)
  | 0, p => by simp [wordProd_nil]
  | k + 1, p => by
    rw [List.ofFn_succ, wordProd_cons, wordProd_evalA_ofFn S (fun i ↦ p i.succ),
      LPVSSA.evalA_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rw [Finset.sum_comm]
    let e : Fin np × (Fin k → Fin np) ≃ (Fin (k + 1) → Fin np) :=
      { toFun := fun x ↦ Fin.cons x.1 x.2, invFun := fun s ↦ (s 0, fun i ↦ s i.succ),
        left_inv := fun x ↦ by ext i <;> simp,
        right_inv := fun s ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    rw [← Fintype.sum_equiv e
      (fun x ↦ (p 0 x.1 * ∏ i : Fin k, p i.succ (x.2 i)) •
        (wordProd S.A (List.ofFn x.2) * S.A x.1))
      (fun s ↦ (∏ i : Fin (k + 1), p i (s i)) • wordProd S.A (List.ofFn s))
      (fun x ↦ by
        rw [show e x = Fin.cons x.1 x.2 from rfl, List.ofFn_succ, Fin.cons_zero,
          wordProd_cons, Fin.prod_univ_succ]
        simp [Fin.cons_succ]), Fintype.sum_prod_type]
    simp_rw [mul_comm (p 0 _)]

/-- Decomposition of `List.ofFn s` on `Fin (k + 2)` into first element, middle `k`-element
slice, and last element. -/
theorem list_ofFn_split_first_last {α : Type*} {k : ℕ} (s : Fin (k + 2) → α) :
    List.ofFn s = [s 0] ++ (List.ofFn fun j : Fin k ↦ s ⟨j.1 + 1, by omega⟩) ++
      [s (Fin.last (k + 1))] := by
  have h1 : (fun i : Fin k ↦ s i.castSucc.succ) = fun j : Fin k ↦ s ⟨j.1 + 1, by omega⟩ :=
    funext fun _ ↦ rfl
  rw [List.ofFn_succ, List.ofFn_succ', List.concat_eq_append, h1]; simp [Fin.last]

/-- Every `LPVSSA` impulse window for `N ≥ 1` factors as `evalC (p (last)) * wordProd evalA *
evalB (p 0)` whenever `S_sub ([q₁] ++ v ++ [q₂]) = S.C q₂ * wordProd S.A v * S.B q₁`. -/
theorem impulseWindow_eq_eval {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hsub : ∀ q₁ q₂ : Fin np, ∀ v : List (Fin np),
      S_sub ([q₁] ++ v ++ [q₂]) = S.C q₂ * wordProd S.A v * S.B q₁)
    (k : ℕ) (p : Fin (k + 2) → Fin np → ℝ) :
    impulseWindow S_sub (k + 1) p = S.evalC (p (Fin.last (k + 1))) *
      wordProd (fun x ↦ S.evalA x) (List.ofFn fun j : Fin k ↦ p ⟨j.1 + 1, by omega⟩) *
      S.evalB (p 0) := by
  rw [wordProd_evalA_ofFn, LPVSSA.evalC_def, LPVSSA.evalB_def]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul]
  let e : Fin np × (Fin k → Fin np) × Fin np ≃ (Fin (k + 2) → Fin np) :=
    { toFun := fun x i ↦
        if h0 : i.1 = 0 then x.1 else if hk : i.1 ≤ k then x.2.1 ⟨i.1 - 1, by omega⟩ else x.2.2
      invFun := fun s ↦ (s 0, fun j ↦ s ⟨j.1 + 1, by omega⟩, s (Fin.last (k + 1)))
      left_inv := fun ⟨q₁, smid, q₂⟩ ↦ Prod.ext (by simp) (Prod.ext
        (funext fun j ↦ by simp [show j.1 + 1 ≤ k by omega]) (by simp [Fin.last]))
      right_inv := fun s ↦ funext fun i ↦ by
        dsimp only; split_ifs with h0 hk
        · congr 1; ext; exact h0.symm
        · congr 1; ext; dsimp; omega
        · congr 1; ext; simp [Fin.last]; omega }
  let F : Fin np × (Fin k → Fin np) × Fin np → Matrix (Fin ny) (Fin m) ℝ := fun x ↦
    (∏ i : Fin (k + 2), p i (e x i)) • S_sub (List.ofFn (e x))
  have hF : ∀ x, F x =
      (p 0 x.1 * ((∏ j : Fin k, p ⟨j.1 + 1, by omega⟩ (x.2.1 j)) * p (Fin.last (k + 1)) x.2.2)) •
        (S.C x.2.2 * wordProd S.A (List.ofFn x.2.1) * S.B x.1) := by
    rintro ⟨q₁, smid, q₂⟩
    have hlist : List.ofFn (e (q₁, smid, q₂)) = [q₁] ++ List.ofFn smid ++ [q₂] := by
      rw [list_ofFn_split_first_last]; simp [e, Fin.last]
    have hprod : (∏ i : Fin (k + 2), p i (e (q₁, smid, q₂) i)) =
        p 0 q₁ * ((∏ j : Fin k, p ⟨j.1 + 1, by omega⟩ (smid j)) * p (Fin.last (k + 1)) q₂) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have hm : ∀ r : Fin k, p r.castSucc.succ (e (q₁, smid, q₂) r.castSucc.succ) =
          p ⟨r.1 + 1, by omega⟩ (smid r) := fun r ↦ by
        rw [show e (q₁, smid, q₂) r.castSucc.succ = smid r by simp [e, show r.1 + 1 ≤ k by omega]]
        exact congrArg (fun x ↦ p x (smid r)) (Fin.ext rfl)
      rw [show e (q₁, smid, q₂) 0 = q₁ by simp [e],
        show e (q₁, smid, q₂) (Fin.last k).succ = q₂ by simp [e],
        show (Fin.last k).succ = Fin.last (k + 1) from rfl,
        Finset.prod_congr rfl (fun r _ ↦ hm r)]
    simp only [F, hlist, hsub q₁ q₂ (List.ofFn smid), hprod]
  rw [impulseWindow_def, ← Fintype.sum_equiv e F _ (fun _ ↦ rfl)]
  simp_rw [hF, Fintype.sum_prod_type]

/-- Congruence for `impulseWindow` across equal window lengths and scheduling maps. -/
theorem impulseWindow_congr {np m ny : ℕ} (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ = N₂) {p₁ : Fin (N₁ + 1) → Fin np → ℝ}
    {p₂ : Fin (N₂ + 1) → Fin np → ℝ} (hp : ∀ i : Fin (N₁ + 1), p₁ i = p₂ ⟨i.1, by omega⟩) :
    impulseWindow S_sub N₁ p₁ = impulseWindow S_sub N₂ p₂ := by
  subst hN; congr 1; funext i; exact hp i

/-- Explicit state rollout formula for `LPVSSA.toSSR` from `x₀` along `(p, v)`. -/
theorem lpv_toSSR_state_ofFn {np m n ny : ℕ} (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ))
    (x₀ : Fin n → ℝ) :
    ∀ (t : ℕ) (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ),
      (S.toSSR P).state x₀ (List.ofFn fun i : Fin t ↦ (p i, v i)) =
        wordProd (fun x : ↥P ↦ S.evalA x.1) (List.ofFn p) *ᵥ x₀ +
          ∑ τ : Fin t, wordProd (fun x : ↥P ↦ S.evalA x.1)
            (List.ofFn fun j : Fin (t - 1 - τ.1) ↦ p ⟨τ.1 + 1 + j.1, by omega⟩) *ᵥ
            (S.evalB (p τ).1 *ᵥ v τ)
  | 0, p, v => by simp [wordProd_nil]
  | t + 1, p, v => by
    have hsplit : (List.ofFn fun i : Fin (t + 1) ↦ (p i, v i)) =
        (List.ofFn fun i : Fin t ↦ (p i.castSucc, v i.castSucc)) ++
          [(p (Fin.last t), v (Fin.last t))] := by rw [List.ofFn_succ', List.concat_eq_append]
    have hpsplit : List.ofFn p =
        List.ofFn (fun i : Fin t ↦ p i.castSucc) ++ [p (Fin.last t)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [hsplit, SSR.state_append, SSR.state_cons, SSR.state_nil, LPVSSA.toSSR_f,
      lpv_toSSR_state_ofFn S P x₀ t (fun i ↦ p i.castSucc) (fun i ↦ v i.castSucc),
      Matrix.mulVec_add, Matrix.mulVec_mulVec, hpsplit, wordProd_concat,
      Fin.sum_univ_castSucc, Matrix.mulVec_sum]; dsimp only
    have hlast : wordProd (fun x : ↥P ↦ S.evalA x.1)
        (List.ofFn fun j : Fin ((t + 1) - 1 - (Fin.last t).1) ↦
          p ⟨(Fin.last t).1 + 1 + j.1, by omega⟩) *ᵥ
        (S.evalB (p (Fin.last t)).1 *ᵥ v (Fin.last t)) =
        S.evalB (p (Fin.last t)).1 *ᵥ v (Fin.last t) := by
      rw [show (List.ofFn fun j : Fin ((t + 1) - 1 - (Fin.last t).1) ↦
        p ⟨(Fin.last t).1 + 1 + j.1, by omega⟩) = [] from by
          rw [List.eq_nil_iff_length_eq_zero, List.length_ofFn]; simp,
        wordProd_nil, Matrix.one_mulVec]
    have hsum : ∑ τ : Fin t, S.evalA (p (Fin.last t)).1 *ᵥ
          (wordProd (fun x : ↥P ↦ S.evalA x.1) (List.ofFn fun j : Fin (t - 1 - τ.1) ↦
            p (⟨τ.1 + 1 + j.1, by omega⟩ : Fin t).castSucc) *ᵥ
            (S.evalB (p τ.castSucc).1 *ᵥ v τ.castSucc)) =
        ∑ τ : Fin t, wordProd (fun x : ↥P ↦ S.evalA x.1)
          (List.ofFn fun j : Fin ((t + 1) - 1 - τ.castSucc.1) ↦
            p ⟨τ.castSucc.1 + 1 + j.1, by omega⟩) *ᵥ
          (S.evalB (p τ.castSucc).1 *ᵥ v τ.castSucc) := by
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Matrix.mulVec_mulVec, ← wordProd_concat (fun x : ↥P ↦ S.evalA x.1)]
      congr 2; apply List.ext_getElem
      · simp only [List.length_append, List.length_ofFn, List.length_singleton]; dsimp; omega
      · intro i hi1 hi2
        simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi1
        simp only [List.length_ofFn] at hi2; rw [List.getElem_append]; split_ifs with hlt
        · simp [Fin.castSucc]
        · simp only [List.length_ofFn] at hlt
          simp only [List.getElem_singleton, List.getElem_ofFn]; congr 1; ext; dsimp; omega
    rw [hlast, hsum]; abel

/-- State rollout from arbitrary `x₀` separates into homogeneous and forced parts. -/
theorem lpv_toSSR_state_affine {np m n ny : ℕ} (S : LPVSSA np m n ny) (P : Set (Fin np → ℝ))
    (x₀ : Fin n → ℝ) (w : List (↥P × (Fin m → ℝ))) : (S.toSSR P).state x₀ w =
      wordProd (fun x : ↥P ↦ S.evalA x.1) (w.map Prod.fst) *ᵥ x₀ +
        (S.toSSR P).state 0 w := by
  induction w generalizing x₀ with
  | nil => simp [wordProd_nil]
  | cons u w ih =>
    rw [SSR.state_cons, SSR.state_cons, LPVSSA.toSSR_f, LPVSSA.toSSR_f,
      Matrix.mulVec_zero, zero_add, ih, ih (S.evalB u.1.1 *ᵥ u.2), List.map_cons, wordProd_cons,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel

/-- Output response of `LPVSSA.toSSR` from `x₀ = 0` matches `impulseWindow S_sub`. -/
theorem lpv_toSSR_output_eq_impulse {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (P : Set (Fin np → ℝ)) (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hsub : ∀ q₁ q₂ : Fin np, ∀ v : List (Fin np),
      S_sub ([q₁] ++ v ++ [q₂]) = S.C q₂ * wordProd S.A v * S.B q₁)
    (t : ℕ) (ht : 0 < t) (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ) :
    (S.toSSR P).output 0 (seqPrefix t p v) (seqLast t p v ht) = ∑ τ : Fin (t - 1),
      impulseWindow S_sub (t - 1 - τ.1) (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) *ᵥ
        v ⟨τ.1, by omega⟩ := by
  rw [SSR.output_def, seqLast_def, LPVSSA.toSSR_h]
  have hstate := lpv_toSSR_state_ofFn S P 0 (t - 1)
    (fun i ↦ p ⟨i.1, by omega⟩) (fun i ↦ v ⟨i.1, by omega⟩)
  change (S.toSSR P).state 0 (seqPrefix t p v) = _ at hstate
  rw [hstate, Matrix.mulVec_zero, zero_add, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hwp : ∀ {k : ℕ} (f : Fin k → ↥P), wordProd (fun x : ↥P ↦ S.evalA x.1) (List.ofFn f) =
      wordProd (fun x : Fin np → ℝ ↦ S.evalA x) (List.ofFn fun j ↦ (f j).1) := fun f ↦ by
    rw [show (List.ofFn fun j ↦ (f j).1) = (List.ofFn f).map Subtype.val by
      simp [List.map_ofFn, Function.comp_def]]
    induction (List.ofFn f) with
    | nil => simp [wordProd_nil] | cons a l ih => simp [wordProd_cons, ih]
  rw [hwp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have heval := impulseWindow_eq_eval S S_sub hsub (t - 2 - τ.1)
    (fun i : Fin ((t - 2 - τ.1) + 2) ↦ (p ⟨τ.1 + i.1, by omega⟩).1)
  have hwin : impulseWindow S_sub (t - 1 - τ.1) (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) =
      impulseWindow S_sub (t - 2 - τ.1 + 1)
        (fun i : Fin ((t - 2 - τ.1) + 2) ↦ (p ⟨τ.1 + i.1, by omega⟩).1) :=
    impulseWindow_congr S_sub (by omega) (fun _ ↦ rfl)
  have hlast_p :
      p ⟨τ.1 + (Fin.last (t - 2 - τ.1 + 1)).1, by have := τ.isLt; simp [Fin.last]; omega⟩ =
        p ⟨t - 1, by omega⟩ := by
    congr 1; ext; simp only [Fin.last]; have := τ.isLt; omega
  have hmid_p : (List.ofFn fun j : Fin (t - 2 - τ.1) ↦
        (p ⟨τ.1 + (⟨j.1 + 1, by omega⟩ : Fin ((t - 2 - τ.1) + 2)).1, by omega⟩).1) =
      List.ofFn fun j : Fin (t - 1 - 1 - τ.1) ↦ (p ⟨τ.1 + 1 + j.1, by omega⟩).1 := by
    apply List.ext_getElem; · simp; omega
    · intro i hi _; simp only [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
      congr 2; ext; dsimp; omega
  rw [hwin, heval, hlast_p, hmid_p]; simp [Matrix.mul_assoc]

/-- Entrywise evaluation of `S.lpvAssocSLS` equals the `(r, l)` entry of the sub-Markov
parameter `S.C q₂ * wordProd S.A v * S.B q₁`. -/
theorem lpvAssocSLS_eval_entry {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (q₁ q₂ : Fin np) (l : Fin m) (v : List (Fin np)) (r : Fin ny) :
    (S.lpvAssocSLS.C *ᵥ (wordProd S.lpvAssocSLS.A v *ᵥ S.lpvAssocSLS.B (q₁, l)))
        (finProdFinEquiv (q₂, r)) = (S.C q₂ * wordProd S.A v * S.B q₁) r l := by
  rw [LPVSSA.lpvAssocSLS_A_eq, Matrix.mul_assoc]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
    LPVSSA.lpvAssocSLS_C_apply, LPVSSA.lpvAssocSLS_B]

/-- Any `LPVSSA` `S` realizing `H` satisfies `IsIRRWith P H S.subMarkov`. -/
theorem LPVSSA.realizes_subMarkov {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (P : Set (Fin np → ℝ)) (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (hreal : S.Realizes P H) : IsIRRWith P H S.subMarkov := by
  rw [LPVSSA.realizes_def, SSR.realizesGen_def] at hreal
  rw [isIRRWith_def]
  intro t ht p v; have h0 := hreal () (seqPrefix t p v) (seqLast t p v ht)
  rw [LPVSSA.toSSR_B] at h0; rw [h0]
  exact lpv_toSSR_output_eq_impulse S P S.subMarkov
    (fun q₁ q₂ w ↦ S.subMarkov_word q₁ q₂ w) t ht p v

/-- If `S.lpvAssocSLS` realizes `lpvAssocΨ S_sub` and `H` has IRR `S_sub`, then `S` realizes `H`
over `P`. -/
theorem LPVSSA.realizes_of_assocSLS {np m n ny : ℕ} (S : LPVSSA np m n ny)
    (P : Set (Fin np → ℝ)) (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hIRR : IsIRRWith P H S_sub) (hSLS : S.lpvAssocSLS.Realizes (lpvAssocΨ S_sub)) :
    S.Realizes P H := by
  rw [LPVSSA.realizes_def, SSR.realizesGen_def]
  rw [isIRRWith_def] at hIRR
  rw [SLS.realizes_def] at hSLS
  have hsub : ∀ q₁ q₂ : Fin np, ∀ v : List (Fin np),
      S_sub ([q₁] ++ v ++ [q₂]) = S.C q₂ * wordProd S.A v * S.B q₁ := fun q₁ q₂ v ↦ by
    ext r l; have h1 := congrFun (hSLS (q₁, l) v) (finProdFinEquiv (q₂, r))
    rwa [lpvAssocΨ_apply, lpvAssocSLS_eval_entry] at h1
  intro _ pref last; obtain ⟨t, ht, p, v, rfl, rfl⟩ := exists_seq_eq_prefix_last pref last
  rw [LPVSSA.toSSR_B, hIRR t ht p v, lpv_toSSR_output_eq_impulse S P S_sub hsub t ht p v]

/-- Canonical finite word `[q₁] ++ v ++ [q₂]` indexed by `Fin (v.length + 2)`. -/
def irrBasisWord {np : ℕ} (q₁ q₂ : Fin np) (v : List (Fin np)) :
    Fin (v.length + 2) → Fin np :=
  fun i ↦ if i.1 = 0 then q₁ else if hk : i.1 - 1 < v.length then v[i.1 - 1] else q₂

/-- `List.ofFn (irrBasisWord q₁ q₂ v)` equals `[q₁] ++ v ++ [q₂]`. -/
theorem list_ofFn_irrBasisWord {np : ℕ} (q₁ q₂ : Fin np) (v : List (Fin np)) :
    List.ofFn (irrBasisWord q₁ q₂ v) = [q₁] ++ v ++ [q₂] := by
  rw [list_ofFn_split_first_last]; simp [irrBasisWord, Fin.last]

/-- Evaluating an IRR sum against a single impulse at time `0` along standard basis vectors
extracts `M_sub ([q₁] ++ v ++ [q₂]) *ᵥ Pi.single l 1`. -/
theorem eval_irr_basis_single {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    (hP : ∀ i : Fin np, Pi.single i (1 : ℝ) ∈ P)
    (q₁ q₂ : Fin np) (v : List (Fin np)) (l : Fin m) :
    let t := v.length + 2
    let p : Fin t → ↥P := fun i ↦ ⟨Pi.single (irrBasisWord q₁ q₂ v i) 1, hP _⟩
    let u : Fin t → Fin m → ℝ := fun i ↦ if i.1 = 0 then Pi.single l (1 : ℝ) else 0
    ∀ M_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ,
      (∑ τ : Fin (t - 1), impulseWindow M_sub (t - 1 - τ.1)
        (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) *ᵥ u ⟨τ.1, by omega⟩) =
        M_sub ([q₁] ++ v ++ [q₂]) *ᵥ Pi.single l (1 : ℝ) := fun M_sub ↦ by
  dsimp only
  rw [Finset.sum_eq_single ⟨0, by omega⟩
    (fun τ _ hne ↦ by have hpos : τ.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0); simp [hpos]) (by simp)]
  have hcongr : impulseWindow M_sub
        (v.length + 2 - 1 - (⟨0, by omega⟩ : Fin (v.length + 2 - 1)).1)
      (fun i ↦ (⟨Pi.single (irrBasisWord q₁ q₂ v
        ⟨(⟨0, by omega⟩ : Fin (v.length + 2 - 1)).1 + i.1, by omega⟩) 1, hP _⟩ : ↥P).1) =
      impulseWindow M_sub (v.length + 1)
        (fun i ↦ Pi.single (irrBasisWord q₁ q₂ v i) (1 : ℝ)) :=
    impulseWindow_congr M_sub (by change v.length + 2 - 1 - 0 = v.length + 1; omega)
      fun i ↦ by ext; simp
  rw [hcongr, impulseWindow_single, list_ofFn_irrBasisWord]; simp

end IRRAndSLS

end

end Papers.arxiv_2607_03849
