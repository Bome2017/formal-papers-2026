module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Transposed
   Novikov-Poisson algebras", arXiv:2602.12519, https://arxiv.org/abs/2602.12519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12519/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2602_12519.Defs

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Solvable and Non-Solvable Novikov Examples and Errata Witnesses

This module formalizes the concrete finite-dimensional complex coordinate examples and errata
witnesses for Section 3.2 of Jiarou Jin and Yanyong Hong, *Transposed Novikov-Poisson algebras*
(`arXiv:2602.12519v1`):

1. `OneDimZeroNovikov`: the 1-dimensional zero-multiplication Novikov algebra over `ℂ`,
   demonstrating that `Ann_A(A) ≠ ⊥` and `A ∘ A ≠ ⊤` alone do not imply the existence of a
   nontrivial $\frac{1}{2}$-derivation without `2 ≤ dim A`.
2. `SolvableDisjointNovikov`: the 3-dimensional transitive (right nilpotent and solvable) Novikov
   algebra `e₃ ∘ e₂ = e₂` with `Ann_A(A) = ℂ e₁`, `A ∘ A = ℂ e₂`, and nontrivial transposed
   Novikov-Poisson product `e₁ · e₁ = 2 e₁`.
3. `NonSolvableIdempotentNovikov`: the 3-dimensional non-solvable Novikov algebra `e₁ ∘ e₁ = e₂`,
   `e₃ ∘ e₃ = e₃` with `Ann_A(A) = ℂ e₂`, `A ∘ A = ℂ e₂ ⊕ ℂ e₃`, and nontrivial transposed
   Novikov-Poisson product `e₁ · e₁ = e₂`.
4. `HalfWeightTransitiveNovikov`: the 3-dimensional transitive Novikov algebra `e₂ ∘ e₂ = e₁`,
   `e₃ ∘ e₁ = e₁`, `e₃ ∘ e₂ = (1/2) e₂` with `Ann_A(A) = 0`, together with the complete
   classification of its transposed Novikov-Poisson structures `e₂ · e₂ = c e₁` (disproving the
   triviality claim on L1500), plus the genuine rigid 3-dimensional solvable `Ann_A(A) = 0` witness
   `RigidTransitiveNovikov` (`e₃ ∘ e₁ = -e₁`, `e₃ ∘ e₂ = -e₂`) on which every
   $\frac{1}{2}$-derivation is scalar and every transposed Novikov-Poisson structure has `dot = 0`.
5. `FourDimSquareAnnihilatorNovikov`: a 4-dimensional solvable Novikov algebra (`w ∘ z = e₁`,
   `e₁ ∘ z = e₀`, `z ∘ e₁ = -e₀`) non-vacuously witnessing the repaired `Ann_A(A ∘ A)`
   $\frac{1}{2}$-derivation and transposed Novikov-Poisson hypotheses.

## Main declarations

- `Papers.arxiv_2602_12519.OneDimZeroNovikov`,
  `Papers.arxiv_2602_12519.oneDimZeroNovikov_counterexample`.
- `Papers.arxiv_2602_12519.SolvableDisjointNovikov`,
  `Papers.arxiv_2602_12519.solvableDisjointDot`,
  `Papers.arxiv_2602_12519.solvableDisjoint_isTransposedNovikovPoisson`.
- `Papers.arxiv_2602_12519.NonSolvableIdempotentNovikov`,
  `Papers.arxiv_2602_12519.nonSolvableIdempotentDot`,
  `Papers.arxiv_2602_12519.nonSolvableIdempotent_isTransposedNovikovPoisson`.
- `Papers.arxiv_2602_12519.HalfWeightTransitiveNovikov`,
  `Papers.arxiv_2602_12519.halfWeightDot`,
  `Papers.arxiv_2602_12519.isTransposedNovikovPoisson_halfWeight_iff`,
  `Papers.arxiv_2602_12519.halfWeightDot_one_nontrivial`.
- `Papers.arxiv_2602_12519.RigidTransitiveNovikov`,
  `Papers.arxiv_2602_12519.rigidTransitive_halfDerivation_trivial`,
  `Papers.arxiv_2602_12519.rigidTransitive_dot_eq_zero`.
- `Papers.arxiv_2602_12519.FourDimSquareAnnihilatorNovikov`,
  `Papers.arxiv_2602_12519.fourDimSquareAnnihilator_witness`.

## Source correspondence

- `Transposed_Novikov-Poisson_algebras-Final-new.tex`:
  - Lemma 3.13 counterexample (L1423–1428): `OneDimZeroNovikov`,
    `oneDimZeroNovikov_counterexample`.
  - Example 3.16 (L1473–1480): `SolvableDisjointNovikov`, `solvableDisjointDot`,
    `solvableDisjoint_isRightNilpotent`, `solvableDisjoint_isSolvable`,
    `solvableDisjoint_annihilator`, `solvableDisjoint_squareSubmodule`,
    `solvableDisjoint_isTransposedNovikovPoisson`.
  - Example 3.17 (L1485–1491): `NonSolvableIdempotentNovikov`, `nonSolvableIdempotentDot`,
    `nonSolvableIdempotent_not_isSolvable`, `nonSolvableIdempotent_not_isRightNilpotent`,
    `nonSolvableIdempotent_annihilator`, `nonSolvableIdempotent_squareSubmodule`,
    `nonSolvableIdempotent_isTransposedNovikovPoisson`.
  - Example 3.18 (L1495–1501): `HalfWeightTransitiveNovikov`, `halfWeightDot`,
    `halfWeight_isRightNilpotent`, `halfWeight_isSolvable`, `halfWeight_annihilator`,
    `isTransposedNovikovPoisson_halfWeight_iff`, `halfWeightDot_one_nontrivial`,
    `RigidTransitiveNovikov`, `rigidTransitive_isRightNilpotent`, `rigidTransitive_isSolvable`,
    `rigidTransitive_annihilator`, `rigidTransitive_halfDerivation_trivial`,
    `rigidTransitive_dot_eq_zero`.
  - Lemma 3.19 & Theorem 3.20 repaired witness (L1506–1560): `FourDimSquareAnnihilatorNovikov`,
    `fourDimSquareAnnihilator_isSolvable`, `fourDimSquareAnnihilator_witness`.

## Formalization Notes

1. **Lemma 3.13 (`arXiv:2602.12519v1`, L1423–1428)**: `OneDimZeroNovikov` (`ℂ` with zero product)
   has `finrank ℂ = 1`, `Ann_A(A) = ⊤ ≠ ⊥`, and `A ∘ A = ⊥ ≠ ⊤`, yet admits no nontrivial
   $\frac{1}{2}$-derivation (`oneDimZeroNovikov_counterexample`).
2. **Example 3.18 (`arXiv:2602.12519v1`, L1495–1501)**: On `HalfWeightTransitiveNovikov`
   (`e₂ ∘ e₂ = e₁`, `e₃ ∘ e₁ = e₁`, `e₃ ∘ e₂ = (1/2) e₂`), L1500 states that every transposed
   Novikov-Poisson structure is trivial. We prove that `dot` forms a transposed Novikov-Poisson
   algebra if and only if `dot = halfWeightDot c` (`e₂ · e₂ = c e₁`) for some `c : ℂ`
   (`isTransposedNovikovPoisson_halfWeight_iff`), giving a nontrivial structure at `c = 1`
   (`halfWeightDot_one_nontrivial`), and construct the genuine rigid 3-dimensional solvable
   `Ann_A(A) = 0` Novikov algebra `RigidTransitiveNovikov` (`e₃ ∘ e₁ = -e₁`, `e₃ ∘ e₂ = -e₂`)
   whose transposed Novikov-Poisson structures all vanish (`rigidTransitive_dot_eq_zero`).
3. **Lemma 3.19 & Theorem 3.20 (`arXiv:2602.12519v1`, L1506–1560)**:
   `FourDimSquareAnnihilatorNovikov` (`w ∘ z = e₁`, `e₁ ∘ z = e₀`, `z ∘ e₁ = -e₀`) is a
   4-dimensional solvable left Novikov algebra simultaneously satisfying all hypotheses of the
   repaired `Ann_A(A ∘ A)` constructions (`fourDimSquareAnnihilator_witness`).
-/

public section

namespace Papers.arxiv_2602_12519

private lemma vec3_decomp (x : Fin 3 → ℂ) :
    x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
  ext i
  fin_cases i <;> simp

private lemma bilinAlg_decomp3 {op : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)}
    (x : LinearMap.BilinAlg op) :
    x = x.val 0 • LinearMap.toBilinAlg op (Pi.single 0 1) +
      x.val 1 • LinearMap.toBilinAlg op (Pi.single 1 1) +
      x.val 2 • LinearMap.toBilinAlg op (Pi.single 2 1) := by
  apply LinearMap.BilinAlg.ext
  simpa using vec3_decomp x.val

private lemma bilin_eq_of_basis3 {op : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)}
    {d₁ d₂ : LinearMap.BilinAlg op →ₗ[ℂ] LinearMap.BilinAlg op →ₗ[ℂ] LinearMap.BilinAlg op}
    (h : ∀ i j : Fin 3,
      d₁ (LinearMap.toBilinAlg op (Pi.single i 1)) (LinearMap.toBilinAlg op (Pi.single j 1)) =
        d₂ (LinearMap.toBilinAlg op (Pi.single i 1)) (LinearMap.toBilinAlg op (Pi.single j 1))) :
    d₁ = d₂ := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [bilinAlg_decomp3 x, bilinAlg_decomp3 y]
  simp [h]

private lemma isLeftNovikovBilin_of_mul_coords {V : Type*} [AddCommGroup V] [Module ℂ V]
    {circ : V →ₗ[ℂ] V →ₗ[ℂ] V}
    (hls : ∀ x y z : V, circ (circ x y) z - circ x (circ y z) =
      circ (circ y x) z - circ y (circ x z))
    (hrc : ∀ x y z : V, circ (circ x y) z = circ (circ x z) y) :
    IsLeftNovikovBilin circ :=
  isLeftNovikovBilin_iff.mpr ⟨hls, hrc⟩

private lemma rightPower_three_eq_bot_of_mul_mul_eq_zero {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] (h : ∀ x y z : A, (x * y) * z = 0) :
    NonAssocAlgebra.rightPower ℂ A 3 = ⊥ := by
  rw [NonAssocAlgebra.rightPower_succ ℂ A (by omega),
    NonAssocAlgebra.rightPower_succ ℂ A (by omega), NonAssocAlgebra.rightPower_one,
    ← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro u hu z _
  rw [NonAssocAlgebra.mulSubmodule_def] at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, _, y, _, rfl⟩
    rw [Submodule.mem_bot]
    exact h x y z
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

private lemma derivedSeries_two_eq_bot_of_square_mul_zero {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (h : ∀ x y u v : A, (x * y) * (u * v) = 0) :
    NonAssocAlgebra.derivedSeries ℂ A 2 = ⊥ := by
  rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_one,
    NonAssocAlgebra.squareSubmodule_def, ← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro p hp q hq
  rw [NonAssocAlgebra.mulSubmodule_def] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨x, _, y, _, rfl⟩
    rw [NonAssocAlgebra.mulSubmodule_def] at hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨u, _, v, _, rfl⟩
      rw [Submodule.mem_bot]
      exact h x y u v
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-! ### 1. One-dimensional counterexample (`dim A = 1`, `A ∘ A = 0`) -/

section OneDimCounterexample

/-- The 1-dimensional zero-multiplication Novikov algebra over `ℂ`. -/
abbrev OneDimZeroNovikov : Type := LinearMap.BilinAlg (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ)

instance instLeftNovikovRingOneDimZeroNovikov : LeftNovikovRing OneDimZeroNovikov :=
  (isLeftNovikovBilin_zero (R := ℂ) (A := ℂ)).leftNovikovRing

instance instLeftNovikovAlgebraOneDimZeroNovikov : LeftNovikovAlgebra ℂ OneDimZeroNovikov :=
  (isLeftNovikovBilin_zero (R := ℂ) (A := ℂ)).leftNovikovAlgebra

instance instFiniteDimensionalOneDimZeroNovikov : FiniteDimensional ℂ OneDimZeroNovikov :=
  (LinearMap.ofBilinAlg (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ)).symm.finiteDimensional

/-- Counterexample showing that `Ann_A(A) ≠ ⊥` and `A ∘ A ≠ ⊤` alone do not yield a nontrivial
$\frac{1}{2}$-derivation when `dim A = 1`. -/
theorem oneDimZeroNovikov_counterexample :
    Module.finrank ℂ OneDimZeroNovikov = 1 ∧
      NonAssocAlgebra.annihilator ℂ OneDimZeroNovikov ≠ ⊥ ∧
      NonAssocAlgebra.squareSubmodule ℂ OneDimZeroNovikov = ⊥ ∧
      NonAssocAlgebra.squareSubmodule ℂ OneDimZeroNovikov ≠ ⊤ ∧
      ¬ ∃ φ : OneDimZeroNovikov →ₗ[ℂ] OneDimZeroNovikov, IsNontrivialHalfDerivation φ := by
  have hfin : Module.finrank ℂ OneDimZeroNovikov = 1 := by
    rw [(LinearMap.ofBilinAlg (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ)).finrank_eq, Module.finrank_self]
  have hsq_bot : NonAssocAlgebra.squareSubmodule ℂ OneDimZeroNovikov = ⊥ := by
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def,
      Submodule.span_eq_bot]
    rintro _ ⟨x, _, y, _, rfl⟩
    exact LinearMap.BilinAlg.ext rfl
  have h1ne : (LinearMap.toBilinAlg (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (1 : ℂ)) ≠ 0 := by
    intro h
    have := congrArg LinearMap.BilinAlg.val h
    simp at this
  have hann_ne : NonAssocAlgebra.annihilator ℂ OneDimZeroNovikov ≠ ⊥ := by
    intro hbot
    have hmem : LinearMap.toBilinAlg (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (1 : ℂ) ∈
        NonAssocAlgebra.annihilator ℂ OneDimZeroNovikov := by
      rw [NonAssocAlgebra.mem_annihilator_iff]
      intro y
      exact ⟨LinearMap.BilinAlg.ext rfl, LinearMap.BilinAlg.ext rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact h1ne hmem
  have hsq_ne_top : NonAssocAlgebra.squareSubmodule ℂ OneDimZeroNovikov ≠ ⊤ := by
    intro htop
    have hmem : LinearMap.toBilinAlg (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (1 : ℂ) ∈
        (⊥ : Submodule ℂ OneDimZeroNovikov) := by
      rw [← hsq_bot, htop]
      exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact h1ne hmem
  refine ⟨hfin, hann_ne, hsq_bot, hsq_ne_top, ?_⟩
  rintro ⟨φ, hnt⟩
  obtain ⟨_, hntriv⟩ := isNontrivialHalfDerivation_iff.mp hnt
  apply hntriv
  rw [isTrivialHalfDerivation_iff]
  refine ⟨(φ (LinearMap.toBilinAlg (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) 1)).val, LinearMap.ext fun x ↦ ?_⟩
  have hx : x = x.val • LinearMap.toBilinAlg (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) 1 := by
    apply LinearMap.BilinAlg.ext
    simp
  conv_lhs => rw [hx]
  rw [map_smul]
  apply LinearMap.BilinAlg.ext
  simp [mul_comm]

end OneDimCounterexample

/-! ### 2. 3-dimensional solvable Novikov algebra with `(A ∘ A) ∩ Ann_A(A) = 0` -/

section SolvableDisjointExample

/-- Bilinear multiplication `e₃ ∘ e₂ = e₂` on `ℂ³`. -/
noncomputable def solvableDisjointCirc : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ (x 2 * y 1) • Pi.single 1 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)

theorem solvableDisjointCirc_apply (x y : Fin 3 → ℂ) :
    solvableDisjointCirc x y = (x 2 * y 1) • Pi.single 1 1 := by rfl

/-- `solvableDisjointCirc` is a left Novikov multiplication. -/
theorem solvableDisjointCirc_isLeftNovikovBilin :
    IsLeftNovikovBilin solvableDisjointCirc := by
  refine isLeftNovikovBilin_of_mul_coords (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · ext i; fin_cases i <;> simp [solvableDisjointCirc_apply]; ring
  · ext i; fin_cases i <;> simp [solvableDisjointCirc_apply]

/-- The 3-dimensional solvable left Novikov algebra `e₃ ∘ e₂ = e₂`. -/
abbrev SolvableDisjointNovikov : Type := LinearMap.BilinAlg solvableDisjointCirc

noncomputable instance instLeftNovikovRingSolvableDisjoint :
    LeftNovikovRing SolvableDisjointNovikov :=
  solvableDisjointCirc_isLeftNovikovBilin.leftNovikovRing

noncomputable instance instLeftNovikovAlgebraSolvableDisjoint :
    LeftNovikovAlgebra ℂ SolvableDisjointNovikov :=
  solvableDisjointCirc_isLeftNovikovBilin.leftNovikovAlgebra

/-- Commutative associative product `e₁ · e₁ = 2 e₁` on `SolvableDisjointNovikov`. -/
noncomputable def solvableDisjointDot :
    SolvableDisjointNovikov →ₗ[ℂ] SolvableDisjointNovikov →ₗ[ℂ] SolvableDisjointNovikov :=
  LinearMap.mk₂ ℂ (fun x y ↦ LinearMap.toBilinAlg solvableDisjointCirc
      ((2 * x.val 0 * y.val 0) • Pi.single 0 1))
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)

theorem solvableDisjointDot_apply_val (x y : SolvableDisjointNovikov) :
    (solvableDisjointDot x y).val = (2 * x.val 0 * y.val 0) • Pi.single 0 1 := by rfl

/-- `SolvableDisjointNovikov` is right nilpotent (with right power `3` equal to `⊥`). -/
theorem solvableDisjoint_isRightNilpotent :
    NonAssocAlgebra.IsRightNilpotent ℂ SolvableDisjointNovikov := by
  refine ⟨3, by omega, rightPower_three_eq_bot_of_mul_mul_eq_zero fun x y z ↦ ?_⟩
  apply LinearMap.BilinAlg.ext
  ext i
  fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply]

/-- `SolvableDisjointNovikov` is solvable (with derived series `2` equal to `⊥`). -/
theorem solvableDisjoint_isSolvable :
    NonAssocAlgebra.IsSolvable ℂ SolvableDisjointNovikov := by
  refine ⟨2, derivedSeries_two_eq_bot_of_square_mul_zero fun x y u v ↦ ?_⟩
  apply LinearMap.BilinAlg.ext
  ext i
  fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply]

/-- The annihilator of `SolvableDisjointNovikov` is `span ℂ {e₁}`. -/
theorem solvableDisjoint_annihilator :
    NonAssocAlgebra.annihilator ℂ SolvableDisjointNovikov =
      Submodule.span ℂ {LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 0 1)} := by
  ext x
  rw [NonAssocAlgebra.mem_annihilator_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h2 : x.val 2 = 0 := by
      simpa [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply] using
        congrArg (fun v : SolvableDisjointNovikov ↦ v.val 1)
          (hx (LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 1 1))).1
    have h1 : x.val 1 = 0 := by
      simpa [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply] using
        congrArg (fun v : SolvableDisjointNovikov ↦ v.val 1)
          (hx (LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 2 1))).2
    refine ⟨x.val 0, ?_⟩
    apply LinearMap.BilinAlg.ext
    ext i
    fin_cases i <;> simp [h1, h2]
  · rintro ⟨c, rfl⟩ y
    constructor <;>
      (apply LinearMap.BilinAlg.ext; ext i;
        fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply])

/-- The square submodule of `SolvableDisjointNovikov` is `span ℂ {e₂}`. -/
theorem solvableDisjoint_squareSubmodule :
    NonAssocAlgebra.squareSubmodule ℂ SolvableDisjointNovikov =
      Submodule.span ℂ {LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 1 1)} := by
  apply le_antisymm
  · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _
    rw [Submodule.mem_span_singleton]
    refine ⟨x.val 2 * y.val 1, ?_⟩
    apply LinearMap.BilinAlg.ext
    simp [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply]
  · rw [Submodule.span_singleton_le_iff_mem]
    have hmul : LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 2 1) *
        LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 1 1) =
        LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 1 1) := by
      apply LinearMap.BilinAlg.ext
      ext i
      fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply]
    rw [← hmul]
    exact NonAssocAlgebra.mul_mem_squareSubmodule _ _

/-- `solvableDisjointDot` defines a nontrivial transposed Novikov-Poisson structure on
`SolvableDisjointNovikov`. -/
theorem solvableDisjoint_isTransposedNovikovPoisson :
    IsTransposedNovikovPoisson solvableDisjointDot (LinearMap.mul ℂ SolvableDisjointNovikov) ∧
      ¬ IsTrivialTransposedNovikovPoisson solvableDisjointDot
        (LinearMap.mul ℂ SolvableDisjointNovikov) := by
  refine ⟨?_, ?_⟩
  · rw [isTransposedNovikovPoisson_iff]
    refine ⟨?_, isLeftNovikovBilin_mul, ?_, ?_⟩
    · rw [isCommAssocBilin_iff]
      refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
      · apply LinearMap.BilinAlg.ext; ext i
        fin_cases i <;> simp [solvableDisjointDot_apply_val]; ring
      · apply LinearMap.BilinAlg.ext; ext i
        fin_cases i <;> simp [solvableDisjointDot_apply_val]; ring
    · intro x y z
      apply LinearMap.BilinAlg.ext; ext i
      fin_cases i <;>
        simp [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply, solvableDisjointDot_apply_val]
    · intro x y z
      apply LinearMap.BilinAlg.ext; ext i
      fin_cases i <;>
        simp [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply, solvableDisjointDot_apply_val]
  · rw [isTrivialTransposedNovikovPoisson_iff]
    push Not
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hv := congrArg (fun w : SolvableDisjointNovikov ↦ w.val 0)
        (LinearMap.congr_fun
          (LinearMap.congr_fun h0 (LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 0 1)))
          (LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 0 1)))
      simp [solvableDisjointDot_apply_val] at hv
    · have hv := congrArg (fun w : SolvableDisjointNovikov ↦ w.val 1)
        (LinearMap.congr_fun
          (LinearMap.congr_fun h0 (LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 2 1)))
          (LinearMap.toBilinAlg solvableDisjointCirc (Pi.single 1 1)))
      simp [LinearMap.BilinAlg.mul_val, solvableDisjointCirc_apply] at hv

end SolvableDisjointExample

/-! ### 3. 3-dimensional non-solvable Novikov algebra with `A ∘ A ≠ A` and `Ann_A(A) ≠ 0` -/

section NonSolvableIdempotentExample

/-- Bilinear multiplication `e₁ ∘ e₁ = e₂`, `e₃ ∘ e₃ = e₃` on `ℂ³`. -/
noncomputable def nonSolvableIdempotentCirc :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ (x 0 * y 0) • Pi.single 1 1 + (x 2 * y 2) • Pi.single 2 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem nonSolvableIdempotentCirc_apply (x y : Fin 3 → ℂ) :
    nonSolvableIdempotentCirc x y = (x 0 * y 0) • Pi.single 1 1 + (x 2 * y 2) • Pi.single 2 1 :=
  by rfl

/-- `nonSolvableIdempotentCirc` is a left Novikov multiplication. -/
theorem nonSolvableIdempotentCirc_isLeftNovikovBilin :
    IsLeftNovikovBilin nonSolvableIdempotentCirc := by
  refine isLeftNovikovBilin_of_mul_coords (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · ext i; fin_cases i <;> simp [nonSolvableIdempotentCirc_apply]; ring
  · ext i; fin_cases i <;> simp [nonSolvableIdempotentCirc_apply]; ring

/-- The 3-dimensional non-solvable left Novikov algebra `e₁ ∘ e₁ = e₂`, `e₃ ∘ e₃ = e₃`. -/
abbrev NonSolvableIdempotentNovikov : Type := LinearMap.BilinAlg nonSolvableIdempotentCirc

noncomputable instance instLeftNovikovRingNonSolvableIdempotent :
    LeftNovikovRing NonSolvableIdempotentNovikov :=
  nonSolvableIdempotentCirc_isLeftNovikovBilin.leftNovikovRing

noncomputable instance instLeftNovikovAlgebraNonSolvableIdempotent :
    LeftNovikovAlgebra ℂ NonSolvableIdempotentNovikov :=
  nonSolvableIdempotentCirc_isLeftNovikovBilin.leftNovikovAlgebra

/-- Commutative associative product `e₁ · e₁ = e₂` on `NonSolvableIdempotentNovikov`. -/
noncomputable def nonSolvableIdempotentDot :
    NonSolvableIdempotentNovikov →ₗ[ℂ] NonSolvableIdempotentNovikov →ₗ[ℂ]
      NonSolvableIdempotentNovikov :=
  LinearMap.mk₂ ℂ (fun x y ↦ LinearMap.toBilinAlg nonSolvableIdempotentCirc
      ((x.val 0 * y.val 0) • Pi.single 1 1))
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)

theorem nonSolvableIdempotentDot_apply_val (x y : NonSolvableIdempotentNovikov) :
    (nonSolvableIdempotentDot x y).val = (x.val 0 * y.val 0) • Pi.single 1 1 := by rfl

private lemma nonSolvableIdempotent_e3_idem :
    NonAssocAlgebra.IsNonzeroIdempotent
      (LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 2 1)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := congrArg (fun v : NonSolvableIdempotentNovikov ↦ v.val 2) h
    simp at this
  · apply LinearMap.BilinAlg.ext
    ext i
    fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, nonSolvableIdempotentCirc_apply]

/-- `NonSolvableIdempotentNovikov` is not solvable (since `e₃` is a nonzero idempotent). -/
theorem nonSolvableIdempotent_not_isSolvable :
    ¬ NonAssocAlgebra.IsSolvable ℂ NonSolvableIdempotentNovikov :=
  NonAssocAlgebra.not_isSolvable_of_isNonzeroIdempotent nonSolvableIdempotent_e3_idem

/-- `NonSolvableIdempotentNovikov` is not right nilpotent (since `e₃` lies in every right power). -/
theorem nonSolvableIdempotent_not_isRightNilpotent :
    ¬ NonAssocAlgebra.IsRightNilpotent ℂ NonSolvableIdempotentNovikov := by
  have hmem : ∀ k : ℕ, 1 ≤ k →
      LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 2 1) ∈
        NonAssocAlgebra.rightPower ℂ NonSolvableIdempotentNovikov k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction m with
    | zero =>
      rw [Nat.zero_add, NonAssocAlgebra.rightPower_one]
      exact Submodule.mem_top
    | succ m ih =>
      rw [NonAssocAlgebra.rightPower_succ ℂ NonSolvableIdempotentNovikov (by omega)]
      rw [← nonSolvableIdempotent_e3_idem.2]
      exact NonAssocAlgebra.mul_mem_mulSubmodule ih Submodule.mem_top
  rintro ⟨k, hk1, hbot⟩
  have h0 : LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 2 1) ∈
      (⊥ : Submodule ℂ NonSolvableIdempotentNovikov) := hbot ▸ hmem k hk1
  rw [Submodule.mem_bot] at h0
  exact nonSolvableIdempotent_e3_idem.1 h0

/-- The annihilator of `NonSolvableIdempotentNovikov` is `span ℂ {e₂}`. -/
theorem nonSolvableIdempotent_annihilator :
    NonAssocAlgebra.annihilator ℂ NonSolvableIdempotentNovikov =
      Submodule.span ℂ {LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 1 1)} := by
  ext x
  rw [NonAssocAlgebra.mem_annihilator_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h0 : x.val 0 = 0 := by
      simpa [LinearMap.BilinAlg.mul_val, nonSolvableIdempotentCirc_apply] using
        congrArg (fun v : NonSolvableIdempotentNovikov ↦ v.val 1)
          (hx (LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 0 1))).1
    have h2 : x.val 2 = 0 := by
      simpa [LinearMap.BilinAlg.mul_val, nonSolvableIdempotentCirc_apply] using
        congrArg (fun v : NonSolvableIdempotentNovikov ↦ v.val 2)
          (hx (LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 2 1))).1
    refine ⟨x.val 1, ?_⟩
    apply LinearMap.BilinAlg.ext
    ext i
    fin_cases i <;> simp [h0, h2]
  · rintro ⟨c, rfl⟩ y
    constructor <;>
      (apply LinearMap.BilinAlg.ext; ext i;
        fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, nonSolvableIdempotentCirc_apply])

/-- The square submodule of `NonSolvableIdempotentNovikov` is `span ℂ {e₂, e₃}`. -/
theorem nonSolvableIdempotent_squareSubmodule :
    NonAssocAlgebra.squareSubmodule ℂ NonSolvableIdempotentNovikov =
      Submodule.span ℂ {LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 1 1),
        LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 2 1)} := by
  apply le_antisymm
  · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _
    have hmul : x * y = (x.val 0 * y.val 0) •
        LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 1 1) +
        (x.val 2 * y.val 2) • LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 2 1) := by
      apply LinearMap.BilinAlg.ext
      simp [LinearMap.BilinAlg.mul_val, nonSolvableIdempotentCirc_apply]
    rw [hmul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · have h1 : LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 0 1) *
          LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 0 1) =
          LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 1 1) := by
        apply LinearMap.BilinAlg.ext; ext i
        fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, nonSolvableIdempotentCirc_apply]
      rw [← h1]
      exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
    · rw [← nonSolvableIdempotent_e3_idem.2]
      exact NonAssocAlgebra.mul_mem_squareSubmodule _ _

/-- `nonSolvableIdempotentDot` defines a nontrivial transposed Novikov-Poisson structure on
`NonSolvableIdempotentNovikov`. -/
theorem nonSolvableIdempotent_isTransposedNovikovPoisson :
    IsTransposedNovikovPoisson nonSolvableIdempotentDot
        (LinearMap.mul ℂ NonSolvableIdempotentNovikov) ∧
      ¬ IsTrivialTransposedNovikovPoisson nonSolvableIdempotentDot
        (LinearMap.mul ℂ NonSolvableIdempotentNovikov) := by
  refine ⟨?_, ?_⟩
  · rw [isTransposedNovikovPoisson_iff]
    refine ⟨?_, isLeftNovikovBilin_mul, ?_, ?_⟩
    · rw [isCommAssocBilin_iff]
      refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
      · apply LinearMap.BilinAlg.ext; ext i
        fin_cases i <;> simp [nonSolvableIdempotentDot_apply_val]
      · apply LinearMap.BilinAlg.ext; ext i
        fin_cases i <;> simp [nonSolvableIdempotentDot_apply_val]; ring
    · intro x y z
      apply LinearMap.BilinAlg.ext; ext i
      fin_cases i <;>
        simp [LinearMap.BilinAlg.mul_val, nonSolvableIdempotentCirc_apply,
          nonSolvableIdempotentDot_apply_val]
    · intro x y z
      apply LinearMap.BilinAlg.ext; ext i
      fin_cases i <;>
        simp [LinearMap.BilinAlg.mul_val, nonSolvableIdempotentCirc_apply,
          nonSolvableIdempotentDot_apply_val]
  · rw [isTrivialTransposedNovikovPoisson_iff]
    push Not
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hv := congrArg (fun w : NonSolvableIdempotentNovikov ↦ w.val 1)
        (LinearMap.congr_fun
          (LinearMap.congr_fun h0 (LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 0 1)))
          (LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 0 1)))
      simp [nonSolvableIdempotentDot_apply_val] at hv
    · have hv := congrArg (fun w : NonSolvableIdempotentNovikov ↦ w.val 2)
        (LinearMap.congr_fun
          (LinearMap.congr_fun h0 (LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 2 1)))
          (LinearMap.toBilinAlg nonSolvableIdempotentCirc (Pi.single 2 1)))
      simp [LinearMap.BilinAlg.mul_val, nonSolvableIdempotentCirc_apply] at hv

end NonSolvableIdempotentExample

/-! ### 4. Classification of `HalfWeightTransitiveNovikov` and genuine rigid 3D witness -/

section HalfWeightAndRigidExamples

/-- Bilinear multiplication `e₂ ∘ e₂ = e₁`, `e₃ ∘ e₁ = e₁`, `e₃ ∘ e₂ = (1/2) e₂` on `ℂ³`. -/
noncomputable def halfWeightCirc : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ (x 1 * y 1 + x 2 * y 0) • Pi.single 0 1 + ((2⁻¹ : ℂ) * x 2 * y 1) • Pi.single 1 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem halfWeightCirc_apply (x y : Fin 3 → ℂ) :
    halfWeightCirc x y =
      (x 1 * y 1 + x 2 * y 0) • Pi.single 0 1 + ((2⁻¹ : ℂ) * x 2 * y 1) • Pi.single 1 1 :=
  by rfl

/-- `halfWeightCirc` is a left Novikov multiplication. -/
theorem halfWeightCirc_isLeftNovikovBilin : IsLeftNovikovBilin halfWeightCirc := by
  refine isLeftNovikovBilin_of_mul_coords (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · ext i; fin_cases i <;> simp [halfWeightCirc_apply] <;> ring
  · ext i; fin_cases i <;> simp [halfWeightCirc_apply]; ring

/-- The 3-dimensional transitive Novikov algebra `e₂ ∘ e₂ = e₁`, `e₃ ∘ e₁ = e₁`,
`e₃ ∘ e₂ = (1/2) e₂`. -/
abbrev HalfWeightTransitiveNovikov : Type := LinearMap.BilinAlg halfWeightCirc

noncomputable instance instLeftNovikovRingHalfWeight :
    LeftNovikovRing HalfWeightTransitiveNovikov :=
  halfWeightCirc_isLeftNovikovBilin.leftNovikovRing

noncomputable instance instLeftNovikovAlgebraHalfWeight :
    LeftNovikovAlgebra ℂ HalfWeightTransitiveNovikov :=
  halfWeightCirc_isLeftNovikovBilin.leftNovikovAlgebra

/-- Family of commutative associative products `e₂ · e₂ = c e₁` on
`HalfWeightTransitiveNovikov`. -/
noncomputable def halfWeightDot (c : ℂ) :
    HalfWeightTransitiveNovikov →ₗ[ℂ] HalfWeightTransitiveNovikov →ₗ[ℂ]
      HalfWeightTransitiveNovikov :=
  LinearMap.mk₂ ℂ (fun x y ↦ LinearMap.toBilinAlg halfWeightCirc
      ((c * x.val 1 * y.val 1) • Pi.single 0 1))
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by apply LinearMap.BilinAlg.ext; ext i; fin_cases i <;> simp; ring)

theorem halfWeightDot_apply_val (c : ℂ) (x y : HalfWeightTransitiveNovikov) :
    (halfWeightDot c x y).val = (c * x.val 1 * y.val 1) • Pi.single 0 1 := by rfl

/-- `HalfWeightTransitiveNovikov` is right nilpotent (right power `4` vanishes). -/
theorem halfWeight_isRightNilpotent :
    NonAssocAlgebra.IsRightNilpotent ℂ HalfWeightTransitiveNovikov := by
  refine ⟨4, by omega, ?_⟩
  rw [NonAssocAlgebra.rightPower_succ ℂ HalfWeightTransitiveNovikov (by omega),
    NonAssocAlgebra.rightPower_succ ℂ HalfWeightTransitiveNovikov (by omega),
    NonAssocAlgebra.rightPower_succ ℂ HalfWeightTransitiveNovikov (by omega),
    NonAssocAlgebra.rightPower_one, ← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro p hp w _
  rw [NonAssocAlgebra.mulSubmodule_def] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨q, hq, z, _, rfl⟩
    rw [NonAssocAlgebra.mulSubmodule_def] at hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨x, _, y, _, rfl⟩
      rw [Submodule.mem_bot]
      apply LinearMap.BilinAlg.ext; ext i
      fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply]
    · rw [zero_mul, zero_mul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [add_mul, add_mul]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

/-- `HalfWeightTransitiveNovikov` is solvable (`A^{(3)} = ⊥`). -/
theorem halfWeight_isSolvable :
    NonAssocAlgebra.IsSolvable ℂ HalfWeightTransitiveNovikov := by
  have h1 : ∀ a ∈ NonAssocAlgebra.derivedSeries ℂ HalfWeightTransitiveNovikov 1, a.val 2 = 0 := by
    intro a ha
    rw [NonAssocAlgebra.derivedSeries_one, NonAssocAlgebra.squareSubmodule_def,
      NonAssocAlgebra.mulSubmodule_def] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, _, y, _, rfl⟩
      simp [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply]
    · rfl
    · intro u v _ _ hu hv; simp [hu, hv]
    · intro r u _ hu; simp [hu]
  have h2 : ∀ a ∈ NonAssocAlgebra.derivedSeries ℂ HalfWeightTransitiveNovikov 2,
      a.val 1 = 0 ∧ a.val 2 = 0 := by
    intro a ha
    rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.mulSubmodule_def] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, y, _, rfl⟩
      simp [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply, h1 x hx]
    · exact ⟨rfl, rfl⟩
    · intro u v _ _ hu hv; simp [hu.1, hu.2, hv.1, hv.2]
    · intro r u _ hu; simp [hu.1, hu.2]
  refine ⟨3, ?_⟩
  rw [NonAssocAlgebra.derivedSeries_succ, ← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro x hx y hy
  rw [Submodule.mem_bot]
  have hx' := h2 x hx
  have hy' := h2 y hy
  apply LinearMap.BilinAlg.ext; ext i
  fin_cases i <;>
    simp [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply, hx'.1, hx'.2, hy'.1]

/-- `HalfWeightTransitiveNovikov` has trivial total annihilator `Ann_A(A) = ⊥`. -/
theorem halfWeight_annihilator :
    NonAssocAlgebra.annihilator ℂ HalfWeightTransitiveNovikov = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [NonAssocAlgebra.mem_annihilator_iff] at hx
  rw [Submodule.mem_bot]
  have h2 : x.val 2 = 0 := by
    simpa [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply] using
      congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 0)
        (hx (LinearMap.toBilinAlg halfWeightCirc (Pi.single 0 1))).1
  have h0 : x.val 0 = 0 := by
    simpa [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply] using
      congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 0)
        (hx (LinearMap.toBilinAlg halfWeightCirc (Pi.single 2 1))).2
  have h1 : x.val 1 = 0 := by
    simpa [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply] using
      congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 1)
        (hx (LinearMap.toBilinAlg halfWeightCirc (Pi.single 2 1))).2
  apply LinearMap.BilinAlg.ext; ext i
  fin_cases i <;> simp [h0, h1, h2]

private lemma halfWeight_halfDeriv_coords {φ : HalfWeightTransitiveNovikov →ₗ[ℂ]
    HalfWeightTransitiveNovikov} (hφ : IsHalfDerivation φ) :
    ∃ α β : ℂ,
      φ (LinearMap.toBilinAlg halfWeightCirc (Pi.single 0 1)) =
        α • LinearMap.toBilinAlg halfWeightCirc (Pi.single 0 1) ∧
      φ (LinearMap.toBilinAlg halfWeightCirc (Pi.single 1 1)) =
        β • LinearMap.toBilinAlg halfWeightCirc (Pi.single 0 1) +
          α • LinearMap.toBilinAlg halfWeightCirc (Pi.single 1 1) ∧
      φ (LinearMap.toBilinAlg halfWeightCirc (Pi.single 2 1)) =
        α • LinearMap.toBilinAlg halfWeightCirc (Pi.single 2 1) := by
  let b0 := LinearMap.toBilinAlg halfWeightCirc (Pi.single 0 1)
  let b1 := LinearMap.toBilinAlg halfWeightCirc (Pi.single 1 1)
  let b2 := LinearMap.toBilinAlg halfWeightCirc (Pi.single 2 1)
  have hb11 : b1 * b1 = b0 := by
    apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b0, b1, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply]
  have hb20 : b2 * b0 = b0 := by
    apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b0, b2, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply]
  have hb21 : b2 * b1 = (2⁻¹ : ℂ) • b1 := by
    apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b1, b2, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply]
  have hb22 : b2 * b2 = 0 := by
    apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b2, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply]
  have h := isHalfDerivation_iff.mp hφ
  have e11 := h b1 b1; rw [hb11] at e11
  have e20 := h b2 b0; rw [hb20] at e20
  have e21 := h b2 b1; rw [hb21, map_smul] at e21
  have e22 := h b2 b2; rw [hb22, map_zero, smul_zero] at e22
  have hu02 : (φ b0).val 2 = 0 := by
    simpa [b0, b2, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply, two_nsmul] using
      congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 2) e20
  have hu12 : (φ b1).val 2 = 0 := by
    simpa [b1, b2, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply, two_nsmul] using
      congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 2) e21
  have hu01 : (φ b0).val 1 = 0 := by
    have h20_1 : (φ b0).val 1 + (φ b0).val 1 = (2⁻¹ : ℂ) * (φ b0).val 1 := by
      simpa [b0, b2, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply, two_nsmul, hu02] using
        congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 1) e20
    have hmul : ((3 : ℂ) * (2⁻¹ : ℂ)) * (φ b0).val 1 = 0 := by
      have hsub := sub_eq_zero.mpr h20_1
      ring_nf at hsub ⊢
      exact hsub
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hu21 : (φ b2).val 1 = 0 := by
    simpa [b2, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply] using
      (congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 1) e22).symm
  have hu20 : (φ b2).val 0 = 0 := by
    simpa [b2, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply] using
      (congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 0) e22).symm
  have hu00 : (φ b0).val 0 = (φ b2).val 2 := by
    have h20_0 : (φ b0).val 0 + (φ b0).val 0 = (φ b2).val 2 + (φ b0).val 0 := by
      simpa [b0, b2, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply, two_nsmul, hu01, hu02] using
        congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 0) e20
    exact add_right_cancel h20_0
  have hu11 : (φ b1).val 1 = (φ b2).val 2 := by
    have h11_0 : (φ b0).val 0 + (φ b0).val 0 = (φ b1).val 1 + (φ b1).val 1 := by
      simpa [b0, b1, LinearMap.BilinAlg.mul_val, halfWeightCirc_apply, two_nsmul, hu12] using
        congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 0) e11
    have hmul : (2 : ℂ) * ((φ b0).val 0 - (φ b1).val 1) = 0 := by
      have hsub := sub_eq_zero.mpr h11_0
      ring_nf at hsub ⊢
      exact hsub
    have heq : (φ b0).val 0 = (φ b1).val 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left two_ne_zero)
    rw [← heq, hu00]
  refine ⟨(φ b2).val 2, (φ b1).val 0, ?_, ?_, ?_⟩
  · apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b0, hu00, hu01, hu02]
  · apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b1, hu11, hu12]
  · apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b2, hu20, hu21]

/-- Complete classification of transposed Novikov-Poisson structures on
`HalfWeightTransitiveNovikov`: `dot` forms a transposed Novikov-Poisson algebra if and only if
`dot = halfWeightDot c` (`e₂ · e₂ = c e₁`) for some `c : ℂ`. -/
theorem isTransposedNovikovPoisson_halfWeight_iff
    (dot : HalfWeightTransitiveNovikov →ₗ[ℂ] HalfWeightTransitiveNovikov →ₗ[ℂ]
      HalfWeightTransitiveNovikov) :
    IsTransposedNovikovPoisson dot (LinearMap.mul ℂ HalfWeightTransitiveNovikov) ↔
      ∃ c : ℂ, dot = halfWeightDot c := by
  set b0 := LinearMap.toBilinAlg halfWeightCirc (Pi.single 0 1)
  set b1 := LinearMap.toBilinAlg halfWeightCirc (Pi.single 1 1)
  set b2 := LinearMap.toBilinAlg halfWeightCirc (Pi.single 2 1)
  constructor
  · intro h
    have hd : ∀ z : HalfWeightTransitiveNovikov, IsHalfDerivation (dot z) := fun z ↦ by
      rw [isHalfDerivation_iff]
      intro x y
      simpa using h.two_nsmul_dot_circ x y z
    obtain ⟨α0, β0, h0_0, h0_1, h0_2⟩ := halfWeight_halfDeriv_coords (hd b0)
    obtain ⟨α1, β1, h1_0, h1_1, h1_2⟩ := halfWeight_halfDeriv_coords (hd b1)
    obtain ⟨α2, β2, h2_0, h2_1, h2_2⟩ := halfWeight_halfDeriv_coords (hd b2)
    have hc02 : dot b0 b2 = dot b2 b0 := h.commAssoc.comm b0 b2
    have hα0 : α0 = 0 := by
      have := congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 2) hc02
      rw [h0_2, h2_0] at this
      simpa [b0, b2] using this
    have hα2 : α2 = 0 := by
      have := congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 0) hc02
      rw [h0_2, h2_0] at this
      simpa [b0, b2] using this.symm
    have hc12 : dot b1 b2 = dot b2 b1 := h.commAssoc.comm b1 b2
    have hα1 : α1 = 0 := by
      have := congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 2) hc12
      rw [h1_2, h2_1] at this
      simpa [b0, b1, b2] using this
    have hβ2 : β2 = 0 := by
      have := congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 0) hc12
      rw [h1_2, h2_1, hα1, hα2] at this
      simpa [b0, b1, b2] using this.symm
    have hc01 : dot b0 b1 = dot b1 b0 := h.commAssoc.comm b0 b1
    have hβ0 : β0 = 0 := by
      have := congrArg (fun v : HalfWeightTransitiveNovikov ↦ v.val 0) hc01
      rw [h0_1, h1_0, hα0, hα1] at this
      simpa [b0, b1] using this
    refine ⟨β1, bilin_eq_of_basis3 fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      · apply LinearMap.BilinAlg.ext; ext k
        fin_cases k <;>
          simp [b0, b1, b2, h0_0, h0_1, h0_2, h1_0, h1_1, h1_2, h2_0, h2_1, h2_2,
            hα0, hα1, hα2, hβ0, hβ2, halfWeightDot_apply_val]
  · rintro ⟨c, rfl⟩
    rw [isTransposedNovikovPoisson_iff]
    refine ⟨?_, isLeftNovikovBilin_mul, ?_, ?_⟩
    · rw [isCommAssocBilin_iff]
      refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
      · apply LinearMap.BilinAlg.ext; ext i
        fin_cases i <;> simp [halfWeightDot_apply_val]
      · apply LinearMap.BilinAlg.ext; ext i
        fin_cases i <;> simp [halfWeightDot_apply_val]; ring
    · intro x y z
      apply LinearMap.BilinAlg.ext; ext i
      fin_cases i <;>
        simp [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply, halfWeightDot_apply_val]
    · intro x y z
      apply LinearMap.BilinAlg.ext; ext i
      fin_cases i <;>
        simp [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply, halfWeightDot_apply_val,
          two_nsmul]
      ring

/-- Disproof of the source paper's triviality claim for `HalfWeightTransitiveNovikov` (L1500):
`halfWeightDot 1` (`e₂ · e₂ = e₁`) is a nontrivial transposed Novikov-Poisson structure. -/
theorem halfWeightDot_one_nontrivial :
    IsTransposedNovikovPoisson (halfWeightDot 1)
        (LinearMap.mul ℂ HalfWeightTransitiveNovikov) ∧
      ¬ IsTrivialTransposedNovikovPoisson (halfWeightDot 1)
        (LinearMap.mul ℂ HalfWeightTransitiveNovikov) := by
  refine ⟨(isTransposedNovikovPoisson_halfWeight_iff _).mpr ⟨1, rfl⟩, ?_⟩
  rw [isTrivialTransposedNovikovPoisson_iff]
  push Not
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hv := congrArg (fun w : HalfWeightTransitiveNovikov ↦ w.val 0)
      (LinearMap.congr_fun
        (LinearMap.congr_fun h0 (LinearMap.toBilinAlg halfWeightCirc (Pi.single 1 1)))
        (LinearMap.toBilinAlg halfWeightCirc (Pi.single 1 1)))
    simp [halfWeightDot_apply_val] at hv
  · have hv := congrArg (fun w : HalfWeightTransitiveNovikov ↦ w.val 0)
      (LinearMap.congr_fun
        (LinearMap.congr_fun h0 (LinearMap.toBilinAlg halfWeightCirc (Pi.single 1 1)))
        (LinearMap.toBilinAlg halfWeightCirc (Pi.single 1 1)))
    simp [LinearMap.BilinAlg.mul_val, halfWeightCirc_apply] at hv

/-- Genuine rigid 3-dimensional transitive Novikov multiplication `e₃ ∘ e₁ = -e₁`,
`e₃ ∘ e₂ = -e₂` on `ℂ³`. -/
noncomputable def rigidTransitiveCirc : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ (-x 2 * y 0) • Pi.single 0 1 + (-x 2 * y 1) • Pi.single 1 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem rigidTransitiveCirc_apply (x y : Fin 3 → ℂ) :
    rigidTransitiveCirc x y = (-x 2 * y 0) • Pi.single 0 1 + (-x 2 * y 1) • Pi.single 1 1 :=
  by rfl

/-- `rigidTransitiveCirc` is a left Novikov multiplication. -/
theorem rigidTransitiveCirc_isLeftNovikovBilin : IsLeftNovikovBilin rigidTransitiveCirc := by
  refine isLeftNovikovBilin_of_mul_coords (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · ext i; fin_cases i <;> simp [rigidTransitiveCirc_apply] <;> ring
  · ext i; fin_cases i <;> simp [rigidTransitiveCirc_apply]

/-- The genuine 3-dimensional solvable `Ann_A(A) = 0` Novikov algebra `e₃ ∘ e₁ = -e₁`,
`e₃ ∘ e₂ = -e₂` admitting only trivial transposed Novikov-Poisson structures. -/
abbrev RigidTransitiveNovikov : Type := LinearMap.BilinAlg rigidTransitiveCirc

noncomputable instance instLeftNovikovRingRigidTransitive :
    LeftNovikovRing RigidTransitiveNovikov :=
  rigidTransitiveCirc_isLeftNovikovBilin.leftNovikovRing

noncomputable instance instLeftNovikovAlgebraRigidTransitive :
    LeftNovikovAlgebra ℂ RigidTransitiveNovikov :=
  rigidTransitiveCirc_isLeftNovikovBilin.leftNovikovAlgebra

/-- `RigidTransitiveNovikov` is right nilpotent (`A_L^3 = ⊥`). -/
theorem rigidTransitive_isRightNilpotent :
    NonAssocAlgebra.IsRightNilpotent ℂ RigidTransitiveNovikov := by
  refine ⟨3, by omega, rightPower_three_eq_bot_of_mul_mul_eq_zero fun x y z ↦ ?_⟩
  apply LinearMap.BilinAlg.ext; ext i
  fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply]

/-- `RigidTransitiveNovikov` is solvable (`A^{(2)} = ⊥`). -/
theorem rigidTransitive_isSolvable :
    NonAssocAlgebra.IsSolvable ℂ RigidTransitiveNovikov := by
  refine ⟨2, derivedSeries_two_eq_bot_of_square_mul_zero fun x y u v ↦ ?_⟩
  apply LinearMap.BilinAlg.ext; ext i
  fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply]

/-- `RigidTransitiveNovikov` has zero total annihilator `Ann_A(A) = ⊥`. -/
theorem rigidTransitive_annihilator :
    NonAssocAlgebra.annihilator ℂ RigidTransitiveNovikov = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [NonAssocAlgebra.mem_annihilator_iff] at hx
  rw [Submodule.mem_bot]
  have h2 : x.val 2 = 0 := by
    simpa [LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply] using
      congrArg (fun v : RigidTransitiveNovikov ↦ v.val 0)
        (hx (LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single 0 1))).1
  have h0 : x.val 0 = 0 := by
    simpa [LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply] using
      congrArg (fun v : RigidTransitiveNovikov ↦ v.val 0)
        (hx (LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single 2 1))).2
  have h1 : x.val 1 = 0 := by
    simpa [LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply] using
      congrArg (fun v : RigidTransitiveNovikov ↦ v.val 1)
        (hx (LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single 2 1))).2
  apply LinearMap.BilinAlg.ext; ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- Every $\frac{1}{2}$-derivation of `RigidTransitiveNovikov` is scalar (trivial). -/
theorem rigidTransitive_halfDerivation_trivial
    {φ : RigidTransitiveNovikov →ₗ[ℂ] RigidTransitiveNovikov} (hφ : IsHalfDerivation φ) :
    IsTrivialHalfDerivation φ := by
  let b0 := LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single 0 1)
  let b1 := LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single 1 1)
  let b2 := LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single 2 1)
  have hb00 : b0 * b0 = 0 := by
    apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b0, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply]
  have hb11 : b1 * b1 = 0 := by
    apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b1, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply]
  have hb20 : b2 * b0 = -b0 := by
    apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b0, b2, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply]
  have hb21 : b2 * b1 = -b1 := by
    apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b1, b2, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply]
  have hb22 : b2 * b2 = 0 := by
    apply LinearMap.BilinAlg.ext; ext i
    fin_cases i <;> simp [b2, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply]
  have h := isHalfDerivation_iff.mp hφ
  have e00 := h b0 b0; rw [hb00, map_zero, smul_zero] at e00
  have e11 := h b1 b1; rw [hb11, map_zero, smul_zero] at e11
  have e20 := h b2 b0; rw [hb20, map_neg] at e20
  have e21 := h b2 b1; rw [hb21, map_neg] at e21
  have e22 := h b2 b2; rw [hb22, map_zero, smul_zero] at e22
  have hc0 : (φ b0).val 2 = 0 := by
    simpa [b0, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply] using
      congrArg (fun v : RigidTransitiveNovikov ↦ v.val 0) e00
  have hc1 : (φ b1).val 2 = 0 := by
    simpa [b1, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply] using
      congrArg (fun v : RigidTransitiveNovikov ↦ v.val 1) e11
  have hb0 : (φ b0).val 1 = 0 := by
    have h20_1 : -((φ b0).val 1 + (φ b0).val 1) = -((φ b0).val 1) := by
      simpa [b0, b2, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply, two_nsmul] using
        congrArg (fun v : RigidTransitiveNovikov ↦ v.val 1) e20
    have hsub := sub_eq_zero.mpr h20_1
    have hneg : -((φ b0).val 1) = 0 := by ring_nf at hsub ⊢; exact hsub
    exact neg_eq_zero.mp hneg
  have ha1 : (φ b1).val 0 = 0 := by
    have h21_0 : -((φ b1).val 0 + (φ b1).val 0) = -((φ b1).val 0) := by
      simpa [b1, b2, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply, two_nsmul] using
        congrArg (fun v : RigidTransitiveNovikov ↦ v.val 0) e21
    have hsub := sub_eq_zero.mpr h21_0
    have hneg : -((φ b1).val 0) = 0 := by ring_nf at hsub ⊢; exact hsub
    exact neg_eq_zero.mp hneg
  have ha0 : (φ b0).val 0 = (φ b2).val 2 := by
    have h20_0 : -((φ b0).val 0 + (φ b0).val 0) = -((φ b2).val 2) + -((φ b0).val 0) := by
      simpa [b0, b2, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply, two_nsmul] using
        congrArg (fun v : RigidTransitiveNovikov ↦ v.val 0) e20
    have hsub := sub_eq_zero.mpr h20_0
    have hneg : -((φ b0).val 0 - (φ b2).val 2) = 0 := by ring_nf at hsub ⊢; exact hsub
    exact sub_eq_zero.mp (neg_eq_zero.mp hneg)
  have hb1 : (φ b1).val 1 = (φ b2).val 2 := by
    have h21_1 : -((φ b1).val 1 + (φ b1).val 1) = -((φ b2).val 2) + -((φ b1).val 1) := by
      simpa [b1, b2, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply, two_nsmul] using
        congrArg (fun v : RigidTransitiveNovikov ↦ v.val 1) e21
    have hsub := sub_eq_zero.mpr h21_1
    have hneg : -((φ b1).val 1 - (φ b2).val 2) = 0 := by ring_nf at hsub ⊢; exact hsub
    exact sub_eq_zero.mp (neg_eq_zero.mp hneg)
  have ha2 : (φ b2).val 0 = 0 := by
    simpa [b2, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply] using
      congrArg (fun v : RigidTransitiveNovikov ↦ v.val 0) e22
  have hb2 : (φ b2).val 1 = 0 := by
    simpa [b2, LinearMap.BilinAlg.mul_val, rigidTransitiveCirc_apply] using
      congrArg (fun v : RigidTransitiveNovikov ↦ v.val 1) e22
  rw [isTrivialHalfDerivation_iff]
  refine ⟨(φ b2).val 2, LinearMap.ext fun x ↦ ?_⟩
  rw [bilinAlg_decomp3 x, map_add, map_add, map_smul, map_smul, map_smul]
  apply LinearMap.BilinAlg.ext; ext i
  fin_cases i <;>
    simp [b0, b1, b2, ha0, hb0, hc0, ha1, hb1, hc1, ha2, hb2] <;> ring

/-- Every transposed Novikov-Poisson structure on `RigidTransitiveNovikov` has `dot = 0`. -/
theorem rigidTransitive_dot_eq_zero
    {dot : RigidTransitiveNovikov →ₗ[ℂ] RigidTransitiveNovikov →ₗ[ℂ] RigidTransitiveNovikov}
    (h : IsTransposedNovikovPoisson dot (LinearMap.mul ℂ RigidTransitiveNovikov)) :
    dot = 0 := by
  have hd : ∀ z : RigidTransitiveNovikov, ∃ κ : ℂ, dot z = κ • LinearMap.id := fun z ↦ by
    have hz : IsHalfDerivation (dot z) := by
      rw [isHalfDerivation_iff]
      intro x y
      simpa using h.two_nsmul_dot_circ x y z
    exact isTrivialHalfDerivation_iff.mp (rigidTransitive_halfDerivation_trivial hz)
  refine bilin_eq_of_basis3 (d₂ := 0) fun i j ↦ ?_
  set bi := LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single i 1)
  have hk : ∃ k : Fin 3, k ≠ i := ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩
  obtain ⟨k, hki⟩ := hk
  set bk := LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single k 1)
  obtain ⟨κi, hκi⟩ := hd bi
  obtain ⟨κk, hκk⟩ := hd bk
  have hcomm : κi • bk = κk • bi := by
    have h1 : dot bi bk = κi • bk := by simpa using LinearMap.congr_fun hκi bk
    have h2 : dot bk bi = κk • bi := by simpa using LinearMap.congr_fun hκk bi
    rw [← h1, h.commAssoc.comm bi bk, h2]
  have hκi0 : κi = 0 := by
    have hcoord := congrArg (fun v : RigidTransitiveNovikov ↦ v.val k) hcomm
    have hik : (Pi.single i (1 : ℂ) : Fin 3 → ℂ) k = 0 := by
      fin_cases i <;> fin_cases k <;> simp_all
    simpa [bi, bk, hik] using hcoord
  have hij : dot bi (LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single j 1)) =
      κi • LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single j 1) := by
    simpa using LinearMap.congr_fun hκi (LinearMap.toBilinAlg rigidTransitiveCirc (Pi.single j 1))
  simp [bi, hij, hκi0]

end HalfWeightAndRigidExamples

/-! ### 5. 4-dimensional solvable Novikov witness for repaired `Ann_A(A ∘ A)` theorems -/

section FourDimWitness

/-- Bilinear multiplication `e₂ ∘ e₃ = e₁`, `e₁ ∘ e₃ = e₀`, `e₃ ∘ e₁ = -e₀` on `ℂ⁴`
(`w = e₂`, `z = e₃`). -/
noncomputable def fourDimSquareAnnCirc : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ (x 1 * y 3 - x 3 * y 1) • Pi.single 0 1 + (x 2 * y 3) • Pi.single 1 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem fourDimSquareAnnCirc_apply (x y : Fin 4 → ℂ) :
    fourDimSquareAnnCirc x y =
      (x 1 * y 3 - x 3 * y 1) • Pi.single 0 1 + (x 2 * y 3) • Pi.single 1 1 := by rfl

/-- `fourDimSquareAnnCirc` is a left Novikov multiplication. -/
theorem fourDimSquareAnnCirc_isLeftNovikovBilin :
    IsLeftNovikovBilin fourDimSquareAnnCirc := by
  refine isLeftNovikovBilin_of_mul_coords (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · ext i; fin_cases i <;> simp [fourDimSquareAnnCirc_apply]; ring
  · ext i; fin_cases i <;> simp [fourDimSquareAnnCirc_apply]; ring

/-- The 4-dimensional solvable left Novikov algebra `w ∘ z = e₁`, `e₁ ∘ z = e₀`,
`z ∘ e₁ = -e₀`. -/
abbrev FourDimSquareAnnihilatorNovikov : Type := LinearMap.BilinAlg fourDimSquareAnnCirc

noncomputable instance instLeftNovikovRingFourDimSquareAnn :
    LeftNovikovRing FourDimSquareAnnihilatorNovikov :=
  fourDimSquareAnnCirc_isLeftNovikovBilin.leftNovikovRing

noncomputable instance instLeftNovikovAlgebraFourDimSquareAnn :
    LeftNovikovAlgebra ℂ FourDimSquareAnnihilatorNovikov :=
  fourDimSquareAnnCirc_isLeftNovikovBilin.leftNovikovAlgebra

/-- `FourDimSquareAnnihilatorNovikov` is solvable (`A^{(2)} = ⊥`). -/
theorem fourDimSquareAnnihilator_isSolvable :
    NonAssocAlgebra.IsSolvable ℂ FourDimSquareAnnihilatorNovikov := by
  refine ⟨2, derivedSeries_two_eq_bot_of_square_mul_zero fun x y u v ↦ ?_⟩
  apply LinearMap.BilinAlg.ext; ext i
  fin_cases i <;> simp [LinearMap.BilinAlg.mul_val, fourDimSquareAnnCirc_apply]

/-- Non-vacuity witness: `FourDimSquareAnnihilatorNovikov` is solvable, has `A ∘ A ≠ ⊥`, and its
element `w = e₂` belongs to `Ann_A(A ∘ A) \ Ann_L(A)` with `w ∘ e₃ ∉ Ann_A(A)`, jointly satisfying
the repaired hypotheses of the `Ann_A(A ∘ A)` $\frac{1}{2}$-derivation and transposed
Novikov-Poisson existence theorems. -/
theorem fourDimSquareAnnihilator_witness :
    NonAssocAlgebra.IsSolvable ℂ FourDimSquareAnnihilatorNovikov ∧
      NonAssocAlgebra.squareSubmodule ℂ FourDimSquareAnnihilatorNovikov ≠ ⊥ ∧
      (∃ w ∈ annihilatorSubmodule ℂ
          (NonAssocAlgebra.squareSubmodule ℂ FourDimSquareAnnihilatorNovikov :
            Set FourDimSquareAnnihilatorNovikov),
        w ∉ leftAnnihilatorSubmodule ℂ (Set.univ : Set FourDimSquareAnnihilatorNovikov) ∧
        ∃ x : FourDimSquareAnnihilatorNovikov,
          w * x ∉ NonAssocAlgebra.annihilator ℂ FourDimSquareAnnihilatorNovikov) := by
  set w := LinearMap.toBilinAlg fourDimSquareAnnCirc (Pi.single 2 1)
  set z := LinearMap.toBilinAlg fourDimSquareAnnCirc (Pi.single 3 1)
  have hsq_coords : ∀ s ∈ NonAssocAlgebra.squareSubmodule ℂ FourDimSquareAnnihilatorNovikov,
      s.val 2 = 0 ∧ s.val 3 = 0 := by
    intro s hs
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hs
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨x, _, y, _, rfl⟩
      simp [LinearMap.BilinAlg.mul_val, fourDimSquareAnnCirc_apply]
    · exact ⟨rfl, rfl⟩
    · intro u v _ _ hu hv; simp [hu.1, hu.2, hv.1, hv.2]
    · intro r u _ hu; simp [hu.1, hu.2]
  have hwz_ne : w * z ≠ 0 := by
    intro h0
    have := congrArg (fun v : FourDimSquareAnnihilatorNovikov ↦ v.val 1) h0
    simp [w, z, LinearMap.BilinAlg.mul_val, fourDimSquareAnnCirc_apply] at this
  have hsq_ne_bot : NonAssocAlgebra.squareSubmodule ℂ FourDimSquareAnnihilatorNovikov ≠ ⊥ := by
    intro hbot
    have hmem : w * z ∈ NonAssocAlgebra.squareSubmodule ℂ FourDimSquareAnnihilatorNovikov :=
      NonAssocAlgebra.mul_mem_squareSubmodule w z
    rw [hbot, Submodule.mem_bot] at hmem
    exact hwz_ne hmem
  refine ⟨fourDimSquareAnnihilator_isSolvable, hsq_ne_bot, w, ?_, ?_, z, ?_⟩
  · rw [mem_annihilatorSubmodule_iff]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hs' := hsq_coords s hs
      apply LinearMap.BilinAlg.ext; ext i
      fin_cases i <;>
        simp [w, LinearMap.BilinAlg.mul_val, fourDimSquareAnnCirc_apply, hs'.2]
    · have hs' := hsq_coords s hs
      apply LinearMap.BilinAlg.ext; ext i
      fin_cases i <;>
        simp [w, LinearMap.BilinAlg.mul_val, fourDimSquareAnnCirc_apply, hs'.2]
  · rw [mem_leftAnnihilatorSubmodule_iff]
    intro hall
    exact hwz_ne (hall z trivial)
  · rw [NonAssocAlgebra.mem_annihilator_iff]
    intro hann
    have hv := congrArg (fun v : FourDimSquareAnnihilatorNovikov ↦ v.val 0) (hann z).1
    simp [w, z, LinearMap.BilinAlg.mul_val, fourDimSquareAnnCirc_apply] at hv

end FourDimWitness

end Papers.arxiv_2602_12519
