module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Abdulaziz, Thomas Ammer, Christoph
   Madlener, "Formal Primal-Dual Algorithm Analysis", arXiv:2604.20807,
   https://arxiv.org/abs/2604.20807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Algebra.Order.Ring.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Linear-Programming Core for Primal-Dual Analysis

Matrix-level linear-programming weak duality and complementary slackness results underlying the
primal-dual analyses in *Formal Primal-Dual Algorithm Analysis* (`arXiv:2604.20807`, Sections 1–4):

* the canonical maximization/minimization pair `max {c ⬝ᵥ x | A *ᵥ x ≤ b, 0 ≤ x}` and
  `min {b ⬝ᵥ y | c ≤ Aᵀ *ᵥ y, 0 ≤ y}` (`main.tex:567-570`, `642-644`, `878`);
* approximate (`δ`-scaled) and exact complementary slackness (`main.tex:569-570`);
* the equality-constrained minimization/maximization pair `min {w ⬝ᵥ x | A *ᵥ x = b, 0 ≤ x}` and
  `max {b ⬝ᵥ y | Aᵀ *ᵥ y ≤ w}` used for min-weight perfect matching (`main.tex:775-779`);
* the finite-expectation randomized primal-dual lower bound (`main.tex:888-896`).

Upstream weak duality from `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming` is
reused directly.
-/

open Matrix

public section

namespace Papers.arxiv_2604_20807

private theorem transpose_mulVec_eq_vecMul {ι κ K : Type*} [Fintype ι] [CommSemiring K]
    (A : Matrix ι κ K) (y : ι → K) :
    Aᵀ *ᵥ y = y ᵥ* A := by
  ext j
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

private theorem transpose_mulVec_dotProduct {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring K] (A : Matrix ι κ K) (x : κ → K) (y : ι → K) :
    (Aᵀ *ᵥ y) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ y := by
  rw [transpose_mulVec_eq_vecMul, ← dotProduct_mulVec, dotProduct_comm]

section CanonicalMaxLP

variable {ι κ K : Type*} [Fintype ι] [Fintype κ]

/-- Primal feasibility for the canonical maximization LP `max {c ⬝ᵥ x | A *ᵥ x ≤ b, 0 ≤ x}`
(`main.tex:567`). -/
structure IsPrimalMaxFeasible [Semiring K] [LE K] (A : Matrix ι κ K) (b : ι → K)
    (x : κ → K) : Prop where
  /-- Inequality constraints `A *ᵥ x ≤ b`. -/
  mulVec_le : A *ᵥ x ≤ b
  /-- Nonnegativity `0 ≤ x`. -/
  nonneg : 0 ≤ x

/-- Dual feasibility for the canonical minimization dual `min {b ⬝ᵥ y | c ≤ Aᵀ *ᵥ y, 0 ≤ y}`
(`main.tex:567`). -/
structure IsDualMinFeasible [Semiring K] [LE K] (A : Matrix ι κ K) (c : κ → K)
    (y : ι → K) : Prop where
  /-- Dual covering constraints `c ≤ Aᵀ *ᵥ y`. -/
  le_transpose_mulVec : c ≤ Aᵀ *ᵥ y
  /-- Nonnegativity `0 ≤ y`. -/
  nonneg : 0 ≤ y

/-- Optimality of a feasible primal solution `x` for `max {c ⬝ᵥ x | A *ᵥ x ≤ b, 0 ≤ x}`. -/
structure IsPrimalMaxOptimal [Semiring K] [LE K] (A : Matrix ι κ K) (b : ι → K) (c : κ → K)
    (x : κ → K) : Prop where
  /-- Primal feasibility of `x`. -/
  feasible : IsPrimalMaxFeasible A b x
  /-- Objective maximality over all primal feasible vectors. -/
  le_obj : ∀ x', IsPrimalMaxFeasible A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x

/-- Optimality of a feasible dual solution `y` for `min {b ⬝ᵥ y | c ≤ Aᵀ *ᵥ y, 0 ≤ y}`. -/
structure IsDualMinOptimal [Semiring K] [LE K] (A : Matrix ι κ K) (b : ι → K) (c : κ → K)
    (y : ι → K) : Prop where
  /-- Dual feasibility of `y`. -/
  feasible : IsDualMinFeasible A c y
  /-- Objective minimality over all dual feasible vectors. -/
  obj_le : ∀ y', IsDualMinFeasible A c y' → b ⬝ᵥ y ≤ b ⬝ᵥ y'

/-- **Approximate complementary slackness identity (`main.tex:569`)**: if
`((1 - δ) • (A *ᵥ x) - b) ⬝ᵥ y = 0` and `(1 - δ) * ((Aᵀ *ᵥ y - c) ⬝ᵥ x) = 0`, then
`(1 - δ) * (c ⬝ᵥ x) = b ⬝ᵥ y`. -/
theorem approx_complementary_slackness_eq [CommRing K] {A : Matrix ι κ K} {b : ι → K} {c : κ → K}
    {x : κ → K} {y : ι → K} {δ : K}
    (hprimal : ((1 - δ) • (A *ᵥ x) - b) ⬝ᵥ y = 0)
    (hdual : (1 - δ) * ((Aᵀ *ᵥ y - c) ⬝ᵥ x) = 0) :
    (1 - δ) * (c ⬝ᵥ x) = b ⬝ᵥ y := by
  have h1 : (1 - δ) * ((A *ᵥ x) ⬝ᵥ y) = b ⬝ᵥ y := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero] at hprimal
    exact hprimal
  have h2 : (1 - δ) * ((Aᵀ *ᵥ y) ⬝ᵥ x) = (1 - δ) * (c ⬝ᵥ x) := by
    rw [sub_dotProduct, mul_sub, sub_eq_zero] at hdual
    exact hdual
  rw [← h2, transpose_mulVec_dotProduct, h1]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Weak duality (max-LP form, `main.tex:568`)**: for feasible primal `x` and dual `y`,
`c ⬝ᵥ x ≤ b ⬝ᵥ y`. Delegates to `Matrix.dotProduct_le_dotProduct_of_nonneg_of_mulVec_le`. -/
theorem weak_duality_max {A : Matrix ι κ K} {b : ι → K} {c : κ → K} {x : κ → K} {y : ι → K}
    (hx : IsPrimalMaxFeasible A b x) (hy : IsDualMinFeasible A c y) :
    c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  rw [dotProduct_comm b y]
  exact Matrix.dotProduct_le_dotProduct_of_nonneg_of_mulVec_le hx.nonneg hx.mulVec_le hy.nonneg
    (by simpa [transpose_mulVec_eq_vecMul] using hy.le_transpose_mulVec)

/-- **Approximate complementary slackness optimality (`main.tex:569-570`)**: if `(1 - δ) • x` is
primal feasible, `y` is dual feasible, and the `δ`-scaled complementary slackness equations hold,
then `(1 - δ) • x` and `y` are optimal solutions to the primal and dual LPs respectively. -/
theorem approx_complementary_slackness_optimality {A : Matrix ι κ K} {b : ι → K} {c : κ → K}
    {x : κ → K} {y : ι → K} {δ : K}
    (hx : IsPrimalMaxFeasible A b ((1 - δ) • x))
    (hy : IsDualMinFeasible A c y)
    (hprimal : ((1 - δ) • (A *ᵥ x) - b) ⬝ᵥ y = 0)
    (hdual : (1 - δ) * ((Aᵀ *ᵥ y - c) ⬝ᵥ x) = 0) :
    IsPrimalMaxOptimal A b c ((1 - δ) • x) ∧ IsDualMinOptimal A b c y := by
  have heq : c ⬝ᵥ ((1 - δ) • x) = b ⬝ᵥ y := by
    rw [dotProduct_smul, smul_eq_mul]
    exact approx_complementary_slackness_eq hprimal hdual
  refine ⟨⟨hx, fun x' hx' ↦ heq.symm ▸ weak_duality_max hx' hy⟩,
    ⟨hy, fun y' hy' ↦ heq ▸ weak_duality_max hx hy'⟩⟩

/-- **Exact complementary slackness optimality (`δ = 0`, `main.tex:569-570`)**: if `x` is primal
feasible, `y` is dual feasible, `(A *ᵥ x - b) ⬝ᵥ y = 0`, and `(Aᵀ *ᵥ y - c) ⬝ᵥ x = 0`, then both
`x` and `y` are optimal and have equal objective values. -/
theorem complementary_slackness_optimality_max {A : Matrix ι κ K} {b : ι → K} {c : κ → K}
    {x : κ → K} {y : ι → K}
    (hx : IsPrimalMaxFeasible A b x) (hy : IsDualMinFeasible A c y)
    (hprimal : (A *ᵥ x - b) ⬝ᵥ y = 0) (hdual : (Aᵀ *ᵥ y - c) ⬝ᵥ x = 0) :
    IsPrimalMaxOptimal A b c x ∧ IsDualMinOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  have hx0 : IsPrimalMaxFeasible A b ((1 - (0 : K)) • x) := by
    simpa only [sub_zero, one_smul] using hx
  have hp0 : ((1 - (0 : K)) • (A *ᵥ x) - b) ⬝ᵥ y = 0 := by
    simpa only [sub_zero, one_smul] using hprimal
  have hd0 : (1 - (0 : K)) * ((Aᵀ *ᵥ y - c) ⬝ᵥ x) = 0 := by
    simpa only [sub_zero, one_mul] using hdual
  have ⟨hoptx, hopty⟩ := approx_complementary_slackness_optimality hx0 hy hp0 hd0
  have heq := approx_complementary_slackness_eq hp0 hd0
  simp only [sub_zero, one_smul, one_mul] at hoptx hopty heq
  exact ⟨hoptx, hopty, heq⟩

end CanonicalMaxLP

section EqualityMinLP

variable {ι κ K : Type*} [Fintype ι] [Fintype κ]

/-- Primal feasibility for the equality-constrained minimization LP
`min {w ⬝ᵥ x | A *ᵥ x = b, 0 ≤ x}` (`main.tex:775`). -/
structure IsPrimalMinEqFeasible [Semiring K] [LE K] (A : Matrix ι κ K) (b : ι → K)
    (x : κ → K) : Prop where
  /-- Equality constraints `A *ᵥ x = b`. -/
  mulVec_eq : A *ᵥ x = b
  /-- Nonnegativity `0 ≤ x`. -/
  nonneg : 0 ≤ x

/-- Dual feasibility for the unconstrained maximization dual `max {b ⬝ᵥ y | Aᵀ *ᵥ y ≤ w}`
(`main.tex:776`). -/
structure IsDualMaxFeasible [Semiring K] [LE K] (A : Matrix ι κ K) (w : κ → K)
    (y : ι → K) : Prop where
  /-- Dual constraints `Aᵀ *ᵥ y ≤ w` (no sign restriction on `y`). -/
  transpose_mulVec_le : Aᵀ *ᵥ y ≤ w

/-- Optimality of a feasible primal solution `x` for `min {w ⬝ᵥ x | A *ᵥ x = b, 0 ≤ x}`. -/
structure IsPrimalMinEqOptimal [Semiring K] [LE K] (A : Matrix ι κ K) (b : ι → K) (w : κ → K)
    (x : κ → K) : Prop where
  /-- Primal feasibility of `x`. -/
  feasible : IsPrimalMinEqFeasible A b x
  /-- Objective minimality over all primal feasible vectors. -/
  obj_le : ∀ x', IsPrimalMinEqFeasible A b x' → w ⬝ᵥ x ≤ w ⬝ᵥ x'

/-- Optimality of a feasible dual solution `y` for `max {b ⬝ᵥ y | Aᵀ *ᵥ y ≤ w}`. -/
structure IsDualMaxOptimal [Semiring K] [LE K] (A : Matrix ι κ K) (b : ι → K) (w : κ → K)
    (y : ι → K) : Prop where
  /-- Dual feasibility of `y`. -/
  feasible : IsDualMaxFeasible A w y
  /-- Objective maximality over all dual feasible vectors. -/
  le_obj : ∀ y', IsDualMaxFeasible A w y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

/-- **Complementary slackness characterization (equality min-LP form, `main.tex:779`)**:
`b ⬝ᵥ y = w ⬝ᵥ x` iff `(Aᵀ *ᵥ y - w) ⬝ᵥ x = 0`. -/
theorem complementary_slackness_min_eq_iff [CommRing K] [LE K] {A : Matrix ι κ K} {b : ι → K}
    {w : κ → K} {x : κ → K} {y : ι → K} (hx : IsPrimalMinEqFeasible A b x) :
    b ⬝ᵥ y = w ⬝ᵥ x ↔ (Aᵀ *ᵥ y - w) ⬝ᵥ x = 0 := by
  have h1 : b ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
    rw [← hx.mulVec_eq, transpose_mulVec_dotProduct]
  rw [sub_dotProduct, sub_eq_zero, h1]

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Weak duality (equality min-LP form, `main.tex:778`)**: for primal feasible `x`
(`A *ᵥ x = b`, `0 ≤ x`) and dual feasible `y` (`Aᵀ *ᵥ y ≤ w`), `b ⬝ᵥ y ≤ w ⬝ᵥ x`. -/
theorem weak_duality_min_eq {A : Matrix ι κ K} {b : ι → K} {w : κ → K} {x : κ → K} {y : ι → K}
    (hx : IsPrimalMinEqFeasible A b x) (hy : IsDualMaxFeasible A w y) :
    b ⬝ᵥ y ≤ w ⬝ᵥ x := by
  have h1 : b ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
    rw [← hx.mulVec_eq, transpose_mulVec_dotProduct]
  rw [h1]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hy.transpose_mulVec_le j) (hx.nonneg j)

/-- **Complementary slackness optimality (equality min-LP form, `main.tex:779`)**: if `x` and `y`
are feasible and `(Aᵀ *ᵥ y - w) ⬝ᵥ x = 0`, then both `x` and `y` are optimal. -/
theorem complementary_slackness_optimality_min_eq {A : Matrix ι κ K} {b : ι → K} {w : κ → K}
    {x : κ → K} {y : ι → K}
    (hx : IsPrimalMinEqFeasible A b x) (hy : IsDualMaxFeasible A w y)
    (hcs : (Aᵀ *ᵥ y - w) ⬝ᵥ x = 0) :
    IsPrimalMinEqOptimal A b w x ∧ IsDualMaxOptimal A b w y ∧ b ⬝ᵥ y = w ⬝ᵥ x := by
  have heq : b ⬝ᵥ y = w ⬝ᵥ x := (complementary_slackness_min_eq_iff hx).mpr hcs
  exact ⟨⟨hx, fun x' hx' ↦ heq ▸ weak_duality_min_eq hx' hy⟩,
    ⟨hy, fun y' hy' ↦ heq.symm ▸ weak_duality_min_eq hx hy'⟩, heq⟩

end EqualityMinLP

section RandomizedPrimalDual

variable {Ω ι κ K : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Fintype κ]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Expected primal-dual lower bound (`main.tex:888-896`)**: if a random nonnegative dual vector
`π : Ω → ι → K` satisfies pointwise objective equality `b ⬝ᵥ π ω = obj ω` and expected scaled
dual feasibility `F • c ≤ Aᵀ *ᵥ π̄` for `0 < F`, where `π̄` is the uniform average of `π`, then
for every primal feasible `x`, `F * (c ⬝ᵥ x) ≤ (∑ ω, obj ω) / |Ω|`. -/
theorem expected_primal_dual_bound {A : Matrix ι κ K} {b : ι → K} {c : κ → K}
    {x : κ → K} {π : Ω → ι → K} {obj : Ω → K} {F : K}
    (hF : 0 < F)
    (hx : IsPrimalMaxFeasible A b x)
    (hπ_nonneg : ∀ ω, 0 ≤ π ω)
    (hpoint : ∀ ω, b ⬝ᵥ π ω = obj ω)
    (hexp : F • c ≤ Aᵀ *ᵥ (fun i ↦ (∑ ω : Ω, π ω i) / (Fintype.card Ω : K))) :
    F * (c ⬝ᵥ x) ≤ (∑ ω : Ω, obj ω) / (Fintype.card Ω : K) := by
  have hcard_pos : (0 : K) < (Fintype.card Ω : K) := Nat.cast_pos.mpr Fintype.card_pos
  let πBar : ι → K := fun i ↦ (∑ ω : Ω, π ω i) / (Fintype.card Ω : K)
  let y : ι → K := F⁻¹ • πBar
  have hy_nonneg : 0 ≤ y := fun i ↦
    mul_nonneg (inv_nonneg.mpr hF.le)
      (div_nonneg (Finset.sum_nonneg fun ω _ ↦ hπ_nonneg ω i) hcard_pos.le)
  have hy_dual : IsDualMinFeasible A c y := by
    refine ⟨fun j ↦ ?_, hy_nonneg⟩
    have hmul : (Aᵀ *ᵥ y) j = F⁻¹ * (Aᵀ *ᵥ πBar) j := by
      simp only [y, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hmul, le_inv_mul_iff₀ hF]
    exact hexp j
  have hwd : c ⬝ᵥ x ≤ b ⬝ᵥ y := weak_duality_max hx hy_dual
  have hby : b ⬝ᵥ y = F⁻¹ * ((∑ ω : Ω, obj ω) / (Fintype.card Ω : K)) := by
    have hsum : b ⬝ᵥ πBar = (∑ ω : Ω, obj ω) / (Fintype.card Ω : K) := by
      simp only [dotProduct, πBar, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun ω _ ↦ hpoint ω
    rw [show y = F⁻¹ • πBar from rfl, dotProduct_smul, smul_eq_mul, hsum]
  rw [hby, le_inv_mul_iff₀ hF] at hwd
  exact hwd

end RandomizedPrimalDual

end Papers.arxiv_2604_20807
