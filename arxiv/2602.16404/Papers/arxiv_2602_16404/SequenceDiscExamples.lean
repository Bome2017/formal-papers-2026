module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. G. Patel, "A Class of algebras admitting
   infinitely many norm topologies", arXiv:2602.16404, https://arxiv.org/abs/2602.16404v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2602_16404.CodimensionDSAP

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Pointwise $\ell^2$ Sequence Algebra and Disc Algebra Examples

This module formalizes the sequence-algebra and holomorphic function-algebra examples from
Section 3 of J. G. Patel, *A Class of algebras admitting infinitely many norm topologies*
(`arXiv:2602.16404v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_16404.LpTwoPointwiseAlgebra`: the Hilbert sequence space
  $\ell^2(\mathbb{N}, \mathbb{C})$ equipped with coordinatewise multiplication and the $\ell^2$
  norm as an infinite-dimensional non-unital commutative complex Banach algebra.
* `Papers.arxiv_2602_16404.mem_squareSubmodule_lpTwoPointwiseAlgebra_iff` and
  `Papers.arxiv_2602_16404.lpOneToSquareSubmodule`: exact identification of the square
  subalgebra $(\ell^2)^2$ with $\ell^1(\mathbb{N}, \mathbb{C})$, via AM--GM on coordinate norms in
  one direction and polar square-root factorization in the other.
* `Papers.arxiv_2602_16404.not_module_finite_quotient_squareSubmodule_lpTwoPointwiseAlgebra`,
  `Papers.arxiv_2602_16404.hasDSAP_lpTwoPointwiseAlgebra`,
  `Papers.arxiv_2602_16404.exists_pairwise_not_sameTopology_lpTwoPointwiseAlgebra`, and
  `Papers.arxiv_2602_16404.infinite_algebraNormClass_lpTwoPointwiseAlgebra`: infinite
  codimension of $\ell^2 / \ell^1$ via $p$-series cosets $((n+1)^{-\alpha_k})_{n \in \mathbb{N}}$
  with $\alpha_k \in (1/2, 1)$, yielding DSAP and infinitely many pairwise topologically
  inequivalent incomplete algebra norms on $\ell^2(\mathbb{N}, \mathbb{C})$.
* `Papers.arxiv_2602_16404.discAlgebra` and `Papers.arxiv_2602_16404.DiscAlgebra`: the disc
  algebra $A(\mathbb{D})$ of continuous functions on the closed unit disc
  $\overline{\mathbb{D}} \subseteq \mathbb{C}$ that are holomorphic on the open unit disc
  $\mathbb{D}$, equipped with its inherited unital commutative complex Banach algebra structure.
* `Papers.arxiv_2602_16404.squareSubmodule_discAlgebra_eq_top`,
  `Papers.arxiv_2602_16404.module_finite_quotient_squareSubmodule_discAlgebra`, and
  `Papers.arxiv_2602_16404.not_hasDSAP_discAlgebra`: $A(\mathbb{D})^2 = A(\mathbb{D})$, zero
  codimension of the square subalgebra, and absence of DSAP.
* `Papers.arxiv_2602_16404.discRadiusNorm`,
  `Papers.arxiv_2602_16404.infinite_algebraNormClass_discAlgebra`, and
  `Papers.arxiv_2602_16404.exists_unital_infinite_algebraNormClass_and_finite_codim`: the family
  of subdisc supremum norms $p_r(f) = \sup_{\|z\| \le r} |f(z)|$ ($0 < r \le 1$) on $A(\mathbb{D})$
  whose faithfulness follows from the identity theorem for holomorphic functions, establishing that
  $A(\mathbb{D})$ admits infinitely many pairwise non-equivalent algebra norms despite being unital
  and thus refuting the converse of the infinite-codimension criterion.

## Source correspondence

* Section 3, Example 3.1: `LpTwoPointwiseAlgebra`,
  `mem_squareSubmodule_lpTwoPointwiseAlgebra_iff`, `lpOneToSquareSubmodule`,
  `not_module_finite_quotient_squareSubmodule_lpTwoPointwiseAlgebra`,
  `hasDSAP_lpTwoPointwiseAlgebra`, `exists_pairwise_not_sameTopology_lpTwoPointwiseAlgebra`,
  `infinite_algebraNormClass_lpTwoPointwiseAlgebra`.
* Section 3, Example 3.2: `discAlgebra`, `DiscAlgebra`, `not_finiteDimensional_discAlgebra`,
  `squareSubmodule_discAlgebra_eq_top`, `module_finite_quotient_squareSubmodule_discAlgebra`,
  `not_hasDSAP_discAlgebra`, `discRadiusNorm`, `infinite_algebraNormClass_discAlgebra`,
  `exists_unital_infinite_algebraNormClass_and_finite_codim`.

## Formalization Notes

None in the scope of this module; see `README.md#formalization-notes`.
-/

public section

open Filter Function Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2602_16404

/-- Private helper showing that a finite sum of functions each tending to `0` tends to `0`. -/
private theorem tendsto_finset_sum_zero {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i t hit ih =>
    have hfun : (fun a ↦ ∑ j ∈ Finset.cons i t hit, f j a) =
        (fun a ↦ f i a + ∑ j ∈ t, f j a) := by
      ext a
      exact Finset.sum_cons hit
    rw [hfun, ← add_zero (0 : M)]
    exact (hf i (Finset.mem_cons_self i t)).add
      (ih fun j hjt ↦ hf j (Finset.mem_cons_of_mem hjt))

/-! ### Pointwise $\ell^2(\mathbb{N}, \mathbb{C})$ Banach algebra -/

section LpTwoPointwiseAlgebra

/-- The sequence space $\ell^2(\mathbb{N}, \mathbb{C})$ equipped with coordinatewise linear
operations, coordinatewise multiplication, and the $\ell^2$ norm. -/
@[ext]
structure LpTwoPointwiseAlgebra where
  /-- The underlying square-summable complex sequence in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
  toLp : lp (fun _ : ℕ ↦ ℂ) 2

namespace LpTwoPointwiseAlgebra

/-- Pointwise bound `‖u n * v n‖ ≤ ‖(‖u‖ : ℂ) • v n‖` for two $\ell^2$ sequences. -/
private theorem norm_pointwise_mul_le (u v : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ‖u n * v n‖ ≤ ‖(((‖u‖ : ℂ) • v) : lp (fun _ : ℕ ↦ ℂ) 2) n‖ := by
  have hun : ‖u n‖ ≤ ‖u‖ := lp.norm_apply_le_norm (by simp) u n
  calc
    ‖u n * v n‖ = ‖u n‖ * ‖v n‖ := norm_mul (u n) (v n)
    _ ≤ ‖u‖ * ‖v n‖ := mul_le_mul_of_nonneg_right hun (norm_nonneg (v n))
    _ = ‖(‖u‖ : ℂ)‖ * ‖v n‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
    _ = ‖(((‖u‖ : ℂ) • v) : lp (fun _ : ℕ ↦ ℂ) 2) n‖ := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul]

/-- The coordinatewise product of two $\ell^2(\mathbb{N}, \mathbb{C})$ sequences lies in
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem memℓp_two_pointwise_mul (u v : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ u n * v n) 2 :=
  (lp.memℓp ((‖u‖ : ℂ) • v)).mono' (norm_pointwise_mul_le u v)

/-- Auxiliary `AddCommGroup` structure on `LpTwoPointwiseAlgebra` (non-instance `abbrev` so
`instNonUnitalNormedCommRing` provides the unique algebraic/metric inheritance path). -/
noncomputable abbrev addCommGroupAux : AddCommGroup LpTwoPointwiseAlgebra where
  zero := ⟨0⟩
  add x y := ⟨x.toLp + y.toLp⟩
  neg x := ⟨-x.toLp⟩
  sub x y := ⟨x.toLp - y.toLp⟩
  nsmul n x := ⟨n • x.toLp⟩
  zsmul n x := ⟨n • x.toLp⟩
  add_assoc x y z := by exact LpTwoPointwiseAlgebra.ext (add_assoc x.toLp y.toLp z.toLp)
  zero_add x := by exact LpTwoPointwiseAlgebra.ext (zero_add x.toLp)
  add_zero x := by exact LpTwoPointwiseAlgebra.ext (add_zero x.toLp)
  nsmul_zero x := by exact LpTwoPointwiseAlgebra.ext (zero_smul ℕ x.toLp)
  nsmul_succ n x := by exact LpTwoPointwiseAlgebra.ext (succ_nsmul x.toLp n)
  sub_eq_add_neg x y := by exact LpTwoPointwiseAlgebra.ext (sub_eq_add_neg x.toLp y.toLp)
  zsmul_zero' x := by exact LpTwoPointwiseAlgebra.ext (zero_smul ℤ x.toLp)
  zsmul_succ' n x := by exact LpTwoPointwiseAlgebra.ext (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := by exact LpTwoPointwiseAlgebra.ext (SubNegMonoid.zsmul_neg' n x.toLp)
  neg_add_cancel x := by exact LpTwoPointwiseAlgebra.ext (neg_add_cancel x.toLp)
  add_comm x y := by exact LpTwoPointwiseAlgebra.ext (add_comm x.toLp y.toLp)

/-- Auxiliary `NormedAddCommGroup` structure on `LpTwoPointwiseAlgebra`. -/
noncomputable abbrev normedAddCommGroupAux : NormedAddCommGroup LpTwoPointwiseAlgebra :=
  let _ : AddCommGroup LpTwoPointwiseAlgebra := addCommGroupAux
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖x.toLp‖
      map_zero' := by exact norm_zero
      add_le' := fun x y ↦ by exact norm_add_le x.toLp y.toLp
      neg' := fun x ↦ by exact norm_neg x.toLp
      eq_zero_of_map_eq_zero' := fun _ hx ↦ by
        exact LpTwoPointwiseAlgebra.ext (norm_eq_zero.mp hx) }

noncomputable instance instNonUnitalNormedCommRing :
    NonUnitalNormedCommRing LpTwoPointwiseAlgebra where
  __ := normedAddCommGroupAux
  mul x y := ⟨⟨fun n : ℕ ↦ x.toLp n * y.toLp n, memℓp_two_pointwise_mul x.toLp y.toLp⟩⟩
  left_distrib x y z := by
    apply LpTwoPointwiseAlgebra.ext
    ext n
    exact mul_add (x.toLp n) (y.toLp n) (z.toLp n)
  right_distrib x y z := by
    apply LpTwoPointwiseAlgebra.ext
    ext n
    exact add_mul (x.toLp n) (y.toLp n) (z.toLp n)
  zero_mul x := by
    apply LpTwoPointwiseAlgebra.ext
    ext n
    exact zero_mul (x.toLp n)
  mul_zero x := by
    apply LpTwoPointwiseAlgebra.ext
    ext n
    exact mul_zero (x.toLp n)
  mul_assoc x y z := by
    apply LpTwoPointwiseAlgebra.ext
    ext n
    exact mul_assoc (x.toLp n) (y.toLp n) (z.toLp n)
  mul_comm x y := by
    apply LpTwoPointwiseAlgebra.ext
    ext n
    exact mul_comm (x.toLp n) (y.toLp n)
  norm_mul_le x y := by
    change ‖(⟨fun n : ℕ ↦ x.toLp n * y.toLp n,
      memℓp_two_pointwise_mul x.toLp y.toLp⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ ‖x.toLp‖ * ‖y.toLp‖
    calc
      ‖(⟨fun n : ℕ ↦ x.toLp n * y.toLp n,
          memℓp_two_pointwise_mul x.toLp y.toLp⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖
        ≤ ‖((‖x.toLp‖ : ℂ) • y.toLp : lp (fun _ : ℕ ↦ ℂ) 2)‖ :=
          lp.norm_mono (by simp) (norm_pointwise_mul_le x.toLp y.toLp)
      _ = ‖(‖x.toLp‖ : ℂ)‖ * ‖y.toLp‖ := norm_smul (‖x.toLp‖ : ℂ) y.toLp
      _ = ‖x.toLp‖ * ‖y.toLp‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x.toLp)]

@[simp, grind =]
theorem toLp_zero : (0 : LpTwoPointwiseAlgebra).toLp = 0 := by
  rfl

@[simp, grind =]
theorem toLp_add (x y : LpTwoPointwiseAlgebra) : (x + y).toLp = x.toLp + y.toLp := by
  rfl

@[simp, grind =]
theorem toLp_sub (x y : LpTwoPointwiseAlgebra) : (x - y).toLp = x.toLp - y.toLp := by
  rfl

@[simp, grind =]
theorem toLp_neg (x : LpTwoPointwiseAlgebra) : (-x).toLp = -x.toLp := by
  rfl

@[simp, grind =]
theorem toLp_mul_apply (x y : LpTwoPointwiseAlgebra) (n : ℕ) :
    (x * y).toLp n = x.toLp n * y.toLp n := by
  rfl

@[simp, grind =]
theorem norm_def (x : LpTwoPointwiseAlgebra) : ‖x‖ = ‖x.toLp‖ := by
  rfl

noncomputable instance instModule : Module ℂ LpTwoPointwiseAlgebra where
  smul c x := ⟨c • x.toLp⟩
  one_smul x := by exact LpTwoPointwiseAlgebra.ext (one_smul ℂ x.toLp)
  mul_smul c d x := by exact LpTwoPointwiseAlgebra.ext (mul_smul c d x.toLp)
  smul_zero c := by exact LpTwoPointwiseAlgebra.ext (smul_zero c)
  smul_add c x y := by exact LpTwoPointwiseAlgebra.ext (smul_add c x.toLp y.toLp)
  add_smul c d x := by exact LpTwoPointwiseAlgebra.ext (add_smul c d x.toLp)
  zero_smul x := by exact LpTwoPointwiseAlgebra.ext (zero_smul ℂ x.toLp)

@[simp, grind =]
theorem toLp_smul (c : ℂ) (x : LpTwoPointwiseAlgebra) : (c • x).toLp = c • x.toLp := by
  rfl

noncomputable instance instNormedSpace : NormedSpace ℂ LpTwoPointwiseAlgebra where
  norm_smul_le c x := by exact norm_smul_le c x.toLp

noncomputable instance instIsScalarTower :
    IsScalarTower ℂ LpTwoPointwiseAlgebra LpTwoPointwiseAlgebra where
  smul_assoc c x y := by
    apply LpTwoPointwiseAlgebra.ext
    ext n
    change c * x.toLp n * y.toLp n = c * (x.toLp n * y.toLp n)
    exact mul_assoc c (x.toLp n) (y.toLp n)

noncomputable instance instSMulCommClass :
    SMulCommClass ℂ LpTwoPointwiseAlgebra LpTwoPointwiseAlgebra where
  smul_comm c x y := by
    apply LpTwoPointwiseAlgebra.ext
    ext n
    change c * (x.toLp n * y.toLp n) = x.toLp n * (c * y.toLp n)
    exact mul_left_comm c (x.toLp n) (y.toLp n)

/-- Isometric equivalence between `lp (fun _ : ℕ ↦ ℂ) 2` and `LpTwoPointwiseAlgebra`. -/
noncomputable def equivLp : lp (fun _ : ℕ ↦ ℂ) 2 ≃ᵢ LpTwoPointwiseAlgebra where
  toFun u := ⟨u⟩
  invFun x := x.toLp
  left_inv _ := by rfl
  right_inv x := by cases x; rfl
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    change ‖-u + v‖ = dist u v
    rw [dist_eq_norm_neg_add]

instance instCompleteSpace : CompleteSpace LpTwoPointwiseAlgebra :=
  equivLp.completeSpace_iff.mp inferInstance

/-- Standard coordinate vectors in `LpTwoPointwiseAlgebra`. -/
noncomputable def single (n : ℕ) (c : ℂ) : LpTwoPointwiseAlgebra :=
  ⟨lp.single 2 n c⟩

@[simp, grind =]
theorem toLp_single_apply (n : ℕ) (c : ℂ) (m : ℕ) :
    (single n c).toLp m = Pi.single (M := fun _ : ℕ ↦ ℂ) n c m := by
  rfl

/-- Evaluation of finite sums in `LpTwoPointwiseAlgebra` at a coordinate `n`. -/
private theorem toLp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → LpTwoPointwiseAlgebra)
    (n : ℕ) : (∑ i ∈ s, f i).toLp n = ∑ i ∈ s, (f i).toLp n := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, toLp_add, lp.coeFn_add, Pi.add_apply, ih]

theorem linearIndependent_single_one :
    LinearIndependent ℂ (fun n : ℕ ↦ single n (1 : ℂ)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have heval : (∑ j ∈ s, c j • single j (1 : ℂ)).toLp i = 0 := by
    rw [hc, toLp_zero]
    rfl
  rw [toLp_sum_apply] at heval
  have hterm : ∀ j ∈ s, (c j • single j (1 : ℂ)).toLp i =
      c j * Pi.single (M := fun _ : ℕ ↦ ℂ) j (1 : ℂ) i := by
    intro j _
    rw [toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, toLp_single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single i] at heval
  · simpa using heval
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji.symm, mul_zero]
  · intro hi_not
    exact absurd hi hi_not

end LpTwoPointwiseAlgebra

/-- The pointwise Banach algebra `LpTwoPointwiseAlgebra` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_lpTwoPointwiseAlgebra :
    ¬ FiniteDimensional ℂ LpTwoPointwiseAlgebra := by
  intro _
  let b := Module.Basis.sumExtend LpTwoPointwiseAlgebra.linearIndependent_single_one
  let _ : Fintype
      (ℕ ⊕ Module.Basis.sumExtendIndex LpTwoPointwiseAlgebra.linearIndependent_single_one) :=
    FiniteDimensional.fintypeBasisIndex b
  have hfin : Finite ℕ :=
    Finite.of_injective
      (Sum.inl : ℕ →
        ℕ ⊕ Module.Basis.sumExtendIndex LpTwoPointwiseAlgebra.linearIndependent_single_one)
      Sum.inl_injective
  exact Infinite.not_finite hfin

/-! ### Exact identification $(\ell^2)^2 = \ell^1$ -/

/-- Private submodule of elements in `LpTwoPointwiseAlgebra` whose coordinates belong to
$\ell^1(\mathbb{N}, \mathbb{C})$. -/
private def lpOneSubmodule : Submodule ℂ LpTwoPointwiseAlgebra where
  carrier := {x | Memℓp (fun n : ℕ ↦ x.toLp n) 1}
  zero_mem' := by
    change Memℓp (fun n : ℕ ↦ (0 : LpTwoPointwiseAlgebra).toLp n) 1
    simpa only [LpTwoPointwiseAlgebra.toLp_zero, lp.coeFn_zero, Pi.zero_apply] using
      (zero_mem_ℓp' : Memℓp (fun _ : ℕ ↦ (0 : ℂ)) 1)
  add_mem' {x y} hx hy := by
    change Memℓp (fun n : ℕ ↦ (x + y).toLp n) 1
    have hfun : (fun n : ℕ ↦ (x + y).toLp n) =
        (fun n : ℕ ↦ x.toLp n) + (fun n : ℕ ↦ y.toLp n) := by
      ext n
      rw [LpTwoPointwiseAlgebra.toLp_add, lp.coeFn_add, Pi.add_apply]
    rw [hfun]
    exact hx.add hy
  smul_mem' c {x} hx := by
    change Memℓp (fun n : ℕ ↦ (c • x).toLp n) 1
    have hfun : (fun n : ℕ ↦ (c • x).toLp n) = c • (fun n : ℕ ↦ x.toLp n) := by
      ext n
      rw [LpTwoPointwiseAlgebra.toLp_smul, lp.coeFn_smul, Pi.smul_apply]
    rw [hfun]
    exact hx.const_smul c

/-- Every coordinatewise product of two $\ell^2$ sequences lies in $\ell^1$, via AM--GM on
coordinate norms. -/
private theorem memℓp_one_of_mul (a b : LpTwoPointwiseAlgebra) :
    Memℓp (fun n : ℕ ↦ (a * b).toLp n) 1 := by
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp1]
  have ha : Summable (fun n : ℕ ↦ ‖a.toLp n‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp a.toLp).summable hp2
  have hb : Summable (fun n : ℕ ↦ ‖b.toLp n‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp b.toLp).summable hp2
  have hbound : Summable (fun n : ℕ ↦ (‖a.toLp n‖ ^ (2 : ℝ) + ‖b.toLp n‖ ^ (2 : ℝ)) / 2) :=
    (ha.add hb).div_const 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hbound
  simp only [ENNReal.toReal_one, Real.rpow_one, LpTwoPointwiseAlgebra.toLp_mul_apply, norm_mul,
    Real.rpow_two]
  have hsq : 0 ≤ (‖a.toLp n‖ - ‖b.toLp n‖) ^ 2 := sq_nonneg _
  linarith

/-- Polar square-root factorization showing every sequence in $\ell^1(\mathbb{N}, \mathbb{C})$ is a
single product of two sequences in $\ell^2(\mathbb{N}, \mathbb{C})$. -/
private theorem mem_squareSubmodule_of_memℓp_one {x : LpTwoPointwiseAlgebra}
    (hx : Memℓp (fun n : ℕ ↦ x.toLp n) 1) :
    x ∈ squareSubmodule ℂ LpTwoPointwiseAlgebra := by
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hsum : Summable (fun n : ℕ ↦ ‖x.toLp n‖) := by
    simpa using hx.summable hp1
  let uFn : ℕ → ℂ := fun n ↦ (Real.sqrt ‖x.toLp n‖ : ℂ)
  let vFn : ℕ → ℂ := fun n ↦
    if x.toLp n = 0 then 0 else x.toLp n / (Real.sqrt ‖x.toLp n‖ : ℂ)
  have hu_mem : Memℓp uFn 2 := by
    rw [memℓp_gen_iff hp2]
    refine hsum.congr fun n ↦ ?_
    simp only [uFn, ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have hv_mem : Memℓp vFn 2 := by
    rw [memℓp_gen_iff hp2]
    refine hsum.congr fun n ↦ ?_
    simp only [vFn, ENNReal.toReal_ofNat, Real.rpow_two]
    by_cases h0 : x.toLp n = 0
    · simp [h0]
    · rw [ite_eq_right h0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (norm_nonneg _)]
      have hpos : 0 < ‖x.toLp n‖ := norm_pos_iff.mpr h0
      rw [sq, mul_div_cancel_right₀ _ hpos.ne']
  let u : LpTwoPointwiseAlgebra := ⟨⟨uFn, hu_mem⟩⟩
  let v : LpTwoPointwiseAlgebra := ⟨⟨vFn, hv_mem⟩⟩
  have huv : u * v = x := by
    apply LpTwoPointwiseAlgebra.ext
    ext n
    rw [LpTwoPointwiseAlgebra.toLp_mul_apply]
    change uFn n * vFn n = x.toLp n
    by_cases h0 : x.toLp n = 0
    · simp [uFn, vFn, h0]
    · simp only [uFn, vFn, ite_eq_right h0]
      have hsqrt_ne : (Real.sqrt ‖x.toLp n‖ : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact (Real.sqrt_pos.mpr (norm_pos_iff.mpr h0)).ne'
      exact mul_div_cancel₀ (x.toLp n) hsqrt_ne
  rw [← huv]
  exact mul_mem_squareSubmodule u v

/-- Exact characterization of the square subalgebra $(\ell^2)^2$ in `LpTwoPointwiseAlgebra`: an
element $x \in \ell^2(\mathbb{N}, \mathbb{C})$ belongs to `squareSubmodule ℂ LpTwoPointwiseAlgebra`
if and only if its coordinate sequence lies in $\ell^1(\mathbb{N}, \mathbb{C})$. -/
@[simp, grind =]
theorem mem_squareSubmodule_lpTwoPointwiseAlgebra_iff {x : LpTwoPointwiseAlgebra} :
    x ∈ squareSubmodule ℂ LpTwoPointwiseAlgebra ↔ Memℓp (fun n : ℕ ↦ x.toLp n) 1 := by
  constructor
  · intro hx
    have hle : squareSubmodule ℂ LpTwoPointwiseAlgebra ≤ lpOneSubmodule :=
      squareSubmodule_le_iff.mpr fun a b ↦ memℓp_one_of_mul a b
    exact hle hx
  · exact mem_squareSubmodule_of_memℓp_one

/-- Canonical `ℂ`-linear equivalence between $\ell^1(\mathbb{N}, \mathbb{C})$ and the square
submodule $(\ell^2)^2 = \mathrm{squareSubmodule}\;\mathbb{C}\;\mathrm{LpTwoPointwiseAlgebra}$,
witnessing the identity $(\ell^2)^2 = \ell^1$. -/
noncomputable def lpOneToSquareSubmodule :
    lp (fun _ : ℕ ↦ ℂ) 1 ≃ₗ[ℂ] squareSubmodule ℂ LpTwoPointwiseAlgebra where
  toFun f :=
    ⟨⟨⟨(f : ℕ → ℂ), (lp.memℓp f).of_exponent_ge (by norm_num)⟩⟩,
      mem_squareSubmodule_lpTwoPointwiseAlgebra_iff.mpr (lp.memℓp f)⟩
  map_add' f g := by
    apply Subtype.ext
    apply LpTwoPointwiseAlgebra.ext
    ext n
    simp
  map_smul' c f := by
    apply Subtype.ext
    apply LpTwoPointwiseAlgebra.ext
    ext n
    simp
  invFun y :=
    ⟨(y.1.toLp : ℕ → ℂ), mem_squareSubmodule_lpTwoPointwiseAlgebra_iff.mp y.2⟩
  left_inv f := by
    ext n
    rfl
  right_inv y := by
    apply Subtype.ext
    apply LpTwoPointwiseAlgebra.ext
    ext n
    rfl

@[simp, grind =]
theorem coe_toLp_lpOneToSquareSubmodule (f : lp (fun _ : ℕ ↦ ℂ) 1) :
    ((lpOneToSquareSubmodule f : LpTwoPointwiseAlgebra).toLp : ℕ → ℂ) = (f : ℕ → ℂ) := by
  rfl

@[simp, grind =]
theorem coe_lpOneToSquareSubmodule_symm (y : squareSubmodule ℂ LpTwoPointwiseAlgebra) :
    (lpOneToSquareSubmodule.symm y : ℕ → ℂ) = (y.1.toLp : ℕ → ℂ) := by
  rfl

/-! ### Infinite codimension of $\ell^2 / \ell^1$ and infinitely many norms -/

/-- Exponent sequence $\alpha_k = \frac{1}{2} + \frac{1}{2k + 4} \in (\frac{1}{2}, \frac{3}{4}]$
parametrizing $p$-series in $\ell^2 \setminus \ell^1$. -/
private noncomputable def pSeriesExp (k : ℕ) : ℝ :=
  (1 : ℝ) / 2 + 1 / (2 * (k : ℝ) + 4)

private theorem one_half_lt_pSeriesExp (k : ℕ) : (1 : ℝ) / 2 < pSeriesExp k := by
  unfold pSeriesExp
  have hpos : 0 < 1 / (2 * (k : ℝ) + 4) := by positivity
  linarith

private theorem pSeriesExp_lt_one (k : ℕ) : pSeriesExp k < 1 := by
  unfold pSeriesExp
  have hden : (4 : ℝ) ≤ 2 * (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiv : 1 / (2 * (k : ℝ) + 4) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hden
  linarith

private theorem pSeriesExp_strictAnti {j k : ℕ} (hjk : j < k) :
    pSeriesExp k < pSeriesExp j := by
  unfold pSeriesExp
  have hj_pos : (0 : ℝ) < 2 * (j : ℝ) + 4 := by positivity
  have hlt : 2 * (j : ℝ) + 4 < 2 * (k : ℝ) + 4 := by
    have hcast : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    linarith
  have hdiv : 1 / (2 * (k : ℝ) + 4) < 1 / (2 * (j : ℝ) + 4) :=
    one_div_lt_one_div_of_lt hj_pos hlt
  linarith

/-- Shifted $p$-series summability criterion: $\sum_{n=0}^\infty (n + 1)^p$ converges if and only
if $p < -1$. -/
private theorem summable_nat_add_one_rpow_iff {p : ℝ} :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p) ↔ p < -1 := by
  let g : ℕ → ℝ := fun m ↦ (m : ℝ) ^ p
  have hfun : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p) = (fun n : ℕ ↦ g (n + 1)) := by
    ext n
    dsimp only [g]
    push_cast
    rfl
  rw [hfun, summable_nat_add_iff 1, Real.summable_nat_rpow]

private theorem memℓp_two_pSeriesSeq (k : ℕ) :
    Memℓp (fun n : ℕ ↦ ((((n : ℝ) + 1) ^ (-pSeriesExp k) : ℝ) : ℂ)) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp2]
  have hexp : -pSeriesExp k * 2 < -1 := by
    linarith [one_half_lt_pSeriesExp k]
  refine (summable_nat_add_one_rpow_iff.mpr hexp).congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrpow_nonneg : 0 ≤ ((n : ℝ) + 1) ^ (-pSeriesExp k) := Real.rpow_nonneg hn_pos.le _
  rw [ENNReal.toReal_ofNat, Complex.norm_real, Real.norm_of_nonneg hrpow_nonneg,
    ← Real.rpow_mul hn_pos.le]

/-- Sequence $x^{(k)}_n = (n + 1)^{-\alpha_k}$ in `LpTwoPointwiseAlgebra` whose cosets modulo
$(\ell^2)^2 = \ell^1$ are linearly independent over `ℂ`. -/
private noncomputable def pSeriesSeq (k : ℕ) : LpTwoPointwiseAlgebra :=
  ⟨⟨fun n : ℕ ↦ ((((n : ℝ) + 1) ^ (-pSeriesExp k) : ℝ) : ℂ), memℓp_two_pSeriesSeq k⟩⟩

private theorem pSeriesSeq_toLp_apply (k n : ℕ) :
    (pSeriesSeq k).toLp n = ((((n : ℝ) + 1) ^ (-pSeriesExp k) : ℝ) : ℂ) := by
  rfl

private theorem norm_pSeriesSeq_toLp_apply (k n : ℕ) :
    ‖(pSeriesSeq k).toLp n‖ = ((n : ℝ) + 1) ^ (-pSeriesExp k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [pSeriesSeq_toLp_apply, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]

private theorem not_summable_pSeriesExp (k : ℕ) :
    ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-pSeriesExp k)) := by
  rw [summable_nat_add_one_rpow_iff]
  linarith [pSeriesExp_lt_one k]

/-- The cosets of `pSeriesSeq k` in
`LpTwoPointwiseAlgebra ⧸ squareSubmodule ℂ LpTwoPointwiseAlgebra` are linearly independent over
`ℂ`. -/
private theorem linearIndependent_mkQ_pSeriesSeq :
    LinearIndependent ℂ
      (fun k : ℕ ↦ (squareSubmodule ℂ LpTwoPointwiseAlgebra).mkQ (pSeriesSeq k)) := by
  classical
  let S := squareSubmodule ℂ LpTwoPointwiseAlgebra
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci
  let s' : Finset ℕ := s.filter (fun k ↦ c k ≠ 0)
  have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  have hsum_eq : ∑ k ∈ s', c k • pSeriesSeq k = ∑ k ∈ s, c k • pSeriesSeq k := by
    refine Finset.sum_subset (Finset.filter_subset _ s) fun k hks hk_not ↦ ?_
    have hck : c k = 0 := by
      by_contra hne
      exact hk_not (Finset.mem_filter.mpr ⟨hks, hne⟩)
    rw [hck, zero_smul]
  have hmem_S : ∑ k ∈ s', c k • pSeriesSeq k ∈ S := by
    rw [← Submodule.Quotient.mk_eq_zero S, ← Submodule.mkQ_apply, hsum_eq, map_sum]
    simpa only [map_smul] using hc
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(∑ k ∈ s', c k • pSeriesSeq k).toLp n‖) := by
    have hmem1 := mem_squareSubmodule_lpTwoPointwiseAlgebra_iff.mp hmem_S
    simpa using hmem1.summable hp1
  let m : ℕ := s'.max' hs'
  have hm_mem : m ∈ s' := Finset.max'_mem s' hs'
  have hcm_ne : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hcm_pos : 0 < ‖c m‖ := norm_pos_iff.mpr hcm_ne
  have hlim_term : ∀ k ∈ s'.erase m,
      Tendsto (fun n : ℕ ↦ ‖c k‖ * ((n : ℝ) + 1) ^ (-(pSeriesExp k - pSeriesExp m)))
        atTop (𝓝 0) := by
    intro k hk
    have hkm : k < m := lt_of_le_of_ne
      (Finset.le_max' s' k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
    have hdiff : 0 < pSeriesExp k - pSeriesExp m := sub_pos.mpr (pSeriesExp_strictAnti hkm)
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hrpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(pSeriesExp k - pSeriesExp m)))
        atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hdiff).comp hnat
    simpa only [mul_zero] using hrpow.const_mul ‖c k‖
  have hlim_sum :
      Tendsto (fun n : ℕ ↦
          ∑ k ∈ s'.erase m, ‖c k‖ * ((n : ℝ) + 1) ^ (-(pSeriesExp k - pSeriesExp m)))
        atTop (𝓝 0) :=
    tendsto_finset_sum_zero (s'.erase m) hlim_term
  rcases Metric.tendsto_atTop.mp hlim_sum (‖c m‖ / 2) (half_pos hcm_pos) with ⟨N, hN⟩
  have hdom_tail : ∀ n ≥ N,
      (‖c m‖ / 2) * ((n : ℝ) + 1) ^ (-pSeriesExp m) ≤
        ‖(∑ k ∈ s', c k • pSeriesSeq k).toLp n‖ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hrpow_pos : 0 < ((n : ℝ) + 1) ^ (-pSeriesExp m) := Real.rpow_pos_of_pos hn_pos _
    have hsmall_nonneg : 0 ≤
        ∑ k ∈ s'.erase m, ‖c k‖ * ((n : ℝ) + 1) ^ (-(pSeriesExp k - pSeriesExp m)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsmall :
        ∑ k ∈ s'.erase m, ‖c k‖ * ((n : ℝ) + 1) ^ (-(pSeriesExp k - pSeriesExp m)) ≤
          ‖c m‖ / 2 := by
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsmall_nonneg] at hdist
      exact hdist.le
    have htail_le :
        ∑ k ∈ s'.erase m, ‖c k‖ * ((n : ℝ) + 1) ^ (-pSeriesExp k) ≤
          (‖c m‖ / 2) * ((n : ℝ) + 1) ^ (-pSeriesExp m) := by
      have hmul := mul_le_mul_of_nonneg_right hsmall hrpow_pos.le
      rw [Finset.sum_mul] at hmul
      refine le_trans (le_of_eq ?_) hmul
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← Real.rpow_add hn_pos]
      ring_nf
    have hcoord : (∑ k ∈ s', c k • pSeriesSeq k).toLp n =
        c m * (pSeriesSeq m).toLp n + ∑ k ∈ s'.erase m, c k * (pSeriesSeq k).toLp n := by
      rw [LpTwoPointwiseAlgebra.toLp_sum_apply]
      have hterm : ∀ k ∈ s', (c k • pSeriesSeq k).toLp n = c k * (pSeriesSeq k).toLp n := by
        intro k _
        rw [LpTwoPointwiseAlgebra.toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hm_mem]
    have hrem_norm :
        ‖∑ k ∈ s'.erase m, c k * (pSeriesSeq k).toLp n‖ ≤
          (‖c m‖ / 2) * ((n : ℝ) + 1) ^ (-pSeriesExp m) := by
      refine (norm_sum_le (s'.erase m) _).trans ?_
      have hterm_norm : ∀ k ∈ s'.erase m,
          ‖c k * (pSeriesSeq k).toLp n‖ = ‖c k‖ * ((n : ℝ) + 1) ^ (-pSeriesExp k) := by
        intro k _
        rw [norm_mul, norm_pSeriesSeq_toLp_apply]
      rw [Finset.sum_congr rfl hterm_norm]
      exact htail_le
    have hmain_norm : ‖c m * (pSeriesSeq m).toLp n‖ =
        ‖c m‖ * ((n : ℝ) + 1) ^ (-pSeriesExp m) := by
      rw [norm_mul, norm_pSeriesSeq_toLp_apply]
    have htri :
        ‖c m * (pSeriesSeq m).toLp n‖ ≤
          ‖(∑ k ∈ s', c k • pSeriesSeq k).toLp n‖ +
            ‖∑ k ∈ s'.erase m, c k * (pSeriesSeq k).toLp n‖ := by
      rw [hcoord]
      calc
        ‖c m * (pSeriesSeq m).toLp n‖ =
            ‖(c m * (pSeriesSeq m).toLp n + ∑ k ∈ s'.erase m, c k * (pSeriesSeq k).toLp n) -
              ∑ k ∈ s'.erase m, c k * (pSeriesSeq k).toLp n‖ := by
          rw [add_sub_cancel_right]
        _ ≤ ‖c m * (pSeriesSeq m).toLp n + ∑ k ∈ s'.erase m, c k * (pSeriesSeq k).toLp n‖ +
            ‖∑ k ∈ s'.erase m, c k * (pSeriesSeq k).toLp n‖ :=
          norm_sub_le _ _
    linarith
  let normFn : ℕ → ℝ := fun n ↦ ‖(∑ k ∈ s', c k • pSeriesSeq k).toLp n‖
  let domFn : ℕ → ℝ := fun n ↦ (‖c m‖ / 2) * ((n : ℝ) + 1) ^ (-pSeriesExp m)
  have hsum_shift : Summable (fun j : ℕ ↦ normFn (j + N)) :=
    (summable_nat_add_iff N).mpr hsum_norm
  have hsum_scaled_shift : Summable (fun j : ℕ ↦ domFn (j + N)) :=
    Summable.of_nonneg_of_le
      (fun j ↦ by
        dsimp only [domFn]
        have hj_pos : (0 : ℝ) < ((j + N : ℕ) : ℝ) + 1 := by positivity
        exact mul_nonneg (half_pos hcm_pos).le (Real.rpow_nonneg hj_pos.le _))
      (fun j ↦ hdom_tail (j + N) (Nat.le_add_left N j))
      hsum_shift
  have hsum_scaled : Summable domFn :=
    (summable_nat_add_iff N).mp hsum_scaled_shift
  have hsum_m : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-pSeriesExp m)) := by
    have hne : ‖c m‖ / 2 ≠ 0 := (half_pos hcm_pos).ne'
    refine (hsum_scaled.mul_left (‖c m‖ / 2)⁻¹).congr fun n ↦ ?_
    dsimp only [domFn]
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact not_summable_pSeriesExp m hsum_m

/-- The quotient $\ell^2(\mathbb{N}, \mathbb{C}) / (\ell^2(\mathbb{N}, \mathbb{C}))^2 \cong
\ell^2 / \ell^1$ is infinite-dimensional over `ℂ`. -/
theorem not_module_finite_quotient_squareSubmodule_lpTwoPointwiseAlgebra :
    ¬ Module.Finite ℂ (LpTwoPointwiseAlgebra ⧸ squareSubmodule ℂ LpTwoPointwiseAlgebra) := by
  intro hfin
  let _ : FiniteDimensional ℂ
      (LpTwoPointwiseAlgebra ⧸ squareSubmodule ℂ LpTwoPointwiseAlgebra) := hfin
  let b := Module.Basis.sumExtend linearIndependent_mkQ_pSeriesSeq
  let _ : Fintype (ℕ ⊕ Module.Basis.sumExtendIndex linearIndependent_mkQ_pSeriesSeq) :=
    FiniteDimensional.fintypeBasisIndex b
  have hfin_nat : Finite ℕ :=
    Finite.of_injective
      (Sum.inl : ℕ → ℕ ⊕ Module.Basis.sumExtendIndex linearIndependent_mkQ_pSeriesSeq)
      Sum.inl_injective
  exact Infinite.not_finite hfin_nat

/-- The pointwise $\ell^2$ Banach algebra `LpTwoPointwiseAlgebra` has the discontinuous square
annihilation property (DSAP). -/
theorem hasDSAP_lpTwoPointwiseAlgebra : HasDSAP LpTwoPointwiseAlgebra :=
  hasDSAP_of_infinite_codim not_module_finite_quotient_squareSubmodule_lpTwoPointwiseAlgebra

/-- The pointwise $\ell^2$ Banach algebra admits a sequence of pairwise topologically inequivalent
algebra norms, none of which is topologically equivalent to the ambient $\ell^2$ norm or
complete. -/
theorem exists_pairwise_not_sameTopology_lpTwoPointwiseAlgebra :
    ∃ p : ℕ → NonUnitalAlgebraNorm ℂ LpTwoPointwiseAlgebra,
      Pairwise (fun m n ↦ ¬ (p m).SameTopology (p n)) ∧
      ∀ n, ¬ (p n).SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ LpTwoPointwiseAlgebra) ∧
        ¬ (p n).IsComplete :=
  banach_exists_pairwise_not_sameTopology_of_infinite_codim
    not_module_finite_quotient_squareSubmodule_lpTwoPointwiseAlgebra

/-- The set of topological equivalence classes of algebra norms on `LpTwoPointwiseAlgebra` is
infinite. -/
theorem infinite_algebraNormClass_lpTwoPointwiseAlgebra :
    Infinite (AlgebraNormClass ℂ LpTwoPointwiseAlgebra) :=
  infinite_algebraNormClass_of_infinite_codim
    not_module_finite_quotient_squareSubmodule_lpTwoPointwiseAlgebra

end LpTwoPointwiseAlgebra

/-! ### The disc algebra $A(\mathbb{D})$ -/

section DiscAlgebra

/-- Pointwise evaluation on `Metric.ball (0 : ℂ) 1` of the extension by zero of a continuous
function on `Metric.closedBall (0 : ℂ) 1`. -/
private theorem extend_closedUnitDisc_of_mem_ball (f : C(Metric.closedBall (0 : ℂ) 1, ℂ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Function.extend Subtype.val (f : Metric.closedBall (0 : ℂ) 1 → ℂ) 0 z =
      f ⟨z, Metric.ball_subset_closedBall hz⟩ :=
  Subtype.val_injective.extend_apply (f : Metric.closedBall (0 : ℂ) 1 → ℂ) 0
    ⟨z, Metric.ball_subset_closedBall hz⟩

/-- The disc algebra $A(\mathbb{D})$ of continuous complex-valued functions on the closed unit disc
$\overline{\mathbb{D}} = \{z \in \mathbb{C} : \|z\| \le 1\}$ that are holomorphic on the open unit
disc $\mathbb{D} = \{z \in \mathbb{C} : \|z\| < 1\}$, realized as a unital `ℂ`-subalgebra of
`C(Metric.closedBall (0 : ℂ) 1, ℂ)`. -/
noncomputable def discAlgebra : Subalgebra ℂ C(Metric.closedBall (0 : ℂ) 1, ℂ) where
  carrier :=
    {f | DifferentiableOn ℂ
      (Function.extend Subtype.val (f : Metric.closedBall (0 : ℂ) 1 → ℂ) 0)
      (Metric.ball (0 : ℂ) 1)}
  mul_mem' {f g} hf hg := by
    refine (hf.mul hg).congr fun z hz ↦ ?_
    change Function.extend Subtype.val (⇑(f * g)) 0 z =
      Function.extend Subtype.val (⇑f) 0 z * Function.extend Subtype.val (⇑g) 0 z
    rw [extend_closedUnitDisc_of_mem_ball (f * g) hz,
      extend_closedUnitDisc_of_mem_ball f hz,
      extend_closedUnitDisc_of_mem_ball g hz]
    rfl
  one_mem' := by
    refine (differentiableOn_const (1 : ℂ)).congr fun z hz ↦ ?_
    rw [extend_closedUnitDisc_of_mem_ball 1 hz]
    rfl
  add_mem' {f g} hf hg := by
    refine (hf.add hg).congr fun z hz ↦ ?_
    change Function.extend Subtype.val (⇑(f + g)) 0 z =
      Function.extend Subtype.val (⇑f) 0 z + Function.extend Subtype.val (⇑g) 0 z
    rw [extend_closedUnitDisc_of_mem_ball (f + g) hz,
      extend_closedUnitDisc_of_mem_ball f hz,
      extend_closedUnitDisc_of_mem_ball g hz]
    rfl
  zero_mem' := by
    refine (differentiableOn_const (0 : ℂ)).congr fun z hz ↦ ?_
    rw [extend_closedUnitDisc_of_mem_ball 0 hz]
    rfl
  algebraMap_mem' c := by
    refine (differentiableOn_const c).congr fun z hz ↦ ?_
    rw [extend_closedUnitDisc_of_mem_ball (algebraMap ℂ _ c) hz]
    rfl

/-- Type alias for the carrier of `discAlgebra`, equipped with its supremum-norm unital commutative
complex Banach algebra structure inherited from `C(Metric.closedBall (0 : ℂ) 1, ℂ)`. -/
noncomputable abbrev DiscAlgebra : Type :=
  discAlgebra

@[simp, grind =]
theorem mem_discAlgebra_iff {f : C(Metric.closedBall (0 : ℂ) 1, ℂ)} :
    f ∈ discAlgebra ↔
      DifferentiableOn ℂ
        (Function.extend Subtype.val (f : Metric.closedBall (0 : ℂ) 1 → ℂ) 0)
        (Metric.ball (0 : ℂ) 1) := by
  rfl

/-- `discAlgebra` is closed in `C(Metric.closedBall (0 : ℂ) 1, ℂ)` with respect to the uniform
supremum topology, since uniform limits of holomorphic functions on the open unit disc remain
holomorphic. -/
theorem isClosed_discAlgebra :
    IsClosed (discAlgebra : Set C(Metric.closedBall (0 : ℂ) 1, ℂ)) := by
  refine IsSeqClosed.isClosed fun u f hu_mem hu_lim ↦ ?_
  rw [SetLike.mem_coe, mem_discAlgebra_iff]
  have hunif :
      TendstoUniformlyOn
        (fun n ↦ Function.extend Subtype.val (u n : Metric.closedBall (0 : ℂ) 1 → ℂ) 0)
        (Function.extend Subtype.val (f : Metric.closedBall (0 : ℂ) 1 → ℂ) 0)
        atTop (Metric.ball (0 : ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hu_lim ε hε with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
    rw [extend_closedUnitDisc_of_mem_ball f hz, extend_closedUnitDisc_of_mem_ball (u n) hz,
      dist_eq_norm]
    have hle : ‖(f - u n) ⟨z, Metric.ball_subset_closedBall hz⟩‖ ≤ ‖f - u n‖ :=
      (f - u n).norm_coe_le_norm _
    have hlt : ‖f - u n‖ < ε := by
      rw [← dist_eq_norm, dist_comm]
      exact hN n hn
    exact hle.trans_lt hlt
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n ↦ hu_mem n) Metric.isOpen_ball

instance instCompleteSpaceDiscAlgebra : CompleteSpace discAlgebra :=
  isClosed_discAlgebra.completeSpace_coe

/-- Coordinate monomials $z \mapsto z^k$ in `discAlgebra`. -/
noncomputable def discMonomial (k : ℕ) : discAlgebra :=
  ⟨⟨fun w : Metric.closedBall (0 : ℂ) 1 ↦ (w : ℂ) ^ k, continuous_subtype_val.pow k⟩, by
    rw [mem_discAlgebra_iff]
    refine (differentiableOn_id.pow k).congr fun z hz ↦ ?_
    rw [extend_closedUnitDisc_of_mem_ball _ hz]
    rfl⟩

@[simp, grind =]
theorem discMonomial_apply (k : ℕ) (w : Metric.closedBall (0 : ℂ) 1) :
    (discMonomial k : C(Metric.closedBall (0 : ℂ) 1, ℂ)) w = (w : ℂ) ^ k := by
  rfl

/-- Evaluation of a finite sum in `discAlgebra` at a point `w` of the closed unit disc. -/
private theorem coe_sum_discAlgebra_apply {ι : Type*} (s : Finset ι) (f : ι → discAlgebra)
    (w : Metric.closedBall (0 : ℂ) 1) :
    ((∑ i ∈ s, f i : discAlgebra) : C(Metric.closedBall (0 : ℂ) 1, ℂ)) w =
      ∑ i ∈ s, (f i : C(Metric.closedBall (0 : ℂ) 1, ℂ)) w := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Subalgebra.coe_add, ContinuousMap.add_apply, ih]

/-- The monomials `discMonomial k` ($k \in \mathbb{N}$) are linearly independent over `ℂ` in
`discAlgebra`. -/
theorem linearIndependent_discMonomial : LinearIndependent ℂ discMonomial := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci
  let s' : Finset ℕ := s.filter (fun k ↦ c k ≠ 0)
  have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  have hsum_eq : ∑ k ∈ s', c k • discMonomial k = 0 := by
    rw [← hc]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun k hks hk_not ↦ ?_
    have hck : c k = 0 := by
      by_contra hne
      exact hk_not (Finset.mem_filter.mpr ⟨hks, hne⟩)
    rw [hck, zero_smul]
  let m : ℕ := s'.min' hs'
  have hm_mem : m ∈ s' := Finset.min'_mem s' hs'
  have hcm_ne : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  let tSeq : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
  have ht_mem : ∀ n : ℕ, tSeq n ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    rw [Real.norm_of_nonneg hpos.le]
    have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (one_div_le_one_div_of_le zero_lt_one hden).trans_eq one_div_one
  have ht_ne : ∀ n : ℕ, tSeq n ≠ 0 := by
    intro n
    rw [Complex.ofReal_ne_zero]
    positivity
  have hfactor_zero : ∀ n : ℕ,
      c m + ∑ k ∈ s'.erase m, c k * (tSeq n) ^ (k - m) = 0 := by
    intro n
    let w : Metric.closedBall (0 : ℂ) 1 := ⟨tSeq n, ht_mem n⟩
    have heval : ((∑ k ∈ s', c k • discMonomial k : discAlgebra) :
        C(Metric.closedBall (0 : ℂ) 1, ℂ)) w = 0 := by
      rw [hsum_eq]
      rfl
    rw [coe_sum_discAlgebra_apply] at heval
    have hterm : ∀ k ∈ s',
        ((c k • discMonomial k : discAlgebra) : C(Metric.closedBall (0 : ℂ) 1, ℂ)) w =
          c k * (tSeq n) ^ k := by
      intro k _
      rw [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul, discMonomial_apply]
    rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hm_mem] at heval
    have hsplit : c m * (tSeq n) ^ m + ∑ k ∈ s'.erase m, c k * (tSeq n) ^ k =
        (tSeq n) ^ m * (c m + ∑ k ∈ s'.erase m, c k * (tSeq n) ^ (k - m)) := by
      rw [mul_add, mul_comm (c m) ((tSeq n) ^ m), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hmk : m ≤ k := Finset.min'_le s' k (Finset.mem_of_mem_erase hk)
      rw [mul_left_comm ((tSeq n) ^ m) (c k), ← pow_add, Nat.add_sub_of_le hmk]
    rw [hsplit] at heval
    exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero m (ht_ne n))
  have ht_lim : Tendsto tSeq atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hsum_lim :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ s'.erase m, c k * (tSeq n) ^ (k - m)) atTop (𝓝 (0 : ℂ)) := by
    refine tendsto_finset_sum_zero (s'.erase m) fun k hk ↦ ?_
    have hmk : m < k := lt_of_le_of_ne
      (Finset.min'_le s' k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk).symm
    have hsub_ne : k - m ≠ 0 := Nat.sub_ne_zero_of_lt hmk
    have hpow : Tendsto (fun n : ℕ ↦ (tSeq n) ^ (k - m)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [zero_pow hsub_ne] using ht_lim.pow (k - m)
    simpa only [mul_zero] using hpow.const_mul (c k)
  have hconst_lim :
      Tendsto (fun n : ℕ ↦ c m + ∑ k ∈ s'.erase m, c k * (tSeq n) ^ (k - m))
        atTop (𝓝 (c m)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsum_lim
  have hzero_lim :
      Tendsto (fun n : ℕ ↦ c m + ∑ k ∈ s'.erase m, c k * (tSeq n) ^ (k - m))
        atTop (𝓝 (0 : ℂ)) := by
    simpa only [hfactor_zero] using (tendsto_const_nhds (x := (0 : ℂ)))
  exact hcm_ne (tendsto_nhds_unique hconst_lim hzero_lim)

/-- The disc algebra `discAlgebra` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_discAlgebra : ¬ FiniteDimensional ℂ discAlgebra := by
  intro _
  let b := Module.Basis.sumExtend linearIndependent_discMonomial
  let _ : Fintype (ℕ ⊕ Module.Basis.sumExtendIndex linearIndependent_discMonomial) :=
    FiniteDimensional.fintypeBasisIndex b
  have hfin : Finite ℕ :=
    Finite.of_injective
      (Sum.inl : ℕ → ℕ ⊕ Module.Basis.sumExtendIndex linearIndependent_discMonomial)
      Sum.inl_injective
  exact Infinite.not_finite hfin

/-- Because `discAlgebra` is unital ($f = f \cdot 1$), its square submodule equals the entire
algebra: $A(\mathbb{D})^2 = A(\mathbb{D})$. -/
@[simp, grind =]
theorem squareSubmodule_discAlgebra_eq_top : squareSubmodule ℂ discAlgebra = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [← mul_one f]
  exact mul_mem_squareSubmodule f 1

/-- The quotient `discAlgebra ⧸ squareSubmodule ℂ discAlgebra` is trivial and therefore
finite-dimensional over `ℂ`. -/
theorem module_finite_quotient_squareSubmodule_discAlgebra :
    Module.Finite ℂ (discAlgebra ⧸ squareSubmodule ℂ discAlgebra) := by
  have hq0 : ∀ q : discAlgebra ⧸ squareSubmodule ℂ discAlgebra, q = 0 := by
    intro q
    refine Submodule.Quotient.induction_on _ q fun f ↦ ?_
    have hf : f ∈ squareSubmodule ℂ discAlgebra := by
      rw [squareSubmodule_discAlgebra_eq_top]
      trivial
    exact (Submodule.Quotient.mk_eq_zero _).mpr hf
  refine ⟨⟨∅, eq_top_iff.mpr fun q _ ↦ ?_⟩⟩
  rw [hq0 q]
  exact Submodule.zero_mem _

/-- Because $A(\mathbb{D})^2 = A(\mathbb{D})$, the disc algebra does not have the discontinuous
square annihilation property (DSAP). -/
theorem not_hasDSAP_discAlgebra : ¬ HasDSAP discAlgebra :=
  not_hasDSAP_of_squareSubmodule_eq_top squareSubmodule_discAlgebra_eq_top

/-! ### Subdisc supremum norms on $A(\mathbb{D})$ and infinitely many norm classes -/

/-- Closed subdisc $\{w \in \overline{\mathbb{D}} : \|w\| \le r\}$ inside
`Metric.closedBall (0 : ℂ) 1`. -/
private def closedSubdisc (r : ℝ) : Set (Metric.closedBall (0 : ℂ) 1) :=
  {w : Metric.closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ ≤ r}

private theorem zero_mem_closedSubdisc {r : ℝ} (hr0 : 0 ≤ r) :
    (⟨(0 : ℂ), Metric.mem_closedBall_self zero_le_one⟩ : Metric.closedBall (0 : ℂ) 1) ∈
      closedSubdisc r := by
  simp [closedSubdisc, hr0]

private theorem nonempty_closedSubdisc {r : ℝ} (hr0 : 0 ≤ r) :
    (closedSubdisc r).Nonempty :=
  ⟨_, zero_mem_closedSubdisc hr0⟩

private theorem isCompact_closedSubdisc (r : ℝ) : IsCompact (closedSubdisc r) :=
  (isClosed_Iic.preimage continuous_subtype_val.norm).isCompact

private theorem bddAbove_norm_image_closedSubdisc (r : ℝ) (f : discAlgebra) :
    BddAbove ((fun w : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 w‖) '' closedSubdisc r) :=
  ((isCompact_closedSubdisc r).image f.1.continuous.norm).bddAbove

private theorem nonempty_norm_image_closedSubdisc {r : ℝ} (hr0 : 0 ≤ r) (f : discAlgebra) :
    ((fun w : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 w‖) '' closedSubdisc r).Nonempty :=
  (nonempty_closedSubdisc hr0).image _

private theorem le_sSup_closedSubdisc (r : ℝ) (f : discAlgebra)
    {w : Metric.closedBall (0 : ℂ) 1} (hw : w ∈ closedSubdisc r) :
    ‖f.1 w‖ ≤ sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 u‖) '' closedSubdisc r) :=
  le_csSup (bddAbove_norm_image_closedSubdisc r f) (mem_image_of_mem _ hw)

private theorem sSup_closedSubdisc_nonneg {r : ℝ} (hr0 : 0 ≤ r) (f : discAlgebra) :
    0 ≤ sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 u‖) '' closedSubdisc r) :=
  (norm_nonneg _).trans (le_sSup_closedSubdisc r f (zero_mem_closedSubdisc hr0))

/-- Identity-theorem step for `discRadiusNorm`: if $f \in A(\mathbb{D})$ vanishes on
$\{w \in \overline{\mathbb{D}} : \|w\| \le r\}$ for $0 < r \le 1$, then $f = 0$ on all of
$\overline{\mathbb{D}}$. -/
private theorem eq_zero_of_sSup_closedSubdisc_eq_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {f : discAlgebra}
    (hf0 : sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 u‖) '' closedSubdisc r) = 0) :
    f = 0 := by
  let F : ℂ → ℂ := Function.extend Subtype.val (f.1 : Metric.closedBall (0 : ℂ) 1 → ℂ) 0
  have hdiff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := f.2
  have hana : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) :=
    hdiff.analyticOnNhd Metric.isOpen_ball
  have hev : F =ᶠ[𝓝 (0 : ℂ)] 0 := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball (0 : ℂ) r, Metric.ball_mem_nhds (0 : ℂ) hr0, fun z hz ↦ ?_⟩
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1 hz
    have hw_mem : (⟨z, Metric.ball_subset_closedBall hz1⟩ : Metric.closedBall (0 : ℂ) 1) ∈
        closedSubdisc r := by
      change ‖z‖ ≤ r
      exact (mem_ball_zero_iff.mp hz).le
    have hle : ‖f.1 ⟨z, Metric.ball_subset_closedBall hz1⟩‖ ≤ 0 :=
      (le_sSup_closedSubdisc r f hw_mem).trans_eq hf0
    dsimp only [F]
    rw [extend_closedUnitDisc_of_mem_ball f.1 hz1]
    exact norm_le_zero_iff.mp hle
  have heq_ball : EqOn F 0 (Metric.ball (0 : ℂ) 1) :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected
      (Metric.mem_ball_self zero_lt_one)
      hev
  apply Subtype.ext
  ext w
  have hw_norm : ‖(w : ℂ)‖ ≤ 1 := by
    have hprop : (w : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := w.2
    rwa [Metric.mem_closedBall, dist_zero_right] at hprop
  let scalePt : ℕ → Metric.closedBall (0 : ℂ) 1 := fun n ↦
    ⟨(((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * (w : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real]
      have hnonneg : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
      have hlt_one : (n : ℝ) / ((n : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      rw [Real.norm_of_nonneg hnonneg]
      calc
        ((n : ℝ) / ((n : ℝ) + 1)) * ‖(w : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul hlt_one.le hw_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1⟩
  have hscale_zero : ∀ n : ℕ, f.1 (scalePt n) = 0 := by
    intro n
    have hz_ball : ((scalePt n : Metric.closedBall (0 : ℂ) 1) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖(((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * (w : ℂ)‖ < 1
      rw [norm_mul, Complex.norm_real]
      have hnonneg : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
      have hlt_one : (n : ℝ) / ((n : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      rw [Real.norm_of_nonneg hnonneg]
      calc
        ((n : ℝ) / ((n : ℝ) + 1)) * ‖(w : ℂ)‖ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hw_norm hnonneg
        _ < 1 := by linarith
    have hval := heq_ball hz_ball
    dsimp only [F] at hval
    rwa [extend_closedUnitDisc_of_mem_ball f.1 hz_ball] at hval
  have hscale_lim : Tendsto scalePt atTop (𝓝 w) := by
    rw [tendsto_subtype_rng]
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      have hfun : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
          (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) := by
        ext n
        have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hden]
        ring
      rw [hfun]
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    have hcplx : Tendsto (fun n : ℕ ↦ (((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))
        atTop (𝓝 (1 : ℂ)) := by
      rw [← Complex.ofReal_one]
      exact (Complex.continuous_ofReal.tendsto 1).comp hratio
    simpa only [one_mul] using hcplx.mul_const (w : ℂ)
  have hlim_fw : Tendsto (fun n : ℕ ↦ f.1 (scalePt n)) atTop (𝓝 (f.1 w)) :=
    (f.1.continuous.tendsto w).comp hscale_lim
  have hlim_zero : Tendsto (fun n : ℕ ↦ f.1 (scalePt n)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [hscale_zero] using (tendsto_const_nhds (x := (0 : ℂ)))
  exact tendsto_nhds_unique hlim_fw hlim_zero

/-- The subdisc supremum algebra norm $p_r(f) = \sup_{\|w\| \le r} \|f(w)\|$ on `discAlgebra` for
$0 < r \le 1$. -/
noncomputable def discRadiusNorm (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    NonUnitalAlgebraNorm ℂ discAlgebra where
  toFun f :=
    sSup ((fun w : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 w‖) ''
      {w : Metric.closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ ≤ r})
  map_zero' := by
    change sSup ((fun w : Metric.closedBall (0 : ℂ) 1 ↦ ‖(0 : discAlgebra).1 w‖) ''
      closedSubdisc r) = 0
    apply le_antisymm
    · refine csSup_le (nonempty_norm_image_closedSubdisc hr0.le 0) ?_
      rintro _ ⟨w, _, rfl⟩
      simp
    · exact sSup_closedSubdisc_nonneg hr0.le 0
  add_le' f g := by
    refine csSup_le (nonempty_norm_image_closedSubdisc hr0.le (f + g)) ?_
    rintro _ ⟨w, hw, rfl⟩
    calc
      ‖(f + g).1 w‖ = ‖f.1 w + g.1 w‖ := rfl
      _ ≤ ‖f.1 w‖ + ‖g.1 w‖ := norm_add_le _ _
      _ ≤ sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 u‖) '' closedSubdisc r) +
          sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖g.1 u‖) '' closedSubdisc r) :=
        add_le_add (le_sSup_closedSubdisc r f hw) (le_sSup_closedSubdisc r g hw)
  neg' f := by
    congr 1
    ext t
    simp only [mem_image, Subalgebra.coe_neg, ContinuousMap.neg_apply, norm_neg]
  mul_le' f g := by
    refine csSup_le (nonempty_norm_image_closedSubdisc hr0.le (f * g)) ?_
    rintro _ ⟨w, hw, rfl⟩
    calc
      ‖(f * g).1 w‖ = ‖f.1 w * g.1 w‖ := rfl
      _ = ‖f.1 w‖ * ‖g.1 w‖ := norm_mul _ _
      _ ≤ sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 u‖) '' closedSubdisc r) *
          sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖g.1 u‖) '' closedSubdisc r) :=
        mul_le_mul (le_sSup_closedSubdisc r f hw) (le_sSup_closedSubdisc r g hw)
          (norm_nonneg _) (sSup_closedSubdisc_nonneg hr0.le f)
  eq_zero_of_map_eq_zero' _ hf0 := eq_zero_of_sSup_closedSubdisc_eq_zero hr0 hr1 hf0
  smul' c f := by
    apply le_antisymm
    · refine csSup_le (nonempty_norm_image_closedSubdisc hr0.le (c • f)) ?_
      rintro _ ⟨w, hw, rfl⟩
      calc
        ‖(c • f).1 w‖ = ‖c • f.1 w‖ := rfl
        _ = ‖c‖ * ‖f.1 w‖ := norm_smul c (f.1 w)
        _ ≤ ‖c‖ * sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 u‖) '' closedSubdisc r) :=
          mul_le_mul_of_nonneg_left (le_sSup_closedSubdisc r f hw) (norm_nonneg c)
    · rcases (isCompact_closedSubdisc r).exists_isMaxOn (nonempty_closedSubdisc hr0.le)
          f.1.continuous.norm.continuousOn with ⟨w₀, hw₀, hmax⟩
      have hsup_eq :
          sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 u‖) '' closedSubdisc r) =
            ‖f.1 w₀‖ := by
        apply le_antisymm
        · refine csSup_le (nonempty_norm_image_closedSubdisc hr0.le f) ?_
          rintro _ ⟨w, hw, rfl⟩
          exact hmax hw
        · exact le_sSup_closedSubdisc r f hw₀
      change ‖c‖ * sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 u‖) '' closedSubdisc r) ≤
        sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖(c • f).1 u‖) '' closedSubdisc r)
      rw [hsup_eq, ← norm_smul c (f.1 w₀)]
      exact le_sSup_closedSubdisc r (c • f) hw₀

theorem discRadiusNorm_def (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (f : discAlgebra) :
    discRadiusNorm r hr0 hr1 f =
      sSup ((fun w : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 w‖) ''
        {w : Metric.closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ ≤ r}) := by
  rfl

/-- Evaluating `discRadiusNorm r` on the monomial $z \mapsto z^k$ yields $r^k$. -/
@[simp, grind =]
theorem discRadiusNorm_discMonomial (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    discRadiusNorm r hr0 hr1 (discMonomial k) = r ^ k := by
  rw [discRadiusNorm_def]
  apply le_antisymm
  · refine csSup_le (nonempty_norm_image_closedSubdisc hr0.le (discMonomial k)) ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [discMonomial_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw k
  · let wr : Metric.closedBall (0 : ℂ) 1 := ⟨(r : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1⟩
    have hwr : wr ∈ closedSubdisc r := by
      change ‖(r : ℂ)‖ ≤ r
      rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hval : ‖(discMonomial k).1 wr‖ = r ^ k := by
      rw [discMonomial_apply, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [← hval]
    exact le_sSup_closedSubdisc r (discMonomial k) hwr

/-- At radius $r = 1$, `discRadiusNorm` coincides with the ambient supremum norm on
`discAlgebra`. -/
theorem discRadiusNorm_one :
    discRadiusNorm 1 zero_lt_one le_rfl =
      NonUnitalAlgebraNorm.ofNormedSpace ℂ discAlgebra := by
  ext f
  rw [discRadiusNorm_def, NonUnitalAlgebraNorm.ofNormedSpace_apply]
  apply le_antisymm
  · refine csSup_le (nonempty_norm_image_closedSubdisc zero_le_one f) ?_
    rintro _ ⟨w, _, rfl⟩
    exact f.1.norm_coe_le_norm w
  · change ‖f.1‖ ≤ sSup ((fun u : Metric.closedBall (0 : ℂ) 1 ↦ ‖f.1 u‖) '' closedSubdisc 1)
    rw [f.1.norm_le (sSup_closedSubdisc_nonneg zero_le_one f)]
    intro w
    have hw : w ∈ closedSubdisc 1 := by
      have hprop : (w : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := w.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hprop
    exact le_sSup_closedSubdisc 1 f hw

/-- Monotonicity of `discRadiusNorm`: if $r_1 \le r_2$, then $p_{r_1}(f) \le p_{r_2}(f)$ for all
$f \in A(\mathbb{D})$, so $p_{r_1}$ is dominated by $p_{r_2}$. -/
theorem dominates_discRadiusNorm_of_le {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≤ 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1) (hle : r₁ ≤ r₂) :
    (discRadiusNorm r₁ hr₁0 hr₁1).Dominates (discRadiusNorm r₂ hr₂0 hr₂1) := by
  rw [NonUnitalAlgebraNorm.dominates_def]
  refine ⟨1, one_pos, fun f ↦ ?_⟩
  rw [one_mul, discRadiusNorm_def, discRadiusNorm_def]
  refine csSup_le (nonempty_norm_image_closedSubdisc hr₁0.le f) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact le_sSup_closedSubdisc r₂ f (hw.trans hle)

/-- Strict radius separation refutes reverse dominance: if $r_1 < r_2$, then $p_{r_2}$ is not
dominated by $p_{r_1}$ on `discAlgebra`. -/
theorem not_dominates_discRadiusNorm_of_lt {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≤ 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1) (hlt : r₁ < r₂) :
    ¬ (discRadiusNorm r₂ hr₂0 hr₂1).Dominates (discRadiusNorm r₁ hr₁0 hr₁1) := by
  refine NonUnitalAlgebraNorm.not_dominates_of_forall_exists_lt fun C _ ↦ ?_
  have hgt : 1 < r₂ / r₁ := (one_lt_div hr₁0).mpr hlt
  rcases (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt) (C + 1)).exists with
    ⟨k, hk⟩
  refine ⟨discMonomial k, ?_⟩
  rw [discRadiusNorm_discMonomial, discRadiusNorm_discMonomial]
  have hlt_ratio : C < r₂ ^ k / r₁ ^ k := by
    rw [← div_pow]
    linarith
  rwa [lt_div_iff₀ (pow_pos hr₁0 k)] at hlt_ratio

/-- Subdisc supremum norms at distinct radii $r_1 \ne r_2$ in $(0, 1]$ induce distinct topologies
on `discAlgebra`. -/
theorem not_sameTopology_discRadiusNorm_of_ne {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≤ 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1) (hne : r₁ ≠ r₂) :
    ¬ (discRadiusNorm r₁ hr₁0 hr₁1).SameTopology (discRadiusNorm r₂ hr₂0 hr₂1) := by
  intro hsame
  rcases NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hsame with ⟨h12, h21⟩
  rcases hne.lt_or_gt with hlt | hgt
  · exact not_dominates_discRadiusNorm_of_lt hr₁0 hr₁1 hr₂0 hr₂1 hlt h21
  · exact not_dominates_discRadiusNorm_of_lt hr₂0 hr₂1 hr₁0 hr₁1 hgt h12

/-- Every subdisc supremum norm `discRadiusNorm r` with $0 < r < 1$ is incomplete, by Banach's
two-norm theorem against the complete ambient supremum norm on `discAlgebra`. -/
theorem not_isComplete_discRadiusNorm_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ (discRadiusNorm r hr0 hr1.le).IsComplete := by
  intro hcomp
  have hamb_comp : (NonUnitalAlgebraNorm.ofNormedSpace ℂ discAlgebra).IsComplete :=
    NonUnitalAlgebraNorm.isComplete_ofNormedSpace_iff.mpr inferInstance
  have hdom : (discRadiusNorm r hr0 hr1.le).Dominates
      (NonUnitalAlgebraNorm.ofNormedSpace ℂ discAlgebra) := by
    rw [← discRadiusNorm_one]
    exact dominates_discRadiusNorm_of_le hr0 hr1.le zero_lt_one le_rfl hr1.le
  have hsame := sameTopology_of_isComplete_of_dominates hcomp hamb_comp hdom
  rw [← discRadiusNorm_one] at hsame
  exact not_sameTopology_discRadiusNorm_of_ne hr0 hr1.le zero_lt_one le_rfl hr1.ne hsame

/-- Countable family of subdisc supremum norms $p_n = p_{1/(n+2)}$ on `discAlgebra`. -/
noncomputable def discRadiusSeqNorm (n : ℕ) : NonUnitalAlgebraNorm ℂ discAlgebra :=
  discRadiusNorm (1 / ((n : ℝ) + 2)) (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))

@[simp, grind =]
theorem discRadiusSeqNorm_discMonomial (n k : ℕ) :
    discRadiusSeqNorm n (discMonomial k) = (1 / ((n : ℝ) + 2)) ^ k :=
  discRadiusNorm_discMonomial _ _ _ k

/-- The norms `discRadiusSeqNorm n` ($n \in \mathbb{N}$) are pairwise topologically inequivalent on
`discAlgebra`. -/
theorem pairwise_not_sameTopology_discRadiusSeqNorm :
    Pairwise (fun m n ↦ ¬ (discRadiusSeqNorm m).SameTopology (discRadiusSeqNorm n)) := by
  intro m n hmn
  refine not_sameTopology_discRadiusNorm_of_ne _ _ _ _ fun hrad ↦ hmn ?_
  have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := by
    have hinv := congrArg Inv.inv hrad
    simpa only [one_div, inv_inv] using hinv
  exact Nat.cast_injective (add_right_cancel heq)

/-- The disc algebra admits a sequence of pairwise topologically inequivalent incomplete algebra
norms, none of which is topologically equivalent to the ambient supremum norm. -/
theorem exists_pairwise_not_sameTopology_discAlgebra :
    ∃ p : ℕ → NonUnitalAlgebraNorm ℂ discAlgebra,
      Pairwise (fun m n ↦ ¬ (p m).SameTopology (p n)) ∧
      ∀ n, ¬ (p n).SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ discAlgebra) ∧
        ¬ (p n).IsComplete := by
  refine ⟨discRadiusSeqNorm, pairwise_not_sameTopology_discRadiusSeqNorm, fun n ↦ ?_⟩
  have hr1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨?_, not_isComplete_discRadiusNorm_of_lt_one _ hr1⟩
  rw [← discRadiusNorm_one]
  exact not_sameTopology_discRadiusNorm_of_ne _ _ zero_lt_one le_rfl hr1.ne

/-- The set of topological equivalence classes of algebra norms on the disc algebra `discAlgebra` is
infinite. -/
theorem infinite_algebraNormClass_discAlgebra :
    Infinite (AlgebraNormClass ℂ discAlgebra) := by
  refine Infinite.of_injective (fun n : ℕ ↦ (discRadiusSeqNorm n).toClass) fun m n hmn ↦ ?_
  by_contra hne
  exact pairwise_not_sameTopology_discRadiusSeqNorm hne
    (NonUnitalAlgebraNorm.toClass_eq_iff.mp hmn)

/-- Counterexample to the converse of the infinite-codimension criterion: there exists an
infinite-dimensional unital commutative complex Banach algebra (namely `DiscAlgebra`) whose square
subalgebra equals the whole algebra (hence has finite codimension and fails DSAP), yet still admits
infinitely many topological equivalence classes of algebra norms. -/
theorem exists_unital_infinite_algebraNormClass_and_finite_codim :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra ℂ A) (_ : CompleteSpace A),
      ¬ FiniteDimensional ℂ A ∧
      squareSubmodule ℂ A = ⊤ ∧
      Module.Finite ℂ (A ⧸ squareSubmodule ℂ A) ∧
      ¬ HasDSAP A ∧
      Infinite (AlgebraNormClass ℂ A) :=
  ⟨DiscAlgebra, inferInstance, inferInstance, inferInstance,
    not_finiteDimensional_discAlgebra,
    squareSubmodule_discAlgebra_eq_top,
    module_finite_quotient_squareSubmodule_discAlgebra,
    not_hasDSAP_discAlgebra,
    infinite_algebraNormClass_discAlgebra⟩

end DiscAlgebra

end Papers.arxiv_2602_16404
