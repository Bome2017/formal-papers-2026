module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Papers.arxiv_2602_00967.PowerSeriesFrechet
public import TauCeti.Analysis.LocallyConvex.CompactInductiveLimit
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# LF-Space Structure on Multivariate Polynomials, Sequential Convergence, and Strong Duality

This module formalizes the locally convex inductive-limit (LF-space) topology on the multivariate
polynomial algebra $\mathbb{K}[x_1,\dots,x_n]$, its finite-dimensional normed degree stages,
von Neumann boundedness regularity, the characterization of sequential convergence, and the
algebraic and strong-dual topological linear isomorphisms with the Fréchet space
$\mathbb{K}[[x_1,\dots,x_n]]$ of formal power series from Subsection 2.2 (Part II) of
Philipp J. di Dio, *"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$
and $K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_00967.MvPolynomialLF`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.ofMvPolynomial`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.totalDegree`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.coeff`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.toMvPolynomialLinearEquiv`: carrier and algebraic API
  for $\mathbb{K}[x_1,\dots,x_n]$ equipped (for `[RCLike 𝕜]`) with its LF-space topology.
* `Papers.arxiv_2602_00967.MvPolynomialLF.Stage`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.Stage.coeffLinearIsometryEquiv`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.stageBondingCLM`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.isWeaklyCompact_stageBondingCLM`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.stageInclCLM`: finite-dimensional normed total-degree
  stages, bonding maps, and continuous stage inclusions.
* `Papers.arxiv_2602_00967.MvPolynomialLF.continuous_linearMap_iff`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.isVonNBounded_iff_exists_stage_ball`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.tendsto_atTop_nhds_iff`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.tendsto_ofMvPolynomial_atTop_nhds_iff`: universal
  property of the LF topology, regularity of bounded sets, and sequential convergence criterion.
* `Papers.arxiv_2602_00967.MvPolynomialLF.pairingCLM`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.coeffCLM`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.dualLinearEquivMvPowerSeries`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.dualLinearEquivMvPowerSeriesComplex`,
  `Papers.arxiv_2602_00967.MvPolynomialLF.strongDualContinuousLinearEquivMvPowerSeries`:
  continuous and strong-dual topological linear isomorphisms between `MvPolynomialLF n 𝕜` and
  `MvPowerSeries (Fin n) 𝕜`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`):

* Subsection 2.2, lines 269–273: `MvPolynomialLF`, `MvPolynomialLF.Stage`,
  `MvPolynomialLF.isVonNBounded_iff_exists_stage_ball`,
  `MvPolynomialLF.tendsto_atTop_nhds_iff`,
  `MvPolynomialLF.tendsto_ofMvPolynomial_atTop_nhds_iff`.
* Subsection 2.2, lines 275–286: `MvPolynomialLF.pairingCLM`,
  `MvPolynomialLF.dualLinearEquivMvPowerSeries`,
  `MvPolynomialLF.dualLinearEquivMvPowerSeriesComplex`,
  `MvPolynomialLF.strongDualContinuousLinearEquivMvPowerSeries`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open Filter Set Topology TopologicalSpace
open scoped BigOperators MvPowerSeries.WithPiTopology NNReal

/-- Type carrier for the polynomial algebra $\mathbb{K}[x_1, \dots, x_n]$ equipped (when
`[RCLike 𝕜]`) with its locally convex inductive-limit (LF-space) topology induced by the
finite-dimensional stages `MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d` ($d \in \mathbb{N}$). -/
@[ext]
structure MvPolynomialLF (n : ℕ) (𝕜 : Type*) [CommSemiring 𝕜] where
  /-- The underlying multivariate polynomial in `MvPolynomial (Fin n) 𝕜`. -/
  toMvPolynomial : MvPolynomial (Fin n) 𝕜

namespace MvPolynomialLF

section AlgebraicAPI

variable {n : ℕ} {𝕜 : Type*}

/-- Construct an element of `MvPolynomialLF n 𝕜` from a multivariate polynomial in
`MvPolynomial (Fin n) 𝕜`. -/
def ofMvPolynomial [CommSemiring 𝕜] (p : MvPolynomial (Fin n) 𝕜) : MvPolynomialLF n 𝕜 := ⟨p⟩

/-- Definitional expansion of `ofMvPolynomial`. -/
theorem ofMvPolynomial_def [CommSemiring 𝕜] (p : MvPolynomial (Fin n) 𝕜) :
    ofMvPolynomial p = ⟨p⟩ := by rfl

@[simp, grind =]
theorem toMvPolynomial_ofMvPolynomial [CommSemiring 𝕜] (p : MvPolynomial (Fin n) 𝕜) :
    (ofMvPolynomial p).toMvPolynomial = p := by rfl

@[simp, grind =]
theorem ofMvPolynomial_toMvPolynomial [CommSemiring 𝕜] (p : MvPolynomialLF n 𝕜) :
    ofMvPolynomial p.toMvPolynomial = p := by rfl

@[simp]
theorem ofMvPolynomial_inj [CommSemiring 𝕜] {p q : MvPolynomial (Fin n) 𝕜} :
    ofMvPolynomial p = ofMvPolynomial q ↔ p = q :=
  ⟨fun h ↦ by simpa using congrArg MvPolynomialLF.toMvPolynomial h, congrArg ofMvPolynomial⟩

/-- Coercion from `MvPolynomialLF n 𝕜` to `MvPolynomial (Fin n) 𝕜`. -/
instance instCoeOut [CommSemiring 𝕜] : CoeOut (MvPolynomialLF n 𝕜) (MvPolynomial (Fin n) 𝕜) :=
  ⟨MvPolynomialLF.toMvPolynomial⟩

/-- Total degree of an element of `MvPolynomialLF n 𝕜`. -/
def totalDegree [CommSemiring 𝕜] (p : MvPolynomialLF n 𝕜) : ℕ := p.toMvPolynomial.totalDegree

/-- Definitional expansion of `MvPolynomialLF.totalDegree`. -/
theorem totalDegree_def [CommSemiring 𝕜] (p : MvPolynomialLF n 𝕜) :
    p.totalDegree = p.toMvPolynomial.totalDegree := by rfl

@[simp, grind =]
theorem totalDegree_ofMvPolynomial [CommSemiring 𝕜] (p : MvPolynomial (Fin n) 𝕜) :
    (ofMvPolynomial p).totalDegree = p.totalDegree := by rfl

@[simp, grind =]
theorem totalDegree_mk [CommSemiring 𝕜] (p : MvPolynomial (Fin n) 𝕜) :
    (⟨p⟩ : MvPolynomialLF n 𝕜).totalDegree = p.totalDegree := by rfl

/-- Multi-index coefficient `p.coeff α` of `p : MvPolynomialLF n 𝕜`. -/
def coeff [CommSemiring 𝕜] (p : MvPolynomialLF n 𝕜) (α : Fin n →₀ ℕ) : 𝕜 :=
  p.toMvPolynomial.coeff α

/-- Definitional expansion of `MvPolynomialLF.coeff`. -/
theorem coeff_def [CommSemiring 𝕜] (p : MvPolynomialLF n 𝕜) (α : Fin n →₀ ℕ) :
    p.coeff α = p.toMvPolynomial.coeff α := by rfl

@[simp, grind =]
theorem coeff_ofMvPolynomial [CommSemiring 𝕜] (p : MvPolynomial (Fin n) 𝕜) (α : Fin n →₀ ℕ) :
    (ofMvPolynomial p).coeff α = p.coeff α := by rfl

@[simp, grind =]
theorem coeff_mk [CommSemiring 𝕜] (p : MvPolynomial (Fin n) 𝕜) (α : Fin n →₀ ℕ) :
    (⟨p⟩ : MvPolynomialLF n 𝕜).coeff α = p.coeff α := by rfl

/-- Additive commutative monoid structure on `MvPolynomialLF n 𝕜`. -/
instance instAddCommMonoid [CommSemiring 𝕜] : AddCommMonoid (MvPolynomialLF n 𝕜) :=
  Equiv.addCommMonoid ⟨MvPolynomialLF.toMvPolynomial, MvPolynomialLF.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `MvPolynomialLF n 𝕜` over a commutative ring. -/
instance instAddCommGroup [CommRing 𝕜] : AddCommGroup (MvPolynomialLF n 𝕜) :=
  Equiv.addCommGroup ⟨MvPolynomialLF.toMvPolynomial, MvPolynomialLF.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Module structure on `MvPolynomialLF n 𝕜` over any scalar semiring acting on
`MvPolynomial (Fin n) 𝕜`. -/
instance instModule {R : Type*} [Semiring R] [CommSemiring 𝕜]
    [Module R (MvPolynomial (Fin n) 𝕜)] : Module R (MvPolynomialLF n 𝕜) where
  smul c p := ⟨c • p.toMvPolynomial⟩
  one_smul p := MvPolynomialLF.ext (one_smul R p.toMvPolynomial)
  mul_smul c₁ c₂ p := MvPolynomialLF.ext (mul_smul c₁ c₂ p.toMvPolynomial)
  smul_zero c := MvPolynomialLF.ext (smul_zero c)
  smul_add c p q := MvPolynomialLF.ext (smul_add c p.toMvPolynomial q.toMvPolynomial)
  add_smul c₁ c₂ p := MvPolynomialLF.ext (add_smul c₁ c₂ p.toMvPolynomial)
  zero_smul p := MvPolynomialLF.ext (zero_smul R p.toMvPolynomial)

/-- Scalar tower compatibility on `MvPolynomialLF n 𝕜`. -/
instance instIsScalarTower {R S : Type*} [Semiring R] [Semiring S] [CommSemiring 𝕜] [SMul R S]
    [Module R (MvPolynomial (Fin n) 𝕜)] [Module S (MvPolynomial (Fin n) 𝕜)]
    [IsScalarTower R S (MvPolynomial (Fin n) 𝕜)] :
    IsScalarTower R S (MvPolynomialLF n 𝕜) :=
  ⟨fun r s p ↦ MvPolynomialLF.ext (smul_assoc r s p.toMvPolynomial)⟩

@[simp]
theorem toMvPolynomial_zero [CommSemiring 𝕜] :
    (0 : MvPolynomialLF n 𝕜).toMvPolynomial = 0 := by rfl

@[simp]
theorem toMvPolynomial_add [CommSemiring 𝕜] (p q : MvPolynomialLF n 𝕜) :
    (p + q).toMvPolynomial = p.toMvPolynomial + q.toMvPolynomial := by rfl

@[simp]
theorem toMvPolynomial_neg [CommRing 𝕜] (p : MvPolynomialLF n 𝕜) :
    (-p).toMvPolynomial = -p.toMvPolynomial := by rfl

@[simp]
theorem toMvPolynomial_sub [CommRing 𝕜] (p q : MvPolynomialLF n 𝕜) :
    (p - q).toMvPolynomial = p.toMvPolynomial - q.toMvPolynomial := by rfl

@[simp]
theorem toMvPolynomial_smul {R : Type*} [Semiring R] [CommSemiring 𝕜]
    [Module R (MvPolynomial (Fin n) 𝕜)] (c : R) (p : MvPolynomialLF n 𝕜) :
    (c • p).toMvPolynomial = c • p.toMvPolynomial := by rfl

@[simp]
theorem ofMvPolynomial_zero [CommSemiring 𝕜] :
    ofMvPolynomial (0 : MvPolynomial (Fin n) 𝕜) = 0 := by rfl

@[simp]
theorem ofMvPolynomial_add [CommSemiring 𝕜] (p q : MvPolynomial (Fin n) 𝕜) :
    ofMvPolynomial (p + q) = ofMvPolynomial p + ofMvPolynomial q := by rfl

@[simp]
theorem ofMvPolynomial_neg [CommRing 𝕜] (p : MvPolynomial (Fin n) 𝕜) :
    ofMvPolynomial (-p) = -ofMvPolynomial p := by rfl

@[simp]
theorem ofMvPolynomial_sub [CommRing 𝕜] (p q : MvPolynomial (Fin n) 𝕜) :
    ofMvPolynomial (p - q) = ofMvPolynomial p - ofMvPolynomial q := by rfl

@[simp]
theorem ofMvPolynomial_smul {R : Type*} [Semiring R] [CommSemiring 𝕜]
    [Module R (MvPolynomial (Fin n) 𝕜)] (c : R) (p : MvPolynomial (Fin n) 𝕜) :
    ofMvPolynomial (c • p) = c • ofMvPolynomial p := by rfl

/-- Canonical $\mathbb{K}$-linear equivalence between `MvPolynomialLF n 𝕜` and
`MvPolynomial (Fin n) 𝕜`. -/
def toMvPolynomialLinearEquiv (n : ℕ) (𝕜 : Type*) [CommSemiring 𝕜] :
    MvPolynomialLF n 𝕜 ≃ₗ[𝕜] MvPolynomial (Fin n) 𝕜 where
  toFun := MvPolynomialLF.toMvPolynomial
  invFun := ofMvPolynomial
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toMvPolynomialLinearEquiv_apply [CommSemiring 𝕜] (p : MvPolynomialLF n 𝕜) :
    toMvPolynomialLinearEquiv n 𝕜 p = p.toMvPolynomial := by rfl

@[simp, grind =]
theorem toMvPolynomialLinearEquiv_symm_apply [CommSemiring 𝕜] (p : MvPolynomial (Fin n) 𝕜) :
    (toMvPolynomialLinearEquiv n 𝕜).symm p = ofMvPolynomial p := by rfl

@[simp]
theorem toMvPolynomial_sum {ι : Type*} [CommSemiring 𝕜] (s : Finset ι)
    (f : ι → MvPolynomialLF n 𝕜) :
    (∑ i ∈ s, f i).toMvPolynomial = ∑ i ∈ s, (f i).toMvPolynomial :=
  map_sum (toMvPolynomialLinearEquiv n 𝕜) f s

@[simp]
theorem ofMvPolynomial_sum {ι : Type*} [CommSemiring 𝕜] (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) 𝕜) :
    ofMvPolynomial (∑ i ∈ s, f i) = ∑ i ∈ s, ofMvPolynomial (f i) :=
  map_sum (toMvPolynomialLinearEquiv n 𝕜).symm f s

end AlgebraicAPI

section NormedDegreeStages

/-- Finite-dimensional normed stage carrier wrapping `MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d`
with the supremum coefficient norm $\sup_{\lvert\alpha\rvert \le d} \lVert p_\alpha\rVert$. -/
@[ext]
structure Stage (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] (d : ℕ) where
  /-- Underlying degree-bounded polynomial in `MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d`. -/
  val : MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d

section StageAlgebra

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] {d : ℕ}

/-- Additive commutative group structure on `MvPolynomialLF.Stage n 𝕜 d`. -/
instance Stage.instAddCommGroup : AddCommGroup (Stage n 𝕜 d) :=
  Equiv.addCommGroup ⟨Stage.val, Stage.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Module structure on `MvPolynomialLF.Stage n 𝕜 d` over any scalar ring acting on
`MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d`. -/
instance Stage.instModule {R : Type*} [Semiring R]
    [Module R (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d)] :
    Module R (Stage n 𝕜 d) where
  smul c x := ⟨c • x.val⟩
  one_smul x := Stage.ext (one_smul R x.val)
  mul_smul c₁ c₂ x := Stage.ext (mul_smul c₁ c₂ x.val)
  smul_zero c := Stage.ext (smul_zero c)
  smul_add c x y := Stage.ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := Stage.ext (add_smul c₁ c₂ x.val)
  zero_smul x := Stage.ext (zero_smul R x.val)

/-- Scalar tower compatibility on `MvPolynomialLF.Stage n 𝕜 d`. -/
instance Stage.instIsScalarTower {R S : Type*} [Semiring R] [Semiring S] [SMul R S]
    [Module R (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d)]
    [Module S (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d)]
    [IsScalarTower R S (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d)] :
    IsScalarTower R S (Stage n 𝕜 d) :=
  ⟨fun r s x ↦ Stage.ext (smul_assoc r s x.val)⟩

variable (n 𝕜 d) in
/-- Canonical $\mathbb{K}$-linear equivalence between `Stage n 𝕜 d` and
`MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d`. -/
def Stage.equivRestrictTotalDegree :
    Stage n 𝕜 d ≃ₗ[𝕜] MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d where
  toFun := Stage.val
  invFun := Stage.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem Stage.equivRestrictTotalDegree_apply (x : Stage n 𝕜 d) :
    Stage.equivRestrictTotalDegree n 𝕜 d x = x.val := by rfl

/-- Support of any polynomial in `MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d` lies in
`multiIndexIic n d`. -/
theorem support_subset_multiIndexIic_of_mem_restrictTotalDegree
    {p : MvPolynomial (Fin n) 𝕜} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d) :
    p.support ⊆ multiIndexIic n d := fun _ hα ↦
  mem_multiIndexIic_iff.mpr
    ((Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hα).trans
      ((MvPolynomial.mem_restrictTotalDegree (Fin n) d p).mp hp))

variable (n 𝕜 d) in
/-- Canonical $\mathbb{K}$-linear equivalence between `Stage n 𝕜 d` and functions on
`multiIndexIic n d`. -/
def Stage.coeffEquiv : Stage n 𝕜 d ≃ₗ[𝕜] (multiIndexIic n d → 𝕜) where
  toFun x α := x.val.1.coeff α.1
  invFun c := ⟨⟨∑ α : multiIndexIic n d, MvPolynomial.monomial α.1 (c α),
    (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d).sum_mem fun α _ ↦
      (MvPolynomial.mem_restrictTotalDegree (Fin n) d _).mpr
        ((MvPolynomial.totalDegree_monomial_le α.1 (c α)).trans
          (mem_multiIndexIic_iff.mp α.2))⟩⟩
  left_inv x := by
    ext : 2
    apply MvPolynomial.ext
    intro β
    rw [MvPolynomial.coeff_sum]
    by_cases hβ : β ∈ multiIndexIic n d
    · rw [Finset.sum_eq_single ⟨β, hβ⟩
        (fun γ _ hγβ ↦ by
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
          exact fun h ↦ (hγβ (Subtype.ext h)).elim)
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simp
    · rw [Finset.sum_eq_zero fun γ _ ↦ by
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
        exact fun h ↦ (hβ (h ▸ γ.2)).elim]
      exact (MvPolynomial.notMem_support_iff.mp fun hm ↦
        hβ (support_subset_multiIndexIic_of_mem_restrictTotalDegree x.val.2 hm)).symm
  right_inv c := by
    funext α
    dsimp only
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α
      (fun γ _ hγα ↦ by
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
        exact fun h ↦ (hγα (Subtype.ext h)).elim)
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    simp
  map_add' x y := by
    ext α
    change (x.val.1 + y.val.1).coeff α.1 = x.val.1.coeff α.1 + y.val.1.coeff α.1
    simp
  map_smul' r x := by
    ext α
    change (r • x.val.1).coeff α.1 = r * x.val.1.coeff α.1
    rw [MvPolynomial.coeff_smul, smul_eq_mul]

@[simp, grind =]
theorem Stage.coeffEquiv_apply (x : Stage n 𝕜 d) (α : multiIndexIic n d) :
    Stage.coeffEquiv n 𝕜 d x α = x.val.1.coeff α.1 := by rfl

variable (n 𝕜 d) in
/-- Stage inclusion `Stage n 𝕜 d →ₗ[𝕜] MvPolynomialLF n 𝕜`. -/
def stageInclLinearMap : Stage n 𝕜 d →ₗ[𝕜] MvPolynomialLF n 𝕜 where
  toFun x := ofMvPolynomial x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem stageInclLinearMap_apply (x : Stage n 𝕜 d) :
    stageInclLinearMap n 𝕜 d x = ofMvPolynomial x.val.1 := by rfl

end StageAlgebra

section StageNormed

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Supremum coefficient norm on `MvPolynomialLF.Stage n 𝕜 d`, pulled back along
`Stage.coeffEquiv`. -/
instance Stage.instNormedAddCommGroup : NormedAddCommGroup (Stage n 𝕜 d) :=
  NormedAddCommGroup.induced (Stage n 𝕜 d) (multiIndexIic n d → 𝕜)
    (Stage.coeffEquiv n 𝕜 d).toAddMonoidHom (Stage.coeffEquiv n 𝕜 d).injective

/-- Normed vector space structure on `MvPolynomialLF.Stage n 𝕜 d` over any normed scalar field `R`
acting compatibly on `MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d`. -/
instance Stage.instNormedSpace {R : Type*} [NormedField R] [NormedSpace R 𝕜]
    [Module R (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d)]
    [IsScalarTower R 𝕜 (MvPolynomial.restrictTotalDegree (Fin n) 𝕜 d)] :
    NormedSpace R (Stage n 𝕜 d) where
  norm_smul_le r x := by
    change ‖Stage.coeffEquiv n 𝕜 d (r • x)‖ ≤ ‖r‖ * ‖Stage.coeffEquiv n 𝕜 d x‖
    have hr : r • x = (r • (1 : 𝕜)) • x := (smul_one_smul 𝕜 r x).symm
    rw [hr, map_smul, norm_smul, norm_smul, norm_one, mul_one]

/-- Norm on `Stage n 𝕜 d` equals the supremum norm of `Stage.coeffEquiv n 𝕜 d x`. -/
theorem Stage.norm_eq_norm_coeffEquiv (x : Stage n 𝕜 d) :
    ‖x‖ = ‖Stage.coeffEquiv n 𝕜 d x‖ := by rfl

variable (n 𝕜 d) in
/-- `Stage.coeffEquiv` as a linear isometry equivalence onto `(multiIndexIic n d → 𝕜)`. -/
def Stage.coeffLinearIsometryEquiv :
    Stage n 𝕜 d ≃ₗᵢ[𝕜] (multiIndexIic n d → 𝕜) :=
  { Stage.coeffEquiv n 𝕜 d with norm_map' _ := rfl }

/-- Each degree stage `Stage n 𝕜 d` is finite-dimensional over `𝕜`. -/
instance Stage.instFiniteDimensional : FiniteDimensional 𝕜 (Stage n 𝕜 d) :=
  Module.Finite.equiv (Stage.coeffEquiv n 𝕜 d).symm

/-- Each degree stage `Stage n 𝕜 d` is complete. -/
instance Stage.instCompleteSpace : CompleteSpace (Stage n 𝕜 d) :=
  FiniteDimensional.completeSpace 𝕜 (Stage n 𝕜 d)

variable (n 𝕜 d) in
/-- Continuous linear bonding map `Stage n 𝕜 d →L[𝕜] Stage n 𝕜 (d + 1)` given by degree-stage
inclusion. -/
def stageBondingCLM : Stage n 𝕜 d →L[𝕜] Stage n 𝕜 (d + 1) :=
  LinearMap.mkContinuous
    { toFun x := Stage.mk ⟨x.val.1, (MvPolynomial.mem_restrictTotalDegree (Fin n) (d + 1) _).mpr
        (((MvPolynomial.mem_restrictTotalDegree (Fin n) d _).mp x.val.2).trans (Nat.le_succ d))⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun x ↦ by
      rw [one_mul, Stage.norm_eq_norm_coeffEquiv, Stage.norm_eq_norm_coeffEquiv,
        pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro α
      by_cases hα : α.1 ∈ multiIndexIic n d
      · exact norm_le_pi_norm (Stage.coeffEquiv n 𝕜 d x) ⟨α.1, hα⟩
      · have h0 : x.val.1.coeff α.1 = 0 := MvPolynomial.notMem_support_iff.mp fun hm ↦
          hα (support_subset_multiIndexIic_of_mem_restrictTotalDegree x.val.2 hm)
        change ‖x.val.1.coeff α.1‖ ≤ _
        rw [h0, norm_zero]
        exact norm_nonneg _

@[simp, grind =]
theorem stageBondingCLM_val (x : Stage n 𝕜 d) :
    (stageBondingCLM n 𝕜 d x).val.1 = x.val.1 := by rfl

variable (n 𝕜 d) in
/-- Every degree-stage bonding map `stageBondingCLM n 𝕜 d` is weakly compact because the stages are
finite-dimensional over `[RCLike 𝕜]`. -/
theorem isWeaklyCompact_stageBondingCLM : (stageBondingCLM n 𝕜 d).IsWeaklyCompact := by
  have hid : IsCompactOperator (_root_.id : Stage n 𝕜 (d + 1) → Stage n 𝕜 (d + 1)) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).mpr inferInstance
  exact (IsCompactOperator.isWeaklyCompact
    (T := ContinuousLinearMap.id 𝕜 (Stage n 𝕜 (d + 1))) hid).comp_clm (stageBondingCLM n 𝕜 d)

variable (n 𝕜 d) in
/-- Real-scalar restriction of the stage inclusions generating the LF topology on
`MvPolynomialLF n 𝕜`. -/
def stageGenerator : Stage n 𝕜 d →ₗ[ℝ] MvPolynomialLF n 𝕜 :=
  (stageInclLinearMap n 𝕜 d).restrictScalars ℝ

end StageNormed

end NormedDegreeStages

section LFTopology

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The genuine LF-space topology on `MvPolynomialLF n 𝕜` as the final locally convex real vector
topology of the finite-dimensional normed degree stages `Stage n 𝕜 d` ($d \in \mathbb{N}$). -/
instance instTopologicalSpace : TopologicalSpace (MvPolynomialLF n 𝕜) :=
  TauCeti.finalLocallyConvexTopology (stageGenerator n 𝕜)

/-- Topological additive group structure on `MvPolynomialLF n 𝕜`. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (MvPolynomialLF n 𝕜) :=
  inferInstanceAs <| @IsTopologicalAddGroup (MvPolynomialLF n 𝕜)
    (TauCeti.finalLocallyConvexTopology (stageGenerator n 𝕜)) _

/-- Real scalar multiplication on `MvPolynomialLF n 𝕜` is continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (MvPolynomialLF n 𝕜) :=
  inferInstanceAs <| @ContinuousSMul ℝ (MvPolynomialLF n 𝕜) _ _
    (TauCeti.finalLocallyConvexTopology (stageGenerator n 𝕜))

/-- `MvPolynomialLF n 𝕜` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (MvPolynomialLF n 𝕜) :=
  inferInstanceAs <| @LocallyConvexSpace ℝ (MvPolynomialLF n 𝕜) _ _ _ _
    (TauCeti.finalLocallyConvexTopology (stageGenerator n 𝕜))

/-- Universal property of the LF topology on `MvPolynomialLF n 𝕜`: a `𝕜`-linear map into any
locally convex space over `ℝ` (with compatible `𝕜`-module structure) is continuous if and only if
its restriction to every degree stage `Stage n 𝕜 d` is continuous. -/
theorem continuous_linearMap_iff {G : Type*} [AddCommGroup G] [Module ℝ G] [Module 𝕜 G]
    [IsScalarTower ℝ 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    [LocallyConvexSpace ℝ G] (g : MvPolynomialLF n 𝕜 →ₗ[𝕜] G) :
    Continuous g ↔ ∀ d : ℕ, Continuous (g ∘ stageInclLinearMap n 𝕜 d) :=
  TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp (stageGenerator n 𝕜) g

/-- Scalar multiplication by `𝕜` on `MvPolynomialLF n 𝕜` is jointly continuous. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (MvPolynomialLF n 𝕜) := by
  refine ⟨?_⟩
  have hI_lin : Continuous (fun p : MvPolynomialLF n 𝕜 ↦ (RCLike.I : 𝕜) • p) := by
    let mI : MvPolynomialLF n 𝕜 →ₗ[ℝ] MvPolynomialLF n 𝕜 :=
      { toFun p := (RCLike.I : 𝕜) • p
        map_add' p q := smul_add (RCLike.I : 𝕜) p q
        map_smul' r p := by rw [RingHom.id_apply, smul_comm r (RCLike.I : 𝕜) p] }
    refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (stageGenerator n 𝕜) mI).mpr fun d ↦ ?_
    exact (TauCeti.FinalLocallyConvexTopology.continuous (stageGenerator n 𝕜) d).comp
      (continuous_const_smul (RCLike.I : 𝕜))
  have hdecomp : (fun q : 𝕜 × MvPolynomialLF n 𝕜 ↦ q.1 • q.2) =
      fun q : 𝕜 × MvPolynomialLF n 𝕜 ↦
        RCLike.re q.1 • q.2 + RCLike.im q.1 • ((RCLike.I : 𝕜) • q.2) := by
    ext ⟨c, p⟩ : 1
    calc c • p
      _ = ((RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * RCLike.I) • p := by rw [RCLike.re_add_im c]
      _ = (RCLike.re c : 𝕜) • p + ((RCLike.im c : 𝕜) * RCLike.I) • p := add_smul _ _ _
      _ = RCLike.re c • p + RCLike.im c • ((RCLike.I : 𝕜) • p) := by
          rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), mul_smul,
            ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [hdecomp]
  exact ((RCLike.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((RCLike.continuous_im.comp continuous_fst).smul (hI_lin.comp continuous_snd))

variable (n 𝕜) in
/-- Continuous `𝕜`-linear inclusion `Stage n 𝕜 d →L[𝕜] MvPolynomialLF n 𝕜` of the $d$-th degree
stage into the LF-space. -/
def stageInclCLM (d : ℕ) : Stage n 𝕜 d →L[𝕜] MvPolynomialLF n 𝕜 :=
  { stageInclLinearMap n 𝕜 d with
    cont := TauCeti.FinalLocallyConvexTopology.continuous (stageGenerator n 𝕜) d }

@[simp, grind =]
theorem stageInclCLM_apply (d : ℕ) (x : Stage n 𝕜 d) :
    stageInclCLM n 𝕜 d x = ofMvPolynomial x.val.1 := by rfl

private theorem stageInclCLM_comp_bonding (d : ℕ) :
    (stageInclCLM n 𝕜 (d + 1)).comp (stageBondingCLM n 𝕜 d) = stageInclCLM n 𝕜 d := by
  ext x; rfl

private theorem stageInclCLM_injective (d : ℕ) : Function.Injective (stageInclCLM n 𝕜 d) :=
  fun _ _ h ↦ Stage.ext (Subtype.ext (by simpa using congrArg MvPolynomialLF.toMvPolynomial h))

private theorem exists_stageInclCLM_eq (p : MvPolynomialLF n 𝕜) :
    ∃ d : ℕ, ∃ x : Stage n 𝕜 d, stageInclCLM n 𝕜 d x = p :=
  ⟨p.totalDegree, ⟨⟨p.toMvPolynomial,
    (MvPolynomial.mem_restrictTotalDegree (Fin n) p.totalDegree _).mpr le_rfl⟩⟩, rfl⟩

/-- Continuous linear functional on `MvPolynomialLF n 𝕜` induced via `powerSeriesPolyPairing` by a
formal power series $f \in \mathbb{K}[[x_1,\dots,x_n]]$. -/
def pairingCLM (f : MvPowerSeries (Fin n) 𝕜) : MvPolynomialLF n 𝕜 →L[𝕜] 𝕜 := by
  let g : MvPolynomialLF n 𝕜 →ₗ[𝕜] 𝕜 :=
    (powerSeriesPolyPairingBilinear n 𝕜 f).comp
      (toMvPolynomialLinearEquiv n 𝕜).toLinearMap
  refine ⟨g, (continuous_linearMap_iff g).mpr fun d ↦ ?_⟩
  have hstage : g ∘ stageInclLinearMap n 𝕜 d =
      fun x : Stage n 𝕜 d ↦
        ∑ α : multiIndexIic n d,
          MvPowerSeries.coeff α.1 f * Stage.coeffEquiv n 𝕜 d x α := by
    ext x
    simp only [g, Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      stageInclLinearMap_apply, toMvPolynomialLinearEquiv_apply, toMvPolynomial_ofMvPolynomial,
      powerSeriesPolyPairingBilinear_apply, Stage.coeffEquiv_apply]
    rw [powerSeriesPolyPairing_def]
    have hsub := support_subset_multiIndexIic_of_mem_restrictTotalDegree x.val.2
    rw [Finset.sum_subset hsub (fun β _ hβ ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hβ, mul_zero])]
    exact (Finset.sum_coe_sort (multiIndexIic n d)
      (fun β ↦ MvPowerSeries.coeff β f * x.val.1.coeff β)).symm
  rw [hstage]
  exact continuous_finsetSum Finset.univ fun α _ ↦ continuous_const.mul
    ((continuous_apply α).comp (Stage.coeffLinearIsometryEquiv n 𝕜 d).continuous)

@[simp, grind =]
theorem pairingCLM_apply (f : MvPowerSeries (Fin n) 𝕜) (p : MvPolynomialLF n 𝕜) :
    pairingCLM f p = powerSeriesPolyPairing f p.toMvPolynomial :=
  powerSeriesPolyPairingBilinear_apply f p.toMvPolynomial

/-- Coordinate extraction `p ↦ p.coeff α` as a continuous linear functional on
`MvPolynomialLF n 𝕜`. -/
def coeffCLM (α : Fin n →₀ ℕ) : MvPolynomialLF n 𝕜 →L[𝕜] 𝕜 :=
  pairingCLM (MvPowerSeries.monomial α 1)

@[simp, grind =]
theorem coeffCLM_apply (α : Fin n →₀ ℕ) (p : MvPolynomialLF n 𝕜) :
    coeffCLM α p = p.coeff α := by
  rw [coeffCLM, pairingCLM_apply, coeff_def, powerSeriesPolyPairing_def]
  by_cases hα : α ∈ p.toMvPolynomial.support
  · rw [Finset.sum_eq_single α
      (fun β _ hβα ↦ by simp [MvPowerSeries.coeff_monomial, hβα])
      (fun hnot ↦ (hnot hα).elim), MvPowerSeries.coeff_monomial_same, one_mul]
  · rw [Finset.sum_eq_zero (fun β hβ ↦ by
      have hβα : β ≠ α := fun h ↦ hα (h ▸ hβ)
      simp [MvPowerSeries.coeff_monomial, hβα]),
      MvPolynomial.notMem_support_iff.mp hα]

/-- Continuous linear functionals separate points of `MvPolynomialLF n 𝕜`. -/
instance instSeparatingDual : SeparatingDual 𝕜 (MvPolynomialLF n 𝕜) where
  exists_ne_zero' {p} hp := by
    have hp' : p.toMvPolynomial ≠ 0 := fun h ↦ hp (MvPolynomialLF.ext h)
    obtain ⟨α, hα⟩ : ∃ α, p.toMvPolynomial.coeff α ≠ 0 := by
      by_contra! hall
      exact hp' (MvPolynomial.ext _ _ fun α ↦ by simpa using hall α)
    exact ⟨coeffCLM α, by rwa [coeffCLM_apply, coeff_def]⟩

/-- The LF-space `MvPolynomialLF n 𝕜` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (MvPolynomialLF n 𝕜) :=
  SeparatingDual.t2Space (R := 𝕜)

/-- Regularity of the LF-space `MvPolynomialLF n 𝕜`: a subset $A$ is von Neumann bounded if and
only if it lies in the image of a closed ball of a single finite-dimensional degree stage. -/
theorem isVonNBounded_iff_exists_stage_ball {A : Set (MvPolynomialLF n 𝕜)} :
    Bornology.IsVonNBounded 𝕜 A ↔
      ∃ (d : ℕ) (R : ℝ), A ⊆ stageInclCLM n 𝕜 d '' Metric.closedBall 0 R :=
  TauCeti.isVonNBounded_iff_exists_subset_image_closedBall
    (T := stageBondingCLM n 𝕜) (ι := stageInclCLM n 𝕜)
    (isWeaklyCompact_stageBondingCLM n 𝕜)
    stageInclCLM_comp_bonding stageInclCLM_injective exists_stageInclCLM_eq
    fun ψ hψ ↦ (continuous_linearMap_iff ψ).mpr hψ

/-- **LF Sequential Convergence Theorem for $\mathbb{K}[x_1, \dots, x_n]$**: a sequence of
polynomials $p : \mathbb{N} \to \mathrm{MvPolynomialLF}\;n\;\mathbb{K}$ converges to $q$ in the
LF-space topology if and only if the total degrees of $(p_i)_{i \in \mathbb{N}}$ are uniformly
bounded and every multi-index coefficient of $p_i$ converges to the corresponding coefficient
of $q$. -/
theorem tendsto_atTop_nhds_iff (p : ℕ → MvPolynomialLF n 𝕜) (q : MvPolynomialLF n 𝕜) :
    Tendsto p atTop (𝓝 q) ↔
      (∃ D : ℕ, ∀ i : ℕ, (p i).totalDegree ≤ D) ∧
        ∀ α : Fin n →₀ ℕ,
          Tendsto (fun i ↦ (p i).toMvPolynomial.coeff α) atTop
            (𝓝 (q.toMvPolynomial.coeff α)) := by
  refine ⟨fun hpq ↦ ⟨?_, fun α ↦ ?_⟩, fun ⟨⟨D, hD⟩, hcoeff⟩ ↦ ?_⟩
  · obtain ⟨D, _, hsub⟩ := isVonNBounded_iff_exists_stage_ball.mp (hpq.isVonNBounded_range 𝕜)
    refine ⟨D, fun i ↦ ?_⟩
    obtain ⟨x, _, hxi⟩ := hsub (Set.mem_range_self i)
    have hp_eq : (p i).toMvPolynomial = x.val.1 := by
      simpa using (congrArg MvPolynomialLF.toMvPolynomial hxi).symm
    rw [totalDegree_def, hp_eq]
    exact (MvPolynomial.mem_restrictTotalDegree (Fin n) D x.val.1).mp x.val.2
  · simpa only [Function.comp_def, coeffCLM_apply, coeff_def] using
      ((coeffCLM (𝕜 := 𝕜) α).continuous.tendsto q).comp hpq
  · let M : ℕ := max D q.totalDegree
    let P : ℕ → Stage n 𝕜 M := fun i ↦
      ⟨⟨(p i).toMvPolynomial, (MvPolynomial.mem_restrictTotalDegree (Fin n) M _).mpr
        ((hD i).trans (le_max_left D q.totalDegree))⟩⟩
    let Q : Stage n 𝕜 M :=
      ⟨⟨q.toMvPolynomial, (MvPolynomial.mem_restrictTotalDegree (Fin n) M _).mpr
        (le_max_right D q.totalDegree)⟩⟩
    have hPQ : Tendsto P atTop (𝓝 Q) :=
      (Stage.coeffLinearIsometryEquiv n 𝕜 M).toHomeomorph.isInducing.tendsto_nhds_iff.mpr
        (tendsto_pi_nhds.mpr fun α ↦ hcoeff α.1)
    have hcomp : stageInclCLM n 𝕜 M ∘ P = p := funext fun _ ↦ rfl
    have hQ : stageInclCLM n 𝕜 M Q = q := rfl
    rw [← hcomp, ← hQ]
    exact ((stageInclCLM n 𝕜 M).continuous.tendsto Q).comp hPQ

/-- Sequential convergence in `MvPolynomialLF n 𝕜` stated directly for sequences in
`MvPolynomial (Fin n) 𝕜` embedded via `ofMvPolynomial`. -/
theorem tendsto_ofMvPolynomial_atTop_nhds_iff (p : ℕ → MvPolynomial (Fin n) 𝕜)
    (q : MvPolynomial (Fin n) 𝕜) :
    Tendsto (fun i ↦ ofMvPolynomial (p i)) atTop (𝓝 (ofMvPolynomial q)) ↔
      (∃ D : ℕ, ∀ i : ℕ, (p i).totalDegree ≤ D) ∧
        ∀ α : Fin n →₀ ℕ,
          Tendsto (fun i ↦ (p i).coeff α) atTop (𝓝 (q.coeff α)) := by
  simp [tendsto_atTop_nhds_iff]

variable (n 𝕜) in
/-- Canonical $\mathbb{K}$-linear isomorphism
$(\mathrm{MvPolynomialLF}\;n\;\mathbb{K} \to_L[\mathbb{K}] \mathbb{K}) \simeq_{\mathbb{K}}
\mathbb{K}[[x_1,\dots,x_n]]$ identifying the continuous dual of the LF-space of polynomials with
the formal power series algebra via `powerSeriesPolyPairing`. -/
def dualLinearEquivMvPowerSeries :
    (MvPolynomialLF n 𝕜 →L[𝕜] 𝕜) ≃ₗ[𝕜] MvPowerSeries (Fin n) 𝕜 where
  toFun φ := (mvPowerSeriesContinuousLinearEquivPi n 𝕜).symm
    fun α ↦ φ (ofMvPolynomial (MvPolynomial.monomial α 1))
  invFun f := pairingCLM f
  left_inv φ := by
    ext p
    rw [← ofMvPolynomial_toMvPolynomial p]
    refine MvPolynomial.induction_on' p.toMvPolynomial (fun α c ↦ ?_)
      (fun r s hr hs ↦ by rw [ofMvPolynomial_add, map_add, map_add, hr, hs])
    have hmon : MvPolynomial.monomial α c = c • MvPolynomial.monomial α (1 : 𝕜) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [pairingCLM_apply, toMvPolynomial_ofMvPolynomial, powerSeriesPolyPairing_monomial,
      mvPowerSeriesContinuousLinearEquivPi_symm_apply, hmon, ofMvPolynomial_smul, map_smul,
      smul_eq_mul, mul_comm]
  right_inv f := MvPowerSeries.ext fun α ↦ by
    rw [mvPowerSeriesContinuousLinearEquivPi_symm_apply, pairingCLM_apply,
      toMvPolynomial_ofMvPolynomial, powerSeriesPolyPairing_monomial, mul_one]
  map_add' φ ψ :=
    map_add (mvPowerSeriesContinuousLinearEquivPi n 𝕜).symm
      (fun α ↦ φ (ofMvPolynomial (MvPolynomial.monomial α 1)))
      (fun α ↦ ψ (ofMvPolynomial (MvPolynomial.monomial α 1)))
  map_smul' c φ := by
    rw [RingHom.id_apply]
    exact map_smul (mvPowerSeriesContinuousLinearEquivPi n 𝕜).symm c
      (fun α ↦ φ (ofMvPolynomial (MvPolynomial.monomial α 1)))

@[simp, grind =]
theorem dualLinearEquivMvPowerSeries_apply (φ : MvPolynomialLF n 𝕜 →L[𝕜] 𝕜) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (dualLinearEquivMvPowerSeries n 𝕜 φ) =
      φ (ofMvPolynomial (MvPolynomial.monomial α 1)) :=
  mvPowerSeriesContinuousLinearEquivPi_symm_apply _ α

@[simp, grind =]
theorem dualLinearEquivMvPowerSeries_symm_apply (f : MvPowerSeries (Fin n) 𝕜)
    (p : MvPolynomialLF n 𝕜) :
    (dualLinearEquivMvPowerSeries n 𝕜).symm f p =
      powerSeriesPolyPairing f p.toMvPolynomial :=
  pairingCLM_apply f p

variable (n 𝕜) in
/-- Topological linear isomorphism identifying `StrongDual 𝕜 (MvPolynomialLF n 𝕜)` with the Fréchet
space `MvPowerSeries (Fin n) 𝕜`. -/
def strongDualContinuousLinearEquivMvPowerSeries :
    StrongDual 𝕜 (MvPolynomialLF n 𝕜) ≃L[𝕜] MvPowerSeries (Fin n) 𝕜 where
  toLinearEquiv := dualLinearEquivMvPowerSeries n 𝕜
  continuous_toFun := by
    change Continuous (⇑(mvPowerSeriesContinuousLinearEquivPi n 𝕜).symm ∘
      fun (φ : StrongDual 𝕜 (MvPolynomialLF n 𝕜)) (α : Fin n →₀ ℕ) ↦
        φ (ofMvPolynomial (MvPolynomial.monomial α 1)))
    refine (mvPowerSeriesContinuousLinearEquivPi n 𝕜).symm.continuous.comp
      (continuous_pi fun α ↦ ?_)
    let d : ℕ := α.sum fun _ k ↦ k
    let xα : Stage n 𝕜 d :=
      ⟨⟨MvPolynomial.monomial α 1, (MvPolynomial.mem_restrictTotalDegree (Fin n) d _).mpr
        (MvPolynomial.totalDegree_monomial_le α 1)⟩⟩
    exact ((ContinuousLinearMap.apply 𝕜 𝕜 xα).comp
      (ContinuousLinearMap.precomp 𝕜 (stageInclCLM n 𝕜 d))).continuous
  continuous_invFun := by
    let eProj := TauCeti.dualProjectiveLimit.strongDualEquiv
      (T := stageBondingCLM n 𝕜) (ι := stageInclCLM n 𝕜)
      (isWeaklyCompact_stageBondingCLM n 𝕜)
      stageInclCLM_comp_bonding stageInclCLM_injective exists_stageInclCLM_eq
      (fun ψ hψ ↦ (continuous_linearMap_iff ψ).mpr hψ)
    let toProj : MvPowerSeries (Fin n) 𝕜 →ₗ[𝕜]
        TauCeti.dualProjectiveLimit (stageBondingCLM n 𝕜) :=
      eProj.toLinearEquiv.toLinearMap.comp (dualLinearEquivMvPowerSeries n 𝕜).symm.toLinearMap
    have htoProj : Continuous toProj := by
      refine Continuous.subtype_mk (continuous_pi fun d ↦ ?_) _
      change Continuous fun f : MvPowerSeries (Fin n) 𝕜 ↦
        (toProj f : ∀ k, StrongDual 𝕜 (Stage n 𝕜 k)) d
      have hcoord : (fun f : MvPowerSeries (Fin n) 𝕜 ↦
          (toProj f : ∀ k, StrongDual 𝕜 (Stage n 𝕜 k)) d) =
          fun f ↦ ∑ α : multiIndexIic n d, MvPowerSeries.coeff α.1 f •
            ((ContinuousLinearMap.proj (R := 𝕜) α).comp
              (Stage.coeffLinearIsometryEquiv n 𝕜 d).toContinuousLinearMap) := by
        ext f x
        change (eProj ((dualLinearEquivMvPowerSeries n 𝕜).symm f) :
          ∀ k, StrongDual 𝕜 (Stage n 𝕜 k)) d x = _
        simp only [eProj, TauCeti.dualProjectiveLimit.coe_strongDualEquiv,
          TauCeti.dualProjectiveLimit.precomp_apply, ContinuousLinearMap.comp_apply,
          stageInclCLM_apply, dualLinearEquivMvPowerSeries_symm_apply,
          toMvPolynomial_ofMvPolynomial]
        rw [powerSeriesPolyPairing_def,
          Finset.sum_subset (support_subset_multiIndexIic_of_mem_restrictTotalDegree x.val.2)
            (fun β _ hβ ↦ by rw [MvPolynomial.notMem_support_iff.mp hβ, mul_zero]),
          sum_apply, ← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun α _ ↦ by
          simp [Stage.coeffLinearIsometryEquiv, smul_eq_mul]
      rw [hcoord]
      exact continuous_finsetSum Finset.univ fun α _ ↦
        (MvPowerSeries.WithPiTopology.continuous_coeff 𝕜 α.1).smul continuous_const
    change Continuous ⇑(dualLinearEquivMvPowerSeries n 𝕜).symm
    have hfac : ⇑(dualLinearEquivMvPowerSeries n 𝕜).symm = ⇑eProj.symm ∘ ⇑toProj :=
      funext fun f ↦ (eProj.symm_apply_apply ((dualLinearEquivMvPowerSeries n 𝕜).symm f)).symm
    rw [hfac]
    exact eProj.symm.continuous.comp htoProj

@[simp, grind =]
theorem strongDualContinuousLinearEquivMvPowerSeries_apply
    (φ : StrongDual 𝕜 (MvPolynomialLF n 𝕜)) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (strongDualContinuousLinearEquivMvPowerSeries n 𝕜 φ) =
      φ (ofMvPolynomial (MvPolynomial.monomial α 1)) :=
  dualLinearEquivMvPowerSeries_apply φ α

@[simp, grind =]
theorem strongDualContinuousLinearEquivMvPowerSeries_symm_apply
    (f : MvPowerSeries (Fin n) 𝕜) (p : MvPolynomialLF n 𝕜) :
    (strongDualContinuousLinearEquivMvPowerSeries n 𝕜).symm f p =
      powerSeriesPolyPairing f p.toMvPolynomial :=
  dualLinearEquivMvPowerSeries_symm_apply f p

end LFTopology

/-- Complex specialization of the continuous-dual linear isomorphism:
$(\mathrm{MvPolynomialLF}\;n\;\mathbb{C} \to_L[\mathbb{C}] \mathbb{C}) \simeq_{\mathbb{C}}
\mathbb{C}[[x_1,\dots,x_n]]$. -/
def dualLinearEquivMvPowerSeriesComplex (n : ℕ) :
    (MvPolynomialLF n ℂ →L[ℂ] ℂ) ≃ₗ[ℂ] MvPowerSeries (Fin n) ℂ :=
  dualLinearEquivMvPowerSeries n ℂ

end MvPolynomialLF

end Papers.arxiv_2602_00967
