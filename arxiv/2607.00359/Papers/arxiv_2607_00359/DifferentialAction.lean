module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Cao, Ruyong Feng, Yunfei Li, and
   Ruichen Qiu, "The Equivalence Problem for Generalized Airy Operators", arXiv:2607.00359 (v1),
   https://arxiv.org/abs/2607.00359. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00359.Operators
public import Papers.arxiv_2607_00359.PuiseuxExtension

import PaperLib.FieldTheory.DifferentialGalois.System

/-!
# Differential Module Action, Solution Spaces, and Exponential Gauge Reduction

This module formalizes the left $k(x)[\partial]$-module action on the Puiseux series field at
infinity and on its formal exponential differential extension, the finite-dimensional solution
space theory of linear differential operators, the action of equivalence transformers on solutions,
and exponential conjugation of generalized Airy operators into twisted operators
$P(\partial + \eta) + Q(x)$ from `arXiv:2607.00359v1`:

1. **Differential operator action on Puiseux series and formal exponential extensions**:
   `Papers.arxiv_2607_00359.diffOpActAlgHom` and `Papers.arxiv_2607_00359.diffOpAct` equip
   `TauCeti.puiseuxField k` with its canonical left `DiffOp k`-module action via
   `toPuiseuxInf k` and `Papers.arxiv_2607_00359.dxDerivation k`. Extending scalars to
   `Papers.arxiv_2607_00359.ExpDiffExt k`, `Papers.arxiv_2607_00359.ExpDiffExt.actAlgHom` and
   `Papers.arxiv_2607_00359.ExpDiffExt.act` realize the compatible left `DiffOp k`-module
   action via `ExpDiffExt.ofRatFunc k` and `ExpDiffExt.derivation k`.
2. **Solution spaces, dimension bounds, transformer action, and operator uniqueness**:
   `ExpDiffExt.solutionSubmodule` defines the $k$-vector space of solutions of
   $L(\xi) = 0$ in `ExpDiffExt k`, proves finite-dimensionality and the upper bound
   $n \le \mathrm{ord}(L)$ for any $k$-linearly independent $n$-tuple of solutions via companion
   differential systems, constructs a $k$-basis of the solution space from $\mathrm{ord}(L)$
   linearly independent solutions, proves injectivity of equivalence transformers on nonzero
   solutions, and establishes equality of monic operators of order $n$ sharing $n$ linearly
   independent solutions.
3. **Twisted Airy operators and exponential gauge reduction**:
   `Papers.arxiv_2607_00359.twistedAiryEnd` and `Papers.arxiv_2607_00359.ExpDiffExt.twistedAiryEnd`
   define the twisted $k$-linear operator $P(\partial + \eta) + Q(x)$, establish continuity of
   `Papers.arxiv_2607_00359.twistedAiryEnd` in the $t$-adic valuation topology, and prove the
   exponential conjugation identity $E^{-1} \mathcal{L}(E h) = (P(\partial + \eta) + Q(x))(h)$ for
   any nonzero $E$ with $\delta(E) = \eta E$, specializing to $E = \exp(\int \eta\,dx)$.

## Main declarations

- `Papers.arxiv_2607_00359.diffOpActAlgHom`, `Papers.arxiv_2607_00359.diffOpAct`,
  `Papers.arxiv_2607_00359.diffOpAct_eq_sum`: left action of `DiffOp k` on
  `TauCeti.puiseuxField k` and its explicit coefficient-derivation expansion.
- `Papers.arxiv_2607_00359.ExpDiffExt.actAlgHom`, `Papers.arxiv_2607_00359.ExpDiffExt.act`,
  `Papers.arxiv_2607_00359.ExpDiffExt.act_eq_sum`, `Papers.arxiv_2607_00359.ExpDiffExt.act_airyOp`,
  `Papers.arxiv_2607_00359.ExpDiffExt.act_algebraMap_puiseux`: left action of `DiffOp k` on
  `ExpDiffExt k`, explicit expansion, evaluation on `airyOp`, and compatibility with the
  Puiseux embedding.
- `Papers.arxiv_2607_00359.ExpDiffExt.solutionSubmodule`,
  `Papers.arxiv_2607_00359.ExpDiffExt.finiteDimensional_solutionSubmodule`,
  `Papers.arxiv_2607_00359.ExpDiffExt.card_le_diffOpOrder_of_linearIndependent_solutions`,
  `Papers.arxiv_2607_00359.ExpDiffExt.basisOfLinearIndependentSolutions`: solution $k$-submodule,
  finite-dimensionality, order bound on linearly independent solutions, and basis construction.
- `Papers.arxiv_2607_00359.ExpDiffExt.act_mem_solutionSubmodule_of_transformsInto`,
  `Papers.arxiv_2607_00359.ExpDiffExt.act_ne_zero_of_transformsInto`,
  `Papers.arxiv_2607_00359.ExpDiffExt.eq_of_monic_act_eq_zero_of_linearIndependent`: action of
  equivalence transformers on solution spaces and monic operator rigidity from shared basis
  solutions.
- `Papers.arxiv_2607_00359.twistedAiryEnd`, `Papers.arxiv_2607_00359.continuous_twistedAiryEnd`,
  `Papers.arxiv_2607_00359.ExpDiffExt.twistedAiryEnd`,
  `Papers.arxiv_2607_00359.ExpDiffExt.twistedAiryEnd_algebraMap_puiseux`,
  `Papers.arxiv_2607_00359.ExpDiffExt.inv_mul_act_airyOp_mul`,
  `Papers.arxiv_2607_00359.ExpDiffExt.expInt_inv_mul_act_airyOp_mul`,
  `ExpDiffExt.act_airyOp_expInt_mul_eq_zero_iff`: twisted Airy endomorphisms,
  valuation-topological continuity, and exponential gauge reduction.

## Source correspondence

In `equivalenceofAiryoperators.tex` (`arXiv:2607.00359v1`):

- Section 2 (lines 151--164): `Papers.arxiv_2607_00359.diffOpActAlgHom`,
  `Papers.arxiv_2607_00359.diffOpAct`, `Papers.arxiv_2607_00359.diffOpAct_eq_sum`,
  `Papers.arxiv_2607_00359.ExpDiffExt.actAlgHom`, `Papers.arxiv_2607_00359.ExpDiffExt.act`,
  `Papers.arxiv_2607_00359.ExpDiffExt.act_eq_sum`,
  `Papers.arxiv_2607_00359.ExpDiffExt.solutionSubmodule`,
  `Papers.arxiv_2607_00359.ExpDiffExt.finiteDimensional_solutionSubmodule`,
  `Papers.arxiv_2607_00359.ExpDiffExt.card_le_diffOpOrder_of_linearIndependent_solutions`,
  `Papers.arxiv_2607_00359.ExpDiffExt.basisOfLinearIndependentSolutions`.
- Lemma 2.2, `\label{LM:solution-reduced}` (lines 269--295):
  `Papers.arxiv_2607_00359.twistedAiryEnd`, `Papers.arxiv_2607_00359.continuous_twistedAiryEnd`,
  `Papers.arxiv_2607_00359.ExpDiffExt.twistedAiryEnd`,
  `Papers.arxiv_2607_00359.ExpDiffExt.twistedAiryEnd_algebraMap_puiseux`,
  `Papers.arxiv_2607_00359.ExpDiffExt.inv_mul_act_airyOp_mul`,
  `Papers.arxiv_2607_00359.ExpDiffExt.expInt_inv_mul_act_airyOp_mul`,
  `Papers.arxiv_2607_00359.ExpDiffExt.act_airyOp_expInt_mul_eq_zero_iff`.
-/

public section

open scoped Polynomial

/-! ### 1. Differential operator action and twisted Airy endomorphisms on Puiseux series -/

namespace Papers.arxiv_2607_00359

open RatFunc TauCeti.puiseuxField

private theorem diffOp_eq_sum_range_diffOpOrder {k : Type*} [Field k] (L : DiffOp k) :
    L = ∑ i ∈ Finset.range (diffOpOrder L + 1),
      TauCeti.OreExtension.C (L.coeff i) * (TauCeti.OreExtension.X : DiffOp k) ^ i := by
  conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq L]
  simp_rw [TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · have hne : L.coeff i ≠ 0 := by
      simpa only [TauCeti.OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hi
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (TauCeti.OreExtension.le_natDegree_of_ne_zero hne))
  · have h0 : L.coeff i = 0 := by
      simpa only [TauCeti.OreExtension.coeff_def] using Finsupp.notMem_support_iff.mp hi
    rw [h0, map_zero]


section EndAlgebraInstances

variable {k : Type*} [Field k]

/-- Commutativity of $k$-scalar multiplication on `TauCeti.puiseuxField k`. -/
scoped instance instSMulCommClassBase : SMulCommClass k k (TauCeti.puiseuxField k) :=
  ⟨fun r s x ↦ by rw [← mul_smul, mul_comm, mul_smul]⟩

/-- Associativity of $k$-scalar multiplication on `TauCeti.puiseuxField k`. -/
scoped instance instIsScalarTowerBase : IsScalarTower k k (TauCeti.puiseuxField k) :=
  ⟨fun r s x ↦ mul_smul r s x⟩

/-- Direct $k$-algebra instance on `Module.End k (TauCeti.puiseuxField k)`. -/
noncomputable scoped instance instAlgebraEnd :
    Algebra k (Module.End k (TauCeti.puiseuxField k)) :=
  Module.End.instAlgebra k k (TauCeti.puiseuxField k)

end EndAlgebraInstances

section DiffOpActionDef

variable (k : Type*) [Field k] [CharZero k]

private theorem dxDerivation_oreRelation (f : RatFunc k) :
    (dxDerivation k).toLinearMap *
        ((Algebra.lmul k (TauCeti.puiseuxField k)).comp (toPuiseuxInf k) f) =
      ((Algebra.lmul k (TauCeti.puiseuxField k)).comp (toPuiseuxInf k)
          (AlgHom.id k (RatFunc k) f)) *
          (dxDerivation k).toLinearMap +
        ((Algebra.lmul k (TauCeti.puiseuxField k)).comp (toPuiseuxInf k)
          ((Papers.arxiv_2607_00359.derivation k).toSigmaDerivation f)) := by
  refine LinearMap.ext fun ξ ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, AlgHom.comp_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', Derivation.coeFn_coe, AlgHom.id_apply, Derivation.toSigmaDerivation_apply,
    Papers.arxiv_2607_00359.derivation_apply, Derivation.leibniz, smul_eq_mul,
    dxDerivation_toPuiseuxInf]
  ring

/-- Canonical $k$-algebra homomorphism $k(x)[\partial] \to \mathrm{End}_k(\mathrm{puiseuxField}\;k)$
sending coefficients $f \in k(x)$ to left multiplication by `toPuiseuxInf k f` and
$\partial$ to `Papers.arxiv_2607_00359.dxDerivation k`. -/
noncomputable def diffOpActAlgHom :
    DiffOp k →ₐ[k] Module.End k (TauCeti.puiseuxField k) :=
  TauCeti.OreExtension.liftAlgHom
    ((Algebra.lmul k (TauCeti.puiseuxField k)).comp (toPuiseuxInf k))
    (dxDerivation k).toLinearMap
    (dxDerivation_oreRelation k)

end DiffOpActionDef

section DiffOpActionAPI

variable {k : Type*} [Field k] [CharZero k]

/-- Left action of a differential operator $L \in k(x)[\partial]$ on a Puiseux series
$\xi \in \mathrm{puiseuxField}\; k$. -/
noncomputable def diffOpAct (L : DiffOp k) (ξ : TauCeti.puiseuxField k) :
    TauCeti.puiseuxField k :=
  diffOpActAlgHom k L ξ

/-- Definitional unfolding of `Papers.arxiv_2607_00359.diffOpAct`. -/
theorem diffOpAct_def (L : DiffOp k) (ξ : TauCeti.puiseuxField k) :
    diffOpAct L ξ = diffOpActAlgHom k L ξ := by
  rfl

@[simp, grind =]
theorem diffOpActAlgHom_apply (L : DiffOp k) (ξ : TauCeti.puiseuxField k) :
    diffOpActAlgHom k L ξ = diffOpAct L ξ := by
  rfl

@[simp, grind =]
theorem diffOpAct_zero (ξ : TauCeti.puiseuxField k) :
    diffOpAct (0 : DiffOp k) ξ = 0 := by
  rw [diffOpAct_def, map_zero, LinearMap.zero_apply]

@[simp, grind =]
theorem diffOpAct_one (ξ : TauCeti.puiseuxField k) :
    diffOpAct (1 : DiffOp k) ξ = ξ := by
  rw [diffOpAct_def, map_one, one_apply_eq_self]

@[simp, grind =]
theorem diffOpAct_add (L₁ L₂ : DiffOp k) (ξ : TauCeti.puiseuxField k) :
    diffOpAct (L₁ + L₂) ξ = diffOpAct L₁ ξ + diffOpAct L₂ ξ := by
  rw [diffOpAct_def, map_add, LinearMap.add_apply, diffOpAct_def, diffOpAct_def]

@[simp, grind =]
theorem diffOpAct_mul (L₁ L₂ : DiffOp k) (ξ : TauCeti.puiseuxField k) :
    diffOpAct (L₁ * L₂) ξ = diffOpAct L₁ (diffOpAct L₂ ξ) := by
  rw [diffOpAct_def, map_mul, mul_apply_eq_comp, diffOpAct_def, diffOpAct_def]

@[simp, grind =]
theorem diffOpAct_C (f : RatFunc k) (ξ : TauCeti.puiseuxField k) :
    diffOpAct (TauCeti.OreExtension.C f) ξ = toPuiseuxInf k f * ξ := by
  rw [diffOpAct_def, diffOpActAlgHom, TauCeti.OreExtension.liftAlgHom_C, AlgHom.comp_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']

@[simp, grind =]
theorem diffOpAct_X (ξ : TauCeti.puiseuxField k) :
    diffOpAct (TauCeti.OreExtension.X : DiffOp k) ξ = dxDerivation k ξ := by
  rw [diffOpAct_def, diffOpActAlgHom, TauCeti.OreExtension.liftAlgHom_X, Derivation.coeFn_coe]

/-- Iterated action of $\partial^j$ on `TauCeti.puiseuxField k` equals the $j$-th iterate of
`dxDerivation k`. -/
@[simp, grind =]
theorem diffOpAct_X_pow (j : ℕ) (ξ : TauCeti.puiseuxField k) :
    diffOpAct ((TauCeti.OreExtension.X : DiffOp k) ^ j) ξ = (dxDerivation k)^[j] ξ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', diffOpAct_mul, diffOpAct_X, ih, Function.iterate_succ_apply']

/-- Explicit left-coefficient expansion of `diffOpAct L ξ` up to `diffOpOrder L`. -/
theorem diffOpAct_eq_sum (L : DiffOp k) (ξ : TauCeti.puiseuxField k) :
    diffOpAct L ξ =
      ∑ i ∈ Finset.range (diffOpOrder L + 1),
        toPuiseuxInf k (L.coeff i) * (dxDerivation k)^[i] ξ := by
  conv_lhs => rw [diffOp_eq_sum_range_diffOpOrder L]
  rw [diffOpAct_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diffOpActAlgHom_apply, diffOpAct_mul, diffOpAct_C, diffOpAct_X_pow]

/-- The twisted generalized Airy $k$-linear endomorphism $P(\delta + \eta) + Q(x)$ on
`TauCeti.puiseuxField k` associated to $P, Q \in k[X]$ and $\eta \in \mathrm{puiseuxField}\; k$. -/
noncomputable def twistedAiryEnd (P Q : k[X]) (η : TauCeti.puiseuxField k) :
    Module.End k (TauCeti.puiseuxField k) :=
  Polynomial.aeval ((dxDerivation k).toLinearMap + LinearMap.mulLeft k η) P +
    LinearMap.mulLeft k (toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q))

/-- Definitional unfolding of `Papers.arxiv_2607_00359.twistedAiryEnd`. -/
theorem twistedAiryEnd_def (P Q : k[X]) (η : TauCeti.puiseuxField k) :
    twistedAiryEnd P Q η =
      Polynomial.aeval ((dxDerivation k).toLinearMap + LinearMap.mulLeft k η) P +
        LinearMap.mulLeft k (toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q)) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2607_00359.twistedAiryEnd`. -/
theorem twistedAiryEnd_apply (P Q : k[X]) (η h : TauCeti.puiseuxField k) :
    twistedAiryEnd P Q η h =
      (Polynomial.aeval ((dxDerivation k).toLinearMap + LinearMap.mulLeft k η) P) h +
        toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) * h := by
  simp [twistedAiryEnd_def]

/-- For any polynomials $P, Q \in k[X]$ and any $\eta \in \mathrm{puiseuxField}\; k$, the twisted
operator `twistedAiryEnd P Q η` is continuous for the $t$-adic valuation topology on
`TauCeti.puiseuxField k`. -/
theorem continuous_twistedAiryEnd (P Q : k[X]) (η : TauCeti.puiseuxField k) :
    Continuous (twistedAiryEnd P Q η) := by
  let D : Module.End k (TauCeti.puiseuxField k) :=
    (dxDerivation k).toLinearMap + LinearMap.mulLeft k η
  have hD : Continuous D := by
    change Continuous fun x : TauCeti.puiseuxField k ↦ dxDerivation k x + η * x
    exact continuous_dxDerivation.add (continuous_const.mul continuous_id)
  have hDpow : ∀ n : ℕ, Continuous (D ^ n) := fun n ↦ by
    induction n with
    | zero =>
      have hid : (⇑(D ^ 0) : TauCeti.puiseuxField k → TauCeti.puiseuxField k) = id := by
        ext x; simp [one_apply_eq_self]
      rw [hid]
      exact continuous_id
    | succ n ih =>
      have hcomp : (⇑(D ^ (n + 1)) : TauCeti.puiseuxField k → TauCeti.puiseuxField k) =
          ⇑D ∘ ⇑(D ^ n) := by
        ext x; simp [pow_succ', mul_apply_eq_comp]
      rw [hcomp]
      exact hD.comp ih
  have hP : Continuous (Polynomial.aeval D P) := by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      have hadd : (⇑(Polynomial.aeval D (P₁ + P₂)) :
            TauCeti.puiseuxField k → TauCeti.puiseuxField k) =
          fun x ↦ (Polynomial.aeval D P₁) x + (Polynomial.aeval D P₂) x := by
        ext x; rw [map_add, LinearMap.add_apply]
      rw [hadd]
      exact ih₁.add ih₂
    | monomial n c =>
      have hmon : (⇑(Polynomial.aeval D (Polynomial.monomial n c)) :
            TauCeti.puiseuxField k → TauCeti.puiseuxField k) =
          fun x ↦ algebraMap k (TauCeti.puiseuxField k) c * (D ^ n) x := by
        ext x
        rw [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
          Algebra.smul_def]
      rw [hmon]
      exact continuous_const.mul (hDpow n)
  have hfun : (twistedAiryEnd P Q η : TauCeti.puiseuxField k → TauCeti.puiseuxField k) =
      fun x ↦ (Polynomial.aeval D P) x +
        toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) * x :=
    funext fun x ↦ twistedAiryEnd_apply P Q η x
  rw [hfun]
  exact hP.add (continuous_const.mul continuous_id)

end DiffOpActionAPI

/-! ### 2. Differential operator action on `ExpDiffExt k` -/

namespace ExpDiffExt

section ActDef

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

private theorem derivation_oreRelation (f : RatFunc k) :
    (ExpDiffExt.derivation k).toLinearMap *
        ((Algebra.lmul k (ExpDiffExt k)).comp (ofRatFunc k) f) =
      ((Algebra.lmul k (ExpDiffExt k)).comp (ofRatFunc k)
          (AlgHom.id k (RatFunc k) f)) *
          (ExpDiffExt.derivation k).toLinearMap +
        ((Algebra.lmul k (ExpDiffExt k)).comp (ofRatFunc k)
          ((Papers.arxiv_2607_00359.derivation k).toSigmaDerivation f)) := by
  ext ξ
  simp only [mul_apply_eq_comp, LinearMap.add_apply, AlgHom.comp_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', Derivation.coeFn_coe, AlgHom.id_apply, Derivation.toSigmaDerivation_apply,
    Papers.arxiv_2607_00359.derivation_apply, Derivation.leibniz, smul_eq_mul,
    derivation_ofRatFunc]
  ring

/-- Canonical $k$-algebra homomorphism $k(x)[\partial] \to \mathrm{End}_k(\mathrm{ExpDiffExt}\;k)$
sending coefficients $f \in k(x)$ to left multiplication by `ExpDiffExt.ofRatFunc k f` and
$\partial$ to `ExpDiffExt.derivation k`. -/
noncomputable def actAlgHom :
    DiffOp k →ₐ[k] Module.End k (ExpDiffExt k) :=
  TauCeti.OreExtension.liftAlgHom
    ((Algebra.lmul k (ExpDiffExt k)).comp (ofRatFunc k))
    (ExpDiffExt.derivation k).toLinearMap
    (derivation_oreRelation k)

end ActDef

section ActAPI

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- Left action of a differential operator $L \in k(x)[\partial]$ on an element
$\xi \in \mathrm{ExpDiffExt}\; k$. -/
noncomputable def act (L : DiffOp k) (ξ : ExpDiffExt k) : ExpDiffExt k :=
  actAlgHom k L ξ

/-- Definitional unfolding of `Papers.arxiv_2607_00359.ExpDiffExt.act`. -/
theorem act_def (L : DiffOp k) (ξ : ExpDiffExt k) :
    act L ξ = actAlgHom k L ξ := by
  rfl

@[simp, grind =]
theorem actAlgHom_apply (L : DiffOp k) (ξ : ExpDiffExt k) :
    actAlgHom k L ξ = act L ξ := by
  rfl

@[simp, grind =]
theorem act_zero (ξ : ExpDiffExt k) :
    act (0 : DiffOp k) ξ = 0 := by
  rw [act_def, map_zero, LinearMap.zero_apply]

@[simp, grind =]
theorem act_one (ξ : ExpDiffExt k) :
    act (1 : DiffOp k) ξ = ξ := by
  rw [act_def, map_one, one_apply_eq_self]

@[simp, grind =]
theorem act_add (L₁ L₂ : DiffOp k) (ξ : ExpDiffExt k) :
    act (L₁ + L₂) ξ = act L₁ ξ + act L₂ ξ := by
  rw [act_def, map_add, LinearMap.add_apply, act_def, act_def]

@[simp, grind =]
theorem act_sub (L₁ L₂ : DiffOp k) (ξ : ExpDiffExt k) :
    act (L₁ - L₂) ξ = act L₁ ξ - act L₂ ξ := by
  rw [act_def, map_sub, LinearMap.sub_apply, act_def, act_def]

@[simp, grind =]
theorem act_neg (L : DiffOp k) (ξ : ExpDiffExt k) :
    act (-L) ξ = -act L ξ := by
  rw [act_def, map_neg, LinearMap.neg_apply, act_def]

@[simp, grind =]
theorem act_mul (L₁ L₂ : DiffOp k) (ξ : ExpDiffExt k) :
    act (L₁ * L₂) ξ = act L₁ (act L₂ ξ) := by
  rw [act_def, map_mul, mul_apply_eq_comp, act_def, act_def]

@[simp, grind =]
theorem act_map_zero (L : DiffOp k) :
    act L 0 = 0 := by
  rw [act_def, map_zero]

@[simp, grind =]
theorem act_map_add (L : DiffOp k) (ξ₁ ξ₂ : ExpDiffExt k) :
    act L (ξ₁ + ξ₂) = act L ξ₁ + act L ξ₂ := by
  rw [act_def, map_add, act_def, act_def]

@[simp, grind =]
theorem act_map_sub (L : DiffOp k) (ξ₁ ξ₂ : ExpDiffExt k) :
    act L (ξ₁ - ξ₂) = act L ξ₁ - act L ξ₂ := by
  rw [act_def, map_sub, act_def, act_def]

@[simp, grind =]
theorem act_map_neg (L : DiffOp k) (ξ : ExpDiffExt k) :
    act L (-ξ) = -act L ξ := by
  rw [act_def, map_neg, act_def]

@[simp, grind =]
theorem act_smul (L : DiffOp k) (c : k) (ξ : ExpDiffExt k) :
    act L (c • ξ) = c • act L ξ := by
  rw [act_def, LinearMap.map_smul, act_def]

/-- Scalar constants from $k$ commute with the differential operator action `ExpDiffExt.act`. -/
@[simp, grind =]
theorem act_mul_const (L : DiffOp k) (c : k) (ξ : ExpDiffExt k) :
    act L (algebraMap k (ExpDiffExt k) c * ξ) =
      algebraMap k (ExpDiffExt k) c * act L ξ := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, act_smul]

@[simp, grind =]
theorem act_C (f : RatFunc k) (ξ : ExpDiffExt k) :
    act (TauCeti.OreExtension.C f) ξ = ofRatFunc k f * ξ := by
  rw [act_def, actAlgHom, TauCeti.OreExtension.liftAlgHom_C, AlgHom.comp_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']

@[simp, grind =]
theorem act_X (ξ : ExpDiffExt k) :
    act (TauCeti.OreExtension.X : DiffOp k) ξ = ExpDiffExt.derivation k ξ := by
  rw [act_def, actAlgHom, TauCeti.OreExtension.liftAlgHom_X, Derivation.coeFn_coe]

/-- Iterated action of $\partial^j$ on `ExpDiffExt k` equals the $j$-th iterate of
`ExpDiffExt.derivation k`. -/
@[simp, grind =]
theorem act_X_pow (j : ℕ) (ξ : ExpDiffExt k) :
    act ((TauCeti.OreExtension.X : DiffOp k) ^ j) ξ =
      (ExpDiffExt.derivation k)^[j] ξ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', act_mul, act_X, ih, Function.iterate_succ_apply']

/-- Explicit left-coefficient expansion of `ExpDiffExt.act L ξ` up to `diffOpOrder L`. -/
theorem act_eq_sum (L : DiffOp k) (ξ : ExpDiffExt k) :
    act L ξ =
      ∑ i ∈ Finset.range (diffOpOrder L + 1),
        ofRatFunc k (L.coeff i) * (ExpDiffExt.derivation k)^[i] ξ := by
  conv_lhs => rw [diffOp_eq_sum_range_diffOpOrder L]
  rw [act_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [actAlgHom_apply, act_mul, act_C, act_X_pow]

/-- Action of a constant-coefficient operator $P(\partial)$ on `ExpDiffExt k`. -/
theorem act_aeval_X (P : k[X]) (ξ : ExpDiffExt k) :
    act (Polynomial.aeval (TauCeti.OreExtension.X : DiffOp k) P) ξ =
      (Polynomial.aeval (ExpDiffExt.derivation k).toLinearMap P) ξ := by
  have hX : actAlgHom k (TauCeti.OreExtension.X : DiffOp k) =
      (ExpDiffExt.derivation k).toLinearMap := by
    rw [actAlgHom, TauCeti.OreExtension.liftAlgHom_X]
  rw [act_def, ← Polynomial.aeval_algHom_apply, hX]

/-- Action of `airyOp P Q` ($P(\partial) + Q(x)$) on `ExpDiffExt k`. -/
theorem act_airyOp (P Q : k[X]) (ξ : ExpDiffExt k) :
    act (airyOp P Q) ξ =
      (Polynomial.aeval (ExpDiffExt.derivation k).toLinearMap P) ξ +
        ofRatFunc k (algebraMap k[X] (RatFunc k) Q) * ξ := by
  rw [airyOp_def, act_add, act_aeval_X, act_C]

/-- The differential operator action on `ExpDiffExt k` extends `diffOpAct`
along the canonical embedding `TauCeti.puiseuxField k →+* ExpDiffExt k`. -/
@[simp, grind =]
theorem act_algebraMap_puiseux (L : DiffOp k) (ξ : TauCeti.puiseuxField k) :
    act L (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) ξ) =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)
        (diffOpAct L ξ) := by
  induction L using TauCeti.OreExtension.induction_on_mul generalizing ξ with
  | C f =>
    rw [act_C, diffOpAct_C, map_mul, ofRatFunc_eq_algebraMap_toPuiseuxInf]
  | X =>
    rw [act_X, diffOpAct_X, derivation_algebraMap_puiseux]
  | add L₁ L₂ ih₁ ih₂ =>
    rw [act_add, diffOpAct_add, map_add, ih₁, ih₂]
  | mul L₁ L₂ ih₁ ih₂ =>
    rw [act_mul, diffOpAct_mul, ih₂, ih₁]

end ActAPI

/-! ### 3. Solution spaces, dimension bounds, transformer action, and operator rigidity -/

section SolutionSpace

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- The $k$-submodule $\{\xi \in \mathrm{ExpDiffExt}\; k \mid L(\xi) = 0\}$ of formal solutions of
a differential operator $L \in k(x)[\partial]$. -/
noncomputable def solutionSubmodule (L : DiffOp k) : Submodule k (ExpDiffExt k) :=
  LinearMap.ker (actAlgHom k L)

/-- Definitional unfolding of `ExpDiffExt.solutionSubmodule`. -/
theorem solutionSubmodule_def (L : DiffOp k) :
    solutionSubmodule L = LinearMap.ker (actAlgHom k L) := by
  rfl

@[simp, grind =]
theorem mem_solutionSubmodule_iff {L : DiffOp k} {ξ : ExpDiffExt k} :
    ξ ∈ solutionSubmodule L ↔ act L ξ = 0 := by
  rw [solutionSubmodule_def, LinearMap.mem_ker, actAlgHom_apply]

private theorem solutionSubmodule_eq_bot_of_diffOpOrder_eq_zero {L : DiffOp k}
    (hL : L ≠ 0) (hord : diffOpOrder L = 0) :
    solutionSubmodule L = ⊥ := by
  have hc0 : L.coeff 0 ≠ 0 := by
    have hlead : L.leadingCoeff ≠ 0 := TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hL
    rwa [TauCeti.OreExtension.leadingCoeff_def, show L.natDegree = 0 from hord] at hlead
  have hof0 : ofRatFunc k (L.coeff 0) ≠ 0 :=
    (map_ne_zero_iff _ ofRatFunc_injective).mpr hc0
  rw [eq_bot_iff]
  intro ξ hξ
  rw [mem_solutionSubmodule_iff, act_eq_sum, hord, Finset.sum_range_one,
    Function.iterate_zero_apply, mul_eq_zero] at hξ
  exact hξ.resolve_left hof0

private noncomputable def solutionSubmoduleEquivCompanion {L : DiffOp k} {m : ℕ}
    (hL : L ≠ 0) (hord : diffOpOrder L = m + 1) :
    solutionSubmodule L ≃ₗ[k]
      (ExpDiffExt.derivation k).solutionSubmodule
        (Derivation.diffCompanion fun j : Fin (m + 1) ↦
          -(ofRatFunc k (L.coeff (m + 1)))⁻¹ * ofRatFunc k (L.coeff j.val)) := by
  let c : ExpDiffExt k := ofRatFunc k (L.coeff (m + 1))
  have hc_rat : L.coeff (m + 1) ≠ 0 := by
    have hlead : L.leadingCoeff ≠ 0 := TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hL
    rwa [TauCeti.OreExtension.leadingCoeff_def, show L.natDegree = m + 1 from hord] at hlead
  have hc0 : c ≠ 0 := (map_ne_zero_iff _ ofRatFunc_injective).mpr hc_rat
  let a : Fin (m + 1) → ExpDiffExt k := fun j ↦ -c⁻¹ * ofRatFunc k (L.coeff j.val)
  have hker : solutionSubmodule L = LinearMap.ker ((ExpDiffExt.derivation k).scalarDiffOp a) := by
    ext ξ
    rw [mem_solutionSubmodule_iff, LinearMap.mem_ker]
    have hmul : c * (ExpDiffExt.derivation k).scalarDiffOp a ξ = act L ξ := by
      rw [Derivation.scalarDiffOp_apply, act_eq_sum, hord, Finset.sum_range_succ, mul_sub,
        Finset.mul_sum]
      have hsum : ∑ x : Fin (m + 1),
            c * (a x * (ExpDiffExt.derivation k)^[x.val] ξ) =
          -∑ i ∈ Finset.range (m + 1),
            ofRatFunc k (L.coeff i) * (ExpDiffExt.derivation k)^[i] ξ := by
        rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [a]
        rw [← mul_assoc, ← mul_assoc, mul_neg, mul_inv_cancel₀ hc0]
        ring
      rw [hsum, sub_neg_eq_add]
      dsimp only [c]
      ring
    rw [← hmul, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc0, Or.inr⟩
  exact (LinearEquiv.ofEq _ _ hker).trans ((ExpDiffExt.derivation k).jetSolutionLinearEquiv a)

private theorem exists_const_of_derivation_eq_zero :
    ∀ z : ExpDiffExt k, ExpDiffExt.derivation k z = 0 →
      ∃ c : k, algebraMap k (ExpDiffExt k) c = z :=
  fun _ hz ↦ ExpDiffExt.derivation_eq_zero_iff.mp hz

/-- For every nonzero differential operator $L \in k(x)[\partial]$, the solution space
`ExpDiffExt.solutionSubmodule L` is finite-dimensional over $k$. -/
theorem finiteDimensional_solutionSubmodule {L : DiffOp k} (hL : L ≠ 0) :
    FiniteDimensional k (solutionSubmodule L) := by
  rcases Nat.eq_zero_or_pos (diffOpOrder L) with h0 | hpos
  · rw [solutionSubmodule_eq_bot_of_diffOpOrder_eq_zero hL h0]
    infer_instance
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [Nat.succ_eq_add_one] at hm
    have hfd := (ExpDiffExt.derivation k).finiteDimensional_solutionSubmodule
      exists_const_of_derivation_eq_zero
      (Derivation.diffCompanion fun j : Fin (m + 1) ↦
        -(ofRatFunc k (L.coeff (m + 1)))⁻¹ * ofRatFunc k (L.coeff j.val))
    exact Module.Finite.equiv (solutionSubmoduleEquivCompanion hL hm).symm

private theorem finrank_solutionSubmodule_le {L : DiffOp k} (hL : L ≠ 0) :
    Module.finrank k (solutionSubmodule L) ≤ diffOpOrder L := by
  rcases Nat.eq_zero_or_pos (diffOpOrder L) with h0 | hpos
  · rw [solutionSubmodule_eq_bot_of_diffOpOrder_eq_zero hL h0, finrank_bot, h0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [Nat.succ_eq_add_one] at hm
    rw [(solutionSubmoduleEquivCompanion hL hm).finrank_eq, hm]
    simpa using (ExpDiffExt.derivation k).finrank_solutionSubmodule_le
      exists_const_of_derivation_eq_zero
      (Derivation.diffCompanion fun j : Fin (m + 1) ↦
        -(ofRatFunc k (L.coeff (m + 1)))⁻¹ * ofRatFunc k (L.coeff j.val))

/-- Any $k$-linearly independent family of $n$ solutions in `ExpDiffExt k` of a nonzero
differential operator $L \in k(x)[\partial]$ satisfies $n \le \mathrm{diffOpOrder}(L)$. -/
theorem card_le_diffOpOrder_of_linearIndependent_solutions {L : DiffOp k} {n : ℕ}
    {z : Fin n → ExpDiffExt k} (hL : L ≠ 0) (hlin : LinearIndependent k z)
    (hsol : ∀ i, act L (z i) = 0) :
    n ≤ diffOpOrder L := by
  have : FiniteDimensional k (solutionSubmodule L) := finiteDimensional_solutionSubmodule hL
  let z' : Fin n → solutionSubmodule L := fun i ↦ ⟨z i, mem_solutionSubmodule_iff.mpr (hsol i)⟩
  have hlin' : LinearIndependent k z' :=
    LinearIndependent.of_comp (solutionSubmodule L).subtype hlin
  calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ ≤ Module.finrank k (solutionSubmodule L) := hlin'.fintype_card_le_finrank
    _ ≤ diffOpOrder L := finrank_solutionSubmodule_le hL

/-- Any $k$-linearly independent $n$-tuple of solutions of a nonzero differential operator
$L \in k(x)[\partial]$ of order $n$ forms a $k$-basis of `ExpDiffExt.solutionSubmodule L`. -/
noncomputable def basisOfLinearIndependentSolutions {L : DiffOp k} {n : ℕ}
    {z : Fin n → ExpDiffExt k} (hL : L ≠ 0) (hord : diffOpOrder L = n)
    (hlin : LinearIndependent k z) (hsol : ∀ i, act L (z i) = 0) :
    Module.Basis (Fin n) k (solutionSubmodule L) :=
  have : FiniteDimensional k (solutionSubmodule L) := finiteDimensional_solutionSubmodule hL
  let z' : Fin n → solutionSubmodule L := fun i ↦ ⟨z i, mem_solutionSubmodule_iff.mpr (hsol i)⟩
  have hlin' : LinearIndependent k z' :=
    LinearIndependent.of_comp (solutionSubmodule L).subtype hlin
  have hfinrank : Module.finrank k (Submodule.span k (Set.range z')) =
      Module.finrank k (solutionSubmodule L) := by
    rw [finrank_span_eq_card hlin', Fintype.card_fin]
    exact le_antisymm
      (by simpa only [Fintype.card_fin] using hlin'.fintype_card_le_finrank)
      (hord ▸ finrank_solutionSubmodule_le hL)
  have hspan : Submodule.span k (Set.range z') = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfinrank
  Module.Basis.mk hlin' (by rw [hspan])

@[simp, grind =]
theorem coe_basisOfLinearIndependentSolutions_apply {L : DiffOp k} {n : ℕ}
    {z : Fin n → ExpDiffExt k} (hL : L ≠ 0) (hord : diffOpOrder L = n)
    (hlin : LinearIndependent k z) (hsol : ∀ i, act L (z i) = 0) (i : Fin n) :
    ((basisOfLinearIndependentSolutions hL hord hlin hsol i : solutionSubmodule L) :
        ExpDiffExt k) = z i := by
  simp [basisOfLinearIndependentSolutions]

/-- If $L_1$ is transformed into $L_2$ by $T$ (`TransformsInto L₁ L₂ T`), then `act T` maps
every solution of $L_1$ in `ExpDiffExt k` into `solutionSubmodule L₂`. -/
theorem act_mem_solutionSubmodule_of_transformsInto {L₁ L₂ T : DiffOp k}
    {ξ : ExpDiffExt k} (hT : TransformsInto L₁ L₂ T) (hξ : ξ ∈ solutionSubmodule L₁) :
    act T ξ ∈ solutionSubmodule L₂ := by
  obtain ⟨Q, hQ⟩ := hT.exists_mul_eq
  rw [mem_solutionSubmodule_iff] at hξ ⊢
  rw [← act_mul, hQ, act_mul, hξ, act_map_zero]

/-- If $L_1$ is transformed into $L_2$ by $T$, then `act T` does not annihilate any nonzero
solution of $L_1$ in `ExpDiffExt k`. -/
theorem act_ne_zero_of_transformsInto {L₁ L₂ T : DiffOp k} {ξ : ExpDiffExt k}
    (hT : TransformsInto L₁ L₂ T) (hξ : ξ ∈ solutionSubmodule L₁) (hξ0 : ξ ≠ 0) :
    act T ξ ≠ 0 := by
  obtain ⟨A, B, hbez⟩ := hT.exists_bezout
  intro hTξ
  apply hξ0
  have h1 := congrArg (fun P : DiffOp k ↦ act P ξ) hbez
  rw [act_add, act_mul, act_mul, hTξ, mem_solutionSubmodule_iff.mp hξ, act_map_zero, act_map_zero,
    add_zero, act_one] at h1
  exact h1.symm

/-- Two monic differential operators $L_1, L_2 \in k(x)[\partial]$ of order $n$ annihilating a
common $k$-linearly independent $n$-tuple of elements in `ExpDiffExt k` are equal. -/
theorem eq_of_monic_act_eq_zero_of_linearIndependent {L₁ L₂ : DiffOp k} {n : ℕ}
    {z : Fin n → ExpDiffExt k} (h₁ : L₁.Monic) (h₂ : L₂.Monic)
    (hord₁ : diffOpOrder L₁ = n) (hord₂ : diffOpOrder L₂ = n)
    (hlin : LinearIndependent k z) (hsol₁ : ∀ i, act L₁ (z i) = 0)
    (hsol₂ : ∀ i, act L₂ (z i) = 0) :
    L₁ = L₂ := by
  by_contra hne
  have hR : L₁ - L₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcoeff_ge : ∀ i, n ≤ i → (L₁ - L₂).coeff i = 0 := fun i hi ↦ by
    rw [TauCeti.OreExtension.coeff_sub]
    rcases eq_or_lt_of_le hi with rfl | hgt
    · have hc₁ : L₁.coeff n = 1 := by
        rw [show n = L₁.natDegree from hord₁.symm, ← TauCeti.OreExtension.leadingCoeff_def,
          TauCeti.OreExtension.monic_iff.mp h₁]
      have hc₂ : L₂.coeff n = 1 := by
        rw [show n = L₂.natDegree from hord₂.symm, ← TauCeti.OreExtension.leadingCoeff_def,
          TauCeti.OreExtension.monic_iff.mp h₂]
      rw [hc₁, hc₂, sub_self]
    · have hgt₁ : L₁.natDegree < i := by rwa [show L₁.natDegree = n from hord₁]
      have hgt₂ : L₂.natDegree < i := by rwa [show L₂.natDegree = n from hord₂]
      rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hgt₁,
        TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hgt₂, sub_self]
  have hlt : diffOpOrder (L₁ - L₂) < n := by
    by_contra! hge
    have hlead : (L₁ - L₂).coeff (diffOpOrder (L₁ - L₂)) ≠ 0 := by
      rw [← TauCeti.OreExtension.leadingCoeff_def]
      exact TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hR
    exact hlead (hcoeff_ge _ hge)
  have hsolR : ∀ i, act (L₁ - L₂) (z i) = 0 := fun i ↦ by
    rw [act_sub, hsol₁ i, hsol₂ i, sub_self]
  have hle := card_le_diffOpOrder_of_linearIndependent_solutions hR hlin hsolR
  omega

end SolutionSpace

/-! ### 4. Twisted Airy operators and exponential gauge reduction -/

section TwistedAiry

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- The twisted generalized Airy $k$-linear endomorphism $P(\delta + \eta) + Q(x)$ on
`ExpDiffExt k` associated to $P, Q \in k[X]$ and $\eta \in \mathrm{ExpDiffExt}\; k$. -/
noncomputable def twistedAiryEnd (P Q : k[X]) (η : ExpDiffExt k) :
    Module.End k (ExpDiffExt k) :=
  Polynomial.aeval ((ExpDiffExt.derivation k).toLinearMap + LinearMap.mulLeft k η) P +
    LinearMap.mulLeft k (ofRatFunc k (algebraMap k[X] (RatFunc k) Q))

/-- Definitional unfolding of `ExpDiffExt.twistedAiryEnd`. -/
theorem twistedAiryEnd_def (P Q : k[X]) (η : ExpDiffExt k) :
    twistedAiryEnd P Q η =
      Polynomial.aeval ((ExpDiffExt.derivation k).toLinearMap + LinearMap.mulLeft k η) P +
        LinearMap.mulLeft k (ofRatFunc k (algebraMap k[X] (RatFunc k) Q)) := by
  rfl

/-- Pointwise evaluation formula for `ExpDiffExt.twistedAiryEnd`. -/
theorem twistedAiryEnd_apply (P Q : k[X]) (η h : ExpDiffExt k) :
    twistedAiryEnd P Q η h =
      (Polynomial.aeval ((ExpDiffExt.derivation k).toLinearMap + LinearMap.mulLeft k η) P) h +
        ofRatFunc k (algebraMap k[X] (RatFunc k) Q) * h := by
  simp [twistedAiryEnd_def]

/-- `ExpDiffExt.twistedAiryEnd` extends `Papers.arxiv_2607_00359.twistedAiryEnd` along the
canonical embedding `TauCeti.puiseuxField k →+* ExpDiffExt k`. -/
@[simp, grind =]
theorem twistedAiryEnd_algebraMap_puiseux (P Q : k[X]) (η h : TauCeti.puiseuxField k) :
    ExpDiffExt.twistedAiryEnd P Q
        (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) η)
        (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)
        (Papers.arxiv_2607_00359.twistedAiryEnd P Q η h) := by
  let D_U : Module.End k (TauCeti.puiseuxField k) :=
    (dxDerivation k).toLinearMap + LinearMap.mulLeft k η
  let D_E : Module.End k (ExpDiffExt k) :=
    (ExpDiffExt.derivation k).toLinearMap +
      LinearMap.mulLeft k (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) η)
  have hstep : ∀ x : TauCeti.puiseuxField k,
      D_E (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) x) =
        algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) (D_U x) := fun x ↦ by
    simp only [D_E, D_U, LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply,
      derivation_algebraMap_puiseux, map_add, map_mul]
  have hpow : ∀ (j : ℕ) (x : TauCeti.puiseuxField k),
      (D_E ^ j) (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) x) =
        algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) ((D_U ^ j) x) := fun j ↦ by
    induction j with
    | zero => intro x; simp [one_apply_eq_self]
    | succ j ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, ih, hstep, ← mul_apply_eq_comp, ← pow_succ']
  have hP : (Polynomial.aeval D_E P) (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) =
      algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) ((Polynomial.aeval D_U P) h) := by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [map_add, LinearMap.add_apply, ih₁, ih₂, map_add, LinearMap.add_apply, map_add]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
        Module.algebraMap_end_apply, hpow, mul_apply_eq_comp, Module.algebraMap_end_apply,
        Algebra.smul_def, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply k (TauCeti.puiseuxField k) (ExpDiffExt k)]
  rw [ExpDiffExt.twistedAiryEnd_apply, Papers.arxiv_2607_00359.twistedAiryEnd_apply, map_add,
    map_mul, ofRatFunc_eq_algebraMap_toPuiseuxInf]
  exact congrArg (· + _) hP

/-- Exponential gauge reduction for `airyOp P Q`: for any $P, Q \in k[X]$ and
$\eta, h, E \in \mathrm{ExpDiffExt}\; k$ with $E \ne 0$ and $\delta(E) = \eta E$,
$E^{-1} (P(\partial) + Q(x))(E h) = (P(\partial + \eta) + Q(x))(h)$. -/
theorem inv_mul_act_airyOp_mul {P Q : k[X]} {η h E : ExpDiffExt k} (hE0 : E ≠ 0)
    (hEd : ExpDiffExt.derivation k E = η * E) :
    E⁻¹ * act (airyOp P Q) (E * h) = ExpDiffExt.twistedAiryEnd P Q η h := by
  let D : Module.End k (ExpDiffExt k) := (ExpDiffExt.derivation k).toLinearMap
  let D_η : Module.End k (ExpDiffExt k) := D + LinearMap.mulLeft k η
  have hstep : ∀ a : ExpDiffExt k, D (E * a) = E * D_η a := fun a ↦ by
    simp only [D, D_η, LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply,
      Derivation.leibniz, smul_eq_mul, hEd]
    ring
  have hpow : ∀ (j : ℕ) (a : ExpDiffExt k), (D ^ j) (E * a) = E * (D_η ^ j) a := fun j ↦ by
    induction j with
    | zero => intro a; simp [one_apply_eq_self]
    | succ j ih =>
      intro a
      rw [pow_succ', mul_apply_eq_comp, ih, hstep, ← mul_apply_eq_comp, ← pow_succ']
  have hP : (Polynomial.aeval D P) (E * h) = E * (Polynomial.aeval D_η P) h := by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [map_add, LinearMap.add_apply, ih₁, ih₂, map_add, LinearMap.add_apply, mul_add]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
        Module.algebraMap_end_apply, hpow, mul_apply_eq_comp, Module.algebraMap_end_apply,
        mul_smul_comm]
  have hQ : ofRatFunc k (algebraMap k[X] (RatFunc k) Q) * (E * h) =
      E * (ofRatFunc k (algebraMap k[X] (RatFunc k) Q) * h) := by
    ring
  rw [act_airyOp, ExpDiffExt.twistedAiryEnd_apply]
  change E⁻¹ * ((Polynomial.aeval D P) (E * h) +
      ofRatFunc k (algebraMap k[X] (RatFunc k) Q) * (E * h)) =
    (Polynomial.aeval D_η P) h + ofRatFunc k (algebraMap k[X] (RatFunc k) Q) * h
  rw [hP, hQ, ← mul_add, inv_mul_cancel_left₀ hE0]

/-- Exponential gauge reduction for `ExpDiffExt.expInt η`: for any $P, Q \in k[X]$,
$\eta \in \mathrm{puiseuxField}\; k$, and $h \in \mathrm{ExpDiffExt}\; k$,
$\exp(\int \eta\,dx)^{-1} (P(\partial) + Q(x))(\exp(\int \eta\,dx) h) =
(P(\partial + \eta) + Q(x))(h)$. -/
theorem expInt_inv_mul_act_airyOp_mul (P Q : k[X]) (η : TauCeti.puiseuxField k)
    (h : ExpDiffExt k) :
    (ExpDiffExt.expInt η)⁻¹ * act (airyOp P Q) (ExpDiffExt.expInt η * h) =
      ExpDiffExt.twistedAiryEnd P Q
        (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) η) h :=
  inv_mul_act_airyOp_mul (ExpDiffExt.expInt_ne_zero η) (ExpDiffExt.derivation_expInt η)

/-- An exponential-Puiseux product $\exp(\int \eta\,dx) h$ ($\eta, h \in \mathrm{puiseuxField}\; k$)
solves $(P(\partial) + Q(x))(\xi) = 0$ in `ExpDiffExt k` if and only if $h$ solves the twisted
equation $(P(\delta + \eta) + Q(x))(h) = 0$ in `TauCeti.puiseuxField k`. -/
theorem act_airyOp_expInt_mul_eq_zero_iff (P Q : k[X]) (η h : TauCeti.puiseuxField k) :
    act (airyOp P Q)
        (ExpDiffExt.expInt η * algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k) h) = 0 ↔
      Papers.arxiv_2607_00359.twistedAiryEnd P Q η h = 0 := by
  have hEinv : (ExpDiffExt.expInt η)⁻¹ ≠ 0 := inv_ne_zero (ExpDiffExt.expInt_ne_zero η)
  rw [← mul_eq_zero_iff_left hEinv, expInt_inv_mul_act_airyOp_mul,
    twistedAiryEnd_algebraMap_puiseux,
    map_eq_zero_iff _ (algebraMap (TauCeti.puiseuxField k) (ExpDiffExt k)).injective]

end TwistedAiry

end ExpDiffExt

end Papers.arxiv_2607_00359
