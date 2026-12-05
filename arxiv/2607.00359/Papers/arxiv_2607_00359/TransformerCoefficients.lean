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
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Local Laurent Expansions and Polynomial Coefficients of Differential Transformers

This module formalizes the local Laurent-series expansion of rational functions and linear
differential operators at an arbitrary finite point $c \in k$, Cauchy–Kowalevski regularity and
power-series fundamental bases for monic polynomial-coefficient operators, and the theorem that any
reduced-order transformer between generalized Airy operators of the same positive type has
polynomial coefficients (`arXiv:2607.00359v1`, Section 4):

1. **Local Laurent expansion at $c \in k$ (`toLaurentAt`)**: shifting a polynomial
   $p \in k[X]$ to $p(X + c)$ and embedding into `LaurentSeries k` extends via fraction-ring
   localization to a $k$-algebra embedding
   `Papers.arxiv_2607_00359.toLaurentAt c : RatFunc k →ₐ[k] LaurentSeries k`
   that sends `RatFunc.X` to $X + c$, intertwines `RatFunc.deriv` with `LaurentSeries.derivative k`,
   and characterizes polynomials over an algebraically closed field $k$ as those rational functions
   having nonnegative Laurent order at every $c \in k$
   (`Papers.arxiv_2607_00359.mem_range_algebraMap_of_forall_orderTop_nonneg`).
2. **Differential operator action on `LaurentSeries k` (`actLaurentAtAlgHom`)**:
   lifting left multiplication by `Papers.arxiv_2607_00359.toLaurentAt c f` and
   `LaurentSeries.derivative k` via the universal property of the Ore extension defines a
   $k$-algebra homomorphism
   `Papers.arxiv_2607_00359.actLaurentAtAlgHom c : DiffOp k →ₐ[k] Module.End k (LaurentSeries k)`.
3. **Cauchy–Kowalevski regularity and local Wronskian invertibility**: in characteristic zero,
   every Laurent-series solution of $L(y) = 0$ at $c \in k$ for a monic operator
   $L \in k[x][\partial]$ lies in $k\llbracket x - c \rrbracket$
   (`Papers.arxiv_2607_00359.orderTop_nonneg_of_actLaurentAtAlgHom_eq_zero`), and $L(y) = 0$ admits
   a canonical power-series fundamental family `Papers.arxiv_2607_00359.localFundamentalBasis c L n`
   whose Wronskian matrix `Papers.arxiv_2607_00359.localWronskianMatrix c L n` reduces to the
   identity at the constant term and is invertible over `PowerSeries k`
   (`Papers.arxiv_2607_00359.isUnit_localWronskianMatrix`).
4. **Polynomial coefficients of reduced-order transformers**: if $L_1, L_2 \in k[x][\partial]$ are
   monic over an algebraically closed field $k$ of characteristic zero and $T \in k(x)[\partial]$
   transforms $L_1$ into $L_2$ with $\mathrm{ord}(T) < \mathrm{ord}(L_1)$, then
   $T \in k[x][\partial]$ (`mem_polyDiffOpSubalgebra_of_monic_transformsInto`),
   specializing directly to generalized Airy operators of type $(n, m)$ with $nm \ne 0$
   (`Papers.arxiv_2607_00359.mem_polyDiffOpSubalgebra_of_transformsInto`).

## Main declarations

- `Papers.arxiv_2607_00359.toLaurentAt`, `Papers.arxiv_2607_00359.toLaurentAt_algebraMap`,
  `Papers.arxiv_2607_00359.toLaurentAt_X`, `Papers.arxiv_2607_00359.toLaurentAt_C`,
  `Papers.arxiv_2607_00359.derivative_toLaurentAt`,
  `Papers.arxiv_2607_00359.mem_range_algebraMap_of_forall_orderTop_nonneg`: local Laurent
  expansion at $c \in k$, derivation compatibility, and pole-free polynomial characterization over
  algebraically closed fields.
- `Papers.arxiv_2607_00359.actLaurentAtAlgHom`,
  `Papers.arxiv_2607_00359.actLaurentAtAlgHom_apply`: left action of `DiffOp k` on
  `LaurentSeries k` centered at $c \in k$.
- `Papers.arxiv_2607_00359.orderTop_nonneg_of_actLaurentAtAlgHom_eq_zero`,
  `Papers.arxiv_2607_00359.exists_powerSeries_of_actLaurentAtAlgHom_eq_zero`,
  `Papers.arxiv_2607_00359.localFundamentalBasis`,
  `Papers.arxiv_2607_00359.actLaurentAtAlgHom_localFundamentalBasis`,
  `Papers.arxiv_2607_00359.localWronskianMatrix`,
  `Papers.arxiv_2607_00359.isUnit_localWronskianMatrix`: absence of poles for Laurent solutions
  of monic operators in $k[x][\partial]$, formal power-series fundamental solutions, and Wronskian
  invertibility over `PowerSeries k`.
- `Papers.arxiv_2607_00359.mem_polyDiffOpSubalgebra_of_monic_transformsInto`,
  `Papers.arxiv_2607_00359.mem_polyDiffOpSubalgebra_of_transformsInto`: polynomiality of
  reduced-order differential transformers.

## Source correspondence

- Section 4, Lemma 4.3, `\label{LM:coefficientsoftransformer}`
  (`equivalenceofAiryoperators.tex`, lines 948–971):
  `Papers.arxiv_2607_00359.orderTop_nonneg_of_actLaurentAtAlgHom_eq_zero`,
  `Papers.arxiv_2607_00359.localFundamentalBasis`,
  `Papers.arxiv_2607_00359.actLaurentAtAlgHom_localFundamentalBasis`,
  `Papers.arxiv_2607_00359.isUnit_localWronskianMatrix`,
  `Papers.arxiv_2607_00359.mem_polyDiffOpSubalgebra_of_monic_transformsInto`,
  `Papers.arxiv_2607_00359.mem_polyDiffOpSubalgebra_of_transformsInto`.
-/

public section

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries

namespace Papers.arxiv_2607_00359

open RatFunc

/-! ### 1. Local Laurent-series expansion at $c \in k$ -/

section LocalLaurentExpansion

section Field

variable {k : Type*} [Field k]

private def polyToLaurentAt (c : k) : k[X] →ₐ[k] LaurentSeries k :=
  (IsScalarTower.toAlgHom k (PowerSeries k) (LaurentSeries k)).comp
    ((IsScalarTower.toAlgHom k k[X] (PowerSeries k)).comp
      (Polynomial.aeval (Polynomial.X + Polynomial.C c)))

private theorem polyToLaurentAt_apply (c : k) (p : k[X]) :
    polyToLaurentAt c p =
      (((p.comp (Polynomial.X + Polynomial.C c) : k[X]) : PowerSeries k) : LaurentSeries k) := by
  have haeval : Polynomial.aeval (Polynomial.X + Polynomial.C c) p =
      p.comp (Polynomial.X + Polynomial.C c) := by
    rw [Polynomial.aeval_def, Polynomial.comp]
    rfl
  simp only [polyToLaurentAt, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, haeval]
  rfl

private theorem polyToLaurentAt_injective (c : k) :
    Function.Injective (polyToLaurentAt c) := by
  intro p q hpq
  rw [polyToLaurentAt_apply, polyToLaurentAt_apply] at hpq
  have hcomp : p.comp (Polynomial.X + Polynomial.C c) = q.comp (Polynomial.X + Polynomial.C c) :=
    Polynomial.coe_injective k (HahnSeries.ofPowerSeries_injective hpq)
  calc
    p = (p.comp (Polynomial.X + Polynomial.C c)).comp (Polynomial.X - Polynomial.C c) := by
      rw [Polynomial.comp_assoc]; simp
    _ = (q.comp (Polynomial.X + Polynomial.C c)).comp (Polynomial.X - Polynomial.C c) := by
      rw [hcomp]
    _ = q := by
      rw [Polynomial.comp_assoc]; simp

/-- The local Laurent-series expansion $k(x) \to k\mathopen{(\!(}x - c\mathclose{)\!)}$ centered at
$c \in k$, sending the rational indeterminate `RatFunc.X` to `X + c` in `LaurentSeries k` (where the
Laurent uniformizer `X` represents $x - c$). -/
def toLaurentAt (c : k) : RatFunc k →ₐ[k] LaurentSeries k :=
  IsFractionRing.liftAlgHom (K := RatFunc k) (polyToLaurentAt_injective c)

/-- On polynomials $p \in k[X]$, `toLaurentAt c` shifts the indeterminate by $c$ and embeds
$p(X + c)$ as a formal power series into `LaurentSeries k`. -/
theorem toLaurentAt_algebraMap (c : k) (p : k[X]) :
    toLaurentAt c (algebraMap k[X] (RatFunc k) p) =
      (((p.comp (Polynomial.X + Polynomial.C c) : k[X]) : PowerSeries k) : LaurentSeries k) := by
  rw [toLaurentAt, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact polyToLaurentAt_apply c p

@[simp, grind =]
theorem toLaurentAt_X (c : k) :
    toLaurentAt c RatFunc.X = HahnSeries.single 1 1 + HahnSeries.C c := by
  rw [← RatFunc.algebraMap_X, toLaurentAt_algebraMap, Polynomial.X_comp, Polynomial.coe_add,
    Polynomial.coe_X, Polynomial.coe_C, PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C]

@[simp, grind =]
theorem toLaurentAt_C (c a : k) :
    toLaurentAt c (RatFunc.C a) = HahnSeries.C a := by
  rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, HahnSeries.ofPowerSeries_C]

/-- The local Laurent expansion `toLaurentAt c` is injective for every $c \in k$. -/
theorem toLaurentAt_injective (c : k) : Function.Injective (toLaurentAt c) :=
  (toLaurentAt c).toRingHom.injective

private theorem orderTop_coe_powerSeries_nonneg (g : PowerSeries k) :
    (0 : WithTop ℤ) ≤ (g : LaurentSeries k).orderTop := by
  refine HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ ?_
  have hn' : n < 0 := by exact_mod_cast hn
  rw [PowerSeries.coeff_coe, ite_eq_left hn']

/-- Every polynomial $p \in k[X]$ has nonnegative Laurent order at every point $c \in k$. -/
theorem orderTop_toLaurentAt_algebraMap_nonneg (c : k) (p : k[X]) :
    (0 : WithTop ℤ) ≤ (toLaurentAt c (algebraMap k[X] (RatFunc k) p)).orderTop := by
  rw [toLaurentAt_algebraMap]
  exact orderTop_coe_powerSeries_nonneg _

private theorem coeff_zero_toLaurentAt_algebraMap (c : k) (p : k[X]) :
    (toLaurentAt c (algebraMap k[X] (RatFunc k) p)).coeff 0 = p.eval c := by
  rw [toLaurentAt_algebraMap, PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_zero,
    Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]

private theorem derivative_toLaurentAt_algebraMap (c : k) (p : k[X]) :
    LaurentSeries.derivative k (toLaurentAt c (algebraMap k[X] (RatFunc k) p)) =
      toLaurentAt c (RatFunc.deriv (algebraMap k[X] (RatFunc k) p)) := by
  rw [toLaurentAt_algebraMap, ← PowerSeries.coe_derivative, PowerSeries.derivative_coe,
    Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul, RatFunc.deriv_algebraMap, toLaurentAt_algebraMap]

/-- The local Laurent expansion `toLaurentAt c` intertwines the rational-function formal
derivative `RatFunc.deriv` with `LaurentSeries.derivative k`. -/
theorem derivative_toLaurentAt (c : k) (f : RatFunc k) :
    LaurentSeries.derivative k (toLaurentAt c f) = toLaurentAt c (RatFunc.deriv f) := by
  conv_lhs => rw [← f.num_div_denom]
  conv_rhs => rw [← f.num_div_denom]
  rw [map_div₀, LaurentSeries.derivative_div, derivative_toLaurentAt_algebraMap,
    derivative_toLaurentAt_algebraMap, RatFunc.deriv_algebraMap, RatFunc.deriv_algebraMap,
    RatFunc.deriv_div]
  simp only [map_div₀, map_sub, map_mul, map_pow]

end Field

section AlgClosed

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field $k$, a rational function $f \in k(x)$ whose local Laurent
expansion has nonnegative order at every finite point $c \in k$ is a polynomial. -/
theorem mem_range_algebraMap_of_forall_orderTop_nonneg {f : RatFunc k}
    (hf : ∀ c : k, (0 : WithTop ℤ) ≤ (toLaurentAt c f).orderTop) :
    f ∈ Set.range (algebraMap k[X] (RatFunc k)) := by
  set p := f.num
  set q := f.denom
  have hq_monic : q.Monic := f.monic_denom
  have hq_ne : q ≠ 0 := f.denom_ne_zero
  have hcop : IsCoprime p q := f.isCoprime_num_denom
  have hdeg0 : q.natDegree = 0 := by
    by_contra hdeg
    have hq_deg_ne : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq_ne]
      exact_mod_cast hdeg
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q hq_deg_ne
    rw [Polynomial.IsRoot.def] at hc
    have hp_eval : p.eval c ≠ 0 := by
      obtain ⟨a, b, hab⟩ := hcop
      intro hp0
      have heval := congrArg (Polynomial.eval c) hab
      simp [hc, hp0] at heval
    have hord_p : (toLaurentAt c (algebraMap k[X] (RatFunc k) p)).orderTop = 0 := by
      refine le_antisymm ?_ (orderTop_toLaurentAt_algebraMap_nonneg c p)
      have hc0 : (toLaurentAt c (algebraMap k[X] (RatFunc k) p)).coeff 0 ≠ 0 := by
        rwa [coeff_zero_toLaurentAt_algebraMap]
      simpa using HahnSeries.orderTop_le_of_coeff_ne_zero hc0
    have hord_q : (1 : WithTop ℤ) ≤ (toLaurentAt c (algebraMap k[X] (RatFunc k) q)).orderTop := by
      refine HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ ?_
      have hn1 : n < 1 := by exact_mod_cast hn
      rcases lt_or_eq_of_le (by omega : n ≤ 0) with hneg | rfl
      · rw [toLaurentAt_algebraMap, PowerSeries.coeff_coe, ite_eq_left hneg]
      · rw [coeff_zero_toLaurentAt_algebraMap, hc]
    have hmul : algebraMap k[X] (RatFunc k) p = f * algebraMap k[X] (RatFunc k) q :=
      ((div_eq_iff (RatFunc.algebraMap_ne_zero hq_ne)).mp f.num_div_denom)
    have hmul_L :
        toLaurentAt c f * toLaurentAt c (algebraMap k[X] (RatFunc k) q) =
          toLaurentAt c (algebraMap k[X] (RatFunc k) p) := by
      rw [← map_mul, hmul]
    have hineq : (1 : WithTop ℤ) ≤ (0 : WithTop ℤ) := by
      calc
        (1 : WithTop ℤ) = 0 + 1 := (zero_add 1).symm
        _ ≤ (toLaurentAt c f).orderTop +
              (toLaurentAt c (algebraMap k[X] (RatFunc k) q)).orderTop :=
            add_le_add (hf c) hord_q
        _ ≤ (toLaurentAt c f * toLaurentAt c (algebraMap k[X] (RatFunc k) q)).orderTop :=
            HahnSeries.orderTop_add_le_mul
        _ = 0 := by rw [hmul_L, hord_p]
    exact absurd (WithTop.coe_le_coe.mp hineq) (by omega)
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hdeg0
  refine ⟨p, ?_⟩
  have hdiv := f.num_div_denom
  simpa [p, q, hq1] using hdiv

end AlgClosed

end LocalLaurentExpansion

/-! ### 2. Action of `DiffOp k` on `LaurentSeries k` at $c \in k$ -/

section ActionOnLaurentSeries

variable {k : Type*} [Field k]

variable (k) in
private def laurentMulLeftAlgHom :
    LaurentSeries k →ₐ[k] Module.End k (LaurentSeries k) where
  toFun g :=
    { toFun := fun y ↦ g * y
      map_add' := mul_add g
      map_smul' := fun a y ↦ by
        rw [RingHom.id_apply, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul,
          ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, mul_left_comm] }
  map_one' := LinearMap.ext one_mul
  map_mul' g₁ g₂ := LinearMap.ext (mul_assoc g₁ g₂)
  map_zero' := LinearMap.ext zero_mul
  map_add' g₁ g₂ := LinearMap.ext fun y ↦ add_mul g₁ g₂ y
  commutes' a := LinearMap.ext fun y ↦ by
    simp [Module.algebraMap_end_apply, TauCeti.laurentSeries_algebraMap_mul_eq_smul]

@[simp]
private theorem laurentMulLeftAlgHom_apply (g y : LaurentSeries k) :
    laurentMulLeftAlgHom k g y = g * y := rfl

private theorem laurentDeriv_comm_mulLeft (c : k) (f : RatFunc k) :
    (LaurentSeries.derivative k : Module.End k (LaurentSeries k)) *
        ((laurentMulLeftAlgHom k).comp (toLaurentAt c)) f =
      ((laurentMulLeftAlgHom k).comp (toLaurentAt c)) (AlgHom.id k (RatFunc k) f) *
          (LaurentSeries.derivative k : Module.End k (LaurentSeries k)) +
        ((laurentMulLeftAlgHom k).comp (toLaurentAt c))
          ((derivation k).toSigmaDerivation f) := by
  apply LinearMap.ext
  intro y
  simp only [mul_apply_eq_comp, AlgHom.comp_apply, laurentMulLeftAlgHom_apply,
    AlgHom.id_apply, LinearMap.add_apply, Derivation.toSigmaDerivation_apply,
    derivation_apply]
  rw [LaurentSeries.derivative_mul, derivative_toLaurentAt]
  ring

/-- The $k$-algebra homomorphism into `Module.End k (LaurentSeries k)` giving the action of
`DiffOp k` on local Laurent series centered at $c \in k$, sending multiplication by $f \in k(x)$ to
multiplication by `toLaurentAt c f` and $\partial$ to `LaurentSeries.derivative k`. -/
def actLaurentAtAlgHom (c : k) : DiffOp k →ₐ[k] Module.End k (LaurentSeries k) :=
  TauCeti.OreExtension.liftAlgHom ((laurentMulLeftAlgHom k).comp (toLaurentAt c))
    (LaurentSeries.derivative k : Module.End k (LaurentSeries k)) (laurentDeriv_comm_mulLeft c)

private theorem actLaurentAtAlgHom_eq_liftAlgHom (c : k) :
    actLaurentAtAlgHom c =
      TauCeti.OreExtension.liftAlgHom ((laurentMulLeftAlgHom k).comp (toLaurentAt c))
        (LaurentSeries.derivative k : Module.End k (LaurentSeries k))
        (laurentDeriv_comm_mulLeft c) := rfl

/-- Composition law `(L₁ * L₂)(y) = L₁(L₂(y))` for the local Laurent action of `DiffOp k`. -/
theorem actLaurentAtAlgHom_mul_apply (c : k) (L₁ L₂ : DiffOp k) (y : LaurentSeries k) :
    actLaurentAtAlgHom c (L₁ * L₂) y = actLaurentAtAlgHom c L₁ (actLaurentAtAlgHom c L₂ y) := by
  rw [map_mul, mul_apply_eq_comp]

@[simp, grind =]
theorem actLaurentAtAlgHom_C_apply (c : k) (f : RatFunc k) (y : LaurentSeries k) :
    actLaurentAtAlgHom c (TauCeti.OreExtension.C f) y = toLaurentAt c f * y := by
  rw [actLaurentAtAlgHom_eq_liftAlgHom, TauCeti.OreExtension.liftAlgHom_C, AlgHom.comp_apply,
    laurentMulLeftAlgHom_apply]

@[simp, grind =]
theorem actLaurentAtAlgHom_X_apply (c : k) (y : LaurentSeries k) :
    actLaurentAtAlgHom c (TauCeti.OreExtension.X : DiffOp k) y =
      LaurentSeries.derivative k y := by
  rw [actLaurentAtAlgHom_eq_liftAlgHom, TauCeti.OreExtension.liftAlgHom_X]

/-- Iterated powers of `X` act on `LaurentSeries k` at `c` by iterated differentiation. -/
theorem actLaurentAtAlgHom_X_pow_apply (c : k) (i : ℕ) (y : LaurentSeries k) :
    actLaurentAtAlgHom c ((TauCeti.OreExtension.X : DiffOp k) ^ i) y =
      (LaurentSeries.derivative k)^[i] y := by
  rw [map_pow, actLaurentAtAlgHom_eq_liftAlgHom, TauCeti.OreExtension.liftAlgHom_X,
    pow_apply_eq_iterate]

private theorem actLaurentAtAlgHom_monomial_apply (c : k) (i : ℕ) (f : RatFunc k)
    (y : LaurentSeries k) :
    actLaurentAtAlgHom c (TauCeti.OreExtension.monomial i f) y =
      toLaurentAt c f * (LaurentSeries.derivative k)^[i] y := by
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, actLaurentAtAlgHom_mul_apply,
    actLaurentAtAlgHom_X_pow_apply, actLaurentAtAlgHom_C_apply]

/-- Explicit differential expansion of `actLaurentAtAlgHom c L y` up to the operator order
`diffOpOrder L`. -/
theorem actLaurentAtAlgHom_apply (c : k) (L : DiffOp k) (y : LaurentSeries k) :
    actLaurentAtAlgHom c L y =
      ∑ i ∈ Finset.range (diffOpOrder L + 1),
        toLaurentAt c (L.coeff i) * (LaurentSeries.derivative k)^[i] y := by
  have hsum : L = ∑ i ∈ Finset.range (diffOpOrder L + 1),
      TauCeti.OreExtension.monomial i (L.coeff i) := by
    conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq L]
    refine Finset.sum_subset (fun i hi ↦ ?_) fun i _ hi ↦ ?_
    · have hne : L.coeff i ≠ 0 := by simpa [TauCeti.OreExtension.coeff_def] using hi
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (TauCeti.OreExtension.le_natDegree_of_ne_zero hne))
    · have h0 : L.coeff i = 0 := by simpa [TauCeti.OreExtension.coeff_def] using hi
      rw [h0, map_zero]
  conv_lhs => rw [hsum]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ actLaurentAtAlgHom_monomial_apply c i (L.coeff i) y

private theorem actLaurentAtAlgHom_eq_sum_fin (c : k) {L : DiffOp k} {n : ℕ}
    (hord : diffOpOrder L < n) (y : LaurentSeries k) :
    actLaurentAtAlgHom c L y =
      ∑ i : Fin n, toLaurentAt c (L.coeff i.val) * (LaurentSeries.derivative k)^[i.val] y := by
  rw [actLaurentAtAlgHom_apply, Fin.sum_univ_eq_sum_range
    (fun i ↦ toLaurentAt c (L.coeff i) * (LaurentSeries.derivative k)^[i] y)]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
  have hlt : diffOpOrder L < i := by
    rw [Finset.mem_range] at hi
    omega
  rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hlt, map_zero, zero_mul]

end ActionOnLaurentSeries

/-! ### 3. Cauchy–Kowalevski regularity and power-series fundamental bases -/

section CauchyKowalevski

section Field

variable {k : Type*} [Field k]

private theorem coeff_mul_eq_zero_of_lt_add {u v : LaurentSeries k} {a b r : ℤ}
    (hu : ∀ m < a, u.coeff m = 0) (hv : ∀ m < b, v.coeff m = 0) (hr : r < a + b) :
    (u * v).coeff r = 0 := by
  by_contra hne
  have hmem : r ∈ (u * v).support := by rwa [HahnSeries.mem_support]
  obtain ⟨i, hi, j, hj, rfl⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hmem)
  rw [HahnSeries.mem_support] at hi hj
  have hai : a ≤ i := not_lt.mp fun hlt ↦ hi (hu i hlt)
  have hbj : b ≤ j := not_lt.mp fun hlt ↦ hj (hv j hlt)
  omega

private theorem coeff_iterate_derivative_eq_zero_of_lt {y : LaurentSeries k} {s : ℤ}
    (hy : ∀ m < s, y.coeff m = 0) (i : ℕ) (r : ℤ) (hr : r < s - (i : ℤ)) :
    ((LaurentSeries.derivative k)^[i] y).coeff r = 0 := by
  induction i generalizing r with
  | zero => exact hy r (by simpa using hr)
  | succ i ih =>
    rw [Function.iterate_succ_apply', LaurentSeries.coeff_derivative, ih (r + 1) (by omega),
      smul_zero]

private theorem coeff_iterate_derivative_sub_nat (y : LaurentSeries k) (s : ℤ) (i : ℕ) :
    ((LaurentSeries.derivative k)^[i] y).coeff (s - (i : ℤ)) =
      (∏ j ∈ Finset.range i, ((s - (j : ℤ) : ℤ) : k)) * y.coeff s := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsub : s - ((i + 1 : ℕ) : ℤ) = s - (i : ℤ) - 1 := by omega
    rw [Function.iterate_succ_apply', hsub, LaurentSeries.coeff_derivative_sub_one, zsmul_eq_mul,
      ih, Finset.prod_range_succ]
    ring

private theorem coe_iterate_derivative_powerSeries (g : PowerSeries k) (i : ℕ) :
    (((PowerSeries.derivative (R := k))^[i] g : PowerSeries k) : LaurentSeries k) =
      (LaurentSeries.derivative k)^[i] (g : LaurentSeries k) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coe_derivative, ih,
      Function.iterate_succ_apply']

private def localCoeffPowerSeries (c : k) (L : DiffOp k) (i : ℕ) : PowerSeries k :=
  PowerSeries.mk fun m ↦ (toLaurentAt c (L.coeff i)).coeff (m : ℤ)

private theorem coe_localCoeffPowerSeries {c : k} {L : DiffOp k}
    (hL : L ∈ polyDiffOpSubalgebra k) (i : ℕ) :
    ((localCoeffPowerSeries c L i : PowerSeries k) : LaurentSeries k) =
      toLaurentAt c (L.coeff i) := by
  obtain ⟨p, hp⟩ := mem_polyDiffOpSubalgebra_iff.mp hL i
  ext r
  rw [PowerSeries.coeff_coe]
  split_ifs with hr
  · symm
    rw [← hp]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_lt_of_le (by exact_mod_cast hr) (orderTop_toLaurentAt_algebraMap_nonneg c p))
  · rw [localCoeffPowerSeries, PowerSeries.coeff_mk, Int.natCast_natAbs,
      abs_of_nonneg (not_lt.mp hr)]

private def localBasisCoeff (c : k) (L : DiffOp k) (n : ℕ) (j : Fin n) : ℕ → k :=
  WellFounded.fix Nat.lt_wfRel.wf fun m rec ↦
    if _ : m < n then
      if m = j.val then ((m.factorial : ℕ) : k)⁻¹ else 0
    else
      -((((m - n + 1).ascFactorial n : ℕ) : k))⁻¹ *
        ∑ i ∈ (Finset.range n).attach,
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (m - n)).attach,
            PowerSeries.coeff p.1.1 (localCoeffPowerSeries c L i.1) *
              ((((p.1.2 + 1).ascFactorial i.1 : ℕ) : k) *
                rec (p.1.2 + i.1) (by
                  have hi : i.1 < n := Finset.mem_range.mp i.2
                  have hp : p.1.1 + p.1.2 = m - n :=
                    Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
                  change p.1.2 + i.1 < m
                  omega))

private theorem localBasisCoeff_of_lt (c : k) (L : DiffOp k) {n : ℕ} (j : Fin n) {m : ℕ}
    (hm : m < n) :
    localBasisCoeff c L n j m = if m = j.val then ((m.factorial : ℕ) : k)⁻¹ else 0 := by
  rw [localBasisCoeff, WellFounded.fix_eq, dite_eq_left hm]

private theorem localBasisCoeff_add (c : k) (L : DiffOp k) (n : ℕ) (j : Fin n) (M : ℕ) :
    localBasisCoeff c L n j (M + n) =
      -((((M + 1).ascFactorial n : ℕ) : k))⁻¹ *
        ∑ i ∈ Finset.range n,
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
            PowerSeries.coeff p.1 (localCoeffPowerSeries c L i) *
              ((((p.2 + 1).ascFactorial i : ℕ) : k) *
                localBasisCoeff c L n j (p.2 + i)) := by
  have hnot : ¬ M + n < n := by omega
  conv_lhs => rw [localBasisCoeff, WellFounded.fix_eq]
  rw [dite_eq_right hnot]
  change -((((M + n - n + 1).ascFactorial n : ℕ) : k))⁻¹ *
      ∑ x ∈ (Finset.range n).attach,
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (M + n - n)).attach,
          PowerSeries.coeff p.1.1 (localCoeffPowerSeries c L x.1) *
            ((((p.1.2 + 1).ascFactorial x.1 : ℕ) : k) *
              localBasisCoeff c L n j (p.1.2 + x.1)) = _
  rw [Finset.sum_attach (Finset.range n) (fun i ↦
    ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (M + n - n)).attach,
      PowerSeries.coeff p.1.1 (localCoeffPowerSeries c L i) *
        ((((p.1.2 + 1).ascFactorial i : ℕ) : k) *
          localBasisCoeff c L n j (p.1.2 + i)))]
  have hsub : M + n - n = M := Nat.add_sub_cancel M n
  rw [hsub]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal M) (fun p ↦
    PowerSeries.coeff p.1 (localCoeffPowerSeries c L i) *
      ((((p.2 + 1).ascFactorial i : ℕ) : k) * localBasisCoeff c L n j (p.2 + i)))

/-- The canonical formal power-series fundamental family `Fin n → PowerSeries k` at $c \in k$
associated to a differential operator $L$ of order $n$, normalized by
`constantCoeff ((d/dX)^[r] (f j)) = δ_{r, j}` for `r, j : Fin n` and constructed recursively by
Cauchy–Kowalevski coefficient matching. -/
def localFundamentalBasis (c : k) (L : DiffOp k) (n : ℕ) (j : Fin n) : PowerSeries k :=
  PowerSeries.mk (localBasisCoeff c L n j)

/-- Explicit formula for `localFundamentalBasis` on coefficients below `n`. -/
theorem coeff_localFundamentalBasis_of_lt (c : k) (L : DiffOp k) {n : ℕ} (j : Fin n) {m : ℕ}
    (hm : m < n) :
    PowerSeries.coeff m (localFundamentalBasis c L n j) =
      if m = j.val then ((m.factorial : ℕ) : k)⁻¹ else 0 := by
  rw [localFundamentalBasis, PowerSeries.coeff_mk, localBasisCoeff_of_lt c L j hm]

/-- The $n \times n$ Wronskian matrix of `localFundamentalBasis c L n` in
`Matrix (Fin n) (Fin n) (PowerSeries k)`, with $(r, j)$-entry `(d/dX)^[r] (f_j)`. -/
def localWronskianMatrix (c : k) (L : DiffOp k) (n : ℕ) :
    Matrix (Fin n) (Fin n) (PowerSeries k) :=
  Matrix.of fun r j ↦ (PowerSeries.derivative (R := k))^[r.val] (localFundamentalBasis c L n j)

/-- Definitional unfolding of `localWronskianMatrix`. -/
theorem localWronskianMatrix_def (c : k) (L : DiffOp k) (n : ℕ) :
    localWronskianMatrix c L n =
      Matrix.of fun r j ↦
        (PowerSeries.derivative (R := k))^[r.val] (localFundamentalBasis c L n j) := by rfl

@[simp, grind =]
theorem localWronskianMatrix_apply (c : k) (L : DiffOp k) {n : ℕ} (r j : Fin n) :
    localWronskianMatrix c L n r j =
      (PowerSeries.derivative (R := k))^[r.val] (localFundamentalBasis c L n j) := by rfl

end Field

section CharZeroBasis

variable {k : Type*} [Field k] [CharZero k]

/-- Over a field $k$ of characteristic zero, any Laurent-series solution
$y \in k\mathopen{(\!(}X\mathclose{)\!)}$ of $L(y) = 0$ at $c \in k$ for a monic operator
$L \in k[x][\partial]$ has nonnegative Laurent order (`0 ≤ y.orderTop`). -/
theorem orderTop_nonneg_of_actLaurentAtAlgHom_eq_zero (c : k) {L : DiffOp k}
    (hL : L ∈ polyDiffOpSubalgebra k) (hmon : L.Monic) {y : LaurentSeries k}
    (hy : actLaurentAtAlgHom c L y = 0) :
    (0 : WithTop ℤ) ≤ y.orderTop := by
  by_contra hneg
  have hlt0 : y.orderTop < 0 := lt_of_not_ge hneg
  have hy_ne : y ≠ 0 := by
    rintro rfl
    simp at hlt0
  set s : ℤ := y.order
  have hs_eq : (s : WithTop ℤ) = y.orderTop := HahnSeries.order_eq_orderTop_of_ne_zero hy_ne
  have hs_neg : s < 0 := by
    rw [← hs_eq] at hlt0
    exact_mod_cast hlt0
  have hys_ne : y.coeff s ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hy_ne
  have hy_below : ∀ m < s, y.coeff m = 0 := fun m hm ↦ HahnSeries.coeff_eq_zero_of_lt_order hm
  set n : ℕ := diffOpOrder L
  have htop_coeff : L.coeff n = 1 := by
    rw [← TauCeti.OreExtension.leadingCoeff_def]
    exact TauCeti.OreExtension.monic_iff.mp hmon
  have htop_ne : ((LaurentSeries.derivative k)^[n] y).coeff (s - (n : ℤ)) ≠ 0 := by
    rw [coeff_iterate_derivative_sub_nat]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_) hys_ne
    exact Int.cast_ne_zero.mpr (by omega)
  have hlow_zero : ∀ i ∈ Finset.range n,
      (toLaurentAt c (L.coeff i) * (LaurentSeries.derivative k)^[i] y).coeff (s - (n : ℤ)) = 0 := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    obtain ⟨pᵢ, hpᵢ⟩ := mem_polyDiffOpSubalgebra_iff.mp hL i
    have hcoeff_nonneg : ∀ m < (0 : ℤ), (toLaurentAt c (L.coeff i)).coeff m = 0 := by
      intro m hm
      rw [← hpᵢ]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (by exact_mod_cast hm) (orderTop_toLaurentAt_algebraMap_nonneg c pᵢ))
    exact coeff_mul_eq_zero_of_lt_add hcoeff_nonneg
      (fun m hm ↦ coeff_iterate_derivative_eq_zero_of_lt hy_below i m hm) (by omega)
  have hact_coeff : (actLaurentAtAlgHom c L y).coeff (s - (n : ℤ)) =
      ((LaurentSeries.derivative k)^[n] y).coeff (s - (n : ℤ)) := by
    rw [actLaurentAtAlgHom_apply, show diffOpOrder L = n from rfl, Finset.sum_range_succ,
      htop_coeff, map_one, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
      Finset.sum_eq_zero hlow_zero, zero_add]
  rw [hy, HahnSeries.coeff_zero] at hact_coeff
  exact htop_ne hact_coeff.symm

/-- Over a field $k$ of characteristic zero, every Laurent-series solution $y$ of $L(y) = 0$ at
$c \in k$ for a monic operator $L \in k[x][\partial]$ lies in the image of `PowerSeries k`. -/
theorem exists_powerSeries_of_actLaurentAtAlgHom_eq_zero (c : k) {L : DiffOp k}
    (hL : L ∈ polyDiffOpSubalgebra k) (hmon : L.Monic) {y : LaurentSeries k}
    (hy : actLaurentAtAlgHom c L y = 0) :
    ∃ g : PowerSeries k, (g : LaurentSeries k) = y := by
  have hord := orderTop_nonneg_of_actLaurentAtAlgHom_eq_zero c hL hmon hy
  refine TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr fun m hm ↦ ?_
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hm) hord)

/-- At the constant term, the iterated derivatives `(d/dX)^[r]` (`r : Fin n`) of
`localFundamentalBasis c L n j` form the Kronecker delta basis. -/
theorem constantCoeff_iterate_derivative_localFundamentalBasis (c : k) (L : DiffOp k) {n : ℕ}
    (r j : Fin n) :
    PowerSeries.constantCoeff
        ((PowerSeries.derivative (R := k))^[r.val] (localFundamentalBasis c L n j)) =
      if r = j then 1 else 0 := by
  rw [PowerSeries.constantCoeff_iterate_derivative, coeff_localFundamentalBasis_of_lt c L j r.isLt]
  by_cases hrj : r = j
  · subst hrj
    have hfac : ((r.val.factorial : ℕ) : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r.val)
    simp [mul_inv_cancel₀ hfac]
  · have hval : r.val ≠ j.val := fun h ↦ hrj (Fin.ext h)
    simp [hrj, hval]

/-- Every member of `localFundamentalBasis c L n` solves $L(y) = 0$ in `LaurentSeries k`
when $L \in k[x][\partial]$ is monic of order $n$. -/
theorem actLaurentAtAlgHom_localFundamentalBasis {c : k} {L : DiffOp k} {n : ℕ}
    (hL : L ∈ polyDiffOpSubalgebra k) (hmon : L.Monic) (hord : diffOpOrder L = n) (j : Fin n) :
    actLaurentAtAlgHom c L (localFundamentalBasis c L n j : LaurentSeries k) = 0 := by
  have hbn : localCoeffPowerSeries c L n = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [coe_localCoeffPowerSeries hL n, ← hord, ← TauCeti.OreExtension.leadingCoeff_def,
      TauCeti.OreExtension.monic_iff.mp hmon, map_one, PowerSeries.coe_one]
  have hps : ∑ i ∈ Finset.range (n + 1),
      localCoeffPowerSeries c L i *
        (PowerSeries.derivative (R := k))^[i] (localFundamentalBasis c L n j) = 0 := by
    ext M
    rw [map_sum, map_zero, Finset.sum_range_succ, hbn, one_mul,
      PowerSeries.coeff_iterate_derivative, localFundamentalBasis, PowerSeries.coeff_mk,
      localBasisCoeff_add]
    have hasc : (((M + 1).ascFactorial n : ℕ) : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos M n).ne'
    have hcancel : (((M + 1).ascFactorial n : ℕ) : k) *
        (-((((M + 1).ascFactorial n : ℕ) : k))⁻¹ *
          ∑ i ∈ Finset.range n,
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
              PowerSeries.coeff p.1 (localCoeffPowerSeries c L i) *
                ((((p.2 + 1).ascFactorial i : ℕ) : k) *
                  localBasisCoeff c L n j (p.2 + i))) =
        -∑ i ∈ Finset.range n,
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
              PowerSeries.coeff p.1 (localCoeffPowerSeries c L i) *
                ((((p.2 + 1).ascFactorial i : ℕ) : k) *
                  localBasisCoeff c L n j (p.2 + i)) := by
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hasc, neg_one_mul]
    rw [hcancel]
    have hlow : ∑ x ∈ Finset.range n,
        (PowerSeries.coeff M)
          (localCoeffPowerSeries c L x *
            (PowerSeries.derivative (R := k))^[x] (PowerSeries.mk (localBasisCoeff c L n j))) =
        ∑ i ∈ Finset.range n,
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
            PowerSeries.coeff p.1 (localCoeffPowerSeries c L i) *
              ((((p.2 + 1).ascFactorial i : ℕ) : k) *
                localBasisCoeff c L n j (p.2 + i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk]
    rw [hlow, add_neg_cancel]
  rw [actLaurentAtAlgHom_apply, hord]
  have hcoe : ∑ i ∈ Finset.range (n + 1),
      toLaurentAt c (L.coeff i) *
        (LaurentSeries.derivative k)^[i] (localFundamentalBasis c L n j : LaurentSeries k) =
      (((∑ i ∈ Finset.range (n + 1),
        localCoeffPowerSeries c L i *
          (PowerSeries.derivative (R := k))^[i] (localFundamentalBasis c L n j)) : PowerSeries k) :
        LaurentSeries k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, ← coe_localCoeffPowerSeries hL i, ← coe_iterate_derivative_powerSeries]
  rw [hcoe, hps, PowerSeries.coe_zero]

/-- Over a field $k$ of characteristic zero, `localWronskianMatrix c L n` is a unit in
`Matrix (Fin n) (Fin n) (PowerSeries k)`. -/
theorem isUnit_localWronskianMatrix (c : k) (L : DiffOp k) (n : ℕ) :
    IsUnit (localWronskianMatrix c L n) := by
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have hmat : PowerSeries.constantCoeff.mapMatrix (localWronskianMatrix c L n) = 1 := by
    ext r j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, localWronskianMatrix_apply,
      constantCoeff_iterate_derivative_localFundamentalBasis, Matrix.one_apply]
  rw [hmat, Matrix.det_one]
  exact isUnit_one

end CharZeroBasis

end CauchyKowalevski

/-! ### 4. Polynomial coefficients of reduced-order transformers -/

section TransformerCoefficients

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- Over an algebraically closed field $k$ of characteristic zero, if $L_1, L_2 \in k[x][\partial]$
are monic and $L_1$ is transformed into $L_2$ by $T \in k(x)[\partial]$ of order strictly less than
$\mathrm{ord}(L_1)$, then $T \in k[x][\partial]$. -/
theorem mem_polyDiffOpSubalgebra_of_monic_transformsInto {L₁ L₂ T : DiffOp k} {n : ℕ}
    (hL₁_poly : L₁ ∈ polyDiffOpSubalgebra k) (hL₂_poly : L₂ ∈ polyDiffOpSubalgebra k)
    (hL₁_mon : L₁.Monic) (hL₂_mon : L₂.Monic) (hL₁_ord : diffOpOrder L₁ = n)
    (hT : TransformsInto L₁ L₂ T) (hord : diffOpOrder T < n) :
    T ∈ polyDiffOpSubalgebra k := by
  rw [mem_polyDiffOpSubalgebra_iff]
  intro m
  by_cases hm : m < n
  · refine mem_range_algebraMap_of_forall_orderTop_nonneg fun c ↦ ?_
    let f : Fin n → PowerSeries k := localFundamentalBasis c L₁ n
    let W : Matrix (Fin n) (Fin n) (PowerSeries k) := localWronskianMatrix c L₁ n
    have hW : IsUnit W := isUnit_localWronskianMatrix c L₁ n
    let W_inv : Matrix (Fin n) (Fin n) (PowerSeries k) := ↑(hW.unit⁻¹)
    have hWW_inv : W * W_inv = 1 := hW.mul_val_inv
    obtain ⟨Q, hQ⟩ := hT.exists_mul_eq
    have hTf_ps : ∀ j : Fin n,
        ∃ g : PowerSeries k,
          (g : LaurentSeries k) = actLaurentAtAlgHom c T (f j : LaurentSeries k) := by
      intro j
      refine exists_powerSeries_of_actLaurentAtAlgHom_eq_zero c hL₂_poly hL₂_mon ?_
      rw [← actLaurentAtAlgHom_mul_apply, hQ, actLaurentAtAlgHom_mul_apply,
        actLaurentAtAlgHom_localFundamentalBasis hL₁_poly hL₁_mon hL₁_ord j, map_zero]
    choose g hg using hTf_ps
    let idx : Fin n := ⟨m, hm⟩
    let WL : Matrix (Fin n) (Fin n) (LaurentSeries k) :=
      (HahnSeries.ofPowerSeries ℤ k).mapMatrix W
    let WL_inv : Matrix (Fin n) (Fin n) (LaurentSeries k) :=
      (HahnSeries.ofPowerSeries ℤ k).mapMatrix W_inv
    have hWL_mul : WL * WL_inv = 1 := by
      rw [← map_mul, hWW_inv, map_one]
    have hgj : ∀ j : Fin n,
        (g j : LaurentSeries k) =
          ∑ r : Fin n, toLaurentAt c (T.coeff r.val) * WL r j := by
      intro j
      rw [hg j, actLaurentAtAlgHom_eq_sum_fin c hord]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [← coe_iterate_derivative_powerSeries]
      rfl
    have hsolve : toLaurentAt c (T.coeff m) =
        (((∑ j : Fin n, g j * W_inv j idx) : PowerSeries k) : LaurentSeries k) := by
      calc
        toLaurentAt c (T.coeff m)
          = ∑ r : Fin n, toLaurentAt c (T.coeff r.val) *
              (1 : Matrix (Fin n) (Fin n) (LaurentSeries k)) r idx := by
              rw [Finset.sum_eq_single idx]
              · simp [idx]
              · intro r _ hr
                simp [hr]
              · exact fun h ↦ absurd (Finset.mem_univ idx) h
        _ = ∑ r : Fin n, toLaurentAt c (T.coeff r.val) * (WL * WL_inv) r idx := by
              rw [hWL_mul]
        _ = ∑ r : Fin n, ∑ j : Fin n,
              toLaurentAt c (T.coeff r.val) * WL r j * WL_inv j idx := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ j : Fin n, (∑ r : Fin n, toLaurentAt c (T.coeff r.val) * WL r j) * WL_inv j idx := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ j : Fin n, (g j : LaurentSeries k) * (W_inv j idx : LaurentSeries k) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← hgj j]
              rfl
        _ = (((∑ j : Fin n, g j * W_inv j idx) : PowerSeries k) : LaurentSeries k) := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun j _ ↦ (map_mul _ _ _).symm
    rw [hsolve]
    exact orderTop_coe_powerSeries_nonneg _
  · have hlt : diffOpOrder T < m := by omega
    rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hlt]
    exact ⟨0, map_zero _⟩

/-- If $L_1$ and $L_2$ are generalized Airy operators of type $(n, m)$ over an algebraically closed
field $k$ of characteristic zero with $nm \ne 0$, and $L_1$ is transformed into $L_2$ by
$T \in k(x)[\partial]$ with $\mathrm{ord}(T) < n$, then $T \in k[x][\partial]$. -/
theorem mem_polyDiffOpSubalgebra_of_transformsInto {L₁ L₂ T : DiffOp k} {n m : ℕ}
    (hL₁ : IsGeneralizedAiryOfType L₁ n m) (hL₂ : IsGeneralizedAiryOfType L₂ n m)
    (hnm : n * m ≠ 0) (hT : TransformsInto L₁ L₂ T) (hord : diffOpOrder T < n) :
    T ∈ polyDiffOpSubalgebra k := by
  have hn : n ≠ 0 := (Nat.mul_ne_zero_iff.mp hnm).1
  exact mem_polyDiffOpSubalgebra_of_monic_transformsInto hL₁.mem_polyDiffOpSubalgebra
    hL₂.mem_polyDiffOpSubalgebra (hL₁.monic hn) (hL₂.monic hn) hL₁.diffOpOrder_eq hT hord

end TransformerCoefficients

end Papers.arxiv_2607_00359
