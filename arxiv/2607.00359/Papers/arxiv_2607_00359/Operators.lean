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

public import PaperLib.Algebra.OreExtension.Factorization
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import PaperLib.FieldTheory.RatFunc.Derivative

/-!
# Differential Operators over $k(x)$, Equivalence, Generalized Airy Operators, and Adjoints

This module formalizes the foundational algebraic structures for linear differential operators over
the rational function field $k(x)$ from `arXiv:2607.00359v1`:

1. **Rational-function derivation and differential operator ring $R = k(x)[\partial]$**:
   `Papers.arxiv_2607_00359.derivation` bundles `RatFunc.deriv` as a $k$-derivation on `RatFunc k`,
   `Papers.arxiv_2607_00359.DiffOp` realizes $k(x)[\partial]$ as the Ore extension with identity
   twist and skew derivation induced by `derivation`, and
   `Papers.arxiv_2607_00359.polyDiffOpSubalgebra` carves out the polynomial-coefficient subalgebra
   $k[x][\partial] \subseteq k(x)[\partial]$.
2. **Equivalence of differential operators over $k(x)$**:
   `Papers.arxiv_2607_00359.TransformsInto` and `Papers.arxiv_2607_00359.IsEquivalent` formalize
   transformation and equivalence via greatest common right-hand divisors and least common
   left-hand multiples, prove equivalence with Ore module similarity
   (`Papers.arxiv_2607_00359.isEquivalent_iff_isSimilar`), and establish order reduction of
   transformers below the order of the source operator
   (`Papers.arxiv_2607_00359.exists_transformsInto_lt`).
3. **Generalized Airy operators**: `Papers.arxiv_2607_00359.airyOp`,
   `Papers.arxiv_2607_00359.IsGeneralizedAiryOfType`, and
   `Papers.arxiv_2607_00359.IsGeneralizedAiry` formalize $P(\partial) + Q(x)$ with monic
   $P \in k[x]$ of degree $n$ and $Q \in k[x]$ of degree $m$ satisfying $Q(0) = 0$, establish
   uniqueness of the pair $(P, Q)$ (`Papers.arxiv_2607_00359.airyOp_eq_iff`), and verify sharpness
   of the positive-order condition at type $(0, 1)$.
4. **Formal adjoint and self-duality**: `Papers.arxiv_2607_00359.adjointDiffOp`,
   `Papers.arxiv_2607_00359.adjointPoly`, and `Papers.arxiv_2607_00359.IsSelfDual` formalize the
   monic-preserving formal adjoint $\mathcal{L}^* = \sum_{i=0}^n (-1)^{n-i} \partial^i a_i$,
   compute its action on `Papers.arxiv_2607_00359.airyOp`, and prove stability of
   `Papers.arxiv_2607_00359.IsGeneralizedAiryOfType` under `adjointDiffOp`.

## Main declarations

- `Papers.arxiv_2607_00359.derivation`, `Papers.arxiv_2607_00359.DiffOp`,
  `Papers.arxiv_2607_00359.diffOpOrder`, `Papers.arxiv_2607_00359.polyDiffOpSubalgebra`:
  standard $k$-derivation $\delta = d/dx$ on $k(x)$, differential operator ring $k(x)[\partial]$,
  operator order, and polynomial differential operator subalgebra $k[x][\partial]$.
- `Papers.arxiv_2607_00359.TransformsInto`, `Papers.arxiv_2607_00359.IsEquivalent`,
  `Papers.arxiv_2607_00359.isEquivalent_iff_isSimilar`,
  `Papers.arxiv_2607_00359.exists_transformsInto_lt`: equivalence of nonzero differential
  operators, identification with `TauCeti.OreExtension.IsSimilar`,
  reflexivity/symmetry/transitivity, and order reduction.
- `Papers.arxiv_2607_00359.airyOp`, `Papers.arxiv_2607_00359.airyOp_eq_iff`,
  `Papers.arxiv_2607_00359.IsGeneralizedAiryOfType`, `Papers.arxiv_2607_00359.IsGeneralizedAiry`,
  `Papers.arxiv_2607_00359.isGeneralizedAiryOfType_airyOp_one_X_and_two_smul_X`:
  generalized Airy operators $P(\partial) + Q(x)$, uniqueness of $(P, Q)$, and type-$(0, 1)$
  sharpness witness.
- `Papers.arxiv_2607_00359.adjointDiffOp`, `Papers.arxiv_2607_00359.adjointPoly`,
  `Papers.arxiv_2607_00359.adjointDiffOp_airyOp`,
  `Papers.arxiv_2607_00359.IsGeneralizedAiryOfType.adjointDiffOp`,
  `Papers.arxiv_2607_00359.IsSelfDual`: formal adjoint of differential operators, stability of
  generalized Airy operators of type $(n, m)$, and self-duality.

## Source correspondence

- Section 1, line 106 (`equivalenceofAiryoperators.tex`):
  `Papers.arxiv_2607_00359.derivation`, `Papers.arxiv_2607_00359.DiffOp`,
  `Papers.arxiv_2607_00359.diffOp_X_mul_C`, `Papers.arxiv_2607_00359.polyDiffOpSubalgebra`.
- Definition 1.1, `\label{EQ:equivalence}`
  (`equivalenceofAiryoperators.tex`, lines 109–118):
  `Papers.arxiv_2607_00359.TransformsInto`, `Papers.arxiv_2607_00359.IsEquivalent`,
  `Papers.arxiv_2607_00359.isEquivalent_iff_isSimilar`,
  `Papers.arxiv_2607_00359.exists_transformsInto_lt`.
- Definition 1.2, `\label{def:airy_operator}`
  (`equivalenceofAiryoperators.tex`, lines 119–125):
  `Papers.arxiv_2607_00359.airyOp`, `Papers.arxiv_2607_00359.airyOp_eq_iff`,
  `Papers.arxiv_2607_00359.IsGeneralizedAiryOfType`,
  `Papers.arxiv_2607_00359.IsGeneralizedAiry`.
- Section 4, Definition 4.5 and line 1039
  (`equivalenceofAiryoperators.tex`, lines 1032–1039):
  `Papers.arxiv_2607_00359.adjointDiffOp`, `Papers.arxiv_2607_00359.adjointPoly`,
  `Papers.arxiv_2607_00359.adjointDiffOp_airyOp`,
  `Papers.arxiv_2607_00359.IsGeneralizedAiryOfType.adjointDiffOp`,
  `Papers.arxiv_2607_00359.IsSelfDual`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2607_00359


/-! ### 1. Rational-function derivation and the differential operator ring $k(x)[\partial]$ -/

section DerivationAndDiffOp

/-- The standard $k$-derivation $\delta = d/dx$ on the rational function field `RatFunc k`,
wrapping `RatFunc.deriv`. -/
def derivation (k : Type*) [Field k] : Derivation k (RatFunc k) (RatFunc k) where
  toLinearMap :=
    { toFun := RatFunc.deriv
      map_add' := RatFunc.deriv_add
      map_smul' := RatFunc.deriv_smul }
  map_one_eq_zero' := RatFunc.deriv_one
  leibniz' a b := by
    change RatFunc.deriv (a * b) = a * RatFunc.deriv b + b * RatFunc.deriv a
    rw [RatFunc.deriv_mul]
    ring

/-- Underlying function of `derivation`. -/
theorem derivation_def (k : Type*) [Field k] :
    (derivation k : RatFunc k → RatFunc k) = RatFunc.deriv := rfl

section Field

variable {k : Type*} [Field k]

@[simp, grind =]
theorem derivation_apply (f : RatFunc k) : derivation k f = RatFunc.deriv f := rfl

variable (k) in
/-- Evaluating `derivation k` at the indeterminate `RatFunc.X` gives `1`. -/
theorem derivation_X : derivation k RatFunc.X = 1 := by simp

/-- Evaluating `derivation k` at a constant `RatFunc.C c` gives `0`. -/
theorem derivation_C (c : k) : derivation k (RatFunc.C c) = 0 := by simp

/-- `derivation k` commutes with the polynomial embedding `algebraMap k[X] (RatFunc k)`. -/
theorem derivation_algebraMap (p : k[X]) :
    derivation k (algebraMap k[X] (RatFunc k) p) = algebraMap k[X] (RatFunc k) p.derivative := by
  simp [RatFunc.deriv_algebraMap]

end Field

section CharZeroDerivation

variable {k : Type*} [Field k] [CharZero k]

/-- Over a field $k$ of characteristic zero, the kernel of `derivation k` consists
precisely of the constants `RatFunc.C c` ($c \in k$). -/
theorem derivation_eq_zero_iff (f : RatFunc k) :
    derivation k f = 0 ↔ ∃ c : k, f = RatFunc.C c := by
  simp [RatFunc.deriv_eq_zero_iff]

end CharZeroDerivation

/-- The ring $k(x)[\partial]$ of linear differential operators over $k(x)$, realized as the Ore
extension over `RatFunc k` with identity twist and skew derivation
`(derivation k).toSigmaDerivation`. -/
abbrev DiffOp (k : Type*) [Field k] :=
  TauCeti.OreExtension (AlgHom.id k (RatFunc k)) (derivation k).toSigmaDerivation

/-- The order (natural degree in $\partial$) of a differential operator $L \in k(x)[\partial]$,
with value `0` on `0`. -/
abbrev diffOpOrder {k : Type*} [Field k] (L : DiffOp k) : ℕ :=
  TauCeti.OreExtension.natDegree L

section DiffOpAPI

variable {k : Type*} [Field k]

/-- The order of the zero differential operator is `0`. -/
theorem diffOpOrder_zero : diffOpOrder (0 : DiffOp k) = 0 := TauCeti.OreExtension.natDegree_zero

/-- The order of the identity differential operator `1` is `0`. -/
theorem diffOpOrder_one : diffOpOrder (1 : DiffOp k) = 0 := TauCeti.OreExtension.natDegree_one

/-- Every multiplication operator `C f` has differential order `0`. -/
theorem diffOpOrder_C (f : RatFunc k) :
    diffOpOrder (TauCeti.OreExtension.C f : DiffOp k) = 0 := TauCeti.OreExtension.natDegree_C f

/-- The differential indeterminate `∂` has order `1`. -/
theorem diffOpOrder_X : diffOpOrder (TauCeti.OreExtension.X : DiffOp k) = 1 :=
  TauCeti.OreExtension.natDegree_X

/-- Defining Leibniz commutation relation $\partial f = f \partial + \delta(f)$ in
$k(x)[\partial]$. -/
theorem diffOp_X_mul_C (f : RatFunc k) :
    (TauCeti.OreExtension.X : DiffOp k) * TauCeti.OreExtension.C f =
      TauCeti.OreExtension.C f * TauCeti.OreExtension.X +
        TauCeti.OreExtension.C (RatFunc.deriv f) := by
  simpa using TauCeti.OreExtension.X_mul_C_id (derivation k).toSigmaDerivation f

/-- The differential indeterminate $\partial$ commutes with scalar constants $c \in k$. -/
theorem diffOp_X_mul_C_const (c : k) :
    (TauCeti.OreExtension.X : DiffOp k) * TauCeti.OreExtension.C (RatFunc.C c) =
      TauCeti.OreExtension.C (RatFunc.C c) * TauCeti.OreExtension.X := by
  rw [diffOp_X_mul_C, RatFunc.deriv_C, map_zero, add_zero]

/-- Powers $\partial^j$ commute with scalar constants $c \in k$ in $k(x)[\partial]$. -/
theorem diffOp_X_pow_mul_C_const (c : k) (j : ℕ) :
    (TauCeti.OreExtension.X : DiffOp k) ^ j * TauCeti.OreExtension.C (RatFunc.C c) =
      TauCeti.OreExtension.C (RatFunc.C c) * (TauCeti.OreExtension.X : DiffOp k) ^ j :=
  Commute.pow_left (diffOp_X_mul_C_const c) j

private theorem X_mul_coeff_mem_range_algebraMap {L : DiffOp k}
    (hL : ∀ i, L.coeff i ∈ Set.range (algebraMap k[X] (RatFunc k))) (i : ℕ) :
    ((TauCeti.OreExtension.X : DiffOp k) * L).coeff i ∈
      Set.range (algebraMap k[X] (RatFunc k)) := by
  cases i with
  | zero =>
    obtain ⟨p₀, hp₀⟩ := hL 0
    refine ⟨p₀.derivative, ?_⟩
    rw [TauCeti.OreExtension.coeff_X_mul_zero, Derivation.toSigmaDerivation_apply,
      derivation_apply, ← hp₀, RatFunc.deriv_algebraMap]
  | succ i =>
    obtain ⟨pᵢ, hpᵢ⟩ := hL i
    obtain ⟨p₁, hp₁⟩ := hL (i + 1)
    refine ⟨pᵢ + p₁.derivative, ?_⟩
    rw [TauCeti.OreExtension.coeff_X_mul_succ, AlgHom.id_apply, Derivation.toSigmaDerivation_apply,
      derivation_apply, ← hpᵢ, ← hp₁, RatFunc.deriv_algebraMap, map_add]

private theorem X_pow_mul_coeff_mem_range_algebraMap {L : DiffOp k}
    (hL : ∀ i, L.coeff i ∈ Set.range (algebraMap k[X] (RatFunc k))) (n : ℕ) :
    ∀ i, ((TauCeti.OreExtension.X : DiffOp k) ^ n * L).coeff i ∈
      Set.range (algebraMap k[X] (RatFunc k)) := by
  induction n with
  | zero => exact fun i ↦ by simpa using hL i
  | succ n ih =>
    exact fun i ↦ by rw [pow_succ', mul_assoc]; exact X_mul_coeff_mem_range_algebraMap ih i

variable (k) in
/-- The $k$-subalgebra $k[x][\partial] \subseteq k(x)[\partial]$ of differential operators whose
left coefficients all lie in the image of `algebraMap k[X] (RatFunc k)`. -/
def polyDiffOpSubalgebra : Subalgebra k (DiffOp k) where
  carrier := {L : DiffOp k | ∀ i, L.coeff i ∈ Set.range (algebraMap k[X] (RatFunc k))}
  zero_mem' i := ⟨0, by simp⟩
  one_mem' i := by
    change (1 : DiffOp k).coeff i ∈ _
    rw [← TauCeti.OreExtension.C_one, TauCeti.OreExtension.coeff_C]
    split_ifs
    · exact ⟨1, map_one _⟩
    · exact ⟨0, map_zero _⟩
  add_mem' {L₁ L₂} h₁ h₂ i := by
    obtain ⟨p₁, hp₁⟩ := h₁ i; obtain ⟨p₂, hp₂⟩ := h₂ i
    exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂, ← TauCeti.OreExtension.coeff_add]⟩
  mul_mem' {L₁ L₂} h₁ h₂ := by
    change ∀ i, (L₁ * L₂).coeff i ∈ _
    rw [← TauCeti.OreExtension.sum_monomial_eq L₁, Finset.sum_mul]
    intro i
    rw [TauCeti.OreExtension.finsetSum_coeff]
    have hterm : ∀ n, (TauCeti.OreExtension.monomial n (L₁.coeff n) * L₂).coeff i ∈
        Set.range (algebraMap k[X] (RatFunc k)) := fun n ↦ by
      rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, mul_assoc,
        TauCeti.OreExtension.coeff_C_mul]
      obtain ⟨p, hp⟩ := h₁ n; obtain ⟨q, hq⟩ := X_pow_mul_coeff_mem_range_algebraMap h₂ n i
      exact ⟨p * q, by rw [map_mul, hp, hq]⟩
    classical
    induction L₁.toFinsupp.support using Finset.induction_on with
    | empty => exact ⟨0, map_zero _⟩
    | insert n s hn ih =>
      rw [Finset.sum_insert hn]
      obtain ⟨p, hp⟩ := hterm n; obtain ⟨q, hq⟩ := ih
      exact ⟨p + q, by rw [map_add, hp, hq]⟩
  algebraMap_mem' c i := by
    rw [TauCeti.OreExtension.algebraMap_apply, TauCeti.OreExtension.coeff_C]
    split_ifs
    · exact ⟨Polynomial.C c, by simp⟩
    · exact ⟨0, map_zero _⟩

variable (k) in
/-- Carrier-set characterization of `Papers.arxiv_2607_00359.polyDiffOpSubalgebra`. -/
theorem polyDiffOpSubalgebra_def :
    (polyDiffOpSubalgebra k : Set (DiffOp k)) =
      {L : DiffOp k | ∀ i, L.coeff i ∈ Set.range (algebraMap k[X] (RatFunc k))} := rfl

@[simp, grind =]
theorem mem_polyDiffOpSubalgebra_iff {L : DiffOp k} :
    L ∈ polyDiffOpSubalgebra k ↔ ∀ i, L.coeff i ∈ Set.range (algebraMap k[X] (RatFunc k)) :=
  Iff.rfl

variable (k) in
/-- The differential indeterminate $\partial$ belongs to $k[x][\partial]$. -/
theorem X_mem_polyDiffOpSubalgebra :
    (TauCeti.OreExtension.X : DiffOp k) ∈ polyDiffOpSubalgebra k := by
  intro i
  rw [TauCeti.OreExtension.coeff_X]
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

/-- Every polynomial multiplication operator $Q(x)$ belongs to $k[x][\partial]$. -/
theorem C_algebraMap_mem_polyDiffOpSubalgebra (p : k[X]) :
    (TauCeti.OreExtension.C (algebraMap k[X] (RatFunc k) p) : DiffOp k) ∈
      polyDiffOpSubalgebra k := by
  intro i
  rw [TauCeti.OreExtension.coeff_C]
  split_ifs
  · exact ⟨p, rfl⟩
  · exact ⟨0, map_zero _⟩

/-- Every constant-coefficient differential operator $P(\partial)$ ($P \in k[X]$) belongs to
$k[x][\partial]$. -/
theorem aeval_X_mem_polyDiffOpSubalgebra (P : k[X]) :
    Polynomial.aeval (TauCeti.OreExtension.X : DiffOp k) P ∈ polyDiffOpSubalgebra k := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add]
    exact (polyDiffOpSubalgebra k).add_mem ih₁ ih₂
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact (polyDiffOpSubalgebra k).mul_mem
      ((polyDiffOpSubalgebra k).algebraMap_mem c)
      ((polyDiffOpSubalgebra k).pow_mem (X_mem_polyDiffOpSubalgebra k) n)

/-- A differential operator $L \in k(x)[\partial]$ lies in the scalar image of $k$ if and only if
all positive-order coefficients vanish and its zeroth coefficient is a scalar constant in $k$. -/
theorem mem_range_algebraMap_diffOp_iff {L : DiffOp k} :
    L ∈ Set.range (algebraMap k (DiffOp k)) ↔
      (∀ i ≠ 0, L.coeff i = 0) ∧ L.coeff 0 ∈ Set.range (RatFunc.C (K := k)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    rw [TauCeti.OreExtension.algebraMap_apply]
    exact ⟨fun i hi ↦ by simp [hi], c, by simp⟩
  · rintro ⟨hpos, c, hc⟩
    refine ⟨c, TauCeti.OreExtension.ext fun i ↦ ?_⟩
    rw [TauCeti.OreExtension.algebraMap_apply, TauCeti.OreExtension.coeff_C]
    by_cases hi : i = 0
    · subst hi
      simp [hc]
    · simp [hi, hpos i hi]

end DiffOpAPI

end DerivationAndDiffOp

/-! ### 2. Equivalence of differential operators over $k(x)$ -/

section Equivalence

variable {k : Type*} [Field k]

/-- A nonzero differential operator $L_1 \in k(x)[\partial]$ is transformed into a nonzero operator
$L_2 \in k(x)[\partial]$ by a nonzero operator $T \in k(x)[\partial]$ when
$\mathrm{gcrd}(T, L_1) = 1$ and $\mathrm{lclm}(T, L_1) = L_2 T$. -/
def TransformsInto (L₁ L₂ T : DiffOp k) : Prop :=
  L₁ ≠ 0 ∧ L₂ ≠ 0 ∧ T ≠ 0 ∧
    TauCeti.OreExtension.IsRightGcd T L₁ 1 ∧
    TauCeti.OreExtension.IsLclm T L₁ (L₂ * T)

/-- Definitional unfolding of `Papers.arxiv_2607_00359.TransformsInto`. -/
theorem transformsInto_def (L₁ L₂ T : DiffOp k) :
    TransformsInto L₁ L₂ T =
      (L₁ ≠ 0 ∧ L₂ ≠ 0 ∧ T ≠ 0 ∧
        TauCeti.OreExtension.IsRightGcd T L₁ 1 ∧
        TauCeti.OreExtension.IsLclm T L₁ (L₂ * T)) := rfl

@[simp, grind =]
theorem transformsInto_iff {L₁ L₂ T : DiffOp k} :
    TransformsInto L₁ L₂ T ↔
      L₁ ≠ 0 ∧ L₂ ≠ 0 ∧ T ≠ 0 ∧
        TauCeti.OreExtension.IsRightGcd T L₁ 1 ∧
        TauCeti.OreExtension.IsLclm T L₁ (L₂ * T) := Iff.rfl

/-- Two nonzero differential operators $L_1, L_2 \in k(x)[\partial]$ are equivalent over $k(x)$ if
there exists $T \in k(x)[\partial]$ transforming $L_1$ into $L_2$. -/
def IsEquivalent (L₁ L₂ : DiffOp k) : Prop :=
  ∃ T : DiffOp k, TransformsInto L₁ L₂ T

/-- Definitional unfolding of `Papers.arxiv_2607_00359.IsEquivalent`. -/
theorem isEquivalent_def (L₁ L₂ : DiffOp k) :
    IsEquivalent L₁ L₂ = (∃ T : DiffOp k, TransformsInto L₁ L₂ T) := rfl

@[simp, grind =]
theorem isEquivalent_iff {L₁ L₂ : DiffOp k} :
    IsEquivalent L₁ L₂ ↔ ∃ T : DiffOp k, TransformsInto L₁ L₂ T := Iff.rfl

/-- Every nonzero differential operator $L \in k(x)[\partial]$ is transformed into itself by `1`. -/
theorem TransformsInto.refl {L : DiffOp k} (hL : L ≠ 0) : TransformsInto L L 1 := by
  refine ⟨hL, hL, one_ne_zero, ?_, ?_⟩
  · rw [TauCeti.OreExtension.isRightGcd_def, Ideal.span_singleton_one, top_sup_eq]
  · rw [TauCeti.OreExtension.isLclm_def, Ideal.span_singleton_one, top_inf_eq, mul_one]

/-- Equivalence of differential operators is reflexive on nonzero operators. -/
theorem IsEquivalent.refl {L : DiffOp k} (hL : L ≠ 0) : IsEquivalent L L :=
  ⟨1, TransformsInto.refl hL⟩

/-- If $L_1$ is transformed into $L_2$ by $T$, then $L_2 T = Q L_1$ for some $Q \in k(x)[\partial]$.
-/
theorem TransformsInto.exists_mul_eq {L₁ L₂ T : DiffOp k} (h : TransformsInto L₁ L₂ T) :
    ∃ Q : DiffOp k, L₂ * T = Q * L₁ :=
  TauCeti.OreExtension.rightDvd_def.mp h.2.2.2.2.rightDvd_right

/-- If $L_1$ is transformed into $L_2$ by $T$, then $A T + B L_1 = 1$ for some
$A, B \in k(x)[\partial]$. -/
theorem TransformsInto.exists_bezout {L₁ L₂ T : DiffOp k} (h : TransformsInto L₁ L₂ T) :
    ∃ A B : DiffOp k, A * T + B * L₁ = 1 :=
  h.2.2.2.1.exists_mul_add_mul

/-- If $L_1$ is transformed into $L_2$ by $T$, then $L_1$ and $L_2$ are similar in the sense of
Ore module theory (`R ⧸ R L₁ ≃ₗ[R] R ⧸ R L₂`). -/
theorem TransformsInto.isSimilar {L₁ L₂ T : DiffOp k} (h : TransformsInto L₁ L₂ T) :
    TauCeti.OreExtension.IsSimilar L₁ L₂ := by
  obtain ⟨_, _, hT, hgcd, hlclm⟩ := h
  have hgcd' : TauCeti.OreExtension.IsRightGcd L₁ T 1 := by
    rwa [TauCeti.OreExtension.isRightGcd_def, sup_comm] at hgcd
  have hlclm' : TauCeti.OreExtension.IsLclm L₁ T (L₂ * T) := by
    rwa [TauCeti.OreExtension.isLclm_def, inf_comm] at hlclm
  exact (TauCeti.OreExtension.isSimilar_of_isRightGcd_one_isLclm hT hgcd' hlclm').symm

/-- Two nonzero differential operators $L_1, L_2 \in k(x)[\partial]$ are equivalent over $k(x)$ if
and only if they are similar (`TauCeti.OreExtension.IsSimilar L₁ L₂`). -/
theorem isEquivalent_iff_isSimilar {L₁ L₂ : DiffOp k} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) :
    IsEquivalent L₁ L₂ ↔ TauCeti.OreExtension.IsSimilar L₁ L₂ := by
  refine ⟨fun ⟨T, hT⟩ ↦ hT.isSimilar, fun hsim ↦ ?_⟩
  classical
  let Ia : Ideal (DiffOp k) := Ideal.span {L₁}
  let Ib : Ideal (DiffOp k) := Ideal.span {L₂}
  let ψ : (DiffOp k ⧸ Ib) ≃ₗ[DiffOp k] (DiffOp k ⧸ Ia) := hsim.some.symm
  obtain ⟨T₀, hT₀⟩ := Submodule.Quotient.mk_surjective (p := Ia)
    (ψ (Submodule.Quotient.mk (p := Ib) 1))
  let T : DiffOp k := if T₀ = 0 then L₁ else T₀
  have hT_ne : T ≠ 0 := by
    dsimp [T]
    split_ifs with h0
    · exact h₁
    · exact h0
  have hmkT : Submodule.Quotient.mk (p := Ia) T = ψ (Submodule.Quotient.mk (p := Ib) 1) := by
    dsimp [T]
    split_ifs with h0
    · rw [← hT₀, h0, Submodule.Quotient.mk_zero]
      exact (Submodule.Quotient.mk_eq_zero Ia).mpr (Ideal.mem_span_singleton_self L₁)
    · exact hT₀
  have hψr : ∀ r : DiffOp k,
      Submodule.Quotient.mk (p := Ia) (r * T) = ψ (Submodule.Quotient.mk (p := Ib) r) :=
    fun r ↦ by
      calc
        Submodule.Quotient.mk (p := Ia) (r * T) = r • Submodule.Quotient.mk (p := Ia) T := rfl
        _ = r • ψ (Submodule.Quotient.mk (p := Ib) 1) := by rw [hmkT]
        _ = ψ (r • Submodule.Quotient.mk (p := Ib) 1) := (ψ.map_smul r _).symm
        _ = ψ (Submodule.Quotient.mk (p := Ib) r) := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine ⟨T, h₁, h₂, hT_ne, ?_, ?_⟩
  · rw [TauCeti.OreExtension.isRightGcd_def, Ideal.span_singleton_one, eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := ψ.surjective (Submodule.Quotient.mk (p := Ia) 1)
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (p := Ib) y
    have ha : 1 - a * T ∈ Ia := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hψr a, hy, sub_self]
    have h1 : (1 : DiffOp k) ∈ Ideal.span ({T} : Set (DiffOp k)) ⊔ Ia := by
      rw [show (1 : DiffOp k) = a * T + (1 - a * T) by abel]
      exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩) ha
    rw [← mul_one x]
    exact Submodule.smul_mem _ x h1
  · rw [TauCeti.OreExtension.isLclm_def]
    ext x
    simp only [Submodule.mem_inf]
    refine ⟨fun ⟨hxT, hxL₁⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hxT
      have hr0 : ψ (Submodule.Quotient.mk (p := Ib) r) = 0 := by
        rw [← hψr r]
        exact (Submodule.Quotient.mk_eq_zero Ia).mpr hxL₁
      have hrIb : r ∈ Ib :=
        (Submodule.Quotient.mk_eq_zero Ib).mp (ψ.injective (hr0.trans ψ.map_zero.symm))
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hrIb
      exact Ideal.mem_span_singleton'.mpr ⟨q, (mul_assoc q L₂ T).symm⟩
    · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      refine ⟨Ideal.mem_span_singleton'.mpr ⟨q * L₂, mul_assoc q L₂ T⟩, ?_⟩
      rw [← mul_assoc, ← Submodule.Quotient.mk_eq_zero, hψr (q * L₂)]
      have hqIb : Submodule.Quotient.mk (p := Ib) (q * L₂) = 0 :=
        (Submodule.Quotient.mk_eq_zero Ib).mpr (Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩)
      rw [hqIb, map_zero]

/-- Equivalence of differential operators over $k(x)$ is symmetric. -/
theorem IsEquivalent.symm {L₁ L₂ : DiffOp k} (h : IsEquivalent L₁ L₂) :
    IsEquivalent L₂ L₁ := by
  obtain ⟨T, hT⟩ := h
  exact (isEquivalent_iff_isSimilar hT.2.1 hT.1).mpr hT.isSimilar.symm

/-- Equivalence of differential operators over $k(x)$ is transitive. -/
theorem IsEquivalent.trans {L₁ L₂ L₃ : DiffOp k}
    (h₁₂ : IsEquivalent L₁ L₂) (h₂₃ : IsEquivalent L₂ L₃) :
    IsEquivalent L₁ L₃ := by
  obtain ⟨T₁, hT₁⟩ := h₁₂
  obtain ⟨T₂, hT₂⟩ := h₂₃
  exact (isEquivalent_iff_isSimilar hT₁.1 hT₂.2.1).mpr (hT₁.isSimilar.trans hT₂.isSimilar)

/-- Equivalent differential operators over $k(x)$ have the same order. -/
theorem IsEquivalent.diffOpOrder_eq {L₁ L₂ : DiffOp k} (h : IsEquivalent L₁ L₂) :
    diffOpOrder L₁ = diffOpOrder L₂ := by
  obtain ⟨T, hT⟩ := h
  exact hT.isSimilar.natDegree_eq

/-- If $L_1$ is equivalent to $L_2$ over $k(x)$ and `1 ≤ diffOpOrder L₁`, then there exists a
transformer $T$ from $L_1$ into $L_2$ of order strictly smaller than `diffOpOrder L₁`. -/
theorem exists_transformsInto_lt {L₁ L₂ : DiffOp k}
    (h : IsEquivalent L₁ L₂) (hord : 1 ≤ diffOpOrder L₁) :
    ∃ T : DiffOp k, TransformsInto L₁ L₂ T ∧ diffOpOrder T < diffOpOrder L₁ := by
  obtain ⟨T₀, hL₁, hL₂, hT₀_ne, hgcd₀, hlclm₀⟩ := h
  have hu : IsUnit L₁.leadingCoeff :=
    isUnit_iff_ne_zero.mpr (TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hL₁)
  let S : DiffOp k := TauCeti.OreExtension.divByUnit T₀ hu
  let T : DiffOp k := TauCeti.OreExtension.modByUnit T₀ hu
  have hdiv : S * L₁ + T = T₀ := TauCeti.OreExtension.divByUnit_mul_add_modByUnit T₀ hu
  have hT_ne : T ≠ 0 := by
    intro hT0
    have hmem : T₀ ∈ Ideal.span ({L₁} : Set (DiffOp k)) :=
      (TauCeti.OreExtension.modByUnit_eq_zero_iff T₀ hu).mp hT0
    have hsup : Ideal.span ({T₀} : Set (DiffOp k)) ⊔ Ideal.span {L₁} = Ideal.span {L₁} :=
      sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    have htop : Ideal.span ({L₁} : Set (DiffOp k)) = ⊤ := by
      rw [← hsup, TauCeti.OreExtension.isRightGcd_def.mp hgcd₀, Ideal.span_singleton_one]
    have hdeg0 := (TauCeti.OreExtension.span_singleton_eq_top_iff.mp htop).2
    change L₁.natDegree = 0 at hdeg0
    change 1 ≤ L₁.natDegree at hord
    omega
  have hlt : diffOpOrder T < diffOpOrder L₁ :=
    (TauCeti.OreExtension.modByUnit_eq_zero_or_natDegree_lt T₀ hu).resolve_left hT_ne
  refine ⟨T, ⟨hL₁, hL₂, hT_ne, ?_, ?_⟩, hlt⟩
  · rw [TauCeti.OreExtension.isRightGcd_def] at hgcd₀ ⊢
    rw [← hgcd₀]
    refine le_antisymm ?_ ?_
    · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
      rw [show T = T₀ - S * L₁ by rw [← hdiv, add_sub_cancel_left]]
      exact Submodule.sub_mem _
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self T₀))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨S, rfl⟩))
    · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
      rw [← hdiv]
      exact Submodule.add_mem _
        (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨S, rfl⟩))
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self T))
  · rw [TauCeti.OreExtension.isLclm_def]
    refine le_antisymm ?_ ?_
    · rintro x ⟨hxT, hxL₁⟩
      obtain ⟨R₁, rfl⟩ := Ideal.mem_span_singleton'.mp hxT
      have hRT₀_L₁ : R₁ * T₀ ∈ Ideal.span ({L₁} : Set (DiffOp k)) := by
        rw [← hdiv, mul_add, ← mul_assoc]
        exact Ideal.add_mem _ (Ideal.mem_span_singleton'.mpr ⟨R₁ * S, rfl⟩) hxL₁
      have hRT₀_inf : R₁ * T₀ ∈ Ideal.span ({L₂ * T₀} : Set (DiffOp k)) := by
        rw [← TauCeti.OreExtension.isLclm_def.mp hlclm₀]
        exact ⟨Ideal.mem_span_singleton'.mpr ⟨R₁, rfl⟩, hRT₀_L₁⟩
      obtain ⟨W, hW⟩ := Ideal.mem_span_singleton'.mp hRT₀_inf
      have hWL₂ : W * L₂ = R₁ :=
        mul_right_cancel₀ hT₀_ne (by rwa [← mul_assoc] at hW)
      exact Ideal.mem_span_singleton'.mpr ⟨W, by rw [← mul_assoc, hWL₂]⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      refine ⟨Ideal.mem_span_singleton'.mpr ⟨L₂, rfl⟩, ?_⟩
      have hL₂T₀ : L₂ * T₀ ∈ Ideal.span ({L₁} : Set (DiffOp k)) :=
        TauCeti.OreExtension.rightDvd_iff_mem_span.mp hlclm₀.rightDvd_right
      rw [show L₂ * T = L₂ * T₀ - (L₂ * S) * L₁ by
        rw [← hdiv, mul_add, mul_assoc, add_sub_cancel_left]]
      exact Ideal.sub_mem _ hL₂T₀ (Ideal.mem_span_singleton'.mpr ⟨L₂ * S, rfl⟩)

end Equivalence

/-! ### 3. Generalized Airy operators -/

section GeneralizedAiry

variable {k : Type*} [Field k]

/-- The operator $P(\partial) + Q(x) \in k(x)[\partial]$ associated to $P, Q \in k[X]$. -/
def airyOp (P Q : k[X]) : DiffOp k :=
  Polynomial.aeval (TauCeti.OreExtension.X : DiffOp k) P +
    TauCeti.OreExtension.C (algebraMap k[X] (RatFunc k) Q)

/-- Definitional unfolding of `Papers.arxiv_2607_00359.airyOp`. -/
theorem airyOp_def (P Q : k[X]) :
    airyOp P Q =
      Polynomial.aeval (TauCeti.OreExtension.X : DiffOp k) P +
        TauCeti.OreExtension.C (algebraMap k[X] (RatFunc k) Q) :=
  rfl

@[simp]
theorem coeff_aeval_X (P : k[X]) (i : ℕ) :
    (Polynomial.aeval (TauCeti.OreExtension.X : DiffOp k) P).coeff i =
      RatFunc.C (P.coeff i) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, TauCeti.OreExtension.coeff_add, ih₁, ih₂, Polynomial.coeff_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.smul_monomial,
      RatFunc.smul_eq_C_mul, mul_one, TauCeti.OreExtension.coeff_monomial,
      Polynomial.coeff_monomial]
    by_cases h : n = i
    · subst h; simp
    · simp [h, Ne.symm h]

@[simp]
theorem coeff_airyOp_zero (P Q : k[X]) :
    (airyOp P Q).coeff 0 = RatFunc.C (P.coeff 0) + algebraMap k[X] (RatFunc k) Q := by
  simp [airyOp_def]

@[simp]
theorem coeff_airyOp_succ (P Q : k[X]) (i : ℕ) :
    (airyOp P Q).coeff (i + 1) = RatFunc.C (P.coeff (i + 1)) := by
  simp [airyOp_def]

/-- Every operator `airyOp P Q` has polynomial coefficients (`airyOp P Q ∈ polyDiffOpSubalgebra k`).
-/
theorem airyOp_mem_polyDiffOpSubalgebra (P Q : k[X]) :
    airyOp P Q ∈ polyDiffOpSubalgebra k :=
  (polyDiffOpSubalgebra k).add_mem
    (aeval_X_mem_polyDiffOpSubalgebra P)
    (C_algebraMap_mem_polyDiffOpSubalgebra Q)

/-- Under the normalization $Q_1(0) = 0$ and $Q_2(0) = 0$, the representation
`airyOp P Q = P(∂) + Q(x)` uniquely determines both polynomials $P$ and $Q$. -/
theorem airyOp_eq_iff {P₁ Q₁ P₂ Q₂ : k[X]} (hQ₁ : Q₁.eval 0 = 0) (hQ₂ : Q₂.eval 0 = 0) :
    airyOp P₁ Q₁ = airyOp P₂ Q₂ ↔ P₁ = P₂ ∧ Q₁ = Q₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hP, hQ⟩ ↦ by rw [hP, hQ]⟩
  have hC : ∀ c : k, RatFunc.C c = algebraMap k[X] (RatFunc k) (Polynomial.C c) := fun c ↦ by
    simp
  have h0 : Polynomial.C (P₁.coeff 0) + Q₁ = Polynomial.C (P₂.coeff 0) + Q₂ := by
    have hcoeff0 := congrArg (fun L : DiffOp k ↦ L.coeff 0) h
    simp only [coeff_airyOp_zero, hC, ← map_add] at hcoeff0
    exact RatFunc.algebraMap_injective k hcoeff0
  have hp0 : P₁.coeff 0 = P₂.coeff 0 := by
    have heval := congrArg (Polynomial.eval 0) h0
    simpa [hQ₁, hQ₂] using heval
  have hP : P₁ = P₂ := by
    ext i
    cases i with
    | zero => exact hp0
    | succ i =>
      have hcoeff := congrArg (fun L : DiffOp k ↦ L.coeff (i + 1)) h
      simp only [coeff_airyOp_succ] at hcoeff
      exact RatFunc.C.injective hcoeff
  refine ⟨hP, ?_⟩
  rw [hP] at h0
  exact add_left_cancel h0

/-- When $P$ is monic and $Q(0) = 0$, the operator `airyOp P Q` is nonzero. -/
theorem airyOp_ne_zero {P Q : k[X]} (hP : P.Monic) (hQ0 : Q.eval 0 = 0) :
    airyOp P Q ≠ 0 := by
  intro h0
  have hz : (0 : DiffOp k) = airyOp 0 0 := by
    ext i
    cases i <;> simp
  rw [hz] at h0
  exact hP.ne_zero ((airyOp_eq_iff hQ0 Polynomial.eval_zero).mp h0).1

/-- For any polynomial $P \in k[X]$ of degree $n$ and any $Q \in k[X]$, the operator `airyOp P Q`
has order $n$. -/
theorem diffOpOrder_airyOp {P Q : k[X]} {n : ℕ} (hPn : P.degree = (n : WithBot ℕ)) :
    diffOpOrder (airyOp P Q) = n := by
  have hp_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hPn
  have hnat : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hPn
  refine le_antisymm (TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_) ?_
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [coeff_airyOp_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
      refine TauCeti.OreExtension.le_natDegree_of_ne_zero ?_
      rw [coeff_airyOp_succ, ← hnat, ← Polynomial.leadingCoeff]
      intro hC
      exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
        (RatFunc.C_injective (hC.trans (map_zero _).symm))

/-- When $P \in k[X]$ is monic of positive degree $n \ne 0$, the operator `airyOp P Q` is monic in
$k(x)[\partial]$. -/
theorem airyOp_monic {P Q : k[X]} {n : ℕ} (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ))
    (hn : n ≠ 0) : (airyOp P Q).Monic := by
  have hnat : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hPn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one] at hm
  subst hm
  rw [TauCeti.OreExtension.monic_iff, TauCeti.OreExtension.leadingCoeff_def,
    show (airyOp P Q).natDegree = m + 1 from diffOpOrder_airyOp hPn, coeff_airyOp_succ,
    ← hnat, ← Polynomial.leadingCoeff, hP.leadingCoeff, map_one]

/-- A differential operator $L \in k(x)[\partial]$ is a generalized Airy operator of type $(n, m)$
if $L = P(\partial) + Q(x)$ for some monic $P \in k[X]$ of degree $n$ and some $Q \in k[X]$ of
degree $m$ with $Q(0) = 0$. -/
def IsGeneralizedAiryOfType (L : DiffOp k) (n m : ℕ) : Prop :=
  ∃ P Q : k[X], P.Monic ∧ P.degree = (n : WithBot ℕ) ∧ Q.degree = (m : WithBot ℕ) ∧
    Q.eval 0 = 0 ∧ L = airyOp P Q

/-- Definitional unfolding of `Papers.arxiv_2607_00359.IsGeneralizedAiryOfType`. -/
theorem isGeneralizedAiryOfType_def (L : DiffOp k) (n m : ℕ) :
    IsGeneralizedAiryOfType L n m =
      (∃ P Q : k[X], P.Monic ∧ P.degree = (n : WithBot ℕ) ∧ Q.degree = (m : WithBot ℕ) ∧
        Q.eval 0 = 0 ∧ L = airyOp P Q) := rfl

@[simp, grind =]
theorem isGeneralizedAiryOfType_iff {L : DiffOp k} {n m : ℕ} :
    IsGeneralizedAiryOfType L n m ↔
      ∃ P Q : k[X], P.Monic ∧ P.degree = (n : WithBot ℕ) ∧ Q.degree = (m : WithBot ℕ) ∧
        Q.eval 0 = 0 ∧ L = airyOp P Q := Iff.rfl

/-- A differential operator $L \in k(x)[\partial]$ is a generalized Airy operator if it is a
generalized Airy operator of type $(n, m)$ for some $n, m \in \mathbb{N}$. -/
def IsGeneralizedAiry (L : DiffOp k) : Prop :=
  ∃ n m : ℕ, IsGeneralizedAiryOfType L n m

/-- Definitional unfolding of `Papers.arxiv_2607_00359.IsGeneralizedAiry`. -/
theorem isGeneralizedAiry_def (L : DiffOp k) :
    IsGeneralizedAiry L = (∃ n m : ℕ, IsGeneralizedAiryOfType L n m) := rfl

@[simp, grind =]
theorem isGeneralizedAiry_iff {L : DiffOp k} :
    IsGeneralizedAiry L ↔ ∃ n m : ℕ, IsGeneralizedAiryOfType L n m := Iff.rfl

/-- Every generalized Airy operator of type $(n, m)$ is nonzero. -/
theorem IsGeneralizedAiryOfType.ne_zero {L : DiffOp k} {n m : ℕ}
    (hL : IsGeneralizedAiryOfType L n m) : L ≠ 0 := by
  obtain ⟨P, Q, hP, _, _, hQ0, rfl⟩ := hL
  exact airyOp_ne_zero hP hQ0

/-- Every generalized Airy operator of type $(n, m)$ with $n \ne 0$ is monic. -/
theorem IsGeneralizedAiryOfType.monic {L : DiffOp k} {n m : ℕ}
    (hL : IsGeneralizedAiryOfType L n m) (hn : n ≠ 0) : L.Monic := by
  obtain ⟨P, Q, hP, hPn, _, _, rfl⟩ := hL
  exact airyOp_monic hP hPn hn

/-- Every generalized Airy operator of type $(n, m)$ has order $n$. -/
theorem IsGeneralizedAiryOfType.diffOpOrder_eq {L : DiffOp k} {n m : ℕ}
    (hL : IsGeneralizedAiryOfType L n m) : diffOpOrder L = n := by
  obtain ⟨P, Q, _, hPn, _, _, rfl⟩ := hL
  exact diffOpOrder_airyOp hPn

/-- Every generalized Airy operator of type $(n, m)$ lies in $k[x][\partial]$. -/
theorem IsGeneralizedAiryOfType.mem_polyDiffOpSubalgebra {L : DiffOp k} {n m : ℕ}
    (hL : IsGeneralizedAiryOfType L n m) : L ∈ polyDiffOpSubalgebra k := by
  obtain ⟨P, Q, _, _, _, _, rfl⟩ := hL
  exact airyOp_mem_polyDiffOpSubalgebra P Q

/-- Every generalized Airy operator of type $(n, m)$ satisfies $m \ne 0$ (since $Q(0) = 0$ excludes
nonzero constant polynomials). -/
theorem IsGeneralizedAiryOfType.ne_zero_right {L : DiffOp k} {n m : ℕ}
    (hL : IsGeneralizedAiryOfType L n m) : m ≠ 0 := by
  obtain ⟨_, Q, _, _, hQm, hQ0, _⟩ := hL
  rintro rfl
  have hQC : Q = Polynomial.C (Q.coeff 0) :=
    Polynomial.eq_C_of_degree_le_zero (by simp [hQm])
  have hc0 : Q.coeff 0 = 0 := by
    rw [hQC, Polynomial.eval_C] at hQ0
    exact hQ0
  rw [hQC, hc0, map_zero, Polynomial.degree_zero] at hQm
  exact WithBot.bot_ne_coe hQm

end GeneralizedAiry

section AirySharpness

variable {k : Type*} [Field k] [CharZero k]

/-- Sharpness of $nm \ne 0$ at type $(0, 1)$ (where $\gcd(0, 1) = 1$): over any field $k$ of
characteristic zero, $1 + x$ and $1 + 2x$ are distinct generalized Airy operators of type $(0, 1)$
that are equivalent over $k(x)$. -/
theorem isGeneralizedAiryOfType_airyOp_one_X_and_two_smul_X :
    IsGeneralizedAiryOfType (airyOp (1 : k[X]) Polynomial.X) 0 1 ∧
      IsGeneralizedAiryOfType (airyOp (1 : k[X]) (2 • Polynomial.X)) 0 1 ∧
      IsEquivalent (airyOp (1 : k[X]) Polynomial.X)
        (airyOp (1 : k[X]) (2 • Polynomial.X)) ∧
      airyOp (1 : k[X]) Polynomial.X ≠ airyOp (1 : k[X]) (2 • Polynomial.X) := by
  have h2X_eq : (2 • Polynomial.X : k[X]) = Polynomial.C (2 : k) * Polynomial.X := by
    rw [nsmul_eq_mul, Polynomial.C_ofNat]
    norm_num
  have h1 : IsGeneralizedAiryOfType (airyOp (1 : k[X]) Polynomial.X) 0 1 :=
    ⟨1, Polynomial.X, Polynomial.monic_one, Polynomial.degree_one,
      by rw [Polynomial.degree_X]; rfl, Polynomial.eval_X, rfl⟩
  have h2 : IsGeneralizedAiryOfType (airyOp (1 : k[X]) (2 • Polynomial.X)) 0 1 :=
    ⟨1, 2 • Polynomial.X, Polynomial.monic_one, Polynomial.degree_one,
      by rw [h2X_eq, Polynomial.degree_C_mul (two_ne_zero (α := k)), Polynomial.degree_X]; rfl,
      by rw [h2X_eq, Polynomial.eval_mul, Polynomial.eval_X, mul_zero], rfl⟩
  refine ⟨h1, h2, ⟨1, h1.ne_zero, h2.ne_zero, one_ne_zero, ?_, ?_⟩, ?_⟩
  · rw [TauCeti.OreExtension.isRightGcd_def, Ideal.span_singleton_one, top_sup_eq]
  · have htop₁ : Ideal.span ({airyOp (1 : k[X]) Polynomial.X} : Set (DiffOp k)) = ⊤ :=
      TauCeti.OreExtension.span_singleton_eq_top_iff.mpr ⟨h1.ne_zero, h1.diffOpOrder_eq⟩
    have htop₂ : Ideal.span ({airyOp (1 : k[X]) (2 • Polynomial.X)} : Set (DiffOp k)) = ⊤ :=
      TauCeti.OreExtension.span_singleton_eq_top_iff.mpr ⟨h2.ne_zero, h2.diffOpOrder_eq⟩
    rw [TauCeti.OreExtension.isLclm_def, Ideal.span_singleton_one, mul_one, htop₁, htop₂,
      top_inf_eq]
  · intro heq
    have hX :=
      ((airyOp_eq_iff Polynomial.eval_X
        (by rw [h2X_eq, Polynomial.eval_mul, Polynomial.eval_X, mul_zero])).mp heq).2
    have hcoeff := congrArg (fun p : k[X] ↦ p.coeff 1) hX
    rw [h2X_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one] at hcoeff
    have h12 : (1 : k) ≠ 2 := by norm_num
    exact h12 hcoeff

end AirySharpness

/-! ### 4. Formal adjoint and self-duality -/

section AdjointAndSelfDuality

variable {k : Type*} [Field k]

/-- The monic-preserving formal adjoint $\mathcal{L}^* = \sum_{i=0}^n (-1)^{n-i} \partial^i a_i$
of a differential operator $\mathcal{L} = \sum_{i=0}^n a_i \partial^i \in k(x)[\partial]$ of order
$n$. -/
def adjointDiffOp (L : DiffOp k) : DiffOp k :=
  ∑ i ∈ Finset.range (diffOpOrder L + 1),
    (-1 : DiffOp k) ^ (diffOpOrder L - i) *
      (TauCeti.OreExtension.X : DiffOp k) ^ i *
      TauCeti.OreExtension.C (L.coeff i)

/-- Definitional unfolding of `adjointDiffOp`. -/
theorem adjointDiffOp_def (L : DiffOp k) :
    adjointDiffOp L =
      ∑ i ∈ Finset.range (diffOpOrder L + 1),
        (-1 : DiffOp k) ^ (diffOpOrder L - i) *
          (TauCeti.OreExtension.X : DiffOp k) ^ i *
          TauCeti.OreExtension.C (L.coeff i) :=
  rfl

/-- The polynomial $P^*(Y) = \sum_{i=0}^{\deg P} (-1)^{\deg P - i} p_i Y^i$ governing the constant-
coefficient part of the formal adjoint of $P(\partial)$. -/
def adjointPoly (P : k[X]) : k[X] :=
  ∑ i ∈ P.support, Polynomial.monomial i ((-1 : k) ^ (P.natDegree - i) * P.coeff i)

private theorem finset_sum_coeff_poly {ι : Type*} (s : Finset ι) (f : ι → k[X]) (i : ℕ) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Polynomial.coeff_add, ih, Finset.sum_insert hj]

open Polynomial in
private theorem coeff_adjointPoly_aux (P : k[X]) (i : ℕ) :
    (adjointPoly P).coeff i = (-1 : k) ^ (natDegree P - i) * P.coeff i := by
  change (∑ j ∈ P.support, monomial j ((-1 : k) ^ (natDegree P - j) * P.coeff j)).coeff i = _
  rw [finset_sum_coeff_poly]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [coeff_monomial, hji]
    · intro hnot
      exact absurd hi hnot
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hi, mul_zero]
    · intro j hj
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [coeff_monomial, hji]

/-- Explicit coefficient formula for `adjointPoly P` when $P$ has degree $n$. -/
theorem coeff_adjointPoly {P : k[X]} {n : ℕ} (hPn : P.degree = (n : WithBot ℕ)) (i : ℕ) :
    (adjointPoly P).coeff i = (-1 : k) ^ (n - i) * P.coeff i := by
  rw [coeff_adjointPoly_aux, Polynomial.natDegree_eq_of_degree_eq_some hPn]

private theorem support_adjointPoly (P : k[X]) : (adjointPoly P).support = P.support := by
  ext i
  simp only [Polynomial.mem_support_iff, coeff_adjointPoly_aux, mul_ne_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), h⟩⟩

/-- `adjointPoly` preserves polynomial degree (`(adjointPoly P).degree = P.degree`). -/
theorem degree_adjointPoly (P : k[X]) : (adjointPoly P).degree = P.degree := by
  rw [Polynomial.degree, Polynomial.degree, support_adjointPoly]

open Polynomial in
private theorem natDegree_adjointPoly (P : k[X]) :
    natDegree (adjointPoly P) = natDegree P :=
  natDegree_eq_natDegree (degree_adjointPoly P)

/-- `Papers.arxiv_2607_00359.adjointPoly` preserves monicity. -/
theorem adjointPoly_monic {P : k[X]} (hP : P.Monic) : (adjointPoly P).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_adjointPoly, coeff_adjointPoly_aux,
    Nat.sub_self, pow_zero, one_mul, ← Polynomial.leadingCoeff, hP.leadingCoeff]

@[simp]
theorem adjointPoly_zero : adjointPoly (0 : k[X]) = 0 := by
  ext i
  simp [coeff_adjointPoly_aux]

@[simp]
theorem adjointPoly_one : adjointPoly (1 : k[X]) = 1 := by
  ext i
  simp [coeff_adjointPoly_aux]

@[simp]
theorem adjointPoly_adjointPoly (P : k[X]) : adjointPoly (adjointPoly P) = P := by
  ext i
  rw [coeff_adjointPoly_aux, natDegree_adjointPoly, coeff_adjointPoly_aux, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

/-- Every even polynomial $S(X^2)$ is fixed by `Papers.arxiv_2607_00359.adjointPoly`. -/
theorem adjointPoly_comp_X_sq (S : k[X]) :
    adjointPoly (S.comp (Polynomial.X ^ 2)) = S.comp (Polynomial.X ^ 2) := by
  have hodd : ∀ (T : k[X]) (m : ℕ), (T.comp (Polynomial.X ^ 2)).coeff (2 * m + 1) = 0 := by
    intro T m
    induction T using Polynomial.induction_on' with
    | add S₁ S₂ ih₁ ih₂ =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂, add_zero]
    | monomial j c =>
      rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
      have hne : 2 * m + 1 ≠ 2 * j := by omega
      simp [hne]
  ext i
  rw [coeff_adjointPoly_aux]
  by_cases h0 : (S.comp (Polynomial.X ^ 2)).coeff i = 0
  · rw [h0, mul_zero]
  · have hdeg_even : Even (Polynomial.natDegree (S.comp (Polynomial.X ^ 2))) := by
      by_cases hS : S = 0
      · simp [hS]
      · rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
        exact ⟨S.natDegree, by ring⟩
    have hi_even : Even i := by
      by_contra hi_odd
      rw [Nat.not_even_iff_odd] at hi_odd
      rcases hi_odd with ⟨m, rfl⟩
      exact h0 (hodd S m)
    have hle : i ≤ Polynomial.natDegree (S.comp (Polynomial.X ^ 2)) :=
      Polynomial.le_natDegree_of_ne_zero h0
    rcases hdeg_even with ⟨a, ha⟩
    rcases hi_even with ⟨b, hb⟩
    have hsub_even : Even (Polynomial.natDegree (S.comp (Polynomial.X ^ 2)) - i) :=
      ⟨a - b, by omega⟩
    rw [hsub_even.neg_one_pow, one_mul]

/-- Formal adjoint of `airyOp P Q` when $P$ has degree $n$:
`(airyOp P Q)^* = airyOp (adjointPoly P) ((-1)^n • Q)`. -/
theorem adjointDiffOp_airyOp {P Q : k[X]} {n : ℕ} (hPn : P.degree = (n : WithBot ℕ)) :
    adjointDiffOp (airyOp P Q) = airyOp (adjointPoly P) ((-1 : k) ^ n • Q) := by
  have hord : diffOpOrder (airyOp P Q) = n := diffOpOrder_airyOp hPn
  have hneg_pow : ∀ m : ℕ,
      (-1 : DiffOp k) ^ m = TauCeti.OreExtension.C (RatFunc.C ((-1 : k) ^ m)) := fun m ↦ by
    have h1 : (-1 : DiffOp k) = TauCeti.OreExtension.C (RatFunc.C (-1 : k)) := by
      rw [map_neg, map_one, map_neg, TauCeti.OreExtension.C_one]
    rw [h1, ← TauCeti.OreExtension.CRingHom_eq_C, ← map_pow, TauCeti.OreExtension.CRingHom_eq_C,
      ← map_pow]
  have hterm_zero : (-1 : DiffOp k) ^ (n - 0) * (TauCeti.OreExtension.X : DiffOp k) ^ 0 *
      TauCeti.OreExtension.C ((airyOp P Q).coeff 0) =
      TauCeti.OreExtension.C (RatFunc.C ((-1 : k) ^ n * P.coeff 0) +
        algebraMap k[X] (RatFunc k) ((-1 : k) ^ n • Q)) := by
    rw [Nat.sub_zero, pow_zero, mul_one, hneg_pow, coeff_airyOp_zero,
      ← TauCeti.OreExtension.C_mul, mul_add, ← map_mul, Polynomial.smul_eq_C_mul, map_mul]
    simp
  have hterm_succ : ∀ r : ℕ,
      (-1 : DiffOp k) ^ (n - (r + 1)) * (TauCeti.OreExtension.X : DiffOp k) ^ (r + 1) *
        TauCeti.OreExtension.C ((airyOp P Q).coeff (r + 1)) =
      TauCeti.OreExtension.monomial (r + 1)
        (RatFunc.C ((-1 : k) ^ (n - (r + 1)) * P.coeff (r + 1))) := fun r ↦ by
    rw [coeff_airyOp_succ, mul_assoc, diffOp_X_pow_mul_C_const, hneg_pow, ← mul_assoc,
      ← TauCeti.OreExtension.C_mul, ← map_mul, TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
  rw [adjointDiffOp_def, hord]
  ext m
  rw [TauCeti.OreExtension.finsetSum_coeff]
  cases m with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · rw [hterm_zero, coeff_airyOp_zero, coeff_adjointPoly hPn, Nat.sub_zero]; simp
    · intro i _ hi0
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      rw [Nat.succ_eq_add_one] at hr; subst hr; rw [hterm_succ]; simp
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hnot
  | succ j =>
    rw [coeff_airyOp_succ, coeff_adjointPoly hPn]
    by_cases hj : j + 1 ≤ n
    · rw [Finset.sum_eq_single (j + 1)]
      · rw [hterm_succ]; simp
      · intro i _ hij
        cases i with
        | zero => rw [hterm_zero]; simp
        | succ r =>
          have hrj : r ≠ j := by omega
          rw [hterm_succ]; simp [hrj]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
    · have hgt : Polynomial.natDegree P < j + 1 := by
        rw [Polynomial.natDegree_eq_of_degree_eq_some hPn]; omega
      rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, map_zero]
      intro i hi
      cases i with
      | zero => rw [hterm_zero]; simp
      | succ r =>
        have hrj : r ≠ j := by have := Finset.mem_range.mp hi; omega
        rw [hterm_succ]; simp [hrj]

/-- The formal adjoint of a generalized Airy operator of type $(n, m)$ is again a generalized Airy
operator of the same type $(n, m)$. -/
theorem IsGeneralizedAiryOfType.adjointDiffOp {L : DiffOp k} {n m : ℕ}
    (hL : IsGeneralizedAiryOfType L n m) :
    IsGeneralizedAiryOfType (adjointDiffOp L) n m := by
  obtain ⟨P, Q, hP, hPn, hQm, hQ0, rfl⟩ := hL
  have hc : (-1 : k) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)
  refine ⟨adjointPoly P, (-1 : k) ^ n • Q, adjointPoly_monic hP, ?_, ?_, ?_,
    adjointDiffOp_airyOp hPn⟩
  · rw [degree_adjointPoly, hPn]
  · rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul hc, hQm]
  · rw [Polynomial.eval_smul, hQ0, smul_zero]

/-- The formal adjoint of a generalized Airy operator is a generalized Airy operator. -/
theorem IsGeneralizedAiry.adjointDiffOp {L : DiffOp k} (hL : IsGeneralizedAiry L) :
    IsGeneralizedAiry (adjointDiffOp L) := by
  obtain ⟨n, m, h⟩ := hL
  exact ⟨n, m, h.adjointDiffOp⟩

/-- A differential operator $L \in k(x)[\partial]$ is self-dual if it is equivalent over $k(x)$ to
its formal adjoint `adjointDiffOp L`. -/
def IsSelfDual (L : DiffOp k) : Prop :=
  IsEquivalent L (adjointDiffOp L)

/-- Definitional unfolding of `Papers.arxiv_2607_00359.IsSelfDual`. -/
theorem isSelfDual_def (L : DiffOp k) :
    IsSelfDual L = IsEquivalent L (adjointDiffOp L) := rfl

@[simp, grind =]
theorem isSelfDual_iff {L : DiffOp k} :
    IsSelfDual L ↔ IsEquivalent L (adjointDiffOp L) := Iff.rfl

/-- Every nonzero differential operator fixed by `adjointDiffOp` is self-dual. -/
theorem IsSelfDual.of_eq {L : DiffOp k} (hL : L ≠ 0) (h : adjointDiffOp L = L) :
    IsSelfDual L := by
  rw [isSelfDual_iff, h]
  exact IsEquivalent.refl hL

end AdjointAndSelfDuality

end Papers.arxiv_2607_00359
