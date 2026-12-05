module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tauheed, Akhlad Iqbal, Amir Suhail,
   "Interval-Valued Optimization Problems for Strongly LU-E-Invex and Strongly LU-E-Preinvex
   Functions", arXiv:2602.23704, https://arxiv.org/abs/2602.23704. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.SignedProduct
public import Papers.arxiv_2602_23704.InvexSets

/-!
# Strongly LU-$\mathcal{E}$-Preinvex Functions, Examples, and Algebraic Closure

Formalization of the interval-valued generalized preinvexity classes, reduction bridges,
separating examples, endpoint characterization, $\lambda = 0$ specialization, and nonnegative
linear combination closure from Section 3 of `arXiv:2602.23704`, verified in Lean under standard
Lean axioms.

## Main declarations

- **Core interval-valued preinvexity predicates (`Papers.arxiv_2602_23704`)**:
  - `IsSLUEPreinvexOn`, `IsStrictSLUEPreinvexOn`, `IsLUEPreinvexOn`, `IsSSLUEPreinvexOn`,
    `IsSemiLUEPreinvexOn`, `IsPSLUEPreinvexOn`, `IsPLUEPreinvexOn`
  - Definitional (`_def`), simplification (`@[simp, grind =]` `_iff`), accessor, and reduction
    bridge APIs (`isSLUEPreinvexOn_pure_iff_isStronglyEPreinvexOn`,
    `IsSLUEPreinvexOn.isLUEPreinvexOn`, `IsSSLUEPreinvexOn.isSemiLUEPreinvexOn`,
    `IsPSLUEPreinvexOn.isPLUEPreinvexOn`, `isSLUEPreinvexOn_zero_iff`,
    `isSLUEPreinvexOn_sub_iff`, `isSLUEPreinvexOn_pure_sub_iff_isStronglyEConvexOn`,
    `isLUEPreinvexOn_pure_iff_isEPreinvexOn`, `isLUEPreinvexOn_pure_id_iff_isPreinvexOn`,
    `isSSLUEPreinvexOn_id_iff_isSLUEPreinvexOn`)
- **Separating examples**:
  - `example3_1_isSLUEPreinvexOn_not_isSSLUEPreinvexOn`
  - `example3_2_not_isSSLUEPreinvexOn_and_not_isSLUEPreinvexOn`,
    `example3_2_repaired_isSSLUEPreinvexOn_not_isSLUEPreinvexOn`
- **Endpoint characterization, specialization, and linear combinations**:
  - `isSLUEPreinvexOn_iff_endpoints`, `IsSLUEPreinvexOn.domLe_eval_add`
  - `domLe_nonneg_linear_comb`, `isSLUEPreinvexOn_finset_sum`, `isSLUEPreinvexOn_fin_sum`

## Source correspondence

Read against `main.tex` (`arXiv:2602.23704`, lines 413–728):

- `\label{definition 3.1 p3}`: `IsSLUEPreinvexOn`, `IsStrictSLUEPreinvexOn`, `IsLUEPreinvexOn`,
  and reduction bridges.
- Semi-strongly LU-$\mathcal{E}$-preinvexity (Definition 3.2): `IsSSLUEPreinvexOn`,
  `IsSemiLUEPreinvexOn`, and `IsSSLUEPreinvexOn.isSemiLUEPreinvexOn`.
- `\label{example3.1}`: `example3_1_isSLUEPreinvexOn_not_isSSLUEPreinvexOn`.
- `\label{example3.2}`: `example3_2_not_isSSLUEPreinvexOn_and_not_isSLUEPreinvexOn` and repaired
  separation witness `example3_2_repaired_isSSLUEPreinvexOn_not_isSLUEPreinvexOn`.
- `\label{theorem 3.1 p4}`: `isSLUEPreinvexOn_iff_endpoints`.
- Unnumbered specialization theorem ($\lambda = 0$): `IsSLUEPreinvexOn.domLe_eval_add`.
- `\label{lemma 3.1 p4}` and unnumbered linear-combination theorem: `domLe_nonneg_linear_comb`,
  `isSLUEPreinvexOn_finset_sum`, `isSLUEPreinvexOn_fin_sum`.
- Pseudo strongly LU-$\mathcal{E}$-preinvexity (Definition 3.3): `IsPSLUEPreinvexOn`,
  `IsPLUEPreinvexOn`, and `IsPSLUEPreinvexOn.isPLUEPreinvexOn`.

## Formalization Notes

- `\label{example3.2}`: the stated function $\tilde{h}(\zeta) = [\zeta, \zeta + 1]$ with
  $\mathcal{E}(\zeta) = -\zeta$ and $\Psi(\zeta, \delta) = \zeta - \delta$ fails to be
  semi-strongly LU-$\mathcal{E}$-preinvex on $\mathbb{R}$ (for instance at
  $\zeta = \delta = -1$, $\alpha = 0$, $\lambda = 0$), as verified in
  `example3_2_not_isSSLUEPreinvexOn_and_not_isSLUEPreinvexOn`. A valid separating witness on
  $\mathbb{R}$ is established in `example3_2_repaired_isSSLUEPreinvexOn_not_isSLUEPreinvexOn`.
-/

public section

namespace Papers.arxiv_2602_23704

open scoped NonemptyInterval IntervalDominance

/-! ### Core interval-valued preinvexity predicates -/

section CoreDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An interval-valued function `h : V → NonemptyInterval ℝ` is strongly LU-`E`-preinvex with
respect to `Ψ` on `S` if `S` is strongly `E`-invex with respect to `Ψ` and
`(h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
  ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam))`
for all `ζ, δ ∈ S` and `α, lam ∈ [0, 1]`. -/
def IsSLUEPreinvexOn (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
          ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam))

theorem isSLUEPreinvexOn_def (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) :
    IsSLUEPreinvexOn E Ψ S h =
      (IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
              ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam))) :=
  (rfl)

@[simp, grind =]
theorem isSLUEPreinvexOn_iff {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} :
    IsSLUEPreinvexOn E Ψ S h ↔
      IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
              ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam)) :=
  Iff.rfl

/-- Extract strong `E`-invexity of the domain from strong LU-`E`-preinvexity of `h` on `S`. -/
theorem IsSLUEPreinvexOn.isStronglyEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsSLUEPreinvexOn E Ψ S h) :
    IsStronglyEInvexSet E Ψ S :=
  hh.1

/-- Apply the defining LU inequality of a strongly LU-`E`-preinvex function at `ζ, δ ∈ S` and
`α, lam ∈ [0, 1]`. -/
theorem IsSLUEPreinvexOn.apply_le {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsSLUEPreinvexOn E Ψ S h) {ζ δ : V}
    (hζ : ζ ∈ S) (hδ : δ ∈ S) {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
      ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam)) :=
  hh.2 hζ hδ hα hlam

/-- An interval-valued function `h : V → NonemptyInterval ℝ` is strictly strongly LU-`E`-preinvex
with respect to `Ψ` on `S` if `S` is strongly `E`-invex and the LU inequality holds strictly
whenever `α • ζ + E ζ ≠ α • δ + E δ` and `lam ∈ (0, 1)`. -/
def IsStrictSLUEPreinvexOn (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃lam⦄, lam ∈ Set.Ioo (0 : ℝ) 1 → α • ζ + E ζ ≠ α • δ + E δ →
        (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLt
          ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam))

theorem isStrictSLUEPreinvexOn_def (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) :
    IsStrictSLUEPreinvexOn E Ψ S h =
      (IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Ioo (0 : ℝ) 1 → α • ζ + E ζ ≠ α • δ + E δ →
            (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLt
              ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam))) :=
  (rfl)

@[simp, grind =]
theorem isStrictSLUEPreinvexOn_iff {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} :
    IsStrictSLUEPreinvexOn E Ψ S h ↔
      IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Ioo (0 : ℝ) 1 → α • ζ + E ζ ≠ α • δ + E δ →
            (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLt
              ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam)) :=
  Iff.rfl

/-- Extract strong `E`-invexity of the domain from strict strong LU-`E`-preinvexity. -/
theorem IsStrictSLUEPreinvexOn.isStronglyEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsStrictSLUEPreinvexOn E Ψ S h) :
    IsStronglyEInvexSet E Ψ S :=
  hh.1

/-- Apply the strict LU inequality of a strictly strongly LU-`E`-preinvex function. -/
theorem IsStrictSLUEPreinvexOn.apply_lt {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsStrictSLUEPreinvexOn E Ψ S h) {ζ δ : V}
    (hζ : ζ ∈ S) (hδ : δ ∈ S) {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hne : α • ζ + E ζ ≠ α • δ + E δ) :
    (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLt
      ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam)) :=
  hh.2 hζ hδ hα hlam hne

/-- An interval-valued function `h : V → NonemptyInterval ℝ` is LU-`E`-preinvex with respect to
`Ψ` on `S` (the `α = 0` specialization of strong LU-`E`-preinvexity) if `S` is `E`-invex and
`(h (E δ + lam • Ψ (E ζ) (E δ))).domLe ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam))`
for all `ζ, δ ∈ S` and `lam ∈ [0, 1]`. -/
def IsLUEPreinvexOn (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) : Prop :=
  IsEInvexSet E Ψ S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
      (h (E δ + lam • Ψ (E ζ) (E δ))).domLe
        ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam))

theorem isLUEPreinvexOn_def (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) :
    IsLUEPreinvexOn E Ψ S h =
      (IsEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          (h (E δ + lam • Ψ (E ζ) (E δ))).domLe
            ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam))) :=
  (rfl)

@[simp, grind =]
theorem isLUEPreinvexOn_iff {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} :
    IsLUEPreinvexOn E Ψ S h ↔
      IsEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          (h (E δ + lam • Ψ (E ζ) (E δ))).domLe
            ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam)) :=
  Iff.rfl

/-- An interval-valued function `h : V → NonemptyInterval ℝ` is semi-strongly LU-`E`-preinvex
with respect to `Ψ` on `S` if `S` is strongly `E`-invex with respect to `Ψ` and
`(h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
  ((h ζ).smulReal lam + (h δ).smulReal (1 - lam))`
for all `ζ, δ ∈ S` and `α, lam ∈ [0, 1]`. -/
def IsSSLUEPreinvexOn (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
          ((h ζ).smulReal lam + (h δ).smulReal (1 - lam))

theorem isSSLUEPreinvexOn_def (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) :
    IsSSLUEPreinvexOn E Ψ S h =
      (IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
              ((h ζ).smulReal lam + (h δ).smulReal (1 - lam))) :=
  (rfl)

@[simp, grind =]
theorem isSSLUEPreinvexOn_iff {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} :
    IsSSLUEPreinvexOn E Ψ S h ↔
      IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
              ((h ζ).smulReal lam + (h δ).smulReal (1 - lam)) :=
  Iff.rfl

/-- Extract strong `E`-invexity of the domain from semi-strong LU-`E`-preinvexity of `h`. -/
theorem IsSSLUEPreinvexOn.isStronglyEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsSSLUEPreinvexOn E Ψ S h) :
    IsStronglyEInvexSet E Ψ S :=
  hh.1

/-- Apply the defining LU inequality of a semi-strongly LU-`E`-preinvex function. -/
theorem IsSSLUEPreinvexOn.apply_le {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsSSLUEPreinvexOn E Ψ S h) {ζ δ : V}
    (hζ : ζ ∈ S) (hδ : δ ∈ S) {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
      ((h ζ).smulReal lam + (h δ).smulReal (1 - lam)) :=
  hh.2 hζ hδ hα hlam

/-- An interval-valued function `h : V → NonemptyInterval ℝ` is semi LU-`E`-preinvex with respect
to `Ψ` on `S` (the `α = 0` specialization of semi-strong LU-`E`-preinvexity) if `S` is `E`-invex
and `(h (E δ + lam • Ψ (E ζ) (E δ))).domLe ((h ζ).smulReal lam + (h δ).smulReal (1 - lam))` for
all `ζ, δ ∈ S` and `lam ∈ [0, 1]`. -/
def IsSemiLUEPreinvexOn (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) : Prop :=
  IsEInvexSet E Ψ S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
      (h (E δ + lam • Ψ (E ζ) (E δ))).domLe ((h ζ).smulReal lam + (h δ).smulReal (1 - lam))

theorem isSemiLUEPreinvexOn_def (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) :
    IsSemiLUEPreinvexOn E Ψ S h =
      (IsEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          (h (E δ + lam • Ψ (E ζ) (E δ))).domLe
            ((h ζ).smulReal lam + (h δ).smulReal (1 - lam))) :=
  (rfl)

@[simp, grind =]
theorem isSemiLUEPreinvexOn_iff {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} :
    IsSemiLUEPreinvexOn E Ψ S h ↔
      IsEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          (h (E δ + lam • Ψ (E ζ) (E δ))).domLe
            ((h ζ).smulReal lam + (h δ).smulReal (1 - lam)) :=
  Iff.rfl

/-- An interval-valued function `h : V → NonemptyInterval ℝ` is pseudo strongly LU-`E`-preinvex
with respect to `Ψ` on `S` if `S` is strongly `E`-invex and there exists a strictly LU-positive
map `Φ : V → V → NonemptyInterval ℝ` such that `(h (E ζ)).domLt (h (E δ))` implies
`(h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
  (h (E δ) + (Φ (E ζ) (E δ)).smulReal (lam * (lam - 1)))`
for all `ζ, δ ∈ S` and `α, lam ∈ [0, 1]`. -/
def IsPSLUEPreinvexOn (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧
    ∃ Φ : V → V → NonemptyInterval ℝ,
      (∀ u v, (0 : NonemptyInterval ℝ).domLt (Φ u v)) ∧
      ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 → (h (E ζ)).domLt (h (E δ)) →
          (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
            (h (E δ) + (Φ (E ζ) (E δ)).smulReal (lam * (lam - 1)))

theorem isPSLUEPreinvexOn_def (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) :
    IsPSLUEPreinvexOn E Ψ S h =
      (IsStronglyEInvexSet E Ψ S ∧
        ∃ Φ : V → V → NonemptyInterval ℝ,
          (∀ u v, (0 : NonemptyInterval ℝ).domLt (Φ u v)) ∧
          ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
            ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 → (h (E ζ)).domLt (h (E δ)) →
              (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
                (h (E δ) + (Φ (E ζ) (E δ)).smulReal (lam * (lam - 1)))) :=
  (rfl)

@[simp, grind =]
theorem isPSLUEPreinvexOn_iff {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} :
    IsPSLUEPreinvexOn E Ψ S h ↔
      IsStronglyEInvexSet E Ψ S ∧
        ∃ Φ : V → V → NonemptyInterval ℝ,
          (∀ u v, (0 : NonemptyInterval ℝ).domLt (Φ u v)) ∧
          ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
            ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 → (h (E ζ)).domLt (h (E δ)) →
              (h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).domLe
                (h (E δ) + (Φ (E ζ) (E δ)).smulReal (lam * (lam - 1))) :=
  Iff.rfl

/-- Extract strong `E`-invexity of the domain from pseudo strong LU-`E`-preinvexity. -/
theorem IsPSLUEPreinvexOn.isStronglyEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsPSLUEPreinvexOn E Ψ S h) :
    IsStronglyEInvexSet E Ψ S :=
  hh.1

/-- An interval-valued function `h : V → NonemptyInterval ℝ` is pseudo LU-`E`-preinvex with
respect to `Ψ` on `S` (the `α = 0` specialization of pseudo strong LU-`E`-preinvexity) if `S` is
`E`-invex and there exists a strictly LU-positive map `Φ : V → V → NonemptyInterval ℝ` such that
`(h (E ζ)).domLt (h (E δ))` implies
`(h (E δ + lam • Ψ (E ζ) (E δ))).domLe (h (E δ) + (Φ (E ζ) (E δ)).smulReal (lam * (lam - 1)))`
for all `ζ, δ ∈ S` and `lam ∈ [0, 1]`. -/
def IsPLUEPreinvexOn (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) : Prop :=
  IsEInvexSet E Ψ S ∧
    ∃ Φ : V → V → NonemptyInterval ℝ,
      (∀ u v, (0 : NonemptyInterval ℝ).domLt (Φ u v)) ∧
      ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        (h (E ζ)).domLt (h (E δ)) →
          (h (E δ + lam • Ψ (E ζ) (E δ))).domLe
            (h (E δ) + (Φ (E ζ) (E δ)).smulReal (lam * (lam - 1)))

theorem isPLUEPreinvexOn_def (E : V → V) (Ψ : V → V → V) (S : Set V)
    (h : V → NonemptyInterval ℝ) :
    IsPLUEPreinvexOn E Ψ S h =
      (IsEInvexSet E Ψ S ∧
        ∃ Φ : V → V → NonemptyInterval ℝ,
          (∀ u v, (0 : NonemptyInterval ℝ).domLt (Φ u v)) ∧
          ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            (h (E ζ)).domLt (h (E δ)) →
              (h (E δ + lam • Ψ (E ζ) (E δ))).domLe
                (h (E δ) + (Φ (E ζ) (E δ)).smulReal (lam * (lam - 1)))) :=
  (rfl)

@[simp, grind =]
theorem isPLUEPreinvexOn_iff {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} :
    IsPLUEPreinvexOn E Ψ S h ↔
      IsEInvexSet E Ψ S ∧
        ∃ Φ : V → V → NonemptyInterval ℝ,
          (∀ u v, (0 : NonemptyInterval ℝ).domLt (Φ u v)) ∧
          ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            (h (E ζ)).domLt (h (E δ)) →
              (h (E δ + lam • Ψ (E ζ) (E δ))).domLe
                (h (E δ) + (Φ (E ζ) (E δ)).smulReal (lam * (lam - 1))) :=
  Iff.rfl

end CoreDefs

/-! ### Reduction bridges to scalar preinvexity and convexity -/

section ReductionBridges

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma add_smul_sub_eq_convexCombo (lam : ℝ) (u v : V) :
    v + lam • (u - v) = lam • u + (1 - lam) • v := by
  rw [smul_sub, sub_smul, one_smul]
  abel

private lemma domLe_convexCombo_iff {u v w : NonemptyInterval ℝ} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    u.domLe (v.smulReal lam + w.smulReal (1 - lam)) ↔
      u.fst ≤ lam * v.fst + (1 - lam) * w.fst ∧ u.snd ≤ lam * v.snd + (1 - lam) * w.snd := by
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  rw [NonemptyInterval.domLe_iff, NonemptyInterval.fst_add, NonemptyInterval.snd_add,
    NonemptyInterval.fst_smulReal_of_nonneg hlam.1, NonemptyInterval.snd_smulReal_of_nonneg hlam.1,
    NonemptyInterval.fst_smulReal_of_nonneg h1, NonemptyInterval.snd_smulReal_of_nonneg h1]

private lemma pure_domLe_convexCombo_iff {a b c lam : ℝ} :
    (NonemptyInterval.pure a).domLe
        ((NonemptyInterval.pure b).smulReal lam +
          (NonemptyInterval.pure c).smulReal (1 - lam)) ↔
      a ≤ lam * b + (1 - lam) * c := by
  rw [NonemptyInterval.smulReal_pure, NonemptyInterval.smulReal_pure, NonemptyInterval.domLe_iff]
  simp

/-- A degenerate (singleton-valued) interval function `x ↦ pure (f x)` is strongly
LU-`E`-preinvex on `S` if and only if the scalar function `f` is strongly `E`-preinvex on `S`. -/
theorem isSLUEPreinvexOn_pure_iff_isStronglyEPreinvexOn {E : V → V} {Ψ : V → V → V} {S : Set V}
    {f : V → ℝ} :
    IsSLUEPreinvexOn E Ψ S (fun x ↦ NonemptyInterval.pure (f x)) ↔
      IsStronglyEPreinvexOn E Ψ S f := by
  simp only [isSLUEPreinvexOn_iff, isStronglyEPreinvexOn_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h ζ hζ δ hδ α hα lam hlam ↦ pure_domLe_convexCombo_iff.mp (h hζ hδ hα hlam),
     fun h ζ hζ δ hδ α hα lam hlam ↦ pure_domLe_convexCombo_iff.mpr (h hζ hδ hα hlam)⟩

/-- Every strongly LU-`E`-preinvex function is LU-`E`-preinvex (specializing `α = 0`). -/
theorem IsSLUEPreinvexOn.isLUEPreinvexOn {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsSLUEPreinvexOn E Ψ S h) :
    IsLUEPreinvexOn E Ψ S h :=
  ⟨hh.1.isEInvexSet, fun ζ hζ δ hδ lam hlam ↦ by
    simpa only [zero_smul, zero_add] using hh.2 hζ hδ ⟨le_rfl, zero_le_one⟩ hlam⟩

/-- Every semi-strongly LU-`E`-preinvex function is semi LU-`E`-preinvex
(specializing `α = 0`). -/
theorem IsSSLUEPreinvexOn.isSemiLUEPreinvexOn {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsSSLUEPreinvexOn E Ψ S h) :
    IsSemiLUEPreinvexOn E Ψ S h :=
  ⟨hh.1.isEInvexSet, fun ζ hζ δ hδ lam hlam ↦ by
    simpa only [zero_smul, zero_add] using hh.2 hζ hδ ⟨le_rfl, zero_le_one⟩ hlam⟩

/-- Every pseudo strongly LU-`E`-preinvex function is pseudo LU-`E`-preinvex
(specializing `α = 0`). -/
theorem IsPSLUEPreinvexOn.isPLUEPreinvexOn {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsPSLUEPreinvexOn E Ψ S h) :
    IsPLUEPreinvexOn E Ψ S h :=
  let ⟨Φ, hΦpos, hΦ⟩ := hh.2
  ⟨hh.1.isEInvexSet, Φ, hΦpos, fun ζ hζ δ hδ lam hlam hlt ↦ by
    simpa only [zero_smul, zero_add] using hΦ hζ hδ ⟨le_rfl, zero_le_one⟩ hlam hlt⟩

/-- The identically zero interval-valued function is strongly LU-`E`-preinvex on `S` if and only
if `S` is strongly `E`-invex. -/
theorem isSLUEPreinvexOn_zero_iff {E : V → V} {Ψ : V → V → V} {S : Set V} :
    IsSLUEPreinvexOn E Ψ S (fun _ ↦ (0 : NonemptyInterval ℝ)) ↔ IsStronglyEInvexSet E Ψ S := by
  refine ⟨fun hh ↦ hh.1, fun hS ↦ ⟨hS, fun _ _ _ _ _ _ lam _ ↦ ?_⟩⟩
  simp only [NonemptyInterval.zero_smulReal, add_zero, NonemptyInterval.domLe_refl]

/-- Strong LU-`E`-preinvexity with respect to `(u, v) ↦ u - v` simplifies to the strongly
`E`-convex combination condition on `S`. -/
theorem isSLUEPreinvexOn_sub_iff {E : V → V} {S : Set V} {h : V → NonemptyInterval ℝ} :
    IsSLUEPreinvexOn E (fun u v ↦ u - v) S h ↔
      IsStronglyEConvexSet E S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            (h (lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ))).domLe
              ((h (E ζ)).smulReal lam + (h (E δ)).smulReal (1 - lam)) := by
  simp only [isSLUEPreinvexOn_iff, isStronglyEInvexSet_sub_iff_isStronglyEConvexSet,
    add_smul_sub_eq_convexCombo]

/-- A real-valued function viewed as a degenerate interval function is strongly LU-`E`-preinvex
with respect to `(u, v) ↦ u - v` if and only if it is strongly `E`-convex. -/
theorem isSLUEPreinvexOn_pure_sub_iff_isStronglyEConvexOn {E : V → V} {S : Set V} {f : V → ℝ} :
    IsSLUEPreinvexOn E (fun u v ↦ u - v) S (fun x ↦ NonemptyInterval.pure (f x)) ↔
      IsStronglyEConvexOn E S f := by
  rw [isSLUEPreinvexOn_pure_iff_isStronglyEPreinvexOn,
    isStronglyEPreinvexOn_sub_iff_isStronglyEConvexOn]

/-- A degenerate interval function `x ↦ pure (f x)` is LU-`E`-preinvex on `S` if and only if
`f` is `E`-preinvex on `S`. -/
theorem isLUEPreinvexOn_pure_iff_isEPreinvexOn {E : V → V} {Ψ : V → V → V} {S : Set V}
    {f : V → ℝ} :
    IsLUEPreinvexOn E Ψ S (fun x ↦ NonemptyInterval.pure (f x)) ↔ IsEPreinvexOn E Ψ S f := by
  simp only [isLUEPreinvexOn_iff, isEPreinvexOn_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h ζ hζ δ hδ lam hlam ↦ pure_domLe_convexCombo_iff.mp (h hζ hδ hlam),
     fun h ζ hζ δ hδ lam hlam ↦ pure_domLe_convexCombo_iff.mpr (h hζ hδ hlam)⟩

/-- At `E = id`, a degenerate interval function `x ↦ pure (f x)` is LU-`id`-preinvex on `S` if
and only if `f` is `IsPreinvexOn ℝ Ψ S f`. -/
theorem isLUEPreinvexOn_pure_id_iff_isPreinvexOn {Ψ : V → V → V} {S : Set V} {f : V → ℝ} :
    IsLUEPreinvexOn id Ψ S (fun x ↦ NonemptyInterval.pure (f x)) ↔ IsPreinvexOn ℝ Ψ S f := by
  rw [isLUEPreinvexOn_pure_iff_isEPreinvexOn, isEPreinvexOn_id_iff_isPreinvexOn]

/-- At `E = id`, semi-strong LU-`id`-preinvexity coincides with strong LU-`id`-preinvexity. -/
theorem isSSLUEPreinvexOn_id_iff_isSLUEPreinvexOn {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} :
    IsSSLUEPreinvexOn id Ψ S h ↔ IsSLUEPreinvexOn id Ψ S h := by
  simp only [isSSLUEPreinvexOn_iff, isSLUEPreinvexOn_iff, id_eq]

end ReductionBridges

/-! ### Separating examples: SLU-$\mathcal{E}$-preinvexity vs. semi-SLU-$\mathcal{E}$-preinvexity -/

section SeparatingExamples

/-- Separating witness showing that strong LU-`E`-preinvexity does not imply semi-strong
LU-`E`-preinvexity: with `h ζ = [0, 1]` for `ζ > 0` and `[ζ, ζ + 1]` for `ζ ≤ 0`, `E ζ = |ζ|`,
and `Ψ u v = u + v` when `u, v` have the same sign (else `-v`), `h` is strongly LU-`E`-preinvex
on `ℝ` but not semi-strongly LU-`E`-preinvex (failing at `ζ = 0, δ = -1, α = 1/2, λ = 0`). -/
theorem example3_1_isSLUEPreinvexOn_not_isSSLUEPreinvexOn :
    let h : ℝ → NonemptyInterval ℝ := fun ζ ↦
      if 0 < ζ then ⟨(0, 1), by norm_num⟩
      else ⟨(ζ, ζ + 1), by linarith⟩
    let E : ℝ → ℝ := fun ζ ↦ |ζ|
    let Ψ : ℝ → ℝ → ℝ := fun ζ δ ↦
      if (0 ≤ ζ ∧ 0 ≤ δ) ∨ (ζ ≤ 0 ∧ δ ≤ 0) then ζ + δ else -δ
    IsSLUEPreinvexOn E Ψ Set.univ h ∧ ¬ IsSSLUEPreinvexOn E Ψ Set.univ h := by
  intro h E Ψ
  have hh_nonneg : ∀ x : ℝ, 0 ≤ x → h x = ⟨(0, 1), by norm_num⟩ := by
    intro x hx; dsimp [h]; split_ifs with hpos
    · rfl
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hpos) hx
      subst hx0; exact NonemptyInterval.ext (Prod.ext rfl (by simp))
  have hshift_nonneg : ∀ (x α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ α * x + |x| := by
    intro x α hα
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; nlinarith [hα.1, hα.2]
    · rw [abs_of_nonpos hx]; nlinarith [hα.1, hα.2]
  refine ⟨⟨isStronglyEInvexSet_univ, fun ζ _ δ _ α hα lam hlam ↦ ?_⟩, ?_⟩
  · have hu : 0 ≤ α * ζ + |ζ| := hshift_nonneg ζ α hα
    have hv : 0 ≤ α * δ + |δ| := hshift_nonneg δ α hα
    have hΨ : Ψ (α • ζ + E ζ) (α • δ + E δ) = (α * ζ + |ζ|) + (α * δ + |δ|) := by
      change (if (0 ≤ α * ζ + |ζ| ∧ 0 ≤ α * δ + |δ|) ∨
          (α * ζ + |ζ| ≤ 0 ∧ α * δ + |δ| ≤ 0) then
        (α * ζ + |ζ|) + (α * δ + |δ|) else -(α * δ + |δ|)) = _
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Or.inl ⟨hu, hv⟩) hnot
    have hp : 0 ≤ α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) := by
      rw [hΨ]; change 0 ≤ α * δ + |δ| + lam * ((α * ζ + |ζ|) + (α * δ + |δ|))
      nlinarith [hlam.1]
    rw [hh_nonneg _ hp, hh_nonneg (E ζ) (abs_nonneg ζ), hh_nonneg (E δ) (abs_nonneg δ),
      domLe_convexCombo_iff hlam]
    constructor <;> linarith
  · intro hss
    have hle := (domLe_convexCombo_iff ⟨le_rfl, zero_le_one⟩).mp <|
      hss.2 (ζ := (0 : ℝ)) trivial (δ := (-1 : ℝ)) trivial
        (α := (1 / 2 : ℝ)) (by constructor <;> norm_num)
        (lam := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
    have harg : (1 / 2 : ℝ) • (-1 : ℝ) + E (-1) + (0 : ℝ) • Ψ ((1 / 2 : ℝ) • 0 + E 0)
        ((1 / 2 : ℝ) • (-1) + E (-1)) = (1 / 2 : ℝ) := by dsimp [E]; norm_num
    have hneg : h (-1) = ⟨(-1, 0), by norm_num⟩ := by
      dsimp [h]; rw [ite_eq_right_iff.mpr (by norm_num)]
      exact NonemptyInterval.ext (Prod.ext rfl (by norm_num))
    have hfst := hle.1
    rw [harg, hh_nonneg (1 / 2) (by norm_num), hneg] at hfst
    dsimp at hfst; linarith

/-- Erratum witness for the naive linear example `h ζ = [ζ, ζ + 1]`, `E ζ = -ζ`,
`Ψ ζ δ = ζ - δ` on `ℝ`: `h` fails both semi-strong LU-`E`-preinvexity (at `ζ = δ = -1, α = 0,
λ = 0`) and strong LU-`E`-preinvexity (at `ζ = 0, δ = 1, α = 1/2, λ = 1/2`). -/
theorem example3_2_not_isSSLUEPreinvexOn_and_not_isSLUEPreinvexOn :
    let h : ℝ → NonemptyInterval ℝ := fun ζ ↦ ⟨(ζ, ζ + 1), by linarith⟩
    let E : ℝ → ℝ := fun ζ ↦ -ζ
    let Ψ : ℝ → ℝ → ℝ := fun ζ δ ↦ ζ - δ
    ¬ IsSSLUEPreinvexOn E Ψ Set.univ h ∧ ¬ IsSLUEPreinvexOn E Ψ Set.univ h := by
  intro h E Ψ
  refine ⟨?_, ?_⟩
  · intro hss
    have hfst := ((domLe_convexCombo_iff ⟨le_rfl, zero_le_one⟩).mp <|
      hss.2 (ζ := (-1 : ℝ)) trivial (δ := (-1 : ℝ)) trivial
        (α := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ (lam := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩).1
    dsimp [h, E, Ψ] at hfst; linarith
  · intro hsl
    have hfst := ((domLe_convexCombo_iff (by constructor <;> norm_num)).mp <|
      hsl.2 (ζ := (0 : ℝ)) trivial (δ := (1 : ℝ)) trivial
        (α := (1 / 2 : ℝ)) (by constructor <;> norm_num)
        (lam := (1 / 2 : ℝ)) (by constructor <;> norm_num)).1
    dsimp [h, E, Ψ] at hfst; linarith

/-- Repaired separating witness on `ℝ` showing that semi-strong LU-`E`-preinvexity does not imply
strong LU-`E`-preinvexity: with `E z = -z / 3`, `Ψ u v = u - v`, and `h z = [z^2, z^2 + 1]`,
`h` is semi-strongly LU-`E`-preinvex on `ℝ` but not strongly LU-`E`-preinvex (failing at
`ζ = δ = 1, α = 1, λ = 0`). -/
theorem example3_2_repaired_isSSLUEPreinvexOn_not_isSLUEPreinvexOn :
    let h : ℝ → NonemptyInterval ℝ := fun z ↦ ⟨(z ^ 2, z ^ 2 + 1), by linarith⟩
    let E : ℝ → ℝ := fun z ↦ -z / 3
    let Ψ : ℝ → ℝ → ℝ := fun u v ↦ u - v
    IsSSLUEPreinvexOn E Ψ Set.univ h ∧ ¬ IsSLUEPreinvexOn E Ψ Set.univ h := by
  intro h E Ψ
  refine ⟨⟨isStronglyEInvexSet_univ, fun ζ _ δ _ α hα lam hlam ↦ ?_⟩, ?_⟩
  · have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hp : α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) =
        (α - 1 / 3) * (lam * ζ + (1 - lam) * δ) := by
      change α * δ + (-δ / 3) + lam * ((α * ζ + (-ζ / 3)) - (α * δ + (-δ / 3))) = _; ring
    have hsq_coeff : (α - 1 / 3) ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
    have hconv_sq : (lam * ζ + (1 - lam) * δ) ^ 2 ≤ lam * ζ ^ 2 + (1 - lam) * δ ^ 2 := by
      have hdiff : lam * ζ ^ 2 + (1 - lam) * δ ^ 2 - (lam * ζ + (1 - lam) * δ) ^ 2 =
          lam * (1 - lam) * (ζ - δ) ^ 2 := by ring
      nlinarith [sq_nonneg (ζ - δ), mul_nonneg hlam.1 h1]
    have hmain : ((α - 1 / 3) * (lam * ζ + (1 - lam) * δ)) ^ 2 ≤
        lam * ζ ^ 2 + (1 - lam) * δ ^ 2 := by
      have hmul : ((α - 1 / 3) * (lam * ζ + (1 - lam) * δ)) ^ 2 =
          (α - 1 / 3) ^ 2 * (lam * ζ + (1 - lam) * δ) ^ 2 := by ring
      rw [hmul]; nlinarith [sq_nonneg (lam * ζ + (1 - lam) * δ)]
    rw [hp, domLe_convexCombo_iff hlam]; dsimp [h]; constructor <;> linarith
  · intro hsl
    have hfst := ((domLe_convexCombo_iff ⟨le_rfl, zero_le_one⟩).mp <|
      hsl.2 (ζ := (1 : ℝ)) trivial (δ := (1 : ℝ)) trivial
        (α := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩ (lam := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩).1
    dsimp [h, E, Ψ] at hfst; norm_num at hfst

end SeparatingExamples

/-! ### Endpoint characterization, specialization, and linear combinations -/

section EndpointAndLinearComb

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An interval-valued function `h` is strongly LU-`E`-preinvex on `S` with respect to `Ψ` if and
only if `S` is strongly `E`-invex and both endpoint functions `x ↦ (h x).fst` and
`x ↦ (h x).snd` are strongly `E`-preinvex on `S` with respect to `Ψ`. -/
theorem isSLUEPreinvexOn_iff_endpoints {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} :
    IsSLUEPreinvexOn E Ψ S h ↔
      IsStronglyEInvexSet E Ψ S ∧
        IsStronglyEPreinvexOn E Ψ S (fun x ↦ (h x).fst) ∧
        IsStronglyEPreinvexOn E Ψ S (fun x ↦ (h x).snd) := by
  simp only [isSLUEPreinvexOn_iff, isStronglyEPreinvexOn_iff]
  constructor
  · rintro ⟨hS, hh⟩
    exact ⟨hS,
      ⟨hS, fun ζ hζ δ hδ α hα lam hlam ↦ ((domLe_convexCombo_iff hlam).mp (hh hζ hδ hα hlam)).1⟩,
      ⟨hS, fun ζ hζ δ hδ α hα lam hlam ↦ ((domLe_convexCombo_iff hlam).mp (hh hζ hδ hα hlam)).2⟩⟩
  · rintro ⟨hS, ⟨_, hL⟩, ⟨_, hU⟩⟩
    exact ⟨hS, fun ζ hζ δ hδ α hα lam hlam ↦
      (domLe_convexCombo_iff hlam).mpr ⟨hL hζ hδ hα hlam, hU hζ hδ hα hlam⟩⟩

/-- Evaluating a strongly LU-`E`-preinvex function at `α • δ + E δ` (the `λ = 0` specialization)
yields `(h (α • δ + E δ)).domLe (h (E δ))` for all `δ ∈ S` and `α ∈ [0, 1]`. -/
theorem IsSLUEPreinvexOn.domLe_eval_add {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → NonemptyInterval ℝ} (hh : IsSLUEPreinvexOn E Ψ S h) {δ : V} (hδ : δ ∈ S)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (h (α • δ + E δ)).domLe (h (E δ)) := by
  have hle := hh.2 hδ hδ hα ⟨le_rfl, zero_le_one⟩
  simpa only [zero_smul, add_zero, NonemptyInterval.smulReal_zero, zero_add, sub_zero,
    NonemptyInterval.smulReal_one] using hle

/-- Preservation of the LU order under nonnegative linear combinations of intervals. -/
theorem domLe_nonneg_linear_comb {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    {I₁ I₂ I₃ I₄ : NonemptyInterval ℝ} (h₁ : I₁.domLe I₂) (h₂ : I₃.domLe I₄) :
    (I₁.smulReal ν₁ + I₃.smulReal ν₂).domLe (I₂.smulReal ν₁ + I₄.smulReal ν₂) :=
  NonemptyInterval.domLe_linear_combination hν₁ hν₂ h₁ h₂

/-- A finite nonnegative linear combination of strongly LU-`E`-preinvex functions on a strongly
`E`-invex set `S` is again strongly LU-`E`-preinvex on `S`. -/
theorem isSLUEPreinvexOn_finset_sum {ι : Type*} {E : V → V} {Ψ : V → V → V} {S : Set V}
    (s : Finset ι) {ν : ι → ℝ} (hν : ∀ j ∈ s, 0 ≤ ν j) {h : ι → V → NonemptyInterval ℝ}
    (hS : IsStronglyEInvexSet E Ψ S) (hh : ∀ j ∈ s, IsSLUEPreinvexOn E Ψ S (h j)) :
    IsSLUEPreinvexOn E Ψ S (fun x ↦ ∑ j ∈ s, (h j x).smulReal (ν j)) := by
  refine ⟨hS, fun ζ hζ δ hδ α hα lam hlam ↦ ?_⟩
  have hterm :
      (∑ j ∈ s,
        (h j (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ))).smulReal (ν j)).domLe
      (∑ j ∈ s,
        ((h j (E ζ)).smulReal lam + (h j (E δ)).smulReal (1 - lam)).smulReal (ν j)) :=
    NonemptyInterval.sum_domLe_sum s fun j hj ↦
      NonemptyInterval.smulReal_domLe_of_nonneg (hν j hj) ((hh j hj).2 hζ hδ hα hlam)
  have hrew :
      (∑ j ∈ s,
          ((h j (E ζ)).smulReal lam + (h j (E δ)).smulReal (1 - lam)).smulReal (ν j)) =
        (∑ j ∈ s, (h j (E ζ)).smulReal (ν j)).smulReal lam +
          (∑ j ∈ s, (h j (E δ)).smulReal (ν j)).smulReal (1 - lam) := by
    calc
      ∑ j ∈ s, ((h j (E ζ)).smulReal lam + (h j (E δ)).smulReal (1 - lam)).smulReal (ν j)
          = ∑ j ∈ s, (((h j (E ζ)).smulReal (ν j)).smulReal lam +
              ((h j (E δ)).smulReal (ν j)).smulReal (1 - lam)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [NonemptyInterval.smulReal_add, NonemptyInterval.smulReal_smulReal,
              NonemptyInterval.smulReal_smulReal, mul_comm (ν j) lam, mul_comm (ν j) (1 - lam),
              ← NonemptyInterval.smulReal_smulReal, ← NonemptyInterval.smulReal_smulReal]
      _ = (∑ j ∈ s, ((h j (E ζ)).smulReal (ν j)).smulReal lam) +
            (∑ j ∈ s, ((h j (E δ)).smulReal (ν j)).smulReal (1 - lam)) :=
            Finset.sum_add_distrib
      _ = (∑ j ∈ s, (h j (E ζ)).smulReal (ν j)).smulReal lam +
            (∑ j ∈ s, (h j (E δ)).smulReal (ν j)).smulReal (1 - lam) := by
            rw [← NonemptyInterval.smulReal_sum, ← NonemptyInterval.smulReal_sum]
  rwa [hrew] at hterm

/-- Specialization of `isSLUEPreinvexOn_finset_sum` to an `m`-term sum indexed by `Fin m`. -/
theorem isSLUEPreinvexOn_fin_sum {m : ℕ} {E : V → V} {Ψ : V → V → V} {S : Set V}
    {ν : Fin m → ℝ} (hν : ∀ j, 0 ≤ ν j) {h : Fin m → V → NonemptyInterval ℝ}
    (hS : IsStronglyEInvexSet E Ψ S) (hh : ∀ j, IsSLUEPreinvexOn E Ψ S (h j)) :
    IsSLUEPreinvexOn E Ψ S (fun x ↦ ∑ j : Fin m, (h j x).smulReal (ν j)) :=
  isSLUEPreinvexOn_finset_sum Finset.univ (fun j _ ↦ hν j) hS (fun j _ ↦ hh j)

end EndpointAndLinearComb

end Papers.arxiv_2602_23704
