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

public import PaperLib.Analysis.Convex.Preinvex
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Strongly $\mathcal{E}$-Invex Sets and Scalar Generalized Preinvexity

Foundational set and scalar-function definitions, reduction bridges to classical convexity and
preinvexity, image and intersection properties, and concrete real-line witnesses from Section 2
(together with the scalar specialization of strongly $\mathcal{E}$-preinvexity and
differentiable strongly $\mathcal{E}$-invexity used in Sections 3 and 4) of `arXiv:2602.23704`,
formalized in Lean under standard Lean axioms.

## Main declarations

- **Core set and scalar-function predicates (`Papers.arxiv_2602_23704`)**:
  - `IsStronglyEConvexSet`, `IsEConvexSet`, `IsStronglyEConvexOn`,
    `IsStrictStronglyEConvexOn`, `IsEConvexOn`
  - `IsEInvexSet`, `IsEPreinvexOn`, `IsStronglyEInvexSet`, `IsStronglyEPreinvexOn`,
    `IsStronglyEInvexFunOn`
  - Definitional (`_def`), simplification (`@[simp, grind =]` `_iff`), and accessor APIs
- **Reduction bridges to `Convex`, `ConvexOn`, `StrictConvexOn`, `IsInvex`, and `IsPreinvexOn`**:
  - `isStronglyEInvexSet_sub_iff_isStronglyEConvexSet`, `IsStronglyEInvexSet.isEInvexSet`,
    `isEInvexSet_sub_iff_isEConvexSet`, `IsStronglyEConvexSet.isEConvexSet`
  - `isEInvexSet_id_iff_isInvex`, `isEPreinvexOn_id_iff_isPreinvexOn`,
    `isEConvexSet_id_iff_convex`, `isEConvexOn_id_iff_convexOn`
  - `isStronglyEPreinvexOn_sub_iff_isStronglyEConvexOn`, `IsStronglyEConvexOn.isEConvexOn`,
    `IsStronglyEPreinvexOn.isEPreinvexOn`, `IsStrictStronglyEConvexOn.strictConvexOn_of_id`
- **Image containment and intersection closure**:
  - `IsStronglyEInvexSet.mapsTo`, `IsStronglyEInvexSet.image_subset`
  - `isStronglyEInvexSet_iInter`, `isStronglyEInvexSet_sInter`, `IsStronglyEInvexSet.inter`,
    `isStronglyEInvexSet_univ`, `isStronglyEInvexSet_empty`
- **Concrete witnesses on `ℝ`**:
  - `isStronglyEInvexSet_Iic_union_Ici`, `exists_isStronglyEInvexSet_not_convex_union`,
    `isStronglyEInvexSet_Ici_log_two_exp`, `isStronglyEInvexFunOn_univ_id`

## Source correspondence

Read against `main.tex` (`arXiv:2602.23704`):

- `\label{definition 2.5 p4}`: `IsStronglyEConvexSet`.
- `\label{defintion 2.6 p4}`: `IsStronglyEConvexOn`, `IsStrictStronglyEConvexOn`, `IsEConvexOn`,
  `IsStronglyEConvexOn.isEConvexOn`.
- `\label{definition 2.7 p4}`: `IsEInvexSet`.
- `\label{definition 2.8 p4}`: `IsEPreinvexOn`.
- `\label{definition 2.9 p4}`: `IsStronglyEInvexSet`,
  `isStronglyEInvexSet_sub_iff_isStronglyEConvexSet`, `IsStronglyEInvexSet.isEInvexSet`,
  `isEInvexSet_sub_iff_isEConvexSet`.
- `\label{lemma 2.1 p4}`: `IsStronglyEInvexSet.mapsTo`, `IsStronglyEInvexSet.image_subset`.
- `\label{2}`: `isStronglyEInvexSet_iInter`, `isStronglyEInvexSet_sInter`,
  `IsStronglyEInvexSet.inter`, `isStronglyEInvexSet_univ`, `isStronglyEInvexSet_empty`.
- Scalar endpoint and constraint conditions from `\label{theorem 3.1 p4}` and
  `\label{theorem 4.3 p4}`: `IsStronglyEPreinvexOn`, `IsStronglyEInvexFunOn`.
- Example domain $\mathcal{S} = [\ln(2), \infty)$ with $\mathcal{E}(\zeta) = e^{\zeta}$ and
  $\Psi(\zeta, \delta) = -1$ from Section 3 and Section 4:
  `isStronglyEInvexSet_Ici_log_two_exp`.

## Formalization Notes

- Statement note on nonemptiness: the source definitions state set nonemptiness in prose, while
  the closure
  proofs hold uniformly without it (in particular for `∅`). Following `Convex` and `IsInvex`, the
  set predicates omit nonemptiness so `isStronglyEInvexSet_empty` holds unconditionally.
- Notation note: `\label{defintion 2.6 p4}` denotes a scalar function $\mathcal{S} \to \mathbb{R}$
  by $\tilde{h}$, the same letter used for interval-valued functions in later sections; here scalar
  functions take values in `ℝ`.
- Scope note on `\label{lemma 2.1 p4}`: specializing $\alpha = 0$ and $\lambda = 0$ yields the
  forward inclusion $\mathcal{E}(\mathcal{S}) \subseteq \mathcal{S}$
  (`IsStronglyEInvexSet.image_subset`), but not surjectivity onto $\mathcal{S}$.
-/

public section

namespace Papers.arxiv_2602_23704

/-! ### Core definitions over real vector spaces -/

section CoreVectorDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A set `S` is strongly `E`-convex if `lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ) ∈ S`
for all `ζ, δ ∈ S` and `α, lam ∈ [0, 1]`. -/
def IsStronglyEConvexSet (E : V → V) (S : Set V) : Prop :=
  ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
    ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
      lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ) ∈ S

theorem isStronglyEConvexSet_def (E : V → V) (S : Set V) :
    IsStronglyEConvexSet E S =
      (∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ) ∈ S) :=
  (rfl)

@[simp, grind =]
theorem isStronglyEConvexSet_iff {E : V → V} {S : Set V} :
    IsStronglyEConvexSet E S ↔
      ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ) ∈ S :=
  Iff.rfl

/-- A set `S` is `E`-convex if `lam • E ζ + (1 - lam) • E δ ∈ S` for all `ζ, δ ∈ S` and
`lam ∈ [0, 1]`. -/
def IsEConvexSet (E : V → V) (S : Set V) : Prop :=
  ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
    lam • E ζ + (1 - lam) • E δ ∈ S

theorem isEConvexSet_def (E : V → V) (S : Set V) :
    IsEConvexSet E S =
      (∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        lam • E ζ + (1 - lam) • E δ ∈ S) :=
  (rfl)

@[simp, grind =]
theorem isEConvexSet_iff {E : V → V} {S : Set V} :
    IsEConvexSet E S ↔
      ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        lam • E ζ + (1 - lam) • E δ ∈ S :=
  Iff.rfl

/-- A function `h : V → ℝ` is strongly `E`-convex on `S` if `S` is strongly `E`-convex and
`h (lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ)) ≤ lam * h (E ζ) + (1 - lam) * h (E δ)`
for all `ζ, δ ∈ S` and `α, lam ∈ [0, 1]`. -/
def IsStronglyEConvexOn (E : V → V) (S : Set V) (h : V → ℝ) : Prop :=
  IsStronglyEConvexSet E S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        h (lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ)) ≤
          lam * h (E ζ) + (1 - lam) * h (E δ)

theorem isStronglyEConvexOn_def (E : V → V) (S : Set V) (h : V → ℝ) :
    IsStronglyEConvexOn E S h =
      (IsStronglyEConvexSet E S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            h (lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ)) ≤
              lam * h (E ζ) + (1 - lam) * h (E δ)) :=
  (rfl)

@[simp, grind =]
theorem isStronglyEConvexOn_iff {E : V → V} {S : Set V} {h : V → ℝ} :
    IsStronglyEConvexOn E S h ↔
      IsStronglyEConvexSet E S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            h (lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ)) ≤
              lam * h (E ζ) + (1 - lam) * h (E δ) :=
  Iff.rfl

/-- Extract strong `E`-convexity of the domain from strong `E`-convexity of `h` on `S`. -/
theorem IsStronglyEConvexOn.isStronglyEConvexSet {E : V → V} {S : Set V} {h : V → ℝ}
    (hh : IsStronglyEConvexOn E S h) : IsStronglyEConvexSet E S :=
  hh.1

/-- A function `h : V → ℝ` is strictly strongly `E`-convex on `S` if `S` is strongly `E`-convex
and the strong `E`-convexity inequality holds strictly whenever `α • ζ + E ζ ≠ α • δ + E δ` and
`lam ∈ (0, 1)`. -/
def IsStrictStronglyEConvexOn (E : V → V) (S : Set V) (h : V → ℝ) : Prop :=
  IsStronglyEConvexSet E S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃lam⦄, lam ∈ Set.Ioo (0 : ℝ) 1 → α • ζ + E ζ ≠ α • δ + E δ →
        h (lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ)) <
          lam * h (E ζ) + (1 - lam) * h (E δ)

theorem isStrictStronglyEConvexOn_def (E : V → V) (S : Set V) (h : V → ℝ) :
    IsStrictStronglyEConvexOn E S h =
      (IsStronglyEConvexSet E S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Ioo (0 : ℝ) 1 → α • ζ + E ζ ≠ α • δ + E δ →
            h (lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ)) <
              lam * h (E ζ) + (1 - lam) * h (E δ)) :=
  (rfl)

@[simp, grind =]
theorem isStrictStronglyEConvexOn_iff {E : V → V} {S : Set V} {h : V → ℝ} :
    IsStrictStronglyEConvexOn E S h ↔
      IsStronglyEConvexSet E S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Ioo (0 : ℝ) 1 → α • ζ + E ζ ≠ α • δ + E δ →
            h (lam • (α • ζ + E ζ) + (1 - lam) • (α • δ + E δ)) <
              lam * h (E ζ) + (1 - lam) * h (E δ) :=
  Iff.rfl

/-- Extract strong `E`-convexity of the domain from strict strong `E`-convexity of `h` on `S`. -/
theorem IsStrictStronglyEConvexOn.isStronglyEConvexSet {E : V → V} {S : Set V} {h : V → ℝ}
    (hh : IsStrictStronglyEConvexOn E S h) : IsStronglyEConvexSet E S :=
  hh.1

/-- A function `h : V → ℝ` is `E`-convex on `S` if `S` is `E`-convex and
`h (lam • E ζ + (1 - lam) • E δ) ≤ lam * h (E ζ) + (1 - lam) * h (E δ)` for all `ζ, δ ∈ S` and
`lam ∈ [0, 1]`. -/
def IsEConvexOn (E : V → V) (S : Set V) (h : V → ℝ) : Prop :=
  IsEConvexSet E S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
      h (lam • E ζ + (1 - lam) • E δ) ≤ lam * h (E ζ) + (1 - lam) * h (E δ)

theorem isEConvexOn_def (E : V → V) (S : Set V) (h : V → ℝ) :
    IsEConvexOn E S h =
      (IsEConvexSet E S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          h (lam • E ζ + (1 - lam) • E δ) ≤ lam * h (E ζ) + (1 - lam) * h (E δ)) :=
  (rfl)

@[simp, grind =]
theorem isEConvexOn_iff {E : V → V} {S : Set V} {h : V → ℝ} :
    IsEConvexOn E S h ↔
      IsEConvexSet E S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          h (lam • E ζ + (1 - lam) • E δ) ≤ lam * h (E ζ) + (1 - lam) * h (E δ) :=
  Iff.rfl

/-- Extract `E`-convexity of the domain from `E`-convexity of `h` on `S`. -/
theorem IsEConvexOn.isEConvexSet {E : V → V} {S : Set V} {h : V → ℝ}
    (hh : IsEConvexOn E S h) : IsEConvexSet E S :=
  hh.1

/-- A set `S` is `E`-invex with respect to `Ψ` if `E δ + lam • Ψ (E ζ) (E δ) ∈ S` for all
`ζ, δ ∈ S` and `lam ∈ [0, 1]`. -/
def IsEInvexSet (E : V → V) (Ψ : V → V → V) (S : Set V) : Prop :=
  ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
    E δ + lam • Ψ (E ζ) (E δ) ∈ S

theorem isEInvexSet_def (E : V → V) (Ψ : V → V → V) (S : Set V) :
    IsEInvexSet E Ψ S =
      (∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        E δ + lam • Ψ (E ζ) (E δ) ∈ S) :=
  (rfl)

@[simp, grind =]
theorem isEInvexSet_iff {E : V → V} {Ψ : V → V → V} {S : Set V} :
    IsEInvexSet E Ψ S ↔
      ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        E δ + lam • Ψ (E ζ) (E δ) ∈ S :=
  Iff.rfl

/-- A function `h : V → ℝ` is `E`-preinvex with respect to `Ψ` on `S` if `S` is `E`-invex with
respect to `Ψ` and `h (E δ + lam • Ψ (E ζ) (E δ)) ≤ lam * h (E ζ) + (1 - lam) * h (E δ)` for all
`ζ, δ ∈ S` and `lam ∈ [0, 1]`. -/
def IsEPreinvexOn (E : V → V) (Ψ : V → V → V) (S : Set V) (h : V → ℝ) : Prop :=
  IsEInvexSet E Ψ S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
      h (E δ + lam • Ψ (E ζ) (E δ)) ≤ lam * h (E ζ) + (1 - lam) * h (E δ)

theorem isEPreinvexOn_def (E : V → V) (Ψ : V → V → V) (S : Set V) (h : V → ℝ) :
    IsEPreinvexOn E Ψ S h =
      (IsEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          h (E δ + lam • Ψ (E ζ) (E δ)) ≤ lam * h (E ζ) + (1 - lam) * h (E δ)) :=
  (rfl)

@[simp, grind =]
theorem isEPreinvexOn_iff {E : V → V} {Ψ : V → V → V} {S : Set V} {h : V → ℝ} :
    IsEPreinvexOn E Ψ S h ↔
      IsEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          h (E δ + lam • Ψ (E ζ) (E δ)) ≤ lam * h (E ζ) + (1 - lam) * h (E δ) :=
  Iff.rfl

/-- Extract `E`-invexity of the domain from `E`-preinvexity of `h` on `S`. -/
theorem IsEPreinvexOn.isEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V} {h : V → ℝ}
    (hh : IsEPreinvexOn E Ψ S h) : IsEInvexSet E Ψ S :=
  hh.1

/-- A set `S` is strongly `E`-invex with respect to `Ψ` if
`α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∈ S` for all `ζ, δ ∈ S` and
`α, lam ∈ [0, 1]`. -/
def IsStronglyEInvexSet (E : V → V) (Ψ : V → V → V) (S : Set V) : Prop :=
  ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
    ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
      α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∈ S

theorem isStronglyEInvexSet_def (E : V → V) (Ψ : V → V → V) (S : Set V) :
    IsStronglyEInvexSet E Ψ S =
      (∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∈ S) :=
  (rfl)

@[simp, grind =]
theorem isStronglyEInvexSet_iff {E : V → V} {Ψ : V → V → V} {S : Set V} :
    IsStronglyEInvexSet E Ψ S ↔
      ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
          α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ) ∈ S :=
  Iff.rfl

/-- A scalar function `h : V → ℝ` is strongly `E`-preinvex with respect to `Ψ` on `S` if `S` is
strongly `E`-invex with respect to `Ψ` and
`h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ)) ≤ lam * h (E ζ) + (1 - lam) * h (E δ)`
for all `ζ, δ ∈ S` and `α, lam ∈ [0, 1]`. -/
def IsStronglyEPreinvexOn (E : V → V) (Ψ : V → V → V) (S : Set V) (h : V → ℝ) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
        h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ)) ≤
          lam * h (E ζ) + (1 - lam) * h (E δ)

theorem isStronglyEPreinvexOn_def (E : V → V) (Ψ : V → V → V) (S : Set V) (h : V → ℝ) :
    IsStronglyEPreinvexOn E Ψ S h =
      (IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ)) ≤
              lam * h (E ζ) + (1 - lam) * h (E δ)) :=
  (rfl)

@[simp, grind =]
theorem isStronglyEPreinvexOn_iff {E : V → V} {Ψ : V → V → V} {S : Set V} {h : V → ℝ} :
    IsStronglyEPreinvexOn E Ψ S h ↔
      IsStronglyEInvexSet E Ψ S ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
            h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ)) ≤
              lam * h (E ζ) + (1 - lam) * h (E δ) :=
  Iff.rfl

/-- Extract strong `E`-invexity of the domain from strong `E`-preinvexity of `h` on `S`. -/
theorem IsStronglyEPreinvexOn.isStronglyEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V}
    {h : V → ℝ} (hh : IsStronglyEPreinvexOn E Ψ S h) : IsStronglyEInvexSet E Ψ S :=
  hh.1

/-- Apply the defining inequality of a strongly `E`-preinvex function at `ζ, δ ∈ S` and
`α, lam ∈ [0, 1]`. -/
theorem IsStronglyEPreinvexOn.apply_le {E : V → V} {Ψ : V → V → V} {S : Set V} {h : V → ℝ}
    (hh : IsStronglyEPreinvexOn E Ψ S h) {ζ δ : V} (hζ : ζ ∈ S) (hδ : δ ∈ S)
    {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    h (α • δ + E δ + lam • Ψ (α • ζ + E ζ) (α • δ + E δ)) ≤
      lam * h (E ζ) + (1 - lam) * h (E δ) :=
  hh.2 hζ hδ hα hlam

end CoreVectorDefs

/-! ### Differentiable scalar strongly $\mathcal{E}$-invexity -/

section CoreInnerProductDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A real-valued function `g : H → ℝ` on a complete real inner product space is strongly
`E`-invex with respect to `Ψ` on `S` if `S` is strongly `E`-invex with respect to `Ψ`, `g` is
differentiable at `E ζ` for every `ζ ∈ S`, and
`inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient g (E δ)) ≤ g (E ζ) - g (E δ)` for all
`ζ, δ ∈ S` and `α ∈ [0, 1]`. -/
def IsStronglyEInvexFunOn (E : H → H) (Ψ : H → H → H) (S : Set H) (g : H → ℝ) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧
    (∀ ζ ∈ S, DifferentiableAt ℝ g (E ζ)) ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient g (E δ)) ≤ g (E ζ) - g (E δ)

theorem isStronglyEInvexFunOn_def (E : H → H) (Ψ : H → H → H) (S : Set H) (g : H → ℝ) :
    IsStronglyEInvexFunOn E Ψ S g =
      (IsStronglyEInvexSet E Ψ S ∧
        (∀ ζ ∈ S, DifferentiableAt ℝ g (E ζ)) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient g (E δ)) ≤ g (E ζ) - g (E δ)) :=
  (rfl)

@[simp, grind =]
theorem isStronglyEInvexFunOn_iff {E : H → H} {Ψ : H → H → H} {S : Set H} {g : H → ℝ} :
    IsStronglyEInvexFunOn E Ψ S g ↔
      IsStronglyEInvexSet E Ψ S ∧
        (∀ ζ ∈ S, DifferentiableAt ℝ g (E ζ)) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient g (E δ)) ≤ g (E ζ) - g (E δ) :=
  Iff.rfl

/-- Extract strong `E`-invexity of the domain from strong `E`-invexity of `g` on `S`. -/
theorem IsStronglyEInvexFunOn.isStronglyEInvexSet {E : H → H} {Ψ : H → H → H} {S : Set H}
    {g : H → ℝ} (hg : IsStronglyEInvexFunOn E Ψ S g) : IsStronglyEInvexSet E Ψ S :=
  hg.1

/-- Extract differentiability of `g` at `E ζ` for `ζ ∈ S` from `IsStronglyEInvexFunOn`. -/
theorem IsStronglyEInvexFunOn.differentiableAt {E : H → H} {Ψ : H → H → H} {S : Set H}
    {g : H → ℝ} (hg : IsStronglyEInvexFunOn E Ψ S g) {ζ : H} (hζ : ζ ∈ S) :
    DifferentiableAt ℝ g (E ζ) :=
  hg.2.1 ζ hζ

/-- Apply the gradient inequality of a strongly `E`-invex function at `ζ, δ ∈ S` and
`α ∈ [0, 1]`. -/
theorem IsStronglyEInvexFunOn.inner_gradient_le {E : H → H} {Ψ : H → H → H} {S : Set H}
    {g : H → ℝ} (hg : IsStronglyEInvexFunOn E Ψ S g) {ζ δ : H} (hζ : ζ ∈ S) (hδ : δ ∈ S)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient g (E δ)) ≤ g (E ζ) - g (E δ) :=
  hg.2.2 hζ hδ hα

end CoreInnerProductDefs

/-! ### Reduction bridges to classical convexity and preinvexity -/

section ReductionsAndBridges

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma add_smul_sub_eq_convexCombo (lam : ℝ) (u v : V) :
    v + lam • (u - v) = lam • u + (1 - lam) • v := by
  rw [smul_sub, sub_smul, one_smul]
  abel

/-- Strong `E`-invexity of a set with respect to `(u, v) ↦ u - v` is equivalent to strong
`E`-convexity. -/
theorem isStronglyEInvexSet_sub_iff_isStronglyEConvexSet {E : V → V} {S : Set V} :
    IsStronglyEInvexSet E (fun u v ↦ u - v) S ↔ IsStronglyEConvexSet E S := by
  simp only [isStronglyEInvexSet_iff, isStronglyEConvexSet_iff, add_smul_sub_eq_convexCombo]

/-- Every strongly `E`-invex set is `E`-invex (specializing `α = 0`). -/
theorem IsStronglyEInvexSet.isEInvexSet {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hS : IsStronglyEInvexSet E Ψ S) : IsEInvexSet E Ψ S := by
  intro ζ hζ δ hδ lam hlam
  simpa only [zero_smul, zero_add] using hS hζ hδ ⟨le_rfl, zero_le_one⟩ hlam

/-- `E`-invexity of a set with respect to `(u, v) ↦ u - v` is equivalent to `E`-convexity. -/
theorem isEInvexSet_sub_iff_isEConvexSet {E : V → V} {S : Set V} :
    IsEInvexSet E (fun u v ↦ u - v) S ↔ IsEConvexSet E S := by
  simp only [isEInvexSet_iff, isEConvexSet_iff, add_smul_sub_eq_convexCombo]

/-- Every strongly `E`-convex set is `E`-convex (specializing `α = 0`). -/
theorem IsStronglyEConvexSet.isEConvexSet {E : V → V} {S : Set V}
    (hS : IsStronglyEConvexSet E S) : IsEConvexSet E S := by
  intro ζ hζ δ hδ lam hlam
  simpa only [zero_smul, zero_add] using hS hζ hδ ⟨le_rfl, zero_le_one⟩ hlam

/-- `id`-invexity of a set with respect to `Ψ` is equivalent to `IsInvex ℝ Ψ S`. -/
theorem isEInvexSet_id_iff_isInvex {Ψ : V → V → V} {S : Set V} :
    IsEInvexSet id Ψ S ↔ IsInvex ℝ Ψ S := by
  simp only [isEInvexSet_iff, isInvex_iff, isInvexAt_iff, id_eq]
  exact ⟨fun h x hx y hy t ht0 ht1 ↦ h hy hx ⟨ht0, ht1⟩,
    fun h ζ hζ δ hδ lam hlam ↦ h hδ hζ hlam.1 hlam.2⟩

/-- `id`-preinvexity of `h` on `S` with respect to `Ψ` is equivalent to `IsPreinvexOn ℝ Ψ S h`. -/
theorem isEPreinvexOn_id_iff_isPreinvexOn {Ψ : V → V → V} {S : Set V} {h : V → ℝ} :
    IsEPreinvexOn id Ψ S h ↔ IsPreinvexOn ℝ Ψ S h := by
  rw [isEPreinvexOn_iff, isPreinvexOn_iff_Icc, isEInvexSet_id_iff_isInvex]
  refine and_congr_right fun _ ↦
    ⟨fun hf x hx y hy t ht ↦ ?_, fun hf ζ hζ δ hδ lam hlam ↦ ?_⟩
  · have hle := hf hy hx ht
    simp only [id_eq] at hle
    simpa only [smul_eq_mul, add_comm] using hle
  · have hle := hf hδ hζ hlam
    simpa only [id_eq, smul_eq_mul, add_comm] using hle

/-- `id`-convexity of a set is equivalent to `Convex ℝ S`. -/
theorem isEConvexSet_id_iff_convex {S : Set V} :
    IsEConvexSet id S ↔ Convex ℝ S := by
  rw [← isEInvexSet_sub_iff_isEConvexSet, isEInvexSet_id_iff_isInvex]
  exact isInvex_sub_iff_convex

/-- `E`-preinvexity with respect to `(u, v) ↦ u - v` is equivalent to `E`-convexity. -/
theorem isEPreinvexOn_sub_iff_isEConvexOn {E : V → V} {S : Set V} {h : V → ℝ} :
    IsEPreinvexOn E (fun u v ↦ u - v) S h ↔ IsEConvexOn E S h := by
  simp only [isEPreinvexOn_iff, isEConvexOn_iff, isEInvexSet_sub_iff_isEConvexSet,
    add_smul_sub_eq_convexCombo]

/-- `id`-convexity of `h` on `S` is equivalent to `ConvexOn ℝ S h`. -/
theorem isEConvexOn_id_iff_convexOn {S : Set V} {h : V → ℝ} :
    IsEConvexOn id S h ↔ ConvexOn ℝ S h := by
  rw [← isEPreinvexOn_sub_iff_isEConvexOn, isEPreinvexOn_id_iff_isPreinvexOn]
  exact isPreinvexOn_sub_iff_convexOn

/-- Strong `E`-preinvexity with respect to `(u, v) ↦ u - v` is equivalent to strong
`E`-convexity of `h` on `S`. -/
theorem isStronglyEPreinvexOn_sub_iff_isStronglyEConvexOn {E : V → V} {S : Set V} {h : V → ℝ} :
    IsStronglyEPreinvexOn E (fun u v ↦ u - v) S h ↔ IsStronglyEConvexOn E S h := by
  simp only [isStronglyEPreinvexOn_iff, isStronglyEConvexOn_iff,
    isStronglyEInvexSet_sub_iff_isStronglyEConvexSet, add_smul_sub_eq_convexCombo]

/-- Every strongly `E`-convex function on `S` is `E`-convex on `S` (specializing `α = 0`). -/
theorem IsStronglyEConvexOn.isEConvexOn {E : V → V} {S : Set V} {h : V → ℝ}
    (hh : IsStronglyEConvexOn E S h) : IsEConvexOn E S h :=
  ⟨hh.1.isEConvexSet, fun ζ hζ δ hδ lam hlam ↦ by
    simpa only [zero_smul, zero_add] using hh.2 hζ hδ ⟨le_rfl, zero_le_one⟩ hlam⟩

/-- Every strongly `E`-preinvex function on `S` is `E`-preinvex on `S` (specializing `α = 0`). -/
theorem IsStronglyEPreinvexOn.isEPreinvexOn {E : V → V} {Ψ : V → V → V} {S : Set V} {h : V → ℝ}
    (hh : IsStronglyEPreinvexOn E Ψ S h) : IsEPreinvexOn E Ψ S h :=
  ⟨hh.1.isEInvexSet, fun ζ hζ δ hδ lam hlam ↦ by
    simpa only [zero_smul, zero_add] using hh.2 hζ hδ ⟨le_rfl, zero_le_one⟩ hlam⟩

/-- A strictly strongly `id`-convex function on `S` is `StrictConvexOn ℝ S h`. -/
theorem IsStrictStronglyEConvexOn.strictConvexOn_of_id {S : Set V} {h : V → ℝ}
    (hh : IsStrictStronglyEConvexOn id S h) : StrictConvexOn ℝ S h := by
  refine ⟨isEConvexSet_id_iff_convex.mp hh.1.isEConvexSet, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have ha1 : a < 1 := by linarith
  have hsub : 1 - a = b := (eq_sub_of_add_eq' hab).symm
  have hineq := hh.2 hx hy ⟨le_rfl, zero_le_one⟩ ⟨ha, ha1⟩
    (by simpa only [zero_smul, zero_add, id_eq] using hne)
  simpa only [zero_smul, zero_add, id_eq, hsub, smul_eq_mul] using hineq

end ReductionsAndBridges

/-! ### Image containment and intersection closure for strongly $\mathcal{E}$-invex sets -/

section GeometryAndClosure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every strongly `E`-invex set `S` is mapped into itself by `E`. -/
theorem IsStronglyEInvexSet.mapsTo {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hS : IsStronglyEInvexSet E Ψ S) : Set.MapsTo E S S := by
  intro δ hδ
  simpa only [zero_smul, zero_add, add_zero] using
    hS hδ hδ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩

/-- The image of a strongly `E`-invex set `S` under `E` is contained in `S`. -/
theorem IsStronglyEInvexSet.image_subset {E : V → V} {Ψ : V → V → V} {S : Set V}
    (hS : IsStronglyEInvexSet E Ψ S) : E '' S ⊆ S :=
  hS.mapsTo.image_subset

/-- Any indexed intersection of strongly `E`-invex sets with respect to `Ψ` is strongly `E`-invex
with respect to `Ψ`. -/
theorem isStronglyEInvexSet_iInter {E : V → V} {Ψ : V → V → V} {ι : Sort*} {S : ι → Set V}
    (h : ∀ i, IsStronglyEInvexSet E Ψ (S i)) : IsStronglyEInvexSet E Ψ (⋂ i, S i) := by
  intro ζ hζ δ hδ α hα lam hlam
  rw [Set.mem_iInter] at hζ hδ ⊢
  intro i
  exact h i (hζ i) (hδ i) hα hlam

/-- Any intersection of a family of strongly `E`-invex sets with respect to `Ψ` is strongly
`E`-invex with respect to `Ψ`. -/
theorem isStronglyEInvexSet_sInter {E : V → V} {Ψ : V → V → V} {𝒞 : Set (Set V)}
    (h : ∀ S ∈ 𝒞, IsStronglyEInvexSet E Ψ S) : IsStronglyEInvexSet E Ψ (⋂₀ 𝒞) := by
  intro ζ hζ δ hδ α hα lam hlam S hS
  exact h S hS (hζ S hS) (hδ S hS) hα hlam

/-- The binary intersection of two strongly `E`-invex sets with respect to `Ψ` is strongly
`E`-invex with respect to `Ψ`. -/
theorem IsStronglyEInvexSet.inter {E : V → V} {Ψ : V → V → V} {S T : Set V}
    (hS : IsStronglyEInvexSet E Ψ S) (hT : IsStronglyEInvexSet E Ψ T) :
    IsStronglyEInvexSet E Ψ (S ∩ T) :=
  fun _ hζ _ hδ _ hα _ hlam ↦ ⟨hS hζ.1 hδ.1 hα hlam, hT hζ.2 hδ.2 hα hlam⟩

/-- The universal set is strongly `E`-invex for any `E` and `Ψ`. -/
theorem isStronglyEInvexSet_univ {E : V → V} {Ψ : V → V → V} :
    IsStronglyEInvexSet E Ψ (Set.univ : Set V) :=
  fun _ _ _ _ _ _ _ _ ↦ trivial

/-- The empty set is strongly `E`-invex for any `E` and `Ψ`. -/
theorem isStronglyEInvexSet_empty {E : V → V} {Ψ : V → V → V} :
    IsStronglyEInvexSet E Ψ (∅ : Set V) :=
  fun _ hζ ↦ hζ.elim

end GeometryAndClosure

/-! ### Concrete witnesses on the real line -/

section Witnesses

/-- The disconnected set `(-∞, -1] ∪ [1, ∞)` is strongly `E`-invex with respect to the step
map `E x = if 0 ≤ x then 1 else -1` and the nonzero bifunction `Ψ _ v = if 0 ≤ v then 1 else -1`. -/
theorem isStronglyEInvexSet_Iic_union_Ici :
    IsStronglyEInvexSet (fun x : ℝ ↦ if 0 ≤ x then 1 else -1)
      (fun _ v : ℝ ↦ if 0 ≤ v then 1 else -1) (Set.Iic (-1 : ℝ) ∪ Set.Ici 1) := by
  intro ζ _ δ hδ α ⟨hα0, _⟩ lam ⟨hlam0, _⟩
  simp only [smul_eq_mul]
  rcases hδ with hδ | hδ
  · have hδ0 : ¬ (0 ≤ δ) := by linarith [show δ ≤ -1 from hδ]
    have hbase : α * δ + (if 0 ≤ δ then (1 : ℝ) else -1) ≤ -1 := by
      simp only [hδ0, ↓reduceIte]
      nlinarith [show δ ≤ -1 from hδ]
    have hbase0 : ¬ (0 ≤ α * δ + (if 0 ≤ δ then (1 : ℝ) else -1)) := by linarith
    simp only [hbase0, ↓reduceIte]
    left
    change α * δ + (if 0 ≤ δ then (1 : ℝ) else -1) + lam * (-1) ≤ -1
    linarith
  · have hδ0 : 0 ≤ δ := by linarith [show (1 : ℝ) ≤ δ from hδ]
    have hbase : 1 ≤ α * δ + (if 0 ≤ δ then (1 : ℝ) else -1) := by
      simp only [hδ0, ↓reduceIte]
      nlinarith [show (1 : ℝ) ≤ δ from hδ]
    have hbase0 : 0 ≤ α * δ + (if 0 ≤ δ then (1 : ℝ) else -1) := by linarith
    simp only [hbase0, ↓reduceIte]
    right
    change (1 : ℝ) ≤ α * δ + (if 0 ≤ δ then (1 : ℝ) else -1) + lam * 1
    linarith

/-- Non-vacuity of strong `E`-invexity beyond convexity: there exist `E`, nonzero `Ψ`, and a
disconnected non-convex set `S ⊆ ℝ` that is strongly `E`-invex with respect to `Ψ`. -/
theorem exists_isStronglyEInvexSet_not_convex_union :
    ∃ (E : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (S : Set ℝ),
      IsStronglyEInvexSet E Ψ S ∧ ¬ Convex ℝ S := by
  refine ⟨fun x ↦ if 0 ≤ x then 1 else -1, fun _ v ↦ if 0 ≤ v then 1 else -1,
    Set.Iic (-1 : ℝ) ∪ Set.Ici 1, isStronglyEInvexSet_Iic_union_Ici, ?_⟩
  intro hconv
  have hmem : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ Set.Iic (-1 : ℝ) ∪ Set.Ici 1 :=
    hconv (Or.inl le_rfl) (Or.inr le_rfl) (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [hzero] at hmem
  rcases hmem with hle | hge
  · exact absurd (show (0 : ℝ) ≤ -1 from hle) (by norm_num)
  · exact absurd (show (1 : ℝ) ≤ 0 from hge) (by norm_num)

/-- The interval `[Real.log 2, ∞)` is strongly `E`-invex with respect to `E = Real.exp` and
the constant bifunction `Ψ _ _ = -1`. -/
theorem isStronglyEInvexSet_Ici_log_two_exp :
    IsStronglyEInvexSet Real.exp (fun _ _ ↦ (-1 : ℝ)) (Set.Ici (Real.log 2)) := by
  intro ζ _ δ hδ α ⟨hα0, _⟩ lam ⟨_, hlam1⟩
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ_nonneg : 0 ≤ δ := hlog_pos.le.trans hδ
  have hexp_ge : 2 ≤ Real.exp δ := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hδ
  have hlog_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hmul : 0 ≤ α * δ := mul_nonneg hα0 hδ_nonneg
  change Real.log 2 ≤ α * δ + Real.exp δ + lam * (-1)
  linarith

/-- Non-vacuity of `IsStronglyEInvexFunOn` for a non-constant differentiable function:
`g x = x` is strongly `id`-invex on `Set.univ ⊆ ℝ` with respect to
`Ψ u v = if v ≤ u then 0 else u - v`. -/
theorem isStronglyEInvexFunOn_univ_id :
    IsStronglyEInvexFunOn (id : ℝ → ℝ) (fun u v : ℝ ↦ if v ≤ u then 0 else u - v)
      Set.univ (fun x : ℝ ↦ x) := by
  refine ⟨isStronglyEInvexSet_univ, fun ζ _ ↦ differentiableAt_id, ?_⟩
  intro ζ _ δ _ α ⟨hα0, _⟩
  have hgrad : gradient (fun x : ℝ ↦ x) (id δ) = 1 := by
    simpa only [id_eq, starRingEnd_apply, star_one] using (hasDerivAt_id' δ).hasGradientAt.gradient
  simp only [hgrad, RCLike.inner_apply, starRingEnd_apply, star_trivial, one_mul]
  by_cases hle : α • δ + id δ ≤ α • ζ + id ζ
  · simp only [hle, ↓reduceIte]
    simp only [smul_eq_mul, id_eq] at hle ⊢
    nlinarith
  · simp only [hle, ↓reduceIte]
    simp only [smul_eq_mul, id_eq] at hle ⊢
    nlinarith

end Witnesses

end Papers.arxiv_2602_23704
