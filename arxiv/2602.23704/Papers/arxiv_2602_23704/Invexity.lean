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

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Strongly LU-$\mathcal{E}$-Invex and Weakly S$\mathcal{E}$I Functions

Formalization of the gH-gradient inner product lemma, weakly strongly $\mathcal{E}$-invex and
strongly LU-$\mathcal{E}$-invex interval-valued functions, sharp dimensional/ordering repairs and
counterexamples, and separating examples from Section 3.2 of `arXiv:2602.23704`, verified under
standard Lean axioms.

## Main declarations

- **Core differentiable invexity predicates (`Papers.arxiv_2602_23704`)**:
  - `IsWeaklySEInvexOn`, `IsWeaklyEInvexOn`, `IsSLUEInvexOn`, `IsLUEInvexOn` (`_def`,
    `@[simp, grind =]` `_iff`, accessors, `isWeaklySEInvexOn_iff_endpoints`,
    `IsWeaklySEInvexOn.isWeaklyEInvexOn`, `IsSLUEInvexOn.isLUEInvexOn`,
    `IsStronglyEInvexFunOn.isSLUEInvexOn_pure`)
- **gH-gradient inner product and weak-to-SLUEI bridge**:
  - `lemma3_2_counterexample`, `lemma3_2_uniform_order`, `lemma3_2_fin_one`
  - `IsWeaklySEInvexOn.isSLUEInvexOn_of_uniform_order`, `IsWeaklySEInvexOn.isSLUEInvexOn_fin_one`,
    `theorem3_9_counterexample`
- **Examples 3.5 and 3.6**:
  - `ex3_5Obj`, `ex3_5Obj_def`, `ex3_5Obj_fst_of_pos`, `ex3_5Obj_snd_of_pos`
  - `example3_5_psi_neg_one_counterexample`, `example3_5_repaired_isWeaklySEInvexOn`,
    `example3_5_repaired_isSLUEInvexOn`
  - `example3_6_abs_not_isSLUEInvexOn`, `example3_6_repaired_isSLUEInvexOn_not_isWeaklySEInvexOn`

## Source correspondence

Read against `main.tex` (`arXiv:2602.23704`, lines 1134–1385):

- `\label{lemma 3.2 p4}`: `lemma3_2_counterexample`, `lemma3_2_uniform_order`, `lemma3_2_fin_one`.
- `\label{definition 3.6 p4}`: `IsWeaklySEInvexOn`, `IsWeaklyEInvexOn`,
  `isWeaklySEInvexOn_iff_endpoints`, `IsWeaklySEInvexOn.isWeaklyEInvexOn`.
- `\label{definition 3.7 p4}`: `IsSLUEInvexOn`, `IsLUEInvexOn`, `IsSLUEInvexOn.isLUEInvexOn`,
  `IsStronglyEInvexFunOn.isSLUEInvexOn_pure`.
- `\label{theorem 3.9 p4}`: `theorem3_9_counterexample`,
  `IsWeaklySEInvexOn.isSLUEInvexOn_of_uniform_order`, `IsWeaklySEInvexOn.isSLUEInvexOn_fin_one`.
- Example 3.5 (`main.tex` L1346–1355): `ex3_5Obj`, `example3_5_psi_neg_one_counterexample`,
  `example3_5_repaired_isWeaklySEInvexOn`, `example3_5_repaired_isSLUEInvexOn`.
- `\label{example3.6}`: `example3_6_abs_not_isSLUEInvexOn`,
  `example3_6_repaired_isSLUEInvexOn_not_isWeaklySEInvexOn`.

## Formalization Notes

- `\label{lemma 3.2 p4}` and `\label{theorem 3.9 p4}`: in dimension `n ≥ 2`, opposite
  coordinatewise orderings of `∇h^L` and `∇h^U` refute unconditional endpoint collapse of
  `ghInner ν (ghGradEuclidean h ζ)` (`lemma3_2_counterexample`) and the implication from weakly
  `SℰI` to `SLUℰI` (`theorem3_9_counterexample`); both hold for `n = 1` or under uniform
  coordinatewise gradient ordering (`lemma3_2_fin_one`, `lemma3_2_uniform_order`,
  `IsWeaklySEInvexOn.isSLUEInvexOn_fin_one`, `IsWeaklySEInvexOn.isSLUEInvexOn_of_uniform_order`).
- Example 3.5 (`main.tex` L1346–1355): constant `Ψ = -1` on `[ln 2, ∞)` fails weakly `SℰI` and
  `SLUℰI` at `ζ = ln 2, δ = ln 4` (`example3_5_psi_neg_one_counterexample`); replacing `Ψ` by
  `Ψ u v = min 0 (u - v)` repairs both (`example3_5_repaired_isWeaklySEInvexOn`,
  `example3_5_repaired_isSLUEInvexOn`).
- `\label{example3.6}`: `h ζ = [-|ζ|, |ζ|]` with `E ζ = -1` fails `SLUℰI` and weakly `SℰI` at
  `ζ = δ = 0, α = 0` (`example3_6_abs_not_isSLUEInvexOn`); a smooth polynomial separation witness
  is given in `example3_6_repaired_isSLUEInvexOn_not_isWeaklySEInvexOn`.
-/

public section

namespace Papers.arxiv_2602_23704

open scoped NonemptyInterval

/-! ### Core differentiable invexity predicates -/

section CoreInvexDefs

variable {n : ℕ}
variable {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {S : Set (EuclideanSpace ℝ (Fin n))}
variable {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}

/-- An interval-valued function `h` is weakly strongly `E`-invex with respect to `Ψ` on `S` if
`S` is strongly `E`-invex, `h` is weakly differentiable at `E ζ` (`ζ ∈ S`), and both endpoints
satisfy the strongly `E`-invex gradient inequality. -/
def IsWeaklySEInvexOn (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧ (∀ ζ ∈ S, NonemptyInterval.IsWeaklyDifferentiableAt h (E ζ)) ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient (fun x ↦ (h x).fst) (E δ)) ≤
        (h (E ζ)).fst - (h (E δ)).fst ∧
      inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient (fun x ↦ (h x).snd) (E δ)) ≤
        (h (E ζ)).snd - (h (E δ)).snd

theorem isWeaklySEInvexOn_def (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) :
    IsWeaklySEInvexOn E Ψ S h =
      (IsStronglyEInvexSet E Ψ S ∧ (∀ ζ ∈ S, NonemptyInterval.IsWeaklyDifferentiableAt h (E ζ)) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient (fun x ↦ (h x).fst) (E δ)) ≤
            (h (E ζ)).fst - (h (E δ)).fst ∧
          inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient (fun x ↦ (h x).snd) (E δ)) ≤
            (h (E ζ)).snd - (h (E δ)).snd) := (rfl)

@[simp, grind =]
theorem isWeaklySEInvexOn_iff :
    IsWeaklySEInvexOn E Ψ S h ↔
      IsStronglyEInvexSet E Ψ S ∧ (∀ ζ ∈ S, NonemptyInterval.IsWeaklyDifferentiableAt h (E ζ)) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient (fun x ↦ (h x).fst) (E δ)) ≤
            (h (E ζ)).fst - (h (E δ)).fst ∧
          inner ℝ (Ψ (α • ζ + E ζ) (α • δ + E δ)) (gradient (fun x ↦ (h x).snd) (E δ)) ≤
            (h (E ζ)).snd - (h (E δ)).snd := Iff.rfl

/-- Extract strong `E`-invexity of `S` from `IsWeaklySEInvexOn`. -/
theorem IsWeaklySEInvexOn.isStronglyEInvexSet (hh : IsWeaklySEInvexOn E Ψ S h) :
    IsStronglyEInvexSet E Ψ S := hh.1

/-- Extract weak differentiability of `h` at `E ζ` for `ζ ∈ S` from `IsWeaklySEInvexOn`. -/
theorem IsWeaklySEInvexOn.isWeaklyDifferentiableAt (hh : IsWeaklySEInvexOn E Ψ S h)
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ S) :
    NonemptyInterval.IsWeaklyDifferentiableAt h (E ζ) := hh.2.1 ζ hζ

/-- Endpoint characterization: `h` is weakly strongly `E`-invex on `S` iff both endpoints are
strongly `E`-invex on `S`. -/
theorem isWeaklySEInvexOn_iff_endpoints :
    IsWeaklySEInvexOn E Ψ S h ↔
      IsStronglyEInvexFunOn E Ψ S (fun x ↦ (h x).fst) ∧
        IsStronglyEInvexFunOn E Ψ S (fun x ↦ (h x).snd) := by
  simp only [isWeaklySEInvexOn_iff, isStronglyEInvexFunOn_iff,
    NonemptyInterval.isWeaklyDifferentiableAt_iff]
  constructor
  · rintro ⟨hS, hw, hineq⟩
    exact ⟨⟨hS, fun ζ hζ ↦ (hw ζ hζ).1, fun ζ hζ δ hδ α hα ↦ (hineq hζ hδ hα).1⟩,
      ⟨hS, fun ζ hζ ↦ (hw ζ hζ).2, fun ζ hζ δ hδ α hα ↦ (hineq hζ hδ hα).2⟩⟩
  · rintro ⟨⟨hS, hdL, hiL⟩, ⟨_, hdU, hiU⟩⟩
    exact ⟨hS, fun ζ hζ ↦ ⟨hdL ζ hζ, hdU ζ hζ⟩,
      fun ζ hζ δ hδ α hα ↦ ⟨hiL hζ hδ hα, hiU hζ hδ hα⟩⟩

/-- The `α = 0` specialization of weakly strong `E`-invexity (weakly `E`-invexity). -/
def IsWeaklyEInvexOn (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) : Prop :=
  IsEInvexSet E Ψ S ∧ (∀ ζ ∈ S, NonemptyInterval.IsWeaklyDifferentiableAt h (E ζ)) ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S →
      inner ℝ (Ψ (E ζ) (E δ)) (gradient (fun x ↦ (h x).fst) (E δ)) ≤
        (h (E ζ)).fst - (h (E δ)).fst ∧
      inner ℝ (Ψ (E ζ) (E δ)) (gradient (fun x ↦ (h x).snd) (E δ)) ≤
        (h (E ζ)).snd - (h (E δ)).snd

theorem isWeaklyEInvexOn_def (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) :
    IsWeaklyEInvexOn E Ψ S h =
      (IsEInvexSet E Ψ S ∧ (∀ ζ ∈ S, NonemptyInterval.IsWeaklyDifferentiableAt h (E ζ)) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S →
          inner ℝ (Ψ (E ζ) (E δ)) (gradient (fun x ↦ (h x).fst) (E δ)) ≤
            (h (E ζ)).fst - (h (E δ)).fst ∧
          inner ℝ (Ψ (E ζ) (E δ)) (gradient (fun x ↦ (h x).snd) (E δ)) ≤
            (h (E ζ)).snd - (h (E δ)).snd) := (rfl)

@[simp, grind =]
theorem isWeaklyEInvexOn_iff :
    IsWeaklyEInvexOn E Ψ S h ↔
      IsEInvexSet E Ψ S ∧ (∀ ζ ∈ S, NonemptyInterval.IsWeaklyDifferentiableAt h (E ζ)) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S →
          inner ℝ (Ψ (E ζ) (E δ)) (gradient (fun x ↦ (h x).fst) (E δ)) ≤
            (h (E ζ)).fst - (h (E δ)).fst ∧
          inner ℝ (Ψ (E ζ) (E δ)) (gradient (fun x ↦ (h x).snd) (E δ)) ≤
            (h (E ζ)).snd - (h (E δ)).snd := Iff.rfl

/-- Every weakly strongly `E`-invex function is weakly `E`-invex (specializing `α = 0`). -/
theorem IsWeaklySEInvexOn.isWeaklyEInvexOn (hh : IsWeaklySEInvexOn E Ψ S h) :
    IsWeaklyEInvexOn E Ψ S h := by
  refine ⟨hh.1.isEInvexSet, hh.2.1, fun ζ hζ δ hδ ↦ ?_⟩
  simpa only [zero_smul, zero_add] using hh.2.2 hζ hδ ⟨le_rfl, zero_le_one⟩

/-- An interval-valued function `h` is strongly LU-`E`-invex (`SLUℰI`) with respect to `Ψ` on `S`
if `S` is strongly `E`-invex, all partial gH-derivatives exist at `E ζ` (`ζ ∈ S`), and
`(ghInner (Ψ (α • ζ + E ζ) (α • δ + E δ)) (ghGradEuclidean h (E δ))).domLe ((h (E ζ)).ghSub
(h (E δ)))` holds for all `ζ, δ ∈ S` and `α ∈ [0, 1]`. -/
def IsSLUEInvexOn (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) : Prop :=
  IsStronglyEInvexSet E Ψ S ∧
    (∀ ζ ∈ S, ∀ i : Fin n,
      ∃ d, NonemptyInterval.HasGHPartialDerivAt (fun x ↦ h (WithLp.toLp 2 x)) d
        (WithLp.ofLp (E ζ)) i) ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      (NonemptyInterval.ghInner (Ψ (α • ζ + E ζ) (α • δ + E δ))
        (NonemptyInterval.ghGradEuclidean h (E δ))).domLe ((h (E ζ)).ghSub (h (E δ)))

theorem isSLUEInvexOn_def (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) :
    IsSLUEInvexOn E Ψ S h =
      (IsStronglyEInvexSet E Ψ S ∧
        (∀ ζ ∈ S, ∀ i : Fin n,
          ∃ d, NonemptyInterval.HasGHPartialDerivAt (fun x ↦ h (WithLp.toLp 2 x)) d
            (WithLp.ofLp (E ζ)) i) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          (NonemptyInterval.ghInner (Ψ (α • ζ + E ζ) (α • δ + E δ))
            (NonemptyInterval.ghGradEuclidean h (E δ))).domLe ((h (E ζ)).ghSub (h (E δ)))) := (rfl)

@[simp, grind =]
theorem isSLUEInvexOn_iff :
    IsSLUEInvexOn E Ψ S h ↔
      IsStronglyEInvexSet E Ψ S ∧
        (∀ ζ ∈ S, ∀ i : Fin n,
          ∃ d, NonemptyInterval.HasGHPartialDerivAt (fun x ↦ h (WithLp.toLp 2 x)) d
            (WithLp.ofLp (E ζ)) i) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S → ∀ ⦃α⦄, α ∈ Set.Icc (0 : ℝ) 1 →
          (NonemptyInterval.ghInner (Ψ (α • ζ + E ζ) (α • δ + E δ))
            (NonemptyInterval.ghGradEuclidean h (E δ))).domLe ((h (E ζ)).ghSub (h (E δ))) := Iff.rfl

/-- Extract strong `E`-invexity of `S` from `IsSLUEInvexOn`. -/
theorem IsSLUEInvexOn.isStronglyEInvexSet (hh : IsSLUEInvexOn E Ψ S h) :
    IsStronglyEInvexSet E Ψ S := hh.1

/-- Extract partial gH-differentiability of `h` at `E ζ` for `ζ ∈ S` from `IsSLUEInvexOn`. -/
theorem IsSLUEInvexOn.ghPartialDifferentiableAt (hh : IsSLUEInvexOn E Ψ S h)
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ S) (i : Fin n) :
    ∃ d, NonemptyInterval.HasGHPartialDerivAt (fun x ↦ h (WithLp.toLp 2 x)) d
      (WithLp.ofLp (E ζ)) i := hh.2.1 ζ hζ i

/-- Apply the defining LU gH-inner product inequality of a strongly LU-`E`-invex function. -/
theorem IsSLUEInvexOn.apply_le (hh : IsSLUEInvexOn E Ψ S h)
    {ζ δ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ S) (hδ : δ ∈ S)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (NonemptyInterval.ghInner (Ψ (α • ζ + E ζ) (α • δ + E δ))
      (NonemptyInterval.ghGradEuclidean h (E δ))).domLe ((h (E ζ)).ghSub (h (E δ))) :=
  hh.2.2 hζ hδ hα

/-- The `α = 0` specialization of strongly LU-`E`-invexity (LU-`E`-invexity). -/
def IsLUEInvexOn (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) : Prop :=
  IsEInvexSet E Ψ S ∧
    (∀ ζ ∈ S, ∀ i : Fin n,
      ∃ d, NonemptyInterval.HasGHPartialDerivAt (fun x ↦ h (WithLp.toLp 2 x)) d
        (WithLp.ofLp (E ζ)) i) ∧
    ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S →
      (NonemptyInterval.ghInner (Ψ (E ζ) (E δ))
        (NonemptyInterval.ghGradEuclidean h (E δ))).domLe ((h (E ζ)).ghSub (h (E δ)))

theorem isLUEInvexOn_def (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) :
    IsLUEInvexOn E Ψ S h =
      (IsEInvexSet E Ψ S ∧
        (∀ ζ ∈ S, ∀ i : Fin n,
          ∃ d, NonemptyInterval.HasGHPartialDerivAt (fun x ↦ h (WithLp.toLp 2 x)) d
            (WithLp.ofLp (E ζ)) i) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S →
          (NonemptyInterval.ghInner (Ψ (E ζ) (E δ))
            (NonemptyInterval.ghGradEuclidean h (E δ))).domLe ((h (E ζ)).ghSub (h (E δ)))) := (rfl)

@[simp, grind =]
theorem isLUEInvexOn_iff :
    IsLUEInvexOn E Ψ S h ↔
      IsEInvexSet E Ψ S ∧
        (∀ ζ ∈ S, ∀ i : Fin n,
          ∃ d, NonemptyInterval.HasGHPartialDerivAt (fun x ↦ h (WithLp.toLp 2 x)) d
            (WithLp.ofLp (E ζ)) i) ∧
        ∀ ⦃ζ⦄, ζ ∈ S → ∀ ⦃δ⦄, δ ∈ S →
          (NonemptyInterval.ghInner (Ψ (E ζ) (E δ))
            (NonemptyInterval.ghGradEuclidean h (E δ))).domLe ((h (E ζ)).ghSub (h (E δ))) := Iff.rfl

/-- Every strongly LU-`E`-invex function is LU-`E`-invex (specializing `α = 0`). -/
theorem IsSLUEInvexOn.isLUEInvexOn (hh : IsSLUEInvexOn E Ψ S h) : IsLUEInvexOn E Ψ S h := by
  refine ⟨hh.1.isEInvexSet, hh.2.1, fun ζ hζ δ hδ ↦ ?_⟩
  simpa only [zero_smul, zero_add] using hh.2.2 hζ hδ ⟨le_rfl, zero_le_one⟩

/-- A degenerate (singleton-valued) strongly `E`-invex real function `x ↦ pure (g x)` is
strongly LU-`E`-invex. -/
theorem IsStronglyEInvexFunOn.isSLUEInvexOn_pure {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsStronglyEInvexFunOn E Ψ S g) :
    IsSLUEInvexOn E Ψ S (fun x ↦ NonemptyInterval.pure (g x)) := by
  refine ⟨hg.isStronglyEInvexSet, fun ζ hζ i ↦ ?_, fun ζ hζ δ hδ α hα ↦ ?_⟩
  · have hw : NonemptyInterval.IsWeaklyDifferentiableAt (fun x ↦ NonemptyInterval.pure (g x))
        (E ζ) :=
      NonemptyInterval.isWeaklyDifferentiableAt_iff.mpr
        ⟨hg.differentiableAt hζ, hg.differentiableAt hζ⟩
    exact ⟨_, hw.hasGHPartialDerivAt i⟩
  · have hw : NonemptyInterval.IsWeaklyDifferentiableAt (fun x ↦ NonemptyInterval.pure (g x))
        (E δ) :=
      NonemptyInterval.isWeaklyDifferentiableAt_iff.mpr
        ⟨hg.differentiableAt hδ, hg.differentiableAt hδ⟩
    rw [NonemptyInterval.ghInner_ghGradEuclidean_of_gradient_eq hw rfl,
      NonemptyInterval.pure_ghSub_pure, NonemptyInterval.pure_domLe_pure]
    exact hg.inner_gradient_le hζ hδ hα

end CoreInvexDefs

/-! ### gH-inner product collapse, counterexamples, and weak-to-SLUEI repairs -/

section Lemma32AndTheorem39

private lemma fin1_inner (a b : ℝ) :
    inner ℝ (!₂[a] : EuclideanSpace ℝ (Fin 1)) (!₂[b]) = a * b := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

private lemma fin2_inner (a₁ a₂ b₁ b₂ : ℝ) :
    inner ℝ (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) (!₂[b₁, b₂]) = a₁ * b₁ + a₂ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

/-- Two-dimensional counterexample refuting the unconditional endpoint collapse of
`ghInner ν (ghGradEuclidean h ζ)`. -/
theorem lemma3_2_counterexample :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ) (ζ ν : EuclideanSpace ℝ (Fin 2)),
      NonemptyInterval.IsWeaklyDifferentiableAt h ζ ∧
      NonemptyInterval.ghInner ν (NonemptyInterval.ghGradEuclidean h ζ) ≠
        ⟨(min (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
            (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ)),
          max (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
            (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ))), min_le_max⟩ :=
  ⟨_, _, _, NonemptyInterval.exists_ghInner_ghGradEuclidean_ne_endpoints.1,
    NonemptyInterval.exists_ghInner_ghGradEuclidean_ne_endpoints.2.2⟩

/-- Sharp `n`-dimensional endpoint formula for `ghInner ν (ghGradEuclidean h ζ)` when the
classical gradients of `h^L` and `h^U` at `ζ` are uniformly ordered coordinatewise. -/
theorem lemma3_2_uniform_order {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {ζ : EuclideanSpace ℝ (Fin n)} (hw : NonemptyInterval.IsWeaklyDifferentiableAt h ζ)
    (ν : EuclideanSpace ℝ (Fin n))
    (hord : (∀ i, gradient (fun x ↦ (h x).fst) ζ i ≤ gradient (fun x ↦ (h x).snd) ζ i) ∨
      (∀ i, gradient (fun x ↦ (h x).snd) ζ i ≤ gradient (fun x ↦ (h x).fst) ζ i)) :
    NonemptyInterval.ghInner ν (NonemptyInterval.ghGradEuclidean h ζ) =
      ⟨(min (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
          (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ)),
        max (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
          (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ))), min_le_max⟩ :=
  NonemptyInterval.ghInner_ghGradEuclidean_of_uniform_order hw ν hord

/-- Unconditional endpoint formula for `ghInner ν (ghGradEuclidean h ζ)` in dimension `n = 1`. -/
theorem lemma3_2_fin_one {h : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ}
    {ζ : EuclideanSpace ℝ (Fin 1)} (hw : NonemptyInterval.IsWeaklyDifferentiableAt h ζ)
    (ν : EuclideanSpace ℝ (Fin 1)) :
    NonemptyInterval.ghInner ν (NonemptyInterval.ghGradEuclidean h ζ) =
      ⟨(min (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
          (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ)),
        max (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
          (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ))), min_le_max⟩ :=
  NonemptyInterval.ghInner_ghGradEuclidean_fin_one hw ν

private lemma domLe_of_weak_endpoints {a b u v : ℝ} (ha : u ≤ a) (hb : v ≤ b) :
    (⟨(min u v, max u v), min_le_max⟩ : NonemptyInterval ℝ).domLe
      ⟨(min a b, max a b), min_le_max⟩ := by
  rw [NonemptyInterval.domLe_iff]; exact ⟨min_le_min ha hb, max_le_max ha hb⟩

/-- Sharp `n`-dimensional theorem: if `h` is weakly strongly `E`-invex on `S` and its endpoint
gradients are uniformly ordered coordinatewise at every `E δ` (`δ ∈ S`), then `h` is strongly
LU-`E`-invex on `S`. -/
theorem IsWeaklySEInvexOn.isSLUEInvexOn_of_uniform_order {n : ℕ}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hh : IsWeaklySEInvexOn E Ψ S h)
    (hord : ∀ δ ∈ S,
      (∀ i, gradient (fun x ↦ (h x).fst) (E δ) i ≤ gradient (fun x ↦ (h x).snd) (E δ) i) ∨
      (∀ i, gradient (fun x ↦ (h x).snd) (E δ) i ≤ gradient (fun x ↦ (h x).fst) (E δ) i)) :
    IsSLUEInvexOn E Ψ S h := by
  refine ⟨hh.1, fun ζ hζ i ↦ ⟨_, (hh.2.1 ζ hζ).hasGHPartialDerivAt i⟩, fun ζ hζ δ hδ α hα ↦ ?_⟩
  rw [lemma3_2_uniform_order (hh.2.1 δ hδ) _ (hord δ hδ), NonemptyInterval.ghSub_def]
  exact domLe_of_weak_endpoints (hh.2.2 hζ hδ hα).1 (hh.2.2 hζ hδ hα).2

/-- Unconditional one-dimensional theorem: every weakly strongly `E`-invex function in dimension
`n = 1` is strongly LU-`E`-invex. -/
theorem IsWeaklySEInvexOn.isSLUEInvexOn_fin_one
    {E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {S : Set (EuclideanSpace ℝ (Fin 1))} {h : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ}
    (hh : IsWeaklySEInvexOn E Ψ S h) : IsSLUEInvexOn E Ψ S h := by
  refine hh.isSLUEInvexOn_of_uniform_order fun δ _ ↦ ?_
  rcases le_total (gradient (fun x ↦ (h x).fst) (E δ) 0)
      (gradient (fun x ↦ (h x).snd) (E δ) 0) with hle | hle
  · exact Or.inl fun i ↦ by fin_cases i; exact hle
  · exact Or.inr fun i ↦ by fin_cases i; exact hle

/-- Two-dimensional counterexample refuting the unconditional implication from weakly strong
`E`-invexity to strong LU-`E`-invexity: with `E = 0`, `Ψ _ _ = !₂[1, 1]`, and
`h x = [x₀ - 2x₁, x₀ - 2x₁ + (3/2)(x₀ - x₁ - 1)^2]` on `ℝ^2`, `h` is weakly `SℰI` everywhere
yet `ghInner !₂[1, 1] (ghGradEuclidean h 0) = [-4, 2] ⋠ [0, 0]`, so `h` is not `SLUℰI`. -/
theorem theorem3_9_counterexample :
    let E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ !₂[1, 1]
    let h : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun x ↦
      ⟨(x 0 - 2 * x 1, x 0 - 2 * x 1 + (3 / 2) * (x 0 - x 1 - 1) ^ 2), by nlinarith⟩
    IsWeaklySEInvexOn E Ψ Set.univ h ∧ ¬ IsSLUEInvexOn E Ψ Set.univ h := by
  intro E Ψ h
  let gL : EuclideanSpace ℝ (Fin 2) := !₂[1, -2]
  let gU : EuclideanSpace ℝ (Fin 2) := !₂[-2, 1]
  have hgradL : HasGradientAt (fun x ↦ (h x).fst) gL 0 := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (h x).fst) =
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gL) x := by
      ext x; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [h, RCLike.inner_apply, starRingEnd_apply, star_trivial, gL]; norm_num; ring
    rw [hfun]; exact ContinuousLinearMap.hasFDerivAt _
  have hgradU : HasGradientAt (fun x ↦ (h x).snd) gU 0 := by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := 0)
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := 0)
    have hlin := (hp0.sub hp1).sub_const 1
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    convert (hp0.sub (hp1.const_mul 2)).add ((hlin.mul hlin).const_mul (3 / 2)) using 1
    · ext x; simp [h, EuclideanSpace.proj, PiLp.proj_apply, pow_two]
    · ext v; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
        RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul, gU]; norm_num; ring
  have hw0 : NonemptyInterval.IsWeaklyDifferentiableAt h 0 :=
    NonemptyInterval.isWeaklyDifferentiableAt_iff.mpr
      ⟨hgradL.differentiableAt, hgradU.differentiableAt⟩
  have hweak : IsWeaklySEInvexOn E Ψ Set.univ h := by
    refine ⟨isStronglyEInvexSet_univ, fun _ _ ↦ hw0, fun _ _ _ _ _ _ ↦ ?_⟩
    dsimp [E, Ψ]; rw [hgradL.gradient, hgradU.gradient, fin2_inner, fin2_inner, sub_self]
    constructor <;> norm_num
  refine ⟨hweak, fun hsl ↦ ?_⟩
  have hle := hsl.2.2 (ζ := 0) trivial (δ := 0) trivial (α := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
  have hpart : ∀ i : Fin 2, NonemptyInterval.ghGradEuclidean h 0 i = ⟨(-2, 1), by norm_num⟩ := by
    intro i; rw [hw0.ghGradEuclidean_apply_eq i, hgradL.gradient, hgradU.gradient]
    fin_cases i <;> apply NonemptyInterval.ext <;> apply Prod.ext <;> norm_num [gL, gU]
  have hgh : NonemptyInterval.ghInner (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))
      (NonemptyInterval.ghGradEuclidean h 0) = ⟨(-4, 2), by norm_num⟩ := by
    rw [NonemptyInterval.ghInner_of_uniform_order (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))
        (!₂[-2, -2]) (!₂[1, 1]) (NonemptyInterval.ghGradEuclidean h 0)
        (fun i ↦ by rw [hpart i]; fin_cases i <;> apply NonemptyInterval.ext <;>
          apply Prod.ext <;> norm_num)
        (Or.inl fun i ↦ by fin_cases i <;> norm_num),
      fin2_inner, fin2_inner]
    apply NonemptyInterval.ext; apply Prod.ext <;> norm_num
  dsimp [E, Ψ] at hle
  rw [hgh, NonemptyInterval.ghSub_self, NonemptyInterval.domLe_iff] at hle
  have hsnd := hle.2; norm_num at hsnd

end Lemma32AndTheorem39

/-! ### Concrete separating and erratum examples -/

section Examples35And36

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hexp : (2 : ℝ) < Real.exp (3 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hsum
    norm_num at hsum; linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_le_one : Real.log 2 ≤ 1 := by linarith [log_two_lt_three_fourths]

private lemma exp_ge_two_of_log_two_le {x : ℝ} (hx : Real.log 2 ≤ x) : 2 ≤ Real.exp x := by
  simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hx

private lemma hasGradientAt_fin1_apply {f : ℝ → ℝ} {c x : ℝ} (hf : HasDerivAt f c x) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) (!₂[c]) (!₂[x]) := by
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (!₂[x]) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hf' : HasDerivAt f c ((!₂[x] : EuclideanSpace ℝ (Fin 1)) 0) := by simpa using hf
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0))
      (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (!₂[x]) :=
    hf'.comp_hasFDerivAt (!₂[x]) hproj
  convert hcomp using 1; ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
  simp [smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, mul_comm]

private lemma fin1_eq_single (z : EuclideanSpace ℝ (Fin 1)) : z = !₂[z 0] := by
  ext i; fin_cases i; rfl

/-- Objective interval function `h(x) = [4 x - 8 ln x, 8 x - 16 ln x]` for `x > 0` (totalized to
`0` for `x ≤ 0`). -/
noncomputable def ex3_5Obj (x : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  if hx : 0 < x 0 then
    ⟨(4 * x 0 - 8 * Real.log (x 0), 8 * x 0 - 16 * Real.log (x 0)), by
      linarith [Real.log_le_sub_one_of_pos (half_pos hx),
        Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
  else 0

theorem ex3_5Obj_def :
    ex3_5Obj = fun x : EuclideanSpace ℝ (Fin 1) ↦
      if hx : 0 < x 0 then
        ⟨(4 * x 0 - 8 * Real.log (x 0), 8 * x 0 - 16 * Real.log (x 0)), by
          linarith [Real.log_le_sub_one_of_pos (half_pos hx),
            Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0),
            Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
      else 0 := (rfl)

/-- Lower endpoint of `ex3_5Obj` at a positive coordinate. -/
@[simp] theorem ex3_5Obj_fst_of_pos {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    (ex3_5Obj x).fst = 4 * x 0 - 8 * Real.log (x 0) := by simp [ex3_5Obj_def, hx]

/-- Upper endpoint of `ex3_5Obj` at a positive coordinate. -/
@[simp] theorem ex3_5Obj_snd_of_pos {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    (ex3_5Obj x).snd = 8 * x 0 - 16 * Real.log (x 0) := by simp [ex3_5Obj_def, hx]

private lemma hasGradientAt_ex3_5Obj {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    HasGradientAt (fun z ↦ (ex3_5Obj z).fst) (!₂[4 - 8 / x 0]) x ∧
      HasGradientAt (fun z ↦ (ex3_5Obj z).snd) (!₂[8 - 16 / x 0]) x := by
  have hnhds : ∀ᶠ z in nhds x, 0 < z 0 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).mem_nhds hx
  have hdL : HasDerivAt (fun t : ℝ ↦ 4 * t - 8 * Real.log t) (4 - 8 / x 0) (x 0) :=
    ((hasDerivAt_id (x 0)).const_mul 4).sub ((Real.hasDerivAt_log hx.ne').const_mul 8)
      |>.congr_deriv (by ring)
  have hdU : HasDerivAt (fun t : ℝ ↦ 8 * t - 16 * Real.log t) (8 - 16 / x 0) (x 0) :=
    ((hasDerivAt_id (x 0)).const_mul 8).sub ((Real.hasDerivAt_log hx.ne').const_mul 16)
      |>.congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · refine (by rw [fin1_eq_single x]; exact hasGradientAt_fin1_apply hdL :
        HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 4 * z 0 - 8 * Real.log (z 0))
          (!₂[4 - 8 / x 0]) x).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz; exact ex3_5Obj_fst_of_pos hz
  · refine (by rw [fin1_eq_single x]; exact hasGradientAt_fin1_apply hdU :
        HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 8 * z 0 - 16 * Real.log (z 0))
          (!₂[8 - 16 / x 0]) x).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz; exact ex3_5Obj_snd_of_pos hz

/-- Erratum witness: with constant `Ψ _ _ = !₂[-1]` on `[ln 2, ∞)` and `E x = !₂[exp (x 0)]`,
`ex3_5Obj` fails both weakly `SℰI` and `SLUℰI` at `ζ = ln 2`, `δ = ln 4`, `α = 0`. -/
theorem example3_5_psi_neg_one_counterexample :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | Real.log 2 ≤ x 0}
    let E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[Real.exp (x 0)]
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ !₂[-1]
    ¬ IsWeaklySEInvexOn E Ψ S ex3_5Obj ∧ ¬ IsSLUEInvexOn E Ψ S ex3_5Obj := by
  intro S E Ψ
  let ζ : EuclideanSpace ℝ (Fin 1) := !₂[Real.log 2]
  let δ : EuclideanSpace ℝ (Fin 1) := !₂[Real.log 4]
  have hζ : ζ ∈ S := by simp [S, ζ]
  have hδ : δ ∈ S := by
    change Real.log 2 ≤ (!₂[Real.log 4] : EuclideanSpace ℝ (Fin 1)) 0
    simp only [Matrix.cons_val_zero]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hEδ : E δ = !₂[4] := by
    ext i; fin_cases i; simp [E, δ, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have hEζ : E ζ = !₂[2] := by
    ext i; fin_cases i; simp [E, ζ, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hpos4 : 0 < (E δ) 0 := by rw [hEδ]; simp
  have hpos2 : 0 < (E ζ) 0 := by rw [hEζ]; simp
  obtain ⟨hgradL0, hgradU0⟩ := hasGradientAt_ex3_5Obj hpos4
  have hgradL : HasGradientAt (fun x ↦ (ex3_5Obj x).fst) (!₂[2]) (E δ) := by
    convert hgradL0 using 1; rw [hEδ]; ext i; fin_cases i; simp; norm_num
  have hgradU : HasGradientAt (fun x ↦ (ex3_5Obj x).snd) (!₂[4]) (E δ) := by
    convert hgradU0 using 1; rw [hEδ]; ext i; fin_cases i; simp; norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hsubL : (ex3_5Obj (E ζ)).fst - (ex3_5Obj (E δ)).fst = 8 * Real.log 2 - 8 := by
    rw [ex3_5Obj_fst_of_pos hpos2, ex3_5Obj_fst_of_pos hpos4, hEζ, hEδ]
    simp only [Matrix.cons_val_zero, hlog4]; ring
  have hsubU : (ex3_5Obj (E ζ)).snd - (ex3_5Obj (E δ)).snd = 16 * Real.log 2 - 16 := by
    rw [ex3_5Obj_snd_of_pos hpos2, ex3_5Obj_snd_of_pos hpos4, hEζ, hEδ]
    simp only [Matrix.cons_val_zero, hlog4]; ring
  have hinL : inner ℝ (Ψ (0 • ζ + E ζ) (0 • δ + E δ))
      (gradient (fun x ↦ (ex3_5Obj x).fst) (E δ)) = -2 := by
    dsimp [Ψ]; rw [hgradL.gradient, fin1_inner]; norm_num
  have hinU : inner ℝ (Ψ (0 • ζ + E ζ) (0 • δ + E δ))
      (gradient (fun x ↦ (ex3_5Obj x).snd) (E δ)) = -4 := by
    dsimp [Ψ]; rw [hgradU.gradient, fin1_inner]; norm_num
  have hbad : ¬ (-2 ≤ 8 * Real.log 2 - 8) := by linarith [log_two_lt_three_fourths]
  refine ⟨fun hw ↦ hbad ?_, fun hsl ↦ hbad ?_⟩
  · have hineq := (hw.2.2 hζ hδ ⟨le_rfl, zero_le_one⟩).1; rwa [hinL, hsubL] at hineq
  · have hw : NonemptyInterval.IsWeaklyDifferentiableAt ex3_5Obj (E δ) :=
      NonemptyInterval.isWeaklyDifferentiableAt_iff.mpr
        ⟨hgradL.differentiableAt, hgradU.differentiableAt⟩
    have hle := hsl.2.2 hζ hδ ⟨le_rfl, zero_le_one⟩
    rw [lemma3_2_fin_one hw, NonemptyInterval.ghSub_def, NonemptyInterval.domLe_iff] at hle
    have hsnd := hle.2; dsimp only at hsnd
    rwa [hinL, hinU, hsubL, hsubU, show max (-2 : ℝ) (-4) = -2 by norm_num,
      max_eq_left (by linarith [log_two_le_one])] at hsnd

private lemma ex3_5_convex_monotone_ineq {x y u v : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hmin : (x ≤ y → min 0 (u - v) ≤ x - y) ∧ (y ≤ x → min 0 (u - v) ≤ 0)) :
    min 0 (u - v) * (4 - 8 / y) ≤ (4 * x - 8 * Real.log x) - (4 * y - 8 * Real.log y) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hdy : 0 ≤ 4 - 8 / y := by have : 8 / y ≤ 4 := (div_le_iff₀ hy0).mpr (by linarith); linarith
  have hgrad : (4 - 8 / y) * (x - y) ≤ (4 * x - 8 * Real.log x) - (4 * y - 8 * Real.log y) := by
    have hlog : Real.log x - Real.log y ≤ x / y - 1 := by
      rw [← Real.log_div hx0.ne' hy0.ne']; exact Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h8 : 8 * (x / y) = (8 / y) * x := by ring
    have hy8 : (8 / y) * y = 8 := by field_simp [hy0.ne']
    nlinarith
  rcases le_total x y with hxy | hyx
  · have := mul_le_mul_of_nonneg_right (hmin.1 hxy) hdy; linarith
  · have := mul_nonpos_of_nonpos_of_nonneg (hmin.2 hyx) hdy
    have := mul_nonneg hdy (sub_nonneg.mpr hyx); linarith

/-- Repaired logarithmic witness: with `Ψ u v = !₂[min 0 (u 0 - v 0)]` on `S = [ln 2, ∞)` and
`E x = !₂[exp (x 0)]`, `ex3_5Obj` is weakly `SℰI`. -/
theorem example3_5_repaired_isWeaklySEInvexOn :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | Real.log 2 ≤ x 0}
    let E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[Real.exp (x 0)]
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun u v ↦ !₂[min 0 (u 0 - v 0)]
    IsWeaklySEInvexOn E Ψ S ex3_5Obj := by
  intro S E Ψ
  have hS : IsStronglyEInvexSet E Ψ S := by
    rw [isStronglyEInvexSet_iff]
    intro ζ hζ δ hδ α ⟨hα0, _⟩ lam ⟨hlam0, hlam1⟩
    have hu : 2 ≤ α * ζ 0 + Real.exp (ζ 0) := by
      nlinarith [exp_ge_two_of_log_two_le hζ, mul_nonneg hα0 (log_two_pos.le.trans hζ)]
    have hv : 2 ≤ α * δ 0 + Real.exp (δ 0) := by
      nlinarith [exp_ge_two_of_log_two_le hδ, mul_nonneg hα0 (log_two_pos.le.trans hδ)]
    have hpt : Real.log 2 ≤ α * δ 0 + Real.exp (δ 0) +
        lam * min 0 ((α * ζ 0 + Real.exp (ζ 0)) - (α * δ 0 + Real.exp (δ 0))) := by
      rcases le_total (α * ζ 0 + Real.exp (ζ 0)) (α * δ 0 + Real.exp (δ 0)) with huv | hvu
      · rw [min_eq_right (sub_nonpos.mpr huv)]
        nlinarith [log_two_le_one]
      · rw [min_eq_left (sub_nonneg.mpr hvu)]; linarith [log_two_le_one]
    simpa [S, E, Ψ] using hpt
  have hdiff : ∀ ζ ∈ S, NonemptyInterval.IsWeaklyDifferentiableAt ex3_5Obj (E ζ) := fun ζ _ ↦ by
    obtain ⟨hgL, hgU⟩ := hasGradientAt_ex3_5Obj (x := E ζ) (Real.exp_pos (ζ 0))
    exact NonemptyInterval.isWeaklyDifferentiableAt_iff.mpr
      ⟨hgL.differentiableAt, hgU.differentiableAt⟩
  refine ⟨hS, hdiff, fun ζ hζ δ hδ α ⟨hα0, _⟩ ↦ ?_⟩
  have hposζ : 0 < (E ζ) 0 := Real.exp_pos (ζ 0)
  have hposδ : 0 < (E δ) 0 := Real.exp_pos (δ 0)
  obtain ⟨hgradL, hgradU⟩ := hasGradientAt_ex3_5Obj hposδ
  have hineqL := ex3_5_convex_monotone_ineq (exp_ge_two_of_log_two_le hζ)
    (exp_ge_two_of_log_two_le hδ) (u := α * ζ 0 + Real.exp (ζ 0)) (v := α * δ 0 + Real.exp (δ 0))
    ⟨fun hxy ↦ (min_le_right _ _).trans (by
      linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mp hxy) hα0]),
      fun _ ↦ min_le_left _ _⟩
  rw [hgradL.gradient, hgradU.gradient, ex3_5Obj_fst_of_pos hposζ, ex3_5Obj_fst_of_pos hposδ,
    ex3_5Obj_snd_of_pos hposζ, ex3_5Obj_snd_of_pos hposδ]
  dsimp [Ψ, E]
  rw [fin1_inner, fin1_inner]
  have hmulU : min 0 ((α * ζ 0 + Real.exp (ζ 0)) - (α * δ 0 + Real.exp (δ 0))) *
      (8 - 16 / Real.exp (δ 0)) =
      2 * (min 0 ((α * ζ 0 + Real.exp (ζ 0)) - (α * δ 0 + Real.exp (δ 0))) *
        (4 - 8 / Real.exp (δ 0))) := by ring
  exact ⟨hineqL, by rw [hmulU]; linarith⟩

/-- Corollary in dimension `1`: the repaired logarithmic objective `ex3_5Obj` is also strongly
LU-`E`-invex. -/
theorem example3_5_repaired_isSLUEInvexOn :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | Real.log 2 ≤ x 0}
    let E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[Real.exp (x 0)]
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun u v ↦ !₂[min 0 (u 0 - v 0)]
    IsSLUEInvexOn E Ψ S ex3_5Obj :=
  example3_5_repaired_isWeaklySEInvexOn.isSLUEInvexOn_fin_one

/-- Erratum witness: `h ζ = [-|ζ 0|, |ζ 0|]` with `E _ = !₂[-1]` and piecewise `Ψ` fails both
`IsSLUEInvexOn` and `IsWeaklySEInvexOn` at `ζ = δ = 0, α = 0`. -/
theorem example3_6_abs_not_isSLUEInvexOn :
    let E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 ![-1]
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun ζ δ ↦ if (0 ≤ ζ 0 ∧ 0 ≤ δ 0) ∨ (ζ 0 ≤ 0 ∧ δ 0 ≤ 0) then ζ + δ else -δ
    let h : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun ζ ↦
      ⟨(-|ζ 0|, |ζ 0|), by linarith [abs_nonneg (ζ 0)]⟩
    ¬ IsSLUEInvexOn E Ψ Set.univ h ∧ ¬ IsWeaklySEInvexOn E Ψ Set.univ h := by
  intro E Ψ h
  have hnhds : ∀ᶠ x in nhds (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)), x 0 < 0 :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const).mem_nhds
      (by simp)
  have hgradU : HasGradientAt (fun x ↦ (h x).snd) (WithLp.toLp 2 ![-1]) (E 0) :=
    (hasGradientAt_fin1_apply (hasDerivAt_neg (-1 : ℝ))).congr_of_eventuallyEq <| by
      filter_upwards [hnhds] with x hx; exact abs_of_neg hx
  have hgradL : HasGradientAt (fun x ↦ (h x).fst) (WithLp.toLp 2 ![1]) (E 0) :=
    (hasGradientAt_fin1_apply (hasDerivAt_id (-1 : ℝ))).congr_of_eventuallyEq <| by
      filter_upwards [hnhds] with x hx; dsimp [h]; rw [abs_of_neg hx, neg_neg]
  have hw0 : NonemptyInterval.IsWeaklyDifferentiableAt h (E 0) :=
    NonemptyInterval.isWeaklyDifferentiableAt_iff.mpr
      ⟨hgradL.differentiableAt, hgradU.differentiableAt⟩
  have hΨ : Ψ ((0 : ℝ) • 0 + E 0) ((0 : ℝ) • 0 + E 0) = WithLp.toLp 2 ![-2] := by
    dsimp only [E, Ψ]; simp only [zero_smul, zero_add]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inr ⟨by norm_num, by norm_num⟩) hn)]
    ext i; fin_cases i; simp; norm_num
  refine ⟨fun hsl ↦ ?_, fun hw ↦ ?_⟩
  · have hle := hsl.2.2 (ζ := 0) trivial (δ := 0) trivial (α := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
    rw [lemma3_2_fin_one hw0, hΨ, hgradL.gradient, hgradU.gradient,
      NonemptyInterval.ghSub_self, NonemptyInterval.domLe_iff] at hle
    have hsnd := hle.2; dsimp only at hsnd; rw [fin1_inner, fin1_inner] at hsnd; norm_num at hsnd
  · have hineq := (hw.2.2 (ζ := 0) trivial (δ := 0) trivial (α := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩).2
    rw [hΨ, hgradU.gradient, sub_self, fin1_inner] at hineq; norm_num at hineq

/-- Smooth polynomial interval-valued function on all of `ℝ` that is strongly LU-`E`-invex
(`SLUℰI`) yet fails to be weakly strongly `E`-invex (`weakly SℰI`). -/
theorem example3_6_repaired_isSLUEInvexOn_not_isWeaklySEInvexOn :
    let E : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ if x 0 ≤ 0 then 0 else WithLp.toLp 2 ![2]
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun u v ↦
        if (u 0 ≤ 0 ∧ v 0 ≤ 0) ∨ (2 ≤ u 0 ∧ 2 ≤ v 0) then 0
        else if v 0 ≤ 0 then WithLp.toLp 2 ![3] else WithLp.toLp 2 ![-2]
    let h : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦
      ⟨(x 0, 2 * (x 0) ^ 2 - x 0 + 1), by nlinarith [sq_nonneg (x 0 - 1)]⟩
    IsSLUEInvexOn E Ψ Set.univ h ∧ ¬ IsWeaklySEInvexOn E Ψ Set.univ h := by
  intro E Ψ h
  have hE_le : ∀ {x : EuclideanSpace ℝ (Fin 1)}, x 0 ≤ 0 → E x = 0 := fun hx ↦
    ite_eq_left_iff.mpr fun hn ↦ absurd hx hn
  have hE_gt : ∀ {x : EuclideanSpace ℝ (Fin 1)}, ¬ x 0 ≤ 0 → E x = WithLp.toLp 2 ![2] := fun hx ↦
    ite_eq_right_iff.mpr fun hp ↦ absurd hp hx
  have hdL : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun z ↦ (h z).fst) (WithLp.toLp 2 ![1]) x := fun x ↦ by
    rw [fin1_eq_single x]; exact hasGradientAt_fin1_apply (hasDerivAt_id (x 0))
  have hdU : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun z ↦ (h z).snd) (WithLp.toLp 2 ![4 * x 0 - 1]) x := fun x ↦ by
    have hderiv : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 - t + 1) (4 * x 0 - 1) (x 0) := by
      have h1 := (((hasDerivAt_pow 2 (x 0)).const_mul 2).sub (hasDerivAt_id (x 0))).add_const 1
      convert h1 using 1
      · ext t; simp
      · norm_num; ring
    rw [fin1_eq_single x]; exact hasGradientAt_fin1_apply hderiv
  have hw_all : ∀ x : EuclideanSpace ℝ (Fin 1), NonemptyInterval.IsWeaklyDifferentiableAt h x :=
    fun x ↦ NonemptyInterval.isWeaklyDifferentiableAt_iff.mpr
      ⟨(hdL x).differentiableAt, (hdU x).differentiableAt⟩
  have hsl : IsSLUEInvexOn E Ψ Set.univ h := by
    rw [isSLUEInvexOn_iff]
    refine ⟨isStronglyEInvexSet_univ, fun ζ _ i ↦ ⟨_, (hw_all (E ζ)).hasGHPartialDerivAt i⟩,
      fun ζ _ δ _ α ⟨hα0, _⟩ ↦ ?_⟩
    by_cases hζ0 : ζ 0 ≤ 0 <;> by_cases hδ0 : δ 0 ≤ 0
    · have hu : (α • ζ + E ζ) 0 ≤ 0 := by rw [hE_le hζ0]; simp; nlinarith
      have hv : (α • δ + E δ) 0 ≤ 0 := by rw [hE_le hδ0]; simp; nlinarith
      have hΨ : Ψ (α • ζ + E ζ) (α • δ + E δ) = 0 :=
        ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl ⟨hu, hv⟩) hn
      rw [hΨ, NonemptyInterval.ghInner_zero_left, hE_le hζ0, hE_le hδ0, NonemptyInterval.ghSub_self]
      exact NonemptyInterval.domLe_refl 0
    · have hδpos : 0 < δ 0 := not_le.mp hδ0
      have hu : (α • ζ + E ζ) 0 ≤ 0 := by rw [hE_le hζ0]; simp; nlinarith
      have hv2 : 2 ≤ (α • δ + E δ) 0 := by rw [hE_gt hδ0]; simp; nlinarith
      have hΨ : Ψ (α • ζ + E ζ) (α • δ + E δ) = WithLp.toLp 2 ![-2] := by
        dsimp only [Ψ]
        rw [ite_eq_right_iff.mpr (by rintro (⟨_, hb⟩ | ⟨hb, _⟩) <;> linarith),
          ite_eq_right_iff.mpr (by intro hb; linarith)]
      rw [hΨ, lemma3_2_fin_one (hw_all (E δ)), hE_le hζ0, hE_gt hδ0,
        (hdL (WithLp.toLp 2 ![2])).gradient, (hdU (WithLp.toLp 2 ![2])).gradient,
        fin1_inner, fin1_inner, NonemptyInterval.ghSub_def, NonemptyInterval.domLe_iff]
      dsimp [h]; norm_num
    · have hζpos : 0 < ζ 0 := not_le.mp hζ0
      have hu2 : 2 ≤ (α • ζ + E ζ) 0 := by rw [hE_gt hζ0]; simp; nlinarith
      have hv0 : (α • δ + E δ) 0 ≤ 0 := by rw [hE_le hδ0]; simp; nlinarith
      have hΨ : Ψ (α • ζ + E ζ) (α • δ + E δ) = WithLp.toLp 2 ![3] := by
        dsimp only [Ψ]
        rw [ite_eq_right_iff.mpr (by rintro (⟨hb, _⟩ | ⟨_, hb⟩) <;> linarith),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hv0 hn)]
      rw [hΨ, lemma3_2_fin_one (hw_all (E δ)), hE_gt hζ0, hE_le hδ0, (hdL 0).gradient,
        (hdU 0).gradient, fin1_inner, fin1_inner, NonemptyInterval.ghSub_def,
        NonemptyInterval.domLe_iff]
      dsimp [h]; norm_num
    · have hζpos : 0 < ζ 0 := not_le.mp hζ0
      have hδpos : 0 < δ 0 := not_le.mp hδ0
      have hu2 : 2 ≤ (α • ζ + E ζ) 0 := by rw [hE_gt hζ0]; simp; nlinarith
      have hv2 : 2 ≤ (α • δ + E δ) 0 := by rw [hE_gt hδ0]; simp; nlinarith
      have hΨ : Ψ (α • ζ + E ζ) (α • δ + E δ) = 0 :=
        ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr ⟨hu2, hv2⟩) hn
      rw [hΨ, NonemptyInterval.ghInner_zero_left, hE_gt hζ0, hE_gt hδ0, NonemptyInterval.ghSub_self]
      exact NonemptyInterval.domLe_refl 0
  refine ⟨hsl, fun hw ↦ ?_⟩
  have hineq := (hw.2.2 (ζ := WithLp.toLp 2 ![1]) trivial (δ := 0) trivial
    (α := 0) ⟨le_rfl, zero_le_one⟩).1
  have hE1 : E (WithLp.toLp 2 ![1]) = WithLp.toLp 2 ![2] := hE_gt (by simp)
  have hE0 : E 0 = 0 := hE_le (by simp)
  have hΨ10 : Ψ ((0 : ℝ) • WithLp.toLp 2 ![1] + E (WithLp.toLp 2 ![1]))
      ((0 : ℝ) • 0 + E 0) = WithLp.toLp 2 ![3] := by
    rw [hE1, hE0]; dsimp only [Ψ]
    rw [ite_eq_right_iff.mpr (by
        simp only [zero_smul, zero_add, PiLp.zero_apply, PiLp.toLp_apply, Matrix.cons_val_zero]
        rintro (⟨hb, _⟩ | ⟨_, hb⟩) <;> norm_num at hb),
      ite_eq_left_iff.mpr (by simp)]
  rw [hΨ10, hE1, hE0, (hdL 0).gradient, fin1_inner] at hineq
  dsimp [h] at hineq; norm_num at hineq

end Examples35And36

end Papers.arxiv_2602_23704
