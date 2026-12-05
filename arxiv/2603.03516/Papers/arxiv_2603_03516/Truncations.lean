module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornel Pintea, "Convex and quasiconvex
   truncations of nonconvex functions", arXiv:2603.03516 (v1), https://arxiv.org/abs/2603.03516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Convex.Hessian
public import TauCeti.Analysis.Convex.Subdifferential
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Convex and Quasiconvex Truncations of Nonconvex Functions

This module formalizes the core definitions and Section 2 of Cornel Pintea,
"Convex and quasiconvex truncations of nonconvex functions" (`arXiv:2603.03516v1`),
under standard Lean axioms.

Given a real-valued function `f : E → ℝ` and a threshold `q : ℝ`, its truncation at `q` is
`truncation q f x = max q (f x)`. A function is truncated quasiconvex (`IsTruncatedQuasiconvex`)
or truncated convex (`IsTruncatedConvex`) when there exists a threshold `q` above `infVal f`
such that `truncation r f` is quasiconvex or convex for every `r ≥ q`. Their greatest lower
bounds in `EReal` define the smallest quasiconvexity level `sql f` and smallest convexity level
`scl f`, together with extended-real truncation `truncationAt`.

We also formalize `criticalSet`, `IsRegularValue`, `hessPosSet`, `hessNonnegSet`,
`hessianMatrix`, `hMax`, and `nuMax`, and establish all results of Section 2: the sublevel
characterization of quasiconvex truncations, quasiconvexity at `sql f`, convex and linear and
exponential examples, properties (1)--(9) of the main remark (including sharp formulations and
concrete `EuclideanSpace ℝ (Fin 2)` counterexamples where extra hypotheses are needed), the
epigraph-closure identity for decreasing threshold sequences, convexity of
`truncationAt (scl f) f` under lower semicontinuity, and the subdifferential formulas for
`truncation c f` at `scl f = c`.

## Main declarations

* `Papers.arxiv_2603_03516.truncation`, `Papers.arxiv_2603_03516.truncationAt`,
  `Papers.arxiv_2603_03516.infVal`, `Papers.arxiv_2603_03516.supVal`.
* `Papers.arxiv_2603_03516.IsTruncatedQuasiconvex`, `Papers.arxiv_2603_03516.IsTruncatedConvex`,
  `Papers.arxiv_2603_03516.sql`, `Papers.arxiv_2603_03516.scl`,
  `Papers.arxiv_2603_03516.quasiconvexOn_truncation_iff`,
  `Papers.arxiv_2603_03516.quasiconvexOn_truncationAt_sql`.
* `Papers.arxiv_2603_03516.epigraph`, `Papers.arxiv_2603_03516.IsNormCoercive`,
  `Papers.arxiv_2603_03516.criticalSet`, `Papers.arxiv_2603_03516.IsRegularValue`,
  `Papers.arxiv_2603_03516.hessPosSet`, `Papers.arxiv_2603_03516.hessNonnegSet`,
  `Papers.arxiv_2603_03516.hessianMatrix`, `Papers.arxiv_2603_03516.hMax`,
  `Papers.arxiv_2603_03516.nuMax`.
* `Papers.arxiv_2603_03516.expSum`, `Papers.arxiv_2603_03516.scl_linear_eq_bot`,
  `Papers.arxiv_2603_03516.scl_expSum_eq_zero`, `Papers.arxiv_2603_03516.sql_sup_le_max_infVal`,
  `Papers.arxiv_2603_03516.sql_sup_le_of_infVal_le`,
  `Papers.arxiv_2603_03516.sql_mem_range_of_continuous`,
  `Papers.arxiv_2603_03516.scl_mem_range_of_continuous`,
  `Papers.arxiv_2603_03516.lscUnattainedSqlWitness`.
* `Papers.arxiv_2603_03516.closure_epigraph_truncation_eq_closure_iUnion`,
  `Papers.arxiv_2603_03516.convexOn_truncationAt_scl`,
  `Papers.arxiv_2603_03516.convexOn_truncation_of_scl_eq_coe`,
  `Papers.arxiv_2603_03516.realSubdifferential`,
  `Papers.arxiv_2603_03516.subdifferential_truncation_of_lt`,
  `Papers.arxiv_2603_03516.subdifferential_truncation_of_eq`,
  `Papers.arxiv_2603_03516.subdifferential_truncation_nontrivial_of_isRegularValue`.

## Source correspondence

* Section 2, Definition 2.1: `truncation`, `IsTruncatedQuasiconvex`, `IsTruncatedConvex`, `sql`,
  `scl`, `quasiconvexOn_truncation_iff`, `IsTruncatedConvex.isTruncatedQuasiconvex`.
* Section 2, Example 2.1: `isTruncatedConvex_of_convexOn`, `scl_eq_infVal_of_convexOn`,
  `sql_eq_infVal_of_convexOn`, `scl_linear_eq_bot`, `sql_linear_eq_bot`, `expSum`,
  `convexOn_expSum`, `scl_expSum_eq_zero`, `sql_expSum_eq_zero`, `zero_notMem_range_expSum`.
* Section 2, Remark 2.1 (`rem10.10.2025.1`): item (1): `isTruncatedConvex_of_bddAbove`,
  `scl_le_supVal_of_bddAbove`; item (2) (`rem11.01.2026.1`): `infVal_le_sql`, `sql_le_scl`;
  item (3): `scl_eq_infVal_and_sql_eq_infVal_of_bddBelow`; item (4): `IsTruncatedQuasiconvex.sup`,
  `quasiconvexOn_truncation_sup_of_max_sql_le`, `sql_sup_le_max_infVal`, `sql_sup_le_of_infVal_le`,
  `not_sql_sup_le_max_sql_shiftedNormSq`; item (5): `sql_mem_range_of_continuous`,
  `scl_mem_range_of_continuous`, `scl_eq_or_lt_of_lowerSemicontinuous`,
  `lscUnattainedSqlWitness_spec`; item (6): `isOpen_hessPosSet`, `exists_isMaxOn_compl_hessPosSet`,
  `setOf_hMax_lt_subset_hessPosSet`, `supVal_eq_top_of_not_bddAbove`; item (7) (`rem30.01.2026.1`,
  `eq27.03.2021.1`): `setOf_scl_lt_subset_hessNonnegSet`; item (8):
  `exists_sql_eq_coe_and_not_convex_sublevel`; item (9) (`rem30.01.2026.3`):
  `exists_scl_eq_coe_and_not_convexOn_sublevel`.
* Section 2, Lemma 2.1 (`asofepi`, `inclofclepi`, `inclofclepi-1`):
  `closure_epigraph_truncation_eq_closure_iUnion`, `convex_closure_iUnion_epigraph_truncation`.
* Section 2, Proposition 2.1 (`theSCLachived`): `convexOn_truncationAt_scl`,
  `convexOn_truncation_of_scl_eq_coe`.
* Section 2, Proposition 2.2 (`prop27.03.2021.1`, `eq31.10.2025.1`, `eq31.10.2025.10`):
  `subdifferential_truncation_of_lt`, `subdifferential_truncation_of_eq`,
  `subdifferential_truncation_nontrivial_of_isRegularValue`.

## Formalization Notes

* In Remark 2.1(4), the sublevel argument proves `truncation r (max f g)` is quasiconvex for
  every `r ≥ max (sql f) (sql g)` (`quasiconvexOn_truncation_sup_of_max_sql_le`). Because `sql`
  restricts thresholds to `q ≥ inf f`, the unconditional bound is
  `sql (max f g) ≤ max (infVal (max f g)) (max (sql f) (sql g))` (`sql_sup_le_max_infVal`),
  reducing to `sql (max f g) ≤ max (sql f) (sql g)` when `infVal (max f g) ≤ max (sql f) (sql g)`
  (`sql_sup_le_of_infVal_le`). On `EuclideanSpace ℝ (Fin 2)`, `shiftedNormSqLeft` and
  `shiftedNormSqRight` have `sql = 0` while their maximum has `sql = 1`
  (`not_sql_sup_le_max_sql_shiftedNormSq`).
* In Remark 2.1(5), under lower semicontinuity alone, `sql(f)` need not belong to `Set.range f`,
  as witnessed by `lscUnattainedSqlWitness` on `EuclideanSpace ℝ (Fin 2)` (`infVal = 0`,
  `sql = scl = 1`, `1 ∉ Set.range`). Attainment of both `sql(f)` and `scl(f)` holds when `f` is
  continuous and norm coercive (`sql_mem_range_of_continuous`, `scl_mem_range_of_continuous`),
  and the comparison of `scl(f)` with `min f` holds under lower semicontinuity
  (`scl_eq_or_lt_of_lowerSemicontinuous`).
-/

public section

namespace Papers.arxiv_2603_03516

open Filter InnerProductSpace Set Topology
open scoped Gradient Matrix

/-! ### Core truncations and extended-real extrema -/

section TruncationBasic

variable {α : Type*}

/-- The upper-threshold truncation `T_q(f)(x) = max q (f x)` of `f` at level `q : ℝ`. -/
def truncation (q : ℝ) (f : α → ℝ) (x : α) : ℝ := max q (f x)

theorem truncation_def (q : ℝ) (f : α → ℝ) : truncation q f = fun x ↦ max q (f x) := (rfl)

@[simp, grind =]
theorem truncation_apply (q : ℝ) (f : α → ℝ) (x : α) : truncation q f x = max q (f x) := (rfl)

theorem le_truncation_left (q : ℝ) (f : α → ℝ) (x : α) : q ≤ truncation q f x := le_max_left _ _

theorem le_truncation_self (q : ℝ) (f : α → ℝ) (x : α) : f x ≤ truncation q f x := le_max_right _ _

theorem truncation_mono_left {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (f : α → ℝ) :
    truncation q₁ f ≤ truncation q₂ f := fun x ↦ max_le_max_right (f x) hq

/-- Extended-real infimum `⨅ x, (f x : EReal)` of a real-valued function `f`. -/
noncomputable def infVal (f : α → ℝ) : EReal := ⨅ x : α, (f x : EReal)

/-- Extended-real supremum `⨆ x, (f x : EReal)` of a real-valued function `f`. -/
noncomputable def supVal (f : α → ℝ) : EReal := ⨆ x : α, (f x : EReal)

theorem infVal_def (f : α → ℝ) : infVal f = ⨅ x : α, (f x : EReal) := (rfl)

theorem supVal_def (f : α → ℝ) : supVal f = ⨆ x : α, (f x : EReal) := (rfl)

theorem infVal_le_coe (f : α → ℝ) (x : α) : infVal f ≤ (f x : EReal) :=
  iInf_le (fun y : α ↦ (f y : EReal)) x

theorem coe_le_supVal (f : α → ℝ) (x : α) : (f x : EReal) ≤ supVal f :=
  le_iSup (fun y : α ↦ (f y : EReal)) x

@[simp, grind =]
theorem le_infVal_iff {z : EReal} {f : α → ℝ} :
    z ≤ infVal f ↔ ∀ x : α, z ≤ (f x : EReal) := le_iInf_iff

@[simp, grind =]
theorem supVal_le_iff {z : EReal} {f : α → ℝ} :
    supVal f ≤ z ↔ ∀ x : α, (f x : EReal) ≤ z := iSup_le_iff

theorem infVal_lt_top [Nonempty α] (f : α → ℝ) : infVal f < ⊤ :=
  let ⟨x₀⟩ := ‹Nonempty α›; (infVal_le_coe f x₀).trans_lt (EReal.coe_lt_top (f x₀))

theorem bot_lt_supVal [Nonempty α] (f : α → ℝ) : ⊥ < supVal f :=
  let ⟨x₀⟩ := ‹Nonempty α›; (EReal.bot_lt_coe (f x₀)).trans_le (coe_le_supVal f x₀)

/-- When `α` is nonempty and `f` is bounded below, `infVal f` agrees with `⨅ x, f x`. -/
theorem infVal_eq_coe_ciInf [Nonempty α] {f : α → ℝ} (hb : BddBelow (Set.range f)) :
    infVal f = ((⨅ x : α, f x : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_infVal_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (ciInf_le hb x))
  by_contra! hlt; obtain ⟨r, hr_gt, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  exact (EReal.coe_lt_coe_iff.1 hr_gt).not_ge
    (le_ciInf fun x ↦ EReal.coe_le_coe_iff.1 (hr_lt.le.trans (infVal_le_coe f x)))

/-- When `α` is nonempty and `f` is bounded above, `supVal f` agrees with `⨆ x, f x`. -/
theorem supVal_eq_coe_ciSup [Nonempty α] {f : α → ℝ} (hb : BddAbove (Set.range f)) :
    supVal f = ((⨆ x : α, f x : ℝ) : EReal) := by
  refine le_antisymm (supVal_le_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (le_ciSup hb x)) ?_
  by_contra! hlt; obtain ⟨r, hsup_lt, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  exact (EReal.coe_lt_coe_iff.1 hr_lt).not_ge
    (ciSup_le fun x ↦ EReal.coe_le_coe_iff.1 ((coe_le_supVal f x).trans hsup_lt.le))

/-- If `f` is not bounded above, then `supVal f = ⊤`. -/
theorem supVal_eq_top_of_not_bddAbove {f : α → ℝ} (hb : ¬ BddAbove (Set.range f)) :
    supVal f = ⊤ := by
  rw [eq_top_iff]; by_contra! hlt
  rcases eq_or_ne (supVal f) ⊥ with hbot | hbot
  · apply hb ⟨0, ?_⟩; rintro _ ⟨x, rfl⟩
    exact False.elim ((EReal.bot_lt_coe (f x)).not_ge (hbot ▸ coe_le_supVal f x))
  · lift supVal f to ℝ using ⟨hlt.ne, hbot⟩ with M hM
    apply hb ⟨M, ?_⟩; rintro _ ⟨x, rfl⟩
    exact EReal.coe_le_coe_iff.1 ((coe_le_supVal f x).trans hM.symm.le)

/-- Extended-real threshold truncation `(max q (f x : EReal)).toReal`. -/
noncomputable def truncationAt (q : EReal) (f : α → ℝ) (x : α) : ℝ := (max q (f x : EReal)).toReal

theorem truncationAt_def (q : EReal) (f : α → ℝ) :
    truncationAt q f = fun x ↦ (max q (f x : EReal)).toReal := (rfl)

@[simp, grind =]
theorem truncationAt_apply (q : EReal) (f : α → ℝ) (x : α) :
    truncationAt q f x = (max q (f x : EReal)).toReal := (rfl)

@[simp, grind =]
theorem truncationAt_coe (r : ℝ) (f : α → ℝ) : truncationAt (r : EReal) f = truncation r f := by
  ext x; rw [truncationAt_apply, truncation_apply, ← EReal.coe_strictMono.monotone.map_max,
    EReal.toReal_coe]

@[simp, grind =]
theorem truncationAt_bot (f : α → ℝ) : truncationAt ⊥ f = f := by ext; simp

theorem truncationAt_eq_truncation_toReal {q : EReal} (hq_bot : q ≠ ⊥) (hq_top : q ≠ ⊤)
    (f : α → ℝ) : truncationAt q f = truncation q.toReal f := by
  lift q to ℝ using ⟨hq_top, hq_bot⟩; simp

end TruncationBasic

/-! ### Truncated (quasi)convexity, `sql`, and `scl` -/

section TruncatedConvexity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- `f` is truncated quasiconvex when some `q ≥ infVal f` makes `truncation r f` quasiconvex
for all `r ≥ q`. -/
def IsTruncatedQuasiconvex (f : E → ℝ) : Prop :=
  ∃ q : ℝ, infVal f ≤ (q : EReal) ∧ ∀ r : ℝ, q ≤ r → QuasiconvexOn ℝ Set.univ (truncation r f)

theorem isTruncatedQuasiconvex_def (f : E → ℝ) : IsTruncatedQuasiconvex f ↔
    ∃ q : ℝ, infVal f ≤ (q : EReal) ∧
      ∀ r : ℝ, q ≤ r → QuasiconvexOn ℝ Set.univ (truncation r f) := Iff.rfl

/-- `f` is truncated convex when some `q ≥ infVal f` makes `truncation r f` convex for all
`r ≥ q`. -/
def IsTruncatedConvex (f : E → ℝ) : Prop :=
  ∃ q : ℝ, infVal f ≤ (q : EReal) ∧ ∀ r : ℝ, q ≤ r → ConvexOn ℝ Set.univ (truncation r f)

theorem isTruncatedConvex_def (f : E → ℝ) : IsTruncatedConvex f ↔
    ∃ q : ℝ, infVal f ≤ (q : EReal) ∧
      ∀ r : ℝ, q ≤ r → ConvexOn ℝ Set.univ (truncation r f) := Iff.rfl

/-- The smallest quasiconvexity level `sql(f)` in `EReal`. -/
noncomputable def sql (f : E → ℝ) : EReal :=
  sInf {(q : EReal) | (q : ℝ) (_ : infVal f ≤ (q : EReal))
    (_ : ∀ r : ℝ, q ≤ r → QuasiconvexOn ℝ Set.univ (truncation r f))}

theorem sql_def (f : E → ℝ) :
    sql f = sInf {(q : EReal) | (q : ℝ) (_ : infVal f ≤ (q : EReal))
      (_ : ∀ r : ℝ, q ≤ r → QuasiconvexOn ℝ Set.univ (truncation r f))} := (rfl)

/-- The smallest convexity level `scl(f)` in `EReal`. -/
noncomputable def scl (f : E → ℝ) : EReal :=
  sInf {(q : EReal) | (q : ℝ) (_ : infVal f ≤ (q : EReal))
    (_ : ∀ r : ℝ, q ≤ r → ConvexOn ℝ Set.univ (truncation r f))}

theorem scl_def (f : E → ℝ) :
    scl f = sInf {(q : EReal) | (q : ℝ) (_ : infVal f ≤ (q : EReal))
      (_ : ∀ r : ℝ, q ≤ r → ConvexOn ℝ Set.univ (truncation r f))} := (rfl)

theorem truncationAt_scl_eq_truncation {f : E → ℝ} {c : ℝ} (hc : scl f = (c : EReal)) :
    truncationAt (scl f) f = truncation c f := by rw [hc, truncationAt_coe]

theorem truncationAt_scl_eq_truncation_toReal {f : E → ℝ} (hbot : scl f ≠ ⊥) (htop : scl f ≠ ⊤) :
    truncationAt (scl f) f = truncation (scl f).toReal f :=
  truncationAt_eq_truncation_toReal hbot htop f

/-- `truncation q f` is quasiconvex on `Set.univ` iff `{x | f x ≤ r}` is convex for all `r ≥ q`. -/
theorem quasiconvexOn_truncation_iff (q : ℝ) (f : E → ℝ) :
    QuasiconvexOn ℝ Set.univ (truncation q f) ↔ ∀ r : ℝ, q ≤ r → Convex ℝ {x : E | f x ≤ r} := by
  refine ⟨fun h r hqr ↦ by simpa [truncation_apply, max_le_iff, hqr] using h r, fun h r ↦ ?_⟩
  rcases lt_or_ge r q with hrq | hqr
  · convert convex_empty with x; simp [truncation_apply, max_le_iff, hrq.not_ge]
  · simpa [truncation_apply, max_le_iff, hqr] using h r hqr

/-- Truncated convexity implies truncated quasiconvexity. -/
theorem IsTruncatedConvex.isTruncatedQuasiconvex {f : E → ℝ} (hf : IsTruncatedConvex f) :
    IsTruncatedQuasiconvex f :=
  let ⟨q, hq_inf, hq⟩ := hf; ⟨q, hq_inf, fun r hqr ↦ (hq r hqr).quasiconvexOn⟩

theorem sql_le_of_quasiconvexOn {f : E → ℝ} {q : ℝ} (hq_inf : infVal f ≤ (q : EReal))
    (hq : ∀ r : ℝ, q ≤ r → QuasiconvexOn ℝ Set.univ (truncation r f)) :
    sql f ≤ (q : EReal) := sInf_le ⟨q, hq_inf, hq, rfl⟩

theorem scl_le_of_convexOn {f : E → ℝ} {q : ℝ} (hq_inf : infVal f ≤ (q : EReal))
    (hq : ∀ r : ℝ, q ≤ r → ConvexOn ℝ Set.univ (truncation r f)) :
    scl f ≤ (q : EReal) := sInf_le ⟨q, hq_inf, hq, rfl⟩

/-- `f` is truncated quasiconvex if and only if `sql f < ⊤`. -/
theorem isTruncatedQuasiconvex_iff_sql_lt_top {f : E → ℝ} :
    IsTruncatedQuasiconvex f ↔ sql f < ⊤ := by
  refine ⟨fun ⟨q, hq_inf, hq⟩ ↦ (sql_le_of_quasiconvexOn hq_inf hq).trans_lt (EReal.coe_lt_top q),
    fun hlt ↦ ?_⟩
  rcases sInf_lt_iff.1 hlt with ⟨_, ⟨q, hq_inf, hq, rfl⟩, -⟩; exact ⟨q, hq_inf, hq⟩

/-- `f` is truncated convex if and only if `scl f < ⊤`. -/
theorem isTruncatedConvex_iff_scl_lt_top {f : E → ℝ} : IsTruncatedConvex f ↔ scl f < ⊤ := by
  refine ⟨fun ⟨q, hq_inf, hq⟩ ↦ (scl_le_of_convexOn hq_inf hq).trans_lt (EReal.coe_lt_top q),
    fun hlt ↦ ?_⟩
  rcases sInf_lt_iff.1 hlt with ⟨_, ⟨q, hq_inf, hq, rfl⟩, -⟩; exact ⟨q, hq_inf, hq⟩

/-- If `sql f < (r : EReal)`, then `truncation r f` is quasiconvex and `infVal f ≤ r`. -/
theorem quasiconvexOn_truncation_of_sql_lt {f : E → ℝ} {r : ℝ} (hr : sql f < (r : EReal)) :
    infVal f ≤ (r : EReal) ∧ QuasiconvexOn ℝ Set.univ (truncation r f) := by
  rcases sInf_lt_iff.1 hr with ⟨_, ⟨q, hq_inf, hq, rfl⟩, hqr⟩
  exact ⟨hq_inf.trans hqr.le, hq r (EReal.coe_le_coe_iff.1 hqr.le)⟩

/-- If `scl f < (r : EReal)`, then `truncation r f` is convex and `infVal f ≤ r`. -/
theorem convexOn_truncation_of_scl_lt {f : E → ℝ} {r : ℝ} (hr : scl f < (r : EReal)) :
    infVal f ≤ (r : EReal) ∧ ConvexOn ℝ Set.univ (truncation r f) := by
  rcases sInf_lt_iff.1 hr with ⟨_, ⟨q, hq_inf, hq, rfl⟩, hqr⟩
  exact ⟨hq_inf.trans hqr.le, hq r (EReal.coe_le_coe_iff.1 hqr.le)⟩

/-- For any `r : ℝ` with `sql f < (r : EReal)`, `{x | f x ≤ r}` is convex. -/
theorem convex_sublevel_of_sql_lt {f : E → ℝ} {r : ℝ} (hr : sql f < (r : EReal)) :
    Convex ℝ {x : E | f x ≤ r} :=
  (quasiconvexOn_truncation_iff r f).1 (quasiconvexOn_truncation_of_sql_lt hr).2 r le_rfl

/-- For any `c : ℝ` with `sql f ≤ (c : EReal)`, `{x | f x ≤ c}` is convex. -/
theorem convex_sublevel_of_sql_le {f : E → ℝ} {c : ℝ} (hc : sql f ≤ (c : EReal)) :
    Convex ℝ {x : E | f x ≤ c} := by
  have hEq : {x : E | f x ≤ c} = ⋂ n : ℕ, {x : E | f x ≤ c + 1 / (n + 1 : ℝ)} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx n ↦ by linarith [show 0 ≤ 1 / (n + 1 : ℝ) by positivity], fun hx ↦ ?_⟩
    by_contra! hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt); linarith [hx n]
  rw [hEq]; exact convex_iInter fun n ↦ convex_sublevel_of_sql_lt
    (hc.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith [show 0 < 1 / (n + 1 : ℝ) by positivity])))

/-- If `f` is truncated quasiconvex, `truncationAt (sql f) f` is quasiconvex on `Set.univ`. -/
theorem quasiconvexOn_truncationAt_sql {f : E → ℝ} (hf : IsTruncatedQuasiconvex f) :
    QuasiconvexOn ℝ Set.univ (truncationAt (sql f) f) := by
  have htop : sql f ≠ ⊤ := (isTruncatedQuasiconvex_iff_sql_lt_top.1 hf).ne
  rcases eq_or_ne (sql f) ⊥ with hbot | hbot
  · rw [hbot, truncationAt_bot]
    exact fun r ↦ by simpa using convex_sublevel_of_sql_le (by simp [hbot])
  · lift sql f to ℝ using ⟨htop, hbot⟩ with c hc
    rw [truncationAt_coe, quasiconvexOn_truncation_iff]
    exact fun r hcr ↦ convex_sublevel_of_sql_le (hc.symm.le.trans (EReal.coe_le_coe_iff.2 hcr))

/-- Unconditional lower bound `infVal f ≤ sql f`. -/
theorem infVal_le_sql (f : E → ℝ) : infVal f ≤ sql f := by
  rw [sql_def]; refine le_sInf ?_; rintro _ ⟨q, hq_inf, -, rfl⟩; exact hq_inf

/-- Unconditional comparison `sql f ≤ scl f`. -/
theorem sql_le_scl (f : E → ℝ) : sql f ≤ scl f := by
  rw [scl_def]; refine le_sInf ?_; rintro _ ⟨q, hq_inf, hq, rfl⟩
  exact sql_le_of_quasiconvexOn hq_inf fun r hqr ↦ (hq r hqr).quasiconvexOn

end TruncatedConvexity

/-! ### Convex, linear, and exponential examples, and elementary bounds -/

section ModuleExamples

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Truncating a convex function at any real level yields a convex function. -/
theorem convexOn_truncation_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (r : ℝ) :
    ConvexOn ℝ Set.univ (truncation r f) := (convexOn_const r convex_univ).sup hf

/-- Every convex function on a real module is truncated convex. -/
theorem isTruncatedConvex_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsTruncatedConvex f :=
  ⟨f 0, infVal_le_coe f 0, fun r _ ↦ convexOn_truncation_of_convexOn hf r⟩

/-- For a convex function on a real module, `scl f = infVal f`. -/
theorem scl_eq_infVal_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) : scl f = infVal f := by
  refine le_antisymm ?_ ((infVal_le_sql f).trans (sql_le_scl f))
  by_contra! hlt; obtain ⟨q, hq_gt, hq_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  exact hq_lt.not_ge (scl_le_of_convexOn hq_gt.le fun r _ ↦ convexOn_truncation_of_convexOn hf r)

/-- For a convex function on a real module, `sql f = infVal f`. -/
theorem sql_eq_infVal_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) : sql f = infVal f :=
  le_antisymm ((sql_le_scl f).trans (scl_eq_infVal_of_convexOn hf).le) (infVal_le_sql f)

/-- If `f` is convex on `Set.univ` and bounded below, `scl f = sql f = infVal f = ⨅ x, f x`. -/
theorem scl_eq_infVal_and_sql_eq_infVal_of_bddBelow {f : E → ℝ}
    (hb : BddBelow (Set.range f)) (hf : ConvexOn ℝ Set.univ f) :
    scl f = infVal f ∧ sql f = infVal f ∧ infVal f = ((⨅ x : E, f x : ℝ) : EReal) :=
  ⟨scl_eq_infVal_of_convexOn hf, sql_eq_infVal_of_convexOn hf, infVal_eq_coe_ciInf hb⟩

/-- Every function bounded above on a real module is truncated convex. -/
theorem isTruncatedConvex_of_bddAbove {f : E → ℝ} (hb : BddAbove (Set.range f)) :
    IsTruncatedConvex f := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨M, (infVal_le_coe f 0).trans (EReal.coe_le_coe_iff.2 (hM ⟨0, rfl⟩)), fun r hMr ↦ ?_⟩
  exact (convexOn_const r convex_univ).congr fun x _ ↦
    (max_eq_left ((hM ⟨x, rfl⟩).trans hMr)).symm

/-- For any function bounded above on a real module, `scl f ≤ supVal f`. -/
theorem scl_le_supVal_of_bddAbove {f : E → ℝ} (hb : BddAbove (Set.range f)) : scl f ≤ supVal f := by
  rw [supVal_eq_coe_ciSup hb]
  refine scl_le_of_convexOn
    ((infVal_le_coe f 0).trans (EReal.coe_le_coe_iff.2 (le_ciSup hb 0))) fun r hr ↦
    (convexOn_const r convex_univ).congr fun x _ ↦ (max_eq_left ((le_ciSup hb x).trans hr)).symm

/-- For any real threshold `q ≥ max (sql f) (sql g)`, `truncation q (max f g)` is quasiconvex. -/
theorem quasiconvexOn_truncation_sup_of_max_sql_le {f g : E → ℝ} {q : ℝ}
    (hq : max (sql f) (sql g) ≤ (q : EReal)) :
    QuasiconvexOn ℝ Set.univ (truncation q (fun x ↦ max (f x) (g x))) := by
  rw [quasiconvexOn_truncation_iff]; intro r hqr
  have hrf := ((le_max_left _ _).trans hq).trans (EReal.coe_le_coe_iff.2 hqr)
  have hrg := ((le_max_right _ _).trans hq).trans (EReal.coe_le_coe_iff.2 hqr)
  simpa [max_le_iff, ofPred_and] using
    (convex_sublevel_of_sql_le hrf).inter (convex_sublevel_of_sql_le hrg)

/-- The pointwise maximum of two truncated quasiconvex functions is truncated quasiconvex. -/
theorem IsTruncatedQuasiconvex.sup {f g : E → ℝ} (hf : IsTruncatedQuasiconvex f)
    (hg : IsTruncatedQuasiconvex g) : IsTruncatedQuasiconvex (fun x ↦ max (f x) (g x)) := by
  rcases hf, hg with ⟨⟨qf, hqf_inf, hqf⟩, ⟨qg, hqg_inf, hqg⟩⟩
  refine ⟨max (max qf qg) (max (f 0) (g 0)), (infVal_le_coe (fun x ↦ max (f x) (g x)) 0).trans
    (EReal.coe_le_coe_iff.2 (le_max_right _ _)), fun r hqr ↦ ?_⟩
  exact quasiconvexOn_truncation_sup_of_max_sql_le ((max_le_max
    (sql_le_of_quasiconvexOn hqf_inf hqf) (sql_le_of_quasiconvexOn hqg_inf hqg)).trans
      (EReal.coe_le_coe_iff.2 ((le_max_left _ _).trans hqr)))

/-- Unconditional upper bound `sql (max f g) ≤ max (infVal (max f g)) (max (sql f) (sql g))`. -/
theorem sql_sup_le_max_infVal (f g : E → ℝ) :
    sql (fun x ↦ max (f x) (g x)) ≤
      max (infVal (fun x ↦ max (f x) (g x))) (max (sql f) (sql g)) := by
  by_contra! hlt; obtain ⟨q, hq_gt, hq_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  exact hq_lt.not_ge (sql_le_of_quasiconvexOn (((le_max_left _ _).trans_lt hq_gt).le) fun r hqr ↦
    quasiconvexOn_truncation_sup_of_max_sql_le
      (((le_max_right _ _).trans_lt hq_gt).le.trans (EReal.coe_le_coe_iff.2 hqr)))

/-- When `infVal (max f g) ≤ max (sql f) (sql g)`, `sql (max f g) ≤ max (sql f) (sql g)`. -/
theorem sql_sup_le_of_infVal_le {f g : E → ℝ}
    (hinf : infVal (fun x ↦ max (f x) (g x)) ≤ max (sql f) (sql g)) :
    sql (fun x ↦ max (f x) (g x)) ≤ max (sql f) (sql g) :=
  (sql_sup_le_max_infVal f g).trans (max_eq_right hinf).le

end ModuleExamples

section LinearAndExponentialExamples

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- A nonzero linear functional `L : F →ₗ[ℝ] ℝ` has `infVal L = ⊥`. -/
theorem infVal_linear_eq_bot {L : F →ₗ[ℝ] ℝ} (hL : L ≠ 0) : infVal L = ⊥ := by
  obtain ⟨v, hv⟩ : ∃ v : F, L v ≠ 0 := by by_contra! hall; exact hL (LinearMap.ext hall)
  rw [EReal.eq_bot_iff_forall_lt]; intro y
  refine (infVal_le_coe L (((y - 1) / L v) • v)).trans_lt ?_
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]; exact EReal.coe_lt_coe_iff.2 (by linarith)

/-- For a nonzero linear functional `L : F →ₗ[ℝ] ℝ`, `scl L = sql L = ⊥`, unattained in range. -/
theorem scl_linear_eq_bot {L : F →ₗ[ℝ] ℝ} (hL : L ≠ 0) :
    scl L = ⊥ ∧ sql L = ⊥ ∧ ⊥ ∉ Set.range (fun x : F ↦ (L x : EReal)) := by
  have hconv : ConvexOn ℝ Set.univ L := L.convexOn convex_univ
  have hinf : infVal L = ⊥ := infVal_linear_eq_bot hL
  exact ⟨(scl_eq_infVal_of_convexOn hconv).trans hinf,
    (sql_eq_infVal_of_convexOn hconv).trans hinf, fun ⟨x, hx⟩ ↦ EReal.coe_ne_bot (L x) hx⟩

/-- Projection corollary recording `sql L = ⊥` for a nonzero linear functional `L`. -/
theorem sql_linear_eq_bot {L : F →ₗ[ℝ] ℝ} (hL : L ≠ 0) : sql L = ⊥ := (scl_linear_eq_bot hL).2.1

/-- The sum-exponential function `E(x) = exp (∑ i, x i)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def expSum (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.exp (∑ i : Fin n, x i)

theorem expSum_def (n : ℕ) :
    expSum n = fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (∑ i : Fin n, x i) := (rfl)

@[simp, grind =]
theorem expSum_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    expSum n x = Real.exp (∑ i : Fin n, x i) := (rfl)

/-- `expSum n` is convex on `Set.univ` for every `n : ℕ`. -/
theorem convexOn_expSum (n : ℕ) : ConvexOn ℝ Set.univ (expSum n) := by
  let S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    ∑ i : Fin n, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap
  exact (convexOn_exp.comp_linearMap S).congr fun x _ ↦ by simp [S, expSum_apply]

/-- When `1 ≤ n`, the infimum of `expSum n` is `0`. -/
theorem infVal_expSum_eq_zero {n : ℕ} (hn : 1 ≤ n) : infVal (expSum n) = 0 := by
  refine le_antisymm ?_ (le_infVal_iff.2 fun x ↦ EReal.coe_nonneg.2 (Real.exp_pos _).le)
  by_contra! hlt; obtain ⟨ε, hε_pos, hε_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hε' : 0 < ε := EReal.coe_pos.1 hε_pos
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (Real.log (ε / 2)))
  have hval : expSum n x = ε / 2 := by
    rw [expSum_apply, show ∑ i : Fin n, x i = Real.log (ε / 2) by simp [x, Pi.single_apply],
      Real.exp_log (by linarith)]
  have hle : (ε : EReal) < (expSum n x : EReal) := hε_lt.trans_le (infVal_le_coe (expSum n) x)
  linarith [EReal.coe_lt_coe_iff.1 (hval ▸ hle)]

/-- For `1 ≤ n`, `scl (expSum n) = 0`. -/
theorem scl_expSum_eq_zero {n : ℕ} (hn : 1 ≤ n) : scl (expSum n) = 0 :=
  (scl_eq_infVal_of_convexOn (convexOn_expSum n)).trans (infVal_expSum_eq_zero hn)

/-- For `1 ≤ n`, `sql (expSum n) = 0`. -/
theorem sql_expSum_eq_zero {n : ℕ} (hn : 1 ≤ n) : sql (expSum n) = 0 :=
  (sql_eq_infVal_of_convexOn (convexOn_expSum n)).trans (infVal_expSum_eq_zero hn)

/-- Zero is not attained in the range of `expSum n`. -/
theorem zero_notMem_range_expSum (n : ℕ) : (0 : ℝ) ∉ Set.range (expSum n) :=
  fun ⟨x, hx⟩ ↦ (Real.exp_pos (∑ i : Fin n, x i)).ne' hx

/-- Shifted squared Euclidean norm `‖x - e₀‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shiftedNormSqLeft (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - EuclideanSpace.single 0 1‖ ^ 2

/-- Shifted squared Euclidean norm `‖x + e₀‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shiftedNormSqRight (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x + EuclideanSpace.single 0 1‖ ^ 2

private lemma convexOn_univ_dist_sq {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (z : V) : ConvexOn ℝ Set.univ (fun x : V ↦ ‖x - z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsub : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    calc a • x + b • y - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖a • x + b • y - z‖ ≤ a * ‖x - z‖ + b * ‖y - z‖ := by
    rw [hsub]
    exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  have hp := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).2 (mem_univ ‖x - z‖)
    (mem_univ ‖y - z‖) ha hb hab
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa [smul_eq_mul] using hp)

/-- Smooth convex witness on `ℝ²` where `sql (max f g) > max (sql f) (sql g)`. -/
theorem not_sql_sup_le_max_sql_shiftedNormSq :
    ContDiff ℝ 2 shiftedNormSqLeft ∧ ContDiff ℝ 2 shiftedNormSqRight ∧
      ConvexOn ℝ Set.univ shiftedNormSqLeft ∧ ConvexOn ℝ Set.univ shiftedNormSqRight ∧
      IsTruncatedQuasiconvex shiftedNormSqLeft ∧ IsTruncatedQuasiconvex shiftedNormSqRight ∧
      sql shiftedNormSqLeft = 0 ∧ sql shiftedNormSqRight = 0 ∧
      sql (fun x ↦ max (shiftedNormSqLeft x) (shiftedNormSqRight x)) = 1 ∧
      ¬ sql (fun x ↦ max (shiftedNormSqLeft x) (shiftedNormSqRight x)) ≤
          max (sql shiftedNormSqLeft) (sql shiftedNormSqRight) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hconvL : ConvexOn ℝ Set.univ shiftedNormSqLeft := convexOn_univ_dist_sq e₀
  have hconvR : ConvexOn ℝ Set.univ shiftedNormSqRight :=
    (convexOn_univ_dist_sq (-e₀)).congr fun x _ ↦ by simp [shiftedNormSqRight, e₀, sub_neg_eq_add]
  have hsqlL : sql shiftedNormSqLeft = 0 := (sql_eq_infVal_of_convexOn hconvL).trans <|
    le_antisymm (by simpa [shiftedNormSqLeft, e₀] using infVal_le_coe shiftedNormSqLeft e₀)
      (le_infVal_iff.2 fun x ↦ EReal.coe_nonneg.2 (sq_nonneg _))
  have hsqlR : sql shiftedNormSqRight = 0 := (sql_eq_infVal_of_convexOn hconvR).trans <|
    le_antisymm (by simpa [shiftedNormSqRight, e₀] using infVal_le_coe shiftedNormSqRight (-e₀))
      (le_infVal_iff.2 fun x ↦ EReal.coe_nonneg.2 (sq_nonneg _))
  have hinfM : infVal (fun x ↦ max (shiftedNormSqLeft x) (shiftedNormSqRight x)) = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [shiftedNormSqLeft, shiftedNormSqRight, e₀, he₀_norm] using
        infVal_le_coe (fun x ↦ max (shiftedNormSqLeft x) (shiftedNormSqRight x)) 0
    · rw [le_infVal_iff]; intro x; apply EReal.coe_le_coe_iff.2
      have hpar := parallelogram_law_with_norm ℝ x e₀
      have he₀_sq : ‖e₀‖ ^ 2 = 1 := by rw [he₀_norm, one_pow]
      have hsum : 2 ≤ shiftedNormSqLeft x + shiftedNormSqRight x := by
        change 2 ≤ ‖x - e₀‖ ^ 2 + ‖x + e₀‖ ^ 2; linarith [sq_nonneg ‖x‖]
      linarith [le_max_left (shiftedNormSqLeft x) (shiftedNormSqRight x),
        le_max_right (shiftedNormSqLeft x) (shiftedNormSqRight x)]
  have hsqlM : sql (fun x ↦ max (shiftedNormSqLeft x) (shiftedNormSqRight x)) = 1 :=
    (sql_eq_infVal_of_convexOn (hconvL.sup hconvR)).trans hinfM
  refine ⟨ContDiff.norm_sq (𝕜 := ℝ) (contDiff_id.sub contDiff_const),
    ContDiff.norm_sq (𝕜 := ℝ) (contDiff_id.add contDiff_const), hconvL, hconvR,
    (isTruncatedConvex_of_convexOn hconvL).isTruncatedQuasiconvex,
    (isTruncatedConvex_of_convexOn hconvR).isTruncatedQuasiconvex, hsqlL, hsqlR, hsqlM, ?_⟩
  rw [hsqlM, hsqlL, hsqlR, max_self]; exact fun h10 ↦ by linarith [EReal.coe_le_coe_iff.1 h10]

end LinearAndExponentialExamples

/-! ### Epigraphs, Lemma 2.1, Proposition 2.1, and norm coercivity -/

section Epigraph

variable {E : Type*}

/-- The real epigraph `{(x, y) ∈ E × ℝ | f x ≤ y}` of a real-valued function `f : E → ℝ`. -/
def epigraph (f : E → ℝ) : Set (E × ℝ) := {p : E × ℝ | f p.1 ≤ p.2}

theorem epigraph_def (f : E → ℝ) : epigraph f = {p : E × ℝ | f p.1 ≤ p.2} := (rfl)

@[simp, grind =]
theorem mem_epigraph_iff {f : E → ℝ} {p : E × ℝ} : p ∈ epigraph f ↔ f p.1 ≤ p.2 := Iff.rfl

/-- `epigraph f` is closed if and only if `f` is lower semicontinuous. -/
theorem isClosed_epigraph_iff [TopologicalSpace E] {f : E → ℝ} :
    IsClosed (epigraph f) ↔ LowerSemicontinuous f := lowerSemicontinuous_iff_isClosed_epigraph.symm

/-- `epigraph f` is convex if and only if `f` is convex on `Set.univ`. -/
theorem convex_epigraph_iff [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} :
    Convex ℝ (epigraph f) ↔ ConvexOn ℝ Set.univ f := by
  simp [convexOn_iff_convex_epigraph, epigraph_def]

theorem epigraph_truncation_anti {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (f : E → ℝ) :
    epigraph (truncation q₂ f) ⊆ epigraph (truncation q₁ f) :=
  fun p hp ↦ (truncation_mono_left hq f p.1).trans hp

/-- Epigraph closure identity for truncations along a sequence approaching `c` from above. -/
theorem closure_epigraph_truncation_eq_closure_iUnion [TopologicalSpace E] {f : E → ℝ} {c : ℝ}
    {r : ℕ → ℝ} (hcr : ∀ n : ℕ, c ≤ r n) (htend : Tendsto r atTop (𝓝 c)) :
    closure (epigraph (truncation c f)) = closure (⋃ n : ℕ, epigraph (truncation (r n) f)) := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (iUnion_subset fun n ↦ epigraph_truncation_anti (hcr n) f))
  rintro ⟨x, y⟩ hxy; simp only [mem_epigraph_iff, truncation_apply, max_le_iff] at hxy
  rcases hxy.1.lt_or_eq with hcy | rfl
  · obtain ⟨n, hn⟩ := (htend.eventually (eventually_lt_nhds hcy)).exists
    exact subset_closure (mem_iUnion.2 ⟨n, by simp [truncation_apply, hn.le, hxy.2]⟩)
  · refine mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds htend)
      (Eventually.of_forall fun n ↦ mem_iUnion.2 ⟨n, ?_⟩)
    simp [truncation_apply, hxy.2.trans (hcr n)]

/-- Specialization of `closure_epigraph_truncation_eq_closure_iUnion` to `scl f = (c : EReal)`
and an antitone sequence `r` converging to `c`. -/
theorem closure_epigraph_truncation_scl_eq_closure_iUnion [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} {c : ℝ} (hc : scl f = (c : EReal))
    {r : ℕ → ℝ} (hanti : Antitone r) (htend : Tendsto r atTop (𝓝 c)) :
    closure (epigraph (truncationAt (scl f) f)) =
      closure (⋃ n : ℕ, epigraph (truncation (r n) f)) := by
  rw [truncationAt_scl_eq_truncation hc]
  exact closure_epigraph_truncation_eq_closure_iUnion
    (fun n ↦ le_of_tendsto htend (eventually_atTop.2 ⟨n, fun m hnm ↦ hanti hnm⟩)) htend

/-- If `r : ℕ → ℝ` is antitone and every `truncation (r n) f` is convex on `Set.univ`, then
`closure (⋃ n, epigraph (truncation (r n) f))` is convex. -/
theorem convex_closure_iUnion_epigraph_truncation [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] {f : E → ℝ} {r : ℕ → ℝ}
    (hanti : Antitone r) (hconv : ∀ n : ℕ, ConvexOn ℝ Set.univ (truncation (r n) f)) :
    Convex ℝ (closure (⋃ n : ℕ, epigraph (truncation (r n) f))) := by
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ epigraph (truncation (r n) f)) := fun i j ↦
    ⟨max i j, epigraph_truncation_anti (hanti (le_max_left i j)) f,
      epigraph_truncation_anti (hanti (le_max_right i j)) f⟩
  have hU : Convex ℝ (⋃ n : ℕ, epigraph (truncation (r n) f)) :=
    hdir.convex_iUnion fun n ↦ convex_epigraph_iff.2 (hconv n)
  exact fun x hx y hy a b ha hb hab ↦ map_mem_closure₂ (f := fun p q : E × ℝ ↦ a • p + b • q)
    ((continuous_fst.const_smul a).add (continuous_snd.const_smul b)) hx hy
    fun p hp q hq ↦ hU hp hq ha hb hab

/-- If `f` is lower semicontinuous and `scl f = (c : EReal)`, `truncation c f` is convex. -/
theorem convexOn_truncation_of_scl_eq_coe [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {f : E → ℝ} (hlsc : LowerSemicontinuous f) {c : ℝ}
    (hc : scl f = (c : EReal)) : ConvexOn ℝ Set.univ (truncation c f) := by
  let r : ℕ → ℝ := fun n ↦ c + 1 / (n + 1 : ℝ)
  have hcr : ∀ n : ℕ, c ≤ r n := fun n ↦ by
    dsimp [r]; linarith [show 0 ≤ 1 / (n + 1 : ℝ) by positivity]
  have hanti : Antitone r := fun i j hij ↦ by dsimp [r]; gcongr
  have htend : Tendsto r atTop (𝓝 c) := by
    have h0 := (tendsto_const_nhds (x := c)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h0
  have hlsc_t : LowerSemicontinuous (truncation c f) := lowerSemicontinuous_const.sup hlsc
  rw [← convex_epigraph_iff, ← (isClosed_epigraph_iff.2 hlsc_t).closure_eq,
    closure_epigraph_truncation_eq_closure_iUnion hcr htend]
  exact convex_closure_iUnion_epigraph_truncation hanti fun n ↦
    (convexOn_truncation_of_scl_lt (hc ▸ EReal.coe_lt_coe_iff.2
      (by dsimp [r]; linarith [show 0 < 1 / (n + 1 : ℝ) by positivity]))).2

/-- If `f` is truncated convex and lower semicontinuous, `truncationAt (scl f) f` is convex. -/
theorem convexOn_truncationAt_scl [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {f : E → ℝ} (htc : IsTruncatedConvex f)
    (hlsc : LowerSemicontinuous f) : ConvexOn ℝ Set.univ (truncationAt (scl f) f) := by
  have htop : scl f ≠ ⊤ := (isTruncatedConvex_iff_scl_lt_top.1 htc).ne
  rcases eq_or_ne (scl f) ⊥ with hbot | hbot
  · rw [hbot, truncationAt_bot, ← convex_epigraph_iff, ← (isClosed_epigraph_iff.2 hlsc).closure_eq]
    have hUnion : epigraph f = ⋃ n : ℕ, epigraph (truncation (-(n : ℝ)) f) := by
      refine Subset.antisymm ?_ (iUnion_subset fun n p hp ↦ (le_truncation_self _ _ _).trans hp)
      rintro ⟨x, y⟩ (hxy : f x ≤ y); obtain ⟨n, hn⟩ := exists_nat_gt (-y)
      exact mem_iUnion.2 ⟨n, by simp [truncation_apply, max_le_iff, hxy]; linarith⟩
    rw [hUnion]
    exact convex_closure_iUnion_epigraph_truncation
      (fun i j hij ↦ by simpa using Nat.cast_le (α := ℝ).2 hij) fun n ↦
      (convexOn_truncation_of_scl_lt (hbot ▸ EReal.bot_lt_coe (-(n : ℝ)))).2
  · lift scl f to ℝ using ⟨htop, hbot⟩ with c hc
    rw [truncationAt_coe]; exact convexOn_truncation_of_scl_eq_coe hlsc hc.symm

/-- If `f` attains a global minimum on `Set.univ` at `x₀`, `infVal f = (f x₀ : EReal)`. -/
theorem infVal_eq_coe_of_isMinOn {f : E → ℝ} {x₀ : E} (hmin : IsMinOn f Set.univ x₀) :
    BddBelow (Set.range f) ∧ infVal f = (f x₀ : EReal) :=
  ⟨⟨f x₀, by rintro _ ⟨x, rfl⟩; exact hmin (mem_univ x)⟩, le_antisymm (infVal_le_coe f x₀)
    (le_infVal_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (hmin (mem_univ x)))⟩

end Epigraph

section NormCoercive

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A function `f : E → ℝ` is norm coercive when `f x → +∞` as `‖x‖ → +∞`. -/
def IsNormCoercive (f : E → ℝ) : Prop := Tendsto f (comap norm atTop) atTop

theorem isNormCoercive_def (f : E → ℝ) :
    IsNormCoercive f ↔ Tendsto f (comap norm atTop) atTop := Iff.rfl

@[simp, grind =]
theorem isNormCoercive_iff {f : E → ℝ} :
    IsNormCoercive f ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ f x := by
  rw [isNormCoercive_def, (atTop_basis.comap norm).tendsto_iff atTop_basis]; simp

/-- Every sublevel set `{x | f x ≤ M}` of a norm-coercive function is bounded. -/
theorem IsNormCoercive.isBounded_sublevel {f : E → ℝ} (hf : IsNormCoercive f) (M : ℝ) :
    Bornology.IsBounded {x : E | f x ≤ M} := by
  obtain ⟨R, hR⟩ := isNormCoercive_iff.1 hf (M + 1)
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨R, fun x (hx : f x ≤ M) ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra! hgt; linarith [hR x hgt.le]

end NormCoercive

section NormCoerciveFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, sublevel sets of lower semicontinuous norm-coercive
functions are compact. -/
theorem IsNormCoercive.isCompact_sublevel {f : E → ℝ} (hf : IsNormCoercive f)
    (hlsc : LowerSemicontinuous f) (M : ℝ) : IsCompact {x : E | f x ≤ M} :=
  Metric.isCompact_of_isClosed_isBounded (hlsc.isClosed_preimage M) (hf.isBounded_sublevel M)

/-- Weierstrass global minimum attainment for lower semicontinuous norm-coercive functions. -/
theorem IsNormCoercive.exists_isMinOn_univ {f : E → ℝ} (hf : IsNormCoercive f)
    (hlsc : LowerSemicontinuous f) : ∃ x₀ : E, IsMinOn f Set.univ x₀ := by
  obtain ⟨x₀, hx₀K, hx₀min⟩ := (hlsc.lowerSemicontinuousOn {x : E | f x ≤ f 0}).exists_isMinOn
    ⟨0, show f 0 ≤ f 0 from le_rfl⟩ (hf.isCompact_sublevel hlsc (f 0))
  exact ⟨x₀, fun x _ ↦ if hxK : f x ≤ f 0 then hx₀min hxK else hx₀K.trans (le_of_not_ge hxK)⟩

end NormCoerciveFiniteDimensional

/-! ### Differential and Hessian invariants -/

section DeviationFromQuasiconvexity

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- Deviation from quasiconvexity: if `f` is truncated quasiconvex but not globally quasiconvex,
`sql f` is a finite real number `s` and every `(s - ε, s)` (`ε > 0`) contains a level `y` with
nonconvex sublevel set `{x | f x ≤ y}`. -/
theorem exists_sql_eq_coe_and_not_convex_sublevel {f : G → ℝ}
    (hnotqc : ¬ QuasiconvexOn ℝ Set.univ f) (htqc : IsTruncatedQuasiconvex f) :
    ∃ s : ℝ, sql f = (s : EReal) ∧
      ∀ ε : ℝ, 0 < ε → ∃ y ∈ Set.Ioo (s - ε) s, ¬ Convex ℝ {x : G | f x ≤ y} := by
  have htop : sql f ≠ ⊤ := (isTruncatedQuasiconvex_iff_sql_lt_top.1 htqc).ne
  have hbot : sql f ≠ ⊥ := fun hb ↦ hnotqc <| by
    simpa [hb] using quasiconvexOn_truncationAt_sql htqc
  lift sql f to ℝ using ⟨htop, hbot⟩ with c hc
  have hs' : sql f = (c : EReal) := hc.symm
  refine ⟨c, rfl, fun ε hε ↦ ?_⟩; by_contra! hall
  have hconv_all : ∀ r : ℝ, c - ε / 2 ≤ r → Convex ℝ {x : G | f x ≤ r} := fun r hr ↦
    (lt_or_ge r c).elim (fun hrs ↦ hall r ⟨by linarith, hrs⟩) fun hsr ↦
      convex_sublevel_of_sql_le (hs'.le.trans (EReal.coe_le_coe_iff.2 hsr))
  have hinf_lt : infVal f < (c : EReal) := by
    refine lt_of_le_of_ne (hs' ▸ infVal_le_sql f) fun hinf_eq ↦ hnotqc fun r ↦ ?_
    rcases lt_or_ge r c with hrs | hsr
    · have hemp : {x : G | x ∈ Set.univ ∧ f x ≤ r} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false, not_le]
        exact hrs.trans_le (EReal.coe_le_coe_iff.1 (hinf_eq ▸ infVal_le_coe f x))
      rw [hemp]; exact convex_empty
    · simpa using convex_sublevel_of_sql_le (hs'.le.trans (EReal.coe_le_coe_iff.2 hsr))
  obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hinf_lt
  let q := max q₀ (c - ε / 2)
  have hq_inf : infVal f ≤ (q : EReal) := hq₀_gt.le.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))
  have hle : sql f ≤ (q : EReal) := sql_le_of_quasiconvexOn hq_inf fun r hqr ↦
    (quasiconvexOn_truncation_iff r f).2 fun t hrt ↦
      hconv_all t ((le_max_right _ _).trans (hqr.trans hrt))
  linarith [max_lt (EReal.coe_lt_coe_iff.1 hq₀_lt) (by linarith : c - ε / 2 < c),
    EReal.coe_le_coe_iff.1 (hs' ▸ hle)]

end DeviationFromQuasiconvexity

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The critical set `C(f) = {x : E | gradient f x = 0}`. -/
def criticalSet (f : E → ℝ) : Set E := {x : E | gradient f x = 0}

theorem criticalSet_def (f : E → ℝ) : criticalSet f = {x : E | gradient f x = 0} := (rfl)

@[simp, grind =]
theorem mem_criticalSet_iff {f : E → ℝ} {x : E} : x ∈ criticalSet f ↔ gradient f x = 0 := Iff.rfl

theorem mem_criticalSet_iff_fderiv_eq_zero {f : E → ℝ} {x : E} :
    x ∈ criticalSet f ↔ fderiv ℝ f x = 0 := TauCeti.gradient_eq_zero_iff

/-- A real number `c` is a regular value of `f` when `gradient f x ≠ 0` whenever `f x = c`. -/
def IsRegularValue (f : E → ℝ) (c : ℝ) : Prop := ∀ x : E, f x = c → gradient f x ≠ 0

theorem isRegularValue_def (f : E → ℝ) (c : ℝ) :
    IsRegularValue f c ↔ ∀ x : E, f x = c → gradient f x ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isRegularValue_iff {f : E → ℝ} {c : ℝ} :
    IsRegularValue f c ↔ Disjoint (f ⁻¹' {c}) (criticalSet f) := by
  simp [isRegularValue_def, Set.disjoint_left]

/-- The region `Hess⁺(f)` where `TauCeti.hessianOperator f x` is strictly positive definite. -/
def hessPosSet (f : E → ℝ) : Set E :=
  {x : E | ∀ v : E, v ≠ 0 → 0 < ⟪TauCeti.hessianOperator f x v, v⟫_ℝ}

theorem hessPosSet_def (f : E → ℝ) :
    hessPosSet f = {x : E | ∀ v : E, v ≠ 0 → 0 < ⟪TauCeti.hessianOperator f x v, v⟫_ℝ} := (rfl)

@[simp, grind =]
theorem mem_hessPosSet_iff {f : E → ℝ} {x : E} :
    x ∈ hessPosSet f ↔ ∀ v : E, v ≠ 0 → 0 < ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := Iff.rfl

/-- The region `Hess₀⁺(f)` where `TauCeti.hessianOperator f x` has nonnegative quadratic form. -/
def hessNonnegSet (f : E → ℝ) : Set E :=
  {x : E | ∀ v : E, 0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ}

theorem hessNonnegSet_def (f : E → ℝ) :
    hessNonnegSet f = {x : E | ∀ v : E, 0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ} := (rfl)

@[simp, grind =]
theorem mem_hessNonnegSet_iff {f : E → ℝ} {x : E} :
    x ∈ hessNonnegSet f ↔ ∀ v : E, 0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := Iff.rfl

theorem hessPosSet_subset_hessNonnegSet (f : E → ℝ) : hessPosSet f ⊆ hessNonnegSet f :=
  fun _ hx v ↦ (eq_or_ne v 0).elim (fun h ↦ by simp [h]) fun hv ↦ (hx v hv).le

/-- Extended-real supremum `h_max(f)` of `f` on `Set.univ \ hessPosSet f`. -/
noncomputable def hMax (f : E → ℝ) : EReal :=
  sSup ((fun x : E ↦ (f x : EReal)) '' (Set.univ \ hessPosSet f))

theorem hMax_def (f : E → ℝ) :
    hMax f = sSup ((fun x : E ↦ (f x : EReal)) '' (Set.univ \ hessPosSet f)) := (rfl)

/-- Extended-real supremum `ν_max(f)` of `f` on `criticalSet f`. -/
noncomputable def nuMax (f : E → ℝ) : EReal :=
  sSup ((fun x : E ↦ (f x : EReal)) '' criticalSet f)

theorem nuMax_def (f : E → ℝ) :
    nuMax f = sSup ((fun x : E ↦ (f x : EReal)) '' criticalSet f) := (rfl)

theorem coe_le_hMax_of_notMem_hessPosSet {f : E → ℝ} {x : E} (hx : x ∉ hessPosSet f) :
    (f x : EReal) ≤ hMax f := le_sSup ⟨x, ⟨mem_univ x, hx⟩, rfl⟩

theorem coe_le_nuMax_of_mem_criticalSet {f : E → ℝ} {x : E} (hx : x ∈ criticalSet f) :
    (f x : EReal) ≤ nuMax f := le_sSup ⟨x, hx, rfl⟩

/-- Every point `x` with `hMax f < (f x : EReal)` lies in `hessPosSet f`. -/
theorem setOf_hMax_lt_subset_hessPosSet (f : E → ℝ) :
    {x : E | hMax f < (f x : EReal)} ⊆ hessPosSet f :=
  fun _ hx ↦ by_contra fun hx_not ↦ hx.not_ge (coe_le_hMax_of_notMem_hessPosSet hx_not)

/-- For a `C²` function `f`, `{x | scl f < f x} ⊆ hessNonnegSet f`. -/
theorem setOf_scl_lt_subset_hessNonnegSet {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    {x : E | scl f < (f x : EReal)} ⊆ hessNonnegSet f := by
  intro x (hx : scl f < (f x : EReal))
  obtain ⟨r, hsr, hrx⟩ := EReal.lt_iff_exists_real_btwn.1 hx
  have hconv_r : ConvexOn ℝ Set.univ (truncation r f) := (convexOn_truncation_of_scl_lt hsr).2
  have heq : f =ᶠ[𝓝 x] truncation r f := by
    filter_upwards [(isOpen_lt continuous_const hf.continuous).mem_nhds
      (EReal.coe_lt_coe_iff.1 hrx)] with y (hy : r < f y)
    simp [truncation_apply, max_eq_right hy.le]
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (truncation r f) y := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    exact ((hf.contDiffAt (x := y)).differentiableAt (by norm_num)).congr_of_eventuallyEq hy.symm
  have hH : HasFDerivAt (∇ (truncation r f)) (TauCeti.hessianOperator f x) x :=
    ((hf.contDiffAt (x := x)).hasFDerivAt_gradient).congr_of_eventuallyEq heq.symm.gradient
  exact fun v ↦ (hconv_r.isPositive_of_hasFDerivAt_gradient univ_mem hd hH).inner_nonneg_left v

/-- Deviation from convexity for `C²` functions: if `f` is `C²`, truncated convex, and not
globally convex, `scl f` is a finite real `s`, and for every `z > s`, `{x | f x ≤ z}` is convex
while `f` is not convex on `{x | f x ≤ z}`. -/
theorem exists_scl_eq_coe_and_not_convexOn_sublevel {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hnotc : ¬ ConvexOn ℝ Set.univ f) (htc : IsTruncatedConvex f) :
    ∃ s : ℝ, scl f = (s : EReal) ∧
      (∀ z : ℝ, s < z → Convex ℝ {x : E | f x ≤ z} ∧ ¬ ConvexOn ℝ {x : E | f x ≤ z} f) ∧
      (∀ ε : ℝ, 0 < ε → ∃ z ∈ Set.Ioo s (s + ε),
        Convex ℝ {x : E | f x ≤ z} ∧ ¬ ConvexOn ℝ {x : E | f x ≤ z} f) := by
  have htop : scl f ≠ ⊤ := (isTruncatedConvex_iff_scl_lt_top.1 htc).ne
  have hbot : scl f ≠ ⊥ := fun hb ↦ hnotc <| by
    simpa [hb] using convexOn_truncationAt_scl htc hf.continuous.lowerSemicontinuous
  lift scl f to ℝ using ⟨htop, hbot⟩ with c hc
  have hs' : scl f = (c : EReal) := hc.symm
  have hmain : ∀ z : ℝ, c < z → Convex ℝ {x : E | f x ≤ z} ∧ ¬ ConvexOn ℝ {x : E | f x ≤ z} f := by
    intro z hsz
    refine ⟨convex_sublevel_of_sql_lt ((sql_le_scl f).trans_lt (hs' ▸ EReal.coe_lt_coe_iff.2 hsz)),
      fun hconv_z ↦ hnotc ?_⟩
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun x _ ↦ (hf.contDiffAt (x := x)).differentiableAt (by norm_num))
      (fun x _ ↦ (hf.contDiffAt (x := x)).hasFDerivAt_gradient) fun x _ v ↦ ?_
    rcases lt_or_ge (f x) z with hfxz | hzfx
    · have hnhds : {y : E | f y ≤ z} ∈ 𝓝 x :=
        Filter.mem_of_superset ((isOpen_lt hf.continuous continuous_const).mem_nhds hfxz)
          fun y (hy : f y < z) ↦ hy.le
      exact (hconv_z.isPositive_of_hasFDerivAt_gradient hnhds
        (Eventually.of_forall fun y ↦ (hf.contDiffAt (x := y)).differentiableAt (by norm_num))
        (hf.contDiffAt (x := x)).hasFDerivAt_gradient).inner_nonneg_left v
    · exact setOf_scl_lt_subset_hessNonnegSet hf
        (hs' ▸ EReal.coe_lt_coe_iff.2 (hsz.trans_le hzfx)) v
  exact ⟨c, rfl, hmain, fun ε hε ↦
    ⟨c + ε / 2, ⟨by linarith, by linarith⟩, hmain (c + ε / 2) (by linarith)⟩⟩

end HilbertSpace

section EuclideanHessianMatrix

/-- The `n × n` Hessian matrix of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`. -/
noncomputable def hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap

theorem hessianMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : hessianMatrix f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (TauCeti.hessianOperator f x).toLinearMap := (rfl)

/-- Entry formula for `hessianMatrix f x` via the second Fréchet derivative. -/
theorem hessianMatrix_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ j)
        (EuclideanSpace.basisFun (Fin n) ℝ i) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_hessianOperator_apply f x i j

/-- At a `C²` point `x`, `hessianMatrix f x` is symmetric. -/
theorem isSymm_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) : (hessianMatrix f x).IsSymm := by
  have hsymm : (TauCeti.hessianOperator f x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hf.isSelfAdjoint_hessianOperator
  exact Matrix.isHermitian_iff_isSymm.1
    ((LinearMap.isHermitian_toMatrix_iff (EuclideanSpace.basisFun (Fin n) ℝ)).2 hsymm)

/-- At a `C²` point `x`, `x ∈ hessNonnegSet f ↔ (hessianMatrix f x).PosSemidef`. -/
theorem mem_hessNonnegSet_iff_posSemidef_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    x ∈ hessNonnegSet f ↔ (hessianMatrix f x).PosSemidef := by
  have hsymm : (TauCeti.hessianOperator f x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hf.isSelfAdjoint_hessianOperator
  rw [hessianMatrix_def, LinearMap.posSemidef_toMatrix_iff (EuclideanSpace.basisFun (Fin n) ℝ),
    LinearMap.isPositive_iff]
  exact ⟨fun hx ↦ ⟨hsymm, hx⟩, fun h ↦ h.2⟩

/-- At a `C²` point `x`, `x ∈ hessPosSet f ↔ (hessianMatrix f x).PosDef`. -/
theorem mem_hessPosSet_iff_posDef_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    x ∈ hessPosSet f ↔ (hessianMatrix f x).PosDef := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hherm : (hessianMatrix f x).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.2 (isSymm_hessianMatrix hf)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hquad : ∀ w : Fin n → ℝ, star w ⬝ᵥ (hessianMatrix f x *ᵥ w) =
      ⟪TauCeti.hessianOperator f x (WithLp.toLp 2 w), WithLp.toLp 2 w⟫_ℝ := fun w ↦ by
    have hbw : (b.toBasis.repr (WithLp.toLp 2 w) : Fin n → ℝ) = w := by
      ext j; simp [b, EuclideanSpace.basisFun_repr]
    have hrepr : b.repr (TauCeti.hessianOperator f x (WithLp.toLp 2 w)) =
        WithLp.toLp 2 (hessianMatrix f x *ᵥ w) := by
      ext i; simpa [hessianMatrix_def, b, EuclideanSpace.basisFun_repr, hbw] using (congrFun
        (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
          (TauCeti.hessianOperator f x).toLinearMap (WithLp.toLp 2 w)) i).symm
    have hbw2 : b.repr (WithLp.toLp 2 w) = WithLp.toLp 2 w := by
      ext j; simp [b, EuclideanSpace.basisFun_repr]
    rw [← b.repr.inner_map_map _ _, hrepr, hbw2, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, dotProduct_comm]
  refine ⟨fun hx ↦ ⟨hherm, fun w hw ↦ ?_⟩, fun h v hv ↦ ?_⟩
  · rw [hquad w]
    exact hx (WithLp.toLp 2 w) fun h0 ↦ hw (funext fun i ↦ congrArg (fun u ↦ u.ofLp i) h0)
  · have hpos := h.2 (fun h0 ↦ hv ((WithLp.ofLp_eq_zero 2).1 h0) : v.ofLp ≠ 0)
    rwa [hquad v.ofLp, WithLp.toLp_ofLp] at hpos

end EuclideanHessianMatrix

section FiniteDimensionalHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real Hilbert space, `hessPosSet f` is open whenever `f` is `C²`. -/
theorem isOpen_hessPosSet {f : E → ℝ} (hf : ContDiff ℝ 2 f) : IsOpen (hessPosSet f) := by
  rw [Metric.isOpen_iff]; intro x hx
  have hsymm : (TauCeti.hessianOperator f x : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (hf.contDiffAt (x := x)).isSelfAdjoint_hessianOperator
  have hpos : (TauCeti.hessianOperator f x : E →ₗ[ℝ] E).IsPositive :=
    (LinearMap.isPositive_iff _).2 ⟨hsymm, hessPosSet_subset_hessNonnegSet f hx⟩
  have hker : LinearMap.ker (TauCeti.hessianOperator f x : E →ₗ[ℝ] E) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v (hv : TauCeti.hessianOperator f x v = 0); by_contra hv0
    have hgt := hx v hv0; rw [hv, inner_zero_left] at hgt; exact lt_irrefl 0 hgt
  obtain ⟨c, hc_pos, hcoerc⟩ := hpos.exists_pos_mul_norm_sq_le_re_inner hker
  have hcontH := (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcontH.continuousAt (c / 2) (by linarith)
  refine ⟨δ, hδ_pos, fun y hy v hv ↦ ?_⟩
  have hnorm_lt : ‖TauCeti.hessianOperator f y - TauCeti.hessianOperator f x‖ < c / 2 := by
    simpa [dist_eq_norm] using hδ hy
  have hdiff_le : |⟪(TauCeti.hessianOperator f y - TauCeti.hessianOperator f x) v, v⟫_ℝ| ≤
      (c / 2) * ‖v‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)).trans
        (by linarith [mul_le_mul_of_nonneg_right hnorm_lt.le (mul_self_nonneg ‖v‖), sq ‖v‖])
  have hbase : c * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := by simpa using hcoerc v
  have hv_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hexp : ⟪TauCeti.hessianOperator f y v, v⟫_ℝ = ⟪TauCeti.hessianOperator f x v, v⟫_ℝ +
      ⟪(TauCeti.hessianOperator f y - TauCeti.hessianOperator f x) v, v⟫_ℝ := by
    rw [sub_apply, inner_sub_left]; ring
  nlinarith [(abs_le.1 hdiff_le).1]

/-- On a finite-dimensional real Hilbert space, if `f` is `C²` and `Set.univ \ hessPosSet f` is
bounded and nonempty, `f` attains its maximum on `Set.univ \ hessPosSet f`, realizing `hMax f`. -/
theorem exists_isMaxOn_compl_hessPosSet {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hbdd : Bornology.IsBounded (Set.univ \ hessPosSet f))
    (hne : (Set.univ \ hessPosSet f).Nonempty) :
    ∃ x₀ ∈ Set.univ \ hessPosSet f,
      IsMaxOn f (Set.univ \ hessPosSet f) x₀ ∧ hMax f = (f x₀ : EReal) := by
  have hclosed : IsClosed (Set.univ \ hessPosSet f) := by
    rw [Set.sdiff_eq_compl_inter, Set.inter_univ]; exact (isOpen_hessPosSet hf).isClosed_compl
  obtain ⟨x₀, hx₀, hmax⟩ := (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).exists_isMaxOn
    hne hf.continuous.continuousOn
  refine ⟨x₀, hx₀, hmax, le_antisymm ?_ (le_sSup ⟨x₀, hx₀, rfl⟩)⟩
  refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.2 (hmax hx)

end FiniteDimensionalHilbert

section AttainmentAndCounterexample

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private lemma mem_range_of_continuous_normCoercive {f : V → ℝ} (hf : Continuous f)
    (hcoerc : IsNormCoercive f) {s : EReal} (htop : s ≠ ⊤) (hlow : infVal f ≤ s)
    (hsub_eq : Subsingleton V → s = infVal f) : s ∈ Set.range (fun x : V ↦ (f x : EReal)) := by
  obtain ⟨x₀, hmin⟩ := hcoerc.exists_isMinOn_univ hf.lowerSemicontinuous
  have hinf : infVal f = (f x₀ : EReal) := (infVal_eq_coe_of_isMinOn hmin).2
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact ⟨x₀, hinf.symm.trans (hsub_eq hsub).symm⟩
  · have hlow' : (f x₀ : EReal) ≤ s := hinf ▸ hlow
    lift s to ℝ using ⟨htop, ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlow'⟩ with c hc
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨R, hR⟩ := isNormCoercive_iff.1 hcoerc c
    let x₁ : V := ((max R 0 + 1) / ‖v‖) • v
    have hx₁_norm : R ≤ ‖x₁‖ := by
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      rw [norm_smul_of_nonneg (div_nonneg (by positivity) hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
      linarith [le_max_left R 0]
    obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ x₀) (mem_univ x₁)
      hf.continuousOn ⟨EReal.coe_le_coe_iff.1 (hc ▸ hlow'), hR x₁ hx₁_norm⟩
    exact ⟨x, congrArg Real.toEReal hx⟩

/-- Attainment of `sql f` for continuous norm-coercive truncated quasiconvex functions. -/
theorem sql_mem_range_of_continuous {f : V → ℝ} (hf : Continuous f) (hcoerc : IsNormCoercive f)
    (htqc : IsTruncatedQuasiconvex f) : sql f ∈ Set.range (fun x : V ↦ (f x : EReal)) :=
  mem_range_of_continuous_normCoercive hf hcoerc (isTruncatedQuasiconvex_iff_sql_lt_top.1 htqc).ne
    (infVal_le_sql f) fun _ ↦ sql_eq_infVal_of_convexOn
      ((convexOn_const (f 0) convex_univ).congr fun x _ ↦ congrArg f (Subsingleton.elim 0 x))

/-- Attainment of `scl f` for continuous norm-coercive truncated convex functions. -/
theorem scl_mem_range_of_continuous {f : V → ℝ} (hf : Continuous f) (hcoerc : IsNormCoercive f)
    (htc : IsTruncatedConvex f) : scl f ∈ Set.range (fun x : V ↦ (f x : EReal)) :=
  mem_range_of_continuous_normCoercive hf hcoerc (isTruncatedConvex_iff_scl_lt_top.1 htc).ne
    ((infVal_le_sql f).trans (sql_le_scl f)) fun _ ↦ scl_eq_infVal_of_convexOn
      ((convexOn_const (f 0) convex_univ).congr fun x _ ↦ congrArg f (Subsingleton.elim 0 x))

/-- Comparison between `scl f` and `min f` for lower semicontinuous norm-coercive truncated convex
functions: either `scl f = min f` (`f` convex) or `min f < scl f < ⊤` (`f` nonconvex). -/
theorem scl_eq_or_lt_of_lowerSemicontinuous {f : V → ℝ} (hlsc : LowerSemicontinuous f)
    (hcoerc : IsNormCoercive f) (htc : IsTruncatedConvex f) :
    ∃ x₀ : V, IsMinOn f Set.univ x₀ ∧ infVal f = (f x₀ : EReal) ∧
      ((ConvexOn ℝ Set.univ f ∧ scl f = (f x₀ : EReal)) ∨
        (¬ ConvexOn ℝ Set.univ f ∧ (f x₀ : EReal) < scl f ∧ scl f < ⊤)) := by
  obtain ⟨x₀, hmin⟩ := hcoerc.exists_isMinOn_univ hlsc
  have hinf : infVal f = (f x₀ : EReal) := (infVal_eq_coe_of_isMinOn hmin).2
  have hlow : (f x₀ : EReal) ≤ scl f := hinf ▸ (infVal_le_sql f).trans (sql_le_scl f)
  refine ⟨x₀, hmin, hinf, ?_⟩
  by_cases hconv : ConvexOn ℝ Set.univ f
  · exact Or.inl ⟨hconv, (scl_eq_infVal_of_convexOn hconv).trans hinf⟩
  · refine Or.inr ⟨hconv, lt_of_le_of_ne hlow fun heq ↦ hconv ?_,
      isTruncatedConvex_iff_scl_lt_top.1 htc⟩
    exact (convexOn_truncation_of_scl_eq_coe hlsc heq.symm).congr fun x _ ↦
      max_eq_right (hmin (mem_univ x))

/-- Radial lower semicontinuous norm-coercive function on `EuclideanSpace ℝ (Fin 2)` defined by
`0` at `0`, `1 - ‖x‖` on `0 < ‖x‖ ≤ 1`, and `‖x‖ ^ 2` on `‖x‖ > 1`. -/
noncomputable def lscUnattainedSqlWitness (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = 0 then 0 else if ‖x‖ ≤ 1 then 1 - ‖x‖ else ‖x‖ ^ 2

/-- Verification that `lscUnattainedSqlWitness` is lower semicontinuous, norm coercive, and
truncated convex on `EuclideanSpace ℝ (Fin 2)`, with `infVal = 0`, `sql = scl = 1`, and
`1 ∉ Set.range lscUnattainedSqlWitness`. -/
theorem lscUnattainedSqlWitness_spec :
    LowerSemicontinuous lscUnattainedSqlWitness ∧ IsNormCoercive lscUnattainedSqlWitness ∧
      IsTruncatedConvex lscUnattainedSqlWitness ∧ IsTruncatedQuasiconvex lscUnattainedSqlWitness ∧
      infVal lscUnattainedSqlWitness = 0 ∧ sql lscUnattainedSqlWitness = 1 ∧
      scl lscUnattainedSqlWitness = 1 ∧ (1 : ℝ) ∉ Set.range lscUnattainedSqlWitness := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let g := lscUnattainedSqlWitness
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have hnorm_sq_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    simpa using convexOn_univ_dist_sq (0 : EuclideanSpace ℝ (Fin 2))
  have hlsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    rcases lt_or_ge y 0 with hy0 | hy0
    · have hemp : g ⁻¹' Set.Iic y = ∅ := by
        ext x; simp only [g, lscUnattainedSqlWitness, mem_preimage, mem_Iic, mem_empty_iff_false,
          iff_false]
        split_ifs <;> nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
      rw [hemp]; exact isClosed_empty
    · rcases lt_or_ge y 1 with hy1 | hy1
      · have hEq : g ⁻¹' Set.Iic y =
            ({0} : Set (EuclideanSpace ℝ (Fin 2))) ∪ ({x | 1 - y ≤ ‖x‖} ∩ {x | ‖x‖ ≤ 1}) := by
          ext x; simp only [g, lscUnattainedSqlWitness, mem_preimage, mem_Iic, mem_union,
            mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
          split_ifs with hx0 hx1
          · simp [hx0, hy0]
          · simp only [hx0, hx1, and_true, false_or]; constructor <;> intro <;> linarith
          · simp only [hx0, hx1, and_false, or_false, iff_false, not_le]
            nlinarith [lt_of_not_ge hx1]
        rw [hEq]; exact isClosed_singleton.union
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
      · have hEq : g ⁻¹' Set.Iic y = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ y} := by
          ext x; simp only [g, lscUnattainedSqlWitness, mem_preimage, mem_Iic, mem_ofPred_eq]
          split_ifs with hx0 hx1
          · simp [hx0, zero_le_one.trans hy1]
          · exact ⟨fun _ ↦ (by nlinarith [norm_nonneg x] : ‖x‖ ^ 2 ≤ 1).trans hy1,
              fun _ ↦ by linarith [norm_nonneg x]⟩
          · rfl
        rw [hEq]; exact isClosed_le (continuous_norm.pow 2) continuous_const
  have hcoerc : IsNormCoercive g := by
    rw [isNormCoercive_iff]; intro M; refine ⟨max 2 (max M 0), fun x hx ↦ ?_⟩
    have hx2 : 2 ≤ ‖x‖ := (le_max_left _ _).trans hx
    have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx2; linarith
    change (if x = 0 then 0 else if ‖x‖ ≤ 1 then 1 - ‖x‖ else ‖x‖ ^ 2) ≥ M
    rw [ite_eq_right hx0, ite_eq_right (by linarith : ¬ ‖x‖ ≤ 1)]
    nlinarith [(le_max_right _ _).trans hx, le_max_left M 0]
  have hinf : infVal g = 0 := by
    refine le_antisymm (by simpa [g, lscUnattainedSqlWitness] using infVal_le_coe g 0) ?_
    rw [le_infVal_iff]; intro x; apply EReal.coe_nonneg.2
    change 0 ≤ if x = 0 then 0 else if ‖x‖ ≤ 1 then 1 - ‖x‖ else ‖x‖ ^ 2
    split_ifs <;> nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
  have htrunc_ge_one : ∀ r : ℝ, 1 ≤ r → ConvexOn ℝ Set.univ (truncation r g) := fun r hr ↦ by
    refine (convexOn_truncation_of_convexOn hnorm_sq_conv r).congr fun x _ ↦ ?_
    change max r (‖x‖ ^ 2) = max r (if x = 0 then 0 else if ‖x‖ ≤ 1 then 1 - ‖x‖ else ‖x‖ ^ 2)
    split_ifs with hx0 hx1
    · subst hx0; simp [max_eq_left (zero_le_one.trans hr)]
    · rw [max_eq_left ((by nlinarith [norm_nonneg x] : ‖x‖ ^ 2 ≤ 1).trans hr),
        max_eq_left (by linarith [norm_nonneg x])]
    · rfl
  have htc : IsTruncatedConvex g := ⟨1, hinf ▸ EReal.coe_nonneg.2 zero_le_one, htrunc_ge_one⟩
  have hscl_le : scl g ≤ 1 :=
    scl_le_of_convexOn (hinf ▸ EReal.coe_nonneg.2 zero_le_one) htrunc_ge_one
  have hsql_ge : (1 : EReal) ≤ sql g := by
    by_contra! hlt; obtain ⟨q, hq_gt, hq_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    let r : ℝ := max q (1 / 2)
    have hr1 : r < 1 := max_lt (EReal.coe_lt_coe_iff.1 hq_lt) (by norm_num)
    have hr_ge : 1 / 2 ≤ r := le_max_right _ _
    have hsub := convex_sublevel_of_sql_lt
      (hq_gt.trans_le (EReal.coe_le_coe_iff.2 (le_max_left q (1 / 2))))
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {x | g x ≤ r} := by
      change (if (0 : EuclideanSpace ℝ (Fin 2)) = 0 then 0 else _) ≤ r; simp; linarith
    have he₀_mem : e₀ ∈ {x | g x ≤ r} := by
      change (if e₀ = 0 then 0 else if ‖e₀‖ ≤ 1 then 1 - ‖e₀‖ else ‖e₀‖ ^ 2) ≤ r
      rw [ite_eq_right he₀_ne, he₀_norm]; norm_num; linarith
    let t : ℝ := (1 - r) / 2
    have hmid := hsub h0_mem he₀_mem (a := 1 - t) (b := t) (by dsimp [t]; linarith)
      (by dsimp [t]; linarith) (by ring)
    simp only [smul_zero, zero_add] at hmid
    have hte₀_norm : ‖t • e₀‖ = t := by
      rw [norm_smul_of_nonneg (by dsimp [t]; linarith), he₀_norm, mul_one]
    have hte₀_ne : t • e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hte₀_norm; dsimp [t] at *; linarith
    change (if t • e₀ = 0 then 0 else if ‖t • e₀‖ ≤ 1 then 1 - ‖t • e₀‖ else ‖t • e₀‖ ^ 2) ≤ r
      at hmid
    rw [ite_eq_right hte₀_ne, hte₀_norm, ite_eq_left (by dsimp [t]; linarith)] at hmid
    dsimp [t] at hmid; linarith
  have hsql_eq : sql g = 1 := le_antisymm ((sql_le_scl g).trans hscl_le) hsql_ge
  have hscl_eq : scl g = 1 := le_antisymm hscl_le (hsql_ge.trans (sql_le_scl g))
  refine ⟨hlsc, hcoerc, htc, htc.isTruncatedQuasiconvex, hinf, hsql_eq, hscl_eq, fun ⟨x, hx⟩ ↦ ?_⟩
  change (if x = 0 then 0 else if ‖x‖ ≤ 1 then 1 - ‖x‖ else ‖x‖ ^ 2) = 1 at hx
  split_ifs at hx with hx0 hx1
  · norm_num at hx
  · linarith [norm_pos_iff.2 hx0]
  · nlinarith [lt_of_not_ge hx1]

end AttainmentAndCounterexample

/-! ### Subdifferential of `T_{scl(f)}(f)` (Proposition 2.2) -/

section RealSubdifferentialDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Real-function subdifferential wrapper into `TauCeti.subdifferential (innerₗ E)`. -/
noncomputable def realSubdifferential (u : E → ℝ) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (fun z : E ↦ (u z : EReal)) x

theorem realSubdifferential_def (u : E → ℝ) (x : E) : realSubdifferential u x =
    TauCeti.subdifferential (innerₗ E) (fun z : E ↦ (u z : EReal)) x := (rfl)

@[simp, grind =]
theorem mem_realSubdifferential_iff {u : E → ℝ} {x y : E} :
    y ∈ realSubdifferential u x ↔ ∀ x' : E, u x + ⟪x' - x, y⟫_ℝ ≤ u x' := by
  rw [realSubdifferential_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply]

/-- Strictly below a truncation threshold (`f x < c`), if `f` is continuous at `x`, the
subdifferential of `truncation c f` at `x` is `{0}`. -/
theorem subdifferential_truncation_of_gt {f : E → ℝ} {c : ℝ} {x : E} (hcont : ContinuousAt f x)
    (hx : f x < c) : realSubdifferential (truncation c f) x = {0} := by
  ext y; simp only [mem_realSubdifferential_iff, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy x' ↦ by subst hy; simp [truncation_apply, max_eq_left hx.le]⟩
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.1 (hcont.eventually (eventually_lt_nhds hx))
  by_contra hy0
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  let z : E := x + ((δ / 2) / ‖y‖) • y
  have hz_dist : dist z x < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg (by positivity),
      div_mul_cancel₀ _ hy_pos.ne']
    linarith
  have hineq := hy z
  simp only [truncation_apply, max_eq_left hx.le, max_eq_left (hδ hz_dist).le] at hineq
  have hinner : ⟪z - x, y⟫_ℝ = (δ / 2) * ‖y‖ := by
    have : ‖y‖ ≠ 0 := hy_pos.ne'
    simp only [z, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [hinner] at hineq; nlinarith

end RealSubdifferentialDefs

section SubdifferentialCompleteSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma tendsto_quotient_ray {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x v : E) :
    Tendsto (fun s : ℝ ↦ (f (x + s • v) - f x) / s) (𝓝[>] 0) (𝓝 ⟪v, ∇ f x⟫_ℝ) := by
  let γ : ℝ → E := fun s ↦ x + s • v
  have h1 : HasFDerivAt f (toDual ℝ E (∇ f x)) (γ 0) := by
    simpa [γ, hasGradientAt_iff_hasFDerivAt] using
      ((hf.contDiffAt (x := x)).differentiableAt one_ne_zero).hasGradientAt
  have hcomp : HasDerivAt (f ∘ γ) ⟪v, ∇ f x⟫_ℝ 0 := by
    simpa [toDual_apply_apply, real_inner_comm] using
      h1.comp_hasDerivAt 0 (by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  exact hcomp.tendsto_slope_zero_right.congr fun s ↦ by
    simp [Function.comp_apply, γ, smul_eq_mul, div_eq_inv_mul]

/-- Above `scl f = (c : EReal)` (`c < f x`), if `f` is `C¹`, the subdifferential of
`truncation c f` at `x` is `{∇ f x}`. -/
theorem subdifferential_truncation_of_lt {f : E → ℝ} (hf : ContDiff ℝ 1 f) {c : ℝ}
    (hc : scl f = (c : EReal)) {x : E} (hx : c < f x) :
    realSubdifferential (truncation c f) x = {∇ f x} := by
  have hconv := convexOn_truncation_of_scl_eq_coe hf.continuous.lowerSemicontinuous hc
  have heq : f =ᶠ[𝓝 x] truncation c f := by
    filter_upwards [(isOpen_lt continuous_const hf.continuous).mem_nhds hx] with z (hz : c < f z)
    simp [truncation_apply, max_eq_right hz.le]
  have hdiff' : DifferentiableAt ℝ (fun x' : E ↦ (truncation c f x' : EReal).toReal) x := by
    simpa only [EReal.toReal_coe] using
      ((hf.contDiffAt (x := x)).differentiableAt one_ne_zero).congr_of_eventuallyEq heq.symm
  have hgrad_eq : ∇ (truncation c f) x = ∇ f x := heq.symm.gradient.self_of_nhds
  have hepi : Convex ℝ {p : E × ℝ | (truncation c f p.1 : EReal) ≤ p.2} := by
    simpa [EReal.coe_le_coe_iff] using hconv.convex_epigraph
  ext y; simp only [mem_singleton_iff]; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · simpa only [EReal.toReal_coe, hgrad_eq] using
      (TauCeti.gradient_toReal_eq_of_mem_subdifferential hy
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hdiff').symm
  · subst hy; simpa only [realSubdifferential_def, EReal.toReal_coe, hgrad_eq] using
      TauCeti.gradient_toReal_mem_subdifferential (f := fun z : E ↦ (truncation c f z : EReal))
        hepi (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hdiff'

/-- On the `scl f = (c : EReal)` level set (`f x = c`), if `f` is `C¹`, the subdifferential of
`truncation c f` at `x` is `{t • ∇ f x | t ∈ [0, 1]}`. -/
theorem subdifferential_truncation_of_eq {f : E → ℝ} (hf : ContDiff ℝ 1 f) {c : ℝ}
    (hc : scl f = (c : EReal)) {x : E} (hx : f x = c) :
    realSubdifferential (truncation c f) x = (fun t : ℝ ↦ t • ∇ f x) '' Set.Icc 0 1 := by
  have hconv := convexOn_truncation_of_scl_eq_coe hf.continuous.lowerSemicontinuous hc
  have htx : truncation c f x = c := by simp [truncation_apply, hx]
  have h0_mem : (0 : E) ∈ realSubdifferential (truncation c f) x := by
    rw [mem_realSubdifferential_iff]; intro x'; simp [truncation_apply, hx]
  have h1_mem : ∇ f x ∈ realSubdifferential (truncation c f) x := by
    rw [mem_realSubdifferential_iff]; intro x'; rw [htx]
    have hlim : Tendsto (fun s : ℝ ↦ (f (x + s • (x' - x)) - c) / s)
        (𝓝[>] 0) (𝓝 ⟪x' - x, ∇ f x⟫_ℝ) := by simpa [hx] using tendsto_quotient_ray hf x (x' - x)
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (f (x + s • (x' - x)) - c) / s ≤ truncation c f x' - c := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s ⟨hs0, hs1⟩
      have hcomb := @hconv.2 x (mem_univ x) x' (mem_univ x') (1 - s) s
        (by linarith) hs0.le (by ring)
      have hpt : (1 - s) • x + s • x' = x + s • (x' - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hpt, htx] at hcomb
      have hle1 : f (x + s • (x' - x)) ≤ (1 - s) * c + s * truncation c f x' :=
        (le_truncation_self c f _).trans (by simpa [smul_eq_mul] using hcomb)
      rw [div_le_iff₀ hs0]; linarith
    linarith [le_of_tendsto hlim hev]
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · rw [mem_realSubdifferential_iff] at hy
    have hsupp : ∀ v : E, ⟪v, y⟫_ℝ ≤ max 0 ⟪v, ∇ f x⟫_ℝ := fun v ↦ by
      refine ge_of_tendsto
        (tendsto_const_nhds.max (by simpa [hx] using tendsto_quotient_ray hf x v)) ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hys := hy (x + s • v)
      rw [htx, add_sub_cancel_left, real_inner_smul_left, truncation_apply] at hys
      rcases le_or_gt (f (x + s • v)) c with hfc | hfc
      · rw [max_eq_left hfc] at hys; exact (by nlinarith : ⟪v, y⟫_ℝ ≤ 0).trans (le_max_left _ _)
      · rw [max_eq_right hfc.le] at hys
        exact (by rw [le_div_iff₀ hs]; linarith : ⟪v, y⟫_ℝ ≤ (f (x + s • v) - c) / s).trans
          (le_max_right _ _)
    rcases eq_or_ne (∇ f x) 0 with hg0 | hg0
    · have hyy := hsupp y
      rw [hg0, inner_zero_right, max_self, real_inner_self_eq_norm_sq] at hyy
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [norm_eq_zero.1 (by nlinarith [norm_nonneg y])]⟩
    · let g := ∇ f x; have hg_pos : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.2 hg0) 2
      let t : ℝ := ⟪y, g⟫_ℝ / ‖g‖ ^ 2; let w : E := y - t • g
      have hwg : ⟪w, g⟫_ℝ = 0 := by
        simp only [w, t, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        rw [div_mul_cancel₀ _ hg_pos.ne', sub_self]
      have hwy : ⟪w, y⟫_ℝ = ‖w‖ ^ 2 := by
        calc ⟪w, y⟫_ℝ = ⟪w, w + t • g⟫_ℝ := by simp [w]
          _ = ‖w‖ ^ 2 := by
            rw [inner_add_right, real_inner_smul_right, hwg, mul_zero, add_zero,
              real_inner_self_eq_norm_sq]
      have hw_le := hsupp w; rw [hwg, max_self, hwy] at hw_le
      have hy_eq : y = t • g := sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg w]))
      have h1 := hsupp g
      rw [hy_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, max_eq_right hg_pos.le] at h1
      have h2 := hsupp (-g)
      rw [hy_eq, inner_neg_left, inner_neg_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, max_eq_left (by linarith)] at h2
      exact ⟨t, ⟨by nlinarith, by nlinarith⟩, hy_eq.symm⟩
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simpa [realSubdifferential_def] using TauCeti.convex_subdifferential (innerₗ E)
      (fun z : E ↦ (truncation c f z : EReal)) x h0_mem h1_mem
      (a := (1 : ℝ) - t) (b := t) (by linarith) ht0 (by ring)

/-- If `scl f = (c : EReal)` is a regular value of a `C¹` function `f`, then at every `x` with
`f x = c`, `realSubdifferential (truncation c f) x` is nontrivial and `truncation c f` is not
differentiable at `x`. -/
theorem subdifferential_truncation_nontrivial_of_isRegularValue {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {c : ℝ} (hc : scl f = (c : EReal)) (hreg : IsRegularValue f c) {x : E} (hx : f x = c) :
    (realSubdifferential (truncation c f) x).Nontrivial ∧
      ¬ DifferentiableAt ℝ (truncation c f) x := by
  have hg_ne : ∇ f x ≠ 0 := hreg x hx
  have hEq := subdifferential_truncation_of_eq hf hc hx
  have h0 : (0 : E) ∈ realSubdifferential (truncation c f) x :=
    hEq ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ _⟩
  have h1 : ∇ f x ∈ realSubdifferential (truncation c f) x :=
    hEq ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ _⟩
  refine ⟨⟨0, h0, ∇ f x, h1, hg_ne.symm⟩, fun hdiff ↦ ?_⟩
  have hdiff' : DifferentiableAt ℝ (fun x' : E ↦ (truncation c f x' : EReal).toReal) x := by
    simpa only [EReal.toReal_coe] using hdiff
  have h0' := TauCeti.gradient_toReal_eq_of_mem_subdifferential h0
    (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hdiff'
  have h1' := TauCeti.gradient_toReal_eq_of_mem_subdifferential h1
    (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hdiff'
  exact hg_ne (h1'.symm.trans h0')

end SubdifferentialCompleteSpace

end Papers.arxiv_2603_03516
