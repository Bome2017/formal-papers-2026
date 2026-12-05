module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi, Felipe Lara, "Weakly
   Quasar-Convex Optimization", arXiv:2610.10927, https://arxiv.org/abs/2610.10927v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi and Felipe Lara,
"Weakly Quasar-Convex Optimization", arXiv:2610.10927 (v1),
https://arxiv.org/abs/2610.10927v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_10927/README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Foundations and Core Definitions for Weakly Quasar-Convex Optimization

Core definitions, inner-product identities, generalized convexity hierarchy, proximal operators,
Moreau envelopes, proximal residuals, and linear convergence notions for weakly quasar-convex
optimization in real normed and inner product spaces.

## Main declarations

- `NonsmoothOptimization.inner_sub_sub_eq_half_norm_sq`,
  `NonsmoothOptimization.norm_affine_combo_sq`
- `NonsmoothOptimization.effectiveDom`, `NonsmoothOptimization.realEpigraph`,
  `NonsmoothOptimization.argminOn`, `NonsmoothOptimization.argminUniv`,
  `NonsmoothOptimization.zetaSublevelOn`, `NonsmoothOptimization.zetaSublevel`,
  `NonsmoothOptimization.erealZetaSublevelOn`, `NonsmoothOptimization.erealZetaSublevel`,
  `NonsmoothOptimization.HasLocalQuadraticGrowth`,
  `NonsmoothOptimization.HasERealLocalQuadraticGrowth`,
  `NonsmoothOptimization.HasERealGlobalQuadraticGrowth`,
  `NonsmoothOptimization.IsSpuriousStationaryPt`, `NonsmoothOptimization.IsClarkeCriticalPt`,
  `NonsmoothOptimization.exists_mem_clarkeGradSet_inner_eq`,
  `NonsmoothOptimization.toReal_clarkeDirDeriv_eq_sSup_clarkeGradSet`,
  `NonsmoothOptimization.HasRestrictedSecantIneqOn`
- `NonsmoothOptimization.IsWeaklyQuasarConvexOn`, `NonsmoothOptimization.IsWeaklyQuasarConvex`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvexOn`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex`, `NonsmoothOptimization.IsWeaklyStarConvexOn`,
  `NonsmoothOptimization.IsWeaklyStarConvex`, `NonsmoothOptimization.IsQuasarConvexOn`,
  `NonsmoothOptimization.IsQuasarConvex`, `NonsmoothOptimization.IsStarConvexFunOn`,
  `NonsmoothOptimization.IsStarConvexFun`, `NonsmoothOptimization.IsStronglyQuasarConvexOn`,
  `NonsmoothOptimization.IsStronglyQuasarConvex`,
  `NonsmoothOptimization.IsERealStronglyQuasarConvex`,
  `NonsmoothOptimization.IsStronglyStarConvexOn`, `NonsmoothOptimization.IsStronglyStarConvex`,
  `NonsmoothOptimization.IsERealStronglyStarConvex`, `NonsmoothOptimization.IsStarQuasiconvexOn`,
  `NonsmoothOptimization.IsStarQuasiconvex`, `QuasiconvexOn.isStarQuasiconvexOn`,
  `ConvexOn.isQuasarConvexOn`, `ConvexOn.isQuasarConvex`,
  `NonsmoothOptimization.IsQuasarConvexOn.isWeaklyQuasarConvexOn`,
  `NonsmoothOptimization.IsQuasarConvex.isWeaklyQuasarConvex`,
  `NonsmoothOptimization.IsWeaklyConvexOn.isWeaklyQuasarConvexOn`,
  `NonsmoothOptimization.IsWeaklyConvexOn.isWeaklyQuasarConvexOn_div`,
  `NonsmoothOptimization.IsWeaklyConvex.isWeaklyQuasarConvex`,
  `NonsmoothOptimization.IsWeaklyConvex.isWeaklyQuasarConvex_div`
- `NonsmoothOptimization.proximalSetOn`, `NonsmoothOptimization.proximalSet`,
  `NonsmoothOptimization.proximalSet_eq_moreauYosidaResolvent`,
  `NonsmoothOptimization.moreauEnvelopeEReal`, `NonsmoothOptimization.moreauEnvelopeReal`,
  `NonsmoothOptimization.proximalResidual`, `NonsmoothOptimization.ConvergesQLinearlyTo`,
  `NonsmoothOptimization.ConvergesRLinearlyTo`,
  `NonsmoothOptimization.ConvergesQLinearlyTo.convergesRLinearlyTo`,
  `NonsmoothOptimization.exists_convergesRLinearlyTo_not_convergesQLinearlyTo`

## Source correspondence

Read against `arXiv:2610.10927v1`:
- `\label{id:3points}`, `\label{iden:1}`: `NonsmoothOptimization.inner_sub_sub_eq_half_norm_sq`,
  `NonsmoothOptimization.norm_affine_combo_sq`
- `\label{eq:QG}`: `NonsmoothOptimization.HasLocalQuadraticGrowth`,
  `NonsmoothOptimization.HasERealLocalQuadraticGrowth`,
  `NonsmoothOptimization.HasERealGlobalQuadraticGrowth`
- `\label{prox:oper}`, `\label{def:prox-residual}`: `NonsmoothOptimization.proximalSetOn`,
  `NonsmoothOptimization.proximalSet`, `NonsmoothOptimization.moreauEnvelopeEReal`,
  `NonsmoothOptimization.moreauEnvelopeReal`, `NonsmoothOptimization.proximalResidual`
- `\label{prop:direc}`: `NonsmoothOptimization.exists_mem_clarkeGradSet_inner_eq`,
  `NonsmoothOptimization.toReal_clarkeDirDeriv_eq_sSup_clarkeGradSet`
- `\label{def:q-r-linear}`: `NonsmoothOptimization.ConvergesQLinearlyTo`,
  `NonsmoothOptimization.ConvergesRLinearlyTo`,
  `NonsmoothOptimization.ConvergesQLinearlyTo.convergesRLinearlyTo`,
  `NonsmoothOptimization.exists_convergesRLinearlyTo_not_convergesQLinearlyTo`
- `\label{def:wquasar-convex}`, `\label{eq:swconvex}`:
  `NonsmoothOptimization.IsWeaklyQuasarConvexOn`, `NonsmoothOptimization.IsWeaklyQuasarConvex`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvexOn`,
  `NonsmoothOptimization.IsERealWeaklyQuasarConvex`, `NonsmoothOptimization.IsWeaklyStarConvexOn`,
  `NonsmoothOptimization.IsWeaklyStarConvex`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Gradient

namespace NonsmoothOptimization

/-! ### Inner-Product Identities -/

section InnerProductIdentities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-point inner product identity:
`⟪x - z, y - x⟫_ℝ = (1 / 2) * ‖z - y‖ ^ 2 - (1 / 2) * ‖x - z‖ ^ 2 - (1 / 2) * ‖y - x‖ ^ 2`. -/
theorem inner_sub_sub_eq_half_norm_sq (x y z : E) :
    ⟪x - z, y - x⟫_ℝ =
      (1 / 2) * ‖z - y‖ ^ 2 - (1 / 2) * ‖x - z‖ ^ 2 - (1 / 2) * ‖y - x‖ ^ 2 := by
  have hzy : z - y = -((x - z) + (y - x)) := by abel
  rw [hzy, norm_neg, norm_add_sq_real]; ring

/-- Affine combination squared-norm identity for arbitrary `β : ℝ`:
`‖β • x + (1 - β) • y‖ ^ 2 = β * ‖x‖ ^ 2 + (1 - β) * ‖y‖ ^ 2 - β * (1 - β) * ‖x - y‖ ^ 2`. -/
theorem norm_affine_combo_sq (β : ℝ) (x y : E) :
    ‖β • x + (1 - β) • y‖ ^ 2 =
      β * ‖x‖ ^ 2 + (1 - β) * ‖y‖ ^ 2 - β * (1 - β) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  ring
end InnerProductIdentities

/-! ### Effective Domain, Epigraph, Argmin, Sublevel Sets, and Quadratic Growth -/

section ExtendedRealDomainAndArgmin
variable {E : Type*}

/-- Effective domain `{x | h x < ⊤}` of an extended-real functional `h : E → EReal`. -/
def effectiveDom (h : E → EReal) : Set E := {x | h x < ⊤}
theorem effectiveDom_def (h : E → EReal) : effectiveDom h = {x | h x < ⊤} := rfl
@[simp, grind =] theorem mem_effectiveDom_iff {h : E → EReal} {x : E} :
    x ∈ effectiveDom h ↔ h x ≠ ⊤ := by change h x < ⊤ ↔ h x ≠ ⊤; exact lt_top_iff_ne_top
@[simp] theorem effectiveDom_coe (h : E → ℝ) :
    effectiveDom (fun x ↦ (h x : EReal)) = Set.univ := by ext x; simp
/-- A proper extended-real functional has nonempty effective domain. -/
theorem effectiveDom_nonempty_of_isProper {h : E → EReal} (hp : TauCeti.IsProper h) :
    (effectiveDom h).Nonempty :=
  let ⟨x₀, hx₀⟩ := hp.exists_ne_top; ⟨x₀, mem_effectiveDom_iff.2 hx₀⟩
/-- Real epigraph `{(x, t) ∈ E × ℝ | h x ≤ t}` of an extended-real functional `h : E → EReal`. -/
def realEpigraph (h : E → EReal) : Set (E × ℝ) := {p | h p.1 ≤ (p.2 : EReal)}
theorem realEpigraph_def (h : E → EReal) : realEpigraph h = {p | h p.1 ≤ (p.2 : EReal)} := rfl
@[simp, grind =] theorem mem_realEpigraph_iff {h : E → EReal} {p : E × ℝ} :
    p ∈ realEpigraph h ↔ h p.1 ≤ (p.2 : EReal) := Iff.rfl
/-- Set of global minimizers of `h : E → α` over `K : Set E`. -/
def argminOn {α : Type*} [Preorder α] (K : Set E) (h : E → α) : Set E := {x ∈ K | IsMinOn h K x}
theorem argminOn_def {α : Type*} [Preorder α] (K : Set E) (h : E → α) :
    argminOn K h = {x ∈ K | IsMinOn h K x} := rfl
@[simp, grind =] theorem mem_argminOn_iff {α : Type*} [Preorder α] {K : Set E} {h : E → α}
    {x : E} : x ∈ argminOn K h ↔ x ∈ K ∧ ∀ y ∈ K, h x ≤ h y := Iff.rfl
/-- Set of global minimizers of `h : E → α` over `Set.univ`. -/
def argminUniv {α : Type*} [Preorder α] (h : E → α) : Set E := {x | IsMinOn h Set.univ x}
theorem argminUniv_def {α : Type*} [Preorder α] (h : E → α) :
    argminUniv h = {x | IsMinOn h Set.univ x} := rfl
@[simp, grind =] theorem mem_argminUniv_iff {α : Type*} [Preorder α] {h : E → α} {x : E} :
    x ∈ argminUniv h ↔ ∀ y : E, h x ≤ h y := by simp [argminUniv_def, isMinOn_univ_iff]
@[simp] theorem argminOn_univ {α : Type*} [Preorder α] (h : E → α) :
    argminOn Set.univ h = argminUniv h := by ext x; simp
@[simp] theorem argminOn_coe (K : Set E) (h : E → ℝ) :
    argminOn K (fun x ↦ (h x : EReal)) = argminOn K h := by ext x; simp
@[simp] theorem argminUniv_coe (h : E → ℝ) :
    argminUniv (fun x ↦ (h x : EReal)) = argminUniv h := by ext x; simp
/-- A proper functional never attains `⊤` at a global minimizer. -/
theorem apply_ne_top_of_mem_argminUniv {h : E → EReal} (hp : TauCeti.IsProper h) {xBar : E}
    (hxBar : xBar ∈ argminUniv h) : h xBar ≠ ⊤ :=
  let ⟨x₀, hx₀⟩ := hp.exists_ne_top; ne_top_of_le_ne_top hx₀ ((mem_argminUniv_iff.1 hxBar) x₀)
/-- Finiteness (`h xBar ≠ ⊥ ∧ h xBar ≠ ⊤`) at a global minimizer of a proper functional. -/
theorem argminUniv_finite_of_isProper {h : E → EReal} (hp : TauCeti.IsProper h) {xBar : E}
    (hxBar : xBar ∈ argminUniv h) : h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ :=
  ⟨hp.ne_bot xBar, apply_ne_top_of_mem_argminUniv hp hxBar⟩
/-- A functional never attains `⊤` at a minimizer on `K` when `K ∩ effectiveDom h` is nonempty. -/
theorem apply_ne_top_of_mem_argminOn {h : E → EReal} {K : Set E}
    (hK : (K ∩ effectiveDom h).Nonempty) {xBar : E} (hxBar : xBar ∈ argminOn K h) : h xBar ≠ ⊤ :=
  let ⟨x₀, hx₀K, hx₀dom⟩ := hK
  ne_top_of_le_ne_top (mem_effectiveDom_iff.1 hx₀dom) ((mem_argminOn_iff.1 hxBar).2 x₀ hx₀K)
/-- Finiteness (`h xBar ≠ ⊥ ∧ h xBar ≠ ⊤`) at a constrained minimizer of a proper functional. -/
theorem argminOn_finite_of_isProper {h : E → EReal} (hp : TauCeti.IsProper h) {K : Set E}
    (hK : (K ∩ effectiveDom h).Nonempty) {xBar : E} (hxBar : xBar ∈ argminOn K h) :
    h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ := ⟨hp.ne_bot xBar, apply_ne_top_of_mem_argminOn hK hxBar⟩
/-- The `ζ`-sublevel set `{x ∈ K | h x ≤ h xBar + ζ}` of a real-valued function over `K`. -/
def zetaSublevelOn (ζ : ℝ) (h : E → ℝ) (K : Set E) (xBar : E) : Set E :=
  {x ∈ K | h x ≤ h xBar + ζ}
theorem zetaSublevelOn_def (ζ : ℝ) (h : E → ℝ) (K : Set E) (xBar : E) :
    zetaSublevelOn ζ h K xBar = {x ∈ K | h x ≤ h xBar + ζ} := rfl
@[simp, grind =] theorem mem_zetaSublevelOn_iff {ζ : ℝ} {h : E → ℝ} {K : Set E} {xBar x : E} :
    x ∈ zetaSublevelOn ζ h K xBar ↔ x ∈ K ∧ h x ≤ h xBar + ζ := Iff.rfl
/-- The global `ζ`-sublevel set `{x | h x ≤ h xBar + ζ}` of a real-valued function at `xBar`. -/
def zetaSublevel (ζ : ℝ) (h : E → ℝ) (xBar : E) : Set E := zetaSublevelOn ζ h Set.univ xBar
theorem zetaSublevel_def (ζ : ℝ) (h : E → ℝ) (xBar : E) :
    zetaSublevel ζ h xBar = zetaSublevelOn ζ h Set.univ xBar := rfl
@[simp, grind =] theorem mem_zetaSublevel_iff {ζ : ℝ} {h : E → ℝ} {xBar x : E} :
    x ∈ zetaSublevel ζ h xBar ↔ h x ≤ h xBar + ζ := by simp [zetaSublevel_def]
@[simp] theorem zetaSublevelOn_univ (ζ : ℝ) (h : E → ℝ) (xBar : E) :
    zetaSublevelOn ζ h Set.univ xBar = zetaSublevel ζ h xBar := rfl
/-- The `ζ`-sublevel set `{x ∈ K | h x ≤ h xBar + (ζ : EReal)}` of an extended-real functional. -/
def erealZetaSublevelOn (ζ : ℝ) (h : E → EReal) (K : Set E) (xBar : E) : Set E :=
  {x ∈ K | h x ≤ h xBar + (ζ : EReal)}
theorem erealZetaSublevelOn_def (ζ : ℝ) (h : E → EReal) (K : Set E) (xBar : E) :
    erealZetaSublevelOn ζ h K xBar = {x ∈ K | h x ≤ h xBar + (ζ : EReal)} := rfl
@[simp, grind =] theorem mem_erealZetaSublevelOn_iff {ζ : ℝ} {h : E → EReal} {K : Set E}
    {xBar x : E} : x ∈ erealZetaSublevelOn ζ h K xBar ↔ x ∈ K ∧ h x ≤ h xBar + (ζ : EReal) :=
  Iff.rfl
/-- The global `ζ`-sublevel set `{x | h x ≤ h xBar + (ζ : EReal)}` of an extended-real
functional. -/
def erealZetaSublevel (ζ : ℝ) (h : E → EReal) (xBar : E) : Set E :=
  erealZetaSublevelOn ζ h Set.univ xBar
theorem erealZetaSublevel_def (ζ : ℝ) (h : E → EReal) (xBar : E) :
    erealZetaSublevel ζ h xBar = erealZetaSublevelOn ζ h Set.univ xBar := rfl
@[simp, grind =] theorem mem_erealZetaSublevel_iff {ζ : ℝ} {h : E → EReal} {xBar x : E} :
    x ∈ erealZetaSublevel ζ h xBar ↔ h x ≤ h xBar + (ζ : EReal) := by simp [erealZetaSublevel_def]
@[simp] theorem erealZetaSublevelOn_univ (ζ : ℝ) (h : E → EReal) (xBar : E) :
    erealZetaSublevelOn ζ h Set.univ xBar = erealZetaSublevel ζ h xBar := rfl
@[simp] theorem erealZetaSublevelOn_coe (ζ : ℝ) (h : E → ℝ) (K : Set E) (xBar : E) :
    erealZetaSublevelOn ζ (fun x ↦ (h x : EReal)) K xBar = zetaSublevelOn ζ h K xBar := by
  ext x; simp [← EReal.coe_add]
@[simp] theorem erealZetaSublevel_coe (ζ : ℝ) (h : E → ℝ) (xBar : E) :
    erealZetaSublevel ζ (fun x ↦ (h x : EReal)) xBar = zetaSublevel ζ h xBar := by
  ext x; simp [← EReal.coe_add]
/-- Whenever `0 ≤ ζ` and `xBar ∈ K`, `xBar` belongs to `zetaSublevelOn ζ h K xBar`. -/
theorem self_mem_zetaSublevelOn {ζ : ℝ} (hζ : 0 ≤ ζ) {h : E → ℝ} {K : Set E} {xBar : E}
    (hxBar : xBar ∈ K) : xBar ∈ zetaSublevelOn ζ h K xBar := ⟨hxBar, by linarith⟩
/-- Whenever `0 ≤ ζ`, `xBar` belongs to `zetaSublevel ζ h xBar`. -/
theorem self_mem_zetaSublevel {ζ : ℝ} (hζ : 0 ≤ ζ) {h : E → ℝ} {xBar : E} :
    xBar ∈ zetaSublevel ζ h xBar := mem_zetaSublevel_iff.2 (by linarith)
/-- Whenever `0 ≤ ζ` and `xBar ∈ K`, `xBar` belongs to `erealZetaSublevelOn ζ h K xBar`. -/
theorem self_mem_erealZetaSublevelOn {ζ : ℝ} (hζ : 0 ≤ ζ) {h : E → EReal} {K : Set E} {xBar : E}
    (hxBar : xBar ∈ K) : xBar ∈ erealZetaSublevelOn ζ h K xBar := by
  refine ⟨hxBar, ?_⟩
  cases hx : h xBar with
  | bot => simp
  | top => simp
  | coe r => simpa [← EReal.coe_add] using hζ
/-- Whenever `0 ≤ ζ`, `xBar` belongs to `erealZetaSublevel ζ h xBar`. -/
theorem self_mem_erealZetaSublevel {ζ : ℝ} (hζ : 0 ≤ ζ) {h : E → EReal} {xBar : E} :
    xBar ∈ erealZetaSublevel ζ h xBar :=
  mem_erealZetaSublevel_iff.2 (self_mem_erealZetaSublevelOn hζ (Set.mem_univ xBar)).2
/-- A point in `erealZetaSublevelOn ζ h K xBar` with `h xBar ≠ ⊤` never takes value `⊤`. -/
theorem apply_ne_top_of_mem_erealZetaSublevelOn {ζ : ℝ} {h : E → EReal} {K : Set E} {xBar x : E}
    (hxBar : h xBar ≠ ⊤) (hx : x ∈ erealZetaSublevelOn ζ h K xBar) : h x ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.add_ne_top hxBar (EReal.coe_ne_top ζ))
    (mem_erealZetaSublevelOn_iff.1 hx).2
/-- Real sublevel bound for points in `erealZetaSublevelOn ζ h K xBar` when `h` is proper and
`h xBar ≠ ⊤`. -/
theorem toReal_le_of_mem_erealZetaSublevelOn {ζ : ℝ} {h : E → EReal} {K : Set E} {xBar x : E}
    (hp : TauCeti.IsProper h) (hxBar : h xBar ≠ ⊤) (hx : x ∈ erealZetaSublevelOn ζ h K xBar) :
    (h x).toReal ≤ (h xBar).toReal + ζ := by
  have hle := (mem_erealZetaSublevelOn_iff.1 hx).2
  have hx_top := apply_ne_top_of_mem_erealZetaSublevelOn hxBar hx
  rw [← EReal.coe_toReal hx_top (hp.ne_bot x), ← EReal.coe_toReal hxBar (hp.ne_bot xBar),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle
/-- Combined finiteness and real bound for points in `erealZetaSublevelOn ζ h K xBar`. -/
theorem mem_erealZetaSublevelOn_finite {ζ : ℝ} {h : E → EReal} {K : Set E} {xBar x : E}
    (hp : TauCeti.IsProper h) (hxBar : h xBar ≠ ⊤) (hx : x ∈ erealZetaSublevelOn ζ h K xBar) :
    h x ≠ ⊥ ∧ h x ≠ ⊤ ∧ (h x).toReal ≤ (h xBar).toReal + ζ :=
  ⟨hp.ne_bot x, apply_ne_top_of_mem_erealZetaSublevelOn hxBar hx,
    toReal_le_of_mem_erealZetaSublevelOn hp hxBar hx⟩
end ExtendedRealDomainAndArgmin

section QuadraticGrowth
variable {E : Type*} [NormedAddCommGroup E]

/-- Real `μ`-local quadratic growth condition with parameter `ζ > 0` at `xBar`. -/
def HasLocalQuadraticGrowth (μ ζ : ℝ) (h : E → ℝ) (xBar : E) : Prop :=
  0 < ζ ∧ ∀ x ∈ zetaSublevel ζ h xBar, (μ / 2) * ‖x - xBar‖ ^ 2 ≤ h x - h xBar
theorem hasLocalQuadraticGrowth_def (μ ζ : ℝ) (h : E → ℝ) (xBar : E) :
    HasLocalQuadraticGrowth μ ζ h xBar ↔
      0 < ζ ∧ ∀ x ∈ zetaSublevel ζ h xBar, (μ / 2) * ‖x - xBar‖ ^ 2 ≤ h x - h xBar := Iff.rfl
@[simp, grind =] theorem hasLocalQuadraticGrowth_iff {μ ζ : ℝ} {h : E → ℝ} {xBar : E} :
    HasLocalQuadraticGrowth μ ζ h xBar ↔
      0 < ζ ∧ ∀ x ∈ zetaSublevel ζ h xBar, (μ / 2) * ‖x - xBar‖ ^ 2 ≤ h x - h xBar := Iff.rfl

/-- Extended-real `μ`-local quadratic growth condition with parameter `ζ > 0` at `xBar`. -/
def HasERealLocalQuadraticGrowth (μ ζ : ℝ) (h : E → EReal) (xBar : E) : Prop :=
  0 < ζ ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
    ∀ x ∈ erealZetaSublevel ζ h xBar, (μ / 2) * ‖x - xBar‖ ^ 2 ≤ (h x).toReal - (h xBar).toReal
theorem hasERealLocalQuadraticGrowth_def (μ ζ : ℝ) (h : E → EReal) (xBar : E) :
    HasERealLocalQuadraticGrowth μ ζ h xBar ↔ 0 < ζ ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ∀ x ∈ erealZetaSublevel ζ h xBar,
        (μ / 2) * ‖x - xBar‖ ^ 2 ≤ (h x).toReal - (h xBar).toReal := Iff.rfl
@[simp, grind =] theorem hasERealLocalQuadraticGrowth_iff {μ ζ : ℝ} {h : E → EReal} {xBar : E} :
    HasERealLocalQuadraticGrowth μ ζ h xBar ↔ 0 < ζ ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ∀ x ∈ erealZetaSublevel ζ h xBar,
        (μ / 2) * ‖x - xBar‖ ^ 2 ≤ (h x).toReal - (h xBar).toReal := Iff.rfl
@[simp 1100] theorem hasERealLocalQuadraticGrowth_coe_iff {μ ζ : ℝ} {h : E → ℝ} {xBar : E} :
    HasERealLocalQuadraticGrowth μ ζ (fun x ↦ (h x : EReal)) xBar ↔
      HasLocalQuadraticGrowth μ ζ h xBar := by
  simp [hasERealLocalQuadraticGrowth_iff, hasLocalQuadraticGrowth_iff]

/-- Extended-real global `μ`-quadratic growth at `xBar` (`HasERealLocalQuadraticGrowth` for all
`ζ > 0`). -/
def HasERealGlobalQuadraticGrowth (μ : ℝ) (h : E → EReal) (xBar : E) : Prop :=
  ∀ ζ > 0, HasERealLocalQuadraticGrowth μ ζ h xBar
theorem hasERealGlobalQuadraticGrowth_def (μ : ℝ) (h : E → EReal) (xBar : E) :
    HasERealGlobalQuadraticGrowth μ h xBar ↔
      ∀ ζ > 0, HasERealLocalQuadraticGrowth μ ζ h xBar := Iff.rfl
@[simp, grind =] theorem hasERealGlobalQuadraticGrowth_iff {μ : ℝ} {h : E → EReal} {xBar : E} :
    HasERealGlobalQuadraticGrowth μ h xBar ↔
      ∀ ζ > 0, HasERealLocalQuadraticGrowth μ ζ h xBar := Iff.rfl
/-- Characterization of `HasERealGlobalQuadraticGrowth` on a proper functional via
`effectiveDom h`. -/
theorem hasERealGlobalQuadraticGrowth_iff_effectiveDom {μ : ℝ} {h : E → EReal} {xBar : E}
    (hp : TauCeti.IsProper h) :
    HasERealGlobalQuadraticGrowth μ h xBar ↔
      h xBar ≠ ⊤ ∧
        ∀ x ∈ effectiveDom h, (μ / 2) * ‖x - xBar‖ ^ 2 ≤ (h x).toReal - (h xBar).toReal := by
  refine ⟨fun hglob ↦ ?_, fun ⟨hxBar_top, hdom⟩ ζ hζ ↦ ?_⟩
  · have h1 := hglob 1 zero_lt_one; refine ⟨h1.2.2.1, fun x hx ↦ ?_⟩
    have hx_top : h x ≠ ⊤ := mem_effectiveDom_iff.1 hx
    let ζ : ℝ := |(h x).toReal - (h xBar).toReal| + 1
    have hx_sub : x ∈ erealZetaSublevel ζ h xBar := by
      rw [mem_erealZetaSublevel_iff, ← EReal.coe_toReal hx_top (hp.ne_bot x),
        ← EReal.coe_toReal h1.2.2.1 h1.2.1, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [le_abs_self ((h x).toReal - (h xBar).toReal)]
    exact (hglob ζ (by positivity)).2.2.2 x hx_sub
  · refine ⟨hζ, hp.ne_bot xBar, hxBar_top, fun x hx ↦ ?_⟩
    have hx_sub : x ∈ erealZetaSublevelOn ζ h Set.univ xBar := by
      simpa only [erealZetaSublevel_def] using hx
    exact hdom x (mem_effectiveDom_iff.2 (apply_ne_top_of_mem_erealZetaSublevelOn hxBar_top hx_sub))
end QuadraticGrowth

section StationarityAndClarke
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Spurious stationary point `x` of `h : E → ℝ` with respect to `xBar`: `gradient h x = 0` and
`x ≠ xBar`. -/
def IsSpuriousStationaryPt (h : E → ℝ) (xBar x : E) : Prop := gradient h x = 0 ∧ x ≠ xBar
theorem isSpuriousStationaryPt_def (h : E → ℝ) (xBar x : E) :
    IsSpuriousStationaryPt h xBar x ↔ gradient h x = 0 ∧ x ≠ xBar := Iff.rfl
@[simp, grind =] theorem isSpuriousStationaryPt_iff {h : E → ℝ} {xBar x : E} :
    IsSpuriousStationaryPt h xBar x ↔ gradient h x = 0 ∧ x ≠ xBar := Iff.rfl

/-- Clarke critical point `x` of `h : E → ℝ`: `(0 : E) ∈ clarkeGradSet h x`. -/
def IsClarkeCriticalPt (h : E → ℝ) (x : E) : Prop := (0 : E) ∈ clarkeGradSet h x
theorem isClarkeCriticalPt_def (h : E → ℝ) (x : E) :
    IsClarkeCriticalPt h x ↔ (0 : E) ∈ clarkeGradSet h x := Iff.rfl
@[simp, grind =] theorem isClarkeCriticalPt_iff {h : E → ℝ} {x : E} :
    IsClarkeCriticalPt h x ↔ (0 : E) ∈ clarkeGradSet h x := Iff.rfl

/-- Attained support witness in `clarkeGradSet h x`: when `h` is locally `K`-Lipschitz at `x`,
every direction `d : E` admits `ξ ∈ clarkeGradSet h x` with `⟪ξ, d⟫_ℝ = h°(x; d)`. -/
theorem exists_mem_clarkeGradSet_inner_eq {K : ℝ} {h : E → ℝ} {x : E}
    (hh : VariationalAnalysis.IsLocallyLipschitzWithAt K h x) (d : E) :
    ∃ ξ ∈ clarkeGradSet h x, (⟪ξ, d⟫_ℝ : EReal) = VariationalAnalysis.clarkeDirDeriv h x d := by
  obtain ⟨φ, hφ, heq⟩ := hh.exists_mem_clarkeSubdiff_apply_eq d
  refine ⟨(InnerProductSpace.toDual ℝ E).symm φ, ?_, ?_⟩
  · rwa [mem_clarkeGradSet_iff, LinearIsometryEquiv.apply_symm_apply]
  · simpa [InnerProductSpace.toDual_symm_apply] using heq

/-- Support formula for the Clarke directional derivative over `clarkeGradSet h x`. -/
theorem toReal_clarkeDirDeriv_eq_sSup_clarkeGradSet {K : ℝ} {h : E → ℝ} {x : E}
    (hh : VariationalAnalysis.IsLocallyLipschitzWithAt K h x) (d : E) :
    (VariationalAnalysis.clarkeDirDeriv h x d).toReal =
      sSup ((fun ξ : E ↦ ⟪ξ, d⟫_ℝ) '' clarkeGradSet h x) := by
  rw [hh.toReal_clarkeDirDeriv_eq_sSup d]; congr 1; ext r; constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨(InnerProductSpace.toDual ℝ E).symm φ, ?_, ?_⟩
    · rwa [mem_clarkeGradSet_iff, LinearIsometryEquiv.apply_symm_apply]
    · simp [InnerProductSpace.toDual_symm_apply]
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨InnerProductSpace.toDual ℝ E ξ, mem_clarkeGradSet_iff.1 hξ,
      InnerProductSpace.toDual_apply_apply⟩

/-- Restricted Secant Inequality (RSI) on `S` with parameter `ν` at `xBar`:
`ν * ‖x - xBar‖ ^ 2 ≤ ⟪gradient h x, x - xBar⟫_ℝ` for all `x ∈ S`. -/
def HasRestrictedSecantIneqOn (ν : ℝ) (h : E → ℝ) (S : Set E) (xBar : E) : Prop :=
  ∀ x ∈ S, ν * ‖x - xBar‖ ^ 2 ≤ ⟪gradient h x, x - xBar⟫_ℝ
theorem hasRestrictedSecantIneqOn_def (ν : ℝ) (h : E → ℝ) (S : Set E) (xBar : E) :
    HasRestrictedSecantIneqOn ν h S xBar ↔
      ∀ x ∈ S, ν * ‖x - xBar‖ ^ 2 ≤ ⟪gradient h x, x - xBar⟫_ℝ := Iff.rfl
@[simp, grind =] theorem hasRestrictedSecantIneqOn_iff {ν : ℝ} {h : E → ℝ} {S : Set E}
    {xBar : E} : HasRestrictedSecantIneqOn ν h S xBar ↔
      ∀ x ∈ S, ν * ‖x - xBar‖ ^ 2 ≤ ⟪gradient h x, x - xBar⟫_ℝ := Iff.rfl
end StationarityAndClarke

/-! ### Generalized Convexity Hierarchy -/

section WeaklyQuasarConvex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma weakQuasar_quad_coef_nonneg {γ lam : ℝ} (hγ : γ ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (d : ℝ) (hd : 0 ≤ d) :
    0 ≤ (γ / 2) * lam * (1 - lam / (2 - γ)) * d := by
  have h2γ_ge : 1 ≤ 2 - γ := by linarith [hγ.2]
  have h2γ_pos : 0 < 2 - γ := by linarith [hγ.2]
  have h1 : 0 ≤ 1 - lam / (2 - γ) := by linarith [(div_le_one h2γ_pos).2 (hlam.2.trans h2γ_ge)]
  have hγ0 : 0 ≤ γ := hγ.1.le; have hlam0 : 0 ≤ lam := hlam.1; positivity

/-- Real `(ρ, γ)`-weak quasar-convexity of `h : E → ℝ` on `K` with respect to
`xBar ∈ argminOn K h`. -/
def IsWeaklyQuasarConvexOn (ρ γ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) : Prop :=
  0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminOn K h ∧ ∀ x ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
    lam • xBar + (1 - lam) • x ∈ K ∧ h (lam • xBar + (1 - lam) • x) ≤ γ * lam * h xBar +
      (1 - γ * lam) * h x + (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2
theorem isWeaklyQuasarConvexOn_def (ρ γ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) :
    IsWeaklyQuasarConvexOn ρ γ K h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminOn K h ∧ ∀ x ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam • xBar + (1 - lam) • x ∈ K ∧ h (lam • xBar + (1 - lam) • x) ≤ γ * lam * h xBar +
          (1 - γ * lam) * h x + (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 :=
  Iff.rfl
@[simp, grind =] theorem isWeaklyQuasarConvexOn_iff {ρ γ : ℝ} {K : Set E} {h : E → ℝ}
    {xBar : E} : IsWeaklyQuasarConvexOn ρ γ K h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminOn K h ∧ ∀ x ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam • xBar + (1 - lam) • x ∈ K ∧ h (lam • xBar + (1 - lam) • x) ≤ γ * lam * h xBar +
          (1 - γ * lam) * h x + (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 :=
  Iff.rfl

/-- Global `(ρ, γ)`-weak quasar-convexity of `h : E → ℝ` with respect to `xBar`. -/
def IsWeaklyQuasarConvex (ρ γ : ℝ) (h : E → ℝ) (xBar : E) : Prop :=
  IsWeaklyQuasarConvexOn ρ γ Set.univ h xBar
theorem isWeaklyQuasarConvex_def (ρ γ : ℝ) (h : E → ℝ) (xBar : E) :
    IsWeaklyQuasarConvex ρ γ h xBar ↔ IsWeaklyQuasarConvexOn ρ γ Set.univ h xBar := Iff.rfl
@[simp, grind =] theorem isWeaklyQuasarConvex_iff {ρ γ : ℝ} {h : E → ℝ} {xBar : E} :
    IsWeaklyQuasarConvex ρ γ h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminUniv h ∧ ∀ x : E, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        h (lam • xBar + (1 - lam) • x) ≤ γ * lam * h xBar + (1 - γ * lam) * h x +
          (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 := by
  simp [isWeaklyQuasarConvex_def, isWeaklyQuasarConvexOn_iff]

/-- Extended-real `(ρ, γ)`-weak quasar-convexity on `K` with respect to `xBar`. -/
def IsERealWeaklyQuasarConvexOn (ρ γ : ℝ) (K : Set E) (h : E → EReal) (xBar : E) : Prop :=
  0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ TauCeti.IsProper h ∧ xBar ∈ argminOn K h ∧ h xBar ≠ ⊤ ∧
    ∀ x ∈ K ∩ effectiveDom h, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lam • xBar + (1 - lam) • x ∈ K ∩ effectiveDom h ∧ (h (lam • xBar + (1 - lam) • x)).toReal ≤
        γ * lam * (h xBar).toReal + (1 - γ * lam) * (h x).toReal +
          (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2
theorem isERealWeaklyQuasarConvexOn_def (ρ γ : ℝ) (K : Set E) (h : E → EReal) (xBar : E) :
    IsERealWeaklyQuasarConvexOn ρ γ K h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ TauCeti.IsProper h ∧ xBar ∈ argminOn K h ∧ h xBar ≠ ⊤ ∧
        ∀ x ∈ K ∩ effectiveDom h, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          lam • xBar + (1 - lam) • x ∈ K ∩ effectiveDom h ∧
            (h (lam • xBar + (1 - lam) • x)).toReal ≤ γ * lam * (h xBar).toReal +
              (1 - γ * lam) * (h x).toReal +
              (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 := Iff.rfl
@[simp, grind =] theorem isERealWeaklyQuasarConvexOn_iff {ρ γ : ℝ} {K : Set E} {h : E → EReal}
    {xBar : E} : IsERealWeaklyQuasarConvexOn ρ γ K h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ TauCeti.IsProper h ∧ xBar ∈ argminOn K h ∧ h xBar ≠ ⊤ ∧
        ∀ x ∈ K ∩ effectiveDom h, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          lam • xBar + (1 - lam) • x ∈ K ∩ effectiveDom h ∧
            (h (lam • xBar + (1 - lam) • x)).toReal ≤ γ * lam * (h xBar).toReal +
              (1 - γ * lam) * (h x).toReal +
              (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 := Iff.rfl
@[simp 1100] theorem isERealWeaklyQuasarConvexOn_coe_iff {ρ γ : ℝ} {K : Set E} {h : E → ℝ}
    {xBar : E} : IsERealWeaklyQuasarConvexOn ρ γ K (fun x ↦ (h x : EReal)) xBar ↔
      IsWeaklyQuasarConvexOn ρ γ K h xBar := by
  simp [isERealWeaklyQuasarConvexOn_iff, isWeaklyQuasarConvexOn_iff]

/-- Global extended-real `(ρ, γ)`-weak quasar-convexity with respect to `xBar`. -/
def IsERealWeaklyQuasarConvex (ρ γ : ℝ) (h : E → EReal) (xBar : E) : Prop :=
  IsERealWeaklyQuasarConvexOn ρ γ Set.univ h xBar
theorem isERealWeaklyQuasarConvex_def (ρ γ : ℝ) (h : E → EReal) (xBar : E) :
    IsERealWeaklyQuasarConvex ρ γ h xBar ↔
      IsERealWeaklyQuasarConvexOn ρ γ Set.univ h xBar := Iff.rfl
@[simp, grind =] theorem isERealWeaklyQuasarConvex_iff {ρ γ : ℝ} {h : E → EReal} {xBar : E} :
    IsERealWeaklyQuasarConvex ρ γ h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ TauCeti.IsProper h ∧ xBar ∈ argminUniv h ∧
        ∀ x ∈ effectiveDom h, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          lam • xBar + (1 - lam) • x ∈ effectiveDom h ∧
            (h (lam • xBar + (1 - lam) • x)).toReal ≤ γ * lam * (h xBar).toReal +
              (1 - γ * lam) * (h x).toReal +
              (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 := by
  rw [isERealWeaklyQuasarConvex_def, isERealWeaklyQuasarConvexOn_iff, argminOn_univ,
    Set.univ_inter]
  refine ⟨fun ⟨hρ, hγ, hp, hxBar, _, hfor⟩ ↦ ⟨hρ, hγ, hp, hxBar, hfor⟩,
    fun ⟨hρ, hγ, hp, hxBar, hfor⟩ ↦
      ⟨hρ, hγ, hp, hxBar, apply_ne_top_of_mem_argminUniv hp hxBar, hfor⟩⟩
@[simp 1100] theorem isERealWeaklyQuasarConvex_coe_iff {ρ γ : ℝ} {h : E → ℝ} {xBar : E} :
    IsERealWeaklyQuasarConvex ρ γ (fun x ↦ (h x : EReal)) xBar ↔
      IsWeaklyQuasarConvex ρ γ h xBar := by simp

/-- For an extended-real weakly quasar-convex function on `K`, `K ∩ effectiveDom h` is star-convex
with respect to `xBar`. -/
theorem IsERealWeaklyQuasarConvexOn.starConvex_inter_effectiveDom {ρ γ : ℝ} {K : Set E}
    {h : E → EReal} {xBar : E} (hh : IsERealWeaklyQuasarConvexOn ρ γ K h xBar) :
    StarConvex ℝ xBar (K ∩ effectiveDom h) := by
  intro y hy a b ha hb hab
  have hba : b = 1 - a := eq_sub_of_add_eq' hab; subst hba
  exact ((isERealWeaklyQuasarConvexOn_iff.1 hh).2.2.2.2.2 y hy a ⟨ha, by linarith⟩).1
/-- Extended-real weak quasar-convexity forces `effectiveDom h` to be star-convex at `xBar`. -/
theorem IsERealWeaklyQuasarConvex.starConvex_effectiveDom {ρ γ : ℝ} {h : E → EReal} {xBar : E}
    (hh : IsERealWeaklyQuasarConvex ρ γ h xBar) : StarConvex ℝ xBar (effectiveDom h) := by
  simpa [Set.univ_inter] using IsERealWeaklyQuasarConvexOn.starConvex_inter_effectiveDom hh

/-- Equivalence of `IsERealWeaklyQuasarConvex` with the extended-real inequality holding for all
`x : E`. -/
theorem isERealWeaklyQuasarConvex_iff_forall_ereal {ρ γ : ℝ} {h : E → EReal} {xBar : E} :
    IsERealWeaklyQuasarConvex ρ γ h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ TauCeti.IsProper h ∧ xBar ∈ argminUniv h ∧
        ∀ x : E, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          h (lam • xBar + (1 - lam) • x) ≤
            ((γ * lam : ℝ) : EReal) * h xBar + ((1 - γ * lam : ℝ) : EReal) * h x +
              (((γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) := by
  rw [isERealWeaklyQuasarConvex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hγ ↦ and_congr_right fun hp ↦
    and_congr_right fun hxBar ↦ ?_
  have hxBar_top : h xBar ≠ ⊤ := apply_ne_top_of_mem_argminUniv hp hxBar
  have hxBar_bot : h xBar ≠ ⊥ := hp.ne_bot xBar
  constructor
  · intro hfor x lam hlam
    by_cases hx : h x = ⊤
    · rcases eq_or_lt_of_le (show γ * lam ≤ 1 by nlinarith [hγ.2, hlam.1, hlam.2]) with hgl | hgl
      · have hlam1 : lam = 1 := by nlinarith [hγ.1, hγ.2, hlam.2]
        have hγ1 : γ = 1 := by nlinarith [hlam1, hγ.2]
        subst hlam1; subst hγ1; simp [show (2 : ℝ) - 1 = 1 by norm_num]
      · rw [hx, EReal.coe_mul_top_of_pos (sub_pos.2 hgl), ← EReal.coe_toReal hxBar_top hxBar_bot,
          ← EReal.coe_mul, EReal.coe_add_top, EReal.top_add_coe]
        exact le_top
    · obtain ⟨hz_dom, hle⟩ := hfor x (mem_effectiveDom_iff.2 hx) lam hlam
      have hz_top : h (lam • xBar + (1 - lam) • x) ≠ ⊤ := mem_effectiveDom_iff.1 hz_dom
      rw [← EReal.coe_toReal hz_top (hp.ne_bot _), ← EReal.coe_toReal hxBar_top hxBar_bot,
        ← EReal.coe_toReal hx (hp.ne_bot x), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hle
  · intro hfor x hx lam hlam
    have hx_top : h x ≠ ⊤ := mem_effectiveDom_iff.1 hx
    have hineq := hfor x lam hlam
    rw [← EReal.coe_toReal hxBar_top hxBar_bot, ← EReal.coe_toReal hx_top (hp.ne_bot x),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at hineq
    have hz_top : h (lam • xBar + (1 - lam) • x) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hineq
    refine ⟨mem_effectiveDom_iff.2 hz_top, ?_⟩
    rw [← EReal.coe_toReal hz_top (hp.ne_bot _), EReal.coe_le_coe_iff] at hineq; exact hineq

/-- Monotonicity of `IsWeaklyQuasarConvexOn` in the modulus `ρ`. -/
theorem IsWeaklyQuasarConvexOn.mono_rho {ρ₁ ρ₂ γ : ℝ} {K : Set E} {h : E → ℝ} {xBar : E}
    (hh : IsWeaklyQuasarConvexOn ρ₁ γ K h xBar) (hρ : ρ₁ ≤ ρ₂) :
    IsWeaklyQuasarConvexOn ρ₂ γ K h xBar := by
  rcases isWeaklyQuasarConvexOn_iff.1 hh with ⟨hρ₁, hγ, hxBar, hfor⟩
  refine isWeaklyQuasarConvexOn_iff.2 ⟨hρ₁.trans hρ, hγ, hxBar, fun x hx lam hlam ↦ ?_⟩
  rcases hfor x hx lam hlam with ⟨hmem, hle⟩
  have hcoef := weakQuasar_quad_coef_nonneg hγ hlam (‖x - xBar‖ ^ 2) (sq_nonneg _)
  exact ⟨hmem, hle.trans (by nlinarith [mul_le_mul_of_nonneg_right hρ hcoef])⟩
/-- Monotonicity of `IsWeaklyQuasarConvex` in the modulus `ρ`. -/
theorem IsWeaklyQuasarConvex.mono_rho {ρ₁ ρ₂ γ : ℝ} {h : E → ℝ} {xBar : E}
    (hh : IsWeaklyQuasarConvex ρ₁ γ h xBar) (hρ : ρ₁ ≤ ρ₂) :
    IsWeaklyQuasarConvex ρ₂ γ h xBar := IsWeaklyQuasarConvexOn.mono_rho hh hρ
/-- Monotonicity of `IsERealWeaklyQuasarConvexOn` in the modulus `ρ`. -/
theorem IsERealWeaklyQuasarConvexOn.mono_rho {ρ₁ ρ₂ γ : ℝ} {K : Set E} {h : E → EReal} {xBar : E}
    (hh : IsERealWeaklyQuasarConvexOn ρ₁ γ K h xBar) (hρ : ρ₁ ≤ ρ₂) :
    IsERealWeaklyQuasarConvexOn ρ₂ γ K h xBar := by
  rcases isERealWeaklyQuasarConvexOn_iff.1 hh with ⟨hρ₁, hγ, hp, hxBar, hxBar_top, hfor⟩
  refine isERealWeaklyQuasarConvexOn_iff.2
    ⟨hρ₁.trans hρ, hγ, hp, hxBar, hxBar_top, fun x hx lam hlam ↦ ?_⟩
  rcases hfor x hx lam hlam with ⟨hmem, hle⟩
  have hcoef := weakQuasar_quad_coef_nonneg hγ hlam (‖x - xBar‖ ^ 2) (sq_nonneg _)
  exact ⟨hmem, hle.trans (by nlinarith [mul_le_mul_of_nonneg_right hρ hcoef])⟩
/-- Monotonicity of `IsERealWeaklyQuasarConvex` in the modulus `ρ`. -/
theorem IsERealWeaklyQuasarConvex.mono_rho {ρ₁ ρ₂ γ : ℝ} {h : E → EReal} {xBar : E}
    (hh : IsERealWeaklyQuasarConvex ρ₁ γ h xBar) (hρ : ρ₁ ≤ ρ₂) :
    IsERealWeaklyQuasarConvex ρ₂ γ h xBar := IsERealWeaklyQuasarConvexOn.mono_rho hh hρ

/-! ### Companion Generalized Convexity Notions -/

/-- `h : E → ℝ` is `ρ`-weakly star-convex on `K` at `xBar` (`(ρ, 1)`-weakly quasar-convex). -/
def IsWeaklyStarConvexOn (ρ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) : Prop :=
  IsWeaklyQuasarConvexOn ρ 1 K h xBar
theorem isWeaklyStarConvexOn_def (ρ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) :
    IsWeaklyStarConvexOn ρ K h xBar ↔ IsWeaklyQuasarConvexOn ρ 1 K h xBar := Iff.rfl
@[simp, grind =] theorem isWeaklyStarConvexOn_iff {ρ : ℝ} {K : Set E} {h : E → ℝ} {xBar : E} :
    IsWeaklyStarConvexOn ρ K h xBar ↔
      0 ≤ ρ ∧ xBar ∈ argminOn K h ∧ ∀ x ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam • xBar + (1 - lam) • x ∈ K ∧ h (lam • xBar + (1 - lam) • x) ≤
          lam * h xBar + (1 - lam) * h x + (ρ / 2) * lam * (1 - lam) * ‖x - xBar‖ ^ 2 := by
  rw [isWeaklyStarConvexOn_def, isWeaklyQuasarConvexOn_iff]; simp [show (2 : ℝ) - 1 = 1 by norm_num]

/-- `h : E → ℝ` is globally `ρ`-weakly star-convex at `xBar` (`(ρ, 1)`-weakly quasar-convex). -/
def IsWeaklyStarConvex (ρ : ℝ) (h : E → ℝ) (xBar : E) : Prop := IsWeaklyQuasarConvex ρ 1 h xBar
theorem isWeaklyStarConvex_def (ρ : ℝ) (h : E → ℝ) (xBar : E) :
    IsWeaklyStarConvex ρ h xBar ↔ IsWeaklyQuasarConvex ρ 1 h xBar := Iff.rfl
@[simp, grind =] theorem isWeaklyStarConvex_iff {ρ : ℝ} {h : E → ℝ} {xBar : E} :
    IsWeaklyStarConvex ρ h xBar ↔
      0 ≤ ρ ∧ xBar ∈ argminUniv h ∧ ∀ x : E, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        h (lam • xBar + (1 - lam) • x) ≤
          lam * h xBar + (1 - lam) * h x + (ρ / 2) * lam * (1 - lam) * ‖x - xBar‖ ^ 2 := by
  rw [isWeaklyStarConvex_def, isWeaklyQuasarConvex_iff]; simp [show (2 : ℝ) - 1 = 1 by norm_num]

/-- `h : E → ℝ` is `γ`-quasar-convex on `K` at `xBar` (`(0, γ)`-weakly quasar-convex). -/
def IsQuasarConvexOn (γ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) : Prop :=
  IsWeaklyQuasarConvexOn 0 γ K h xBar
theorem isQuasarConvexOn_def (γ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) :
    IsQuasarConvexOn γ K h xBar ↔ IsWeaklyQuasarConvexOn 0 γ K h xBar := Iff.rfl
@[simp, grind =] theorem isQuasarConvexOn_iff {γ : ℝ} {K : Set E} {h : E → ℝ} {xBar : E} :
    IsQuasarConvexOn γ K h xBar ↔
      γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminOn K h ∧ ∀ x ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam • xBar + (1 - lam) • x ∈ K ∧
          h (lam • xBar + (1 - lam) • x) ≤ γ * lam * h xBar + (1 - γ * lam) * h x := by
  simp [isQuasarConvexOn_def]

/-- `h : E → ℝ` is globally `γ`-quasar-convex at `xBar` (`(0, γ)`-weakly quasar-convex). -/
def IsQuasarConvex (γ : ℝ) (h : E → ℝ) (xBar : E) : Prop := IsWeaklyQuasarConvex 0 γ h xBar
theorem isQuasarConvex_def (γ : ℝ) (h : E → ℝ) (xBar : E) :
    IsQuasarConvex γ h xBar ↔ IsWeaklyQuasarConvex 0 γ h xBar := Iff.rfl
@[simp, grind =] theorem isQuasarConvex_iff {γ : ℝ} {h : E → ℝ} {xBar : E} :
    IsQuasarConvex γ h xBar ↔
      γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminUniv h ∧ ∀ x : E, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        h (lam • xBar + (1 - lam) • x) ≤ γ * lam * h xBar + (1 - γ * lam) * h x := by
  simp [isQuasarConvex_def]

/-- `h : E → ℝ` is star-convex on `K` with respect to `xBar` (`(0, 1)`-weakly quasar-convex). -/
def IsStarConvexFunOn (K : Set E) (h : E → ℝ) (xBar : E) : Prop :=
  IsWeaklyQuasarConvexOn 0 1 K h xBar
theorem isStarConvexFunOn_def (K : Set E) (h : E → ℝ) (xBar : E) :
    IsStarConvexFunOn K h xBar ↔ IsWeaklyQuasarConvexOn 0 1 K h xBar := Iff.rfl
@[simp, grind =] theorem isStarConvexFunOn_iff {K : Set E} {h : E → ℝ} {xBar : E} :
    IsStarConvexFunOn K h xBar ↔ xBar ∈ argminOn K h ∧ ∀ x ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lam • xBar + (1 - lam) • x ∈ K ∧
        h (lam • xBar + (1 - lam) • x) ≤ lam * h xBar + (1 - lam) * h x := by
  simp [isStarConvexFunOn_def]

/-- `h : E → ℝ` is globally star-convex with respect to `xBar` (`(0, 1)`-weakly quasar-convex). -/
def IsStarConvexFun (h : E → ℝ) (xBar : E) : Prop := IsWeaklyQuasarConvex 0 1 h xBar
theorem isStarConvexFun_def (h : E → ℝ) (xBar : E) :
    IsStarConvexFun h xBar ↔ IsWeaklyQuasarConvex 0 1 h xBar := Iff.rfl
@[simp, grind =] theorem isStarConvexFun_iff {h : E → ℝ} {xBar : E} :
    IsStarConvexFun h xBar ↔ xBar ∈ argminUniv h ∧ ∀ x : E, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      h (lam • xBar + (1 - lam) • x) ≤ lam * h xBar + (1 - lam) * h x := by
  simp [isStarConvexFun_def]

/-- `h : E → ℝ` is `(ρ, γ)`-strongly quasar-convex on `K` with respect to `xBar ∈ argminOn K h`.
-/
def IsStronglyQuasarConvexOn (ρ γ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) : Prop :=
  0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminOn K h ∧ ∀ y ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
    lam • xBar + (1 - lam) • y ∈ K ∧ h (lam • xBar + (1 - lam) • y) ≤ γ * lam * h xBar +
      (1 - γ * lam) * h y - (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖y - xBar‖ ^ 2
theorem isStronglyQuasarConvexOn_def (ρ γ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) :
    IsStronglyQuasarConvexOn ρ γ K h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminOn K h ∧ ∀ y ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam • xBar + (1 - lam) • y ∈ K ∧ h (lam • xBar + (1 - lam) • y) ≤ γ * lam * h xBar +
          (1 - γ * lam) * h y - (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖y - xBar‖ ^ 2 :=
  Iff.rfl
@[simp, grind =] theorem isStronglyQuasarConvexOn_iff {ρ γ : ℝ} {K : Set E} {h : E → ℝ}
    {xBar : E} : IsStronglyQuasarConvexOn ρ γ K h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminOn K h ∧ ∀ y ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam • xBar + (1 - lam) • y ∈ K ∧ h (lam • xBar + (1 - lam) • y) ≤ γ * lam * h xBar +
          (1 - γ * lam) * h y - (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖y - xBar‖ ^ 2 :=
  Iff.rfl

/-- `h : E → ℝ` is globally `(ρ, γ)`-strongly quasar-convex with respect to `xBar`. -/
def IsStronglyQuasarConvex (ρ γ : ℝ) (h : E → ℝ) (xBar : E) : Prop :=
  IsStronglyQuasarConvexOn ρ γ Set.univ h xBar
theorem isStronglyQuasarConvex_def (ρ γ : ℝ) (h : E → ℝ) (xBar : E) :
    IsStronglyQuasarConvex ρ γ h xBar ↔
      IsStronglyQuasarConvexOn ρ γ Set.univ h xBar := Iff.rfl
@[simp, grind =] theorem isStronglyQuasarConvex_iff {ρ γ : ℝ} {h : E → ℝ} {xBar : E} :
    IsStronglyQuasarConvex ρ γ h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ xBar ∈ argminUniv h ∧ ∀ y : E, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        h (lam • xBar + (1 - lam) • y) ≤ γ * lam * h xBar + (1 - γ * lam) * h y -
          (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖y - xBar‖ ^ 2 := by
  simp [isStronglyQuasarConvex_def]

/-- Extended-real global `(ρ, γ)`-strong quasar-convexity with respect to `xBar`. -/
def IsERealStronglyQuasarConvex (ρ γ : ℝ) (h : E → EReal) (xBar : E) : Prop :=
  0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ TauCeti.IsProper h ∧ xBar ∈ argminUniv h ∧
    ∀ y ∈ effectiveDom h, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lam • xBar + (1 - lam) • y ∈ effectiveDom h ∧ (h (lam • xBar + (1 - lam) • y)).toReal ≤
        γ * lam * (h xBar).toReal + (1 - γ * lam) * (h y).toReal -
          (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖y - xBar‖ ^ 2
theorem isERealStronglyQuasarConvex_def (ρ γ : ℝ) (h : E → EReal) (xBar : E) :
    IsERealStronglyQuasarConvex ρ γ h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ TauCeti.IsProper h ∧ xBar ∈ argminUniv h ∧
        ∀ y ∈ effectiveDom h, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          lam • xBar + (1 - lam) • y ∈ effectiveDom h ∧
            (h (lam • xBar + (1 - lam) • y)).toReal ≤ γ * lam * (h xBar).toReal +
              (1 - γ * lam) * (h y).toReal -
              (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖y - xBar‖ ^ 2 := Iff.rfl
@[simp, grind =] theorem isERealStronglyQuasarConvex_iff {ρ γ : ℝ} {h : E → EReal} {xBar : E} :
    IsERealStronglyQuasarConvex ρ γ h xBar ↔
      0 ≤ ρ ∧ γ ∈ Set.Ioc 0 1 ∧ TauCeti.IsProper h ∧ xBar ∈ argminUniv h ∧
        ∀ y ∈ effectiveDom h, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          lam • xBar + (1 - lam) • y ∈ effectiveDom h ∧
            (h (lam • xBar + (1 - lam) • y)).toReal ≤ γ * lam * (h xBar).toReal +
              (1 - γ * lam) * (h y).toReal -
              (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖y - xBar‖ ^ 2 := Iff.rfl
@[simp 1100] theorem isERealStronglyQuasarConvex_coe_iff {ρ γ : ℝ} {h : E → ℝ} {xBar : E} :
    IsERealStronglyQuasarConvex ρ γ (fun x ↦ (h x : EReal)) xBar ↔
      IsStronglyQuasarConvex ρ γ h xBar := by
  simp [isERealStronglyQuasarConvex_iff, isStronglyQuasarConvex_iff]

/-- `h : E → ℝ` is `ρ`-strongly star-convex on `K` at `xBar` (`(ρ, 1)`-strongly quasar-convex). -/
def IsStronglyStarConvexOn (ρ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) : Prop :=
  IsStronglyQuasarConvexOn ρ 1 K h xBar
theorem isStronglyStarConvexOn_def (ρ : ℝ) (K : Set E) (h : E → ℝ) (xBar : E) :
    IsStronglyStarConvexOn ρ K h xBar ↔ IsStronglyQuasarConvexOn ρ 1 K h xBar := Iff.rfl
@[simp, grind =] theorem isStronglyStarConvexOn_iff {ρ : ℝ} {K : Set E} {h : E → ℝ} {xBar : E} :
    IsStronglyStarConvexOn ρ K h xBar ↔
      0 ≤ ρ ∧ xBar ∈ argminOn K h ∧ ∀ y ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        lam • xBar + (1 - lam) • y ∈ K ∧ h (lam • xBar + (1 - lam) • y) ≤
          lam * h xBar + (1 - lam) * h y - (ρ / 2) * lam * (1 - lam) * ‖y - xBar‖ ^ 2 := by
  rw [isStronglyStarConvexOn_def, isStronglyQuasarConvexOn_iff]
  simp [show (2 : ℝ) - 1 = 1 by norm_num]

/-- `h : E → ℝ` is globally `ρ`-strongly star-convex at `xBar` (`(ρ, 1)`-strongly quasar-convex).
-/
def IsStronglyStarConvex (ρ : ℝ) (h : E → ℝ) (xBar : E) : Prop :=
  IsStronglyQuasarConvex ρ 1 h xBar
theorem isStronglyStarConvex_def (ρ : ℝ) (h : E → ℝ) (xBar : E) :
    IsStronglyStarConvex ρ h xBar ↔ IsStronglyQuasarConvex ρ 1 h xBar := Iff.rfl
@[simp, grind =] theorem isStronglyStarConvex_iff {ρ : ℝ} {h : E → ℝ} {xBar : E} :
    IsStronglyStarConvex ρ h xBar ↔
      0 ≤ ρ ∧ xBar ∈ argminUniv h ∧ ∀ y : E, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        h (lam • xBar + (1 - lam) • y) ≤
          lam * h xBar + (1 - lam) * h y - (ρ / 2) * lam * (1 - lam) * ‖y - xBar‖ ^ 2 := by
  rw [isStronglyStarConvex_def, isStronglyQuasarConvex_iff]; simp [show (2 : ℝ) - 1 = 1 by norm_num]

/-- Extended-real global `ρ`-strong star-convexity at `xBar` (`(ρ, 1)`-strong quasar-convexity).
-/
def IsERealStronglyStarConvex (ρ : ℝ) (h : E → EReal) (xBar : E) : Prop :=
  IsERealStronglyQuasarConvex ρ 1 h xBar
theorem isERealStronglyStarConvex_def (ρ : ℝ) (h : E → EReal) (xBar : E) :
    IsERealStronglyStarConvex ρ h xBar ↔ IsERealStronglyQuasarConvex ρ 1 h xBar := Iff.rfl
@[simp, grind =] theorem isERealStronglyStarConvex_iff {ρ : ℝ} {h : E → EReal} {xBar : E} :
    IsERealStronglyStarConvex ρ h xBar ↔
      0 ≤ ρ ∧ TauCeti.IsProper h ∧ xBar ∈ argminUniv h ∧
        ∀ y ∈ effectiveDom h, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          lam • xBar + (1 - lam) • y ∈ effectiveDom h ∧
            (h (lam • xBar + (1 - lam) • y)).toReal ≤ lam * (h xBar).toReal +
              (1 - lam) * (h y).toReal - (ρ / 2) * lam * (1 - lam) * ‖y - xBar‖ ^ 2 := by
  rw [isERealStronglyStarConvex_def, isERealStronglyQuasarConvex_iff]
  simp [show (2 : ℝ) - 1 = 1 by norm_num]
@[simp 1100] theorem isERealStronglyStarConvex_coe_iff {ρ : ℝ} {h : E → ℝ} {xBar : E} :
    IsERealStronglyStarConvex ρ (fun x ↦ (h x : EReal)) xBar ↔
      IsStronglyStarConvex ρ h xBar := by simp

/-- Every `ρ`-strongly star-convex function on `K` is `(ρ, 1)`-strongly quasar-convex on `K`. -/
theorem IsStronglyStarConvexOn.isStronglyQuasarConvexOn {ρ : ℝ} {K : Set E} {h : E → ℝ}
    {xBar : E} (hh : IsStronglyStarConvexOn ρ K h xBar) :
    IsStronglyQuasarConvexOn ρ 1 K h xBar := hh
/-- Every extended-real `ρ`-strongly star-convex function is `(ρ, 1)`-strongly quasar-convex. -/
theorem IsERealStronglyStarConvex.isERealStronglyQuasarConvex {ρ : ℝ} {h : E → EReal} {xBar : E}
    (hh : IsERealStronglyStarConvex ρ h xBar) : IsERealStronglyQuasarConvex ρ 1 h xBar := hh
/-- `(ρ, 1)`-strong quasar-convexity coincides with `ρ`-strong star-convexity. -/
theorem isStronglyQuasarConvex_one_iff_isStronglyStarConvex {ρ : ℝ} {h : E → ℝ} {xBar : E} :
    IsStronglyQuasarConvex ρ 1 h xBar ↔ IsStronglyStarConvex ρ h xBar := Iff.rfl
/-- Extended-real `(ρ, 1)`-strong quasar-convexity coincides with `ρ`-strong star-convexity. -/
theorem isERealStronglyStarConvex_one_iff {ρ : ℝ} {h : E → EReal} {xBar : E} :
    IsERealStronglyQuasarConvex ρ 1 h xBar ↔ IsERealStronglyStarConvex ρ h xBar := Iff.rfl

/-- An extended-real `(ρ, γ)`-strongly quasar-convex function with `0 < ρ` has a unique global
minimizer. -/
theorem IsERealStronglyQuasarConvex.argminUniv_eq_singleton {ρ γ : ℝ} {h : E → EReal} {xBar : E}
    (hh : IsERealStronglyQuasarConvex ρ γ h xBar) (hρ : 0 < ρ) : argminUniv h = {xBar} := by
  rcases isERealStronglyQuasarConvex_iff.1 hh with ⟨_, hγ, hp, hxBar, hfor⟩
  ext y; rw [Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hxBar⟩
  have hxy_eq : h y = h xBar :=
    le_antisymm ((mem_argminUniv_iff.1 hy) xBar) ((mem_argminUniv_iff.1 hxBar) y)
  have hxBar_top : h xBar ≠ ⊤ := apply_ne_top_of_mem_argminUniv hp hxBar
  have hy_dom : y ∈ effectiveDom h := mem_effectiveDom_iff.2 (hxy_eq ▸ hxBar_top)
  obtain ⟨hmid_dom, hmid_le⟩ := hfor y hy_dom (1 / 2) ⟨by norm_num, by norm_num⟩
  set m : E := (1 / 2 : ℝ) • xBar + (1 - 1 / 2 : ℝ) • y
  have hm_toReal : (h xBar).toReal ≤ (h m).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hxBar_top (hp.ne_bot xBar),
      EReal.coe_toReal (mem_effectiveDom_iff.1 hmid_dom) (hp.ne_bot m)]
    exact (mem_argminUniv_iff.1 hxBar) m
  have hcomb : γ * (1 / 2) * (h xBar).toReal + (1 - γ * (1 / 2)) * (h y).toReal =
      (h xBar).toReal := by rw [hxy_eq]; ring
  have hquad_nonpos : (γ * ρ / 2) * (1 / 2) * (1 - (1 / 2) / (2 - γ)) * ‖y - xBar‖ ^ 2 ≤ 0 := by
    linarith
  have h1_pos : 0 < 1 - (1 / 2 : ℝ) / (2 - γ) := by
    linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith [hγ.2] : (1 : ℝ) ≤ 2 - γ)]
  have hcoef_pos : 0 < (γ * ρ / 2) * (1 / 2) * (1 - (1 / 2) / (2 - γ)) :=
    mul_pos (mul_pos (div_pos (mul_pos hγ.1 hρ) two_pos) (by norm_num)) h1_pos
  have hnorm0 : ‖y - xBar‖ = 0 := by
    nlinarith [norm_nonneg (y - xBar), nonpos_of_mul_nonpos_right hquad_nonpos hcoef_pos]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

/-- A `(ρ, γ)`-strongly quasar-convex real function with `0 < ρ` has a unique global minimizer. -/
theorem IsStronglyQuasarConvex.argminUniv_eq_singleton {ρ γ : ℝ} {h : E → ℝ} {xBar : E}
    (hh : IsStronglyQuasarConvex ρ γ h xBar) (hρ : 0 < ρ) : argminUniv h = {xBar} := by
  have he : IsERealStronglyQuasarConvex ρ γ (fun x ↦ (h x : EReal)) xBar :=
    isERealStronglyQuasarConvex_coe_iff.2 hh
  simpa using he.argminUniv_eq_singleton hρ
end WeaklyQuasarConvex

section StarQuasiconvex

/-- Star quasi-convexity of `h : E → ℝ` on `K` with respect to `xBar ∈ K`. -/
def IsStarQuasiconvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : Set E) (h : E → ℝ) (xBar : E) : Prop :=
  xBar ∈ K ∧ ∀ x ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
    lam • xBar + (1 - lam) • x ∈ K ∧ h (lam • xBar + (1 - lam) • x) ≤ max (h xBar) (h x)
theorem isStarQuasiconvexOn_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : Set E) (h : E → ℝ) (xBar : E) :
    IsStarQuasiconvexOn K h xBar ↔ xBar ∈ K ∧ ∀ x ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lam • xBar + (1 - lam) • x ∈ K ∧
        h (lam • xBar + (1 - lam) • x) ≤ max (h xBar) (h x) := Iff.rfl
@[simp, grind =] theorem isStarQuasiconvexOn_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {h : E → ℝ} {xBar : E} :
    IsStarQuasiconvexOn K h xBar ↔ xBar ∈ K ∧ ∀ x ∈ K, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lam • xBar + (1 - lam) • x ∈ K ∧
        h (lam • xBar + (1 - lam) • x) ≤ max (h xBar) (h x) := Iff.rfl

/-- Global star quasi-convexity of `h : E → ℝ` with respect to `xBar`. -/
def IsStarQuasiconvex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : E → ℝ) (xBar : E) : Prop := IsStarQuasiconvexOn Set.univ h xBar
theorem isStarQuasiconvex_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : E → ℝ) (xBar : E) :
    IsStarQuasiconvex h xBar ↔ IsStarQuasiconvexOn Set.univ h xBar := Iff.rfl
@[simp, grind =] theorem isStarQuasiconvex_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h : E → ℝ} {xBar : E} :
    IsStarQuasiconvex h xBar ↔ ∀ x : E, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      h (lam • xBar + (1 - lam) • x) ≤ max (h xBar) (h x) := by
  simp [isStarQuasiconvex_def]

/-- Every quasiconvex function on `K` is star quasi-convex with respect to any `xBar ∈ K`. -/
theorem _root_.QuasiconvexOn.isStarQuasiconvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {h : E → ℝ} {xBar : E} (hh : QuasiconvexOn ℝ K h) (hxBar : xBar ∈ K) :
    IsStarQuasiconvexOn K h xBar := by
  obtain ⟨hK, hle⟩ := quasiconvexOn_iff_le_max.1 hh
  refine ⟨hxBar, fun x hx lam hlam ↦ ?_⟩
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.2 hlam.2
  have hsum : lam + (1 - lam) = 1 := add_sub_cancel _ _
  exact ⟨hK hxBar hx hlam.1 h1lam hsum, hle hxBar hx hlam.1 h1lam hsum⟩
end StarQuasiconvex

section HierarchyImplications
variable {E : Type*} [NormedAddCommGroup E]

section NormedSpace
variable [NormedSpace ℝ E]

/-- Every convex function on `K` with `xBar ∈ argminOn K h` is `γ`-quasar-convex on `K` for every
`γ ∈ Set.Ioc 0 1`. -/
theorem _root_.ConvexOn.isQuasarConvexOn {K : Set E} {h : E → ℝ} {xBar : E}
    (hh : ConvexOn ℝ K h) (hxBar : xBar ∈ argminOn K h) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    IsQuasarConvexOn γ K h xBar := by
  refine isQuasarConvexOn_iff.2 ⟨hγ, hxBar, fun x hx lam hlam ↦ ?_⟩
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.2 hlam.2
  have hsum : lam + (1 - lam) = 1 := add_sub_cancel _ _
  have hxBarK : xBar ∈ K := (mem_argminOn_iff.1 hxBar).1
  refine ⟨hh.1 hxBarK hx hlam.1 h1lam hsum, ?_⟩
  have hconv := hh.2 hxBarK hx hlam.1 h1lam hsum; simp only [smul_eq_mul] at hconv
  have hmin : h xBar ≤ h x := (mem_argminOn_iff.1 hxBar).2 x hx
  nlinarith [mul_nonneg (sub_nonneg.2 hγ.2) hlam.1]
/-- Every globally convex function with `xBar ∈ argminUniv h` is `γ`-quasar-convex for every
`γ ∈ Set.Ioc 0 1`. -/
theorem _root_.ConvexOn.isQuasarConvex {h : E → ℝ} {xBar : E}
    (hh : ConvexOn ℝ Set.univ h) (hxBar : xBar ∈ argminUniv h) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    IsQuasarConvex γ h xBar := hh.isQuasarConvexOn (by simpa using hxBar) hγ
/-- Every `γ`-quasar-convex function on `K` is `(ρ, γ)`-weakly quasar-convex on `K` for every
`0 ≤ ρ`. -/
theorem IsQuasarConvexOn.isWeaklyQuasarConvexOn {γ ρ : ℝ} {K : Set E} {h : E → ℝ} {xBar : E}
    (hh : IsQuasarConvexOn γ K h xBar) (hρ : 0 ≤ ρ) : IsWeaklyQuasarConvexOn ρ γ K h xBar :=
  IsWeaklyQuasarConvexOn.mono_rho hh hρ
/-- Every globally `γ`-quasar-convex function is `(ρ, γ)`-weakly quasar-convex for every `0 ≤ ρ`.
-/
theorem IsQuasarConvex.isWeaklyQuasarConvex {γ ρ : ℝ} {h : E → ℝ} {xBar : E}
    (hh : IsQuasarConvex γ h xBar) (hρ : 0 ≤ ρ) : IsWeaklyQuasarConvex ρ γ h xBar :=
  IsQuasarConvexOn.isWeaklyQuasarConvexOn hh hρ
end NormedSpace

section InnerProductSpace
variable [InnerProductSpace ℝ E]

private lemma isWeaklyConvexOn_secant {ρ : ℝ} {K : Set E} {h : E → ℝ}
    (hh : IsWeaklyConvexOn ρ K h) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    h (a • x + b • y) ≤ a * h x + b * h y + (ρ / 2) * a * b * ‖x - y‖ ^ 2 := by
  have hc := (isWeaklyConvexOn_iff.1 hh).2 hx hy ha hb hab; simp only [smul_eq_mul] at hc
  have hba : b = 1 - a := eq_sub_of_add_eq' hab
  subst hba; rw [norm_affine_combo_sq a x y] at hc; linarith

/-- Every `ρ`-weakly convex function on `K` (`0 ≤ ρ`) with `xBar ∈ argminOn K h` is
`(ρ / γ, γ)`-weakly quasar-convex on `K` for every `γ ∈ Set.Ioc 0 1`. -/
theorem IsWeaklyConvexOn.isWeaklyQuasarConvexOn_div {ρ γ : ℝ} {K : Set E} {h : E → ℝ} {xBar : E}
    (hh : IsWeaklyConvexOn ρ K h) (hρ : 0 ≤ ρ) (hxBar : xBar ∈ argminOn K h)
    (hγ : γ ∈ Set.Ioc 0 1) : IsWeaklyQuasarConvexOn (ρ / γ) γ K h xBar := by
  refine isWeaklyQuasarConvexOn_iff.2 ⟨div_nonneg hρ hγ.1.le, hγ, hxBar, fun x hx lam hlam ↦ ?_⟩
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.2 hlam.2
  have hsum : lam + (1 - lam) = 1 := add_sub_cancel _ _
  refine ⟨(isWeaklyConvexOn_iff.1 hh).1 (mem_argminOn_iff.1 hxBar).1 hx hlam.1 h1lam hsum, ?_⟩
  have hsec := isWeaklyConvexOn_secant hh (mem_argminOn_iff.1 hxBar).1 hx hlam.1 h1lam hsum
  rw [norm_sub_rev xBar x] at hsec
  have hmin : h xBar ≤ h x := (mem_argminOn_iff.1 hxBar).2 x hx
  have hval : lam * h xBar + (1 - lam) * h x ≤ γ * lam * h xBar + (1 - γ * lam) * h x := by
    nlinarith [mul_nonneg (sub_nonneg.2 hγ.2) hlam.1]
  have hdiv_le : lam / (2 - γ) ≤ lam := div_le_self hlam.1 (by linarith [hγ.2])
  have hcoeff : 0 ≤ (ρ / 2) * lam * ‖x - xBar‖ ^ 2 := by
    have hlam0 : 0 ≤ lam := hlam.1; positivity
  have hcurv1 : (ρ / 2) * lam * (1 - lam) * ‖x - xBar‖ ^ 2 ≤
      (ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 := by nlinarith
  have hcurv2 : (ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 =
      (γ * (ρ / γ) / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 := by
    rw [mul_div_cancel₀ _ hγ.1.ne']
  linarith

/-- Every `ρ`-weakly convex function on `K` (`0 ≤ ρ`) with `xBar ∈ argminOn K h` is
`(ρ, 1)`-weakly quasar-convex on `K`. -/
theorem IsWeaklyConvexOn.isWeaklyQuasarConvexOn {ρ : ℝ} {K : Set E} {h : E → ℝ} {xBar : E}
    (hh : IsWeaklyConvexOn ρ K h) (hρ : 0 ≤ ρ) (hxBar : xBar ∈ argminOn K h) :
    IsWeaklyQuasarConvexOn ρ 1 K h xBar := by
  simpa using hh.isWeaklyQuasarConvexOn_div hρ hxBar ⟨zero_lt_one, le_rfl⟩
/-- Every globally `ρ`-weakly convex function (`0 ≤ ρ`) with `xBar ∈ argminUniv h` is
`(ρ, 1)`-weakly quasar-convex. -/
theorem IsWeaklyConvex.isWeaklyQuasarConvex {ρ : ℝ} {h : E → ℝ} {xBar : E}
    (hh : IsWeaklyConvex ρ h) (hρ : 0 ≤ ρ) (hxBar : xBar ∈ argminUniv h) :
    IsWeaklyQuasarConvex ρ 1 h xBar :=
  IsWeaklyConvexOn.isWeaklyQuasarConvexOn hh hρ (by simpa using hxBar)
/-- Every globally `ρ`-weakly convex function (`0 ≤ ρ`) with `xBar ∈ argminUniv h` is
`(ρ / γ, γ)`-weakly quasar-convex for every `γ ∈ Set.Ioc 0 1`. -/
theorem IsWeaklyConvex.isWeaklyQuasarConvex_div {ρ γ : ℝ} {h : E → ℝ} {xBar : E}
    (hh : IsWeaklyConvex ρ h) (hρ : 0 ≤ ρ) (hxBar : xBar ∈ argminUniv h)
    (hγ : γ ∈ Set.Ioc 0 1) : IsWeaklyQuasarConvex (ρ / γ) γ h xBar :=
  IsWeaklyConvexOn.isWeaklyQuasarConvexOn_div hh hρ (by simpa using hxBar) hγ
end InnerProductSpace
end HierarchyImplications

/-! ### Proximity Operator, Moreau Envelope, Proximal Residual, and Linear Convergence Rates -/

section ProximalAndMoreau
variable {E : Type*} [NormedAddCommGroup E]

/-- Constrained proximity set `Prox_{β h}(K, z)` of `h : E → EReal` on `K : Set E` with step
parameter `β`. -/
noncomputable def proximalSetOn (K : Set E) (β : ℝ) (h : E → EReal) (z : E) : Set E :=
  argminOn K (fun x ↦ h x + ((‖z - x‖ ^ 2 / (2 * β) : ℝ) : EReal))
theorem proximalSetOn_def (K : Set E) (β : ℝ) (h : E → EReal) (z : E) :
    proximalSetOn K β h z =
      argminOn K (fun x ↦ h x + ((‖z - x‖ ^ 2 / (2 * β) : ℝ) : EReal)) := rfl
@[simp, grind =] theorem mem_proximalSetOn_iff {K : Set E} {β : ℝ} {h : E → EReal} {z x : E} :
    x ∈ proximalSetOn K β h z ↔ x ∈ K ∧ ∀ y ∈ K,
      h x + ((‖z - x‖ ^ 2 / (2 * β) : ℝ) : EReal) ≤
        h y + ((‖z - y‖ ^ 2 / (2 * β) : ℝ) : EReal) := Iff.rfl
/-- Unconstrained proximity set `Prox_{β h}(z)` of `h : E → EReal` with step parameter `β`. -/
noncomputable def proximalSet (β : ℝ) (h : E → EReal) (z : E) : Set E :=
  proximalSetOn Set.univ β h z
theorem proximalSet_def (β : ℝ) (h : E → EReal) (z : E) :
    proximalSet β h z = proximalSetOn Set.univ β h z := rfl
@[simp, grind =] theorem mem_proximalSet_iff {β : ℝ} {h : E → EReal} {z x : E} :
    x ∈ proximalSet β h z ↔ ∀ y : E,
      h x + ((‖z - x‖ ^ 2 / (2 * β) : ℝ) : EReal) ≤
        h y + ((‖z - y‖ ^ 2 / (2 * β) : ℝ) : EReal) := by simp [proximalSet_def]
@[simp] theorem proximalSetOn_univ (β : ℝ) (h : E → EReal) (z : E) :
    proximalSetOn Set.univ β h z = proximalSet β h z := rfl
/-- For `0 < β`, `proximalSet β h z` agrees with
`TauCeti.moreauYosidaResolvent h (Real.toNNReal β) z`. -/
theorem proximalSet_eq_moreauYosidaResolvent {β : ℝ} (hβ : 0 < β) (h : E → EReal) (z : E) :
    proximalSet β h z = TauCeti.moreauYosidaResolvent h (Real.toNNReal β) z := by
  have hτ : 0 < Real.toNNReal β := Real.toNNReal_pos.2 hβ
  have hτ_coe : (Real.toNNReal β : ℝ) = β := Real.coe_toNNReal β hβ.le
  ext x; rw [mem_proximalSet_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, hτ_coe]
/-- Extended-real Moreau envelope `⨅ y, h y + ‖x - y‖ ^ 2 / (2 * β)`. -/
noncomputable def moreauEnvelopeEReal (β : ℝ) (h : E → EReal) (x : E) : EReal :=
  ⨅ y : E, h y + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal)
theorem moreauEnvelopeEReal_def (β : ℝ) (h : E → EReal) (x : E) :
    moreauEnvelopeEReal β h x = ⨅ y : E, h y + ((‖x - y‖ ^ 2 / (2 * β) : ℝ) : EReal) := rfl
/-- For `0 < β`, `moreauEnvelopeEReal β h x` agrees with
`TauCeti.moreauYosida h (Real.toNNReal β) x`. -/
theorem moreauEnvelopeEReal_eq_moreauYosida {β : ℝ} (hβ : 0 < β) (h : E → EReal) (x : E) :
    moreauEnvelopeEReal β h x = TauCeti.moreauYosida h (Real.toNNReal β) x := by
  have hτ : 0 < Real.toNNReal β := Real.toNNReal_pos.2 hβ
  have hτ_coe : (Real.toNNReal β : ℝ) = β := Real.coe_toNNReal β hβ.le
  rw [moreauEnvelopeEReal_def, TauCeti.moreauYosida_eq_iInf]
  refine iInf_congr fun y ↦ ?_
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, hτ_coe]
/-- Real-valued Moreau envelope `(moreauEnvelopeEReal β h x).toReal`. -/
noncomputable def moreauEnvelopeReal (β : ℝ) (h : E → EReal) (x : E) : ℝ :=
  (moreauEnvelopeEReal β h x).toReal
theorem moreauEnvelopeReal_def (β : ℝ) (h : E → EReal) (x : E) :
    moreauEnvelopeReal β h x = (moreauEnvelopeEReal β h x).toReal := rfl
/-- For `0 < β`, `moreauEnvelopeReal β h x` agrees with
`TauCeti.moreauEnvelope h (Real.toNNReal β) x`. -/
theorem moreauEnvelopeReal_eq_moreauEnvelope {β : ℝ} (hβ : 0 < β) (h : E → EReal) (x : E) :
    moreauEnvelopeReal β h x = TauCeti.moreauEnvelope h (Real.toNNReal β) x := by
  rw [moreauEnvelopeReal_def, TauCeti.moreauEnvelope_def, moreauEnvelopeEReal_eq_moreauYosida hβ]
end ProximalAndMoreau

section ProximalResidual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Proximal residual `β⁻¹ • (x - xStar)` at `x` associated with `xStar`. -/
noncomputable def proximalResidual (β : ℝ) (x xStar : E) : E := β⁻¹ • (x - xStar)
theorem proximalResidual_def (β : ℝ) (x xStar : E) :
    proximalResidual β x xStar = β⁻¹ • (x - xStar) := rfl
/-- Norm of the proximal residual `proximalResidual β x xStar`. -/
theorem norm_proximalResidual (β : ℝ) (x xStar : E) :
    ‖proximalResidual β x xStar‖ = |β|⁻¹ * ‖x - xStar‖ := by
  rw [proximalResidual_def, norm_smul, Real.norm_eq_abs, abs_inv]
/-- Norm of the proximal residual when `0 ≤ β`. -/
theorem norm_proximalResidual_of_nonneg {β : ℝ} (hβ : 0 ≤ β) (x xStar : E) :
    ‖proximalResidual β x xStar‖ = β⁻¹ * ‖x - xStar‖ := by
  rw [norm_proximalResidual, abs_of_nonneg hβ]
/-- Norm of the proximal residual when `0 < β`. -/
theorem norm_proximalResidual_of_pos {β : ℝ} (hβ : 0 < β) (x xStar : E) :
    ‖proximalResidual β x xStar‖ = ‖x - xStar‖ / β := by
  rw [norm_proximalResidual_of_nonneg hβ.le, div_eq_inv_mul]
end ProximalResidual

section LinearConvergence
variable {E : Type*} [NormedAddCommGroup E]

/-- A sequence `u : ℕ → E` converges `Q`-linearly to `xStar` if `u` tends to `xStar` and there
exists `r ∈ (0, 1)` such that `‖u (k + 1) - xStar‖ ≤ r * ‖u k - xStar‖` eventually. -/
def ConvergesQLinearlyTo (u : ℕ → E) (xStar : E) : Prop :=
  Tendsto u atTop (𝓝 xStar) ∧
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, ‖u (k + 1) - xStar‖ ≤ r * ‖u k - xStar‖
theorem convergesQLinearlyTo_def (u : ℕ → E) (xStar : E) :
    ConvergesQLinearlyTo u xStar ↔ Tendsto u atTop (𝓝 xStar) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, ‖u (k + 1) - xStar‖ ≤ r * ‖u k - xStar‖ := Iff.rfl
@[simp, grind =] theorem convergesQLinearlyTo_iff {u : ℕ → E} {xStar : E} :
    ConvergesQLinearlyTo u xStar ↔ Tendsto u atTop (𝓝 xStar) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, ‖u (k + 1) - xStar‖ ≤ r * ‖u k - xStar‖ := Iff.rfl
/-- A sequence `u : ℕ → E` converges `R`-linearly to `xStar` if `u` tends to `xStar` and there
exist `r ∈ (0, 1)` and `C > 0` such that `‖u k - xStar‖ ≤ C * r ^ k` eventually. -/
def ConvergesRLinearlyTo (u : ℕ → E) (xStar : E) : Prop :=
  Tendsto u atTop (𝓝 xStar) ∧
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ᶠ k in atTop, ‖u k - xStar‖ ≤ C * r ^ k
theorem convergesRLinearlyTo_def (u : ℕ → E) (xStar : E) :
    ConvergesRLinearlyTo u xStar ↔ Tendsto u atTop (𝓝 xStar) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ᶠ k in atTop, ‖u k - xStar‖ ≤ C * r ^ k := Iff.rfl
@[simp, grind =] theorem convergesRLinearlyTo_iff {u : ℕ → E} {xStar : E} :
    ConvergesRLinearlyTo u xStar ↔ Tendsto u atTop (𝓝 xStar) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ᶠ k in atTop, ‖u k - xStar‖ ≤ C * r ^ k := Iff.rfl
/-- Every `Q`-linearly convergent sequence is `R`-linearly convergent. -/
theorem ConvergesQLinearlyTo.convergesRLinearlyTo {u : ℕ → E} {xStar : E}
    (hu : ConvergesQLinearlyTo u xStar) : ConvergesRLinearlyTo u xStar := by
  rcases convergesQLinearlyTo_iff.1 hu with ⟨htend, r, ⟨hr0, hr1⟩, hev⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  have hstep : ∀ m : ℕ, ‖u (K + m) - xStar‖ ≤ r ^ m * ‖u K - xStar‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc ‖u (K + (m + 1)) - xStar‖ = ‖u ((K + m) + 1) - xStar‖ := by rw [add_assoc]
        _ ≤ r * ‖u (K + m) - xStar‖ := hK (K + m) (Nat.le_add_right K m)
        _ ≤ r * (r ^ m * ‖u K - xStar‖) := mul_le_mul_of_nonneg_left ih hr0.le
        _ = r ^ (m + 1) * ‖u K - xStar‖ := by rw [pow_succ']; ring
  let C : ℝ := (‖u K - xStar‖ + 1) / r ^ K
  refine ⟨htend, r, ⟨hr0, hr1⟩, C, by positivity, eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩⟩
  have hk_eq : K + (k - K) = k := Nat.add_sub_of_le hk
  have hrK_pos : 0 < r ^ K := pow_pos hr0 K
  calc ‖u k - xStar‖ = ‖u (K + (k - K)) - xStar‖ := by rw [hk_eq]
    _ ≤ r ^ (k - K) * ‖u K - xStar‖ := hstep (k - K)
    _ ≤ r ^ (k - K) * (‖u K - xStar‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0.le _)
    _ = C * (r ^ K * r ^ (k - K)) := by dsimp [C]; field_simp
    _ = C * r ^ k := by rw [← pow_add, hk_eq]
/-- On any nontrivial real normed space, `R`-linear convergence does not imply `Q`-linear
convergence. -/
theorem exists_convergesRLinearlyTo_not_convergesQLinearlyTo [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (u : ℕ → E) (xStar : E), ConvergesRLinearlyTo u xStar ∧ ¬ ConvergesQLinearlyTo u xStar := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let u : ℕ → E := fun k ↦ if k % 2 = 0 then ((1 / 2 : ℝ) ^ k) • v else 0
  have hbound : ∀ k : ℕ, ‖u k‖ ≤ (1 / 2 : ℝ) ^ k * ‖v‖ := fun k ↦ by
    dsimp [u]; split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity
  have htend : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (fun k ↦ norm_nonneg (u k)) hbound <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖v‖
  refine ⟨u, 0, ⟨htend, 1 / 2, ⟨by norm_num, by norm_num⟩, ‖v‖, hv_pos,
    eventually_atTop.2 ⟨0, fun k _ ↦ by simpa [mul_comm] using hbound k⟩⟩, fun hq ↦ ?_⟩
  rcases convergesQLinearlyTo_iff.1 hq with ⟨_, r, ⟨_, _⟩, hev⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  let k : ℕ := 2 * K + 1
  have hle := hK k (by omega)
  have huk : u k = 0 := ite_eq_right_iff.2 fun h ↦ by omega
  have huk1 : u (k + 1) = ((1 / 2 : ℝ) ^ (k + 1)) • v := ite_eq_left_iff.2 fun h ↦ by omega
  rw [huk, huk1, sub_zero, sub_zero, norm_zero, mul_zero, norm_smul,
    Real.norm_of_nonneg (by positivity)] at hle
  linarith [show 0 < (1 / 2 : ℝ) ^ (k + 1) * ‖v‖ by positivity]
end LinearConvergence

end NonsmoothOptimization
