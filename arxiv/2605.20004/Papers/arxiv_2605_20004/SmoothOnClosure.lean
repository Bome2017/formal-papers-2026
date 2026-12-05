module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Fréchet Space of Smooth Functions on the Closure of an Open Domain

Fréchet infinite-jet carrier $C^\infty(\overline{\Omega}; \mathbb{R})$ in standard Lean axioms for
Cătălin I. Cârstea, *"A note on several inverse problems with generally random coefficients"*
(`arXiv:2605.20004`). On bounded open sets $\Omega \subset \mathbb{R}^n$, the infinite-jet map
embeds `SmoothOnClosure Ω` as a closed subspace of
$\prod_{k \in \mathbb{N}} C(\overline{\Omega}, \mathcal{L}^k(\mathbb{R}^n; \mathbb{R}))$, giving a
Polish and standard Borel Fréchet algebra with continuous $C^N(\overline{\Omega})$ seminorms and
spatial derivatives.

## Main declarations

* `Papers.arxiv_2605_20004.JetSpace`, `Papers.arxiv_2605_20004.SmoothOnClosure`: multilinear jet
  fibers and smooth real-valued functions $C^\infty(\overline{\Omega}; \mathbb{R})$.
* `Papers.arxiv_2605_20004.SmoothOnClosure.ofContDiffOn`, `SmoothOnClosure.comp₂`,
  `SmoothOnClosure.invOfNeZero`: ambient restriction, smooth composition, and reciprocals.
* `Papers.arxiv_2605_20004.SmoothOnClosure.jetTuple`, `SmoothOnClosure.polishSpace_of_isBounded`,
  `SmoothOnClosure.standardBorelSpace_of_isBounded`, `SmoothOnClosure.cNorm`,
  `SmoothOnClosure.continuous_cNorm`: Fréchet topology, Polish/Borel structure, and $C^N$ seminorms.
* `Papers.arxiv_2605_20004.SmoothOnClosure.lineDeriv`, `SmoothOnClosure.coordDeriv`,
  `SmoothOnClosure.iteratedCoordDeriv`: smooth directional and coordinate spatial derivatives.

## Source correspondence

* `\label{sec:Schrodinger-setup}`: `JetSpace`, `SmoothOnClosure`, `SmoothOnClosure.eval`,
  `SmoothOnClosure.ofContDiffOn`, `SmoothOnClosure.comp₂`, `SmoothOnClosure.invOfNeZero`,
  `SmoothOnClosure.jetTuple`, `SmoothOnClosure.polishSpace_of_isBounded`,
  `SmoothOnClosure.standardBorelSpace_of_isBounded`, `SmoothOnClosure.cNorm`,
  `SmoothOnClosure.continuous_cNorm`, `SmoothOnClosure.memLp_top_eval`,
  `SmoothOnClosure.lineDeriv`, `SmoothOnClosure.coordDeriv`, `SmoothOnClosure.iteratedCoordDeriv`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_20004

open Bornology Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal

/-- The Banach space of continuous `k`-multilinear forms on `ℝ^n`. -/
abbrev JetSpace (n k : ℕ) : Type := EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ
private local instance instSecondCountableJetSpace (n k : ℕ) :
    SecondCountableTopology (JetSpace n k) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n))
      ℝ).toHomeomorph.secondCountableTopology
  | succ k ih =>
    have := ih; exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ).toHomeomorph.secondCountableTopology
private local instance instCompleteSpaceJetSpace (n k : ℕ) : CompleteSpace (JetSpace n k) := by
  induction k with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
    exact (e.toIsometryEquiv.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr
      inferInstance
  | succ k ih =>
    have := ih; let e := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ
    exact (e.toIsometryEquiv.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr
      inferInstance

/-- Smooth real-valued functions $C^\infty(\overline{\Omega}; \mathbb{R})$ whose iterated Fréchet
derivatives of every order on $\Omega$ extend continuously to $\overline{\Omega}$. -/
structure SmoothOnClosure {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) where
  /-- Continuous boundary-extended scalar function on `closure Ω`. -/
  toContinuousMap : C(closure (SetLike.coe Ω), ℝ)
  /-- Continuous `k`-th derivative jet extension on `closure Ω` for every `k : ℕ`. -/
  jet : ∀ k : ℕ, C(closure (SetLike.coe Ω), JetSpace n k)
  /-- Zeroth jet agrees with `toContinuousMap` on `closure Ω`. -/
  jet_zero_apply' : ∀ x : closure (SetLike.coe Ω), jet 0 x 0 = toContinuousMap x
  /-- Ambient zero-extension is `C^∞` on the open set `Ω`. -/
  contDiffOn_extend' :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val toContinuousMap 0) (SetLike.coe Ω)
  /-- Each `k`-th jet agrees with `iteratedFDeriv ℝ k` on `Ω`. -/
  jet_eq_iteratedFDeriv' : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω),
    jet k ⟨x, subset_closure hx⟩ =
      iteratedFDeriv ℝ k (Function.extend Subtype.val toContinuousMap 0) x

namespace SmoothOnClosure
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
private lemma denseRange_open_to_closure :
    DenseRange (fun x : Ω ↦ (⟨x.1, subset_closure x.2⟩ : closure (SetLike.coe Ω))) := fun y ↦
  mem_closure_iff.mpr fun _ hV hyV ↦ by
    rcases isOpen_induced_iff.mp hV with ⟨W, hW, rfl⟩
    rcases mem_closure_iff.mp y.2 W hW hyV with ⟨z, hzW, hzΩ⟩
    exact ⟨⟨z, subset_closure hzΩ⟩, hzW, ⟨⟨z, hzΩ⟩, rfl⟩⟩
private lemma extend_apply_of_mem_closure (g : C(closure (SetLike.coe Ω), ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (SetLike.coe Ω)) :
    Function.extend Subtype.val g 0 x = g ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply g (0 : EuclideanSpace ℝ (Fin n) → ℝ) ⟨x, hx⟩
private lemma iteratedFDeriv_extend_eq (g : C(closure (SetLike.coe Ω), ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ y (hy : y ∈ Ω), g ⟨y, subset_closure hy⟩ = f y)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    iteratedFDeriv ℝ k (Function.extend Subtype.val g 0) x = iteratedFDeriv ℝ k f x := by
  have heq : Function.extend Subtype.val g 0 =ᶠ[𝓝 x] f := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    rw [extend_apply_of_mem_closure g (subset_closure hy), hf y hy]
  exact (heq.iteratedFDeriv ℝ k).self_of_nhds

/-- Evaluation of `SmoothOnClosure Ω` as real-valued functions on `closure Ω`. -/
instance instFunLike : FunLike (SmoothOnClosure Ω) (closure (SetLike.coe Ω)) ℝ where
  coe q := q.toContinuousMap
  coe_injective q₁ q₂ h := by
    have hmap : q₁.toContinuousMap = q₂.toContinuousMap := ContinuousMap.ext (congrFun h)
    have hjet : q₁.jet = q₂.jet := funext fun k ↦ ContinuousMap.ext <| congrFun <|
      denseRange_open_to_closure.equalizer (q₁.jet k).continuous (q₂.jet k).continuous <|
        funext fun x ↦ (q₁.jet_eq_iteratedFDeriv' k x.1 x.2).trans
          (hmap ▸ (q₂.jet_eq_iteratedFDeriv' k x.1 x.2).symm)
    cases q₁; cases q₂; cases hmap; cases hjet; rfl
/-- Pointwise extensionality of `SmoothOnClosure Ω` on `closure Ω`. -/
@[ext] theorem ext {q₁ q₂ : SmoothOnClosure Ω} (h : ∀ x : closure (SetLike.coe Ω), q₁ x = q₂ x) :
    q₁ = q₂ := DFunLike.ext q₁ q₂ h
/-- Two elements of `SmoothOnClosure Ω` coincide whenever they agree on the open set `Ω`. -/
theorem ext_of_eqOn_open {q₁ q₂ : SmoothOnClosure Ω}
    (h : ∀ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω),
      q₁ ⟨x, subset_closure hx⟩ = q₂ ⟨x, subset_closure hx⟩) : q₁ = q₂ :=
  ext <| congrFun <| denseRange_open_to_closure.equalizer q₁.toContinuousMap.continuous
    q₂.toContinuousMap.continuous (funext fun x ↦ h x.1 x.2)

section Eval
variable (q : SmoothOnClosure Ω)
@[simp, grind =] theorem toContinuousMap_apply (x : closure (SetLike.coe Ω)) :
    q.toContinuousMap x = q x := by rfl
@[simp, grind =] theorem jet_zero_apply (x : closure (SetLike.coe Ω))
    (v : Fin 0 → EuclideanSpace ℝ (Fin n)) : q.jet 0 x v = q x := by
  rw [Subsingleton.elim v 0]; exact q.jet_zero_apply' x
/-- Ambient evaluation of `q : SmoothOnClosure Ω` on `ℝ^n`, extending by `0` outside `closure Ω`. -/
def eval (x : EuclideanSpace ℝ (Fin n)) : ℝ := Function.extend Subtype.val q.toContinuousMap 0 x
@[simp, grind =] theorem eval_of_mem_closure {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (SetLike.coe Ω)) : q.eval x = q ⟨x, hx⟩ :=
  extend_apply_of_mem_closure q.toContinuousMap hx
@[simp] theorem eval_of_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    q.eval x = q ⟨x, subset_closure hx⟩ := q.eval_of_mem_closure (subset_closure hx)
/-- Outside `closure Ω`, the ambient extension `eval` vanishes. -/
theorem eval_of_notMem_closure {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ closure (SetLike.coe Ω)) :
    q.eval x = 0 := Function.extend_apply' _ _ _ fun ⟨⟨_, hy⟩, h⟩ ↦ hx (h ▸ hy)
/-- The ambient extension `eval` is continuous on `closure Ω`. -/
theorem continuousOn_eval : ContinuousOn q.eval (closure (SetLike.coe Ω)) :=
  continuousOn_iff_continuous_domRestrict.mpr <| q.toContinuousMap.continuous.congr fun _ ↦ by simp
/-- The ambient extension `eval` is `C^∞` on the open set `Ω`. -/
theorem contDiffOn_eval : ContDiffOn ℝ ∞ q.eval (SetLike.coe Ω) := q.contDiffOn_extend'
/-- At every interior point `x ∈ Ω`, `eval` is `C^∞` in a neighborhood of `x`. -/
theorem contDiffAt_eval {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : ContDiffAt ℝ ∞ q.eval x :=
  q.contDiffOn_eval.contDiffAt (Ω.isOpen.mem_nhds hx)
/-- On `Ω`, `q.jet k` equals the `k`-th iterated Fréchet derivative of `q.eval`. -/
theorem jet_eq_iteratedFDeriv (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    q.jet k ⟨x, subset_closure hx⟩ = iteratedFDeriv ℝ k q.eval x := q.jet_eq_iteratedFDeriv' k x hx
end Eval
/-- Extensionality of `SmoothOnClosure Ω` via ambient evaluations on `Ω`. -/
theorem ext_eval_open {q₁ q₂ : SmoothOnClosure Ω} (h : ∀ x ∈ SetLike.coe Ω, q₁.eval x = q₂.eval x) :
    q₁ = q₂ := ext_of_eqOn_open fun x hx ↦ by simpa [eval_of_mem _ hx] using h x hx

section OfContDiffOn
variable {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hsub : closure (SetLike.coe Ω) ⊆ U)
  (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiffOn ℝ ∞ f U)
/-- Restrict a function that is `C^∞` on an open neighborhood `U` of `closure Ω`. -/
def ofContDiffOn : SmoothOnClosure Ω where
  toContinuousMap :=
    ⟨fun x ↦ f x.1, hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ hsub x.2⟩
  jet k := ⟨fun x ↦ iteratedFDeriv ℝ k f x.1,
    ((hf.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).congr fun _ hy ↦
      (iteratedFDerivWithin_of_isOpen k hU hy).symm).comp_continuous
        continuous_subtype_val fun x ↦ hsub x.2⟩
  jet_zero_apply' _ := rfl
  contDiffOn_extend' := (hf.mono (subset_closure.trans hsub)).congr fun _ hx ↦
    extend_apply_of_mem_closure _ (subset_closure hx)
  jet_eq_iteratedFDeriv' k _ hx := (iteratedFDeriv_extend_eq _ (fun _ _ ↦ rfl) k hx).symm
@[simp, grind =] theorem ofContDiffOn_apply (x : closure (SetLike.coe Ω)) :
    ofContDiffOn hU hsub f hf x = f x.1 := by rfl
@[grind =] theorem ofContDiffOn_eval {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (SetLike.coe Ω)) :
    (ofContDiffOn hU hsub f hf).eval x = f x := by simp [eval_of_mem_closure _ hx]
@[simp, grind =] theorem ofContDiffOn_jet (k : ℕ) (x : closure (SetLike.coe Ω)) :
    (ofContDiffOn hU hsub f hf).jet k x = iteratedFDeriv ℝ k f x.1 := by rfl
end OfContDiffOn

/-! ### Algebraic Structure and Smooth Composition -/

/-- Constant smooth function on `closure Ω`. -/
def const (c : ℝ) : SmoothOnClosure Ω :=
  ofContDiffOn isOpen_univ (subset_univ _) (fun _ ↦ c) contDiffOn_const
@[simp, grind =] theorem const_apply (c : ℝ) (x : closure (SetLike.coe Ω)) : const c x = c := by rfl
@[grind =] theorem const_eval (c : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (SetLike.coe Ω)) : (const (Ω := Ω) c).eval x = c := by simp [const, hx]
/-- Zero smooth function on `closure Ω`. -/
instance instZero : Zero (SmoothOnClosure Ω) := ⟨const 0⟩
/-- Unit constant smooth function on `closure Ω`. -/
instance instOne : One (SmoothOnClosure Ω) := ⟨const 1⟩
@[simp, grind =] theorem zero_apply (x : closure (SetLike.coe Ω)) :
    (0 : SmoothOnClosure Ω) x = 0 := by rfl
@[simp, grind =] theorem one_apply (x : closure (SetLike.coe Ω)) :
    (1 : SmoothOnClosure Ω) x = 1 := by rfl
@[simp] theorem zero_jet (k : ℕ) : (0 : SmoothOnClosure Ω).jet k = 0 := by
  ext x v; change iteratedFDeriv ℝ k (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x.1 v = 0; simp
/-- Pointwise addition on `SmoothOnClosure Ω`. -/
instance instAdd : Add (SmoothOnClosure Ω) where
  add q₁ q₂ :=
    { toContinuousMap := q₁.toContinuousMap + q₂.toContinuousMap, jet k := q₁.jet k + q₂.jet k
      jet_zero_apply' _ := by simp
      contDiffOn_extend' := (q₁.contDiffOn_eval.add q₂.contDiffOn_eval).congr fun x hx ↦ by
        simpa [eval_of_mem _ hx] using extend_apply_of_mem_closure
          (q₁.toContinuousMap + q₂.toContinuousMap) (subset_closure hx)
      jet_eq_iteratedFDeriv' k x hx := by
        rw [iteratedFDeriv_extend_eq _ (f := q₁.eval + q₂.eval)
          (fun _ hy ↦ by simp [eval_of_mem _ hy]) k hx, iteratedFDeriv_add_apply
          ((q₁.contDiffAt_eval hx).of_le (by simp)) ((q₂.contDiffAt_eval hx).of_le (by simp))]
        simp [q₁.jet_eq_iteratedFDeriv k hx, q₂.jet_eq_iteratedFDeriv k hx] }
/-- Pointwise real scalar multiplication on `SmoothOnClosure Ω`. -/
instance instSMul : SMul ℝ (SmoothOnClosure Ω) where
  smul c q :=
    { toContinuousMap := c • q.toContinuousMap, jet k := c • q.jet k, jet_zero_apply' _ := by simp
      contDiffOn_extend' := (q.contDiffOn_eval.const_smul c).congr fun x hx ↦ by
        simpa [eval_of_mem _ hx] using
          extend_apply_of_mem_closure (c • q.toContinuousMap) (subset_closure hx)
      jet_eq_iteratedFDeriv' k x hx := by
        rw [iteratedFDeriv_extend_eq _ (f := c • q.eval) (fun _ hy ↦ by simp [eval_of_mem _ hy])
          k hx, iteratedFDeriv_const_smul_apply ((q.contDiffAt_eval hx).of_le (by simp))]
        simp [q.jet_eq_iteratedFDeriv k hx] }
/-- Pointwise negation on `SmoothOnClosure Ω`. -/
instance instNeg : Neg (SmoothOnClosure Ω) := ⟨fun q ↦ (-1 : ℝ) • q⟩
/-- Pointwise subtraction on `SmoothOnClosure Ω`. -/
instance instSub : Sub (SmoothOnClosure Ω) := ⟨fun q₁ q₂ ↦ q₁ + (-q₂)⟩
@[simp, grind =] theorem smul_apply (c : ℝ) (q : SmoothOnClosure Ω) (x : closure (SetLike.coe Ω)) :
    (c • q) x = c * q x := by rfl
@[simp, grind =] theorem smul_jet (c : ℝ) (q : SmoothOnClosure Ω) (k : ℕ) :
    (c • q).jet k = c • q.jet k := by rfl
@[simp, grind =] theorem neg_apply (q : SmoothOnClosure Ω) (x : closure (SetLike.coe Ω)) :
    (-q) x = -q x := by change ((-1 : ℝ) • q) x = -q x; simp
@[simp, grind =] theorem neg_jet (q : SmoothOnClosure Ω) (k : ℕ) : (-q).jet k = -q.jet k :=
  neg_one_smul ℝ (q.jet k)
section AddSub
variable (q₁ q₂ : SmoothOnClosure Ω) (x : closure (SetLike.coe Ω)) (k : ℕ)
@[simp, grind =] theorem add_apply : (q₁ + q₂) x = q₁ x + q₂ x := by rfl
@[simp, grind =] theorem add_jet : (q₁ + q₂).jet k = q₁.jet k + q₂.jet k := by rfl
@[simp, grind =] theorem sub_apply : (q₁ - q₂) x = q₁ x - q₂ x := by
  change (q₁ + -q₂) x = q₁ x - q₂ x; simp [sub_eq_add_neg]
@[simp, grind =] theorem sub_jet : (q₁ - q₂).jet k = q₁.jet k - q₂.jet k := by
  change (q₁ + -q₂).jet k = q₁.jet k - q₂.jet k; simp [sub_eq_add_neg]
end AddSub

section Comp₂
variable {V : Set (ℝ × ℝ)} (hV : IsOpen V) (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g V)
  (q₁ q₂ : SmoothOnClosure Ω) (hmem : ∀ x : closure (SetLike.coe Ω), (q₁ x, q₂ x) ∈ V)
private def comp₂Map : C(closure (SetLike.coe Ω), ℝ) :=
  ⟨fun x ↦ g (q₁ x, q₂ x), hg.continuousOn.comp_continuous
    (q₁.toContinuousMap.continuous.prodMk q₂.toContinuousMap.continuous) hmem⟩
/-- Compose `(q₁, q₂)` with a `C^∞` map `g : ℝ × ℝ → ℝ` on an open neighborhood `V` of its range. -/
def comp₂ : SmoothOnClosure Ω where
  toContinuousMap := comp₂Map g hg q₁ q₂ hmem
  jet k := ⟨fun x ↦ ((ftaylorSeries ℝ g (q₁ x, q₂ x)).taylorComp
      (fun m ↦ (q₁.jet m x).prod (q₂.jet m x))) k, by
    classical
    simp only [FormalMultilinearSeries.taylorComp]
    refine continuous_finsetSum _ fun c _ ↦ ?_
    let B := c.compAlongOrderedFinpartitionL ℝ (EuclideanSpace ℝ (Fin n)) (ℝ × ℝ) ℝ
    have h1 := ((hg.continuousOn_iteratedFDerivWithin (by simp) hV.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedFDerivWithin_of_isOpen c.length hV hy).symm).comp_continuous
        (q₁.toContinuousMap.continuous.prodMk q₂.toContinuousMap.continuous) hmem
    have h2 := continuous_pi fun i : Fin c.length ↦ (ContinuousMultilinearMap.prodL ℝ
      (fun _ : Fin (c.partSize i) ↦ EuclideanSpace ℝ (Fin n)) ℝ ℝ).continuous.comp
        ((q₁.jet (c.partSize i)).continuous.prodMk (q₂.jet (c.partSize i)).continuous)
    exact B.continuous_uncurry_of_multilinear.comp (h1.prodMk h2)⟩
  jet_zero_apply' _ := by
    simp only [ContinuousMap.coe_mk, FormalMultilinearSeries.taylorComp, Fintype.sum_unique,
      OrderedFinpartition.default_eq]; rfl
  contDiffOn_extend' := (hg.comp (q₁.contDiffOn_eval.prodMk q₂.contDiffOn_eval) (fun x hx ↦ by
      simpa [eval_of_mem _ hx] using hmem ⟨x, subset_closure hx⟩)).congr fun x hx ↦ by
    simpa [comp₂Map, eval_of_mem _ hx] using
      extend_apply_of_mem_closure (comp₂Map g hg q₁ q₂ hmem) (subset_closure hx)
  jet_eq_iteratedFDeriv' k x hx := by
    let x₀ : closure (SetLike.coe Ω) := ⟨x, subset_closure hx⟩
    let p : EuclideanSpace ℝ (Fin n) → ℝ × ℝ := fun y ↦ (q₁.eval y, q₂.eval y)
    rw [iteratedFDeriv_extend_eq (comp₂Map g hg q₁ q₂ hmem) (f := g ∘ p)
      (fun _ hy ↦ by simp [comp₂Map, p, eval_of_mem _ hy]) k hx,
      iteratedFDeriv_comp (hg.contDiffAt (hV.mem_nhds
        (by simpa [p, eval_of_mem _ hx] using hmem x₀)))
        ((q₁.contDiffAt_eval hx).prodMk (q₂.contDiffAt_eval hx)) (by simp)]
    change (ftaylorSeries ℝ g (q₁ x₀, q₂ x₀)).taylorComp
      (fun m ↦ (q₁.jet m x₀).prod (q₂.jet m x₀)) k =
      (ftaylorSeries ℝ g (p x)).taylorComp (ftaylorSeries ℝ p x) k
    have hp_eq : p x = (q₁ x₀, q₂ x₀) := by simp [p, x₀, eval_of_mem _ hx]
    have hft_eq : ftaylorSeries ℝ p x = fun m ↦ (q₁.jet m x₀).prod (q₂.jet m x₀) :=
      funext fun m ↦ by
        change iteratedFDeriv ℝ m p x = _
        rw [iteratedFDeriv_prodMk ((q₁.contDiffAt_eval hx).of_le (by simp))
          ((q₂.contDiffAt_eval hx).of_le (by simp)) le_rfl,
          q₁.jet_eq_iteratedFDeriv m hx, q₂.jet_eq_iteratedFDeriv m hx]
    rw [hp_eq, hft_eq]
@[simp, grind =] theorem comp₂_apply (x : closure (SetLike.coe Ω)) :
    comp₂ hV g hg q₁ q₂ hmem x = g (q₁ x, q₂ x) := by rfl
end Comp₂
/-- Pointwise multiplication on `SmoothOnClosure Ω`. -/
instance instMul : Mul (SmoothOnClosure Ω) :=
  ⟨fun q₁ q₂ ↦ comp₂ isOpen_univ (fun p ↦ p.1 * p.2)
    (contDiff_fst.mul contDiff_snd).contDiffOn q₁ q₂ (fun _ ↦ mem_univ _)⟩
@[simp, grind =] theorem mul_apply (q₁ q₂ : SmoothOnClosure Ω) (x : closure (SetLike.coe Ω)) :
    (q₁ * q₂) x = q₁ x * q₂ x := by rfl
/-- Commutative ring structure on `SmoothOnClosure Ω`. -/
instance instCommRing : CommRing (SmoothOnClosure Ω) where
  add_assoc _ _ _ := (by ext x; simp [add_assoc]); add_comm _ _ := (by ext x; simp [add_comm])
  zero_add _ := (by ext x; simp); add_zero _ := (by ext x; simp); nsmul := nsmulRec
  zsmul := zsmulRec; neg_add_cancel _ := (by ext x; simp)
  left_distrib _ _ _ := (by ext x; simp [mul_add])
  right_distrib _ _ _ := (by ext x; simp [add_mul])
  zero_mul _ := (by ext x; simp); mul_zero _ := (by ext x; simp)
  mul_assoc _ _ _ := (by ext x; simp [mul_assoc]); mul_comm _ _ := (by ext x; simp [mul_comm])
  one_mul _ := (by ext x; simp); mul_one _ := (by ext x; simp)
/-- Real vector space structure on `SmoothOnClosure Ω`. -/
instance instModule : Module ℝ (SmoothOnClosure Ω) where
  one_smul _ := (by ext x; simp); mul_smul _ _ _ := (by ext x; simp [mul_assoc])
  smul_zero _ := (by ext x; simp); smul_add _ _ _ := (by ext x; simp [mul_add])
  add_smul _ _ _ := (by ext x; simp [add_mul]); zero_smul _ := (by ext x; simp)
/-- Commutative `ℝ`-algebra structure on `SmoothOnClosure Ω`. -/
instance instAlgebra : Algebra ℝ (SmoothOnClosure Ω) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext x; simp [mul_assoc])
    (fun _ _ _ ↦ by ext x; simp [mul_left_comm])
@[simp, grind =] theorem algebraMap_apply (c : ℝ) (x : closure (SetLike.coe Ω)) :
    algebraMap ℝ (SmoothOnClosure Ω) c x = c := by change (c • (1 : SmoothOnClosure Ω)) x = c; simp
section Inv
variable (q : SmoothOnClosure Ω) (hq : ∀ x : closure (SetLike.coe Ω), q x ≠ 0)
/-- Pointwise reciprocal of `q : SmoothOnClosure Ω` when `q x ≠ 0` everywhere on `closure Ω`. -/
def invOfNeZero : SmoothOnClosure Ω :=
  comp₂ (isOpen_ne.preimage continuous_fst) (fun p ↦ p.1⁻¹)
    (contDiffOn_fst.inv fun _ hp ↦ hp) q 0 (fun x ↦ hq x)
@[simp, grind =] theorem invOfNeZero_apply (x : closure (SetLike.coe Ω)) :
    q.invOfNeZero hq x = (q x)⁻¹ := by rfl
@[simp] theorem mul_invOfNeZero : q * q.invOfNeZero hq = 1 := by ext x; simp [hq x]
end Inv

/-! ### Fréchet Jet Topology, Polish Structure, and $C^N(\overline{\Omega})$ Seminorms -/

/-- The infinite-jet embedding of `SmoothOnClosure Ω` into `∀ k : ℕ, C(closure Ω, JetSpace n k)`. -/
def jetTuple (q : SmoothOnClosure Ω) : ∀ k : ℕ, C(closure (SetLike.coe Ω), JetSpace n k) := q.jet
/-- The infinite-jet map `jetTuple` is injective. -/
theorem jetTuple_injective : Function.Injective (jetTuple (Ω := Ω)) := fun _ _ h ↦ ext fun x ↦ by
  simpa [jetTuple] using
    congrArg (fun M : JetSpace n 0 ↦ M 0) (congrFun (congrArg DFunLike.coe (congrFun h 0)) x)
/-- Fréchet topology on `SmoothOnClosure Ω` induced by the infinite-jet embedding `jetTuple`. -/
instance instTopologicalSpace : TopologicalSpace (SmoothOnClosure Ω) :=
  TopologicalSpace.induced jetTuple inferInstance
/-- Borel measurable space on `SmoothOnClosure Ω` associated with its Fréchet jet topology. -/
instance instMeasurableSpace : MeasurableSpace (SmoothOnClosure Ω) := borel (SmoothOnClosure Ω)
/-- `SmoothOnClosure Ω` carries the Borel `σ`-algebra of its Fréchet jet topology. -/
instance instBorelSpace : BorelSpace (SmoothOnClosure Ω) := ⟨rfl⟩
/-- `jetTuple` induces the topology on `SmoothOnClosure Ω`. -/
theorem isInducing_jetTuple : Topology.IsInducing (jetTuple (Ω := Ω)) := ⟨rfl⟩
/-- `jetTuple` is a topological embedding. -/
theorem isEmbedding_jetTuple : Topology.IsEmbedding (jetTuple (Ω := Ω)) :=
  ⟨isInducing_jetTuple, jetTuple_injective⟩
/-- Projection to the `k`-th jet is continuous on `SmoothOnClosure Ω`. -/
theorem continuous_jet (k : ℕ) : Continuous (fun q : SmoothOnClosure Ω ↦ q.jet k) :=
  (continuous_apply k).comp isInducing_jetTuple.continuous
private def evalZeroMap (n : ℕ) : C(JetSpace n 0, ℝ) :=
  ⟨fun M ↦ M 0,
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin n)) ℝ 0).continuous⟩
/-- Inclusion into `C(closure Ω, ℝ)` is continuous. -/
theorem continuous_toContinuousMap : Continuous (fun q : SmoothOnClosure Ω ↦ q.toContinuousMap) :=
  ((ContinuousMap.continuous_postcomp (evalZeroMap n)).comp (continuous_jet 0)).congr
    fun q ↦ ContinuousMap.ext fun x ↦ q.jet_zero_apply x 0
/-- Evaluation at `x ∈ closure Ω` is continuous on `SmoothOnClosure Ω`. -/
theorem continuous_apply_pt (x : closure (SetLike.coe Ω)) :
    Continuous (fun q : SmoothOnClosure Ω ↦ q x) :=
  (continuous_eval_const (F := C(closure (SetLike.coe Ω), ℝ)) x).comp continuous_toContinuousMap
/-- Ambient evaluation at `x ∈ ℝ^n` is continuous on `SmoothOnClosure Ω`. -/
theorem continuous_eval_pt (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun q : SmoothOnClosure Ω ↦ q.eval x) := by
  by_cases hx : x ∈ closure (SetLike.coe Ω)
  · simpa [eval_of_mem_closure _ hx] using continuous_apply_pt ⟨x, hx⟩
  · simpa [eval_of_notMem_closure _ hx] using continuous_const
/-- `SmoothOnClosure Ω` is Hausdorff. -/
instance instT2Space : T2Space (SmoothOnClosure Ω) := isEmbedding_jetTuple.t2Space
/-- `SmoothOnClosure Ω` is a topological additive group in its Fréchet jet topology. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SmoothOnClosure Ω) where
  continuous_add := isInducing_jetTuple.continuous_iff.mpr <|
    continuous_pi fun k ↦ ((continuous_jet k).comp continuous_fst).add
      ((continuous_jet k).comp continuous_snd)
  continuous_neg := isInducing_jetTuple.continuous_iff.mpr <|
    continuous_pi fun k ↦ by simpa [jetTuple] using (continuous_jet k).neg
/-- Scalar multiplication by `ℝ` is jointly continuous on `SmoothOnClosure Ω`. -/
instance instContinuousSMul : ContinuousSMul ℝ (SmoothOnClosure Ω) where
  continuous_smul := isInducing_jetTuple.continuous_iff.mpr <|
    continuous_pi fun k ↦ continuous_fst.smul ((continuous_jet k).comp continuous_snd)

private lemma compactClosure (hΩ : IsBounded (SetLike.coe Ω)) :
    CompactSpace (closure (SetLike.coe Ω)) := isCompact_iff_compactSpace.mp hΩ.isCompact_closure

private lemma isClosed_range_jetTuple_of_isBounded (hΩ : IsBounded (SetLike.coe Ω)) :
    IsClosed (range (jetTuple (Ω := Ω))) := by
  have := compactClosure hΩ
  rw [← isSeqClosed_iff_isClosed]; intro J q_lim hJ_mem hJ_lim
  choose q hq using hJ_mem
  have hconv : ∀ k : ℕ, Tendsto (fun m ↦ (q m).jet k) atTop (𝓝 (q_lim k)) := fun k ↦ by
    simpa [jetTuple, ← hq _] using tendsto_pi_nhds.mp hJ_lim k
  let f₀ : C(closure (SetLike.coe Ω), ℝ) := (evalZeroMap n).comp (q_lim 0)
  let extLim : EuclideanSpace ℝ (Fin n) → ℝ := Function.extend Subtype.val f₀ 0
  let pLim : EuclideanSpace ℝ (Fin n) → FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin n)) ℝ :=
    fun x k ↦ Function.extend Subtype.val (q_lim k) 0 x
  have hpLim (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
      pLim x k = q_lim k ⟨x, subset_closure hx⟩ :=
    Subtype.val_injective.extend_apply (q_lim k) (0 : EuclideanSpace ℝ (Fin n) → JetSpace n k)
      ⟨x, subset_closure hx⟩
  have hseries_m (m : ℕ) :=
    ((q m).contDiffOn_eval.of_le (m := (⊤ : ℕ∞)) (by simp)).ftaylorSeriesWithin
      Ω.isOpen.uniqueDiffOn
  have hunif (k : ℕ) : TendstoLocallyUniformlyOn
      (fun m x ↦ ftaylorSeriesWithin ℝ (q m).eval (SetLike.coe Ω) x k)
      (fun x ↦ pLim x k) atTop (SetLike.coe Ω) := by
    refine (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_).tendstoLocallyUniformlyOn
    filter_upwards [(Metric.tendsto_nhds.mp (hconv k)) ε hε] with m hm x hx
    have h1 : ftaylorSeriesWithin ℝ (q m).eval (SetLike.coe Ω) x k =
        (q m).jet k ⟨x, subset_closure hx⟩ := by
      change iteratedFDerivWithin ℝ k (q m).eval _ x = _
      rw [iteratedFDerivWithin_of_isOpen k Ω.isOpen hx, (q m).jet_eq_iteratedFDeriv k hx]
    rw [h1, hpLim k hx]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt (by simpa [dist_comm] using hm)
  have hpt (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ SetLike.coe Ω) :
      Tendsto (fun m ↦ (q m).eval x) atTop (𝓝 (extLim x)) := by
    let x₀ : closure (SetLike.coe Ω) := ⟨x, subset_closure hx⟩
    have hev := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin n)) ℝ
      0).continuous.tendsto (q_lim 0 x₀)).comp <|
        ((continuous_eval_const x₀).tendsto (q_lim 0)).comp (hconv 0)
    have hlim : extLim x = q_lim 0 x₀ 0 := extend_apply_of_mem_closure f₀ x₀.2
    exact hlim ▸ hev.congr fun m ↦ ((q m).jet_zero_apply x₀ 0).trans ((q m).eval_of_mem hx).symm
  have hLim := HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn Ω.isOpen hseries_m
    (fun k _ ↦ hunif k) hpt
  refine ⟨{ toContinuousMap := f₀, jet := q_lim, jet_zero_apply' := fun _ ↦ rfl
            contDiffOn_extend' := contDiffOn_infty.mpr fun _ ↦ (hLim.of_le (by simp)).contDiffOn
            jet_eq_iteratedFDeriv' := fun k x hx ↦ ?_ }, rfl⟩
  rw [← hpLim k hx, hLim.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by simp)
    Ω.isOpen.uniqueDiffOn hx, iteratedFDerivWithin_of_isOpen k Ω.isOpen hx]

/-- On a bounded open set `Ω ⊆ ℝ^n`, `jetTuple` is a closed topological embedding. -/
theorem isClosedEmbedding_jetTuple_of_isBounded (hΩ : IsBounded (SetLike.coe Ω)) :
    Topology.IsClosedEmbedding (jetTuple (Ω := Ω)) :=
  ⟨isEmbedding_jetTuple, isClosed_range_jetTuple_of_isBounded hΩ⟩
/-- On a bounded open set `Ω ⊆ ℝ^n`, `SmoothOnClosure Ω` is a Polish space. -/
theorem polishSpace_of_isBounded (hΩ : IsBounded (SetLike.coe Ω)) :
    PolishSpace (SmoothOnClosure Ω) := by
  have := compactClosure hΩ
  have hpol (k : ℕ) : PolishSpace C(closure (SetLike.coe Ω), JetSpace n k) :=
    let e := ContinuousMap.isometryEquivBoundedOfCompact (closure (SetLike.coe Ω)) (JetSpace n k)
    { toSecondCountableTopology := ContinuousMap.instSecondCountableTopology
      toIsCompletelyMetrizableSpace := @MetricSpace.toIsCompletelyMetrizableSpace _
        (ContinuousMap.instMetricSpace _) <|
        (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance }
  have := fun k ↦ (hpol k).toSecondCountableTopology
  have := fun k ↦ (hpol k).toIsCompletelyMetrizableSpace
  have : PolishSpace (∀ k : ℕ, C(closure (SetLike.coe Ω), JetSpace n k)) :=
    { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
  exact (isClosedEmbedding_jetTuple_of_isBounded hΩ).polishSpace
/-- On a bounded open set `Ω ⊆ ℝ^n`, `SmoothOnClosure Ω` is a standard Borel space. -/
theorem standardBorelSpace_of_isBounded (hΩ : IsBounded (SetLike.coe Ω)) :
    StandardBorelSpace (SmoothOnClosure Ω) := by
  have := polishSpace_of_isBounded hΩ; infer_instance
/-- On a bounded open set `Ω ⊆ ℝ^n`, `SmoothOnClosure Ω` is second-countable. -/
theorem secondCountableTopology_of_isBounded (hΩ : IsBounded (SetLike.coe Ω)) :
    SecondCountableTopology (SmoothOnClosure Ω) :=
  (polishSpace_of_isBounded hΩ).toSecondCountableTopology

section CNorm
variable (hΩ : IsBounded (SetLike.coe Ω))
private def jetSupNorm (k : ℕ) (q : SmoothOnClosure Ω) : ℝ :=
  @Norm.norm _ (@ContinuousMap.instNorm _ _ _ (compactClosure hΩ) _) (q.jet k)
/-- The $C^N(\overline{\Omega})$ seminorm $\sum_{k=0}^N \|D^k q\|_{C(\overline{\Omega})}$ on
bounded $\Omega$. -/
def cNorm (N : ℕ) (q : SmoothOnClosure Ω) : ℝ := ∑ k ∈ Finset.range (N + 1), jetSupNorm hΩ k q
/-- The $C^N(\overline{\Omega})$ seminorm is nonnegative. -/
theorem cNorm_nonneg (N : ℕ) (q : SmoothOnClosure Ω) : 0 ≤ q.cNorm hΩ N := by
  have := compactClosure hΩ; exact Finset.sum_nonneg fun k _ ↦ norm_nonneg (q.jet k)
/-- Triangle inequality for `cNorm`. -/
theorem cNorm_add_le (N : ℕ) (q₁ q₂ : SmoothOnClosure Ω) :
    (q₁ + q₂).cNorm hΩ N ≤ q₁.cNorm hΩ N + q₂.cNorm hΩ N := by
  have := compactClosure hΩ
  change (∑ k ∈ Finset.range (N + 1), ‖(q₁ + q₂).jet k‖) ≤
    (∑ k ∈ Finset.range (N + 1), ‖q₁.jet k‖) + ∑ k ∈ Finset.range (N + 1), ‖q₂.jet k‖
  simp only [add_jet, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ norm_add_le (q₁.jet k) (q₂.jet k)
/-- Absolute homogeneity of `cNorm` under scalar multiplication. -/
theorem cNorm_smul (N : ℕ) (c : ℝ) (q : SmoothOnClosure Ω) :
    (c • q).cNorm hΩ N = |c| * q.cNorm hΩ N := by
  have := compactClosure hΩ
  change (∑ k ∈ Finset.range (N + 1), ‖(c • q).jet k‖) = |c| * ∑ k ∈ Finset.range (N + 1), ‖q.jet k‖
  simp [norm_smul, Finset.mul_sum]
/-- Pointwise jet norm bound by `cNorm` for `k ≤ N`. -/
theorem norm_jet_apply_le_cNorm {k N : ℕ} (hk : k ≤ N) (q : SmoothOnClosure Ω)
    (x : closure (SetLike.coe Ω)) : ‖q.jet k x‖ ≤ q.cNorm hΩ N := by
  have := compactClosure hΩ
  exact (ContinuousMap.norm_coe_le_norm (q.jet k) x).trans <|
    Finset.single_le_sum (fun m _ ↦ norm_nonneg (q.jet m))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
/-- Pointwise scalar modulus bound by `cNorm`. -/
theorem abs_apply_le_cNorm (N : ℕ) (q : SmoothOnClosure Ω) (x : closure (SetLike.coe Ω)) :
    |q x| ≤ q.cNorm hΩ N := by
  have h : q.jet 0 x =
      (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm (q x) := by ext v; simp
  simpa [h] using q.norm_jet_apply_le_cNorm hΩ (Nat.zero_le N) x
/-- Every $C^N(\overline{\Omega})$ seminorm `cNorm hΩ N` is continuous on `SmoothOnClosure Ω`. -/
theorem continuous_cNorm (N : ℕ) : Continuous (fun q : SmoothOnClosure Ω ↦ q.cNorm hΩ N) := by
  have := compactClosure hΩ
  exact continuous_finsetSum _ fun k _ ↦ continuous_norm.comp (continuous_jet k)
end CNorm

/-- On a bounded open set `Ω`, `q.eval` belongs to $L^\infty(\Omega, \mu)$ for every measure `μ`. -/
theorem memLp_top_eval (hΩ : IsBounded (SetLike.coe Ω)) (q : SmoothOnClosure Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : MemLp q.eval ⊤ (μ.restrict (SetLike.coe Ω)) :=
  q.continuousOn_eval.memLp_top_restrict_of_subset_isCompact hΩ.isCompact_closure
    Ω.isOpen.measurableSet subset_closure

/-! ### Smooth Spatial Directional and Coordinate Derivatives -/

private def jetSliceRightL (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    JetSpace n (k + 1) →L[ℝ] JetSpace n k :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ℝ
    (ContinuousLinearMap.apply ℝ ℝ v)).comp
    (continuousMultilinearCurryRightEquiv' ℝ k
      (EuclideanSpace ℝ (Fin n)) ℝ).toLinearIsometry.toContinuousLinearMap

private lemma jetSliceRightL_apply (k : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (M : JetSpace n (k + 1)) (v' : Fin k → EuclideanSpace ℝ (Fin n)) :
    jetSliceRightL k v M v' = M (Fin.snoc v' v) := by simp [jetSliceRightL]

private lemma norm_jetSliceRightL_apply_le (k : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (M : JetSpace n (k + 1)) : ‖jetSliceRightL k v M‖ ≤ ‖v‖ * ‖M‖ := by
  refine (jetSliceRightL k v M).opNorm_le_bound (mul_nonneg (norm_nonneg v) (norm_nonneg M))
    fun v' ↦ ?_
  rw [jetSliceRightL_apply]; refine (M.le_opNorm (Fin.snoc v' v)).trans (le_of_eq ?_)
  rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

section LineDeriv
variable (v : EuclideanSpace ℝ (Fin n))

private def lineDerivMap (q : SmoothOnClosure Ω) : C(closure (SetLike.coe Ω), ℝ) :=
  ⟨fun x ↦ q.jet 1 x (fun _ ↦ v), ((ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin n)) ℝ (fun _ ↦ v)).continuous).comp (q.jet 1).continuous⟩

/-- Directional derivative $\partial_v q \in C^\infty(\overline{\Omega}; \mathbb{R})$ along
`v : ℝ^n`, with `k`-th jet `v' ↦ q.jet (k + 1) x (Fin.snoc v' v)`. -/
def lineDeriv (q : SmoothOnClosure Ω) : SmoothOnClosure Ω where
  toContinuousMap := lineDerivMap v q
  jet k := ContinuousMap.comp ⟨jetSliceRightL k v, (jetSliceRightL k v).continuous⟩ (q.jet (k + 1))
  jet_zero_apply' x := by
    rw [ContinuousMap.comp_apply]; change jetSliceRightL 0 v (q.jet 1 x) 0 = q.jet 1 x (fun _ ↦ v)
    rw [jetSliceRightL_apply]; exact congrArg (q.jet 1 x) (funext fun i ↦ by simp [Fin.eq_zero i])
  contDiffOn_extend' := ((q.contDiffOn_eval.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply
      (contDiffOn_const (c := v))).congr fun x hx ↦ by
    rw [extend_apply_of_mem_closure (lineDerivMap v q) (subset_closure hx)]
    change q.jet 1 ⟨x, subset_closure hx⟩ (fun _ ↦ v) = fderiv ℝ q.eval x v
    rw [q.jet_eq_iteratedFDeriv 1 hx, iteratedFDeriv_one_apply]
  jet_eq_iteratedFDeriv' k x hx := by
    rw [iteratedFDeriv_extend_eq (lineDerivMap v q) (f := fun y ↦ fderiv ℝ q.eval y v)
      (fun y hy ↦ by
        change q.jet 1 ⟨y, subset_closure hy⟩ (fun _ ↦ v) = fderiv ℝ q.eval y v
        rw [q.jet_eq_iteratedFDeriv 1 hy, iteratedFDeriv_one_apply]) k hx]
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
      (f := fderiv ℝ q.eval) (x := x) (i := k)
      ((q.contDiffOn_eval.fderiv_of_isOpen (m := k) Ω.isOpen (by simp)).contDiffAt
        (Ω.isOpen.mem_nhds hx)) le_rfl
    ext v'; simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, jetSliceRightL_apply]
    rw [q.jet_eq_iteratedFDeriv (k + 1) hx, iteratedFDeriv_succ_apply_right,
      Fin.init_snoc, Fin.snoc_last]
    exact (DFunLike.congr_fun hcomp v').symm
@[simp, grind =] theorem lineDeriv_apply (q : SmoothOnClosure Ω) (x : closure (SetLike.coe Ω)) :
    q.lineDeriv v x = q.jet 1 x (fun _ ↦ v) := by rfl
@[simp, grind =] theorem lineDeriv_jet_apply (q : SmoothOnClosure Ω) (k : ℕ)
    (x : closure (SetLike.coe Ω)) (v' : Fin k → EuclideanSpace ℝ (Fin n)) :
    (q.lineDeriv v).jet k x v' = q.jet (k + 1) x (Fin.snoc v' v) := by
  simp [lineDeriv, jetSliceRightL_apply]
theorem lineDeriv_eval_of_mem (q : SmoothOnClosure Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : (q.lineDeriv v).eval x = fderiv ℝ q.eval x v := by
  rw [eval_of_mem _ hx, lineDeriv_apply, q.jet_eq_iteratedFDeriv 1 hx, iteratedFDeriv_one_apply]
/-- Directional differentiation along `v` is continuous on `SmoothOnClosure Ω`. -/
theorem continuous_lineDeriv : Continuous (fun q : SmoothOnClosure Ω ↦ q.lineDeriv v) :=
  isInducing_jetTuple.continuous_iff.mpr <| continuous_pi fun k ↦
    (ContinuousMap.continuous_postcomp ⟨jetSliceRightL k v, (jetSliceRightL k v).continuous⟩).comp
      (continuous_jet (k + 1))
@[simp] theorem lineDeriv_const (c : ℝ) : (const (Ω := Ω) c).lineDeriv v = 0 := by
  ext x; simp [const]
@[simp] theorem lineDeriv_zero : (0 : SmoothOnClosure Ω).lineDeriv v = 0 := lineDeriv_const v 0
@[simp] theorem lineDeriv_add (q₁ q₂ : SmoothOnClosure Ω) :
    (q₁ + q₂).lineDeriv v = q₁.lineDeriv v + q₂.lineDeriv v := by ext x; simp
@[simp] theorem lineDeriv_smul (c : ℝ) (q : SmoothOnClosure Ω) :
    (c • q).lineDeriv v = c • q.lineDeriv v := by ext x; simp
/-- Leibniz product rule for directional derivatives on `SmoothOnClosure Ω`. -/
theorem lineDeriv_mul (q₁ q₂ : SmoothOnClosure Ω) :
    (q₁ * q₂).lineDeriv v = q₁.lineDeriv v * q₂ + q₁ * q₂.lineDeriv v := by
  refine ext_eval_open fun x hx ↦ ?_
  have heq : (q₁ * q₂).eval =ᶠ[𝓝 x] q₁.eval * q₂.eval :=
    Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦ by simp [eval_of_mem _ hy]
  rw [lineDeriv_eval_of_mem v _ hx, heq.fderiv_eq,
    fderiv_mul ((q₁.contDiffAt_eval hx).differentiableAt (by simp))
      ((q₂.contDiffAt_eval hx).differentiableAt (by simp))]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, eval_of_mem _ hx,
    add_apply, mul_apply, lineDeriv_apply, q₁.jet_eq_iteratedFDeriv 1 hx,
    q₂.jet_eq_iteratedFDeriv 1 hx, iteratedFDeriv_one_apply]
  ring
/-- Reciprocal rule for directional derivatives of `invOfNeZero` on `SmoothOnClosure Ω`. -/
theorem lineDeriv_invOfNeZero (q : SmoothOnClosure Ω)
    (hq : ∀ x : closure (SetLike.coe Ω), q x ≠ 0) :
    (q.invOfNeZero hq).lineDeriv v = -(q.lineDeriv v * q.invOfNeZero hq * q.invOfNeZero hq) := by
  have h0 : (1 : SmoothOnClosure Ω).lineDeriv v = 0 := lineDeriv_const v 1
  rw [← q.mul_invOfNeZero hq, lineDeriv_mul] at h0
  calc (q.invOfNeZero hq).lineDeriv v
      = q.invOfNeZero hq * (q * (q.invOfNeZero hq).lineDeriv v) := by
          rw [← mul_assoc, mul_comm (q.invOfNeZero hq) q, q.mul_invOfNeZero hq, one_mul]
    _ = -(q.lineDeriv v * q.invOfNeZero hq * q.invOfNeZero hq) := by
          rw [eq_neg_of_add_eq_zero_right h0]; ring
end LineDeriv

/-- $C^N(\overline{\Omega})$ seminorm bound `‖∂_v q‖_{C^N} ≤ ‖v‖ * ‖q‖_{C^{N + 1}}`. -/
theorem cNorm_lineDeriv_le (hΩ : IsBounded (SetLike.coe Ω)) (N : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) (q : SmoothOnClosure Ω) :
    (q.lineDeriv v).cNorm hΩ N ≤ ‖v‖ * q.cNorm hΩ (N + 1) := by
  have := compactClosure hΩ
  have hjet (k : ℕ) : ‖(q.lineDeriv v).jet k‖ ≤ ‖v‖ * ‖q.jet (k + 1)‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg v) (norm_nonneg _))).mpr fun x ↦
      (norm_jetSliceRightL_apply_le k v (q.jet (k + 1) x)).trans <|
        mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (q.jet (k + 1)) x) (norm_nonneg v)
  refine ((Finset.sum_le_sum fun k _ ↦ hjet k).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
  change _ ≤ ∑ k ∈ Finset.range (N + 1 + 1), ‖q.jet k‖
  rw [Finset.sum_range_succ' _ (N + 1)]
  exact le_add_of_nonneg_right (norm_nonneg (q.jet 0))

section CoordDeriv
variable (i : Fin n)
/-- Partial derivative $\partial_{x_i} q \in C^\infty(\overline{\Omega}; \mathbb{R})$ on
`closure Ω`. -/
def coordDeriv (q : SmoothOnClosure Ω) : SmoothOnClosure Ω :=
  q.lineDeriv (EuclideanSpace.single i 1)
@[simp, grind =] theorem coordDeriv_apply (q : SmoothOnClosure Ω) (x : closure (SetLike.coe Ω)) :
    q.coordDeriv i x = q.jet 1 x (fun _ ↦ EuclideanSpace.single i 1) := by rfl
theorem coordDeriv_eval_of_mem (q : SmoothOnClosure Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : (q.coordDeriv i).eval x = fderiv ℝ q.eval x (EuclideanSpace.single i 1) :=
  lineDeriv_eval_of_mem (EuclideanSpace.single i 1) q hx
/-- Partial differentiation along coordinate `i` is continuous on `SmoothOnClosure Ω`. -/
theorem continuous_coordDeriv : Continuous (fun q : SmoothOnClosure Ω ↦ q.coordDeriv i) :=
  continuous_lineDeriv (EuclideanSpace.single i 1)
end CoordDeriv

/-- $C^N(\overline{\Omega})$ seminorm bound `‖∂_i q‖_{C^N} ≤ ‖q‖_{C^{N + 1}}`. -/
theorem cNorm_coordDeriv_le (hΩ : IsBounded (SetLike.coe Ω)) (N : ℕ) (i : Fin n)
    (q : SmoothOnClosure Ω) : (q.coordDeriv i).cNorm hΩ N ≤ q.cNorm hΩ (N + 1) := by
  simpa [coordDeriv, PiLp.norm_single] using
    cNorm_lineDeriv_le hΩ N (EuclideanSpace.single i (1 : ℝ)) q

/-- Iterated partial derivative $\partial_{w_1} \cdots \partial_{w_k} q \in
C^\infty(\overline{\Omega}; \mathbb{R})$ along `w : List (Fin n)`, matching
`TauCeti.coordinateDeriv`. -/
def iteratedCoordDeriv : List (Fin n) → SmoothOnClosure Ω → SmoothOnClosure Ω
  | [], q => q
  | i :: w, q => (q.iteratedCoordDeriv w).coordDeriv i
@[simp, grind =] theorem iteratedCoordDeriv_nil (q : SmoothOnClosure Ω) :
    q.iteratedCoordDeriv [] = q := by rfl
@[simp, grind =] theorem iteratedCoordDeriv_cons (i : Fin n) (w : List (Fin n))
    (q : SmoothOnClosure Ω) :
    q.iteratedCoordDeriv (i :: w) = (q.iteratedCoordDeriv w).coordDeriv i := by rfl

section IteratedCoordDeriv
variable (w : List (Fin n))
theorem iteratedCoordDeriv_eval_of_mem (q : SmoothOnClosure Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (q.iteratedCoordDeriv w).eval x = TauCeti.coordinateDeriv w q.eval x := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    have heq : (q.iteratedCoordDeriv w).eval =ᶠ[𝓝 x] TauCeti.coordinateDeriv w q.eval :=
      Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦ ih hy
    rw [iteratedCoordDeriv_cons, coordDeriv_eval_of_mem i _ hx, heq.fderiv_eq,
      TauCeti.coordinateDeriv_cons]
/-- Iterated coordinate differentiation along `w` is continuous on `SmoothOnClosure Ω`. -/
theorem continuous_iteratedCoordDeriv :
    Continuous (fun q : SmoothOnClosure Ω ↦ q.iteratedCoordDeriv w) := by
  induction w with
  | nil => exact continuous_id
  | cons i _ ih => exact (continuous_coordDeriv i).comp ih
end IteratedCoordDeriv

/-- $C^N(\overline{\Omega})$ seminorm bound `‖∂^w q‖_{C^N} ≤ ‖q‖_{C^{N + |w|}}`. -/
theorem cNorm_iteratedCoordDeriv_le (hΩ : IsBounded (SetLike.coe Ω)) (N : ℕ)
    (w : List (Fin n)) (q : SmoothOnClosure Ω) :
    (q.iteratedCoordDeriv w).cNorm hΩ N ≤ q.cNorm hΩ (N + w.length) := by
  induction w generalizing N with
  | nil => simp
  | cons i w ih =>
    exact (cNorm_coordDeriv_le hΩ N i _).trans
      (by simpa [Nat.add_right_comm, Nat.add_assoc] using ih (N + 1))

end SmoothOnClosure
end Papers.arxiv_2605_20004
