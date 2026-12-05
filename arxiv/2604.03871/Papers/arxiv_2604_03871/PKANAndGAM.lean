module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianwei Li, Daniel Ovalle, Barnabas Poczos,
   Carl Laird, Ignacio Grossmann, Javier Pena, "Efficient Convexification of Kolmogorov-Arnold
   Networks with Polynomial Functional Forms Via a Continuous Graham Scan Approach",
   arXiv:2604.03871, https://arxiv.org/abs/2604.03871. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03871.GrahamEnvelope

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Kolmogorov-Arnold Networks and Tight Convex Relaxation of Monotone Polynomial GAMs

Formalizes Section 4 (`\label{sec:pkan}` and `\label{sec:gams}`) of `arXiv:2604.03871`:
- Polynomial Kolmogorov-Arnold Networks (`PKAN`, `\eqref{eq:kan2}`,
  `\eqref{eq:kan-component}`).
- Epigraph formulation (`\eqref{eq:kan-mp}`), recursive variable bounds `[l_K^{(i)}, u_K^{(i)}]`,
  and convex relaxation (`\eqref{eq:kan-relax}`) with validity, lower-bound, and convexity proofs.
- Monotone Polynomial Generalized Additive Models (`MPGAM`, `\eqref{eq:gam}`),
  2-layer PKAN embedding, component-wise envelopes, monotonicity of
  convex envelopes of monotone functions, and Theorem `\label{thm:gam-envelope}` (items (a), (c),
  forward inclusion of (b), a genuine-carrier counterexample to reverse inclusion of (b), and a
  sharp supporting-slope + component-minimizer repair). -/

public section

namespace Papers.arxiv_2604_03871

open Set Filter Topology Polynomial

/-! ### 1. Polynomial Kolmogorov-Arnold Network -/

/-- Polynomial Kolmogorov-Arnold Network (PKAN) with `L` layers:
layer widths `d_0, d_1, ..., d_L` with `d_L = 1`, and univariate polynomials `φ_{K, i, j}`
connecting layer `K - 1` to layer `K`. -/
structure PKAN (L : ℕ) where
  /-- Layer sizes `d_0, d_1, ..., d_L`. -/
  width : Fin (L + 1) → ℕ
  /-- The output layer has dimension `d_L = 1`. -/
  hLast : width (Fin.last L) = 1
  /-- Univariate polynomial `φ_{K, i, j}` on edge `(j, i)` of layer `K`. -/
  poly : (K : Fin L) → Fin (width K.succ) → Fin (width K.castSucc) → Polynomial ℝ

/-- Canonical index of the unique output neuron at layer `L`. -/
@[expose] def PKAN.outputIdx {L : ℕ} (net : PKAN L) : Fin (net.width (Fin.last L)) :=
  ⟨0, net.hLast ▸ zero_lt_one⟩

/-- Single-layer evaluation map `Φ_K : ℝ^{d_{K-1}} → ℝ^{d_K}` (`\eqref{eq:kan-component}`). -/
@[expose] def PKAN.evalLayer {L : ℕ} (net : PKAN L) (K : Fin L)
    (x : Fin (net.width K.castSucc) → ℝ) : Fin (net.width K.succ) → ℝ :=
  fun i ↦ ∑ j : Fin (net.width K.castSucc), (net.poly K i j).eval (x j)

/-- Partial composition `(Φ_k ∘ ... ∘ Φ_1)(x)` through the first `k ≤ L` layers. -/
@[expose] def PKAN.evalPrefix {L : ℕ} (net : PKAN L) :
    (k : ℕ) → (hk : k ≤ L) → (Fin (net.width 0) → ℝ) →
      Fin (net.width ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ
  | 0, _, x => x
  | k + 1, hk, x =>
      net.evalLayer ⟨k, Nat.lt_of_succ_le hk⟩ (net.evalPrefix k (Nat.le_of_succ_le hk) x)

/-- Scalar output `PKAN(x)` at the unique output unit of layer `L` (`\eqref{eq:kan2}`). -/
@[expose] def PKAN.eval {L : ℕ} (net : PKAN L) (x : Fin (net.width 0) → ℝ) : ℝ :=
  net.evalPrefix L le_rfl x net.outputIdx

/-! ### 2. Epigraph Formulation (`\eqref{eq:kan-mp}`), Variable Bounds, and Convex Relaxation
(`\eqref{eq:kan-relax}`) -/

/-- Feasibility predicate for the epigraph formulation (`\eqref{eq:kan-mp}`) of minimizing
`PKAN(x)` over `∏_{i} [l_i, u_i]`. -/
def PKAN.IsEpigraphFeasible {L : ℕ} (net : PKAN L) (l u : Fin (net.width 0) → ℝ)
    (z : (k : Fin (L + 1)) → Fin (net.width k) → ℝ) (t : ℝ) : Prop :=
  z (Fin.last L) net.outputIdx ≤ t ∧
    (∀ i : Fin (net.width 0), z 0 i ∈ Icc (l i) (u i)) ∧
    ∀ (K : Fin L) (i : Fin (net.width K.succ)),
      z K.succ i = ∑ j : Fin (net.width K.castSucc), (net.poly K i j).eval (z K.castSucc j)

theorem PKAN.epigraph_prefix_eq_evalPrefix {L : ℕ} {net : PKAN L} {l u : Fin (net.width 0) → ℝ}
    {z : (k : Fin (L + 1)) → Fin (net.width k) → ℝ} {t : ℝ}
    (hz : net.IsEpigraphFeasible l u z t) (k : ℕ) (hk : k ≤ L) :
    z ⟨k, Nat.lt_succ_of_le hk⟩ = net.evalPrefix k hk (z 0) := by
  induction k with
  | zero => rfl
  | succ k ih => ext i; dsimp only [PKAN.evalPrefix, PKAN.evalLayer]
                 rw [← ih (Nat.le_of_succ_le hk)]; exact hz.2.2 ⟨k, Nat.lt_of_succ_le hk⟩ i

theorem PKAN.epigraph_last_eq_eval {L : ℕ} {net : PKAN L} {l u : Fin (net.width 0) → ℝ}
    {z : (k : Fin (L + 1)) → Fin (net.width k) → ℝ} {t : ℝ}
    (hz : net.IsEpigraphFeasible l u z t) :
    z (Fin.last L) net.outputIdx = net.eval (z 0) ∧ net.eval (z 0) ≤ t :=
  have h : z (Fin.last L) net.outputIdx = net.eval (z 0) :=
    congrFun (net.epigraph_prefix_eq_evalPrefix hz L le_rfl) net.outputIdx
  ⟨h, h ▸ hz.1⟩

/-- Recursive variable bounds `(l_k, u_k)` at layer `k ≤ L` (`gam.tex` lines 51–55). -/
noncomputable def PKAN.layerBounds {L : ℕ} (net : PKAN L) (l u : Fin (net.width 0) → ℝ) :
    (k : ℕ) → (hk : k ≤ L) →
      (Fin (net.width ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ) ×
        (Fin (net.width ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ)
  | 0, _ => (l, u)
  | k + 1, hk =>
      let prev := net.layerBounds l u k (Nat.le_of_succ_le hk)
      let K : Fin L := ⟨k, Nat.lt_of_succ_le hk⟩
      (fun i ↦ ∑ j, sInf ((net.poly K i j).eval '' Icc (prev.1 j) (prev.2 j)),
       fun i ↦ ∑ j, sSup ((net.poly K i j).eval '' Icc (prev.1 j) (prev.2 j)))

/-- Recursive lower bound `l_k^{(i)}` at layer `k : Fin (L + 1)`. -/
noncomputable def PKAN.lowerBound {L : ℕ} (net : PKAN L) (l u : Fin (net.width 0) → ℝ)
    (k : Fin (L + 1)) (i : Fin (net.width k)) : ℝ :=
  (net.layerBounds l u k.1 (Nat.lt_succ_iff.mp k.2)).1 i

/-- Recursive upper bound `u_k^{(i)}` at layer `k : Fin (L + 1)`. -/
noncomputable def PKAN.upperBound {L : ℕ} (net : PKAN L) (l u : Fin (net.width 0) → ℝ)
    (k : Fin (L + 1)) (i : Fin (net.width k)) : ℝ :=
  (net.layerBounds l u k.1 (Nat.lt_succ_iff.mp k.2)).2 i

private theorem poly_bddBelow (p : Polynomial ℝ) (a b : ℝ) : BddBelow (p.eval '' Icc a b) :=
  isCompact_Icc.bddBelow_image p.continuous.continuousOn
private theorem poly_bddAbove (p : Polynomial ℝ) (a b : ℝ) : BddAbove (p.eval '' Icc a b) :=
  isCompact_Icc.bddAbove_image p.continuous.continuousOn

/-- When `l ≤ u` componentwise, `lowerBound ≤ upperBound` holds at every layer and unit. -/
theorem PKAN.lowerBound_le_upperBound {L : ℕ} (net : PKAN L) {l u : Fin (net.width 0) → ℝ}
    (hl : ∀ i, l i ≤ u i) (k : Fin (L + 1)) (i : Fin (net.width k)) :
    net.lowerBound l u k i ≤ net.upperBound l u k i := by
  rcases k with ⟨k, hk⟩; induction k with
  | zero => exact hl i
  | succ k ih =>
      let K : Fin L := ⟨k, Nat.lt_of_succ_le (Nat.lt_succ_iff.mp hk)⟩
      change ∑ j, sInf ((net.poly K i j).eval '' Icc (net.lowerBound l u K.castSucc j)
          (net.upperBound l u K.castSucc j)) ≤ ∑ j, sSup ((net.poly K i j).eval ''
          Icc (net.lowerBound l u K.castSucc j) (net.upperBound l u K.castSucc j))
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hmem : (net.poly K i j).eval (net.lowerBound l u K.castSucc j) ∈
          (net.poly K i j).eval '' Icc (net.lowerBound l u K.castSucc j)
            (net.upperBound l u K.castSucc j) :=
        ⟨_, ⟨le_rfl, ih (Nat.lt_succ_of_le (Nat.le_of_succ_le (Nat.lt_succ_iff.mp hk))) j⟩, rfl⟩
      exact (csInf_le (poly_bddBelow _ _ _) hmem).trans (le_csSup (poly_bddAbove _ _ _) hmem)

/-- Every trajectory starting in `[l, u]` remains within `[lowerBound, upperBound]` at every
layer `k ≤ L`. -/
theorem PKAN.evalPrefix_mem_layerBounds {L : ℕ} (net : PKAN L) {l u x : Fin (net.width 0) → ℝ}
    (hx : ∀ i, x i ∈ Icc (l i) (u i)) (k : ℕ) (hk : k ≤ L)
    (i : Fin (net.width ⟨k, Nat.lt_succ_of_le hk⟩)) :
    net.evalPrefix k hk x i ∈ Icc (net.lowerBound l u ⟨k, Nat.lt_succ_of_le hk⟩ i)
      (net.upperBound l u ⟨k, Nat.lt_succ_of_le hk⟩ i) := by
  induction k with
  | zero => exact hx i
  | succ k ih =>
      let K : Fin L := ⟨k, Nat.lt_of_succ_le hk⟩
      dsimp only [PKAN.evalPrefix, PKAN.evalLayer, PKAN.lowerBound, PKAN.upperBound,
        PKAN.layerBounds]
      exact ⟨Finset.sum_le_sum fun j _ ↦ csInf_le (poly_bddBelow _ _ _) ⟨_, ih _ j, rfl⟩,
        Finset.sum_le_sum fun j _ ↦ le_csSup (poly_bddAbove _ _ _) ⟨_, ih _ j, rfl⟩⟩

/-- Feasibility predicate for the convex relaxation (`\eqref{eq:kan-relax}`) of `\eqref{eq:kan-mp}`
using the convex and concave envelopes of each polynomial over `[l_K^{(j)}, u_K^{(j)}]`. -/
def PKAN.IsRelaxationFeasible {L : ℕ} (net : PKAN L) (l u : Fin (net.width 0) → ℝ)
    (z : (k : Fin (L + 1)) → Fin (net.width k) → ℝ) (t : ℝ) : Prop :=
  z (Fin.last L) net.outputIdx ≤ t ∧
    (∀ (k : Fin (L + 1)) (i : Fin (net.width k)),
      z k i ∈ Icc (net.lowerBound l u k i) (net.upperBound l u k i)) ∧
    (∀ (K : Fin L) (i : Fin (net.width K.succ)),
      ∑ j : Fin (net.width K.castSucc),
        convexEnv (Icc (net.lowerBound l u K.castSucc j) (net.upperBound l u K.castSucc j))
          (net.poly K i j).eval (z K.castSucc j) ≤ z K.succ i) ∧
    (∀ (K : Fin L) (i : Fin (net.width K.succ)),
      z K.succ i ≤ ∑ j : Fin (net.width K.castSucc),
        concaveEnv (Icc (net.lowerBound l u K.castSucc j) (net.upperBound l u K.castSucc j))
          (net.poly K i j).eval (z K.castSucc j))

/-- On each interval `[l_K^{(j)}, u_K^{(j)}]`, the convex envelope in `\eqref{eq:kan-relax}`
coincides with `grahamEnvelope`. -/
theorem PKAN.convexEnv_layer_eq_grahamEnvelope {L : ℕ} (net : PKAN L)
    {l u : Fin (net.width 0) → ℝ} (hl : ∀ i, l i ≤ u i)
    (K : Fin L) (i : Fin (net.width K.succ)) (j : Fin (net.width K.castSucc))
    {x : ℝ} (hx : x ∈ Icc (net.lowerBound l u K.castSucc j) (net.upperBound l u K.castSucc j)) :
    convexEnv (Icc (net.lowerBound l u K.castSucc j) (net.upperBound l u K.castSucc j))
        (net.poly K i j).eval x =
      grahamEnvelope (net.poly K i j) (net.lowerBound l u K.castSucc j)
        (net.upperBound l u K.castSucc j) (net.lowerBound_le_upperBound hl K.castSucc j) x :=
  (grahamEnvelope_eq_convexEnv (net.poly K i j) (net.lowerBound l u K.castSucc j)
    (net.upperBound l u K.castSucc j) (net.lowerBound_le_upperBound hl K.castSucc j) x hx).symm

/-- Every feasible `(z, t)` of the exact epigraph problem (`\eqref{eq:kan-mp}`) is feasible for
the convex relaxation (`\eqref{eq:kan-relax}`). -/
theorem PKAN.isRelaxationFeasible_of_isEpigraphFeasible {L : ℕ} {net : PKAN L}
    {l u : Fin (net.width 0) → ℝ} {z : (k : Fin (L + 1)) → Fin (net.width k) → ℝ} {t : ℝ}
    (hz : net.IsEpigraphFeasible l u z t) : net.IsRelaxationFeasible l u z t := by
  have hmem : ∀ (k : Fin (L + 1)) (i : Fin (net.width k)),
      z k i ∈ Icc (net.lowerBound l u k i) (net.upperBound l u k i) := fun k i ↦ by
    rw [congrFun (net.epigraph_prefix_eq_evalPrefix hz k.1 (Nat.lt_succ_iff.mp k.2)) i]
    exact net.evalPrefix_mem_layerBounds hz.2.1 k.1 (Nat.lt_succ_iff.mp k.2) i
  refine ⟨hz.1, hmem, fun K i ↦ ?_, fun K i ↦ ?_⟩
  · rw [hz.2.2 K i]
    exact Finset.sum_le_sum fun j _ ↦ convexEnv_le_of_mem (poly_bddBelow _ _ _) (hmem K.castSucc j)
  · rw [hz.2.2 K i]
    exact Finset.sum_le_sum fun j _ ↦ le_concaveEnv_of_mem (poly_bddAbove _ _ _) (hmem K.castSucc j)

/-- Lifting an input point `x` to the full network trajectory `z_k = (Φ_k ∘ ... ∘ Φ_1)(x)`. -/
def PKAN.liftTrajectory {L : ℕ} (net : PKAN L) (x : Fin (net.width 0) → ℝ) :
    (k : Fin (L + 1)) → Fin (net.width k) → ℝ :=
  fun k ↦ net.evalPrefix k.1 (Nat.lt_succ_iff.mp k.2) x

/-- Every feasible `(z, t)` of `\eqref{eq:kan-relax}` satisfies `l_L^{(0)} ≤ t`, and every input
`x ∈ ∏_i [l_i, u_i]` lifts to a relaxation-feasible `(z, net.eval x)`. -/
theorem PKAN.relaxation_lower_bound {L : ℕ} (net : PKAN L) (l u : Fin (net.width 0) → ℝ) :
    (∀ z t, net.IsRelaxationFeasible l u z t →
      net.lowerBound l u (Fin.last L) net.outputIdx ≤ t) ∧
    (∀ x, (∀ i, x i ∈ Icc (l i) (u i)) → ∃ z, net.IsRelaxationFeasible l u z (net.eval x)) :=
  ⟨fun _ _ hz ↦ (hz.2.1 (Fin.last L) net.outputIdx).1.trans hz.1, fun x hx ↦
    ⟨net.liftTrajectory x, net.isRelaxationFeasible_of_isEpigraphFeasible
      ⟨by dsimp [PKAN.liftTrajectory]; rfl, hx, fun _ _ ↦ rfl⟩⟩⟩

/-- The feasible set of `\eqref{eq:kan-relax}` is convex. -/
theorem PKAN.convex_relaxationFeasibleSet {L : ℕ} (net : PKAN L) (l u : Fin (net.width 0) → ℝ) :
    Convex ℝ {p : ((k : Fin (L + 1)) → Fin (net.width k) → ℝ) × ℝ |
      net.IsRelaxationFeasible l u p.1 p.2} := by
  rintro ⟨z₁, t₁⟩ hz₁ ⟨z₂, t₂⟩ hz₂ a b ha hb hab
  set lb := net.lowerBound l u; set ub := net.upperBound l u
  refine ⟨?_, fun k i ↦ convex_Icc _ _ (hz₁.2.1 k i) (hz₂.2.1 k i) ha hb hab,
    fun K i ↦ ?_, fun K i ↦ ?_⟩
  · change a * z₁ (Fin.last L) net.outputIdx + b * z₂ (Fin.last L) net.outputIdx ≤ a * t₁ + b * t₂
    linarith [mul_le_mul_of_nonneg_left hz₁.1 ha, mul_le_mul_of_nonneg_left hz₂.1 hb]
  · have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      (convexOn_convexEnv (convex_Icc _ _) (poly_bddBelow (net.poly K i j) _ _)).2
        (hz₁.2.1 K.castSucc j) (hz₂.2.1 K.castSucc j) ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
    linarith [mul_le_mul_of_nonneg_left (hz₁.2.2.1 K i) ha,
      mul_le_mul_of_nonneg_left (hz₂.2.2.1 K i) hb]
  · have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      (concaveOn_concaveEnv (convex_Icc _ _) (poly_bddAbove (net.poly K i j) _ _)).2
        (hz₁.2.1 K.castSucc j) (hz₂.2.1 K.castSucc j) ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
    linarith [mul_le_mul_of_nonneg_left (hz₁.2.2.2 K i) ha,
      mul_le_mul_of_nonneg_left (hz₂.2.2.2 K i) hb]

/-! ### 3. Monotone Polynomial GAMs and Component-wise Envelopes -/

private theorem continuousOn_finset_sum_set {α : Type*} [TopologicalSpace α] {s : Set α}
    {ι : Type*} (t : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
      exact ((hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by
          simp [Pi.add_apply, Finset.sum_insert ha]
private theorem convexOn_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {ι : Type*} (t : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a t ha ih =>
      exact ((hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by
          simp [Pi.add_apply, Finset.sum_insert ha]
private theorem concaveOn_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {ι : Type*} (t : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ t, ConcaveOn ℝ s (f i)) : ConcaveOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) :=
  (convexOn_finset_sum hs t (fun i x ↦ -f i x) fun i hi ↦ (hf i hi).neg).neg.congr fun x _ ↦ by simp
private theorem continuousOn_Icc_of_piecewise {m : ℕ} {z : Fin (m + 1) → ℝ} (hz : Monotone z)
    {f : ℝ → ℝ} (hf : ∀ j : Fin m, ContinuousOn f (Icc (z j.castSucc) (z j.succ))) :
    ContinuousOn f (Icc (z 0) (z (Fin.last m))) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ m), ContinuousOn f (Icc (z 0) (z ⟨k, Nat.lt_succ_of_le hk⟩))
    from h m le_rfl
  intro k hk; induction k with
  | zero => change ContinuousOn f (Icc (z 0) (z 0)); rw [Icc_self]; exact continuousOn_singleton _ _
  | succ k ih =>
      rw [← Icc_union_Icc_eq_Icc (hz (Fin.zero_le _)) (hz (Fin.mk_le_mk.mpr (Nat.le_succ k)))]
      exact (ih (Nat.le_of_succ_le hk)).union_of_isClosed
        (hf ⟨k, Nat.lt_of_succ_le hk⟩) isClosed_Icc isClosed_Icc
private theorem continuousOn_convexEnv_poly_Icc (p : Polynomial ℝ) (a b : ℝ) (hab : a ≤ b) :
    ContinuousOn (convexEnv (Icc a b) p.eval) (Icc a b) := by
  obtain ⟨m, z, hz0, hzm, hmono, hpieces⟩ := piecewise_bitan_structure p a b hab
  have hmain : ContinuousOn (convexEnv (Icc a b) p.eval) (Icc (z 0) (z (Fin.last m))) :=
    continuousOn_Icc_of_piecewise hmono.monotone fun j ↦ by
      rcases hpieces j with ⟨hpoly, _⟩ | ⟨_, _, haff, _, _⟩
      · exact p.continuous.continuousOn.congr hpoly
      · exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn.congr haff
  rwa [hz0, hzm] at hmain
private theorem continuousOn_concaveEnv_poly_Icc (p : Polynomial ℝ) (a b : ℝ) (hab : a ≤ b) :
    ContinuousOn (concaveEnv (Icc a b) p.eval) (Icc a b) :=
  (continuousOn_convexEnv_poly_Icc (-p) a b hab).neg.congr fun x _ ↦ by
    simp [concaveEnv_def, convexEnv_def]

/-- Monotone Polynomial Generalized Additive Model (`\label{def:mpgam}`, `\eqref{eq:gam}`):
`M(x) = Φ(∑_{i=1}^d p_i(x_i))` over a box `B = ∏_{i=1}^d [x_i^L, x_i^U]` with differentiable
monotone (increasing or decreasing) link function `Φ : ℝ → ℝ`. -/
structure MPGAM (d : ℕ) where
  /-- Lower variable bounds `x_i^L`. -/
  xL : Fin d → ℝ
  /-- Upper variable bounds `x_i^U`. -/
  xU : Fin d → ℝ
  /-- Box nonemptiness `x_i^L ≤ x_i^U`. -/
  hBox : ∀ i, xL i ≤ xU i
  /-- Univariate polynomial `p_i` for coordinate `i`. -/
  poly : Fin d → Polynomial ℝ
  /-- Univariate link function `Φ : ℝ → ℝ`. -/
  link : ℝ → ℝ
  /-- Differentiability of `Φ`. -/
  hDiff : Differentiable ℝ link
  /-- Monotonicity (increasing or decreasing) of `Φ`. -/
  hMono : Monotone link ∨ Antitone link

/-- Hyper-rectangle domain `B = ∏_{i=1}^d [x_i^L, x_i^U] ⊆ ℝ^d`. -/
def MPGAM.box {d : ℕ} (m : MPGAM d) : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Icc (m.xL i) (m.xU i)}

theorem MPGAM.nonempty_box {d : ℕ} (m : MPGAM d) : m.box.Nonempty :=
  ⟨m.xL, fun i ↦ ⟨le_rfl, m.hBox i⟩⟩
theorem MPGAM.isCompact_box {d : ℕ} (m : MPGAM d) : IsCompact m.box := by
  have heq : m.box = Set.pi univ (fun i ↦ Icc (m.xL i) (m.xU i)) := by
    ext x; simp only [MPGAM.box, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
theorem MPGAM.convex_box {d : ℕ} (m : MPGAM d) : Convex ℝ m.box :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (m.xL i) (m.xU i) (hx i) (hy i) ha hb hab

/-- Additive polynomial predictor `P(x) = ∑_{i=1}^d p_i(x_i)`. -/
@[expose] def MPGAM.polySum {d : ℕ} (m : MPGAM d) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (m.poly i).eval (x i)

theorem MPGAM.continuous_polySum {d : ℕ} (m : MPGAM d) : Continuous m.polySum :=
  continuousOn_univ.mp (continuousOn_finset_sum_set Finset.univ _ fun i _ ↦
    ((m.poly i).continuous.comp (continuous_apply i)).continuousOn)

/-- Evaluation `M(x) = Φ(P(x))` of a monotone polynomial GAM (`\eqref{eq:gam}`). -/
@[expose] def MPGAM.eval {d : ℕ} (m : MPGAM d) (x : Fin d → ℝ) : ℝ := m.link (m.polySum x)

theorem MPGAM.continuous_eval {d : ℕ} (m : MPGAM d) : Continuous m.eval :=
  m.hDiff.continuous.comp m.continuous_polySum

/-- Two-layer PKAN embedding (`L = 2`, widths `[d, 1, 1]`) of an `MPGAM` whose link function
is a polynomial `q` (`gam.tex` lines 70–78). -/
@[expose] def MPGAM.toPKAN {d : ℕ} (m : MPGAM d) (q : Polynomial ℝ) : PKAN 2 where
  width := ![d, 1, 1]
  hLast := rfl
  poly | ⟨0, _⟩, _, j => m.poly j | ⟨1, _⟩, _, _ => q

theorem MPGAM.toPKAN_eval {d : ℕ} (m : MPGAM d) (q : Polynomial ℝ)
    (hq : m.link = q.eval) (x : Fin d → ℝ) : (m.toPKAN q).eval x = m.eval x := by
  dsimp only [PKAN.eval, PKAN.evalPrefix, PKAN.evalLayer, MPGAM.toPKAN, MPGAM.eval, MPGAM.polySum]
  rw [hq]; simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_fin]; norm_num; rfl

/-- Component-wise convex envelope `P^-(x) := ∑_i e_{[x_i^L, x_i^U]} p_i(x_i)`. -/
noncomputable def MPGAM.polySumLower {d : ℕ} (m : MPGAM d) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, convexEnv (Icc (m.xL i) (m.xU i)) (m.poly i).eval (x i)

/-- Component-wise concave envelope `P^+(x) := ∑_i E_{[x_i^L, x_i^U]} p_i(x_i)`. -/
noncomputable def MPGAM.polySumUpper {d : ℕ} (m : MPGAM d) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, concaveEnv (Icc (m.xL i) (m.xU i)) (m.poly i).eval (x i)

theorem MPGAM.convexOn_polySumLower {d : ℕ} (m : MPGAM d) : ConvexOn ℝ m.box m.polySumLower :=
  convexOn_finset_sum m.convex_box Finset.univ _ fun i _ ↦
    ⟨m.convex_box, fun _ hx _ hy _ _ ha hb hab ↦
      (convexOn_convexEnv (convex_Icc _ _) (poly_bddBelow _ _ _)).2 (hx i) (hy i) ha hb hab⟩
theorem MPGAM.concaveOn_polySumUpper {d : ℕ} (m : MPGAM d) : ConcaveOn ℝ m.box m.polySumUpper :=
  concaveOn_finset_sum m.convex_box Finset.univ _ fun i _ ↦
    ⟨m.convex_box, fun _ hx _ hy _ _ ha hb hab ↦
      (concaveOn_concaveEnv (convex_Icc _ _) (poly_bddAbove _ _ _)).2 (hx i) (hy i) ha hb hab⟩
theorem MPGAM.polySumLower_le_polySum {d : ℕ} (m : MPGAM d) {x : Fin d → ℝ} (hx : x ∈ m.box) :
    m.polySumLower x ≤ m.polySum x :=
  Finset.sum_le_sum fun i _ ↦ convexEnv_le_of_mem (poly_bddBelow _ _ _) (hx i)
theorem MPGAM.polySum_le_polySumUpper {d : ℕ} (m : MPGAM d) {x : Fin d → ℝ} (hx : x ∈ m.box) :
    m.polySum x ≤ m.polySumUpper x :=
  Finset.sum_le_sum fun i _ ↦ le_concaveEnv_of_mem (poly_bddAbove _ _ _) (hx i)
theorem MPGAM.polySumLower_eq_grahamEnvelope {d : ℕ} (m : MPGAM d) {x : Fin d → ℝ}
    (hx : x ∈ m.box) :
    m.polySumLower x =
      ∑ i : Fin d, grahamEnvelope (m.poly i) (m.xL i) (m.xU i) (m.hBox i) (x i) :=
  Finset.sum_congr rfl fun i _ ↦
    (grahamEnvelope_eq_convexEnv (m.poly i) (m.xL i) (m.xU i) (m.hBox i) (x i) (hx i)).symm
theorem MPGAM.continuousOn_polySumLower {d : ℕ} (m : MPGAM d) : ContinuousOn m.polySumLower m.box :=
  continuousOn_finset_sum_set Finset.univ _ fun i _ ↦
    (continuousOn_convexEnv_poly_Icc (m.poly i) (m.xL i) (m.xU i) (m.hBox i)).comp
      (continuous_apply i).continuousOn fun _ hx ↦ hx i
theorem MPGAM.continuousOn_polySumUpper {d : ℕ} (m : MPGAM d) : ContinuousOn m.polySumUpper m.box :=
  continuousOn_finset_sum_set Finset.univ _ fun i _ ↦
    (continuousOn_concaveEnv_poly_Icc (m.poly i) (m.xL i) (m.xU i) (m.hBox i)).comp
      (continuous_apply i).continuousOn fun _ hx ↦ hx i

/-- Minimum of `P^-` over `B`: `min_{x ∈ B} P^-(x)`. -/
noncomputable def MPGAM.minPolySumLower {d : ℕ} (m : MPGAM d) : ℝ := sInf (m.polySumLower '' m.box)

/-- Maximum of `P^+` over `B`: `max_{x ∈ B} P^+(x)`. -/
noncomputable def MPGAM.maxPolySumUpper {d : ℕ} (m : MPGAM d) : ℝ := sSup (m.polySumUpper '' m.box)

/-- Link-function relaxation interval `I = [min_{x ∈ B} P^-(x), max_{x ∈ B} P^+(x)]`. -/
noncomputable def MPGAM.linkDomain {d : ℕ} (m : MPGAM d) : Set ℝ :=
  Icc m.minPolySumLower m.maxPolySumUpper

theorem MPGAM.linkDomain_def {d : ℕ} (m : MPGAM d) :
    m.linkDomain = Icc m.minPolySumLower m.maxPolySumUpper := by rfl
theorem MPGAM.minPolySumLower_isLeast {d : ℕ} (m : MPGAM d) :
    IsLeast (m.polySumLower '' m.box) m.minPolySumLower :=
  (m.isCompact_box.image_of_continuousOn m.continuousOn_polySumLower).isLeast_sInf
    (m.nonempty_box.image _)
theorem MPGAM.maxPolySumUpper_isGreatest {d : ℕ} (m : MPGAM d) :
    IsGreatest (m.polySumUpper '' m.box) m.maxPolySumUpper :=
  (m.isCompact_box.image_of_continuousOn m.continuousOn_polySumUpper).isGreatest_sSup
    (m.nonempty_box.image _)
theorem MPGAM.polySumLower_mem_linkDomain {d : ℕ} (m : MPGAM d) {x : Fin d → ℝ}
    (hx : x ∈ m.box) : m.polySumLower x ∈ m.linkDomain :=
  ⟨m.minPolySumLower_isLeast.2 ⟨x, hx, rfl⟩, (m.polySumLower_le_polySum hx).trans
    ((m.polySum_le_polySumUpper hx).trans (m.maxPolySumUpper_isGreatest.2 ⟨x, hx, rfl⟩))⟩
theorem MPGAM.polySumUpper_mem_linkDomain {d : ℕ} (m : MPGAM d) {x : Fin d → ℝ}
    (hx : x ∈ m.box) : m.polySumUpper x ∈ m.linkDomain :=
  ⟨(m.minPolySumLower_isLeast.2 ⟨x, hx, rfl⟩).trans
    ((m.polySumLower_le_polySum hx).trans (m.polySum_le_polySumUpper hx)),
    m.maxPolySumUpper_isGreatest.2 ⟨x, hx, rfl⟩⟩
theorem MPGAM.minPolySumLower_le_maxPolySumUpper {d : ℕ} (m : MPGAM d) :
    m.minPolySumLower ≤ m.maxPolySumUpper := by
  obtain ⟨x₀, hx₀⟩ := m.nonempty_box
  exact (m.polySumLower_mem_linkDomain hx₀).1.trans (m.polySumLower_mem_linkDomain hx₀).2

/-! ### 4. Monotonicity of Convex Envelopes (`gam.tex` line 139) and Theorem
`\label{thm:gam-envelope}` -/

/-- Claim (`gam.tex` line 139, increasing case): if `Φ` is monotone increasing on `[a, b]`,
then `e_{[a, b]} Φ` agrees with `Φ` at `a` and is monotone increasing on `[a, b]`. -/
theorem monotoneOn_convexEnv_Icc {a b : ℝ} (hab : a ≤ b) {Φ : ℝ → ℝ}
    (hΦ : MonotoneOn Φ (Icc a b)) :
    MonotoneOn (convexEnv (Icc a b) Φ) (Icc a b) ∧ convexEnv (Icc a b) Φ a = Φ a := by
  have hb : BddBelow (Φ '' Icc a b) := ⟨Φ a, fun _ ⟨x, hx, e⟩ ↦ e ▸ hΦ ⟨le_rfl, hab⟩ hx hx.1⟩
  have hle_all : ∀ x ∈ Icc a b, Φ a ≤ convexEnv (Icc a b) Φ x := fun x hx ↦
    le_convexEnv_of_mem (convex_Icc a b)
      ⟨convexOn_const (Φ a) (convex_Icc a b), fun z hz ↦ hΦ ⟨le_rfl, hab⟩ hz hz.1⟩ hx
  have heq_a : convexEnv (Icc a b) Φ a = Φ a :=
    le_antisymm (convexEnv_le_of_mem hb ⟨le_rfl, hab⟩) (hle_all a ⟨le_rfl, hab⟩)
  refine ⟨fun x hx y hy hxy ↦ ?_, heq_a⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hya : 0 < y - a := sub_pos.mpr (hx.1.trans_lt hlt)
    set u := (y - x) / (y - a); set v := (x - a) / (y - a)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hlt.le) hya.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) hya.le
    have huv : u + v = 1 := by dsimp [u, v]; rw [← add_div, sub_add_sub_cancel, div_self hya.ne']
    have hcomb : u * a + v * y = x := by dsimp [u, v]; field_simp [hya.ne']; ring
    have hconv := (convexOn_convexEnv (convex_Icc a b) hb).2 ⟨le_rfl, hab⟩ hy hu hv huv
    simp only [smul_eq_mul, hcomb, heq_a] at hconv
    linarith [mul_le_mul_of_nonneg_left (hle_all y hy) hu,
      show u * convexEnv (Icc a b) Φ y + v * convexEnv (Icc a b) Φ y =
        convexEnv (Icc a b) Φ y by linear_combination convexEnv (Icc a b) Φ y * huv]

/-- Claim (`gam.tex` line 139, decreasing case): if `Φ` is antitone on `[a, b]`, then
`e_{[a, b]} Φ` agrees with `Φ` at `b` and is antitone on `[a, b]`. -/
theorem antitoneOn_convexEnv_Icc {a b : ℝ} (hab : a ≤ b) {Φ : ℝ → ℝ}
    (hΦ : AntitoneOn Φ (Icc a b)) :
    AntitoneOn (convexEnv (Icc a b) Φ) (Icc a b) ∧ convexEnv (Icc a b) Φ b = Φ b := by
  have hb : BddBelow (Φ '' Icc a b) := ⟨Φ b, fun _ ⟨x, hx, e⟩ ↦ e ▸ hΦ hx ⟨hab, le_rfl⟩ hx.2⟩
  have hle_all : ∀ x ∈ Icc a b, Φ b ≤ convexEnv (Icc a b) Φ x := fun x hx ↦
    le_convexEnv_of_mem (convex_Icc a b)
      ⟨convexOn_const (Φ b) (convex_Icc a b), fun z hz ↦ hΦ hz ⟨hab, le_rfl⟩ hz.2⟩ hx
  have heq_b : convexEnv (Icc a b) Φ b = Φ b :=
    le_antisymm (convexEnv_le_of_mem hb ⟨hab, le_rfl⟩) (hle_all b ⟨hab, le_rfl⟩)
  refine ⟨fun x hx y hy hxy ↦ ?_, heq_b⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hbx : 0 < b - x := sub_pos.mpr (hlt.trans_le hy.2)
    set u := (b - y) / (b - x); set v := (y - x) / (b - x)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy.2) hbx.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hlt.le) hbx.le
    have huv : u + v = 1 := by dsimp [u, v]; rw [← add_div, sub_add_sub_cancel, div_self hbx.ne']
    have hcomb : u * x + v * b = y := by dsimp [u, v]; field_simp [hbx.ne']; ring
    have hconv := (convexOn_convexEnv (convex_Icc a b) hb).2 hx ⟨hab, le_rfl⟩ hu hv huv
    simp only [smul_eq_mul, hcomb, heq_b] at hconv
    linarith [mul_le_mul_of_nonneg_left (hle_all x hx) hv,
      show u * convexEnv (Icc a b) Φ x + v * convexEnv (Icc a b) Φ x =
        convexEnv (Icc a b) Φ x by linear_combination convexEnv (Icc a b) Φ x * huv]

/-- Convex relaxation `M'` of an `MPGAM`:
`e_I Φ (P^-(x))` when `Φ` is monotone increasing, and `e_I Φ (P^+(x))` when `Φ` is antitone. -/
noncomputable def MPGAM.relaxation {d : ℕ} (m : MPGAM d) (x : Fin d → ℝ) : ℝ := by
  classical
  exact if Monotone m.link then convexEnv m.linkDomain m.link (m.polySumLower x)
    else convexEnv m.linkDomain m.link (m.polySumUpper x)

theorem MPGAM.relaxation_eq_of_monotone {d : ℕ} (m : MPGAM d) (hm : Monotone m.link)
    (x : Fin d → ℝ) : m.relaxation x = convexEnv m.linkDomain m.link (m.polySumLower x) := by
  dsimp only [MPGAM.relaxation]; split_ifs; rfl

theorem MPGAM.relaxation_eq_of_antitone {d : ℕ} (m : MPGAM d) (ha : Antitone m.link)
    {x : Fin d → ℝ} (hx : x ∈ m.box) :
    m.relaxation x = convexEnv m.linkDomain m.link (m.polySumUpper x) := by
  dsimp only [MPGAM.relaxation]; split_ifs with hm
  · have hle := m.minPolySumLower_le_maxPolySumUpper
    have hconst : ∀ y ∈ m.linkDomain,
        convexEnv m.linkDomain m.link y = m.link m.minPolySumLower := fun y hy ↦ by
      rw [MPGAM.linkDomain_def] at hy ⊢
      have h1 := (monotoneOn_convexEnv_Icc hle (hm.monotoneOn _)).1 ⟨le_rfl, hle⟩ hy hy.1
      have h2 := (antitoneOn_convexEnv_Icc hle (ha.antitoneOn _)).1 ⟨le_rfl, hle⟩ hy hy.1
      rw [(monotoneOn_convexEnv_Icc hle (hm.monotoneOn _)).2] at h1 h2; exact le_antisymm h2 h1
    rw [hconst _ (m.polySumLower_mem_linkDomain hx), hconst _ (m.polySumUpper_mem_linkDomain hx)]
  · rfl

private theorem MPGAM.exists_min_polySumLower {d : ℕ} (m : MPGAM d) :
    ∃ z ∈ m.box, m.polySumLower z = m.minPolySumLower ∧
      m.polySum z = m.minPolySumLower ∧ ∀ x ∈ m.box, m.minPolySumLower ≤ m.polySum x := by
  choose z hz_mem hz_min using fun i : Fin d ↦
    isCompact_Icc.exists_isMinOn ⟨m.xL i, le_rfl, m.hBox i⟩ (m.poly i).continuous.continuousOn
  have hcomp_le : ∀ (i : Fin d) (w : ℝ), w ∈ Icc (m.xL i) (m.xU i) →
      (m.poly i).eval (z i) ≤ convexEnv (Icc (m.xL i) (m.xU i)) (m.poly i).eval w :=
    fun i _ hw ↦ le_convexEnv_of_mem (convex_Icc _ _)
      ⟨convexOn_const _ (convex_Icc _ _), fun _ hy ↦ hz_min i hy⟩ hw
  have hp_eq : m.polySumLower z = m.polySum z := Finset.sum_congr rfl fun i _ ↦
    le_antisymm (convexEnv_le_of_mem (poly_bddBelow _ _ _) (hz_mem i)) (hcomp_le i (z i) (hz_mem i))
  have hmin_eq : m.polySumLower z = m.minPolySumLower :=
    let ⟨w, hw_box, hw_eq⟩ := m.minPolySumLower_isLeast.1
    le_antisymm (hp_eq ▸ hw_eq ▸ Finset.sum_le_sum fun i _ ↦ hcomp_le i (w i) (hw_box i))
      (m.minPolySumLower_isLeast.2 ⟨z, hz_mem, rfl⟩)
  exact ⟨z, hz_mem, hmin_eq, hp_eq ▸ hmin_eq, fun x hx ↦
    (hp_eq ▸ hmin_eq) ▸ Finset.sum_le_sum fun i _ ↦ hz_min i (hx i)⟩

private theorem MPGAM.exists_max_polySumUpper {d : ℕ} (m : MPGAM d) :
    ∃ z ∈ m.box, m.polySumUpper z = m.maxPolySumUpper ∧
      m.polySum z = m.maxPolySumUpper ∧ ∀ x ∈ m.box, m.polySum x ≤ m.maxPolySumUpper := by
  choose z hz_mem hz_max using fun i : Fin d ↦
    isCompact_Icc.exists_isMaxOn ⟨m.xL i, le_rfl, m.hBox i⟩ (m.poly i).continuous.continuousOn
  have hcomp_ge : ∀ (i : Fin d) (w : ℝ), w ∈ Icc (m.xL i) (m.xU i) →
      concaveEnv (Icc (m.xL i) (m.xU i)) (m.poly i).eval w ≤ (m.poly i).eval (z i) :=
    fun i _ hw ↦ concaveEnv_le_of_mem (convex_Icc _ _) (concaveOn_const _ (convex_Icc _ _))
      (fun _ hy ↦ hz_max i hy) hw
  have hp_eq : m.polySumUpper z = m.polySum z := Finset.sum_congr rfl fun i _ ↦
    le_antisymm (hcomp_ge i (z i) (hz_mem i))
      (le_concaveEnv_of_mem (poly_bddAbove _ _ _) (hz_mem i))
  have hmax_eq : m.polySumUpper z = m.maxPolySumUpper :=
    let ⟨w, hw_box, hw_eq⟩ := m.maxPolySumUpper_isGreatest.1
    le_antisymm (m.maxPolySumUpper_isGreatest.2 ⟨z, hz_mem, rfl⟩)
      (hp_eq ▸ hw_eq ▸ Finset.sum_le_sum fun i _ ↦ hcomp_ge i (w i) (hw_box i))
  exact ⟨z, hz_mem, hmax_eq, hp_eq ▸ hmax_eq, fun x hx ↦
    (hp_eq ▸ hmax_eq) ▸ Finset.sum_le_sum fun i _ ↦ hz_max i (hx i)⟩

/-- Theorem `\label{thm:gam-envelope}` (a): `m.relaxation` is a convex relaxation of `m.eval`
on `m.box`. -/
theorem mpgam_relaxation_isConvexRelaxation {d : ℕ} (m : MPGAM d) :
    ConvexOn ℝ m.box m.relaxation ∧ ∀ x ∈ m.box, m.relaxation x ≤ m.eval x := by
  have hbb : BddBelow (m.link '' m.linkDomain) :=
    isCompact_Icc.bddBelow_image m.hDiff.continuous.continuousOn
  have he_conv := convexOn_convexEnv (convex_Icc _ _) hbb
  have hle := m.minPolySumLower_le_maxPolySumUpper
  rcases m.hMono with hm | ha
  · obtain ⟨he_mono, _⟩ := monotoneOn_convexEnv_Icc hle (hm.monotoneOn _)
    have hmem {x} := m.polySumLower_mem_linkDomain (x := x)
    refine ⟨⟨m.convex_box, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x hx ↦ ?_⟩
    · simp only [m.relaxation_eq_of_monotone hm]
      have h1 := he_mono (hmem (m.convex_box hx hy ha hb hab))
        (convex_Icc _ _ (hmem hx) (hmem hy) ha hb hab) (m.convexOn_polySumLower.2 hx hy ha hb hab)
      exact h1.trans (he_conv.2 (hmem hx) (hmem hy) ha hb hab)
    · rw [m.relaxation_eq_of_monotone hm]
      exact (convexEnv_le_of_mem hbb (hmem hx)).trans (hm (m.polySumLower_le_polySum hx))
  · obtain ⟨he_anti, _⟩ := antitoneOn_convexEnv_Icc hle (ha.antitoneOn _)
    have hmem {x} := m.polySumUpper_mem_linkDomain (x := x)
    have hconv : ConvexOn ℝ m.box (fun x ↦ convexEnv m.linkDomain m.link (m.polySumUpper x)) :=
      ⟨m.convex_box, fun x hx y hy a b ha hb hab ↦ by
        have h1 := he_anti (convex_Icc _ _ (hmem hx) (hmem hy) ha hb hab)
          (hmem (m.convex_box hx hy ha hb hab)) (m.concaveOn_polySumUpper.2 hx hy ha hb hab)
        exact h1.trans (he_conv.2 (hmem hx) (hmem hy) ha hb hab)⟩
    refine ⟨hconv.congr fun x hx ↦ (m.relaxation_eq_of_antitone ha hx).symm, fun x hx ↦ ?_⟩
    rw [m.relaxation_eq_of_antitone ha hx]
    exact (convexEnv_le_of_mem hbb (hmem hx)).trans (ha (m.polySum_le_polySumUpper hx))

/-- Theorem `\label{thm:gam-envelope}` (c): the minimum values of `m.relaxation` and `m.eval`
over `m.box` coincide. -/
theorem mpgam_relaxation_min_eq {d : ℕ} (m : MPGAM d) :
    ∃ v : ℝ, IsLeast (m.relaxation '' m.box) v ∧ IsLeast (m.eval '' m.box) v := by
  have hle := m.minPolySumLower_le_maxPolySumUpper
  rcases m.hMono with hm | ha
  · obtain ⟨z, hz_box, hz_low, hz_sum, hz_minP⟩ := m.exists_min_polySumLower
    obtain ⟨he_mono, he_left⟩ := monotoneOn_convexEnv_Icc hle (hm.monotoneOn _)
    refine ⟨m.eval z, ⟨⟨z, hz_box, ?_⟩, ?_⟩, ⟨⟨z, hz_box, rfl⟩, fun _ ⟨x, hx, heq⟩ ↦
      heq ▸ hm (hz_sum ▸ hz_minP x hx)⟩⟩
    · rw [m.relaxation_eq_of_monotone hm, hz_low, MPGAM.linkDomain_def, he_left, MPGAM.eval, hz_sum]
    · rintro _ ⟨x, hx, rfl⟩
      rw [m.relaxation_eq_of_monotone hm, MPGAM.eval, hz_sum, MPGAM.linkDomain_def, ← he_left]
      exact he_mono ⟨le_rfl, hle⟩ (m.polySumLower_mem_linkDomain hx)
        (m.minPolySumLower_isLeast.2 ⟨x, hx, rfl⟩)
  · obtain ⟨z, hz_box, hz_high, hz_sum, hz_maxP⟩ := m.exists_max_polySumUpper
    obtain ⟨he_anti, he_right⟩ := antitoneOn_convexEnv_Icc hle (ha.antitoneOn _)
    refine ⟨m.eval z, ⟨⟨z, hz_box, ?_⟩, ?_⟩, ⟨⟨z, hz_box, rfl⟩, fun _ ⟨x, hx, heq⟩ ↦
      heq ▸ ha (hz_sum ▸ hz_maxP x hx)⟩⟩
    · rw [m.relaxation_eq_of_antitone ha hz_box, hz_high, MPGAM.linkDomain_def, he_right,
        MPGAM.eval, hz_sum]
    · rintro _ ⟨x, hx, rfl⟩
      rw [m.relaxation_eq_of_antitone ha hx, MPGAM.eval, hz_sum, MPGAM.linkDomain_def, ← he_right]
      exact he_anti (m.polySumUpper_mem_linkDomain hx) ⟨hle, le_rfl⟩
        (m.maxPolySumUpper_isGreatest.2 ⟨x, hx, rfl⟩)

/-- Theorem `\label{thm:gam-envelope}` (b), forward inclusion: every global minimizer of `m.eval`
on `m.box` is also a global minimizer of `m.relaxation` on `m.box`. -/
theorem mpgam_argmin_subset {d : ℕ} (m : MPGAM d) :
    {x ∈ m.box | IsMinOn m.eval m.box x} ⊆ {x ∈ m.box | IsMinOn m.relaxation m.box x} := by
  rintro x ⟨hx_box, hx_min⟩
  obtain ⟨v, hv_rel, hv_eval⟩ := mpgam_relaxation_min_eq m
  have heval_eq : m.eval x = v := by
    obtain ⟨x₀, hx₀_box, hx₀_eq⟩ := hv_eval.1
    exact le_antisymm (hx₀_eq ▸ hx_min hx₀_box) (hv_eval.2 ⟨x, hx_box, rfl⟩)
  have hrel_eq : m.relaxation x = v := le_antisymm
    (heval_eq ▸ (mpgam_relaxation_isConvexRelaxation m).2 x hx_box) (hv_rel.2 ⟨x, hx_box, rfl⟩)
  exact ⟨hx_box, fun y hy ↦ hrel_eq ▸ hv_rel.2 ⟨y, hy, rfl⟩⟩

/-! ### 5. Counterexample to Reverse Inclusion of `\label{thm:gam-envelope}` (b) and Sharp
Repair -/

private noncomputable def cubicRationalLink (z : ℝ) : ℝ := z ^ 3 / (1 + z ^ 2)
private theorem differentiable_cubicRationalLink : Differentiable ℝ cubicRationalLink := fun z ↦
  (differentiableAt_id.pow 3).div ((differentiableAt_const (1 : ℝ)).add (differentiableAt_id.pow 2))
    (by positivity)
private theorem strictMono_cubicRationalLink : StrictMono cubicRationalLink := by
  intro x y hxy; dsimp only [cubicRationalLink]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hquad : 0 < x ^ 2 + x * y + y ^ 2 := by
    by_contra hle; push Not at hle
    have hy0 : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hx0 : x = 0 := by nlinarith [sq_nonneg (2 * x + y)]
    linarith
  nlinarith [mul_pos (sub_pos.mpr hxy)
    (show 0 < x ^ 2 * y ^ 2 + (x ^ 2 + x * y + y ^ 2) by positivity)]
private theorem bijective_cubicRationalLink : Function.Bijective cubicRationalLink := by
  refine ⟨strictMono_cubicRationalLink.injective, fun c ↦ ?_⟩
  set R : ℝ := 2 * |c| + 1; have hR1 : 1 ≤ R := by linarith [abs_nonneg c]
  have hlow : cubicRationalLink (-R) ≤ c := (div_le_iff₀ (by positivity)).mpr <| by
    have : 1 + (-R) ^ 2 ≤ 2 * R ^ 2 := by nlinarith
    nlinarith [neg_abs_le c, sq_nonneg R]
  have hhigh : c ≤ cubicRationalLink R := (le_div_iff₀ (by positivity)).mpr <| by
    have : 1 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
    nlinarith [le_abs_self c, sq_nonneg R]
  exact (intermediate_value_Icc (by linarith : -R ≤ R)
    differentiable_cubicRationalLink.continuous.continuousOn ⟨hlow, hhigh⟩).imp fun _ h ↦ h.2

/-- Counterexample to the reverse inclusion `{x ∈ B | IsMinOn M' B x} ⊆ {x ∈ B | IsMinOn M B x}`
of Theorem `\label{thm:gam-envelope}` (b): even when `d = 1`, `B = [0, 2]`, and `link z = z ^ 3 /
(1 + z ^ 2)` is everywhere differentiable, strictly increasing, and bijective on `ℝ`, taking the
concave polynomial `p_0(x) = -(x - 1)^2` gives `P^-(x) ≡ -1` and `M'(x) ≡ -1/2` on `[0, 2]`, so
`x = 1` minimizes `M'` without minimizing `M(x) = link(-(x - 1)^2)`. -/
theorem mpgam_argmin_counterexample :
    ∃ m : MPGAM 1,
      m.xL 0 = 0 ∧ m.xU 0 = 2 ∧
      m.poly 0 = -(Polynomial.X - Polynomial.C 1) ^ 2 ∧
      m.link = (fun z : ℝ ↦ z ^ 3 / (1 + z ^ 2)) ∧
      Differentiable ℝ m.link ∧ StrictMono m.link ∧ Function.Bijective m.link ∧
      IsMinOn m.relaxation m.box (fun _ ↦ 1) ∧
      ¬ IsMinOn m.eval m.box (fun _ ↦ 1) := by
  let m : MPGAM 1 := {
    xL := fun _ ↦ 0, xU := fun _ ↦ 2, hBox := fun _ ↦ by norm_num
    poly := fun _ ↦ -(Polynomial.X - Polynomial.C 1) ^ 2
    link := cubicRationalLink, hDiff := differentiable_cubicRationalLink
    hMono := Or.inl strictMono_cubicRationalLink.monotone }
  have hP0 : m.polySum (fun _ ↦ 0) = -1 := by simp [m, MPGAM.polySum, eval_sub, eval_pow]
  have h0_mem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ m.box := fun _ ↦ by norm_num
  refine ⟨m, rfl, rfl, rfl, rfl, differentiable_cubicRationalLink,
    strictMono_cubicRationalLink, bijective_cubicRationalLink, ?_, ?_⟩
  · have hP_ge : ∀ x ∈ m.box, -1 ≤ m.polySum x := fun x hx ↦ by
      have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 2 := hx 0
      simp only [m, MPGAM.polySum, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, eval_neg, eval_pow, eval_sub, eval_X, eval_C]
      nlinarith [sq_nonneg (x 0 - 1)]
    have hrel0 := (mpgam_argmin_subset m ⟨h0_mem, fun x hx ↦ by
      change m.link (m.polySum (fun _ ↦ 0)) ≤ m.link (m.polySum x)
      rw [hP0]; exact strictMono_cubicRationalLink.monotone (hP_ge x hx)⟩).2
    have hconv_lower : ∀ y ∈ Icc (0 : ℝ) 2,
        convexEnv (Icc (0 : ℝ) 2) (m.poly 0).eval y = -1 := fun y hy ↦ by
      have hge : -1 ≤ convexEnv (Icc (0 : ℝ) 2) (m.poly 0).eval y :=
        le_convexEnv_of_mem (convex_Icc 0 2) ⟨convexOn_const (-1 : ℝ) (convex_Icc 0 2),
          fun z hz ↦ by
            simp only [m, eval_neg, eval_pow, eval_sub, eval_X, eval_C]; nlinarith [hz.1, hz.2]⟩ hy
      have h0 : (0 : ℝ) ∈ Icc 0 2 := ⟨by norm_num, by norm_num⟩
      have h2 : (2 : ℝ) ∈ Icc 0 2 := ⟨by norm_num, by norm_num⟩
      have hle0 := convexEnv_le_of_mem (poly_bddBelow (m.poly 0) 0 2) h0
      have hle2 := convexEnv_le_of_mem (poly_bddBelow (m.poly 0) 0 2) h2
      have hev0 : (m.poly 0).eval 0 = -1 := by simp [m, eval_sub, eval_pow]
      have hev2 : (m.poly 0).eval 2 = -1 := by simp [m, eval_sub, eval_pow]; norm_num
      have hu : 0 ≤ (2 - y) / 2 := div_nonneg (sub_nonneg.mpr hy.2) (by norm_num)
      have hv : 0 ≤ y / 2 := div_nonneg hy.1 (by norm_num)
      have hc := (convexOn_convexEnv (convex_Icc (0 : ℝ) 2) (poly_bddBelow (m.poly 0) 0 2)).2 h0 h2
        hu hv (by ring)
      have hcomb : (2 - y) / 2 * 0 + y / 2 * 2 = y := by ring
      simp only [smul_eq_mul, hcomb] at hc; exact le_antisymm (by nlinarith) hge
    have hrel_eq : m.relaxation (fun _ ↦ 1) = m.relaxation (fun _ ↦ 0) := by
      rw [m.relaxation_eq_of_monotone strictMono_cubicRationalLink.monotone,
        m.relaxation_eq_of_monotone strictMono_cubicRationalLink.monotone]
      congr 1; simp only [MPGAM.polySumLower, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]; rw [hconv_lower 1 (by norm_num), hconv_lower 0 (by norm_num)]
    intro x hx; change m.relaxation (fun _ ↦ 1) ≤ m.relaxation x; rw [hrel_eq]; exact hrel0 hx
  · intro hmin1; have hle := hmin1 h0_mem
    have hP1 : m.polySum (fun _ ↦ 1) = 0 := by simp [m, MPGAM.polySum, eval_sub, eval_pow]
    change m.link (m.polySum (fun _ ↦ 1)) ≤ m.link (m.polySum (fun _ ↦ 0)) at hle
    rw [hP0, hP1] at hle; exact not_lt_of_ge hle (strictMono_cubicRationalLink (by norm_num))

private theorem affine_minorant_convexOn {s : Set ℝ} (hs : Convex ℝ s) (c₀ x₀ k : ℝ) :
    ConvexOn ℝ s (fun y ↦ c₀ + k * (y - x₀)) :=
  ⟨hs, fun y₁ _ y₂ _ a b _ _ hab ↦ by
    simp only [smul_eq_mul]; linarith [show c₀ + k * (a * y₁ + b * y₂ - x₀) =
      a * (c₀ + k * (y₁ - x₀)) + b * (c₀ + k * (y₂ - x₀)) by
        linear_combination -(c₀ - k * x₀) * hab]⟩
private theorem MPGAM.polySum_update_eq {d : ℕ} (m : MPGAM d) (z : Fin d → ℝ) (i : Fin d)
    (w : ℝ) :
    m.polySum (Function.update z i w) + (m.poly i).eval (z i) =
      m.polySum z + (m.poly i).eval w := by
  dsimp only [MPGAM.polySum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring
private theorem MPGAM.update_mem_box {d : ℕ} (m : MPGAM d) {z : Fin d → ℝ} (hz_box : z ∈ m.box)
    (i : Fin d) {w : ℝ} (hw : w ∈ Icc (m.xL i) (m.xU i)) : Function.update z i w ∈ m.box :=
  fun j ↦ by by_cases hji : j = i <;> simp [hji, hw, hz_box j]
private theorem finset_sum_eq_of_le {d : ℕ} {f g : Fin d → ℝ}
    (hle : ∀ i : Fin d, f i ≤ g i) (hsum : ∑ i : Fin d, g i = ∑ i : Fin d, f i) :
    ∀ i : Fin d, g i = f i := fun i ↦
  ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hsum.symm i (Finset.mem_univ i)).symm

/-- Sharp repair of Theorem `\label{thm:gam-envelope}` (b): when `Φ` has a strict supporting slope
at the optimal link input (`s > 0` at `min_B P^-` when increasing; `s < 0` at `max_B P^+` when
decreasing) AND each univariate envelope agrees with its polynomial on its optimal set,
`argmin_{x ∈ B} M'(x) = argmin_{x ∈ B} M(x)` holds exactly. -/
theorem mpgam_argmin_eq_of_supporting_slope {d : ℕ} (m : MPGAM d)
    (hlink :
      (Monotone m.link → ∃ s > 0, ∀ y ∈ m.linkDomain,
        m.link m.minPolySumLower + s * (y - m.minPolySumLower) ≤ m.link y) ∧
      (Antitone m.link → ∃ s < 0, ∀ y ∈ m.linkDomain,
        m.link m.maxPolySumUpper + s * (y - m.maxPolySumUpper) ≤ m.link y))
    (hcomp :
      (Monotone m.link → ∀ i : Fin d, ∀ w ∈ Icc (m.xL i) (m.xU i),
        IsMinOn (convexEnv (Icc (m.xL i) (m.xU i)) (m.poly i).eval) (Icc (m.xL i) (m.xU i)) w →
          IsMinOn (m.poly i).eval (Icc (m.xL i) (m.xU i)) w) ∧
      (Antitone m.link → ∀ i : Fin d, ∀ w ∈ Icc (m.xL i) (m.xU i),
        IsMaxOn (concaveEnv (Icc (m.xL i) (m.xU i)) (m.poly i).eval) (Icc (m.xL i) (m.xU i)) w →
          IsMaxOn (m.poly i).eval (Icc (m.xL i) (m.xU i)) w)) :
    {x ∈ m.box | IsMinOn m.relaxation m.box x} = {x ∈ m.box | IsMinOn m.eval m.box x} := by
  refine Subset.antisymm (fun x ⟨hx_box, hx_min⟩ ↦ ⟨hx_box, ?_⟩) (mpgam_argmin_subset m)
  obtain ⟨v, hv_rel, hv_eval⟩ := mpgam_relaxation_min_eq m
  have hrel_x : m.relaxation x = v := by
    obtain ⟨x₀, hx₀_box, hx₀_eq⟩ := hv_rel.1
    exact le_antisymm (hx₀_eq ▸ hx_min hx₀_box) (hv_rel.2 ⟨x, hx_box, rfl⟩)
  have hconv_dom : Convex ℝ m.linkDomain := convex_Icc _ _
  set I := fun i ↦ Icc (m.xL i) (m.xU i)
  rcases m.hMono with hm | ha
  · obtain ⟨z, hz_box, hz_low, hz_sum, hz_minP⟩ := m.exists_min_polySumLower
    have hv_eq : v = m.link m.minPolySumLower := by
      have hz_eval : m.eval z = v := le_antisymm
        (by obtain ⟨y, hy, rfl⟩ := hv_eval.1; exact hm (hz_sum ▸ hz_minP y hy))
        (hv_eval.2 ⟨z, hz_box, rfl⟩)
      rw [← hz_eval, MPGAM.eval, hz_sum]
    obtain ⟨s, hs_pos, hsupp⟩ := hlink.1 hm
    have hle_env := le_convexEnv_of_mem hconv_dom
      ⟨affine_minorant_convexOn hconv_dom (m.link m.minPolySumLower) m.minPolySumLower s, hsupp⟩
      (m.polySumLower_mem_linkDomain hx_box)
    rw [← m.relaxation_eq_of_monotone hm, hrel_x, hv_eq] at hle_env
    have hp_ge := m.minPolySumLower_isLeast.2 ⟨x, hx_box, rfl⟩
    have hp_eq : m.polySumLower x = m.minPolySumLower := by
      have := nonpos_of_mul_nonpos_right
        (show s * (m.polySumLower x - m.minPolySumLower) ≤ 0 by linarith) hs_pos; linarith
    have hmin_comp_z : ∀ (i : Fin d) {w : ℝ}, w ∈ I i → (m.poly i).eval (z i) ≤ (m.poly i).eval w :=
      fun i w hw ↦ by
        linarith [hz_sum ▸ hz_minP _ (m.update_mem_box hz_box i hw), m.polySum_update_eq z i w]
    have hcomp_bound : ∀ (i : Fin d) {w : ℝ}, w ∈ I i →
        convexEnv (I i) (m.poly i).eval (z i) ≤ convexEnv (I i) (m.poly i).eval w := fun i w hw ↦
      (convexEnv_le_of_mem (poly_bddBelow _ _ _) (hz_box i)).trans (le_convexEnv_of_mem
        (convex_Icc _ _) ⟨convexOn_const _ (convex_Icc _ _), fun _ hy ↦ hmin_comp_z i hy⟩ hw)
    have hterm_eq :=
      finset_sum_eq_of_le (fun i ↦ hcomp_bound i (hx_box i)) (hp_eq.trans hz_low.symm)
    have hpoly_eq : ∀ i : Fin d, (m.poly i).eval (x i) = (m.poly i).eval (z i) := fun i ↦
      le_antisymm (hcomp.1 hm i (x i) (hx_box i) (fun w hw ↦ by
        change convexEnv _ _ (x i) ≤ convexEnv _ _ w; rw [hterm_eq i]; exact hcomp_bound i hw)
        (hz_box i)) (hmin_comp_z i (hx_box i))
    intro y hy; change m.link (m.polySum x) ≤ m.link (m.polySum y)
    have hp_x_eq : m.polySum x = m.minPolySumLower :=
      (Finset.sum_congr rfl fun i _ ↦ hpoly_eq i).trans hz_sum
    rw [hp_x_eq]; exact hm (hz_minP y hy)
  · obtain ⟨z, hz_box, hz_high, hz_sum, hz_maxP⟩ := m.exists_max_polySumUpper
    have hv_eq : v = m.link m.maxPolySumUpper := by
      have hz_eval : m.eval z = v := le_antisymm
        (by obtain ⟨y, hy, rfl⟩ := hv_eval.1; exact ha (hz_sum ▸ hz_maxP y hy))
        (hv_eval.2 ⟨z, hz_box, rfl⟩)
      rw [← hz_eval, MPGAM.eval, hz_sum]
    obtain ⟨s, hs_neg, hsupp⟩ := hlink.2 ha
    have hle_env := le_convexEnv_of_mem hconv_dom
      ⟨affine_minorant_convexOn hconv_dom (m.link m.maxPolySumUpper) m.maxPolySumUpper s, hsupp⟩
      (m.polySumUpper_mem_linkDomain hx_box)
    rw [← m.relaxation_eq_of_antitone ha hx_box, hrel_x, hv_eq] at hle_env
    have hp_le := m.maxPolySumUpper_isGreatest.2 ⟨x, hx_box, rfl⟩
    have hp_eq : m.polySumUpper x = m.maxPolySumUpper := by
      have := nonneg_of_mul_nonpos_right
        (show s * (m.polySumUpper x - m.maxPolySumUpper) ≤ 0 by linarith) hs_neg; linarith
    have hmax_comp_z : ∀ (i : Fin d) {w : ℝ}, w ∈ I i → (m.poly i).eval w ≤ (m.poly i).eval (z i) :=
      fun i w hw ↦ by
        linarith [hz_sum ▸ hz_maxP _ (m.update_mem_box hz_box i hw), m.polySum_update_eq z i w]
    have hcomp_bound : ∀ (i : Fin d) {w : ℝ}, w ∈ I i →
        concaveEnv (I i) (m.poly i).eval w ≤ concaveEnv (I i) (m.poly i).eval (z i) := fun i w hw ↦
      (concaveEnv_le_of_mem (convex_Icc _ _) (concaveOn_const _ (convex_Icc _ _))
        (fun _ hy ↦ hmax_comp_z i hy) hw).trans
        (le_concaveEnv_of_mem (poly_bddAbove _ _ _) (hz_box i))
    have hterm_eq :=
      finset_sum_eq_of_le (fun i ↦ hcomp_bound i (hx_box i)) (hz_high.trans hp_eq.symm)
    have hpoly_eq : ∀ i : Fin d, (m.poly i).eval (x i) = (m.poly i).eval (z i) := fun i ↦
      le_antisymm (hmax_comp_z i (hx_box i)) (hcomp.2 ha i (x i) (hx_box i) (fun w hw ↦ by
        change concaveEnv _ _ w ≤ concaveEnv _ _ (x i); rw [← hterm_eq i]; exact hcomp_bound i hw)
        (hz_box i))
    intro y hy; change m.link (m.polySum x) ≤ m.link (m.polySum y)
    have hp_x_eq : m.polySum x = m.maxPolySumUpper :=
      (Finset.sum_congr rfl fun i _ ↦ hpoly_eq i).trans hz_sum
    rw [hp_x_eq]; exact ha (hz_maxP y hy)

private theorem exists_pos_supporting_slope_of_monotone {Φ : ℝ → ℝ} (hm : Monotone Φ)
    (hDiff : Differentiable ℝ Φ) {a b : ℝ} (hab : a ≤ b) (hd : deriv Φ a ≠ 0) :
    ∃ s > 0, ∀ y ∈ Icc a b, Φ a + s * (y - a) ≤ Φ y := by
  have htend := hasDerivAt_iff_tendsto_slope.mp (hDiff a).hasDerivAt
  have hd_pos : 0 < deriv Φ a := by
    refine lt_of_le_of_ne ?_ hd.symm; by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (htend.eventually (Iio_mem_nhds hlt)))
    have hneg := hball (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
      (by linarith : a + δ / 2 ≠ a)
    rw [slope_def_field] at hneg
    have hnum_neg := ((div_neg_iff.mp hneg).resolve_left (fun h ↦ by linarith [h.2])).1
    exact not_lt_of_ge (hm (by linarith : a ≤ a + δ / 2)) (by linarith)
  rcases eq_or_lt_of_le hab with rfl | hlt_ab
  · exact ⟨1, zero_lt_one, fun y hy ↦ by have hya : y = a := le_antisymm hy.2 hy.1; subst hya; simp⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (htend.eventually (Ioi_mem_nhds (by linarith : deriv Φ a / 2 < deriv Φ a))))
    set c := min (a + δ / 2) b; have hac : a < c := lt_min (by linarith) hlt_ab
    have hca_lt_δ : c - a < δ := by have : c ≤ a + δ / 2 := min_le_left _ _; linarith
    have hleft : ∀ y ∈ Icc a c, Φ a + (deriv Φ a / 2) * (y - a) ≤ Φ y := fun y hy ↦ by
      rcases eq_or_lt_of_le hy.1 with rfl | hya
      · simp
      · have hgt := hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hya)]; linarith [hy.2])
          hya.ne'
        rw [slope_def_field] at hgt; have h1 := (lt_div_iff₀ (sub_pos.mpr hya)).mp hgt; linarith
    have hc_bound : (deriv Φ a / 2) * (c - a) ≤ Φ c - Φ a := by linarith [hleft c ⟨hac.le, le_rfl⟩]
    set s₂ := ((deriv Φ a / 2) * (c - a)) / (b - a)
    have hs₂_pos : 0 < s₂ :=
      div_pos (mul_pos (half_pos hd_pos) (sub_pos.mpr hac)) (sub_pos.mpr hlt_ab)
    refine ⟨min (deriv Φ a / 2) s₂, lt_min (half_pos hd_pos) hs₂_pos, fun y hy ↦ ?_⟩
    rcases le_or_gt y c with hyc | hcy
    · have h1 := hleft y ⟨hy.1, hyc⟩; have := min_le_left (deriv Φ a / 2) s₂
      nlinarith [sub_nonneg.mpr hy.1]
    · have := min_le_right (deriv Φ a / 2) s₂
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 a) hs₂_pos.le
      have h2 : s₂ * (b - a) = (deriv Φ a / 2) * (c - a) :=
        div_mul_cancel₀ _ (sub_pos.mpr hlt_ab).ne'
      have h3 : Φ c ≤ Φ y := hm hcy.le; nlinarith [sub_nonneg.mpr hy.1]

private theorem exists_neg_supporting_slope_of_antitone {Φ : ℝ → ℝ} (ha : Antitone Φ)
    (hDiff : Differentiable ℝ Φ) {a b : ℝ} (hab : a ≤ b) (hd : deriv Φ b ≠ 0) :
    ∃ s < 0, ∀ y ∈ Icc a b, Φ b + s * (y - b) ≤ Φ y := by
  have hΨ_deriv : deriv (fun t ↦ Φ (-t)) (-b) ≠ 0 := by
    have hcomp : HasDerivAt (fun t ↦ Φ (-t)) (deriv Φ (-(-b)) * (-1)) (-b) :=
      (hDiff (-(-b))).hasDerivAt.comp (-b) (hasDerivAt_neg (-b))
    rw [hcomp.deriv, neg_neg]; exact mul_ne_zero hd (by norm_num)
  obtain ⟨s₀, hs₀_pos, hsupp⟩ := exists_pos_supporting_slope_of_monotone
    (fun _ _ ht ↦ ha (neg_le_neg ht)) (hDiff.comp differentiable_neg) (neg_le_neg hab) hΨ_deriv
  refine ⟨-s₀, neg_lt_zero.mpr hs₀_pos, fun y hy ↦ ?_⟩
  have h1 := hsupp (-y) ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩; rw [neg_neg, neg_neg] at h1
  linarith [show -s₀ * (y - b) = s₀ * (-y - -b) by ring]

/-- Corollary of `mpgam_argmin_eq_of_supporting_slope`: if `m.link` has nonzero derivative at
`m.minPolySumLower` when increasing (and at `m.maxPolySumUpper` when decreasing), together with
component-wise envelope minimizer/maximizer exactness, then
`argmin_{x ∈ B} M'(x) = argmin_{x ∈ B} M(x)`. -/
theorem mpgam_argmin_eq_of_deriv_ne_zero {d : ℕ} (m : MPGAM d)
    (hderiv :
      (Monotone m.link → deriv m.link m.minPolySumLower ≠ 0) ∧
      (Antitone m.link → deriv m.link m.maxPolySumUpper ≠ 0))
    (hcomp :
      (Monotone m.link → ∀ i : Fin d, ∀ w ∈ Icc (m.xL i) (m.xU i),
        IsMinOn (convexEnv (Icc (m.xL i) (m.xU i)) (m.poly i).eval) (Icc (m.xL i) (m.xU i)) w →
          IsMinOn (m.poly i).eval (Icc (m.xL i) (m.xU i)) w) ∧
      (Antitone m.link → ∀ i : Fin d, ∀ w ∈ Icc (m.xL i) (m.xU i),
        IsMaxOn (concaveEnv (Icc (m.xL i) (m.xU i)) (m.poly i).eval) (Icc (m.xL i) (m.xU i)) w →
          IsMaxOn (m.poly i).eval (Icc (m.xL i) (m.xU i)) w)) :
    {x ∈ m.box | IsMinOn m.relaxation m.box x} = {x ∈ m.box | IsMinOn m.eval m.box x} :=
  mpgam_argmin_eq_of_supporting_slope m ⟨fun hm ↦ exists_pos_supporting_slope_of_monotone hm
    m.hDiff m.minPolySumLower_le_maxPolySumUpper (hderiv.1 hm), fun ha ↦
    exists_neg_supporting_slope_of_antitone ha m.hDiff m.minPolySumLower_le_maxPolySumUpper
    (hderiv.2 ha)⟩ hcomp

end Papers.arxiv_2604_03871
