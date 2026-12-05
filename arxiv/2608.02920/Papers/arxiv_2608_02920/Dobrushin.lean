module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Nir, David Peleg, "Diameter-Free
   Distributed Frequency Control for Graph Coloring in the CONGEST Model", arXiv:2608.02920,
   https://arxiv.org/abs/2608.02920. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02920.ProbTools
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.MarkovChain.PathCoupling
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dobrushin Interdependence and Self-Bounding Concentration (`arXiv:2608.02920`, §2.2)

This module proves Section 2.2 (`cor:paulin-self-bounding`, Paulin 2014, Corollary 3.2) of
Amit Nir and David Peleg, *"Diameter-Free Distributed Frequency Control for Graph Coloring in the
CONGEST Model"* (`arXiv:2608.02920`), unconditionally under standard Lean axioms via Glauber
exchangeable pairs, Hamming path coupling, and differential inequalities on the log-MGF.

## Main definitions

* `Papers.arxiv_2608_02920.matrixNormInf`, `Papers.arxiv_2608_02920.matrixNormOne`:
  maximum row and column sums `‖A‖_∞` and `‖A‖_1`.
* `Papers.arxiv_2608_02920.IsConditionalKernel`: fixed coordinate conditional kernels.
* `Papers.arxiv_2608_02920.IsDobrushinMatrix`: Dobrushin interdependence matrix (Eq. 2).
* `Papers.arxiv_2608_02920.IsStarSelfBounding`: `(1, 0)`-`*`-self-bounding property (Eq. 3).

## Main results

* `Papers.arxiv_2608_02920.paulin_self_bounding_upper`: upper tail (Eq. `eq:paulin-upper`).
* `Papers.arxiv_2608_02920.paulin_self_bounding_lower`: lower tail (Eq. `eq:paulin-lower`).
-/

public section

namespace Papers.arxiv_2608_02920

open Finset Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Matrix Row and Column Norms -/

section MatrixNorms

variable {V : Type*} [Fintype V]

/-- Maximum row sum `‖A‖_∞ = max_v ∑_u A_{vu}` (Section 2.2). -/
noncomputable def matrixNormInf (A : V → V → ℝ) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h fun v => ∑ u : V, A v u
  else 0

/-- Maximum column sum `‖A‖_1 = max_u ∑_v A_{vu}` (Section 2.2). -/
noncomputable def matrixNormOne (A : V → V → ℝ) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h fun u => ∑ v : V, A v u
  else 0

/-- Every row sum is bounded by `matrixNormInf A`. -/
theorem sum_row_le_matrixNormInf (A : V → V → ℝ) (v : V) :
    ∑ u : V, A v u ≤ matrixNormInf A := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  rw [matrixNormInf, dite_eq_left hne]
  exact Finset.le_sup' (f := fun w => ∑ u : V, A w u) (Finset.mem_univ v)

/-- Every column sum is bounded by `matrixNormOne A`. -/
theorem sum_col_le_matrixNormOne (A : V → V → ℝ) (u : V) :
    ∑ v : V, A v u ≤ matrixNormOne A := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨u, Finset.mem_univ u⟩
  rw [matrixNormOne, dite_eq_left hne]
  exact Finset.le_sup' (f := fun w => ∑ v : V, A v w) (Finset.mem_univ u)

/-- `matrixNormInf A ≤ M` when every row sum is at most `M` and `0 ≤ M`. -/
theorem matrixNormInf_le {A : V → V → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, ∑ u : V, A v u ≤ M) : matrixNormInf A ≤ M := by
  rw [matrixNormInf]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun v _ => h v
  · exact hM

/-- `matrixNormOne A ≤ M` when every column sum is at most `M` and `0 ≤ M`. -/
theorem matrixNormOne_le {A : V → V → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u, ∑ v : V, A v u ≤ M) : matrixNormOne A ≤ M := by
  rw [matrixNormOne]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun u _ => h u
  · exact hM

/-- For a nonnegative matrix `A`, `0 ≤ matrixNormOne A`. -/
theorem matrixNormOne_nonneg {A : V → V → ℝ} (hA : ∀ v u, 0 ≤ A v u) :
    0 ≤ matrixNormOne A := by
  rw [matrixNormOne]
  split_ifs with hne
  · obtain ⟨u, hu⟩ := hne
    exact le_trans (Finset.sum_nonneg fun v _ => hA v u)
      (Finset.le_sup' (f := fun w => ∑ v : V, A v w) hu)
  · exact le_rfl

end MatrixNorms

/-! ### Conditional Kernels, Dobrushin Matrix, and Self-Bounding Functions -/

/-- A family of coordinate conditional kernels `κ v` is a version of the conditional law of `X_v`
given `X_{-v}` under `P` if `κ v x` depends only on the coordinates `u ≠ v` and satisfies Bayes'
rule `P(x) = (∑ a, P(update x v a)) * κ v x (x v)` for every `v` and `x`. -/
def IsConditionalKernel {V : Type*} [DecidableEq V] {Λ : V → Type*} [∀ v, Fintype (Λ v)]
    (P : PMF (∀ v, Λ v)) (κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)) : Prop :=
  (∀ v x y, (∀ u, u ≠ v → x u = y u) → κ v x = κ v y) ∧
    ∀ v x, P x = (∑ a : Λ v, P (Function.update x v a)) * κ v x (x v)

/-- A nonnegative zero-diagonal matrix `A` is a *Dobrushin interdependence matrix* for the
conditional kernels `κ` if `TVD(κ_v(x_{-v}), κ_v(y_{-v})) ≤ ∑_{u ≠ v} A_{vu} 1{x_u ≠ y_u}` for
every `v, x, y` (Eq. `eq:dobrushin-definition`). -/
def IsDobrushinMatrix {V : Type*} [Fintype V] [DecidableEq V] {Λ : V → Type*}
    [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)) (A : V → V → ℝ) : Prop :=
  (∀ v u, 0 ≤ A v u) ∧
    (∀ v, A v v = 0) ∧
    ∀ v x y, dist (κ v x) (κ v y) ≤
      ∑ u ∈ Finset.univ.erase v, if x u ≠ y u then A v u else 0

/-- A nonnegative function `g` on a finite product space is *`(1, 0)`-`*`-self-bounding* if there
exist coefficients `a_v(x) ∈ [0, 1]` satisfying `g(x) - g(y) ≤ ∑_{v : x_v ≠ y_v} a_v(x)` and
`∑_v a_v(x) ≤ g(x)` (Eq. `eq:self-bounding-definition`). -/
def IsStarSelfBounding {V : Type*} [Fintype V] {Λ : V → Type*} [∀ v, DecidableEq (Λ v)]
    (g : (∀ v, Λ v) → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧
    ∃ a : V → (∀ u, Λ u) → ℝ,
      (∀ v x, 0 ≤ a v x ∧ a v x ≤ 1) ∧
      (∀ x y, g x - g y ≤ ∑ v ∈ Finset.univ.filter (fun v => x v ≠ y v), a v x) ∧
      (∀ x, ∑ v : V, a v x ≤ g x)

/-- Semantic characterization of `IsConditionalKernel`. -/
theorem isConditionalKernel_iff {V : Type*} [DecidableEq V] {Λ : V → Type*} [∀ v, Fintype (Λ v)]
    {P : PMF (∀ v, Λ v)} {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} :
    IsConditionalKernel P κ ↔
      (∀ v x y, (∀ u, u ≠ v → x u = y u) → κ v x = κ v y) ∧
        ∀ v x, P x = (∑ a : Λ v, P (Function.update x v a)) * κ v x (x v) :=
  Iff.rfl

/-- Semantic characterization of `IsDobrushinMatrix`. -/
theorem isDobrushinMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] {Λ : V → Type*}
    [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} {A : V → V → ℝ} :
    IsDobrushinMatrix κ A ↔
      (∀ v u, 0 ≤ A v u) ∧
        (∀ v, A v v = 0) ∧
        ∀ v x y, dist (κ v x) (κ v y) ≤
          ∑ u ∈ Finset.univ.erase v, if x u ≠ y u then A v u else 0 :=
  Iff.rfl

/-- Semantic characterization of `IsStarSelfBounding`. -/
theorem isStarSelfBounding_iff {V : Type*} [Fintype V] {Λ : V → Type*} [∀ v, DecidableEq (Λ v)]
    {g : (∀ v, Λ v) → ℝ} :
    IsStarSelfBounding g ↔
      (∀ x, 0 ≤ g x) ∧
        ∃ a : V → (∀ u, Λ u) → ℝ,
          (∀ v x, 0 ≤ a v x ∧ a v x ≤ 1) ∧
          (∀ x y, g x - g y ≤ ∑ v ∈ Finset.univ.filter (fun v => x v ≠ y v), a v x) ∧
          (∀ x, ∑ v : V, a v x ≤ g x) :=
  Iff.rfl

/-! ### Glauber Dynamics and Exchangeable-Pair Stein Bound -/

/-- Every `(1, 0)`-`*`-self-bounding function is `1`-Lipschitz in Hamming distance. -/
private theorem abs_sub_le_hammingDist_of_starSelfBounding
    {V : Type*} [Fintype V] {Λ : V → Type*} [∀ v, DecidableEq (Λ v)]
    {g : (∀ v, Λ v) → ℝ} (hg : IsStarSelfBounding g) (x y : ∀ v, Λ v) :
    |g x - g y| ≤ (hammingDist x y : ℝ) := by
  obtain ⟨_, a, ha01, hdiff, _⟩ := hg
  have h1 : g x - g y ≤ (hammingDist x y : ℝ) :=
    (hdiff x y).trans ((Finset.sum_le_sum fun v _ => (ha01 v x).2).trans (by simp [hammingDist]))
  have h2 : g y - g x ≤ (hammingDist x y : ℝ) := by
    calc g y - g x
        ≤ ∑ v ∈ Finset.univ.filter (fun v => y v ≠ x v), a v y := hdiff y x
      _ ≤ ∑ _v ∈ Finset.univ.filter (fun v => y v ≠ x v), (1 : ℝ) :=
          Finset.sum_le_sum fun v _ => (ha01 v y).2
      _ = (hammingDist x y : ℝ) := by rw [hammingDist_comm]; simp [hammingDist]
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Single-coordinate heat-bath update chain associated with conditional kernel `κ v`. -/
private noncomputable def glauberCoord {V : Type*} [DecidableEq V] {Λ : V → Type*}
    (κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)) (v : V) : MarkovChain (∀ u, Λ u) where
  step x := (κ v x).map (Function.update x v)

/-- Random-scan Glauber dynamics associated with conditional kernels `κ`. -/
private noncomputable def glauberChain {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Λ : V → Type*} (κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)) : MarkovChain (∀ u, Λ u) where
  step x := (PMF.uniformOfFintype V).bind fun v => (glauberCoord κ v) x

private theorem glauberCoord_apply {V : Type*} [DecidableEq V] {Λ : V → Type*}
    (κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)) (v : V) (x y : ∀ u, Λ u) :
    (glauberCoord κ v) x y =
      @ite ℝ≥0∞ (Function.update x v (y v) = y) (Classical.propDecidable _) (κ v x (y v)) 0 := by
  classical
  change ((κ v x).map (Function.update x v)) y = _
  rw [PMF.map_apply]
  by_cases hxy : Function.update x v (y v) = y
  · rw [ite_eq_left hxy, tsum_eq_single (y v)]
    · simp [hxy]
    · intro a ha
      have hne : y ≠ Function.update x v a := fun h => by
        have := congrFun h v
        simp at this
        exact ha this.symm
      simp [hne]
  · rw [ite_eq_right hxy]
    have hzero : ∀ a : Λ v, (if y = Function.update x v a then κ v x a else 0) = 0 := by
      intro a
      have hne : y ≠ Function.update x v a := fun h => by
        have ha : y v = a := by simpa using congrFun h v
        exact hxy (ha ▸ h.symm)
      simp [hne]
    rw [tsum_congr hzero, tsum_zero]

/-- Each coordinate update `glauberCoord κ v` is reversible with respect to `P`. -/
private theorem isReversible_glauberCoord {V : Type*} [DecidableEq V] {Λ : V → Type*}
    [∀ v, Fintype (Λ v)] {P : PMF (∀ u, Λ u)}
    {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} (hκ : IsConditionalKernel P κ) (v : V) :
    (glauberCoord κ v).IsReversible P := by
  classical
  intro x y
  rw [glauberCoord_apply, glauberCoord_apply]
  by_cases hxy : Function.update x v (y v) = y
  · have hyx : Function.update y v (x v) = x := by
      rw [← hxy, Function.update_idem, Function.update_eq_self]
    have hne : ∀ u, u ≠ v → x u = y u := fun u hu => by
      rw [← hxy, Function.update_of_ne hu]
    have hκeq : κ v x = κ v y := hκ.1 v x y hne
    have hsum : ∑ a : Λ v, P (Function.update x v a) =
        ∑ a : Λ v, P (Function.update y v a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1; ext u
      by_cases hu : u = v
      · subst hu; simp
      · simp [Function.update_of_ne hu, hne u hu]
    rw [ite_eq_left hxy, ite_eq_left hyx, hκ.2 v x, hκ.2 v y, hκeq, hsum]
    ring
  · have hyx : Function.update y v (x v) ≠ x := fun h =>
      hxy (by rw [← h, Function.update_idem, Function.update_eq_self])
    rw [ite_eq_right hxy, ite_eq_right hyx, mul_zero, mul_zero]

/-- Random-scan Glauber dynamics is reversible with respect to `P`. -/
private theorem isReversible_glauberChain {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Λ : V → Type*} [∀ v, Fintype (Λ v)] {P : PMF (∀ u, Λ u)}
    {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} (hκ : IsConditionalKernel P κ) :
    (glauberChain κ).IsReversible P := by
  intro x y
  change P x * ((PMF.uniformOfFintype V).bind fun v => (glauberCoord κ v) x) y =
    P y * ((PMF.uniformOfFintype V).bind fun v => (glauberCoord κ v) y) x
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  calc P x * (PMF.uniformOfFintype V v * (glauberCoord κ v) x y)
      = PMF.uniformOfFintype V v * (P x * (glauberCoord κ v) x y) := by ring
    _ = PMF.uniformOfFintype V v * (P y * (glauberCoord κ v) y x) := by
        rw [isReversible_glauberCoord hκ v x y]
    _ = P y * (PMF.uniformOfFintype V v * (glauberCoord κ v) y x) := by ring

/-- One-step Hamming path coupling for random-scan Glauber dynamics under a Dobrushin matrix `A`. -/
private theorem exists_coupling_glauberChain {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Λ : V → Type*} [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    {P : PMF (∀ u, Λ u)} {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} (hκ : IsConditionalKernel P κ)
    {A : V → V → ℝ} (hA : IsDobrushinMatrix κ A)
    {x y : ∀ u, Λ u} (hxy : hammingDist x y = 1) :
    ∃ ω : PMF ((∀ u, Λ u) × (∀ u, Λ u)),
      ω.map Prod.fst = glauberChain κ x ∧
      ω.map Prod.snd = glauberChain κ y ∧
      ∑ p, (ω p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
        (1 - (1 - matrixNormOne A) / (Fintype.card V : ℝ)) * (hammingDist x y : ℝ) := by
  obtain ⟨u₀, hu₀ne, hu₀eq⟩ := hammingDist_eq_one_iff.mp hxy
  have hopt : ∀ v : V, ∃ μ : PMF (Λ v × Λ v),
      μ.map Prod.fst = κ v x ∧ μ.map Prod.snd = κ v y ∧
      (μ.toOuterMeasure {p | p.1 ≠ p.2}).toReal = dist (κ v x) (κ v y) :=
    fun v => exists_coupling_toReal_eq_dist (κ v x) (κ v y)
  choose μ hμ1 hμ2 hμd using hopt
  let ωv : V → PMF ((∀ u, Λ u) × (∀ u, Λ u)) := fun v =>
    (μ v).map fun p => (Function.update x v p.1, Function.update y v p.2)
  let ω : PMF ((∀ u, Λ u) × (∀ u, Λ u)) := (PMF.uniformOfFintype V).bind ωv
  refine ⟨ω, ?_, ?_, ?_⟩
  · change ((PMF.uniformOfFintype V).bind ωv).map Prod.fst =
      (PMF.uniformOfFintype V).bind fun v => (κ v x).map (Function.update x v)
    rw [PMF.map_bind]
    congr 1; funext v
    change ((μ v).map fun p => (Function.update x v p.1, Function.update y v p.2)).map Prod.fst = _
    rw [PMF.map_comp, ← hμ1 v, PMF.map_comp]; rfl
  · change ((PMF.uniformOfFintype V).bind ωv).map Prod.snd =
      (PMF.uniformOfFintype V).bind fun v => (κ v y).map (Function.update y v)
    rw [PMF.map_bind]
    congr 1; funext v
    change ((μ v).map fun p => (Function.update x v p.1, Function.update y v p.2)).map Prod.snd = _
    rw [PMF.map_comp, ← hμ2 v, PMF.map_comp]; rfl
  · rw [hxy, Nat.cast_one, mul_one]
    change ∑ p, (((PMF.uniformOfFintype V).bind ωv) p).toReal * (hammingDist p.1 p.2 : ℝ) ≤ _
    rw [sum_bind_mul]
    have hstep : ∀ v : V,
        ∑ p, (ωv v p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
          if v = u₀ then 0 else 1 + A v u₀ := by
      intro v
      dsimp only [ωv]
      rw [sum_map_mul]
      have hdis : ∑ p : Λ v × Λ v, ((μ v) p).toReal * (if p.1 ≠ p.2 then (1 : ℝ) else 0) =
          dist (κ v x) (κ v y) := by
        rw [← hμd v, toOuterMeasure_toReal_eq_sum_ite (μ v) {p | p.1 ≠ p.2}]
        exact Finset.sum_congr rfl fun p _ => by simp only [Set.mem_ofPred_eq]
      by_cases hv : v = u₀
      · subst hv
        rw [ite_eq_left rfl]
        have hham : ∀ p : Λ v × Λ v,
            (hammingDist (Function.update x v p.1) (Function.update y v p.2) : ℝ) =
              if p.1 ≠ p.2 then 1 else 0 := by
          intro p
          have hupd : hammingDist (Function.update x v p.1) (Function.update y v p.2) =
              if p.1 = p.2 then 0 else 1 := by
            rw [hammingDist]
            by_cases hp : p.1 = p.2
            · rw [ite_eq_left hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro w _
              by_cases hw : w = v
              · subst hw; simp [hp]
              · simp [hw, hu₀eq w hw]
            · rw [ite_eq_right hp, Finset.card_eq_one]
              refine ⟨v, Finset.ext fun w => ?_⟩
              by_cases hw : w = v
              · subst hw; simp [hp]
              · simp [hw, hu₀eq w hw]
          rw [hupd]; split_ifs <;> simp_all
        simp_rw [hham]
        rw [hdis, hκ.1 v x y hu₀eq, dist_self]
      · rw [ite_eq_right hv]
        have hham : ∀ p : Λ v × Λ v,
            (hammingDist (Function.update x v p.1) (Function.update y v p.2) : ℝ) =
              1 + if p.1 ≠ p.2 then 1 else 0 := by
          intro p
          have hupd : hammingDist (Function.update x v p.1) (Function.update y v p.2) =
              1 + if p.1 ≠ p.2 then 1 else 0 := by
            rw [hammingDist]
            by_cases hp : p.1 = p.2
            · simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
              rw [Finset.card_eq_one]
              refine ⟨u₀, Finset.ext fun w => ?_⟩
              by_cases hw1 : w = v
              · subst hw1; simp [hv]
              · by_cases hw2 : w = u₀
                · subst hw2; simp [hw1, hu₀ne]
                · simp [hw1, hw2, hu₀eq w hw2]
            · simp only [ne_eq, hp, not_false_eq_true, ↓reduceIte]
              have hset : (Finset.univ.filter fun w =>
                  Function.update x v p.1 w ≠ Function.update y v p.2 w) = {u₀, v} := by
                ext w
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton]
                by_cases hw1 : w = v
                · subst hw1; simp [hp]
                · by_cases hw2 : w = u₀
                  · subst hw2; simp [hw1, hu₀ne]
                  · simp [hw1, hw2, hu₀eq w hw2]
              rw [hset, Finset.card_pair (Ne.symm hv)]
          exact_mod_cast hupd
        simp_rw [hham, mul_add, mul_one, Finset.sum_add_distrib, sum_toReal, hdis]
        have hdob : dist (κ v x) (κ v y) ≤ A v u₀ := by
          refine (hA.2.2 v x y).trans ?_
          rw [Finset.sum_eq_single u₀]
          · simp [hu₀ne]
          · intro u _ hne; simp [hu₀eq u hne]
          · intro hmem
            exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hv, Finset.mem_univ u₀⟩) hmem
        linarith
    have hunif : ∀ v : V, (PMF.uniformOfFintype V v).toReal = (Fintype.card V : ℝ)⁻¹ := by
      intro v; simp [PMF.uniformOfFintype_apply]
    simp_rw [hunif, ← Finset.mul_sum]
    have hsum_le : ∑ v : V, ∑ p, (ωv v p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
        ((Fintype.card V : ℝ) - 1) + matrixNormOne A := by
      calc ∑ v : V, ∑ p, (ωv v p).toReal * (hammingDist p.1 p.2 : ℝ)
          ≤ ∑ v : V, if v = u₀ then (0 : ℝ) else 1 + A v u₀ :=
            Finset.sum_le_sum fun v _ => hstep v
        _ = ∑ v ∈ Finset.univ.erase u₀, (1 + A v u₀) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀), ite_eq_left rfl, zero_add]
            exact Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)
        _ = ((Fintype.card V : ℝ) - 1) + ∑ v ∈ Finset.univ.erase u₀, A v u₀ := by
            rw [Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, nsmul_eq_mul,
              mul_one, Nat.cast_sub (Fintype.card_pos (α := V)), Nat.cast_one]
        _ = ((Fintype.card V : ℝ) - 1) + ∑ v : V, A v u₀ := by
            rw [← Finset.add_sum_erase _ (fun v => A v u₀) (Finset.mem_univ u₀), hA.2.1 u₀,
              zero_add]
        _ ≤ ((Fintype.card V : ℝ) - 1) + matrixNormOne A := by
            linarith [sum_col_le_matrixNormOne A u₀]
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc (Fintype.card V : ℝ)⁻¹ *
            ∑ v : V, ∑ p, (ωv v p).toReal * (hammingDist p.1 p.2 : ℝ)
        ≤ (Fintype.card V : ℝ)⁻¹ * (((Fintype.card V : ℝ) - 1) + matrixNormOne A) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 - (1 - matrixNormOne A) / (Fintype.card V : ℝ) := by
          field_simp; ring

/-- Elementary calculus bound for `0 ≤ u < 1`: `-log (1 - u) - u ≤ u ^ 2 / (2 * (1 - u))`. -/
private theorem neg_log_one_sub_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -Real.log (1 - u) - u ≤ u ^ 2 / (2 * (1 - u)) := by
  let f : ℝ → ℝ := fun s => s ^ 2 / (2 * (1 - s)) + Real.log (1 - s) + s
  have hcont : ContinuousOn f (Set.Ico 0 1) := by
    have hsub : ContinuousOn (fun s : ℝ => 1 - s) (Set.Ico 0 1) :=
      continuousOn_const.fun_sub continuousOn_id
    have h1 : ContinuousOn (fun s : ℝ => s ^ 2 / (2 * (1 - s))) (Set.Ico 0 1) :=
      ContinuousOn.div (continuousOn_pow 2) (continuousOn_const.fun_mul hsub)
        (fun s hs => by linarith [hs.2])
    have h2 : ContinuousOn (fun s : ℝ => Real.log (1 - s)) (Set.Ico 0 1) :=
      hsub.log (fun s hs => by linarith [hs.2])
    exact (h1.fun_add h2).fun_add continuousOn_id
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (s ^ 2 / (2 * (1 - s) ^ 2)) s := by
    intro s hs
    have h1s : 1 - s ≠ 0 := by linarith [hs.2]
    have h2s : 2 * (1 - s) ≠ 0 := by linarith [hs.2]
    have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hd2 : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) s := by
      simpa using hd_sub.const_mul (2 : ℝ)
    have hdq : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - t)))
        ((2 * s * (2 * (1 - s)) - s ^ 2 * (-2)) / (2 * (1 - s)) ^ 2) s :=
      hd1.fun_div hd2 h2s
    have hdl : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - s)) s :=
      hd_sub.log h1s
    have hsum : HasDerivAt f
        ((2 * s * (2 * (1 - s)) - s ^ 2 * (-2)) / (2 * (1 - s)) ^ 2 + (-1 / (1 - s)) + 1) s :=
      (hdq.fun_add hdl).fun_add (hasDerivAt_id s)
    have hval : (2 * s * (2 * (1 - s)) - s ^ 2 * (-2)) / (2 * (1 - s)) ^ 2 +
        (-1 / (1 - s)) + 1 = s ^ 2 / (2 * (1 - s) ^ 2) := by
      field_simp; ring
    rwa [hval] at hsum
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont
    · rw [interior_Ico]
      exact fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro s hs
      rw [(hderiv s hs).deriv]; positivity
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at hle hf0
  linarith

/-- Elementary bound for `0 ≤ s ≤ 1 / 2`: `exp s - 1 - s ≤ s ^ 2`. -/
private theorem exp_sub_one_sub_le_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.exp s - 1 - s ≤ s ^ 2 := by
  let g : ℝ → ℝ := fun u => u ^ 2 - (Real.exp u - 1 - u)
  let g' : ℝ → ℝ := fun u => 2 * u + 1 - Real.exp u
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  have hg'_deriv : ∀ u : ℝ, HasDerivAt g' (2 - Real.exp u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 u := by
      simpa using h1.fun_add (hasDerivAt_const u (1 : ℝ))
    exact h2.fun_sub (Real.hasDerivAt_exp u)
  have hg'_mono : MonotoneOn g' (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact (continuous_iff_continuousAt.mpr fun u => (hg'_deriv u).continuousAt).continuousOn
    · exact fun u _ => (hg'_deriv u).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hg'_deriv u).deriv]
      linarith [Real.exp_le_exp.mpr hu.2.le]
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun t : ℝ => Real.exp t - 1 - t) (Real.exp u - 1) u := by
      have ha : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp u) u := by
        simpa using (Real.hasDerivAt_exp u).fun_sub (hasDerivAt_const u (1 : ℝ))
      exact ha.fun_sub (hasDerivAt_id u)
    have h3 : HasDerivAt g (2 * u - (Real.exp u - 1)) u := h1.fun_sub h2
    have hval : 2 * u - (Real.exp u - 1) = g' u := by dsimp [g']; ring
    rwa [hval] at h3
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact (continuous_iff_continuousAt.mpr fun u => (hg_deriv u).continuousAt).continuousOn
    · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hg_deriv u).deriv]
      have h0 : g' 0 = 0 := by simp [g']
      linarith [hg'_mono ⟨le_rfl, by norm_num⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le]
  have h0 : g 0 = 0 := by simp [g]
  have hle := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
  dsimp only [g] at hle h0
  linarith

/-- Core exchangeable-pair Stein bound on the exponential tilt under Dobrushin contraction. -/
private theorem stein_exp_tilt_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Λ : V → Type*} [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    {P : PMF (∀ u, Λ u)} {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} (hκ : IsConditionalKernel P κ)
    {A : V → V → ℝ} (hA : IsDobrushinMatrix κ A) (hA1 : matrixNormOne A < 1)
    {g : (∀ u, Λ u) → ℝ} (hg : IsStarSelfBounding g) (lam : ℝ) :
    |pmfExpect P (fun x => (g x - pmfExpect P g) * Real.exp (lam * g x))| ≤
      (1 - matrixNormOne A)⁻¹ *
        ∑ v : V, ∑ x : ∀ u, Λ u, ∑ y : ∀ u, Λ u,
          if g y < g x then
            (P x).toReal * ((glauberCoord κ v) x y).toReal *
              |Real.exp (lam * g x) - Real.exp (lam * g y)|
          else 0 := by
  set K := glauberChain κ
  set Γ : ℝ := 1 - matrixNormOne A
  set μ : ℝ := pmfExpect P g
  have hn_pos_raw : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1_raw : (1 : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.one_le_cast.mpr (Nat.succ_le_of_lt Fintype.card_pos)
  set n : ℝ := (Fintype.card V : ℝ)
  have hΓpos : 0 < Γ := sub_pos.mpr hA1
  have hΓle1 : Γ ≤ 1 := by linarith [matrixNormOne_nonneg hA.1]
  set r : ℝ := 1 - Γ / n
  have hr0 : 0 ≤ r := by
    have : Γ / n ≤ 1 := (div_le_one hn_pos_raw).mpr (hΓle1.trans hn_ge1_raw)
    linarith
  have hr1 : r < 1 := by
    have : 0 < Γ / n := div_pos hΓpos hn_pos_raw
    linarith
  have hrev : K.IsReversible P := isReversible_glauberChain hκ
  have hstat : K.IsStationary P := hrev.isStationary
  have hlip : ∀ t : ℕ, ∀ x y : ∀ u, Λ u,
      |pmfExpect ((K ^ t) x) g - pmfExpect ((K ^ t) y) g| ≤ r ^ t * (hammingDist x y : ℝ) := by
    intro t x y
    simpa [pmfExpect_eq_sum, r, Γ, n, one_mul] using lipschitz_sum_pow (P := K)
      isPathMetric_hammingDist hr0 (fun a b hab => exists_coupling_glauberChain hκ hA hab)
      zero_le_one
      (fun a b => by simpa using abs_sub_le_hammingDist_of_starSelfBounding hg a b) t x y
  have hstat_exp : ∀ t : ℕ, ∑ y, (P y).toReal * pmfExpect ((K ^ t) y) g = μ := by
    intro t
    have hpt : P.bind (K ^ t) = P := hstat.bind_pow t
    calc ∑ y, (P y).toReal * pmfExpect ((K ^ t) y) g
        = ∑ y, (P y).toReal * ∑ z, (((K ^ t) y) z).toReal * g z := by simp only [pmfExpect_eq_sum]
      _ = ∑ z, (P.bind (K ^ t) z).toReal * g z := (sum_bind_mul P (K ^ t) g).symm
      _ = μ := by rw [hpt, ← pmfExpect_eq_sum]
  have hbound_t : ∀ (x : ∀ u, Λ u) (t : ℕ), |pmfExpect ((K ^ t) x) g - μ| ≤ n * r ^ t := by
    intro x t
    have hdiff : pmfExpect ((K ^ t) x) g - μ =
        ∑ y, (P y).toReal * (pmfExpect ((K ^ t) x) g - pmfExpect ((K ^ t) y) g) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
        hstat_exp t]
    rw [hdiff]
    calc |∑ y, (P y).toReal * (pmfExpect ((K ^ t) x) g - pmfExpect ((K ^ t) y) g)|
        ≤ ∑ y, |(P y).toReal * (pmfExpect ((K ^ t) x) g - pmfExpect ((K ^ t) y) g)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, (P y).toReal * (r ^ t * n) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine (hlip t x y).trans ?_
          have hhd_nat : hammingDist x y ≤ Fintype.card V :=
            (Finset.card_filter_le (s := (Finset.univ : Finset V)) _).trans_eq Finset.card_univ
          have hhd : (hammingDist x y : ℝ) ≤ n := Nat.cast_le.mpr hhd_nat
          exact mul_le_mul_of_nonneg_left hhd (pow_nonneg hr0 t)
      _ = n * r ^ t := by rw [← Finset.sum_mul, sum_toReal, one_mul, mul_comm]
  have hsumm : ∀ x : ∀ u, Λ u, Summable fun t : ℕ => pmfExpect ((K ^ t) x) g - μ := by
    intro x
    exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left n)
      (fun t => by simpa [Real.norm_eq_abs] using hbound_t x t)
  let F : (∀ u, Λ u) → ℝ := fun x => ∑' t : ℕ, (pmfExpect ((K ^ t) x) g - μ)
  have hKF : ∀ x : ∀ u, Λ u, F x - pmfExpect (K x) F = g x - μ := by
    intro x
    have hstep : ∀ t : ℕ, pmfExpect (K x) (fun y => pmfExpect ((K ^ t) y) g - μ) =
        pmfExpect ((K ^ (t + 1)) x) g - μ := by
      intro t
      simp only [pmfExpect_eq_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal,
        one_mul]
      rw [← sum_bind_mul, ← pow_succ_apply']
    have hcomm : pmfExpect (K x) F = ∑' t : ℕ, (pmfExpect ((K ^ (t + 1)) x) g - μ) := by
      rw [pmfExpect_eq_sum]
      simp only [F]
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun y _ => (hsumm y).mul_left _)]
      exact tsum_congr fun t => by simpa only [pmfExpect_eq_sum] using hstep t
    rw [hcomm]
    have hsplit := (hsumm x).tsum_eq_zero_add
    have h0 : pmfExpect ((K ^ 0) x) g = g x := by
      simp only [pow_zero, MarkovChain.one_apply, pmfExpect_eq_sum]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [PMF.pure_apply_of_ne _ _ hy]
      · simp
    dsimp only [F]
    linarith [hsplit, h0]
  have hF_lip : ∀ x y : ∀ u, Λ u, hammingDist x y ≤ 1 → |F x - F y| ≤ n / Γ := by
    intro x y hhd
    have hhdR : (hammingDist x y : ℝ) ≤ 1 := by simpa using (Nat.cast_le (α := ℝ)).mpr hhd
    have hdiff : F x - F y =
        ∑' t : ℕ, (pmfExpect ((K ^ t) x) g - pmfExpect ((K ^ t) y) g) := by
      rw [← (hsumm x).tsum_sub (hsumm y)]
      exact tsum_congr fun _ => by ring
    rw [hdiff]
    have hsumm_r : Summable fun t : ℕ => r ^ t := summable_geometric_of_lt_one hr0 hr1
    have hpt : ∀ t : ℕ, ‖pmfExpect ((K ^ t) x) g - pmfExpect ((K ^ t) y) g‖ ≤ r ^ t := fun t => by
      simpa [Real.norm_eq_abs] using (hlip t x y).trans
        (mul_le_of_le_one_right (pow_nonneg hr0 t) hhdR)
    have hsumm_n : Summable fun t : ℕ => ‖pmfExpect ((K ^ t) x) g - pmfExpect ((K ^ t) y) g‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsumm_r
    have hnorm : ‖∑' t : ℕ, (pmfExpect ((K ^ t) x) g - pmfExpect ((K ^ t) y) g)‖ ≤
        ∑' t : ℕ, r ^ t :=
      (norm_tsum_le_tsum_norm hsumm_n).trans (hsumm_n.tsum_le_tsum hpt hsumm_r)
    rw [tsum_geometric_of_lt_one hr0 hr1] at hnorm
    have hr_inv : (1 - r)⁻¹ = n / Γ := by
      dsimp only [r]
      rw [sub_sub_cancel, inv_div]
    rwa [Real.norm_eq_abs, hr_inv] at hnorm
  have hrevR : ∀ x y, (P x).toReal * (K x y).toReal = (P y).toReal * (K y x).toReal := by
    intro x y
    have h := congrArg ENNReal.toReal (hrev x y)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  have hid : pmfExpect P (fun x => (g x - μ) * Real.exp (lam * g x)) =
      (1 / 2 : ℝ) * ∑ x, ∑ y, (P x).toReal * (K x y).toReal *
        (F x - F y) * (Real.exp (lam * g x) - Real.exp (lam * g y)) := by
    have h1 : pmfExpect P (fun x => (g x - μ) * Real.exp (lam * g x)) =
        ∑ x, ∑ y, (P x).toReal * (K x y).toReal * (F x - F y) * Real.exp (lam * g x) := by
      rw [pmfExpect_eq_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hKF x]
      have hFx : F x - pmfExpect (K x) F = ∑ y, (K x y).toReal * (F x - F y) := by
        simp only [pmfExpect_eq_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal,
          one_mul]
      rw [hFx, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h2 : ∑ x, ∑ y, (P x).toReal * (K x y).toReal * (F x - F y) * Real.exp (lam * g x) =
        -(∑ x, ∑ y, (P x).toReal * (K x y).toReal * (F x - F y) * Real.exp (lam * g y)) := by
      rw [← Finset.sum_neg_distrib]
      conv_rhs => arg 2; ext x; rw [← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hrevR y x]; ring
    have hsum : ∑ x, ∑ y, (P x).toReal * (K x y).toReal *
        (F x - F y) * (Real.exp (lam * g x) - Real.exp (lam * g y)) =
        (∑ x, ∑ y, (P x).toReal * (K x y).toReal * (F x - F y) * Real.exp (lam * g x)) -
        (∑ x, ∑ y, (P x).toReal * (K x y).toReal * (F x - F y) * Real.exp (lam * g y)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    linarith
  have hK_hd : ∀ x y, K x y ≠ 0 → hammingDist x y ≤ 1 := by
    intro x y hne
    have hsupp : y ∈ (K x).support := hne
    change y ∈ ((PMF.uniformOfFintype V).bind fun v => (glauberCoord κ v) x).support at hsupp
    rw [PMF.mem_support_bind_iff] at hsupp
    obtain ⟨v, _, hv⟩ := hsupp
    rw [PMF.mem_support_iff, glauberCoord_apply] at hv
    by_cases hupd : Function.update x v (y v) = y
    · rw [hammingDist, Finset.card_le_one_iff]
      intro a b ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have ha' : a = v := by
        by_contra hne
        rw [← hupd, Function.update_of_ne hne] at ha; exact ha rfl
      have hb' : b = v := by
        by_contra hne
        rw [← hupd, Function.update_of_ne hne] at hb; exact hb rfl
      rw [ha', hb']
    · simp [hupd] at hv
  have habs_le : |pmfExpect P (fun x => (g x - μ) * Real.exp (lam * g x))| ≤
      (1 / 2 : ℝ) * (n / Γ) *
        ∑ x, ∑ y, (P x).toReal * (K x y).toReal *
          |Real.exp (lam * g x) - Real.exp (lam * g y)| := by
    rw [hid, abs_mul, abs_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * |∑ x, ∑ y, (P x).toReal * (K x y).toReal *
            (F x - F y) * (Real.exp (lam * g x) - Real.exp (lam * g y))|
        ≤ (1 / 2 : ℝ) * ∑ x, ∑ y, |(P x).toReal * (K x y).toReal *
            (F x - F y) * (Real.exp (lam * g x) - Real.exp (lam * g y))| := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (1 / 2 : ℝ) * ∑ x, ∑ y, (n / Γ) *
            ((P x).toReal * (K x y).toReal * |Real.exp (lam * g x) - Real.exp (lam * g y)|) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum fun y _ => ?_) (by norm_num)
          by_cases hK0 : K x y = 0
          · simp [hK0]
          · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
              abs_of_nonneg ENNReal.toReal_nonneg]
            have hfl := hF_lip x y (hK_hd x y hK0)
            have hnn : 0 ≤ (P x).toReal * (K x y).toReal *
                |Real.exp (lam * g x) - Real.exp (lam * g y)| := by positivity
            calc (P x).toReal * (K x y).toReal * |F x - F y| *
                  |Real.exp (lam * g x) - Real.exp (lam * g y)|
                = |F x - F y| * ((P x).toReal * (K x y).toReal *
                    |Real.exp (lam * g x) - Real.exp (lam * g y)|) := by ring
              _ ≤ (n / Γ) * ((P x).toReal * (K x y).toReal *
                    |Real.exp (lam * g x) - Real.exp (lam * g y)|) :=
                  mul_le_mul_of_nonneg_right hfl hnn
      _ = (1 / 2 : ℝ) * (n / Γ) *
            ∑ x, ∑ y, (P x).toReal * (K x y).toReal *
              |Real.exp (lam * g x) - Real.exp (lam * g y)| := by
          simp only [← Finset.mul_sum]; ring
  have hK_expand : ∀ x y, (K x y).toReal = n⁻¹ * ∑ v : V, ((glauberCoord κ v) x y).toReal := by
    intro x y
    change (((PMF.uniformOfFintype V).bind fun v => (glauberCoord κ v) x) y).toReal = _
    rw [bind_apply_toReal]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, n]
  have hsym_v : ∀ v : V,
      ∑ x, ∑ y, (P x).toReal * ((glauberCoord κ v) x y).toReal *
          |Real.exp (lam * g x) - Real.exp (lam * g y)| =
        2 * ∑ x, ∑ y, if g y < g x then
          (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0 := by
    intro v
    have hrev_v : ∀ x y, (P x).toReal * ((glauberCoord κ v) x y).toReal =
        (P y).toReal * ((glauberCoord κ v) y x).toReal := by
      intro x y
      have h := congrArg ENNReal.toReal (isReversible_glauberCoord hκ v x y)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    have hsplit : ∀ x y, (P x).toReal * ((glauberCoord κ v) x y).toReal *
        |Real.exp (lam * g x) - Real.exp (lam * g y)| =
        (if g y < g x then (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0) +
        (if g x < g y then (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0) := by
      intro x y
      rcases lt_trichotomy (g y) (g x) with hlt | heq | hgt
      · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt), add_zero]
      · rw [heq, ite_eq_right (lt_irrefl _), add_zero, sub_self, abs_zero, mul_zero]
      · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, zero_add]
    have hadd : ∑ x, ∑ y, (P x).toReal * ((glauberCoord κ v) x y).toReal *
        |Real.exp (lam * g x) - Real.exp (lam * g y)| =
        (∑ x, ∑ y, if g y < g x then (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0) +
        (∑ x, ∑ y, if g x < g y then (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => hsplit x y
    have hswap : ∑ x, ∑ y, (if g x < g y then
          (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0) =
        ∑ x, ∑ y, (if g y < g x then
          (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hrev_v y x, abs_sub_comm]
    rw [hadd, hswap, two_mul]
  refine habs_le.trans_eq ?_
  calc (1 / 2 : ℝ) * (n / Γ) *
        ∑ x, ∑ y, (P x).toReal * (K x y).toReal *
          |Real.exp (lam * g x) - Real.exp (lam * g y)|
      = (1 / 2 : ℝ) * (n / Γ) * n⁻¹ *
          ∑ v : V, ∑ x, ∑ y, (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| := by
        have hrew : ∑ x, ∑ y, (P x).toReal * (K x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| =
            n⁻¹ * ∑ v : V, ∑ x, ∑ y, (P x).toReal * ((glauberCoord κ v) x y).toReal *
              |Real.exp (lam * g x) - Real.exp (lam * g y)| := by
          have h1 : ∀ x y, (P x).toReal * (K x y).toReal *
              |Real.exp (lam * g x) - Real.exp (lam * g y)| =
              n⁻¹ * ∑ v : V, (P x).toReal * ((glauberCoord κ v) x y).toReal *
                |Real.exp (lam * g x) - Real.exp (lam * g y)| := by
            intro x y
            rw [hK_expand x y, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hrew]; ring
    _ = Γ⁻¹ * ∑ v : V, ∑ x, ∑ y, if g y < g x then
          (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0 := by
        simp_rw [hsym_v, ← Finset.mul_sum]
        have hn_ne : n ≠ 0 := hn_pos_raw.ne'
        have hΓne : Γ ≠ 0 := hΓpos.ne'
        rw [← mul_assoc]
        congr 1
        field_simp

/-- Shared self-bounding summation step for both tails of Fact 2.2. -/
private theorem sum_glauber_self_bounding_le {V : Type*} [Fintype V] [DecidableEq V]
    {Λ : V → Type*} [∀ v, Fintype (Λ v)] {P : PMF (∀ u, Λ u)}
    {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} {g : (∀ u, Λ u) → ℝ} {a : V → (∀ u, Λ u) → ℝ}
    (ha0 : ∀ v x, 0 ≤ a v x) (hsum_a : ∀ x, ∑ v : V, a v x ≤ g x)
    {lam c : ℝ} (hc : 0 ≤ c)
    (hjump : ∀ v x y, g y < g x → (glauberCoord κ v) x y ≠ 0 →
      |Real.exp (lam * g x) - Real.exp (lam * g y)| ≤ c * a v x * Real.exp (lam * g x)) :
    ∑ v : V, ∑ x, ∑ y,
      (if g y < g x then (P x).toReal * ((glauberCoord κ v) x y).toReal *
        |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0) ≤
      c * pmfExpect P (fun x => g x * Real.exp (lam * g x)) := by
  calc ∑ v : V, ∑ x, ∑ y,
          (if g y < g x then (P x).toReal * ((glauberCoord κ v) x y).toReal *
            |Real.exp (lam * g x) - Real.exp (lam * g y)| else 0)
      ≤ ∑ v : V, ∑ x, ∑ y,
          (P x).toReal * ((glauberCoord κ v) x y).toReal * (c * a v x * Real.exp (lam * g x)) := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun y _ => ?_
        by_cases hlt : g y < g x
        · rw [ite_eq_left hlt]
          by_cases hkv : (glauberCoord κ v) x y = 0
          · simp [hkv]
          · exact mul_le_mul_of_nonneg_left (hjump v x y hlt hkv)
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        · rw [ite_eq_right hlt]
          have := ha0 v x
          positivity
    _ = c * ∑ x, (P x).toReal * (∑ v : V, a v x) * Real.exp (lam * g x) := by
        have hinner : ∀ v x, ∑ y, (P x).toReal * ((glauberCoord κ v) x y).toReal *
            (c * a v x * Real.exp (lam * g x)) =
            (P x).toReal * a v x * (c * Real.exp (lam * g x)) := by
          intro v x
          have h1 : ∀ y, (P x).toReal * ((glauberCoord κ v) x y).toReal *
              (c * a v x * Real.exp (lam * g x)) =
              ((glauberCoord κ v) x y).toReal *
                ((P x).toReal * a v x * (c * Real.exp (lam * g x))) := fun y => by ring
          simp_rw [h1, ← Finset.sum_mul, sum_toReal, one_mul]
        simp_rw [hinner]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * pmfExpect P (fun x => g x * Real.exp (lam * g x)) := by
        rw [pmfExpect_eq_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hc
        have hnn : 0 ≤ (P x).toReal * Real.exp (lam * g x) := by positivity
        calc (P x).toReal * (∑ v : V, a v x) * Real.exp (lam * g x)
            = (∑ v : V, a v x) * ((P x).toReal * Real.exp (lam * g x)) := by ring
          _ ≤ g x * ((P x).toReal * Real.exp (lam * g x)) :=
              mul_le_mul_of_nonneg_right (hsum_a x) hnn
          _ = (P x).toReal * (g x * Real.exp (lam * g x)) := by ring

/-- When `glauberCoord κ v x y ≠ 0`, `x` and `y` differ at most at `v`, so `g x - g y ≤ a v x`. -/
private theorem sub_le_coeff_of_glauberCoord_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {Λ : V → Type*} [∀ v, DecidableEq (Λ v)]
    {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} {g : (∀ u, Λ u) → ℝ} {a : V → (∀ u, Λ u) → ℝ}
    (ha0 : ∀ v x, 0 ≤ a v x)
    (hdiff : ∀ x y, g x - g y ≤ ∑ w ∈ Finset.univ.filter (fun w => x w ≠ y w), a w x)
    {v : V} {x y : ∀ u, Λ u} (hkv : (glauberCoord κ v) x y ≠ 0) :
    g x - g y ≤ a v x := by
  classical
  have hupd : Function.update x v (y v) = y := by
    rw [glauberCoord_apply] at hkv
    by_contra hne; exact hkv (ite_eq_right hne)
  refine (hdiff x y).trans ?_
  have hsub : (Finset.univ.filter fun w => x w ≠ y w) ⊆ {v} := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hw ⊢
    by_contra hne
    rw [← hupd, Function.update_of_ne hne] at hw
    exact hw rfl
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => ha0 w x)).trans (by simp)

/-! ### Fact 2.2: Paulin's Self-Bounding Concentration Under Dobrushin Dependence -/

/-- **Fact 2.2, upper tail (`cor:paulin-self-bounding`, Eq. `eq:paulin-upper`; Paulin 2014,
Corollary 3.2)**: For a Dobrushin interdependence matrix `A` with `‖A‖_1 < 1` and a nonnegative
`(1, 0)`-`*`-self-bounding function `g`, putting `Γ = 1 - ‖A‖_1`, every `t ≥ 0` satisfies
`P[g(X) ≥ E[g(X)] + t] ≤ exp(-Γ t² / (2 (E[g(X)] + t)))`. -/
theorem paulin_self_bounding_upper {V : Type*} [Fintype V] [DecidableEq V]
    {Λ : V → Type*} [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    {P : PMF (∀ u, Λ u)} {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} (hκ : IsConditionalKernel P κ)
    {A : V → V → ℝ} (hA : IsDobrushinMatrix κ A) (hA1 : matrixNormOne A < 1)
    {g : (∀ u, Λ u) → ℝ} (hg : IsStarSelfBounding g) {t : ℝ} (ht : 0 ≤ t) :
    (P.toOuterMeasure {x | pmfExpect P g + t ≤ g x}).toReal ≤
      Real.exp (-((1 - matrixNormOne A) * t ^ 2 / (2 * (pmfExpect P g + t)))) := by
  set Γ : ℝ := 1 - matrixNormOne A
  set μ : ℝ := pmfExpect P g
  have hΓpos : 0 < Γ := sub_pos.mpr hA1
  have hμ0 : 0 ≤ μ := pmfExpect_nonneg P hg.1
  by_cases hV : IsEmpty V
  · have hsub : Subsingleton (∀ u, Λ u) := inferInstance
    obtain ⟨x₀, _⟩ := P.support_nonempty
    have hconst : ∀ x : ∀ u, Λ u, g x = g x₀ := fun x => congrArg g (Subsingleton.elim x x₀)
    have hμeq : μ = g x₀ := by
      have : g = fun _ => g x₀ := funext hconst
      rw [show μ = pmfExpect P g from rfl, this, pmfExpect_const]
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, neg_zero, Real.exp_zero]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one P _)
    · have hemp : {x : ∀ u, Λ u | μ + t ≤ g x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hconst x, hμeq]
        linarith
      rw [hemp]; simp [(Real.exp_pos _).le]
  · rw [not_isEmpty_iff] at hV
    rcases eq_or_lt_of_le hμ0 with hμzero | hμpos
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, neg_zero, Real.exp_zero]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one P _)
      · have hzero_supp : ∀ x ∈ P.support, g x = 0 := by
          intro x hx
          by_contra hne
          have hpos : 0 < g x := lt_of_le_of_ne (hg.1 x) (Ne.symm hne)
          have hpx : 0 < (P x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top P x)
          have hle : (P x).toReal * g x ≤ μ := by
            rw [show μ = ∑ y, (P y).toReal * g y from pmfExpect_eq_sum P g]
            exact Finset.single_le_sum (f := fun y => (P y).toReal * g y)
              (fun y _ => mul_nonneg ENNReal.toReal_nonneg (hg.1 y)) (Finset.mem_univ x)
          linarith [mul_pos hpx hpos]
        have hprob0 : (P.toOuterMeasure {x | μ + t ≤ g x}).toReal = 0 := by
          rw [toOuterMeasure_apply_toReal]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : x ∈ P.support
          · rw [ite_eq_right (by simp [hzero_supp x hx, ← hμzero]; linarith)]
          · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
        rw [hprob0]; exact (Real.exp_pos _).le
    · have hstein_all := stein_exp_tilt_bound hκ hA hA1 hg
      obtain ⟨_, a, ha01, hdiff, hsum_a⟩ := hg
      let m : ℝ → ℝ := fun s => pmfExpect P (fun x => Real.exp (s * g x))
      let m' : ℝ → ℝ := fun s => pmfExpect P (fun x => g x * Real.exp (s * g x))
      have hm_pos : ∀ s, 0 < m s := by
        intro s
        obtain ⟨x₀, hx₀⟩ := P.support_nonempty
        have hpx : 0 < (P x₀).toReal := ENNReal.toReal_pos hx₀ (PMF.apply_ne_top P x₀)
        rw [show m s = ∑ x, (P x).toReal * Real.exp (s * g x) from pmfExpect_eq_sum P _]
        exact lt_of_lt_of_le (mul_pos hpx (Real.exp_pos _))
          (Finset.single_le_sum (f := fun x => (P x).toReal * Real.exp (s * g x))
            (fun x _ => by positivity) (Finset.mem_univ x₀))
      have hm_deriv : ∀ s, HasDerivAt m (m' s) s := by
        intro s
        have hm_eq : m = fun t => ∑ x, (P x).toReal * Real.exp (t * g x) :=
          funext fun t => pmfExpect_eq_sum P _
        rw [hm_eq, show m' s = ∑ x, (P x).toReal * (g x * Real.exp (s * g x)) from
          pmfExpect_eq_sum P _]
        exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (∀ u, Λ u)))
          (A := fun x t => (P x).toReal * Real.exp (t * g x))
          (A' := fun x => (P x).toReal * (g x * Real.exp (s * g x)))
          fun x _ => by
            have hd : HasDerivAt (fun t : ℝ => Real.exp (t * g x))
                (Real.exp (s * g x) * g x) s := by
              simpa [one_mul] using ((hasDerivAt_id s).mul_const (g x)).exp
            simpa [mul_comm, mul_left_comm, mul_assoc] using hd.const_mul (P x).toReal
      have hode : ∀ s, 0 ≤ s → s < Γ → m' s / m s ≤ μ / (1 - s / Γ) := by
        intro s hs0 hsΓ
        have h1 : m' s - μ * m s ≤ (s / Γ) * m' s := by
          have hstein := (le_abs_self _).trans (hstein_all s)
          have hrew : pmfExpect P (fun x => (g x - μ) * Real.exp (s * g x)) = m' s - μ * m s := by
            simp only [m', m, pmfExpect_eq_sum, sub_mul, mul_sub, Finset.sum_sub_distrib,
              Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun x _ => by ring
          rw [hrew] at hstein
          refine hstein.trans ?_
          rw [div_eq_mul_inv, mul_comm s Γ⁻¹, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΓpos.le)
          refine sum_glauber_self_bounding_le (fun v x => (ha01 v x).1) hsum_a hs0 ?_
          intro v x y hlt hkv
          have hgx_gy := sub_le_coeff_of_glauberCoord_ne_zero (fun w z => (ha01 w z).1) hdiff hkv
          have hge : Real.exp (s * g y) ≤ Real.exp (s * g x) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hs0)
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          have hfac : Real.exp (s * g x) - Real.exp (s * g y) =
              Real.exp (s * g x) * (1 - Real.exp (-(s * (g x - g y)))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [hfac]
          have hineq : 1 - Real.exp (-(s * (g x - g y))) ≤ s * a v x := by
            have h1' : 1 - Real.exp (-(s * (g x - g y))) ≤ s * (g x - g y) := by
              linarith [Real.add_one_le_exp (-(s * (g x - g y)))]
            exact h1'.trans (mul_le_mul_of_nonneg_left hgx_gy hs0)
          calc Real.exp (s * g x) * (1 - Real.exp (-(s * (g x - g y))))
              ≤ Real.exp (s * g x) * (s * a v x) :=
                mul_le_mul_of_nonneg_left hineq (Real.exp_pos _).le
            _ = s * a v x * Real.exp (s * g x) := by ring
        have hden : 0 < 1 - s / Γ := by rw [sub_pos, div_lt_one hΓpos]; exact hsΓ
        rw [div_le_div_iff₀ (hm_pos s) hden]
        have h2 : (1 - s / Γ) * m' s ≤ μ * m s := by linarith
        linarith
      let Φ : ℝ → ℝ := fun s => Real.log (m s) + Γ * μ * Real.log (1 - s / Γ)
      have hΦ_deriv : ∀ s ∈ Set.Ioo 0 Γ,
          HasDerivAt Φ (m' s / m s - μ / (1 - s / Γ)) s := by
        intro s hs
        have hden : 1 - s / Γ ≠ 0 := by
          have : s / Γ < 1 := (div_lt_one hΓpos).mpr hs.2; linarith
        have hd1 : HasDerivAt (fun u => Real.log (m u)) (m' s / m s) s :=
          (hm_deriv s).log (hm_pos s).ne'
        have hd2 : HasDerivAt (fun u => 1 - u / Γ) (-Γ⁻¹) s := by
          have h := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).div_const Γ)
          simpa [one_div] using h
        have hd3 : HasDerivAt (fun u => Γ * μ * Real.log (1 - u / Γ))
            (Γ * μ * (-Γ⁻¹ / (1 - s / Γ))) s := (hd2.log hden).const_mul (Γ * μ)
        have hsum : HasDerivAt Φ (m' s / m s + Γ * μ * (-Γ⁻¹ / (1 - s / Γ))) s :=
          hd1.fun_add hd3
        have hval : m' s / m s + Γ * μ * (-Γ⁻¹ / (1 - s / Γ)) = m' s / m s - μ / (1 - s / Γ) := by
          have hΓne : Γ ≠ 0 := hΓpos.ne'; field_simp; ring
        rwa [hval] at hsum
      have hΦ_cont : ContinuousOn Φ (Set.Ico 0 Γ) := by
        have h1 : ContinuousOn (fun s => Real.log (m s)) (Set.Ico 0 Γ) :=
          (continuous_iff_continuousAt.mpr fun s => (hm_deriv s).continuousAt).continuousOn.log
            (fun s _ => (hm_pos s).ne')
        have hlin : ContinuousOn (fun s : ℝ => 1 - s / Γ) (Set.Ico 0 Γ) :=
          continuousOn_const.fun_sub (continuousOn_id.div_const Γ)
        have h2 : ContinuousOn (fun s => Γ * μ * Real.log (1 - s / Γ)) (Set.Ico 0 Γ) :=
          continuousOn_const.fun_mul (hlin.log fun s hs => by
            have : s / Γ < 1 := (div_lt_one hΓpos).mpr hs.2; linarith)
        exact h1.fun_add h2
      have hΦ_anti : AntitoneOn Φ (Set.Ico 0 Γ) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ico 0 Γ) hΦ_cont
        · rw [interior_Ico]
          exact fun s hs => (hΦ_deriv s hs).differentiableAt.differentiableWithinAt
        · rw [interior_Ico]
          intro s hs
          rw [(hΦ_deriv s hs).deriv]
          linarith [hode s hs.1.le hs.2]
      have hΦ0 : Φ 0 = 0 := by
        have hm0 : m 0 = 1 := by simp [m, pmfExpect_const]
        simp [Φ, hm0]
      set lam : ℝ := Γ * t / (μ + t)
      have hlam0 : 0 ≤ lam := by positivity
      have hlamΓ : lam < Γ := by
        dsimp only [lam]; rw [div_lt_iff₀ (by linarith)]; nlinarith
      have hΦ_le : Φ lam ≤ 0 := by
        rw [← hΦ0]; exact hΦ_anti ⟨le_rfl, hΓpos⟩ ⟨hlam0, hlamΓ⟩ hlam0
      have hcgf : Real.log (m lam) - lam * μ ≤ lam ^ 2 * μ / (2 * (Γ - lam)) := by
        have hu : -Real.log (1 - lam / Γ) - lam / Γ ≤ (lam / Γ) ^ 2 / (2 * (1 - lam / Γ)) :=
          neg_log_one_sub_sub_le (by positivity) ((div_lt_one hΓpos).mpr hlamΓ)
        have h1 : Real.log (m lam) ≤ -Γ * μ * Real.log (1 - lam / Γ) := by
          dsimp only [Φ] at hΦ_le; linarith
        have h2 : Real.log (m lam) - lam * μ ≤ Γ * μ * (-Real.log (1 - lam / Γ) - lam / Γ) := by
          have hΓne : Γ ≠ 0 := hΓpos.ne'
          have : Γ * μ * (-Real.log (1 - lam / Γ) - lam / Γ) =
              -Γ * μ * Real.log (1 - lam / Γ) - lam * μ := by field_simp
          linarith
        calc Real.log (m lam) - lam * μ
            ≤ Γ * μ * (-Real.log (1 - lam / Γ) - lam / Γ) := h2
          _ ≤ Γ * μ * ((lam / Γ) ^ 2 / (2 * (1 - lam / Γ))) :=
              mul_le_mul_of_nonneg_left hu (by positivity)
          _ = lam ^ 2 * μ / (2 * (Γ - lam)) := by
              have hΓne : Γ ≠ 0 := hΓpos.ne'
              have hGlam : Γ - lam ≠ 0 := by linarith
              field_simp
      have hmarkov : (P.toOuterMeasure {x | μ + t ≤ g x}).toReal ≤
          Real.exp (Real.log (m lam) - lam * (μ + t)) := by
        have hsub : {x | μ + t ≤ g x} ⊆ {x | Real.exp (lam * (μ + t)) ≤ Real.exp (lam * g x)} :=
          fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam0)
        calc (P.toOuterMeasure {x | μ + t ≤ g x}).toReal
            ≤ (P.toOuterMeasure {x | Real.exp (lam * (μ + t)) ≤ Real.exp (lam * g x)}).toReal :=
              ENNReal.toReal_mono (toOuterMeasure_ne_top P _) (P.toOuterMeasure.mono hsub)
          _ ≤ m lam / Real.exp (lam * (μ + t)) :=
              pmf_markov P (fun _ => (Real.exp_pos _).le) (Real.exp_pos _)
          _ = Real.exp (Real.log (m lam) - lam * (μ + t)) := by
              rw [Real.exp_sub, Real.exp_log (hm_pos lam)]
      refine hmarkov.trans (Real.exp_le_exp.mpr ?_)
      have hGlam_eq : Γ - lam = Γ * μ / (μ + t) := by
        dsimp only [lam]
        have hμt : μ + t ≠ 0 := by linarith
        field_simp
        ring
      have hcalc : lam ^ 2 * μ / (2 * (Γ - lam)) - lam * t = -(Γ * t ^ 2 / (2 * (μ + t))) := by
        rw [hGlam_eq]; dsimp only [lam]
        have hμt : μ + t ≠ 0 := by linarith
        have hΓne : Γ ≠ 0 := hΓpos.ne'
        have hμne : μ ≠ 0 := hμpos.ne'
        field_simp
        ring
      linarith

/-- **Fact 2.2, lower tail (`cor:paulin-self-bounding`, Eq. `eq:paulin-lower`; Paulin 2014,
Corollary 3.2)**: For a Dobrushin interdependence matrix `A` with `‖A‖_1 < 1` and a nonnegative
`(1, 0)`-`*`-self-bounding function `g`, putting `Γ = 1 - ‖A‖_1`, every `t ≥ 0` satisfies
`P[g(X) ≤ E[g(X)] - t] ≤ exp(-Γ t² / (8 E[g(X)]))`. -/
theorem paulin_self_bounding_lower {V : Type*} [Fintype V] [DecidableEq V]
    {Λ : V → Type*} [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    {P : PMF (∀ u, Λ u)} {κ : ∀ v, (∀ u, Λ u) → PMF (Λ v)} (hκ : IsConditionalKernel P κ)
    {A : V → V → ℝ} (hA : IsDobrushinMatrix κ A) (hA1 : matrixNormOne A < 1)
    {g : (∀ u, Λ u) → ℝ} (hg : IsStarSelfBounding g) {t : ℝ} (ht : 0 ≤ t) :
    (P.toOuterMeasure {x | g x ≤ pmfExpect P g - t}).toReal ≤
      Real.exp (-((1 - matrixNormOne A) * t ^ 2 / (8 * pmfExpect P g))) := by
  set Γ : ℝ := 1 - matrixNormOne A
  set μ : ℝ := pmfExpect P g
  have hΓpos : 0 < Γ := sub_pos.mpr hA1
  have hΓle1 : Γ ≤ 1 := by linarith [matrixNormOne_nonneg hA.1]
  have hμ0 : 0 ≤ μ := pmfExpect_nonneg P hg.1
  by_cases hgt : μ < t
  · have hemp : {x : ∀ u, Λ u | g x ≤ μ - t} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [hg.1 x]
    rw [hemp]; simp [(Real.exp_pos _).le]
  push Not at hgt
  rcases eq_or_lt_of_le hμ0 with hμzero | hμpos
  · have ht0 : t = 0 := le_antisymm (by linarith) ht
    subst ht0
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, neg_zero, Real.exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one P _)
  by_cases hV : IsEmpty V
  · have hsub : Subsingleton (∀ u, Λ u) := inferInstance
    obtain ⟨x₀, _⟩ := P.support_nonempty
    have hconst : ∀ x : ∀ u, Λ u, g x = g x₀ := fun x => congrArg g (Subsingleton.elim x x₀)
    have hμeq : μ = g x₀ := by
      have : g = fun _ => g x₀ := funext hconst
      rw [show μ = pmfExpect P g from rfl, this, pmfExpect_const]
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, neg_zero, Real.exp_zero]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one P _)
    · have hemp : {x : ∀ u, Λ u | g x ≤ μ - t} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hconst x, hμeq]
        linarith
      rw [hemp]; simp [(Real.exp_pos _).le]
  · rw [not_isEmpty_iff] at hV
    have hstein_all := stein_exp_tilt_bound hκ hA hA1 hg
    obtain ⟨_, a, ha01, hdiff, hsum_a⟩ := hg
    let m : ℝ → ℝ := fun s => pmfExpect P (fun x => Real.exp (-s * g x))
    let mg : ℝ → ℝ := fun s => pmfExpect P (fun x => g x * Real.exp (-s * g x))
    have hm_pos : ∀ s, 0 < m s := by
      intro s
      obtain ⟨x₀, hx₀⟩ := P.support_nonempty
      have hpx : 0 < (P x₀).toReal := ENNReal.toReal_pos hx₀ (PMF.apply_ne_top P x₀)
      rw [show m s = ∑ x, (P x).toReal * Real.exp (-s * g x) from pmfExpect_eq_sum P _]
      exact lt_of_lt_of_le (mul_pos hpx (Real.exp_pos _))
        (Finset.single_le_sum (f := fun x => (P x).toReal * Real.exp (-s * g x))
          (fun x _ => by positivity) (Finset.mem_univ x₀))
    have hm_deriv : ∀ s, HasDerivAt m (-mg s) s := by
      intro s
      have hm_eq : m = fun t => ∑ x, (P x).toReal * Real.exp (-t * g x) :=
        funext fun t => pmfExpect_eq_sum P _
      rw [hm_eq, show mg s = ∑ x, (P x).toReal * (g x * Real.exp (-s * g x)) from
        pmfExpect_eq_sum P _, ← Finset.sum_neg_distrib]
      exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (∀ u, Λ u)))
        (A := fun x t => (P x).toReal * Real.exp (-t * g x))
        (A' := fun x => -((P x).toReal * (g x * Real.exp (-s * g x))))
        fun x _ => by
          have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * g x))
              (Real.exp (-s * g x) * (-g x)) s := by
            simpa [neg_mul, one_mul] using (((hasDerivAt_id s).fun_neg).mul_const (g x)).exp
          convert hd.const_mul (P x).toReal using 1; ring
    have hneg_corr : ∀ s, 0 ≤ s → mg s ≤ μ * m s := by
      intro s hs0
      have hsum_nonpos : ∑ x, ∑ y, (P x).toReal * (P y).toReal *
          (g x - g y) * (Real.exp (-s * g x) - Real.exp (-s * g y)) ≤ 0 := by
        refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
        have hprod : (g x - g y) * (Real.exp (-s * g x) - Real.exp (-s * g y)) ≤ 0 := by
          rcases le_total (g x) (g y) with hle | hle
          · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
              (by linarith [Real.exp_le_exp.mpr (show -s * g y ≤ -s * g x by nlinarith)])
          · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
              (by linarith [Real.exp_le_exp.mpr (show -s * g x ≤ -s * g y by nlinarith)])
        have hpp : 0 ≤ (P x).toReal * (P y).toReal := by positivity
        simpa [mul_assoc] using mul_nonpos_of_nonneg_of_nonpos hpp hprod
      have hexpand : ∑ x, ∑ y, (P x).toReal * (P y).toReal *
          (g x - g y) * (Real.exp (-s * g x) - Real.exp (-s * g y)) =
          2 * (mg s - μ * m s) := by
        have h1 : ∀ x y, (P x).toReal * (P y).toReal *
            (g x - g y) * (Real.exp (-s * g x) - Real.exp (-s * g y)) =
            ((P x).toReal * (g x * Real.exp (-s * g x))) * (P y).toReal +
            (P x).toReal * ((P y).toReal * (g y * Real.exp (-s * g y))) -
            ((P x).toReal * g x) * ((P y).toReal * Real.exp (-s * g y)) -
            ((P x).toReal * Real.exp (-s * g x)) * ((P y).toReal * g y) := fun x y => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, sum_toReal, one_mul, mul_one]
        simp only [mg, μ, m, pmfExpect_eq_sum]; ring
      linarith
    have hode : ∀ s, 0 ≤ s → μ - mg s / m s ≤ (Real.exp s - 1) / Γ * μ := by
      intro s hs0
      have hstein := (neg_le_abs _).trans (hstein_all (-s))
      have hrew : -pmfExpect P (fun x => (g x - μ) * Real.exp (-s * g x)) = μ * m s - mg s := by
        simp only [mg, m, pmfExpect_eq_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
        have : ∑ x, (P x).toReal * (μ * Real.exp (-s * g x)) =
            μ * ∑ x, (P x).toReal * Real.exp (-s * g x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        linarith
      rw [hrew] at hstein
      have hes0 : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs0]
      have hstep : μ * m s - mg s ≤ Γ⁻¹ * ((Real.exp s - 1) * mg s) := by
        refine hstein.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΓpos.le))
        refine sum_glauber_self_bounding_le (fun v x => (ha01 v x).1) hsum_a hes0 ?_
        intro v x y hlt hkv
        have hgx_gy := sub_le_coeff_of_glauberCoord_ne_zero (fun w z => (ha01 w z).1) hdiff hkv
        have hΔ0 : 0 ≤ g x - g y := by linarith
        have hΔ1 : g x - g y ≤ 1 := hgx_gy.trans (ha01 v x).2
        have hconv : Real.exp (s * (g x - g y)) - 1 ≤ (g x - g y) * (Real.exp s - 1) := by
          have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
            (by linarith : 0 ≤ 1 - (g x - g y)) hΔ0 (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
          rw [mul_comm (g x - g y) s] at h
          linarith
        have hle : Real.exp (-s * g x) ≤ Real.exp (-s * g y) :=
          Real.exp_le_exp.mpr (by nlinarith)
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have hfac : Real.exp (-s * g y) - Real.exp (-s * g x) =
            Real.exp (-s * g x) * (Real.exp (s * (g x - g y)) - 1) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [hfac]
        calc Real.exp (-s * g x) * (Real.exp (s * (g x - g y)) - 1)
            ≤ Real.exp (-s * g x) * (a v x * (Real.exp s - 1)) :=
              mul_le_mul_of_nonneg_left (hconv.trans (mul_le_mul_of_nonneg_right hgx_gy hes0))
                (Real.exp_pos _).le
          _ = (Real.exp s - 1) * a v x * Real.exp (-s * g x) := by ring
      have hdiv : μ - mg s / m s ≤ Γ⁻¹ * (Real.exp s - 1) * (mg s / m s) := by
        have hpos := hm_pos s
        rw [sub_div' hpos.ne', div_le_iff₀ hpos]
        calc μ * m s - mg s ≤ Γ⁻¹ * ((Real.exp s - 1) * mg s) := hstep
          _ = Γ⁻¹ * (Real.exp s - 1) * (mg s / m s) * m s := by field_simp
      have hmg_le : mg s / m s ≤ μ := (div_le_iff₀ (hm_pos s)).mpr (hneg_corr s hs0)
      calc μ - mg s / m s
          ≤ Γ⁻¹ * (Real.exp s - 1) * (mg s / m s) := hdiv
        _ ≤ Γ⁻¹ * (Real.exp s - 1) * μ :=
            mul_le_mul_of_nonneg_left hmg_le (mul_nonneg (inv_nonneg.mpr hΓpos.le) hes0)
        _ = (Real.exp s - 1) / Γ * μ := by ring
    let Ψ : ℝ → ℝ := fun s => Real.log (m s) + s * μ - (μ / Γ) * (Real.exp s - 1 - s)
    have hΨ_deriv : ∀ s, HasDerivAt Ψ (μ - mg s / m s - (Real.exp s - 1) / Γ * μ) s := by
      intro s
      have hd1 : HasDerivAt (fun u => Real.log (m u)) (-mg s / m s) s :=
        (hm_deriv s).log (hm_pos s).ne'
      have hd2 : HasDerivAt (fun u => u * μ) μ s := by
        simpa [one_mul] using (hasDerivAt_id s).mul_const μ
      have hd3a : HasDerivAt (fun u => Real.exp u - 1 - u) (Real.exp s - 1) s := by
        have ha : HasDerivAt (fun u => Real.exp u - 1) (Real.exp s) s := by
          simpa using (Real.hasDerivAt_exp s).fun_sub (hasDerivAt_const s (1 : ℝ))
        exact ha.fun_sub (hasDerivAt_id s)
      have hd3 : HasDerivAt (fun u => (μ / Γ) * (Real.exp u - 1 - u))
          ((μ / Γ) * (Real.exp s - 1)) s := hd3a.const_mul (μ / Γ)
      have hsum : HasDerivAt Ψ (-mg s / m s + μ - (μ / Γ) * (Real.exp s - 1)) s :=
        (hd1.fun_add hd2).fun_sub hd3
      have hval : -mg s / m s + μ - (μ / Γ) * (Real.exp s - 1) =
          μ - mg s / m s - (Real.exp s - 1) / Γ * μ := by ring
      rwa [hval] at hsum
    have hΨ_anti : AntitoneOn Ψ (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun s => (hΨ_deriv s).continuousAt).continuousOn
      · exact fun s _ => (hΨ_deriv s).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro s hs
        rw [(hΨ_deriv s).deriv]
        linarith [hode s hs.le]
    have hΨ0 : Ψ 0 = 0 := by
      have hm0 : m 0 = 1 := by simp [m, pmfExpect_const]
      simp [Ψ, hm0]
    set s : ℝ := Γ * t / (2 * μ)
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 / 2 := by
      dsimp only [s]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hΨ_le : Ψ s ≤ 0 := by
      rw [← hΨ0]; exact hΨ_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs0 hs0
    have hcgf : Real.log (m s) + s * μ ≤ (μ / Γ) * s ^ 2 := by
      have h1 : Real.log (m s) + s * μ ≤ (μ / Γ) * (Real.exp s - 1 - s) := by
        dsimp only [Ψ] at hΨ_le; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_sq hs0 hs1) (by positivity))
    have hmarkov : (P.toOuterMeasure {x | g x ≤ μ - t}).toReal ≤
        Real.exp (Real.log (m s) + s * (μ - t)) := by
      have hsub : {x | g x ≤ μ - t} ⊆ {x | Real.exp (-s * (μ - t)) ≤ Real.exp (-s * g x)} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc (P.toOuterMeasure {x | g x ≤ μ - t}).toReal
          ≤ (P.toOuterMeasure {x | Real.exp (-s * (μ - t)) ≤ Real.exp (-s * g x)}).toReal :=
            ENNReal.toReal_mono (toOuterMeasure_ne_top P _) (P.toOuterMeasure.mono hsub)
        _ ≤ m s / Real.exp (-s * (μ - t)) :=
            pmf_markov P (fun _ => (Real.exp_pos _).le) (Real.exp_pos _)
        _ = Real.exp (Real.log (m s) + s * (μ - t)) := by
            rw [div_eq_mul_inv, ← Real.exp_neg, Real.exp_add, Real.exp_log (hm_pos s)]
            congr 2; ring
    refine hmarkov.trans (Real.exp_le_exp.mpr ?_)
    have hcalc : (μ / Γ) * s ^ 2 - s * t = -(Γ * t ^ 2 / (4 * μ)) := by
      dsimp only [s]
      have hμne : μ ≠ 0 := hμpos.ne'
      have hΓne : Γ ≠ 0 := hΓpos.ne'
      field_simp; ring
    have h48 : -(Γ * t ^ 2 / (4 * μ)) ≤ -(Γ * t ^ 2 / (8 * μ)) := by
      have hnn : 0 ≤ Γ * t ^ 2 / (8 * μ) := by positivity
      have heq : Γ * t ^ 2 / (4 * μ) = 2 * (Γ * t ^ 2 / (8 * μ)) := by ring
      linarith
    linarith

end Papers.arxiv_2608_02920
