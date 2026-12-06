module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léo Baty, Axel Parmentier, "Managing delay
   in tail assignment: from minimum turn time to stochastic routing at Air France",
   arXiv:2602.10866v1, https://arxiv.org/abs/2602.10866v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.WithTop
public import Papers.arxiv_2602_10866.SAAObjective

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forward and Backward Pricing Resources, Generalized DP Bounds, and Bidirectional Cost

Formalizes Sections 4.3.1–4.3.4 (`main.tex:450–589`) of Baty and Parmentier (`arXiv:2602.10866v1`):
forward resources and Proposition 1 (§4.3.1), backward resources, meet operators, generalized DP,
Proposition 2, and Remark 5 (§4.3.2 & §4.3.4), bidirectional cost (§4.3.3), and the eq. (22)
delay-propagation and head-indexing counterexamples (`README.md#formalization-notes`).
-/

public section
open Finset
namespace Papers.arxiv_2602_10866

/-! ### 1. Forward Resources and Proposition 1 (§4.3.1) -/

/-- Leg dual contribution `λ_v · 1_{v ∈ L}` associated with arc tail `u : ConnVertex V`. -/
noncomputable def actLegDual {I V K : Type*} (S : ActivitySchedule I V K) (lam : V → ℝ)
    (u : ConnVertex V) : ℝ :=
  match u with | .act v => (by classical exact if v ∈ S.legs then lam v else 0) | _ => 0
@[simp, grind =] theorem actLegDual_source {I V K : Type*} (S : ActivitySchedule I V K)
    (lam : V → ℝ) : actLegDual S lam .source = 0 := by rfl
@[simp, grind =] theorem actLegDual_sink {I V K : Type*} (S : ActivitySchedule I V K)
    (lam : V → ℝ) : actLegDual S lam .sink = 0 := by rfl
@[simp] theorem actLegDual_act_of_mem_legs {I V K : Type*} (S : ActivitySchedule I V K)
    (lam : V → ℝ) {v : V} (hv : v ∈ S.legs) : actLegDual S lam (.act v) = lam v := by
  classical change (if v ∈ S.legs then lam v else 0) = lam v; simp [hv]
@[simp] theorem actLegDual_act_of_not_mem_legs {I V K : Type*} (S : ActivitySchedule I V K)
    (lam : V → ℝ) {v : V} (hv : v ∉ S.legs) : actLegDual S lam (.act v) = 0 := by
  classical change (if v ∈ S.legs then lam v else 0) = 0; simp [hv]

/-- Forward resource `(C_p, Δ_p) ∈ ℝ × ℝ^Scen` along a partial forward route (§4.3.1). -/
@[ext] structure ForwardResource (Scen : Type*) where
  /-- Accumulated operational plus SAA delay cost minus leg duals along the partial path. -/
  reducedCost : ℝ
  /-- Propagated delay before the endpoint activity in each scenario `s : Scen`. -/
  propDelay : Scen → ℝ

/-- Dominance partial order on `ForwardResource Scen` (eq. (21), `main.tex:478–483`). -/
instance instPartialOrderForwardResource {Scen : Type*} : PartialOrder (ForwardResource Scen) where
  le q₁ q₂ := q₁.reducedCost ≤ q₂.reducedCost ∧ ∀ s : Scen, q₁.propDelay s ≤ q₂.propDelay s
  le_refl _ := ⟨le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, fun s ↦ (h₁.2 s).trans (h₂.2 s)⟩
  le_antisymm _ _ h₁ h₂ := ForwardResource.ext (le_antisymm h₁.1 h₂.1)
    (funext fun s ↦ le_antisymm (h₁.2 s) (h₂.2 s))
@[simp, grind =] theorem ForwardResource.le_iff {Scen : Type*} {q₁ q₂ : ForwardResource Scen} :
    q₁ ≤ q₂ ↔ q₁.reducedCost ≤ q₂.reducedCost ∧ ∀ s : Scen, q₁.propDelay s ≤ q₂.propDelay s := .rfl

/-- Initial forward resource `(0, 0)` for the empty walk at `source` (`main.tex:473`). -/
def sourceForwardResource {Scen : Type*} : ForwardResource Scen := ⟨0, fun _ ↦ 0⟩
@[simp, grind =] theorem sourceForwardResource_reducedCost {Scen : Type*} :
    (sourceForwardResource (Scen := Scen)).reducedCost = 0 := by rfl
@[simp, grind =] theorem sourceForwardResource_propDelay {Scen : Type*} (s : Scen) :
    (sourceForwardResource (Scen := Scen)).propDelay s = 0 := by rfl

section ForwardWalk
variable {I V K Scen : Type*} [Fintype Scen] (S : ActivitySchedule I V K)
  (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
  (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
  {G : Digraph (ConnVertex V)}

/-- Forward resource extension `Q^f_a(q)` along arc `a = (u, w)` for aircraft `i` (eq. (20)). -/
noncomputable def forwardExtend (u w : ConnVertex V) (q : ForwardResource Scen) :
    ForwardResource Scen :=
  ⟨q.reducedCost + arcOperationalCost S legCost connCost i u w +
    (∑ s : Scen, vertexScenarioDelayCost S cDelay ε s u (q.propDelay s)) /
      (Fintype.card Scen : ℝ) - actLegDual S lam u,
    fun s ↦ arcPropDelay S ε s u w (q.propDelay s)⟩
@[simp, grind =] theorem forwardExtend_reducedCost (u w : ConnVertex V) (q : ForwardResource Scen) :
    (forwardExtend S legCost connCost cDelay ε lam i u w q).reducedCost =
      q.reducedCost + arcOperationalCost S legCost connCost i u w +
        (∑ s : Scen, vertexScenarioDelayCost S cDelay ε s u (q.propDelay s)) /
          (Fintype.card Scen : ℝ) - actLegDual S lam u := by rfl
@[simp, grind =] theorem forwardExtend_propDelay (u w : ConnVertex V) (q : ForwardResource Scen)
    (s : Scen) : (forwardExtend S legCost connCost cDelay ε lam i u w q).propDelay s =
      arcPropDelay S ε s u w (q.propDelay s) := by rfl

/-- `forwardExtend` is monotone with respect to the dominance partial order (`main.tex:485–486`). -/
theorem forwardExtend_mono (u w : ConnVertex V) {q₁ q₂ : ForwardResource Scen} (h : q₁ ≤ q₂) :
    forwardExtend S legCost connCost cDelay ε lam i u w q₁ ≤
      forwardExtend S legCost connCost cDelay ε lam i u w q₂ := by
  rw [ForwardResource.le_iff] at h ⊢
  refine ⟨?_, fun s ↦ monotone_arcPropDelay S ε s u w (h.2 s)⟩
  simp only [forwardExtend_reducedCost]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ univ) ↦
    monotone_vertexScenarioDelayCost S cDelay ε s u (h.2 s)
  linarith [h.1, div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Fintype.card Scen))]

/-- Forward resource obtained by extending `q₀` along an arbitrary directed walk `p : x ⟶ y`. -/
noncomputable def walkForwardResourceFrom (q₀ : ForwardResource Scen) {x y : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x y) : ForwardResource Scen :=
  @Quiver.Path.rec (ConnVertex V) ⟨G.AdjHom⟩ x (fun _ _ ↦ ForwardResource Scen) q₀
    (fun {u w} _ _ q ↦ forwardExtend S legCost connCost cDelay ε lam i u w q) y p
@[simp, grind =] theorem walkForwardResourceFrom_nil (q₀ : ForwardResource Scen)
    (x : ConnVertex V) : walkForwardResourceFrom S legCost connCost cDelay ε lam i q₀
      (TauCeti.ArrowWalk.nil x : TauCeti.ArrowWalk G.AdjHom x x) = q₀ := by rfl
@[simp, grind =] theorem walkForwardResourceFrom_cons (q₀ : ForwardResource Scen)
    {x u w : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x u) (e : G.AdjHom u w) :
    walkForwardResourceFrom S legCost connCost cDelay ε lam i q₀ (p.cons e) =
      forwardExtend S legCost connCost cDelay ε lam i u w
        (walkForwardResourceFrom S legCost connCost cDelay ε lam i q₀ p) := by rfl
@[simp, grind =] theorem walkForwardResourceFrom_comp (q₀ : ForwardResource Scen)
    {x y z : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x y)
    (q : TauCeti.ArrowWalk G.AdjHom y z) :
    walkForwardResourceFrom S legCost connCost cDelay ε lam i q₀ (p.comp q) =
      walkForwardResourceFrom S legCost connCost cDelay ε lam i
        (walkForwardResourceFrom S legCost connCost cDelay ε lam i q₀ p) q := by
  induction q with
  | nil => rfl
  | @cons u w _ _ ih => exact congrArg (forwardExtend S legCost connCost cDelay ε lam i u w) ih

theorem walkForwardResourceFrom_mono {x y : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x y)
    {q₁ q₂ : ForwardResource Scen} (hq : q₁ ≤ q₂) :
    walkForwardResourceFrom S legCost connCost cDelay ε lam i q₁ p ≤
      walkForwardResourceFrom S legCost connCost cDelay ε lam i q₂ p := by
  induction p with
  | nil => exact hq
  | @cons u w _ _ ih => exact forwardExtend_mono S legCost connCost cDelay ε lam i u w ih

@[simp] theorem walkForwardResourceFrom_propDelay (q₀ : ForwardResource Scen)
    {x y : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x y) (s : Scen) :
    (walkForwardResourceFrom S legCost connCost cDelay ε lam i q₀ p).propDelay s =
      walkPropDelayFrom S ε s (q₀.propDelay s) p := by
  induction p with
  | nil => simp
  | @cons u w q' e ih =>
    let p₀ : TauCeti.ArrowWalk G.AdjHom x u := q'
    change (walkForwardResourceFrom S legCost connCost cDelay ε lam i q₀ (p₀.cons e)).propDelay s =
      walkPropDelayFrom S ε s (q₀.propDelay s) (p₀.cons e)
    rw [walkForwardResourceFrom_cons, forwardExtend_propDelay, walkPropDelayFrom_cons, ih]

theorem walkForwardResourceFrom_reducedCost (q₀ : ForwardResource Scen) {x y : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x y) :
    (walkForwardResourceFrom S legCost connCost cDelay ε lam i q₀ p).reducedCost =
      q₀.reducedCost + walkOperationalCost S legCost connCost i p +
        (∑ s : Scen, walkScenarioDelayCostFrom S cDelay ε s (q₀.propDelay s) p) /
          (Fintype.card Scen : ℝ) - (p.arrows.map fun e ↦ actLegDual S lam e.1).sum := by
  induction p with
  | nil => simp [TauCeti.ArrowWalk.arrows_nil]
  | @cons u w q' e ih =>
    let p₀ : TauCeti.ArrowWalk G.AdjHom x u := q'
    change (walkForwardResourceFrom S legCost connCost cDelay ε lam i q₀ (p₀.cons e)).reducedCost =
      q₀.reducedCost + walkOperationalCost S legCost connCost i (p₀.cons e) +
        (∑ s : Scen, walkScenarioDelayCostFrom S cDelay ε s (q₀.propDelay s) (p₀.cons e)) /
          (Fintype.card Scen : ℝ) - ((p₀.cons e).arrows.map fun a ↦ actLegDual S lam a.1).sum
    rw [walkForwardResourceFrom_cons, forwardExtend_reducedCost, ih]
    simp only [walkForwardResourceFrom_propDelay, walkOperationalCost_cons,
      walkScenarioDelayCostFrom_cons, TauCeti.ArrowWalk.arrows_cons, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton, Finset.sum_add_distrib, add_div]
    ring

/-- Forward resource `q_p` of a partial forward route `p : source ⟶ x` (§4.3.1). -/
noncomputable def walkForwardResource {x : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source x) : ForwardResource Scen :=
  walkForwardResourceFrom S legCost connCost cDelay ε lam i sourceForwardResource p
@[simp, grind =] theorem walkForwardResource_nil :
    walkForwardResource S legCost connCost cDelay ε lam i
      (TauCeti.ArrowWalk.nil ConnVertex.source : TauCeti.ArrowWalk G.AdjHom .source .source) =
      sourceForwardResource := by rfl
@[simp, grind =] theorem walkForwardResource_cons {u w : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source u) (e : G.AdjHom u w) :
    walkForwardResource S legCost connCost cDelay ε lam i (p.cons e) =
      forwardExtend S legCost connCost cDelay ε lam i u w
        (walkForwardResource S legCost connCost cDelay ε lam i p) := by rfl
@[simp, grind =] theorem walkForwardResource_comp {v z : ConnVertex V}
    (p₁ : TauCeti.ArrowWalk G.AdjHom .source v) (p₂ : TauCeti.ArrowWalk G.AdjHom v z) :
    walkForwardResource S legCost connCost cDelay ε lam i (p₁.comp p₂) =
      walkForwardResourceFrom S legCost connCost cDelay ε lam i
        (walkForwardResource S legCost connCost cDelay ε lam i p₁) p₂ :=
  walkForwardResourceFrom_comp S legCost connCost cDelay ε lam i sourceForwardResource p₁ p₂
@[simp, grind =] theorem walkForwardResource_propDelay {x : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source x) (s : Scen) :
    (walkForwardResource S legCost connCost cDelay ε lam i p).propDelay s =
      walkPropDelay S ε s p := by
  rw [walkForwardResource, walkForwardResourceFrom_propDelay, sourceForwardResource_propDelay,
    walkPropDelay_def]

theorem walkForwardResource_reducedCost_eq {x : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom .source x) :
    (walkForwardResource S legCost connCost cDelay ε lam i p).reducedCost =
      walkOperationalCost S legCost connCost i p +
        (∑ s : Scen, walkScenarioDelayCost S cDelay ε s p) / (Fintype.card Scen : ℝ) -
        (p.arrows.map fun e ↦ actLegDual S lam e.1).sum := by
  simpa only [walkForwardResource, sourceForwardResource_reducedCost,
    sourceForwardResource_propDelay, zero_add, walkScenarioDelayCost_def] using
    walkForwardResourceFrom_reducedCost S legCost connCost cDelay ε lam i sourceForwardResource p

theorem walkForwardResource_comp_mono {v z : ConnVertex V}
    {p₁' p₁ : TauCeti.ArrowWalk G.AdjHom .source v} (p₂ : TauCeti.ArrowWalk G.AdjHom v z)
    (hdom : walkForwardResource S legCost connCost cDelay ε lam i p₁' ≤
      walkForwardResource S legCost connCost cDelay ε lam i p₁) :
    walkForwardResource S legCost connCost cDelay ε lam i (p₁'.comp p₂) ≤
      walkForwardResource S legCost connCost cDelay ε lam i (p₁.comp p₂) := by
  rw [walkForwardResource_comp, walkForwardResource_comp]
  exact walkForwardResourceFrom_mono S legCost connCost cDelay ε lam i p₂ hdom
end ForwardWalk

section Prop1
variable {I V K Scen : Type*} [Fintype Scen] (S : ActivitySchedule I V K)
  (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
  (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ)
  {D : I → Digraph (ConnVertex V)} {i : I}

private lemma route_arrows_actLegDual_sum_eq [Fintype V] (hacyc : (D i).IsAcyclic)
    (r : AircraftRoute D i) : (r.arrows.map fun e ↦ actLegDual S lam e.1).sum =
      (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r ℓ), lam ℓ) := by
  classical
  have harc : ∀ u w : ConnVertex V, arcOperationalCost S (fun _ ↦ lam) 0 i u w =
      actLegDual S lam u := fun u w ↦ by
    cases u with
    | source => simp | sink => simp
    | act v => by_cases hv : v ∈ S.legs <;> simp [hv]
  have hflt : univ.filter (fun ℓ ↦ ℓ ∈ S.legs ∧ routeVisits r ℓ) =
      S.legsFinset.filter (fun ℓ ↦ routeVisits r ℓ) := by ext; simp
  rw [← hflt]
  simpa [routeOperationalCost_def, harc] using
    (routeOperationalCost_eq_arrows_sum S (fun _ ↦ lam) 0 hacyc r).symm

/-- Exact route reduced-cost identity on an acyclic route digraph `(D i).IsAcyclic` (eq. (19)). -/
theorem walkForwardResource_route_reducedCost [Fintype V] (hacyc : (D i).IsAcyclic) (mu : I → ℝ)
    (r : AircraftRoute D i) :
    (walkForwardResource S legCost connCost cDelay ε lam i r).reducedCost - mu i =
      routeTotalCost S legCost connCost cDelay ε i r -
        (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r ℓ), lam ℓ) - mu i := by
  rw [walkForwardResource_reducedCost_eq, routeTotalCost_def,
    routeOperationalCost_eq_walkOperationalCost S legCost connCost hacyc r, routeSAADelayCost_def,
    route_arrows_actLegDual_sum_eq S lam hacyc r]

/-- **Proposition 1** (`main.tex:488–496`): replacing prefix `p₁` of an optimal route `p₁.comp p₂`
by a dominating prefix `p₁'` preserves dominance and pricing optimality. -/
theorem prop1_forward_dominance_optimal (mu : I → ℝ) {v : ConnVertex V}
    (p₁ p₁' : TauCeti.ArrowWalk (D i).AdjHom .source v)
    (p₂ : TauCeti.ArrowWalk (D i).AdjHom v .sink)
    (hopt : ∀ r : AircraftRoute D i,
      (walkForwardResource S legCost connCost cDelay ε lam i (p₁.comp p₂)).reducedCost - mu i ≤
        (walkForwardResource S legCost connCost cDelay ε lam i r).reducedCost - mu i)
    (hdom : walkForwardResource S legCost connCost cDelay ε lam i p₁' ≤
      walkForwardResource S legCost connCost cDelay ε lam i p₁) :
    walkForwardResource S legCost connCost cDelay ε lam i (p₁'.comp p₂) ≤
        walkForwardResource S legCost connCost cDelay ε lam i (p₁.comp p₂) ∧
      ∀ r : AircraftRoute D i,
        (walkForwardResource S legCost connCost cDelay ε lam i (p₁'.comp p₂)).reducedCost - mu i ≤
          (walkForwardResource S legCost connCost cDelay ε lam i r).reducedCost - mu i := by
  have hcomp := walkForwardResource_comp_mono S legCost connCost cDelay ε lam i p₂ hdom
  exact ⟨hcomp, fun r ↦ (sub_le_sub_right hcomp.1 (mu i)).trans (hopt r)⟩

/-- **Proposition 1 (eq. (19) `routeTotalCost` form)** (`main.tex:393, 488–496`). -/
theorem prop1_forward_dominance_routeTotalCost_optimal [Fintype V] (hacyc : (D i).IsAcyclic)
    (mu : I → ℝ) {v : ConnVertex V} (p₁ p₁' : TauCeti.ArrowWalk (D i).AdjHom .source v)
    (p₂ : TauCeti.ArrowWalk (D i).AdjHom v .sink)
    (hopt : ∀ r : AircraftRoute D i, routeTotalCost S legCost connCost cDelay ε i (p₁.comp p₂) -
      (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits (p₁.comp p₂) ℓ), lam ℓ) -
        mu i ≤ routeTotalCost S legCost connCost cDelay ε i r -
          (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r ℓ), lam ℓ) - mu i)
    (hdom : walkForwardResource S legCost connCost cDelay ε lam i p₁' ≤
      walkForwardResource S legCost connCost cDelay ε lam i p₁) :
    ∀ r : AircraftRoute D i, routeTotalCost S legCost connCost cDelay ε i (p₁'.comp p₂) -
      (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits (p₁'.comp p₂) ℓ), lam ℓ) -
        mu i ≤ routeTotalCost S legCost connCost cDelay ε i r -
          (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r ℓ), lam ℓ) -
          mu i := fun r ↦ by
  rw [← walkForwardResource_route_reducedCost S legCost connCost cDelay ε lam hacyc mu,
    ← walkForwardResource_route_reducedCost S legCost connCost cDelay ε lam hacyc mu]
  refine (prop1_forward_dominance_optimal S legCost connCost cDelay ε lam mu p₁ p₁' p₂
    (fun r₀ ↦ ?_) hdom).2 r
  rw [walkForwardResource_route_reducedCost S legCost connCost cDelay ε lam hacyc mu,
    walkForwardResource_route_reducedCost S legCost connCost cDelay ε lam hacyc mu]
  exact hopt r₀
end Prop1

/-! ### 2. Backward Resources, Meet Operators, Generalized DP, and Proposition 2 (§4.3.2, §4.3.4) -/

/-- Backward resource `(C⃖_p, ζ_p, λ_p)` along a partial backward walk to `sink` (§4.3.2). -/
@[ext] structure BackwardResource (Scen : Type*) where
  /-- Accumulated operational cost `C⃖_p` of the backward suffix. -/
  opCost : ℝ
  /-- Scenario-indexed delay-cost functions `ζ^s_p : ℝ → ℝ` taking incoming propagated delay. -/
  delayFn : Scen → ℝ → ℝ
  /-- Accumulated sum `λ_p` of leg dual variables along the backward suffix. -/
  dualSum : ℝ

/-- Dominance partial order on `BackwardResource Scen` with reversed `dualSum` (eq. (23)). -/
instance instPartialOrderBackwardResource {Scen : Type*} :
    PartialOrder (BackwardResource Scen) where
  le q₁ q₂ := (∀ (s : Scen) (x : ℝ), q₁.delayFn s x ≤ q₂.delayFn s x) ∧
    q₁.opCost ≤ q₂.opCost ∧ q₂.dualSum ≤ q₁.dualSum
  le_refl _ := ⟨fun _ _ ↦ le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun s x ↦ (h₁.1 s x).trans (h₂.1 s x),
    h₁.2.1.trans h₂.2.1, h₂.2.2.trans h₁.2.2⟩
  le_antisymm _ _ h₁ h₂ := BackwardResource.ext (le_antisymm h₁.2.1 h₂.2.1)
    (funext fun s ↦ funext fun x ↦ le_antisymm (h₁.1 s x) (h₂.1 s x)) (le_antisymm h₂.2.2 h₁.2.2)
@[simp, grind =] theorem BackwardResource.le_iff {Scen : Type*} {q₁ q₂ : BackwardResource Scen} :
    q₁ ≤ q₂ ↔ (∀ (s : Scen) (x : ℝ), q₁.delayFn s x ≤ q₂.delayFn s x) ∧
      q₁.opCost ≤ q₂.opCost ∧ q₂.dualSum ≤ q₁.dualSum := .rfl

/-- Terminal backward resource `(0, x ↦ 0, 0)` at `sink` (`main.tex:526`). -/
def sinkBackwardResource {Scen : Type*} : BackwardResource Scen := ⟨0, fun _ _ ↦ 0, 0⟩
@[simp, grind =] theorem sinkBackwardResource_opCost {Scen : Type*} :
    (sinkBackwardResource (Scen := Scen)).opCost = 0 := by rfl
@[simp, grind =] theorem sinkBackwardResource_delayFn {Scen : Type*} (s : Scen) (x : ℝ) :
    (sinkBackwardResource (Scen := Scen)).delayFn s x = 0 := by rfl
@[simp, grind =] theorem sinkBackwardResource_dualSum {Scen : Type*} :
    (sinkBackwardResource (Scen := Scen)).dualSum = 0 := by rfl

/-- Head-first decomposition of any `ArrowWalk` into `.nil` or a first arrow and shorter suffix. -/
theorem arrowWalk_head_decomp {W : Type*} {Q : W → W → Type*} {x z : W}
    (p : TauCeti.ArrowWalk Q x z) : (∃ h : x = z, p = h ▸ TauCeti.ArrowWalk.nil x) ∨
      ∃ (w : W) (e : Q x w) (p' : TauCeti.ArrowWalk Q w z),
        p = ((TauCeti.ArrowWalk.nil x).cons e).comp p' ∧ p.length = p'.length + 1 := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons u z q' e ih =>
    rcases ih with ⟨rfl, hq⟩ | ⟨w, e₀, p₀, hq, hlen⟩
    · subst hq; exact Or.inr ⟨z, e, .nil z, rfl, rfl⟩
    · exact Or.inr ⟨w, e₀, p₀.cons e, by
        change TauCeti.ArrowWalk.cons q' e =
          TauCeti.ArrowWalk.cons (((TauCeti.ArrowWalk.nil x).cons e₀).comp p₀) e; rw [hq],
        by change TauCeti.ArrowWalk.length q' + 1 = (p₀.length + 1) + 1; omega⟩

section BackwardWalk
variable {I V K Scen : Type*} (S : ActivitySchedule I V K)
  (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
  (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
  {G : Digraph (ConnVertex V)}

/-- Repaired backward resource extension `Q^b_a(q)` prepending arc `a = (u, v)` (eq. (22)). -/
noncomputable def backwardExtend (u v : ConnVertex V) (q : BackwardResource Scen) :
    BackwardResource Scen :=
  ⟨q.opCost + arcOperationalCost S legCost connCost i u v,
    fun s x ↦ vertexScenarioDelayCost S cDelay ε s u x + q.delayFn s (arcPropDelay S ε s u v x),
    q.dualSum + actLegDual S lam u⟩
@[simp, grind =] theorem backwardExtend_opCost (u v : ConnVertex V) (q : BackwardResource Scen) :
    (backwardExtend S legCost connCost cDelay ε lam i u v q).opCost =
      q.opCost + arcOperationalCost S legCost connCost i u v := by rfl
@[simp, grind =] theorem backwardExtend_delayFn (u v : ConnVertex V) (q : BackwardResource Scen)
    (s : Scen) (x : ℝ) : (backwardExtend S legCost connCost cDelay ε lam i u v q).delayFn s x =
      vertexScenarioDelayCost S cDelay ε s u x + q.delayFn s (arcPropDelay S ε s u v x) := by rfl
@[simp, grind =] theorem backwardExtend_dualSum (u v : ConnVertex V) (q : BackwardResource Scen) :
    (backwardExtend S legCost connCost cDelay ε lam i u v q).dualSum =
      q.dualSum + actLegDual S lam u := by rfl

/-- Backward extension preserves `Optimization.IsMonoConvexPWL` (`main.tex:524`). -/
theorem isMonoConvexPWL_backwardExtend (u v : ConnVertex V) {q : BackwardResource Scen}
    (hq : ∀ s : Scen, Optimization.IsMonoConvexPWL (q.delayFn s)) (s : Scen) :
    Optimization.IsMonoConvexPWL
      ((backwardExtend S legCost connCost cDelay ε lam i u v q).delayFn s) := by
  have heq : (backwardExtend S legCost connCost cDelay ε lam i u v q).delayFn s =
      fun x ↦ vertexScenarioDelayCost S cDelay ε s u x +
        (q.delayFn s ∘ arcPropDelay S ε s u v) x := by ext x; simp
  rw [heq]; exact (isMonoConvexPWL_vertexScenarioDelayCost S cDelay ε s u).add
    ((hq s).comp (isMonoConvexPWL_arcPropDelay S ε s u v))

theorem backwardExtend_mono (u v : ConnVertex V) {q₁ q₂ : BackwardResource Scen} (h : q₁ ≤ q₂) :
    backwardExtend S legCost connCost cDelay ε lam i u v q₁ ≤
      backwardExtend S legCost connCost cDelay ε lam i u v q₂ := by
  rw [BackwardResource.le_iff] at h ⊢
  refine ⟨fun s x ↦ ?_, by simp only [backwardExtend_opCost]; linarith [h.2.1],
    by simp only [backwardExtend_dualSum]; linarith [h.2.2]⟩
  simp only [backwardExtend_delayFn]; linarith [h.1 s (arcPropDelay S ε s u v x)]

/-- Backward resource `q⃖_p` accumulated along `p : x ⟶ y` (`main.tex:500–526`). -/
noncomputable def walkBackwardResource {x y : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x y) : BackwardResource Scen :=
  p.arrows.foldr (fun e q ↦ backwardExtend S legCost connCost cDelay ε lam i e.1 e.2.1 q)
    sinkBackwardResource
@[simp, grind =] theorem walkBackwardResource_nil (x : ConnVertex V) :
    walkBackwardResource S legCost connCost cDelay ε lam i
      (TauCeti.ArrowWalk.nil x : TauCeti.ArrowWalk G.AdjHom x x) = sinkBackwardResource := by
  simp [walkBackwardResource, TauCeti.ArrowWalk.arrows_nil]
theorem walkBackwardResource_prepend {u v z : ConnVertex V} (e : G.AdjHom u v)
    (p : TauCeti.ArrowWalk G.AdjHom v z) :
    walkBackwardResource S legCost connCost cDelay ε lam i
        (((TauCeti.ArrowWalk.nil u).cons e).comp p) =
      backwardExtend S legCost connCost cDelay ε lam i u v
        (walkBackwardResource S legCost connCost cDelay ε lam i p) := by
  simp [walkBackwardResource, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
    TauCeti.ArrowWalk.arrows_nil]

private lemma walkBackwardResource_components_aux :
    ∀ (n : ℕ) {x z : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom x z), p.length = n →
      (walkBackwardResource S legCost connCost cDelay ε lam i p).opCost =
          walkOperationalCost S legCost connCost i p ∧
        (∀ (s : Scen) (d₀ : ℝ),
          (walkBackwardResource S legCost connCost cDelay ε lam i p).delayFn s d₀ =
            walkScenarioDelayCostFrom S cDelay ε s d₀ p) ∧
        (walkBackwardResource S legCost connCost cDelay ε lam i p).dualSum =
          (p.arrows.map fun e ↦ actLegDual S lam e.1).sum
  | 0, _, _, p, hlen => by
    rcases arrowWalk_head_decomp p with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _⟩
    · simp [TauCeti.ArrowWalk.arrows_nil]
    · omega
  | n + 1, _, _, p, hlen => by
    rcases arrowWalk_head_decomp p with ⟨rfl, rfl⟩ | ⟨w, e, p', rfl, hp⟩
    · simp [TauCeti.ArrowWalk.length] at hlen
    · obtain ⟨hop, hdel, hdual⟩ :=
        walkBackwardResource_components_aux n p' (Nat.succ.inj (hp.symm.trans hlen))
      rw [walkBackwardResource_prepend]
      refine ⟨by simp only [backwardExtend_opCost, hop, walkOperationalCost_comp,
          walkOperationalCost_cons, walkOperationalCost_nil, zero_add]; ring, fun s d₀ ↦ ?_,
        by simp only [backwardExtend_dualSum, hdual, TauCeti.ArrowWalk.arrows_comp,
          TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
          List.singleton_append, List.map_cons, List.sum_cons]; ring⟩
      simp only [backwardExtend_delayFn, hdel, walkScenarioDelayCostFrom_comp,
        walkScenarioDelayCostFrom_cons, walkScenarioDelayCostFrom_nil, walkPropDelayFrom_cons,
        walkPropDelayFrom_nil, zero_add]

@[simp, grind =] theorem walkBackwardResource_opCost {x z : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x z) :
    (walkBackwardResource S legCost connCost cDelay ε lam i p).opCost =
      walkOperationalCost S legCost connCost i p :=
  (walkBackwardResource_components_aux S legCost connCost cDelay ε lam i p.length p rfl).1
@[simp, grind =] theorem walkBackwardResource_delayFn {x z : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x z) (s : Scen) (d₀ : ℝ) :
    (walkBackwardResource S legCost connCost cDelay ε lam i p).delayFn s d₀ =
      walkScenarioDelayCostFrom S cDelay ε s d₀ p :=
  (walkBackwardResource_components_aux S legCost connCost cDelay ε lam i p.length p rfl).2.1 s d₀
@[simp, grind =] theorem walkBackwardResource_dualSum {x z : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x z) :
    (walkBackwardResource S legCost connCost cDelay ε lam i p).dualSum =
      (p.arrows.map fun e ↦ actLegDual S lam e.1).sum :=
  (walkBackwardResource_components_aux S legCost connCost cDelay ε lam i p.length p rfl).2.2

theorem isMonoConvexPWL_walkBackwardResource {x z : ConnVertex V}
    (p : TauCeti.ArrowWalk G.AdjHom x z) (s : Scen) :
    Optimization.IsMonoConvexPWL
      ((walkBackwardResource S legCost connCost cDelay ε lam i p).delayFn s) := by
  unfold walkBackwardResource; revert s; induction p.arrows with
  | nil => intro _; exact Optimization.isMonoConvexPWL_const le_rfl
  | cons a _ ih =>
    intro s; exact isMonoConvexPWL_backwardExtend S legCost connCost cDelay ε lam i a.1 a.2.1 ih s
end BackwardWalk

/-- Backward resource meet operator induced by `pwlMeet` (eq. (24), `main.tex:541–548`). -/
def backwardMeet {Scen : Type*} (pwlMeet : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ))
    (q₁ q₂ : BackwardResource Scen) : BackwardResource Scen :=
  ⟨min q₁.opCost q₂.opCost, fun s ↦ pwlMeet (q₁.delayFn s) (q₂.delayFn s),
    max q₁.dualSum q₂.dualSum⟩
@[simp, grind =] theorem backwardMeet_opCost {Scen : Type*}
    (pwlMeet : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)) (q₁ q₂ : BackwardResource Scen) :
    (backwardMeet pwlMeet q₁ q₂).opCost = min q₁.opCost q₂.opCost := by rfl
@[simp, grind =] theorem backwardMeet_delayFn {Scen : Type*}
    (pwlMeet : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)) (q₁ q₂ : BackwardResource Scen) (s : Scen) :
    (backwardMeet pwlMeet q₁ q₂).delayFn s = pwlMeet (q₁.delayFn s) (q₂.delayFn s) := by rfl
@[simp, grind =] theorem backwardMeet_dualSum {Scen : Type*}
    (pwlMeet : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)) (q₁ q₂ : BackwardResource Scen) :
    (backwardMeet pwlMeet q₁ q₂).dualSum = max q₁.dualSum q₂.dualSum := by rfl
theorem backwardMeet_le_left {Scen : Type*} {pwlMeet : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)}
    {q₁ q₂ : BackwardResource Scen}
    (hle : ∀ (s : Scen) (x : ℝ), pwlMeet (q₁.delayFn s) (q₂.delayFn s) x ≤ q₁.delayFn s x) :
    backwardMeet pwlMeet q₁ q₂ ≤ q₁ := ⟨hle, min_le_left _ _, le_max_left _ _⟩
theorem backwardMeet_le_right {Scen : Type*} {pwlMeet : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)}
    {q₁ q₂ : BackwardResource Scen}
    (hle : ∀ (s : Scen) (x : ℝ), pwlMeet (q₁.delayFn s) (q₂.delayFn s) x ≤ q₂.delayFn s x) :
    backwardMeet pwlMeet q₁ q₂ ≤ q₂ := ⟨hle, min_le_right _ _, le_max_right _ _⟩

/-- Pointwise minimum meet `(f ∧ g)(x) = min (f x) (g x)` (eq. (27), `main.tex:582`). -/
def pwlMinMeet (f g : ℝ → ℝ) (x : ℝ) : ℝ := min (f x) (g x)
@[simp, grind =] theorem pwlMinMeet_apply (f g : ℝ → ℝ) (x : ℝ) :
    pwlMinMeet f g x = min (f x) (g x) := by rfl

/-- Meet-semilattice structure on `BackwardResource Scen` via `backwardMeet pwlMinMeet`. -/
instance instSemilatticeInfBackwardResource {Scen : Type*} :
    SemilatticeInf (BackwardResource Scen) where
  toPartialOrder := instPartialOrderBackwardResource
  inf := backwardMeet pwlMinMeet
  inf_le_left _ _ := backwardMeet_le_left fun _ _ ↦ by simp
  inf_le_right _ _ := backwardMeet_le_right fun _ _ ↦ by simp
  le_inf _ _ _ h₁ h₂ := ⟨fun s x ↦ by simp [h₁.1 s x, h₂.1 s x],
    by simp [h₁.2.1, h₂.2.1], by simp [h₁.2.2, h₂.2.2]⟩
@[simp] theorem BackwardResource.inf_eq_backwardMeet {Scen : Type*}
    (q₁ q₂ : BackwardResource Scen) : q₁ ⊓ q₂ = backwardMeet pwlMinMeet q₁ q₂ := by
  change instSemilatticeInfBackwardResource.inf q₁ q₂ = _
  unfold instSemilatticeInfBackwardResource; rfl

private lemma exists_slope_zero_of_isMonoConvexPWL {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hnn : ∀ x, 0 ≤ Optimization.maxAffineEval Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a b x) : ∃ k, a k = 0 := by
  by_contra! hne
  have hpos : ∀ k, 0 < a k := fun k ↦ lt_of_le_of_ne (ha k) (Ne.symm (hne k))
  let hneU : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let y : ℝ := Finset.univ.inf' hneU (fun k ↦ -b k / a k) - 1
  obtain ⟨k, _, hk⟩ := Optimization.exists_maxAffineEval_eq Finset.univ hneU a b y
  have hy_lt : y < -b k / a k := by
    have := Finset.inf'_le (fun k ↦ -b k / a k) (Finset.mem_univ k); linarith
  have hneg : a k * y + b k < 0 := by have := (lt_div_iff₀' (hpos k)).mp hy_lt; linarith
  linarith [hk ▸ hnn y]

private lemma affine_dom_of_lt {aj ak bj bk m y x₀ : ℝ}
    (hjk : aj ≠ ak) (hx₀ : x₀ = (bk - bj) / (aj - ak))
    (hm_le : aj * m + bj ≤ ak * m + bk)
    (hsep : (m < x₀ ∧ y ≤ x₀) ∨ (x₀ < m ∧ x₀ ≤ y)) :
    aj * y + bj ≤ ak * y + bk ∧ (m < x₀ → ak ≤ aj) ∧ (x₀ < m → aj ≤ ak) := by
  have hx₀_eq : (aj - ak) * x₀ = bk - bj := hx₀ ▸ mul_div_cancel₀ _ (sub_ne_zero.mpr hjk)
  have hdiff (z : ℝ) : (aj * z + bj) - (ak * z + bk) = (aj - ak) * (z - x₀) := by linarith [hx₀_eq]
  have hprod_m : (aj - ak) * (m - x₀) ≤ 0 := by linarith [hdiff m, hm_le]
  refine ⟨?_, fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · rcases hsep with ⟨hmx, hyx⟩ | ⟨hxm, hxy⟩
    · have hsub := nonneg_of_mul_nonpos_left hprod_m (sub_neg.mpr hmx)
      linarith [hdiff y, mul_nonpos_of_nonneg_of_nonpos hsub (sub_nonpos.mpr hyx)]
    · have hsub := nonpos_of_mul_nonpos_left hprod_m (sub_pos.mpr hxm)
      linarith [hdiff y, mul_nonpos_of_nonpos_of_nonneg hsub (sub_nonneg.mpr hxy)]
  · have := nonneg_of_mul_nonpos_left hprod_m (sub_neg.mpr hlt); linarith
  · have := nonpos_of_mul_nonpos_left hprod_m (sub_pos.mpr hlt); linarith

private lemma maxAffineEval_minorant_iff_finset {n : ℕ} (hn : 0 < n) {a_f b_f : Fin n → ℝ}
    (ha_f : ∀ k, 0 ≤ a_f k)
    (hnn : ∀ x, 0 ≤ Optimization.maxAffineEval Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a_f b_f x)
    {X : Finset ℝ} (hX : X.Nonempty)
    (hcross : ∀ i j : Fin n, a_f i ≠ a_f j → (b_f i - b_f j) / (a_f j - a_f i) ∈ X)
    (a b : ℝ) :
    (∀ y : ℝ, a * y + b ≤ Optimization.maxAffineEval Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a_f b_f y) ↔
      0 ≤ a ∧ a ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a_f ∧
        ∀ x ∈ X, a * x + b ≤ Optimization.maxAffineEval Finset.univ
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a_f b_f x := by
  classical
  let hneU : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let M : ℝ := Finset.univ.sup' hneU a_f
  let B₀ : ℝ := Finset.univ.sup' hneU b_f
  constructor
  · intro hall; refine ⟨?_, ?_, fun x _ ↦ hall x⟩
    · by_contra! ha_neg
      let y : ℝ := min 0 ((B₀ + 1 - b) / a)
      have hy0 : y ≤ 0 := min_le_left _ _
      have hy1 : B₀ + 1 ≤ a * y + b := by
        have := (le_div_iff_of_neg ha_neg).mp (min_le_right 0 ((B₀ + 1 - b) / a)); linarith
      obtain ⟨k, _, hk⟩ := Optimization.exists_maxAffineEval_eq Finset.univ hneU a_f b_f y
      have hfy : a_f k * y + b_f k ≤ B₀ := by
        have hkB : b_f k ≤ B₀ := Finset.le_sup' b_f (Finset.mem_univ k); nlinarith [ha_f k, hy0]
      linarith [hall y, hk]
    · by_contra! hMa
      let y : ℝ := max 0 ((B₀ + 1 - b) / (a - M))
      have hy0 : 0 ≤ y := le_max_left _ _
      have hy1 : M * y + B₀ + 1 ≤ a * y + b := by
        have := (div_le_iff₀ (sub_pos.mpr hMa)).mp (le_max_right 0 ((B₀ + 1 - b) / (a - M)))
        linarith
      obtain ⟨k, _, hk⟩ := Optimization.exists_maxAffineEval_eq Finset.univ hneU a_f b_f y
      have hfy : a_f k * y + b_f k ≤ M * y + B₀ := by
        have hkM : a_f k ≤ M := Finset.le_sup' a_f (Finset.mem_univ k)
        have hkB : b_f k ≤ B₀ := Finset.le_sup' b_f (Finset.mem_univ k); nlinarith [hy0]
      linarith [hall y, hk]
  · rintro ⟨ha0, haM, hXle⟩ y
    let xMin := X.min' hX; let xMax := X.max' hX
    have hdom (m z : ℝ) (k : Fin n) (hk : Optimization.maxAffineEval Finset.univ hneU a_f b_f m =
        a_f k * m + b_f k)
        (hsep : ∀ j, a_f j ≠ a_f k → let x₀ := (b_f k - b_f j) / (a_f j - a_f k)
          (m < x₀ ∧ z ≤ x₀) ∨ (x₀ < m ∧ x₀ ≤ z)) :
        Optimization.maxAffineEval Finset.univ hneU a_f b_f z ≤ a_f k * z + b_f k ∧
          (∀ j, a_f j ≠ a_f k → let x₀ := (b_f k - b_f j) / (a_f j - a_f k)
            (m < x₀ → a_f k ≤ a_f j) ∧ (x₀ < m → a_f j ≤ a_f k)) := by
      refine ⟨(Optimization.maxAffineEval_le_iff).mpr fun j _ ↦ ?_, fun j hj ↦ ?_⟩ <;>
        have hm := hk ▸ Optimization.le_maxAffineEval_of_mem hneU a_f b_f m (Finset.mem_univ j)
      · by_cases hjk : a_f j = a_f k
        · rw [hjk] at hm ⊢; linarith
        · exact (affine_dom_of_lt hjk rfl hm (hsep j hjk)).1
      · exact (affine_dom_of_lt hj rfl hm (hsep j hj)).2
    by_cases hyl : y ≤ xMin
    · let m := xMin - 1
      obtain ⟨k, _, hk⟩ := Optimization.exists_maxAffineEval_eq Finset.univ hneU a_f b_f m
      have hx₀_ge (j : Fin n) (hj : a_f j ≠ a_f k) :
          xMin ≤ (b_f k - b_f j) / (a_f j - a_f k) :=
        Finset.min'_le X _ (hcross k j (Ne.symm hj))
      have h1 := hdom m xMin k hk fun j hj ↦ Or.inl ⟨by linarith [hx₀_ge j hj], hx₀_ge j hj⟩
      have hak0 : a_f k = 0 := by
        obtain ⟨j₀, hj₀⟩ := exists_slope_zero_of_isMonoConvexPWL hn ha_f hnn
        by_cases hjk : a_f j₀ = a_f k; · exact hjk.symm.trans hj₀
        · exact le_antisymm (hj₀ ▸ (h1.2 j₀ hjk).1 (by linarith [hx₀_ge j₀ hjk])) (ha_f k)
      have hxMin_le := (hXle xMin (Finset.min'_mem X hX)).trans h1.1
      have hfk_y := Optimization.le_maxAffineEval_of_mem hneU a_f b_f y (Finset.mem_univ k)
      rw [hak0, zero_mul, zero_add] at hxMin_le hfk_y; nlinarith
    · by_cases hyr : xMax ≤ y
      · let m := xMax + 1
        obtain ⟨k, _, hk⟩ := Optimization.exists_maxAffineEval_eq Finset.univ hneU a_f b_f m
        have hx₀_le (j : Fin n) (hj : a_f j ≠ a_f k) :
            (b_f k - b_f j) / (a_f j - a_f k) ≤ xMax :=
          Finset.le_max' X _ (hcross k j (Ne.symm hj))
        have h1 := hdom m xMax k hk fun j hj ↦ Or.inr ⟨by linarith [hx₀_le j hj], hx₀_le j hj⟩
        have hM_le : M ≤ a_f k := Finset.sup'_le hneU a_f fun j _ ↦ by
          by_cases hjk : a_f j = a_f k; · exact hjk.le
          · exact (h1.2 j hjk).2 (by linarith [hx₀_le j hjk])
        have hxMax_le := (hXle xMax (Finset.max'_mem X hX)).trans h1.1
        have hfk_y := Optimization.le_maxAffineEval_of_mem hneU a_f b_f y (Finset.mem_univ k)
        nlinarith [haM, hM_le, hyr]
      · have hlt1 : xMin < y := lt_of_not_ge hyl; have hlt2 : y < xMax := lt_of_not_ge hyr
        let XL := X.filter (· ≤ y); let XR := X.filter (y < ·)
        have hXL : XL.Nonempty := ⟨xMin, Finset.mem_filter.mpr ⟨Finset.min'_mem X hX, hlt1.le⟩⟩
        have hXR : XR.Nonempty := ⟨xMax, Finset.mem_filter.mpr ⟨Finset.max'_mem X hX, hlt2⟩⟩
        let u := XL.max' hXL; let v := XR.min' hXR
        have huX : u ∈ X := (Finset.mem_filter.mp (Finset.max'_mem XL hXL)).1
        have hu_le : u ≤ y := (Finset.mem_filter.mp (Finset.max'_mem XL hXL)).2
        have hvX : v ∈ X := (Finset.mem_filter.mp (Finset.min'_mem XR hXR)).1
        have hlt_v : y < v := (Finset.mem_filter.mp (Finset.min'_mem XR hXR)).2
        have huv : u < v := hu_le.trans_lt hlt_v
        let m := (u + v) / 2
        obtain ⟨k, _, hk⟩ := Optimization.exists_maxAffineEval_eq Finset.univ hneU a_f b_f m
        have hsep (z : ℝ) (hz : u ≤ z ∧ z ≤ v) (j : Fin n) (hj : a_f j ≠ a_f k) :
            let x₀ := (b_f k - b_f j) / (a_f j - a_f k)
            (m < x₀ ∧ z ≤ x₀) ∨ (x₀ < m ∧ x₀ ≤ z) := by
          let x₀ := (b_f k - b_f j) / (a_f j - a_f k)
          have hx₀_mem : x₀ ∈ X := hcross k j (Ne.symm hj)
          by_cases hxy : x₀ ≤ y
          · have hxu : x₀ ≤ u := Finset.le_max' XL x₀ (Finset.mem_filter.mpr ⟨hx₀_mem, hxy⟩)
            exact Or.inr ⟨hxu.trans_lt (by dsimp [m]; linarith), hxu.trans hz.1⟩
          · have hvx : v ≤ x₀ := Finset.min'_le XR x₀ (Finset.mem_filter.mpr
              ⟨hx₀_mem, lt_of_not_ge hxy⟩)
            exact Or.inl ⟨(by dsimp [m]; linarith : m < v).trans_le hvx, hz.2.trans hvx⟩
        have hfu := (hXle u huX).trans (hdom m u k hk (hsep u ⟨le_rfl, huv.le⟩)).1
        have hfv := (hXle v hvX).trans (hdom m v k hk (hsep v ⟨huv.le, le_rfl⟩)).1
        have hfk_y := Optimization.le_maxAffineEval_of_mem hneU a_f b_f y (Finset.mem_univ k)
        have h1 : 0 ≤ v - y := sub_nonneg.mpr hlt_v.le; have h2 : 0 ≤ y - u := sub_nonneg.mpr hu_le
        have hlin : (v - u) * (a * y + b) ≤ (v - u) * (a_f k * y + b_f k) := by nlinarith
        exact (le_of_mul_le_mul_left hlin (sub_pos.mpr huv)).trans hfk_y

theorem isMonoConvexPWL_convexLowerMeet {f₁ f₂ : ℝ → ℝ} (hf₁ : Optimization.IsMonoConvexPWL f₁)
    (hf₂ : Optimization.IsMonoConvexPWL f₂) :
    Optimization.IsMonoConvexPWL (Optimization.convexLowerMeet f₁ f₂) := by
  classical
  obtain ⟨hnn₁, n₁, hn₁, a₁, b₁, ha₁, hf₁_eq⟩ := Optimization.isMonoConvexPWL_iff.mp hf₁
  obtain ⟨hnn₂, n₂, hn₂, a₂, b₂, ha₂, hf₂_eq⟩ := Optimization.isMonoConvexPWL_iff.mp hf₂
  let hneU₁ : (Finset.univ : Finset (Fin n₁)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₁⟩⟩
  let hneU₂ : (Finset.univ : Finset (Fin n₂)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₂⟩⟩
  let cross₁ : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image fun ij : Fin n₁ × Fin n₁ ↦
    if a₁ ij.1 = a₁ ij.2 then 0 else (b₁ ij.1 - b₁ ij.2) / (a₁ ij.2 - a₁ ij.1)
  let cross₂ : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image fun ij : Fin n₂ × Fin n₂ ↦
    if a₂ ij.1 = a₂ ij.2 then 0 else (b₂ ij.1 - b₂ ij.2) / (a₂ ij.2 - a₂ ij.1)
  let X : Finset ℝ := insert 0 (cross₁ ∪ cross₂)
  have hX : X.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  have hcross₁ (i j : Fin n₁) (hij : a₁ i ≠ a₁ j) : (b₁ i - b₁ j) / (a₁ j - a₁ i) ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, by simp [hij]⟩))
  have hcross₂ (i j : Fin n₂) (hij : a₂ i ≠ a₂ j) : (b₂ i - b₂ j) / (a₂ j - a₂ i) ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, by simp [hij]⟩))
  have hf₁_eq' : Optimization.maxAffineEval Finset.univ hneU₁ a₁ b₁ = f₁ :=
    funext fun x ↦ (hf₁_eq x).symm
  have hf₂_eq' : Optimization.maxAffineEval Finset.univ hneU₂ a₂ b₂ = f₂ :=
    funext fun x ↦ (hf₂_eq x).symm
  let M : ℝ := min (Finset.univ.sup' hneU₁ a₁) (Finset.univ.sup' hneU₂ a₂)
  have hM_nonneg : 0 ≤ M := le_min ((ha₁ ⟨0, hn₁⟩).trans (Finset.le_sup' a₁ (Finset.mem_univ _)))
    ((ha₂ ⟨0, hn₂⟩).trans (Finset.le_sup' a₂ (Finset.mem_univ _)))
  let c : ℝ → ℝ := fun p ↦ min (f₁ p) (f₂ p)
  let bOpt : ℝ → ℝ := fun a ↦ X.inf' hX (fun p ↦ c p - p * a)
  have hmin_iff (a b : ℝ) : (∀ y : ℝ, a * y + b ≤ min (f₁ y) (f₂ y)) ↔
      0 ≤ a ∧ a ≤ M ∧ b ≤ bOpt a := by
    have h1 := maxAffineEval_minorant_iff_finset hn₁ ha₁ (fun x ↦ hf₁_eq' ▸ hnn₁ x) hX hcross₁ a b
    have h2 := maxAffineEval_minorant_iff_finset hn₂ ha₂ (fun x ↦ hf₂_eq' ▸ hnn₂ x) hX hcross₂ a b
    simp_rw [hf₁_eq', hf₂_eq'] at h1 h2
    refine ⟨fun hall ↦ ?_, fun ⟨ha0, haM, hb⟩ y ↦ ?_⟩
    · have h1m := h1.mp fun y ↦ (hall y).trans (min_le_left _ _)
      have h2m := h2.mp fun y ↦ (hall y).trans (min_le_right _ _)
      refine ⟨h1m.1, le_min h1m.2.1 h2m.2.1, (Finset.le_inf'_iff _ _).mpr fun p hp ↦ ?_⟩
      linarith [le_min (h1m.2.2 p hp) (h2m.2.2 p hp)]
    · have hb_X : ∀ p ∈ X, a * p + b ≤ min (f₁ p) (f₂ p) := fun p hp ↦ by
        have := hb.trans (Finset.inf'_le (fun r ↦ c r - r * a) hp); linarith
      exact le_min (h1.mpr ⟨ha0, haM.trans (min_le_left _ _), fun p hp ↦ (hb_X p hp).trans
        (min_le_left _ _)⟩ y) (h2.mpr ⟨ha0, haM.trans (min_le_right _ _), fun p hp ↦
        (hb_X p hp).trans (min_le_right _ _)⟩ y)
  let crossA : Finset ℝ := ((X ×ˢ X).image fun pq : ℝ × ℝ ↦
    if pq.1 = pq.2 then 0 else (c pq.1 - c pq.2) / (pq.1 - pq.2)).filter (fun a ↦ 0 ≤ a ∧ a ≤ M)
  let A : Finset ℝ := insert 0 (insert M crossA)
  have hA : A.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  have hA_Icc (a : ℝ) (ha : a ∈ A) : 0 ≤ a ∧ a ≤ M := by
    rcases Finset.mem_insert.mp ha with rfl | ha; · exact ⟨le_rfl, hM_nonneg⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha; · exact ⟨hM_nonneg, le_rfl⟩
      · exact (Finset.mem_filter.mp ha).2
  have hmeet_eq (x : ℝ) :
      Optimization.convexLowerMeet f₁ f₂ x = A.sup' hA (fun a ↦ a * x + bOpt a) := by
    refine le_antisymm ?_ (Finset.sup'_le hA (fun a ↦ a * x + bOpt a) fun a ha ↦
      Optimization.le_convexLowerMeet_of_affine_minorant
        ((hmin_iff a (bOpt a)).mpr ⟨(hA_Icc a ha).1, (hA_Icc a ha).2, le_rfl⟩) x)
    rw [Optimization.convexLowerMeet_apply]
    refine csSup_le ⟨0, 0, 0, fun y ↦ by simp [hnn₁ y, hnn₂ y], by ring⟩ ?_
    rintro _ ⟨a, b, hab, rfl⟩
    obtain ⟨ha0, haM, hb⟩ := (hmin_iff a b).mp hab
    refine (show a * x + b ≤ a * x + bOpt a by linarith).trans ?_
    by_cases haA : a ∈ A; · exact Finset.le_sup' (fun a' ↦ a' * x + bOpt a') haA
    · have h0A : (0 : ℝ) ∈ A := Finset.mem_insert_self 0 _
      have hMA : M ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self M _)
      let AL := A.filter (· ≤ a); let AR := A.filter (a < ·)
      have hAL : AL.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0A, ha0⟩⟩
      have hAR : AR.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hMA, lt_of_le_of_ne haM (by grind)⟩⟩
      let u := AL.max' hAL; let v := AR.min' hAR
      have huA : u ∈ A := (Finset.mem_filter.mp (Finset.max'_mem AL hAL)).1
      have hu_le : u ≤ a := (Finset.mem_filter.mp (Finset.max'_mem AL hAL)).2
      have hvA : v ∈ A := (Finset.mem_filter.mp (Finset.min'_mem AR hAR)).1
      have hlt_v : a < v := (Finset.mem_filter.mp (Finset.min'_mem AR hAR)).2
      have huv : u < v := hu_le.trans_lt hlt_v
      let m := (u + v) / 2
      obtain ⟨p, hpX, hp⟩ := Finset.exists_min_image X (fun r ↦ c r - r * m) hX
      have hbp (z : ℝ) (hz : u ≤ z ∧ z ≤ v) : bOpt z = c p - p * z := by
        refine le_antisymm (Finset.inf'_le (fun r ↦ c r - r * z) hpX)
          ((Finset.le_inf'_iff _ _).mpr fun q hqX ↦ ?_)
        by_cases hpq : p = q; · subst hpq; rfl
        · let a₀ := (c p - c q) / (p - q)
          have hnot : ¬ (u < a₀ ∧ a₀ < v) := by
            rintro ⟨hu_lt, hv_gt⟩
            have ha₀_A : a₀ ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
                ⟨hpX, hqX⟩, by dsimp [a₀]; simp [hpq]⟩, (hA_Icc u huA).1.trans hu_lt.le,
                hv_gt.le.trans (hA_Icc v hvA).2⟩))
            by_cases ha₀a : a₀ ≤ a
            · exact absurd (Finset.le_max' AL a₀ (Finset.mem_filter.mpr ⟨ha₀_A, ha₀a⟩))
                (by linarith)
            · exact absurd (Finset.min'_le AR a₀ (Finset.mem_filter.mpr
                ⟨ha₀_A, lt_of_not_ge ha₀a⟩)) (by linarith)
          have ha₀_eq : (p - q) * a₀ = c p - c q := mul_div_cancel₀ _ (sub_ne_zero.mpr hpq)
          have hdiff (w : ℝ) : (c p - p * w) - (c q - q * w) = (p - q) * (a₀ - w) := by
            linarith [ha₀_eq]
          have hpm : (p - q) * (a₀ - m) ≤ 0 := by linarith [hdiff m, hp q hqX]
          rcases not_and_or.mp hnot with hle | hge
          · have hsub := nonneg_of_mul_nonpos_left hpm (by dsimp [m]; linarith)
            linarith [hdiff z,
              mul_nonpos_of_nonneg_of_nonpos hsub (by linarith [hz.1] : a₀ - z ≤ 0)]
          · have hsub := nonpos_of_mul_nonpos_left hpm (by dsimp [m]; linarith)
            linarith [hdiff z,
              mul_nonpos_of_nonpos_of_nonneg hsub (by linarith [hz.2] : 0 ≤ a₀ - z)]
      have hbu := hbp u ⟨le_rfl, huv.le⟩; have hbv := hbp v ⟨huv.le, le_rfl⟩
      have hba := hbp a ⟨hu_le, hlt_v.le⟩
      have hlin : a * x + bOpt a ≤ max (u * x + bOpt u) (v * x + bOpt v) := by
        rw [hbu, hbv, hba, le_max_iff]
        by_cases hx : p ≤ x; · right; nlinarith [hlt_v]
        · left; nlinarith [le_of_not_ge hx, hu_le]
      exact hlin.trans (max_le (Finset.le_sup' (fun a' ↦ a' * x + bOpt a') huA)
        (Finset.le_sup' (fun a' ↦ a' * x + bOpt a') hvA))
  let e : Fin A.card ≃ A := A.equivFin.symm
  rw [Optimization.isMonoConvexPWL_iff]
  refine ⟨Optimization.convexLowerMeet_nonneg hnn₁ hnn₂, A.card, Finset.card_pos.mpr hA,
    fun k ↦ (e k).1, fun k ↦ bOpt (e k).1, fun k ↦ (hA_Icc _ (e k).2).1, fun x ↦ ?_⟩
  rw [hmeet_eq x, Optimization.maxAffineEval_apply]
  refine le_antisymm (Finset.sup'_le hA _ fun a ha ↦ ?_)
    (Finset.sup'_le (Finset.univ_nonempty_iff.mpr ⟨⟨0, Finset.card_pos.mpr hA⟩⟩) _ fun k _ ↦
      Finset.le_sup' (fun a ↦ a * x + bOpt a) (e k).2)
  simpa only [e.apply_symm_apply] using Finset.le_sup'
    (fun i : Fin A.card ↦ (e i).1 * x + bOpt (e i).1) (Finset.mem_univ (e.symm ⟨a, ha⟩))

private abbrev ConvexBR (Scen : Type*) :=
  { q : BackwardResource Scen // ∀ s : Scen, Optimization.IsMonoConvexPWL (q.delayFn s) }
private noncomputable instance instSemilatticeInfConvexBR {Scen : Type*} :
    SemilatticeInf (ConvexBR Scen) where
  toPartialOrder := inferInstance
  inf c₁ c₂ := ⟨backwardMeet Optimization.convexLowerMeet c₁.1 c₂.1, fun s ↦
    isMonoConvexPWL_convexLowerMeet (c₁.2 s) (c₂.2 s)⟩
  inf_le_left c₁ c₂ := backwardMeet_le_left fun s ↦
    Optimization.convexLowerMeet_le_left (c₁.2 s).nonneg (c₂.2 s).nonneg
  inf_le_right c₁ c₂ := backwardMeet_le_right fun s ↦
    Optimization.convexLowerMeet_le_right (c₁.2 s).nonneg (c₂.2 s).nonneg
  le_inf c _ _ h₁ h₂ := ⟨fun s ↦
    Optimization.le_convexLowerMeet_of_convexOn (c.2 s).convexOn (h₁.1 s) (h₂.1 s),
    by simp [h₁.2.1, h₂.2.1], by simp [h₁.2.2, h₂.2.2]⟩
private lemma val_inf_convexBR {Scen : Type*} (c₁ c₂ : ConvexBR Scen) :
    (c₁ ⊓ c₂).1 = backwardMeet Optimization.convexLowerMeet c₁.1 c₂.1 := by
  change (instSemilatticeInfConvexBR.inf c₁ c₂).1 = _; unfold instSemilatticeInfConvexBR; rfl
private def sinkConvexBR {Scen : Type*} : ConvexBR Scen :=
  ⟨sinkBackwardResource, fun _ ↦ Optimization.isMonoConvexPWL_const le_rfl⟩
private noncomputable def convexBackwardExtend {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
    (u v : ConnVertex V) (c : ConvexBR Scen) : ConvexBR Scen :=
  ⟨backwardExtend S legCost connCost cDelay ε lam i u v c.1, fun s ↦
    isMonoConvexPWL_backwardExtend S legCost connCost cDelay ε lam i u v c.2 s⟩

private lemma wf_revAdj {W : Type*} [Finite W] {G : Digraph W} (hG : G.IsAcyclic) :
    WellFounded (fun w v : W ↦ G.Adj v w) := by
  have : IsTrans W (flip (Relation.TransGen G.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (Relation.TransGen G.Adj)) := ⟨hG⟩
  exact Subrelation.wf (fun {_ _} h ↦ Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl (flip (Relation.TransGen G.Adj)))

section GenBackward
variable {W R : Type*} [Fintype W] [SemilatticeInf R]
  (G : Digraph W) (hG : G.IsAcyclic) (sink : W) (sinkVal : R) (extArc : W → W → R → R)

private noncomputable def genBackwardWT : W → WithTop R :=
  (wf_revAdj hG).fix fun v rec ↦
    @ite _ (v = sink) (Classical.propDecidable _) ↑sinkVal (univ.inf fun w ↦
      @dite _ (G.Adj v w) (Classical.propDecidable _)
        (fun h ↦ (rec w h).map (extArc v w)) (fun _ ↦ ⊤))
private lemma genBackwardWT_sink : genBackwardWT G hG sink sinkVal extArc sink = ↑sinkVal := by
  classical rw [genBackwardWT, WellFounded.fix_eq]; simp
private lemma genBackwardWT_of_ne {v : W} (hv : v ≠ sink) :
    genBackwardWT G hG sink sinkVal extArc v = univ.inf fun w ↦
      @ite _ (G.Adj v w) (Classical.propDecidable _)
        ((genBackwardWT G hG sink sinkVal extArc w).map (extArc v w)) ⊤ := by
  classical rw [genBackwardWT, WellFounded.fix_eq]; simp only [hv, ↓reduceIte]
  exact Finset.inf_congr rfl fun w _ ↦ by by_cases h : G.Adj v w <;> simp [h]

/-- Canonical order-independent generalized dynamic program on a finite acyclic digraph `G`
(eq. (25), `main.tex:551–556`). -/
noncomputable def genBackwardBound (v : W) : Option R :=
  WithTop.recTopCoe none some (genBackwardWT G hG sink sinkVal extArc v)
@[simp] theorem genBackwardBound_sink :
    genBackwardBound G hG sink sinkVal extArc sink = some sinkVal := by
  simp [genBackwardBound, genBackwardWT_sink]

theorem genBackwardBound_le_of_adj {v w : W} (hv : v ≠ sink) (hadj : G.Adj v w) {rw : R}
    (hw : genBackwardBound G hG sink sinkVal extArc w = some rw) :
    ∃ rv : R, genBackwardBound G hG sink sinkVal extArc v = some rv ∧ rv ≤ extArc v w rw := by
  classical
  have hw_wt : genBackwardWT G hG sink sinkVal extArc w = ↑rw := by
    revert hw; unfold genBackwardBound
    cases genBackwardWT G hG sink sinkVal extArc w using WithTop.recTopCoe <;> simp
  have hle : genBackwardWT G hG sink sinkVal extArc v ≤ ↑(extArc v w rw) := by
    rw [genBackwardWT_of_ne G hG sink sinkVal extArc hv]
    exact (Finset.inf_le (Finset.mem_univ w)).trans (by simp [hadj, hw_wt])
  unfold genBackwardBound
  cases hwt : genBackwardWT G hG sink sinkVal extArc v using WithTop.recTopCoe with
  | top => rw [hwt] at hle; exact absurd hle (by simp)
  | coe rv => rw [hwt] at hle; exact ⟨rv, by simp, WithTop.coe_le_coe.mp hle⟩

theorem genBackwardBound_singleton_of_ne {v w₀ : W} (hv : v ≠ sink) (hadj : G.Adj v w₀)
    (huniq : ∀ w : W, G.Adj v w → w = w₀) {rw : R}
    (hw : genBackwardBound G hG sink sinkVal extArc w₀ = some rw) :
    genBackwardBound G hG sink sinkVal extArc v = some (extArc v w₀ rw) := by
  classical
  have hw_wt : genBackwardWT G hG sink sinkVal extArc w₀ = ↑rw := by
    revert hw; unfold genBackwardBound
    cases genBackwardWT G hG sink sinkVal extArc w₀ using WithTop.recTopCoe <;> simp
  have hv_wt : genBackwardWT G hG sink sinkVal extArc v = ↑(extArc v w₀ rw) := by
    rw [genBackwardWT_of_ne G hG sink sinkVal extArc hv]
    refine le_antisymm ((Finset.inf_le (Finset.mem_univ w₀)).trans (by simp [hadj, hw_wt]))
      (Finset.le_inf fun w _ ↦ ?_)
    by_cases hvw : G.Adj v w
    · rw [huniq w hvw]; simp [hadj, hw_wt]
    · simp [hvw]
  simp [genBackwardBound, hv_wt]
end GenBackward

private def WTMatch {R₁ R₂ : Type*} (Rel : R₁ → R₂ → Prop) (x₁ : WithTop R₁) (x₂ : WithTop R₂) :
    Prop := (x₁ = ⊤ ∧ x₂ = ⊤) ∨ ∃ (r₁ : R₁) (r₂ : R₂), x₁ = ↑r₁ ∧ x₂ = ↑r₂ ∧ Rel r₁ r₂

private lemma genBackwardWT_rel {W R₁ R₂ : Type*} [Fintype W]
    [SemilatticeInf R₁] [SemilatticeInf R₂] (G : Digraph W) (hG : G.IsAcyclic) (sink : W)
    (s₁ : R₁) (ext₁ : W → W → R₁ → R₁) (s₂ : R₂) (ext₂ : W → W → R₂ → R₂)
    (Rel : R₁ → R₂ → Prop) (hsink : Rel s₁ s₂)
    (hext : ∀ v w r₁ r₂, G.Adj v w → Rel r₁ r₂ → Rel (ext₁ v w r₁) (ext₂ v w r₂))
    (hinf : ∀ a₁ b₁ a₂ b₂, Rel a₁ a₂ → Rel b₁ b₂ → Rel (a₁ ⊓ b₁) (a₂ ⊓ b₂)) (v : W) :
    WTMatch Rel (genBackwardWT G hG sink s₁ ext₁ v) (genBackwardWT G hG sink s₂ ext₂ v) := by
  classical
  refine @WellFounded.induction W _ (wf_revAdj hG)
    (fun u ↦ WTMatch Rel (genBackwardWT G hG sink s₁ ext₁ u)
      (genBackwardWT G hG sink s₂ ext₂ u)) v fun u ih ↦ ?_
  by_cases hu : u = sink
  · subst hu; exact Or.inr ⟨s₁, s₂, genBackwardWT_sink _ _ _ _ _, genBackwardWT_sink _ _ _ _ _,
      hsink⟩
  · rw [genBackwardWT_of_ne G hG sink s₁ ext₁ hu, genBackwardWT_of_ne G hG sink s₂ ext₂ hu]
    suffices ∀ t : Finset W, WTMatch Rel
        (t.inf fun w ↦ @ite _ (G.Adj u w) (Classical.propDecidable _)
          ((genBackwardWT G hG sink s₁ ext₁ w).map (ext₁ u w)) ⊤)
        (t.inf fun w ↦ @ite _ (G.Adj u w) (Classical.propDecidable _)
          ((genBackwardWT G hG sink s₂ ext₂ w).map (ext₂ u w)) ⊤) from this univ
    intro t; induction t using Finset.induction_on with
    | empty => exact Or.inl ⟨rfl, rfl⟩
    | insert w t _ iht =>
      rw [Finset.inf_insert, Finset.inf_insert]
      by_cases huw : G.Adj u w
      · simp only [huw, ↓reduceIte]
        rcases ih w huw with ⟨h₁, h₂⟩ | ⟨r₁, r₂, h₁, h₂, hr⟩
        · simp only [h₁, h₂, WithTop.map_top, top_inf_eq]; exact iht
        · simp only [h₁, h₂, WithTop.map_coe]
          rcases iht with ⟨ht₁, ht₂⟩ | ⟨b₁, b₂, ht₁, ht₂, hb⟩
          · exact Or.inr ⟨_, _, by simp [ht₁], by simp [ht₂], hext u w r₁ r₂ huw hr⟩
          · exact Or.inr ⟨_, _, by rw [ht₁, WithTop.coe_inf], by rw [ht₂, WithTop.coe_inf],
              hinf _ _ _ _ (hext u w r₁ r₂ huw hr) hb⟩
      · simp only [huw, ↓reduceIte, top_inf_eq]; exact iht

section BackwardBounds
variable {I V K Scen : Type*} [Fintype V] (S : ActivitySchedule I V K)
  (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
  (cDelay : DelayCostFunction) (ε : V → Scen → ℝ)

/-- Backward resource lower bound `b_v` solving eq. (25) under `pwlMinMeet` (eq. (27)). -/
noncomputable def backwardBoundMin (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) : ConnVertex V → Option (BackwardResource Scen) :=
  genBackwardBound G hG .sink sinkBackwardResource
    (backwardExtend S legCost connCost cDelay ε lam i)

/-- Backward resource lower bound `b_v` solving eq. (25) under `Optimization.convexLowerMeet`. -/
noncomputable def backwardBoundConvex (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) (v : ConnVertex V) : Option (BackwardResource Scen) :=
  (genBackwardBound G hG .sink sinkConvexBR
    (convexBackwardExtend S legCost connCost cDelay ε lam i) v).map Subtype.val
@[simp] theorem backwardBoundMin_sink (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) :
    backwardBoundMin S legCost connCost cDelay ε lam i hG .sink = some sinkBackwardResource :=
  genBackwardBound_sink _ hG .sink _ _
@[simp] theorem backwardBoundConvex_sink (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) :
    backwardBoundConvex S legCost connCost cDelay ε lam i hG .sink = some sinkBackwardResource := by
  simp [backwardBoundConvex, sinkConvexBR]

/-- Every backward bound returned by `backwardBoundConvex` has nonnegative monotone convex
piecewise-linear delay functions (`main.tex:549, 586–588`). -/
theorem isMonoConvexPWL_backwardBoundConvex (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) {v : ConnVertex V} {bc : BackwardResource Scen}
    (hbc : backwardBoundConvex S legCost connCost cDelay ε lam i hG v = some bc) (s : Scen) :
    Optimization.IsMonoConvexPWL (bc.delayFn s) := by
  rw [backwardBoundConvex, Option.map_eq_some_iff] at hbc
  rcases hbc with ⟨c, _, rfl⟩
  exact c.2 s

/-- Convex lower envelope bounds minorize pointwise-minimum bounds (`main.tex:586–588`). -/
theorem backwardBoundConvex_le_backwardBoundMin (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) (v : ConnVertex V) :
    (backwardBoundConvex S legCost connCost cDelay ε lam i hG v = none ∧
        backwardBoundMin S legCost connCost cDelay ε lam i hG v = none) ∨
      ∃ bc bm : BackwardResource Scen,
        backwardBoundConvex S legCost connCost cDelay ε lam i hG v = some bc ∧
          backwardBoundMin S legCost connCost cDelay ε lam i hG v = some bm ∧ bc ≤ bm := by
  have hrel := genBackwardWT_rel G hG .sink sinkConvexBR
    (convexBackwardExtend S legCost connCost cDelay ε lam i)
    sinkBackwardResource (backwardExtend S legCost connCost cDelay ε lam i)
    (fun c m ↦ c.1 ≤ m) (by simp [sinkConvexBR])
    (fun u w _ _ _ h ↦ backwardExtend_mono S legCost connCost cDelay ε lam i u w h)
    (fun a₁ b₁ a₂ b₂ ha hb ↦ (show (a₁ ⊓ b₁).1 ≤ a₁.1 ⊓ b₁.1 by
      rw [val_inf_convexBR, BackwardResource.inf_eq_backwardMeet, BackwardResource.le_iff]
      exact ⟨fun s x ↦ Optimization.convexLowerMeet_le_min (a₁.2 s).nonneg (b₁.2 s).nonneg x,
        by simp, by simp⟩).trans (inf_le_inf ha hb)) v
  unfold backwardBoundConvex backwardBoundMin genBackwardBound
  rcases hrel with ⟨h₁, h₂⟩ | ⟨c, m, h₁, h₂, hcm⟩
  · exact Or.inl ⟨by simp [h₁], by simp [h₂]⟩
  · exact Or.inr ⟨c.1, m, by simp [h₁], by simp [h₂], hcm⟩

private lemma prop2_backwardBoundMin_aux (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) :
    ∀ (n : ℕ) {v : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom v .sink), p.length = n →
      ∃ bv : BackwardResource Scen,
        backwardBoundMin S legCost connCost cDelay ε lam i hG v = some bv ∧
          bv ≤ walkBackwardResource S legCost connCost cDelay ε lam i p
  | 0, _, p, hlen => by
    rcases arrowWalk_head_decomp p with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _⟩
    · exact ⟨sinkBackwardResource, backwardBoundMin_sink _ _ _ _ _ _ _ hG,
        by simp [walkBackwardResource_nil]⟩
    · omega
  | n + 1, v, p, hlen => by
    by_cases hv : v = .sink
    · subst hv
      have h0 := (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hG) .sink p; omega
    · rcases arrowWalk_head_decomp p with ⟨rfl, _⟩ | ⟨w, e, p', rfl, hp⟩
      · exact (hv rfl).elim
      · obtain ⟨bw, hbw, hle_w⟩ :=
          prop2_backwardBoundMin_aux lam i hG n p' (Nat.succ.inj (hp.symm.trans hlen))
        obtain ⟨bv, hbv, hle_v⟩ := genBackwardBound_le_of_adj G hG .sink sinkBackwardResource
          (backwardExtend S legCost connCost cDelay ε lam i) hv e.down hbw
        refine ⟨bv, hbv, hle_v.trans ?_⟩; rw [walkBackwardResource_prepend]
        exact backwardExtend_mono S legCost connCost cDelay ε lam i v w hle_w

/-- **Proposition 2 (pointwise-minimum meet)** (`main.tex:558–560, 582`). -/
theorem prop2_backwardBoundMin_le (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) {v : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom v .sink) :
    ∃ bv : BackwardResource Scen,
      backwardBoundMin S legCost connCost cDelay ε lam i hG v = some bv ∧
        bv ≤ walkBackwardResource S legCost connCost cDelay ε lam i p :=
  prop2_backwardBoundMin_aux S legCost connCost cDelay ε lam i hG p.length p rfl

/-- **Proposition 2 (convex lower envelope meet)** (`main.tex:558–560, 586–588`). -/
theorem prop2_backwardBoundConvex_le (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) {v : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom v .sink) :
    ∃ bc bm : BackwardResource Scen,
      backwardBoundConvex S legCost connCost cDelay ε lam i hG v = some bc ∧
        backwardBoundMin S legCost connCost cDelay ε lam i hG v = some bm ∧
        bc ≤ bm ∧ bc ≤ walkBackwardResource S legCost connCost cDelay ε lam i p := by
  obtain ⟨bm, hbm, hbm_le⟩ := prop2_backwardBoundMin_le S legCost connCost cDelay ε lam i hG p
  rcases backwardBoundConvex_le_backwardBoundMin S legCost connCost cDelay ε lam i hG v with
    ⟨_, hnone⟩ | ⟨bc, bm', hbc, hbm', hle⟩
  · simp [hbm] at hnone
  · rw [hbm] at hbm'; cases hbm'; exact ⟨bc, bm, hbc, hbm, hle, hle.trans hbm_le⟩

/-- **Remark 5** (`main.tex:563–567`): for any two dual vectors `lam₁, lam₂ : V → ℝ`, both
`backwardBoundMin` and `backwardBoundConvex` have identical `.isSome`, `.opCost`, and `.delayFn`. -/
theorem backwardBound_opCost_delayFn_indep_of_lam (lam₁ lam₂ : V → ℝ) (i : I)
    {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic) (v : ConnVertex V) :
    (backwardBoundMin S legCost connCost cDelay ε lam₁ i hG v).map BackwardResource.opCost =
        (backwardBoundMin S legCost connCost cDelay ε lam₂ i hG v).map BackwardResource.opCost ∧
      (backwardBoundMin S legCost connCost cDelay ε lam₁ i hG v).map BackwardResource.delayFn =
        (backwardBoundMin S legCost connCost cDelay ε lam₂ i hG v).map BackwardResource.delayFn ∧
      (backwardBoundConvex S legCost connCost cDelay ε lam₁ i hG v).map BackwardResource.opCost =
        (backwardBoundConvex S legCost connCost cDelay ε lam₂ i hG v).map BackwardResource.opCost ∧
      (backwardBoundConvex S legCost connCost cDelay ε lam₁ i hG v).map BackwardResource.delayFn =
        (backwardBoundConvex S legCost connCost cDelay ε lam₂ i hG v).map
          BackwardResource.delayFn := by
  have hmin := genBackwardWT_rel G hG .sink sinkBackwardResource
    (backwardExtend S legCost connCost cDelay ε lam₁ i)
    sinkBackwardResource (backwardExtend S legCost connCost cDelay ε lam₂ i)
    (fun q₁ q₂ ↦ q₁.opCost = q₂.opCost ∧ q₁.delayFn = q₂.delayFn) ⟨rfl, rfl⟩
    (fun u w _ _ _ ⟨hop, hfn⟩ ↦ ⟨by simp [hop], funext fun s ↦ funext fun x ↦ by simp [hfn]⟩)
    (fun a₁ b₁ a₂ b₂ ⟨hopA, hfnA⟩ ⟨hopB, hfnB⟩ ↦
      ⟨by simp [hopA, hopB], funext fun s ↦ by simp [hfnA, hfnB]⟩) v
  have hconv := genBackwardWT_rel G hG .sink sinkConvexBR
    (convexBackwardExtend S legCost connCost cDelay ε lam₁ i)
    sinkConvexBR (convexBackwardExtend S legCost connCost cDelay ε lam₂ i)
    (fun c₁ c₂ ↦ c₁.1.opCost = c₂.1.opCost ∧ c₁.1.delayFn = c₂.1.delayFn) ⟨rfl, rfl⟩
    (fun u w _ _ _ ⟨hop, hfn⟩ ↦ ⟨by simp [convexBackwardExtend, hop],
      funext fun s ↦ funext fun x ↦ by simp [convexBackwardExtend, hfn]⟩)
    (fun a₁ b₁ a₂ b₂ ⟨hopA, hfnA⟩ ⟨hopB, hfnB⟩ ↦
      ⟨by simp [val_inf_convexBR, hopA, hopB],
        funext fun s ↦ by simp [val_inf_convexBR, hfnA, hfnB]⟩) v
  unfold backwardBoundMin backwardBoundConvex genBackwardBound
  rcases hmin with ⟨hm₁, hm₂⟩ | ⟨q₁, q₂, hm₁, hm₂, hopM, hfnM⟩ <;>
    rcases hconv with ⟨hc₁, hc₂⟩ | ⟨c₁, c₂, hc₁, hc₂, hopC, hfnC⟩ <;> simp [*]
end BackwardBounds

/-! ### 3. Bidirectional Cost Function (§4.3.3) -/

/-- Bidirectional cost `C^fb(q_p, q_{p'}) ∈ ℝ ∪ {+∞}` (eq. (26), `main.tex:573–576`). -/
noncomputable def bidirectionalCost {V Scen : Type*} [Fintype Scen]
    (v₁ : ConnVertex V) (qf : ForwardResource Scen) (v₂ : ConnVertex V)
    (qb : Option (BackwardResource Scen)) : WithTop ℝ := by
  classical exact
    if v₁ = v₂ then match qb with
      | some b => ↑(qf.reducedCost + b.opCost +
          (∑ s : Scen, b.delayFn s (qf.propDelay s)) / (Fintype.card Scen : ℝ) - b.dualSum)
      | none => ⊤
    else ⊤
@[simp, grind =] theorem bidirectionalCost_same_some {V Scen : Type*} [Fintype Scen]
    (v : ConnVertex V) (qf : ForwardResource Scen) (b : BackwardResource Scen) :
    bidirectionalCost v qf v (some b) = ↑(qf.reducedCost + b.opCost +
      (∑ s : Scen, b.delayFn s (qf.propDelay s)) / (Fintype.card Scen : ℝ) - b.dualSum) := by
  classical simp [bidirectionalCost]
@[simp, grind =] theorem bidirectionalCost_same_none {V Scen : Type*} [Fintype Scen]
    (v : ConnVertex V) (qf : ForwardResource Scen) :
    bidirectionalCost v qf v none = ⊤ := by classical simp [bidirectionalCost]
@[simp] theorem bidirectionalCost_of_ne {V Scen : Type*} [Fintype Scen]
    {v₁ v₂ : ConnVertex V} (h : v₁ ≠ v₂) (qf : ForwardResource Scen)
    (qb : Option (BackwardResource Scen)) : bidirectionalCost v₁ qf v₂ qb = ⊤ :=
  show bidirectionalCost v₁ qf v₂ qb = ⊤ by classical simp [bidirectionalCost, h]

section BidirectionalProperties
variable {I V K Scen : Type*} [Fintype Scen] (S : ActivitySchedule I V K)
  (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
  (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
  {G : Digraph (ConnVertex V)}

/-- Exactness of `bidirectionalCost` on concatenated forward/backward walks (`main.tex:572–575`). -/
theorem bidirectionalCost_walk_eq {v : ConnVertex V} (p₁ : TauCeti.ArrowWalk G.AdjHom .source v)
    (p₂ : TauCeti.ArrowWalk G.AdjHom v .sink) :
    bidirectionalCost v (walkForwardResource S legCost connCost cDelay ε lam i p₁) v
        (some (walkBackwardResource S legCost connCost cDelay ε lam i p₂)) =
      ↑((walkForwardResource S legCost connCost cDelay ε lam i (p₁.comp p₂)).reducedCost) := by
  rw [bidirectionalCost_same_some, walkForwardResource_comp, walkForwardResourceFrom_reducedCost]
  simp only [walkBackwardResource_opCost, walkBackwardResource_delayFn,
    walkBackwardResource_dualSum]

/-- Lower-bound validity of `bidirectionalCost` under forward/backward dominance. -/
theorem bidirectionalCost_le_of_le {v : ConnVertex V} {qf : ForwardResource Scen}
    {b : BackwardResource Scen} (p₁ : TauCeti.ArrowWalk G.AdjHom .source v)
    (p₂ : TauCeti.ArrowWalk G.AdjHom v .sink)
    (hqf : qf ≤ walkForwardResource S legCost connCost cDelay ε lam i p₁)
    (hb : b ≤ walkBackwardResource S legCost connCost cDelay ε lam i p₂) :
    bidirectionalCost v qf v (some b) ≤
      ↑((walkForwardResource S legCost connCost cDelay ε lam i (p₁.comp p₂)).reducedCost) := by
  rw [← bidirectionalCost_walk_eq S legCost connCost cDelay ε lam i p₁ p₂,
    bidirectionalCost_same_some, bidirectionalCost_same_some]
  refine WithTop.coe_le_coe.mpr ?_
  rw [ForwardResource.le_iff] at hqf; rw [BackwardResource.le_iff] at hb
  have hsum : ∑ s : Scen, b.delayFn s (qf.propDelay s) ≤
      ∑ s : Scen, (walkBackwardResource S legCost connCost cDelay ε lam i p₂).delayFn s
        ((walkForwardResource S legCost connCost cDelay ε lam i p₁).propDelay s) := by
    refine Finset.sum_le_sum fun s _ ↦ (hb.1 s (qf.propDelay s)).trans ?_
    simp only [walkBackwardResource_delayFn]
    exact walkScenarioDelayCostFrom_mono S cDelay ε s p₂ (hqf.2 s)
  linarith [hqf.1, hb.2.1, hb.2.2,
    div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Fintype.card Scen))]
end BidirectionalProperties

/-! ### 4. Literal Eq. (22) Delay-Propagation Discrepancy Counterexample -/

/-- Literal delay-propagation formula `h_a(x) = ε_{u, s} + max(x - ω_{u, v}, 0)` printed in
eq. (22) (`main.tex:518`), placing `ε_{u, s}` outside `max(·, 0)`. -/
def literalEq22PropDelay {I V K Scen : Type*} (S : ActivitySchedule I V K) (ε : V → Scen → ℝ)
    (s : Scen) (u v : ConnVertex V) (x : ℝ) : ℝ :=
  match u, v with | .act u₀, .act v₀ => ε u₀ s + max (x - S.slack u₀ v₀) 0 | _, _ => 0

@[simp] theorem literalEq22PropDelay_act_act {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (ε : V → Scen → ℝ) (s : Scen) (u₀ v₀ : V) (x : ℝ) :
    literalEq22PropDelay S ε s (.act u₀) (.act v₀) x = ε u₀ s + max (x - S.slack u₀ v₀) 0 := by rfl
@[simp] theorem literalEq22PropDelay_act_sink {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (ε : V → Scen → ℝ) (s : Scen) (u₀ : V) (x : ℝ) :
    literalEq22PropDelay S ε s (.act u₀) .sink x = 0 := by rfl
@[simp] theorem literalEq22PropDelay_source {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (ε : V → Scen → ℝ) (s : Scen) (v : ConnVertex V) (x : ℝ) :
    literalEq22PropDelay S ε s .source v x = 0 := by rfl

/-- Backward extension substituting `literalEq22PropDelay` for `arcPropDelay` (`main.tex:510–518`).
-/
noncomputable def literalEq22BackwardExtend {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
    (u v : ConnVertex V) (q : BackwardResource Scen) : BackwardResource Scen :=
  ⟨q.opCost + arcOperationalCost S legCost connCost i u v,
    fun s x ↦ vertexScenarioDelayCost S cDelay ε s u x +
      q.delayFn s (literalEq22PropDelay S ε s u v x),
    q.dualSum + actLegDual S lam u⟩

@[simp] theorem literalEq22BackwardExtend_opCost {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
    (u v : ConnVertex V) (q : BackwardResource Scen) :
    (literalEq22BackwardExtend S legCost connCost cDelay ε lam i u v q).opCost =
      q.opCost + arcOperationalCost S legCost connCost i u v := by rfl
@[simp] theorem literalEq22BackwardExtend_delayFn {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
    (u v : ConnVertex V) (q : BackwardResource Scen) (s : Scen) (x : ℝ) :
    (literalEq22BackwardExtend S legCost connCost cDelay ε lam i u v q).delayFn s x =
      vertexScenarioDelayCost S cDelay ε s u x +
        q.delayFn s (literalEq22PropDelay S ε s u v x) := by rfl
@[simp] theorem literalEq22BackwardExtend_dualSum {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
    (u v : ConnVertex V) (q : BackwardResource Scen) :
    (literalEq22BackwardExtend S legCost connCost cDelay ε lam i u v q).dualSum =
      q.dualSum + actLegDual S lam u := by rfl

/-- Generalized backward bound using `literalEq22BackwardExtend` in eq. (25). -/
noncomputable def literalEq22BackwardBoundMin {I V K Scen : Type*} [Fintype V]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) : ConnVertex V → Option (BackwardResource Scen) :=
  genBackwardBound G hG .sink sinkBackwardResource
    (literalEq22BackwardExtend S legCost connCost cDelay ε lam i)

theorem literalEq22BackwardBoundMin_def {I V K Scen : Type*} [Fintype V]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) :
    literalEq22BackwardBoundMin S legCost connCost cDelay ε lam i hG =
      genBackwardBound G hG .sink sinkBackwardResource
        (literalEq22BackwardExtend S legCost connCost cDelay ε lam i) := by rfl

/-- **Counterexample to Proposition 2 under literal eq. (22)** (`main.tex:510–518, 558–560`). -/
theorem exists_literal_eq22_prop2_counterexample :
    ∃ (S : ActivitySchedule (Fin 1) (Fin 2) Unit) (legCost : Fin 1 → Fin 2 → ℝ)
      (connCost : Fin 1 → ConnVertex (Fin 2) → ConnVertex (Fin 2) → ℝ)
      (cDelay : DelayCostFunction) (ε : Fin 2 → Fin 1 → ℝ) (lam : Fin 2 → ℝ)
      (hG : (S.aircraftSubdigraph (S.sparsifyMandatory S.connectionDigraph) 0).IsAcyclic)
      (r : TauCeti.ArrowWalk
        (S.aircraftSubdigraph (S.sparsifyMandatory S.connectionDigraph) 0).AdjHom .source .sink)
      (bLit : BackwardResource (Fin 1)),
      0 < ε 0 0 ∧ ε 0 0 < S.slack 0 1 ∧
        literalEq22BackwardBoundMin S legCost connCost cDelay ε lam 0 hG .source = some bLit ∧
        ¬ (bLit ≤ walkBackwardResource S legCost connCost cDelay ε lam 0 r) ∧
        (↑((walkForwardResource S legCost connCost cDelay ε lam 0 r).reducedCost) : WithTop ℝ) <
          bidirectionalCost (ConnVertex.source : ConnVertex (Fin 2)) sourceForwardResource
            .source (some bLit) := by
  let S : ActivitySchedule (Fin 1) (Fin 2) Unit :=
    { legs := Set.univ, maintenances := fun _ ↦ ∅, disjoint_legs_maintenances := fun _ ↦ by simp
      pairwise_disjoint_maintenances := fun _ _ _ ↦ by simp
      mem_legs_or_maintenances := fun _ ↦ Or.inl trivial
      depAirport := fun _ ↦ (), arrAirport := fun _ ↦ ()
      maintenance_airport_eq := fun _ _ h ↦ h.elim, schedDep := ![0, 10], schedArr := ![2, 12]
      schedDep_lt_schedArr := fun v ↦ by fin_cases v <;> norm_num
      minTurnTime := fun _ ↦ 1, minTurnTime_nonneg := fun _ ↦ by norm_num
      schedTurnTime := fun _ ↦ 2, firstActivity := fun _ ↦ 0, mandatoryConns := {(0, 1)} }
  let cDelay : DelayCostFunction :=
    { numPieces := 1, breakpoints := ![0], slopes := ![1], first_breakpoint_zero := fun _ ↦ rfl
      strictMono_breakpoints := fun i j h ↦ by fin_cases i; fin_cases j; exact (lt_irrefl 0 h).elim
      slopes_pos := fun i ↦ by fin_cases i; norm_num
      strictMono_slopes := fun i j h ↦ by fin_cases i; fin_cases j; exact (lt_irrefl 0 h).elim }
  let ε : Fin 2 → Fin 1 → ℝ := fun v _ ↦ if v = 0 then 4 else 0
  let G := S.aircraftSubdigraph (S.sparsifyMandatory S.connectionDigraph) 0
  have hG : G.IsAcyclic := S.isAcyclic_aircraftSubdigraph (S.sparsifyMandatory_le _) 0
  have hadj0 : G.Adj .source (.act 0) := by
    simp [G, S, ActivitySchedule.aircraftSubdigraph_adj, ActivitySchedule.sparsifyMandatory_adj]
  have hadj01 : G.Adj (.act 0) (.act 1) := by
    simp only [G, S, ActivitySchedule.aircraftSubdigraph_adj,
      ActivitySchedule.sparsifyMandatory_adj, ActivitySchedule.connectionDigraph_adj_act_act]
    norm_num
  have hadj1s : G.Adj (.act 1) .sink := by
    simp [G, S, ActivitySchedule.aircraftSubdigraph_adj, ActivitySchedule.sparsifyMandatory_adj]
  have huniq_src : ∀ w, G.Adj .source w → w = .act 0 := fun w hw ↦
    ((S.aircraftSubdigraph_adj _ 0 .source w).mp hw).2.2.1.1 rfl
  have huniq_0 : ∀ w, G.Adj (.act 0) w → w = .act 1 := fun w hw ↦
    ((S.sparsifyMandatory_adj _ (.act 0) w).mp
      ((S.aircraftSubdigraph_le _ 0) hw)).2 0 1 rfl (Set.mem_singleton _)
  have huniq_1 : ∀ w, G.Adj (.act 1) w → w = .sink := by
    intro w hw; have hcd := S.sparsifyMandatory_le _ ((S.aircraftSubdigraph_le _ 0) hw)
    cases w with
    | source => exact (S.not_connectionDigraph_adj_to_source _ hcd).elim | sink => rfl
    | act v =>
      rw [ActivitySchedule.connectionDigraph_adj_act_act] at hcd
      fin_cases v <;> simp only [S] at hcd <;> norm_num at hcd
  let p0 : TauCeti.ArrowWalk G.AdjHom .source (.act 0) :=
    (TauCeti.ArrowWalk.nil ConnVertex.source).cons ⟨hadj0⟩
  let r : TauCeti.ArrowWalk G.AdjHom .source .sink := (p0.cons ⟨hadj01⟩).cons ⟨hadj1s⟩
  have hc_eval : ∀ x : ℝ, cDelay x = max x 0 := fun x ↦ by
    simp [DelayCostFunction.eval_def, cDelay, DelayCostFunction.prevSlope_def]
  have hb1 := genBackwardBound_singleton_of_ne G hG .sink sinkBackwardResource
    (literalEq22BackwardExtend S 0 0 cDelay ε 0 0) (ConnVertex.act_ne_sink 1) hadj1s huniq_1
    (genBackwardBound_sink G hG .sink _ _)
  have hb0 := genBackwardBound_singleton_of_ne G hG .sink sinkBackwardResource
    (literalEq22BackwardExtend S 0 0 cDelay ε 0 0) (ConnVertex.act_ne_sink 0) hadj01 huniq_0 hb1
  let bLit := literalEq22BackwardExtend S 0 0 cDelay ε 0 0 .source (.act 0)
    (literalEq22BackwardExtend S 0 0 cDelay ε 0 0 (.act 0) (.act 1)
      (literalEq22BackwardExtend S 0 0 cDelay ε 0 0 (.act 1) .sink sinkBackwardResource))
  have hb_src : literalEq22BackwardBoundMin S 0 0 cDelay ε 0 0 hG .source = some bLit :=
    genBackwardBound_singleton_of_ne G hG .sink sinkBackwardResource _
      ConnVertex.source_ne_sink hadj0 huniq_src hb0
  have hslack : S.slack 0 1 = 6 := by norm_num [ActivitySchedule.slack_apply, S]
  have hbLit_val : bLit.delayFn 0 0 = 8 := by
    simp only [bLit, literalEq22BackwardExtend, literalEq22PropDelay,
      vertexScenarioDelayCost_source, vertexScenarioDelayCost_act,
      actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _), sinkBackwardResource_delayFn, hslack,
      ε, hc_eval]; norm_num
  have hbLit_op : bLit.opCost = 0 := by
    simp [bLit, literalEq22BackwardExtend, arcOperationalCost_source,
      arcOperationalCost_act_of_mem_legs S 0 0 0 (Set.mem_univ _)]
  have hbLit_dual : bLit.dualSum = 0 := by simp [bLit, literalEq22BackwardExtend, actLegDual]
  have hr_fwd : (walkForwardResource S 0 0 cDelay ε 0 0 r).reducedCost = 4 := by
    simp only [r, p0, walkForwardResource_cons, walkForwardResource_nil, forwardExtend_reducedCost,
      forwardExtend_propDelay, sourceForwardResource_reducedCost, sourceForwardResource_propDelay,
      arcOperationalCost_source, arcOperationalCost_act_of_mem_legs S 0 0 0 (Set.mem_univ _),
      actLegDual_source, actLegDual_act_of_mem_legs S 0 (Set.mem_univ _),
      vertexScenarioDelayCost_source, vertexScenarioDelayCost_act,
      actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _), arcPropDelay_source,
      arcPropDelay_act_act, hslack, ε, hc_eval, Fin.sum_univ_one, Fintype.card_fin,
      Nat.cast_one, Pi.zero_apply]; norm_num
  have hr_bwd : (walkBackwardResource S 0 0 cDelay ε 0 0 r).delayFn 0 0 = 4 := by
    rw [walkBackwardResource_delayFn]
    simp only [r, p0, walkScenarioDelayCostFrom_cons, walkScenarioDelayCostFrom_nil,
      walkPropDelayFrom_cons, walkPropDelayFrom_nil, vertexScenarioDelayCost_source,
      vertexScenarioDelayCost_act, actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _),
      arcPropDelay_source, arcPropDelay_act_act, hslack, ε, hc_eval]; norm_num
  refine ⟨S, 0, 0, cDelay, ε, 0, hG, r, bLit, by norm_num [ε], by rw [hslack]; norm_num [ε],
    hb_src, fun hle ↦ by rw [BackwardResource.le_iff] at hle; linarith [hle.1 0 0], ?_⟩
  rw [bidirectionalCost_same_some, hr_fwd]; refine WithTop.coe_lt_coe.mpr ?_
  simp only [sourceForwardResource_reducedCost, sourceForwardResource_propDelay, hbLit_op,
    hbLit_dual, Fin.sum_univ_one, hbLit_val, Fintype.card_fin, Nat.cast_one]; norm_num

/-! ### 5. Literal Eq. (22) Head-Vertex Operational and Dual Indexing Counterexample -/

/-- Literal head-indexed per-arc operational cost `c_v^i + w_a^i` printed in eq. (22)
(`main.tex:513`), charging leg operational cost at the head vertex `v` instead of tail `u`. -/
noncomputable def literalTargetArcOperationalCost {I V K : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (i : I) (u v : ConnVertex V) : ℝ :=
  (match v with | .act v₀ => by classical exact if v₀ ∈ S.legs then legCost i v₀ else 0 | _ => 0) +
    connCost i u v

@[simp] theorem literalTargetArcOperationalCost_source {I V K : Type*}
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (i : I) (u : ConnVertex V) :
    literalTargetArcOperationalCost S legCost connCost i u .source = connCost i u .source := by
  exact (show literalTargetArcOperationalCost S legCost connCost i u .source =
    connCost i u .source by unfold literalTargetArcOperationalCost; exact zero_add _)
@[simp] theorem literalTargetArcOperationalCost_sink {I V K : Type*}
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (i : I) (u : ConnVertex V) :
    literalTargetArcOperationalCost S legCost connCost i u .sink = connCost i u .sink := by
  exact (show literalTargetArcOperationalCost S legCost connCost i u .sink =
    connCost i u .sink by unfold literalTargetArcOperationalCost; exact zero_add _)
@[simp] theorem literalTargetArcOperationalCost_act_of_mem_legs {I V K : Type*}
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (i : I) (u : ConnVertex V) {v₀ : V}
    (hv : v₀ ∈ S.legs) :
    literalTargetArcOperationalCost S legCost connCost i u (.act v₀) =
      legCost i v₀ + connCost i u (.act v₀) := by
  classical
  change (if v₀ ∈ S.legs then legCost i v₀ else 0) + connCost i u (.act v₀) =
    legCost i v₀ + connCost i u (.act v₀)
  simp [hv]
@[simp] theorem literalTargetArcOperationalCost_act_of_not_mem_legs {I V K : Type*}
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (i : I) (u : ConnVertex V) {v₀ : V}
    (hv : v₀ ∉ S.legs) :
    literalTargetArcOperationalCost S legCost connCost i u (.act v₀) =
      connCost i u (.act v₀) := by
  classical
  change (if v₀ ∈ S.legs then legCost i v₀ else 0) + connCost i u (.act v₀) =
    connCost i u (.act v₀)
  simp [hv]

/-- Backward extension using head-vertex `literalTargetArcOperationalCost` and head dual
`actLegDual S lam v` (`main.tex:513–515, 519, 522`) with repaired `arcPropDelay`. -/
noncomputable def literalEq22TargetExtend {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
    (u v : ConnVertex V) (q : BackwardResource Scen) : BackwardResource Scen :=
  ⟨q.opCost + literalTargetArcOperationalCost S legCost connCost i u v,
    fun s x ↦ vertexScenarioDelayCost S cDelay ε s u x + q.delayFn s (arcPropDelay S ε s u v x),
    q.dualSum + actLegDual S lam v⟩

@[simp] theorem literalEq22TargetExtend_opCost {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
    (u v : ConnVertex V) (q : BackwardResource Scen) :
    (literalEq22TargetExtend S legCost connCost cDelay ε lam i u v q).opCost =
      q.opCost + literalTargetArcOperationalCost S legCost connCost i u v := by rfl
@[simp] theorem literalEq22TargetExtend_delayFn {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
    (u v : ConnVertex V) (q : BackwardResource Scen) (s : Scen) (x : ℝ) :
    (literalEq22TargetExtend S legCost connCost cDelay ε lam i u v q).delayFn s x =
      vertexScenarioDelayCost S cDelay ε s u x +
        q.delayFn s (arcPropDelay S ε s u v x) := by rfl
@[simp] theorem literalEq22TargetExtend_dualSum {I V K Scen : Type*} (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I)
    (u v : ConnVertex V) (q : BackwardResource Scen) :
    (literalEq22TargetExtend S legCost connCost cDelay ε lam i u v q).dualSum =
      q.dualSum + actLegDual S lam v := by rfl

/-- Generalized backward bound using `literalEq22TargetExtend` in eq. (25). -/
noncomputable def literalEq22TargetBackwardBoundMin {I V K Scen : Type*} [Fintype V]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) : ConnVertex V → Option (BackwardResource Scen) :=
  genBackwardBound G hG .sink sinkBackwardResource
    (literalEq22TargetExtend S legCost connCost cDelay ε lam i)

theorem literalEq22TargetBackwardBoundMin_def {I V K Scen : Type*} [Fintype V]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}
    (hG : G.IsAcyclic) :
    literalEq22TargetBackwardBoundMin S legCost connCost cDelay ε lam i hG =
      genBackwardBound G hG .sink sinkBackwardResource
        (literalEq22TargetExtend S legCost connCost cDelay ε lam i) := by rfl

/-- **Counterexample to Proposition 2 and bidirectional exactness under literal head-vertex
indexing in eq. (22)** (`main.tex:513–515, 519, 522`). -/
theorem exists_literal_eq22_target_cost_counterexample :
    ∃ (S : ActivitySchedule (Fin 1) (Fin 1) Unit) (legCost : Fin 1 → Fin 1 → ℝ)
      (connCost : Fin 1 → ConnVertex (Fin 1) → ConnVertex (Fin 1) → ℝ)
      (cDelay : DelayCostFunction) (ε : Fin 1 → Fin 1 → ℝ) (lam : Fin 1 → ℝ)
      (hG : (S.aircraftSubdigraph S.connectionDigraph 0).IsAcyclic)
      (p₁ : TauCeti.ArrowWalk (S.aircraftSubdigraph S.connectionDigraph 0).AdjHom .source
        (.act 0))
      (p₂ : TauCeti.ArrowWalk (S.aircraftSubdigraph S.connectionDigraph 0).AdjHom (.act 0)
        .sink)
      (bLit : BackwardResource (Fin 1)),
      (0 : Fin 1) ∈ S.legs ∧ legCost 0 0 = 2 ∧ connCost = 0 ∧ ε = 0 ∧ lam 0 = 5 ∧
        literalEq22TargetBackwardBoundMin S legCost connCost cDelay ε lam 0 hG (.act 0) =
          some bLit ∧
        ¬ (bLit ≤ walkBackwardResource S legCost connCost cDelay ε lam 0 p₂) ∧
        bidirectionalCost (.act (0 : Fin 1))
            (walkForwardResource S legCost connCost cDelay ε lam 0 p₁) (.act 0) (some bLit) ≠
          ↑((walkForwardResource S legCost connCost cDelay ε lam 0 (p₁.comp p₂)).reducedCost) ∧
        (↑((walkForwardResource S legCost connCost cDelay ε lam 0 (p₁.comp p₂)).reducedCost) :
            WithTop ℝ) <
          bidirectionalCost (.act (0 : Fin 1))
            (walkForwardResource S legCost connCost cDelay ε lam 0 p₁) (.act 0)
            (some bLit) := by
  let S : ActivitySchedule (Fin 1) (Fin 1) Unit :=
    { legs := Set.univ, maintenances := fun _ ↦ ∅, disjoint_legs_maintenances := fun _ ↦ by simp
      pairwise_disjoint_maintenances := fun _ _ _ ↦ by simp
      mem_legs_or_maintenances := fun _ ↦ Or.inl trivial
      depAirport := fun _ ↦ (), arrAirport := fun _ ↦ ()
      maintenance_airport_eq := fun _ _ h ↦ h.elim, schedDep := fun _ ↦ 0
      schedArr := fun _ ↦ 1, schedDep_lt_schedArr := fun _ ↦ by norm_num
      minTurnTime := fun _ ↦ 0, minTurnTime_nonneg := fun _ ↦ le_rfl
      schedTurnTime := fun _ ↦ 0, firstActivity := fun _ ↦ 0, mandatoryConns := ∅ }
  let legCost : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
  let cDelay : DelayCostFunction :=
    { numPieces := 1, breakpoints := ![0], slopes := ![1], first_breakpoint_zero := fun _ ↦ rfl
      strictMono_breakpoints := fun i j h ↦ by fin_cases i; fin_cases j; exact (lt_irrefl 0 h).elim
      slopes_pos := fun i ↦ by fin_cases i; norm_num
      strictMono_slopes := fun i j h ↦ by fin_cases i; fin_cases j; exact (lt_irrefl 0 h).elim }
  let ε : Fin 1 → Fin 1 → ℝ := 0
  let lam : Fin 1 → ℝ := fun _ ↦ 5
  let G := S.aircraftSubdigraph S.connectionDigraph 0
  have hG : G.IsAcyclic := S.isAcyclic_aircraftSubdigraph le_rfl 0
  have hadj_s0 : G.Adj .source (.act 0) := by
    simp [G, S, ActivitySchedule.aircraftSubdigraph_adj]
  have hadj_0t : G.Adj (.act 0) .sink := by
    simp [G, S, ActivitySchedule.aircraftSubdigraph_adj]
  have huniq_0 : ∀ w, G.Adj (.act 0) w → w = .sink := by
    intro w hw; have hcd := S.aircraftSubdigraph_le _ 0 hw
    cases w with
    | source => exact (S.not_connectionDigraph_adj_to_source _ hcd).elim
    | sink => rfl
    | act v => exact absurd (S.schedDep_lt_of_connectionDigraph_adj hcd) (by simp [S])
  let p₁ : TauCeti.ArrowWalk G.AdjHom .source (.act 0) :=
    (TauCeti.ArrowWalk.nil ConnVertex.source).cons ⟨hadj_s0⟩
  let p₂ : TauCeti.ArrowWalk G.AdjHom (.act 0) .sink :=
    (TauCeti.ArrowWalk.nil (ConnVertex.act 0)).cons ⟨hadj_0t⟩
  have hc_eval : ∀ x : ℝ, cDelay x = max x 0 := fun x ↦ by
    simp [DelayCostFunction.eval_def, cDelay, DelayCostFunction.prevSlope_def]
  let bLit : BackwardResource (Fin 1) := literalEq22TargetExtend S legCost 0 cDelay ε lam 0
    (.act 0) .sink sinkBackwardResource
  have hb_0 : literalEq22TargetBackwardBoundMin S legCost 0 cDelay ε lam 0 hG (.act 0) =
      some bLit :=
    genBackwardBound_singleton_of_ne G hG .sink sinkBackwardResource
      (literalEq22TargetExtend S legCost 0 cDelay ε lam 0) (ConnVertex.act_ne_sink 0) hadj_0t
      huniq_0 (genBackwardBound_sink G hG .sink _ _)
  have hp₁_fwd : walkForwardResource S legCost 0 cDelay ε lam 0 p₁ = sourceForwardResource := by
    ext <;> simp [p₁, vertexScenarioDelayCost_source]
  have hp_comp_rc : (walkForwardResource S legCost 0 cDelay ε lam 0 (p₁.comp p₂)).reducedCost =
      -3 := by
    rw [walkForwardResource_comp]
    simp only [p₂, walkForwardResourceFrom_cons, walkForwardResourceFrom_nil, hp₁_fwd,
      forwardExtend_reducedCost, sourceForwardResource_reducedCost, sourceForwardResource_propDelay,
      arcOperationalCost_act_of_mem_legs S legCost 0 0 (Set.mem_univ _),
      actLegDual_act_of_mem_legs S lam (Set.mem_univ _), vertexScenarioDelayCost_act,
      actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _), hc_eval, Fin.sum_univ_one,
      Fintype.card_fin, Nat.cast_one, Pi.zero_apply, ε]
    norm_num [legCost, lam]
  have hbLit_dual : bLit.dualSum = 0 := by simp [bLit]
  have hp₂_dual : (walkBackwardResource S legCost 0 cDelay ε lam 0 p₂).dualSum = 5 := by
    simp [p₂, walkBackwardResource_dualSum, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil, actLegDual_act_of_mem_legs S lam (Set.mem_univ _), lam]
  have hbid_val : bidirectionalCost (.act (0 : Fin 1))
      (walkForwardResource S legCost 0 cDelay ε lam 0 p₁) (.act 0) (some bLit) = ↑(0 : ℝ) := by
    rw [hp₁_fwd, bidirectionalCost_same_some]; congr 1
    simp only [bLit, literalEq22TargetExtend_opCost, literalEq22TargetExtend_delayFn,
      literalEq22TargetExtend_dualSum, literalTargetArcOperationalCost_sink,
      sinkBackwardResource_opCost, sinkBackwardResource_delayFn, sinkBackwardResource_dualSum,
      actLegDual_sink, vertexScenarioDelayCost_act,
      actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _), sourceForwardResource_reducedCost,
      sourceForwardResource_propDelay, hc_eval, Fin.sum_univ_one, Fintype.card_fin,
      Nat.cast_one, Pi.zero_apply, ε]
    norm_num
  have hlt : (↑((walkForwardResource S legCost 0 cDelay ε lam 0 (p₁.comp p₂)).reducedCost) :
      WithTop ℝ) < bidirectionalCost (.act (0 : Fin 1))
        (walkForwardResource S legCost 0 cDelay ε lam 0 p₁) (.act 0) (some bLit) := by
    rw [hp_comp_rc, hbid_val, WithTop.coe_lt_coe]; norm_num
  exact ⟨S, legCost, 0, cDelay, ε, lam, hG, p₁, p₂, bLit, Set.mem_univ _, rfl, rfl, rfl, rfl,
    hb_0, fun hle ↦ by
      rw [BackwardResource.le_iff] at hle; linarith [hle.2.2, hbLit_dual, hp₂_dual],
    ne_of_gt hlt, hlt⟩

end Papers.arxiv_2602_10866
