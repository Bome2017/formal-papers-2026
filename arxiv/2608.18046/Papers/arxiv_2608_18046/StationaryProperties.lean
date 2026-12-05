module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc E. Pfetsch, Lea Rehlich,
   Florian Steinke, and Stefan Ulbrich, "Global Optimization of Flexible District Heating
   Networks", arXiv:2608.18046, https://arxiv.org/abs/2608.18046.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2608_18046.Defs
public import TauCeti.Combinatorics.Network.Residual
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary Properties, Valid Cuts, and Branching Rules for Heating Networks

Formalization of stationary network properties, valid cutting planes, supply--return symmetry,
and root-node branching rules from Sections 3 and 4.2 of Pfetsch, Rehlich, Steinke, and Ulbrich
(`arXiv:2608.18046`).

## Main declarations

- `Papers.arxiv_2608_18046.DistrictHeating.IsStationaryFeasible.binary_inflow_ge_one`,
  `Papers.arxiv_2608_18046.DistrictHeating.IsStationaryFeasible.binary_outflow_ge_one`,
  `Papers.arxiv_2608_18046.DistrictHeating.IsStationaryFeasible.flow_pos_of_heatDemand_pos`.
- `DistrictHeating.OrientedCycle`, `DistrictHeating.HasNonzeroCycleFlow`,
  `DistrictHeating.no_nonzero_cycle_flow`, `DistrictHeating.cycle_bin_forward_le`,
  `DistrictHeating.cycle_bin_backward_le`, `DistrictHeating.flow_ne_zero_of_nodeTemp_gt_ambient`.
- `DistrictHeating.SupplyReturnSymmetry`, `DistrictHeating.node_flow_sup_ret`,
  `DistrictHeating.supply_return_flow_eq`, `DistrictHeating.pressure_diff_mirror_eq`,
  `DistrictHeating.pressure_diff_mirror_eq_neg`, `DistrictHeating.paired_pressure_diff_along_pipe`.
- `Papers.arxiv_2608_18046.DistrictHeating.sum_flow_heatingArcs_eq_demandArcs`,
  `Papers.arxiv_2608_18046.DistrictHeating.exists_demand_pressure_tight_of_optimal`,
  `Papers.arxiv_2608_18046.DistrictHeating.heating_pressure_rise_ge_minPressureDrop`,
  `Papers.arxiv_2608_18046.DistrictHeating.exists_demand_pressure_tight_of_optimal_symmetric`,
  `Papers.arxiv_2608_18046.DistrictHeating.not_tight_demand_of_branch_pos_demand`.

## Source correspondence

- `heatnetpaper.tex` (`arXiv:2608.18046`):
  - Section 3.1 (`eq:BinaryFlowConservation`, Lemma 4 [`lem:NoCycle`], `eq:CycleConstraints`):
    `IsStationaryFeasible.binary_inflow_ge_one`, `IsStationaryFeasible.binary_outflow_ge_one`,
    `no_nonzero_cycle_flow`, `cycle_bin_forward_le`, `cycle_bin_backward_le`.
  - Section 3.2 (Lemma 5 [`lem:NodeFlowSupRet`], Theorem 6 [`thm:SupRetEqual`]):
    `SupplyReturnSymmetry`, `node_flow_sup_ret`, `supply_return_flow_eq`,
    `pressure_diff_mirror_eq`, `pressure_diff_mirror_eq_neg`.
  - Section 4.2 (`BranchAll`, `BranchTree`):
    `exists_demand_pressure_tight_of_optimal`, `exists_demand_pressure_tight_of_optimal_symmetric`,
    `not_tight_demand_of_branch_pos_demand`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18046.DistrictHeating

open Finset

/-! ### 1. Binary Flow-Conservation Inequalities -/

section BinaryFlowConservation

variable {V A : Type*}

private lemma exists_pos_of_sum_add_pos {ι₁ ι₂ : Type*} {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {f₁ : ι₁ → ℝ} {f₂ : ι₂ → ℝ} (hpos : 0 < (∑ a ∈ s₁, f₁ a) + (∑ a ∈ s₂, f₂ a)) :
    (∃ a ∈ s₁, 0 < f₁ a) ∨ (∃ a ∈ s₂, 0 < f₂ a) := by
  by_contra hnot; push Not at hnot; linarith [Finset.sum_nonpos hnot.1, Finset.sum_nonpos hnot.2]

private lemma binary_flow_balance_aux [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    {P : StationaryParams G} {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    {v : V} (hne : ∃ a, (a ∈ G.inArcs v ∨ a ∈ G.outArcs v) ∧ x.flow a ≠ 0) :
    (0 < (∑ a ∈ G.inArcs v, x.bPos a * x.flow a) +
        (∑ a ∈ G.outArcs v, -(x.bNeg a * x.flow a))) ∧
      (0 < (∑ a ∈ G.outArcs v, x.bPos a * x.flow a) +
        (∑ a ∈ G.inArcs v, -(x.bNeg a * x.flow a))) := by
  have hsum_split (s : Finset A) : ∑ a ∈ s, x.flow a =
      (∑ a ∈ s, x.bPos a * x.flow a) - (∑ a ∈ s, -(x.bNeg a * x.flow a)) := by
    have hsp (a : A) : x.flow a = x.bPos a * x.flow a + x.bNeg a * x.flow a := by
      calc x.flow a = (x.bPos a + x.bNeg a) * x.flow a := by rw [(hx.bin_all a).2.2, one_mul]
        _ = x.bPos a * x.flow a + x.bNeg a * x.flow a := by ring
    rw [Finset.sum_congr rfl fun a _ ↦ hsp a, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  have hmc := hx.mass_conservation v
  rw [hsum_split (G.outArcs v), hsum_split (G.inArcs v)] at hmc
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := hne
  have ha₀_pos : 0 < x.bPos a₀ * x.flow a₀ + -(x.bNeg a₀ * x.flow a₀) := by
    rcases lt_or_gt_of_ne ha₀_ne with hlt | hgt
    · have hbN := hx.bNeg_eq_one_of_flow_neg hlt
      have hbP : x.bPos a₀ = 0 := by linarith [(hx.bin_all a₀).2.2]
      rw [hbP, hbN]; linarith
    · have hbP := hx.bPos_eq_one_of_flow_pos hgt
      have hbN : x.bNeg a₀ = 0 := by linarith [(hx.bin_all a₀).2.2]
      rw [hbP, hbN]; linarith
  have h1 := Finset.sum_nonneg fun a (_ : a ∈ G.inArcs v) ↦ hx.mul_bPos_nonneg a
  have h2 := Finset.sum_nonneg fun a (_ : a ∈ G.outArcs v) ↦ neg_nonneg.mpr (hx.mul_bNeg_nonpos a)
  have h3 := Finset.sum_nonneg fun a (_ : a ∈ G.outArcs v) ↦ hx.mul_bPos_nonneg a
  have h4 := Finset.sum_nonneg fun a (_ : a ∈ G.inArcs v) ↦ neg_nonneg.mpr (hx.mul_bNeg_nonpos a)
  rcases ha₀_mem with hin | hout
  · have hA := Finset.single_le_sum (fun a _ ↦ hx.mul_bPos_nonneg a) hin
    have hB := Finset.single_le_sum (fun a _ ↦ neg_nonneg.mpr (hx.mul_bNeg_nonpos a)) hin
    exact ⟨by linarith, by linarith⟩
  · have hA := Finset.single_le_sum (fun a _ ↦ hx.mul_bPos_nonneg a) hout
    have hB := Finset.single_le_sum (fun a _ ↦ neg_nonneg.mpr (hx.mul_bNeg_nonpos a)) hout
    exact ⟨by linarith, by linarith⟩

private lemma bin_nonneg_all [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    {P : StationaryParams G} {x : StationaryState V A} (hx : IsStationaryFeasible G P x) (a : A) :
    0 ≤ x.bPos a ∧ 0 ≤ x.bNeg a :=
  ⟨by rcases (hx.bin_all a).1 with h | h <;> linarith,
   by rcases (hx.bin_all a).2.1 with h | h <;> linarith⟩

private lemma one_le_sum_bin_of_exists_pos {s₁ s₂ : Finset A} {f₁ f₂ : A → ℝ}
    (hf₁_nn : ∀ a, 0 ≤ f₁ a) (hf₂_nn : ∀ a, 0 ≤ f₂ a)
    (hbin₁ : ∀ a, f₁ a = 0 ∨ f₁ a = 1) (hbin₂ : ∀ a, f₂ a = 0 ∨ f₂ a = 1)
    {g₁ g₂ : A → ℝ} (hg : (∃ a ∈ s₁, 0 < f₁ a * g₁ a) ∨ (∃ a ∈ s₂, 0 < -(f₂ a * g₂ a))) :
    1 ≤ (∑ a ∈ s₁, f₁ a) + (∑ a ∈ s₂, f₂ a) := by
  rcases hg with ⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩
  · have h1 : f₁ a = 1 := (hbin₁ a).resolve_left fun h0 ↦ by simp [h0] at hfa
    linarith [Finset.single_le_sum (fun b _ ↦ hf₁_nn b) ha,
      Finset.sum_nonneg fun b (_ : b ∈ s₂) ↦ hf₂_nn b]
  · have h1 : f₂ a = 1 := (hbin₂ a).resolve_left fun h0 ↦ by simp [h0] at hfa
    linarith [Finset.single_le_sum (fun b _ ↦ hf₂_nn b) ha,
      Finset.sum_nonneg fun b (_ : b ∈ s₁) ↦ hf₁_nn b]

/-- Binary incoming flow-conservation inequality at any node `v` with an incident nonzero-flow
arc: `1 ≤ ∑_{a ∈ inArcs v} bPos a + ∑_{a ∈ outArcs v} bNeg a`. -/
theorem IsStationaryFeasible.binary_inflow_ge_one [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {v : V}
    (hne : ∃ a, (a ∈ G.inArcs v ∨ a ∈ G.outArcs v) ∧ x.flow a ≠ 0) :
    1 ≤ (∑ a ∈ G.inArcs v, x.bPos a) + (∑ a ∈ G.outArcs v, x.bNeg a) :=
  one_le_sum_bin_of_exists_pos (fun a ↦ (bin_nonneg_all hx a).1) (fun a ↦ (bin_nonneg_all hx a).2)
    (fun a ↦ (hx.bin_all a).1) (fun a ↦ (hx.bin_all a).2.1)
    (exists_pos_of_sum_add_pos (binary_flow_balance_aux hx hne).1)

/-- Binary outgoing flow-conservation inequality at any node `v` with an incident nonzero-flow
arc: `1 ≤ ∑_{a ∈ outArcs v} bPos a + ∑_{a ∈ inArcs v} bNeg a`. -/
theorem IsStationaryFeasible.binary_outflow_ge_one [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {v : V}
    (hne : ∃ a, (a ∈ G.inArcs v ∨ a ∈ G.outArcs v) ∧ x.flow a ≠ 0) :
    1 ≤ (∑ a ∈ G.outArcs v, x.bPos a) + (∑ a ∈ G.inArcs v, x.bNeg a) :=
  one_le_sum_bin_of_exists_pos (fun a ↦ (bin_nonneg_all hx a).1) (fun a ↦ (bin_nonneg_all hx a).2)
    (fun a ↦ (hx.bin_all a).1) (fun a ↦ (hx.bin_all a).2.1)
    (exists_pos_of_sum_add_pos (binary_flow_balance_aux hx hne).2)

/-- Any demand arc with `0 < P.heatDemand a` carries strictly positive mass flow `0 < x.flow a`. -/
theorem IsStationaryFeasible.flow_pos_of_heatDemand_pos [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {a : A} (ha : G.kind a = .demand)
    (hd : 0 < P.heatDemand a) : 0 < x.flow a := by
  have hge := hx.flow_nonneg_nonPipe a (by simp [ha])
  have hne : x.flow a ≠ 0 := fun h0 ↦ by
    have hdh := hx.demand_heat a ha; rw [h0, mul_zero, zero_mul] at hdh; linarith
  exact lt_of_le_of_ne hge (Ne.symm hne)

/-- If a heating arc enters `v`, the incoming binary indicator sum at `v` is at least `1`. -/
theorem IsStationaryFeasible.binary_inflow_ge_one_of_heating [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {v : V} {a : A} (ha : a ∈ G.inArcs v)
    (hk : G.kind a = .heating) :
    1 ≤ (∑ b ∈ G.inArcs v, x.bPos b) + (∑ b ∈ G.outArcs v, x.bNeg b) := by
  have hb : x.bPos a = 1 := (hx.bPos_nonPipe a (by simp [hk])).1
  linarith [Finset.single_le_sum (fun b _ ↦ (bin_nonneg_all hx b).1) ha,
    Finset.sum_nonneg fun b (_ : b ∈ G.outArcs v) ↦ (bin_nonneg_all hx b).2]

/-- If a demand arc leaves `v`, the outgoing binary indicator sum at `v` is at least `1`. -/
theorem IsStationaryFeasible.binary_outflow_ge_one_of_demand [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {v : V} {a : A} (ha : a ∈ G.outArcs v)
    (hk : G.kind a = .demand) :
    1 ≤ (∑ b ∈ G.outArcs v, x.bPos b) + (∑ b ∈ G.inArcs v, x.bNeg b) := by
  have hb : x.bPos a = 1 := (hx.bPos_nonPipe a (by simp [hk])).1
  linarith [Finset.single_le_sum (fun b _ ↦ (bin_nonneg_all hx b).1) ha,
    Finset.sum_nonneg fun b (_ : b ∈ G.inArcs v) ↦ (bin_nonneg_all hx b).2]

end BinaryFlowConservation

/-! ### 2. Oriented Cycles, Acyclicity Lemma, and Valid Cycle Inequalities -/

section CycleProperties

variable {V A : Type*}

/-- Underlying arc `a : A` of a step in `TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom)`. -/
def residualStepArc (G : HeatingNetwork V A) (s : Σ x y, TauCeti.ResidualHom G.Hom x y) : A :=
  match s.2.2 with | .inl a => a.1 | .inr a => a.1

@[simp, grind =] theorem residualStepArc_inl (G : HeatingNetwork V A) {x y : V} (a : G.Hom x y) :
    residualStepArc G ⟨x, y, Sum.inl a⟩ = a.1 := rfl
@[simp, grind =] theorem residualStepArc_inr (G : HeatingNetwork V A) {x y : V} (a : G.Hom y x) :
    residualStepArc G ⟨x, y, Sum.inr a⟩ = a.1 := rfl

/-- Orientation flag of a residual walk step (`true` forward, `false` reverse). -/
def residualStepFwd (G : HeatingNetwork V A) (s : Σ x y, TauCeti.ResidualHom G.Hom x y) : Bool :=
  match s.2.2 with | .inl _ => true | .inr _ => false

@[simp, grind =] theorem residualStepFwd_inl (G : HeatingNetwork V A) {x y : V} (a : G.Hom x y) :
    residualStepFwd G ⟨x, y, Sum.inl a⟩ = true := rfl
@[simp, grind =] theorem residualStepFwd_inr (G : HeatingNetwork V A) {x y : V} (a : G.Hom y x) :
    residualStepFwd G ⟨x, y, Sum.inr a⟩ = false := rfl

/-- Signed value of `f : A → ℝ` on one residual step in `TauCeti.ResidualHom G.Hom`. -/
def residualStepVal (G : HeatingNetwork V A) (f : A → ℝ) {x y : V} :
    TauCeti.ResidualHom G.Hom x y → ℝ | .inl a => f a.1 | .inr a => -f a.1

@[simp, grind =] theorem residualStepVal_inl (G : HeatingNetwork V A) (f : A → ℝ) {x y : V}
    (a : G.Hom x y) :
    residualStepVal G f (Sum.inl a : TauCeti.ResidualHom G.Hom x y) = f a.1 := rfl
@[simp, grind =] theorem residualStepVal_inr (G : HeatingNetwork V A) (f : A → ℝ) {x y : V}
    (a : G.Hom y x) :
    residualStepVal G f (Sum.inr a : TauCeti.ResidualHom G.Hom x y) = -f a.1 := rfl

/-- Signed sum of `f : A → ℝ` along a walk in `TauCeti.ResidualHom G.Hom`. -/
def residualWalkSum (G : HeatingNetwork V A) (f : A → ℝ) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) u v → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => residualWalkSum G f p + residualStepVal G f e

@[simp, grind =] theorem residualWalkSum_nil (G : HeatingNetwork V A) (f : A → ℝ) (u : V) :
    residualWalkSum G f (TauCeti.ArrowWalk.nil u) = 0 := rfl
@[simp, grind =] theorem residualWalkSum_cons (G : HeatingNetwork V A) (f : A → ℝ)
    {u w v : V} (p : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) u w)
    (e : TauCeti.ResidualHom G.Hom w v) :
    residualWalkSum G f (p.cons e) = residualWalkSum G f p + residualStepVal G f e := rfl

/-- Expansion of `residualWalkSum` as a list sum over `p.arrows`. -/
theorem residualWalkSum_def (G : HeatingNetwork V A) (f : A → ℝ) {u v : V}
    (p : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) u v) :
    residualWalkSum G f p = (p.arrows.map fun s ↦
      if residualStepFwd G s then f (residualStepArc G s) else -f (residualStepArc G s)).sum := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change residualWalkSum G f (TauCeti.ArrowWalk.cons p e) = _
    rw [residualWalkSum_cons, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.sum_append, ih,
      List.map_singleton, List.sum_singleton]
    rcases e with a | a <;> simp

private lemma sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

private lemma sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

/-- Along any residual walk from `u` to `v`, `π (src a) - π (tgt a)` telescopes to `π u - π v`. -/
theorem residualWalkSum_potentialDiff (G : HeatingNetwork V A) (π : V → ℝ) {u v : V}
    (p : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) u v) :
    residualWalkSum G (fun a ↦ π (G.src a) - π (G.tgt a)) p = π u - π v := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change residualWalkSum G _ (TauCeti.ArrowWalk.cons p e) = _
    rw [residualWalkSum_cons, ih]
    rcases e with ⟨a, hs, ht⟩ | ⟨a, hs, ht⟩ <;> dsimp only [residualStepVal] <;>
      rw [hs, ht] <;> ring

/-- On any closed residual walk of pipe arcs, the friction loss `ζ_a m_a |m_a|` sums to `0`. -/
theorem residualWalkSum_pipe_friction_eq_zero [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {u : V}
    (p : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) u u)
    (hpipe : ∀ s ∈ p.arrows, (G.kind (residualStepArc G s)).isPipe = true) :
    residualWalkSum G (fun a ↦ P.zeta a * x.flow a * |x.flow a|) p = 0 := by
  let sDP (s : Σ w z, TauCeti.ResidualHom G.Hom w z) : ℝ :=
    if residualStepFwd G s then x.pressure (G.src (residualStepArc G s)) -
      x.pressure (G.tgt (residualStepArc G s))
    else -(x.pressure (G.src (residualStepArc G s)) - x.pressure (G.tgt (residualStepArc G s)))
  let sDH (s : Σ w z, TauCeti.ResidualHom G.Hom w z) : ℝ :=
    if residualStepFwd G s then P.height (G.src (residualStepArc G s)) -
      P.height (G.tgt (residualStepArc G s))
    else -(P.height (G.src (residualStepArc G s)) - P.height (G.tgt (residualStepArc G s)))
  have hp0 : (p.arrows.map sDP).sum = 0 := by
    simpa [residualWalkSum_def, sDP] using residualWalkSum_potentialDiff G x.pressure p
  have hh0 : (p.arrows.map sDH).sum = 0 := by
    simpa [residualWalkSum_def, sDH] using residualWalkSum_potentialDiff G P.height p
  have hcongr : p.arrows.map (fun s ↦ if residualStepFwd G s then
        P.zeta (residualStepArc G s) * x.flow (residualStepArc G s) * |x.flow (residualStepArc G s)|
      else -(P.zeta (residualStepArc G s) * x.flow (residualStepArc G s) *
        |x.flow (residualStepArc G s)|)) =
      p.arrows.map fun s ↦ sDP s + P.waterDensity * P.gravity * sDH s :=
    List.map_congr_left fun s hs ↦ by
      have hpp := hx.pipe_pressure (residualStepArc G s) (hpipe s hs)
      by_cases hf : residualStepFwd G s = true <;> simp [sDP, sDH, hf] <;> linarith
  rw [residualWalkSum_def, hcongr, sum_map_add, sum_map_mul_left, hp0, hh0]; ring

/-- Undirected simple cycle in `G` with a chosen orientation in `TauCeti.ResidualHom G.Hom`. -/
structure OrientedCycle (G : HeatingNetwork V A) where
  /-- Base vertex where the closed cycle walk starts and ends. -/
  start : V
  /-- Closed residual walk tracing the oriented cycle. -/
  walk : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) start start
  /-- Witness that `walk` is a cycle in the residual quiver. -/
  isCycle : walk.IsCycle
  /-- No underlying arc `a : A` is traversed more than once. -/
  nodup_arcs : (walk.arrows.map (residualStepArc G)).Nodup

/-- Number of arcs in the oriented cycle `C`. -/
def OrientedCycle.len {G : HeatingNetwork V A} (C : OrientedCycle G) : ℕ := C.walk.length
/-- Definitional characterization of `OrientedCycle.len`. -/
theorem OrientedCycle.len_def {G : HeatingNetwork V A} (C : OrientedCycle G) :
    C.len = C.walk.length := rfl
/-- Every oriented cycle has positive length `0 < C.len`. -/
theorem OrientedCycle.len_pos {G : HeatingNetwork V A} (C : OrientedCycle G) : 0 < C.len :=
  ((TauCeti.ArrowWalk.isCycle_def C.walk).mp C.isCycle).1
/-- Predicate stating that every arc in `C` is a pipe arc. -/
def OrientedCycle.AllPipes {G : HeatingNetwork V A} (C : OrientedCycle G) : Prop :=
  ∀ s ∈ C.walk.arrows, (G.kind (residualStepArc G s)).isPipe = true
/-- Predicate stating that every arc in `C` is a supply pipe arc. -/
def OrientedCycle.InSupply {G : HeatingNetwork V A} (C : OrientedCycle G) : Prop :=
  ∀ s ∈ C.walk.arrows, G.kind (residualStepArc G s) = .supplyPipe
/-- Predicate stating that every arc in `C` is a return pipe arc. -/
def OrientedCycle.InReturn {G : HeatingNetwork V A} (C : OrientedCycle G) : Prop :=
  ∀ s ∈ C.walk.arrows, G.kind (residualStepArc G s) = .returnPipe
/-- A supply cycle consists entirely of pipe arcs. -/
theorem OrientedCycle.allPipes_of_inSupply {G : HeatingNetwork V A} {C : OrientedCycle G}
    (h : C.InSupply) : C.AllPipes := fun s hs ↦ by simp [h s hs]
/-- A return cycle consists entirely of pipe arcs. -/
theorem OrientedCycle.allPipes_of_inReturn {G : HeatingNetwork V A} {C : OrientedCycle G}
    (h : C.InReturn) : C.AllPipes := fun s hs ↦ by simp [h s hs]

/-- Finset of forward-oriented arcs `C^+` along `C`. -/
def OrientedCycle.forwardArcs [DecidableEq A] {G : HeatingNetwork V A} (C : OrientedCycle G) :
    Finset A := ((C.walk.arrows.filter (residualStepFwd G)).map (residualStepArc G)).toFinset
/-- Finset of backward-oriented arcs `C^-` along `C`. -/
def OrientedCycle.backwardArcs [DecidableEq A] {G : HeatingNetwork V A} (C : OrientedCycle G) :
    Finset A :=
  ((C.walk.arrows.filter (fun s ↦ !residualStepFwd G s)).map (residualStepArc G)).toFinset

@[simp, grind =] theorem OrientedCycle.mem_forwardArcs [DecidableEq A] {G : HeatingNetwork V A}
    (C : OrientedCycle G) {a : A} : a ∈ C.forwardArcs ↔
      ∃ s ∈ C.walk.arrows, residualStepFwd G s = true ∧ residualStepArc G s = a := by
  simp [forwardArcs]
@[simp, grind =] theorem OrientedCycle.mem_backwardArcs [DecidableEq A] {G : HeatingNetwork V A}
    (C : OrientedCycle G) {a : A} : a ∈ C.backwardArcs ↔
      ∃ s ∈ C.walk.arrows, residualStepFwd G s = false ∧ residualStepArc G s = a := by
  simp [backwardArcs]

/-- Partition of cycle length into forward and backward arc counts. -/
theorem OrientedCycle.card_forwardArcs_add_backwardArcs [DecidableEq A] {G : HeatingNetwork V A}
    (C : OrientedCycle G) : C.forwardArcs.card + C.backwardArcs.card = C.len := by
  have hnF : ((C.walk.arrows.filter (residualStepFwd G)).map (residualStepArc G)).Nodup :=
    C.nodup_arcs.sublist (List.Sublist.map _ List.filter_sublist)
  have hnB : ((C.walk.arrows.filter (fun s ↦ !residualStepFwd G s)).map
      (residualStepArc G)).Nodup :=
    C.nodup_arcs.sublist (List.Sublist.map _ List.filter_sublist)
  rw [forwardArcs, List.toFinset_card_of_nodup hnF, List.length_map,
    backwardArcs, List.toFinset_card_of_nodup hnB, List.length_map,
    C.len_def, ← TauCeti.ArrowWalk.length_arrows]
  induction C.walk.arrows with
  | nil => simp | cons s _ ih => by_cases h : residualStepFwd G s = true <;> simp [h] <;> omega

/-- Mass flow along a residual walk step, signed according to the step orientation. -/
def stepSignedFlow (G : HeatingNetwork V A) (x : StationaryState V A)
    (s : Σ u v, TauCeti.ResidualHom G.Hom u v) : ℝ :=
  if residualStepFwd G s then x.flow (residualStepArc G s) else -x.flow (residualStepArc G s)

@[simp, grind =] theorem stepSignedFlow_inl (G : HeatingNetwork V A) (x : StationaryState V A)
    {u v : V} (a : G.Hom u v) : stepSignedFlow G x ⟨u, v, Sum.inl a⟩ = x.flow a.1 := rfl
@[simp, grind =] theorem stepSignedFlow_inr (G : HeatingNetwork V A) (x : StationaryState V A)
    {u v : V} (a : G.Hom v u) : stepSignedFlow G x ⟨u, v, Sum.inr a⟩ = -x.flow a.1 := rfl

/-- Predicate stating that `x` has strictly positive or strictly negative flow along `C`. -/
def HasNonzeroCycleFlow {G : HeatingNetwork V A} (C : OrientedCycle G) (x : StationaryState V A) :
    Prop :=
  (∀ s ∈ C.walk.arrows, 0 < stepSignedFlow G x s) ∨
    (∀ s ∈ C.walk.arrows, stepSignedFlow G x s < 0)

/-- Characterization of `HasNonzeroCycleFlow` in terms of `forwardArcs` and `backwardArcs`. -/
theorem hasNonzeroCycleFlow_iff_arcs [DecidableEq A] {G : HeatingNetwork V A}
    (C : OrientedCycle G) (x : StationaryState V A) :
    HasNonzeroCycleFlow C x ↔
      ((∀ a ∈ C.forwardArcs, 0 < x.flow a) ∧ (∀ a ∈ C.backwardArcs, x.flow a < 0)) ∨
        ((∀ a ∈ C.forwardArcs, x.flow a < 0) ∧ (∀ a ∈ C.backwardArcs, 0 < x.flow a)) := by
  constructor
  · rintro (hp | hn)
    · refine Or.inl ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · obtain ⟨s, hs, hf, rfl⟩ := (C.mem_forwardArcs).mp ha
        have hlt := hp s hs; rw [stepSignedFlow, hf] at hlt; exact hlt
      · obtain ⟨s, hs, hf, rfl⟩ := (C.mem_backwardArcs).mp ha
        have hlt := hp s hs; simp only [stepSignedFlow, hf, Bool.false_eq_true, ↓reduceIte] at hlt
        linarith
    · refine Or.inr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · obtain ⟨s, hs, hf, rfl⟩ := (C.mem_forwardArcs).mp ha
        have hlt := hn s hs; rw [stepSignedFlow, hf] at hlt; exact hlt
      · obtain ⟨s, hs, hf, rfl⟩ := (C.mem_backwardArcs).mp ha
        have hlt := hn s hs; simp only [stepSignedFlow, hf, Bool.false_eq_true, ↓reduceIte] at hlt
        linarith
  · rintro (⟨hF, hB⟩ | ⟨hF, hB⟩)
    · exact Or.inl fun s hs ↦ by
        by_cases hf : residualStepFwd G s = true
        · simp [stepSignedFlow, hf, hF _ ((C.mem_forwardArcs).mpr ⟨s, hs, hf, rfl⟩)]
        · have hff := Bool.eq_false_iff.mpr hf
          simp [stepSignedFlow, hff, hB _ ((C.mem_backwardArcs).mpr ⟨s, hs, hff, rfl⟩)]
    · exact Or.inr fun s hs ↦ by
        by_cases hf : residualStepFwd G s = true
        · simp [stepSignedFlow, hf, hF _ ((C.mem_forwardArcs).mpr ⟨s, hs, hf, rfl⟩)]
        · have hff := Bool.eq_false_iff.mpr hf
          simp [stepSignedFlow, hff, hB _ ((C.mem_backwardArcs).mpr ⟨s, hs, hff, rfl⟩)]

private lemma list_sum_pos_of_nonneg_of_exists_pos {α : Type*} {l : List α} {f : α → ℝ}
    (hge : ∀ x ∈ l, 0 ≤ f x) (hex : ∃ x ∈ l, 0 < f x) : 0 < (l.map f).sum := by
  induction l with
  | nil => obtain ⟨_, hx, _⟩ := hex; simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons, List.map_cons, List.sum_cons] at hge hex ⊢
    obtain ⟨x, hx, hfx⟩ := hex; rcases hx with rfl | hxs
    · linarith [List.sum_nonneg fun r hr ↦ by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr; exact hge z (Or.inr hz)]
    · linarith [hge y (Or.inl rfl), ih (fun z hz ↦ hge z (Or.inr hz)) ⟨x, hxs, hfx⟩]

private lemma no_strict_sign_cycle [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} (hP : P.IsPhysical)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x) {C : OrientedCycle G}
    (hpipe : C.AllPipes) (sgn : ℝ)
    (hge : ∀ s ∈ C.walk.arrows, 0 ≤ sgn * stepSignedFlow G x s)
    (hex : ∃ s ∈ C.walk.arrows, 0 < sgn * stepSignedFlow G x s) : False := by
  have hzero := residualWalkSum_pipe_friction_eq_zero hx C.walk hpipe
  have hstep (s) : (if residualStepFwd G s then
      P.zeta (residualStepArc G s) * x.flow (residualStepArc G s) * |x.flow (residualStepArc G s)|
    else -(P.zeta (residualStepArc G s) * x.flow (residualStepArc G s) *
      |x.flow (residualStepArc G s)|)) =
      P.zeta (residualStepArc G s) * stepSignedFlow G x s * |stepSignedFlow G x s| := by
    by_cases hf : residualStepFwd G s = true <;> [simp [stepSignedFlow, hf];
      (have hff := Bool.eq_false_iff.mpr hf; simp [stepSignedFlow, hff, abs_neg])]
  rw [residualWalkSum_def, List.map_congr_left fun s _ ↦ hstep s] at hzero
  have hpos := list_sum_pos_of_nonneg_of_exists_pos (f := fun s ↦
      P.zeta (residualStepArc G s) * (sgn * stepSignedFlow G x s) * |stepSignedFlow G x s|)
    (fun s hs ↦ by have hz := hP.zeta_pos _ (hpipe s hs); have hsf := hge s hs; positivity)
    (by obtain ⟨s, hs, hsf⟩ := hex; have hz := hP.zeta_pos _ (hpipe s hs)
        have ha : 0 < |stepSignedFlow G x s| := abs_pos.mpr fun h0 ↦ by
          rw [h0, mul_zero] at hsf; exact lt_irrefl 0 hsf
        exact ⟨s, hs, by positivity⟩)
  have hmap : C.walk.arrows.map (fun s ↦
      P.zeta (residualStepArc G s) * (sgn * stepSignedFlow G x s) * |stepSignedFlow G x s|) =
      C.walk.arrows.map (fun s ↦ sgn *
        (P.zeta (residualStepArc G s) * stepSignedFlow G x s * |stepSignedFlow G x s|)) :=
    List.map_congr_left fun _ _ ↦ by ring
  rw [hmap, sum_map_mul_left, hzero, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- No oriented pipe cycle in a physical feasible state can carry strictly unidirectional nonzero
mass flow on every step. -/
theorem no_nonzero_cycle_flow [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    {P : StationaryParams G} (hP : P.IsPhysical) {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {C : OrientedCycle G} (hpipe : C.AllPipes) :
    ¬ HasNonzeroCycleFlow C x := by
  intro hnz; obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil C.walk.arrows C.isCycle.arrows_ne_nil
  rcases hnz with hp | hn
  · exact no_strict_sign_cycle hP hx hpipe 1
      (fun s hs ↦ by linarith [hp s hs]) ⟨s₀, hs₀, by linarith [hp s₀ hs₀]⟩
  · exact no_strict_sign_cycle hP hx hpipe (-1)
      (fun s hs ↦ by linarith [hn s hs]) ⟨s₀, hs₀, by linarith [hn s₀ hs₀]⟩

/-- No oriented cycle in the supply pipe subnetwork can carry strictly unidirectional nonzero
mass flow. -/
theorem no_nonzero_cycle_flow_supply [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    {P : StationaryParams G} (hP : P.IsPhysical) {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {C : OrientedCycle G} (hS : C.InSupply) :
    ¬ HasNonzeroCycleFlow C x := no_nonzero_cycle_flow hP hx (C.allPipes_of_inSupply hS)

/-- No oriented cycle in the return pipe subnetwork can carry strictly unidirectional nonzero
mass flow. -/
theorem no_nonzero_cycle_flow_return [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    {P : StationaryParams G} (hP : P.IsPhysical) {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {C : OrientedCycle G} (hR : C.InReturn) :
    ¬ HasNonzeroCycleFlow C x := no_nonzero_cycle_flow hP hx (C.allPipes_of_inReturn hR)

private lemma sum_eq_card_of_mem_zero_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) (hgt : (s.card : ℝ) - 1 < ∑ a ∈ s, f a) :
    ∀ a ∈ s, f a = 1 := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨a₀, ha₀, hne⟩ := hnot
  have ha0 : f a₀ = 0 := (hf a₀ ha₀).resolve_right hne
  have hrest : ∑ a ∈ s.erase a₀, f a ≤ ((s.erase a₀).card : ℝ) := by
    calc ∑ a ∈ s.erase a₀, f a ≤ ∑ _a ∈ s.erase a₀, (1 : ℝ) := Finset.sum_le_sum fun a ha ↦ by
            rcases hf a (Finset.mem_of_mem_erase ha) with h0 | h1 <;> linarith
      _ = ((s.erase a₀).card : ℝ) := by simp
  have hcard : ((s.erase a₀).card : ℝ) = (s.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem ha₀, Nat.cast_sub (Finset.card_pos.mpr ⟨a₀, ha₀⟩), Nat.cast_one]
  linarith [(Finset.add_sum_erase s f ha₀).symm]

private lemma cycle_bin_all_eq_one_of_gt [DecidableEq A] {G : HeatingNetwork V A}
    (C : OrientedCycle G) {fF fB : A → ℝ}
    (hfF : ∀ a, fF a = 0 ∨ fF a = 1) (hfB : ∀ a, fB a = 0 ∨ fB a = 1)
    (hgt : (C.len : ℝ) - 1 < (∑ a ∈ C.forwardArcs, fF a) + (∑ a ∈ C.backwardArcs, fB a)) :
    (∀ a ∈ C.forwardArcs, fF a = 1) ∧ (∀ a ∈ C.backwardArcs, fB a = 1) := by
  have hleF : ∑ a ∈ C.forwardArcs, fF a ≤ C.forwardArcs.card := by
    calc ∑ a ∈ C.forwardArcs, fF a ≤ ∑ _a ∈ C.forwardArcs, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ by rcases hfF a with h | h <;> linarith
      _ = C.forwardArcs.card := by simp
  have hleB : ∑ a ∈ C.backwardArcs, fB a ≤ C.backwardArcs.card := by
    calc ∑ a ∈ C.backwardArcs, fB a ≤ ∑ _a ∈ C.backwardArcs, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ by rcases hfB a with h | h <;> linarith
      _ = C.backwardArcs.card := by simp
  have hcard : (C.forwardArcs.card : ℝ) + C.backwardArcs.card = C.len := by
    exact_mod_cast C.card_forwardArcs_add_backwardArcs
  exact ⟨sum_eq_card_of_mem_zero_one (fun a _ ↦ hfF a) (by linarith),
    sum_eq_card_of_mem_zero_one (fun a _ ↦ hfB a) (by linarith)⟩

/-- Forward valid cycle inequality on any pipe cycle `C` carrying nonzero flow on at least one
arc: `∑_{a ∈ forwardArcs} bPos a + ∑_{a ∈ backwardArcs} bNeg a ≤ |C| - 1`. -/
theorem cycle_bin_forward_le [Fintype A] [DecidableEq V] [DecidableEq A]
    {G : HeatingNetwork V A} {P : StationaryParams G} (hP : P.IsPhysical)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x) {C : OrientedCycle G}
    (hpipe : C.AllPipes) (hne : ∃ s ∈ C.walk.arrows, x.flow (residualStepArc G s) ≠ 0) :
    (∑ a ∈ C.forwardArcs, x.bPos a) + (∑ a ∈ C.backwardArcs, x.bNeg a) ≤ (C.len : ℝ) - 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨hF, hB⟩ := cycle_bin_all_eq_one_of_gt C (fun a ↦ (hx.bin_all a).1)
    (fun a ↦ (hx.bin_all a).2.1) hgt
  have hge : ∀ s ∈ C.walk.arrows, 0 ≤ 1 * stepSignedFlow G x s := fun s hs ↦ by
    by_cases hf : residualStepFwd G s = true
    · simp only [one_mul, stepSignedFlow, hf, ↓reduceIte]
      exact hx.flow_nonneg_of_bPos_one (hF _ ((C.mem_forwardArcs).mpr ⟨s, hs, hf, rfl⟩))
    · have hff := Bool.eq_false_iff.mpr hf
      simp only [one_mul, stepSignedFlow, hff, Bool.false_eq_true, ↓reduceIte]
      linarith [hx.flow_nonpos_of_bNeg_one (hB _ ((C.mem_backwardArcs).mpr ⟨s, hs, hff, rfl⟩))]
  obtain ⟨s₀, hs₀, hne₀⟩ := hne
  exact no_strict_sign_cycle hP hx hpipe 1 hge ⟨s₀, hs₀, lt_of_le_of_ne (hge s₀ hs₀)
    (Ne.symm (by by_cases hf : residualStepFwd G s₀ = true <;> simp [stepSignedFlow, hf, hne₀]))⟩

/-- Backward valid cycle inequality on any pipe cycle `C` carrying nonzero flow on at least one
arc: `∑_{a ∈ forwardArcs} bNeg a + ∑_{a ∈ backwardArcs} bPos a ≤ |C| - 1`. -/
theorem cycle_bin_backward_le [Fintype A] [DecidableEq V] [DecidableEq A]
    {G : HeatingNetwork V A} {P : StationaryParams G} (hP : P.IsPhysical)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x) {C : OrientedCycle G}
    (hpipe : C.AllPipes) (hne : ∃ s ∈ C.walk.arrows, x.flow (residualStepArc G s) ≠ 0) :
    (∑ a ∈ C.forwardArcs, x.bNeg a) + (∑ a ∈ C.backwardArcs, x.bPos a) ≤ (C.len : ℝ) - 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨hF, hB⟩ := cycle_bin_all_eq_one_of_gt C (fun a ↦ (hx.bin_all a).2.1)
    (fun a ↦ (hx.bin_all a).1) hgt
  have hge : ∀ s ∈ C.walk.arrows, 0 ≤ (-1) * stepSignedFlow G x s := fun s hs ↦ by
    by_cases hf : residualStepFwd G s = true
    · simp only [stepSignedFlow, hf, ↓reduceIte]
      linarith [hx.flow_nonpos_of_bNeg_one (hF _ ((C.mem_forwardArcs).mpr ⟨s, hs, hf, rfl⟩))]
    · have hff := Bool.eq_false_iff.mpr hf
      simp only [stepSignedFlow, hff, Bool.false_eq_true, ↓reduceIte]
      linarith [hx.flow_nonneg_of_bPos_one (hB _ ((C.mem_backwardArcs).mpr ⟨s, hs, hff, rfl⟩))]
  obtain ⟨s₀, hs₀, hne₀⟩ := hne
  exact no_strict_sign_cycle hP hx hpipe (-1) hge ⟨s₀, hs₀, lt_of_le_of_ne (hge s₀ hs₀)
    (Ne.symm (by by_cases hf : residualStepFwd G s₀ = true <;> simp [stepSignedFlow, hf, hne₀]))⟩

/-- Under positive pipe heat loss `0 < μ_a ℓ_a`, any pipe whose endpoint node temperatures
strictly exceed ambient temperature `τ` must carry nonzero mass flow `m_a ≠ 0`. -/
theorem flow_ne_zero_of_nodeTemp_gt_ambient [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    {P : StationaryParams G} (hP : P.IsPhysical) {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {a : A} (hp : (G.kind a).isPipe = true)
    (hloss : 0 < P.heatLoss a * P.length a)
    (hs : P.ambientTemp < x.nodeTemp (G.src a)) (ht : P.ambientTemp < x.nodeTemp (G.tgt a)) :
    x.flow a ≠ 0 := by
  intro hz
  have hpt := hx.pipe_temp a hp; rw [hz, abs_zero, zero_mul, zero_mul] at hpt
  have hcoef : 0 < P.heatLoss a * P.length a / P.heatCap := div_pos hloss hP.heatCap_pos
  have hstart : P.ambientTemp < x.startTemp a := by
    rw [hx.pipe_startTemp a hp]
    rcases (hx.bin_all a).1 with h0 | h1
    · have hN : x.bNeg a = 1 := by linarith [(hx.bin_all a).2.2]
      rw [h0, hN]; linarith
    · have hN : x.bNeg a = 0 := by linarith [(hx.bin_all a).2.2]
      rw [h1, hN]; linarith
  have hpos : 0 < (P.heatLoss a * P.length a / P.heatCap) * (x.startTemp a - P.ambientTemp) :=
    mul_pos hcoef (sub_pos.mpr hstart)
  linarith

end CycleProperties

/-! ### 3. Supply-Return Symmetry and Mass-Flow Equality -/

section SupplyReturnSymmetry

variable {V A : Type*}

/-- Involutive structural correspondence between the supply and return parts of a heating
network, reversing pipe orientations and pairing non-pipe endpoints. -/
structure SupplyReturnSymmetry (G : HeatingNetwork V A) where
  /-- Bijection pairing each supply node with its corresponding return node (and vice versa). -/
  mirrorNode : V → V
  /-- `mirrorNode` is an involution on vertices. -/
  mirrorNode_involutive : Function.Involutive mirrorNode
  /-- `mirrorNode` exchanges the supply and return vertex partitions. -/
  part_mirrorNode : ∀ v, G.part (mirrorNode v) =
    match G.part v with | .supply => .returnPart | .returnPart => .supply
  /-- Involution pairing each supply pipe with its corresponding return pipe. -/
  mirrorPipe : A → A
  /-- `mirrorPipe` is involutive on pipe arcs. -/
  mirrorPipe_involutive : ∀ a, (G.kind a).isPipe = true → mirrorPipe (mirrorPipe a) = a
  /-- Mirroring a supply pipe produces a return pipe. -/
  kind_mirrorPipe_supply : ∀ {a}, G.kind a = .supplyPipe → G.kind (mirrorPipe a) = .returnPipe
  /-- Mirroring a return pipe produces a supply pipe. -/
  kind_mirrorPipe_return : ∀ {a}, G.kind a = .returnPipe → G.kind (mirrorPipe a) = .supplyPipe
  /-- Paired supply and return pipes have reversed endpoints under `mirrorNode`. -/
  src_mirrorPipe : ∀ {a}, (G.kind a).isPipe = true → G.src (mirrorPipe a) = mirrorNode (G.tgt a)
  /-- Paired supply and return pipes have reversed target endpoints under `mirrorNode`. -/
  tgt_mirrorPipe : ∀ {a}, (G.kind a).isPipe = true → G.tgt (mirrorPipe a) = mirrorNode (G.src a)
  /-- Every non-pipe (heating or demand) arc connects a vertex to its `mirrorNode`. -/
  nonPipe_connects_mirror : ∀ {b}, (G.kind b).isPipe = false → G.tgt b = mirrorNode (G.src b)

namespace SupplyReturnSymmetry

@[simp, grind =] theorem mirrorNode_mirrorNode {G : HeatingNetwork V A}
    (S : SupplyReturnSymmetry G) (v : V) : S.mirrorNode (S.mirrorNode v) = v :=
  S.mirrorNode_involutive v
/-- `mirrorNode` is injective. -/
theorem mirrorNode_injective {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) :
    Function.Injective S.mirrorNode := S.mirrorNode_involutive.injective
@[simp, grind =] theorem mirrorNode_eq_iff {G : HeatingNetwork V A}
    (S : SupplyReturnSymmetry G) {u v : V} : S.mirrorNode u = S.mirrorNode v ↔ u = v :=
  S.mirrorNode_injective.eq_iff
/-- The mirror of a supply node lies in the return part. -/
theorem part_mirrorNode_supply {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {v : V}
    (hv : G.part v = .supply) : G.part (S.mirrorNode v) = .returnPart := by
  rw [S.part_mirrorNode, hv]
/-- The source of a non-pipe arc equals `mirrorNode` of its target. -/
theorem src_nonPipe_eq {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {b : A}
    (hb : (G.kind b).isPipe = false) : G.src b = S.mirrorNode (G.tgt b) := by
  rw [S.nonPipe_connects_mirror hb, mirrorNode_mirrorNode]

end SupplyReturnSymmetry

private lemma sum_union_eq_of_disjoint [DecidableEq A] {s s₁ s₂ : Finset A} (f : A → ℝ)
    (hun : s = s₁ ∪ s₂) (hdisj : Disjoint s₁ s₂) :
    ∑ a ∈ s, f a = (∑ a ∈ s₁, f a) + (∑ a ∈ s₂, f a) := by rw [hun, Finset.sum_union hdisj]

/-- Node-level pipe flow balance symmetry: at any supply vertex `v`, the net outgoing supply-pipe
flow equals the negated net outgoing return-pipe flow at `S.mirrorNode v`. -/
theorem node_flow_sup_ret [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    (S : SupplyReturnSymmetry G) {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {v : V} (hv : G.part v = .supply) :
    (∑ a ∈ G.outSupplyArcs v, x.flow a) - (∑ a ∈ G.inSupplyArcs v, x.flow a) =
      -((∑ a ∈ G.outReturnArcs (S.mirrorNode v), x.flow a) -
        (∑ a ∈ G.inReturnArcs (S.mirrorNode v), x.flow a)) := by
  classical
  have hvR := S.part_mirrorNode_supply hv
  let outD : Finset A := Finset.univ.filter fun b ↦ G.src b = v ∧ (G.kind b).isPipe = false
  let inH : Finset A := Finset.univ.filter fun b ↦ G.tgt b = v ∧ (G.kind b).isPipe = false
  have houtS := sum_union_eq_of_disjoint x.flow (s := G.outArcs v) (s₁ := G.outSupplyArcs v)
    (s₂ := outD) (by
      ext a; simp only [HeatingNetwork.mem_outArcs, Finset.mem_union,
        HeatingNetwork.mem_outSupplyArcs, Finset.mem_filter, Finset.mem_univ, true_and, outD]
      refine ⟨fun hs ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
      cases hk : G.kind a
      · exact Or.inl ⟨hs, rfl⟩
      · have h := (G.src_tgt_of_returnPipe hk).1; rw [hs, hv] at h; cases h
      · have h := (G.src_tgt_of_heating hk).1; rw [hs, hv] at h; cases h
      · exact Or.inr ⟨hs, rfl⟩)
    (Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      rw [HeatingNetwork.mem_outSupplyArcs] at h1
      simp only [Finset.mem_filter, outD] at h2; simp [h1.2] at h2)
  have hinS := sum_union_eq_of_disjoint x.flow (s := G.inArcs v) (s₁ := G.inSupplyArcs v)
    (s₂ := inH) (by
      ext a; simp only [HeatingNetwork.mem_inArcs, Finset.mem_union,
        HeatingNetwork.mem_inSupplyArcs, Finset.mem_filter, Finset.mem_univ, true_and, inH]
      refine ⟨fun ht ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
      cases hk : G.kind a
      · exact Or.inl ⟨ht, rfl⟩
      · have h := (G.src_tgt_of_returnPipe hk).2; rw [ht, hv] at h; cases h
      · exact Or.inr ⟨ht, rfl⟩
      · have h := (G.src_tgt_of_demand hk).2; rw [ht, hv] at h; cases h)
    (Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      rw [HeatingNetwork.mem_inSupplyArcs] at h1
      simp only [Finset.mem_filter, inH] at h2; simp [h1.2] at h2)
  have houtR := sum_union_eq_of_disjoint x.flow (s := G.outArcs (S.mirrorNode v))
    (s₁ := G.outReturnArcs (S.mirrorNode v)) (s₂ := inH) (by
      ext a; simp only [HeatingNetwork.mem_outArcs, Finset.mem_union,
        HeatingNetwork.mem_outReturnArcs, Finset.mem_filter, Finset.mem_univ, true_and, inH]
      refine ⟨fun hs ↦ ?_, by
        rintro (⟨hs, _⟩ | ⟨ht, hnp⟩) <;> [exact hs; rw [S.src_nonPipe_eq hnp, ht]]⟩
      cases hk : G.kind a
      · have h := (G.src_tgt_of_supplyPipe hk).1; rw [hs, hvR] at h; cases h
      · exact Or.inl ⟨hs, rfl⟩
      · exact Or.inr ⟨by rw [S.nonPipe_connects_mirror (by simp [hk]), hs,
          S.mirrorNode_mirrorNode], rfl⟩
      · have h := (G.src_tgt_of_demand hk).1; rw [hs, hvR] at h; cases h)
    (Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      rw [HeatingNetwork.mem_outReturnArcs] at h1
      simp only [Finset.mem_filter, inH] at h2; simp [h1.2] at h2)
  have hinR := sum_union_eq_of_disjoint x.flow (s := G.inArcs (S.mirrorNode v))
    (s₁ := G.inReturnArcs (S.mirrorNode v)) (s₂ := outD) (by
      ext a; simp only [HeatingNetwork.mem_inArcs, Finset.mem_union,
        HeatingNetwork.mem_inReturnArcs, Finset.mem_filter, Finset.mem_univ, true_and, outD]
      refine ⟨fun ht ↦ ?_, by
        rintro (⟨ht, _⟩ | ⟨hs, hnp⟩) <;> [exact ht; rw [S.nonPipe_connects_mirror hnp, hs]]⟩
      cases hk : G.kind a
      · have h := (G.src_tgt_of_supplyPipe hk).2; rw [ht, hvR] at h; cases h
      · exact Or.inl ⟨ht, rfl⟩
      · have h := (G.src_tgt_of_heating hk).2; rw [ht, hvR] at h; cases h
      · exact Or.inr ⟨by rw [S.src_nonPipe_eq (by simp [hk]), ht,
          S.mirrorNode_mirrorNode], rfl⟩)
    (Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      rw [HeatingNetwork.mem_inReturnArcs] at h1
      simp only [Finset.mem_filter, outD] at h2; simp [h1.2] at h2)
  linarith [hx.mass_conservation v, hx.mass_conservation (S.mirrorNode v)]

private lemma sum_return_mirror_eq_supply [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    (S : SupplyReturnSymmetry G) (f : A → ℝ) (v : V) :
    (∑ b ∈ G.outReturnArcs (S.mirrorNode v), f b) =
        (∑ a ∈ G.inSupplyArcs v, f (S.mirrorPipe a)) ∧
      (∑ b ∈ G.inReturnArcs (S.mirrorNode v), f b) =
        (∑ a ∈ G.outSupplyArcs v, f (S.mirrorPipe a)) := by
  refine ⟨Finset.sum_nbij' (fun b ↦ S.mirrorPipe b) (fun a ↦ S.mirrorPipe a) ?_ ?_ ?_ ?_ ?_,
    Finset.sum_nbij' (fun b ↦ S.mirrorPipe b) (fun a ↦ S.mirrorPipe a) ?_ ?_ ?_ ?_ ?_⟩
  · intro b hb; simp only [HeatingNetwork.mem_outReturnArcs] at hb ⊢
    rw [HeatingNetwork.mem_inSupplyArcs]
    exact ⟨by rw [S.tgt_mirrorPipe (by simp [hb.2]), hb.1, S.mirrorNode_mirrorNode],
      S.kind_mirrorPipe_return hb.2⟩
  · intro a ha; simp only [HeatingNetwork.mem_inSupplyArcs] at ha ⊢
    rw [HeatingNetwork.mem_outReturnArcs]
    exact ⟨by rw [S.src_mirrorPipe (by simp [ha.2]), ha.1], S.kind_mirrorPipe_supply ha.2⟩
  · intro b hb; simp only [HeatingNetwork.mem_outReturnArcs] at hb
    exact S.mirrorPipe_involutive b (by simp [hb.2])
  · intro a ha; simp only [HeatingNetwork.mem_inSupplyArcs] at ha
    exact S.mirrorPipe_involutive a (by simp [ha.2])
  · intro b hb; simp only [HeatingNetwork.mem_outReturnArcs] at hb
    rw [S.mirrorPipe_involutive b (by simp [hb.2])]
  · intro b hb; simp only [HeatingNetwork.mem_inReturnArcs] at hb ⊢
    rw [HeatingNetwork.mem_outSupplyArcs]
    exact ⟨by rw [S.src_mirrorPipe (by simp [hb.2]), hb.1, S.mirrorNode_mirrorNode],
      S.kind_mirrorPipe_return hb.2⟩
  · intro a ha; simp only [HeatingNetwork.mem_outSupplyArcs] at ha ⊢
    rw [HeatingNetwork.mem_inReturnArcs]
    exact ⟨by rw [S.tgt_mirrorPipe (by simp [ha.2]), ha.1], S.kind_mirrorPipe_supply ha.2⟩
  · intro b hb; simp only [HeatingNetwork.mem_inReturnArcs] at hb
    exact S.mirrorPipe_involutive b (by simp [hb.2])
  · intro a ha; simp only [HeatingNetwork.mem_outSupplyArcs] at ha
    exact S.mirrorPipe_involutive a (by simp [ha.2])
  · intro b hb; simp only [HeatingNetwork.mem_inReturnArcs] at hb
    rw [S.mirrorPipe_involutive b (by simp [hb.2])]

private lemma mul_abs_lt_mul_abs {x y : ℝ} (h : x < y) : x * |x| < y * |y| := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    [rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith;
     rw [abs_of_neg (lt_of_not_ge hx), abs_of_nonneg hy];
     rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy)]] <;> nlinarith

private def mirrorSupplyStep {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G)
    {u w : V} (e : TauCeti.ResidualHom G.Hom u w) (hk : match e with
      | .inl a => G.kind a.1 = .supplyPipe | .inr a => G.kind a.1 = .supplyPipe) :
    TauCeti.ResidualHom G.Hom (S.mirrorNode u) (S.mirrorNode w) :=
  match e with
  | .inl ⟨a, hs, ht⟩ => .inr ⟨S.mirrorPipe a,
      by rw [S.src_mirrorPipe (by simp [hk]), ht], by rw [S.tgt_mirrorPipe (by simp [hk]), hs]⟩
  | .inr ⟨a, hs, ht⟩ => .inl ⟨S.mirrorPipe a,
      by rw [S.src_mirrorPipe (by simp [hk]), ht], by rw [S.tgt_mirrorPipe (by simp [hk]), hs]⟩

private lemma walk_step_friction_pos {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G)
    (P : StationaryParams G) (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    (x : StationaryState V A) {u₁ u₂ u w : V}
    (wS : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) u₁ u)
    (wR : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) u₂ (S.mirrorNode u))
    (e : TauCeti.ResidualHom G.Hom u w) (hk : match e with
      | .inl a => G.kind a.1 = .supplyPipe | .inr a => G.kind a.1 = .supplyPipe)
    (hdiff : 0 < (match e with
      | .inl a => x.flow a.1 - x.flow (S.mirrorPipe a.1)
      | .inr a => -(x.flow a.1 - x.flow (S.mirrorPipe a.1)))) :
    0 < (residualWalkSum G (fun b ↦ P.zeta b * x.flow b * |x.flow b|) (wS.cons e) +
        residualWalkSum G (fun b ↦ P.zeta b * x.flow b * |x.flow b|)
          (wR.cons (mirrorSupplyStep S e hk))) -
      (residualWalkSum G (fun b ↦ P.zeta b * x.flow b * |x.flow b|) wS +
        residualWalkSum G (fun b ↦ P.zeta b * x.flow b * |x.flow b|) wR) := by
  rw [residualWalkSum_cons, residualWalkSum_cons]
  rcases e with ⟨a, _, _⟩ | ⟨a, _, _⟩
  · have hz := hP.zeta_pos a (by simp [hk])
    have hlt := mul_abs_lt_mul_abs (show x.flow (S.mirrorPipe a) < x.flow a by linarith)
    dsimp only [mirrorSupplyStep, residualStepVal]; rw [hzeta hk]; nlinarith
  · have hz := hP.zeta_pos a (by simp [hk])
    have hlt := mul_abs_lt_mul_abs (show x.flow a < x.flow (S.mirrorPipe a) by linarith)
    dsimp only [mirrorSupplyStep, residualStepVal]; rw [hzeta hk]; nlinarith

/-- Supply--return mass-flow equality: in any finite symmetric heating network with equal paired
pipe resistances `P.zeta (S.mirrorPipe a) = P.zeta a`, every feasible state satisfies
`x.flow a = x.flow (S.mirrorPipe a)` on all supply pipes `a`. -/
theorem supply_return_flow_eq [Finite V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {P : StationaryParams G}
    (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    {a : A} (ha : G.kind a = .supplyPipe) :
    x.flow a = x.flow (S.mirrorPipe a) := by
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hne
  let d : A → ℝ := fun e ↦ x.flow e - x.flow (S.mirrorPipe e)
  have hcons (v : V) (hv : G.part v = .supply) :
      (∑ e ∈ G.outSupplyArcs v, max (d e) 0) + (∑ e ∈ G.inSupplyArcs v, max (-d e) 0) =
        (∑ e ∈ G.inSupplyArcs v, max (d e) 0) + (∑ e ∈ G.outSupplyArcs v, max (-d e) 0) := by
    have hnr := node_flow_sup_ret S hx hv
    obtain ⟨h1, h2⟩ := sum_return_mirror_eq_supply S x.flow v; rw [h1, h2] at hnr
    have hsplit (r : ℝ) : r = max r 0 - max (-r) 0 := by
      rcases le_total r 0 with hr | hr <;>
        [rw [max_eq_right hr, max_eq_left (by linarith)];
         rw [max_eq_left hr, max_eq_right (by linarith)]] <;> ring
    have hd_sum : (∑ e ∈ G.outSupplyArcs v, d e) - (∑ e ∈ G.inSupplyArcs v, d e) = 0 := by
      simp only [d, Finset.sum_sub_distrib]; linarith
    have hs (s : Finset A) : ∑ e ∈ s, d e =
        (∑ e ∈ s, max (d e) 0) - (∑ e ∈ s, max (-d e) 0) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ ↦ hsplit (d e)
    linarith [hs (G.outSupplyArcs v), hs (G.inSupplyArcs v)]
  let GoodStep (u w : V) := {e : TauCeti.ResidualHom G.Hom u w //
    (match e with | .inl b => G.kind b.1 = .supplyPipe | .inr b => G.kind b.1 = .supplyPipe) ∧
    0 < (match e with | .inl b => d b.1 | .inr b => -d b.1)}
  have hnext (v : V) (hv : G.part v = .supply) :
      (∃ u, Nonempty (GoodStep u v)) → ∃ w, G.part w = .supply ∧ Nonempty (GoodStep v w) := by
    rintro ⟨u, ⟨⟨e, hk_e, hd_e⟩⟩⟩
    have hpos_in : 0 < (∑ b ∈ G.inSupplyArcs v, max (d b) 0) +
        (∑ b ∈ G.outSupplyArcs v, max (-d b) 0) := by
      have h0a := Finset.sum_nonneg fun b (_ : b ∈ G.inSupplyArcs v) ↦ le_max_right (d b) 0
      have h0b := Finset.sum_nonneg fun b (_ : b ∈ G.outSupplyArcs v) ↦ le_max_right (-d b) 0
      rcases e with ⟨b, _, ht⟩ | ⟨b, hs, _⟩
      · have hle := Finset.single_le_sum (fun z _ ↦ le_max_right (d z) 0)
          ((HeatingNetwork.mem_inSupplyArcs G).mpr ⟨ht, hk_e⟩)
        linarith [le_max_left (d b) 0]
      · have hle := Finset.single_le_sum (fun z _ ↦ le_max_right (-d z) 0)
          ((HeatingNetwork.mem_outSupplyArcs G).mpr ⟨hs, hk_e⟩)
        linarith [le_max_left (-d b) 0]
    rw [← hcons v hv] at hpos_in
    rcases exists_pos_of_sum_add_pos hpos_in with ⟨b, hb, hbp⟩ | ⟨b, hb, hbp⟩
    · rw [HeatingNetwork.mem_outSupplyArcs] at hb
      have hdb : 0 < d b := by
        rcases le_total (d b) 0 with hle | _ <;>
          [simp [max_eq_right hle] at hbp; linarith [max_eq_left (by linarith : 0 ≤ d b)]]
      exact ⟨G.tgt b, (G.src_tgt_of_supplyPipe hb.2).2, ⟨⟨.inl ⟨b, hb.1, rfl⟩, hb.2, hdb⟩⟩⟩
    · rw [HeatingNetwork.mem_inSupplyArcs] at hb
      have hdb : 0 < -d b := by
        rcases le_total (-d b) 0 with hle | _ <;>
          [simp [max_eq_right hle] at hbp; linarith [max_eq_left (by linarith : 0 ≤ -d b)]]
      exact ⟨G.src b, (G.src_tgt_of_supplyPipe hb.2).1, ⟨⟨.inr ⟨b, rfl, hb.1⟩, hb.2, hdb⟩⟩⟩
  obtain ⟨v₀, hv₀, huv₀⟩ : ∃ v₀, G.part v₀ = .supply ∧ ∃ u, Nonempty (GoodStep u v₀) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
    · exact ⟨G.src a, (G.src_tgt_of_supplyPipe ha).1, G.tgt a,
        ⟨⟨.inr ⟨a, rfl, rfl⟩, ha, by linarith⟩⟩⟩
    · exact ⟨G.tgt a, (G.src_tgt_of_supplyPipe ha).2, G.src a,
        ⟨⟨.inl ⟨a, rfl, rfl⟩, ha, hgt⟩⟩⟩
  let State := {v : V // G.part v = .supply ∧ ∃ u, Nonempty (GoodStep u v)}
  let stepFn (s : State) : Σ s' : State, GoodStep s.1 s'.1 :=
    let h := hnext s.1 s.2.1 s.2.2; let hw := Classical.choose_spec h
    let st := Classical.choice hw.2; ⟨⟨Classical.choose h, hw.1, s.1, ⟨st⟩⟩, st⟩
  let iter : ℕ → State := Nat.rec ⟨v₀, hv₀, huv₀⟩ (fun _ s ↦ (stepFn s).1)
  let iterStep (n : ℕ) : GoodStep (iter n).1 (iter (n + 1)).1 := (stepFn (iter n)).2
  obtain ⟨i₀, j₀, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) ↦ (iter i.1).1) (by simp)
  obtain ⟨i, j, hij_lt, hveq⟩ : ∃ i j : ℕ, i < j ∧ (iter i).1 = (iter j).1 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with h | h
    · exact ⟨i₀.1, j₀.1, h, hij_eq⟩
    · exact ⟨j₀.1, i₀.1, h, hij_eq.symm⟩
  let fric : A → ℝ := fun b ↦ P.zeta b * x.flow b * |x.flow b|
  have hwalk : ∀ m : ℕ, ∃ (w : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) (iter i).1
      (iter (i + m)).1) (wR : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom)
        (S.mirrorNode (iter i).1) (S.mirrorNode (iter (i + m)).1)),
      (∀ s ∈ w.arrows, (G.kind (residualStepArc G s)).isPipe = true) ∧
      (∀ s ∈ wR.arrows, (G.kind (residualStepArc G s)).isPipe = true) ∧
      (0 ≤ residualWalkSum G fric w + residualWalkSum G fric wR) ∧
      (0 < m → 0 < residualWalkSum G fric w + residualWalkSum G fric wR) := by
    intro m; induction m with
    | zero => exact ⟨TauCeti.ArrowWalk.nil _, TauCeti.ArrowWalk.nil _,
        fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, by simp, fun h ↦ by omega⟩
    | succ m ih =>
      obtain ⟨w, wR, hp, hpR, hnn, _⟩ := ih
      rcases iterStep (i + m) with ⟨e, hk, hd⟩
      have hinc := walk_step_friction_pos S P hP hzeta x w wR e hk hd
      refine ⟨w.cons e, wR.cons (mirrorSupplyStep S e hk), fun s hs ↦ ?_, fun s hs ↦ ?_,
        by linarith, fun _ ↦ by linarith⟩
      · rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact hp s hs
        · rcases e with ⟨b, _, _⟩ | ⟨b, _, _⟩ <;> simp [residualStepArc, hk]
      · rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact hpR s hs
        · rcases e with ⟨b, _, _⟩ | ⟨b, _, _⟩ <;>
            simp [mirrorSupplyStep, residualStepArc, S.kind_mirrorPipe_supply hk]
  obtain ⟨w, wR, hp, hpR, _, hpos⟩ := hwalk (j - i)
  have hsum_pos := hpos (by omega); have hij_sum : i + (j - i) = j := by omega
  have hclosed_zero : ∀ {u v : V} (huv : u = v)
      (p : TauCeti.ArrowWalk (TauCeti.ResidualHom G.Hom) u v),
      (∀ s ∈ p.arrows, (G.kind (residualStepArc G s)).isPipe = true) →
      residualWalkSum G fric p = 0 := fun huv p hpp ↦ by
    subst huv; exact residualWalkSum_pipe_friction_eq_zero hx p hpp
  linarith [hclosed_zero (by rw [hij_sum, hveq]) w hp,
    hclosed_zero (by rw [hij_sum, hveq]) wR hpR]

/-- Exact supply--return pressure-difference relation on paired pipes (`S.mirrorPipe a`). -/
theorem pressure_diff_mirror_eq [Finite V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {P : StationaryParams G}
    (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    {a : A} (ha : G.kind a = .supplyPipe) :
    x.pressure (S.mirrorNode (G.src a)) - x.pressure (S.mirrorNode (G.tgt a)) =
      -(x.pressure (G.src a) - x.pressure (G.tgt a)) -
        P.waterDensity * P.gravity *
          ((P.height (G.src a) - P.height (G.tgt a)) +
            (P.height (S.mirrorNode (G.src a)) - P.height (S.mirrorNode (G.tgt a)))) := by
  have hflow := supply_return_flow_eq S hP hzeta hx ha
  have hppS := hx.pipe_pressure a (by simp [ha])
  have hppR := hx.pipe_pressure (S.mirrorPipe a) (by simp [S.kind_mirrorPipe_supply ha])
  rw [S.src_mirrorPipe (by simp [ha]), S.tgt_mirrorPipe (by simp [ha]), hzeta ha, ← hflow] at hppR
  linarith

/-- When paired supply and return nodes have equal endpoint elevations, return pressure differences
equal the negatives of supply pressure differences. -/
theorem pressure_diff_mirror_eq_neg [Finite V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {P : StationaryParams G}
    (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    {a : A} (ha : G.kind a = .supplyPipe)
    (hhS : P.height (G.src a) = P.height (G.tgt a))
    (hhR : P.height (S.mirrorNode (G.src a)) = P.height (S.mirrorNode (G.tgt a))) :
    x.pressure (S.mirrorNode (G.src a)) - x.pressure (S.mirrorNode (G.tgt a)) =
      -(x.pressure (G.src a) - x.pressure (G.tgt a)) := by
  have h := pressure_diff_mirror_eq S hP hzeta hx ha
  rw [hhS, hhR, sub_self, sub_self, add_zero, mul_zero, sub_zero] at h; exact h

/-- Along any supply pipe `a` under equal paired elevations (`h(mirrorNode v) = h v`), the
supply--return difference `(p_{u^S} - p_{u^R}) - (p_{v^S} - p_{v^R})` equals `2 ζ_a m_a |m_a|`. -/
theorem paired_pressure_diff_along_pipe [Finite V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {P : StationaryParams G}
    (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    (hheight : ∀ v, P.height (S.mirrorNode v) = P.height v)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    {a : A} (ha : G.kind a = .supplyPipe) :
    (x.pressure (G.src a) - x.pressure (S.mirrorNode (G.src a))) -
        (x.pressure (G.tgt a) - x.pressure (S.mirrorNode (G.tgt a))) =
      2 * P.zeta a * x.flow a * |x.flow a| := by
  have hflow := supply_return_flow_eq S hP hzeta hx ha
  have hppS := hx.pipe_pressure a (by simp [ha])
  have hppR := hx.pipe_pressure (S.mirrorPipe a) (by simp [S.kind_mirrorPipe_supply ha])
  rw [S.src_mirrorPipe (by simp [ha]), S.tgt_mirrorPipe (by simp [ha]), hzeta ha, ← hflow,
    hheight, hheight] at hppR
  linarith

end SupplyReturnSymmetry

/-! ### 4. Root-Node Pressure Branching Rules (`BranchAll` and `BranchTree`) -/

section BranchingRules

variable {V A : Type*}

private lemma sum_out_sub_in_subset [Fintype A] [DecidableEq V] {G : HeatingNetwork V A}
    {P : StationaryParams G} {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    (S : Finset V) :
    ∑ a : A, ((if G.src a ∈ S then x.flow a else 0) -
        (if G.tgt a ∈ S then x.flow a else 0)) = 0 := by
  classical
  have hsum : ∑ v ∈ S, ((∑ a ∈ G.outArcs v, x.flow a) - (∑ a ∈ G.inArcs v, x.flow a)) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ hx.mass_conservation v
  have hs_out (v : V) : ∑ a ∈ G.outArcs v, x.flow a =
      ∑ a : A, if v = G.src a then x.flow a else 0 := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr
      (by ext a; simp [HeatingNetwork.mem_outArcs, eq_comm]) fun _ _ ↦ rfl
  have hs_in (v : V) : ∑ a ∈ G.inArcs v, x.flow a =
      ∑ a : A, if v = G.tgt a then x.flow a else 0 := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr
      (by ext a; simp [HeatingNetwork.mem_inArcs, eq_comm]) fun _ _ ↦ rfl
  have hout : ∑ v ∈ S, ∑ a ∈ G.outArcs v, x.flow a =
      ∑ a : A, if G.src a ∈ S then x.flow a else 0 := by
    simp_rw [hs_out]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by simp
  have hin : ∑ v ∈ S, ∑ a ∈ G.inArcs v, x.flow a =
      ∑ a : A, if G.tgt a ∈ S then x.flow a else 0 := by
    simp_rw [hs_in]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by simp
  rw [Finset.sum_sub_distrib, hout, hin, ← Finset.sum_sub_distrib] at hsum; exact hsum

/-- Global mass-flow conservation: total heating flow equals total demand flow. -/
theorem sum_flow_heatingArcs_eq_demandArcs [Finite V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) :
    ∑ a ∈ G.heatingArcs, x.flow a = ∑ a ∈ G.demandArcs, x.flow a := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hzero := sum_out_sub_in_subset hx G.supplyNodes
  have h1 (a : A) : ((if G.src a ∈ G.supplyNodes then x.flow a else 0) -
        (if G.tgt a ∈ G.supplyNodes then x.flow a else 0)) =
      (if a ∈ G.demandArcs then x.flow a else 0) -
        (if a ∈ G.heatingArcs then x.flow a else 0) := by
    simp only [HeatingNetwork.mem_supplyNodes, HeatingNetwork.mem_demandArcs,
      HeatingNetwork.mem_heatingArcs]
    cases hk : G.kind a <;>
      [obtain ⟨hs, ht⟩ := G.src_tgt_of_supplyPipe hk;
       obtain ⟨hs, ht⟩ := G.src_tgt_of_returnPipe hk;
       obtain ⟨hs, ht⟩ := G.src_tgt_of_heating hk;
       obtain ⟨hs, ht⟩ := G.src_tgt_of_demand hk] <;> simp [hs, ht]
  rw [Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_sub_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter] at hzero
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hzero; linarith

/-- Optimal stationary solutions attain the minimum pressure drop `P.minPressureDrop` on at least
one demand arc whenever at least one heating arc carries positive flow and every positive-flow
heating arc has a strictly positive pressure rise. -/
theorem exists_demand_pressure_tight_of_optimal [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} (hP : P.IsPhysical)
    (hD : G.demandArcs.Nonempty)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    (hopt : ∀ y, IsStationaryFeasible G P y → stationaryObjective G x ≤ stationaryObjective G y)
    (hpos_flow : ∃ a ∈ G.heatingArcs, 0 < x.flow a)
    (hpos_dp : ∀ a ∈ G.heatingArcs,
      0 < x.flow a → 0 < x.pressure (G.tgt a) - x.pressure (G.src a)) :
    ∃ a ∈ G.demandArcs, x.pressure (G.src a) - x.pressure (G.tgt a) = P.minPressureDrop := by
  classical
  by_contra hnot; push Not at hnot
  let sD := G.demandArcs.image fun a ↦
    (x.pressure (G.src a) - x.pressure (G.tgt a)) - P.minPressureDrop
  have hsD_ne : sD.Nonempty := hD.image _
  let ε₁ := sD.min' hsD_ne
  have hε₁_pos : 0 < ε₁ := by
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem sD hsD_ne)
    dsimp only [ε₁]; rw [← ha_eq]
    exact lt_of_le_of_ne (sub_nonneg.mpr (hx.demand_pressure a ((G.mem_demandArcs).mp ha)))
      fun h0 ↦ hnot a ha (by linarith)
  let hPosSet := G.heatingArcs.filter fun a ↦ 0 < x.flow a
  have hPos_ne : hPosSet.Nonempty :=
    let ⟨a, ha, hf⟩ := hpos_flow; ⟨a, Finset.mem_filter.mpr ⟨ha, hf⟩⟩
  let sH := hPosSet.image fun a ↦ x.pressure (G.tgt a) - x.pressure (G.src a)
  have hsH_ne : sH.Nonempty := hPos_ne.image _
  let ε₂ := sH.min' hsH_ne
  have hε₂_pos : 0 < ε₂ := by
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem sH hsH_ne)
    rw [Finset.mem_filter] at ha; dsimp only [ε₂]; rw [← ha_eq]; exact hpos_dp a ha.1 ha.2
  let ε := min ε₁ ε₂; have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  let p' : V → ℝ := match G.part P.refNode with
    | .supply => fun v ↦ if G.part v = .returnPart then x.pressure v + ε else x.pressure v
    | .returnPart => fun v ↦ if G.part v = .supply then x.pressure v - ε else x.pressure v
  have hp'_diff : ∀ u v, G.part u = .supply → G.part v = .returnPart →
      p' u - p' v = (x.pressure u - x.pressure v) - ε := fun u v hu hv ↦ by
    cases href : G.part P.refNode <;> simp [p', href, hu, hv] <;> ring
  have hp'_same : ∀ u v, G.part u = G.part v → p' u - p' v = x.pressure u - x.pressure v :=
    fun u v huv ↦ by
      cases href : G.part P.refNode <;> simp only [p', href]
      · by_cases h : G.part u = .returnPart <;> simp [h, ← huv]
      · by_cases h : G.part u = .supply <;> simp [h, ← huv]
  let x' : StationaryState V A :=
    { flow := x.flow, pressure := p', nodeTemp := x.nodeTemp, startTemp := x.startTemp,
      endTemp := x.endTemp, bPos := x.bPos, bNeg := x.bNeg, heatPower := x.heatPower,
      pumpPower := fun a ↦ if G.kind a = .heating then
        (1 / (P.pumpEff a * P.waterDensity)) * (p' (G.tgt a) - p' (G.src a)) * x.flow a
        else x.pumpPower a }
  have hfeas' : IsStationaryFeasible G P x' :=
    { mass_conservation := hx.mass_conservation, temp_mixing := hx.temp_mixing
      pipe_pressure := fun a hpipe ↦ by
        rcases (ArcKind.isPipe_eq_true_iff _).mp hpipe with hS | hR
        · change p' (G.src a) - p' (G.tgt a) = _
          rw [hp'_same _ _
            ((G.src_tgt_of_supplyPipe hS).1.trans (G.src_tgt_of_supplyPipe hS).2.symm)]
          exact hx.pipe_pressure a hpipe
        · change p' (G.src a) - p' (G.tgt a) = _
          rw [hp'_same _ _
            ((G.src_tgt_of_returnPipe hR).1.trans (G.src_tgt_of_returnPipe hR).2.symm)]
          exact hx.pipe_pressure a hpipe
      demand_pressure := fun a hd ↦ by
        obtain ⟨hs, ht⟩ := G.src_tgt_of_demand hd
        change P.minPressureDrop ≤ p' (G.src a) - p' (G.tgt a); rw [hp'_diff _ _ hs ht]
        linarith [Finset.min'_le sD _ (Finset.mem_image_of_mem _ ((G.mem_demandArcs).mpr hd)),
          min_le_left ε₁ ε₂]
      pump_power := fun a hh ↦ by simp [x', hh]
      pipe_temp := hx.pipe_temp, demand_heat := hx.demand_heat, heating_power := hx.heating_power
      pipe_startTemp := hx.pipe_startTemp, bin_sum := hx.bin_sum
      ref_pressure := by
        change p' P.refNode = P.refPressure
        cases href : G.part P.refNode <;> simp [p', href, hx.ref_pressure]
      flow_lower_pipe := hx.flow_lower_pipe, flow_upper_pipe := hx.flow_upper_pipe
      nodeTemp_ge_ambient := hx.nodeTemp_ge_ambient
      pipe_endTemp_ge_ambient := hx.pipe_endTemp_ge_ambient
      demand_endTemp := hx.demand_endTemp, heating_endTemp_le := hx.heating_endTemp_le
      pumpPower_nonneg := fun a hh ↦ by
        change 0 ≤ if G.kind a = .heating then _ else _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hh h]
        rcases eq_or_lt_of_le (hx.flow_nonneg_nonPipe a (by simp [hh])) with h0 | hpos
        · rw [← h0, mul_zero]
        · obtain ⟨hs, ht⟩ := G.src_tgt_of_heating hh; rw [hp'_diff _ _ ht hs]
          have hle := Finset.min'_le sH _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨(G.mem_heatingArcs).mpr hh, hpos⟩))
          have hη := (hP.pumpEff_mem a hh).1; have hρ := hP.waterDensity_pos
          have hsub : 0 ≤ (x.pressure (G.tgt a) - x.pressure (G.src a)) - ε := by
            linarith [min_le_right ε₁ ε₂]
          positivity
      heatPower_ge := hx.heatPower_ge, heatPower_nonpos := hx.heatPower_nonpos
      flow_nonneg_nonPipe := hx.flow_nonneg_nonPipe, bPos_binary := hx.bPos_binary
      bNeg_binary := hx.bNeg_binary, bPos_nonPipe := hx.bPos_nonPipe }
  have hobj_lt : stationaryObjective G x' < stationaryObjective G x := by
    rw [stationaryObjective_def, stationaryObjective_def]
    refine Finset.sum_lt_sum ?_ ?_
    · intro a ha
      have hh := (G.mem_heatingArcs).mp ha; obtain ⟨hs, ht⟩ := G.src_tgt_of_heating hh
      change (if G.kind a = .heating then _ else _) - x.heatPower a ≤ x.pumpPower a - x.heatPower a
      simp only [hh, ↓reduceIte, hp'_diff _ _ ht hs, hx.pump_power a hh]
      have hfl := hx.flow_nonneg_nonPipe a (by simp [hh])
      have hcoef : 0 < 1 / (P.pumpEff a * P.waterDensity) :=
        div_pos one_pos (mul_pos (hP.pumpEff_mem a hh).1 hP.waterDensity_pos)
      have hdrop : 0 ≤ 1 / (P.pumpEff a * P.waterDensity) * ε * x.flow a := by positivity
      linarith [show 1 / (P.pumpEff a * P.waterDensity) *
          ((x.pressure (G.tgt a) - x.pressure (G.src a)) - ε) * x.flow a =
          1 / (P.pumpEff a * P.waterDensity) *
            (x.pressure (G.tgt a) - x.pressure (G.src a)) * x.flow a -
            1 / (P.pumpEff a * P.waterDensity) * ε * x.flow a by ring]
    · obtain ⟨a₀, ha₀, hfl₀⟩ := hpos_flow
      have hh₀ := (G.mem_heatingArcs).mp ha₀; obtain ⟨hs, ht⟩ := G.src_tgt_of_heating hh₀
      refine ⟨a₀, ha₀, ?_⟩
      change (if G.kind a₀ = .heating then _ else _) - x.heatPower a₀ <
        x.pumpPower a₀ - x.heatPower a₀
      simp only [hh₀, ↓reduceIte, hp'_diff _ _ ht hs, hx.pump_power a₀ hh₀]
      have hcoef : 0 < 1 / (P.pumpEff a₀ * P.waterDensity) :=
        div_pos one_pos (mul_pos (hP.pumpEff_mem a₀ hh₀).1 hP.waterDensity_pos)
      have hdrop : 0 < 1 / (P.pumpEff a₀ * P.waterDensity) * ε * x.flow a₀ := by positivity
      linarith [show 1 / (P.pumpEff a₀ * P.waterDensity) *
          ((x.pressure (G.tgt a₀) - x.pressure (G.src a₀)) - ε) * x.flow a₀ =
          1 / (P.pumpEff a₀ * P.waterDensity) *
            (x.pressure (G.tgt a₀) - x.pressure (G.src a₀)) * x.flow a₀ -
            1 / (P.pumpEff a₀ * P.waterDensity) * ε * x.flow a₀ by ring]
  linarith [hopt x' hfeas']

private lemma paired_step_pressure_lt [Finite V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {P : StationaryParams G}
    (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    (hheight : ∀ v, P.height (S.mirrorNode v) = P.height v)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x) {a : A} {u z : V}
    (ha : G.kind a = .supplyPipe)
    (hdir : (G.src a = u ∧ G.tgt a = z ∧ 0 < x.flow a) ∨
      (G.tgt a = u ∧ G.src a = z ∧ x.flow a < 0)) :
    x.pressure z - x.pressure (S.mirrorNode z) <
      x.pressure u - x.pressure (S.mirrorNode u) := by
  have hpair := paired_pressure_diff_along_pipe S hP hzeta hheight hx ha
  have hz := hP.zeta_pos a (by simp [ha])
  rcases hdir with ⟨hs, ht, hf⟩ | ⟨ht, hs, hf⟩
  · rw [hs, ht] at hpair; have hp : 0 < 2 * P.zeta a * x.flow a * |x.flow a| := by positivity
    linarith
  · rw [hs, ht] at hpair
    have h1 : P.zeta a * x.flow a < 0 := mul_neg_of_pos_of_neg hz hf
    have h2 : 2 * P.zeta a * x.flow a * |x.flow a| < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (abs_pos.mpr hf.ne)
    linarith

private lemma supply_step_or_demand_of_inflow_pos [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} {P : StationaryParams G} {x : StationaryState V A}
    (hx : IsStationaryFeasible G P x) {v : V} (hv : G.part v = .supply)
    (hin_pos : (∃ a, G.kind a = .heating ∧ G.tgt a = v ∧ 0 < x.flow a) ∨
      (∃ a, G.kind a = .supplyPipe ∧
        ((G.tgt a = v ∧ 0 < x.flow a) ∨ (G.src a = v ∧ x.flow a < 0)))) :
    (∃ a ∈ G.demandArcs, G.src a = v) ∨
      ∃ w a, G.kind a = .supplyPipe ∧
        ((G.src a = v ∧ G.tgt a = w ∧ 0 < x.flow a) ∨
          (G.tgt a = v ∧ G.src a = w ∧ x.flow a < 0)) := by
  classical
  by_cases hd : ∃ a ∈ G.demandArcs, G.src a = v
  · exact Or.inl hd
  · right
    have hsplit (r : ℝ) : r = max r 0 - max (-r) 0 := by
      rcases le_total r 0 with hr | hr <;>
        [rw [max_eq_right hr, max_eq_left (by linarith)];
         rw [max_eq_left hr, max_eq_right (by linarith)]] <;> ring
    have hout_eq : ∑ a ∈ G.outArcs v, x.flow a = ∑ a ∈ G.outSupplyArcs v, x.flow a := by
      refine (Finset.sum_subset (fun a ha ↦ (HeatingNetwork.mem_outArcs G).mpr
          ((HeatingNetwork.mem_outSupplyArcs G).mp ha).1) fun a ha ha_not ↦ ?_).symm
      rw [HeatingNetwork.mem_outArcs] at ha; rw [HeatingNetwork.mem_outSupplyArcs] at ha_not
      cases hk : G.kind a
      · exact absurd ⟨ha, hk⟩ ha_not
      · have h := (G.src_tgt_of_returnPipe hk).1; rw [ha, hv] at h; cases h
      · have h := (G.src_tgt_of_heating hk).1; rw [ha, hv] at h; cases h
      · exact absurd ⟨a, (G.mem_demandArcs).mpr hk, ha⟩ hd
    let inH : Finset A := Finset.univ.filter fun a ↦ G.tgt a = v ∧ G.kind a = .heating
    have hin_eq : ∑ a ∈ G.inArcs v, x.flow a =
        (∑ a ∈ G.inSupplyArcs v, x.flow a) + (∑ a ∈ inH, x.flow a) := by
      have hunion : G.inArcs v = G.inSupplyArcs v ∪ inH := by
        ext a; simp only [HeatingNetwork.mem_inArcs, Finset.mem_union,
          HeatingNetwork.mem_inSupplyArcs, Finset.mem_filter, Finset.mem_univ, true_and, inH]
        refine ⟨fun ht ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
        cases hk : G.kind a
        · exact Or.inl ⟨ht, rfl⟩
        · have h := (G.src_tgt_of_returnPipe hk).2; rw [ht, hv] at h; cases h
        · exact Or.inr ⟨ht, rfl⟩
        · have h := (G.src_tgt_of_demand hk).2; rw [ht, hv] at h; cases h
      rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        rw [HeatingNetwork.mem_inSupplyArcs] at h1
        simp only [Finset.mem_filter, inH] at h2; simp [h1.2] at h2)]
    have hmc := hx.mass_conservation v; rw [hout_eq, hin_eq] at hmc
    have hsp (s : Finset A) : ∑ a ∈ s, x.flow a =
        (∑ a ∈ s, max (x.flow a) 0) - (∑ a ∈ s, max (-x.flow a) 0) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ hsplit (x.flow a)
    have hout_sp := hsp (G.outSupplyArcs v); have hin_sp := hsp (G.inSupplyArcs v)
    have hpos_rhs : 0 < (∑ a ∈ G.outSupplyArcs v, max (x.flow a) 0) +
        (∑ a ∈ G.inSupplyArcs v, max (-x.flow a) 0) := by
      have h1 := Finset.sum_nonneg fun a (_ : a ∈ G.inSupplyArcs v) ↦ le_max_right (x.flow a) 0
      have h2 := Finset.sum_nonneg fun a (_ : a ∈ G.outSupplyArcs v) ↦ le_max_right (-x.flow a) 0
      have h3 : 0 ≤ ∑ a ∈ inH, x.flow a := Finset.sum_nonneg fun a ha ↦ by
        have hmem := (Finset.mem_filter.mp ha).2; exact hx.flow_nonneg_nonPipe a (by simp [hmem.2])
      rcases hin_pos with ⟨a, hk, ht, hf⟩ | ⟨a, hk, (⟨ht, hf⟩ | ⟨hs, hf⟩)⟩
      · have ha_mem : a ∈ inH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hk⟩
        have hle := Finset.single_le_sum (fun b (hb : b ∈ inH) ↦ by
          have hmb := (Finset.mem_filter.mp hb).2
          exact hx.flow_nonneg_nonPipe b (by simp [hmb.2])) ha_mem
        linarith
      · have hle := Finset.single_le_sum (f := fun b ↦ max (x.flow b) 0)
          (fun b _ ↦ le_max_right (x.flow b) 0) ((HeatingNetwork.mem_inSupplyArcs G).mpr ⟨ht, hk⟩)
        linarith [le_max_left (x.flow a) 0]
      · have hle := Finset.single_le_sum (f := fun b ↦ max (-x.flow b) 0)
          (fun b _ ↦ le_max_right (-x.flow b) 0) ((HeatingNetwork.mem_outSupplyArcs G).mpr ⟨hs, hk⟩)
        linarith [le_max_left (-x.flow a) 0]
    rcases exists_pos_of_sum_add_pos hpos_rhs with ⟨a, ha, hap⟩ | ⟨a, ha, hap⟩
    · rw [HeatingNetwork.mem_outSupplyArcs] at ha
      have hfa : 0 < x.flow a := by
        rcases le_total (x.flow a) 0 with hle | _ <;>
          [simp [max_eq_right hle] at hap; linarith [max_eq_left (by linarith : 0 ≤ x.flow a)]]
      exact ⟨G.tgt a, a, ha.2, Or.inl ⟨ha.1, rfl, hfa⟩⟩
    · rw [HeatingNetwork.mem_inSupplyArcs] at ha
      have hfa : x.flow a < 0 := by
        rcases le_total (-x.flow a) 0 with hle | _ <;>
          [simp [max_eq_right hle] at hap; linarith [max_eq_left (by linarith : 0 ≤ -x.flow a)]]
      exact ⟨G.src a, a, ha.2, Or.inr ⟨ha.1, rfl, hfa⟩⟩

private lemma exists_demand_in_invariant_supply [Fintype V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {P : StationaryParams G}
    (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    (hheight : ∀ v, P.height (S.mirrorNode v) = P.height v)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    (Csub : Finset V) (hCsub_sup : ∀ v ∈ Csub, G.part v = .supply) (cap : ℝ)
    (hstep_mem : ∀ w ∈ Csub, x.pressure w - x.pressure (S.mirrorNode w) < cap → ∀ z a,
      G.kind a = .supplyPipe →
      ((G.src a = w ∧ G.tgt a = z ∧ 0 < x.flow a) ∨
        (G.tgt a = w ∧ G.src a = z ∧ x.flow a < 0)) → z ∈ Csub) :
    ∀ (n : ℕ) (w : V),
      (Finset.univ.filter fun z : V ↦
        x.pressure z - x.pressure (S.mirrorNode z) <
          x.pressure w - x.pressure (S.mirrorNode w)).card = n →
      w ∈ Csub → x.pressure w - x.pressure (S.mirrorNode w) < cap →
      ((∃ a, G.kind a = .heating ∧ G.tgt a = w ∧ 0 < x.flow a) ∨
        (∃ a, G.kind a = .supplyPipe ∧
          ((G.tgt a = w ∧ 0 < x.flow a) ∨ (G.src a = w ∧ x.flow a < 0)))) →
      ∃ aD ∈ G.demandArcs, G.src aD ∈ Csub ∧
        x.pressure (G.src aD) - x.pressure (G.tgt aD) ≤
          x.pressure w - x.pressure (S.mirrorNode w) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hw_C hw_lt hin
    rcases supply_step_or_demand_of_inflow_pos hx (hCsub_sup w hw_C) hin with
      ⟨aD, haD, haD_s⟩ | ⟨w', c, hc_k, hc_dir⟩
    · have htD : G.tgt aD = S.mirrorNode w := by
        rw [S.nonPipe_connects_mirror (by simp [(G.mem_demandArcs).mp haD]), haD_s]
      exact ⟨aD, haD, haD_s ▸ hw_C, by rw [haD_s, htD]⟩
    · have hdw' := paired_step_pressure_lt S hP hzeta hheight hx hc_k hc_dir
      have hw'_C := hstep_mem w hw_C hw_lt w' c hc_k hc_dir
      have hssub : (Finset.univ.filter fun z : V ↦
            x.pressure z - x.pressure (S.mirrorNode z) <
              x.pressure w' - x.pressure (S.mirrorNode w')) ⊂
          Finset.univ.filter fun z : V ↦
            x.pressure z - x.pressure (S.mirrorNode z) <
              x.pressure w - x.pressure (S.mirrorNode w) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.trans hdw',
          fun heq ↦ by
            have hw'_mem : w' ∈ Finset.univ.filter fun z : V ↦
                x.pressure z - x.pressure (S.mirrorNode z) <
                  x.pressure w - x.pressure (S.mirrorNode w) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw'⟩
            rw [← heq] at hw'_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'_mem
            exact lt_irrefl _ hw'_mem⟩
      have hw'_in : ∃ c', G.kind c' = .supplyPipe ∧
          ((G.tgt c' = w' ∧ 0 < x.flow c') ∨ (G.src c' = w' ∧ x.flow c' < 0)) := by
        rcases hc_dir with ⟨_, ht, hf⟩ | ⟨_, hs, hf⟩ <;>
          [exact ⟨c, hc_k, Or.inl ⟨ht, hf⟩⟩; exact ⟨c, hc_k, Or.inr ⟨hs, hf⟩⟩]
      obtain ⟨aD, haD, haD_C, haD_le⟩ := ih _ (hn ▸ Finset.card_lt_card hssub) w' rfl hw'_C
        (hdw'.trans hw_lt) (Or.inr hw'_in)
      exact ⟨aD, haD, haD_C, by linarith⟩

/-- In a finite symmetric equal-elevation network, every heating arc with positive flow has pump
pressure rise at least `P.minPressureDrop > 0`. -/
theorem heating_pressure_rise_ge_minPressureDrop [Finite V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {P : StationaryParams G}
    (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    (hheight : ∀ v, P.height (S.mirrorNode v) = P.height v)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    {a : A} (ha : G.kind a = .heating) (hf : 0 < x.flow a) :
    P.minPressureDrop ≤ x.pressure (G.tgt a) - x.pressure (G.src a) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [S.src_nonPipe_eq (by simp [ha])]
  obtain ⟨aD, haD, _, hle⟩ := exists_demand_in_invariant_supply S hP hzeta hheight hx
    G.supplyNodes (fun v hv ↦ (G.mem_supplyNodes).mp hv)
    (x.pressure (G.tgt a) - x.pressure (S.mirrorNode (G.tgt a)) + 1)
    (fun _ _ _ _ _ hk hdir ↦ by
      rw [G.mem_supplyNodes]; rcases hdir with ⟨_, ht, _⟩ | ⟨_, hs, _⟩ <;>
        [rw [← ht]; rw [← hs]] <;> [exact (G.src_tgt_of_supplyPipe hk).2;
          exact (G.src_tgt_of_supplyPipe hk).1])
    _ (G.tgt a) rfl ((G.mem_supplyNodes).mpr (G.src_tgt_of_heating ha).2) (by linarith)
    (Or.inl ⟨a, ha, rfl, hf⟩)
  linarith [hx.demand_pressure aD ((G.mem_demandArcs).mp haD)]

/-- In any finite symmetric network with equal paired elevations and at least one positive-demand
arc, every optimal stationary solution attains `P.minPressureDrop` on at least one demand arc. -/
theorem exists_demand_pressure_tight_of_optimal_symmetric [Finite V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {P : StationaryParams G}
    (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    (hheight : ∀ v, P.height (S.mirrorNode v) = P.height v)
    (hdPos : ∃ a ∈ G.demandArcs, 0 < P.heatDemand a)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    (hopt : ∀ y, IsStationaryFeasible G P y → stationaryObjective G x ≤ stationaryObjective G y) :
    ∃ a ∈ G.demandArcs, x.pressure (G.src a) - x.pressure (G.tgt a) = P.minPressureDrop := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨aD, haD, hdD⟩ := hdPos
  have hfD := hx.flow_pos_of_heatDemand_pos ((G.mem_demandArcs).mp haD) hdD
  have hsum_pos : 0 < ∑ a ∈ G.heatingArcs, x.flow a := by
    rw [sum_flow_heatingArcs_eq_demandArcs hx]
    linarith [Finset.single_le_sum (fun b hb ↦
      hx.flow_nonneg_nonPipe b (by simp [(G.mem_demandArcs).mp hb])) haD]
  have hpos_flow : ∃ a ∈ G.heatingArcs, 0 < x.flow a := by
    by_contra hnot; push Not at hnot; linarith [Finset.sum_nonpos hnot]
  refine exists_demand_pressure_tight_of_optimal hP ⟨aD, haD⟩ hx hopt hpos_flow fun a ha hf ↦ ?_
  linarith [heating_pressure_rise_ge_minPressureDrop S hP hzeta hheight hx
    ((G.mem_heatingArcs).mp ha) hf, hP.minPressureDrop_pos]

/-- Subtree pressure-drop strictness: if a supply vertex `u ∉ Csub` separates a heater-free supply
region `Csub` carrying strictly positive demand flow, some demand arc inside `Csub` has pressure
drop strictly smaller than `p_u - p_{mirrorNode u}`. -/
theorem not_tight_demand_of_branch_pos_demand [Finite V] [Fintype A] [DecidableEq V]
    {G : HeatingNetwork V A} (S : SupplyReturnSymmetry G) {P : StationaryParams G}
    (hP : P.IsPhysical)
    (hzeta : ∀ {a : A}, G.kind a = .supplyPipe → P.zeta (S.mirrorPipe a) = P.zeta a)
    (hheight : ∀ v, P.height (S.mirrorNode v) = P.height v)
    {x : StationaryState V A} (hx : IsStationaryFeasible G P x)
    {u : V} {Csub : Finset V} (hu_not : u ∉ Csub)
    (hCsub_sup : ∀ v ∈ Csub, G.part v = .supply)
    (hCsub_noH : ∀ a ∈ G.heatingArcs, G.tgt a ∉ Csub)
    (hbd_out : ∀ a ∈ G.supplyPipes, G.src a ∈ Csub → G.tgt a ∉ Csub → G.tgt a = u)
    (hbd_in : ∀ a ∈ G.supplyPipes, G.src a ∉ Csub → G.tgt a ∈ Csub → G.src a = u)
    (hdem_pos : 0 < ∑ a ∈ G.demandArcs, if G.src a ∈ Csub then x.flow a else 0) :
    ∃ aD ∈ G.demandArcs, G.src aD ∈ Csub ∧
      x.pressure (G.src aD) - x.pressure (G.tgt aD) <
        x.pressure u - x.pressure (S.mirrorNode u) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hsum_mc := sum_out_sub_in_subset hx Csub
  let netIn_u : A → ℝ := fun a ↦
    if G.kind a = .supplyPipe then
      (if G.src a = u ∧ G.tgt a ∈ Csub then x.flow a
       else if G.tgt a = u ∧ G.src a ∈ Csub then -x.flow a else 0)
    else 0
  have hdecomp (a : A) :
      ((if G.src a ∈ Csub then x.flow a else 0) - (if G.tgt a ∈ Csub then x.flow a else 0)) =
      (if a ∈ G.demandArcs then (if G.src a ∈ Csub then x.flow a else 0) else 0) - netIn_u a := by
    simp only [HeatingNetwork.mem_demandArcs]
    cases hk : G.kind a
    · by_cases hs : G.src a ∈ Csub <;> by_cases ht : G.tgt a ∈ Csub
      · have hsu : G.src a ≠ u := fun h ↦ hu_not (h ▸ hs)
        have htu : G.tgt a ≠ u := fun h ↦ hu_not (h ▸ ht)
        simp [hk, hs, ht, netIn_u, hsu, htu]
      · have htu := hbd_out a ((G.mem_supplyPipes).mpr hk) hs ht
        have hsu : G.src a ≠ u := fun h ↦ hu_not (h ▸ hs)
        simp [hk, hs, htu, netIn_u, hsu, hu_not]
      · have hsu := hbd_in a ((G.mem_supplyPipes).mpr hk) hs ht
        simp [hk, ht, hsu, netIn_u, hu_not]
      · simp [hk, hs, ht, netIn_u]
    · obtain ⟨hs, ht⟩ := G.src_tgt_of_returnPipe hk
      have hs' : G.src a ∉ Csub := fun h ↦ by have hp := hCsub_sup _ h; rw [hs] at hp; cases hp
      have ht' : G.tgt a ∉ Csub := fun h ↦ by have hp := hCsub_sup _ h; rw [ht] at hp; cases hp
      simp [hk, hs', ht', netIn_u]
    · obtain ⟨hs, _⟩ := G.src_tgt_of_heating hk
      have hs' : G.src a ∉ Csub := fun h ↦ by have hp := hCsub_sup _ h; rw [hs] at hp; cases hp
      simp [hk, hs', hCsub_noH a ((G.mem_heatingArcs).mpr hk), netIn_u]
    · obtain ⟨_, ht⟩ := G.src_tgt_of_demand hk
      have ht' : G.tgt a ∉ Csub := fun h ↦ by have hp := hCsub_sup _ h; rw [ht] at hp; cases hp
      by_cases hs : G.src a ∈ Csub <;> simp [hk, hs, ht', netIn_u]
  have hnet_eq : ∑ a : A, netIn_u a =
      ∑ a ∈ G.demandArcs, if G.src a ∈ Csub then x.flow a else 0 := by
    have hs_dem : ∑ a : A, (if a ∈ G.demandArcs then
          (if G.src a ∈ Csub then x.flow a else 0) else 0) =
        ∑ a ∈ G.demandArcs, if G.src a ∈ Csub then x.flow a else 0 := by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl
    have hs_sub : ∑ a : A, netIn_u a =
        (∑ a : A, if a ∈ G.demandArcs then (if G.src a ∈ Csub then x.flow a else 0) else 0) -
        ∑ a : A, ((if G.src a ∈ Csub then x.flow a else 0) -
          (if G.tgt a ∈ Csub then x.flow a else 0)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by linarith [hdecomp a]
    linarith
  have hex_step : ∃ a : A, G.kind a = .supplyPipe ∧
      ((G.src a = u ∧ G.tgt a ∈ Csub ∧ 0 < x.flow a) ∨
        (G.tgt a = u ∧ G.src a ∈ Csub ∧ x.flow a < 0)) := by
    by_contra hnot; push Not at hnot
    have hle : ∑ a : A, netIn_u a ≤ 0 := Finset.sum_nonpos fun a _ ↦ by
      dsimp only [netIn_u]
      split_ifs with hk h1 h2
      · linarith [(hnot a hk).1 h1.1 h1.2]
      · linarith [(hnot a hk).2 h2.1 h2.2]
      · exact le_rfl
      · exact le_rfl
    linarith
  obtain ⟨a₀, hk₀, hdir₀⟩ := hex_step
  obtain ⟨w₀, hw₀_C, hw₀_lt, hw₀_in⟩ : ∃ w ∈ Csub,
      x.pressure w - x.pressure (S.mirrorNode w) <
        x.pressure u - x.pressure (S.mirrorNode u) ∧
      ((G.tgt a₀ = w ∧ 0 < x.flow a₀) ∨ (G.src a₀ = w ∧ x.flow a₀ < 0)) := by
    rcases hdir₀ with ⟨hs, ht, hf⟩ | ⟨ht, hs, hf⟩
    · exact ⟨G.tgt a₀, ht, paired_step_pressure_lt S hP hzeta hheight hx hk₀ (Or.inl ⟨hs, rfl, hf⟩),
        Or.inl ⟨rfl, hf⟩⟩
    · exact ⟨G.src a₀, hs, paired_step_pressure_lt S hP hzeta hheight hx hk₀ (Or.inr ⟨ht, rfl, hf⟩),
        Or.inr ⟨rfl, hf⟩⟩
  obtain ⟨aD, haD, haD_C, haD_le⟩ := exists_demand_in_invariant_supply S hP hzeta hheight hx Csub
    hCsub_sup (x.pressure u - x.pressure (S.mirrorNode u))
    (fun w hw_C hw_lt z c hc_k hc_dir ↦ by
      by_contra hz_not
      have hdw' := paired_step_pressure_lt S hP hzeta hheight hx hc_k hc_dir
      have hz_eq : z = u := by
        rcases hc_dir with ⟨hs, ht, _⟩ | ⟨ht, hs, _⟩
        · rw [← ht]; exact hbd_out c ((G.mem_supplyPipes).mpr hc_k) (hs ▸ hw_C) (ht ▸ hz_not)
        · rw [← hs]; exact hbd_in c ((G.mem_supplyPipes).mpr hc_k) (hs ▸ hz_not) (ht ▸ hw_C)
      subst hz_eq; linarith)
    _ w₀ rfl hw₀_C hw₀_lt (Or.inr ⟨a₀, hk₀, hw₀_in⟩)
  exact ⟨aD, haD, haD_C, by linarith⟩

end BranchingRules

end Papers.arxiv_2608_18046.DistrictHeating
