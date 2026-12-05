module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Liu, Jan Kronqvist, Fabricio Oliveira,
   "Input convex neural networks as surrogates in mathematical optimisation", arXiv:2608.09707,
   https://arxiv.org/abs/2608.09707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09707.EpigraphValidity

/-!
# Section 5 Case Studies: Food Aid, Oil Well Routing, and Wine Blending (`arxiv-2608.09707`)

Formalization of the three Section 5 embedded optimization case studies from Yu Liu, Jan
Kronqvist, and Fabricio Oliveira,
*"Input convex neural networks as surrogates in mathematical optimisation"*:

1. **Humanitarian Food Aid (`FoodAidSpec`)**: procurement and transshipment cost minimization with
   a negated-target ICNN palatability surrogate, projection equivalence, unconditional infimum
   equality, tightness at optimality, LP vs MIP variable count, and a nondegenerate instance.
2. **Oil Well Routing (`OilRoutingSpec`)**: three-phase DAG routing maximizing separator oil flow
   with concave well and convex riser surrogates, relaxation soundness, invalidity of the riser
   epigraph under fixed separator pressure, and `2 * m + 32` vs `2 ^ (m + 8)` vertex scaling.
3. **Wine Blending (`WineBlendingSpec`)**: multi-blend grape procurement cost minimization with an
   11D convex quality ICNN, supplier box containment, epigraph dropping of `minQuality`, an
   invalidity witness, and `5 * 2048` vs `2 ^ 55` vertex scaling.

## Main declarations

- **Case 1**: `Optimization.FoodAidSpec.objective`, `Optimization.FoodAidSpec.IsFeasible`,
  `Optimization.FoodAidSpec.IsEpigraphFeasible`,
  `Optimization.FoodAidSpec.isFeasible_subset_epigraph`,
  `Optimization.FoodAidSpec.epigraph_proj_eq`, `Optimization.FoodAidSpec.epigraph_sInf_eq`,
  `Optimization.FoodAidSpec.epigraph_tight_at_opt`,
  `Optimization.FoodAidSpec.epigraph_le_mip_vars`, `Optimization.exists_foodAidSpec_nondegenerate`.
- **Case 2**: `Optimization.OilRoutingSpec.objective`, `Optimization.OilRoutingSpec.pipeIn`,
  `Optimization.OilRoutingSpec.wellOut`, `Optimization.OilRoutingSpec.IsFeasible`,
  `Optimization.OilRoutingSpec.IsEpigraphFeasible`,
  `Optimization.OilRoutingSpec.isFeasible_to_epigraph`,
  `Optimization.OilRoutingSpec.isFeasible_subset_epigraph`,
  `Optimization.OilRoutingSpec.exists_epigraph_invalid_witness`,
  `Optimization.OilRoutingSpec.vertex_count_scaling`.
- **Case 3**: `Optimization.WineBlendingSpec.objective`, `Optimization.WineBlendingSpec.IsFeasible`,
  `Optimization.WineBlendingSpec.IsEpigraphFeasible`, `Optimization.WineBlendingSpec.supplierMin`,
  `Optimization.WineBlendingSpec.supplierMax`,
  `Optimization.WineBlendingSpec.blendFeatures_mem_box`,
  `Optimization.WineBlendingSpec.epigraph_drops_quality_iff`,
  `Optimization.WineBlendingSpec.epigraph_proj_eq_linear`,
  `Optimization.WineBlendingSpec.exists_epigraph_invalid_witness`,
  `Optimization.WineBlendingSpec.vertex_count_scaling`.

## Source correspondence

Anchored to `main.tex` (Section 5):
- `\label{eq:food_full}` (`food:obj`, `food:con1`–`food:con8`): `FoodAidSpec.*`,
  `exists_foodAidSpec_nondegenerate`.
- `\label{oil_milp}` (`oil:obj`, `oil:con1`–`oil:con11`): `OilRoutingSpec.*` (indexing well-level
  gas-oil and water-oil ratios `gor` and `wor` by `NW`).
- `\label{wine_milp}` (`wine:obj`, `wine:con1`–`wine:con6`): `WineBlendingSpec.*`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Optimization

/-! ### 1. Case 1: Humanitarian Food Aid (`FoodAidSpec`) -/

namespace FoodAidSpec

section FoodAidDefs

variable {NS NT ND K L : Type*} [Fintype NS] [Fintype NT] [Fintype ND] [Fintype K]

/-- Total procurement and transportation cost for commodity flow `F`. -/
def objective (S : FoodAidSpec NS NT ND K L) (F : NS ⊕ NT → NT ⊕ ND → K → ℝ) : ℝ :=
  (∑ i : NS, ∑ j : NT ⊕ ND, ∑ k : K, S.procCost i k * F (Sum.inl i) j k) +
    ∑ i : NS ⊕ NT, ∑ j : NT ⊕ ND, ∑ k : K, S.transCost i j k * F i j k

theorem objective_def (S : FoodAidSpec NS NT ND K L) (F : NS ⊕ NT → NT ⊕ ND → K → ℝ) :
    S.objective F = (∑ i : NS, ∑ j : NT ⊕ ND, ∑ k : K, S.procCost i k * F (Sum.inl i) j k) +
      ∑ i : NS ⊕ NT, ∑ j : NT ⊕ ND, ∑ k : K, S.transCost i j k * F i j k := rfl

/-- Exact feasibility predicate for humanitarian food-aid ration `x`, commodity flows `F`, and
palatability value `y = palat x`. -/
def IsFeasible (S : FoodAidSpec NS NT ND K L) (palat : (K → ℝ) → ℝ)
    (x : K → ℝ) (F : NS ⊕ NT → NT ⊕ ND → K → ℝ) (y : ℝ) : Prop :=
  (∀ i k, ∑ j : NT ⊕ ND, F (Sum.inr i) j k = ∑ j : NS ⊕ NT, F j (Sum.inl i) k) ∧
  (∀ i k, S.tonToGram * ∑ j : NS ⊕ NT, F j (Sum.inr i) k = S.demand i * x k * S.days) ∧
  (∀ l, S.minNutrient l ≤ ∑ k : K, S.nutrientContent k l * x k) ∧ x S.salt = 5 ∧
  x S.sugar = 20 ∧ y = palat x ∧ S.palatabilityMin ≤ y ∧ (∀ k, 0 ≤ x k) ∧ ∀ i j k, 0 ≤ F i j k

section
variable (S : FoodAidSpec NS NT ND K L) (palat : (K → ℝ) → ℝ)
  (x : K → ℝ) (F : NS ⊕ NT → NT ⊕ ND → K → ℝ) (y : ℝ)

theorem isFeasible_def : S.IsFeasible palat x F y =
    ((∀ i k, ∑ j : NT ⊕ ND, F (Sum.inr i) j k = ∑ j : NS ⊕ NT, F j (Sum.inl i) k) ∧
    (∀ i k, S.tonToGram * ∑ j : NS ⊕ NT, F j (Sum.inr i) k = S.demand i * x k * S.days) ∧
    (∀ l, S.minNutrient l ≤ ∑ k : K, S.nutrientContent k l * x k) ∧ x S.salt = 5 ∧
    x S.sugar = 20 ∧ y = palat x ∧ S.palatabilityMin ≤ y ∧ (∀ k, 0 ≤ x k) ∧
    ∀ i j k, 0 ≤ F i j k) := rfl

@[simp, grind =] theorem isFeasible_iff : S.IsFeasible palat x F y ↔
    (∀ i k, ∑ j : NT ⊕ ND, F (Sum.inr i) j k = ∑ j : NS ⊕ NT, F j (Sum.inl i) k) ∧
    (∀ i k, S.tonToGram * ∑ j : NS ⊕ NT, F j (Sum.inr i) k = S.demand i * x k * S.days) ∧
    (∀ l, S.minNutrient l ≤ ∑ k : K, S.nutrientContent k l * x k) ∧ x S.salt = 5 ∧
    x S.sugar = 20 ∧ y = palat x ∧ S.palatabilityMin ≤ y ∧ (∀ k, 0 ≤ x k) ∧
    ∀ i j k, 0 ≤ F i j k := Iff.rfl

end
end FoodAidDefs

section FoodAidEpigraph

variable {NS NT ND L : Type*} {k n : ℕ} {width : Fin (k + 1) → ℕ}
  [Fintype NS] [Fintype NT] [Fintype ND]

/-- LP epigraph embedding feasibility for `FoodAidSpec` using a negated-target ICNN
`net : Ficnn n 1 width` modeling concave palatability `palat x = -net.evalScalar Real.relu x`. -/
def IsEpigraphFeasible (S : FoodAidSpec NS NT ND (Fin n) L) (net : Ficnn n 1 width)
    (x : Fin n → ℝ) (F : NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) (hState : Ficnn.HiddenState width)
    (zK : ℝ) : Prop :=
  (∀ i r, ∑ j : NT ⊕ ND, F (Sum.inr i) j r = ∑ j : NS ⊕ NT, F j (Sum.inl i) r) ∧
  (∀ i r, S.tonToGram * ∑ j : NS ⊕ NT, F j (Sum.inr i) r = S.demand i * x r * S.days) ∧
  (∀ l, S.minNutrient l ≤ ∑ r : Fin n, S.nutrientContent r l * x r) ∧ x S.salt = 5 ∧
  x S.sugar = 20 ∧ net.IsEpigraphHidden x hState ∧ net.epigraphOutput x hState 0 ≤ zK ∧
  S.palatabilityMin ≤ -zK ∧ (∀ r, 0 ≤ x r) ∧ ∀ i j r, 0 ≤ F i j r

section
variable (S : FoodAidSpec NS NT ND (Fin n) L) (net : Ficnn n 1 width)
  (x : Fin n → ℝ) (F : NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) (hState : Ficnn.HiddenState width) (zK : ℝ)

theorem isEpigraphFeasible_def : S.IsEpigraphFeasible net x F hState zK =
    ((∀ i r, ∑ j : NT ⊕ ND, F (Sum.inr i) j r = ∑ j : NS ⊕ NT, F j (Sum.inl i) r) ∧
    (∀ i r, S.tonToGram * ∑ j : NS ⊕ NT, F j (Sum.inr i) r = S.demand i * x r * S.days) ∧
    (∀ l, S.minNutrient l ≤ ∑ r : Fin n, S.nutrientContent r l * x r) ∧ x S.salt = 5 ∧
    x S.sugar = 20 ∧ net.IsEpigraphHidden x hState ∧ net.epigraphOutput x hState 0 ≤ zK ∧
    S.palatabilityMin ≤ -zK ∧ (∀ r, 0 ≤ x r) ∧ ∀ i j r, 0 ≤ F i j r) := rfl

@[simp, grind =] theorem isEpigraphFeasible_iff : S.IsEpigraphFeasible net x F hState zK ↔
    (∀ i r, ∑ j : NT ⊕ ND, F (Sum.inr i) j r = ∑ j : NS ⊕ NT, F j (Sum.inl i) r) ∧
    (∀ i r, S.tonToGram * ∑ j : NS ⊕ NT, F j (Sum.inr i) r = S.demand i * x r * S.days) ∧
    (∀ l, S.minNutrient l ≤ ∑ r : Fin n, S.nutrientContent r l * x r) ∧ x S.salt = 5 ∧
    x S.sugar = 20 ∧ net.IsEpigraphHidden x hState ∧ net.epigraphOutput x hState 0 ≤ zK ∧
    S.palatabilityMin ≤ -zK ∧ (∀ r, 0 ≤ x r) ∧ ∀ i j r, 0 ≤ F i j r := Iff.rfl

end

/-- Every exact feasible food-aid solution `(x, F, y)` with `palat u = -net.evalScalar Real.relu u`
embeds into `IsEpigraphFeasible` via `(net.evalHidden Real.relu x, net.evalScalar Real.relu x)`. -/
theorem isFeasible_subset_epigraph (S : FoodAidSpec NS NT ND (Fin n) L) (net : Ficnn n 1 width)
    {x : Fin n → ℝ} {F : NS ⊕ NT → NT ⊕ ND → Fin n → ℝ} {y : ℝ}
    (hfeas : S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) x F y) :
    S.IsEpigraphFeasible net x F (net.evalHidden Real.relu x) (net.evalScalar Real.relu x) := by
  rcases (isFeasible_iff ..).mp hfeas with ⟨h1, h2, h3, h4, h5, hy_eq, hy_min, hx0, hF0⟩
  refine (isEpigraphFeasible_iff ..).mpr ⟨h1, h2, h3, h4, h5, net.isEpigraphHidden_evalHidden x,
    ?_, by simpa [hy_eq] using hy_min, hx0, hF0⟩
  rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def]

/-- Under `net.IsNonnegWeights`, the projection of `IsEpigraphFeasible` onto `(x, F)` coincides
with the projection of `IsFeasible` onto `(x, F)` for `palat u = -net.evalScalar Real.relu u`. -/
theorem epigraph_proj_eq (S : FoodAidSpec NS NT ND (Fin n) L) {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) :
    {p : (Fin n → ℝ) × (NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) |
        ∃ hState zK, S.IsEpigraphFeasible net p.1 p.2 hState zK} =
      {p : (Fin n → ℝ) × (NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) |
        ∃ y, S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) p.1 p.2 y} := by
  ext ⟨x, F⟩; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hState, zK, hf⟩ ↦ ?_, fun ⟨_, hf⟩ ↦ ⟨_, _, S.isFeasible_subset_epigraph net hf⟩⟩
  rcases (isEpigraphFeasible_iff ..).mp hf with ⟨h1, h2, h3, h4, h5, hh, hzK, hpal, hx0, hF0⟩
  have hle := (Ficnn.exists_isEpigraphHidden_le_iff hW).mp ⟨hState, hh, hzK⟩
  exact ⟨-net.evalScalar Real.relu x, (isFeasible_iff ..).mpr ⟨h1, h2, h3, h4, h5, rfl, by linarith,
    hx0, hF0⟩⟩

/-- Unconditional equality of optimal objective infima between the epigraph embedding and the exact
food-aid problem under `net.IsNonnegWeights`. -/
theorem epigraph_sInf_eq (S : FoodAidSpec NS NT ND (Fin n) L) {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) :
    sInf ((fun p : (Fin n → ℝ) × (NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) ×
          Ficnn.HiddenState width × ℝ ↦ S.objective p.2.1) ''
        {p | S.IsEpigraphFeasible net p.1 p.2.1 p.2.2.1 p.2.2.2}) =
      sInf ((fun p : (Fin n → ℝ) × (NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) × ℝ ↦ S.objective p.2.1) ''
        {p | S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) p.1 p.2.1 p.2.2}) := by
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨⟨x, F, hState, zK⟩, hf, rfl⟩
    obtain ⟨y, hy⟩ := show (x, F) ∈ {p : (Fin n → ℝ) × (NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) |
        ∃ y, S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) p.1 p.2 y} from
      S.epigraph_proj_eq hW ▸ ⟨hState, zK, hf⟩
    exact ⟨(x, F, y), hy, rfl⟩
  · rintro ⟨⟨x, F, _⟩, hf, rfl⟩; exact ⟨(x, F, _, _), S.isFeasible_subset_epigraph net hf, rfl⟩

/-- Tightening any optimal epigraph solution `(x*, F*, h*, zK*)` to the exact forward pass
`(x*, F*, net.evalHidden Real.relu x*, net.evalScalar Real.relu x*)` yields an optimal epigraph
solution and an exact optimal solution `(x*, F*, -net.evalScalar Real.relu x*)` for
`FoodAidSpec.IsFeasible`. -/
theorem epigraph_tight_at_opt (S : FoodAidSpec NS NT ND (Fin n) L) {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) {xOpt : Fin n → ℝ} {FOpt : NS ⊕ NT → NT ⊕ ND → Fin n → ℝ}
    {hOpt : Ficnn.HiddenState width} {zKOpt : ℝ}
    (hfeas : S.IsEpigraphFeasible net xOpt FOpt hOpt zKOpt)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) ×
        Ficnn.HiddenState width × ℝ ↦ S.objective p.2.1)
      {p | S.IsEpigraphFeasible net p.1 p.2.1 p.2.2.1 p.2.2.2} (xOpt, FOpt, hOpt, zKOpt)) :
    S.IsEpigraphFeasible net xOpt FOpt
      (net.evalHidden Real.relu xOpt) (net.evalScalar Real.relu xOpt) ∧
    IsMinOn (fun p : (Fin n → ℝ) × (NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) ×
        Ficnn.HiddenState width × ℝ ↦ S.objective p.2.1)
      {p | S.IsEpigraphFeasible net p.1 p.2.1 p.2.2.1 p.2.2.2}
      (xOpt, FOpt, net.evalHidden Real.relu xOpt, net.evalScalar Real.relu xOpt) ∧
    S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) xOpt FOpt (-net.evalScalar Real.relu xOpt) ∧
    IsMinOn (fun p : (Fin n → ℝ) × (NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) × ℝ ↦ S.objective p.2.1)
      {p | S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) p.1 p.2.1 p.2.2}
      (xOpt, FOpt, -net.evalScalar Real.relu xOpt) := by
  obtain ⟨_, hy⟩ := show (xOpt, FOpt) ∈ {p : (Fin n → ℝ) × (NS ⊕ NT → NT ⊕ ND → Fin n → ℝ) |
      ∃ y, S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) p.1 p.2 y} from
    S.epigraph_proj_eq hW ▸ ⟨hOpt, zKOpt, hfeas⟩
  have horig : S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) xOpt FOpt
      (-net.evalScalar Real.relu xOpt) := ((isFeasible_iff ..).mp hy).2.2.2.2.2.1 ▸ hy
  exact ⟨S.isFeasible_subset_epigraph net horig, fun q hq ↦ @hmin q hq, horig,
    fun q hq ↦ @hmin (_, _, _, _) (S.isFeasible_subset_epigraph net hq)⟩

/-- Continuous variable-count advantage of the epigraph embedding (`net.totalHiddenNeurons` hidden
activation variables) over the MIP/LP relaxation (`3 * net.totalHiddenNeurons` variables). -/
theorem epigraph_le_mip_vars {k n : ℕ} {width : Fin (k + 1) → ℕ} (net : Ficnn n 1 width) :
    net.totalHiddenNeurons ≤ 3 * net.totalHiddenNeurons ∧
      (0 < net.totalHiddenNeurons → net.totalHiddenNeurons < 3 * net.totalHiddenNeurons) :=
  ⟨by omega, fun hpos ↦ by omega⟩

end FoodAidEpigraph

end FoodAidSpec

section FoodAidWitness

private lemma foodAid_proc_sum_eq_dest_sum {NS NT ND K : Type*} [Fintype NS] [Fintype NT]
    [Fintype ND] (F : NS ⊕ NT → NT ⊕ ND → K → ℝ)
    (hbal : ∀ (i : NT) (k : K),
      ∑ j : NT ⊕ ND, F (Sum.inr i) j k = ∑ j : NS ⊕ NT, F j (Sum.inl i) k) (k : K) :
    ∑ i : NS, ∑ j : NT ⊕ ND, F (Sum.inl i) j k = ∑ d : ND, ∑ i : NS ⊕ NT, F i (Sum.inr d) k := by
  have hsum_bal : ∑ t : NT, ∑ j : NT ⊕ ND, F (Sum.inr t) j k =
      ∑ t : NT, ∑ j : NS ⊕ NT, F j (Sum.inl t) k := Finset.sum_congr rfl fun t _ ↦ hbal t k
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib] at hsum_bal ⊢
  have h1 : (∑ t : NT, ∑ t' : NT, F (Sum.inr t) (Sum.inl t') k) =
      ∑ t : NT, ∑ t' : NT, F (Sum.inr t') (Sum.inl t) k := Finset.sum_comm
  have h2 : (∑ i : NS, ∑ d : ND, F (Sum.inl i) (Sum.inr d) k) =
      ∑ d : ND, ∑ i : NS, F (Sum.inl i) (Sum.inr d) k := Finset.sum_comm
  have h3 : (∑ i : NS, ∑ t : NT, F (Sum.inl i) (Sum.inl t) k) =
      ∑ t : NT, ∑ i : NS, F (Sum.inl i) (Sum.inl t) k := Finset.sum_comm
  have h4 : (∑ t : NT, ∑ d : ND, F (Sum.inr t) (Sum.inr d) k) =
      ∑ d : ND, ∑ t : NT, F (Sum.inr t) (Sum.inr d) k := Finset.sum_comm
  linarith

private noncomputable def foodSpecEx : FoodAidSpec (Fin 2) (Fin 2) (Fin 2) (Fin 3) (Fin 2) :=
  { procCost := fun i _ ↦ (i : ℝ) + 1, transCost := fun _ _ _ ↦ 1, demand := fun _ ↦ 1
    days := 1, tonToGram := 1
    nutrientContent := fun k l ↦ if l = 0 then (if k = 2 then 1 else 0) else 1
    minNutrient := fun l ↦ if l = 0 then 10 else 35, salt := 0, sugar := 1
    palatabilityMin := 1 / 2 }

private noncomputable def foodNetEx : Ficnn (k := 0) 3 1 (fun _ ↦ 2) :=
  { firstSkip := Matrix.of fun r c ↦ if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 2) then 1 else 0
    firstBias := fun r ↦ if r = 0 then 0 else -10, interWeight := fun l ↦ Fin.elim0 l
    interSkip := fun l ↦ Fin.elim0 l, interBias := fun l ↦ Fin.elim0 l
    outWeight := Matrix.of fun _ _ ↦ 1 / 10, outSkip := 0, outBias := fun _ ↦ -2 }

private lemma foodNetEx_isNonnegWeights : foodNetEx.IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]; exact ⟨fun l ↦ Fin.elim0 l, fun _ _ ↦ by simp [foodNetEx]⟩

private lemma foodNetEx_evalScalar (x : Fin 3 → ℝ) : foodNetEx.evalScalar Real.relu x =
    (1 / 10 : ℝ) * Real.relu (x 0) + (1 / 10 : ℝ) * Real.relu (x 2 - 10) - 2 := by
  rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
    Ficnn.evalHidden_zero]
  simp only [foodNetEx, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Matrix.zero_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue]; norm_num; ring_nf

private noncomputable def foodXStar : Fin 3 → ℝ := ![5, 20, 10]

private noncomputable def foodFStar : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Fin 3 → ℝ :=
  fun i j k ↦ if i = Sum.inl 0 ∧ ∃ d : Fin 2, j = Sum.inr d then foodXStar k else 0

private lemma foodSpecEx_lower_bound {x : Fin 3 → ℝ} {F : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Fin 3 → ℝ}
    (hbal : ∀ i k, ∑ j : Fin 2 ⊕ Fin 2, F (Sum.inr i) j k = ∑ j : Fin 2 ⊕ Fin 2, F j (Sum.inl i) k)
    (hdem : ∀ i k, foodSpecEx.tonToGram * ∑ j : Fin 2 ⊕ Fin 2, F j (Sum.inr i) k =
      foodSpecEx.demand i * x k * foodSpecEx.days)
    (hnut : ∀ l, foodSpecEx.minNutrient l ≤ ∑ k : Fin 3, foodSpecEx.nutrientContent k l * x k)
    (hsalt : x foodSpecEx.salt = 5) (hsug : x foodSpecEx.sugar = 20)
    (hF0 : ∀ i j k, 0 ≤ F i j k) : 140 ≤ foodSpecEx.objective F := by
  have hdest_k : ∀ k : Fin 3, ∑ d : Fin 2, ∑ i : Fin 2 ⊕ Fin 2, F i (Sum.inr d) k = 2 * x k :=
    fun k ↦ by have h0 := hdem 0 k; have h1 := hdem 1 k
               simp only [foodSpecEx, one_mul, mul_one] at h0 h1
               rw [Fin.sum_univ_two, h0, h1]; ring
  have hproc_ge : 2 * ∑ k : Fin 3, x k ≤ ∑ i : Fin 2, ∑ j : Fin 2 ⊕ Fin 2, ∑ k : Fin 3,
      foodSpecEx.procCost i k * F (Sum.inl i) j k := by
    have h1 : (∑ i : Fin 2, ∑ j : Fin 2 ⊕ Fin 2, ∑ k : Fin 3, F (Sum.inl i) j k) ≤
        ∑ i : Fin 2, ∑ j : Fin 2 ⊕ Fin 2, ∑ k : Fin 3,
          foodSpecEx.procCost i k * F (Sum.inl i) j k :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
        le_mul_of_one_le_left (hF0 (Sum.inl i) j k)
          (by dsimp only [foodSpecEx]; linarith [Nat.cast_nonneg (α := ℝ) i])
    have hsw1 : ∀ i : Fin 2, (∑ j : Fin 2 ⊕ Fin 2, ∑ k : Fin 3, F (Sum.inl i) j k) =
        ∑ k : Fin 3, ∑ j : Fin 2 ⊕ Fin 2, F (Sum.inl i) j k := fun _ ↦ Finset.sum_comm
    simp_rw [hsw1] at h1; rw [Finset.sum_comm] at h1
    have hsw : (∑ k : Fin 3, ∑ i : Fin 2, ∑ j : Fin 2 ⊕ Fin 2, F (Sum.inl i) j k) =
        2 * ∑ k : Fin 3, x k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [foodAid_proc_sum_eq_dest_sum F hbal k, hdest_k k]
    linarith
  have htrans_ge : 2 * ∑ k : Fin 3, x k ≤ ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin 2 ⊕ Fin 2, ∑ k : Fin 3,
      foodSpecEx.transCost i j k * F i j k := by
    have h0 : (∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin 2 ⊕ Fin 2, ∑ k : Fin 3,
        foodSpecEx.transCost i j k * F i j k) =
        ∑ j : Fin 2 ⊕ Fin 2, ∑ i : Fin 2 ⊕ Fin 2, ∑ k : Fin 3, F i j k := by
      simp only [foodSpecEx, one_mul]; exact Finset.sum_comm
    have hnn : 0 ≤ ∑ t : Fin 2, ∑ i : Fin 2 ⊕ Fin 2, ∑ k : Fin 3, F i (Sum.inl t) k :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hF0 _ _ _
    have hsw2 : ∀ d : Fin 2, (∑ i : Fin 2 ⊕ Fin 2, ∑ k : Fin 3, F i (Sum.inr d) k) =
        ∑ k : Fin 3, ∑ i : Fin 2 ⊕ Fin 2, F i (Sum.inr d) k := fun _ ↦ Finset.sum_comm
    have hdest : (∑ d : Fin 2, ∑ i : Fin 2 ⊕ Fin 2, ∑ k : Fin 3, F i (Sum.inr d) k) =
        2 * ∑ k : Fin 3, x k := by
      simp_rw [hsw2]; rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hdest_k k
    rw [h0, Fintype.sum_sum_type]; linarith
  have hx_sum : 35 ≤ ∑ k : Fin 3, x k := by
    have hnut0 := hnut 0; have hx0 : x 0 = 5 := hsalt; have hx1 : x 1 = 20 := hsug
    simp only [foodSpecEx, Fin.sum_univ_three, Fin.isValue] at hnut0 ⊢; norm_num at hnut0; linarith
  rw [FoodAidSpec.objective_def]; linarith

/-- Nondegenerate instantiation of `FoodAidSpec (Fin 2) (Fin 2) (Fin 2) (Fin 3) (Fin 2)`:
positive costs, demands, and `tonToGram`, nonempty feasibility, boundedness below, exact
epigraph-to-original optimality, and an optimal slack witness when `-net(x*) > t`. -/
theorem exists_foodAidSpec_nondegenerate :
    ∃ (S : FoodAidSpec (Fin 2) (Fin 2) (Fin 2) (Fin 3) (Fin 2)) (width : Fin 1 → ℕ)
      (net : Ficnn (k := 0) 3 1 width) (xStar : Fin 3 → ℝ)
      (FStar : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Fin 3 → ℝ) (zKSlack : ℝ),
      S.salt = 0 ∧ S.sugar = 1 ∧ (∀ i k, 0 < S.procCost i k) ∧
      (∀ i j k, 0 < S.transCost i j k) ∧ (∀ i, 0 < S.demand i) ∧ 0 < S.days ∧ 0 < S.tonToGram ∧
      net.IsNonnegWeights ∧ 0 < net.totalHiddenNeurons ∧
      ({p : (Fin 3 → ℝ) × (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Fin 3 → ℝ) × ℝ |
        S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) p.1 p.2.1 p.2.2}).Nonempty ∧
      BddBelow ((fun p : (Fin 3 → ℝ) × (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Fin 3 → ℝ) × ℝ ↦
        S.objective p.2.1) ''
        {p | S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) p.1 p.2.1 p.2.2}) ∧
      S.IsEpigraphFeasible net xStar FStar
        (net.evalHidden Real.relu xStar) (net.evalScalar Real.relu xStar) ∧
      IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Fin 3 → ℝ) ×
          Ficnn.HiddenState width × ℝ ↦ S.objective p.2.1)
        {p | S.IsEpigraphFeasible net p.1 p.2.1 p.2.2.1 p.2.2.2}
        (xStar, FStar, net.evalHidden Real.relu xStar, net.evalScalar Real.relu xStar) ∧
      S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) xStar FStar
        (-net.evalScalar Real.relu xStar) ∧
      IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Fin 3 → ℝ) × ℝ ↦
          S.objective p.2.1)
        {p | S.IsFeasible (fun u ↦ -net.evalScalar Real.relu u) p.1 p.2.1 p.2.2}
        (xStar, FStar, -net.evalScalar Real.relu xStar) ∧
      S.palatabilityMin < -net.evalScalar Real.relu xStar ∧
      zKSlack ≠ net.evalScalar Real.relu xStar ∧
      S.IsEpigraphFeasible net xStar FStar (net.evalHidden Real.relu xStar) zKSlack ∧
      IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Fin 3 → ℝ) ×
          Ficnn.HiddenState width × ℝ ↦ S.objective p.2.1)
        {p | S.IsEpigraphFeasible net p.1 p.2.1 p.2.2.1 p.2.2.2}
        (xStar, FStar, net.evalHidden Real.relu xStar, zKSlack) := by
  have hnet_x : foodNetEx.evalScalar Real.relu foodXStar = -3 / 2 := by
    rw [foodNetEx_evalScalar]; simp only [foodXStar, Matrix.cons_val_zero, Matrix.cons_val]
    norm_num [Real.relu_def]
  have horigStar : foodSpecEx.IsFeasible (fun u ↦ -foodNetEx.evalScalar Real.relu u)
      foodXStar foodFStar (-foodNetEx.evalScalar Real.relu foodXStar) := by
    rw [FoodAidSpec.isFeasible_iff]
    refine ⟨fun _ _ ↦ by simp [foodFStar], fun _ _ ↦ by simp [foodSpecEx, foodFStar],
      fun l ↦ by fin_cases l; · simp [foodSpecEx, foodXStar]
                 · simp [foodSpecEx, foodXStar, Fin.sum_univ_three]; norm_num,
      by simp [foodSpecEx, foodXStar], by simp [foodSpecEx, foodXStar], rfl,
      by rw [hnet_x]; norm_num [foodSpecEx], fun k ↦ by fin_cases k <;> norm_num [foodXStar],
      fun i j k ↦ ?_⟩
    dsimp only [foodFStar]; split_ifs
    · fin_cases k <;> norm_num [foodXStar]
    · exact le_rfl
  have hobj_star : foodSpecEx.objective foodFStar = 140 := by
    rw [FoodAidSpec.objective_def]
    simp only [foodSpecEx, foodFStar, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three,
      foodXStar]; norm_num
  have hmin_epi : IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Fin 3 → ℝ) ×
        Ficnn.HiddenState (fun _ ↦ 2) × ℝ ↦ foodSpecEx.objective p.2.1)
      {p | foodSpecEx.IsEpigraphFeasible foodNetEx p.1 p.2.1 p.2.2.1 p.2.2.2}
      (foodXStar, foodFStar, foodNetEx.evalHidden Real.relu foodXStar,
        foodNetEx.evalScalar Real.relu foodXStar) := fun q hq ↦ by
    rw [Set.mem_ofPred_eq, FoodAidSpec.isEpigraphFeasible_iff] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, _, _, _, _, h10⟩
    have hlb := foodSpecEx_lower_bound h1 h2 h3 h4 h5 h10
    change foodSpecEx.objective foodFStar ≤ _; linarith
  have hepi_tight := foodSpecEx.epigraph_tight_at_opt foodNetEx_isNonnegWeights
    (foodSpecEx.isFeasible_subset_epigraph foodNetEx horigStar) hmin_epi
  have hslack_feas : foodSpecEx.IsEpigraphFeasible foodNetEx foodXStar foodFStar
      (foodNetEx.evalHidden Real.relu foodXStar) (-1 / 2) := by
    rcases (FoodAidSpec.isEpigraphFeasible_iff ..).mp hepi_tight.1 with
      ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10⟩
    refine (FoodAidSpec.isEpigraphFeasible_iff ..).mpr
      ⟨h1, h2, h3, h4, h5, h6, ?_, by norm_num [foodSpecEx], h9, h10⟩
    rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def, hnet_x]; norm_num
  refine ⟨foodSpecEx, fun _ ↦ 2, foodNetEx, foodXStar, foodFStar, -1 / 2, rfl, rfl,
    fun i _ ↦ by dsimp only [foodSpecEx]; linarith [Nat.cast_nonneg (α := ℝ) i],
    fun _ _ _ ↦ by simp [foodSpecEx], fun _ ↦ zero_lt_one, zero_lt_one, zero_lt_one,
    foodNetEx_isNonnegWeights, by rw [Ficnn.totalHiddenNeurons_def]; norm_num,
    ⟨(foodXStar, foodFStar, -foodNetEx.evalScalar Real.relu foodXStar), horigStar⟩,
    ⟨140, fun _ ⟨⟨_, _, _⟩, hf, hv⟩ ↦ by
      rw [Set.mem_ofPred_eq, FoodAidSpec.isFeasible_iff] at hf
      rcases hf with ⟨h1, h2, h3, h4, h5, _, _, _, h9⟩
      exact hv ▸ foodSpecEx_lower_bound h1 h2 h3 h4 h5 h9⟩,
    hepi_tight.1, hepi_tight.2.1, hepi_tight.2.2.1, hepi_tight.2.2.2,
    by rw [hnet_x]; norm_num [foodSpecEx], by rw [hnet_x]; norm_num, hslack_feas, hmin_epi⟩

end FoodAidWitness

/-! ### 2. Case 2: Oil Well Routing (`OilRoutingSpec`) -/

namespace OilRoutingSpec

section OilDefs

/-- Total oil flow arriving at separators across all risers. -/
def objective {NW NM NS : Type*} [Fintype NM] (_ : OilRoutingSpec NW NM NS)
    (qRiser : NM → Fin 3 → ℝ) : ℝ := ∑ m : NM, qRiser m 0

theorem objective_def {NW NM NS : Type*} [Fintype NM] (S : OilRoutingSpec NW NM NS)
    (qRiser : NM → Fin 3 → ℝ) : S.objective qRiser = ∑ m : NM, qRiser m 0 := rfl

/-- Total incoming pipe value at manifold `m` across adjacent wells (`∑_{e ∈ E_m^{in}}`). -/
noncomputable def pipeIn {NW NM NS : Type*} [Fintype NW] (S : OilRoutingSpec NW NM NS)
    (f : NW → NM → ℝ) (m : NM) : ℝ := by
  classical exact ∑ w : NW, if S.pipeAdj w m then f w m else 0

theorem pipeIn_def {NW NM NS : Type*} [Fintype NW] (S : OilRoutingSpec NW NM NS)
    (f : NW → NM → ℝ) (m : NM) :
    S.pipeIn f m = by classical exact ∑ w : NW, if S.pipeAdj w m then f w m else 0 := rfl

@[simp] theorem pipeIn_eq_sum_ite {NW NM NS : Type*} [Fintype NW] (S : OilRoutingSpec NW NM NS)
    [DecidableRel S.pipeAdj] (f : NW → NM → ℝ) (m : NM) :
    S.pipeIn f m = ∑ w : NW, if S.pipeAdj w m then f w m else 0 := by
  rw [pipeIn_def]; exact Finset.sum_congr rfl fun w _ ↦ by by_cases h : S.pipeAdj w m <;> simp [h]

/-- Total outgoing pipe value from well `w` across adjacent manifolds (`∑_{e ∈ E_w^{out}}`). -/
noncomputable def wellOut {NW NM NS : Type*} [Fintype NM] (S : OilRoutingSpec NW NM NS)
    (f : NW → NM → ℝ) (w : NW) : ℝ := by
  classical exact ∑ m : NM, if S.pipeAdj w m then f w m else 0

theorem wellOut_def {NW NM NS : Type*} [Fintype NM] (S : OilRoutingSpec NW NM NS)
    (f : NW → NM → ℝ) (w : NW) :
    S.wellOut f w = by classical exact ∑ m : NM, if S.pipeAdj w m then f w m else 0 := rfl

@[simp] theorem wellOut_eq_sum_ite {NW NM NS : Type*} [Fintype NM] (S : OilRoutingSpec NW NM NS)
    [DecidableRel S.pipeAdj] (f : NW → NM → ℝ) (w : NW) :
    S.wellOut f w = ∑ m : NM, if S.pipeAdj w m then f w m else 0 := by
  rw [wellOut_def]; exact Finset.sum_congr rfl fun m _ ↦ by by_cases h : S.pipeAdj w m <;> simp [h]

variable {NW NM NS : Type*} [Fintype NW] [Fintype NM]

/-- Exact feasibility predicate for three-phase oil well routing with well curves `wellFlow` and
riser pressure drop functions `riserDrop`. -/
def IsFeasible (S : OilRoutingSpec NW NM NS) (wellFlow : NW → ℝ → ℝ)
    (riserDrop : NM → (Fin 4 → ℝ) → ℝ) (y : NW → NM → ℝ) (qPipe : NW → NM → Fin 3 → ℝ)
    (qRiser : NM → Fin 3 → ℝ) (pW : NW → ℝ) (pM : NM → ℝ) (pS : NS → ℝ) : Prop :=
  (∀ c m, S.pipeIn (qPipe · · c) m = qRiser m c) ∧
  (∀ m, pS (S.riserTarget m) = riserDrop m ![qRiser m 0, qRiser m 1, qRiser m 2, pM m]) ∧
  (∀ w m, S.pipeAdj w m → (-S.manPHigh m + S.wellPLow w) * (1 - y w m) ≤ pW w - pM m ∧
    pW w - pM m ≤ (S.wellPHigh w - S.manPLow m) * (1 - y w m)) ∧ (∀ w, S.wellOut y w ≤ 1) ∧
  (∀ w m c, S.pipeAdj w m → y w m * S.flowLow w m c ≤ qPipe w m c ∧
    qPipe w m c ≤ y w m * S.flowHigh w m c) ∧
  (∀ w, S.wellPLow w ≤ pW w ∧ pW w ≤ S.wellPHigh w) ∧
  (∀ m, S.manPLow m ≤ pM m ∧ pM m ≤ S.manPHigh m) ∧
  (∀ s, S.sepPLow s ≤ pS s ∧ pS s ≤ S.sepPHigh s) ∧
  (∀ w, S.wellOut (qPipe · · 0) w = wellFlow w (pW w)) ∧
  (∀ w, S.wellOut (qPipe · · 1) w = S.gor w * S.wellOut (qPipe · · 0) w) ∧
  (∀ w, S.wellOut (qPipe · · 2) w = S.wor w * S.wellOut (qPipe · · 0) w) ∧
  (∀ s, pS s = S.sepFixedP s) ∧ ∀ w m, S.pipeAdj w m → y w m = 0 ∨ y w m = 1

section
variable (S : OilRoutingSpec NW NM NS) (wellFlow : NW → ℝ → ℝ)
  (riserDrop : NM → (Fin 4 → ℝ) → ℝ) (y : NW → NM → ℝ) (qPipe : NW → NM → Fin 3 → ℝ)
  (qRiser : NM → Fin 3 → ℝ) (pW : NW → ℝ) (pM : NM → ℝ) (pS : NS → ℝ)

theorem isFeasible_def : S.IsFeasible wellFlow riserDrop y qPipe qRiser pW pM pS =
    ((∀ c m, S.pipeIn (qPipe · · c) m = qRiser m c) ∧
    (∀ m, pS (S.riserTarget m) = riserDrop m ![qRiser m 0, qRiser m 1, qRiser m 2, pM m]) ∧
    (∀ w m, S.pipeAdj w m → (-S.manPHigh m + S.wellPLow w) * (1 - y w m) ≤ pW w - pM m ∧
      pW w - pM m ≤ (S.wellPHigh w - S.manPLow m) * (1 - y w m)) ∧ (∀ w, S.wellOut y w ≤ 1) ∧
    (∀ w m c, S.pipeAdj w m → y w m * S.flowLow w m c ≤ qPipe w m c ∧
      qPipe w m c ≤ y w m * S.flowHigh w m c) ∧
    (∀ w, S.wellPLow w ≤ pW w ∧ pW w ≤ S.wellPHigh w) ∧
    (∀ m, S.manPLow m ≤ pM m ∧ pM m ≤ S.manPHigh m) ∧
    (∀ s, S.sepPLow s ≤ pS s ∧ pS s ≤ S.sepPHigh s) ∧
    (∀ w, S.wellOut (qPipe · · 0) w = wellFlow w (pW w)) ∧
    (∀ w, S.wellOut (qPipe · · 1) w = S.gor w * S.wellOut (qPipe · · 0) w) ∧
    (∀ w, S.wellOut (qPipe · · 2) w = S.wor w * S.wellOut (qPipe · · 0) w) ∧
    (∀ s, pS s = S.sepFixedP s) ∧ ∀ w m, S.pipeAdj w m → y w m = 0 ∨ y w m = 1) := rfl

@[simp, grind =] theorem isFeasible_iff :
    S.IsFeasible wellFlow riserDrop y qPipe qRiser pW pM pS ↔
      (∀ c m, S.pipeIn (qPipe · · c) m = qRiser m c) ∧
      (∀ m, pS (S.riserTarget m) = riserDrop m ![qRiser m 0, qRiser m 1, qRiser m 2, pM m]) ∧
      (∀ w m, S.pipeAdj w m → (-S.manPHigh m + S.wellPLow w) * (1 - y w m) ≤ pW w - pM m ∧
        pW w - pM m ≤ (S.wellPHigh w - S.manPLow m) * (1 - y w m)) ∧ (∀ w, S.wellOut y w ≤ 1) ∧
      (∀ w m c, S.pipeAdj w m → y w m * S.flowLow w m c ≤ qPipe w m c ∧
        qPipe w m c ≤ y w m * S.flowHigh w m c) ∧
      (∀ w, S.wellPLow w ≤ pW w ∧ pW w ≤ S.wellPHigh w) ∧
      (∀ m, S.manPLow m ≤ pM m ∧ pM m ≤ S.manPHigh m) ∧
      (∀ s, S.sepPLow s ≤ pS s ∧ pS s ≤ S.sepPHigh s) ∧
      (∀ w, S.wellOut (qPipe · · 0) w = wellFlow w (pW w)) ∧
      (∀ w, S.wellOut (qPipe · · 1) w = S.gor w * S.wellOut (qPipe · · 0) w) ∧
      (∀ w, S.wellOut (qPipe · · 2) w = S.wor w * S.wellOut (qPipe · · 0) w) ∧
      (∀ s, pS s = S.sepFixedP s) ∧ ∀ w m, S.pipeAdj w m → y w m = 0 ∨ y w m = 1 := Iff.rfl

end

/-- Epigraph embedding feasibility for `OilRoutingSpec` with negated-target concave well surrogates
`-wellNet w` and convex riser surrogates `riserNet m`. -/
def IsEpigraphFeasible {kWell : NW → ℕ} {kRiser : NM → ℕ}
    {wellWidth : (w : NW) → Fin (kWell w + 1) → ℕ}
    {riserWidth : (m : NM) → Fin (kRiser m + 1) → ℕ} (S : OilRoutingSpec NW NM NS)
    (wellNet : (w : NW) → Ficnn 1 1 (wellWidth w)) (riserNet : (m : NM) → Ficnn 4 1 (riserWidth m))
    (y : NW → NM → ℝ) (qPipe : NW → NM → Fin 3 → ℝ) (qRiser : NM → Fin 3 → ℝ) (pW : NW → ℝ)
    (pM : NM → ℝ) (pS : NS → ℝ) (hWell : (w : NW) → Ficnn.HiddenState (wellWidth w))
    (zWell : NW → ℝ) (hRiser : (m : NM) → Ficnn.HiddenState (riserWidth m)) (zRiser : NM → ℝ) :
    Prop :=
  (∀ c m, S.pipeIn (qPipe · · c) m = qRiser m c) ∧
  (∀ m, (riserNet m).IsEpigraphHidden ![qRiser m 0, qRiser m 1, qRiser m 2, pM m] (hRiser m) ∧
    (riserNet m).epigraphOutput ![qRiser m 0, qRiser m 1, qRiser m 2, pM m] (hRiser m) 0 ≤
      zRiser m ∧ pS (S.riserTarget m) = zRiser m) ∧
  (∀ w m, S.pipeAdj w m → (-S.manPHigh m + S.wellPLow w) * (1 - y w m) ≤ pW w - pM m ∧
    pW w - pM m ≤ (S.wellPHigh w - S.manPLow m) * (1 - y w m)) ∧ (∀ w, S.wellOut y w ≤ 1) ∧
  (∀ w m c, S.pipeAdj w m → y w m * S.flowLow w m c ≤ qPipe w m c ∧
    qPipe w m c ≤ y w m * S.flowHigh w m c) ∧
  (∀ w, S.wellPLow w ≤ pW w ∧ pW w ≤ S.wellPHigh w) ∧
  (∀ m, S.manPLow m ≤ pM m ∧ pM m ≤ S.manPHigh m) ∧
  (∀ s, S.sepPLow s ≤ pS s ∧ pS s ≤ S.sepPHigh s) ∧
  (∀ w, (wellNet w).IsEpigraphHidden (fun _ ↦ pW w) (hWell w) ∧
    (wellNet w).epigraphOutput (fun _ ↦ pW w) (hWell w) 0 ≤ zWell w ∧
    S.wellOut (qPipe · · 0) w = -zWell w) ∧
  (∀ w, S.wellOut (qPipe · · 1) w = S.gor w * S.wellOut (qPipe · · 0) w) ∧
  (∀ w, S.wellOut (qPipe · · 2) w = S.wor w * S.wellOut (qPipe · · 0) w) ∧
  (∀ s, pS s = S.sepFixedP s) ∧ ∀ w m, S.pipeAdj w m → y w m = 0 ∨ y w m = 1

section
variable {kWell : NW → ℕ} {kRiser : NM → ℕ} {wellWidth : (w : NW) → Fin (kWell w + 1) → ℕ}
  {riserWidth : (m : NM) → Fin (kRiser m + 1) → ℕ} (S : OilRoutingSpec NW NM NS)
  (wellNet : (w : NW) → Ficnn 1 1 (wellWidth w)) (riserNet : (m : NM) → Ficnn 4 1 (riserWidth m))
  (y : NW → NM → ℝ) (qPipe : NW → NM → Fin 3 → ℝ) (qRiser : NM → Fin 3 → ℝ) (pW : NW → ℝ)
  (pM : NM → ℝ) (pS : NS → ℝ) (hWell : (w : NW) → Ficnn.HiddenState (wellWidth w))
  (zWell : NW → ℝ) (hRiser : (m : NM) → Ficnn.HiddenState (riserWidth m)) (zRiser : NM → ℝ)

theorem isEpigraphFeasible_def :
    S.IsEpigraphFeasible wellNet riserNet y qPipe qRiser pW pM pS hWell zWell hRiser zRiser =
      ((∀ c m, S.pipeIn (qPipe · · c) m = qRiser m c) ∧
      (∀ m, (riserNet m).IsEpigraphHidden ![qRiser m 0, qRiser m 1, qRiser m 2, pM m] (hRiser m) ∧
        (riserNet m).epigraphOutput ![qRiser m 0, qRiser m 1, qRiser m 2, pM m] (hRiser m) 0 ≤
          zRiser m ∧ pS (S.riserTarget m) = zRiser m) ∧
      (∀ w m, S.pipeAdj w m → (-S.manPHigh m + S.wellPLow w) * (1 - y w m) ≤ pW w - pM m ∧
        pW w - pM m ≤ (S.wellPHigh w - S.manPLow m) * (1 - y w m)) ∧ (∀ w, S.wellOut y w ≤ 1) ∧
      (∀ w m c, S.pipeAdj w m → y w m * S.flowLow w m c ≤ qPipe w m c ∧
        qPipe w m c ≤ y w m * S.flowHigh w m c) ∧
      (∀ w, S.wellPLow w ≤ pW w ∧ pW w ≤ S.wellPHigh w) ∧
      (∀ m, S.manPLow m ≤ pM m ∧ pM m ≤ S.manPHigh m) ∧
      (∀ s, S.sepPLow s ≤ pS s ∧ pS s ≤ S.sepPHigh s) ∧
      (∀ w, (wellNet w).IsEpigraphHidden (fun _ ↦ pW w) (hWell w) ∧
        (wellNet w).epigraphOutput (fun _ ↦ pW w) (hWell w) 0 ≤ zWell w ∧
        S.wellOut (qPipe · · 0) w = -zWell w) ∧
      (∀ w, S.wellOut (qPipe · · 1) w = S.gor w * S.wellOut (qPipe · · 0) w) ∧
      (∀ w, S.wellOut (qPipe · · 2) w = S.wor w * S.wellOut (qPipe · · 0) w) ∧
      (∀ s, pS s = S.sepFixedP s) ∧ ∀ w m, S.pipeAdj w m → y w m = 0 ∨ y w m = 1) := rfl

@[simp, grind =] theorem isEpigraphFeasible_iff :
    S.IsEpigraphFeasible wellNet riserNet y qPipe qRiser pW pM pS hWell zWell hRiser zRiser ↔
      (∀ c m, S.pipeIn (qPipe · · c) m = qRiser m c) ∧
      (∀ m, (riserNet m).IsEpigraphHidden ![qRiser m 0, qRiser m 1, qRiser m 2, pM m] (hRiser m) ∧
        (riserNet m).epigraphOutput ![qRiser m 0, qRiser m 1, qRiser m 2, pM m] (hRiser m) 0 ≤
          zRiser m ∧ pS (S.riserTarget m) = zRiser m) ∧
      (∀ w m, S.pipeAdj w m → (-S.manPHigh m + S.wellPLow w) * (1 - y w m) ≤ pW w - pM m ∧
        pW w - pM m ≤ (S.wellPHigh w - S.manPLow m) * (1 - y w m)) ∧ (∀ w, S.wellOut y w ≤ 1) ∧
      (∀ w m c, S.pipeAdj w m → y w m * S.flowLow w m c ≤ qPipe w m c ∧
        qPipe w m c ≤ y w m * S.flowHigh w m c) ∧
      (∀ w, S.wellPLow w ≤ pW w ∧ pW w ≤ S.wellPHigh w) ∧
      (∀ m, S.manPLow m ≤ pM m ∧ pM m ≤ S.manPHigh m) ∧
      (∀ s, S.sepPLow s ≤ pS s ∧ pS s ≤ S.sepPHigh s) ∧
      (∀ w, (wellNet w).IsEpigraphHidden (fun _ ↦ pW w) (hWell w) ∧
        (wellNet w).epigraphOutput (fun _ ↦ pW w) (hWell w) 0 ≤ zWell w ∧
        S.wellOut (qPipe · · 0) w = -zWell w) ∧
      (∀ w, S.wellOut (qPipe · · 1) w = S.gor w * S.wellOut (qPipe · · 0) w) ∧
      (∀ w, S.wellOut (qPipe · · 2) w = S.wor w * S.wellOut (qPipe · · 0) w) ∧
      (∀ s, pS s = S.sepFixedP s) ∧ ∀ w m, S.pipeAdj w m → y w m = 0 ∨ y w m = 1 := Iff.rfl

end

/-- Every exact feasible oil-routing solution embeds into `IsEpigraphFeasible` via the exact
forward-pass hidden states and scalar outputs of `wellNet` and `riserNet`. -/
theorem isFeasible_to_epigraph {kWell : NW → ℕ} {kRiser : NM → ℕ}
    {wellWidth : (w : NW) → Fin (kWell w + 1) → ℕ}
    {riserWidth : (m : NM) → Fin (kRiser m + 1) → ℕ} (S : OilRoutingSpec NW NM NS)
    (wellNet : (w : NW) → Ficnn 1 1 (wellWidth w)) (riserNet : (m : NM) → Ficnn 4 1 (riserWidth m))
    {y : NW → NM → ℝ} {qPipe : NW → NM → Fin 3 → ℝ} {qRiser : NM → Fin 3 → ℝ}
    {pW : NW → ℝ} {pM : NM → ℝ} {pS : NS → ℝ}
    (hfeas : S.IsFeasible (fun w u ↦ -(wellNet w).evalScalar Real.relu (fun _ ↦ u))
      (fun m v ↦ (riserNet m).evalScalar Real.relu v) y qPipe qRiser pW pM pS) :
    S.IsEpigraphFeasible wellNet riserNet y qPipe qRiser pW pM pS
      (fun w ↦ (wellNet w).evalHidden Real.relu (fun _ ↦ pW w))
      (fun w ↦ (wellNet w).evalScalar Real.relu (fun _ ↦ pW w))
      (fun m ↦ (riserNet m).evalHidden Real.relu ![qRiser m 0, qRiser m 1, qRiser m 2, pM m])
      (fun m ↦ (riserNet m).evalScalar Real.relu ![qRiser m 0, qRiser m 1, qRiser m 2, pM m]) := by
  rcases (isFeasible_iff ..).mp hfeas with
    ⟨hc1, hc2, hc3, hc4, hc5, h6w, h6m, h6s, hc7, hc8, hc9, hc10, hc11⟩
  refine (isEpigraphFeasible_iff ..).mpr ⟨hc1,
    fun m ↦ ⟨(riserNet m).isEpigraphHidden_evalHidden _, ?_, hc2 m⟩,
    hc3, hc4, hc5, h6w, h6m, h6s,
    fun w ↦ ⟨(wellNet w).isEpigraphHidden_evalHidden _, ?_, hc7 w⟩, hc8, hc9, hc10, hc11⟩
  · rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def]
  · rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def]

/-- Relaxation soundness for oil well routing: when the original feasible set is nonempty and the
epigraph objective image is bounded above, `sSup` of original oil flow is at most `sSup` of the
epigraph relaxation. -/
theorem isFeasible_subset_epigraph {kWell : NW → ℕ} {kRiser : NM → ℕ}
    {wellWidth : (w : NW) → Fin (kWell w + 1) → ℕ}
    {riserWidth : (m : NM) → Fin (kRiser m + 1) → ℕ} (S : OilRoutingSpec NW NM NS)
    (wellNet : (w : NW) → Ficnn 1 1 (wellWidth w)) (riserNet : (m : NM) → Ficnn 4 1 (riserWidth m))
    (hne : ({v : ℝ | ∃ y qPipe qRiser pW pM pS, S.IsFeasible
      (fun w u ↦ -(wellNet w).evalScalar Real.relu (fun _ ↦ u))
      (fun m v ↦ (riserNet m).evalScalar Real.relu v)
      y qPipe qRiser pW pM pS ∧ v = S.objective qRiser}).Nonempty)
    (hbdd : BddAbove {v : ℝ | ∃ y qPipe qRiser pW pM pS hW zW hR zR,
      S.IsEpigraphFeasible wellNet riserNet y qPipe qRiser pW pM pS hW zW hR zR ∧
        v = S.objective qRiser}) :
    sSup {v : ℝ | ∃ y qPipe qRiser pW pM pS, S.IsFeasible
        (fun w u ↦ -(wellNet w).evalScalar Real.relu (fun _ ↦ u))
        (fun m v ↦ (riserNet m).evalScalar Real.relu v)
        y qPipe qRiser pW pM pS ∧ v = S.objective qRiser} ≤
      sSup {v : ℝ | ∃ y qPipe qRiser pW pM pS hW zW hR zR,
        S.IsEpigraphFeasible wellNet riserNet y qPipe qRiser pW pM pS hW zW hR zR ∧
          v = S.objective qRiser} := by
  refine csSup_le_csSup hbdd hne ?_; rintro v ⟨y, qPipe, qRiser, pW, pM, pS, hfeas, rfl⟩
  exact ⟨y, qPipe, qRiser, pW, pM, pS, _, _, _, _, S.isFeasible_to_epigraph wellNet riserNet hfeas,
    rfl⟩

end OilDefs

section OilWitness

private def oilSpecEx : OilRoutingSpec (Fin 2) (Fin 2) (Fin 1) :=
  { pipeAdj := fun _ _ ↦ True, riserTarget := fun _ ↦ 0, wellPLow := fun _ ↦ 1
    wellPHigh := fun _ ↦ 2, manPLow := fun _ ↦ 1, manPHigh := fun _ ↦ 2, sepPLow := fun _ ↦ 1
    sepPHigh := fun _ ↦ 2, sepFixedP := fun _ ↦ 2, flowLow := fun _ _ _ ↦ 0
    flowHigh := fun _ _ _ ↦ 2, gor := fun _ ↦ 1, wor := fun _ ↦ 1 }

private noncomputable def oilWellNetEx : Ficnn (k := 0) 1 1 (fun _ ↦ 1) :=
  { firstSkip := Matrix.of fun _ _ ↦ 1, firstBias := fun _ ↦ -3 / 2
    interWeight := fun l ↦ Fin.elim0 l, interSkip := fun l ↦ Fin.elim0 l
    interBias := fun l ↦ Fin.elim0 l
    outWeight := Matrix.of fun _ _ ↦ 1, outSkip := Matrix.of fun _ _ ↦ 1, outBias := fun _ ↦ -2 }

private noncomputable def oilRiserNetEx : Ficnn (k := 0) 4 1 (fun _ ↦ 1) :=
  { firstSkip := Matrix.of fun _ j ↦ if j = 0 then -1 else 0, firstBias := fun _ ↦ 2
    interWeight := fun l ↦ Fin.elim0 l, interSkip := fun l ↦ Fin.elim0 l
    interBias := fun l ↦ Fin.elim0 l, outWeight := Matrix.of fun _ _ ↦ 1 / 2
    outSkip := Matrix.of fun _ j ↦ if j = 3 then 1 else 0, outBias := 0 }

private lemma oilWellNetEx_isNonnegWeights : oilWellNetEx.IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]; exact ⟨fun l ↦ Fin.elim0 l, fun _ _ ↦ by simp [oilWellNetEx]⟩

private lemma oilRiserNetEx_isNonnegWeights : oilRiserNetEx.IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]; exact ⟨fun l ↦ Fin.elim0 l, fun _ _ ↦ by simp [oilRiserNetEx]⟩

private lemma oilWellNetEx_evalScalar (p : ℝ) :
    oilWellNetEx.evalScalar Real.relu (fun _ ↦ p) = Real.relu (p - 3 / 2) + p - 2 := by
  rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
    Ficnn.evalHidden_zero]
  simp only [oilWellNetEx, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Fin.sum_univ_one]; ring_nf

private lemma oilRiserNetEx_evalScalar (q0 q1 q2 pM : ℝ) :
    oilRiserNetEx.evalScalar Real.relu ![q0, q1, q2, pM] =
      pM + (1 / 2 : ℝ) * Real.relu (2 - q0) := by
  rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
    Ficnn.evalHidden_zero]
  simp only [oilRiserNetEx, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
    Fin.sum_univ_one, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
  norm_num; ring_nf

private lemma oilSpecEx_flow_le_eight {y : Fin 2 → Fin 2 → ℝ} {qPipe : Fin 2 → Fin 2 → Fin 3 → ℝ}
    {qRiser : Fin 2 → Fin 3 → ℝ}
    (hc1 : ∀ c m, oilSpecEx.pipeIn (qPipe · · c) m = qRiser m c)
    (hc5 : ∀ w m c, oilSpecEx.pipeAdj w m → y w m * oilSpecEx.flowLow w m c ≤ qPipe w m c ∧
      qPipe w m c ≤ y w m * oilSpecEx.flowHigh w m c)
    (hc11 : ∀ w m, oilSpecEx.pipeAdj w m → y w m = 0 ∨ y w m = 1) :
    oilSpecEx.objective qRiser ≤ 8 := by
  have hpipe_le : ∀ w m, qPipe w m 0 ≤ 2 := fun w m ↦ by
    have hq := (hc5 w m 0 trivial).2
    rcases hc11 w m trivial with hy0 | hy1
    · simp only [oilSpecEx, hy0, zero_mul] at hq; linarith
    · simp only [oilSpecEx, hy1, one_mul] at hq; exact hq
  have hr_le : ∀ m : Fin 2, qRiser m 0 ≤ 4 := fun m ↦ by
    have hq := hc1 0 m; simp only [pipeIn_eq_sum_ite, oilSpecEx, ↓reduceIte, Fin.sum_univ_two] at hq
    linarith [hpipe_le 0 m, hpipe_le 1 m]
  rw [OilRoutingSpec.objective_def, Fin.sum_univ_two]; linarith [hr_le 0, hr_le 1]

private lemma oilSpecEx_orig_le_four_thirds {y : Fin 2 → Fin 2 → ℝ}
    {qPipe : Fin 2 → Fin 2 → Fin 3 → ℝ} {qRiser : Fin 2 → Fin 3 → ℝ}
    {pW pM : Fin 2 → ℝ} {pS : Fin 1 → ℝ}
    (hfeas : oilSpecEx.IsFeasible (fun _ u ↦ -(oilWellNetEx.evalScalar Real.relu (fun _ ↦ u)))
      (fun _ v ↦ oilRiserNetEx.evalScalar Real.relu v) y qPipe qRiser pW pM pS) :
    oilSpecEx.objective qRiser ≤ 4 / 3 := by
  rcases (isFeasible_iff ..).mp hfeas with
    ⟨hc1, hc2, hc3, hc4, hc5, _, _, _, hc7, _, _, hc10, hc11⟩
  have hpipe_nn : ∀ w m, 0 ≤ qPipe w m 0 := fun w m ↦ by
    simpa [oilSpecEx] using (hc5 w m 0 trivial).1
  have hpipe_ub : ∀ w m, qPipe w m 0 ≤ y w m * (2 - pM m) := fun w m ↦ by
    rcases hc11 w m trivial with hy0 | hy1
    · simpa only [oilSpecEx, hy0, zero_mul] using (hc5 w m 0 trivial).2
    · have hp_eq : pW w = pM m := by
        have hdiff := hc3 w m trivial; simp only [hy1, sub_self, mul_zero] at hdiff; linarith
      have hsum_w := hc7 w; simp only [wellOut_eq_sum_ite, oilSpecEx, ↓reduceIte] at hsum_w
      have hle := Finset.single_le_sum (fun m' _ ↦ hpipe_nn w m') (Finset.mem_univ m)
      rw [hsum_w, oilWellNetEx_evalScalar, hp_eq] at hle
      have hrelu := Real.relu_nonneg (pM m - 3 / 2); simp only [hy1, one_mul]; linarith
  have hman_ub : ∀ m : Fin 2, qRiser m 0 ≤ (2 / 3 : ℝ) * (y 0 m + y 1 m) := fun m ↦ by
    have hsum_q : qRiser m 0 = qPipe 0 m 0 + qPipe 1 m 0 := by
      simpa [pipeIn_eq_sum_ite, oilSpecEx, Fin.sum_univ_two] using (hc1 0 m).symm
    have hq_ub : qRiser m 0 ≤ (y 0 m + y 1 m) * (2 - pM m) := by
      linarith [hpipe_ub 0 m, hpipe_ub 1 m]
    have hreq : qRiser m 0 = 2 * pM m - 2 := by
      have hr := hc2 m; dsimp only [oilSpecEx] at hr
      rw [hc10 0, oilRiserNetEx_evalScalar] at hr; dsimp only [oilSpecEx] at hr
      by_cases hq2 : 2 ≤ qRiser m 0
      · rw [Real.relu_of_nonpos (by linarith)] at hr
        have hpM2 : pM m = 2 := by linarith
        have hb0 := hpipe_ub 0 m; have hb1 := hpipe_ub 1 m; rw [hpM2] at hb0 hb1; linarith
      · push Not at hq2; rw [Real.relu_of_nonneg (by linarith)] at hr; linarith
    rcases hc11 0 m trivial with h0 | h0 <;> rcases hc11 1 m trivial with h1 | h1 <;>
      simp only [h0, h1] at hq_ub ⊢ <;> linarith
  have hy0 := hc4 0; have hy1 := hc4 1
  simp only [wellOut_eq_sum_ite, oilSpecEx, ↓reduceIte, Fin.sum_univ_two] at hy0 hy1
  rw [OilRoutingSpec.objective_def, Fin.sum_univ_two]; linarith [hman_ub 0, hman_ub 1]

private lemma oilSpecEx_shared {q p : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    let yD : Fin 2 → Fin 2 → ℝ := fun w m ↦ if w = m then 1 else 0
    let qP : Fin 2 → Fin 2 → Fin 3 → ℝ := fun w m _ ↦ if w = m then q else 0
    let qR : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ q
    let pV : Fin 2 → ℝ := fun _ ↦ p
    let pS0 : Fin 1 → ℝ := fun _ ↦ 2
    (∀ c m, oilSpecEx.pipeIn (qP · · c) m = qR m c) ∧
    (∀ w m, oilSpecEx.pipeAdj w m → (-oilSpecEx.manPHigh m + oilSpecEx.wellPLow w) * (1 - yD w m) ≤
      pV w - pV m ∧ pV w - pV m ≤ (oilSpecEx.wellPHigh w - oilSpecEx.manPLow m) * (1 - yD w m)) ∧
    (∀ w, oilSpecEx.wellOut yD w ≤ 1) ∧
    (∀ w m c, oilSpecEx.pipeAdj w m → yD w m * oilSpecEx.flowLow w m c ≤ qP w m c ∧
      qP w m c ≤ yD w m * oilSpecEx.flowHigh w m c) ∧
    (∀ w, oilSpecEx.wellPLow w ≤ pV w ∧ pV w ≤ oilSpecEx.wellPHigh w) ∧
    (∀ m, oilSpecEx.manPLow m ≤ pV m ∧ pV m ≤ oilSpecEx.manPHigh m) ∧
    (∀ s, oilSpecEx.sepPLow s ≤ pS0 s ∧ pS0 s ≤ oilSpecEx.sepPHigh s) ∧
    (∀ w, oilSpecEx.wellOut (qP · · 1) w = oilSpecEx.gor w * oilSpecEx.wellOut (qP · · 0) w) ∧
    (∀ w, oilSpecEx.wellOut (qP · · 2) w = oilSpecEx.wor w * oilSpecEx.wellOut (qP · · 0) w) ∧
    (∀ s, pS0 s = oilSpecEx.sepFixedP s) ∧ ∀ w m, oilSpecEx.pipeAdj w m → yD w m = 0 ∨ yD w m = 1 :=
  ⟨fun _ m ↦ by fin_cases m <;> simp [pipeIn_eq_sum_ite, oilSpecEx],
    fun w m _ ↦ by by_cases h : w = m <;> simp [oilSpecEx, h],
    fun w ↦ by fin_cases w <;> simp [wellOut_eq_sum_ite, oilSpecEx],
    fun w m c _ ↦ by by_cases h : w = m <;> simp [oilSpecEx, h, hq0, hq2],
    fun _ ↦ ⟨hp1, hp2⟩, fun _ ↦ ⟨hp1, hp2⟩, fun _ ↦ by simp [oilSpecEx],
    fun w ↦ by fin_cases w <;> simp [wellOut_eq_sum_ite, oilSpecEx],
    fun w ↦ by fin_cases w <;> simp [wellOut_eq_sum_ite, oilSpecEx],
    fun _ ↦ rfl, fun w m _ ↦ by dsimp only; split_ifs <;> simp⟩

/-- Invalidity witness for `OilRoutingSpec`: a nondegenerate 2-well, 2-manifold, 1-separator
three-phase routing instance with nonempty, bounded-above exact feasibility (`sSup = 4 / 3`) in
which fixed separator pressure allows the riser epigraph relaxation to overestimate allowable oil
flow (`sSup orig < sSup epigraph`). -/
theorem exists_epigraph_invalid_witness :
    ∃ (S : OilRoutingSpec (Fin 2) (Fin 2) (Fin 1))
      (wellNet : (w : Fin 2) → Ficnn (k := 0) 1 1 (fun _ ↦ 1))
      (riserNet : (m : Fin 2) → Ficnn (k := 0) 4 1 (fun _ ↦ 1)),
      (∀ w, (wellNet w).IsNonnegWeights) ∧ (∀ m, (riserNet m).IsNonnegWeights) ∧
      ({v : ℝ | ∃ y qPipe qRiser pW pM pS, S.IsFeasible
        (fun w u ↦ -(wellNet w).evalScalar Real.relu (fun _ ↦ u))
        (fun m v ↦ (riserNet m).evalScalar Real.relu v)
        y qPipe qRiser pW pM pS ∧ v = S.objective qRiser}).Nonempty ∧
      BddAbove {v : ℝ | ∃ y qPipe qRiser pW pM pS, S.IsFeasible
        (fun w u ↦ -(wellNet w).evalScalar Real.relu (fun _ ↦ u))
        (fun m v ↦ (riserNet m).evalScalar Real.relu v)
        y qPipe qRiser pW pM pS ∧ v = S.objective qRiser} ∧
      BddAbove {v : ℝ | ∃ y qPipe qRiser pW pM pS hW zW hR zR,
        S.IsEpigraphFeasible wellNet riserNet y qPipe qRiser pW pM pS hW zW hR zR ∧
          v = S.objective qRiser} ∧
      sSup {v : ℝ | ∃ y qPipe qRiser pW pM pS, S.IsFeasible
          (fun w u ↦ -(wellNet w).evalScalar Real.relu (fun _ ↦ u))
          (fun m v ↦ (riserNet m).evalScalar Real.relu v)
          y qPipe qRiser pW pM pS ∧ v = S.objective qRiser} <
        sSup {v : ℝ | ∃ y qPipe qRiser pW pM pS hW zW hR zR,
          S.IsEpigraphFeasible wellNet riserNet y qPipe qRiser pW pM pS hW zW hR zR ∧
            v = S.objective qRiser} := by
  let yD : Fin 2 → Fin 2 → ℝ := fun w m ↦ if w = m then 1 else 0
  let qPOrig : Fin 2 → Fin 2 → Fin 3 → ℝ := fun w m _ ↦ if w = m then 2 / 3 else 0
  let qROrig : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 2 / 3
  let pOrig : Fin 2 → ℝ := fun _ ↦ 4 / 3
  let pS0 : Fin 1 → ℝ := fun _ ↦ 2
  have hshO := oilSpecEx_shared (q := 2 / 3) (p := 4 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have horig : oilSpecEx.IsFeasible (fun _ u ↦ -(oilWellNetEx.evalScalar Real.relu (fun _ ↦ u)))
      (fun _ v ↦ oilRiserNetEx.evalScalar Real.relu v) yD qPOrig qROrig pOrig pOrig pS0 := by
    refine (isFeasible_iff ..).mpr ⟨hshO.1, fun m ↦ ?_, hshO.2.1, hshO.2.2.1, hshO.2.2.2.1,
      hshO.2.2.2.2.1, hshO.2.2.2.2.2.1, hshO.2.2.2.2.2.2.1, fun w ↦ ?_, hshO.2.2.2.2.2.2.2.1,
      hshO.2.2.2.2.2.2.2.2.1, hshO.2.2.2.2.2.2.2.2.2.1, hshO.2.2.2.2.2.2.2.2.2.2⟩
    · rw [oilRiserNetEx_evalScalar]; simp only [oilSpecEx, pS0, qROrig, pOrig]
      norm_num [Real.relu_def]
    · rw [oilWellNetEx_evalScalar]; fin_cases w <;>
        simp [wellOut_eq_sum_ite, oilSpecEx, qPOrig, pOrig] <;> norm_num [Real.relu_def]
  let qPEpi : Fin 2 → Fin 2 → Fin 3 → ℝ := fun w m _ ↦ if w = m then 1 else 0
  let qREpi : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
  let pEpi : Fin 2 → ℝ := fun _ ↦ 1
  let wellNetF : Fin 2 → Ficnn (k := 0) 1 1 (fun _ ↦ 1) := fun _ ↦ oilWellNetEx
  let riserNetF : Fin 2 → Ficnn (k := 0) 4 1 (fun _ ↦ 1) := fun _ ↦ oilRiserNetEx
  have hshE := oilSpecEx_shared (q := 1) (p := 1) zero_le_one (by norm_num) le_rfl (by norm_num)
  have hepi : oilSpecEx.IsEpigraphFeasible wellNetF riserNetF yD qPEpi qREpi pEpi pEpi pS0
      (fun w ↦ (wellNetF w).evalHidden Real.relu (fun _ ↦ pEpi w)) (fun _ ↦ -1)
      (fun m ↦ (riserNetF m).evalHidden Real.relu ![qREpi m 0, qREpi m 1, qREpi m 2, pEpi m])
      (fun _ ↦ 2) := by
    refine (isEpigraphFeasible_iff ..).mpr ⟨hshE.1,
      fun m ↦ ⟨(riserNetF m).isEpigraphHidden_evalHidden _, ?_, rfl⟩, hshE.2.1, hshE.2.2.1,
      hshE.2.2.2.1, hshE.2.2.2.2.1, hshE.2.2.2.2.2.1, hshE.2.2.2.2.2.2.1,
      fun w ↦ ⟨(wellNetF w).isEpigraphHidden_evalHidden _, ?_,
        by fin_cases w <;> simp [wellOut_eq_sum_ite, oilSpecEx, qPEpi]⟩, hshE.2.2.2.2.2.2.2.1,
      hshE.2.2.2.2.2.2.2.2.1, hshE.2.2.2.2.2.2.2.2.2.1, hshE.2.2.2.2.2.2.2.2.2.2⟩
    · rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def]
      change oilRiserNetEx.evalScalar Real.relu ![qREpi m 0, qREpi m 1, qREpi m 2, pEpi m] ≤ 2
      rw [oilRiserNetEx_evalScalar]; simp only [qREpi, pEpi]; norm_num [Real.relu_def]
    · rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def]
      change oilWellNetEx.evalScalar Real.relu (fun _ ↦ pEpi w) ≤ -1
      rw [oilWellNetEx_evalScalar]; simp only [pEpi]; norm_num [Real.relu_def]
  let SOrig := {v : ℝ | ∃ y qPipe qRiser pW pM pS,
    oilSpecEx.IsFeasible (fun w u ↦ -(wellNetF w).evalScalar Real.relu (fun _ ↦ u))
      (fun m v ↦ (riserNetF m).evalScalar Real.relu v) y qPipe qRiser pW pM pS ∧
      v = oilSpecEx.objective qRiser}
  let SEpi := {v : ℝ | ∃ y qPipe qRiser pW pM pS hW zW hR zR,
    oilSpecEx.IsEpigraphFeasible wellNetF riserNetF y qPipe qRiser pW pM pS hW zW hR zR ∧
      v = oilSpecEx.objective qRiser}
  have hne_orig : SOrig.Nonempty := ⟨_, yD, qPOrig, qROrig, pOrig, pOrig, pS0, horig, rfl⟩
  have hbdd_orig : BddAbove SOrig :=
    ⟨4 / 3, fun _ ⟨_, _, _, _, _, _, hf, hv⟩ ↦ hv ▸ oilSpecEx_orig_le_four_thirds hf⟩
  have hbdd_epi : BddAbove SEpi := ⟨8, fun _ ⟨_, _, _, _, _, _, _, _, _, _, hf, hv⟩ ↦ by
    rcases (isEpigraphFeasible_iff ..).mp hf with ⟨h1, _, _, _, h5, _, _, _, _, _, _, _, h13⟩
    exact hv ▸ oilSpecEx_flow_le_eight h1 h5 h13⟩
  have hsSup_orig_le : sSup SOrig ≤ 4 / 3 :=
    csSup_le hne_orig fun _ ⟨_, _, _, _, _, _, hf, hv⟩ ↦ hv ▸ oilSpecEx_orig_le_four_thirds hf
  have h2_le_sSup_epi : 2 ≤ sSup SEpi :=
    (show oilSpecEx.objective qREpi = 2 by rw [objective_def, Fin.sum_univ_two]; norm_num [qREpi]) ▸
      le_csSup hbdd_epi ⟨yD, qPEpi, qREpi, pEpi, pEpi, pS0, _, _, _, _, hepi, rfl⟩
  exact ⟨oilSpecEx, wellNetF, riserNetF, fun _ ↦ oilWellNetEx_isNonnegWeights,
    fun _ ↦ oilRiserNetEx_isNonnegWeights, hne_orig, hbdd_orig, hbdd_epi, by linarith⟩

/-- Box-vertex scaling for the `2_m` oil well routing family (`m` 1D well surrogates and `2` 4D
riser surrogates): per-surrogate vertex count is `2 * m + 32`, whereas the joint product-box
vertex count is `2 ^ (m + 8)`. -/
theorem vertex_count_scaling (m : ℕ) :
    let dim : Fin m ⊕ Fin 2 → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 4)
    (∑ s : Fin m ⊕ Fin 2, Fintype.card (Fin (dim s) → Bool)) = 2 * m + 32 ∧
      Fintype.card ((s : Fin m ⊕ Fin 2) → Fin (dim s) → Bool) = 2 ^ (m + 8) := by
  intro dim
  have h1 := card_multiSurrogate_vertices_eq dim
  have h2 := card_multiSurrogate_product_vertices_eq dim
  dsimp only [dim] at h1 h2
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
  refine ⟨?_, by rw [h2, show m * 1 + 2 * 4 = m + 8 by omega]⟩
  dsimp only [dim]; rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
  rw [h1]; omega

end OilWitness

end OilRoutingSpec

/-! ### 3. Case 3: Wine Blending (`WineBlendingSpec`) -/

namespace WineBlendingSpec

section WineDefs

variable {nBlends nSuppliers : ℕ}

/-- Total grape procurement cost across all blends and suppliers. -/
def objective (S : WineBlendingSpec nBlends nSuppliers)
    (b : Fin nBlends → Fin nSuppliers → ℝ) : ℝ :=
  ∑ i : Fin nBlends, ∑ j : Fin nSuppliers, S.unitCost j * b i j

theorem objective_def (S : WineBlendingSpec nBlends nSuppliers)
    (b : Fin nBlends → Fin nSuppliers → ℝ) :
    S.objective b = ∑ i : Fin nBlends, ∑ j : Fin nSuppliers, S.unitCost j * b i j := rfl

/-- Exact feasibility predicate for wine blending with nonnegativity `0 ≤ b` and quality surrogate
`qual : (Fin 11 → ℝ) → ℝ`. -/
def IsFeasible (S : WineBlendingSpec nBlends nSuppliers) (qual : (Fin 11 → ℝ) → ℝ)
    (x : Fin nBlends → Fin 11 → ℝ) (b : Fin nBlends → Fin nSuppliers → ℝ)
    (y : Fin nBlends → ℝ) : Prop :=
  (∀ i j, 0 ≤ b i j) ∧ (∀ i, x i = ∑ j : Fin nSuppliers, b i j • S.supplierFeatures j) ∧
  (∀ j, ∑ i : Fin nBlends, b i j ≤ S.supplyCap j) ∧ (∀ i, ∑ j : Fin nSuppliers, b i j = 1) ∧
  (∀ i, y i = qual (x i)) ∧ ∀ i, S.minQuality ≤ y i

section
variable (S : WineBlendingSpec nBlends nSuppliers) (qual : (Fin 11 → ℝ) → ℝ)
  (x : Fin nBlends → Fin 11 → ℝ) (b : Fin nBlends → Fin nSuppliers → ℝ) (y : Fin nBlends → ℝ)

theorem isFeasible_def : S.IsFeasible qual x b y =
    ((∀ i j, 0 ≤ b i j) ∧ (∀ i, x i = ∑ j : Fin nSuppliers, b i j • S.supplierFeatures j) ∧
    (∀ j, ∑ i : Fin nBlends, b i j ≤ S.supplyCap j) ∧ (∀ i, ∑ j : Fin nSuppliers, b i j = 1) ∧
    (∀ i, y i = qual (x i)) ∧ ∀ i, S.minQuality ≤ y i) := rfl

@[simp, grind =] theorem isFeasible_iff : S.IsFeasible qual x b y ↔
    (∀ i j, 0 ≤ b i j) ∧ (∀ i, x i = ∑ j : Fin nSuppliers, b i j • S.supplierFeatures j) ∧
    (∀ j, ∑ i : Fin nBlends, b i j ≤ S.supplyCap j) ∧ (∀ i, ∑ j : Fin nSuppliers, b i j = 1) ∧
    (∀ i, y i = qual (x i)) ∧ ∀ i, S.minQuality ≤ y i := Iff.rfl

end

/-- LP epigraph embedding feasibility for `WineBlendingSpec` using a shared convex quality ICNN
`net : Ficnn 11 1 width`. -/
def IsEpigraphFeasible {k : ℕ} {width : Fin (k + 1) → ℕ}
    (S : WineBlendingSpec nBlends nSuppliers) (net : Ficnn 11 1 width)
    (x : Fin nBlends → Fin 11 → ℝ) (b : Fin nBlends → Fin nSuppliers → ℝ)
    (hState : Fin nBlends → Ficnn.HiddenState width) (y : Fin nBlends → ℝ) : Prop :=
  (∀ i j, 0 ≤ b i j) ∧ (∀ i, x i = ∑ j : Fin nSuppliers, b i j • S.supplierFeatures j) ∧
  (∀ j, ∑ i : Fin nBlends, b i j ≤ S.supplyCap j) ∧ (∀ i, ∑ j : Fin nSuppliers, b i j = 1) ∧
  (∀ i, net.IsEpigraphHidden (x i) (hState i) ∧ net.epigraphOutput (x i) (hState i) 0 ≤ y i) ∧
  ∀ i, S.minQuality ≤ y i

section
variable {k : ℕ} {width : Fin (k + 1) → ℕ} (S : WineBlendingSpec nBlends nSuppliers)
  (net : Ficnn 11 1 width) (x : Fin nBlends → Fin 11 → ℝ) (b : Fin nBlends → Fin nSuppliers → ℝ)
  (hState : Fin nBlends → Ficnn.HiddenState width) (y : Fin nBlends → ℝ)

theorem isEpigraphFeasible_def : S.IsEpigraphFeasible net x b hState y =
    ((∀ i j, 0 ≤ b i j) ∧ (∀ i, x i = ∑ j : Fin nSuppliers, b i j • S.supplierFeatures j) ∧
    (∀ j, ∑ i : Fin nBlends, b i j ≤ S.supplyCap j) ∧ (∀ i, ∑ j : Fin nSuppliers, b i j = 1) ∧
    (∀ i, net.IsEpigraphHidden (x i) (hState i) ∧ net.epigraphOutput (x i) (hState i) 0 ≤ y i) ∧
    ∀ i, S.minQuality ≤ y i) := rfl

@[simp, grind =] theorem isEpigraphFeasible_iff : S.IsEpigraphFeasible net x b hState y ↔
    (∀ i j, 0 ≤ b i j) ∧ (∀ i, x i = ∑ j : Fin nSuppliers, b i j • S.supplierFeatures j) ∧
    (∀ j, ∑ i : Fin nBlends, b i j ≤ S.supplyCap j) ∧ (∀ i, ∑ j : Fin nSuppliers, b i j = 1) ∧
    (∀ i, net.IsEpigraphHidden (x i) (hState i) ∧ net.epigraphOutput (x i) (hState i) 0 ≤ y i) ∧
    ∀ i, S.minQuality ≤ y i := Iff.rfl

end

/-- Coordinatewise minimum supplier feature vector over `Fin nSuppliers` (`[NeZero nSuppliers]`). -/
def supplierMin [NeZero nSuppliers] (S : WineBlendingSpec nBlends nSuppliers) (r : Fin 11) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ S.supplierFeatures j r)

theorem supplierMin_def [NeZero nSuppliers] (S : WineBlendingSpec nBlends nSuppliers)
    (r : Fin 11) :
    S.supplierMin r = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ S.supplierFeatures j r) := rfl

/-- Coordinatewise maximum supplier feature vector over `Fin nSuppliers` (`[NeZero nSuppliers]`). -/
def supplierMax [NeZero nSuppliers] (S : WineBlendingSpec nBlends nSuppliers) (r : Fin 11) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ S.supplierFeatures j r)

theorem supplierMax_def [NeZero nSuppliers] (S : WineBlendingSpec nBlends nSuppliers)
    (r : Fin 11) :
    S.supplierMax r = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ S.supplierFeatures j r) := rfl

/-- Every convex blend `x i = ∑ j, b i j • S.supplierFeatures j` (`0 ≤ b i j`, `∑ j, b i j = 1`)
belongs to the coordinate box `[S.supplierMin, S.supplierMax]`. -/
theorem blendFeatures_mem_box [NeZero nSuppliers] (S : WineBlendingSpec nBlends nSuppliers)
    {b : Fin nSuppliers → ℝ} (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∑ j, b j = 1) :
    (∑ j : Fin nSuppliers, b j • S.supplierFeatures j) ∈ boxSet S.supplierMin S.supplierMax := by
  rw [mem_boxSet_iff]; intro r; rw [Finset.sum_apply]
  have hmin : S.supplierMin r ≤ ∑ j : Fin nSuppliers, b j * S.supplierFeatures j r := by
    calc S.supplierMin r = (∑ j : Fin nSuppliers, b j) * S.supplierMin r := by rw [hb1, one_mul]
      _ = ∑ j : Fin nSuppliers, b j * S.supplierMin r := Finset.sum_mul ..
      _ ≤ ∑ j : Fin nSuppliers, b j * S.supplierFeatures j r := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun j' ↦ S.supplierFeatures j' r) (Finset.mem_univ j)) (hb0 j)
  have hmax : ∑ j : Fin nSuppliers, b j * S.supplierFeatures j r ≤ S.supplierMax r := by
    calc ∑ j : Fin nSuppliers, b j * S.supplierFeatures j r ≤
          ∑ j : Fin nSuppliers, b j * S.supplierMax r := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j' ↦ S.supplierFeatures j' r) (Finset.mem_univ j)) (hb0 j)
      _ = (∑ j : Fin nSuppliers, b j) * S.supplierMax r := (Finset.sum_mul ..).symm
      _ = S.supplierMax r := by rw [hb1, one_mul]
  simpa only [Pi.smul_apply, smul_eq_mul] using ⟨hmin, hmax⟩

/-- Under `net.IsNonnegWeights`, projecting out hidden states `hState` in `IsEpigraphFeasible` is
equivalent to the linear blending constraints together with
`∀ i, max (net.evalScalar Real.relu (x i)) S.minQuality ≤ y i`. -/
theorem epigraph_drops_quality_iff {k : ℕ} {width : Fin (k + 1) → ℕ}
    (S : WineBlendingSpec nBlends nSuppliers) {net : Ficnn 11 1 width}
    (hW : net.IsNonnegWeights) {x : Fin nBlends → Fin 11 → ℝ}
    {b : Fin nBlends → Fin nSuppliers → ℝ} {y : Fin nBlends → ℝ} :
    (∃ hState, S.IsEpigraphFeasible net x b hState y) ↔
      (∀ i j, 0 ≤ b i j) ∧ (∀ i, x i = ∑ j : Fin nSuppliers, b i j • S.supplierFeatures j) ∧
      (∀ j, ∑ i : Fin nBlends, b i j ≤ S.supplyCap j) ∧ (∀ i, ∑ j : Fin nSuppliers, b i j = 1) ∧
      ∀ i, max (net.evalScalar Real.relu (x i)) S.minQuality ≤ y i := by
  constructor
  · rintro ⟨hState, hfeas⟩
    rcases (isEpigraphFeasible_iff ..).mp hfeas with ⟨hb0, hx, hcap, hsum, hepi, hmin⟩
    exact ⟨hb0, hx, hcap, hsum, fun i ↦
      max_le ((Ficnn.exists_isEpigraphHidden_le_iff hW).mp ⟨hState i, hepi i⟩) (hmin i)⟩
  · rintro ⟨hb0, hx, hcap, hsum, hmax⟩
    have hex : ∀ i : Fin nBlends,
        ∃ h_i, net.IsEpigraphHidden (x i) h_i ∧ net.epigraphOutput (x i) h_i 0 ≤ y i :=
      fun i ↦ (Ficnn.exists_isEpigraphHidden_le_iff hW).mpr (le_of_max_le_left (hmax i))
    choose hState hh using hex
    exact ⟨hState, (isEpigraphFeasible_iff ..).mpr ⟨hb0, hx, hcap, hsum, hh,
      fun i ↦ le_of_max_le_right (hmax i)⟩⟩

/-- Projecting out both hidden states `hState` and quality outputs `y` in `IsEpigraphFeasible`
eliminates `S.minQuality` altogether, leaving only the linear blending and supply constraints. -/
theorem epigraph_proj_eq_linear {k : ℕ} {width : Fin (k + 1) → ℕ}
    (S : WineBlendingSpec nBlends nSuppliers) (net : Ficnn 11 1 width)
    {x : Fin nBlends → Fin 11 → ℝ} {b : Fin nBlends → Fin nSuppliers → ℝ} :
    (∃ hState y, S.IsEpigraphFeasible net x b hState y) ↔
      (∀ i j, 0 ≤ b i j) ∧ (∀ i, x i = ∑ j : Fin nSuppliers, b i j • S.supplierFeatures j) ∧
      (∀ j, ∑ i : Fin nBlends, b i j ≤ S.supplyCap j) ∧ ∀ i, ∑ j : Fin nSuppliers, b i j = 1 := by
  refine ⟨fun ⟨_, _, hf⟩ ↦ ?_, fun ⟨hb0, hx, hcap, hsum⟩ ↦ ?_⟩
  · rcases (isEpigraphFeasible_iff ..).mp hf with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
  · refine ⟨fun i ↦ net.evalHidden Real.relu (x i),
      fun i ↦ max (net.evalScalar Real.relu (x i)) S.minQuality,
      (isEpigraphFeasible_iff ..).mpr ⟨hb0, hx, hcap, hsum, fun i ↦
        ⟨net.isEpigraphHidden_evalHidden (x i), ?_⟩, fun _ ↦ le_max_right _ _⟩⟩
    rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def]; exact le_max_left _ _

end WineDefs

section WineWitness

private noncomputable def wineSpecEx : WineBlendingSpec 2 3 :=
  { supplierFeatures := fun j _ ↦ (j : ℝ) + 1
    supplyCap := fun _ ↦ 2, unitCost := fun j ↦ ![1, 2, 4] j, minQuality := 7 }

private def wineNetEx : Ficnn (k := 0) 11 1 (fun _ ↦ 1) :=
  { firstSkip := Matrix.of fun _ _ ↦ 1, firstBias := fun _ ↦ -15
    interWeight := fun l ↦ Fin.elim0 l, interSkip := fun l ↦ Fin.elim0 l
    interBias := fun l ↦ Fin.elim0 l
    outWeight := Matrix.of fun _ _ ↦ 1, outSkip := 0, outBias := 0 }

private lemma wineNetEx_isNonnegWeights : wineNetEx.IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]; exact ⟨fun l ↦ Fin.elim0 l, fun _ _ ↦ by simp [wineNetEx]⟩

private lemma wineNetEx_evalScalar (x : Fin 11 → ℝ) :
    wineNetEx.evalScalar Real.relu x = Real.relu ((∑ r : Fin 11, x r) - 15) := by
  rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
    Ficnn.evalHidden_zero]
  simp only [wineNetEx, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, Matrix.zero_apply, Fin.sum_univ_one, one_mul, add_zero]
  rw [sub_eq_add_neg, add_comm]; simp

private lemma wineSpecEx_pure (j₀ : Fin 3) :
    (∀ (i : Fin 2) (j : Fin 3), 0 ≤ (fun _ j ↦ if j = j₀ then (1 : ℝ) else 0) i j) ∧
    (∀ i : Fin 2, (fun (_ : Fin 2) (_ : Fin 11) ↦ (j₀ : ℝ) + 1) i =
      ∑ j : Fin 3, (if j = j₀ then (1 : ℝ) else 0) • wineSpecEx.supplierFeatures j) ∧
    (∀ j : Fin 3, ∑ _ : Fin 2, (if j = j₀ then (1 : ℝ) else 0) ≤ wineSpecEx.supplyCap j) ∧
    ∀ _ : Fin 2, ∑ j : Fin 3, (if j = j₀ then (1 : ℝ) else 0) = 1 :=
  ⟨fun _ _ ↦ by dsimp only; split_ifs <;> norm_num,
    fun _ ↦ by
      ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wineSpecEx]
      rw [Fin.sum_univ_three]; fin_cases j₀ <;> simp,
    fun j ↦ by dsimp only [wineSpecEx]; split_ifs <;> norm_num, fun _ ↦ by simp⟩

/-- Invalidity witness for `WineBlendingSpec`: a nondegenerate 2-blend, 3-supplier `ℝ¹¹` instance
with a non-trivial 11D ReLU `Ficnn` where exact feasibility is nonempty (`sInf = 4`), while the
epigraph embedding bypasses `minQuality` via slack in `y_i ≥ f(x_i)` and achieves strictly lower
minimum cost (`sInf = 2 < 4`). -/
theorem exists_epigraph_invalid_witness :
    ∃ (S : WineBlendingSpec 2 3) (net : Ficnn (k := 0) 11 1 (fun _ ↦ 1)),
      net.IsNonnegWeights ∧
      ({p : (Fin 2 → Fin 11 → ℝ) × (Fin 2 → Fin 3 → ℝ) × (Fin 2 → ℝ) |
        S.IsFeasible (net.evalScalar Real.relu) p.1 p.2.1 p.2.2}).Nonempty ∧
      BddBelow ((fun p : (Fin 2 → Fin 11 → ℝ) × (Fin 2 → Fin 3 → ℝ) ×
          (Fin 2 → Ficnn.HiddenState (k := 0) (fun _ ↦ 1)) × (Fin 2 → ℝ) ↦
          S.objective p.2.1) ''
        {p | S.IsEpigraphFeasible net p.1 p.2.1 p.2.2.1 p.2.2.2}) ∧
      sInf ((fun p : (Fin 2 → Fin 11 → ℝ) × (Fin 2 → Fin 3 → ℝ) ×
          (Fin 2 → Ficnn.HiddenState (k := 0) (fun _ ↦ 1)) × (Fin 2 → ℝ) ↦
          S.objective p.2.1) ''
        {p | S.IsEpigraphFeasible net p.1 p.2.1 p.2.2.1 p.2.2.2}) <
      sInf ((fun p : (Fin 2 → Fin 11 → ℝ) × (Fin 2 → Fin 3 → ℝ) × (Fin 2 → ℝ) ↦
          S.objective p.2.1) ''
        {p | S.IsFeasible (net.evalScalar Real.relu) p.1 p.2.1 p.2.2}) := by
  let bCheap : Fin 2 → Fin 3 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
  let xCheap : Fin 2 → Fin 11 → ℝ := fun _ _ ↦ (0 : Fin 3) + 1
  have hp0 := wineSpecEx_pure 0
  have hepi_cheap : wineSpecEx.IsEpigraphFeasible wineNetEx xCheap bCheap
      (fun i ↦ wineNetEx.evalHidden Real.relu (xCheap i)) (fun _ ↦ 7) := by
    refine (isEpigraphFeasible_iff ..).mpr ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2,
      fun i ↦ ⟨wineNetEx.isEpigraphHidden_evalHidden _, ?_⟩, fun _ ↦ le_rfl⟩
    rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def, wineNetEx_evalScalar]
    simp [xCheap]; norm_num [Real.relu_def]
  let bMed : Fin 2 → Fin 3 → ℝ := fun _ j ↦ if j = 1 then 1 else 0
  let xMed : Fin 2 → Fin 11 → ℝ := fun _ _ ↦ (1 : Fin 3) + 1
  have hp1 := wineSpecEx_pure 1
  have horig_med : wineSpecEx.IsFeasible (wineNetEx.evalScalar Real.relu)
      xMed bMed (fun _ ↦ 7) := by
    refine (isFeasible_iff ..).mpr ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2,
      fun _ ↦ ?_, fun _ ↦ le_rfl⟩
    rw [wineNetEx_evalScalar]; simp [xMed]; norm_num [Real.relu_def]
  let SOrig := {p : (Fin 2 → Fin 11 → ℝ) × (Fin 2 → Fin 3 → ℝ) × (Fin 2 → ℝ) |
    wineSpecEx.IsFeasible (wineNetEx.evalScalar Real.relu) p.1 p.2.1 p.2.2}
  let SEpi := {p : (Fin 2 → Fin 11 → ℝ) × (Fin 2 → Fin 3 → ℝ) ×
    (Fin 2 → Ficnn.HiddenState (k := 0) (fun _ ↦ 1)) × (Fin 2 → ℝ) |
    wineSpecEx.IsEpigraphFeasible wineNetEx p.1 p.2.1 p.2.2.1 p.2.2.2}
  have hne_orig : SOrig.Nonempty := ⟨(xMed, bMed, fun _ ↦ 7), horig_med⟩
  have hbdd_epi : BddBelow ((fun p ↦ wineSpecEx.objective p.2.1) '' SEpi) := by
    refine ⟨2, ?_⟩; rintro _ ⟨⟨x, b, hS, y⟩, hf, rfl⟩
    rcases (isEpigraphFeasible_iff ..).mp hf with ⟨hb0, _, _, hsum, _⟩
    dsimp only; rw [objective_def, Fin.sum_univ_two]
    have hb_blend : ∀ i : Fin 2, 1 ≤ ∑ j : Fin 3, wineSpecEx.unitCost j * b i j := fun i ↦ by
      have h0 := hb0 i; have h1 := hsum i
      simp only [wineSpecEx, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val] at h1 ⊢; linarith [h0 0, h0 1, h0 2]
    linarith [hb_blend 0, hb_blend 1]
  have hsInf_epi_le : sInf ((fun p ↦ wineSpecEx.objective p.2.1) '' SEpi) ≤ 2 :=
    (show wineSpecEx.objective bCheap = 2 by
      rw [objective_def, Fin.sum_univ_two]; simp [wineSpecEx, bCheap]; norm_num) ▸
      csInf_le hbdd_epi ⟨(xCheap, bCheap, _, _), hepi_cheap, rfl⟩
  have hfour_le_sInf_orig : 4 ≤ sInf ((fun p ↦ wineSpecEx.objective p.2.1) '' SOrig) := by
    refine le_csInf (hne_orig.image _) ?_; rintro _ ⟨⟨x, b, y⟩, hf, rfl⟩
    rcases (isFeasible_iff ..).mp hf with ⟨hb0, hx, _, hsum, hy, hmin⟩
    have hcost_i : ∀ i : Fin 2, 2 ≤ ∑ j : Fin 3, wineSpecEx.unitCost j * b i j := fun i ↦ by
      have h0 := hb0 i; have hxi := hx i; have hs := hsum i; have hyi := hy i
      have hmi := hmin i; rw [wineNetEx_evalScalar] at hyi
      have hsum_r : ∑ r : Fin 11, x i r = 11 * b i 0 + 22 * b i 1 + 33 * b i 2 := by
        have hxr : ∀ r : Fin 11, x i r = b i 0 + 2 * b i 1 + 3 * b i 2 := fun r ↦ by
          have h := congrFun hxi r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wineSpecEx,
            Fin.sum_univ_three, Fin.isValue] at h; norm_num at h; linarith
        simp_rw [hxr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hq_ge : 7 ≤ Real.relu (11 * b i 0 + 22 * b i 1 + 33 * b i 2 - 15) := by
        dsimp only [wineSpecEx] at hmi; simpa only [← hsum_r, ← hyi] using hmi
      have harg_ge : 7 ≤ 11 * b i 0 + 22 * b i 1 + 33 * b i 2 - 15 := by
        by_contra hlt; push Not at hlt
        rcases le_total 0 (11 * b i 0 + 22 * b i 1 + 33 * b i 2 - 15) with ha | ha
        · rw [Real.relu_of_nonneg ha] at hq_ge; linarith
        · rw [Real.relu_of_nonpos ha] at hq_ge; norm_num at hq_ge
      simp only [wineSpecEx, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val] at hs ⊢; linarith [h0 0, h0 1, h0 2]
    dsimp only; rw [objective_def, Fin.sum_univ_two]; linarith [hcost_i 0, hcost_i 1]
  exact ⟨wineSpecEx, wineNetEx, wineNetEx_isNonnegWeights, hne_orig, hbdd_epi, by linarith⟩

/-- Box-vertex scaling for wine blending (`nBlends` 11-dimensional quality surrogates):
per-surrogate vertex count is `nBlends * 2 ^ 11 = nBlends * 2048` while the joint product-box
vertex count is `2 ^ (11 * nBlends)`, yielding `5 * 2048 = 10240 < 2 ^ 55` at `nBlends = 5`. -/
theorem vertex_count_scaling (nBlends : ℕ) :
    let dim : Fin nBlends → ℕ := fun _ ↦ 11
    (∑ i : Fin nBlends, Fintype.card (Fin (dim i) → Bool)) = nBlends * 2 ^ 11 ∧
      nBlends * 2 ^ 11 = nBlends * 2048 ∧
      Fintype.card ((i : Fin nBlends) → Fin (dim i) → Bool) = 2 ^ (11 * nBlends) ∧
      (5 * 2 ^ 11 = 10240 ∧ (10240 : ℕ) < 2 ^ (11 * 5)) := by
  intro dim
  have h1 := card_multiSurrogate_vertices_eq dim
  have h2 := card_multiSurrogate_product_vertices_eq dim
  dsimp only [dim] at h1 h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
  refine ⟨h1, by ring, by rw [h2, mul_comm], ?_⟩; norm_num

end WineWitness

end WineBlendingSpec

end Optimization
