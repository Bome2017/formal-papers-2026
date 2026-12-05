module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavjeet Singh, Vinay Kumar, S. K. Katiyar,
   "Recurrent Histopolating Fractal Functions", arXiv:2609.32557,
   https://arxiv.org/abs/2609.32557v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.Compacts
public import Papers.arxiv_2609_32557.Defs

import Mathlib.Topology.LocallyFinite

/-!
# Continuous Recurrent Fractal Interpolation Functions and RIFS Attractors

Formalizes Section 2 of `arXiv:2609.32557v1` (`RFH_Arxive.tex`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous Read–Bajraktarević Operator**: Given a recurrent partition `P`, data `y`, and
   continuous maps `F_i : J_i × ℝ → ℝ` satisfying `JoinUpCondition` and vertical contractivity
   `s_i < 1`, `continuousRB` on `InterpSubspace P y` is a contraction with factor
   `maxScale s P.pos < 1`. Its unique fixed point `rfif` interpolates `{(x_k, y_k)}` and
   satisfies `f(L_i(x)) = F_i(x, f(x))` on `J_i`.
2. **Recurrent IFS Attractor on Canonical Weighted Skew-Products**: On
   `Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ` (`θ > 0`), `IsWeightedContractive P θ F r`
   implies joint continuity of each `F_i` (`IsWeightedContractive.continuous_F`), contractivity
   of `continuousRIFSOp` in the supremum Hausdorff metric (`continuousRIFSOp_contractingWith`),
   and equality between the union of `continuousRIFSAttractor` and the graph of `rfif`
   (`continuousRIFSAttractor_graph_eq`).
3. **Affine and Height-Base Specializations**: Closed-form affine coefficients
   `(affineRFIFCoeff0, affineRFIFCoeff1)`, weighted contractivity for `F_i(x, y) = α_i y + q_i(x)`,
   and recurrent join-up verification for height-base functions `q_i(x) = h(L_i(x)) - α_i b_i(x)`.

## Main declarations

- `Papers.arxiv_2609_32557.JoinUpCondition`, `continuousRB`, `continuousRB_contractingWith`,
  `rfif`, `rfif_spec`, `rfif_unique`.
- `Papers.arxiv_2609_32557.IsWeightedContractive`, `IsWeightedContractive.continuous_F`,
  `continuousRIFSBranchMap`, `continuousRIFSOp`, `continuousRIFSOp_contractingWith`,
  `continuousRIFSAttractor`, `continuousRIFSAttractor_spec`, `continuousRIFSAttractor_unique`,
  `continuousRIFSAttractor_graph_eq`.
- `Papers.arxiv_2609_32557.affineVerticalMap_joinUp_iff`,
  `affineVerticalMap_isWeightedContractive`, `affineRFIFCoeff0`, `affineRFIFCoeff1`,
  `affineRFIFMap_joinUp_iff`, `heightBaseMap_joinUp`.

## Source correspondence

Corresponds to `arXiv:2609.32557v1` (version tag `v1` inferred from `SOURCE_LICENSE.txt`
publication date `2026-09-26`; `arxiv_metadata.json` absent;
`RFH_Arxive.tex`), Section 2: `\label{thm:rfif}`
and accompanying RFIF definition (lines 202–230), `\label{subsec:rfif-rb}` and `\label{thm:rfif-rb}`
(lines 232–283), and affine/height-base formulas (lines 285–354).

## Formalization Notes

None.
-/

public section

open scoped NNReal BoundedContinuousFunction

namespace Papers.arxiv_2609_32557

/-! ### Auxiliary Endpoint and Scale Lemmas -/

namespace RecurrentPartition

variable {N : ℕ} (P : RecurrentPartition N)

/-- Left endpoint `x_{i-1}` belongs to the `i`-th closed subinterval `I_i`. -/
lemma knot_mem_subInterval_left (i : Fin N) : P.knot i.castSucc ∈ P.subInterval i :=
  P.subInterval_def i ▸ Set.left_mem_Icc.mpr (P.strictMono_knot.monotone (Fin.castSucc_le_succ i))

/-- Right endpoint `x_i` belongs to the `i`-th closed subinterval `I_i`. -/
lemma knot_mem_subInterval_right (i : Fin N) : P.knot i.succ ∈ P.subInterval i :=
  P.subInterval_def i ▸ Set.right_mem_Icc.mpr (P.strictMono_knot.monotone (Fin.castSucc_le_succ i))

/-- Left endpoint `x_{j(i)}` belongs to the `i`-th recurrent domain `J_i`. -/
lemma knot_mem_recurrentDomain_left (i : Fin N) :
    P.knot (P.domLeft i) ∈ P.recurrentDomain i :=
  P.recurrentDomain_def i ▸ Set.left_mem_Icc.mpr (P.strictMono_knot.monotone (P.dom_lt i).le)

/-- Right endpoint `x_{l(i)}` belongs to the `i`-th recurrent domain `J_i`. -/
lemma knot_mem_recurrentDomain_right (i : Fin N) :
    P.knot (P.domRight i) ∈ P.recurrentDomain i :=
  P.recurrentDomain_def i ▸ Set.right_mem_Icc.mpr (P.strictMono_knot.monotone (P.dom_lt i).le)

/-- Every recurrent domain `J_i` contains at least one partition subinterval `I_m`. -/
lemma recurrentIndices_nonempty (i : Fin N) : (P.recurrentIndices i).Nonempty := by
  have hlt : (P.domLeft i).val < N :=
    Nat.lt_of_lt_of_le (Fin.lt_def.mp (P.dom_lt i)) (Nat.le_of_lt_succ (P.domRight i).isLt)
  refine ⟨⟨(P.domLeft i).val, hlt⟩, ?_⟩
  rw [P.mem_recurrentIndices_iff, P.subInterval_subset_recurrentDomain_iff]
  exact ⟨le_rfl, Nat.succ_le_of_lt (Fin.lt_def.mp (P.dom_lt i))⟩

/-- The closed subintervals `I_i` cover the base interval `I = [x_0, x_N]`. -/
lemma iUnion_subInterval : (⋃ i : Fin N, P.subInterval i) = P.baseInterval := by
  apply Set.Subset.antisymm (Set.iUnion_subset P.subInterval_subset_baseInterval)
  rw [← P.iUnion_halfOpenSubInterval]
  exact Set.iUnion_mono P.halfOpenSubInterval_subset_subInterval

end RecurrentPartition

/-- Maximum contractivity factor `max_{1 ≤ i ≤ N} s_i` across subintervals. -/
@[expose] noncomputable def maxScale {N : ℕ} (s : Fin N → ℝ≥0) (hN : 0 < N) : ℝ≥0 :=
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  Finset.univ.sup' Finset.univ_nonempty s

lemma le_maxScale {N : ℕ} (s : Fin N → ℝ≥0) (hN : 0 < N) (i : Fin N) :
    s i ≤ maxScale s hN := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.le_sup' s (Finset.mem_univ i)

lemma maxScale_lt_one {N : ℕ} (s : Fin N → ℝ≥0) (hN : 0 < N) (hs : ∀ i : Fin N, s i < 1) :
    maxScale s hN < 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hs i

/-! ### Continuous Read–Bajraktarević Operator -/

section ContinuousRB

variable {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ)

/-- Recurrent join-up conditions `F_i(x_{j(i)}, y_{j(i)}) = y_{i-1}` and
`F_i(x_{l(i)}, y_{l(i)}) = y_i` ensuring continuity of the Read–Bajraktarević operator across
interior knots. -/
@[expose] def JoinUpCondition (F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ) : Prop :=
  ∀ i : Fin N,
    F i ⟨P.knot (P.domLeft i), P.knot_mem_recurrentDomain_left i⟩ (y (P.domLeft i)) =
      y i.castSucc ∧
    F i ⟨P.knot (P.domRight i), P.knot_mem_recurrentDomain_right i⟩ (y (P.domRight i)) =
      y i.succ

@[simp]
lemma joinUpCondition_iff (F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ) :
    JoinUpCondition P y F ↔
      ∀ i : Fin N,
        F i ⟨P.knot (P.domLeft i), P.knot_mem_recurrentDomain_left i⟩ (y (P.domLeft i)) =
          y i.castSucc ∧
        F i ⟨P.knot (P.domRight i), P.knot_mem_recurrentDomain_right i⟩ (y (P.domRight i)) =
          y i.succ :=
  Iff.rfl

/-- Pointwise formula `(Tg)(x) = F_i(L_i^{-1}(x), g(L_i^{-1}(x)))` using the unique half-open
branch `I_i^-` containing `x`. -/
@[expose] noncomputable def continuousRBFun (F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ)
    (g : P.baseInterval →ᵇ ℝ) (x : P.baseInterval) : ℝ :=
  let i := P.branchIndex x.2
  let t : P.recurrentDomain i :=
    ⟨P.domainMapInv i x.1, P.mapsTo_domainMapInv i
      (P.halfOpenSubInterval_subset_subInterval i (P.mem_halfOpenSubInterval_branchIndex x.2))⟩
  F i t (g ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩)

private lemma continuousRBFun_eq_of_branchIndex_eq
    {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ} (g : P.baseInterval →ᵇ ℝ)
    {x : P.baseInterval} {j : Fin N} (hxj : x.1 ∈ P.subInterval j)
    (hbr : P.branchIndex x.2 = j) :
    continuousRBFun P F g x =
      F j ⟨P.domainMapInv j x.1, P.mapsTo_domainMapInv j hxj⟩
        (g ⟨P.domainMapInv j x.1,
          P.recurrentDomain_subset_baseInterval j (P.mapsTo_domainMapInv j hxj)⟩) := by
  dsimp only [continuousRBFun]
  subst hbr
  rfl

private lemma eval_branch_left {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hJoin : JoinUpCondition P y F) {g : P.baseInterval →ᵇ ℝ} (hg : g ∈ InterpSubspace P y)
    (j : Fin N) {x : ℝ} (hx : x = P.knot j.castSucc) (hxj : x ∈ P.subInterval j) :
    F j ⟨P.domainMapInv j x, P.mapsTo_domainMapInv j hxj⟩
      (g ⟨P.domainMapInv j x,
        P.recurrentDomain_subset_baseInterval j (P.mapsTo_domainMapInv j hxj)⟩) =
      y j.castSucc := by
  subst hx
  have hv := P.domainMapInv_left j
  rw [show (⟨P.domainMapInv j _, P.mapsTo_domainMapInv j hxj⟩ : P.recurrentDomain j) =
      ⟨P.knot (P.domLeft j), P.knot_mem_recurrentDomain_left j⟩ from Subtype.ext hv,
    show (⟨P.domainMapInv j _, _⟩ : P.baseInterval) =
      ⟨P.knot (P.domLeft j), P.knot_mem_baseInterval _⟩ from Subtype.ext hv,
    (mem_interpSubspace_iff P y g).mp hg (P.domLeft j), (hJoin j).1]

private lemma eval_branch_right {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hJoin : JoinUpCondition P y F) {g : P.baseInterval →ᵇ ℝ} (hg : g ∈ InterpSubspace P y)
    (j : Fin N) {x : ℝ} (hx : x = P.knot j.succ) (hxj : x ∈ P.subInterval j) :
    F j ⟨P.domainMapInv j x, P.mapsTo_domainMapInv j hxj⟩
      (g ⟨P.domainMapInv j x,
        P.recurrentDomain_subset_baseInterval j (P.mapsTo_domainMapInv j hxj)⟩) =
      y j.succ := by
  subst hx
  have hv := P.domainMapInv_right j
  rw [show (⟨P.domainMapInv j _, P.mapsTo_domainMapInv j hxj⟩ : P.recurrentDomain j) =
      ⟨P.knot (P.domRight j), P.knot_mem_recurrentDomain_right j⟩ from Subtype.ext hv,
    show (⟨P.domainMapInv j _, _⟩ : P.baseInterval) =
      ⟨P.knot (P.domRight j), P.knot_mem_baseInterval _⟩ from Subtype.ext hv,
    (mem_interpSubspace_iff P y g).mp hg (P.domRight j), (hJoin j).2]

/-- For any `g ∈ C_Δ(I)` and any closed subinterval `I_i`, `(Tg)(x)` agrees with the `i`-th
branch formula `F_i(L_i^{-1}(x), g(L_i^{-1}(x)))` everywhere on `I_i`, including at the right
endpoint `x_i` shared with `I_{i+1}`. -/
theorem continuousRBFun_eq_of_mem_subInterval {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hJoin : JoinUpCondition P y F) {g : P.baseInterval →ᵇ ℝ} (hg : g ∈ InterpSubspace P y)
    {i : Fin N} {x : P.baseInterval} (hx : x.1 ∈ P.subInterval i) :
    continuousRBFun P F g x =
      F i ⟨P.domainMapInv i x.1, P.mapsTo_domainMapInv i hx⟩
        (g ⟨P.domainMapInv i x.1,
          P.recurrentDomain_subset_baseInterval i (P.mapsTo_domainMapInv i hx)⟩) := by
  by_cases hhalf : x.1 ∈ P.halfOpenSubInterval i
  · exact continuousRBFun_eq_of_branchIndex_eq P g hx (P.branchIndex_eq_of_mem x.2 hhalf)
  · have hi_lt : i.val + 1 < N := by
      by_contra hnot
      rw [P.halfOpenSubInterval_def, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
        ← P.subInterval_def] at hhalf
      exact hhalf hx
    have hxeq : x.1 = P.knot i.succ := by
      rw [P.subInterval_def, Set.mem_Icc] at hx
      rw [P.halfOpenSubInterval_def, ite_eq_left_iff.mpr fun h ↦ (h hi_lt).elim,
        Set.mem_Ico] at hhalf
      exact le_antisymm hx.2 (not_lt.mp fun hlt ↦ hhalf ⟨hx.1, hlt⟩)
    let i' : Fin N := ⟨i.val + 1, hi_lt⟩
    have hi'_cast : i'.castSucc = i.succ := rfl
    have hmem' : x.1 ∈ P.halfOpenSubInterval i' := by
      rw [hxeq, ← hi'_cast]
      exact P.left_knot_mem_halfOpenSubInterval i'
    have hsub' : x.1 ∈ P.subInterval i' := P.halfOpenSubInterval_subset_subInterval i' hmem'
    rw [continuousRBFun_eq_of_branchIndex_eq P g hsub' (P.branchIndex_eq_of_mem x.2 hmem'),
      eval_branch_left P y hJoin hg i' hxeq hsub', hi'_cast,
      eval_branch_right P y hJoin hg i hxeq hx]

/-- `continuousRBFun P F g` is continuous on `I` whenever each `F_i` is jointly continuous on
`J_i × ℝ`, the recurrent join-up conditions hold, and `g ∈ C_Δ(I)`. -/
theorem continuous_continuousRBFun {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hF_cont : ∀ i : Fin N, Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2)
    (hJoin : JoinUpCondition P y F) {g : P.baseInterval →ᵇ ℝ} (hg : g ∈ InterpSubspace P y) :
    Continuous (continuousRBFun P F g) := by
  let S : Fin N → Set P.baseInterval := fun i ↦ {x : P.baseInterval | x.1 ∈ P.subInterval i}
  have huniv : (⋃ i : Fin N, S i) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, S] using
      Set.mem_iUnion.mp (P.iUnion_subInterval.symm ▸ x.2)
  have hlf : LocallyFinite S := fun _ ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  refine hlf.continuous huniv (fun i ↦ isClosed_Icc.preimage continuous_subtype_val) fun i ↦ ?_
  let φ : S i → P.recurrentDomain i := fun x ↦
    ⟨P.domainMapInv i x.1.1, P.mapsTo_domainMapInv i x.2⟩
  have hφ : Continuous φ := ((P.continuous_domainMapInv i).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hpiece : Continuous fun x : S i ↦
      F i (φ x) (g ⟨(φ x).1, P.recurrentDomain_subset_baseInterval i (φ x).2⟩) :=
    (hF_cont i).comp (hφ.prodMk (g.continuous.comp ((continuous_subtype_val.comp hφ).subtype_mk _)))
  rw [continuousOn_iff_continuous_domRestrict]
  exact hpiece.congr fun x ↦ (continuousRBFun_eq_of_mem_subInterval P y hJoin hg x.2).symm

/-- `continuousRBFun P F g` interpolates the prescribed data `{(x_k, y_k)}`. -/
theorem continuousRBFun_knot {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hJoin : JoinUpCondition P y F) {g : P.baseInterval →ᵇ ℝ} (hg : g ∈ InterpSubspace P y)
    (k : Fin (N + 1)) :
    continuousRBFun P F g ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k := by
  by_cases hk : k.val < N
  · let i : Fin N := ⟨k.val, hk⟩
    have hicast : i.castSucc = k := Fin.ext rfl
    have hmem : P.knot k ∈ P.subInterval i := hicast ▸ P.knot_mem_subInterval_left i
    rw [continuousRBFun_eq_of_mem_subInterval P y hJoin hg hmem,
      eval_branch_left P y hJoin hg i (congrArg P.knot hicast.symm) hmem, hicast]
  · have hpos := P.pos
    let iLast : Fin N := ⟨N - 1, by omega⟩
    have hisucc : iLast.succ = k := Fin.ext (by
      have := Nat.le_of_lt_succ k.isLt; change N - 1 + 1 = k.val; omega)
    have hmem : P.knot k ∈ P.subInterval iLast := hisucc ▸ P.knot_mem_subInterval_right iLast
    rw [continuousRBFun_eq_of_mem_subInterval P y hJoin hg hmem,
      eval_branch_right P y hJoin hg iLast (congrArg P.knot hisucc.symm) hmem, hisucc]

/-- The Read–Bajraktarević operator `T : C_Δ(I) → C_Δ(I)` on the closed affine interpolation
subspace. -/
@[expose] noncomputable def continuousRB {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hF_cont : ∀ i : Fin N, Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2)
    (hJoin : JoinUpCondition P y F) (g : InterpSubspace P y) : InterpSubspace P y :=
  ⟨BoundedContinuousFunction.mkOfCompact
      ⟨continuousRBFun P F g.1, continuous_continuousRBFun P y hF_cont hJoin g.2⟩,
    fun k ↦ continuousRBFun_knot P y hJoin g.2 k⟩

@[simp]
lemma continuousRB_apply {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hF_cont : ∀ i : Fin N, Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2)
    (hJoin : JoinUpCondition P y F) (g : InterpSubspace P y) (x : P.baseInterval) :
    (continuousRB P y hF_cont hJoin g).1 x = continuousRBFun P F g.1 x :=
  rfl

/-- Self-referential evaluation `(Tg)(L_i(t)) = F_i(t, g(t))` on `J_i`. -/
theorem continuousRB_domainMap {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hF_cont : ∀ i : Fin N, Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2)
    (hJoin : JoinUpCondition P y F) (g : InterpSubspace P y) (i : Fin N)
    (t : P.recurrentDomain i) :
    (continuousRB P y hF_cont hJoin g).1
      ⟨P.domainMap i t.1, P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩ =
    F i t (g.1 ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩) := by
  rw [continuousRB_apply,
    continuousRBFun_eq_of_mem_subInterval P y hJoin g.2 (P.mapsTo_domainMap i t.2),
    show (⟨P.domainMapInv i (P.domainMap i t.1), _⟩ : P.recurrentDomain i) = t from
      Subtype.ext (P.domainMapInv_domainMap i t.1),
    show (⟨P.domainMapInv i (P.domainMap i t.1), _⟩ : P.baseInterval) =
      ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩ from
      Subtype.ext (P.domainMapInv_domainMap i t.1)]

/-- The Read–Bajraktarević operator `T : C_Δ(I) → C_Δ(I)` is a contraction in the supremum
metric with contractivity factor `max_{1 ≤ i ≤ N} s_i < 1`. -/
theorem continuousRB_contractingWith {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hF_cont : ∀ i : Fin N, Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2)
    (hJoin : JoinUpCondition P y F) {s : Fin N → ℝ≥0} (hs : ∀ i : Fin N, s i < 1)
    (hLip : ∀ (i : Fin N) (t : P.recurrentDomain i) (y₁ y₂ : ℝ),
      |F i t y₁ - F i t y₂| ≤ s i * |y₁ - y₂|) :
    ContractingWith (maxScale s P.pos) (continuousRB P y hF_cont hJoin) := by
  refine ⟨maxScale_lt_one s P.pos hs, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  change dist (continuousRB P y hF_cont hJoin g₁).1 (continuousRB P y hF_cont hJoin g₂).1 ≤
    (maxScale s P.pos : ℝ) * dist g₁.1 g₂.1
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (maxScale s P.pos).coe_nonneg dist_nonneg)]
  intro x
  rw [Real.dist_eq, continuousRB_apply, continuousRB_apply]
  dsimp only [continuousRBFun]
  set i := P.branchIndex x.2
  set t : P.recurrentDomain i :=
    ⟨P.domainMapInv i x.1, P.mapsTo_domainMapInv i
      (P.halfOpenSubInterval_subset_subInterval i (P.mem_halfOpenSubInterval_branchIndex x.2))⟩
  let u : P.baseInterval := ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩
  refine (hLip i t (g₁.1 u) (g₂.1 u)).trans ?_
  rw [← Real.dist_eq]
  exact mul_le_mul (le_maxScale s P.pos i) (BoundedContinuousFunction.dist_coe_le_dist u)
    dist_nonneg (maxScale s P.pos).coe_nonneg

instance instNonemptyInterpSubspace : Nonempty (InterpSubspace P y) :=
  (nonempty_interpSubspace P y).to_subtype

/-- The continuous recurrent fractal interpolation function `f ∈ C_Δ(I)` obtained as the unique
fixed point of the Read–Bajraktarević operator `continuousRB`. -/
@[expose] noncomputable def rfif {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hF_cont : ∀ i : Fin N, Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2)
    (hJoin : JoinUpCondition P y F) {s : Fin N → ℝ≥0} (hs : ∀ i : Fin N, s i < 1)
    (hLip : ∀ (i : Fin N) (t : P.recurrentDomain i) (y₁ y₂ : ℝ),
      |F i t y₁ - F i t y₂| ≤ s i * |y₁ - y₂|) : P.baseInterval →ᵇ ℝ :=
  ((continuousRB_contractingWith P y hF_cont hJoin hs hLip).fixedPoint
    (continuousRB P y hF_cont hJoin)).1

/-- `rfif` interpolates the prescribed data `{(x_k, y_k)}` and satisfies the self-referential
functional equation `f(L_i(x)) = F_i(x, f(x))` for every `x ∈ J_i` and `i = 1, …, N`. -/
theorem rfif_spec {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hF_cont : ∀ i : Fin N, Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2)
    (hJoin : JoinUpCondition P y F) {s : Fin N → ℝ≥0} (hs : ∀ i : Fin N, s i < 1)
    (hLip : ∀ (i : Fin N) (t : P.recurrentDomain i) (y₁ y₂ : ℝ),
      |F i t y₁ - F i t y₂| ≤ s i * |y₁ - y₂|) :
    (∀ k : Fin (N + 1),
      rfif P y hF_cont hJoin hs hLip ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k) ∧
    (∀ (i : Fin N) (t : P.recurrentDomain i),
      rfif P y hF_cont hJoin hs hLip
        ⟨P.domainMap i t.1, P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩ =
      F i t (rfif P y hF_cont hJoin hs hLip ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩)) :=
  let hc := continuousRB_contractingWith P y hF_cont hJoin hs hLip
  let fSub := hc.fixedPoint (continuousRB P y hF_cont hJoin)
  ⟨fSub.2, fun i t ↦ by
    have h1 := continuousRB_domainMap P y hF_cont hJoin fSub i t
    rwa [hc.fixedPoint_isFixedPt] at h1⟩

/-- Uniqueness of the continuous recurrent fractal interpolation function in `C_Δ(I)`. -/
theorem rfif_unique {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hF_cont : ∀ i : Fin N, Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2)
    (hJoin : JoinUpCondition P y F) {s : Fin N → ℝ≥0} (hs : ∀ i : Fin N, s i < 1)
    (hLip : ∀ (i : Fin N) (t : P.recurrentDomain i) (y₁ y₂ : ℝ),
      |F i t y₁ - F i t y₂| ≤ s i * |y₁ - y₂|)
    {g : P.baseInterval →ᵇ ℝ} (hg : g ∈ InterpSubspace P y)
    (hself : ∀ (i : Fin N) (t : P.recurrentDomain i),
      g ⟨P.domainMap i t.1, P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩ =
      F i t (g ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩)) :
    g = rfif P y hF_cont hJoin hs hLip := by
  let hc := continuousRB_contractingWith P y hF_cont hJoin hs hLip
  refine congrArg Subtype.val (hc.fixedPoint_unique (x := ⟨g, hg⟩) ?_)
  ext x
  rw [continuousRB_apply]
  set i := P.branchIndex x.2
  have hx_sub : x.1 ∈ P.subInterval i :=
    P.halfOpenSubInterval_subset_subInterval i (P.mem_halfOpenSubInterval_branchIndex x.2)
  let t : P.recurrentDomain i := ⟨P.domainMapInv i x.1, P.mapsTo_domainMapInv i hx_sub⟩
  have hL : (⟨P.domainMap i t.1,
      P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩ : P.baseInterval) = x :=
    Subtype.ext (P.domainMap_domainMapInv i x.1)
  exact (hself i t).symm.trans (congrArg g hL)

end ContinuousRB

/-! ### Recurrent IFS Attractor on Canonical Weighted Skew-Products -/

section RIFSAttractor

private lemma exists_map_dist_le_hausdorffDist {α β : Type*} [MetricSpace α] [MetricSpace β]
    {f : α → β} {c : ℝ≥0} (hlip : ∀ x y : α, dist (f x) (f y) ≤ c * dist x y)
    (S T : TopologicalSpace.NonemptyCompacts α) {y : β} (hy : y ∈ f '' (S : Set α)) :
    ∃ z ∈ f '' (T : Set α), dist y z ≤ c * Metric.hausdorffDist (S : Set α) (T : Set α) := by
  rcases hy with ⟨x, hx, rfl⟩
  obtain ⟨x', hx', hdist⟩ := T.isCompact.exists_infDist_eq_dist T.nonempty x
  refine ⟨f x', ⟨x', hx', rfl⟩, (hlip x x').trans ?_⟩
  refine mul_le_mul_of_nonneg_left (hdist ▸ Metric.infDist_le_hausdorffDist_of_mem hx ?_)
    c.coe_nonneg
  exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded S.nonempty T.nonempty
    S.isCompact.isBounded T.isCompact.isBounded

private lemma dist_nonemptyCompacts_map_le {α β : Type*} [MetricSpace α] [MetricSpace β]
    {f : α → β} (hf : Continuous f) {c : ℝ≥0}
    (hlip : ∀ x y : α, dist (f x) (f y) ≤ c * dist x y)
    (S T : TopologicalSpace.NonemptyCompacts α) :
    dist (S.map f hf) (T.map f hf) ≤ c * dist S T := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, TopologicalSpace.NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist
    (mul_nonneg c.coe_nonneg Metric.hausdorffDist_nonneg)
    (fun _ hy ↦ exists_map_dist_le_hausdorffDist hlip S T hy) fun _ hz ↦ ?_
  rw [Metric.hausdorffDist_comm]
  exact exists_map_dist_le_hausdorffDist hlip T S hz

private lemma dist_nonemptyCompacts_sup'_le {ι β : Type*} [MetricSpace β]
    (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → TopologicalSpace.NonemptyCompacts β) :
    dist (s.sup' hs f) (s.sup' hs g) ≤ s.sup' hs fun m ↦ dist (f m) (g m) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, Finset.sup'_cons hs, Finset.sup'_cons hs]
    have hsup := TopologicalSpace.NonemptyCompacts.lipschitz_sup.dist_le_mul
      (f a, s.sup' hs f) (g a, s.sup' hs g)
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq] at hsup
    exact hsup.trans (max_le_max_left _ ih)

private lemma coe_nonemptyCompacts_sup' {ι β : Type*} [TopologicalSpace β]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → TopologicalSpace.NonemptyCompacts β) :
    ((s.sup' hs f : TopologicalSpace.NonemptyCompacts β) : Set β) = ⋃ m ∈ s, (f m : Set β) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, TopologicalSpace.NonemptyCompacts.coe_sup, ih]
    ext x; simp

/-- Contractivity of the recurrent IFS maps `W_i(x, y) = (L_i(x), F_i(x, y))` on `J_i × ℝ`
with respect to the `θ`-weighted metric `d_θ((x, y), (x', y')) = |x - x'| + θ * |y - y'|`. -/
@[expose] def IsWeightedContractive {N : ℕ} (P : RecurrentPartition N) (θ : ℝ)
    (F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ) (r : Fin N → ℝ≥0) : Prop :=
  (∀ i : Fin N, r i < 1) ∧
  ∀ (i : Fin N) (t₁ t₂ : P.recurrentDomain i) (y₁ y₂ : ℝ),
    |P.domainMap i t₁.1 - P.domainMap i t₂.1| + θ * |F i t₁ y₁ - F i t₂ y₂| ≤
      (r i : ℝ) * (|t₁.1 - t₂.1| + θ * |y₁ - y₂|)

@[simp]
lemma isWeightedContractive_iff {N : ℕ} (P : RecurrentPartition N) (θ : ℝ)
    (F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ) (r : Fin N → ℝ≥0) :
    IsWeightedContractive P θ F r ↔
      (∀ i : Fin N, r i < 1) ∧
      ∀ (i : Fin N) (t₁ t₂ : P.recurrentDomain i) (y₁ y₂ : ℝ),
        |P.domainMap i t₁.1 - P.domainMap i t₂.1| + θ * |F i t₁ y₁ - F i t₂ y₂| ≤
          (r i : ℝ) * (|t₁.1 - t₂.1| + θ * |y₁ - y₂|) :=
  Iff.rfl

/-- Weighted contractivity of `W_i` implies vertical Lipschitz contractivity of `F_i` with the
same factor `r_i < 1` whenever `0 < θ`. -/
theorem IsWeightedContractive.vertical_lip {N : ℕ} {P : RecurrentPartition N} {θ : ℝ}
    {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ} {r : Fin N → ℝ≥0}
    (hW : IsWeightedContractive P θ F r) [Fact (0 < θ)]
    (i : Fin N) (t : P.recurrentDomain i) (y₁ y₂ : ℝ) :
    |F i t y₁ - F i t y₂| ≤ (r i : ℝ) * |y₁ - y₂| := by
  have hθ : 0 < θ := Fact.out
  have h := hW.2 i t t y₁ y₂
  simp only [sub_self, abs_zero, zero_add] at h
  exact (mul_le_mul_iff_of_pos_left hθ).mp (by linarith)

/-- Weighted contractivity of `W_i` implies joint continuity of `F_i : J_i × ℝ → ℝ` whenever
`0 < θ`. -/
theorem IsWeightedContractive.continuous_F {N : ℕ} {P : RecurrentPartition N} {θ : ℝ}
    {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ} {r : Fin N → ℝ≥0}
    (hW : IsWeightedContractive P θ F r) [Fact (0 < θ)] (i : Fin N) :
    Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2 := by
  have hθ : 0 < θ := Fact.out
  let K : ℝ≥0 := ⟨θ⁻¹ * ((r i : ℝ) * (1 + θ)),
    mul_nonneg (inv_nonneg.mpr hθ.le) (mul_nonneg (r i).coe_nonneg (by linarith))⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun p q ↦ ?_).continuous
  have h1 : |p.1.1 - q.1.1| ≤ dist p q := by
    rw [← Real.dist_eq, ← Subtype.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have hθF : θ * |F i p.1 p.2 - F i q.1 q.2| ≤ (r i : ℝ) * (1 + θ) * dist p q :=
    calc
      θ * |F i p.1 p.2 - F i q.1 q.2|
        ≤ (r i : ℝ) * (|p.1.1 - q.1.1| + θ * |p.2 - q.2|) :=
          (le_add_of_nonneg_left (abs_nonneg _)).trans (hW.2 i p.1 q.1 p.2 q.2)
      _ ≤ (r i : ℝ) * (dist p q + θ * dist p q) := by gcongr
      _ = (r i : ℝ) * (1 + θ) * dist p q := by ring
  rw [Real.dist_eq]
  change |F i p.1 p.2 - F i q.1 q.2| ≤ (θ⁻¹ * ((r i : ℝ) * (1 + θ))) * dist p q
  calc
    |F i p.1 p.2 - F i q.1 q.2|
      = θ⁻¹ * (θ * |F i p.1 p.2 - F i q.1 q.2|) := by field_simp [hθ.ne']
    _ ≤ θ⁻¹ * ((r i : ℝ) * (1 + θ) * dist p q) :=
        mul_le_mul_of_nonneg_left hθF (inv_nonneg.mpr hθ.le)
    _ = (θ⁻¹ * ((r i : ℝ) * (1 + θ))) * dist p q := by ring

/-- The recurrent IFS branch map `W_{im}(x, y) = (L_i(x), F_i(x, y))` sending `I_m ×_θ ℝ` into
`I_i ×_θ ℝ` whenever `m ∈ I(i)` (`I_m ⊆ J_i`). -/
@[expose] noncomputable def continuousRIFSBranchMap {N : ℕ} (P : RecurrentPartition N) (θ : ℝ)
    (F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ) (i m : Fin N)
    (hm : m ∈ P.recurrentIndices i)
    (u : Dynamics.WeightedSkewProd (P.subInterval m) ℝ θ) :
    Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ :=
  let hxJ : u.toProd.1.1 ∈ P.recurrentDomain i :=
    (P.mem_recurrentIndices_iff i m).mp hm u.toProd.1.2
  Dynamics.WeightedSkewProd.ofProd
    (⟨P.domainMap i u.toProd.1.1, P.mapsTo_domainMap i hxJ⟩,
     F i ⟨u.toProd.1.1, hxJ⟩ u.toProd.2)

@[simp]
lemma continuousRIFSBranchMap_toProd {N : ℕ} (P : RecurrentPartition N) (θ : ℝ)
    (F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ) (i m : Fin N)
    (hm : m ∈ P.recurrentIndices i)
    (u : Dynamics.WeightedSkewProd (P.subInterval m) ℝ θ) :
    (continuousRIFSBranchMap P θ F i m hm u).toProd =
      (⟨P.domainMap i u.toProd.1.1,
          P.mapsTo_domainMap i ((P.mem_recurrentIndices_iff i m).mp hm u.toProd.1.2)⟩,
       F i ⟨u.toProd.1.1, (P.mem_recurrentIndices_iff i m).mp hm u.toProd.1.2⟩ u.toProd.2) :=
  rfl

/-- Continuity of `continuousRIFSBranchMap` on `Dynamics.WeightedSkewProd` whenever `F_i` is
jointly continuous on `J_i × ℝ`. -/
theorem continuous_continuousRIFSBranchMap {N : ℕ} (P : RecurrentPartition N)
    (θ : ℝ) [Fact (0 < θ)] {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ} {i m : Fin N}
    (hF_cont : Continuous fun p : P.recurrentDomain i × ℝ ↦ F i p.1 p.2)
    (hm : m ∈ P.recurrentIndices i) :
    Continuous (continuousRIFSBranchMap P θ F i m hm) := by
  have htoProd : Continuous (Dynamics.WeightedSkewProd.toProd :
      Dynamics.WeightedSkewProd (P.subInterval m) ℝ θ → P.subInterval m × ℝ) :=
    Dynamics.WeightedSkewProd.lipschitzWith_toProd.continuous
  have hx := continuous_subtype_val.comp (continuous_fst.comp htoProd)
  refine Dynamics.WeightedSkewProd.lipschitzWith_ofProd.continuous.comp
    ((((P.continuous_domainMap i).comp hx).subtype_mk _).prodMk ?_)
  exact hF_cont.comp ((hx.subtype_mk _).prodMk (continuous_snd.comp htoProd))

/-- The recurrent IFS Hutchinson operator `W(A)_i = ⋃_{m ∈ I(i)} W_i(A_m)` acting on tuples of
nonempty compact subsets in `∏_{i=1}^N ℋ(I_i ×_θ ℝ)`. -/
@[expose] noncomputable def continuousRIFSOp {N : ℕ} (P : RecurrentPartition N)
    (θ : ℝ) [Fact (0 < θ)] {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    {r : Fin N → ℝ≥0} (hW : IsWeightedContractive P θ F r)
    (A : ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) :
    ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ) :=
  fun i ↦ (P.recurrentIndices i).attach.sup'
    (P.recurrentIndices_nonempty i).attach
    fun m ↦ (A m.1).map (continuousRIFSBranchMap P θ F i m.1 m.2)
      (continuous_continuousRIFSBranchMap P θ (hW.continuous_F i) m.2)

/-- Set-level evaluation of `continuousRIFSOp` as the union `⋃_{m ∈ I(i)} W_i(A_m)`. -/
theorem coe_continuousRIFSOp_apply {N : ℕ} (P : RecurrentPartition N)
    (θ : ℝ) [Fact (0 < θ)] {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    {r : Fin N → ℝ≥0} (hW : IsWeightedContractive P θ F r)
    (A : ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ))
    (i : Fin N) :
    (continuousRIFSOp P θ hW A i :
      Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) =
      ⋃ (m : Fin N) (hm : m ∈ P.recurrentIndices i),
        continuousRIFSBranchMap P θ F i m hm '' (A m : Set _) := by
  dsimp only [continuousRIFSOp]
  rw [coe_nonemptyCompacts_sup']
  ext u
  simp only [Finset.mem_attach, Set.iUnion_true, Set.mem_iUnion,
    TopologicalSpace.NonemptyCompacts.coe_map, Subtype.exists]

/-- Under weighted contractivity `IsWeightedContractive P θ F r`, the recurrent IFS operator
`continuousRIFSOp` is a contraction on `∏_{i=1}^N ℋ(I_i ×_θ ℝ)` in the supremum Hausdorff metric
with factor `max_{1 ≤ i ≤ N} r_i < 1`. -/
theorem continuousRIFSOp_contractingWith {N : ℕ} (P : RecurrentPartition N)
    (θ : ℝ) [Fact (0 < θ)] {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    {r : Fin N → ℝ≥0} (hW : IsWeightedContractive P θ F r) :
    ContractingWith (maxScale r P.pos) (continuousRIFSOp P θ hW) := by
  refine ⟨maxScale_lt_one r P.pos hW.1, LipschitzWith.of_dist_le_mul fun A B ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg (maxScale r P.pos).coe_nonneg dist_nonneg)]
  intro i
  let s := (P.recurrentIndices i).attach
  have hs : s.Nonempty := (P.recurrentIndices_nonempty i).attach
  refine (dist_nonemptyCompacts_sup'_le s hs _ _).trans (Finset.sup'_le hs _ fun m _ ↦ ?_)
  refine (dist_nonemptyCompacts_map_le _ (fun u v ↦ ?_) (A m.1) (B m.1)).trans
    (mul_le_mul (le_maxScale r P.pos i) (dist_le_pi_dist A B m.1)
      dist_nonneg (maxScale r P.pos).coe_nonneg)
  simp only [Dynamics.WeightedSkewProd.dist_eq, continuousRIFSBranchMap_toProd,
    Dynamics.weightedSkewDist_apply, Subtype.dist_eq, Real.dist_eq]
  exact hW.2 i ⟨u.toProd.1.1, (P.mem_recurrentIndices_iff i m.1).mp m.2 u.toProd.1.2⟩
    ⟨v.toProd.1.1, (P.mem_recurrentIndices_iff i m.1).mp m.2 v.toProd.1.2⟩ u.toProd.2 v.toProd.2

/-- The unique invariant compact family `A = (A_1, …, A_N) ∈ ∏_{i=1}^N ℋ(I_i ×_θ ℝ)` of the
recurrent IFS (`W(A) = A`). -/
@[expose] noncomputable def continuousRIFSAttractor {N : ℕ} (P : RecurrentPartition N)
    (θ : ℝ) [Fact (0 < θ)] {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    {r : Fin N → ℝ≥0} (hW : IsWeightedContractive P θ F r) :
    ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ) :=
  (continuousRIFSOp_contractingWith P θ hW).fixedPoint (continuousRIFSOp P θ hW)

/-- Invariance of `continuousRIFSAttractor` under `continuousRIFSOp`, satisfying
`A_i = ⋃_{m ∈ I(i)} W_i(A_m)` for every `i = 1, …, N`. -/
theorem continuousRIFSAttractor_spec {N : ℕ} (P : RecurrentPartition N)
    (θ : ℝ) [Fact (0 < θ)] {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    {r : Fin N → ℝ≥0} (hW : IsWeightedContractive P θ F r) :
    continuousRIFSOp P θ hW (continuousRIFSAttractor P θ hW) =
      continuousRIFSAttractor P θ hW :=
  (continuousRIFSOp_contractingWith P θ hW).fixedPoint_isFixedPt

/-- Explicit componentwise union identity `A_i = ⋃_{m ∈ I(i)} W_i(A_m)` for
`continuousRIFSAttractor`. -/
theorem coe_continuousRIFSAttractor_eq_iUnion {N : ℕ} (P : RecurrentPartition N)
    (θ : ℝ) [Fact (0 < θ)] {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    {r : Fin N → ℝ≥0} (hW : IsWeightedContractive P θ F r) (i : Fin N) :
    (continuousRIFSAttractor P θ hW i :
      Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) =
      ⋃ (m : Fin N) (hm : m ∈ P.recurrentIndices i),
        continuousRIFSBranchMap P θ F i m hm '' (continuousRIFSAttractor P θ hW m : Set _) := by
  nth_rw 1 [← continuousRIFSAttractor_spec P θ hW]
  exact coe_continuousRIFSOp_apply P θ hW (continuousRIFSAttractor P θ hW) i

/-- Uniqueness of the invariant compact family `continuousRIFSAttractor` under
`continuousRIFSOp`. -/
theorem continuousRIFSAttractor_unique {N : ℕ} (P : RecurrentPartition N)
    (θ : ℝ) [Fact (0 < θ)] {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    {r : Fin N → ℝ≥0} (hW : IsWeightedContractive P θ F r)
    {A : ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)}
    (hA : continuousRIFSOp P θ hW A = A) :
    A = continuousRIFSAttractor P θ hW :=
  (continuousRIFSOp_contractingWith P θ hW).fixedPoint_unique hA

/-- When the maps `W_i(x, y) = (L_i(x), F_i(x, y))` are contractive in the `θ`-weighted metric
and satisfy the recurrent join-up conditions, the union `⋃_{i=1}^N A_i` in `ℝ × ℝ` of the unique
invariant compact family `continuousRIFSAttractor` equals the graph `{(x, f(x)) : x ∈ I}` of the
continuous recurrent fractal interpolation function `rfif`. -/
theorem continuousRIFSAttractor_graph_eq {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) (θ : ℝ) [Fact (0 < θ)]
    {F : ∀ i : Fin N, P.recurrentDomain i → ℝ → ℝ}
    (hJoin : JoinUpCondition P y F) {r : Fin N → ℝ≥0}
    (hW : IsWeightedContractive P θ F r) :
    (⋃ i : Fin N,
      (fun u : Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ ↦
        (u.toProd.1.1, u.toProd.2)) ''
        (continuousRIFSAttractor P θ hW i : Set _)) =
      {q : ℝ × ℝ | ∃ x : P.baseInterval,
        q = (x.1, rfif P y hW.continuous_F hJoin hW.1 hW.vertical_lip x)} := by
  let f := rfif P y hW.continuous_F hJoin hW.1 hW.vertical_lip
  have hspec := rfif_spec P y hW.continuous_F hJoin hW.1 hW.vertical_lip
  let G : ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ) :=
    fun i ↦
      let φ : P.subInterval i → Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ := fun x ↦
        Dynamics.WeightedSkewProd.ofProd (x, f ⟨x.1, P.subInterval_subset_baseInterval i x.2⟩)
      have hφ : Continuous φ :=
        Dynamics.WeightedSkewProd.lipschitzWith_ofProd.continuous.comp
          (continuous_id.prodMk (f.continuous.comp (continuous_subtype_val.subtype_mk _)))
      ⟨⟨Set.range φ, isCompact_range hφ⟩, Set.range_nonempty φ⟩
  have hG_fix : continuousRIFSOp P θ hW G = G := by
    funext i; ext u
    rw [coe_continuousRIFSOp_apply]
    simp only [Set.mem_iUnion, Set.mem_image, G]
    constructor
    · rintro ⟨m, hm, _, ⟨w, rfl⟩, rfl⟩
      have hwJ : w.1 ∈ P.recurrentDomain i := (P.mem_recurrentIndices_iff i m).mp hm w.2
      refine ⟨⟨P.domainMap i w.1, P.mapsTo_domainMap i hwJ⟩, ?_⟩
      ext <;> [rfl; exact hspec.2 i ⟨w.1, hwJ⟩]
    · rintro ⟨x, rfl⟩
      obtain ⟨m, hm, htm⟩ := Set.mem_iUnion₂.mp
        (P.iUnion_subInterval_recurrentIndices i ▸ P.mapsTo_domainMapInv i x.2)
      let w : P.subInterval m := ⟨P.domainMapInv i x.1, htm⟩
      refine ⟨m, hm, Dynamics.WeightedSkewProd.ofProd
        (w, f ⟨w.1, P.subInterval_subset_baseInterval m w.2⟩), ⟨w, rfl⟩, ?_⟩
      ext
      · exact P.domainMap_domainMapInv i x.1
      · dsimp only [continuousRIFSBranchMap_toProd]
        have hself := hspec.2 i ⟨P.domainMapInv i x.1, P.mapsTo_domainMapInv i x.2⟩
        have hL : (⟨P.domainMap i (P.domainMapInv i x.1), P.subInterval_subset_baseInterval i
            (P.mapsTo_domainMap i (P.mapsTo_domainMapInv i x.2))⟩ : P.baseInterval) =
            ⟨x.1, P.subInterval_subset_baseInterval i x.2⟩ :=
          Subtype.ext (P.domainMap_domainMapInv i x.1)
        exact (hL ▸ hself).symm
  rw [(continuousRIFSAttractor_unique P θ hW hG_fix).symm]
  ext ⟨x₀, y₀⟩
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, G]
  constructor
  · rintro ⟨i, _, ⟨x, rfl⟩, hq⟩
    exact ⟨⟨x.1, P.subInterval_subset_baseInterval i x.2⟩, hq.symm⟩
  · rintro ⟨x, hq⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [P.iUnion_subInterval]; exact x.2)
    let xi : P.subInterval i := ⟨x.1, hi⟩
    exact ⟨i, _, ⟨xi, rfl⟩, hq.symm⟩

end RIFSAttractor

/-! ### Affine and Height-Base Specializations -/

section Specializations

/-- For `F_i(x, y) = α_i y + q_i(x)`, the recurrent join-up conditions on `F_i` are equivalent
to `q_i(x_{j(i)}) = y_{i-1} - α_i y_{j(i)}` and `q_i(x_{l(i)}) = y_i - α_i y_{l(i)}`. -/
theorem affineVerticalMap_joinUp_iff {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ)
    (α : Fin N → ℝ) (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) :
    JoinUpCondition P y (fun i t z ↦ α i * z + q i t) ↔
      ∀ i : Fin N,
        q i ⟨P.knot (P.domLeft i), P.knot_mem_recurrentDomain_left i⟩ =
          y i.castSucc - α i * y (P.domLeft i) ∧
        q i ⟨P.knot (P.domRight i), P.knot_mem_recurrentDomain_right i⟩ =
          y i.succ - α i * y (P.domRight i) := by
  refine forall_congr' fun i ↦ ?_
  dsimp only
  constructor <;> rintro ⟨hL, hR⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Vertical Lipschitz bound of `F_i(x, y) = α_i y + q_i(x)` with factor `|α_i|`. -/
lemma affineVerticalMap_vertical_lip {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (i : Fin N) (t : P.recurrentDomain i)
    (y₁ y₂ : ℝ) :
    |(α i * y₁ + q i t) - (α i * y₂ + q i t)| ≤ (⟨|α i|, abs_nonneg _⟩ : ℝ≥0) * |y₁ - y₂| := by
  have hdiff : (α i * y₁ + q i t) - (α i * y₂ + q i t) = α i * (y₁ - y₂) := by ring
  rw [hdiff, abs_mul]

/-- When `|α_i| < 1` and each `q_i` is `K_i`-Lipschitz on `J_i` with `θ * K_i < 1 - a_i`, the
maps `W_i(x, y) = (L_i(x), α_i y + q_i(x))` satisfy `IsWeightedContractive` with respect to the
`θ`-weighted metric. -/
theorem affineVerticalMap_isWeightedContractive {N : ℕ} (P : RecurrentPartition N)
    (θ : ℝ) [Fact (0 < θ)] (α : Fin N → ℝ) (hα : ∀ i : Fin N, |α i| < 1)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (K : Fin N → ℝ≥0)
    (hK : ∀ i : Fin N, θ * K i < 1 - P.scaleA i)
    (hq : ∀ (i : Fin N) (t₁ t₂ : P.recurrentDomain i),
      |q i t₁ - q i t₂| ≤ K i * |t₁.1 - t₂.1|) :
    IsWeightedContractive P θ (fun i t z ↦ α i * z + q i t)
      (fun i ↦ max ⟨P.scaleA i + θ * K i,
        add_nonneg (P.scaleA_pos i).le
          (mul_nonneg (Fact.out : 0 < θ).le (K i).coe_nonneg)⟩
        ⟨|α i|, abs_nonneg _⟩) := by
  have hθ : 0 < θ := Fact.out
  refine ⟨fun i ↦ max_lt (Subtype.mk_lt_mk.mpr (by linarith [hK i])) (Subtype.mk_lt_mk.mpr (hα i)),
    fun i t₁ t₂ y₁ y₂ ↦ ?_⟩
  have hL : |P.domainMap i t₁.1 - P.domainMap i t₂.1| = P.scaleA i * |t₁.1 - t₂.1| := by
    rw [P.domainMap_sub_domainMap, abs_mul, abs_of_pos (P.scaleA_pos i)]
  have hF : |(α i * y₁ + q i t₁) - (α i * y₂ + q i t₂)| ≤
      |α i| * |y₁ - y₂| + K i * |t₁.1 - t₂.1| :=
    (by ring_nf : |(α i * y₁ + q i t₁) - (α i * y₂ + q i t₂)| =
        |α i * (y₁ - y₂) + (q i t₁ - q i t₂)|) ▸
      (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le (hq i t₁ t₂))
  calc
    |P.domainMap i t₁.1 - P.domainMap i t₂.1| + θ * |(α i * y₁ + q i t₁) - (α i * y₂ + q i t₂)|
      ≤ (P.scaleA i + θ * K i) * |t₁.1 - t₂.1| + |α i| * (θ * |y₁ - y₂|) := by
        linarith [mul_le_mul_of_nonneg_left hF hθ.le]
    _ ≤ max (P.scaleA i + θ * K i) |α i| * (|t₁.1 - t₂.1| + θ * |y₁ - y₂|) := by
      nlinarith [le_max_left (P.scaleA i + θ * K i) |α i|,
        le_max_right (P.scaleA i + θ * K i) |α i|, abs_nonneg (t₁.1 - t₂.1),
        mul_nonneg hθ.le (abs_nonneg (y₁ - y₂))]

/-- Slope `q_{i0}` of the affine map `q_i(x) = q_{i0} x + q_{i1}` determined by the recurrent
join-up conditions `q_i(x_{j(i)}) = y_{i-1} - α_i y_{j(i)}` and
`q_i(x_{l(i)}) = y_i - α_i y_{l(i)}`. -/
@[expose] noncomputable def affineRFIFCoeff0 {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) (α : Fin N → ℝ) (i : Fin N) : ℝ :=
  (y i.succ - y i.castSucc) / P.domainLength i -
    α i * ((y (P.domRight i) - y (P.domLeft i)) / P.domainLength i)

/-- Intercept `q_{i1}` of the affine map `q_i(x) = q_{i0} x + q_{i1}` determined by the recurrent
join-up conditions. -/
@[expose] noncomputable def affineRFIFCoeff1 {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) (α : Fin N → ℝ) (i : Fin N) : ℝ :=
  (P.knot (P.domRight i) * y i.castSucc - P.knot (P.domLeft i) * y i.succ) / P.domainLength i -
    α i * ((P.knot (P.domRight i) * y (P.domLeft i) -
      P.knot (P.domLeft i) * y (P.domRight i)) / P.domainLength i)

/-- Equivalence between the recurrent join-up conditions on an affine map `q_i(x) = c_0 x + c_1`
and the closed-form formulas `(affineRFIFCoeff0, affineRFIFCoeff1)`. -/
theorem affineRFIFMap_joinUp_iff {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ)
    (α : Fin N → ℝ) (i : Fin N) (c₀ c₁ : ℝ) :
    (c₀ * P.knot (P.domLeft i) + c₁ = y i.castSucc - α i * y (P.domLeft i) ∧
     c₀ * P.knot (P.domRight i) + c₁ = y i.succ - α i * y (P.domRight i)) ↔
    (c₀ = affineRFIFCoeff0 P y α i ∧ c₁ = affineRFIFCoeff1 P y α i) := by
  have hlen : P.knot (P.domRight i) - P.knot (P.domLeft i) ≠ 0 := (P.domainLength_pos i).ne'
  constructor
  · rintro ⟨hL, hR⟩
    have hc₀ : c₀ = affineRFIFCoeff0 P y α i := by
      rw [affineRFIFCoeff0, P.domainLength_def]; field_simp [hlen]; linarith
    refine ⟨hc₀, ?_⟩
    rw [hc₀, affineRFIFCoeff0, P.domainLength_def] at hL
    rw [affineRFIFCoeff1, P.domainLength_def]
    field_simp [hlen] at hL ⊢; linarith
  · rintro ⟨rfl, rfl⟩
    rw [affineRFIFCoeff0, affineRFIFCoeff1, P.domainLength_def]
    constructor <;> · field_simp [hlen]; ring

/-- When `h` interpolates `{(x_k, y_k)}` on `I` and `b_i` agrees with `y` at the endpoints of
`J_i`, the height-base function `q_i(x) = h(L_i(x)) - α_i b_i(x)` satisfies the recurrent
join-up conditions. -/
theorem heightBaseMap_joinUp {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ)
    (α : Fin N → ℝ) (h : ℝ → ℝ)
    (hh : ∀ k : Fin (N + 1), h (P.knot k) = y k) (b : Fin N → ℝ → ℝ)
    (hbL : ∀ i : Fin N, b i (P.knot (P.domLeft i)) = y (P.domLeft i))
    (hbR : ∀ i : Fin N, b i (P.knot (P.domRight i)) = y (P.domRight i)) :
    JoinUpCondition P y fun i (t : P.recurrentDomain i) (z : ℝ) ↦
      α i * z + (h (P.domainMap i t.1) - α i * b i t.1) := fun i ↦ by
  dsimp only; rw [P.domainMap_left, P.domainMap_right, hh, hh, hbL, hbR]
  exact ⟨by ring, by ring⟩

end Specializations

end Papers.arxiv_2609_32557
