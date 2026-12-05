module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandeep Kumar, Brij Kishore Tyagi, "On some
   bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
   pointwise convergence", arXiv:2610.33506, https://arxiv.org/abs/2610.33506. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Quasicontinuous

/-!
# Section 2 Separation Lemmas, Subbasis, and Cylinder Bases of $Q_p(X, Y)$

Formalization of the Section 2 preliminary results (Kumar–Tyagi separation lemmas, the canonical
subbasis $\mathcal{S}'$, and positive-length open/basic cylinder bases $\mathcal{B},
\mathcal{B}'$ of $Q_p(X, Y)$) from Mandeep Kumar and Brij Kishore Tyagi, *On some bounds for
cardinal invariants of the space of quasicontinuous functions with the topology of pointwise
convergence* (`arXiv:2610.33506`).

## Main declarations

- `Papers.arxiv_2610_33506.sufficient_quasicontinuous`:
  sufficient condition for quasicontinuity.
- `Papers.arxiv_2610_33506.finite_point_separation`:
  finite-point interpolation by quasicontinuous maps.
- `Papers.arxiv_2610_33506.point_closed_separation`:
  point-closed separation on regular spaces.
- `Papers.arxiv_2610_33506.subbasisQp`,
  `Papers.arxiv_2610_33506.subbasisQp_def`,
  `Papers.arxiv_2610_33506.mem_subbasisQp_iff`,
  `Papers.arxiv_2610_33506.instTopologicalSpace_eq_generateFrom_subbasisQp`,
  `Papers.arxiv_2610_33506.subbaseSet_inter_mem_subbasisQp`:
  the canonical subbasis $\mathcal{S}'$ generating $Q_p(X, Y)$ and stability under same-point
  intersections.
- `Papers.arxiv_2610_33506.posTupleBasisQp`,
  `Papers.arxiv_2610_33506.posTupleBasisQp_def`,
  `Papers.arxiv_2610_33506.mem_posTupleBasisQp_iff`,
  `Papers.arxiv_2610_33506.isTopologicalBasis_posTupleBasisQp`,
  `Papers.arxiv_2610_33506.isTopologicalBasis_posTupleBasisQp_opens`:
  positive-length cylinder bases $\mathcal{B}'$ and $\mathcal{B}$ of $Q_p(X, Y)$.

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex`, Section 2
  (, lines 112–145).

## Formalization Notes

None.
-/

public section

open Filter Function Set TopologicalSpace Topology
open scoped Topology

namespace Papers.arxiv_2610_33506

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every continuous map is quasicontinuous (, line 107). -/
theorem continuous_isQuasicontinuous {f : X → Y} (hf : Continuous f) : IsQuasicontinuous f :=
  isQuasicontinuous_of_continuous hf

/-- The identity map from Euclidean $\mathbb{R}$ to the Sorgenfrey line $\mathbb{R}_\ell$ is
quasicontinuous and nowhere continuous (, line 107). -/
theorem sorgenfrey_ofReal_quasicontinuous_nowhere_continuous :
    IsQuasicontinuous SorgenfreyLine.ofReal ∧
      ∀ x : ℝ, ¬ ContinuousAt SorgenfreyLine.ofReal x :=
  ⟨isQuasicontinuous_sorgenfreyLine_ofReal, not_continuousAt_sorgenfreyLine_ofReal⟩

/-- Levine's characterization (, line 109): $f : X \to Y$ is quasicontinuous if
and only if it is semi-continuous ($f^{-1}(V)$ is semi-open for every open $V \subseteq Y$). -/
theorem quasicontinuous_iff_semiContinuous (f : X → Y) :
    IsQuasicontinuous f ↔ IsSemiContinuous f :=
  isQuasicontinuous_iff_isSemiContinuous

/-- Sufficient condition for quasicontinuity: if every $x \in X$
belongs to the closure of an open set $G \subseteq X$ on which $f$ agrees with $f(x)$, then $f$ is
quasicontinuous. -/
theorem sufficient_quasicontinuous {f : X → Y}
    (h : ∀ x : X, ∃ G : Set X, IsOpen G ∧ x ∈ closure G ∧ ∀ y ∈ G, f y = f x) :
    IsQuasicontinuous f :=
  isQuasicontinuous_of_forall_mem_closure_open_const h

/-- Finite-point separation: in a Hausdorff space $X$
with nonempty codomain $Y$, for any distinct points $x_1, \dots, x_n \in X$ (`Function.Injective x`)
and values $y_1, \dots, y_n \in Y$, there exists $f \in Q_p(X, Y)$ with $f(x_i) = y_i$ for all $i$.
-/
theorem finite_point_separation [T2Space X] [Nonempty Y] {n : ℕ} {x : Fin n → X}
    (hx : Function.Injective x) (y : Fin n → Y) :
    ∃ f : PointwiseQuasicontinuousMap X Y, ∀ i : Fin n, f (x i) = y i := by
  rcases exists_quasicontinuousMap_eq_fin hx y with ⟨f, hf⟩
  exact ⟨PointwiseQuasicontinuousMap.ofQuasicontinuousMap f, hf⟩

/-- Point–closed separation: in a regular space $X$,
for any $x \in X$, any nonempty closed subset $F \subseteq X$ with $x \notin F$, and any
$y_1, y_2 \in Y$, there exists $f \in Q_p(X, Y)$ with $f(x) = y_1$ and $f '' F = \{y_2\}$. -/
theorem point_closed_separation [RegularSpace X] {x : X} {F : Set X} (hFne : F.Nonempty)
    (hFc : IsClosed F) (hxF : x ∉ F) (y₁ y₂ : Y) :
    ∃ f : PointwiseQuasicontinuousMap X Y, f x = y₁ ∧ f '' F = {y₂} := by
  rcases exists_quasicontinuousMap_eq_of_isClosed hFc hxF y₁ y₂ with ⟨f, hfx, hfF⟩
  refine ⟨PointwiseQuasicontinuousMap.ofQuasicontinuousMap f, hfx, ?_⟩
  rcases hFne with ⟨z₀, hz₀⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_singleton_iff.mpr (hfF z hz)
  · rintro _ rfl
    exact ⟨z₀, hz₀, hfF z₀ hz₀⟩

variable (X Y) in
/-- The canonical subbasis $\mathcal{S}' = \{[x; V] : x \in X, V \in \tau(Y)\}$ of $Q_p(X, Y)$. -/
@[expose] def subbasisQp : Set (Set (PointwiseQuasicontinuousMap X Y)) :=
  {S | ∃ (x : X) (V : Set Y), IsOpen V ∧ S = PointwiseQuasicontinuousMap.subbaseSet x V}

variable (X Y) in
/-- Definitional unfolding of `subbasisQp`. -/
theorem subbasisQp_def :
    subbasisQp X Y =
      {S | ∃ (x : X) (V : Set Y), IsOpen V ∧ S = PointwiseQuasicontinuousMap.subbaseSet x V} :=
  rfl

/-- Membership characterization for the canonical subbasis `subbasisQp`. -/
@[simp, grind =] theorem mem_subbasisQp_iff {S : Set (PointwiseQuasicontinuousMap X Y)} :
    S ∈ subbasisQp X Y ↔
      ∃ (x : X) (V : Set Y), IsOpen V ∧ S = PointwiseQuasicontinuousMap.subbaseSet x V :=
  Iff.rfl

/-- The topology of $Q_p(X, Y)$ is generated by the subbasis $\mathcal{S}'$ (`subbasisQp X Y`). -/
theorem instTopologicalSpace_eq_generateFrom_subbasisQp :
    PointwiseQuasicontinuousMap.instTopologicalSpace (X := X) (Y := Y) =
      TopologicalSpace.generateFrom (subbasisQp X Y) :=
  PointwiseQuasicontinuousMap.instTopologicalSpace_eq_generateFrom_subbaseSet

/-- Same-point intersection of two subbasis elements $[x; V_1] \cap [x; V_2] = [x; V_1 \cap V_2]$
lies in `subbasisQp X Y`. -/
theorem subbaseSet_inter_mem_subbasisQp (x : X) {V₁ V₂ : Set Y} (hV₁ : IsOpen V₁)
    (hV₂ : IsOpen V₂) :
    (PointwiseQuasicontinuousMap.subbaseSet x V₁ ∩
      PointwiseQuasicontinuousMap.subbaseSet x V₂ :
        Set (PointwiseQuasicontinuousMap X Y)) =
      PointwiseQuasicontinuousMap.subbaseSet x (V₁ ∩ V₂) ∧
      (PointwiseQuasicontinuousMap.subbaseSet x (V₁ ∩ V₂) :
        Set (PointwiseQuasicontinuousMap X Y)) ∈ subbasisQp X Y :=
  ⟨PointwiseQuasicontinuousMap.subbaseSet_inter x V₁ V₂,
    mem_subbasisQp_iff.mpr ⟨x, V₁ ∩ V₂, hV₁.inter hV₂, rfl⟩⟩

variable (X) in
/-- The positive-length cylinder family
$\mathcal{B}' = \{[x_1, \dots, x_n; V_1, \dots, V_n] : n \ge 1,\ x_i \in X,\ V_i \in \mathcal{V}\}$
built from a basis $\mathcal{V}$ of $Y$. -/
@[expose] def posTupleBasisQp (𝒱 : Set (Set Y)) : Set (Set (PointwiseQuasicontinuousMap X Y)) :=
  {s : Set (PointwiseQuasicontinuousMap X Y) |
    ∃ (n : ℕ) (_ : 0 < n) (x : Fin n → X) (V : Fin n → Set Y),
      (∀ i, V i ∈ 𝒱) ∧ s = PointwiseQuasicontinuousMap.tupleCylinder x V}

variable (X) in
/-- Definitional unfolding of `posTupleBasisQp`. -/
theorem posTupleBasisQp_def (𝒱 : Set (Set Y)) :
    posTupleBasisQp X 𝒱 =
      {s : Set (PointwiseQuasicontinuousMap X Y) |
        ∃ (n : ℕ) (_ : 0 < n) (x : Fin n → X) (V : Fin n → Set Y),
          (∀ i, V i ∈ 𝒱) ∧ s = PointwiseQuasicontinuousMap.tupleCylinder x V} :=
  rfl

/-- Membership characterization for `posTupleBasisQp`. -/
@[simp, grind =] theorem mem_posTupleBasisQp_iff {𝒱 : Set (Set Y)}
    {s : Set (PointwiseQuasicontinuousMap X Y)} :
    s ∈ posTupleBasisQp X 𝒱 ↔
      ∃ (n : ℕ) (_ : 0 < n) (x : Fin n → X) (V : Fin n → Set Y),
        (∀ i, V i ∈ 𝒱) ∧ s = PointwiseQuasicontinuousMap.tupleCylinder x V :=
  Iff.rfl

/-- When $X$ is nonempty and $\mathcal{V}$ is a topological basis for $Y$, the positive-length
cylinder family $\mathcal{B}'$ (`posTupleBasisQp X 𝒱`) is a topological basis for $Q_p(X, Y)$. -/
theorem isTopologicalBasis_posTupleBasisQp [Nonempty X] {𝒱 : Set (Set Y)}
    (h𝒱 : IsTopologicalBasis 𝒱) : IsTopologicalBasis (posTupleBasisQp X 𝒱) := by
  have hEq : posTupleBasisQp X 𝒱 =
      Set.range (fun l : {l : List (X × ↥𝒱) // l ≠ []} ↦
        PointwiseQuasicontinuousMap.cylinder (l.1.map (Prod.map id Subtype.val))) := by
    ext s
    simp only [mem_posTupleBasisQp_iff, mem_range]
    constructor
    · rintro ⟨n, hn, x, V, hV, rfl⟩
      let l : List (X × ↥𝒱) := List.ofFn fun i : Fin n ↦ (x i, ⟨V i, hV i⟩)
      have hlne : l ≠ [] := by
        intro hnil
        have hlen : l.length = 0 := congrArg List.length hnil
        simp [l] at hlen
        omega
      refine ⟨⟨l, hlne⟩, ?_⟩
      dsimp [l]
      rw [List.map_ofFn, PointwiseQuasicontinuousMap.tupleCylinder_eq_cylinder_ofFn]
      rfl
    · rintro ⟨⟨l, hlne⟩, rfl⟩
      have hlen : 0 < l.length := List.length_pos_of_ne_nil hlne
      refine ⟨l.length, hlen, fun i ↦ (l.get i).1, fun i ↦ ((l.get i).2 : Set Y),
        fun i ↦ (l.get i).2.2, ?_⟩
      ext f
      simp only [PointwiseQuasicontinuousMap.mem_tupleCylinder,
        PointwiseQuasicontinuousMap.mem_cylinder, List.mem_map]
      constructor
      · intro hf i
        exact hf (Prod.map id Subtype.val (l.get i)) ⟨l.get i, List.get_mem l i, rfl⟩
      · rintro hf _ ⟨q, hq, rfl⟩
        rcases List.mem_iff_get.mp hq with ⟨i, rfl⟩
        exact hf i
  rw [hEq]
  exact PointwiseQuasicontinuousMap.isTopologicalBasis_cylinder_nonempty_of_isTopologicalBasis h𝒱

/-- When $X$ is nonempty, the positive-length open cylinder family
$\mathcal{B} = \{[x_1, \dots, x_n; V_1, \dots, V_n] : n \ge 1,\ x_i \in X,\ V_i \in \tau(Y)\}$
is a topological basis for $Q_p(X, Y)$. -/
theorem isTopologicalBasis_posTupleBasisQp_opens [Nonempty X] :
    IsTopologicalBasis (posTupleBasisQp X {V : Set Y | IsOpen V}) :=
  isTopologicalBasis_posTupleBasisQp (isTopologicalBasis_opens (α := Y))

end Papers.arxiv_2610_33506
