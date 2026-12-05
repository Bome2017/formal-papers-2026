module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.Defs
public import Mathlib.Order.WithBot
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional 3D Dominance Shallow Cuttings

Proves unconditionally (under standard Lean axioms) the existence of `O(n / r + 1)`-size
`r`-shallow cuttings for 3D dominance ranges over any `LinearOrder β`, as invoked in Section 5
(`main.tex:820-831`, citing Afshani–Tsakalidis 2018):

* **Part 1**: Maximal empty corners `V_0(R)` of a coordinate-distinct 3D point set `P` satisfy
  `|V_0(R)| ≤ 2 |R| + 1` (by `z`-maximum elimination) and cover every `R`-empty dominance orthant.
* **Part 2**: Finite Bernoulli powerset algebra + Clarkson–Shor `p` vs `p / 2` ratio yields
  `𝔼_p [∑_{γ ∈ V_0(R)} (|conf(γ)| / r)^3] ≤ C (n / r + 1)`.
* **Part 3**: Refining heavy cells of `V_0(R)` with a 3D coordinate grid produces an `O(1 / ε)`-size
  `ε`-net for 3D dominance orthants (`exists_dominance_eps_net`), with no logarithmic factor.
* **Part 4**: Combining the fractional `r`-shallow cutting obtained from `V_0(R)` + 3D grid
  refinement with the dual `O(1 / ε)`-size `ε`-net on `(OrderDual (WithTop α))^3` yields
  `exists_shallow_cutting_3d`: for any `P : List (Fin 3 → β)` and `r ≥ 1`, there exists a cutting
  `Ξ : List (Fin 3 → WithTop β)` of length `≤ C (n / r + 1)` covering every `r`-shallow dominance
  query via open corners `O(γ) = {x | ∀ ax, x ax < γ ax}`, with every cell having conflict list
  size `≤ 4 * r`.

## Main definitions

* `OpenCorner`, `inOpenCorner`, `domConflictCount`, `openCornerConflictCount`.
* `IsMaxEmptyCorner`, `maxEmptyCorners`, `bernoulliWeight`.

## Main results

* `card_maxEmptyCorners_le`: `|V_0(R)| ≤ 2 |R| + 1`.
* `exists_dominance_eps_net`: unconditional `O(n / r + 1)`-size `ε`-net for 3D dominance orthants.
* `exists_shallow_cutting_3d`: unconditional `O(n / r + 1)`-size 3D dominance `r`-shallow cutting.
-/

public section

namespace Papers.arxiv_2603_11898

/-- A 3D open dominance corner `γ : Fin 3 → WithTop β`, representing the open orthant
`{x : Fin 3 → β | ∀ ax, (x ax : WithTop β) < γ ax}`. -/
public abbrev OpenCorner (β : Type*) := Fin 3 → WithTop β

/-- Membership of a 3D point `x : Fin 3 → β` in the open orthant `O(γ)`. -/
@[expose] public def inOpenCorner {β : Type*} [LinearOrder β]
    (γ : OpenCorner β) (x : Fin 3 → β) : Prop :=
  ∀ ax : Fin 3, (x ax : WithTop β) < γ ax

public instance {β : Type*} [LinearOrder β] (γ : OpenCorner β) (x : Fin 3 → β) :
    Decidable (inOpenCorner γ x) :=
  inferInstanceAs (Decidable (∀ ax : Fin 3, (x ax : WithTop β) < γ ax))

/-- Number of points of `P` dominated by `q` (i.e. `∀ ax, p ax ≤ q ax`). -/
@[expose] public def domConflictCount {β : Type*} [LinearOrder β]
    (P : List (Fin 3 → β)) (q : Fin 3 → β) : ℕ :=
  (P.filter fun p ↦ decide (∀ ax : Fin 3, p ax ≤ q ax)).length

/-- Filter-length characterization of `domConflictCount`. -/
public theorem domConflictCount_eq_filter_length {β : Type*} [LinearOrder β]
    (P : List (Fin 3 → β)) (q : Fin 3 → β) :
    domConflictCount P q = (P.filter fun p ↦ decide (∀ ax : Fin 3, p ax ≤ q ax)).length := rfl

/-- Number of points of `P` lying in the open orthant `O(γ)`. -/
@[expose] public def openCornerConflictCount {β : Type*} [LinearOrder β]
    (P : List (Fin 3 → β)) (γ : OpenCorner β) : ℕ :=
  (P.filter fun p ↦ decide (inOpenCorner γ p)).length

/-- Filter-length characterization of `openCornerConflictCount`. -/
public theorem openCornerConflictCount_eq_filter_length {β : Type*} [LinearOrder β]
    (P : List (Fin 3 → β)) (γ : OpenCorner β) :
    openCornerConflictCount P γ = (P.filter fun p ↦ decide (inOpenCorner γ p)).length := rfl

/-! ### Part 1: Maximal empty corners `V_0(R)` and `|V_0(R)| ≤ 2 |R| + 1` -/

/-- Coordinate-distinctness predicate on a finite 3D point set `P : Fin n → Fin 3 → α`. -/
@[expose] public def CoordDistinct {n : ℕ} {α : Type*} (P : Fin n → Fin 3 → α) : Prop :=
  ∀ (ax : Fin 3) (i j : Fin n), i ≠ j → P i ax ≠ P j ax

/-- The finite candidate universe of corners whose coordinates lie in `{some (P i ax)} ∪ {⊤}`. -/
private noncomputable def allCandCorners {n : ℕ} {α : Type*}
    (P : Fin n → Fin 3 → α) : Finset (OpenCorner α) :=
  let _ : DecidableEq α := Classical.decEq α
  let coordVals (ax : Fin 3) : Finset (WithTop α) :=
    insert ⊤ (Finset.univ.image fun i : Fin n ↦ (P i ax : WithTop α))
  Fintype.piFinset coordVals

private lemma mem_allCandCorners {n : ℕ} {α : Type*}
    (P : Fin n → Fin 3 → α) (γ : OpenCorner α) :
    γ ∈ allCandCorners P ↔
      ∀ ax : Fin 3, γ ax = ⊤ ∨ ∃ i : Fin n, γ ax = (P i ax : WithTop α) := by
  classical
  simp only [allCandCorners, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · intro h ax
    rcases h ax with htop | ⟨i, hi⟩
    · exact Or.inl htop
    · exact Or.inr ⟨i, hi.symm⟩
  · intro h ax
    rcases h ax with htop | ⟨i, hi⟩
    · exact Or.inl htop
    · exact Or.inr ⟨i, hi.symm⟩

/-- A corner `γ : OpenCorner α` is a maximal `R`-empty corner of `P` if no point of `R` lies in
`O(γ)` and every finite coordinate `γ ax = some v` is witnessed by some `i ∈ R` strictly inside
the other two coordinates. -/
@[expose] public def IsMaxEmptyCorner {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Fin 3 → α) (R : Finset (Fin n)) (γ : OpenCorner α) : Prop :=
  (∀ i ∈ R, ¬ inOpenCorner γ (P i)) ∧
  (∀ (ax : Fin 3) (v : α), γ ax = (v : WithTop α) →
    ∃ i ∈ R, P i ax = v ∧ ∀ ax' : Fin 3, ax' ≠ ax → (P i ax' : WithTop α) < γ ax')

/-- The finite set `V_0(R)` of all maximal `R`-empty corners of `P`. -/
public noncomputable def maxEmptyCorners {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Fin 3 → α) (R : Finset (Fin n)) : Finset (OpenCorner α) :=
  @Finset.filter _ (IsMaxEmptyCorner P R) (Classical.decPred _) (allCandCorners P)

public theorem mem_maxEmptyCorners {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Fin 3 → α) (R : Finset (Fin n)) (γ : OpenCorner α) :
    γ ∈ maxEmptyCorners P R ↔ IsMaxEmptyCorner P R γ := by
  classical
  unfold maxEmptyCorners
  rw [Finset.mem_filter]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨(mem_allCandCorners P γ).mpr ?_, h⟩
    intro ax
    cases hax : γ ax with
    | top => exact Or.inl rfl
    | coe v =>
      obtain ⟨i, _, hpi, _⟩ := h.2 ax v hax
      exact Or.inr ⟨i, by rw [hpi]⟩

/-- Defining point set `defSet P γ`: points `i` witnessing some finite coordinate of `γ`. -/
private def cornerDefSet {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Fin 3 → α) (γ : OpenCorner α) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    ∃ ax : Fin 3, γ ax = (P i ax : WithTop α) ∧
      ∀ ax' : Fin 3, ax' ≠ ax → (P i ax' : WithTop α) < γ ax'

/-- Conflict set `confSet P γ`: points `i` of `P` lying strictly inside `O(γ)`. -/
@[expose] public def cornerConfSet {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Fin 3 → α) (γ : OpenCorner α) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ inOpenCorner γ (P i)

/-- A corner `γ` is canonical for `P` if every finite coordinate has a witness in `P`. -/
private def IsCanonCorner {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Fin 3 → α) (γ : OpenCorner α) : Prop :=
  ∀ (ax : Fin 3) (v : α), γ ax = (v : WithTop α) →
    ∃ i : Fin n, P i ax = v ∧ ∀ ax' : Fin 3, ax' ≠ ax → (P i ax' : WithTop α) < γ ax'

private lemma card_cornerDefSet_le_three {n : ℕ} {α : Type*} [LinearOrder α]
    {P : Fin n → Fin 3 → α} (hdist : CoordDistinct P) (γ : OpenCorner α) :
    (cornerDefSet P γ).card ≤ 3 := by
  classical
  have hsub : cornerDefSet P γ ⊆
      Finset.univ.biUnion fun ax : Fin 3 ↦
        Finset.univ.filter fun i : Fin n ↦ γ ax = (P i ax : WithTop α) := by
    intro i hi
    unfold cornerDefSet at hi
    rw [Finset.mem_filter] at hi
    obtain ⟨ax, hax, _⟩ := hi.2
    exact Finset.mem_biUnion.mpr
      ⟨ax, Finset.mem_univ ax, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hax⟩⟩
  calc (cornerDefSet P γ).card
      ≤ (Finset.univ.biUnion fun ax : Fin 3 ↦
          Finset.univ.filter fun i : Fin n ↦ γ ax = (P i ax : WithTop α)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ ax : Fin 3, (Finset.univ.filter fun i : Fin n ↦ γ ax = (P i ax : WithTop α)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ax : Fin 3, 1 := by
        apply Finset.sum_le_sum; intro ax _
        refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        by_contra hne
        have heq : (P i ax : WithTop α) = (P j ax : WithTop α) := hi'.symm.trans hj'
        exact hdist ax i j hne (WithTop.coe_injective heq)
    _ = 3 := by simp

private lemma disjoint_cornerDefSet_cornerConfSet {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Fin 3 → α) (γ : OpenCorner α) :
    Disjoint (cornerDefSet P γ) (cornerConfSet P γ) := by
  classical
  rw [Finset.disjoint_left]
  intro i hi_def hi_conf
  unfold cornerDefSet at hi_def
  obtain ⟨ax, hax, _⟩ := (Finset.mem_filter.mp hi_def).2
  have hlt := (Finset.mem_filter.mp hi_conf).2 ax
  rw [hax] at hlt
  exact lt_irrefl _ hlt

private lemma isMaxEmptyCorner_iff_canon {n : ℕ} {α : Type*} [LinearOrder α]
    {P : Fin n → Fin 3 → α} (hdist : CoordDistinct P) (R : Finset (Fin n)) (γ : OpenCorner α) :
    IsMaxEmptyCorner P R γ ↔
      IsCanonCorner P γ ∧ cornerDefSet P γ ⊆ R ∧ Disjoint (cornerConfSet P γ) R := by
  classical
  constructor
  · rintro ⟨hempty, htight⟩
    refine ⟨fun ax v hax ↦ ?_, ?_, ?_⟩
    · obtain ⟨i, _, hpi, hlt⟩ := htight ax v hax
      exact ⟨i, hpi, hlt⟩
    · intro i hi
      unfold cornerDefSet at hi
      obtain ⟨ax, hax, _⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hjR, hpj, _⟩ := htight ax (P i ax) hax
      by_cases hij : i = j
      · exact hij ▸ hjR
      · exact absurd hpj.symm (hdist ax i j hij)
    · rw [Finset.disjoint_left]
      intro i hi hiR
      exact hempty i hiR (Finset.mem_filter.mp hi).2
  · rintro ⟨hcanon, hdefR, hdisj⟩
    refine ⟨?_, ?_⟩
    · intro i hiR hin
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hin⟩) hiR
    · intro ax v hax
      obtain ⟨i, hpi, hlt⟩ := hcanon ax v hax
      have hi_def : i ∈ cornerDefSet P γ := by
        unfold cornerDefSet
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ax, ?_, hlt⟩
        rw [hax, hpi]
      exact ⟨i, hdefR hi_def, hpi, hlt⟩

/-- Every `R`-empty open corner `u` is dominated by some maximal `R`-empty corner `γ ∈ V_0(R)`. -/
public theorem exists_maxEmptyCorner_ge {n : ℕ} {α : Type*} [LinearOrder α]
    (P : Fin n → Fin 3 → α) (R : Finset (Fin n)) (u : OpenCorner α)
    (hu : ∀ i ∈ R, ¬ inOpenCorner u (P i)) :
    ∃ γ ∈ maxEmptyCorners P R, ∀ ax : Fin 3, u ax ≤ γ ax := by
  classical
  -- Step 1: push coordinate 0 up as far as possible avoiding `R`.
  let S0 : Finset (Fin n) := R.filter fun i ↦
    (P i 1 : WithTop α) < u 1 ∧ (P i 2 : WithTop α) < u 2
  let g0 : WithTop α :=
    if h : S0.Nonempty then ((S0.image fun i ↦ P i 0).min' (h.image _) : WithTop α) else ⊤
  have hu0_le : u 0 ≤ g0 := by
    dsimp only [g0]
    split_ifs with h
    · obtain ⟨i, hiS0, hmin⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (S0.image fun i ↦ P i 0) (h.image _))
      have hiR := (Finset.mem_filter.mp hiS0).1
      have hi12 := (Finset.mem_filter.mp hiS0).2
      rw [← hmin]
      by_contra hlt
      push Not at hlt
      refine hu i hiR fun ax ↦ ?_
      fin_cases ax
      · exact hlt
      · exact hi12.1
      · exact hi12.2
    · exact le_top
  -- Step 2: push coordinate 1 up given `g0`.
  let S1 : Finset (Fin n) := R.filter fun i ↦
    (P i 0 : WithTop α) < g0 ∧ (P i 2 : WithTop α) < u 2
  let g1 : WithTop α :=
    if h : S1.Nonempty then ((S1.image fun i ↦ P i 1).min' (h.image _) : WithTop α) else ⊤
  have hu1_le : u 1 ≤ g1 := by
    dsimp only [g1]
    split_ifs with h
    · obtain ⟨i, hiS1, hmin⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (S1.image fun i ↦ P i 1) (h.image _))
      have hiR := (Finset.mem_filter.mp hiS1).1
      have hi02 := (Finset.mem_filter.mp hiS1).2
      rw [← hmin]
      by_contra hlt
      push Not at hlt
      have hiS0 : i ∈ S0 := Finset.mem_filter.mpr ⟨hiR, hlt, hi02.2⟩
      have hne0 : S0.Nonempty := ⟨i, hiS0⟩
      have hg0_le : g0 ≤ (P i 0 : WithTop α) := by
        simp only [g0, hne0, ↓reduceDIte]
        exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiS0))
      exact not_lt_of_ge hg0_le hi02.1
    · exact le_top
  -- Step 3: push coordinate 2 up given `g0, g1`.
  let S2 : Finset (Fin n) := R.filter fun i ↦
    (P i 0 : WithTop α) < g0 ∧ (P i 1 : WithTop α) < g1
  let g2 : WithTop α :=
    if h : S2.Nonempty then ((S2.image fun i ↦ P i 2).min' (h.image _) : WithTop α) else ⊤
  have hu2_le : u 2 ≤ g2 := by
    dsimp only [g2]
    split_ifs with h
    · obtain ⟨i, hiS2, hmin⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (S2.image fun i ↦ P i 2) (h.image _))
      have hiR := (Finset.mem_filter.mp hiS2).1
      have hi01 := (Finset.mem_filter.mp hiS2).2
      rw [← hmin]
      by_contra hlt
      push Not at hlt
      have hiS1 : i ∈ S1 := Finset.mem_filter.mpr ⟨hiR, hi01.1, hlt⟩
      have hne1 : S1.Nonempty := ⟨i, hiS1⟩
      have hg1_le : g1 ≤ (P i 1 : WithTop α) := by
        simp only [g1, hne1, ↓reduceDIte]
        exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiS1))
      exact not_lt_of_ge hg1_le hi01.2
    · exact le_top
  let γ : OpenCorner α := ![g0, g1, g2]
  refine ⟨γ, (mem_maxEmptyCorners P R γ).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i hiR hin
    have h0 : (P i 0 : WithTop α) < g0 := hin 0
    have h1 : (P i 1 : WithTop α) < g1 := hin 1
    have h2 : (P i 2 : WithTop α) < g2 := hin 2
    have hiS2 : i ∈ S2 := Finset.mem_filter.mpr ⟨hiR, h0, h1⟩
    have hne2 : S2.Nonempty := ⟨i, hiS2⟩
    have hg2_le : g2 ≤ (P i 2 : WithTop α) := by
      simp only [g2, hne2, ↓reduceDIte]
      exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiS2))
    exact not_lt_of_ge hg2_le h2
  · intro ax v hax
    fin_cases ax
    · change g0 = (v : WithTop α) at hax
      by_cases hne0 : S0.Nonempty
      · simp only [g0, hne0, ↓reduceDIte] at hax
        have hv_eq := WithTop.coe_injective hax
        obtain ⟨i, hiS0, hpi⟩ :=
          Finset.mem_image.mp (hv_eq ▸ Finset.min'_mem (S0.image fun i ↦ P i 0) (hne0.image _))
        have hiR := (Finset.mem_filter.mp hiS0).1
        have hi12 := (Finset.mem_filter.mp hiS0).2
        refine ⟨i, hiR, hpi, fun ax' hne ↦ ?_⟩
        fin_cases ax'
        · exact absurd rfl hne
        · exact lt_of_lt_of_le hi12.1 hu1_le
        · exact lt_of_lt_of_le hi12.2 hu2_le
      · simp only [g0, hne0, ↓reduceDIte] at hax; cases hax
    · change g1 = (v : WithTop α) at hax
      by_cases hne1 : S1.Nonempty
      · simp only [g1, hne1, ↓reduceDIte] at hax
        have hv_eq := WithTop.coe_injective hax
        obtain ⟨i, hiS1, hpi⟩ :=
          Finset.mem_image.mp (hv_eq ▸ Finset.min'_mem (S1.image fun i ↦ P i 1) (hne1.image _))
        have hiR := (Finset.mem_filter.mp hiS1).1
        have hi02 := (Finset.mem_filter.mp hiS1).2
        refine ⟨i, hiR, hpi, fun ax' hne ↦ ?_⟩
        fin_cases ax'
        · exact hi02.1
        · exact absurd rfl hne
        · exact lt_of_lt_of_le hi02.2 hu2_le
      · simp only [g1, hne1, ↓reduceDIte] at hax; cases hax
    · change g2 = (v : WithTop α) at hax
      by_cases hne2 : S2.Nonempty
      · simp only [g2, hne2, ↓reduceDIte] at hax
        have hv_eq := WithTop.coe_injective hax
        obtain ⟨i, hiS2, hpi⟩ :=
          Finset.mem_image.mp (hv_eq ▸ Finset.min'_mem (S2.image fun i ↦ P i 2) (hne2.image _))
        have hiR := (Finset.mem_filter.mp hiS2).1
        have hi01 := (Finset.mem_filter.mp hiS2).2
        refine ⟨i, hiR, hpi, fun ax' hne ↦ ?_⟩
        fin_cases ax'
        · exact hi01.1
        · exact hi01.2
        · exact absurd rfl hne
      · simp only [g2, hne2, ↓reduceDIte] at hax; cases hax
  · intro ax
    fin_cases ax
    · exact hu0_le
    · exact hu1_le
    · exact hu2_le

/-- Exact linear upper bound `|V_0(R)| ≤ 2 * |R| + 1` for coordinate-distinct 3D points `P`,
proved by removing the point `p* ∈ R` of maximum `z`-coordinate. -/
public theorem card_maxEmptyCorners_le {n : ℕ} {α : Type*} [LinearOrder α]
    {P : Fin n → Fin 3 → α} (hdist : CoordDistinct P) (R : Finset (Fin n)) :
    (maxEmptyCorners P R).card ≤ 2 * R.card + 1 := by
  classical
  induction hk : R.card using Nat.strong_induction_on generalizing R with
  | ind k ih =>
    by_cases hR : R.Nonempty
    · -- Pick `p* ∈ R` maximizing `P i 2`.
      obtain ⟨pstar, hpstarR, hpstar_max⟩ :=
        Finset.exists_max_image R (fun i ↦ P i 2) hR
      let R' : Finset (Fin n) := R.erase pstar
      have hcard' : R'.card < k := by
        rw [← hk]; exact Finset.card_erase_lt_of_mem hpstarR
      have hih := ih R'.card hcard' R' rfl
      have hcard_eq : R.card = R'.card + 1 := (Finset.card_erase_add_one hpstarR).symm
      -- Partition `V_0(R)` into four pieces according to which coordinate `p*` witnesses.
      let V := maxEmptyCorners P R
      let V' := maxEmptyCorners P R'
      let C1 := V.filter fun γ ↦ γ ∈ V'
      let C2 := V.filter fun γ ↦ γ 2 = (P pstar 2 : WithTop α)
      let C30 := V.filter fun γ ↦ γ 0 = (P pstar 0 : WithTop α)
      let C31 := V.filter fun γ ↦ γ 1 = (P pstar 1 : WithTop α)
      -- Every `γ ∈ V` belongs to `C1 ∪ C2 ∪ C30 ∪ C31`.
      have hcov : V ⊆ C1 ∪ C2 ∪ C30 ∪ C31 := by
        intro γ hγ
        have hγV := (mem_maxEmptyCorners P R γ).mp hγ
        by_cases h2 : γ 2 = (P pstar 2 : WithTop α)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)))
        · by_cases h0 : γ 0 = (P pstar 0 : WithTop α)
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h0⟩))
          · by_cases h1 : γ 1 = (P pstar 1 : WithTop α)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
            · have hγV' : γ ∈ V' := by
                rw [mem_maxEmptyCorners]
                refine ⟨fun i hiR' ↦ hγV.1 i (Finset.mem_of_mem_erase hiR'), ?_⟩
                intro ax v hax
                obtain ⟨i, hiR, hpi, hlt⟩ := hγV.2 ax v hax
                refine ⟨i, Finset.mem_erase.mpr ⟨?_, hiR⟩, hpi, hlt⟩
                intro hip; subst hip
                rcases (show ax = 0 ∨ ax = 1 ∨ ax = 2 by fin_cases ax <;> decide) with
                  rfl | rfl | rfl
                · exact h0 (by rw [hax, hpi])
                · exact h1 (by rw [hax, hpi])
                · exact h2 (by rw [hax, hpi])
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hγV'⟩)))
      -- Map `C2` injectively into `V' \ V` via `γ ↦ Function.update γ 2 ⊤`.
      let liftZ : OpenCorner α → OpenCorner α := fun γ ↦ Function.update γ 2 ⊤
      have hC2_map : C2.image liftZ ⊆ V' \ V := by
        intro γ' hγ'
        obtain ⟨γ, hγC2, rfl⟩ := Finset.mem_image.mp hγ'
        have hγV := (mem_maxEmptyCorners P R γ).mp (Finset.mem_filter.mp hγC2).1
        have hγ2 : γ 2 = (P pstar 2 : WithTop α) := (Finset.mem_filter.mp hγC2).2
        obtain ⟨jstar, hjR, hjp, hlt_star⟩ := hγV.2 2 (P pstar 2) hγ2
        have hj_eq : jstar = pstar := by
          by_contra hne; exact hdist 2 jstar pstar hne hjp
        subst jstar
        rw [Finset.mem_sdiff]
        refine ⟨(mem_maxEmptyCorners P R' _).mpr ⟨?_, ?_⟩, ?_⟩
        · intro i hiR' hin
          have hiR := Finset.mem_of_mem_erase hiR'
          have hi_ne : i ≠ pstar := (Finset.mem_erase.mp hiR').1
          have hi2_lt : P i 2 < P pstar 2 :=
            lt_of_le_of_ne (hpstar_max i hiR) (hdist 2 i pstar hi_ne)
          refine hγV.1 i hiR fun ax ↦ ?_
          rcases (show ax = 0 ∨ ax = 1 ∨ ax = 2 by fin_cases ax <;> decide) with rfl | rfl | rfl
          · simpa [liftZ] using hin 0
          · simpa [liftZ] using hin 1
          · rw [hγ2]; exact WithTop.coe_lt_coe.mpr hi2_lt
        · intro ax v hax
          fin_cases ax
          · change γ 0 = (v : WithTop α) at hax
            obtain ⟨i, hiR, hpi, hlt⟩ := hγV.2 0 v hax
            have hi_ne : i ≠ pstar := by
              intro hip; subst hip
              have hlt2 := hlt 2 (by decide)
              rw [hγ2] at hlt2; exact lt_irrefl _ hlt2
            refine ⟨i, Finset.mem_erase.mpr ⟨hi_ne, hiR⟩, hpi, fun ax' hne ↦ ?_⟩
            fin_cases ax'
            · exact absurd rfl hne
            · simpa [liftZ] using hlt 1 (by decide)
            · simp [liftZ]
          · change γ 1 = (v : WithTop α) at hax
            obtain ⟨i, hiR, hpi, hlt⟩ := hγV.2 1 v hax
            have hi_ne : i ≠ pstar := by
              intro hip; subst hip
              have hlt2 := hlt 2 (by decide)
              rw [hγ2] at hlt2; exact lt_irrefl _ hlt2
            refine ⟨i, Finset.mem_erase.mpr ⟨hi_ne, hiR⟩, hpi, fun ax' hne ↦ ?_⟩
            fin_cases ax'
            · simpa [liftZ] using hlt 0 (by decide)
            · exact absurd rfl hne
            · simp [liftZ]
          · simp [liftZ] at hax
        · intro hmemV
          have hempty := ((mem_maxEmptyCorners P R _).mp hmemV).1 pstar hpstarR
          refine hempty fun ax ↦ ?_
          fin_cases ax
          · simpa [liftZ] using hlt_star 0 (by decide)
          · simpa [liftZ] using hlt_star 1 (by decide)
          · simp [liftZ]
      have hC2_inj : Set.InjOn liftZ (C2 : Set (OpenCorner α)) := by
        intro γ₁ hγ₁ γ₂ hγ₂ heq
        have h1 : γ₁ 2 = (P pstar 2 : WithTop α) := (Finset.mem_filter.mp hγ₁).2
        have h2 : γ₂ 2 = (P pstar 2 : WithTop α) := (Finset.mem_filter.mp hγ₂).2
        ext ax
        fin_cases ax
        · simpa [liftZ] using congrFun heq 0
        · simpa [liftZ] using congrFun heq 1
        · exact h1.trans h2.symm
      have hC1_le : C1.card + C2.card ≤ V'.card := by
        have hC2_eq : C2.card = (C2.image liftZ).card := (Finset.card_image_of_injOn hC2_inj).symm
        have hdisj : Disjoint C1 (C2.image liftZ) := by
          rw [Finset.disjoint_left]
          intro γ hγ1 hγ2
          exact (Finset.mem_sdiff.mp (hC2_map hγ2)).2 (Finset.mem_filter.mp hγ1).1
        have hsub : C1 ∪ C2.image liftZ ⊆ V' := by
          intro γ hγ
          rcases Finset.mem_union.mp hγ with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · exact (Finset.mem_sdiff.mp (hC2_map h2)).1
        rw [hC2_eq, ← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      -- `C30` has at most 1 element (trichotomy on coordinate 1).
      have hC30_le : C30.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_
        have hV1 := (mem_maxEmptyCorners P R γ₁).mp (Finset.mem_filter.mp hγ₁).1
        have hV2 := (mem_maxEmptyCorners P R γ₂).mp (Finset.mem_filter.mp hγ₂).1
        have h10 : γ₁ 0 = (P pstar 0 : WithTop α) := (Finset.mem_filter.mp hγ₁).2
        have h20 : γ₂ 0 = (P pstar 0 : WithTop α) := (Finset.mem_filter.mp hγ₂).2
        have htop2 : ∀ γ, IsMaxEmptyCorner P R γ → γ 0 = (P pstar 0 : WithTop α) → γ 2 = ⊤ := by
          intro γ hV h0
          obtain ⟨j, _, hjp, hlt⟩ := hV.2 0 (P pstar 0) h0
          have hj_eq : j = pstar := by
            by_contra hne; exact hdist 0 j pstar hne hjp
          subst hj_eq
          cases h2 : γ 2 with
          | top => rfl
          | coe v =>
            obtain ⟨i, hiR, hpi, _⟩ := hV.2 2 v h2
            have hlt2 := hlt 2 (by decide)
            rw [h2, ← hpi] at hlt2
            exact absurd (WithTop.coe_lt_coe.mp hlt2) (not_lt_of_ge (hpstar_max i hiR))
        have h12 : γ₁ 2 = ⊤ := htop2 γ₁ hV1 h10
        have h22 : γ₂ 2 = ⊤ := htop2 γ₂ hV2 h20
        have h11_eq : γ₁ 1 = γ₂ 1 := by
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            cases h21 : γ₂ 1 with
            | top => rw [h21] at hgt; exact not_top_lt hgt
            | coe v =>
              obtain ⟨i, hiR, hpi, hlt⟩ := hV2.2 1 v h21
              refine hV1.1 i hiR fun ax ↦ ?_
              rcases (show ax = 0 ∨ ax = 1 ∨ ax = 2 by fin_cases ax <;> decide) with
                rfl | rfl | rfl
              · rw [h10, ← h20]; exact hlt 0 (by decide)
              · rw [hpi]; exact h21 ▸ hgt
              · rw [h12]; exact WithTop.coe_lt_top _
          · by_contra hgt; push Not at hgt
            cases h11 : γ₁ 1 with
            | top => rw [h11] at hgt; exact not_top_lt hgt
            | coe v =>
              obtain ⟨i, hiR, hpi, hlt⟩ := hV1.2 1 v h11
              refine hV2.1 i hiR fun ax ↦ ?_
              rcases (show ax = 0 ∨ ax = 1 ∨ ax = 2 by fin_cases ax <;> decide) with
                rfl | rfl | rfl
              · rw [h20, ← h10]; exact hlt 0 (by decide)
              · rw [hpi]; exact h11 ▸ hgt
              · rw [h22]; exact WithTop.coe_lt_top _
        ext ax
        fin_cases ax
        · exact h10.trans h20.symm
        · exact h11_eq
        · exact h12.trans h22.symm
      -- `C31` has at most 1 element (trichotomy on coordinate 0).
      have hC31_le : C31.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_
        have hV1 := (mem_maxEmptyCorners P R γ₁).mp (Finset.mem_filter.mp hγ₁).1
        have hV2 := (mem_maxEmptyCorners P R γ₂).mp (Finset.mem_filter.mp hγ₂).1
        have h11 : γ₁ 1 = (P pstar 1 : WithTop α) := (Finset.mem_filter.mp hγ₁).2
        have h21 : γ₂ 1 = (P pstar 1 : WithTop α) := (Finset.mem_filter.mp hγ₂).2
        have htop2 : ∀ γ, IsMaxEmptyCorner P R γ → γ 1 = (P pstar 1 : WithTop α) → γ 2 = ⊤ := by
          intro γ hV h1
          obtain ⟨j, _, hjp, hlt⟩ := hV.2 1 (P pstar 1) h1
          have hj_eq : j = pstar := by
            by_contra hne; exact hdist 1 j pstar hne hjp
          subst hj_eq
          cases h2 : γ 2 with
          | top => rfl
          | coe v =>
            obtain ⟨i, hiR, hpi, _⟩ := hV.2 2 v h2
            have hlt2 := hlt 2 (by decide)
            rw [h2, ← hpi] at hlt2
            exact absurd (WithTop.coe_lt_coe.mp hlt2) (not_lt_of_ge (hpstar_max i hiR))
        have h12 : γ₁ 2 = ⊤ := htop2 γ₁ hV1 h11
        have h22 : γ₂ 2 = ⊤ := htop2 γ₂ hV2 h21
        have h10_eq : γ₁ 0 = γ₂ 0 := by
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            cases h20 : γ₂ 0 with
            | top => rw [h20] at hgt; exact not_top_lt hgt
            | coe v =>
              obtain ⟨i, hiR, hpi, hlt⟩ := hV2.2 0 v h20
              refine hV1.1 i hiR fun ax ↦ ?_
              rcases (show ax = 0 ∨ ax = 1 ∨ ax = 2 by fin_cases ax <;> decide) with
                rfl | rfl | rfl
              · rw [hpi]; exact h20 ▸ hgt
              · rw [h11, ← h21]; exact hlt 1 (by decide)
              · rw [h12]; exact WithTop.coe_lt_top _
          · by_contra hgt; push Not at hgt
            cases h10 : γ₁ 0 with
            | top => rw [h10] at hgt; exact not_top_lt hgt
            | coe v =>
              obtain ⟨i, hiR, hpi, hlt⟩ := hV1.2 0 v h10
              refine hV2.1 i hiR fun ax ↦ ?_
              rcases (show ax = 0 ∨ ax = 1 ∨ ax = 2 by fin_cases ax <;> decide) with
                rfl | rfl | rfl
              · rw [hpi]; exact h10 ▸ hgt
              · rw [h21, ← h11]; exact hlt 1 (by decide)
              · rw [h22]; exact WithTop.coe_lt_top _
        ext ax
        fin_cases ax
        · exact h10_eq
        · exact h11.trans h21.symm
        · exact h12.trans h22.symm
      have htot : V.card ≤ C1.card + C2.card + C30.card + C31.card := by
        calc V.card
            ≤ (C1 ∪ C2 ∪ C30 ∪ C31).card := Finset.card_le_card hcov
          _ ≤ (C1 ∪ C2 ∪ C30).card + C31.card := Finset.card_union_le _ _
          _ ≤ (C1 ∪ C2).card + C30.card + C31.card := by
              have := Finset.card_union_le (C1 ∪ C2) C30; omega
          _ ≤ C1.card + C2.card + C30.card + C31.card := by
              have := Finset.card_union_le C1 C2; omega
      dsimp only [V, V'] at htot hC1_le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      subst hR
      rw [← hk, Finset.card_empty, mul_zero, zero_add]
      refine Finset.card_le_one.mpr fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_
      have h1 := ((mem_maxEmptyCorners P ∅ γ₁).mp hγ₁).2
      have h2 := ((mem_maxEmptyCorners P ∅ γ₂).mp hγ₂).2
      ext ax
      cases ha1 : γ₁ ax with
      | coe v => obtain ⟨i, hi, _⟩ := h1 ax v ha1; exact absurd hi (Finset.notMem_empty i)
      | top =>
        cases ha2 : γ₂ ax with
        | coe v => obtain ⟨i, hi, _⟩ := h2 ax v ha2; exact absurd hi (Finset.notMem_empty i)
        | top => rfl

/-! ### Part 2: Finite Bernoulli powerset algebra and Clarkson–Shor expectation bound -/

/-- Exact Bernoulli probability weight `p^{|R|} (1 - p)^{|U| - |R|}` for `R ⊆ U`. -/
@[expose] public def bernoulliWeight {ι : Type*} (p : ℝ) (U R : Finset ι) : ℝ :=
  p ^ R.card * (1 - p) ^ (U.card - R.card)

/-- Explicit product formula for `bernoulliWeight`. -/
public theorem bernoulliWeight_eq_mul {ι : Type*} (p : ℝ) (U R : Finset ι) :
    bernoulliWeight p U R = p ^ R.card * (1 - p) ^ (U.card - R.card) := rfl

public theorem bernoulliWeight_nonneg {ι : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U R : Finset ι) : 0 ≤ bernoulliWeight p U R :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- Bernoulli weights over `U.powerset` sum to `1`. -/
public theorem sum_bernoulliWeight_eq_one {ι : Type*} (p : ℝ) (U : Finset ι) :
    ∑ R ∈ U.powerset, bernoulliWeight p U R = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [bernoulliWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ R ∈ s.powerset, bernoulliWeight p (insert a s) R =
          (1 - p) * ∑ R ∈ s.powerset, bernoulliWeight p s R := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro R hR
        have hcardR : R.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hR)
        dsimp only [bernoulliWeight]
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hcardR, pow_succ]
        ring
      have h2 : ∑ R ∈ s.powerset.image (insert a), bernoulliWeight p (insert a s) R =
          p * ∑ R ∈ s.powerset, bernoulliWeight p s R := by
        rw [Finset.sum_image, Finset.mul_sum]
        · apply Finset.sum_congr rfl; intro R hR
          have haR : a ∉ R := fun h ↦ ha (Finset.mem_powerset.mp hR h)
          dsimp only [bernoulliWeight]
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haR,
            Nat.add_sub_add_right, pow_succ]
          ring
        · intro R₁ hR₁ R₂ hR₂ heq
          have ha1 : a ∉ R₁ := fun h ↦ ha (Finset.mem_powerset.mp hR₁ h)
          have ha2 : a ∉ R₂ := fun h ↦ ha (Finset.mem_powerset.mp hR₂ h)
          have := congrArg (fun t ↦ t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro R hR1 hR2
      obtain ⟨R', _, rfl⟩ := Finset.mem_image.mp hR2
      exact ha (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))

public theorem sum_bernoulliWeight_filter_eq {ι : Type*} [DecidableEq ι] (p : ℝ)
    (U A B : Finset ι) (hAU : A ⊆ U) (hBU : B ⊆ U) (hAB : Disjoint A B) :
    ∑ R ∈ U.powerset.filter (fun R ↦ A ⊆ R ∧ Disjoint B R), bernoulliWeight p U R =
      p ^ A.card * (1 - p) ^ B.card := by
  let W : Finset ι := U \ (A ∪ B)
  have hsubAB : A ∪ B ⊆ U := Finset.union_subset hAU hBU
  have hcardW : W.card + A.card + B.card = U.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsubAB
    have h2 := Finset.card_union_of_disjoint hAB
    dsimp only [W] at *; omega
  have hbij :
      ∑ R ∈ U.powerset.filter (fun R ↦ A ⊆ R ∧ Disjoint B R), bernoulliWeight p U R =
      ∑ T ∈ W.powerset, bernoulliWeight p U (A ∪ T) := by
    symm
    refine Finset.sum_nbij (fun T ↦ A ∪ T) ?_ ?_ ?_ ?_
    · intro T hT
      have hTW : T ⊆ W := Finset.mem_powerset.mp hT
      have hTU : T ⊆ U := hTW.trans Finset.sdiff_subset
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hAU hTU),
        Finset.subset_union_left, Finset.disjoint_union_right.mpr ⟨hAB.symm, ?_⟩⟩
      rw [Finset.disjoint_left]
      intro x hxB hxT
      exact (Finset.mem_sdiff.mp (hTW hxT)).2 (Finset.mem_union_right A hxB)
    · intro T₁ hT₁ T₂ hT₂ heq
      have hd1 : Disjoint A T₁ := by
        rw [Finset.disjoint_left]; intro x hxA hxT
        exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hxT)).2 (Finset.mem_union_left B hxA)
      have hd2 : Disjoint A T₂ := by
        rw [Finset.disjoint_left]; intro x hxA hxT
        exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hxT)).2 (Finset.mem_union_left B hxA)
      dsimp only at heq
      ext x
      constructor
      · intro hx
        have hmem : x ∈ A ∪ T₂ := heq ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hmem with hxA | hx2
        · exact absurd hx (Finset.disjoint_left.mp hd1 hxA)
        · exact hx2
      · intro hx
        have hmem : x ∈ A ∪ T₁ := heq.symm ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hmem with hxA | hx1
        · exact absurd hx (Finset.disjoint_left.mp hd2 hxA)
        · exact hx1
    · intro R hR
      obtain ⟨hRU, hAR, hBR⟩ := Finset.mem_filter.mp hR
      have hRU' := Finset.mem_powerset.mp hRU
      refine ⟨R \ A, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hAR⟩
      intro x hx
      obtain ⟨hxR, hxA⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨hRU' hxR, fun hxAB ↦ ?_⟩
      rcases Finset.mem_union.mp hxAB with h1 | h2
      · exact hxA h1
      · exact Finset.disjoint_left.mp hBR h2 hxR
    · intro _ _; rfl
  rw [hbij]
  have hterm : ∀ T ∈ W.powerset,
      bernoulliWeight p U (A ∪ T) =
        (p ^ A.card * (1 - p) ^ B.card) * bernoulliWeight p W T := by
    intro T hT
    have hTW : T ⊆ W := Finset.mem_powerset.mp hT
    have hcardT : T.card ≤ W.card := Finset.card_le_card hTW
    have hdAT : Disjoint A T := by
      rw [Finset.disjoint_left]; intro x hxA hxT
      exact (Finset.mem_sdiff.mp (hTW hxT)).2 (Finset.mem_union_left B hxA)
    have hcardAT : (A ∪ T).card = A.card + T.card := Finset.card_union_of_disjoint hdAT
    have hsub_eq : U.card - (A ∪ T).card = B.card + (W.card - T.card) := by omega
    dsimp only [bernoulliWeight]
    rw [hsub_eq, hcardAT, pow_add, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernoulliWeight_eq_one, mul_one]

/-- Expected cardinality of a `Bernoulli(p)` subset of `U` is `p * |U|`. -/
public theorem sum_bernoulliWeight_card_eq {ι : Type*} (p : ℝ) (U : Finset ι) :
    ∑ R ∈ U.powerset, bernoulliWeight p U R * (R.card : ℝ) = p * (U.card : ℝ) := by
  classical
  calc ∑ R ∈ U.powerset, bernoulliWeight p U R * (R.card : ℝ)
      = ∑ R ∈ U.powerset, ∑ _x ∈ R, bernoulliWeight p U R := by
        apply Finset.sum_congr rfl; intro R _
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ x ∈ U, ∑ R ∈ U.powerset.filter (fun R ↦ {x} ⊆ R ∧ Disjoint ∅ R),
          bernoulliWeight p U R := by
        refine Finset.sum_comm' fun R x ↦ ?_
        simp only [Finset.mem_powerset, Finset.mem_filter, Finset.singleton_subset_iff,
          Finset.disjoint_empty_left, and_true]
        exact ⟨fun ⟨hRU, hxR⟩ ↦ ⟨⟨hRU, hxR⟩, hRU hxR⟩, fun ⟨⟨hRU, hxR⟩, _⟩ ↦ ⟨hRU, hxR⟩⟩
    _ = ∑ _x ∈ U, p := by
        apply Finset.sum_congr rfl; intro x hx
        have h := sum_bernoulliWeight_filter_eq p U {x} ∅
          (Finset.singleton_subset_iff.mpr hx) (Finset.empty_subset U)
          (Finset.disjoint_empty_right _)
        simpa using h
    _ = p * (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Elementary decay inequality: `u^3 * exp (-u / 4) ≤ 384` for all `u ≥ 0`. -/
private lemma cube_mul_exp_neg_div_four_le {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 * Real.exp (-(u / 4)) ≤ 384 := by
  have h1 : (u / 4) ^ 3 / 6 ≤ Real.exp (u / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u / 4 by linarith) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hnn0 : 0 ≤ (u / 4) ^ 0 / 1 := by positivity
    have hnn1 : 0 ≤ (u / 4) ^ 1 / 1 := by positivity
    have hnn2 : 0 ≤ (u / 4) ^ 2 / 2 := by positivity
    norm_num at hsum ⊢
    linarith
  have hexp_pos : 0 < Real.exp (u / 4) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  nlinarith

/-- Clarkson–Shor cubic-moment bound on `V_0(R)`: for `p = 1 / (2 * r)` (`r ≥ 1`),
`𝔼_p [∑_{γ ∈ V_0(R)} (1 + (|conf(γ)| / r)^3)] ≤ 3074 * (n / (2 * r) + 1)`. -/
public theorem expected_cube_V0_le {n r : ℕ} {α : Type*} [LinearOrder α]
    {P : Fin n → Fin 3 → α} (hdist : CoordDistinct P) (hr : 1 ≤ r) :
    let p : ℝ := 1 / (2 * (r : ℝ))
    ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset,
      bernoulliWeight p Finset.univ R *
        (∑ γ ∈ maxEmptyCorners P R,
          ((1 : ℝ) + ((cornerConfSet P γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3)) ≤
      3074 * ((n : ℝ) / (2 * (r : ℝ)) + 1) := by
  classical
  let p : ℝ := 1 / (2 * (r : ℝ))
  let q : ℝ := p / 2
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith
  -- Exchange sums over `R` and `γ ∈ allCandCorners P`.
  let U : Finset (Fin n) := Finset.univ
  have hswap : ∀ (f : OpenCorner α → ℝ) (prob : ℝ),
      ∑ R ∈ U.powerset, bernoulliWeight prob U R * (∑ γ ∈ maxEmptyCorners P R, f γ) =
      ∑ γ ∈ (allCandCorners P).filter (IsCanonCorner P),
        f γ * (prob ^ (cornerDefSet P γ).card * (1 - prob) ^ (cornerConfSet P γ).card) := by
    intro f prob
    calc ∑ R ∈ U.powerset, bernoulliWeight prob U R * (∑ γ ∈ maxEmptyCorners P R, f γ)
        = ∑ R ∈ U.powerset, ∑ γ ∈ maxEmptyCorners P R, bernoulliWeight prob U R * f γ := by
          apply Finset.sum_congr rfl; intro R _; rw [Finset.mul_sum]
      _ = ∑ γ ∈ (allCandCorners P).filter (IsCanonCorner P),
            ∑ R ∈ U.powerset.filter (fun R ↦
                cornerDefSet P γ ⊆ R ∧ Disjoint (cornerConfSet P γ) R),
              bernoulliWeight prob U R * f γ := by
          refine Finset.sum_comm' fun R γ ↦ ?_
          simp only [Finset.mem_powerset, Finset.mem_filter, mem_maxEmptyCorners,
            isMaxEmptyCorner_iff_canon hdist]
          constructor
          · rintro ⟨hRU, hcan, hdef, hdisj⟩
            have hcand : γ ∈ allCandCorners P := by
              rw [mem_allCandCorners]
              intro ax
              cases hax : γ ax with
              | top => exact Or.inl rfl
              | coe v =>
                obtain ⟨i, hpi, _⟩ := hcan ax v hax
                exact Or.inr ⟨i, by rw [hpi]⟩
            exact ⟨⟨hRU, hdef, hdisj⟩, hcand, hcan⟩
          · rintro ⟨⟨hRU, hdef, hdisj⟩, _, hcan⟩
            exact ⟨hRU, hcan, hdef, hdisj⟩
      _ = ∑ γ ∈ (allCandCorners P).filter (IsCanonCorner P),
            f γ * (prob ^ (cornerDefSet P γ).card * (1 - prob) ^ (cornerConfSet P γ).card) := by
          apply Finset.sum_congr rfl; intro γ _
          rw [← Finset.sum_mul, mul_comm]
          congr 1
          exact sum_bernoulliWeight_filter_eq prob U (cornerDefSet P γ) (cornerConfSet P γ)
            (Finset.subset_univ _) (Finset.subset_univ _)
            (disjoint_cornerDefSet_cornerConfSet P γ)
  -- Pointwise ratio bound on every canonical corner `γ`.
  have hpointwise : ∀ γ ∈ (allCandCorners P).filter (IsCanonCorner P),
      (((cornerConfSet P γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3) *
        (p ^ (cornerDefSet P γ).card * (1 - p) ^ (cornerConfSet P γ).card) ≤
      3072 * (q ^ (cornerDefSet P γ).card * (1 - q) ^ (cornerConfSet P γ).card) := by
    intro γ _
    let d := (cornerDefSet P γ).card
    let t := (cornerConfSet P γ).card
    have hd3 : d ≤ 3 := card_cornerDefSet_le_three hdist γ
    have hp_eq : p ^ d = (2 : ℝ) ^ d * q ^ d := by
      have : p = 2 * q := by dsimp only [q]; ring
      rw [this, mul_pow]
    have h2d : (2 : ℝ) ^ d ≤ 8 := by
      calc (2 : ℝ) ^ d ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hd3
        _ = 8 := by norm_num
    have hratio : 1 - p ≤ (1 - q) * (1 - q) := by
      dsimp only [q]; nlinarith
    have hpow_ratio : (1 - p) ^ t ≤ (1 - q) ^ t * (1 - q) ^ t := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hratio t
    have hexp_le : (1 - q) ^ t ≤ Real.exp (-((t : ℝ) / (r : ℝ) / 4)) := by
      have h1 : 1 - q ≤ Real.exp (-q) := by
        have := Real.add_one_le_exp (-q); linarith
      calc (1 - q) ^ t ≤ (Real.exp (-q)) ^ t := pow_le_pow_left₀ (by linarith) h1 t
        _ = Real.exp ((t : ℝ) * (-q)) := (Real.exp_nat_mul (-q) t).symm
        _ = Real.exp (-((t : ℝ) / (r : ℝ) / 4)) := by
            congr 1; dsimp only [q, p]; field_simp; ring
    have hcube := cube_mul_exp_neg_div_four_le (u := (t : ℝ) / (r : ℝ)) (by positivity)
    have hdiv_pow : ((t : ℝ) / (r : ℝ)) ^ 3 = (t : ℝ) ^ 3 / (r : ℝ) ^ 3 := div_pow _ _ 3
    rw [hdiv_pow] at hcube
    have hq_pow_nn : 0 ≤ q ^ d := pow_nonneg hq0 d
    have h1q_pow_nn : 0 ≤ (1 - q) ^ t := pow_nonneg (by linarith) t
    calc ((t : ℝ) ^ 3 / (r : ℝ) ^ 3) * (p ^ d * (1 - p) ^ t)
        = (2 : ℝ) ^ d * (((t : ℝ) ^ 3 / (r : ℝ) ^ 3) * (1 - p) ^ t) * q ^ d := by
          rw [hp_eq]; ring
      _ ≤ 8 * (((t : ℝ) ^ 3 / (r : ℝ) ^ 3) * ((1 - q) ^ t * (1 - q) ^ t)) * q ^ d := by
          have h1mp_nn : 0 ≤ 1 - p := by linarith
          have hinner : ((t : ℝ) ^ 3 / (r : ℝ) ^ 3) * (1 - p) ^ t ≤
              ((t : ℝ) ^ 3 / (r : ℝ) ^ 3) * ((1 - q) ^ t * (1 - q) ^ t) :=
            mul_le_mul_of_nonneg_left hpow_ratio (by positivity)
          have h8 := mul_le_mul h2d hinner (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_right h8 hq_pow_nn
      _ = 8 * (((t : ℝ) ^ 3 / (r : ℝ) ^ 3) * (1 - q) ^ t) * (q ^ d * (1 - q) ^ t) := by ring
      _ ≤ 8 * (((t : ℝ) ^ 3 / (r : ℝ) ^ 3) * Real.exp (-((t : ℝ) / (r : ℝ) / 4))) *
            (q ^ d * (1 - q) ^ t) := by
          have h1 := mul_le_mul_of_nonneg_left hexp_le
            (by positivity : 0 ≤ (t : ℝ) ^ 3 / (r : ℝ) ^ 3)
          have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
          exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hq_pow_nn h1q_pow_nn)
      _ ≤ 8 * 384 * (q ^ d * (1 - q) ^ t) := by
          have h1 := mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 8)
          exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hq_pow_nn h1q_pow_nn)
      _ = 3072 * (q ^ d * (1 - q) ^ t) := by norm_num
  -- Bound `𝔼_prob [|V_0(R)|] ≤ 2 * prob * n + 1`.
  have hEV0 : ∀ prob : ℝ, 0 ≤ prob → prob ≤ 1 →
      ∑ R ∈ U.powerset, bernoulliWeight prob U R * ((maxEmptyCorners P R).card : ℝ) ≤
        2 * prob * (n : ℝ) + 1 := by
    intro prob hpr0 hpr1
    calc ∑ R ∈ U.powerset, bernoulliWeight prob U R * ((maxEmptyCorners P R).card : ℝ)
        ≤ ∑ R ∈ U.powerset, bernoulliWeight prob U R * (2 * (R.card : ℝ) + 1) := by
          apply Finset.sum_le_sum; intro R _
          refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg hpr0 hpr1 U R)
          exact_mod_cast card_maxEmptyCorners_le hdist R
      _ = 2 * (∑ R ∈ U.powerset, bernoulliWeight prob U R * (R.card : ℝ)) +
            ∑ R ∈ U.powerset, bernoulliWeight prob U R := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro R _; ring
      _ = 2 * (prob * (n : ℝ)) + 1 := by
          rw [sum_bernoulliWeight_card_eq, sum_bernoulliWeight_eq_one]
          simp [U, Fintype.card_fin]
      _ = 2 * prob * (n : ℝ) + 1 := by ring
  -- Combine the `1` term (at `p`) and the cubic term (via `q = p / 2`).
  have hsplit :
      ∑ R ∈ U.powerset, bernoulliWeight p U R *
        (∑ γ ∈ maxEmptyCorners P R,
          ((1 : ℝ) + ((cornerConfSet P γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3)) =
      (∑ R ∈ U.powerset, bernoulliWeight p U R * ((maxEmptyCorners P R).card : ℝ)) +
      (∑ R ∈ U.powerset, bernoulliWeight p U R *
        (∑ γ ∈ maxEmptyCorners P R, ((cornerConfSet P γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro R _
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add]
  dsimp only
  change ∑ R ∈ U.powerset, bernoulliWeight p U R *
      (∑ γ ∈ maxEmptyCorners P R,
        ((1 : ℝ) + ((cornerConfSet P γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3)) ≤ _
  rw [hsplit]
  have hterm1 : ∑ R ∈ U.powerset, bernoulliWeight p U R * ((maxEmptyCorners P R).card : ℝ) ≤
      2 * p * (n : ℝ) + 1 := hEV0 p hp0 (by linarith)
  have hterm2 : ∑ R ∈ U.powerset, bernoulliWeight p U R *
      (∑ γ ∈ maxEmptyCorners P R, ((cornerConfSet P γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3) ≤
      3072 * (2 * q * (n : ℝ) + 1) := by
    rw [hswap (fun γ ↦ ((cornerConfSet P γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3) p]
    calc ∑ γ ∈ (allCandCorners P).filter (IsCanonCorner P),
            (((cornerConfSet P γ).card : ℝ) ^ 3 / (r : ℝ) ^ 3) *
              (p ^ (cornerDefSet P γ).card * (1 - p) ^ (cornerConfSet P γ).card)
        ≤ ∑ γ ∈ (allCandCorners P).filter (IsCanonCorner P),
            3072 * (q ^ (cornerDefSet P γ).card * (1 - q) ^ (cornerConfSet P γ).card) :=
          Finset.sum_le_sum hpointwise
      _ = 3072 * ∑ γ ∈ (allCandCorners P).filter (IsCanonCorner P),
            (1 : ℝ) * (q ^ (cornerDefSet P γ).card * (1 - q) ^ (cornerConfSet P γ).card) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _; ring
      _ = 3072 * ∑ R ∈ U.powerset, bernoulliWeight q U R * ((maxEmptyCorners P R).card : ℝ) := by
          rw [← hswap (fun _ ↦ (1 : ℝ)) q]
          congr 1; apply Finset.sum_congr rfl; intro R _
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 3072 * (2 * q * (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (hEV0 q hq0 hq1) (by norm_num)
  have h2pn : 2 * p * (n : ℝ) = 2 * ((n : ℝ) / (2 * (r : ℝ))) := by
    dsimp only [p]; field_simp
  have h2qn : 2 * q * (n : ℝ) = (n : ℝ) / (2 * (r : ℝ)) := by dsimp only [q, p]; field_simp
  have hnn : 0 ≤ (n : ℝ) / (2 * (r : ℝ)) := by positivity
  linarith

end Papers.arxiv_2603_11898
