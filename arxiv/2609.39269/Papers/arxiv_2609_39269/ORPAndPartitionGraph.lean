module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.GraphORPMIP
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Optimal Refinement Problem, Relaxations, and Partition-Linking Graph

This module formalizes the Optimal Refinement Problem (ORP), its interval relaxations (R-ORP and
stronger R-ORP), the partition-linking graph $D_\Phi$, the too-short path feasibility
characterisation, and the dynamic discretisation discovery refinement elimination lemma, all under
standard Lean axioms:

- **ORP, R-ORP, and stronger R-ORP**: partition solutions `ORPSolution` of $A(D_\mathcal{W})$,
  feasibility `ORPSolution.IsFeasible`, interval localization
  `ORPSolution.IsFeasibleWith.mem_teArcInterval`, interval relaxation
  `ORPSolution.IsRORPFeasible`, stronger interval relaxation `ORPSolution.IsStrongRORPFeasible`
  using $J_{w'w} = h(\phi(w'w)) \cap I_{w'w}$, relaxation hierarchy, and tightness for the full
  discretisation (`ORPSolution.isRORPFeasible_full_iff`,
  `ORPSolution.isStrongRORPFeasible_full_iff`).
- **Partition-linking graph and too-short paths**: `ORPSolution.partitionGraph` ($D_\Phi$),
  earliest/latest part times (`ORPSolution.partEdt`, `ORPSolution.partLdt`), walk durations
  `ORPSolution.partWalkDuration`, shortest-path distances via `Quiver.shortestPathDist`,
  `ORPSolution.IsTooShort`, and the feasibility characterisation
  `ORPSolution.orp_feasible_iff_no_tooShort`.
- **R-ORP initial discretisation and refinement elimination**: `orpInitialDiscretisation` and
  `ORPSolution.not_isRORPFeasible_of_tooShort_mem` (plus its stronger R-ORP corollary
  `ORPSolution.not_isStrongRORPFeasible_of_tooShort_mem`).
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

universe u v

variable {V : Type u} {K : Type v} [Fintype V] [Fintype K] [Nonempty K]

/-! ### Private Helper -/

private lemma teBoundaries_subset_candBoundaries {I : SNDInstance V K} {S : SNDSolution I}
    {w : (V × K) × ℕ} (hw : w ∈ teBoundaries S) : w ∈ candBoundaries S := by
  rcases (mem_teBoundaries_iff S w).mp hw with ⟨p, hp, rfl⟩
  rw [mem_candBoundaries_iff]
  refine ⟨?_, ?_⟩
  · have h := walkTimedNode_mem_candVertices_of_isMinimalTooLong hp p.walk.length le_rfl
    rwa [I.walkTimedNode_length] at h
  · have h := lateness_end_pos_of_isMinimalTooLong hp
    rwa [I.walkTimedNode_length] at h

/-! ### Part 1: ORP Solutions, R-ORP, and Stronger R-ORP -/

section ORPAndRORP

variable {I : SNDInstance V K}

/-- A solution $\Phi$ to the Optimal Refinement Problem (ORP): a partition of $A(D_\mathcal{W})$
into nonempty parts $\phi \in \Phi$ such that all arcs in each part correspond to the same
physical network arc $a(\phi)$. -/
structure ORPSolution (S : SNDSolution I) where
  /-- The finite family $\Phi$ of nonempty arc sets partitioning $A(D_\mathcal{W})$. -/
  parts : Finset (Finset (((V × K) × ℕ) × ((V × K) × ℕ)))
  /-- Every part $\phi \in \Phi$ is nonempty. -/
  nonempty : ∀ φ ∈ parts, φ.Nonempty
  /-- Every element of every part is an arc of $D_\mathcal{W}$. -/
  subset_arcs : ∀ φ ∈ parts, ∀ e ∈ φ, (teGraph S).Adj e.1 e.2
  /-- All arcs in a part share the same physical network arc $a(\phi) = (u, v)$. -/
  same_arc : ∀ φ ∈ parts, ∀ e₁ ∈ φ, ∀ e₂ ∈ φ,
    e₁.1.1.1 = e₂.1.1.1 ∧ e₁.2.1.1 = e₂.2.1.1
  /-- Distinct parts are disjoint. -/
  pairwiseDisjoint : ∀ φ₁ ∈ parts, ∀ φ₂ ∈ parts, φ₁ ≠ φ₂ → Disjoint φ₁ φ₂
  /-- Every arc of $D_\mathcal{W}$ belongs to some part in $\Phi$. -/
  cover : ∀ w' w, (teGraph S).Adj w' w → ∃ φ ∈ parts, (w', w) ∈ φ

namespace ORPSolution

/-- The finite type of parts $\phi \in \Phi$ of an ORP solution. -/
abbrev Part {S : SNDSolution I} (Φ : ORPSolution S) := {φ // φ ∈ Φ.parts}

/-- The trivial singleton partition of $A(D_\mathcal{W})$, witnessing that `ORPSolution S` is
always inhabited. -/
noncomputable def discrete (S : SNDSolution I) : ORPSolution S := by
  classical
  refine
    { parts := (constructTimeExpandedGraph S).arcs.image (fun e => {e})
      nonempty := by
        intro φ hφ
        rcases Finset.mem_image.mp hφ with ⟨e, -, rfl⟩
        exact Finset.singleton_nonempty e
      subset_arcs := by
        intro φ hφ e he
        rcases Finset.mem_image.mp hφ with ⟨e₀, he₀, rfl⟩
        rw [Finset.mem_singleton] at he
        subst he
        exact (mem_constructTimeExpandedGraph_arcs_iff S _ _).mp he₀
      same_arc := by
        intro φ hφ e₁ he₁ e₂ he₂
        rcases Finset.mem_image.mp hφ with ⟨e₀, -, rfl⟩
        rw [Finset.mem_singleton] at he₁ he₂
        subst he₁; subst he₂; exact ⟨rfl, rfl⟩
      pairwiseDisjoint := by
        intro φ₁ hφ₁ φ₂ hφ₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hφ₁) with ⟨e₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hφ₂) with ⟨e₂, -, rfl⟩
        exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
      cover := by
        intro w' w hadj
        refine ⟨{(w', w)}, Finset.mem_image.mpr ⟨(w', w),
          (mem_constructTimeExpandedGraph_arcs_iff S w' w).mpr hadj, rfl⟩,
          Finset.mem_singleton_self _⟩ }

/-- Every arc of $D_\mathcal{W}$ belongs to a unique part of $\Phi$. -/
theorem unique_part {S : SNDSolution I} (Φ : ORPSolution S) {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) :
    ∃! φ : Φ.Part, (w', w) ∈ φ.1 := by
  obtain ⟨φ₀, hφ₀, hmem⟩ := Φ.cover w' w hadj
  refine ⟨⟨φ₀, hφ₀⟩, hmem, ?_⟩
  rintro ⟨φ₁, hφ₁⟩ hmem₁
  apply Subtype.ext
  by_contra hne
  have hdisj : Disjoint φ₁ φ₀ := Φ.pairwiseDisjoint φ₁ hφ₁ φ₀ hφ₀ hne
  exact Finset.disjoint_left.mp hdisj hmem₁ hmem

/-- The unique part $\phi(w'w) \in \Phi$ containing an arc $w'w \in A(D_\mathcal{W})$. -/
noncomputable def partOf {S : SNDSolution I} (Φ : ORPSolution S)
    (w' w : (V × K) × ℕ) (hadj : (teGraph S).Adj w' w) : Φ.Part :=
  (Φ.unique_part hadj).choose

lemma mem_partOf {S : SNDSolution I} (Φ : ORPSolution S) {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) : (w', w) ∈ (Φ.partOf w' w hadj).1 :=
  (Φ.unique_part hadj).choose_spec.1

lemma partOf_eq_of_mem {S : SNDSolution I} (Φ : ORPSolution S) {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) {φ : Φ.Part} (hmem : (w', w) ∈ φ.1) :
    Φ.partOf w' w hadj = φ :=
  ((Φ.unique_part hadj).choose_spec.2 φ hmem).symm

/-- Tail node of the underlying physical arc $a(\phi)$ of a part $\phi \in \Phi$. -/
noncomputable def src {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) : V :=
  (Φ.nonempty φ.1 φ.2).choose.1.1.1

/-- Head node of the underlying physical arc $a(\phi)$ of a part $\phi \in \Phi$. -/
noncomputable def dst {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) : V :=
  (Φ.nonempty φ.1 φ.2).choose.2.1.1

lemma src_eq_of_mem {S : SNDSolution I} (Φ : ORPSolution S) {φ : Φ.Part}
    {e : ((V × K) × ℕ) × ((V × K) × ℕ)} (he : e ∈ φ.1) :
    e.1.1.1 = Φ.src φ :=
  (Φ.same_arc φ.1 φ.2 e he _ (Φ.nonempty φ.1 φ.2).choose_spec).1

lemma dst_eq_of_mem {S : SNDSolution I} (Φ : ORPSolution S) {φ : Φ.Part}
    {e : ((V × K) × ℕ) × ((V × K) × ℕ)} (he : e ∈ φ.1) :
    e.2.1.1 = Φ.dst φ :=
  (Φ.same_arc φ.1 φ.2 e he _ (Φ.nonempty φ.1 φ.2).choose_spec).2

@[simp]
lemma src_partOf {S : SNDSolution I} (Φ : ORPSolution S) {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) : Φ.src (Φ.partOf w' w hadj) = w'.1.1 :=
  (Φ.src_eq_of_mem (Φ.mem_partOf hadj)).symm

@[simp]
lemma dst_partOf {S : SNDSolution I} (Φ : ORPSolution S) {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) : Φ.dst (Φ.partOf w' w hadj) = w.1.1 :=
  (Φ.dst_eq_of_mem (Φ.mem_partOf hadj)).symm

lemma network_adj {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) :
    I.network.Adj (Φ.src φ) (Φ.dst φ) := by
  have he := (Φ.nonempty φ.1 φ.2).choose_spec
  have hadj := Φ.subset_arcs φ.1 φ.2 _ he
  exact S.dispatchGraph_adj_network (teGraph_adj_spec hadj).1

lemma travelTime_pos {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) :
    0 < I.travelTime (Φ.src φ) (Φ.dst φ) :=
  I.travelTime_pos _ _ (Φ.network_adj φ)

/-- Feasibility witness `(t, π)` for an ORP solution $\Phi$. -/
def IsFeasibleWith {S : SNDSolution I} (Φ : ORPSolution S)
    (t : Φ.Part → ℕ) (π : ((V × K) × ℕ) → ℕ) : Prop :=
  (∀ w ∈ teStarts S, π w ≤ I.edt w.1.2 w.1.1) ∧
  (∀ w' w (hadj : (teGraph S).Adj w' w), t (Φ.partOf w' w hadj) ≤ π w') ∧
  (∀ w' w (hadj : (teGraph S).Adj w' w),
    π w ≤ t (Φ.partOf w' w hadj) + I.travelTime w'.1.1 w.1.1) ∧
  (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (π w : ℤ))

lemma isFeasibleWith_def {S : SNDSolution I} (Φ : ORPSolution S)
    (t : Φ.Part → ℕ) (π : ((V × K) × ℕ) → ℕ) :
    Φ.IsFeasibleWith t π =
      ((∀ w ∈ teStarts S, π w ≤ I.edt w.1.2 w.1.1) ∧
        (∀ w' w (hadj : (teGraph S).Adj w' w), t (Φ.partOf w' w hadj) ≤ π w') ∧
        (∀ w' w (hadj : (teGraph S).Adj w' w),
          π w ≤ t (Φ.partOf w' w hadj) + I.travelTime w'.1.1 w.1.1) ∧
        (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (π w : ℤ))) := by rfl

/-- An ORP solution $\Phi$ is feasible if there exist `t : Φ.Part → ℕ` and `π` satisfying
`IsFeasibleWith`. -/
def IsFeasible {S : SNDSolution I} (Φ : ORPSolution S) : Prop :=
  ∃ (t : Φ.Part → ℕ) (π : ((V × K) × ℕ) → ℕ), Φ.IsFeasibleWith t π

@[simp]
lemma isFeasible_iff {S : SNDSolution I} (Φ : ORPSolution S) :
    Φ.IsFeasible ↔ ∃ (t : Φ.Part → ℕ) (π : ((V × K) × ℕ) → ℕ), Φ.IsFeasibleWith t π := by rfl

/-- Every feasible ORP time assignment `(t, π)` satisfies $t(\phi(w'w)) \in I_{w'w}$ for every
arc $w'w \in A(D_\mathcal{W})$. -/
theorem IsFeasibleWith.mem_teArcInterval {S : SNDSolution I} {Φ : ORPSolution S}
    {t : Φ.Part → ℕ} {π : ((V × K) × ℕ) → ℕ} (hfeas : Φ.IsFeasibleWith t π)
    {w' w : (V × K) × ℕ} (hadj : (teGraph S).Adj w' w) :
    t (Φ.partOf w' w hadj) ∈ teArcInterval S w' w := by
  classical
  let tArc : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ :=
    fun x y => if h : (teGraph S).Adj x y then t (Φ.partOf x y h) else 0
  have htf : TEGraphTimeFeasible S tArc π := by
    rw [teGraphTimeFeasible_def]
    refine ⟨hfeas.1, ?_, ?_, hfeas.2.2.2⟩
    · intro x y h
      simp only [tArc, h, ↓reduceDIte]
      exact hfeas.2.1 x y h
    · intro x y h
      simp only [tArc, h, ↓reduceDIte]
      exact hfeas.2.2.1 x y h
  have hmem := mem_teArcInterval_of_teGraphTimeFeasible htf hadj
  simpa only [tArc, hadj, ↓reduceDIte] using hmem

/-- Strengthened arc interval $J_{w'w} = [l, r) \cap I_{w'w}$ used in the stronger R-ORP
relaxation. -/
noncomputable def teStrongInterval (S : SNDSolution I) (l r : ℕ) (w' w : (V × K) × ℕ) :
    Finset ℕ :=
  (teArcInterval S w' w).filter (fun t => l ≤ t ∧ t < r)

@[simp]
lemma mem_teStrongInterval_iff (S : SNDSolution I) (l r : ℕ) (w' w : (V × K) × ℕ) (t : ℕ) :
    t ∈ teStrongInterval S l r w' w ↔ t ∈ teArcInterval S w' w ∧ l ≤ t ∧ t < r := by
  simp only [teStrongInterval, Finset.mem_filter]

/-- Minimum element of $J_{w'w} = [l, r) \cap I_{w'w}$ when nonempty. -/
lemma teStrongInterval_min' {S : SNDSolution I} {l r : ℕ} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) (hne : (teStrongInterval S l r w' w).Nonempty) :
    (teStrongInterval S l r w' w).min' hne = max l (teArcIntervalMin S w' w) := by
  obtain ⟨t₀, ht₀⟩ := hne
  rw [mem_teStrongInterval_iff, mem_teArcInterval_iff_bounds hadj] at ht₀
  have hmem : max l (teArcIntervalMin S w' w) ∈ teStrongInterval S l r w' w := by
    rw [mem_teStrongInterval_iff, mem_teArcInterval_iff_bounds hadj]
    omega
  refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun t ht => ?_)
  rw [mem_teStrongInterval_iff, mem_teArcInterval_iff_bounds hadj] at ht
  omega

/-- Maximum element of $J_{w'w} = [l, r) \cap I_{w'w}$ when nonempty. -/
lemma teStrongInterval_max' {S : SNDSolution I} {l r : ℕ} {w' w : (V × K) × ℕ}
    (hadj : (teGraph S).Adj w' w) (hne : (teStrongInterval S l r w' w).Nonempty) :
    (teStrongInterval S l r w' w).max' hne = min (r - 1) w'.2 := by
  obtain ⟨t₀, ht₀⟩ := hne
  rw [mem_teStrongInterval_iff, mem_teArcInterval_iff_bounds hadj] at ht₀
  have hmem : min (r - 1) w'.2 ∈ teStrongInterval S l r w' w := by
    rw [mem_teStrongInterval_iff, mem_teArcInterval_iff_bounds hadj]
    omega
  refine le_antisymm (Finset.max'_le _ _ _ fun t ht => ?_) (Finset.le_max' _ _ hmem)
  rw [mem_teStrongInterval_iff, mem_teArcInterval_iff_bounds hadj] at ht
  omega

/-- Feasibility witness `(h, π)` for the R-ORP relaxation with discretisation `D`. -/
def IsRORPFeasibleWith {S : SNDSolution I} (Φ : ORPSolution S) (D : TimeDiscretisation I)
    (h : Φ.Part → ℕ × ℕ) (π : ((V × K) × ℕ) → ℕ) : Prop :=
  (∀ φ : Φ.Part, D.IsInterval (Φ.src φ) (Φ.dst φ) (h φ).1 (h φ).2) ∧
  (∀ w' w (hadj : (teGraph S).Adj w' w),
    (teStrongInterval S (h (Φ.partOf w' w hadj)).1 (h (Φ.partOf w' w hadj)).2 w' w).Nonempty) ∧
  (∀ w ∈ teStarts S, π w ≤ I.edt w.1.2 w.1.1) ∧
  (∀ w' w (hadj : (teGraph S).Adj w' w), (h (Φ.partOf w' w hadj)).1 ≤ π w') ∧
  (∀ w' w (hadj : (teGraph S).Adj w' w),
    π w ≤ (h (Φ.partOf w' w hadj)).2 - 1 + I.travelTime w'.1.1 w.1.1) ∧
  (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (π w : ℤ))

lemma isRORPFeasibleWith_def {S : SNDSolution I} (Φ : ORPSolution S) (D : TimeDiscretisation I)
    (h : Φ.Part → ℕ × ℕ) (π : ((V × K) × ℕ) → ℕ) :
    Φ.IsRORPFeasibleWith D h π =
      ((∀ φ : Φ.Part, D.IsInterval (Φ.src φ) (Φ.dst φ) (h φ).1 (h φ).2) ∧
        (∀ w' w (hadj : (teGraph S).Adj w' w),
          (teStrongInterval S (h (Φ.partOf w' w hadj)).1
            (h (Φ.partOf w' w hadj)).2 w' w).Nonempty) ∧
        (∀ w ∈ teStarts S, π w ≤ I.edt w.1.2 w.1.1) ∧
        (∀ w' w (hadj : (teGraph S).Adj w' w), (h (Φ.partOf w' w hadj)).1 ≤ π w') ∧
        (∀ w' w (hadj : (teGraph S).Adj w' w),
          π w ≤ (h (Φ.partOf w' w hadj)).2 - 1 + I.travelTime w'.1.1 w.1.1) ∧
        (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (π w : ℤ))) := by rfl

/-- An ORP solution $\Phi$ is feasible for R-ORP under discretisation `D`. -/
def IsRORPFeasible {S : SNDSolution I} (Φ : ORPSolution S) (D : TimeDiscretisation I) : Prop :=
  ∃ (h : Φ.Part → ℕ × ℕ) (π : ((V × K) × ℕ) → ℕ), Φ.IsRORPFeasibleWith D h π

@[simp]
lemma isRORPFeasible_iff {S : SNDSolution I} (Φ : ORPSolution S) (D : TimeDiscretisation I) :
    Φ.IsRORPFeasible D ↔
      ∃ (h : Φ.Part → ℕ × ℕ) (π : ((V × K) × ℕ) → ℕ), Φ.IsRORPFeasibleWith D h π := by rfl

/-- Feasibility witness `(h, π)` for the stronger R-ORP relaxation using the intersected intervals
$J_{w'w} = h(\phi(w'w)) \cap I_{w'w}$. -/
def IsStrongRORPFeasibleWith {S : SNDSolution I} (Φ : ORPSolution S) (D : TimeDiscretisation I)
    (h : Φ.Part → ℕ × ℕ) (π : ((V × K) × ℕ) → ℕ) : Prop :=
  (∀ φ : Φ.Part, D.IsInterval (Φ.src φ) (Φ.dst φ) (h φ).1 (h φ).2) ∧
  (∀ w' w (hadj : (teGraph S).Adj w' w),
    ∃ hne : (teStrongInterval S (h (Φ.partOf w' w hadj)).1
        (h (Φ.partOf w' w hadj)).2 w' w).Nonempty,
      (teStrongInterval S (h (Φ.partOf w' w hadj)).1
        (h (Φ.partOf w' w hadj)).2 w' w).min' hne ≤ π w' ∧
      π w ≤ (teStrongInterval S (h (Φ.partOf w' w hadj)).1
        (h (Φ.partOf w' w hadj)).2 w' w).max' hne + I.travelTime w'.1.1 w.1.1) ∧
  (∀ w ∈ teStarts S, π w ≤ I.edt w.1.2 w.1.1) ∧
  (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (π w : ℤ))

lemma isStrongRORPFeasibleWith_def {S : SNDSolution I} (Φ : ORPSolution S)
    (D : TimeDiscretisation I) (h : Φ.Part → ℕ × ℕ) (π : ((V × K) × ℕ) → ℕ) :
    Φ.IsStrongRORPFeasibleWith D h π =
      ((∀ φ : Φ.Part, D.IsInterval (Φ.src φ) (Φ.dst φ) (h φ).1 (h φ).2) ∧
        (∀ w' w (hadj : (teGraph S).Adj w' w),
          ∃ hne : (teStrongInterval S (h (Φ.partOf w' w hadj)).1
              (h (Φ.partOf w' w hadj)).2 w' w).Nonempty,
            (teStrongInterval S (h (Φ.partOf w' w hadj)).1
              (h (Φ.partOf w' w hadj)).2 w' w).min' hne ≤ π w' ∧
            π w ≤ (teStrongInterval S (h (Φ.partOf w' w hadj)).1
              (h (Φ.partOf w' w hadj)).2 w' w).max' hne + I.travelTime w'.1.1 w.1.1) ∧
        (∀ w ∈ teStarts S, π w ≤ I.edt w.1.2 w.1.1) ∧
        (∀ w ∈ teBoundaries S, I.ldt w.1.2 w.1.1 < (π w : ℤ))) := by rfl

/-- An ORP solution $\Phi$ is feasible for the stronger R-ORP relaxation under discretisation
`D`. -/
def IsStrongRORPFeasible {S : SNDSolution I} (Φ : ORPSolution S) (D : TimeDiscretisation I) :
    Prop :=
  ∃ (h : Φ.Part → ℕ × ℕ) (π : ((V × K) × ℕ) → ℕ), Φ.IsStrongRORPFeasibleWith D h π

@[simp]
lemma isStrongRORPFeasible_iff {S : SNDSolution I} (Φ : ORPSolution S) (D : TimeDiscretisation I) :
    Φ.IsStrongRORPFeasible D ↔
      ∃ (h : Φ.Part → ℕ × ℕ) (π : ((V × K) × ℕ) → ℕ), Φ.IsStrongRORPFeasibleWith D h π := by rfl

/-- Stronger R-ORP witness implies R-ORP witness. -/
theorem IsStrongRORPFeasibleWith.isRORPFeasibleWith {S : SNDSolution I} {Φ : ORPSolution S}
    {D : TimeDiscretisation I} {h : Φ.Part → ℕ × ℕ} {π : ((V × K) × ℕ) → ℕ}
    (hs : Φ.IsStrongRORPFeasibleWith D h π) : Φ.IsRORPFeasibleWith D h π := by
  obtain ⟨hI, hJ, hstart, hbound⟩ := hs
  refine ⟨hI, fun w' w hadj => (hJ w' w hadj).1, hstart, ?_, ?_, hbound⟩
  · intro w' w hadj
    obtain ⟨hne, hmin, -⟩ := hJ w' w hadj
    rw [teStrongInterval_min' hadj hne] at hmin
    exact (le_max_left _ _).trans hmin
  · intro w' w hadj
    obtain ⟨hne, -, hmax⟩ := hJ w' w hadj
    rw [teStrongInterval_max' hadj hne] at hmax
    exact hmax.trans (Nat.add_le_add_right (min_le_left _ _) _)

/-- Stronger R-ORP feasibility implies R-ORP feasibility. -/
theorem IsStrongRORPFeasible.isRORPFeasible {S : SNDSolution I} {Φ : ORPSolution S}
    {D : TimeDiscretisation I} (hs : Φ.IsStrongRORPFeasible D) : Φ.IsRORPFeasible D := by
  rcases hs with ⟨h, π, hfeas⟩
  exact ⟨h, π, hfeas.isRORPFeasibleWith⟩

/-- Every feasible ORP solution is feasible for the stronger R-ORP relaxation (and hence for
R-ORP) under any discretisation `D`. -/
theorem IsFeasible.isStrongRORPFeasible {S : SNDSolution I} {Φ : ORPSolution S}
    (hfeas : Φ.IsFeasible) (D : TimeDiscretisation I) : Φ.IsStrongRORPFeasible D := by
  rcases hfeas with ⟨t, π, htp⟩
  have ht_lt : ∀ φ : Φ.Part, t φ < I.horizon := fun φ => by
    obtain ⟨e, he⟩ := Φ.nonempty φ.1 φ.2
    have hadj := Φ.subset_arcs φ.1 φ.2 e he
    have hmem := htp.mem_teArcInterval hadj
    rw [Φ.partOf_eq_of_mem hadj he] at hmem
    exact lt_horizon_of_mem_teArcInterval hadj hmem
  let h : Φ.Part → ℕ × ℕ := fun φ =>
    (D.roundDown (Φ.src φ) (Φ.dst φ) (t φ),
      D.intervalUpper (Φ.src φ) (Φ.dst φ) (t φ) (ht_lt φ))
  refine ⟨h, π, ?_, ?_, htp.1, htp.2.2.2⟩
  · intro φ
    exact (D.isInterval_roundDown_intervalUpper (Φ.src φ) (Φ.dst φ) (ht_lt φ)).1
  · intro w' w hadj
    set φ := Φ.partOf w' w hadj
    have hspec := D.isInterval_roundDown_intervalUpper (Φ.src φ) (Φ.dst φ) (ht_lt φ)
    have hmemI := htp.mem_teArcInterval hadj
    have hmemJ : t φ ∈ teStrongInterval S (h φ).1 (h φ).2 w' w :=
      (mem_teStrongInterval_iff S _ _ w' w _).mpr ⟨hmemI, hspec.2.1, hspec.2.2⟩
    refine ⟨⟨t φ, hmemJ⟩, ?_, ?_⟩
    · exact (Finset.min'_le _ _ hmemJ).trans (htp.2.1 w' w hadj)
    · exact (htp.2.2.1 w' w hadj).trans (Nat.add_le_add_right (Finset.le_max' _ _ hmemJ) _)

/-- Every feasible ORP solution is feasible for R-ORP under any discretisation `D`. -/
theorem IsFeasible.isRORPFeasible {S : SNDSolution I} {Φ : ORPSolution S}
    (hfeas : Φ.IsFeasible) (D : TimeDiscretisation I) : Φ.IsRORPFeasible D :=
  (hfeas.isStrongRORPFeasible D).isRORPFeasible

/-- R-ORP is tight for the full discretisation: `Φ` is feasible for R-ORP under
`TimeDiscretisation.full I` if and only if `Φ` is feasible for ORP. -/
theorem isRORPFeasible_full_iff {S : SNDSolution I} (Φ : ORPSolution S) :
    Φ.IsRORPFeasible (TimeDiscretisation.full I) ↔ Φ.IsFeasible := by
  constructor
  · rintro ⟨h, π, hI, -, hstart, hle_pi, hpi_le, hbound⟩
    refine ⟨fun φ => (h φ).1, π, hstart, hle_pi, ?_, hbound⟩
    intro w' w hadj
    have hfull := (TimeDiscretisation.isInterval_full_iff (I := I)).mp
      (hI (Φ.partOf w' w hadj))
    have hsub : (h (Φ.partOf w' w hadj)).2 - 1 = (h (Φ.partOf w' w hadj)).1 := by omega
    have hpi := hpi_le w' w hadj
    rwa [hsub] at hpi
  · exact fun h => h.isRORPFeasible (TimeDiscretisation.full I)

/-- Stronger R-ORP is tight for the full discretisation. -/
theorem isStrongRORPFeasible_full_iff {S : SNDSolution I} (Φ : ORPSolution S) :
    Φ.IsStrongRORPFeasible (TimeDiscretisation.full I) ↔ Φ.IsFeasible :=
  ⟨fun h => (Φ.isRORPFeasible_full_iff).mp h.isRORPFeasible,
    fun h => h.isStrongRORPFeasible (TimeDiscretisation.full I)⟩

end ORPSolution

end ORPAndRORP

/-! ### Part 2: Partition-Linking Graph $D_\Phi$ and Too-Short Paths -/

section PartitionLinkingGraph

variable {I : SNDInstance V K}

namespace ORPSolution

/-- Earliest part time $\underline{t}(\phi) = \max \{\min I_{w'w} : w'w \in \phi\}$. -/
noncomputable def partEdt {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) : ℕ :=
  (φ.1.image (fun e => teArcIntervalMin S e.1 e.2)).max' ((Φ.nonempty φ.1 φ.2).image _)

lemma partEdt_def {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) :
    Φ.partEdt φ =
      (φ.1.image (fun e => teArcIntervalMin S e.1 e.2)).max' ((Φ.nonempty φ.1 φ.2).image _) := by
  rfl

lemma teArcIntervalMin_le_partEdt {S : SNDSolution I} (Φ : ORPSolution S) {φ : Φ.Part}
    {e : ((V × K) × ℕ) × ((V × K) × ℕ)} (he : e ∈ φ.1) :
    teArcIntervalMin S e.1 e.2 ≤ Φ.partEdt φ := by
  rw [partEdt_def]
  exact Finset.le_max' (φ.1.image (fun e => teArcIntervalMin S e.1 e.2)) _
    (Finset.mem_image_of_mem _ he)

lemma partEdt_le_iff {S : SNDSolution I} (Φ : ORPSolution S) {φ : Φ.Part} {m : ℕ} :
    Φ.partEdt φ ≤ m ↔ ∀ e ∈ φ.1, teArcIntervalMin S e.1 e.2 ≤ m := by
  rw [partEdt_def, Finset.max'_le_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Latest part time $\overline{t}(\phi) = \min \{\max I_{w'w} : w'w \in \phi\}$. -/
noncomputable def partLdt {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) : ℕ :=
  (φ.1.image (fun e => e.1.2)).min' ((Φ.nonempty φ.1 φ.2).image _)

lemma partLdt_def {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) :
    Φ.partLdt φ = (φ.1.image (fun e => e.1.2)).min' ((Φ.nonempty φ.1 φ.2).image _) := by rfl

lemma partLdt_le_time {S : SNDSolution I} (Φ : ORPSolution S) {φ : Φ.Part}
    {e : ((V × K) × ℕ) × ((V × K) × ℕ)} (he : e ∈ φ.1) :
    Φ.partLdt φ ≤ e.1.2 :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)

lemma le_partLdt_iff {S : SNDSolution I} (Φ : ORPSolution S) {φ : Φ.Part} {m : ℕ} :
    m ≤ Φ.partLdt φ ↔ ∀ e ∈ φ.1, m ≤ e.1.2 := by
  rw [partLdt_def, Finset.le_min'_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- In any feasible ORP solution `(t, π)`, every part satisfies
$\underline{t}(\phi) \le t(\phi) \le \overline{t}(\phi)$. -/
theorem IsFeasibleWith.partEdt_le_and_le_partLdt {S : SNDSolution I} {Φ : ORPSolution S}
    {t : Φ.Part → ℕ} {π : ((V × K) × ℕ) → ℕ} (hfeas : Φ.IsFeasibleWith t π) (φ : Φ.Part) :
    Φ.partEdt φ ≤ t φ ∧ t φ ≤ Φ.partLdt φ := by
  rw [Φ.partEdt_le_iff, Φ.le_partLdt_iff]
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · have hadj := Φ.subset_arcs φ.1 φ.2 e he
    have hmem := hfeas.mem_teArcInterval hadj
    rw [Φ.partOf_eq_of_mem hadj he, mem_teArcInterval_iff_bounds hadj] at hmem
    exact hmem.1
  · have hadj := Φ.subset_arcs φ.1 φ.2 e he
    have hmem := hfeas.mem_teArcInterval hadj
    rw [Φ.partOf_eq_of_mem hadj he, mem_teArcInterval_iff_bounds hadj] at hmem
    exact hmem.2

/-- In any feasible R-ORP solution `(h, π)`, every part satisfies
$\underline{t}(\phi) \le \max h(\phi)$ and $\min h(\phi) \le \overline{t}(\phi)$. -/
theorem IsRORPFeasibleWith.partEdt_le_max_and_min_le_partLdt {S : SNDSolution I}
    {Φ : ORPSolution S} {D : TimeDiscretisation I}
    {h : Φ.Part → ℕ × ℕ} {π : ((V × K) × ℕ) → ℕ}
    (hfeas : Φ.IsRORPFeasibleWith D h π) (φ : Φ.Part) :
    Φ.partEdt φ ≤ (h φ).2 - 1 ∧ (h φ).1 ≤ Φ.partLdt φ := by
  rw [Φ.partEdt_le_iff, Φ.le_partLdt_iff]
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · have hadj := Φ.subset_arcs φ.1 φ.2 e he
    obtain ⟨t, ht⟩ := hfeas.2.1 e.1 e.2 hadj
    rw [Φ.partOf_eq_of_mem hadj he, mem_teStrongInterval_iff,
      mem_teArcInterval_iff_bounds hadj] at ht
    omega
  · have hadj := Φ.subset_arcs φ.1 φ.2 e he
    obtain ⟨t, ht⟩ := hfeas.2.1 e.1 e.2 hadj
    rw [Φ.partOf_eq_of_mem hadj he, mem_teStrongInterval_iff,
      mem_teArcInterval_iff_bounds hadj] at ht
    omega

/-- The partition-linking graph $D_\Phi$ with vertex set $\Phi$ and arcs
$\phi(w_1 w_2)\phi(w_2 w_3)$ for consecutive arcs $w_1 w_2, w_2 w_3 \in A(D_\mathcal{W})$. -/
def partitionGraph {S : SNDSolution I} (Φ : ORPSolution S) : Digraph Φ.Part where
  Adj φ' φ := ∃ w₁ w₂ w₃ : (V × K) × ℕ, (w₁, w₂) ∈ φ'.1 ∧ (w₂, w₃) ∈ φ.1

@[simp]
lemma partitionGraph_adj_iff {S : SNDSolution I} (Φ : ORPSolution S) (φ' φ : Φ.Part) :
    Φ.partitionGraph.Adj φ' φ ↔
      ∃ w₁ w₂ w₃ : (V × K) × ℕ, (w₁, w₂) ∈ φ'.1 ∧ (w₂, w₃) ∈ φ.1 := by rfl

lemma partitionGraph_adj_of_partOf {S : SNDSolution I} (Φ : ORPSolution S)
    {w₁ w₂ w₃ : (V × K) × ℕ} (h₁ : (teGraph S).Adj w₁ w₂) (h₂ : (teGraph S).Adj w₂ w₃) :
    Φ.partitionGraph.Adj (Φ.partOf w₁ w₂ h₁) (Φ.partOf w₂ w₃ h₂) :=
  ⟨w₁, w₂, w₃, Φ.mem_partOf h₁, Φ.mem_partOf h₂⟩

/-- Arc cost $\tau(\phi'\phi) = \tau(a(\phi'))$ on the partition-linking graph $D_\Phi$. -/
noncomputable def partArcCost {S : SNDSolution I} (Φ : ORPSolution S) :
    ∀ {φ' φ : Φ.Part}, Φ.partitionGraph.AdjHom φ' φ → ℕ :=
  fun {φ' _} _ => I.travelTime (Φ.src φ') (Φ.dst φ')

/-- Nonnegative arc travel times on $D_\Phi$ form a conservative weight function. -/
theorem isConservativeWeight_partArcCost {S : SNDSolution I} (Φ : ORPSolution S) :
    @Quiver.IsConservativeWeight Φ.Part ⟨Φ.partitionGraph.AdjHom⟩ ℕ _ _ Φ.partArcCost := by
  let : Quiver Φ.Part := ⟨Φ.partitionGraph.AdjHom⟩
  exact Quiver.isConservativeWeight_of_nonneg (fun _ _ _ => Nat.zero_le _)

/-- Total travel time $\tau(P)$ of a walk $P$ in the partition-linking graph $D_\Phi$. -/
noncomputable def partWalkDuration {S : SNDSolution I} (Φ : ORPSolution S) :
    ∀ {φ' φ : Φ.Part}, ArrowWalk Φ.partitionGraph.AdjHom φ' φ → ℕ
  | _, _, @Quiver.Path.nil _ .(_) _ => 0
  | _, _, @Quiver.Path.cons _ .(_) _ φ₁ _ P _ =>
      Φ.partWalkDuration P + I.travelTime (Φ.src φ₁) (Φ.dst φ₁)

@[simp]
lemma partWalkDuration_nil {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) :
    Φ.partWalkDuration (ArrowWalk.nil (Q := Φ.partitionGraph.AdjHom) φ) = 0 := by
  simp [partWalkDuration]

@[simp]
lemma partWalkDuration_cons {S : SNDSolution I} (Φ : ORPSolution S) {φ₀ φ₁ φ₂ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ₀ φ₁) (e : Φ.partitionGraph.AdjHom φ₁ φ₂) :
    Φ.partWalkDuration (P.cons e) =
      Φ.partWalkDuration P + I.travelTime (Φ.src φ₁) (Φ.dst φ₁) := by
  simp [partWalkDuration]

lemma partWalkDuration_comp {S : SNDSolution I} (Φ : ORPSolution S) {φ₀ φ₁ φ₂ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ₀ φ₁)
    (Q : ArrowWalk Φ.partitionGraph.AdjHom φ₁ φ₂) :
    Φ.partWalkDuration (P.comp Q) = Φ.partWalkDuration P + Φ.partWalkDuration Q := by
  let : Quiver Φ.Part := ⟨Φ.partitionGraph.AdjHom⟩
  induction Q with
  | nil => simp
  | cons Q e ih =>
    change Φ.partWalkDuration ((P.comp Q).cons e) =
      Φ.partWalkDuration P + Φ.partWalkDuration (ArrowWalk.cons Q e)
    simp [ih, Nat.add_assoc]

lemma partWalkDuration_eq_addWeight {S : SNDSolution I} (Φ : ORPSolution S) {φ' φ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ' φ) :
    Φ.partWalkDuration P =
      @Quiver.Path.addWeight Φ.Part ⟨Φ.partitionGraph.AdjHom⟩ ℕ _ Φ.partArcCost φ' φ P := by
  let : Quiver Φ.Part := ⟨Φ.partitionGraph.AdjHom⟩
  induction P with
  | nil => simp [Quiver.Path.addWeight_nil]
  | cons P e ih =>
    change Φ.partWalkDuration (ArrowWalk.cons P e) = _
    rw [partWalkDuration_cons, ih, Quiver.Path.addWeight_cons]
    rfl

/-- Shortest-path distance $\mathrm{dist}_\tau(\phi', \phi) \in \mathbb{N} \cup \{\infty\}$ in the
partition-linking graph $D_\Phi$ via canonical `Quiver.shortestPathDist`. -/
noncomputable def partDist {S : SNDSolution I} (Φ : ORPSolution S) (φ' φ : Φ.Part) : WithTop ℕ :=
  @Quiver.shortestPathDist Φ.Part ⟨Φ.partitionGraph.AdjHom⟩ ℕ _ _ Φ.partArcCost φ' φ

lemma partDist_self {S : SNDSolution I} (Φ : ORPSolution S) (φ : Φ.Part) :
    Φ.partDist φ φ = 0 := by
  let : Quiver Φ.Part := ⟨Φ.partitionGraph.AdjHom⟩
  exact Φ.isConservativeWeight_partArcCost.shortestPathDist_self φ

lemma partDist_le_add {S : SNDSolution I} (Φ : ORPSolution S) (φ₀ : Φ.Part) {φ₁ φ₂ : Φ.Part}
    (hadj : Φ.partitionGraph.Adj φ₁ φ₂) :
    Φ.partDist φ₀ φ₂ ≤ Φ.partDist φ₀ φ₁ + (I.travelTime (Φ.src φ₁) (Φ.dst φ₁) : WithTop ℕ) := by
  let : Quiver Φ.Part := ⟨Φ.partitionGraph.AdjHom⟩
  have : ∀ x y : Φ.Part, Finite (x ⟶ y) := fun x y => by
    change Finite (PLift (Φ.partitionGraph.Adj x y)); infer_instance
  exact Φ.isConservativeWeight_partArcCost.shortestPathDist_le_add φ₀ (⟨hadj⟩ : φ₁ ⟶ φ₂)

/-- A walk $P$ from $\phi'$ to $\phi$ in $D_\Phi$ is *too-short* if
$\overline{t}(\phi') + \tau(P) < \underline{t}(\phi)$. -/
def IsTooShort {S : SNDSolution I} (Φ : ORPSolution S) {φ' φ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ' φ) : Prop :=
  Φ.partLdt φ' + Φ.partWalkDuration P < Φ.partEdt φ

@[simp]
lemma isTooShort_iff {S : SNDSolution I} (Φ : ORPSolution S) {φ' φ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ' φ) :
    Φ.IsTooShort P ↔ Φ.partLdt φ' + Φ.partWalkDuration P < Φ.partEdt φ := by rfl

/-- Feasibility of an ORP solution $\Phi$ is equivalent to the absence of too-short paths in the
partition-linking graph $D_\Phi$ (assuming no single-node too-long paths). -/
theorem orp_feasible_iff_no_tooShort {S : SNDSolution I} (hns : S.NoSingleNodeTooLong)
    (Φ : ORPSolution S) :
    Φ.IsFeasible ↔
      ∀ {φ' φ : Φ.Part} (P : ArrowWalk Φ.partitionGraph.AdjHom φ' φ), ¬ Φ.IsTooShort P := by
  classical
  constructor
  · rintro ⟨t, π, hfeas⟩ φ' φ P
    have hstep : ∀ {φ₁ φ₂ : Φ.Part}, Φ.partitionGraph.Adj φ₁ φ₂ →
        t φ₂ ≤ t φ₁ + I.travelTime (Φ.src φ₁) (Φ.dst φ₁) := by
      rintro φ₁ φ₂ ⟨w₁, w₂, w₃, hmem₁, hmem₂⟩
      have hadj₁ := Φ.subset_arcs φ₁.1 φ₁.2 (w₁, w₂) hmem₁
      have hadj₂ := Φ.subset_arcs φ₂.1 φ₂.2 (w₂, w₃) hmem₂
      have h1 := hfeas.2.1 w₂ w₃ hadj₂
      have h2 := hfeas.2.2.1 w₁ w₂ hadj₁
      rw [Φ.partOf_eq_of_mem hadj₂ hmem₂] at h1
      rw [Φ.partOf_eq_of_mem hadj₁ hmem₁, Φ.src_eq_of_mem hmem₁, Φ.dst_eq_of_mem hmem₁] at h2
      omega
    have hwalk : ∀ {a b : Φ.Part} (Q : ArrowWalk Φ.partitionGraph.AdjHom a b),
        t b ≤ t a + Φ.partWalkDuration Q := by
      intro a b Q
      let : Quiver Φ.Part := ⟨Φ.partitionGraph.AdjHom⟩
      induction Q with
      | nil => simp
      | cons Q e ih =>
        rename_i c d
        change t d ≤ t a + Φ.partWalkDuration (ArrowWalk.cons Q e)
        rw [Φ.partWalkDuration_cons]
        have hs := hstep e.down
        omega
    have hle := hwalk P
    have hb₁ := (hfeas.partEdt_le_and_le_partLdt φ').2
    have hb₂ := (hfeas.partEdt_le_and_le_partLdt φ).1
    rw [isTooShort_iff]
    omega
  · intro hno
    let tWithTop : Φ.Part → WithTop ℕ := fun φ =>
      (Finset.univ : Finset Φ.Part).inf' ⟨φ, Finset.mem_univ φ⟩
        (fun φ' => (Φ.partLdt φ' : WithTop ℕ) + Φ.partDist φ' φ)
    have ht_le_ldt_wt : ∀ φ : Φ.Part, tWithTop φ ≤ (Φ.partLdt φ : WithTop ℕ) := fun φ => by
      have h1 := Finset.inf'_le (f := fun φ' => (Φ.partLdt φ' : WithTop ℕ) + Φ.partDist φ' φ)
        (Finset.mem_univ φ)
      rw [Φ.partDist_self φ, add_zero] at h1
      exact h1
    have ht_ne_top : ∀ φ : Φ.Part, tWithTop φ ≠ ⊤ := fun φ =>
      ne_top_of_le_ne_top WithTop.coe_ne_top (ht_le_ldt_wt φ)
    let t : Φ.Part → ℕ := fun φ => (tWithTop φ).untopD 0
    have hcoe_t : ∀ φ : Φ.Part, (t φ : WithTop ℕ) = tWithTop φ := fun φ => by
      dsimp only [t]
      cases hval : tWithTop φ with
      | top => exact absurd hval (ht_ne_top φ)
      | coe n => rfl
    have ht_le_ldt : ∀ φ : Φ.Part, t φ ≤ Φ.partLdt φ := fun φ => by
      have h := ht_le_ldt_wt φ
      rw [← hcoe_t φ] at h
      exact WithTop.coe_le_coe.mp h
    have hed_le_t : ∀ φ : Φ.Part, Φ.partEdt φ ≤ t φ := fun φ => by
      have hwt : (Φ.partEdt φ : WithTop ℕ) ≤ tWithTop φ := by
        refine Finset.le_inf' _ _ fun φ' _ => ?_
        by_cases htop : Φ.partDist φ' φ = ⊤
        · rw [htop, WithTop.add_top]; exact le_top
        · let : Quiver Φ.Part := ⟨Φ.partitionGraph.AdjHom⟩
          have : ∀ x y : Φ.Part, Finite (x ⟶ y) := fun x y => by
            change Finite (PLift (Φ.partitionGraph.Adj x y)); infer_instance
          have hreach : Nonempty (ArrowWalk Φ.partitionGraph.AdjHom φ' φ) :=
            (Φ.isConservativeWeight_partArcCost.shortestPathDist_ne_top_iff).mp htop
          obtain ⟨P, -, -, hP⟩ :=
            Φ.isConservativeWeight_partArcCost.exists_lt_card_addWeight_eq_shortestPathDist hreach
          rw [← Φ.partWalkDuration_eq_addWeight P] at hP
          change (Φ.partWalkDuration P : WithTop ℕ) = Φ.partDist φ' φ at hP
          rw [← hP]
          have hnt := hno P
          rw [isTooShort_iff] at hnt
          exact_mod_cast (show Φ.partEdt φ ≤ Φ.partLdt φ' + Φ.partWalkDuration P by omega)
      rw [← hcoe_t φ] at hwt
      exact WithTop.coe_le_coe.mp hwt
    have htri : ∀ {φ₁ φ₂ : Φ.Part}, Φ.partitionGraph.Adj φ₁ φ₂ →
        t φ₂ ≤ t φ₁ + I.travelTime (Φ.src φ₁) (Φ.dst φ₁) := by
      intro φ₁ φ₂ hadj
      obtain ⟨φ₀, -, hmin⟩ := Finset.exists_mem_eq_inf' ⟨φ₁, Finset.mem_univ φ₁⟩
        (fun φ' => (Φ.partLdt φ' : WithTop ℕ) + Φ.partDist φ' φ₁)
      have hwt : tWithTop φ₂ ≤
          tWithTop φ₁ + (I.travelTime (Φ.src φ₁) (Φ.dst φ₁) : WithTop ℕ) := by
        calc tWithTop φ₂
            ≤ (Φ.partLdt φ₀ : WithTop ℕ) + Φ.partDist φ₀ φ₂ :=
              Finset.inf'_le (f := fun φ' => (Φ.partLdt φ' : WithTop ℕ) + Φ.partDist φ' φ₂)
                (Finset.mem_univ φ₀)
          _ ≤ (Φ.partLdt φ₀ : WithTop ℕ) +
                (Φ.partDist φ₀ φ₁ + (I.travelTime (Φ.src φ₁) (Φ.dst φ₁) : WithTop ℕ)) :=
              add_le_add_right (Φ.partDist_le_add φ₀ hadj) _
          _ = ((Φ.partLdt φ₀ : WithTop ℕ) + Φ.partDist φ₀ φ₁) +
                (I.travelTime (Φ.src φ₁) (Φ.dst φ₁) : WithTop ℕ) := by rw [add_assoc]
          _ = tWithTop φ₁ + (I.travelTime (Φ.src φ₁) (Φ.dst φ₁) : WithTop ℕ) := by rw [← hmin]
      rw [← hcoe_t φ₂, ← hcoe_t φ₁] at hwt
      exact_mod_cast hwt
    let inArcs : ((V × K) × ℕ) → Finset (((V × K) × ℕ) × ((V × K) × ℕ)) :=
      fun w => (constructTimeExpandedGraph S).arcs.filter (fun e => e.2 = w)
    have hmem_inArcs : ∀ w w', (w', w) ∈ inArcs w ↔ (teGraph S).Adj w' w := fun w w' => by
      simp only [inArcs, Finset.mem_filter, mem_constructTimeExpandedGraph_arcs_iff, and_true]
    let arcVal : ((V × K) × ℕ) → ((V × K) × ℕ) → ℕ :=
      fun w' w =>
        if h : (teGraph S).Adj w' w then
          t (Φ.partOf w' w h) + I.travelTime w'.1.1 w.1.1
        else 0
    let π : ((V × K) × ℕ) → ℕ := fun w =>
      if hne : (inArcs w).Nonempty then
        ((inArcs w).image (fun e => arcVal e.1 e.2)).min' (hne.image _)
      else
        I.edt w.1.2 w.1.1
    refine ⟨t, π, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have hemp : (teGraph S).inNeighborSet w = ∅ :=
        (inNeighborSet_teGraph_eq_empty_iff (teStarts_subset_teVertices S hw)).mpr hw
      have hnot : ¬ (inArcs w).Nonempty := by
        rintro ⟨⟨w', w₂⟩, he⟩
        have hspec := Finset.mem_filter.mp he
        have hw₂ : w₂ = w := hspec.2
        subst w₂
        have hadj := (mem_constructTimeExpandedGraph_arcs_iff S w' w).mp hspec.1
        have hmem : w' ∈ (teGraph S).inNeighborSet w := by
          rw [Digraph.inNeighborSet_def]; exact hadj
        rw [hemp] at hmem; exact hmem
      simp only [π, hnot, ↓reduceDIte, le_rfl]
    · intro w' w hadj
      by_cases hne : (inArcs w').Nonempty
      · simp only [π, hne, ↓reduceDIte]
        rcases Finset.mem_image.mp
            (Finset.min'_mem ((inArcs w').image (fun e => arcVal e.1 e.2)) (hne.image _)) with
          ⟨⟨w'', w₂⟩, he, heq⟩
        have hspec := Finset.mem_filter.mp he
        have hw₂ : w₂ = w' := hspec.2
        subst w₂
        have hadj' : (teGraph S).Adj w'' w' :=
          (mem_constructTimeExpandedGraph_arcs_iff S w'' w').mp hspec.1
        have hpg : Φ.partitionGraph.Adj (Φ.partOf w'' w' hadj') (Φ.partOf w' w hadj) :=
          Φ.partitionGraph_adj_of_partOf hadj' hadj
        have ht_le := htri hpg
        rw [Φ.src_partOf hadj', Φ.dst_partOf hadj'] at ht_le
        rw [← heq]
        simpa only [arcVal, hadj', ↓reduceDIte] using ht_le
      · simp only [π, hne, ↓reduceDIte]
        have hemp : (teGraph S).inNeighborSet w' = ∅ := by
          ext w''
          simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          intro hadj'
          exact hne ⟨(w'', w'), (hmem_inArcs w' w'').mpr hadj'⟩
        have hw'V : w' ∈ teVertices S := (teGraph_adj_spec hadj).2.2.2.1
        have hw'S : w' ∈ teStarts S := (inNeighborSet_teGraph_eq_empty_iff hw'V).mp hemp
        have hsc := (mem_teStarts_iff_slackConsumption_eq_zero hw'V).mp hw'S
        rw [SNDInstance.slackConsumption_def] at hsc
        have h1 := ht_le_ldt (Φ.partOf w' w hadj)
        have h2 := Φ.partLdt_le_time (Φ.mem_partOf hadj)
        dsimp only at h2
        omega
    · intro w' w hadj
      have hmem : (w', w) ∈ inArcs w := (hmem_inArcs w w').mpr hadj
      have hne : (inArcs w).Nonempty := ⟨(w', w), hmem⟩
      simp only [π, hne, ↓reduceDIte]
      have hmin := Finset.min'_le ((inArcs w).image (fun e => arcVal e.1 e.2))
        (arcVal w' w) (Finset.mem_image_of_mem _ hmem)
      simpa only [arcVal, hadj, ↓reduceDIte] using hmin
    · intro w hwB
      have hwV : w ∈ teVertices S := teBoundaries_subset_teVertices S hwB
      have hlat_pos : 0 < I.lateness w := (mem_teBoundaries_iff_lateness_pos hwV).mp hwB
      have hnotS : w ∉ teStarts S := by
        intro hwS
        have hsc := (mem_teStarts_iff_slackConsumption_eq_zero hwV).mp hwS
        have hle := (SNDSolution.noSingleNodeTooLong_iff S).mp hns w.1
          (fst_mem_dispatchVertices_of_mem_teVertices hwV)
        rw [SNDInstance.slackConsumption_def] at hsc
        rw [SNDInstance.lateness_def] at hlat_pos
        omega
      have hne_in : ((teGraph S).inNeighborSet w).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hnotS ((inNeighborSet_teGraph_eq_empty_iff hwV).mp hemp)
      obtain ⟨w₀, hw₀⟩ := hne_in
      rw [Digraph.inNeighborSet_def] at hw₀
      have hne : (inArcs w).Nonempty := ⟨(w₀, w), (hmem_inArcs w w₀).mpr hw₀⟩
      simp only [π, hne, ↓reduceDIte]
      rcases Finset.mem_image.mp
          (Finset.min'_mem ((inArcs w).image (fun e => arcVal e.1 e.2)) (hne.image _)) with
        ⟨⟨w', w₂⟩, he, heq⟩
      have hspec := Finset.mem_filter.mp he
      have hw₂ : w₂ = w := hspec.2
      subst w₂
      have hadj : (teGraph S).Adj w' w :=
        (mem_constructTimeExpandedGraph_arcs_iff S w' w).mp hspec.1
      rw [← heq]
      simp only [arcVal, hadj, ↓reduceDIte]
      have h1 := hed_le_t (Φ.partOf w' w hadj)
      have h2 := Φ.teArcIntervalMin_le_partEdt (Φ.mem_partOf hadj)
      dsimp only at h2
      have h3 := sub_candReqNat_lt_teArcIntervalMin S w' w
      have hstep := (teGraph_adj_spec hadj).2.1
      have hreqB : candReq S w = ((I.lateness w).toNat : ℕ∞) :=
        candReq_of_mem_candBoundaries hns (teBoundaries_subset_candBoundaries hwB)
      have hreqNat : candReqNat S w = (I.lateness w).toNat := by
        rw [candReqNat_def, hreqB]; rfl
      rw [hreqNat] at h3
      rw [SNDInstance.lateness_def] at h3 hlat_pos
      omega

end ORPSolution

end PartitionLinkingGraph

/-! ### Part 3: R-ORP Initial Discretisation and Refinement Elimination -/

section ORPDiscretisationRefinement

variable {I : SNDInstance V K}

/-- Initial discretisation $\mathcal{D}_a = \{0, H\} \cup \bigcup_{a(w'w)=a} \{\min I_{w'w},
\max I_{w'w} + 1\}$ for R-ORP. -/
noncomputable def orpInitialDiscretisation (S : SNDSolution I) : TimeDiscretisation I := by
  classical
  refine
    { points := fun a₁ a₂ =>
        {0, I.horizon} ∪
          ((constructTimeExpandedGraph S).arcs.filter
            (fun e => e.1.1.1 = a₁ ∧ e.2.1.1 = a₂)).biUnion
            (fun e => {teArcIntervalMin S e.1 e.2, e.1.2 + 1})
      zero_mem := fun _ _ => Finset.mem_union_left _ (by simp)
      horizon_mem := fun _ _ => Finset.mem_union_left _ (by simp)
      le_horizon := fun a₁ a₂ t ht => ?_ }
  rcases Finset.mem_union.mp ht with ht | ht
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Nat.zero_le _
    · exact le_rfl
  · rcases Finset.mem_biUnion.mp ht with ⟨⟨w', w⟩, he, hmem⟩
    have hadj := (mem_constructTimeExpandedGraph_arcs_iff S w' w).mp (Finset.mem_filter.mp he).1
    have hlt := time_lt_horizon_of_teGraph_adj hadj
    have hmin := teArcIntervalMin_le_time hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> omega

lemma mem_orpInitialDiscretisation_iff (S : SNDSolution I) (a₁ a₂ : V) (t : ℕ) :
    t ∈ (orpInitialDiscretisation S).points a₁ a₂ ↔
      t = 0 ∨ t = I.horizon ∨
      ∃ w' w : (V × K) × ℕ, (teGraph S).Adj w' w ∧ w'.1.1 = a₁ ∧ w.1.1 = a₂ ∧
        (t = teArcIntervalMin S w' w ∨ t = w'.2 + 1) := by
  classical
  simp only [orpInitialDiscretisation, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ((rfl | rfl) | ⟨⟨w', w⟩, ⟨hadj, h1, h2⟩, ht⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨w', w, (mem_constructTimeExpandedGraph_arcs_iff S w' w).mp hadj,
        h1, h2, ht⟩)
  · rintro (rfl | rfl | ⟨w', w, hadj, h1, h2, ht⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨(w', w), ⟨(mem_constructTimeExpandedGraph_arcs_iff S w' w).mpr hadj,
        h1, h2⟩, ht⟩

namespace ORPSolution

/-- Prefix arrival time $t_i = \overline{t}(\phi_1) + \tau(P\phi_i)$ at the `i`-th vertex along
a walk $P$ in $D_\Phi$. -/
noncomputable def partWalkTime {S : SNDSolution I} (Φ : ORPSolution S) {φ₁ φₙ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ₁ φₙ) (i : ℕ) (hi : i ≤ P.length) : ℕ :=
  Φ.partLdt φ₁ + Φ.partWalkDuration (walkSplit P i hi).pref

lemma partWalkTime_def {S : SNDSolution I} (Φ : ORPSolution S) {φ₁ φₙ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ₁ φₙ) (i : ℕ) (hi : i ≤ P.length) :
    Φ.partWalkTime P i hi = Φ.partLdt φ₁ + Φ.partWalkDuration (walkSplit P i hi).pref := by rfl

lemma partWalkTime_zero {S : SNDSolution I} (Φ : ORPSolution S) {φ₁ φₙ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ₁ φₙ) (hi : 0 ≤ P.length) :
    Φ.partWalkTime P 0 hi = Φ.partLdt φ₁ := by
  rw [partWalkTime_def]
  have h0 : walkSplit P 0 hi = ⟨φ₁, ArrowWalk.nil φ₁, P, rfl, arrowWalk_nil_comp P⟩ :=
    walkSplit_zero_eq P hi
  rw [h0, partWalkDuration_nil, Nat.add_zero]

lemma partWalkTime_length {S : SNDSolution I} (Φ : ORPSolution S) {φ₁ φₙ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ₁ φₙ) (hi : P.length ≤ P.length) :
    Φ.partWalkTime P P.length hi = Φ.partLdt φ₁ + Φ.partWalkDuration P := by
  rw [partWalkTime_def, walkSplit_length_eq P hi]

lemma partWalkTime_succ {S : SNDSolution I} (Φ : ORPSolution S) {φ₁ φₙ : Φ.Part}
    (P : ArrowWalk Φ.partitionGraph.AdjHom φ₁ φₙ) (i : ℕ) (hi : i < P.length) :
    Φ.partWalkTime P (i + 1) hi =
      Φ.partWalkTime P i hi.le +
        I.travelTime (Φ.src (walkVertex P i hi.le)) (Φ.dst (walkVertex P i hi.le)) := by
  rw [partWalkTime_def, partWalkTime_def, walkSplit_pref_succ P i hi, partWalkDuration_cons,
    walkVertex_def, Nat.add_assoc]

/-- Refinement elimination lemma for R-ORP: if $P$ is a too-short path in $D_\Phi$ and the
discretisation $\mathcal{D}$ contains $t_i + 1$ on $a(\phi_i)$ for every vertex $\phi_i$ of $P$,
then $\Phi$ is not feasible for R-ORP under $\mathcal{D}$. -/
theorem not_isRORPFeasible_of_tooShort_mem {S : SNDSolution I} (Φ : ORPSolution S)
    {φ₁ φₙ : Φ.Part} (P : ArrowWalk Φ.partitionGraph.AdjHom φ₁ φₙ)
    (hts : Φ.IsTooShort P) (D : TimeDiscretisation I)
    (hmem : ∀ (i : ℕ) (hi : i ≤ P.length),
      Φ.partWalkTime P i hi + 1 ∈
        D.points (Φ.src (walkVertex P i hi)) (Φ.dst (walkVertex P i hi))) :
    ¬ Φ.IsRORPFeasible D := by
  rintro ⟨h, π, hfeas⟩
  have hinterval_le : ∀ (φ : Φ.Part) (t : ℕ),
      (h φ).1 ≤ t → t + 1 ∈ D.points (Φ.src φ) (Φ.dst φ) → (h φ).2 - 1 ≤ t := by
    intro φ t hlt hpt
    have hI := hfeas.1 φ
    rw [TimeDiscretisation.isInterval_iff] at hI
    rcases hI.2.2.2 (t + 1) hpt with h1 | h2
    · omega
    · omega
  have hstep : ∀ {φ' φ : Φ.Part}, Φ.partitionGraph.Adj φ' φ →
      (h φ).1 ≤ (h φ').2 - 1 + I.travelTime (Φ.src φ') (Φ.dst φ') := by
    rintro φ' φ ⟨w₁, w₂, w₃, hmem₁, hmem₂⟩
    have hadj₁ := Φ.subset_arcs φ'.1 φ'.2 (w₁, w₂) hmem₁
    have hadj₂ := Φ.subset_arcs φ.1 φ.2 (w₂, w₃) hmem₂
    have h1 := hfeas.2.2.2.1 w₂ w₃ hadj₂
    have h2 := hfeas.2.2.2.2.1 w₁ w₂ hadj₁
    rw [Φ.partOf_eq_of_mem hadj₂ hmem₂] at h1
    rw [Φ.partOf_eq_of_mem hadj₁ hmem₁, Φ.src_eq_of_mem hmem₁, Φ.dst_eq_of_mem hmem₁] at h2
    omega
  have hind : ∀ (i : ℕ) (hi : i ≤ P.length),
      (h (walkVertex P i hi)).2 - 1 ≤ Φ.partWalkTime P i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hv : walkVertex P 0 hi = φ₁ := walkVertex_zero P hi
      have hmin : (h (walkVertex P 0 hi)).1 ≤ Φ.partWalkTime P 0 hi := by
        rw [hv, Φ.partWalkTime_zero P hi]
        exact (hfeas.partEdt_le_max_and_min_le_partLdt φ₁).2
      exact hinterval_le (walkVertex P 0 hi) (Φ.partWalkTime P 0 hi) hmin (hmem 0 hi)
    | succ i ih =>
      intro hi
      have hilt : i < P.length := hi
      have hadj : Φ.partitionGraph.Adj (walkVertex P i hilt.le) (walkVertex P (i + 1) hilt) :=
        walkVertex_adj P i hilt
      have hmin : (h (walkVertex P (i + 1) hilt)).1 ≤ Φ.partWalkTime P (i + 1) hilt := by
        rw [Φ.partWalkTime_succ P i hilt]
        have hs := hstep hadj
        have hp := ih hilt.le
        omega
      exact hinterval_le (walkVertex P (i + 1) hilt) (Φ.partWalkTime P (i + 1) hilt)
        hmin (hmem (i + 1) hilt)
  have hlast := hind P.length le_rfl
  rw [walkVertex_length, Φ.partWalkTime_length P le_rfl] at hlast
  have hed := (hfeas.partEdt_le_max_and_min_le_partLdt φₙ).1
  rw [isTooShort_iff] at hts
  omega

/-- Corollary: the same refinement points also eliminate $\Phi$ from the stronger R-ORP
relaxation. -/
theorem not_isStrongRORPFeasible_of_tooShort_mem {S : SNDSolution I} (Φ : ORPSolution S)
    {φ₁ φₙ : Φ.Part} (P : ArrowWalk Φ.partitionGraph.AdjHom φ₁ φₙ)
    (hts : Φ.IsTooShort P) (D : TimeDiscretisation I)
    (hmem : ∀ (i : ℕ) (hi : i ≤ P.length),
      Φ.partWalkTime P i hi + 1 ∈
        D.points (Φ.src (walkVertex P i hi)) (Φ.dst (walkVertex P i hi))) :
    ¬ Φ.IsStrongRORPFeasible D := fun hs =>
  Φ.not_isRORPFeasible_of_tooShort_mem P hts D hmem hs.isRORPFeasible

end ORPSolution

end ORPDiscretisationRefinement

end Papers.arxiv_2609_39269
