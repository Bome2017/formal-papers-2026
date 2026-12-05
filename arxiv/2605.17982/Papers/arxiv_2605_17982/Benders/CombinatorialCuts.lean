module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge Varol, Tınaz Ekim, Kübra Tanınmış,
   "A Benders Decomposition Approach for the k-Defensive Domination Problem", arXiv:2605.17982,
   https://arxiv.org/abs/2605.17982. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17982.Benders.Duality
public import Mathlib.Geometry.Convex.Cone.Face.Basic

/-!
# Combinatorial Benders Feasibility Cuts, Extremity, and Strength

Formalization of Section 3.2 (combinatorial Hall-violator feasibility cuts, $L_\infty$-normalized
extreme-point characterization, repaired cone extreme-ray characterization, Remark 1 neighborhood
erratum, tighter `β = 0` cuts, cut-strength comparison, and concrete witnesses) of Varol, Ekim,
and Taninmis, *"A Benders Decomposition Approach for the k-Defensive Domination Problem"*
(`arXiv:2605.17982`), verified under standard Lean axioms.

## Main declarations

- **Combinatorial rays & cuts**: `Papers.«arxiv-2605.17982».combinatorialAlpha`,
  `Papers.«arxiv-2605.17982».combinatorialBeta`, `Papers.«arxiv-2605.17982».combinatorialRay`,
  `Papers.«arxiv-2605.17982».combinatorialRay_mem_disaggDualPolyhedron`,
  `Papers.«arxiv-2605.17982».disaggDualObj_combinatorial`,
  `Papers.«arxiv-2605.17982».disaggDualCut_combinatorial_iff`,
  `Papers.«arxiv-2605.17982».disaggDualObj_combinatorial_pos_of_hallViolator`,
  `Papers.«arxiv-2605.17982».isMPFeasible_iff_forall_hallCut`.
- **Extremity characterizations**:
  `Papers.«arxiv-2605.17982».disaggDualLInfNormalizedPolyhedron`,
  `Papers.«arxiv-2605.17982».combinatorialRay_mem_extremePoints_lInf_iff`,
  `Papers.«arxiv-2605.17982».IsExtremeRay`,
  `Papers.«arxiv-2605.17982».isExtremeRay_disaggDualPolyhedron_iff_isFaceOf`,
  `Papers.«arxiv-2605.17982».incidenceBipartite`,
  `Papers.«arxiv-2605.17982».incidenceBipartite_connected_iff_square_connected`,
  `Papers.«arxiv-2605.17982».combinatorialRay_isExtremeRay_iff`.
- **Tighter `β = 0` cuts, cut strength & witnesses**:
  `Papers.«arxiv-2605.17982».combinatorialBetaWithZeros`,
  `Papers.«arxiv-2605.17982».disaggDualCut_combinatorial_implies_withZeros`,
  `Papers.«arxiv-2605.17982».exists_strictly_tighter_combinatorialCut`,
  `Papers.«arxiv-2605.17982».combinatorialCut_mono_of_sdiff_card_le`,
  `Papers.«arxiv-2605.17982».disaggDualCut_mono_of_sdiff_card_le`,
  `Papers.«arxiv-2605.17982».strongerCut_of_hallViolators`,
  `Papers.«arxiv-2605.17982».erratum_one_cone_extremeRay_counterexample`,
  `Papers.«arxiv-2605.17982».erratum_two_remark1_neighborhood_counterexample`,
  `Papers.«arxiv-2605.17982».cycleGraph_four_benders_separation`,
  `Papers.«arxiv-2605.17982».pathGraph_three_strongerCut_witness`.

## Source correspondence

- `arXiv:2605.17982`, Section 3.2 (`\label{section:combinatorialCuts}`):
  `\label{thm:combinatorialCut}`, Remark 1, tighter `β = 0` observation, and
  `\label{prop:strongerCut}`.
- **Cone extreme-ray criterion (`\label{thm:combinatorialCut}`)**: $L_\infty$-extremity does not
  yield an extreme ray of the unnormalized cone `DSP_A` when `incidenceBipartite G S` is
  disconnected (`erratum_one_cone_extremeRay_counterexample` on `⊥ : SimpleGraph (Fin 2)`).
  Adding `S.Nonempty` and `(incidenceBipartite G S).Connected` yields
  `combinatorialRay_isExtremeRay_iff`.
- **Cut neighborhood in Remark 1**: Remark 1 writes `∑_{i ∈ N[A]} x_i ≥ |S|` instead of the true
  cut `∑_{i ∈ N[S]} x_i ≥ |S|` (`erratum_two_remark1_neighborhood_counterexample` on
  `pathGraph 3`).
-/

@[expose] public section

namespace Papers.arxiv_2605_17982

/-! ### 1. Combinatorial Rays and $L_\infty$-Normalized Extreme Points -/

section CombinatorialCuts

variable {V : Type*}

private lemma mem_finsetClosedNeighborFinset_of_mem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {i j : V} (hj : j ∈ A)
    (hij : i ∈ G.closedNeighborFinset j) : i ∈ G.finsetClosedNeighborFinset A := by
  rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  exact Finset.mem_biUnion.mpr ⟨j, hj, hij⟩

private lemma finsetClosedNeighborFinset_mono [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S T : Finset V} (hST : S ⊆ T) :
    G.finsetClosedNeighborFinset S ⊆ G.finsetClosedNeighborFinset T := by
  rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
    SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  exact Finset.biUnion_subset_biUnion_of_subset_left G.closedNeighborFinset hST

/-- Combinatorial dual `α`-vector assigning `1` on `S` and `0` on `A \ S`. -/
def combinatorialAlpha [DecidableEq V] (A S : Finset V) : ↥A → ℝ :=
  fun j ↦ if j.1 ∈ S then 1 else 0

lemma combinatorialAlpha_def [DecidableEq V] (A S : Finset V) :
    combinatorialAlpha A S = fun j ↦ if j.1 ∈ S then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma combinatorialAlpha_apply [DecidableEq V] (A S : Finset V) (j : ↥A) :
    combinatorialAlpha A S j = if j.1 ∈ S then 1 else 0 := rfl

/-- Combinatorial dual `β`-vector assigning `-1` on `N[S]` and `0` on `N[A] \ N[S]`. -/
noncomputable def combinatorialBeta [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A S : Finset V) : ↥(G.finsetClosedNeighborFinset A) → ℝ :=
  fun i ↦ if i.1 ∈ G.finsetClosedNeighborFinset S then -1 else 0

lemma combinatorialBeta_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A S : Finset V) :
    combinatorialBeta G A S =
      fun i ↦ if i.1 ∈ G.finsetClosedNeighborFinset S then (-1 : ℝ) else 0 := rfl

@[simp, grind =] lemma combinatorialBeta_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A S : Finset V) (i : ↥(G.finsetClosedNeighborFinset A)) :
    combinatorialBeta G A S i = if i.1 ∈ G.finsetClosedNeighborFinset S then -1 else 0 := rfl

/-- Combinatorial dual ray `(combinatorialAlpha A S, combinatorialBeta G A S)` for `S ⊆ A`. -/
noncomputable abbrev combinatorialRay [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A S : Finset V) : (↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ) :=
  (combinatorialAlpha A S, combinatorialBeta G A S)

/-- Any subset `S : Finset V` yields a dual-feasible vector `combinatorialRay G A S` in
`disaggDualPolyhedron G A`. -/
theorem combinatorialRay_mem_disaggDualPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A S : Finset V) :
    combinatorialRay G A S ∈ disaggDualPolyhedron G A := by
  refine ⟨fun j i hij ↦ ?_, fun i ↦ ?_⟩
  · by_cases hjS : j.1 ∈ S
    · simp [combinatorialAlpha_apply, combinatorialBeta_apply, hjS,
        mem_finsetClosedNeighborFinset_of_mem hjS hij]
    · by_cases hiNS : i.1 ∈ G.finsetClosedNeighborFinset S <;>
        simp [combinatorialAlpha_apply, combinatorialBeta_apply, hjS, hiNS]
  · by_cases hiNS : i.1 ∈ G.finsetClosedNeighborFinset S <;> simp [combinatorialBeta_apply, hiNS]

/-- Closed-form evaluation of `disaggDualObj` on the combinatorial dual vector when `S ⊆ A`. -/
theorem disaggDualObj_combinatorial [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A S : Finset V} (hSA : S ⊆ A) (x₀ : V → ℝ) :
    disaggDualObj G A x₀ (combinatorialAlpha A S) (combinatorialBeta G A S) =
      (S.card : ℝ) - ∑ i ∈ G.finsetClosedNeighborFinset S, x₀ i := by
  have hN := finsetClosedNeighborFinset_mono G hSA
  simp only [disaggDualObj_apply, combinatorialAlpha_apply, combinatorialBeta_apply]
  rw [Finset.sum_coe_sort A (fun j ↦ if j ∈ S then (1 : ℝ) else 0),
    Finset.sum_coe_sort (G.finsetClosedNeighborFinset A)
      (fun i ↦ (if i ∈ G.finsetClosedNeighborFinset S then (-1 : ℝ) else 0) * x₀ i),
    show (∑ j ∈ A, if j ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSA,
        Finset.sum_const, nsmul_eq_mul, mul_one],
    show (∑ i ∈ G.finsetClosedNeighborFinset A,
        (if i ∈ G.finsetClosedNeighborFinset S then (-1 : ℝ) else 0) * x₀ i) =
        -(∑ i ∈ G.finsetClosedNeighborFinset S, x₀ i) by
      simp_rw [ite_mul, neg_mul, one_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hN, Finset.sum_neg_distrib],
    sub_eq_add_neg]

/-- Evaluation of the combinatorial dual objective at a defender indicator `defenderIndicator D`. -/
theorem disaggDualObj_combinatorial_defenderIndicator [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A S : Finset V} (hSA : S ⊆ A) (D : Finset V) :
    disaggDualObj G A (defenderIndicator D) (combinatorialAlpha A S) (combinatorialBeta G A S) =
      (S.card : ℝ) - ((G.finsetClosedNeighborFinset S ∩ D).card : ℝ) := by
  rw [disaggDualObj_combinatorial G hSA]
  simp only [defenderIndicator_apply, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact inequality defining the combinatorial Benders cut for `S ⊆ A`:
`∑ i ∈ N[S], x i ≥ |S|`. -/
theorem disaggDualCut_combinatorial_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A S : Finset V} (hSA : S ⊆ A) (x : V → ℝ) :
    x ∈ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBeta G A S) ↔
      (S.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset S, x i := by
  rw [mem_disaggDualCut_iff, disaggDualObj_combinatorial G hSA, sub_nonpos]

/-- Strict positivity of the combinatorial dual objective at any binary `x₀` violating Hall's
condition on `S ⊆ A`. -/
theorem disaggDualObj_combinatorial_pos_of_binary [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A S : Finset V} (hSA : S ⊆ A) {x₀ : V → ℝ} (hx : IsMPCandidate x₀)
    (hviol : ((G.finsetClosedNeighborFinset S).filter fun i ↦ x₀ i = 1).card < S.card) :
    0 < disaggDualObj G A x₀ (combinatorialAlpha A S) (combinatorialBeta G A S) := by
  rw [disaggDualObj_combinatorial G hSA, show ∑ i ∈ G.finsetClosedNeighborFinset S, x₀ i =
      (((G.finsetClosedNeighborFinset S).filter fun i ↦ x₀ i = 1).card : ℝ) by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases hx i with h0 | h1 <;> [simp [h0]; simp [h1]],
    sub_pos, Nat.cast_lt]
  exact hviol

/-- Any Hall violator `S ⊆ A` (`|N[S] ∩ D| < |S|`) gives a strictly positive combinatorial dual
objective at `defenderIndicator D`. -/
theorem disaggDualObj_combinatorial_pos_of_hallViolator [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A S : Finset V} (hSA : S ⊆ A) {D : Finset V}
    (hviol : (G.finsetClosedNeighborFinset S ∩ D).card < S.card) :
    0 < disaggDualObj G A (defenderIndicator D) (combinatorialAlpha A S)
      (combinatorialBeta G A S) := by
  rw [disaggDualObj_combinatorial_defenderIndicator G hSA, sub_pos, Nat.cast_lt]; exact hviol

/-- The $L_\infty$-normalized feasible polytope of `DSP_A(x₀)`. -/
def disaggDualLInfNormalizedPolyhedron [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) : Set ((↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)) :=
  { p ∈ disaggDualPolyhedron G A |
    (∀ j : ↥A, |p.1 j| ≤ 1) ∧ (∀ i : ↥(G.finsetClosedNeighborFinset A), |p.2 i| ≤ 1) }

lemma disaggDualLInfNormalizedPolyhedron_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) : disaggDualLInfNormalizedPolyhedron G A = { p ∈ disaggDualPolyhedron G A |
      (∀ j : ↥A, |p.1 j| ≤ 1) ∧ (∀ i : ↥(G.finsetClosedNeighborFinset A), |p.2 i| ≤ 1) } := rfl

@[simp, grind =]
lemma mem_disaggDualLInfNormalizedPolyhedron_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {p : (↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)} :
    p ∈ disaggDualLInfNormalizedPolyhedron G A ↔ p ∈ disaggDualPolyhedron G A ∧
      (∀ j : ↥A, |p.1 j| ≤ 1) ∧ (∀ i : ↥(G.finsetClosedNeighborFinset A), |p.2 i| ≤ 1) := Iff.rfl

/-- Convexity of the $L_\infty$-normalized dual polytope `disaggDualLInfNormalizedPolyhedron G A`.
-/
theorem convex_disaggDualLInfNormalizedPolyhedron [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) : Convex ℝ (disaggDualLInfNormalizedPolyhedron G A) := by
  rintro p hp q hq a b ha hb hab
  refine ⟨convex_disaggDualPolyhedron G A hp.1 hq.1 ha hb hab, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [abs_le]; have := abs_le.mp (hp.2.1 j); have := abs_le.mp (hq.2.1 j); dsimp
    constructor <;> nlinarith
  · rw [abs_le]; have := abs_le.mp (hp.2.2 i); have := abs_le.mp (hq.2.2 i); dsimp
    constructor <;> nlinarith

lemma combinatorialRay_mem_disaggDualLInfNormalizedPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A S : Finset V) :
    combinatorialRay G A S ∈ disaggDualLInfNormalizedPolyhedron G A := by
  refine ⟨combinatorialRay_mem_disaggDualPolyhedron G A S, fun j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hj : j.1 ∈ S <;> simp [combinatorialAlpha_apply, hj]
  · by_cases hi : i.1 ∈ G.finsetClosedNeighborFinset S <;> simp [combinatorialBeta_apply, hi]

private lemma not_subset_split_lInf [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A S : Finset V} {j : V} (hj : j ∈ A \ S)
    (hsub : G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S) :
    ∃ p₁ p₂ : (↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ),
      p₁ ∈ disaggDualLInfNormalizedPolyhedron G A ∧ p₂ ∈ disaggDualLInfNormalizedPolyhedron G A ∧
      (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = combinatorialRay G A S ∧
      p₁.1 ⟨j, (Finset.mem_sdiff.mp hj).1⟩ = 1 := by
  obtain ⟨_, hjS⟩ := Finset.mem_sdiff.mp hj
  let α₁ : ↥A → ℝ := fun u ↦ if u.1 ∈ S ∨ u.1 = j then 1 else 0
  let α₂ : ↥A → ℝ := fun u ↦ if u.1 ∈ S then 1 else if u.1 = j then -1 else 0
  let β := combinatorialBeta G A S
  have hβ_le : ∀ i, β i ≤ 0 := (combinatorialRay_mem_disaggDualPolyhedron G A S).2
  refine ⟨(α₁, β), (α₂, β),
    ⟨⟨fun u i hui ↦ ?_, hβ_le⟩, fun u ↦ by dsimp [α₁]; split_ifs <;> norm_num,
      (combinatorialRay_mem_disaggDualLInfNormalizedPolyhedron G A S).2.2⟩,
    ⟨⟨fun u i hui ↦ ?_, hβ_le⟩, fun u ↦ by dsimp [α₂]; split_ifs <;> norm_num,
      (combinatorialRay_mem_disaggDualLInfNormalizedPolyhedron G A S).2.2⟩, ?_, by simp [α₁]⟩
  · by_cases huS : u.1 ∈ S
    · simp [α₁, β, huS, mem_finsetClosedNeighborFinset_of_mem huS hui]
    · by_cases huj : u.1 = j <;>
        [simp [α₁, β, huj, hsub (huj ▸ hui)]; simpa [α₁, huS, huj] using hβ_le i]
  · by_cases huS : u.1 ∈ S
    · simp [α₂, β, huS, mem_finsetClosedNeighborFinset_of_mem huS hui]
    · by_cases huj : u.1 = j
      · subst huj; simp only [α₂, hjS, ↓reduceIte]; linarith [hβ_le i]
      · simpa [α₂, huS, huj] using hβ_le i
  · ext u
    · dsimp [combinatorialAlpha_apply]; by_cases huS : u.1 ∈ S
      · simp [α₁, α₂, huS]; ring
      · by_cases huj : u.1 = j <;> [subst huj; skip] <;>
          [simp [α₁, α₂, hjS]; simp [α₁, α₂, huS, huj]]
    · dsimp [β, combinatorialBeta_apply]; ring

/-- **$L_\infty$-Normalized Extreme-Point Characterization.** `combinatorialRay G A S` is an extreme
point of `disaggDualLInfNormalizedPolyhedron G A` iff `N[j] ⊈ N[S]` for all `j ∈ A \ S`. -/
theorem combinatorialRay_mem_extremePoints_lInf_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A S : Finset V) :
    combinatorialRay G A S ∈ Set.extremePoints ℝ (disaggDualLInfNormalizedPolyhedron G A) ↔
      ∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S) := by
  constructor
  · intro hext j hj hsub
    obtain ⟨p₁, p₂, hp₁, hp₂, hcomb, hp1j⟩ := not_subset_split_lInf G hj hsub
    have hval := congrFun (congrArg Prod.fst
      (hext.2 hp₁ hp₂ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hcomb⟩))
      ⟨j, (Finset.mem_sdiff.mp hj).1⟩
    simp [hp1j, (Finset.mem_sdiff.mp hj).2] at hval
  · intro hN
    refine ⟨combinatorialRay_mem_disaggDualLInfNormalizedPolyhedron G A S,
      fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hβ_nS : ∀ i : ↥(G.finsetClosedNeighborFinset A),
        i.1 ∉ G.finsetClosedNeighborFinset S → p₁.2 i = 0 ∧ p₂.2 i = 0 := fun i hiNS ↦ by
      have hi := congrFun (congrArg Prod.snd hcomb) i
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        combinatorialBeta_apply, hiNS, ↓reduceIte] at hi
      exact ⟨by nlinarith [hp₁.1.2 i, hp₂.1.2 i], by nlinarith [hp₁.1.2 i, hp₂.1.2 i]⟩
    ext u
    · have hu := congrFun (congrArg Prod.fst hcomb) u
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        combinatorialAlpha_apply] at hu ⊢
      by_cases huS : u.1 ∈ S
      · simp only [huS, ↓reduceIte] at hu ⊢
        have := (abs_le.mp (hp₁.2.1 u)).2; have := (abs_le.mp (hp₂.2.1 u)).2; nlinarith
      · simp only [huS, ↓reduceIte] at hu ⊢
        obtain ⟨i₀, hi₀N, hi₀NS⟩ := Finset.not_subset.mp (hN u.1 (Finset.mem_sdiff.mpr ⟨u.2, huS⟩))
        obtain ⟨hβ₁, hβ₂⟩ := hβ_nS ⟨i₀, mem_finsetClosedNeighborFinset_of_mem u.2 hi₀N⟩ hi₀NS
        have := hp₁.1.1 u ⟨i₀, mem_finsetClosedNeighborFinset_of_mem u.2 hi₀N⟩ hi₀N
        have := hp₂.1.1 u ⟨i₀, mem_finsetClosedNeighborFinset_of_mem u.2 hi₀N⟩ hi₀N; nlinarith
    · have hi := congrFun (congrArg Prod.snd hcomb) u
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        combinatorialBeta_apply] at hi ⊢
      by_cases hiNS : u.1 ∈ G.finsetClosedNeighborFinset S
      · simp only [hiNS, ↓reduceIte] at hi ⊢
        have := (abs_le.mp (hp₁.2.2 u)).1; have := (abs_le.mp (hp₂.2.2 u)).1; nlinarith
      · simp only [hiNS, ↓reduceIte]; exact (hβ_nS u hiNS).1

/-- Sufficient condition for `combinatorialRay G A S` to be an extreme point of
`disaggDualLInfNormalizedPolyhedron G A`. -/
theorem combinatorialRay_mem_extremePoints_lInf [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A S : Finset V)
    (hN : ∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S)) :
    combinatorialRay G A S ∈ Set.extremePoints ℝ (disaggDualLInfNormalizedPolyhedron G A) :=
  (combinatorialRay_mem_extremePoints_lInf_iff G A S).mpr hN

/-- A nonzero vector `r ∈ C` generates an **extreme ray** of a cone `C`. -/
def IsExtremeRay {E : Type*} [AddCommMonoid E] [Module ℝ E] (C : Set E) (r : E) : Prop :=
  r ∈ C ∧ r ≠ 0 ∧
    ∀ u ∈ C, ∀ v ∈ C, u + v = r → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ u = a • r ∧ v = b • r

lemma isExtremeRay_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (C : Set E) (r : E) :
    IsExtremeRay C r = (r ∈ C ∧ r ≠ 0 ∧
      ∀ u ∈ C, ∀ v ∈ C, u + v = r → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ u = a • r ∧ v = b • r) := rfl

lemma isExtremeRay_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {C : Set E} {r : E} :
    IsExtremeRay C r ↔ r ∈ C ∧ r ≠ 0 ∧
      ∀ u ∈ C, ∀ v ∈ C, u + v = r → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ u = a • r ∧ v = b • r := Iff.rfl

/-- Equivalence between `IsExtremeRay (disaggDualPolyhedron G A) r` and `PointedCone.hull ℝ {r}`
being a face of `disaggDualCone G A`. -/
theorem isExtremeRay_disaggDualPolyhedron_iff_isFaceOf [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V)
    {r : (↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)} :
    IsExtremeRay (disaggDualPolyhedron G A) r ↔
      r ≠ 0 ∧ (PointedCone.hull ℝ ({r} : Set _)).IsFaceOf (disaggDualCone G A) := by
  constructor
  · rintro ⟨hrC, hr0, hdecomp⟩
    refine ⟨hr0, PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hrC)) fun {u v} hu hv huv ↦ ?_⟩
    rw [PointedCone.mem_hull_singleton] at huv ⊢; obtain ⟨t, ht0, htu⟩ := huv
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · rw [zero_smul] at htu; by_contra hu0
      exact salient_disaggDualCone G A u hu (fun h ↦ hu0 (h ▸ ⟨0, le_rfl, by simp⟩))
        (by rw [neg_eq_of_add_eq_zero_right htu.symm]; exact hv)
    · obtain ⟨a, _, ha0, _, ha, -⟩ := hdecomp _
        (smul_mem_disaggDualPolyhedron (inv_nonneg.mpr htpos.le) hu) _
        (smul_mem_disaggDualPolyhedron (inv_nonneg.mpr htpos.le) hv)
        (by rw [← smul_add, ← htu, inv_smul_smul₀ htpos.ne'])
      exact ⟨t * a, mul_nonneg htpos.le ha0, by rw [mul_smul, ← ha, smul_inv_smul₀ htpos.ne']⟩
  · rintro ⟨hr0, hface⟩
    refine ⟨hface.le (PointedCone.subset_hull rfl), hr0, fun u hu v hv huv ↦ ?_⟩
    have hr_hull : u + v ∈ PointedCone.hull ℝ ({r} : Set _) := huv ▸ PointedCone.subset_hull rfl
    obtain ⟨a, ha0, ha⟩ :=
      PointedCone.mem_hull_singleton.mp (hface.mem_of_add_mem_left hu hv hr_hull)
    obtain ⟨b, hb0, hb⟩ :=
      PointedCone.mem_hull_singleton.mp (hface.mem_of_add_mem_right hu hv hr_hull)
    exact ⟨a, b, ha0, hb0, ha.symm, hb.symm⟩

/-- Bipartite incidence graph between `S` and `N[S]` (`j ∈ S` adjacent to `i ∈ N[S]` iff
`i ∈ N[j]`). -/
noncomputable def incidenceBipartite [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : SimpleGraph (↥S ⊕ ↥(G.finsetClosedNeighborFinset S)) where
  Adj u v := match u, v with
    | Sum.inl j, Sum.inr i => i.1 ∈ G.closedNeighborFinset j.1
    | Sum.inr i, Sum.inl j => i.1 ∈ G.closedNeighborFinset j.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp] lemma incidenceBipartite_adj_inl_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (j : ↥S) (i : ↥(G.finsetClosedNeighborFinset S)) :
    (incidenceBipartite G S).Adj (Sum.inl j) (Sum.inr i) ↔
      i.1 ∈ G.closedNeighborFinset j.1 := Iff.rfl

@[simp] lemma incidenceBipartite_adj_inr_inl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (i : ↥(G.finsetClosedNeighborFinset S)) (j : ↥S) :
    (incidenceBipartite G S).Adj (Sum.inr i) (Sum.inl j) ↔
      i.1 ∈ G.closedNeighborFinset j.1 := Iff.rfl

/-- The incidence graph `incidenceBipartite G S` is bipartite. -/
theorem incidenceBipartite_isBipartite [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : (incidenceBipartite G S).IsBipartite := by
  refine SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
    ⟨Set.range Sum.inl, Set.range Sum.inr, ?_, fun u v h ↦ ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨j, rfl⟩ ⟨i, h⟩; cases h
  · cases u <;> cases v <;> first | exact False.elim h | exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ |
      exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private lemma square_induce_reachable_of_common_neighbor [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {j₁ j₂ : ↥S} {i : V}
    (h1 : i ∈ G.closedNeighborFinset j₁.1) (h2 : i ∈ G.closedNeighborFinset j₂.1) :
    (G.square.induce (S : Set V)).Reachable j₁ j₂ := by
  by_cases heq : j₁ = j₂
  · subst heq; exact SimpleGraph.Reachable.refl _
  · have hne : j₁.1 ≠ j₂.1 := fun h ↦ heq (Subtype.ext h)
    refine SimpleGraph.Adj.reachable ⟨hne, ?_⟩
    rw [SimpleGraph.mem_closedNeighborFinset] at h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2 <;>
      [exact False.elim (hne h2); exact Or.inl h2.symm;
       exact Or.inl (by simpa [h2] using h1); exact Or.inr ⟨i, h1, h2.symm⟩]

private lemma reachable_square_induce_of_walk [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {u v : ↥S ⊕ ↥(G.finsetClosedNeighborFinset S)}
    (w : (incidenceBipartite G S).Walk u v) {j₂ : ↥S} (hv : v = Sum.inl j₂) :
    (∀ j₁ : ↥S, u = Sum.inl j₁ → (G.square.induce (S : Set V)).Reachable j₁ j₂) ∧
    (∀ i : ↥(G.finsetClosedNeighborFinset S), u = Sum.inr i →
      ∀ j₁ : ↥S, i.1 ∈ G.closedNeighborFinset j₁.1 →
        (G.square.induce (S : Set V)).Reachable j₁ j₂) := by
  induction w with
  | nil =>
    refine ⟨fun j₁ h ↦ ?_, fun i h ↦ ?_⟩ <;> [cases h.symm.trans hv; cases h.symm.trans hv]
    exact SimpleGraph.Reachable.refl _
  | @cons a b c hab w' ih =>
    have ih' := ih hv
    refine ⟨fun j₁ ha ↦ ?_, fun i ha j₁ hij₁ ↦ ?_⟩
    · subst ha; cases b with | inl _ => cases hab | inr i => exact ih'.2 i rfl j₁ hab
    · subst ha; cases b with
      | inl j₃ => exact (square_induce_reachable_of_common_neighbor hij₁ hab).trans (ih'.1 j₃ rfl)
      | inr _ => cases hab

private lemma mem_biUnion_closedNeighborFinset_of_mem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (i : ↥(G.finsetClosedNeighborFinset S)) :
    ∃ j : ↥S, i.1 ∈ G.closedNeighborFinset j.1 := by
  have hi : i.1 ∈ S.biUnion G.closedNeighborFinset :=
    SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset G S ▸ i.2
  obtain ⟨j, hjS, hij⟩ := Finset.mem_biUnion.mp hi; exact ⟨⟨j, hjS⟩, hij⟩

/-- Equivalence between connectedness of `incidenceBipartite G S` and connectedness of the induced
subgraph `G.square.induce S`. -/
theorem incidenceBipartite_connected_iff_square_connected [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (incidenceBipartite G S).Connected ↔ (G.square.induce (S : Set V)).Connected := by
  constructor
  · intro hconn
    have hSne : Nonempty (S : Set V) := by
      obtain ⟨u⟩ := hconn.nonempty; cases u with
      | inl j => exact ⟨⟨j.1, j.2⟩⟩
      | inr i => obtain ⟨j, _⟩ := mem_biUnion_closedNeighborFinset_of_mem i; exact ⟨⟨j.1, j.2⟩⟩
    exact ⟨fun j₁ j₂ ↦ (reachable_square_induce_of_walk
      (hconn.preconnected (Sum.inl j₁) (Sum.inl j₂)).some rfl).1 j₁ rfl⟩
  · intro hconn; obtain ⟨j₀⟩ := hconn.nonempty
    let _ : Nonempty (↥S ⊕ ↥(G.finsetClosedNeighborFinset S)) := ⟨Sum.inl j₀⟩
    have hadj_reach : ∀ j₁ j₂ : ↥S, (G.square.induce (S : Set V)).Adj j₁ j₂ →
        (incidenceBipartite G S).Reachable (Sum.inl j₁) (Sum.inl j₂) := by
      rintro j₁ j₂ ⟨_, hadj | ⟨w, hw1, hw2⟩⟩
      · exact ((incidenceBipartite_adj_inl_inr G S j₁ ⟨j₁.1, mem_finsetClosedNeighborFinset_of_mem
          j₁.2 (G.self_mem_closedNeighborFinset j₁.1)⟩).mpr
          (G.self_mem_closedNeighborFinset j₁.1)).reachable.trans
          ((incidenceBipartite_adj_inr_inl G S _ j₂).mpr
            ((G.mem_closedNeighborFinset j₂.1 j₁.1).mpr (Or.inr hadj.symm))).reachable
      · exact ((incidenceBipartite_adj_inl_inr G S j₁ ⟨w, mem_finsetClosedNeighborFinset_of_mem
          j₁.2 ((G.mem_closedNeighborFinset j₁.1 w).mpr (Or.inr hw1))⟩).mpr
          ((G.mem_closedNeighborFinset j₁.1 w).mpr (Or.inr hw1))).reachable.trans
          ((incidenceBipartite_adj_inr_inl G S _ j₂).mpr
            ((G.mem_closedNeighborFinset j₂.1 w).mpr (Or.inr hw2.symm))).reachable
    have hreach_inl : ∀ j₁ j₂ : ↥S,
        (incidenceBipartite G S).Reachable (Sum.inl j₁) (Sum.inl j₂) := fun j₁ j₂ ↦ by
      obtain ⟨w⟩ := hconn.preconnected j₁ j₂
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hab _ ih => exact (hadj_reach _ _ hab).trans ih
    have hreach_inr : ∀ i : ↥(G.finsetClosedNeighborFinset S),
        ∃ j : ↥S, (incidenceBipartite G S).Reachable (Sum.inr i) (Sum.inl j) := fun i ↦
      let ⟨j, hij⟩ := mem_biUnion_closedNeighborFinset_of_mem i
      ⟨j, ((incidenceBipartite_adj_inr_inl G S i j).mpr hij).reachable⟩
    refine ⟨fun u v ↦ ?_⟩
    cases u <;> cases v <;> first | exact hreach_inl _ _ |
      (obtain ⟨j₂, h2⟩ := hreach_inr _; exact (hreach_inl _ j₂).trans h2.symm) |
      (obtain ⟨j₁, h1⟩ := hreach_inr _; exact h1.trans (hreach_inl j₁ _)) |
      (obtain ⟨j₁, h1⟩ := hreach_inr _; obtain ⟨j₂, h2⟩ := hreach_inr _
       exact (h1.trans (hreach_inl j₁ j₂)).trans h2.symm)

private lemma disconnected_incidenceBipartite_not_isExtremeRay [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A S : Finset V} (hSA : S ⊆ A) (hSne : S.Nonempty)
    (hnotconn : ¬ (incidenceBipartite G S).Connected) :
    ¬ IsExtremeRay (disaggDualPolyhedron G A) (combinatorialRay G A S) := by
  classical
  intro hext; obtain ⟨j₀, hj₀S⟩ := hSne
  let _ : Nonempty (↥S ⊕ ↥(G.finsetClosedNeighborFinset S)) := ⟨Sum.inl ⟨j₀, hj₀S⟩⟩
  have hnot_pre : ¬ (incidenceBipartite G S).Preconnected := fun hpre ↦ hnotconn ⟨hpre⟩
  rw [SimpleGraph.Preconnected] at hnot_pre; push Not at hnot_pre
  obtain ⟨u₀, v₀, hnoreach⟩ := hnot_pre
  have hcomp_inl : ∀ w : ↥S ⊕ ↥(G.finsetClosedNeighborFinset S),
      ∃ j : ↥S, (incidenceBipartite G S).Reachable w (Sum.inl j) := fun w ↦ match w with
    | Sum.inl j => ⟨j, SimpleGraph.Reachable.refl _⟩
    | Sum.inr i => let ⟨j, hij⟩ := mem_biUnion_closedNeighborFinset_of_mem i
      ⟨j, ((incidenceBipartite_adj_inr_inl G S i j).mpr hij).reachable⟩
  obtain ⟨ju, hju⟩ := hcomp_inl u₀; obtain ⟨jv, hjv⟩ := hcomp_inl v₀
  let S₁ : Finset V := S.filter fun j ↦
    ∃ hj : j ∈ S, (incidenceBipartite G S).Reachable (Sum.inl ju) (Sum.inl ⟨j, hj⟩)
  let S₂ : Finset V := S \ S₁
  have hju_mem : ju.1 ∈ S₁ := Finset.mem_filter.mpr ⟨ju.2, ju.2, SimpleGraph.Reachable.refl _⟩
  have hjv_mem : jv.1 ∈ S₂ := Finset.mem_sdiff.mpr ⟨jv.2, fun hmem ↦
    let ⟨_, _, hreach⟩ := Finset.mem_filter.mp hmem; hnoreach ((hju.trans hreach).trans hjv.symm)⟩
  have hdisjN : Disjoint (G.finsetClosedNeighborFinset S₁) (G.finsetClosedNeighborFinset S₂) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
      Finset.mem_biUnion] at hi1 hi2
    obtain ⟨j₁, hj₁, hij₁⟩ := hi1; obtain ⟨j₂, hj₂, hij₂⟩ := hi2
    have hj₁S := (Finset.mem_filter.mp hj₁).1; have hj₂S := (Finset.mem_sdiff.mp hj₂).1
    have hiNS := mem_finsetClosedNeighborFinset_of_mem hj₁S hij₁
    obtain ⟨_, _, hr1⟩ := Finset.mem_filter.mp hj₁
    exact (Finset.mem_sdiff.mp hj₂).2 (Finset.mem_filter.mpr ⟨hj₂S, hj₂S,
      (hr1.trans ((incidenceBipartite_adj_inl_inr G S ⟨j₁, hj₁S⟩ ⟨i, hiNS⟩).mpr hij₁).reachable
      ).trans ((incidenceBipartite_adj_inr_inl G S ⟨i, hiNS⟩ ⟨j₂, hj₂S⟩).mpr hij₂).reachable⟩)
  have hS_mem (v : V) : v ∈ S ↔ v ∈ S₁ ∨ v ∈ S₂ := by
    simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hNS_eq : G.finsetClosedNeighborFinset S =
      G.finsetClosedNeighborFinset S₁ ∪ G.finsetClosedNeighborFinset S₂ := by
    ext i; simp only [SimpleGraph.mem_finsetClosedNeighborFinset, Finset.mem_union, hS_mem]
    constructor
    · rintro ((h | h) | ⟨j, h | h, hij⟩) <;> [exact Or.inl (Or.inl h); exact Or.inr (Or.inl h);
        exact Or.inl (Or.inr ⟨j, h, hij⟩); exact Or.inr (Or.inr ⟨j, h, hij⟩)]
    · rintro ((h | ⟨j, h, hij⟩) | (h | ⟨j, h, hij⟩)) <;> [exact Or.inl (Or.inl h);
        exact Or.inr ⟨j, Or.inl h, hij⟩; exact Or.inl (Or.inr h); exact Or.inr ⟨j, Or.inr h, hij⟩]
  have hsum : combinatorialRay G A S₁ + combinatorialRay G A S₂ = combinatorialRay G A S := by
    ext x
    · dsimp only [Prod.fst_add, Pi.add_apply, combinatorialAlpha_apply]
      by_cases hx1 : x.1 ∈ S₁ <;> [simp [S₂, hx1, (Finset.mem_filter.mp hx1).1];
        by_cases hxS : x.1 ∈ S <;> simp [S₂, hx1, hxS]]
    · dsimp only [Prod.snd_add, Pi.add_apply, combinatorialBeta_apply]
      by_cases hi1 : x.1 ∈ G.finsetClosedNeighborFinset S₁
      · simp [hi1, Finset.disjoint_left.mp hdisjN hi1, hNS_eq ▸ Finset.mem_union_left _ hi1]
      · by_cases hi2 : x.1 ∈ G.finsetClosedNeighborFinset S₂
        · simp [hi1, hi2, hNS_eq ▸ Finset.mem_union_right _ hi2]
        · simp [hi1, hi2, show x.1 ∉ G.finsetClosedNeighborFinset S from fun h ↦ by
            rw [hNS_eq, Finset.mem_union] at h; exact h.elim hi1 hi2]
  obtain ⟨a, _, _, _, ha, -⟩ := hext.2.2 _ (combinatorialRay_mem_disaggDualPolyhedron G A S₁)
    _ (combinatorialRay_mem_disaggDualPolyhedron G A S₂) hsum
  have hval1 := congrFun (congrArg Prod.fst ha) ⟨ju.1, hSA ju.2⟩
  have hval2 := congrFun (congrArg Prod.fst ha) ⟨jv.1, hSA jv.2⟩
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, combinatorialAlpha_apply, hju_mem,
    ju.2, ↓reduceIte, (Finset.mem_sdiff.mp hjv_mem).2, jv.2, mul_one] at hval1 hval2
  linarith

private lemma eq_smul_combinatorialRay_of_incidence_const [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A S : Finset V} (hSA : S ⊆ A) (j₀ : ↥S)
    (hconn : (incidenceBipartite G S).Connected)
    {p : (↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)} (hp : p ∈ disaggDualPolyhedron G A)
    (hβ0 : ∀ i : ↥(G.finsetClosedNeighborFinset A),
      i.1 ∉ G.finsetClosedNeighborFinset S → p.2 i = 0)
    (hα0 : ∀ j : ↥A, j.1 ∉ S → p.1 j = 0)
    (hedge : ∀ (j : ↥S) (i : ↥(G.finsetClosedNeighborFinset S)),
      i.1 ∈ G.closedNeighborFinset j.1 →
        p.1 ⟨j.1, hSA j.2⟩ = -p.2 ⟨i.1, finsetClosedNeighborFinset_mono G hSA i.2⟩) :
    ∃ c : ℝ, 0 ≤ c ∧ p = c • combinatorialRay G A S := by
  let φ : ↥S ⊕ ↥(G.finsetClosedNeighborFinset S) → ℝ := fun w ↦ match w with
    | Sum.inl j => p.1 ⟨j.1, hSA j.2⟩
    | Sum.inr i => -p.2 ⟨i.1, finsetClosedNeighborFinset_mono G hSA i.2⟩
  have hconst : ∀ w₁ w₂, φ w₁ = φ w₂ := fun w₁ w₂ ↦ by
    obtain ⟨w⟩ := hconn.preconnected w₁ w₂
    induction w with
    | nil => rfl
    | @cons x y _ hxy _ ih =>
      exact (by cases x <;> cases y <;> first | cases hxy | exact hedge _ _ hxy |
        exact (hedge _ _ hxy).symm : φ x = φ y).trans ih
  let c := φ (Sum.inl j₀)
  have hNS₀ := mem_finsetClosedNeighborFinset_of_mem j₀.2 (G.self_mem_closedNeighborFinset j₀.1)
  refine ⟨c, by
    have heq := hconst (Sum.inl j₀) (Sum.inr ⟨j₀.1, hNS₀⟩)
    have hle := hp.2 ⟨j₀.1, finsetClosedNeighborFinset_mono G hSA hNS₀⟩
    dsimp [c, φ] at heq ⊢; linarith, ?_⟩
  ext w
  · by_cases hwS : w.1 ∈ S
    · simpa [c, φ, combinatorialAlpha_apply, hwS] using
        (hconst (Sum.inl j₀) (Sum.inl ⟨w.1, hwS⟩)).symm
    · simp [combinatorialAlpha_apply, hwS, hα0 w hwS]
  · by_cases hwNS : w.1 ∈ G.finsetClosedNeighborFinset S
    · have heq := hconst (Sum.inl j₀) (Sum.inr ⟨w.1, hwNS⟩)
      dsimp [c, φ] at heq; simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        combinatorialBeta_apply, hwNS, ↓reduceIte, mul_neg, mul_one]; linarith
    · simp [combinatorialBeta_apply, hwNS, hβ0 w hwNS]

private lemma combinatorialRay_isExtremeRay_of_N_and_conn [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A S : Finset V} (hSA : S ⊆ A) (hSne : S.Nonempty)
    (hN : ∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S))
    (hconn : (incidenceBipartite G S).Connected) :
    IsExtremeRay (disaggDualPolyhedron G A) (combinatorialRay G A S) := by
  obtain ⟨j₀, hj₀S⟩ := hSne
  refine ⟨combinatorialRay_mem_disaggDualPolyhedron G A S, fun h0 ↦ by
    have hval := congrFun (congrArg Prod.fst h0) ⟨j₀, hSA hj₀S⟩
    simp [combinatorialAlpha_apply, hj₀S] at hval, fun u hu v hv huv ↦ ?_⟩
  have hβ_nS : ∀ i : ↥(G.finsetClosedNeighborFinset A),
      i.1 ∉ G.finsetClosedNeighborFinset S → u.2 i = 0 ∧ v.2 i = 0 := fun i hiNS ↦ by
    have hi := congrFun (congrArg Prod.snd huv) i
    simp only [Prod.snd_add, Pi.add_apply, combinatorialBeta_apply, hiNS, ↓reduceIte] at hi
    exact ⟨by linarith [hu.2 i, hv.2 i], by linarith [hu.2 i, hv.2 i]⟩
  have hα_nS : ∀ j : ↥A, j.1 ∉ S → u.1 j = 0 ∧ v.1 j = 0 := fun j hjS ↦ by
    have hj := congrFun (congrArg Prod.fst huv) j
    simp only [Prod.fst_add, Pi.add_apply, combinatorialAlpha_apply, hjS, ↓reduceIte] at hj
    obtain ⟨i₀, hi₀N, hi₀NS⟩ := Finset.not_subset.mp (hN j.1 (Finset.mem_sdiff.mpr ⟨j.2, hjS⟩))
    obtain ⟨huβ, hvβ⟩ := hβ_nS ⟨i₀, mem_finsetClosedNeighborFinset_of_mem j.2 hi₀N⟩ hi₀NS
    have hu1 := hu.1 j ⟨i₀, mem_finsetClosedNeighborFinset_of_mem j.2 hi₀N⟩ hi₀N
    have hv1 := hv.1 j ⟨i₀, mem_finsetClosedNeighborFinset_of_mem j.2 hi₀N⟩ hi₀N
    exact ⟨by linarith, by linarith⟩
  have hedge : ∀ (j : ↥S) (i : ↥(G.finsetClosedNeighborFinset S)),
      i.1 ∈ G.closedNeighborFinset j.1 →
        u.1 ⟨j.1, hSA j.2⟩ = -u.2 ⟨i.1, finsetClosedNeighborFinset_mono G hSA i.2⟩ ∧
        v.1 ⟨j.1, hSA j.2⟩ = -v.2 ⟨i.1, finsetClosedNeighborFinset_mono G hSA i.2⟩ := by
    intro j i hij
    have hj := congrFun (congrArg Prod.fst huv) ⟨j.1, hSA j.2⟩
    have hi := congrFun (congrArg Prod.snd huv) ⟨i.1, finsetClosedNeighborFinset_mono G hSA i.2⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, combinatorialAlpha_apply,
      combinatorialBeta_apply, j.2, i.2, ↓reduceIte] at hj hi
    have hu_le := hu.1 ⟨j.1, hSA j.2⟩ ⟨i.1, finsetClosedNeighborFinset_mono G hSA i.2⟩ hij
    have hv_le := hv.1 ⟨j.1, hSA j.2⟩ ⟨i.1, finsetClosedNeighborFinset_mono G hSA i.2⟩ hij
    exact ⟨by linarith, by linarith⟩
  obtain ⟨a, ha0, ha⟩ := eq_smul_combinatorialRay_of_incidence_const hSA ⟨j₀, hj₀S⟩ hconn hu
    (fun i hi ↦ (hβ_nS i hi).1) (fun j hj ↦ (hα_nS j hj).1) fun j i hij ↦ (hedge j i hij).1
  obtain ⟨b, hb0, hb⟩ := eq_smul_combinatorialRay_of_incidence_const hSA ⟨j₀, hj₀S⟩ hconn hv
    (fun i hi ↦ (hβ_nS i hi).2) (fun j hj ↦ (hα_nS j hj).2) fun j i hij ↦ (hedge j i hij).2
  exact ⟨a, b, ha0, hb0, ha, hb⟩

/-- **Repaired Cone Extreme-Ray Characterization.** When `S ⊆ A` is nonempty,
`combinatorialRay G A S` is an extreme ray of `disaggDualPolyhedron G A` iff `N[j] ⊈ N[S]` for all
`j ∈ A \ S` and `incidenceBipartite G S` is connected. -/
theorem combinatorialRay_isExtremeRay_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A S : Finset V} (hSA : S ⊆ A) (hSne : S.Nonempty) :
    IsExtremeRay (disaggDualPolyhedron G A) (combinatorialRay G A S) ↔
      (∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S)) ∧
      (incidenceBipartite G S).Connected := by
  refine ⟨fun hext ↦ ⟨fun j hj hsub ↦ ?_, by_contra fun hnc ↦
      disconnected_incidenceBipartite_not_isExtremeRay G hSA hSne hnc hext⟩,
    fun ⟨hN, hconn⟩ ↦ combinatorialRay_isExtremeRay_of_N_and_conn G hSA hSne hN hconn⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hcomb, hp1j⟩ := not_subset_split_lInf G hj hsub
  obtain ⟨a, _, _, _, ha, -⟩ := hext.2.2 _ (smul_mem_disaggDualPolyhedron (by norm_num) hp₁.1)
    _ (smul_mem_disaggDualPolyhedron (by norm_num) hp₂.1) hcomb
  obtain ⟨hjA, hjS⟩ := Finset.mem_sdiff.mp hj
  have hval := congrFun (congrArg Prod.fst ha) ⟨j, hjA⟩
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, combinatorialAlpha_apply, hjS,
    ↓reduceIte, mul_zero, hp1j] at hval; norm_num at hval

/-- Sufficient cone extreme-ray criterion for `combinatorialRay G A S` via `incidenceBipartite`. -/
theorem combinatorialRay_isExtremeRay_of_connected [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A S : Finset V} (hSA : S ⊆ A) (hSne : S.Nonempty)
    (hN : ∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S))
    (hconn : (incidenceBipartite G S).Connected) :
    IsExtremeRay (disaggDualPolyhedron G A) (combinatorialRay G A S) :=
  (combinatorialRay_isExtremeRay_iff G hSA hSne).mpr ⟨hN, hconn⟩

/-- Sufficient cone extreme-ray criterion for `combinatorialRay G A S` via connectedness of
`G.square.induce S`. -/
theorem combinatorialRay_isExtremeRay_of_square_connected [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A S : Finset V} (hSA : S ⊆ A)
    (hN : ∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S))
    (hconn : (G.square.induce (S : Set V)).Connected) :
    IsExtremeRay (disaggDualPolyhedron G A) (combinatorialRay G A S) := by
  obtain ⟨x⟩ := hconn.nonempty
  exact (combinatorialRay_isExtremeRay_iff G hSA ⟨x.1, x.2⟩).mpr
    ⟨hN, (incidenceBipartite_connected_iff_square_connected G S).mpr hconn⟩

/-- Counterexample on `⊥ : SimpleGraph (Fin 2)` (`k = 2`, `A = S = Finset.univ`, `x₀ = 0`):
all $L_\infty$-extremity and separation hypotheses hold, yet `combinatorialRay` is NOT an
extreme ray of the cone `disaggDualPolyhedron G A`. -/
theorem erratum_one_cone_extremeRay_counterexample :
    let G : SimpleGraph (Fin 2) := ⊥
    let A : Finset (Fin 2) := Finset.univ; let S : Finset (Fin 2) := Finset.univ
    let x₀ : Fin 2 → ℝ := defenderIndicator (∅ : Finset (Fin 2))
    let r₀ := combinatorialRay G A ({0} : Finset (Fin 2))
    let r₁ := combinatorialRay G A ({1} : Finset (Fin 2))
    A ∈ allKAttacks (Fin 2) 2 ∧ S ⊆ A ∧
      (G.finsetClosedNeighborFinset S ∩ (∅ : Finset (Fin 2))).card < S.card ∧
      (∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S)) ∧
      combinatorialRay G A S ∈ Set.extremePoints ℝ (disaggDualLInfNormalizedPolyhedron G A) ∧
      ¬ IsExtremeRay (disaggDualPolyhedron G A) (combinatorialRay G A S) ∧
      r₀ ∈ disaggDualPolyhedron G A ∧ r₁ ∈ disaggDualPolyhedron G A ∧
      r₀ + r₁ = combinatorialRay G A S ∧
      0 < disaggDualObj G A x₀ r₀.1 r₀.2 ∧ 0 < disaggDualObj G A x₀ r₁.1 r₁.2 ∧
      (∀ a : ℝ, r₀ ≠ a • combinatorialRay G A S) ∧
      (∀ b : ℝ, r₁ ≠ b • combinatorialRay G A S) := by
  intro G A S x₀ r₀ r₁
  have hN : ∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S) :=
    fun j hj ↦ by simp [A, S] at hj
  have hr₀ := combinatorialRay_mem_disaggDualPolyhedron G A {0}
  have hr₁ := combinatorialRay_mem_disaggDualPolyhedron G A {1}
  have hsum : r₀ + r₁ = combinatorialRay G A S := by
    ext j <;> [fin_cases j <;> simp [r₀, r₁, combinatorialAlpha_apply, S];
      (rcases j with ⟨jv, _⟩; fin_cases jv <;> simp [r₀, r₁, combinatorialBeta_apply, G, S])]
  have hnot (T : Finset (Fin 2)) (i₀ i₁ : Fin 2) (hi₀ : i₀ ∈ T) (hi₁ : i₁ ∉ T) :
      ∀ a : ℝ, combinatorialRay G A T ≠ a • combinatorialRay G A S := fun a ha ↦ by
    have h0 := congrFun (congrArg Prod.fst ha) ⟨i₀, by simp [A]⟩
    have h1 := congrFun (congrArg Prod.fst ha) ⟨i₁, by simp [A]⟩
    simp only [combinatorialAlpha_apply, hi₀, hi₁, ↓reduceIte, Prod.smul_fst, Pi.smul_apply,
      smul_eq_mul, S, Finset.mem_univ, mul_one] at h0 h1; linarith
  have hnot0 := hnot {0} 0 1 (by decide) (by decide)
  refine ⟨by rw [mem_allKAttacks_iff]; decide, Finset.Subset.rfl, by simp [S], hN,
    combinatorialRay_mem_extremePoints_lInf G A S hN,
    fun hext ↦ by obtain ⟨a, _, _, _, ha, -⟩ := hext.2.2 r₀ hr₀ r₁ hr₁ hsum; exact hnot0 a ha,
    hr₀, hr₁, hsum,
    disaggDualObj_combinatorial_pos_of_hallViolator G (Finset.subset_univ _) (by simp),
    disaggDualObj_combinatorial_pos_of_hallViolator G (Finset.subset_univ _) (by simp),
    hnot0, hnot {1} 1 0 (by decide) (by decide)⟩

end CombinatorialCuts

/-! ### 2. Hall Equivalence, Remark 1 Erratum, Tighter `β = 0` Cuts, and Cut Strength -/

section CutComparisonAndStrength

variable {V : Type*}

/-- Failure of `D` to defend `A` in `G` is equivalent to the existence of a Hall violator
`S ⊆ A` satisfying `|N[S] ∩ D| < |S|`. -/
private lemma not_defends_iff_exists_hallViolator [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D A : Finset V) : ¬ G.Defends (D : Set V) (A : Set V) ↔
      ∃ S ⊆ A, (G.finsetClosedNeighborFinset S ∩ D).card < S.card := by
  rw [G.defends_coe_iff_hall D A]; push Not; rfl

/-- Exact master feasibility `IsMPFeasible G k x` holds iff `x` is binary and satisfies all
combinatorial Hall feasibility cuts for all `S ⊆ A` and `A ∈ allKAttacks V k`. -/
theorem isMPFeasible_iff_forall_hallCut [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ℝ) : IsMPFeasible G k x ↔ IsMPCandidate x ∧ ∀ A ∈ allKAttacks V k, ∀ S ⊆ A,
      x ∈ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBeta G A S) := by
  refine ⟨fun hx ↦ ⟨hx.1, fun A hA S _ ↦
      disaggDualCut_valid G k hA (combinatorialRay_mem_disaggDualPolyhedron G A S) hx⟩,
    fun ⟨hx, hcuts⟩ ↦ ?_⟩
  obtain ⟨D, rfl⟩ := exists_finset_eq_defenderIndicator hx
  rw [isMPFeasible_defenderIndicator_iff, SimpleGraph.isKDefensiveDominatingSet_iff]
  intro A hA; rw [G.defends_coe_iff_hall D A]; intro S hSA
  have hcut :=
    (disaggDualCut_combinatorial_iff G hSA _).mp (hcuts A (mem_allKAttacks_iff.mpr hA) S hSA)
  rwa [show ∑ i ∈ G.finsetClosedNeighborFinset S, defenderIndicator D i =
      ((G.finsetClosedNeighborFinset S ∩ D).card : ℝ) by
    simp only [defenderIndicator_apply, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one], Nat.cast_le] at hcut

/-- Absence of Hall violators `S ⊆ A` implies defense and nonpositive dual objective on all of
`disaggDualPolyhedron G A` and on every combinatorial ray. -/
theorem disaggDualObj_le_zero_of_no_hallViolator [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {D A : Finset V} (hno : ∀ S ⊆ A, ¬ (G.finsetClosedNeighborFinset S ∩ D).card < S.card) :
    G.Defends (D : Set V) (A : Set V) ∧
      (∀ p ∈ disaggDualPolyhedron G A, disaggDualObj G A (defenderIndicator D) p.1 p.2 ≤ 0) ∧
      (∀ S ⊆ A, disaggDualObj G A (defenderIndicator D) (combinatorialAlpha A S)
        (combinatorialBeta G A S) ≤ 0) :=
  let hdef := (G.defends_coe_iff_hall D A).mpr fun S hSA ↦ not_lt.mp (hno S hSA)
  let hdual := (defends_iff_forall_disaggDualObj_le_zero G D A).mp hdef
  ⟨hdef, hdual, fun S _ ↦ hdual _ (combinatorialRay_mem_disaggDualPolyhedron G A S)⟩

lemma combinatorialCut_implies_attackNeighborhood_sum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A S : Finset V} (hSA : S ⊆ A) {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hcut : (S.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset S, x i) :
    (S.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset A, x i :=
  hcut.trans (Finset.sum_le_sum_of_subset_of_nonneg (finsetClosedNeighborFinset_mono G hSA)
    fun i _ _ ↦ hx0 i)

/-- Counterexample on `pathGraph 3` (`k = 2`, `A = {0, 2}`, `S = {0}`, `D = {2}`): `1_D` is cut
off by `∑_{i ∈ N[S]} x_i ≥ |S|`, yet satisfies the weaker inequality `∑_{i ∈ N[A]} x_i ≥ |S|`. -/
theorem erratum_two_remark1_neighborhood_counterexample :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let A : Finset (Fin 3) := {0, 2}; let S : Finset (Fin 3) := {0}; let D : Finset (Fin 3) := {2}
    let x₀ : Fin 3 → ℝ := defenderIndicator D
    A ∈ allKAttacks (Fin 3) 2 ∧ S ⊆ A ∧
      (∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S)) ∧
      IsExtremeRay (disaggDualPolyhedron G A) (combinatorialRay G A S) ∧
      (G.finsetClosedNeighborFinset S ∩ D).card < S.card ∧
      0 < disaggDualObj G A x₀ (combinatorialAlpha A S) (combinatorialBeta G A S) ∧
      x₀ ∉ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBeta G A S) ∧
      (S.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset A, x₀ i := by
  intro G A S D x₀
  have hNS : G.finsetClosedNeighborFinset S = {0, 1} := by
    ext v; fin_cases v <;> simp [S, G, SimpleGraph.pathGraph_adj]
  have hNA : G.finsetClosedNeighborFinset A = {0, 1, 2} := by
    ext v; fin_cases v <;> simp [A, G, SimpleGraph.pathGraph_adj]
  have hN : ∀ j ∈ A \ S, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset S) := by
    intro j hj; simp only [A, S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj.1 with rfl | rfl
    · exact False.elim (hj.2 rfl)
    · rw [hNS, Finset.not_subset]; exact ⟨2, G.self_mem_closedNeighborFinset 2, by decide⟩
  have hconn : (G.square.induce (S : Set (Fin 3))).Connected := by
    let _ : Nonempty (S : Set (Fin 3)) := ⟨⟨0, by simp [S]⟩⟩
    exact ⟨fun u v ↦ by
      rw [show u = v from Subtype.ext ((Finset.mem_singleton.mp u.2).trans
        (Finset.mem_singleton.mp v.2).symm)]⟩
  have hviol : (G.finsetClosedNeighborFinset S ∩ D).card < S.card := by rw [hNS]; decide
  have hpos := disaggDualObj_combinatorial_pos_of_hallViolator G (by decide : S ⊆ A) hviol
  refine ⟨by rw [mem_allKAttacks_iff]; decide, by decide, hN,
    combinatorialRay_isExtremeRay_of_square_connected G (by decide : S ⊆ A) hN hconn, hviol, hpos,
    fun hcut ↦ not_le_of_gt hpos hcut, ?_⟩
  rw [hNA]; calc (S.card : ℝ) = 1 := by simp [S]
    _ = x₀ 2 := by simp [x₀, D, defenderIndicator_apply]
    _ ≤ ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), x₀ i := Finset.single_le_sum (fun i _ ↦ by
      by_cases hi : i ∈ D <;> simp [x₀, defenderIndicator_apply, hi]) (by decide)

/-- Variant of `combinatorialBeta` setting `β_i = -1` both on `N[S]` and where `x₀ i = 0`. -/
noncomputable def combinatorialBetaWithZeros [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A S : Finset V) (x₀ : V → ℝ) : ↥(G.finsetClosedNeighborFinset A) → ℝ :=
  fun i ↦ if i.1 ∈ G.finsetClosedNeighborFinset S ∨ x₀ i.1 = 0 then -1 else 0

lemma combinatorialBetaWithZeros_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A S : Finset V) (x₀ : V → ℝ) : combinatorialBetaWithZeros G A S x₀ =
      fun i ↦ if i.1 ∈ G.finsetClosedNeighborFinset S ∨ x₀ i.1 = 0 then (-1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma combinatorialBetaWithZeros_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A S : Finset V) (x₀ : V → ℝ) (i : ↥(G.finsetClosedNeighborFinset A)) :
    combinatorialBetaWithZeros G A S x₀ i =
      if i.1 ∈ G.finsetClosedNeighborFinset S ∨ x₀ i.1 = 0 then -1 else 0 := rfl

private lemma combinatorialBetaWithZeros_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A S : Finset V) (x₀ : V → ℝ) (i : ↥(G.finsetClosedNeighborFinset A)) :
    combinatorialBetaWithZeros G A S x₀ i ≤ combinatorialBeta G A S i := by
  by_cases h1 : i.1 ∈ G.finsetClosedNeighborFinset S
  · simp [combinatorialBetaWithZeros_apply, combinatorialBeta_apply, h1]
  · by_cases h2 : x₀ i.1 = 0 <;>
      simp [combinatorialBetaWithZeros_apply, combinatorialBeta_apply, h1, h2]

/-- Dual feasibility of the zero-augmented combinatorial ray `(α̂, combinatorialBetaWithZeros)`. -/
theorem combinatorialRayWithZeros_mem_disaggDualPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A S : Finset V) (x₀ : V → ℝ) :
    (combinatorialAlpha A S, combinatorialBetaWithZeros G A S x₀) ∈ disaggDualPolyhedron G A :=
  let hbase := combinatorialRay_mem_disaggDualPolyhedron G A S
  ⟨fun j i hij ↦ by linarith [hbase.1 j i hij, combinatorialBetaWithZeros_le G A S x₀ i],
    fun i ↦ (combinatorialBetaWithZeros_le G A S x₀ i).trans (hbase.2 i)⟩

/-- At the separation point `x₀`, zero-augmenting `β` does not change the violation objective. -/
theorem disaggDualObj_combinatorialWithZeros_at_base [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A S : Finset V) (x₀ : V → ℝ) :
    disaggDualObj G A x₀ (combinatorialAlpha A S) (combinatorialBetaWithZeros G A S x₀) =
      disaggDualObj G A x₀ (combinatorialAlpha A S) (combinatorialBeta G A S) := by
  simp only [disaggDualObj_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : i.1 ∈ G.finsetClosedNeighborFinset S
  · simp [combinatorialBetaWithZeros_apply, combinatorialBeta_apply, h1]
  · by_cases h2 : x₀ i.1 = 0 <;>
      simp [combinatorialBetaWithZeros_apply, combinatorialBeta_apply, h1, h2]

/-- For every nonnegative `x`, setting `β_i = 0` on `N[A] \ N[S]` defines a tighter (stronger)
feasibility cut than setting `β_i = -1` where `x₀ i = 0`. -/
theorem disaggDualCut_combinatorial_implies_withZeros [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A S : Finset V) (x₀ : V → ℝ) {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hcut : x ∈ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBeta G A S)) :
    x ∈ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBetaWithZeros G A S x₀) :=
  (add_le_add_right (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (combinatorialBetaWithZeros_le G A S x₀ i) (hx0 i.1)) _).trans hcut

/-- Strict dominance witness for `β_i = 0` over `β_i = -1` on `N[A] \ N[S]` where `x₀ i = 0`. -/
theorem exists_strictly_tighter_combinatorialCut :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let A : Finset (Fin 3) := {0, 2}; let S : Finset (Fin 3) := {0}; let x₀ : Fin 3 → ℝ := 0
    let x : Fin 3 → ℝ := defenderIndicator ({2} : Finset (Fin 3))
    IsMPCandidate x ∧
      x ∈ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBetaWithZeros G A S x₀) ∧
      x ∉ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBeta G A S) := by
  intro G A S x₀ x
  have hNS : G.finsetClosedNeighborFinset S = {0, 1} := by
    ext v; fin_cases v <;> simp [S, G, SimpleGraph.pathGraph_adj]
  have hNA : G.finsetClosedNeighborFinset A = {0, 1, 2} := by
    ext v; fin_cases v <;> simp [A, G, SimpleGraph.pathGraph_adj]
  refine ⟨isMPCandidate_defenderIndicator {2}, ?_, ?_⟩
  · rw [mem_disaggDualCut_iff, disaggDualObj_def,
      show ∑ j : ↥A, combinatorialAlpha A S j = 1 by
        simp only [combinatorialAlpha_apply]
        rw [Finset.sum_coe_sort A (fun j ↦ if j ∈ S then (1 : ℝ) else 0)]; simp [A, S],
      show ∑ i : ↥(G.finsetClosedNeighborFinset A),
          combinatorialBetaWithZeros G A S x₀ i * x i.1 = -1 by
        rw [Finset.sum_eq_single ⟨2, by rw [hNA]; decide⟩]
        · simp [x₀, x, defenderIndicator_apply, combinatorialBetaWithZeros_apply]
        · intro i _ hne; have hi2 : i.1 ≠ 2 := fun h ↦ hne (Subtype.ext h)
          simp [x, defenderIndicator_apply, hi2]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))]; norm_num
  · rw [disaggDualCut_combinatorial_iff G (by decide : S ⊆ A), hNS,
      show ∑ i ∈ ({0, 1} : Finset (Fin 3)), x i = 0 by simp [x, defenderIndicator_apply]]; simp [S]

/-- **Cut Strength Comparison (Core Inequality).** -/
theorem combinatorialCut_mono_of_sdiff_card_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S S' : Finset V} (hSS' : S ⊆ S')
    (hcard : (G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S).card ≤
      (S' \ S).card) {x : V → ℝ}
    (hx : ∀ i ∈ G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S, x i ≤ 1)
    (hcut : (S'.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset S', x i) :
    (S.card : ℝ) ≤ ∑ i ∈ G.finsetClosedNeighborFinset S, x i := by
  have hpart_N : ∑ i ∈ G.finsetClosedNeighborFinset S', x i =
      (∑ i ∈ G.finsetClosedNeighborFinset S, x i) +
      ∑ i ∈ G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S, x i := by
    rw [add_comm, Finset.sum_sdiff (finsetClosedNeighborFinset_mono G hSS')]
  have hsum_le : ∑ i ∈ G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S, x i ≤
      ((G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S).card : ℝ) :=
    (Finset.sum_le_sum hx).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
  have hpart_S : (S'.card : ℝ) = (S.card : ℝ) + ((S' \ S).card : ℝ) := by
    exact_mod_cast (by rw [add_comm, Finset.card_sdiff_add_card_eq_card hSS'] :
      S'.card = S.card + (S' \ S).card)
  have hcard_R : ((G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S).card : ℝ) ≤
      ((S' \ S).card : ℝ) := Nat.cast_le.mpr hcard
  linarith

/-- **Cut Strength Comparison (`DSP_A` Cut Form).** -/
theorem disaggDualCut_mono_of_sdiff_card_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A S S' : Finset V} (hSA : S ⊆ A) (hS'A : S' ⊆ A) (hSS' : S ⊆ S')
    (hcard : (G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S).card ≤
      (S' \ S).card) {x : V → ℝ} (hx : IsMPCandidate x)
    (hcut : x ∈ disaggDualCut G A (combinatorialAlpha A S') (combinatorialBeta G A S')) :
    x ∈ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBeta G A S) := by
  rw [disaggDualCut_combinatorial_iff G hSA]; rw [disaggDualCut_combinatorial_iff G hS'A] at hcut
  exact combinatorialCut_mono_of_sdiff_card_le G hSS' hcard
    (fun i _ ↦ (hx i).elim (fun h0 ↦ h0.symm ▸ zero_le_one) fun h1 ↦ h1.le) hcut

/-- **Cut Strength Comparison for Hall Violators.** -/
theorem strongerCut_of_hallViolators [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A S S' D : Finset V} (hSA : S ⊆ A) (hS'A : S' ⊆ A) (hSS' : S ⊂ S')
    (hViolS : (G.finsetClosedNeighborFinset S ∩ D).card < S.card)
    (hViolS' : (G.finsetClosedNeighborFinset S' ∩ D).card < S'.card)
    (hcard : (G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S).card ≤
      (S' \ S).card) :
    0 < disaggDualObj G A (defenderIndicator D) (combinatorialAlpha A S)
        (combinatorialBeta G A S) ∧
      0 < disaggDualObj G A (defenderIndicator D) (combinatorialAlpha A S')
        (combinatorialBeta G A S') ∧
      ∀ x : V → ℝ, IsMPCandidate x →
        x ∈ disaggDualCut G A (combinatorialAlpha A S') (combinatorialBeta G A S') →
        x ∈ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBeta G A S) :=
  ⟨disaggDualObj_combinatorial_pos_of_hallViolator G hSA hViolS,
    disaggDualObj_combinatorial_pos_of_hallViolator G hS'A hViolS',
    fun _ hx hcut ↦ disaggDualCut_mono_of_sdiff_card_le G hSA hS'A hSS'.subset hcard hx hcut⟩

end CutComparisonAndStrength

/-! ### 3. Concrete Witnesses on `cycleGraph 4` and `pathGraph 3` -/

section Witnesses

/-- Concrete Benders separation witness on `cycleGraph 4` (`k = 3`). -/
theorem cycleGraph_four_benders_separation :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4; let A : Finset (Fin 4) := {0, 2, 3}
    let ray := combinatorialRay G A A; let cut := disaggDualCut G A ray.1 ray.2
    let mp : MasterProblem (Fin 4) := { graph := G, k := 3, cuts := {cut} }
    A ∈ allKAttacks (Fin 4) 3 ∧ IsExtremeRay (disaggDualPolyhedron G A) ray ∧
      mp.IsValidCut cut ∧ ¬ mp.IsFeasible (defenderIndicator ({0, 1} : Finset (Fin 4))) ∧
      mp.IsFeasible (defenderIndicator ({0, 1, 2} : Finset (Fin 4))) ∧
      IsMPFeasible G 3 (defenderIndicator ({0, 1, 2} : Finset (Fin 4))) := by
  intro G A ray cut mp
  have hA : A ∈ allKAttacks (Fin 4) 3 := by rw [mem_allKAttacks_iff]; decide
  have hN : ∀ j ∈ A \ A, ¬ (G.closedNeighborFinset j ⊆ G.finsetClosedNeighborFinset A) :=
    fun j hj ↦ by simp at hj
  have hconn : (incidenceBipartite G A).Connected := by
    let _ : Nonempty (↥A ⊕ ↥(G.finsetClosedNeighborFinset A)) := ⟨Sum.inl ⟨0, by decide⟩⟩
    let v3 : ↥A ⊕ ↥(G.finsetClosedNeighborFinset A) :=
      Sum.inr ⟨3, mem_finsetClosedNeighborFinset_of_mem (by decide)
        (G.self_mem_closedNeighborFinset 3)⟩
    have hreach_inl : ∀ j : ↥A, (incidenceBipartite G A).Reachable (Sum.inl j) v3 := by
      rintro ⟨jv, hjv⟩; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hjv
      rcases hjv with rfl | rfl | rfl
      · exact ((incidenceBipartite_adj_inl_inr G A ⟨0, by decide⟩ _).mpr
          ((G.mem_closedNeighborFinset 0 3).mpr (Or.inr (by decide)))).reachable
      · exact ((incidenceBipartite_adj_inl_inr G A ⟨2, by decide⟩ _).mpr
          ((G.mem_closedNeighborFinset 2 3).mpr (Or.inr (by decide)))).reachable
      · exact ((incidenceBipartite_adj_inl_inr G A ⟨3, by decide⟩ _).mpr
          (G.self_mem_closedNeighborFinset 3)).reachable
    have hreach_all : ∀ u, (incidenceBipartite G A).Reachable u v3 := fun u ↦ match u with
      | Sum.inl j => hreach_inl j
      | Sum.inr i => let ⟨j, hij⟩ := mem_biUnion_closedNeighborFinset_of_mem i
        ((incidenceBipartite_adj_inr_inl G A i j).mpr hij).reachable.trans (hreach_inl j)
    exact ⟨fun u v ↦ (hreach_all u).trans (hreach_all v).symm⟩
  have hvalid : mp.IsValidCut cut := fun _ hx ↦
    disaggDualCut_valid G 3 hA (combinatorialRay_mem_disaggDualPolyhedron G A A) hx
  have hmp_good : IsMPFeasible G 3 (defenderIndicator ({0, 1, 2} : Finset (Fin 4))) :=
    (isMPFeasible_defenderIndicator_iff G 3 {0, 1, 2}).mpr
      SimpleGraph.isKDefensiveDominatingSet_cycleGraph_four_three
  refine ⟨hA,
    combinatorialRay_isExtremeRay_of_connected G Finset.Subset.rfl ⟨0, by decide⟩ hN hconn,
    hvalid, fun hfeas ↦ ?_, mp.isMPFeasible_imp_isFeasible_of_valid
      (fun _ hC ↦ (Set.mem_singleton_iff.mp hC) ▸ hvalid) hmp_good, hmp_good⟩
  have hcut := hfeas.2 cut (Set.mem_singleton cut); rw [mem_disaggDualCut_iff] at hcut
  linarith [disaggDualObj_combinatorial_pos_of_hallViolator G (A := A) (S := A) (D := {0, 1})
    Finset.Subset.rfl ((Finset.card_le_card Finset.inter_subset_right).trans_lt (by decide))]

/-- Concrete witness for `strongerCut_of_hallViolators` on `pathGraph 3`. -/
theorem pathGraph_three_strongerCut_witness :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3; let A : Finset (Fin 3) := Finset.univ
    let S : Finset (Fin 3) := {0}; let S' : Finset (Fin 3) := Finset.univ
    let D : Finset (Fin 3) := ∅; let x' : Fin 3 → ℝ := defenderIndicator ({0, 2} : Finset (Fin 3))
    S ⊂ S' ∧ (G.finsetClosedNeighborFinset S' ∩ D).card < S'.card ∧
      (G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S).card ≤ (S' \ S).card ∧
      x' ∈ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBeta G A S) ∧
      x' ∉ disaggDualCut G A (combinatorialAlpha A S') (combinatorialBeta G A S') ∧
      (∀ x : Fin 3 → ℝ, IsMPCandidate x →
        x ∈ disaggDualCut G A (combinatorialAlpha A S') (combinatorialBeta G A S') →
        x ∈ disaggDualCut G A (combinatorialAlpha A S) (combinatorialBeta G A S)) := by
  intro G A S S' D x'
  have hNS : G.finsetClosedNeighborFinset S = {0, 1} := by
    ext v; fin_cases v <;> simp [S, G, SimpleGraph.pathGraph_adj]
  have hNS' : G.finsetClosedNeighborFinset S' = Finset.univ := by
    ext v; fin_cases v <;> simp [S', G, SimpleGraph.pathGraph_adj]
  have hSS' : S ⊂ S' := by decide
  have hcard : (G.finsetClosedNeighborFinset S' \ G.finsetClosedNeighborFinset S).card ≤
      (S' \ S).card := by rw [hNS, hNS']; decide
  have hviolS : (G.finsetClosedNeighborFinset S ∩ D).card < S.card := by simp [D, S]
  have hviolS' : (G.finsetClosedNeighborFinset S' ∩ D).card < S'.card := by simp [D, S']
  refine ⟨hSS', hviolS', hcard, ?_, ?_, (strongerCut_of_hallViolators G (by decide : S ⊆ A)
      Finset.Subset.rfl hSS' hviolS hviolS' hcard).2.2⟩
  · rw [disaggDualCut_combinatorial_iff G (by decide : S ⊆ A), hNS,
      Finset.sum_insert (by decide), Finset.sum_singleton]; simp [x', defenderIndicator_apply, S]
  · rw [disaggDualCut_combinatorial_iff G Finset.Subset.rfl, hNS', show (S'.card : ℝ) = 3 by
        simp [S'], show ∑ i ∈ (Finset.univ : Finset (Fin 3)), x' i = 2 by
        rw [Fin.sum_univ_three]; simp [x', defenderIndicator_apply]; norm_num]; norm_num

end Witnesses

end Papers.arxiv_2605_17982
