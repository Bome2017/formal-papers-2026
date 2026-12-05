module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarIncidence.GeometricDrawing
public import Papers.arxiv_2605_11288.Defs
public import Papers.arxiv_2605_11288.SwitchConfigs

import PaperLib.Combinatorics.PlanarIncidence.GeometricCrossingPillars
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Crossing Thresholds, Dense Component Pairs, and Geometric Switch Extraction

Geometric crossing/disjointness thresholds, the dense two-cycle component extraction claim, and
the geometric switch-configuration extraction used in Section 5.3 (`sec:switches`, Lemma 11
`lm:switch`) of Alberto Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg,
*"On $2$-factors of Hamiltonian graphs"* (`arXiv:2605.11288`), inside
`namespace Papers.arxiv_2605_11288`:

1. **Geometric crossing and disjointness thresholds** (`lm_crossing`, `lm_noncrossing`):
   paper-level statements of Lemma 5 (`lm:crossing`) and Lemma 6 (`lm:noncrossing`), delegating to
   the published `PaperLib` pillars `SimpleGraph.aapps_three_pairwise_crossing` and
   `SimpleGraph.gkk_three_pairwise_disconnected`.
2. **Component edge sets, ordered implanted-$C_4$ counts, and Claim 3** (`compEdges`,
   `implantedPairCount`, `claim_two_cycles`): proved strictly under standard Lean axioms.
3. **Geometric switch-configuration extraction** (`SwitchConfiguration`,
   `extract_switch_config_of_claim_2cycles`): extracts one of the four $C_4$-switch chord
   configurations on cyclic component parameterizations using convex parabola and two-line
   bipartite straight-line drawings.

## Main declarations

- `Papers.arxiv_2605_11288.lm_crossing`
- `Papers.arxiv_2605_11288.lm_noncrossing`
- `Papers.arxiv_2605_11288.compEdges`
- `Papers.arxiv_2605_11288.implantedPairCount`
- `Papers.arxiv_2605_11288.claim_two_cycles`
- `Papers.arxiv_2605_11288.SwitchConfiguration`
- `Papers.arxiv_2605_11288.extract_switch_config_of_claim_2cycles`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 4.3 (`main.tex:705-707`): Lemma 5 (`lm:crossing`) -> `lm_crossing`.
  - Section 4.3 (`main.tex:711-713`): Lemma 6 (`lm:noncrossing`) -> `lm_noncrossing`.
  - Section 5.3 (`main.tex:1010-1044`): Claim 3 (`claim:2cycles`) -> `claim_two_cycles`.
  - Section 5.3 (`main.tex:1046-1075, 1347-1356`): red/blue geometric extraction for the four
    reconfiguration cases of Lemma 11 (`lm:switch`) -> `extract_switch_config_of_claim_2cycles`.
-/

public section

namespace Papers.arxiv_2605_11288

open Set SimpleGraph

universe u

/-! ### Section 1: Geometric Crossing and Disjointness Thresholds -/

section GeometricThresholds

/-- There exists an absolute constant `c > 0` such that every straight-line drawing of a nonempty
finite simple graph `G` on `V` with at least `c * |V|` edges contains three pairwise crossing
edges. -/
theorem lm_crossing :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
        (ν : V → EuclideanSpace ℝ (Fin 2)),
        G.IsGeneralPositionDrawing ν →
        c * (Fintype.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
        ∃ e₁ e₂ e₃ : Sym2 V,
          G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃ :=
  SimpleGraph.aapps_three_pairwise_crossing.{u}

/-- Every straight-line drawing of a finite simple graph `G` on `V` with at least `3 * |V| + 1`
edges contains three pairwise disconnected edges. -/
theorem lm_noncrossing {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) (hD : G.IsGeneralPositionDrawing ν)
    (hedges : 3 * Fintype.card V + 1 ≤ G.edgeSet.ncard) :
    ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesDisconnected ν e₁ e₂ ∧ G.EdgesDisconnected ν e₁ e₃ ∧
      G.EdgesDisconnected ν e₂ e₃ :=
  SimpleGraph.gkk_three_pairwise_disconnected G ν hD hedges

end GeometricThresholds

/-! ### Section 2: Component Edge Sets and Dense Component Pairs -/

section ClaimTwoCycles

/-- The set of edges of `F` whose endpoints all belong to the connected component `K`. -/
def compEdges {V : Type*} (F : SimpleGraph V) (K : F.ConnectedComponent) : Set (Sym2 V) :=
  {e ∈ F.edgeSet | ∀ v ∈ e, F.connectedComponentMk v = K}

/-- Definitional equation for `compEdges`. -/
theorem compEdges_def {V : Type*} (F : SimpleGraph V) (K : F.ConnectedComponent) :
    compEdges F K = {e ∈ F.edgeSet | ∀ v ∈ e, F.connectedComponentMk v = K} := by
  rfl

/-- Membership characterization for `compEdges`. -/
@[simp]
theorem mem_compEdges_iff {V : Type*} {F : SimpleGraph V} {K : F.ConnectedComponent}
    {e : Sym2 V} :
    e ∈ compEdges F K ↔ e ∈ F.edgeSet ∧ ∀ v ∈ e, F.connectedComponentMk v = K := by
  rfl

/-- Component edges form a subset of the edge set of `F`. -/
theorem compEdges_subset_edgeSet {V : Type*} (F : SimpleGraph V) (K : F.ConnectedComponent) :
    compEdges F K ⊆ F.edgeSet :=
  fun _ he ↦ (mem_compEdges_iff.mp he).1

/-- Distinct connected components have disjoint edge sets. -/
theorem compEdges_disjoint {V : Type*} {F : SimpleGraph V} {K₁ K₂ : F.ConnectedComponent}
    (hne : K₁ ≠ K₂) : Disjoint (compEdges F K₁) (compEdges F K₂) := by
  rw [Set.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with | _ u v =>
  have h1' := (mem_compEdges_iff.mp h1).2 u (Sym2.mem_mk_left u v)
  have h2' := (mem_compEdges_iff.mp h2).2 u (Sym2.mem_mk_left u v)
  exact hne (h1'.symm.trans h2')

/-- The edge sets of all connected components partition `F.edgeSet`. -/
theorem iUnion_compEdges {V : Type*} (F : SimpleGraph V) :
    (⋃ K : F.ConnectedComponent, compEdges F K) = F.edgeSet := by
  ext e
  simp only [Set.mem_iUnion, mem_compEdges_iff]
  constructor
  · rintro ⟨_, he, _⟩; exact he
  · intro he
    induction e using Sym2.ind with | _ u v =>
    refine ⟨F.connectedComponentMk u, he, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · rfl
    · exact ConnectedComponent.sound (F.mem_edgeSet.mp he).symm.reachable

/-- Ordered-pair count `∑_{e ∈ X} |{e' ∈ Y | IsImplantedC4Pair G C e e'}|` of implanted $C_4$
pairs between edge sets `X` and `Y`. -/
noncomputable def implantedPairCount {V : Type*} (G C : SimpleGraph V)
    (X Y : Set (Sym2 V)) : ℕ :=
  {p : Sym2 V × Sym2 V | p.1 ∈ X ∧ p.2 ∈ Y ∧ IsImplantedC4Pair G C p.1 p.2}.ncard

/-- Definitional equation for `implantedPairCount`. -/
theorem implantedPairCount_def {V : Type*} (G C : SimpleGraph V) (X Y : Set (Sym2 V)) :
    implantedPairCount G C X Y =
      {p : Sym2 V × Sym2 V | p.1 ∈ X ∧ p.2 ∈ Y ∧ IsImplantedC4Pair G C p.1 p.2}.ncard := by
  rfl

/-- The ordered-pair count `implantedPairCount G C X Y` equals the sum over `e ∈ X` of the number
of `e' ∈ Y` forming an implanted $C_4$ with `e` in `C`. -/
theorem implantedPairCount_eq_sum {V : Type*} [Finite V] (G C : SimpleGraph V)
    (X Y : Set (Sym2 V)) (hX : X.Finite) :
    implantedPairCount G C X Y =
      ∑ e ∈ hX.toFinset, {e' ∈ Y | IsImplantedC4Pair G C e e'}.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let f : Sym2 V → Finset (Sym2 V × Sym2 V) := fun e ↦
    ((Set.toFinite {e' ∈ Y | IsImplantedC4Pair G C e e'}).toFinset).map
      ⟨fun e' ↦ (e, e'), fun _ _ h ↦ congrArg Prod.snd h⟩
  have hPeq : {p : Sym2 V × Sym2 V | p.1 ∈ X ∧ p.2 ∈ Y ∧ IsImplantedC4Pair G C p.1 p.2} =
      ↑(hX.toFinset.biUnion f) := by
    ext ⟨e₁, e₂⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨he₁, he₂, himp⟩
      refine ⟨e₁, hX.mem_toFinset.mpr he₁, ?_⟩
      simp only [f, Finset.mem_map]
      exact ⟨e₂, (Set.Finite.mem_toFinset _).mpr ⟨he₂, himp⟩, rfl⟩
    · rintro ⟨e, he, hmem⟩
      simp only [f, Finset.mem_map] at hmem
      rcases hmem with ⟨e', he', heq⟩
      have h1 : e = e₁ := congrArg Prod.fst heq
      have h2 : e' = e₂ := congrArg Prod.snd heq
      subst h1; subst h2
      rcases (Set.Finite.mem_toFinset _).mp he' with ⟨he₂, himp⟩
      exact ⟨hX.mem_toFinset.mp he, he₂, himp⟩
  have hdisj : Set.PairwiseDisjoint (hX.toFinset : Set (Sym2 V)) f := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p ha hb
    simp only [f, Finset.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, heq⟩
    exact hab (congrArg Prod.fst heq).symm
  rw [implantedPairCount_def, hPeq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.card_map, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma exists_nat_rpow_gt {ε C : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C < (n : ℝ) ^ ε := by
  let M : ℝ := max C 1 + 1
  have hM1 : 1 < M := by dsimp [M]; linarith [le_max_right C 1]
  have hCM : C < M := by dsimp [M]; linarith [le_max_left C 1]
  have hM0 : 0 ≤ M := by linarith
  refine ⟨Nat.ceil (M ^ ε⁻¹) + 1, fun n hn ↦ ?_⟩
  have hlt : M ^ ε⁻¹ < (n : ℝ) := by
    have h1 : M ^ ε⁻¹ ≤ (Nat.ceil (M ^ ε⁻¹) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (M ^ ε⁻¹) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hM0 ε⁻¹) hlt hε
  rw [← Real.rpow_mul hM0, inv_mul_cancel₀ hε.ne', Real.rpow_one] at hpow
  exact hCM.trans hpow

private lemma sum_rpow_one_add_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 0 ≤ p) :
    ∑ i ∈ s, a i ^ (1 + p) ≤ (∑ i ∈ s, a i) ^ (1 + p) := by
  set S : ℝ := ∑ i ∈ s, a i
  have hS0 : 0 ≤ S := Finset.sum_nonneg ha
  have hterm : ∀ i ∈ s, a i ^ (1 + p) ≤ a i * S ^ p := by
    intro i hi
    have hai : 0 ≤ a i := ha i hi
    rcases hai.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
    · have hle : a i ≤ S := Finset.single_le_sum ha hi
      rw [Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hai hle hp) hai
  calc
    ∑ i ∈ s, a i ^ (1 + p) ≤ ∑ i ∈ s, a i * S ^ p := Finset.sum_le_sum hterm
    _ = S * S ^ p := (Finset.sum_mul s a (S ^ p)).symm
    _ = S ^ (1 + p) := by
      rcases hS0.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
      · rw [Real.rpow_add hpos, Real.rpow_one]

private lemma ncard_inter_compEdges_sum {V : Type*} [Finite V] {F : SimpleGraph V}
    (T : Set (Sym2 V)) [Fintype F.ConnectedComponent] :
    ∑ K : F.ConnectedComponent, (T ∩ compEdges F K).ncard = (T ∩ F.edgeSet).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let f : F.ConnectedComponent → Finset (Sym2 V) := fun K ↦ (T ∩ compEdges F K).toFinset
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset F.ConnectedComponent) f := by
    intro K₁ _ K₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    simp only [f, Set.mem_toFinset, Set.mem_inter_iff] at h1 h2
    exact Set.disjoint_left.mp (compEdges_disjoint hne) h1.2 h2.2
  have hunion : (↑(Finset.univ.biUnion f) : Set (Sym2 V)) = T ∩ F.edgeSet := by
    ext e
    rw [Finset.mem_coe, Finset.mem_biUnion, Set.mem_inter_iff, ← iUnion_compEdges F,
      Set.mem_iUnion]
    constructor
    · rintro ⟨K, _, hmem⟩
      rw [Set.mem_toFinset] at hmem
      exact ⟨hmem.1, K, hmem.2⟩
    · rintro ⟨hT, K, hK⟩
      exact ⟨K, Finset.mem_univ K, Set.mem_toFinset.mpr ⟨hT, hK⟩⟩
  rw [← hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← Set.ncard_coe_finset, Set.coe_toFinset]

private lemma ncard_diff_le_symmDiff {V : Type*} [Finite V] {A B S : Set (Sym2 V)}
    (hSA : S ⊆ A) :
    (S \ B).ncard ≤ (symmDiff B A).ncard :=
  Set.ncard_le_ncard (fun _ ⟨heS, heB⟩ ↦ Or.inr ⟨hSA heS, heB⟩) (Set.toFinite _)

private lemma ncard_le_add_diff {V : Type*} [Finite V] (S B : Set (Sym2 V)) :
    S.ncard ≤ (S ∩ B).ncard + (S \ B).ncard := by
  have hsub : S ⊆ (S ∩ B) ∪ (S \ B) := fun e he ↦ by
    by_cases hB : e ∈ B
    · exact Or.inl ⟨he, hB⟩
    · exact Or.inr ⟨he, hB⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Set.ncard_union_le (S ∩ B) (S \ B))

private lemma high_deg_set_card_ge {V : Type*} [Fintype V] {G C : SimpleGraph V}
    {η : ℝ} (hη0 : 0 < η) (hη_lt_sqrt : η < Real.sqrt η)
    (hn2 : 2 ≤ Fintype.card V) (hC : IsTwoFactor G C)
    (hHC : (Fintype.card V : ℝ) ^ (2 - η) ≤ ((implantedC4Graph G C).edgeSet.ncard : ℝ)) :
    (Fintype.card V : ℝ) ^ (1 - Real.sqrt η) ≤
      ({e ∈ C.edgeSet | (Fintype.card V : ℝ) ^ (1 - Real.sqrt η) ≤
        ({e' ∈ C.edgeSet | IsImplantedC4Pair G C e e'}.ncard : ℝ)}.ncard : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  let N_C : Sym2 V → Set (Sym2 V) := fun e ↦ {e' ∈ C.edgeSet | IsImplantedC4Pair G C e e'}
  let S : Set (Sym2 V) := {e ∈ C.edgeSet | (n : ℝ) ^ (1 - Real.sqrt η) ≤ ((N_C e).ncard : ℝ)}
  have hC_card : C.edgeSet.ncard = n := hC.ncard_edgeSet
  have hS_sub : S ⊆ C.edgeSet := fun _ h ↦ h.1
  by_contra hlt
  push Not at hlt
  let _ : Fintype C.edgeSet := Fintype.ofFinite C.edgeSet
  have hHC_card : Fintype.card C.edgeSet = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hC_card]
  have hdeg_eq : ∀ a : C.edgeSet, (implantedC4Graph G C).degree a = (N_C a.1).ncard := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    have hbij : Function.Bijective
        (fun b : ((implantedC4Graph G C).neighborFinset a : Set C.edgeSet) ↦
          (⟨b.1.1, b.1.2, (implantedC4Graph_adj).mp
            ((SimpleGraph.mem_neighborFinset _ _ _).mp b.2)⟩ : N_C a.1)) := by
      constructor
      · intro x y h
        have hv : x.1.1 = y.1.1 := congrArg (fun z : N_C a.1 ↦ z.1) h
        exact Subtype.ext (Subtype.ext hv)
      · rintro ⟨e', he'C, himp⟩
        refine ⟨⟨⟨e', he'C⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (implantedC4Graph_adj.mpr himp)⟩, rfl⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective _ hbij)
  have hshake : 2 * (implantedC4Graph G C).edgeSet.ncard =
      ∑ a : C.edgeSet, (N_C a.1).ncard := by
    rw [← (implantedC4Graph G C).coe_edgeFinset, Set.ncard_coe_finset,
      ← (implantedC4Graph G C).sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun a _ ↦ hdeg_eq a
  let S_sub : Finset C.edgeSet := Finset.univ.filter fun a ↦ a.1 ∈ S
  have hSsub_card : S_sub.card = S.ncard := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : (S_sub : Set C.edgeSet) ↦
        (⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩ : S)) ?_)
    constructor
    · intro x y h
      have hv : x.1.1 = y.1.1 := congrArg (fun z : S ↦ z.1) h
      exact Subtype.ext (Subtype.ext hv)
    · rintro ⟨e, he⟩
      exact ⟨⟨⟨e, hS_sub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩, rfl⟩
  have hsum_split : (∑ a : C.edgeSet, ((N_C a.1).ncard : ℝ)) =
      (∑ a ∈ S_sub, ((N_C a.1).ncard : ℝ)) +
      (∑ a ∈ S_subᶜ, ((N_C a.1).ncard : ℝ)) := by
    rw [Finset.sum_add_sum_compl]
  have hpart1 : ∑ a ∈ S_sub, ((N_C a.1).ncard : ℝ) ≤ (S.ncard : ℝ) * (n : ℝ) := by
    calc
      ∑ a ∈ S_sub, ((N_C a.1).ncard : ℝ) ≤ ∑ _a ∈ S_sub, (n : ℝ) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hle : (N_C a.1).ncard ≤ C.edgeSet.ncard :=
          Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
        rw [hC_card] at hle
        exact_mod_cast hle
      _ = (S_sub.card : ℝ) * (n : ℝ) := by simp
      _ = (S.ncard : ℝ) * (n : ℝ) := by rw [hSsub_card]
  have hpart2 : ∑ a ∈ S_subᶜ, ((N_C a.1).ncard : ℝ) ≤
      (n : ℝ) * (n : ℝ) ^ (1 - Real.sqrt η) := by
    calc
      ∑ a ∈ S_subᶜ, ((N_C a.1).ncard : ℝ) ≤ ∑ _a ∈ S_subᶜ, (n : ℝ) ^ (1 - Real.sqrt η) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have hnot : a.1 ∉ S := fun hmem ↦
          (Finset.mem_compl.mp ha) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        have hlt_a : ((N_C a.1).ncard : ℝ) < (n : ℝ) ^ (1 - Real.sqrt η) := by
          by_contra hge
          push Not at hge
          exact hnot ⟨a.2, hge⟩
        exact hlt_a.le
      _ = (S_subᶜ.card : ℝ) * (n : ℝ) ^ (1 - Real.sqrt η) := by simp
      _ ≤ (n : ℝ) * (n : ℝ) ^ (1 - Real.sqrt η) := by
        gcongr
        have hle : S_subᶜ.card ≤ Fintype.card C.edgeSet := Finset.card_le_univ _
        rw [hHC_card] at hle
        exact_mod_cast hle
  have hshake_r : 2 * ((implantedC4Graph G C).edgeSet.ncard : ℝ) =
      ∑ a : C.edgeSet, ((N_C a.1).ncard : ℝ) := by exact_mod_cast hshake
  have hpow2 : (n : ℝ) ^ (1 - Real.sqrt η) * (n : ℝ) = (n : ℝ) ^ (2 - Real.sqrt η) := by
    calc
      (n : ℝ) ^ (1 - Real.sqrt η) * (n : ℝ)
          = (n : ℝ) ^ (1 - Real.sqrt η) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 - Real.sqrt η) + 1) := (Real.rpow_add hn0 _ _).symm
      _ = (n : ℝ) ^ (2 - Real.sqrt η) := by congr 1; ring
  have hmul1 : (S.ncard : ℝ) * (n : ℝ) < (n : ℝ) ^ (2 - Real.sqrt η) := by
    rw [← hpow2]
    exact mul_lt_mul_of_pos_right hlt hn0
  have hpow2' : (n : ℝ) * (n : ℝ) ^ (1 - Real.sqrt η) = (n : ℝ) ^ (2 - Real.sqrt η) := by
    rw [mul_comm, hpow2]
  have hpow_cmp : (n : ℝ) ^ (2 - Real.sqrt η) < (n : ℝ) ^ (2 - η) :=
    Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
  have _ := hη0
  linarith

private lemma implantedPairCount_compEdges_sum {V : Type*} [Finite V] {G C C₁ : SimpleGraph V}
    (X : Set (Sym2 V)) [Fintype C₁.ConnectedComponent] :
    implantedPairCount G C X C₁.edgeSet =
      ∑ K' : C₁.ConnectedComponent, implantedPairCount G C X (compEdges C₁ K') := by
  have hXfin : X.Finite := Set.toFinite X
  rw [implantedPairCount_eq_sum G C X C₁.edgeSet hXfin]
  have hinner : ∀ e ∈ hXfin.toFinset,
      {e' ∈ C₁.edgeSet | IsImplantedC4Pair G C e e'}.ncard =
        ∑ K' : C₁.ConnectedComponent,
          {e' ∈ compEdges C₁ K' | IsImplantedC4Pair G C e e'}.ncard := by
    intro e _
    have h := ncard_inter_compEdges_sum (F := C₁) {e' : Sym2 V | IsImplantedC4Pair G C e e'}
    have h1 : ({e' : Sym2 V | IsImplantedC4Pair G C e e'} ∩ C₁.edgeSet) =
        {e' ∈ C₁.edgeSet | IsImplantedC4Pair G C e e'} := by ext; simp [and_comm]
    rw [h1] at h
    rw [← h]
    refine Finset.sum_congr rfl fun K' _ ↦ ?_
    congr 1; ext; simp [and_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun K' _ ↦ ?_
  exact (implantedPairCount_eq_sum G C X (compEdges C₁ K') hXfin).symm

private lemma implantedPairCount_le_mul {V : Type*} [Finite V] (G C : SimpleGraph V)
    (X Y : Set (Sym2 V)) :
    implantedPairCount G C X Y ≤ X.ncard * Y.ncard := by
  have hXfin : X.Finite := Set.toFinite X
  rw [implantedPairCount_eq_sum G C X Y hXfin]
  calc
    ∑ e ∈ hXfin.toFinset, {e' ∈ Y | IsImplantedC4Pair G C e e'}.ncard
        ≤ ∑ _e ∈ hXfin.toFinset, Y.ncard :=
      Finset.sum_le_sum fun _ _ ↦ Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
    _ = hXfin.toFinset.card * Y.ncard := by simp
    _ = X.ncard * Y.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma exists_dense_component_Y {V : Type*} [Fintype V] {G C C₁ : SimpleGraph V}
    {δ η : ℝ} (hδ0 : 0 < δ) (hη0 : 0 < η) {k : ℕ}
    (hn1 : (1 : ℝ) < (Fintype.card V : ℝ))
    (hN4 : (3 : ℝ) < (Fintype.card V : ℝ) ^ (δ / 4 - 2 * η))
    (hk_hi : (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - δ))
    (hC₁ : IsTwoFactor G C₁) (hcount : cycleCount C₁ = k - 1)
    {X : Set (Sym2 V)}
    (hX_hi : (X.ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (δ / 2))
    (hpair_lo : (Fintype.card V : ℝ) ^ (1 + δ / 4) ≤ (implantedPairCount G C X C₁.edgeSet : ℝ)) :
    ∃ K' : C₁.ConnectedComponent,
      (Fintype.card V : ℝ) ^ (δ / 2) ≤ ((compEdges C₁ K').ncard : ℝ) ∧
      ((compEdges C₁ K').ncard : ℝ) ^ (1 + 2 * η) ≤
        (implantedPairCount G C X (compEdges C₁ K') : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  let _ : Fintype C₁.ConnectedComponent := Fintype.ofFinite C₁.ConnectedComponent
  have hcard_comp : Fintype.card C₁.ConnectedComponent = k - 1 := by
    rw [← Nat.card_eq_fintype_card, ← cycleCount_def, hcount]
  by_contra hno
  push Not at hno
  have hterm_ub : ∀ K' : C₁.ConnectedComponent,
      (implantedPairCount G C X (compEdges C₁ K') : ℝ) ≤
        2 * (n : ℝ) ^ δ + ((compEdges C₁ K').ncard : ℝ) ^ (1 + 2 * η) := by
    intro K'
    by_cases hbig : (n : ℝ) ^ (δ / 2) ≤ ((compEdges C₁ K').ncard : ℝ)
    · have hlt := hno K' hbig
      have hpos : 0 ≤ 2 * (n : ℝ) ^ δ := by positivity
      linarith
    · push Not at hbig
      have hmul_r : (implantedPairCount G C X (compEdges C₁ K') : ℝ) ≤
          (X.ncard : ℝ) * ((compEdges C₁ K').ncard : ℝ) := by
        exact_mod_cast implantedPairCount_le_mul G C X (compEdges C₁ K')
      have hpow_d : (2 * (n : ℝ) ^ (δ / 2)) * (n : ℝ) ^ (δ / 2) = 2 * (n : ℝ) ^ δ := by
        rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
      have h1 : (X.ncard : ℝ) * ((compEdges C₁ K').ncard : ℝ) ≤ 2 * (n : ℝ) ^ δ :=
        (mul_le_mul hX_hi hbig.le (Nat.cast_nonneg _) (by positivity)).trans hpow_d.le
      have hpos : 0 ≤ ((compEdges C₁ K').ncard : ℝ) ^ (1 + 2 * η) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
  have hsum_comp_edges :
      ∑ K' : C₁.ConnectedComponent, ((compEdges C₁ K').ncard : ℝ) = (n : ℝ) := by
    have h := ncard_inter_compEdges_sum (F := C₁) Set.univ
    simp only [Set.univ_inter] at h
    rw [hC₁.ncard_edgeSet] at h
    exact_mod_cast h
  have hsuper :
      (∑ K' : C₁.ConnectedComponent, ((compEdges C₁ K').ncard : ℝ) ^ (1 + 2 * η)) ≤
        (n : ℝ) ^ (1 + 2 * η) := by
    calc
      ∑ K' : C₁.ConnectedComponent, ((compEdges C₁ K').ncard : ℝ) ^ (1 + 2 * η)
          ≤ (∑ K' : C₁.ConnectedComponent, ((compEdges C₁ K').ncard : ℝ)) ^ (1 + 2 * η) :=
        sum_rpow_one_add_le Finset.univ (fun K' ↦ ((compEdges C₁ K').ncard : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (by linarith)
      _ = (n : ℝ) ^ (1 + 2 * η) := by rw [hsum_comp_edges]
  have hsum_const :
      (∑ _K' : C₁.ConnectedComponent, 2 * (n : ℝ) ^ δ) ≤ 2 * (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, hcard_comp, nsmul_eq_mul]
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - δ) := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    have hpow : (n : ℝ) ^ (1 - δ) * (2 * (n : ℝ) ^ δ) = 2 * (n : ℝ) := by
      rw [← mul_assoc, mul_comm ((n : ℝ) ^ (1 - δ)) 2, mul_assoc, ← Real.rpow_add hn0]
      simp
    calc
      ((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ δ)
          ≤ (n : ℝ) ^ (1 - δ) * (2 * (n : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_right hk1_le (by positivity)
      _ = 2 * (n : ℝ) := hpow
  have hpair_ub : (implantedPairCount G C X C₁.edgeSet : ℝ) ≤
      2 * (n : ℝ) + (n : ℝ) ^ (1 + 2 * η) := by
    rw [implantedPairCount_compEdges_sum X, Nat.cast_sum]
    calc
      ∑ K' : C₁.ConnectedComponent, (implantedPairCount G C X (compEdges C₁ K') : ℝ)
          ≤ ∑ K' : C₁.ConnectedComponent,
              (2 * (n : ℝ) ^ δ + ((compEdges C₁ K').ncard : ℝ) ^ (1 + 2 * η)) :=
        Finset.sum_le_sum fun K' _ ↦ hterm_ub K'
      _ = (∑ _K' : C₁.ConnectedComponent, 2 * (n : ℝ) ^ δ) +
            (∑ K' : C₁.ConnectedComponent, ((compEdges C₁ K').ncard : ℝ) ^ (1 + 2 * η)) :=
        Finset.sum_add_distrib
      _ ≤ 2 * (n : ℝ) + (n : ℝ) ^ (1 + 2 * η) := add_le_add hsum_const hsuper
  have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (1 + 2 * η) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + 2 * η) := Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
  have hstrict : 3 * (n : ℝ) ^ (1 + 2 * η) < (n : ℝ) ^ (1 + δ / 4) := by
    have hpow : (n : ℝ) ^ (1 + 2 * η) * (n : ℝ) ^ (δ / 4 - 2 * η) =
        (n : ℝ) ^ (1 + δ / 4) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have hpos : 0 < (n : ℝ) ^ (1 + 2 * η) := Real.rpow_pos_of_pos hn0 _
    nlinarith [mul_lt_mul_of_pos_left hN4 hpos]
  have _ := hδ0
  linarith

/-- Given a $2$-factor `C` of an `n`-vertex graph `G` with `e(H_C) ≥ n^{2 - η}` and a $2$-factor
`C₁` with `k - 1` cycles (`2 ≤ k ≤ n^{1 - δ}`) at symmetric-difference distance at most
`12 * (k - 1)` from `C` (with `0 < δ ≤ 1`, `0 < η < δ ^ 2 / 16`, and `n` sufficiently large),
there exist (not necessarily distinct) connected components `K, K'` of `C₁` and edge subsets
`X ⊆ compEdges C₁ K`, `Y ⊆ compEdges C₁ K'` of sizes at least `n ^ (δ / 2)` such that
`4 * |X ∪ Y| ^ (1 + η) ≤ implantedPairCount G C X Y`. -/
theorem claim_two_cycles (δ η : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 < η) (hηδ : η < δ ^ 2 / 16) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G C C₁ : SimpleGraph V) (k : ℕ),
      N₀ ≤ Fintype.card V →
      IsTwoFactor G C →
      ((Fintype.card V : ℝ) ^ (2 - η) ≤ ((implantedC4Graph G C).edgeSet.ncard : ℝ)) →
      2 ≤ k →
      (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - δ) →
      IsTwoFactor G C₁ →
      cycleCount C₁ = k - 1 →
      (symmDiff C₁.edgeSet C.edgeSet).ncard ≤ 12 * (k - 1) →
      ∃ (K K' : C₁.ConnectedComponent) (X Y : Set (Sym2 V)),
        X ⊆ compEdges C₁ K ∧
        Y ⊆ compEdges C₁ K' ∧
        (Fintype.card V : ℝ) ^ (δ / 2) ≤ (X.ncard : ℝ) ∧
        (Fintype.card V : ℝ) ^ (δ / 2) ≤ (Y.ncard : ℝ) ∧
        4 * ((X ∪ Y).ncard : ℝ) ^ (1 + η) ≤ (implantedPairCount G C X Y : ℝ) := by
  have hsqrt : Real.sqrt η < δ / 4 := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hη_lt_sqrt : η < Real.sqrt η := by
    have hsq1 : Real.sqrt η < 1 := by linarith
    have hsq0 : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
    have hmul : Real.sqrt η * Real.sqrt η < Real.sqrt η * 1 :=
      mul_lt_mul_of_pos_left hsq1 hsq0
    rwa [Real.mul_self_sqrt hη0.le, mul_one] at hmul
  have h2η_lt : 2 * η < δ / 4 := by
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_rpow_gt (ε := δ - Real.sqrt η) (C := 24) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_gt (ε := δ / 2 - Real.sqrt η) (C := 4) (by linarith)
  obtain ⟨N₃, hN₃⟩ := exists_nat_rpow_gt (ε := δ / 4 - Real.sqrt η) (C := 2) (by linarith)
  obtain ⟨N₄, hN₄⟩ := exists_nat_rpow_gt (ε := δ / 4 - 2 * η) (C := 3) (by linarith)
  obtain ⟨N₅, hN₅⟩ := exists_nat_rpow_gt (ε := δ * η / 2) (C := 4 * (3 : ℝ) ^ (1 + 2 * η))
    (by positivity)
  refine ⟨max 2 (max N₁ (max N₂ (max N₃ (max N₄ N₅)))), ?_⟩
  intro V _ G C C₁ k hn hC hHC hk2 hk_hi hC₁ hcount hdiff
  classical
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hN1_n : (24 : ℝ) < (n : ℝ) ^ (δ - Real.sqrt η) :=
    hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hN2_n : (4 : ℝ) < (n : ℝ) ^ (δ / 2 - Real.sqrt η) :=
    hN₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hN3_n : (2 : ℝ) < (n : ℝ) ^ (δ / 4 - Real.sqrt η) :=
    hN₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hN4_n : (3 : ℝ) < (n : ℝ) ^ (δ / 4 - 2 * η) :=
    hN₄ n ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))))
  have hN5_n : 4 * (3 : ℝ) ^ (1 + 2 * η) < (n : ℝ) ^ (δ * η / 2) :=
    hN₅ n ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))))
  -- Step 1: High-degree vertex set S in H_C
  let N_C : Sym2 V → Set (Sym2 V) := fun e ↦ {e' ∈ C.edgeSet | IsImplantedC4Pair G C e e'}
  let S : Set (Sym2 V) := {e ∈ C.edgeSet | (n : ℝ) ^ (1 - Real.sqrt η) ≤ ((N_C e).ncard : ℝ)}
  have hS_sub : S ⊆ C.edgeSet := fun _ h ↦ h.1
  have hS_card : (n : ℝ) ^ (1 - Real.sqrt η) ≤ (S.ncard : ℝ) :=
    high_deg_set_card_ge hη0 hη_lt_sqrt hn2 hC hHC
  -- Step 2: Estimate 12 * (k - 1) ≤ (1/2) * n^(1 - √η)
  have h12k_le : (12 * (k - 1 : ℕ) : ℝ) ≤ (1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η) := by
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - δ) := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    have h24 : 24 * (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) ^ (1 - Real.sqrt η) := by
      have hpow : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (δ - Real.sqrt η) =
          (n : ℝ) ^ (1 - Real.sqrt η) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      have hpos : 0 < (n : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos hn0 _
      have hmul := mul_lt_mul_of_pos_left hN1_n hpos
      linarith only [hmul, hpow]
    linarith only [hk1_le, h24]
  have hS_inter : (1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η) ≤ ((S ∩ C₁.edgeSet).ncard : ℝ) := by
    have hdiffS : (S \ C₁.edgeSet).ncard ≤ 12 * (k - 1) :=
      (ncard_diff_le_symmDiff hS_sub).trans hdiff
    have hsumS : S.ncard ≤ (S ∩ C₁.edgeSet).ncard + (S \ C₁.edgeSet).ncard :=
      ncard_le_add_diff S C₁.edgeSet
    have hsumS_r : (S.ncard : ℝ) ≤
        ((S ∩ C₁.edgeSet).ncard : ℝ) + ((S \ C₁.edgeSet).ncard : ℝ) := by exact_mod_cast hsumS
    have hdiffS_r : ((S \ C₁.edgeSet).ncard : ℝ) ≤ (12 * (k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hdiffS
    linarith only [hS_card, h12k_le, hsumS_r, hdiffS_r]
  -- Step 3: Pigeonhole over components of C₁ to find K and choose X ⊆ S ∩ compEdges C₁ K
  let _ : Fintype C₁.ConnectedComponent := Fintype.ofFinite C₁.ConnectedComponent
  have hcard_comp : Fintype.card C₁.ConnectedComponent = k - 1 := by
    rw [← Nat.card_eq_fintype_card, ← cycleCount_def, hcount]
  have hcomp_sum : ∑ K : C₁.ConnectedComponent, (S ∩ compEdges C₁ K).ncard =
      (S ∩ C₁.edgeSet).ncard := ncard_inter_compEdges_sum S
  have hexK : ∃ K : C₁.ConnectedComponent,
      (1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η) ≤ ((S ∩ compEdges C₁ K).ncard : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt_sum : (∑ K : C₁.ConnectedComponent, ((S ∩ compEdges C₁ K).ncard : ℝ)) <
        ((k - 1 : ℕ) : ℝ) * ((1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η)) := by
      have hne : (Finset.univ : Finset C₁.ConnectedComponent).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        exact Fintype.card_pos_iff.mp (by omega)
      calc
        ∑ K : C₁.ConnectedComponent, ((S ∩ compEdges C₁ K).ncard : ℝ) <
            ∑ _K : C₁.ConnectedComponent, (1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η) :=
          Finset.sum_lt_sum_of_nonempty hne fun K _ ↦ hall K
        _ = (Fintype.card C₁.ConnectedComponent : ℝ) *
              ((1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η)) := by simp
        _ = ((k - 1 : ℕ) : ℝ) * ((1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η)) := by rw [hcard_comp]
    have hcomp_sum_r : (∑ K : C₁.ConnectedComponent, ((S ∩ compEdges C₁ K).ncard : ℝ)) =
        ((S ∩ C₁.edgeSet).ncard : ℝ) := by exact_mod_cast hcomp_sum
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - δ) := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith only [this, hk_hi]
    have hpow : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (δ - Real.sqrt η) =
        (n : ℝ) ^ (1 - Real.sqrt η) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have hpos : 0 ≤ (1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η) := by positivity
    have hmul : ((k - 1 : ℕ) : ℝ) * ((1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η)) ≤
        (1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η) := by
      calc
        ((k - 1 : ℕ) : ℝ) * ((1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η))
            ≤ (n : ℝ) ^ (1 - δ) * ((1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η)) :=
          mul_le_mul_of_nonneg_right hk1_le hpos
        _ = (1 / 2) * ((n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (δ - Real.sqrt η)) := by ring
        _ = (1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η) := by rw [hpow]
    linarith only [hlt_sum, hcomp_sum_r, hmul, hS_inter]
  obtain ⟨K, hK⟩ := hexK
  set m : ℕ := Nat.ceil ((n : ℝ) ^ (δ / 2))
  have hm_lo : (n : ℝ) ^ (δ / 2) ≤ (m : ℝ) := Nat.le_ceil _
  have h1_le_nd2 : (1 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := Real.one_le_rpow hn1.le (by linarith)
  have hm_hi : (m : ℝ) ≤ 2 * (n : ℝ) ^ (δ / 2) := by
    have hlt : (m : ℝ) < (n : ℝ) ^ (δ / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt, h1_le_nd2]
  have hm_le_K : m ≤ (S ∩ compEdges C₁ K).ncard := by
    have h2nd2 : 2 * (n : ℝ) ^ (δ / 2) ≤ (1 / 2) * (n : ℝ) ^ (δ - Real.sqrt η) := by
      have hpow : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2 - Real.sqrt η) =
          (n : ℝ) ^ (δ - Real.sqrt η) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      have hpos : 0 < (n : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hn0 _
      have hmul := mul_lt_mul_of_pos_left hN2_n hpos
      linarith only [hmul, hpow]
    have hle_r : (m : ℝ) ≤ ((S ∩ compEdges C₁ K).ncard : ℝ) := hm_hi.trans (h2nd2.trans hK)
    exact_mod_cast hle_r
  have hm_le_toFin : m ≤ (S ∩ compEdges C₁ K).toFinset.card := by
    rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  obtain ⟨Xfin, hXsub_fin, hXcard_fin⟩ := Finset.exists_subset_card_eq hm_le_toFin
  let X : Set (Sym2 V) := (Xfin : Set (Sym2 V))
  have hX_sub_S : X ⊆ S := fun e he ↦ (Set.mem_toFinset.mp (hXsub_fin he)).1
  have hX_sub_K : X ⊆ compEdges C₁ K := fun e he ↦ (Set.mem_toFinset.mp (hXsub_fin he)).2
  have hX_card : X.ncard = m := by rw [Set.ncard_coe_finset, hXcard_fin]
  have hX_lo : (n : ℝ) ^ (δ / 2) ≤ (X.ncard : ℝ) := by rw [hX_card]; exact hm_lo
  have hX_hi : (X.ncard : ℝ) ≤ 2 * (n : ℝ) ^ (δ / 2) := by rw [hX_card]; exact hm_hi
  -- Step 4: Lower bound on implantedPairCount G C X C₁.edgeSet
  have hpair_C₁_lo : (n : ℝ) ^ (1 + δ / 4) ≤ (implantedPairCount G C X C₁.edgeSet : ℝ) := by
    have hXfin : X.Finite := Set.toFinite X
    rw [implantedPairCount_eq_sum G C X C₁.edgeSet hXfin, Nat.cast_sum]
    have hterm : ∀ e ∈ hXfin.toFinset,
        (1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η) ≤
          ({e' ∈ C₁.edgeSet | IsImplantedC4Pair G C e e'}.ncard : ℝ) := by
      intro e he
      have heS : e ∈ S := hX_sub_S (hXfin.mem_toFinset.mp he)
      have he_deg : (n : ℝ) ^ (1 - Real.sqrt η) ≤ ((N_C e).ncard : ℝ) := heS.2
      have hNC_sub : N_C e ⊆ C.edgeSet := fun _ h ↦ h.1
      have hdiff_e : (N_C e \ C₁.edgeSet).ncard ≤ 12 * (k - 1) :=
        (ncard_diff_le_symmDiff hNC_sub).trans hdiff
      have hsum_e : (N_C e).ncard ≤ (N_C e ∩ C₁.edgeSet).ncard + (N_C e \ C₁.edgeSet).ncard :=
        ncard_le_add_diff (N_C e) C₁.edgeSet
      have heq_set : N_C e ∩ C₁.edgeSet = {e' ∈ C₁.edgeSet | IsImplantedC4Pair G C e e'} := by
        ext e'
        simp only [N_C, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨_, himp⟩, h1⟩ ↦ ⟨h1, himp⟩, fun ⟨h1, himp⟩ ↦ ⟨⟨himp.2.1, himp⟩, h1⟩⟩
      rw [heq_set] at hsum_e
      have hsum_er : ((N_C e).ncard : ℝ) ≤
          ({e' ∈ C₁.edgeSet | IsImplantedC4Pair G C e e'}.ncard : ℝ) +
            ((N_C e \ C₁.edgeSet).ncard : ℝ) := by exact_mod_cast hsum_e
      have hdiff_er : ((N_C e \ C₁.edgeSet).ncard : ℝ) ≤ (12 * (k - 1 : ℕ) : ℝ) := by
        exact_mod_cast hdiff_e
      linarith only [he_deg, hsum_er, hdiff_er, h12k_le]
    have hsum_lo : (X.ncard : ℝ) * ((1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η)) ≤
        ∑ e ∈ hXfin.toFinset, ({e' ∈ C₁.edgeSet | IsImplantedC4Pair G C e e'}.ncard : ℝ) := by
      calc
        (X.ncard : ℝ) * ((1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η))
            = (hXfin.toFinset.card : ℝ) * ((1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η)) := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        _ = ∑ _e ∈ hXfin.toFinset, (1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η) := by simp
        _ ≤ ∑ e ∈ hXfin.toFinset, ({e' ∈ C₁.edgeSet | IsImplantedC4Pair G C e e'}.ncard : ℝ) :=
            Finset.sum_le_sum hterm
    have hpow_lo : (n : ℝ) ^ (1 + δ / 4) ≤
        (n : ℝ) ^ (δ / 2) * ((1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η)) := by
      have hpow1 : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (1 - Real.sqrt η) =
          (n : ℝ) ^ (1 + δ / 4) * (n : ℝ) ^ (δ / 4 - Real.sqrt η) := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
      have hpos : 0 < (n : ℝ) ^ (1 + δ / 4) := Real.rpow_pos_of_pos hn0 _
      have hmul := mul_lt_mul_of_pos_left hN3_n hpos
      have hrew : (n : ℝ) ^ (δ / 2) * ((1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η)) =
          (1 / 2) * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (1 - Real.sqrt η)) := by ring
      linarith only [hmul, hpow1, hrew]
    have hpos_r : 0 ≤ (1 / 2) * (n : ℝ) ^ (1 - Real.sqrt η) := by positivity
    exact hpow_lo.trans ((mul_le_mul_of_nonneg_right hX_lo hpos_r).trans hsum_lo)
  -- Step 5: Find good component K' and set Y = compEdges C₁ K'
  obtain ⟨K', hK'card, hK'pairs⟩ :=
    exists_dense_component_Y hδ0 hη0 hn1 hN4_n hk_hi hC₁ hcount hX_hi hpair_C₁_lo
  let Y : Set (Sym2 V) := compEdges C₁ K'
  refine ⟨K, K', X, Y, hX_sub_K, Subset.rfl, hX_lo, hK'card, ?_⟩
  have hXY_le : ((X ∪ Y).ncard : ℝ) ≤ 3 * (Y.ncard : ℝ) := by
    have hun : (X ∪ Y).ncard ≤ X.ncard + Y.ncard := Set.ncard_union_le X Y
    have hun_r : ((X ∪ Y).ncard : ℝ) ≤ (X.ncard : ℝ) + (Y.ncard : ℝ) := by exact_mod_cast hun
    linarith only [hun_r, hX_hi, hK'card]
  have hXY_ge : (n : ℝ) ^ (δ / 2) ≤ ((X ∪ Y).ncard : ℝ) := by
    have hle : Y.ncard ≤ (X ∪ Y).ncard :=
      Set.ncard_le_ncard Set.subset_union_right (Set.toFinite _)
    exact hK'card.trans (by exact_mod_cast hle)
  have hXY_pos : 0 < ((X ∪ Y).ncard : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) hXY_ge
  have hdiv : ((X ∪ Y).ncard : ℝ) / 3 ≤ (Y.ncard : ℝ) := by linarith only [hXY_le]
  have hpow1 : (((X ∪ Y).ncard : ℝ) / 3) ^ (1 + 2 * η) ≤ (Y.ncard : ℝ) ^ (1 + 2 * η) :=
    Real.rpow_le_rpow (by positivity) hdiv (by linarith only [hη0])
  have hdiv_rpow : (((X ∪ Y).ncard : ℝ) / 3) ^ (1 + 2 * η) =
      ((X ∪ Y).ncard : ℝ) ^ (1 + 2 * η) / (3 : ℝ) ^ (1 + 2 * η) :=
    Real.div_rpow hXY_pos.le (by norm_num) (1 + 2 * η)
  have hpow_eta : 4 * (3 : ℝ) ^ (1 + 2 * η) ≤ ((X ∪ Y).ncard : ℝ) ^ η := by
    have h1 : (n : ℝ) ^ (δ * η / 2) ≤ ((X ∪ Y).ncard : ℝ) ^ η := by
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hXY_ge hη0.le
      rw [← Real.rpow_mul hn0.le] at h2
      simpa [mul_div_assoc, div_mul_eq_mul_div] using h2
    exact hN5_n.le.trans h1
  have h3pos : 0 < (3 : ℝ) ^ (1 + 2 * η) := Real.rpow_pos_of_pos (by norm_num) _
  have h4_le : 4 * ((X ∪ Y).ncard : ℝ) ^ (1 + η) ≤
      (((X ∪ Y).ncard : ℝ) / 3) ^ (1 + 2 * η) := by
    rw [hdiv_rpow, le_div_iff₀ h3pos]
    have hsplit : ((X ∪ Y).ncard : ℝ) ^ (1 + 2 * η) =
        ((X ∪ Y).ncard : ℝ) ^ (1 + η) * ((X ∪ Y).ncard : ℝ) ^ η := by
      rw [← Real.rpow_add hXY_pos]; congr 1; ring
    rw [hsplit]
    have hpos1 : 0 < ((X ∪ Y).ncard : ℝ) ^ (1 + η) := Real.rpow_pos_of_pos hXY_pos _
    calc
      4 * ((X ∪ Y).ncard : ℝ) ^ (1 + η) * (3 : ℝ) ^ (1 + 2 * η)
          = ((X ∪ Y).ncard : ℝ) ^ (1 + η) * (4 * (3 : ℝ) ^ (1 + 2 * η)) := by ring
      _ ≤ ((X ∪ Y).ncard : ℝ) ^ (1 + η) * ((X ∪ Y).ncard : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left hpow_eta hpos1.le
  exact h4_le.trans (hpow1.trans hK'pairs)

end ClaimTwoCycles

/-! ### Section 3: Geometric Switch-Configuration Extraction -/

section GeometricExtraction

/-- The four chord configurations used to perform $C_4$-switches on cyclic parameterizations
`x : Fin L → V` (of component `K`) and `y : Fin L' → V` (of component `K'`) of a $2$-factor `C₁`
of `G`. -/
inductive SwitchConfiguration {V : Type*} (G : SimpleGraph V) {C₁ : SimpleGraph V}
    (K K' : C₁.ConnectedComponent) {L L' : ℕ} (x : Fin L → V) (y : Fin L' → V) : Prop
  | blueSameCycle (hKK' : K = K') (i j : Fin L)
      (hij : i.1 < j.1) (hgap₁ : 3 ≤ j.1 - i.1) (hgap₂ : 3 ≤ L - j.1 + i.1)
      (h1 : G.Adj (x i) (x ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
      (h2 : G.Adj (x ⟨(i.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) (x j))
  | redCrossingSameCycle (hKK' : K = K') (h i j m : Fin L)
      (hhi : h.1 < i.1) (hij : i.1 < j.1) (hjm : j.1 < m.1)
      (hgap₁ : 3 ≤ (j.1 - i.1) + (L - m.1 + h.1))
      (hgap₂ : 3 ≤ (i.1 - h.1) + (m.1 - j.1))
      (h1 : G.Adj (x h) (x j))
      (h2 : G.Adj (x ⟨(h.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt h.2)⟩)
        (x ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt h.2)⟩))
      (h3 : G.Adj (x i) (x m))
      (h4 : G.Adj (x ⟨(i.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt h.2)⟩)
        (x ⟨(m.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt h.2)⟩))
  | redMonotoneTwoCycles (hKK' : K ≠ K')
      (i₁ i₂ i₃ : Fin L)
      (hi₁₂ : i₁.1 + 2 ≤ i₂.1) (hi₂₃ : i₂.1 + 2 ≤ i₃.1) (hi₃₁ : i₃.1 + 2 ≤ L + i₁.1)
      (j₁ j₂ j₃ : Fin L')
      (hj₁₂ : j₁.1 < j₂.1) (hj₂₃ : j₂.1 < j₃.1)
      (hr₁ : G.Adj (x i₁) (y j₁) ∧
        G.Adj (x ⟨(i₁.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.2)⟩)
          (y ⟨(j₁.1 + 1) % L', Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.2)⟩))
      (hr₂ : G.Adj (x i₂) (y j₂) ∧
        G.Adj (x ⟨(i₂.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.2)⟩)
          (y ⟨(j₂.1 + 1) % L', Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.2)⟩))
      (hr₃ : G.Adj (x i₃) (y j₃) ∧
        G.Adj (x ⟨(i₃.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.2)⟩)
          (y ⟨(j₃.1 + 1) % L', Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.2)⟩))
  | blueAntimonotoneTwoCycles (hKK' : K ≠ K')
      (i₁ i₂ i₃ : Fin L)
      (hi₁₂ : i₁.1 + 2 ≤ i₂.1) (hi₂₃ : i₂.1 + 2 ≤ i₃.1) (hi₃₁ : i₃.1 + 2 ≤ L + i₁.1)
      (j₁ j₂ j₃ : Fin L')
      (hj₁₂ : j₁.1 < j₂.1) (hj₂₃ : j₂.1 < j₃.1)
      (hb₁ : G.Adj (x i₁) (y ⟨(j₃.1 + 1) % L', Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.2)⟩) ∧
        G.Adj (x ⟨(i₁.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.2)⟩) (y j₃))
      (hb₂ : G.Adj (x i₂) (y ⟨(j₂.1 + 1) % L', Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.2)⟩) ∧
        G.Adj (x ⟨(i₂.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.2)⟩) (y j₂))
      (hb₃ : G.Adj (x i₃) (y ⟨(j₁.1 + 1) % L', Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.2)⟩) ∧
        G.Adj (x ⟨(i₃.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.2)⟩) (y j₁))

private def cycNext {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩

private def cycEdge {V : Type*} {L : ℕ} (hL : 0 < L) (x : Fin L → V) (i : Fin L) : Sym2 V :=
  s(x i, x (cycNext hL i))

private lemma cycEdge_injective {V : Type*} {L : ℕ} (hL : 3 ≤ L) {x : Fin L → V}
    (hx_inj : Function.Injective x) :
    Function.Injective (cycEdge (by omega : 0 < L) x) := by
  intro i j hij
  simp only [cycEdge, Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hx_inj h1
  · exfalso
    have hi : i.1 = (j.1 + 1) % L := congrArg Fin.val (hx_inj h1)
    have hj : (i.1 + 1) % L = j.1 := congrArg Fin.val (hx_inj h2)
    have hi2 := i.2
    have hj2 := j.2
    rcases lt_or_ge (j.1 + 1) L with hlt1 | hge1
    · rw [Nat.mod_eq_of_lt hlt1] at hi
      rcases lt_or_ge (i.1 + 1) L with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hj; omega
      · have : i.1 + 1 = L := by omega
        rw [this, Nat.mod_self] at hj; omega
    · have : j.1 + 1 = L := by omega
      rw [this, Nat.mod_self] at hi
      rw [hi, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < L)] at hj
      omega

private lemma range_cycEdge_eq_compEdges {V : Type*} [Finite V] {G C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K : C₁.ConnectedComponent} {L : ℕ} (hL : 3 ≤ L) {x : Fin L → V}
    (hx_inj : Function.Injective x) (hx_range : Set.range x = K.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    Set.range (cycEdge (by omega : 0 < L) x) = compEdges C₁ K := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hreg : ∀ t : Fin L, ∀ w, C₁.Adj (x t) w →
      w = x ⟨(t.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩ ∨
      w = x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
    fun t w hw ↦ adj_of_cycleParam hC₁.isRegularOfDegree hL hx_inj hx_adj t w hw
  ext e
  rw [Set.mem_range, mem_compEdges_iff]
  have hiff := mem_edgeSet_component_iff_exists_cycleEdge hL hx_range hx_adj hreg (e := e)
  constructor
  · rintro ⟨t, rfl⟩
    exact hiff.mpr ⟨t, rfl⟩
  · intro he
    obtain ⟨t, ht⟩ := hiff.mp he
    exact ⟨t, ht.symm⟩

private lemma red_or_blue_of_implanted {V : Type*} {G C : SimpleGraph V} {L L' : ℕ}
    (hL : 0 < L) (hL' : 0 < L') {x : Fin L → V} {y : Fin L' → V} {i : Fin L} {j : Fin L'}
    (himp : IsImplantedC4Pair G C (cycEdge hL x i) (cycEdge hL' y j)) :
    (G.Adj (x i) (y j) ∧ G.Adj (x (cycNext hL i)) (y (cycNext hL' j))) ∨
    (G.Adj (x i) (y (cycNext hL' j)) ∧ G.Adj (x (cycNext hL i)) (y j)) := by
  rw [cycEdge, cycEdge, isImplantedC4Pair_mk_iff] at himp
  rcases himp.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2.1.symm, h1.1⟩
  · exact Or.inl ⟨h2.1.symm, h1.1⟩

private def FarApart (L : ℕ) (i j : Fin L) : Prop :=
  (i.1 < j.1 ∧ 3 ≤ j.1 - i.1 ∧ 3 ≤ L - j.1 + i.1) ∨
  (j.1 < i.1 ∧ 3 ≤ i.1 - j.1 ∧ 3 ≤ L - i.1 + j.1)

private lemma farApart_symm {L : ℕ} {i j : Fin L} (h : FarApart L i j) : FarApart L j i :=
  h.symm

private lemma farApart_irrefl {L : ℕ} (i : Fin L) : ¬ FarApart L i i := by
  rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact lt_irrefl _ h

private lemma card_not_farApart_le_five {L : ℕ} (hL : 5 ≤ L) (i : Fin L) :
    {j : Fin L | ¬ FarApart L i j}.ncard ≤ 5 := by
  classical
  have hL0 : 0 < L := by omega
  let S : Finset (Fin L) :=
    {i, ⟨(i.1 + 1) % L, Nat.mod_lt _ hL0⟩, ⟨(i.1 + 2) % L, Nat.mod_lt _ hL0⟩,
     ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL0⟩, ⟨(i.1 + L - 2) % L, Nat.mod_lt _ hL0⟩}
  have hsub : {j : Fin L | ¬ FarApart L i j} ⊆ (S : Set (Fin L)) := by
    intro j hj
    simp only [Set.mem_ofPred_eq, FarApart, not_or, not_and_or, not_lt, not_le] at hj
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have hi := i.2
    have hj2 := j.2
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · rcases hj.1 with h1 | h2 | h3
      · omega
      · have hcases : j.1 = i.1 + 1 ∨ j.1 = i.1 + 2 := by omega
        rcases hcases with h | h
        · right; left; rw [h, Nat.mod_eq_of_lt (by omega)]
        · right; right; left; rw [h, Nat.mod_eq_of_lt (by omega)]
      · have hcases : j.1 + 1 = L + i.1 ∨ j.1 + 2 = L + i.1 := by omega
        rcases hcases with h | h
        · right; right; right; left
          have : i.1 + L - 1 = j.1 := by omega
          rw [this, Nat.mod_eq_of_lt hj2]
        · right; right; right; right
          have : i.1 + L - 2 = j.1 := by omega
          rw [this, Nat.mod_eq_of_lt hj2]
    · left; exact heq.symm
    · rcases hj.2 with h1 | h2 | h3
      · omega
      · have hcases : i.1 = j.1 + 1 ∨ i.1 = j.1 + 2 := by omega
        rcases hcases with h | h
        · right; right; right; left
          have : i.1 + L - 1 = L + j.1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj2]
        · right; right; right; right
          have : i.1 + L - 2 = L + j.1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj2]
      · have hcases : i.1 + 1 = L + j.1 ∨ i.1 + 2 = L + j.1 := by omega
        rcases hcases with h | h
        · right; left
          rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt hj2]
        · right; right; left
          rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt hj2]
  have hcard : S.card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    simp
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset]; exact hcard)

private lemma exists_good_crossing_pair {L : ℕ} (hL : 7 ≤ L)
    (a b c d e f : Fin L)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (hde : d.1 < e.1) (hef : e.1 < f.1) :
    (3 ≤ (d.1 - b.1) + (L - e.1 + a.1) ∧ 3 ≤ (b.1 - a.1) + (e.1 - d.1)) ∨
    (3 ≤ (d.1 - c.1) + (L - f.1 + a.1) ∧ 3 ≤ (c.1 - a.1) + (f.1 - d.1)) ∨
    (3 ≤ (e.1 - c.1) + (L - f.1 + b.1) ∧ 3 ≤ (c.1 - b.1) + (f.1 - e.1)) := by
  have hf := f.2
  omega

private def color3 (L : ℕ) (i : Fin L) : Fin 3 :=
  if i.1 + 1 = L then 2 else if i.1 % 2 = 0 then 0 else 1

private lemma gap_two_of_color3_eq {L : ℕ} {i j : Fin L} (hij : i.1 < j.1)
    (hcol : color3 L i = color3 L j) :
    i.1 + 2 ≤ j.1 ∧ j.1 + 2 ≤ L + i.1 := by
  have hi := i.2
  have hj := j.2
  unfold color3 at hcol
  split_ifs at hcol <;> omega

private lemma ncard_adj_pairs_eq_two_mul_edges {W : Type*} [Finite W] (H : SimpleGraph W) :
    {p : W × W | H.Adj p.1 p.2}.ncard = 2 * H.edgeSet.ncard := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  let f : W → Finset (W × W) := fun u ↦
    (H.neighborFinset u).map ⟨fun v ↦ (u, v), fun _ _ h ↦ congrArg Prod.snd h⟩
  have heq : {p : W × W | H.Adj p.1 p.2} = ↑(Finset.univ.biUnion f) := by
    ext ⟨u, v⟩
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · intro hadj
      refine ⟨u, Finset.mem_univ u, ?_⟩
      simp only [f, Finset.mem_map, SimpleGraph.mem_neighborFinset]
      exact ⟨v, hadj, rfl⟩
    · rintro ⟨w, _, hmem⟩
      simp only [f, Finset.mem_map, SimpleGraph.mem_neighborFinset] at hmem
      rcases hmem with ⟨v', hadj, heq'⟩
      have h1 : w = u := congrArg Prod.fst heq'
      have h2 : v' = v := congrArg Prod.snd heq'
      exact h1 ▸ h2 ▸ hadj
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset W) f := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    simp only [f, Finset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, heq'⟩
    exact hne (congrArg Prod.fst heq').symm
  rw [heq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

private lemma extract_same_cycle {V : Type*} [Finite V] {G C C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K K' : C₁.ConnectedComponent} (hKK' : K = K')
    {L L' : ℕ} (hL : 3 ≤ L) {x : Fin L → V} {y : Fin L' → V}
    (hx_inj : Function.Injective x) (hx_range : Set.range x = K.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    {X Y : Set (Sym2 V)} (hX : X ⊆ compEdges C₁ K) (hY : Y ⊆ compEdges C₁ K')
    {η c : ℝ} (hη : 0 < η) {M₀ : ℕ} (hM7 : 7 ≤ M₀)
    (hM_thresh : 5 + 2 * c ≤ 4 * (M₀ : ℝ) ^ η)
    (hXcard : M₀ ≤ X.ncard)
    (hpair : 4 * ((X ∪ Y).ncard : ℝ) ^ (1 + η) ≤ (implantedPairCount G C X Y : ℝ))
    (hparab : ∀ {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W) {f : W → ℝ},
      Function.Injective f →
      c * (Fintype.card W : ℝ) ≤ (H.edgeSet.ncard : ℝ) →
      ∃ u₁ u₂ u₃ v₁ v₂ v₃ : W,
        H.Adj u₁ v₁ ∧ H.Adj u₂ v₂ ∧ H.Adj u₃ v₃ ∧
        f u₁ < f u₂ ∧ f u₂ < f u₃ ∧ f u₃ < f v₁ ∧ f v₁ < f v₂ ∧ f v₂ < f v₃) :
    SwitchConfiguration G K K' x y := by
  classical
  have hL0 : 0 < L := by omega
  have hinjE : Function.Injective (cycEdge hL0 x) := cycEdge_injective hL hx_inj
  have hrangeE : Set.range (cycEdge hL0 x) = compEdges C₁ K :=
    range_cycEdge_eq_compEdges hC₁ hL hx_inj hx_range hx_adj
  have hY' : Y ⊆ compEdges C₁ K := hKK' ▸ hY
  have hXY_sub : X ∪ Y ⊆ compEdges C₁ K := Set.union_subset hX hY'
  have hL_ge : 7 ≤ L := by
    have h1 : X.ncard ≤ (compEdges C₁ K).ncard := Set.ncard_le_ncard hX (Set.toFinite _)
    have h2 : (compEdges C₁ K).ncard = L := by
      rw [← hrangeE, ← Nat.card_coe_set_eq,
        ← Nat.card_congr (Equiv.ofInjective (cycEdge hL0 x) hinjE), Nat.card_fin]
    omega
  let W := {i : Fin L // cycEdge hL0 x i ∈ X ∪ Y}
  have hW_card : Fintype.card W = (X ∪ Y).ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective
      (fun w : W ↦ (⟨cycEdge hL0 x w.1, w.2⟩ : ↥(X ∪ Y))) ?_)
    constructor
    · intro w₁ w₂ h
      exact Subtype.ext (hinjE (congrArg Subtype.val h))
    · rintro ⟨e, he⟩
      have heK : e ∈ Set.range (cycEdge hL0 x) := hrangeE.symm ▸ hXY_sub he
      obtain ⟨i, rfl⟩ := heK
      exact ⟨⟨i, he⟩, rfl⟩
  have hM_le_W : M₀ ≤ Fintype.card W := by
    rw [hW_card]
    exact hXcard.trans (Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _))
  have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let H : SimpleGraph W :=
    { Adj := fun u v ↦ FarApart L u.1 v.1 ∧
        IsImplantedC4Pair G C (cycEdge hL0 x u.1) (cycEdge hL0 x v.1) ∧
        ((cycEdge hL0 x u.1 ∈ X ∧ cycEdge hL0 x v.1 ∈ Y) ∨
         (cycEdge hL0 x v.1 ∈ X ∧ cycEdge hL0 x u.1 ∈ Y))
      symm := ⟨fun _ _ ⟨hf, hi, hxy⟩ ↦ ⟨farApart_symm hf, hi.symm, hxy.symm⟩⟩
      loopless := ⟨fun u ⟨hf, _, _⟩ ↦ farApart_irrefl u.1 hf⟩ }
  let P_all : Set (W × W) :=
    {p | cycEdge hL0 x p.1.1 ∈ X ∧ cycEdge hL0 x p.2.1 ∈ Y ∧
      IsImplantedC4Pair G C (cycEdge hL0 x p.1.1) (cycEdge hL0 x p.2.1)}
  have hPall_card : P_all.ncard = implantedPairCount G C X Y := by
    rw [implantedPairCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective
      (fun q : P_all ↦
        (⟨(cycEdge hL0 x q.1.1.1, cycEdge hL0 x q.1.2.1), q.2⟩ :
          ↥{p : Sym2 V × Sym2 V | p.1 ∈ X ∧ p.2 ∈ Y ∧ IsImplantedC4Pair G C p.1 p.2})) ?_)
    constructor
    · rintro ⟨⟨u₁, v₁⟩, _⟩ ⟨⟨u₂, v₂⟩, _⟩ h
      have hv := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (Subtype.ext (hinjE (congrArg Prod.fst hv)))
        (Subtype.ext (hinjE (congrArg Prod.snd hv))))
    · rintro ⟨⟨e₁, e₂⟩, he₁, he₂, himp⟩
      obtain ⟨i, rfl⟩ : e₁ ∈ Set.range (cycEdge hL0 x) := hrangeE.symm ▸ hX he₁
      obtain ⟨j, rfl⟩ : e₂ ∈ Set.range (cycEdge hL0 x) := hrangeE.symm ▸ hY' he₂
      exact ⟨⟨(⟨i, Or.inl he₁⟩, ⟨j, Or.inr he₂⟩), he₁, he₂, himp⟩, rfl⟩
  let P_far : Set (W × W) := {p ∈ P_all | FarApart L p.1.1 p.2.1}
  let P_close : Set (W × W) := {p ∈ P_all | ¬ FarApart L p.1.1 p.2.1}
  have hP_split : P_all.ncard ≤ P_far.ncard + P_close.ncard := by
    have hsub : P_all ⊆ P_far ∪ P_close := fun p hp ↦ by
      by_cases hf : FarApart L p.1.1 p.2.1
      · exact Or.inl ⟨hp, hf⟩
      · exact Or.inr ⟨hp, hf⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le P_far P_close)
  have hPfar_le : P_far.ncard ≤ 2 * H.edgeSet.ncard := by
    rw [← ncard_adj_pairs_eq_two_mul_edges H]
    exact Set.ncard_le_ncard (fun p ⟨⟨h1, h2, himp⟩, hfar⟩ ↦ ⟨hfar, himp, Or.inl ⟨h1, h2⟩⟩)
      (Set.toFinite _)
  have hPclose_le : P_close.ncard ≤ 5 * Fintype.card W := by
    let f : W → Finset (W × W) := fun u ↦
      (Finset.univ.filter fun v : W ↦ ¬ FarApart L u.1 v.1).map
        ⟨fun v ↦ (u, v), fun _ _ h ↦ congrArg Prod.snd h⟩
    have hsub : P_close ⊆ ↑(Finset.univ.biUnion f) := by
      rintro ⟨u, v⟩ ⟨_, hnf⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨u, Finset.mem_univ u, ?_⟩
      simp only [f, Finset.mem_map, Finset.mem_filter]
      exact ⟨v, ⟨Finset.mem_univ v, hnf⟩, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset W) f := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      simp only [f, Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    have hdeg_le : ∀ u : W, (f u).card ≤ 5 := by
      intro u
      rw [Finset.card_map]
      have hle : (Finset.univ.filter fun v : W ↦ ¬ FarApart L u.1 v.1).card ≤
          {j : Fin L | ¬ FarApart L u.1 j}.ncard := by
        rw [← Set.ncard_coe_finset]
        have hinjW : Set.InjOn (fun v : W ↦ v.1)
            ↑(Finset.univ.filter fun v : W ↦ ¬ FarApart L u.1 v.1) :=
          fun _ _ _ _ h ↦ Subtype.ext h
        rw [← hinjW.ncard_image]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro j ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.mp hv).2
      exact hle.trans (card_not_farApart_le_five (by omega) u.1)
    calc
      P_close.ncard ≤ (↑(Finset.univ.biUnion f) : Set (W × W)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (Finset.univ.biUnion f).card := Set.ncard_coe_finset _
      _ = ∑ u : W, (f u).card := Finset.card_biUnion hdisj
      _ ≤ ∑ _u : W, 5 := Finset.sum_le_sum fun u _ ↦ hdeg_le u
      _ = 5 * Fintype.card W := by simp [Nat.mul_comm]
  by_cases hblue : ∃ u v : W, H.Adj u v ∧
      G.Adj (x u.1) (x (cycNext hL0 v.1)) ∧ G.Adj (x (cycNext hL0 u.1)) (x v.1)
  · rcases hblue with ⟨u, v, huv, h1, h2⟩
    rcases huv.1 with ⟨hlt, hg1, hg2⟩ | ⟨hlt, hg1, hg2⟩
    · exact SwitchConfiguration.blueSameCycle hKK' u.1 v.1 hlt hg1 hg2 h1 h2
    · exact SwitchConfiguration.blueSameCycle hKK' v.1 u.1 hlt hg1 hg2 h2.symm h1.symm
  · push Not at hblue
    have hall_red : ∀ u v : W, H.Adj u v →
        G.Adj (x u.1) (x v.1) ∧ G.Adj (x (cycNext hL0 u.1)) (x (cycNext hL0 v.1)) := by
      intro u v huv
      rcases red_or_blue_of_implanted hL0 hL0 huv.2.1 with hred | ⟨hb1, hb2⟩
      · exact hred
      · exact False.elim (hblue u v huv hb1 hb2)
    have hH_edges : c * (Fintype.card W : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
      have hP_r : (implantedPairCount G C X Y : ℝ) ≤
          2 * (H.edgeSet.ncard : ℝ) + 5 * (Fintype.card W : ℝ) := by
        rw [← hPall_card]
        have hnat : P_all.ncard ≤ 2 * H.edgeSet.ncard + 5 * Fintype.card W :=
          hP_split.trans (Nat.add_le_add hPfar_le hPclose_le)
        exact_mod_cast hnat
      have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
        exact_mod_cast (show 0 < Fintype.card W by omega)
      have hW_pow : (M₀ : ℝ) ^ η ≤ (Fintype.card W : ℝ) ^ η :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hM_le_W) hη.le
      have hthreshW : 5 + 2 * c ≤ 4 * (Fintype.card W : ℝ) ^ η := by linarith
      have h4W : (5 + 2 * c) * (Fintype.card W : ℝ) ≤
          4 * (Fintype.card W : ℝ) ^ (1 + η) := by
        have hsplit : (Fintype.card W : ℝ) ^ (1 + η) =
            (Fintype.card W : ℝ) * (Fintype.card W : ℝ) ^ η := by
          rw [Real.rpow_add hW_pos, Real.rpow_one]
        rw [hsplit]
        nlinarith [mul_le_mul_of_nonneg_right hthreshW hW_pos.le]
      rw [← hW_card] at hpair
      linarith
    have hf_inj : Function.Injective (fun w : W ↦ (w.1.1 : ℝ)) :=
      fun _ _ h ↦ Subtype.ext (Fin.ext (Nat.cast_injective h))
    obtain ⟨u₁, u₂, u₃, v₁, v₂, v₃, ha1, ha2, ha3, h12, h23, h34, h45, h56⟩ :=
      hparab H hf_inj hH_edges
    have hi12 : u₁.1.1 < u₂.1.1 := by exact_mod_cast h12
    have hi23 : u₂.1.1 < u₃.1.1 := by exact_mod_cast h23
    have hi34 : u₃.1.1 < v₁.1.1 := by exact_mod_cast h34
    have hi45 : v₁.1.1 < v₂.1.1 := by exact_mod_cast h45
    have hi56 : v₂.1.1 < v₃.1.1 := by exact_mod_cast h56
    have hr1 := hall_red u₁ v₁ ha1
    have hr2 := hall_red u₂ v₂ ha2
    have hr3 := hall_red u₃ v₃ ha3
    rcases exists_good_crossing_pair hL_ge u₁.1 u₂.1 u₃.1 v₁.1 v₂.1 v₃.1
      hi12 hi23 hi34 hi45 hi56 with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
    · exact SwitchConfiguration.redCrossingSameCycle hKK' u₁.1 u₂.1 v₁.1 v₂.1
        hi12 (hi23.trans hi34) hi45 hg1 hg2 hr1.1 hr1.2 hr2.1 hr2.2
    · exact SwitchConfiguration.redCrossingSameCycle hKK' u₁.1 u₃.1 v₁.1 v₃.1
        (hi12.trans hi23) hi34 (hi45.trans hi56) hg1 hg2 hr1.1 hr1.2 hr3.1 hr3.2
    · exact SwitchConfiguration.redCrossingSameCycle hKK' u₂.1 u₃.1 v₂.1 v₃.1
        hi23 (hi34.trans hi45) hi56 hg1 hg2 hr2.1 hr2.2 hr3.1 hr3.2

private lemma extract_two_cycles {V : Type*} [Finite V] {G C C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K K' : C₁.ConnectedComponent} (hKK' : K ≠ K')
    {L L' : ℕ} (hL : 3 ≤ L) (hL' : 3 ≤ L') {x : Fin L → V} {y : Fin L' → V}
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hx_range : Set.range x = K.supp) (hy_range : Set.range y = K'.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hy_adj : ∀ t : Fin L', C₁.Adj (y t) (y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    {X Y : Set (Sym2 V)} (hX : X ⊆ compEdges C₁ K) (hY : Y ⊆ compEdges C₁ K')
    {η c : ℝ} (hη : 0 < η) {M₀ : ℕ} (hM7 : 7 ≤ M₀)
    (hM_red : 6 ≤ (M₀ : ℝ) ^ η) (hM_blue : (3 / 2) * c ≤ (M₀ : ℝ) ^ η)
    (hXcard : M₀ ≤ X.ncard) (hYcard : M₀ ≤ Y.ncard)
    (hpair : 4 * ((X ∪ Y).ncard : ℝ) ^ (1 + η) ≤ (implantedPairCount G C X Y : ℝ))
    (hanti : ∀ {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W) {A : Set W} {f : W → ℝ},
      (∀ ⦃u v : W⦄, H.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)) →
      Set.InjOn f A → Set.InjOn f Aᶜ →
      c * (Fintype.card W : ℝ) ≤ (H.edgeSet.ncard : ℝ) →
      ∃ u₁ u₂ u₃ v₁ v₂ v₃ : W,
        u₁ ∈ A ∧ u₂ ∈ A ∧ u₃ ∈ A ∧ v₁ ∉ A ∧ v₂ ∉ A ∧ v₃ ∉ A ∧
        H.Adj u₁ v₁ ∧ H.Adj u₂ v₂ ∧ H.Adj u₃ v₃ ∧
        f u₁ < f u₂ ∧ f u₂ < f u₃ ∧ f v₃ < f v₂ ∧ f v₂ < f v₁) :
    SwitchConfiguration G K K' x y := by
  classical
  have hL0 : 0 < L := by omega
  have hL'0 : 0 < L' := by omega
  have hinjX : Function.Injective (cycEdge hL0 x) := cycEdge_injective hL hx_inj
  have hinjY : Function.Injective (cycEdge hL'0 y) := cycEdge_injective hL' hy_inj
  have hrangeX : Set.range (cycEdge hL0 x) = compEdges C₁ K :=
    range_cycEdge_eq_compEdges hC₁ hL hx_inj hx_range hx_adj
  have hrangeY : Set.range (cycEdge hL'0 y) = compEdges C₁ K' :=
    range_cycEdge_eq_compEdges hC₁ hL' hy_inj hy_range hy_adj
  have hdisjXY : Disjoint X Y := (compEdges_disjoint hKK').mono hX hY
  have hXY_sum : (X ∪ Y).ncard = X.ncard + Y.ncard :=
    Set.ncard_union_eq hdisjXY (Set.toFinite _) (Set.toFinite _)
  let Xidx : Set (Fin L) := {i | cycEdge hL0 x i ∈ X}
  let Yidx : Set (Fin L') := {j | cycEdge hL'0 y j ∈ Y}
  have hXidx_card : Xidx.ncard = X.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective (fun i : Xidx ↦ (⟨cycEdge hL0 x i.1, i.2⟩ : X)) ?_)
    constructor
    · intro a b h; exact Subtype.ext (hinjX (congrArg Subtype.val h))
    · rintro ⟨e, he⟩
      obtain ⟨i, rfl⟩ : e ∈ Set.range (cycEdge hL0 x) := hrangeX.symm ▸ hX he
      exact ⟨⟨i, he⟩, rfl⟩
  have hYidx_card : Yidx.ncard = Y.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective (fun j : Yidx ↦ (⟨cycEdge hL'0 y j.1, j.2⟩ : Y)) ?_)
    constructor
    · intro a b h; exact Subtype.ext (hinjY (congrArg Subtype.val h))
    · rintro ⟨e, he⟩
      obtain ⟨j, rfl⟩ : e ∈ Set.range (cycEdge hL'0 y) := hrangeY.symm ▸ hY he
      exact ⟨⟨j, he⟩, rfl⟩
  let P_all : Set (Fin L × Fin L') :=
    {p | p.1 ∈ Xidx ∧ p.2 ∈ Yidx ∧
      IsImplantedC4Pair G C (cycEdge hL0 x p.1) (cycEdge hL'0 y p.2)}
  have hPall_card : P_all.ncard = implantedPairCount G C X Y := by
    rw [implantedPairCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective
      (fun q : P_all ↦
        (⟨(cycEdge hL0 x q.1.1, cycEdge hL'0 y q.1.2), q.2⟩ :
          ↥{p : Sym2 V × Sym2 V | p.1 ∈ X ∧ p.2 ∈ Y ∧ IsImplantedC4Pair G C p.1 p.2})) ?_)
    constructor
    · rintro ⟨⟨i₁, j₁⟩, _⟩ ⟨⟨i₂, j₂⟩, _⟩ h
      have hv := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (hinjX (congrArg Prod.fst hv)) (hinjY (congrArg Prod.snd hv)))
    · rintro ⟨⟨e₁, e₂⟩, he₁, he₂, himp⟩
      obtain ⟨i, rfl⟩ : e₁ ∈ Set.range (cycEdge hL0 x) := hrangeX.symm ▸ hX he₁
      obtain ⟨j, rfl⟩ : e₂ ∈ Set.range (cycEdge hL'0 y) := hrangeY.symm ▸ hY he₂
      exact ⟨⟨(i, j), he₁, he₂, himp⟩, rfl⟩
  let Pred : Fin 3 → Set (Fin L × Fin L') := fun col ↦
    {p ∈ P_all | color3 L p.1 = col ∧
      G.Adj (x p.1) (y p.2) ∧ G.Adj (x (cycNext hL0 p.1)) (y (cycNext hL'0 p.2))}
  let Pblue : Fin 3 → Set (Fin L × Fin L') := fun col ↦
    {p ∈ P_all | color3 L p.1 = col ∧
      G.Adj (x p.1) (y (cycNext hL'0 p.2)) ∧ G.Adj (x (cycNext hL0 p.1)) (y p.2)}
  have hcover : P_all ⊆ ⋃ col : Fin 3, (Pred col ∪ Pblue col) := by
    intro p hp
    rw [Set.mem_iUnion]
    refine ⟨color3 L p.1, ?_⟩
    rcases red_or_blue_of_implanted hL0 hL'0 hp.2.2 with hred | hblue
    · exact Or.inl ⟨hp, rfl, hred⟩
    · exact Or.inr ⟨hp, rfl, hblue⟩
  have hsum_le : P_all.ncard ≤ ∑ col : Fin 3, ((Pred col).ncard + (Pblue col).ncard) := by
    have h1 : P_all.ncard ≤ (↑(Finset.univ.biUnion fun col : Fin 3 ↦
        (Pred col ∪ Pblue col).toFinset) : Set (Fin L × Fin L')).ncard := by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro p hp
      obtain ⟨col, hcol⟩ := Set.mem_iUnion.mp (hcover hp)
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨col, Finset.mem_univ col, Set.mem_toFinset.mpr hcol⟩
    rw [Set.ncard_coe_finset] at h1
    refine h1.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun col _ ↦ ?_))
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    exact Set.ncard_union_le (Pred col) (Pblue col)
  have hbucket : ∃ col : Fin 3,
      (2 / 3) * ((X ∪ Y).ncard : ℝ) ^ (1 + η) ≤ ((Pred col).ncard : ℝ) ∨
      (2 / 3) * ((X ∪ Y).ncard : ℝ) ^ (1 + η) ≤ ((Pblue col).ncard : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ col : Fin 3, (((Pred col).ncard : ℝ) + ((Pblue col).ncard : ℝ))) <
        4 * ((X ∪ Y).ncard : ℝ) ^ (1 + η) := by
      have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ _⟩
      calc
        ∑ col : Fin 3, (((Pred col).ncard : ℝ) + ((Pblue col).ncard : ℝ))
            < ∑ _col : Fin 3, (4 / 3) * ((X ∪ Y).ncard : ℝ) ^ (1 + η) := by
          refine Finset.sum_lt_sum_of_nonempty hne fun col _ ↦ ?_
          linarith [(hno col).1, (hno col).2]
        _ = 3 * ((4 / 3) * ((X ∪ Y).ncard : ℝ) ^ (1 + η)) := by simp
        _ = 4 * ((X ∪ Y).ncard : ℝ) ^ (1 + η) := by ring
    have hsum_r : (implantedPairCount G C X Y : ℝ) ≤
        ∑ col : Fin 3, (((Pred col).ncard : ℝ) + ((Pblue col).ncard : ℝ)) := by
      rw [← hPall_card]
      exact_mod_cast hsum_le
    linarith
  obtain ⟨col, hcol_win⟩ := hbucket
  let Lside := {i : Fin L // i ∈ Xidx ∧ color3 L i = col}
  let Rside := {j : Fin L' // j ∈ Yidx}
  let Wbip := Lside ⊕ Rside
  let A : Set Wbip := Set.range Sum.inl
  let f : Wbip → ℝ := Sum.elim (fun u ↦ (u.1.1 : ℝ)) (fun v ↦ (v.1.1 : ℝ))
  have hfA : Set.InjOn f A := by
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ h
    exact congrArg Sum.inl (Subtype.ext (Fin.ext (by simpa [f] using h)))
  have hfAc : Set.InjOn f Aᶜ := by
    rintro (u | v₁) h1 (u' | v₂) h2 h
    · exact absurd ⟨u, rfl⟩ h1
    · exact absurd ⟨u, rfl⟩ h1
    · exact absurd ⟨u', rfl⟩ h2
    · exact congrArg Sum.inr (Subtype.ext (Fin.ext (by simpa [f] using h)))
  have hWbip_le : Fintype.card Wbip ≤ (X ∪ Y).ncard := by
    rw [Fintype.card_sum, hXY_sum, ← hXidx_card, ← hYidx_card]
    have hLle : Fintype.card Lside ≤ Xidx.ncard := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
      change Nat.card ↥{i : Fin L | i ∈ Xidx ∧ color3 L i = col} ≤ Nat.card ↥Xidx
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
    have hReq : Fintype.card Rside = Yidx.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  have hWbip_ne : Nonempty Wbip := by
    have hpos : 0 < Fintype.card Rside := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hYidx_card]; omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨Sum.inr v⟩
  have hM_le_XY : M₀ ≤ (X ∪ Y).ncard :=
    hXcard.trans (Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _))
  have hXY_pos : (0 : ℝ) < ((X ∪ Y).ncard : ℝ) := by
    exact_mod_cast (show 0 < (X ∪ Y).ncard by omega)
  have hMpow_le : (M₀ : ℝ) ^ η ≤ ((X ∪ Y).ncard : ℝ) ^ η :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hM_le_XY) hη.le
  let mkBip (Q : Set (Fin L × Fin L')) : SimpleGraph Wbip :=
    { Adj := fun a b ↦ match a, b with
        | .inl u, .inr v => (u.1, v.1) ∈ Q
        | .inr v, .inl u => (u.1, v.1) ∈ Q
        | _, _ => False
      symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
      loopless := ⟨fun a h ↦ by cases a <;> exact h⟩ }
  have hbip_prop : ∀ (Q : Set (Fin L × Fin L')) ⦃a b : Wbip⦄,
      (mkBip Q).Adj a b → (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) := by
    rintro Q (u | v) (u' | v') h
    · exact False.elim h
    · exact Or.inl ⟨⟨u, rfl⟩, by simp [A]⟩
    · exact Or.inr ⟨by simp [A], ⟨u', rfl⟩⟩
    · exact False.elim h
  have hbip_edges : ∀ (Q : Set (Fin L × Fin L')),
      (∀ p ∈ Q, p.1 ∈ Xidx ∧ color3 L p.1 = col ∧ p.2 ∈ Yidx) →
      (mkBip Q).edgeSet.ncard = Q.ncard := by
    intro Q hQ
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun q : Q ↦
        (⟨s(Sum.inl ⟨q.1.1, (hQ q.1 q.2).1, (hQ q.1 q.2).2.1⟩,
            Sum.inr ⟨q.1.2, (hQ q.1 q.2).2.2⟩), q.2⟩ : (mkBip Q).edgeSet)) ?_)).symm
    constructor
    · rintro ⟨⟨i₁, j₁⟩, h1⟩ ⟨⟨i₂, j₂⟩, h2⟩ heq
      have hv := congrArg Subtype.val heq
      simp only [Sym2.eq_iff] at hv
      rcases hv with ⟨hl, hr⟩ | ⟨hl, _⟩
      · exact Subtype.ext (Prod.ext (congrArg Subtype.val (Sum.inl.inj hl))
          (congrArg Subtype.val (Sum.inr.inj hr)))
      · exact False.elim (Sum.inl_ne_inr hl)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      rcases a with u | v <;> rcases b with u' | v'
      · exact False.elim he
      · exact ⟨⟨(u.1, v'.1), he⟩, rfl⟩
      · exact ⟨⟨(u'.1, v.1), he⟩, Subtype.ext Sym2.eq_swap⟩
      · exact False.elim he
  rcases hcol_win with hred_win | hblue_win
  · let Hred := mkBip (Pred col)
    have hHred_card : Hred.edgeSet.ncard = (Pred col).ncard :=
      hbip_edges (Pred col) fun p ⟨hp, hcol, _, _⟩ ↦ ⟨hp.1, hcol, hp.2.1⟩
    have hedges : 3 * Fintype.card Wbip + 1 ≤ Hred.edgeSet.ncard := by
      have h1 : (3 * Fintype.card Wbip + 1 : ℝ) ≤ 4 * ((X ∪ Y).ncard : ℝ) := by
        have hW : (Fintype.card Wbip : ℝ) ≤ ((X ∪ Y).ncard : ℝ) := by exact_mod_cast hWbip_le
        have hXY1 : (1 : ℝ) ≤ ((X ∪ Y).ncard : ℝ) := by
          exact_mod_cast (show 1 ≤ (X ∪ Y).ncard by omega)
        linarith
      have h2 : 4 * ((X ∪ Y).ncard : ℝ) ≤ (2 / 3) * ((X ∪ Y).ncard : ℝ) ^ (1 + η) := by
        have hsplit : ((X ∪ Y).ncard : ℝ) ^ (1 + η) =
            ((X ∪ Y).ncard : ℝ) * ((X ∪ Y).ncard : ℝ) ^ η := by
          rw [Real.rpow_add hXY_pos, Real.rpow_one]
        rw [hsplit]
        nlinarith [mul_le_mul_of_nonneg_left (hM_red.trans hMpow_le) hXY_pos.le]
      have h3 : (3 * Fintype.card Wbip + 1 : ℝ) ≤ (Hred.edgeSet.ncard : ℝ) := by
        rw [hHred_card]; linarith
      exact_mod_cast h3
    obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, ha₁, ha₂, ha₃, hb₁, hb₂, hb₃,
      he₁, he₂, he₃, hf₁₂, hf₂₃, hg₁₂, hg₂₃⟩ :=
      SimpleGraph.exists_three_monotone_edges_twoLine Hred (hbip_prop (Pred col)) hfA hfAc hedges
    rcases a₁ with u₁ | v; swap; · simp [A] at ha₁
    rcases a₂ with u₂ | v; swap; · simp [A] at ha₂
    rcases a₃ with u₃ | v; swap; · simp [A] at ha₃
    rcases b₁ with u | v₁; · exact False.elim (hb₁ ⟨u, rfl⟩)
    rcases b₂ with u | v₂; · exact False.elim (hb₂ ⟨u, rfl⟩)
    rcases b₃ with u | v₃; · exact False.elim (hb₃ ⟨u, rfl⟩)
    have hu₁₂ : u₁.1.1 < u₂.1.1 := by simpa [f] using hf₁₂
    have hu₂₃ : u₂.1.1 < u₃.1.1 := by simpa [f] using hf₂₃
    have hv₁₂ : v₁.1.1 < v₂.1.1 := by simpa [f] using hg₁₂
    have hv₂₃ : v₂.1.1 < v₃.1.1 := by simpa [f] using hg₂₃
    have hgap₁₂ := gap_two_of_color3_eq hu₁₂ (u₁.2.2.trans u₂.2.2.symm)
    have hgap₂₃ := gap_two_of_color3_eq hu₂₃ (u₂.2.2.trans u₃.2.2.symm)
    have hgap₁₃ := gap_two_of_color3_eq (hu₁₂.trans hu₂₃) (u₁.2.2.trans u₃.2.2.symm)
    exact SwitchConfiguration.redMonotoneTwoCycles hKK' u₁.1 u₂.1 u₃.1
      hgap₁₂.1 hgap₂₃.1 hgap₁₃.2 v₁.1 v₂.1 v₃.1 hv₁₂ hv₂₃ he₁.2.2 he₂.2.2 he₃.2.2
  · let Hblue := mkBip (Pblue col)
    have hHblue_card : Hblue.edgeSet.ncard = (Pblue col).ncard :=
      hbip_edges (Pblue col) fun p ⟨hp, hcol, _, _⟩ ↦ ⟨hp.1, hcol, hp.2.1⟩
    have hedges : c * (Fintype.card Wbip : ℝ) ≤ (Hblue.edgeSet.ncard : ℝ) := by
      have h1 : c * (Fintype.card Wbip : ℝ) ≤ (2 / 3) * ((X ∪ Y).ncard : ℝ) ^ (1 + η) := by
        have hW : (Fintype.card Wbip : ℝ) ≤ ((X ∪ Y).ncard : ℝ) := by exact_mod_cast hWbip_le
        have hsplit : ((X ∪ Y).ncard : ℝ) ^ (1 + η) =
            ((X ∪ Y).ncard : ℝ) * ((X ∪ Y).ncard : ℝ) ^ η := by
          rw [Real.rpow_add hXY_pos, Real.rpow_one]
        rw [hsplit]
        have hc_le : c ≤ (2 / 3) * ((X ∪ Y).ncard : ℝ) ^ η := by
          have := hM_blue.trans hMpow_le; linarith
        calc
          c * (Fintype.card Wbip : ℝ)
              ≤ ((2 / 3) * ((X ∪ Y).ncard : ℝ) ^ η) * ((X ∪ Y).ncard : ℝ) :=
            mul_le_mul hc_le hW (Nat.cast_nonneg _) (by positivity)
          _ = (2 / 3) * (((X ∪ Y).ncard : ℝ) * ((X ∪ Y).ncard : ℝ) ^ η) := by ring
      rw [hHblue_card]
      exact h1.trans hblue_win
    obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, ha₁, ha₂, ha₃, hb₁, hb₂, hb₃,
      he₁, he₂, he₃, hf₁₂, hf₂₃, hg₃₂, hg₂₁⟩ :=
      hanti Hblue (hbip_prop (Pblue col)) hfA hfAc hedges
    rcases a₁ with u₁ | v; swap; · simp [A] at ha₁
    rcases a₂ with u₂ | v; swap; · simp [A] at ha₂
    rcases a₃ with u₃ | v; swap; · simp [A] at ha₃
    rcases b₁ with u | v₃; · exact False.elim (hb₁ ⟨u, rfl⟩)
    rcases b₂ with u | v₂; · exact False.elim (hb₂ ⟨u, rfl⟩)
    rcases b₃ with u | v₁; · exact False.elim (hb₃ ⟨u, rfl⟩)
    have hu₁₂ : u₁.1.1 < u₂.1.1 := by simpa [f] using hf₁₂
    have hu₂₃ : u₂.1.1 < u₃.1.1 := by simpa [f] using hf₂₃
    have hv₁₂ : v₁.1.1 < v₂.1.1 := by simpa [f] using hg₃₂
    have hv₂₃ : v₂.1.1 < v₃.1.1 := by simpa [f] using hg₂₁
    have hgap₁₂ := gap_two_of_color3_eq hu₁₂ (u₁.2.2.trans u₂.2.2.symm)
    have hgap₂₃ := gap_two_of_color3_eq hu₂₃ (u₂.2.2.trans u₃.2.2.symm)
    have hgap₁₃ := gap_two_of_color3_eq (hu₁₂.trans hu₂₃) (u₁.2.2.trans u₃.2.2.symm)
    exact SwitchConfiguration.blueAntimonotoneTwoCycles hKK' u₁.1 u₂.1 u₃.1
      hgap₁₂.1 hgap₂₃.1 hgap₁₃.2 v₁.1 v₂.1 v₃.1 hv₁₂ hv₂₃ he₁.2.2 he₂.2.2 he₃.2.2

/-- Geometric switch-configuration extraction: for any `η > 0`, there exists a threshold `M₀ ≥ 7`
such that whenever `K, K'` are (not necessarily distinct) connected components of a $2$-factor `C₁`
of `G` with cyclic parameterizations `x : Fin L → V`, `y : Fin L' → V`, and edge subsets
`X ⊆ compEdges C₁ K`, `Y ⊆ compEdges C₁ K'` of sizes at least `M₀` satisfy
`4 * |X ∪ Y| ^ (1 + η) ≤ implantedPairCount G C X Y`, one of the four $C_4$-switch configurations
in `SwitchConfiguration` occurs. -/
theorem extract_switch_config_of_claim_2cycles (η : ℝ) (hη : 0 < η) :
    ∃ M₀ : ℕ, 7 ≤ M₀ ∧
      ∀ {V : Type*} [Finite V] {G C C₁ : SimpleGraph V},
        IsTwoFactor G C₁ →
        ∀ {K K' : C₁.ConnectedComponent} {L L' : ℕ} (hL : 3 ≤ L) (hL' : 3 ≤ L')
          {x : Fin L → V} {y : Fin L' → V},
          Function.Injective x → Function.Injective y →
          Set.range x = K.supp → Set.range y = K'.supp →
          (∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
          (∀ t : Fin L', C₁.Adj (y t) (y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩)) →
          ∀ {X Y : Set (Sym2 V)},
            X ⊆ compEdges C₁ K →
            Y ⊆ compEdges C₁ K' →
            M₀ ≤ X.ncard →
            M₀ ≤ Y.ncard →
            4 * ((X ∪ Y).ncard : ℝ) ^ (1 + η) ≤ (implantedPairCount G C X Y : ℝ) →
            SwitchConfiguration G K K' x y := by
  obtain ⟨c₁, hc₁, hparab⟩ := SimpleGraph.exists_three_pairwise_interleaving_parabola.{0}
  obtain ⟨c₂, hc₂, hanti⟩ := SimpleGraph.exists_three_antimonotone_edges_twoLine.{0}
  let Cthresh : ℝ := max ((5 + 2 * c₁) / 4) (max 6 ((3 / 2) * c₂))
  obtain ⟨N, hN⟩ := exists_nat_rpow_gt (ε := η) (C := Cthresh) hη
  let M₀ : ℕ := max 7 N
  refine ⟨M₀, le_max_left 7 N, ?_⟩
  have hMpow : Cthresh < (M₀ : ℝ) ^ η := hN M₀ (le_max_right 7 N)
  have hM_same : 5 + 2 * c₁ ≤ 4 * (M₀ : ℝ) ^ η := by
    have : (5 + 2 * c₁) / 4 ≤ Cthresh := le_max_left _ _
    linarith
  have hM_red : 6 ≤ (M₀ : ℝ) ^ η := by
    have : (6 : ℝ) ≤ Cthresh := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hM_blue : (3 / 2) * c₂ ≤ (M₀ : ℝ) ^ η := by
    have : (3 / 2) * c₂ ≤ Cthresh := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  intro V _ G C C₁ hC₁ K K' L L' hL hL' x y hx_inj hy_inj hx_range hy_range hx_adj hy_adj
    X Y hX hY hXcard hYcard hpair
  by_cases hKK' : K = K'
  · exact extract_same_cycle hC₁ hKK' hL hx_inj hx_range hx_adj hX hY hη (le_max_left 7 N)
      hM_same hXcard hpair hparab
  · exact extract_two_cycles hC₁ hKK' hL hL' hx_inj hy_inj hx_range hy_range hx_adj hy_adj
      hX hY hη (le_max_left 7 N) hM_red hM_blue hXcard hYcard hpair hanti

end GeometricExtraction

end Papers.arxiv_2605_11288
