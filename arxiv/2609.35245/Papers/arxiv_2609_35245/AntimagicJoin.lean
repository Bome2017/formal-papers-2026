module

public import PaperLib.Combinatorics.SimpleGraph.Antimagic
public import Papers.arxiv_2609_35245.JoinGraph

import Papers.arxiv_2609_35245.TwoStageLabeling

/-!
# Antimagicness of Join Graphs and Join-Family Corollaries

Formalization of Section 2 and Section 3 of Grégoire Beaudoire, Cédric Bentz, and Christophe
Picouleau, *Antimagicness of join graphs* (`cograph-4.tex`,
lines 145–232): every finite join graph on at least three vertices (equivalently, not isomorphic
to $K_2$) admits a global antimagic edge labeling, together with all join-family corollaries and
a concrete `10`-vertex non-cograph join witness `(cycleGraph 5).join (cycleGraph 5)` outside the
$\Delta(G) \ge n - 2$ dense regime.

## Main declarations

* `Papers.arxiv_2609_35245.isAntimagic_join_fin_of_three_le`,
  `Papers.arxiv_2609_35245.isAntimagic_join_fin`, `Papers.arxiv_2609_35245.isAntimagic_join`:
  antimagicness of binary graph joins on finite vertex types with at least three total vertices.
* `Papers.arxiv_2609_35245.IsJoinGraph.isAntimagic`,
  `Papers.arxiv_2609_35245.IsJoinGraph.isAntimagic_of_isEmpty_iso_completeGraph_fin_two`: main
  join-graph antimagicness theorems.
* `Papers.arxiv_2609_35245.isAntimagic_completeGraph`,
  `Papers.arxiv_2609_35245.isAntimagic_completeBipartiteGraph`,
  `Papers.arxiv_2609_35245.isAntimagic_completeMultipartiteGraph`,
  `Papers.arxiv_2609_35245.isAntimagic_joinWheelGraph`,
  `Papers.arxiv_2609_35245.isAntimagic_joinWheelGraph_of_three_le_natCard`,
  `Papers.arxiv_2609_35245.IsCograph.isAntimagic_of_connected`,
  `Papers.arxiv_2609_35245.isAntimagic_of_not_connected_compl`,
  `Papers.arxiv_2609_35245.isAntimagic_compl_of_not_connected`,
  `Papers.arxiv_2609_35245.isAntimagic_of_join_family`: canonical join-family corollaries.
* `Papers.arxiv_2609_35245.antimagic_join_cycleGraph_five_witness`: concrete non-cograph join
  witness on `Fin 5 ⊕ Fin 5` (`10` vertices, `7`-regular).

## Source correspondence

Corresponds to `cograph-4.tex`:
* Section 2, Theorem 2.1 (lines 147–221) & Section 3 (line 228):
  `isAntimagic_join_fin_of_three_le`, `isAntimagic_join_fin`, `isAntimagic_join`,
  `IsJoinGraph.isAntimagic`, `IsJoinGraph.isAntimagic_of_isEmpty_iso_completeGraph_fin_two`.
* Section 2, Corollary 2.2 (lines 223–226) & Section 3 (line 231):
  `isAntimagic_completeGraph`, `isAntimagic_completeBipartiteGraph`,
  `isAntimagic_completeMultipartiteGraph`, `isAntimagic_joinWheelGraph`,
  `isAntimagic_joinWheelGraph_of_three_le_natCard`, `IsCograph.isAntimagic_of_connected`,
  `isAntimagic_of_not_connected_compl`, `isAntimagic_compl_of_not_connected`,
  `isAntimagic_of_join_family`.
-/

public section

universe u

namespace Papers.arxiv_2609_35245

open SimpleGraph

/-! ### 1. Private Gap, Ordering, and Cross-Edge Swap Helpers -/

section SwapHelpers

private lemma inl_ne_add_of_gap {n₁ n₂ gap : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    {f : G.EdgeLabeling ℕ}
    (hgap : ∀ {a b : Fin n₁}, a < b → G.inducedWeight f (.inl a) + gap ≤ G.inducedWeight f (.inl b))
    (d : ℕ) (hd_pos : 0 < d) (hd_lt : d < gap) (i h : Fin n₁) :
    G.inducedWeight f (.inl h) ≠ G.inducedWeight f (.inl i) + d := by
  rcases lt_trichotomy h i with hlt | rfl | hgt
  · have h1 := hgap hlt; omega
  · omega
  · have h1 := hgap hgt; omega

private lemma inl_add_ne_of_gap {n₁ n₂ gap : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    {f : G.EdgeLabeling ℕ}
    (hgap : ∀ {a b : Fin n₁}, a < b → G.inducedWeight f (.inl a) + gap ≤ G.inducedWeight f (.inl b))
    (d : ℕ) (hd_pos : 0 < d) (hd_lt : d < gap) (i h : Fin n₁) :
    G.inducedWeight f (.inl h) + d ≠ G.inducedWeight f (.inl i) :=
  fun heq ↦ inl_ne_add_of_gap hgap d hd_pos hd_lt h i heq.symm

private lemma strictMono_of_lt_add_le {m gap : ℕ} {g : Fin m → ℕ}
    (hgap : ∀ {a b : Fin m}, a < b → g a + gap ≤ g b) (hpos : 0 < gap) : StrictMono g := by
  intro a b hab; have h := hgap hab; omega

private lemma strictMono_congr_eq {m : ℕ} {g g' : Fin m → ℕ}
    (hg : StrictMono g) (heq : ∀ i : Fin m, g' i = g i) : StrictMono g' := by
  intro a b hab; rw [heq a, heq b]; exact hg hab

private lemma strictMono_of_adjacent_perturb {m : ℕ} {g g' : Fin m → ℕ}
    (hg : StrictMono g) {j₀ j₁ : Fin m} (hadj : j₁.val = j₀.val + 1)
    (hother : ∀ j : Fin m, j ≠ j₀ → j ≠ j₁ → g' j = g j)
    (hj₀ : g j₀ ≤ g' j₀) (hj₁ : g' j₁ ≤ g j₁) (hlt01 : g' j₀ < g' j₁) : StrictMono g' := by
  intro a b hab
  have hj01 : j₀ < j₁ := Fin.lt_def.mpr (by omega)
  by_cases ha0 : a = j₀
  · subst ha0
    by_cases hb1 : b = j₁
    · subst hb1; exact hlt01
    · have hj1b : j₁ < b := Fin.lt_def.mpr (by
        have hlt : a.val < b.val := hab
        have hne : b.val ≠ j₁.val := fun h ↦ hb1 (Fin.ext h); omega)
      have hgb := hother b hab.ne' hb1; have h1 := hg hj1b; omega
  · by_cases ha1 : a = j₁
    · subst ha1
      have hgb := hother b (hj01.trans hab).ne' hab.ne'; have h1 := hg hab; omega
    · have hga := hother a ha0 ha1
      by_cases hb0 : b = j₀
      · subst hb0; have h1 := hg hab; omega
      · by_cases hb1 : b = j₁
        · subst hb1
          have haj0 : a < j₀ := Fin.lt_def.mpr (by
            have hlt : a.val < b.val := hab
            have hne : a.val ≠ j₀.val := fun h ↦ ha0 (Fin.ext h); omega)
          have h1 := hg haj0; omega
        · rw [hga, hother b hb0 hb1]; exact hg hab

private lemma isAntimagic_join_of_strictMono_and_ne {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f : (H₁.join H₂).EdgeLabeling ℕ}
    (hbij : (H₁.join H₂).IsBijectiveEdgeLabeling f)
    (hmono₁ : StrictMono (fun i : Fin n₁ ↦ (H₁.join H₂).inducedWeight f (.inl i)))
    (hmono₂ : StrictMono (fun j : Fin n₂ ↦ (H₁.join H₂).inducedWeight f (.inr j)))
    (hne : ∀ (i : Fin n₁) (j : Fin n₂),
      (H₁.join H₂).inducedWeight f (.inl i) ≠ (H₁.join H₂).inducedWeight f (.inr j)) :
    (H₁.join H₂).IsAntimagic := by
  rw [isAntimagic_iff]
  refine ⟨f, isAntimagicLabeling_iff.mpr ⟨hbij, fun x y hxy ↦ ?_⟩⟩
  rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
  · exact congrArg Sum.inl (hmono₁.injective hxy)
  · exact absurd hxy (hne i₁ j₂)
  · exact absurd hxy.symm (hne i₂ j₁)
  · exact congrArg Sum.inr (hmono₂.injective hxy)

private def crossEdge {n₁ n₂ : ℕ} (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂))
    (i : Fin n₁) (j : Fin n₂) : (H₁.join H₂).edgeSet :=
  ⟨s(.inl i, .inr j), (H₁.join H₂).mem_edgeSet.mpr (join_adj_inl_inr i j)⟩

private lemma crossEdge_inj {n₁ n₂ : ℕ} {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {i₁ i₂ : Fin n₁} {j₁ j₂ : Fin n₂} :
    crossEdge H₁ H₂ i₁ j₁ = crossEdge H₁ H₂ i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  simp [crossEdge, Subtype.ext_iff]

private lemma twoStageLabeling_crossEdge {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    (f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ) (i : Fin n₁) (j : Fin n₂) :
    twoStageLabeling H₁ H₂ f₀ (crossEdge H₁ H₂ i j) =
      (H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j.val + 1 :=
  twoStageLabeling_apply_inl_inr i j

private lemma inducedWeight_twoStageLabeling_inl_lt_gap {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono₁ : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    {a b : Fin n₁} (hab : a < b) :
    (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl a) + n₂ ^ 2 ≤
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl b) := by
  have hle := inducedWeight_twoStageLabeling_inl_add_le hmono₁ hab.le
  have hmul : n₂ ^ 2 ≤ (b.val - a.val) * n₂ ^ 2 := by
    simpa using Nat.mul_le_mul_right (n₂ ^ 2)
      (show 1 ≤ b.val - a.val by have hlt : a.val < b.val := hab; omega)
  omega

private lemma inl_gap_nine_of_eq {n₁ n₂ : ℕ} (hn₂ : 3 ≤ n₂)
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono₁ : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    {f : (H₁.join H₂).EdgeLabeling ℕ}
    (hinl_eq : ∀ i : Fin n₁, (H₁.join H₂).inducedWeight f (.inl i) =
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl i))
    {a b : Fin n₁} (hab : a < b) :
    (H₁.join H₂).inducedWeight f (.inl a) + 9 ≤ (H₁.join H₂).inducedWeight f (.inl b) := by
  rw [hinl_eq a, hinl_eq b]
  have h1 := inducedWeight_twoStageLabeling_inl_lt_gap hmono₁ hab
  have h9 : 9 ≤ n₂ ^ 2 := by nlinarith
  omega

private lemma inducedWeight_twoStageLabeling_inr_lt_gap {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono₂ : Monotone (fun j : Fin n₂ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j)))
    {a b : Fin n₂} (hab : a < b) :
    (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr a) + n₁ ≤
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr b) := by
  have hle := inducedWeight_twoStageLabeling_inr_add_le hmono₂ hab.le
  have hmul : n₁ ≤ (b.val - a.val) * n₁ := by
    simpa using Nat.mul_le_mul_right n₁
      (show 1 ≤ b.val - a.val by have hlt : a.val < b.val := hab; omega)
  omega

private lemma single_swap_crossEdge_right_spec {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f f' : (H₁.join H₂).EdgeLabeling ℕ} (hf : (H₁.join H₂).IsBijectiveEdgeLabeling f)
    (i : Fin n₁) {j₁ j₂ : Fin n₂} (hj : j₁ ≠ j₂) {d : ℕ}
    (hd : f (crossEdge H₁ H₂ i j₁) + d = f (crossEdge H₁ H₂ i j₂))
    (hf'_eq : f' = f.swap (crossEdge H₁ H₂ i j₁) (crossEdge H₁ H₂ i j₂)) :
    (H₁.join H₂).IsBijectiveEdgeLabeling f' ∧
      (∀ k : Fin n₁, (H₁.join H₂).inducedWeight f' (.inl k) =
        (H₁.join H₂).inducedWeight f (.inl k)) ∧
      (∀ j : Fin n₂, j ≠ j₁ → j ≠ j₂ → (H₁.join H₂).inducedWeight f' (.inr j) =
        (H₁.join H₂).inducedWeight f (.inr j)) ∧
      (H₁.join H₂).inducedWeight f' (.inr j₁) = (H₁.join H₂).inducedWeight f (.inr j₁) + d ∧
      (H₁.join H₂).inducedWeight f' (.inr j₂) + d = (H₁.join H₂).inducedWeight f (.inr j₂) ∧
      f' (crossEdge H₁ H₂ i j₂) = f (crossEdge H₁ H₂ i j₁) ∧
      (∀ (k : Fin n₁) (j : Fin n₂), (k ≠ i ∨ (j ≠ j₁ ∧ j ≠ j₂)) →
        f' (crossEdge H₁ H₂ k j) = f (crossEdge H₁ H₂ k j)) := by
  subst hf'_eq
  have hl := inducedWeight_swap_incident_left_add f (join_adj_inl_inr i j₁)
    (join_adj_inl_inr i j₂) (by simp [hj])
  have hr := inducedWeight_swap_incident_right_add f (join_adj_inl_inr i j₁)
    (join_adj_inl_inr i j₂) (by simp [hj])
  change (H₁.join H₂).inducedWeight (f.swap (crossEdge H₁ H₂ i j₁) (crossEdge H₁ H₂ i j₂))
    (.inr j₁) + f (crossEdge H₁ H₂ i j₁) =
    (H₁.join H₂).inducedWeight f (.inr j₁) + f (crossEdge H₁ H₂ i j₂) at hl
  change (H₁.join H₂).inducedWeight (f.swap (crossEdge H₁ H₂ i j₁) (crossEdge H₁ H₂ i j₂))
    (.inr j₂) + f (crossEdge H₁ H₂ i j₂) =
    (H₁.join H₂).inducedWeight f (.inr j₂) + f (crossEdge H₁ H₂ i j₁) at hr
  refine ⟨hf.swap _ _, fun k ↦ inducedWeight_swap_incident_of_ne f (join_adj_inl_inr i j₁)
    (join_adj_inl_inr i j₂) (by simp) (by simp), fun j h1 h2 ↦ inducedWeight_swap_incident_of_ne f
    (join_adj_inl_inr i j₁) (join_adj_inl_inr i j₂) (by simp [h1]) (by simp [h2]),
    by omega, by omega, EdgeLabeling.swap_apply_right f _ _, fun k j hne ↦ ?_⟩
  refine EdgeLabeling.swap_apply_of_ne f ?_ ?_
  · rw [ne_eq, crossEdge_inj]
    rcases hne with hk | ⟨h1, _⟩
    · exact fun h ↦ hk h.1
    · exact fun h ↦ h1 h.2
  · rw [ne_eq, crossEdge_inj]
    rcases hne with hk | ⟨_, h2⟩
    · exact fun h ↦ hk h.1
    · exact fun h ↦ h2 h.2

private lemma double_swap_crossEdge_right_spec {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f f₂ : (H₁.join H₂).EdgeLabeling ℕ} (hf : (H₁.join H₂).IsBijectiveEdgeLabeling f)
    {i₁ i₂ : Fin n₁} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin n₂} (hj : j₁ ≠ j₂) {d₁ d₂ : ℕ}
    (hd₁ : f (crossEdge H₁ H₂ i₁ j₁) + d₁ = f (crossEdge H₁ H₂ i₁ j₂))
    (hd₂ : f (crossEdge H₁ H₂ i₂ j₁) + d₂ = f (crossEdge H₁ H₂ i₂ j₂))
    (hf₂_eq : f₂ = (f.swap (crossEdge H₁ H₂ i₁ j₁) (crossEdge H₁ H₂ i₁ j₂)).swap
      (crossEdge H₁ H₂ i₂ j₁) (crossEdge H₁ H₂ i₂ j₂)) :
    (H₁.join H₂).IsBijectiveEdgeLabeling f₂ ∧
      (∀ k : Fin n₁, (H₁.join H₂).inducedWeight f₂ (.inl k) =
        (H₁.join H₂).inducedWeight f (.inl k)) ∧
      (∀ j : Fin n₂, j ≠ j₁ → j ≠ j₂ → (H₁.join H₂).inducedWeight f₂ (.inr j) =
        (H₁.join H₂).inducedWeight f (.inr j)) ∧
      (H₁.join H₂).inducedWeight f₂ (.inr j₁) =
        (H₁.join H₂).inducedWeight f (.inr j₁) + d₁ + d₂ ∧
      (H₁.join H₂).inducedWeight f₂ (.inr j₂) + d₁ + d₂ =
        (H₁.join H₂).inducedWeight f (.inr j₂) ∧
      f₂ (crossEdge H₁ H₂ i₁ j₂) = f (crossEdge H₁ H₂ i₁ j₁) ∧
      f₂ (crossEdge H₁ H₂ i₂ j₂) = f (crossEdge H₁ H₂ i₂ j₁) ∧
      (∀ (k : Fin n₁) (j : Fin n₂), ((k ≠ i₁ ∧ k ≠ i₂) ∨ (j ≠ j₁ ∧ j ≠ j₂)) →
        f₂ (crossEdge H₁ H₂ k j) = f (crossEdge H₁ H₂ k j)) := by
  set f₁ := f.swap (crossEdge H₁ H₂ i₁ j₁) (crossEdge H₁ H₂ i₁ j₂) with hf₁_def
  obtain ⟨hf₁, hinl₁, hinr₁, hj₁_1, hj₂_1, he₁, hoth₁⟩ :=
    single_swap_crossEdge_right_spec hf i₁ hj hd₁ hf₁_def
  have hd₂' : f₁ (crossEdge H₁ H₂ i₂ j₁) + d₂ = f₁ (crossEdge H₁ H₂ i₂ j₂) := by
    have ha := hoth₁ i₂ j₁ (Or.inl hi.symm)
    have hb := hoth₁ i₂ j₂ (Or.inl hi.symm)
    omega
  obtain ⟨hf₂, hinl₂, hinr₂, hj₁_2, hj₂_2, he₂, hoth₂⟩ :=
    single_swap_crossEdge_right_spec hf₁ i₂ hj hd₂' hf₂_eq
  refine ⟨hf₂, fun k ↦ (hinl₂ k).trans (hinl₁ k),
    fun j h1 h2 ↦ (hinr₂ j h1 h2).trans (hinr₁ j h1 h2), by omega, by omega,
    (hoth₂ i₁ j₂ (Or.inl hi)).trans he₁, he₂.trans (hoth₁ i₂ j₁ (Or.inl hi.symm)), fun k j hne ↦ ?_⟩
  rcases hne with ⟨hk1, hk2⟩ | hj'
  · exact (hoth₂ k j (Or.inl hk2)).trans (hoth₁ k j (Or.inl hk1))
  · exact (hoth₂ k j (Or.inr hj')).trans (hoth₁ k j (Or.inr hj'))

private lemma single_swap_crossEdge_left_spec {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f f' : (H₁.join H₂).EdgeLabeling ℕ} (hf : (H₁.join H₂).IsBijectiveEdgeLabeling f)
    {i₁ i₂ : Fin n₁} (hi : i₁ ≠ i₂) (j : Fin n₂) {d : ℕ}
    (hd : f (crossEdge H₁ H₂ i₁ j) + d = f (crossEdge H₁ H₂ i₂ j))
    (hf'_eq : f' = f.swap (crossEdge H₁ H₂ i₁ j) (crossEdge H₁ H₂ i₂ j)) :
    (H₁.join H₂).IsBijectiveEdgeLabeling f' ∧
      (∀ r : Fin n₂, (H₁.join H₂).inducedWeight f' (.inr r) =
        (H₁.join H₂).inducedWeight f (.inr r)) ∧
      (∀ k : Fin n₁, k ≠ i₁ → k ≠ i₂ → (H₁.join H₂).inducedWeight f' (.inl k) =
        (H₁.join H₂).inducedWeight f (.inl k)) ∧
      (H₁.join H₂).inducedWeight f' (.inl i₁) = (H₁.join H₂).inducedWeight f (.inl i₁) + d ∧
      (H₁.join H₂).inducedWeight f' (.inl i₂) + d = (H₁.join H₂).inducedWeight f (.inl i₂) := by
  subst hf'_eq
  let e₁ : (H₁.join H₂).edgeSet :=
    ⟨s(.inr j, .inl i₁), (H₁.join H₂).mem_edgeSet.mpr (join_adj_inr_inl j i₁)⟩
  let e₂ : (H₁.join H₂).edgeSet :=
    ⟨s(.inr j, .inl i₂), (H₁.join H₂).mem_edgeSet.mpr (join_adj_inr_inl j i₂)⟩
  have he₁ : crossEdge H₁ H₂ i₁ j = e₁ := Subtype.ext Sym2.eq_swap
  have he₂ : crossEdge H₁ H₂ i₂ j = e₂ := Subtype.ext Sym2.eq_swap
  rw [he₁, he₂] at hd ⊢
  have hl := inducedWeight_swap_incident_left_add f (join_adj_inr_inl j i₁)
    (join_adj_inr_inl j i₂) (by simp [hi])
  have hr := inducedWeight_swap_incident_right_add f (join_adj_inr_inl j i₁)
    (join_adj_inr_inl j i₂) (by simp [hi])
  change (H₁.join H₂).inducedWeight (f.swap e₁ e₂) (.inl i₁) + f e₁ =
    (H₁.join H₂).inducedWeight f (.inl i₁) + f e₂ at hl
  change (H₁.join H₂).inducedWeight (f.swap e₁ e₂) (.inl i₂) + f e₂ =
    (H₁.join H₂).inducedWeight f (.inl i₂) + f e₁ at hr
  exact ⟨hf.swap _ _, fun r ↦ inducedWeight_swap_incident_of_ne f (join_adj_inr_inl j i₁)
    (join_adj_inr_inl j i₂) (by simp) (by simp), fun k h1 h2 ↦ inducedWeight_swap_incident_of_ne f
    (join_adj_inr_inl j i₁) (join_adj_inr_inl j i₂) (by simp [h1]) (by simp [h2]),
    by omega, by omega⟩

end SwapHelpers

/-! ### 2. Iterative Swap Construction for `3 ≤ n₁` and `3 ≤ n₂` -/

section LargeParts

private def finPrev {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨n - 2, by omega⟩
private def finLast {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨n - 1, by omega⟩

@[simp] private lemma val_finPrev {n : ℕ} (hn : 3 ≤ n) : (finPrev hn).val = n - 2 := rfl
@[simp] private lemma val_finLast {n : ℕ} (hn : 3 ≤ n) : (finLast hn).val = n - 1 := rfl

private lemma finPrev_lt_finLast {n : ℕ} (hn : 3 ≤ n) : finPrev hn < finLast hn :=
  Fin.lt_def.mpr (by simp; omega)

private def phaseOneInv {n₁ n₂ : ℕ} (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂))
    (f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ) (hn₂ : 3 ≤ n₂) (s t : ℕ)
    (f : (H₁.join H₂).EdgeLabeling ℕ) : Prop :=
  (s ≤ n₁ ∧ t ≤ n₂) ∧
    (H₁.join H₂).IsBijectiveEdgeLabeling f ∧
    (∀ i : Fin n₁, (H₁.join H₂).inducedWeight f (.inl i) =
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl i)) ∧
    StrictMono (fun j : Fin n₂ ↦ (H₁.join H₂).inducedWeight f (.inr j)) ∧
    (∀ (i : Fin n₁) (j : Fin n₂), (s ≤ i.val ∨ t ≤ j.val) →
      f (crossEdge H₁ H₂ i j) = twoStageLabeling H₁ H₂ f₀ (crossEdge H₁ H₂ i j)) ∧
    (∀ j : Fin n₂, t ≤ j.val →
      (H₁.join H₂).inducedWeight f (.inr j) =
        (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr j)) ∧
    (∀ (i : Fin n₁) (j : Fin n₂),
      (H₁.join H₂).inducedWeight f (.inl i) = (H₁.join H₂).inducedWeight f (.inr j) →
        s ≤ i.val ∧ t ≤ j.val) ∧
    (t ≤ n₂ - 1 →
      (H₁.join H₂).inducedWeight f (.inr (finPrev hn₂)) + 3 ≤
        (H₁.join H₂).inducedWeight f (.inr (finLast hn₂)) ∧
      ∀ k : Fin n₁,
        f (crossEdge H₁ H₂ k (finPrev hn₂)) + 1 = f (crossEdge H₁ H₂ k (finLast hn₂)) ∨
        f (crossEdge H₁ H₂ k (finPrev hn₂)) + 2 = f (crossEdge H₁ H₂ k (finLast hn₂)))

private lemma phaseOneInv_init {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ} (hf₀ : (H₁ ⊕g H₂).IsBijectiveEdgeLabeling f₀)
    (hmono₂ : Monotone (fun j : Fin n₂ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j))) :
    phaseOneInv H₁ H₂ f₀ hn₂ 0 0 (twoStageLabeling H₁ H₂ f₀) := by
  refine ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, isBijectiveEdgeLabeling_twoStageLabeling hf₀,
    fun _ ↦ rfl,
    strictMono_of_lt_add_le (fun hab ↦ inducedWeight_twoStageLabeling_inr_lt_gap hmono₂ hab)
      (by omega),
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩,
    fun _ ↦ ⟨?_, fun k ↦ Or.inl ?_⟩⟩
  · have hgap := inducedWeight_twoStageLabeling_inr_lt_gap hmono₂ (finPrev_lt_finLast hn₂); omega
  · rw [twoStageLabeling_crossEdge, twoStageLabeling_crossEdge, val_finPrev, val_finLast]; omega

private lemma not_lt_of_min_conflict {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f : (H₁.join H₂).EdgeLabeling ℕ}
    (hmono_inl : StrictMono (fun i : Fin n₁ ↦ (H₁.join H₂).inducedWeight f (.inl i)))
    (hmono_inr : StrictMono (fun j : Fin n₂ ↦ (H₁.join H₂).inducedWeight f (.inr j)))
    {i₀ i : Fin n₁} {j₀ j : Fin n₂}
    (hconf : (H₁.join H₂).inducedWeight f (.inl i₀) = (H₁.join H₂).inducedWeight f (.inr j₀))
    (hmin : ∀ r : Fin n₁, r < i₀ → ∀ c : Fin n₂,
      (H₁.join H₂).inducedWeight f (.inl r) ≠ (H₁.join H₂).inducedWeight f (.inr c))
    (hij_eq : (H₁.join H₂).inducedWeight f (.inl i) = (H₁.join H₂).inducedWeight f (.inr j))
    (hlt0 : j < j₀) : False := by
  rcases lt_or_ge i i₀ with hi_lt | hi_ge
  · exact hmin i hi_lt j hij_eq
  · have hle_v : (H₁.join H₂).inducedWeight f (.inl i₀) ≤
        (H₁.join H₂).inducedWeight f (.inl i) := hmono_inl.monotone hi_ge
    have hlt_w : (H₁.join H₂).inducedWeight f (.inr j) <
        (H₁.join H₂).inducedWeight f (.inr j₀) := hmono_inr hlt0
    omega

private lemma phaseOneInv_of_adj_swap {n₁ n₂ : ℕ} (hn₂ : 3 ≤ n₂)
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    {s t s' : ℕ} {f g : (H₁.join H₂).EdgeLabeling ℕ} (hinv : phaseOneInv H₁ H₂ f₀ hn₂ s t f)
    {j₀ j₁ : Fin n₂} (hj01 : j₁.val = j₀.val + 1) (hs_le : s ≤ s') (hs'_le : s' ≤ n₁)
    (ht_le : t ≤ j₀.val) (hg_bij : (H₁.join H₂).IsBijectiveEdgeLabeling g)
    (hinl : ∀ k : Fin n₁, (H₁.join H₂).inducedWeight g (.inl k) =
      (H₁.join H₂).inducedWeight f (.inl k))
    (hinr_oth : ∀ j : Fin n₂, j ≠ j₀ → j ≠ j₁ →
      (H₁.join H₂).inducedWeight g (.inr j) = (H₁.join H₂).inducedWeight f (.inr j))
    (hj₀_le : (H₁.join H₂).inducedWeight f (.inr j₀) ≤ (H₁.join H₂).inducedWeight g (.inr j₀))
    (hj₁_le : (H₁.join H₂).inducedWeight g (.inr j₁) ≤ (H₁.join H₂).inducedWeight f (.inr j₁))
    (hj01_lt : (H₁.join H₂).inducedWeight g (.inr j₀) < (H₁.join H₂).inducedWeight g (.inr j₁))
    (hcross_hi : ∀ (i : Fin n₁) (j : Fin n₂), (s' ≤ i.val ∨ j₀.val + 2 ≤ j.val) →
      g (crossEdge H₁ H₂ i j) = f (crossEdge H₁ H₂ i j))
    (hprev_strict : ∀ j : Fin n₂, j ≠ j₀ → j ≠ j₁ → ∀ k : Fin n₁,
      g (crossEdge H₁ H₂ k j) = f (crossEdge H₁ H₂ k j))
    (hj₁_cases : ∀ k : Fin n₁, g (crossEdge H₁ H₂ k j₁) = f (crossEdge H₁ H₂ k j₀) ∨
      g (crossEdge H₁ H₂ k j₁) = f (crossEdge H₁ H₂ k j₁))
    (hconf' : ∀ (i : Fin n₁) (j : Fin n₂),
      (H₁.join H₂).inducedWeight g (.inl i) = (H₁.join H₂).inducedWeight g (.inr j) →
        s' ≤ i.val ∧ j₀.val + 2 ≤ j.val) :
    phaseOneInv H₁ H₂ f₀ hn₂ s' (j₀.val + 2) g := by
  rcases hinv with ⟨_, _, hinl_eq, hmono_inr, hcross_eq, hinr_eq, _, htail⟩
  refine ⟨⟨hs'_le, by have := j₁.isLt; omega⟩, hg_bij, fun i ↦ (hinl i).trans (hinl_eq i),
    strictMono_of_adjacent_perturb hmono_inr hj01 hinr_oth hj₀_le hj₁_le hj01_lt,
    fun i j hij ↦ (hcross_hi i j hij).trans (hcross_eq i j (by
      rcases hij with hi | hj
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))),
    fun j hj ↦ (hinr_oth j (fun h ↦ by rw [h] at hj; omega)
      (fun h ↦ by rw [h] at hj; omega)).trans (hinr_eq j (by omega)),
    hconf', fun ht' ↦ ?_⟩
  obtain ⟨hprev_gap, hprev_edges⟩ := htail (by omega)
  have hlast_ne0 : finLast hn₂ ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hlast_ne1 : finLast hn₂ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hw_last := hinr_oth (finLast hn₂) hlast_ne0 hlast_ne1
  rcases lt_or_eq_of_le ht' with hlt_t | heq_t
  · have hp0 : finPrev hn₂ ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hp1 : finPrev hn₂ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hw_prev := hinr_oth (finPrev hn₂) hp0 hp1
    refine ⟨by omega, fun k ↦ ?_⟩
    have hk_p := hprev_strict (finPrev hn₂) hp0 hp1 k
    have hk_l := hprev_strict (finLast hn₂) hlast_ne0 hlast_ne1 k
    rcases hprev_edges k with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · have hj₁_prev : finPrev hn₂ = j₁ := Fin.ext (by simp; omega)
    have hw_prev : (H₁.join H₂).inducedWeight g (.inr (finPrev hn₂)) =
        (H₁.join H₂).inducedWeight g (.inr j₁) :=
      congrArg (fun x ↦ (H₁.join H₂).inducedWeight g (.inr x)) hj₁_prev
    have hw_prev_f : (H₁.join H₂).inducedWeight f (.inr (finPrev hn₂)) =
        (H₁.join H₂).inducedWeight f (.inr j₁) :=
      congrArg (fun x ↦ (H₁.join H₂).inducedWeight f (.inr x)) hj₁_prev
    refine ⟨by omega, fun k ↦ ?_⟩
    have hk_l := hprev_strict (finLast hn₂) hlast_ne0 hlast_ne1 k
    have hk_p_eq : (g : (H₁.join H₂).edgeSet → ℕ) (crossEdge H₁ H₂ k (finPrev hn₂)) =
        (g : (H₁.join H₂).edgeSet → ℕ) (crossEdge H₁ H₂ k j₁) :=
      congrArg (fun x ↦ (g : (H₁.join H₂).edgeSet → ℕ) (crossEdge H₁ H₂ k x)) hj₁_prev
    change g (crossEdge H₁ H₂ k (finPrev hn₂)) = g (crossEdge H₁ H₂ k j₁) at hk_p_eq
    rcases hj₁_cases k with hswap | hkeep
    · right
      have h1 := hcross_eq k j₀ (Or.inr ht_le)
      have h2 := hcross_eq k (finLast hn₂) (Or.inr (by simp; omega))
      rw [twoStageLabeling_crossEdge] at h1
      rw [twoStageLabeling_crossEdge, val_finLast] at h2
      omega
    · have hk_f_eq : (f : (H₁.join H₂).edgeSet → ℕ) (crossEdge H₁ H₂ k (finPrev hn₂)) =
          (f : (H₁.join H₂).edgeSet → ℕ) (crossEdge H₁ H₂ k j₁) :=
        congrArg (fun x ↦ (f : (H₁.join H₂).edgeSet → ℕ) (crossEdge H₁ H₂ k x)) hj₁_prev
      change f (crossEdge H₁ H₂ k (finPrev hn₂)) = f (crossEdge H₁ H₂ k j₁) at hk_f_eq
      rcases hprev_edges k with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

private lemma phaseOne_step_single {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono₁ : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    (hmono₂ : Monotone (fun j : Fin n₂ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j)))
    {s t : ℕ} {f : (H₁.join H₂).EdgeLabeling ℕ} (hinv : phaseOneInv H₁ H₂ f₀ hn₂ s t f)
    {i₀ : Fin n₁} {j₀ j₁ : Fin n₂} (hj01 : j₁.val = j₀.val + 1)
    (hconf : (H₁.join H₂).inducedWeight f (.inl i₀) = (H₁.join H₂).inducedWeight f (.inr j₀))
    (hmin : ∀ i : Fin n₁, i < i₀ → ∀ j : Fin n₂,
      (H₁.join H₂).inducedWeight f (.inl i) ≠ (H₁.join H₂).inducedWeight f (.inr j))
    (hno_k : ∀ k : Fin n₁, i₀ < k →
      (H₁.join H₂).inducedWeight f (.inl k) + 1 ≠ (H₁.join H₂).inducedWeight f (.inr j₁)) :
    phaseOneInv H₁ H₂ f₀ hn₂ (i₀.val + 1) (j₀.val + 2)
      (f.swap (crossEdge H₁ H₂ i₀ j₀) (crossEdge H₁ H₂ i₀ j₁)) := by
  set f' := f.swap (crossEdge H₁ H₂ i₀ j₀) (crossEdge H₁ H₂ i₀ j₁) with hf'_def
  obtain ⟨hs_le, ht_le⟩ := hinv.2.2.2.2.2.2.1 i₀ j₀ hconf
  have hj01_ne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; omega
  have hed : f (crossEdge H₁ H₂ i₀ j₀) + 1 = f (crossEdge H₁ H₂ i₀ j₁) := by
    rw [hinv.2.2.2.2.1 i₀ j₀ (Or.inr ht_le), hinv.2.2.2.2.1 i₀ j₁ (Or.inr (by omega)),
      twoStageLabeling_crossEdge, twoStageLabeling_crossEdge, hj01]; omega
  obtain ⟨hf'_bij, hinl', hinr_oth, hj₀_w, hj₁_w, he_j₁, hcross_oth⟩ :=
    single_swap_crossEdge_right_spec hinv.2.1 i₀ hj01_ne hed hf'_def
  have hgap_v : ∀ {a b : Fin n₁}, a < b →
      (H₁.join H₂).inducedWeight f (.inl a) + 9 ≤ (H₁.join H₂).inducedWeight f (.inl b) :=
    fun hab ↦ inl_gap_nine_of_eq hn₂ hmono₁ hinv.2.2.1 hab
  have hmono_inl : StrictMono (fun i : Fin n₁ ↦ (H₁.join H₂).inducedWeight f (.inl i)) :=
    strictMono_of_lt_add_le hgap_v (by omega)
  have hj01_gap : (H₁.join H₂).inducedWeight f (.inr j₀) + 3 ≤
      (H₁.join H₂).inducedWeight f (.inr j₁) := by
    rw [hinv.2.2.2.2.2.1 j₀ ht_le, hinv.2.2.2.2.2.1 j₁ (by omega)]
    have h1 := inducedWeight_twoStageLabeling_inr_lt_gap hmono₂
      (show j₀ < j₁ from Fin.lt_def.mpr (by omega)); omega
  refine phaseOneInv_of_adj_swap hn₂ hinv hj01 (by omega) i₀.isLt ht_le hf'_bij hinl' hinr_oth
    (by omega) (by omega) (by omega) (fun i j hij ↦ hcross_oth i j ?_)
    (fun j hj0 hj1 k ↦ hcross_oth k j (Or.inr ⟨hj0, hj1⟩))
    (fun k ↦ if hk : k = i₀ then Or.inl (hk ▸ he_j₁) else Or.inr (hcross_oth k j₁ (Or.inl hk)))
    fun i j hij_eq ↦ ?_
  · rcases hij with hi | hj
    · exact Or.inl (fun h ↦ by rw [h] at hi; omega)
    · exact Or.inr ⟨fun h ↦ by rw [h] at hj; omega, fun h ↦ by rw [h] at hj; omega⟩
  · rw [hinl' i] at hij_eq
    have hj_ne0 : j ≠ j₀ := fun h ↦ by
      rw [h] at hij_eq; exact inl_ne_add_of_gap hgap_v 1 (by omega) (by omega) i₀ i (by omega)
    have hj_ne1 : j ≠ j₁ := fun h ↦ by
      rw [h] at hij_eq
      rcases lt_or_ge i₀ i with hlt | hge
      · exact hno_k i hlt (by omega)
      · have hle_v : (H₁.join H₂).inducedWeight f (.inl i) ≤
            (H₁.join H₂).inducedWeight f (.inl i₀) := hmono_inl.monotone hge
        omega
    rw [hinr_oth j hj_ne0 hj_ne1] at hij_eq
    have hj0_lt : j₀ < j := by
      by_contra hnot
      exact not_lt_of_min_conflict hmono_inl hinv.2.2.2.1 hconf hmin hij_eq
        (lt_of_le_of_ne (not_lt.mp hnot) hj_ne0)
    have hj_ge2 : j₀.val + 2 ≤ j.val := by
      have hv : j₀.val < j.val := hj0_lt
      have hne1 : j.val ≠ j₁.val := fun h ↦ hj_ne1 (Fin.ext h); omega
    have hi0_lt : i₀ < i := by
      by_contra hnot
      have hle_v : (H₁.join H₂).inducedWeight f (.inl i) ≤
          (H₁.join H₂).inducedWeight f (.inl i₀) := hmono_inl.monotone (not_lt.mp hnot)
      have hlt_w : (H₁.join H₂).inducedWeight f (.inr j₀) <
          (H₁.join H₂).inducedWeight f (.inr j) := hinv.2.2.2.1 hj0_lt
      omega
    exact ⟨hi0_lt, hj_ge2⟩

private lemma phaseOne_step_double {n₁ n₂ : ℕ} (hn₂ : 3 ≤ n₂)
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono₁ : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    {s t : ℕ} {f : (H₁.join H₂).EdgeLabeling ℕ} (hinv : phaseOneInv H₁ H₂ f₀ hn₂ s t f)
    {i₀ k₀ : Fin n₁} (hik : i₀ < k₀) {j₀ j₁ : Fin n₂} (hj01 : j₁.val = j₀.val + 1)
    (hconf : (H₁.join H₂).inducedWeight f (.inl i₀) = (H₁.join H₂).inducedWeight f (.inr j₀))
    (hmin : ∀ i : Fin n₁, i < i₀ → ∀ j : Fin n₂,
      (H₁.join H₂).inducedWeight f (.inl i) ≠ (H₁.join H₂).inducedWeight f (.inr j))
    (hk₀_eq : (H₁.join H₂).inducedWeight f (.inl k₀) + 1 =
      (H₁.join H₂).inducedWeight f (.inr j₁)) :
    phaseOneInv H₁ H₂ f₀ hn₂ (k₀.val + 1) (j₀.val + 2)
      ((f.swap (crossEdge H₁ H₂ i₀ j₀) (crossEdge H₁ H₂ i₀ j₁)).swap
        (crossEdge H₁ H₂ k₀ j₀) (crossEdge H₁ H₂ k₀ j₁)) := by
  set f₂ := (f.swap (crossEdge H₁ H₂ i₀ j₀) (crossEdge H₁ H₂ i₀ j₁)).swap
    (crossEdge H₁ H₂ k₀ j₀) (crossEdge H₁ H₂ k₀ j₁) with hf₂_def
  obtain ⟨hs_le, ht_le⟩ := hinv.2.2.2.2.2.2.1 i₀ j₀ hconf
  have hj01_ne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; omega
  have hed₁ : f (crossEdge H₁ H₂ i₀ j₀) + 1 = f (crossEdge H₁ H₂ i₀ j₁) := by
    rw [hinv.2.2.2.2.1 i₀ j₀ (Or.inr ht_le), hinv.2.2.2.2.1 i₀ j₁ (Or.inr (by omega)),
      twoStageLabeling_crossEdge, twoStageLabeling_crossEdge, hj01]; omega
  have hed₂ : f (crossEdge H₁ H₂ k₀ j₀) + 1 = f (crossEdge H₁ H₂ k₀ j₁) := by
    rw [hinv.2.2.2.2.1 k₀ j₀ (Or.inr ht_le), hinv.2.2.2.2.1 k₀ j₁ (Or.inr (by omega)),
      twoStageLabeling_crossEdge, twoStageLabeling_crossEdge, hj01]; omega
  obtain ⟨hf₂_bij, hinl₂, hinr_oth, hj₀_w, hj₁_w, he₁, he₂, hcross_oth⟩ :=
    double_swap_crossEdge_right_spec hinv.2.1 hik.ne hj01_ne hed₁ hed₂ hf₂_def
  have hgap_v : ∀ {a b : Fin n₁}, a < b →
      (H₁.join H₂).inducedWeight f (.inl a) + 9 ≤ (H₁.join H₂).inducedWeight f (.inl b) :=
    fun hab ↦ inl_gap_nine_of_eq hn₂ hmono₁ hinv.2.2.1 hab
  have hmono_inl : StrictMono (fun i : Fin n₁ ↦ (H₁.join H₂).inducedWeight f (.inl i)) :=
    strictMono_of_lt_add_le hgap_v (by omega)
  have hj01_gap10 : (H₁.join H₂).inducedWeight f (.inr j₀) + 10 ≤
      (H₁.join H₂).inducedWeight f (.inr j₁) := by have := hgap_v hik; omega
  have hi0 : i₀.val < k₀.val := hik
  refine phaseOneInv_of_adj_swap hn₂ hinv hj01 (by omega) k₀.isLt ht_le hf₂_bij hinl₂ hinr_oth
    (by omega) (by omega) (by omega) (fun i j hij ↦ hcross_oth i j ?_)
    (fun j hj0 hj1 k ↦ hcross_oth k j (Or.inr ⟨hj0, hj1⟩))
    (fun k ↦ if hk1 : k = i₀ then Or.inl (hk1 ▸ he₁)
      else if hk2 : k = k₀ then Or.inl (hk2 ▸ he₂)
      else Or.inr (hcross_oth k j₁ (Or.inl ⟨hk1, hk2⟩)))
    fun i j hij_eq ↦ ?_
  · rcases hij with hi | hj
    · exact Or.inl ⟨fun h ↦ by rw [h] at hi; omega, fun h ↦ by rw [h] at hi; omega⟩
    · exact Or.inr ⟨fun h ↦ by rw [h] at hj; omega, fun h ↦ by rw [h] at hj; omega⟩
  · rw [hinl₂ i] at hij_eq
    have hj_ne0 : j ≠ j₀ := fun h ↦ by
      rw [h] at hij_eq; exact inl_ne_add_of_gap hgap_v 2 (by omega) (by omega) i₀ i (by omega)
    have hj_ne1 : j ≠ j₁ := fun h ↦ by
      rw [h] at hij_eq; exact inl_add_ne_of_gap hgap_v 1 (by omega) (by omega) k₀ i (by omega)
    rw [hinr_oth j hj_ne0 hj_ne1] at hij_eq
    have hj1_lt : j₁ < j := by
      by_contra hnot
      refine not_lt_of_min_conflict hmono_inl hinv.2.2.2.1 hconf hmin hij_eq (Fin.lt_def.mpr ?_)
      have hv : j.val ≤ j₁.val := not_lt.mp hnot
      have hne0 : j.val ≠ j₀.val := fun h ↦ hj_ne0 (Fin.ext h)
      have hne1 : j.val ≠ j₁.val := fun h ↦ hj_ne1 (Fin.ext h); omega
    have hk0_lt : k₀ < i := by
      by_contra hnot
      have hle_v : (H₁.join H₂).inducedWeight f (.inl i) ≤
          (H₁.join H₂).inducedWeight f (.inl k₀) := hmono_inl.monotone (not_lt.mp hnot)
      have hlt_w : (H₁.join H₂).inducedWeight f (.inr j₁) <
          (H₁.join H₂).inducedWeight f (.inr j) := hinv.2.2.2.1 hj1_lt
      omega
    exact ⟨hk0_lt, by have hv : j₁.val < j.val := hj1_lt; omega⟩

private lemma phaseTwo_lt_last {n₁ n₂ : ℕ} (hn₂ : 3 ≤ n₂)
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono₁ : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    {s t : ℕ} {f : (H₁.join H₂).EdgeLabeling ℕ} (hinv : phaseOneInv H₁ H₂ f₀ hn₂ s t f)
    {i₀ i₁ : Fin n₁} (hi01 : i₁.val = i₀.val + 1)
    (hconf : (H₁.join H₂).inducedWeight f (.inl i₀) =
      (H₁.join H₂).inducedWeight f (.inr (finLast hn₂)))
    (huniq : ∀ (i : Fin n₁) (j : Fin n₂),
      (H₁.join H₂).inducedWeight f (.inl i) = (H₁.join H₂).inducedWeight f (.inr j) →
        i = i₀ ∧ j = finLast hn₂) :
    (H₁.join H₂).IsAntimagic := by
  rcases hinv with ⟨_, hf_bij, hinl_eq, hmono_inr, hcross_eq, _, hconf_st, _⟩
  have hi01_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; omega
  obtain ⟨hs_le, _⟩ := hconf_st i₀ (finLast hn₂) hconf
  have hed : f (crossEdge H₁ H₂ i₀ (finLast hn₂)) + n₂ =
      f (crossEdge H₁ H₂ i₁ (finLast hn₂)) := by
    rw [hcross_eq i₀ (finLast hn₂) (Or.inl hs_le),
      hcross_eq i₁ (finLast hn₂) (Or.inl (by omega)),
      twoStageLabeling_crossEdge, twoStageLabeling_crossEdge, hi01]; ring
  set f' := f.swap (crossEdge H₁ H₂ i₀ (finLast hn₂)) (crossEdge H₁ H₂ i₁ (finLast hn₂))
    with hf'_def
  obtain ⟨hf'_bij, hinr', hinl_oth, hi₀_w, hi₁_w⟩ :=
    single_swap_crossEdge_left_spec hf_bij hi01_ne (finLast hn₂) hed hf'_def
  have hmono_inl_f : StrictMono (fun i : Fin n₁ ↦ (H₁.join H₂).inducedWeight f (.inl i)) :=
    strictMono_of_lt_add_le (fun hab ↦ inl_gap_nine_of_eq hn₂ hmono₁ hinl_eq hab) (by omega)
  have hi01_gap : (H₁.join H₂).inducedWeight f (.inl i₀) + n₂ ^ 2 ≤
      (H₁.join H₂).inducedWeight f (.inl i₁) := by
    rw [hinl_eq i₀, hinl_eq i₁]
    exact inducedWeight_twoStageLabeling_inl_lt_gap hmono₁ (Fin.lt_def.mpr (by omega))
  have hsq_gt : 2 * n₂ < n₂ ^ 2 := by nlinarith
  have hmono_inl' := strictMono_of_adjacent_perturb hmono_inl_f hi01 hinl_oth
    (by omega) (by omega) (by omega)
  refine isAntimagic_join_of_strictMono_and_ne hf'_bij hmono_inl'
    (strictMono_congr_eq hmono_inr hinr') fun i j heq ↦ ?_
  rw [hinr' j] at heq
  rcases lt_or_ge i i₀ with hlt | hge
  · have hi0 : i ≠ i₀ := hlt.ne
    have hi1 : i ≠ i₁ := fun h ↦ by
      have hv1 := congrArg Fin.val h; have hv2 : i.val < i₀.val := hlt; omega
    rw [hinl_oth i hi0 hi1] at heq; exact hi0 (huniq i j heq).1
  · have hle_vi : (H₁.join H₂).inducedWeight f' (.inl i₀) ≤
        (H₁.join H₂).inducedWeight f' (.inl i) := hmono_inl'.monotone hge
    have hj_le : (H₁.join H₂).inducedWeight f (.inr j) ≤
        (H₁.join H₂).inducedWeight f (.inr (finLast hn₂)) :=
      hmono_inr.monotone (Fin.le_def.mpr (by simp; omega))
    omega

private lemma phaseTwo_eq_last {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono₁ : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    {s t : ℕ} {f : (H₁.join H₂).EdgeLabeling ℕ} (hinv : phaseOneInv H₁ H₂ f₀ hn₂ s t f)
    {top : Fin n₁} (htop : top.val = n₁ - 1)
    (hconf : (H₁.join H₂).inducedWeight f (.inl top) =
      (H₁.join H₂).inducedWeight f (.inr (finLast hn₂)))
    (huniq : ∀ (i : Fin n₁) (j : Fin n₂),
      (H₁.join H₂).inducedWeight f (.inl i) = (H₁.join H₂).inducedWeight f (.inr j) →
        i = top ∧ j = finLast hn₂) :
    (H₁.join H₂).IsAntimagic := by
  classical
  rcases hinv with ⟨_, hf_bij, hinl_eq, hmono_inr, hcross_eq, _, hconf_st, htail⟩
  have hpl_ne : finPrev hn₂ ≠ finLast hn₂ := (finPrev_lt_finLast hn₂).ne
  obtain ⟨hs_le, ht_le⟩ := hconf_st top (finLast hn₂) hconf
  obtain ⟨hprev_gap, hprev_edges⟩ := htail ht_le
  have hed_top : f (crossEdge H₁ H₂ top (finPrev hn₂)) + 1 =
      f (crossEdge H₁ H₂ top (finLast hn₂)) := by
    rw [hcross_eq top (finPrev hn₂) (Or.inl hs_le), hcross_eq top (finLast hn₂) (Or.inl hs_le),
      twoStageLabeling_crossEdge, twoStageLabeling_crossEdge, val_finPrev, val_finLast]; omega
  have hgap_v : ∀ {a b : Fin n₁}, a < b →
      (H₁.join H₂).inducedWeight f (.inl a) + 9 ≤ (H₁.join H₂).inducedWeight f (.inl b) :=
    fun hab ↦ inl_gap_nine_of_eq hn₂ hmono₁ hinl_eq hab
  have hmono_inl_f : StrictMono (fun i : Fin n₁ ↦ (H₁.join H₂).inducedWeight f (.inl i)) :=
    strictMono_of_lt_add_le hgap_v (by omega)
  have hfinish : ∀ (g : (H₁.join H₂).EdgeLabeling ℕ),
      (H₁.join H₂).IsBijectiveEdgeLabeling g →
      (∀ i : Fin n₁, (H₁.join H₂).inducedWeight g (.inl i) =
        (H₁.join H₂).inducedWeight f (.inl i)) →
      (∀ j : Fin n₂, j ≠ finPrev hn₂ → j ≠ finLast hn₂ →
        (H₁.join H₂).inducedWeight g (.inr j) = (H₁.join H₂).inducedWeight f (.inr j)) →
      (H₁.join H₂).inducedWeight f (.inr (finPrev hn₂)) ≤
        (H₁.join H₂).inducedWeight g (.inr (finPrev hn₂)) →
      (H₁.join H₂).inducedWeight g (.inr (finLast hn₂)) ≤
        (H₁.join H₂).inducedWeight f (.inr (finLast hn₂)) →
      (H₁.join H₂).inducedWeight g (.inr (finPrev hn₂)) <
        (H₁.join H₂).inducedWeight g (.inr (finLast hn₂)) →
      (∀ i : Fin n₁, (H₁.join H₂).inducedWeight f (.inl i) ≠
        (H₁.join H₂).inducedWeight g (.inr (finPrev hn₂))) →
      (∀ i : Fin n₁, (H₁.join H₂).inducedWeight f (.inl i) ≠
        (H₁.join H₂).inducedWeight g (.inr (finLast hn₂))) →
      (H₁.join H₂).IsAntimagic := by
    intro g hg hinl hinr_oth hp_le hl_le hpl_lt hnep hnel
    refine isAntimagic_join_of_strictMono_and_ne hg (strictMono_congr_eq hmono_inl_f hinl)
      (strictMono_of_adjacent_perturb hmono_inr (by simp; omega) hinr_oth hp_le hl_le hpl_lt)
      fun i j heq ↦ ?_
    rw [hinl i] at heq
    by_cases hjp : j = finPrev hn₂
    · exact hnep i (hjp ▸ heq)
    · by_cases hjl : j = finLast hn₂
      · exact hnel i (hjl ▸ heq)
      · rw [hinr_oth j hjp hjl] at heq; exact hjl (huniq i j heq).2
  by_cases hk_ex : ∃ k₀ : Fin n₁,
      (H₁.join H₂).inducedWeight f (.inr (finPrev hn₂)) + 1 =
        (H₁.join H₂).inducedWeight f (.inl k₀)
  · obtain ⟨k₀, hk₀⟩ := hk_ex
    have hk₀_lt : k₀ < top := Fin.lt_def.mpr (by
      have hne : k₀ ≠ top := fun h ↦ by rw [h] at hk₀; omega
      have hne_v : k₀.val ≠ top.val := fun h ↦ hne (Fin.ext h); omega)
    have hgap10 : (H₁.join H₂).inducedWeight f (.inr (finPrev hn₂)) + 10 ≤
        (H₁.join H₂).inducedWeight f (.inr (finLast hn₂)) := by have := hgap_v hk₀_lt; omega
    obtain ⟨η, hη_bound, hed_k₀⟩ : ∃ η : ℕ, (1 ≤ η ∧ η ≤ 2) ∧
        f (crossEdge H₁ H₂ k₀ (finPrev hn₂)) + η = f (crossEdge H₁ H₂ k₀ (finLast hn₂)) := by
      rcases hprev_edges k₀ with h1 | h2
      · exact ⟨1, ⟨le_rfl, by omega⟩, h1⟩
      · exact ⟨2, ⟨by omega, le_rfl⟩, h2⟩
    set f₂ := (f.swap (crossEdge H₁ H₂ top (finPrev hn₂))
      (crossEdge H₁ H₂ top (finLast hn₂))).swap
      (crossEdge H₁ H₂ k₀ (finPrev hn₂)) (crossEdge H₁ H₂ k₀ (finLast hn₂)) with hf₂_def
    obtain ⟨hf₂_bij, hinl₂, hinr_oth, hp_w, hl_w, _, _, _⟩ :=
      double_swap_crossEdge_right_spec hf_bij hk₀_lt.ne' hpl_ne hed_top hed_k₀ hf₂_def
    exact hfinish f₂ hf₂_bij hinl₂ hinr_oth (by omega) (by omega) (by omega)
      (fun i heq ↦ inl_ne_add_of_gap hgap_v η (by omega) (by omega) k₀ i (by omega))
      (fun i heq ↦ inl_add_ne_of_gap hgap_v (1 + η) (by omega) (by omega) top i (by omega))
  · push Not at hk_ex
    set f' := f.swap (crossEdge H₁ H₂ top (finPrev hn₂)) (crossEdge H₁ H₂ top (finLast hn₂))
      with hf'_def
    obtain ⟨hf'_bij, hinl', hinr_oth, hp_w, hl_w, _, _⟩ :=
      single_swap_crossEdge_right_spec hf_bij top hpl_ne hed_top hf'_def
    exact hfinish f' hf'_bij hinl' hinr_oth (by omega) (by omega) (by omega)
      (fun i heq ↦ hk_ex i (by omega))
      (fun i heq ↦ inl_add_ne_of_gap hgap_v 1 (by omega) (by omega) top i (by omega))

private lemma isAntimagic_of_phaseOneInv {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)} {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono₁ : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    (hmono₂ : Monotone (fun j : Fin n₂ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j))) :
    ∀ {s t : ℕ} {f : (H₁.join H₂).EdgeLabeling ℕ},
      phaseOneInv H₁ H₂ f₀ hn₂ s t f → (H₁.join H₂).IsAntimagic := by
  intro s
  induction hd : n₁ - s using Nat.strongRecOn generalizing s with
  | ind d ih =>
    intro t f hinv
    classical
    have hmono_inl : StrictMono (fun i : Fin n₁ ↦ (H₁.join H₂).inducedWeight f (.inl i)) :=
      strictMono_of_lt_add_le (fun hab ↦ inl_gap_nine_of_eq hn₂ hmono₁ hinv.2.2.1 hab) (by omega)
    by_cases hex : ∃ (i : Fin n₁) (j : Fin n₂),
        (H₁.join H₂).inducedWeight f (.inl i) = (H₁.join H₂).inducedWeight f (.inr j)
    · obtain ⟨i_wit, j_wit, hij_wit⟩ := hex
      let S : Finset (Fin n₁) := Finset.univ.filter fun i : Fin n₁ ↦
        ∃ j : Fin n₂, (H₁.join H₂).inducedWeight f (.inl i) = (H₁.join H₂).inducedWeight f (.inr j)
      have hSne : S.Nonempty := ⟨i_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j_wit, hij_wit⟩⟩
      let i₀ : Fin n₁ := S.min' hSne
      obtain ⟨j₀, hconf⟩ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      change (H₁.join H₂).inducedWeight f (.inl i₀) =
        (H₁.join H₂).inducedWeight f (.inr j₀) at hconf
      have hmin : ∀ i : Fin n₁, i < i₀ → ∀ j : Fin n₂,
          (H₁.join H₂).inducedWeight f (.inl i) ≠ (H₁.join H₂).inducedWeight f (.inr j) := by
        intro i hlt j heq
        exact not_lt_of_ge (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, heq⟩)) hlt
      obtain ⟨hs_le, _⟩ := hinv.2.2.2.2.2.2.1 i₀ j₀ hconf
      by_cases hj₀ : j₀.val + 1 < n₂
      · let j₁ : Fin n₂ := ⟨j₀.val + 1, hj₀⟩
        by_cases hk_ex : ∃ k₀ : Fin n₁, i₀ < k₀ ∧
            (H₁.join H₂).inducedWeight f (.inl k₀) + 1 =
              (H₁.join H₂).inducedWeight f (.inr j₁)
        · obtain ⟨k₀, hik, hk₀_eq⟩ := hk_ex
          have hlt_d : n₁ - (k₀.val + 1) < d := by
            have hv : i₀.val < k₀.val := hik; have hk_lt := k₀.isLt; omega
          exact ih _ hlt_d rfl (phaseOne_step_double hn₂ hmono₁ hinv hik rfl hconf hmin hk₀_eq)
        · push Not at hk_ex
          have hlt_d : n₁ - (i₀.val + 1) < d := by have hi_lt := i₀.isLt; omega
          exact ih _ hlt_d rfl
            (phaseOne_step_single hn₁ hn₂ hmono₁ hmono₂ hinv rfl hconf hmin hk_ex)
      · have hj₀_last : j₀ = finLast hn₂ := Fin.ext (by simp; omega)
        subst hj₀_last
        have huniq : ∀ (i : Fin n₁) (j : Fin n₂),
            (H₁.join H₂).inducedWeight f (.inl i) = (H₁.join H₂).inducedWeight f (.inr j) →
              i = i₀ ∧ j = finLast hn₂ := by
          intro i j heq
          rcases lt_trichotomy i i₀ with hlt | rfl | hgt
          · exact absurd heq (hmin i hlt j)
          · exact ⟨rfl, hinv.2.2.2.1.injective (heq.symm.trans hconf)⟩
          · exfalso
            have hlt_v : (H₁.join H₂).inducedWeight f (.inl i₀) <
                (H₁.join H₂).inducedWeight f (.inl i) := hmono_inl hgt
            have hle_w : (H₁.join H₂).inducedWeight f (.inr j) ≤
                (H₁.join H₂).inducedWeight f (.inr (finLast hn₂)) :=
              hinv.2.2.2.1.monotone (Fin.le_def.mpr (by simp; omega))
            omega
        by_cases hi₀ : i₀.val + 1 < n₁
        · exact phaseTwo_lt_last hn₂ hmono₁ hinv (i₁ := ⟨i₀.val + 1, hi₀⟩) rfl hconf huniq
        · exact phaseTwo_eq_last hn₁ hn₂ hmono₁ hinv (by have := i₀.isLt; omega) hconf huniq
    · push Not at hex
      exact isAntimagic_join_of_strictMono_and_ne hinv.2.1 hmono_inl hinv.2.2.2.1 hex

/-- Every complete join `H₁.join H₂` of two graphs on `Fin n₁` and `Fin n₂` with `3 ≤ n₁` and
`3 ≤ n₂` is antimagic. -/
theorem isAntimagic_join_fin_of_three_le {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)) :
    (H₁.join H₂).IsAntimagic := by
  obtain ⟨K₁, K₂, f₀, hf₀, hmono₁, hmono₂, ⟨φ⟩⟩ := exists_sorted_fin_join_iso H₁ H₂
  have hm₁ : 3 ≤ Nat.card (Fin n₁) := by rw [Nat.card_fin]; exact hn₁
  have hm₂ : 3 ≤ Nat.card (Fin n₂) := by rw [Nat.card_fin]; exact hn₂
  exact φ.isAntimagic_iff.mp
    (isAntimagic_of_phaseOneInv hm₁ hm₂ hmono₁ hmono₂ (phaseOneInv_init hm₁ hm₂ hf₀ hmono₂))

end LargeParts

/-! ### 3. Small-Part Cases and General Binary Join Antimagicness -/

section SmallPartsAndGeneralJoin

private lemma fin_two_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma strictMono_fin_two {g : Fin 2 → ℕ} (hlt : g 0 < g 1) : StrictMono g := by
  intro a b hab
  rcases fin_two_eq_zero_or_one a with rfl | rfl <;> rcases fin_two_eq_zero_or_one b with rfl | rfl
  · exact absurd hab (by decide)
  · exact hlt
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)

private lemma eq_bot_of_not_adj_fin_two {H : SimpleGraph (Fin 2)} (h : ¬ H.Adj 0 1) : H = ⊥ := by
  ext i j
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;> rcases fin_two_eq_zero_or_one j with rfl | rfl
  · simp
  · simpa using h
  · simpa using fun h10 : H.Adj 1 0 ↦ h h10.symm
  · simp

private lemma isAntimagic_join_fin_one_left {n₂ : ℕ} (hn₂ : 2 ≤ n₂)
    (H₁ : SimpleGraph (Fin 1)) (H₂ : SimpleGraph (Fin n₂)) :
    (H₁.join H₂).IsAntimagic := by
  have hcard : 3 ≤ Nat.card (Fin 1 ⊕ Fin n₂) := by
    rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega
  refine isAntimagic_of_exists_forall_adj hcard ⟨.inl 0, fun v hv ↦ ?_⟩
  rcases v with i | j
  · exact False.elim (hv (congrArg Sum.inl (Subsingleton.elim i 0)))
  · exact join_adj_inl_inr 0 j

private lemma isAntimagic_join_fin_two_two
    (H₁ : SimpleGraph (Fin 2)) (H₂ : SimpleGraph (Fin 2)) :
    (H₁.join H₂).IsAntimagic := by
  classical
  have hcard : 3 ≤ Nat.card (Fin 2 ⊕ Fin 2) := by rw [Nat.card_sum, Nat.card_fin]; omega
  by_cases h1 : H₁.Adj 0 1
  · refine isAntimagic_of_exists_forall_adj hcard ⟨.inl 0, fun v hv ↦ ?_⟩
    rcases v with i | j
    · rcases fin_two_eq_zero_or_one i with rfl | rfl
      · exact absurd rfl hv
      · exact join_adj_inl.mpr h1
    · exact join_adj_inl_inr 0 j
  · by_cases h2 : H₂.Adj 0 1
    · refine isAntimagic_of_exists_forall_adj hcard ⟨.inr 0, fun v hv ↦ ?_⟩
      rcases v with i | j
      · exact join_adj_inr_inl 0 i
      · rcases fin_two_eq_zero_or_one j with rfl | rfl
        · exact absurd rfl hv
        · exact join_adj_inr.mpr h2
    · rw [eq_bot_of_not_adj_fin_two h1, eq_bot_of_not_adj_fin_two h2]
      let toF : Fin 4 → Fin 2 ⊕ Fin 2 := ![.inl 0, .inr 0, .inl 1, .inr 1]
      let invF : Fin 2 ⊕ Fin 2 → Fin 4 := fun y ↦ match y with
        | .inl i => if i = 0 then 0 else 2
        | .inr j => if j = 0 then 1 else 3
      let eqv : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
        { toFun := toF, invFun := invF
          left_inv := fun x ↦ by fin_cases x <;> rfl
          right_inv := fun y ↦ by
            rcases y with i | j
            · rcases fin_two_eq_zero_or_one i with rfl | rfl <;> rfl
            · rcases fin_two_eq_zero_or_one j with rfl | rfl <;> rfl }
      have hrel : ∀ a b : Fin 4,
          ((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))).Adj (toF a) (toF b) ↔
            (cycleGraph 4).Adj a b := by decide
      let φ : cycleGraph 4 ≃g (⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2)) :=
        ⟨eqv, fun {a b} ↦ hrel a b⟩
      exact φ.isAntimagic_iff.mp isAntimagic_cycleGraph_four

private lemma isAntimagic_fin_two_of_weights {n₁ : ℕ}
    {K₁ : SimpleGraph (Fin n₁)} {K₂ : SimpleGraph (Fin 2)}
    {f g : (K₁.join K₂).EdgeLabeling ℕ}
    (hg_bij : (K₁.join K₂).IsBijectiveEdgeLabeling g)
    (hmono_inl : StrictMono (fun i : Fin n₁ ↦ (K₁.join K₂).inducedWeight f (.inl i)))
    (hinl : ∀ i : Fin n₁, (K₁.join K₂).inducedWeight g (.inl i) =
      (K₁.join K₂).inducedWeight f (.inl i))
    (hw_lt : (K₁.join K₂).inducedWeight g (.inr 0) < (K₁.join K₂).inducedWeight g (.inr 1))
    (hne0 : ∀ i : Fin n₁, (K₁.join K₂).inducedWeight f (.inl i) ≠
      (K₁.join K₂).inducedWeight g (.inr 0))
    (hne1 : ∀ i : Fin n₁, (K₁.join K₂).inducedWeight f (.inl i) ≠
      (K₁.join K₂).inducedWeight g (.inr 1)) :
    (K₁.join K₂).IsAntimagic := by
  refine isAntimagic_join_of_strictMono_and_ne hg_bij (strictMono_congr_eq hmono_inl hinl)
    (strictMono_fin_two hw_lt) fun i j heq ↦ ?_
  rw [hinl i] at heq
  rcases fin_two_eq_zero_or_one j with rfl | rfl
  · exact hne0 i heq
  · exact hne1 i heq

private lemma isAntimagic_join_sorted_three_le_two {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : n₂ = 2)
    {K₁ : SimpleGraph (Fin n₁)} {K₂ : SimpleGraph (Fin n₂)}
    {f₀ : (K₁ ⊕g K₂).EdgeLabeling ℕ} (hf₀ : (K₁ ⊕g K₂).IsBijectiveEdgeLabeling f₀)
    (hmono₁ : Monotone (fun i : Fin n₁ ↦ (K₁ ⊕g K₂).inducedWeight f₀ (.inl i)))
    (hmono₂ : Monotone (fun j : Fin n₂ ↦ (K₁ ⊕g K₂).inducedWeight f₀ (.inr j))) :
    (K₁.join K₂).IsAntimagic := by
  subst hn₂; classical
  set f := twoStageLabeling K₁ K₂ f₀ with hf_def
  have hf_bij : (K₁.join K₂).IsBijectiveEdgeLabeling f :=
    isBijectiveEdgeLabeling_twoStageLabeling hf₀
  have hgap_v : ∀ {a b : Fin n₁}, a < b →
      (K₁.join K₂).inducedWeight f (.inl a) + 4 ≤ (K₁.join K₂).inducedWeight f (.inl b) :=
    fun hab ↦ by simpa [hf_def] using inducedWeight_twoStageLabeling_inl_lt_gap hmono₁ hab
  have hmono_inl : StrictMono (fun i : Fin n₁ ↦ (K₁.join K₂).inducedWeight f (.inl i)) :=
    strictMono_of_lt_add_le hgap_v (by omega)
  have hw01_ne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have hw_gap : (K₁.join K₂).inducedWeight f (.inr 0) + 3 ≤
      (K₁.join K₂).inducedWeight f (.inr 1) := by
    have h1 := inducedWeight_twoStageLabeling_inr_lt_gap hmono₂ (show (0 : Fin 2) < 1 by decide)
    rw [← hf_def] at h1; omega
  have hed : ∀ i : Fin n₁, f (crossEdge K₁ K₂ i 0) + 1 = f (crossEdge K₁ K₂ i 1) := fun i ↦ by
    rw [hf_def, twoStageLabeling_crossEdge, twoStageLabeling_crossEdge]; omega
  by_cases h0_conf : ∃ i₀ : Fin n₁,
      (K₁.join K₂).inducedWeight f (.inr 0) = (K₁.join K₂).inducedWeight f (.inl i₀)
  · obtain ⟨i₀, hi₀⟩ := h0_conf
    by_cases hr_ex : ∃ r : Fin n₁,
        (K₁.join K₂).inducedWeight f (.inl r) + 1 = (K₁.join K₂).inducedWeight f (.inr 1)
    · obtain ⟨r, hr⟩ := hr_ex
      have hir : i₀ < r := by
        by_contra hnot
        have hle : (K₁.join K₂).inducedWeight f (.inl r) ≤
            (K₁.join K₂).inducedWeight f (.inl i₀) := hmono_inl.monotone (not_lt.mp hnot)
        omega
      have hw_gap5 : (K₁.join K₂).inducedWeight f (.inr 0) + 5 ≤
          (K₁.join K₂).inducedWeight f (.inr 1) := by have := hgap_v hir; omega
      set f₂ := (f.swap (crossEdge K₁ K₂ i₀ 0) (crossEdge K₁ K₂ i₀ 1)).swap
        (crossEdge K₁ K₂ r 0) (crossEdge K₁ K₂ r 1) with hf₂_def
      obtain ⟨hf₂_bij, hinl₂, _, hw₀_w, hw₁_w, _, _, _⟩ :=
        double_swap_crossEdge_right_spec hf_bij hir.ne hw01_ne (hed i₀) (hed r) hf₂_def
      exact isAntimagic_fin_two_of_weights hf₂_bij hmono_inl hinl₂ (by omega)
        (fun i heq ↦ inl_ne_add_of_gap hgap_v 2 (by omega) (by omega) i₀ i (by omega))
        (fun i heq ↦ inl_add_ne_of_gap hgap_v 1 (by omega) (by omega) r i (by omega))
    · push Not at hr_ex
      set f₁ := f.swap (crossEdge K₁ K₂ i₀ 0) (crossEdge K₁ K₂ i₀ 1) with hf₁_def
      obtain ⟨hf₁_bij, hinl₁, _, hw₀_w, hw₁_w, _, _⟩ :=
        single_swap_crossEdge_right_spec hf_bij i₀ hw01_ne (hed i₀) hf₁_def
      exact isAntimagic_fin_two_of_weights hf₁_bij hmono_inl hinl₁ (by omega)
        (fun i heq ↦ inl_ne_add_of_gap hgap_v 1 (by omega) (by omega) i₀ i (by omega))
        (fun i heq ↦ hr_ex i (by omega))
  · push Not at h0_conf
    by_cases h1_conf : ∃ i₀ : Fin n₁,
        (K₁.join K₂).inducedWeight f (.inr 1) = (K₁.join K₂).inducedWeight f (.inl i₀)
    · obtain ⟨i₀, hi₀⟩ := h1_conf
      by_cases hr_ex : ∃ r : Fin n₁,
          (K₁.join K₂).inducedWeight f (.inr 0) + 1 = (K₁.join K₂).inducedWeight f (.inl r)
      · obtain ⟨r, hr⟩ := hr_ex
        have hri : r < i₀ := by
          by_contra hnot
          have hle : (K₁.join K₂).inducedWeight f (.inl i₀) ≤
              (K₁.join K₂).inducedWeight f (.inl r) := hmono_inl.monotone (not_lt.mp hnot)
          omega
        have hw_gap5 : (K₁.join K₂).inducedWeight f (.inr 0) + 5 ≤
            (K₁.join K₂).inducedWeight f (.inr 1) := by have := hgap_v hri; omega
        set f₂ := (f.swap (crossEdge K₁ K₂ i₀ 0) (crossEdge K₁ K₂ i₀ 1)).swap
          (crossEdge K₁ K₂ r 0) (crossEdge K₁ K₂ r 1) with hf₂_def
        obtain ⟨hf₂_bij, hinl₂, _, hw₀_w, hw₁_w, _, _, _⟩ :=
          double_swap_crossEdge_right_spec hf_bij hri.ne' hw01_ne (hed i₀) (hed r) hf₂_def
        exact isAntimagic_fin_two_of_weights hf₂_bij hmono_inl hinl₂ (by omega)
          (fun i heq ↦ inl_ne_add_of_gap hgap_v 1 (by omega) (by omega) r i (by omega))
          (fun i heq ↦ inl_add_ne_of_gap hgap_v 2 (by omega) (by omega) i₀ i (by omega))
      · push Not at hr_ex
        set f₁ := f.swap (crossEdge K₁ K₂ i₀ 0) (crossEdge K₁ K₂ i₀ 1) with hf₁_def
        obtain ⟨hf₁_bij, hinl₁, _, hw₀_w, hw₁_w, _, _⟩ :=
          single_swap_crossEdge_right_spec hf_bij i₀ hw01_ne (hed i₀) hf₁_def
        exact isAntimagic_fin_two_of_weights hf₁_bij hmono_inl hinl₁ (by omega)
          (fun i heq ↦ hr_ex i (by omega))
          (fun i heq ↦ inl_add_ne_of_gap hgap_v 1 (by omega) (by omega) i₀ i (by omega))
    · push Not at h1_conf
      exact isAntimagic_fin_two_of_weights hf_bij hmono_inl (fun _ ↦ rfl) (by omega)
        (fun i heq ↦ h0_conf i heq.symm) (fun i heq ↦ h1_conf i heq.symm)

private lemma isAntimagic_join_fin_three_le_two {n₁ : ℕ} (hn₁ : 3 ≤ n₁)
    (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin 2)) :
    (H₁.join H₂).IsAntimagic := by
  obtain ⟨K₁, K₂, f₀, hf₀, hmono₁, hmono₂, ⟨φ⟩⟩ := exists_sorted_fin_join_iso H₁ H₂
  have hm₁ : 3 ≤ Nat.card (Fin n₁) := by rw [Nat.card_fin]; exact hn₁
  exact φ.isAntimagic_iff.mp
    (isAntimagic_join_sorted_three_le_two hm₁ (Nat.card_fin 2) hf₀ hmono₁ hmono₂)

/-- Every complete join `H₁.join H₂` of nonempty graphs on `Fin n₁` and `Fin n₂` with at least
three total vertices (`3 ≤ n₁ + n₂`) is antimagic. -/
theorem isAntimagic_join_fin {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn : 3 ≤ n₁ + n₂)
    (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)) :
    (H₁.join H₂).IsAntimagic := by
  rcases (by omega :
      n₁ = 1 ∨ n₂ = 1 ∨ (n₁ = 2 ∧ n₂ = 2) ∨ (3 ≤ n₁ ∧ n₂ = 2) ∨
        (n₁ = 2 ∧ 3 ≤ n₂) ∨ (3 ≤ n₁ ∧ 3 ≤ n₂)) with
    rfl | rfl | ⟨rfl, rfl⟩ | ⟨h3₁, rfl⟩ | ⟨rfl, h3₂⟩ | ⟨h3₁, h3₂⟩
  · exact isAntimagic_join_fin_one_left (by omega) H₁ H₂
  · exact Iso.joinComm.isAntimagic_iff.mpr (isAntimagic_join_fin_one_left (by omega) H₂ H₁)
  · exact isAntimagic_join_fin_two_two H₁ H₂
  · exact isAntimagic_join_fin_three_le_two h3₁ H₁ H₂
  · exact Iso.joinComm.isAntimagic_iff.mpr (isAntimagic_join_fin_three_le_two h3₂ H₂ H₁)
  · exact isAntimagic_join_fin_of_three_le h3₁ h3₂ H₁ H₂

/-- Every complete join `G₁.join G₂` of two finite nonempty simple graphs with at least three
total vertices (`3 ≤ Nat.card V₁ + Nat.card V₂`) is antimagic. -/
theorem isAntimagic_join {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (hcard : 3 ≤ Nat.card V₁ + Nat.card V₂) :
    (G₁.join G₂).IsAntimagic := by
  let e₁ : Fin (Nat.card V₁) ≃ V₁ := (Finite.equivFin V₁).symm
  let e₂ : Fin (Nat.card V₂) ≃ V₂ := (Finite.equivFin V₂).symm
  let ψ₁ : G₁.comap e₁ ≃g G₁ := ⟨e₁, Iff.rfl⟩
  let ψ₂ : G₂.comap e₂ ≃g G₂ := ⟨e₂, Iff.rfl⟩
  exact (Iso.joinCongr ψ₁ ψ₂).isAntimagic_iff.mp
    (isAntimagic_join_fin Nat.card_pos Nat.card_pos hcard (G₁.comap e₁) (G₂.comap e₂))

end SmallPartsAndGeneralJoin

/-! ### 4. Main Join-Graph Antimagicness Theorems and Join-Family Corollaries -/

section MainTheoremAndCorollaries

/-- Every finite join graph on at least three vertices is antimagic. -/
theorem IsJoinGraph.isAntimagic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hjoin : IsJoinGraph G) (hcard : 3 ≤ Nat.card V) : G.IsAntimagic := by
  obtain ⟨V₁, V₂, hne₁, hne₂, G₁, G₂, ⟨φ⟩⟩ := isJoinGraph_iff.mp hjoin
  have : Nonempty V₁ := hne₁
  have : Nonempty V₂ := hne₂
  have : Finite (V₁ ⊕ V₂) := Finite.of_equiv V φ.toEquiv.symm
  have : Finite V₁ := Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective
  have : Finite V₂ := Finite.of_injective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
  have hcard_sum : 3 ≤ Nat.card V₁ + Nat.card V₂ := by
    rwa [← Nat.card_sum, Nat.card_congr φ.toEquiv]
  exact φ.isAntimagic_iff.mp (isAntimagic_join G₁ G₂ hcard_sum)

/-- Every finite join graph not isomorphic to `completeGraph (Fin 2)` is antimagic. -/
theorem IsJoinGraph.isAntimagic_of_isEmpty_iso_completeGraph_fin_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hjoin : IsJoinGraph G) (hne : IsEmpty (G ≃g completeGraph (Fin 2))) : G.IsAntimagic :=
  hjoin.isAntimagic (hjoin.three_le_natCard_iff_isEmpty_iso_completeGraph_fin_two.mpr hne)

/-- Every finite complete graph on at least three vertices is antimagic. -/
theorem isAntimagic_completeGraph {V : Type*} [Finite V] (hcard : 3 ≤ Nat.card V) :
    (completeGraph V).IsAntimagic := by
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact isJoinGraph_completeGraph.isAntimagic hcard

/-- Every finite complete bipartite graph with nonempty parts and at least three vertices is
antimagic. -/
theorem isAntimagic_completeBipartiteGraph {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    [Nonempty V₁] [Nonempty V₂] (hcard : 3 ≤ Nat.card (V₁ ⊕ V₂)) :
    (completeBipartiteGraph V₁ V₂).IsAntimagic :=
  isJoinGraph_completeBipartiteGraph.isAntimagic hcard

/-- Every finite complete multipartite graph with at least two nonempty parts and at least three
total vertices is antimagic. -/
theorem isAntimagic_completeMultipartiteGraph {ι : Type*} {V : ι → Type*}
    [Finite ι] [Nontrivial ι] [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    (hcard : 3 ≤ Nat.card (Σ i, V i)) :
    (completeMultipartiteGraph V).IsAntimagic :=
  isJoinGraph_completeMultipartiteGraph.isAntimagic hcard

/-- For `2 ≤ k`, the wheel graph `joinWheelGraph k = C_k ⊗ K_1` (on `k + 1 ≥ 3` vertices) is
antimagic. -/
theorem isAntimagic_joinWheelGraph {k : ℕ} (hk : 2 ≤ k) : (joinWheelGraph k).IsAntimagic :=
  (isJoinGraph_joinWheelGraph (by omega)).isAntimagic (by rw [natCard_joinWheelGraph]; omega)

/-- Any wheel graph `joinWheelGraph k` with at least three vertices is antimagic. -/
theorem isAntimagic_joinWheelGraph_of_three_le_natCard {k : ℕ}
    (hcard : 3 ≤ Nat.card (Fin k ⊕ Unit)) : (joinWheelGraph k).IsAntimagic :=
  isAntimagic_joinWheelGraph (by rw [natCard_joinWheelGraph] at hcard; omega)

/-- Every connected finite cograph on at least three vertices is antimagic. -/
theorem IsCograph.isAntimagic_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCograph) (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) : G.IsAntimagic := by
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact (IsCograph.isJoinGraph_of_connected hG hconn).isAntimagic hcard

/-- Every finite simple graph on at least three vertices whose complement `Gᶜ` is not connected
is antimagic. -/
theorem isAntimagic_of_not_connected_compl {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hdisc : ¬ Gᶜ.Connected) : G.IsAntimagic := by
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact (isJoinGraph_iff_not_connected_compl.mpr hdisc).isAntimagic hcard

/-- The complement `Gᶜ` of any disconnected finite simple graph `G` on at least three vertices is
antimagic. -/
theorem isAntimagic_compl_of_not_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hdisc : ¬ G.Connected) : Gᶜ.IsAntimagic := by
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact (isJoinGraph_compl_iff_not_connected.mpr hdisc).isAntimagic hcard

/-- Unified join-family antimagicness theorem: on any finite vertex type `V` with `3 ≤ Nat.card V`,
if `G` is isomorphic to a complete graph, a complete bipartite graph with nonempty parts, a
complete multipartite graph with at least two nonempty parts, or a wheel graph `joinWheelGraph k`,
or if `G` is a connected cograph, or if `Gᶜ` is disconnected, then `G` is antimagic. -/
theorem isAntimagic_of_join_family {V : Type u} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V)
    (h : (∃ (W : Type u), Nonempty (completeGraph W ≃g G)) ∨
      (∃ (W₁ W₂ : Type u) (_ : Nonempty W₁) (_ : Nonempty W₂),
        Nonempty (completeBipartiteGraph W₁ W₂ ≃g G)) ∨
      (∃ (ι : Type u) (P : ι → Type u) (_ : Nontrivial ι) (_ : ∀ i, Nonempty (P i)),
        Nonempty (completeMultipartiteGraph P ≃g G)) ∨
      (∃ k : ℕ, Nonempty (joinWheelGraph k ≃g G)) ∨
      (G.IsCograph ∧ G.Connected) ∨
      ¬ Gᶜ.Connected) :
    G.IsAntimagic := by
  rcases h with ⟨W, ⟨φ⟩⟩ | ⟨W₁, W₂, hw₁, hw₂, ⟨φ⟩⟩ | ⟨ι, P, hι, hP, ⟨φ⟩⟩ |
    ⟨k, ⟨φ⟩⟩ | ⟨hG, hconn⟩ | hdisc
  · have : Finite W := Finite.of_equiv V φ.toEquiv.symm
    exact φ.isAntimagic_iff.mp (isAntimagic_completeGraph (by rwa [Nat.card_congr φ.toEquiv]))
  · have : Nonempty W₁ := hw₁
    have : Nonempty W₂ := hw₂
    have : Finite (W₁ ⊕ W₂) := Finite.of_equiv V φ.toEquiv.symm
    have : Finite W₁ := Finite.of_injective (Sum.inl : W₁ → W₁ ⊕ W₂) Sum.inl_injective
    have : Finite W₂ := Finite.of_injective (Sum.inr : W₂ → W₁ ⊕ W₂) Sum.inr_injective
    exact φ.isAntimagic_iff.mp
      (isAntimagic_completeBipartiteGraph (by rwa [Nat.card_congr φ.toEquiv]))
  · have : Nontrivial ι := hι
    have : ∀ i, Nonempty (P i) := hP
    have : Finite (Σ i, P i) := Finite.of_equiv V φ.toEquiv.symm
    have : Finite ι := Finite.of_injective (fun i ↦ (⟨i, (hP i).some⟩ : Σ j, P j))
      fun _ _ heq ↦ congrArg Sigma.fst heq
    have : ∀ i, Finite (P i) := fun i ↦ Finite.of_injective (Sigma.mk i) sigma_mk_injective
    exact φ.isAntimagic_iff.mp
      (isAntimagic_completeMultipartiteGraph (by rwa [Nat.card_congr φ.toEquiv]))
  · exact φ.isAntimagic_iff.mp
      (isAntimagic_joinWheelGraph_of_three_le_natCard (by rwa [Nat.card_congr φ.toEquiv]))
  · exact IsCograph.isAntimagic_of_connected hG hconn hcard
  · exact isAntimagic_of_not_connected_compl hcard hdisc

end MainTheoremAndCorollaries

/-! ### 5. Concrete Non-Cograph Join Witness Outside the Dense Regime -/

section Witness

/-- Concrete intended-domain witness on `(cycleGraph 5).join (cycleGraph 5)` (`Fin 5 ⊕ Fin 5`):
a `10`-vertex, `7`-regular (`Δ(G) = 7 < 10 - 2`) non-cograph join graph with `n₁ = n₂ = 5 ≥ 3`
that is antimagic. -/
theorem antimagic_join_cycleGraph_five_witness :
    let G := (cycleGraph 5).join (cycleGraph 5)
    IsJoinGraph G ∧
      Nat.card (Fin 5 ⊕ Fin 5) = 10 ∧
      ¬ G.IsCograph ∧
      (∀ z : Fin 5 ⊕ Fin 5, G.degree z = 7) ∧
      G.IsAntimagic := by
  refine ⟨isJoinGraph_join (cycleGraph 5) (cycleGraph 5),
    by rw [Nat.card_sum, Nat.card_fin],
    fun h ↦ not_isCograph_cycleGraph_five (isCograph_join_iff.mp h).1,
    by decide,
    isAntimagic_join_fin_of_three_le (by omega) (by omega) (cycleGraph 5) (cycleGraph 5)⟩

end Witness

end Papers.arxiv_2609_35245
