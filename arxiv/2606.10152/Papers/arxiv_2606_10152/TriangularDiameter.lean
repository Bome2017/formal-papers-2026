module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ComponentDiam
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_10152.TriangleDefs

/-!
# Finite-Cover Walk Bounds and Diameter Lower Bound for Even Triangles

This module establishes the finite-cover walk-length bound, the symmetric-difference distance
lower bound for `2`-ReCom moves, and the $\Omega(n^2)$ diameter lower bound for the ReCom
metagraph of `evenTriangle n` in `SimpleGraph.triangularLatticeGraph`.

## Main declarations

- `Papers.arxiv_2606_10152.finite_tDist`,
  `Papers.arxiv_2606_10152.exists_walk_length_le_of_reachable`: finiteness of the `2`-districting
  space and uniform path-length bound inside any ambient finite region `Allowed`.
- `Papers.arxiv_2606_10152.card_sdiff_le_two_of_adj`,
  `Papers.arxiv_2606_10152.card_sdiff_le_two_mul_walk_length`,
  `Papers.arxiv_2606_10152.card_sdiff_le_two_mul_dist`: each `2`-ReCom move replaces at most two
  dominoes, yielding `(P.1.parts \ Q.1.parts).card ≤ 2 * dist P Q`.
- `Papers.arxiv_2606_10152.blueRegion`, `Papers.arxiv_2606_10152.otherPartner`,
  `Papers.arxiv_2606_10152.otherDominoAt`, `Papers.arxiv_2606_10152.otherTilingParts`,
  `Papers.arxiv_2606_10152.otherTiling`, `Papers.arxiv_2606_10152.isDistricting_otherTiling`:
  the comparison domino tiling obtained from `targetTiling n` by rotating all vertical dominoes in
  the $\lfloor n / 4 \rfloor - 1$ blue parallelograms into `nwSe` diagonal dominoes.
- `Papers.arxiv_2606_10152.card_blueRegion_ge`,
  `Papers.arxiv_2606_10152.card_sdiff_target_other_ge`,
  `Papers.arxiv_2606_10152.le_diam_evenTriangle_of_connected`,
  `Papers.arxiv_2606_10152.sq_le_mul_diam_evenTriangle`,
  `Papers.arxiv_2606_10152.isBigO_sq_diam_evenTriangle_of_eventually_connected`: the quadratic
  diameter lower bound $\Omega(n^2)$ on connected `evenTriangle n` ReCom metagraphs.

## Source correspondence

- `Connectivity_full_revision.tex` (`arXiv:2606.10152v2`):
  - Section 2.5 (`Connectivity_full_revision.tex:669-678`,
    Figure `\label{fig:diameter-lower-bound-example}`): `blueRegion`, `otherPartner`, `otherTiling`,
    `isDistricting_otherTiling`, `card_blueRegion_ge`, `card_sdiff_target_other_ge`,
    `le_diam_evenTriangle_of_connected`, `sq_le_mul_diam_evenTriangle`.
-/

public section

namespace Papers.arxiv_2606_10152

open Combinatorics.Grid SimpleGraph Asymptotics Filter

/-! ### 1. Finite-Cover Walk-Length Bound -/

/-- The type of `2`-districtings of any finite lattice region `R : Finset (ℤ × ℤ)` is finite. -/
theorem finite_tDist (R : Finset (ℤ × ℤ)) :
    Finite {P : Finpartition R // triangularLatticeGraph.IsDistricting R 2 P} := by
  refine Finite.of_injective
    (fun P : {P : Finpartition R // triangularLatticeGraph.IsDistricting R 2 P} ↦
      (⟨P.1.parts, Finset.mem_powerset.mpr fun D hD ↦ Finset.mem_powerset.mpr (P.1.le hD)⟩ :
        ↥R.powerset.powerset)) ?_
  intro P Q hPQ
  exact Subtype.ext (Finpartition.ext (congrArg Subtype.val hPQ))

/-- Any two mutually reachable `2`-districtings of `C ⊆ Allowed` are joined by a ReCom walk of
length at most `(Allowed.powersetCard 2).powerset.card`. -/
theorem exists_walk_length_le_of_reachable {Allowed C : Finset (ℤ × ℤ)} (hCA : C ⊆ Allowed)
    {P Q : {P : Finpartition C // triangularLatticeGraph.IsDistricting C 2 P}}
    (h : (triangularLatticeGraph.reComMetagraph C 2).Reachable P Q) :
    ∃ w : (triangularLatticeGraph.reComMetagraph C 2).Walk P Q,
      w.length ≤ (Allowed.powersetCard 2).powerset.card := by
  let p := h.some.toPath
  refine ⟨p.1, ?_⟩
  let f : {P : Finpartition C // triangularLatticeGraph.IsDistricting C 2 P} →
      Finset (Finset (ℤ × ℤ)) := fun X ↦ X.1.parts
  have hfinj : Function.Injective f := fun X Y hXY ↦ Subtype.ext (Finpartition.ext hXY)
  have hnodup : (p.1.support.map f).Nodup := p.2.support_nodup.map hfinj
  have hsub : (p.1.support.map f).toFinset ⊆ (Allowed.powersetCard 2).powerset := by
    intro s hs
    rw [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨X, _, rfl⟩ := hs
    rw [Finset.mem_powerset]
    intro D hD
    exact Finset.mem_powersetCard.mpr ⟨(X.1.le hD).trans hCA, X.2.card_part hD⟩
  have hcard : (p.1.support.map f).length ≤ (Allowed.powersetCard 2).powerset.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub
  have hlen : p.1.length + 1 = (p.1.support.map f).length := by
    rw [List.length_map, p.1.length_support]
  omega

/-! ### 2. ReCom Move Symmetric-Difference Distance Lower Bound -/

/-- Adjacent `2`-districtings in `reComMetagraph` differ by at most two removed parts. -/
theorem card_sdiff_le_two_of_adj {R : Finset (ℤ × ℤ)}
    {P Q : {P : Finpartition R // triangularLatticeGraph.IsDistricting R 2 P}}
    (h : (triangularLatticeGraph.reComMetagraph R 2).Adj P Q) :
    (P.1.parts \ Q.1.parts).card ≤ 2 := by
  obtain ⟨_, D₁, _, D₂, _, _, _, D₁', D₂', _, _, _, _, _, _, hparts⟩ :=
    reComMetagraph_adj_iff.mp h
  have hsub : P.1.parts \ Q.1.parts ⊆ {D₁, D₂} := by
    intro X hX
    rw [Finset.mem_sdiff] at hX
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hX.2
    rw [hparts]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hX.1⟩⟩))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Along any walk `w` in `reComMetagraph`, the number of parts in `P` absent from `Q` is at
most `2 * w.length`. -/
theorem card_sdiff_le_two_mul_walk_length {R : Finset (ℤ × ℤ)}
    {P Q : {P : Finpartition R // triangularLatticeGraph.IsDistricting R 2 P}}
    (w : (triangularLatticeGraph.reComMetagraph R 2).Walk P Q) :
    (P.1.parts \ Q.1.parts).card ≤ 2 * w.length := by
  induction w with
  | nil => simp
  | @cons P M Q hadj w' ih =>
    have htri : P.1.parts \ Q.1.parts ⊆ (P.1.parts \ M.1.parts) ∪ (M.1.parts \ Q.1.parts) := by
      intro X hX
      rw [Finset.mem_sdiff] at hX
      by_cases hXM : X ∈ M.1.parts
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hXM, hX.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hX.1, hXM⟩)
    have hcard := (Finset.card_le_card htri).trans (Finset.card_union_le _ _)
    have hadj' := card_sdiff_le_two_of_adj hadj
    simp only [Walk.length_cons]
    omega

/-- For any two mutually reachable `2`-districtings `P` and `Q`, the number of parts in `P`
absent from `Q` is at most twice their graph distance in `reComMetagraph`. -/
theorem card_sdiff_le_two_mul_dist {R : Finset (ℤ × ℤ)}
    {P Q : {P : Finpartition R // triangularLatticeGraph.IsDistricting R 2 P}}
    (h : (triangularLatticeGraph.reComMetagraph R 2).Reachable P Q) :
    (P.1.parts \ Q.1.parts).card ≤ 2 * (triangularLatticeGraph.reComMetagraph R 2).dist P Q := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  rw [← hw]
  exact card_sdiff_le_two_mul_walk_length w

/-! ### 3. Diameter Lower Bound Construction and Quadratic Bound -/

/-- The union of the `⌊n / 4⌋ - 1` blue parallelograms of width `4` in `evenTriangle n` above
the bottom `4`-triangles. -/
def blueRegion (n : ℕ) : Finset (ℤ × ℤ) :=
  (evenTriangle n).filter fun p ↦
    4 ≤ p.1 ∧ p.1 < 4 * ((n / 4 : ℕ) : ℤ) ∧ p.1 % 4 + 1 ≤ p.2 ∧ p.2 ≤ p.1

/-- Definitional unfolding of `blueRegion`. -/
theorem blueRegion_def (n : ℕ) :
    blueRegion n = (evenTriangle n).filter fun p ↦
      4 ≤ p.1 ∧ p.1 < 4 * ((n / 4 : ℕ) : ℤ) ∧ p.1 % 4 + 1 ≤ p.2 ∧ p.2 ≤ p.1 := by
  rfl

/-- Membership characterization for `blueRegion n`. -/
theorem mem_blueRegion {n : ℕ} {p : ℤ × ℤ} :
    p ∈ blueRegion n ↔
      4 ≤ p.1 ∧ p.1 < 4 * ((n / 4 : ℕ) : ℤ) ∧ p.1 % 4 + 1 ≤ p.2 ∧ p.2 ≤ p.1 := by
  rw [blueRegion_def, Finset.mem_filter, mem_evenTriangle]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨⟨⟨by omega, h.2.2.2, by omega⟩, fun _ heq ↦ ?_⟩, h⟩
    have h2 := congrArg Prod.snd heq
    dsimp only at h2
    omega

/-- `blueRegion n` is contained in `evenTriangle n`. -/
theorem blueRegion_subset_evenTriangle (n : ℕ) : blueRegion n ⊆ evenTriangle n := by
  rw [blueRegion_def]
  exact Finset.filter_subset _ _

/-- Partner lattice point of `p : ℤ × ℤ` in the comparison domino tiling of `evenTriangle n`:
inside `blueRegion n`, vertical dominoes are rotated to diagonal `nwSe` pairs `(x, y) ↔
(x + 1, y + 1)` for `x % 4 ∈ {0, 2}`; outside `blueRegion n`, `otherPartner n` agrees with
`targetPartner`. -/
def otherPartner (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if 4 ≤ p.1 ∧ p.1 < 4 * ((n / 4 : ℕ) : ℤ) ∧ p.1 % 4 + 1 ≤ p.2 ∧ p.2 ≤ p.1 then
    (if p.1 % 4 = 0 ∨ p.1 % 4 = 2 then (p.1 + 1, p.2 + 1) else (p.1 - 1, p.2 - 1))
  else targetPartner p

/-- Definitional unfolding of `otherPartner`. -/
theorem otherPartner_def (n : ℕ) (p : ℤ × ℤ) :
    otherPartner n p =
      if 4 ≤ p.1 ∧ p.1 < 4 * ((n / 4 : ℕ) : ℤ) ∧ p.1 % 4 + 1 ≤ p.2 ∧ p.2 ≤ p.1 then
        (if p.1 % 4 = 0 ∨ p.1 % 4 = 2 then (p.1 + 1, p.2 + 1) else (p.1 - 1, p.2 - 1))
      else targetPartner p := by
  rfl

private lemma targetPartner_adj_aux (p : ℤ × ℤ) :
    triangularLatticeGraph.Adj p (targetPartner p) := by
  rcases p with ⟨x, y⟩
  rw [targetPartner_def]
  dsimp only
  split_ifs <;>
    { rw [triangularLatticeGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
      omega }

private lemma targetPartner_mem_evenTriangle_aux {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ evenTriangle n) :
    targetPartner p ∈ evenTriangle n := by
  rcases p with ⟨x, y⟩
  have hm := (mem_evenTriangle (n := n) (p := (x, y))).mp hp
  dsimp only at hm
  simp only [ne_eq, Prod.mk.injEq] at hm
  have hm' : 0 ≤ (targetPartner (x, y)).2 ∧ (targetPartner (x, y)).2 ≤ (targetPartner (x, y)).1 ∧
      (targetPartner (x, y)).1 < (n : ℤ) ∧
      ((n % 4 = 1 ∨ n % 4 = 2) →
        ¬ ((targetPartner (x, y)).1 = (n : ℤ) - 1 ∧ (targetPartner (x, y)).2 = 0)) := by
    rw [targetPartner_def]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hm.1.1, hm.1.2.1⟩).elim)]
    split_ifs <;> dsimp only <;> omega
  rw [mem_evenTriangle]
  exact ⟨⟨hm'.1, hm'.2.1, hm'.2.2.1⟩, fun h heq ↦ hm'.2.2.2 h (Prod.mk.inj heq)⟩

/-- Every point `p` is adjacent to `otherPartner n p` in `triangularLatticeGraph`. -/
theorem otherPartner_adj (n : ℕ) (p : ℤ × ℤ) :
    triangularLatticeGraph.Adj p (otherPartner n p) := by
  rw [otherPartner_def]
  split_ifs with h1 h2
  · rw [triangularLatticeGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
    omega
  · rw [triangularLatticeGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
    omega
  · exact targetPartner_adj_aux p

/-- `otherPartner n` preserves membership in `evenTriangle n`. -/
theorem otherPartner_mem_evenTriangle {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ evenTriangle n) :
    otherPartner n p ∈ evenTriangle n := by
  rw [otherPartner_def]
  split_ifs with h1 h2
  · exact blueRegion_subset_evenTriangle n (mem_blueRegion.mpr (by dsimp only; omega))
  · exact blueRegion_subset_evenTriangle n (mem_blueRegion.mpr (by dsimp only; omega))
  · exact targetPartner_mem_evenTriangle_aux hp

/-- `otherPartner n` is an involution on the lower-right wedge `0 ≤ p.2 ∧ p.2 ≤ p.1`. -/
theorem otherPartner_involutive {n : ℕ} {p : ℤ × ℤ} (hp : 0 ≤ p.2 ∧ p.2 ≤ p.1) :
    otherPartner n (otherPartner n p) = p := by
  rcases p with ⟨x, y⟩
  dsimp only at hp
  by_cases hblue : 4 ≤ x ∧ x < 4 * ((n / 4 : ℕ) : ℤ) ∧ x % 4 + 1 ≤ y ∧ y ≤ x
  · have hstep : otherPartner n (x, y) =
        if x % 4 = 0 ∨ x % 4 = 2 then (x + 1, y + 1) else (x - 1, y - 1) := by
      rw [otherPartner_def]
      exact ite_eq_left_iff.mpr fun h ↦ (h hblue).elim
    rw [hstep]
    split_ifs with hpar
    · rw [otherPartner_def]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      exact Prod.ext (by omega) (by omega)
    · rw [otherPartner_def]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
      rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
      exact Prod.ext (by omega) (by omega)
  · have hstep : otherPartner n (x, y) = targetPartner (x, y) := by
      rw [otherPartner_def]
      exact ite_eq_right_iff.mpr fun h ↦ (hblue h).elim
    have hnot : ¬ (4 ≤ (targetPartner (x, y)).1 ∧
        (targetPartner (x, y)).1 < 4 * ((n / 4 : ℕ) : ℤ) ∧
        (targetPartner (x, y)).1 % 4 + 1 ≤ (targetPartner (x, y)).2 ∧
        (targetPartner (x, y)).2 ≤ (targetPartner (x, y)).1) := by
      rw [targetPartner_def]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
      split_ifs <;> dsimp only <;> omega
    rw [hstep, otherPartner_def, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    exact targetPartner_involutive hp

/-- Domino assigned to `p : ℤ × ℤ` in the comparison tiling of `evenTriangle n`. -/
def otherDominoAt (n : ℕ) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {p, otherPartner n p}

/-- Definitional unfolding of `otherDominoAt`. -/
theorem otherDominoAt_def (n : ℕ) (p : ℤ × ℤ) :
    otherDominoAt n p = {p, otherPartner n p} := by
  rfl

private lemma mem_self_otherDominoAt (n : ℕ) (p : ℤ × ℤ) : p ∈ otherDominoAt n p :=
  Finset.mem_insert_self p _

private lemma otherDominoAt_eq_of_mem {n : ℕ} {p q : ℤ × ℤ} (hp : 0 ≤ p.2 ∧ p.2 ≤ p.1)
    (hq : q ∈ otherDominoAt n p) :
    otherDominoAt n q = otherDominoAt n p := by
  rcases Finset.mem_insert.mp hq with rfl | hq'
  · rfl
  · rw [Finset.mem_singleton.mp hq', otherDominoAt_def, otherDominoAt_def,
      otherPartner_involutive hp, Finset.pair_comm]

private lemma otherDominoAt_subset_evenTriangle {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ evenTriangle n) :
    otherDominoAt n p ⊆ evenTriangle n := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq'
  · exact hp
  · rw [Finset.mem_singleton.mp hq']
    exact otherPartner_mem_evenTriangle hp

private lemma isTriangularDomino_otherDominoAt (n : ℕ) (p : ℤ × ℤ) :
    IsTriangularDomino (otherDominoAt n p) :=
  isTriangularDomino_pair_iff.mpr (otherPartner_adj n p)

/-- The `Finset` of dominoes in the comparison tiling of `evenTriangle n`. -/
def otherTilingParts (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (evenTriangle n).image (otherDominoAt n)

/-- Definitional unfolding of `otherTilingParts`. -/
theorem otherTilingParts_def (n : ℕ) :
    otherTilingParts n = (evenTriangle n).image (otherDominoAt n) := by
  rfl

/-- The comparison domino tiling of `evenTriangle n` as a `Finpartition`. -/
def otherTiling (n : ℕ) : Finpartition (evenTriangle n) :=
  Finpartition.ofExistsUnique (otherTilingParts n)
    (fun D hD ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hD
      exact otherDominoAt_subset_evenTriangle hp)
    (fun p hp ↦ ⟨otherDominoAt n p,
      ⟨Finset.mem_image_of_mem _ hp, mem_self_otherDominoAt n p⟩,
      fun D ⟨hD, hpD⟩ ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hD
        have hq' := (mem_evenTriangle.mp hq).1
        exact (otherDominoAt_eq_of_mem ⟨hq'.1, hq'.2.1⟩ hpD).symm⟩)
    (fun hempty ↦ by
      obtain ⟨p, _, hp0⟩ := Finset.mem_image.mp hempty
      exact (isTriangularDomino_otherDominoAt n p).nonempty.ne_empty hp0)

@[simp]
theorem otherTiling_parts (n : ℕ) :
    (otherTiling n).parts = otherTilingParts n :=
  Finpartition.ofExistsUnique_parts _ _ _ _

/-- For every `n : ℕ`, `otherTiling n` is a valid `2`-districting of `evenTriangle n` in
`SimpleGraph.triangularLatticeGraph`. -/
theorem isDistricting_otherTiling (n : ℕ) :
    triangularLatticeGraph.IsDistricting (evenTriangle n) 2 (otherTiling n) := by
  rw [← isTriangularDominoTiling_iff_isDistricting_two, isTriangularDominoTiling_iff,
    otherTiling_parts, otherTilingParts_def]
  intro D hD
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hD
  exact isTriangularDomino_otherDominoAt n p

private lemma sum_Ico_sixteen_mul (q : ℕ) :
    ∑ i ∈ Finset.Ico 1 q, 16 * i = 8 * ((q - 1) * q) := by
  induction q with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hIco, Finset.sum_insert Finset.right_notMem_Ico, ih]
      simp only [Nat.add_sub_cancel]
      ring

/-- The blue region contains at least `8 * ((n / 4 - 1) * (n / 4))` vertices. -/
theorem card_blueRegion_ge (n : ℕ) :
    8 * ((n / 4 - 1) * (n / 4)) ≤ (blueRegion n).card := by
  let S : Finset (Σ _ : ℕ, ℕ × ℕ) :=
    (Finset.Ico 1 (n / 4)).sigma fun i ↦ Finset.range 4 ×ˢ Finset.range (4 * i)
  let f : (Σ _ : ℕ, ℕ × ℕ) → ℤ × ℤ :=
    fun t ↦ (4 * (t.1 : ℤ) + (t.2.1 : ℤ), (t.2.1 : ℤ) + 1 + (t.2.2 : ℤ))
  have hmaps : ∀ t ∈ S, f t ∈ blueRegion n := by
    rintro ⟨i, r, j⟩ ht
    simp only [S, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, Finset.mem_range] at ht
    rw [mem_blueRegion]
    dsimp only [f]
    omega
  have hinj : Set.InjOn f (S : Set (Σ _ : ℕ, ℕ × ℕ)) := by
    rintro ⟨i₁, r₁, j₁⟩ h₁ ⟨i₂, r₂, j₂⟩ h₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product,
      Finset.mem_range] at h₁ h₂
    have hxy := Prod.mk.inj heq
    dsimp only [f] at hxy
    have hi : i₁ = i₂ := by omega
    have hr : r₁ = r₂ := by omega
    have hj : j₁ = j₂ := by omega
    subst hi; subst hr; subst hj
    rfl
  have hS_card : S.card = 8 * ((n / 4 - 1) * (n / 4)) := by
    simp only [S, Finset.card_sigma, Finset.card_product, Finset.card_range]
    have hmul : ∑ i ∈ Finset.Ico 1 (n / 4), 4 * (4 * i) =
        ∑ i ∈ Finset.Ico 1 (n / 4), 16 * i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hmul, sum_Ico_sixteen_mul]
  rw [← hS_card]
  exact Finset.card_le_card_of_injOn f hmaps hinj

private lemma targetDominoAt_notMem_otherTilingParts_of_mem_blueRegion {n : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ blueRegion n) :
    targetDominoAt p ∉ otherTilingParts n := by
  intro hmem
  rw [otherTilingParts_def, Finset.mem_image] at hmem
  obtain ⟨q, hq, hEq⟩ := hmem
  have hpq : p ∈ otherDominoAt n q := by
    rw [hEq, targetDominoAt_def]
    exact Finset.mem_insert_self p _
  have hq' := (mem_evenTriangle.mp hq).1
  have hdom := otherDominoAt_eq_of_mem ⟨hq'.1, hq'.2.1⟩ hpq
  have hpair : otherDominoAt n p = targetDominoAt p := hdom.trans hEq
  have hmem_other : otherPartner n p ∈ targetDominoAt p := by
    rw [← hpair, otherDominoAt_def]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [targetDominoAt_def, Finset.mem_insert, Finset.mem_singleton] at hmem_other
  rcases hmem_other with heq | heq
  · exact (otherPartner_adj n p).ne heq.symm
  · have hblue := mem_blueRegion.mp hp
    have hother_fst : (otherPartner n p).1 ≠ p.1 := by
      rw [otherPartner_def]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hblue).elim]
      split_ifs <;> dsimp only <;> omega
    have htarget_fst : (targetPartner p).1 = p.1 := by
      rw [targetPartner_def]
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, hblue.2.2.2⟩).elim]
      split_ifs <;> dsimp only <;> omega
    exact hother_fst (by rw [heq, htarget_fst])

/-- `targetTiling n` and `otherTiling n` differ on at least `4 * ((n / 4 - 1) * (n / 4))`
dominoes. -/
theorem card_sdiff_target_other_ge (n : ℕ) :
    4 * ((n / 4 - 1) * (n / 4)) ≤ ((targetTiling n).parts \ (otherTiling n).parts).card := by
  let B : Finset (Finset (ℤ × ℤ)) := (blueRegion n).image targetDominoAt
  have hB_sub : B ⊆ (targetTiling n).parts \ (otherTiling n).parts := by
    intro D hD
    rw [Finset.mem_image] at hD
    obtain ⟨p, hp, rfl⟩ := hD
    rw [Finset.mem_sdiff, targetTiling_parts, targetTilingParts_def, otherTiling_parts]
    exact ⟨Finset.mem_image_of_mem _ (blueRegion_subset_evenTriangle n hp),
      targetDominoAt_notMem_otherTilingParts_of_mem_blueRegion hp⟩
  have hblue_sub : blueRegion n ⊆ B.biUnion id := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨targetDominoAt p, Finset.mem_image_of_mem _ hp,
      by rw [targetDominoAt_def]; exact Finset.mem_insert_self p _⟩
  have hsum_card : (blueRegion n).card ≤ 2 * B.card := by
    calc (blueRegion n).card
        ≤ (B.biUnion id).card := Finset.card_le_card hblue_sub
      _ ≤ ∑ D ∈ B, D.card := Finset.card_biUnion_le
      _ = ∑ _ ∈ B, 2 := by
          refine Finset.sum_congr rfl fun D hD ↦ ?_
          have hDt : D ∈ (targetTiling n).parts := (Finset.mem_sdiff.mp (hB_sub hD)).1
          exact (isDistricting_targetTiling n).card_part hDt
      _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hB_ge : 4 * ((n / 4 - 1) * (n / 4)) ≤ B.card := by
    have hblue := card_blueRegion_ge n
    omega
  exact hB_ge.trans (Finset.card_le_card hB_sub)

/-- Whenever the `2`-ReCom metagraph of `evenTriangle n` is connected, its diameter is at least
`2 * ((n / 4 - 1) * (n / 4))`. -/
theorem le_diam_evenTriangle_of_connected {n : ℕ}
    (hconn : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Connected) :
    2 * ((n / 4 - 1) * (n / 4)) ≤
      (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam := by
  let G := triangularLatticeGraph.reComMetagraph (evenTriangle n) 2
  let T : {P : Finpartition (evenTriangle n) //
      triangularLatticeGraph.IsDistricting (evenTriangle n) 2 P} :=
    ⟨targetTiling n, isDistricting_targetTiling n⟩
  let O : {P : Finpartition (evenTriangle n) //
      triangularLatticeGraph.IsDistricting (evenTriangle n) 2 P} :=
    ⟨otherTiling n, isDistricting_otherTiling n⟩
  have : Finite {P : Finpartition (evenTriangle n) //
      triangularLatticeGraph.IsDistricting (evenTriangle n) 2 P} :=
    finite_tDist (evenTriangle n)
  have hsdiff : 4 * ((n / 4 - 1) * (n / 4)) ≤ (T.1.parts \ O.1.parts).card :=
    card_sdiff_target_other_ge n
  have hdist : (T.1.parts \ O.1.parts).card ≤ 2 * G.dist T O :=
    card_sdiff_le_two_mul_dist (hconn.preconnected T O)
  calc 2 * ((n / 4 - 1) * (n / 4))
      ≤ G.dist T O := by omega
    _ ≤ G.componentDiam := dist_le_componentDiam_of_finite T O
    _ = G.diam := componentDiam_eq_diam_of_connected hconn

/-- Explicit quadratic lower bound `(n : ℝ) ^ 2 ≤ 128 * diam` for connected `evenTriangle n`
with `n ≥ 8`. -/
theorem sq_le_mul_diam_evenTriangle {n : ℕ} (hn : 8 ≤ n)
    (hconn : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Connected) :
    (n : ℝ) ^ 2 ≤
      128 * ((triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam : ℝ) := by
  have hdiam : 2 * ((n / 4 - 1) * (n / 4)) ≤
      (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam :=
    le_diam_evenTriangle_of_connected hconn
  have hq : 2 ≤ n / 4 := by omega
  have hn_le : n ≤ 4 * (n / 4) + 3 := by omega
  have hsq_nat : n ^ 2 ≤
      128 * (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam := by
    have hq_sq : (n / 4) ^ 2 ≤ 2 * ((n / 4 - 1) * (n / 4)) := by
      have h1 : n / 4 ≤ 2 * (n / 4 - 1) := by omega
      calc (n / 4) ^ 2
          = n / 4 * (n / 4) := sq _
        _ ≤ 2 * (n / 4 - 1) * (n / 4) := Nat.mul_le_mul_right _ h1
        _ = 2 * ((n / 4 - 1) * (n / 4)) := by ring
    have hn_le2 : n ≤ 8 * (n / 4) := by omega
    calc n ^ 2
        ≤ (8 * (n / 4)) ^ 2 := Nat.pow_le_pow_left hn_le2 2
      _ = 64 * (n / 4) ^ 2 := by ring
      _ ≤ 64 * (2 * ((n / 4 - 1) * (n / 4))) := Nat.mul_le_mul_left 64 hq_sq
      _ ≤ 128 * (2 * ((n / 4 - 1) * (n / 4))) := by omega
      _ ≤ 128 * (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam :=
          Nat.mul_le_mul_left 128 hdiam
  exact_mod_cast hsq_nat

/-- Any sequence of `evenTriangle n` metagraphs that is eventually connected has diameter growing
at least quadratically: `n ^ 2 = O(diam)` along `Filter.atTop`. -/
theorem isBigO_sq_diam_evenTriangle_of_eventually_connected
    (hconn : ∀ᶠ n in atTop,
      (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Connected) :
    (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ ↦ ((triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam : ℝ)) := by
  refine IsBigO.of_bound 128 ?_
  filter_upwards [eventually_ge_atTop 8, hconn] with n hn hc
  have hsq := sq_le_mul_diam_evenTriangle hn hc
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hsq

end Papers.arxiv_2606_10152
