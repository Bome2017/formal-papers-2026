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

public import Papers.arxiv_2606_10152.TriangleDefs
public import Papers.arxiv_2606_10152.TriangularBaseCases
public import Papers.arxiv_2606_10152.BottomGadgets
public import Papers.arxiv_2606_10152.BottomGadget9Clipped
public import Papers.arxiv_2606_10152.InductiveGadgetDataB
public import Papers.arxiv_2606_10152.TriangularDiameter

/-!
# Connectivity and Diameter of ReCom Metagraphs of Even Triangular Regions (`Theorem 1`)

This module completes the proof of Theorem 1 (`\label{thm:main_result_triangular_lattice}`,
`Connectivity_full_revision.tex:432-435` and Section 2.5 of `arXiv:2606.10152v2`): the ReCom
metagraph of domino tilings (`2`-districtings) of `evenTriangle n` in
`SimpleGraph.triangularLatticeGraph` is connected if and only if `n ≠ 3` and `n ≠ 4`, and its
diameter is in $\Theta(n^2)$.

## Proof architecture

1. **Translated gadget transport (`apply_translated_gadget`)**: Given any verified cover-gadget
   reachability theorem on `(Red, Allowed, Goal)`, any translation `t : ℤ × ℤ`, and any set of
   already-frozen dominoes `F_fix ⊆ P.1.parts` such that `Red + t ⊆ R \ F_fix.biUnion id` and
   every lattice neighbor of `Red` whose translate lies in `R \ F_fix.biUnion id` belongs to
   `Allowed`, we restrict `P` to the union `C_trans` of its dominoes meeting `Red + t`, transport
   by `SimpleGraph.triangularTranslateIso (-t)` and `SimpleGraph.reComMetagraphIso`, apply the
   gadget together with `exists_walk_length_le_of_reachable` (`TriangularDiameter`), and lift the
   resulting bounded ReCom walk back to `R` via `SimpleGraph.extendDistrictingHom`, preserving
   `F_fix` and adding `Goal + t` in at most `(Allowed.powersetCard 2).powerset.card` steps.
2. **Inductive sliding along the rightmost two columns**: For `n ≥ 10`, iterating
   `inductiveGadget_reachable` (Lemma 1) down columns `n - 1` and `n - 2` places the top
   `(n - remHeight n) / 2` pairs of vertical dominoes in `O(n)` ReCom moves.
3. **Bottom-corner completion**: Depending on `n % 4`, applying `bot7Full_reachable` (`n % 4 = 3`),
   `bot8Full_reachable` (`n % 4 = 0`, where the remaining corner `(n - 2, 0)` then has unique
   available neighbor `(n - 3, 0)`), `bot8Clip_reachable` (`n % 4 = 2`), or `bot9Clip_reachable`
   (`n % 4 = 1`) places all remaining dominoes of `rightTwoTargetParts n` in `O(1)` further moves.
4. **Strong induction and `Θ(n^2)` diameter**: Restricting to
   `evenTriangle n \ (rightTwoTargetParts n).biUnion id = evenTriangle (n - 2)`
   (`evenTriangle_sdiff_rightTwoTarget_eq`) and applying the induction hypothesis connects every
   tiling to `targetTiling n` in `O(n^2)` moves (with base cases `n ∈ {0, 1, 2, 5, 6, 7, 8, 9}`
   bounded uniformly by `baseStepBound`), yielding `diam = O(n^2)`. Combining this with the
   `Ω(n^2)` lower bound `isBigO_sq_diam_evenTriangle_of_eventually_connected` from
   `TriangularDiameter` establishes `diam =Θ[atTop] (n ^ 2)`.

## Main declarations

- `Papers.arxiv_2606_10152.connected_reComMetagraph_evenTriangle`
- `Papers.arxiv_2606_10152.connected_reComMetagraph_evenTriangle_iff`
- `Papers.arxiv_2606_10152.diam_reComMetagraph_evenTriangle_le`
- `Papers.arxiv_2606_10152.diam_reComMetagraph_evenTriangle_isBigO`
- `Papers.arxiv_2606_10152.isBigO_sq_diam_reComMetagraph_evenTriangle`
- `Papers.arxiv_2606_10152.diam_reComMetagraph_evenTriangle_isTheta`

## Source correspondence

- `Connectivity_full_revision.tex` (`arXiv:2606.10152v2`):
  - Theorem 1 (`\label{thm:main_result_triangular_lattice}`,
    `Connectivity_full_revision.tex:432-435`) and Section 2.5
    (`\label{sec:tile-2-inductive-proof}`, `Connectivity_full_revision.tex:596-678`):
    `connected_reComMetagraph_evenTriangle`, `connected_reComMetagraph_evenTriangle_iff`,
    `diam_reComMetagraph_evenTriangle_le`, `diam_reComMetagraph_evenTriangle_isBigO`,
    `isBigO_sq_diam_reComMetagraph_evenTriangle`, `diam_reComMetagraph_evenTriangle_isTheta`.
-/

public section

namespace Papers.arxiv_2606_10152

open Combinatorics.Grid SimpleGraph Asymptotics Filter

/-! ### 1. Translated Cover-Gadget Transport -/

private abbrev TDist (R : Finset (ℤ × ℤ)) :=
  {P : Finpartition R // triangularLatticeGraph.IsDistricting R 2 P}

private def translateDomino (t : ℤ × ℤ) (D : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  D.map (triangularTranslateIso t).toEquiv.toEmbedding

private lemma translateDomino_pair (t a b : ℤ × ℤ) :
    translateDomino t {a, b} = {a + t, b + t} := by
  ext z
  simp [translateDomino]

private lemma apply_translated_gadget {R : Finset (ℤ × ℤ)} (P : TDist R)
    (F_fix : Finset (Finset (ℤ × ℤ))) (hfix : F_fix ⊆ P.1.parts)
    {Red Allowed : Finset (ℤ × ℤ)} {Goal : Finset (Finset (ℤ × ℤ))}
    (hRedAllowed : Red ⊆ Allowed)
    (hGadget : ∀ {C : Finset (ℤ × ℤ)}, Red ⊆ C → C ⊆ Allowed → ∀ P₀ : TDist C,
      ∃ Q₀ : TDist C, (triangularLatticeGraph.reComMetagraph C 2).Reachable P₀ Q₀ ∧
        Goal ⊆ Q₀.1.parts)
    (t : ℤ × ℤ)
    (hRed_sub : ∀ p ∈ Red, p + t ∈ R \ F_fix.biUnion id)
    (hBdy : ∀ p ∈ Red, ∀ q : ℤ × ℤ, triangularLatticeGraph.Adj p q →
      q + t ∈ R \ F_fix.biUnion id → q ∈ Allowed) :
    ∃ Q : TDist R,
      (∃ w : (triangularLatticeGraph.reComMetagraph R 2).Walk P Q,
        w.length ≤ (Allowed.powersetCard 2).powerset.card) ∧
      F_fix ⊆ Q.1.parts ∧ Goal.image (translateDomino t) ⊆ Q.1.parts := by
  let e := triangularTranslateIso t
  let U : Finset (Finset (ℤ × ℤ)) := P.1.parts.filter fun D ↦ ∃ p ∈ Red, p + t ∈ D
  let K : Finset (Finset (ℤ × ℤ)) := P.1.parts \ U
  have hKP : K ⊆ P.1.parts := Finset.sdiff_subset
  have hFK : F_fix ⊆ K := fun D hD ↦ by
    refine Finset.mem_sdiff.mpr ⟨hfix hD, fun hDU ↦ ?_⟩
    obtain ⟨_, p, hpRed, hpD⟩ := Finset.mem_filter.mp hDU
    exact (Finset.mem_sdiff.mp (hRed_sub p hpRed)).2 (Finset.mem_biUnion.mpr ⟨D, hD, hpD⟩)
  let C_trans : Finset (ℤ × ℤ) := R \ K.biUnion id
  let C : Finset (ℤ × ℤ) := C_trans.map e.symm.toEquiv.toEmbedding
  have hRedC : Red ⊆ C := fun p hp ↦ by
    have hpR : p + t ∈ R := (Finset.mem_sdiff.mp (hRed_sub p hp)).1
    obtain ⟨D, hDP, hpD⟩ := P.1.exists_mem hpR
    have hDU : D ∈ U := Finset.mem_filter.mpr ⟨hDP, p, hp, hpD⟩
    have hDK : D ∉ K := fun h ↦ (Finset.mem_sdiff.mp h).2 hDU
    have hp_notK : p + t ∉ K.biUnion id := fun hmem ↦ by
      obtain ⟨B, hBK, hpB⟩ := Finset.mem_biUnion.mp hmem
      exact hDK (P.1.eq_of_mem_parts hDP (hKP hBK) hpD hpB ▸ hBK)
    exact Finset.mem_map.mpr ⟨p + t, Finset.mem_sdiff.mpr ⟨hpR, hp_notK⟩, by simp [e]⟩
  have hCAllowed : C ⊆ Allowed := fun q hq ↦ by
    obtain ⟨y, hyCt, hyq⟩ := Finset.mem_map.mp hq
    have hqt : q + t = y := by
      have hyq' : y - t = q := by simpa [e] using hyq
      rw [← hyq', sub_add_cancel]
    have hyR : y ∈ R := (Finset.mem_sdiff.mp hyCt).1
    have hy_notK : y ∉ K.biUnion id := (Finset.mem_sdiff.mp hyCt).2
    obtain ⟨D, hDP, hyD⟩ := P.1.exists_mem hyR
    have hDK : D ∉ K := fun h ↦ hy_notK (Finset.mem_biUnion.mpr ⟨D, h, hyD⟩)
    have hDU : D ∈ U := by by_contra hnot; exact hDK (Finset.mem_sdiff.mpr ⟨hDP, hnot⟩)
    obtain ⟨_, p, hpRed, hpD⟩ := Finset.mem_filter.mp hDU
    have hy_notF : y ∉ F_fix.biUnion id := fun hmem ↦ by
      obtain ⟨B, hBF, hyB⟩ := Finset.mem_biUnion.mp hmem
      exact hy_notK (Finset.mem_biUnion.mpr ⟨B, hFK hBF, hyB⟩)
    have hyS : q + t ∈ R \ F_fix.biUnion id := hqt.symm ▸ Finset.mem_sdiff.mpr ⟨hyR, hy_notF⟩
    obtain ⟨a, b, hab, rfl⟩ := isDistricting_two_iff.mp P.2 D hDP
    rcases Finset.mem_insert.mp hpD with hpa | hpb
    · rcases Finset.mem_insert.mp hyD with hya | hyb
      · exact (add_right_cancel (hqt.trans (hya.trans hpa.symm))) ▸ hRedAllowed hpRed
      · have hadj : triangularLatticeGraph.Adj p q :=
          e.map_rel_iff.mp (show triangularLatticeGraph.Adj (p + t) (q + t) by
            rw [hpa, hqt, Finset.mem_singleton.mp hyb]; exact hab)
        exact hBdy p hpRed q hadj hyS
    · have hpb' := Finset.mem_singleton.mp hpb
      rcases Finset.mem_insert.mp hyD with hya | hyb
      · have hadj : triangularLatticeGraph.Adj p q :=
          e.map_rel_iff.mp (show triangularLatticeGraph.Adj (p + t) (q + t) by
            rw [hpb', hqt, hya]; exact hab.symm)
        exact hBdy p hpRed q hadj hyS
      · exact (add_right_cancel (hqt.trans ((Finset.mem_singleton.mp hyb).trans hpb'.symm))) ▸
          hRedAllowed hpRed
  let P_res := restrictDistricting P K hKP
  let iso := reComMetagraphIso e.symm C_trans 2
  obtain ⟨Q_C, hR_C, hGoal_C⟩ := hGadget hRedC hCAllowed (iso P_res)
  obtain ⟨w_C, hw_C⟩ := exists_walk_length_le_of_reachable hCAllowed hR_C
  let Q_res := iso.symm Q_C
  let extHom := extendDistrictingHom K (P.1.supIndep.subset hKP)
    (fun h ↦ P.1.empty_notMem_parts (hKP h))
    (Finset.biUnion_subset.mpr fun _ hD ↦ P.1.le (hKP hD))
    (fun D hD ↦ P.2 D (hKP hD))
  have hleft : (extHom.comp iso.symm.toHom) (iso P_res) = P := by
    change extHom (iso.symm (iso P_res)) = P
    rw [iso.symm_apply_apply]
    exact extendDistricting_restrictDistricting P K hKP
  refine ⟨(extHom.comp iso.symm.toHom) Q_C,
    ⟨(w_C.map (extHom.comp iso.symm.toHom)).copy hleft rfl, ?_⟩,
    fun D hD ↦ Finset.mem_union_right _ (hFK hD), fun D hD ↦ ?_⟩
  · rw [Walk.length_copy, Walk.length_map]
    exact hw_C
  · obtain ⟨G₀, hG₀, rfl⟩ := Finset.mem_image.mp hD
    refine Finset.mem_union_left K ?_
    change translateDomino t G₀ ∈ (mapFinpartition e.symm.symm.toEquiv Q_C.1).parts
    rw [mem_mapFinpartition_parts]
    exact ⟨G₀, hGoal_C hG₀, by ext z; simp [translateDomino, e]⟩

/-! ### 2. Sliding the Inductive Gadget Down the Rightmost Two Columns -/

private def indGadgetStepBound : ℕ :=
  (inductiveGadgetAllowed.powersetCard 2).powerset.card

private def botGadgetStepBound : ℕ :=
  max (bot7FullAllowed.powersetCard 2).powerset.card
    (max (bot8FullAllowed.powersetCard 2).powerset.card
      (max (bot8ClipAllowed.powersetCard 2).powerset.card
        (bot9ClipAllowed.powersetCard 2).powerset.card))

private def remHeight (n : ℕ) : ℕ :=
  match n % 4 with
  | 3 => 7
  | 0 => 8
  | 2 => 8
  | _ => 9

private def topRightPairs (n j : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.range j).biUnion fun i ↦
    {{((n : ℤ) - 1, (n : ℤ) - 1 - 2 * i), ((n : ℤ) - 1, (n : ℤ) - 2 - 2 * i)},
     {((n : ℤ) - 2, (n : ℤ) - 2 - 2 * i), ((n : ℤ) - 2, (n : ℤ) - 3 - 2 * i)}}

private lemma mem_topRightPairs_biUnion {n j : ℕ} {z : ℤ × ℤ} :
    z ∈ (topRightPairs n j).biUnion id ↔
      ∃ i < j,
        (z.1 = (n : ℤ) - 1 ∧ (z.2 = (n : ℤ) - 1 - 2 * i ∨ z.2 = (n : ℤ) - 2 - 2 * i)) ∨
        (z.1 = (n : ℤ) - 2 ∧ (z.2 = (n : ℤ) - 2 - 2 * i ∨ z.2 = (n : ℤ) - 3 - 2 * i)) := by
  simp only [Finset.mem_biUnion, id_eq, topRightPairs, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨D, ⟨i, hi, rfl | rfl⟩, hz⟩ <;>
      { simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> first
          | exact ⟨i, hi, .inl ⟨rfl, by omega⟩⟩
          | exact ⟨i, hi, .inr ⟨rfl, by omega⟩⟩ }
  · rintro ⟨i, hi, ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩⟩
    · exact ⟨_, ⟨i, hi, .inl rfl⟩, Finset.mem_insert.mpr (.inl (Prod.ext hx hy))⟩
    · exact ⟨_, ⟨i, hi, .inl rfl⟩,
        Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Prod.ext hx hy)))⟩
    · exact ⟨_, ⟨i, hi, .inr rfl⟩, Finset.mem_insert.mpr (.inl (Prod.ext hx hy))⟩
    · exact ⟨_, ⟨i, hi, .inr rfl⟩,
        Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Prod.ext hx hy)))⟩

private lemma topRightPairs_succ (n j : ℕ) :
    topRightPairs n (j + 1) = topRightPairs n j ∪
      inductiveGadgetGoal.image
        (translateDomino ((n : ℤ) - 9, (n : ℤ) - 9 - 2 * (j : ℤ))) := by
  ext D
  simp only [topRightPairs, Finset.range_add_one, Finset.biUnion_insert, Finset.mem_union,
    Finset.mem_image, inductiveGadgetGoal_def, Finset.mem_insert, Finset.mem_singleton]
  have h1 : translateDomino ((n : ℤ) - 9, (n : ℤ) - 9 - 2 * (j : ℤ)) {(8, 8), (8, 7)} =
      {((n : ℤ) - 1, (n : ℤ) - 1 - 2 * j), ((n : ℤ) - 1, (n : ℤ) - 2 - 2 * j)} := by
    rw [translateDomino_pair]; simp only [Prod.mk_add_mk]
    rw [show (8 : ℤ) + ((n : ℤ) - 9) = (n : ℤ) - 1 by omega,
        show (8 : ℤ) + ((n : ℤ) - 9 - 2 * j) = (n : ℤ) - 1 - 2 * j by omega,
        show (7 : ℤ) + ((n : ℤ) - 9 - 2 * j) = (n : ℤ) - 2 - 2 * j by omega]
  have h2 : translateDomino ((n : ℤ) - 9, (n : ℤ) - 9 - 2 * (j : ℤ)) {(7, 7), (7, 6)} =
      {((n : ℤ) - 2, (n : ℤ) - 2 - 2 * j), ((n : ℤ) - 2, (n : ℤ) - 3 - 2 * j)} := by
    rw [translateDomino_pair]; simp only [Prod.mk_add_mk]
    rw [show (7 : ℤ) + ((n : ℤ) - 9) = (n : ℤ) - 2 by omega,
        show (7 : ℤ) + ((n : ℤ) - 9 - 2 * j) = (n : ℤ) - 2 - 2 * j by omega,
        show (6 : ℤ) + ((n : ℤ) - 9 - 2 * j) = (n : ℤ) - 3 - 2 * j by omega]
  constructor
  · rintro ((rfl | rfl) | h)
    · exact .inr ⟨{(8, 8), (8, 7)}, .inl rfl, h1⟩
    · exact .inr ⟨{(7, 7), (7, 6)}, .inr rfl, h2⟩
    · exact .inl h
  · rintro (h | ⟨_, rfl | rfl, rfl⟩)
    · exact .inr h
    · exact .inl (.inl h1)
    · exact .inl (.inr h2)

private lemma slide_right_two_columns {n : ℕ} (P : TDist (evenTriangle n)) :
    ∀ j ≤ (n - remHeight n) / 2,
      ∃ Q : TDist (evenTriangle n),
        (∃ w : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Walk P Q,
          w.length ≤ j * indGadgetStepBound) ∧
        topRightPairs n j ⊆ Q.1.parts := by
  intro j
  induction j with
  | zero => exact fun _ ↦ ⟨P, ⟨.nil, by simp⟩, by simp [topRightPairs]⟩
  | succ j ih =>
    intro hj
    obtain ⟨Q₁, ⟨w₁, hw₁⟩, htop₁⟩ := ih (Nat.le_of_succ_le hj)
    have hrem_ge : 7 ≤ remHeight n := by unfold remHeight; split <;> omega
    have hrem_clip : (n % 4 = 1 ∨ n % 4 = 2) → 8 ≤ remHeight n := by
      unfold remHeight; intro h; split <;> omega
    let t : ℤ × ℤ := ((n : ℤ) - 9, (n : ℤ) - 9 - 2 * (j : ℤ))
    have hRed_sub : ∀ p ∈ inductiveGadgetRed,
        p + t ∈ evenTriangle n \ (topRightPairs n j).biUnion id := by
      intro p hp
      rw [mem_inductiveGadgetRed] at hp
      rw [Finset.mem_sdiff, mem_evenTriangle, mem_topRightPairs_biUnion]
      refine ⟨⟨⟨by dsimp [t]; omega, by dsimp [t]; omega, by dsimp [t]; omega⟩, ?_⟩, ?_⟩
      · intro hclip heq
        have h8 := hrem_clip hclip
        have hy := congrArg Prod.snd heq; dsimp [t] at hy; omega
      · rintro ⟨i, hi, ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩⟩ <;> { dsimp [t] at hx hy; omega }
    have hBdy : ∀ p ∈ inductiveGadgetRed, ∀ q : ℤ × ℤ, triangularLatticeGraph.Adj p q →
        q + t ∈ evenTriangle n \ (topRightPairs n j).biUnion id → q ∈ inductiveGadgetAllowed := by
      intro p hp q hadj hqt
      rcases inductiveGadget_adj_mem hp hadj with hA | h9 | h89 | h78
      · exact hA
      · exfalso; have hmem := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1
        dsimp [t] at hmem; omega
      · exfalso
        by_cases hj0 : j = 0
        · have hmem := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1
          subst hj0; rw [h89] at hmem; dsimp [t] at hmem; omega
        · apply (Finset.mem_sdiff.mp hqt).2; rw [mem_topRightPairs_biUnion]
          refine ⟨j - 1, by omega, .inl ⟨?_, .inr ?_⟩⟩ <;> { rw [h89]; dsimp [t]; omega }
      · exfalso
        by_cases hj0 : j = 0
        · have hmem := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1
          subst hj0; rw [h78] at hmem; dsimp [t] at hmem; omega
        · apply (Finset.mem_sdiff.mp hqt).2; rw [mem_topRightPairs_biUnion]
          refine ⟨j - 1, by omega, .inr ⟨?_, .inr ?_⟩⟩ <;> { rw [h78]; dsimp [t]; omega }
    obtain ⟨Q₂, ⟨w₂, hw₂⟩, hfix₂, hgoal₂⟩ := apply_translated_gadget Q₁ (topRightPairs n j) htop₁
      inductiveGadgetRed_subset_allowed (fun hFC hCA P₀ ↦ inductiveGadget_reachable hFC hCA P₀)
      t hRed_sub hBdy
    refine ⟨Q₂, ⟨w₁.append w₂, ?_⟩, ?_⟩
    · rw [Walk.length_append]
      rw [Nat.add_one_mul]
      have hw₂' : w₂.length ≤ indGadgetStepBound := hw₂
      omega
    · rw [topRightPairs_succ]
      exact Finset.union_subset hfix₂ hgoal₂

/-! ### 3. Bottom-Corner Completion and Target-Part Coverage -/

private lemma topRight_mem_of_col_ge {n j : ℕ} {x y : ℤ} (hj : 0 < j)
    (h : (x = (n : ℤ) - 1 ∧ y = (n : ℤ) - 2 * (j : ℤ)) ∨
         (x = (n : ℤ) - 2 ∧ y = (n : ℤ) - 1 - 2 * (j : ℤ))) :
    (x, y) ∈ (topRightPairs n j).biUnion id := by
  rw [mem_topRightPairs_biUnion]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨j - 1, by omega, .inl ⟨hx, .inr (by omega)⟩⟩
  · exact ⟨j - 1, by omega, .inr ⟨hx, .inr (by omega)⟩⟩

private lemma rightTwoTarget_mem_top_or_bot {n : ℕ} (hn : 10 ≤ n) {D : Finset (ℤ × ℤ)}
    (hD : D ∈ rightTwoTargetParts n) :
    ∃ p ∈ evenTriangle n, D = targetDominoAt p ∧
      (p.1 = (n : ℤ) - 1 ∨ p.1 = (n : ℤ) - 2) := by
  rw [rightTwoTargetParts_def, Finset.mem_sdiff, targetTilingParts_def, targetTilingParts_def] at hD
  obtain ⟨hD1, hnot2⟩ := hD
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hD1
  have hq' := mem_evenTriangle.mp hq
  by_cases hq1 : q.1 = (n : ℤ) - 1 ∨ q.1 = (n : ℤ) - 2
  · exact ⟨q, hq, rfl, hq1⟩
  · by_cases hq_in2 : q ∈ evenTriangle (n - 2)
    · exact (hnot2 (Finset.mem_image_of_mem _ hq_in2)).elim
    · rw [mem_evenTriangle] at hq_in2
      have hclip2 : (n - 2) % 4 = 1 ∨ (n - 2) % 4 = 2 := by
        by_contra hc; apply hq_in2
        exact ⟨⟨hq'.1.1, hq'.1.2.1, by omega⟩, fun h ↦ (hc h).elim⟩
      have hq_corner : q = (((n - 2 : ℕ) : ℤ) - 1, 0) := by
        by_contra hne; apply hq_in2
        exact ⟨⟨hq'.1.1, hq'.1.2.1, by omega⟩, fun _ ↦ hne⟩
      have hq_coords : q.1 = (n : ℤ) - 3 ∧ q.2 = 0 := by
        rw [hq_corner]; exact ⟨by omega, rfl⟩
      have hdom_partner : targetDominoAt (targetPartner q) = targetDominoAt q := by
        rw [targetDominoAt_def, targetDominoAt_def,
          targetPartner_involutive ⟨hq'.1.1, hq'.1.2.1⟩, Finset.pair_comm]
      rcases (by omega : n % 4 = 3 ∨ n % 4 = 0) with hm3 | hm0
      · have hp_eq : targetPartner q = ((n : ℤ) - 2, 1) := by
          rw [targetPartner_def]
          split_ifs <;> exact Prod.ext (by omega) (by omega)
        refine ⟨((n : ℤ) - 2, 1), ?_, hp_eq ▸ hdom_partner.symm, .inr rfl⟩
        rw [mem_evenTriangle]; exact ⟨⟨by omega, by omega, by omega⟩, fun h ↦ by omega⟩
      · have hp_eq : targetPartner q = ((n : ℤ) - 2, 0) := by
          rw [targetPartner_def]
          split_ifs <;> exact Prod.ext (by omega) (by omega)
        refine ⟨((n : ℤ) - 2, 0), ?_, hp_eq ▸ hdom_partner.symm, .inr rfl⟩
        rw [mem_evenTriangle]; exact ⟨⟨by omega, by omega, by omega⟩, fun h ↦ by omega⟩

private lemma targetDominoAt_mem_topRightPairs {n j : ℕ} {x y : ℤ} (hy2 : 2 ≤ y)
    (hcol : (x = (n : ℤ) - 1 ∧ (n : ℤ) - 2 * j ≤ y ∧ y ≤ (n : ℤ) - 1) ∨
            (x = (n : ℤ) - 2 ∧ (n : ℤ) - 1 - 2 * j ≤ y ∧ y ≤ (n : ℤ) - 2)) :
    targetDominoAt (x, y) ∈ topRightPairs n j := by
  rw [targetDominoAt_def, targetPartner_def]
  have hcond : 0 ≤ y ∧ y ≤ x := by rcases hcol with h | h <;> omega
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
  split_ifs with g1 g2 g3 g4 g5
  · omega
  · omega
  · omega
  · omega
  · rw [topRightPairs, Finset.mem_biUnion]
    rcases hcol with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
    · refine ⟨(((n : ℤ) - 1 - y) / 2).toNat, Finset.mem_range.mpr (by omega),
        Finset.mem_insert.mpr (.inl ?_)⟩
      congr 1
      · exact Prod.ext rfl (by dsimp only; omega)
      · congr 1; exact Prod.ext rfl (by dsimp only; omega)
    · refine ⟨(((n : ℤ) - 2 - y) / 2).toNat, Finset.mem_range.mpr (by omega),
        Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr ?_))⟩
      congr 1
      · exact Prod.ext rfl (by dsimp only; omega)
      · congr 1; exact Prod.ext rfl (by dsimp only; omega)
  · rw [Finset.pair_comm, topRightPairs, Finset.mem_biUnion]
    rcases hcol with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
    · refine ⟨(((n : ℤ) - 1 - (y + 1)) / 2).toNat, Finset.mem_range.mpr (by omega),
        Finset.mem_insert.mpr (.inl ?_)⟩
      congr 1
      · exact Prod.ext rfl (by dsimp only; omega)
      · congr 1; exact Prod.ext rfl (by dsimp only; omega)
    · refine ⟨(((n : ℤ) - 2 - (y + 1)) / 2).toNat, Finset.mem_range.mpr (by omega),
        Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr ?_))⟩
      congr 1
      · exact Prod.ext rfl (by dsimp only; omega)
      · congr 1; exact Prod.ext rfl (by dsimp only; omega)

private lemma forced_corner_mod0 {n : ℕ} (hn : 10 ≤ n) (hm0 : n % 4 = 0)
    {Q : TDist (evenTriangle n)}
    (h1 : ({((n : ℤ) - 1, 1), ((n : ℤ) - 1, 0)} : Finset (ℤ × ℤ)) ∈ Q.1.parts)
    (h2 : ({((n : ℤ) - 2, 2), ((n : ℤ) - 2, 1)} : Finset (ℤ × ℤ)) ∈ Q.1.parts) :
    ({((n : ℤ) - 2, 0), ((n : ℤ) - 3, 0)} : Finset (ℤ × ℤ)) ∈ Q.1.parts := by
  have hp_mem : ((n : ℤ) - 2, 0) ∈ evenTriangle n := by
    rw [mem_evenTriangle]; exact ⟨⟨by omega, by omega, by omega⟩, fun h ↦ by omega⟩
  obtain ⟨D, hDP, hpD⟩ := Q.1.exists_mem hp_mem
  obtain ⟨a, b, hadj, rfl⟩ := isDistricting_two_iff.mp Q.2 D hDP
  have hpartner : ∃ w : ℤ × ℤ, ({a, b} : Finset (ℤ × ℤ)) = {((n : ℤ) - 2, 0), w} ∧
      triangularLatticeGraph.Adj ((n : ℤ) - 2, 0) w := by
    rcases Finset.mem_insert.mp hpD with hpa | hpb
    · exact ⟨b, by rw [hpa], hpa ▸ hadj⟩
    · exact ⟨a, by rw [Finset.mem_singleton.mp hpb, Finset.pair_comm],
        (Finset.mem_singleton.mp hpb) ▸ hadj.symm⟩
  obtain ⟨w, hDw, hadjw⟩ := hpartner
  rw [hDw] at hDP
  have hw_mem : w ∈ evenTriangle n :=
    Q.1.le hDP (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have hw_nb := mem_triangularNeighbors.mpr hadjw
  rw [triangularNeighbors_def] at hw_nb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_nb
  have hne1 : ({((n : ℤ) - 2, 0), w} : Finset (ℤ × ℤ)) ≠
      {((n : ℤ) - 1, 1), ((n : ℤ) - 1, 0)} := by
    intro heq
    have hm : ((n : ℤ) - 2, 0) ∈ ({((n : ℤ) - 1, 1), ((n : ℤ) - 1, 0)} : Finset (ℤ × ℤ)) :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; omega
  have hne2 : ({((n : ℤ) - 2, 0), w} : Finset (ℤ × ℤ)) ≠
      {((n : ℤ) - 2, 2), ((n : ℤ) - 2, 1)} := by
    intro heq
    have hm : ((n : ℤ) - 2, 0) ∈ ({((n : ℤ) - 2, 2), ((n : ℤ) - 2, 1)} : Finset (ℤ × ℤ)) :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; omega
  have hdisj1 := Finset.disjoint_left.mp (Q.1.disjoint hDP h1 hne1)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have hdisj2 := Finset.disjoint_left.mp (Q.1.disjoint hDP h2 hne2)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have hw_eq : w = ((n : ℤ) - 3, 0) := by
    rcases hw_nb with h | h | h | h | h | h
    · exfalso; apply hdisj1; rw [h]
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Prod.ext (by omega) rfl)))
    · rw [h]; exact Prod.ext (by omega) rfl
    · exfalso; apply hdisj2; rw [h]
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Prod.ext rfl (by omega))))
    · exfalso; have := (mem_evenTriangle.mp hw_mem).1; rw [h] at this; dsimp at this; omega
    · exfalso; apply hdisj1; rw [h]
      exact Finset.mem_insert.mpr (.inl (Prod.ext (by omega) (by omega)))
    · exfalso; have := (mem_evenTriangle.mp hw_mem).1; rw [h] at this; dsimp at this; omega
  rwa [hw_eq] at hDP

private lemma mem_translated_goal_of_mem {t : ℤ × ℤ} {G₀ : Finset (Finset (ℤ × ℤ))}
    {a b : ℤ × ℤ} (h : ({a, b} : Finset (ℤ × ℤ)) ∈ G₀) :
    ({a + t, b + t} : Finset (ℤ × ℤ)) ∈ G₀.image (translateDomino t) := by
  rw [← translateDomino_pair]
  exact Finset.mem_image_of_mem _ h

private lemma targetDominoAt_mem_of_goal {t : ℤ × ℤ} {G₀ S : Finset (Finset (ℤ × ℤ))}
    (hG : G₀.image (translateDomino t) ⊆ S) {p a b : ℤ × ℤ}
    (hab : ({a, b} : Finset (ℤ × ℤ)) ∈ G₀)
    (heq : targetDominoAt p = {a + t, b + t}) :
    targetDominoAt p ∈ S :=
  heq ▸ hG (mem_translated_goal_of_mem hab)

private lemma targetDominoAt_mem_of_trans_eq {t : ℤ × ℤ} {G₀ S : Finset (Finset (ℤ × ℤ))}
    (hG : G₀.image (translateDomino t) ⊆ S) {p a b : ℤ × ℤ}
    (hab : ({a, b} : Finset (ℤ × ℤ)) ∈ G₀)
    (heq : ({p, targetPartner p} : Finset (ℤ × ℤ)) = {a + t, b + t}) :
    targetDominoAt p ∈ S :=
  targetDominoAt_mem_of_goal hG hab (by rwa [targetDominoAt_def])

private lemma targetPartner_eq_nested {x y : ℤ} (hxy : 0 ≤ y ∧ y ≤ x) :
    targetPartner (x, y) =
      if y = 0 then
        if x % 4 = 0 then (x + 1, 1)
        else if x % 4 = 1 then (x + 1, 0)
        else if x % 4 = 2 then (x - 1, 0)
        else if (x - y) % 2 = 0 then (x, y - 1)
        else (x, y + 1)
      else if y = 1 then
        if x % 4 = 1 then (x - 1, 0)
        else if (x - y) % 2 = 0 then (x, y - 1)
        else (x, y + 1)
      else if (x - y) % 2 = 0 then (x, y - 1)
      else (x, y + 1) := by
  rw [targetPartner_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun hc ↦ (hc hxy).elim]
  by_cases hy0 : y = 0
  · subst hy0; simp only [↓reduceIte, true_and, zero_ne_one, false_and]
  · by_cases hy1 : y = 1
    · subst hy1; simp only [↓reduceIte, one_ne_zero, false_and, true_and]
    · simp only [hy0, hy1, ↓reduceIte, false_and]

private lemma eq_pair_of_targetPartner {x y a1 a2 b1 b2 tx ty : ℤ}
    (hxy : 0 ≤ y ∧ y ≤ x)
    (h : let q := if y = 0 then
                    if x % 4 = 0 then (x + 1, 1)
                    else if x % 4 = 1 then (x + 1, 0)
                    else if x % 4 = 2 then (x - 1, 0)
                    else if (x - y) % 2 = 0 then (x, y - 1)
                    else (x, y + 1)
                  else if y = 1 then
                    if x % 4 = 1 then (x - 1, 0)
                    else if (x - y) % 2 = 0 then (x, y - 1)
                    else (x, y + 1)
                  else if (x - y) % 2 = 0 then (x, y - 1)
                  else (x, y + 1)
         ((x = a1 + tx ∧ y = a2 + ty) ∧ (q.1 = b1 + tx ∧ q.2 = b2 + ty)) ∨
         ((x = b1 + tx ∧ y = b2 + ty) ∧ (q.1 = a1 + tx ∧ q.2 = a2 + ty))) :
    ({(x, y), targetPartner (x, y)} : Finset (ℤ × ℤ)) =
      {(a1, a2) + (tx, ty), (b1, b2) + (tx, ty)} := by
  rw [targetPartner_eq_nested hxy]
  rcases h with ⟨⟨hx, hy⟩, ⟨hq1, hq2⟩⟩ | ⟨⟨hx, hy⟩, ⟨hq1, hq2⟩⟩
  · congr 1
    · exact Prod.ext hx hy
    · congr 1; exact Prod.ext hq1 hq2
  · rw [Finset.pair_comm]
    congr 1
    · exact Prod.ext hq1 hq2
    · congr 1; exact Prod.ext hx hy

private lemma bot7Full_le_botGadgetStepBound :
    (bot7FullAllowed.powersetCard 2).powerset.card ≤ botGadgetStepBound :=
  le_max_left _ _

private lemma bot8Full_le_botGadgetStepBound :
    (bot8FullAllowed.powersetCard 2).powerset.card ≤ botGadgetStepBound :=
  le_trans (le_max_left _ _) (le_max_right _ _)

private lemma bot8Clip_le_botGadgetStepBound :
    (bot8ClipAllowed.powersetCard 2).powerset.card ≤ botGadgetStepBound :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)

private lemma bot9Clip_le_botGadgetStepBound :
    (bot9ClipAllowed.powersetCard 2).powerset.card ≤ botGadgetStepBound :=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

private lemma reach_rightTwoTarget_mod3 {n : ℕ} (hn : 10 ≤ n) (hm3 : n % 4 = 3)
    (P : TDist (evenTriangle n)) :
    ∃ Q : TDist (evenTriangle n),
      (∃ w : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Walk P Q,
        w.length ≤ ((n - remHeight n) / 2) * indGadgetStepBound + botGadgetStepBound) ∧
      rightTwoTargetParts n ⊆ Q.1.parts := by
  let j := (n - remHeight n) / 2
  have hrem : remHeight n = 7 := by simp [remHeight, hm3]
  have hj_eq : 2 * j = n - 7 := by dsimp [j]; rw [hrem]; omega
  obtain ⟨Q₁, ⟨w₁, hw₁⟩, htop₁⟩ := slide_right_two_columns P j (le_refl j)
  let t : ℤ × ℤ := ((n : ℤ) - 7, 0)
  obtain ⟨Q₂, ⟨w₂, hw₂⟩, hfix₂, hgoal₂⟩ := apply_translated_gadget Q₁ (topRightPairs n j) htop₁
    bot7FullRed_subset_allowed (fun hFC hCA P₀ ↦ bot7Full_reachable hFC hCA P₀) t
    (fun p hp ↦ by
      rw [mem_bot7FullRed] at hp
      rw [Finset.mem_sdiff, mem_evenTriangle, mem_topRightPairs_biUnion]
      refine ⟨⟨⟨by dsimp [t]; omega, by dsimp [t]; omega, by dsimp [t]; omega⟩,
        fun h ↦ by omega⟩, ?_⟩
      rintro ⟨i, hi, ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩⟩ <;> { dsimp [t] at hx hy; omega })
    (fun p hp q hadj hqt ↦ by
      rcases bot7Full_adj_mem hp hadj with hA | h7 | hm1' | h67 | h56
      · exact hA
      · exfalso
        have := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1; dsimp [t] at this; omega
      · exfalso
        have := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1; dsimp [t] at this; omega
      · exfalso; apply (Finset.mem_sdiff.mp hqt).2; rw [h67]
        exact topRight_mem_of_col_ge (by omega) (.inl ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩)
      · exfalso; apply (Finset.mem_sdiff.mp hqt).2; rw [h56]
        exact topRight_mem_of_col_ge (by omega) (.inr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩))
  refine ⟨Q₂, ⟨w₁.append w₂, ?_⟩, fun D hD ↦ ?_⟩
  · rw [Walk.length_append]
    exact Nat.add_le_add hw₁ (hw₂.trans bot7Full_le_botGadgetStepBound)
  obtain ⟨⟨x, y⟩, hp_mem, rfl, hx⟩ := rightTwoTarget_mem_top_or_bot hn hD
  have hp_c := (mem_evenTriangle.mp hp_mem).1; dsimp only at hp_c hx
  rcases hx with rfl | rfl
  · by_cases hy7 : 7 ≤ y
    · exact hfix₂ (targetDominoAt_mem_topRightPairs (by omega) (.inl ⟨rfl, by omega, by omega⟩))
    · rcases (by omega : y = 0 ∨ (y = 1 ∨ y = 2) ∨ (y = 3 ∨ y = 4) ∨ (y = 5 ∨ y = 6)) with
        rfl | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 0)) (b := (5, 0))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 2)) (b := (6, 1))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 2)) (b := (6, 1))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 4)) (b := (6, 3))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 4)) (b := (6, 3))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 6)) (b := (6, 5))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 6)) (b := (6, 5))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
  · by_cases hy6 : 6 ≤ y
    · exact hfix₂ (targetDominoAt_mem_topRightPairs (by omega) (.inr ⟨rfl, by omega, by omega⟩))
    · rcases (by omega : y = 0 ∨ y = 1 ∨ (y = 2 ∨ y = 3) ∨ (y = 4 ∨ y = 5)) with
        rfl | rfl | (rfl | rfl) | (rfl | rfl)
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 0)) (b := (5, 0))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (5, 1)) (b := (4, 0))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (5, 3)) (b := (5, 2))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (5, 3)) (b := (5, 2))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (5, 5)) (b := (5, 4))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (5, 5)) (b := (5, 4))
          (by simp [bot7FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))

private lemma reach_rightTwoTarget_mod0 {n : ℕ} (hn : 10 ≤ n) (hm0 : n % 4 = 0)
    (P : TDist (evenTriangle n)) :
    ∃ Q : TDist (evenTriangle n),
      (∃ w : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Walk P Q,
        w.length ≤ ((n - remHeight n) / 2) * indGadgetStepBound + botGadgetStepBound) ∧
      rightTwoTargetParts n ⊆ Q.1.parts := by
  let j := (n - remHeight n) / 2
  have hrem : remHeight n = 8 := by simp [remHeight, hm0]
  have hj_eq : 2 * j = n - 8 := by dsimp [j]; rw [hrem]; omega
  obtain ⟨Q₁, ⟨w₁, hw₁⟩, htop₁⟩ := slide_right_two_columns P j (le_refl j)
  let t : ℤ × ℤ := ((n : ℤ) - 8, 0)
  obtain ⟨Q₂, ⟨w₂, hw₂⟩, hfix₂, hgoal₂⟩ := apply_translated_gadget Q₁ (topRightPairs n j) htop₁
    bot8FullRed_subset_allowed (fun hFC hCA P₀ ↦ bot8Full_reachable hFC hCA P₀) t
    (fun p hp ↦ by
      rw [mem_bot8FullRed] at hp
      rw [Finset.mem_sdiff, mem_evenTriangle, mem_topRightPairs_biUnion]
      refine ⟨⟨⟨by dsimp [t]; omega, by dsimp [t]; omega, by dsimp [t]; omega⟩,
        fun h ↦ by omega⟩, ?_⟩
      rintro ⟨i, hi, ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩⟩ <;> { dsimp [t] at hx hy; omega })
    (fun p hp q hadj hqt ↦ by
      rcases bot8Full_adj_mem hp hadj with hA | h8 | hm1' | h78 | h67
      · exact hA
      · exfalso
        have := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1; dsimp [t] at this; omega
      · exfalso
        have := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1; dsimp [t] at this; omega
      · exfalso; apply (Finset.mem_sdiff.mp hqt).2; rw [h78]
        exact topRight_mem_of_col_ge (by omega) (.inl ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩)
      · exfalso; apply (Finset.mem_sdiff.mp hqt).2; rw [h67]
        exact topRight_mem_of_col_ge (by omega) (.inr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩))
  have hforced : ({((n : ℤ) - 2, 0), ((n : ℤ) - 3, 0)} : Finset (ℤ × ℤ)) ∈ Q₂.1.parts :=
    forced_corner_mod0 hn hm0
      (by
        have h := hgoal₂ (mem_translated_goal_of_mem (t := t) (a := (7, 1)) (b := (7, 0))
          (by simp [bot8FullGoal_def]))
        have heq : ({(7, 1) + t, (7, 0) + t} : Finset (ℤ × ℤ)) =
            {((n : ℤ) - 1, 1), ((n : ℤ) - 1, 0)} := by
          congr 1
          · exact Prod.ext (by dsimp [t]; omega) (by dsimp [t])
          · congr 1; exact Prod.ext (by dsimp [t]; omega) (by dsimp [t])
        rwa [heq] at h)
      (by
        have h := hgoal₂ (mem_translated_goal_of_mem (t := t) (a := (6, 2)) (b := (6, 1))
          (by simp [bot8FullGoal_def]))
        have heq : ({(6, 2) + t, (6, 1) + t} : Finset (ℤ × ℤ)) =
            {((n : ℤ) - 2, 2), ((n : ℤ) - 2, 1)} := by
          congr 1
          · exact Prod.ext (by dsimp [t]; omega) (by dsimp [t])
          · congr 1; exact Prod.ext (by dsimp [t]; omega) (by dsimp [t])
        rwa [heq] at h)
  refine ⟨Q₂, ⟨w₁.append w₂, ?_⟩, fun D hD ↦ ?_⟩
  · rw [Walk.length_append]
    exact Nat.add_le_add hw₁ (hw₂.trans bot8Full_le_botGadgetStepBound)
  obtain ⟨⟨x, y⟩, hp_mem, rfl, hx⟩ := rightTwoTarget_mem_top_or_bot hn hD
  have hp_c := (mem_evenTriangle.mp hp_mem).1; dsimp only at hp_c hx
  rcases hx with rfl | rfl
  · by_cases hy8 : 8 ≤ y
    · exact hfix₂ (targetDominoAt_mem_topRightPairs (by omega) (.inl ⟨rfl, by omega, by omega⟩))
    · rcases (by omega : (y = 0 ∨ y = 1) ∨ (y = 2 ∨ y = 3) ∨ (y = 4 ∨ y = 5) ∨ (y = 6 ∨ y = 7)) with
        h | h | h | h
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 1)) (b := (7, 0))
            (by simp [bot8FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 3)) (b := (7, 2))
            (by simp [bot8FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 5)) (b := (7, 4))
            (by simp [bot8FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 7)) (b := (7, 6))
            (by simp [bot8FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
  · by_cases hy7 : 7 ≤ y
    · exact hfix₂ (targetDominoAt_mem_topRightPairs (by omega) (.inr ⟨rfl, by omega, by omega⟩))
    · rcases (by omega : y = 0 ∨ (y = 1 ∨ y = 2) ∨ (y = 3 ∨ y = 4) ∨ (y = 5 ∨ y = 6)) with
        rfl | h | h | h
      · have heq : targetDominoAt ((n : ℤ) - 2, 0) = {((n : ℤ) - 2, 0), ((n : ℤ) - 3, 0)} := by
          rw [targetDominoAt_def, targetPartner_eq_nested ⟨by omega, by omega⟩]
          rw [ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim,
              ite_eq_right_iff.mpr fun hc ↦ by omega,
              ite_eq_right_iff.mpr fun hc ↦ by omega,
              ite_eq_left_iff.mpr fun hc ↦ (hc (by omega)).elim]
          rw [show (n : ℤ) - 2 - 1 = (n : ℤ) - 3 by omega]
        exact heq ▸ hforced
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 2)) (b := (6, 1))
            (by simp [bot8FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 4)) (b := (6, 3))
            (by simp [bot8FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 6)) (b := (6, 5))
            (by simp [bot8FullGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))

private lemma reach_rightTwoTarget_mod2 {n : ℕ} (hn : 10 ≤ n) (hm2 : n % 4 = 2)
    (P : TDist (evenTriangle n)) :
    ∃ Q : TDist (evenTriangle n),
      (∃ w : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Walk P Q,
        w.length ≤ ((n - remHeight n) / 2) * indGadgetStepBound + botGadgetStepBound) ∧
      rightTwoTargetParts n ⊆ Q.1.parts := by
  let j := (n - remHeight n) / 2
  have hrem : remHeight n = 8 := by simp [remHeight, hm2]
  have hj_eq : 2 * j = n - 8 := by dsimp [j]; rw [hrem]; omega
  obtain ⟨Q₁, ⟨w₁, hw₁⟩, htop₁⟩ := slide_right_two_columns P j (le_refl j)
  let t : ℤ × ℤ := ((n : ℤ) - 8, 0)
  obtain ⟨Q₂, ⟨w₂, hw₂⟩, hfix₂, hgoal₂⟩ := apply_translated_gadget Q₁ (topRightPairs n j) htop₁
    bot8ClipRed_subset_allowed (fun hFC hCA P₀ ↦ bot8Clip_reachable hFC hCA P₀) t
    (fun p hp ↦ by
      rw [mem_bot8ClipRed] at hp
      rw [Finset.mem_sdiff, mem_evenTriangle, mem_topRightPairs_biUnion]
      refine ⟨⟨⟨by dsimp [t]; omega, by dsimp [t]; omega, by dsimp [t]; omega⟩,
        fun _ heq ↦ hp.2 (Prod.ext (by have := congrArg Prod.fst heq; dsimp [t] at this; omega)
          (by have := congrArg Prod.snd heq; dsimp [t] at this; omega))⟩, ?_⟩
      rintro ⟨i, hi, ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩⟩ <;> { dsimp [t] at hx hy; omega })
    (fun p hp q hadj hqt ↦ by
      rcases bot8Clip_adj_mem hp hadj with hA | h8 | hm1' | h70 | h78 | h67
      · exact hA
      · exfalso
        have := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1; dsimp [t] at this; omega
      · exfalso
        have := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1; dsimp [t] at this; omega
      · exfalso; apply (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).2 (.inr hm2)
        rw [h70]; exact Prod.ext (by dsimp [t]; omega) (by dsimp [t])
      · exfalso; apply (Finset.mem_sdiff.mp hqt).2; rw [h78]
        exact topRight_mem_of_col_ge (by omega) (.inl ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩)
      · exfalso; apply (Finset.mem_sdiff.mp hqt).2; rw [h67]
        exact topRight_mem_of_col_ge (by omega) (.inr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩))
  refine ⟨Q₂, ⟨w₁.append w₂, ?_⟩, fun D hD ↦ ?_⟩
  · rw [Walk.length_append]
    exact Nat.add_le_add hw₁ (hw₂.trans bot8Clip_le_botGadgetStepBound)
  obtain ⟨⟨x, y⟩, hp_mem, rfl, hx⟩ := rightTwoTarget_mem_top_or_bot hn hD
  have hp_c := mem_evenTriangle.mp hp_mem; dsimp only at hp_c hx
  rcases hx with rfl | rfl
  · have hy_ne0 : y ≠ 0 := fun h0 ↦ hp_c.2 (.inr hm2) (Prod.ext rfl h0)
    by_cases hy8 : 8 ≤ y
    · exact hfix₂ (targetDominoAt_mem_topRightPairs (by omega) (.inl ⟨rfl, by omega, by omega⟩))
    · rcases (by omega : y = 1 ∨ (y = 2 ∨ y = 3) ∨ (y = 4 ∨ y = 5) ∨ (y = 6 ∨ y = 7)) with
        rfl | h | h | h
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 1)) (b := (6, 0))
          (by simp [bot8ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 3)) (b := (7, 2))
            (by simp [bot8ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 5)) (b := (7, 4))
            (by simp [bot8ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 7)) (b := (7, 6))
            (by simp [bot8ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
  · by_cases hy7 : 7 ≤ y
    · exact hfix₂ (targetDominoAt_mem_topRightPairs (by omega) (.inr ⟨rfl, by omega, by omega⟩))
    · rcases (by omega : y = 0 ∨ (y = 1 ∨ y = 2) ∨ (y = 3 ∨ y = 4) ∨ (y = 5 ∨ y = 6)) with
        rfl | h | h | h
      · exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 1)) (b := (6, 0))
          (by simp [bot8ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
            dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 2)) (b := (6, 1))
            (by simp [bot8ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 4)) (b := (6, 3))
            (by simp [bot8ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (6, 6)) (b := (6, 5))
            (by simp [bot8ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))

private lemma reach_rightTwoTarget_mod1 {n : ℕ} (hn : 10 ≤ n) (hm1 : n % 4 = 1)
    (P : TDist (evenTriangle n)) :
    ∃ Q : TDist (evenTriangle n),
      (∃ w : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Walk P Q,
        w.length ≤ ((n - remHeight n) / 2) * indGadgetStepBound + botGadgetStepBound) ∧
      rightTwoTargetParts n ⊆ Q.1.parts := by
  let j := (n - remHeight n) / 2
  have hrem : remHeight n = 9 := by simp [remHeight, hm1]
  have hj_eq : 2 * j = n - 9 := by dsimp [j]; rw [hrem]; omega
  obtain ⟨Q₁, ⟨w₁, hw₁⟩, htop₁⟩ := slide_right_two_columns P j (le_refl j)
  let t : ℤ × ℤ := ((n : ℤ) - 9, 0)
  obtain ⟨Q₂, ⟨w₂, hw₂⟩, hfix₂, hgoal₂⟩ := apply_translated_gadget Q₁ (topRightPairs n j) htop₁
    bot9ClipRed_subset_allowed (fun hFC hCA P₀ ↦ bot9Clip_reachable hFC hCA P₀) t
    (fun p hp ↦ by
      rw [mem_bot9ClipRed] at hp
      rw [Finset.mem_sdiff, mem_evenTriangle, mem_topRightPairs_biUnion]
      refine ⟨⟨⟨by dsimp [t]; omega, by dsimp [t]; omega, by dsimp [t]; omega⟩,
        fun _ heq ↦ hp.2 (Prod.ext (by have := congrArg Prod.fst heq; dsimp [t] at this; omega)
          (by have := congrArg Prod.snd heq; dsimp [t] at this; omega))⟩, ?_⟩
      rintro ⟨i, hi, ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩⟩ <;> { dsimp [t] at hx hy; omega })
    (fun p hp q hadj hqt ↦ by
      rcases bot9Clip_adj_mem hp hadj with hA | h9 | hm1' | h80 | h89 | h78
      · exact hA
      · exfalso
        have := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1; dsimp [t] at this; omega
      · exfalso
        have := (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).1; dsimp [t] at this; omega
      · exfalso; apply (mem_evenTriangle.mp (Finset.mem_sdiff.mp hqt).1).2 (.inl hm1)
        rw [h80]; exact Prod.ext (by dsimp [t]; omega) (by dsimp [t])
      · exfalso; apply (Finset.mem_sdiff.mp hqt).2; rw [h89]
        exact topRight_mem_of_col_ge (by omega) (.inl ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩)
      · exfalso; apply (Finset.mem_sdiff.mp hqt).2; rw [h78]
        exact topRight_mem_of_col_ge (by omega) (.inr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩))
  refine ⟨Q₂, ⟨w₁.append w₂, ?_⟩, fun D hD ↦ ?_⟩
  · rw [Walk.length_append]
    exact Nat.add_le_add hw₁ (hw₂.trans bot9Clip_le_botGadgetStepBound)
  obtain ⟨⟨x, y⟩, hp_mem, rfl, hx⟩ := rightTwoTarget_mem_top_or_bot hn hD
  have hp_c := mem_evenTriangle.mp hp_mem; dsimp only at hp_c hx
  rcases hx with rfl | rfl
  · have hy_ne0 : y ≠ 0 := fun h0 ↦ hp_c.2 (.inl hm1) (Prod.ext rfl h0)
    by_cases hy9 : 9 ≤ y
    · exact hfix₂ (targetDominoAt_mem_topRightPairs (by omega) (.inl ⟨rfl, by omega, by omega⟩))
    · rcases (by omega : (y = 1 ∨ y = 2) ∨ (y = 3 ∨ y = 4) ∨ (y = 5 ∨ y = 6) ∨ (y = 7 ∨ y = 8)) with
        h | h | h | h
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (8, 2)) (b := (8, 1))
            (by simp [bot9ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (8, 4)) (b := (8, 3))
            (by simp [bot9ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (8, 6)) (b := (8, 5))
            (by simp [bot9ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (8, 8)) (b := (8, 7))
            (by simp [bot9ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
  · by_cases hy8 : 8 ≤ y
    · exact hfix₂ (targetDominoAt_mem_topRightPairs (by omega) (.inr ⟨rfl, by omega, by omega⟩))
    · rcases (by omega : (y = 0 ∨ y = 1) ∨ (y = 2 ∨ y = 3) ∨ (y = 4 ∨ y = 5) ∨ (y = 6 ∨ y = 7)) with
        h | h | h | h
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 1)) (b := (7, 0))
            (by simp [bot9ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 3)) (b := (7, 2))
            (by simp [bot9ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 5)) (b := (7, 4))
            (by simp [bot9ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))
      · rcases h with rfl | rfl <;>
          exact targetDominoAt_mem_of_trans_eq hgoal₂ (a := (7, 7)) (b := (7, 6))
            (by simp [bot9ClipGoal_def]) (eq_pair_of_targetPartner ⟨by omega, by omega⟩ (by
              dsimp only; split_ifs <;> (dsimp only; omega)))

private lemma reach_rightTwoTarget {n : ℕ} (hn : 10 ≤ n) (P : TDist (evenTriangle n)) :
    ∃ Q : TDist (evenTriangle n),
      (∃ w : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Walk P Q,
        w.length ≤ (indGadgetStepBound + botGadgetStepBound) * n) ∧
      rightTwoTargetParts n ⊆ Q.1.parts := by
  have hle : ((n - remHeight n) / 2) * indGadgetStepBound + botGadgetStepBound ≤
      (indGadgetStepBound + botGadgetStepBound) * n := by
    have h1 : (n - remHeight n) / 2 ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have h2 : ((n - remHeight n) / 2) * indGadgetStepBound ≤ n * indGadgetStepBound :=
      Nat.mul_le_mul_right _ h1
    have h3 : botGadgetStepBound ≤ n * botGadgetStepBound := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.add_mul, Nat.mul_comm indGadgetStepBound n, Nat.mul_comm botGadgetStepBound n]
    exact Nat.add_le_add h2 h3
  rcases (by omega : n % 4 = 3 ∨ n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 1) with h3 | h0 | h2 | h1
  · obtain ⟨Q, ⟨w, hw⟩, hsub⟩ := reach_rightTwoTarget_mod3 hn h3 P
    exact ⟨Q, ⟨w, hw.trans hle⟩, hsub⟩
  · obtain ⟨Q, ⟨w, hw⟩, hsub⟩ := reach_rightTwoTarget_mod0 hn h0 P
    exact ⟨Q, ⟨w, hw.trans hle⟩, hsub⟩
  · obtain ⟨Q, ⟨w, hw⟩, hsub⟩ := reach_rightTwoTarget_mod2 hn h2 P
    exact ⟨Q, ⟨w, hw.trans hle⟩, hsub⟩
  · obtain ⟨Q, ⟨w, hw⟩, hsub⟩ := reach_rightTwoTarget_mod1 hn h1 P
    exact ⟨Q, ⟨w, hw.trans hle⟩, hsub⟩

/-! ### 4. Theorem 1: Connectivity and `Θ(n^2)` Diameter for Even Triangles -/

private def baseStepBound : ℕ :=
  ((fullTriangle 9).powersetCard 2).powerset.card

private def colStepBound : ℕ :=
  indGadgetStepBound + botGadgetStepBound

private lemma evenTriangle_subset_fullTriangle_nine {m : ℕ} (hm : m < 10) :
    evenTriangle m ⊆ fullTriangle 9 := by
  intro ⟨x, y⟩ hp
  rw [mem_evenTriangle] at hp
  rw [mem_fullTriangle]
  omega

private lemma exists_walk_insert_fixed_parts {R S : Finset (ℤ × ℤ)}
    (F : Finset (Finset (ℤ × ℤ))) (hS : R \ F.biUnion id = S)
    {P₁ P₂ : TDist R} (h₁ : F ⊆ P₁.1.parts) (h₂ : F ⊆ P₂.1.parts)
    {Q₂ : TDist S} (hQ₂ : Q₂.1.parts = P₂.1.parts \ F) {N : ℕ}
    (hwalk : ∀ Q₁ : TDist S, ∃ w : (triangularLatticeGraph.reComMetagraph S 2).Walk Q₁ Q₂,
      w.length ≤ N) :
    ∃ w : (triangularLatticeGraph.reComMetagraph R 2).Walk P₁ P₂, w.length ≤ N := by
  subst hS
  let Q₁ : TDist (R \ F.biUnion id) := restrictDistricting P₁ F h₁
  obtain ⟨w, hw⟩ := hwalk Q₁
  have hdisj : F.SupIndep id := P₁.1.supIndep.subset h₁
  have hbot : ∅ ∉ F := fun h ↦ P₁.1.empty_notMem_parts (h₁ h)
  have hsub : F.biUnion id ⊆ R := Finset.biUnion_subset.mpr fun _ hD ↦ P₁.1.le (h₁ hD)
  have hF : ∀ D ∈ F,
      (triangularLatticeGraph.induce (D : Set (ℤ × ℤ))).Connected ∧ D.card = 2 :=
    fun D hD ↦ P₁.2 D (h₁ hD)
  let extHom := extendDistrictingHom F hdisj hbot hsub hF
  have hleft : extHom Q₁ = P₁ := extendDistricting_restrictDistricting P₁ F h₁
  have hright : extHom Q₂ = P₂ := by
    apply Subtype.ext
    apply Finpartition.ext
    rw [show (extHom Q₂).1.parts = Q₂.1.parts ∪ F from
      extendDistricting_parts F hdisj hbot hsub hF Q₂,
      hQ₂, Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr h₂]
  exact ⟨(w.map extHom).copy hleft hright, by simpa using hw⟩

private lemma exists_walk_to_targetTiling :
    ∀ n : ℕ, n ≠ 3 → n ≠ 4 → ∀ P : TDist (evenTriangle n),
      ∃ w : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Walk
          P ⟨targetTiling n, isDistricting_targetTiling n⟩,
        w.length ≤ baseStepBound + colStepBound * n ^ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h3 h4 P
    let T : TDist (evenTriangle n) := ⟨targetTiling n, isDistricting_targetTiling n⟩
    by_cases h10 : n < 10
    · have hconn : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Connected := by
        interval_cases n
        · exact connected_evenTriangle_zero
        · exact connected_evenTriangle_one
        · exact connected_evenTriangle_two
        · exact (h3 rfl).elim
        · exact (h4 rfl).elim
        · exact connected_evenTriangle_five
        · exact connected_evenTriangle_six
        · exact connected_evenTriangle_seven
        · exact connected_evenTriangle_eight
        · exact connected_evenTriangle_nine
      obtain ⟨w, hw⟩ := exists_walk_length_le_of_reachable
        (evenTriangle_subset_fullTriangle_nine h10) (hconn.preconnected P T)
      exact ⟨w, hw.trans (Nat.le_add_right _ _)⟩
    · have hn10 : 10 ≤ n := by omega
      have htarget_sub : rightTwoTargetParts n ⊆ (targetTiling n).parts := by
        rw [targetTiling_parts, rightTwoTargetParts_def]
        exact Finset.sdiff_subset
      have hsdiff := evenTriangle_sdiff_rightTwoTarget_eq (by omega : 2 ≤ n)
      obtain ⟨Q, ⟨w₁, hw₁⟩, hsubQ⟩ := reach_rightTwoTarget hn10 P
      have hQ₂_parts : (⟨targetTiling (n - 2), isDistricting_targetTiling (n - 2)⟩ :
          TDist (evenTriangle (n - 2))).1.parts = T.1.parts \ rightTwoTargetParts n := by
        change (targetTiling (n - 2)).parts = (targetTiling n).parts \ rightTwoTargetParts n
        rw [targetTiling_parts, targetTiling_parts, hsdiff.2]
      obtain ⟨w₂, hw₂⟩ := exists_walk_insert_fixed_parts (rightTwoTargetParts n) hsdiff.1
        hsubQ htarget_sub hQ₂_parts (ih (n - 2) (by omega) (by omega) (by omega))
      refine ⟨w₁.append w₂, ?_⟩
      rw [Walk.length_append]
      have hstep : n + (n - 2) ^ 2 ≤ n ^ 2 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
        subst hk
        simp only [Nat.add_sub_cancel_left]
        nlinarith
      have hmul : colStepBound * n + colStepBound * (n - 2) ^ 2 ≤ colStepBound * n ^ 2 := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left colStepBound hstep
      change w₁.length + w₂.length ≤ baseStepBound + colStepBound * n ^ 2
      have hw₁' : w₁.length ≤ colStepBound * n := hw₁
      omega

/-- **Theorem 1 (connectivity, forward direction,
`Connectivity_full_revision.tex:432-435`)**: for every `n : ℕ` with `n ≠ 3` and `n ≠ 4`, the
ReCom metagraph of domino tilings (`2`-districtings) of `evenTriangle n` in
`SimpleGraph.triangularLatticeGraph` is connected. See also
`diam_reComMetagraph_evenTriangle_isTheta` for the $\Theta(n^2)$ diameter bound. -/
theorem connected_reComMetagraph_evenTriangle :
    ∀ n : ℕ, n ≠ 3 → n ≠ 4 →
      (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Connected := by
  intro n h3 h4
  refine { preconnected := fun P₁ P₂ ↦ ?_, nonempty := nonempty_districting_evenTriangle n }
  obtain ⟨w₁, _⟩ := exists_walk_to_targetTiling n h3 h4 P₁
  obtain ⟨w₂, _⟩ := exists_walk_to_targetTiling n h3 h4 P₂
  exact (w₁.append w₂.reverse).reachable

/-- **Theorem 1 (connectivity characterization,
`Connectivity_full_revision.tex:432-435`)**: the ReCom metagraph of domino tilings
(`2`-districtings) of `evenTriangle n` in `SimpleGraph.triangularLatticeGraph` is connected if and
only if `n ≠ 3` and `n ≠ 4`. See also `diam_reComMetagraph_evenTriangle_isTheta`. -/
theorem connected_reComMetagraph_evenTriangle_iff (n : ℕ) :
    (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).Connected ↔ n ≠ 3 ∧ n ≠ 4 := by
  refine ⟨fun h ↦ ⟨fun h3 ↦ not_connected_evenTriangle_three (h3 ▸ h),
    fun h4 ↦ not_connected_evenTriangle_four (h4 ▸ h)⟩,
    fun ⟨h3, h4⟩ ↦ connected_reComMetagraph_evenTriangle n h3 h4⟩

/-- Explicit quadratic diameter upper bound for every connected `evenTriangle n` ReCom
metagraph (`Connectivity_full_revision.tex:667`). -/
theorem diam_reComMetagraph_evenTriangle_le :
    ∃ C : ℕ, ∀ n : ℕ, n ≠ 3 → n ≠ 4 →
      (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam ≤ C * (n ^ 2 + 1) := by
  refine ⟨2 * (baseStepBound + colStepBound), fun n h3 h4 ↦ ?_⟩
  have hconn := connected_reComMetagraph_evenTriangle n h3 h4
  have : Finite (TDist (evenTriangle n)) := finite_tDist (evenTriangle n)
  rw [← componentDiam_eq_diam_of_connected hconn, componentDiam_le_iff_dist_of_finite]
  intro P₁ P₂
  obtain ⟨w₁, hw₁⟩ := exists_walk_to_targetTiling n h3 h4 P₁
  obtain ⟨w₂, hw₂⟩ := exists_walk_to_targetTiling n h3 h4 P₂
  have hdist : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).dist P₁ P₂ ≤
      (w₁.append w₂.reverse).length := SimpleGraph.dist_le _
  rw [Walk.length_append, Walk.length_reverse] at hdist
  nlinarith

/-- **Theorem 1 (diameter upper bound,
`Connectivity_full_revision.tex:432-435,667`)**: the diameter of the ReCom metagraph of domino
tilings of `evenTriangle n` is `O(n ^ 2)` along `Filter.atTop`. -/
theorem diam_reComMetagraph_evenTriangle_isBigO :
    (fun n : ℕ ↦ ((triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  obtain ⟨C, hC⟩ := diam_reComMetagraph_evenTriangle_le
  refine IsBigO.of_bound (2 * (C : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 5] with n hn
  have hdiam := hC n (by omega) (by omega)
  have hsq : n ^ 2 + 1 ≤ 2 * n ^ 2 := by nlinarith
  have hnat : (triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam ≤ 2 * C * n ^ 2 :=
    hdiam.trans ((Nat.mul_le_mul_left C hsq).trans_eq (by ring))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hreal : ((triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam : ℝ) ≤
      (2 * (C : ℝ)) * (n : ℝ) ^ 2 := by
    exact_mod_cast hnat
  exact hreal

/-- **Theorem 1 (diameter lower bound,
`Connectivity_full_revision.tex:432-435,669-677`)**: the diameter of the ReCom metagraph of domino
tilings of `evenTriangle n` is `Ω(n ^ 2)` along `Filter.atTop`. -/
theorem isBigO_sq_diam_reComMetagraph_evenTriangle :
    (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ ↦ ((triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam : ℝ)) := by
  refine isBigO_sq_diam_evenTriangle_of_eventually_connected ?_
  filter_upwards [eventually_ge_atTop 5] with n hn
  exact connected_reComMetagraph_evenTriangle n (by omega) (by omega)

/-- **Theorem 1 (diameter,
`Connectivity_full_revision.tex:432-435,665-677`)**: the diameter of the ReCom metagraph of domino
tilings of `evenTriangle n` in `SimpleGraph.triangularLatticeGraph` is `Θ(n ^ 2)` along
`Filter.atTop`. -/
theorem diam_reComMetagraph_evenTriangle_isTheta :
    (fun n : ℕ ↦ ((triangularLatticeGraph.reComMetagraph (evenTriangle n) 2).diam : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  ⟨diam_reComMetagraph_evenTriangle_isBigO, isBigO_sq_diam_reComMetagraph_evenTriangle⟩

end Papers.arxiv_2606_10152
