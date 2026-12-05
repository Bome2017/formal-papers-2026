module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.TwoFatEndsSetup

import Mathlib.Tactic.Linarith

/-!
# Two Fat Ends Lemma (`lem:twofatends`)

Formalizes under standard Lean axioms Claim 3.5, the four-case blow-up
contradiction (`lines 1602–1823`), and Lemma 2.4 (, `lines 888–892`) of
Gao–Lo (`arXiv:2607.24738v1`): every finite oriented digraph `D` with
`1 ≤ k ≤ D.minPseudoSemidegree` whose longest antipath has odd length `2 * ℓ + 1 < 2 * k - 1`
admits a two-end antipath blow-up `V₀ v₁ ... v_{2ℓ} V_last` with `2 ≤ #V₀` and `2 ≤ #V_last`.

## Main declarations

- `Papers.arxiv_2607_24738.clm_podd`: Claim 3.5.
- `Papers.arxiv_2607_24738.exists_isTwoEndAntipathBlowup_two_le_both`: Lemma 2.4.

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 2, Lemma 2.4 (, lines 888–892).
  - Section 3, Claim 3.5 (, lines 1488–1600) and final 4-case contradiction
    (lines 1602–1823, Figure `fig:podd` and Figure `fig:podd2`).

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Section 1: Claim 3.5 -/

section ClaimPodd

variable {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

private lemma clm_podd_case_pos [DecidableEq V] {hℓ : 1 ≤ ℓ}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    (hno_two : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → 2 ≤ #V₀' → #V_last' ≤ 1)
    {i₀ : ℕ} (hi₀ : IsExcess D V₀ v i₀)
    (hlast_prev : D.Adj (v ⟨2 * ℓ - 1, by have := hi₀.bounds; omega⟩)
      (v ⟨2 * i₀ - 2, by have := hi₀.bounds; omega⟩))
    (hV₀_in : ∀ x ∈ V₀, D.Adj x (v ⟨2 * i₀ - 1, by have := hi₀.bounds; omega⟩))
    (hD : D.IsOriented)
    (hWpos : 2 ≤ #(outNeighborsIn D (v ⟨2 * i₀ - 1, by have := hi₀.bounds; omega⟩)
      Finset.univ \ blowupMidFinset v)) : False := by
  obtain ⟨hi1, hiℓ⟩ := hi₀.bounds
  let u := v ⟨2 * i₀ - 1, by omega⟩
  let Wpos := outNeighborsIn D u Finset.univ \ blowupMidFinset v
  have hWpos' : 2 ≤ #Wpos := hWpos
  have hS1 := hblow.isAlternatingList_midSeg_odd (a := 1) (b := 2 * i₀ - 1) rfl (by omega)
    (by omega)
  have hS1_len : (midSeg v 1 (2 * i₀ - 1)).length = 2 * i₀ - 1 :=
    length_midSeg le_rfl (by omega)
  have hS2 := hblow.isAlternatingList_midSegRev_even (a := 2 * i₀) (b := 2 * ℓ) (by omega)
    (by omega) le_rfl (Nat.mul_mod_right 2 ℓ)
  have hS2_len : (midSegRev v (2 * ℓ) (2 * i₀)).length = 2 * ℓ + 1 - 2 * i₀ :=
    length_midSegRev (by omega) le_rfl
  have hdisj12 : List.Disjoint (midSeg v 1 (2 * i₀ - 1)) (midSegRev v (2 * ℓ) (2 * i₀)) :=
    disjoint_midSeg_midSegRev hblow.injective_mid (.inl (by omega))
  let M := midSeg v 1 (2 * i₀ - 1) ++ midSegRev v (2 * ℓ) (2 * i₀)
  have hM := isAlternatingList_append_false_of_odd hS1 hS2 (by rw [hS1_len]; omega) hdisj12
    (by rw [head_midSegRev le_rfl, getLast_midSeg (by omega)]; exact hlast_prev)
  have hM_len : M.length = 2 * ℓ := by
    dsimp only [M]; rw [List.length_append, hS1_len, hS2_len]; omega
  have hM_sub : ∀ z ∈ M, z ∈ blowupMidFinset v := fun z hz ↦ by
    rcases List.mem_append.mp hz with h | h
    exacts [mem_blowupMidFinset_of_mem_midSeg h, mem_blowupMidFinset_of_mem_midSegRev h]
  have hdisj_ends : Disjoint V₀ Wpos := Finset.disjoint_left.mpr fun x hxV hxW ↦
    hD (hV₀_in x hxV) (mem_outNeighborsIn.mp (Finset.mem_sdiff.mp hxW).1).2
  have hblow' := isTwoEndAntipathBlowup_of_alternatingList hℓ hblow.left_nonempty
    (Finset.card_pos.mp (by omega : 0 < #Wpos)) hdisj_ends hM hM_len
    (fun x hx hm ↦ Finset.disjoint_left.mp hblow.disjoint_left_mid hx (hM_sub x hm))
    (fun y hy hm ↦ (Finset.mem_sdiff.mp hy).2 (hM_sub y hm))
    (fun x hx ↦ by
      rw [show M.head hM.ne_nil = v ⟨0, by omega⟩ by
        dsimp only [M]; rw [List.head_append_of_ne_nil hS1.ne_nil, head_midSeg]]
      exact hblow.adj_left_first hℓ hx)
    (fun y hy ↦ by
      rw [show M.getLast hM.ne_nil = u by
        dsimp only [M]; rw [List.getLast_append_of_ne_nil _ hS2.ne_nil, getLast_midSegRev]]
      exact (mem_outNeighborsIn.mp (Finset.mem_sdiff.mp hy).1).2)
  exact absurd (hno_two V₀ _ Wpos hblow' hV₀) (by omega)

private lemma clm_podd_case_neg [DecidableEq V] {hℓ : 1 ≤ ℓ}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    {i₀ : ℕ} (hi₀ : IsExcess D V₀ v i₀)
    (hlast_prev : D.Adj (v ⟨2 * ℓ - 1, by have := hi₀.bounds; omega⟩)
      (v ⟨2 * i₀ - 2, by have := hi₀.bounds; omega⟩))
    (hV₀_in : ∀ x ∈ V₀, D.Adj x (v ⟨2 * i₀ - 1, by have := hi₀.bounds; omega⟩))
    (hWneg : #V₀ + 3 ≤ #(inNeighborsIn D (v ⟨2 * i₀ - 1, by have := hi₀.bounds; omega⟩)
      Finset.univ \ blowupMidFinset v)) : False := by
  obtain ⟨hi1, hiℓ⟩ := hi₀.bounds
  let u := v ⟨2 * i₀ - 1, by omega⟩
  let Wneg := inNeighborsIn D u Finset.univ \ blowupMidFinset v
  obtain ⟨x, hx⟩ := hblow.left_nonempty
  let W := Wneg.erase x
  have hW_card : #V₀ + 2 ≤ #W := by
    have := Finset.pred_card_le_card_erase (s := Wneg) (a := x)
    dsimp only [W, Wneg, u] at *; omega
  have hx_ne_u : u ≠ x := fun h ↦ hblow.notMem_left_mid ⟨2 * i₀ - 1, by omega⟩ (h ▸ hx)
  have hpair := isAlternatingList_pair (b := false) hx_ne_u (hV₀_in x hx)
  have hS1 := hblow.isAlternatingList_midSeg_odd (a := 1) (b := 2 * i₀ - 1) rfl (by omega)
    (by omega)
  have hS1_len : (midSeg v 1 (2 * i₀ - 1)).length = 2 * i₀ - 1 := length_midSeg le_rfl (by omega)
  have hdisj1 : List.Disjoint [u, x] (midSeg v 1 (2 * i₀ - 1)) := fun _ hz1 hz2 ↦ by
    rcases by simpa using hz1 with rfl | rfl
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i₀) (by omega)
        (by omega) (.inr (by omega)) hz2
    · exact hblow.notMem_midSeg_of_mem_left hx 1 (2 * i₀ - 1) hz2
  have hP1 := isAlternatingList_append_false_of_even hpair hS1 (by simp) hdisj1
    (by rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, head_midSeg]
        exact hblow.adj_left_first hℓ hx)
  have hP1_len : ([u, x] ++ midSeg v 1 (2 * i₀ - 1)).length = 2 * i₀ + 1 := by
    rw [List.length_append, List.length_cons, List.length_singleton, hS1_len]; omega
  have hS2 := hblow.isAlternatingList_midSegRev_even (a := 2 * i₀ + 1) (b := 2 * ℓ) (by omega)
    (by omega) le_rfl (Nat.mul_mod_right 2 ℓ)
  have hS2_len : (midSegRev v (2 * ℓ) (2 * i₀ + 1)).length = 2 * ℓ - 2 * i₀ := by
    rw [length_midSegRev (by omega) le_rfl]; omega
  have hdisj2 : List.Disjoint ([u, x] ++ midSeg v 1 (2 * i₀ - 1))
      (midSegRev v (2 * ℓ) (2 * i₀ + 1)) := fun _ hz1 hz2 ↦ by
    rcases List.mem_append.mp hz1 with h1 | h1
    · rcases by simpa using h1 with rfl | rfl
      · exact notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i₀) (by omega)
          (by omega) (.inl (by omega)) hz2
      · exact hblow.notMem_midSegRev_of_mem_left hx (2 * ℓ) (2 * i₀ + 1) hz2
    · exact disjoint_midSeg_midSegRev hblow.injective_mid (.inl (by omega)) h1 hz2
  let M := ([u, x] ++ midSeg v 1 (2 * i₀ - 1)) ++ midSegRev v (2 * ℓ) (2 * i₀ + 1)
  have hM := isAlternatingList_append_false_of_odd hP1 hS2 (by rw [hP1_len]; omega) hdisj2 (by
    rw [List.getLast_append_of_ne_nil _ hS1.ne_nil, getLast_midSeg (by omega),
      head_midSegRev le_rfl]
    exact hlast_prev)
  have hM_len : M.length = 2 * ℓ + 1 := by
    dsimp only [M]; rw [List.length_append, hP1_len, hS2_len]; omega
  have hM_sub : ∀ z ∈ M, z ∈ blowupMidFinset v ∨ z = x := fun z hz ↦ by
    rcases List.mem_append.mp hz with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · rcases by simpa using h1 with rfl | rfl
        exacts [.inl (mem_blowupMidFinset.mpr ⟨_, rfl⟩), .inr rfl]
      · exact .inl (mem_blowupMidFinset_of_mem_midSeg h1)
    · exact .inl (mem_blowupMidFinset_of_mem_midSegRev h)
  have hblow' := isTwoEndAntipathBlowup_left_of_alternatingList hℓ
    (Finset.card_pos.mp (by omega : 0 < #W)) hM hM_len
    (fun w hw hm ↦ by
      obtain ⟨hne_x, hw_neg⟩ := Finset.mem_erase.mp hw
      rcases hM_sub w hm with hwM | rfl
      exacts [(Finset.mem_sdiff.mp hw_neg).2 hwM, hne_x rfl])
    (fun w hw ↦ by
      rw [show M.head hM.ne_nil = u by
        dsimp only [M]; rw [List.head_append_of_ne_nil hP1.ne_nil]; rfl]
      exact (mem_inNeighborsIn.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).1).2)
  exact absurd (hmaxV₀ W _ _ hblow') (by omega)

/-- Claim 3.5: for any excess index `i₀`, there exists a heavy `V₀`-surplus
index `i ∈ heavyLeftSurplusIndices D V₀ v` such that `v_{2i₀}` is adjacent to `v_{2i-2}` in one
of the two directions. -/
theorem clm_podd (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    (hno_two : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → 2 ≤ #V₀' → #V_last' ≤ 1)
    {i₀ : ℕ} (hi₀ : IsExcess D V₀ v i₀) :
    ∃ (i : ℕ) (hi : i ∈ heavyLeftSurplusIndices D V₀ v),
      D.Adj (v ⟨2 * i₀ - 1, by have := hi₀.bounds; omega⟩)
          (v ⟨2 * i - 3, by
            have := (mem_heavyLeftSurplusIndices.mp hi).2.2.1.bounds; omega⟩) ∨
        D.Adj (v ⟨2 * i - 3, by
            have := (mem_heavyLeftSurplusIndices.mp hi).2.2.1.bounds; omega⟩)
          (v ⟨2 * i₀ - 1, by have := hi₀.bounds; omega⟩) := by
  classical
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨hi1, hiℓ⟩ := hi₀.bounds
  obtain ⟨_, hlast_prev, hlast_2i0, _, hV₀_in⟩ :=
    excess_structure hD hk hpseudo hmax hlt hblow hV₀ hmaxV₀ hi₀
  by_contra hnone; push Not at hnone
  let I := heavyLeftSurplusIndices D V₀ v
  let u := v ⟨2 * i₀ - 1, by omega⟩
  let Vprev : Finset V := I.attach.image fun i ↦
    v ⟨2 * i.1 - 3, by have := (mem_heavyLeftSurplusIndices.mp i.2).2.2.1.bounds; omega⟩
  have hI_ge2 : ∀ i ∈ I, 2 ≤ i := fun _ hi ↦
    (heavyLeftSurplusIndices_subset_bounds hD hpseudo hmax hlt hblow hV₀ hi).1
  have hVprev_sub : Vprev ⊆ blowupMidFinset v := fun _ hz ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz; exact mem_blowupMidFinset.mpr ⟨_, rfl⟩
  have hVprev_card : #Vprev = #I := (Finset.card_image_of_injective _ fun a b hab ↦
    Subtype.ext (by
      have := hI_ge2 a.1 a.2; have := hI_ge2 b.1 b.2
      have hval := congrArg Fin.val (hblow.injective_mid hab); dsimp at hval; omega)).trans
    (Finset.card_attach (s := I))
  have hout_Vprev : outNeighborsIn D u Vprev = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hz ↦ by
      obtain ⟨hzV, hadj⟩ := mem_outNeighborsIn.mp hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzV; exact (hnone i.1 i.2).1 hadj
  have hin_Vprev : inNeighborsIn D u Vprev = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hz ↦ by
      obtain ⟨hzV, hadj⟩ := mem_inNeighborsIn.mp hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzV; exact (hnone i.1 i.2).2 hadj
  let Wpos := outNeighborsIn D u Finset.univ \ blowupMidFinset v
  by_cases hWpos_ge : 2 ≤ #Wpos
  · exact clm_podd_case_pos (hℓ := hℓ) hblow hV₀ hno_two hi₀ hlast_prev hV₀_in hD hWpos_ge
  · have hout_le : D.outDegree u ≤ #(outNeighborsIn D u (blowupMidFinset v \ Vprev)) + #Wpos := by
      rw [← card_outNeighborsIn_univ]
      refine (Finset.card_le_card fun w hw ↦ ?_).trans (Finset.card_union_le _ _)
      have hadj : D.Adj u w := (mem_outNeighborsIn.mp hw).2
      by_cases hwM : w ∈ blowupMidFinset v
      · refine Finset.mem_union_left _ (mem_outNeighborsIn.mpr ⟨Finset.mem_sdiff.mpr ⟨hwM, ?_⟩,
          hadj⟩)
        intro hwV; exact Finset.notMem_empty w (hout_Vprev ▸ mem_outNeighborsIn.mpr ⟨hwV, hadj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwM⟩)
    have hk_out : k ≤ D.outDegree u :=
      le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo
        (hblow.adj_even_next (by omega) (by omega))
    have hk_in : k ≤ D.inDegree u := le_inDegree_of_le_minPseudoSemidegree_of_adj hpseudo hlast_2i0
    have hmaster := inDegree_add_card_outNeighborsIn_le hD u (blowupMidFinset v) Vprev
    have hin_zero : #(inNeighborsIn D u Vprev) = 0 := Finset.card_eq_zero.mpr hin_Vprev
    rw [hin_zero, Finset.card_sdiff_of_subset hVprev_sub, hblow.card_blowupMidFinset,
      hVprev_card] at hmaster
    have hI_le_mid : #I ≤ 2 * ℓ :=
      hVprev_card ▸ hblow.card_blowupMidFinset ▸ Finset.card_le_card hVprev_sub
    have hV₀_le_I : #V₀ ≤ #I := card_heavyLeftSurplusIndices_ge hD hk hpseudo hmax hlt hblow hV₀
    dsimp only [Wpos, u] at hWpos_ge hout_le hmaster hk_out hk_in
    exact clm_podd_case_neg (hℓ := hℓ) hblow hV₀ hmaxV₀ hi₀ hlast_prev hV₀_in (by omega)

end ClaimPodd

/-! ### Section 2: Final 4-Case Contradiction (`lines 1602–1823`) -/

section FourCaseContradiction

variable {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

private lemma contra_maxV0_of_alternatingList [DecidableEq V] {hℓ : 1 ≤ ℓ}
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ)
    {U : Finset V} (hU_def : U = inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) Finset.univ \
      (V₀ ∪ blowupMidFinset v))
    (hU_card : #V₀ + 3 ≤ #U) {M : List V} (hM : D.IsAlternatingList false M)
    (hM_len : M.length = 2 * ℓ + 1) (hM_head : M.head hM.ne_nil = v ⟨2 * i - 1, by omega⟩)
    (hM_sub : ∀ z ∈ M, z ∈ V₀ ∪ blowupMidFinset v) : False := by
  have hblow' := isTwoEndAntipathBlowup_left_of_alternatingList hℓ
    (Finset.card_pos.mp (by omega : 0 < #U)) hM hM_len
    (fun u hu hm ↦ (Finset.mem_sdiff.mp (hU_def ▸ hu)).2 (hM_sub u hm))
    (fun u hu ↦ hM_head ▸ (mem_inNeighborsIn.mp (Finset.mem_sdiff.mp (hU_def ▸ hu)).1).2)
  exact absurd (hmaxV₀ U _ _ hblow') (by omega)

private lemma fourCase_lt_out [DecidableEq V] {hℓ : 1 ≤ ℓ}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    {i i₀ : ℕ} (hi2 : 2 ≤ i) (hi_lt : i < i₀) (hi₀ℓ : i₀ + 1 ≤ ℓ)
    {x_i x : V} (hx_i : x_i ∈ V₀) (hx : x ∈ V₀) (hne : x ≠ x_i)
    (hxi_2i : D.Adj x_i (v ⟨2 * i - 1, by omega⟩)) (hxi_next : D.Adj x_i (v ⟨2 * i, by omega⟩))
    (hx_prev : D.Adj x (v ⟨2 * i - 3, by omega⟩))
    (hlast_prev : D.Adj (v ⟨2 * ℓ - 1, by omega⟩) (v ⟨2 * i₀ - 2, by omega⟩))
    (harc : D.Adj (v ⟨2 * i₀ - 1, by omega⟩) (v ⟨2 * i - 3, by omega⟩))
    {U : Finset V} (hU_def : U = inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) Finset.univ \
      (V₀ ∪ blowupMidFinset v)) (hU_card : #V₀ + 3 ≤ #U) : False := by
  let v2i := v ⟨2 * i - 1, by omega⟩; let v2im2 := v ⟨2 * i - 3, by omega⟩
  have hP0 := isAlternatingList_pair (b := false)
    (fun h ↦ hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx_i)) hxi_2i
  have hS1 := hblow.isAlternatingList_midSeg_odd (a := 2 * i + 1) (b := 2 * i₀ - 1) (by omega)
    (by omega) (by omega)
  have hS1_len : (midSeg v (2 * i + 1) (2 * i₀ - 1)).length = 2 * i₀ - 2 * i - 1 := by
    rw [length_midSeg (by omega) (by omega)]; omega
  have hdisj1 : List.Disjoint [v2i, x_i] (midSeg v (2 * i + 1) (2 * i₀ - 1)) := fun _ hz1 hz2 ↦ by
    rcases by simpa using hz1 with rfl | rfl
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i) (by omega) (by omega)
        (.inl (by omega)) hz2
    · exact hblow.notMem_midSeg_of_mem_left hx_i (2 * i + 1) (2 * i₀ - 1) hz2
  have hP1 := isAlternatingList_append_false_of_even hP0 hS1 (by simp) hdisj1
    (by rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, head_midSeg]
        exact hxi_next)
  have hP1_len : ([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * i₀ - 1)).length =
      2 * i₀ - 2 * i + 1 := by rw [List.length_append, hS1_len]; simp; omega
  have hS2 := hblow.isAlternatingList_midSegRev_even (a := 2 * i₀) (b := 2 * ℓ) (by omega)
    (by omega) le_rfl (Nat.mul_mod_right 2 ℓ)
  have hS2_len : (midSegRev v (2 * ℓ) (2 * i₀)).length = 2 * ℓ + 1 - 2 * i₀ :=
    length_midSegRev (by omega) le_rfl
  have hdisj2 : List.Disjoint ([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * i₀ - 1))
      (midSegRev v (2 * ℓ) (2 * i₀)) := fun _ hz1 hz2 ↦ by
    rcases List.mem_append.mp hz1 with h1 | h1
    · rcases by simpa using h1 with rfl | rfl
      · exact notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i) (by omega)
          (by omega) (.inl (by omega)) hz2
      · exact hblow.notMem_midSegRev_of_mem_left hx_i (2 * ℓ) (2 * i₀) hz2
    · exact disjoint_midSeg_midSegRev hblow.injective_mid (.inl (by omega)) h1 hz2
  have hP2 := isAlternatingList_append_false_of_odd hP1 hS2 (by rw [hP1_len]; omega) hdisj2 (by
    rw [List.getLast_append_of_ne_nil _ hS1.ne_nil, getLast_midSeg (by omega),
      head_midSegRev le_rfl]
    exact hlast_prev)
  have hP2_len : (([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * i₀ - 1)) ++
      midSegRev v (2 * ℓ) (2 * i₀)).length = 2 * ℓ - 2 * i + 2 := by
    rw [List.length_append, hP1_len, hS2_len]; omega
  have hP3_pair := isAlternatingList_pair (b := false)
    (fun h ↦ hblow.notMem_left_mid ⟨2 * i - 3, by omega⟩ (h ▸ hx)) hx_prev
  have hdisj3 : List.Disjoint (([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * i₀ - 1)) ++
      midSegRev v (2 * ℓ) (2 * i₀)) [v2im2, x] := fun _ hz1 hz2 ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz2 with h2 | rfl
    · rcases hz1 with ((h1 | h1) | hm) | hm
      · have hval := congrArg Fin.val (hblow.injective_mid (h1.symm.trans h2)); dsimp at hval; omega
      · exact hblow.notMem_left_mid ⟨2 * i - 3, by omega⟩ (h2 ▸ h1 ▸ hx_i)
      · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i - 2) (by omega)
          (by omega) (.inl (by omega)) (h2 ▸ hm)
      · exact notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i - 2) (by omega)
          (by omega) (.inl (by omega)) (h2 ▸ hm)
    · rcases hz1 with ((h1 | h1) | hm) | hm
      · exact hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h1.symm ▸ hx)
      · exact hne h1
      · exact hblow.notMem_midSeg_of_mem_left hx (2 * i + 1) (2 * i₀ - 1) hm
      · exact hblow.notMem_midSegRev_of_mem_left hx (2 * ℓ) (2 * i₀) hm
  have hP3 := isAlternatingList_append_false_of_even hP2 hP3_pair (by rw [hP2_len]; omega) hdisj3
    (by rw [List.getLast_append_of_ne_nil _ hS2.ne_nil, getLast_midSegRev, List.head_cons]
        exact harc)
  have hP3_len : ((([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * i₀ - 1)) ++
      midSegRev v (2 * ℓ) (2 * i₀)) ++ [v2im2, x]).length = 2 * ℓ - 2 * i + 4 := by
    rw [List.length_append, hP2_len, List.length_cons, List.length_singleton]
  have hS3 := hblow.isAlternatingList_midSeg_odd (a := 1) (b := 2 * i - 3) rfl (by omega)
    (by omega)
  have hdisj4 : List.Disjoint ((([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * i₀ - 1)) ++
      midSegRev v (2 * ℓ) (2 * i₀)) ++ [v2im2, x]) (midSeg v 1 (2 * i - 3)) := fun _ hz1 hz2 ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz1
    rcases hz1 with (((rfl | rfl) | hm) | hm) | (rfl | rfl)
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i) (by omega) (by omega)
        (.inr (by omega)) hz2
    · exact hblow.notMem_midSeg_of_mem_left hx_i 1 (2 * i - 3) hz2
    · exact disjoint_midSeg_midSeg hblow.injective_mid (.inr (by omega)) hm hz2
    · exact disjoint_midSegRev_midSeg hblow.injective_mid (.inr (by omega)) hm hz2
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i - 2) (by omega)
        (by omega) (.inr (by omega)) hz2
    · exact hblow.notMem_midSeg_of_mem_left hx 1 (2 * i - 3) hz2
  let M := ((([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * i₀ - 1)) ++
    midSegRev v (2 * ℓ) (2 * i₀)) ++ [v2im2, x]) ++ midSeg v 1 (2 * i - 3)
  have hM := isAlternatingList_append_false_of_even hP3 hS3 (by rw [hP3_len]; omega) hdisj4 (by
    rw [List.getLast_append_of_ne_nil _ hP3_pair.ne_nil,
      List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, head_midSeg]
    exact hblow.adj_left_first hℓ hx)
  have hM_len : M.length = 2 * ℓ + 1 := by
    dsimp only [M]; rw [List.length_append, hP3_len, length_midSeg le_rfl (by omega)]; omega
  have hM_head : M.head hM.ne_nil = v2i := by
    dsimp only [M]; rw [List.head_append_of_ne_nil hP3.ne_nil,
      List.head_append_of_ne_nil hP2.ne_nil, List.head_append_of_ne_nil hP1.ne_nil]; rfl
  have hM_sub : ∀ z ∈ M, z ∈ V₀ ∪ blowupMidFinset v := fun z hz ↦ by
    simp only [M, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((((rfl | rfl) | h) | h) | (rfl | rfl)) | h
    exacts [Finset.mem_union_right _ (mem_blowupMidFinset.mpr ⟨_, rfl⟩),
      Finset.mem_union_left _ hx_i, Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSeg h),
      Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSegRev h),
      Finset.mem_union_right _ (mem_blowupMidFinset.mpr ⟨_, rfl⟩),
      Finset.mem_union_left _ hx, Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSeg h)]
  exact contra_maxV0_of_alternatingList (hℓ := hℓ) hmaxV₀ (by omega) (by omega)
    hU_def hU_card hM hM_len hM_head hM_sub

private lemma fourCase_lt_in [DecidableEq V] {hℓ : 1 ≤ ℓ}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    {i i₀ : ℕ} (hi2 : 2 ≤ i) (hi_lt : i < i₀) (hi₀ℓ : i₀ + 1 ≤ ℓ)
    {x_i x : V} (hx_i : x_i ∈ V₀) (hx : x ∈ V₀) (hne : x ≠ x_i)
    (hxi_2i : D.Adj x_i (v ⟨2 * i - 1, by omega⟩)) (hx_next : D.Adj x (v ⟨2 * i, by omega⟩))
    (hlast_prev : D.Adj (v ⟨2 * ℓ - 1, by omega⟩) (v ⟨2 * i₀ - 2, by omega⟩))
    (hx_2i0 : D.Adj x (v ⟨2 * i₀ - 1, by omega⟩))
    (harc : D.Adj (v ⟨2 * i - 3, by omega⟩) (v ⟨2 * i₀ - 1, by omega⟩))
    {U : Finset V} (hU_def : U = inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) Finset.univ \
      (V₀ ∪ blowupMidFinset v)) (hU_card : #V₀ + 3 ≤ #U) : False := by
  let v2i := v ⟨2 * i - 1, by omega⟩; let v2i0 := v ⟨2 * i₀ - 1, by omega⟩
  have hP0 := isAlternatingList_pair (b := false)
    (fun h ↦ hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx_i)) hxi_2i
  have hS1 := hblow.isAlternatingList_midSeg_odd (a := 1) (b := 2 * i - 2) rfl (by omega)
    (by omega)
  have hS1_len : (midSeg v 1 (2 * i - 2)).length = 2 * i - 2 := length_midSeg le_rfl (by omega)
  have hdisj1 : List.Disjoint [v2i, x_i] (midSeg v 1 (2 * i - 2)) := fun _ hz1 hz2 ↦ by
    rcases by simpa using hz1 with rfl | rfl
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i) (by omega) (by omega)
        (.inr (by omega)) hz2
    · exact hblow.notMem_midSeg_of_mem_left hx_i 1 (2 * i - 2) hz2
  have hP1 := isAlternatingList_append_false_of_even hP0 hS1 (by simp) hdisj1
    (by rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, head_midSeg]
        exact hblow.adj_left_first hℓ hx_i)
  have hP1_len : ([v2i, x_i] ++ midSeg v 1 (2 * i - 2)).length = 2 * i := by
    rw [List.length_append, hS1_len]; simp; omega
  have hP2_pair := isAlternatingList_pair (b := false)
    (fun h ↦ hblow.notMem_left_mid ⟨2 * i₀ - 1, by omega⟩ (h ▸ hx)) hx_2i0
  have hdisj2 : List.Disjoint ([v2i, x_i] ++ midSeg v 1 (2 * i - 2)) [v2i0, x] :=
    fun _ hz1 hz2 ↦ by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
      rcases hz2 with h2 | rfl
      · rcases hz1 with (h1 | h1) | hm
        · have hval := congrArg Fin.val (hblow.injective_mid (h1.symm.trans h2))
          dsimp at hval; omega
        · exact hblow.notMem_left_mid ⟨2 * i₀ - 1, by omega⟩ (h2 ▸ h1 ▸ hx_i)
        · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i₀) (by omega)
            (by omega) (.inr (by omega)) (h2 ▸ hm)
      · rcases hz1 with (h1 | h1) | hm
        · exact hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h1.symm ▸ hx)
        · exact hne h1
        · exact hblow.notMem_midSeg_of_mem_left hx 1 (2 * i - 2) hm
  have hP2 := isAlternatingList_append_false_of_even hP1 hP2_pair (by rw [hP1_len]; omega) hdisj2
    (by rw [List.getLast_append_of_ne_nil _ hS1.ne_nil, getLast_midSeg (by omega), List.head_cons]
        exact harc)
  have hP2_len : (([v2i, x_i] ++ midSeg v 1 (2 * i - 2)) ++ [v2i0, x]).length = 2 * i + 2 := by
    rw [List.length_append, hP1_len]; simp
  have hS2 := hblow.isAlternatingList_midSeg_odd (a := 2 * i + 1) (b := 2 * i₀ - 1) (by omega)
    (by omega) (by omega)
  have hS2_len : (midSeg v (2 * i + 1) (2 * i₀ - 1)).length = 2 * i₀ - 2 * i - 1 := by
    rw [length_midSeg (by omega) (by omega)]; omega
  have hdisj3 : List.Disjoint (([v2i, x_i] ++ midSeg v 1 (2 * i - 2)) ++ [v2i0, x])
      (midSeg v (2 * i + 1) (2 * i₀ - 1)) := fun _ hz1 hz2 ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz1
    rcases hz1 with ((rfl | rfl) | hm) | (rfl | rfl)
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i) (by omega) (by omega)
        (.inl (by omega)) hz2
    · exact hblow.notMem_midSeg_of_mem_left hx_i (2 * i + 1) (2 * i₀ - 1) hz2
    · exact disjoint_midSeg_midSeg hblow.injective_mid (.inl (by omega)) hm hz2
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i₀) (by omega) (by omega)
        (.inr (by omega)) hz2
    · exact hblow.notMem_midSeg_of_mem_left hx (2 * i + 1) (2 * i₀ - 1) hz2
  have hP3 := isAlternatingList_append_false_of_even hP2 hS2 (by rw [hP2_len]; omega) hdisj3 (by
    rw [List.getLast_append_of_ne_nil _ hP2_pair.ne_nil,
      List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, head_midSeg]
    exact hx_next)
  have hP3_len : ((([v2i, x_i] ++ midSeg v 1 (2 * i - 2)) ++ [v2i0, x]) ++
      midSeg v (2 * i + 1) (2 * i₀ - 1)).length = 2 * i₀ + 1 := by
    rw [List.length_append, hP2_len, hS2_len]; omega
  have hS3 := hblow.isAlternatingList_midSegRev_even (a := 2 * i₀ + 1) (b := 2 * ℓ) (by omega)
    (by omega) le_rfl (Nat.mul_mod_right 2 ℓ)
  have hS3_len : (midSegRev v (2 * ℓ) (2 * i₀ + 1)).length = 2 * ℓ - 2 * i₀ := by
    rw [length_midSegRev (by omega) le_rfl]; omega
  have hdisj4 : List.Disjoint ((([v2i, x_i] ++ midSeg v 1 (2 * i - 2)) ++ [v2i0, x]) ++
      midSeg v (2 * i + 1) (2 * i₀ - 1)) (midSegRev v (2 * ℓ) (2 * i₀ + 1)) := fun _ hz1 hz2 ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz1
    rcases hz1 with (((rfl | rfl) | hm) | (rfl | rfl)) | hm
    · exact notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i) (by omega)
        (by omega) (.inl (by omega)) hz2
    · exact hblow.notMem_midSegRev_of_mem_left hx_i (2 * ℓ) (2 * i₀ + 1) hz2
    · exact disjoint_midSeg_midSegRev hblow.injective_mid (.inl (by omega)) hm hz2
    · exact notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i₀) (by omega)
        (by omega) (.inl (by omega)) hz2
    · exact hblow.notMem_midSegRev_of_mem_left hx (2 * ℓ) (2 * i₀ + 1) hz2
    · exact disjoint_midSeg_midSegRev hblow.injective_mid (.inl (by omega)) hm hz2
  let M := ((([v2i, x_i] ++ midSeg v 1 (2 * i - 2)) ++ [v2i0, x]) ++
    midSeg v (2 * i + 1) (2 * i₀ - 1)) ++ midSegRev v (2 * ℓ) (2 * i₀ + 1)
  have hM := isAlternatingList_append_false_of_odd hP3 hS3 (by rw [hP3_len]; omega) hdisj4 (by
    rw [List.getLast_append_of_ne_nil _ hS2.ne_nil, getLast_midSeg (by omega),
      head_midSegRev le_rfl]
    exact hlast_prev)
  have hM_len : M.length = 2 * ℓ + 1 := by
    dsimp only [M]; rw [List.length_append, hP3_len, hS3_len]; omega
  have hM_head : M.head hM.ne_nil = v2i := by
    dsimp only [M]; rw [List.head_append_of_ne_nil hP3.ne_nil,
      List.head_append_of_ne_nil hP2.ne_nil, List.head_append_of_ne_nil hP1.ne_nil]; rfl
  have hM_sub : ∀ z ∈ M, z ∈ V₀ ∪ blowupMidFinset v := fun z hz ↦ by
    simp only [M, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((((rfl | rfl) | h) | (rfl | rfl)) | h) | h
    exacts [Finset.mem_union_right _ (mem_blowupMidFinset.mpr ⟨_, rfl⟩),
      Finset.mem_union_left _ hx_i, Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSeg h),
      Finset.mem_union_right _ (mem_blowupMidFinset.mpr ⟨_, rfl⟩),
      Finset.mem_union_left _ hx, Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSeg h),
      Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSegRev h)]
  exact contra_maxV0_of_alternatingList (hℓ := hℓ) hmaxV₀ (by omega) (by omega)
    hU_def hU_card hM hM_len hM_head hM_sub

private lemma fourCase_gt_prefix {V : Type*} {D : Digraph V} {ℓ : ℕ}
    {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {i i₀ : ℕ} (hi₀1 : 1 ≤ i₀) (hi_gt : i₀ + 1 < i) (hiℓ : i + 1 ≤ ℓ)
    {x_i : V} (hx_i : x_i ∈ V₀)
    (hxi_2i : D.Adj x_i (v ⟨2 * i - 1, by omega⟩)) (hxi_next : D.Adj x_i (v ⟨2 * i, by omega⟩))
    (hlast_prev : D.Adj (v ⟨2 * ℓ - 1, by omega⟩) (v ⟨2 * i₀ - 2, by omega⟩)) :
    let P := ([v ⟨2 * i - 1, by omega⟩, x_i] ++ midSeg v (2 * i + 1) (2 * ℓ)) ++
      midSegRev v (2 * i₀ - 1) 1
    D.IsAlternatingList false P ∧ P.length = 2 * ℓ - 2 * i + 2 * i₀ + 1 ∧
      (∀ hne, P.head hne = v ⟨2 * i - 1, by omega⟩) ∧
      (∀ hne, P.getLast hne = v ⟨0, by omega⟩) ∧
      (∀ z ∈ P, z = v ⟨2 * i - 1, by omega⟩ ∨ z = x_i ∨ z ∈ midSeg v (2 * i + 1) (2 * ℓ) ∨
        z ∈ midSeg v 1 (2 * i₀ - 1)) := by
  let v2i := v ⟨2 * i - 1, by omega⟩
  have hP0 := isAlternatingList_pair (b := false)
    (fun h ↦ hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx_i)) hxi_2i
  have hS1 := hblow.isAlternatingList_midSeg_odd (a := 2 * i + 1) (b := 2 * ℓ) (by omega)
    (by omega) le_rfl
  have hS1_len : (midSeg v (2 * i + 1) (2 * ℓ)).length = 2 * ℓ - 2 * i := by
    rw [length_midSeg (by omega) le_rfl]; omega
  have hdisj1 : List.Disjoint [v2i, x_i] (midSeg v (2 * i + 1) (2 * ℓ)) := fun _ hz1 hz2 ↦ by
    rcases by simpa using hz1 with rfl | rfl
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i) (by omega) (by omega)
        (.inl (by omega)) hz2
    · exact hblow.notMem_midSeg_of_mem_left hx_i (2 * i + 1) (2 * ℓ) hz2
  have hP1 := isAlternatingList_append_false_of_even hP0 hS1 (by simp) hdisj1
    (by rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, head_midSeg]
        exact hxi_next)
  have hP1_len : ([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * ℓ)).length = 2 * ℓ - 2 * i + 2 := by
    rw [List.length_append, hS1_len]; simp; omega
  have hS2 := hblow.isAlternatingList_midSegRev_odd (a := 1) (b := 2 * i₀ - 1) (by omega)
    (by omega) (by omega) (by omega)
  have hS2_len : (midSegRev v (2 * i₀ - 1) 1).length = 2 * i₀ - 1 :=
    length_midSegRev (by omega) (by omega)
  have hdisj2 : List.Disjoint ([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * ℓ))
      (midSegRev v (2 * i₀ - 1) 1) := fun _ hz1 hz2 ↦ by
    rcases List.mem_append.mp hz1 with h1 | h1
    · rcases by simpa using h1 with rfl | rfl
      · exact notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i) (by omega)
          (by omega) (.inr (by omega)) hz2
      · exact hblow.notMem_midSegRev_of_mem_left hx_i (2 * i₀ - 1) 1 hz2
    · exact disjoint_midSeg_midSegRev hblow.injective_mid (.inr (by omega)) h1 hz2
  have hP2 := isAlternatingList_append_false_of_even hP1 hS2 (by rw [hP1_len]; omega) hdisj2 (by
    rw [List.getLast_append_of_ne_nil _ hS1.ne_nil, getLast_midSeg le_rfl,
      head_midSegRev (by omega)]
    exact hlast_prev)
  refine ⟨hP2, by rw [List.length_append, hP1_len, hS2_len]; omega,
    fun _ ↦ by rw [List.head_append_of_ne_nil hP1.ne_nil]; rfl,
    fun _ ↦ by rw [List.getLast_append_of_ne_nil _ hS2.ne_nil, getLast_midSegRev],
    fun z hz ↦ ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_midSegRev] at hz
  tauto

private lemma fourCase_gt_disjoint_pair {V : Type*} {D : Digraph V} {ℓ : ℕ}
    {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {i i₀ c : ℕ} (hi₀1 : 1 ≤ i₀) (hiℓ : i + 1 ≤ ℓ) (hc1 : 1 ≤ c) (hc_le : c ≤ 2 * ℓ)
    (hc_ne : c ≠ 2 * i) (hc_lt : c < 2 * i + 1) (hc_gt : 2 * i₀ - 1 < c)
    {x_i x : V} (hx_i : x_i ∈ V₀) (hx : x ∈ V₀) (hne : x ≠ x_i) {P : List V}
    (hP_sub : ∀ z ∈ P, z = v ⟨2 * i - 1, by omega⟩ ∨ z = x_i ∨
      z ∈ midSeg v (2 * i + 1) (2 * ℓ) ∨ z ∈ midSeg v 1 (2 * i₀ - 1)) :
    List.Disjoint P [x, v ⟨c - 1, by omega⟩] := fun _ hz1 hz2 ↦ by
  rcases by simpa using hz2 with rfl | h2 <;> rcases hP_sub _ hz1 with h1 | h1 | hm | hm
  · exact hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h1.symm ▸ hx)
  · exact hne h1
  · exact hblow.notMem_midSeg_of_mem_left hx (2 * i + 1) (2 * ℓ) hm
  · exact hblow.notMem_midSeg_of_mem_left hx 1 (2 * i₀ - 1) hm
  · have hval := congrArg Fin.val (hblow.injective_mid (h1.symm.trans h2)); dsimp at hval; omega
  · exact hblow.notMem_left_mid ⟨c - 1, by omega⟩ ((h2.symm.trans h1) ▸ hx_i)
  · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := c) hc1 hc_le (.inl hc_lt)
      (h2 ▸ hm)
  · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := c) hc1 hc_le (.inr hc_gt)
      (h2 ▸ hm)

private lemma fourCase_gt_out [DecidableEq V] {hℓ : 1 ≤ ℓ}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    {i i₀ : ℕ} (hi₀1 : 1 ≤ i₀) (hi_gt : i₀ + 1 < i) (hiℓ : i + 1 ≤ ℓ)
    {x_i x : V} (hx_i : x_i ∈ V₀) (hx : x ∈ V₀) (hne : x ≠ x_i)
    (hxi_2i : D.Adj x_i (v ⟨2 * i - 1, by omega⟩)) (hxi_next : D.Adj x_i (v ⟨2 * i, by omega⟩))
    (hx_prev : D.Adj x (v ⟨2 * i - 3, by omega⟩))
    (hlast_prev : D.Adj (v ⟨2 * ℓ - 1, by omega⟩) (v ⟨2 * i₀ - 2, by omega⟩))
    (harc : D.Adj (v ⟨2 * i₀ - 1, by omega⟩) (v ⟨2 * i - 3, by omega⟩))
    {U : Finset V} (hU_def : U = inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) Finset.univ \
      (V₀ ∪ blowupMidFinset v)) (hU_card : #V₀ + 3 ≤ #U) : False := by
  let v2i := v ⟨2 * i - 1, by omega⟩; let v2im2 := v ⟨2 * i - 3, by omega⟩
  let P := ([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * ℓ)) ++ midSegRev v (2 * i₀ - 1) 1
  obtain ⟨hP, hP_len, hP_head, hP_last, hP_sub⟩ :=
    fourCase_gt_prefix hblow hi₀1 hi_gt hiℓ hx_i hxi_2i hxi_next hlast_prev
  have hQ_pair := isAlternatingList_pair (b := true)
    (fun h ↦ hblow.notMem_left_mid ⟨2 * i - 3, by omega⟩ (h.symm ▸ hx)) hx_prev
  have hdisj1 : List.Disjoint P [x, v2im2] := fourCase_gt_disjoint_pair hblow hi₀1 hiℓ
    (c := 2 * i - 2) (by omega) (by omega) (by omega) (by omega) (by omega) hx_i hx hne hP_sub
  have hPQ := isAlternatingList_append_false_of_odd hP hQ_pair (by rw [hP_len]; omega) hdisj1
    (by rw [hP_last, List.head_cons]; exact hblow.adj_left_first hℓ hx)
  have hPQ_len : (P ++ [x, v2im2]).length = 2 * ℓ - 2 * i + 2 * i₀ + 3 := by
    rw [List.length_append, hP_len, List.length_cons, List.length_singleton]
  have hS := hblow.isAlternatingList_midSeg_even (a := 2 * i₀) (b := 2 * i - 3) (by omega)
    (Nat.mul_mod_right 2 i₀) (by omega) (by omega)
  have hS_len : (midSeg v (2 * i₀) (2 * i - 3)).length = 2 * i - 2 - 2 * i₀ := by
    rw [length_midSeg (by omega) (by omega)]; omega
  have hdisj2 : List.Disjoint (P ++ [x, v2im2]) (midSeg v (2 * i₀) (2 * i - 3)) :=
    fun _ hz1 hz2 ↦ by
      rcases List.mem_append.mp hz1 with hzP | hzQ
      · rcases hP_sub _ hzP with rfl | rfl | hm | hm
        · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i) (by omega)
            (by omega) (.inr (by omega)) hz2
        · exact hblow.notMem_midSeg_of_mem_left hx_i (2 * i₀) (2 * i - 3) hz2
        · exact disjoint_midSeg_midSeg hblow.injective_mid (.inr (by omega)) hm hz2
        · exact disjoint_midSeg_midSeg hblow.injective_mid (.inl (by omega)) hm hz2
      · rcases by simpa using hzQ with rfl | rfl
        · exact hblow.notMem_midSeg_of_mem_left hx (2 * i₀) (2 * i - 3) hz2
        · exact notMem_midSeg_of_not_interval hblow.injective_mid (c := 2 * i - 2) (by omega)
            (by omega) (.inr (by omega)) hz2
  let M := (P ++ [x, v2im2]) ++ midSeg v (2 * i₀) (2 * i - 3)
  have hM := isAlternatingList_append_false_of_odd hPQ hS (by rw [hPQ_len]; omega) hdisj2 (by
    rw [List.getLast_append_of_ne_nil _ hQ_pair.ne_nil,
      List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, head_midSeg]
    exact harc)
  have hM_len : M.length = 2 * ℓ + 1 := by
    dsimp only [M]; rw [List.length_append, hPQ_len, hS_len]; omega
  have hM_head : M.head hM.ne_nil = v2i := by
    dsimp only [M]; rw [List.head_append_of_ne_nil hPQ.ne_nil,
      List.head_append_of_ne_nil hP.ne_nil, hP_head]
  have hM_sub : ∀ z ∈ M, z ∈ V₀ ∪ blowupMidFinset v := fun z hz ↦ by
    rcases List.mem_append.mp hz with hzPQ | hm
    · rcases List.mem_append.mp hzPQ with hzP | hzQ
      · rcases hP_sub z hzP with rfl | rfl | hm | hm
        exacts [Finset.mem_union_right _ (mem_blowupMidFinset.mpr ⟨_, rfl⟩),
          Finset.mem_union_left _ hx_i,
          Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSeg hm),
          Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSeg hm)]
      · rcases by simpa using hzQ with rfl | rfl
        exacts [Finset.mem_union_left _ hx,
          Finset.mem_union_right _ (mem_blowupMidFinset.mpr ⟨_, rfl⟩)]
    · exact Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSeg hm)
  exact contra_maxV0_of_alternatingList (hℓ := hℓ) hmaxV₀ (by omega) (by omega)
    hU_def hU_card hM hM_len hM_head hM_sub

private lemma fourCase_gt_in [DecidableEq V] {hℓ : 1 ≤ ℓ}
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    {i i₀ : ℕ} (hi₀1 : 1 ≤ i₀) (hi_gt : i₀ + 1 < i) (hiℓ : i + 1 ≤ ℓ)
    {x_i x : V} (hx_i : x_i ∈ V₀) (hx : x ∈ V₀) (hne : x ≠ x_i)
    (hxi_2i : D.Adj x_i (v ⟨2 * i - 1, by omega⟩)) (hxi_next : D.Adj x_i (v ⟨2 * i, by omega⟩))
    (hlast_prev : D.Adj (v ⟨2 * ℓ - 1, by omega⟩) (v ⟨2 * i₀ - 2, by omega⟩))
    (hx_2i0 : D.Adj x (v ⟨2 * i₀ - 1, by omega⟩))
    (harc : D.Adj (v ⟨2 * i - 3, by omega⟩) (v ⟨2 * i₀ - 1, by omega⟩))
    {U : Finset V} (hU_def : U = inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) Finset.univ \
      (V₀ ∪ blowupMidFinset v)) (hU_card : #V₀ + 3 ≤ #U) : False := by
  let v2i := v ⟨2 * i - 1, by omega⟩; let v2i0 := v ⟨2 * i₀ - 1, by omega⟩
  let P := ([v2i, x_i] ++ midSeg v (2 * i + 1) (2 * ℓ)) ++ midSegRev v (2 * i₀ - 1) 1
  obtain ⟨hP, hP_len, hP_head, hP_last, hP_sub⟩ :=
    fourCase_gt_prefix hblow hi₀1 hi_gt hiℓ hx_i hxi_2i hxi_next hlast_prev
  have hQ_pair := isAlternatingList_pair (b := true)
    (fun h ↦ hblow.notMem_left_mid ⟨2 * i₀ - 1, by omega⟩ (h.symm ▸ hx)) hx_2i0
  have hdisj1 : List.Disjoint P [x, v2i0] := fourCase_gt_disjoint_pair hblow hi₀1 hiℓ
    (c := 2 * i₀) (by omega) (by omega) (by omega) (by omega) (by omega) hx_i hx hne hP_sub
  have hPQ := isAlternatingList_append_false_of_odd hP hQ_pair (by rw [hP_len]; omega) hdisj1
    (by rw [hP_last, List.head_cons]; exact hblow.adj_left_first hℓ hx)
  have hPQ_len : (P ++ [x, v2i0]).length = 2 * ℓ - 2 * i + 2 * i₀ + 3 := by
    rw [List.length_append, hP_len, List.length_cons, List.length_singleton]
  have hS := hblow.isAlternatingList_midSegRev_even (a := 2 * i₀ + 1) (b := 2 * i - 2) (by omega)
    (by omega) (by omega) (by omega)
  have hS_len : (midSegRev v (2 * i - 2) (2 * i₀ + 1)).length = 2 * i - 2 - 2 * i₀ := by
    rw [length_midSegRev (by omega) (by omega)]; omega
  have hdisj2 : List.Disjoint (P ++ [x, v2i0]) (midSegRev v (2 * i - 2) (2 * i₀ + 1)) :=
    fun _ hz1 hz2 ↦ by
      rcases List.mem_append.mp hz1 with hzP | hzQ
      · rcases hP_sub _ hzP with rfl | rfl | hm | hm
        · exact notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i) (by omega)
            (by omega) (.inr (by omega)) hz2
        · exact hblow.notMem_midSegRev_of_mem_left hx_i (2 * i - 2) (2 * i₀ + 1) hz2
        · exact disjoint_midSeg_midSegRev hblow.injective_mid (.inr (by omega)) hm hz2
        · exact disjoint_midSeg_midSegRev hblow.injective_mid (.inl (by omega)) hm hz2
      · rcases by simpa using hzQ with rfl | rfl
        · exact hblow.notMem_midSegRev_of_mem_left hx (2 * i - 2) (2 * i₀ + 1) hz2
        · exact notMem_midSegRev_of_not_interval hblow.injective_mid (c := 2 * i₀) (by omega)
            (by omega) (.inl (by omega)) hz2
  let M := (P ++ [x, v2i0]) ++ midSegRev v (2 * i - 2) (2 * i₀ + 1)
  have hM := isAlternatingList_append_false_of_odd hPQ hS (by rw [hPQ_len]; omega) hdisj2 (by
    rw [List.getLast_append_of_ne_nil _ hQ_pair.ne_nil,
      List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, head_midSegRev (by omega)]
    simpa [show 2 * i - 2 - 1 = 2 * i - 3 by omega] using harc)
  have hM_len : M.length = 2 * ℓ + 1 := by
    dsimp only [M]; rw [List.length_append, hPQ_len, hS_len]; omega
  have hM_head : M.head hM.ne_nil = v2i := by
    dsimp only [M]; rw [List.head_append_of_ne_nil hPQ.ne_nil,
      List.head_append_of_ne_nil hP.ne_nil, hP_head]
  have hM_sub : ∀ z ∈ M, z ∈ V₀ ∪ blowupMidFinset v := fun z hz ↦ by
    rcases List.mem_append.mp hz with hzPQ | hm
    · rcases List.mem_append.mp hzPQ with hzP | hzQ
      · rcases hP_sub z hzP with rfl | rfl | hm | hm
        exacts [Finset.mem_union_right _ (mem_blowupMidFinset.mpr ⟨_, rfl⟩),
          Finset.mem_union_left _ hx_i,
          Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSeg hm),
          Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSeg hm)]
      · rcases by simpa using hzQ with rfl | rfl
        exacts [Finset.mem_union_left _ hx,
          Finset.mem_union_right _ (mem_blowupMidFinset.mpr ⟨_, rfl⟩)]
    · exact Finset.mem_union_right _ (mem_blowupMidFinset_of_mem_midSegRev hm)
  exact contra_maxV0_of_alternatingList (hℓ := hℓ) hmaxV₀ (by omega) (by omega)
    hU_def hU_card hM hM_len hM_head hM_sub

private lemma twoFatEnds_contra_of_maxV0 (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀)
    (hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀)
    (hno_two : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → 2 ≤ #V₀' → #V_last' ≤ 1) : False := by
  classical
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨i₀, hi₀⟩ := clm_i0_of_no_right_two hD hk hpseudo hmax hlt hblow
    fun U _ hblowU ↦ absurd (hno_two V₀ v U hblowU hV₀) (by omega)
  obtain ⟨hi₀1, hi₀ℓ⟩ := hi₀.bounds
  have hnot_surp := not_isLeftSurplus_of_isExcess hD hk hpseudo hmax hlt hblow hV₀ hmaxV₀ hi₀
  obtain ⟨_, hlast_prev, _, _, hV₀_in⟩ :=
    excess_structure hD hk hpseudo hmax hlt hblow hV₀ hmaxV₀ hi₀
  obtain ⟨i, hi, hadj⟩ := clm_podd hD hk hpseudo hmax hlt hblow hV₀ hmaxV₀ hno_two hi₀
  have hi_surp := (mem_heavyLeftSurplusIndices.mp hi).2.2.1
  obtain ⟨hi2, hi_le, hsum_eq⟩ :=
    heavyLeftSurplusIndices_subset_bounds hD hpseudo hmax hlt hblow hV₀ hi
  have hi_ne_i0 : i ≠ i₀ := fun h ↦ hnot_surp (h ▸ hi_surp)
  have hi_ne_succ : i ≠ i₀ + 1 := fun h ↦ by
    have heq : v ⟨2 * i₀ - 1, by omega⟩ = v ⟨2 * i - 3, by omega⟩ :=
      congrArg v (Fin.ext (by dsimp; omega))
    rcases hadj with h1 | h1 <;> exact hD.isLoopless.not_adj_self _ (heq ▸ h1)
  obtain ⟨x_i, hx_i, hxi_2i⟩ :=
    (lem_property_c_existsUnique_inNeighbor hD hpseudo hmax hlt hblow hi_surp).exists
  obtain ⟨x, hx_er⟩ := Finset.card_pos.mp
    (by have := Finset.pred_card_le_card_erase (s := V₀) (a := x_i); omega : 0 < #(V₀.erase x_i))
  obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx_er
  have hxi_next := lem_property_c_adj_next hD hpseudo hmax hlt hblow hi_surp x_i hx_i
  have hx_next := lem_property_c_adj_next hD hpseudo hmax hlt hblow hi_surp x hx
  have hsum_d : 2 * #V₀ + 1 ≤
      arcCountBetween D V₀ {v ⟨2 * i - 3, by omega⟩, v ⟨2 * i - 2, by omega⟩} +
      arcCountBetween D V₀ {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} := by
    rw [phiLeft_of_mem ⟨by omega, by omega⟩, phiLeft_of_mem ⟨by omega, by omega⟩,
      show (⟨2 * (i - 1) - 1, by omega⟩ : Fin (2 * ℓ)) = ⟨2 * i - 3, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨2 * (i - 1), by omega⟩ : Fin (2 * ℓ)) = ⟨2 * i - 2, by omega⟩ from
        Fin.ext (by dsimp; omega)] at hsum_eq
    omega
  have hx_prev := (lem_property_d_add hD hpseudo hmax hlt hblow hV₀ hi_surp hsum_d).2 x hx
  have hI_ge := card_heavyLeftSurplusIndices_ge hD hk hpseudo hmax hlt hblow hV₀
  have hU_ge := lem_property_h_inNeighbors_of_subset hD hk hpseudo hmax hlt hblow hV₀
    (fun _ hj ↦ (mem_heavyLeftSurplusIndices.mp hj).2.2.1) hi_surp
  let U := inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) Finset.univ \ (V₀ ∪ blowupMidFinset v)
  have hU_card : #V₀ + 3 ≤ #U := by dsimp only [U] at *; omega
  rcases hadj with h_out | h_in <;> rcases show i < i₀ ∨ i₀ + 1 < i by omega with hlt_i | hgt_i
  · exact fourCase_lt_out (hℓ := hℓ) hblow hmaxV₀ hi2 hlt_i hi₀ℓ hx_i hx hne hxi_2i hxi_next
      hx_prev hlast_prev h_out rfl hU_card
  · exact fourCase_gt_out (hℓ := hℓ) hblow hmaxV₀ hi₀1 hgt_i (by omega) hx_i hx hne hxi_2i
      hxi_next hx_prev hlast_prev h_out rfl hU_card
  · exact fourCase_lt_in (hℓ := hℓ) hblow hmaxV₀ hi2 hlt_i hi₀ℓ hx_i hx hne hxi_2i hx_next
      hlast_prev (hV₀_in x hx) h_in rfl hU_card
  · exact fourCase_gt_in (hℓ := hℓ) hblow hmaxV₀ hi₀1 hgt_i (by omega) hx_i hx hne hxi_2i hxi_next
      hlast_prev (hV₀_in x hx) h_in rfl hU_card

end FourCaseContradiction

/-! ### Section 3: Lemma 2.4 -/

section TwoFatEnds

private lemma exists_two_le_both_of_exists_two_le_left {V : Type*} [Fintype V] {D : Digraph V}
    {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hex : ∃ (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀ v V_last ∧ 2 ≤ #V₀) :
    ∃ (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀ v V_last ∧ 2 ≤ #V₀ ∧ 2 ≤ #V_last := by
  classical
  by_contra hno
  push Not at hno
  have hno_two : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → 2 ≤ #V₀' → #V_last' ≤ 1 := by
    intro V₀' v' V_last' hblow' hV₀'
    have := hno V₀' v' V_last' hblow' hV₀'
    omega
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m ↦
    ∃ (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀ v V_last ∧ 2 ≤ #V₀ ∧ #V₀ = m
  have hS_ne : S.Nonempty := by
    obtain ⟨V₀, v, V_last, hblow, hV₀⟩ := hex
    exact ⟨#V₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_univ V₀)), V₀, v, V_last, hblow, hV₀, rfl⟩⟩
  obtain ⟨_, hmax_mem⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  obtain ⟨V₀, v, V_last, hblow, hV₀, hcard_eq⟩ := hmax_mem
  have hmaxV₀ : ∀ (V₀' : Finset V) (v' : Fin (2 * ℓ) → V) (V_last' : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀' v' V_last' → #V₀' ≤ #V₀ := by
    intro V₀' v' V_last' hblow'
    by_cases hV₀' : 2 ≤ #V₀'
    · have hm' : #V₀' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ V₀')),
          V₀', v', V_last', hblow', hV₀', rfl⟩
      exact (Finset.le_max' S #V₀' hm').trans_eq hcard_eq.symm
    · omega
  exact twoFatEnds_contra_of_maxV0 hD hk hpseudo hmax hlt hblow hV₀ hmaxV₀ hno_two

/-- Lemma 2.4: every finite oriented digraph `D` with minimum
pseudo-semidegree at least `k ≥ 1` whose longest antipath has odd length `2 * ℓ + 1 < 2 * k - 1`
admits a two-end antipath blow-up `V₀ v₁ ... v_{2ℓ} V_last` with `2 ≤ #V₀` and `2 ≤ #V_last`. -/
theorem exists_isTwoEndAntipathBlowup_two_le_both {V : Type*} [Fintype V] {D : Digraph V}
    {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1) :
    ∃ (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀ v V_last ∧ 2 ≤ #V₀ ∧ 2 ≤ #V_last := by
  rcases exists_isTwoEndAntipathBlowup_two_le_left_or_reverse hD hk hpseudo hmax hlt with
    hex | hex_rev
  · exact exists_two_le_both_of_exists_two_le_left hD hk hpseudo hmax hlt hex
  · obtain ⟨V₀, v, V_last, hblow, hV₀, hV_last⟩ :=
      exists_two_le_both_of_exists_two_le_left (isOriented_reverse_iff.mpr hD) hk
        (by simpa [minPseudoSemidegree_reverse] using hpseudo)
        (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hex_rev
    exact ⟨V_last, v ∘ Fin.rev, V₀, isTwoEndAntipathBlowup_reverse_iff.mp hblow, hV_last, hV₀⟩

end TwoFatEnds

end Papers.arxiv_2607_24738
