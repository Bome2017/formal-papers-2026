module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Dochtermann, Bennet Goeckner, Marta
   Pavelka, "Chordality, syzygies, and shellability for hypergraphic analogues of interval
   graphs", arXiv:2606.28610, https://arxiv.org/abs/2606.28610. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28610.UnderclosedCointerval
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

/-!
# Lexicographic Shellings of Dual Complexes of Underclosed Clutters

Formalization of Section 5 of Dochtermann–Goeckner–Pavelka (`arXiv:2606.28610`):
- Adjacent facets `IsAdjacent` and the pure shelling move characterization
  `isShellingOrder_iff_adjacent`.
- Lexicographic order `LexLt` on finite subsets, smallest and second-smallest missing vertices
  `smallestMissing` (`p_F`) and `secondSmallestMissing` (`q_F`), initial and final segments
  `initSet` (`\init(F)`) and `finSet` (`\fin(F)`), and the bumping operation `bumpFacet` (`F(j)`).
- Properties of `F(j)` (`bumpFacet_properties`) and facet
  preservation under bumping elements of `\fin(F)` (`compl_bumpFacet_notMem_edges`).
- Main theorem: the dual complex `dual H` of a uniform underclosed clutter `H` is
  lexicographically shellable with respect to the underclosed vertex ordering
  (`dual_isLexShellable_of_isUnderclosedWith`, `dual_isLexShellable_of_isUnderclosed`).
- Homology facets in the lexicographic shelling (`isHomologyFacet_of_ge_three`).

## Main declarations

- `Papers.arxiv_2606_28610.IsAdjacent`,
  `Papers.arxiv_2606_28610.isShellingOrder_iff_adjacent`.
- `Papers.arxiv_2606_28610.LexLt`, `Papers.arxiv_2606_28610.lexLt_iff_orderEmbOfFin`.
- `Papers.arxiv_2606_28610.smallestMissing`, `Papers.arxiv_2606_28610.secondSmallestMissing`,
  `Papers.arxiv_2606_28610.initSet`, `Papers.arxiv_2606_28610.finSet`,
  `Papers.arxiv_2606_28610.bumpPred`, `Papers.arxiv_2606_28610.bumpFacet`.
- `Papers.arxiv_2606_28610.bumpFacet_properties`,
  `Papers.arxiv_2606_28610.compl_bumpFacet_notMem_edges`.
- `Papers.arxiv_2606_28610.IsLexShellingOrder`, `Papers.arxiv_2606_28610.IsLexShellable`,
  `Papers.arxiv_2606_28610.dual_isLexShellable_of_isUnderclosedWith`,
  `Papers.arxiv_2606_28610.dual_isLexShellable_of_isUnderclosed`.
- `Papers.arxiv_2606_28610.isHomologyFacet_of_ge_three`.

## Source correspondence

- `Interval_ArXiv.tex` (`arXiv:2606.28610`):
  - Section 5 (`\label{rem:pure_shell}`, lines 709–713): `IsAdjacent`,
    `isShellingOrder_iff_adjacent`.
  - Section 5 (`\label{defn:F(j)}`, lines 715–730): `smallestMissing`, `secondSmallestMissing`,
    `initSet`, `finSet`, `bumpPred`, `bumpFacet`.
  - Section 5 (`\label{lem:F(j)_properties}`, lines 734–741): `bumpFacet_properties`.
  - Section 5 (`\label{lem:bumping}`, lines 747–758): `compl_bumpFacet_notMem_edges`.
  - Section 5 (`\label{thm:DualIsLexShell}`, lines 705–810): `IsLexShellingOrder`,
    `IsLexShellable`, `dual_isLexShellable_of_isUnderclosedWith`,
    `dual_isLexShellable_of_isUnderclosed`.
  - Section 5 (`\label{rem:homology}`, lines 836–841): `isHomologyFacet_of_ge_three`.

## Formalization Notes

- `Interval_ArXiv.tex:738` (Lemma `\ref{lem:F(j)_properties}`, bullet 2) writes `|F(j) ∩ F| = d`
  where `|F| = d` (line 700), whereas `|F(j) ∩ F| = d - 1`. Formalized with the exact identity
  `(bumpFacet F j h ∩ F).card = F.card - 1`.
-/

@[expose] public section

namespace Papers.arxiv_2606_28610

section LexShelling

variable {V : Type*}

/-- Two finite sets `F` and `G` are *adjacent* (Section 5, line 709) if they differ by a single
element on each side: `|F \ G| = 1` and `|G \ F| = 1`. -/
def IsAdjacent [DecidableEq V] (F G : Finset V) : Prop :=
  (F \ G).card = 1 ∧ (G \ F).card = 1

theorem isAdjacent_insert_erase [DecidableEq V] {F : Finset V} {i j : V}
    (hj : j ∈ F) (hi : i ∉ F) :
    IsAdjacent (insert i (F.erase j)) F := by
  have h1 : insert i (F.erase j) \ F = {i} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, hxF⟩, hxnot⟩
      · rfl
      · exact absurd hxF hxnot
    · rintro rfl
      exact ⟨Or.inl rfl, hi⟩
  have h2 : F \ insert i (F.erase j) = {j} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hxF, hnot⟩
      by_contra hxj
      exact hnot (Or.inr ⟨hxj, hxF⟩)
    · rintro rfl
      refine ⟨hj, ?_⟩
      rintro (rfl | ⟨hjj, _⟩)
      · exact hi hj
      · exact hjj rfl
  simp [IsAdjacent, h1, h2]

theorem inter_insert_erase_card [DecidableEq V] {F : Finset V} {i j : V}
    (hj : j ∈ F) (hi : i ∉ F) :
    (insert i (F.erase j) ∩ F).card = F.card - 1 := by
  have heq : insert i (F.erase j) ∩ F = F.erase j := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | h, hxF⟩
      · exact absurd hxF hi
      · exact h
    · rintro ⟨hxj, hxF⟩
      exact ⟨Or.inr ⟨hxj, hxF⟩, hxF⟩
  rw [heq, Finset.card_erase_of_mem hj]

/-- **Pure shelling move characterization** (`\label{rem:pure_shell}`, Section 5, lines 711–713):
an ordering `F_0, ..., F_{m-1}` of `d`-dimensional facets (each of cardinality `d + 1`) is a
shelling order if and only if for every `i < j` and every nonempty face `σ ⊆ F_i ∩ F_j`, there
exists `k < j` such that `σ ⊆ F_k` and `F_k` is adjacent to `F_j`. -/
theorem isShellingOrder_iff_adjacent [DecidableEq V] {d m : ℕ} {F : Fin m → Finset V}
    (hpure : ∀ j : Fin m, (F j).card = d + 1) :
    PreAbstractSimplicialComplex.IsShellingOrder d F ↔
      ∀ i j : Fin m, i < j → ∀ σ : Finset V, σ ⊆ F i → σ ⊆ F j →
        ∃ k : Fin m, k < j ∧ σ ⊆ F k ∧ IsAdjacent (F k) (F j) := by
  rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset]
  constructor
  · rintro ⟨_, h⟩ i j hij σ hσi hσj
    obtain ⟨k, x, hkj, hxF, hsub, hinter⟩ := h i j hij
    refine ⟨k, hkj,
      ((Finset.subset_inter hσi hσj).trans hsub).trans Finset.inter_subset_left, ?_, ?_⟩
    · have hsum := Finset.card_sdiff_add_card_inter (F k) (F j)
      rw [hinter, Finset.card_erase_of_mem hxF, hpure k, hpure j] at hsum
      omega
    · have hsum := Finset.card_sdiff_add_card_inter (F j) (F k)
      rw [Finset.inter_comm, hinter, Finset.card_erase_of_mem hxF, hpure j] at hsum
      omega
  · intro h
    refine ⟨hpure, fun i j hij ↦ ?_⟩
    obtain ⟨k, hkj, hσk, hadj⟩ := h i j hij (F i ∩ F j)
      Finset.inter_subset_left Finset.inter_subset_right
    obtain ⟨x, hx_sdiff⟩ := Finset.card_eq_one.mp hadj.2
    have hxF : x ∈ F j := (Finset.mem_sdiff.mp (hx_sdiff ▸ Finset.mem_singleton_self x)).1
    have hx_not_k : x ∉ F k := (Finset.mem_sdiff.mp (hx_sdiff ▸ Finset.mem_singleton_self x)).2
    have hinter : F k ∩ F j = (F j).erase x := by
      have hsub : F k ∩ F j ⊆ (F j).erase x := by
        intro z hz
        rw [Finset.mem_inter] at hz
        refine Finset.mem_erase.mpr ⟨?_, hz.2⟩
        rintro rfl
        exact hx_not_k hz.1
      have hsum := Finset.card_sdiff_add_card_inter (F k) (F j)
      rw [hadj.1, hpure k] at hsum
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem hxF, hpure j]
      omega
    refine ⟨k, x, hkj, hxF, ?_, hinter⟩
    rw [hinter]
    intro z hz
    have hzk := hσk hz
    have hzj := (Finset.mem_inter.mp hz).2
    exact Finset.mem_erase.mpr ⟨fun hzx ↦ hx_not_k (hzx ▸ hzk), hzj⟩

/-- Strict lexicographic order on finite subsets of a linearly ordered type `V`: `F <_{lex} G`
when the smallest element in which `F` and `G` differ belongs to `F` (so its sorted increasing
enumeration is lexicographically smaller than that of `G`). -/
def LexLt [LinearOrder V] [DecidableEq V] (F G : Finset V) : Prop :=
  ∃ h : (symmDiff F G).Nonempty, (symmDiff F G).min' h ∈ F

theorem lexLt_irrefl [LinearOrder V] [DecidableEq V] (F : Finset V) : ¬ LexLt F F := by
  rintro ⟨hne, _⟩
  rw [symmDiff_self] at hne
  exact Finset.not_nonempty_empty hne

theorem lexLt_trans [LinearOrder V] [DecidableEq V] {F G H : Finset V}
    (hFG : LexLt F G) (hGH : LexLt G H) : LexLt F H := by
  obtain ⟨h1, hxF⟩ := hFG
  obtain ⟨h2, hyG⟩ := hGH
  let x := (symmDiff F G).min' h1
  let y := (symmDiff G H).min' h2
  have hx_sd : x ∈ symmDiff F G := Finset.min'_mem _ h1
  have hy_sd : y ∈ symmDiff G H := Finset.min'_mem _ h2
  have hx_not_G : x ∉ G := by
    rw [Finset.mem_symmDiff] at hx_sd
    rcases hx_sd with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd hxF h
  have hy_not_H : y ∉ H := by
    rw [Finset.mem_symmDiff] at hy_sd
    rcases hy_sd with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd hyG h
  rcases lt_trichotomy x y with hxy | hxy_eq | hyx
  · have hx_not_sd2 : x ∉ symmDiff G H := fun h ↦ not_lt_of_ge (Finset.min'_le _ x h) hxy
    have hx_not_H : x ∉ H := by
      intro hxH
      exact hx_not_sd2 (Finset.mem_symmDiff.mpr (Or.inr ⟨hxH, hx_not_G⟩))
    have hx_sd3 : x ∈ symmDiff F H := Finset.mem_symmDiff.mpr (Or.inl ⟨hxF, hx_not_H⟩)
    refine ⟨⟨x, hx_sd3⟩, ?_⟩
    have hmin_eq : (symmDiff F H).min' ⟨x, hx_sd3⟩ = x := by
      apply le_antisymm (Finset.min'_le _ x hx_sd3)
      refine Finset.le_min' _ _ _ fun z hz ↦ ?_
      by_contra hzx
      rw [not_le] at hzx
      have hz1 : z ∉ symmDiff F G := fun h ↦ not_lt_of_ge (Finset.min'_le _ z h) hzx
      have hz2 : z ∉ symmDiff G H := fun h ↦ not_lt_of_ge (Finset.min'_le _ z h) (hzx.trans hxy)
      rw [Finset.mem_symmDiff] at hz hz1 hz2
      tauto
    rwa [hmin_eq]
  · exact absurd (hxy_eq ▸ hyG) hx_not_G
  · have hy_not_sd1 : y ∉ symmDiff F G := fun h ↦ not_lt_of_ge (Finset.min'_le _ y h) hyx
    have hy_in_F : y ∈ F := by
      by_contra hy_not_F
      exact hy_not_sd1 (Finset.mem_symmDiff.mpr (Or.inr ⟨hyG, hy_not_F⟩))
    have hy_sd3 : y ∈ symmDiff F H := Finset.mem_symmDiff.mpr (Or.inl ⟨hy_in_F, hy_not_H⟩)
    refine ⟨⟨y, hy_sd3⟩, ?_⟩
    have hmin_eq : (symmDiff F H).min' ⟨y, hy_sd3⟩ = y := by
      apply le_antisymm (Finset.min'_le _ y hy_sd3)
      refine Finset.le_min' _ _ _ fun z hz ↦ ?_
      by_contra hzy
      rw [not_le] at hzy
      have hz1 : z ∉ symmDiff F G := fun h ↦ not_lt_of_ge (Finset.min'_le _ z h) (hzy.trans hyx)
      have hz2 : z ∉ symmDiff G H := fun h ↦ not_lt_of_ge (Finset.min'_le _ z h) hzy
      rw [Finset.mem_symmDiff] at hz hz1 hz2
      tauto
    rwa [hmin_eq]

theorem lexLt_total [LinearOrder V] [DecidableEq V] {F G : Finset V} (hne : F ≠ G) :
    LexLt F G ∨ LexLt G F := by
  have hsd_ne : (symmDiff F G).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne (symmDiff_eq_bot.mp h0)
  let x := (symmDiff F G).min' hsd_ne
  have hx_sd := Finset.min'_mem (symmDiff F G) hsd_ne
  by_cases hxF : x ∈ F
  · exact Or.inl ⟨hsd_ne, hxF⟩
  · right
    have hxG : x ∈ G := by
      rcases Finset.mem_symmDiff.mp hx_sd with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hxF
      · exact h
    have hsd_comm : (symmDiff G F).Nonempty := by rwa [symmDiff_comm]
    refine ⟨hsd_comm, ?_⟩
    have hmin_eq : (symmDiff G F).min' hsd_comm = x := by
      simp [x, symmDiff_comm]
    rwa [hmin_eq]

theorem lexLt_compl_iff [LinearOrder V] [Fintype V] [DecidableEq V] (F G : Finset V) :
    LexLt (Finset.univ \ G) (Finset.univ \ F) ↔ LexLt F G := by
  have hsd : symmDiff (Finset.univ \ G) (Finset.univ \ F) = symmDiff F G := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  constructor
  · rintro ⟨hne, hx⟩
    have hne' : (symmDiff F G).Nonempty := hsd ▸ hne
    refine ⟨hne', ?_⟩
    have hmin_eq : (symmDiff F G).min' hne' =
        (symmDiff (Finset.univ \ G) (Finset.univ \ F)).min' hne := by
      simp only [hsd]
    rw [hmin_eq]
    have hx_sd : (symmDiff (Finset.univ \ G) (Finset.univ \ F)).min' hne ∈ symmDiff F G :=
      hsd ▸ Finset.min'_mem _ hne
    rw [Finset.mem_symmDiff] at hx_sd
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    rcases hx_sd with ⟨hF, _⟩ | ⟨hG, _⟩
    · exact hF
    · exact absurd hG hx
  · rintro ⟨hne, hx⟩
    have hne' : (symmDiff (Finset.univ \ G) (Finset.univ \ F)).Nonempty := hsd.symm ▸ hne
    refine ⟨hne', ?_⟩
    have hmin_eq : (symmDiff (Finset.univ \ G) (Finset.univ \ F)).min' hne' =
        (symmDiff F G).min' hne := by
      simp only [hsd]
    rw [hmin_eq]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    have hx_sd := Finset.min'_mem _ hne
    rw [Finset.mem_symmDiff] at hx_sd
    rcases hx_sd with ⟨_, hnotG⟩ | ⟨_, hnotF⟩
    · exact hnotG
    · exact absurd hx hnotF

/-- Equivalence between `LexLt` and lexicographic comparison of sorted enumerations
`orderEmbOfFin` (Section 5, line 700). -/
theorem lexLt_iff_orderEmbOfFin [LinearOrder V] [DecidableEq V] {d : ℕ} {F G : Finset V}
    (hF : F.card = d) (hG : G.card = d) :
    LexLt F G ↔ ∃ idx : Fin d,
      (∀ t : Fin d, t < idx → F.orderEmbOfFin hF t = G.orderEmbOfFin hG t) ∧
      F.orderEmbOfFin hF idx < G.orderEmbOfFin hG idx := by
  constructor
  · rintro ⟨hsd_ne, hxF⟩
    let x := (symmDiff F G).min' hsd_ne
    have hx_sd := Finset.min'_mem _ hsd_ne
    have hx_not_G : x ∉ G := by
      rw [Finset.mem_symmDiff] at hx_sd
      rcases hx_sd with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd hxF h
    have hx_range : x ∈ Set.range (F.orderEmbOfFin hF) := by
      rw [Finset.range_orderEmbOfFin]; exact hxF
    obtain ⟨idx, hidx⟩ := hx_range
    refine ⟨idx, ?_, ?_⟩
    · suffices h_prefix : ∀ k : ℕ, (hk : k ≤ idx.1) →
          ∀ t : Fin d, t.1 < k → F.orderEmbOfFin hF t = G.orderEmbOfFin hG t from
        fun t ht ↦ h_prefix idx.1 le_rfl t ht
      intro k
      induction k with
      | zero => intro _ t ht; omega
      | succ k ih =>
        intro hk t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq_t
        · exact ih (by omega) t hlt
        · have ht_lt_idx : t < idx := Fin.lt_def.mpr (by omega)
          have hft_lt_x : F.orderEmbOfFin hF t < x := by
            rw [← hidx]; exact (F.orderEmbOfFin hF).lt_iff_lt.mpr ht_lt_idx
          have hft_in_G : F.orderEmbOfFin hF t ∈ G := by
            by_contra hnotG
            have hsd_mem : F.orderEmbOfFin hF t ∈ symmDiff F G :=
              Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.orderEmbOfFin_mem F hF t, hnotG⟩)
            exact not_lt_of_ge (Finset.min'_le _ _ hsd_mem) hft_lt_x
          have hgt_in_F : G.orderEmbOfFin hG t ∈ F := by
            by_contra hnotF
            have hsd_mem : G.orderEmbOfFin hG t ∈ symmDiff F G :=
              Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.orderEmbOfFin_mem G hG t, hnotF⟩)
            have hle_x : x ≤ G.orderEmbOfFin hG t := Finset.min'_le _ _ hsd_mem
            obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin (s := G) (h := hG)).symm.subset hft_in_G
            have hst : t ≤ s := by
              by_contra hlt_st
              rw [not_le] at hlt_st
              have heq := ih (by omega) s (heq_t ▸ Fin.lt_def.mp hlt_st)
              exact lt_irrefl _ (((F.orderEmbOfFin hF).injective (heq.trans hs)) ▸ hlt_st)
            exact not_lt_of_ge ((G.orderEmbOfFin hG).monotone hst)
              (hs ▸ hft_lt_x.trans_le hle_x)
          obtain ⟨s₁, hs₁⟩ := (Finset.range_orderEmbOfFin (s := G) (h := hG)).symm.subset hft_in_G
          obtain ⟨s₂, hs₂⟩ := (Finset.range_orderEmbOfFin (s := F) (h := hF)).symm.subset hgt_in_F
          have hts₁ : t ≤ s₁ := by
            by_contra hlt_st; rw [not_le] at hlt_st
            have heq := ih (by omega) s₁ (heq_t ▸ Fin.lt_def.mp hlt_st)
            exact lt_irrefl _ (((F.orderEmbOfFin hF).injective (heq.trans hs₁)) ▸ hlt_st)
          have hts₂ : t ≤ s₂ := by
            by_contra hlt_st; rw [not_le] at hlt_st
            have heq := ih (by omega) s₂ (heq_t ▸ Fin.lt_def.mp hlt_st)
            exact lt_irrefl _ (((G.orderEmbOfFin hG).injective (heq.symm.trans hs₂)) ▸ hlt_st)
          apply le_antisymm
          · exact hs₂ ▸ (F.orderEmbOfFin hF).monotone hts₂
          · exact hs₁ ▸ (G.orderEmbOfFin hG).monotone hts₁
    · rw [hidx]
      by_contra hge
      rw [not_lt] at hge
      rcases eq_or_lt_of_le hge with heq | hlt_gx
      · exact hx_not_G (heq ▸ Finset.orderEmbOfFin_mem G hG idx)
      · have hgx_in_F : G.orderEmbOfFin hG idx ∈ F := by
          by_contra hnotF
          have hsd_mem : G.orderEmbOfFin hG idx ∈ symmDiff F G :=
            Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.orderEmbOfFin_mem G hG idx, hnotF⟩)
          exact not_lt_of_ge (Finset.min'_le _ _ hsd_mem) hlt_gx
        obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin (s := F) (h := hF)).symm.subset hgx_in_F
        have hlt_fs : F.orderEmbOfFin hF s < F.orderEmbOfFin hF idx := by
          rw [hs, hidx]; exact hlt_gx
        have hs_lt_idx : s < idx := (F.orderEmbOfFin hF).lt_iff_lt.mp hlt_fs
        have h_agree : F.orderEmbOfFin hF s = G.orderEmbOfFin hG s := by
          have h_pref : ∀ k : ℕ, k ≤ idx.1 →
              ∀ t : Fin d, t.1 < k → F.orderEmbOfFin hF t = G.orderEmbOfFin hG t := by
            intro k
            induction k with
            | zero => intro _ t ht; omega
            | succ k ih =>
              intro hk t ht
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq_t
              · exact ih (by omega) t hlt
              · have ht_lt_idx : t < idx := Fin.lt_def.mpr (by omega)
                have hft_lt_x : F.orderEmbOfFin hF t < x := by
                  rw [← hidx]; exact (F.orderEmbOfFin hF).lt_iff_lt.mpr ht_lt_idx
                have hft_in_G : F.orderEmbOfFin hF t ∈ G := by
                  by_contra hnotG
                  exact not_lt_of_ge (Finset.min'_le _ _ (Finset.mem_symmDiff.mpr
                    (Or.inl ⟨Finset.orderEmbOfFin_mem F hF t, hnotG⟩))) hft_lt_x
                have hgt_in_F : G.orderEmbOfFin hG t ∈ F := by
                  by_contra hnotF
                  have hle_x : x ≤ G.orderEmbOfFin hG t := Finset.min'_le _ _
                    (Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.orderEmbOfFin_mem G hG t, hnotF⟩))
                  obtain ⟨s', hs'⟩ :=
                    (Finset.range_orderEmbOfFin (s := G) (h := hG)).symm.subset hft_in_G
                  have hst : t ≤ s' := by
                    by_contra hlt_st; rw [not_le] at hlt_st
                    have heq := ih (by omega) s' (heq_t ▸ Fin.lt_def.mp hlt_st)
                    exact lt_irrefl _ (((F.orderEmbOfFin hF).injective (heq.trans hs')) ▸ hlt_st)
                  exact not_lt_of_ge ((G.orderEmbOfFin hG).monotone hst)
                    (hs' ▸ hft_lt_x.trans_le hle_x)
                obtain ⟨s₁, hs₁⟩ :=
                  (Finset.range_orderEmbOfFin (s := G) (h := hG)).symm.subset hft_in_G
                obtain ⟨s₂, hs₂⟩ :=
                  (Finset.range_orderEmbOfFin (s := F) (h := hF)).symm.subset hgt_in_F
                have hts₁ : t ≤ s₁ := by
                  by_contra hlt_st; rw [not_le] at hlt_st
                  have heq := ih (by omega) s₁ (heq_t ▸ Fin.lt_def.mp hlt_st)
                  exact lt_irrefl _ (((F.orderEmbOfFin hF).injective (heq.trans hs₁)) ▸ hlt_st)
                have hts₂ : t ≤ s₂ := by
                  by_contra hlt_st; rw [not_le] at hlt_st
                  have heq := ih (by omega) s₂ (heq_t ▸ Fin.lt_def.mp hlt_st)
                  exact lt_irrefl _
                    (((G.orderEmbOfFin hG).injective (heq.symm.trans hs₂)) ▸ hlt_st)
                apply le_antisymm
                · exact hs₂ ▸ (F.orderEmbOfFin hF).monotone hts₂
                · exact hs₁ ▸ (G.orderEmbOfFin hG).monotone hts₁
          exact h_pref idx.1 le_rfl s hs_lt_idx
        exact absurd ((G.orderEmbOfFin hG).injective (h_agree.symm.trans hs)) (ne_of_lt hs_lt_idx)
  · rintro ⟨idx, hagree, hlt⟩
    let x := F.orderEmbOfFin hF idx
    have hxF : x ∈ F := Finset.orderEmbOfFin_mem F hF idx
    have hx_not_G : x ∉ G := by
      intro hxG
      obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin (s := G) (h := hG)).symm.subset hxG
      rcases lt_trichotomy s idx with hsi | rfl | his
      · rw [← hagree s hsi] at hs
        exact absurd ((F.orderEmbOfFin hF).injective hs) (ne_of_lt hsi)
      · exact lt_irrefl _ (hs.symm ▸ hlt)
      · exact not_lt_of_ge ((G.orderEmbOfFin hG).monotone (le_of_lt his)) (hs.symm ▸ hlt)
    have hsd_mem : x ∈ symmDiff F G := Finset.mem_symmDiff.mpr (Or.inl ⟨hxF, hx_not_G⟩)
    refine ⟨⟨x, hsd_mem⟩, ?_⟩
    have hmin_eq : (symmDiff F G).min' ⟨x, hsd_mem⟩ = x := by
      apply le_antisymm (Finset.min'_le _ x hsd_mem)
      refine Finset.le_min' _ _ _ fun z hz ↦ ?_
      by_contra hzx
      rw [not_le] at hzx
      rw [Finset.mem_symmDiff] at hz
      rcases hz with ⟨hzF, hzG⟩ | ⟨hzG, hzF⟩
      · obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin (s := F) (h := hF)).symm.subset hzF
        have hsi : s < idx := (F.orderEmbOfFin hF).lt_iff_lt.mp (hs.symm ▸ hzx)
        exact hzG (hs ▸ hagree s hsi ▸ Finset.orderEmbOfFin_mem G hG s)
      · obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin (s := G) (h := hG)).symm.subset hzG
        have hsi : s < idx := (G.orderEmbOfFin hG).lt_iff_lt.mp (hs.symm ▸ hzx.trans hlt)
        exact hzF (hs ▸ (hagree s hsi).symm ▸ Finset.orderEmbOfFin_mem F hF s)
    rwa [hmin_eq]

/-- `p_F`: the smallest vertex of `V` not contained in `F` (Section 5, line 715). -/
def smallestMissing [LinearOrder V] [Fintype V] [DecidableEq V] (F : Finset V)
    (hp : (Finset.univ \ F).Nonempty) : V :=
  (Finset.univ \ F).min' hp

/-- `q_F`: the second smallest vertex of `V` not contained in `F` (Section 5, line 715). -/
def secondSmallestMissing [LinearOrder V] [Fintype V] [DecidableEq V] (F : Finset V)
    {hp : (Finset.univ \ F).Nonempty}
    (hq : ((Finset.univ \ F).erase (smallestMissing F hp)).Nonempty) : V :=
  ((Finset.univ \ F).erase (smallestMissing F hp)).min' hq

theorem smallestMissing_lt_secondSmallestMissing [LinearOrder V] [Fintype V] [DecidableEq V]
    (F : Finset V) {hp : (Finset.univ \ F).Nonempty}
    (hq : ((Finset.univ \ F).erase (smallestMissing F hp)).Nonempty) :
    smallestMissing F hp < secondSmallestMissing F hq := by
  have hmem := Finset.min'_mem ((Finset.univ \ F).erase (smallestMissing F hp)) hq
  obtain ⟨hne, hdiff⟩ := Finset.mem_erase.mp hmem
  exact lt_of_le_of_ne (Finset.min'_le _ _ hdiff) hne.symm

/-- `\init(F) = {v ∈ F : v < p_F}` (Section 5, line 718). -/
def initSet [LinearOrder V] [Fintype V] [DecidableEq V] (F : Finset V)
    (hp : (Finset.univ \ F).Nonempty) : Finset V :=
  F.filter (· < smallestMissing F hp)

/-- `\fin(F) = {v ∈ F : v > q_F}` (Section 5, line 719). -/
def finSet [LinearOrder V] [Fintype V] [DecidableEq V] (F : Finset V)
    {hp : (Finset.univ \ F).Nonempty}
    (hq : ((Finset.univ \ F).erase (smallestMissing F hp)).Nonempty) : Finset V :=
  F.filter (secondSmallestMissing F hq < ·)

/-- Largest vertex in `V \ F` strictly less than `j` (`\label{defn:F(j)}`, line 727). -/
def bumpPred [LinearOrder V] [Fintype V] [DecidableEq V] (F : Finset V) (j : V)
    (h : ((Finset.univ \ F).filter (· < j)).Nonempty) : V :=
  ((Finset.univ \ F).filter (· < j)).max' h

/-- Bumped set `F(j) := (F \ {j}) ∪ {i}` where `i ∈ V \ F` is the largest vertex less than `j`
(`\label{defn:F(j)}`, Section 5, lines 726–729). -/
def bumpFacet [LinearOrder V] [Fintype V] [DecidableEq V] (F : Finset V) (j : V)
    (h : ((Finset.univ \ F).filter (· < j)).Nonempty) : Finset V :=
  insert (bumpPred F j h) (F.erase j)

theorem bumpPred_exists [LinearOrder V] [Fintype V] [DecidableEq V] {F : Finset V}
    {hp : (Finset.univ \ F).Nonempty} {j : V} (hj : j ∈ F \ initSet F hp) :
    ((Finset.univ \ F).filter (· < j)).Nonempty := by
  rw [Finset.mem_sdiff, initSet, Finset.mem_filter] at hj
  have hp_lt_j : smallestMissing F hp < j := by
    by_contra hle
    rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hp)).2 hj.1
    · exact hj.2 ⟨hj.1, hlt⟩
  exact ⟨smallestMissing F hp, Finset.mem_filter.mpr ⟨Finset.min'_mem _ hp, hp_lt_j⟩⟩

/-- **Properties of `F(j)`** (`\label{lem:F(j)_properties}`, Section 5, lines 734–741):
for `j ∈ F \ \init(F)`, `F(j)` satisfies `j ∉ F(j)`, `|F(j) ∩ F| = |F| - 1`, `F(j)` is adjacent
to `F`, and `F(j) <_{lex} F`. -/
theorem bumpFacet_properties [LinearOrder V] [Fintype V] [DecidableEq V] {F : Finset V}
    {hp : (Finset.univ \ F).Nonempty} {j : V} (hj : j ∈ F \ initSet F hp)
    (h : ((Finset.univ \ F).filter (· < j)).Nonempty) :
    j ∉ bumpFacet F j h ∧
    (bumpFacet F j h ∩ F).card = F.card - 1 ∧
    IsAdjacent (bumpFacet F j h) F ∧
    LexLt (bumpFacet F j h) F := by
  have hjF : j ∈ F := (Finset.mem_sdiff.mp hj).1
  have hi_mem := Finset.max'_mem ((Finset.univ \ F).filter (· < j)) h
  obtain ⟨hi_sdiff, hi_lt_j⟩ := Finset.mem_filter.mp hi_mem
  have hi_not_F : bumpPred F j h ∉ F := (Finset.mem_sdiff.mp hi_sdiff).2
  refine ⟨?_, inter_insert_erase_card hjF hi_not_F, isAdjacent_insert_erase hjF hi_not_F, ?_⟩
  · simp only [bumpFacet, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
      or_false]
    exact ne_of_gt hi_lt_j
  · have hsd : symmDiff (bumpFacet F j h) F = {bumpPred F j h, j} := by
      ext x
      simp only [bumpFacet, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      rcases eq_or_ne x (bumpPred F j h) with rfl | hxi
      · simp [hi_not_F]
      · rcases eq_or_ne x j with rfl | hxj
        · simp [hjF, hxi]
        · simp [hxi, hxj]
    have hsd_ne : (symmDiff (bumpFacet F j h) F).Nonempty := ⟨bumpPred F j h, by simp [hsd]⟩
    refine ⟨hsd_ne, ?_⟩
    have hmin_eq : (symmDiff (bumpFacet F j h) F).min' hsd_ne = bumpPred F j h := by
      apply le_antisymm (Finset.min'_le _ _ (by simp [hsd]))
      refine Finset.le_min' _ _ _ fun z hz ↦ ?_
      rw [hsd, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact le_rfl
      · exact le_of_lt hi_lt_j
    rw [hmin_eq]
    simp [bumpFacet]

/-- **Bumping preserves facets of `\dual(\C)`** (`\label{lem:bumping}`, Section 5, lines 747–758):
if `H` is an underclosed `k`-uniform clutter and `e = V \ F ∉ H.edges`, then for every
`j ∈ \fin(F)`, `V \ F(j) ∉ H.edges`. -/
theorem compl_bumpFacet_notMem_edges [LinearOrder V] [Fintype V] [DecidableEq V] {k : ℕ}
    {H : TauCeti.UniformHypergraph k V} (hu : (toClutter H).IsUnderclosedWith)
    {F : Finset V} (he : Finset.univ \ F ∉ H.edges)
    {hp : (Finset.univ \ F).Nonempty}
    {hq : ((Finset.univ \ F).erase (smallestMissing F hp)).Nonempty}
    {j : V} (hj : j ∈ finSet F hq)
    (h : ((Finset.univ \ F).filter (· < j)).Nonempty) :
    Finset.univ \ bumpFacet F j h ∉ H.edges := by
  have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
  have hi_mem := Finset.max'_mem ((Finset.univ \ F).filter (· < j)) h
  obtain ⟨hi_sdiff, hi_lt_j⟩ := Finset.mem_filter.mp hi_mem
  have hne_ij : bumpPred F j h ≠ j := ne_of_lt hi_lt_j
  have hcompl_eq : Finset.univ \ bumpFacet F j h =
      insert j ((Finset.univ \ F).erase (bumpPred F j h)) := by
    ext x
    simp only [bumpFacet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, not_or, not_and]
    rcases eq_or_ne x j with rfl | hxj
    · simp [hne_ij.symm]
    · rcases eq_or_ne x (bumpPred F j h) with rfl | hxi
      · simp [hne_ij]
      · simp [hxj, hxi]
  rw [hcompl_eq]
  intro hmem_edges
  have hmem_circ : insert j ((Finset.univ \ F).erase (bumpPred F j h)) ∈ (toClutter H).circuits :=
    mem_toClutter_circuits.mpr hmem_edges
  have hne_circ : (insert j ((Finset.univ \ F).erase (bumpPred F j h))).Nonempty :=
    Finset.insert_nonempty j _
  have hmin_lt_i :
      (insert j ((Finset.univ \ F).erase (bumpPred F j h))).min' hne_circ < bumpPred F j h := by
    have hq_lt_j : secondSmallestMissing F hq < j := (Finset.mem_filter.mp hj).2
    have hq_in_sdiff : secondSmallestMissing F hq ∈ Finset.univ \ F :=
      Finset.mem_of_mem_erase (Finset.min'_mem _ hq)
    have hq_le_i : secondSmallestMissing F hq ≤ bumpPred F j h :=
      Finset.le_max' ((Finset.univ \ F).filter (· < j)) _
        (Finset.mem_filter.mpr ⟨hq_in_sdiff, hq_lt_j⟩)
    have hp_lt_i : smallestMissing F hp < bumpPred F j h :=
      (smallestMissing_lt_secondSmallestMissing F hq).trans_le hq_le_i
    have hp_in_circ :
        smallestMissing F hp ∈ insert j ((Finset.univ \ F).erase (bumpPred F j h)) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨ne_of_lt hp_lt_i, Finset.min'_mem (Finset.univ \ F) hp⟩)
    exact (Finset.min'_le _ _ hp_in_circ).trans_lt hp_lt_i
  have hback := hu.replace_mem hmem_circ hne_circ (Finset.mem_insert_self j _) hmin_lt_i
    (le_of_lt hi_lt_j) (by simp [hne_ij])
  have hback_eq :
      insert (bumpPred F j h) ((insert j ((Finset.univ \ F).erase (bumpPred F j h))).erase j) =
        Finset.univ \ F := by
    have hi_sdiff' : bumpPred F j h ∈ Finset.univ \ F := hi_sdiff
    rw [Finset.erase_insert (by simp [hjF]), Finset.insert_erase hi_sdiff']
  rw [hback_eq, mem_toClutter_circuits] at hback
  exact he hback

/-- `F` is a *lexicographic shelling order* of dimension `d` with respect to a given linear order
on `V` if `F_0 <_{lex} F_1 <_{lex} ... <_{lex} F_{m-1}` and `IsShellingOrder d F`. -/
def IsLexShellingOrder [LinearOrder V] [DecidableEq V] (d m : ℕ) (F : Fin m → Finset V) : Prop :=
  (∀ i j : Fin m, i < j → LexLt (F i) (F j)) ∧ PreAbstractSimplicialComplex.IsShellingOrder d F

/-- A simplicial precomplex `K` is *lexicographically shellable*
with respect to a fixed linear order on `V` if its facets admit a lexicographic shelling order. -/
def IsLexShellable [LinearOrder V] [DecidableEq V] (K : PreAbstractSimplicialComplex V) (d : ℕ) :
    Prop :=
  ∃ (m : ℕ) (F : Fin m → Finset V), IsLexShellingOrder d m F ∧
    K = PreAbstractSimplicialComplex.ofFacets F

/-- Lexicographic shellability with respect to *some* ordering of the vertex set
(Section 5, line 702). -/
def IsLexShellableSomeOrder [DecidableEq V] (K : PreAbstractSimplicialComplex V) (d : ℕ) : Prop :=
  ∃ (_ : LinearOrder V), IsLexShellable K d

private theorem exists_lexSorted_enum [LinearOrder V] [DecidableEq V] (S : Finset (Finset V)) :
    ∃ (m : ℕ) (F : Fin m → Finset V),
      (∀ i j : Fin m, i < j → LexLt (F i) (F j)) ∧
      (∀ X : Finset V, X ∈ S ↔ ∃ i : Fin m, F i = X) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun X ↦ by simp⟩
  | @insert a S' ha ih =>
    obtain ⟨m, f, hinc, hmem⟩ := ih
    let below : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ LexLt (f i) a
    have hbelow_lt : ∀ i ∈ below, ∀ j : Fin m, j < i → j ∈ below := by
      intro i hi j hji
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lexLt_trans (hinc j i hji) hi
    have hbelow_card_le : below.card ≤ m :=
      (Finset.card_le_univ below).trans_eq (Fintype.card_fin m)
    have hbelow_iff : ∀ i : Fin m, i ∈ below ↔ i.1 < below.card := by
      intro i
      constructor
      · intro hi
        have hss : Finset.univ.filter (fun j : Fin m ↦ j ≤ i) ⊆ below := by
          intro j hj
          rcases eq_or_lt_of_le (Finset.mem_filter.mp hj).2 with rfl | hlt
          · exact hi
          · exact hbelow_lt i hi j hlt
        have hc := Finset.card_le_card hss
        have hc_le : (Finset.univ.filter (fun j : Fin m ↦ j ≤ i)).card = i.1 + 1 := by
          rw [show (Finset.univ.filter fun j : Fin m ↦ j ≤ i) = Finset.Iic i by ext; simp]
          simp
        omega
      · intro hilt
        by_contra hnot
        have hsub : below ⊆ Finset.univ.filter (fun j : Fin m ↦ j < i) := by
          intro j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          by_contra hge
          rw [not_lt] at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact hnot hj
          · exact hnot (hbelow_lt j hj i hlt)
        have hc := Finset.card_le_card hsub
        have hc_lt : (Finset.univ.filter (fun j : Fin m ↦ j < i)).card = i.1 := by
          rw [show (Finset.univ.filter fun j : Fin m ↦ j < i) = Finset.Iio i by ext; simp]
          simp
        omega
    let b := below.card
    let f' : Fin (m + 1) → Finset V := fun idx ↦
      if h1 : idx.1 < b then f ⟨idx.1, by omega⟩
      else if h2 : idx.1 = b then a
      else f ⟨idx.1 - 1, by omega⟩
    refine ⟨m + 1, f', ?_, ?_⟩
    · intro i j hij
      have hij' : i.1 < j.1 := hij
      dsimp only [f']
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact hinc ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (Fin.lt_def.mpr hij')
      · have hi_in : (⟨i.1, by omega⟩ : Fin m) ∈ below := (hbelow_iff _).mpr h1
        exact (Finset.mem_filter.mp hi_in).2
      · exact hinc ⟨i.1, by omega⟩ ⟨j.1 - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      · omega
      · omega
      · have hj_not : (⟨j.1 - 1, by omega⟩ : Fin m) ∉ below := by
          rw [hbelow_iff]; dsimp only; omega
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
        have hne_fa : f ⟨j.1 - 1, by omega⟩ ≠ a :=
          fun h ↦ ha ((hmem _).mpr ⟨⟨j.1 - 1, by omega⟩, h⟩)
        exact (lexLt_total hne_fa).resolve_left hj_not
      · omega
      · omega
      · exact hinc ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    · intro X
      rw [Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | ⟨i₀, rfl⟩)
        · refine ⟨⟨b, Nat.lt_succ_of_le hbelow_card_le⟩, ?_⟩
          dsimp only [f']
          split_ifs with h1 h2
          · omega
          · rfl
          · omega
        · by_cases hi_lt : i₀.1 < b
          · refine ⟨⟨i₀.1, Nat.lt_succ_of_lt i₀.2⟩, ?_⟩
            dsimp only [f']
            rw [dite_eq_left hi_lt]
          · refine ⟨⟨i₀.1 + 1, Nat.succ_lt_succ i₀.2⟩, ?_⟩
            dsimp only [f']
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 1
      · rintro ⟨idx, rfl⟩
        dsimp only [f']
        split_ifs with h1 h2
        · exact Or.inr ⟨⟨idx.1, by omega⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨idx.1 - 1, by omega⟩, rfl⟩

/-- **Lexicographic shellability of the dual complex** (`\label{thm:DualIsLexShell}`, fixed-order
form): if `H` is an underclosed `k`-uniform clutter with respect to a linear order on a finite
vertex type `V` with `k < Fintype.card V`, then `dual H` is lexicographically shellable with
respect to this vertex ordering. -/
theorem dual_isLexShellable_of_isUnderclosedWith [LinearOrder V] [Fintype V] [DecidableEq V]
    {k : ℕ} (H : TauCeti.UniformHypergraph k V) (hk : k < Fintype.card V)
    (hu : (toClutter H).IsUnderclosedWith) :
    IsLexShellable (dual H) (Fintype.card V - k - 1) := by
  let nonEdges : Finset (Finset V) :=
    Finset.univ.filter fun e : Finset V ↦ e.card = k ∧ e ∉ H.edges
  let facets : Finset (Finset V) := nonEdges.image fun e : Finset V ↦ Finset.univ \ e
  have hmem_facets : ∀ F : Finset V,
      F ∈ facets ↔ F.card = Fintype.card V - k ∧ Finset.univ \ F ∉ H.edges := by
    intro F
    simp only [facets, nonEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨he_card, he_not⟩, rfl⟩
      have hss : Finset.univ \ (Finset.univ \ e) = e :=
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ e)
      rw [hss, Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, he_card]
      exact ⟨rfl, he_not⟩
    · rintro ⟨hF_card, hcompl_not⟩
      refine ⟨Finset.univ \ F, ⟨?_, hcompl_not⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ F)⟩
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, hF_card]
      omega
  obtain ⟨m_fac, F_ord, hlex_ord, hmem_ord⟩ := exists_lexSorted_enum facets
  have hF_mem : ∀ idx : Fin m_fac, F_ord idx ∈ facets :=
    fun idx ↦ (hmem_ord (F_ord idx)).mpr ⟨idx, rfl⟩
  have hF_card : ∀ idx : Fin m_fac, (F_ord idx).card = (Fintype.card V - k - 1) + 1 := by
    intro idx
    have h1 := ((hmem_facets (F_ord idx)).mp (hF_mem idx)).1
    omega
  have hlt_of_lex : ∀ a b : Fin m_fac, LexLt (F_ord a) (F_ord b) → a < b := by
    intro a b hlt
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hab
    · exact absurd hlt (lexLt_irrefl _)
    · exact absurd (lexLt_trans hlt (hlex_ord b a hba)) (lexLt_irrefl _)
  have hcomplex_eq : dual H = PreAbstractSimplicialComplex.ofFacets F_ord := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_dual_iff, PreAbstractSimplicialComplex.mem_ofFacets_iff]
    constructor
    · rintro ⟨hσne, e, he_card, he_not, hσ_sub⟩
      have hF_in : Finset.univ \ e ∈ facets := by
        rw [hmem_facets, Finset.sdiff_sdiff_eq_self (Finset.subset_univ e),
          Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, he_card]
        exact ⟨rfl, he_not⟩
      obtain ⟨idx, hidx⟩ := (hmem_ord (Finset.univ \ e)).mp hF_in
      exact ⟨hσne, idx, hidx ▸ hσ_sub⟩
    · rintro ⟨hσne, idx, hσ_sub⟩
      obtain ⟨hFc, hcompl⟩ := (hmem_facets (F_ord idx)).mp (hF_mem idx)
      refine ⟨hσne, Finset.univ \ F_ord idx, ?_, hcompl, ?_⟩
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hFc]; omega
      · rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  refine ⟨m_fac, F_ord, ⟨hlex_ord, ?_⟩, hcomplex_eq⟩
  rw [isShellingOrder_iff_adjacent hF_card]
  intro i j hij σ hσi hσj
  have hlex_ij : LexLt (F_ord i) (F_ord j) := hlex_ord i j hij
  obtain ⟨hFi_card, hei_not⟩ := (hmem_facets (F_ord i)).mp (hF_mem i)
  obtain ⟨hFj_card, hej_not⟩ := (hmem_facets (F_ord j)).mp (hF_mem j)
  let ei := Finset.univ \ F_ord i
  let ej := Finset.univ \ F_ord j
  have hei_card : ei.card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hFi_card]; omega
  have hej_card : ej.card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hFj_card]; omega
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exfalso
    have hFi_u : F_ord i = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hFi_card)
    have hFj_u : F_ord j = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hFj_card)
    rw [hFi_u, hFj_u] at hlex_ij
    exact lexLt_irrefl _ hlex_ij
  · by_cases hk1 : k = 1
    · obtain ⟨xi, hxi⟩ := Finset.card_eq_one.mp (hei_card.trans hk1)
      obtain ⟨xj, hxj⟩ := Finset.card_eq_one.mp (hej_card.trans hk1)
      have hx_ne : xi ≠ xj := by
        rintro rfl
        have heq_f : F_ord i = F_ord j := by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ (F_ord i)),
            ← Finset.sdiff_sdiff_eq_self (Finset.subset_univ (F_ord j))]
          change Finset.univ \ ei = Finset.univ \ ej
          rw [hxi, hxj]
        exact lexLt_irrefl _ (heq_f ▸ hlex_ij)
      refine ⟨i, hij, hσi, ?_, ?_⟩
      · have hsdiff : F_ord i \ F_ord j = {xj} := by
          ext z
          have hzi : z ∈ F_ord i ↔ z ≠ xi := by
            have : z ∈ Finset.univ \ ei ↔ z ≠ xi := by simp [hxi]
            simpa [ei, Finset.sdiff_sdiff_eq_self (Finset.subset_univ (F_ord i))] using this
          have hzj : z ∈ F_ord j ↔ z ≠ xj := by
            have : z ∈ Finset.univ \ ej ↔ z ≠ xj := by simp [hxj]
            simpa [ej, Finset.sdiff_sdiff_eq_self (Finset.subset_univ (F_ord j))] using this
          simp only [Finset.mem_sdiff, hzi, hzj, Finset.mem_singleton]
          by_cases h : z = xj <;> simp [h, hx_ne.symm]
        simp [hsdiff]
      · have hsdiff : F_ord j \ F_ord i = {xi} := by
          ext z
          have hzi : z ∈ F_ord i ↔ z ≠ xi := by
            have : z ∈ Finset.univ \ ei ↔ z ≠ xi := by simp [hxi]
            simpa [ei, Finset.sdiff_sdiff_eq_self (Finset.subset_univ (F_ord i))] using this
          have hzj : z ∈ F_ord j ↔ z ≠ xj := by
            have : z ∈ Finset.univ \ ej ↔ z ≠ xj := by simp [hxj]
            simpa [ej, Finset.sdiff_sdiff_eq_self (Finset.subset_univ (F_ord j))] using this
          simp only [Finset.mem_sdiff, hzi, hzj, Finset.mem_singleton]
          by_cases h : z = xi <;> simp [h, hx_ne]
        simp [hsdiff]
    · have hk2 : 2 ≤ k := by omega
      have hp_j : ej.Nonempty := Finset.card_pos.mp (by omega)
      have hq_j : (ej.erase (smallestMissing (F_ord j) hp_j)).Nonempty := by
        obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < ej.card)
        by_cases h1 : b₁ = smallestMissing (F_ord j) hp_j
        · exact ⟨b₂, Finset.mem_erase.mpr ⟨fun h2 ↦ hne (h1.trans h2.symm), hb₂⟩⟩
        · exact ⟨b₁, Finset.mem_erase.mpr ⟨h1, hb₁⟩⟩
      by_cases hfin_sub : finSet (F_ord j) hq_j ⊆ σ
      · -- Case 2: `\fin(F_j) ⊆ σ ⊆ F_i`
        have hfin_Fi : finSet (F_ord j) hq_j ⊆ F_ord i := hfin_sub.trans hσi
        have hlex_e : LexLt ej ei := (lexLt_compl_iff (F_ord i) (F_ord j)).mpr hlex_ij
        obtain ⟨hsd_e, hx_ej⟩ := hlex_e
        let x := (symmDiff ej ei).min' hsd_e
        have hx_sd := Finset.min'_mem _ hsd_e
        have hx_not_ei : x ∉ ei := by
          rw [Finset.mem_symmDiff] at hx_sd
          rcases hx_sd with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact absurd hx_ej h
        have hx_le_qj : x ≤ secondSmallestMissing (F_ord j) hq_j := by
          by_contra hgt_q
          rw [not_le] at hgt_q
          have hei_sub_ej : ei ⊆ ej := by
            intro z hz
            rcases lt_trichotomy z x with hzx | rfl | hxz
            · have hz_not_sd : z ∉ symmDiff ej ei :=
                fun h ↦ not_lt_of_ge (Finset.min'_le _ z h) hzx
              by_contra hz_not_ej
              exact hz_not_sd (Finset.mem_symmDiff.mpr (Or.inr ⟨hz, hz_not_ej⟩))
            · exact absurd hz hx_not_ei
            · have hq_lt_z : secondSmallestMissing (F_ord j) hq_j < z := hgt_q.trans hxz
              by_contra hz_not_ej
              have hz_Fj : z ∈ F_ord j := by
                have : z ∈ Finset.univ \ ej :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not_ej⟩
                simpa [ej, Finset.sdiff_sdiff_eq_self (Finset.subset_univ (F_ord j))] using this
              have hz_fin : z ∈ finSet (F_ord j) hq_j :=
                Finset.mem_filter.mpr ⟨hz_Fj, hq_lt_z⟩
              exact (Finset.mem_sdiff.mp hz).2 (hfin_Fi hz_fin)
          have heq_e := Finset.eq_of_subset_of_card_le hei_sub_ej (by omega)
          exact hx_not_ei (heq_e ▸ hx_ej)
        have hp_mem_ej : smallestMissing (F_ord j) hp_j ∈ ej := Finset.min'_mem ej hp_j
        have hx_eq_pj : x = smallestMissing (F_ord j) hp_j := by
          have hp_le_x : smallestMissing (F_ord j) hp_j ≤ x := Finset.min'_le ej x hx_ej
          rcases eq_or_lt_of_le hp_le_x with h_eq | hp_lt_x
          · exact h_eq.symm
          · exfalso
            have hp_in_ei : smallestMissing (F_ord j) hp_j ∈ ei := by
              by_contra hnot_ei
              have hp_sd : smallestMissing (F_ord j) hp_j ∈ symmDiff ej ei :=
                Finset.mem_symmDiff.mpr (Or.inl ⟨hp_mem_ej, hnot_ei⟩)
              exact not_lt_of_ge (Finset.min'_le _ _ hp_sd) hp_lt_x
            have hqj_le_x : secondSmallestMissing (F_ord j) hq_j ≤ x :=
              Finset.min'_le _ x (Finset.mem_erase.mpr ⟨ne_of_gt hp_lt_x, hx_ej⟩)
            have hei_sub_ej : ei ⊆ ej := by
              intro z hz
              rcases lt_trichotomy z x with hzx | rfl | hxz
              · have hz_not_sd : z ∉ symmDiff ej ei :=
                  fun h ↦ not_lt_of_ge (Finset.min'_le _ z h) hzx
                by_contra hz_not_ej
                exact hz_not_sd (Finset.mem_symmDiff.mpr (Or.inr ⟨hz, hz_not_ej⟩))
              · exact absurd hz hx_not_ei
              · have hq_lt_z : secondSmallestMissing (F_ord j) hq_j < z :=
                  hqj_le_x.trans_lt hxz
                by_contra hz_not_ej
                have hz_Fj : z ∈ F_ord j := by
                  have : z ∈ Finset.univ \ ej :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not_ej⟩
                  simpa [ej, Finset.sdiff_sdiff_eq_self (Finset.subset_univ (F_ord j))] using this
                exact (Finset.mem_sdiff.mp hz).2
                  (hfin_Fi (Finset.mem_filter.mpr ⟨hz_Fj, hq_lt_z⟩))
            have heq_e := Finset.eq_of_subset_of_card_le hei_sub_ej (by omega)
            exact hx_not_ei (heq_e ▸ hx_ej)
        let pj := smallestMissing (F_ord j) hp_j
        let qj := secondSmallestMissing (F_ord j) hq_j
        have hpj_not_ei : pj ∉ ei := by
          change smallestMissing (F_ord j) hp_j ∉ ei
          rw [← hx_eq_pj]; exact hx_not_ei
        have hpj_not_Fj : pj ∉ F_ord j := (Finset.mem_sdiff.mp hp_mem_ej).2
        have hp_i : ei.Nonempty := Finset.card_pos.mp (by omega)
        let pi := ei.min' hp_i
        have hpi_ei : pi ∈ ei := Finset.min'_mem ei hp_i
        have hpi_not_Fi : pi ∉ F_ord i := (Finset.mem_sdiff.mp hpi_ei).2
        have hpj_lt_pi : pj < pi := by
          have hpj_ne_pi : pj ≠ pi := fun h ↦ hpj_not_ei (h ▸ hpi_ei)
          by_contra hle
          rw [not_lt] at hle
          have hpi_lt_pj : pi < pj := lt_of_le_of_ne hle hpj_ne_pi.symm
          have hpi_not_ej : pi ∉ ej := fun h ↦ not_lt_of_ge (Finset.min'_le ej pi h) hpi_lt_pj
          have hpi_sd : pi ∈ symmDiff ej ei :=
            Finset.mem_symmDiff.mpr (Or.inr ⟨hpi_ei, hpi_not_ej⟩)
          have hx_le : x ≤ pi := Finset.min'_le _ pi hpi_sd
          rw [hx_eq_pj] at hx_le
          exact not_lt_of_ge hx_le hpi_lt_pj
        have hpi_lt_qj : pi < qj := by
          by_contra hle
          rw [not_lt] at hle
          have hei_sub_er : ei ⊆ ej.erase pj := by
            intro z hz
            have hqj_le_z : qj ≤ z := hle.trans (Finset.min'_le ei z hz)
            rcases eq_or_lt_of_le hqj_le_z with rfl | hqj_lt_z
            · exact Finset.min'_mem (ej.erase pj) hq_j
            · by_contra hz_not_er
              have hz_not_ej : z ∉ ej := fun h ↦ hz_not_er (Finset.mem_erase.mpr
                ⟨ne_of_gt ((smallestMissing_lt_secondSmallestMissing (F_ord j) hq_j).trans
                  hqj_lt_z), h⟩)
              have hz_Fj : z ∈ F_ord j := by
                by_contra hnot
                exact hz_not_ej (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩)
              exact (Finset.mem_sdiff.mp hz).2 (hfin_Fi (Finset.mem_filter.mpr ⟨hz_Fj, hqj_lt_z⟩))
          have hc := Finset.card_le_card hei_sub_er
          rw [Finset.card_erase_of_mem hp_mem_ej, hei_card, hej_card] at hc
          omega
        have hpi_not_ej : pi ∉ ej := by
          intro hpi_ej
          have hpi_er : pi ∈ ej.erase pj := Finset.mem_erase.mpr ⟨ne_of_gt hpj_lt_pi, hpi_ej⟩
          exact not_lt_of_ge (Finset.min'_le _ pi hpi_er) hpi_lt_qj
        have hpi_Fj : pi ∈ F_ord j := by
          by_contra hnot
          exact hpi_not_ej (Finset.mem_sdiff.mpr ⟨Finset.mem_univ pi, hnot⟩)
        let F' := insert pj ((F_ord j).erase pi)
        have hadj_F' : IsAdjacent F' (F_ord j) := isAdjacent_insert_erase hpi_Fj hpj_not_Fj
        have hlex_F' : LexLt F' (F_ord j) := by
          have hsd : symmDiff F' (F_ord j) = {pj, pi} := by
            ext z
            simp only [F', Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton]
            rcases eq_or_ne z pj with rfl | hzp
            · simp [hpj_not_Fj]
            · rcases eq_or_ne z pi with rfl | hzy
              · simp [hpi_Fj, ne_of_gt hpj_lt_pi]
              · simp [hzp, hzy]
          have hsd_ne : (symmDiff F' (F_ord j)).Nonempty := ⟨pj, by simp [hsd]⟩
          refine ⟨hsd_ne, ?_⟩
          have hmin_eq : (symmDiff F' (F_ord j)).min' hsd_ne = pj := by
            apply le_antisymm (Finset.min'_le _ _ (by simp [hsd]))
            refine Finset.le_min' _ _ _ fun z hz ↦ ?_
            rw [hsd, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact le_rfl
            · exact le_of_lt hpj_lt_pi
          rw [hmin_eq]
          simp [F']
        let e' := insert pi (ej.erase pj)
        have hcompl_F'_eq : Finset.univ \ F' = e' := by
          ext z
          simp only [F', e', ej, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, not_or, not_and]
          rcases eq_or_ne z pi with rfl | hzy
          · simp [ne_of_gt hpj_lt_pi]
          · rcases eq_or_ne z pj with rfl | hzp
            · simp [hzy]
            · simp [hzy, hzp]
        have hcompl_F'_not : Finset.univ \ F' ∉ H.edges := by
          rw [hcompl_F'_eq]
          intro hmem_edges
          have he'_circ : e' ∈ (toClutter H).circuits :=
            mem_toClutter_circuits.mpr hmem_edges
          have he'_card : e'.card = k := by
            have hpi_not_er : pi ∉ ej.erase pj :=
              fun h ↦ hpi_not_ej (Finset.mem_of_mem_erase h)
            simp only [e']
            rw [Finset.card_insert_of_notMem hpi_not_er,
              Finset.card_erase_of_mem hp_mem_ej, hej_card]
            omega
          have hei_e'_card : ei.card = e'.card := hei_card.trans he'_card.symm
          have he'_ne : e'.Nonempty := Finset.insert_nonempty pi _
          have hmin_eq : e'.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr he'_ne⟩ =
              ei.orderEmbOfFin hei_e'_card ⟨0, Finset.card_pos.mpr he'_ne⟩ := by
            rw [orderEmbOfFin_zero_eq_min', orderEmbOfFin_zero_eq_min']
            apply le_antisymm
            · exact Finset.min'_le e' pi (Finset.mem_insert_self pi _)
            · refine Finset.le_min' e' _ _ fun z hz ↦ ?_
              rcases Finset.mem_insert.mp hz with rfl | hz_er
              · exact le_rfl
              · exact le_of_lt (hpi_lt_qj.trans_le (Finset.min'_le _ z hz_er))
          have hle_all :
              ∀ r : Fin e'.card, ei.orderEmbOfFin hei_e'_card r ≤ e'.orderEmbOfFin rfl r := by
            intro r
            rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
            · have hr_eq : r = ⟨0, Finset.card_pos.mpr he'_ne⟩ := Fin.ext hr0
              rw [hr_eq, hmin_eq]
            · have hqj_le_e' : qj ≤ e'.orderEmbOfFin rfl r := by
                by_contra hlt_q
                rw [not_le] at hlt_q
                have hsub_le : e'.filter (· ≤ e'.orderEmbOfFin rfl r) ⊆ {pi} := by
                  intro z hz
                  obtain ⟨hz_e', hz_le⟩ := Finset.mem_filter.mp hz
                  rcases Finset.mem_insert.mp hz_e' with rfl | hz_er
                  · exact Finset.mem_singleton_self _
                  · exact absurd (hz_le.trans_lt hlt_q)
                      (not_lt_of_ge (Finset.min'_le _ z hz_er))
                have hc := Finset.card_le_card hsub_le
                have hcard_r :=
                  (orderEmbOfFin_le_iff rfl r (e'.orderEmbOfFin rfl r)).mp le_rfl
                simp at hc
                omega
              let y := ei.orderEmbOfFin hei_e'_card r
              by_cases hy_le_qj : y ≤ qj
              · exact hy_le_qj.trans hqj_le_e'
              · rw [not_le] at hy_le_qj
                by_contra hlt_e'
                rw [not_le] at hlt_e'
                have hsub_gt : ei.filter (y ≤ ·) ⊆ e'.filter (y ≤ ·) := by
                  intro z hz
                  obtain ⟨hz_ei, hz_ge⟩ := Finset.mem_filter.mp hz
                  have hqj_lt_z : qj < z := hy_le_qj.trans_le hz_ge
                  have hz_not_Fj : z ∉ F_ord j := fun hzFj ↦ (Finset.mem_sdiff.mp hz_ei).2
                    (hfin_Fi (Finset.mem_filter.mpr ⟨hzFj, hqj_lt_z⟩))
                  have hz_ej : z ∈ ej := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not_Fj⟩
                  have hz_ne_pj : z ≠ pj := ne_of_gt
                    ((smallestMissing_lt_secondSmallestMissing (F_ord j) hq_j).trans hqj_lt_z)
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz_ne_pj, hz_ej⟩), hz_ge⟩
                have hc_gt := Finset.card_le_card hsub_gt
                have h_lt_sub : ei.filter (· < y) ⊆
                    (Finset.Iio r).image (ei.orderEmbOfFin hei_e'_card) := by
                  intro z hz
                  obtain ⟨hz_ei, hz_lt⟩ := Finset.mem_filter.mp hz
                  obtain ⟨s, rfl⟩ :=
                    (Finset.range_orderEmbOfFin (s := ei) (h := hei_e'_card)).symm.subset hz_ei
                  exact Finset.mem_image.mpr ⟨s, Finset.mem_Iio.mpr
                    ((ei.orderEmbOfFin hei_e'_card).lt_iff_lt.mp hz_lt), rfl⟩
                have h_lt_card : (ei.filter (· < y)).card ≤ r.1 :=
                  (Finset.card_le_card h_lt_sub).trans
                    ((Finset.card_image_le).trans (by simp))
                have h_e'_lt : e'.filter (· ≤ e'.orderEmbOfFin rfl r) ⊆ e'.filter (· < y) := by
                  intro z hz
                  obtain ⟨hz_e', hz_le⟩ := Finset.mem_filter.mp hz
                  exact Finset.mem_filter.mpr ⟨hz_e', hz_le.trans_lt hlt_e'⟩
                have h_e'_lt_card : r.1 + 1 ≤ (e'.filter (· < y)).card :=
                  ((orderEmbOfFin_le_iff rfl r (e'.orderEmbOfFin rfl r)).mp le_rfl).trans
                    (Finset.card_le_card h_e'_lt)
                have h_split_ei :
                    (ei.filter (· < y)).card + (ei.filter (y ≤ ·)).card = ei.card := by
                  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (· < y) ei)
                  have h2 : ei \ ei.filter (· < y) = ei.filter (y ≤ ·) := by
                    ext z
                    simp only [Finset.mem_sdiff, Finset.mem_filter]
                    by_cases hzy : z < y <;> simp [hzy, not_lt.mp, not_le.mpr]
                  rw [h2, add_comm] at h1; exact h1
                have h_split_e' :
                    (e'.filter (· < y)).card + (e'.filter (y ≤ ·)).card = e'.card := by
                  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (· < y) e')
                  have h2 : e' \ e'.filter (· < y) = e'.filter (y ≤ ·) := by
                    ext z
                    simp only [Finset.mem_sdiff, Finset.mem_filter]
                    by_cases hzy : z < y <;> simp [hzy, not_lt.mp, not_le.mpr]
                  rw [h2, add_comm] at h1; exact h1
                omega
          have hei_mem := hu he'_circ hei_e'_card he'_ne hmin_eq.symm hle_all
          rw [mem_toClutter_circuits] at hei_mem
          exact hei_not hei_mem
        have hF'_in : F' ∈ facets := by
          rw [hmem_facets]
          refine ⟨?_, hcompl_F'_not⟩
          have hcard_F' : F'.card = (F_ord j).card := by
            simp only [F']
            rw [Finset.card_insert_of_notMem (by simp [hpj_not_Fj]),
              Finset.card_erase_of_mem hpi_Fj]
            omega
          rw [hcard_F', hFj_card]
        obtain ⟨k, hk⟩ := (hmem_ord F').mp hF'_in
        have hkj : k < j := hlt_of_lex k j (hk.symm ▸ hlex_F')
        refine ⟨k, hkj, ?_, hk.symm ▸ hadj_F'⟩
        intro z hzσ
        rw [hk]
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun h ↦ hpi_not_Fi (h ▸ hσi hzσ), hσj hzσ⟩)
      · -- Case 1: `∃ y ∈ \fin(F_j), y ∉ σ`
        obtain ⟨y, hy_fin, hy_not_σ⟩ := Finset.not_subset.mp hfin_sub
        have hy_sdiff : y ∈ F_ord j \ initSet (F_ord j) hp_j := by
          rw [Finset.mem_sdiff, initSet, Finset.mem_filter]
          have hy_Fj : y ∈ F_ord j := (Finset.mem_filter.mp hy_fin).1
          have hq_lt_y : secondSmallestMissing (F_ord j) hq_j < y :=
            (Finset.mem_filter.mp hy_fin).2
          have hp_lt_q := smallestMissing_lt_secondSmallestMissing (F_ord j) hq_j
          exact ⟨hy_Fj, fun ⟨_, hlt⟩ ↦ not_lt_of_gt (hp_lt_q.trans hq_lt_y) hlt⟩
        have hb := bumpPred_exists hy_sdiff
        let F' := bumpFacet (F_ord j) y hb
        have hprops := bumpFacet_properties hy_sdiff hb
        have hcompl_not := compl_bumpFacet_notMem_edges (H := H) hu hej_not hy_fin hb
        have hF'_in : F' ∈ facets := by
          rw [hmem_facets]
          refine ⟨?_, hcompl_not⟩
          have hy_Fj : y ∈ F_ord j := (Finset.mem_filter.mp hy_fin).1
          have hi_not_Fj : bumpPred (F_ord j) y hb ∉ F_ord j :=
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp
              (Finset.max'_mem ((Finset.univ \ F_ord j).filter (· < y)) hb)).1).2
          have hcard_F' : F'.card = (F_ord j).card := by
            simp only [F', bumpFacet]
            rw [Finset.card_insert_of_notMem (by simp [hi_not_Fj]),
              Finset.card_erase_of_mem hy_Fj]
            omega
          rw [hcard_F', hFj_card]
        obtain ⟨k, hk⟩ := (hmem_ord F').mp hF'_in
        have hkj : k < j := hlt_of_lex k j (hk.symm ▸ hprops.2.2.2)
        refine ⟨k, hkj, ?_, hk.symm ▸ hprops.2.2.1⟩
        intro z hzσ
        rw [hk]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hy_not_σ (h ▸ hzσ), hσj hzσ⟩)

/-- **Lexicographic shellability of the dual complex** (`\label{thm:DualIsLexShell}`, existential
form): if `H` is an underclosed `k`-uniform clutter on a finite vertex type `V` with
`k < Fintype.card V`, then `dual H` is lexicographically shellable. -/
theorem dual_isLexShellable_of_isUnderclosed [Fintype V] [DecidableEq V]
    {k : ℕ} (H : TauCeti.UniformHypergraph k V) (hk : k < Fintype.card V)
    (hu : (toClutter H).IsUnderclosed) :
    IsLexShellableSomeOrder (dual H) (Fintype.card V - k - 1) := by
  obtain ⟨inst, hinst⟩ := hu
  exact ⟨inst, @dual_isLexShellable_of_isUnderclosedWith V inst _ _ k H hk hinst⟩

/-- **Homology facets in the lexicographic shelling** (`\label{rem:homology}`, Section 5,
lines 838–841): in the lexicographic shelling of `dual H` on `Fin n` (`2 ≤ k < n`), any facet `F`
whose vertices all satisfy `2 ≤ v.1` (corresponding to `v_1 ≥ 3` on `[n]`) has `p_F = 0`, `q_F = 1`,
and `\fin(F) = F`, so every codimension-`1` face of `F` is contained in an earlier facet `F(j)` and
`F` is a homology facet (its restriction set in the shelling order is `F` itself). -/
theorem isHomologyFacet_of_ge_three {n k : ℕ} (H : TauCeti.UniformHypergraph k (Fin n))
    (hk2 : 2 ≤ k) (hkn : k < n)
    (hu : (toClutter H).IsUnderclosedWith)
    {m : ℕ} {F_ord : Fin m → Finset (Fin n)}
    (hshell : IsLexShellingOrder (n - k - 1) m F_ord)
    (hcomplex : dual H = PreAbstractSimplicialComplex.ofFacets F_ord)
    (idx : Fin m) (hv3 : ∀ v ∈ F_ord idx, 2 ≤ v.1) :
    PreAbstractSimplicialComplex.restrictionSet F_ord idx = F_ord idx := by
  have hn3 : 3 ≤ n := by omega
  let F := F_ord idx
  have hF_mem : F ∈ dual H := by
    rw [hcomplex, PreAbstractSimplicialComplex.mem_ofFacets_iff]
    refine ⟨Finset.card_pos.mp ?_, idx, Finset.Subset.rfl⟩
    have h1 := (PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mp hshell.2).1 idx
    change F.card = (n - k - 1) + 1 at h1
    omega
  obtain ⟨_, e, he_card, he_not, hF_sub_e⟩ := mem_dual_iff.mp hF_mem
  have hF_card_ge : n - k ≤ F.card := by
    have h1 := (PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mp hshell.2).1 idx
    change F.card = (n - k - 1) + 1 at h1
    omega
  have he_eq : e = Finset.univ \ F := by
    have hsub : e ⊆ Finset.univ \ F := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxF ↦ ?_⟩
      exact (Finset.mem_sdiff.mp (hF_sub_e hxF)).2 hx
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin]
    omega
  have hp_j : (Finset.univ \ F).Nonempty := Finset.card_pos.mp (by rw [← he_eq]; omega)
  have h0_not_F : (⟨0, by omega⟩ : Fin n) ∉ F := fun h ↦ by have := hv3 _ h; simp at this
  have h1_not_F : (⟨1, by omega⟩ : Fin n) ∉ F := fun h ↦ by have := hv3 _ h; simp at this
  have hp_eq : smallestMissing F hp_j = ⟨0, by omega⟩ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0_not_F⟩)
    · exact Finset.le_min' _ _ _ fun z _ ↦ Nat.zero_le z.1
  have hq_j : ((Finset.univ \ F).erase (smallestMissing F hp_j)).Nonempty :=
    ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [hp_eq, Fin.ext_iff],
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1_not_F⟩⟩⟩
  have hq_eq : secondSmallestMissing F hq_j = ⟨1, by omega⟩ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨by simp [hp_eq, Fin.ext_iff],
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1_not_F⟩⟩)
    · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
      obtain ⟨hne0, _⟩ := Finset.mem_erase.mp hz
      rw [hp_eq] at hne0
      have hne0' : z.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      change 1 ≤ z.1
      omega
  refine Finset.eq_of_subset_of_card_le
    (PreAbstractSimplicialComplex.restrictionSet_subset F_ord idx) ?_
  suffices h_all : ∀ j ∈ F, j ∈ PreAbstractSimplicialComplex.restrictionSet F_ord idx from
    Finset.card_le_card fun j hj ↦ h_all j hj
  intro j hjF
  rw [PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset]
  have hj_fin : j ∈ finSet F hq_j := by
    refine Finset.mem_filter.mpr ⟨hjF, ?_⟩
    rw [hq_eq]
    have := hv3 j hjF
    change 1 < j.1
    omega
  have hy_sdiff : j ∈ F \ initSet F hp_j := by
    rw [Finset.mem_sdiff, initSet, Finset.mem_filter]
    refine ⟨hjF, fun ⟨_, hlt⟩ ↦ ?_⟩
    rw [hp_eq] at hlt
    exact not_lt_of_ge (show (⟨0, by omega⟩ : Fin n) ≤ j from Nat.zero_le j.1) hlt
  have hb := bumpPred_exists hy_sdiff
  let F' := bumpFacet F j hb
  have hprops := bumpFacet_properties hy_sdiff hb
  have hcompl_not := compl_bumpFacet_notMem_edges (H := H) hu
    (by rw [← he_eq]; exact he_not) hj_fin hb
  have hF'_mem : F' ∈ dual H := by
    refine mem_dual_iff.mpr ⟨?_, Finset.univ \ F', ?_, hcompl_not,
      (Finset.sdiff_sdiff_eq_self (Finset.subset_univ F')).ge⟩
    · exact Finset.insert_nonempty _ _
    · have hi_not_F : bumpPred F j hb ∉ F :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp
          (Finset.max'_mem ((Finset.univ \ F).filter (· < j)) hb)).1).2
      have hcard_F' : F'.card = F.card := by
        simp only [F', bumpFacet]
        rw [Finset.card_insert_of_notMem (by simp [hi_not_F]), Finset.card_erase_of_mem hjF]
        have := Finset.card_pos.mpr ⟨j, hjF⟩
        omega
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ F'), Finset.card_univ,
        Fintype.card_fin, hcard_F']
      have hF_c : F.card = n - k := by
        rw [he_eq, Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ,
          Fintype.card_fin] at he_card
        omega
      omega
  rw [hcomplex, PreAbstractSimplicialComplex.mem_ofFacets_iff] at hF'_mem
  obtain ⟨_, r, hr_sub⟩ := hF'_mem
  have hF'_card : F'.card = (n - k - 1) + 1 := by
    have hi_not_F : bumpPred F j hb ∉ F :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp
        (Finset.max'_mem ((Finset.univ \ F).filter (· < j)) hb)).1).2
    have hcard_F' : F'.card = F.card := by
      simp only [F', bumpFacet]
      rw [Finset.card_insert_of_notMem (by simp [hi_not_F]), Finset.card_erase_of_mem hjF]
      have := Finset.card_pos.mpr ⟨j, hjF⟩
      omega
    rw [hcard_F']
    exact (PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mp hshell.2).1 idx
  have hr_card : (F_ord r).card = (n - k - 1) + 1 :=
    (PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mp hshell.2).1 r
  have hFr_eq : F_ord r = F' :=
    (Finset.eq_of_subset_of_card_le hr_sub (by omega)).symm
  have hr_lt_idx : r < idx := by
    by_contra hge
    rw [not_lt] at hge
    rcases eq_or_lt_of_le hge with h_eq | hlt
    · have hF_eq : F = bumpFacet F j hb := by
        change F_ord idx = F'
        rw [h_eq, hFr_eq]
      have hlex_self : LexLt F F := by
        conv_lhs => rw [hF_eq]
        exact hprops.2.2.2
      exact lexLt_irrefl F hlex_self
    · have hlex_ir : LexLt F (bumpFacet F j hb) := by
        change LexLt (F_ord idx) F'
        rw [← hFr_eq]
        exact hshell.1 idx r hlt
      exact lexLt_irrefl _ (lexLt_trans hlex_ir hprops.2.2.2)
  refine ⟨hjF, r, hr_lt_idx, ?_⟩
  rw [hFr_eq]
  exact Finset.subset_insert _ _

end LexShelling

end Papers.arxiv_2606_28610
