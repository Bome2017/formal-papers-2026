module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map of
   a symplectic column by decreasing the rank by one", arXiv:2607.25976,
   https://arxiv.org/abs/2607.25976. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.ReductionComposition
public import Papers.arxiv_2607_25976.Surjectivity

/-!
# Inductive Factorization of the Inverse Symplectic Reduction Map

This module formalizes the splitting and adjunction operators $\bigwedge$, $\bigwedge^{-1}$,
$\bigvee$, $\bigvee^{-1}$ and Theorem `thm:inversemaps` (`\eqref{inversefactorization}`) of
Olga Azenhas, *"The inverse reduction map of a symplectic column by decreasing the rank by one"*
(`arXiv:2607.25976`, Section 4.3).

## Main declarations

- `opWedge`, `opWedgeInv`, `opVee`, `opVeeInv`: column adjunction and bottom-entry splitting
  operators together with `op_wedge_vee_inverse_laws`.
- `thm_inversemaps_succ`, `thm_inversemaps`: inductive factorization of `invRedCol` for `t = 0`,
  `t = 1`, and `2 ≤ t` via the 7-step reverse Watanabe composition
  $\bigvee^{-1} \circ (K^{-1}, \mathrm{id}) \circ R_{l-1, 2n-1} \circ (\redu_{l-1}^{-1},
  \mathrm{id}) \circ R_{2n-1, t-1} \circ (K, \mathrm{id}) \circ \bigwedge^{-1}$.
-/

public section

namespace Papers.arxiv_2607_25976

open Finset
open SymplecticTableau
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

private theorem max'_toColFinset_eq {m t : ℕ} (ht : 1 ≤ t) (T : BoundedSSYT m (vertical t))
    (hne : (toColFinset T).Nonempty) : (toColFinset T).max' hne = T.1 (t - 1) 0 := by
  have hcast : ∀ (k : ℕ) (hk : k + 1 = t) (G : BoundedSSYT m (vertical t)),
      (toColFinset G).max' (card_pos.mp (by rw [card_toColFinset G]; omega)) = G.1 k 0 := by
    rintro k rfl G
    exact max'_toColFinset G _
  exact hcast (t - 1) (by omega) T

private theorem paritySwap_of_even {x : ℕ} (hx : Even x) : paritySwap x = x + 1 := by
  rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

private theorem paritySwap_of_odd {x : ℕ} (hx : ¬ Even x) : paritySwap x = x - 1 := by
  rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]

/-- Column adjunction operator $\bigwedge$: adjoins a singleton column strictly below a height-`t`
column to form a height-`(t + 1)` column. -/
def opWedge (m t : ℕ) :
    {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical t) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0} →
    BoundedSSYT m (vertical (t + 1)) :=
  colAppendTop

/-- Definitional equality `opWedge m t = colAppendTop`. -/
theorem opWedge_def (m t : ℕ) : opWedge m t = colAppendTop := by rfl

/-- Entry finset of `opWedge m t p`. -/
@[simp]
theorem toColFinset_opWedge (m t : ℕ)
    (p : {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical t) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0}) :
    toColFinset (opWedge m t p) = insert (p.1.1.1 0 0) (toColFinset p.1.2) := by
  rw [opWedge_def, toColFinset_colAppendTop]

/-- Inverse column adjunction operator $\bigwedge^{-1}$: detaches the bottom entry of a
height-`(t + 1)` column. -/
def opWedgeInv (m t : ℕ) :
    BoundedSSYT m (vertical (t + 1)) →
    {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical t) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0} :=
  colSplitTop

/-- Definitional equality `opWedgeInv m t = colSplitTop`. -/
theorem opWedgeInv_def (m t : ℕ) : opWedgeInv m t = colSplitTop := by rfl

/-- Entry finset of the detached singleton component of `opWedgeInv m t T`. -/
@[simp]
theorem toColFinset_opWedgeInv_fst (m t : ℕ) (T : BoundedSSYT m (vertical (t + 1))) :
    toColFinset (opWedgeInv m t T).1.1 = {T.1 t 0} := by
  rw [opWedgeInv_def, toColFinset_colSplitTop_fst]

/-- Entry finset of the truncated sub-column component of `opWedgeInv m t T`. -/
@[simp]
theorem toColFinset_opWedgeInv_snd (m t : ℕ) (T : BoundedSSYT m (vertical (t + 1))) :
    toColFinset (opWedgeInv m t T).1.2 = (toColFinset T).erase (T.1 t 0) := by
  rw [opWedgeInv_def, toColFinset_colSplitTop_snd]

/-- Column splitting operator $\bigvee$: detaches the bottom entry of a height-`(l + 1)` column.
-/
def opVee (m l : ℕ) :
    BoundedSSYT m (vertical (l + 1)) →
    {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical l) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0} :=
  colSplitTop

/-- Definitional equality `opVee m l = colSplitTop`. -/
theorem opVee_def (m l : ℕ) : opVee m l = colSplitTop := by rfl

/-- Entry finset of the detached singleton component of `opVee m l T`. -/
@[simp]
theorem toColFinset_opVee_fst (m l : ℕ) (T : BoundedSSYT m (vertical (l + 1))) :
    toColFinset (opVee m l T).1.1 = {T.1 l 0} := by
  rw [opVee_def, toColFinset_colSplitTop_fst]

/-- Entry finset of the truncated sub-column component of `opVee m l T`. -/
@[simp]
theorem toColFinset_opVee_snd (m l : ℕ) (T : BoundedSSYT m (vertical (l + 1))) :
    toColFinset (opVee m l T).1.2 = (toColFinset T).erase (T.1 l 0) := by
  rw [opVee_def, toColFinset_colSplitTop_snd]

/-- Inverse column splitting operator $\bigvee^{-1}$: adjoins a singleton column strictly below a
height-`l` column to form a height-`(l + 1)` column. -/
def opVeeInv (m l : ℕ) :
    {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical l) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0} →
    BoundedSSYT m (vertical (l + 1)) :=
  colAppendTop

/-- Definitional equality `opVeeInv m l = colAppendTop`. -/
theorem opVeeInv_def (m l : ℕ) : opVeeInv m l = colAppendTop := by rfl

/-- Entry finset of `opVeeInv m l p`. -/
@[simp]
theorem toColFinset_opVeeInv (m l : ℕ)
    (p : {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical l) //
      ∀ x ∈ toColFinset p.2, x < p.1.1 0 0}) :
    toColFinset (opVeeInv m l p) = insert (p.1.1.1 0 0) (toColFinset p.1.2) := by
  rw [opVeeInv_def, toColFinset_colAppendTop]

/-- Two-sided inverse laws for `opWedge` / `opWedgeInv` and `opVee` / `opVeeInv`. -/
theorem op_wedge_vee_inverse_laws (m t l : ℕ) :
    (∀ T, opWedge m t (opWedgeInv m t T) = T) ∧
    (∀ p, opWedgeInv m t (opWedge m t p) = p) ∧
    (∀ T, opVeeInv m l (opVee m l T) = T) ∧
    (∀ p, opVee m l (opVeeInv m l p) = p) := by
  simp only [opWedge_def, opWedgeInv_def, opVee_def, opVeeInv_def]
  exact ⟨colAppendTop_colSplitTop, colSplitTop_colAppendTop, colAppendTop_colSplitTop,
    colSplitTop_colAppendTop⟩

/-- Inductive factorization of `invRedCol` for `l = l' + 1` and `t = t' + 2` (`2 ≤ t`):
`invRedCol` coincides with the 7-step composition
$\bigvee^{-1} \circ (K^{-1}, \mathrm{id}) \circ R_{l-1, 2n-1} \circ (\redu_{l-1}^{-1},
\mathrm{id}) \circ R_{2n-1, t-1} \circ (K, \mathrm{id}) \circ \bigwedge^{-1}$. -/
theorem thm_inversemaps_succ {n l' t' : ℕ} (hl : l' + 1 ≤ 2 * n)
    (ht : t' + 2 ≤ min (l' + 1) (2 * n - (l' + 1))) (hev : Even (l' + 1 - (t' + 2)))
    {b : BoundedSSYT (2 * n) (vertical (t' + 2))} (hb : IsSymplectic b) :
    let p := opWedgeInv (2 * n) (t' + 1) b
    let cd := columnRMatrix (colK p.1.1, p.1.2)
    have hn_pos : 0 < n := by omega
    have hl' : l' ≤ 2 * n := by omega
    have ht' : t' + 1 ≤ min l' (2 * n - l') := by omega
    have hev' : Even (l' - (t' + 1)) := by
      rwa [show l' - (t' + 1) = l' + 1 - (t' + 2) by omega]
    have hcd1_sym : IsSymplectic cd.1 := by
      rw [isSymplectic_iff_isSymplecticFinset, toColFinset_columnRMatrix_fst,
        toColFinset_colK]
      have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; omega)
      have hmax : (toColFinset b).max' hne = b.1 (t' + 1) 0 := by
        simpa using max'_toColFinset_eq (by omega : 1 ≤ t' + 2) b hne
      have hp1 : p.1.1.1 0 0 = (toColFinset b).max' hne := by
        have hm : p.1.1.1 0 0 ∈ toColFinset p.1.1 :=
          (mem_toColFinset _).mpr ⟨0, by simp, rfl⟩
        rw [toColFinset_opWedgeInv_fst, ← hmax, mem_singleton] at hm
        exact hm
      have hp2 : toColFinset p.1.2 = (toColFinset b).erase ((toColFinset b).max' hne) := by
        rw [toColFinset_opWedgeInv_snd, ← hmax]
      rw [hp1, hp2]
      by_cases hsuf : hasParityFixedSuffix (toColFinset b)
      · have hs := invRedFinset_suffix_spec hl (toColFinset_subset_range b)
          ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rw [card_toColFinset b]; omega)
          (by rwa [card_toColFinset b]) (by rwa [card_toColFinset b]) hsuf
        rw [hs.2.2.1]
        exact hs.2.2.2.1.2.1
      · have hns := invRedFinset_no_suffix_spec hl (toColFinset_subset_range b)
          ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rw [card_toColFinset b]; omega)
          (by rwa [card_toColFinset b]) (by rwa [card_toColFinset b]) hsuf
        rw [hns.1]
        exact hns.2.1.2.1
    let c := invRedCol hl' ht' hev' hcd1_sym
    let kb := columnRMatrix (c, cd.2)
    let a_top := colKInv hn_pos kb.1
    ∃ hlt : ∀ z ∈ toColFinset kb.2, z < a_top.1 0 0,
      invRedCol hl ht hev hb = opVeeInv (2 * n) l' ⟨(a_top, kb.2), hlt⟩ := by
  intro p cd hn_pos hl' ht' hev' hcd1_sym c kb a_top
  have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; omega)
  have hmax : (toColFinset b).max' hne = b.1 (t' + 1) 0 := by
    simpa using max'_toColFinset_eq (by omega : 1 ≤ t' + 2) b hne
  have hp1 : p.1.1.1 0 0 = (toColFinset b).max' hne := by
    have hm : p.1.1.1 0 0 ∈ toColFinset p.1.1 :=
      (mem_toColFinset _).mpr ⟨0, by simp, rfl⟩
    rw [toColFinset_opWedgeInv_fst, ← hmax, mem_singleton] at hm
    exact hm
  have hp2 : toColFinset p.1.2 = (toColFinset b).erase ((toColFinset b).max' hne) := by
    rw [toColFinset_opWedgeInv_snd, ← hmax]
  set cd0 := columnRMatrixFinset ((range (2 * n)).erase (paritySwap ((toColFinset b).max' hne)))
    ((toColFinset b).erase ((toColFinset b).max' hne))
  have hcd1_set : toColFinset cd.1 = cd0.1 := by
    simp only [cd, toColFinset_columnRMatrix_fst, toColFinset_colK, hp1, hp2, cd0]
  have hcd2_set : toColFinset cd.2 = cd0.2 := by
    simp only [cd, toColFinset_columnRMatrix_snd, toColFinset_colK, hp1, hp2, cd0]
  have hc_set : toColFinset c = invRedFinset n l' cd0.1 := by
    simp only [c, toColFinset_invRedCol, hcd1_set]
  set kb0 := columnRMatrixFinset (invRedFinset n l' cd0.1) cd0.2
  have hkb1_set : toColFinset kb.1 = kb0.1 := by
    simp only [kb, toColFinset_columnRMatrix_fst, hc_set, hcd2_set, kb0]
  have hkb2_set : toColFinset kb.2 = kb0.2 := by
    simp only [kb, toColFinset_columnRMatrix_snd, hc_set, hcd2_set, kb0]
  have hmiss_card : (range (2 * n) \ toColFinset kb.1).card = 1 := by
    rw [card_sdiff_of_subset (toColFinset_subset_range kb.1), card_range, card_toColFinset kb.1]
    omega
  have hmiss_ne : (range (2 * n) \ toColFinset kb.1).Nonempty := card_pos.mp (by omega)
  obtain ⟨y0, hy0⟩ := card_eq_one.mp hmiss_card
  have hy0_mem : y0 ∈ range (2 * n) \ toColFinset kb.1 := hy0 ▸ mem_singleton_self y0
  have hy0_lt : y0 < 2 * n := mem_range.mp (sdiff_subset hy0_mem)
  have hkb1_er : toColFinset kb.1 = (range (2 * n)).erase y0 := by
    ext z
    have hz_iff : z ∈ range (2 * n) \ toColFinset kb.1 ↔ z = y0 := by rw [hy0, mem_singleton]
    simp only [mem_sdiff, mem_range, mem_erase] at hz_iff ⊢
    constructor
    · intro hz
      refine ⟨fun h ↦ ?_, mem_range.mp (toColFinset_subset_range kb.1 hz)⟩
      subst h
      exact (hz_iff.mpr rfl).2 hz
    · rintro ⟨hne_z, hzr⟩
      by_contra hnot
      exact hne_z (hz_iff.mp ⟨hzr, hnot⟩)
  have hatop_val : a_top.1 0 0 = paritySwap y0 := by
    have hm : a_top.1 0 0 ∈ toColFinset a_top :=
      (mem_toColFinset _).mpr ⟨0, by simp, rfl⟩
    rw [toColFinset_colKInv hn_pos kb.1 hy0_lt hkb1_er, mem_singleton] at hm
    exact hm
  have hmiss0_eq : range (2 * n) \ kb0.1 = {y0} := by
    rw [← hkb1_set, hy0]
  have hmiss0_ne : (range (2 * n) \ kb0.1).Nonempty := hmiss0_eq ▸ singleton_nonempty y0
  have hmin0 : (range (2 * n) \ kb0.1).min' hmiss0_ne = y0 := by
    simp_rw [hmiss0_eq]
    exact min'_singleton y0
  have hfin_eq : invRedFinset n (l' + 1) (toColFinset b) =
      insert (a_top.1 0 0) (toColFinset kb.2) := by
    rw [invRedFinset_succ_of_two_le n l' (by rw [card_toColFinset b]; omega)]
    dsimp only
    change insert (if hm : (range (2 * n) \ kb0.1).Nonempty then
      paritySwap ((range (2 * n) \ kb0.1).min' hm) else 0) kb0.2 = _
    rw [dite_eq_left hmiss0_ne, hmin0, ← hatop_val, hkb2_set]
  have hlt : ∀ z ∈ toColFinset kb.2, z < a_top.1 0 0 := by
    by_cases hsuf : hasParityFixedSuffix (toColFinset b)
    · have hs := invRedFinset_suffix_spec hl (toColFinset_subset_range b)
        ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rw [card_toColFinset b]; omega)
        (by rwa [card_toColFinset b]) (by rwa [card_toColFinset b]) hsuf
      have hodd_bt : ¬ Even ((toColFinset b).max' hne) := hs.2.1.1
      have hB_bar_ad := hs.2.2.2.1
      rcases hs with ⟨_, _, hcd_sp, _, _, s, hs_even, ha_bar_eq, _, ha_eq⟩
      have hsub_bar := (invRedFinset_spec n l' (by omega) _ hB_bar_ad.1 hB_bar_ad.2.1
        hB_bar_ad.2.2.1 hB_bar_ad.2.2.2).1
      set b_t := (toColFinset b).max' hne
      set r := maxSuffixIntervalLenFinset (toColFinset b)
      set a_bar := invRedFinset n l' (bBarFinset (toColFinset b) b_t r)
      have ha_bar_R1 : a_bar ⊆ range (b_t - 2 + s + 1) := fun z hz ↦ by
        have hz' := hz
        rw [ha_bar_eq, mem_union, mem_filter, mem_Icc] at hz'
        rw [mem_range]
        rcases hz' with ⟨_, hzl⟩ | ⟨_, hzr⟩ <;> omega
      have hx_le : b_t - r - 1 ≤ b_t - 2 + s := by omega
      have hIcc_bar : Icc (b_t - r - 1) (b_t - 2 + s) ⊆ a_bar := fun z hz ↦
        ha_bar_eq ▸ mem_union_right _ hz
      have hbd1 : b_t - 2 + s + 1 < 2 * n := by
        have hc := invRedFinset_spec n (l' + 1) hl (toColFinset b) (toColFinset_subset_range b)
          ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rwa [card_toColFinset b])
          (by rwa [card_toColFinset b])
        have hm := hc.1 (ha_eq ▸ mem_union_right _ (mem_insert_self _ _))
        rw [mem_range] at hm
        exact hm
      have hkb_sp : kb0 =
          ((range (2 * n)).erase (b_t - 2 + s + 1),
            (a_bar.erase (b_t - r - 1)) ∪ {b_t - 2 + s + 1}) := by
        dsimp only [kb0, cd0]
        rw [hcd_sp]
        exact columnRMatrixFinset_complement_interval ha_bar_R1 hx_le hbd1 hIcc_bar
      have hy0_eq : y0 = b_t - 2 + s + 1 := by
        have hm : b_t - 2 + s + 1 ∈ range (2 * n) \ kb0.1 := by
          rw [hkb_sp]; simp [hbd1]
        rw [hmiss0_eq, mem_singleton] at hm
        exact hm.symm
      have hatop_eq : a_top.1 0 0 = b_t - 2 + s + 2 := by
        have he : Even (b_t - 2 + s + 1) := by
          rw [Nat.even_iff] at hodd_bt hs_even ⊢
          omega
        rw [hatop_val, hy0_eq, paritySwap_of_even he]
      intro z hz
      rw [hkb2_set, hkb_sp] at hz
      dsimp only at hz
      rw [hatop_eq]
      rcases mem_union.mp hz with hze | hzs
      · have hzr := mem_range.mp (ha_bar_R1 (mem_of_mem_erase hze))
        omega
      · rw [mem_singleton.mp hzs]; omega
    · have hns := invRedFinset_no_suffix_spec hl (toColFinset_subset_range b)
        ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rw [card_toColFinset b]; omega)
        (by rwa [card_toColFinset b]) (by rwa [card_toColFinset b]) hsuf
      rcases hns with ⟨hcd_sp, hB'_ad, _, s, hs_even, ha_ind, _, h_out, h_in, _⟩
      set b_t := (toColFinset b).max' hne
      set B' := (toColFinset b).erase b_t
      set a_hat := invRedFinset n l' B'
      have ha_hat_sub : a_hat ⊆ range (2 * n) :=
        (invRedFinset_spec n l' (by omega) _ hB'_ad.1 hB'_ad.2.1 hB'_ad.2.2.1
          hB'_ad.2.2.2).1
      by_cases hx_in : paritySwap b_t ∈ a_hat
      · have h_i := h_in hx_in
        have ha_in := (invRedFinset_spec n (l' + 1) hl (toColFinset b) (toColFinset_subset_range b)
          ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rwa [card_toColFinset b])
          (by rwa [card_toColFinset b])).1
        have hkb_sp : kb0 = columnRMatrixFinset a_hat ((range (2 * n)).erase (paritySwap b_t)) := by
          dsimp only [kb0, cd0]
          rw [hcd_sp]
        have hne' : B'.Nonempty := card_pos.mp (by
          rw [card_erase_of_mem (max'_mem _ hne), card_toColFinset b]; omega)
        set b_prev := B'.max' hne'
        set L := if Even b_prev then b_prev + 2 else b_prev + 1
        have hnot_cases : Even b_t ∨ b_t - 1 ∉ toColFinset b := by
          have hiff := hasParityFixedSuffix_iff hne
          by_contra h
          rw [not_or, not_not] at h
          exact hsuf (hiff.mpr h)
        have hL_le_x : L ≤ paritySwap b_t := by
          have hle_x : b_prev < b_t := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase
            (max'_mem B' hne'))) (mem_erase.mp (max'_mem B' hne')).1
          by_cases hev_bt : Even b_t
          · rw [paritySwap_of_even hev_bt]
            dsimp only [L]
            split_ifs with hev_p
            · rw [Nat.even_iff] at hev_bt hev_p; omega
            · omega
          · have hbt_pos : 1 ≤ b_t := Nat.pos_of_ne_zero fun h0 ↦ hev_bt (h0 ▸ Even.zero)
            have hmiss_bt : b_t - 1 ∉ toColFinset b := hnot_cases.resolve_left hev_bt
            have hle_2 : b_prev + 2 ≤ b_t := by
              have hm := mem_of_mem_erase (max'_mem B' hne')
              have hne1 : b_prev + 1 ≠ b_t := fun h ↦
                hmiss_bt (by rw [← h, Nat.add_sub_cancel]; exact hm)
              omega
            rw [paritySwap_of_odd hev_bt]
            dsimp only [L]
            split_ifs with hev_p
            · have hne2 : b_prev + 2 ≠ b_t := fun h ↦
                hev_bt (h ▸ (by rw [Nat.even_iff] at hev_p ⊢; omega))
              omega
            · omega
        have hs_pos : 0 < s := by
          by_contra! hs0
          have hs0' : s = 0 := by omega
          rw [hs0', Nat.add_zero] at ha_ind
          have hmem_x := hx_in
          rw [ha_ind] at hmem_x
          have hbp_lt_x : b_prev < paritySwap b_t := by
            have hbp_lt_L : b_prev < L := by dsimp only [L]; split_ifs <;> omega
            exact hbp_lt_L.trans_le hL_le_x
          by_cases hodd_p : ¬ Even b_prev
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd_p h)] at hmem_x
            rcases mem_union.mp hmem_x with h1 | hI
            · rcases mem_union.mp h1 with hf | hs1
              · have := (mem_filter.mp hf).2; omega
              · rw [mem_singleton.mp hs1] at hbp_lt_x; omega
            · have := mem_Icc.mp hI; omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd_p)] at hmem_x
            rcases mem_union.mp hmem_x with h1 | hI
            · rcases mem_union.mp h1 with hf | hs1
              · have := (mem_filter.mp hf).2; omega
              · rw [mem_singleton.mp hs1] at hbp_lt_x; omega
            · have := mem_Icc.mp hI; omega
        have hs2 : 2 ≤ s := by rcases hs_even with ⟨k, hk⟩; omega
        set R_end := L + s - 1
        have hR1 : R_end + 1 = L + s := by omega
        have ha_ind_L : a_hat = a_hat.filter (· < b_prev) ∪ {b_prev} ∪ Icc L R_end := by
          conv_lhs => rw [ha_ind]
          by_cases hodd_p : ¬ Even b_prev
          · have hL_val : L = b_prev + 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hodd_p)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd_p h), hL_val]
            congr 1
            ext z; simp only [mem_Icc]; omega
          · have hev_p : Even b_prev := not_not.mp hodd_p
            have hL_val : L = b_prev + 2 := ite_eq_left_iff.mpr (fun h ↦ absurd hev_p h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd hev_p h), hL_val]
            congr 1
            ext z; simp only [mem_Icc]; omega
        have hL_lt_1 : L + s + 1 < 2 * n := by
          have hm : L + s + 1 ∈ invRedFinset n (l' + 1) (toColFinset b) := by
            rw [h_i.1]
            by_cases hodd_p : ¬ Even b_prev
            · have hL_val : L = b_prev + 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hodd_p)
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd_p h)]
              apply mem_union_right
              rw [hL_val, mem_Icc]
              omega
            · have hev_p : Even b_prev := not_not.mp hodd_p
              have hL_val : L = b_prev + 2 := ite_eq_left_iff.mpr (fun h ↦ absurd hev_p h)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd hev_p h)]
              apply mem_union_right
              rw [hL_val, mem_Icc]
              omega
          exact mem_range.mp (ha_in hm)
        have hR1_lt : R_end + 1 < 2 * n := by omega
        have hbp_lt_L : b_prev < L := by dsimp only [L]; split_ifs <;> omega
        have ha_sub_R1 : a_hat ⊆ range (R_end + 1) := fun z hz ↦ by
          rw [mem_range]
          have hz' := hz
          rw [ha_ind_L, mem_union, mem_union, mem_filter, mem_singleton, mem_Icc] at hz'
          rcases hz' with (⟨_, hzl⟩ | rfl) | ⟨_, hzr⟩ <;> omega
        have hx_le_R : paritySwap b_t ≤ R_end := by
          have hm := hx_in
          rw [ha_ind_L, mem_union, mem_union, mem_filter, mem_singleton, mem_Icc] at hm
          rcases hm with (⟨_, hzl⟩ | hbp) | ⟨_, hzr⟩
          · omega
          · omega
          · exact hzr
        have hIcc_hat : Icc (paritySwap b_t) R_end ⊆ a_hat := fun z hz ↦ by
          have hz1 := (mem_Icc.mp hz).1
          have hz2 := (mem_Icc.mp hz).2
          rw [ha_ind_L]
          exact mem_union_right _ (mem_Icc.mpr ⟨hL_le_x.trans hz1, hz2⟩)
        have hkb_sp2 := columnRMatrixFinset_complement_interval ha_sub_R1 hx_le_R hR1_lt hIcc_hat
        rw [← hkb_sp] at hkb_sp2
        have hy0_eq : y0 = R_end + 1 := by
          have hm : R_end + 1 ∈ range (2 * n) \ kb0.1 := by
            rw [hkb_sp2]; simp [hR1_lt]
          rw [hmiss0_eq, mem_singleton] at hm
          exact hm.symm
        have hLp_even : Even L := by
          dsimp only [L]
          split_ifs with hev_p
          · rcases hev_p with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
          · rcases Nat.not_even_iff_odd.mp hev_p with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        have hRe : Even (R_end + 1) := by
          rw [hR1]
          rcases hLp_even with ⟨k1, hk1⟩
          rcases hs_even with ⟨k2, hk2⟩
          exact ⟨k1 + k2, by omega⟩
        have hatop_eq : a_top.1 0 0 = R_end + 2 := by
          rw [hatop_val, hy0_eq, paritySwap_of_even hRe]
        intro z hz
        rw [hkb2_set, hkb_sp2] at hz
        dsimp only at hz
        rw [hatop_eq]
        rcases mem_union.mp hz with hze | hzs
        · have := mem_range.mp (ha_sub_R1 (mem_of_mem_erase hze)); omega
        · rw [mem_singleton.mp hzs]; omega
      · have h_o := h_out hx_in
        have ha_sub_bt : a_hat ⊆ range b_t := by
          by_cases hev_bt : Even b_t
          · exact h_o.2.1 hev_bt
          · exact (h_o.2.2 hev_bt).trans (range_mono (Nat.sub_le _ _))
        have hbt_lt : b_t < 2 * n := mem_range.mp (toColFinset_subset_range b (max'_mem _ hne))
        have hpx_lt : paritySwap b_t < 2 * n := (paritySwap_lt_two_mul_iff _ _).mpr hbt_lt
        have ha_sub_x : a_hat ⊆ range (paritySwap b_t) := by
          by_cases hev_bt : Even b_t
          · rw [paritySwap_of_even hev_bt]; exact ha_sub_bt.trans (range_mono (by omega))
          · rw [paritySwap_of_odd hev_bt]; exact h_o.2.2 hev_bt
        have ha_sub_k0 : a_hat ⊆ (range (2 * n)).erase (paritySwap b_t) := fun z hz ↦
          mem_erase.mpr ⟨(mem_range.mp (ha_sub_x hz)).ne, ha_hat_sub hz⟩
        have hkb_sp : kb0 = ((range (2 * n)).erase (paritySwap b_t), a_hat) := by
          dsimp only [kb0, cd0]
          rw [hcd_sp]
          exact (columnRMatrixFinset_eq_swap_of_subset ha_sub_k0).1
        have hy0_eq : y0 = paritySwap b_t := by
          have hm : paritySwap b_t ∈ range (2 * n) \ kb0.1 := by
            rw [hkb_sp]; simp [hpx_lt]
          rw [hmiss0_eq, mem_singleton] at hm
          exact hm.symm
        have hatop_eq : a_top.1 0 0 = b_t := by
          rw [hatop_val, hy0_eq, paritySwap_paritySwap]
        intro z hz
        rw [hkb2_set, hkb_sp] at hz
        dsimp only at hz
        rw [hatop_eq]
        exact mem_range.mp (ha_sub_bt hz)
  refine ⟨hlt, ?_⟩
  apply toColFinset_injective
  rw [toColFinset_invRedCol, toColFinset_opVeeInv, hfin_eq]

/-- Inductive factorization of `invRedCol` (Theorem `thm:inversemaps`): covers `t = 0` (`Even l`),
`t = 1` (`¬ Even l`), and `2 ≤ t` via the 7-step reverse Watanabe composition. -/
theorem thm_inversemaps {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    (t = 0 → toColFinset (invRedCol hl ht hev hb) = range l) ∧
    (t = 1 →
      let x := b.1 0 0
      let l1 := if ¬ Even x then min (x - 1) (l - 1) else min x (l - 1)
      let l2 := l - 1 - l1
      (toColFinset (invRedCol hl ht hev hb)) =
        range l1 ∪ {x} ∪
          if ¬ Even x then Icc (x + 1) (x + l2) else Icc (x + 2) (x + 1 + l2)) ∧
    (2 ≤ t →
      (∃ (l' t' : ℕ) (ht' : t' + 2 = t), l' + 1 = l ∧
        let b' : BoundedSSYT (2 * n) (vertical (t' + 2)) :=
          ofColFinset (toColFinset b) (toColFinset_subset_range b) (by rw [card_toColFinset b, ht'])
        let p := opWedgeInv (2 * n) (t' + 1) b'
        let cd := columnRMatrix (colK p.1.1, p.1.2)
        ∃ (hn_pos : 0 < n) (hl_sub : l' ≤ 2 * n) (ht_sub : t' + 1 ≤ min l' (2 * n - l'))
          (hev_sub : Even (l' - (t' + 1))) (hcd1_sym : IsSymplectic cd.1),
          let c := invRedCol hl_sub ht_sub hev_sub hcd1_sym
          let kb := columnRMatrix (c, cd.2)
          let a_top := colKInv hn_pos kb.1
          ∃ hlt : ∀ z ∈ toColFinset kb.2, z < a_top.1 0 0,
            toColFinset (invRedCol hl ht hev hb) =
              toColFinset (opVeeInv (2 * n) l' ⟨(a_top, kb.2), hlt⟩))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hb0 : toColFinset b = ∅ := card_eq_zero.mp (card_toColFinset b)
    rw [toColFinset_invRedCol, hb0, invRedFinset_empty]
  · rintro rfl
    have hl1 : 1 ≤ l := by omega
    have hb_eq : toColFinset b = {b.1 0 0} := by
      ext z
      rw [mem_toColFinset, mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain rfl : i = 0 := by omega
        rfl
      · rintro rfl
        exact ⟨0, by decide, rfl⟩
    have hcast : ∀ (l' : ℕ) (hl' : l' + 1 = l),
        toColFinset (invRedCol hl ht hev hb) =
          let x := b.1 0 0
          let l1 := if ¬ Even x then min (x - 1) (l - 1) else min x (l - 1)
          let l2 := l - 1 - l1
          range l1 ∪ {x} ∪
            if ¬ Even x then Icc (x + 1) (x + l2) else Icc (x + 2) (x + 1 + l2) := by
      rintro l' rfl
      rw [toColFinset_invRedCol, hb_eq, invRedFinset_singleton]
      simp only [Nat.add_sub_cancel]
    exact hcast (l - 1) (by omega)
  · intro ht2
    have hlt2 : 2 ≤ l := by omega
    have hcast : ∀ (l' t' : ℕ) (hl' : l' + 1 = l) (ht' : t' + 2 = t)
        (b0 : BoundedSSYT (2 * n) (vertical (t' + 2))) (hb0 : IsSymplectic b0),
        toColFinset b0 = toColFinset b →
        let p := opWedgeInv (2 * n) (t' + 1) b0
        let cd := columnRMatrix (colK p.1.1, p.1.2)
        ∃ (hn_pos : 0 < n) (hl_sub : l' ≤ 2 * n) (ht_sub : t' + 1 ≤ min l' (2 * n - l'))
          (hev_sub : Even (l' - (t' + 1))) (hcd1_sym : IsSymplectic cd.1),
          let c := invRedCol hl_sub ht_sub hev_sub hcd1_sym
          let kb := columnRMatrix (c, cd.2)
          let a_top := colKInv hn_pos kb.1
          ∃ hlt : ∀ z ∈ toColFinset kb.2, z < a_top.1 0 0,
            toColFinset (invRedCol hl ht hev hb) =
              toColFinset (opVeeInv (2 * n) l' ⟨(a_top, kb.2), hlt⟩) := by
      rintro l' t' rfl rfl b0 hb0 hcol
      have hb_eq : b0 = b := toColFinset_injective _ _ hcol
      subst hb_eq
      obtain ⟨hlt, heq⟩ := thm_inversemaps_succ hl ht hev hb
      exact ⟨by omega, by omega, by omega, by rwa [show l' - (t' + 1) = l' + 1 - (t' + 2) by omega],
        _, hlt, congrArg toColFinset heq⟩
    set b' : BoundedSSYT (2 * n) (vertical ((t - 2) + 2)) :=
      ofColFinset (toColFinset b) (toColFinset_subset_range b) (by rw [card_toColFinset b]; omega)
    have hb' : IsSymplectic b' :=
      (isSymplectic_ofColFinset_iff _ _ _).mpr ((isSymplectic_iff_isSymplecticFinset b).mp hb)
    exact ⟨l - 1, t - 2, by omega, by omega,
      hcast (l - 1) (t - 2) (by omega) (by omega) b' hb' (toColFinset_ofColFinset _ _ _)⟩

end Papers.arxiv_2607_25976
