module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04809.DescendingStar
public import Papers.arxiv_2610_04809.Majorization

/-!
# Master Path-Family Counting Formula for Descending Star Networks

Formalizes the master submatrix permanent counting identity for descending star networks
$F \in \mathcal{D}_n$ (Theorem `\label{thm: master counting}` / backbone of Section 3.2 in
S. Pan, M. Skandera, and J. Wang, *From Unit Interval Orders to Totally Nonnegative Matrices:
Permanental Inequalities and Bruhat-Increasing Bijections*, `arXiv:2610.04809`), proved under
standard Lean axioms:
$$
  |\Pi_{S, S}(F)| \prod_{t=0}^{r-2} |S \cap [c_t, d_{t+1}]|!
  = \prod_{t=0}^{r-1} |S \cap [c_t, d_t]|!.
$$

## Main declarations

- `intervalCardOn`, `DescendingStarNetwork.starSize`, `DescendingStarNetwork.starOverlap`,
  `intervalCardOn_univ`, `intervalCardOn_residueFinset`.
- `permanent_submatrix_dsnList_mul_prod`, `DescendingStarNetwork.permanent_submatrix_mul_prod`.

## Formalization Notes

None (the counting corollaries and the repair to `\label{eq:counting top-bots}` live in
`Papers/arxiv_2610_04809/StarCorollaries.lean`).
-/

public section

open Finset Matrix TauCeti
open scoped Nat

namespace Papers.arxiv_2610_04809

/-! ### 1. Interval Counts, `dsnListToPlanar` Path Matrix Entries, and Master Counting Formula -/

section MasterCounting

/-- Number of elements of `S : Finset (Fin n)` lying in `[iv.1, iv.2]`. -/
def intervalCardOn {n : ℕ} (S : Finset (Fin n)) (iv : Fin n × Fin n) : ℕ :=
  (S.filter fun x ↦ iv.1 ≤ x ∧ x ≤ iv.2).card

theorem intervalCardOn_def {n : ℕ} (S : Finset (Fin n)) (iv : Fin n × Fin n) :
    intervalCardOn S iv = (S.filter fun x ↦ iv.1 ≤ x ∧ x ≤ iv.2).card := by rfl

/-- Size $m_t = d_t - c_t + 1$ of the `t`-th star in `F : DescendingStarNetwork n`. -/
def DescendingStarNetwork.starSize {n : ℕ} (F : DescendingStarNetwork n)
    (t : Fin F.intervals.length) : ℕ :=
  (F.intervals[t.val]).2.val + 1 - (F.intervals[t.val]).1.val

/-- Overlap $k_t = \max\{d_{t+1} - c_t + 1, 0\}$ between stars `t` and `t + 1` of `F`. -/
def DescendingStarNetwork.starOverlap {n : ℕ} (F : DescendingStarNetwork n)
    (t : Fin (F.intervals.length - 1)) : ℕ :=
  (F.intervals[t.val + 1]'(by omega)).2.val + 1 - (F.intervals[t.val]'(by omega)).1.val

theorem intervalCardOn_univ {n : ℕ} {c d : Fin n} (_hcd : c ≤ d) :
    intervalCardOn (Finset.univ : Finset (Fin n)) (c, d) = d.val + 1 - c.val := by
  have heq : ((Finset.univ : Finset (Fin n)).filter fun x ↦ c ≤ x ∧ x ≤ d).image Fin.val =
      Finset.Icc c.val d.val := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
      Fin.le_iff_val_le_val]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
      fun ⟨hc, hd⟩ ↦ ⟨⟨m, hd.trans_lt d.isLt⟩, ⟨hc, hd⟩, rfl⟩⟩
  rw [intervalCardOn_def, ← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Icc]

theorem intervalCardOn_univ_lt {n : ℕ} {c d : Fin n} (hdc : d < c) :
    intervalCardOn (Finset.univ : Finset (Fin n)) (c, d) = 0 := by
  rw [intervalCardOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h; exact hdc.not_ge (h.1.trans h.2)

theorem DescendingStarNetwork.intervalCardOn_univ_eq_starSize {n : ℕ}
    (F : DescendingStarNetwork n) (t : Fin F.intervals.length) :
    intervalCardOn Finset.univ (F.intervals[t.val]) = F.starSize t := by
  simpa [DescendingStarNetwork.starSize] using
    intervalCardOn_univ (F.fst_le_snd_getElem t.val t.isLt)

theorem DescendingStarNetwork.intervalCardOn_univ_eq_starOverlap {n : ℕ}
    (F : DescendingStarNetwork n) (t : Fin (F.intervals.length - 1)) :
    intervalCardOn Finset.univ
        ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2) =
      F.starOverlap t := by
  have hcov := F.fst_le_snd_succ_add_one t.val (by omega)
  by_cases hle : (F.intervals[t.val]'(by omega)).1 ≤ (F.intervals[t.val + 1]'(by omega)).2
  · simpa [DescendingStarNetwork.starOverlap] using intervalCardOn_univ hle
  · have hlt := not_le.mp hle
    rw [intervalCardOn_univ_lt hlt, DescendingStarNetwork.starOverlap]; omega

theorem DescendingStarNetwork.starOverlap_le_starSize {n : ℕ} (F : DescendingStarNetwork n)
    (t : Fin (F.intervals.length - 1)) :
    F.starOverlap t ≤ F.starSize ⟨t.val, by omega⟩ := by
  have hd : (F.intervals[t.val + 1]'(by omega)).2.val <
      (F.intervals[t.val]'(by omega)).2.val :=
    F.snd_strictAnti (lt_add_one t.val) (by omega)
  simp only [DescendingStarNetwork.starOverlap, DescendingStarNetwork.starSize]; omega

theorem DescendingStarNetwork.starOverlap_le_starSize_succ {n : ℕ} (F : DescendingStarNetwork n)
    (t : Fin (F.intervals.length - 1)) :
    F.starOverlap t ≤ F.starSize ⟨t.val + 1, by omega⟩ := by
  have hc : (F.intervals[t.val + 1]'(by omega)).1.val <
      (F.intervals[t.val]'(by omega)).1.val :=
    F.fst_strictAnti (lt_add_one t.val) (by omega)
  simp only [DescendingStarNetwork.starOverlap, DescendingStarNetwork.starSize]; omega

private lemma dsnList_pos_cons_iff {n : ℕ} (iv : Fin n × Fin n) (rest : List (Fin n × Fin n))
    (i j : Fin n) : 0 < (dsnListToPlanar (iv :: rest)).pathMatrix i j ↔
      0 < (dsnListToPlanar rest).pathMatrix i j ∨ (iv.1 ≤ i ∧ i ≤ iv.2 ∧ ∃ k : Fin n,
        iv.1 ≤ k ∧ k ≤ iv.2 ∧ 0 < (dsnListToPlanar rest).pathMatrix k j) := by
  cases rest with
  | cons _ _ =>
    rw [dsnListToPlanar_cons_cons, PlanarNetwork.pathMatrix_condComp_pos_iff,
      Matrix.mul_apply, Finset.sum_pos_iff]
    simp only [mem_univ, true_and, Nat.pos_iff_ne_zero, mul_ne_zero_iff,
      PlanarNetwork.pathMatrix_simpleStar, ne_eq, ite_eq_right_iff, one_ne_zero, not_forall]
    refine ⟨fun ⟨k, h1, h2⟩ ↦ (eq_or_ne i k).elim (· ▸ .inl h2) fun hn ↦ ?_,
      fun h ↦ h.elim (⟨i, by simp, ·⟩) fun ⟨_, _, k, _, _, e⟩ ↦ ⟨k, by simp [*], e⟩⟩
    simp only [hn, false_or] at h1; exact .inr ⟨h1.1.1, h1.1.2.1, k, h1.1.2.2.1, h1.1.2.2.2, h2⟩
  | nil =>
    simp only [dsnListToPlanar_singleton, dsnListToPlanar_nil,
      PlanarNetwork.pathMatrix_simpleStar, PlanarNetwork.pathMatrix_trivial, Matrix.one_apply]
    by_cases hij : i = j; · simp [hij]
    by_cases h : iv.1 ≤ i ∧ i ≤ iv.2 ∧ iv.1 ≤ j ∧ j ≤ iv.2
    · exact iff_of_true (by simp [h]) (.inr ⟨h.1, h.2.1, j, h.2.2.1, h.2.2.2, by simp⟩)
    · exact iff_of_false (by simp [h, hij]) fun h1 ↦ h1.elim (by simp [hij])
        fun ⟨h1, h2, k, hk1, hk2, hkj⟩ ↦ h ⟨h1, h2, by by_cases he : k = j <;> simp_all⟩

private lemma dsnList_diag_pos_aux {n : ℕ} (L : List (Fin n × Fin n)) (i : Fin n) :
    0 < (dsnListToPlanar L).pathMatrix i i := by
  induction L with
  | nil => simp
  | cons iv _ ih => exact (dsnList_pos_cons_iff iv _ i i).mpr (.inl ih)

private lemma dsnList_pos_iff_eq_of_gt_bound {n : ℕ} (L : List (Fin n × Fin n)) (d i j : Fin n)
    (hd : ∀ u ∈ L, u.2 ≤ d) (hij : d < i ∨ d < j) :
    0 < (dsnListToPlanar L).pathMatrix i j ↔ i = j := by
  induction L generalizing i with
  | nil => by_cases h : i = j <;> simp [PlanarNetwork.pathMatrix_trivial, h]
  | cons iv rest ih =>
    have hd0 := hd iv List.mem_cons_self; have hr u (hu : u ∈ rest) := hd u (.tail _ hu)
    rw [dsnList_pos_cons_iff iv rest i j, ih i hr hij]
    exact or_iff_left fun ⟨_, hi, k, _, hk, hkp⟩ ↦ hij.elim (fun h ↦ (hd0.trans_lt h).not_ge hi)
      fun h ↦ ((hk.trans hd0).trans_lt h).ne ((ih k hr (.inr h)).mp hkp)

private lemma dsnList_subsingleton_aux {n : ℕ} (L : List (Fin n × Fin n))
    (hfst : L.Pairwise (fun u v ↦ v.1 < u.1)) (hsnd : L.Pairwise (fun u v ↦ v.2 < u.2))
    (w : NetVertex n (Fin (dsnListToPlanar L).toNetwork.numMid)) (j : Fin n) :
    Subsingleton (ArrowWalk (dsnListToPlanar L).toNetwork.Adj w (.snk j)) := by
  induction L generalizing j with
  | nil => exact subsingleton_arrowWalk_trivialQuiver n w j
  | cons iv rest ih => cases rest with
    | nil => exact subsingleton_arrowWalk_simpleStarQuiver iv.1 iv.2 w j
    | cons iv₂ tail =>
      obtain ⟨hf1, hfr⟩ := List.pairwise_cons.mp hfst
      obtain ⟨_, hsr⟩ := List.pairwise_cons.mp hsnd
      have hdr u (hu : u ∈ iv₂ :: tail) :=
        (List.mem_cons.mp hu).elim (· ▸ le_rfl) fun hm ↦ ((List.pairwise_cons.mp hsr).1 u hm).le
      refine subsingleton_arrowWalk_condCompQuiver_simpleStar
        (dsnListToPlanar (iv₂ :: tail)).toNetwork iv.1 iv.2 (fun u m ↦ ih hfr hsr u m)
        (fun k₁ k₂ m hk1 _ hk2 _ hp1 hp2 ↦ ?_) w j
      by_cases hm : iv₂.2 < m
      · rw [(dsnList_pos_iff_eq_of_gt_bound _ iv₂.2 k₁ m hdr (.inr hm)).mp hp1,
          (dsnList_pos_iff_eq_of_gt_bound _ iv₂.2 k₂ m hdr (.inr hm)).mp hp2]
      · have hb k (hka : iv.1 ≤ k) (hp : 0 < (dsnListToPlanar (iv₂ :: tail)).pathMatrix k m) :
            iv₂.1 ≤ k ∧ k ≤ iv₂.2 := ⟨(hf1 iv₂ List.mem_cons_self).le.trans hka,
          by_contra fun hn ↦ (not_lt.mp hm).not_gt <|
            ((dsnList_pos_iff_eq_of_gt_bound _ iv₂.2 k m hdr (.inl (not_le.mp hn))).mp hp) ▸
              not_le.mp hn⟩
        cases tail with
        | nil => exact src_unique_simpleStarQuiver_eq (hb k₁ hk1 hp1) (hb k₂ hk2 hp2)
        | cons iv₃ tail' =>
          rw [dsnListToPlanar_cons_cons, PlanarNetwork.toNetwork_condComp,
            PlanarNetwork.toNetwork_simpleStar]
          exact src_unique_condCompQuiver_simpleStar_eq (dsnListToPlanar (iv₃ :: tail')).toNetwork
            (hb k₁ hk1 hp1) (hb k₂ hk2 hp2)

private lemma dsnList_pathMatrix_le_one {n : ℕ} (L : List (Fin n × Fin n))
    (hfst : L.Pairwise (fun u v ↦ v.1 < u.1)) (hsnd : L.Pairwise (fun u v ↦ v.2 < u.2))
    (i j : Fin n) : (dsnListToPlanar L).pathMatrix i j ≤ 1 :=
  (dsnListToPlanar L).toNetwork.pathMatrix_le_one_of_subsingleton i j
    (dsnList_subsingleton_aux L hfst hsnd (.src i) j)

private lemma dsnList_pathMatrix_eq_zero_or_one {n : ℕ} (L : List (Fin n × Fin n))
    (hfst : L.Pairwise (fun u v ↦ v.1 < u.1)) (hsnd : L.Pairwise (fun u v ↦ v.2 < u.2))
    (i j : Fin n) : (dsnListToPlanar L).pathMatrix i j = 0 ∨
      (dsnListToPlanar L).pathMatrix i j = 1 := by
  have := dsnList_pathMatrix_le_one L hfst hsnd i j; omega

private lemma dsnList_pathMatrix_eq_one_iff_of_le {n : ℕ} (L : List (Fin n × Fin n))
    (hfst : L.Pairwise (fun u v ↦ v.1 < u.1)) (hsnd : L.Pairwise (fun u v ↦ v.2 < u.2))
    {i j : Fin n} (hij : i ≤ j) :
    (dsnListToPlanar L).pathMatrix i j = 1 ↔
      i = j ∨ ∃ iv ∈ L, iv.1 ≤ i ∧ j ≤ iv.2 := by
  have h1 : (dsnListToPlanar L).pathMatrix i j = 1 ↔ 0 < (dsnListToPlanar L).pathMatrix i j := by
    have := dsnList_pathMatrix_le_one L hfst hsnd i j; omega
  rw [h1]
  rcases hij.eq_or_lt with rfl | hlt
  · simp [dsnList_diag_pos_aux]
  · simp only [hlt.ne, false_or]; clear h1 hfst
    induction L with
    | nil => simp [hlt.ne]
    | cons iv rest ih =>
      obtain ⟨hs1, hsr⟩ := List.pairwise_cons.mp hsnd
      rw [dsnList_pos_cons_iff iv rest i j]
      simp only [ih hsr, List.mem_cons, exists_eq_or_imp]
      refine ⟨fun h ↦ h.elim .inr fun ⟨hai, _, k, _, hkb, hkp⟩ ↦ .inl ⟨hai, by_contra fun hn ↦
        (not_le.mp hn).not_ge <| (dsnList_pos_iff_eq_of_gt_bound rest iv.2 k j
          (fun u hu ↦ (hs1 u hu).le) (.inr (not_le.mp hn))).mp hkp ▸ hkb⟩,
        fun h ↦ h.elim (fun ⟨hai, hjb⟩ ↦
          .inr ⟨hai, hlt.le.trans hjb, j, hai.trans hlt.le, hjb, dsnList_diag_pos_aux _ j⟩) .inl⟩

private lemma dsnList_pathMatrix_eq_one_iff_of_gt {n : ℕ} (L : List (Fin n × Fin n))
    (hfst : L.Pairwise (fun u v ↦ v.1 < u.1)) (hsnd : L.Pairwise (fun u v ↦ v.2 < u.2))
    {i j : Fin n} (hji : j < i) :
    (dsnListToPlanar L).pathMatrix i j = 1 ↔
      ∀ k : ℕ, j.val ≤ k → k < i.val → ∃ iv ∈ L, iv.1.val ≤ k ∧ k + 1 ≤ iv.2.val := by
  have h1 : (dsnListToPlanar L).pathMatrix i j = 1 ↔ 0 < (dsnListToPlanar L).pathMatrix i j := by
    have := dsnList_pathMatrix_le_one L hfst hsnd i j; omega
  rw [h1]; clear h1 hfst
  induction L generalizing i j with
  | nil => exact iff_of_false (by simp [hji.ne']) fun h ↦ by simpa using h j.val le_rfl hji
  | cons iv rest ih =>
    obtain ⟨hs1, hsr⟩ := List.pairwise_cons.mp hsnd
    rw [dsnList_pos_cons_iff iv rest i j]; simp only [ih hsr hji]; refine ⟨?_, fun hall ↦ ?_⟩
    · rintro (h | ⟨hai, hib, m, _, _, hmpos⟩) k hjk hki
      · exact let ⟨u, hu, h1, h2⟩ := h k hjk hki; ⟨u, .tail _ hu, h1, h2⟩
      · refine (le_or_gt iv.1.val k).elim (⟨iv, .head _, ·, hki.trans_le hib⟩) fun hka ↦ ?_
        have ⟨u, hu, h1, h2⟩ := (ih hsr (Fin.lt_def.mpr ((hjk.trans_lt hka).trans_le
          (by omega : iv.1 ≤ m)))).mp hmpos k hjk (by omega)
        exact ⟨u, .tail _ hu, h1, h2⟩
    · obtain ⟨u, hu, _, h2⟩ := hall (i.val - 1) (Nat.le_pred_of_lt hji) (by omega)
      have hi_le : i ≤ iv.2 := Fin.le_def.mpr <| (List.mem_cons.mp hu).elim
        (fun e ↦ by subst e; omega) fun hm ↦ by have := (hs1 _ hm).le; omega
      have htail {ub : Fin n} (hub : ub ≤ i) (hlt : ∀ k, j.val ≤ k → k < ub.val → k < iv.1.val)
          k hjk hku : ∃ u ∈ rest, u.1.val ≤ k ∧ k + 1 ≤ u.2.val :=
        let ⟨u, hu, hu1, hu2⟩ := hall k hjk (hku.trans_le hub)
        (List.mem_cons.mp hu).elim (fun e ↦ absurd (e ▸ hu1) (hlt k hjk hku).not_ge)
          (⟨u, ·, hu1, hu2⟩)
      by_cases hai : iv.1 ≤ i
      · exact .inr <| if haj : iv.1 ≤ j then
          ⟨hai, hi_le, j, haj, hji.le.trans hi_le, dsnList_diag_pos_aux _ j⟩
        else ⟨hai, hi_le, iv.1, le_rfl, hai.trans hi_le,
          (ih hsr (not_le.mp haj)).mpr (htail hai fun _ _ hk ↦ hk)⟩
      exact .inl (htail le_rfl fun _ _ hk ↦ hk.trans (Fin.lt_def.mp (not_le.mp hai)))

/-- Principal submatrix permanent of `M` on `S : Finset (Fin n)`. -/
private noncomputable def permSub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (S : Finset (Fin n)) : ℕ :=
  (M.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent

private def validPerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (S : Finset (Fin n)) : Type :=
  { w : Equiv.Perm (Fin n) // (∀ x, x ∉ S → w x = x) ∧ (∀ x ∈ S, M x (w x) = 1) }

private def permFixing {n : ℕ} (T : Finset (Fin n)) : Type :=
  { τ : Equiv.Perm (Fin n) // ∀ x, x ∉ T → τ x = x }

private lemma validPerm_stabilizes {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} {S : Finset (Fin n)}
    (w : validPerm M S) {x : Fin n} (hx : x ∈ S) : w.1 x ∈ S := by
  by_contra hnot; exact hnot ((w.1.injective (w.2.1 (w.1 x) hnot)).symm ▸ hx)

private lemma validPerm_inv_stabilizes {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} {S : Finset (Fin n)}
    (w : validPerm M S) {x : Fin n} (hx : x ∈ S) : w.1⁻¹ x ∈ S := by
  by_contra hnot
  have h1 := w.2.1 (w.1⁻¹ x) hnot
  have h2 : w.1 (w.1⁻¹ x) = x := w.1.apply_symm_apply x
  rw [h2] at h1
  exact hnot (h1 ▸ hx)

private lemma permFixing_stabilizes {n : ℕ} {T : Finset (Fin n)} (τ : permFixing T)
    {x : Fin n} (hx : x ∈ T) : τ.1 x ∈ T := by
  by_contra hnot; exact hnot ((τ.1.injective (τ.2 (τ.1 x) hnot)).symm ▸ hx)

private lemma permFixing_inv_not_mem {n : ℕ} {T : Finset (Fin n)} (τ : permFixing T)
    {x : Fin n} (hx : x ∉ T) : τ.1⁻¹ x = x := by
  symm; exact Equiv.Perm.eq_inv_iff_eq.mpr (τ.2 x hx)

private lemma card_permFixing {n : ℕ} (T : Finset (Fin n)) :
    Nat.card (permFixing T) = T.card ! := by
  classical
  let eT : {x : Fin n // x ∈ T} ⊕ {x : Fin n // x ∉ T} ≃ Fin n := Equiv.sumCompl (· ∈ T)
  let equiv : Equiv.Perm {x : Fin n // x ∈ T} ≃ permFixing T :=
    { toFun := fun σ ↦ ⟨eT.permCongr (σ.sumCongr 1), fun x hx ↦ by
        have hx' : eT (Sum.inr ⟨x, hx⟩) = x := rfl
        rw [← hx', Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl⟩
      invFun := fun τ ↦
        { toFun := fun x ↦ ⟨τ.1 x.1, permFixing_stabilizes τ x.2⟩
          invFun := fun x ↦ ⟨τ.1⁻¹ x.1, by
            by_contra hnot
            have h1 : x.1 = τ.1⁻¹ x.1 := (τ.1.apply_symm_apply x.1).symm.trans (τ.2 _ hnot)
            exact hnot (h1 ▸ x.2)⟩
          left_inv := fun x ↦ Subtype.ext (τ.1.left_inv x.1)
          right_inv := fun x ↦ Subtype.ext (τ.1.right_inv x.1) }
      left_inv := fun σ ↦ Equiv.ext fun x ↦ Subtype.ext <| by
        change eT.permCongr (σ.sumCongr 1) (eT (Sum.inl x)) = (σ x).1
        simp [Equiv.permCongr_apply, eT]
      right_inv := fun τ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hx : x ∈ T
        · have hx' : eT (Sum.inl ⟨x, hx⟩) = x := rfl
          rw [← hx', Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
        · have hx' : eT (Sum.inr ⟨x, hx⟩) = x := rfl
          rw [← hx', Equiv.permCongr_apply, Equiv.symm_apply_apply]; exact (τ.2 x hx).symm }
  rw [Nat.card_congr equiv.symm, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]

private lemma permSub_eq_natCard_validPerm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (h01 : ∀ i j : Fin n, M i j = 0 ∨ M i j = 1) (S : Finset (Fin n)) :
    permSub M S = Nat.card (validPerm M S) := by
  classical
  let iso : Fin S.card ≃ {x : Fin n // x ∈ S} := (S.orderIsoOfFin rfl).toEquiv
  let eS : {x : Fin n // x ∈ S} ⊕ {x : Fin n // x ∉ S} ≃ Fin n := Equiv.sumCompl (· ∈ S)
  let e : Fin S.card ⊕ {x : Fin n // x ∉ S} ≃ Fin n := (iso.sumCongr (Equiv.refl _)).trans eS
  have he_inl (r : Fin S.card) : e (Sum.inl r) = S.orderEmbOfFin rfl r :=
    Finset.coe_orderIsoOfFin_apply S rfl r
  have hprod_eq (σ : Equiv.Perm (Fin S.card)) :
      (∏ r : Fin S.card, M (S.orderEmbOfFin rfl r) (S.orderEmbOfFin rfl (σ r))) =
        if (∀ r : Fin S.card, M (S.orderEmbOfFin rfl r) (S.orderEmbOfFin rfl (σ r)) = 1)
        then 1 else 0 := by
    split_ifs with hall
    · exact prod_eq_one fun r _ ↦ hall r
    · push Not at hall; obtain ⟨r, hr⟩ := hall
      exact prod_eq_zero (mem_univ r) ((h01 _ _).resolve_right hr)
  let phi : { σ : Equiv.Perm (Fin S.card) //
      ∀ r : Fin S.card, M (S.orderEmbOfFin rfl r) (S.orderEmbOfFin rfl (σ r)) = 1 } ≃
      validPerm M S :=
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨e.permCongr (σ.sumCongr 1), fun x hx ↦ by
        have hx' : e (Sum.inr ⟨x, hx⟩) = x := rfl
        rw [← hx', Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl,
      fun x hx ↦ by
        let r := iso.symm ⟨x, hx⟩
        have hxr : e (Sum.inl r) = x := by
          rw [he_inl, ← Finset.coe_orderIsoOfFin_apply]
          change (iso r).1 = x
          rw [iso.apply_symm_apply]
        have hperm : e.permCongr (σ.sumCongr 1) (e (Sum.inl r)) = e (Sum.inl (σ r)) := by
          simp [Equiv.permCongr_apply]
        rw [← hxr, hperm, he_inl, he_inl]; exact hσ r⟩
      invFun := fun w ↦ ⟨iso.symm.permCongr
        { toFun := fun x ↦ ⟨w.1 x.1, validPerm_stabilizes w x.2⟩
          invFun := fun x ↦ ⟨w.1⁻¹ x.1, validPerm_inv_stabilizes w x.2⟩
          left_inv := fun x ↦ Subtype.ext (w.1.left_inv x.1)
          right_inv := fun x ↦ Subtype.ext (w.1.right_inv x.1) }, fun r ↦ by
        have hr1 : S.orderEmbOfFin rfl r = (iso r).1 :=
          (Finset.coe_orderIsoOfFin_apply S rfl r).symm
        have hr2 : S.orderEmbOfFin rfl
            (iso.symm.permCongr ⟨fun x ↦ ⟨w.1 x.1, validPerm_stabilizes w x.2⟩,
              fun x ↦ ⟨w.1⁻¹ x.1, validPerm_inv_stabilizes w x.2⟩,
              fun x ↦ Subtype.ext (w.1.left_inv x.1),
              fun x ↦ Subtype.ext (w.1.right_inv x.1)⟩ r) = w.1 (iso r).1 := by
          rw [← Finset.coe_orderIsoOfFin_apply]; simp [Equiv.permCongr_apply, iso]
        rw [hr1, hr2]; exact w.2.2 (iso r).1 (iso r).2⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Equiv.ext fun r ↦ by
        simp [Equiv.permCongr_apply, e, eS]
      right_inv := fun w ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hx : x ∈ S
        · have hr : e (Sum.inl (iso.symm ⟨x, hx⟩)) = x := by
            simp [e, eS, iso]
          rw [← hr, Equiv.permCongr_apply, Equiv.symm_apply_apply]; simp [e, eS, iso]
        · have hx' : e (Sum.inr ⟨x, hx⟩) = x := rfl
          rw [← hx', Equiv.permCongr_apply, Equiv.symm_apply_apply]; exact (w.2.1 x hx).symm }
  rw [permSub, ← Matrix.permanent_transpose]
  simp only [Matrix.permanent, Matrix.transpose_apply, Matrix.submatrix_apply, hprod_eq]
  rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr phi]

private lemma dsnList_step_eq {n : ℕ} (iv₀ : Fin n × Fin n) (rest : List (Fin n × Fin n))
    (hfst : (iv₀ :: rest).Pairwise (fun u v ↦ v.1 < u.1))
    (hsnd : (iv₀ :: rest).Pairwise (fun u v ↦ v.2 < u.2)) (S : Finset (Fin n)) :
    permSub (dsnListToPlanar (iv₀ :: rest)).pathMatrix S *
        (match rest with
          | [] => 1
          | iv₁ :: _ => (intervalCardOn S (iv₀.1, iv₁.2))!) =
      (intervalCardOn S iv₀)! * permSub (dsnListToPlanar rest).pathMatrix S := by
  classical
  let M := (dsnListToPlanar (iv₀ :: rest)).pathMatrix
  let M' := (dsnListToPlanar rest).pathMatrix
  obtain ⟨hf0, hfr⟩ := List.pairwise_cons.mp hfst
  obtain ⟨hs0, hsr⟩ := List.pairwise_cons.mp hsnd
  have hM01 := dsnList_pathMatrix_eq_zero_or_one (iv₀ :: rest) hfst hsnd
  have hM'01 := dsnList_pathMatrix_eq_zero_or_one rest hfr hsr
  have hM_le {i j : Fin n} (hij : i ≤ j) :=
    dsnList_pathMatrix_eq_one_iff_of_le (iv₀ :: rest) hfst hsnd hij
  have hM_gt {i j : Fin n} (hji : j < i) :=
    dsnList_pathMatrix_eq_one_iff_of_gt (iv₀ :: rest) hfst hsnd hji
  have hM'_le {i j : Fin n} (hij : i ≤ j) :=
    dsnList_pathMatrix_eq_one_iff_of_le rest hfr hsr hij
  have hM'_gt {i j : Fin n} (hji : j < i) :=
    dsnList_pathMatrix_eq_one_iff_of_gt rest hfr hsr hji
  rw [permSub_eq_natCard_validPerm hM01, permSub_eq_natCard_validPerm hM'01]
  have hM_gt_d0 : ∀ x y : Fin n, iv₀.2 < x ∨ iv₀.2 < y → M x y = 1 → x = y := by
    intro x y hxy h1
    have hpos : 0 < M x y := by omega
    rw [dsnList_pos_iff_eq_of_gt_bound (iv₀ :: rest) iv₀.2 x y
      (fun u hu ↦ (List.mem_cons.mp hu).elim (· ▸ le_rfl) fun hm ↦ (hs0 u hm).le) hxy] at hpos
    exact hpos
  let T₀ : Finset (Fin n) := S.filter fun x ↦ iv₀.1 ≤ x ∧ x ≤ iv₀.2
  cases rest with
  | nil =>
    rw [mul_one]
    have hM'_one : M' = 1 := by simp [M', dsnListToPlanar_nil, PlanarNetwork.pathMatrix_trivial]
    have hv_rest : Unique (validPerm M' S) :=
      ⟨⟨⟨1, fun _ _ ↦ rfl, fun x _ ↦ by simp [hM'_one]⟩⟩,
        fun u ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hx : x ∈ S
        · have h1 : (1 : Matrix (Fin n) (Fin n) ℕ) x (u.1 x) = 1 := hM'_one ▸ u.2.2 x hx
          simp only [Matrix.one_apply] at h1
          split_ifs at h1 with he
          exact he.symm
        · exact u.2.1 x hx⟩
    have hcard_rest : Nat.card (validPerm M' S) = 1 := Nat.card_unique
    rw [hcard_rest, mul_one, intervalCardOn_def]
    change Nat.card (validPerm (dsnListToPlanar [iv₀]).pathMatrix S) = (T₀.card)!
    rw [← card_permFixing T₀]
    refine Nat.card_congr ⟨fun w ↦ ⟨w.1, fun x hx ↦ ?_⟩,
      fun τ ↦ ⟨τ.1, fun x hx ↦ τ.2 x fun hxt ↦ hx (mem_filter.mp hxt).1, fun x hx ↦ ?_⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    · by_cases hxS : x ∈ S
      · have h1 := w.2.2 x hxS
        simp only [dsnListToPlanar_singleton, PlanarNetwork.pathMatrix_simpleStar] at h1
        by_cases hcond :
            x = w.1 x ∨ (iv₀.1 ≤ x ∧ x ≤ iv₀.2 ∧ iv₀.1 ≤ w.1 x ∧ w.1 x ≤ iv₀.2)
        · rcases hcond with hxw | ⟨h1a, h1b, _, _⟩
          · exact hxw.symm
          · exact absurd (mem_filter.mpr ⟨hxS, h1a, h1b⟩) hx
        · simp [hcond] at h1
      · exact w.2.1 x hxS
    · simp only [dsnListToPlanar_singleton, PlanarNetwork.pathMatrix_simpleStar]
      by_cases hxT : x ∈ T₀
      · have hτT := permFixing_stabilizes τ hxT
        have hxB := (mem_filter.mp hxT).2; have hτB := (mem_filter.mp hτT).2
        simp [hxB.1, hxB.2, hτB.1, hτB.2]
      · rw [τ.2 x hxT]; simp
  | cons iv₁ tail =>
    let K₀ : Finset (Fin n) := S.filter fun x ↦ iv₀.1 ≤ x ∧ x ≤ iv₁.2
    let H : Finset (Fin n) := T₀ \ K₀
    have hc₁₀ : iv₁.1 < iv₀.1 := hf0 iv₁ List.mem_cons_self
    have hd₁₀ : iv₁.2 < iv₀.2 := hs0 iv₁ List.mem_cons_self
    have hK₀_sub : K₀ ⊆ T₀ := fun _ hx ↦
      mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1,
        (mem_filter.mp hx).2.2.trans hd₁₀.le⟩
    have hH_mem (y : Fin n) : y ∈ H ↔ y ∈ S ∧ iv₀.1 ≤ y ∧ iv₁.2 < y ∧ y ≤ iv₀.2 := by
      simp only [H, mem_sdiff, mem_filter, T₀, K₀, not_and, not_le]
      exact ⟨fun ⟨⟨hys, h1, h2⟩, hk⟩ ↦ ⟨hys, h1, hk hys h1, h2⟩,
        fun ⟨hys, h1, hgt, h2⟩ ↦ ⟨⟨hys, h1, h2⟩, fun _ _ ↦ hgt⟩⟩
    have hrest_d₁ : ∀ u ∈ iv₁ :: tail, u.2 ≤ iv₁.2 := fun u hu ↦
      (List.mem_cons.mp hu).elim (· ▸ le_rfl) fun hm ↦ ((List.pairwise_cons.mp hsr).1 u hm).le
    have hM'_gt_d₁ : ∀ x y : Fin n, iv₁.2 < x ∨ iv₁.2 < y → M' x y = 1 → x = y := by
      intro x y hxy h1
      have hpos : 0 < M' x y := by omega
      rw [dsnList_pos_iff_eq_of_gt_bound (iv₁ :: tail) iv₁.2 x y hrest_d₁ hxy] at hpos
      exact hpos
    have hM_mid_gap {x y : Fin n} (hx1 : iv₁.2 < x) (hx2 : x < iv₀.1) (h1 : M x y = 1) :
        x = y := by
      rcases le_or_gt x y with hxy | hyx
      · rcases (hM_le hxy).mp h1 with rfl | ⟨u, hu, hu1, hu2⟩
        · rfl
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact absurd hu1 hx2.not_ge
          · exact absurd (hx1.trans_le (hxy.trans hu2)) (not_lt_of_ge (hrest_d₁ u hu'))
      · have hstep := (hM_gt hyx).mp h1 (x.val - 1) (Nat.le_pred_of_lt hyx) (by omega)
        obtain ⟨u, hu, hu1, hu2⟩ := hstep
        rcases List.mem_cons.mp hu with he | hu'
        · have : u.1 = iv₀.1 := congrArg Prod.fst he; have : x.val < iv₀.1.val := hx2; omega
        · have : u.2.val ≤ iv₁.2.val := hrest_d₁ u hu'
          have : iv₁.2.val < x.val := hx1; omega
    have hM_T₀ {x y : Fin n} (hx1 : iv₀.1 ≤ x) (hx2 : x ≤ iv₀.2)
        (hy1 : iv₀.1 ≤ y) (hy2 : y ≤ iv₀.2) : M x y = 1 := by
      rcases le_or_gt x y with hxy | hyx
      · exact (hM_le hxy).mpr (.inr ⟨iv₀, List.mem_cons_self, hx1, hy2⟩)
      · exact (hM_gt hyx).mpr fun k hjk hki ↦ ⟨iv₀, List.mem_cons_self,
          (Fin.le_def.mp hy1).trans hjk, hki.trans_le hx2⟩
    have hM'_K₀ {x y : Fin n} (hx1 : iv₀.1 ≤ x) (hx2 : x ≤ iv₁.2)
        (hy1 : iv₀.1 ≤ y) (hy2 : y ≤ iv₁.2) : M' x y = 1 := by
      rcases le_or_gt x y with hxy | hyx
      · exact (hM'_le hxy).mpr (.inr ⟨iv₁, List.mem_cons_self, hc₁₀.le.trans hx1, hy2⟩)
      · exact (hM'_gt hyx).mpr fun k hjk hki ↦ ⟨iv₁, List.mem_cons_self,
          (Fin.le_def.mp (hc₁₀.le.trans hy1)).trans hjk, hki.trans_le hx2⟩
    have hM_lo_le {x y : Fin n} (hx : x < iv₀.1) (hy : y ≤ iv₁.2) : M x y = M' x y := by
      rcases hM01 x y with h0 | h1 <;> rcases hM'01 x y with h0' | h1'
      · exact h0.trans h0'.symm
      · exfalso
        rcases le_or_gt x y with hxy | hyx
        · rcases (hM'_le hxy).mp h1' with rfl | ⟨u, hu, hu1, hu2⟩
          · rw [(hM_le le_rfl).mpr (Or.inl rfl)] at h0; omega
          · rw [(hM_le hxy).mpr (.inr ⟨u, .tail _ hu, hu1, hu2⟩)] at h0; omega
        · have hstep := (hM'_gt hyx).mp h1'
          rw [(hM_gt hyx).mpr fun k hjk hki ↦
            let ⟨u, hu, hu1, hu2⟩ := hstep k hjk hki; ⟨u, .tail _ hu, hu1, hu2⟩] at h0
          omega
      · exfalso
        rcases le_or_gt x y with hxy | hyx
        · rcases (hM_le hxy).mp h1 with rfl | ⟨u, hu, hu1, hu2⟩
          · rw [(hM'_le le_rfl).mpr (Or.inl rfl)] at h0'; omega
          · rcases List.mem_cons.mp hu with rfl | hu'
            · exact absurd hu1 hx.not_ge
            · rw [(hM'_le hxy).mpr (.inr ⟨u, hu', hu1, hu2⟩)] at h0'; omega
        · have hstep := (hM_gt hyx).mp h1
          rw [(hM'_gt hyx).mpr fun k hjk hki ↦ by
            obtain ⟨u, hu, hu1, hu2⟩ := hstep k hjk hki
            rcases List.mem_cons.mp hu with he | hu'
            · have : u.1 = iv₀.1 := congrArg Prod.fst he
              have : k < x.val := hki; have : x.val < iv₀.1.val := hx; omega
            · exact ⟨u, hu', hu1, hu2⟩] at h0'
          omega
      · exact h1.trans h1'.symm
    have hM_lo_H {x y : Fin n} (hx : x < iv₀.1) (hy1 : iv₀.1 ≤ y) (hy2 : iv₁.2 < y) :
        M x y = 0 := by
      refine (hM01 x y).resolve_right fun h1 ↦ ?_
      have hxy : x < y := hx.trans_le hy1
      rcases (hM_le hxy.le).mp h1 with he | ⟨u, hu, hu1, hu2⟩
      · exact hxy.ne he
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact absurd hu1 hx.not_ge
        · exact not_lt_of_ge (hrest_d₁ u hu') (hy2.trans_le hu2)
    have hM_T₀_lo {x z y : Fin n} (hx1 : iv₀.1 ≤ x) (hx2 : x ≤ iv₀.2)
        (hz1 : iv₀.1 ≤ z) (hz2 : z ≤ iv₁.2) (hy : y < iv₀.1) : M x y = M' z y := by
      have hyx : y < x := hy.trans_le hx1; have hyz : y < z := hy.trans_le hz1
      rcases hM01 x y with h0 | h1 <;> rcases hM'01 z y with h0' | h1'
      · exact h0.trans h0'.symm
      · exfalso
        have hstep := (hM'_gt hyz).mp h1'
        rw [(hM_gt hyx).mpr fun k hjk hki ↦ by
          by_cases hk : k < iv₀.1.val
          · obtain ⟨u, hu, hu1, hu2⟩ := hstep k hjk (hk.trans_le hz1)
            exact ⟨u, .tail _ hu, hu1, hu2⟩
          · exact ⟨iv₀, List.mem_cons_self, not_lt.mp hk, hki.trans_le hx2⟩] at h0
        omega
      · exfalso
        have hstep := (hM_gt hyx).mp h1
        rw [(hM'_gt hyz).mpr fun k hjk hki ↦ by
          by_cases hk : k < iv₀.1.val
          · obtain ⟨u, hu, hu1, hu2⟩ := hstep k hjk (hk.trans_le hx1)
            rcases List.mem_cons.mp hu with rfl | hu'
            · omega
            · exact ⟨u, hu', hu1, hu2⟩
          · exact ⟨iv₁, List.mem_cons_self,
              (Fin.le_def.mp hc₁₀.le).trans (not_lt.mp hk), hki.trans_le hz2⟩] at h0'
        omega
      · exact h1.trans h1'.symm
    have hM'_K₀_row {x z y : Fin n} (hx1 : iv₀.1 ≤ x) (hx2 : x ≤ iv₁.2)
        (hz1 : iv₀.1 ≤ z) (hz2 : z ≤ iv₁.2) : M' x y = M' z y := by
      rcases lt_or_ge y iv₀.1 with hy | hy1
      · exact (hM_T₀_lo hx1 (hx2.trans hd₁₀.le) hx1 hx2 hy).symm.trans
          (hM_T₀_lo hx1 (hx2.trans hd₁₀.le) hz1 hz2 hy)
      · rcases le_or_gt y iv₁.2 with hy2 | hygt
        · exact (hM'_K₀ hx1 hx2 hy1 hy2).trans (hM'_K₀ hz1 hz2 hy1 hy2).symm
        · exact ((hM'01 x y).resolve_right fun h1 ↦
            (hx2.trans_lt hygt).ne (hM'_gt_d₁ x y (.inr hygt) h1)).trans
            ((hM'01 z y).resolve_right fun h1 ↦
              (hz2.trans_lt hygt).ne (hM'_gt_d₁ z y (.inr hygt) h1)).symm
    let Φ (p : validPerm M' S × permFixing T₀) : validPerm M S :=
      ⟨p.1.1 * p.2.1, fun x hx ↦ by
        rw [Equiv.Perm.mul_apply, p.2.2 x (fun hxt ↦ hx (mem_filter.mp hxt).1), p.1.2.1 x hx],
      fun x hx ↦ by
        rw [Equiv.Perm.mul_apply]
        by_cases hxT : x ∈ T₀
        · have hzT := permFixing_stabilizes p.2 hxT
          have hzS : p.2.1 x ∈ S := (mem_filter.mp hzT).1
          have hzB := (mem_filter.mp hzT).2
          have hxB := (mem_filter.mp hxT).2
          have hm' := p.1.2.2 (p.2.1 x) hzS
          by_cases hzH : iv₁.2 < p.2.1 x
          · rw [← hM'_gt_d₁ (p.2.1 x) _ (.inl hzH) hm']
            exact hM_T₀ hxB.1 hxB.2 hzB.1 hzB.2
          · have hz2 : p.2.1 x ≤ iv₁.2 := not_lt.mp hzH
            rcases lt_or_ge (p.1.1 (p.2.1 x)) iv₀.1 with hy0 | hy1
            · rw [hM_T₀_lo hxB.1 hxB.2 hzB.1 hz2 hy0]; exact hm'
            · have hy2 : p.1.1 (p.2.1 x) ≤ iv₁.2 := by
                by_contra hgt; have := hM'_gt_d₁ (p.2.1 x) _ (.inr (not_le.mp hgt)) hm'
                exact hgt (this ▸ hz2)
              exact hM_T₀ hxB.1 hxB.2 hy1 (hy2.trans hd₁₀.le)
        · rw [p.2.2 x hxT]
          have hm' := p.1.2.2 x hx
          rcases lt_or_ge iv₀.2 x with hxd0 | hxd0
          · have hxd1 : iv₁.2 < x := hd₁₀.trans hxd0
            rw [← hM'_gt_d₁ x _ (.inl hxd1) hm']; exact (hM_le le_rfl).mpr (Or.inl rfl)
          · have hx0 : x < iv₀.1 := by
              by_contra hge
              exact hxT (mem_filter.mpr ⟨hx, not_lt.mp hge, hxd0⟩)
            rcases lt_or_ge iv₁.2 x with hxd1 | hxd1
            · rw [← hM'_gt_d₁ x _ (.inl hxd1) hm']; exact (hM_le le_rfl).mpr (Or.inl rfl)
            · have hy2 : p.1.1 x ≤ iv₁.2 := by
                by_contra hgt; have := hM'_gt_d₁ x _ (.inr (not_le.mp hgt)) hm'
                exact hgt (this ▸ hxd1)
              rw [hM_lo_le hx0 hy2]; exact hm'⟩
    have hfiber : ∀ w : validPerm M S,
        Nonempty (permFixing K₀ ≃ { p : validPerm M' S × permFixing T₀ // Φ p = w }) := by
      intro w
      have hw_inv_H : ∀ y ∈ H, w.1⁻¹ y ∈ T₀ := fun y hy ↦ by
        obtain ⟨hyS, hy1, hygt, hy2⟩ := (hH_mem y).mp hy
        have haS := validPerm_inv_stabilizes w hyS
        have hMa : M (w.1⁻¹ y) y = 1 := by
          have hwy : w.1 (w.1⁻¹ y) = y := w.1.apply_symm_apply y
          simpa [hwy] using w.2.2 (w.1⁻¹ y) haS
        have ha_le : w.1⁻¹ y ≤ iv₀.2 := by
          by_contra hgt
          exact (hy2.trans_lt (not_le.mp hgt)).ne' (hM_gt_d0 _ y (.inl (not_le.mp hgt)) hMa)
        have ha_ge : iv₀.1 ≤ w.1⁻¹ y := by
          by_contra hlt
          exact absurd ((hM_lo_H (not_le.mp hlt) hy1 hygt).symm.trans hMa) zero_ne_one
        exact mem_filter.mpr ⟨haS, ha_ge, ha_le⟩
      let A : Finset (Fin n) := H.image fun y ↦ w.1⁻¹ y
      have hA_sub : A ⊆ T₀ := fun a ha ↦ by
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ha; exact hw_inv_H y hy
      have hA_card : A.card = H.card := card_image_of_injective H w.1⁻¹.injective
      have hcompl_card : (T₀ \ H).card = (T₀ \ A).card := by
        rw [card_sdiff_of_subset sdiff_subset, card_sdiff_of_subset hA_sub, hA_card]
      let eCompl := Finset.equivOfCardEq hcompl_card
      let eSplit : ↥H ⊕ ↥(T₀ \ H) ≃ ↥T₀ :=
        { toFun := fun | .inl y => ⟨y.1, sdiff_subset y.2⟩ | .inr y => ⟨y.1, sdiff_subset y.2⟩
          invFun := fun y ↦ if hy : y.1 ∈ H then .inl ⟨y.1, hy⟩
            else .inr ⟨y.1, mem_sdiff.mpr ⟨y.2, hy⟩⟩
          left_inv := by rintro (y | y) <;> [simp [y.2]; simp [(mem_sdiff.mp y.2).2]]
          right_inv := fun y ↦ by dsimp; split_ifs <;> rfl }
      let eTgt : ↥A ⊕ ↥(T₀ \ A) ≃ ↥T₀ :=
        { toFun := fun | .inl y => ⟨y.1, hA_sub y.2⟩ | .inr y => ⟨y.1, sdiff_subset y.2⟩
          invFun := fun y ↦ if hy : y.1 ∈ A then .inl ⟨y.1, hy⟩
            else .inr ⟨y.1, mem_sdiff.mpr ⟨y.2, hy⟩⟩
          left_inv := by rintro (y | y) <;> [simp [y.2]; simp [(mem_sdiff.mp y.2).2]]
          right_inv := fun y ↦ by dsimp; split_ifs <;> rfl }
      let eHA : ↥H ≃ ↥A :=
        { toFun := fun y ↦ ⟨w.1⁻¹ y.1, mem_image_of_mem _ y.2⟩
          invFun := fun a ↦ ⟨w.1 a.1, by
            obtain ⟨y, hy, hya⟩ := mem_image.mp a.2
            have hwy : w.1 a.1 = y := by rw [← hya]; exact w.1.apply_symm_apply y
            exact hwy ▸ hy⟩
          left_inv := fun y ↦ Subtype.ext (w.1.apply_symm_apply y.1)
          right_inv := fun a ↦ Subtype.ext (w.1.symm_apply_apply a.1) }
      let σT : Equiv.Perm ↥T₀ := (eSplit.symm.trans (eHA.sumCongr eCompl)).trans eTgt
      let eT : {x : Fin n // x ∈ T₀} ⊕ {x : Fin n // x ∉ T₀} ≃ Fin n := Equiv.sumCompl (· ∈ T₀)
      let σ₀ : permFixing T₀ := ⟨eT.permCongr (σT.sumCongr 1), fun x hx ↦ by
        have hx' : eT (Sum.inr ⟨x, hx⟩) = x := rfl
        rw [← hx', Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl⟩
      let τ₀ : permFixing T₀ := ⟨σ₀.1⁻¹, fun x hx ↦ permFixing_inv_not_mem σ₀ hx⟩
      have hτ₀_inv (y : Fin n) (hy : y ∈ H) : τ₀.1⁻¹ y = w.1⁻¹ y := by
        change σ₀.1 y = w.1⁻¹ y
        have hyT : eT (Sum.inl ⟨y, sdiff_subset hy⟩) = y := rfl
        have h1 : eT.symm y = Sum.inl ⟨y, sdiff_subset hy⟩ := eT.symm_apply_eq.mpr hyT.symm
        simp only [σ₀, Equiv.permCongr_apply, h1, Equiv.sumCongr_apply, Sum.map_inl]
        have hyT' : eT (Sum.inl (σT ⟨y, sdiff_subset hy⟩)) = (σT ⟨y, sdiff_subset hy⟩).1 := rfl
        rw [hyT']; simp [σT, eSplit, hy, eTgt, eHA]
      have hu₀_inv_H :
          ∀ x ∈ T₀, τ₀.1⁻¹ x ∈ (fun y ↦ w.1⁻¹ y) '' (H : Set (Fin n)) ↔ x ∈ H :=
        fun x _ ↦ by
          refine ⟨fun ⟨y, hy, hyeq⟩ ↦ ?_, fun hxH ↦ ⟨x, hxH, (hτ₀_inv x hxH).symm⟩⟩
          have hyeq' : τ₀.1⁻¹ y = τ₀.1⁻¹ x := (hτ₀_inv y hy).trans hyeq
          exact (τ₀.1⁻¹.injective hyeq') ▸ hy
      let u₀ : validPerm M' S := ⟨w.1 * τ₀.1⁻¹, fun x hx ↦ by
        rw [Equiv.Perm.mul_apply, permFixing_inv_not_mem τ₀ (fun hxt ↦ hx (mem_filter.mp hxt).1),
          w.2.1 x hx],
      fun x hx ↦ by
        rw [Equiv.Perm.mul_apply]
        by_cases hxH : x ∈ H
        · have hwx : w.1 (w.1⁻¹ x) = x := w.1.apply_symm_apply x
          rw [hτ₀_inv x hxH, hwx]
          exact (hM'_le le_rfl).mpr (Or.inl rfl)
        · by_cases hxT : x ∈ T₀
          · have hxK : x ∈ K₀ := by
              by_contra hnk; exact hxH (mem_sdiff.mpr ⟨hxT, hnk⟩)
            have hzT : τ₀.1⁻¹ x ∈ T₀ := by
              by_contra hn
              exact hn (((τ₀.1.apply_symm_apply x).symm.trans (τ₀.2 _ hn)) ▸ hxT)
            have hzS : τ₀.1⁻¹ x ∈ S := (mem_filter.mp hzT).1
            have hzB := (mem_filter.mp hzT).2
            have hyS : w.1 (τ₀.1⁻¹ x) ∈ S := validPerm_stabilizes w hzS
            have hy_not_H : w.1 (τ₀.1⁻¹ x) ∉ H := fun hyH ↦ by
              have hin : τ₀.1⁻¹ x ∈ (fun y ↦ w.1⁻¹ y) '' (H : Set (Fin n)) :=
                ⟨w.1 (τ₀.1⁻¹ x), hyH, w.1.symm_apply_apply (τ₀.1⁻¹ x)⟩
              exact hxH ((hu₀_inv_H x hxT).mp hin)
            have hy_le_d0 : w.1 (τ₀.1⁻¹ x) ≤ iv₀.2 := by
              by_contra hgt
              have heq := hM_gt_d0 _ _ (.inr (not_le.mp hgt)) (w.2.2 _ hzS)
              exact (hzB.2.trans_lt (not_le.mp hgt)).ne heq
            rcases lt_or_ge (w.1 (τ₀.1⁻¹ x)) iv₀.1 with hy0 | hy1
            · have hxB := (mem_filter.mp hxK).2
              rw [← hM_T₀_lo hzB.1 hzB.2 hxB.1 hxB.2 hy0]
              exact w.2.2 _ hzS
            · have hy_le_d1 : w.1 (τ₀.1⁻¹ x) ≤ iv₁.2 := by
                by_contra hgt; exact hy_not_H ((hH_mem _).mpr ⟨hyS, hy1, not_le.mp hgt, hy_le_d0⟩)
              have hxB := (mem_filter.mp hxK).2
              exact hM'_K₀ hxB.1 hxB.2 hy1 hy_le_d1
          · rw [permFixing_inv_not_mem τ₀ hxT]
            have hm := w.2.2 x hx
            rcases lt_or_ge iv₀.2 x with hxd0 | hxd0
            · rw [← hM_gt_d0 x _ (.inl hxd0) hm]; exact (hM'_le le_rfl).mpr (Or.inl rfl)
            · have hx0 : x < iv₀.1 := by
                by_contra hge; exact hxT (mem_filter.mpr ⟨hx, not_lt.mp hge, hxd0⟩)
              rcases lt_or_ge iv₁.2 x with hxd1 | hxd1
              · rw [← hM_mid_gap hxd1 hx0 hm]; exact (hM'_le le_rfl).mpr (Or.inl rfl)
              · have hyS := validPerm_stabilizes w hx
                have hy_le_d0 : w.1 x ≤ iv₀.2 := by
                  by_contra hgt; have heq := hM_gt_d0 x _ (.inr (not_le.mp hgt)) hm
                  exact (hxd0.trans_lt (not_le.mp hgt)).ne heq
                have hy_le_d1 : w.1 x ≤ iv₁.2 := by
                  by_contra hgt
                  rcases (hM_le (hxd1.trans_lt (not_le.mp hgt)).le).mp hm with
                      he | ⟨u, hu, hu1, hu2⟩
                  · exact (hxd1.trans_lt (not_le.mp hgt)).ne he
                  · rcases List.mem_cons.mp hu with rfl | hu'
                    · exact absurd hu1 hx0.not_ge
                    · exact not_lt_of_ge (hrest_d₁ u hu') ((not_le.mp hgt).trans_le hu2)
                rw [← hM_lo_le hx0 hy_le_d1]; exact hm⟩
      refine ⟨{
        toFun := fun γ ↦ ⟨(⟨u₀.1 * γ.1⁻¹, fun x hx ↦ by
          rw [Equiv.Perm.mul_apply, permFixing_inv_not_mem γ (fun hxk ↦ hx (mem_filter.mp hxk).1),
            u₀.2.1 x hx],
        fun x hx ↦ by
          rw [Equiv.Perm.mul_apply]
          by_cases hxK : x ∈ K₀
          · have hzK : γ.1⁻¹ x ∈ K₀ := by
              by_contra hnot
              exact hnot (((γ.1.apply_symm_apply x).symm.trans (γ.2 _ hnot)) ▸ hxK)
            have hxB := (mem_filter.mp hxK).2; have hzB := (mem_filter.mp hzK).2
            rw [hM'_K₀_row hxB.1 hxB.2 hzB.1 hzB.2]
            exact u₀.2.2 _ (mem_filter.mp hzK).1
          · rw [permFixing_inv_not_mem γ hxK]; exact u₀.2.2 x hx⟩,
        ⟨γ.1 * τ₀.1, fun x hx ↦ by
          rw [Equiv.Perm.mul_apply, τ₀.2 x hx, γ.2 x fun hxk ↦ hx (hK₀_sub hxk)]⟩),
        Subtype.ext (by change (u₀.1 * γ.1⁻¹) * (γ.1 * τ₀.1) = w.1; simp [u₀, mul_assoc])⟩
        invFun := fun ⟨(u, τ), heq⟩ ↦ ⟨τ.1 * τ₀.1⁻¹, fun x hxK ↦ by
          by_cases hxT : x ∈ T₀
          · have hxH : x ∈ H := mem_sdiff.mpr ⟨hxT, hxK⟩
            have hyS : x ∈ S := (mem_filter.mp hxT).1
            have hygt : iv₁.2 < x := ((hH_mem x).mp hxH).2.2.1
            have huy : u.1 x = x := (hM'_gt_d₁ x _ (.inl hygt) (u.2.2 x hyS)).symm
            have hw_eq : u.1 (τ.1 (w.1⁻¹ x)) = w.1 (w.1⁻¹ x) := by
              have h := congrArg (fun q : validPerm M S ↦ q.1 (w.1⁻¹ x)) heq
              simpa [Φ, Equiv.Perm.mul_apply] using h
            have hww : w.1 (w.1⁻¹ x) = x := w.1.apply_symm_apply x
            rw [hww] at hw_eq
            have hτ : τ.1 (w.1⁻¹ x) = x := u.1.injective (hw_eq.trans huy.symm)
            rw [Equiv.Perm.mul_apply, hτ₀_inv x hxH, hτ]
          · rw [Equiv.Perm.mul_apply, permFixing_inv_not_mem τ₀ hxT, τ.2 x hxT]⟩
        left_inv := fun γ ↦ Subtype.ext (by change (γ.1 * τ₀.1) * τ₀.1⁻¹ = γ.1; simp [mul_assoc])
        right_inv := fun ⟨(u, τ), heq⟩ ↦ Subtype.ext <| Prod.ext
          (Subtype.ext <| by
            have hw : u.1 * τ.1 = w.1 := congrArg Subtype.val heq
            change (w.1 * τ₀.1⁻¹) * (τ.1 * τ₀.1⁻¹)⁻¹ = u.1
            calc (w.1 * τ₀.1⁻¹) * (τ.1 * τ₀.1⁻¹)⁻¹
                = ((u.1 * τ.1) * τ₀.1⁻¹) * (τ₀.1⁻¹⁻¹ * τ.1⁻¹) := by rw [← hw, _root_.mul_inv_rev]
              _ = (u.1 * τ.1) * ((τ₀.1⁻¹ * τ₀.1⁻¹⁻¹) * τ.1⁻¹) := by simp only [mul_assoc]
              _ = u.1 * (τ.1 * τ.1⁻¹) := by rw [mul_inv_cancel, one_mul, mul_assoc]
              _ = u.1 := by rw [mul_inv_cancel, mul_one])
          (Subtype.ext <| by change (τ.1 * τ₀.1⁻¹) * τ₀.1 = τ.1; simp [mul_assoc]) }⟩
    have hEq := Equiv.sigmaFiberEquiv Φ
    have hSib : (Σ w : validPerm M S, { p // Φ p = w }) ≃ validPerm M S × permFixing K₀ :=
      Equiv.sigmaCongrRight (fun w ↦ (hfiber w).some.symm) |>.trans
        (Equiv.sigmaEquivProd (validPerm M S) (permFixing K₀))
    have hcard := Nat.card_congr (hEq.symm.trans hSib)
    rw [Nat.card_prod, Nat.card_prod, card_permFixing T₀, card_permFixing K₀] at hcard
    dsimp only
    rw [intervalCardOn_def, intervalCardOn_def, mul_comm ((T₀.card)!)]
    exact hcard.symm

/-- **Master submatrix permanent counting identity for descending star interval lists:**
for every `S : Finset (Fin n)` and descending interval list `L`,
`perm(M(L)_{S, S}) * ∏_{t} |S ∩ [c_t, d_{t+1}]|! = ∏_{t} |S ∩ [c_t, d_t]|!`. -/
theorem permanent_submatrix_dsnList_mul_prod {n : ℕ} (L : List (Fin n × Fin n))
    (hfst : L.Pairwise (fun u v ↦ v.1 < u.1)) (hsnd : L.Pairwise (fun u v ↦ v.2 < u.2))
    (S : Finset (Fin n)) :
    ((dsnListToPlanar L).pathMatrix.submatrix (S.orderEmbOfFin rfl)
        (S.orderEmbOfFin rfl)).permanent *
      (L.zipWith (fun iv₁ iv₂ ↦ (intervalCardOn S (iv₁.1, iv₂.2))!) L.tail).prod =
    (L.map fun iv ↦ (intervalCardOn S iv)!).prod := by
  change permSub (dsnListToPlanar L).pathMatrix S * _ = _
  induction L with
  | nil =>
    simp only [dsnListToPlanar_nil, PlanarNetwork.pathMatrix_trivial, List.tail_nil,
      List.zipWith_nil_left, List.prod_nil, mul_one, List.map_nil]
    rw [permSub]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℕ).submatrix (S.orderEmbOfFin rfl)
        (S.orderEmbOfFin rfl) = 1 := by
      ext i j; simp [Matrix.one_apply, (S.orderEmbOfFin rfl).injective.eq_iff]
    rw [h1, Matrix.permanent_one]
  | cons iv₀ rest ih =>
    obtain ⟨_, hfr⟩ := List.pairwise_cons.mp hfst
    obtain ⟨_, hsr⟩ := List.pairwise_cons.mp hsnd
    have hstep := dsnList_step_eq iv₀ rest hfst hsnd S
    have hih := ih hfr hsr
    cases rest with
    | nil =>
      have h1 : permSub (1 : Matrix (Fin n) (Fin n) ℕ) S = 1 := by
        rw [permSub]
        have hsub1 : (1 : Matrix (Fin n) (Fin n) ℕ).submatrix (S.orderEmbOfFin rfl)
            (S.orderEmbOfFin rfl) = 1 := by
          ext i j; simp [Matrix.one_apply, (S.orderEmbOfFin rfl).injective.eq_iff]
        rw [hsub1, Matrix.permanent_one]
      simpa [h1] using hstep
    | cons iv₁ tail =>
      simp only [List.tail_cons] at hih
      simp only [List.tail_cons, List.zipWith_cons_cons, List.prod_cons, List.map_cons]
      have hsub : permSub (dsnListToPlanar (iv₀ :: iv₁ :: tail)).pathMatrix S *
          ((intervalCardOn S (iv₀.1, iv₁.2))! *
            ((iv₁ :: tail).zipWith (fun a b ↦ (intervalCardOn S (a.1, b.2))!) tail).prod) =
          (permSub (dsnListToPlanar (iv₀ :: iv₁ :: tail)).pathMatrix S *
            (intervalCardOn S (iv₀.1, iv₁.2))!) *
            ((iv₁ :: tail).zipWith (fun a b ↦ (intervalCardOn S (a.1, b.2))!) tail).prod := by
        ring
      rw [hsub, hstep, mul_assoc, hih, List.map_cons, List.prod_cons]

/-- `Fin`-indexed master counting identity for any `F : DescendingStarNetwork n` and
`S : Finset (Fin n)`. -/
theorem DescendingStarNetwork.permanent_submatrix_mul_prod {n : ℕ} (F : DescendingStarNetwork n)
    (S : Finset (Fin n)) :
    (F.pathMatrix.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent *
      (∏ t : Fin (F.intervals.length - 1),
        (intervalCardOn S
          ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))!) =
    ∏ t : Fin F.intervals.length, (intervalCardOn S (F.intervals[t.val]))! := by
  have h := permanent_submatrix_dsnList_mul_prod F.intervals F.fst_anti F.snd_anti S
  have hmap : (F.intervals.map fun iv ↦ (intervalCardOn S iv)!).prod =
      ∏ t : Fin F.intervals.length, (intervalCardOn S (F.intervals[t.val]))! := by
    rw [← List.prod_ofFn]
    congr 1; refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have hzip : (F.intervals.zipWith (fun iv₁ iv₂ ↦ (intervalCardOn S (iv₁.1, iv₂.2))!)
      F.intervals.tail).prod = ∏ t : Fin (F.intervals.length - 1),
        (intervalCardOn S
          ((F.intervals[t.val]'(by omega)).1, (F.intervals[t.val + 1]'(by omega)).2))! := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [List.length_zipWith]) fun i hi _ ↦ by
      simp [List.getElem_zipWith, List.getElem_tail]
  rwa [hmap, hzip] at h

end MasterCounting

/-! ### 2. Residue-Interval Counting Compatibility -/

section ResidueCompat

/-- Residue-class count compatibility between `Fin n` (1-based `i.val + 1`) and `residueInterval`
(`Majorization.lean`). -/
theorem intervalCardOn_residueFinset {n : ℕ} (r s : ℕ) (c d : Fin n) :
    intervalCardOn (Finset.univ.filter fun i : Fin n ↦ (i.val + 1) % s = r % s) (c, d) =
      (residueInterval (c.val + 1) (d.val + 1) r s).card := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i.val + 1) % s = r % s
  have heq : (S.filter fun x ↦ c ≤ x ∧ x ≤ d).image (fun x : Fin n ↦ x.val + 1) =
      residueInterval (c.val + 1) (d.val + 1) r s := by
    ext m
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_residueInterval, Fin.le_iff_val_le_val]
    refine ⟨by rintro ⟨x, ⟨hxmod, hcx, hxd⟩, rfl⟩; exact ⟨by omega, by omega, hxmod⟩,
      fun ⟨hcm, hmd, hmmod⟩ ↦ ⟨⟨m - 1, by omega⟩,
        ⟨by dsimp only; rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact hmmod,
          by dsimp only [Fin.le_iff_val_le_val]; omega,
          by dsimp only [Fin.le_iff_val_le_val]; omega⟩,
        Nat.sub_add_cancel (by omega : 1 ≤ m)⟩⟩
  rw [intervalCardOn_def, ← heq,
    Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega))]

end ResidueCompat

end Papers.arxiv_2610_04809
