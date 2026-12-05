module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2605_15512.Framework

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finsupp.Basic

/-!
# Active-Set Convex Representations and Shared Subroutine Infrastructure

Shared finitely supported active-set convex representation `IsActiveSetRep`, active-set maximization
oracle `IsAmoFor`, linear-oracle nonnegativity bounds, and the rejected-bad-step contradiction lemma
`accepted_of_sigDescent_not_good` used across Sections 2.3, 2.4, and 4.2 of
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512`).

## Main declarations

- `Papers.«arxiv-2605.15512».IsActiveSetRep`: proper finitely supported convex-combination
  representation of `x` over atoms in `A` (`unified.tex:91`, `unified.tex:1396`).
- `Papers.«arxiv-2605.15512».exists_isActiveSetRep_of_mem_convexHull`: existence of a proper
  active-set representation for every `x ∈ convexHull ℝ A`.
- `Papers.«arxiv-2605.15512».IsAmoFor`, `Papers.«arxiv-2605.15512».exists_amo_selector`:
  active-set linear maximization oracle (`s_t ∈ argmax_{s ∈ S_t} ⟪gradf x_t, s⟫`).
- `Papers.«arxiv-2605.15512».inner_amo_sub_nonneg`,
  `Papers.«arxiv-2605.15512».lmo_inner_sub_nonneg`: nonnegativity of away and Frank-Wolfe
  directional inner products.
- `Papers.«arxiv-2605.15512».accepted_of_sigDescent_not_good`: any step in
  `\mathcal{I}_\eta \setminus \mathcal{G}` (`\eta < 2`) with positive maximal stepsize strictly
  decreases `f`.

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `unified.tex:91`, `unified.tex:602-622`,
  `unified.tex:713-736`, `\label{def:geo-strong-convexity}` (`\mathcal{S}_x`).
-/

public section

namespace Papers.arxiv_2605_15512

open Set
open scoped RealInnerProductSpace

section ActiveSetRepresentation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Finitely supported active-set convex representation `x = ∑ s ∈ α.support, α s • s` with
nonnegative weights summing to `1` supported inside `A` (`unified.tex:91`, `unified.tex:1396`). -/
structure IsActiveSetRep (A : Set E) (x : E) (α : E →₀ ℝ) : Prop where
  /-- Every weight is nonnegative (`α s > 0` iff `s ∈ α.support`). -/
  nonneg : ∀ s, 0 ≤ α s
  /-- All active atoms belong to the dictionary `A`. -/
  support_subset : (α.support : Set E) ⊆ A
  /-- Active weights sum to `1`. -/
  sum_eq_one : ∑ s ∈ α.support, α s = 1
  /-- Weighted combination of active atoms equals `x`. -/
  combo_eq : ∑ s ∈ α.support, α s • s = x

@[simp]
theorem isActiveSetRep_iff {A : Set E} {x : E} {α : E →₀ ℝ} :
    IsActiveSetRep A x α ↔
      (∀ s, 0 ≤ α s) ∧ (α.support : Set E) ⊆ A ∧
        (∑ s ∈ α.support, α s = 1) ∧ (∑ s ∈ α.support, α s • s = x) :=
  ⟨fun h ↦ ⟨h.nonneg, h.support_subset, h.sum_eq_one, h.combo_eq⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem IsActiveSetRep.pos_of_mem_support {A : Set E} {x : E} {α : E →₀ ℝ}
    (h : IsActiveSetRep A x α) {s : E} (hs : s ∈ α.support) :
    0 < α s :=
  lt_of_le_of_ne (h.nonneg s) (Finsupp.mem_support_iff.mp hs).symm

theorem IsActiveSetRep.mem_support_iff_pos {A : Set E} {x : E} {α : E →₀ ℝ}
    (h : IsActiveSetRep A x α) {s : E} :
    s ∈ α.support ↔ 0 < α s :=
  ⟨h.pos_of_mem_support, fun hpos ↦ Finsupp.mem_support_iff.mpr hpos.ne'⟩

theorem IsActiveSetRep.support_nonempty {A : Set E} {x : E} {α : E →₀ ℝ}
    (h : IsActiveSetRep A x α) :
    α.support.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h1 := h.sum_eq_one
  rw [hemp, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem IsActiveSetRep.le_one {A : Set E} {x : E} {α : E →₀ ℝ}
    (h : IsActiveSetRep A x α) (s : E) :
    α s ≤ 1 := by
  by_cases hs : s ∈ α.support
  · rw [← h.sum_eq_one]
    exact Finset.single_le_sum (fun u _ ↦ h.nonneg u) hs
  · rw [Finsupp.notMem_support_iff.mp hs]
    exact zero_le_one

theorem IsActiveSetRep.lt_one_iff_two_le_card {A : Set E} {x : E} {α : E →₀ ℝ}
    (h : IsActiveSetRep A x α) {s : E} (hs : s ∈ α.support) :
    α s < 1 ↔ 2 ≤ α.support.card := by
  classical
  constructor
  · intro hlt
    have hex : ∃ u ∈ α.support.erase s, 0 < α u := by
      by_contra hno
      push Not at hno
      have hsum_er : ∑ u ∈ α.support.erase s, α u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ le_antisymm (hno u hu) (h.nonneg u)
      have hsum := Finset.add_sum_erase α.support α hs
      rw [hsum_er, add_zero, h.sum_eq_one] at hsum
      linarith
    obtain ⟨u, hu, _⟩ := hex
    have hsub : ({s, u} : Finset E) ⊆ α.support := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzu
      · exact hs
      · rw [Finset.mem_singleton.mp hzu]
        exact Finset.mem_of_mem_erase hu
    have hne : s ≠ u := (Finset.ne_of_mem_erase hu).symm
    have hcard : ({s, u} : Finset E).card = 2 := Finset.card_pair hne
    exact hcard ▸ Finset.card_le_card hsub
  · intro hcard
    have hex : (α.support.erase s).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hs]
      omega
    obtain ⟨u, hu⟩ := hex
    have hu_pos : 0 < α u := h.pos_of_mem_support (Finset.mem_of_mem_erase hu)
    have hrest_ge : α u ≤ ∑ z ∈ α.support.erase s, α z :=
      Finset.single_le_sum (fun z _ ↦ h.nonneg z) hu
    have hsum := Finset.add_sum_erase α.support α hs
    rw [h.sum_eq_one] at hsum
    linarith

theorem IsActiveSetRep.mem_convexHull {A : Set E} {x : E} {α : E →₀ ℝ}
    (h : IsActiveSetRep A x α) :
    x ∈ convexHull ℝ A := by
  rw [← h.combo_eq]
  exact (convex_convexHull ℝ A).sum_mem (fun s _ ↦ h.nonneg s) h.sum_eq_one
    (fun s hs ↦ subset_convexHull ℝ A (h.support_subset hs))

/-- Initial singleton representation `(\{x₀\}, 1)` from `\label{alg:pairwise-sub}` and
`\label{alg:away-sub}`. -/
theorem isActiveSetRep_single {A : Set E} {x₀ : E} (hx₀ : x₀ ∈ A) :
    IsActiveSetRep A x₀ (Finsupp.single x₀ (1 : ℝ)) := by
  classical
  have hsupp : (Finsupp.single x₀ (1 : ℝ)).support = {x₀} := by simp
  refine ⟨fun s ↦ ?_, ?_, ?_, ?_⟩
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [hsupp]
    simpa using hx₀
  · rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same]
  · rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_smul]

/-- Every point `x ∈ convexHull ℝ A` admits at least one proper active-set representation
(`IsActiveSetRep A x α`). -/
theorem exists_isActiveSetRep_of_mem_convexHull {A : Set E} {x : E}
    (hx : x ∈ convexHull ℝ A) :
    ∃ α : E →₀ ℝ, IsActiveSetRep A x α := by
  classical
  rw [convexHull_eq] at hx
  obtain ⟨ι, t, w, z, hw_nonneg, hw_sum, hz_mem, hcombo⟩ := hx
  let α : E →₀ ℝ := ∑ i ∈ t, Finsupp.single (z i) (w i)
  have hα_apply : ∀ s : E, α s = ∑ i ∈ t, if z i = s then w i else 0 := fun s ↦ by
    simp [α, Finsupp.single_apply]
  have hnonneg : ∀ s, 0 ≤ α s := fun s ↦ by
    rw [hα_apply]
    exact Finset.sum_nonneg fun i hi ↦ by split_ifs <;> [exact hw_nonneg i hi; exact le_rfl]
  have hsub_sup : α.support ⊆ t.image z := by
    intro s hs
    rw [Finsupp.mem_support_iff, hα_apply] at hs
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    split_ifs at hne with hzs
    · exact Finset.mem_image.mpr ⟨i, hi, hzs⟩
    · exact absurd rfl hne
  refine ⟨α, hnonneg, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hsub_sup hs)
    exact hz_mem i hi
  · calc ∑ s ∈ α.support, α s
        = ∑ s ∈ t.image z, α s :=
          Finset.sum_subset hsub_sup (fun s _ hs ↦ Finsupp.notMem_support_iff.mp hs)
      _ = ∑ s ∈ t.image z, ∑ i ∈ t, (if z i = s then w i else 0) :=
          Finset.sum_congr rfl fun s _ ↦ hα_apply s
      _ = ∑ i ∈ t, ∑ s ∈ t.image z, (if z i = s then w i else 0) := Finset.sum_comm
      _ = ∑ i ∈ t, w i := Finset.sum_congr rfl fun i hi ↦ by
          simp [Finset.mem_image.mpr ⟨i, hi, rfl⟩]
      _ = 1 := hw_sum
  · calc ∑ s ∈ α.support, α s • s
        = ∑ s ∈ t.image z, α s • s :=
          Finset.sum_subset hsub_sup (fun s _ hs ↦ by
            rw [Finsupp.notMem_support_iff.mp hs, zero_smul])
      _ = ∑ s ∈ t.image z, (∑ i ∈ t, if z i = s then w i else 0) • s :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hα_apply]
      _ = ∑ s ∈ t.image z, ∑ i ∈ t, (if z i = s then w i else 0) • s :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_smul
      _ = ∑ i ∈ t, ∑ s ∈ t.image z, (if z i = s then w i else 0) • s := Finset.sum_comm
      _ = ∑ i ∈ t, w i • z i := Finset.sum_congr rfl fun i hi ↦ by
          have hmem : z i ∈ t.image z := Finset.mem_image.mpr ⟨i, hi, rfl⟩
          have hite : ∀ s : E, (if z i = s then w i else 0) • s =
              if z i = s then w i • z i else 0 := fun s ↦ by
            split_ifs with h <;> simp [h]
          simp [hite, hmem]
      _ = x := by simpa [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] using hcombo

end ActiveSetRepresentation

section ActiveMaxOracleAndHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Specification that `amo` selects an active-set maximizer
`s_t ∈ argmax_{s ∈ S} ⟪gradf x, s⟫` for every nonempty finite active set `S`. -/
def IsAmoFor (gradf : E → E) (amo : ℕ → E → Finset E → E) : Prop :=
  ∀ t x (S : Finset E), S.Nonempty →
    amo t x S ∈ S ∧ IsMaxOn (fun u ↦ ⟪gradf x, u⟫) (S : Set E) (amo t x S)

@[simp]
theorem isAmoFor_iff {gradf : E → E} {amo : ℕ → E → Finset E → E} :
    IsAmoFor gradf amo ↔
      ∀ t x (S : Finset E), S.Nonempty →
        amo t x S ∈ S ∧ IsMaxOn (fun u ↦ ⟪gradf x, u⟫) (S : Set E) (amo t x S) := Iff.rfl

/-- Unconditional existence of an active-set maximization oracle selector `amo` for any gradient
map `gradf : E → E`. -/
theorem exists_amo_selector (gradf : E → E) :
    ∃ amo : ℕ → E → Finset E → E, IsAmoFor gradf amo := by
  classical
  have hex : ∀ (x : E) (S : Finset E), ∃ s : E,
      S.Nonempty → s ∈ S ∧ IsMaxOn (fun u ↦ ⟪gradf x, u⟫) (S : Set E) s := by
    intro x S
    by_cases hS : S.Nonempty
    · obtain ⟨s, hs, hmax⟩ := S.exists_max_image (fun u ↦ ⟪gradf x, u⟫) hS
      exact ⟨s, fun _ ↦ ⟨hs, fun u hu ↦ hmax u hu⟩⟩
    · exact ⟨0, fun h ↦ absurd h hS⟩
  exact ⟨fun _ x S ↦ (hex x S).choose, fun _ x S hS ↦ (hex x S).choose_spec hS⟩

/-- If `x` is a convex combination of `α.support` and `s` maximizes `⟪gradf x, ·⟫` over
`α.support`, then `0 ≤ ⟪gradf x, s - x⟫`. -/
theorem inner_amo_sub_nonneg {A : Set E} {x s : E} {α : E →₀ ℝ} {gradf : E → E}
    (hrep : IsActiveSetRep A x α)
    (hmax : IsMaxOn (fun u ↦ ⟪gradf x, u⟫) (α.support : Set E) s) :
    0 ≤ ⟪gradf x, s - x⟫ := by
  have hle : ⟪gradf x, x⟫ ≤ ⟪gradf x, s⟫ := by
    calc ⟪gradf x, x⟫
        = ⟪gradf x, ∑ u ∈ α.support, α u • u⟫ := by rw [hrep.combo_eq]
      _ = ∑ u ∈ α.support, α u * ⟪gradf x, u⟫ := by
          rw [inner_sum]
          exact Finset.sum_congr rfl fun u _ ↦ real_inner_smul_right _ _ _
      _ ≤ ∑ u ∈ α.support, α u * ⟪gradf x, s⟫ :=
          Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hmax hu) (hrep.nonneg u)
      _ = (∑ u ∈ α.support, α u) * ⟪gradf x, s⟫ := (Finset.sum_mul _ _ _).symm
      _ = ⟪gradf x, s⟫ := by rw [hrep.sum_eq_one, one_mul]
  rw [inner_sub_right]
  linarith

/-- If `x ∈ convexHull ℝ A` and `v` minimizes `⟪gradf x, ·⟫` over `A`, then
`0 ≤ ⟪gradf x, x - v⟫`. -/
theorem lmo_inner_sub_nonneg {A : Set E} {gradf : E → E} {x v : E}
    (hx : x ∈ convexHull ℝ A) (hmin : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    0 ≤ ⟪gradf x, x - v⟫ := by
  have hle : ∀ u ∈ convexHull ℝ A, ⟪gradf x, v⟫ ≤ ⟪gradf x, u⟫ := by
    intro u hu
    rw [convexHull_eq] at hu
    obtain ⟨ι, t, w, z, hw0, hw1, hzA, hcombo⟩ := hu
    have hu_eq : u = ∑ i ∈ t, w i • z i := by
      simpa [Finset.centerMass_eq_of_sum_1 _ _ hw1] using hcombo.symm
    rw [hu_eq, inner_sum]
    calc ⟪gradf x, v⟫
        = (∑ i ∈ t, w i) * ⟪gradf x, v⟫ := by rw [hw1, one_mul]
      _ = ∑ i ∈ t, w i * ⟪gradf x, v⟫ := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ t, w i * ⟪gradf x, z i⟫ :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hmin (hzA i hi)) (hw0 i hi)
      _ = ∑ i ∈ t, ⟪gradf x, w i • z i⟫ :=
          Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
  have hxv := hle x hx
  rw [inner_sub_right]
  linarith

/-- Shared acceptance lemma (`unified.tex:602-622`, `unified.tex:716-735`): if `k ∈ I_η \ G` with
`η < 2`, `0 < L_k`, and `0 < γ_k^{\max}`, then `γ_k = γ_k^{\max} > 0` and the trial point is
strictly accepted (`f(\bar x_{k+1}) < f(x_k)`). -/
theorem accepted_of_sigDescent_not_good {St : Type*}
    (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ) {k : ℕ}
    (hη : η < 2) (hLk_pos : 0 < acFwL f gradf rSeq sub lmo x₀ L₀ k)
    (hgmax_pos : (0 : WithTop ℝ) < acFwGammaMax f gradf rSeq sub lmo x₀ L₀ k)
    (hkI : k ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η)
    (hkG : k ∉ goodIterSet f gradf rSeq sub lmo x₀ L₀) :
    f (acFwXBar f gradf rSeq sub lmo x₀ L₀ k) < f (acFwX f gradf rSeq sub lmo x₀ L₀ k) ∧
      (acFwGamma f gradf rSeq sub lmo x₀ L₀ k : WithTop ℝ) =
        acFwGammaMax f gradf rSeq sub lmo x₀ L₀ k := by
  rw [mem_goodIterSet_iff] at hkG
  push Not at hkG
  obtain ⟨_, hγ_ge_max⟩ := hkG
  have hγ_eq_max : (acFwGamma f gradf rSeq sub lmo x₀ L₀ k : WithTop ℝ) =
      acFwGammaMax f gradf rSeq sub lmo x₀ L₀ k := by
    refine le_antisymm ?_ hγ_ge_max
    rw [acFwGamma_def]
    exact cappedStep_le_right _ _
  refine ⟨?_, hγ_eq_max⟩
  set m := acFwGamma f gradf rSeq sub lmo x₀ L₀ k
  have hm_pos : 0 < m := by
    rw [← WithTop.coe_pos, hγ_eq_max]
    exact hgmax_pos
  set x_k := acFwX f gradf rSeq sub lmo x₀ L₀ k
  set d_k := acFwDir f gradf rSeq sub lmo x₀ L₀ k
  set L_k := acFwL f gradf rSeq sub lmo x₀ L₀ k
  set L_next := acFwL f gradf rSeq sub lmo x₀ L₀ (k + 1)
  have hm_le_raw : m ≤ ⟪gradf x_k, d_k⟫ / (L_k * ‖d_k‖ ^ 2) := by
    rw [show m = acFwGamma f gradf rSeq sub lmo x₀ L₀ k from rfl, acFwGamma_def]
    exact cappedStep_le_left _ _
  have hdk_ne : d_k ≠ 0 := by
    intro hdz
    have hraw_zero : ⟪gradf x_k, d_k⟫ / (L_k * ‖d_k‖ ^ 2) = 0 := by simp [hdz]
    linarith
  have hden_pos : 0 < L_k * ‖d_k‖ ^ 2 := mul_pos hLk_pos (sq_pos_of_pos (norm_pos_iff.mpr hdk_ne))
  have hinner_ge : m * L_k * ‖d_k‖ ^ 2 ≤ ⟪gradf x_k, d_k⟫ := by
    have h := (le_div_iff₀ hden_pos).mp hm_le_raw
    linarith
  by_contra hnot_lt
  have hfx_le : f x_k ≤ f (acFwXBar f gradf rSeq sub lmo x₀ L₀ k) := not_lt.mp hnot_lt
  have ⟨_, hstep⟩ := acFw_one_step f gradf rSeq sub lmo x₀ L₀ k
  have hquad_pos : 0 < m ^ 2 * ‖d_k‖ ^ 2 :=
    mul_pos (sq_pos_of_pos hm_pos) (sq_pos_of_pos (norm_pos_iff.mpr hdk_ne))
  have h0_le : 0 ≤ (L_next / 2 - L_k) * (m ^ 2 * ‖d_k‖ ^ 2) := by
    have hmul : m * (m * L_k * ‖d_k‖ ^ 2) ≤ m * ⟪gradf x_k, d_k⟫ :=
      mul_le_mul_of_nonneg_left hinner_ge hm_pos.le
    nlinarith
  have h2Lk_le : 2 * L_k ≤ L_next := by
    have hnonneg : 0 ≤ L_next / 2 - L_k := nonneg_of_mul_nonneg_left h0_le hquad_pos
    linarith
  have hLk_eta : L_next ≤ η * L_k := mem_sigDescentSet_iff.mp hkI
  nlinarith

end ActiveMaxOracleAndHelpers

end Papers.arxiv_2605_15512
