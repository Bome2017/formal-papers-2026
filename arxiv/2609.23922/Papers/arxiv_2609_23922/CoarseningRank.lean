module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.Prelim
public import Papers.arxiv_2609_23922.MajorizationFloor

/-!
# Fibrewise Order Statistics and Rank Enumeration

This module defines `0`-indexed fibrewise order statistics `fibreOrderStat`, the excess-fibre
$\alpha$-power sum `excessFibrePowerSum`, and the descending weight-rank infrastructure used to
analyze countable weighted fibres in `\label{sec:coarse}` of `arXiv:2609.23922`.

## Main declarations

* `Papers.arxiv_2609_23922.fibreOrderStat`: `0`-indexed $k$-th largest weight in a fibre
  $\pi^{-1}(z)$.
* `Papers.arxiv_2609_23922.excessFibrePowerSum`: excess-fibre $\alpha$-power sum
  $T_{\alpha,g}(\pi) = \sum_z \sum_{j \ge g} w_{z,j}^\alpha$.
* `Papers.arxiv_2609_23922.weightDescLt`, `Papers.arxiv_2609_23922.weightDescRank`:
  tie-broken strict descending weight order and `0`-indexed rank on weighted fibres.
* `Papers.arxiv_2609_23922.fibreRank`,
  `Papers.arxiv_2609_23922.tsum_excessFibrePowerSum_eq_tsum_subtype`: identification of
  `excessFibrePowerSum` with the sum over rank-excess elements `g ≤ fibreRank w π r u`.

## Source correspondence

* `\label{thm:coarse}`, and `\label{lem:shannonmass}`
  of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

/-! ### Fibrewise Order Statistics and Excess-Fibre Power Sums -/

section OrderStatistics

/-- The $k$-th largest weight (`0`-indexed) in the $\pi$-fibre over $z$, defined as the infimum
of thresholds $m \ge 0$ exceeded by at most $k$ elements of `{ u : W // π u = z }`. -/
noncomputable def fibreOrderStat {W Z : Type*} (w : W → ℝ) (π : W → Z) (z : Z) (k : ℕ) : ℝ :=
  sInf { m : ℝ | 0 ≤ m ∧
    ∃ s : Finset { u : W // π u = z }, s.card ≤ k ∧ ∀ u ∉ s, w u.1 ≤ m }

/-- Definitional unfolding of `fibreOrderStat`. -/
theorem fibreOrderStat_def {W Z : Type*} (w : W → ℝ) (π : W → Z) (z : Z) (k : ℕ) :
    fibreOrderStat w π z k = sInf { m : ℝ | 0 ≤ m ∧
      ∃ s : Finset { u : W // π u = z }, s.card ≤ k ∧ ∀ u ∉ s, w u.1 ≤ m } := rfl

/-- Nonnegativity of `fibreOrderStat w π z k` for all weights and indices. -/
theorem fibreOrderStat_nonneg {W Z : Type*} (w : W → ℝ) (π : W → Z) (z : Z) (k : ℕ) :
    0 ≤ fibreOrderStat w π z k :=
  Real.sInf_nonneg fun _ hm ↦ hm.1

/-- Antitonicity of `k ↦ fibreOrderStat w π z k` for summable nonnegative weights. -/
theorem fibreOrderStat_antitone {W Z : Type*} {w : W → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hsum : Summable w) (π : W → Z) (z : Z) : Antitone (fibreOrderStat w π z) := by
  intro k₁ k₂ hk
  rw [fibreOrderStat_def, fibreOrderStat_def]
  have hne : { m : ℝ | 0 ≤ m ∧
      ∃ s : Finset { u : W // π u = z }, s.card ≤ k₁ ∧ ∀ u ∉ s, w u.1 ≤ m }.Nonempty :=
    ⟨∑' u, w u, tsum_nonneg hw, ∅, Nat.zero_le k₁,
      fun u _ ↦ hsum.le_tsum u.1 fun v _ ↦ hw v⟩
  exact csInf_le_csInf ⟨0, fun _ hm ↦ hm.1⟩ hne
    fun m ⟨hm0, s, hs, hle⟩ ↦ ⟨hm0, s, hs.trans hk, hle⟩

/-- The excess-fibre $\alpha$-power sum $T_{\alpha,g}(\pi) = \sum_z \sum_{j \ge g} w_{z,j}^\alpha$
using `0`-indexed order statistics `fibreOrderStat w π z j`. -/
noncomputable def excessFibrePowerSum {W Z : Type*} (w : W → ℝ) (π : W → Z) (α : ℝ)
    (g : ℕ) : ℝ :=
  ∑' z : Z, ∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ α else 0

/-- Definitional unfolding of `excessFibrePowerSum`. -/
theorem excessFibrePowerSum_def {W Z : Type*} (w : W → ℝ) (π : W → Z) (α : ℝ) (g : ℕ) :
    excessFibrePowerSum w π α g =
      ∑' z : Z, ∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ α else 0 := rfl

/-- Nonnegativity of `excessFibrePowerSum w π α g`. -/
theorem excessFibrePowerSum_nonneg {W Z : Type*} (w : W → ℝ) (π : W → Z) (α : ℝ) (g : ℕ) :
    0 ≤ excessFibrePowerSum w π α g := by
  rw [excessFibrePowerSum_def]
  refine tsum_nonneg fun z ↦ tsum_nonneg fun j ↦ ?_
  split_ifs
  · exact Real.rpow_nonneg (fibreOrderStat_nonneg w π z j) α
  · exact le_rfl

end OrderStatistics

/-! ### Rank Enumeration on Weighted Fibres -/

section RankEnumeration

/-- Strict descending order on a type `F` weighted by `v : F → ℝ` with tie-breaker
`r : F → ℕ`. -/
def weightDescLt {F : Type*} (v : F → ℝ) (r : F → ℕ) (x y : F) : Prop :=
  v y < v x ∨ (v x = v y ∧ r x < r y)

/-- Definitional unfolding of `weightDescLt`. -/
theorem weightDescLt_def {F : Type*} (v : F → ℝ) (r : F → ℕ) (x y : F) :
    weightDescLt v r x y = (v y < v x ∨ (v x = v y ∧ r x < r y)) := rfl

/-- Irreflexivity of `weightDescLt`. -/
theorem weightDescLt_irrefl {F : Type*} (v : F → ℝ) (r : F → ℕ) (x : F) :
    ¬ weightDescLt v r x x := by
  rw [weightDescLt_def]
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- Transitivity of `weightDescLt`. -/
theorem weightDescLt_trans {F : Type*} {v : F → ℝ} {r : F → ℕ} {x y z : F}
    (hxy : weightDescLt v r x y) (hyz : weightDescLt v r y z) : weightDescLt v r x z := by
  rw [weightDescLt_def] at hxy hyz ⊢
  rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

/-- Trichotomy of `weightDescLt` whenever `r` is injective. -/
theorem weightDescLt_trichotomous {F : Type*} (v : F → ℝ) {r : F → ℕ}
    (hr : Function.Injective r) {x y : F} (hne : x ≠ y) :
    weightDescLt v r x y ∨ weightDescLt v r y x := by
  rw [weightDescLt_def, weightDescLt_def]
  rcases lt_trichotomy (v x) (v y) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_or_gt_of_ne (hr.ne hne) with hr1 | hr2
    · exact Or.inl (Or.inr ⟨heq, hr1⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hr2⟩)
  · exact Or.inl (Or.inl hgt)

/-- Weight monotonicity from `weightDescLt v r x y`. -/
theorem weightDescLt_le {F : Type*} {v : F → ℝ} (r : F → ℕ) {x y : F}
    (h : weightDescLt v r x y) : v y ≤ v x := by
  rw [weightDescLt_def] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-- Upper level sets `{ x : F | ε ≤ v x }` are finite for any `ε > 0` and summable
nonnegative `v`. -/
theorem finite_const_le_of_summable {F : Type*} {v : F → ℝ} (hv : ∀ x, 0 ≤ v x)
    (hsum : Summable v) {ε : ℝ} (hε : 0 < ε) : { x : F | ε ≤ v x }.Finite := by
  have hne_top : (∑' x : F, ENNReal.ofReal (v x)) ≠ ⊤ := hsum.tsum_ofReal_ne_top
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top hne_top (ENNReal.ofReal_pos.mpr hε).ne'
  refine hfin.subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (hv x)]
  exact hx

private lemma card_pred_eq_toFinset_card {F : Type*} (p : F → Prop)
    (hp : { y : F | p y }.Finite) :
    Nat.card { y : F // p y } = hp.toFinset.card := by
  classical
  rw [← Fintype.card_coe hp.toFinset, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun y ↦ ⟨y.1, hp.mem_toFinset.mpr y.2⟩,
    fun y ↦ ⟨y.1, hp.mem_toFinset.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `0`-indexed rank of `x : F` in descending weight order with tie-breaker `r : F → ℕ`. -/
noncomputable def weightDescRank {F : Type*} (v : F → ℝ) (r : F → ℕ) (x : F) : ℕ :=
  Nat.card { y : F // weightDescLt v r y x }

/-- Definitional unfolding of `weightDescRank`. -/
theorem weightDescRank_def {F : Type*} (v : F → ℝ) (r : F → ℕ) (x : F) :
    weightDescRank v r x = Nat.card { y : F // weightDescLt v r y x } := rfl

/-- Strict monotonicity of `weightDescRank` under `weightDescLt`. -/
theorem weightDescRank_strictMono {F : Type*} {v : F → ℝ}
    (hfin : ∀ x : F, { y : F | v x ≤ v y }.Finite) (r : F → ℕ) {x y : F}
    (hxy : weightDescLt v r x y) : weightDescRank v r x < weightDescRank v r y := by
  classical
  have hsub : { z : F | weightDescLt v r z x } ⊆ { z : F | weightDescLt v r z y } :=
    fun _ hz ↦ weightDescLt_trans hz hxy
  have hfin_y : { z : F | weightDescLt v r z y }.Finite :=
    (hfin y).subset fun _ hz ↦ weightDescLt_le r hz
  have hfin_x : { z : F | weightDescLt v r z x }.Finite := hfin_y.subset hsub
  have hssub : hfin_x.toFinset ⊂ hfin_y.toFinset :=
    Finset.ssubset_iff_of_subset (fun z hz ↦
      hfin_y.mem_toFinset.mpr (hsub (hfin_x.mem_toFinset.mp hz))) |>.mpr
      ⟨x, hfin_y.mem_toFinset.mpr hxy, fun hx ↦
        weightDescLt_irrefl v r x (hfin_x.mem_toFinset.mp hx)⟩
  rw [weightDescRank_def, weightDescRank_def,
    card_pred_eq_toFinset_card _ hfin_x, card_pred_eq_toFinset_card _ hfin_y]
  exact Finset.card_lt_card hssub

/-- Injectivity of `weightDescRank` when `r` is injective and upper level sets are finite. -/
theorem weightDescRank_injective {F : Type*} {v : F → ℝ}
    (hfin : ∀ x : F, { y : F | v x ≤ v y }.Finite) {r : F → ℕ}
    (hr : Function.Injective r) : Function.Injective (weightDescRank v r) := by
  intro x y hxy
  by_contra hne
  rcases weightDescLt_trichotomous v hr hne with h | h
  · exact (weightDescRank_strictMono hfin r h).ne hxy
  · exact (weightDescRank_strictMono hfin r h).ne' hxy

/-- Downward closure of the image of `weightDescRank`: every rank `k < weightDescRank v r x`
is attained by some predecessor `y` of `x`. -/
theorem exists_weightDescRank_eq_of_lt {F : Type*} {v : F → ℝ}
    (hfin : ∀ x : F, { y : F | v x ≤ v y }.Finite) {r : F → ℕ}
    (hr : Function.Injective r) (x : F) {k : ℕ} (hk : k < weightDescRank v r x) :
    ∃ y : F, weightDescLt v r y x ∧ weightDescRank v r y = k := by
  classical
  have hfin_x : { y : F | weightDescLt v r y x }.Finite :=
    (hfin x).subset fun _ hy ↦ weightDescLt_le r hy
  let P : Finset F := hfin_x.toFinset
  have hP_card : P.card = weightDescRank v r x := by
    rw [weightDescRank_def, card_pred_eq_toFinset_card _ hfin_x]
  let img : Finset ℕ := P.image (weightDescRank v r)
  have himg_sub : img ⊆ Finset.range (weightDescRank v r x) := by
    intro m hm
    obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (weightDescRank_strictMono hfin r (hfin_x.mem_toFinset.mp hyP))
  have himg_card : (Finset.range (weightDescRank v r x)).card ≤ img.card := by
    rw [Finset.card_range, Finset.card_image_of_injective P (weightDescRank_injective hfin hr),
      hP_card]
  have himg_eq : img = Finset.range (weightDescRank v r x) :=
    Finset.eq_of_subset_of_card_le himg_sub himg_card
  have hk_mem : k ∈ img := himg_eq ▸ Finset.mem_range.mpr hk
  obtain ⟨y, hyP, hyk⟩ := Finset.mem_image.mp hk_mem
  exact ⟨y, hfin_x.mem_toFinset.mp hyP, hyk⟩

/-- Existence of a maximum-weight element on any nonempty summable nonnegative type. -/
theorem exists_max_of_nonempty {F : Type*} [Nonempty F] {v : F → ℝ}
    (hv : ∀ x, 0 ≤ v x) (hsum : Summable v) : ∃ μ : F, ∀ x : F, v x ≤ v μ := by
  classical
  by_cases hzero : ∀ x : F, v x = 0
  · obtain ⟨x₀⟩ := ‹Nonempty F›
    exact ⟨x₀, fun x ↦ by rw [hzero x, hzero x₀]⟩
  · push Not at hzero
    obtain ⟨x₀, hx₀⟩ := hzero
    have hx₀_pos : 0 < v x₀ := lt_of_le_of_ne (hv x₀) (Ne.symm hx₀)
    have hfin := finite_const_le_of_summable hv hsum hx₀_pos
    obtain ⟨μ, hμ_mem, hμ_max⟩ := hfin.toFinset.exists_max_image v
      ⟨x₀, hfin.mem_toFinset.mpr (le_rfl : v x₀ ≤ v x₀)⟩
    refine ⟨μ, fun x ↦ ?_⟩
    by_cases hx : v x₀ ≤ v x
    · exact hμ_max x (hfin.mem_toFinset.mpr hx)
    · exact (not_le.mp hx).le.trans (hfin.mem_toFinset.mp hμ_mem)

private lemma finite_const_le_on_fibre {W Z : Type*} {w : W → ℝ} (hsum : Summable w)
    (π : W → Z) (z : Z) :
    ∀ x : { u : W // π u = z ∧ 0 < w u },
      { y : { u : W // π u = z ∧ 0 < w u } | w x.1 ≤ w y.1 }.Finite := by
  let P := { u : W // π u = z ∧ 0 < w u }
  have hsumP : Summable (fun x : P ↦ w x.1) := hsum.comp_injective Subtype.coe_injective
  exact fun x ↦ finite_const_le_of_summable (fun y ↦ y.2.2.le) hsumP x.2.2

/-- Exact identification of `fibreOrderStat w π z k` with the weight of the rank-`k` positive
element in the fibre (or `0` when fewer than `k + 1` positive elements lie in the fibre). -/
theorem fibreOrderStat_eq_of_rank {W Z : Type*} {w : W → ℝ} (_hw : ∀ u, 0 ≤ w u)
    (hsum : Summable w) (π : W → Z) (z : Z)
    {r : { u : W // π u = z ∧ 0 < w u } → ℕ} (hr : Function.Injective r) (k : ℕ) :
    (∀ u : { u : W // π u = z ∧ 0 < w u },
      weightDescRank (fun x : { u : W // π u = z ∧ 0 < w u } ↦ w x.1) r u = k →
      fibreOrderStat w π z k = w u.1) ∧
    ((∀ u : { u : W // π u = z ∧ 0 < w u },
      weightDescRank (fun x : { u : W // π u = z ∧ 0 < w u } ↦ w x.1) r u < k) →
      fibreOrderStat w π z k = 0) := by
  classical
  let P := { u : W // π u = z ∧ 0 < w u }
  let v : P → ℝ := fun x ↦ w x.1
  have hv_pos : ∀ x : P, 0 < v x := fun x ↦ x.2.2
  have hfin : ∀ x : P, { y : P | v x ≤ v y }.Finite := finite_const_le_on_fibre hsum π z
  refine ⟨fun u huk ↦ ?_, fun hlt ↦ ?_⟩
  · have hfin_u : { y : P | weightDescLt v r y u }.Finite :=
      (hfin u).subset fun _ hy ↦ weightDescLt_le r hy
    let s : Finset { x : W // π x = z } :=
      hfin_u.toFinset.image fun y : P ↦ ⟨y.1, y.2.1⟩
    have hs_card : s.card ≤ k := by
      calc s.card ≤ hfin_u.toFinset.card := Finset.card_image_le
        _ = weightDescRank v r u := by
            rw [weightDescRank_def, card_pred_eq_toFinset_card _ hfin_u]
        _ = k := huk
    have hs_ub : ∀ x ∉ s, w x.1 ≤ w u.1 := by
      intro x hx
      by_cases hwx : 0 < w x.1
      · let xP : P := ⟨x.1, x.2, hwx⟩
        have hxP_not : xP ∉ hfin_u.toFinset :=
          fun hm ↦ hx (Finset.mem_image.mpr ⟨xP, hm, rfl⟩)
        have hnot_lt : ¬ weightDescLt v r xP u :=
          fun h ↦ hxP_not (hfin_u.mem_toFinset.mpr h)
        rcases eq_or_ne xP u with rfl | hne
        · exact le_rfl
        · exact weightDescLt_le r ((weightDescLt_trichotomous v hr hne).resolve_left hnot_lt)
      · exact (not_lt.mp hwx).trans (hv_pos u).le
    have hle : fibreOrderStat w π z k ≤ w u.1 := by
      rw [fibreOrderStat_def]
      exact csInf_le ⟨0, fun _ hm ↦ hm.1⟩ ⟨(hv_pos u).le, s, hs_card, hs_ub⟩
    have hge : w u.1 ≤ fibreOrderStat w π z k := by
      rw [fibreOrderStat_def]
      have hne : { m : ℝ | 0 ≤ m ∧
          ∃ s : Finset { x : W // π x = z }, s.card ≤ k ∧ ∀ x ∉ s, w x.1 ≤ m }.Nonempty :=
        ⟨w u.1, (hv_pos u).le, s, hs_card, hs_ub⟩
      refine le_csInf hne fun m ⟨_, s', hs'card, hs'ub⟩ ↦ ?_
      let T : Finset { x : W // π x = z } :=
        insert ⟨u.1, u.2.1⟩ (hfin_u.toFinset.image fun y : P ↦ ⟨y.1, y.2.1⟩)
      have hu_not : (⟨u.1, u.2.1⟩ : { x : W // π x = z }) ∉
          hfin_u.toFinset.image (fun y : P ↦ ⟨y.1, y.2.1⟩) := by
        intro hmem
        obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hmem
        have hyu' : y = u := Subtype.ext (congrArg (Subtype.val : { x : W // π x = z } → W) hyu)
        rw [hyu'] at hy
        exact weightDescLt_irrefl v r u (hfin_u.mem_toFinset.mp hy)
      have hinj_img : Set.InjOn (fun y : P ↦ (⟨y.1, y.2.1⟩ : { x : W // π x = z }))
          hfin_u.toFinset :=
        fun y₁ _ y₂ _ h ↦ Subtype.ext (congrArg (Subtype.val : { x : W // π x = z } → W) h)
      have hT_card : s'.card < T.card := by
        rw [Finset.card_insert_of_notMem hu_not, Finset.card_image_of_injOn hinj_img,
          ← card_pred_eq_toFinset_card _ hfin_u, ← weightDescRank_def, huk]
        exact Nat.lt_succ_of_le hs'card
      obtain ⟨x, hxT, hxs'⟩ := Finset.exists_mem_notMem_of_card_lt_card hT_card
      rcases Finset.mem_insert.mp hxT with hxu | hx_img
      · have hxs'' : (⟨u.1, u.2.1⟩ : { x : W // π x = z }) ∉ s' := hxu ▸ hxs'
        exact hs'ub _ hxs''
      · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx_img
        have hxs'' : (⟨y.1, y.2.1⟩ : { x : W // π x = z }) ∉ s' := hyx ▸ hxs'
        exact (weightDescLt_le r (hfin_u.mem_toFinset.mp hy)).trans (hs'ub _ hxs'')
    exact le_antisymm hle hge
  · refine le_antisymm ?_ (fibreOrderStat_nonneg w π z k)
    have hfin_P : (Set.univ : Set P).Finite := by
      have hinj : Set.InjOn (weightDescRank v r) Set.univ :=
        fun x _ y _ h ↦ weightDescRank_injective hfin hr h
      exact (Finset.range k).finite_toSet.of_injOn
        (fun x _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt x))) hinj
    let s : Finset { x : W // π x = z } :=
      hfin_P.toFinset.image fun y : P ↦ ⟨y.1, y.2.1⟩
    have hinj_s : Set.InjOn (fun y : P ↦ (⟨y.1, y.2.1⟩ : { x : W // π x = z }))
        hfin_P.toFinset :=
      fun y₁ _ y₂ _ h ↦ Subtype.ext (congrArg (Subtype.val : { x : W // π x = z } → W) h)
    have hinj_rank : Set.InjOn (weightDescRank v r) hfin_P.toFinset :=
      fun y₁ _ y₂ _ h ↦ weightDescRank_injective hfin hr h
    have hs_card : s.card ≤ k := by
      calc s.card = hfin_P.toFinset.card := Finset.card_image_of_injOn hinj_s
        _ = (hfin_P.toFinset.image (weightDescRank v r)).card :=
            (Finset.card_image_of_injOn hinj_rank).symm
        _ ≤ (Finset.range k).card := Finset.card_le_card fun m hm ↦ by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_range.mpr (hlt y)
        _ = k := Finset.card_range k
    have hs_ub : ∀ x ∉ s, w x.1 ≤ 0 := by
      intro x hx
      by_contra! hpos
      exact hx (Finset.mem_image.mpr
        ⟨⟨x.1, x.2, hpos⟩, hfin_P.mem_toFinset.mpr (Set.mem_univ _), rfl⟩)
    rw [fibreOrderStat_def]
    exact csInf_le ⟨0, fun _ hm ↦ hm.1⟩ ⟨le_rfl, s, hs_card, hs_ub⟩

private lemma orderEmbedding_nat_le {n : ℕ} (f : Fin n ↪o ℕ) : ∀ m : Fin n, m.val ≤ f m
  | ⟨0, _⟩ => Nat.zero_le _
  | ⟨k + 1, hk⟩ =>
    have ih := orderEmbedding_nat_le f ⟨k, Nat.lt_of_succ_lt hk⟩
    have hlt : f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ :=
      f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)

/-- Majorization of any `g`-element subset sum in the $\pi$-fibre over $z$ by the sum of the
top `g` fibre order statistics. -/
theorem sum_finset_rpow_le_sum_range_fibreOrderStat {W Z : Type*} [Countable W]
    {w : W → ℝ} (hw : ∀ u, 0 ≤ w u) (hsum : Summable w) (π : W → Z) (z : Z)
    {α : ℝ} (hα : 0 < α) (M : Finset { u : W // π u = z }) {g : ℕ} (hM : M.card ≤ g) :
    ∑ u ∈ M, w u.1 ^ α ≤ ∑ j ∈ Finset.range g, fibreOrderStat w π z j ^ α := by
  classical
  let P := { u : W // π u = z ∧ 0 < w u }
  let v : P → ℝ := fun x ↦ w x.1
  have hfin : ∀ x : P, { y : P | v x ≤ v y }.Finite := finite_const_le_on_fibre hsum π z
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat P
  let M_pos : Finset { u : W // π u = z } := M.filter fun u ↦ 0 < w u.1
  have hM_eq : ∑ u ∈ M, w u.1 ^ α = ∑ u ∈ M_pos, w u.1 ^ α := by
    rw [← Finset.sum_filter_add_sum_filter_not M (fun u ↦ 0 < w u.1)]
    have hzero : ∑ u ∈ M.filter (fun u ↦ ¬ 0 < w u.1), w u.1 ^ α = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hwu0 : w u.1 = 0 :=
          le_antisymm (not_lt.mp (Finset.mem_filter.mp hu).2) (hw u.1)
        rw [hwu0, Real.zero_rpow hα.ne']
    rw [hzero, add_zero]
  let toP : ∀ u ∈ M_pos, P := fun u hu ↦ ⟨u.1, u.2, (Finset.mem_filter.mp hu).2⟩
  let R : Finset ℕ := M_pos.attach.image fun u ↦ weightDescRank v r (toP u.1 u.2)
  have hinj_rk : ∀ u₁ ∈ M_pos.attach, ∀ u₂ ∈ M_pos.attach,
      weightDescRank v r (toP u₁.1 u₁.2) = weightDescRank v r (toP u₂.1 u₂.2) → u₁ = u₂ := by
    intro u₁ _ u₂ _ h
    exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : P → W)
      (weightDescRank_injective hfin hr h)))
  have hR_card : R.card = M_pos.card := by
    rw [← M_pos.card_attach]
    exact Finset.card_image_of_injOn hinj_rk
  let emb : Fin R.card ↪o ℕ := R.orderEmbOfFin rfl
  have hle_emb : ∀ m : Fin R.card, m.val ≤ emb m := orderEmbedding_nat_le emb
  have himg_emb : Finset.univ.image (fun m : Fin R.card ↦ emb m) = R := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.orderEmbOfFin_mem R rfl m
    · rw [Finset.card_image_of_injective Finset.univ emb.injective, Finset.card_univ,
        Fintype.card_fin]
  have hR_le : ∑ k ∈ R, (if h : ∃ u : P, weightDescRank v r u = k
      then w h.choose.1 ^ α else 0) ≤
      ∑ j ∈ Finset.range g, fibreOrderStat w π z j ^ α := by
    have hcongr : (∑ k ∈ R, if h : ∃ u : P, weightDescRank v r u = k
        then w h.choose.1 ^ α else 0) =
        ∑ m : Fin R.card, fibreOrderStat w π z (emb m) ^ α := by
      refine (Finset.sum_bij (fun (m : Fin R.card) (_ : m ∈ Finset.univ) ↦ emb m)
        (fun m _ ↦ Finset.orderEmbOfFin_mem R rfl m)
        (fun _ _ _ _ h ↦ emb.injective h)
        (fun k hk ↦ ?_)
        (fun m _ ↦ ?_)).symm
      · have hk' : k ∈ Finset.univ.image (fun m : Fin R.card ↦ emb m) := by
          rw [himg_emb]; exact hk
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk'
        exact ⟨m, Finset.mem_univ m, rfl⟩
      · have hm_mem : emb m ∈ R := Finset.orderEmbOfFin_mem R rfl m
        obtain ⟨u_att, _, hu_eq⟩ := Finset.mem_image.mp hm_mem
        have hex : ∃ u : P, weightDescRank v r u = emb m := ⟨toP u_att.1 u_att.2, hu_eq⟩
        rw [dite_eq_left hex]
        congr 1
        exact (fibreOrderStat_eq_of_rank hw hsum π z hr (emb m)).1 hex.choose hex.choose_spec
    rw [hcongr]
    have hstep : ∑ m : Fin R.card, fibreOrderStat w π z (emb m) ^ α ≤
        ∑ m : Fin R.card, fibreOrderStat w π z m.val ^ α := by
      refine Finset.sum_le_sum fun m _ ↦ Real.rpow_le_rpow
        (fibreOrderStat_nonneg w π z (emb m))
        (fibreOrderStat_antitone hw hsum π z (hle_emb m)) hα.le
    refine hstep.trans ?_
    have hcard_le : R.card ≤ g := hR_card.symm ▸ (Finset.card_filter_le M _).trans hM
    have hinj_cast : Set.InjOn (fun m : Fin R.card ↦ m.val) (Finset.univ : Finset (Fin R.card)) :=
      fun m₁ _ m₂ _ h ↦ Fin.ext h
    have hsum_range : ∑ m : Fin R.card, fibreOrderStat w π z m.val ^ α =
        ∑ j ∈ (Finset.univ : Finset (Fin R.card)).image (fun m : Fin R.card ↦ m.val),
          fibreOrderStat w π z j ^ α := by
      rw [← Finset.sum_image (f := fun j ↦ fibreOrderStat w π z j ^ α) hinj_cast]
    rw [hsum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (lt_of_lt_of_le m.isLt hcard_le))
      (fun j _ _ ↦ Real.rpow_nonneg (fibreOrderStat_nonneg w π z j) α)
  have hMpos_eq : ∑ u ∈ M_pos, w u.1 ^ α =
      ∑ k ∈ R, (if h : ∃ u : P, weightDescRank v r u = k then w h.choose.1 ^ α else 0) := by
    rw [← M_pos.sum_attach]
    have himg : (∑ u ∈ M_pos.attach,
        (fun k ↦ if h : ∃ u : P, weightDescRank v r u = k then w h.choose.1 ^ α else 0)
          (weightDescRank v r (toP u.1 u.2))) =
        ∑ k ∈ R, (if h : ∃ u : P, weightDescRank v r u = k then w h.choose.1 ^ α else 0) :=
      (Finset.sum_image
        (f := fun k ↦ if h : ∃ u : P, weightDescRank v r u = k then w h.choose.1 ^ α else 0)
        hinj_rk).symm
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans himg
    have hex : ∃ u' : P, weightDescRank v r u' = weightDescRank v r (toP u.1 u.2) :=
      ⟨toP u.1 u.2, rfl⟩
    change w u.1.1 ^ α =
      if h : ∃ u', weightDescRank v r u' = weightDescRank v r (toP u.1 u.2)
      then w h.choose.1 ^ α else 0
    rw [dite_eq_left hex]
    congr 1
    exact (congrArg (fun x : P ↦ w x.1) (weightDescRank_injective hfin hr hex.choose_spec)).symm
  exact hM_eq.trans_le (hMpos_eq.trans_le hR_le)

/-- Fibrewise identification of the rank-excess sum (`g ≤ weightDescRank ...`) with the
excess order-statistic sum `∑' j ≥ g, fibreOrderStat w π z j ^ α`. -/
theorem tsum_excess_fibreOrderStat_eq {W Z : Type*} {w : W → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hsum : Summable w) (π : W → Z) (z : Z) {α : ℝ} (hα : 0 < α) (g : ℕ)
    (r : { u : W // π u = z ∧ 0 < w u } → ℕ) (hr : Function.Injective r) :
    (∑' u : { u : { x : W // π x = z ∧ 0 < w x } //
        g ≤ weightDescRank (fun x : { x : W // π x = z ∧ 0 < w x } ↦ w x.1) r u },
        w u.1.1 ^ α) =
      ∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ α else 0 := by
  let P := { u : W // π u = z ∧ 0 < w u }
  let v : P → ℝ := fun x ↦ w x.1
  have hfin : ∀ x : P, { y : P | v x ≤ v y }.Finite := finite_const_le_on_fibre hsum π z
  let Q := { u : P // g ≤ weightDescRank v r u }
  let φ : Q → ℕ := fun u ↦ weightDescRank v r u.1
  have hφ_inj : Function.Injective φ :=
    fun u₁ u₂ h ↦ Subtype.ext (weightDescRank_injective hfin hr h)
  have hsupp : Function.support (fun j : ℕ ↦ if g ≤ j then fibreOrderStat w π z j ^ α else 0) ⊆
      Set.range φ := by
    intro j hj
    rw [Function.mem_support] at hj
    by_contra hnot
    by_cases hgj : g ≤ j
    · rw [ite_eq_left hgj] at hj
      have hlt_all : ∀ u : P, weightDescRank v r u < j := by
        intro u
        by_contra! hju
        rcases eq_or_lt_of_le hju with heq | hlt
        · exact hnot ⟨⟨u, heq ▸ hgj⟩, heq.symm⟩
        · obtain ⟨y, _, hyj⟩ := exists_weightDescRank_eq_of_lt hfin hr u hlt
          exact hnot ⟨⟨y, hyj ▸ hgj⟩, hyj⟩
      rw [(fibreOrderStat_eq_of_rank hw hsum π z hr j).2 hlt_all, Real.zero_rpow hα.ne'] at hj
      exact hj rfl
    · exact hj (ite_eq_right hgj)
  have htsum := Function.Injective.tsum_eq
    (f := fun j : ℕ ↦ if g ≤ j then fibreOrderStat w π z j ^ α else 0) hφ_inj hsupp
  refine (tsum_congr fun u : Q ↦ ?_).trans htsum
  dsimp only [φ]
  rw [ite_eq_left u.2,
    (fibreOrderStat_eq_of_rank hw hsum π z hr (weightDescRank v r u.1)).1 u.1 rfl]

/-- Any finite set of positive-weight elements in the $\pi$-fibre over $z$ whose descending
ranks are strictly less than `g` has cardinality at most `g`. -/
theorem card_finset_weightDescRank_lt_le {W Z : Type*} {w : W → ℝ} (_hw : ∀ u, 0 ≤ w u)
    (hsum : Summable w) (π : W → Z) (z : Z)
    {r : { u : W // π u = z ∧ 0 < w u } → ℕ} (hr : Function.Injective r) (g : ℕ)
    (F : Finset { u : W // π u = z ∧ 0 < w u })
    (hF : ∀ u ∈ F, weightDescRank (fun x : { x : W // π x = z ∧ 0 < w x } ↦ w x.1) r u < g) :
    F.card ≤ g := by
  let P := { u : W // π u = z ∧ 0 < w u }
  let v : P → ℝ := fun x ↦ w x.1
  have hfin : ∀ x : P, { y : P | v x ≤ v y }.Finite := finite_const_le_on_fibre hsum π z
  calc F.card = (F.image (weightDescRank v r)).card :=
        (Finset.card_image_of_injOn fun x _ y _ h ↦ weightDescRank_injective hfin hr h).symm
    _ ≤ (Finset.range g).card := Finset.card_le_card fun m hm ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (hF u hu)
    _ = g := Finset.card_range g

/-- Fibrewise descending rank of a positive-weight element `u : { x : W // 0 < w x }`. -/
noncomputable def fibreRank {W Z : Type*} (w : W → ℝ) (π : W → Z)
    (r : { x : W // 0 < w x } → ℕ) (u : { x : W // 0 < w x }) : ℕ :=
  weightDescRank
    (fun x : { y : W // π y = π u.1 ∧ 0 < w y } ↦ w x.1)
    (fun x : { y : W // π y = π u.1 ∧ 0 < w y } ↦ r ⟨x.1, x.2.2⟩)
    ⟨u.1, rfl, u.2⟩

/-- Equivalence between `fibreRank` and `weightDescRank` on a fixed fibre `z`. -/
theorem fibreRank_eq_on_fibre {W Z : Type*} (w : W → ℝ) (π : W → Z)
    (r : { x : W // 0 < w x } → ℕ) {z : Z} (u : { y : W // π y = z ∧ 0 < w y }) :
    fibreRank w π r ⟨u.1, u.2.2⟩ =
      weightDescRank (fun x : { y : W // π y = z ∧ 0 < w y } ↦ w x.1)
        (fun x ↦ r ⟨x.1, x.2.2⟩) u := by
  rcases u with ⟨u, rfl, hu⟩
  rfl

/-- Bridge between the sum over rank-excess elements (`g ≤ fibreRank w π r u`) across all
fibres and `excessFibrePowerSum w π α g`. -/
theorem tsum_excessFibrePowerSum_eq_tsum_subtype {W Z : Type*} {w : W → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hsum : Summable w) (π : W → Z) {α : ℝ} (hα : 0 < α)
    (hpow : Summable (fun u ↦ w u ^ α)) (g : ℕ)
    (r : { u : W // 0 < w u } → ℕ) (hr : Function.Injective r) :
    (∑' u : { u : { x : W // 0 < w x } // g ≤ fibreRank w π r u }, w u.1.1 ^ α) =
      excessFibrePowerSum w π α g := by
  let P : Z → Type _ := fun z ↦ { y : W // π y = z ∧ 0 < w y }
  let rZ : ∀ z : Z, P z → ℕ := fun _ x ↦ r ⟨x.1, x.2.2⟩
  have hrZ : ∀ z : Z, Function.Injective (rZ z) :=
    fun _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : { x : W // 0 < w x } → W) (hr h))
  let QZ : Z → Type _ := fun z ↦ { u : P z // g ≤ weightDescRank (fun x : P z ↦ w x.1) (rZ z) u }
  let e : { u : { x : W // 0 < w x } // g ≤ fibreRank w π r u } ≃ Σ z : Z, QZ z :=
    { toFun := fun u ↦ ⟨π u.1.1, ⟨⟨u.1.1, rfl, u.1.2⟩,
        (fibreRank_eq_on_fibre w π r ⟨u.1.1, rfl, u.1.2⟩) ▸ u.2⟩⟩
      invFun := fun p ↦ ⟨⟨p.2.1.1, p.2.1.2.2⟩, by
        rw [fibreRank_eq_on_fibre w π r p.2.1]
        exact p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨⟨_, huz, _⟩, _⟩⟩ ↦ by subst huz; rfl }
  have hpowQ : Summable (fun u : { u : { x : W // 0 < w x } // g ≤ fibreRank w π r u } ↦
      w u.1.1 ^ α) :=
    (hpow.comp_injective Subtype.coe_injective).comp_injective Subtype.coe_injective
  have hpowSig : Summable (fun p : Σ z : Z, QZ z ↦ w (e.symm p).1.1 ^ α) :=
    e.symm.summable_iff.mpr hpowQ
  rw [← e.symm.tsum_eq, hpowSig.tsum_sigma, excessFibrePowerSum_def]
  exact tsum_congr fun z ↦ tsum_excess_fibreOrderStat_eq hw hsum π z hα g (rZ z) (hrZ z)

end RankEnumeration

end Papers.arxiv_2609_23922
end
