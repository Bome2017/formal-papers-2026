module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Random partition
   for Tokushige's $r$-wise intersecting conjecture", arXiv:2606.31075 (v1),
   https://arxiv.org/abs/2606.31075v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31075.SupercriticalSlice

import Mathlib.Tactic.Positivity

/-!
# High-Support Family and the Supercritical Collapse Lemma

Formalization of Lemma 4.1 in Section 4 of Wu and Feng's resolution of
Tokushige's $r$-wise intersecting conjecture (`arXiv:2606.31075v1`), proved under standard Lean
axioms:

1. **High-support family**: for a high-coordinate set $H \subseteq \alpha$ and family
   $\mathcal{A} \subseteq \mathcal{P}(\alpha)$, `highSupport H 𝒜` collects all subsets
   $B \subseteq H$ with nonempty tail section $\mathcal{A}_B \ne \emptyset$. When $\mathcal{A}$ is
   upward closed, `highSupport H 𝒜` is upward closed in $\mathcal{P}(H)$
   (`isUpperSet_highSupport`, `mem_highSupport_of_subset`); when $H \in \mathcal{A}$ and
   $\mathcal{A}$ is $r$-wise intersecting ($r \ge 1$), `highSupport H 𝒜` is $(r - 1)$-wise
   intersecting (`isRWiseIntersecting_highSupport`).
2. **Threshold-support exclusion and star collapse**: when $|H| = r$ and `highSupport H 𝒜` has no
   common coordinate in $H$, upward closure and $(r - 1)$-wise intersection force
   $\mathcal{W} = \{H\} \cup \{H \setminus \{h\} \mid h \in H\}$
   (`highSupport_eq_insert_image_erase`). Combining the cross-intersecting tail bound
   $\sum_{h \in H} w_{H \setminus \{h\}} \le r - 1$ with the strict polynomial inequality
   $p^r + (r - 1) p^{r - 1} (1 - p) < p$ for $r \ge 3$ and $p \in (0, 1)$
   (`pow_add_sub_one_mul_pow_mul_one_sub_lt`) rules out equality $\mu(\mathcal{A}) = p$, forcing
   $\mathcal{A} \subseteq \mathcal{S}_j$ for some coordinate $j \in H$
   (`exists_mem_subset_starSet_of_vecBiasedMeasure_sliceProbVec_eq`).

## Main declarations

- `Papers.arxiv_2606_31075.highSupport`, `Papers.arxiv_2606_31075.highSupport_def`,
  `Papers.arxiv_2606_31075.mem_highSupport`, `Papers.arxiv_2606_31075.highSupport_empty`,
  `Papers.arxiv_2606_31075.inter_mem_highSupport`,
  `Papers.arxiv_2606_31075.isUpperSet_highSupport`,
  `Papers.arxiv_2606_31075.mem_highSupport_of_subset`,
  `Papers.arxiv_2606_31075.isRWiseIntersecting_highSupport`,
  `Papers.arxiv_2606_31075.highSupport_eq_insert_image_erase`
- `Papers.arxiv_2606_31075.pow_add_sub_one_mul_pow_mul_one_sub_lt`,
  `Papers.arxiv_2606_31075.exists_mem_subset_starSet_of_vecBiasedMeasure_sliceProbVec_eq`

## Source correspondence

`Tokushige_srwise.tex` (`arXiv:2606.31075v1`, Section 4):
- Lemma 4.1 (`\label{lem:collapse}`, `\eqref{eq:W-rminus1-wise}`,
  `\eqref{eq:threshold-support}`, lines 471–533): `highSupport`, `isUpperSet_highSupport`,
  `isRWiseIntersecting_highSupport`, `highSupport_eq_insert_image_erase`,
  `pow_add_sub_one_mul_pow_mul_one_sub_lt`,
  `exists_mem_subset_starSet_of_vecBiasedMeasure_sliceProbVec_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31075

open scoped Finset

noncomputable section

section CollapseLemma

/-- The high-support family $\mathcal{W} := \{B \subseteq H \mid \mathcal{A}_B \ne \emptyset\}$ of
subsets of $H$ whose tail section in $\mathcal{A}$ is nonempty. -/
def highSupport {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α)
    (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  H.powerset.filter fun B ↦ (tailSection H 𝒜 B).Nonempty

/-- Definitional unfolding of `highSupport`. -/
theorem highSupport_def {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α)
    (𝒜 : Finset (Finset α)) :
    highSupport H 𝒜 = H.powerset.filter fun B ↦ (tailSection H 𝒜 B).Nonempty := by
  rfl

@[simp, grind =]
theorem mem_highSupport {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 : Finset (Finset α)} {B : Finset α} :
    B ∈ highSupport H 𝒜 ↔ B ⊆ H ∧ (tailSection H 𝒜 B).Nonempty := by
  simp [highSupport_def]

@[simp, grind =]
theorem highSupport_empty {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α) :
    highSupport H (∅ : Finset (Finset α)) = ∅ := by
  ext B
  simp

/-- Every member $A \in \mathcal{A}$ projects to a high-coordinate trace $A \cap H$ in
`highSupport H 𝒜`. -/
theorem inter_mem_highSupport {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 : Finset (Finset α)} {A : Finset α} (hA : A ∈ 𝒜) :
    A ∩ H ∈ highSupport H 𝒜 :=
  mem_highSupport.mpr ⟨Finset.inter_subset_right, ⟨_, subtype_notMem_mem_tailSection hA⟩⟩

/-- When $\mathcal{A}$ is upward closed, `highSupport H 𝒜` is upward closed within the power set
$\{B \subseteq \alpha \mid B \subseteq H\}$. -/
theorem isUpperSet_highSupport {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 : Finset (Finset α)} (hup : IsUpperSet (𝒜 : Set (Finset α))) :
    IsUpperSet {B : {S : Finset α // S ⊆ H} | B.1 ∈ highSupport H 𝒜} := by
  intro B B' hBB' hB
  obtain ⟨_, C, hC⟩ := mem_highSupport.mp hB
  exact mem_highSupport.mpr ⟨B'.2, C, tailSection_mono_of_isUpperSet hup hBB' hC⟩

/-- Upward closure of `highSupport` for subsets $B \subseteq B' \subseteq H$ when $\mathcal{A}$ is
upward closed. -/
theorem mem_highSupport_of_subset {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 : Finset (Finset α)} (hup : IsUpperSet (𝒜 : Set (Finset α))) {B B' : Finset α}
    (hBB' : B ⊆ B') (hB'H : B' ⊆ H) (hB : B ∈ highSupport H 𝒜) :
    B' ∈ highSupport H 𝒜 :=
  @isUpperSet_highSupport _ _ _ H 𝒜 hup ⟨B, (mem_highSupport.mp hB).1⟩ ⟨B', hB'H⟩ hBB' hB

/-- If $r \ge 1$, $H \in \mathcal{A}$, and $\mathcal{A}$ is $r$-wise intersecting, then
`highSupport H 𝒜` is $(r - 1)$-wise intersecting. -/
theorem isRWiseIntersecting_highSupport {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 1 ≤ r) {H : Finset α} {𝒜 : Finset (Finset α)} (hH : H ∈ 𝒜)
    (h𝒜 : IsRWiseIntersecting r 𝒜) :
    IsRWiseIntersecting (r - 1) (highSupport H 𝒜) := by
  rw [isRWiseIntersecting_iff]
  intro B hB
  choose C hC using fun k ↦ (mem_highSupport.mp (hB k)).2
  let F : Fin r → Finset α := fun j ↦
    if hj : j.1 < r - 1 then
      B ⟨j.1, hj⟩ ∪ (C ⟨j.1, hj⟩).map (Function.Embedding.subtype _)
    else H
  have hF : ∀ j : Fin r, F j ∈ 𝒜 := fun j ↦ by
    dsimp only [F]
    split_ifs with hj
    · exact mem_tailSection.mp (hC ⟨j.1, hj⟩)
    · exact hH
  obtain ⟨x, hx⟩ := isRWiseIntersecting_iff.mp h𝒜 F hF
  have hxH : x ∈ H := by
    have hLast := hx ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    simpa [F] using hLast
  refine ⟨x, fun k ↦ ?_⟩
  have hxk : x ∈ B k ∪ (C k).map (Function.Embedding.subtype _) := by
    have hk := hx ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le r 1)⟩
    simpa [F, k.2] using hk
  rcases Finset.mem_union.mp hxk with hxB | hxC
  · exact hxB
  · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxC
    exact (y.2 hxH).elim

/-- Threshold-support characterization: if $r \ge 2$, $|H| = r$, $H \in \mathcal{A}$,
$\mathcal{A}$ is upward closed and $r$-wise intersecting, and `highSupport H 𝒜` has no common
element in $H$, then $\mathrm{highSupport}\,H\,\mathcal{A} = \{H\} \cup \{H \setminus \{h\} \mid
h \in H\}$. -/
theorem highSupport_eq_insert_image_erase {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 2 ≤ r) {H : Finset α} (hH_card : #H = r) {𝒜 : Finset (Finset α)} (hH_mem : H ∈ 𝒜)
    (hup : IsUpperSet (𝒜 : Set (Finset α))) (h𝒜 : IsRWiseIntersecting r 𝒜)
    (hno : ¬ ∃ j ∈ H, ∀ B ∈ highSupport H 𝒜, j ∈ B) :
    highSupport H 𝒜 = insert H (H.image fun h ↦ H.erase h) := by
  have hW_int : IsRWiseIntersecting (r - 1) (highSupport H 𝒜) :=
    isRWiseIntersecting_highSupport (Nat.one_le_of_lt hr) hH_mem h𝒜
  have hno' := hno
  push Not at hno'
  choose f hf_mem hf_notMem using fun y : ↥H ↦ hno' y.1 y.2
  have hNoTwoMiss : ∀ {B : Finset α}, B ∈ highSupport H 𝒜 →
      ∀ {h k : α}, h ∈ H → k ∈ H → h ≠ k → h ∉ B → k ∉ B → False := by
    intro B hBW h k hh hk hne hhB hkB
    let S : Finset α := (H.erase h).erase k
    have hk_er : k ∈ H.erase h := Finset.mem_erase.mpr ⟨hne.symm, hk⟩
    have hS_card : #S = r - 2 := by
      have h1 : #(H.erase h) = r - 1 := by rw [Finset.card_erase_of_mem hh, hH_card]
      dsimp only [S]
      rw [Finset.card_erase_of_mem hk_er, h1]
      omega
    have hS_sub : S ⊆ H := (Finset.erase_subset k (H.erase h)).trans (Finset.erase_subset h H)
    let e : ↥S ≃ Fin #S :=
      (Fintype.equivFin ↥S).trans (Equiv.cast (by rw [Fintype.card_coe]))
    let G : Fin (r - 1) → Finset α := fun m ↦
      if hm : m.1 < #S then f ⟨(e.symm ⟨m.1, hm⟩).1, hS_sub (e.symm ⟨m.1, hm⟩).2⟩ else B
    have hG : ∀ m : Fin (r - 1), G m ∈ highSupport H 𝒜 := fun m ↦ by
      dsimp only [G]
      split_ifs with hm
      · exact hf_mem _
      · exact hBW
    obtain ⟨x, hx⟩ := isRWiseIntersecting_iff.mp hW_int G hG
    have hxB : x ∈ B := by
      have hm₀ := hx ⟨#S, by omega⟩
      simpa [G] using hm₀
    have hxH : x ∈ H := (mem_highSupport.mp hBW).1 hxB
    have hxS : x ∈ S := by
      refine Finset.mem_erase.mpr ⟨fun hxk ↦ hkB (hxk ▸ hxB), ?_⟩
      exact Finset.mem_erase.mpr ⟨fun hxh ↦ hhB (hxh ▸ hxB), hxH⟩
    let y : ↥S := ⟨x, hxS⟩
    have hm₁ := hx ⟨(e y).1, (e y).2.trans (by omega)⟩
    have hfy : x ∈ f ⟨x, hxH⟩ := by
      simpa [G, (e y).2, Fin.eta, Equiv.symm_apply_apply] using hm₁
    exact hf_notMem ⟨x, hxH⟩ hfy
  have hErase_mem : ∀ h ∈ H, H.erase h ∈ highSupport H 𝒜 := by
    intro h hh
    refine mem_highSupport_of_subset hup ?_ (Finset.erase_subset h H) (hf_mem ⟨h, hh⟩)
    exact Finset.subset_erase.mpr ⟨(mem_highSupport.mp (hf_mem ⟨h, hh⟩)).1, hf_notMem ⟨h, hh⟩⟩
  have hTop_mem : H ∈ highSupport H 𝒜 :=
    mem_highSupport.mpr ⟨Finset.Subset.rfl, ⟨∅, empty_mem_tailSection.mpr hH_mem⟩⟩
  ext B
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hBW
    by_cases hBH_eq : B = H
    · exact Or.inl hBH_eq
    · right
      have hBH : B ⊆ H := (mem_highSupport.mp hBW).1
      obtain ⟨h, hhH, hhB⟩ := Finset.exists_of_ssubset (hBH.ssubset_of_ne hBH_eq)
      refine ⟨h, hhH, Finset.Subset.antisymm ?_ (Finset.subset_erase.mpr ⟨hBH, hhB⟩)⟩
      intro x hx
      obtain ⟨hxh, hxH⟩ := Finset.mem_erase.mp hx
      by_contra hxB
      exact hNoTwoMiss hBW hhH hxH hxh.symm hhB hxB
  · rintro (rfl | ⟨h, hhH, rfl⟩)
    · exact hTop_mem
    · exact hErase_mem h hhH

/-- Strict polynomial inequality $p^r + (r - 1) p^{r - 1} (1 - p) < p$ for every integer $r \ge 3$
and $p \in (0, 1)$. -/
theorem pow_add_sub_one_mul_pow_mul_one_sub_lt {r : ℕ} (hr : 3 ≤ r) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    p ^ r + (r - 1 : ℝ) * p ^ (r - 1) * (1 - p) < p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  induction r, hr using Nat.le_induction with
  | base =>
    have hDiff : p ^ 3 + ((3 : ℕ) - 1 : ℝ) * p ^ (3 - 1) * (1 - p) - p = -p * (1 - p) ^ 2 := by
      norm_num
      ring
    have hPos : 0 < p * (1 - p) ^ 2 := by positivity
    linarith
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    have hStep :
        p ^ (k + 1) + ((k + 1 : ℕ) - 1 : ℝ) * p ^ (k + 1 - 1) * (1 - p) -
          (p ^ k + (k - 1 : ℝ) * p ^ (k - 1) * (1 - p)) =
          -((k : ℝ) - 1) * p ^ (k - 1) * (1 - p) ^ 2 := by
      have hk_eq : k = k - 1 + 1 := (Nat.sub_add_cancel hk1).symm
      have hk_add : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hk_add]
      conv_lhs =>
        rw [hk_eq, pow_succ p (k - 1 + 1), pow_succ p (k - 1)]
      push_cast [← hk_eq]
      ring
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      linarith
    have hNonneg : 0 ≤ ((k : ℝ) - 1) * p ^ (k - 1) * (1 - p) ^ 2 := by positivity
    linarith

private lemma vecBiasedMeasure_sliceProbVec_eq_sum_highSupport {α : Type*} [Fintype α]
    [DecidableEq α] (H : Finset α) (pHigh : ℝ) (pTail : α → ℝ) (𝒜 : Finset (Finset α)) :
    vecBiasedMeasure (sliceProbVec H pHigh pTail) 𝒜 =
      ∑ B ∈ highSupport H 𝒜, pHigh ^ #B * (1 - pHigh) ^ (#H - #B) * tailWeight H pTail 𝒜 B := by
  rw [vecBiasedMeasure_sliceProbVec, highSupport_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  split_ifs with hne
  · rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [tailWeight_eq_zero_of_tailSection_eq_empty pTail hne, mul_zero]

private lemma sum_tailWeight_erase_le_sub_one {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 2 ≤ r) {H : Finset α} (hH_card : #H = r) {pTail : α → ℝ}
    (hp0 : ∀ i ∉ H, 0 ≤ pTail i) (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    ∑ h ∈ H, tailWeight H pTail 𝒜 (H.erase h) ≤ (r : ℝ) - 1 := by
  let e : ↥H ≃ Fin r :=
    (Fintype.equivFin ↥H).trans (Equiv.cast (by rw [Fintype.card_coe, hH_card]))
  let B : Fin r → Finset α := fun k ↦ H.erase (e.symm k).1
  have hBH : ∀ k, B k ⊆ H := fun k ↦ Finset.erase_subset _ H
  have hDisj : ¬ ∃ x : α, ∀ k : Fin r, x ∈ B k := by
    rintro ⟨x, hx⟩
    have hxH : x ∈ H := hBH ⟨0, by omega⟩ (hx ⟨0, by omega⟩)
    let k₀ : Fin r := e ⟨x, hxH⟩
    have hxk₀ : x ∈ H.erase x := by
      simpa [B, k₀, Equiv.symm_apply_apply] using hx k₀
    exact Finset.notMem_erase x H hxk₀
  have hSum := sum_tailWeight_le_sub_one_of_not_exists_mem hr hp0 hpr h𝒜 hBH hDisj
  have hReindex :
      (∑ h ∈ H, tailWeight H pTail 𝒜 (H.erase h)) =
        ∑ k : Fin r, tailWeight H pTail 𝒜 (B k) := by
    rw [← Finset.sum_coe_sort H]
    exact (e.symm.sum_comp fun y : ↥H ↦ tailWeight H pTail 𝒜 (H.erase y.1)).symm
  exact hReindex.trans_le hSum

/-- **Collapse lemma**: if $r \ge 3$, $|H| \le r$, $(r - 1) / r < p_{\mathrm{high}} < 1$, every
tail coordinate $i \notin H$ satisfies $0 < p_{\mathrm{tail}}(i) \le (r - 1) / r$, and
$\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is an upward-closed $r$-wise intersecting family with
$\mu(\mathcal{A}) = p_{\mathrm{high}}$ under `sliceProbVec H pHigh pTail`, then
$\mathcal{A} \subseteq \mathcal{S}_j$ for some coordinate $j \in H$. -/
theorem exists_mem_subset_starSet_of_vecBiasedMeasure_sliceProbVec_eq {α : Type*} [Fintype α]
    [DecidableEq α] {r : ℕ} (hr : 3 ≤ r) {H : Finset α} (hH : #H ≤ r) {pHigh : ℝ}
    (hp_gt : (r - 1 : ℝ) / r < pHigh) (hp_lt : pHigh < 1) {pTail : α → ℝ}
    (hp0 : ∀ i ∉ H, 0 < pTail i) (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset α)} (hup : IsUpperSet (𝒜 : Set (Finset α))) (h𝒜 : IsRWiseIntersecting r 𝒜)
    (heq : vecBiasedMeasure (sliceProbVec H pHigh pTail) 𝒜 = pHigh) :
    ∃ j ∈ H, 𝒜 ⊆ starSet j := by
  have hr2 : 2 ≤ r := Nat.le_of_succ_le hr
  have hr1 : 1 ≤ r := Nat.one_le_of_lt hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  have hp_pos : 0 < pHigh :=
    lt_trans (div_pos (by have : (3 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr; linarith) hr_pos)
      hp_gt
  have hTopUniv : tailSection H 𝒜 H = Finset.univ :=
    tailSection_top_eq_univ_of_vecBiasedMeasure_sliceProbVec_eq hr2 hH hp_gt hp_lt hp0 hpr h𝒜 heq
  have hH_mem : H ∈ 𝒜 := mem_of_tailSection_eq_univ hTopUniv
  have hH_ne : H.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun hEmp ↦ ?_
    exact empty_notMem_of_isRWiseIntersecting hr1 h𝒜 (hEmp ▸ hH_mem)
  have hCommon : ∃ j ∈ H, ∀ B ∈ highSupport H 𝒜, j ∈ B := by
    by_contra hno
    rcases Nat.eq_or_lt_of_le hH with hH_eq | hH_lt
    · have hW_eq := highSupport_eq_insert_image_erase hr2 hH_eq hH_mem hup h𝒜 hno
      have hwH : tailWeight H pTail 𝒜 H = 1 :=
        (tailWeight_top_eq_one_iff_tailSection_top_eq_univ hr2 hp0 hpr 𝒜).mpr hTopUniv
      have hNotInImg : H ∉ H.image (fun h ↦ H.erase h) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro h hhH hEq
        have hCard := congrArg Finset.card hEq
        rw [Finset.card_erase_of_mem hhH] at hCard
        have : 1 ≤ #H := Finset.card_pos.mpr ⟨h, hhH⟩
        omega
      have hInj : Set.InjOn (fun h ↦ H.erase h) (H : Set α) := by
        intro h₁ hh₁ h₂ hh₂ hEq
        dsimp only at hEq
        by_contra hne
        have hh₁_mem : h₁ ∈ H.erase h₂ := Finset.mem_erase.mpr ⟨hne, hh₁⟩
        rw [← hEq] at hh₁_mem
        exact Finset.notMem_erase h₁ H hh₁_mem
      have hMeasureEq :
          vecBiasedMeasure (sliceProbVec H pHigh pTail) 𝒜 =
            pHigh ^ r +
              pHigh ^ (r - 1) * (1 - pHigh) *
                ∑ h ∈ H, tailWeight H pTail 𝒜 (H.erase h) := by
        rw [vecBiasedMeasure_sliceProbVec_eq_sum_highSupport, hW_eq,
          Finset.sum_insert hNotInImg, Finset.sum_image hInj]
        simp only [hH_eq, Nat.sub_self, pow_zero, mul_one, hwH]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h hhH ↦ ?_
        have hCardEr : #(H.erase h) = r - 1 := by
          rw [Finset.card_erase_of_mem hhH, hH_eq]
        rw [hCardEr, show r - (r - 1) = 1 by omega, pow_one]
      have hSumErase : ∑ h ∈ H, tailWeight H pTail 𝒜 (H.erase h) ≤ (r : ℝ) - 1 :=
        sum_tailWeight_erase_le_sub_one hr2 hH_eq (fun i hi ↦ (hp0 i hi).le) hpr h𝒜
      have hFactor_nn : 0 ≤ pHigh ^ (r - 1) * (1 - pHigh) := by
        have hq : 0 < 1 - pHigh := sub_pos.mpr hp_lt
        positivity
      have hUpper :
          vecBiasedMeasure (sliceProbVec H pHigh pTail) 𝒜 ≤
            pHigh ^ r + (r - 1 : ℝ) * pHigh ^ (r - 1) * (1 - pHigh) := by
        have hMul := mul_le_mul_of_nonneg_left hSumErase hFactor_nn
        rw [hMeasureEq]
        linarith
      have hStrict := pow_add_sub_one_mul_pow_mul_one_sub_lt hr hp_pos hp_lt
      linarith
    · have hH_le : #H ≤ r - 1 := Nat.le_sub_one_of_lt hH_lt
      have hW_int : IsRWiseIntersecting (r - 1) (highSupport H 𝒜) :=
        isRWiseIntersecting_highSupport hr1 hH_mem h𝒜
      push Not at hno
      obtain ⟨h₀, hh₀⟩ := hH_ne
      choose f hf_mem hf_notMem using fun y : ↥H ↦ hno y.1 y.2
      let e : ↥H ≃ Fin #H :=
        (Fintype.equivFin ↥H).trans (Equiv.cast (by rw [Fintype.card_coe]))
      let B : Fin (r - 1) → Finset α := fun k ↦
        if hk : k.1 < #H then f (e.symm ⟨k.1, hk⟩) else f ⟨h₀, hh₀⟩
      have hB : ∀ k : Fin (r - 1), B k ∈ highSupport H 𝒜 := fun k ↦ by
        dsimp only [B]
        split_ifs <;> exact hf_mem _
      obtain ⟨x, hx⟩ := isRWiseIntersecting_iff.mp hW_int B hB
      have hxH : x ∈ H :=
        (mem_highSupport.mp (hB ⟨0, by omega⟩)).1 (hx ⟨0, by omega⟩)
      let y : ↥H := ⟨x, hxH⟩
      have hk₀ := hx ⟨(e y).1, (e y).2.trans_le hH_le⟩
      have hfy : x ∈ f y := by
        simpa [B, (e y).2, Fin.eta, Equiv.symm_apply_apply] using hk₀
      exact hf_notMem y hfy
  obtain ⟨j, hjH, hjW⟩ := hCommon
  exact ⟨j, hjH, subset_starSet_iff.mpr fun A hA ↦
    (Finset.mem_inter.mp (hjW (A ∩ H) (inter_mem_highSupport hA))).1⟩

end CollapseLemma

end

end Papers.arxiv_2606_31075
