module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "On facet gaps of
   order and chain polytopes", arXiv:2608.19989 (v1), https://arxiv.org/abs/2608.19989v1.
   Original paper copyright (c) 2026 Ghislain Fourier, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19989.SmallGaps

/-!
# Disjoint Sums and Concrete Gap-Two Poset Realizations
Formalizes additivity of `Papers.arxiv_2608_19989.posetFacetGap` under disjoint sum `P ⊕ Q`
and constructs both compact minimal realizations and exact Figure 2 realizations of every
$\mathrm{gap}(P) = 2$ star configuration in Corollary 3.1(iii)
(Section 3 of Ghislain Fourier, *On facet gaps of order and chain polytopes*,
`arXiv:2608.19989v1`), in `namespace Papers.arxiv_2608_19989`.
## Main declarations
- `downMaxChainCount_inl`, `downMaxChainCount_inr`, `upCoverCount_inl`, `upCoverCount_inr`,
  `posetFacetGap_sum`: invariants and additivity on `P ⊕ Q`.
- `Gap2IncomparablePoset`, `Gap2ComparablePoset`, `Gap2WeightTwo32Poset`: compact minimal
  realizations of incomparable `(2, 2)` stars, comparable `(2, 2)` stars, and `(3, 2)`/`(2, 3)`.
- `Gap2TikzLeftComponent`, `Gap2TikzIncomparablePoset`, `Gap2TikzComparablePoset`,
  `Gap2TikzWeightTwo32Poset`, `downCoverCount_q_gap2TikzWeightTwo32Poset`: exact Figure 2 TikZ
  realizations (`14`, `11`, and `9` vertices, plus the `(2, 3)` dual), including $d(q) = 3$ vs.
  $\ell(q) = 1$.
## Source correspondence
From `main__1_.tex` (`arXiv:2608.19989v1`), Section 3
(`\label{cor:smallgap}`, lines 287–385).
## Formalization Notes
None. -/

public section

namespace Papers.arxiv_2608_19989
open Order Set Finset

section DisjointPosetSum
private def sumCommOrderIso (P Q : Type*) [LE P] [LE Q] : P ⊕ Q ≃o Q ⊕ P where
  toEquiv := Equiv.sumComm P Q; map_rel_iff' := @fun a b ↦ by cases a <;> cases b <;> simp
private lemma downMaxChainCount_congr {A B : Type*} [PartialOrder A] [Finite A]
    [PartialOrder B] [Finite B] (e : A ≃o B) (a : A) :
    downMaxChainCount B (e a) = downMaxChainCount A a := by
  rw [downMaxChainCount_eq_card_maxChain_Iic, downMaxChainCount_eq_card_maxChain_Iic]
  exact (card_maxChain_eq_of_orderIso (α := {x : A // x ≤ a}) (β := {y : B // y ≤ e a})
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, e.map_rel_iff.mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using e.symm.map_rel_iff.mpr hy⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_rel_iff' := e.map_rel_iff }).symm
private lemma upCoverCount_congr {A B : Type*} [PartialOrder A] [PartialOrder B]
    (e : A ≃o B) (a : A) : upCoverCount B (e a) = upCoverCount A a := by
  have hmax : IsMax (e a) ↔ IsMax a :=
    ⟨fun h u hu ↦ e.map_rel_iff.mp (h (e.map_rel_iff.mpr hu)), fun h w hw ↦ by
      obtain ⟨u, rfl⟩ := e.surjective w; exact e.map_rel_iff.mpr (h (e.map_rel_iff.mp hw))⟩
  by_cases hm : IsMax a
  · rw [upCoverCount_eq_one_of_isMax (hmax.mpr hm), upCoverCount_eq_one_of_isMax hm]
  · rw [upCoverCount_eq_card_covBy_of_not_isMax (mt hmax.mp hm),
      upCoverCount_eq_card_covBy_of_not_isMax hm]
    refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun z ↦
      ⟨fun h ↦ ⟨e.lt_iff_lt.mpr h.1, fun w h1 h2 ↦ by
        obtain ⟨u, rfl⟩ := e.surjective w; exact h.2 (e.lt_iff_lt.mp h1) (e.lt_iff_lt.mp h2)⟩,
       fun h ↦ ⟨e.lt_iff_lt.mp h.1, fun u h1 h2 ↦
        h.2 (e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩⟩)).symm
/-- In a disjoint sum `P ⊕ Q` of finite posets, `d(Sum.inl p) = d(p)`. -/
theorem downMaxChainCount_inl {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] (p : P) :
    downMaxChainCount (P ⊕ Q) (Sum.inl p) = downMaxChainCount P p := by
  rw [downMaxChainCount_eq_card_maxChain_Iic, downMaxChainCount_eq_card_maxChain_Iic]
  exact card_maxChain_eq_of_orderIso (α := {z : P ⊕ Q // z ≤ Sum.inl p}) (β := {x : P // x ≤ p})
    { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | _root_.Sum.inl x, hx => ⟨x, Sum.inl_le_inl_iff.mp hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨_root_.Sum.inl x, Sum.inl_le_inl_iff.mpr hx⟩
      left_inv := fun ⟨z, hz⟩ ↦ by rcases z with x | y; exacts [rfl, (Sum.not_inr_le_inl hz).elim]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
        exacts [Sum.inl_le_inl_iff (α := P) (β := Q).symm, (Sum.not_inr_le_inl hb).elim,
          (Sum.not_inr_le_inl ha).elim, (Sum.not_inr_le_inl ha).elim] }
/-- In a disjoint sum `P ⊕ Q` of finite posets, `d(Sum.inr q) = d(q)`. -/
theorem downMaxChainCount_inr {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] (q : Q) :
    downMaxChainCount (P ⊕ Q) (Sum.inr q) = downMaxChainCount Q q :=
  (downMaxChainCount_congr (sumCommOrderIso P Q) (Sum.inr q)).symm.trans
    (downMaxChainCount_inl (P := Q) (Q := P) q)
private lemma inl_covBy_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q] {p : P} {z : P ⊕ Q} :
    Sum.inl p ⋖ z ↔ ∃ x : P, z = Sum.inl x ∧ p ⋖ x := by
  rcases z with x | y
  · refine ⟨fun h ↦ ⟨x, rfl, Sum.inl_lt_inl_iff.mp h.lt, fun c hpc hcx ↦
      h.2 (c := Sum.inl c) (Sum.inl_lt_inl_iff.mpr hpc) (Sum.inl_lt_inl_iff.mpr hcx)⟩,
      fun ⟨_, hEq, hpx⟩ ↦ ?_⟩
    cases Sum.inl.inj hEq
    refine ⟨Sum.inl_lt_inl_iff.mpr hpx.lt, fun w hpw hwx ↦ ?_⟩; rcases w with c | c
    exacts [hpx.2 (Sum.inl_lt_inl_iff.mp hpw) (Sum.inl_lt_inl_iff.mp hwx), Sum.not_inl_lt_inr hpw]
  · exact ⟨fun h ↦ (Sum.not_inl_lt_inr h.lt).elim, by rintro ⟨_, h, _⟩; cases h⟩
/-- In a disjoint sum `P ⊕ Q` of posets, `r(Sum.inl p) = r(p)`. -/
theorem upCoverCount_inl {P Q : Type*} [PartialOrder P] [PartialOrder Q] (p : P) :
    upCoverCount (P ⊕ Q) (Sum.inl p) = upCoverCount P p := by
  have hmax : IsMax (Sum.inl p : P ⊕ Q) ↔ IsMax p :=
    ⟨fun h x hpx ↦ Sum.inl_le_inl_iff.mp (h (Sum.inl_le_inl_iff.mpr hpx)), fun h z hpz ↦ by
      rcases z with x | y; exacts [Sum.inl_le_inl_iff.mpr (h (Sum.inl_le_inl_iff.mp hpz)),
        (Sum.not_inl_le_inr hpz).elim]⟩
  by_cases hp : IsMax p
  · rw [upCoverCount_eq_one_of_isMax (hmax.mpr hp), upCoverCount_eq_one_of_isMax hp]
  · rw [upCoverCount_eq_card_covBy_of_not_isMax (mt hmax.mp hp),
      upCoverCount_eq_card_covBy_of_not_isMax hp]
    exact Nat.card_congr
      { toFun := fun ⟨z, hz⟩ ↦ ⟨(inl_covBy_iff.mp hz).choose, (inl_covBy_iff.mp hz).choose_spec.2⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨Sum.inl x, inl_covBy_iff.mpr ⟨x, rfl, hx⟩⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (inl_covBy_iff.mp hz).choose_spec.1.symm
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| Sum.inl.inj
          (inl_covBy_iff.mp (inl_covBy_iff.mpr ⟨x, rfl, hx⟩)).choose_spec.1.symm }
/-- In a disjoint sum `P ⊕ Q` of posets, `r(Sum.inr q) = r(q)`. -/
theorem upCoverCount_inr {P Q : Type*} [PartialOrder P] [PartialOrder Q] (q : Q) :
    upCoverCount (P ⊕ Q) (Sum.inr q) = upCoverCount Q q :=
  (upCoverCount_congr (sumCommOrderIso P Q) (Sum.inr q)).symm.trans
    (upCoverCount_inl (P := Q) (Q := P) q)
/-- Additivity of `posetFacetGap` under disjoint sum of finite posets. -/
theorem posetFacetGap_sum (P Q : Type*) [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] : posetFacetGap (P ⊕ Q) = posetFacetGap P + posetFacetGap Q := by
  rw [posetFacetGap_eq_sum (P ⊕ Q), posetFacetGap_eq_sum P, posetFacetGap_eq_sum Q,
    Fintype.sum_sum_type]
  simp only [downMaxChainCount_inl, downMaxChainCount_inr, upCoverCount_inl, upCoverCount_inr]
end DisjointPosetSum

section Gap2Helpers
private instance instDecidableCovByFinite {Q : Type*} [PartialOrder Q] [Fintype Q]
    [DecidableLE Q] : DecidableRel (· ⋖ · : Q → Q → Prop) :=
  fun x y ↦ decidable_of_iff
    ((x ≤ y ∧ ¬ y ≤ x) ∧ ∀ z : Q, ¬ ((x ≤ z ∧ ¬ z ≤ x) ∧ (z ≤ y ∧ ¬ y ≤ z)))
    (by simp [CovBy, lt_iff_le_not_ge, not_and])
private lemma downMaxChainCount_eq_of_covBy_isMin_card {Q : Type*} [PartialOrder Q] [Fintype Q]
    [DecidableRel (· ⋖ · : Q → Q → Prop)] {x y₀ : Q} {k : ℕ} (hyx : y₀ ≤ x) (hnle : ¬ x ≤ y₀)
    (hmin : ∀ w : Q, w ⋖ x → ∀ y : Q, y ≤ w → w ≤ y)
    (hk : (Finset.univ.filter (· ⋖ x)).card = k) : downMaxChainCount Q x = k := by
  rw [downMaxChainCount_covBy_sum (fun h ↦ hnle (h hyx)), ← hk, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun w hw ↦
    downMaxChainCount_eq_one_of_isMin (hmin w (Finset.mem_filter.mp hw).2)
private lemma downMaxChainCount_step {Q : Type*} [PartialOrder Q] [Finite Q] {q x : Q}
    (h : q ⋖ x ∧ ∀ r : Q, r ⋖ x → r = q) : downMaxChainCount Q x = downMaxChainCount Q q := by
  classical
  have := Fintype.ofFinite Q
  have hfilt : Finset.univ.filter (· ⋖ x) = {q} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨h.2 r, (· ▸ h.1)⟩
  rw [downMaxChainCount_covBy_sum (fun hm ↦ h.1.lt.not_ge (hm h.1.le)), hfilt,
    Finset.sum_singleton]
private lemma downMaxChainCount_step2 {Q : Type*} [PartialOrder Q] [Finite Q] {a b c : Q}
    (h1 : a ⋖ b ∧ ∀ r : Q, r ⋖ b → r = a) (h2 : b ⋖ c ∧ ∀ r : Q, r ⋖ c → r = b) :
    downMaxChainCount Q c = downMaxChainCount Q a :=
  (downMaxChainCount_step h2).trans (downMaxChainCount_step h1)
private lemma downMaxChainCount_toDual_step {Q : Type*} [PartialOrder Q] [Finite Q] {x q : Q}
    (h : x ⋖ q ∧ ∀ r : Q, x ⋖ r → r = q) :
    downMaxChainCount Qᵒᵈ (OrderDual.toDual x) = downMaxChainCount Qᵒᵈ (OrderDual.toDual q) := by
  refine downMaxChainCount_step ⟨toDual_covBy_toDual_iff.mpr h.1, fun z hz ↦ ?_⟩
  obtain ⟨r, rfl⟩ := OrderDual.toDual.surjective z
  exact congrArg OrderDual.toDual (h.2 r (toDual_covBy_toDual_iff.mp hz))
private lemma upCoverCount_eq_card_of_lt {Q : Type*} [PartialOrder Q] [Fintype Q]
    [DecidableRel (· ⋖ · : Q → Q → Prop)] {x y : Q} {k : ℕ} (hxy : x < y)
    (hk : (Finset.univ.filter (x ⋖ ·)).card = k) : upCoverCount Q x = k := by
  rw [upCoverCount_eq_card_covBy_of_not_isMax (fun h ↦ hxy.not_ge (h hxy.le)),
    Nat.card_eq_fintype_card, Fintype.card_subtype, hk]
private lemma starType_orderDual_of_covBy_pair {Q : Type*} [PartialOrder Q] [Fintype Q]
    [DecidableEq Q] [DecidableRel (· ⋖ · : Q → Q → Prop)] {q u v : Q} (hqu : q < u)
    (hne : u ≠ v) (hfilt : Finset.univ.filter (q ⋖ ·) = {u, v})
    (hu : ∀ y : Q, u ≤ y → y ≤ u) (hv : ∀ y : Q, v ≤ y → y ≤ v) :
    downMaxChainCount Qᵒᵈ (OrderDual.toDual q) = 2 := by
  classical
  refine downMaxChainCount_eq_of_covBy_isMin_card (y₀ := OrderDual.toDual u) hqu.le hqu.not_ge
    (fun z hz ↦ ?_) ?_
  · obtain ⟨w, rfl⟩ := OrderDual.toDual.surjective z
    rcases (by simpa [hfilt] using (Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, toDual_covBy_toDual_iff.mp hz⟩ : w ∈ Finset.univ.filter (q ⋖ ·)) :
      w = u ∨ w = v) with rfl | rfl <;> exact isMin_toDual_iff.mpr ‹_›
  · have hfilt' : Finset.univ.filter (· ⋖ OrderDual.toDual q) =
        {OrderDual.toDual u, OrderDual.toDual v} := by
      ext z; obtain ⟨w, rfl⟩ := OrderDual.toDual.surjective z
      simpa [toDual_covBy_toDual_iff, OrderDual.toDual.injective.eq_iff] using
        Finset.ext_iff.mp hfilt w
    rw [hfilt', Finset.card_pair (OrderDual.toDual.injective.ne hne)]
private lemma upCoverCount_toDual_eq_card {Q : Type*} [PartialOrder Q] [Fintype Q]
    [DecidableRel (· ⋖ · : Q → Q → Prop)] {x : Q} {k : ℕ} (hx : ¬ IsMin x)
    (hk : (Finset.univ.filter (· ⋖ x)).card = k) :
    upCoverCount Qᵒᵈ (OrderDual.toDual x) = k := by
  rw [← downCoverCount_eq_upCoverCount_orderDual, downCoverCount_def, ← hk,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr <| Equiv.ofBijective
    (α := {y : Q // y ⋖ x}) (β := {z : WithBotTop Q // z ⋖ x})
    (fun ⟨y, hy⟩ ↦ ⟨(y : WithBotTop Q), coe_covBy_coe_withBotTop_iff.mpr hy⟩)
    ⟨fun _ _ h ↦ Subtype.ext (WithBotTop.coe_inj.mp (Subtype.mk.inj h)), fun ⟨z, hz⟩ ↦ ?_⟩).symm
  rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨y, rfl⟩
  exacts [(hx (bot_covBy_coe_withBotTop_iff.mp hz)).elim, (not_top_covBy_withBotTop _ hz).elim,
    ⟨⟨y, coe_covBy_coe_withBotTop_iff.mp hz⟩, rfl⟩]
private lemma starElements_eq_of_decide {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel (· ⋖ · : P → P → Prop)] {S : Finset P}
    (hS : ∀ x ∈ S, 2 ≤ downMaxChainCount P x ∧ 2 ≤ upCoverCount P x)
    (hnot : ∀ x : P, x ∉ S → (∀ y : P, y ≤ x → x ≤ y) ∨
      (Finset.univ.filter (x ⋖ ·)).card ≤ 1) : starElements P = S := by
  ext x; rw [mem_starElements]
  refine ⟨fun hx ↦ by_contra fun hxS ↦ ?_, fun hx ↦ isStarElement_iff.mpr (hS x hx)⟩
  rcases hnot x hxS with hmin | hup
  · rw [isStarElement_iff, downMaxChainCount_eq_one_of_isMin hmin] at hx; omega
  · by_cases hm : IsMax x
    · rw [isStarElement_iff, upCoverCount_eq_one_of_isMax hm] at hx; omega
    · rw [isStarElement_iff, upCoverCount_eq_card_covBy_of_not_isMax hm, Nat.card_eq_fintype_card,
        Fintype.card_subtype] at hx; omega
private lemma starElements_eq_singleton_of_decide {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel (· ⋖ · : P → P → Prop)] {q : P}
    (hq : 2 ≤ downMaxChainCount P q ∧ 2 ≤ upCoverCount P q)
    (hnot : ∀ x : P, x ≠ q → (∀ y : P, y ≤ x → x ≤ y) ∨
      (Finset.univ.filter (x ⋖ ·)).card ≤ 1) : starElements P = {q} :=
  starElements_eq_of_decide (fun _ hx ↦ Finset.mem_singleton.mp hx ▸ hq)
    fun x hx ↦ hnot x (by simpa using hx)
private lemma starElements_eq_pair_of_decide {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ⋖ · : P → P → Prop)] {q₁ q₂ : P}
    (h : (downMaxChainCount P q₁, upCoverCount P q₁) = (2, 2) ∧
      (downMaxChainCount P q₂, upCoverCount P q₂) = (2, 2))
    (hnot : ∀ x : P, x ∉ ({q₁, q₂} : Finset P) → (∀ y : P, y ≤ x → x ≤ y) ∨
      (Finset.univ.filter (x ⋖ ·)).card ≤ 1) : starElements P = {q₁, q₂} :=
  starElements_eq_of_decide (fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [(Prod.mk.inj h.1).1, (Prod.mk.inj h.1).2]; omega
    · rw [Finset.mem_singleton.mp hx, (Prod.mk.inj h.2).1, (Prod.mk.inj h.2).2]; omega) hnot
private lemma starElements_eq_singleton_of_gap_two_type23 {P : Type*} [PartialOrder P]
    [Fintype P] (hgap : posetFacetGap P = 2) {q : P}
    (h : downMaxChainCount P q = 2 ∧ upCoverCount P q = 3) : starElements P = {q} := by
  have hq : IsStarElement P q := by rw [isStarElement_iff, h.1, h.2]; omega
  rcases (posetFacetGap_eq_two_iff P).mp hgap with ⟨_, hall⟩ | ⟨q₀, hS, _⟩
  · exfalso; have := (hall q (mem_starElements.mpr hq)).2; omega
  · exact (Finset.mem_singleton.mp (hS ▸ mem_starElements.mpr hq)) ▸ hS
private lemma starElements_sum_singleton {A : Type*} [PartialOrder A] [Fintype A]
    [DecidableEq A] {q : A} (hS : starElements A = {q}) :
    starElements (A ⊕ A) = {Sum.inl q, Sum.inr q} := by
  ext z; rcases z with p | p
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false,
      mem_starElements, isStarElement_iff, downMaxChainCount_inl, upCoverCount_inl]
    rw [← isStarElement_iff, ← mem_starElements, hS, Finset.mem_singleton]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or,
      mem_starElements, isStarElement_iff, downMaxChainCount_inr, upCoverCount_inr]
    rw [← isStarElement_iff, ← mem_starElements, hS, Finset.mem_singleton]
private lemma starType_sum_self {A : Type*} [PartialOrder A] [Finite A] {q : A}
    (h : (downMaxChainCount A q, upCoverCount A q) = (2, 2)) :
    (downMaxChainCount (A ⊕ A) (Sum.inl q), upCoverCount (A ⊕ A) (Sum.inl q)) = (2, 2) ∧
    (downMaxChainCount (A ⊕ A) (Sum.inr q), upCoverCount (A ⊕ A) (Sum.inr q)) = (2, 2) := by
  simp only [downMaxChainCount_inl, downMaxChainCount_inr, upCoverCount_inl, upCoverCount_inr,
    Prod.mk.injEq]; exact ⟨Prod.mk.inj h, Prod.mk.inj h⟩
private lemma posetFacetGap_of_pair_type22 {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {q₁ q₂ : P} (hne : q₁ ≠ q₂) (hS : starElements P = {q₁, q₂})
    (h : (downMaxChainCount P q₁, upCoverCount P q₁) = (2, 2) ∧
      (downMaxChainCount P q₂, upCoverCount P q₂) = (2, 2)) : posetFacetGap P = 2 := by
  rw [posetFacetGap_eq_sum_starElements, hS, Finset.sum_pair hne, starWeight_def, starWeight_def,
    (Prod.mk.inj h.1).1, (Prod.mk.inj h.1).2, (Prod.mk.inj h.2).1, (Prod.mk.inj h.2).2]; norm_num
private lemma posetFacetGap_of_singleton_type32 {P : Type*} [PartialOrder P] [Fintype P] {q : P}
    (hS : starElements P = {q}) (hty : downMaxChainCount P q = 3 ∧ upCoverCount P q = 2) :
    posetFacetGap P = 2 := by
  rw [posetFacetGap_eq_sum_starElements, hS, Finset.sum_singleton, starWeight_def, hty.1, hty.2]
  norm_num
end Gap2Helpers

/-! ### Part 2: Compact Minimal Gap-Two Realizations -/
section MinimalGap2Realizations
/-- Ten-element disjoint union `PosetX ⊕ PosetX` realizing two incomparable simple stars. -/
abbrev Gap2IncomparablePoset : Type := PosetX ⊕ PosetX
/-- `Gap2IncomparablePoset` has `10` elements. -/
theorem card_gap2IncomparablePoset : Fintype.card Gap2IncomparablePoset = 10 := by
  rw [Fintype.card_sum, PosetX.card_eq_five]
/-- `Gap2IncomparablePoset` has facet gap `2`. -/
theorem posetFacetGap_gap2IncomparablePoset : posetFacetGap Gap2IncomparablePoset = 2 := by
  rw [posetFacetGap_sum, posetFacetGap_posetX]; norm_num
/-- Star elements of `Gap2IncomparablePoset` are `Sum.inl PosetX.c` and `Sum.inr PosetX.c`. -/
theorem starElements_gap2IncomparablePoset :
    starElements Gap2IncomparablePoset = {Sum.inl PosetX.c, Sum.inr PosetX.c} :=
  starElements_sum_singleton starElements_posetX
/-- The two star elements of `Gap2IncomparablePoset` are incomparable. -/
theorem incomparable_stars_gap2IncomparablePoset :
    ¬ ((Sum.inl PosetX.c : Gap2IncomparablePoset) ≤ Sum.inr PosetX.c) ∧
      ¬ ((Sum.inr PosetX.c : Gap2IncomparablePoset) ≤ Sum.inl PosetX.c) :=
  ⟨Sum.not_inl_le_inr, Sum.not_inr_le_inl⟩
/-- Both star elements of `Gap2IncomparablePoset` have local type `(2, 2)`. -/
theorem starType_gap2IncomparablePoset :
    (downMaxChainCount Gap2IncomparablePoset (Sum.inl PosetX.c),
      upCoverCount Gap2IncomparablePoset (Sum.inl PosetX.c)) = (2, 2) ∧
    (downMaxChainCount Gap2IncomparablePoset (Sum.inr PosetX.c),
      upCoverCount Gap2IncomparablePoset (Sum.inr PosetX.c)) = (2, 2) := by
  refine starType_sum_self ?_
  obtain ⟨q, hS, hd, hr⟩ := (posetFacetGap_eq_one_iff PosetX).mp posetFacetGap_posetX
  exact (Finset.mem_singleton.mp (starElements_posetX ▸ hS ▸ Finset.mem_singleton_self q)) ▸
    Prod.ext hd hr
/-- Seven-element poset with comparable simple star elements `q₁ < q₂`: minimal elements `a, b`
below `q₁`, maximal side branch `s` above `q₁`, and maximal elements `u, v` above `q₂`. -/
inductive Gap2ComparablePoset : Type | a | b | q₁ | s | q₂ | u | v deriving DecidableEq
namespace Gap2ComparablePoset
/-- Coordinate map into $\mathbb{N}^4$ inducing the partial order on `Gap2ComparablePoset`. -/
def code : Gap2ComparablePoset → ℕ × ℕ × ℕ × ℕ
  | .a => (1, 0, 0, 0) | .b => (0, 1, 0, 0) | .q₁ => (1, 1, 0, 0) | .s => (1, 1, 1, 0)
  | .q₂ => (1, 1, 0, 1) | .u => (2, 1, 0, 1) | .v => (1, 2, 0, 1)
instance instFintype : Fintype Gap2ComparablePoset where
  elems := {.a, .b, .q₁, .s, .q₂, .u, .v}; complete x := by cases x <;> simp
instance instPartialOrder : PartialOrder Gap2ComparablePoset := PartialOrder.lift code (by decide)
instance instDecidableLE : DecidableLE Gap2ComparablePoset :=
  fun x y ↦ inferInstanceAs (Decidable (code x ≤ code y))
end Gap2ComparablePoset
/-- `Gap2ComparablePoset` has `7` elements. -/
theorem card_gap2ComparablePoset : Fintype.card Gap2ComparablePoset = 7 := by decide
/-- In `Gap2ComparablePoset`, the lower star `q₁` satisfies `q₁ < q₂`. -/
theorem q₁_lt_q₂_gap2ComparablePoset : Gap2ComparablePoset.q₁ < Gap2ComparablePoset.q₂ :=
  lt_iff_le_not_ge.mpr (by decide)
/-- Both star elements `q₁` and `q₂` of `Gap2ComparablePoset` have local type `(2, 2)`. -/
theorem starType_gap2ComparablePoset :
    (downMaxChainCount Gap2ComparablePoset .q₁, upCoverCount Gap2ComparablePoset .q₁) = (2, 2) ∧
    (downMaxChainCount Gap2ComparablePoset .q₂,
      upCoverCount Gap2ComparablePoset .q₂) = (2, 2) := by
  have hdq₁ := downMaxChainCount_eq_of_covBy_isMin_card (x := Gap2ComparablePoset.q₁) (y₀ := .a)
    (k := 2) (by decide) (by decide) (by decide) (by decide)
  have hdq₂ := (downMaxChainCount_step (x := Gap2ComparablePoset.q₂) (q := .q₁) (by decide)).trans
    hdq₁
  exact ⟨Prod.ext hdq₁ (upCoverCount_eq_card_of_lt (y := .s) (lt_iff_le_not_ge.mpr (by decide))
      (by decide)),
    Prod.ext hdq₂ (upCoverCount_eq_card_of_lt (y := .u) (lt_iff_le_not_ge.mpr (by decide))
      (by decide))⟩
/-- The star elements of `Gap2ComparablePoset` are `{q₁, q₂}`. -/
theorem starElements_gap2ComparablePoset : starElements Gap2ComparablePoset = {.q₁, .q₂} :=
  starElements_eq_pair_of_decide starType_gap2ComparablePoset (by decide)
/-- `Gap2ComparablePoset` has facet gap `2`. -/
theorem posetFacetGap_gap2ComparablePoset : posetFacetGap Gap2ComparablePoset = 2 :=
  posetFacetGap_of_pair_type22 (by decide) starElements_gap2ComparablePoset
    starType_gap2ComparablePoset
/-- Six-element poset with three incomparable minimal elements `a, b, c < q` and two incomparable
maximal elements `u, v > q`, realizing a single star element of local type `(3, 2)`. -/
inductive Gap2WeightTwo32Poset : Type | a | b | c | q | u | v deriving DecidableEq
namespace Gap2WeightTwo32Poset
/-- Coordinate map into $\mathbb{N}^3$ inducing the partial order on `Gap2WeightTwo32Poset`. -/
def code : Gap2WeightTwo32Poset → ℕ × ℕ × ℕ
  | .a => (1, 0, 0) | .b => (0, 1, 0) | .c => (0, 0, 1)
  | .q => (1, 1, 1) | .u => (2, 1, 1) | .v => (1, 2, 1)
instance instFintype : Fintype Gap2WeightTwo32Poset where
  elems := {.a, .b, .c, .q, .u, .v}; complete x := by cases x <;> simp
instance instPartialOrder : PartialOrder Gap2WeightTwo32Poset :=
  PartialOrder.lift code (by decide)
instance instDecidableLE : DecidableLE Gap2WeightTwo32Poset :=
  fun x y ↦ inferInstanceAs (Decidable (code x ≤ code y))
end Gap2WeightTwo32Poset
/-- `Gap2WeightTwo32Poset` has `6` elements. -/
theorem card_gap2WeightTwo32Poset : Fintype.card Gap2WeightTwo32Poset = 6 := by decide
/-- The central element `q` of `Gap2WeightTwo32Poset` has `d(q) = 3` and `r(q) = 2`. -/
theorem starType_gap2WeightTwo32Poset :
    downMaxChainCount Gap2WeightTwo32Poset .q = 3 ∧
      upCoverCount Gap2WeightTwo32Poset .q = 2 :=
  ⟨downMaxChainCount_eq_of_covBy_isMin_card (x := Gap2WeightTwo32Poset.q) (y₀ := .a) (k := 3)
    (by decide) (by decide) (by decide) (by decide),
    upCoverCount_eq_card_of_lt (y := .u) (lt_iff_le_not_ge.mpr (by decide)) (by decide)⟩
/-- The unique star element of `Gap2WeightTwo32Poset` is `q`. -/
theorem starElements_gap2WeightTwo32Poset : starElements Gap2WeightTwo32Poset = {.q} :=
  starElements_eq_singleton_of_decide (by have h := starType_gap2WeightTwo32Poset; omega)
    (by decide)
/-- `Gap2WeightTwo32Poset` has facet gap `2`. -/
theorem posetFacetGap_gap2WeightTwo32Poset : posetFacetGap Gap2WeightTwo32Poset = 2 :=
  posetFacetGap_of_singleton_type32 starElements_gap2WeightTwo32Poset
    starType_gap2WeightTwo32Poset
/-- The dual poset `(Gap2WeightTwo32Poset)ᵒᵈ` has facet gap `2`. -/
theorem posetFacetGap_gap2WeightTwo32Poset_orderDual :
    posetFacetGap (Gap2WeightTwo32Poset)ᵒᵈ = 2 :=
  (posetFacetGap_orderDual Gap2WeightTwo32Poset).trans posetFacetGap_gap2WeightTwo32Poset
/-- In `(Gap2WeightTwo32Poset)ᵒᵈ`, `OrderDual.toDual .q` has local type `(2, 3)`. -/
theorem starType_gap2WeightTwo32Poset_orderDual :
    downMaxChainCount (Gap2WeightTwo32Poset)ᵒᵈ (OrderDual.toDual .q) = 2 ∧
      upCoverCount (Gap2WeightTwo32Poset)ᵒᵈ (OrderDual.toDual .q) = 3 :=
  ⟨starType_orderDual_of_covBy_pair (u := .u) (v := .v)
    (lt_iff_le_not_ge.mpr (by decide)) (by decide) (by decide) (by decide) (by decide),
   upCoverCount_toDual_eq_card
    (fun h ↦ (by decide : ¬ Gap2WeightTwo32Poset.q ≤ .a) (h (by decide))) (by decide)⟩
/-- The unique star element of `(Gap2WeightTwo32Poset)ᵒᵈ` is `OrderDual.toDual .q`. -/
theorem starElements_gap2WeightTwo32Poset_orderDual :
    starElements (Gap2WeightTwo32Poset)ᵒᵈ = {OrderDual.toDual .q} :=
  starElements_eq_singleton_of_gap_two_type23 posetFacetGap_gap2WeightTwo32Poset_orderDual
    starType_gap2WeightTwo32Poset_orderDual
end MinimalGap2Realizations

/-! ### Part 3: Exact Figure 2 TikZ Realizations -/
section TikzFigure2Realizations
/-- Seven-element connected component of the left diagram in Figure 2 (`fig:gap2`):
`a₁, a₂ ⋖ c ⋖ m ⋖ q ⋖ u₁, u₂`, with a unique simple star `q` of type `(2, 2)`. -/
inductive Gap2TikzLeftComponent : Type | a₁ | a₂ | c | m | q | u₁ | u₂ deriving DecidableEq
namespace Gap2TikzLeftComponent
/-- Coordinate map into $\mathbb{N}^3$ inducing the partial order on `Gap2TikzLeftComponent`. -/
def code : Gap2TikzLeftComponent → ℕ × ℕ × ℕ
  | .a₁ => (1, 0, 0) | .a₂ => (0, 1, 0) | .c => (1, 1, 0) | .m => (1, 1, 1)
  | .q => (1, 1, 2) | .u₁ => (2, 1, 2) | .u₂ => (1, 2, 2)
instance instFintype : Fintype Gap2TikzLeftComponent where
  elems := {.a₁, .a₂, .c, .m, .q, .u₁, .u₂}; complete x := by cases x <;> simp
instance instPartialOrder : PartialOrder Gap2TikzLeftComponent :=
  PartialOrder.lift code (by decide)
instance instDecidableLE : DecidableLE Gap2TikzLeftComponent :=
  fun x y ↦ inferInstanceAs (Decidable (code x ≤ code y))
end Gap2TikzLeftComponent
/-- `Gap2TikzLeftComponent` has `7` elements. -/
theorem card_gap2TikzLeftComponent : Fintype.card Gap2TikzLeftComponent = 7 := by decide
/-- Exact Hasse diagram covers `a₁, a₂ ⋖ c ⋖ m ⋖ q ⋖ u₁, u₂` in `Gap2TikzLeftComponent`. -/
theorem covBy_gap2TikzLeftComponent :
    Gap2TikzLeftComponent.a₁ ⋖ .c ∧ Gap2TikzLeftComponent.a₂ ⋖ .c ∧
      Gap2TikzLeftComponent.c ⋖ .m ∧ Gap2TikzLeftComponent.m ⋖ .q ∧
      Gap2TikzLeftComponent.q ⋖ .u₁ ∧ Gap2TikzLeftComponent.q ⋖ .u₂ := by decide
/-- In `Gap2TikzLeftComponent`, `q` has local type `(2, 2)`. -/
theorem starType_gap2TikzLeftComponent :
    (downMaxChainCount Gap2TikzLeftComponent .q,
      upCoverCount Gap2TikzLeftComponent .q) = (2, 2) := by
  have hdc := downMaxChainCount_eq_of_covBy_isMin_card (x := Gap2TikzLeftComponent.c) (y₀ := .a₁)
    (k := 2) (by decide) (by decide) (by decide) (by decide)
  have hdq := (downMaxChainCount_step2 (c := Gap2TikzLeftComponent.q) (b := .m)
    (by decide) (by decide)).trans hdc
  exact Prod.ext hdq (upCoverCount_eq_card_of_lt (y := .u₁) (lt_iff_le_not_ge.mpr (by decide))
    (by decide))
/-- The unique star element of `Gap2TikzLeftComponent` is `q`. -/
theorem starElements_gap2TikzLeftComponent : starElements Gap2TikzLeftComponent = {.q} :=
  starElements_eq_singleton_of_decide
    (by have h := Prod.mk.inj starType_gap2TikzLeftComponent; omega) (by decide)
/-- `Gap2TikzLeftComponent` has facet gap `1`. -/
theorem posetFacetGap_gap2TikzLeftComponent : posetFacetGap Gap2TikzLeftComponent = 1 := by
  have hty := Prod.mk.inj starType_gap2TikzLeftComponent
  rw [posetFacetGap_eq_sum_starElements, starElements_gap2TikzLeftComponent,
    Finset.sum_singleton, starWeight_def, hty.1, hty.2]; norm_num
/-- Fourteen-element left diagram of Figure 2 (`fig:gap2`) realizing two incomparable simple
stars `Sum.inl .q` and `Sum.inr .q` of type `(2, 2)`. -/
abbrev Gap2TikzIncomparablePoset : Type := Gap2TikzLeftComponent ⊕ Gap2TikzLeftComponent
/-- `Gap2TikzIncomparablePoset` has `14` elements. -/
theorem card_gap2TikzIncomparablePoset : Fintype.card Gap2TikzIncomparablePoset = 14 := by
  rw [Fintype.card_sum, card_gap2TikzLeftComponent]
/-- `Gap2TikzIncomparablePoset` has facet gap `2`. -/
theorem posetFacetGap_gap2TikzIncomparablePoset :
    posetFacetGap Gap2TikzIncomparablePoset = 2 := by
  rw [posetFacetGap_sum, posetFacetGap_gap2TikzLeftComponent]; norm_num
/-- The star elements of `Gap2TikzIncomparablePoset` are `Sum.inl .q` and `Sum.inr .q`. -/
theorem starElements_gap2TikzIncomparablePoset :
    starElements Gap2TikzIncomparablePoset = {Sum.inl .q, Sum.inr .q} :=
  starElements_sum_singleton starElements_gap2TikzLeftComponent
/-- The two star elements of `Gap2TikzIncomparablePoset` are incomparable. -/
theorem incomparable_stars_gap2TikzIncomparablePoset :
    ¬ ((Sum.inl Gap2TikzLeftComponent.q : Gap2TikzIncomparablePoset) ≤ Sum.inr .q) ∧
      ¬ ((Sum.inr Gap2TikzLeftComponent.q : Gap2TikzIncomparablePoset) ≤ Sum.inl .q) :=
  ⟨Sum.not_inl_le_inr, Sum.not_inr_le_inl⟩
/-- Both star elements of `Gap2TikzIncomparablePoset` have local type `(2, 2)`. -/
theorem starType_gap2TikzIncomparablePoset :
    (downMaxChainCount Gap2TikzIncomparablePoset (Sum.inl .q),
      upCoverCount Gap2TikzIncomparablePoset (Sum.inl .q)) = (2, 2) ∧
    (downMaxChainCount Gap2TikzIncomparablePoset (Sum.inr .q),
      upCoverCount Gap2TikzIncomparablePoset (Sum.inr .q)) = (2, 2) :=
  starType_sum_self starType_gap2TikzLeftComponent
/-- Eleven-element middle diagram of Figure 2 (`fig:gap2`):
`a, b ⋖ c₁ ⋖ c₂ ⋖ q₁ ⋖ s` and `q₁ ⋖ m₁ ⋖ m₂ ⋖ q₂ ⋖ u, v`, realizing two comparable simple stars
`q₁ < q₂` intertwined along a linear chain. -/
inductive Gap2TikzComparablePoset : Type
  | a | b | c₁ | c₂ | q₁ | s | m₁ | m₂ | q₂ | u | v
  deriving DecidableEq
namespace Gap2TikzComparablePoset
/-- Coordinate map into $\mathbb{N}^4$ inducing the partial order on `Gap2TikzComparablePoset`. -/
def code : Gap2TikzComparablePoset → ℕ × ℕ × ℕ × ℕ
  | .a => (1, 0, 0, 0) | .b => (0, 1, 0, 0) | .c₁ => (1, 1, 0, 0) | .c₂ => (1, 1, 0, 1)
  | .q₁ => (1, 1, 0, 2) | .s => (1, 1, 1, 2) | .m₁ => (1, 1, 0, 3) | .m₂ => (1, 1, 0, 4)
  | .q₂ => (1, 1, 0, 5) | .u => (2, 1, 0, 5) | .v => (1, 2, 0, 5)
instance instFintype : Fintype Gap2TikzComparablePoset where
  elems := {.a, .b, .c₁, .c₂, .q₁, .s, .m₁, .m₂, .q₂, .u, .v}; complete x := by cases x <;> simp
instance instPartialOrder : PartialOrder Gap2TikzComparablePoset :=
  PartialOrder.lift code (by decide)
instance instDecidableLE : DecidableLE Gap2TikzComparablePoset :=
  fun x y ↦ inferInstanceAs (Decidable (code x ≤ code y))
end Gap2TikzComparablePoset

/-- `Gap2TikzComparablePoset` has `11` elements. -/
theorem card_gap2TikzComparablePoset : Fintype.card Gap2TikzComparablePoset = 11 := by decide
/-- Exact Hasse diagram covers in `Gap2TikzComparablePoset`. -/
theorem covBy_gap2TikzComparablePoset :
    Gap2TikzComparablePoset.a ⋖ .c₁ ∧ Gap2TikzComparablePoset.b ⋖ .c₁ ∧
      Gap2TikzComparablePoset.c₁ ⋖ .c₂ ∧ Gap2TikzComparablePoset.c₂ ⋖ .q₁ ∧
      Gap2TikzComparablePoset.q₁ ⋖ .s ∧ Gap2TikzComparablePoset.q₁ ⋖ .m₁ ∧
      Gap2TikzComparablePoset.m₁ ⋖ .m₂ ∧ Gap2TikzComparablePoset.m₂ ⋖ .q₂ ∧
      Gap2TikzComparablePoset.q₂ ⋖ .u ∧ Gap2TikzComparablePoset.q₂ ⋖ .v := by decide
/-- In `Gap2TikzComparablePoset`, the lower star `q₁` satisfies `q₁ < q₂`. -/
theorem q₁_lt_q₂_gap2TikzComparablePoset :
    Gap2TikzComparablePoset.q₁ < Gap2TikzComparablePoset.q₂ :=
  lt_iff_le_not_ge.mpr (by decide)
/-- Both star elements `q₁` and `q₂` of `Gap2TikzComparablePoset` have local type `(2, 2)`. -/
theorem starType_gap2TikzComparablePoset :
    (downMaxChainCount Gap2TikzComparablePoset .q₁,
      upCoverCount Gap2TikzComparablePoset .q₁) = (2, 2) ∧
    (downMaxChainCount Gap2TikzComparablePoset .q₂,
      upCoverCount Gap2TikzComparablePoset .q₂) = (2, 2) := by
  have hdc₁ := downMaxChainCount_eq_of_covBy_isMin_card (x := Gap2TikzComparablePoset.c₁)
    (y₀ := .a) (k := 2) (by decide) (by decide) (by decide) (by decide)
  have hdq₁ := (downMaxChainCount_step2 (c := Gap2TikzComparablePoset.q₁) (b := .c₂)
    (by decide) (by decide)).trans hdc₁
  have hdq₂ := (downMaxChainCount_step (x := Gap2TikzComparablePoset.q₂) (q := .m₂)
    (by decide)).trans
    ((downMaxChainCount_step2 (c := Gap2TikzComparablePoset.m₂) (b := .m₁)
      (by decide) (by decide)).trans hdq₁)
  exact ⟨Prod.ext hdq₁ (upCoverCount_eq_card_of_lt (y := .s) (lt_iff_le_not_ge.mpr (by decide))
      (by decide)),
    Prod.ext hdq₂ (upCoverCount_eq_card_of_lt (y := .u) (lt_iff_le_not_ge.mpr (by decide))
      (by decide))⟩
/-- The star elements of `Gap2TikzComparablePoset` are `{q₁, q₂}`. -/
theorem starElements_gap2TikzComparablePoset :
    starElements Gap2TikzComparablePoset = {.q₁, .q₂} :=
  starElements_eq_pair_of_decide starType_gap2TikzComparablePoset (by decide)
/-- `Gap2TikzComparablePoset` has facet gap `2`. -/
theorem posetFacetGap_gap2TikzComparablePoset : posetFacetGap Gap2TikzComparablePoset = 2 :=
  posetFacetGap_of_pair_type22 (by decide) starElements_gap2TikzComparablePoset
    starType_gap2TikzComparablePoset
/-- Nine-element right diagram of Figure 2 (`fig:gap2`):
`a, b, c ⋖ c₁ ⋖ c₂ ⋖ c₃ ⋖ q ⋖ u, v`, realizing one star `q` of type `(3, 2)` whose lower
cover count is `ℓ(q) = 1` despite `d(q) = 3`. -/
inductive Gap2TikzWeightTwo32Poset : Type
  | a | b | c | c₁ | c₂ | c₃ | q | u | v
  deriving DecidableEq

namespace Gap2TikzWeightTwo32Poset
/-- Coordinate map into $\mathbb{N}^4$ inducing the partial order on `Gap2TikzWeightTwo32Poset`.
-/
def code : Gap2TikzWeightTwo32Poset → ℕ × ℕ × ℕ × ℕ
  | .a => (1, 0, 0, 0) | .b => (0, 1, 0, 0) | .c => (0, 0, 1, 0) | .c₁ => (1, 1, 1, 0)
  | .c₂ => (1, 1, 1, 1) | .c₃ => (1, 1, 1, 2) | .q => (1, 1, 1, 3) | .u => (2, 1, 1, 3)
  | .v => (1, 2, 1, 3)
instance instFintype : Fintype Gap2TikzWeightTwo32Poset where
  elems := {.a, .b, .c, .c₁, .c₂, .c₃, .q, .u, .v}; complete x := by cases x <;> simp
instance instPartialOrder : PartialOrder Gap2TikzWeightTwo32Poset :=
  PartialOrder.lift code (by decide)
instance instDecidableLE : DecidableLE Gap2TikzWeightTwo32Poset :=
  fun x y ↦ inferInstanceAs (Decidable (code x ≤ code y))
end Gap2TikzWeightTwo32Poset

/-- `Gap2TikzWeightTwo32Poset` has `9` elements. -/
theorem card_gap2TikzWeightTwo32Poset : Fintype.card Gap2TikzWeightTwo32Poset = 9 := by decide
/-- Exact Hasse diagram covers `a, b, c ⋖ c₁ ⋖ c₂ ⋖ c₃ ⋖ q ⋖ u, v` in
`Gap2TikzWeightTwo32Poset`. -/
theorem covBy_gap2TikzWeightTwo32Poset :
    Gap2TikzWeightTwo32Poset.a ⋖ .c₁ ∧ Gap2TikzWeightTwo32Poset.b ⋖ .c₁ ∧
      Gap2TikzWeightTwo32Poset.c ⋖ .c₁ ∧ Gap2TikzWeightTwo32Poset.c₁ ⋖ .c₂ ∧
      Gap2TikzWeightTwo32Poset.c₂ ⋖ .c₃ ∧ Gap2TikzWeightTwo32Poset.c₃ ⋖ .q ∧
      Gap2TikzWeightTwo32Poset.q ⋖ .u ∧ Gap2TikzWeightTwo32Poset.q ⋖ .v := by decide
/-- In `Gap2TikzWeightTwo32Poset`, `q` has `d(q) = 3` and `r(q) = 2`. -/
theorem starType_gap2TikzWeightTwo32Poset :
    downMaxChainCount Gap2TikzWeightTwo32Poset .q = 3 ∧
      upCoverCount Gap2TikzWeightTwo32Poset .q = 2 := by
  have hdc₁ := downMaxChainCount_eq_of_covBy_isMin_card (x := Gap2TikzWeightTwo32Poset.c₁)
    (y₀ := .a) (k := 3) (by decide) (by decide) (by decide) (by decide)
  have hdq := (downMaxChainCount_step (x := Gap2TikzWeightTwo32Poset.q) (q := .c₃)
    (by decide)).trans
    ((downMaxChainCount_step2 (c := Gap2TikzWeightTwo32Poset.c₃) (b := .c₂)
      (by decide) (by decide)).trans hdc₁)
  exact ⟨hdq, upCoverCount_eq_card_of_lt (y := .u) (lt_iff_le_not_ge.mpr (by decide)) (by decide)⟩
/-- In `Gap2TikzWeightTwo32Poset`, the star element `q` has unique lower cover `c₃`, so
`ℓ(q) = 1` even though `d(q) = 3`: `$d(q) = 3$` counts three maximal chains below `q` and does
not require three lower covers. -/
theorem downCoverCount_q_gap2TikzWeightTwo32Poset :
    downCoverCount Gap2TikzWeightTwo32Poset .q = 1 := by
  rw [downCoverCount_eq_upCoverCount_orderDual, upCoverCount_eq_one_iff]
  refine Or.inr ⟨OrderDual.toDual .c₃, toDual_covBy_toDual_iff.mpr (by decide), fun z hz ↦ ?_⟩
  obtain ⟨w, rfl⟩ := OrderDual.toDual.surjective z
  have hw := toDual_covBy_toDual_iff.mp hz
  exact congrArg OrderDual.toDual (by revert w hw; decide)
/-- The unique star element of `Gap2TikzWeightTwo32Poset` is `q`. -/
theorem starElements_gap2TikzWeightTwo32Poset : starElements Gap2TikzWeightTwo32Poset = {.q} :=
  starElements_eq_singleton_of_decide (by have h := starType_gap2TikzWeightTwo32Poset; omega)
    (by decide)
/-- `Gap2TikzWeightTwo32Poset` has facet gap `2`. -/
theorem posetFacetGap_gap2TikzWeightTwo32Poset : posetFacetGap Gap2TikzWeightTwo32Poset = 2 :=
  posetFacetGap_of_singleton_type32 starElements_gap2TikzWeightTwo32Poset
    starType_gap2TikzWeightTwo32Poset
/-- The dual poset `(Gap2TikzWeightTwo32Poset)ᵒᵈ` has facet gap `2`. -/
theorem posetFacetGap_gap2TikzWeightTwo32Poset_orderDual :
    posetFacetGap (Gap2TikzWeightTwo32Poset)ᵒᵈ = 2 :=
  (posetFacetGap_orderDual Gap2TikzWeightTwo32Poset).trans posetFacetGap_gap2TikzWeightTwo32Poset
/-- In `(Gap2TikzWeightTwo32Poset)ᵒᵈ`, `OrderDual.toDual .c₁` has local type `(2, 3)`. -/
theorem starType_gap2TikzWeightTwo32Poset_orderDual :
    downMaxChainCount (Gap2TikzWeightTwo32Poset)ᵒᵈ (OrderDual.toDual .c₁) = 2 ∧
      upCoverCount (Gap2TikzWeightTwo32Poset)ᵒᵈ (OrderDual.toDual .c₁) = 3 :=
  ⟨(downMaxChainCount_toDual_step (x := Gap2TikzWeightTwo32Poset.c₁) (q := .c₂) (by decide)).trans
    ((downMaxChainCount_toDual_step (x := Gap2TikzWeightTwo32Poset.c₂) (q := .c₃)
      (by decide)).trans
      ((downMaxChainCount_toDual_step (x := Gap2TikzWeightTwo32Poset.c₃) (q := .q)
        (by decide)).trans
        (starType_orderDual_of_covBy_pair (q := Gap2TikzWeightTwo32Poset.q) (u := .u) (v := .v)
          (lt_iff_le_not_ge.mpr (by decide)) (by decide) (by decide) (by decide) (by decide)))),
   upCoverCount_toDual_eq_card
    (fun h ↦ (by decide : ¬ Gap2TikzWeightTwo32Poset.c₁ ≤ .a) (h (by decide))) (by decide)⟩
/-- The unique star element of `(Gap2TikzWeightTwo32Poset)ᵒᵈ` is `OrderDual.toDual .c₁`. -/
theorem starElements_gap2TikzWeightTwo32Poset_orderDual :
    starElements (Gap2TikzWeightTwo32Poset)ᵒᵈ = {OrderDual.toDual .c₁} :=
  starElements_eq_singleton_of_gap_two_type23 posetFacetGap_gap2TikzWeightTwo32Poset_orderDual
    starType_gap2TikzWeightTwo32Poset_orderDual

end TikzFigure2Realizations

end Papers.arxiv_2608_19989
