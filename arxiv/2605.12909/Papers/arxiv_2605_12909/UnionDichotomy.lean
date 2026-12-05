module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vuong Bui, Hamid Reza Daneshpajouh, Roman
   Karasev, "The mapping index through the lens of the cross-index", arXiv:2605.12909,
   https://arxiv.org/abs/2605.12909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.UpperLower.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2605_12909.Defs

/-!
# Union Dichotomy for the Cross-Index (`arXiv:2605.12909`)

This module formalizes the union theory for the cross-index from Sections 1, 2.1, 3.2, and 3.3 of
Vuong Bui, Hamid Reza Daneshpajouh, and Roman Karasev, *"The mapping index through the lens of the
cross-index"* (`arXiv:2605.12909`), all proved under standard Lean axioms.

## Main declarations

* `xind_le_natCast_iff_partition`, `xind_eq_natCast_iff_partition`: partition characterization of
  `xind G P ≤ m` and `xind G P = m`.
* `xind_union_le_of_isLowerSet`, `xind_sup_le_of_isLowerSet`, `instSupIsSimplicialAction`,
  `faceSubposetOfLe`, `faceSubposetOfLeIso`, `xind_face_sup_le`: downward-closed union bound
  and simplicial face-poset union inequality.
* `mu`, `xind_le_mu`, `one_le_mu`, `xind_le_two_of_union_zero`, `mu_le_two`,
  `xind_le_one_of_union_zero_card_two`, `mu_eq_one_of_card_two`, `mu_multiplicative_zmod_two`:
  definition of `mu G`, general bound `mu G ≤ 2`, and `mu G = 1` for groups of order `2`.
* `exists_moveDown_decomposition`: minimal-step-chain move-down decomposition.
* `xind_union_le_two_mul`, `xind_union_le_of_three_le_card`, `xind_union_le_of_card_eq_two`,
  `xind_union_le_zmod_two`: general and order-two union dichotomies.
* `crossTargetLowerSubposet`, `crossTargetUpperSubposet`, `crossTargetLowerIso`,
  `crossTargetUpperIso`, `xind_crossTarget_split_eq`, `xind_crossTarget_split_eq_zmod_two`:
  sharpness split on `CrossTarget G n`.

## Source correspondence

* `stabilmain.tex` §2.1 Prop 2.5 (`proposition:partition-xind`, lines 327–337); §3.2 Lem 3.10 &
  Thm 1.3 (`lem: downward-closed poset`, `Thm: union1`, lines 189–194, 771–802); §3.2–3.3 Def 3.12,
  Thms 3.13–3.14, Lem 3.15, Thm 1.4, Ex 3.16 (lines 201–215, 825–1067).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_12909

open Function
open TauCeti.SetLike (Face)

universe u v

/-! ### Private order, subposet, and cardinality helpers -/

private lemma smul_le_smul_of_cov {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (g : G) {x y : P} (h : x ≤ y) : g • x ≤ g • y :=
  @CovariantClass.elim G P (· • ·) (· ≤ ·) _ g x y h

private lemma smul_le_smul_iff {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (g : G) {x y : P} : g • x ≤ g • y ↔ x ≤ y :=
  ⟨fun h ↦ by simpa using smul_le_smul_of_cov g⁻¹ h, smul_le_smul_of_cov g⟩

private lemma inv_smul_le_iff {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (g : G) (x y : P) : g⁻¹ • x ≤ y ↔ x ≤ g • y :=
  ⟨fun h ↦ by simpa using smul_le_smul_of_cov g h,
   fun h ↦ by simpa using smul_le_smul_of_cov g⁻¹ h⟩

private lemma le_inv_smul_iff {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (g : G) (x y : P) : x ≤ g⁻¹ • y ↔ g • x ≤ y :=
  ⟨fun h ↦ by simpa using smul_le_smul_of_cov g h,
   fun h ↦ by simpa using smul_le_smul_of_cov g⁻¹ h⟩

private lemma smul_lt_smul_of_cov {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (g : G) {x y : P} (h : x < y) : g • x < g • y := by
  rw [lt_iff_le_not_ge] at h ⊢
  exact ⟨smul_le_smul_of_cov g h.1, fun hge ↦ h.2 ((smul_le_smul_iff g).mp hge)⟩

private lemma xind_crossTarget_eq_of_nontrivial (G : Type*) [Group G] [Nontrivial G] (n : ℕ) :
    xind G (CrossTarget G n) = (n : ℕ∞) := by
  refine le_antisymm ((xind_le_natCast_iff n).mpr ⟨EquivariantOrderHom.id G _⟩) (le_of_not_gt ?_)
  intro hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact not_lt_zero hlt
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
  have hkn : k < n := Nat.cast_lt.mp (hk ▸ hlt)
  have hle : xind G (CrossTarget G n) ≤ ((n - 1 : ℕ) : ℕ∞) :=
    hk ▸ Nat.cast_le.mpr (Nat.le_pred_of_lt hkn)
  obtain ⟨ψ⟩ := (xind_le_natCast_iff (n - 1)).mp hle
  have hcard : Fintype.card (Fin ((n - 1) + 1)) < Fintype.card (Fin (n + 1)) := by simp [hn]
  obtain ⟨i, j, hij, hval⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) ↦ (ψ ⟨1, k⟩).val) hcard
  wlog hij_lt : i < j generalizing i j
  · exact this j i hij.symm hval.symm ((lt_or_gt_of_ne hij).resolve_left hij_lt)
  have hψeq : ψ ⟨1, i⟩ = ψ ⟨1, j⟩ :=
    CrossTarget.eq_of_le_of_val_eq (ψ.monotone (Or.inr hij_lt)) hval
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hle_smul : ψ ⟨1, i⟩ ≤ g • ψ ⟨1, i⟩ := by
    calc
      ψ ⟨1, i⟩ ≤ ψ ⟨g, j⟩ := ψ.monotone (Or.inr hij_lt)
      _ = ψ (g • ⟨1, j⟩) := by congr 1; ext <;> simp
      _ = g • ψ ⟨1, j⟩ := ψ.map_smul g ⟨1, j⟩
      _ = g • ψ ⟨1, i⟩ := by rw [hψeq]
  exact CrossTarget.not_le_smul_of_ne_one hg (ψ ⟨1, i⟩) hle_smul

private lemma disjoint_subMulAction_iff {G P : Type*} [SMul G P] {A B : SubMulAction G P} :
    Disjoint A B ↔ ∀ x : P, ¬ (x ∈ A ∧ x ∈ B) := by
  rw [disjoint_iff]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ SetLike.ext fun x ↦ ⟨fun hx ↦ (h x hx).elim, False.elim⟩⟩
  have hbot : x ∈ (⊥ : SubMulAction G P) := h ▸ hx
  exact hbot

private lemma disjoint_subMulActionSdiff {G P : Type*} [Group G] [MulAction G P]
    (A B : SubMulAction G P) : Disjoint A (subMulActionSdiff B A) :=
  disjoint_subMulAction_iff.mpr fun _ ⟨hxA, hxB⟩ ↦ (mem_subMulActionSdiff_iff.mp hxB).2 hxA

private lemma sup_subMulActionSdiff_eq_top {G P : Type*} [Group G] [MulAction G P]
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) : A ⊔ subMulActionSdiff B A = ⊤ := by
  refine SetLike.ext fun x ↦ iff_true_intro ?_
  by_cases hxA : x ∈ A
  · exact Or.inl hxA
  · have hx : x ∈ A ⊔ B := hcov ▸ trivial
    exact Or.inr (mem_subMulActionSdiff_iff.mpr ⟨(hx : x ∈ A ∨ x ∈ B).resolve_left hxA, hxA⟩)

private def restrictSubMulAction {G P : Type*} [SMul G P] (Q A : SubMulAction G P) :
    SubMulAction G Q where
  carrier := { x : Q | x.1 ∈ A }
  smul_mem' g _ hx := A.smul_mem g hx

private def restrictSubMulActionIso {G P : Type*} [Preorder P] [SMul G P]
    {Q A : SubMulAction G P} (h : A ≤ Q) :
    EquivariantOrderIso G (restrictSubMulAction Q A) A where
  toOrderIso :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  map_smul' _ _ := rfl

private lemma xind_restrictSubMulAction {G P : Type*} [Preorder P] [SMul G G] [SMul G P]
    {Q A : SubMulAction G P} (h : A ≤ Q) :
    xind G (restrictSubMulAction Q A) = xind G A :=
  xind_congr (restrictSubMulActionIso h)

private lemma restrictSubMulAction_sup_eq_top {G P : Type*} [SMul G P] (A B : SubMulAction G P) :
    restrictSubMulAction (A ⊔ B) A ⊔ restrictSubMulAction (A ⊔ B) B = ⊤ :=
  SetLike.ext fun x ↦ iff_true_intro x.2

private def pullbackSubMulAction {G P : Type*} [SMul G P] (Q : SubMulAction G P)
    (X : SubMulAction G Q) : SubMulAction G P where
  carrier := { x : P | ∃ hx : x ∈ Q, (⟨x, hx⟩ : Q) ∈ X }
  smul_mem' := fun g _ ⟨hx, hxX⟩ ↦ ⟨Q.smul_mem g hx, X.smul_mem g hxX⟩

private lemma mem_pullbackSubMulAction_iff {G P : Type*} [SMul G P] {Q : SubMulAction G P}
    {X : SubMulAction G Q} {x : P} :
    x ∈ pullbackSubMulAction Q X ↔ ∃ hx : x ∈ Q, (⟨x, hx⟩ : Q) ∈ X :=
  Iff.rfl

private def pullbackSubMulActionIso {G P : Type*} [Preorder P] [SMul G P]
    (Q : SubMulAction G P) (X : SubMulAction G Q) :
    EquivariantOrderIso G (pullbackSubMulAction Q X) X where
  toOrderIso :=
    { toFun := fun x ↦ ⟨⟨x.1, (mem_pullbackSubMulAction_iff.mp x.2).1⟩,
        (mem_pullbackSubMulAction_iff.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1.1, mem_pullbackSubMulAction_iff.mpr ⟨x.1.2, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  map_smul' _ _ := rfl

private lemma enatCard_multiplicative_zmod (n : ℕ) [NeZero n] :
    ENat.card (Multiplicative (ZMod n)) = (n : ℕ∞) := by
  rw [ENat.card_congr Multiplicative.toAdd, ENat.card_eq_coe_fintype_card, ZMod.card]

private lemma exists_invol_of_enatCard_eq_two {G : Type*} [Group G] (hG : ENat.card G = 2) :
    ∃ τ : G, τ ≠ 1 ∧ τ * τ = 1 ∧ ∀ g : G, g = 1 ∨ g = τ := by
  classical
  have _ : Finite G := ENat.card_lt_top.mp (hG ▸ WithTop.coe_lt_top 2)
  have hnat : Nat.card G = 2 := by rw [← ENat.toNat_card, hG]; rfl
  obtain ⟨τ, hτ_ne, hτ_uniq⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hnat
  have hfor : ∀ g : G, g = 1 ∨ g = τ := fun g ↦
    if hg : g = 1 then Or.inl hg else Or.inr (hτ_uniq g hg)
  have hsq : τ * τ = 1 := by
    rcases hfor (τ * τ) with h | h
    · exact h
    · exact False.elim (hτ_ne (by simpa using mul_left_cancel (a := τ) (h.trans (mul_one τ).symm)))
  exact ⟨τ, hτ_ne, hsq, hfor⟩

/-! ### Partition characterization of cross-index -/

/-- Threshold partition characterization of `xind G P`: `xind G P ≤ m` holds iff `P` admits a
`G`-invariant partition `A_0 ⊔ ... ⊔ A_m` into cross-index-`0` blocks with no descending relation
`y < x` from `A_j` to `A_i` for `i < j`. -/
theorem xind_le_natCast_iff_partition (G P : Type*) [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (m : ℕ) :
    xind G P ≤ (m : ℕ∞) ↔
      ∃ A : Fin (m + 1) → SubMulAction G P,
        (⨆ i, A i) = ⊤ ∧ Pairwise (Disjoint on A) ∧ (∀ i, xind G (A i) = 0) ∧
          ∀ i j : Fin (m + 1), i < j → ∀ x ∈ A i, ∀ y ∈ A j, ¬ y < x := by
  classical
  refine ⟨fun hle ↦ ?_, fun ⟨A, hcov, _, hx0, hno⟩ ↦ ?_⟩
  · obtain ⟨f⟩ := (xind_le_natCast_iff m).mp hle
    let A : Fin (m + 1) → SubMulAction G P := fun i ↦
      { carrier := { p : P | (f p).val = i }
        smul_mem' := fun g p hp ↦ by
          change (f (g • p)).val = i; rw [f.map_smul, CrossTarget.smul_val]; exact hp }
    refine ⟨A, SetLike.ext fun p ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij x hx y hy hyx ↦ ?_⟩
    · simp only [SubMulAction.mem_iSup]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(f p).val, rfl⟩⟩
    · rw [Function.onFun, disjoint_subMulAction_iff]
      exact fun p ⟨hpi, hpj⟩ ↦ hij (hpi.symm.trans hpj)
    · refine xind_eq_zero_iff_exists_constSign.mpr ⟨fun p ↦ (f p.1).sign, fun x y hxy ↦
        congrArg CrossTarget.sign
          (CrossTarget.eq_of_le_of_val_eq (f.monotone hxy) (x.2.trans y.2.symm)),
        fun g x ↦ by
          change (f (g • x.1)).sign = g • (f x.1).sign
          rw [f.map_smul, CrossTarget.smul_sign]⟩
    · have hv_le : (f y).val ≤ (f x).val := CrossTarget.val_mono (f.monotone hyx.le)
      change (f x).val = i at hx; change (f y).val = j at hy; rw [hx, hy] at hv_le
      exact hij.not_ge hv_le
  · have hs : ∀ i, ∃ s : A i → G, (∀ ⦃x y : A i⦄, x ≤ y → s x = s y) ∧
        ∀ (g : G) (x : A i), s (g • x) = g • s x :=
      fun i ↦ xind_eq_zero_iff_exists_constSign.mp (hx0 i)
    choose s hs_const hs_smul using hs
    have hs_congr : ∀ {i j : Fin (m + 1)}, i = j → ∀ {q₁ q₂ : P}
        (hq₁ : q₁ ∈ A i) (hq₂ : q₂ ∈ A j), q₁ = q₂ → s i ⟨q₁, hq₁⟩ = s j ⟨q₂, hq₂⟩ := by
      rintro i _ rfl q _ hq₁ hq₂ rfl; rfl
    let S (p : P) : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun i ↦ ∃ q : P, q ≤ p ∧ p ≤ q ∧ q ∈ A i
    have hS_ne : ∀ p : P, (S p).Nonempty := fun p ↦ by
      obtain ⟨i, hi⟩ := SubMulAction.mem_iSup.mp (hcov ▸ trivial : p ∈ ⨆ i, A i)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, p, le_rfl, le_rfl, hi⟩⟩
    let lvl (p : P) : Fin (m + 1) := (S p).min' (hS_ne p)
    have hS_smul : ∀ (g : G) (p : P), S (g • p) = S p := fun g p ↦ by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨q, hqp, hpq, hqA⟩ ↦ ⟨g⁻¹ • q, (inv_smul_le_iff g q p).mpr hqp,
        (le_inv_smul_iff g p q).mpr hpq, (A i).smul_mem g⁻¹ hqA⟩,
        fun ⟨q, hqp, hpq, hqA⟩ ↦ ⟨g • q, smul_le_smul_of_cov g hqp,
          smul_le_smul_of_cov g hpq, (A i).smul_mem g hqA⟩⟩
    have hlvl_smul : ∀ (g : G) (p : P), lvl (g • p) = lvl p := fun g p ↦ by
      simp only [lvl, hS_smul g p]
    have hhex : ∀ p : P, ∃ q : P, q ≤ p ∧ p ≤ q ∧ q ∈ A (lvl p) :=
      fun p ↦ (Finset.mem_filter.mp (Finset.min'_mem (S p) (hS_ne p))).2
    let f : P → CrossTarget G m := fun p ↦
      ⟨s (lvl p) ⟨(hhex p).choose, (hhex p).choose_spec.2.2⟩, lvl p⟩
    refine (xind_le_natCast_iff m).mpr ⟨⟨{ toFun := f, monotone' := fun p₁ p₂ hp₁₂ ↦ ?_ },
      fun g p ↦ ?_⟩⟩
    · rcases lt_trichotomy (lvl p₁) (lvl p₂) with hlt | heq | hgt
      · exact Or.inr hlt
      · refine Or.inl ?_
        have h1 := (hhex p₁).choose_spec; have h2 := (hhex p₂).choose_spec
        have hq2 : (hhex p₂).choose ∈ A (lvl p₁) := by rw [heq]; exact h2.2.2
        have hs12 := hs_const (lvl p₁) (h1.1.trans (hp₁₂.trans h2.2.1))
          (x := ⟨_, h1.2.2⟩) (y := ⟨_, hq2⟩)
        exact CrossTarget.ext (hs12.trans (hs_congr heq hq2 h2.2.2 rfl)) heq
      · exfalso
        have h1 := (hhex p₁).choose_spec; have h2 := (hhex p₂).choose_spec
        have h12 : (hhex p₁).choose ≤ (hhex p₂).choose := h1.1.trans (hp₁₂.trans h2.2.1)
        have h21 : (hhex p₂).choose ≤ (hhex p₁).choose := not_not.mp fun h ↦
          hno (lvl p₂) (lvl p₁) hgt _ h2.2.2 _ h1.2.2 (lt_iff_le_not_ge.mpr ⟨h12, h⟩)
        have hmem : lvl p₂ ∈ S p₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hhex p₂).choose, h21.trans h1.1, h1.2.1.trans h12, h2.2.2⟩
        exact hgt.not_ge (Finset.min'_le (S p₁) _ hmem)
    · have hp := (hhex p).choose_spec; have hgp := (hhex (g • p)).choose_spec
      have heq_lvl : lvl (g • p) = lvl p := hlvl_smul g p
      have hgm_mem : g • (hhex p).choose ∈ A (lvl (g • p)) := by
        rw [heq_lvl]; exact (A (lvl p)).smul_mem g hp.2.2
      have hs_eq : s (lvl (g • p)) ⟨(hhex (g • p)).choose, hgp.2.2⟩ =
          s (lvl (g • p)) ⟨g • (hhex p).choose, hgm_mem⟩ :=
        hs_const _ (hgp.1.trans (smul_le_smul_of_cov g hp.2.1))
      have hsm := hs_smul (lvl p) g ⟨(hhex p).choose, hp.2.2⟩
      exact CrossTarget.ext
        (hs_eq.trans ((hs_congr heq_lvl hgm_mem ((A (lvl p)).smul_mem g hp.2.2) rfl).trans hsm))
        heq_lvl

/-- Exact partition characterization of `xind G P = m`: `m` is the smallest nonnegative integer
admitting a `G`-invariant partition `A_0 ⊔ ... ⊔ A_m` into cross-index-`0` blocks with no
descending relation `y < x` from `A_j` to `A_i` for `i < j`. -/
theorem xind_eq_natCast_iff_partition (G P : Type*) [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (m : ℕ) :
    xind G P = (m : ℕ∞) ↔
      (∃ A : Fin (m + 1) → SubMulAction G P,
        (⨆ i, A i) = ⊤ ∧ Pairwise (Disjoint on A) ∧ (∀ i, xind G (A i) = 0) ∧
          ∀ i j : Fin (m + 1), i < j → ∀ x ∈ A i, ∀ y ∈ A j, ¬ y < x) ∧
        ∀ k < m, ¬ ∃ B : Fin (k + 1) → SubMulAction G P,
          (⨆ i, B i) = ⊤ ∧ Pairwise (Disjoint on B) ∧ (∀ i, xind G (B i) = 0) ∧
            ∀ i j : Fin (k + 1), i < j → ∀ x ∈ B i, ∀ y ∈ B j, ¬ y < x := by
  have hen : xind G P = (m : ℕ∞) ↔ xind G P ≤ (m : ℕ∞) ∧ ∀ k < m, ¬ xind G P ≤ (k : ℕ∞) := by
    refine ⟨fun h ↦ ⟨h.le, fun k hk hle ↦ hk.not_ge (Nat.cast_le.mp (h ▸ hle))⟩,
      fun ⟨hle, hmin⟩ ↦ ?_⟩
    by_cases htop : xind G P = ⊤
    · rw [htop, top_le_iff] at hle; exact False.elim (WithTop.coe_ne_top hle)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hn] at hle hmin ⊢
    rcases eq_or_lt_of_le (Nat.cast_le.mp hle) with rfl | hlt
    · rfl
    · exact False.elim (hmin n hlt le_rfl)
  rw [hen, xind_le_natCast_iff_partition G P m]
  refine and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  rw [xind_le_natCast_iff_partition G P k]

/-! ### Downward-closed unions and face posets -/

/-- If `P` is covered by two `G`-invariant subposets `A` and `B` with `A` downward-closed
(`IsLowerSet`), then `xind G P ≤ xind G A + xind G B + 1`. -/
theorem xind_union_le_of_isLowerSet {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) (hA : IsLowerSet (A : Set P)) :
    xind G P ≤ xind G A + xind G B + 1 := by
  classical
  by_cases htopA : xind G A = ⊤
  · simp [htopA]
  by_cases htopB : xind G B = ⊤
  · simp [htopB]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htopA
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htopB
  obtain ⟨fA⟩ := (xind_le_natCast_iff n).mp hn.symm.le
  obtain ⟨fB⟩ := (xind_le_natCast_iff m).mp hm.symm.le
  have hmem_B : ∀ x : P, x ∉ A → x ∈ B := fun x hxA ↦
    ((hcov ▸ trivial : x ∈ A ⊔ B) : x ∈ A ∨ x ∈ B).resolve_left hxA
  let mapFun : P → CrossTarget G (n + m + 1) := fun x ↦
    if hx : x ∈ A then ⟨(fA ⟨x, hx⟩).sign, ⟨(fA ⟨x, hx⟩).val.1, by omega⟩⟩
    else ⟨(fB ⟨x, hmem_B x hx⟩).sign, ⟨n + 1 + (fB ⟨x, hmem_B x hx⟩).val.1, by omega⟩⟩
  have hmono : Monotone mapFun := fun x y hxy ↦ by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rcases fA.monotone (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy with heq | hlt
      · left; simp only [mapFun, hx, hy, ↓reduceDIte]; ext <;> simp [heq]
      · right; simp only [mapFun, hx, hy, ↓reduceDIte, Fin.mk_lt_mk]; exact hlt
    · right; simp only [mapFun, hx, hy, ↓reduceDIte, Fin.mk_lt_mk]; omega
    · exact False.elim (hx (hA hxy hy))
    · rcases fB.monotone (a := ⟨x, hmem_B x hx⟩) (b := ⟨y, hmem_B y hy⟩) hxy with heq | hlt
      · left; simp only [mapFun, hx, hy, ↓reduceDIte]; ext <;> simp [heq]
      · right; simp only [mapFun, hx, hy, ↓reduceDIte, Fin.mk_lt_mk]
        exact Nat.add_lt_add_left hlt _
  have hsmul : ∀ (g : G) (x : P), mapFun (g • x) = g • mapFun x := fun g x ↦ by
    by_cases hx : x ∈ A
    · have hgx : g • x ∈ A := A.smul_mem g hx
      simp only [mapFun, hgx, hx, ↓reduceDIte]
      have hf := fA.map_smul g ⟨x, hx⟩
      exact CrossTarget.ext (by simpa using congrArg CrossTarget.sign hf)
        (Fin.ext (by simpa using congrArg (fun z : CrossTarget G n ↦ z.val.1) hf))
    · have hgx : g • x ∉ A := fun h ↦ hx (by simpa using A.smul_mem g⁻¹ h)
      simp only [mapFun, hgx, hx, ↓reduceDIte]
      have hf := fB.map_smul g ⟨x, hmem_B x hx⟩
      exact CrossTarget.ext (by simpa using congrArg CrossTarget.sign hf) (Fin.ext (by
        have hv := congrArg (fun z : CrossTarget G m ↦ z.val.1) hf
        change n + 1 + (fB (g • ⟨x, hmem_B x hx⟩)).val.1 =
          n + 1 + (fB ⟨x, hmem_B x hx⟩).val.1
        simpa using hv))
  have hle_res : xind G P ≤ ((n + m + 1 : ℕ) : ℕ∞) :=
    (xind_le_natCast_iff (n + m + 1)).mpr ⟨⟨⟨mapFun, hmono⟩, hsmul⟩⟩
  rwa [← hn, ← hm]

/-- For any `G`-invariant subposets `A, B` of `P` with `A` downward-closed,
`xind G (A ⊔ B : SubMulAction G P) ≤ xind G A + xind G B + 1`. -/
theorem xind_sup_le_of_isLowerSet {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    {A B : SubMulAction G P} (hA : IsLowerSet (A : Set P)) :
    xind G (A ⊔ B : SubMulAction G P) ≤ xind G A + xind G B + 1 := by
  have hle := xind_union_le_of_isLowerSet (restrictSubMulAction_sup_eq_top A B)
    (fun _ _ hxy hy ↦ hA hxy hy)
  rwa [xind_restrictSubMulAction le_sup_left, xind_restrictSubMulAction le_sup_right] at hle

/-- Simplicial `G`-action on the union `K ⊔ L` of two `G`-invariant abstract simplicial
complexes. -/
scoped instance instSupIsSimplicialAction {V G : Type*} [Group G] [MulAction G V]
    {K L : AbstractSimplicialComplex V}
    [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G] :
    (K ⊔ L).IsSimplicialAction G where
  smul_mem g _ hσ := by
    rcases hσ with hK | hL
    · exact Or.inl (AbstractSimplicialComplex.IsSimplicialAction.smul_mem g hK)
    · exact Or.inr (AbstractSimplicialComplex.IsSimplicialAction.smul_mem g hL)

/-- The `G`-invariant face subposet `{ σ : Face X | σ.1 ∈ K }` of a subcomplex `K ≤ X`. -/
def faceSubposetOfLe {V : Type*} (G : Type*) [Group G] [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) :
    SubMulAction G (Face X) where
  carrier := Set.range fun σ : Face K ↦ (⟨σ.1, h σ.2⟩ : Face X)
  smul_mem' := by
    rintro g _ ⟨σ, rfl⟩
    refine ⟨g • σ, Subtype.ext ?_⟩
    simp [coe_smul_face]

@[simp]
theorem mem_faceSubposetOfLe_iff {V : Type*} (G : Type*) [Group G] [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) {σ : Face X} :
    σ ∈ faceSubposetOfLe G h ↔ σ.1 ∈ K :=
  ⟨by rintro ⟨τ, rfl⟩; exact τ.2, fun hK ↦ ⟨⟨σ.1, hK⟩, rfl⟩⟩

/-- Canonical `G`-equivariant order isomorphism between `faceSubposetOfLe G h` and `Face K`. -/
def faceSubposetOfLeIso {V : Type*} (G : Type*) [Group G] [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) :
    EquivariantOrderIso G (faceSubposetOfLe G h) (Face K) where
  toOrderIso :=
    { toFun := fun σ ↦ ⟨σ.1.1, (mem_faceSubposetOfLe_iff G h).mp σ.2⟩
      invFun := fun σ ↦ ⟨⟨σ.1, h σ.2⟩, (mem_faceSubposetOfLe_iff G h).mpr σ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  map_smul' _ _ := rfl

/-- Every subcomplex face subposet `faceSubposetOfLe G h` is downward-closed in `Face X`. -/
theorem isLowerSet_faceSubposetOfLe {V : Type*} (G : Type*) [Group G] [MulAction G V]
    {K X : AbstractSimplicialComplex V} [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction X G] (h : K ≤ X) :
    IsLowerSet (faceSubposetOfLe G h : Set (Face X)) := by
  intro a b hba ha; rw [SetLike.mem_coe, mem_faceSubposetOfLe_iff] at ha ⊢
  exact (K.isRelLowerSet_faces ha).2 hba (X.isRelLowerSet_faces b.2).1

/-- The face subposets of `K` and `L` cover `Face (K ⊔ L)`. -/
theorem faceSubposetOfLe_sup_eq_top {V : Type*} (G : Type*) [Group G] [MulAction G V]
    (K L : AbstractSimplicialComplex V)
    [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G] :
    faceSubposetOfLe G (le_sup_left : K ≤ K ⊔ L) ⊔
        faceSubposetOfLe G (le_sup_right : L ≤ K ⊔ L) = ⊤ :=
  SetLike.ext fun σ ↦ iff_true_intro <| σ.2.imp
    ((mem_faceSubposetOfLe_iff G le_sup_left).mpr ·)
    ((mem_faceSubposetOfLe_iff G le_sup_right).mpr ·)

/-- For any two `G`-invariant simplicial complexes `K` and `L`,
`xind G (Face (K ⊔ L)) ≤ xind G (Face K) + xind G (Face L) + 1`. -/
theorem xind_face_sup_le {V G : Type*} [Group G] [MulAction G V]
    (K L : AbstractSimplicialComplex V)
    [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G] :
    xind G (Face (K ⊔ L)) ≤ xind G (Face K) + xind G (Face L) + 1 := by
  have h1 := xind_union_le_of_isLowerSet (faceSubposetOfLe_sup_eq_top G K L)
    (isLowerSet_faceSubposetOfLe G (le_sup_left : K ≤ K ⊔ L))
  rwa [xind_congr (faceSubposetOfLeIso G (le_sup_left : K ≤ K ⊔ L)),
    xind_congr (faceSubposetOfLeIso G (le_sup_right : L ≤ K ⊔ L))] at h1

/-! ### Zero-index union supremum `mu G` and upper bound `mu G ≤ 2` -/

/-- Supremum `mu G` of `xind G P` over all free `G`-posets `P` (in the same universe as `G`)
covered by two `G`-invariant subposets of cross-index `0`. -/
noncomputable def mu (G : Type u) [Group G] : ℕ∞ :=
  ⨆ (P : Type u) (_ : PartialOrder P) (_ : MulAction G P)
    (_ : CovariantClass G P (· • ·) (· ≤ ·)) (_ : IsFreeAction G P)
    (A : SubMulAction G P) (B : SubMulAction G P)
    (_ : A ⊔ B = ⊤) (_ : xind G A = 0) (_ : xind G B = 0),
    xind G P

theorem mu_def (G : Type u) [Group G] :
    mu G =
      ⨆ (P : Type u) (_ : PartialOrder P) (_ : MulAction G P)
        (_ : CovariantClass G P (· • ·) (· ≤ ·)) (_ : IsFreeAction G P)
        (A : SubMulAction G P) (B : SubMulAction G P)
        (_ : A ⊔ B = ⊤) (_ : xind G A = 0) (_ : xind G B = 0),
        xind G P := by
  simp only [mu]

/-- Any free `G`-poset `P` covered by two cross-index-`0` `G`-subposets satisfies
`xind G P ≤ mu G`. -/
theorem xind_le_mu {G P : Type u} [PartialOrder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (hfree : IsFreeAction G P)
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) (hA : xind G A = 0) (hB : xind G B = 0) :
    xind G P ≤ mu G := by
  rw [mu_def]
  exact le_iSup_of_le P <| le_iSup_of_le ‹PartialOrder P› <|
    le_iSup_of_le ‹MulAction G P› <| le_iSup_of_le ‹CovariantClass G P (· • ·) (· ≤ ·)› <|
    le_iSup_of_le hfree <| le_iSup_of_le A <| le_iSup_of_le B <|
    le_iSup_of_le hcov <| le_iSup_of_le hA <| le_iSup_of_le hB le_rfl

/-- Lower bound `1 ≤ mu G` for every nontrivial group `G`, witnessed by splitting `CrossTarget G 1`
into its two level-`0` and level-`1` subposets. -/
theorem one_le_mu (G : Type u) [Group G] [Nontrivial G] : 1 ≤ mu G := by
  let A : SubMulAction G (CrossTarget G 1) :=
    { carrier := { x | x.val = 0 }, smul_mem' := fun _ _ hx ↦ hx }
  let B : SubMulAction G (CrossTarget G 1) :=
    { carrier := { x | x.val = 1 }, smul_mem' := fun _ _ hx ↦ hx }
  have hcov : A ⊔ B = ⊤ := SetLike.ext fun x ↦ iff_true_intro <| by
    have hv : x.val.1 = 0 ∨ x.val.1 = 1 := by omega
    exact hv.elim (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr (Fin.ext h))
  have hA : xind G A = 0 := xind_eq_zero_iff_exists_constSign.mpr
    ⟨fun x ↦ x.1.sign, fun x y hxy ↦
      congrArg CrossTarget.sign (CrossTarget.eq_of_le_of_val_eq hxy (x.2.trans y.2.symm)),
      fun _ _ ↦ rfl⟩
  have hB : xind G B = 0 := xind_eq_zero_iff_exists_constSign.mpr
    ⟨fun x ↦ x.1.sign, fun x y hxy ↦
      congrArg CrossTarget.sign (CrossTarget.eq_of_le_of_val_eq hxy (x.2.trans y.2.symm)),
      fun _ _ ↦ rfl⟩
  have h1 := xind_crossTarget_eq_of_nontrivial G 1; simp only [Nat.cast_one] at h1; rw [← h1]
  exact xind_le_mu (isFreeAction_crossTarget G 1) hcov hA hB

private structure SandwichSplit (G P : Type*) [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (A B : SubMulAction G P) where
  A' : SubMulAction G P
  D : SubMulAction G P
  U : SubMulAction G P
  cov : (D ⊔ A') ⊔ U = ⊤
  disj_DA : Disjoint D A'
  disj_DU : Disjoint D U
  disj_AU : Disjoint A' U
  le_A' : A ≤ A'
  D_le_B : D ≤ B
  U_le_B : U ≤ B
  exists_A_le : ∀ x ∈ A', ∃ a ∈ A, a ≤ x
  exists_le_A : ∀ x ∈ A', ∃ a ∈ A, x ≤ a
  sA' : A' → G
  sA'_const : ∀ ⦃x y : A'⦄, x ≤ y → sA' x = sA' y
  sA'_smul : ∀ (g : G) (x : A'), sA' (g • x) = g • sA' x
  not_le_AD : ∀ a ∈ A', ∀ d ∈ D, ¬ a ≤ d
  not_le_UA : ∀ u ∈ U, ∀ a ∈ A', ¬ u ≤ a
  not_le_UD : ∀ u ∈ U, ∀ d ∈ D, ¬ u ≤ d

private noncomputable def mkSandwichSplit {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {A B : SubMulAction G P}
    (hcov : A ⊔ B = ⊤) (hA : xind G A = 0) : SandwichSplit G P A B := by
  classical
  let hsA := xind_eq_zero_iff_exists_constSign.mp hA
  let sA : A → G := hsA.choose
  have hsA_const : ∀ ⦃x y : A⦄, x ≤ y → sA x = sA y := hsA.choose_spec.1
  have hsA_smul : ∀ (g : G) (x : A), sA (g • x) = g • sA x := hsA.choose_spec.2
  let B₁ : SubMulAction G P := subMulActionSdiff B A
  have hcov₁ : A ⊔ B₁ = ⊤ := sup_subMulActionSdiff_eq_top hcov
  have hdisj₁ : Disjoint A B₁ := disjoint_subMulActionSdiff A B
  let BA : SubMulAction G P :=
    { carrier := { x : P | x ∈ B₁ ∧ ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≤ x ∧ x ≤ a₂ }
      smul_mem' := fun g x ⟨hxB, a₁, ha₁, a₂, ha₂, h1, h2⟩ ↦
        ⟨B₁.smul_mem g hxB, g • a₁, A.smul_mem g ha₁, g • a₂, A.smul_mem g ha₂,
          smul_le_smul_of_cov g h1, smul_le_smul_of_cov g h2⟩ }
  let A' : SubMulAction G P := A ⊔ BA
  let B'' : SubMulAction G P := subMulActionSdiff B₁ BA
  let U : SubMulAction G P :=
    { carrier := { x : P | x ∈ B'' ∧ ∃ a ∈ A', a ≤ x }
      smul_mem' := fun g x ⟨hxB, a, ha, hax⟩ ↦
        ⟨B''.smul_mem g hxB, g • a, A'.smul_mem g ha, smul_le_smul_of_cov g hax⟩ }
  let D : SubMulAction G P :=
    { carrier := { x : P | x ∈ B'' ∧ ¬ ∃ a ∈ A', a ≤ x }
      smul_mem' := fun g x ⟨hxB, hno⟩ ↦ ⟨B''.smul_mem g hxB, fun ⟨a, ha, hax⟩ ↦
        hno ⟨g⁻¹ • a, A'.smul_mem g⁻¹ ha, (inv_smul_le_iff g a x).mpr hax⟩⟩ }
  have hex_A_le : ∀ x : P, x ∈ A' → ∃ a₁ ∈ A, a₁ ≤ x := fun x hx ↦ by
    rcases hx with hxA | ⟨_, a₁, ha₁, _, _, h1, _⟩ <;> [exact ⟨x, hxA, le_rfl⟩; exact ⟨a₁, ha₁, h1⟩]
  have hex_le_A : ∀ x : P, x ∈ A' → ∃ a₂ ∈ A, x ≤ a₂ := fun x hx ↦ by
    rcases hx with hxA | ⟨_, _, _, a₂, ha₂, _, h2⟩ <;> [exact ⟨x, hxA, le_rfl⟩; exact ⟨a₂, ha₂, h2⟩]
  let sA' : A' → G := fun x ↦
    if hx : x.1 ∈ A then sA ⟨x.1, hx⟩
    else sA ⟨(hex_A_le x.1 x.2).choose, (hex_A_le x.1 x.2).choose_spec.1⟩
  have hsA'_eq_le : ∀ (x : A') {a : P} (ha : a ∈ A), x.1 ≤ a → sA' x = sA ⟨a, ha⟩ :=
    fun x a ha hxa ↦ by
      by_cases hx : x.1 ∈ A
      · simp only [sA', hx, ↓reduceDIte]; exact hsA_const (x := ⟨x.1, hx⟩) (y := ⟨a, ha⟩) hxa
      · simp only [sA', hx, ↓reduceDIte]; have hc := (hex_A_le x.1 x.2).choose_spec
        exact hsA_const (x := ⟨_, hc.1⟩) (y := ⟨a, ha⟩) (hc.2.trans hxa)
  have hsA'_eq_ge : ∀ (x : A') {a : P} (ha : a ∈ A), a ≤ x.1 → sA' x = sA ⟨a, ha⟩ :=
    fun x a ha hax ↦ by
      by_cases hx : x.1 ∈ A
      · simp only [sA', hx, ↓reduceDIte]
        exact (hsA_const (x := ⟨a, ha⟩) (y := ⟨x.1, hx⟩) hax).symm
      · simp only [sA', hx, ↓reduceDIte]; have hc := (hex_A_le x.1 x.2).choose_spec
        obtain ⟨a₂, ha₂, hxa₂⟩ := hex_le_A x.1 x.2
        exact (hsA_const (x := ⟨_, hc.1⟩) (y := ⟨a₂, ha₂⟩) (hc.2.trans hxa₂)).trans
          (hsA_const (x := ⟨a, ha⟩) (y := ⟨a₂, ha₂⟩) (hax.trans hxa₂)).symm
  have hsA'_const : ∀ ⦃x y : A'⦄, x ≤ y → sA' x = sA' y := fun x y hxy ↦ by
    obtain ⟨a₁, ha₁, h1⟩ := hex_A_le x.1 x.2; obtain ⟨a₂, ha₂, h2⟩ := hex_le_A y.1 y.2
    exact (hsA'_eq_ge x ha₁ h1).trans ((hsA_const (x := ⟨a₁, ha₁⟩) (y := ⟨a₂, ha₂⟩)
      (h1.trans ((show (x : P) ≤ y from hxy).trans h2))).trans (hsA'_eq_le y ha₂ h2).symm)
  have hsA'_smul : ∀ (g : G) (x : A'), sA' (g • x) = g • sA' x := fun g x ↦ by
    obtain ⟨a, ha, hax⟩ := hex_A_le x.1 x.2
    exact (hsA'_eq_ge (g • x) (A.smul_mem g ha) (smul_le_smul_of_cov g hax)).trans
      ((hsA_smul g ⟨a, ha⟩).trans (congrArg (g • ·) (hsA'_eq_ge x ha hax).symm))
  have hB''_sub : ∀ {x : P}, x ∈ B'' → x ∈ B₁ ∧ x ∉ BA := fun hx ↦ mem_subMulActionSdiff_iff.mp hx
  refine
    { A' := A', D := D, U := U, cov := ?_, disj_DA := ?_, disj_DU := ?_, disj_AU := ?_,
      le_A' := le_sup_left,
      D_le_B := fun _ hx ↦ (mem_subMulActionSdiff_iff.mp (hB''_sub hx.1).1).1,
      U_le_B := fun _ hx ↦ (mem_subMulActionSdiff_iff.mp (hB''_sub hx.1).1).1,
      exists_A_le := hex_A_le, exists_le_A := hex_le_A,
      sA' := sA', sA'_const := hsA'_const, sA'_smul := hsA'_smul,
      not_le_AD := fun a ha d hd had ↦ hd.2 ⟨a, ha, had⟩,
      not_le_UA := fun u hu a ha hua ↦ by
        obtain ⟨a₁, ha₁, ha₁u⟩ := hex_A_le _ hu.2.choose_spec.1
        obtain ⟨a₂, ha₂, ha₂a⟩ := hex_le_A a ha
        exact (hB''_sub hu.1).2 ⟨(hB''_sub hu.1).1, a₁, ha₁, a₂, ha₂,
          ha₁u.trans hu.2.choose_spec.2, hua.trans ha₂a⟩,
      not_le_UD := fun u hu d hd hud ↦ by
        obtain ⟨a, ha, hau⟩ := hu.2; exact hd.2 ⟨a, ha, hau.trans hud⟩ }
  · refine SetLike.ext fun x ↦ iff_true_intro ?_
    by_cases hxA : x ∈ A
    · exact Or.inl (Or.inr (Or.inl hxA))
    · have hxB₁ : x ∈ B₁ := ((hcov₁ ▸ trivial : x ∈ A ⊔ B₁) : x ∈ A ∨ x ∈ B₁).resolve_left hxA
      by_cases hxBA : x ∈ BA
      · exact Or.inl (Or.inr (Or.inr hxBA))
      · have hxB'' : x ∈ B'' := mem_subMulActionSdiff_iff.mpr ⟨hxB₁, hxBA⟩
        by_cases hex : ∃ a ∈ A', a ≤ x
        · exact Or.inr ⟨hxB'', hex⟩
        · exact Or.inl (Or.inl ⟨hxB'', hex⟩)
  · rw [disjoint_subMulAction_iff]; rintro x ⟨⟨hxB'', _⟩, hxA | hxBA⟩
    · exact disjoint_subMulAction_iff.mp hdisj₁ x ⟨hxA, (hB''_sub hxB'').1⟩
    · exact (hB''_sub hxB'').2 hxBA
  · rw [disjoint_subMulAction_iff]; rintro x ⟨⟨_, hno⟩, ⟨_, hex⟩⟩; exact hno hex
  · rw [disjoint_subMulAction_iff]; rintro x ⟨hxA | hxBA, ⟨hxB'', _⟩⟩
    · exact disjoint_subMulAction_iff.mp hdisj₁ x ⟨hxA, (hB''_sub hxB'').1⟩
    · exact (hB''_sub hxB'').2 hxBA

/-- If a `G`-poset `P` is covered by two `G`-invariant subposets `A` and `B` of cross-index `0`,
then `xind G P ≤ 2`. -/
theorem xind_le_two_of_union_zero {G P : Type*} [PartialOrder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {A B : SubMulAction G P}
    (hcov : A ⊔ B = ⊤) (hA : xind G A = 0) (hB : xind G B = 0) :
    xind G P ≤ 2 := by
  classical
  let sp := mkSandwichSplit hcov hA
  obtain ⟨sB, hsB_const, hsB_smul⟩ := xind_eq_zero_iff_exists_constSign.mp hB
  have hcov_sp : ∀ x : P, x ∈ sp.D ∨ x ∈ sp.A' ∨ x ∈ sp.U := fun x ↦ by
    rcases (sp.cov ▸ trivial : x ∈ (sp.D ⊔ sp.A') ⊔ sp.U) with (hD | hA') | hU
    · exact Or.inl hD
    · exact Or.inr (Or.inl hA')
    · exact Or.inr (Or.inr hU)
  let mapFun : P → CrossTarget G 2 := fun x ↦
    if hxD : x ∈ sp.D then ⟨sB ⟨x, sp.D_le_B hxD⟩, 0⟩
    else if hxA : x ∈ sp.A' then ⟨sp.sA' ⟨x, hxA⟩, 1⟩
    else ⟨sB ⟨x, sp.U_le_B (((hcov_sp x).resolve_left hxD).resolve_left hxA)⟩, 2⟩
  have hmono : Monotone mapFun := fun x y hxy ↦ by
    by_cases hxD : x ∈ sp.D
    · by_cases hyD : y ∈ sp.D
      · simp only [mapFun, hxD, hyD, ↓reduceDIte]
        exact Or.inl (CrossTarget.ext (hsB_const (x := ⟨x, sp.D_le_B hxD⟩)
          (y := ⟨y, sp.D_le_B hyD⟩) hxy) rfl)
      · by_cases hyA : y ∈ sp.A' <;> exact Or.inr (by simp [mapFun, hxD, hyD, hyA])
    · by_cases hxA : x ∈ sp.A'
      · by_cases hyD : y ∈ sp.D
        · exact False.elim (sp.not_le_AD x hxA y hyD hxy)
        · by_cases hyA : y ∈ sp.A'
          · simp only [mapFun, hxD, hxA, hyD, hyA, ↓reduceDIte]
            exact Or.inl (CrossTarget.ext (sp.sA'_const (x := ⟨x, hxA⟩) (y := ⟨y, hyA⟩) hxy) rfl)
          · exact Or.inr (by simp [mapFun, hxD, hxA, hyD, hyA])
      · have hxU := ((hcov_sp x).resolve_left hxD).resolve_left hxA
        by_cases hyD : y ∈ sp.D
        · exact False.elim (sp.not_le_UD x hxU y hyD hxy)
        · by_cases hyA : y ∈ sp.A'
          · exact False.elim (sp.not_le_UA x hxU y hyA hxy)
          · simp only [mapFun, hxD, hxA, hyD, hyA, ↓reduceDIte]
            exact Or.inl (CrossTarget.ext (hsB_const (x := ⟨x, sp.U_le_B hxU⟩)
              (y := ⟨y, sp.U_le_B (((hcov_sp y).resolve_left hyD).resolve_left hyA)⟩) hxy) rfl)
  have hsmul : ∀ (g : G) (x : P), mapFun (g • x) = g • mapFun x := fun g x ↦ by
    by_cases hxD : x ∈ sp.D
    · have hgxD : g • x ∈ sp.D := sp.D.smul_mem g hxD
      simp only [mapFun, hgxD, hxD, ↓reduceDIte]
      exact CrossTarget.ext (hsB_smul g ⟨x, sp.D_le_B hxD⟩) rfl
    · have hgxD : g • x ∉ sp.D := fun h ↦ hxD (by simpa using sp.D.smul_mem g⁻¹ h)
      by_cases hxA : x ∈ sp.A'
      · have hgxA : g • x ∈ sp.A' := sp.A'.smul_mem g hxA
        simp only [mapFun, hgxD, hgxA, hxD, hxA, ↓reduceDIte]
        exact CrossTarget.ext (sp.sA'_smul g ⟨x, hxA⟩) rfl
      · have hgxA : g • x ∉ sp.A' := fun h ↦ hxA (by simpa using sp.A'.smul_mem g⁻¹ h)
        have hxU := ((hcov_sp x).resolve_left hxD).resolve_left hxA
        simp only [mapFun, hgxD, hgxA, hxD, hxA, ↓reduceDIte]
        exact CrossTarget.ext (hsB_smul g ⟨x, sp.U_le_B hxU⟩) rfl
  exact (xind_le_natCast_iff 2).mpr ⟨⟨⟨mapFun, hmono⟩, hsmul⟩⟩

/-- For every group `G`, `mu G ≤ 2`. -/
theorem mu_le_two (G : Type u) [Group G] : mu G ≤ 2 := by
  rw [mu_def]
  exact iSup_le fun P ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun hcov ↦ iSup_le fun hA ↦ iSup_le fun hB ↦
      xind_le_two_of_union_zero hcov hA hB

/-! ### Order-two groups have `mu G = 1` -/

private lemma exists_union_split_card_two {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (hG : ENat.card G = 2)
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) (hA : xind G A = 0) (hB : xind G B = 0) :
    ∃ X Y : SubMulAction G P, X ⊔ Y = ⊤ ∧ Disjoint X Y ∧ xind G X = 0 ∧ xind G Y = 0 ∧
      (∀ x ∈ X, ∀ y ∈ Y, ¬ y ≤ x) ∧
      ∀ x ∈ X, (x ∈ B ∧ ¬ ∃ a ∈ A, a ≤ x) ∨ ∃ a ∈ A, x ≤ a := by
  classical
  obtain ⟨τ, hτ_ne, hτ_sq, hG_dich⟩ := exists_invol_of_enatCard_eq_two hG
  let sp := mkSandwichSplit hcov hA
  obtain ⟨sB, hsB_const, hsB_smul⟩ := xind_eq_zero_iff_exists_constSign.mp hB
  have hcov_sp : ∀ x : P, x ∈ sp.D ∨ x ∈ sp.A' ∨ x ∈ sp.U := fun x ↦ by
    rcases (sp.cov ▸ trivial : x ∈ (sp.D ⊔ sp.A') ⊔ sp.U) with (hD | hA') | hU
    · exact Or.inl hD
    · exact Or.inr (Or.inl hA')
    · exact Or.inr (Or.inr hU)
  have hdisj_DA := disjoint_subMulAction_iff.mp sp.disj_DA
  have hdisj_DU := disjoint_subMulAction_iff.mp sp.disj_DU
  have hdisj_AU := disjoint_subMulAction_iff.mp sp.disj_AU
  have hτ_mul : ∀ c : G, τ * (τ * c) = c := fun c ↦ by rw [← mul_assoc, hτ_sq, one_mul]
  have hmul_τ : ∀ a b : G, τ * a = b ↔ a = τ * b :=
    fun a b ↦ ⟨fun h ↦ by rw [← h, hτ_mul], fun h ↦ by rw [h, hτ_mul]⟩
  have hsB_τ : ∀ (x : P) (hx : x ∈ B),
      sB ⟨τ • x, B.smul_mem τ hx⟩ = τ * sB ⟨x, hx⟩ := fun x hx ↦ hsB_smul τ ⟨x, hx⟩
  have hsA'_τ : ∀ (x : P) (hx : x ∈ sp.A'),
      sp.sA' ⟨τ • x, sp.A'.smul_mem τ hx⟩ = τ * sp.sA' ⟨x, hx⟩ := fun x hx ↦ sp.sA'_smul τ ⟨x, hx⟩
  let aboveD (c : G) (x : P) : Prop :=
    ∃ d : P, ∃ hd : d ∈ sp.D, sB ⟨d, sp.D_le_B hd⟩ = c ∧ d ≤ x
  have hτ_invol : ∀ y : P, τ • (τ • y) = y := fun y ↦ by rw [← mul_smul, hτ_sq, one_smul]
  have habove_mp : ∀ (c : G) (x : P), aboveD c (τ • x) → aboveD (τ * c) x := by
    rintro c x ⟨d, hd, hsd, hdx⟩
    refine ⟨τ • d, sp.D.smul_mem τ hd, by rw [hsB_τ d (sp.D_le_B hd), hsd], ?_⟩
    have h1 := smul_le_smul_of_cov τ hdx; simpa [smul_smul, hτ_sq] using h1
  have habove_τ : ∀ (c : G) (x : P), aboveD c (τ • x) ↔ aboveD (τ * c) x := fun c x ↦
    ⟨habove_mp c x, fun h ↦ by
      have h1 := habove_mp (τ * c) (τ • x) (by rwa [hτ_invol]); rwa [hτ_mul] at h1⟩
  let Xpart (c : G) (x : P) : Prop :=
    (∃ hx : x ∈ sp.D, sB ⟨x, sp.D_le_B hx⟩ = c) ∨
      (∃ hx : x ∈ sp.A', sp.sA' ⟨x, hx⟩ = c ∧ ¬ aboveD (τ * c) x)
  let Ypart (c : G) (x : P) : Prop :=
    (∃ hx : x ∈ sp.U, sB ⟨x, sp.U_le_B hx⟩ = c) ∨
      (∃ hx : x ∈ sp.A', sp.sA' ⟨x, hx⟩ = τ * c ∧ aboveD c x)
  have hX_mp : ∀ (c : G) (x : P), Xpart c (τ • x) → Xpart (τ * c) x := by
    rintro c x (⟨hx, hs⟩ | ⟨hx, hs, hno⟩)
    · have hx' : x ∈ sp.D := by simpa [hτ_invol] using sp.D.smul_mem τ hx
      refine Or.inl ⟨hx', (hmul_τ _ _).mp ?_⟩; rw [← hsB_τ x (sp.D_le_B hx')]; exact hs
    · have hx' : x ∈ sp.A' := by simpa [hτ_invol] using sp.A'.smul_mem τ hx
      refine Or.inr ⟨hx', (hmul_τ _ _).mp ?_, fun h ↦ hno ?_⟩
      · rw [← hsA'_τ x hx']; exact hs
      · exact (habove_τ (τ * c) x).mpr (by simpa [hτ_mul] using h)
  have hX_τ : ∀ (c : G) (x : P), Xpart c (τ • x) ↔ Xpart (τ * c) x := fun c x ↦
    ⟨hX_mp c x, fun h ↦ by
      have h1 := hX_mp (τ * c) (τ • x) (by rwa [hτ_invol]); rwa [hτ_mul] at h1⟩
  have hY_mp : ∀ (c : G) (x : P), Ypart c (τ • x) → Ypart (τ * c) x := by
    rintro c x (⟨hx, hs⟩ | ⟨hx, hs, hab⟩)
    · have hx' : x ∈ sp.U := by simpa [hτ_invol] using sp.U.smul_mem τ hx
      refine Or.inl ⟨hx', (hmul_τ _ _).mp ?_⟩; rw [← hsB_τ x (sp.U_le_B hx')]; exact hs
    · have hx' : x ∈ sp.A' := by simpa [hτ_invol] using sp.A'.smul_mem τ hx
      refine Or.inr ⟨hx', ?_, (habove_τ c x).mp hab⟩
      rw [hsA'_τ x hx'] at hs; exact (hmul_τ _ _).mp hs
  have hY_τ : ∀ (c : G) (x : P), Ypart c (τ • x) ↔ Ypart (τ * c) x := fun c x ↦
    ⟨hY_mp c x, fun h ↦ by
      have h1 := hY_mp (τ * c) (τ • x) (by rwa [hτ_invol]); rwa [hτ_mul] at h1⟩
  let X : SubMulAction G P :=
    { carrier := { x : P | Xpart 1 x ∨ Xpart τ x }
      smul_mem' := fun g x hx ↦ by
        rcases hG_dich g with rfl | hgt
        · simpa using hx
        · rw [hgt]; rcases hx with h1 | hτ
          · exact Or.inr ((hX_τ τ x).mpr (by simpa [hτ_sq] using h1))
          · exact Or.inl ((hX_τ 1 x).mpr (by simpa using hτ)) }
  let Y : SubMulAction G P :=
    { carrier := { x : P | Ypart 1 x ∨ Ypart τ x }
      smul_mem' := fun g x hx ↦ by
        rcases hG_dich g with rfl | hgt
        · simpa using hx
        · rw [hgt]; rcases hx with h1 | hτ
          · exact Or.inr ((hY_τ τ x).mpr (by simpa [hτ_sq] using h1))
          · exact Or.inl ((hY_τ 1 x).mpr (by simpa using hτ)) }
  have hX_disj : ∀ x : P, ¬ (Xpart 1 x ∧ Xpart τ x) := by
    rintro x ⟨⟨hxD, hs1⟩ | ⟨hxA, hs1, _⟩, ⟨hxD', hsτ⟩ | ⟨hxA', hsτ, _⟩⟩
    · exact hτ_ne (hsτ.symm.trans hs1)
    · exact hdisj_DA x ⟨hxD, hxA'⟩
    · exact hdisj_DA x ⟨hxD', hxA⟩
    · exact hτ_ne (hsτ.symm.trans hs1)
  have hY_disj : ∀ x : P, ¬ (Ypart 1 x ∧ Ypart τ x) := by
    rintro x ⟨⟨hxU, hs1⟩ | ⟨hxA, hsτ, _⟩, ⟨hxU', hsτ'⟩ | ⟨hxA', hs1, _⟩⟩
    · exact hτ_ne (hsτ'.symm.trans hs1)
    · exact hdisj_AU x ⟨hxA', hxU⟩
    · exact hdisj_AU x ⟨hxA, hxU'⟩
    · simp only [mul_one, hτ_sq] at hsτ hs1; exact hτ_ne (hsτ.symm.trans hs1)
  have hXY_part_disj : ∀ (c c' : G) (x : P), ¬ (Xpart c x ∧ Ypart c' x) := by
    rintro c c' x ⟨⟨hxD, _⟩ | ⟨hxA, hsc, hno⟩, ⟨hxU, _⟩ | ⟨hxA', hsc', hab⟩⟩
    · exact hdisj_DU x ⟨hxD, hxU⟩
    · exact hdisj_DA x ⟨hxD, hxA'⟩
    · exact hdisj_AU x ⟨hxA, hxU⟩
    · have hcc' : τ * c = c' := by rw [← hsc, hsc', hτ_mul]
      exact hno (hcc' ▸ hab)
  have hXY_disj : Disjoint X Y := disjoint_subMulAction_iff.mpr fun x ⟨hX, hY⟩ ↦ by
    rcases hX with h1 | hτ <;> rcases hY with hy1 | hyτ <;>
      exact hXY_part_disj _ _ x ⟨‹_›, ‹_›⟩
  have hXY_cov : X ⊔ Y = ⊤ := SetLike.ext fun x ↦ iff_true_intro <| by
    rcases hcov_sp x with hxD | hxA | hxU
    · rcases hG_dich (sB ⟨x, sp.D_le_B hxD⟩) with h | h <;>
        [exact Or.inl (Or.inl (Or.inl ⟨hxD, h⟩)); exact Or.inl (Or.inr (Or.inl ⟨hxD, h⟩))]
    · rcases hG_dich (sp.sA' ⟨x, hxA⟩) with h | h
      · by_cases hab : aboveD τ x
        · exact Or.inr (Or.inr (Or.inr ⟨hxA, by simpa [hτ_sq] using h, hab⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hxA, h, by simpa using hab⟩))
      · by_cases hab : aboveD 1 x
        · exact Or.inr (Or.inl (Or.inr ⟨hxA, by simpa using h, hab⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨hxA, h, by simpa [hτ_sq] using hab⟩))
    · rcases hG_dich (sB ⟨x, sp.U_le_B hxU⟩) with h | h <;>
        [exact Or.inr (Or.inl (Or.inl ⟨hxU, h⟩)); exact Or.inr (Or.inr (Or.inl ⟨hxU, h⟩))]
  have hno_X1_Xτ : ∀ ⦃x y : P⦄, Xpart 1 x → Xpart τ y → ¬ x ≤ y := by
    rintro x y (⟨hxD, hs1⟩ | ⟨hxA, hs1, _⟩) (⟨hyD, hsτ⟩ | ⟨hyA, hsτ, hno⟩) hxy
    · exact hτ_ne (hsτ.symm.trans ((hsB_const (x := ⟨x, sp.D_le_B hxD⟩)
        (y := ⟨y, sp.D_le_B hyD⟩) hxy).symm.trans hs1))
    · simp only [hτ_sq] at hno; exact hno ⟨x, hxD, hs1, hxy⟩
    · exact sp.not_le_AD x hxA y hyD hxy
    · exact hτ_ne (hsτ.symm.trans ((sp.sA'_const (x := ⟨x, hxA⟩)
        (y := ⟨y, hyA⟩) hxy).symm.trans hs1))
  have hno_Y1_Yτ : ∀ ⦃x y : P⦄, Ypart 1 x → Ypart τ y → ¬ x ≤ y := by
    rintro x y (⟨hxU, hs1⟩ | ⟨hxA, hsτ, hab⟩) (⟨hyU, hsτ'⟩ | ⟨hyA, hs1, _⟩) hxy
    · exact hτ_ne (hsτ'.symm.trans ((hsB_const (x := ⟨x, sp.U_le_B hxU⟩)
        (y := ⟨y, sp.U_le_B hyU⟩) hxy).symm.trans hs1))
    · exact sp.not_le_UA x hxU y hyA hxy
    · obtain ⟨d, hd, hsd, hdx⟩ := hab
      exact hτ_ne (hsτ'.symm.trans ((hsB_const (x := ⟨d, sp.D_le_B hd⟩)
        (y := ⟨y, sp.U_le_B hyU⟩) (hdx.trans hxy)).symm.trans hsd))
    · simp only [mul_one, hτ_sq] at hsτ hs1
      exact hτ_ne (hsτ.symm.trans ((sp.sA'_const (x := ⟨x, hxA⟩) (y := ⟨y, hyA⟩) hxy).trans hs1))
  have hno_Y_X1 : ∀ ⦃x y : P⦄, Xpart 1 x → y ∈ Y → ¬ y ≤ x := by
    rintro x y (⟨hxD, _⟩ | ⟨hxA, hs1, hno⟩) hy hyx
    · rcases hy with (⟨hyU, _⟩ | ⟨hyA, _⟩) | (⟨hyU, _⟩ | ⟨hyA, _⟩) <;>
        first | exact sp.not_le_UD y hyU x hxD hyx | exact sp.not_le_AD y hyA x hxD hyx
    · rcases hy with (⟨hyU, _⟩ | ⟨hyA, hsτ, _⟩) | (⟨hyU, _⟩ | ⟨hyA, _, hab⟩)
      · exact sp.not_le_UA y hyU x hxA hyx
      · simp only [mul_one] at hsτ
        exact hτ_ne (hsτ.symm.trans ((sp.sA'_const (x := ⟨y, hyA⟩) (y := ⟨x, hxA⟩) hyx).trans hs1))
      · exact sp.not_le_UA y hyU x hxA hyx
      · obtain ⟨d, hd, hsd, hdy⟩ := hab
        simp only [mul_one] at hno; exact hno ⟨d, hd, hsd, hdy.trans hyx⟩
  have hx0_of : ∀ (S : SubMulAction G P) (P₁ Pτ : P → Prop),
      (∀ x, x ∈ S ↔ P₁ x ∨ Pτ x) → (∀ x, ¬ (P₁ x ∧ Pτ x)) →
      (∀ ⦃x y⦄, P₁ x → Pτ y → ¬ x ≤ y) →
      (∀ x, P₁ (τ • x) ↔ Pτ x) → (∀ x, Pτ (τ • x) ↔ P₁ x) → xind G S = 0 := by
    intro S P₁ Pτ hS hdisj hno h1τ hτ1
    refine xind_eq_zero_iff_exists_constSign.mpr ⟨fun x ↦ if P₁ x.1 then 1 else τ, ?_, ?_⟩
    · intro x y hxy
      rcases (hS x.1).mp x.2 with hx1 | hxτ <;> rcases (hS y.1).mp y.2 with hy1 | hyτ
      · simp [hx1, hy1]
      · exact False.elim (hno hx1 hyτ hxy)
      · exact False.elim (hno ((h1τ x.1).mpr hxτ) ((hτ1 y.1).mpr hy1) (smul_le_smul_of_cov τ hxy))
      · have hx_n1 : ¬ P₁ x.1 := fun h ↦ hdisj x.1 ⟨h, hxτ⟩
        have hy_n1 : ¬ P₁ y.1 := fun h ↦ hdisj y.1 ⟨h, hyτ⟩
        simp [hx_n1, hy_n1]
    · intro g x; rcases hG_dich g with rfl | hgt
      · simp
      · rw [hgt]; rcases (hS x.1).mp x.2 with hx1 | hxτ
        · have hn1 : ¬ P₁ (τ • x.1) := fun h ↦ hdisj (τ • x.1) ⟨h, (hτ1 x.1).mpr hx1⟩
          change (if P₁ (τ • x.1) then 1 else τ) = τ * (if P₁ x.1 then 1 else τ); simp [hx1, hn1]
        · have hx' : P₁ (τ • x.1) := (h1τ x.1).mpr hxτ
          have hn1 : ¬ P₁ x.1 := fun h ↦ hdisj x.1 ⟨h, hxτ⟩
          change (if P₁ (τ • x.1) then 1 else τ) = τ * (if P₁ x.1 then 1 else τ)
          simp [hx', hn1, hτ_sq]
  refine ⟨X, Y, hXY_cov, hXY_disj,
    hx0_of X (Xpart 1) (Xpart τ) (fun _ ↦ Iff.rfl) hX_disj hno_X1_Xτ
      (fun x ↦ by simpa using hX_τ 1 x) (fun x ↦ by simpa [hτ_sq] using hX_τ τ x),
    hx0_of Y (Ypart 1) (Ypart τ) (fun _ ↦ Iff.rfl) hY_disj hno_Y1_Yτ
      (fun x ↦ by simpa using hY_τ 1 x) (fun x ↦ by simpa [hτ_sq] using hY_τ τ x), ?_, ?_⟩
  · intro x hx y hy hyx; rcases hx with hx1 | hxτ
    · exact hno_Y_X1 hx1 hy hyx
    · exact hno_Y_X1 ((hX_τ 1 x).mpr (by simpa using hxτ)) (Y.smul_mem τ hy)
        (smul_le_smul_of_cov τ hyx)
  · rintro x ((⟨hxD, _⟩ | ⟨hxA, _⟩) | (⟨hxD, _⟩ | ⟨hxA, _⟩)) <;>
      first
      | exact Or.inl ⟨sp.D_le_B hxD, fun ⟨a, ha, hax⟩ ↦ sp.not_le_AD a (sp.le_A' ha) x hxD hax⟩
      | exact Or.inr (sp.exists_le_A x hxA)

/-- If `ENat.card G = 2` and `P` is covered by two `G`-invariant subposets `A` and `B` of
cross-index `0`, then `xind G P ≤ 1`. -/
theorem xind_le_one_of_union_zero_card_two {G P : Type*} [PartialOrder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (hG : ENat.card G = 2)
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) (hA : xind G A = 0) (hB : xind G B = 0) :
    xind G P ≤ 1 := by
  obtain ⟨X, Y, hXY_cov, _, hX0, hY0, hno, _⟩ := exists_union_split_card_two hG hcov hA hB
  have hX_low : IsLowerSet (X : Set P) := fun a b hba ha ↦
    ((hXY_cov ▸ trivial : b ∈ X ⊔ Y) : b ∈ X ∨ b ∈ Y).resolve_right (fun hbY ↦ hno a ha b hbY hba)
  have hle := xind_union_le_of_isLowerSet hXY_cov hX_low
  rw [hX0, hY0] at hle
  simpa using hle

/-- For any group `G` of cardinality `2`, `mu G = 1`. -/
theorem mu_eq_one_of_card_two (G : Type u) [Group G] (hG : ENat.card G = 2) : mu G = 1 := by
  obtain ⟨τ, hτ_ne, _⟩ := exists_invol_of_enatCard_eq_two hG
  have _ : Nontrivial G := ⟨⟨τ, 1, hτ_ne⟩⟩
  refine le_antisymm ?_ (one_le_mu G)
  rw [mu_def]
  exact iSup_le fun P ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun hcov ↦ iSup_le fun hA ↦ iSup_le fun hB ↦
      xind_le_one_of_union_zero_card_two hG hcov hA hB

/-- Over `Multiplicative (ZMod 2)`, `mu (Multiplicative (ZMod 2)) = 1`. -/
theorem mu_multiplicative_zmod_two : mu (Multiplicative (ZMod 2)) = 1 :=
  mu_eq_one_of_card_two (Multiplicative (ZMod 2)) (enatCard_multiplicative_zmod 2)

/-! ### Minimal-step-chain move-down decomposition -/

private inductive HasStepChain {G A : Type*} [Preorder A] [SMul G G] [SMul G A] {m : ℕ}
    (ψ : EquivariantOrderHom G A (CrossTarget G m)) : ℕ → A → Prop
  | zero (x : A) : HasStepChain ψ 0 x
  | succ {k : ℕ} {x y : A} (hxy : x < y) (hval : (ψ x).val < (ψ y).val)
      (hx : HasStepChain ψ k x) : HasStepChain ψ (k + 1) y

private lemma hasStepChain_le_val {G A : Type*} [Preorder A] [SMul G G] [SMul G A] {m : ℕ}
    {ψ : EquivariantOrderHom G A (CrossTarget G m)} {k : ℕ} {x : A}
    (h : HasStepChain ψ k x) : k ≤ (ψ x).val.1 := by
  induction h with
  | zero _ => exact Nat.zero_le _
  | succ _ hval _ ih => have hlt : (ψ _).val.1 < (ψ _).val.1 := hval; omega

private lemma hasStepChain_smul {G A : Type*} [Preorder A] [Group G] [MulAction G A]
    [CovariantClass G A (· • ·) (· ≤ ·)] {m : ℕ}
    {ψ : EquivariantOrderHom G A (CrossTarget G m)} (g : G) {k : ℕ} {x : A}
    (h : HasStepChain ψ k x) : HasStepChain ψ k (g • x) := by
  induction h with
  | zero y => exact HasStepChain.zero (g • y)
  | succ hxy hval _ ih =>
    refine HasStepChain.succ (smul_lt_smul_of_cov g hxy) ?_ ih
    simpa [ψ.map_smul] using hval

private noncomputable def stepRankSet {G A : Type*} [Preorder A] [SMul G G] [SMul G A] {m : ℕ}
    (ψ : EquivariantOrderHom G A (CrossTarget G m)) (x : A) : Finset ℕ :=
  @Finset.filter ℕ (HasStepChain ψ · x) (Classical.decPred _) (Finset.range (m + 1))

private lemma zero_mem_stepRankSet {G A : Type*} [Preorder A] [SMul G G] [SMul G A] {m : ℕ}
    (ψ : EquivariantOrderHom G A (CrossTarget G m)) (x : A) : 0 ∈ stepRankSet ψ x :=
  (@Finset.mem_filter ℕ (HasStepChain ψ · x) (Classical.decPred _) _ _).mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos m), HasStepChain.zero x⟩

private noncomputable def stepRank {G A : Type*} [Preorder A] [SMul G G] [SMul G A] {m : ℕ}
    (ψ : EquivariantOrderHom G A (CrossTarget G m)) (x : A) : ℕ :=
  (stepRankSet ψ x).max' ⟨0, zero_mem_stepRankSet ψ x⟩

private lemma stepRank_le {G A : Type*} [Preorder A] [SMul G G] [SMul G A] {m : ℕ}
    (ψ : EquivariantOrderHom G A (CrossTarget G m)) (x : A) : stepRank ψ x ≤ m := by
  classical
  have hmem := (@Finset.mem_filter ℕ (HasStepChain ψ · x) (Classical.decPred _) _ _).mp
    (Finset.max'_mem (stepRankSet ψ x) ⟨0, zero_mem_stepRankSet ψ x⟩)
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)

private lemma hasStepChain_stepRank {G A : Type*} [Preorder A] [SMul G G] [SMul G A] {m : ℕ}
    (ψ : EquivariantOrderHom G A (CrossTarget G m)) (x : A) :
    HasStepChain ψ (stepRank ψ x) x := by
  classical
  exact ((@Finset.mem_filter ℕ (HasStepChain ψ · x) (Classical.decPred _) _ _).mp
    (Finset.max'_mem (stepRankSet ψ x) ⟨0, zero_mem_stepRankSet ψ x⟩)).2

private lemma le_stepRank_of_hasStepChain {G A : Type*} [Preorder A] [SMul G G] [SMul G A]
    {m : ℕ} {ψ : EquivariantOrderHom G A (CrossTarget G m)} {k : ℕ} {x : A}
    (h : HasStepChain ψ k x) : k ≤ stepRank ψ x := by
  classical
  have hk_lt : k < m + 1 := Nat.lt_succ_of_le ((hasStepChain_le_val h).trans (Fin.is_le _))
  exact Finset.le_max' (stepRankSet ψ x) k
    ((@Finset.mem_filter ℕ (HasStepChain ψ · x) (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_range.mpr hk_lt, h⟩)

private lemma stepRank_smul {G A : Type*} [Preorder A] [Group G] [MulAction G A]
    [CovariantClass G A (· • ·) (· ≤ ·)] {m : ℕ}
    (ψ : EquivariantOrderHom G A (CrossTarget G m)) (g : G) (x : A) :
    stepRank ψ (g • x) = stepRank ψ x := by
  refine le_antisymm ?_
    (le_stepRank_of_hasStepChain (hasStepChain_smul g (hasStepChain_stepRank ψ x)))
  have h1 := hasStepChain_smul g⁻¹ (hasStepChain_stepRank ψ (g • x))
  rw [inv_smul_smul] at h1
  exact le_stepRank_of_hasStepChain h1

private lemma stepRank_lt_of_val_lt {G A : Type*} [Preorder A] [SMul G G] [SMul G A] {m : ℕ}
    (ψ : EquivariantOrderHom G A (CrossTarget G m)) {x y : A} (hxy : x ≤ y)
    (hlt : (ψ x).val < (ψ y).val) : stepRank ψ x < stepRank ψ y :=
  le_stepRank_of_hasStepChain (HasStepChain.succ
    (lt_iff_le_not_ge.mpr ⟨hxy, fun hyx ↦ hlt.not_ge (CrossTarget.val_mono (ψ.monotone hyx))⟩)
    hlt (hasStepChain_stepRank ψ x))

private lemma stepRank_mono {G A : Type*} [Preorder A] [SMul G G] [SMul G A] {m : ℕ}
    (ψ : EquivariantOrderHom G A (CrossTarget G m)) {x y : A} (hxy : x ≤ y) :
    stepRank ψ x ≤ stepRank ψ y := by
  rcases eq_or_lt_of_le (CrossTarget.val_mono (ψ.monotone hxy)) with heq | hlt
  · have hch := hasStepChain_stepRank ψ x
    generalize hr : stepRank ψ x = r at hch
    cases hch with
    | zero => exact Nat.zero_le _
    | succ hzx hval hz =>
      exact le_stepRank_of_hasStepChain (HasStepChain.succ (lt_of_lt_of_le hzx hxy) (heq ▸ hval) hz)
  · exact Nat.le_of_lt (stepRank_lt_of_val_lt ψ hxy hlt)

/-- Any `G`-poset `A` with `xind G A ≤ m` admits a `G`-invariant partition `A = A_0 ⊔ ... ⊔ A_m`
into cross-index-`0` blocks with no relation `y ≤ x` for `x ∈ A_i`, `y ∈ A_j` (`i < j`), and such
that every element `y ∈ A_i` (`0 < i`) lies strictly above some element `x ∈ A_{i - 1}`. -/
theorem exists_moveDown_decomposition {G A : Type*} [Preorder A] [Group G] [MulAction G A]
    [CovariantClass G A (· • ·) (· ≤ ·)] {m : ℕ} (hm : xind G A ≤ (m : ℕ∞)) :
    ∃ F : Fin (m + 1) → SubMulAction G A,
      (⨆ i, F i) = ⊤ ∧ Pairwise (Disjoint on F) ∧ (∀ i, xind G (F i) = 0) ∧
        (∀ i j : Fin (m + 1), i < j → ∀ x ∈ F i, ∀ y ∈ F j, ¬ y ≤ x) ∧
        ∀ i : Fin (m + 1), 0 < i.1 → ∀ y ∈ F i, ∃ x ∈ F ⟨i.1 - 1, by omega⟩, x < y := by
  obtain ⟨ψ⟩ := (xind_le_natCast_iff m).mp hm
  let F : Fin (m + 1) → SubMulAction G A := fun i ↦
    { carrier := { x : A | stepRank ψ x = i.1 }
      smul_mem' := fun g x hx ↦ by change stepRank ψ (g • x) = i.1; rw [stepRank_smul, hx] }
  refine ⟨F, SetLike.ext fun x ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_,
    fun i j hij x hx y hy hyx ↦ ?_, fun i hi y hy ↦ ?_⟩
  · simp only [SubMulAction.mem_iSup]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨stepRank ψ x, Nat.lt_succ_of_le (stepRank_le ψ x)⟩, rfl⟩⟩
  · rw [Function.onFun, disjoint_subMulAction_iff]
    exact fun x ⟨hxi, hxj⟩ ↦ hij (Fin.ext (hxi.symm.trans hxj))
  · refine xind_eq_zero_iff_exists_constSign.mpr ⟨fun x ↦ (ψ x.1).sign, fun x y hxy ↦ ?_,
      fun g x ↦ by
        change (ψ (g • x.1)).sign = g • (ψ x.1).sign; rw [ψ.map_smul, CrossTarget.smul_sign]⟩
    rcases eq_or_lt_of_le (CrossTarget.val_mono (ψ.monotone hxy)) with heq | hlt
    · exact congrArg CrossTarget.sign (CrossTarget.eq_of_le_of_val_eq (ψ.monotone hxy) heq)
    · have hrk : stepRank ψ x.1 < stepRank ψ y.1 := stepRank_lt_of_val_lt ψ hxy hlt
      have heq_rk : stepRank ψ x.1 = stepRank ψ y.1 := x.2.trans y.2.symm
      omega
  · have hrk : stepRank ψ y ≤ stepRank ψ x := stepRank_mono ψ hyx
    change stepRank ψ x = i.1 at hx; change stepRank ψ y = j.1 at hy; rw [hx, hy] at hrk
    exact hij.not_ge hrk
  · change stepRank ψ y = i.1 at hy
    have hch := hasStepChain_stepRank ψ y; rw [hy] at hch
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'; rw [hk] at hch
    cases hch with
    | @succ _ z _ hxy hval hx =>
      have h1 : k ≤ stepRank ψ z := le_stepRank_of_hasStepChain hx
      have h2 : stepRank ψ z < stepRank ψ y := stepRank_lt_of_val_lt ψ hxy.le hval
      exact ⟨z, (by omega : stepRank ψ z = i.1 - 1), hxy⟩

/-! ### Theorem 1.4: Union dichotomy for general groups and `ENat.card G = 2` -/

private lemma xind_union_le_add_two_of_xind_right_eq_zero {G P : Type*} [Preorder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] {A B : SubMulAction G P}
    (hcov : A ⊔ B = ⊤) (hB : xind G B = 0) :
    xind G P ≤ xind G A + 2 := by
  classical
  by_cases htopA : xind G A = ⊤
  · simp [htopA]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htopA
  obtain ⟨ψA⟩ := (xind_le_natCast_iff m).mp hm.symm.le
  let sp := mkSandwichSplit ((sup_comm (a := B) (b := A)).trans hcov) hB
  have hcov_all : ∀ x : P, x ∈ sp.D ∨ x ∈ sp.A' ∨ x ∈ sp.U := fun x ↦ by
    rcases (sp.cov ▸ trivial : x ∈ (sp.D ⊔ sp.A') ⊔ sp.U) with (hD | hB') | hU
    · exact Or.inl hD
    · exact Or.inr (Or.inl hB')
    · exact Or.inr (Or.inr hU)
  let S (x : P) : Finset ℕ :=
    insert 0 (@Finset.filter ℕ
      (fun k ↦ ∃ d ∈ sp.D, ∃ hd : d ∈ A, d ≤ x ∧ k = (ψA ⟨d, hd⟩).val.1 + 1)
      (Classical.decPred _) (Finset.range (m + 2)))
  let L (x : P) : ℕ := (S x).max' (Finset.insert_nonempty 0 _)
  have hL_le : ∀ x : P, L x ≤ m + 1 := fun x ↦ by
    dsimp only [L]
    rcases Finset.mem_insert.mp (Finset.max'_mem (S x) _) with h0 | hfil
    · rw [h0]; omega
    · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hfil).1)
  have hL_smul : ∀ (g : G) (x : P), L (g • x) = L x := fun g x ↦ by
    have hS : S (g • x) = S x := by
      ext k; simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      refine or_congr_right (and_congr_right fun _ ↦ ⟨fun ⟨d, hdD, hdA, hdx, hk⟩ ↦
        ⟨g⁻¹ • d, sp.D.smul_mem g⁻¹ hdD, A.smul_mem g⁻¹ hdA, (inv_smul_le_iff g d x).mpr hdx, ?_⟩,
        fun ⟨d, hdD, hdA, hdx, hk⟩ ↦
        ⟨g • d, sp.D.smul_mem g hdD, A.smul_mem g hdA, smul_le_smul_of_cov g hdx, ?_⟩⟩)
      · have hv := congrArg (fun z : CrossTarget G m ↦ z.val.1) (ψA.map_smul g⁻¹ ⟨d, hdA⟩)
        change (ψA ⟨g⁻¹ • d, A.smul_mem g⁻¹ hdA⟩).val.1 = (ψA ⟨d, hdA⟩).val.1 at hv; omega
      · have hv := congrArg (fun z : CrossTarget G m ↦ z.val.1) (ψA.map_smul g ⟨d, hdA⟩)
        change (ψA ⟨g • d, A.smul_mem g hdA⟩).val.1 = (ψA ⟨d, hdA⟩).val.1 at hv; omega
    simp only [L, hS]
  have hL_mono : ∀ {x y : P}, x ≤ y → L x ≤ L y := fun {x y} hxy ↦ by
    refine Finset.max'_le (S x) _ (L y) fun k hk ↦ Finset.le_max' (S y) k ?_
    rcases Finset.mem_insert.mp hk with rfl | hfil
    · exact Finset.mem_insert_self 0 _
    · obtain ⟨hk_r, d, hdD, hdA, hdx, hk_eq⟩ := Finset.mem_filter.mp hfil
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨hk_r, d, hdD, hdA, hdx.trans hxy, hk_eq⟩)
  have hL_gt_of_DA_le : ∀ {d x : P} (hd : d ∈ sp.D) (hdA : d ∈ A), d ≤ x →
      (ψA ⟨d, hdA⟩).val.1 < L x := fun {d x} hd hdA hdx ↦ by
    have hle : (ψA ⟨d, hdA⟩).val.1 + 1 ≤ L x := Finset.le_max' (S x) _
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), d, hd, hdA, hdx, rfl⟩))
    omega
  have hL_lt_of_le_UA : ∀ {x u : P} (huA : u ∈ A), x ≤ u →
      L x < (ψA ⟨u, huA⟩).val.1 + 2 := fun {x u} huA hxu ↦ by
    dsimp only [L]
    rcases Finset.mem_insert.mp (Finset.max'_mem (S x) _) with h0 | hfil
    · rw [h0]; omega
    · obtain ⟨_, d, _, hdA, hdx, hL_eq⟩ := Finset.mem_filter.mp hfil
      have hdu := CrossTarget.val_mono
        (ψA.monotone (a := ⟨d, hdA⟩) (b := ⟨u, huA⟩) (hdx.trans hxu))
      change Finset.max' (S x) _ = _ at hL_eq; omega
  let mapFun : P → CrossTarget G (m + 2) := fun x ↦
    if hxD : x ∈ sp.D then
      ⟨(ψA ⟨x, sp.D_le_B hxD⟩).sign, ⟨(ψA ⟨x, sp.D_le_B hxD⟩).val.1, by omega⟩⟩
    else if hxB : x ∈ sp.A' then
      ⟨sp.sA' ⟨x, hxB⟩, ⟨L x, Nat.lt_succ_of_le (Nat.le_succ_of_le (hL_le x))⟩⟩
    else
      have hxU := ((hcov_all x).resolve_left hxD).resolve_left hxB
      ⟨(ψA ⟨x, sp.U_le_B hxU⟩).sign, ⟨(ψA ⟨x, sp.U_le_B hxU⟩).val.1 + 2, by omega⟩⟩
  have hmono : Monotone mapFun := fun x y hxy ↦ by
    by_cases hxD : x ∈ sp.D
    · by_cases hyD : y ∈ sp.D
      · simp only [mapFun, hxD, hyD, ↓reduceDIte]
        rcases ψA.monotone (a := ⟨x, sp.D_le_B hxD⟩) (b := ⟨y, sp.D_le_B hyD⟩) hxy with heq | hlt
        · left; ext <;> simp [heq]
        · right; exact hlt
      · by_cases hyB : y ∈ sp.A'
        · right; simp only [mapFun, hxD, hyD, hyB, ↓reduceDIte, Fin.mk_lt_mk]
          exact hL_gt_of_DA_le hxD (sp.D_le_B hxD) hxy
        · have hyU := ((hcov_all y).resolve_left hyD).resolve_left hyB
          right; simp only [mapFun, hxD, hyD, hyB, ↓reduceDIte, Fin.mk_lt_mk]
          have hval := CrossTarget.val_mono
            (ψA.monotone (a := ⟨x, sp.D_le_B hxD⟩) (b := ⟨y, sp.U_le_B hyU⟩) hxy)
          omega
    · by_cases hxB : x ∈ sp.A'
      · by_cases hyD : y ∈ sp.D
        · exact False.elim (sp.not_le_AD x hxB y hyD hxy)
        · by_cases hyB : y ∈ sp.A'
          · simp only [mapFun, hxD, hxB, hyD, hyB, ↓reduceDIte]
            rcases eq_or_lt_of_le (hL_mono hxy) with heq | hlt
            · left; exact CrossTarget.ext (sp.sA'_const (x := ⟨x, hxB⟩) (y := ⟨y, hyB⟩) hxy)
                (Fin.ext heq)
            · right; exact hlt
          · have hyU := ((hcov_all y).resolve_left hyD).resolve_left hyB
            right; simp only [mapFun, hxD, hxB, hyD, hyB, ↓reduceDIte, Fin.mk_lt_mk]
            exact hL_lt_of_le_UA (sp.U_le_B hyU) hxy
      · have hxU := ((hcov_all x).resolve_left hxD).resolve_left hxB
        by_cases hyD : y ∈ sp.D
        · exact False.elim (sp.not_le_UD x hxU y hyD hxy)
        · by_cases hyB : y ∈ sp.A'
          · exact False.elim (sp.not_le_UA x hxU y hyB hxy)
          · have hyU := ((hcov_all y).resolve_left hyD).resolve_left hyB
            simp only [mapFun, hxD, hxB, hyD, hyB, ↓reduceDIte]
            rcases ψA.monotone (a := ⟨x, sp.U_le_B hxU⟩) (b := ⟨y, sp.U_le_B hyU⟩) hxy with
              heq | hlt
            · left; ext <;> simp [heq]
            · right; exact Nat.add_lt_add_right hlt 2
  have hsmul : ∀ (g : G) (x : P), mapFun (g • x) = g • mapFun x := fun g x ↦ by
    by_cases hxD : x ∈ sp.D
    · have hgxD : g • x ∈ sp.D := sp.D.smul_mem g hxD
      simp only [mapFun, hgxD, hxD, ↓reduceDIte]
      have hf := ψA.map_smul g ⟨x, sp.D_le_B hxD⟩
      exact CrossTarget.ext (by simpa using congrArg CrossTarget.sign hf)
        (Fin.ext (by simpa using congrArg (fun z : CrossTarget G m ↦ z.val.1) hf))
    · have hgxD : g • x ∉ sp.D := fun h ↦ hxD (by simpa using sp.D.smul_mem g⁻¹ h)
      by_cases hxB : x ∈ sp.A'
      · have hgxB : g • x ∈ sp.A' := sp.A'.smul_mem g hxB
        simp only [mapFun, hgxD, hxB, hgxB, hxD, ↓reduceDIte]
        exact CrossTarget.ext (sp.sA'_smul g ⟨x, hxB⟩) (Fin.ext (hL_smul g x))
      · have hgxB : g • x ∉ sp.A' := fun h ↦ hxB (by simpa using sp.A'.smul_mem g⁻¹ h)
        have hxU := ((hcov_all x).resolve_left hxD).resolve_left hxB
        simp only [mapFun, hgxD, hgxB, hxD, hxB, ↓reduceDIte]
        have hf := ψA.map_smul g ⟨x, sp.U_le_B hxU⟩
        exact CrossTarget.ext (by simpa using congrArg CrossTarget.sign hf) (Fin.ext (by
          have hv := congrArg (fun z : CrossTarget G m ↦ z.val.1) hf
          change (ψA (g • ⟨x, sp.U_le_B hxU⟩)).val.1 + 2 = (ψA ⟨x, sp.U_le_B hxU⟩).val.1 + 2
          simpa using hv))
  have hle_res : xind G P ≤ ((m + 2 : ℕ) : ℕ∞) :=
    (xind_le_natCast_iff (m + 2)).mpr ⟨⟨⟨mapFun, hmono⟩, hsmul⟩⟩
  rw [← hm]
  exact hle_res

private lemma xind_union_le_of_step {G : Type*} {P : Type v} [Preorder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (c : ℕ) (hc : 0 < c)
    (hstep : ∀ {Q : Type v} [Preorder Q] [MulAction G Q]
      [CovariantClass G Q (· • ·) (· ≤ ·)] {A' B' : SubMulAction G Q},
      A' ⊔ B' = ⊤ → xind G B' = 0 → xind G Q ≤ xind G A' + (c : ℕ∞))
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) :
    xind G P ≤ xind G A + (c : ℕ∞) * (xind G B + 1) := by
  by_cases htopA : xind G A = ⊤
  · simp [htopA]
  by_cases htopB : xind G B = ⊤
  · rw [htopB, top_add, ENat.mul_top (Nat.cast_ne_zero.mpr hc.ne'), add_top]; exact le_top
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htopA
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htopB
  obtain ⟨F, hFcov, _, hF0, _⟩ := (xind_le_natCast_iff_partition G B m).mp hm.symm.le
  let Bblk : Fin (m + 1) → SubMulAction G P := fun j ↦ pullbackSubMulAction B (F j)
  have hBblk_0 : ∀ j : Fin (m + 1), xind G (Bblk j) = 0 := fun j ↦ by
    rw [xind_congr (pullbackSubMulActionIso B (F j)), hF0 j]
  have hB_eq : (⨆ j : Fin (m + 1), Bblk j) = B := by
    refine SetLike.ext fun x ↦ ?_; simp only [SubMulAction.mem_iSup]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hxB ↦ ?_⟩
    obtain ⟨j, hj⟩ := SubMulAction.mem_iSup.mp (hFcov ▸ trivial : (⟨x, hxB⟩ : B) ∈ ⨆ j, F j)
    exact ⟨j, hxB, hj⟩
  have hrec : ∀ (r : ℕ) (hr : r ≤ m + 1),
      xind G (A ⊔ ⨆ j : Fin r, Bblk ⟨j.1, by omega⟩ : SubMulAction G P) ≤
        (n : ℕ∞) + (c : ℕ∞) * (r : ℕ∞) := by
    intro r hr
    induction r with
    | zero =>
      have hsup : (⨆ j : Fin 0, Bblk ⟨j.1, by omega⟩) = ⊥ :=
        SetLike.ext fun _ ↦ ⟨fun hx ↦ Fin.elim0 (SubMulAction.mem_iSup.mp hx).choose, False.elim⟩
      rw [hsup, sup_bot_eq, ← hn]; simp only [Nat.cast_zero, mul_zero, add_zero]
      exact le_rfl
    | succ r ih =>
      let prev : SubMulAction G P := A ⊔ ⨆ j : Fin r, Bblk ⟨j.1, by omega⟩
      let next : SubMulAction G P := Bblk ⟨r, by omega⟩
      have hQ_eq : (A ⊔ ⨆ j : Fin (r + 1), Bblk ⟨j.1, by omega⟩) = prev ⊔ next := by
        refine SetLike.ext fun x ↦ ?_
        change (x ∈ A ∨ x ∈ ⨆ j : Fin (r + 1), Bblk ⟨j.1, by omega⟩) ↔
          (x ∈ A ∨ x ∈ ⨆ j : Fin r, Bblk ⟨j.1, by omega⟩) ∨ x ∈ next
        simp only [SubMulAction.mem_iSup]
        refine ⟨?_, ?_⟩
        · rintro (hxA | ⟨j, hj⟩)
          · exact Or.inl (Or.inl hxA)
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hjr | hjr
            · exact Or.inl (Or.inr ⟨⟨j.1, hjr⟩, hj⟩)
            · exact Or.inr (by convert hj using 2; exact Fin.ext hjr.symm)
        · rintro ((hxA | ⟨j, hj⟩) | hrj) <;>
            [exact Or.inl hxA; exact Or.inr ⟨j.castSucc, hj⟩; exact Or.inr ⟨Fin.last r, hrj⟩]
      have hQ_le := hstep (restrictSubMulAction_sup_eq_top prev next)
        (by rw [xind_restrictSubMulAction le_sup_right]; exact hBblk_0 ⟨r, by omega⟩)
      rw [xind_restrictSubMulAction le_sup_left] at hQ_le; rw [hQ_eq]
      calc
        xind G ↥(prev ⊔ next) ≤ xind G prev + (c : ℕ∞) := hQ_le
        _ ≤ ((n : ℕ∞) + (c : ℕ∞) * (r : ℕ∞)) + (c : ℕ∞) := add_le_add (ih (by omega)) le_rfl
        _ = (n : ℕ∞) + (c : ℕ∞) * ((r + 1 : ℕ) : ℕ∞) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
  have hfinal := hrec (m + 1) le_rfl
  rw [(by rw [← hcov, ← hB_eq] : (A ⊔ ⨆ j : Fin (m + 1), Bblk ⟨j.1, by omega⟩) = ⊤),
    xind_subMulAction_top] at hfinal
  rw [← hn, ← hm]; exact hfinal

/-- For any `G`-poset `P` covered by `G`-invariant subposets `A` and `B`,
`xind G P ≤ xind G A + 2 * (xind G B + 1)`. -/
theorem xind_union_le_two_mul {G : Type*} {P : Type v} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) :
    xind G P ≤ xind G A + 2 * (xind G B + 1) :=
  xind_union_le_of_step 2 (by omega)
    (fun hcov' hB' ↦ xind_union_le_add_two_of_xind_right_eq_zero hcov' hB') hcov

/-- If `3 ≤ ENat.card G` and `P` is covered by `G`-invariant subposets `A` and `B`, then
`xind G P ≤ xind G A + 2 * (xind G B + 1)`. -/
theorem xind_union_le_of_three_le_card {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (_hG : 3 ≤ ENat.card G)
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) :
    xind G P ≤ xind G A + 2 * (xind G B + 1) :=
  xind_union_le_two_mul hcov

private lemma exists_mem_zero_of_moveDown {G A : Type*} [Group G] [Preorder A] [MulAction G A]
    {m : ℕ} {F : Fin (m + 2) → SubMulAction G A}
    (hdown : ∀ i : Fin (m + 2), 0 < i.1 → ∀ y ∈ F i, ∃ x ∈ F ⟨i.1 - 1, by omega⟩, x < y)
    (k : ℕ) (hk : k < m + 2) (y : A) (hy : y ∈ F ⟨k, hk⟩) (hkpos : 0 < k) :
    ∃ w ∈ F 0, w < y := by
  induction k generalizing y with
  | zero => exact False.elim (Nat.not_lt_zero 0 hkpos)
  | succ k ihk =>
    obtain ⟨z, hz, hzy⟩ := hdown ⟨k + 1, hk⟩ (Nat.succ_pos k) y hy
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact ⟨z, hz, hzy⟩
    · obtain ⟨w, hw, hwz⟩ := ihk (by omega) z hz hk'
      exact ⟨w, hw, hwz.trans hzy⟩

private lemma xind_union_le_add_one_of_card_two_aux {G : Type*} [Group G]
    (hG : ENat.card G = 2) (m : ℕ) :
    ∀ {Q : Type v} [Preorder Q] [MulAction G Q] [CovariantClass G Q (· • ·) (· ≤ ·)]
      {A' B' : SubMulAction G Q},
      A' ⊔ B' = ⊤ → xind G A' ≤ (m : ℕ∞) → xind G B' = 0 → xind G Q ≤ (m : ℕ∞) + 1 := by
  induction m with
  | zero =>
    intro Q _ _ _ A' B' hcov' hA' hB'
    obtain ⟨X, Y, hXY_cov, _, hX0, hY0, hno, _⟩ :=
      exists_union_split_card_two hG hcov' (nonpos_iff_eq_zero.mp hA') hB'
    have hX_low : IsLowerSet (X : Set Q) := fun a b hba ha ↦
      ((hXY_cov ▸ trivial : b ∈ X ⊔ Y) : b ∈ X ∨ b ∈ Y).resolve_right (fun hbY ↦ hno a ha b hbY hba)
    have hle := xind_union_le_of_isLowerSet hXY_cov hX_low
    rw [hX0, hY0] at hle; simpa using hle
  | succ m ih =>
    intro Q _ _ _ A' B' hcov' hA' hB'
    obtain ⟨F, hFcov, hFdisj, hF0, hnoF, hdown⟩ := exists_moveDown_decomposition hA'
    let A₀ : SubMulAction G Q := pullbackSubMulAction A' (F 0)
    let Arest : SubMulAction G Q :=
      { carrier := { x : Q | ∃ hx : x ∈ A', (⟨x, hx⟩ : A') ∉ F 0 }
        smul_mem' := fun g _ ⟨hx, hx0⟩ ↦ ⟨A'.smul_mem g hx, fun h ↦
          hx0 (by simpa using (F 0).smul_mem g⁻¹ h)⟩ }
    have hA₀_0 : xind G A₀ = 0 := by rw [xind_congr (pullbackSubMulActionIso A' (F 0)), hF0 0]
    have hArest_le : xind G Arest ≤ (m : ℕ∞) := by
      let Gpart : Fin (m + 1) → SubMulAction G Arest := fun i ↦
        { carrier := { x : Arest | (⟨x.1, x.2.1⟩ : A') ∈ F i.succ }
          smul_mem' := fun g _ hx ↦ (F i.succ).smul_mem g hx }
      refine (xind_le_natCast_iff_partition G Arest m).mpr ⟨Gpart, ?_, ?_, ?_, ?_⟩
      · refine SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        simp only [SubMulAction.mem_iSup]
        obtain ⟨i, hi⟩ := SubMulAction.mem_iSup.mp
          (hFcov ▸ trivial : (⟨x.1, x.2.1⟩ : A') ∈ ⨆ i, F i)
        exact Fin.cases (fun h ↦ False.elim (x.2.2 h)) (fun i' h ↦ ⟨i', h⟩) i hi
      · intro i j hij; rw [Function.onFun, disjoint_subMulAction_iff]; intro x ⟨hi, hj⟩
        exact disjoint_subMulAction_iff.mp (hFdisj (Fin.succ_injective _ |>.ne hij)) _ ⟨hi, hj⟩
      · intro i
        let S : SubMulAction G (F i.succ) :=
          { carrier := { x : F i.succ | x.1.1 ∈ Arest }
            smul_mem' := fun g _ hx ↦ Arest.smul_mem g hx }
        have e : EquivariantOrderIso G (Gpart i) S :=
          { toOrderIso :=
              { toFun := fun x ↦ ⟨⟨⟨x.1.1, x.1.2.1⟩, x.2⟩, x.1.2⟩
                invFun := fun x ↦ ⟨⟨x.1.1.1, x.2⟩, x.1.2⟩
                left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
            map_smul' := fun _ _ ↦ rfl }
        rw [xind_congr e]
        exact nonpos_iff_eq_zero.mp ((xind_subMulAction_le S).trans (hF0 i.succ).le)
      · exact fun i j hij x hx y hy hyx ↦
          hnoF i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) _ hx _ hy hyx.le
    have hrest_above : ∀ v ∈ Arest, ∃ w ∈ A₀, w < v := by
      intro v ⟨hvA', hv_not0⟩
      obtain ⟨i, hi⟩ := SubMulAction.mem_iSup.mp (hFcov ▸ trivial : (⟨v, hvA'⟩ : A') ∈ ⨆ i, F i)
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · exact False.elim (hv_not0 (by rwa [show (0 : Fin (m + 2)) = i from Fin.ext hi0.symm]))
      · obtain ⟨w, hw, hwv⟩ := exists_mem_zero_of_moveDown hdown i.1 i.isLt ⟨v, hvA'⟩ hi hipos
        exact ⟨w.1, ⟨w.2, hw⟩, hwv⟩
    have hrest_not_le : ∀ v ∈ Arest, ∀ w ∈ A₀, ¬ v ≤ w := by
      intro v ⟨hvA', hv_not0⟩ w ⟨hwA', hw0⟩ hvw
      obtain ⟨i, hi⟩ := SubMulAction.mem_iSup.mp (hFcov ▸ trivial : (⟨v, hvA'⟩ : A') ∈ ⨆ i, F i)
      exact hnoF 0 i (Fin.pos_of_ne_zero fun hi0 ↦ hv_not0 (hi0 ▸ hi)) _ hw0 _ hi hvw
    let B₁ : SubMulAction G Q := subMulActionSdiff B' A'
    have hB₁_0 : xind G B₁ = 0 :=
      nonpos_iff_eq_zero.mp ((xind_subMulAction_mono (subMulActionSdiff_le B' A')).trans hB'.le)
    let P₀ : SubMulAction G Q := A₀ ⊔ B₁
    obtain ⟨X₀, Y₀, hXY₀_cov, _, hX₀0, hY₀0, hno₀, hX₀_prop⟩ :=
      exists_union_split_card_two hG (restrictSubMulAction_sup_eq_top A₀ B₁)
        (by rw [xind_restrictSubMulAction le_sup_left, hA₀_0])
        (by rw [xind_restrictSubMulAction le_sup_right, hB₁_0])
    let X : SubMulAction G Q := pullbackSubMulAction P₀ X₀
    let Y : SubMulAction G Q := pullbackSubMulAction P₀ Y₀
    have hX0 : xind G X = 0 := by rw [xind_congr (pullbackSubMulActionIso P₀ X₀), hX₀0]
    have hY0 : xind G Y = 0 := by rw [xind_congr (pullbackSubMulActionIso P₀ Y₀), hY₀0]
    let R : SubMulAction G Q := Arest ⊔ Y
    have hR_le := ih (restrictSubMulAction_sup_eq_top Arest Y)
      (by rw [xind_restrictSubMulAction le_sup_left]; exact hArest_le)
      (by rw [xind_restrictSubMulAction le_sup_right]; exact hY0)
    have hP₀ : ∀ x (hx : x ∈ P₀), x ∈ X ∨ x ∈ R := fun x hxP₀ ↦
      (hXY₀_cov ▸ trivial : (⟨x, hxP₀⟩ : P₀) ∈ X₀ ⊔ Y₀).imp
        (fun h ↦ ⟨hxP₀, h⟩) (fun h ↦ Or.inr ⟨hxP₀, h⟩)
    have hXR_cov : X ⊔ R = ⊤ := SetLike.ext fun x ↦ iff_true_intro <| by
      by_cases hxA' : x ∈ A'
      · by_cases hx0 : (⟨x, hxA'⟩ : A') ∈ F 0
        · exact hP₀ x (Or.inl ⟨hxA', hx0⟩)
        · exact Or.inr (Or.inl ⟨hxA', hx0⟩)
      · have hxB' : x ∈ B' := ((hcov' ▸ trivial : x ∈ A' ⊔ B') : x ∈ A' ∨ x ∈ B').resolve_left hxA'
        exact hP₀ x (Or.inr (mem_subMulActionSdiff_iff.mpr ⟨hxB', hxA'⟩))
    have hX_low : IsLowerSet (X : Set Q) := fun a b hba ⟨haP₀, haX₀⟩ ↦ by
      rcases (hXR_cov ▸ trivial : b ∈ X ⊔ R) with hbX | hbR
      · exact hbX
      · exfalso
        rcases hbR with hbRest | ⟨hbP₀, hbY₀⟩
        · rcases hX₀_prop ⟨a, haP₀⟩ haX₀ with ⟨_, hno_c⟩ | ⟨c, hc, hac⟩
          · obtain ⟨w, hw, hwb⟩ := hrest_above b hbRest
            exact hno_c ⟨⟨w, Or.inl hw⟩, hw, hwb.le.trans hba⟩
          · exact hrest_not_le b hbRest c.1 (show c.1 ∈ A₀ from hc) (hba.trans hac)
        · exact hno₀ ⟨a, haP₀⟩ haX₀ ⟨b, hbP₀⟩ hbY₀ hba
    have hQ_le := xind_union_le_of_isLowerSet hXR_cov hX_low
    rw [hX0] at hQ_le
    calc
      xind G Q ≤ 0 + xind G R + 1 := hQ_le
      _ ≤ 0 + ((m : ℕ∞) + 1) + 1 := by rw [zero_add, zero_add]; exact add_le_add hR_le le_rfl
      _ = ((m + 1 : ℕ) : ℕ∞) + 1 := by simp [Nat.cast_add, Nat.cast_one, add_assoc]

private lemma xind_union_le_add_one_of_card_two_of_xind_right_eq_zero {G : Type*} {P : Type v}
    [Preorder P] [Group G] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
    (hG : ENat.card G = 2) {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) (hB : xind G B = 0) :
    xind G P ≤ xind G A + 1 := by
  by_cases htopA : xind G A = ⊤
  · simp [htopA]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htopA
  rw [← hm]
  exact xind_union_le_add_one_of_card_two_aux hG m hcov hm.symm.le hB

/-- If `ENat.card G = 2` and `P` is covered by `G`-invariant subposets `A` and `B`, then
`xind G P ≤ xind G A + xind G B + 1`. -/
theorem xind_union_le_of_card_eq_two {G : Type*} {P : Type v} [Preorder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (hG : ENat.card G = 2)
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) :
    xind G P ≤ xind G A + xind G B + 1 := by
  have hle := xind_union_le_of_step 1 (by omega)
    (fun hcov' hB' ↦ xind_union_le_add_one_of_card_two_of_xind_right_eq_zero hG hcov' hB') hcov
  simpa [add_assoc] using hle

/-- Over `Multiplicative (ZMod 2)`, any cover `A ⊔ B = ⊤` satisfies
`xind (Multiplicative (ZMod 2)) P ≤ xind _ A + xind _ B + 1`. -/
theorem xind_union_le_zmod_two {P : Type*} [Preorder P] [MulAction (Multiplicative (ZMod 2)) P]
    [CovariantClass (Multiplicative (ZMod 2)) P (· • ·) (· ≤ ·)]
    {A B : SubMulAction (Multiplicative (ZMod 2)) P} (hcov : A ⊔ B = ⊤) :
    xind (Multiplicative (ZMod 2)) P ≤
      xind (Multiplicative (ZMod 2)) A + xind (Multiplicative (ZMod 2)) B + 1 :=
  xind_union_le_of_card_eq_two (enatCard_multiplicative_zmod 2) hcov

/-! ### Sharpness of the union bound for `Multiplicative (ZMod 2)` -/

/-- Downward-closed `G`-invariant subposet `{ x : CrossTarget G n | x.val.1 ≤ m }` of
`CrossTarget G n`. -/
def crossTargetLowerSubposet (G : Type*) [Group G] (n m : ℕ) :
    SubMulAction G (CrossTarget G n) where
  carrier := { x | x.val.1 ≤ m }
  smul_mem' _ _ hx := hx

@[simp]
theorem mem_crossTargetLowerSubposet_iff (G : Type*) [Group G] (n m : ℕ) {x : CrossTarget G n} :
    x ∈ crossTargetLowerSubposet G n m ↔ x.val.1 ≤ m := Iff.rfl

/-- Complementary `G`-invariant subposet `{ x : CrossTarget G n | m < x.val.1 }` of
`CrossTarget G n`. -/
def crossTargetUpperSubposet (G : Type*) [Group G] (n m : ℕ) :
    SubMulAction G (CrossTarget G n) where
  carrier := { x | m < x.val.1 }
  smul_mem' _ _ hx := hx

@[simp]
theorem mem_crossTargetUpperSubposet_iff (G : Type*) [Group G] (n m : ℕ) {x : CrossTarget G n} :
    x ∈ crossTargetUpperSubposet G n m ↔ m < x.val.1 := Iff.rfl

/-- Covering `crossTargetLowerSubposet G n m ⊔ crossTargetUpperSubposet G n m = ⊤`. -/
theorem crossTargetLowerSubposet_sup_upper (G : Type*) [Group G] (n m : ℕ) :
    crossTargetLowerSubposet G n m ⊔ crossTargetUpperSubposet G n m = ⊤ :=
  SetLike.ext fun x ↦ iff_true_intro (le_or_gt x.val.1 m)

/-- Canonical `G`-equivariant order isomorphism between `crossTargetLowerSubposet G n m` and
`CrossTarget G m` when `m ≤ n`. -/
def crossTargetLowerIso (G : Type*) [Group G] {n m : ℕ} (hm : m ≤ n) :
    EquivariantOrderIso G (crossTargetLowerSubposet G n m) (CrossTarget G m) where
  toOrderIso :=
    { toFun := fun x ↦ ⟨x.1.sign, ⟨x.1.val.1, Nat.lt_succ_of_le x.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.sign, ⟨x.val.1, by omega⟩⟩, Nat.lt_succ_iff.mp x.val.isLt⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl
      map_rel_iff' := fun {x y} ↦
        or_congr
          ⟨fun h ↦ CrossTarget.ext (congrArg (CrossTarget.sign (n := m)) h)
             (Fin.ext (congrArg (fun z : CrossTarget G m ↦ z.val.1) h)),
           fun h ↦ CrossTarget.ext (congrArg (CrossTarget.sign (n := n)) h)
             (Fin.ext (congrArg (fun z : CrossTarget G n ↦ z.val.1) h))⟩
          Iff.rfl }
  map_smul' _ _ := rfl

/-- Canonical `G`-equivariant order isomorphism between `crossTargetUpperSubposet G n m` and
`CrossTarget G (n - m - 1)` when `m < n`. -/
def crossTargetUpperIso (G : Type*) [Group G] {n m : ℕ} (hm : m < n) :
    EquivariantOrderIso G (crossTargetUpperSubposet G n m) (CrossTarget G (n - m - 1)) where
  toOrderIso :=
    { toFun := fun x ↦
        ⟨x.1.sign, ⟨x.1.val.1 - (m + 1), by have := x.1.val.isLt; have := x.2; omega⟩⟩
      invFun := fun x ↦
        ⟨⟨x.sign, ⟨x.val.1 + m + 1, by have := x.val.isLt; omega⟩⟩,
          by change m < x.val.1 + m + 1; omega⟩
      left_inv := fun x ↦ by
        have hx : m < x.1.val.1 := x.2
        ext <;> [rfl; (change x.1.val.1 - (m + 1) + m + 1 = x.1.val.1; omega)]
      right_inv := fun x ↦ by
        ext <;> [rfl; (change x.val.1 + m + 1 - (m + 1) = x.val.1; omega)]
      map_rel_iff' := fun {x y} ↦ by
        have hx : m < x.1.val.1 := x.2; have hy : m < y.1.val.1 := y.2
        exact or_congr
          ⟨fun h ↦ by
             have hv := congrArg (fun z : CrossTarget G (n - m - 1) ↦ z.val.1) h
             change x.1.val.1 - (m + 1) = y.1.val.1 - (m + 1) at hv
             exact CrossTarget.ext (congrArg (CrossTarget.sign (n := n - m - 1)) h)
               (Fin.ext (by omega)),
           fun h ↦ CrossTarget.ext (congrArg (CrossTarget.sign (n := n)) h)
             (Fin.ext (by
               have hv := congrArg (fun z : CrossTarget G n ↦ z.val.1) h
               change x.1.val.1 - (m + 1) = y.1.val.1 - (m + 1); omega))⟩
          ⟨fun h ↦ by
             change x.1.val.1 - (m + 1) < y.1.val.1 - (m + 1) at h
             change x.1.val.1 < y.1.val.1; omega,
           fun h ↦ by
             change x.1.val.1 < y.1.val.1 at h
             change x.1.val.1 - (m + 1) < y.1.val.1 - (m + 1); omega⟩ }
  map_smul' _ _ := rfl

/-- Over any nontrivial group `G` and `m < n`, `xind G (CrossTarget G n)` equals
`xind G (crossTargetLowerSubposet G n m) + xind G (crossTargetUpperSubposet G n m) + 1`. -/
theorem xind_crossTarget_split_eq (G : Type*) [Group G] [Nontrivial G] {n m : ℕ} (hm : m < n) :
    xind G (crossTargetLowerSubposet G n m) = (m : ℕ∞) ∧
      xind G (crossTargetUpperSubposet G n m) = ((n - m - 1 : ℕ) : ℕ∞) ∧
      xind G (CrossTarget G n) =
        xind G (crossTargetLowerSubposet G n m) + xind G (crossTargetUpperSubposet G n m) + 1 := by
  have hlow : xind G (crossTargetLowerSubposet G n m) = (m : ℕ∞) := by
    rw [xind_congr (crossTargetLowerIso G hm.le), xind_crossTarget_eq_of_nontrivial G m]
  have hupp : xind G (crossTargetUpperSubposet G n m) = ((n - m - 1 : ℕ) : ℕ∞) := by
    rw [xind_congr (crossTargetUpperIso G hm), xind_crossTarget_eq_of_nontrivial G (n - m - 1)]
  refine ⟨hlow, hupp, ?_⟩
  rw [hlow, hupp, xind_crossTarget_eq_of_nontrivial G n]
  exact_mod_cast (by omega : n = m + (n - m - 1) + 1)

/-- For every `m < n`, `CrossTarget (Multiplicative (ZMod 2)) n` is covered by
`crossTargetLowerSubposet` and `crossTargetUpperSubposet` with equality
`xind = xind A + xind B + 1`. -/
theorem xind_crossTarget_split_eq_zmod_two {n m : ℕ} (hm : m < n) :
    xind (Multiplicative (ZMod 2)) (crossTargetLowerSubposet (Multiplicative (ZMod 2)) n m) =
        (m : ℕ∞) ∧
      xind (Multiplicative (ZMod 2)) (crossTargetUpperSubposet (Multiplicative (ZMod 2)) n m) =
        ((n - m - 1 : ℕ) : ℕ∞) ∧
      xind (Multiplicative (ZMod 2)) (CrossTarget (Multiplicative (ZMod 2)) n) =
        xind (Multiplicative (ZMod 2)) (crossTargetLowerSubposet (Multiplicative (ZMod 2)) n m) +
          xind (Multiplicative (ZMod 2)) (crossTargetUpperSubposet (Multiplicative (ZMod 2)) n m) +
          1 :=
  xind_crossTarget_split_eq (Multiplicative (ZMod 2)) hm

end Papers.arxiv_2605_12909
