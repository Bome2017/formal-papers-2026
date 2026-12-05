module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristhian Garay-López, Johana
   Luviano-Flores, Carla Valencia-Negrete, "Elementary solutions of ordinary tropical
   differential equations, and vanishing orders of solutions of algebraic differential
   equations", arXiv:2606.21829v1 (https://arxiv.org/abs/2606.21829). Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21829.Defs

/-!
# Elementary `k`-Series, `π_k` Projection, and Monomial Valuation Formula

This module formalizes the elementary `k`-projection `piK` (`def:eksN` and repaired real-exponent
split along `[k - 1]` vs `ℝ \ [k - 1]`), elementary `k`-solutions `elemSolSet`, evaluation
expressions `evalAt` (`|M|_R(q)`), discriminants `discEval` (`Δ_{S,R}`), and the derivative-order
invariance lemmas (`lemma_computations`, `lemma:explicit_computations`, and repaired
`lemma:new_Hahn`).

## Main declarations

- `IsInitNat`, `piK`, `piK_zero`, `support_piK_subset`, `piK_eq_zero_iff`, `orderTop_piK`,
  `support_piK_finite`, `piK_piK`
- `elemSeriesSet`, `elemSolSet`, `initFinset`, `tailSeries`
- `orderTop_iterate_tropDeriv_piK`, `orderTop_diffMonomialEval_piK`,
  `otdeInfOrd_piK`, `piK_mem_elemSolSet`
- `constPart`, `slopePart`, `evalAt`, `discEval`, `kWeight`, `evalAt_empty_add`,
  `orderTop_diffMonomialEval_piK_eq_evalAt`
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

/-! ### 1. Initial segments, `piK`, and elementary `k`-series -/

section ElementaryKSeries

/-- Predicate `g ∈ {0 • 1, ..., (k - 1) • 1}` in `Γ`. -/
def IsInitNat (Γ : Type*) [AddCommMonoid Γ] [One Γ] (k : ℕ) (g : Γ) : Prop :=
  ∃ n < k, g = n • (1 : Γ)

theorem isInitNat_iff {Γ : Type*} [AddCommMonoid Γ] [One Γ] {k : ℕ} {g : Γ} :
    IsInitNat Γ k g ↔ ∃ n < k, g = n • (1 : Γ) :=
  Iff.rfl

@[simp]
theorem isInitNat_nat {k n : ℕ} : IsInitNat ℕ k n ↔ n < k := by
  simp [IsInitNat]

@[simp]
theorem isInitNat_int {k : ℕ} {z : ℤ} : IsInitNat ℤ k z ↔ 0 ≤ z ∧ z < k := by
  constructor
  · rintro ⟨n, hn, rfl⟩; simp [hn]
  · rintro ⟨hz0, hzk⟩; exact ⟨z.toNat, by omega, by simp; omega⟩

@[simp]
theorem isInitNat_real {k : ℕ} {r : ℝ} : IsInitNat ℝ k r ↔ ∃ n : ℕ, n < k ∧ r = n := by
  simp [IsInitNat]

private lemma finite_isWF {Γ : Type*} [LinearOrder Γ] {s : Set Γ} (hs : s.Finite) : s.IsWF :=
  hs.isPWO.isWF

private lemma nsmul_one_lt_of_pos {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) {a b : ℕ} (hab : a < b) :
    a • (1 : Γ) < b • (1 : Γ) := by
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero a)
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hab' | rfl
    · calc a • (1 : Γ) < b • (1 : Γ) := ih hab'
        _ < b • (1 : Γ) + 1 := lt_add_of_pos_right _ hpos1
        _ = (b + 1) • (1 : Γ) := (succ_nsmul 1 b).symm
    · calc a • (1 : Γ) < a • (1 : Γ) + 1 := lt_add_of_pos_right _ hpos1
        _ = (a + 1) • (1 : Γ) := (succ_nsmul 1 a).symm

private lemma nsmul_one_inj_of_pos {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) :
    Function.Injective (fun n : ℕ ↦ n • (1 : Γ)) := fun a b hab ↦ by
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hab (nsmul_one_lt_of_pos hpos1 h).ne
  · rfl
  · exact absurd hab.symm (nsmul_one_lt_of_pos hpos1 h).ne

private lemma boolHahn_ext_support {Γ : Type*} [PartialOrder Γ]
    {φ ψ : HahnSeries Γ BoolSemifield} (h : φ.support = ψ.support) : φ = ψ := by
  ext g
  have hiff : g ∈ φ.support ↔ g ∈ ψ.support := by rw [h]
  rw [mem_support, mem_support] at hiff
  rcases BoolSemifield.eq_zero_or_eq_one (φ.coeff g) with h1 | h1 <;>
    rcases BoolSemifield.eq_zero_or_eq_one (ψ.coeff g) with h2 | h2
  · rw [h1, h2]
  · exfalso; simp [h1, h2] at hiff
  · exfalso; simp [h1, h2] at hiff
  · rw [h1, h2]

/-- Elementary `k`-projection `π_k : BoolSemifield⟦Γ⟧ → BoolSemifield⟦Γ⟧` (`def:eksN` and
repaired §5.3 Hahn split along `[k - 1]` vs `Γ \ [k - 1]`). -/
noncomputable def piK {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) (φ : HahnSeries Γ BoolSemifield) : HahnSeries Γ BoolSemifield := by
  classical
  exact if φ = 0 then 0
  else if ¬ IsInitNat Γ k φ.order then HahnSeries.single φ.order 1
  else
    let tail : Set Γ := { g ∈ φ.support | ¬ IsInitNat Γ k g }
    if htail : tail.Nonempty then
      let q : Γ := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail
      let R : Finset ℕ :=
        (Finset.range k).filter fun n ↦ n • (1 : Γ) ∈ φ.support ∧ n • (1 : Γ) < q
      (boolHahnEquivWF Γ).symm
        ⟨insert q ((R.image fun n ↦ n • (1 : Γ) : Finset Γ) : Set Γ),
          finite_isWF (Set.Finite.insert q (Finset.finite_toSet _))⟩
    else φ

theorem piK_zero {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ] (k : ℕ) :
    piK k (0 : HahnSeries Γ BoolSemifield) = 0 := by
  classical simp [piK]

/-- Unfolding of `piK` when `ord_t(φ) ∉ [k - 1]`. -/
theorem piK_of_not_isInitNat {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    {k : ℕ} {φ : HahnSeries Γ BoolSemifield}
    (h0 : φ ≠ 0) (hinit : ¬ IsInitNat Γ k φ.order) :
    piK k φ = HahnSeries.single φ.order 1 := by
  classical
  dsimp only [piK]
  split_ifs <;> first | rfl | contradiction

/-- Unfolding of `piK` when `φ` has no exponents outside `[k - 1]`. -/
theorem piK_of_tail_empty {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    {k : ℕ} {φ : HahnSeries Γ BoolSemifield}
    (h0 : φ ≠ 0) (hinit : IsInitNat Γ k φ.order)
    (htail : ¬ ({ g ∈ φ.support | ¬ IsInitNat Γ k g } : Set Γ).Nonempty) :
    piK k φ = φ := by
  classical
  dsimp only [piK]
  split_ifs <;> first | rfl | contradiction

/-- Support formula for `piK` when `ord_t(φ) ∈ [k - 1]` and `φ` has tail exponents. -/
theorem support_piK_of_tail_nonempty {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    {k : ℕ} {φ : HahnSeries Γ BoolSemifield}
    (h0 : φ ≠ 0) (hinit : IsInitNat Γ k φ.order)
    (htail : ({ g ∈ φ.support | ¬ IsInitNat Γ k g } : Set Γ).Nonempty) :
    let q : Γ := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail
    (piK k φ).support = insert q
      { g : Γ | ∃ n < k, n • (1 : Γ) ∈ φ.support ∧ n • (1 : Γ) < q ∧ g = n • (1 : Γ) } := by
  classical
  dsimp only [piK]
  split_ifs <;> try contradiction
  rw [support_boolHahnEquivWF_symm]
  ext g
  simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨n, ⟨hnk, hmem, hlt⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, hnk, hmem, hlt, rfl⟩
  · rintro (rfl | ⟨n, hnk, hmem, hlt, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, ⟨hnk, hmem, hlt⟩, rfl⟩

theorem support_piK_subset {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) (φ : HahnSeries Γ BoolSemifield) :
    (piK k φ).support ⊆ φ.support := by
  classical
  by_cases h0 : φ = 0
  · subst h0; simp [piK_zero]
  by_cases hinit : IsInitNat Γ k φ.order
  · set tail : Set Γ := { g ∈ φ.support | ¬ IsInitNat Γ k g }
    by_cases htail : tail.Nonempty
    · rw [support_piK_of_tail_nonempty h0 hinit htail]
      rintro g (rfl | ⟨n, _, hn, _, rfl⟩)
      · exact ((φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail).1
      · exact hn
    · rw [piK_of_tail_empty h0 hinit htail]
  · rw [piK_of_not_isInitNat h0 hinit, support_single_of_ne one_ne_zero,
      Set.singleton_subset_iff]
    exact (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)

theorem piK_eq_zero_iff {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) (φ : HahnSeries Γ BoolSemifield) :
    piK k φ = 0 ↔ φ = 0 := by
  classical
  constructor
  · intro hpi
    by_contra h0
    by_cases hinit : IsInitNat Γ k φ.order
    · set tail : Set Γ := { g ∈ φ.support | ¬ IsInitNat Γ k g }
      by_cases htail : tail.Nonempty
      · have hsupp : (piK k φ).support = ∅ := hpi ▸ support_zero
        rw [support_piK_of_tail_nonempty h0 hinit htail] at hsupp
        exact (Set.insert_nonempty _ _).ne_empty hsupp
      · rw [piK_of_tail_empty h0 hinit htail] at hpi
        exact h0 hpi
    · rw [piK_of_not_isInitNat h0 hinit, single_eq_zero_iff] at hpi
      exact one_ne_zero hpi
  · rintro rfl; exact piK_zero k

theorem orderTop_piK {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) (φ : HahnSeries Γ BoolSemifield) :
    (piK k φ).orderTop = φ.orderTop := by
  classical
  by_cases h0 : φ = 0
  · subst h0; simp [piK_zero]
  have hmem : φ.order ∈ (piK k φ).support := by
    by_cases hinit : IsInitNat Γ k φ.order
    · set tail : Set Γ := { g ∈ φ.support | ¬ IsInitNat Γ k g }
      by_cases htail : tail.Nonempty
      · rw [support_piK_of_tail_nonempty h0 hinit htail]
        rcases hinit with ⟨n₀, hn₀, hn₀_eq⟩
        have hq_mem : (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail ∈ tail :=
          (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail
        have hle_q : φ.order ≤ (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail :=
          HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp hq_mem.1)
        have hne_q : φ.order ≠ (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail := by
          intro hEq; exact hq_mem.2 (hEq ▸ ⟨n₀, hn₀, hn₀_eq⟩)
        right
        have hord_mem : φ.order ∈ φ.support :=
          (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
        exact ⟨n₀, hn₀, hn₀_eq ▸ hord_mem, hn₀_eq ▸ lt_of_le_of_ne hle_q hne_q, hn₀_eq⟩
      · rw [piK_of_tail_empty h0 hinit htail]
        exact (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
    · rw [piK_of_not_isInitNat h0 hinit, support_single_of_ne one_ne_zero]; rfl
  have hle : ∀ g ∈ (piK k φ).support, φ.order ≤ g := fun g hg ↦
    HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp (support_piK_subset k φ hg))
  rw [HahnSeries.orderTop_eq_of_le hmem hle, ← HahnSeries.order_eq_orderTop_of_ne_zero h0]

theorem support_piK_finite {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) (φ : HahnSeries Γ BoolSemifield) :
    (piK k φ).support.Finite := by
  classical
  by_cases h0 : φ = 0
  · subst h0; simp [piK_zero]
  by_cases hinit : IsInitNat Γ k φ.order
  · set tail : Set Γ := { g ∈ φ.support | ¬ IsInitNat Γ k g }
    by_cases htail : tail.Nonempty
    · rw [support_piK_of_tail_nonempty h0 hinit htail]
      exact Set.Finite.insert _
        (((Set.finite_Iio k).image fun n : ℕ ↦ n • (1 : Γ)).subset
          fun _ ⟨n, hnk, _, _, hEq⟩ ↦ ⟨n, hnk, hEq.symm⟩)
    · rw [piK_of_tail_empty h0 hinit htail]
      have hsub : φ.support ⊆ (fun n : ℕ ↦ n • (1 : Γ)) '' Set.Iio k := by
        intro g hg
        by_contra hnot
        exact htail ⟨g, hg, fun ⟨n, hn, hEq⟩ ↦ hnot ⟨n, hn, hEq.symm⟩⟩
      exact ((Set.finite_Iio k).image _).subset hsub
  · rw [piK_of_not_isInitNat h0 hinit, support_single_of_ne one_ne_zero]
    exact Set.finite_singleton _

/-- Idempotence `π_k(π_k(φ)) = π_k(φ)` (`lemma_computations (2)`). -/
theorem piK_piK {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) (φ : HahnSeries Γ BoolSemifield) :
    piK k (piK k φ) = piK k φ := by
  classical
  by_cases h0 : φ = 0
  · subst h0; simp [piK_zero]
  have hpi0 : piK k φ ≠ 0 := mt (piK_eq_zero_iff k φ).mp h0
  have hord : (piK k φ).order = φ.order := by
    have := orderTop_piK k φ
    rwa [← order_eq_orderTop_of_ne_zero hpi0, ← order_eq_orderTop_of_ne_zero h0,
      WithTop.coe_eq_coe] at this
  by_cases hinit : IsInitNat Γ k φ.order
  · set tail : Set Γ := { g ∈ φ.support | ¬ IsInitNat Γ k g }
    by_cases htail : tail.Nonempty
    · set q := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail
      have hpi_supp : (piK k φ).support = insert q
          { g : Γ | ∃ n < k, n • (1 : Γ) ∈ φ.support ∧ n • (1 : Γ) < q ∧ g = n • (1 : Γ) } :=
        support_piK_of_tail_nonempty h0 hinit htail
      have hq_not : ¬ IsInitNat Γ k q :=
        ((φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail).2
      have htail_pi : { g ∈ (piK k φ).support | ¬ IsInitNat Γ k g } = {q} := by
        rw [hpi_supp]
        ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | ⟨n, hnk, _, _, rfl⟩, hg⟩
          · rfl
          · exact absurd ⟨n, hnk, rfl⟩ hg
        · rintro rfl; exact ⟨Or.inl rfl, hq_not⟩
      have htail_pi_ne : { g ∈ (piK k φ).support | ¬ IsInitNat Γ k g }.Nonempty := by
        rw [htail_pi]; exact Set.singleton_nonempty q
      have hmin_q :
          ((piK k φ).isWF_support.mono (Set.sep_subset (piK k φ).support _)).min htail_pi_ne =
            q := by
        set wf := (piK k φ).isWF_support.mono (Set.sep_subset (piK k φ).support _)
        apply le_antisymm
        · exact wf.min_le htail_pi_ne (by rw [htail_pi]; rfl)
        · have hm : wf.min htail_pi_ne ∈ ({q} : Set Γ) := by
            rw [← htail_pi]; exact wf.min_mem htail_pi_ne
          exact (Set.mem_singleton_iff.mp hm).ge
      have hinit' : IsInitNat Γ k (piK k φ).order := hord ▸ hinit
      apply boolHahn_ext_support
      rw [support_piK_of_tail_nonempty hpi0 hinit' htail_pi_ne, hmin_q, hpi_supp]
      ext g
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨n, hnk, hmem, hlt, rfl⟩)
        · exact Or.inl rfl
        · right
          rcases hmem with hqEq | ⟨m, _, hm_supp, _, hmEq⟩
          · exact absurd ⟨n, hnk, hqEq.symm⟩ hq_not
          · exact ⟨n, hnk, hmEq ▸ hm_supp, hlt, rfl⟩
      · rintro (rfl | ⟨n, hnk, hmem, hlt, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨n, hnk, Or.inr ⟨n, hnk, hmem, hlt, rfl⟩, hlt, rfl⟩
    · rw [piK_of_tail_empty h0 hinit htail]
      exact piK_of_tail_empty h0 hinit htail
  · have hinit' : ¬ IsInitNat Γ k (piK k φ).order := hord ▸ hinit
    rw [piK_of_not_isInitNat hpi0 hinit', hord, piK_of_not_isInitNat h0 hinit]

/-- Set of elementary `k`-series `Im(π_k) ⊆ BoolSemifield⟦Γ⟧`. -/
noncomputable def elemSeriesSet (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) : Set (HahnSeries Γ BoolSemifield) :=
  Set.range (piK k)

theorem mem_elemSeriesSet_iff {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    {k : ℕ} {φ : HahnSeries Γ BoolSemifield} :
    φ ∈ elemSeriesSet Γ k ↔ piK k φ = φ :=
  ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ piK_piK k ψ, fun h ↦ ⟨φ, h⟩⟩

/-- Elementary `k`-solutions `Sol_k(P) = Sol(P) ∩ Im(π_k)` over `Γ`. -/
noncomputable def elemSolSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) {S : SupportSet}
    (P : S.monomials → ℤ) : Set (HahnSeries Γ BoolSemifield) :=
  tropSolSet toReal P ∩ elemSeriesSet Γ S.k

@[simp]
theorem mem_elemSolSet_iff {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) {S : SupportSet}
    {P : S.monomials → ℤ} {φ : HahnSeries Γ BoolSemifield} :
    φ ∈ elemSolSet toReal P ↔ φ ∈ tropSolSet toReal P ∧ piK S.k φ = φ := by
  simp [elemSolSet, mem_elemSeriesSet_iff]

/-- The initial-segment finset `R = { n < k | n • 1 ∈ φ.support }` of `φ`. -/
noncomputable def initFinset {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [One Γ] (k : ℕ)
    (φ : HahnSeries Γ BoolSemifield) : Finset ℕ := by
  classical exact (Finset.range k).filter fun n ↦ n • (1 : Γ) ∈ φ.support

@[simp]
theorem mem_initFinset_iff {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [One Γ] {k : ℕ}
    {φ : HahnSeries Γ BoolSemifield} {n : ℕ} :
    n ∈ initFinset k φ ↔ n < k ∧ n • (1 : Γ) ∈ φ.support := by
  classical simp [initFinset]

/-- The tail series `B = φ|_{Γ \ [k - 1]}` of exponents not in `[k - 1]`. -/
noncomputable def tailSeries {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) (φ : HahnSeries Γ BoolSemifield) : HahnSeries Γ BoolSemifield := by
  classical
  exact (boolHahnEquivWF Γ).symm
    ⟨{ g ∈ φ.support | ¬ IsInitNat Γ k g }, φ.isWF_support.mono (Set.sep_subset φ.support _)⟩

@[simp]
theorem support_tailSeries {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) (φ : HahnSeries Γ BoolSemifield) :
    (tailSeries k φ).support = { g ∈ φ.support | ¬ IsInitNat Γ k g } := by
  classical simp [tailSeries]

end ElementaryKSeries

/-! ### 2. Derivative-order invariance and `|M|_R(q)` calculus -/

section OrderCalculus

/-- Derivative-order invariance `ord_t(d^j φ / dt^j) = ord_t(d^j (π_k φ) / dt^j)` for all
`j ≤ k` (`lemma_computations (4)` and repaired `lemma:new_Hahn` for `Γ = ℕ, ℤ, ℝ`). -/
theorem orderTop_iterate_tropDeriv_piK {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ]
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (k : ℕ) (φ : HahnSeries Γ BoolSemifield) {j : ℕ} (hjk : j ≤ k) :
    (tropDeriv^[j] (piK k φ)).orderTop = (tropDeriv^[j] φ).orderTop := by
  classical
  by_cases h0 : φ = 0
  · subst h0; simp [piK_zero]
  by_cases hinit : IsInitNat Γ k φ.order
  · set tail : Set Γ := { g ∈ φ.support | ¬ IsInitNat Γ k g }
    by_cases htail : tail.Nonempty
    · set q := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail
      have hq_mem : q ∈ tail := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail
      have hpi_supp : (piK k φ).support = insert q
          { g : Γ | ∃ n < k, n • (1 : Γ) ∈ φ.support ∧ n • (1 : Γ) < q ∧ g = n • (1 : Γ) } :=
        support_piK_of_tail_nonempty h0 hinit htail
      have hagree : ∀ a : Γ, (∀ m < j, a ≠ m • (1 : Γ)) →
          (a ∈ φ.support ∧ ∀ x ∈ φ.support, (∀ m < j, x ≠ m • (1 : Γ)) → a ≤ x) →
          a ∈ (piK k φ).support := by
        intro a hna ⟨ha_mem, ha_min⟩
        by_cases hqa : a = q
        · rw [hqa, hpi_supp]; exact Set.mem_insert q _
        · have hnot_tail : a ∉ tail := fun ht ↦ by
            have hle1 : q ≤ a :=
              (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_le htail ht
            have hle2 : a ≤ q := ha_min q hq_mem.1 fun m hm hEq ↦
              hq_mem.2 ⟨m, hm.trans_le hjk, hEq⟩
            exact hqa (le_antisymm hle2 hle1)
          have hinit_a : IsInitNat Γ k a := by
            by_contra hni; exact hnot_tail ⟨ha_mem, hni⟩
          rcases hinit_a with ⟨n, hnk, rfl⟩
          have hltq : n • (1 : Γ) < q := lt_of_le_of_ne
            (ha_min q hq_mem.1 fun m hm hEq ↦ hq_mem.2 ⟨m, hm.trans_le hjk, hEq⟩) hqa
          rw [hpi_supp]; exact Or.inr ⟨n, hnk, ha_mem, hltq, rfl⟩
      by_cases hder : tropDeriv^[j] φ = 0
      · have hsub := (iterate_tropDeriv_eq_zero_iff hshift φ j).mp hder
        have hsub' : (piK k φ).support ⊆ (fun n : ℕ ↦ n • (1 : Γ)) '' Set.Iio j :=
          (support_piK_subset k φ).trans hsub
        have hder_pi := (iterate_tropDeriv_eq_zero_iff hshift (piK k φ) j).mpr hsub'
        rw [hder, hder_pi]
      · have hord_mem : (tropDeriv^[j] φ).order ∈ (tropDeriv^[j] φ).support :=
          (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hder)
        obtain ⟨ha_mem, hna⟩ := (mem_support_iterate_tropDeriv φ j _).mp hord_mem
        set a := (tropDeriv^[j] φ).order + j • (1 : Γ)
        have ha_min : ∀ x ∈ φ.support, (∀ m < j, x ≠ m • (1 : Γ)) → a ≤ x := by
          intro x hx hnx
          obtain ⟨gx, hgx⟩ := hshift x j hnx
          have hgx_mem : gx ∈ (tropDeriv^[j] φ).support :=
            (mem_support_iterate_tropDeriv φ j gx).mpr ⟨hgx.symm ▸ hx, hgx.symm ▸ hnx⟩
          have hle := HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp hgx_mem)
          rw [← hgx]; exact add_le_add_left hle _
        have ha_pi : a ∈ (piK k φ).support := hagree a hna ⟨ha_mem, ha_min⟩
        have hord_pi_mem : (tropDeriv^[j] φ).order ∈ (tropDeriv^[j] (piK k φ)).support :=
          (mem_support_iterate_tropDeriv (piK k φ) j _).mpr ⟨ha_pi, hna⟩
        have hle1 : (tropDeriv^[j] (piK k φ)).orderTop ≤ (tropDeriv^[j] φ).orderTop := by
          rw [← order_eq_orderTop_of_ne_zero hder]
          exact orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hord_pi_mem)
        have hne_pi : tropDeriv^[j] (piK k φ) ≠ 0 :=
          ne_zero_of_coeff_ne_zero ((mem_support _ _).mp hord_pi_mem)
        have hle2 : (tropDeriv^[j] φ).orderTop ≤ (tropDeriv^[j] (piK k φ)).orderTop := by
          rw [← order_eq_orderTop_of_ne_zero hne_pi, ← order_eq_orderTop_of_ne_zero hder,
            WithTop.coe_le_coe]
          have hm := (mem_support_iterate_tropDeriv (piK k φ) j _).mp
            ((mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hne_pi))
          have hmem_phi : (tropDeriv^[j] (piK k φ)).order + j • (1 : Γ) ∈ φ.support :=
            support_piK_subset k φ hm.1
          have hmem_der : (tropDeriv^[j] (piK k φ)).order ∈ (tropDeriv^[j] φ).support :=
            (mem_support_iterate_tropDeriv φ j _).mpr ⟨hmem_phi, hm.2⟩
          exact order_le_of_coeff_ne_zero ((mem_support _ _).mp hmem_der)
        exact le_antisymm hle1 hle2
    · rw [piK_of_tail_empty h0 hinit htail]
  · rw [piK_of_not_isInitNat h0 hinit]
    have hna : ∀ m < j, φ.order ≠ m • (1 : Γ) := fun m hm hEq ↦ hinit ⟨m, hm.trans_le hjk, hEq⟩
    obtain ⟨g₀, hg₀⟩ := hshift φ.order j hna
    have hg₀_pi : g₀ ∈ (tropDeriv^[j] (HahnSeries.single φ.order 1)).support := by
      rw [mem_support_iterate_tropDeriv, support_single_of_ne one_ne_zero, Set.mem_singleton_iff]
      exact ⟨hg₀, hg₀.symm ▸ hna⟩
    have hg₀_phi : g₀ ∈ (tropDeriv^[j] φ).support := by
      rw [mem_support_iterate_tropDeriv]
      exact ⟨hg₀.symm ▸ ((mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)),
        hg₀.symm ▸ hna⟩
    have hle_pi : ∀ g ∈ (tropDeriv^[j] (HahnSeries.single φ.order 1)).support, g₀ ≤ g := by
      intro g hg
      obtain ⟨hmem, _⟩ := (mem_support_iterate_tropDeriv _ j g).mp hg
      rw [support_single_of_ne one_ne_zero, Set.mem_singleton_iff] at hmem
      have heq : g + j • (1 : Γ) = g₀ + j • (1 : Γ) := hmem.trans hg₀.symm
      exact (add_right_cancel heq).ge
    have hle_phi : ∀ g ∈ (tropDeriv^[j] φ).support, g₀ ≤ g := by
      intro g hg
      obtain ⟨hmem, _⟩ := (mem_support_iterate_tropDeriv φ j g).mp hg
      have hord : φ.order ≤ g + j • (1 : Γ) :=
        HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp hmem)
      rw [← hg₀] at hord
      exact le_of_add_le_add_right hord
    rw [HahnSeries.orderTop_eq_of_le hg₀_pi hle_pi,
      HahnSeries.orderTop_eq_of_le hg₀_phi hle_phi]

/-- Monomial order invariance under `π_k` for every monomial `M` of order `≤ k`
(`lemma_computations (4)` and repaired `lemma:new_Hahn`). -/
theorem orderTop_diffMonomialEval_piK {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ]
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    {k : ℕ} {M : ℕ →₀ ℕ} (hMk : diffOrder M ≤ k) (φ : HahnSeries Γ BoolSemifield) :
    (diffMonomialEval M (piK k φ)).orderTop = (diffMonomialEval M φ).orderTop := by
  rw [orderTop_diffMonomialEval, orderTop_diffMonomialEval, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := (le_diffOrder_of_ne_zero (Finsupp.mem_support_iff.mp hi)).trans hMk
  rw [orderTop_iterate_tropDeriv_piK hshift k φ hik]

theorem otdeInfOrd_piK {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ]
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (toReal : Γ →+ ℝ) {S : SupportSet} (P : S.monomials → ℤ)
    (φ : HahnSeries Γ BoolSemifield) :
    otdeInfOrd toReal P (piK S.k φ) = otdeInfOrd toReal P φ := by
  rw [otdeInfOrd_def, otdeInfOrd_def]
  refine Finset.inf_congr rfl fun M _ ↦ ?_
  have hMk : diffOrder M.1 ≤ S.k := diffOrder_le_iff.mpr (S.order_le M.1 M.2)
  simp only [otdeTermOrd_apply, orderTop_diffMonomialEval_piK hshift hMk φ]

theorem piK_mem_elemSolSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ]
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (toReal : Γ →+ ℝ) {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries Γ BoolSemifield} (hφ : φ ∈ tropSolSet toReal P) :
    piK S.k φ ∈ elemSolSet toReal P := by
  rw [mem_elemSolSet_iff]
  refine ⟨?_, piK_piK S.k φ⟩
  rw [mem_tropSolSet_iff, isBendPoint_iff] at hφ ⊢
  have hcongr : ∀ M ∈ S.monomials.attach,
      otdeTermOrd toReal P (piK S.k φ) M = otdeTermOrd toReal P φ M := fun M _ ↦ by
    have hMk : diffOrder M.1 ≤ S.k := diffOrder_le_iff.mpr (S.order_le M.1 M.2)
    simp only [otdeTermOrd_apply, orderTop_diffMonomialEval_piK hshift hMk φ]
  have hinf : S.monomials.attach.inf (otdeTermOrd toReal P (piK S.k φ)) =
      S.monomials.attach.inf (otdeTermOrd toReal P φ) := Finset.inf_congr rfl hcongr
  rw [hinf]
  rcases hφ with ⟨hne, x, hx, y, hy, hxy, hfx, hfy⟩
  exact ⟨hne, x, hx, y, hy, hxy, (hcongr x hx).trans hfx, (hcongr y hy).trans hfy⟩

/-- Constant term `c(M, R)` of `|M|_R(z)` (`eq:def_M_R_(z)`). -/
def constPart (M : ℕ →₀ ℕ) (R : Finset ℕ) : ℤ :=
  M.sum fun j m ↦
    (m : ℤ) *
      if h : (R.filter (j ≤ ·)).Nonempty then ((R.filter (j ≤ ·)).min' h : ℤ) - (j : ℤ)
      else -(j : ℤ)

theorem constPart_def (M : ℕ →₀ ℕ) (R : Finset ℕ) :
    constPart M R =
      M.sum fun j m ↦
        (m : ℤ) *
          if h : (R.filter (j ≤ ·)).Nonempty then ((R.filter (j ≤ ·)).min' h : ℤ) - (j : ℤ)
          else -(j : ℤ) := by
  rfl

/-- Slope `d(M, R) = ∑_{j > max R} m_j` of `|M|_R(z)` (`eq:def_M_R_(z)`). -/
def slopePart (M : ℕ →₀ ℕ) (R : Finset ℕ) : ℕ :=
  M.sum fun j m ↦ if (R.filter (j ≤ ·)).Nonempty then 0 else m

theorem slopePart_def (M : ℕ →₀ ℕ) (R : Finset ℕ) :
    slopePart M R = M.sum fun j m ↦ if (R.filter (j ≤ ·)).Nonempty then 0 else m := by
  rfl

/-- Evaluation `|M|_R(q) ∈ WithTop ℝ` (`def:values_of_evaluations`, `eq:def_M_R_infty`). -/
noncomputable def evalAt (M : ℕ →₀ ℕ) (R : Finset ℕ) (q : WithTop ℝ) : WithTop ℝ :=
  match q with
  | ⊤ => if slopePart M R = 0 then ((constPart M R : ℝ) : WithTop ℝ) else ⊤
  | (x : ℝ) => (((constPart M R : ℝ) + (slopePart M R : ℝ) * x : ℝ) : WithTop ℝ)

theorem evalAt_coe (M : ℕ →₀ ℕ) (R : Finset ℕ) (x : ℝ) :
    evalAt M R (x : WithTop ℝ) =
      (((constPart M R : ℝ) + (slopePart M R : ℝ) * x : ℝ) : WithTop ℝ) := by
  rfl

theorem evalAt_top (M : ℕ →₀ ℕ) (R : Finset ℕ) :
    evalAt M R ⊤ = if slopePart M R = 0 then ((constPart M R : ℝ) : WithTop ℝ) else ⊤ := by
  rfl

/-- Evaluation of the discriminant `Δ_{S,R}` at `(P, q) ∈ ℤ_S × 𝕋` (`def:disc_pols`). -/
noncomputable def discEval (S : SupportSet) (R : Finset ℕ) (P : S.monomials → ℤ)
    (q : WithTop ℝ) (M : S.monomials) : WithTop ℝ :=
  ((P M : ℝ) : WithTop ℝ) + evalAt M.1 R q

@[simp]
theorem discEval_apply (S : SupportSet) (R : Finset ℕ) (P : S.monomials → ℤ)
    (q : WithTop ℝ) (M : S.monomials) :
    discEval S R P q M = ((P M : ℝ) : WithTop ℝ) + evalAt M.1 R q := by
  rfl

/-- Weight `|M|_k = ∑_j (k - j) m_j` (`eq:polyinw`). -/
def kWeight (k : ℕ) (M : ℕ →₀ ℕ) : ℤ :=
  M.sum fun j m ↦ (m : ℤ) * ((k : ℤ) - (j : ℤ))

theorem kWeight_def (k : ℕ) (M : ℕ →₀ ℕ) :
    kWeight k M = M.sum fun j m ↦ (m : ℤ) * ((k : ℤ) - (j : ℤ)) := by
  rfl

/-- Evaluation of `|M|_∅((k : ℝ) + w)` equals `|M|_k + deg(M) * w` (`eq:polyinw`). -/
theorem evalAt_empty_add (k : ℕ) (M : ℕ →₀ ℕ) (w : ℝ) :
    evalAt M ∅ (((k : ℝ) + w : ℝ) : WithTop ℝ) =
      (((kWeight k M : ℝ) + (diffDeg M : ℝ) * w : ℝ) : WithTop ℝ) := by
  have hconst : constPart M ∅ = M.sum fun j m ↦ (m : ℤ) * (-(j : ℤ)) := by
    simp [constPart]
  have hslope : slopePart M ∅ = diffDeg M := by
    simp [slopePart, diffDeg_eq_sum, Finsupp.sum]
  rw [evalAt_coe, hconst, hslope]
  congr 1
  simp only [kWeight, diffDeg_eq_sum, Finsupp.sum, Int.cast_sum, Int.cast_mul, Int.cast_sub,
    Int.cast_natCast, Int.cast_neg, Nat.cast_sum]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma orderTop_iterate_tropDeriv_elem_eq {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1)
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (toReal : Γ →+ ℝ) (hone : toReal 1 = 1) {k j : ℕ} (hjk : j ≤ k)
    {φ : HahnSeries Γ BoolSemifield} (hpi : piK k φ = φ) (hφ0 : φ ≠ 0) :
    WithTop.map toReal (tropDeriv^[j] φ).orderTop =
      if h : ((initFinset k φ).filter (j ≤ ·)).Nonempty then
        (((((initFinset k φ).filter (j ≤ ·)).min' h : ℝ) - (j : ℝ) : ℝ) : WithTop ℝ)
      else match WithTop.map toReal (tailSeries k φ).orderTop with
        | ⊤ => ⊤
        | (x : ℝ) => ((x - (j : ℝ) : ℝ) : WithTop ℝ) := by
  classical
  have htoReal_nat : ∀ n : ℕ, toReal (n • (1 : Γ)) = n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => simp [succ_nsmul, map_add, ih, hone]
  have hR_lt_tail : ∀ r ∈ initFinset k φ, ∀ t ∈ (tailSeries k φ).support, r • (1 : Γ) < t := by
    intro r hr t ht
    rw [mem_initFinset_iff] at hr
    rw [support_tailSeries] at ht
    by_cases hinit : IsInitNat Γ k φ.order
    · set tail : Set Γ := { g ∈ φ.support | ¬ IsInitNat Γ k g }
      have htail : tail.Nonempty := ⟨t, ht⟩
      set q := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail
      have hq_not : ¬ IsInitNat Γ k q :=
        ((φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail).2
      have hpi_supp : φ.support = insert q
          { g : Γ | ∃ n < k, n • (1 : Γ) ∈ φ.support ∧ n • (1 : Γ) < q ∧ g = n • (1 : Γ) } := by
        have h2 := congrArg HahnSeries.support hpi
        rw [support_piK_of_tail_nonempty hφ0 hinit htail] at h2
        exact h2.symm
      have hr' := hr.2
      rw [hpi_supp] at hr'
      rcases hr' with hrq | ⟨_, _, _, hltq, hEq⟩
      · exact absurd ⟨r, hr.1, hrq.symm⟩ hq_not
      · have hqt : q ≤ t := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_le htail ht
        exact (hEq ▸ hltq).trans_le hqt
    · have h2 := congrArg HahnSeries.support ((piK_of_not_isInitNat hφ0 hinit).symm.trans hpi)
      rw [support_single_of_ne one_ne_zero] at h2
      have hrm : r • (1 : Γ) = φ.order := by
        have := hr.2; rw [← h2, Set.mem_singleton_iff] at this; exact this
      exact absurd ⟨r, hr.1, hrm.symm⟩ hinit
  split_ifs with hR
  · set r₀ := ((initFinset k φ).filter (j ≤ ·)).min' hR
    have hr₀_mem' : r₀ ∈ (initFinset k φ).filter (j ≤ ·) := Finset.min'_mem _ hR
    have hr₀_init : r₀ ∈ initFinset k φ := (Finset.mem_filter.mp hr₀_mem').1
    have hr₀_mem := hr₀_mem'
    rw [Finset.mem_filter, mem_initFinset_iff] at hr₀_mem
    have hjr₀ : j ≤ r₀ := hr₀_mem.2
    have hmem_der : (r₀ - j) • (1 : Γ) ∈ (tropDeriv^[j] φ).support := by
      rw [mem_support_iterate_tropDeriv]
      have hadd : (r₀ - j) • (1 : Γ) + j • (1 : Γ) = r₀ • (1 : Γ) := by
        rw [← add_nsmul, Nat.sub_add_cancel hjr₀]
      refine ⟨hadd ▸ hr₀_mem.1.2, fun m hm heq ↦ ?_⟩
      have heq' := hadd.symm.trans heq
      have hrm := nsmul_one_inj_of_pos hpos1 heq'
      omega
    have hle_der : ∀ g ∈ (tropDeriv^[j] φ).support, (r₀ - j) • (1 : Γ) ≤ g := by
      intro g hg
      obtain ⟨hg_mem, hna⟩ := (mem_support_iterate_tropDeriv φ j g).mp hg
      set a := g + j • (1 : Γ)
      have hr₀_le_a : r₀ • (1 : Γ) ≤ a := by
        by_cases hia : IsInitNat Γ k a
        · rcases hia with ⟨n, hnk, hna_eq⟩
          have hj_le_n : j ≤ n := by
            by_contra hlt
            exact hna n (lt_of_not_ge hlt) hna_eq
          have hn_mem : n ∈ (initFinset k φ).filter (j ≤ ·) :=
            Finset.mem_filter.mpr ⟨mem_initFinset_iff.mpr ⟨hnk, hna_eq ▸ hg_mem⟩, hj_le_n⟩
          have hr₀_le_n : r₀ ≤ n := Finset.min'_le _ n hn_mem
          rw [hna_eq]
          rcases lt_or_eq_of_le hr₀_le_n with hlt | rfl
          · exact (nsmul_one_lt_of_pos hpos1 hlt).le
          · exact le_rfl
        · have ht_mem : a ∈ (tailSeries k φ).support := by
            rw [support_tailSeries]; exact ⟨hg_mem, hia⟩
          exact (hR_lt_tail r₀ hr₀_init a ht_mem).le
      have hadd : (r₀ - j) • (1 : Γ) + j • (1 : Γ) = r₀ • (1 : Γ) := by
        rw [← add_nsmul, Nat.sub_add_cancel hjr₀]
      exact le_of_add_le_add_right (hadd.symm ▸ hr₀_le_a)
    rw [HahnSeries.orderTop_eq_of_le hmem_der hle_der, WithTop.map_coe, htoReal_nat,
      Nat.cast_sub hjr₀]
  · by_cases htail_zero : tailSeries k φ = 0
    · have htail_empty : { g ∈ φ.support | ¬ IsInitNat Γ k g } = ∅ := by
        rw [← support_tailSeries k φ, htail_zero, support_zero]
      have hsub : φ.support ⊆ (fun n : ℕ ↦ n • (1 : Γ)) '' Set.Iio j := by
        intro g hg
        have hinit_g : IsInitNat Γ k g := by
          by_contra hni
          have hmem : g ∈ ({ g ∈ φ.support | ¬ IsInitNat Γ k g } : Set Γ) := ⟨hg, hni⟩
          rw [htail_empty] at hmem; exact hmem
        rcases hinit_g with ⟨n, hnk, rfl⟩
        have hnj : n < j := by
          by_contra hjle
          exact hR ⟨n, Finset.mem_filter.mpr ⟨mem_initFinset_iff.mpr ⟨hnk, hg⟩, le_of_not_gt hjle⟩⟩
        exact ⟨n, hnj, rfl⟩
      have hder0 := (iterate_tropDeriv_eq_zero_iff hshift φ j).mpr hsub
      rw [hder0, htail_zero, orderTop_zero, WithTop.map_top]
    · set q := (tailSeries k φ).order
      have hq_mem_tail : q ∈ (tailSeries k φ).support :=
        (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr htail_zero)
      rw [support_tailSeries] at hq_mem_tail
      have hq_na : ∀ m < j, q ≠ m • (1 : Γ) := fun m hm hEq ↦
        hq_mem_tail.2 ⟨m, hm.trans_le hjk, hEq⟩
      obtain ⟨g₀, hg₀⟩ := hshift q j hq_na
      have hg₀_mem : g₀ ∈ (tropDeriv^[j] φ).support :=
        (mem_support_iterate_tropDeriv φ j g₀).mpr ⟨hg₀.symm ▸ hq_mem_tail.1, hg₀.symm ▸ hq_na⟩
      have hg₀_le : ∀ g ∈ (tropDeriv^[j] φ).support, g₀ ≤ g := by
        intro g hg
        obtain ⟨hg_mem, hna⟩ := (mem_support_iterate_tropDeriv φ j g).mp hg
        set a := g + j • (1 : Γ)
        have hq_le_a : q ≤ a := by
          by_cases hia : IsInitNat Γ k a
          · rcases hia with ⟨n, hnk, hna_eq⟩
            have hj_le_n : j ≤ n := by
              by_contra hlt; exact hna n (lt_of_not_ge hlt) hna_eq
            exfalso; exact hR ⟨n, Finset.mem_filter.mpr
              ⟨mem_initFinset_iff.mpr ⟨hnk, hna_eq ▸ hg_mem⟩, hj_le_n⟩⟩
          · have ha_tail : a ∈ (tailSeries k φ).support := by
              rw [support_tailSeries]; exact ⟨hg_mem, hia⟩
            exact HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp ha_tail)
        exact le_of_add_le_add_right (hg₀.symm ▸ hq_le_a)
      rw [HahnSeries.orderTop_eq_of_le hg₀_mem hg₀_le,
        ← order_eq_orderTop_of_ne_zero htail_zero, WithTop.map_coe, WithTop.map_coe]
      congr 1
      have hsum : toReal g₀ + toReal (j • (1 : Γ)) = toReal q := by
        rw [← map_add, hg₀]
      rw [htoReal_nat j] at hsum
      exact eq_sub_of_add_eq hsum

/-- Explicit formula `ord_t(E_M(φ)) = |M|_R(ord_t(B))` for every elementary `k`-series
`φ = R ∪ B ∈ Im(π_k)` (`lemma:explicit_computations` and repaired `lemma:new_Hahn`). -/
theorem orderTop_diffMonomialEval_piK_eq_evalAt {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1)
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (toReal : Γ →+ ℝ) (hone : toReal 1 = 1) {k : ℕ} {M : ℕ →₀ ℕ} (hMk : diffOrder M ≤ k)
    {φ : HahnSeries Γ BoolSemifield} (hpi : piK k φ = φ) (hφ0 : φ ≠ 0) :
    WithTop.map toReal (diffMonomialEval M φ).orderTop =
      evalAt M (initFinset k φ) (WithTop.map toReal (tailSeries k φ).orderTop) := by
  classical
  rw [orderTop_diffMonomialEval, Finsupp.sum]
  have hsum_map : ∀ (s : Finset ℕ) (f : ℕ → WithTop Γ),
      WithTop.map toReal (∑ i ∈ s, f i) = ∑ i ∈ s, WithTop.map toReal (f i) := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, WithTop.map_add toReal, ih]
  rw [hsum_map]
  have hnsmul_map : ∀ (m : ℕ) (x : WithTop Γ),
      WithTop.map toReal (m • x) = m • WithTop.map toReal x := by
    intro m x; induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul, WithTop.map_add toReal, ih]
  simp_rw [hnsmul_map]
  set q := WithTop.map toReal (tailSeries k φ).orderTop
  have hterm : ∀ j ∈ M.support,
      M j • WithTop.map toReal (tropDeriv^[j] φ).orderTop =
        M j • (if h : ((initFinset k φ).filter (j ≤ ·)).Nonempty then
          (((((initFinset k φ).filter (j ≤ ·)).min' h : ℝ) - (j : ℝ) : ℝ) : WithTop ℝ)
        else match q with
          | ⊤ => ⊤
          | (x : ℝ) => ((x - (j : ℝ) : ℝ) : WithTop ℝ)) := by
    intro j hj
    have hjk : j ≤ k := (le_diffOrder_of_ne_zero (Finsupp.mem_support_iff.mp hj)).trans hMk
    rw [orderTop_iterate_tropDeriv_elem_eq hpos1 hshift toReal hone hjk hpi hφ0]
  rw [Finset.sum_congr rfl hterm]
  have hm_nsmul : ∀ (m : ℕ) (r : ℝ),
      m • (r : WithTop ℝ) = (((m : ℝ) * r : ℝ) : WithTop ℝ) := by
    intro m r; induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, ih, ← WithTop.coe_add]
      congr 1; push_cast; ring
  cases hq : q with
  | top =>
    rw [evalAt_top]
    simp only [constPart, slopePart, Finsupp.sum]
    by_cases hslope : (∑ j ∈ M.support,
        if ((initFinset k φ).filter (j ≤ ·)).Nonempty then 0 else M j) = 0
    · simp only [hslope, ↓reduceIte]
      have hterm0 : ∀ j ∈ M.support,
          ((initFinset k φ).filter (j ≤ ·)).Nonempty := by
        intro j hj
        by_contra hne
        have hle := Finset.single_le_sum (f := fun j ↦
          if ((initFinset k φ).filter (j ≤ ·)).Nonempty then 0 else M j)
          (fun _ _ ↦ Nat.zero_le _) hj
        simp only [hne, ↓reduceIte, hslope, Nat.le_zero] at hle
        exact Finsupp.mem_support_iff.mp hj hle
      have hsum_coe : ∀ (s : Finset ℕ) (f : ℕ → ℤ),
          (((∑ j ∈ s, f j : ℤ) : ℝ) : WithTop ℝ) =
            ∑ j ∈ s, (((f j : ℤ) : ℝ) : WithTop ℝ) := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, Int.cast_add,
            WithTop.coe_add, ih]
      rw [hsum_coe]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne := hterm0 j hj
      simp only [hne, ↓reduceDIte]
      rw [hm_nsmul]
      congr 1; push_cast; ring
    · simp only [hslope, ↓reduceIte]
      have hex : ∃ j ∈ M.support, ¬ ((initFinset k φ).filter (j ≤ ·)).Nonempty := by
        by_contra hall; push Not at hall
        apply hslope; exact Finset.sum_eq_zero fun j hj ↦ by simp [hall j hj]
      obtain ⟨j₀, hj₀, hne₀⟩ := hex
      have hm_pos : 0 < M j₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₀)
      obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have htop_j : (M j₀ • (⊤ : WithTop ℝ)) = ⊤ := by rw [hm₀, succ_nsmul]; simp
      rw [← Finset.add_sum_erase M.support _ hj₀]
      simp only [hne₀, ↓reduceDIte, htop_j, top_add]
  | coe x =>
    rw [evalAt_coe]
    simp only [constPart, slopePart, Finsupp.sum]
    have hsum_coe : ∀ (s : Finset ℕ) (f : ℕ → ℝ),
        (∑ j ∈ s, (f j : WithTop ℝ)) = ((∑ j ∈ s, f j : ℝ) : WithTop ℝ) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, ih, WithTop.coe_add]
    have hrew : ∀ j ∈ M.support,
        M j • (if h : ((initFinset k φ).filter (j ≤ ·)).Nonempty then
          (((((initFinset k φ).filter (j ≤ ·)).min' h : ℝ) - (j : ℝ) : ℝ) : WithTop ℝ)
        else ((x - (j : ℝ) : ℝ) : WithTop ℝ)) =
          (((M j : ℝ) *
            (if h : ((initFinset k φ).filter (j ≤ ·)).Nonempty then
              (((initFinset k φ).filter (j ≤ ·)).min' h : ℝ) - (j : ℝ)
            else -(j : ℝ)) +
            ((if ((initFinset k φ).filter (j ≤ ·)).Nonempty then (0 : ℝ) else (M j : ℝ)) * x) :
              ℝ) : WithTop ℝ) := by
      intro j _
      split_ifs with hne
      · rw [hm_nsmul]; congr 1; ring
      · rw [hm_nsmul]; congr 1; ring
    rw [Finset.sum_congr rfl hrew, hsum_coe]
    congr 1
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> push_cast <;> ring

end OrderCalculus

end Papers.arxiv_2606_21829
