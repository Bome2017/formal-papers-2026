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

public import Papers.arxiv_2606_21829.Elementary

/-!
# Order-Theoretic Basis, Discriminant Hypersurfaces, and `[k - 1]^c` Minimal Solutions

This module formalizes §3.1–§3.3 of the paper: the order-theoretic basis theorem
(`prop:ot_basis`), initial/tail partitions `elemInitPart` and `elemTailPart`, canonical
`pairToBoolHahn` representatives, discriminant bend loci (`prop:discs`, `incidenceVar`),
and the complete characterization of minimal solutions of order `∉ [k - 1]` (`prop:poly`,
`prop:hcase`, `ex:A_k`, `prop:nothcase`, `rem:coro`).

## Main declarations

- `boolHahn_ext_of_support`, `ofFinset`, `finset_inf_add_right`
- `exists_minimal_le_of_mem_tropSolSet`, `natSolSet_eq_iUnion_minSolSet`,
  `minSolSet_tropSolSet_subset_elemSolSet`, `natElemSolSet`
- `elemInitPart`, `elemTailPart`, `pairToBoolHahn`
- `discBendSet`, `mem_elemSolSet_iff_discBendSet`, `incidenceVar`, `incidenceVar_eq_discBendSet`
- `natDeltaW`, `natElemSolSet_tail_eq_minSolSet`, `mem_natMinSolSetTail_iff`
- `discSliceHom`, `minDegSingLocus`, `maxDegSingLocus`, `homSingLocus`
- `natMinSolSetTail_homogeneous`, `natDeltaW_linear_eq`, `natMinSolSetTail_infinite_iff`
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

/-! ### 1. Order-theoretic basis and elementary `k`-decomposition -/

section BasisAndDecomposition

/-- Two Boolean Hahn series with identical supports are equal. -/
theorem boolHahn_ext_of_support {Γ : Type*} [PartialOrder Γ]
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

private lemma withTop_min_add_right' (a b c : WithTop ℝ) :
    min (a + c) (b + c) = min a b + c := by
  cases a with
  | top => cases b <;> cases c <;> simp
  | coe ra =>
    cases b with
    | top => cases c <;> simp
    | coe rb =>
      cases c with
      | top => simp
      | coe rc =>
        simp only [← WithTop.coe_add, ← WithTop.coe_min]
        congr 1
        rcases le_total ra rb with h | h <;> simp [h]

/-- Finite infimum over `WithTop ℝ` distributes over addition by a constant `c`. -/
theorem finset_inf_add_right {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ)
    (c : WithTop ℝ) : s.inf (fun i ↦ f i + c) = s.inf f + c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ih]
    exact withTop_min_add_right' _ _ _

/-- Boolean Hahn series supported on a finite set `F : Finset Γ`. -/
noncomputable def ofFinset (Γ : Type*) [LinearOrder Γ] (F : Finset Γ) :
    HahnSeries Γ BoolSemifield :=
  (boolHahnEquivWF Γ).symm ⟨(F : Set Γ), F.finite_toSet.isPWO.isWF⟩

theorem ofFinset_def (Γ : Type*) [LinearOrder Γ] (F : Finset Γ) :
    ofFinset Γ F = (boolHahnEquivWF Γ).symm ⟨(F : Set Γ), F.finite_toSet.isPWO.isWF⟩ := by
  rfl

@[simp]
theorem support_ofFinset (Γ : Type*) [LinearOrder Γ] (F : Finset Γ) :
    (ofFinset Γ F).support = (F : Set Γ) := by
  rw [ofFinset_def, support_boolHahnEquivWF_symm]

@[simp]
theorem ofFinset_eq_zero_iff {Γ : Type*} [LinearOrder Γ] {F : Finset Γ} :
    ofFinset Γ F = 0 ↔ F = ∅ := by
  rw [← support_eq_empty_iff, support_ofFinset, Finset.coe_eq_empty]

private lemma nsmul_one_lt_of_pos' {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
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

private lemma nsmul_one_inj_of_pos' {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) :
    Function.Injective (fun n : ℕ ↦ n • (1 : Γ)) := fun a b hab ↦ by
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hab (nsmul_one_lt_of_pos' hpos1 h).ne
  · rfl
  · exact absurd hab.symm (nsmul_one_lt_of_pos' hpos1 h).ne

/-- Every tropical solution over `Γ` contains a minimal solution (`prop:ot_basis`,
`prop:ot_basis_Hahn`). -/
theorem exists_minimal_le_of_mem_tropSolSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ]
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (toReal : Γ →+ ℝ) {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries Γ BoolSemifield} (hφ : φ ∈ tropSolSet toReal P) :
    ∃ ψ ∈ minSolSet (tropSolSet toReal P), ψ.support ⊆ φ.support := by
  classical
  have hpi : piK S.k φ ∈ tropSolSet toReal P :=
    ((mem_elemSolSet_iff toReal).mp (piK_mem_elemSolSet hshift toReal hφ)).1
  have hfin := support_piK_finite S.k φ
  set F₀ : Finset Γ := hfin.toFinset
  have hF₀ : ofFinset Γ F₀ = piK S.k φ := by
    apply boolHahn_ext_of_support; rw [support_ofFinset]; exact hfin.coe_toFinset
  have hclaim : ∀ n : ℕ, ∀ F : Finset Γ, F.card = n →
      ofFinset Γ F ∈ tropSolSet toReal P →
      ∃ ψ ∈ minSolSet (tropSolSet toReal P), ψ.support ⊆ (F : Set Γ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro F hFn hFmem
      by_cases hmin : ∀ η ∈ tropSolSet toReal P, η.support ⊆ (ofFinset Γ F).support →
          η = ofFinset Γ F
      · exact ⟨ofFinset Γ F, mem_minSolSet_iff.mpr ⟨hFmem, hmin⟩, by rw [support_ofFinset]⟩
      · push Not at hmin
        rcases hmin with ⟨η, hη_mem, hη_sub, hη_ne⟩
        rw [support_ofFinset] at hη_sub
        have hη_fin : η.support.Finite := F.finite_toSet.subset hη_sub
        set F' : Finset Γ := hη_fin.toFinset
        have hF'_sub : F' ⊆ F := fun g hg ↦ hη_sub (hη_fin.mem_toFinset.mp hg)
        have hF'_ne : F' ≠ F := fun hEq ↦ hη_ne <| by
          apply boolHahn_ext_of_support
          rw [support_ofFinset, ← hEq, hη_fin.coe_toFinset]
        have hF'_ssub : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hF'_sub, hF'_ne⟩
        have hF'_card : F'.card < n := hFn ▸ Finset.card_lt_card hF'_ssub
        have hF'_eq : ofFinset Γ F' = η := by
          apply boolHahn_ext_of_support; rw [support_ofFinset, hη_fin.coe_toFinset]
        obtain ⟨ψ, hψ_min, hψ_sub⟩ := ih F'.card hF'_card F' rfl (hF'_eq ▸ hη_mem)
        exact ⟨ψ, hψ_min, hψ_sub.trans fun g hg ↦ hF'_sub hg⟩
  obtain ⟨ψ, hψ_min, hψ_sub⟩ := hclaim F₀.card F₀ rfl (hF₀ ▸ hpi)
  have hF₀_sub : (F₀ : Set Γ) ⊆ φ.support := by
    intro g hg; exact support_piK_subset S.k φ (hfin.mem_toFinset.mp hg)
  exact ⟨ψ, hψ_min, hψ_sub.trans hF₀_sub⟩

/-- Minimal solutions form an order-theoretic basis for `Sol(P)` (`prop:ot_basis`). -/
theorem natSolSet_eq_iUnion_minSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    natSolSet P =
      ⋃ ψ ∈ minSolSet (natSolSet P), { φ ∈ natSolSet P | ψ.support ⊆ φ.support } := by
  ext φ; constructor
  · intro hφ
    have hφ' : φ ∈ tropSolSet (Nat.castAddMonoidHom ℝ) P := mem_natSolSet_iff.mp hφ
    obtain ⟨ψ, hψ, hsub⟩ :=
      exists_minimal_le_of_mem_tropSolSet shift_nat_exists (Nat.castAddMonoidHom ℝ) hφ'
    have hψ' : ψ ∈ minSolSet (natSolSet P) := by
      rw [mem_minSolSet_iff] at hψ ⊢
      exact ⟨mem_natSolSet_iff.mpr hψ.1, fun η hη hs ↦ hψ.2 η (mem_natSolSet_iff.mp hη) hs⟩
    exact Set.mem_iUnion₂.mpr ⟨ψ, hψ', hφ, hsub⟩
  · intro h
    obtain ⟨_, _, hφ, _⟩ := Set.mem_iUnion₂.mp h
    exact hφ

/-- Every minimal tropical solution is an elementary `k`-solution (`μ(Sol(P)) ⊆ Sol_k(P)`). -/
theorem minSolSet_tropSolSet_subset_elemSolSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ]
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (toReal : Γ →+ ℝ) {S : SupportSet} (P : S.monomials → ℤ) :
    minSolSet (tropSolSet toReal P) ⊆ elemSolSet toReal P := by
  intro ψ hψ
  rw [mem_minSolSet_iff] at hψ
  rw [mem_elemSolSet_iff]
  refine ⟨hψ.1, ?_⟩
  have hpi := ((mem_elemSolSet_iff toReal).mp (piK_mem_elemSolSet hshift toReal hψ.1)).1
  exact hψ.2 (piK S.k ψ) hpi (support_piK_subset S.k ψ)

/-- Elementary formal `k`-solutions `Sol_k(P) ⊆ BoolSemifield⟦ℕ⟧`. -/
noncomputable def natElemSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    Set (HahnSeries ℕ BoolSemifield) :=
  elemSolSet (Nat.castAddMonoidHom ℝ) P

@[simp]
theorem mem_natElemSolSet_iff {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℕ BoolSemifield} :
    φ ∈ natElemSolSet P ↔ φ ∈ natSolSet P ∧ piK S.k φ = φ := by
  rw [natElemSolSet, mem_elemSolSet_iff, mem_natSolSet_iff]

/-- Part of a solution set of order in `[k - 1]` (via `orderTop`, excluding `0`). -/
def elemInitPart (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ] (k : ℕ)
    (A : Set (HahnSeries Γ BoolSemifield)) : Set (HahnSeries Γ BoolSemifield) :=
  { φ ∈ A | ∃ n < k, φ.orderTop = ((n • (1 : Γ) : Γ) : WithTop Γ) }

/-- Part of a solution set of order outside `[k - 1]` (via `orderTop`, including `0` if
in `A`). -/
def elemTailPart (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ] (k : ℕ)
    (A : Set (HahnSeries Γ BoolSemifield)) : Set (HahnSeries Γ BoolSemifield) :=
  { φ ∈ A | ¬ ∃ n < k, φ.orderTop = ((n • (1 : Γ) : Γ) : WithTop Γ) }

theorem mem_elemInitPart_iff {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ] {k : ℕ}
    {A : Set (HahnSeries Γ BoolSemifield)} {φ : HahnSeries Γ BoolSemifield} :
    φ ∈ elemInitPart Γ k A ↔
      φ ∈ A ∧ ∃ n < k, φ.orderTop = ((n • (1 : Γ) : Γ) : WithTop Γ) :=
  Iff.rfl

theorem mem_elemTailPart_iff {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ] {k : ℕ}
    {A : Set (HahnSeries Γ BoolSemifield)} {φ : HahnSeries Γ BoolSemifield} :
    φ ∈ elemTailPart Γ k A ↔
      φ ∈ A ∧ ¬ ∃ n < k, φ.orderTop = ((n • (1 : Γ) : Γ) : WithTop Γ) :=
  Iff.rfl

theorem elemInitPart_union_tail (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ] (k : ℕ)
    (A : Set (HahnSeries Γ BoolSemifield)) :
    elemInitPart Γ k A ∪ elemTailPart Γ k A = A := by
  ext φ; simp only [Set.mem_union, mem_elemInitPart_iff, mem_elemTailPart_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
  by_cases hq : ∃ n < k, φ.orderTop = ((n • (1 : Γ) : Γ) : WithTop Γ)
  · exact Or.inl ⟨h, hq⟩
  · exact Or.inr ⟨h, hq⟩

theorem elemInitPart_disjoint_tail (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (k : ℕ) (A : Set (HahnSeries Γ BoolSemifield)) :
    Disjoint (elemInitPart Γ k A) (elemTailPart Γ k A) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2

@[simp]
theorem zero_notMem_elemInitPart {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ] {k : ℕ}
    {A : Set (HahnSeries Γ BoolSemifield)} :
    (0 : HahnSeries Γ BoolSemifield) ∉ elemInitPart Γ k A := by
  rw [mem_elemInitPart_iff, HahnSeries.orderTop_zero]
  rintro ⟨_, _, _, h⟩
  exact WithTop.top_ne_coe h

@[simp]
theorem zero_mem_elemTailPart_iff {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ] {k : ℕ}
    {A : Set (HahnSeries Γ BoolSemifield)} :
    (0 : HahnSeries Γ BoolSemifield) ∈ elemTailPart Γ k A ↔
      (0 : HahnSeries Γ BoolSemifield) ∈ A := by
  rw [mem_elemTailPart_iff, HahnSeries.orderTop_zero]
  refine ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, fun ⟨_, _, h⟩ ↦ WithTop.top_ne_coe h⟩⟩

theorem mem_elemInitPart_iff_ne_zero {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    {k : ℕ} {A : Set (HahnSeries Γ BoolSemifield)} {φ : HahnSeries Γ BoolSemifield} :
    φ ∈ elemInitPart Γ k A ↔ φ ∈ A ∧ φ ≠ 0 ∧ IsInitNat Γ k φ.order := by
  rw [mem_elemInitPart_iff]
  by_cases h0 : φ = 0
  · subst h0
    rw [HahnSeries.orderTop_zero]
    constructor
    · rintro ⟨_, _, _, h⟩; exact False.elim (WithTop.top_ne_coe h)
    · rintro ⟨_, h00, _⟩; exact False.elim (h00 rfl)
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, isInitNat_iff]
    constructor
    · rintro ⟨hA, n, hn, hEq⟩
      exact ⟨hA, h0, n, hn, WithTop.coe_eq_coe.mp hEq⟩
    · rintro ⟨hA, _, n, hn, hEq⟩
      exact ⟨hA, n, hn, WithTop.coe_eq_coe.mpr hEq⟩

theorem mem_elemTailPart_iff_ne_zero {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    {k : ℕ} {A : Set (HahnSeries Γ BoolSemifield)} {φ : HahnSeries Γ BoolSemifield} :
    φ ∈ elemTailPart Γ k A ↔ φ ∈ A ∧ (φ = 0 ∨ ¬ IsInitNat Γ k φ.order) := by
  rw [mem_elemTailPart_iff]
  by_cases h0 : φ = 0
  · subst h0
    rw [HahnSeries.orderTop_zero]
    constructor
    · intro h; exact ⟨h.1, Or.inl rfl⟩
    · intro h; exact ⟨h.1, fun ⟨_, _, heq⟩ ↦ WithTop.top_ne_coe heq⟩
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, isInitNat_iff]
    constructor
    · rintro ⟨hA, hnot⟩
      refine ⟨hA, Or.inr fun ⟨n, hn, hEq⟩ ↦ hnot ⟨n, hn, WithTop.coe_eq_coe.mpr hEq⟩⟩
    · rintro ⟨hA, hEq0 | hnot⟩
      · exact absurd hEq0 h0
      · exact ⟨hA, fun ⟨n, hn, hEq⟩ ↦ hnot ⟨n, hn, WithTop.coe_eq_coe.mp hEq⟩⟩

theorem mem_elemInitPart_of_ne_zero {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    {k : ℕ} {A : Set (HahnSeries Γ BoolSemifield)} {φ : HahnSeries Γ BoolSemifield}
    (h0 : φ ≠ 0) :
    φ ∈ elemInitPart Γ k A ↔ φ ∈ A ∧ IsInitNat Γ k φ.order := by
  rw [mem_elemInitPart_iff_ne_zero]
  exact ⟨fun ⟨hA, _, hi⟩ ↦ ⟨hA, hi⟩, fun ⟨hA, hi⟩ ↦ ⟨hA, h0, hi⟩⟩

theorem mem_elemTailPart_of_ne_zero {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    {k : ℕ} {A : Set (HahnSeries Γ BoolSemifield)} {φ : HahnSeries Γ BoolSemifield}
    (h0 : φ ≠ 0) :
    φ ∈ elemTailPart Γ k A ↔ φ ∈ A ∧ ¬ IsInitNat Γ k φ.order := by
  rw [mem_elemTailPart_iff_ne_zero]
  exact ⟨fun ⟨hA, h⟩ ↦ ⟨hA, h.resolve_left h0⟩, fun ⟨hA, hni⟩ ↦ ⟨hA, Or.inr hni⟩⟩

example :
    (0 : HahnSeries ℝ BoolSemifield) ∉ elemInitPart ℝ 1 {0} ∧
      (0 : HahnSeries ℝ BoolSemifield) ∈ elemTailPart ℝ 1 {0} :=
  ⟨zero_notMem_elemInitPart, zero_mem_elemTailPart_iff.mpr (Set.mem_singleton 0)⟩

/-- Construct the Boolean Hahn series `R ∪ B` from `R : Finset ℕ` and `B : WithTop Γ`. -/
noncomputable def pairToBoolHahn (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (R : Finset ℕ) (B : WithTop Γ) : HahnSeries Γ BoolSemifield :=
  match B with
  | ⊤ => ofFinset Γ (R.image fun n ↦ n • (1 : Γ))
  | (q : Γ) => ofFinset Γ (insert q (R.image fun n ↦ n • (1 : Γ)))

theorem pairToBoolHahn_top (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (R : Finset ℕ) :
    pairToBoolHahn Γ R ⊤ = ofFinset Γ (R.image fun n ↦ n • (1 : Γ)) := by
  rfl

theorem pairToBoolHahn_coe (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (R : Finset ℕ) (q : Γ) :
    pairToBoolHahn Γ R (q : WithTop Γ) =
      ofFinset Γ (insert q (R.image fun n ↦ n • (1 : Γ))) := by
  rfl

@[simp]
theorem support_pairToBoolHahn_top (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (R : Finset ℕ) :
    (pairToBoolHahn Γ R ⊤).support = (fun n : ℕ ↦ n • (1 : Γ)) '' (R : Set ℕ) := by
  rw [pairToBoolHahn_top, support_ofFinset, Finset.coe_image]

@[simp]
theorem support_pairToBoolHahn_coe (Γ : Type*) [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    (R : Finset ℕ) (q : Γ) :
    (pairToBoolHahn Γ R (q : WithTop Γ)).support =
      insert q ((fun n : ℕ ↦ n • (1 : Γ)) '' (R : Set ℕ)) := by
  rw [pairToBoolHahn_coe, support_ofFinset, Finset.coe_insert, Finset.coe_image]

theorem piK_pairToBoolHahn_top {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [One Γ] {k : ℕ} {R : Finset ℕ} (hRk : R ⊆ Finset.range k) :
    piK k (pairToBoolHahn Γ R ⊤) = pairToBoolHahn Γ R ⊤ := by
  classical
  by_cases hRe : R = ∅
  · subst hRe
    have hz : pairToBoolHahn Γ ∅ ⊤ = 0 := by
      rw [pairToBoolHahn_top, Finset.image_empty, ofFinset_eq_zero_iff]
    rw [hz, piK_zero]
  have hne : pairToBoolHahn Γ R ⊤ ≠ 0 := by
    intro h0
    have hsup := congrArg HahnSeries.support h0
    rw [support_pairToBoolHahn_top, support_zero] at hsup
    obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hRe
    have : n • (1 : Γ) ∈ (∅ : Set Γ) := hsup ▸ ⟨n, hn, rfl⟩
    exact this
  have hord : IsInitNat Γ k (pairToBoolHahn Γ R ⊤).order := by
    have hm := (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hne)
    rw [support_pairToBoolHahn_top] at hm
    rcases hm with ⟨n, hn, hEq⟩
    exact isInitNat_iff.mpr ⟨n, Finset.mem_range.mp (hRk hn), hEq.symm⟩
  have htail :
      ¬ ({ g ∈ (pairToBoolHahn Γ R ⊤).support | ¬ IsInitNat Γ k g } : Set Γ).Nonempty := by
    rintro ⟨g, hg, hni⟩
    rw [support_pairToBoolHahn_top] at hg
    rcases hg with ⟨n, hn, rfl⟩
    exact hni (isInitNat_iff.mpr ⟨n, Finset.mem_range.mp (hRk hn), rfl⟩)
  exact piK_of_tail_empty hne hord htail

theorem initFinset_pairToBoolHahn_top {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) {k : ℕ} {R : Finset ℕ}
    (hRk : R ⊆ Finset.range k) :
    initFinset k (pairToBoolHahn Γ R ⊤) = R := by
  ext n
  rw [mem_initFinset_iff, support_pairToBoolHahn_top]
  constructor
  · rintro ⟨_, m, hm, hEq⟩
    rwa [← nsmul_one_inj_of_pos' hpos1 hEq]
  · intro hn
    exact ⟨Finset.mem_range.mp (hRk hn), n, hn, rfl⟩

theorem tailSeries_pairToBoolHahn_top {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [One Γ]
    {k : ℕ} {R : Finset ℕ} (hRk : R ⊆ Finset.range k) :
    tailSeries k (pairToBoolHahn Γ R ⊤) = 0 := by
  rw [← support_eq_empty_iff, support_tailSeries, support_pairToBoolHahn_top]
  ext g; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨n, hn, rfl⟩ hni
  exact hni (isInitNat_iff.mpr ⟨n, Finset.mem_range.mp (hRk hn), rfl⟩)

theorem piK_pairToBoolHahn_coe {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [One Γ] {k : ℕ} {R : Finset ℕ}
    (hRk : R ⊆ Finset.range k) {q : Γ} (hq : ¬ IsInitNat Γ k q)
    (hlt : ∀ n ∈ R, n • (1 : Γ) < q) :
    piK k (pairToBoolHahn Γ R (q : WithTop Γ)) = pairToBoolHahn Γ R (q : WithTop Γ) := by
  classical
  by_cases hRe : R = ∅
  · subst hRe
    have hEq : pairToBoolHahn Γ ∅ (q : WithTop Γ) = HahnSeries.single q 1 := by
      apply boolHahn_ext_of_support
      rw [support_pairToBoolHahn_coe, Finset.coe_empty, Set.image_empty, Set.insert_eq,
        Set.union_empty, support_single_of_ne one_ne_zero]
    rw [hEq]
    have h0 : (HahnSeries.single q (1 : BoolSemifield)) ≠ 0 := by
      intro h; exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp h)
    have hord : (HahnSeries.single q (1 : BoolSemifield)).order = q := by
      rw [order_single one_ne_zero]
    have hpi := piK_of_not_isInitNat h0 (hord ▸ hq)
    rwa [hord] at hpi
  have hne : pairToBoolHahn Γ R (q : WithTop Γ) ≠ 0 := by
    intro h0
    have hsup := congrArg HahnSeries.support h0
    rw [support_pairToBoolHahn_coe, support_zero] at hsup
    exact (Set.insert_nonempty _ _).ne_empty hsup
  obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hRe
  have hord_lt : (pairToBoolHahn Γ R (q : WithTop Γ)).order ≤ n₀ • (1 : Γ) := by
    refine order_le_of_coeff_ne_zero ((mem_support _ _).mp ?_)
    rw [support_pairToBoolHahn_coe]
    exact Or.inr ⟨n₀, hn₀, rfl⟩
  have hord_mem : (pairToBoolHahn Γ R (q : WithTop Γ)).order ∈
      (pairToBoolHahn Γ R (q : WithTop Γ)).support :=
    (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hne)
  rw [support_pairToBoolHahn_coe] at hord_mem
  have hord_init : IsInitNat Γ k (pairToBoolHahn Γ R (q : WithTop Γ)).order := by
    rcases hord_mem with hq_eq | ⟨n, hn, hEq⟩
    · exfalso; exact (hlt n₀ hn₀).not_ge (hq_eq ▸ hord_lt)
    · exact isInitNat_iff.mpr ⟨n, Finset.mem_range.mp (hRk hn), hEq.symm⟩
  have htail_eq : { g ∈ (pairToBoolHahn Γ R (q : WithTop Γ)).support | ¬ IsInitNat Γ k g } =
      {q} := by
    ext g
    rw [Set.mem_ofPred_eq, support_pairToBoolHahn_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨n, hn, rfl⟩, hni⟩
      · rfl
      · exact absurd (isInitNat_iff.mpr ⟨n, Finset.mem_range.mp (hRk hn), rfl⟩) hni
    · rintro rfl; exact ⟨Or.inl rfl, hq⟩
  have htail_ne :
      { g ∈ (pairToBoolHahn Γ R (q : WithTop Γ)).support | ¬ IsInitNat Γ k g }.Nonempty := by
    rw [htail_eq]; exact Set.singleton_nonempty q
  have hmin_q :
      ((pairToBoolHahn Γ R (q : WithTop Γ)).isWF_support.mono
        (Set.sep_subset _ _)).min htail_ne = q := by
    set wf := (pairToBoolHahn Γ R (q : WithTop Γ)).isWF_support.mono (Set.sep_subset _ _)
    apply le_antisymm
    · exact wf.min_le htail_ne (by rw [htail_eq]; rfl)
    · have hm : wf.min htail_ne ∈ ({q} : Set Γ) := by rw [← htail_eq]; exact wf.min_mem htail_ne
      exact (Set.mem_singleton_iff.mp hm).ge
  apply boolHahn_ext_of_support
  rw [support_piK_of_tail_nonempty hne hord_init htail_ne, hmin_q, support_pairToBoolHahn_coe]
  ext g; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro (rfl | ⟨n, hn, hmem, _, rfl⟩)
    · exact Or.inl rfl
    · rcases hmem with hqn | ⟨m, hm, hmEq⟩
      · exact absurd (isInitNat_iff.mpr ⟨n, hn, hqn.symm⟩) hq
      · exact Or.inr ⟨m, hm, hmEq⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, Finset.mem_range.mp (hRk hn), Or.inr ⟨n, hn, rfl⟩, hlt n hn, rfl⟩

theorem initFinset_pairToBoolHahn_coe {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) {k : ℕ} {R : Finset ℕ}
    (hRk : R ⊆ Finset.range k) {q : Γ} (hq : ¬ IsInitNat Γ k q) :
    initFinset k (pairToBoolHahn Γ R (q : WithTop Γ)) = R := by
  ext n
  rw [mem_initFinset_iff, support_pairToBoolHahn_coe, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro ⟨hnk, hq_eq | ⟨m, hm, hEq⟩⟩
    · exact absurd (isInitNat_iff.mpr ⟨n, hnk, hq_eq.symm⟩) hq
    · rw [Finset.mem_coe] at hm
      rwa [← nsmul_one_inj_of_pos' hpos1 hEq]
  · intro hn; exact ⟨Finset.mem_range.mp (hRk hn), Or.inr ⟨n, Finset.mem_coe.mpr hn, rfl⟩⟩

theorem orderTop_tailSeries_pairToBoolHahn_coe {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [One Γ] {k : ℕ} {R : Finset ℕ} (hRk : R ⊆ Finset.range k)
    {q : Γ} (hq : ¬ IsInitNat Γ k q) :
    (tailSeries k (pairToBoolHahn Γ R (q : WithTop Γ))).orderTop = (q : WithTop Γ) := by
  have hsupp : (tailSeries k (pairToBoolHahn Γ R (q : WithTop Γ))).support = {q} := by
    rw [support_tailSeries, support_pairToBoolHahn_coe]
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨n, hn, rfl⟩, hni⟩
      · rfl
      · exact absurd (isInitNat_iff.mpr ⟨n, Finset.mem_range.mp (hRk hn), rfl⟩) hni
    · rintro rfl; exact ⟨Or.inl rfl, hq⟩
  have hEq : tailSeries k (pairToBoolHahn Γ R (q : WithTop Γ)) = HahnSeries.single q 1 := by
    apply boolHahn_ext_of_support; rw [hsupp, support_single_of_ne one_ne_zero]
  rw [hEq, HahnSeries.orderTop_single one_ne_zero]

end BasisAndDecomposition

/-! ### 2. Discriminant bend loci and incidence variety -/

section DiscriminantHypersurfaces

/-- Bend locus `V(Δ_{S,R}) ⊂ ℤ_S × 𝕋` of the discriminant `Δ_{S,R}`. -/
def discBendSet (S : SupportSet) (R : Finset ℕ) : Set ((S.monomials → ℤ) × WithTop ℝ) :=
  { x | IsBendPoint S.monomials.attach (discEval S R x.1 x.2) }

@[simp]
theorem mem_discBendSet_iff {S : SupportSet} {R : Finset ℕ} {P : S.monomials → ℤ}
    {q : WithTop ℝ} :
    (P, q) ∈ discBendSet S R ↔ IsBendPoint S.monomials.attach (discEval S R P q) :=
  Iff.rfl

/-- Characterization of elementary `k`-solutions via discriminants (`prop:discs`). -/
theorem mem_elemSolSet_iff_discBendSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1)
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (toReal : Γ →+ ℝ) (hone : toReal 1 = 1) {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries Γ BoolSemifield} (hpi : piK S.k φ = φ) (hφ0 : φ ≠ 0) :
    φ ∈ elemSolSet toReal P ↔
      (P, WithTop.map toReal (tailSeries S.k φ).orderTop) ∈
        discBendSet S (initFinset S.k φ) := by
  rw [mem_elemSolSet_iff, and_iff_left hpi, mem_tropSolSet_iff, isBendPoint_iff,
    mem_discBendSet_iff, isBendPoint_iff]
  have hcongr : ∀ M ∈ S.monomials.attach,
      otdeTermOrd toReal P φ M =
        discEval S (initFinset S.k φ) P (WithTop.map toReal (tailSeries S.k φ).orderTop) M := by
    intro M _
    have hMk : diffOrder M.1 ≤ S.k := diffOrder_le_iff.mpr (S.order_le M.1 M.2)
    rw [otdeTermOrd_apply, discEval_apply,
      orderTop_diffMonomialEval_piK_eq_evalAt hpos1 hshift toReal hone hMk hpi hφ0]
  have hinf : S.monomials.attach.inf (otdeTermOrd toReal P φ) =
      S.monomials.attach.inf
        (discEval S (initFinset S.k φ) P (WithTop.map toReal (tailSeries S.k φ).orderTop)) :=
    Finset.inf_congr rfl hcongr
  rw [hinf]
  constructor <;> rintro ⟨hne, x, hx, y, hy, hxy, hfx, hfy⟩
  · exact ⟨hne, x, hx, y, hy, hxy, (hcongr x hx).symm.trans hfx, (hcongr y hy).symm.trans hfy⟩
  · exact ⟨hne, x, hx, y, hy, hxy, (hcongr x hx).trans hfx, (hcongr y hy).trans hfy⟩

/-- Specialization of `prop:discs` to formal power series `Γ = ℕ`. -/
theorem mem_natElemSolSet_iff_discBendSet {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℕ BoolSemifield} (hpi : piK S.k φ = φ) (hφ0 : φ ≠ 0) :
    φ ∈ natElemSolSet P ↔
      (P, WithTop.map (Nat.castAddMonoidHom ℝ) (tailSeries S.k φ).orderTop) ∈
        discBendSet S (initFinset S.k φ) :=
  mem_elemSolSet_iff_discBendSet Nat.one_pos shift_nat_exists (Nat.castAddMonoidHom ℝ)
    Nat.cast_one hpi hφ0

/-- Incidence variety `I_S = { (P, φ) ∈ ℤ_S × Im(π_k) | φ ∈ Sol_k(P) }` (`eq:IVar`). -/
noncomputable def incidenceVar (S : SupportSet) :
    Set ((S.monomials → ℤ) × HahnSeries ℕ BoolSemifield) :=
  { x | x.2 ∈ natElemSolSet x.1 }

theorem incidenceVar_eq_discBendSet (S : SupportSet) :
    incidenceVar S =
      { x : (S.monomials → ℤ) × HahnSeries ℕ BoolSemifield |
        x.2 ≠ 0 ∧ piK S.k x.2 = x.2 ∧
          (x.1, WithTop.map (Nat.castAddMonoidHom ℝ) (tailSeries S.k x.2).orderTop) ∈
            discBendSet S (initFinset S.k x.2) } := by
  ext ⟨P, φ⟩
  change φ ∈ natElemSolSet P ↔ _
  constructor
  · intro hφ
    have hpi : piK S.k φ = φ := (mem_natElemSolSet_iff.mp hφ).2
    have h0 : φ ≠ 0 := fun h ↦
      zero_notMem_tropSolSet (Nat.castAddMonoidHom ℝ) P
        (mem_natSolSet_iff.mp (h ▸ (mem_natElemSolSet_iff.mp hφ).1))
    exact ⟨h0, hpi, (mem_natElemSolSet_iff_discBendSet hpi h0).mp hφ⟩
  · rintro ⟨h0, hpi, hdisc⟩
    exact (mem_natElemSolSet_iff_discBendSet hpi h0).mpr hdisc

end DiscriminantHypersurfaces

/-! ### 3. Minimal solutions with order outside `[k - 1]` -/

section OutsideInitSegment

/-- Evaluation `Δ_{S,∅}|_P(w)` in shifted variable `w = z - k` (`eq:polyinw`). -/
noncomputable def natDeltaW (S : SupportSet) (P : S.monomials → ℤ) (w : ℝ)
    (M : S.monomials) : WithTop ℝ :=
  ((P M : ℝ) : WithTop ℝ) +
    (((kWeight S.k M.1 : ℝ) + (diffDeg M.1 : ℝ) * w : ℝ) : WithTop ℝ)

@[simp]
theorem natDeltaW_apply (S : SupportSet) (P : S.monomials → ℤ) (w : ℝ) (M : S.monomials) :
    natDeltaW S P w M =
      ((P M : ℝ) : WithTop ℝ) +
        (((kWeight S.k M.1 : ℝ) + (diffDeg M.1 : ℝ) * w : ℝ) : WithTop ℝ) := by
  rfl

theorem discEval_empty_eq_natDeltaW (S : SupportSet) (P : S.monomials → ℤ) (w : ℝ)
    (M : S.monomials) :
    discEval S ∅ P (((S.k : ℝ) + w : ℝ) : WithTop ℝ) M = natDeltaW S P w M := by
  rw [discEval_apply, evalAt_empty_add, natDeltaW_apply]

/-- Equality `Sol_k(P, [k - 1]^c) = μ(P, [k - 1]^c)` (`prop:poly`). -/
theorem natElemSolSet_tail_eq_minSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    elemTailPart ℕ S.k (natElemSolSet P) = elemTailPart ℕ S.k (minSolSet (natSolSet P)) := by
  ext φ
  rw [mem_elemTailPart_iff_ne_zero, mem_elemTailPart_iff_ne_zero]
  constructor
  · rintro ⟨hφ, h0_or_ni⟩
    have h0 : φ ≠ 0 := fun h ↦
      zero_notMem_tropSolSet (Nat.castAddMonoidHom ℝ) P
        (mem_natSolSet_iff.mp (h ▸ (mem_natElemSolSet_iff.mp hφ).1))
    have hni : ¬ IsInitNat ℕ S.k φ.order := h0_or_ni.resolve_left h0
    have hsing : φ = HahnSeries.single φ.order 1 :=
      (mem_natElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
    refine ⟨mem_minSolSet_iff.mpr ⟨(mem_natElemSolSet_iff.mp hφ).1, fun ψ hψ hsub ↦ ?_⟩,
      Or.inr hni⟩
    have hψ0 : ψ ≠ 0 := fun h ↦
      zero_notMem_tropSolSet (Nat.castAddMonoidHom ℝ) P (mem_natSolSet_iff.mp (h ▸ hψ))
    have hψ_sub : ψ.support ⊆ {φ.order} := by
      rw [hsing, support_single_of_ne one_ne_zero] at hsub; exact hsub
    have hψ_sup : ψ.support = φ.support := by
      rw [hsing, support_single_of_ne one_ne_zero]
      obtain ⟨g, hg⟩ := support_nonempty_iff.mpr hψ0
      have hgq : g = φ.order := Set.mem_singleton_iff.mp (hψ_sub hg)
      ext x; constructor
      · intro hx; exact hψ_sub hx
      · intro hx; rw [Set.mem_singleton_iff.mp hx, ← hgq]; exact hg
    exact boolHahn_ext_of_support hψ_sup
  · rintro ⟨hφ, h0_or_ni⟩
    rw [mem_minSolSet_iff] at hφ
    have hφ' : φ ∈ minSolSet (tropSolSet (Nat.castAddMonoidHom ℝ) P) :=
      mem_minSolSet_iff.mpr
        ⟨mem_natSolSet_iff.mp hφ.1, fun ψ hψ hsub ↦ hφ.2 ψ (mem_natSolSet_iff.mpr hψ) hsub⟩
    have hel := (mem_elemSolSet_iff _).mp
      (minSolSet_tropSolSet_subset_elemSolSet shift_nat_exists _ P hφ')
    exact ⟨mem_natElemSolSet_iff.mpr ⟨mem_natSolSet_iff.mpr hel.1, hel.2⟩, h0_or_ni⟩

/-- Characterization `μ(P, [k - 1]^c) ≃ V(Δ_{S,∅}|_P) ∩ ℕ` via `w ↦ t^{k + w}` (`prop:poly`). -/
theorem mem_natMinSolSetTail_iff {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℕ BoolSemifield} :
    φ ∈ elemTailPart ℕ S.k (minSolSet (natSolSet P)) ↔
      ∃ w : ℕ, φ = HahnSeries.single (S.k + w) 1 ∧
        IsBendPoint S.monomials.attach (natDeltaW S P (w : ℝ)) := by
  rw [← natElemSolSet_tail_eq_minSolSet, mem_elemTailPart_iff_ne_zero]
  constructor
  · rintro ⟨hφ, h0_or_ni⟩
    have h0 : φ ≠ 0 := fun h ↦
      zero_notMem_tropSolSet (Nat.castAddMonoidHom ℝ) P
        (mem_natSolSet_iff.mp (h ▸ (mem_natElemSolSet_iff.mp hφ).1))
    have hni : ¬ IsInitNat ℕ S.k φ.order := h0_or_ni.resolve_left h0
    have hle : S.k ≤ φ.order := by
      by_contra hlt; exact hni (isInitNat_nat.mpr (lt_of_not_ge hlt))
    have hsing : φ = HahnSeries.single φ.order 1 :=
      (mem_natElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
    refine ⟨φ.order - S.k, by rw [Nat.add_sub_cancel' hle]; exact hsing, ?_⟩
    have hdisc := (mem_natElemSolSet_iff_discBendSet
      (mem_natElemSolSet_iff.mp hφ).2 h0).mp hφ
    have hsing_supp : φ.support = {φ.order} := by
      calc φ.support = (HahnSeries.single φ.order (1 : BoolSemifield)).support :=
          congrArg HahnSeries.support hsing
        _ = {φ.order} := support_single_of_ne one_ne_zero
    have hinit_empty : initFinset S.k φ = ∅ := by
      ext n; rw [mem_initFinset_iff, hsing_supp, Set.mem_singleton_iff]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hnk, hn⟩
      simp only [smul_eq_mul, mul_one] at hn
      exact hni (isInitNat_nat.mpr (hn ▸ hnk))
    have htail_eq : tailSeries S.k φ = HahnSeries.single φ.order 1 := by
      apply boolHahn_ext_of_support
      rw [support_tailSeries, hsing_supp, support_single_of_ne one_ne_zero]
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isInitNat_nat]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Nat.not_lt.mpr hle⟩⟩
    rw [mem_discBendSet_iff, hinit_empty, htail_eq, HahnSeries.orderTop_single one_ne_zero,
      WithTop.map_coe] at hdisc
    have hcoe : ((Nat.castAddMonoidHom ℝ) φ.order : WithTop ℝ) =
        (((S.k : ℝ) + ((φ.order - S.k : ℕ) : ℝ) : ℝ) : WithTop ℝ) := by
      congr 1; change (φ.order : ℝ) = (S.k : ℝ) + ((φ.order - S.k : ℕ) : ℝ)
      rw [Nat.cast_sub hle]; ring
    rw [hcoe] at hdisc
    have heq_fn : discEval S ∅ P (((S.k : ℝ) + ((φ.order - S.k : ℕ) : ℝ) : ℝ) : WithTop ℝ) =
        natDeltaW S P ((φ.order - S.k : ℕ) : ℝ) := by
      ext M; exact discEval_empty_eq_natDeltaW S P _ M
    rwa [heq_fn] at hdisc
  · rintro ⟨w, rfl, hbend⟩
    have h0 : (HahnSeries.single (S.k + w) (1 : BoolSemifield)) ≠ 0 := fun h ↦
      one_ne_zero (HahnSeries.single_eq_zero_iff.mp h)
    have hord : (HahnSeries.single (S.k + w) (1 : BoolSemifield)).order = S.k + w :=
      order_single one_ne_zero
    have hni : ¬ IsInitNat ℕ S.k (HahnSeries.single (S.k + w) (1 : BoolSemifield)).order := by
      rw [hord, isInitNat_nat]; omega
    have hpi : piK S.k (HahnSeries.single (S.k + w) (1 : BoolSemifield)) =
        HahnSeries.single (S.k + w) 1 := by
      simpa [hord] using piK_of_not_isInitNat h0 hni
    refine ⟨?_, Or.inr hni⟩
    rw [mem_natElemSolSet_iff_discBendSet hpi h0, mem_discBendSet_iff]
    have hinit_empty : initFinset S.k (HahnSeries.single (S.k + w) (1 : BoolSemifield)) = ∅ := by
      ext n; rw [mem_initFinset_iff, support_single_of_ne one_ne_zero, Set.mem_singleton_iff]
      simp only [smul_eq_mul, mul_one, Finset.notMem_empty, iff_false]; omega
    have htail_eq : tailSeries S.k (HahnSeries.single (S.k + w) (1 : BoolSemifield)) =
        HahnSeries.single (S.k + w) 1 := by
      apply boolHahn_ext_of_support
      rw [support_tailSeries, support_single_of_ne one_ne_zero]
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isInitNat_nat]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
    rw [hinit_empty, htail_eq, HahnSeries.orderTop_single one_ne_zero, WithTop.map_coe]
    have hcoe : ((Nat.castAddMonoidHom ℝ) (S.k + w) : WithTop ℝ) =
        (((S.k : ℝ) + (w : ℝ) : ℝ) : WithTop ℝ) := by
      congr 1; simp
    rw [hcoe]
    have heq_fn : discEval S ∅ P (((S.k : ℝ) + (w : ℝ) : ℝ) : WithTop ℝ) =
        natDeltaW S P (w : ℝ) := by
      ext M; exact discEval_empty_eq_natDeltaW S P _ M
    rwa [heq_fn]

/-- Homogeneous evaluation `a_M + |M|_k` on a monomial subset `T ⊆ S` (`eq:disc_homogeneous`). -/
noncomputable def discSliceHom (S : SupportSet) (T : Finset (ℕ →₀ ℕ)) (hT : T ⊆ S.monomials)
    (P : S.monomials → ℤ) (M : T) : WithTop ℝ :=
  ((P ⟨M.1, hT M.2⟩ + kWeight S.k M.1 : ℝ) : WithTop ℝ)

@[simp]
theorem discSliceHom_apply (S : SupportSet) (T : Finset (ℕ →₀ ℕ)) (hT : T ⊆ S.monomials)
    (P : S.monomials → ℤ) (M : T) :
    discSliceHom S T hT P M = ((P ⟨M.1, hT M.2⟩ + kWeight S.k M.1 : ℝ) : WithTop ℝ) := by
  rfl

/-- Locus `V(Δ_{S_min})` (`V(Δ_S)` when `S` is homogeneous). -/
noncomputable def minDegSingLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  { P | IsBendPoint S.minDegSlice.attach (discSliceHom S S.minDegSlice S.minDegSlice_subset P) }

@[simp]
theorem mem_minDegSingLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ minDegSingLocus S ↔
      IsBendPoint S.minDegSlice.attach (discSliceHom S S.minDegSlice S.minDegSlice_subset P) :=
  Iff.rfl

/-- Locus `V(Δ_{S_max})`. -/
noncomputable def maxDegSingLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  { P | IsBendPoint S.maxDegSlice.attach (discSliceHom S S.maxDegSlice S.maxDegSlice_subset P) }

@[simp]
theorem mem_maxDegSingLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ maxDegSingLocus S ↔
      IsBendPoint S.maxDegSlice.attach (discSliceHom S S.maxDegSlice S.maxDegSlice_subset P) :=
  Iff.rfl

/-- Specialization `V(Δ_S)` for homogeneous `S`. -/
noncomputable def homSingLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  { P | IsBendPoint S.monomials.attach (discSliceHom S S.monomials Finset.Subset.rfl P) }

@[simp]
theorem mem_homSingLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ homSingLocus S ↔
      IsBendPoint S.monomials.attach (discSliceHom S S.monomials Finset.Subset.rfl P) :=
  Iff.rfl

theorem minDegSingLocus_eq_homSingLocus {S : SupportSet} (hS : S.IsHomogeneous) :
    minDegSingLocus S = homSingLocus S := by
  have hslice : S.minDegSlice = S.monomials := by
    ext M; rw [SupportSet.mem_minDegSlice_iff]
    refine ⟨fun h ↦ h.1, fun hM ↦ ⟨hM, ?_⟩⟩
    have hcard : S.degSet.card = 1 := (S.isHomogeneous_iff).mp hS
    rw [Finset.card_eq_one] at hcard
    rcases hcard with ⟨d, hd⟩
    have h1 : diffDeg M = d :=
      Finset.mem_singleton.mp (hd ▸ S.mem_degSet_iff.mpr ⟨M, hM, rfl⟩)
    have h2 : S.minDeg = d :=
      Finset.mem_singleton.mp (hd ▸ (S.minDeg_def ▸ Finset.min'_mem S.degSet S.degSet_nonempty))
    exact h1.trans h2.symm
  ext P
  simp only [minDegSingLocus, homSingLocus, Set.mem_ofPred_eq]
  have hcast : ∀ (T₁ T₂ : Finset (ℕ →₀ ℕ)) (h1 : T₁ ⊆ S.monomials) (h2 : T₂ ⊆ S.monomials),
      T₁ = T₂ →
      (IsBendPoint T₁.attach (discSliceHom S T₁ h1 P) ↔
        IsBendPoint T₂.attach (discSliceHom S T₂ h2 P)) := by
    rintro T₁ T₂ h1 h2 rfl; rfl
  exact hcast S.minDegSlice S.monomials S.minDegSlice_subset Finset.Subset.rfl hslice

theorem natDeltaW_homogeneous_eq {S : SupportSet} (hS : S.IsHomogeneous)
    (P : S.monomials → ℤ) (w : ℝ) (M : S.monomials) :
    natDeltaW S P w M =
      discSliceHom S S.monomials Finset.Subset.rfl P M +
        (((S.minDeg : ℝ) * w : ℝ) : WithTop ℝ) := by
  have hdeg : diffDeg M.1 = S.minDeg := by
    have hcard : S.degSet.card = 1 := (S.isHomogeneous_iff).mp hS
    rw [Finset.card_eq_one] at hcard
    rcases hcard with ⟨d, hd⟩
    have h1 : diffDeg M.1 = d :=
      Finset.mem_singleton.mp (hd ▸ S.mem_degSet_iff.mpr ⟨M.1, M.2, rfl⟩)
    have h2 : S.minDeg = d :=
      Finset.mem_singleton.mp (hd ▸ (S.minDeg_def ▸ Finset.min'_mem S.degSet S.degSet_nonempty))
    exact h1.trans h2.symm
  rw [natDeltaW_apply, discSliceHom, hdeg, ← WithTop.coe_add, ← WithTop.coe_add]
  congr 1; ring

/-- Degree-`d` slope decomposition of `Δ_{S,∅}|_P(w)` in the homogeneous case (`rem:coro`). -/
theorem natDeltaW_homogeneous_inf {S : SupportSet} (hS : S.IsHomogeneous)
    (P : S.monomials → ℤ) (w : ℝ) :
    S.monomials.attach.inf (natDeltaW S P w) =
      S.monomials.attach.inf (discSliceHom S S.monomials Finset.Subset.rfl P) +
        (((S.minDeg : ℝ) * w : ℝ) : WithTop ℝ) := by
  have hcongr : ∀ M ∈ S.monomials.attach,
      natDeltaW S P w M =
        discSliceHom S S.monomials Finset.Subset.rfl P M +
          (((S.minDeg : ℝ) * w : ℝ) : WithTop ℝ) :=
    fun M _ ↦ natDeltaW_homogeneous_eq hS P w M
  rw [Finset.inf_congr rfl hcongr]
  exact finset_inf_add_right _ _ _

/-- Homogeneous case (`prop:hcase`): `μ(P, [k - 1]^c)` is `∅` if `P ∉ V(Δ_S)` and all
`t^{k + i}` (`i : ℕ`) otherwise. -/
theorem natMinSolSetTail_homogeneous {S : SupportSet} (hS : S.IsHomogeneous)
    (P : S.monomials → ℤ) :
    (P ∉ homSingLocus S → elemTailPart ℕ S.k (minSolSet (natSolSet P)) = ∅) ∧
    (P ∈ homSingLocus S →
      elemTailPart ℕ S.k (minSolSet (natSolSet P)) =
        { φ | ∃ i : ℕ, φ = HahnSeries.single (S.k + i) 1 }) := by
  have hbend_iff : ∀ w : ℝ,
      IsBendPoint S.monomials.attach (natDeltaW S P w) ↔ P ∈ homSingLocus S := by
    intro w
    have hinf_add := natDeltaW_homogeneous_inf hS P w
    simp only [homSingLocus, Set.mem_ofPred_eq, isBendPoint_iff, hinf_add]
    have hne_iff :
        S.monomials.attach.inf (discSliceHom S S.monomials Finset.Subset.rfl P) +
          (((S.minDeg : ℝ) * w : ℝ) : WithTop ℝ) ≠ ⊤ ↔
          S.monomials.attach.inf (discSliceHom S S.monomials Finset.Subset.rfl P) ≠ ⊤ := by
      rw [ne_eq, WithTop.add_eq_top, not_or]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, WithTop.coe_ne_top⟩⟩
    rw [hne_iff]
    constructor <;> rintro ⟨hne, x, hx, y, hy, hxy, hfx, hfy⟩
    · refine ⟨hne, x, hx, y, hy, hxy, ?_, ?_⟩
      · rw [natDeltaW_homogeneous_eq hS P w x] at hfx
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfx
      · rw [natDeltaW_homogeneous_eq hS P w y] at hfy
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfy
    · refine ⟨hne, x, hx, y, hy, hxy, ?_, ?_⟩
      · rw [natDeltaW_homogeneous_eq hS P w x, hfx]
      · rw [natDeltaW_homogeneous_eq hS P w y, hfy]
  constructor
  · intro hnot
    ext φ; simp only [Set.mem_empty_iff_false, iff_false, mem_natMinSolSetTail_iff]
    rintro ⟨w, _, hbend⟩
    exact hnot ((hbend_iff (w : ℝ)).mp hbend)
  · intro hmem
    ext φ; rw [mem_natMinSolSetTail_iff]
    constructor
    · rintro ⟨w, hEq, _⟩; exact ⟨w, hEq⟩
    · rintro ⟨w, hEq⟩; exact ⟨w, hEq, (hbend_iff (w : ℝ)).mpr hmem⟩

theorem linear_kWeight_eq (k j : ℕ) :
    kWeight k (Finsupp.single j 1) = (k : ℤ) - (j : ℤ) ∧
      diffDeg (Finsupp.single j 1) = 1 := by
  constructor
  · rw [kWeight_def, Finsupp.sum_single_index (by simp)]; simp
  · exact diffDeg_single j 1

/-- Linear differential polynomial specialization recovers `A_k` (`ex:A_k`): for linear `S`,
`Δ_{S,∅}|_P(w)` reduces to `min_{j ≤ k} (P(e_j) + (k - j) + w)`. -/
theorem natDeltaW_linear_eq {S : SupportSet} (hlin : S.IsLinear) (P : S.monomials → ℤ)
    (w : ℝ) :
    S.monomials.attach.inf (natDeltaW S P w) =
      (Finset.range (S.k + 1)).attach.inf fun j ↦
        let hj : Finsupp.single j.1 1 ∈ S.monomials := by
          rw [(S.isLinear_iff).mp hlin]
          exact Finset.mem_image_of_mem _ j.2
        ((P ⟨Finsupp.single j.1 1, hj⟩ : ℝ) : WithTop ℝ) +
          ((((S.k : ℤ) - (j.1 : ℤ) : ℝ) + w : ℝ) : WithTop ℝ) := by
  have hmem_lin : ∀ M : S.monomials, ∃ j ∈ Finset.range (S.k + 1), M.1 = Finsupp.single j 1 := by
    intro M
    obtain ⟨m, hm⟩ := M
    rw [(S.isLinear_iff).mp hlin, Finset.mem_image] at hm
    rcases hm with ⟨j, hj, hEq⟩
    exact ⟨j, hj, hEq.symm⟩
  apply le_antisymm
  · refine Finset.le_inf fun j _ ↦ ?_
    have hj : Finsupp.single j.1 1 ∈ S.monomials := by
      rw [(S.isLinear_iff).mp hlin]; exact Finset.mem_image_of_mem _ j.2
    have hle := Finset.inf_le (f := natDeltaW S P w)
      (Finset.mem_attach _ ⟨Finsupp.single j.1 1, hj⟩)
    rw [natDeltaW_apply, (linear_kWeight_eq S.k j.1).1, (linear_kWeight_eq S.k j.1).2] at hle
    simpa [Nat.cast_one, one_mul] using hle
  · refine Finset.le_inf fun M _ ↦ ?_
    obtain ⟨j, hj, hEq⟩ := hmem_lin M
    have hle := Finset.inf_le
      (f := fun j : Finset.range (S.k + 1) ↦
        let hj' : Finsupp.single j.1 1 ∈ S.monomials := by
          rw [(S.isLinear_iff).mp hlin]; exact Finset.mem_image_of_mem _ j.2
        ((P ⟨Finsupp.single j.1 1, hj'⟩ : ℝ) : WithTop ℝ) +
          ((((S.k : ℤ) - (j.1 : ℤ) : ℝ) + w : ℝ) : WithTop ℝ))
      (Finset.mem_attach _ ⟨j, hj⟩)
    have hM_eq : (⟨Finsupp.single j 1, by
        rw [(S.isLinear_iff).mp hlin]; exact Finset.mem_image_of_mem _ hj⟩ : S.monomials) = M :=
      Subtype.ext hEq.symm
    have hval :
        ((P ⟨Finsupp.single j 1, by
            rw [(S.isLinear_iff).mp hlin]; exact Finset.mem_image_of_mem _ hj⟩ : ℝ) : WithTop ℝ) +
            ((((S.k : ℤ) - (j : ℤ) : ℝ) + w : ℝ) : WithTop ℝ) =
          natDeltaW S P w M := by
      rw [natDeltaW_apply, hM_eq, hEq, (linear_kWeight_eq S.k j).1, (linear_kWeight_eq S.k j).2]
      simp [Int.cast_sub]
    exact hle.trans_eq hval

/-- Finiteness of `μ(P, [k - 1]^c)` (`prop:nothcase`, generalizing to arbitrary `S`):
`#μ(P, [k - 1]^c) = ∞` iff `P ∈ V(Δ_{S_min})`. -/
theorem natMinSolSetTail_infinite_iff {S : SupportSet} (P : S.monomials → ℤ) :
    (elemTailPart ℕ S.k (minSolSet (natSolSet P))).Infinite ↔ P ∈ minDegSingLocus S := by
  set W : Set ℕ := { w : ℕ | IsBendPoint S.monomials.attach (natDeltaW S P (w : ℝ)) }
  have hW_iff : (elemTailPart ℕ S.k (minSolSet (natSolSet P))).Infinite ↔ W.Infinite := by
    have himg : elemTailPart ℕ S.k (minSolSet (natSolSet P)) =
        (fun w : ℕ ↦ HahnSeries.single (S.k + w) (1 : BoolSemifield)) '' W := by
      ext φ; rw [mem_natMinSolSetTail_iff, Set.mem_image]
      constructor
      · rintro ⟨w, rfl, hw⟩; exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, rfl, hw⟩
    rw [himg]
    refine Set.infinite_image_iff fun a _ b _ hab ↦ ?_
    have hsup := congrArg HahnSeries.support hab
    rw [support_single_of_ne one_ne_zero, support_single_of_ne one_ne_zero,
      Set.singleton_eq_singleton_iff] at hsup
    omega
  rw [hW_iff]
  let c : S.monomials → ℤ := fun M ↦ P M + kWeight S.k M.1
  let B : ℕ := 2 * (S.monomials.attach.sup fun M ↦ Int.natAbs (c M)) + 1
  have hc_bd : ∀ M₁ M₂ : S.monomials, c M₁ - c M₂ < (B : ℤ) := by
    intro M₁ M₂
    have h1 : Int.natAbs (c M₁) ≤ S.monomials.attach.sup fun M ↦ Int.natAbs (c M) :=
      Finset.le_sup (f := fun M : S.monomials ↦ Int.natAbs (c M)) (Finset.mem_attach _ M₁)
    have h2 : Int.natAbs (c M₂) ≤ S.monomials.attach.sup fun M ↦ Int.natAbs (c M) :=
      Finset.le_sup (f := fun M : S.monomials ↦ Int.natAbs (c M)) (Finset.mem_attach _ M₂)
    omega
  have hval : ∀ (M : S.monomials) (w : ℕ),
      natDeltaW S P (w : ℝ) M = (((c M + (diffDeg M.1 : ℤ) * (w : ℤ) : ℤ) : ℝ) : WithTop ℝ) := by
    intro M w; rw [natDeltaW_apply, ← WithTop.coe_add]; congr 1; simp only [c]; push_cast; ring
  have hdeg_lt : ∀ {M₀ M : S.monomials}, M₀.1 ∈ S.minDegSlice → M.1 ∉ S.minDegSlice →
      ∀ w : ℕ, B ≤ w → natDeltaW S P (w : ℝ) M₀ < natDeltaW S P (w : ℝ) M := by
    intro M₀ M hM₀ hM w hw
    rw [hval, hval, WithTop.coe_lt_coe, Int.cast_lt]
    have hd₀ : diffDeg M₀.1 = S.minDeg := (S.mem_minDegSlice_iff.mp hM₀).2
    have hle : S.minDeg ≤ diffDeg M.1 := S.minDeg_le_diffDeg M.2
    have hne : diffDeg M.1 ≠ S.minDeg := fun h ↦ hM (S.mem_minDegSlice_iff.mpr ⟨M.2, h⟩)
    have hlt : S.minDeg + 1 ≤ diffDeg M.1 := by omega
    have hmul : (B : ℤ) ≤ ((diffDeg M.1 : ℤ) - (diffDeg M₀.1 : ℤ)) * (w : ℤ) := by
      have h1 : (1 : ℤ) ≤ (diffDeg M.1 : ℤ) - (diffDeg M₀.1 : ℤ) := by omega
      calc (B : ℤ) ≤ (w : ℤ) := Int.ofNat_le.mpr hw
        _ = 1 * (w : ℤ) := (one_mul _).symm
        _ ≤ ((diffDeg M.1 : ℤ) - (diffDeg M₀.1 : ℤ)) * (w : ℤ) := by gcongr
    have hcm := hc_bd M₀ M
    nlinarith
  have hmin_eq : ∀ {w : ℕ}, B ≤ w →
      (IsBendPoint S.monomials.attach (natDeltaW S P (w : ℝ)) ↔ P ∈ minDegSingLocus S) := by
    intro w hw
    have hm_min : S.minDeg ∈ S.degSet := S.minDeg_def ▸ Finset.min'_mem S.degSet S.degSet_nonempty
    obtain ⟨M₀, hM₀, hd₀⟩ := S.mem_degSet_iff.mp hm_min
    have hM₀_slice : M₀ ∈ S.minDegSlice := S.mem_minDegSlice_iff.mpr ⟨hM₀, hd₀⟩
    have hnot_att : ∀ M : S.monomials, M.1 ∉ S.minDegSlice →
        natDeltaW S P (w : ℝ) M ≠ S.monomials.attach.inf (natDeltaW S P (w : ℝ)) := by
      intro M hM heq
      have hle : S.monomials.attach.inf (natDeltaW S P (w : ℝ)) ≤
          natDeltaW S P (w : ℝ) ⟨M₀, hM₀⟩ :=
        Finset.inf_le (Finset.mem_attach _ ⟨M₀, hM₀⟩)
      exact (hdeg_lt hM₀_slice hM w hw).not_ge (heq ▸ hle)
    have hslice_eq : ∀ M : S.minDegSlice,
        natDeltaW S P (w : ℝ) ⟨M.1, S.minDegSlice_subset M.2⟩ =
          discSliceHom S S.minDegSlice S.minDegSlice_subset P M +
            (((S.minDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) := by
      intro M
      rw [natDeltaW_apply, discSliceHom, (S.mem_minDegSlice_iff.mp M.2).2,
        ← WithTop.coe_add, ← WithTop.coe_add]
      congr 1; push_cast; ring
    have hinf_eq : S.monomials.attach.inf (natDeltaW S P (w : ℝ)) =
        S.minDegSlice.attach.inf
          (fun M ↦ discSliceHom S S.minDegSlice S.minDegSlice_subset P M) +
          (((S.minDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) := by
      have hle1 : S.monomials.attach.inf (natDeltaW S P (w : ℝ)) ≤
          S.minDegSlice.attach.inf
            (fun M ↦ discSliceHom S S.minDegSlice S.minDegSlice_subset P M) +
            (((S.minDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) := by
        rw [← finset_inf_add_right S.minDegSlice.attach
          (fun M ↦ discSliceHom S S.minDegSlice S.minDegSlice_subset P M)
          (((S.minDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ),
          Finset.inf_congr rfl fun M _ ↦ (hslice_eq M).symm]
        exact Finset.le_inf fun M _ ↦ Finset.inf_le (Finset.mem_attach _ _)
      have hle2 : S.minDegSlice.attach.inf
            (fun M ↦ discSliceHom S S.minDegSlice S.minDegSlice_subset P M) +
            (((S.minDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) ≤
          S.monomials.attach.inf (natDeltaW S P (w : ℝ)) := by
        refine Finset.le_inf fun M _ ↦ ?_
        by_cases hMs : M.1 ∈ S.minDegSlice
        · have hMeq : M = ⟨M.1, S.minDegSlice_subset hMs⟩ := rfl
          rw [hMeq, hslice_eq ⟨M.1, hMs⟩]
          exact add_le_add
            (Finset.inf_le (f := discSliceHom S S.minDegSlice S.minDegSlice_subset P)
              (Finset.mem_attach _ ⟨M.1, hMs⟩)) le_rfl
        · have hadd : S.minDegSlice.attach.inf
              (discSliceHom S S.minDegSlice S.minDegSlice_subset P) +
              (((S.minDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) ≤
              natDeltaW S P (w : ℝ) ⟨M₀, hM₀⟩ := by
            rw [hslice_eq ⟨M₀, hM₀_slice⟩]
            exact add_le_add
              (Finset.inf_le (f := discSliceHom S S.minDegSlice S.minDegSlice_subset P)
                (Finset.mem_attach _ ⟨M₀, hM₀_slice⟩)) le_rfl
          exact hadd.trans (hdeg_lt hM₀_slice hMs w hw).le
      exact le_antisymm hle1 hle2
    simp only [minDegSingLocus, Set.mem_ofPred_eq, isBendPoint_iff, hinf_eq]
    have hne_iff :
        S.minDegSlice.attach.inf (discSliceHom S S.minDegSlice S.minDegSlice_subset P) +
          (((S.minDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) ≠ ⊤ ↔
          S.minDegSlice.attach.inf (discSliceHom S S.minDegSlice S.minDegSlice_subset P) ≠ ⊤ := by
      rw [ne_eq, WithTop.add_eq_top, not_or]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, WithTop.coe_ne_top⟩⟩
    rw [hne_iff]
    constructor <;> rintro ⟨hne, x, _, y, _, hxy, hfx, hfy⟩
    · have hx_s : x.1 ∈ S.minDegSlice := by
        by_contra hnx; exact hnot_att x hnx (hfx.trans hinf_eq.symm)
      have hy_s : y.1 ∈ S.minDegSlice := by
        by_contra hny; exact hnot_att y hny (hfy.trans hinf_eq.symm)
      refine ⟨hne, ⟨x.1, hx_s⟩, Finset.mem_attach _ _, ⟨y.1, hy_s⟩, Finset.mem_attach _ _,
        fun hEq ↦ hxy (Subtype.ext (congrArg (fun z : S.minDegSlice ↦ z.1) hEq)), ?_, ?_⟩
      · have hxEq : x = ⟨x.1, S.minDegSlice_subset hx_s⟩ := rfl
        rw [hxEq, hslice_eq ⟨x.1, hx_s⟩] at hfx
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfx
      · have hyEq : y = ⟨y.1, S.minDegSlice_subset hy_s⟩ := rfl
        rw [hyEq, hslice_eq ⟨y.1, hy_s⟩] at hfy
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfy
    · refine ⟨hne, ⟨x.1, S.minDegSlice_subset x.2⟩, Finset.mem_attach _ _,
        ⟨y.1, S.minDegSlice_subset y.2⟩, Finset.mem_attach _ _,
        fun hEq ↦ hxy (Subtype.ext (congrArg (fun z : S.monomials ↦ z.1) hEq)), ?_, ?_⟩
      · rw [hslice_eq x, hfx]
      · rw [hslice_eq y, hfy]
  constructor
  · intro hW
    obtain ⟨w, hwW, hBw⟩ := (hW.sdiff (Set.finite_lt_nat B)).nonempty
    exact (hmin_eq (not_lt.mp hBw)).mp hwW
  · intro hmin
    exact (Set.Ici_infinite B).mono fun w hw ↦ (hmin_eq hw).mpr hmin

end OutsideInitSegment

end Papers.arxiv_2606_21829
