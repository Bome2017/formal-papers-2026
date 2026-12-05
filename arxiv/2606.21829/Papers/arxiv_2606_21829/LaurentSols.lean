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

public import Papers.arxiv_2606_21829.Regularity

/-!
# Tropical Laurent Solutions and Laurent Regularity

This module formalizes §5.2 of the paper (`GLV.tex:905-1054`): the embedding of `BoolSemifield⟦ℕ⟧`
into `BoolSemifield⟦ℤ⟧` commuting with `tropDeriv` and `piK`, elementary Laurent `k`-solutions
`laurentElemSolSet` (`LSol_k(P)`), the negative-order bijection `prop_neg_ord_sols`, the
maximal-degree pole finiteness criterion `prop:nothcase_laurent`, the repaired Laurent singularity
locus `laurentSingLocus` (`LSing(S)` = `X_L(S)`), `thm:crit_fin_mero`, `rem:coro_2`, and `cor:2`.

## Main declarations

- `laurentElemSolSet`, `mem_laurentElemSolSet_iff`
- `tropDeriv_natToIntBool`, `piK_natToIntBool`, `natToIntBool_mem_laurentElemSolSet_iff`
- `laurentElemSolSet_init_eq_image`, `mem_laurentElemSolSet_sdiff_nat_iff`,
  `laurentTailSdiffEquiv`, `laurentElemSolSet_tail_eq_minSolSet`, `laurentTailEquiv`
- `laurentElemSolSet_sdiff_nat_infinite_iff`
- `laurentSingLocus`, `SupportSet.IsLaurentRegular`,
  `finite_laurentElemSolSet_iff_isLaurentRegular`
- `laurentMinSolSetTail_homogeneous`, `minDegSingLocus_eq_empty_of_card_le_one`,
  `maxDegSingLocus_eq_empty_of_card_le_one`, `isLaurentRegular_iff_structure`
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

/-! ### 1. Embedding `BoolSemifield⟦ℕ⟧ ↪ BoolSemifield⟦ℤ⟧` and `LSol_k(P)` -/

section LaurentEmbedding

/-- Elementary formal Laurent `k`-solutions `LSol_k(P) ⊆ BoolSemifield⟦ℤ⟧`. -/
noncomputable def laurentElemSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    Set (HahnSeries ℤ BoolSemifield) :=
  elemSolSet (Int.castRingHom ℝ).toAddMonoidHom P

@[simp]
theorem mem_laurentElemSolSet_iff {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℤ BoolSemifield} :
    φ ∈ laurentElemSolSet P ↔ φ ∈ laurentSolSet P ∧ piK S.k φ = φ := by
  rw [laurentElemSolSet, mem_elemSolSet_iff, mem_laurentSolSet_iff]

/-- Tropical differentiation commutes with `natToIntBool : BoolSemifield⟦ℕ⟧ →+*
BoolSemifield⟦ℤ⟧`. -/
theorem tropDeriv_natToIntBool (φ : HahnSeries ℕ BoolSemifield) :
    tropDeriv (natToIntBool φ) = natToIntBool (tropDeriv φ) := by
  apply boolHahn_ext_of_support
  ext g
  rw [mem_support_tropDeriv, support_natToIntBool, support_natToIntBool]
  constructor
  · rintro ⟨hg1, n, hn, hnEq⟩
    have hn_pos : 0 < n := by omega
    refine ⟨n - 1, ?_, by omega⟩
    rw [mem_support_tropDeriv]
    exact ⟨Nat.add_one_ne_zero _, (by omega : n - 1 + 1 = n) ▸ hn⟩
  · rintro ⟨m, hm, rfl⟩
    rw [mem_support_tropDeriv] at hm
    exact ⟨by omega, m + 1, hm.2, by push_cast; rfl⟩

theorem iterate_tropDeriv_natToIntBool (φ : HahnSeries ℕ BoolSemifield) (j : ℕ) :
    tropDeriv^[j] (natToIntBool φ) = natToIntBool (tropDeriv^[j] φ) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      tropDeriv_natToIntBool]

theorem diffMonomialEval_natToIntBool (M : ℕ →₀ ℕ) (φ : HahnSeries ℕ BoolSemifield) :
    diffMonomialEval M (natToIntBool φ) = natToIntBool (diffMonomialEval M φ) := by
  rw [diffMonomialEval_def, diffMonomialEval_def, Finsupp.prod, Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, iterate_tropDeriv_natToIntBool]

theorem natToIntBool_injective : Function.Injective natToIntBool := by
  intro φ ψ hEq
  apply boolHahn_ext_of_support
  have hsup := congrArg HahnSeries.support hEq
  rw [support_natToIntBool, support_natToIntBool] at hsup
  ext n
  have hn : (n : ℤ) ∈ (Nat.cast '' φ.support : Set ℤ) ↔
      (n : ℤ) ∈ (Nat.cast '' ψ.support : Set ℤ) := by rw [hsup]
  simpa using hn

private lemma natToIntBool_piK_aux (k : ℕ) (φ : HahnSeries ℕ BoolSemifield) :
    piK k (natToIntBool φ) = natToIntBool (piK k φ) := by
  by_cases h0 : φ = 0
  · subst h0; simp [piK_zero]
  have h0' : natToIntBool φ ≠ 0 := fun h ↦ h0 (natToIntBool_injective (h.trans (map_zero _).symm))
  have hord : (natToIntBool φ).order = (φ.order : ℤ) := by
    have ht : (natToIntBool φ).orderTop = ((φ.order : ℤ) : WithTop ℤ) := by
      rw [orderTop_natToIntBool, ← order_eq_orderTop_of_ne_zero h0, WithTop.map_coe]
    exact WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero h0').trans ht)
  have hinit_iff : IsInitNat ℤ k (natToIntBool φ).order ↔ IsInitNat ℕ k φ.order := by
    rw [hord, isInitNat_int, isInitNat_nat]
    exact ⟨fun h ↦ Int.ofNat_lt.mp h.2, fun h ↦ ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h⟩⟩
  by_cases hinit : IsInitNat ℕ k φ.order
  · have hinit' : IsInitNat ℤ k (natToIntBool φ).order := hinit_iff.mpr hinit
    have htail_iff :
        ({ g ∈ (natToIntBool φ).support | ¬ IsInitNat ℤ k g } : Set ℤ).Nonempty ↔
          ({ n ∈ φ.support | ¬ IsInitNat ℕ k n } : Set ℕ).Nonempty := by
      constructor
      · rintro ⟨g, hg, hni⟩
        rw [support_natToIntBool] at hg
        rcases hg with ⟨n, hn, rfl⟩
        exact ⟨n, hn, fun h ↦ hni (isInitNat_int.mpr
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (isInitNat_nat.mp h)⟩)⟩
      · rintro ⟨n, hn, hni⟩
        refine ⟨(n : ℤ), ?_,
          fun h ↦ hni (isInitNat_nat.mpr (Int.ofNat_lt.mp (isInitNat_int.mp h).2))⟩
        rw [support_natToIntBool]; exact ⟨n, hn, rfl⟩
    by_cases htail : ({ n ∈ φ.support | ¬ IsInitNat ℕ k n } : Set ℕ).Nonempty
    · have htail' := htail_iff.mpr htail
      set q := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail
      set q' := ((natToIntBool φ).isWF_support.mono (Set.sep_subset (natToIntBool φ).support _)).min
        htail'
      have hq_mem : q ∈ { n ∈ φ.support | ¬ IsInitNat ℕ k n } :=
        (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail
      have hq'_mem : q' ∈ { g ∈ (natToIntBool φ).support | ¬ IsInitNat ℤ k g } :=
        ((natToIntBool φ).isWF_support.mono (Set.sep_subset (natToIntBool φ).support _)).min_mem
          htail'
      have hqq' : q' = (q : ℤ) := by
        have hq'_nat : (q : ℤ) ∈ { g ∈ (natToIntBool φ).support | ¬ IsInitNat ℤ k g } := by
          refine ⟨by rw [support_natToIntBool]; exact ⟨q, hq_mem.1, rfl⟩, fun h ↦ hq_mem.2 ?_⟩
          rw [isInitNat_nat]; exact Int.ofNat_lt.mp (isInitNat_int.mp h).2
        have hle1 : q' ≤ (q : ℤ) :=
          ((natToIntBool φ).isWF_support.mono (Set.sep_subset (natToIntBool φ).support _)).min_le
            htail' hq'_nat
        have hq'_coe := hq'_mem.1
        rw [support_natToIntBool] at hq'_coe
        rcases hq'_coe with ⟨m, hm, hmEq⟩
        have hm_tail : m ∈ { n ∈ φ.support | ¬ IsInitNat ℕ k n } := by
          refine ⟨hm, fun h ↦ hq'_mem.2 ?_⟩
          rw [← hmEq, isInitNat_int]
          exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (isInitNat_nat.mp h)⟩
        have hle2 : q ≤ m :=
          (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_le htail hm_tail
        omega
      have h1 := support_piK_of_tail_nonempty h0' hinit' htail'
      have h2 := support_piK_of_tail_nonempty h0 hinit htail
      change (piK k (natToIntBool φ)).support = insert q' _ at h1
      change (piK k φ).support = insert q _ at h2
      rw [hqq'] at h1
      apply boolHahn_ext_of_support
      rw [h1]
      conv_rhs => rw [support_natToIntBool, h2]
      ext g
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_image, nsmul_eq_mul, mul_one]
      constructor
      · rintro (rfl | ⟨n, hnk, hmem, hlt, rfl⟩)
        · exact ⟨q, Or.inl rfl, rfl⟩
        · rw [support_natToIntBool] at hmem
          rcases hmem with ⟨m, hm, hmEq⟩
          have hmn : m = n := Int.ofNat.inj hmEq
          subst hmn
          exact ⟨m, Or.inr ⟨m, hnk, hm, Nat.cast_lt.mp (lt_of_lt_of_eq hlt hqq'), rfl⟩, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rcases hm with rfl | ⟨n, hnk, hmem, hlt, hmEq⟩
        · exact Or.inl rfl
        · subst hmEq
          refine Or.inr ⟨m, hnk, ?_, lt_of_lt_of_eq (Nat.cast_lt.mpr hlt) hqq'.symm, rfl⟩
          rw [support_natToIntBool]; exact ⟨m, hmem, rfl⟩
    · have htail' : ¬ ({ g ∈ (natToIntBool φ).support | ¬ IsInitNat ℤ k g } : Set ℤ).Nonempty :=
        fun h ↦ htail (htail_iff.mp h)
      rw [piK_of_tail_empty h0' hinit' htail', piK_of_tail_empty h0 hinit htail]
  · have hinit' : ¬ IsInitNat ℤ k (natToIntBool φ).order := mt hinit_iff.mp hinit
    rw [piK_of_not_isInitNat h0' hinit', piK_of_not_isInitNat h0 hinit, hord]
    apply boolHahn_ext_of_support
    rw [support_natToIntBool, support_single_of_ne one_ne_zero, support_single_of_ne one_ne_zero]
    ext g; simp

theorem piK_natToIntBool (k : ℕ) (φ : HahnSeries ℕ BoolSemifield) :
    piK k (natToIntBool φ) = natToIntBool (piK k φ) :=
  natToIntBool_piK_aux k φ

theorem natToIntBool_mem_laurentSolSet_iff {S : SupportSet} (P : S.monomials → ℤ)
    (φ : HahnSeries ℕ BoolSemifield) :
    natToIntBool φ ∈ laurentSolSet P ↔ φ ∈ natSolSet P := by
  rw [mem_laurentSolSet_iff, mem_natSolSet_iff, mem_tropSolSet_iff, mem_tropSolSet_iff]
  have hterm : ∀ M : S.monomials,
      otdeTermOrd (Int.castRingHom ℝ).toAddMonoidHom P (natToIntBool φ) M =
        otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ M := fun M ↦ by
    simp only [otdeTermOrd_apply, diffMonomialEval_natToIntBool, orderTop_natToIntBool]
    congr 1
    cases h : (diffMonomialEval M.1 φ).orderTop with
    | top => simp
    | coe n => simp
  have hinf : S.monomials.attach.inf
        (otdeTermOrd (Int.castRingHom ℝ).toAddMonoidHom P (natToIntBool φ)) =
      S.monomials.attach.inf (otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ) :=
    Finset.inf_congr rfl fun M _ ↦ hterm M
  simp only [isBendPoint_iff, hinf]
  constructor <;> rintro ⟨hne, x, hx, y, hy, hxy, hfx, hfy⟩
  · exact ⟨hne, x, hx, y, hy, hxy, (hterm x).symm.trans hfx, (hterm y).symm.trans hfy⟩
  · exact ⟨hne, x, hx, y, hy, hxy, (hterm x).trans hfx, (hterm y).trans hfy⟩

theorem natToIntBool_mem_laurentElemSolSet_iff {S : SupportSet} (P : S.monomials → ℤ)
    (φ : HahnSeries ℕ BoolSemifield) :
    natToIntBool φ ∈ laurentElemSolSet P ↔ φ ∈ natElemSolSet P := by
  rw [mem_laurentElemSolSet_iff, mem_natElemSolSet_iff, natToIntBool_mem_laurentSolSet_iff,
    piK_natToIntBool, natToIntBool_injective.eq_iff]

/-- Every Boolean Laurent series of nonnegative order lifts uniquely from `BoolSemifield⟦ℕ⟧`. -/
private lemma exists_natToIntBool_of_order_nonneg {φ : HahnSeries ℤ BoolSemifield}
    (hnonneg : 0 ≤ φ.order) :
    ∃ ψ : HahnSeries ℕ BoolSemifield, natToIntBool ψ = φ := by
  let S₀ : Set ℕ := { n : ℕ | (n : ℤ) ∈ φ.support }
  have hwf : S₀.IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    have hwf_φ := φ.isWF_support
    rw [Set.isWF_iff_no_descending_seq] at hwf_φ
    exact hwf_φ (fun i ↦ (f i : ℤ)) (fun a b hab ↦ Int.ofNat_lt.mpr (hf hab)) hmem
  let ψ : HahnSeries ℕ BoolSemifield := (boolHahnEquivWF ℕ).symm ⟨S₀, hwf⟩
  refine ⟨ψ, boolHahn_ext_of_support ?_⟩
  rw [support_natToIntBool, support_boolHahnEquivWF_symm]
  ext z
  simp only [Set.mem_image, S₀, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact hn
  · intro hz
    have hle : (0 : ℤ) ≤ z := hnonneg.trans
      (HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp hz))
    exact ⟨z.toNat, by simpa [Int.toNat_of_nonneg hle] using hz, Int.toNat_of_nonneg hle⟩

/-- `LSol_k(P, [k - 1])` coincides with the canonical image of `Sol_k(P, [k - 1])`
(`GLV.tex:946`). -/
theorem laurentElemSolSet_init_eq_image {S : SupportSet} (P : S.monomials → ℤ) :
    elemInitPart ℤ S.k (laurentElemSolSet P) =
      natToIntBool '' elemInitPart ℕ S.k (natElemSolSet P) := by
  ext φ
  rw [mem_elemInitPart_iff_ne_zero, Set.mem_image]
  constructor
  · rintro ⟨hφ, h0, hinit⟩
    have hnonneg : 0 ≤ φ.order := (isInitNat_int.mp hinit).1
    obtain ⟨ψ, rfl⟩ := exists_natToIntBool_of_order_nonneg hnonneg
    have hψ0 : ψ ≠ 0 := fun h ↦ h0 (h ▸ map_zero _)
    have hord : (natToIntBool ψ).order = (ψ.order : ℤ) := by
      have ht : (natToIntBool ψ).orderTop = ((ψ.order : ℤ) : WithTop ℤ) := by
        rw [orderTop_natToIntBool, ← order_eq_orderTop_of_ne_zero hψ0, WithTop.map_coe]
      exact WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero h0).trans ht)
    have hψ_init : IsInitNat ℕ S.k ψ.order := by
      rw [hord, isInitNat_int] at hinit
      exact isInitNat_nat.mpr (Int.ofNat_lt.mp hinit.2)
    exact ⟨ψ, mem_elemInitPart_iff_ne_zero.mpr
      ⟨(natToIntBool_mem_laurentElemSolSet_iff P ψ).mp hφ, hψ0, hψ_init⟩, rfl⟩
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨hψ_el, hψ0, hψ_init⟩ := mem_elemInitPart_iff_ne_zero.mp hψ
    have h0 : natToIntBool ψ ≠ 0 := fun h ↦
      hψ0 (natToIntBool_injective (h.trans (map_zero _).symm))
    have hord : (natToIntBool ψ).order = (ψ.order : ℤ) := by
      have ht : (natToIntBool ψ).orderTop = ((ψ.order : ℤ) : WithTop ℤ) := by
        rw [orderTop_natToIntBool, ← order_eq_orderTop_of_ne_zero hψ0, WithTop.map_coe]
      exact WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero h0).trans ht)
    refine ⟨(natToIntBool_mem_laurentElemSolSet_iff P ψ).mpr hψ_el, h0, ?_⟩
    rw [hord, isInitNat_int]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (isInitNat_nat.mp hψ_init)⟩

end LaurentEmbedding

/-! ### 2. Negative-order solutions and `prop_neg_ord_sols` / `prop:nothcase_laurent` -/

section NegativeOrderSolutions

private lemma evalAt_empty_int_eq_natDeltaW (S : SupportSet) (P : S.monomials → ℤ)
    (q : ℤ) (M : S.monomials) :
    discEval S ∅ P ((q : ℝ) : WithTop ℝ) M =
      natDeltaW S P ((q - (S.k : ℤ) : ℤ) : ℝ) M := by
  have hrew : ((q : ℝ) : WithTop ℝ) =
      (((S.k : ℝ) + ((q - (S.k : ℤ) : ℤ) : ℝ) : ℝ) : WithTop ℝ) := by
    congr 1; push_cast; ring
  rw [hrew, discEval_empty_eq_natDeltaW]

private lemma single_int_mem_laurentElemSolSet_iff {S : SupportSet} (P : S.monomials → ℤ)
    {q : ℤ} (hq : ¬ IsInitNat ℤ S.k q) :
    HahnSeries.single q (1 : BoolSemifield) ∈ laurentElemSolSet P ↔
      IsBendPoint S.monomials.attach (natDeltaW S P ((q - (S.k : ℤ) : ℤ) : ℝ)) := by
  have h0 : (HahnSeries.single q (1 : BoolSemifield)) ≠ 0 := fun h ↦
    one_ne_zero (HahnSeries.single_eq_zero_iff.mp h)
  have hord : (HahnSeries.single q (1 : BoolSemifield)).order = q := order_single one_ne_zero
  have hq' : ¬ IsInitNat ℤ S.k (HahnSeries.single q (1 : BoolSemifield)).order := by
    rwa [hord]
  have hpi : piK S.k (HahnSeries.single q (1 : BoolSemifield)) = HahnSeries.single q 1 := by
    have h := piK_of_not_isInitNat h0 hq'
    rwa [hord] at h
  rw [laurentElemSolSet, mem_elemSolSet_iff_discBendSet zero_lt_one shift_int_exists
    (Int.castRingHom ℝ).toAddMonoidHom Int.cast_one hpi h0]
  have hinit0 : initFinset S.k (HahnSeries.single q (1 : BoolSemifield)) = ∅ := by
    ext n; rw [mem_initFinset_iff, support_single_of_ne one_ne_zero, Set.mem_singleton_iff]
    simp only [Finset.notMem_empty, iff_false, nsmul_eq_mul, mul_one]
    rintro ⟨hnk, hn⟩
    exact hq (isInitNat_int.mpr ⟨hn ▸ Int.natCast_nonneg n, hn ▸ Int.ofNat_lt.mpr hnk⟩)
  have htail0 : tailSeries S.k (HahnSeries.single q (1 : BoolSemifield)) =
      HahnSeries.single q 1 := by
    apply boolHahn_ext_of_support
    rw [support_tailSeries, support_single_of_ne one_ne_zero]
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hq⟩⟩
  rw [hinit0, htail0, HahnSeries.orderTop_single one_ne_zero, WithTop.map_coe,
    mem_discBendSet_iff]
  change IsBendPoint S.monomials.attach (discEval S ∅ P ((q : ℝ) : WithTop ℝ)) ↔ _
  have hfn : discEval S ∅ P ((q : ℝ) : WithTop ℝ) =
      natDeltaW S P ((q - (S.k : ℤ) : ℤ) : ℝ) := by
    ext M; exact evalAt_empty_int_eq_natDeltaW S P q M
  rw [hfn]

/-- Characterization of `LSol_k(P) \ Sol_k(P)` (`prop_neg_ord_sols`, `GLV.tex:950-964`):
every element is a negative monomial `t^q` (`q < 0`) with `q - k ∈ V(Δ_S|_P(w)) ∩ ℤ_{< -k}`. -/
theorem mem_laurentElemSolSet_sdiff_nat_iff {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℤ BoolSemifield} :
    φ ∈ laurentElemSolSet P \ natToIntBool '' natElemSolSet P ↔
      ∃ q : ℤ, q < 0 ∧ φ = HahnSeries.single q 1 ∧
        IsBendPoint S.monomials.attach (natDeltaW S P ((q - (S.k : ℤ) : ℤ) : ℝ)) := by
  constructor
  · rintro ⟨hφ, hn⟩
    have h0 : φ ≠ 0 := fun h ↦
      zero_notMem_tropSolSet _ P (h ▸ mem_laurentSolSet_iff.mp (mem_laurentElemSolSet_iff.mp hφ).1)
    have hneg : φ.order < 0 := by
      by_contra hge
      obtain ⟨ψ, rfl⟩ := exists_natToIntBool_of_order_nonneg (not_lt.mp hge)
      exact hn ⟨ψ, (natToIntBool_mem_laurentElemSolSet_iff P ψ).mp hφ, rfl⟩
    have hni : ¬ IsInitNat ℤ S.k φ.order := fun h ↦ (isInitNat_int.mp h).1.not_gt hneg
    have hsing : φ = HahnSeries.single φ.order 1 :=
      (mem_laurentElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
    exact ⟨φ.order, hneg, hsing, (single_int_mem_laurentElemSolSet_iff P hni).mp (hsing ▸ hφ)⟩
  · rintro ⟨q, hq, rfl, hbend⟩
    have hni : ¬ IsInitNat ℤ S.k q := fun h ↦ (isInitNat_int.mp h).1.not_gt hq
    refine ⟨(single_int_mem_laurentElemSolSet_iff P hni).mpr hbend, ?_⟩
    rintro ⟨ψ, _, hEq⟩
    have hsup := congrArg HahnSeries.support hEq
    rw [support_natToIntBool, support_single_of_ne one_ne_zero] at hsup
    have hm : q ∈ (Nat.cast '' ψ.support : Set ℤ) := by rw [hsup]; rfl
    rcases hm with ⟨n, _, hn⟩
    omega

/-- Explicit bijection `LSol_k(P) \ Sol_k(P) ≃ V(Δ_S|_P(w)) ∩ ℤ_{< -k}` via `q ↦ q - k`
(`prop_neg_ord_sols`, `GLV.tex:953-958`). -/
noncomputable def laurentTailSdiffEquiv {S : SupportSet} (P : S.monomials → ℤ) :
    ↥(laurentElemSolSet P \ natToIntBool '' natElemSolSet P) ≃
      { w : ℤ | w < -(S.k : ℤ) ∧ IsBendPoint S.monomials.attach (natDeltaW S P (w : ℝ)) } where
  toFun φ :=
    ⟨φ.1.order - (S.k : ℤ), by
      obtain ⟨q, hq, hEq, hbend⟩ := mem_laurentElemSolSet_sdiff_nat_iff.mp φ.2
      have hord : φ.1.order = q := by rw [hEq, order_single one_ne_zero]
      rw [hord]
      exact ⟨by omega, hbend⟩⟩
  invFun w :=
    ⟨HahnSeries.single (w.1 + (S.k : ℤ)) 1,
      mem_laurentElemSolSet_sdiff_nat_iff.mpr
        ⟨w.1 + (S.k : ℤ), by have := w.2.1; omega, rfl, by
          have hsub : w.1 + (S.k : ℤ) - (S.k : ℤ) = w.1 := add_sub_cancel_right w.1 (S.k : ℤ)
          rw [hsub]; exact w.2.2⟩⟩
  left_inv φ := by
    apply Subtype.ext
    dsimp only
    obtain ⟨q, _, hEq, _⟩ := mem_laurentElemSolSet_sdiff_nat_iff.mp φ.2
    have hord : φ.1.order = q := by rw [hEq, order_single one_ne_zero]
    rw [hord, sub_add_cancel, ← hEq]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    rw [order_single one_ne_zero, add_sub_cancel_right]

/-- Equality `LSol_k(P, [k - 1]^c) = μ(LSol(P), [k - 1]^c)` (`GLV.tex:961, 1003`). -/
theorem laurentElemSolSet_tail_eq_minSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    elemTailPart ℤ S.k (laurentElemSolSet P) =
      elemTailPart ℤ S.k (minSolSet (laurentSolSet P)) := by
  ext φ; rw [mem_elemTailPart_iff_ne_zero, mem_elemTailPart_iff_ne_zero]; constructor
  · rintro ⟨hφ, h0_or_ni⟩
    have h0 : φ ≠ 0 := fun h ↦
      zero_notMem_tropSolSet _ P (h ▸ mem_laurentSolSet_iff.mp (mem_laurentElemSolSet_iff.mp hφ).1)
    have hni : ¬ IsInitNat ℤ S.k φ.order := h0_or_ni.resolve_left h0
    have hsing : φ = HahnSeries.single φ.order 1 :=
      (mem_laurentElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
    refine ⟨mem_minSolSet_iff.mpr ⟨(mem_laurentElemSolSet_iff.mp hφ).1, fun ψ hψ hsub ↦ ?_⟩,
      Or.inr hni⟩
    have hψ0 : ψ ≠ 0 := fun h ↦ zero_notMem_tropSolSet _ P (h ▸ mem_laurentSolSet_iff.mp hψ)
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
    have hφ' : φ ∈ minSolSet (tropSolSet (Int.castRingHom ℝ).toAddMonoidHom P) :=
      mem_minSolSet_iff.mpr
        ⟨mem_laurentSolSet_iff.mp hφ.1, fun ψ hψ hs ↦ hφ.2 ψ (mem_laurentSolSet_iff.mpr hψ) hs⟩
    have hel := (mem_elemSolSet_iff _).mp
      (minSolSet_tropSolSet_subset_elemSolSet shift_int_exists _ P hφ')
    exact ⟨mem_laurentElemSolSet_iff.mpr ⟨mem_laurentSolSet_iff.mpr hel.1, hel.2⟩, h0_or_ni⟩

/-- Explicit bijection `LSol_k(P, [k - 1]^c) ≃ V(Δ_S|_P(w)) ∩ (ℤ \ {-k, ..., -1})` via
`q ↦ q - k` (`GLV.tex:1003-1007`). -/
noncomputable def laurentTailEquiv {S : SupportSet} (P : S.monomials → ℤ) :
    ↥(elemTailPart ℤ S.k (laurentElemSolSet P)) ≃
      { w : ℤ | (w < -(S.k : ℤ) ∨ 0 ≤ w) ∧
        IsBendPoint S.monomials.attach (natDeltaW S P (w : ℝ)) } where
  toFun φ :=
    ⟨φ.1.order - (S.k : ℤ), by
      obtain ⟨hφ, h0_or_ni⟩ := mem_elemTailPart_iff_ne_zero.mp φ.2
      have h0 : φ.1 ≠ 0 := fun h ↦
        zero_notMem_tropSolSet _ P
          (h ▸ mem_laurentSolSet_iff.mp (mem_laurentElemSolSet_iff.mp hφ).1)
      have hni : ¬ IsInitNat ℤ S.k φ.1.order := h0_or_ni.resolve_left h0
      have hsing : φ.1 = HahnSeries.single φ.1.order 1 :=
        (mem_laurentElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
      have hbend := (single_int_mem_laurentElemSolSet_iff P hni).mp (hsing ▸ hφ)
      rw [isInitNat_int] at hni
      have hdisj : φ.1.order - (S.k : ℤ) < -(S.k : ℤ) ∨ 0 ≤ φ.1.order - (S.k : ℤ) := by omega
      exact ⟨hdisj, hbend⟩⟩
  invFun w :=
    ⟨HahnSeries.single (w.1 + (S.k : ℤ)) 1, by
      have hni : ¬ IsInitNat ℤ S.k (w.1 + (S.k : ℤ)) := by
        rw [isInitNat_int]; rcases w.2.1 <;> omega
      have hord : (HahnSeries.single (w.1 + (S.k : ℤ)) (1 : BoolSemifield)).order =
          w.1 + (S.k : ℤ) :=
        order_single one_ne_zero
      have hni' : ¬ IsInitNat ℤ S.k
          (HahnSeries.single (w.1 + (S.k : ℤ)) (1 : BoolSemifield)).order := by
        rwa [hord]
      refine mem_elemTailPart_iff_ne_zero.mpr
        ⟨(single_int_mem_laurentElemSolSet_iff P hni).mpr ?_, Or.inr hni'⟩
      have hsub : w.1 + (S.k : ℤ) - (S.k : ℤ) = w.1 := add_sub_cancel_right w.1 (S.k : ℤ)
      rw [hsub]; exact w.2.2⟩
  left_inv φ := by
    apply Subtype.ext
    dsimp only
    obtain ⟨hφ, h0_or_ni⟩ := mem_elemTailPart_iff_ne_zero.mp φ.2
    have h0 : φ.1 ≠ 0 := fun h ↦
      zero_notMem_tropSolSet _ P (h ▸ mem_laurentSolSet_iff.mp (mem_laurentElemSolSet_iff.mp hφ).1)
    have hni : ¬ IsInitNat ℤ S.k φ.1.order := h0_or_ni.resolve_left h0
    have hsing : φ.1 = HahnSeries.single φ.1.order 1 :=
      (mem_laurentElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
    rw [sub_add_cancel, ← hsing]
  right_inv w := by
    apply Subtype.ext; dsimp only; rw [order_single one_ne_zero, add_sub_cancel_right]

/-- Negative-order pole infinitude criterion (`prop:nothcase_laurent`, `GLV.tex:972-985`,
holding for all `S`): `#(LSol_k(P) \ Sol_k(P)) = ∞` iff `P ∈ V(Δ_{S_max})`. -/
theorem laurentElemSolSet_sdiff_nat_infinite_iff {S : SupportSet} (P : S.monomials → ℤ) :
    (laurentElemSolSet P \ natToIntBool '' natElemSolSet P).Infinite ↔ P ∈ maxDegSingLocus S := by
  let W : Set ℤ := { w : ℤ | w < -(S.k : ℤ) ∧
    IsBendPoint S.monomials.attach (natDeltaW S P (w : ℝ)) }
  have hW_iff : (laurentElemSolSet P \ natToIntBool '' natElemSolSet P).Infinite ↔ W.Infinite := by
    have himg : laurentElemSolSet P \ natToIntBool '' natElemSolSet P =
        (fun w : ℤ ↦ HahnSeries.single (w + (S.k : ℤ)) (1 : BoolSemifield)) '' W := by
      ext φ; rw [mem_laurentElemSolSet_sdiff_nat_iff, Set.mem_image]
      constructor
      · rintro ⟨q, hq, rfl, hbend⟩
        exact ⟨q - S.k, ⟨by omega, hbend⟩, by rw [sub_add_cancel]⟩
      · rintro ⟨w, ⟨hw, hbend⟩, rfl⟩
        exact ⟨w + S.k, by omega, rfl, by simpa [add_sub_cancel_right] using hbend⟩
    rw [himg]
    refine Set.infinite_image_iff fun a _ b _ hab ↦ ?_
    have hsup := congrArg HahnSeries.support hab
    rw [support_single_of_ne one_ne_zero, support_single_of_ne one_ne_zero,
      Set.singleton_eq_singleton_iff] at hsup
    omega
  rw [hW_iff]
  let c : S.monomials → ℤ := fun M ↦ P M + kWeight S.k M.1
  let B : ℤ := (2 * (S.monomials.attach.sup fun M ↦ Int.natAbs (c M)) + 1 : ℕ) + S.k + 1
  have hBk : (S.k : ℤ) < B := by omega
  have hc_bd : ∀ M₁ M₂ : S.monomials, c M₁ - c M₂ < B := by
    intro M₁ M₂
    have h1 : Int.natAbs (c M₁) ≤ S.monomials.attach.sup fun M ↦ Int.natAbs (c M) :=
      Finset.le_sup (f := fun M : S.monomials ↦ Int.natAbs (c M)) (Finset.mem_attach _ M₁)
    have h2 : Int.natAbs (c M₂) ≤ S.monomials.attach.sup fun M ↦ Int.natAbs (c M) :=
      Finset.le_sup (f := fun M : S.monomials ↦ Int.natAbs (c M)) (Finset.mem_attach _ M₂)
    omega
  have hval : ∀ (M : S.monomials) (w : ℤ),
      natDeltaW S P (w : ℝ) M = (((c M + (diffDeg M.1 : ℤ) * w : ℤ) : ℝ) : WithTop ℝ) := by
    intro M w; rw [natDeltaW_apply, ← WithTop.coe_add]; congr 1; simp only [c]; push_cast; ring
  have hdeg_lt : ∀ {M₀ M : S.monomials}, M₀.1 ∈ S.maxDegSlice → M.1 ∉ S.maxDegSlice →
      ∀ w : ℤ, w ≤ -B → natDeltaW S P (w : ℝ) M₀ < natDeltaW S P (w : ℝ) M := by
    intro M₀ M hM₀ hM w hw
    rw [hval, hval, WithTop.coe_lt_coe, Int.cast_lt]
    have hd₀ : diffDeg M₀.1 = S.maxDeg := (S.mem_maxDegSlice_iff.mp hM₀).2
    have hle : diffDeg M.1 ≤ S.maxDeg := S.diffDeg_le_maxDeg M.2
    have hne : diffDeg M.1 ≠ S.maxDeg := fun h ↦ hM (S.mem_maxDegSlice_iff.mpr ⟨M.2, h⟩)
    have hmul : B ≤ ((diffDeg M₀.1 : ℤ) - (diffDeg M.1 : ℤ)) * (-w) := by
      have h1 : (1 : ℤ) ≤ (diffDeg M₀.1 : ℤ) - (diffDeg M.1 : ℤ) := by omega
      have hw_ge : B ≤ -w := by omega
      calc B ≤ -w := hw_ge
        _ = 1 * (-w) := (one_mul _).symm
        _ ≤ ((diffDeg M₀.1 : ℤ) - (diffDeg M.1 : ℤ)) * (-w) :=
          mul_le_mul_of_nonneg_right h1 (by omega)
    have hcm := hc_bd M₀ M
    nlinarith
  have hmax_eq : ∀ {w : ℤ}, w ≤ -B →
      (IsBendPoint S.monomials.attach (natDeltaW S P (w : ℝ)) ↔ P ∈ maxDegSingLocus S) := by
    intro w hw
    have hm_max : S.maxDeg ∈ S.degSet := S.maxDeg_def ▸ Finset.max'_mem S.degSet S.degSet_nonempty
    obtain ⟨M₀, hM₀, hd₀⟩ := S.mem_degSet_iff.mp hm_max
    have hM₀_slice : M₀ ∈ S.maxDegSlice := S.mem_maxDegSlice_iff.mpr ⟨hM₀, hd₀⟩
    have hnot_att : ∀ M : S.monomials, M.1 ∉ S.maxDegSlice →
        natDeltaW S P (w : ℝ) M ≠ S.monomials.attach.inf (natDeltaW S P (w : ℝ)) := by
      intro M hM heq
      have hle : S.monomials.attach.inf (natDeltaW S P (w : ℝ)) ≤
          natDeltaW S P (w : ℝ) ⟨M₀, hM₀⟩ :=
        Finset.inf_le (Finset.mem_attach _ ⟨M₀, hM₀⟩)
      exact (hdeg_lt hM₀_slice hM w hw).not_ge (heq ▸ hle)
    have hslice_eq : ∀ M : S.maxDegSlice,
        natDeltaW S P (w : ℝ) ⟨M.1, S.maxDegSlice_subset M.2⟩ =
          discSliceHom S S.maxDegSlice S.maxDegSlice_subset P M +
            (((S.maxDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) := by
      intro M
      rw [natDeltaW_apply, discSliceHom_apply, (S.mem_maxDegSlice_iff.mp M.2).2,
        ← WithTop.coe_add, ← WithTop.coe_add]
      congr 1; push_cast; ring
    have hinf_eq : S.monomials.attach.inf (natDeltaW S P (w : ℝ)) =
        S.maxDegSlice.attach.inf
          (fun M ↦ discSliceHom S S.maxDegSlice S.maxDegSlice_subset P M) +
          (((S.maxDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) := by
      have hle1 : S.monomials.attach.inf (natDeltaW S P (w : ℝ)) ≤
          S.maxDegSlice.attach.inf
            (fun M ↦ discSliceHom S S.maxDegSlice S.maxDegSlice_subset P M) +
            (((S.maxDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) := by
        rw [← finset_inf_add_right S.maxDegSlice.attach
          (fun M ↦ discSliceHom S S.maxDegSlice S.maxDegSlice_subset P M)
          (((S.maxDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ),
          Finset.inf_congr rfl fun M _ ↦ (hslice_eq M).symm]
        exact Finset.le_inf fun M _ ↦ Finset.inf_le (Finset.mem_attach _ _)
      have hle2 : S.maxDegSlice.attach.inf
            (fun M ↦ discSliceHom S S.maxDegSlice S.maxDegSlice_subset P M) +
            (((S.maxDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) ≤
          S.monomials.attach.inf (natDeltaW S P (w : ℝ)) := by
        refine Finset.le_inf fun M _ ↦ ?_
        by_cases hMs : M.1 ∈ S.maxDegSlice
        · have hMeq : M = ⟨M.1, S.maxDegSlice_subset hMs⟩ := rfl
          rw [hMeq, hslice_eq ⟨M.1, hMs⟩]
          exact add_le_add
            (Finset.inf_le (f := discSliceHom S S.maxDegSlice S.maxDegSlice_subset P)
              (Finset.mem_attach _ ⟨M.1, hMs⟩)) le_rfl
        · have hadd : S.maxDegSlice.attach.inf
              (discSliceHom S S.maxDegSlice S.maxDegSlice_subset P) +
              (((S.maxDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) ≤
              natDeltaW S P (w : ℝ) ⟨M₀, hM₀⟩ := by
            rw [hslice_eq ⟨M₀, hM₀_slice⟩]
            exact add_le_add
              (Finset.inf_le (f := discSliceHom S S.maxDegSlice S.maxDegSlice_subset P)
                (Finset.mem_attach _ ⟨M₀, hM₀_slice⟩)) le_rfl
          exact hadd.trans (hdeg_lt hM₀_slice hMs w hw).le
      exact le_antisymm hle1 hle2
    rw [mem_maxDegSingLocus_iff, isBendPoint_iff, isBendPoint_iff, hinf_eq]
    have hne_iff :
        S.maxDegSlice.attach.inf (discSliceHom S S.maxDegSlice S.maxDegSlice_subset P) +
          (((S.maxDeg : ℝ) * (w : ℝ) : ℝ) : WithTop ℝ) ≠ ⊤ ↔
          S.maxDegSlice.attach.inf (discSliceHom S S.maxDegSlice S.maxDegSlice_subset P) ≠ ⊤ := by
      rw [ne_eq, WithTop.add_eq_top, not_or]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, WithTop.coe_ne_top⟩⟩
    rw [hne_iff]
    constructor <;> rintro ⟨hne, x, _, y, _, hxy, hfx, hfy⟩
    · have hx_s : x.1 ∈ S.maxDegSlice := by
        by_contra hnx; exact hnot_att x hnx (hfx.trans hinf_eq.symm)
      have hy_s : y.1 ∈ S.maxDegSlice := by
        by_contra hny; exact hnot_att y hny (hfy.trans hinf_eq.symm)
      refine ⟨hne, ⟨x.1, hx_s⟩, Finset.mem_attach _ _, ⟨y.1, hy_s⟩, Finset.mem_attach _ _,
        fun hEq ↦ hxy (Subtype.ext (congrArg (fun z : S.maxDegSlice ↦ z.1) hEq)), ?_, ?_⟩
      · have hxEq : x = ⟨x.1, S.maxDegSlice_subset hx_s⟩ := rfl
        rw [hxEq, hslice_eq ⟨x.1, hx_s⟩] at hfx
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfx
      · have hyEq : y = ⟨y.1, S.maxDegSlice_subset hy_s⟩ := rfl
        rw [hyEq, hslice_eq ⟨y.1, hy_s⟩] at hfy
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfy
    · refine ⟨hne, ⟨x.1, S.maxDegSlice_subset x.2⟩, Finset.mem_attach _ _,
        ⟨y.1, S.maxDegSlice_subset y.2⟩, Finset.mem_attach _ _,
        fun hEq ↦ hxy (Subtype.ext (congrArg (fun z : S.monomials ↦ z.1) hEq)), ?_, ?_⟩
      · rw [hslice_eq x, hfx]
      · rw [hslice_eq y, hfy]
  have hfin_gt : ({ w : ℤ | -B < w ∧ w < -(S.k : ℤ) } : Set ℤ).Finite := by
    have hsub : { w : ℤ | -B < w ∧ w < -(S.k : ℤ) } ⊆ Set.Icc (-B) (-(S.k : ℤ)) :=
      fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
    exact (Set.finite_Icc (-B) (-(S.k : ℤ))).subset hsub
  constructor
  · intro hW
    obtain ⟨w, ⟨_, hwb⟩, hw_le⟩ := (hW.sdiff hfin_gt).nonempty
    have hw_neg : w ≤ -B := by
      by_contra hgt
      exact hw_le ⟨not_le.mp hgt, ‹_›⟩
    exact (hmax_eq hw_neg).mp hwb
  · intro hmax
    have hinf_ray : (Set.Iic (-B)).Infinite := by
      refine ((Set.Ici_infinite B).image (f := fun x : ℤ ↦ -x) ?_).mono ?_
      · exact neg_injective.injOn
      · rintro _ ⟨x, hx, rfl⟩
        have hx' : B ≤ x := hx
        exact neg_le_neg hx'
    exact hinf_ray.mono fun w hw ↦ by
      have hw' : w ≤ -B := hw
      exact ⟨by omega, (hmax_eq hw').mpr hmax⟩

end NegativeOrderSolutions

/-! ### 3. Repaired `LSing(S)`, `X_L(S)`, `thm:crit_fin_mero`, `rem:coro_2`, and `cor:2` -/

section LaurentRegularity

/-- Repaired Laurent singularity locus `LSing(S) = X_L(S) = X(S) ∪ V(Δ_{S_max})`
(union replacing `⋂` at `GLV.tex:993, 1033` and incorporating `Y_asymp(S)`). -/
noncomputable def laurentSingLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  regSingLocus S ∪ maxDegSingLocus S

@[simp]
theorem mem_laurentSingLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ laurentSingLocus S ↔ P ∈ regSingLocus S ∨ P ∈ maxDegSingLocus S :=
  Iff.rfl

/-- Laurent regular `OTDE` (`Def L1035-1037`, repaired): `P ∉ X_L(S)`. -/
def SupportSet.IsLaurentRegular {S : SupportSet} (P : S.monomials → ℤ) : Prop :=
  P ∉ laurentSingLocus S

theorem SupportSet.isLaurentRegular_iff {S : SupportSet} {P : S.monomials → ℤ} :
    SupportSet.IsLaurentRegular P ↔ P ∉ laurentSingLocus S :=
  Iff.rfl

/-- Main Laurent finiteness theorem (`thm:crit_fin_mero`, repaired):
`#LSol_k(P) < ∞` iff `P` is Laurent regular. -/
theorem finite_laurentElemSolSet_iff_isLaurentRegular {S : SupportSet} (P : S.monomials → ℤ) :
    (laurentElemSolSet P).Finite ↔ SupportSet.IsLaurentRegular P := by
  have hsplit : laurentElemSolSet P =
      (natToIntBool '' natElemSolSet P) ∪
        (laurentElemSolSet P \ natToIntBool '' natElemSolSet P) := by
    ext φ; constructor
    · intro hφ
      by_cases h : φ ∈ natToIntBool '' natElemSolSet P
      · exact Or.inl h
      · exact Or.inr ⟨hφ, h⟩
    · rintro (⟨ψ, hψ, rfl⟩ | ⟨hφ, _⟩)
      · exact (natToIntBool_mem_laurentElemSolSet_iff P ψ).mpr hψ
      · exact hφ
  have himg_fin : (natToIntBool '' natElemSolSet P).Finite ↔ (natElemSolSet P).Finite :=
    ⟨fun h ↦ h.of_finite_image natToIntBool_injective.injOn, fun h ↦ h.image _⟩
  conv_lhs => rw [hsplit, Set.finite_union, himg_fin]
  rw [SupportSet.isLaurentRegular_iff, mem_laurentSingLocus_iff, not_or,
    ← SupportSet.isRegular_iff, ← finite_natElemSolSet_iff_isRegular P,
    ← laurentElemSolSet_sdiff_nat_infinite_iff P, Set.not_infinite]

/-- When `#S_min ≤ 1`, `V(Δ_{S_min}) = ∅` (`GLV.tex:1024-1030`). -/
theorem minDegSingLocus_eq_empty_of_card_le_one {S : SupportSet} (hc : S.minDegSlice.card ≤ 1) :
    minDegSingLocus S = ∅ := by
  ext P; simp only [Set.mem_empty_iff_false, iff_false]
  intro hP
  rw [mem_minDegSingLocus_iff, isBendPoint_iff] at hP
  rcases hP with ⟨_, x, _, y, _, hxy, _⟩
  have hsub := Finset.card_le_one.mp hc x.1 x.2 y.1 y.2
  exact hxy (Subtype.ext hsub)

/-- When `#S_max ≤ 1`, `V(Δ_{S_max}) = ∅` (`GLV.tex:1024-1030`). -/
theorem maxDegSingLocus_eq_empty_of_card_le_one {S : SupportSet} (hc : S.maxDegSlice.card ≤ 1) :
    maxDegSingLocus S = ∅ := by
  ext P; simp only [Set.mem_empty_iff_false, iff_false]
  intro hP
  rw [mem_maxDegSingLocus_iff, isBendPoint_iff] at hP
  rcases hP with ⟨_, x, _, y, _, hxy, _⟩
  have hsub := Finset.card_le_one.mp hc x.1 x.2 y.1 y.2
  exact hxy (Subtype.ext hsub)

/-- Homogeneous Laurent specialization (`rem:coro_2`, `GLV.tex:1009-1021`). -/
theorem maxDegSingLocus_eq_homSingLocus {S : SupportSet} (hS : S.IsHomogeneous) :
    maxDegSingLocus S = homSingLocus S := by
  have hslice : S.maxDegSlice = S.monomials := by
    ext M; rw [SupportSet.mem_maxDegSlice_iff]
    refine ⟨fun h ↦ h.1, fun hM ↦ ⟨hM, ?_⟩⟩
    have hcard : S.degSet.card = 1 := (S.isHomogeneous_iff).mp hS
    rw [Finset.card_eq_one] at hcard
    rcases hcard with ⟨d, hd⟩
    have h1 : diffDeg M = d :=
      Finset.mem_singleton.mp (hd ▸ S.mem_degSet_iff.mpr ⟨M, hM, rfl⟩)
    have h2 : S.maxDeg = d :=
      Finset.mem_singleton.mp (hd ▸ (S.maxDeg_def ▸ Finset.max'_mem S.degSet S.degSet_nonempty))
    exact h1.trans h2.symm
  ext P
  rw [mem_maxDegSingLocus_iff, mem_homSingLocus_iff]
  have hcast : ∀ (T₁ T₂ : Finset (ℕ →₀ ℕ)) (h1 : T₁ ⊆ S.monomials) (h2 : T₂ ⊆ S.monomials),
      T₁ = T₂ →
      (IsBendPoint T₁.attach (discSliceHom S T₁ h1 P) ↔
        IsBendPoint T₂.attach (discSliceHom S T₂ h2 P)) := by
    rintro T₁ T₂ h1 h2 rfl; rfl
  exact hcast S.maxDegSlice S.monomials S.maxDegSlice_subset Finset.Subset.rfl hslice

theorem laurentSingLocus_eq_regSingLocus_of_isHomogeneous {S : SupportSet} (hS : S.IsHomogeneous) :
    laurentSingLocus S = regSingLocus S := by
  ext P; rw [mem_laurentSingLocus_iff, maxDegSingLocus_eq_homSingLocus hS,
    ← minDegSingLocus_eq_homSingLocus hS, mem_regSingLocus_iff]
  tauto

theorem laurentMinSolSetTail_homogeneous {S : SupportSet} (hS : S.IsHomogeneous)
    (P : S.monomials → ℤ) :
    (P ∉ homSingLocus S → elemTailPart ℤ S.k (minSolSet (laurentSolSet P)) = ∅) ∧
    (P ∈ homSingLocus S →
      elemTailPart ℤ S.k (minSolSet (laurentSolSet P)) =
        { φ | ∃ q : ℤ, ¬ IsInitNat ℤ S.k q ∧ φ = HahnSeries.single q 1 }) := by
  have hbend_iff : ∀ w : ℝ,
      IsBendPoint S.monomials.attach (natDeltaW S P w) ↔ P ∈ homSingLocus S := by
    intro w
    have hinf_add := natDeltaW_homogeneous_inf hS P w
    rw [mem_homSingLocus_iff, isBendPoint_iff, isBendPoint_iff, hinf_add]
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
  have htail_iff : ∀ φ : HahnSeries ℤ BoolSemifield,
      φ ∈ elemTailPart ℤ S.k (minSolSet (laurentSolSet P)) ↔
        ∃ q : ℤ, ¬ IsInitNat ℤ S.k q ∧ φ = HahnSeries.single q 1 ∧ P ∈ homSingLocus S := by
    intro φ
    rw [← laurentElemSolSet_tail_eq_minSolSet, mem_elemTailPart_iff_ne_zero]
    constructor
    · rintro ⟨hφ, h0_or_ni⟩
      have h0 : φ ≠ 0 := fun h ↦
        zero_notMem_tropSolSet _ P
          (h ▸ mem_laurentSolSet_iff.mp (mem_laurentElemSolSet_iff.mp hφ).1)
      have hni : ¬ IsInitNat ℤ S.k φ.order := h0_or_ni.resolve_left h0
      have hsing : φ = HahnSeries.single φ.order 1 :=
        (mem_laurentElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
      have hbend := (single_int_mem_laurentElemSolSet_iff P hni).mp (hsing ▸ hφ)
      exact ⟨φ.order, hni, hsing, (hbend_iff _).mp hbend⟩
    · rintro ⟨q, hni, rfl, hmem⟩
      have hord : (HahnSeries.single q (1 : BoolSemifield)).order = q := order_single one_ne_zero
      have hni' : ¬ IsInitNat ℤ S.k (HahnSeries.single q (1 : BoolSemifield)).order := by
        rwa [hord]
      exact ⟨(single_int_mem_laurentElemSolSet_iff P hni).mpr ((hbend_iff _).mpr hmem),
        Or.inr hni'⟩
  constructor
  · intro hnot
    ext φ; simp only [Set.mem_empty_iff_false, iff_false, htail_iff]
    rintro ⟨_, _, _, hmem⟩; exact hnot hmem
  · intro hmem
    ext φ; simp only [Set.mem_ofPred_eq, htail_iff]
    exact ⟨fun ⟨q, hq, hEq, _⟩ ↦ ⟨q, hq, hEq⟩, fun ⟨q, hq, hEq⟩ ↦ ⟨q, hq, hEq, hmem⟩⟩

/-- Corollary (`cor:2`, repaired `GLV.tex:1041-1048`): `P` is Laurent regular iff
(1) every `φ ∈ LSol_k(P, [k - 1])` has the form `R ∪ {q}` (`∅ ≠ R ⊆ [k - 1]`, `q ≥ k`) and
`LSol_k(P, [k - 1])` is finite, and (2) `LSol_k(P, [k - 1]^c)` is finite (and empty if `S` is
homogeneous). -/
theorem isLaurentRegular_iff_structure {S : SupportSet} (P : S.monomials → ℤ) :
    SupportSet.IsLaurentRegular P ↔
      ((∀ φ ∈ elemInitPart ℤ S.k (laurentElemSolSet P),
          ∃ R ∈ nonemptyInitSubsets S.k, ∃ q : ℕ, S.k ≤ q ∧
            φ = natToIntBool (pairToBoolHahn ℕ R (WithTop.some q))) ∧
        (elemInitPart ℤ S.k (laurentElemSolSet P)).Finite) ∧
      ((elemTailPart ℤ S.k (laurentElemSolSet P)).Finite ∧
        (S.IsHomogeneous → elemTailPart ℤ S.k (laurentElemSolSet P) = ∅)) := by
  constructor
  · intro hreg
    have hnot : P ∉ laurentSingLocus S := hreg
    rw [mem_laurentSingLocus_iff, not_or, mem_regSingLocus_iff, not_or] at hnot
    rcases hnot with ⟨⟨hnot_asymp, hnot_min⟩, hnot_max⟩
    have hfin := (finite_laurentElemSolSet_iff_isLaurentRegular P).mpr hreg
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro φ hφ
      rw [laurentElemSolSet_init_eq_image] at hφ
      rcases hφ with ⟨ψ, hψ, rfl⟩
      obtain ⟨hψ_sol, h0_ψ, hψ_init⟩ := mem_elemInitPart_iff_ne_zero.mp hψ
      by_cases htail0 : tailSeries S.k ψ = 0
      · exfalso
        have hsub : ψ.support ⊆ Set.Iio S.k := fun n hn ↦ by
          by_contra hge
          have hm : n ∈ (tailSeries S.k ψ).support := by
            rw [support_tailSeries]; exact ⟨hn, by rw [isInitNat_nat]; exact hge⟩
          rw [htail0, support_zero] at hm; exact hm
        exact (no_init_natSol_iff_notMem_singInitLocus P).mpr
          (fun hs ↦ hnot_asymp (singInitLocus_subset_asympInitSingLocus S hs))
          ψ (mem_natElemSolSet_iff.mp hψ_sol).1 hsub
      · set R := initFinset S.k ψ
        have hRk : R ⊆ Finset.range S.k :=
          fun n hn ↦ Finset.mem_range.mpr (mem_initFinset_iff.mp hn).1
        have hRne : R.Nonempty := by
          have hord_lt : ψ.order < S.k := isInitNat_nat.mp hψ_init
          have hord_mem : ψ.order ∈ ψ.support :=
            (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0_ψ)
          exact ⟨ψ.order, mem_initFinset_iff.mpr ⟨hord_lt, by simpa using hord_mem⟩⟩
        have hR : R ∈ nonemptyInitSubsets S.k := mem_nonemptyInitSubsets_iff.mpr ⟨hRk, hRne⟩
        have htail_ne : { g ∈ ψ.support | ¬ IsInitNat ℕ S.k g }.Nonempty := by
          obtain ⟨g, hg⟩ := support_nonempty_iff.mpr htail0
          rw [support_tailSeries] at hg; exact ⟨g, hg⟩
        have hpi := (mem_natElemSolSet_iff.mp hψ_sol).2
        have hpi_supp := congrArg HahnSeries.support hpi.symm
        rw [support_piK_of_tail_nonempty h0_ψ hψ_init htail_ne] at hpi_supp
        set q := (ψ.isWF_support.mono (Set.sep_subset ψ.support _)).min htail_ne
        have hq_mem : q ∈ { g ∈ ψ.support | ¬ IsInitNat ℕ S.k g } :=
          (ψ.isWF_support.mono (Set.sep_subset ψ.support _)).min_mem htail_ne
        have hq_ni : ¬ IsInitNat ℕ S.k q := hq_mem.2
        have hq_ge : S.k ≤ q := Nat.not_lt.mp (isInitNat_nat.not.mp hq_ni)
        have hEq_ψ : ψ = pairToBoolHahn ℕ R (WithTop.some q) := by
          apply boolHahn_ext_of_support
          rw [hpi_supp, support_pairToBoolHahn_coe]
          ext n; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
            nsmul_eq_mul, mul_one]
          constructor
          · rintro (rfl | ⟨m, hmk, hm, _, hmEq⟩)
            · exact Or.inl rfl
            · subst hmEq
              exact Or.inr ⟨n, mem_initFinset_iff.mpr ⟨hmk, by simpa using hm⟩, rfl⟩
          · rintro (rfl | ⟨m, hm, rfl⟩)
            · exact Or.inl rfl
            · obtain ⟨hmk, hm'⟩ := mem_initFinset_iff.mp hm
              simp only [nsmul_eq_mul, mul_one] at hm'
              have hmq : m < q := by omega
              exact Or.inr ⟨m, hmk, hm', hmq, rfl⟩
        exact ⟨R, hR, q, hq_ge, congrArg natToIntBool hEq_ψ⟩
    · exact hfin.subset fun _ h ↦ (mem_elemInitPart_iff.mp h).1
    · exact hfin.subset fun _ h ↦ (mem_elemTailPart_iff.mp h).1
    · intro hhom
      rw [laurentElemSolSet_tail_eq_minSolSet]
      rw [minDegSingLocus_eq_homSingLocus hhom] at hnot_min
      exact (laurentMinSolSetTail_homogeneous hhom P).1 hnot_min
  · rintro ⟨⟨_, hinit_fin⟩, ⟨htail_fin, _⟩⟩
    rw [← finite_laurentElemSolSet_iff_isLaurentRegular,
      ← elemInitPart_union_tail ℤ S.k (laurentElemSolSet P)]
    exact hinit_fin.union htail_fin

end LaurentRegularity

end Papers.arxiv_2606_21829
