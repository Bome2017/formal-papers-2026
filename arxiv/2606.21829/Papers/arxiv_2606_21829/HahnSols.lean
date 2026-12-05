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

public import Papers.arxiv_2606_21829.LaurentSols
public import Papers.arxiv_2606_21829.PartitionSums
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tropical Hahn Solutions, `Z_{R,a}`, and Hahn Regularity

This module formalizes §5.3 of the paper (`GLV.tex:1055-1267`):
- `hahnElemSolSet` (`HSol_k(P)`), canonical embedding `intToRealBool`, and `prop:ot_basis_Hahn`,
- real-exponent `lemma:new_Hahn` and `eq:gen_comp` for `piK` on `BoolSemifield⟦ℝ⟧`,
- intervals `hahnInterval` (`I_a`) and repaired `prop:discs_Hahn`,
- repaired `hahnBranchLocus` (`Z_{R,a}`), codimension-1 affine hyperplane containment, containment
  of `Y_R` and `Y_R^{asymp}` in `Z_{R,k-1}`, repaired `hahnInitSingLocus` (`Y_H(S)`), and
  repaired `thm:H(P)_finite`,
- `hahnTailEquiv` (`HSol_k(P, [k - 1]^c)`), repaired homogeneous Hahn regularity (`X_H(S)`,
  `prop:Shom`), general Hahn regularity (`SupportSet.IsHahnRegular`) bridging with `omegaLocus`,
  and the two-degree specialization `#deg(S) ≤ 2` (`GLV.tex:1272`).

## Main declarations

- `hahnElemSolSet`, `intToRealBool_injective`, `tropDeriv_intToRealBool`, `piK_intToRealBool`
- `orderTop_diffMonomialEval_hahn_init_split`, `orderTop_iterate_tropDeriv_hahn_cases`
- `hahnSolSet_eq_iUnion_minSolSet`, `minSolSet_hahnSolSet_subset_elemSolSet`
- `hahnInterval`, `pairToBoolHahn_coe_mem_hahnElemSolSet_iff`
- `hahnBranchLocus`, `hahnBranchLocus_subset_hyperplane_union`, `hyperplane_real_codim_one`
- `asympInitDiscLocus_subset_hahnBranchLocus_last`, `discInfBendLocus_subset_hahnBranchLocus_last`
- `hahnInitSingLocus`, `finite_hahnElemSolSet_init_iff`
- `hahnElemSolSet_tail_eq_minSolSet`, `hahnTailEquiv`
- `hahnHomSingLocus`, `SupportSet.IsHahnHomRegular`, `isHahnHomRegular_iff_structure`
- `SupportSet.IsHahnRegular`, `finite_minHahnSolSet_iff_isHahnRegular`,
  `isHahnRegular_of_notMem_hahnInitSingLocus_notMem_omegaLocus`
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

/-! ### 1. Embedding `BoolSemifield⟦ℤ⟧ ↪ BoolSemifield⟦ℝ⟧`, `HSol_k(P)`, and `lemma:new_Hahn` -/

section HahnEmbeddingAndLemma

/-- Elementary formal Hahn `k`-solutions `HSol_k(P) ⊆ BoolSemifield⟦ℝ⟧`. -/
noncomputable def hahnElemSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    Set (HahnSeries ℝ BoolSemifield) :=
  elemSolSet (AddMonoidHom.id ℝ) P

@[simp]
theorem mem_hahnElemSolSet_iff {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℝ BoolSemifield} :
    φ ∈ hahnElemSolSet P ↔ φ ∈ hahnSolSet P ∧ piK S.k φ = φ := by
  rw [hahnElemSolSet, mem_elemSolSet_iff, mem_hahnSolSet_iff]

theorem intToRealBool_injective : Function.Injective intToRealBool := by
  intro φ ψ hEq
  apply boolHahn_ext_of_support
  have hsup := congrArg HahnSeries.support hEq
  rw [support_intToRealBool, support_intToRealBool] at hsup
  ext z
  have hz : (z : ℝ) ∈ (Int.cast '' φ.support : Set ℝ) ↔
      (z : ℝ) ∈ (Int.cast '' ψ.support : Set ℝ) := by rw [hsup]
  simpa using hz

theorem tropDeriv_intToRealBool (φ : HahnSeries ℤ BoolSemifield) :
    tropDeriv (intToRealBool φ) = intToRealBool (tropDeriv φ) := by
  apply boolHahn_ext_of_support
  ext r
  rw [mem_support_tropDeriv, support_intToRealBool, support_intToRealBool]
  constructor
  · rintro ⟨hr1, z, hz, hzEq⟩
    refine ⟨z - 1, ?_, by push_cast; linarith⟩
    rw [mem_support_tropDeriv]
    refine ⟨?_, ?_⟩
    · intro h0; apply hr1; have hz0 : z = 0 := by omega
      subst hz0; simpa using hzEq.symm
    · have : z - 1 + 1 = z := by omega
      rwa [this]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_support_tropDeriv] at hz
    refine ⟨?_, z + 1, hz.2, by push_cast; rfl⟩
    intro h0; apply hz.1
    exact Int.cast_injective (by simpa using h0)

theorem iterate_tropDeriv_intToRealBool (φ : HahnSeries ℤ BoolSemifield) (j : ℕ) :
    tropDeriv^[j] (intToRealBool φ) = intToRealBool (tropDeriv^[j] φ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tropDeriv_intToRealBool]

theorem diffMonomialEval_intToRealBool (M : ℕ →₀ ℕ) (φ : HahnSeries ℤ BoolSemifield) :
    diffMonomialEval M (intToRealBool φ) = intToRealBool (diffMonomialEval M φ) := by
  rw [diffMonomialEval_def, diffMonomialEval_def, Finsupp.prod, Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, iterate_tropDeriv_intToRealBool]

theorem piK_intToRealBool (k : ℕ) (φ : HahnSeries ℤ BoolSemifield) :
    piK k (intToRealBool φ) = intToRealBool (piK k φ) := by
  by_cases h0 : φ = 0
  · subst h0; simp [piK_zero]
  have h0' : intToRealBool φ ≠ 0 :=
    fun h ↦ h0 (intToRealBool_injective (h.trans (map_zero _).symm))
  have hord : (intToRealBool φ).order = (φ.order : ℝ) := by
    have ht : (intToRealBool φ).orderTop = ((φ.order : ℝ) : WithTop ℝ) := by
      rw [orderTop_intToRealBool, ← order_eq_orderTop_of_ne_zero h0, WithTop.map_coe]
    exact WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero h0').trans ht)
  have hinit_iff : IsInitNat ℝ k (intToRealBool φ).order ↔ IsInitNat ℤ k φ.order := by
    rw [hord, isInitNat_real, isInitNat_int]
    constructor
    · rintro ⟨n, hnk, hnEq⟩
      have hzn : φ.order = n := Int.cast_injective (by simpa using hnEq)
      exact ⟨by omega, by omega⟩
    · rintro ⟨hz0, hzk⟩
      exact ⟨φ.order.toNat, by omega, by exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
  by_cases hinit : IsInitNat ℤ k φ.order
  · have hinit' : IsInitNat ℝ k (intToRealBool φ).order := hinit_iff.mpr hinit
    have htail_iff :
        ({ r ∈ (intToRealBool φ).support | ¬ IsInitNat ℝ k r } : Set ℝ).Nonempty ↔
          ({ z ∈ φ.support | ¬ IsInitNat ℤ k z } : Set ℤ).Nonempty := by
      constructor
      · rintro ⟨r, hr, hni⟩
        rw [support_intToRealBool] at hr
        rcases hr with ⟨z, hz, rfl⟩
        refine ⟨z, hz, fun h ↦ hni (isInitNat_real.mpr ?_)⟩
        obtain ⟨hz0, hzk⟩ := isInitNat_int.mp h
        exact ⟨z.toNat, by omega, by exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
      · rintro ⟨z, hz, hni⟩
        refine ⟨(z : ℝ), ?_, fun h ↦ hni ?_⟩
        · rw [support_intToRealBool]; exact ⟨z, hz, rfl⟩
        · rcases isInitNat_real.mp h with ⟨n, hnk, hnEq⟩
          have hzn : z = n := Int.cast_injective (by simpa using hnEq)
          rw [hzn, isInitNat_int]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hnk⟩
    by_cases htail : ({ z ∈ φ.support | ¬ IsInitNat ℤ k z } : Set ℤ).Nonempty
    · have htail' := htail_iff.mpr htail
      set q := (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail
      set q' :=
        ((intToRealBool φ).isWF_support.mono (Set.sep_subset (intToRealBool φ).support _)).min
          htail'
      have hq_mem : q ∈ { z ∈ φ.support | ¬ IsInitNat ℤ k z } :=
        (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail
      have hq'_mem : q' ∈ { r ∈ (intToRealBool φ).support | ¬ IsInitNat ℝ k r } :=
        ((intToRealBool φ).isWF_support.mono (Set.sep_subset (intToRealBool φ).support _)).min_mem
          htail'
      have hqq' : q' = (q : ℝ) := by
        have hq'_real : (q : ℝ) ∈ { r ∈ (intToRealBool φ).support | ¬ IsInitNat ℝ k r } := by
          refine ⟨by rw [support_intToRealBool]; exact ⟨q, hq_mem.1, rfl⟩, fun h ↦ hq_mem.2 ?_⟩
          rcases isInitNat_real.mp h with ⟨n, hnk, hnEq⟩
          have hqn : q = n := Int.cast_injective (by simpa using hnEq)
          rw [hqn, isInitNat_int]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hnk⟩
        have hle1 : q' ≤ (q : ℝ) :=
          ((intToRealBool φ).isWF_support.mono
            (Set.sep_subset (intToRealBool φ).support _)).min_le htail' hq'_real
        have hq'_coe := hq'_mem.1
        rw [support_intToRealBool] at hq'_coe
        rcases hq'_coe with ⟨m, hm, hmEq⟩
        have hm_tail : m ∈ { z ∈ φ.support | ¬ IsInitNat ℤ k z } := by
          refine ⟨hm, fun h ↦ hq'_mem.2 ?_⟩
          obtain ⟨hm0, hmk⟩ := isInitNat_int.mp h
          rw [← hmEq, isInitNat_real]
          exact ⟨m.toNat, by omega, by exact_mod_cast (Int.toNat_of_nonneg hm0).symm⟩
        have hle2 : q ≤ m :=
          (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_le htail hm_tail
        have hle2' : (q : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hle2
        linarith
      have h1 := support_piK_of_tail_nonempty h0' hinit' htail'
      have h2 := support_piK_of_tail_nonempty h0 hinit htail
      change (piK k (intToRealBool φ)).support = insert q' _ at h1
      change (piK k φ).support = insert q _ at h2
      rw [hqq'] at h1
      apply boolHahn_ext_of_support
      rw [h1]
      conv_rhs => rw [support_intToRealBool, h2]
      ext r
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_image, nsmul_eq_mul, mul_one]
      constructor
      · rintro (rfl | ⟨n, hnk, hmem, hlt, rfl⟩)
        · exact ⟨q, Or.inl rfl, rfl⟩
        · rw [support_intToRealBool] at hmem
          rcases hmem with ⟨m, hm, hmEq⟩
          have hmn : m = n := Int.cast_injective (by simpa using hmEq)
          subst hmn
          have hnq : (n : ℤ) < q := by exact_mod_cast lt_of_lt_of_eq hlt hqq'
          exact ⟨(n : ℤ), Or.inr ⟨n, hnk, by simpa using hm, hnq, by simp⟩, by simp⟩
      · rintro ⟨m, hm, rfl⟩
        rcases hm with rfl | ⟨n, hnk, hmem, hlt, hmEq⟩
        · exact Or.inl rfl
        · have hmn : m = n := by simpa using hmEq
          subst hmn
          refine Or.inr ⟨n, hnk, ?_, lt_of_lt_of_eq (by exact_mod_cast hlt) hqq'.symm, by simp⟩
          rw [support_intToRealBool]; exact ⟨n, by simpa using hmem, by simp⟩
    · have htail' : ¬ ({ r ∈ (intToRealBool φ).support | ¬ IsInitNat ℝ k r } : Set ℝ).Nonempty :=
        fun h ↦ htail (htail_iff.mp h)
      rw [piK_of_tail_empty h0' hinit' htail', piK_of_tail_empty h0 hinit htail]
  · have hinit' : ¬ IsInitNat ℝ k (intToRealBool φ).order := mt hinit_iff.mp hinit
    rw [piK_of_not_isInitNat h0' hinit', piK_of_not_isInitNat h0 hinit, hord]
    apply boolHahn_ext_of_support
    rw [support_intToRealBool, support_single_of_ne one_ne_zero, support_single_of_ne one_ne_zero]
    ext r; simp

theorem intToRealBool_mem_hahnSolSet_iff {S : SupportSet} (P : S.monomials → ℤ)
    (φ : HahnSeries ℤ BoolSemifield) :
    intToRealBool φ ∈ hahnSolSet P ↔ φ ∈ laurentSolSet P := by
  rw [mem_hahnSolSet_iff, mem_laurentSolSet_iff, mem_tropSolSet_iff, mem_tropSolSet_iff]
  have hterm : ∀ M : S.monomials,
      otdeTermOrd (AddMonoidHom.id ℝ) P (intToRealBool φ) M =
        otdeTermOrd (Int.castRingHom ℝ).toAddMonoidHom P φ M := fun M ↦ by
    simp only [otdeTermOrd_apply, diffMonomialEval_intToRealBool, orderTop_intToRealBool]
    congr 1
    cases h : (diffMonomialEval M.1 φ).orderTop with
    | top => simp
    | coe z => simp
  have hinf : S.monomials.attach.inf
        (otdeTermOrd (AddMonoidHom.id ℝ) P (intToRealBool φ)) =
      S.monomials.attach.inf (otdeTermOrd (Int.castRingHom ℝ).toAddMonoidHom P φ) :=
    Finset.inf_congr rfl fun M _ ↦ hterm M
  simp only [isBendPoint_iff, hinf]
  constructor <;> rintro ⟨hne, x, hx, y, hy, hxy, hfx, hfy⟩
  · exact ⟨hne, x, hx, y, hy, hxy, (hterm x).symm.trans hfx, (hterm y).symm.trans hfy⟩
  · exact ⟨hne, x, hx, y, hy, hxy, (hterm x).trans hfx, (hterm y).trans hfy⟩

theorem intToRealBool_mem_hahnElemSolSet_iff {S : SupportSet} (P : S.monomials → ℤ)
    (φ : HahnSeries ℤ BoolSemifield) :
    intToRealBool φ ∈ hahnElemSolSet P ↔ φ ∈ laurentElemSolSet P := by
  rw [mem_hahnElemSolSet_iff, mem_laurentElemSolSet_iff, intToRealBool_mem_hahnSolSet_iff,
    piK_intToRealBool, intToRealBool_injective.eq_iff]

/-- Helper characterizing `piK k φ` when `ord_t(φ) ∈ [k - 1]` and `tailSeries k φ ≠ 0`. -/
private lemma piK_hahn_tail_nonempty_eq {k : ℕ} {φ : HahnSeries ℝ BoolSemifield}
    (hφ0 : φ ≠ 0) (hinit : IsInitNat ℝ k φ.order) (htail0 : tailSeries k φ ≠ 0) :
    let R := initFinset k (piK k φ)
    let lam := (tailSeries k φ).order
    ¬ IsInitNat ℝ k lam ∧ 0 ≤ lam ∧ R ∈ nonemptyInitSubsets k ∧
      (∀ n ∈ R, (n : ℝ) < lam) ∧
      piK k φ = pairToBoolHahn ℝ R (WithTop.some lam) ∧
      (tailSeries k (piK k φ)).orderTop = (lam : WithTop ℝ) := by
  have htail_ne : ({ g ∈ φ.support | ¬ IsInitNat ℝ k g } : Set ℝ).Nonempty := by
    obtain ⟨g, hg⟩ := support_nonempty_iff.mpr htail0
    rw [support_tailSeries] at hg; exact ⟨g, hg⟩
  set lam := (tailSeries k φ).order
  have hlam_mem : lam ∈ (tailSeries k φ).support :=
    (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr htail0)
  have hlam_sep : lam ∈ { g ∈ φ.support | ¬ IsInitNat ℝ k g } := by
    rwa [← support_tailSeries]
  have hlam_min : lam = (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail_ne :=
    le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp (by
        rw [support_tailSeries]
        exact (φ.isWF_support.mono (Set.sep_subset φ.support _)).min_mem htail_ne)))
      ((φ.isWF_support.mono (Set.sep_subset φ.support _)).min_le htail_ne hlam_sep)
  have hlam_ni : ¬ IsInitNat ℝ k lam := hlam_sep.2
  have hlam_nonneg : 0 ≤ lam := by
    rcases isInitNat_real.mp hinit with ⟨n, _, hn⟩
    have hle : φ.order ≤ lam :=
      HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp hlam_sep.1)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpi_supp := support_piK_of_tail_nonempty hφ0 hinit htail_ne
  change (piK k φ).support = insert
      ((φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail_ne) _ at hpi_supp
  rw [← hlam_min] at hpi_supp
  set R := initFinset k (piK k φ)
  have hR_sub : ∀ n, n ∈ R ↔ n < k ∧ (n : ℝ) ∈ φ.support ∧ (n : ℝ) < lam := by
    intro n
    rw [mem_initFinset_iff, hpi_supp]
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, nsmul_eq_mul, mul_one]
    constructor
    · rintro ⟨hnk, hn_eq | ⟨m, _, hm, hml, hnm⟩⟩
      · exact absurd (isInitNat_real.mpr ⟨n, hnk, hn_eq.symm⟩) hlam_ni
      · have hmn : n = m := Nat.cast_injective hnm
        subst hmn; exact ⟨hnk, hm, hml⟩
    · rintro ⟨hnk, hm, hml⟩
      exact ⟨hnk, Or.inr ⟨n, hnk, hm, hml, rfl⟩⟩
  have hRk : R ⊆ Finset.range k := fun n hn ↦ Finset.mem_range.mpr (hR_sub n |>.mp hn).1
  have hR_lt : ∀ n ∈ R, (n : ℝ) < lam := fun n hn ↦ (hR_sub n |>.mp hn).2.2
  have hRne : R.Nonempty := by
    rcases isInitNat_real.mp hinit with ⟨n₀, hn₀, hord₀⟩
    have hn₀_mem : (n₀ : ℝ) ∈ φ.support :=
      hord₀ ▸ (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hφ0)
    have hn₀_le : (n₀ : ℝ) ≤ lam :=
      hord₀ ▸ HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp hlam_sep.1)
    have hn₀_lt : (n₀ : ℝ) < lam := lt_of_le_of_ne hn₀_le fun hEq ↦
      hlam_ni (isInitNat_real.mpr ⟨n₀, hn₀, hEq.symm⟩)
    exact ⟨n₀, (hR_sub n₀).mpr ⟨hn₀, hn₀_mem, hn₀_lt⟩⟩
  have hR_mem : R ∈ nonemptyInitSubsets k := mem_nonemptyInitSubsets_iff.mpr ⟨hRk, hRne⟩
  have hEq_pi : piK k φ = pairToBoolHahn ℝ R (WithTop.some lam) := by
    apply boolHahn_ext_of_support
    rw [hpi_supp, support_pairToBoolHahn_coe]
    ext r; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
      nsmul_eq_mul, mul_one]
    constructor
    · rintro (rfl | ⟨n, hnk, hm, hlt, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨n, (hR_sub n).mpr ⟨hnk, hm, hlt⟩, rfl⟩
    · rintro (rfl | ⟨n, hn, rfl⟩)
      · exact Or.inl rfl
      · obtain ⟨hnk, hm, hlt⟩ := (hR_sub n).mp hn
        exact Or.inr ⟨n, hnk, hm, hlt, rfl⟩
  have htail_pi : (tailSeries k (piK k φ)).orderTop = (lam : WithTop ℝ) := by
    rw [hEq_pi, orderTop_tailSeries_pairToBoolHahn_coe hRk hlam_ni]
  exact ⟨hlam_ni, hlam_nonneg, hR_mem, hR_lt, hEq_pi, htail_pi⟩

/-- Repaired `lemma:new_Hahn` (`GLV.tex:1116-1149`): for `φ ∈ BoolSemifield⟦ℝ⟧` with `ord_t(φ) ∈
[k - 1]` and `tailSeries k φ ≠ 0`, setting `R = initFinset k (piK k φ)` (`= φ ∩ [0, min(k - 1,
⌊ord_t(B)⌋)]`) and `lam = (tailSeries k φ).order`, we have `ord_t(E_M(φ)) = ord_t(E_M(R ∪
{lam})) = |M|_R(lam)` for every monomial `M` of order `≤ k`. -/
theorem orderTop_diffMonomialEval_hahn_init_split {k : ℕ} {M : ℕ →₀ ℕ} (hMk : diffOrder M ≤ k)
    {φ : HahnSeries ℝ BoolSemifield} (hφ0 : φ ≠ 0) (hinit : IsInitNat ℝ k φ.order)
    (htail0 : tailSeries k φ ≠ 0) :
    let R := initFinset k (piK k φ)
    let lam := (tailSeries k φ).order
    ((diffMonomialEval M φ).orderTop : WithTop ℝ) =
      (diffMonomialEval M (pairToBoolHahn ℝ R (WithTop.some lam))).orderTop ∧
    ((diffMonomialEval M φ).orderTop : WithTop ℝ) = evalAt M R (lam : WithTop ℝ) := by
  have hpack := piK_hahn_tail_nonempty_eq hφ0 hinit htail0
  rcases hpack with ⟨_, _, _, _, hEq_pi, htail_pi⟩
  have hpi0 : piK k φ ≠ 0 := mt (piK_eq_zero_iff k φ).mp hφ0
  have h1 : (diffMonomialEval M φ).orderTop = (diffMonomialEval M (piK k φ)).orderTop :=
    (orderTop_diffMonomialEval_piK shift_real_exists hMk φ).symm
  have h2 := orderTop_diffMonomialEval_piK_eq_evalAt zero_lt_one shift_real_exists
    (AddMonoidHom.id ℝ) rfl hMk (piK_piK k φ) hpi0
  have hid : ∀ x : WithTop ℝ, WithTop.map (AddMonoidHom.id ℝ) x = x := fun x ↦ by
    cases x <;> rfl
  rw [hid, hid] at h2
  refine ⟨by conv_lhs => rw [h1, hEq_pi], ?_⟩
  rw [h1, h2, htail_pi]

/-- Derivative order splitting (`eq:gen_comp`) for `φ ∈ BoolSemifield⟦ℝ⟧`:
for `j ≤ k`, `ord_t(d^j φ / dt^j)` equals `min {r ∈ initFinset k (piK k φ) | j ≤ r} - j`
when nonempty, and `(tailSeries k φ).order - j` otherwise. -/
theorem orderTop_iterate_tropDeriv_hahn_cases {k j : ℕ} (hjk : j ≤ k)
    {φ : HahnSeries ℝ BoolSemifield} (hφ0 : φ ≠ 0) (hinit : IsInitNat ℝ k φ.order)
    (htail0 : tailSeries k φ ≠ 0) :
    let R := initFinset k (piK k φ)
    let lam := (tailSeries k φ).order
    (tropDeriv^[j] φ).orderTop =
      if h : (R.filter (j ≤ ·)).Nonempty then
        ((((R.filter (j ≤ ·)).min' h : ℝ) - (j : ℝ) : ℝ) : WithTop ℝ)
      else ((lam - (j : ℝ) : ℝ) : WithTop ℝ) := by
  have hMk : diffOrder (Finsupp.single j 1) ≤ k := by
    rw [diffOrder_single j one_ne_zero]; exact hjk
  have h := (orderTop_diffMonomialEval_hahn_init_split hMk hφ0 hinit htail0).2
  rw [diffMonomialEval_single, pow_one] at h
  rw [h, evalAt_coe, constPart_def, slopePart_def, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  by_cases hne : ((initFinset k (piK k φ)).filter (j ≤ ·)).Nonempty
  · simp only [hne, ↓reduceDIte, ↓reduceIte]
    congr 1; push_cast; ring
  · simp only [hne, ↓reduceDIte, ↓reduceIte]
    congr 1; push_cast; ring

/-- Minimal solutions form an order-theoretic basis for `HSol(P)` (`prop:ot_basis_Hahn`). -/
theorem hahnSolSet_eq_iUnion_minSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    hahnSolSet P =
      ⋃ ψ ∈ minSolSet (hahnSolSet P), { φ ∈ hahnSolSet P | ψ.support ⊆ φ.support } := by
  ext φ; constructor
  · intro hφ
    have hφ' : φ ∈ tropSolSet (AddMonoidHom.id ℝ) P := mem_hahnSolSet_iff.mp hφ
    obtain ⟨ψ, hψ, hsub⟩ :=
      exists_minimal_le_of_mem_tropSolSet shift_real_exists (AddMonoidHom.id ℝ) hφ'
    have hψ' : ψ ∈ minSolSet (hahnSolSet P) := by
      rw [mem_minSolSet_iff] at hψ ⊢
      exact ⟨mem_hahnSolSet_iff.mpr hψ.1, fun η hη hs ↦ hψ.2 η (mem_hahnSolSet_iff.mp hη) hs⟩
    exact Set.mem_iUnion₂.mpr ⟨ψ, hψ', hφ, hsub⟩
  · intro h
    obtain ⟨_, _, hφ, _⟩ := Set.mem_iUnion₂.mp h
    exact hφ

theorem minSolSet_hahnSolSet_subset_elemSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    minSolSet (hahnSolSet P) ⊆ hahnElemSolSet P := by
  intro ψ hψ
  rw [mem_minSolSet_iff] at hψ
  have hψ' : ψ ∈ minSolSet (tropSolSet (AddMonoidHom.id ℝ) P) :=
    mem_minSolSet_iff.mpr
      ⟨mem_hahnSolSet_iff.mp hψ.1, fun η hη hs ↦ hψ.2 η (mem_hahnSolSet_iff.mpr hη) hs⟩
  have hel := (mem_elemSolSet_iff _).mp
    (minSolSet_tropSolSet_subset_elemSolSet shift_real_exists _ P hψ')
  exact mem_hahnElemSolSet_iff.mpr ⟨mem_hahnSolSet_iff.mpr hel.1, hel.2⟩

end HahnEmbeddingAndLemma

/-! ### 2. Intervals `I_a`, repaired `prop:discs_Hahn`, `Z_{R,a}`, and `thm:H(P)_finite` -/

section HahnDiscriminantsAndFiniteness

/-- Branch intervals `I_a = (a, a + 1)` for `a < k - 1` and `I_{k - 1} = (k - 1, ∞)`
partitioning `ℝ_{≥ 0} \ [k - 1]` (`GLV.tex:1172, 1208`). -/
def hahnInterval (k a : ℕ) : Set ℝ :=
  if a + 1 < k then Set.Ioo (a : ℝ) ((a : ℝ) + 1) else Set.Ioi (a : ℝ)

theorem hahnInterval_def (k a : ℕ) :
    hahnInterval k a =
      if a + 1 < k then Set.Ioo (a : ℝ) ((a : ℝ) + 1) else Set.Ioi (a : ℝ) := by
  rfl

theorem hahnInterval_gt {k a : ℕ} {x : ℝ} (hx : x ∈ hahnInterval k a) : (a : ℝ) < x := by
  rw [hahnInterval_def] at hx
  split_ifs at hx with h
  · exact hx.1
  · exact hx

theorem hahnInterval_not_isInitNat {k a : ℕ} (ha : a ∈ Finset.range k) {x : ℝ}
    (hx : x ∈ hahnInterval k a) : ¬ IsInitNat ℝ k x := by
  intro hinit
  rcases isInitNat_real.mp hinit with ⟨n, hnk, rfl⟩
  rw [hahnInterval_def] at hx
  split_ifs at hx with h
  · have h1 : a < n := Nat.cast_lt.mp hx.1
    have h2 : n < a + 1 := by exact_mod_cast hx.2
    omega
  · have hak : a < k := Finset.mem_range.mp ha
    have ha_eq : a + 1 = k := by omega
    have h1 : a < n := Nat.cast_lt.mp hx
    omega

theorem iUnion_hahnInterval_eq (k : ℕ) (hk : 0 < k) :
    (⋃ a ∈ Finset.range k, hahnInterval k a) = { x : ℝ | 0 ≤ x ∧ ¬ IsInitNat ℝ k x } := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hx⟩
    have hlt := hahnInterval_gt hx
    refine ⟨le_trans (Nat.cast_nonneg a) hlt.le,
      hahnInterval_not_isInitNat (Finset.mem_range.mpr ha) hx⟩
  · rintro ⟨hx0, hni⟩
    by_cases hlt : x < k
    · set a := Nat.floor x
      have ha_le : (a : ℝ) ≤ x := Nat.floor_le hx0
      have hxa : x < (a : ℝ) + 1 := Nat.lt_floor_add_one x
      have hak : a < k := by
        by_contra hge
        have hka : (k : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
        linarith
      have hax : (a : ℝ) < x := lt_of_le_of_ne ha_le fun hEq ↦
        hni (isInitNat_real.mpr ⟨a, hak, hEq.symm⟩)
      refine ⟨a, hak, ?_⟩
      rw [hahnInterval_def]
      split_ifs with h
      · exact ⟨hax, hxa⟩
      · exact hax
    · have hge : (k : ℝ) ≤ x := not_lt.mp hlt
      refine ⟨k - 1, Nat.sub_lt hk Nat.one_pos, ?_⟩
      rw [hahnInterval_def]
      have hnot : ¬ (k - 1 + 1 < k) := by omega
      simp only [hnot, ↓reduceIte, Set.mem_Ioi]
      have hk1 : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (Nat.sub_lt hk Nat.one_pos)
      exact hk1.trans_le hge

theorem pairwiseDisjoint_hahnInterval (k : ℕ) :
    (Finset.range k : Set ℕ).PairwiseDisjoint (hahnInterval k) := by
  intro a ha b hb hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hlt' : a + 1 < k := by
      have := Finset.mem_range.mp hb
      omega
    rw [hahnInterval_def] at hxa
    simp only [hlt', ↓reduceIte, Set.mem_Ioo] at hxa
    have hbx := hahnInterval_gt hxb
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
    linarith
  · have hlt' : b + 1 < k := by
      have := Finset.mem_range.mp ha
      omega
    rw [hahnInterval_def] at hxb
    simp only [hlt', ↓reduceIte, Set.mem_Ioo] at hxb
    have hax := hahnInterval_gt hxa
    have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ a)
    linarith

/-- Repaired `prop:discs_Hahn` (`GLV.tex:1174-1187`): for `a ∈ [k - 1]`, `∅ ≠ R ⊆ [a]`, and
`lam ∈ I_a`, `R ∪ {lam} ∈ HSol_k(P)` iff `(P, lam) ∈ V(Δ_{S,R})`. -/
theorem pairToBoolHahn_coe_mem_hahnElemSolSet_iff {S : SupportSet} (P : S.monomials → ℤ)
    {a : ℕ} (ha : a ∈ Finset.range S.k) {R : Finset ℕ} (hRa : R ⊆ Finset.range (a + 1))
    {lam : ℝ} (hlam : lam ∈ hahnInterval S.k a) :
    pairToBoolHahn ℝ R (WithTop.some lam) ∈ hahnElemSolSet P ↔
      (P, (lam : WithTop ℝ)) ∈ discBendSet S R := by
  have hak : a < S.k := Finset.mem_range.mp ha
  have hRk : R ⊆ Finset.range S.k :=
    fun n hn ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hRa hn)) hak)
  have hni : ¬ IsInitNat ℝ S.k lam := hahnInterval_not_isInitNat ha hlam
  have hgt := hahnInterval_gt hlam
  have hlt : ∀ n ∈ R, n • (1 : ℝ) < lam := fun n hn ↦ by
    simp only [nsmul_eq_mul, mul_one]
    have hle : (n : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp (hRa hn))
    exact hle.trans_lt hgt
  have hpi : piK S.k (pairToBoolHahn ℝ R (WithTop.some lam)) =
      pairToBoolHahn ℝ R (WithTop.some lam) :=
    piK_pairToBoolHahn_coe hRk hni hlt
  have h0 : pairToBoolHahn ℝ R (WithTop.some lam) ≠ 0 := by
    intro h0
    have hsup := congrArg HahnSeries.support h0
    rw [support_pairToBoolHahn_coe, support_zero] at hsup
    exact (Set.insert_nonempty _ _).ne_empty hsup
  rw [hahnElemSolSet, mem_elemSolSet_iff_discBendSet zero_lt_one shift_real_exists
    (AddMonoidHom.id ℝ) rfl hpi h0,
    initFinset_pairToBoolHahn_coe zero_lt_one hRk hni,
    orderTop_tailSeries_pairToBoolHahn_coe hRk hni]
  have hid : WithTop.map (AddMonoidHom.id ℝ) (lam : WithTop ℝ) = (lam : WithTop ℝ) := rfl
  rw [hid]

/-- Branch locus `Z_{R,a} = { P ∈ ℤ_S | (V(Δ_{S,R})|_{P} ∩ I_a).Infinite }` (`thm:H(P)_finite`,
using repaired `Δ_{S,R}`). -/
def hahnBranchLocus (S : SupportSet) (a : ℕ) (R : Finset ℕ) : Set (S.monomials → ℤ) :=
  { P | ({ lam ∈ hahnInterval S.k a | (P, (lam : WithTop ℝ)) ∈ discBendSet S R }).Infinite }

@[simp]
theorem mem_hahnBranchLocus_iff {S : SupportSet} {a : ℕ} {R : Finset ℕ} {P : S.monomials → ℤ} :
    P ∈ hahnBranchLocus S a R ↔
      ({ lam ∈ hahnInterval S.k a | (P, (lam : WithTop ℝ)) ∈ discBendSet S R }).Infinite :=
  Iff.rfl

/-- Every `P ∈ Z_{R,a}` lies in the finite union of codimension-1 affine hyperplanes where two
distinct monomials `M₁ ≠ M₂` in `S` have equal slope `d(M₁, R) = d(M₂, R)` and matching constant
term `P M₁ + c(M₁, R) = P M₂ + c(M₂, R)` (`thm:H(P)_finite`). -/
theorem hahnBranchLocus_subset_hyperplane_union {S : SupportSet} (a : ℕ) (R : Finset ℕ)
    {P : S.monomials → ℤ} (hP : P ∈ hahnBranchLocus S a R) :
    ∃ M₁ M₂ : S.monomials, M₁ ≠ M₂ ∧ slopePart M₁.1 R = slopePart M₂.1 R ∧
      P M₁ - P M₂ = constPart M₂.1 R - constPart M₁.1 R := by
  let pairs := (S.monomials.attach ×ˢ S.monomials.attach).filter fun p : S.monomials × S.monomials ↦
    p.1 ≠ p.2 ∧ slopePart p.1.1 R ≠ slopePart p.2.1 R
  let cross : S.monomials × S.monomials → ℝ := fun p ↦
    (((P p.2 + constPart p.2.1 R : ℤ) : ℝ) - ((P p.1 + constPart p.1.1 R : ℤ) : ℝ)) /
      ((slopePart p.1.1 R : ℝ) - (slopePart p.2.1 R : ℝ))
  let bad : Set ℝ := (Finset.finite_toSet pairs).toFinset.image cross
  have hbad_fin : bad.Finite := Finset.finite_toSet _
  obtain ⟨lam, ⟨_, hbend⟩, hnot_bad⟩ := (hP.sdiff hbad_fin).nonempty
  rw [mem_discBendSet_iff, isBendPoint_iff] at hbend
  rcases hbend with ⟨_, M₁, _, M₂, _, hM12, hfm₁, hfm₂⟩
  have hEq : discEval S R P (lam : WithTop ℝ) M₁ = discEval S R P (lam : WithTop ℝ) M₂ :=
    hfm₁.trans hfm₂.symm
  rw [discEval_apply, discEval_apply, evalAt_coe, evalAt_coe, ← WithTop.coe_add,
    ← WithTop.coe_add, WithTop.coe_eq_coe] at hEq
  have hsl : slopePart M₁.1 R = slopePart M₂.1 R := by
    by_contra hsl_ne
    have hmem_p : (M₁, M₂) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_attach _ _⟩, hM12, hsl_ne⟩
    have hden_ne : (slopePart M₁.1 R : ℝ) - (slopePart M₂.1 R : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hsl_ne)
    have hlam_eq : cross (M₁, M₂) = lam := by
      simp only [cross]; rw [div_eq_iff hden_ne]; push_cast at hEq ⊢; linarith
    exact hnot_bad (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(M₁, M₂), (Finset.finite_toSet pairs).mem_toFinset.mpr hmem_p, hlam_eq⟩))
  have hconst_r : (P M₁ : ℝ) + (constPart M₁.1 R : ℝ) =
      (P M₂ : ℝ) + (constPart M₂.1 R : ℝ) := by
    rw [hsl] at hEq; linarith
  have hconst : P M₁ + constPart M₁.1 R = P M₂ + constPart M₂.1 R :=
    Int.cast_injective (by push_cast; exact hconst_r)
  exact ⟨M₁, M₂, hM12, hsl, by omega⟩

/-- Each coordinate-difference hyperplane `{ f : S.monomials → ℝ | f M₁ - f M₂ = 0 }` (`M₁ ≠ M₂`)
has dimension `#S - 1` (`GLV.tex:1196`). -/
theorem hyperplane_real_codim_one {S : SupportSet} {M₁ M₂ : S.monomials} (hM12 : M₁ ≠ M₂) :
    Module.finrank ℝ (LinearMap.ker
        (LinearMap.proj (R := ℝ) (φ := fun _ : S.monomials ↦ ℝ) M₁ -
          LinearMap.proj (R := ℝ) (φ := fun _ : S.monomials ↦ ℝ) M₂)) + 1 =
      Fintype.card S.monomials := by
  let L : (S.monomials → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : S.monomials ↦ ℝ) M₁ -
      LinearMap.proj (R := ℝ) (φ := fun _ : S.monomials ↦ ℝ) M₂
  have hsurj : Function.Surjective L := fun r ↦ by
    refine ⟨Function.update (0 : S.monomials → ℝ) M₁ r, ?_⟩
    change Function.update (0 : S.monomials → ℝ) M₁ r M₁ -
      Function.update (0 : S.monomials → ℝ) M₁ r M₂ = r
    rw [Function.update_self, Function.update_of_ne hM12.symm, Pi.zero_apply, sub_zero]
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hq : Module.finrank ℝ ((S.monomials → ℝ) ⧸ LinearMap.ker L) = 1 := by
    rw [(LinearMap.quotKerEquivRange L).finrank_eq, hrange, finrank_top, Module.finrank_self]
  have hrk := Submodule.finrank_quotient_add_finrank (LinearMap.ker L)
  rw [hq, Module.finrank_pi, add_comm] at hrk
  exact hrk

/-- For `a = k - 1`, `Y_R^{asymp} ⊆ Z_{R, k - 1}` (`GLV.tex:1216`). -/
theorem asympInitDiscLocus_subset_hahnBranchLocus_last {S : SupportSet} {R : Finset ℕ}
    (hRk : R ⊆ Finset.range S.k) :
    asympInitDiscLocus S R ⊆ hahnBranchLocus S (S.k - 1) R := by
  intro P hPR
  rw [mem_hahnBranchLocus_iff]
  obtain ⟨Q, hQ⟩ := (mem_asympInitDiscLocus_iff_eventually_sol P hRk).2.mp hPR
  let M : ℕ := max S.k Q
  have hsub : (Nat.cast '' Set.Ici M : Set ℝ) ⊆
      { lam ∈ hahnInterval S.k (S.k - 1) | (P, (lam : WithTop ℝ)) ∈ discBendSet S R } := by
    rintro _ ⟨q, hq, rfl⟩
    have hq_ge : M ≤ q := hq
    have hqk : S.k ≤ q := (le_max_left S.k Q).trans hq_ge
    have hqQ : Q ≤ q := (le_max_right S.k Q).trans hq_ge
    have hsol := hQ q hqQ
    rw [pairToBoolHahn_coe_mem_natElemSolSet_iff P hRk hqk] at hsol
    refine ⟨?_, hsol⟩
    rw [hahnInterval_def]
    have hnot : ¬ (S.k - 1 + 1 < S.k) := by have := S.hk; omega
    simp only [hnot, ↓reduceIte, Set.mem_Ioi]
    exact Nat.cast_lt.mpr (by have := S.hk; omega)
  exact ((Set.Ici_infinite M).image Nat.cast_injective.injOn).mono hsub

/-- For `a = k - 1`, `Y_R ⊆ Z_{R, k - 1}` (`GLV.tex:1216`). -/
theorem discInfBendLocus_subset_hahnBranchLocus_last {S : SupportSet} {R : Finset ℕ}
    (hRk : R ⊆ Finset.range S.k) :
    discInfBendLocus S R ⊆ hahnBranchLocus S (S.k - 1) R :=
  (discInfBendLocus_subset_asympInitDiscLocus S R).trans
    (asympInitDiscLocus_subset_hahnBranchLocus_last hRk)

/-- Repaired `Y_H(S) = ⋃_{a ∈ [k - 1]} ⋃_{∅ ≠ R ⊆ [a]} Z_{R,a}` (union replacing `⋂` at
`GLV.tex:1197`). -/
def hahnInitSingLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  ⋃ a ∈ Finset.range S.k, ⋃ R ∈ nonemptyInitSubsets (a + 1), hahnBranchLocus S a R

@[simp]
theorem mem_hahnInitSingLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ hahnInitSingLocus S ↔
      ∃ a ∈ Finset.range S.k, ∃ R ∈ nonemptyInitSubsets (a + 1), P ∈ hahnBranchLocus S a R := by
  simp only [hahnInitSingLocus, Set.mem_iUnion, exists_prop]

theorem asympInitSingLocus_subset_hahnInitSingLocus (S : SupportSet) :
    asympInitSingLocus S ⊆ hahnInitSingLocus S := by
  intro P hP
  obtain ⟨R, hR, hPR⟩ := mem_asympInitSingLocus_iff.mp hP
  have hRk := (mem_nonemptyInitSubsets_iff.mp hR).1
  have hR_last : R ∈ nonemptyInitSubsets (S.k - 1 + 1) := by
    have : S.k - 1 + 1 = S.k := Nat.sub_add_cancel S.hk
    rwa [this]
  exact mem_hahnInitSingLocus_iff.mpr ⟨S.k - 1, Finset.mem_range.mpr (Nat.sub_lt S.hk Nat.one_pos),
    R, hR_last, asympInitDiscLocus_subset_hahnBranchLocus_last hRk hPR⟩

theorem singInitLocus_subset_hahnInitSingLocus (S : SupportSet) :
    singInitLocus S ⊆ hahnInitSingLocus S :=
  (singInitLocus_subset_asympInitSingLocus S).trans (asympInitSingLocus_subset_hahnInitSingLocus S)

/-- Characterization of having no Hahn solution supported inside `[k - 1]`. -/
theorem no_init_hahnSol_iff_notMem_singInitLocus {S : SupportSet} (P : S.monomials → ℤ) :
    (∀ φ ∈ hahnSolSet P, ¬ (φ.support ⊆ (fun n : ℕ ↦ (n : ℝ)) '' Set.Iio S.k)) ↔
      P ∉ singInitLocus S := by
  have htop_iff : ∀ {R : Finset ℕ}, R ∈ nonemptyInitSubsets S.k →
      (pairToBoolHahn ℝ R ⊤ ∈ hahnSolSet P ↔ P ∈ discInfBendLocus S R) := by
    intro R hR
    have hRk := (mem_nonemptyInitSubsets_iff.mp hR).1
    have hRne := (mem_nonemptyInitSubsets_iff.mp hR).2
    have hpi : piK S.k (pairToBoolHahn ℝ R ⊤) = pairToBoolHahn ℝ R ⊤ :=
      piK_pairToBoolHahn_top hRk
    have h0 : pairToBoolHahn ℝ R ⊤ ≠ 0 := by
      intro h0
      have hsup := congrArg HahnSeries.support h0
      rw [support_pairToBoolHahn_top, support_zero] at hsup
      obtain ⟨n, hn⟩ := hRne
      have : (n : ℝ) ∈ (∅ : Set ℝ) := hsup ▸ ⟨n, hn, by simp⟩
      exact this
    have hmem_iff : pairToBoolHahn ℝ R ⊤ ∈ hahnElemSolSet P ↔
        pairToBoolHahn ℝ R ⊤ ∈ hahnSolSet P := by
      rw [mem_hahnElemSolSet_iff, and_iff_left hpi]
    rw [← hmem_iff, hahnElemSolSet, mem_elemSolSet_iff_discBendSet zero_lt_one shift_real_exists
      (AddMonoidHom.id ℝ) rfl hpi h0,
      initFinset_pairToBoolHahn_top zero_lt_one hRk, tailSeries_pairToBoolHahn_top hRk,
      orderTop_zero, WithTop.map_top, mem_discBendSet_iff, mem_discInfBendLocus_iff]
  constructor
  · intro hnone hsing
    obtain ⟨R, hR, hPR⟩ := mem_singInitLocus_iff.mp hsing
    apply hnone _ ((htop_iff hR).mpr hPR)
    rw [support_pairToBoolHahn_top]
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, Finset.mem_range.mp ((mem_nonemptyInitSubsets_iff.mp hR).1 hn), by simp⟩
  · intro hnot φ hφ hsub
    have h0 : φ ≠ 0 := fun h ↦ zero_notMem_tropSolSet _ P (h ▸ mem_hahnSolSet_iff.mp hφ)
    set R := initFinset S.k φ
    have hRk : R ⊆ Finset.range S.k := fun n hn ↦ Finset.mem_range.mpr (mem_initFinset_iff.mp hn).1
    have hRne : R.Nonempty := by
      obtain ⟨r, hr⟩ := support_nonempty_iff.mpr h0
      obtain ⟨n, hnk, rfl⟩ := hsub hr
      exact ⟨n, mem_initFinset_iff.mpr ⟨hnk, by simpa using hr⟩⟩
    have hR : R ∈ nonemptyInitSubsets S.k := mem_nonemptyInitSubsets_iff.mpr ⟨hRk, hRne⟩
    have hEq : pairToBoolHahn ℝ R ⊤ = φ := by
      apply boolHahn_ext_of_support
      rw [support_pairToBoolHahn_top]
      ext r; simp only [Set.mem_image, Finset.mem_coe, nsmul_eq_mul, mul_one]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hm' := (mem_initFinset_iff.mp hm).2
        simpa [nsmul_eq_mul, mul_one] using hm'
      · intro hr
        obtain ⟨n, hnk, rfl⟩ := hsub hr
        exact ⟨n, mem_initFinset_iff.mpr ⟨hnk, by simpa [nsmul_eq_mul, mul_one] using hr⟩, rfl⟩
    exact hnot (mem_singInitLocus_iff.mpr ⟨R, hR, (htop_iff hR).mp (hEq ▸ hφ)⟩)

/-- Decomposition of `HSol_k(P, [k - 1])` (`GLV.tex:1211`). -/
private lemma hahnElemSolSet_init_eq {S : SupportSet} (P : S.monomials → ℤ) :
    elemInitPart ℝ S.k (hahnElemSolSet P) =
      ((nonemptyInitSubsets S.k : Set (Finset ℕ)).image fun R ↦ pairToBoolHahn ℝ R ⊤) ∩
        hahnElemSolSet P ∪
      ⋃ a ∈ Finset.range S.k, ⋃ R ∈ nonemptyInitSubsets (a + 1),
        (fun lam : ℝ ↦ pairToBoolHahn ℝ R (WithTop.some lam)) ''
          { lam ∈ hahnInterval S.k a | (P, (lam : WithTop ℝ)) ∈ discBendSet S R } := by
  ext φ; rw [mem_elemInitPart_iff_ne_zero]; constructor
  · rintro ⟨hφ, h0, hinit⟩
    have hpi : piK S.k φ = φ := (mem_hahnElemSolSet_iff.mp hφ).2
    by_cases htail0 : tailSeries S.k φ = 0
    · left
      set R := initFinset S.k φ
      have hRk : R ⊆ Finset.range S.k :=
        fun n hn ↦ Finset.mem_range.mpr (mem_initFinset_iff.mp hn).1
      have hRne : R.Nonempty := by
        rcases isInitNat_real.mp hinit with ⟨n, hnk, hord⟩
        have hm : (n : ℝ) ∈ φ.support :=
          hord ▸ (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
        exact ⟨n, mem_initFinset_iff.mpr ⟨hnk, by simpa using hm⟩⟩
      have hR : R ∈ nonemptyInitSubsets S.k := mem_nonemptyInitSubsets_iff.mpr ⟨hRk, hRne⟩
      have hEq : pairToBoolHahn ℝ R ⊤ = φ := by
        apply boolHahn_ext_of_support
        rw [support_pairToBoolHahn_top]
        ext r; simp only [Set.mem_image, Finset.mem_coe, nsmul_eq_mul, mul_one]
        constructor
        · rintro ⟨m, hm, rfl⟩
          have hm' := (mem_initFinset_iff.mp hm).2
          simpa [nsmul_eq_mul, mul_one] using hm'
        · intro hr
          have hinit_r : IsInitNat ℝ S.k r := by
            by_contra hni
            have hmem_t : r ∈ (tailSeries S.k φ).support := by
              rw [support_tailSeries]; exact ⟨hr, hni⟩
            rw [htail0, support_zero] at hmem_t; exact hmem_t
          rcases isInitNat_real.mp hinit_r with ⟨n, hnk, rfl⟩
          exact ⟨n, mem_initFinset_iff.mpr ⟨hnk, by simpa using hr⟩, rfl⟩
      exact ⟨⟨R, hR, hEq⟩, hφ⟩
    · right
      have hpack := piK_hahn_tail_nonempty_eq h0 hinit htail0
      rcases hpack with ⟨hlam_ni, hlam_nonneg, hR_mem, hR_lt, hEq_pi, _⟩
      set lam := (tailSeries S.k φ).order
      set R := initFinset S.k (piK S.k φ)
      have hlam_mem : lam ∈ (⋃ a ∈ Finset.range S.k, hahnInterval S.k a) := by
        rw [iUnion_hahnInterval_eq S.k S.hk]
        exact ⟨hlam_nonneg, hlam_ni⟩
      obtain ⟨a, ha, hlam_a⟩ := Set.mem_iUnion₂.mp hlam_mem
      have hak : a < S.k := Finset.mem_range.mp ha
      have hR_a : R ∈ nonemptyInitSubsets (a + 1) := by
        obtain ⟨hRk, hRne⟩ := mem_nonemptyInitSubsets_iff.mp hR_mem
        refine mem_nonemptyInitSubsets_iff.mpr ⟨fun n hn ↦ Finset.mem_range.mpr ?_, hRne⟩
        by_cases hlt : a + 1 < S.k
        · rw [hahnInterval_def] at hlam_a
          simp only [hlt, ↓reduceIte, Set.mem_Ioo] at hlam_a
          have hnl := (hR_lt n hn).trans hlam_a.2
          have hna : n < a + 1 := by exact_mod_cast hnl
          exact hna
        · have hnk := Finset.mem_range.mp (hRk hn)
          omega
      have hEq_φ : pairToBoolHahn ℝ R (WithTop.some lam) = φ := (hEq_pi.symm.trans hpi)
      have hbend : (P, (lam : WithTop ℝ)) ∈ discBendSet S R :=
        (pairToBoolHahn_coe_mem_hahnElemSolSet_iff P ha (mem_nonemptyInitSubsets_iff.mp hR_a).1
          hlam_a).mp (hEq_φ ▸ hφ)
      refine Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion₂.mpr ⟨R, hR_a, lam, ⟨hlam_a, hbend⟩, hEq_φ⟩⟩
  · rintro (⟨⟨R, hR, rfl⟩, hφ⟩ | h)
    · obtain ⟨hRk, hRne⟩ := mem_nonemptyInitSubsets_iff.mp hR
      have h0 : pairToBoolHahn ℝ R ⊤ ≠ 0 := by
        intro h0
        have hsup := congrArg HahnSeries.support h0
        rw [support_pairToBoolHahn_top, support_zero] at hsup
        obtain ⟨n, hn⟩ := hRne
        have : (n : ℝ) ∈ (∅ : Set ℝ) := hsup ▸ ⟨n, hn, by simp⟩
        exact this
      refine ⟨hφ, h0, ?_⟩
      have hm := (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
      rw [support_pairToBoolHahn_top] at hm
      rcases hm with ⟨n, hn, hEq⟩
      exact isInitNat_real.mpr ⟨n, Finset.mem_range.mp (hRk hn), by simpa using hEq.symm⟩
    · obtain ⟨a, ha, hrest⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨R, hR, lam, ⟨hlam_a, hbend⟩, rfl⟩ := Set.mem_iUnion₂.mp hrest
      have hRa := (mem_nonemptyInitSubsets_iff.mp hR).1
      have hRne := (mem_nonemptyInitSubsets_iff.mp hR).2
      have hsol := (pairToBoolHahn_coe_mem_hahnElemSolSet_iff P ha hRa hlam_a).mpr hbend
      have h0 : pairToBoolHahn ℝ R (WithTop.some lam) ≠ 0 := by
        intro h0
        have hsup := congrArg HahnSeries.support h0
        rw [support_pairToBoolHahn_coe, support_zero] at hsup
        exact (Set.insert_nonempty _ _).ne_empty hsup
      refine ⟨hsol, h0, ?_⟩
      obtain ⟨r, hr⟩ := hRne
      have hle : (pairToBoolHahn ℝ R (WithTop.some lam)).order ≤ (r : ℝ) :=
        HahnSeries.order_le_of_coeff_ne_zero ((mem_support _ _).mp (by
          rw [support_pairToBoolHahn_coe]; right; exact ⟨r, Finset.mem_coe.mpr hr, by simp⟩))
      have hsupp_mem : (pairToBoolHahn ℝ R (WithTop.some lam)).order ∈
          (pairToBoolHahn ℝ R (WithTop.some lam)).support :=
        (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0)
      rw [support_pairToBoolHahn_coe] at hsupp_mem
      rcases hsupp_mem with hlam_eq | ⟨n, hn, hEq⟩
      · have hgt := hahnInterval_gt hlam_a
        have hra : (r : ℝ) ≤ (a : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp (hRa hr))
        linarith
      · have hak : a < S.k := Finset.mem_range.mp ha
        have hna : n < a + 1 := Finset.mem_range.mp (hRa (Finset.mem_coe.mp hn))
        exact isInitNat_real.mpr ⟨n, by omega, by simpa using hEq.symm⟩

/-- Repaired `thm:H(P)_finite` (`GLV.tex:1194-1214`):
`#HSol_k(P, [k - 1]) < ∞` iff `P ∉ Y_H(S)`. -/
theorem finite_hahnElemSolSet_init_iff {S : SupportSet} (P : S.monomials → ℤ) :
    (elemInitPart ℝ S.k (hahnElemSolSet P)).Finite ↔ P ∉ hahnInitSingLocus S := by
  rw [hahnElemSolSet_init_eq]
  have htop_fin : (((nonemptyInitSubsets S.k : Set (Finset ℕ)).image
      fun R ↦ pairToBoolHahn ℝ R ⊤) ∩ hahnElemSolSet P).Finite :=
    ((Finset.finite_toSet _).image _).inter_of_left _
  constructor
  · intro hfin hYH
    obtain ⟨a, ha, R, hR, hPR⟩ := mem_hahnInitSingLocus_iff.mp hYH
    have hsub : (fun lam : ℝ ↦ pairToBoolHahn ℝ R (WithTop.some lam)) ''
        { lam ∈ hahnInterval S.k a | (P, (lam : WithTop ℝ)) ∈ discBendSet S R } ⊆
        ((nonemptyInitSubsets S.k : Set (Finset ℕ)).image fun R ↦ pairToBoolHahn ℝ R ⊤) ∩
          hahnElemSolSet P ∪
        ⋃ a' ∈ Finset.range S.k, ⋃ R' ∈ nonemptyInitSubsets (a' + 1),
          (fun lam : ℝ ↦ pairToBoolHahn ℝ R' (WithTop.some lam)) ''
            { lam ∈ hahnInterval S.k a' | (P, (lam : WithTop ℝ)) ∈ discBendSet S R' } := by
      intro x hx; right
      exact Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion₂.mpr ⟨R, hR, hx⟩⟩
    have himg_fin : ((fun lam : ℝ ↦ pairToBoolHahn ℝ R (WithTop.some lam)) ''
        { lam ∈ hahnInterval S.k a | (P, (lam : WithTop ℝ)) ∈ discBendSet S R }).Finite :=
      hfin.subset hsub
    have hRa := (mem_nonemptyInitSubsets_iff.mp hR).1
    have hak : a < S.k := Finset.mem_range.mp ha
    have hRk : R ⊆ Finset.range S.k :=
      fun n hn ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hRa hn)) hak)
    have hinj : Set.InjOn (fun lam : ℝ ↦ pairToBoolHahn ℝ R (WithTop.some lam))
        { lam ∈ hahnInterval S.k a | (P, (lam : WithTop ℝ)) ∈ discBendSet S R } := by
      intro l₁ hl₁ l₂ hl₂ hEq
      have hsup := congrArg (tailSeries S.k) hEq
      have hord := congrArg HahnSeries.orderTop hsup
      dsimp only at hord
      rw [orderTop_tailSeries_pairToBoolHahn_coe hRk (hahnInterval_not_isInitNat ha hl₁.1),
        orderTop_tailSeries_pairToBoolHahn_coe hRk (hahnInterval_not_isInitNat ha hl₂.1),
        WithTop.coe_eq_coe] at hord
      exact hord
    exact (mem_hahnBranchLocus_iff.mp hPR) (himg_fin.of_finite_image hinj)
  · intro hnot
    refine htop_fin.union ((Finset.finite_toSet (Finset.range S.k)).biUnion fun a ha ↦
      (Finset.finite_toSet (nonemptyInitSubsets (a + 1))).biUnion fun R hR ↦ ?_)
    have hPR : P ∉ hahnBranchLocus S a R :=
      fun h ↦ hnot (mem_hahnInitSingLocus_iff.mpr ⟨a, ha, R, hR, h⟩)
    rw [mem_hahnBranchLocus_iff, Set.not_infinite] at hPR
    exact hPR.image _

end HahnDiscriminantsAndFiniteness

/-! ### 3. Tail equivalence, homogeneous `prop:Shom`, and general Hahn regularity -/

section HahnRegularity

/-- Equality `HSol_k(P, [k - 1]^c) = μ(HSol(P), [k - 1]^c)` (`GLV.tex:1228, 1452`). -/
theorem hahnElemSolSet_tail_eq_minSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    elemTailPart ℝ S.k (hahnElemSolSet P) = elemTailPart ℝ S.k (minSolSet (hahnSolSet P)) := by
  ext φ; rw [mem_elemTailPart_iff_ne_zero, mem_elemTailPart_iff_ne_zero]; constructor
  · rintro ⟨hφ, h0_or_ni⟩
    have h0 : φ ≠ 0 := fun h ↦
      zero_notMem_tropSolSet _ P (h ▸ mem_hahnSolSet_iff.mp (mem_hahnElemSolSet_iff.mp hφ).1)
    have hni : ¬ IsInitNat ℝ S.k φ.order := h0_or_ni.resolve_left h0
    have hsing : φ = HahnSeries.single φ.order 1 :=
      (mem_hahnElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
    refine ⟨mem_minSolSet_iff.mpr ⟨(mem_hahnElemSolSet_iff.mp hφ).1, fun ψ hψ hsub ↦ ?_⟩,
      Or.inr hni⟩
    have hψ0 : ψ ≠ 0 := fun h ↦ zero_notMem_tropSolSet _ P (h ▸ mem_hahnSolSet_iff.mp hψ)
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
    have hφ' : φ ∈ minSolSet (tropSolSet (AddMonoidHom.id ℝ) P) :=
      mem_minSolSet_iff.mpr
        ⟨mem_hahnSolSet_iff.mp hφ.1, fun ψ hψ hs ↦ hφ.2 ψ (mem_hahnSolSet_iff.mpr hψ) hs⟩
    have hel := (mem_elemSolSet_iff _).mp
      (minSolSet_tropSolSet_subset_elemSolSet shift_real_exists _ P hφ')
    exact ⟨mem_hahnElemSolSet_iff.mpr ⟨mem_hahnSolSet_iff.mpr hel.1, hel.2⟩, h0_or_ni⟩

private lemma evalAt_empty_real_eq_realDeltaW (S : SupportSet) (P : S.monomials → ℤ)
    (lam : ℝ) (M : S.monomials) :
    discEval S ∅ P (lam : WithTop ℝ) M = realDeltaW S P (lam - (S.k : ℝ)) M := by
  have hrew : (lam : WithTop ℝ) =
      (((S.k : ℝ) + (lam - (S.k : ℝ)) : ℝ) : WithTop ℝ) := by
    congr 1; ring
  rw [hrew, discEval_apply, evalAt_empty_add, realDeltaW_apply]

private lemma single_real_mem_hahnElemSolSet_iff {S : SupportSet} (P : S.monomials → ℤ)
    {lam : ℝ} (hni : ¬ IsInitNat ℝ S.k lam) :
    HahnSeries.single lam (1 : BoolSemifield) ∈ hahnElemSolSet P ↔
      IsBendPoint S.monomials.attach (realDeltaW S P (lam - (S.k : ℝ))) := by
  have h0 : (HahnSeries.single lam (1 : BoolSemifield)) ≠ 0 := fun h ↦
    one_ne_zero (HahnSeries.single_eq_zero_iff.mp h)
  have hord : (HahnSeries.single lam (1 : BoolSemifield)).order = lam := order_single one_ne_zero
  have hni' : ¬ IsInitNat ℝ S.k (HahnSeries.single lam (1 : BoolSemifield)).order := by
    rwa [hord]
  have hpi : piK S.k (HahnSeries.single lam (1 : BoolSemifield)) = HahnSeries.single lam 1 := by
    have h := piK_of_not_isInitNat h0 hni'
    rwa [hord] at h
  rw [hahnElemSolSet, mem_elemSolSet_iff_discBendSet zero_lt_one shift_real_exists
    (AddMonoidHom.id ℝ) rfl hpi h0]
  have hinit0 : initFinset S.k (HahnSeries.single lam (1 : BoolSemifield)) = ∅ := by
    ext n; rw [mem_initFinset_iff, support_single_of_ne one_ne_zero, Set.mem_singleton_iff]
    simp only [Finset.notMem_empty, iff_false, nsmul_eq_mul, mul_one]
    rintro ⟨hnk, hn⟩
    exact hni (isInitNat_real.mpr ⟨n, hnk, hn.symm⟩)
  have htail0 : tailSeries S.k (HahnSeries.single lam (1 : BoolSemifield)) =
      HahnSeries.single lam 1 := by
    apply boolHahn_ext_of_support
    rw [support_tailSeries, support_single_of_ne one_ne_zero]
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hni⟩⟩
  rw [hinit0, htail0, HahnSeries.orderTop_single one_ne_zero, mem_discBendSet_iff]
  have hid : WithTop.map (AddMonoidHom.id ℝ) (lam : WithTop ℝ) = (lam : WithTop ℝ) := rfl
  rw [hid]
  have hfn : discEval S ∅ P (lam : WithTop ℝ) = realDeltaW S P (lam - (S.k : ℝ)) := by
    ext M; exact evalAt_empty_real_eq_realDeltaW S P lam M
  rw [hfn]

/-- Characterization of `¬ IsInitNat ℝ k (w + k)` as `w ∉ {-k, ..., -1}`. -/
theorem not_isInitNat_add_iff {k : ℕ} {w : ℝ} :
    ¬ IsInitNat ℝ k (w + (k : ℝ)) ↔ ∀ n < k, w ≠ (n : ℝ) - (k : ℝ) := by
  rw [isInitNat_real]
  constructor
  · intro h n hnk hEq
    exact h ⟨n, hnk, by linarith⟩
  · rintro h ⟨n, hnk, hEq⟩
    exact h n hnk (by linarith)

/-- Explicit bijection `HSol_k(P, [k - 1]^c) ≃ V(Δ_S|_P(w)) ∩ (ℝ \ {-k, ..., -1})` via
`lam ↦ lam - k` (`GLV.tex:1232`). -/
noncomputable def hahnTailEquiv {S : SupportSet} (P : S.monomials → ℤ) :
    ↥(elemTailPart ℝ S.k (hahnElemSolSet P)) ≃
      { w : ℝ | (∀ n < S.k, w ≠ (n : ℝ) - (S.k : ℝ)) ∧
        IsBendPoint S.monomials.attach (realDeltaW S P w) } where
  toFun φ :=
    ⟨φ.1.order - (S.k : ℝ), by
      obtain ⟨hφ, h0_or_ni⟩ := mem_elemTailPart_iff_ne_zero.mp φ.2
      have h0 : φ.1 ≠ 0 := fun h ↦
        zero_notMem_tropSolSet _ P (h ▸ mem_hahnSolSet_iff.mp (mem_hahnElemSolSet_iff.mp hφ).1)
      have hni : ¬ IsInitNat ℝ S.k φ.1.order := h0_or_ni.resolve_left h0
      have hsing : φ.1 = HahnSeries.single φ.1.order 1 :=
        (mem_hahnElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
      have hbend := (single_real_mem_hahnElemSolSet_iff P hni).mp (hsing ▸ hφ)
      refine ⟨not_isInitNat_add_iff.mp ?_, hbend⟩
      rwa [sub_add_cancel]⟩
  invFun w :=
    ⟨HahnSeries.single (w.1 + (S.k : ℝ)) 1, by
      have hni := not_isInitNat_add_iff.mpr w.2.1
      have hord : (HahnSeries.single (w.1 + (S.k : ℝ)) (1 : BoolSemifield)).order =
          w.1 + (S.k : ℝ) :=
        order_single one_ne_zero
      have hni' : ¬ IsInitNat ℝ S.k
          (HahnSeries.single (w.1 + (S.k : ℝ)) (1 : BoolSemifield)).order := by
        rwa [hord]
      refine mem_elemTailPart_iff_ne_zero.mpr
        ⟨(single_real_mem_hahnElemSolSet_iff P hni).mpr ?_, Or.inr hni'⟩
      have hsub : w.1 + (S.k : ℝ) - (S.k : ℝ) = w.1 := add_sub_cancel_right w.1 (S.k : ℝ)
      rw [hsub]; exact w.2.2⟩
  left_inv φ := by
    apply Subtype.ext
    dsimp only
    obtain ⟨hφ, h0_or_ni⟩ := mem_elemTailPart_iff_ne_zero.mp φ.2
    have h0 : φ.1 ≠ 0 := fun h ↦
      zero_notMem_tropSolSet _ P (h ▸ mem_hahnSolSet_iff.mp (mem_hahnElemSolSet_iff.mp hφ).1)
    have hni : ¬ IsInitNat ℝ S.k φ.1.order := h0_or_ni.resolve_left h0
    have hsing : φ.1 = HahnSeries.single φ.1.order 1 :=
      (mem_hahnElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
    rw [sub_add_cancel, ← hsing]
  right_inv w := by
    apply Subtype.ext; dsimp only; rw [order_single one_ne_zero, add_sub_cancel_right]

/-- Repaired homogeneous Hahn singularity locus `X_H(S) = Y_H(S) ∪ V(Δ_S)` (union replacing
`⋂` at `GLV.tex:1239`). -/
noncomputable def hahnHomSingLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  hahnInitSingLocus S ∪ homSingLocus S

@[simp]
theorem mem_hahnHomSingLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ hahnHomSingLocus S ↔ P ∈ hahnInitSingLocus S ∨ P ∈ homSingLocus S :=
  Iff.rfl

/-- Homogeneous Hahn regularity (`Def L1241`, repaired): `P ∉ X_H(S)`. -/
def SupportSet.IsHahnHomRegular {S : SupportSet} (P : S.monomials → ℤ) : Prop :=
  P ∉ hahnHomSingLocus S

theorem SupportSet.isHahnHomRegular_iff {S : SupportSet} {P : S.monomials → ℤ} :
    SupportSet.IsHahnHomRegular P ↔ P ∉ hahnHomSingLocus S :=
  Iff.rfl

private lemma realDeltaW_homogeneous_eq {S : SupportSet} (hS : S.IsHomogeneous)
    (P : S.monomials → ℤ) (w : ℝ) (M : S.monomials) :
    realDeltaW S P w M =
      discSliceHom S S.monomials Finset.Subset.rfl P M +
        (((S.minDeg : ℝ) * w : ℝ) : WithTop ℝ) := by
  have hEq : realDeltaW S P w M = natDeltaW S P w M := by rw [realDeltaW_apply, natDeltaW_apply]
  rw [hEq]
  exact natDeltaW_homogeneous_eq hS P w M

theorem hahnMinSolSetTail_homogeneous {S : SupportSet} (hS : S.IsHomogeneous)
    (P : S.monomials → ℤ) :
    (P ∉ homSingLocus S → elemTailPart ℝ S.k (minSolSet (hahnSolSet P)) = ∅) ∧
    (P ∈ homSingLocus S →
      elemTailPart ℝ S.k (minSolSet (hahnSolSet P)) =
        { φ | ∃ lam : ℝ, ¬ IsInitNat ℝ S.k lam ∧ φ = HahnSeries.single lam 1 }) := by
  have hbend_iff : ∀ w : ℝ,
      IsBendPoint S.monomials.attach (realDeltaW S P w) ↔ P ∈ homSingLocus S := by
    intro w
    have hinf_add : S.monomials.attach.inf (realDeltaW S P w) =
        S.monomials.attach.inf (discSliceHom S S.monomials Finset.Subset.rfl P) +
          (((S.minDeg : ℝ) * w : ℝ) : WithTop ℝ) := by
      have hcongr : ∀ M ∈ S.monomials.attach,
          realDeltaW S P w M = natDeltaW S P w M := fun M _ ↦ by
        rw [realDeltaW_apply, natDeltaW_apply]
      rw [Finset.inf_congr rfl hcongr]
      exact natDeltaW_homogeneous_inf hS P w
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
      · rw [realDeltaW_homogeneous_eq hS P w x] at hfx
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfx
      · rw [realDeltaW_homogeneous_eq hS P w y] at hfy
        exact WithTop.add_right_cancel WithTop.coe_ne_top hfy
    · refine ⟨hne, x, hx, y, hy, hxy, ?_, ?_⟩
      · rw [realDeltaW_homogeneous_eq hS P w x, hfx]
      · rw [realDeltaW_homogeneous_eq hS P w y, hfy]
  have htail_iff : ∀ φ : HahnSeries ℝ BoolSemifield,
      φ ∈ elemTailPart ℝ S.k (minSolSet (hahnSolSet P)) ↔
        ∃ lam : ℝ, ¬ IsInitNat ℝ S.k lam ∧ φ = HahnSeries.single lam 1 ∧ P ∈ homSingLocus S := by
    intro φ
    rw [← hahnElemSolSet_tail_eq_minSolSet, mem_elemTailPart_iff_ne_zero]
    constructor
    · rintro ⟨hφ, h0_or_ni⟩
      have h0 : φ ≠ 0 := fun h ↦
        zero_notMem_tropSolSet _ P (h ▸ mem_hahnSolSet_iff.mp (mem_hahnElemSolSet_iff.mp hφ).1)
      have hni : ¬ IsInitNat ℝ S.k φ.order := h0_or_ni.resolve_left h0
      have hsing : φ = HahnSeries.single φ.order 1 :=
        (mem_hahnElemSolSet_iff.mp hφ).2.symm.trans (piK_of_not_isInitNat h0 hni)
      have hbend := (single_real_mem_hahnElemSolSet_iff P hni).mp (hsing ▸ hφ)
      exact ⟨φ.order, hni, hsing, (hbend_iff _).mp hbend⟩
    · rintro ⟨lam, hni, rfl, hmem⟩
      have hord : (HahnSeries.single lam (1 : BoolSemifield)).order = lam :=
        order_single one_ne_zero
      have hni' : ¬ IsInitNat ℝ S.k (HahnSeries.single lam (1 : BoolSemifield)).order := by
        rwa [hord]
      exact ⟨(single_real_mem_hahnElemSolSet_iff P hni).mpr ((hbend_iff _).mpr hmem),
        Or.inr hni'⟩
  constructor
  · intro hnot
    ext φ; simp only [Set.mem_empty_iff_false, iff_false, htail_iff]
    rintro ⟨_, _, _, hmem⟩; exact hnot hmem
  · intro hmem
    ext φ; simp only [Set.mem_ofPred_eq, htail_iff]
    exact ⟨fun ⟨lam, hl, hEq, _⟩ ↦ ⟨lam, hl, hEq⟩, fun ⟨lam, hl, hEq⟩ ↦ ⟨lam, hl, hEq, hmem⟩⟩

/-- Homogeneous Hahn regularity characterization (`prop:Shom`, `GLV.tex:1248-1262`):
for homogeneous `S`, `P` is Hahn regular iff `(HSol_k(P)).Finite` iff `(μ(HSol(P))).Finite`, and
in that case `μ(HSol(P)) = μ(P, [k - 1])` consists finitely of series `R ∪ {lam}` with `0 ≤ lam`,
`¬ IsInitNat ℝ S.k lam`, and `∅ ≠ R ⊆ [0, min(k - 1, ⌊lam⌋)]`. -/
theorem isHahnHomRegular_iff_structure {S : SupportSet} (hS : S.IsHomogeneous)
    (P : S.monomials → ℤ) :
    SupportSet.IsHahnHomRegular P ↔
      (minSolSet (hahnSolSet P)).Finite ∧
      minSolSet (hahnSolSet P) = elemInitPart ℝ S.k (minSolSet (hahnSolSet P)) ∧
      (∀ φ ∈ minSolSet (hahnSolSet P),
        ∃ lam : ℝ, 0 ≤ lam ∧ ¬ IsInitNat ℝ S.k lam ∧
          ∃ R ∈ nonemptyInitSubsets S.k, (∀ n ∈ R, (n : ℝ) < lam) ∧
            φ = pairToBoolHahn ℝ R (WithTop.some lam)) := by
  constructor
  · intro hreg
    have hnot : P ∉ hahnHomSingLocus S := hreg
    rw [mem_hahnHomSingLocus_iff, not_or] at hnot
    rcases hnot with ⟨hnot_YH, hnot_hom⟩
    have htail_empty := (hahnMinSolSetTail_homogeneous hS P).1 hnot_hom
    have hinit_eq : minSolSet (hahnSolSet P) = elemInitPart ℝ S.k (minSolSet (hahnSolSet P)) := by
      have hunion := elemInitPart_union_tail ℝ S.k (minSolSet (hahnSolSet P))
      rw [htail_empty, Set.union_empty] at hunion
      exact hunion.symm
    have hinit_fin : (elemInitPart ℝ S.k (minSolSet (hahnSolSet P))).Finite :=
      ((finite_hahnElemSolSet_init_iff P).mpr hnot_YH).subset fun φ hφ ↦
        mem_elemInitPart_iff.mpr
          ⟨minSolSet_hahnSolSet_subset_elemSolSet P (mem_elemInitPart_iff.mp hφ).1,
            (mem_elemInitPart_iff.mp hφ).2⟩
    refine ⟨hinit_eq ▸ hinit_fin, hinit_eq, fun φ hφ ↦ ?_⟩
    have hφ_el := minSolSet_hahnSolSet_subset_elemSolSet P hφ
    have hφ_init : IsInitNat ℝ S.k φ.order := by
      rw [hinit_eq] at hφ; exact (mem_elemInitPart_iff_ne_zero.mp hφ).2.2
    have hnot_sing : P ∉ singInitLocus S :=
      fun h ↦ hnot_YH (singInitLocus_subset_hahnInitSingLocus S h)
    by_cases htail0 : tailSeries S.k φ = 0
    · exfalso
      have hsub : φ.support ⊆ (fun n : ℕ ↦ (n : ℝ)) '' Set.Iio S.k := fun r hr ↦ by
        have hinit_r : IsInitNat ℝ S.k r := by
          by_contra hni
          have hmt : r ∈ (tailSeries S.k φ).support := by
            rw [support_tailSeries]; exact ⟨hr, hni⟩
          rw [htail0, support_zero] at hmt; exact hmt
        rcases isInitNat_real.mp hinit_r with ⟨n, hnk, rfl⟩
        exact ⟨n, hnk, rfl⟩
      exact (no_init_hahnSol_iff_notMem_singInitLocus P).mpr hnot_sing
        φ (minSolSet_subset _ hφ) hsub
    · have h0 : φ ≠ 0 := fun h ↦
        zero_notMem_tropSolSet _ P (h ▸ mem_hahnSolSet_iff.mp (minSolSet_subset _ hφ))
      have hpack := piK_hahn_tail_nonempty_eq h0 hφ_init htail0
      rcases hpack with ⟨hlam_ni, hlam_nonneg, hR_mem, hR_lt, hEq_pi, _⟩
      have hpi : piK S.k φ = φ := (mem_hahnElemSolSet_iff.mp hφ_el).2
      exact ⟨(tailSeries S.k φ).order, hlam_nonneg, hlam_ni,
        initFinset S.k (piK S.k φ), hR_mem, hR_lt, hpi.symm.trans hEq_pi⟩
  · rintro ⟨hmin_fin, hinit_eq, hform⟩
    rw [SupportSet.isHahnHomRegular_iff, mem_hahnHomSingLocus_iff, not_or]
    refine ⟨?_, ?_⟩
    · intro hYH
      obtain ⟨a, ha, R, hR, hPR⟩ := mem_hahnInitSingLocus_iff.mp hYH
      have hRa := (mem_nonemptyInitSubsets_iff.mp hR).1
      have hak : a < S.k := Finset.mem_range.mp ha
      have hRk : R ⊆ Finset.range S.k :=
        fun n hn ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hRa hn)) hak)
      let L : Set ℝ := { lam ∈ hahnInterval S.k a | (P, (lam : WithTop ℝ)) ∈ discBendSet S R }
      have hL_inf : L.Infinite := mem_hahnBranchLocus_iff.mp hPR
      have hex_min : ∀ lam ∈ L, ∃ ψ ∈ minSolSet (hahnSolSet P),
          ψ.support ⊆ (pairToBoolHahn ℝ R (WithTop.some lam)).support ∧
          lam ∈ ψ.support := by
        intro lam hlam
        have hsol : pairToBoolHahn ℝ R (WithTop.some lam) ∈ hahnSolSet P :=
          (mem_hahnElemSolSet_iff.mp
            ((pairToBoolHahn_coe_mem_hahnElemSolSet_iff P ha hRa hlam.1).mpr hlam.2)).1
        obtain ⟨ψ, hψ_min, hψ_sub⟩ :=
          exists_minimal_le_of_mem_tropSolSet shift_real_exists (AddMonoidHom.id ℝ)
            (mem_hahnSolSet_iff.mp hsol)
        have hψ_min' : ψ ∈ minSolSet (hahnSolSet P) := by
          rw [mem_minSolSet_iff] at hψ_min ⊢
          exact ⟨mem_hahnSolSet_iff.mpr hψ_min.1,
            fun η hη hs ↦ hψ_min.2 η (mem_hahnSolSet_iff.mp hη) hs⟩
        refine ⟨ψ, hψ_min', hψ_sub, ?_⟩
        by_contra hnlam
        have hψ_sub_R : ψ.support ⊆ (fun n : ℕ ↦ (n : ℝ)) '' (Finset.range S.k : Set ℕ) := by
          intro r hr
          have hr' := hψ_sub hr
          rw [support_pairToBoolHahn_coe] at hr'
          rcases hr' with rfl | ⟨n, hn, hEq⟩
          · exact absurd hr hnlam
          · simp only [nsmul_eq_mul, mul_one] at hEq
            exact ⟨n, hRk hn, hEq⟩
        obtain ⟨lam', _, hlam'_ni, R', _, _, hEqψ⟩ := hform ψ hψ_min'
        have hlam'_mem : lam' ∈ ψ.support := by
          rw [hEqψ, support_pairToBoolHahn_coe]; exact Or.inl rfl
        obtain ⟨n, hn, hEqn⟩ := hψ_sub_R hlam'_mem
        exact hlam'_ni (isInitNat_real.mpr ⟨n, Finset.mem_range.mp hn, hEqn.symm⟩)
      classical
      let f : ℝ → HahnSeries ℝ BoolSemifield := fun lam ↦
        if h : lam ∈ L then (hex_min lam h).choose else 0
      have himg_sub : f '' L ⊆ minSolSet (hahnSolSet P) := by
        rintro _ ⟨lam, hlam, rfl⟩
        dsimp only [f]; simp only [hlam, ↓reduceDIte]
        exact (hex_min lam hlam).choose_spec.1
      have hinj : Set.InjOn f L := by
        intro l₁ hl₁ l₂ hl₂ hEq
        dsimp only [f] at hEq
        simp only [hl₁, hl₂, ↓reduceDIte] at hEq
        have h1_mem := (hex_min l₁ hl₁).choose_spec.2.2
        have h2_sub := (hex_min l₂ hl₂).choose_spec.2.1
        rw [hEq] at h1_mem
        have hm := h2_sub h1_mem
        rw [support_pairToBoolHahn_coe] at hm
        rcases hm with hEq_l | ⟨n, hn, hEqn⟩
        · exact hEq_l
        · have hnk := Finset.mem_range.mp (hRk (Finset.mem_coe.mp hn))
          simp only [nsmul_eq_mul, mul_one] at hEqn
          exact absurd (isInitNat_real.mpr ⟨n, hnk, hEqn.symm⟩)
            (hahnInterval_not_isInitNat ha hl₁.1)
      exact (hL_inf.image hinj) (hmin_fin.subset himg_sub)
    · intro hhom
      have htail := (hahnMinSolSetTail_homogeneous hS P).2 hhom
      have hsub : elemTailPart ℝ S.k (minSolSet (hahnSolSet P)) ⊆ minSolSet (hahnSolSet P) :=
        fun _ h ↦ (mem_elemTailPart_iff.mp h).1
      have htail_empty : elemTailPart ℝ S.k (minSolSet (hahnSolSet P)) = ∅ := by
        ext φ; constructor
        · intro hφ
          have h1 : φ ∈ minSolSet (hahnSolSet P) := hsub hφ
          rw [hinit_eq] at h1
          exact False.elim ((mem_elemTailPart_iff.mp hφ).2 (mem_elemInitPart_iff.mp h1).2)
        · intro h; exact False.elim h
      rw [htail] at htail_empty
      have hbad : HahnSeries.single (S.k : ℝ) (1 : BoolSemifield) ∈ (∅ : Set _) := by
        rw [← htail_empty]
        refine ⟨S.k, ?_, rfl⟩
        intro hinit
        rcases isInitNat_real.mp hinit with ⟨n, hnk, hEq⟩
        have hn : S.k = n := Nat.cast_injective hEq
        omega
      exact hbad

/-- General Hahn regularity (`GLV.tex:1374`): `P ∉ Y_H(S)` and `#μ_ℝ(P, [k - 1]^c) < ∞`. -/
def SupportSet.IsHahnRegular {S : SupportSet} (P : S.monomials → ℤ) : Prop :=
  P ∉ hahnInitSingLocus S ∧ (elemTailPart ℝ S.k (minSolSet (hahnSolSet P))).Finite

theorem SupportSet.isHahnRegular_iff {S : SupportSet} {P : S.monomials → ℤ} :
    SupportSet.IsHahnRegular P ↔
      P ∉ hahnInitSingLocus S ∧ (elemTailPart ℝ S.k (minSolSet (hahnSolSet P))).Finite :=
  Iff.rfl

/-- Characterization of finiteness of `HSol_k(P)` and `μ(HSol(P))`:
`#HSol_k(P) < ∞ ↔ P.IsHahnRegular` (`GLV.tex:1374`, `thm:H(P)_finite`). -/
theorem finite_hahnElemSolSet_iff_isHahnRegular {S : SupportSet} (P : S.monomials → ℤ) :
    (hahnElemSolSet P).Finite ↔ SupportSet.IsHahnRegular P := by
  have hunion : hahnElemSolSet P =
      elemInitPart ℝ S.k (hahnElemSolSet P) ∪ elemTailPart ℝ S.k (hahnElemSolSet P) :=
    (elemInitPart_union_tail ℝ S.k (hahnElemSolSet P)).symm
  rw [SupportSet.isHahnRegular_iff, ← finite_hahnElemSolSet_init_iff P,
    ← hahnElemSolSet_tail_eq_minSolSet]
  conv_lhs => rw [hunion, Set.finite_union]

/-- Link with `PartitionSums.lean`'s repaired `Ω(S)`: if `P ∉ Y_H(S)` and `P ∉ Ω(S)`, then
`P` is Hahn regular, so `HSol_k(P)` and `μ(HSol(P))` are finite (`GLV.tex:1376-1382`). -/
theorem isHahnRegular_of_notMem_hahnInitSingLocus_notMem_omegaLocus {S : SupportSet}
    {P : S.monomials → ℤ} (hYH : P ∉ hahnInitSingLocus S) (hOm : P ∉ omegaLocus S) :
    SupportSet.IsHahnRegular P ∧ (hahnElemSolSet P).Finite ∧ (minSolSet (hahnSolSet P)).Finite := by
  have htail := (hahnTailElemSol_finite_of_notMem_omegaLocus P hOm).2
  have hset : elemTailPart ℝ S.k (minSolSet (hahnSolSet P)) =
      { φ | φ ∈ minSolSet (hahnSolSet P) ∧ ¬ IsInitNat ℝ S.k φ.order } := by
    ext φ; rw [mem_elemTailPart_iff_ne_zero]; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨hφ, h0_or_ni⟩
      have h0 : φ ≠ 0 := fun h ↦
        zero_notMem_tropSolSet _ P (h ▸ mem_hahnSolSet_iff.mp (minSolSet_subset _ hφ))
      exact ⟨hφ, h0_or_ni.resolve_left h0⟩
    · exact fun ⟨hφ, hni⟩ ↦ ⟨hφ, Or.inr hni⟩
  have hreg : SupportSet.IsHahnRegular P := ⟨hYH, hset ▸ htail⟩
  have hfin_el := (finite_hahnElemSolSet_iff_isHahnRegular P).mpr hreg
  exact ⟨hreg, hfin_el, hfin_el.subset (minSolSet_hahnSolSet_subset_elemSolSet P)⟩

/-- When `#deg(S) ≤ 2` (`GLV.tex:1272`), `μ(HSol(P), [k - 1]^c)` is finite iff
`P ∉ V(Δ_{S_min}) ∪ V(Δ_{S_max})`, because at most two distinct degree slopes can match at an
isolated real point unless equal-slope monomials tie at a minimal or maximal slope. -/
theorem hahnElemSolSet_tail_finite_iff_of_card_degSet_le_two {S : SupportSet}
    (hcard : S.degSet.card ≤ 2) (P : S.monomials → ℤ) :
    (elemTailPart ℝ S.k (minSolSet (hahnSolSet P))).Finite ↔
      P ∉ minDegSingLocus S ∧ P ∉ maxDegSingLocus S := by
  have hmin_sub_fin : P ∈ minDegSingLocus S →
      (elemTailPart ℝ S.k (minSolSet (hahnSolSet P))).Infinite := by
    intro hmin
    have hnat_inf := (natMinSolSetTail_infinite_iff P).mpr hmin
    have hsub : (fun φ : HahnSeries ℕ BoolSemifield ↦ intToRealBool (natToIntBool φ)) ''
        elemTailPart ℕ S.k (minSolSet (natSolSet P)) ⊆
        elemTailPart ℝ S.k (minSolSet (hahnSolSet P)) := by
      rintro _ ⟨φ, hφ, rfl⟩
      rw [← natElemSolSet_tail_eq_minSolSet] at hφ
      rw [← hahnElemSolSet_tail_eq_minSolSet, mem_elemTailPart_iff_ne_zero]
      obtain ⟨hφ_el, hφ_0_or_ni⟩ := mem_elemTailPart_iff_ne_zero.mp hφ
      have h1 : intToRealBool (natToIntBool φ) ∈ hahnElemSolSet P :=
        (intToRealBool_mem_hahnElemSolSet_iff P (natToIntBool φ)).mpr
          ((natToIntBool_mem_laurentElemSolSet_iff P φ).mpr hφ_el)
      have h0 : φ ≠ 0 := fun h ↦
        zero_notMem_tropSolSet _ P (h ▸ mem_natSolSet_iff.mp (mem_natElemSolSet_iff.mp hφ_el).1)
      have hφ_ni : ¬ IsInitNat ℕ S.k φ.order := hφ_0_or_ni.resolve_left h0
      refine ⟨h1, Or.inr fun hinit ↦ hφ_ni ?_⟩
      have h0' : intToRealBool (natToIntBool φ) ≠ 0 := fun h ↦
        h0 (natToIntBool_injective (intToRealBool_injective
          (h.trans (by simp))))
      have hord : (intToRealBool (natToIntBool φ)).order = (φ.order : ℝ) := by
        have ht : (intToRealBool (natToIntBool φ)).orderTop = ((φ.order : ℝ) : WithTop ℝ) := by
          rw [orderTop_intToRealBool, orderTop_natToIntBool,
            ← order_eq_orderTop_of_ne_zero h0, WithTop.map_coe, WithTop.map_coe]
          rfl
        exact WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero h0').trans ht)
      rw [hord, isInitNat_real] at hinit
      rcases hinit with ⟨n, hnk, hnEq⟩
      have hfn : φ.order = n := Nat.cast_injective hnEq
      exact isInitNat_nat.mpr (hfn ▸ hnk)
    have hinj : Function.Injective
        (fun φ : HahnSeries ℕ BoolSemifield ↦ intToRealBool (natToIntBool φ)) :=
      intToRealBool_injective.comp natToIntBool_injective
    exact (hnat_inf.image hinj.injOn).mono hsub
  have hmax_sub_fin : P ∈ maxDegSingLocus S →
      (elemTailPart ℝ S.k (minSolSet (hahnSolSet P))).Infinite := by
    intro hmax
    have hdiff_inf := (laurentElemSolSet_sdiff_nat_infinite_iff P).mpr hmax
    have hsub : (intToRealBool : HahnSeries ℤ BoolSemifield → HahnSeries ℝ BoolSemifield) ''
        (laurentElemSolSet P \ natToIntBool '' natElemSolSet P) ⊆
        elemTailPart ℝ S.k (minSolSet (hahnSolSet P)) := by
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨q, hq, rfl, hbend⟩ := mem_laurentElemSolSet_sdiff_nat_iff.mp hφ
      have hni_r : ¬ IsInitNat ℝ S.k (q : ℝ) := fun h ↦ by
        rcases isInitNat_real.mp h with ⟨n, _, hn⟩
        have hqn : q = n := Int.cast_injective (by simpa using hn)
        omega
      have hEq_r : intToRealBool (HahnSeries.single q (1 : BoolSemifield)) =
          HahnSeries.single (q : ℝ) 1 := by
        apply boolHahn_ext_of_support
        rw [support_intToRealBool, support_single_of_ne one_ne_zero,
          support_single_of_ne one_ne_zero]
        simp
      have hφ_el : HahnSeries.single q (1 : BoolSemifield) ∈ laurentElemSolSet P :=
        (mem_laurentElemSolSet_sdiff_nat_iff.mpr ⟨q, hq, rfl, hbend⟩).1
      have h_el_r : intToRealBool (HahnSeries.single q (1 : BoolSemifield)) ∈ hahnElemSolSet P :=
        (intToRealBool_mem_hahnElemSolSet_iff P _).mpr hφ_el
      rw [← hahnElemSolSet_tail_eq_minSolSet, mem_elemTailPart_iff_ne_zero]
      refine ⟨h_el_r, Or.inr ?_⟩
      rw [hEq_r, order_single one_ne_zero]
      exact hni_r
    exact (hdiff_inf.image intToRealBool_injective.injOn).mono hsub
  constructor
  · intro hfin
    exact ⟨fun hmin ↦ hmin_sub_fin hmin hfin, fun hmax ↦ hmax_sub_fin hmax hfin⟩
  · rintro ⟨hnot_min, hnot_max⟩
    have hdeg_mem : ∀ d ∈ S.degSet, d = S.minDeg ∨ d = S.maxDeg := by
      intro d hd
      have hmin_mem : S.minDeg ∈ S.degSet :=
        S.minDeg_def ▸ Finset.min'_mem S.degSet S.degSet_nonempty
      have hmax_mem : S.maxDeg ∈ S.degSet :=
        S.maxDeg_def ▸ Finset.max'_mem S.degSet S.degSet_nonempty
      by_cases hmm : S.minDeg = S.maxDeg
      · have hcard1 : S.degSet.card ≤ 1 := by
          by_contra hgt
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (not_le.mp hgt)
          have ha1 := S.minDeg_le_diffDeg (S.mem_degSet_iff.mp ha).choose_spec.1
          have ha2 := S.diffDeg_le_maxDeg (S.mem_degSet_iff.mp ha).choose_spec.1
          have hb1 := S.minDeg_le_diffDeg (S.mem_degSet_iff.mp hb).choose_spec.1
          have hb2 := S.diffDeg_le_maxDeg (S.mem_degSet_iff.mp hb).choose_spec.1
          rw [(S.mem_degSet_iff.mp ha).choose_spec.2] at ha1 ha2
          rw [(S.mem_degSet_iff.mp hb).choose_spec.2] at hb1 hb2
          exact hab (by omega)
        left
        exact Finset.card_le_one.mp hcard1 d hd S.minDeg hmin_mem
      · have hsub2 : ({S.minDeg, S.maxDeg} : Finset ℕ) ⊆ S.degSet := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hmin_mem
          · rw [Finset.mem_singleton.mp hx]; exact hmax_mem
        have hcard2 : ({S.minDeg, S.maxDeg} : Finset ℕ).card = 2 :=
          Finset.card_pair hmm
        have heq2 : ({S.minDeg, S.maxDeg} : Finset ℕ) = S.degSet :=
          Finset.eq_of_subset_of_card_le hsub2 (hcard2 ▸ hcard)
        rw [← heq2, Finset.mem_insert, Finset.mem_singleton] at hd
        exact hd
    let pairs := (S.monomials.attach ×ˢ S.monomials.attach).filter
      fun p : S.monomials × S.monomials ↦ diffDeg p.1.1 ≠ diffDeg p.2.1
    let cross : S.monomials × S.monomials → ℝ := fun p ↦
      (((P p.2 + kWeight S.k p.2.1 : ℤ) : ℝ) - ((P p.1 + kWeight S.k p.1.1 : ℤ) : ℝ)) /
        ((diffDeg p.1.1 : ℝ) - (diffDeg p.2.1 : ℝ))
    let W : Set ℝ :=
      { w : ℝ | (∀ n < S.k, w ≠ (n : ℝ) - (S.k : ℝ)) ∧
        IsBendPoint S.monomials.attach (realDeltaW S P w) }
    have hW_sub : W ⊆ (Finset.finite_toSet pairs).toFinset.image cross := by
      intro w hw
      rcases isBendPoint_iff.mp hw.2 with ⟨_, M₁, _, M₂, _, hM12, hfm₁, hfm₂⟩
      have hEq : realDeltaW S P w M₁ = realDeltaW S P w M₂ := hfm₁.trans hfm₂.symm
      rw [realDeltaW_apply, realDeltaW_apply, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_eq_coe] at hEq
      by_cases hd_eq : diffDeg M₁.1 = diffDeg M₂.1
      · exfalso
        have hslice_bend : ∀ (T : Finset (ℕ →₀ ℕ)) (hT : T ⊆ S.monomials) (d : ℕ),
            (∀ M ∈ T, diffDeg M = d) → M₁.1 ∈ T → M₂.1 ∈ T →
            IsBendPoint T.attach (discSliceHom S T hT P) := by
          intro T hT d hd hM₁ hM₂
          have hslice : ∀ M : T,
              discSliceHom S T hT P M + (((d : ℝ) * w : ℝ) : WithTop ℝ) =
                realDeltaW S P w ⟨M.1, hT M.2⟩ := fun M ↦ by
            rw [discSliceHom_apply, realDeltaW_apply, hd M.1 M.2,
              ← WithTop.coe_add, ← WithTop.coe_add]
            congr 1; push_cast; ring
          have hmin : ∀ (Mi : S.monomials) (hi : Mi.1 ∈ T),
              realDeltaW S P w Mi = S.monomials.attach.inf (realDeltaW S P w) →
              ∀ M : T, discSliceHom S T hT P ⟨Mi.1, hi⟩ ≤ discSliceHom S T hT P M := by
            intro Mi hi hfi M
            have hle : realDeltaW S P w Mi ≤ realDeltaW S P w ⟨M.1, hT M.2⟩ := by
              rw [hfi]; exact Finset.inf_le (Finset.mem_attach _ _)
            have hEq' : Mi = ⟨Mi.1, hT hi⟩ := rfl
            rw [hEq', ← hslice ⟨Mi.1, hi⟩, ← hslice M] at hle
            rw [discSliceHom_apply, discSliceHom_apply, ← WithTop.coe_add, ← WithTop.coe_add,
              WithTop.coe_le_coe] at hle
            rw [discSliceHom_apply, discSliceHom_apply, WithTop.coe_le_coe]
            linarith
          have hinf1 : T.attach.inf (discSliceHom S T hT P) =
              discSliceHom S T hT P ⟨M₁.1, hM₁⟩ :=
            le_antisymm (Finset.inf_le (Finset.mem_attach _ ⟨M₁.1, hM₁⟩))
              (Finset.le_inf fun M _ ↦ hmin M₁ hM₁ hfm₁ M)
          have hinf2 : T.attach.inf (discSliceHom S T hT P) =
              discSliceHom S T hT P ⟨M₂.1, hM₂⟩ :=
            le_antisymm (Finset.inf_le (Finset.mem_attach _ ⟨M₂.1, hM₂⟩))
              (Finset.le_inf fun M _ ↦ hmin M₂ hM₂ hfm₂ M)
          rw [isBendPoint_iff]
          refine ⟨by rw [hinf1, discSliceHom_apply]; exact WithTop.coe_ne_top,
            ⟨M₁.1, hM₁⟩, Finset.mem_attach _ _, ⟨M₂.1, hM₂⟩, Finset.mem_attach _ _,
            fun hEq' ↦ hM12 (Subtype.ext (congrArg (fun z : T ↦ z.1) hEq')),
            hinf1.symm, hinf2.symm⟩
        have hd_mem : diffDeg M₁.1 ∈ S.degSet := S.mem_degSet_iff.mpr ⟨M₁.1, M₁.2, rfl⟩
        rcases hdeg_mem _ hd_mem with hmin | hmax
        · apply hnot_min
          rw [mem_minDegSingLocus_iff]
          exact hslice_bend S.minDegSlice S.minDegSlice_subset S.minDeg
            (fun M hM ↦ (S.mem_minDegSlice_iff.mp hM).2)
            (S.mem_minDegSlice_iff.mpr ⟨M₁.2, hmin⟩)
            (S.mem_minDegSlice_iff.mpr ⟨M₂.2, hd_eq.symm.trans hmin⟩)
        · apply hnot_max
          rw [mem_maxDegSingLocus_iff]
          exact hslice_bend S.maxDegSlice S.maxDegSlice_subset S.maxDeg
            (fun M hM ↦ (S.mem_maxDegSlice_iff.mp hM).2)
            (S.mem_maxDegSlice_iff.mpr ⟨M₁.2, hmax⟩)
            (S.mem_maxDegSlice_iff.mpr ⟨M₂.2, hd_eq.symm.trans hmax⟩)
      · have hden_ne : (diffDeg M₁.1 : ℝ) - (diffDeg M₂.1 : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast hd_eq)
        have hcross : cross (M₁, M₂) = w := by
          simp only [cross]; rw [div_eq_iff hden_ne]; push_cast at hEq ⊢; linarith
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(M₁, M₂), ?_, hcross⟩)
        exact (Finset.finite_toSet pairs).mem_toFinset.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
            Finset.mem_attach _ _⟩, hd_eq⟩)
    have hW_fin : W.Finite := (Finset.finite_toSet _).subset hW_sub
    have htail_fin : (elemTailPart ℝ S.k (hahnElemSolSet P)).Finite := by
      have : Finite W := hW_fin.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv W (hahnTailEquiv P).symm)
    rwa [← hahnElemSolSet_tail_eq_minSolSet]

end HahnRegularity

end Papers.arxiv_2606_21829
