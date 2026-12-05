module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.Constructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.Four

/-!
# Section 4.1 and Section 4.3 Source Discrepancy Counterexamples

Formal counterexamples on canonical carriers documenting the statement and proof discrepancies in
Sections 4.1 and 4.3 of Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect ebits*
(`arXiv:2605.23119v1`).

## Main declarations

- `Papers.arxiv_2605_23119.erratum_3a_impure_code_distance`: `[7, 3]_4` Hermitian self-orthogonal
  code with dual distance `2` stabilizing an impure `[[7, 1, 3]]_2` QECC of quantum distance `3`.
- `Papers.arxiv_2605_23119.erratum_3a_arbitrary_puncture_fails`: `[6, 2]_4` Hermitian
  self-orthogonal code whose puncture on a non-information-set `2`-element coordinate set remains
  Hermitian self-orthogonal (`c' = 0 ≠ 2`, `k' = 0 ≠ 2`).
- `Papers.arxiv_2605_23119.erratum_3b_first_proof_dimension_bug`: arithmetic counterexample to the
  first proof of Theorem 6 (`k = (n + m) - (2(n + m) - l - 2k)/2` and `c = k`).
- `Papers.arxiv_2605_23119.erratum_3b_non_disjoint_sum_fails`: non-disjoint `C = C'`
  counterexample to Theorem 6 where `M` contains a weight-`1` codeword outside `span(G | 0)`,
  violating `d ≥ d_1 + d_2 = 3`.

## Source correspondence

Corresponds to `Construction_of_EAQECCs_with_imperfect_ebits.tex`:
- Section 4.1 (`\label{prop:equiv}`, lines 467–476):
  `erratum_3a_impure_code_distance`, `erratum_3a_arbitrary_puncture_fails`.
- Section 4.3 (`\label{thm:combining}`, lines 505–540):
  `erratum_3b_first_proof_dimension_bug`, `erratum_3b_non_disjoint_sum_fails`.
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### 1. Section 4.1 Source Discrepancy Counterexamples -/

section Errata3a

/-- **Erratum 3(a)(i) counterexample**: over any field `K` of order `4` (`F = ZMod 2`), the
`[7, 3]_4` Hermitian self-orthogonal code `C = span{(1,1,0,0,0,0,0), (0,0,1,1,1,1,0),
(0,0,0,1,ω,ω^2,1)}` has dual distance `d(C^{⊥_h}) = 2`, yet stabilizes an **impure** `[[7, 1, 3]]_2`
QECC whose quantum distance is `3 ≠ 2`. -/
theorem erratum_3a_impure_code_distance
    {I : Type*} [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod 2) (ZMod 2))
    (hαβ : FiniteField.IsTraceDualBasis 2 α β)
    {K : Type*} [Field K] [Finite K] [DecidableEq K] [Algebra (ZMod 2) K]
    (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ (C : Submodule K (Fin 7 → K)) (𝒮 : Subgroup (Matrix.quditPauliGroup α β (Fin 7))),
      C ≤ hermitianDual (ZMod 2) K C ∧
      Module.finrank K C = 3 ∧
      Set.hammingMinDist (hermitianDual (ZMod 2) K C : Set (Fin 7 → K)) = 2 ∧
      (∀ U ∈ 𝒮, ∀ V ∈ 𝒮, Commute U V) ∧
      Disjoint 𝒮 (Subgroup.center (Matrix.quditPauliGroup α β (Fin 7))) ∧
      Module.finrank ℂ (stabilizerCodeSpace 𝒮) = 2 ∧
      stabilizerDistance hαβ 𝒮 = 3 := by
  classical
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hK
  have hdeg : Module.finrank (ZMod 2) K = 2 := by
    let _ := Fintype.ofFinite K
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hK] at hcard
    exact Nat.pow_right_injective le_rfl (hcard.symm.trans (by norm_num))
  have hconj_val : ∀ z : K, quadConj (ZMod 2) K z = z ^ 2 := fun z ↦ by
    rw [quadConj_apply (ZMod 2) K z, Nat.card_zmod]
  have hω_ne : ω ≠ 0 ∧ ω ≠ 1 :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hK).mp hω
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hβK : ω ^ 2 - (quadConj (ZMod 2) K ω) ^ 2 ≠ 0 := by
    rw [hconj_val ω, ← pow_mul, show 2 * 2 = 4 by norm_num]
    have h4 : ω ^ 4 = ω := by linear_combination ω * hω3
    have h1 : ω ^ 2 - ω ^ 4 = 1 := by
      rw [h4]
      linear_combination hω - (ω + 1) * h2
    rw [h1]
    exact one_ne_zero
  let v : Fin 3 → (Fin 7 → K) :=
    ![![1, 1, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 1, 1, 0],
      ![0, 0, 0, 1, ω, ω ^ 2, 1]]
  let C : Submodule K (Fin 7 → K) := Submodule.span K (Set.range v)
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h2' := congrFun hg 2
    have h6 := congrFun hg 6
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      mul_one, mul_zero, add_zero] at h0 h2' h6
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h2'
    · simpa using h6
  have hu : Module.finrank K C = 3 := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hso : C ≤ hermitianDual (ZMod 2) K C := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_hermitianDual_iff]
    intro u huC
    induction huC using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [hermitianInner_def, Fin.sum_univ_seven]
      simp only [hconj_val]
      fin_cases j <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, v,
          Matrix.cons_val', Matrix.cons_val,
          Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      all_goals
        first
        | ring1
        | linear_combination h2
        | linear_combination h2 + h2
        | linear_combination hω
        | linear_combination ω * hω3 + hω
        | linear_combination (ω ^ 3 + 2) * hω3 + 2 * h2
    | zero => rw [hermitianInner_def]; simp
    | add x y _ _ ihx ihy =>
      rw [hermitianInner_def] at ihx ihy ⊢
      simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, ihx, ihy, add_zero]
    | smul c x _ ihx =>
      rw [hermitianInner_def] at ihx ⊢
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ihx, mul_zero]
  have hd_dual : Set.hammingMinDist (hermitianDual (ZMod 2) K C : Set (Fin 7 → K)) = 2 := by
    apply le_antisymm
    · have hv0_mem : v 0 ∈ hermitianDual (ZMod 2) K C :=
        hso (Submodule.subset_span ⟨0, rfl⟩)
      have hv0_ne : v 0 ≠ 0 :=
        fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [v] using congrFun h0 0)
      have hwt : hammingNorm (v 0) = 2 := by
        simp only [hammingNorm]
        have hfilt : (Finset.univ.filter fun j : Fin 7 ↦ v 0 j ≠ 0) = {0, 1} := by
          ext j
          fin_cases j <;> simp [v]
        rw [hfilt, Finset.card_pair (by decide)]
      exact (Set.hammingMinDist_le_hammingNorm (hermitianDual (ZMod 2) K C).zero_mem
        hv0_mem hv0_ne).trans hwt.le
    · have hdual_ne : (hermitianDual (ZMod 2) K C).toAddSubgroup ≠ ⊥ := by
        intro hbot
        have hdim := finrank_add_finrank_hermitianDual (F := ZMod 2) C
        have h0 : Module.finrank K (hermitianDual (ZMod 2) K C) = 0 := by
          have : hermitianDual (ZMod 2) K C = ⊥ := Submodule.toAddSubgroup_injective hbot
          rw [this, finrank_bot]
        rw [hu, Fintype.card_fin] at hdim
        omega
      refine (Set.le_hammingMinDist_iff_hammingNorm hdual_ne).mpr fun w hw hw_ne ↦ ?_
      by_contra! hlt
      have hw1 : hammingNorm w = 1 := by
        have hpos : 0 < hammingNorm w := hammingNorm_pos_iff.mpr hw_ne
        omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hw1
      have hw_j₀ : w j₀ ≠ 0 := by
        have : j₀ ∈ Finset.univ.filter (fun j : Fin 7 ↦ w j ≠ 0) :=
          hj₀ ▸ Finset.mem_singleton_self j₀
        exact (Finset.mem_filter.mp this).2
      have hw_other : ∀ j : Fin 7, j ≠ j₀ → w j = 0 := by
        intro j hne
        by_contra hnz
        have : j ∈ Finset.univ.filter (fun k : Fin 7 ↦ w k ≠ 0) := by simp [hnz]
        rw [hj₀, Finset.mem_singleton] at this
        exact hne this
      have horth : ∀ i : Fin 3, v i j₀ * quadConj (ZMod 2) K (w j₀) = 0 := by
        intro i
        have h0 := (mem_hermitianDual_iff (ZMod 2) K C w).mp hw (v i)
          (Submodule.subset_span ⟨i, rfl⟩)
        rw [hermitianInner_def, Finset.sum_eq_single j₀] at h0
        · exact h0
        · intro j _ hne
          rw [hw_other j hne, map_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      have hconj_ne : quadConj (ZMod 2) K (w j₀) ≠ 0 :=
        fun h0 ↦ hw_j₀ ((quadConj (ZMod 2) K).injective (h0.trans (map_zero _).symm))
      fin_cases j₀
      · have := mul_eq_zero.mp (horth 0) |>.resolve_right hconj_ne; simp [v] at this
      · have := mul_eq_zero.mp (horth 0) |>.resolve_right hconj_ne; simp [v] at this
      · have := mul_eq_zero.mp (horth 1) |>.resolve_right hconj_ne; simp [v] at this
      · have := mul_eq_zero.mp (horth 1) |>.resolve_right hconj_ne; simp [v] at this
      · have := mul_eq_zero.mp (horth 1) |>.resolve_right hconj_ne; simp [v] at this
      · have := mul_eq_zero.mp (horth 1) |>.resolve_right hconj_ne; simp [v] at this
      · have := mul_eq_zero.mp (horth 2) |>.resolve_right hconj_ne; simp [v] at this
  let e := phiLinearEquiv (ZMod 2) K hdeg hβK (Fin 7)
  let S : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin 7)) :=
    (C.restrictScalars (ZMod 2)).comap e.toLinearMap
  have hS_map : S.map e.toLinearMap = C.restrictScalars (ZMod 2) :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  have hS_iso : IsSymplecticIsotropic S := by
    rw [isSymplecticIsotropic_iff]
    intro x hx y hy
    have htr : traceAlternatingInner (ZMod 2) K ω (e x) (e y) = 0 := by
      rw [traceAlternatingInner_def,
        (mem_hermitianDual_iff (ZMod 2) K C (e y)).mp (hso hy) (e x) hx, mul_zero, map_zero]
    change traceAlternatingInner (ZMod 2) K ω (phiMap (ZMod 2) K ω x) (phiMap (ZMod 2) K ω y) = 0
      at htr
    rwa [traceAlternatingInner_phiMap (ZMod 2) K hdeg hβK] at htr
  have htr_iso : ∀ x ∈ S.restrictScalars (ZMod 2),
      ∀ y ∈ S.restrictScalars (ZMod 2), traceSymplecticInner 2 x y = 0 := by
    intro x hx y hy
    rw [traceSymplecticInner_def, isSymplecticIsotropic_iff.mp hS_iso x hx y hy, map_zero]
  obtain ⟨𝒮₀, hcomm₀, hfree₀, htau₀, _⟩ :=
    exists_abelian_pauli_lift hαβ (S.restrictScalars (ZMod 2)) htr_iso
  have htau₀' : pauliTau hαβ '' (𝒮₀ : Set (Matrix.quditPauliGroup α β (Fin 7))) =
      (S : Set (SymplecticSpace (ZMod 2) (Fin 7))) := htau₀
  have hdimS : Module.finrank (ZMod 2) S = 6 := by
    rw [← LinearEquiv.finrank_map_eq e S, hS_map]
    have hmul := (Module.finrank_mul_finrank (ZMod 2) K C).symm
    change Module.finrank (ZMod 2) (C.restrictScalars (ZMod 2)) = _ at hmul
    rw [hmul, hdeg, hu]
  have hcard₀ : Nat.card 𝒮₀ = Nat.card (ZMod 2) ^ 6 :=
    card_pauliSubgroup_of_pauliTau_eq hαβ 𝒮₀ hfree₀ S htau₀' hdimS
  obtain ⟨_, hfin₀, _, _⟩ :=
    theorem_1_stabilizer_code hαβ 𝒮₀ hcomm₀ hfree₀ hcard₀ (by rw [Fintype.card_fin]; omega)
  have hfin₀' : Module.finrank ℂ (stabilizerCodeSpace 𝒮₀) = 2 := by
    simpa [Nat.card_zmod] using hfin₀
  have hdual_map : (symplecticDual S).map e.toLinearMap =
      (hermitianDual (ZMod 2) K C).restrictScalars (ZMod 2) := by
    rw [map_symplecticDual_phiLinearEquiv (ZMod 2) K hdeg hβK S, hS_map,
      ← hermitianDual_eq_additiveAltDual (ZMod 2) K hβK C]
  have hdist₀ : stabilizerDistance hαβ 𝒮₀ = 3 := by
    apply le_antisymm
    · let w : Fin 7 → K := ![0, 0, 1, 1, 0, 0, 1]
      have hw_dual : w ∈ hermitianDual (ZMod 2) K C := by
        rw [mem_hermitianDual_iff]
        intro u huC
        induction huC using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          rw [hermitianInner_def, Fin.sum_univ_seven]
          simp only [hconj_val]
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, v, w,
              Matrix.cons_val', Matrix.cons_val,
              Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          all_goals first | ring1 | linear_combination h2
        | zero => rw [hermitianInner_def]; simp
        | add x y _ _ ihx ihy =>
          rw [hermitianInner_def] at ihx ihy ⊢
          simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, ihx, ihy, add_zero]
        | smul c x _ ihx =>
          rw [hermitianInner_def] at ihx ⊢
          simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ihx, mul_zero]
      have hw_notC : w ∉ C := by
        intro hwC
        rw [Submodule.mem_span_range_iff_exists_fun K] at hwC
        obtain ⟨g, hg⟩ := hwC
        have h2' : g 1 = 1 := by simpa [Fin.sum_univ_three, v, w] using congrFun hg 2
        have h6 : g 2 = 1 := by simpa [Fin.sum_univ_three, v, w] using congrFun hg 6
        have h3 : g 1 + g 2 = 1 := by simpa [Fin.sum_univ_three, v, w] using congrFun hg 3
        rw [h2', h6] at h3
        exact (one_ne_zero : (1 : K) ≠ 0) (by linear_combination -h3 + h2)
      let x := e.symm w
      have hx_dual : x ∈ symplecticDual S := by
        have : e x ∈ (symplecticDual S).map e.toLinearMap := by
          rw [e.apply_symm_apply, hdual_map, Submodule.restrictScalars_mem]
          exact hw_dual
        obtain ⟨y, hy, hyx⟩ := this
        exact e.injective hyx ▸ hy
      have hx_notS : x ∉ S := by
        intro hxS
        have hwC : w ∈ C := by
          have : e x ∈ C.restrictScalars (ZMod 2) := hxS
          simpa [x] using this
        exact hw_notC hwC
      let U := pauliLiftGroupElem (α := α) (β := β) x
      have hU_tau : pauliTau hαβ U = x := pauliTau_pauliLiftGroupElem hαβ x
      have hU_cent : U ∈ pauliCentralizer 𝒮₀ := by
        rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮₀ S htau₀', hU_tau]; exact hx_dual
      have hU_not : pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮₀ : Set _) := by
        rw [htau₀', hU_tau]; exact hx_notS
      have hle := stabilizerDistance_le_of_mem hαβ 𝒮₀ hU_cent hU_not
      have hwt : pauliWeight hαβ U = 3 := by
        rw [pauliWeight_def, hU_tau, ← hammingNorm_phiMap (ZMod 2) K hdeg hβK x]
        have : phiMap (ZMod 2) K ω x = w := e.apply_symm_apply w
        rw [this]
        simp only [hammingNorm]
        have hfilt : (Finset.univ.filter fun j : Fin 7 ↦ w j ≠ 0) = {2, 3, 6} := by
          ext j; fin_cases j <;> simp [w]
        rw [hfilt]
        decide
      exact hwt ▸ hle
    · refine le_stabilizerDistance_of_forall hαβ 𝒮₀
        (logicalErrorWeights_nonempty_of_finrank_lt hαβ 𝒮₀ S htau₀'
          (by rw [hdimS, Fintype.card_fin]; omega))
        fun U hU_cent hU_not ↦ ?_
      have hU_dual : pauliTau hαβ U ∈ symplecticDual S := by
        rwa [← pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮₀ S htau₀']
      have hU_notS : pauliTau hαβ U ∉ S := by rwa [← SetLike.mem_coe, ← htau₀']
      let w : Fin 7 → K := e (pauliTau hαβ U)
      have hw_dual : w ∈ hermitianDual (ZMod 2) K C := by
        have : w ∈ (symplecticDual S).map e.toLinearMap := ⟨pauliTau hαβ U, hU_dual, rfl⟩
        rwa [hdual_map, Submodule.restrictScalars_mem] at this
      have hw_notC : w ∉ C := fun hwC ↦ hU_notS (by simpa [w, S] using hwC)
      have hwt_eq : pauliWeight hαβ U = hammingNorm w := by
        rw [pauliWeight_def, ← hammingNorm_phiMap (ZMod 2) K hdeg hβK (pauliTau hαβ U)]
        rfl
      rw [hwt_eq]
      by_contra! hlt
      have horth : ∀ i : Fin 3, ∑ j : Fin 7, v i j * quadConj (ZMod 2) K (w j) = 0 := fun i ↦ by
        rw [← hermitianInner_def]
        exact (mem_hermitianDual_iff (ZMod 2) K C w).mp hw_dual (v i)
          (Submodule.subset_span ⟨i, rfl⟩)
      have h01 : w 0 = w 1 := by
        have h : quadConj (ZMod 2) K (w 0) + quadConj (ZMod 2) K (w 1) = 0 := by
          simpa [Fin.sum_univ_seven, v] using horth 0
        have h0 : w 0 + w 1 = 0 :=
          (quadConj (ZMod 2) K).injective (by simpa [map_add] using h)
        linear_combination h0 - w 1 * h2
      by_cases hw0 : w 0 = 0
      · have hw1 : w 1 = 0 := h01.symm.trans hw0
        have hw_supp : (Finset.univ.filter fun j : Fin 7 ↦ w j ≠ 0) ⊆ {2, 3, 4, 5, 6} := by
          intro j hj
          have hne := (Finset.mem_filter.mp hj).2
          fin_cases j
          · exact absurd hw0 hne
          · exact absurd hw1 hne
          all_goals decide
        have hcard_le : (Finset.univ.filter fun j : Fin 7 ↦ w j ≠ 0).card ≤ 2 := by
          change hammingNorm w ≤ 2; omega
        have hw_zero : ∀ j : Fin 7, w j = 0 := by
          have hpair : ∀ a b : Fin 7, a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) →
              b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) →
              (∀ j : Fin 7, j ≠ a → j ≠ b → w j = 0) →
              ∀ j : Fin 7, w j = 0 := by
            intro a b ha hb hout
            by_cases hab : a = b
            · subst hab
              have h_all : ∀ j : Fin 7, j ≠ a → w j = 0 := fun j hj ↦ hout j hj hj
              have h1' : v 1 a * quadConj (ZMod 2) K (w a) = 0 := by
                have := horth 1
                rw [Finset.sum_eq_single a] at this
                · exact this
                · intro j _ hj; rw [h_all j hj, map_zero, mul_zero]
                · intro h; exact (h (Finset.mem_univ a)).elim
              have h2' : v 2 a * quadConj (ZMod 2) K (w a) = 0 := by
                have := horth 2
                rw [Finset.sum_eq_single a] at this
                · exact this
                · intro j _ hj; rw [h_all j hj, map_zero, mul_zero]
                · intro h; exact (h (Finset.mem_univ a)).elim
              have hwa0 : w a = 0 := by
                fin_cases a <;> simp at ha
                · have hc := mul_eq_zero.mp h1' |>.resolve_left (by simp [v])
                  exact (quadConj (ZMod 2) K).injective (hc.trans (map_zero _).symm)
                · have hc := mul_eq_zero.mp h1' |>.resolve_left (by simp [v])
                  exact (quadConj (ZMod 2) K).injective (hc.trans (map_zero _).symm)
                · have hc := mul_eq_zero.mp h1' |>.resolve_left (by simp [v])
                  exact (quadConj (ZMod 2) K).injective (hc.trans (map_zero _).symm)
                · have hc := mul_eq_zero.mp h1' |>.resolve_left (by simp [v])
                  exact (quadConj (ZMod 2) K).injective (hc.trans (map_zero _).symm)
                · have hc := mul_eq_zero.mp h2' |>.resolve_left (by simp [v])
                  exact (quadConj (ZMod 2) K).injective (hc.trans (map_zero _).symm)
              intro j
              by_cases hja : j = a
              · exact hja ▸ hwa0
              · exact h_all j hja
            · have hsum_ab : ∀ i : Fin 3,
                  v i a * quadConj (ZMod 2) K (w a) + v i b * quadConj (ZMod 2) K (w b) = 0 := by
                intro i
                have hi := horth i
                rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)] at hi
                · rwa [Finset.sum_pair hab] at hi
                · intro j _ hj
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                  rw [hout j hj.1 hj.2, map_zero, mul_zero]
              have h1ab := hsum_ab 1
              have h2ab := hsum_ab 2
              have hdet : v 1 a * v 2 b - v 2 a * v 1 b ≠ 0 := by
                fin_cases a <;> fin_cases b
                all_goals
                  first
                  | exact absurd ha (by decide)
                  | exact absurd hb (by decide)
                  | exact absurd hab (by decide)
                  | simp only [Fin.isValue, Fin.reduceFinMk, v,
                      Matrix.cons_val', Matrix.cons_val,
                      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
                      mul_one, one_mul, mul_zero, zero_mul, sub_zero, zero_sub, neg_ne_zero]
                    first
                    | exact one_ne_zero
                    | exact hω_ne.1
                    | exact pow_ne_zero 2 hω_ne.1
                    | exact sub_ne_zero.mpr hω_ne.2
                    | exact sub_ne_zero.mpr hω_ne.2.symm
                    | exact sub_ne_zero.mpr (fun heq ↦
                        hω_ne.1 (by linear_combination hω - heq - h2))
                    | exact sub_ne_zero.mpr (fun heq ↦
                        hω_ne.1 (by linear_combination hω + heq - h2))
                    | exact sub_ne_zero.mpr (fun heq ↦
                        one_ne_zero (by linear_combination hω - heq - ω * h2))
                    | exact sub_ne_zero.mpr (fun heq ↦
                        one_ne_zero (by linear_combination hω + heq - ω * h2))
              have hca : quadConj (ZMod 2) K (w a) = 0 := by
                have hmul : (v 1 a * v 2 b - v 2 a * v 1 b) * quadConj (ZMod 2) K (w a) = 0 := by
                  linear_combination v 2 b * h1ab - v 1 b * h2ab
                exact (mul_eq_zero.mp hmul).resolve_left hdet
              have hcb : quadConj (ZMod 2) K (w b) = 0 := by
                have hmul : (v 1 a * v 2 b - v 2 a * v 1 b) * quadConj (ZMod 2) K (w b) = 0 := by
                  linear_combination -v 2 a * h1ab + v 1 a * h2ab
                exact (mul_eq_zero.mp hmul).resolve_left hdet
              have hwa0 : w a = 0 := (quadConj (ZMod 2) K).injective (hca.trans (map_zero _).symm)
              have hwb0 : w b = 0 := (quadConj (ZMod 2) K).injective (hcb.trans (map_zero _).symm)
              intro j
              by_cases hja : j = a
              · exact hja ▸ hwa0
              · by_cases hjb : j = b
                · exact hjb ▸ hwb0
                · exact hout j hja hjb
          let supp := Finset.univ.filter fun j : Fin 7 ↦ w j ≠ 0
          have hw_supp' : supp ⊆ {2, 3, 4, 5, 6} := hw_supp
          have hsupp_card : supp.card ≤ 2 := hcard_le
          rcases Nat.le_iff_lt_or_eq.mp hsupp_card with hlt1 | heq2
          · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt1) with hlt0 | heq1
            · have h0 : supp.card = 0 := by omega
              have hw_eq0 : w = 0 := funext fun j ↦ by_contra fun hnz ↦ by
                have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
                rw [Finset.card_eq_zero.mp h0] at this
                exact Finset.notMem_empty j this
              exact absurd (by rw [hw_eq0]; exact C.zero_mem) hw_notC
            · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp heq1
              have ha_mem : a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) :=
                hw_supp' (ha_eq ▸ Finset.mem_singleton_self a)
              refine hpair a a ha_mem ha_mem fun j hja _ ↦ ?_
              by_contra hnz
              have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
              rw [ha_eq, Finset.mem_singleton] at this
              exact hja this
          · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp heq2
            have ha_mem : a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) :=
              hw_supp' (hab_eq ▸ Finset.mem_insert_self a {b})
            have hb_mem : b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) :=
              hw_supp' (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
            refine hpair a b ha_mem hb_mem fun j hja hjb ↦ ?_
            by_contra hnz
            have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
            rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
        exact hw_notC (by
          have : w = 0 := funext hw_zero
          rw [this]; exact C.zero_mem)
      · have hw1 : w 1 ≠ 0 := h01 ▸ hw0
        have hsub : ({0, 1} : Finset (Fin 7)) ⊆ Finset.univ.filter (fun j : Fin 7 ↦ w j ≠ 0) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl <;> assumption
        have hcard_le : (Finset.univ.filter fun j : Fin 7 ↦ w j ≠ 0).card ≤ 2 := by
          change hammingNorm w ≤ 2; omega
        have heq_set : (Finset.univ.filter fun j : Fin 7 ↦ w j ≠ 0) = {0, 1} :=
          (Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair (by decide)]; exact hcard_le)).symm
        have hw_other : ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → w j = 0 := by
          intro j hj0 hj1
          by_contra hnz
          have : j ∈ Finset.univ.filter (fun k : Fin 7 ↦ w k ≠ 0) := by simp [hnz]
          rw [heq_set, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
        have hw_eq : w = w 0 • v 0 := by
          ext j
          fin_cases j
          · simp [v]
          · simp [v, h01]
          · simp [v, hw_other 2 (by decide) (by decide)]
          · simp [v, hw_other 3 (by decide) (by decide)]
          · simp [v, hw_other 4 (by decide) (by decide)]
          · simp [v, hw_other 5 (by decide) (by decide)]
          · simp [v, hw_other 6 (by decide) (by decide)]
        exact hw_notC (hw_eq ▸ C.smul_mem (w 0) (Submodule.subset_span ⟨0, rfl⟩))
  exact ⟨C, 𝒮₀, hso, hu, hd_dual, hcomm₀, hfree₀, hfin₀', hdist₀⟩

/-- **Erratum 3(a)(ii) counterexample**: over any field `K` of order `4` (`F = ZMod 2`), the
`[6, 2]_4` Hermitian self-orthogonal code `C = span{(1,1,1,1,0,0), (0,0,1,1,1,1)}` punctured on
`T = {0, 1}` (`c = 2 ≤ u`) preserves dimension (`u' = 2 = u`), yet yields a **Hermitian
self-orthogonal** punctured code `C' ≤ (C')^{⊥_h}` with `dim R_h(C') = 2`, so `c' = 0 ≠ 2` and
`k' = 0 ≠ 2 = N - 2u`. -/
theorem erratum_3a_arbitrary_puncture_fails
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (hK : Nat.card K = 4) :
    ∃ (C : Submodule K (Fin 6 → K)) (T : Finset (Fin 6)),
      C ≤ hermitianDual (ZMod 2) K C ∧
      Module.finrank K C = 2 ∧
      T.card = 2 ∧
      Module.finrank K (TauCeti.puncture C {j : Fin 6 | j ∉ T}) = 2 ∧
      TauCeti.puncture C {j : Fin 6 | j ∉ T} ≤
        hermitianDual (ZMod 2) K (TauCeti.puncture C {j : Fin 6 | j ∉ T}) ∧
      Module.finrank K
        (hermitianRadical (ZMod 2) K (TauCeti.puncture C {j : Fin 6 | j ∉ T})) = 2 := by
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hK
  have hconj_val : ∀ z : K, quadConj (ZMod 2) K z = z ^ 2 := fun z ↦ by
    rw [quadConj_apply (ZMod 2) K z, Nat.card_zmod]
  let v : Fin 2 → (Fin 6 → K) :=
    ![![1, 1, 1, 1, 0, 0],
      ![0, 0, 1, 1, 1, 1]]
  let C : Submodule K (Fin 6 → K) := Submodule.span K (Set.range v)
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h4 := congrFun hg 4
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h0 h4
    intro i; fin_cases i
    · simpa using h0
    · simpa using h4
  have hu : Module.finrank K C = 2 := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hso : C ≤ hermitianDual (ZMod 2) K C := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_hermitianDual_iff]
    intro u huC
    induction huC using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [hermitianInner_def, Fin.sum_univ_six]
      simp only [hconj_val]
      fin_cases j <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, v,
          Matrix.cons_val', Matrix.cons_val,
          Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      all_goals first | linear_combination h2 | linear_combination h2 + h2
    | zero => rw [hermitianInner_def]; simp
    | add x y _ _ ihx ihy =>
      rw [hermitianInner_def] at ihx ihy ⊢
      simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, ihx, ihy, add_zero]
    | smul c x _ ihx =>
      rw [hermitianInner_def] at ihx ⊢
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ihx, mul_zero]
  let T : Finset (Fin 6) := {0, 1}
  have hT_card : T.card = 2 := Finset.card_pair (by decide)
  let S_set : Set (Fin 6) := {j : Fin 6 | j ∉ T}
  let C' := TauCeti.puncture C S_set
  have hS_inj : ∀ x ∈ C, (∀ j : ↥S_set, x j.1 = 0) → x = 0 := by
    intro x hx hxS
    rw [Submodule.mem_span_range_iff_exists_fun K] at hx
    obtain ⟨g, rfl⟩ := hx
    have h2' := hxS ⟨2, by simp [S_set, T]⟩
    have h4' := hxS ⟨4, by simp [S_set, T]⟩
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
      Matrix.cons_val, mul_one, mul_zero, zero_add] at h2' h4'
    have hg1 : g 1 = 0 := h4'
    have hg0 : g 0 = 0 := by linear_combination h2' - hg1
    simp [hg0, hg1]
  have hdimC' : Module.finrank K C' = 2 := by
    change Module.finrank K (TauCeti.puncture C S_set) = 2
    rw [TauCeti.finrank_puncture_eq C S_set hS_inj, hu]
  have hC'_so : C' ≤ hermitianDual (ZMod 2) K C' := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := TauCeti.mem_puncture.mp hy
    rw [mem_hermitianDual_iff]
    intro z hz
    obtain ⟨w, hw, hzw⟩ := TauCeti.mem_puncture.mp hz
    rw [Submodule.mem_span_range_iff_exists_fun K] at hx hw
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hw
    rw [hermitianInner_def]
    have hsum : ∑ j : ↥S_set, z j * quadConj (ZMod 2) K (y j) =
        (∑ k : Fin 6, (∑ i : Fin 2, b i • v i) k *
          quadConj (ZMod 2) K ((∑ i : Fin 2, a i • v i) k)) -
        ((∑ i : Fin 2, b i • v i) 0 * quadConj (ZMod 2) K ((∑ i : Fin 2, a i • v i) 0) +
         (∑ i : Fin 2, b i • v i) 1 * quadConj (ZMod 2) K ((∑ i : Fin 2, a i • v i) 1)) := by
      have hsub : ∑ j : ↥S_set, (∑ i : Fin 2, b i • v i) j.1 *
            quadConj (ZMod 2) K ((∑ i : Fin 2, a i • v i) j.1) =
          ∑ k ∈ Finset.univ.filter (· ∉ T), (∑ i : Fin 2, b i • v i) k *
            quadConj (ZMod 2) K ((∑ i : Fin 2, a i • v i) k) := by
        refine Finset.sum_bij (fun (j : ↥S_set) _ ↦ j.1)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hcongr : ∑ j : ↥S_set, z j * quadConj (ZMod 2) K (y j) =
          ∑ j : ↥S_set, (∑ i : Fin 2, b i • v i) j.1 *
            quadConj (ZMod 2) K ((∑ i : Fin 2, a i • v i) j.1) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hzw j, hxy j]
      rw [hcongr, hsub]
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 6))
        (· ∉ T)
        (fun k ↦ (∑ i : Fin 2, b i • v i) k * quadConj (ZMod 2) K ((∑ i : Fin 2, a i • v i) k))
      have hT_filt : (Finset.univ.filter fun k : Fin 6 ↦ ¬ k ∉ T) = T := by
        ext k; simp
      rw [hT_filt, Finset.sum_pair (by decide)] at hpart
      linear_combination hpart
    rw [hsum]
    let va : Fin 6 → K := ∑ i : Fin 2, a i • v i
    let vb : Fin 6 → K := ∑ i : Fin 2, b i • v i
    have hva : va ∈ C :=
      Submodule.sum_mem C fun i _ ↦ C.smul_mem (a i) (Submodule.subset_span ⟨i, rfl⟩)
    have hvb : vb ∈ C :=
      Submodule.sum_mem C fun i _ ↦ C.smul_mem (b i) (Submodule.subset_span ⟨i, rfl⟩)
    have horth := (mem_hermitianDual_iff (ZMod 2) K C va).mp (hso hva) vb hvb
    rw [hermitianInner_def] at horth
    change ∑ k : Fin 6, vb k * quadConj (ZMod 2) K (va k) = 0 at horth
    rw [horth, zero_sub]
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
      Matrix.cons_val, mul_one, mul_zero, add_zero, hconj_val]
    linear_combination -(b 0 * a 0 ^ 2) * h2
  have hrad_eq : hermitianRadical (ZMod 2) K C' = C' := by
    rw [hermitianRadical_def, inf_eq_left.mpr hC'_so]
  exact ⟨C, T, hso, hu, hT_card, hdimC', hC'_so, by rw [hrad_eq, hdimC']⟩

end Errata3a

/-! ### 2. Section 4.3 Source Discrepancy Counterexamples -/

section Errata3b

/-- **Erratum 3(b)(i) counterexample**: in the first proof of Theorem 6 (`arXiv:2605.23119v1`,
lines 533–539), omitting the isotropic radical dimension `l` from `k = (n + m) - c - l` produces
`(n + m) - (2(n + m) - l - 2k) / 2 ≠ k` whenever `l ≥ 2`, and `c = n + m - l - k ≠ k` whenever
`n + m ≠ l + 2k` (for instance `n = 4, m = 1, l = 2, k = 1`). -/
theorem erratum_3b_first_proof_dimension_bug :
    ∃ n m l k : ℕ,
      l + k ≤ n ∧
      (n + m) - (2 * (n + m) - l - 2 * k) / 2 ≠ k ∧
      (n + m - l - k) ≠ k :=
  ⟨4, 1, 2, 1, by decide⟩

/-- **Erratum 3(b)(ii) counterexample**: in Theorem 6 (`arXiv:2605.23119v1`, line 506), if `C` and
`C'` are not disjoint (`D = C + C'` has `F`-dimension `< l + 2k`), the distance bound
`d ≥ d_1 + d_2` and the radical decomposition `R_a(M) = span_F (G | 0)` both fail: over `K` of
order `4` (`F = ZMod 2`, `n = 2`, `m = 1`, `l = 2`, `k = 1`), taking
`C = C' = span_{F_2}{(1, 1), (ω, ω)}` (`d_1 = 2`, `C ≤ C^{⊥_a}`) and `E = ⊤ ≤ (Fin 1 → K)`
(`d_2 = 1`) makes `(G' | EMat)` ACD, yet
`M = span_{F_2}{(1, 1 | 0), (ω, ω | 0), (1, 1 | 1), (ω, ω | ω)}` contains `(0, 0 | 1)` of weight
`1 < 3 = d_1 + d_2` outside `span_{F_2}(G | 0)`. -/
theorem erratum_3b_non_disjoint_sum_fails
    {K : Type*} [Field K] [Finite K] [DecidableEq K] [Algebra (ZMod 2) K]
    (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ (C C' : Submodule (ZMod 2) (Fin 2 → K)) (E : Submodule (ZMod 2) (Fin 1 → K))
      (G : Fin 2 → (Fin 2 → K)) (G' : Fin 2 → (Fin 2 → K)) (EMat : Fin 2 → (Fin 1 → K)),
      LinearIndependent (ZMod 2) G ∧
      Submodule.span (ZMod 2) (Set.range G) = C ∧
      LinearIndependent (ZMod 2) G' ∧
      Submodule.span (ZMod 2) (Set.range G') = C' ∧
      LinearIndependent (ZMod 2) EMat ∧
      Submodule.span (ZMod 2) (Set.range EMat) = E ∧
      C ⊔ C' ≤ additiveAltDual (ZMod 2) K ω C ∧
      IsAltComplementaryDual (ZMod 2) K ω
        (Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ Sum.elim (G' i) (EMat i))) ∧
      Set.hammingMinDist ((C ⊔ C' : Submodule (ZMod 2) (Fin 2 → K)) : Set (Fin 2 → K)) +
        Set.hammingMinDist (E : Set (Fin 1 → K)) = 3 ∧
      ∃ w ∈ (Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ Sum.elim (G i) 0) ⊔
        Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ Sum.elim (G' i) (EMat i))),
        w ∉ Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ Sum.elim (G i) 0) ∧
        hammingNorm w = 1 := by
  classical
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hK
  have hconj_val : ∀ z : K, quadConj (ZMod 2) K z = z ^ 2 := fun z ↦ by
    rw [quadConj_apply (ZMod 2) K z, Nat.card_zmod]
  have hω_ne : ω ≠ 0 ∧ ω ≠ 1 :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hK).mp hω
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have h1ω_li : ∀ a b : ZMod 2, a • (1 : K) + b • ω = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp only [zero_smul, zero_add, one_smul] at hab
      exact absurd hab hω_ne.1
    · simp only [one_smul, zero_smul, add_zero] at hab
      exact absurd hab one_ne_zero
    · simp only [one_smul] at hab
      exact absurd (by linear_combination hab - h2) hω_ne.2
  let G : Fin 2 → (Fin 2 → K) := ![![1, 1], ![ω, ω]]
  let EMat : Fin 2 → (Fin 1 → K) := ![![1], ![ω]]
  let C : Submodule (ZMod 2) (Fin 2 → K) := Submodule.span (ZMod 2) (Set.range G)
  let E : Submodule (ZMod 2) (Fin 1 → K) := Submodule.span (ZMod 2) (Set.range EMat)
  have hG_li : LinearIndependent (ZMod 2) G := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, G,
      Matrix.cons_val] at h0
    have := h1ω_li (g 0) (g 1) h0
    intro i; fin_cases i
    · exact this.1
    · exact this.2
  have hE_li : LinearIndependent (ZMod 2) EMat := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, EMat,
      Matrix.cons_val] at h0
    have := h1ω_li (g 0) (g 1) h0
    intro i; fin_cases i
    · exact this.1
    · exact this.2
  have htr_id : ∀ z : K,
      Algebra.trace (ZMod 2) K ((ω ^ 2 - (quadConj (ZMod 2) K ω) ^ 2)⁻¹ * z) =
        Algebra.trace (ZMod 2) K z := by
    intro z
    rw [hconj_val ω, ← pow_mul, show 2 * 2 = 4 by norm_num]
    have h4 : ω ^ 4 = ω := by linear_combination ω * hω3
    have h1 : ω ^ 2 - ω ^ 4 = 1 := by
      rw [h4]
      linear_combination hω - (ω + 1) * h2
    rw [h1, inv_one, one_mul]
  have htr_one : Algebra.trace (ZMod 2) K 1 = 0 := by
    apply (algebraMap (ZMod 2) K).injective
    rw [map_zero, TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hK, one_pow]
    linear_combination h2
  have htr_ω : Algebra.trace (ZMod 2) K ω = 1 := by
    apply (algebraMap (ZMod 2) K).injective
    rw [map_one, TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hK]
    linear_combination hω - h2
  have htr_ω2 : Algebra.trace (ZMod 2) K (ω ^ 2) = 1 := by
    apply (algebraMap (ZMod 2) K).injective
    rw [map_one, TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hK]
    have h4 : ω ^ 4 = ω := by linear_combination ω * hω3
    rw [← pow_mul, show 2 * 2 = 4 by norm_num, h4]
    linear_combination hω - h2
  have hso : C ⊔ C ≤ additiveAltDual (ZMod 2) K ω C := by
    rw [sup_idem, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_additiveAltDual_iff]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [traceAlternatingInner_def, htr_id, hermitianInner_def, Fin.sum_univ_two]
      simp only [hconj_val]
      fin_cases j <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, G,
          Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_mul, mul_one, one_pow, map_add]
      · rw [htr_one, add_zero]
      · rw [htr_ω2]; decide
      · rw [htr_ω]; decide
      · rw [show ω * ω ^ 2 = 1 by linear_combination hω3, htr_one, add_zero]
    | zero => rw [traceAlternatingInner_def, hermitianInner_def]; simp
    | add x y _ _ ihx ihy =>
      have hbil : (traceAlternatingBilinForm (ZMod 2) K ω (Fin 2)) (x + y) (G i) = 0 := by
        rw [map_add]
        change traceAlternatingInner (ZMod 2) K ω x (G i) +
          traceAlternatingInner (ZMod 2) K ω y (G i) = 0
        rw [ihx, ihy, add_zero]
      exact hbil
    | smul c x _ ihx =>
      have hbil : (traceAlternatingBilinForm (ZMod 2) K ω (Fin 2)) (c • x) (G i) = 0 := by
        rw [map_smul]
        change c • traceAlternatingInner (ZMod 2) K ω x (G i) = 0
        rw [ihx, smul_zero]
      exact hbil
  let rowGE : Fin 2 → (Fin 2 ⊕ Fin 1 → K) := fun i ↦ Sum.elim (G i) (EMat i)
  let Mₑ := Submodule.span (ZMod 2) (Set.range rowGE)
  have hacd : IsAltComplementaryDual (ZMod 2) K ω Mₑ := by
    rw [isAltComplementaryDual_def, Submodule.disjoint_def]
    intro w hw hw_dual
    obtain ⟨b, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp hw
    have horth0 := (mem_additiveAltDual_iff (ZMod 2) K ω Mₑ _).mp hw_dual (rowGE 0)
      (Submodule.subset_span ⟨0, rfl⟩)
    have horth1 := (mem_additiveAltDual_iff (ZMod 2) K ω Mₑ _).mp hw_dual (rowGE 1)
      (Submodule.subset_span ⟨1, rfl⟩)
    have h01 : traceAlternatingInner (ZMod 2) K ω (rowGE 0) (rowGE 1) = 1 := by
      rw [traceAlternatingInner_def, htr_id, hermitianInner_def, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [rowGE, G, EMat, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, hconj_val, one_mul]
      have hsum : ω ^ 2 + ω ^ 2 + ω ^ 2 = ω ^ 2 := by
        linear_combination (ω ^ 2) * h2
      rw [hsum, htr_ω2]
    have h10 : traceAlternatingInner (ZMod 2) K ω (rowGE 1) (rowGE 0) = 1 := by
      rw [traceAlternatingInner_def, htr_id, hermitianInner_def, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [rowGE, G, EMat, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, hconj_val,
        one_pow, mul_one]
      have hsum : ω + ω + ω = ω := by linear_combination ω * h2
      rw [hsum, htr_ω]
    have h00 : traceAlternatingInner (ZMod 2) K ω (rowGE 0) (rowGE 0) = 0 := by
      rw [traceAlternatingInner_def, htr_id, hermitianInner_def, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [rowGE, G, EMat, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, hconj_val,
        one_pow, mul_one]
      have hsum : (1 : K) + 1 + 1 = 1 := by linear_combination h2
      rw [hsum, htr_one]
    have h11 : traceAlternatingInner (ZMod 2) K ω (rowGE 1) (rowGE 1) = 0 := by
      rw [traceAlternatingInner_def, htr_id, hermitianInner_def, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [rowGE, G, EMat, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, hconj_val]
      have hsum : ω * ω ^ 2 + ω * ω ^ 2 + ω * ω ^ 2 = 1 := by
        linear_combination 3 * hω3 + h2
      rw [hsum, htr_one]
    have hbil0 : (traceAlternatingBilinForm (ZMod 2) K ω (Fin 2 ⊕ Fin 1)) (rowGE 0)
        (∑ i : Fin 2, b i • rowGE i) = 0 := horth0
    have hbil1 : (traceAlternatingBilinForm (ZMod 2) K ω (Fin 2 ⊕ Fin 1)) (rowGE 1)
        (∑ i : Fin 2, b i • rowGE i) = 0 := horth1
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul] at hbil0 hbil1
    change b 0 • traceAlternatingInner (ZMod 2) K ω (rowGE 0) (rowGE 0) +
      b 1 • traceAlternatingInner (ZMod 2) K ω (rowGE 0) (rowGE 1) = 0 at hbil0
    change b 0 • traceAlternatingInner (ZMod 2) K ω (rowGE 1) (rowGE 0) +
      b 1 • traceAlternatingInner (ZMod 2) K ω (rowGE 1) (rowGE 1) = 0 at hbil1
    rw [h00, h01, smul_zero, zero_add, smul_eq_mul, mul_one] at hbil0
    rw [h10, h11, smul_zero, add_zero, smul_eq_mul, mul_one] at hbil1
    simp [hbil0, hbil1]
  have hd_sum : Set.hammingMinDist ((C ⊔ C : Submodule (ZMod 2) (Fin 2 → K)) : Set (Fin 2 → K)) +
      Set.hammingMinDist (E : Set (Fin 1 → K)) = 3 := by
    rw [sup_idem]
    have hdC : Set.hammingMinDist (C : Set (Fin 2 → K)) = 2 := by
      apply le_antisymm
      · have hG0 : G 0 ∈ C := Submodule.subset_span ⟨0, rfl⟩
        have hG0_ne : G 0 ≠ 0 :=
          fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [G] using congrFun h0 0)
        have hwt : hammingNorm (G 0) = 2 := by
          simp only [hammingNorm]
          have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ G 0 j ≠ 0) = Finset.univ := by
            ext j; fin_cases j <;> simp [G]
          rw [hfilt, Finset.card_univ, Fintype.card_fin]
        exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hG0 hG0_ne).trans hwt.le
      · have hC_ne : C.toAddSubgroup ≠ ⊥ := by
          intro hbot
          have hG0 : G 0 ∈ C := Submodule.subset_span ⟨0, rfl⟩
          have : G 0 = 0 := AddSubgroup.mem_bot.mp (hbot ▸ hG0)
          exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [G] using congrFun this 0)
        refine (Set.le_hammingMinDist_iff_hammingNorm hC_ne).mpr fun u hu hu_ne ↦ ?_
        obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp hu
        have hu0 : (∑ i : Fin 2, a i • G i) 0 = (∑ i : Fin 2, a i • G i) 1 := by
          simp [Fin.sum_univ_two, G]
        have hnz0 : (∑ i : Fin 2, a i • G i) 0 ≠ 0 := by
          intro h0
          apply hu_ne
          ext j; fin_cases j
          · exact h0
          · exact hu0.symm.trans h0
        have hnz1 : (∑ i : Fin 2, a i • G i) 1 ≠ 0 := hu0 ▸ hnz0
        have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ (∑ i : Fin 2, a i • G i) j ≠ 0) =
            Finset.univ := by
          ext j; fin_cases j
          · simpa [Fin.sum_univ_two] using hnz0
          · simpa [Fin.sum_univ_two] using hnz1
        change (Finset.univ.filter fun j : Fin 2 ↦ (∑ i : Fin 2, a i • G i) j ≠ 0).card ≥ 2
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
    have hdE : Set.hammingMinDist (E : Set (Fin 1 → K)) = 1 := by
      apply le_antisymm
      · have hE0 : EMat 0 ∈ E := Submodule.subset_span ⟨0, rfl⟩
        have hE0_ne : EMat 0 ≠ 0 :=
          fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [EMat] using congrFun h0 0)
        have hwt : hammingNorm (EMat 0) ≤ 1 :=
          (hammingNorm_le_card_fintype).trans (by simp)
        exact (Set.hammingMinDist_le_hammingNorm E.zero_mem hE0 hE0_ne).trans hwt
      · have hE_ne : E.toAddSubgroup ≠ ⊥ := by
          intro hbot
          have hE0 : EMat 0 ∈ E := Submodule.subset_span ⟨0, rfl⟩
          have : EMat 0 = 0 := AddSubgroup.mem_bot.mp (hbot ▸ hE0)
          exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [EMat] using congrFun this 0)
        refine (Set.le_hammingMinDist_iff_hammingNorm hE_ne).mpr fun u _ hu_ne ↦ ?_
        exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hu_ne)
    rw [hdC, hdE]
  let w : Fin 2 ⊕ Fin 1 → K := Sum.elim 0 (EMat 0)
  have hw_mem : w ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ Sum.elim (G i) 0) ⊔ Mₑ := by
    have heq : w = Sum.elim (G 0) 0 + rowGE 0 := by
      ext z
      rcases z with j | j
      · fin_cases j <;> simp [w, rowGE, G, EMat] <;> linear_combination -h2
      · fin_cases j; simp [w, rowGE, G, EMat]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩))
  have hw_not : w ∉ Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ Sum.elim (G i) 0) := by
    intro hw0
    obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp hw0
    have h0 := congrFun ha (Sum.inr 0)
    simp [w, EMat] at h0
  have hw_norm : hammingNorm w = 1 := by
    have hw_ne : w ≠ 0 :=
      fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [w, EMat] using congrFun h0 (Sum.inr 0))
    have hpos : 1 ≤ hammingNorm w := Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hw_ne)
    have hsub : (Finset.univ.filter fun z : Fin 2 ⊕ Fin 1 ↦ w z ≠ 0) ⊆ {Sum.inr 0} := by
      intro z hz
      obtain ⟨_, hne⟩ := Finset.mem_filter.mp hz
      rcases z with j | j
      · exact absurd (by simp [w]) hne
      · fin_cases j
        exact Finset.mem_singleton_self _
    have hle : hammingNorm w ≤ 1 := by
      change (Finset.univ.filter fun z : Fin 2 ⊕ Fin 1 ↦ w z ≠ 0).card ≤ 1
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  exact ⟨C, C, E, G, G, EMat, hG_li, rfl, hG_li, rfl, hE_li, rfl, hso, hacd, hd_sum,
    w, hw_mem, hw_not, hw_norm⟩

end Errata3b

end Papers.arxiv_2605_23119
