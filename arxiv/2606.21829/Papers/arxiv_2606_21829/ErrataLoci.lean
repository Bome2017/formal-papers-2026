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

public import Papers.arxiv_2606_21829.Errata

/-!
# Explicit Counterexamples for Source Discrepancies (Part II: Loci and Bounds)

This module proves explicit, standard-Lean-axioms-only counterexamples for the remaining
OTDE-level source discrepancies documented in `README.md` (`## Formalization Notes`):

4b. `⋂` vs `⋃` in `Ω(S)` (`GLV.tex:1378`) and `LSing(S)` (`GLV.tex:1029`): explicit
    `P = y₀ + t y₁ + y₀² + t^{10} y₁²` outside `V(Δ_{S_max})`, yet having infinitely many
    minimal Hahn and elementary solutions.
6. `rem:prop:ud`, `thm:crit_fin`, and `GLV.tex:1224` (`GLV.tex:726-793, 1224`):
   `P ∈ Y_{{0}}^{asymp} \ Y(S)` having infinitely many `R ∪ {q}` solutions.
7. Unminimal cardinality bound (`GLV.tex:822-829`): `1 + t + t² ∈ Sol₂(y₀ + y₂, [1])` has
   3 monomials exceeding `min 2 3 = 2`.
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

section LociAndBoundsCounterexamples

private lemma slopePart_single_add_single (a b : ℕ) (R : Finset ℕ) :
    slopePart (Finsupp.single a 1 + Finsupp.single b 1) R =
      slopePart (Finsupp.single a 1) R + slopePart (Finsupp.single b 1) R := by
  rw [slopePart_def, slopePart_def, slopePart_def, Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; split_ifs <;> simp

private lemma constPart_single_add_single (a b : ℕ) (R : Finset ℕ) :
    constPart (Finsupp.single a 1 + Finsupp.single b 1) R =
      constPart (Finsupp.single a 1) R + constPart (Finsupp.single b 1) R := by
  rw [constPart_def, constPart_def, constPart_def, Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; split_ifs <;> push_cast <;> ring

private lemma diffDeg_single_add_single (a b : ℕ) :
    diffDeg (Finsupp.single a 1 + Finsupp.single b 1) = 2 := by
  rw [diffDeg_def, Finsupp.sum_add_index']
  · simp [Finsupp.sum_single_index]
  · intro _; simp
  · intro _ _ _; ring

/-- Non-homogeneous support set `S = {y₀, y₁, y₀², y₁²}` of order `1` (`degSet = {1, 2}`,
`#S₁ = #S₂ = 2`). -/
noncomputable def errataSupportOmega : SupportSet where
  k := 1
  hk := by omega
  monomials := {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 0 2, Finsupp.single 1 2}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      [have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h.symm] <;> simp at this
  one_lt_card := by
    have hm0 : Finsupp.single 0 1 ∈ ({Finsupp.single 0 1, Finsupp.single 1 1,
        Finsupp.single 0 2, Finsupp.single 1 2} : Finset (ℕ →₀ ℕ)) := by simp
    have hm1 : Finsupp.single 1 1 ∈ ({Finsupp.single 0 1, Finsupp.single 1 1,
        Finsupp.single 0 2, Finsupp.single 1 2} : Finset (ℕ →₀ ℕ)) := by simp
    have hne : Finsupp.single 0 1 ≠ Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
    exact Finset.one_lt_card.mpr ⟨_, hm0, _, hm1, hne⟩
  order_le := by
    intro M hM i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl <;>
      · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
  exists_order_eq := ⟨Finsupp.single 1 1, by simp, by simp⟩

/-- Counterexample for `⋂` vs `⋃` in `Ω(S)` (`GLV.tex:1378`) and `LSing(S)` (`GLV.tex:1029`):
for `P = y₀ + t y₁ + y₀² + t^{10} y₁²`, `S_max = {y₀², y₁²}` does not bend (`P ∉ V(Δ_{S_max})`, so
`P ∉ ⋂_{d ∈ deg(S)} V(Δ_{S_d})`), yet `t^{1 + w} ∈ μ(HSol(P), [0]^c)` for all `w ≥ 0` and
`t^{1 + n} ∈ Sol₁(P)` for all `n : ℕ`. -/
theorem errata_omega_intersection :
    let P : errataSupportOmega.monomials → ℤ := fun M ↦
      if M.1 = Finsupp.single 1 1 then 1 else if M.1 = Finsupp.single 1 2 then 10 else 0
    (2 ∈ errataSupportOmega.degSet) ∧
    (¬ IsBendPoint (errataSupportOmega.degSlice 2).attach
      (discSliceHom errataSupportOmega (errataSupportOmega.degSlice 2)
        (errataSupportOmega.degSlice_subset 2) P)) ∧
    (P ∉ maxDegSingLocus errataSupportOmega) ∧
    (∀ w : ℝ, 0 ≤ w →
      HahnSeries.single (1 + w) (1 : BoolSemifield) ∈
        elemTailPart ℝ 1 (minSolSet (hahnSolSet P))) ∧
    (elemTailPart ℝ 1 (minSolSet (hahnSolSet P))).Infinite ∧
    (natElemSolSet P).Infinite := by
  intro P
  have hk1 : errataSupportOmega.k = 1 := rfl
  have he0 : Finsupp.single 0 1 ∈ errataSupportOmega.monomials := by simp [errataSupportOmega]
  have he1 : Finsupp.single 1 1 ∈ errataSupportOmega.monomials := by simp [errataSupportOmega]
  have he02 : Finsupp.single 0 2 ∈ errataSupportOmega.monomials := by simp [errataSupportOmega]
  have he12 : Finsupp.single 1 2 ∈ errataSupportOmega.monomials := by simp [errataSupportOmega]
  have h2_mem : 2 ∈ errataSupportOmega.degSet :=
    errataSupportOmega.mem_degSet_iff.mpr ⟨_, he02, diffDeg_single 0 2⟩
  have hmax : errataSupportOmega.maxDeg = 2 := by
    refine le_antisymm ?_
      ((diffDeg_single 0 2).symm.trans_le (errataSupportOmega.diffDeg_le_maxDeg he02))
    rw [errataSupportOmega.maxDeg_def, Finset.max'_le_iff]
    intro d hd
    obtain ⟨M, hM, rfl⟩ := errataSupportOmega.mem_degSet_iff.mp hd
    simp only [errataSupportOmega, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl <;> simp [diffDeg_single]
  have hnot_deg2 : ¬ IsBendPoint (errataSupportOmega.degSlice 2).attach
      (discSliceHom errataSupportOmega (errataSupportOmega.degSlice 2)
        (errataSupportOmega.degSlice_subset 2) P) := by
    rw [isBendPoint_iff]
    rintro ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
    have hm02 : Finsupp.single 0 2 ∈ errataSupportOmega.degSlice 2 :=
      errataSupportOmega.mem_degSlice_iff.mpr ⟨he02, diffDeg_single 0 2⟩
    have hval02 : discSliceHom errataSupportOmega (errataSupportOmega.degSlice 2)
        (errataSupportOmega.degSlice_subset 2) P ⟨Finsupp.single 0 2, hm02⟩ =
        ((2 : ℝ) : WithTop ℝ) := by
      rw [discSliceHom_apply, hk1]
      have hne1 : Finsupp.single 0 2 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
      have hne2 : Finsupp.single 0 2 ≠ Finsupp.single 1 2 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
      have hP : P ⟨Finsupp.single 0 2, errataSupportOmega.degSlice_subset 2 hm02⟩ = 0 := by
        simp [P, hne1, hne2]
      have hkw : kWeight 1 (Finsupp.single 0 2) = 2 := by
        rw [kWeight_def, Finsupp.sum_single_index (by simp)]; simp
      rw [hP, hkw]; simp
    have huniq' : ∀ M : errataSupportOmega.degSlice 2,
        discSliceHom errataSupportOmega (errataSupportOmega.degSlice 2)
          (errataSupportOmega.degSlice_subset 2) P M =
          (errataSupportOmega.degSlice 2).attach.inf
            (discSliceHom errataSupportOmega (errataSupportOmega.degSlice 2)
              (errataSupportOmega.degSlice_subset 2) P) →
        M = ⟨Finsupp.single 0 2, hm02⟩ := by
      intro M hM
      have hle : discSliceHom errataSupportOmega (errataSupportOmega.degSlice 2)
          (errataSupportOmega.degSlice_subset 2) P M ≤ ((2 : ℝ) : WithTop ℝ) :=
        hM ▸ (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 0 2, hm02⟩)).trans_eq hval02
      obtain ⟨hMm, hMd⟩ := errataSupportOmega.mem_degSlice_iff.mp M.2
      simp only [errataSupportOmega, Finset.mem_insert, Finset.mem_singleton] at hMm
      rcases hMm with h | h | h | h
      · rw [h, diffDeg_single] at hMd; omega
      · rw [h, diffDeg_single] at hMd; omega
      · exact Subtype.ext h
      · exfalso
        have hm12 : Finsupp.single 1 2 ∈ errataSupportOmega.degSlice 2 :=
          errataSupportOmega.mem_degSlice_iff.mpr ⟨he12, diffDeg_single 1 2⟩
        have hEq : M = ⟨Finsupp.single 1 2, hm12⟩ := Subtype.ext h
        rw [hEq, discSliceHom_apply, hk1] at hle
        have hne1 : Finsupp.single 1 2 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp at this
        have hP : P ⟨Finsupp.single 1 2, he12⟩ = 10 := by simp [P, hne1]
        have hkw : kWeight 1 (Finsupp.single 1 2) = 0 := by
          rw [kWeight_def, Finsupp.sum_single_index (by simp)]; simp
        rw [hP, hkw, WithTop.coe_le_coe] at hle; norm_num at hle
    exact hM12 ((huniq' M₁ h1).trans (huniq' M₂ h2).symm)
  have hnot_max : P ∉ maxDegSingLocus errataSupportOmega := by
    intro hmax_mem
    rw [mem_maxDegSingLocus_iff] at hmax_mem
    have hcast : ∀ (T₁ T₂ : Finset (ℕ →₀ ℕ)) (h1 : T₁ ⊆ errataSupportOmega.monomials)
        (h2 : T₂ ⊆ errataSupportOmega.monomials), T₁ = T₂ →
        IsBendPoint T₁.attach (discSliceHom errataSupportOmega T₁ h1 P) →
        IsBendPoint T₂.attach (discSliceHom errataSupportOmega T₂ h2 P) := by
      rintro T₁ T₂ h1 h2 rfl h; exact h
    exact hnot_deg2 (hcast errataSupportOmega.maxDegSlice (errataSupportOmega.degSlice 2)
      errataSupportOmega.maxDegSlice_subset (errataSupportOmega.degSlice_subset 2)
      (by rw [errataSupportOmega.maxDegSlice_def, hmax]) hmax_mem)
  have hsing_sol : ∀ w : ℝ, 0 ≤ w →
      HahnSeries.single (1 + w) (1 : BoolSemifield) ∈
        elemTailPart ℝ 1 (minSolSet (hahnSolSet P)) := by
    intro w hw
    let φ : HahnSeries ℝ BoolSemifield := HahnSeries.single (1 + w) 1
    have hni : ¬ IsInitNat ℝ 1 (1 + w) := by
      intro h; rcases isInitNat_real.mp h with ⟨n, hn, hEq⟩
      have hn0 : n = 0 := by omega
      subst hn0; simp at hEq; linarith
    have hbend : IsBendPoint errataSupportOmega.monomials.attach
        (realDeltaW errataSupportOmega P w) := by
      have hev0 : realDeltaW errataSupportOmega P w ⟨Finsupp.single 0 1, he0⟩ =
          ((1 + w : ℝ) : WithTop ℝ) := by
        have hne : Finsupp.single 0 1 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
        have hne2 : Finsupp.single 0 1 ≠ Finsupp.single 1 2 := fun h ↦ by
          have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
        have hkw : kWeight 1 (Finsupp.single 0 1) = 1 := by
          rw [kWeight_def, Finsupp.sum_single_index (by simp)]; simp
        rw [realDeltaW_apply, hk1, diffDeg_single, hkw, ← WithTop.coe_add]
        congr 1; simp [P, hne, hne2]
      have hev1 : realDeltaW errataSupportOmega P w ⟨Finsupp.single 1 1, he1⟩ =
          ((1 + w : ℝ) : WithTop ℝ) := by
        have hkw : kWeight 1 (Finsupp.single 1 1) = 0 := by
          rw [kWeight_def, Finsupp.sum_single_index (by simp)]; simp
        rw [realDeltaW_apply, hk1, diffDeg_single, hkw, ← WithTop.coe_add]
        congr 1; simp [P]
      have hev02 : realDeltaW errataSupportOmega P w ⟨Finsupp.single 0 2, he02⟩ =
          ((2 + 2 * w : ℝ) : WithTop ℝ) := by
        have hne1 : Finsupp.single 0 2 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
        have hne2 : Finsupp.single 0 2 ≠ Finsupp.single 1 2 := fun h ↦ by
          have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
        have hkw : kWeight 1 (Finsupp.single 0 2) = 2 := by
          rw [kWeight_def, Finsupp.sum_single_index (by simp)]; simp
        rw [realDeltaW_apply, hk1, diffDeg_single, hkw, ← WithTop.coe_add]
        congr 1; simp [P, hne1, hne2]
      have hev12 : realDeltaW errataSupportOmega P w ⟨Finsupp.single 1 2, he12⟩ =
          ((10 + 2 * w : ℝ) : WithTop ℝ) := by
        have hne1 : Finsupp.single 1 2 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp at this
        have hkw : kWeight 1 (Finsupp.single 1 2) = 0 := by
          rw [kWeight_def, Finsupp.sum_single_index (by simp)]; simp
        rw [realDeltaW_apply, hk1, diffDeg_single, hkw, ← WithTop.coe_add]
        congr 1; simp [P, hne1]
      have hinf : errataSupportOmega.monomials.attach.inf (realDeltaW errataSupportOmega P w) =
          ((1 + w : ℝ) : WithTop ℝ) := by
        apply le_antisymm
        · exact (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 0 1, he0⟩)).trans_eq hev0
        · refine Finset.le_inf fun M _ ↦ ?_
          have hm := M.2
          simp only [errataSupportOmega, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · have hEq : M = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h; rw [hEq, hev0]
          · have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h; rw [hEq, hev1]
          · have hEq : M = ⟨Finsupp.single 0 2, he02⟩ := Subtype.ext h
            rw [hEq, hev02, WithTop.coe_le_coe]; linarith
          · have hEq : M = ⟨Finsupp.single 1 2, he12⟩ := Subtype.ext h
            rw [hEq, hev12, WithTop.coe_le_coe]; linarith
      have hm01 : (⟨Finsupp.single 0 1, he0⟩ : errataSupportOmega.monomials) ≠
          ⟨Finsupp.single 1 1, he1⟩ := fun h ↦ by
        have := congrArg (fun z : errataSupportOmega.monomials ↦ z.1 0) h; simp at this
      rw [isBendPoint_iff, hinf]
      exact ⟨WithTop.coe_ne_top, ⟨Finsupp.single 0 1, he0⟩, Finset.mem_attach _ _,
        ⟨Finsupp.single 1 1, he1⟩, Finset.mem_attach _ _, hm01, hev0, hev1⟩
    have h0 : φ ≠ 0 := fun h ↦ one_ne_zero (HahnSeries.single_eq_zero_iff.mp h)
    have hord : φ.order = 1 + w := order_single one_ne_zero
    have hni' : ¬ IsInitNat ℝ 1 φ.order := hord ▸ hni
    have hpi : piK errataSupportOmega.k φ = φ := by
      rw [hk1]; have h := piK_of_not_isInitNat h0 hni'; rwa [hord] at h
    have hinit0 : initFinset errataSupportOmega.k φ = ∅ := by
      ext n; rw [hk1, mem_initFinset_iff, support_single_of_ne one_ne_zero, Set.mem_singleton_iff]
      simp only [Finset.notMem_empty, iff_false, nsmul_eq_mul, mul_one]
      rintro ⟨hnk, hn⟩
      exact hni (isInitNat_real.mpr ⟨n, hnk, hn.symm⟩)
    have htail0 : tailSeries errataSupportOmega.k φ = φ := by
      apply boolHahn_ext_of_support
      rw [hk1, support_tailSeries, support_single_of_ne one_ne_zero]
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hni⟩⟩
    have hel_elem : φ ∈ elemSolSet (AddMonoidHom.id ℝ) P := by
      rw [mem_elemSolSet_iff_discBendSet zero_lt_one shift_real_exists
        (AddMonoidHom.id ℝ) rfl hpi h0, hinit0, htail0, HahnSeries.orderTop_single one_ne_zero]
      have hid : WithTop.map (AddMonoidHom.id ℝ) ((1 + w : ℝ) : WithTop ℝ) =
          ((1 + w : ℝ) : WithTop ℝ) := rfl
      rw [hid, mem_discBendSet_iff]
      have hfn : discEval errataSupportOmega ∅ P ((1 + w : ℝ) : WithTop ℝ) =
          realDeltaW errataSupportOmega P w := by
        ext M
        have heq_w : (1 + w : ℝ) = (errataSupportOmega.k : ℝ) + w := by rw [hk1]; norm_num
        rw [discEval_apply, heq_w, evalAt_empty_add (k := errataSupportOmega.k) (w := w),
          realDeltaW_apply]
      rw [hfn]
      exact hbend
    have hel : φ ∈ hahnElemSolSet P := by
      rw [mem_hahnElemSolSet_iff, mem_hahnSolSet_iff]
      exact (mem_elemSolSet_iff _).mp hel_elem
    rw [← hk1, ← hahnElemSolSet_tail_eq_minSolSet, mem_elemTailPart_iff_ne_zero]
    exact ⟨hel, Or.inr (hk1.symm ▸ hni')⟩
  have hinf_hahn : (elemTailPart ℝ 1 (minSolSet (hahnSolSet P))).Infinite := by
    let f : ℝ → HahnSeries ℝ BoolSemifield := fun w ↦ HahnSeries.single (1 + w) 1
    have hsub : f '' Set.Ici 0 ⊆ elemTailPart ℝ 1 (minSolSet (hahnSolSet P)) := by
      rintro _ ⟨w, hw, rfl⟩; exact hsing_sol w hw
    have hinj : Set.InjOn f (Set.Ici 0) := by
      intro w₁ _ w₂ _ hEq
      have hsup := congrArg HahnSeries.support hEq
      rw [support_single_of_ne one_ne_zero, support_single_of_ne one_ne_zero,
        Set.singleton_eq_singleton_iff] at hsup
      linarith
    exact ((Set.Ici_infinite (0 : ℝ)).image hinj).mono hsub
  have hinf_nat : (natElemSolSet P).Infinite := by
    have hsub : (fun n : ℕ ↦ HahnSeries.single (1 + n) (1 : BoolSemifield)) '' Set.univ ⊆
        natElemSolSet P := by
      rintro _ ⟨n, _, rfl⟩
      have h_r := hsing_sol (n : ℝ) (Nat.cast_nonneg n)
      have h_el : HahnSeries.single (1 + (n : ℝ)) (1 : BoolSemifield) ∈ hahnElemSolSet P :=
        (mem_elemTailPart_iff.mp (hk1 ▸ hahnElemSolSet_tail_eq_minSolSet P ▸ h_r)).1
      have hEq : intToRealBool (natToIntBool (HahnSeries.single (1 + n) (1 : BoolSemifield))) =
          HahnSeries.single (1 + (n : ℝ)) 1 := by
        apply boolHahn_ext_of_support
        rw [support_intToRealBool, support_natToIntBool, support_single_of_ne one_ne_zero,
          support_single_of_ne one_ne_zero]
        ext r; simp [Nat.cast_add]
      exact (natToIntBool_mem_laurentElemSolSet_iff P _).mp
        ((intToRealBool_mem_hahnElemSolSet_iff P _).mp (hEq ▸ h_el))
    have hinj : Function.Injective
        (fun n : ℕ ↦ HahnSeries.single (1 + n) (1 : BoolSemifield)) := by
      intro a b hEq
      have hsup := congrArg HahnSeries.support hEq
      rw [support_single_of_ne one_ne_zero, support_single_of_ne one_ne_zero,
        Set.singleton_eq_singleton_iff] at hsup
      omega
    exact (Set.infinite_univ.image hinj.injOn).mono hsub
  exact ⟨h2_mem, hnot_deg2, hnot_max, hsing_sol, hinf_hahn, hinf_nat⟩

/-- Non-homogeneous support set `S = {y₀ y₁, y₁², y₂}` of order `2` for
`rem:prop:ud` / `thm:crit_fin`. -/
noncomputable def errataSupportUD : SupportSet where
  k := 2
  hk := by omega
  monomials := {Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2, Finsupp.single 2 1}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      [have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm] <;> simp at this
  one_lt_card := by
    have hm1 : Finsupp.single 1 2 ∈ ({Finsupp.single 0 1 + Finsupp.single 1 1,
        Finsupp.single 1 2, Finsupp.single 2 1} : Finset (ℕ →₀ ℕ)) := by simp
    have hm2 : Finsupp.single 2 1 ∈ ({Finsupp.single 0 1 + Finsupp.single 1 1,
        Finsupp.single 1 2, Finsupp.single 2 1} : Finset (ℕ →₀ ℕ)) := by simp
    have hne : Finsupp.single 1 2 ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h; simp at this
    exact Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne⟩
  order_le := by
    intro M hM i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl
    · rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h <;>
        have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset h) <;> omega
    · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
    · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
  exists_order_eq := ⟨Finsupp.single 2 1, by simp, by simp⟩

/-- Counterexample for `rem:prop:ud` (`GLV.tex:726-733`), `thm:crit_fin` (`GLV.tex:781-793`), and
`GLV.tex:1224` (missing `Y_R^{asymp}`): for `S = {y₀ y₁, y₁², y₂}` and `P = y₀ y₁ + t⁵ y₁² + t y₂`,
`P ∉ Y_R` for all `R` (so `P ∉ ⋃_R Y_R`) and `P ∉ V(Δ_{S_min})`, yet `P ∈ Y_{{0}}^{asymp}` and
`{0, q} ∈ Sol₂(P, [1])` for all integer `q ≥ 2`, making `Sol₂(P)` infinite. -/
theorem errata_rem_ud_and_crit_fin :
    let P : errataSupportUD.monomials → ℤ := fun M ↦
      if M.1 = Finsupp.single 1 2 then 5 else if M.1 = Finsupp.single 2 1 then 1 else 0
    (P ∉ singInitLocus errataSupportUD) ∧
    (P ∉ minDegSingLocus errataSupportUD) ∧
    (P ∈ asympInitDiscLocus errataSupportUD {0}) ∧
    (∀ q : ℕ, 2 ≤ q → pairToBoolHahn ℕ {0} (WithTop.some q) ∈ natElemSolSet P) ∧
    (natElemSolSet P).Infinite := by
  intro P
  have hk2 : errataSupportUD.k = 2 := rfl
  have he01 : Finsupp.single 0 1 + Finsupp.single 1 1 ∈ errataSupportUD.monomials := by
    simp [errataSupportUD]
  have he12 : Finsupp.single 1 2 ∈ errataSupportUD.monomials := by simp [errataSupportUD]
  have he21 : Finsupp.single 2 1 ∈ errataSupportUD.monomials := by simp [errataSupportUD]
  have hne01_12 : Finsupp.single 0 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 2 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
  have hne01_21 : Finsupp.single 0 1 + Finsupp.single 1 1 ≠ Finsupp.single 2 1 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
  have hne12_21 : Finsupp.single 1 2 ≠ Finsupp.single 2 1 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h; simp at this
  have hnot_Y : P ∉ singInitLocus errataSupportUD := by
    rw [mem_singInitLocus_iff]
    rintro ⟨R, hR, hPR⟩
    obtain ⟨hRk, hRne⟩ := mem_nonemptyInitSubsets_iff.mp hR
    rw [mem_discInfBendLocus_iff, isBendPoint_iff] at hPR
    rcases hPR with ⟨hne_top, M₁, _, M₂, _, hM12, h1, h2⟩
    have hR01 : ∀ x ∈ R, x = 0 ∨ x = 1 := fun x hx ↦ by
      have hxr := Finset.mem_range.mp (hRk hx); rw [hk2] at hxr; omega
    by_cases h1mem : 1 ∈ R
    · have hmin_ge1 : (R.filter (1 ≤ ·)).min' ⟨1, Finset.mem_filter.mpr ⟨h1mem, le_rfl⟩⟩ = 1 := by
        apply le_antisymm
        · exact Finset.min'_le _ 1 (Finset.mem_filter.mpr ⟨h1mem, le_rfl⟩)
        · refine Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_filter.mp hx).2
      have hne1 : (R.filter (1 ≤ ·)).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1mem, le_rfl⟩⟩
      have hne2 : ¬ (R.filter (2 ≤ ·)).Nonempty := by
        rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx
        rcases hR01 x hx.1 with rfl | rfl <;> omega
      have hsl01 : slopePart (Finsupp.single 0 1 + Finsupp.single 1 1) R = 0 := by
        rw [slopePart_single_add_single, slopePart_def, slopePart_def,
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp [hRne, hne1]
      have hsl12 : slopePart (Finsupp.single 1 2) R = 0 := by
        rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hne1]
      have hsl21 : slopePart (Finsupp.single 2 1) R = 1 := by
        rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hne2]
      have hev12 : discEval errataSupportUD R P ⊤ ⟨Finsupp.single 1 2, he12⟩ =
          ((5 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_top]
        have hc12 : constPart (Finsupp.single 1 2) R = 0 := by
          rw [constPart_def, Finsupp.sum_single_index (by simp)]; simp [hne1, hmin_ge1]
        simp [P, hsl12, hc12]
      have hev21 : discEval errataSupportUD R P ⊤ ⟨Finsupp.single 2 1, he21⟩ = ⊤ := by
        rw [discEval_apply, evalAt_top]; simp [hsl21]
      have hc01 : constPart (Finsupp.single 0 1 + Finsupp.single 1 1) R =
          (if 0 ∈ R then 0 else 1) := by
        rw [constPart_single_add_single, constPart_def, constPart_def,
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp only [Nat.zero_le, Finset.filter_true, hRne, ↓reduceDIte, hne1]
        split_ifs with h0
        · have hmin0 : R.min' hRne = 0 :=
            le_antisymm (Finset.min'_le _ 0 h0) (Finset.le_min' _ _ _ fun x _ ↦ Nat.zero_le x)
          rw [hmin0, hmin_ge1]; norm_num
        · have hmin0 : R.min' hRne = 1 := by
            apply le_antisymm (Finset.min'_le _ 1 h1mem)
            refine Finset.le_min' _ _ _ fun x hx ↦ ?_
            rcases hR01 x hx with rfl | rfl
            · exact absurd hx h0
            · exact le_rfl
          rw [hmin0, hmin_ge1]; norm_num
      have hev01 : discEval errataSupportUD R P ⊤
          ⟨Finsupp.single 0 1 + Finsupp.single 1 1, he01⟩ =
          (((if 0 ∈ R then (0 : ℤ) else 1 : ℤ) : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_top]; simp [P, hne01_12, hne01_21, hsl01, hc01]
      have huniq : ∀ M : errataSupportUD.monomials,
          discEval errataSupportUD R P ⊤ M =
            errataSupportUD.monomials.attach.inf (discEval errataSupportUD R P ⊤) →
          M = ⟨Finsupp.single 0 1 + Finsupp.single 1 1, he01⟩ := by
        intro M hM
        have hle : discEval errataSupportUD R P ⊤ M ≤
            (((if 0 ∈ R then (0 : ℤ) else 1 : ℤ) : ℝ) : WithTop ℝ) :=
          hM ▸ (Finset.inf_le (Finset.mem_attach _
            ⟨Finsupp.single 0 1 + Finsupp.single 1 1, he01⟩)).trans_eq hev01
        have hm := M.2
        simp only [errataSupportUD, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Subtype.ext h
        · exfalso; have hEq : M = ⟨Finsupp.single 1 2, he12⟩ := Subtype.ext h
          rw [hEq, hev12, WithTop.coe_le_coe] at hle
          split_ifs at hle <;> norm_num at hle
        · exfalso; have hEq : M = ⟨Finsupp.single 2 1, he21⟩ := Subtype.ext h
          rw [hEq, hev21] at hle; simp at hle
      exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
    · have hne1 : ¬ (R.filter (1 ≤ ·)).Nonempty := by
        rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx
        rcases hR01 x hx.1 with rfl | rfl
        · omega
        · exact h1mem hx.1
      have hne2 : ¬ (R.filter (2 ≤ ·)).Nonempty := by
        rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx
        rcases hR01 x hx.1 with rfl | rfl <;> omega
      have htop_all : ∀ M : errataSupportUD.monomials,
          discEval errataSupportUD R P ⊤ M = ⊤ := by
        intro M
        have hm := M.2
        simp only [errataSupportUD, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · have hEq : M = ⟨Finsupp.single 0 1 + Finsupp.single 1 1, he01⟩ := Subtype.ext h
          rw [hEq, discEval_apply, evalAt_top]
          have hsl : slopePart (Finsupp.single 0 1 + Finsupp.single 1 1) R ≠ 0 := by
            rw [slopePart_single_add_single, slopePart_def, slopePart_def,
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
            simp [hRne, hne1]
          simp [hsl]
        · have hEq : M = ⟨Finsupp.single 1 2, he12⟩ := Subtype.ext h
          rw [hEq, discEval_apply, evalAt_top]
          have hsl : slopePart (Finsupp.single 1 2) R = 2 := by
            rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hne1]
          simp [hsl]
        · have hEq : M = ⟨Finsupp.single 2 1, he21⟩ := Subtype.ext h
          rw [hEq, discEval_apply, evalAt_top]
          have hsl : slopePart (Finsupp.single 2 1) R = 1 := by
            rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hne2]
          simp [hsl]
      have hinf_top : errataSupportUD.monomials.attach.inf (discEval errataSupportUD R P ⊤) = ⊤ :=
        top_unique (Finset.le_inf fun M _ ↦ le_of_eq (htop_all M).symm)
      exact hne_top hinf_top
  have hnot_min : P ∉ minDegSingLocus errataSupportUD := by
    have hmin_eq : errataSupportUD.minDeg = 1 := by
      refine le_antisymm ?_ errataSupportUD.minDeg_pos
      exact (errataSupportUD.minDeg_le_diffDeg he21).trans_eq (diffDeg_single 2 1)
    have hslice_sub : errataSupportUD.minDegSlice ⊆ {Finsupp.single 2 1} := by
      intro M hM
      obtain ⟨hMm, hMd⟩ := errataSupportUD.mem_minDegSlice_iff.mp hM
      rw [hmin_eq] at hMd
      simp only [errataSupportUD, Finset.mem_insert, Finset.mem_singleton] at hMm
      rcases hMm with rfl | rfl | rfl
      · rw [diffDeg_single_add_single] at hMd; omega
      · rw [diffDeg_single] at hMd; omega
      · exact Finset.mem_singleton_self _
    have hc : errataSupportUD.minDegSlice.card ≤ 1 :=
      (Finset.card_le_card hslice_sub).trans (by simp)
    rw [minDegSingLocus_eq_empty_of_card_le_one hc]
    exact Set.notMem_empty P
  have hq_sol : ∀ q : ℕ, 2 ≤ q →
      pairToBoolHahn ℕ {0} (WithTop.some q) ∈ natElemSolSet P := by
    intro q hq
    have hRk : ({0} : Finset ℕ) ⊆ Finset.range 2 := by
      intro n hn; rw [Finset.mem_singleton] at hn; subst hn; simp
    rw [pairToBoolHahn_coe_mem_natElemSolSet_iff P hRk hq, mem_discBendSet_iff]
    rw [isBendPoint_iff]
    have hne1 : ¬ (({0} : Finset ℕ).filter (1 ≤ ·)).Nonempty := by
      rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
    have hne2 : ¬ (({0} : Finset ℕ).filter (2 ≤ ·)).Nonempty := by
      rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
    have hev01 : discEval errataSupportUD {0} P ((q : ℝ) : WithTop ℝ)
        ⟨Finsupp.single 0 1 + Finsupp.single 1 1, he01⟩ =
        (((q : ℝ) - 1 : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_coe]
      have hc : constPart (Finsupp.single 0 1 + Finsupp.single 1 1) ({0} : Finset ℕ) = -1 := by
        rw [constPart_single_add_single, constPart_def, constPart_def,
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp [hne1]
      have hsl : slopePart (Finsupp.single 0 1 + Finsupp.single 1 1) ({0} : Finset ℕ) = 1 := by
        rw [slopePart_single_add_single, slopePart_def, slopePart_def,
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp [hne1]
      rw [← WithTop.coe_add]
      congr 1; simp [P, hne01_12, hne01_21, hc, hsl]; ring
    have hev21 : discEval errataSupportUD {0} P ((q : ℝ) : WithTop ℝ)
        ⟨Finsupp.single 2 1, he21⟩ = (((q : ℝ) - 1 : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_coe]
      have hc : constPart (Finsupp.single 2 1) ({0} : Finset ℕ) = -2 := by
        rw [constPart_def, Finsupp.sum_single_index (by simp)]; simp [hne2]
      have hsl : slopePart (Finsupp.single 2 1) ({0} : Finset ℕ) = 1 := by
        rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hne2]
      simp only [P, hne12_21.symm, ↓reduceIte, Int.cast_one, hc, hsl, Int.cast_neg,
        Int.cast_ofNat, Nat.cast_one, one_mul, ← WithTop.coe_add]
      congr 1; ring
    have hev12 : discEval errataSupportUD {0} P ((q : ℝ) : WithTop ℝ)
        ⟨Finsupp.single 1 2, he12⟩ = (((5 : ℝ) + 2 * ((q : ℝ) - 1) : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_coe]
      have hc : constPart (Finsupp.single 1 2) ({0} : Finset ℕ) = -2 := by
        rw [constPart_def, Finsupp.sum_single_index (by simp)]; simp [hne1]
      have hsl : slopePart (Finsupp.single 1 2) ({0} : Finset ℕ) = 2 := by
        rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hne1]
      simp only [P, ↓reduceIte, Int.cast_ofNat, hc, hsl, Int.cast_neg, Nat.cast_ofNat,
        ← WithTop.coe_add]
      congr 1; ring
    have hinf : errataSupportUD.monomials.attach.inf
        (discEval errataSupportUD {0} P ((q : ℝ) : WithTop ℝ)) =
        (((q : ℝ) - 1 : ℝ) : WithTop ℝ) := by
      apply le_antisymm
      · exact (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 2 1, he21⟩)).trans_eq hev21
      · refine Finset.le_inf fun M _ ↦ ?_
        have hm := M.2
        simp only [errataSupportUD, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · have hEq : M = ⟨Finsupp.single 0 1 + Finsupp.single 1 1, he01⟩ := Subtype.ext h
          rw [hEq, hev01]
        · have hEq : M = ⟨Finsupp.single 1 2, he12⟩ := Subtype.ext h
          rw [hEq, hev12, WithTop.coe_le_coe]
          have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith
        · have hEq : M = ⟨Finsupp.single 2 1, he21⟩ := Subtype.ext h
          rw [hEq, hev21]
    have hm01_21 : (⟨Finsupp.single 0 1 + Finsupp.single 1 1, he01⟩ :
        errataSupportUD.monomials) ≠ ⟨Finsupp.single 2 1, he21⟩ := fun h ↦
      hne01_21 (congrArg Subtype.val h)
    rw [hinf]
    exact ⟨WithTop.coe_ne_top, ⟨Finsupp.single 0 1 + Finsupp.single 1 1, he01⟩,
      Finset.mem_attach _ _, ⟨Finsupp.single 2 1, he21⟩, Finset.mem_attach _ _, hm01_21,
      hev01, hev21⟩
  have h_asymp : P ∈ asympInitDiscLocus errataSupportUD {0} := by
    have hRk : ({0} : Finset ℕ) ⊆ Finset.range 2 := by
      intro n hn; rw [Finset.mem_singleton] at hn; subst hn; simp
    exact (mem_asympInitDiscLocus_iff_eventually_sol P hRk).2.mpr ⟨2, hq_sol⟩
  have h_inf : (natElemSolSet P).Infinite := by
    let f : ℕ → HahnSeries ℕ BoolSemifield := fun q ↦ pairToBoolHahn ℕ {0} (WithTop.some q)
    have hsub : f '' Set.Ici 2 ⊆ natElemSolSet P := by
      rintro _ ⟨q, hq, rfl⟩; exact hq_sol q hq
    have hinj : Set.InjOn f (Set.Ici 2) := by
      intro q₁ hq₁ q₂ hq₂ hEq
      have hq1_ge : 2 ≤ q₁ := hq₁
      have hq2_ge : 2 ≤ q₂ := hq₂
      have hsup := congrArg HahnSeries.support hEq
      rw [support_pairToBoolHahn_coe, support_pairToBoolHahn_coe] at hsup
      have hmem : q₁ ∈ insert q₂ ((fun n : ℕ ↦ n • (1 : ℕ)) '' ({0} : Finset ℕ)) := by
        rw [← hsup]; exact Or.inl rfl
      rcases hmem with h | ⟨n, hn, hnEq⟩
      · exact h
      · simp only [Finset.mem_coe, Finset.mem_singleton] at hn
        subst hn; simp at hnEq; omega
    exact ((Set.Ici_infinite 2).image hinj).mono hsub
  exact ⟨hnot_Y, hnot_min, h_asymp, hq_sol, h_inf⟩

/-- Support set `S = {y₀, y₂}` of order `2` (used for `Prop L822` and `IsHahnHomRegular`). -/
noncomputable def errataSupportPairY0Y2 : SupportSet where
  k := 2
  hk := by omega
  monomials := {Finsupp.single 0 1, Finsupp.single 2 1}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h
    · have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm; simp at this
    · have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm; simp at this
  one_lt_card := by
    have hne : Finsupp.single 0 1 ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
    rw [Finset.card_pair hne]; omega
  order_le := by
    intro M hM i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl <;>
      · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
  exists_order_eq := ⟨Finsupp.single 2 1, by simp, by simp⟩

@[simp]
theorem errataSupportPairY0Y2_k : errataSupportPairY0Y2.k = 2 := by rfl

@[simp]
theorem errataSupportPairY0Y2_monomials :
    errataSupportPairY0Y2.monomials = {Finsupp.single 0 1, Finsupp.single 2 1} := by
  rfl

/-- Counterexample to `Prop L822` (`GLV.tex:822-829`): for `S = {y₀, y₂}` (`k = 2`) and
`P = y₀ + y₂`, the unminimal elementary solution `φ = 1 + t + t² ∈ Sol₂(P, [1])` has 3 monomials,
exceeding `min (max_{M₁ ≠ M₂} (#Supp(M₁) + #Supp(M₂))) (k + 1) = 2`. -/
theorem errata_cardinality_bound_unminimal :
    let P : errataSupportPairY0Y2.monomials → ℤ := fun _ ↦ 0
    let φ : HahnSeries ℕ BoolSemifield := ofFinset ℕ {0, 1, 2}
    φ ∈ elemInitPart ℕ 2 (natElemSolSet P) ∧
    maxPairSupportSum errataSupportPairY0Y2 = 2 ∧
    φ.support.ncard = 3 ∧
    ¬ (φ.support.ncard ≤
      min (maxPairSupportSum errataSupportPairY0Y2) (errataSupportPairY0Y2.k + 1)) := by
  intro P φ
  have hk2 : errataSupportPairY0Y2.k = 2 := rfl
  have he0 : Finsupp.single 0 1 ∈ errataSupportPairY0Y2.monomials := by simp [errataSupportPairY0Y2]
  have he2 : Finsupp.single 2 1 ∈ errataSupportPairY0Y2.monomials := by simp [errataSupportPairY0Y2]
  have hne02 : (⟨Finsupp.single 0 1, he0⟩ : errataSupportPairY0Y2.monomials) ≠
      ⟨Finsupp.single 2 1, he2⟩ := fun h ↦ by
    have := congrArg (fun z : errataSupportPairY0Y2.monomials ↦ z.1 0) h; simp at this
  have hpi : piK 2 φ = φ := by
    have hRk : ({0, 1} : Finset ℕ) ⊆ Finset.range 2 := fun n hn ↦ by simp at hn ⊢; omega
    have hEq : φ = pairToBoolHahn ℕ {0, 1} (WithTop.some 2) := by
      apply boolHahn_ext_of_support
      rw [support_ofFinset, support_pairToBoolHahn_coe]
      ext n; simp; omega
    rw [hEq]
    exact piK_pairToBoolHahn_coe hRk (by simp [isInitNat_nat]) (fun n hn ↦ by simp at hn ⊢; omega)
  have hsol : φ ∈ natElemSolSet P := by
    rw [mem_natElemSolSet_iff, hk2, mem_natSolSet_iff, mem_tropSolSet_iff, isBendPoint_iff]
    have h0_mem : 0 ∈ φ.support := by rw [support_ofFinset]; simp
    have hder0 : (tropDeriv^[0] φ).orderTop = ((0 : ℕ) : WithTop ℕ) :=
      HahnSeries.orderTop_eq_of_le h0_mem fun _ _ ↦ Nat.zero_le _
    have hder2 : (tropDeriv^[2] φ).orderTop = ((0 : ℕ) : WithTop ℕ) := by
      have hm : 0 ∈ (tropDeriv^[2] φ).support := by
        rw [mem_support_iterate_tropDeriv]
        refine ⟨by rw [support_ofFinset]; simp, fun m hm hEq ↦ ?_⟩
        simp only [smul_eq_mul, mul_one, zero_add] at hEq; omega
      exact HahnSeries.orderTop_eq_of_le hm fun _ _ ↦ Nat.zero_le _
    have ht0 : otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ ⟨Finsupp.single 0 1, he0⟩ =
        ((0 : ℝ) : WithTop ℝ) := by
      rw [otdeTermOrd_apply, diffMonomialEval_single, pow_one, hder0]
      simp [P]
    have ht2 : otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ ⟨Finsupp.single 2 1, he2⟩ =
        ((0 : ℝ) : WithTop ℝ) := by
      rw [otdeTermOrd_apply, diffMonomialEval_single, pow_one, hder2]
      simp [P]
    have hinf : errataSupportPairY0Y2.monomials.attach.inf
        (otdeTermOrd (Nat.castAddMonoidHom ℝ) P φ) = ((0 : ℝ) : WithTop ℝ) := by
      apply le_antisymm
      · exact (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 0 1, he0⟩)).trans_eq ht0
      · refine Finset.le_inf fun M _ ↦ ?_
        have hm := M.2
        simp only [errataSupportPairY0Y2, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · have hEq : M = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h; rw [hEq, ht0]
        · have hEq : M = ⟨Finsupp.single 2 1, he2⟩ := Subtype.ext h; rw [hEq, ht2]
    exact ⟨⟨by rw [hinf]; exact WithTop.coe_ne_top, ⟨Finsupp.single 0 1, he0⟩,
      Finset.mem_attach _ _, ⟨Finsupp.single 2 1, he2⟩, Finset.mem_attach _ _, hne02,
      ht0.trans hinf.symm, ht2.trans hinf.symm⟩, hpi⟩
  have h0_mem : 0 ∈ φ.support := by rw [support_ofFinset]; simp
  have hne : φ ≠ 0 := fun h ↦ by rw [h, support_zero] at h0_mem; exact h0_mem
  have hord0 : φ.order = 0 := by
    have ht := HahnSeries.orderTop_eq_of_le h0_mem fun _ _ ↦ Nat.zero_le _
    exact WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero hne).trans ht)
  have hinit : φ ∈ elemInitPart ℕ 2 (natElemSolSet P) :=
    (mem_elemInitPart_of_ne_zero hne).mpr ⟨hsol, isInitNat_nat.mpr (by rw [hord0]; omega)⟩
  have hmax_sum : maxPairSupportSum errataSupportPairY0Y2 = 2 := by
    have hcard_single : ∀ a : ℕ, (Finsupp.single a 1).support.card = 1 := fun a ↦ by
      have hs : (Finsupp.single a 1).support = {a} := by
        ext x; simp
      rw [hs, Finset.card_singleton]
    rw [maxPairSupportSum_def]
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro ⟨M₁, M₂⟩ hM
      rw [Finset.mem_product] at hM
      split_ifs
      · omega
      · have hc : ∀ M ∈ errataSupportPairY0Y2.monomials, M.support.card = 1 := fun M hMm ↦ by
          simp only [errataSupportPairY0Y2, Finset.mem_insert, Finset.mem_singleton] at hMm
          rcases hMm with rfl | rfl <;> exact hcard_single _
        rw [hc M₁ hM.1, hc M₂ hM.2]
    · have hsup := Finset.le_sup (f := fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦
          if p.1 = p.2 then 0 else p.1.support.card + p.2.support.card)
        (Finset.mem_product.mpr ⟨he0, he2⟩ :
          (Finsupp.single 0 1, Finsupp.single 2 1) ∈
            errataSupportPairY0Y2.monomials ×ˢ errataSupportPairY0Y2.monomials)
      have hne' : Finsupp.single 0 1 ≠ Finsupp.single 2 1 := fun h ↦ hne02 (Subtype.ext h)
      dsimp only at hsup
      simp only [hne', ↓reduceIte, hcard_single 0, hcard_single 2] at hsup
      exact hsup
  have hncard : φ.support.ncard = 3 := by
    rw [support_ofFinset, Set.ncard_coe_finset]; decide
  refine ⟨hinit, hmax_sum, hncard, ?_⟩
  rw [hmax_sum, hncard, hk2]; norm_num

end LociAndBoundsCounterexamples

end Papers.arxiv_2606_21829
