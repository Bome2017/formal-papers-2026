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

public import Papers.arxiv_2606_21829.OADEAndGerms

/-!
# Explicit Counterexample for OADE Tropicalization Discrepancy (Erratum 5)

This module proves an explicit, standard-Lean-axioms-only counterexample to the unguarded
statements of `prop:trop_Hahn` (`GLV.tex:1406-1449`) and `thm:app_tropical_Painleve`
(`GLV.tex:53, 65, 140, 852, 1437-1450`):

For `𝔓 = y₁ + t y₁²` (with `S = {y₁, y₁²}`, `S.minOrder = 1`, `P = trop(𝔓) = y₁ + t y₁²`) and the
constant holomorphic germ `Φ = 1`, we have `𝔓(1) = 0` (so `1 ∈ HSol(𝔓)` and `0 ∈ S(𝔓, 0)`), yet:
1. `Supp(1) = 1 ∉ HSol(trop(𝔓))` (`ord_t(P(1)) = ⊤`), refuting unguarded `prop:trop_Hahn`;
2. no `φ ∈ HSol(trop(𝔓))` (hence no `φ ∈ HSol₁(trop(𝔓))`) has `ord_t(φ) = 0`, refuting
   unguarded `S(𝔓, 0) ⊆ ord_t(HSol_k(trop(𝔓)))` in `thm:app_tropical_Painleve`.
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

section OADECounterexample

/-- Support set `S = {y₁, y₁²}` of order `1` with `S.minOrder = 1`. -/
noncomputable def errataOadeSupport : SupportSet where
  k := 1
  hk := by omega
  monomials := {Finsupp.single 1 1, Finsupp.single 1 2}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;>
      have h1 := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h.symm <;> simp at h1
  one_lt_card := by
    have hne : Finsupp.single 1 1 ≠ Finsupp.single 1 2 := fun h ↦ by
      have h1 := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp at h1
    rw [Finset.card_pair hne]; omega
  order_le := by
    intro M hM i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl <;>
      · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
  exists_order_eq := ⟨Finsupp.single 1 1, Finset.mem_insert_self _ _, by simp⟩

@[simp]
theorem errataOadeSupport_k : errataOadeSupport.k = 1 := by rfl

@[simp]
theorem errataOadeSupport_monomials :
    errataOadeSupport.monomials = {Finsupp.single 1 1, Finsupp.single 1 2} := by rfl

/-- The OADE `𝔓 = y₁ + t y₁²` over `ℂ⟦t⟧ ⊆ ℂ⸨t⸩`. -/
noncomputable def errataOade : OADE where
  support := errataOadeSupport
  coeff M := if M.1 = Finsupp.single 1 1 then (1 : LaurentSeries ℂ) else single 1 (1 : ℂ)
  coeff_ne_zero M := by
    split_ifs
    · exact one_ne_zero
    · exact single_ne_zero one_ne_zero

theorem errataOade_support_eq : errataOade.support = errataOadeSupport := by rfl

private lemma errataOade_coeff (M : errataOade.support.monomials) :
    errataOade.coeff M =
      if M.1 = Finsupp.single 1 1 then (1 : LaurentSeries ℂ) else single 1 (1 : ℂ) := by
  rfl

/-- Counterexample to unguarded `prop:trop_Hahn` (`GLV.tex:1406-1449`) and
`thm:app_tropical_Painleve` (`GLV.tex:53, 65, 140, 852, 1437-1450`): for `𝔓 = y₁ + t y₁²` and the
convergent constant solution `Φ = 1`, we have `𝔓(1) = 0` and `0 ∈ S(𝔓, 0)`, yet
`Supp(1) ∉ HSol(trop(𝔓))` and `0 ∉ ord_t(HSol(trop(𝔓)))`, so
`S(𝔓, 0) ⊈ ord_t(HSol_1(trop(𝔓)))`. -/
theorem errata_prop_trop_Hahn_and_painleve :
    let Φ : HahnSeries ℝ ℂ := 1
    IsConvergentHahn Φ ∧
    Φ ∈ hahnAlgSolSet errataOade ∧
    (0 : ℝ) ∈ oadeOrders errataOade ∧
    errataOade.support.minOrder = 1 ∧
    suppMap ℝ ℂ Φ ∉ hahnSolSet (tropOADE errataOade) ∧
    (0 : ℝ) ∉ { r : ℝ | ∃ φ ∈ hahnSolSet (tropOADE errataOade),
      φ.orderTop = (r : WithTop ℝ) } ∧
    ¬ (oadeOrders errataOade ⊆
      { r : ℝ | ∃ φ ∈ elemSolSet (AddMonoidHom.id ℝ) (tropOADE errataOade),
        φ.orderTop = (r : WithTop ℝ) }) := by
  intro Φ
  have hΦ_conv : IsConvergentHahn Φ := by
    change IsConvergentHahn (1 : HahnSeries ℝ ℂ)
    rw [← single_zero_one]
    exact isConvergentHahn_single 0 1
  have hderiv1 : realHahnDeriv Φ = 0 := realHahnDeriv.map_one_eq_zero
  have heval_zero : ∀ M : errataOade.support.monomials,
      evalRealHahnMonomial M.1 Φ = 0 := by
    intro M
    have hm : M.1 ∈ ({Finsupp.single 1 1, Finsupp.single 1 2} : Finset (ℕ →₀ ℕ)) := M.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h <;> rw [h, evalRealHahnMonomial_single, Function.iterate_one, hderiv1]
    · simp
    · simp
  have hΦ_sol : Φ ∈ hahnAlgSolSet errataOade := by
    rw [mem_hahnAlgSolSet_iff, evalOADE_def]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    rw [heval_zero M, mul_zero]
  have hΦ_ord : Φ.orderTop = ((0 : ℝ) : WithTop ℝ) := by
    change (1 : HahnSeries ℝ ℂ).orderTop = ((0 : ℝ) : WithTop ℝ)
    simp
  have h0_mem : (0 : ℝ) ∈ oadeOrders errataOade := mem_oadeOrders_iff.mpr ⟨Φ, hΦ_sol, hΦ_ord⟩
  have hminOrd : errataOade.support.minOrder = 1 := by
    rw [errataOade_support_eq]
    obtain ⟨M, hM, hEq⟩ := errataOadeSupport.exists_eq_minOrder
    rw [← hEq]
    rw [errataOadeSupport_monomials] at hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl <;> simp [diffOrder_single]
  have he1 : Finsupp.single 1 1 ∈ errataOade.support.monomials := by
    change Finsupp.single 1 1 ∈ ({Finsupp.single 1 1, Finsupp.single 1 2} : Finset (ℕ →₀ ℕ))
    simp
  have he2 : Finsupp.single 1 2 ∈ errataOade.support.monomials := by
    change Finsupp.single 1 2 ∈ ({Finsupp.single 1 1, Finsupp.single 1 2} : Finset (ℕ →₀ ℕ))
    simp
  have hne12 : (⟨Finsupp.single 1 1, he1⟩ : errataOade.support.monomials) ≠
      ⟨Finsupp.single 1 2, he2⟩ := fun h ↦ by
    have := congrArg (fun z : errataOade.support.monomials ↦ z.1 1) h; simp at this
  have htrop1 : tropOADE errataOade ⟨Finsupp.single 1 1, he1⟩ = 0 := by
    rw [tropOADE_apply, errataOade_coeff]; simp
  have htrop2 : tropOADE errataOade ⟨Finsupp.single 1 2, he2⟩ = 1 := by
    have hne : Finsupp.single 1 2 ≠ Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp at this
    rw [tropOADE_apply, errataOade_coeff]
    simp [hne, HahnSeries.order_single one_ne_zero]
  have hno_sol : (0 : ℝ) ∉ { r : ℝ | ∃ φ ∈ hahnSolSet (tropOADE errataOade),
      φ.orderTop = (r : WithTop ℝ) } := by
    rintro ⟨φ, hφ_sol, hφ_ord⟩
    rw [mem_hahnSolSet_iff, mem_tropSolSet_iff, isBendPoint_iff] at hφ_sol
    rcases hφ_sol with ⟨hne_top, M₁, _, M₂, _, hM12, h1, h2⟩
    by_cases htd : tropDeriv φ = 0
    · have htop_all : ∀ M : errataOade.support.monomials,
          otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ M = ⊤ := by
        intro M
        have hm : M.1 ∈ ({Finsupp.single 1 1, Finsupp.single 1 2} : Finset (ℕ →₀ ℕ)) := M.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h
          rw [hEq, otdeTermOrd_apply, diffMonomialEval_single, Function.iterate_one, pow_one,
            htd, HahnSeries.orderTop_zero]
          simp
        · have hEq : M = ⟨Finsupp.single 1 2, he2⟩ := Subtype.ext h
          rw [hEq, otdeTermOrd_apply, diffMonomialEval_single, Function.iterate_one, htd,
            zero_pow (by decide), HahnSeries.orderTop_zero]
          simp
      have hinf_top : errataOade.support.monomials.attach.inf
          (otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ) = ⊤ :=
        top_unique (Finset.le_inf fun M _ ↦ le_of_eq (htop_all M).symm)
      exact hne_top hinf_top
    · set u : ℝ := (tropDeriv φ).order
      have hu_mem : u ∈ (tropDeriv φ).support :=
        (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr htd)
      obtain ⟨hu_ne, hu_supp⟩ := mem_support_tropDeriv.mp hu_mem
      have hu_ge : (0 : ℝ) ≤ u + 1 := by
        have hle := HahnSeries.orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hu_supp)
        rw [hφ_ord, WithTop.coe_le_coe] at hle
        exact hle
      have hu_gt : (-1 : ℝ) < u := by
        have hlt : (0 : ℝ) < u + 1 := lt_of_le_of_ne hu_ge hu_ne.symm
        linarith
      have htd_top : (tropDeriv φ).orderTop = (u : WithTop ℝ) :=
        (HahnSeries.order_eq_orderTop_of_ne_zero htd).symm
      have hv1 : otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ
          ⟨Finsupp.single 1 1, he1⟩ = (u : WithTop ℝ) := by
        rw [otdeTermOrd_apply, htrop1, diffMonomialEval_single, Function.iterate_one, pow_one,
          htd_top]
        simp
      have hv2 : otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ
          ⟨Finsupp.single 1 2, he2⟩ = ((1 + 2 * u : ℝ) : WithTop ℝ) := by
        have hid : ∀ x : WithTop ℝ, WithTop.map (AddMonoidHom.id ℝ) x = x := fun x ↦ by
          cases x <;> rfl
        have h2u : (2 : ℕ) • (u : WithTop ℝ) = ((2 * u : ℝ) : WithTop ℝ) := by
          rw [two_nsmul, ← WithTop.coe_add, two_mul]
        rw [otdeTermOrd_apply, htrop2, diffMonomialEval_single, Function.iterate_one,
          orderTop_pow_bool, htd_top, hid, h2u, Int.cast_one, ← WithTop.coe_add]
      have hlt12 : otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ
            ⟨Finsupp.single 1 1, he1⟩ <
          otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ
            ⟨Finsupp.single 1 2, he2⟩ := by
        rw [hv1, hv2, WithTop.coe_lt_coe]
        linarith
      have huniq : ∀ M : errataOade.support.monomials,
          otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ M =
            errataOade.support.monomials.attach.inf
              (otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ) →
          M = ⟨Finsupp.single 1 1, he1⟩ := by
        intro M hM
        have hle : otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ M ≤
            otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE errataOade) φ
              ⟨Finsupp.single 1 1, he1⟩ :=
          hM ▸ Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 1 1, he1⟩)
        have hm : M.1 ∈ ({Finsupp.single 1 1, Finsupp.single 1 2} : Finset (ℕ →₀ ℕ)) := M.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact Subtype.ext h
        · exfalso
          have hEq : M = ⟨Finsupp.single 1 2, he2⟩ := Subtype.ext h
          rw [hEq] at hle
          exact not_le_of_gt hlt12 hle
      exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
  have hsupp_not : suppMap ℝ ℂ Φ ∉ hahnSolSet (tropOADE errataOade) := by
    intro hmem
    apply hno_sol
    refine ⟨suppMap ℝ ℂ Φ, hmem, ?_⟩
    rw [orderTop_suppMap, hΦ_ord]
  have hsub_not : ¬ (oadeOrders errataOade ⊆
      { r : ℝ | ∃ φ ∈ elemSolSet (AddMonoidHom.id ℝ) (tropOADE errataOade),
        φ.orderTop = (r : WithTop ℝ) }) := by
    intro hsub
    obtain ⟨φ, hφ, hφ_ord⟩ := hsub h0_mem
    exact hno_sol ⟨φ, mem_hahnSolSet_iff.mpr ((mem_elemSolSet_iff _).mp hφ).1, hφ_ord⟩
  exact ⟨hΦ_conv, hΦ_sol, h0_mem, hminOrd, hsupp_not, hno_sol, hsub_not⟩

end OADECounterexample

end Papers.arxiv_2606_21829
