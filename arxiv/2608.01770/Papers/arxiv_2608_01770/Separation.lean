module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01770.NuclearTails
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Tilted Wishart Concentration and Separated Base Priors (Section 4.1.2)

This module formalizes the weighted exponential moment bound (`lem:weighted-exp`), tilted
Frobenius and nuclear-norm concentration (`eq:S-upper-tilted`, `eq:nuclear-tilted`), conditioning
stability, and the separated, phase-invariant, indistinguishable base priors (`eq:base-gap`) from
Section 4.1 of *Fidelity Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller
Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo).

## Main definitions

* `conditionedHighPrior`: the size-biased high-rank prior `Π₁^{(m)}` conditioned on the
  high-nuclear-norm event `{G | γ ≤ T(G)}`.

## Main results

* `weighted_exp_sum_moment_bound`: moment bound `1 ≤ 𝔼 S^ℓ ≤ ∏_{j<ℓ}(1 + j ζ) ≤ exp(ζ ℓ² / 2)`
  (`lem:weighted-exp`).
* `sizeBiasedPrior_frobenius_tail`, `sizeBiasedPrior_event_le_sqrt_base`: tilted concentration
  bounds (`eq:S-upper-tilted`, `eq:nuclear-tilted`).
* `traceDistance_cond_le`: conditioning stability on high-probability events.
* `base_separated_priors_package`: the separated, phase-invariant, indistinguishable base priors
  (`eq:base-gap`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

/-! ### Weighted exponential moments (`lem:weighted-exp`) and tilted concentration -/

section TiltedConcentration

private lemma perm_zpow_fixed {α : Type*} (f : Equiv.Perm α) {x : α} (hx : f x = x) (k : ℤ) :
    (f ^ k) x = x := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, hx, ih]
  | pred n ih =>
    have hinv : f⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr hx.symm
    rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]

private lemma multiset_card_le_sum (s : Multiset ℕ) (hs : ∀ d ∈ s, 1 ≤ d) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    have hd : 1 ≤ d := hs d (Multiset.mem_cons_self d s)
    have hih := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma multiset_prod_map_le {α : Type*} (s : Multiset α) {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (Multiset.mem_cons_self a s)
    have hag : f a ≤ g a := hfg a (Multiset.mem_cons_self a s)
    have hs0 : 0 ≤ (s.map f).prod :=
      Multiset.prod_nonneg fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hf x (Multiset.mem_cons_of_mem hx)
    have hih := ih (fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hfg x (Multiset.mem_cons_of_mem hx))
    exact mul_le_mul hag hih hs0 (ha0.trans hag)

/-- Rising-factorial identity for permutations:
`∑_{π ∈ S_ℓ} ζ^{ℓ - c(π)} = ∏_{j = 0}^{ℓ - 1} (1 + j * ζ)`. -/
private theorem sum_perm_pow_sub_card_parts (ζ : ℝ) :
    ∀ ℓ : ℕ,
      ∑ π : Equiv.Perm (Fin ℓ), ζ ^ (ℓ - π.partition.parts.card) =
        ∏ j ∈ Finset.range ℓ, (1 + (j : ℝ) * ζ)
  | 0 => by
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext π; simp [Subsingleton.elim π 1]
    rw [hu, Finset.sum_singleton, Finset.range_zero, Finset.prod_empty, Nat.zero_sub, pow_zero]
  | ℓ + 1 => by
    rw [Finset.prod_range_succ, ← sum_perm_pow_sub_card_parts ζ ℓ, mul_comm, Finset.mul_sum]
    have hbij :
        ∑ π : Equiv.Perm (Fin (ℓ + 1)), ζ ^ (ℓ + 1 - π.partition.parts.card) =
        ∑ p : Fin (ℓ + 1) × Equiv.Perm (Fin ℓ),
          ζ ^ (ℓ + 1 - (Equiv.Perm.decomposeFin.symm p).partition.parts.card) :=
      Fintype.sum_equiv Equiv.Perm.decomposeFin _ _ fun π ↦ by simp
    rw [hbij, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hcard_le (τ : Equiv.Perm (Fin ℓ)) : τ.partition.parts.card ≤ ℓ := by
      have h1 : τ.partition.parts.card ≤ τ.partition.parts.sum :=
        multiset_card_le_sum _ fun d hd ↦ Nat.succ_le_of_lt (τ.partition.parts_pos hd)
      have hsum := τ.partition.parts_sum
      have hcf : Fintype.card (Fin ℓ) = ℓ := Fintype.card_fin ℓ
      omega
    have hcard_zero : (Equiv.Perm.decomposeFin.symm (0, σ)).partition.parts.card =
        σ.partition.parts.card + 1 := by
      let e : Fin 1 ⊕ Fin ℓ ≃ Fin (ℓ + 1) :=
        finSumFinEquiv.trans (finCongr (Nat.add_comm 1 ℓ))
      have heq : Equiv.Perm.decomposeFin.symm (0, σ) =
          e.permCongr (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin 1)) σ) := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have h0 : e.symm 0 = Sum.inl 0 := by
            apply e.injective
            rw [Equiv.apply_symm_apply]
            apply Fin.ext
            simp [e, finSumFinEquiv_apply_left]
          rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.permCongr_apply, h0,
            Equiv.Perm.sumCongr_apply, Sum.map_inl]
          simp [e, finSumFinEquiv_apply_left]
        · have hj : e.symm j.succ = Sum.inr j := by
            apply e.injective
            simp only [Equiv.apply_symm_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
              finCongr_apply, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
            omega
          simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
            Equiv.permCongr_apply, hj, Equiv.Perm.sumCongr_apply, Sum.map_inr]
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
          omega
      rw [heq, Equiv.Perm.parts_partition_permCongr, Equiv.Perm.parts_partition_sumCongr,
        Multiset.card_add]
      have h1 : (1 : Equiv.Perm (Fin 1)).partition.parts.card = 1 := by
        simp
      rw [h1, add_comm]
    have hcard_succ (j : Fin ℓ) :
        (Equiv.Perm.decomposeFin.symm (j.succ, σ)).partition.parts.card =
          σ.partition.parts.card := by
      let τ₀ := Equiv.Perm.decomposeFin.symm (0, σ)
      have hτ0_card : τ₀.partition.parts.card = σ.partition.parts.card + 1 := hcard_zero
      have hmul : Equiv.Perm.decomposeFin.symm (j.succ, σ) = Equiv.swap 0 j.succ * τ₀ := by
        ext i
        refine Fin.cases ?_ (fun k ↦ ?_) i
        · simp [τ₀]
        · simp [τ₀]
      rw [hmul]
      have hfix0 : τ₀ 0 = 0 := by simp [τ₀]
      have hne0 : (0 : Fin (ℓ + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      have hnot_same : ¬ τ₀.SameCycle 0 j.succ := by
        rintro ⟨k, hk⟩
        exact hne0 ((perm_zpow_fixed τ₀ hfix0 k).symm.trans hk)
      rw [Equiv.Perm.card_parts_partition, Fintype.card_fin]
      by_cases hfixj : τ₀ j.succ = j.succ
      · have hdisj : (Equiv.swap (0 : Fin (ℓ + 1)) j.succ).Disjoint τ₀ := by
          intro x
          by_cases hx0 : x = 0
          · subst hx0; exact Or.inr hfix0
          · by_cases hxj : x = j.succ
            · subst hxj; exact Or.inr hfixj
            · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hx0 hxj)
        have hsw_ct : (Equiv.swap (0 : Fin (ℓ + 1)) j.succ).cycleType = {2} := by
          rw [(Equiv.Perm.isCycle_swap hne0).cycleType, Equiv.Perm.support_swap hne0,
            Finset.card_pair hne0]
        have hct : (Equiv.swap (0 : Fin (ℓ + 1)) j.succ * τ₀).cycleType =
            2 ::ₘ τ₀.cycleType := by
          rw [hdisj.cycleType_mul, hsw_ct, Multiset.singleton_add]
        have hsupp : (Equiv.swap (0 : Fin (ℓ + 1)) j.succ * τ₀).support.card =
            τ₀.support.card + 2 := by
          rw [hdisj.support_mul, Finset.card_union_of_disjoint hdisj.disjoint_support,
            Equiv.Perm.support_swap hne0, Finset.card_pair hne0, add_comm]
        have hle_supp : τ₀.support.card + 2 ≤ ℓ + 1 := by
          have hsub : τ₀.support ⊆ Finset.univ \ {0, j.succ} := by
            intro x hx
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Finset.mem_univ _, ?_⟩
            rintro (rfl | rfl)
            · exact (Equiv.Perm.mem_support.mp hx) hfix0
            · exact (Equiv.Perm.mem_support.mp hx) hfixj
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair hne0] at hcard
          omega
        have hτ0 : τ₀.partition.parts.card = τ₀.cycleType.card + (ℓ + 1 - τ₀.support.card) := by
          simp [Fintype.card_fin]
        rw [hct, Multiset.card_cons, hsupp]
        change (τ₀.cycleType.card + 1) + (ℓ + 1 - (τ₀.support.card + 2)) = σ.partition.parts.card
        omega
      · have hj_mem : j.succ ∈ τ₀.support := Equiv.Perm.mem_support.mpr hfixj
        have h0_nmem : (0 : Fin (ℓ + 1)) ∉ τ₀.support := by
          rw [Equiv.Perm.mem_support, not_not]; exact hfix0
        have hsupp : (Equiv.swap (0 : Fin (ℓ + 1)) j.succ * τ₀).support =
            insert 0 τ₀.support := by
          ext x
          simp only [Equiv.Perm.mem_support, Finset.mem_insert, Equiv.Perm.mul_apply]
          by_cases hx0 : x = 0
          · subst hx0; simp [hfix0, hne0.symm]
          · by_cases hxj : τ₀ x = j.succ
            · have hx_ne : j.succ ≠ x := fun heq ↦ hfixj (heq ▸ hxj)
              simp only [hx0, false_or, hxj, Equiv.swap_apply_right]
              exact ⟨fun _ ↦ hx_ne, fun _ ↦ Ne.symm hx0⟩
            · have h0' : τ₀ x ≠ 0 := fun h ↦ hx0 (τ₀.injective (h.trans hfix0.symm))
              rw [Equiv.swap_apply_of_ne_of_ne h0' hxj]
              simp [hx0]
        have hsupp_card : (Equiv.swap (0 : Fin (ℓ + 1)) j.succ * τ₀).support.card =
            τ₀.support.card + 1 := by
          rw [hsupp, Finset.card_insert_of_notMem h0_nmem]
        have hct_card : (Equiv.swap (0 : Fin (ℓ + 1)) j.succ * τ₀).cycleType.card =
            τ₀.cycleType.card := by
          let c := τ₀.cycleOf j.succ
          let τ' := c⁻¹ * τ₀
          have hc_cyc : c.IsCycle := Equiv.Perm.isCycle_cycleOf τ₀ hfixj
          have hdisj_c : c.Disjoint τ' := by
            intro x
            by_cases hx : τ₀.SameCycle j.succ x
            · right
              change (c⁻¹ * τ₀) x = x
              rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
              exact hx.cycleOf_apply.symm
            · left; exact Equiv.Perm.cycleOf_apply_of_not_sameCycle hx
          have hc_fix0 : c 0 = 0 := Equiv.Perm.cycleOf_apply_of_not_sameCycle
            (fun h ↦ hnot_same h.symm)
          have hτ'_fix0 : τ' 0 = 0 := by
            change (c⁻¹ * τ₀) 0 = 0
            rw [Equiv.Perm.mul_apply, hfix0, Equiv.Perm.inv_eq_iff_eq]
            exact hc_fix0.symm
          have hτ'_fixj : τ' j.succ = j.succ := by
            change (c⁻¹ * τ₀) j.succ = j.succ
            rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
            exact (Equiv.Perm.cycleOf_apply_self τ₀ j.succ).symm
          have hdisj_sc : (Equiv.swap 0 j.succ * c).Disjoint τ' := by
            intro x
            rcases hdisj_c x with hcx | hτx
            · by_cases hx0 : x = 0
              · subst hx0; exact Or.inr hτ'_fix0
              · by_cases hxj : x = j.succ
                · subst hxj; exact Or.inr hτ'_fixj
                · left
                  rw [Equiv.Perm.mul_apply, hcx, Equiv.swap_apply_of_ne_of_ne hx0 hxj]
            · exact Or.inr hτx
          have hsc_cyc : (Equiv.swap 0 j.succ * c).IsCycle := by
            refine ⟨j.succ, ?_, fun y hy ↦ ?_⟩
            · rw [Equiv.Perm.mul_apply]
              have hcj : c j.succ = τ₀ j.succ := Equiv.Perm.cycleOf_apply_self τ₀ j.succ
              rw [hcj]
              by_cases h1 : τ₀ j.succ = 0
              · exact absurd (τ₀.injective (h1.trans hfix0.symm)) hne0.symm
              · by_cases h2 : τ₀ j.succ = j.succ
                · exact absurd h2 hfixj
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hfixj
            · have hsc_mem : y = 0 ∨ c y ≠ y := by
                by_contra h
                push Not at h
                apply hy
                rw [Equiv.Perm.mul_apply, h.2]
                by_cases hxj : y = j.succ
                · subst hxj; exact absurd h.2 (by rw [Equiv.Perm.cycleOf_apply_self]; exact hfixj)
                · exact Equiv.swap_apply_of_ne_of_ne h.1 hxj
              have hstep (m : ℕ) : (∀ u < m, (c ^ (u + 1)) j.succ ≠ j.succ) →
                  ((Equiv.swap 0 j.succ * c) ^ m) j.succ = (c ^ m) j.succ := by
                induction m with
                | zero => intro _; rfl
                | succ m ih =>
                  intro hm
                  rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    ih (fun u hu ↦ hm u (Nat.lt_succ_of_lt hu)), Equiv.Perm.mul_apply]
                  have hne_j : c ((c ^ m) j.succ) ≠ j.succ := by
                    simpa [pow_succ', Equiv.Perm.mul_apply] using hm m (Nat.lt_succ_self m)
                  have hne_0 : c ((c ^ m) j.succ) ≠ 0 := fun h0 ↦ by
                    have hcm : (c ^ m) j.succ = 0 := c.injective (h0.trans hc_fix0.symm)
                    have hfixm : (c ^ m) 0 = 0 := by
                      simpa [zpow_natCast] using perm_zpow_fixed c hc_fix0 (m : ℤ)
                    exact hne0 ((c ^ m).injective (hfixm.trans hcm.symm))
                  exact Equiv.swap_apply_of_ne_of_ne hne_0 hne_j
              have hjc_ne : c j.succ ≠ j.succ := by
                rw [Equiv.Perm.cycleOf_apply_self]; exact hfixj
              have hjc : j.succ ∈ c.support := Equiv.Perm.mem_support.mpr hjc_ne
              have hper_eq : Function.minimalPeriod c j.succ = orderOf c := by
                classical
                have h2 : (c.cycleOf j.succ).support = c.support :=
                  congrArg Equiv.Perm.support (hc_cyc.cycleOf_eq hjc_ne)
                have h3 : Function.minimalPeriod c j.succ =
                    Fintype.card (MulAction.orbit (Subgroup.zpowers c) j.succ) := by
                  simpa [Equiv.Perm.smul_def] using
                    (MulAction.minimalPeriod_eq_card (a := c) (b := j.succ))
                have h4 := Equiv.Perm.coe_support_cycleOf_eq_orbit_zpowers (σ := c) hjc
                rw [h2] at h4
                have hcard_eq : c.support.card =
                    Fintype.card (MulAction.orbit (Subgroup.zpowers c) j.succ) := by
                  rw [← Fintype.card_coe c.support]
                  exact Fintype.card_congr
                    ⟨fun x ↦ ⟨x.1, (Set.ext_iff.mp h4 x.1).mp (Finset.mem_coe.mpr x.2)⟩,
                     fun x ↦ ⟨x.1, Finset.mem_coe.mp ((Set.ext_iff.mp h4 x.1).mpr x.2)⟩,
                     fun _ ↦ rfl, fun _ ↦ rfl⟩
                rw [h3, ← hcard_eq, hc_cyc.orderOf]
              let L := orderOf c
              have hL_pos : 0 < L := orderOf_pos c
              have hlt_ord_gen (m : ℕ) (hm : m < L) :
                  ∀ u < m, (c ^ (u + 1)) j.succ ≠ j.succ := by
                intro u hu heq
                have hdvd : Function.minimalPeriod c j.succ ∣ u + 1 :=
                  Function.IsPeriodicPt.minimalPeriod_dvd (by
                    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
                    exact heq)
                rw [hper_eq] at hdvd
                have := Nat.le_of_dvd (Nat.succ_pos u) hdvd
                omega
              rcases hsc_mem with rfl | hcy
              · refine ⟨(L : ℤ), ?_⟩
                rw [zpow_natCast, show L = (L - 1) + 1 by omega, pow_succ',
                  Equiv.Perm.mul_apply, hstep (L - 1) (hlt_ord_gen (L - 1) (by omega)),
                  Equiv.Perm.mul_apply]
                have hwrap : c ((c ^ (L - 1)) j.succ) = j.succ := by
                  rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hL_pos,
                    pow_orderOf_eq_one, Equiv.Perm.one_apply]
                rw [hwrap, Equiv.swap_apply_right]
              · obtain ⟨k, hk⟩ := hc_cyc.sameCycle hjc_ne hcy
                let t : ℕ := (k % (L : ℤ)).toNat
                have ht_lt : t < L := by
                  have h1 := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hL_pos)
                  have h2 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr (ne_of_gt hL_pos))
                  omega
                have hyt : (c ^ t) j.succ = y := by
                  have hmod : c ^ k = c ^ (k % (L : ℤ)) := by rw [← zpow_mod_orderOf]
                  rw [← hk, hmod]
                  have h2 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr (ne_of_gt hL_pos))
                  have hcast : ((t : ℕ) : ℤ) = k % (L : ℤ) := Int.toNat_of_nonneg h2
                  rw [← hcast, zpow_natCast]
                refine ⟨(t : ℤ), ?_⟩
                rw [zpow_natCast, hstep t (hlt_ord_gen t ht_lt), hyt]
          have hτ0_fac : τ₀ = c * τ' := by dsimp [τ']; group
          have hmul_fac : Equiv.swap 0 j.succ * τ₀ = (Equiv.swap 0 j.succ * c) * τ' := by
            rw [hτ0_fac, mul_assoc]
          rw [hmul_fac, hdisj_sc.cycleType_mul, hτ0_fac, hdisj_c.cycleType_mul,
            hsc_cyc.cycleType, hc_cyc.cycleType, Multiset.card_add, Multiset.card_add,
            Multiset.card_singleton, Multiset.card_singleton]
        have hτ0 : τ₀.partition.parts.card = τ₀.cycleType.card + (ℓ + 1 - τ₀.support.card) := by
          simp [Fintype.card_fin]
        have hsupp_le : τ₀.support.card + 1 ≤ ℓ + 1 := by
          have hsub : τ₀.support ⊆ Finset.univ.erase 0 := by
            intro x hx
            rw [Finset.mem_erase]
            refine ⟨fun h ↦ h0_nmem (h ▸ hx), Finset.mem_univ _⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin] at hcard
          omega
        rw [hct_card, hsupp_card]
        change τ₀.cycleType.card + (ℓ + 1 - (τ₀.support.card + 1)) = σ.partition.parts.card
        omega
    rw [Fin.sum_univ_succ, hcard_zero]
    have hsucc_sum :
        ∑ j : Fin ℓ, ζ ^ (ℓ + 1 - (Equiv.Perm.decomposeFin.symm (j.succ, σ)).partition.parts.card) =
        (ℓ : ℝ) * ζ * ζ ^ (ℓ - σ.partition.parts.card) := by
      have hterm (j : Fin ℓ) :
          ζ ^ (ℓ + 1 - (Equiv.Perm.decomposeFin.symm (j.succ, σ)).partition.parts.card) =
          ζ * ζ ^ (ℓ - σ.partition.parts.card) := by
        rw [hcard_succ j, show ℓ + 1 - σ.partition.parts.card = (ℓ - σ.partition.parts.card) + 1 by
          have := hcard_le σ; omega, pow_succ']
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsucc_sum, show ℓ + 1 - (σ.partition.parts.card + 1) = ℓ - σ.partition.parts.card by omega]
    ring

/-- **Lemma 4.2 (Moment bound for weighted exponential sum `S = ‖G‖_F^2`, `lem:weighted-exp`)**:
for any `a ≥ 0` summing to `1` with `max_i a_i ≤ B / r` and `ζ = (B / r)^2`, every integer
`ℓ ≥ 1` satisfies `1 ≤ 𝔼[S^ℓ] ≤ ∏_{j=0}^{ℓ-1} (1 + j ζ) ≤ exp(ζ ℓ² / 2)`. -/
theorem weighted_exp_sum_moment_bound {r : ℕ} {a : Fin r → ℝ} {B : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (hle : ∀ i, a i ≤ B / (r : ℝ))
    (ℓ : ℕ) :
    let ζ : ℝ := (B / (r : ℝ)) ^ 2
    1 ≤ ∫ G, (‖matrixVec G‖ ^ 2) ^ ℓ ∂wishartBaseLaw r a ∧
    (∫ G, (‖matrixVec G‖ ^ 2) ^ ℓ ∂wishartBaseLaw r a) ≤ ∏ j ∈ Finset.range ℓ, (1 + (j : ℝ) * ζ) ∧
    (∏ j ∈ Finset.range ℓ, (1 + (j : ℝ) * ζ)) ≤ Real.exp (ζ * (ℓ : ℝ) ^ 2 / 2) := by
  dsimp only
  set ζ : ℝ := (B / (r : ℝ)) ^ 2
  have hζ_nn : 0 ≤ ζ := sq_nonneg _
  rw [integral_norm_sq_pow_wishartBaseLaw a ha]
  have hperm_eq :
      (ℓ.factorial : ℝ) * ∑ μ : ℓ.Partition,
        (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 =
      ∑ π : Equiv.Perm (Fin ℓ), permWeight a a π := by
    have h1 := permWeightSum_eq_sum_permWeight r ℓ a a
    rw [permWeightSum_eq, cauchySum_eq] at h1
    rw [← h1]
    congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ sq _
  rw [hperm_eq]
  refine ⟨?_, ?_, ?_⟩
  · -- Lower bound `1 ≤ ∑_π permWeight a a π`: keep the `π = 1` term!
    have h1_wt : permWeight a a (1 : Equiv.Perm (Fin ℓ)) = 1 := by
      rw [permWeight_eq]
      refine Multiset.prod_eq_one fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨d, hd, rfl⟩
      have hd1 : d = 1 :=
        (Equiv.Perm.forall_mem_fullCycleType_eq_one_iff (σ := (1 : Equiv.Perm (Fin ℓ)))).mpr rfl d
          (by rwa [Equiv.Perm.fullCycleType_def])
      subst hd1
      simp [powerSum_eq, hsum]
    calc
      (1 : ℝ) = permWeight a a (1 : Equiv.Perm (Fin ℓ)) := h1_wt.symm
      _ ≤ ∑ π : Equiv.Perm (Fin ℓ), permWeight a a π :=
          Finset.single_le_sum (fun π _ ↦ permWeight_nonneg ha ha π) (Finset.mem_univ 1)
  · -- Upper bound `∑_π permWeight a a π ≤ ∑_π ζ^{ℓ - c(π)} = ∏_{j < ℓ} (1 + j ζ)`.
    rw [← sum_perm_pow_sub_card_parts ζ ℓ]
    refine Finset.sum_le_sum fun π _ ↦ ?_
    rw [permWeight_eq]
    have hbound :
        (π.partition.parts.map fun d ↦ powerSum a d * powerSum a d).prod ≤
        (π.partition.parts.map fun d ↦ ζ ^ (d - 1)).prod := by
      refine multiset_prod_map_le π.partition.parts
        (fun d _ ↦ mul_nonneg (powerSum_nonneg ha d) (powerSum_nonneg ha d))
        fun d hd ↦ ?_
      have hd1 : 1 ≤ d := Nat.succ_le_of_lt (π.partition.parts_pos hd)
      have hu := powerSum_le_pow ha hsum hle hd1
      calc
        powerSum a d * powerSum a d = (powerSum a d) ^ 2 := (sq _).symm
        _ ≤ ((B / (r : ℝ)) ^ (d - 1)) ^ 2 := pow_le_pow_left₀ (powerSum_nonneg ha d) hu 2
        _ = ζ ^ (d - 1) := by rw [← pow_mul, mul_comm, pow_mul]
    refine hbound.trans_eq ?_
    have hprod_pow (s : Multiset ℕ) : (s.map fun d ↦ ζ ^ (d - 1)).prod =
        ζ ^ (s.map fun d ↦ d - 1).sum := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons d s ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
          Multiset.sum_cons, pow_add, ih]
    rw [hprod_pow]
    congr 1
    have hsum_sub (s : Multiset ℕ) (hs : ∀ d ∈ s, 1 ≤ d) :
        (s.map fun d ↦ d - 1).sum + s.card = s.sum := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons d s ih =>
        have hd1 : 1 ≤ d := hs d (Multiset.mem_cons_self d s)
        have hih := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons]
        omega
    have h1 := hsum_sub π.partition.parts fun d hd ↦
      Nat.succ_le_of_lt (π.partition.parts_pos hd)
    have hsum_parts := π.partition.parts_sum
    have hcf : Fintype.card (Fin ℓ) = ℓ := Fintype.card_fin ℓ
    omega
  · -- `∏_{j < ℓ} (1 + j ζ) ≤ ∏_{j < ℓ} exp(j ζ) = exp(ζ * ℓ(ℓ-1)/2) ≤ exp(ζ ℓ² / 2)`.
    calc
      ∏ j ∈ Finset.range ℓ, (1 + (j : ℝ) * ζ)
        ≤ ∏ j ∈ Finset.range ℓ, Real.exp ((j : ℝ) * ζ) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ by
            linarith [Real.add_one_le_exp ((j : ℝ) * ζ)]
      _ = Real.exp (∑ j ∈ Finset.range ℓ, (j : ℝ) * ζ) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (ζ * (ℓ : ℝ) ^ 2 / 2) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.sum_mul]
          have hsum_range : (∑ j ∈ Finset.range ℓ, (j : ℝ)) ≤ (ℓ : ℝ) ^ 2 / 2 := by
            have hnat : 2 * ∑ j ∈ Finset.range ℓ, j = ℓ * (ℓ - 1) := by
              rw [mul_comm, Finset.sum_range_id_mul_two]
            have hreal : 2 * ∑ j ∈ Finset.range ℓ, (j : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
              have hle : 2 * ∑ j ∈ Finset.range ℓ, j ≤ ℓ * ℓ := by
                rw [hnat]; exact Nat.mul_le_mul_left ℓ (Nat.sub_le ℓ 1)
              have : ((2 * ∑ j ∈ Finset.range ℓ, j : ℕ) : ℝ) ≤ ((ℓ * ℓ : ℕ) : ℝ) := by
                exact_mod_cast hle
              simpa [Nat.cast_sum, sq] using this
            linarith
          have := mul_le_mul_of_nonneg_right hsum_range hζ_nn
          linarith

/-- **Equation `eq:S-upper-tilted`**: under `sizeBiasedPrior r m a`,
`Pr[‖G‖_F^2 > 4] ≤ exp(2 ζ m^2 - m log 4)`. -/
theorem sizeBiasedPrior_frobenius_tail {r m : ℕ} {a : Fin r → ℝ} {B : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (hle : ∀ i, a i ≤ B / (r : ℝ)) :
    (sizeBiasedPrior r m a).real {G : Matrix (Fin r) (Fin r) ℂ | 4 < ‖matrixVec G‖ ^ 2} ≤
      Real.exp (2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2 - (m : ℝ) * Real.log 4) := by
  let Q := wishartBaseLaw r a
  set c := ∫ H, (‖matrixVec H‖ ^ 2) ^ m ∂Q
  have hc_ge1 : 1 ≤ c := (weighted_exp_sum_moment_bound ha hsum hle m).1
  have hc_pos : 0 < c := by linarith
  have h2m_bd := weighted_exp_sum_moment_bound ha hsum hle (2 * m)
  have h2m_le : ∫ H, (‖matrixVec H‖ ^ 2) ^ (2 * m) ∂Q ≤
      Real.exp (2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2) := by
    refine (h2m_bd.2.1.trans h2m_bd.2.2).trans_eq ?_
    congr 1; push_cast; ring
  have hmeas_E : MeasurableSet {G : Matrix (Fin r) (Fin r) ℂ | 4 < ‖matrixVec G‖ ^ 2} :=
    (isOpen_lt continuous_const ((continuous_norm.comp continuous_matrixVec).pow 2)).measurableSet
  -- Express `(sizeBiasedPrior r m a).real E` as `c⁻¹ * ∫_E S^m dQ ≤ 4^{-m} * c⁻¹ * ∫ S^{2m} dQ`.
  have hreal_eq :
      (sizeBiasedPrior r m a).real {G | 4 < ‖matrixVec G‖ ^ 2} =
      ∫ G in {G | 4 < ‖matrixVec G‖ ^ 2}, ((‖matrixVec G‖ ^ 2) ^ m / c) ∂Q := by
    rw [sizeBiasedPrior_eq, Measure.real, withDensity_apply _ hmeas_E]
    have hint : IntegrableOn (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (‖matrixVec G‖ ^ 2) ^ m / c)
        {G | 4 < ‖matrixVec G‖ ^ 2} Q :=
      ((integrable_norm_sq_pow_wishartBaseLaw (m := m) ha).div_const c).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun G ↦ by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun G ↦ by positivity)]
  rw [hreal_eq]
  have hpt (G : Matrix (Fin r) (Fin r) ℂ) (hG : 4 < ‖matrixVec G‖ ^ 2) :
      (‖matrixVec G‖ ^ 2) ^ m / c ≤ (4 : ℝ) ^ (-(m : ℝ)) * ((‖matrixVec G‖ ^ 2) ^ (2 * m)) := by
    have h4m : (4 : ℝ) ^ m ≤ (‖matrixVec G‖ ^ 2) ^ m := pow_le_pow_left₀ (by norm_num) hG.le m
    have hpow2 : (‖matrixVec G‖ ^ 2) ^ m * (4 : ℝ) ^ m ≤ (‖matrixVec G‖ ^ 2) ^ (2 * m) := by
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_left h4m (by positivity)
    have h1 : (‖matrixVec G‖ ^ 2) ^ m ≤ (4 : ℝ) ^ (-(m : ℝ)) * (‖matrixVec G‖ ^ 2) ^ (2 * m) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      exact hpow2
    calc
      (‖matrixVec G‖ ^ 2) ^ m / c ≤ (‖matrixVec G‖ ^ 2) ^ m / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos hc_ge1
      _ = (‖matrixVec G‖ ^ 2) ^ m := div_one _
      _ ≤ (4 : ℝ) ^ (-(m : ℝ)) * (‖matrixVec G‖ ^ 2) ^ (2 * m) := h1
  have hint_lhs : IntegrableOn (fun G ↦ (‖matrixVec G‖ ^ 2) ^ m / c)
      {G | 4 < ‖matrixVec G‖ ^ 2} Q :=
    ((integrable_norm_sq_pow_wishartBaseLaw (m := m) ha).div_const c).integrableOn
  have hint_rhs : Integrable (fun G ↦ (4 : ℝ) ^ (-(m : ℝ)) * (‖matrixVec G‖ ^ 2) ^ (2 * m)) Q :=
    (integrable_norm_sq_pow_wishartBaseLaw (m := 2 * m) ha).const_mul _
  calc
    ∫ G in {G | 4 < ‖matrixVec G‖ ^ 2}, ((‖matrixVec G‖ ^ 2) ^ m / c) ∂Q
      ≤ ∫ G in {G | 4 < ‖matrixVec G‖ ^ 2},
          ((4 : ℝ) ^ (-(m : ℝ)) * (‖matrixVec G‖ ^ 2) ^ (2 * m)) ∂Q :=
        setIntegral_mono_on hint_lhs hint_rhs.integrableOn hmeas_E hpt
    _ ≤ ∫ G, ((4 : ℝ) ^ (-(m : ℝ)) * (‖matrixVec G‖ ^ 2) ^ (2 * m)) ∂Q :=
        setIntegral_le_integral hint_rhs (.of_forall fun _ ↦ by positivity)
    _ = (4 : ℝ) ^ (-(m : ℝ)) * ∫ G, (‖matrixVec G‖ ^ 2) ^ (2 * m) ∂Q := integral_const_mul _ _
    _ ≤ (4 : ℝ) ^ (-(m : ℝ)) * Real.exp (2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h2m_le (by positivity)
    _ = Real.exp (2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2 - (m : ℝ) * Real.log 4) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add]
        congr 1; ring

/-- **Equation `eq:nuclear-tilted`**: Cauchy--Schwarz transfer of any base-law event probability
under `sizeBiasedPrior r m a`:
`Pr_{Π_a^{(m)}}[E] ≤ exp((B / r)^2 m^2) * √(Pr_{Q_a}[E])`. -/
theorem sizeBiasedPrior_event_le_sqrt_base {r m : ℕ} {a : Fin r → ℝ} {B : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (hle : ∀ i, a i ≤ B / (r : ℝ))
    {E : Set (Matrix (Fin r) (Fin r) ℂ)} (hE : MeasurableSet E) :
    (sizeBiasedPrior r m a).real E ≤
      Real.exp ((B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2) * Real.sqrt ((wishartBaseLaw r a).real E) := by
  let Q := wishartBaseLaw r a
  set c := ∫ H, (‖matrixVec H‖ ^ 2) ^ m ∂Q
  have hc_ge1 : 1 ≤ c := (weighted_exp_sum_moment_bound ha hsum hle m).1
  have hc_pos : 0 < c := by linarith
  have h2m_bd := weighted_exp_sum_moment_bound ha hsum hle (2 * m)
  have h2m_le : ∫ H, (‖matrixVec H‖ ^ 2) ^ (2 * m) ∂Q ≤
      Real.exp (2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2) := by
    refine (h2m_bd.2.1.trans h2m_bd.2.2).trans_eq ?_
    congr 1; push_cast; ring
  have hreal_eq :
      (sizeBiasedPrior r m a).real E = ∫ G in E, ((‖matrixVec G‖ ^ 2) ^ m / c) ∂Q := by
    rw [sizeBiasedPrior_eq, Measure.real, withDensity_apply _ hE]
    have hint : IntegrableOn (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (‖matrixVec G‖ ^ 2) ^ m / c) E Q :=
      ((integrable_norm_sq_pow_wishartBaseLaw (m := m) ha).div_const c).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun G ↦ by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun G ↦ by positivity)]
  rw [hreal_eq]
  -- Apply `L^2` Cauchy--Schwarz (`integral_mul_le_Lp_mul_Lq_of_nonneg`) to `S^m` and `1_E`!
  have hcs :
      ∫ G in E, (‖matrixVec G‖ ^ 2) ^ m ∂Q ≤
        Real.sqrt (∫ G, (‖matrixVec G‖ ^ 2) ^ (2 * m) ∂Q) * Real.sqrt (Q.real E) := by
    have hcont_pow : Continuous (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (‖matrixVec G‖ ^ 2) ^ m) :=
      ((continuous_norm.comp continuous_matrixVec).pow 2).pow m
    have hf : MemLp (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (‖matrixVec G‖ ^ 2) ^ m) 2 Q := by
      rw [memLp_two_iff_integrable_sq hcont_pow.aestronglyMeasurable]
      exact (integrable_norm_sq_pow_wishartBaseLaw (m := 2 * m) ha).congr
        (.of_forall fun G ↦ by dsimp only; ring)
    have hg : MemLp (E.indicator (fun _ : Matrix (Fin r) (Fin r) ℂ ↦ (1 : ℝ))) 2 Q :=
      (memLp_const (1 : ℝ)).indicator hE.nullMeasurableSet
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hhol := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      (f := fun G : Matrix (Fin r) (Fin r) ℂ ↦ (‖matrixVec G‖ ^ 2) ^ m)
      (g := E.indicator fun _ ↦ (1 : ℝ))
      Real.HolderConjugate.two_two (.of_forall fun _ ↦ by positivity)
      (.of_forall fun G ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G)
      (h2.symm ▸ hf) (h2.symm ▸ hg)
    have hlhs : ∫ G, (‖matrixVec G‖ ^ 2) ^ m * E.indicator (fun _ ↦ (1 : ℝ)) G ∂Q =
        ∫ G in E, (‖matrixVec G‖ ^ 2) ^ m ∂Q := by
      rw [← integral_indicator hE]
      refine integral_congr_ae (.of_forall fun G ↦ ?_)
      by_cases hG : G ∈ E <;> simp [hG]
    rw [hlhs] at hhol
    refine hhol.trans_eq ?_
    have hr1 : (∫ G, ((‖matrixVec G‖ ^ 2) ^ m) ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) =
        Real.sqrt (∫ G, (‖matrixVec G‖ ^ 2) ^ (2 * m) ∂Q) := by
      rw [← Real.sqrt_eq_rpow]
      congr 1
      refine integral_congr_ae (.of_forall fun G ↦ ?_)
      dsimp only
      rw [Real.rpow_two, ← pow_mul, mul_comm m 2]
    have hr2 : (∫ G, (E.indicator (fun _ ↦ (1 : ℝ)) G) ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) =
        Real.sqrt (Q.real E) := by
      rw [← Real.sqrt_eq_rpow]
      congr 1
      have hsq : (fun G ↦ (E.indicator (fun _ ↦ (1 : ℝ)) G) ^ (2 : ℝ)) =
          E.indicator (1 : Matrix (Fin r) (Fin r) ℂ → ℝ) := by
        funext G; by_cases hG : G ∈ E <;> simp [hG]
      rw [hsq, integral_indicator_one hE]
    rw [hr1, hr2]
  have hsqrt_exp :
      Real.sqrt (∫ G, (‖matrixVec G‖ ^ 2) ^ (2 * m) ∂Q) ≤
        Real.exp ((B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2) := by
    calc
      Real.sqrt (∫ G, (‖matrixVec G‖ ^ 2) ^ (2 * m) ∂Q)
        ≤ Real.sqrt (Real.exp (2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2)) := Real.sqrt_le_sqrt h2m_le
      _ = Real.exp ((B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2) := by
          rw [← Real.exp_half]; congr 1; ring
  calc
    ∫ G in E, ((‖matrixVec G‖ ^ 2) ^ m / c) ∂Q
      = (∫ G in E, (‖matrixVec G‖ ^ 2) ^ m ∂Q) / c := integral_div _ _
    _ ≤ (∫ G in E, (‖matrixVec G‖ ^ 2) ^ m ∂Q) / 1 :=
        div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ by positivity) one_pos hc_ge1
    _ = ∫ G in E, (‖matrixVec G‖ ^ 2) ^ m ∂Q := div_one _
    _ ≤ Real.sqrt (∫ G, (‖matrixVec G‖ ^ 2) ^ (2 * m) ∂Q) * Real.sqrt (Q.real E) := hcs
    _ ≤ Real.exp ((B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2) * Real.sqrt (Q.real E) :=
        mul_le_mul_of_nonneg_right hsqrt_exp (Real.sqrt_nonneg _)

/-- Conditioned high-rank prior `\widetilde\Pi_1^{(m)}`: `sizeBiasedPrior r m a` conditioned on
`{G | γ ≤ normalizedNuclear G}` (`main.tex:1192`). -/
noncomputable def conditionedHighPrior (r m : ℕ) (a : Fin r → ℝ) (γ : ℝ) :
    Measure (Matrix (Fin r) (Fin r) ℂ) :=
  let μ := sizeBiasedPrior r m a
  let E : Set (Matrix (Fin r) (Fin r) ℂ) := {G | γ ≤ normalizedNuclear G}
  (μ E)⁻¹ • μ.restrict E

/-- Conditioning any probability measure `μ` on a measurable event `E` with `0 < μ.real E`
changes the average of any density-matrix-valued function by at most `μ.real Eᶜ` in trace
distance (`main.tex:1192`). -/
theorem traceDistance_cond_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    (hE_pos : 0 < μ.real E) {Φ : Ω → Matrix ι ι ℂ}
    (hΦ_dm : ∀ᵐ ω ∂μ, IsDensityMatrix (Φ ω))
    (hΦ_int : ∀ i j, Integrable (fun ω ↦ Φ ω i j) μ) :
    traceDistance (matrixIntegral Φ ((μ E)⁻¹ • μ.restrict E)) (matrixIntegral Φ μ) ≤
      μ.real Eᶜ := by
  let p : ℝ := μ.real E
  let δ : ℝ := μ.real Eᶜ
  have hp_pos : 0 < p := hE_pos
  have hp_add : p + δ = 1 := by
    have := measureReal_add_measureReal_compl hE (μ := μ)
    simpa [p, δ] using this
  have hμE_ne_top : μ E ≠ ⊤ := measure_ne_top μ E
  have hμE_ne_zero : μ E ≠ 0 := by
    intro h0; simp [p, Measure.real, h0] at hp_pos
  have hcond_prob : IsProbabilityMeasure ((μ E)⁻¹ • μ.restrict E) := by
    constructor
    simp [ENNReal.inv_mul_cancel hμE_ne_zero hμE_ne_top]
  let ΨE : Matrix ι ι ℂ := matrixIntegral Φ ((μ E)⁻¹ • μ.restrict E)
  have hΨE_dm : IsDensityMatrix ΨE := by
    refine isDensityMatrix_matrixIntegral (fun i j ↦ ?_) ?_
    · exact (hΦ_int i j).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hμE_ne_zero)
    · exact Measure.ae_smul_measure (ae_restrict_of_ae hΦ_dm) _
  by_cases hδ0 : δ = 0
  · have hμEc : μ Eᶜ = 0 := by
      have hfin : μ Eᶜ ≠ ⊤ := measure_ne_top μ Eᶜ
      have : (μ Eᶜ).toReal = 0 := hδ0
      exact (ENNReal.toReal_eq_zero_iff (μ Eᶜ)).mp this |>.resolve_right hfin
    have hp1 : p = 1 := by linarith
    have hμE1 : μ E = 1 := by
      have h1 : μ E + μ Eᶜ = 1 := by
        simpa using measure_add_measure_compl hE (μ := μ)
      simpa [hμEc] using h1
    have hres_eq : μ.restrict E = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμEc)
    have hsame : (μ E)⁻¹ • μ.restrict E = μ := by rw [hμE1, inv_one, one_smul, hres_eq]
    rw [hsame, traceDistance_self]
    exact ENNReal.toReal_nonneg
  have hδ_pos : 0 < δ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hδ0)
  have hμEc_ne_zero : μ Eᶜ ≠ 0 := by
    intro h0; simp [δ, Measure.real, h0] at hδ_pos
  have hμEc_ne_top : μ Eᶜ ≠ ⊤ := measure_ne_top μ Eᶜ
  have hc_prob : IsProbabilityMeasure ((μ Eᶜ)⁻¹ • μ.restrict Eᶜ) := by
    constructor
    simp [ENNReal.inv_mul_cancel hμEc_ne_zero hμEc_ne_top]
  let ΨEc : Matrix ι ι ℂ := matrixIntegral Φ ((μ Eᶜ)⁻¹ • μ.restrict Eᶜ)
  have hΨEc_dm : IsDensityMatrix ΨEc := by
    refine isDensityMatrix_matrixIntegral (fun i j ↦ ?_) ?_
    · exact (hΦ_int i j).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hμEc_ne_zero)
    · exact Measure.ae_smul_measure (ae_restrict_of_ae hΦ_dm) _
  have hdecomp : matrixIntegral Φ μ = (p : ℂ) • ΨE + (δ : ℂ) • ΨEc := by
    ext i j
    simp only [matrixIntegral_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ΨE, ΨEc]
    rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_inv,
      Complex.real_smul, Complex.real_smul]
    have hsplit := (integral_add_compl hE (hΦ_int i j)).symm
    rw [hsplit]
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp_pos)
    have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)
    change ∫ ω in E, Φ ω i j ∂μ + ∫ ω in Eᶜ, Φ ω i j ∂μ =
      (p : ℂ) * (((p⁻¹ : ℝ) : ℂ) * ∫ ω in E, Φ ω i j ∂μ) +
        (δ : ℂ) * (((δ⁻¹ : ℝ) : ℂ) * ∫ ω in Eᶜ, Φ ω i j ∂μ)
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul, ← mul_assoc, mul_inv_cancel₀ hδ_ne, one_mul]
  have hdiff : ΨE - matrixIntegral Φ μ = (δ : ℂ) • (ΨE - ΨEc) := by
    rw [hdecomp]
    have h1mp : (1 : ℂ) - (p : ℂ) = (δ : ℂ) := by
      have : (1 : ℝ) - p = δ := by linarith
      exact_mod_cast this
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (ΨE i j) * h1mp
  change traceDistance ΨE (matrixIntegral Φ μ) ≤ δ
  rw [traceDistance, hdiff, Matrix.traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg hδ_pos.le, mul_div_assoc]
  have hle1 : traceDistance ΨE ΨEc ≤ 1 := traceDistance_le_one hΨE_dm hΨEc_dm
  calc
    δ * ((ΨE - ΨEc).traceNorm / 2) = δ * traceDistance ΨE ΨEc := rfl
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hle1 hδ_pos.le
    _ = δ := mul_one δ

private lemma measurableSet_rank_le (r k : ℕ) :
    MeasurableSet {G : Matrix (Fin r) (Fin r) ℂ | G.rank ≤ k} := by
  classical
  have hrank_eq : {G : Matrix (Fin r) (Fin r) ℂ | G.rank ≤ k} =
      ⋃ n : ℕ, (fun p : Matrix (Fin r) (Fin k) ℂ × Matrix (Fin k) (Fin r) ℂ ↦ p.1 * p.2) ''
        ({A | ∀ i j, ‖A i j‖ ≤ (n : ℝ)} ×ˢ {B | ∀ i j, ‖B i j‖ ≤ (n : ℝ)}) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_prod]
    constructor
    · intro hG
      let S := LinearMap.range G.mulVecLin
      have hfin : Module.finrank ℂ S ≤ k := hG
      let b := Module.Basis.ofVectorSpace ℂ S
      have hb_card : Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ S) =
          Module.finrank ℂ S := by
        rw [← Module.finrank_eq_card_basis b]
      let e : Module.Basis.ofVectorSpaceIndex ℂ S ↪ Fin k :=
        (Fintype.equivFinOfCardEq hb_card).toEmbedding.trans (Fin.castLEEmb hfin)
      let A : Matrix (Fin r) (Fin k) ℂ := Matrix.of fun i j ↦
        if h : ∃ u, e u = j then (b h.choose : Fin r → ℂ) i else 0
      let B : Matrix (Fin k) (Fin r) ℂ := Matrix.of fun j l ↦
        if h : ∃ u, e u = j then
          b.repr ⟨G.mulVecLin (Pi.single l 1), LinearMap.mem_range_self _ _⟩ h.choose
        else 0
      have hAB : A * B = G := by
        ext i l
        have hcol : G.mulVecLin (Pi.single l 1) = fun x ↦ G x l := by
          ext x; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hsum := b.sum_repr ⟨G.mulVecLin (Pi.single l 1), LinearMap.mem_range_self _ _⟩
        have hi := congrFun (congrArg Subtype.val hsum) i
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at hi
        have hgi : G.mulVecLin (Pi.single l 1) i = G i l := congrFun hcol i
        rw [hgi] at hi
        rw [← hi, Matrix.mul_apply]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
        · rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ e.injective h)]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hex : ∃ u', e u' = e u := ⟨u, rfl⟩
          have hch : hex.choose = u := e.injective hex.choose_spec
          simp only [A, B, Matrix.of_apply, hex, ↓reduceDIte, hch, mul_comm]
        · intro j _ hj
          have hnot : ¬ ∃ u, e u = j := by
            rintro ⟨u, rfl⟩; exact hj (Finset.mem_image_of_mem e (Finset.mem_univ u))
          simp only [A, Matrix.of_apply, hnot, ↓reduceDIte, zero_mul]
      let M : ℝ := (∑ p : Fin r × Fin k, ‖A p.1 p.2‖) + (∑ q : Fin k × Fin r, ‖B q.1 q.2‖)
      refine ⟨Nat.ceil M, ⟨A, B⟩, ⟨?_, ?_⟩, hAB⟩
      · intro i j
        have h1 : ‖A i j‖ ≤ ∑ p : Fin r × Fin k, ‖A p.1 p.2‖ :=
          Finset.single_le_sum (f := fun p : Fin r × Fin k ↦ ‖A p.1 p.2‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (i, j))
        have h2 : 0 ≤ ∑ q : Fin k × Fin r, ‖B q.1 q.2‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        exact (by linarith only [h1, h2] : ‖A i j‖ ≤ M).trans (Nat.le_ceil M)
      · intro j l
        have h1 : ‖B j l‖ ≤ ∑ q : Fin k × Fin r, ‖B q.1 q.2‖ :=
          Finset.single_le_sum (f := fun q : Fin k × Fin r ↦ ‖B q.1 q.2‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (j, l))
        have h2 : 0 ≤ ∑ p : Fin r × Fin k, ‖A p.1 p.2‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        exact (by linarith only [h1, h2] : ‖B j l‖ ≤ M).trans (Nat.le_ceil M)
    · rintro ⟨_, ⟨A, B⟩, _, rfl⟩
      exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  rw [hrank_eq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hcomp_mat (m₁ m₂ : ℕ) :
      IsCompact {X : Matrix (Fin m₁) (Fin m₂) ℂ | ∀ i j, ‖X i j‖ ≤ (n : ℝ)} := by
    have heq : {X : Matrix (Fin m₁) (Fin m₂) ℂ | ∀ i j, ‖X i j‖ ≤ (n : ℝ)} =
        Set.pi Set.univ fun _ : Fin m₁ ↦
          Set.pi Set.univ fun _ : Fin m₂ ↦ Metric.closedBall (0 : ℂ) (n : ℝ) := by
      ext X
      constructor
      · intro h i _ j _
        simpa [Metric.mem_closedBall, dist_zero_right] using h i j
      · intro h i j
        simpa [Metric.mem_closedBall, dist_zero_right] using
          h i (Set.mem_univ _) j (Set.mem_univ _)
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (n : ℝ)
  have hmul_cont :
      Continuous (fun p : Matrix (Fin r) (Fin k) ℂ × Matrix (Fin k) (Fin r) ℂ ↦ p.1 * p.2) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun t _ ↦
      ((continuous_apply t).comp ((continuous_apply i).comp continuous_fst :
        Continuous fun p : Matrix (Fin r) (Fin k) ℂ × Matrix (Fin k) (Fin r) ℂ ↦ p.1 i)).mul
        ((continuous_apply j).comp ((continuous_apply t).comp continuous_snd :
          Continuous fun p : Matrix (Fin r) (Fin k) ℂ × Matrix (Fin k) (Fin r) ℂ ↦ p.2 t))
  exact (((hcomp_mat r k).prod (hcomp_mat k r)).image hmul_cont).isClosed.measurableSet

private lemma measurableSet_normalizedNuclear_ge (r : ℕ) (γ : ℝ) :
    MeasurableSet {G : Matrix (Fin r) (Fin r) ℂ | γ ≤ normalizedNuclear G} := by
  have heq : {G : Matrix (Fin r) (Fin r) ℂ | γ ≤ normalizedNuclear G} =
      {G | γ ≤ G.traceNorm / (Real.sqrt (r : ℝ) * ‖matrixVec G‖)} := by
    ext G; simp only [Set.mem_ofPred_eq, normalizedNuclear_eq]
  rw [heq]
  exact measurableSet_le measurable_const
    ((continuous_traceNorm r).measurable.div
      (measurable_const.mul (continuous_norm.comp continuous_matrixVec).measurable))

private lemma exists_large_threshold_separation {c'_g β C₂ : ℝ}
    (hc'_g : 0 < c'_g) (hβ : 0 < β) :
    ∃ R : ℝ, ∀ x : ℝ, R ≤ x →
      4 ≤ Real.log x ∧
      2 / (Real.log x) ^ 2 ≤ Real.log 4 / 2 ∧
      (Real.log x) ^ (-2 : ℝ) ≤ c'_g * β ^ 2 / 4 ∧
      Real.exp (-(Real.log 4 / 2) * (x ^ 2 / (Real.log x) ^ C₂)) ≤ 1 / x ∧
      Real.exp (-(c'_g * β ^ 2 / 4) * x ^ 2) ≤ 1 / x := by
  have h1 : ∀ᶠ x : ℝ in atTop, 4 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 4
  have h2 : ∀ᶠ x : ℝ in atTop, 2 / (Real.log x) ^ 2 ≤ Real.log 4 / 2 := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
      (Real.sqrt (4 / Real.log 4) + 1)] with x hx
    have hpos : 0 < Real.log x := by linarith only [hx, Real.sqrt_nonneg (4 / Real.log 4)]
    have hsq : 4 / Real.log 4 ≤ (Real.log x) ^ 2 := by
      have hlt : Real.sqrt (4 / Real.log 4) ≤ Real.log x := by linarith only [hx]
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ Real.log 4 / 2)
    have hsimp : Real.log 4 / 2 * (4 / Real.log 4) = 2 := by field_simp [ne_of_gt hlog4]; ring
    linarith only [hmul, hsimp]
  have h3 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (-2 : ℝ) ≤ c'_g * β ^ 2 / 4 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
      (Real.sqrt (4 / (c'_g * β ^ 2)) + 1)] with x hx
    have hpos : 0 < Real.log x := by
      linarith only [hx, Real.sqrt_nonneg (4 / (c'_g * β ^ 2))]
    rw [Real.rpow_neg hpos.le, Real.rpow_two, inv_le_comm₀ (sq_pos_of_pos hpos) (by positivity)]
    have hlt : Real.sqrt (4 / (c'_g * β ^ 2)) ≤ Real.log x := by linarith only [hx]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have heq : (c'_g * β ^ 2 / 4)⁻¹ = 4 / (c'_g * β ^ 2) := by ring
    rwa [heq]
  have h4 : ∀ᶠ x : ℝ in atTop,
      Real.exp (-(Real.log 4 / 2) * (x ^ 2 / (Real.log x) ^ C₂)) ≤ 1 / x := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlim := (isLittleO_log_rpow_rpow_atTop C₂ one_pos).tendsto_div_nhds_zero
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.log 4 / 2)),
      Filter.eventually_gt_atTop (2 : ℝ)] with x hx hx2
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx2])
    have h1' : (Real.log x) ^ C₂ / x < Real.log 4 / 2 := by simpa [Real.rpow_one] using hx
    have h2' : x ≤ (Real.log 4 / 2) * (x ^ 2 / (Real.log x) ^ C₂) := by
      have hlt := (div_lt_iff₀ (by linarith only [hx2] : 0 < x)).mp h1'
      rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos C₂)]
      nlinarith only [hlt, hx2]
    have hlog_le : Real.log x ≤ x :=
      (Real.log_le_sub_one_of_pos (by linarith only [hx2])).trans (by linarith only [hx2])
    calc
      Real.exp (-(Real.log 4 / 2) * (x ^ 2 / (Real.log x) ^ C₂))
        ≤ Real.exp (-Real.log x) := Real.exp_le_exp.mpr (by linarith only [h2', hlog_le])
      _ = 1 / x := by
          rw [Real.exp_neg, Real.exp_log (by linarith only [hx2]), inv_eq_one_div]
  have h5 : ∀ᶠ x : ℝ in atTop, Real.exp (-(c'_g * β ^ 2 / 4) * x ^ 2) ≤ 1 / x := by
    filter_upwards [Filter.eventually_gt_atTop (max 2 (4 / (c'_g * β ^ 2)))] with x hx
    have hx2 : 2 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxC : 4 / (c'_g * β ^ 2) < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hlog_le : Real.log x ≤ x :=
      (Real.log_le_sub_one_of_pos (by linarith only [hx2])).trans (by linarith only [hx2])
    have hmul : x ≤ (c'_g * β ^ 2 / 4) * x ^ 2 := by
      have h1' := mul_le_mul_of_nonneg_right hxC.le (by positivity : (0 : ℝ) ≤ c'_g * β ^ 2 / 4)
      have hsimp : 4 / (c'_g * β ^ 2) * (c'_g * β ^ 2 / 4) = 1 := by
        field_simp [ne_of_gt hc'_g, ne_of_gt hβ]
      nlinarith only [h1', hsimp, hx2]
    calc
      Real.exp (-(c'_g * β ^ 2 / 4) * x ^ 2) ≤ Real.exp (-Real.log x) :=
        Real.exp_le_exp.mpr (by linarith only [hmul, hlog_le])
      _ = 1 / x := by
          rw [Real.exp_neg, Real.exp_log (by linarith only [hx2]), inv_eq_one_div]
  exact Filter.eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and h5))))

/-- **Section 4.1 master separation package (`eq:base-gap`)**:
there exist universal constants `γ > 0`, `α_star ∈ (0, 1)` with `√α_star ≤ γ / 4`, `C₂ ≥ 2`,
`r₀ ≥ 16`, and for every `r ≥ r₀`: a copy count `m ≥ r² / (log r)^{C₂}` and two phase-invariant
probability priors `Π₀, Π̃₁` on nonzero `r × r` matrices such that:
1. `rank G ≤ α_star * r` and `T(G) ≤ γ / 4` `Π₀`-a.s.;
2. `γ ≤ T(G)` `Π̃₁`-a.s.;
3. `d_tr(avgPureState Π₀ m, avgPureState Π̃₁ m) ≤ 1 / 12` (and in fact `≤ 3 / r`). -/
theorem base_separated_priors_package :
    ∃ (γ α_star C₂ : ℝ) (r₀ : ℕ),
      0 < γ ∧ γ ≤ 1 ∧ 0 < α_star ∧ Real.sqrt α_star ≤ γ / 4 ∧ 2 ≤ C₂ ∧ 16 ≤ r₀ ∧
      ∀ r : ℕ, r₀ ≤ r →
        ∃ (m : ℕ) (μ₀ μ₁ : Measure (Matrix (Fin r) (Fin r) ℂ)),
          1 ≤ m ∧ (r : ℝ) ^ 2 / (Real.log r) ^ C₂ ≤ (m : ℝ) ∧
          IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧
          (∀ᵐ G ∂μ₀, G ≠ 0) ∧ (∀ᵐ G ∂μ₁, G ≠ 0) ∧
          (∀ c : ℂ, ‖c‖ = 1 → μ₀.map (fun G ↦ c • G) = μ₀) ∧
          (∀ c : ℂ, ‖c‖ = 1 → μ₁.map (fun G ↦ c • G) = μ₁) ∧
          (∀ᵐ G ∂μ₀, (G.rank : ℝ) ≤ α_star * (r : ℝ) ∧ normalizedNuclear G ≤ γ / 4) ∧
          (∀ᵐ G ∂μ₁, γ ≤ normalizedNuclear G) ∧
          traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) ≤ 3 / (r : ℝ) := by
  classical
  obtain ⟨c_g, c'_g, hc_g, hc'_g, hgin⟩ := ginibre_nuclear_norm_tail
  let β : ℝ := 1 / 2
  let c₀ : ℝ := 1 / 4
  let κ : ℝ := min 1 (c_g * c₀ * β ^ (3 / 2 : ℝ))
  let γ : ℝ := κ / 2
  have hκ_pos : 0 < κ := lt_min one_pos (by positivity)
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := by
    have hle := min_le_left 1 (c_g * c₀ * β ^ (3 / 2 : ℝ))
    dsimp [γ]; linarith only [hle]
  let α_star : ℝ := (γ / 4) ^ 2
  have hα_pos : 0 < α_star := by positivity
  have hsqrt_α : Real.sqrt α_star ≤ γ / 4 := by
    rw [Real.sqrt_sq (by positivity)]
  obtain ⟨C₂, r₁, hC₂, hr₁, hpkg⟩ := base_indistinguishability_package α_star hα_pos
  obtain ⟨R, hR⟩ := exists_large_threshold_separation (c'_g := c'_g) (β := β) (C₂ := C₂)
    hc'_g (by positivity)
  let r₀ : ℕ := max (max 16 r₁) (Nat.ceil R + 1)
  refine ⟨γ, α_star, C₂, r₀, hγ_pos, hγ_le1, hα_pos, hsqrt_α, hC₂,
    le_trans (le_max_left _ _) (le_max_left _ _), fun r hr ↦ ?_⟩
  have hr16 : 16 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hrr₁ : r₁ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hrR : R ≤ (r : ℝ) := by
    have h1 : Nat.ceil R + 1 ≤ r := le_trans (le_max_right _ _) hr
    have h2 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h3 : (Nat.ceil R : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith only [h2, h3]
  obtain ⟨hlog4, h2log, hinvlog, hexp_m, hexp_r⟩ := hR (r : ℝ) hrR
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨m, B, a₀, a₁, hm1, hB1, ha₀, ha₁, hsum₀, hsum₁, hle₀, hle₁, hsupp₀, hmod₁,
    hm_ge, hθ_log2, hdt_base⟩ := hpkg r hrr₁
  let μ₀ := sizeBiasedPrior r m a₀
  let μ₁_raw := sizeBiasedPrior r m a₁
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_sizeBiasedPrior ha₀ hsum₀
  have : IsProbabilityMeasure μ₁_raw := isProbabilityMeasure_sizeBiasedPrior ha₁ hsum₁
  let E : Set (Matrix (Fin r) (Fin r) ℂ) := {G | γ ≤ normalizedNuclear G}
  have hmeas_E : MeasurableSet E := measurableSet_normalizedNuclear_ge r γ
  have hEc_le : μ₁_raw.real Eᶜ ≤ 2 / (r : ℝ) := by
    have hS_tail : μ₁_raw.real {G | 4 < ‖matrixVec G‖ ^ 2} ≤ 1 / (r : ℝ) := by
      have h1 := sizeBiasedPrior_frobenius_tail (m := m) ha₁ hsum₁ hle₁
      have hζm : 2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2 ≤ (Real.log 4 / 2) * (m : ℝ) := by
        have hstep : 2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) ≤ Real.log 4 / 2 := by
          have hrew : (B / (r : ℝ)) ^ 2 * (m : ℝ) = (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2 := by ring
          have h2' : (Real.log r) ^ (-2 : ℝ) = 1 / (Real.log r) ^ 2 := by
            rw [Real.rpow_neg (by linarith only [hlog4]), Real.rpow_two, one_div]
          have hθ' : (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2 ≤ 1 / (Real.log r) ^ 2 := h2' ▸ hθ_log2
          calc
            2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) = 2 * ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) := by
              rw [mul_assoc, hrew]
            _ ≤ 2 * (1 / (Real.log r) ^ 2) := by linarith only [hθ']
            _ = 2 / (Real.log r) ^ 2 := by ring
            _ ≤ Real.log 4 / 2 := h2log
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith only [hstep, hm0]
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      calc
        μ₁_raw.real {G | 4 < ‖matrixVec G‖ ^ 2}
          ≤ Real.exp (2 * (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2 - (m : ℝ) * Real.log 4) := h1
        _ ≤ Real.exp (-(Real.log 4 / 2) * (m : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith only [hζm])
        _ ≤ Real.exp (-(Real.log 4 / 2) * ((r : ℝ) ^ 2 / (Real.log r) ^ C₂)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hm_ge, hlog4_pos])
        _ ≤ 1 / (r : ℝ) := hexp_m
    have hN_tail : μ₁_raw.real {G | G.traceNorm < κ * Real.sqrt (r : ℝ)} ≤ 1 / (r : ℝ) := by
      have hmeas_N :
          MeasurableSet {G : Matrix (Fin r) (Fin r) ℂ | G.traceNorm < κ * Real.sqrt (r : ℝ)} :=
        (isOpen_lt (continuous_traceNorm r) continuous_const).measurableSet
      have htr := sizeBiasedPrior_event_le_sqrt_base (m := m) ha₁ hsum₁ hle₁ hmeas_N
      have hbase : (wishartBaseLaw r a₁).real {G | G.traceNorm < κ * Real.sqrt (r : ℝ)} ≤
          Real.exp (-c'_g * β ^ 2 * (r : ℝ) ^ 2) := by
        have hblock' : β * (r : ℝ) ≤
            ((Finset.univ.filter fun i : Fin r ↦ c₀ / (r : ℝ) ≤ a₁ i).card : ℝ) := by
          refine hmod₁.trans ?_
          have hsub_fin :
              Finset.univ.filter (fun i : Fin r ↦ 1 / 4 / (r : ℝ) ≤ a₁ i ∧ a₁ i ≤ 4 / (r : ℝ)) ⊆
              Finset.univ.filter (fun i : Fin r ↦ c₀ / (r : ℝ) ≤ a₁ i) := fun i hi ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
          exact_mod_cast Finset.card_le_card hsub_fin
        have hsub : {G : Matrix (Fin r) (Fin r) ℂ | G.traceNorm < κ * Real.sqrt (r : ℝ)} ⊆
            {G | G.traceNorm < c_g * c₀ * β ^ (3 / 2 : ℝ) * Real.sqrt (r : ℝ)} := by
          intro G hG
          simp only [Set.mem_ofPred_eq] at hG ⊢
          have hκ_le : κ ≤ c_g * c₀ * β ^ (3 / 2 : ℝ) := min_le_right _ _
          exact lt_of_lt_of_le hG (mul_le_mul_of_nonneg_right hκ_le (Real.sqrt_nonneg _))
        have hβr : 1 ≤ β * (r : ℝ) := by
          have hr16' : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr16
          dsimp [β]; linarith only [hr16']
        exact (measureReal_mono hsub).trans
          (wishartBaseLaw_nuclear_tail (by norm_num [c₀]) (by norm_num [β]) hc_g hc'_g hgin
            hblock' hβr)
      have hζm2 : (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2 ≤ (c'_g * β ^ 2 / 4) * (r : ℝ) ^ 2 := by
        have hm_le_r2 : (m : ℝ) ≤ (r : ℝ) ^ 2 := by
          have hB2 : 1 ≤ B ^ 2 := by nlinarith only [hB1]
          have hlog_inv_le1 : (Real.log r) ^ (-2 : ℝ) ≤ 1 := by
            rw [Real.rpow_neg (by linarith only [hlog4]), Real.rpow_two]
            exact inv_le_one_of_one_le₀ (by nlinarith only [hlog4])
          have h1 : (m : ℝ) * B ^ 2 / (r : ℝ) ^ 2 ≤ 1 := hθ_log2.trans hlog_inv_le1
          have h2 := (div_le_one (sq_pos_of_pos hr_pos)).mp h1
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith only [h2, hB2, hm0]
        have hrew : (B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2 =
            ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) * (m : ℝ) := by ring
        rw [hrew]
        calc
          ((m : ℝ) * B ^ 2 / (r : ℝ) ^ 2) * (m : ℝ)
            ≤ (Real.log r) ^ (-2 : ℝ) * (r : ℝ) ^ 2 :=
              mul_le_mul hθ_log2 hm_le_r2 (Nat.cast_nonneg m) (by positivity)
          _ ≤ (c'_g * β ^ 2 / 4) * (r : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hinvlog (sq_nonneg _)
      calc
        μ₁_raw.real {G | G.traceNorm < κ * Real.sqrt (r : ℝ)}
          ≤ Real.exp ((B / (r : ℝ)) ^ 2 * (m : ℝ) ^ 2) *
              Real.sqrt ((wishartBaseLaw r a₁).real {G | G.traceNorm < κ * Real.sqrt (r : ℝ)}) :=
                htr
        _ ≤ Real.exp ((c'_g * β ^ 2 / 4) * (r : ℝ) ^ 2) *
              Real.sqrt (Real.exp (-c'_g * β ^ 2 * (r : ℝ) ^ 2)) :=
            mul_le_mul (Real.exp_le_exp.mpr hζm2) (Real.sqrt_le_sqrt hbase)
              (Real.sqrt_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (-(c'_g * β ^ 2 / 4) * (r : ℝ) ^ 2) := by
            rw [← Real.exp_half, ← Real.exp_add]; congr 1; ring
        _ ≤ 1 / (r : ℝ) := hexp_r
    have hEc_sub : Eᶜ ⊆ {G | 4 < ‖matrixVec G‖ ^ 2} ∪
        {G | G.traceNorm < κ * Real.sqrt (r : ℝ)} ∪ {0} := by
      intro G hG
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_lt] at hnot
      obtain ⟨⟨hS, hN⟩, hG0⟩ := hnot
      have hnorm_pos : 0 < ‖matrixVec G‖ := norm_pos_iff.mpr (mt (matrixVec_eq_zero_iff G).mp hG0)
      have hnorm_le2 : ‖matrixVec G‖ ≤ 2 := by nlinarith only [hS, hnorm_pos]
      have hT : γ ≤ normalizedNuclear G := by
        rw [normalizedNuclear_eq, le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hr_pos) hnorm_pos)]
        calc
          γ * (Real.sqrt (r : ℝ) * ‖matrixVec G‖)
            ≤ γ * (Real.sqrt (r : ℝ) * 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hnorm_le2 (Real.sqrt_nonneg _)) hγ_pos.le
          _ = κ * Real.sqrt (r : ℝ) := by dsimp [γ]; ring
          _ ≤ G.traceNorm := hN
      exact hG hT
    have hzero_m : μ₁_raw.real {0} = 0 := by
      have hae := ae_ne_zero_sizeBiasedPrior (m := m) hsum₁
      rw [ae_iff] at hae
      have h0 : μ₁_raw {0} = 0 := by simpa [Set.ofPred_eq_eq_singleton] using hae
      simp [Measure.real, h0]
    calc
      μ₁_raw.real Eᶜ
        ≤ μ₁_raw.real ({G | 4 < ‖matrixVec G‖ ^ 2} ∪
            {G | G.traceNorm < κ * Real.sqrt (r : ℝ)} ∪ {0}) := measureReal_mono hEc_sub
      _ ≤ μ₁_raw.real ({G | 4 < ‖matrixVec G‖ ^ 2} ∪
            {G | G.traceNorm < κ * Real.sqrt (r : ℝ)}) + μ₁_raw.real {0} := measureReal_union_le _ _
      _ ≤ μ₁_raw.real {G | 4 < ‖matrixVec G‖ ^ 2} +
            μ₁_raw.real {G | G.traceNorm < κ * Real.sqrt (r : ℝ)} + 0 := by
          rw [hzero_m]
          exact add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ 1 / (r : ℝ) + 1 / (r : ℝ) + 0 := by linarith only [hS_tail, hN_tail]
      _ = 2 / (r : ℝ) := by ring
  have hE_pos : 0 < μ₁_raw.real E := by
    have hadd := measureReal_add_measureReal_compl hmeas_E (μ := μ₁_raw)
    simp only [probReal_univ] at hadd
    have hr16' : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr16
    have hlt : 2 / (r : ℝ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith only [hr16']
    linarith only [hadd, hEc_le, hlt]
  let μ₁ := conditionedHighPrior r m a₁ γ
  have hμ₁_ne_zero : μ₁_raw E ≠ 0 := by
    intro h0; simp [Measure.real, h0] at hE_pos
  have hμ₁_ne_top : μ₁_raw E ≠ ⊤ := measure_ne_top μ₁_raw E
  have hμ₁_prob : IsProbabilityMeasure μ₁ := by
    constructor
    simp only [μ₁, conditionedHighPrior, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ₁_ne_zero hμ₁_ne_top
  have hμ₁_phase (c : ℂ) (hc : ‖c‖ = 1) : μ₁.map (fun G ↦ c • G) = μ₁ := by
    have hf_meas : Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ c • G) :=
      (continuous_const_smul c).measurable
    have hE_inv : (fun G : Matrix (Fin r) (Fin r) ℂ ↦ c • G) ⁻¹' E = E := by
      ext G; simp [E, normalizedNuclear_smul_phase hc]
    have hraw := sizeBiasedPrior_map_phase (m := m) a₁ hc
    ext s hs
    change (Measure.map (fun G ↦ c • G) ((μ₁_raw E)⁻¹ • μ₁_raw.restrict E)) s =
      ((μ₁_raw E)⁻¹ • μ₁_raw.restrict E) s
    rw [Measure.map_apply hf_meas hs, smul_apply, smul_apply,
      Measure.restrict_apply (hf_meas hs), Measure.restrict_apply hs,
      ← hE_inv, ← Set.preimage_inter, ← Measure.map_apply hf_meas (hs.inter hmeas_E),
      hraw, hE_inv]
  have hμ₀_low : ∀ᵐ G ∂μ₀, (G.rank : ℝ) ≤ α_star * (r : ℝ) ∧ normalizedNuclear G ≤ γ / 4 := by
    have hrank_ae : ∀ᵐ G ∂wishartBaseLaw r a₀, (G.rank : ℝ) ≤ α_star * (r : ℝ) := by
      rw [wishartBaseLaw_eq, ae_map_iff (measurable_wishartMatrix a₀).aemeasurable]
      · refine .of_forall fun t ↦ ?_
        have hle_diag : (wishartMatrix a₀ t.1 t.2.1 t.2.2).rank ≤
            (Matrix.diagonal (fun i : Fin r ↦ (Real.sqrt (a₀ i) : ℂ))).rank := by
          rw [wishartMatrix_eq]
          exact (Matrix.rank_mul_le_left _ _).trans
            ((Matrix.rank_mul_le_left _ _).trans
              ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
        have hdiag_eq :
            (Matrix.diagonal (fun i : Fin r ↦ (Real.sqrt (a₀ i) : ℂ))).rank =
            (Finset.univ.filter fun i : Fin r ↦ 0 < a₀ i).card := by
          rw [Matrix.rank_diagonal, Fintype.card_subtype]
          refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
          simp only [ne_eq, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (ha₀ i)]
          exact ⟨fun h ↦ lt_of_le_of_ne (ha₀ i) (Ne.symm h), fun h ↦ ne_of_gt h⟩
        exact (Nat.cast_le.mpr (hle_diag.trans_eq hdiag_eq)).trans hsupp₀
      · set k : ℕ := Nat.floor (α_star * (r : ℝ))
        have hset_eq : {G : Matrix (Fin r) (Fin r) ℂ | (G.rank : ℝ) ≤ α_star * (r : ℝ)} =
            {G : Matrix (Fin r) (Fin r) ℂ | G.rank ≤ k} := by
          ext G
          simp only [Set.mem_ofPred_eq, k,
            Nat.le_floor_iff (mul_nonneg hα_pos.le (Nat.cast_nonneg r))]
        rw [hset_eq]
        exact measurableSet_rank_le r k
    have hrank_μ₀ : ∀ᵐ G ∂μ₀, (G.rank : ℝ) ≤ α_star * (r : ℝ) := by
      rw [show μ₀ = _ from sizeBiasedPrior_eq r m a₀]
      exact withDensity_absolutelyContinuous _ _ hrank_ae
    filter_upwards [hrank_μ₀, ae_ne_zero_sizeBiasedPrior (m := m) hsum₀] with G hrank hG0
    exact ⟨hrank, (normalizedNuclear_le_sqrt_of_rank_le hα_pos.le hG0 hrank).trans hsqrt_α⟩
  have hμ₁_high : ∀ᵐ G ∂μ₁, γ ≤ normalizedNuclear G := by
    exact Measure.ae_smul_measure (ae_restrict_mem hmeas_E) _
  -- Trace distance `d_tr(avgPureState μ₀ m, avgPureState μ₁ m) ≤ 1 / r + 2 / r = 3 / r`.
  have hint_pure (f g : Fin m → Fin r × Fin r) :
      Integrable (fun G : Matrix (Fin r) (Fin r) ℂ ↦
        tensorPowMatrix (pureState (normalizedVec G)) m f g) μ₁_raw := by
    have hbd (G : Matrix (Fin r) (Fin r) ℂ) :
        ‖tensorPowMatrix (pureState (normalizedVec G)) m f g‖ ≤ 1 := by
      rw [tensorPowMatrix_apply, norm_prod]
      calc
        ∏ t : Fin m, ‖pureState (normalizedVec G) (f t) (g t)‖
          ≤ ∏ _t : Fin m, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ?_
            rw [pureState_apply, norm_mul, norm_star]
            by_cases hG0 : G = 0
            · subst hG0
              rw [← Prod.mk.eta (p := f t), ← Prod.mk.eta (p := g t),
                normalizedVec_apply, normalizedVec_apply]
              simp
            · have hn := norm_normalizedVec hG0
              have h1 : ‖(normalizedVec G).ofLp (f t)‖ ≤ 1 := hn ▸ PiLp.norm_apply_le _ (f t)
              have h2 : ‖(normalizedVec G).ofLp (g t)‖ ≤ 1 := hn ▸ PiLp.norm_apply_le _ (g t)
              nlinarith only [h1, h2, norm_nonneg ((normalizedVec G).ofLp (f t)),
                norm_nonneg ((normalizedVec G).ofLp (g t))]
        _ = 1 := by simp
    have hmeas_pure : Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦
        tensorPowMatrix (pureState (normalizedVec G)) m f g) := by
      simp only [tensorPowMatrix_apply, pureState_apply]
      refine Finset.measurable_prod _ fun t _ ↦ ?_
      have hcoord (p : Fin r × Fin r) :
          Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (normalizedVec G).ofLp p) :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℂ) p).measurable.comp measurable_normalizedVec
      exact (hcoord (f t)).mul (Complex.continuous_conj.measurable.comp (hcoord (g t)))
    exact (integrable_const (1 : ℝ)).mono' hmeas_pure.aestronglyMeasurable (.of_forall hbd)
  have hdt_cond : traceDistance (avgPureState μ₁ m) (avgPureState μ₁_raw m) ≤ 2 / (r : ℝ) := by
    have hdm : ∀ᵐ G ∂μ₁_raw, IsDensityMatrix (tensorPowMatrix (pureState (normalizedVec G)) m) := by
      filter_upwards [ae_ne_zero_sizeBiasedPrior (m := m) hsum₁] with G hG0
      exact isDensityMatrix_tensorPowMatrix (isDensityMatrix_pureState (norm_normalizedVec hG0)) m
    rw [avgPureState_eq, avgPureState_eq]
    exact (traceDistance_cond_le hmeas_E hE_pos hdm hint_pure).trans hEc_le
  have hdt_total : traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) ≤ 3 / (r : ℝ) := by
    calc
      traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m)
        ≤ traceDistance (avgPureState μ₀ m) (avgPureState μ₁_raw m) +
            traceDistance (avgPureState μ₁_raw m) (avgPureState μ₁ m) :=
          traceDistance_triangle _ _ _
      _ = traceDistance (sizeBiasedAvgPureState r m a₀) (sizeBiasedAvgPureState r m a₁) +
            traceDistance (avgPureState μ₁ m) (avgPureState μ₁_raw m) := by
          rw [traceDistance_comm (avgPureState μ₁_raw m), avgPureState_eq, avgPureState_eq,
            sizeBiasedAvgPureState_eq, sizeBiasedAvgPureState_eq]
      _ ≤ (r : ℝ)⁻¹ + 2 / (r : ℝ) := add_le_add hdt_base hdt_cond
      _ = 3 / (r : ℝ) := by rw [inv_eq_one_div]; ring
  exact ⟨m, μ₀, μ₁, hm1, hm_ge, inferInstance, hμ₁_prob,
    ae_ne_zero_sizeBiasedPrior hsum₀,
    Measure.ae_smul_measure (ae_restrict_of_ae (ae_ne_zero_sizeBiasedPrior hsum₁)) _,
    fun c hc ↦ sizeBiasedPrior_map_phase a₀ hc, hμ₁_phase, hμ₀_low, hμ₁_high, hdt_total⟩

end TiltedConcentration

end Papers.arxiv_2608_01770
