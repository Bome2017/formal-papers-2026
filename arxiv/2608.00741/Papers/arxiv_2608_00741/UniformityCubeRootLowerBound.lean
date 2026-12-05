module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.CubeRootLowerBoundCore

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cube-Root Quantum Lower Bound for Purified Uniformity Testing

This module proves `uniformity_testing_cube_root_lower_bound`: any purified quantum uniformity
tester over `Fin n` (`4 ≤ n`, `0 < ε ≤ 1/2`, `n^2 + 1 ≤ Fintype.card G`) makes at least
`(1 / 64) * n^(1/3)` oracle queries (the $\Omega(n^{1/3})$ term of Lemma 4.3,
`chen2025listlemma`, of `arXiv:2608.00741`).
-/

public section

namespace Papers.arxiv_2608_00741

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators

/-! ### Helper Definitions and Modular Steps -/

private def unifEmb {n m : ℕ} [NeZero m] (hm : m = n / 2) :
    ZMod m × Bool ↪ Fin n where
  toFun := fun ⟨a, c⟩ ↦
    ⟨2 * a.val + if c then 1 else 0, by have := ZMod.val_lt a; cases c <;> simp <;> omega⟩
  inj' := fun ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ hEq ↦ by
    have hv := congrArg Fin.val hEq
    dsimp at hv
    have hc : c₁ = c₂ := by cases c₁ <;> cases c₂ <;> simp at hv ⊢ <;> omega
    subst hc
    have ha : a₁.val = a₂.val := by cases c₁ <;> simp at hv <;> omega
    exact Prod.ext (ZMod.val_injective m ha) rfl

private lemma unifEmb_val {n m : ℕ} [NeZero m] (hm : m = n / 2) (a : ZMod m) (c : Bool) :
    (unifEmb hm (a, c)).1 = 2 * a.val + if c then 1 else 0 := rfl

private def unifTail (n : ℕ) (hn : 4 ≤ n) : Fin n := ⟨n - 1, by omega⟩

private lemma unifEmb_ne_tail {n m : ℕ} [NeZero m] (hm : m = n / 2) (hn : 4 ≤ n)
    (hodd : n - 2 * m ≠ 0) (x : ZMod m × Bool) : unifEmb hm x ≠ unifTail n hn := by
  rcases x with ⟨a, c⟩
  intro hEq
  have hv := congrArg Fin.val hEq
  rw [unifEmb_val] at hv
  dsimp [unifTail] at hv
  have := ZMod.val_lt a
  split_ifs at hv <;> omega

private def unifIota {n m L : ℕ} [NeZero m] {G : Type*} (hm : m = n / 2)
    (ι_G : Option (Fin L) ↪ G) : ((ZMod m × Bool) × Fin L) ↪ (Fin n × G) where
  toFun := fun ⟨x, z⟩ ↦ (unifEmb hm x, ι_G (some z))
  inj' := fun ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ hEq ↦ by
    rcases Prod.mk.inj hEq with ⟨hx, hz⟩
    exact Prod.ext ((unifEmb hm).injective hx) (Option.some_injective _ (ι_G.injective hz))

private lemma unifIota_apply {n m L : ℕ} [NeZero m] {G : Type*} (hm : m = n / 2)
    (ι_G : Option (Fin L) ↪ G) (x : ZMod m × Bool) (z : Fin L) :
    unifIota hm ι_G (x, z) = (unifEmb hm x, ι_G (some z)) := rfl

private def unifCnt {m L : ℕ} (g : Fin L → ZMod m) (b : Fin L → Bool)
    (x : ZMod m × Bool) : ℕ :=
  (Finset.univ.filter fun z : Fin L ↦ (g z, b z) = x).card

private noncomputable def unifWEmp {n m L : ℕ} [NeZero m] (hm : m = n / 2) (hn : 4 ≤ n)
    (g : Fin L → ZMod m) (b : Fin L → Bool) (j : Fin n) : ℝ := by
  classical
  exact (if h : ∃ x : ZMod m × Bool, unifEmb hm x = j then
    (2 * (m : ℝ) / (n : ℝ)) * ((unifCnt g b (Classical.choose h) : ℝ) / (L : ℝ)) else 0) +
  (if j = unifTail n hn then ((n - 2 * m : ℕ) : ℝ) / (n : ℝ) else 0)

private lemma unifWEmp_nonneg {n m L : ℕ} [NeZero m] (hm : m = n / 2) (hn : 4 ≤ n)
    (g : Fin L → ZMod m) (b : Fin L → Bool) (j : Fin n) : 0 ≤ unifWEmp hm hn g b j := by
  unfold unifWEmp
  exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)

private lemma unifWEmp_sum {n m L : ℕ} [NeZero m] (hm : m = n / 2) (hn : 4 ≤ n) (hL : 1 ≤ L)
    (g : Fin L → ZMod m) (b : Fin L → Bool) : ∑ j : Fin n, unifWEmp hm hn g b j = 1 := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have h2m_le : 2 * m ≤ n := by omega
  unfold unifWEmp
  simp only [Finset.sum_add_distrib]
  have hS1 : ∑ j : Fin n, (if h : ∃ x : ZMod m × Bool, unifEmb hm x = j then
        (2 * (m : ℝ) / (n : ℝ)) * ((unifCnt g b (Classical.choose h) : ℝ) / (L : ℝ)) else 0) =
      2 * (m : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ ∃ x : ZMod m × Bool, unifEmb hm x = j)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ ∃ x : ZMod m × Bool, unifEmb hm x = j),
        (if h : ∃ x : ZMod m × Bool, unifEmb hm x = j then
          (2 * (m : ℝ) / (n : ℝ)) * ((unifCnt g b (Classical.choose h) : ℝ) / (L : ℝ)) else 0) =
        0 := Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [h0, add_zero]
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ x : ZMod m × Bool, unifEmb hm x = j),
          (if h : ∃ x : ZMod m × Bool, unifEmb hm x = j then
            (2 * (m : ℝ) / (n : ℝ)) * ((unifCnt g b (Classical.choose h) : ℝ) / (L : ℝ)) else 0) =
        ∑ x : ZMod m × Bool, (2 * (m : ℝ) / (n : ℝ)) * ((unifCnt g b x : ℝ) / (L : ℝ)) := by
      symm
      refine Finset.sum_bij (fun x _ ↦ unifEmb hm x)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl⟩⟩)
        (fun _ _ _ _ h ↦ (unifEmb hm).injective h)
        (fun j hj ↦ by
          rcases (Finset.mem_filter.mp hj).2 with ⟨x, rfl⟩
          exact ⟨x, Finset.mem_univ _, rfl⟩)
        (fun x _ ↦ by
          have hex : ∃ x' : ZMod m × Bool, unifEmb hm x' = unifEmb hm x := ⟨x, rfl⟩
          have hch : Classical.choose hex = x :=
            (unifEmb hm).injective (Classical.choose_spec hex)
          rw [dite_eq_left_of_eq_true (eq_true hex), hch])
    rw [hbij, ← Finset.mul_sum, ← Finset.sum_div]
    have hcnt_sum : ∑ x : ZMod m × Bool, (unifCnt g b x : ℝ) = (L : ℝ) := by
      have hnat : ∑ x : ZMod m × Bool, unifCnt g b x = L := by
        simpa [unifCnt] using
          (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin L)))
            (t := (Finset.univ : Finset (ZMod m × Bool)))
            (f := fun z ↦ (g z, b z)) (fun _ _ ↦ Finset.mem_univ _)).symm
      exact_mod_cast hnat
    rw [hcnt_sum, div_self hL_posR.ne', mul_one]
  have hS2 : ∑ j : Fin n, (if j = unifTail n hn then ((n - 2 * m : ℕ) : ℝ) / (n : ℝ) else 0) =
      ((n - 2 * m : ℕ) : ℝ) / (n : ℝ) := by
    rw [Finset.sum_eq_single (unifTail n hn)]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  rw [hS1, hS2, Nat.cast_sub h2m_le, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hn_pos.ne']; ring

private noncomputable def unifPEmp {n m L : ℕ} [NeZero m] (hm : m = n / 2) (hn : 4 ≤ n)
    (hL : 1 ≤ L) (g : Fin L → ZMod m) (b : Fin L → Bool) : PMF (Fin n) :=
  pmfOfWeights (unifWEmp hm hn g b) (unifWEmp_nonneg hm hn g b) (unifWEmp_sum hm hn hL g b)

private lemma unif_exists_Vpre {n m L : ℕ} [NeZero m] {G : Type*} [Fintype G] [DecidableEq G]
    (hm : m = n / 2) (hn : 4 ≤ n) (hL : 1 ≤ L) (ι_G : Option (Fin L) ↪ G) (init : Fin n × G) :
    ∃ V_pre : EuclideanSpace ℂ (Fin n × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × G),
      ∀ (g : Fin L → ZMod m) (b : Fin L → Bool),
        (V_pre.trans (extOracle (unifIota hm ι_G) (addOracle g b))) (ket init) =
          ((Real.sqrt ((2 * (m : ℝ) / (n : ℝ)) / (L : ℝ)) : ℝ) : ℂ) •
            (∑ z : Fin L, ket (unifEmb hm (g z, b z), ι_G (some z))) +
          ((Real.sqrt (((n - 2 * m : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) •
            ket (unifTail n hn, ι_G none) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have h2m_le : 2 * m ≤ n := by omega
  let α_main : ℝ := Real.sqrt ((2 * (m : ℝ) / (n : ℝ)) / (L : ℝ))
  let α_tail : ℝ := Real.sqrt (((n - 2 * m : ℕ) : ℝ) / (n : ℝ))
  let ψ₀ : EuclideanSpace ℂ (Fin n × G) :=
    ((α_main : ℝ) : ℂ) • (∑ z : Fin L, ket (unifEmb hm (0, false), ι_G (some z))) +
    ((α_tail : ℝ) : ℂ) • ket (unifTail n hn, ι_G none)
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have hcoord : ∀ j g, ψ₀.ofLp (j, g) =
        (if j = unifEmb hm (0, false) ∧ ∃ z : Fin L, ι_G (some z) = g then ((α_main : ℝ) : ℂ)
          else 0) +
        (if j = unifTail n hn ∧ g = ι_G none then ((α_tail : ℝ) : ℂ) else 0) := fun j g ↦ by
      simp only [ψ₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofLp_sum]
      congr 1
      · by_cases hj : j = unifEmb hm (0, false)
        · subst hj
          by_cases hg : ∃ z : Fin L, ι_G (some z) = g
          · rcases hg with ⟨z, rfl⟩
            rw [Finset.sum_eq_single z]
            · simp [ket_apply]
            · intro z' _ hz'
              simp [ket_apply, ι_G.injective.ne (fun h ↦ hz'.symm (Option.some.inj h))]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          · simp only [true_and, hg, ite_false]
            rw [Finset.sum_eq_zero, mul_zero]
            intro z _; have hne : g ≠ ι_G (some z) := fun h ↦ hg ⟨z, h.symm⟩
            simp [ket_apply, hne]
        · simp only [hj, false_and, ite_false]
          rw [Finset.sum_eq_zero, mul_zero]
          intro z _; simp [ket_apply, hj]
      · by_cases h : j = unifTail n hn ∧ g = ι_G none <;> simp [ket_apply, h]
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hterm : ∀ j g, ‖ψ₀.ofLp (j, g)‖ ^ 2 =
          (if j = unifEmb hm (0, false) ∧ ∃ z : Fin L, ι_G (some z) = g then α_main ^ 2
            else 0) +
          (if j = unifTail n hn ∧ g = ι_G none then α_tail ^ 2 else 0) := fun j g ↦ by
        rw [hcoord j g]
        by_cases h1 : j = unifEmb hm (0, false) ∧ ∃ z : Fin L, ι_G (some z) = g
        · have hg_ne : g ≠ ι_G none := by
            intro hg; rcases h1.2 with ⟨z, hz⟩
            exact Option.some_ne_none z (ι_G.injective (hz.trans hg))
          simp [h1, hg_ne]
        · by_cases h2 : j = unifTail n hn ∧ g = ι_G none <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hS1 : ∑ j : Fin n, ∑ g : G,
            (if j = unifEmb hm (0, false) ∧ ∃ z : Fin L, ι_G (some z) = g then α_main ^ 2
              else 0) = (L : ℝ) * α_main ^ 2 := by
        rw [Finset.sum_eq_single (unifEmb hm (0, false))]
        · simp only [true_and]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter fun g : G ↦ ∃ z : Fin L, ι_G (some z) = g).card = L := by
            conv_rhs => rw [← Fintype.card_fin L]
            symm
            refine Finset.card_bij (fun z _ ↦ ι_G (some z))
              (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, rfl⟩⟩)
              (fun _ _ _ _ h ↦ Option.some_injective _ (ι_G.injective h))
              (fun g hg ↦ by
                rcases (Finset.mem_filter.mp hg).2 with ⟨z, rfl⟩
                exact ⟨z, Finset.mem_univ _, rfl⟩)
          exact_mod_cast hcard
        · intro j _ hj; exact Finset.sum_eq_zero fun g _ ↦ by simp [hj]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      have hS2 : ∑ j : Fin n, ∑ g : G,
            (if j = unifTail n hn ∧ g = ι_G none then α_tail ^ 2 else 0) = α_tail ^ 2 := by
        rw [Finset.sum_eq_single (unifTail n hn)]
        · rw [Finset.sum_eq_single (ι_G none)]
          · simp
          · intro g _ hg; simp [hg]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · intro j _ hj; exact Finset.sum_eq_zero fun g _ ↦ by simp [hj]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      rw [hS1, hS2]
      dsimp only [α_main, α_tail]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_sub h2m_le,
        Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hn_pos.ne', hL_posR.ne']; ring
    nlinarith [norm_nonneg ψ₀]
  obtain ⟨V_pre, hV_pre⟩ := exists_unitary_map_unit (ket init) ψ₀ (norm_ket init) hψ₀_norm
  refine ⟨V_pre, fun g b ↦ ?_⟩
  simp only [LinearIsometryEquiv.trans_apply, hV_pre, ψ₀, map_add, map_smul, map_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simpa only [unifIota_apply, zero_add, Bool.false_xor] using
      extOracle_addOracle_ket (unifIota hm ι_G) g b 0 false z
  · congr 1
    have hno : ¬ ∃ x : (ZMod m × Bool) × Fin L, unifIota hm ι_G x = (unifTail n hn, ι_G none) := by
      rintro ⟨⟨_, z⟩, hEq⟩
      exact Option.some_ne_none z (ι_G.injective (Prod.mk.inj hEq).2)
    exact extOracle_ket_not_range (unifIota hm ι_G) (addOracle g b) hno

private lemma unif_slice_decomp {n m L : ℕ} [NeZero m] {G : Type*} [Fintype G] [DecidableEq G]
    (hm : m = n / 2) (hn : 4 ≤ n) (hL : 1 ≤ L) (ι_G : Option (Fin L) ↪ G) (init : Fin n × G)
    (U : EuclideanSpace ℂ (Fin n × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × G))
    (g : Fin L → ZMod m) (b : Fin L → Bool)
    (hU : U (ket init) =
      ((Real.sqrt ((2 * (m : ℝ) / (n : ℝ)) / (L : ℝ)) : ℝ) : ℂ) •
        (∑ z : Fin L, ket (unifEmb hm (g z, b z), ι_G (some z))) +
      ((Real.sqrt (((n - 2 * m : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) •
        ket (unifTail n hn, ι_G none)) :
    ∃ φ : Fin n → EuclideanSpace ℂ G,
      (∀ j, ‖φ j‖ = 1) ∧
      U (ket init) =
        ∑ j : Fin n, ((Real.sqrt (unifPEmp hm hn hL g b j).toReal : ℝ) : ℂ) •
          prodState (ket j) (φ j) := by
  classical
  let α_main : ℝ := Real.sqrt ((2 * (m : ℝ) / (n : ℝ)) / (L : ℝ))
  let α_tail : ℝ := Real.sqrt (((n - 2 * m : ℕ) : ℝ) / (n : ℝ))
  let v (j : Fin n) : EuclideanSpace ℂ G := WithLp.toLp 2 fun g' ↦ (U (ket init)).ofLp (j, g')
  have hv_norm_sq : ∀ j : Fin n, ‖v j‖ ^ 2 = (unifPEmp hm hn hL g b j).toReal := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq, unifPEmp, pmfOfWeights_toReal]
    have hcoord : ∀ g' : G, (v j).ofLp g' =
        (if ∃ z : Fin L, unifEmb hm (g z, b z) = j ∧ ι_G (some z) = g' then ((α_main : ℝ) : ℂ)
          else 0) +
        (if j = unifTail n hn ∧ g' = ι_G none then ((α_tail : ℝ) : ℂ) else 0) := fun g' ↦ by
      simp only [v, hU, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofLp_sum]
      congr 1
      · by_cases hex : ∃ z : Fin L, unifEmb hm (g z, b z) = j ∧ ι_G (some z) = g'
        · rcases hex with ⟨z, hzj, hzg⟩
          have hex' : ∃ z : Fin L, unifEmb hm (g z, b z) = j ∧ ι_G (some z) = g' := ⟨z, hzj, hzg⟩
          simp only [eq_true hex', ite_true]
          rw [Finset.sum_eq_single z]
          · simp [ket_apply, hzj, hzg, α_main]
          · intro z' _ hz'
            have hne : g' ≠ ι_G (some z') := by
              rw [← hzg]; exact ι_G.injective.ne (fun h ↦ hz'.symm (Option.some.inj h))
            simp [ket_apply, hne]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · simp only [eq_false hex, ite_false]
          rw [Finset.sum_eq_zero, mul_zero]
          intro z _
          have hne : ¬ (j = unifEmb hm (g z, b z) ∧ g' = ι_G (some z)) := by
            rintro ⟨h1, h2⟩; exact hex ⟨z, h1.symm, h2.symm⟩
          simp [ket_apply, hne]
      · by_cases h : j = unifTail n hn ∧ g' = ι_G none <;> simp [ket_apply, h, α_tail]
    have hterm : ∀ g' : G, ‖(v j).ofLp g'‖ ^ 2 =
        (if ∃ z : Fin L, unifEmb hm (g z, b z) = j ∧ ι_G (some z) = g' then α_main ^ 2 else 0) +
        (if j = unifTail n hn ∧ g' = ι_G none then α_tail ^ 2 else 0) := fun g' ↦ by
      rw [hcoord g']
      by_cases h1 : ∃ z : Fin L, unifEmb hm (g z, b z) = j ∧ ι_G (some z) = g'
      · have h2 : ¬ (j = unifTail n hn ∧ g' = ι_G none) := by
          rintro ⟨_, rfl⟩; rcases h1 with ⟨z, _, hz⟩
          exact Option.some_ne_none z (ι_G.injective hz)
        simp [h1, h2]
      · by_cases h2 : j = unifTail n hn ∧ g' = ι_G none <;> simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    unfold unifWEmp
    congr 1
    · by_cases hex : ∃ x : ZMod m × Bool, unifEmb hm x = j
      · rw [dite_eq_left_of_eq_true (eq_true hex)]
        set x := Classical.choose hex
        have hx : unifEmb hm x = j := Classical.choose_spec hex
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter fun g' : G ↦
              ∃ z : Fin L, unifEmb hm (g z, b z) = j ∧ ι_G (some z) = g').card =
            unifCnt g b x := by
          symm
          refine Finset.card_bij (fun z _ ↦ ι_G (some z))
            (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨z, by rw [(Finset.mem_filter.mp hz).2, hx], rfl⟩⟩)
            (fun _ _ _ _ h ↦ Option.some_injective _ (ι_G.injective h))
            (fun g' hg' ↦ by
              rcases (Finset.mem_filter.mp hg').2 with ⟨z, hzj, rfl⟩
              exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (unifEmb hm).injective (hzj.trans hx.symm)⟩, rfl⟩)
        rw [hcard]
        dsimp only [α_main]
        rw [Real.sq_sqrt (by positivity)]; ring
      · rw [dite_eq_right_of_eq_false (eq_false hex)]
        refine Finset.sum_eq_zero fun g' _ ↦ ?_
        have hno : ¬ ∃ z : Fin L, unifEmb hm (g z, b z) = j ∧ ι_G (some z) = g' := by
          rintro ⟨z, hzj, _⟩; exact hex ⟨(g z, b z), hzj⟩
        simp [hno]
    · by_cases hst : j = unifTail n hn
      · subst hst
        simp only [ite_true]
        rw [Finset.sum_eq_single (ι_G none)]
        · simp only [true_and, ite_true, α_tail]
          exact Real.sq_sqrt (by positivity)
        · intro g' _ hg'; simp [hg']
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · simp only [eq_false hst, ite_false]
        exact Finset.sum_eq_zero fun g' _ ↦ by simp
  let φ (j : Fin n) : EuclideanSpace ℂ G :=
    if ‖v j‖ = 0 then ket (ι_G none) else ((‖v j‖⁻¹ : ℝ) : ℂ) • v j
  refine ⟨φ, fun j ↦ ?_, ?_⟩
  · dsimp only [φ]; split_ifs with h0
    · exact norm_ket _
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]
  · ext ⟨j, g'⟩
    rw [ofLp_sum, Finset.sum_eq_single j]
    · simp only [ofLp_smul, prodState_apply, ket_apply, ite_true, one_mul]
      have hsq : ‖v j‖ = Real.sqrt (unifPEmp hm hn hL g b j).toReal := by
        rw [← hv_norm_sq j, Real.sqrt_sq (norm_nonneg _)]
      rw [← hsq]
      dsimp only [φ]
      by_cases h0 : ‖v j‖ = 0
      · simp only [h0, ite_true, Complex.ofReal_zero, zero_mul]
        have hv0 : v j = 0 := norm_eq_zero.mp h0
        exact congrArg (fun u : EuclideanSpace ℂ G ↦ u.ofLp g') hv0
      · simp only [eq_false h0, ite_false, PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
          ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_mul]
        rfl
    · intro j' _ hj'; simp [prodState_apply, ket_apply, hj'.symm]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'

private lemma unif_NO_l1_far {n m L : ℕ} [NeZero n] [NeZero m] (hm : m = n / 2) (hn : 4 ≤ n)
    (hL : 1 ≤ L) {ε : ℝ} (hε1 : ε ≤ 1 / 2) (g : Fin L → ZMod m) (x : ZMod m → Bool) :
    ∑ j : Fin n,
      |(unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal - (uniformOfFintype (Fin n) j).toReal| ≥
      ε := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h4n_le : 4 * n ≤ 10 * m := by omega
  let S_zero : Finset (Fin n) := Finset.univ.image fun a : ZMod m ↦ unifEmb hm (a, !(x a))
  have hcard_Sz : S_zero.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a₁ a₂ hEq; exact (Prod.mk.inj ((unifEmb hm).injective hEq)).1
  have hzero_on : ∀ j ∈ S_zero, (unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal = 0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
    rw [unifPEmp, pmfOfWeights_toReal]
    unfold unifWEmp
    have hex : ∃ y : ZMod m × Bool, unifEmb hm y = unifEmb hm (a, !(x a)) :=
      ⟨(a, !(x a)), rfl⟩
    have hch : Classical.choose hex = (a, !(x a)) :=
      (unifEmb hm).injective (Classical.choose_spec hex)
    rw [dite_eq_left_of_eq_true (eq_true hex), hch]
    have hcnt0 : unifCnt g (fun z ↦ x (g z)) (a, !(x a)) = 0 := by
      rw [unifCnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _ hEq
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      rw [h1] at h2
      cases hxa : x a <;> simp [hxa] at h2
    have htail0 : (if unifEmb hm (a, !(x a)) = unifTail n hn then
        ((n - 2 * m : ℕ) : ℝ) / (n : ℝ) else 0) = 0 := by
      by_cases hodd : n - 2 * m = 0
      · simp [hodd]
      · simp [unifEmb_ne_tail hm hn hodd (a, !(x a))]
    simp [hcnt0, htail0]
  have hunif_val : ∀ j : Fin n, (uniformOfFintype (Fin n) j).toReal = 1 / (n : ℝ) := fun j ↦ by
    simp [uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
  have hsum_Sz : ∑ j ∈ S_zero,
      ((uniformOfFintype (Fin n) j).toReal -
        (unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal) = (m : ℝ) / (n : ℝ) := by
    calc ∑ j ∈ S_zero,
          ((uniformOfFintype (Fin n) j).toReal -
            (unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal)
        = ∑ _j ∈ S_zero, (1 / (n : ℝ)) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hunif_val j, hzero_on j hj, sub_zero]
      _ = (m : ℝ) / (n : ℝ) := by rw [Finset.sum_const, hcard_Sz, nsmul_eq_mul]; ring
  have hsum_compl : ∑ j ∈ S_zeroᶜ,
      ((unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal -
        (uniformOfFintype (Fin n) j).toReal) = (m : ℝ) / (n : ℝ) := by
    have htot : ∑ j : Fin n,
        ((unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal -
          (uniformOfFintype (Fin n) j).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal,
        Cslib.Probability.PMF.sum_toReal, sub_self]
    have hsplit := Finset.sum_add_sum_compl S_zero
      (fun j ↦ (unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal -
        (uniformOfFintype (Fin n) j).toReal)
    have hneg : ∑ j ∈ S_zero,
        ((unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal -
          (uniformOfFintype (Fin n) j).toReal) = -((m : ℝ) / (n : ℝ)) := by
      rw [← hsum_Sz, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have h1 : (m : ℝ) / (n : ℝ) ≤ ∑ j ∈ S_zero,
      |(unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal -
        (uniformOfFintype (Fin n) j).toReal| := by
    rw [← hsum_Sz]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_sub_comm]; exact le_abs_self _
  have h2 : (m : ℝ) / (n : ℝ) ≤ ∑ j ∈ S_zeroᶜ,
      |(unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal -
        (uniformOfFintype (Fin n) j).toReal| := by
    rw [← hsum_compl]
    exact (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
  have htot_l1 : 2 * ((m : ℝ) / (n : ℝ)) ≤ ∑ j : Fin n,
      |(unifPEmp hm hn hL g (fun z ↦ x (g z)) j).toReal -
        (uniformOfFintype (Fin n) j).toReal| := by
    rw [← Finset.sum_add_sum_compl S_zero]; linarith
  have h45 : (4 / 5 : ℝ) ≤ 2 * ((m : ℝ) / (n : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hn_pos]
    have : 4 * (n : ℝ) ≤ 10 * (m : ℝ) := by exact_mod_cast h4n_le
    linarith
  linarith

private lemma unif_hellinger_sq_le {n m L : ℕ} [NeZero n] [NeZero m] (hm : m = n / 2)
    (hn : 4 ≤ n) (hL : 1 ≤ L) (g : Fin L → ZMod m) (b : Fin L → Bool) :
    ∑ j : Fin n,
      (Real.sqrt (unifPEmp hm hn hL g b j).toReal -
        Real.sqrt (uniformOfFintype (Fin n) j).toReal) ^ 2 ≤
      ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
        ∑ x : ZMod m × Bool, ((unifCnt g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hterm_le : ∀ j : Fin n,
      (Real.sqrt (unifPEmp hm hn hL g b j).toReal -
        Real.sqrt (uniformOfFintype (Fin n) j).toReal) ^ 2 ≤
      if h : ∃ x : ZMod m × Bool, unifEmb hm x = j then
        ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
          ((unifCnt g b (Classical.choose h) : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2
      else 0 := fun j ↦ by
    rw [unifPEmp, pmfOfWeights_toReal]
    have hunif : (uniformOfFintype (Fin n) j).toReal = 1 / (n : ℝ) := by
      simp [uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
    rw [hunif]
    by_cases hex : ∃ x : ZMod m × Bool, unifEmb hm x = j
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      have htail0 : (if j = unifTail n hn then ((n - 2 * m : ℕ) : ℝ) / (n : ℝ) else 0) = 0 := by
        by_cases hodd : n - 2 * m = 0
        · simp [hodd]
        · rcases hex with ⟨x, rfl⟩; simp [unifEmb_ne_tail hm hn hodd x]
      have hw : unifWEmp hm hn g b j =
          (2 * (m : ℝ) / (n : ℝ)) * ((unifCnt g b (Classical.choose hex) : ℝ) / (L : ℝ)) := by
        unfold unifWEmp; rw [dite_eq_left_of_eq_true (eq_true hex), htail0, add_zero]
      rw [hw]
      have h1 := sq_sqrt_sub_le (a := (2 * (m : ℝ) / (n : ℝ)) *
        ((unifCnt g b (Classical.choose hex) : ℝ) / (L : ℝ))) (b := 1 / (n : ℝ))
        (by positivity) (by positivity)
      have hrew : ((2 * (m : ℝ) / (n : ℝ)) *
            ((unifCnt g b (Classical.choose hex) : ℝ) / (L : ℝ)) - 1 / (n : ℝ)) ^ 2 /
            (1 / (n : ℝ)) =
          ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
            ((unifCnt g b (Classical.choose hex) : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 := by
        field_simp [hn_pos.ne', hm_pos.ne']
      linarith only [h1, hrew]
    · rw [dite_eq_right_of_eq_false (eq_false hex)]
      have hodd : n - 2 * m = 1 := by
        have hle1 : n - 2 * m ≤ 1 := by omega
        have hne0 : n - 2 * m ≠ 0 := by
          intro h0
          have hjlt : j.1 < 2 * m := by omega
          refine hex ⟨((j.1 / 2 : ℕ), decide (j.1 % 2 = 1)), Fin.ext ?_⟩
          rw [unifEmb_val]
          have hval : ((j.1 / 2 : ℕ) : ZMod m).val = j.1 / 2 :=
            ZMod.val_natCast_of_lt (by omega)
          rw [hval]
          by_cases hmod : j.1 % 2 = 1 <;> simp [hmod] <;> omega
        omega
      have hj_tail : j = unifTail n hn := by
        apply Fin.ext
        by_contra hne
        have hjlt : j.1 < 2 * m := by dsimp [unifTail] at hne; omega
        refine hex ⟨((j.1 / 2 : ℕ), decide (j.1 % 2 = 1)), Fin.ext ?_⟩
        rw [unifEmb_val]
        have hval : ((j.1 / 2 : ℕ) : ZMod m).val = j.1 / 2 :=
          ZMod.val_natCast_of_lt (by omega)
        rw [hval]
        by_cases hmod : j.1 % 2 = 1 <;> simp [hmod] <;> omega
      have hw : unifWEmp hm hn g b j = 1 / (n : ℝ) := by
        unfold unifWEmp
        rw [dite_eq_right_of_eq_false (eq_false hex), zero_add]
        simp only [eq_true hj_tail, ite_true, hodd, Nat.cast_one]
      rw [hw, sub_self, zero_pow two_ne_zero]
  refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin n ↦ ∃ x : ZMod m × Bool, unifEmb hm x = j)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ ∃ x : ZMod m × Bool, unifEmb hm x = j),
      (if h : ∃ x : ZMod m × Bool, unifEmb hm x = j then
        ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
          ((unifCnt g b (Classical.choose h) : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 else 0) =
      0 := Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [h0, add_zero]
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ x : ZMod m × Bool, unifEmb hm x = j),
        (if h : ∃ x : ZMod m × Bool, unifEmb hm x = j then
          ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
            ((unifCnt g b (Classical.choose h) : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 else 0) =
      ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
        ∑ x : ZMod m × Bool, ((unifCnt g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun x _ ↦ unifEmb hm x)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl⟩⟩)
      (fun _ _ _ _ h ↦ (unifEmb hm).injective h)
      (fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2 with ⟨x, rfl⟩
        exact ⟨x, Finset.mem_univ _, rfl⟩)
      (fun x _ ↦ by
        have hex : ∃ x' : ZMod m × Bool, unifEmb hm x' = unifEmb hm x := ⟨x, rfl⟩
        have hch : Classical.choose hex = x := (unifEmb hm).injective (Classical.choose_spec hex)
        rw [dite_eq_left_of_eq_true (eq_true hex), hch])
  exact le_of_eq hbij

private lemma unif_YES_pt_ge {n m L : ℕ} [NeZero n] [NeZero m]
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (hm : m = n / 2) (hn : 4 ≤ n) (hL : 1 ≤ L) {ε : ℝ}
    (init : Fin n × G) (C : QuantumOracleCircuit (Fin n × G) W)
    (acc : Finset ((Fin n × G) × OracleMode × W))
    (htest : IsPurifiedUniformityTester ε init C acc)
    (U : EuclideanSpace ℂ (Fin n × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × G))
    (g : Fin L → ZMod m) (b : Fin L → Bool)
    (hslice : ∃ φ : Fin n → EuclideanSpace ℂ G, (∀ j, ‖φ j‖ = 1) ∧
      U (ket init) = ∑ j : Fin n, ((Real.sqrt (unifPEmp hm hn hL g b j).toReal : ℝ) : ℂ) •
        prodState (ket j) (φ j)) :
    (2 / 3 : ℝ) - (C.queries : ℝ) *
      Real.sqrt (((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
        ∑ x : ZMod m × Bool, ((unifCnt g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2) ≤
    C.acceptProb acc U := by
  classical
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := hslice
  let ψ_u : EuclideanSpace ℂ (Fin n × G) :=
    ∑ j : Fin n, ((Real.sqrt (uniformOfFintype (Fin n) j).toReal : ℝ) : ℂ) •
      prodState (ket j) (φ j)
  have hc1 : ∀ j g', (U (ket init)).ofLp (j, g') =
      ((Real.sqrt (unifPEmp hm hn hL g b j).toReal : ℝ) : ℂ) * (φ j).ofLp g' := fun j g' ↦ by
    rw [hφ_eq, ofLp_sum, Finset.sum_eq_single j]
    · simp [prodState_apply, ket_apply]
    · intro j' _ hj'; simp [prodState_apply, ket_apply, hj'.symm]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hc2 : ∀ j g', ψ_u.ofLp (j, g') =
      ((Real.sqrt (uniformOfFintype (Fin n) j).toReal : ℝ) : ℂ) * (φ j).ofLp g' := fun j g' ↦ by
    simp only [ψ_u, ofLp_sum]
    rw [Finset.sum_eq_single j]
    · simp [prodState_apply, ket_apply]
    · intro j' _ hj'; simp [prodState_apply, ket_apply, hj'.symm]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hψu_norm : ‖ψ_u‖ = 1 := by
    have hsq : ‖ψ_u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      calc ∑ j : Fin n, ∑ g' : G, ‖ψ_u.ofLp (j, g')‖ ^ 2
          = ∑ j : Fin n, (uniformOfFintype (Fin n) j).toReal *
              ∑ g' : G, ‖(φ j).ofLp g'‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g' _ ↦ ?_
            rw [hc2 j g', norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              Real.sq_sqrt ENNReal.toReal_nonneg]
        _ = ∑ j : Fin n, (uniformOfFintype (Fin n) j).toReal := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 := congrArg (· ^ 2) (hφ_norm j)
            rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
            rw [h1, mul_one]
        _ = 1 := Cslib.Probability.PMF.sum_toReal _
    nlinarith [norm_nonneg ψ_u]
  have hinner : inner ℂ (U (ket init)) ψ_u =
      ((∑ j : Fin n, Real.sqrt (unifPEmp hm hn hL g b j).toReal *
        Real.sqrt (uniformOfFintype (Fin n) j).toReal : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∑ g' : G, (φ j).ofLp g' * star ((φ j).ofLp g') = (1 : ℂ) := by
      have hnorm := congrArg (· ^ 2) (hφ_norm j)
      rw [EuclideanSpace.norm_sq_eq, one_pow] at hnorm
      have hterm : ∀ g' : G, (φ j).ofLp g' * star ((φ j).ofLp g') =
          ((‖(φ j).ofLp g'‖ ^ 2 : ℝ) : ℂ) := fun g' ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
    calc ∑ g' : G, ψ_u.ofLp (j, g') * star ((U (ket init)).ofLp (j, g'))
        = ((Real.sqrt (unifPEmp hm hn hL g b j).toReal : ℝ) : ℂ) *
            ((Real.sqrt (uniformOfFintype (Fin n) j).toReal : ℝ) : ℂ) *
            ∑ g' : G, (φ j).ofLp g' * star ((φ j).ofLp g') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g' _ ↦ by
            simp [hc1 j g', hc2 j g']; ring
      _ = ((Real.sqrt (unifPEmp hm hn hL g b j).toReal : ℝ) : ℂ) *
            ((Real.sqrt (uniformOfFintype (Fin n) j).toReal : ℝ) : ℂ) := by
          rw [h1, mul_one]
  have hreal : (inner ℂ (U (ket init)) ψ_u).im = 0 := by rw [hinner]; simp
  have hnn : 0 ≤ (inner ℂ (U (ket init)) ψ_u).re := by
    rw [hinner, Complex.ofReal_re]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨W', hW'_init, hW'_diff⟩ :=
    exists_unitary_map_close C acc init U hψu_norm hreal hnn
  have hW'_acc : (2 / 3 : ℝ) ≤ C.acceptProb acc W' :=
    (isPurifiedUniformityTester_iff.mp htest).1 W' (isPurifiedOracle_iff.mpr ⟨φ, hφ_norm, hW'_init⟩)
  have hexact : ‖U (ket init) - ψ_u‖ ^ 2 =
      ∑ j : Fin n,
        (Real.sqrt (unifPEmp hm hn hL g b j).toReal -
          Real.sqrt (uniformOfFintype (Fin n) j).toReal) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := congrArg (· ^ 2) (hφ_norm j)
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
    calc ∑ g' : G, ‖(U (ket init) - ψ_u).ofLp (j, g')‖ ^ 2
        = (Real.sqrt (unifPEmp hm hn hL g b j).toReal -
            Real.sqrt (uniformOfFintype (Fin n) j).toReal) ^ 2 *
            ∑ g' : G, ‖(φ j).ofLp g'‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g' _ ↦ ?_
          rw [PiLp.sub_apply, hc1 j g', hc2 j g', ← sub_mul, ← Complex.ofReal_sub, norm_mul,
            mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = _ := by rw [h1, mul_one]
  have hdist_sq : ‖U (ket init) - ψ_u‖ ^ 2 ≤
      ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
        ∑ x : ZMod m × Bool, ((unifCnt g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 :=
    hexact.le.trans (unif_hellinger_sq_le hm hn hL g b)
  have hnorm_le : ‖U (ket init) - ψ_u‖ ≤
      Real.sqrt (((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
        ∑ x : ZMod m × Bool, ((unifCnt g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hdist_sq
  have habs := abs_le.mp hW'_diff
  have hq_mul : (C.queries : ℝ) * ‖U (ket init) - ψ_u‖ ≤
      (C.queries : ℝ) * Real.sqrt (((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
        ∑ x : ZMod m × Bool, ((unifCnt g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2) :=
    mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)
  linarith only [habs.1, hW'_acc, hq_mul]

private lemma unif_YES_avg_ge {n m L : ℕ} [NeZero m] (hm : m = n / 2) (hn : 4 ≤ n)
    (hL_eq : L = n ^ 2) (T : ℕ) (f : (Fin L → ZMod m) → (Fin L → Bool) → ℝ)
    (hf : ∀ g b,
      (2 / 3 : ℝ) - (T : ℝ) *
        Real.sqrt (((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
          ∑ x : ZMod m × Bool, ((unifCnt g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2) ≤
      f g b) :
    (2 / 3 : ℝ) - (T : ℝ) / Real.sqrt (n : ℝ) ≤
      (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, f g b := by
  classical
  have hL_pos : 1 ≤ L := by subst hL_eq; exact Nat.one_le_pow 2 n (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2m_le : 2 * m ≤ n := by omega
  let err (p : (Fin L → ZMod m) × (Fin L → Bool)) : ℝ :=
    Real.sqrt (((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
      ∑ x : ZMod m × Bool, ((unifCnt p.1 p.2 x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2)
  have hcard_p : (Fintype.card ((Fin L → ZMod m) × (Fin L → Bool)) : ℝ) =
      (m : ℝ) ^ L * (2 : ℝ) ^ L := by
    simp [Fintype.card_prod, ZMod.card]
  have herr_sq : (1 / ((Finset.univ : Finset ((Fin L → ZMod m) × (Fin L → Bool))).card : ℝ)) *
      ∑ p : (Fin L → ZMod m) × (Fin L → Bool), (err p) ^ 2 ≤ 1 / (n : ℝ) := by
    rw [Finset.card_univ, hcard_p]
    have hsq_eq : ∀ p : (Fin L → ZMod m) × (Fin L → Bool), (err p) ^ 2 =
        ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
          ∑ x : ZMod m × Bool, ((unifCnt p.1 p.2 x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 :=
      fun p ↦ Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hsq_eq, ← Finset.mul_sum]
    have hemp := avg_empirical_sq_err (α := ZMod m × Bool) (L := L) hL_pos
    have hcard_x : (Fintype.card (ZMod m × Bool) : ℝ) = 2 * (m : ℝ) := by
      simp [Fintype.card_prod, ZMod.card]; ring
    rw [hcard_x] at hemp
    let ePair : ((Fin L → ZMod m) × (Fin L → Bool)) ≃ (Fin L → ZMod m × Bool) :=
      { toFun := fun ⟨g, b⟩ z ↦ (g z, b z)
        invFun := fun f ↦ (fun z ↦ (f z).1, fun z ↦ (f z).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hbij : ∑ p : (Fin L → ZMod m) × (Fin L → Bool),
          ∑ x : ZMod m × Bool, ((unifCnt p.1 p.2 x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 =
        ∑ f : Fin L → ZMod m × Bool,
          ∑ x : ZMod m × Bool,
            (((Finset.univ.filter fun z : Fin L ↦ f z = x).card : ℝ) / (L : ℝ) -
              1 / (2 * (m : ℝ))) ^ 2 :=
      Fintype.sum_equiv ePair _ _ fun _ ↦ rfl
    rw [hbij]
    have hpow : (m : ℝ) ^ L * (2 : ℝ) ^ L = (2 * (m : ℝ)) ^ L := by
      rw [mul_pow, mul_comm]
    rw [hpow]
    have h1 : (1 / (2 * (m : ℝ)) ^ L) * (((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
          ∑ f : Fin L → ZMod m × Bool, ∑ x : ZMod m × Bool,
            (((Finset.univ.filter fun z : Fin L ↦ f z = x).card : ℝ) / (L : ℝ) -
              1 / (2 * (m : ℝ))) ^ 2) ≤
        ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) * (1 / (L : ℝ)) := by
      have hrw : (1 / (2 * (m : ℝ)) ^ L) * (((2 * (m : ℝ)) ^ 2 / (n : ℝ)) *
            ∑ f : Fin L → ZMod m × Bool, ∑ x : ZMod m × Bool,
              (((Finset.univ.filter fun z : Fin L ↦ f z = x).card : ℝ) / (L : ℝ) -
                1 / (2 * (m : ℝ))) ^ 2) =
          ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) * ((1 / (2 * (m : ℝ)) ^ L) *
            ∑ f : Fin L → ZMod m × Bool, ∑ x : ZMod m × Bool,
              (((Finset.univ.filter fun z : Fin L ↦ f z = x).card : ℝ) / (L : ℝ) -
                1 / (2 * (m : ℝ))) ^ 2) := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_left hemp (by positivity)
    have h2 : ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) * (1 / (L : ℝ)) ≤ 1 / (n : ℝ) := by
      have h2mR : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m_le
      have hsqn : (2 * (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2mR 2
      have hLR_eq : (L : ℝ) = (n : ℝ) ^ 2 := by rw [hL_eq]; push_cast; rfl
      rw [hLR_eq]
      calc ((2 * (m : ℝ)) ^ 2 / (n : ℝ)) * (1 / (n : ℝ) ^ 2)
          ≤ ((n : ℝ) ^ 2 / (n : ℝ)) * (1 / (n : ℝ) ^ 2) := by gcongr
        _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    exact h1.trans h2
  have herr_avg := avg_le_sqrt_of_avg_sq_le
    (Finset.univ_nonempty : (Finset.univ : Finset ((Fin L → ZMod m) × (Fin L → Bool))).Nonempty)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)) (fun p _ ↦ Real.sqrt_nonneg _) herr_sq
  rw [Finset.card_univ, hcard_p, Real.sqrt_div zero_le_one, Real.sqrt_one] at herr_avg
  have hsum_ge : ∑ p : (Fin L → ZMod m) × (Fin L → Bool), ((2 / 3 : ℝ) - (T : ℝ) * err p) ≤
      ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, f g b := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun b _ ↦ hf g b
  have havg_ge := mul_le_mul_of_nonneg_left hsum_ge
    (show (0 : ℝ) ≤ 1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L) by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p,
    ← Finset.mul_sum, mul_sub] at havg_ge
  have h23 : (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * (((m : ℝ) ^ L * (2 : ℝ) ^ L) * (2 / 3 : ℝ)) =
      2 / 3 := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    have hne : (m : ℝ) ^ L * (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp [hne]
  have hmul : (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * ((T : ℝ) * ∑ p, err p) =
      (T : ℝ) * ((1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * ∑ p, err p) := by ring
  rw [h23, hmul] at havg_ge
  have hT_le : (T : ℝ) * ((1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * ∑ p, err p) ≤
      (T : ℝ) / Real.sqrt (n : ℝ) := by
    calc (T : ℝ) * ((1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * ∑ p, err p)
        ≤ (T : ℝ) * (1 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left herr_avg (Nat.cast_nonneg _)
      _ = (T : ℝ) / Real.sqrt (n : ℝ) := by ring
  linarith only [havg_ge, hT_le]

private lemma cube_root_gap_lower_bound {n m T : ℕ} (hn : 4 ≤ n) (hm_pos : (0 : ℝ) < m)
    (h4n_le : 4 * n ≤ 10 * m)
    (hgap : (1 / 3 : ℝ) - (T : ℝ) / Real.sqrt (n : ℝ) ≤
      16 * (T : ℝ) * Real.sqrt ((T : ℝ) / (m : ℝ))) :
    (1 / 64 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (T : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_contra hlt
  push Not at hlt
  have hT_nn : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hn13_le_sqrt : (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hterm1 : (T : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    linarith [mul_le_mul_of_nonneg_left hn13_le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 64)]
  have hT3_le : (T : ℝ) ^ 3 ≤ (n : ℝ) / 64 ^ 3 := by
    have hpow := pow_le_pow_left₀ hT_nn hlt.le 3
    have hrhs : ((1 / 64 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) / 64 ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]
      norm_num; ring
    linarith
  have hnm : (n : ℝ) / (m : ℝ) ≤ 5 / 2 := by
    rw [div_le_iff₀ hm_pos]
    have : 4 * (n : ℝ) ≤ 10 * (m : ℝ) := by exact_mod_cast h4n_le
    linarith
  have hterm2_sq : (16 * (T : ℝ) * Real.sqrt ((T : ℝ) / (m : ℝ))) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hrew : (16 : ℝ) ^ 2 * (T : ℝ) ^ 2 * ((T : ℝ) / (m : ℝ)) =
        256 * ((T : ℝ) ^ 3 / (m : ℝ)) := by ring
    rw [hrew]
    have hdiv : (T : ℝ) ^ 3 / (m : ℝ) ≤ ((n : ℝ) / (m : ℝ)) / 64 ^ 3 := by
      calc (T : ℝ) ^ 3 / (m : ℝ)
          ≤ ((n : ℝ) / 64 ^ 3) / (m : ℝ) := div_le_div_of_nonneg_right hT3_le hm_pos.le
        _ = (n : ℝ) / (m : ℝ) / 64 ^ 3 := by ring
    linarith
  have hterm2 : 16 * (T : ℝ) * Real.sqrt ((T : ℝ) / (m : ℝ)) ≤ 1 / 16 := by
    have hsq := Real.sqrt_le_sqrt hterm2_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at hsq
    exact hsq
  linarith

/-! ### Main Theorem: `Ω(n^{1/3})` Lower Bound for Purified Uniformity Testing -/

/-- **Cube-root lower bound for purified uniformity testing** (the $\Omega(n^{1/3})$ term of
Lemma 4.3, `chen2025listlemma`, of `arXiv:2608.00741`): any purified quantum uniformity tester
over `Fin n` (`4 ≤ n`, `ε ≤ 1/2`) with garbage register `G` satisfying `n^2 + 1 ≤ |G|` uses
at least `(1 / 64) * n^(1/3)` oracle queries. -/
theorem uniformity_testing_cube_root_lower_bound {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (hG : n ^ 2 + 1 ≤ Fintype.card G) {ε : ℝ} (hε1 : ε ≤ 1 / 2)
    (init : Fin n × G) (C : QuantumOracleCircuit (Fin n × G) W)
    (acc : Finset ((Fin n × G) × OracleMode × W))
    (htest : IsPurifiedUniformityTester ε init C acc) :
    (1 / 64 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (C.queries : ℝ) := by
  classical
  set m : ℕ := n / 2 with hm_def
  have : NeZero m := ⟨by omega⟩
  set L : ℕ := n ^ 2 with hL_def
  have hL_pos : 1 ≤ L := Nat.one_le_pow 2 n (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h4n_le : 4 * n ≤ 10 * m := by omega
  have hcard_opt : Fintype.card (Option (Fin L)) ≤ Fintype.card G := by
    simpa [Fintype.card_option, L] using hG
  let ι_G : Option (Fin L) ↪ G :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard_opt)
  obtain ⟨V_pre, hU_init⟩ := unif_exists_Vpre hm_def hn hL_pos ι_G init
  let U_of (g : Fin L → ZMod m) (b : Fin L → Bool) :
      EuclideanSpace ℂ (Fin n × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × G) :=
    V_pre.trans (extOracle (unifIota hm_def ι_G) (addOracle g b))
  have hNO_le : ∀ (g : Fin L → ZMod m) (x : ZMod m → Bool),
      C.acceptProb acc (U_of g (fun z ↦ x (g z))) ≤ 1 / 3 := by
    intro g x
    obtain ⟨φ, hφ_norm, hφ_eq⟩ :=
      unif_slice_decomp hm_def hn hL_pos ι_G init (U_of g (fun z ↦ x (g z))) g (fun z ↦ x (g z))
        (hU_init g (fun z ↦ x (g z)))
    exact (isPurifiedUniformityTester_iff.mp htest).2 _ _
      (isPurifiedOracle_iff.mpr ⟨φ, hφ_norm, hφ_eq⟩)
      (unif_NO_l1_far hm_def hn hL_pos hε1 g x)
  have hYES_avg : (2 / 3 : ℝ) - (C.queries : ℝ) / Real.sqrt (n : ℝ) ≤
      (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) *
        ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, C.acceptProb acc (U_of g b) :=
    unif_YES_avg_ge hm_def hn hL_def C.queries (fun g b ↦ C.acceptProb acc (U_of g b)) fun g b ↦
      unif_YES_pt_ge hm_def hn hL_pos init C acc htest (U_of g b) g b
        (unif_slice_decomp hm_def hn hL_pos ι_G init (U_of g b) g b (hU_init g b))
  have hNO_avg : (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
      ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
        C.acceptProb acc (U_of g (fun z ↦ x (g z))) ≤ 1 / 3 := by
    have hsum_le : ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
        C.acceptProb acc (U_of g (fun z ↦ x (g z))) ≤
        ((m : ℝ) ^ L * (2 : ℝ) ^ m) * (1 / 3 : ℝ) := by
      calc ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
            C.acceptProb acc (U_of g (fun z ↦ x (g z)))
          ≤ ∑ _g : Fin L → ZMod m, ∑ _x : ZMod m → Bool, (1 / 3 : ℝ) :=
            Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun x _ ↦ hNO_le g x
        _ = ((m : ℝ) ^ L * (2 : ℝ) ^ m) * (1 / 3 : ℝ) := by
            simp [Finset.sum_const, ZMod.card]; ring
    have hne : (m : ℝ) ^ L * (2 : ℝ) ^ m ≠ 0 := by positivity
    calc (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
          ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
            C.acceptProb acc (U_of g (fun z ↦ x (g z)))
        ≤ (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) * (((m : ℝ) ^ L * (2 : ℝ) ^ m) * (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / 3 := by field_simp [hne]
  obtain ⟨W_sim, hF_sim, C_sim, acc_sim, hq_sim, hacc_sim⟩ :=
    simAddOracleCircuit (((0 : ZMod m), false), (⟨0, by omega⟩ : Fin L))
      (unifIota hm_def ι_G) V_pre C acc
  let _ : Fintype W_sim := hF_sim
  have hind := compressed_oracle_indistinguishability C_sim acc_sim
  simp_rw [hacc_sim, hq_sim] at hind
  have hgap : (1 / 3 : ℝ) - (C.queries : ℝ) / Real.sqrt (n : ℝ) ≤
      16 * (C.queries : ℝ) * Real.sqrt ((C.queries : ℝ) / (m : ℝ)) := by
    have h1 : (1 / 3 : ℝ) - (C.queries : ℝ) / Real.sqrt (n : ℝ) ≤
        (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) *
          (∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, C.acceptProb acc (U_of g b)) -
        (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
          (∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
            C.acceptProb acc (U_of g (fun z ↦ x (g z)))) := by linarith only [hYES_avg, hNO_avg]
    exact h1.trans ((le_abs_self _).trans hind)
  exact cube_root_gap_lower_bound hn hm_pos h4n_le hgap

end Papers.arxiv_2608_00741
