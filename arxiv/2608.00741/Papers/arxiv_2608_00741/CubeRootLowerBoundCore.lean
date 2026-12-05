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

public import Papers.arxiv_2608_00741.CompressedOracle
public import Papers.arxiv_2608_00741.SimilarMeans

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Gadgets for Cube-Root Quantum Lower Bounds

This module provides the shared oracle-extension unitary `extOracle`, zero-query-overhead circuit
simulation `simAddOracleCircuit`, planar-rotation oracle perturbation `exists_unitary_map_close`,
and elementary empirical-variance bounds (`avg_empirical_sq_err`, `card_unbalanced_bool_fn_le`)
used by `UniformityCubeRootLowerBound` and `CubeRootLowerBound`.
-/

public section

namespace Papers.arxiv_2608_00741

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators

/-! ### Oracle Subspace Extension and Zero-Overhead Circuit Simulation -/

/-- Extend a unitary `O` on `EuclideanSpace ℂ A` to `EuclideanSpace ℂ S` along an embedding
`ι : A ↪ S`, acting as the identity outside `Set.range ι`. -/
noncomputable def extOracle {A S : Type*} [Fintype A] [Fintype S]
    (ι : A ↪ S) (O : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S := by
  classical
  let res (ψ : EuclideanSpace ℂ S) : EuclideanSpace ℂ A := WithLp.toLp 2 fun a ↦ ψ.ofLp (ι a)
  let act (O' : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
      (ψ : EuclideanSpace ℂ S) : EuclideanSpace ℂ S :=
    WithLp.toLp 2 fun s ↦
      if h : ∃ a : A, ι a = s then (O' (res ψ)).ofLp (Classical.choose h) else ψ.ofLp s
  have hres : ∀ O' ψ, res (act O' ψ) = O' (res ψ) := fun O' ψ ↦ by
    ext a
    have hex : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
    have hch : Classical.choose hex = a := ι.injective (Classical.choose_spec hex)
    simp only [res, act, dite_eq_left_of_eq_true (eq_true hex), hch]
  refine
    { toFun := act O
      invFun := act O.symm
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext s
        have hadd : res (ψ₁ + ψ₂) = res ψ₁ + res ψ₂ := by ext a; rfl
        simp only [act, PiLp.add_apply, hadd, map_add]
        split_ifs <;> rfl
      map_smul' := fun c ψ ↦ by
        ext s
        have hsmul : res (c • ψ) = c • res ψ := by ext a; rfl
        simp only [act, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, hsmul, map_smul]
        split_ifs <;> rfl
      left_inv := fun ψ ↦ by
        ext s
        simp only [act, hres, LinearIsometryEquiv.symm_apply_apply]
        split_ifs with h
        · exact congrArg ψ.ofLp (Classical.choose_spec h)
        · rfl
      right_inv := fun ψ ↦ by
        ext s
        simp only [act, hres, LinearIsometryEquiv.apply_symm_apply]
        split_ifs with h
        · exact congrArg ψ.ofLp (Classical.choose_spec h)
        · rfl
      norm_map' := fun ψ ↦ by
        have hsq : ‖act O ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : S ↦ ∃ a : A, ι a = s),
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : S ↦ ∃ a : A, ι a = s)]
          congr 1
          · have hL : ∑ s ∈ Finset.univ.filter (fun s : S ↦ ∃ a : A, ι a = s),
                ‖(act O ψ).ofLp s‖ ^ 2 = ∑ a : A, ‖(O (res ψ)).ofLp a‖ ^ 2 := by
              symm
              refine Finset.sum_bij (fun a _ ↦ ι a)
                (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩)
                (fun _ _ _ _ h ↦ ι.injective h)
                (fun s hs ↦ by
                  rcases (Finset.mem_filter.mp hs).2 with ⟨a, rfl⟩
                  exact ⟨a, Finset.mem_univ _, rfl⟩)
                (fun a _ ↦ by
                  have hex : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
                  have hch : Classical.choose hex = a := ι.injective (Classical.choose_spec hex)
                  simp only [act, dite_eq_left_of_eq_true (eq_true hex), hch])
            have hR : ∑ s ∈ Finset.univ.filter (fun s : S ↦ ∃ a : A, ι a = s),
                ‖ψ.ofLp s‖ ^ 2 = ∑ a : A, ‖(res ψ).ofLp a‖ ^ 2 := by
              symm
              refine Finset.sum_bij (fun a _ ↦ ι a)
                (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩)
                (fun _ _ _ _ h ↦ ι.injective h)
                (fun s hs ↦ by
                  rcases (Finset.mem_filter.mp hs).2 with ⟨a, rfl⟩
                  exact ⟨a, Finset.mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
            rw [hL, hR, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, O.norm_map]
          · refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hno : ¬ ∃ a : A, ι a = s := (Finset.mem_filter.mp hs).2
            simp only [act, dite_eq_right_of_eq_false (eq_false hno)]
        change ‖act O ψ‖ = ‖ψ‖
        nlinarith [norm_nonneg (act O ψ), norm_nonneg ψ] }

theorem extOracle_ket_range {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (ι : A ↪ S) (O : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) (a : A) :
    extOracle ι O (ket (ι a)) = ∑ a' : A, (O (ket a)).ofLp a' • ket (ι a') := by
  ext s
  dsimp only [extOracle, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hres : (WithLp.toLp 2 fun b : A ↦ (ket (ι a)).ofLp (ι b)) = ket a := by
    ext b; simp [ket_apply, ι.injective.eq_iff]
  rw [hres, ofLp_sum]
  by_cases h : ∃ b : A, ι b = s
  · rcases h with ⟨b, rfl⟩
    have hex : ∃ b' : A, ι b' = ι b := ⟨b, rfl⟩
    have hch : Classical.choose hex = b := ι.injective (Classical.choose_spec hex)
    simp only [hex, dite_true, hch]
    rw [Finset.sum_eq_single b]
    · simp [ket_apply]
    · intro a' _ ha'; simp [ket_apply, ι.injective.ne ha'.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, dite_false]
    have hne : s ≠ ι a := fun hs ↦ h ⟨a, hs.symm⟩
    simp only [ket_apply, hne, ite_false]
    symm
    refine Finset.sum_eq_zero fun a' _ ↦ ?_
    have hne' : s ≠ ι a' := fun hs ↦ h ⟨a', hs.symm⟩
    simp [ket_apply, hne']

theorem extOracle_ket_not_range {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    (ι : A ↪ S) (O : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) {s : S}
    (hs : ¬ ∃ a : A, ι a = s) :
    extOracle ι O (ket s) = ket s := by
  ext s'
  dsimp only [extOracle, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hres : (WithLp.toLp 2 fun b : A ↦ (ket s).ofLp (ι b)) = 0 := by
    ext b
    have hne : ι b ≠ s := fun h ↦ hs ⟨b, h⟩
    simp [ket_apply, hne]
  rw [hres, map_zero]
  split_ifs with h
  · rcases h with ⟨b, rfl⟩
    have hne : ι b ≠ s := fun heq ↦ hs ⟨b, heq⟩
    simp [ket_apply, hne]
  · rfl

theorem extOracle_symm_eq {A S : Type*} [Fintype A] [Fintype S]
    (ι : A ↪ S) (O : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    (extOracle ι O).symm = extOracle ι O.symm := by
  rfl

theorem extOracle_addOracle_ket {m L : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S]
    (ι : ((ZMod m × Bool) × Fin L) ↪ S) (g : Fin L → ZMod m) (h : Fin L → Bool)
    (a : ZMod m) (c : Bool) (z : Fin L) :
    extOracle ι (addOracle g h) (ket (ι ((a, c), z))) = ket (ι ((a + g z, xor c (h z)), z)) := by
  rw [extOracle_ket_range, addOracle_ket, Finset.sum_eq_single ((a + g z, xor c (h z)), z)]
  · simp [ket_apply]
  · intro x _ hx; simp [ket_apply, hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Mode-controlled unitary on `S × OracleMode × W`: applies `V` on `S` when `mode = target`, and
the identity on all other `OracleMode` branches. -/
private noncomputable def ctrlModeOn {S W : Type*} [Fintype S] [Fintype W]
    (target : OracleMode) (V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    EuclideanSpace ℂ (S × OracleMode × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × OracleMode × W) := by
  classical
  let slice (ψ : EuclideanSpace ℂ (S × OracleMode × W)) (m : OracleMode) (w : W) :
      EuclideanSpace ℂ S := WithLp.toLp 2 fun s ↦ ψ.ofLp (s, m, w)
  let act (V' : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
      (ψ : EuclideanSpace ℂ (S × OracleMode × W)) : EuclideanSpace ℂ (S × OracleMode × W) :=
    WithLp.toLp 2 fun ⟨s, m, w⟩ ↦
      if m = target then (V' (slice ψ m w)).ofLp s else ψ.ofLp (s, m, w)
  have hslice : ∀ V' ψ m w, slice (act V' ψ) m w = if m = target then V' (slice ψ m w)
      else slice ψ m w := fun V' ψ m w ↦ by
    ext s; by_cases hm : m = target <;> simp [slice, act, hm]
  refine
    { toFun := act V
      invFun := act V.symm
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext ⟨s, m, w⟩
        have hadd : slice (ψ₁ + ψ₂) m w = slice ψ₁ m w + slice ψ₂ m w := by ext s'; rfl
        simp only [act, PiLp.add_apply, hadd, map_add]
        split_ifs <;> rfl
      map_smul' := fun c ψ ↦ by
        ext ⟨s, m, w⟩
        have hsmul : slice (c • ψ) m w = c • slice ψ m w := by ext s'; rfl
        simp only [act, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, hsmul, map_smul]
        split_ifs <;> rfl
      left_inv := fun ψ ↦ by
        ext ⟨s, m, w⟩
        by_cases hm : m = target <;> simp [act, hslice, hm, slice]
      right_inv := fun ψ ↦ by
        ext ⟨s, m, w⟩
        by_cases hm : m = target <;> simp [act, hslice, hm, slice]
      norm_map' := fun ψ ↦ by
        have hsq : ‖act V ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hm : m = target
          · have hL : ∑ s : S, ‖(act V ψ).ofLp (s, m, w)‖ ^ 2 = ‖V (slice ψ m w)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun s _ ↦ by simp [act, hm]
            have hR : ∑ s : S, ‖ψ.ofLp (s, m, w)‖ ^ 2 = ‖slice ψ m w‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
            rw [hL, hR, V.norm_map]
          · refine Finset.sum_congr rfl fun s _ ↦ by simp [act, hm]
        change ‖act V ψ‖ = ‖ψ‖
        nlinarith [norm_nonneg (act V ψ), norm_nonneg ψ] }

private theorem ctrlModeOn_prodState_ket {S W : Type*} [Fintype S] [Fintype W] [DecidableEq W]
    (target : OracleMode) (V : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (v : EuclideanSpace ℂ S) (m : OracleMode) (w : W) :
    ctrlModeOn target V (prodState v (ket (m, w))) =
      prodState (if m = target then V v else v) (ket (m, w)) := by
  classical
  ext ⟨s, m', w'⟩
  have hslice : (WithLp.toLp 2 fun s' : S ↦ (prodState v (ket (m, w))).ofLp (s', m', w')) =
      if (m', w') = (m, w) then v else 0 := by
    ext s'; by_cases h : (m', w') = (m, w) <;> simp [prodState_apply, ket_apply, h]
  change (if m' = target then
      (V (WithLp.toLp 2 fun s' : S ↦ (prodState v (ket (m, w))).ofLp (s', m', w'))).ofLp s
    else (prodState v (ket (m, w))).ofLp (s, m', w')) = _
  rw [hslice]
  by_cases hmw : (m', w') = (m, w)
  · rcases Prod.mk.inj hmw with ⟨rfl, rfl⟩
    by_cases hm : m' = target <;> simp [prodState_apply, ket_apply, hm]
  · simp [prodState_apply, ket_apply, hmw]

/-- Exact zero-query-overhead simulation of any circuit `C : QuantumOracleCircuit S W` querying
`V_pre.trans (extOracle ι O)` by a circuit `C_sim : QuantumOracleCircuit A W_sim` querying `O`. -/
theorem simAddOracleCircuit.{u, v, w} {A : Type u} {S : Type v} {W : Type w}
    [Fintype A] [Fintype S] [Fintype W]
    (a₀ : A) (ι : A ↪ S) (V_pre : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (C : QuantumOracleCircuit S W) (acc : Finset (S × OracleMode × W)) :
    ∃ (W_sim : Type (max v w)) (_ : Fintype W_sim) (C_sim : QuantumOracleCircuit A W_sim)
      (acc_sim : Finset (A × OracleMode × W_sim)),
      C_sim.queries = C.queries ∧
      ∀ O : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A,
        C_sim.acceptProb acc_sim O = C.acceptProb acc (V_pre.trans (extOracle ι O)) := by
  classical
  let s₀ : S := ι a₀
  let W_sim := Bool × (S × OracleMode × W)
  let emb (ψ : EuclideanSpace ℂ (S × OracleMode × W)) :
      EuclideanSpace ℂ (A × OracleMode × W_sim) :=
    WithLp.toLp 2 fun ⟨a, mA, flag, x⟩ ↦
      if a = a₀ ∧ mA = OracleMode.id ∧ flag = false then ψ.ofLp x else 0
  have hemb_norm : ∀ ψ, ‖emb ψ‖ = ‖ψ‖ := fun ψ ↦ by
    have hsq : ‖emb ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₀]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single OracleMode.id]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single false]
          · refine Finset.sum_congr rfl fun x _ ↦ by simp [emb]
          · intro b _ hb; exact Finset.sum_eq_zero fun x _ ↦ by simp [emb, hb]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro m _ hm; exact Finset.sum_eq_zero fun ⟨flag, x⟩ _ ↦ by simp [emb, hm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a _ ha; exact Finset.sum_eq_zero fun ⟨m, flag, x⟩ _ ↦ by simp [emb, ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    nlinarith [norm_nonneg (emb ψ), norm_nonneg ψ]
  have hemb_ket : ∀ x, emb (ket x) = ket (a₀, OracleMode.id, (false, x)) := fun x ↦ by
    ext ⟨a, mA, flag, x'⟩
    by_cases h1 : a = a₀ <;> by_cases h2 : mA = OracleMode.id <;>
      by_cases h3 : flag = false <;> by_cases h4 : x' = x <;>
      simp [emb, ket_apply, W_sim, h1, h2, h3, h4]
  have hemb_add : ∀ ψ₁ ψ₂, emb (ψ₁ + ψ₂) = emb ψ₁ + emb ψ₂ := fun ψ₁ ψ₂ ↦ by
    ext ⟨a, mA, flag, x⟩; simp only [emb, PiLp.add_apply]; split_ifs <;> simp
  have hemb_smul : ∀ (c : ℂ) ψ, emb (c • ψ) = c • emb ψ := fun c ψ ↦ by
    ext ⟨a, mA, flag, x⟩; simp only [emb, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp
  let embLM : EuclideanSpace ℂ (S × OracleMode × W) →ₗ[ℂ]
      EuclideanSpace ℂ (A × OracleMode × W_sim) :=
    { toFun := emb, map_add' := hemb_add, map_smul' := hemb_smul }
  let eLift : (A × OracleMode × W_sim) ≃ ((A × OracleMode × Bool) × (S × OracleMode × W)) :=
    { toFun := fun ⟨a, mA, flag, x⟩ ↦ ((a, mA, flag), x)
      invFun := fun ⟨⟨a, mA, flag⟩, x⟩ ↦ (a, mA, flag, x)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  let liftRest (V : EuclideanSpace ℂ (S × OracleMode × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S × OracleMode × W)) :
      EuclideanSpace ℂ (A × OracleMode × W_sim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (A × OracleMode × W_sim) :=
    (reindexUnitary eLift).trans
      ((tensorUnitary (LinearIsometryEquiv.refl ℂ _) V).trans (reindexUnitary eLift.symm))
  have hlift_emb : ∀ V ψ, liftRest V (emb ψ) = emb (V ψ) := fun V ψ ↦ by
    have hre : reindexUnitary eLift (emb ψ) = prodState (ket (a₀, OracleMode.id, false)) ψ := by
      ext ⟨⟨a, mA, flag⟩, x⟩
      by_cases h1 : a = a₀ <;> by_cases h2 : mA = OracleMode.id <;> by_cases h3 : flag = false <;>
        simp [reindexUnitary_apply, eLift, emb, prodState_apply, ket_apply, h1, h2, h3]
    simp only [liftRest, LinearIsometryEquiv.trans_apply, hre, tensorUnitary_prodState,
      LinearIsometryEquiv.coe_refl, id_eq]
    ext ⟨a, mA, flag, x⟩
    by_cases h1 : a = a₀ <;> by_cases h2 : mA = OracleMode.id <;> by_cases h3 : flag = false <;>
      simp [reindexUnitary_apply, eLift, emb, prodState_apply, ket_apply, h1, h2, h3]
  -- Swap involution exchanging resting `(a₀, .id, false, (ι a', mC, w))` with
  -- active `(a', mC, true, (s₀, .id, w))`
  let swapFn (p : A × OracleMode × W_sim) : A × OracleMode × W_sim :=
    let ⟨a, mA, flag, s, mC, w⟩ := p
    if h1 : flag = false ∧ a = a₀ ∧ mA = OracleMode.id ∧ ∃ a' : A, ι a' = s then
      (Classical.choose h1.2.2.2, mC, (true, (s₀, OracleMode.id, w)))
    else if flag = true ∧ s = s₀ ∧ mC = OracleMode.id then
      (a₀, OracleMode.id, (false, (ι a, mA, w)))
    else p
  have hswap_invol : ∀ p, swapFn (swapFn p) = p := fun ⟨a, mA, flag, s, mC, w⟩ ↦ by
    dsimp only [swapFn]
    split_ifs with h1 h2
    · rcases h1 with ⟨hflag, ha, hmA, hex⟩
      simp [hflag, ha, hmA, Classical.choose_spec hex]
    · rcases h2 with ⟨hflag, hs, hmC⟩
      have hex : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
      have hyes : false = false ∧ a₀ = a₀ ∧ OracleMode.id = OracleMode.id ∧
          ∃ a' : A, ι a' = ι a := ⟨rfl, rfl, rfl, hex⟩
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hyes)]
      exact Prod.ext (ι.injective (Classical.choose_spec hyes.2.2.2)) (by simp [hflag, hs, hmC])
    · simp only [h1, dite_false, h2, ite_false]
  let swapEquiv : (A × OracleMode × W_sim) ≃ (A × OracleMode × W_sim) :=
    { toFun := swapFn
      invFun := swapFn
      left_inv := hswap_invol
      right_inv := hswap_invol }
  let P : EuclideanSpace ℂ (A × OracleMode × W_sim) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (A × OracleMode × W_sim) := reindexUnitary swapEquiv
  have hP_invol : ∀ φ, P (P φ) = φ := fun φ ↦ by
    ext p; simp [P, reindexUnitary_apply, swapEquiv, hswap_invol]
  have hP_ket : ∀ p, P (ket p) = ket (swapFn p) := fun p ↦ by
    ext q
    simp only [P, reindexUnitary_apply, ket_apply, swapEquiv, Equiv.coe_fn_symm_mk]
    have hiff : swapFn q = p ↔ q = swapFn p := by
      constructor
      · intro h; rw [← h, hswap_invol]
      · rintro rfl; exact hswap_invol p
    simp only [hiff]
  have hP_oracle : ∀ (O : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
      (ψ : EuclideanSpace ℂ (S × OracleMode × W)),
      P (oracleCall O (P (emb ψ))) = emb (oracleCall (extOracle ι O) ψ) := fun O ψ ↦ by
    have hbasis : ∀ (s : S) (mC : OracleMode) (w : W),
        P (oracleCall O (P (emb (ket (s, mC, w))))) =
          emb (oracleCall (extOracle ι O) (ket (s, mC, w))) := fun s mC w ↦ by
      rw [hemb_ket, hP_ket]
      by_cases hex : ∃ a' : A, ι a' = s
      · rcases hex with ⟨a', rfl⟩
        have hyes : false = false ∧ a₀ = a₀ ∧ OracleMode.id = OracleMode.id ∧
            ∃ b : A, ι b = ι a' := ⟨rfl, rfl, rfl, ⟨a', rfl⟩⟩
        have hch : Classical.choose hyes.2.2.2 = a' :=
          ι.injective (Classical.choose_spec hyes.2.2.2)
        have hsw1 : swapFn (a₀, OracleMode.id, (false, (ι a', mC, w))) =
            (a', mC, (true, (s₀, OracleMode.id, w))) := by
          dsimp only [swapFn]; rw [dite_eq_left_of_eq_true (eq_true hyes), hch]
        have hsw2 : ∀ a'' : A, swapFn (a'', mC, (true, (s₀, OracleMode.id, w))) =
            (a₀, OracleMode.id, (false, (ι a'', mC, w))) := fun a'' ↦ by
          dsimp only [swapFn]
          have hno : ¬ (true = false ∧ a'' = a₀ ∧ mC = OracleMode.id ∧ ∃ b : A, ι b = s₀) := by
            simp
          rw [dite_eq_right_of_eq_false (eq_false hno)]; simp
        rw [hsw1, ← prodState_ket, oracleCall_prodState_ket]
        have hRHS_ket : ket (ι a', mC, w) = prodState (ket (ι a')) (ket (mC, w)) :=
          (prodState_ket _ _).symm
        rw [hRHS_ket, oracleCall_prodState_ket]
        have hact : ∀ (U' : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A),
            P (prodState (U' (ket a')) (ket (mC, (true, (s₀, OracleMode.id, w))))) =
              emb (prodState (extOracle ι U' (ket (ι a'))) (ket (mC, w))) := fun U' ↦ by
          rw [extOracle_ket_range, prodState_sum_left]
          change _ = embLM (∑ x, _)
          rw [map_sum]
          conv_lhs => rw [← sum_smul_ket (U' (ket a'))]
          rw [prodState_sum_left, map_sum]
          refine Finset.sum_congr rfl fun a'' _ ↦ ?_
          rw [prodState_smul_left, prodState_smul_left, map_smul, map_smul,
            prodState_ket, hP_ket, hsw2 a'', prodState_ket]
          exact congrArg ((U' (ket a')).ofLp a'' • ·) (hemb_ket _).symm
        cases mC with
        | id =>
          rw [prodState_ket, hP_ket, hsw2 a', prodState_ket, hemb_ket]
        | fwd => exact hact O
        | inv => rw [extOracle_symm_eq]; exact hact O.symm
      · have hno1 : ¬ (false = false ∧ a₀ = a₀ ∧ OracleMode.id = OracleMode.id ∧
            ∃ b : A, ι b = s) := fun h ↦ hex h.2.2.2
        have hsw : swapFn (a₀, OracleMode.id, (false, (s, mC, w))) =
            (a₀, OracleMode.id, (false, (s, mC, w))) := by
          dsimp only [swapFn]
          rw [dite_eq_right_of_eq_false (eq_false hno1)]; simp
        rw [hsw, ← prodState_ket, oracleCall_prodState_ket, prodState_ket, hP_ket, hsw]
        conv_rhs => rw [← prodState_ket, oracleCall_prodState_ket]
        cases mC with
        | id => rw [prodState_ket, hemb_ket]
        | fwd => rw [extOracle_ket_not_range ι O hex, prodState_ket, hemb_ket]
        | inv =>
          rw [extOracle_symm_eq, extOracle_ket_not_range ι O.symm hex, prodState_ket, hemb_ket]
    change P (oracleCall O (P (embLM ψ))) = embLM (oracleCall (extOracle ι O) ψ)
    conv_lhs => rw [← sum_smul_ket ψ]
    conv_rhs => rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun ⟨s, mC, w⟩ _ ↦ by
      exact congrArg (ψ.ofLp (s, mC, w) • ·) (hbasis s mC w)
  let ctrlPre := ctrlModeOn (W := W) OracleMode.fwd V_pre
  let ctrlPost := ctrlModeOn (W := W) OracleMode.inv V_pre.symm
  have horacle_decomp : ∀ (O : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
      (ψ : EuclideanSpace ℂ (S × OracleMode × W)),
      ctrlPost (oracleCall (extOracle ι O) (ctrlPre ψ)) =
        oracleCall (V_pre.trans (extOracle ι O)) ψ := fun O ψ ↦ by
    have hbasis : ∀ (s : S) (mC : OracleMode) (w : W),
        ctrlPost (oracleCall (extOracle ι O) (ctrlPre (ket (s, mC, w)))) =
          oracleCall (V_pre.trans (extOracle ι O)) (ket (s, mC, w)) := fun s mC w ↦ by
      rw [← prodState_ket, ctrlModeOn_prodState_ket, oracleCall_prodState_ket]
      conv_rhs => rw [oracleCall_prodState_ket]
      cases mC with
      | id => simp [ctrlPost, ctrlModeOn_prodState_ket]
      | fwd =>
        simp only [ite_true, ctrlPost, ctrlModeOn_prodState_ket, reduceCtorEq, ite_false]
        rfl
      | inv =>
        simp only [reduceCtorEq, ite_false, ctrlPost, ctrlModeOn_prodState_ket, ite_true]
        rfl
    conv_lhs => rw [← sum_smul_ket ψ]
    conv_rhs => rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun ⟨s, mC, w⟩ _ ↦ by rw [hbasis s mC w]
  let stepSim (k : Fin C.queries) :
      EuclideanSpace ℂ (A × OracleMode × W_sim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (A × OracleMode × W_sim) :=
    if k.1 = 0 then (liftRest ((C.step k).trans ctrlPre)).trans P
    else P.trans ((liftRest (ctrlPost.trans ((C.step k).trans ctrlPre))).trans P)
  let finalSim :
      EuclideanSpace ℂ (A × OracleMode × W_sim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (A × OracleMode × W_sim) :=
    if C.queries = 0 then liftRest C.final
    else P.trans (liftRest (ctrlPost.trans C.final))
  let C_sim : QuantumOracleCircuit A W_sim :=
    { queries := C.queries
      init := emb C.init
      init_norm := by rw [hemb_norm, C.init_norm]
      step := stepSim
      final := finalSim }
  let acc_sim : Finset (A × OracleMode × W_sim) :=
    acc.image fun x ↦ (a₀, OracleMode.id, (false, x))
  refine ⟨W_sim, inferInstance, C_sim, acc_sim, rfl, fun O ↦ ?_⟩
  let U_O := V_pre.trans (extOracle ι O)
  have hpref : ∀ (t : ℕ) (ht : t ≤ C.queries),
      (t = 0 → C_sim.runPrefix O t ht = emb (C.runPrefix U_O t ht)) ∧
      (1 ≤ t → P (C_sim.runPrefix O t ht) = emb (ctrlPost.symm (C.runPrefix U_O t ht))) := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact ⟨fun _ ↦ by simp [QuantumOracleCircuit.runPrefix_zero, C_sim], fun h ↦ by omega⟩
    | succ t ih =>
      intro ht
      refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_succ]
      by_cases ht0 : t = 0
      · subst ht0
        have hstep : C_sim.step ⟨0, ht⟩ = (liftRest ((C.step ⟨0, ht⟩).trans ctrlPre)).trans P := by
          simp [C_sim, stepSim]
        rw [hstep, (ih (Nat.zero_le _)).1 rfl, LinearIsometryEquiv.trans_apply, hlift_emb,
          hP_oracle, LinearIsometryEquiv.trans_apply, ← horacle_decomp,
          LinearIsometryEquiv.symm_apply_apply]
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have hstep : C_sim.step ⟨t, ht⟩ =
            P.trans ((liftRest (ctrlPost.trans ((C.step ⟨t, ht⟩).trans ctrlPre))).trans P) := by
          simp [C_sim, stepSim, ht0]
        rw [hstep, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
          (ih (Nat.le_of_succ_le ht)).2 ht1, hlift_emb, hP_oracle]
        simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
        rw [← horacle_decomp, LinearIsometryEquiv.symm_apply_apply]
  have hrun : C_sim.run O = emb (C.run U_O) := by
    rw [QuantumOracleCircuit.run_eq, QuantumOracleCircuit.run_eq]
    by_cases hq : C.queries = 0
    · have hfin : C_sim.final = liftRest C.final := by simp [C_sim, finalSim, hq]
      rw [hfin, (hpref C.queries le_rfl).1 hq, hlift_emb]
    · have hfin : C_sim.final = P.trans (liftRest (ctrlPost.trans C.final)) := by
        simp [C_sim, finalSim, hq]
      rw [hfin, LinearIsometryEquiv.trans_apply,
        (hpref C.queries le_rfl).2 (Nat.pos_of_ne_zero hq), hlift_emb,
        LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [QuantumOracleCircuit.acceptProb_eq_sum, QuantumOracleCircuit.acceptProb_eq_sum, hrun]
  dsimp only [acc_sim]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun x _ ↦ by simp [emb, U_O]
  · intro x₁ _ x₂ _ hEq
    simpa [W_sim] using hEq

/-! ### Elementary Perturbation, Empirical Variance, and Extremal-Collection Lemmas -/

/-- Perturb any unitary `U` mapping `ket init ↦ u` to a unitary `W` mapping `ket init ↦ v` while
changing acceptance probabilities of a `T`-query circuit by at most `T * ‖u - v‖`. -/
theorem exists_unitary_map_close {S W : Type*} [Fintype S] [DecidableEq S] [Fintype W]
    (C : QuantumOracleCircuit S W) (acc : Finset (S × OracleMode × W))
    (init : S) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    {v : EuclideanSpace ℂ S} (hv : ‖v‖ = 1)
    (hreal : (inner ℂ (U (ket init)) v).im = 0)
    (hnn : 0 ≤ (inner ℂ (U (ket init)) v).re) :
    ∃ W' : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S,
      W' (ket init) = v ∧
      |C.acceptProb acc U - C.acceptProb acc W'| ≤ (C.queries : ℝ) * ‖U (ket init) - v‖ := by
  have hu : ‖U (ket init)‖ = 1 := by rw [U.norm_map, norm_ket]
  let R := planarRotation (U (ket init)) v hu hv hreal hnn
  refine ⟨U.trans R, by
    rw [LinearIsometryEquiv.trans_apply]
    exact planarRotation_apply_left (U (ket init)) v hu hv hreal hnn, ?_⟩
  refine C.abs_acceptProb_sub_le acc (norm_nonneg _) fun φ ↦ ?_
  rw [LinearIsometryEquiv.trans_apply, norm_sub_rev]
  calc ‖R (U φ) - U φ‖ ≤ ‖U (ket init) - v‖ * ‖U φ‖ :=
        norm_planarRotation_sub_le (U (ket init)) v hu hv hreal hnn (U φ)
    _ = ‖U (ket init) - v‖ * ‖φ‖ := by rw [U.norm_map]

/-- Elementary inequality `(√a - √b)^2 ≤ (a - b)^2 / b` for `0 ≤ a` and `0 < b`. -/
theorem sq_sqrt_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) ^ 2 / b := by
  rw [le_div_iff₀ hb]
  have hprod : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb.le]
  have hsum : b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have h1 : Real.sqrt b ≤ Real.sqrt a + Real.sqrt b := by linarith [Real.sqrt_nonneg a]
    have h2 : (Real.sqrt b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg b) h1 2
    rwa [Real.sq_sqrt hb.le] at h2
  calc (Real.sqrt a - Real.sqrt b) ^ 2 * b
      ≤ (Real.sqrt a - Real.sqrt b) ^ 2 * (Real.sqrt a + Real.sqrt b) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = ((Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)) ^ 2 := by ring
    _ = (a - b) ^ 2 := by rw [hprod]

/-- Cauchy–Schwarz on finite uniform averages: `(1 / |s|) ∑ x_i ≤ √B` when
`(1 / |s|) ∑ x_i^2 ≤ B`. -/
theorem avg_le_sqrt_of_avg_sq_le {ι : Type*} {s : Finset ι} {x : ι → ℝ} {B : ℝ}
    (hs : s.Nonempty) (hB : 0 ≤ B) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hsq : (1 / (s.card : ℝ)) * ∑ i ∈ s, (x i) ^ 2 ≤ B) :
    (1 / (s.card : ℝ)) * ∑ i ∈ s, x i ≤ Real.sqrt B := by
  have hN : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcs : (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (x i) ^ 2 := by
    have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (x a - x b) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ a ∈ s, ∑ b ∈ s, (x a - x b) ^ 2 =
        2 * (s.card : ℝ) * ∑ i ∈ s, (x i) ^ 2 - 2 * (∑ i ∈ s, x i) ^ 2 := by
      have hterm : ∀ a b : ι, (x a - x b) ^ 2 = x a ^ 2 + x b ^ 2 - 2 * (x a * x b) :=
        fun a b ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hsq' : ((1 / (s.card : ℝ)) * ∑ i ∈ s, x i) ^ 2 ≤ B := by
    calc ((1 / (s.card : ℝ)) * ∑ i ∈ s, x i) ^ 2
        = (∑ i ∈ s, x i) ^ 2 / (s.card : ℝ) ^ 2 := by ring
      _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (x i) ^ 2) / (s.card : ℝ) ^ 2 := by gcongr
      _ = (1 / (s.card : ℝ)) * ∑ i ∈ s, (x i) ^ 2 := by field_simp [hN.ne']
      _ ≤ B := hsq
  have hnn : 0 ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, x i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg hx)
  nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg B]

/-- Exact empirical-frequency mean-squared error over uniform `f : Fin L → α`:
`𝔼_f [ ∑_a (cnt(f, a) / L - 1 / |α|)^2 ] ≤ 1 / L`. -/
theorem avg_empirical_sq_err {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {L : ℕ} (hL : 1 ≤ L) :
    (1 / (Fintype.card α : ℝ) ^ L) *
      ∑ f : Fin L → α, ∑ a : α,
        (((Finset.univ.filter fun z : Fin L ↦ f z = a).card : ℝ) / (L : ℝ) -
          1 / (Fintype.card α : ℝ)) ^ 2 ≤ 1 / (L : ℝ) := by
  classical
  set K : ℕ := Fintype.card α
  have hKpos : 0 < K := Fintype.card_pos
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hcard1 : ∀ (z : Fin L) (a : α),
      (K : ℝ) * ((Finset.univ.filter fun f : Fin L → α ↦ f z = a).card : ℝ) = (K : ℝ) ^ L := by
    intro z a
    let S : Finset (Fin L) := Finset.univ.erase z
    have hbij : (Finset.univ.filter fun f : Fin L → α ↦ f z = a).card = Fintype.card (S → α) := by
      refine Finset.card_bij (fun f _ ⟨i, _⟩ ↦ f i) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro f₁ hf₁ f₂ hf₂ hEq
        funext i
        by_cases hi : i = z
        · subst hi; exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
        · exact congrFun hEq ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩
      · intro g _
        refine ⟨fun i ↦
            if hi : i = z then a else g ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        funext ⟨i, hi⟩
        have hne : i ≠ z := (Finset.mem_erase.mp hi).1
        simp [hne]
    rw [hbij, Fintype.card_fun, Fintype.card_coe]
    have hScard : S.card + 1 = L := by
      have := Finset.card_erase_add_one (s := (Finset.univ : Finset (Fin L))) (Finset.mem_univ z)
      simpa [S] using this
    conv_rhs => rw [← hScard]
    rw [pow_succ']; push_cast; ring
  have hcard2 : ∀ {z₁ z₂ : Fin L}, z₁ ≠ z₂ → ∀ a : α,
      (K : ℝ) ^ 2 * ((Finset.univ.filter fun f : Fin L → α ↦ f z₁ = a ∧ f z₂ = a).card : ℝ) =
        (K : ℝ) ^ L := by
    intro z₁ z₂ hne a
    let S : Finset (Fin L) := (Finset.univ.erase z₁).erase z₂
    have hbij : (Finset.univ.filter fun f : Fin L → α ↦ f z₁ = a ∧ f z₂ = a).card =
        Fintype.card (S → α) := by
      refine Finset.card_bij (fun f _ ⟨i, _⟩ ↦ f i) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro f₁ hf₁ f₂ hf₂ hEq
        funext i
        by_cases h1 : i = z₁
        · subst h1
          exact (Finset.mem_filter.mp hf₁).2.1.trans (Finset.mem_filter.mp hf₂).2.1.symm
        · by_cases h2 : i = z₂
          · subst h2
            exact (Finset.mem_filter.mp hf₁).2.2.trans (Finset.mem_filter.mp hf₂).2.2.symm
          · exact congrFun hEq ⟨i, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr
              ⟨h1, Finset.mem_univ _⟩⟩⟩
      · intro g _
        refine ⟨fun i ↦ if h1 : i = z₁ then a else if h2 : i = z₂ then a else
            g ⟨i, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hne.symm]⟩, ?_⟩
        funext ⟨i, hi⟩
        have h2 : i ≠ z₂ := (Finset.mem_erase.mp hi).1
        have h1 : i ≠ z₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [h1, h2]
    rw [hbij, Fintype.card_fun, Fintype.card_coe]
    have h1 : (Finset.univ.erase z₁).card + 1 = L := by
      have := Finset.card_erase_add_one (s := (Finset.univ : Finset (Fin L))) (Finset.mem_univ z₁)
      simpa using this
    have h2 : S.card + 1 = (Finset.univ.erase z₁).card := by
      exact Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ z₂⟩)
    have hScard : S.card + 2 = L := by omega
    conv_rhs => rw [← hScard]
    rw [pow_add]; push_cast; ring
  have ha_eq : ∀ a : α,
      ∑ f : Fin L → α,
        (((Finset.univ.filter fun z : Fin L ↦ f z = a).card : ℝ) / (L : ℝ) -
          1 / (K : ℝ)) ^ 2 =
        (K : ℝ) ^ L * ((1 / (K : ℝ)) * (1 - 1 / (K : ℝ)) / (L : ℝ)) := fun a ↦ by
    have hexp : ∀ f : Fin L → α,
        (((Finset.univ.filter fun z : Fin L ↦ f z = a).card : ℝ) / (L : ℝ) -
          1 / (K : ℝ)) ^ 2 =
        (1 / (L : ℝ) ^ 2) * ∑ z₁ : Fin L, ∑ z₂ : Fin L,
          ((if f z₁ = a then (1 : ℝ) else 0) - 1 / (K : ℝ)) *
          ((if f z₂ = a then (1 : ℝ) else 0) - 1 / (K : ℝ)) := fun f ↦ by
      have hcnt : ((Finset.univ.filter fun z : Fin L ↦ f z = a).card : ℝ) / (L : ℝ) - 1 / (K : ℝ) =
          (1 / (L : ℝ)) * ∑ z : Fin L, ((if f z = a then (1 : ℝ) else 0) - 1 / (K : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_boole]
        field_simp [hLR.ne']
      rw [hcnt, mul_pow, one_div_pow, sq (∑ z : Fin L, _), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ z₁ : Fin L,
        ∑ f : Fin L → α, ∑ z₂ : Fin L,
          ((if f z₁ = a then (1 : ℝ) else 0) - 1 / (K : ℝ)) *
          ((if f z₂ = a then (1 : ℝ) else 0) - 1 / (K : ℝ)) =
        (K : ℝ) ^ L * ((1 / (K : ℝ)) * (1 - 1 / (K : ℝ))) := fun z₁ ↦ by
      rw [Finset.sum_comm, Finset.sum_eq_single z₁]
      · have h1 : ∑ f : Fin L → α, (if f z₁ = a then (1 : ℝ) else 0) =
            (K : ℝ) ^ L / (K : ℝ) := by
          rw [Finset.sum_boole]
          have := hcard1 z₁ a
          rw [eq_div_iff hKR.ne']; linarith
        have htot : ∑ _f : Fin L → α, (1 : ℝ) = (K : ℝ) ^ L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            mul_one, Nat.cast_pow]
        have hsq : ∀ f : Fin L → α,
            ((if f z₁ = a then (1 : ℝ) else 0) - 1 / (K : ℝ)) *
            ((if f z₁ = a then (1 : ℝ) else 0) - 1 / (K : ℝ)) =
            (1 - 2 / (K : ℝ)) * (if f z₁ = a then (1 : ℝ) else 0) + (1 / (K : ℝ)) ^ 2 * 1 :=
          fun f ↦ by by_cases h : f z₁ = a <;> simp [h] <;> ring
        simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, h1, htot]
        field_simp [hKR.ne']; ring
      · intro z₂ _ hne
        have h1 : ∑ f : Fin L → α, (if f z₁ = a then (1 : ℝ) else 0) =
            (K : ℝ) ^ L / (K : ℝ) := by
          rw [Finset.sum_boole, eq_div_iff hKR.ne']; linarith [hcard1 z₁ a]
        have h2 : ∑ f : Fin L → α, (if f z₂ = a then (1 : ℝ) else 0) =
            (K : ℝ) ^ L / (K : ℝ) := by
          rw [Finset.sum_boole, eq_div_iff hKR.ne']; linarith [hcard1 z₂ a]
        have h12 : ∑ f : Fin L → α,
              (if f z₁ = a then (1 : ℝ) else 0) * (if f z₂ = a then (1 : ℝ) else 0) =
            (K : ℝ) ^ L / (K : ℝ) ^ 2 := by
          have hrw : ∀ f : Fin L → α,
              (if f z₁ = a then (1 : ℝ) else 0) * (if f z₂ = a then (1 : ℝ) else 0) =
              if f z₁ = a ∧ f z₂ = a then 1 else 0 := fun f ↦ by
            by_cases ha1 : f z₁ = a <;> by_cases ha2 : f z₂ = a <;> simp [ha1, ha2]
          simp_rw [hrw, Finset.sum_boole]
          rw [eq_div_iff (pow_ne_zero 2 hKR.ne')]; linarith [hcard2 hne.symm a]
        have htot : ∑ _f : Fin L → α, (1 : ℝ) = (K : ℝ) ^ L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            mul_one, Nat.cast_pow]
        have hexp2 : ∀ f : Fin L → α,
            ((if f z₁ = a then (1 : ℝ) else 0) - 1 / (K : ℝ)) *
            ((if f z₂ = a then (1 : ℝ) else 0) - 1 / (K : ℝ)) =
            (if f z₁ = a then (1 : ℝ) else 0) * (if f z₂ = a then (1 : ℝ) else 0) -
            (1 / (K : ℝ)) * (if f z₁ = a then (1 : ℝ) else 0) -
            (1 / (K : ℝ)) * (if f z₂ = a then (1 : ℝ) else 0) + (1 / (K : ℝ)) ^ 2 * 1 :=
          fun f ↦ by ring
        simp_rw [hexp2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          h12, h1, h2, htot]
        field_simp [hKR.ne']; ring
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun z₁ _ ↦ hinner z₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hLR.ne']
  rw [Finset.sum_comm]
  simp_rw [ha_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hKpow : (K : ℝ) ^ L ≠ 0 := pow_ne_zero L hKR.ne'
  have hval : (1 / (K : ℝ) ^ L) *
      ((K : ℝ) * ((K : ℝ) ^ L * ((1 / (K : ℝ)) * (1 - 1 / (K : ℝ)) / (L : ℝ)))) =
      (1 - 1 / (K : ℝ)) / (L : ℝ) := by
    field_simp [hKpow, hKR.ne', hLR.ne']
  rw [hval]
  exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) < 1 / (K : ℝ) by positivity])
    hLR.le

/-- Fraction of Boolean functions `x : ZMod m → Bool` whose true-count lies outside
`[m / 4, 3m / 4]` is at most `8 / m` (via `avg_empirical_sq_err` + Chebyshev). -/
theorem card_unbalanced_bool_fn_le {m : ℕ} [NeZero m] :
    ((Finset.univ.filter fun x : ZMod m → Bool ↦
        ¬ ((m : ℝ) / 4 ≤ ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ∧
          ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ≤ 3 * (m : ℝ) / 4)).card :
      ℝ) / (2 : ℝ) ^ m ≤ 8 / (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let eM : Fin m ≃ ZMod m :=
    { toFun := fun i ↦ (i.1 : ZMod m)
      invFun := fun a ↦ ⟨a.val, ZMod.val_lt a⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2)
      right_inv := fun a ↦ ZMod.natCast_zmod_val a }
  have hvar := avg_empirical_sq_err (α := Bool) (L := m) (NeZero.pos m)
  rw [Fintype.card_bool, Nat.cast_ofNat] at hvar
  have hsymm : ∀ f : Fin m → Bool,
      ∑ b : Bool,
        (((Finset.univ.filter fun z : Fin m ↦ f z = b).card : ℝ) / (m : ℝ) - 1 / 2) ^ 2 =
      2 * (((Finset.univ.filter fun z : Fin m ↦ f z = true).card : ℝ) / (m : ℝ) - 1 / 2) ^ 2 :=
    fun f ↦ by
      rw [Fintype.sum_bool]
      have htot : (Finset.univ.filter fun z : Fin m ↦ f z = true).card +
          (Finset.univ.filter fun z : Fin m ↦ f z = false).card = m := by
        have hunion : (Finset.univ.filter fun z : Fin m ↦ f z = true) ∪
            (Finset.univ.filter fun z : Fin m ↦ f z = false) = Finset.univ := by
          ext z; cases f z <;> simp
        have hdisj : Disjoint (Finset.univ.filter fun z : Fin m ↦ f z = true)
            (Finset.univ.filter fun z : Fin m ↦ f z = false) := by
          rw [Finset.disjoint_filter]; intro z _ h1 h2; rw [h1] at h2; cases h2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have htotR : ((Finset.univ.filter fun z : Fin m ↦ f z = true).card : ℝ) +
          ((Finset.univ.filter fun z : Fin m ↦ f z = false).card : ℝ) = (m : ℝ) := by
        exact_mod_cast htot
      have hsub : ((Finset.univ.filter fun z : Fin m ↦ f z = false).card : ℝ) / (m : ℝ) - 1 / 2 =
          -(((Finset.univ.filter fun z : Fin m ↦ f z = true).card : ℝ) / (m : ℝ) - 1 / 2) := by
        field_simp [hm_pos.ne']; linarith
      rw [hsub]; ring
  simp_rw [hsymm, ← Finset.mul_sum] at hvar
  have hbij : ∑ x : ZMod m → Bool,
        (((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) / (m : ℝ) - 1 / 2) ^ 2 =
      ∑ f : Fin m → Bool,
        (((Finset.univ.filter fun z : Fin m ↦ f z = true).card : ℝ) / (m : ℝ) - 1 / 2) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.arrowCongr eM.symm (Equiv.refl Bool)) _ _ fun x ↦ ?_
    congr 4
    refine Finset.card_bij (fun a _ ↦ eM.symm a)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Equiv.arrowCongr] using (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ eM.symm.injective h)
      (fun z hz ↦ ⟨eM z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Equiv.arrowCongr] using (Finset.mem_filter.mp hz).2⟩, eM.symm_apply_apply z⟩)
  have hsum_le : (1 / (2 : ℝ) ^ m) * ∑ x : ZMod m → Bool,
      (((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) / (m : ℝ) - 1 / 2) ^ 2 ≤
      1 / (2 * (m : ℝ)) := by
    rw [hbij]
    have h2 : (1 / (2 : ℝ) ^ m) * (2 * ∑ f : Fin m → Bool,
        (((Finset.univ.filter fun z : Fin m ↦ f z = true).card : ℝ) / (m : ℝ) - 1 / 2) ^ 2) =
        2 * ((1 / (2 : ℝ) ^ m) * ∑ f : Fin m → Bool,
          (((Finset.univ.filter fun z : Fin m ↦ f z = true).card : ℝ) / (m : ℝ) - 1 / 2) ^ 2) := by
      ring
    have hhalf : (1 / (m : ℝ)) / 2 = 1 / (2 * (m : ℝ)) := by ring
    linarith
  set Bad := Finset.univ.filter fun x : ZMod m → Bool ↦
    ¬ ((m : ℝ) / 4 ≤ ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ∧
      ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ≤ 3 * (m : ℝ) / 4)
  have hmarkov : ((Bad.card : ℝ) * (1 / 16 : ℝ)) ≤
      ∑ x : ZMod m → Bool,
        (((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) / (m : ℝ) - 1 / 2) ^ 2 := by
    calc (Bad.card : ℝ) * (1 / 16 : ℝ)
        = ∑ _x ∈ Bad, (1 / 16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Bad,
            (((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) / (m : ℝ) -
              1 / 2) ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hnot := (Finset.mem_filter.mp hx).2
          have hor : ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) < (m : ℝ) / 4 ∨
              3 * (m : ℝ) / 4 < ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) := by
            by_contra h; push Not at h; exact hnot h
          rcases hor with hlt | hgt
          · have h1 : ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) / (m : ℝ) <
                1 / 4 := by
              rw [div_lt_iff₀ hm_pos]; linarith
            nlinarith
          · have h1 : 3 / 4 <
                ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) / (m : ℝ) := by
              rw [lt_div_iff₀ hm_pos]; linarith
            nlinarith
      _ ≤ ∑ x : ZMod m → Bool,
            (((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) / (m : ℝ) - 1 / 2) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have h1 : (1 / (2 : ℝ) ^ m) * ((Bad.card : ℝ) * (1 / 16 : ℝ)) ≤ 1 / (2 * (m : ℝ)) :=
    (mul_le_mul_of_nonneg_left hmarkov (by positivity)).trans hsum_le
  have hr1 : (1 / (2 : ℝ) ^ m) * ((Bad.card : ℝ) * (1 / 16 : ℝ)) =
      ((Bad.card : ℝ) / (2 : ℝ) ^ m) / 16 := by ring
  have hr2 : 16 * (1 / (2 * (m : ℝ))) = 8 / (m : ℝ) := by ring
  linarith


end Papers.arxiv_2608_00741
