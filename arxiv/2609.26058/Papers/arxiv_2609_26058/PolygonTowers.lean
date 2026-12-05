module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.ReturnArithmetic
public import Papers.arxiv_2609_26058.SideAssignment
public import Papers.arxiv_2609_26058.CyclicNormalForm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Path Lifting and Polygon Tower Identities

This module formalizes the bridge between the cyclic interval normal form (`CyclicNormalForm`)
and arithmetic suspension towers (`ReturnArithmetic`) from Section 3.1 (`eq:towers`, `eq:path-lift`)
of *A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* `pow_mul_vertex_of_endpoint_path`, `liftedArg_add_of_endpoint_path`: vertex power and lifted
  real-argument increments along pure endpoint chains (`β = 0`).
* `pow_mul_vertex_of_return_path`, `liftedArg_lt_of_return_path`: return contact and strict
  interior-angle bracketing at the first positive weight (`0 < β`).
* `polygon_tower_identities`: full suspension tower bijection and integer argument identities for
  a consecutive record pair `ConsecutiveRecord N κ h h'`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_26058

/-! ### Path Lifting and Polygon Tower Identities (`eq:towers`, `eq:path-lift`) -/

/-- Endpoint path power identity: if every step `1 ≤ s ≤ t` lands at an endpoint (`β = 0`), then
`ζ' ^ t * poly a = poly (a + Fin.ofNat N (t * κ))`. -/
theorem pow_mul_vertex_of_endpoint_path {N : ℕ} [NeZero N] {ζ' : ℂ} {κ : ℕ}
    {poly : Polygon ℂ N} {β : Fin N → ℝ}
    (hcontacts : ∀ i : Fin N,
      ζ' * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i)
    (a : Fin N) (t : ℕ) (hzero : ∀ s : ℕ, 1 ≤ s → s ≤ t → β (a + Fin.ofNat N (s * κ)) = 0) :
    ζ' ^ t * poly a = poly (a + Fin.ofNat N (t * κ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := hcontacts (a + Fin.ofNat N ((t + 1) * κ))
    rw [hzero (t + 1) (by omega) le_rfl, zero_smul, zero_add, sub_zero, one_smul] at hstep
    have hsub : a + Fin.ofNat N ((t + 1) * κ) - Fin.ofNat N κ = a + Fin.ofNat N (t * κ) := by
      rw [Nat.succ_mul, ← finOfInt_natCast, Nat.cast_add, finOfInt_add, finOfInt_natCast,
        finOfInt_natCast]; abel
    rw [hsub] at hstep
    rw [pow_succ', mul_assoc, ih fun s hs1 hst ↦ hzero s hs1 (by omega), hstep]

/-- Integer lifted-argument identity along an endpoint path (`eq:path-lift`). -/
theorem liftedArg_add_of_endpoint_path {N : ℕ} [NeZero N] {κ : ℕ} {β : Fin N → ℝ} {θζ : ℝ}
    {Φ : ℤ → ℝ}
    (hΦ_eq : ∀ m : ℤ, Φ (m - (κ : ℤ)) + θζ = Φ m ↔ β (finOfInt N m) = 0)
    (a : ℤ) (t : ℕ)
    (hzero : ∀ s : ℕ, 1 ≤ s → s ≤ t → β (finOfInt N (a + (s : ℤ) * (κ : ℤ))) = 0) :
    Φ a + (t : ℝ) * θζ = Φ (a + (t : ℤ) * (κ : ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hm := (hΦ_eq (a + ((t + 1 : ℕ) : ℤ) * (κ : ℤ))).mpr (hzero (t + 1) (by omega) le_rfl)
    have hsub : a + ((t + 1 : ℕ) : ℤ) * (κ : ℤ) - (κ : ℤ) = a + (t : ℤ) * (κ : ℤ) := by
      push_cast; ring
    rw [hsub] at hm
    push_cast at hm ⊢; linarith [ih fun s hs1 hst ↦ hzero s hs1 (by omega)]

/-- Return-path vertex formula: if all intermediate steps `1 ≤ s < t` are endpoints (`β = 0`),
then `ζ' ^ t * poly a` equals the contact combination at `k = a + Fin.ofNat N (t * κ)`. -/
theorem pow_mul_vertex_of_return_path {N : ℕ} [NeZero N] {ζ' : ℂ} {κ : ℕ}
    {poly : Polygon ℂ N} {β : Fin N → ℝ}
    (hcontacts : ∀ i : Fin N,
      ζ' * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i)
    (a : Fin N) {t : ℕ} (ht : 1 ≤ t)
    (hzero : ∀ s : ℕ, 1 ≤ s → s < t → β (a + Fin.ofNat N (s * κ)) = 0) :
    let k := a + Fin.ofNat N (t * κ)
    ζ' ^ t * poly a = β k • poly (k - 1) + (1 - β k) • poly k := by
  obtain ⟨t₀, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hprev := pow_mul_vertex_of_endpoint_path hcontacts a t₀ fun s hs1 hst ↦
    hzero s hs1 (by omega)
  have hc := hcontacts (a + Fin.ofNat N ((t₀ + 1) * κ))
  have hsub : a + Fin.ofNat N ((t₀ + 1) * κ) - Fin.ofNat N κ = a + Fin.ofNat N (t₀ * κ) := by
    rw [Nat.succ_mul, ← finOfInt_natCast, Nat.cast_add, finOfInt_add, finOfInt_natCast,
      finOfInt_natCast]; abel
  rw [hsub] at hc; rw [pow_succ', mul_assoc, hprev, hc]

/-- Integer lifted-argument bracketing along a return path whose final step lands strictly inside
its assigned side (`0 < β`). -/
theorem liftedArg_lt_of_return_path {N : ℕ} [NeZero N] {κ : ℕ} {β : Fin N → ℝ} {θζ : ℝ}
    {Φ : ℤ → ℝ}
    (hΦ_bd : ∀ m : ℤ, Φ (m - 1) < Φ (m - (κ : ℤ)) + θζ ∧ Φ (m - (κ : ℤ)) + θζ ≤ Φ m)
    (hΦ_eq : ∀ m : ℤ, Φ (m - (κ : ℤ)) + θζ = Φ m ↔ β (finOfInt N m) = 0)
    (a : ℤ) {t : ℕ} (ht : 1 ≤ t)
    (hzero : ∀ s : ℕ, 1 ≤ s → s < t → β (finOfInt N (a + (s : ℤ) * (κ : ℤ))) = 0)
    (hpos : 0 < β (finOfInt N (a + (t : ℤ) * (κ : ℤ)))) :
    Φ (a + (t : ℤ) * (κ : ℤ) - 1) < Φ a + (t : ℝ) * θζ ∧
      Φ a + (t : ℝ) * θζ < Φ (a + (t : ℤ) * (κ : ℤ)) := by
  obtain ⟨t₀, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hprev := liftedArg_add_of_endpoint_path hΦ_eq a t₀ fun s hs1 hst ↦ hzero s hs1 (by omega)
  have hm_sub : a + ((t₀ + 1 : ℕ) : ℤ) * (κ : ℤ) - (κ : ℤ) = a + (t₀ : ℤ) * (κ : ℤ) := by
    push_cast; ring
  have hbd := hΦ_bd (a + ((t₀ + 1 : ℕ) : ℤ) * (κ : ℤ))
  have hne : Φ (a + (t₀ : ℤ) * (κ : ℤ)) + θζ ≠ Φ (a + ((t₀ + 1 : ℕ) : ℤ) * (κ : ℤ)) := by
    rw [← hm_sub]
    intro h; exact hpos.ne' ((hΦ_eq _).mp h)
  rw [hm_sub] at hbd
  have hsum_eq : Φ a + ((t₀ + 1 : ℕ) : ℝ) * θζ = Φ (a + (t₀ : ℤ) * (κ : ℤ)) + θζ := by
    push_cast; linarith
  exact ⟨by linarith [hbd.1], lt_of_le_of_ne (by linarith [hbd.2]) (fun h ↦ hne (hsum_eq ▸ h))⟩

/-- **Polygon tower identities** (`eq:tower-data`, `eq:towers`, `eq:path-lift`): for a consecutive
record `ConsecutiveRecord N κ h h'` with `recordDeficit N κ h = φ`, the suspension towers partition
all `N` vertex indices and realize the tower powers `ζ' ^ t v_j = v_{π(t,j)}`, return contacts
`ζ' ^ H_j v_j = c_{σ(j)}`, closing relations `ζ' ^ h v_φ = v_0` and `ζ' ^ q v_0 = c_Δ`, and their
unreduced integer lifted-argument counterparts. -/
theorem polygon_tower_identities {N : ℕ} [NeZero N] {ζ' : ℂ}
    {poly : Polygon ℂ N} {κ φ h h' : ℕ} {β : Fin N → ℝ} {θζ : ℝ} {Φ : ℤ → ℝ}
    (hκ1 : 1 ≤ κ) (hκN : κ < N) (hφ1 : 1 ≤ φ) (hφN : φ ≤ N)
    (hcons : ConsecutiveRecord N κ h h') (hdef : recordDeficit N κ h = φ)
    (hβ : ∀ i : Fin N, 0 ≤ β i ∧ β i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ' * poly (i - Fin.ofNat N κ) = β i • poly (i - 1) + (1 - β i) • poly i)
    (hΦ_bd : ∀ m : ℤ, Φ (m - 1) < Φ (m - (κ : ℤ)) + θζ ∧ Φ (m - (κ : ℤ)) + θζ ≤ Φ m)
    (hΦ_eq : ∀ m : ℤ, Φ (m - (κ : ℤ)) + θζ = Φ m ↔ β (finOfInt N m) = 0)
    (hβ_lt : φ < N → ∀ i : Fin N, 0 < β i ↔ 1 ≤ i.val ∧ i.val ≤ φ)
    (hβ_eq : φ = N → ∀ i : Fin N, 0 < β i) :
    let b := recordMultiplier N κ h; let b' := recordMultiplier N κ h'
    let ν' := recordDeficit N κ h'; let q := h' - h; let p := b' - b; let Δ := φ - ν'
    0 < Δ ∧ Δ < φ ∧ 0 < q ∧
    (q : ℤ) * (κ : ℤ) - (p : ℤ) * (N : ℤ) = (Δ : ℤ) ∧
    (h : ℤ) * (κ : ℤ) - (b : ℤ) * (N : ℤ) = -(φ : ℤ) ∧
    q * φ + h * Δ = N ∧ Nat.gcd Δ φ = Nat.gcd N κ ∧
    Function.Bijective (suspensionMap N κ φ Δ q h (by omega)) ∧
    (∀ j : Fin φ,
      let H := towerHeight φ Δ q h (j.1 + 1); let σ := returnPerm φ Δ (j.1 + 1)
      (∀ t : Fin H,
        ζ' ^ t.1 * poly (Fin.ofNat N (j.1 + 1)) =
          poly (suspensionMap N κ φ Δ q h (by omega) ⟨j, t⟩) ∧
        Φ ((j.1 + 1 : ℕ) : ℤ) + (t.1 : ℝ) * θζ =
          Φ (((j.1 + 1 : ℕ) : ℤ) + (t.1 : ℤ) * (κ : ℤ))) ∧
      0 < β (Fin.ofNat N σ) ∧
      ζ' ^ H * poly (Fin.ofNat N (j.1 + 1)) =
        β (Fin.ofNat N σ) • poly (Fin.ofNat N σ - 1) +
          (1 - β (Fin.ofNat N σ)) • poly (Fin.ofNat N σ) ∧
      Φ (((j.1 + 1 : ℕ) : ℤ) + (H : ℤ) * (κ : ℤ) - 1) <
        Φ ((j.1 + 1 : ℕ) : ℤ) + (H : ℝ) * θζ ∧
      Φ ((j.1 + 1 : ℕ) : ℤ) + (H : ℝ) * θζ <
        Φ (((j.1 + 1 : ℕ) : ℤ) + (H : ℤ) * (κ : ℤ))) ∧
    ζ' ^ h * poly (Fin.ofNat N φ) = poly 0 ∧
    Φ (φ : ℤ) + (h : ℝ) * θζ = Φ ((φ : ℤ) + (h : ℤ) * (κ : ℤ)) ∧
    0 < β (Fin.ofNat N Δ) ∧
    ζ' ^ q * poly 0 =
      β (Fin.ofNat N Δ) • poly (Fin.ofNat N Δ - 1) +
        (1 - β (Fin.ofNat N Δ)) • poly (Fin.ofNat N Δ) ∧
    Φ ((q : ℤ) * (κ : ℤ) - 1) < Φ 0 + (q : ℝ) * θζ ∧
    Φ 0 + (q : ℝ) * θζ < Φ ((q : ℤ) * (κ : ℤ)) := by
  have hN : 0 < N := by omega
  have hrb := record_basis hκ1 hκN hcons
  have htd := tower_data_of_consecutive_record hκ1 hκN hcons
  dsimp only at hrb htd
  rw [hdef] at hrb htd
  rcases hrb with ⟨_, hq_pos, hΔ_pos, hΔ_lt, _, _, _, _, hqφ, hgcd_rb, _⟩
  rcases htd with ⟨_, _, _, hΔφ, _, hq_lin, hh_lin, hqκ, hhκ, _, hgcd_td⟩
  set b := recordMultiplier N κ h; set b' := recordMultiplier N κ h'
  set ν' := recordDeficit N κ h'; set q := h' - h; set p := b' - b; set Δ := φ - ν'
  have hbij := suspensionMap_bijective_of_consecutiveRecord hκ1 hκN hcons
  dsimp only at hbij; rw [hdef] at hbij
  have hφ_lt_of_tower : 1 < q ∨ 0 < h → φ < N := fun hcase ↦ by
    rcases hcase with hq2 | hh1
    · have h2φ : 2 * φ ≤ q * φ := Nat.mul_le_mul_right φ hq2
      omega
    · have hhΔ : 1 ≤ h * Δ := Nat.mul_pos hh1 hΔ_pos
      have h1φ : φ ≤ q * φ := Nat.le_mul_of_pos_left φ hq_pos
      omega
  have hpos_Icc : ∀ m : ℕ, 1 ≤ m → m ≤ φ → 0 < β (Fin.ofNat N m) := fun m hm1 hmφ ↦ by
    by_cases hφ_lt : φ < N
    · rw [hβ_lt hφ_lt, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨hm1, hmφ⟩
    · exact hβ_eq (by omega) _
  have hzero_tower : ∀ (j : Fin φ) (s : ℕ), 1 ≤ s → s < towerHeight φ Δ q h (j.1 + 1) →
      β (Fin.ofNat N (j.1 + 1) + Fin.ofNat N (s * κ)) = 0 := by
    intro j s hs1 hsH
    have hφ_lt : φ < N := by
      by_contra hge
      have hq1 : q = 1 := by
        by_contra hne; exact hge (hφ_lt_of_tower (Or.inl (by omega)))
      have hh0 : h = 0 := by
        by_contra hne; exact hge (hφ_lt_of_tower (Or.inr (by omega)))
      have hH_le : towerHeight φ Δ q h (j.1 + 1) ≤ 1 := by
        rw [towerHeight_def]; split_ifs <;> omega
      omega
    have hnot_mem := suspension_firstReturn_not_mem hφ1 hΔ_pos hq_pos hΔφ hφN hqκ hhκ hqφ
      hgcd_td j hs1 hsH
    have hidx : Fin.ofNat N (j.1 + 1) + Fin.ofNat N (s * κ) =
        Fin.ofNat N (((j.1 + 1) + s * κ) % N) := by
      ext
      rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat, ← Nat.add_mod, Nat.mod_mod]
    rw [hidx]
    refine le_antisymm (not_lt.mp fun hlt ↦ hnot_mem ?_) (hβ _).1
    have := (hβ_lt hφ_lt _).mp hlt
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)] at this
    exact Finset.mem_Icc.mpr this
  refine ⟨hΔ_pos, hΔ_lt, hq_pos, hq_lin, hh_lin, hqφ, hgcd_rb, hbij, fun j ↦ ?_,
    ?_, ?_, hpos_Icc Δ hΔ_pos hΔφ, ?_, ?_⟩
  · set H := towerHeight φ Δ q h (j.1 + 1); set σ := returnPerm φ Δ (j.1 + 1)
    have hH_pos : 1 ≤ H := towerHeight_pos hq_pos
    have hσ_lo : 1 ≤ σ := one_le_returnPerm hΔφ (by omega)
    have hσ_hi : σ ≤ φ := returnPerm_le hΔφ j.2
    have hret_fin : Fin.ofNat N (j.1 + 1) + Fin.ofNat N (H * κ) = Fin.ofNat N σ := by
      rw [← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add]
      ext; simp only [finOfInt_val, Fin.val_ofNat, ← Int.natCast_add, ← Int.natCast_emod,
        Int.toNat_natCast]
      exact suspension_return_eq hqκ hhκ (j.1 + 1)
    have hzero_int : ∀ s : ℕ, 1 ≤ s → s < H →
        β (finOfInt N (((j.1 + 1 : ℕ) : ℤ) + (s : ℤ) * (κ : ℤ))) = 0 := fun s hs1 hsH ↦ by
      rw [finOfInt_add, finOfInt_natCast, ← Nat.cast_mul, finOfInt_natCast]
      exact hzero_tower j s hs1 hsH
    have hpos_ret : 0 < β (finOfInt N (((j.1 + 1 : ℕ) : ℤ) + (H : ℤ) * (κ : ℤ))) := by
      rw [finOfInt_add, finOfInt_natCast, ← Nat.cast_mul, finOfInt_natCast, hret_fin]
      exact hpos_Icc σ hσ_lo hσ_hi
    refine ⟨fun t ↦ ⟨?_, ?_⟩, hpos_Icc σ hσ_lo hσ_hi, ?_, ?_⟩
    · have hpow := pow_mul_vertex_of_endpoint_path hcontacts (Fin.ofNat N (j.1 + 1)) t.1
        fun s hs1 hst ↦ hzero_tower j s hs1 (lt_of_le_of_lt hst t.2)
      rw [hpow]; congr 1; ext; simp [Fin.val_add, suspensionMap_apply, Nat.add_mod]
    · exact liftedArg_add_of_endpoint_path hΦ_eq _ t.1 fun s hs1 hst ↦
        hzero_int s hs1 (lt_of_le_of_lt hst t.2)
    · have hpow := pow_mul_vertex_of_return_path hcontacts (Fin.ofNat N (j.1 + 1)) hH_pos
        fun s hs1 hsH ↦ hzero_tower j s hs1 hsH
      dsimp only at hpow; rwa [hret_fin] at hpow
    · exact liftedArg_lt_of_return_path hΦ_bd hΦ_eq _ hH_pos hzero_int hpos_ret
  · rcases Nat.eq_zero_or_pos h with rfl | hh_pos
    · have hb1 : b = 1 := recordMultiplier_zero N κ
      have hφN_eq : φ = N := by
        have hlin := hh_lin
        rw [Nat.cast_zero, zero_mul, zero_sub, hb1, Nat.cast_one, one_mul, neg_inj] at hlin
        exact_mod_cast hlin.symm
      have hN_fin : Fin.ofNat N N = 0 := by ext; simp
      rw [hφN_eq, pow_zero, one_mul, hN_fin]
    · have hφ_lt : φ < N := hφ_lt_of_tower (Or.inr hh_pos)
      let jφ : Fin φ := ⟨φ - 1, by omega⟩
      have hjφ_eq : jφ.1 + 1 = φ := Nat.sub_add_cancel hφ1
      have hHφ : towerHeight φ Δ q h (jφ.1 + 1) = q + h := by
        rw [hjφ_eq]; exact towerHeight_of_gt (by omega)
      have hzero_h : ∀ s : ℕ, 1 ≤ s → s ≤ h →
          β (Fin.ofNat N φ + Fin.ofNat N (s * κ)) = 0 := fun s hs1 hsh ↦ by
        simpa [hjφ_eq] using hzero_tower jφ s hs1 (by rw [hHφ]; omega)
      have hpow := pow_mul_vertex_of_endpoint_path hcontacts (Fin.ofNat N φ) h hzero_h
      have hstep0 : (φ + h * κ) % N = 0 := by
        simpa [hdef] using suspension_base_deficit_step_eq_zero hN hcons.2.1
      have hfin0 : Fin.ofNat N φ + Fin.ofNat N (h * κ) = 0 := by
        ext
        rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_zero, ← Nat.add_mod, hstep0]
      rwa [hfin0] at hpow
  · rcases Nat.eq_zero_or_pos h with rfl | hh_pos
    · simp
    · have hφ_lt : φ < N := hφ_lt_of_tower (Or.inr hh_pos)
      let jφ : Fin φ := ⟨φ - 1, by omega⟩
      have hjφ_eq : jφ.1 + 1 = φ := Nat.sub_add_cancel hφ1
      have hHφ : towerHeight φ Δ q h (jφ.1 + 1) = q + h := by
        rw [hjφ_eq]; exact towerHeight_of_gt (by omega)
      exact liftedArg_add_of_endpoint_path hΦ_eq (φ : ℤ) h fun s hs1 hsh ↦ by
        rw [finOfInt_add, finOfInt_natCast, ← Nat.cast_mul, finOfInt_natCast]
        simpa [hjφ_eq] using hzero_tower jφ s hs1 (by rw [hHφ]; omega)
  · have hzero_q : ∀ s : ℕ, 1 ≤ s → s < q → β (0 + Fin.ofNat N (s * κ)) = 0 := fun s hs1 hsq ↦ by
      have hφ_lt : φ < N := hφ_lt_of_tower (Or.inl (by omega))
      let jφ : Fin φ := ⟨φ - 1, by omega⟩
      have hjφ_eq : jφ.1 + 1 = φ := Nat.sub_add_cancel hφ1
      have hHφ : towerHeight φ Δ q h (jφ.1 + 1) = q + h := by
        rw [hjφ_eq]; exact towerHeight_of_gt (by omega)
      have hz := hzero_tower jφ (h + s) (by omega) (by rw [hHφ]; omega)
      have hstep0 : (φ + h * κ) % N = 0 := by
        simpa [hdef] using suspension_base_deficit_step_eq_zero hN hcons.2.1
      have heq_fin : Fin.ofNat N (jφ.1 + 1) + Fin.ofNat N ((h + s) * κ) =
          0 + Fin.ofNat N (s * κ) := by
        rw [hjφ_eq, zero_add, ← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add]
        ext; simp only [finOfInt_val, Fin.val_ofNat, ← Int.natCast_add, ← Int.natCast_emod,
          Int.toNat_natCast]
        rw [add_mul, ← add_assoc, Nat.add_mod (φ + h * κ), hstep0, zero_add, Nat.mod_mod]
      rwa [← heq_fin]
    have hret_Δ : 0 + Fin.ofNat N (q * κ) = Fin.ofNat N Δ := by
      rw [zero_add]
      ext; simp only [Fin.val_ofNat]
      have hq_mod : (q * κ) % N = Δ := by
        rw [← Int.ofNat_inj, Int.natCast_emod]
        have heqZ : ((q * κ : ℕ) : ℤ) = (Δ : ℤ) + (p : ℤ) * (N : ℤ) := by
          push_cast; linarith [hq_lin]
        rw [heqZ, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg Δ) (Int.ofNat_lt.mpr (by omega))]
      rw [hq_mod, Nat.mod_eq_of_lt (by omega)]
    have hpow := pow_mul_vertex_of_return_path hcontacts 0 hq_pos hzero_q
    dsimp only at hpow; rwa [hret_Δ] at hpow
  · have hzero_q_int : ∀ s : ℕ, 1 ≤ s → s < q →
        β (finOfInt N (0 + (s : ℤ) * (κ : ℤ))) = 0 := fun s hs1 hsq ↦ by
      have hφ_lt : φ < N := hφ_lt_of_tower (Or.inl (by omega))
      let jφ : Fin φ := ⟨φ - 1, by omega⟩
      have hjφ_eq : jφ.1 + 1 = φ := Nat.sub_add_cancel hφ1
      have hHφ : towerHeight φ Δ q h (jφ.1 + 1) = q + h := by
        rw [hjφ_eq]; exact towerHeight_of_gt (by omega)
      have hz := hzero_tower jφ (h + s) (by omega) (by rw [hHφ]; omega)
      have hstep0 : (φ + h * κ) % N = 0 := by
        simpa [hdef] using suspension_base_deficit_step_eq_zero hN hcons.2.1
      have heq_fin : Fin.ofNat N (jφ.1 + 1) + Fin.ofNat N ((h + s) * κ) =
          finOfInt N (0 + (s : ℤ) * (κ : ℤ)) := by
        rw [zero_add, ← Nat.cast_mul, finOfInt_natCast, hjφ_eq, ← finOfInt_natCast,
          ← finOfInt_natCast, ← finOfInt_add]
        ext; simp only [finOfInt_val, Fin.val_ofNat, ← Int.natCast_add, ← Int.natCast_emod,
          Int.toNat_natCast]
        rw [add_mul, ← add_assoc, Nat.add_mod (φ + h * κ), hstep0, zero_add, Nat.mod_mod]
      rwa [← heq_fin]
    have hpos_ret : 0 < β (finOfInt N (0 + (q : ℤ) * (κ : ℤ))) := by
      have hfin_Δ : finOfInt N (0 + (q : ℤ) * (κ : ℤ)) = Fin.ofNat N Δ := by
        rw [zero_add, ← Nat.cast_mul, finOfInt_natCast]
        ext; simp only [Fin.val_ofNat]
        have hq_mod : (q * κ) % N = Δ := by
          rw [← Int.ofNat_inj, Int.natCast_emod]
          have heqZ : ((q * κ : ℕ) : ℤ) = (Δ : ℤ) + (p : ℤ) * (N : ℤ) := by
            push_cast; linarith [hq_lin]
          rw [heqZ, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (Int.natCast_nonneg Δ) (Int.ofNat_lt.mpr (by omega))]
        rw [hq_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hfin_Δ]; exact hpos_Icc Δ hΔ_pos hΔφ
    simpa only [zero_add] using
      liftedArg_lt_of_return_path hΦ_bd hΦ_eq 0 hq_pos hzero_q_int hpos_ret

end Papers.arxiv_2609_26058
