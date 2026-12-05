module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import Papers.arxiv_2603_24708.Defs

/-!
# Return-Map, Defect-Itinerary, and Splice-Graph Tools

This module formalizes the four combinatorial and dynamical tools used to establish single-cycle
behavior for return maps in SangHyun Park's paper *"Hamilton decompositions of the directed 3-torus:
a return-map and odometer view"* (`arXiv:2603.24708`), under standard Lean axioms:

1. **Clock-and-carry criterion (`skewProduct`)**:
   the skew-product map `(i, k) ↦ (i + α k, k + d)` on `(ZMod m)²`, its explicit bijection inverse,
   its `m`-th iterate `(i + ∑ α, k)`, its exact orbit minimal period `m² / gcd (∑ α).val m`, and
   its single-cycle characterization `Nat.Coprime (∑ α).val m`.
2. **First-return counting (`IsFirstReturnTime`, `isSingleCycle_of_firstReturn`)**:
   the first-return time predicate for arbitrary maps on finite sets, uniqueness and existence
   helpers, the bridge `firstReturn_bijective_and_eq` to `Equiv.Perm.firstReturn`, and the counting
   criterion showing that if the induced first-return map on a transversal `L` is a single cycle
   and the return times sum to `Fintype.card X`, then `F` itself is a single cycle.
3. **Defect-itinerary reduction (`L_lane`, `ValidItinerarySeg`, `IsDefectItinerary`)**:
   unique block factorization of every excursion between consecutive returns to the lane
   transversal `L_lane m = {z | z.2 = 0}` into generic bulk runs and isolated defect steps, together
   with the exact lane-shift formula `defectItinerary_return_eq`.
4. **Splice graph criterion (`spliceGraph_bijective`, `spliceGraph_cycle_blocks`,
   `spliceGraph_orbitCount_eq`, `spliceGraph_isSingleCycle_iff`)**:
   reduction of the cycle structure, orbit count, and single-cycle property of a successor map on a
   finite block-partitioned set to the induced splice permutation `π` on block labels.

## Main declarations

- `Papers.arxiv_2603_24708.skewProduct`, `skewProduct_bijective`, `skewProduct_iterate`,
  `skewProduct_iterate_m`, `skewProduct_minimalPeriod`, `skewProduct_isSingleCycle_iff`
- `Papers.arxiv_2603_24708.IsFirstReturnTime`, `exists_firstReturnAt`,
  `isSingleCycle_of_firstReturn`, `isSingleCycle_of_firstReturn_equiv`,
  `isSingleCycle_of_firstReturn_lane`, `firstReturn_bijective_and_eq`
- `Papers.arxiv_2603_24708.L_lane`, `laneEquiv`, `ValidItinerarySeg`, `IsDefectItinerary`,
  `existsUnique_defectItinerary`, `defectItinerary_return_eq`, `defectItinerary_snd_eq`
- `Papers.arxiv_2603_24708.spliceGraph_bijective`, `spliceGraph_cycle_blocks`,
  `spliceGraph_cycle_blocks_permCycleList`, `isDirectedCycle_functional_getElem`,
  `spliceGraph_orbitCount_eq`, `spliceGraph_isSingleCycle_iff`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Lemma `\label{lem:skew-product}`: `skewProduct`, `skewProduct_bijective`,
    `skewProduct_iterate`, `skewProduct_iterate_m`, `skewProduct_minimalPeriod`,
    `skewProduct_isSingleCycle_iff`.
  - Lemma `\label{lem:counting}`: `IsFirstReturnTime`, `exists_firstReturnAt`,
    `isSingleCycle_of_firstReturn`, `isSingleCycle_of_firstReturn_equiv`,
    `isSingleCycle_of_firstReturn_lane`, `firstReturn_bijective_and_eq`.
  - Lemma `\label{lem:routeE-itinerary}`: `L_lane`, `laneEquiv`, `ValidItinerarySeg`,
    `IsDefectItinerary`, `existsUnique_defectItinerary`, `defectItinerary_return_eq`,
    `defectItinerary_snd_eq`.
  - Lemma `\label{lem:splice-graph}`: `spliceGraph_bijective`, `spliceGraph_cycle_blocks`,
    `spliceGraph_cycle_blocks_permCycleList`, `isDirectedCycle_functional_getElem`,
    `spliceGraph_orbitCount_eq`, `spliceGraph_isSingleCycle_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Clock-and-Carry Criterion -/

section SkewProduct

/-- The skew-product map `(i, k) ↦ (i + α k, k + d)` on `ZMod m × ZMod m` with clock step `d`
and carry profile `α`. -/
def skewProduct {m : ℕ} (d : ZMod m) (α : ZMod m → ZMod m)
    (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (z.1 + α z.2, z.2 + d)

/-- Definitional unfolding of `skewProduct`. -/
lemma skewProduct_def {m : ℕ} (d : ZMod m) (α : ZMod m → ZMod m) (z : ZMod m × ZMod m) :
    skewProduct d α z = (z.1 + α z.2, z.2 + d) := rfl

/-- First coordinate of `skewProduct`. -/
@[simp, grind =] theorem skewProduct_fst {m : ℕ} (d : ZMod m) (α : ZMod m → ZMod m)
    (z : ZMod m × ZMod m) : (skewProduct d α z).1 = z.1 + α z.2 := rfl

/-- Second coordinate of `skewProduct`. -/
@[simp, grind =] theorem skewProduct_snd {m : ℕ} (d : ZMod m) (α : ZMod m → ZMod m)
    (z : ZMod m × ZMod m) : (skewProduct d α z).2 = z.2 + d := rfl

/-- For any clock step `d : ZMod m`, the skew-product map `skewProduct d α` is bijective with
explicit inverse `(i, k) ↦ (i - α (k - d), k - d)`. -/
theorem skewProduct_bijective {m : ℕ} (d : ZMod m) (α : ZMod m → ZMod m) :
    Function.Bijective (skewProduct d α) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ (z.1 - α (z.2 - d), z.2 - d), fun z ↦ ?_, fun z ↦ ?_⟩
  · ext <;> simp [skewProduct]
  · ext <;> simp [skewProduct]

/-- Explicit `r`-step iterate formula for `skewProduct d α`. -/
theorem skewProduct_iterate {m : ℕ} (d : ZMod m) (α : ZMod m → ZMod m) (r : ℕ)
    (z : ZMod m × ZMod m) :
    ((skewProduct d α)^[r]) z =
      (z.1 + ∑ s ∈ Finset.range r, α (z.2 + (s : ZMod m) * d), z.2 + (r : ZMod m) * d) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, skewProduct_def, Finset.sum_range_succ, Nat.cast_succ]
    exact Prod.ext (by ring) (by ring)

private lemma zmod_mul_unit_bijective {m : ℕ} [NeZero m] {d : ZMod m} (hd : IsUnit d)
    (k : ZMod m) : Function.Bijective (fun s : Fin m ↦ k + (s.val : ZMod m) * d) := by
  obtain ⟨u, rfl⟩ := hd
  have hinj : Function.Injective (fun s : Fin m ↦ k + (s.val : ZMod m) * (u : ZMod m)) := by
    intro s₁ s₂ hEq
    have hmul : (s₁.val : ZMod m) * (u : ZMod m) = (s₂.val : ZMod m) * (u : ZMod m) :=
      add_left_cancel hEq
    have hcast : (s₁.val : ZMod m) = (s₂.val : ZMod m) := by
      have h := congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) hmul
      simpa [mul_assoc, ← Units.val_mul] using h
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt s₁.isLt,
      Nat.mod_eq_of_lt s₂.isLt] at hval
    exact Fin.ext hval
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩

/-- After `m` steps with unit clock step `d`, `skewProduct d α` fixes the clock coordinate and
adds the total carry `∑ t : ZMod m, α t` to the first coordinate. -/
theorem skewProduct_iterate_m {m : ℕ} [NeZero m] {d : ZMod m} (hd : IsUnit d)
    (α : ZMod m → ZMod m) (z : ZMod m × ZMod m) :
    ((skewProduct d α)^[m]) z = (z.1 + ∑ t : ZMod m, α t, z.2) := by
  rw [skewProduct_iterate]
  have hsum : ∑ s ∈ Finset.range m, α (z.2 + (s : ZMod m) * d) = ∑ t : ZMod m, α t := by
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ α (z.2 + (s : ZMod m) * d))]
    exact Fintype.sum_bijective _ (zmod_mul_unit_bijective hd z.2) _ _ fun _ ↦ rfl
  rw [hsum, ZMod.natCast_self, zero_mul, add_zero]

private lemma skewProduct_iterate_mul_m {m : ℕ} [NeZero m] {d : ZMod m} (hd : IsUnit d)
    (α : ZMod m → ZMod m) (c : ℕ) (z : ZMod m × ZMod m) :
    ((skewProduct d α)^[m * c]) z = (z.1 + (c : ZMod m) * (∑ t : ZMod m, α t), z.2) := by
  rw [Function.iterate_mul]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Function.iterate_succ_apply', ih, skewProduct_iterate_m hd, Nat.cast_succ]
    exact Prod.ext (by ring) rfl

private lemma dvd_of_skewProduct_iterate_eq {m : ℕ} {d : ZMod m} (hd : IsUnit d)
    (α : ZMod m → ZMod m) {n : ℕ} {z : ZMod m × ZMod m}
    (hfix : ((skewProduct d α)^[n]) z = z) : m ∣ n := by
  obtain ⟨u, rfl⟩ := hd
  have hsnd : z.2 + (n : ZMod m) * (u : ZMod m) = z.2 := by
    have h := congrArg Prod.snd hfix
    rwa [skewProduct_iterate] at h
  have hmul : (n : ZMod m) * (u : ZMod m) = 0 :=
    add_left_cancel (hsnd.trans (add_zero z.2).symm)
  have hzero : (n : ZMod m) = 0 := by
    have h := congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) hmul
    simpa [mul_assoc, ← Units.val_mul] using h
  exact (ZMod.natCast_eq_zero_iff n m).mp hzero

/-- Every point of `ZMod m × ZMod m` has minimal period `m ^ 2 / Nat.gcd (∑ t, α t).val m`
under `skewProduct d α` when `m ≠ 0` and `IsUnit d`. -/
theorem skewProduct_minimalPeriod {m : ℕ} [NeZero m] {d : ZMod m} (hd : IsUnit d)
    (α : ZMod m → ZMod m) (z : ZMod m × ZMod m) :
    Function.minimalPeriod (skewProduct d α) z =
      m ^ 2 / Nat.gcd (∑ t : ZMod m, α t).val m := by
  set Δ : ZMod m := ∑ t : ZMod m, α t
  set g : ℕ := Nat.gcd Δ.val m
  set q : ℕ := m / g
  set p : ℕ := m ^ 2 / g
  have hm_pos : 0 < m := NeZero.pos m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right Δ.val m
  have hg_dvd_val : g ∣ Δ.val := Nat.gcd_dvd_left Δ.val m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Δ.val hm_pos
  have hp_eq : p = m * q := by rw [show p = m * m / g by simp [p, sq], Nat.mul_div_assoc m hg_dvd_m]
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm_pos hg_dvd_m) hg_pos
  have hp_pos : 0 < p := hp_eq ▸ mul_pos hm_pos hq_pos
  have hp_fix : ((skewProduct d α)^[p]) z = z := by
    rw [hp_eq, skewProduct_iterate_mul_m hd]
    have hdiv : m ∣ q * Δ.val := by
      refine ⟨Δ.val / g, ?_⟩
      calc
        q * Δ.val = q * (g * (Δ.val / g)) := by rw [Nat.mul_div_cancel' hg_dvd_val]
        _ = (q * g) * (Δ.val / g) := by ring
        _ = m * (Δ.val / g) := by rw [Nat.div_mul_cancel hg_dvd_m]
    have hzero : (q : ZMod m) * Δ = 0 := by
      rw [← ZMod.natCast_zmod_val Δ, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact hdiv
    rw [hzero, add_zero]
  have hp_min : ∀ n : ℕ, 0 < n → ((skewProduct d α)^[n]) z = z → p ≤ n := by
    intro n hn_pos hn_fix
    obtain ⟨c, rfl⟩ := dvd_of_skewProduct_iterate_eq hd α hn_fix
    rw [skewProduct_iterate_mul_m hd] at hn_fix
    have hfst : z.1 + (c : ZMod m) * Δ = z.1 := congrArg Prod.fst hn_fix
    have hzero : (c : ZMod m) * Δ = 0 := add_left_cancel (hfst.trans (add_zero z.1).symm)
    have hdvd_m : m ∣ c * Δ.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hzero
    have hdvd_prod : g * q ∣ g * (c * (Δ.val / g)) := by
      rw [Nat.mul_div_cancel' hg_dvd_m]
      calc
        m ∣ c * Δ.val := hdvd_m
        _ = c * (g * (Δ.val / g)) := by rw [Nat.mul_div_cancel' hg_dvd_val]
        _ = g * (c * (Δ.val / g)) := by ring
    have hq_dvd_prod : q ∣ c * (Δ.val / g) := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_prod
    have hcop : Nat.Coprime q (Δ.val / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hq_dvd_c : q ∣ c := hcop.dvd_of_dvd_mul_right hq_dvd_prod
    exact Nat.le_of_dvd hn_pos (hp_eq ▸ mul_dvd_mul_left m hq_dvd_c)
  have hper_pt : z ∈ Function.periodicPts (skewProduct d α) := ⟨p, hp_pos, hp_fix⟩
  have hper_pos : 0 < Function.minimalPeriod (skewProduct d α) z :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper_pt
  exact le_antisymm
    (Nat.le_of_dvd hp_pos (Function.IsPeriodicPt.minimalPeriod_dvd hp_fix))
    (hp_min _ hper_pos Function.iterate_minimalPeriod)

/-- Clock-and-carry criterion: for `m ≠ 0` and unit clock step `d : ZMod m`, `skewProduct d α`
is a single `m²`-cycle if and only if the total carry `∑ t : ZMod m, α t` is coprime to `m`. -/
theorem skewProduct_isSingleCycle_iff {m : ℕ} [NeZero m] {d : ZMod m} (hd : IsUnit d)
    (α : ZMod m → ZMod m) :
    IsSingleCycle (skewProduct d α) ↔ Nat.Coprime (∑ t : ZMod m, α t).val m := by
  set F := skewProduct d α
  set Δ : ZMod m := ∑ t : ZMod m, α t
  set g : ℕ := Nat.gcd Δ.val m
  have hm_pos : 0 < m := NeZero.pos m
  have hm2_pos : 0 < m ^ 2 := pow_pos hm_pos 2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Δ.val hm_pos
  have hcard : Fintype.card (ZMod m × ZMod m) = m ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  constructor
  · intro hcyc
    let z₀ : ZMod m × ZMod m := (0, 0)
    set p : ℕ := Function.minimalPeriod F z₀
    have hp_eq : p = m ^ 2 / g := skewProduct_minimalPeriod hd α z₀
    have hp_pos : 0 < p := by
      have hg_dvd : g ∣ m := Nat.gcd_dvd_right Δ.val m
      have hg_le : g ≤ m ^ 2 := (Nat.le_of_dvd hm_pos hg_dvd).trans (Nat.le_self_pow (by decide) m)
      rw [hp_eq]
      exact Nat.div_pos hg_le hg_pos
    have hp_mod : ∀ k : ℕ, (F^[k]) z₀ = (F^[k % p]) z₀ := by
      intro k
      have hdiv : p * (k / p) + k % p = k := Nat.div_add_mod k p
      have hfix : (F^[p]) z₀ = z₀ := Function.iterate_minimalPeriod
      have hmul : (F^[p * (k / p)]) z₀ = z₀ := by
        rw [Function.iterate_mul]
        exact Function.IsFixedPt.iterate hfix (k / p)
      calc
        (F^[k]) z₀ = (F^[k % p + p * (k / p)]) z₀ := by rw [add_comm, hdiv]
        _ = (F^[k % p]) ((F^[p * (k / p)]) z₀) :=
          Function.iterate_add_apply F (k % p) (p * (k / p)) z₀
        _ = (F^[k % p]) z₀ := by rw [hmul]
    let S := (Finset.range p).image (fun r ↦ (F^[r]) z₀)
    have hSuniv : (Finset.univ : Finset (ZMod m × ZMod m)) ⊆ S := by
      intro y _
      obtain ⟨k, hk⟩ := hcyc.exists_iterate_eq z₀ y
      exact Finset.mem_image.mpr ⟨k % p, Finset.mem_range.mpr (Nat.mod_lt k hp_pos),
        (hp_mod k).symm.trans hk⟩
    have hm2_le : m ^ 2 ≤ p := by
      calc
        m ^ 2 = Fintype.card (ZMod m × ZMod m) := hcard.symm
        _ = (Finset.univ : Finset (ZMod m × ZMod m)).card := (Finset.card_univ).symm
        _ ≤ S.card := Finset.card_le_card hSuniv
        _ ≤ (Finset.range p).card := Finset.card_image_le
        _ = p := Finset.card_range p
    rw [hp_eq] at hm2_le
    change g = 1
    by_contra hne
    have hgt : 1 < g := by omega
    exact absurd hm2_le (not_le_of_gt (Nat.div_lt_self hm2_pos hgt))
  · intro hcop
    let z₀ : ZMod m × ZMod m := (0, 0)
    have hper : Function.minimalPeriod F z₀ = m ^ 2 := by
      rw [skewProduct_minimalPeriod hd α z₀, hcop.gcd_eq_one, Nat.div_one]
    let S := (Finset.range (m ^ 2)).image (fun k ↦ (F^[k]) z₀)
    have hScard : S.card = Fintype.card (ZMod m × ZMod m) := by
      rw [hcard, Finset.card_image_of_injOn, Finset.card_range]
      intro r₁ hr₁ r₂ hr₂ hEq
      rw [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
      rw [← hper] at hr₁ hr₂
      exact Function.iterate_injOn_Iio_minimalPeriod hr₁ hr₂ hEq
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hScard
    refine isSingleCycle_of_forall_exists_iterate fun x y ↦ ?_
    have hxS : x ∈ S := hSuniv ▸ Finset.mem_univ x
    have hyS : y ∈ S := hSuniv ▸ Finset.mem_univ y
    obtain ⟨kx, hkx, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨ky, hky, rfl⟩ := Finset.mem_image.mp hyS
    rw [Finset.mem_range] at hkx hky
    refine ⟨m ^ 2 - kx + ky, ?_⟩
    rw [← Function.iterate_add_apply, show m ^ 2 - kx + ky + kx = ky + m ^ 2 by omega,
      Function.iterate_add_apply, ← hper, Function.iterate_minimalPeriod]

end SkewProduct

/-! ### 2. First-Return Counting -/

section FirstReturnCounting

/-- `r` is the first return time of `x` to `L` under forward iteration of `F : X → X`. -/
def IsFirstReturnTime {X : Type*} (F : X → X) (L : Set X) (x : X) (r : ℕ) : Prop :=
  0 < r ∧ (F^[r]) x ∈ L ∧ ∀ k, 0 < k → k < r → (F^[k]) x ∉ L

/-- Definitional unfolding of `IsFirstReturnTime`. -/
lemma isFirstReturnTime_def {X : Type*} (F : X → X) (L : Set X) (x : X) (r : ℕ) :
    IsFirstReturnTime F L x r =
      (0 < r ∧ (F^[r]) x ∈ L ∧ ∀ k, 0 < k → k < r → (F^[k]) x ∉ L) := rfl

/-- Characterization of `IsFirstReturnTime`. -/
@[simp, grind =] theorem isFirstReturnTime_iff {X : Type*} {F : X → X} {L : Set X} {x : X}
    {r : ℕ} :
    IsFirstReturnTime F L x r ↔
      0 < r ∧ (F^[r]) x ∈ L ∧ ∀ k, 0 < k → k < r → (F^[k]) x ∉ L := .rfl

/-- Any first return time is strictly positive. -/
lemma IsFirstReturnTime.pos {X : Type*} {F : X → X} {L : Set X} {x : X} {r : ℕ}
    (h : IsFirstReturnTime F L x r) : 0 < r := h.1

/-- At a first return time `r`, the iterate `(F^[r]) x` belongs to `L`. -/
lemma IsFirstReturnTime.iterate_mem {X : Type*} {F : X → X} {L : Set X} {x : X} {r : ℕ}
    (h : IsFirstReturnTime F L x r) : (F^[r]) x ∈ L := h.2.1

/-- Strictly intermediate positive iterates `0 < k < r` avoid `L`. -/
lemma IsFirstReturnTime.not_mem_of_lt {X : Type*} {F : X → X} {L : Set X} {x : X} {r k : ℕ}
    (h : IsFirstReturnTime F L x r) (hk₀ : 0 < k) (hk : k < r) : (F^[k]) x ∉ L :=
  h.2.2 k hk₀ hk

/-- Uniqueness of the first return time. -/
theorem IsFirstReturnTime.unique {X : Type*} {F : X → X} {L : Set X} {x : X} {r₁ r₂ : ℕ}
    (h₁ : IsFirstReturnTime F L x r₁) (h₂ : IsFirstReturnTime F L x r₂) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (h₂.not_mem_of_lt h₁.pos hlt h₁.iterate_mem).elim
  · rfl
  · exact (h₁.not_mem_of_lt h₂.pos hgt h₂.iterate_mem).elim

/-- Existence of a first return time whenever some positive iterate lands in `L`. -/
theorem exists_firstReturnAt {X : Type*} {F : X → X} {L : Set X} {x : X}
    (h : ∃ n : ℕ, 0 < n ∧ (F^[n]) x ∈ L) :
    ∃ r : ℕ, IsFirstReturnTime F L x r := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun k hk₀ hk ↦ ?_⟩
  exact fun hmem ↦ Nat.find_min h hk ⟨hk₀, hmem⟩

/-- For a bijective map `F`, `IsFirstReturnTime F L x r` agrees with
`Equiv.Perm.IsFirstReturnTime (Equiv.ofBijective F hF) L x r`. -/
theorem isFirstReturnTime_iff_perm {X : Type*} {F : X → X} (hF : Function.Bijective F)
    (L : Set X) (x : X) (r : ℕ) :
    IsFirstReturnTime F L x r ↔
      Equiv.Perm.IsFirstReturnTime (Equiv.ofBijective F hF) L x r := by
  simp only [IsFirstReturnTime, Equiv.Perm.isFirstReturnTime_iff, Equiv.Perm.coe_pow]
  rfl

/-- For a bijective map `F` on a finite type `X`, any `x ∈ L` admits a first return time to `L`. -/
theorem exists_firstReturn_of_bijective {X : Type*} [Finite X] {F : X → X}
    (hF : Function.Bijective F) {L : Set X} {x : X} (hx : x ∈ L) :
    ∃ r : ℕ, IsFirstReturnTime F L x r := by
  let σ : Equiv.Perm X := Equiv.ofBijective F hF
  obtain ⟨n, hn, hpow⟩ := σ.exists_pos_pow_apply_prop (· ∈ L) ⟨x, hx⟩
  rw [Equiv.Perm.coe_pow] at hpow
  exact exists_firstReturnAt ⟨n, hn, hpow⟩

/-- Bridge connecting an explicit first-return pair `(ρ, T)` for a bijective finite map `F` to
`Equiv.Perm.firstReturn` and `Equiv.Perm.firstReturnTime`: `T` is bijective and coincides with
`(Equiv.ofBijective F hF).firstReturn (· ∈ L)` while `ρ` coincides with `.firstReturnTime`. -/
theorem firstReturn_bijective_and_eq {X : Type*} [Finite X] {F : X → X}
    (hF : Function.Bijective F) {L : Set X} [DecidablePred (· ∈ L)]
    {ρ : L → ℕ} (hρ : ∀ x : L, IsFirstReturnTime F L x.1 (ρ x))
    {T : L → L} (hT : ∀ x : L, (T x).1 = (F^[ρ x]) x.1) :
    Function.Bijective T ∧
      ∀ x : L, T x = Equiv.Perm.firstReturn (Equiv.ofBijective F hF) (· ∈ L) x ∧
        ρ x = Equiv.Perm.firstReturnTime (Equiv.ofBijective F hF) (· ∈ L) x := by
  let σ : Equiv.Perm X := Equiv.ofBijective F hF
  have hρ_eq : ∀ x : L, ρ x = σ.firstReturnTime (· ∈ L) x := fun x ↦
    ((σ.firstReturnTime_eq_iff_isFirstReturnTime (· ∈ L) x).mpr
      ((isFirstReturnTime_iff_perm hF L x.1 (ρ x)).mp (hρ x))).symm
  have hT_eq : ∀ x : L, T x = σ.firstReturn (· ∈ L) x := fun x ↦ by
    apply Subtype.ext
    rw [hT x, Equiv.Perm.coe_firstReturn_apply, ← hρ_eq x, Equiv.Perm.coe_pow]
    rfl
  have hT_fun : T = ⇑(σ.firstReturn (· ∈ L)) := funext hT_eq
  refine ⟨hT_fun ▸ (σ.firstReturn (· ∈ L)).bijective, fun x ↦ ⟨hT_eq x, hρ_eq x⟩⟩

private lemma exists_interval_of_lt_sum {s : ℕ → ℕ} (hs0 : s 0 = 0)
    (n : ℕ) {k : ℕ} (hk : k < s n) : ∃ r < n, s r ≤ k ∧ k < s (r + 1) := by
  induction n with
  | zero => rw [hs0] at hk; omega
  | succ n ih =>
    by_cases hkn : k < s n
    · obtain ⟨r, hr, hle, hlt⟩ := ih hkn
      exact ⟨r, Nat.lt_succ_of_lt hr, hle, hlt⟩
    · push Not at hkn
      exact ⟨n, Nat.lt_succ_self n, hkn, hk⟩

/-- First-return counting lemma: if `F : X → X` on a finite type `X` induces a first-return map
`T : L → L` with return times `ρ : L → ℕ` such that `T` is a single cycle on `L` and
`∑ x : L, ρ x = Fintype.card X`, then `F` is a single cycle on `X`. -/
theorem isSingleCycle_of_firstReturn {X : Type*} [Fintype X] {F : X → X} {L : Set X} [Fintype L]
    (ρ : L → ℕ) (hρ : ∀ x : L, IsFirstReturnTime F L x.1 (ρ x))
    (T : L → L) (hT : ∀ x : L, (T x).1 = (F^[ρ x]) x.1)
    (hTcyc : IsSingleCycle T) (hsum : ∑ x : L, ρ x = Fintype.card X) :
    IsSingleCycle F := by
  classical
  by_cases hLempty : IsEmpty L
  · have hcard0 : Fintype.card X = 0 := by simp [hsum.symm]
    have : IsEmpty X := Fintype.card_eq_zero_iff.mp hcard0
    exact ⟨⟨fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩, fun x ↦ isEmptyElim x⟩
  · rw [not_isEmpty_iff] at hLempty
    let x₀ : L := Classical.arbitrary L
    let n : ℕ := Fintype.card L
    have hn_pos : 0 < n := Fintype.card_pos
    let σT : Equiv.Perm L := Equiv.ofBijective T hTcyc.bijective
    have hper_n : Function.minimalPeriod T x₀ = n := by
      have hcard_orb : Fintype.card (σT.orbitSet x₀) = Fintype.card L :=
        Fintype.card_congr
          ⟨fun y ↦ y.1, fun y ↦ ⟨y, hTcyc.sameCycle x₀ y⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hmin := Equiv.Perm.card_orbitSet_eq_minimalPeriod σT x₀
      change Fintype.card (σT.orbitSet x₀) = Function.minimalPeriod T x₀ at hmin
      omega
    have hTn : (T^[n]) x₀ = x₀ := by
      rw [← hper_n]
      exact Function.iterate_minimalPeriod
    have hTinj : Set.InjOn (fun r ↦ (T^[r]) x₀) (Finset.range n) := by
      intro r₁ hr₁ r₂ hr₂ hEq
      rw [Finset.coe_range, Set.mem_Iio, ← hper_n] at hr₁ hr₂
      exact Function.iterate_injOn_Iio_minimalPeriod hr₁ hr₂ hEq
    have hTimg : (Finset.range n).image (fun r ↦ (T^[r]) x₀) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hTinj, Finset.card_range]
    let s : ℕ → ℕ := Nat.rec 0 (fun r acc ↦ acc + ρ ((T^[r]) x₀))
    have hs0 : s 0 = 0 := rfl
    have hssucc : ∀ r, s (r + 1) = s r + ρ ((T^[r]) x₀) := fun _ ↦ rfl
    have hs_sum : ∀ r, s r = ∑ i ∈ Finset.range r, ρ ((T^[i]) x₀) := by
      intro r
      induction r with
      | zero => simp [hs0]
      | succ r ih => rw [hssucc, ih, Finset.sum_range_succ]
    have hsn : s n = Fintype.card X := by
      rw [hs_sum, ← Finset.sum_image (fun r₁ hr₁ r₂ hr₂ hEq ↦ hTinj hr₁ hr₂ hEq), hTimg]
      exact hsum
    have hFs : ∀ r, (F^[s r]) x₀.1 = ((T^[r]) x₀).1 := by
      intro r
      induction r with
      | zero => simp [hs0]
      | succ r ih =>
        rw [hssucc, add_comm, Function.iterate_add_apply, ih, ← hT ((T^[r]) x₀),
          Function.iterate_succ_apply']
    have hFN : (F^[Fintype.card X]) x₀.1 = x₀.1 := by
      rw [← hsn, hFs, hTn]
    have hFinj : Set.InjOn (fun k ↦ (F^[k]) x₀.1) (Finset.range (Fintype.card X)) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      dsimp only at hEq
      rw [Finset.coe_range, Set.mem_Iio, ← hsn] at hk₁ hk₂
      obtain ⟨r₁, hr₁, hle₁, hlt₁⟩ := exists_interval_of_lt_sum hs0 n hk₁
      obtain ⟨r₂, hr₂, hle₂, hlt₂⟩ := exists_interval_of_lt_sum hs0 n hk₂
      have hs₁ : s (r₁ + 1) = s r₁ + ρ ((T^[r₁]) x₀) := hssucc r₁
      have hs₂ : s (r₂ + 1) = s r₂ + ρ ((T^[r₂]) x₀) := hssucc r₂
      let j₁ := k₁ - s r₁
      let j₂ := k₂ - s r₂
      have hj₁_lt : j₁ < ρ ((T^[r₁]) x₀) := by omega
      have hj₂_lt : j₂ < ρ ((T^[r₂]) x₀) := by omega
      have hk₁_eq : k₁ = s r₁ + j₁ := by omega
      have hk₂_eq : k₂ = s r₂ + j₂ := by omega
      have hfirst : ∀ r j, j < ρ ((T^[r]) x₀) →
          IsFirstReturnTime F L ((F^[s r + j]) x₀.1) (ρ ((T^[r]) x₀) - j) ∧
            (F^[ρ ((T^[r]) x₀) - j]) ((F^[s r + j]) x₀.1) = ((T^[r + 1]) x₀).1 := by
        intro r j hj
        have hstep : ∀ t, (F^[t]) ((F^[s r + j]) x₀.1) = (F^[t + j]) ((T^[r]) x₀).1 := by
          intro t
          rw [← Function.iterate_add_apply, add_comm (s r) j, ← add_assoc,
            Function.iterate_add_apply, hFs r]
        refine ⟨⟨by omega, ?_, fun t ht₀ ht ↦ ?_⟩, ?_⟩
        · rw [hstep, Nat.sub_add_cancel hj.le]
          exact (hρ _).iterate_mem
        · rw [hstep]
          exact (hρ _).not_mem_of_lt (by omega) (by omega)
        · rw [hstep, Nat.sub_add_cancel hj.le, ← hT, Function.iterate_succ_apply']
      obtain ⟨hret₁, heq₁⟩ := hfirst r₁ j₁ hj₁_lt
      obtain ⟨hret₂, heq₂⟩ := hfirst r₂ j₂ hj₂_lt
      rw [← hk₁_eq] at hret₁ heq₁
      rw [← hk₂_eq, ← hEq] at hret₂ heq₂
      have hδ : ρ ((T^[r₁]) x₀) - j₁ = ρ ((T^[r₂]) x₀) - j₂ := hret₁.unique hret₂
      have hTnext : (T^[r₁ + 1]) x₀ = (T^[r₂ + 1]) x₀ := by
        apply Subtype.ext
        rw [← heq₁, ← heq₂, hδ]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hTnext
      have hTr : (T^[r₁]) x₀ = (T^[r₂]) x₀ := hTcyc.bijective.injective hTnext
      have hr : r₁ = r₂ := hTinj (Finset.mem_range.mpr hr₁) (Finset.mem_range.mpr hr₂) hTr
      subst hr
      have hj : j₁ = j₂ := by omega
      omega
    have hFimg : (Finset.range (Fintype.card X)).image (fun k ↦ (F^[k]) x₀.1) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hFinj, Finset.card_range]
    refine isSingleCycle_of_forall_exists_iterate fun x y ↦ ?_
    have hx : x ∈ (Finset.range (Fintype.card X)).image (fun k ↦ (F^[k]) x₀.1) :=
      hFimg ▸ Finset.mem_univ x
    have hy : y ∈ (Finset.range (Fintype.card X)).image (fun k ↦ (F^[k]) x₀.1) :=
      hFimg ▸ Finset.mem_univ y
    obtain ⟨kx, hkx, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ky, hky, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hkx hky
    refine ⟨Fintype.card X - kx + ky, ?_⟩
    rw [← Function.iterate_add_apply,
      show Fintype.card X - kx + ky + kx = ky + Fintype.card X by omega,
      Function.iterate_add_apply, hFN]

/-- Equivalence-transported version of `isSingleCycle_of_firstReturn`: if `e : ι ≃ L`
parametrizes the transversal `L`, `(ρ, T)` on `ι` track the first-return time and map on `L`,
`T` is a single cycle, and `∑ u : ι, ρ u = Fintype.card X`, then `F` is a single cycle. -/
theorem isSingleCycle_of_firstReturn_equiv {X ι : Type*} [Fintype X] [Fintype ι]
    {F : X → X} {L : Set X} (e : ι ≃ L)
    (ρ : ι → ℕ) (hρ : ∀ u : ι, IsFirstReturnTime F L (e u).1 (ρ u))
    (T : ι → ι) (hT : ∀ u : ι, (F^[ρ u]) (e u).1 = (e (T u)).1)
    (hTcyc : IsSingleCycle T) (hsum : ∑ u : ι, ρ u = Fintype.card X) :
    IsSingleCycle F := by
  let _ : Fintype L := Fintype.ofEquiv ι e
  refine isSingleCycle_of_firstReturn (fun x ↦ ρ (e.symm x)) (fun x ↦ ?_)
    (fun x ↦ e (T (e.symm x))) (fun x ↦ ?_) ((isSingleCycle_conj_iff e T).mpr hTcyc) ?_
  · have hx := hρ (e.symm x)
    rwa [e.apply_symm_apply] at hx
  · have hx := hT (e.symm x)
    rw [e.apply_symm_apply] at hx
    exact hx.symm
  · rw [← hsum]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

end FirstReturnCounting

/-! ### 3. Defect-Itinerary Reduction -/

section DefectItinerary

/-- The lane transversal `L = {(u, 0) | u ∈ ZMod m}` on `ZMod m × ZMod m`. -/
def L_lane (m : ℕ) : Set (ZMod m × ZMod m) :=
  {z | z.2 = 0}

/-- Definitional unfolding of `L_lane`. -/
lemma L_lane_def (m : ℕ) : L_lane m = {z | z.2 = 0} := rfl

/-- Membership characterization for `L_lane`. -/
@[simp, grind =] theorem mem_L_lane_iff {m : ℕ} {z : ZMod m × ZMod m} :
    z ∈ L_lane m ↔ z.2 = 0 := .rfl

/-- Canonical equivalence `ZMod m ≃ L_lane m` via `u ↦ (u, 0)`. -/
def laneEquiv (m : ℕ) : ZMod m ≃ L_lane m where
  toFun u := ⟨(u, 0), rfl⟩
  invFun z := z.1.1
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl z.2.symm)

/-- Forward evaluation of `laneEquiv`. -/
@[simp, grind =] theorem laneEquiv_apply (m : ℕ) (u : ZMod m) :
    ((laneEquiv m u : L_lane m) : ZMod m × ZMod m) = (u, 0) := rfl

/-- Specialization of `isSingleCycle_of_firstReturn` to `L_lane m`: if `ρ : ZMod m → ℕ` and
`T : ZMod m → ZMod m` give the first-return time and lane map on `L_lane m`, `T` is a single
cycle on `ZMod m`, and `∑ u : ZMod m, ρ u = m ^ 2`, then `F` is a single cycle. -/
theorem isSingleCycle_of_firstReturn_lane {m : ℕ} [NeZero m]
    {F : (ZMod m × ZMod m) → (ZMod m × ZMod m)}
    (ρ : ZMod m → ℕ) (hρ : ∀ u : ZMod m, IsFirstReturnTime F (L_lane m) (u, 0) (ρ u))
    (T : ZMod m → ZMod m) (hT : ∀ u : ZMod m, (F^[ρ u]) (u, 0) = (T u, 0))
    (hTcyc : IsSingleCycle T) (hsum : ∑ u : ZMod m, ρ u = m ^ 2) :
    IsSingleCycle F :=
  isSingleCycle_of_firstReturn_equiv (laneEquiv m) ρ hρ T hT hTcyc
    (by rw [Fintype.card_prod, ZMod.card, ← sq]; exact hsum)

/-- Recursive validity of an itinerary segment `(a₀, steps)` starting at `z : X`: the initial
`a₀` steps avoid all defect sets `E b`, and each pair `(α, a)` in `steps` hits `E α` and then
avoids all `E b` for the next `a` steps. -/
def ValidItinerarySeg {X ι : Type*} (F : X → X) (E : ι → Set X) (z : X) :
    ℕ → List (ι × ℕ) → Prop
  | a₀, [] => ∀ k < a₀, ∀ b, (F^[k]) z ∉ E b
  | a₀, (α, a) :: rest =>
      (∀ k < a₀, ∀ b, (F^[k]) z ∉ E b) ∧ (F^[a₀]) z ∈ E α ∧
        ValidItinerarySeg F E ((F^[a₀ + 1]) z) a rest

/-- Characterization of `ValidItinerarySeg` on the empty step list. -/
@[simp, grind =] theorem validItinerarySeg_nil {X ι : Type*} (F : X → X) (E : ι → Set X)
    (z : X) (a₀ : ℕ) :
    ValidItinerarySeg F E z a₀ [] ↔ ∀ k < a₀, ∀ b, (F^[k]) z ∉ E b := .rfl

/-- Characterization of `ValidItinerarySeg` on a non-empty step list. -/
@[simp, grind =] theorem validItinerarySeg_cons {X ι : Type*} (F : X → X) (E : ι → Set X)
    (z : X) (a₀ : ℕ) (α : ι) (a : ℕ) (rest : List (ι × ℕ)) :
    ValidItinerarySeg F E z a₀ ((α, a) :: rest) ↔
      (∀ k < a₀, ∀ b, (F^[k]) z ∉ E b) ∧ (F^[a₀]) z ∈ E α ∧
        ValidItinerarySeg F E ((F^[a₀ + 1]) z) a rest := .rfl

/-- Predicate stating that `(a₀, steps)` is a valid defect-itinerary factorization of the first
return excursion of `(u, 0)` to `L_lane m` under `F`. -/
def IsDefectItinerary {ι : Type*} (m : ℕ) (E : ι → Set (ZMod m × ZMod m))
    (F : (ZMod m × ZMod m) → (ZMod m × ZMod m)) (u : ZMod m) (a₀ : ℕ)
    (steps : List (ι × ℕ)) : Prop :=
  IsFirstReturnTime F (L_lane m) (u, 0) (a₀ + (steps.map (fun p ↦ 1 + p.2)).sum) ∧
    ValidItinerarySeg F E (u, 0) a₀ steps

/-- Definitional unfolding of `IsDefectItinerary`. -/
lemma isDefectItinerary_def {ι : Type*} (m : ℕ) (E : ι → Set (ZMod m × ZMod m))
    (F : (ZMod m × ZMod m) → (ZMod m × ZMod m)) (u : ZMod m) (a₀ : ℕ)
    (steps : List (ι × ℕ)) :
    IsDefectItinerary m E F u a₀ steps =
      (IsFirstReturnTime F (L_lane m) (u, 0) (a₀ + (steps.map (fun p ↦ 1 + p.2)).sum) ∧
        ValidItinerarySeg F E (u, 0) a₀ steps) := rfl

/-- Characterization of `IsDefectItinerary`. -/
@[simp, grind =] theorem isDefectItinerary_iff {ι : Type*} {m : ℕ}
    {E : ι → Set (ZMod m × ZMod m)} {F : (ZMod m × ZMod m) → (ZMod m × ZMod m)}
    {u : ZMod m} {a₀ : ℕ} {steps : List (ι × ℕ)} :
    IsDefectItinerary m E F u a₀ steps ↔
      IsFirstReturnTime F (L_lane m) (u, 0) (a₀ + (steps.map (fun p ↦ 1 + p.2)).sum) ∧
        ValidItinerarySeg F E (u, 0) a₀ steps := .rfl

private lemma exists_validItinerarySeg_of_nat {X ι : Type*} (F : X → X) (E : ι → Set X) :
    ∀ (n : ℕ) (z : X),
      ∃ a₀ : ℕ, ∃ steps : List (ι × ℕ),
        ValidItinerarySeg F E z a₀ steps ∧ a₀ + (steps.map (fun p ↦ 1 + p.2)).sum = n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z
    by_cases hnone : ∀ k < n, ∀ b, (F^[k]) z ∉ E b
    · exact ⟨n, [], hnone, by simp⟩
    · have hex : ∃ k : ℕ, k < n ∧ ∃ b, (F^[k]) z ∈ E b := by
        push Not at hnone
        exact hnone
      let a₀ := Nat.find hex
      have ha₀_spec := Nat.find_spec hex
      have ha₀_lt : a₀ < n := ha₀_spec.1
      obtain ⟨α, hα⟩ := ha₀_spec.2
      have hbefore : ∀ k < a₀, ∀ b, (F^[k]) z ∉ E b := by
        intro k hk b hmem
        exact Nat.find_min hex hk ⟨hk.trans ha₀_lt, b, hmem⟩
      obtain ⟨a₁, rest, hseg, hlen⟩ :=
        ih (n - (a₀ + 1)) (by omega) ((F^[a₀ + 1]) z)
      refine ⟨a₀, (α, a₁) :: rest, ⟨hbefore, hα, hseg⟩, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega

private lemma validItinerarySeg_unique {X ι : Type*} {F : X → X} {E : ι → Set X}
    (hdisj : Pairwise (fun a b ↦ Disjoint (E a) (E b))) :
    ∀ {steps₁ steps₂ : List (ι × ℕ)} {z : X} {a₁ a₂ : ℕ},
      ValidItinerarySeg F E z a₁ steps₁ →
      ValidItinerarySeg F E z a₂ steps₂ →
      a₁ + (steps₁.map (fun p ↦ 1 + p.2)).sum =
        a₂ + (steps₂.map (fun p ↦ 1 + p.2)).sum →
      a₁ = a₂ ∧ steps₁ = steps₂ := by
  intro steps₁
  induction steps₁ with
  | nil =>
    intro steps₂ z a₁ a₂ h₁ h₂ hlen
    cases steps₂ with
    | nil =>
      simp only [List.map_nil, List.sum_nil, add_zero] at hlen
      exact ⟨hlen, rfl⟩
    | cons p₂ rest₂ =>
      rcases p₂ with ⟨α₂, b₂⟩
      simp only [List.map_nil, List.sum_nil, add_zero, List.map_cons, List.sum_cons] at hlen
      rw [validItinerarySeg_nil] at h₁
      rw [validItinerarySeg_cons] at h₂
      exact absurd h₂.2.1 (h₁ a₂ (by omega) α₂)
  | cons p₁ rest₁ ih =>
    intro steps₂ z a₁ a₂ h₁ h₂ hlen
    rcases p₁ with ⟨α₁, b₁⟩
    cases steps₂ with
    | nil =>
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero] at hlen
      rw [validItinerarySeg_cons] at h₁
      rw [validItinerarySeg_nil] at h₂
      exact absurd h₁.2.1 (h₂ a₁ (by omega) α₁)
    | cons p₂ rest₂ =>
      rcases p₂ with ⟨α₂, b₂⟩
      rw [validItinerarySeg_cons] at h₁ h₂
      have ha : a₁ = a₂ := by
        rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
        · exact absurd h₁.2.1 (h₂.1 a₁ hlt α₁)
        · rfl
        · exact absurd h₂.2.1 (h₁.1 a₂ hgt α₂)
      subst ha
      have hα : α₁ = α₂ := by
        by_contra hne
        exact (hdisj hne).notMem_of_mem_left h₁.2.1 h₂.2.1
      subst hα
      simp only [List.map_cons, List.sum_cons] at hlen
      obtain ⟨hb, hrest⟩ := ih h₁.2.2 h₂.2.2 (by omega)
      subst hb hrest
      exact ⟨rfl, rfl⟩

/-- Existence and uniqueness of the defect-itinerary factorization for any starting lane `(u, 0)`
that admits a first return to `L_lane m`. -/
theorem existsUnique_defectItinerary {m : ℕ} {ι : Type*}
    {E : ι → Set (ZMod m × ZMod m)}
    (hdisj : Pairwise (fun a b ↦ Disjoint (E a) (E b)))
    {F : (ZMod m × ZMod m) → (ZMod m × ZMod m)} {u : ZMod m}
    (hret : ∃ r : ℕ, IsFirstReturnTime F (L_lane m) (u, 0) r) :
    ∃! p : ℕ × List (ι × ℕ), IsDefectItinerary m E F u p.1 p.2 := by
  obtain ⟨r, hr⟩ := hret
  obtain ⟨a₀, steps, hseg, hlen⟩ := exists_validItinerarySeg_of_nat F E r (u, 0)
  refine ⟨(a₀, steps), ⟨hlen.symm ▸ hr, hseg⟩, ?_⟩
  rintro ⟨a₁, steps₁⟩ ⟨hr₁, hseg₁⟩
  have hlen₁ : a₁ + (steps₁.map (fun p ↦ 1 + p.2)).sum =
      a₀ + (steps.map (fun p ↦ 1 + p.2)).sum :=
    hr₁.unique (hlen.symm ▸ hr)
  obtain ⟨ha, hs⟩ := validItinerarySeg_unique hdisj hseg₁ hseg hlen₁
  exact Prod.ext ha hs

private lemma iterate_bulk_eq {m : ℕ} {ι : Type*} {E : ι → Set (ZMod m × ZMod m)}
    {F : (ZMod m × ZMod m) → (ZMod m × ZMod m)}
    (hG : ∀ z, (∀ a, z ∉ E a) → F z = (z.1, z.2 + 1)) :
    ∀ (k : ℕ) (z : ZMod m × ZMod m),
      (∀ j < k, ∀ b, (F^[j]) z ∉ E b) → (F^[k]) z = (z.1, z.2 + (k : ZMod m)) := by
  intro k
  induction k with
  | zero =>
    intro z _
    simp
  | succ k ih =>
    intro z hz
    have hprev : (F^[k]) z = (z.1, z.2 + (k : ZMod m)) :=
      ih z fun j hj b ↦ hz j (Nat.lt_succ_of_lt hj) b
    rw [Function.iterate_succ_apply', hG _ (hz k (Nat.lt_succ_self k)), hprev, Nat.cast_succ]
    exact Prod.ext rfl (by ring)

private lemma validItinerarySeg_iterate_eq {m : ℕ} {ι : Type*}
    {E : ι → Set (ZMod m × ZMod m)} (Δ τ : ι → ZMod m)
    {F : (ZMod m × ZMod m) → (ZMod m × ZMod m)}
    (hG : ∀ z, (∀ a, z ∉ E a) → F z = (z.1, z.2 + 1))
    (hD : ∀ a z, z ∈ E a → F z = (z.1 + Δ a, z.2 + τ a)) :
    ∀ {steps : List (ι × ℕ)} {a₀ : ℕ} {z : ZMod m × ZMod m},
      ValidItinerarySeg F E z a₀ steps →
      (F^[a₀ + (steps.map (fun p ↦ 1 + p.2)).sum]) z =
        (z.1 + (steps.map (fun p ↦ Δ p.1)).sum,
         z.2 + (a₀ : ZMod m) + (steps.map (fun p ↦ τ p.1 + (p.2 : ZMod m))).sum) := by
  intro steps
  induction steps with
  | nil =>
    intro a₀ z hseg
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact iterate_bulk_eq hG a₀ z hseg
  | cons p rest ih =>
    rcases p with ⟨α, a⟩
    intro a₀ z hseg
    rw [validItinerarySeg_cons] at hseg
    have hbulk : (F^[a₀]) z = (z.1, z.2 + (a₀ : ZMod m)) := iterate_bulk_eq hG a₀ z hseg.1
    have hdef : (F^[a₀ + 1]) z = (z.1 + Δ α, z.2 + (a₀ : ZMod m) + τ α) := by
      rw [Function.iterate_succ_apply', hD α _ hseg.2.1, hbulk]
    have hsum_len : a₀ + ((⟨α, a⟩ :: rest).map (fun q ↦ 1 + q.2)).sum =
        (a + (rest.map (fun q ↦ 1 + q.2)).sum) + (a₀ + 1) := by
      simp only [List.map_cons, List.sum_cons]
      omega
    rw [hsum_len, Function.iterate_add_apply, ih hseg.2.2, hdef]
    simp only [List.map_cons, List.sum_cons]
    exact Prod.ext (by ring) (by ring)

/-- Evaluating a defect itinerary `(a₀, steps)` at its return length
`ρ = a₀ + (steps.map (fun p ↦ 1 + p.2)).sum` yields the first return to `L_lane m` at
`(u + (steps.map (fun p ↦ Δ p.1)).sum, 0)`. -/
theorem defectItinerary_return_eq {m : ℕ} {ι : Type*}
    {E : ι → Set (ZMod m × ZMod m)} (Δ τ : ι → ZMod m)
    {F : (ZMod m × ZMod m) → (ZMod m × ZMod m)}
    (hG : ∀ z, (∀ a, z ∉ E a) → F z = (z.1, z.2 + 1))
    (hD : ∀ a z, z ∈ E a → F z = (z.1 + Δ a, z.2 + τ a))
    {u : ZMod m} {a₀ : ℕ} {steps : List (ι × ℕ)}
    (hit : IsDefectItinerary m E F u a₀ steps) :
    IsFirstReturnTime F (L_lane m) (u, 0) (a₀ + (steps.map (fun p ↦ 1 + p.2)).sum) ∧
      (F^[a₀ + (steps.map (fun p ↦ 1 + p.2)).sum]) (u, 0) =
        (u + (steps.map (fun p ↦ Δ p.1)).sum, 0) := by
  refine ⟨hit.1, ?_⟩
  have hcoord := validItinerarySeg_iterate_eq Δ τ hG hD hit.2
  have hsnd : ((F^[a₀ + (steps.map (fun p ↦ 1 + p.2)).sum]) (u, 0)).2 = 0 := hit.1.iterate_mem
  exact Prod.ext (by simpa using congrArg Prod.fst hcoord) hsnd

/-- Companion vertical-coordinate equation for a valid defect itinerary:
`(a₀ : ZMod m) + (steps.map (fun p ↦ τ p.1 + (p.2 : ZMod m))).sum = 0`. -/
theorem defectItinerary_snd_eq {m : ℕ} {ι : Type*}
    {E : ι → Set (ZMod m × ZMod m)} (Δ τ : ι → ZMod m)
    {F : (ZMod m × ZMod m) → (ZMod m × ZMod m)}
    (hG : ∀ z, (∀ a, z ∉ E a) → F z = (z.1, z.2 + 1))
    (hD : ∀ a z, z ∈ E a → F z = (z.1 + Δ a, z.2 + τ a))
    {u : ZMod m} {a₀ : ℕ} {steps : List (ι × ℕ)}
    (hit : IsDefectItinerary m E F u a₀ steps) :
    (a₀ : ZMod m) + (steps.map (fun p ↦ τ p.1 + (p.2 : ZMod m))).sum = 0 := by
  have hcoord := validItinerarySeg_iterate_eq Δ τ hG hD hit.2
  have hsnd : ((F^[a₀ + (steps.map (fun p ↦ 1 + p.2)).sum]) (u, 0)).2 = 0 := hit.1.iterate_mem
  have h1 := congrArg Prod.snd hcoord
  rw [hsnd] at h1
  simpa using h1.symm

end DefectItinerary

/-! ### 4. Splice Graph Lemma -/

section SpliceGraph

private lemma exists_unique_block_index {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hdisj : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)))
    (hcov : ∀ x : X, ∃ j, x ∈ F j) (x : X) :
    ∃! j : Fin r, x ∈ F j := by
  obtain ⟨j, hj⟩ := hcov x
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  exact hdisj hne hj' hj

private lemma block_getElem_inj {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hnodup : ∀ j, (F j).Nodup)
    (hdisj : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)))
    {j₁ j₂ : Fin r} {s₁ s₂ : ℕ} (hs₁ : s₁ < (F j₁).length) (hs₂ : s₂ < (F j₂).length)
    (hEq : (F j₁)[s₁]'hs₁ = (F j₂)[s₂]'hs₂) :
    j₁ = j₂ ∧ s₁ = s₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    exact hdisj hne (List.getElem_mem hs₁) (hEq ▸ List.getElem_mem hs₂)
  subst hj
  exact ⟨rfl, (List.Nodup.getElem_inj_iff (hnodup j₁)).mp hEq⟩

/-- Splice graph bijectivity: a successor map `T : X → X` advancing within a pairwise disjoint,
duplicate-free, nonempty block partition `F : Fin r → List X` covering `X` and jumping from block
ends via a permutation `π : Equiv.Perm (Fin r)` is bijective. -/
theorem spliceGraph_bijective {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) (hnodup : ∀ j, (F j).Nodup)
    (hdisj : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)))
    (hcov : ∀ x : X, ∃ j, x ∈ F j) {T : X → X} {π : Equiv.Perm (Fin r)}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hjump : ∀ j : Fin r, T ((F j).getLast (hne j)) = (F (π j)).head (hne (π j))) :
    Function.Bijective T := by
  have hT_eq : ∀ (j : Fin r) (s : ℕ) (hs : s < (F j).length),
      ∃ j' : Fin r, ∃ t : ℕ, ∃ ht : t < (F j').length,
        T ((F j)[s]'hs) = (F j')[t]'ht ∧
          ((s + 1 < (F j).length ∧ j' = j ∧ t = s + 1) ∨
            (s + 1 = (F j).length ∧ j' = π j ∧ t = 0)) := by
    intro j s hs
    by_cases hslt : s + 1 < (F j).length
    · exact ⟨j, s + 1, hslt, hstep j s hslt, .inl ⟨hslt, rfl, rfl⟩⟩
    · have hseq : s + 1 = (F j).length := by omega
      have hlast : (F j)[s]'hs = (F j).getLast (hne j) := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hpos : 0 < (F (π j)).length := List.length_pos_iff.mpr (hne (π j))
      refine ⟨π j, 0, hpos, ?_, .inr ⟨hseq, rfl, rfl⟩⟩
      rw [hlast, hjump j, List.head_eq_getElem_zero]
  refine ⟨fun x₁ x₂ hEq ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨j₁, hx₁⟩ := hcov x₁
    obtain ⟨j₂, hx₂⟩ := hcov x₂
    obtain ⟨s₁, hs₁, rfl⟩ := List.mem_iff_getElem.mp hx₁
    obtain ⟨s₂, hs₂, rfl⟩ := List.mem_iff_getElem.mp hx₂
    obtain ⟨j₁', t₁, ht₁, hT₁, hcase₁⟩ := hT_eq j₁ s₁ hs₁
    obtain ⟨j₂', t₂, ht₂, hT₂, hcase₂⟩ := hT_eq j₂ s₂ hs₂
    rw [hT₁, hT₂] at hEq
    obtain ⟨hj', ht⟩ := block_getElem_inj hnodup hdisj ht₁ ht₂ hEq
    subst hj'
    rcases hcase₁ with ⟨_, rfl, rfl⟩ | ⟨hseq₁, hπ₁, rfl⟩ <;>
      rcases hcase₂ with ⟨_, hj₂, h₂⟩ | ⟨hseq₂, hπ₂, h₂⟩
    · have hs : s₁ = s₂ := by omega
      subst hj₂ hs
      rfl
    · omega
    · omega
    · have hj : j₁ = j₂ := π.injective (hπ₁.symm.trans hπ₂)
      subst hj
      have hs : s₁ = s₂ := by omega
      subst hs
      rfl
  · obtain ⟨j, hy⟩ := hcov y
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hy
    cases s with
    | zero =>
      refine ⟨(F (π⁻¹ j)).getLast (hne (π⁻¹ j)), ?_⟩
      rw [hjump (π⁻¹ j)]
      simp [List.head_eq_getElem_zero]
    | succ s =>
      exact ⟨(F j)[s]'(by omega), hstep j s hs⟩

private lemma block_isChain_succ {X : Type*} {r : ℕ} {F : Fin r → List X} {T : X → X}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs) (j : Fin r) :
    (F j).IsChain (fun x y ↦ y = T x) := by
  rw [List.isChain_iff_getElem]
  intro s hs
  exact (hstep j s hs).symm

private lemma flatten_map_ne_nil {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) {C : List (Fin r)} (hC : C ≠ []) :
    (C.map F).flatten ≠ [] := by
  cases C with
  | nil => exact absurd rfl hC
  | cons j rest =>
    simp only [List.map_cons, List.flatten_cons]
    intro hemp
    exact hne j (List.append_eq_nil_iff.mp hemp).1

private lemma flatten_map_head {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) {C : List (Fin r)} (hC : C ≠ []) :
    ((C.map F).flatten).head (flatten_map_ne_nil hne hC) =
      (F (C.head hC)).head (hne (C.head hC)) := by
  cases C with
  | nil => exact absurd rfl hC
  | cons j rest =>
    simp only [List.map_cons, List.flatten_cons, List.head_cons]
    exact List.head_append_of_ne_nil (hne j)

private lemma flatten_map_getLast {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) {C : List (Fin r)} (hC : C ≠ []) :
    ((C.map F).flatten).getLast (flatten_map_ne_nil hne hC) =
      (F (C.getLast hC)).getLast (hne (C.getLast hC)) := by
  induction C with
  | nil => exact absurd rfl hC
  | cons j rest ih =>
    cases rest with
    | nil => simp
    | cons j₂ rest₂ =>
      have hne_tail : j₂ :: rest₂ ≠ [] := List.cons_ne_nil _ _
      change (F j ++ ((j₂ :: rest₂).map F).flatten).getLast _ =
        (F ((j :: j₂ :: rest₂).getLast hC)).getLast (hne ((j :: j₂ :: rest₂).getLast hC))
      rw [List.getLast_append_of_ne_nil _ (flatten_map_ne_nil hne hne_tail)]
      simpa [List.getLast_cons hne_tail] using ih hne_tail

private lemma flatten_map_isChain {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) {T : X → X} {π : Equiv.Perm (Fin r)}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hjump : ∀ j : Fin r, T ((F j).getLast (hne j)) = (F (π j)).head (hne (π j)))
    {C : List (Fin r)} (hC : C.IsChain (fun j₁ j₂ ↦ j₂ = π j₁)) :
    ((C.map F).flatten).IsChain (fun x y ↦ y = T x) := by
  induction C with
  | nil => simp
  | cons j₁ rest ih =>
    cases rest with
    | nil =>
      simpa using block_isChain_succ hstep j₁
    | cons j₂ rest₂ =>
      have hchain_split := List.isChain_cons_cons.mp hC
      have ih' := ih hchain_split.2
      change (F j₁ ++ ((j₂ :: rest₂).map F).flatten).IsChain (fun x y ↦ y = T x)
      rw [List.isChain_append]
      refine ⟨block_isChain_succ hstep j₁, ih', fun x hx y hy ↦ ?_⟩
      have hx' : x = (F j₁).getLast (hne j₁) := by
        rw [List.getLast?_eq_some_getLast (hne j₁)] at hx
        exact (Option.some.inj hx).symm
      have hy' : y = (F j₂).head (hne j₂) := by
        have hne_tail : ((j₂ :: rest₂).map F).flatten ≠ [] :=
          flatten_map_ne_nil hne (List.cons_ne_nil _ _)
        rw [List.head?_eq_some_head hne_tail,
          flatten_map_head hne (List.cons_ne_nil j₂ rest₂)] at hy
        exact (Option.some.inj hy).symm
      rw [hx', hy', hchain_split.1, hjump j₁]

/-- Block-concatenation lemma: if `C : List (Fin r)` is a directed cycle of `π`, then the
concatenated list `(C.map F).flatten` is a directed cycle of `T`. -/
theorem spliceGraph_cycle_blocks {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) (hnodup : ∀ j, (F j).Nodup)
    (hdisj : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)))
    {T : X → X} {π : Equiv.Perm (Fin r)}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hjump : ∀ j : Fin r, T ((F j).getLast (hne j)) = (F (π j)).head (hne (π j)))
    {C : List (Fin r)}
    (hC : (⟨fun j₁ j₂ ↦ j₂ = π j₁⟩ : Digraph (Fin r)).IsDirectedCycle C) :
    (⟨fun x y ↦ y = T x⟩ : Digraph X).IsDirectedCycle ((C.map F).flatten) := by
  refine ⟨flatten_map_ne_nil hne hC.ne_nil, ?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    refine ⟨fun P hP ↦ ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hP
      exact hnodup j
    · rw [List.pairwise_map]
      exact hC.nodup.imp fun hne_j ↦ hdisj hne_j
  · exact flatten_map_isChain hne hstep hjump hC.isChain
  · change ((C.map F).flatten).head (flatten_map_ne_nil hne hC.ne_nil) =
      T (((C.map F).flatten).getLast (flatten_map_ne_nil hne hC.ne_nil))
    rw [flatten_map_head hne hC.ne_nil, flatten_map_getLast hne hC.ne_nil]
    have hclose : C.head hC.ne_nil = π (C.getLast hC.ne_nil) := hC.adj_getLast_head
    rw [hclose, hjump (C.getLast hC.ne_nil)]

/-- Specialization of `spliceGraph_cycle_blocks` to the canonical cycle list
`Digraph.permCycleList π j₀` of a block index `j₀ : Fin r`. -/
theorem spliceGraph_cycle_blocks_permCycleList {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) (hnodup : ∀ j, (F j).Nodup)
    (hdisj : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)))
    {T : X → X} {π : Equiv.Perm (Fin r)}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hjump : ∀ j : Fin r, T ((F j).getLast (hne j)) = (F (π j)).head (hne (π j)))
    (j₀ : Fin r) :
    (⟨fun x y ↦ y = T x⟩ : Digraph X).IsDirectedCycle
      (((Digraph.permCycleList π j₀).map F).flatten) :=
  spliceGraph_cycle_blocks hne hnodup hdisj hstep hjump
    (Digraph.IsOneFactor.isDirectedCycle_permCycleList (fun _ ↦ rfl) j₀)

/-- In a directed cycle `L` of the functional digraph `⟨fun x y ↦ y = T x⟩`, every entry maps
under `T` to the next entry modulo `L.length`. -/
theorem isDirectedCycle_functional_getElem {X : Type*} {T : X → X} {L : List X}
    (hL : (⟨fun x y ↦ y = T x⟩ : Digraph X).IsDirectedCycle L) {s : ℕ} (hs : s < L.length) :
    T (L[s]'hs) = L[(s + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases hslt : s + 1 < L.length
  · have hmod : (s + 1) % L.length = s + 1 := Nat.mod_eq_of_lt hslt
    have hch := (List.isChain_iff_getElem.mp hL.isChain) s hslt
    simpa [hmod] using hch.symm
  · have hseq : s + 1 = L.length := by omega
    have hmod : (s + 1) % L.length = 0 := by rw [hseq, Nat.mod_self]
    have hlast : L[s]'hs = L.getLast hL.ne_nil := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    have hhead : L[0]'(by omega) = L.head hL.ne_nil := (List.head_eq_getElem_zero hL.ne_nil).symm
    have hclose : L.head hL.ne_nil = T (L.getLast hL.ne_nil) := hL.adj_getLast_head
    simpa [hmod, hlast, hhead] using hclose.symm

private lemma pow_head_eq_getElem {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) {T : X → X}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (j : Fin r) (s : ℕ) (hs : s < (F j).length) :
    (T^[s]) ((F j).head (hne j)) = (F j)[s]'hs := by
  induction s with
  | zero => exact List.head_eq_getElem_zero (hne j)
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih (by omega), hstep j s hs]

private lemma sameCycle_head_of_mem {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) {T : X → X}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hbij : Function.Bijective T) {j : Fin r} {x : X} (hx : x ∈ F j) :
    Equiv.Perm.SameCycle (Equiv.ofBijective T hbij) ((F j).head (hne j)) x := by
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hx
  refine ⟨(s : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  exact pow_head_eq_getElem hne hstep j s hs

private lemma sameCycle_head_step {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) {T : X → X} {π : Equiv.Perm (Fin r)}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hjump : ∀ j : Fin r, T ((F j).getLast (hne j)) = (F (π j)).head (hne (π j)))
    (hbij : Function.Bijective T) (j : Fin r) :
    Equiv.Perm.SameCycle (Equiv.ofBijective T hbij)
      ((F j).head (hne j)) ((F (π j)).head (hne (π j))) := by
  have hlen : 0 < (F j).length := List.length_pos_iff.mpr (hne j)
  refine ⟨((F j).length : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  have hsub : (F j).length = ((F j).length - 1) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply']
  change T ((T^[((F j).length - 1)]) ((F j).head (hne j))) = (F (π j)).head (hne (π j))
  rw [pow_head_eq_getElem hne hstep j _ (by omega)]
  have hlast : (F j)[(F j).length - 1]'(by omega) = (F j).getLast (hne j) :=
    (List.getLast_eq_getElem (hne j)).symm
  rw [hlast, hjump j]

private lemma sameCycle_head_of_sameCycle {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) {T : X → X} {π : Equiv.Perm (Fin r)}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hjump : ∀ j : Fin r, T ((F j).getLast (hne j)) = (F (π j)).head (hne (π j)))
    (hbij : Function.Bijective T) {j₁ j₂ : Fin r} (h : π.SameCycle j₁ j₂) :
    Equiv.Perm.SameCycle (Equiv.ofBijective T hbij)
      ((F j₁).head (hne j₁)) ((F j₂).head (hne j₂)) := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => exact .rfl
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact ih.trans (sameCycle_head_step hne hstep hjump hbij ((π ^ (k : ℤ)) j₁))
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hstep' := sameCycle_head_step hne hstep hjump hbij (π⁻¹ ((π ^ (-k : ℤ)) j₁))
    have hpi : π (π⁻¹ ((π ^ (-k : ℤ)) j₁)) = (π ^ (-k : ℤ)) j₁ := by simp
    rw [hpi] at hstep'
    exact ih.trans hstep'.symm

private lemma sameCycle_blockIndex_of_sameCycle {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ [])
    (hdisj : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)))
    (hcov : ∀ x : X, ∃ j, x ∈ F j) {T : X → X} {π : Equiv.Perm (Fin r)}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hjump : ∀ j : Fin r, T ((F j).getLast (hne j)) = (F (π j)).head (hne (π j)))
    (hbij : Function.Bijective T) (β : X → Fin r) (hβ : ∀ x : X, x ∈ F (β x))
    {x y : X} (hxy : Equiv.Perm.SameCycle (Equiv.ofBijective T hbij) x y) :
    π.SameCycle (β x) (β y) := by
  have hβ_unique : ∀ x j, x ∈ F j → β x = j := fun x j hx ↦
    (exists_unique_block_index hdisj hcov x).unique (hβ x) hx
  have hstepβ : ∀ z : X, π.SameCycle (β z) (β (T z)) := by
    intro z
    set k : Fin r := β z
    have hzk : z ∈ F k := hβ z
    obtain ⟨s, hs, hzs⟩ := List.mem_iff_getElem.mp hzk
    by_cases hslt : s + 1 < (F k).length
    · have hTz : T z ∈ F k := by
        rw [← hzs, hstep k s hslt]
        exact List.getElem_mem hslt
      rw [hβ_unique (T z) k hTz]
    · have hs_eq : s = (F k).length - 1 := by omega
      have hlast : z = (F k).getLast (hne k) := by
        rw [List.getLast_eq_getElem, ← hzs]
        congr 1
      have hTz : T z ∈ F (π k) := by
        rw [hlast, hjump k]
        exact List.head_mem (hne (π k))
      rw [hβ_unique (T z) (π k) hTz]
      exact ⟨1, by simp⟩
  let σ : Equiv.Perm X := Equiv.ofBijective T hbij
  obtain ⟨k, rfl⟩ := hxy
  induction k using Int.induction_on with
  | zero => exact .rfl
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact ih.trans (hstepβ ((σ ^ (k : ℤ)) x))
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hinv := hstepβ (σ⁻¹ ((σ ^ (-k : ℤ)) x))
    have hσinv : T (σ⁻¹ ((σ ^ (-k : ℤ)) x)) = (σ ^ (-k : ℤ)) x := by
      change σ (σ⁻¹ ((σ ^ (-k : ℤ)) x)) = (σ ^ (-k : ℤ)) x
      simp
    rw [hσinv] at hinv
    exact ih.trans hinv.symm

/-- Splice-graph orbit-count equality: the orbit count of `T` equals the orbit count of the
block-label permutation `π`. -/
theorem spliceGraph_orbitCount_eq {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) (hnodup : ∀ j, (F j).Nodup)
    (hdisj : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)))
    (hcov : ∀ x : X, ∃ j, x ∈ F j) {T : X → X} {π : Equiv.Perm (Fin r)}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hjump : ∀ j : Fin r, T ((F j).getLast (hne j)) = (F (π j)).head (hne (π j))) :
    TauCeti.orbitCount
        (Equiv.ofBijective T (spliceGraph_bijective hne hnodup hdisj hcov hstep hjump)) =
      TauCeti.orbitCount π := by
  classical
  have hbij : Function.Bijective T := spliceGraph_bijective hne hnodup hdisj hcov hstep hjump
  let σ : Equiv.Perm X := Equiv.ofBijective T hbij
  let β : X → Fin r := fun x ↦ (hcov x).choose
  have hβ : ∀ x : X, x ∈ F (β x) := fun x ↦ (hcov x).choose_spec
  have hβ_unique : ∀ x j, x ∈ F j → β x = j := fun x j hx ↦
    (exists_unique_block_index hdisj hcov x).unique (hβ x) hx
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  refine Nat.card_congr ?_
  refine
    { toFun := Quotient.lift (fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid π) (β x))
        (fun x y hxy ↦ Quotient.sound
          (sameCycle_blockIndex_of_sameCycle hne hdisj hcov hstep hjump hbij β hβ hxy))
      invFun := Quotient.lift
        (fun j ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) ((F j).head (hne j)))
        (fun j₁ j₂ hj ↦ Quotient.sound
          (sameCycle_head_of_sameCycle hne hstep hjump hbij hj))
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ Quotient.sound
        (sameCycle_head_of_mem hne hstep hbij (hβ x))
      right_inv := fun q ↦ Quotient.inductionOn q fun j ↦ Quotient.sound (by
        rw [hβ_unique ((F j).head (hne j)) j (List.head_mem (hne j))]) }

/-- Splice-graph single-cycle characterization: `T` is a single cycle on `X` if and only if
the splice permutation `π` is a single cycle on `Fin r`. -/
theorem spliceGraph_isSingleCycle_iff {X : Type*} {r : ℕ} {F : Fin r → List X}
    (hne : ∀ j, F j ≠ []) (hnodup : ∀ j, (F j).Nodup)
    (hdisj : Pairwise (fun j₁ j₂ ↦ List.Disjoint (F j₁) (F j₂)))
    (hcov : ∀ x : X, ∃ j, x ∈ F j) {T : X → X} {π : Equiv.Perm (Fin r)}
    (hstep : ∀ (j : Fin r) (s : ℕ) (hs : s + 1 < (F j).length),
      T ((F j)[s]'(by omega)) = (F j)[s + 1]'hs)
    (hjump : ∀ j : Fin r, T ((F j).getLast (hne j)) = (F (π j)).head (hne (π j))) :
    IsSingleCycle T ↔ IsSingleCycle π := by
  classical
  have hbij : Function.Bijective T := spliceGraph_bijective hne hnodup hdisj hcov hstep hjump
  let σ : Equiv.Perm X := Equiv.ofBijective T hbij
  let β : X → Fin r := fun x ↦ (hcov x).choose
  have hβ : ∀ x : X, x ∈ F (β x) := fun x ↦ (hcov x).choose_spec
  have hβ_unique : ∀ x j, x ∈ F j → β x = j := fun x j hx ↦
    (exists_unique_block_index hdisj hcov x).unique (hβ x) hx
  rw [isSingleCycle_perm_iff π]
  refine ⟨fun hT j₁ j₂ ↦ ?_, fun hπ ↦ ⟨hbij, fun x y ↦ ?_⟩⟩
  · have hsc : σ.SameCycle ((F j₁).head (hne j₁)) ((F j₂).head (hne j₂)) :=
      hT.sameCycle _ _
    have hπsc := sameCycle_blockIndex_of_sameCycle hne hdisj hcov hstep hjump hbij β hβ hsc
    rwa [hβ_unique _ j₁ (List.head_mem (hne j₁)),
      hβ_unique _ j₂ (List.head_mem (hne j₂))] at hπsc
  · have h1 := (sameCycle_head_of_mem hne hstep hbij (hβ x)).symm
    have h2 := sameCycle_head_of_sameCycle hne hstep hjump hbij (hπ (β x) (β y))
    have h3 := sameCycle_head_of_mem hne hstep hbij (hβ y)
    exact (h1.trans h2).trans h3

end SpliceGraph

end Papers.arxiv_2603_24708
