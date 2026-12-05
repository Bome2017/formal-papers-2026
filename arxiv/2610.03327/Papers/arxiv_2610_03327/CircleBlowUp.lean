module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.CircleBlowUpBase

/-!
# Hubbard–Sparrow Circle Blow-Up Covering and Completion

This module constructs, in Lean with standard axioms, the unified degree-$(-2)$ circle covering
`blowUpCircleMap f c` induced by the Hubbard–Sparrow interval-insertion blow-up of a topologically
expansive decreasing Lorenz map $f$ on $[0, 1]$, establishes its continuous strictly decreasing
degree-$(-2)$ lift `blowUpCircleLift f c`, proves positive expansivity in both full and nonfull
regimes, and proves the unified Hubbard–Sparrow blow-up completion theorem.

## Main declarations

* `Papers.arxiv_2610_03327.blowUpCircleLift`, `blowUpCircleMap`: unified strictly decreasing
  degree-$(-2)$ real lift and circle covering on `UnitAddCircle`.
* `IsExpansiveDecreasingLorenzMap.isOrientationReversingDegNegTwoCovering_blowUpCircleMap`,
  `IsExpansiveDecreasingLorenzMap.full_case_itinerary_conj`,
  `IsExpansiveDecreasingLorenzMap.isPositivelyExpansive_blowUpCircleMap`,
  `IsExpansiveDecreasingLorenzMap.blowUp_completion`: orientation-reversing degree-$(-2)$ covering
  property, full-case itinerary conjugacy lift, positive expansivity, and unified cut-interval
  semiconjugacy and precritical fiber mapping.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 3.3: `blowUpCircleLift`,
    `blowUpCircleMap`, `IsExpansiveDecreasingLorenzMap.limLeft_and_limRight_of_eq_full`,
    `IsExpansiveDecreasingLorenzMap.image_blowUpExtBranch_precritical_fiber`,
    `IsExpansiveDecreasingLorenzMap.isOrientationReversingDegNegTwoCovering_blowUpCircleMap`,
    `IsExpansiveDecreasingLorenzMap.full_case_itinerary_conj`,
    `IsExpansiveDecreasingLorenzMap.isPositivelyExpansive_blowUpCircleMap`,
    `IsExpansiveDecreasingLorenzMap.blowUp_completion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. Unified circle blow-up lift, circle covering, and `lem:blow-up-completion` -/

/-- Fundamental-domain branch formula on `[0, 1)` for `blowUpCircleLift`. -/
noncomputable def blowUpCircleBase (f : ℝ → ℝ) (c : ℝ) (u : ℝ) : ℝ :=
  @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
    (if u < c then f u else if u = c then 0 else f u - 1)
    (let L := blowUpLength f c
     let γ := blowUpGamma f c
     let uNeg := blowUpLeft f c c / L
     let uPos := blowUpRight f c c / L
     let s := 2 * L - γ * (L - 1)
     if u ≤ uNeg then 1 - γ * u
     else if u ≤ uPos then (1 - γ * uNeg) - s * (u - uNeg)
     else γ * (1 - u) - 1)

/-- Strictly decreasing lift `F : ℝ → ℝ` (satisfying `F (x + 1) = F x - 2`) of the unit-rescaled
Hubbard–Sparrow circle covering `blowUpCircleMap f c`. -/
noncomputable def blowUpCircleLift (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  blowUpCircleBase f c (x - ⌊x⌋) - 2 * (⌊x⌋ : ℝ)

theorem blowUpCircleLift_def (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    blowUpCircleLift f c x = blowUpCircleBase f c (x - ⌊x⌋) - 2 * (⌊x⌋ : ℝ) := rfl

theorem blowUpCircleLift_add_one (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    blowUpCircleLift f c (x + 1) = blowUpCircleLift f c x - 2 := by
  rw [blowUpCircleLift_def, blowUpCircleLift_def, Int.floor_add_one]
  push_cast
  rw [show x + 1 - ((⌊x⌋ : ℝ) + 1) = x - ⌊x⌋ by ring]
  ring

theorem blowUpCircleLift_add_int (f : ℝ → ℝ) (c : ℝ) (x : ℝ) (k : ℤ) :
    blowUpCircleLift f c (x + k) = blowUpCircleLift f c x - 2 * (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢
    rw [show x + ((m : ℝ) + 1) = (x + m) + 1 by ring, blowUpCircleLift_add_one, ih]; ring
  | pred m ih =>
    push_cast at ih ⊢
    have h := blowUpCircleLift_add_one f c (x + (-(m : ℝ) - 1))
    rw [show x + (-(m : ℝ) - 1) + 1 = x + -(m : ℝ) by ring, ih] at h
    linarith

theorem periodic_coe_blowUpCircleLift (f : ℝ → ℝ) (c : ℝ) :
    Periodic (fun x : ℝ ↦ (blowUpCircleLift f c x : UnitAddCircle)) 1 := fun x ↦ by
  dsimp
  rw [blowUpCircleLift_add_one, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, UnitAddCircle.coe_sub_int]

/-- Circle covering `f̃ : UnitAddCircle → UnitAddCircle` induced by Hubbard–Sparrow interval
insertion (rescaled by `L = blowUpLength f c` onto `UnitAddCircle = ℝ / ℤ`). -/
noncomputable def blowUpCircleMap (f : ℝ → ℝ) (c : ℝ) : UnitAddCircle → UnitAddCircle :=
  (periodic_coe_blowUpCircleLift f c).lift

theorem blowUpCircleMap_def (f : ℝ → ℝ) (c : ℝ) :
    blowUpCircleMap f c = (periodic_coe_blowUpCircleLift f c).lift := rfl

@[simp, grind =]
theorem blowUpCircleMap_coe (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    blowUpCircleMap f c (x : UnitAddCircle) = (blowUpCircleLift f c x : UnitAddCircle) := rfl

private theorem continuous_and_strictAnti_of_Icc_step {G : ℝ → ℝ}
    (hcont01 : ContinuousOn G (Icc 0 1)) (hanti01 : StrictAntiOn G (Icc 0 1))
    (hstep : ∀ x : ℝ, G (x + 1) = G x - 2) :
    Continuous G ∧ StrictAnti G := by
  have hadd : ∀ (x : ℝ) (k : ℤ), G (x + k) = G x - 2 * (k : ℝ) := fun x k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      push_cast at ih ⊢
      rw [show x + ((m : ℝ) + 1) = (x + m) + 1 by ring, hstep, ih]; ring
    | pred m ih =>
      push_cast at ih ⊢
      have h := hstep (x + (-(m : ℝ) - 1))
      rw [show x + (-(m : ℝ) - 1) + 1 = x + -(m : ℝ) by ring, ih] at h; linarith
  have hcont_k : ∀ k : ℤ, ContinuousOn G (Icc (k : ℝ) ((k : ℝ) + 1)) := fun k ↦ by
    have heq : EqOn (fun x : ℝ ↦ G (x - k) - 2 * (k : ℝ)) G (Icc (k : ℝ) ((k : ℝ) + 1)) :=
      fun x _ ↦ by have h := hadd (x - k) k; rw [sub_add_cancel] at h; exact h.symm
    refine ContinuousOn.congr ?_ heq.symm
    refine (hcont01.comp (by fun_prop) fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub
      continuousOn_const
  have hcont : Continuous G := by
    rw [continuous_iff_continuousAt]; intro x₀
    let k : ℤ := ⌊x₀⌋
    have hcov : Icc ((k : ℝ) - 1) ((k : ℝ) + 1) =
        Icc ((k : ℝ) - 1) (k : ℝ) ∪ Icc (k : ℝ) ((k : ℝ) + 1) :=
      (Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    have hc1 : ContinuousOn G (Icc ((k : ℝ) - 1) (k : ℝ)) := by
      simpa [Int.cast_sub, Int.cast_one, sub_add_cancel] using hcont_k (k - 1)
    have hc2 : ContinuousOn G (Icc (k : ℝ) ((k : ℝ) + 1)) := hcont_k k
    have hc_union : ContinuousOn G (Icc ((k : ℝ) - 1) ((k : ℝ) + 1)) := by
      rw [hcov]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    exact hc_union.continuousAt (Icc_mem_nhds
      (by linarith [Int.floor_le x₀]) (by linarith [Int.lt_floor_add_one x₀]))
  have hanti_fr : ∀ (k : ℤ) {x y : ℝ}, x ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      y ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x < y → G y < G x := fun k {x y} hx hy hxy ↦ by
    have hx' : x - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hlt := hanti01 hx' hy' (by linarith)
    have h1 := hadd (x - k) k; rw [sub_add_cancel] at h1
    have h2 := hadd (y - k) k; rw [sub_add_cancel] at h2
    linarith
  refine ⟨hcont, fun x y hxy ↦ ?_⟩
  let kx : ℤ := ⌊x⌋
  let ky : ℤ := ⌊y⌋
  have hx_in : x ∈ Icc (kx : ℝ) ((kx : ℝ) + 1) :=
    ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have hy_in : y ∈ Icc (ky : ℝ) ((ky : ℝ) + 1) :=
    ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
  have hk_le : kx ≤ ky := Int.floor_mono hxy.le
  rcases eq_or_lt_of_le hk_le with hkeq | hk_lt
  · rw [hkeq] at hx_in
    exact hanti_fr ky hx_in hy_in hxy
  · have h1 : G ((kx : ℝ) + 1) ≤ G x := by
      rcases eq_or_lt_of_le hx_in.2 with heq | hlt
      · rw [heq]
      · exact (hanti_fr kx hx_in ⟨by linarith, le_rfl⟩ hlt).le
    have h2 : G (ky : ℝ) ≤ G ((kx : ℝ) + 1) := by
      have hkx1 : G ((kx : ℝ) + 1) = G 0 - 2 * ((kx + 1 : ℤ) : ℝ) := by
        simpa [Int.cast_add, Int.cast_one] using hadd 0 (kx + 1)
      have hky : G (ky : ℝ) = G 0 - 2 * (ky : ℝ) := by simpa using hadd 0 ky
      have hle_cast : ((kx + 1 : ℤ) : ℝ) ≤ (ky : ℝ) := by exact_mod_cast (by omega : kx + 1 ≤ ky)
      linarith
    rcases eq_or_lt_of_le hy_in.1 with heq_y | hlt_y
    · rw [← heq_y]
      by_cases hkx_eq : kx + 1 = ky
      · have hy_eq : (ky : ℝ) = (kx : ℝ) + 1 := by exact_mod_cast hkx_eq.symm
        have hlt_x : x < (kx : ℝ) + 1 := by linarith [heq_y, hy_eq]
        exact h2.trans_lt (hanti_fr kx hx_in ⟨by linarith, le_rfl⟩ hlt_x)
      · have hlt_cast : ((kx + 1 : ℤ) : ℝ) < (ky : ℝ) := by
          exact_mod_cast (by omega : kx + 1 < ky)
        have hkx1 : G ((kx : ℝ) + 1) = G 0 - 2 * ((kx + 1 : ℤ) : ℝ) := by
          simpa [Int.cast_add, Int.cast_one] using hadd 0 (kx + 1)
        have hky : G (ky : ℝ) = G 0 - 2 * (ky : ℝ) := by simpa using hadd 0 ky
        linarith
    · exact (hanti_fr ky ⟨le_rfl, by linarith⟩ hy_in hlt_y).trans_le (h2.trans h1)

private theorem piNegTwo_prependWord_ellZero_eq_rZero :
    ∀ (k : ℕ) (w : Fin k → Sym),
      piNegTwo (prependWord w ellZero) = piNegTwo (prependWord w rZero)
  | 0, w => by simp
  | k + 1, w => by
    rw [prependWord_succ_consSym w ellZero, prependWord_succ_consSym w rZero,
      piNegTwo_consSym, piNegTwo_consSym,
      piNegTwo_prependWord_ellZero_eq_rZero k (fun i ↦ w i.succ)]

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- In the full case `(kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)`, `limLeft f c = 0`
and `limRight f c = 1`. -/
theorem limLeft_and_limRight_of_eq_full (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) :
    limLeft f c = 0 ∧ limRight f c = 1 := by
  have hD := hf.isDecreasingLorenzMap
  have hkN : kneadingNeg f c = ellZero := congr_arg Prod.fst hfull
  have hkP : kneadingPos f c = rZero := congr_arg Prod.snd hfull
  refine ⟨?_, ?_⟩
  · rcases hD.limLeft_nonneg.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso
      have h1 := hf.altLt_upper_lower_of_lt ⟨le_rfl, zero_le_one⟩ hD.limLeft_mem_Icc hpos
      have h2 := hD.altLe_lower_upper hD.limLeft_mem_Icc
      rw [hD.upperItinerary_zero] at h1
      rw [hD.upperItinerary_limLeft_eq_shift_kneadingNeg, hkN, shift_one_ellZero] at h2
      exact altLt_irrefl _ (altLt_of_altLt_of_altLe h1 h2)
  · rcases hD.limRight_le_one.eq_or_lt with h1 | hlt
    · exact h1
    · exfalso
      have h1 := hf.altLt_upper_lower_of_lt hD.limRight_mem_Icc ⟨zero_le_one, le_rfl⟩ hlt
      have h2 := hD.altLe_lower_upper hD.limRight_mem_Icc
      rw [hD.lowerItinerary_one] at h1
      rw [hD.lowerItinerary_limRight_eq_shift_kneadingPos, hkP, shift_one_rZero] at h2
      exact altLt_irrefl _ (altLt_of_altLe_of_altLt h2 h1)

/-- In the nonfull case, for `x ∈ C_k` (`k ≥ 1`), the exterior branch maps the inserted fiber
`J_x = [blowUpLeft f c x, blowUpRight f c x]` affinely and orientation-reversingly onto `J_{f x}`.
-/
theorem image_blowUpExtBranch_precritical_fiber (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {k : ℕ} (_hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ precriticalLevel f c k) :
    (x < c → StrictAnti (blowUpExtLeft f c) ∧
      blowUpExtLeft f c (blowUpLeft f c x) = blowUpRight f c (f x) ∧
      blowUpExtLeft f c (blowUpRight f c x) = blowUpLeft f c (f x) ∧
      blowUpExtLeft f c '' Icc (blowUpLeft f c x) (blowUpRight f c x) =
        Icc (blowUpLeft f c (f x)) (blowUpRight f c (f x))) ∧
    (c < x → StrictAnti (blowUpExtRight f c) ∧
      blowUpExtRight f c (blowUpLeft f c x) = blowUpRight f c (f x) ∧
      blowUpExtRight f c (blowUpRight f c x) = blowUpLeft f c (f x) ∧
      blowUpExtRight f c '' Icc (blowUpLeft f c x) (blowUpRight f c x) =
        Icc (blowUpLeft f c (f x)) (blowUpRight f c (f x))) := by
  have hD := hf.isDecreasingLorenzMap
  have hγ_pos := blowUpGamma_pos f c
  have hle_x := hD.blowUpLeft_le_blowUpRight x
  refine ⟨fun hxc ↦ ?_, fun hcx ↦ ?_⟩
  · obtain ⟨hc1, hc2⟩ := hD.blowUpExtLeft_coord hfull ⟨hx.1.1, hxc⟩
    have hanti : StrictAnti (blowUpExtLeft f c) := fun a b hab ↦ by
      rw [blowUpExtLeft_of_ne_full hfull, blowUpExtLeft_of_ne_full hfull]; nlinarith
    have hcont : Continuous (blowUpExtLeft f c) := by
      have heq : blowUpExtLeft f c = fun t ↦ blowUpLength f c - blowUpGamma f c * t := by
        ext t; exact blowUpExtLeft_of_ne_full hfull
      rw [heq]; fun_prop
    have he1 : blowUpExtLeft f c (blowUpLeft f c x) = blowUpRight f c (f x) := by
      rw [blowUpExtLeft_of_ne_full hfull, hc2]
    have he2 : blowUpExtLeft f c (blowUpRight f c x) = blowUpLeft f c (f x) := by
      rw [blowUpExtLeft_of_ne_full hfull, hc1]
    refine ⟨hanti, he1, he2, Subset.antisymm ?_ fun y hy ↦ ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨he2 ▸ hanti.antitone ht.2, he1 ▸ hanti.antitone ht.1⟩
    · exact intermediate_value_Icc' hle_x hcont.continuousOn (by rwa [he2, he1])
  · obtain ⟨hc1, hc2⟩ := hD.blowUpExtRight_coord hfull ⟨hcx, hx.1.2⟩
    have hanti : StrictAnti (blowUpExtRight f c) := fun a b hab ↦ by
      rw [blowUpExtRight_of_ne_full hfull, blowUpExtRight_of_ne_full hfull]; nlinarith
    have hcont : Continuous (blowUpExtRight f c) := by
      have heq : blowUpExtRight f c = fun t ↦ blowUpGamma f c * (blowUpLength f c - t) := by
        ext t; exact blowUpExtRight_of_ne_full hfull
      rw [heq]; fun_prop
    have he1 : blowUpExtRight f c (blowUpLeft f c x) = blowUpRight f c (f x) := by
      rw [blowUpExtRight_of_ne_full hfull, hc2]
    have he2 : blowUpExtRight f c (blowUpRight f c x) = blowUpLeft f c (f x) := by
      rw [blowUpExtRight_of_ne_full hfull, hc1]
    refine ⟨hanti, he1, he2, Subset.antisymm ?_ fun y hy ↦ ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨he2 ▸ hanti.antitone ht.2, he1 ▸ hanti.antitone ht.1⟩
    · exact intermediate_value_Icc' hle_x hcont.continuousOn (by rwa [he2, he1])

/-- On `[0, 1]` in the full case, `blowUpCircleLift f c` equals `f u` on `[0, c)`, `0` at `c`,
and `f u - 1` on `(c, 1]`. -/
theorem blowUpCircleLift_of_eq_full_mem_Icc (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) {u : ℝ} (hu : u ∈ Icc 0 1) :
    blowUpCircleLift f c u = if u < c then f u else if u = c then 0 else f u - 1 := by
  have hD := hf.isDecreasingLorenzMap
  rcases hu.2.eq_or_lt with rfl | hu_lt1
  · have h0 : blowUpCircleLift f c 0 = 1 := by
      rw [blowUpCircleLift_def, Int.floor_zero (R := ℝ), Int.cast_zero, sub_zero, mul_zero,
        sub_zero]
      classical dsimp [blowUpCircleBase]
      rw [ite_eq_left hfull, ite_eq_left hD.c_pos, hD.map_zero]
    have h1 := blowUpCircleLift_add_one f c 0
    rw [zero_add, h0] at h1
    rw [h1, ite_eq_right (not_lt_of_ge hD.c_lt_one.le), ite_eq_right hD.c_lt_one.ne', hD.map_one]
    ring
  · have hfl : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hu.1, hu_lt1⟩
    rw [blowUpCircleLift_def, hfl, Int.cast_zero, sub_zero, mul_zero, sub_zero]
    classical dsimp [blowUpCircleBase]; rw [ite_eq_left hfull]

/-- On `[0, 1]` in the nonfull case, `blowUpCircleLift f c` is the three-piece affine lift with
slopes `-γ`, `-(2 L - γ (L - 1))`, and `-γ`. -/
theorem blowUpCircleLift_of_ne_full_mem_Icc (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {u : ℝ} (hu : u ∈ Icc 0 1) :
    let L := blowUpLength f c
    let γ := blowUpGamma f c
    let uNeg := blowUpLeft f c c / L
    let uPos := blowUpRight f c c / L
    let s := 2 * L - γ * (L - 1)
    blowUpCircleLift f c u =
      if u ≤ uNeg then 1 - γ * u
      else if u ≤ uPos then (1 - γ * uNeg) - s * (u - uNeg)
      else γ * (1 - u) - 1 := by
  intro L γ uNeg uPos s
  rcases hu.2.eq_or_lt with rfl | hu_lt1
  · have huNeg_pos : 0 < uNeg := div_pos hf.blowUpLeft_c_pos hf.blowUpLength_pos
    have huPos_lt1 : uPos < 1 :=
      (div_lt_one hf.blowUpLength_pos).mpr hf.blowUpRight_c_lt_blowUpLength
    have huNeg_lt1 : uNeg < 1 :=
      (div_le_div_of_nonneg_right (hf.isDecreasingLorenzMap.blowUpLeft_le_blowUpRight c)
        hf.blowUpLength_pos.le).trans_lt huPos_lt1
    have h0 : blowUpCircleLift f c 0 = 1 := by
      rw [blowUpCircleLift_def, Int.floor_zero (R := ℝ), Int.cast_zero, sub_zero, mul_zero,
        sub_zero]
      classical dsimp [blowUpCircleBase]
      rw [ite_eq_right hfull, ite_eq_left huNeg_pos.le]; ring
    have h1 := blowUpCircleLift_add_one f c 0
    rw [zero_add, h0] at h1
    rw [h1, ite_eq_right (not_le_of_gt huNeg_lt1), ite_eq_right (not_le_of_gt huPos_lt1)]; ring
  · have hfl : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hu.1, hu_lt1⟩
    rw [blowUpCircleLift_def, hfl, Int.cast_zero, sub_zero, mul_zero, sub_zero]
    classical dsimp [blowUpCircleBase]; rw [ite_eq_right hfull]

/-- At `0`, `blowUpCircleLift f c 0 = 1`. -/
@[simp]
theorem blowUpCircleLift_zero (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpCircleLift f c 0 = 1 := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull ⟨le_rfl, zero_le_one⟩,
      ite_eq_left hf.isDecreasingLorenzMap.c_pos, hf.isDecreasingLorenzMap.map_zero]
  · have h := hf.blowUpCircleLift_of_ne_full_mem_Icc hfull ⟨le_rfl, zero_le_one⟩
    dsimp only at h
    have hpos : 0 ≤ blowUpLeft f c c / blowUpLength f c :=
      div_nonneg hf.blowUpLeft_c_pos.le hf.blowUpLength_pos.le
    rw [h, ite_eq_left hpos]; ring

/-- `0` is a fixed point of `blowUpCircleMap f c` for every expansive decreasing Lorenz map. -/
@[simp]
theorem blowUpCircleMap_zero (hf : IsExpansiveDecreasingLorenzMap f c) :
    blowUpCircleMap f c 0 = 0 := by
  rw [← AddCircle.coe_zero, blowUpCircleMap_coe, hf.blowUpCircleLift_zero]
  exact AddCircle.coe_period 1

private theorem nonfull_lift_bounds_Icc (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    let L := blowUpLength f c
    let γ := blowUpGamma f c
    let s := 2 * L - γ * (L - 1)
    ContinuousOn (blowUpCircleLift f c) (Icc 0 1) ∧
      ∀ {a b : ℝ}, a ∈ Icc 0 1 → b ∈ Icc 0 1 → a ≤ b →
        γ * (b - a) ≤ blowUpCircleLift f c a - blowUpCircleLift f c b ∧
          blowUpCircleLift f c a - blowUpCircleLift f c b ≤ s * (b - a) := by
  intro L γ s
  have hD := hf.isDecreasingLorenzMap
  have hL_gt1 : 1 < L := hf.one_lt_blowUpLength hfull
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hγ_gt1 : 1 < γ := one_lt_blowUpGamma f c
  have hγ_lt2 : γ < 2 := blowUpGamma_lt_two f c
  have hs_gt2 : 2 < s := by
    have : s - 2 = (2 - γ) * (L - 1) := by dsimp [s]; ring
    nlinarith
  have hγ_lt_s : γ < s := hγ_lt2.trans hs_gt2
  set uNeg := blowUpLeft f c c / L
  set uPos := blowUpRight f c c / L
  have he_sub : blowUpRight f c c - blowUpLeft f c c = 1 :=
    hD.blowUpRight_sub_blowUpLeft_self hfull
  have hu_diff : uPos - uNeg = 1 / L := by
    dsimp [uPos, uNeg]; rw [← sub_div, he_sub]
  have huNeg_pos : 0 < uNeg := div_pos hf.blowUpLeft_c_pos hL_pos
  have huPos_lt1 : uPos < 1 := (div_lt_one hL_pos).mpr hf.blowUpRight_c_lt_blowUpLength
  have huNeg_lt_uPos : uNeg < uPos := by
    have : 0 < 1 / L := div_pos zero_lt_one hL_pos
    linarith
  have hjoin_Pos : (1 - γ * uNeg) - s * (uPos - uNeg) = γ * (1 - uPos) - 1 := by
    have hL_ne : L ≠ 0 := hL_pos.ne'
    rw [hu_diff]; dsimp [s]
    have huPos_eq : uPos = uNeg + 1 / L := by linarith
    rw [huPos_eq]; field_simp; ring
  let g₁ : ℝ → ℝ := fun u ↦ 1 - γ * u
  let g₂ : ℝ → ℝ := fun u ↦ (1 - γ * uNeg) - s * (u - uNeg)
  let g₃ : ℝ → ℝ := fun u ↦ γ * (1 - u) - 1
  have hg₁ : EqOn (blowUpCircleLift f c) g₁ (Icc 0 uNeg) := fun u hu ↦ by
    have hu01 : u ∈ Icc 0 1 := ⟨hu.1, hu.2.trans (huNeg_lt_uPos.trans huPos_lt1).le⟩
    rw [hf.blowUpCircleLift_of_ne_full_mem_Icc hfull hu01]; exact ite_eq_left hu.2
  have hg₂ : EqOn (blowUpCircleLift f c) g₂ (Icc uNeg uPos) := fun u hu ↦ by
    have hu01 : u ∈ Icc 0 1 := ⟨huNeg_pos.le.trans hu.1, hu.2.trans huPos_lt1.le⟩
    rw [hf.blowUpCircleLift_of_ne_full_mem_Icc hfull hu01]
    rcases hu.1.eq_or_lt with hEq | hgt
    · rw [← hEq, ite_eq_left le_rfl]; dsimp [g₂]; ring
    · rw [ite_eq_right (not_le_of_gt hgt), ite_eq_left hu.2]
  have hg₃ : EqOn (blowUpCircleLift f c) g₃ (Icc uPos 1) := fun u hu ↦ by
    have hu01 : u ∈ Icc 0 1 := ⟨(huNeg_pos.trans huNeg_lt_uPos).le.trans hu.1, hu.2⟩
    rw [hf.blowUpCircleLift_of_ne_full_mem_Icc hfull hu01]
    rcases hu.1.eq_or_lt with hEq | hgt
    · rw [← hEq, ite_eq_right (not_le_of_gt huNeg_lt_uPos), ite_eq_left le_rfl]
      exact hjoin_Pos
    · rw [ite_eq_right (not_le_of_gt (huNeg_lt_uPos.trans hgt)), ite_eq_right (not_le_of_gt hgt)]
  have hcont : ContinuousOn (blowUpCircleLift f c) (Icc 0 1) := by
    have hcov1 : Icc 0 1 = Icc 0 uPos ∪ Icc uPos 1 :=
      (Icc_union_Icc_eq_Icc (huNeg_pos.trans huNeg_lt_uPos).le huPos_lt1.le).symm
    have hcov2 : Icc 0 uPos = Icc 0 uNeg ∪ Icc uNeg uPos :=
      (Icc_union_Icc_eq_Icc huNeg_pos.le huNeg_lt_uPos.le).symm
    rw [hcov1, hcov2]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_
      isClosed_Icc isClosed_Icc) ?_ (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    · exact ContinuousOn.congr (by fun_prop) hg₁
    · exact ContinuousOn.congr (by fun_prop) hg₂
    · exact ContinuousOn.congr (by fun_prop) hg₃
  have hpiece₁ : ∀ {a b : ℝ}, a ∈ Icc 0 uNeg → b ∈ Icc 0 uNeg → a ≤ b →
      γ * (b - a) ≤ blowUpCircleLift f c a - blowUpCircleLift f c b ∧
        blowUpCircleLift f c a - blowUpCircleLift f c b ≤ s * (b - a) :=
    fun {a b} ha hb hab ↦ by
      rw [hg₁ ha, hg₁ hb]; dsimp [g₁]; exact ⟨by linarith, by nlinarith⟩
  have hpiece₂ : ∀ {a b : ℝ}, a ∈ Icc uNeg uPos → b ∈ Icc uNeg uPos → a ≤ b →
      γ * (b - a) ≤ blowUpCircleLift f c a - blowUpCircleLift f c b ∧
        blowUpCircleLift f c a - blowUpCircleLift f c b ≤ s * (b - a) :=
    fun {a b} ha hb hab ↦ by
      rw [hg₂ ha, hg₂ hb]; dsimp [g₂]; exact ⟨by nlinarith, by linarith⟩
  have hpiece₃ : ∀ {a b : ℝ}, a ∈ Icc uPos 1 → b ∈ Icc uPos 1 → a ≤ b →
      γ * (b - a) ≤ blowUpCircleLift f c a - blowUpCircleLift f c b ∧
        blowUpCircleLift f c a - blowUpCircleLift f c b ≤ s * (b - a) :=
    fun {a b} ha hb hab ↦ by
      rw [hg₃ ha, hg₃ hb]; dsimp [g₃]; exact ⟨by linarith, by nlinarith⟩
  have hpiece₁₂ : ∀ {a b : ℝ}, a ∈ Icc 0 uPos → b ∈ Icc 0 uPos → a ≤ b →
      γ * (b - a) ≤ blowUpCircleLift f c a - blowUpCircleLift f c b ∧
        blowUpCircleLift f c a - blowUpCircleLift f c b ≤ s * (b - a) :=
    fun {a b} ha hb hab ↦ by
      rcases le_or_gt b uNeg with hbN | hbN
      · exact hpiece₁ ⟨ha.1, hab.trans hbN⟩ ⟨hb.1, hbN⟩ hab
      · rcases le_or_gt a uNeg with haN | haN
        · have p1 := hpiece₁ ⟨ha.1, haN⟩ ⟨huNeg_pos.le, le_rfl⟩ haN
          have p2 := hpiece₂ ⟨le_rfl, huNeg_lt_uPos.le⟩ ⟨hbN.le, hb.2⟩ hbN.le
          exact ⟨by linarith, by linarith⟩
        · exact hpiece₂ ⟨haN.le, ha.2⟩ ⟨hbN.le, hb.2⟩ hab
  refine ⟨hcont, fun {a b} ha hb hab ↦ ?_⟩
  rcases le_or_gt b uPos with hbP | hbP
  · exact hpiece₁₂ ⟨ha.1, hab.trans hbP⟩ ⟨hb.1, hbP⟩ hab
  · rcases le_or_gt a uPos with haP | haP
    · have p1 := hpiece₁₂ ⟨ha.1, haP⟩ ⟨(huNeg_pos.trans huNeg_lt_uPos).le, le_rfl⟩ haP
      have p2 := hpiece₃ ⟨le_rfl, huPos_lt1.le⟩ ⟨hbP.le, hb.2⟩ hbP.le
      exact ⟨by linarith, by linarith⟩
    · exact hpiece₃ ⟨haP.le, ha.2⟩ ⟨hbP.le, hb.2⟩ hab

private theorem nonfull_lift_bounds_all (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) (x y : ℝ) :
    let L := blowUpLength f c
    let γ := blowUpGamma f c
    let s := 2 * L - γ * (L - 1)
    γ * |x - y| ≤ |blowUpCircleLift f c x - blowUpCircleLift f c y| ∧
      |blowUpCircleLift f c x - blowUpCircleLift f c y| ≤ s * |x - y| := by
  intro L γ s
  wlog hxy : x ≤ y generalizing x y
  · obtain ⟨h1, h2⟩ := this y x (le_of_not_ge hxy)
    rw [abs_sub_comm y x, abs_sub_comm (blowUpCircleLift f c y)] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨_, hIcc⟩ := hf.nonfull_lift_bounds_Icc hfull
  have hL_gt1 : 1 < L := hf.one_lt_blowUpLength hfull
  have hγ_gt1 : 1 < γ := one_lt_blowUpGamma f c
  have hγ_lt2 : γ < 2 := blowUpGamma_lt_two f c
  have hs_gt2 : 2 < s := by
    have : s - 2 = (2 - γ) * (L - 1) := by dsimp [s]; ring
    nlinarith
  have hfr : ∀ (k : ℤ) {a b : ℝ}, a ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      b ∈ Icc (k : ℝ) ((k : ℝ) + 1) → a ≤ b →
      γ * (b - a) ≤ blowUpCircleLift f c a - blowUpCircleLift f c b ∧
        blowUpCircleLift f c a - blowUpCircleLift f c b ≤ s * (b - a) := fun k {a b} ha hb hab ↦ by
    have ha' : a - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb' : b - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨p1, p2⟩ := hIcc ha' hb' (by linarith)
    have e1 := blowUpCircleLift_add_int f c (a - k) k; rw [sub_add_cancel] at e1
    have e2 := blowUpCircleLift_add_int f c (b - k) k; rw [sub_add_cancel] at e2
    exact ⟨by linarith, by linarith⟩
  let kx : ℤ := ⌊x⌋
  let ky : ℤ := ⌊y⌋
  have hx_in : x ∈ Icc (kx : ℝ) ((kx : ℝ) + 1) :=
    ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have hy_in : y ∈ Icc (ky : ℝ) ((ky : ℝ) + 1) :=
    ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
  have hmain : γ * (y - x) ≤ blowUpCircleLift f c x - blowUpCircleLift f c y ∧
      blowUpCircleLift f c x - blowUpCircleLift f c y ≤ s * (y - x) := by
    have hk_le : kx ≤ ky := Int.floor_mono hxy
    rcases eq_or_lt_of_le hk_le with hkeq | hk_lt
    · rw [hkeq] at hx_in
      exact hfr ky hx_in hy_in hxy
    · obtain ⟨p1a, p1b⟩ := hfr kx hx_in ⟨by linarith, le_rfl⟩ hx_in.2
      obtain ⟨p3a, p3b⟩ := hfr ky ⟨le_rfl, by linarith⟩ hy_in hy_in.1
      have hm_nonneg : (0 : ℝ) ≤ (ky : ℝ) - ((kx : ℝ) + 1) := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ ky - (kx + 1))
      have hmid_eq : blowUpCircleLift f c ((kx : ℝ) + 1) - blowUpCircleLift f c (ky : ℝ) =
          2 * ((ky : ℝ) - ((kx : ℝ) + 1)) := by
        have e1 := blowUpCircleLift_add_int f c 0 (kx + 1)
        have e2 := blowUpCircleLift_add_int f c 0 ky
        rw [zero_add, Int.cast_add, Int.cast_one] at e1
        rw [zero_add] at e2
        linarith
      exact ⟨by nlinarith, by nlinarith⟩
  have hdiff_nonneg : 0 ≤ blowUpCircleLift f c x - blowUpCircleLift f c y := by
    have : 0 ≤ y - x := sub_nonneg.mpr hxy
    nlinarith [hmain.1]
  rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg hdiff_nonneg]
  exact hmain

private theorem continuous_and_strictAnti_blowUpCircleLift
    (hf : IsExpansiveDecreasingLorenzMap f c) :
    Continuous (blowUpCircleLift f c) ∧ StrictAnti (blowUpCircleLift f c) := by
  have hD := hf.isDecreasingLorenzMap
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · obtain ⟨hlimL, hlimR⟩ := hf.limLeft_and_limRight_of_eq_full hfull
    refine continuous_and_strictAnti_of_Icc_step ?_ ?_ (blowUpCircleLift_add_one f c)
    · have hcov : Icc (0 : ℝ) 1 = Icc 0 c ∪ Icc c 1 :=
        (Icc_union_Icc_eq_Icc hD.c_pos.le hD.c_lt_one.le).symm
      rw [hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · intro x hx
        rcases hx.2.eq_or_lt with hxc_eq | hlt
        · subst x
          rw [Metric.continuousWithinAt_iff]; intro ε hε
          have hval : blowUpCircleLift f c c = 0 := by
            rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull hD.c_mem_Icc,
              ite_eq_right (lt_irrefl c), ite_eq_left rfl]
          obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hD.c_pos).mp
            (hD.tendsto_nhdsLT (hlimL ▸ Metric.ball_mem_nhds 0 hε))
          refine ⟨c - u, sub_pos.mpr hu, fun y hy hdist ↦ ?_⟩
          rw [hval]
          rcases hy.2.eq_or_lt with hEq | hylt
          · rw [hEq, hval, dist_self]; exact hε
          · have hy_eq : blowUpCircleLift f c y = f y := by
              rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull ⟨hy.1, hy.2.trans hD.c_lt_one.le⟩,
                ite_eq_left hylt]
            rw [hy_eq]
            have hfy : f y ∈ Metric.ball (limLeft f c) ε := hsub ⟨by
              rw [Real.dist_eq, abs_of_neg (by linarith)] at hdist; linarith, hylt⟩
            rwa [hlimL, Metric.mem_ball] at hfy
        · have hmem : Ico 0 c ∈ 𝓝[Icc 0 c] x :=
            mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, hlt, fun _ hy ↦ ⟨hy.2.1, hy.1⟩⟩
          refine ((hD.continuousOn_left x ⟨hx.1, hlt⟩).congr ?_ ?_).mono_of_mem_nhdsWithin hmem
          · intro y hy
            rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull ⟨hy.1, hy.2.le.trans hD.c_lt_one.le⟩,
              ite_eq_left hy.2]
          · rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull ⟨hx.1, hlt.le.trans hD.c_lt_one.le⟩,
              ite_eq_left hlt]
      · intro x hx
        rcases hx.1.eq_or_lt with hcx_eq | hgt
        · subst x
          rw [Metric.continuousWithinAt_iff]; intro ε hε
          have hval : blowUpCircleLift f c c = 0 := by
            rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull hD.c_mem_Icc,
              ite_eq_right (lt_irrefl c), ite_eq_left rfl]
          obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hD.c_lt_one).mp
            (hD.tendsto_nhdsGT (hlimR ▸ Metric.ball_mem_nhds 1 hε))
          refine ⟨u - c, sub_pos.mpr hu, fun y hy hdist ↦ ?_⟩
          rw [hval]
          rcases hy.1.eq_or_lt with hEq | hygt
          · rw [← hEq, hval, dist_self]; exact hε
          · have hy_eq : blowUpCircleLift f c y = f y - 1 := by
              rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull ⟨hD.c_pos.le.trans hy.1, hy.2⟩,
                ite_eq_right (not_lt_of_gt hygt), ite_eq_right hygt.ne']
            rw [hy_eq, Real.dist_eq, sub_zero]
            have hfy : f y ∈ Metric.ball (limRight f c) ε := hsub ⟨hygt, by
              rw [Real.dist_eq, abs_of_pos (by linarith)] at hdist; linarith⟩
            rwa [hlimR, Metric.mem_ball, Real.dist_eq] at hfy
        · have hmem : Ioc c 1 ∈ 𝓝[Icc c 1] x :=
            mem_nhdsWithin.mpr ⟨Ioi c, isOpen_Ioi, hgt, fun _ hy ↦ ⟨hy.1, hy.2.2⟩⟩
          refine (((hD.continuousOn_right.sub (continuousOn_const (c := (1 : ℝ)))) x
            ⟨hgt, hx.2⟩).congr ?_ ?_).mono_of_mem_nhdsWithin hmem
          · intro y hy
            rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull ⟨hD.c_pos.le.trans hy.1.le, hy.2⟩,
              ite_eq_right (not_lt_of_gt hy.1), ite_eq_right hy.1.ne']; rfl
          · rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull ⟨hD.c_pos.le.trans hgt.le, hx.2⟩,
              ite_eq_right (not_lt_of_gt hgt), ite_eq_right hgt.ne']; rfl
    · intro a ha b hb hab
      rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull ha,
        hf.blowUpCircleLift_of_eq_full_mem_Icc hfull hb]
      rcases lt_trichotomy a c with hac | hac_eq | hac <;>
        rcases lt_trichotomy b c with hbc | hbc_eq | hbc
      · rw [ite_eq_left hac, ite_eq_left hbc]
        exact hD.strictAntiOn_left ⟨ha.1, hac⟩ ⟨hb.1, hbc⟩ hab
      · subst b
        rw [ite_eq_left hac, ite_eq_right (lt_irrefl c), ite_eq_left rfl]
        exact hlimL ▸ hD.limLeft_lt_apply ⟨ha.1, hac⟩
      · rw [ite_eq_left hac, ite_eq_right (not_lt_of_gt hbc), ite_eq_right hbc.ne']
        have h1 : 0 < f a := hlimL ▸ hD.limLeft_lt_apply ⟨ha.1, hac⟩
        have h2 : f b < 1 := hlimR ▸ hD.apply_lt_limRight ⟨hbc, hb.2⟩
        linarith
      · linarith
      · linarith
      · subst a
        rw [ite_eq_right (lt_irrefl c), ite_eq_left rfl, ite_eq_right (not_lt_of_gt hbc),
          ite_eq_right hbc.ne']
        have h2 : f b < 1 := hlimR ▸ hD.apply_lt_limRight ⟨hbc, hb.2⟩
        linarith
      · linarith
      · linarith
      · rw [ite_eq_right (not_lt_of_gt hac), ite_eq_right hac.ne',
          ite_eq_right (not_lt_of_gt hbc), ite_eq_right hbc.ne']
        linarith [hD.strictAntiOn_right ⟨hac, ha.2⟩ ⟨hbc, hb.2⟩ hab]
  · have hp := hf.nonfull_lift_bounds_Icc hfull
    exact continuous_and_strictAnti_of_Icc_step hp.1
      (fun a ha b hb hab ↦ by
        have hp' := hp.2 ha hb hab.le
        have hγ := blowUpGamma_pos f c
        nlinarith)
      (blowUpCircleLift_add_one f c)

/-- `blowUpCircleLift f c` is a continuous strictly decreasing lift of `blowUpCircleMap f c` of
degree `-2`. -/
theorem isCircleMapLift_blowUpCircleLift (hf : IsExpansiveDecreasingLorenzMap f c) :
    Dynamics.IsCircleMapLift (blowUpCircleLift f c) (blowUpCircleMap f c) ∧
      StrictAnti (blowUpCircleLift f c) :=
  ⟨⟨hf.continuous_and_strictAnti_blowUpCircleLift.1, fun _ ↦ rfl⟩,
    hf.continuous_and_strictAnti_blowUpCircleLift.2⟩

/-- For every expansive decreasing Lorenz map, `blowUpCircleMap f c` is a continuous
orientation-reversing covering of degree `-2` on `UnitAddCircle`. -/
theorem isOrientationReversingDegNegTwoCovering_blowUpCircleMap
    (hf : IsExpansiveDecreasingLorenzMap f c) :
    IsOrientationReversingDegNegTwoCovering (blowUpCircleMap f c) :=
  ⟨blowUpCircleLift f c, hf.isCircleMapLift_blowUpCircleLift.1,
    hf.isCircleMapLift_blowUpCircleLift.2, blowUpCircleLift_add_one f c⟩

/-- In the full case `(kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)`, the negative-base
one-sided itinerary address induces a bijective normalized `CircleDeg1Lift` semiconjugating
`blowUpCircleLift f c` to `y ↦ 1 - 2 * y`. -/
theorem full_case_itinerary_conj (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) :
    ∃ H : CircleDeg1Lift, Bijective H ∧ H 0 = 0 ∧
      (∀ x ∈ Icc 0 1, H x = piNegTwo (lowerItinerary f c x) ∧
        H x = piNegTwo (upperItinerary f c x)) ∧
      ∀ x : ℝ, H (blowUpCircleLift f c x) = 1 - 2 * H x := by
  have hD := hf.isDecreasingLorenzMap
  have hkN : kneadingNeg f c = ellZero := congr_arg Prod.fst hfull
  have hkP : kneadingPos f c = rZero := congr_arg Prod.snd hfull
  have hLU_eq : ∀ x ∈ Icc 0 1,
      piNegTwo (lowerItinerary f c x) = piNegTwo (upperItinerary f c x) := fun x hx ↦ by
    by_cases hxC : x ∈ precriticalSet f c
    · obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hxC
      have hLU := hD.lower_upper_itinerary_of_mem_precriticalLevel k hk
      rcases Nat.even_or_odd k with he | ho
      · obtain ⟨h1, h2⟩ := hLU.1 he
        rw [h1, h2, hkN, hkP, piNegTwo_prependWord_ellZero_eq_rZero]
      · obtain ⟨h1, h2⟩ := hLU.2 ho
        rw [h1, h2, hkN, hkP, (piNegTwo_prependWord_ellZero_eq_rZero _ _).symm]
    · rw [hD.lowerItinerary_eq_itinerary ⟨hx, hxC⟩, hD.upperItinerary_eq_itinerary ⟨hx, hxC⟩]
  have hsm01 : StrictMonoOn (fun x ↦ piNegTwo (lowerItinerary f c x)) (Icc 0 1) := by
    intro x hx y hy hxy
    dsimp only
    rw [hLU_eq x hx]
    let z := (x + y) / 2
    have hz01 : z ∈ Icc 0 1 := ⟨by dsimp [z]; linarith [hx.1, hy.1],
      by dsimp [z]; linarith [hx.2, hy.2]⟩
    have hlt1 := hf.altLt_upper_lower_of_lt hx hz01 (by dsimp [z]; linarith)
    have hlt2 := altLt_of_altLe_of_altLt (hD.altLe_lower_upper hz01)
      (hf.altLt_upper_lower_of_lt hz01 hy (by dsimp [z]; linarith))
    refine lt_of_le_of_ne (piNegTwo_mono (altLe_of_altLt (altLt_trans hlt1 hlt2))) fun hpi ↦ ?_
    have hne_seq : upperItinerary f c x ≠ lowerItinerary f c y :=
      fun hxy_eq ↦ altLt_irrefl _ (hxy_eq ▸ altLt_trans hlt1 hlt2)
    obtain ⟨n, w, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := eq_prependWord_ellZero_rZero_of_piNegTwo_eq hne_seq hpi
    · rw [hu] at hlt1; rw [hv] at hlt2
      have hpref := prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hlt1)
        (altLe_of_altLt hlt2) (by rw [prefixWord_prependWord, prefixWord_prependWord])
      rw [← prependWord_prefixWord_shift (lowerItinerary f c z) n, hpref,
        prefixWord_prependWord] at hlt1 hlt2
      rcases Nat.even_or_odd n with he | ho
      · rw [altLt_prependWord_iff_of_even he] at hlt1 hlt2
        exact not_exists_altLt_between_ellZero_rZero ⟨_, hlt1, hlt2⟩
      · rw [altLt_prependWord_iff_of_odd ho] at hlt1 hlt2
        exact altLt_asymm altLt_ellZero_rZero (altLt_trans hlt2 hlt1)
    · rw [hu] at hlt1; rw [hv] at hlt2
      have hpref := prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hlt1)
        (altLe_of_altLt hlt2) (by rw [prefixWord_prependWord, prefixWord_prependWord])
      rw [← prependWord_prefixWord_shift (lowerItinerary f c z) n, hpref,
        prefixWord_prependWord] at hlt1 hlt2
      rcases Nat.even_or_odd n with he | ho
      · rw [altLt_prependWord_iff_of_even he] at hlt1 hlt2
        exact altLt_asymm altLt_ellZero_rZero (altLt_trans hlt1 hlt2)
      · rw [altLt_prependWord_iff_of_odd ho] at hlt1 hlt2
        exact not_exists_altLt_between_ellZero_rZero ⟨_, hlt2, hlt1⟩
  let Hfun : ℝ → ℝ := fun x ↦ piNegTwo (lowerItinerary f c (x - ⌊x⌋)) + (⌊x⌋ : ℝ)
  have hH_add1 : ∀ x : ℝ, Hfun (x + 1) = Hfun x + 1 := fun x ↦ by
    change piNegTwo (lowerItinerary f c (x + 1 - ⌊x + 1⌋)) + (⌊x + 1⌋ : ℝ) =
      piNegTwo (lowerItinerary f c (x - ⌊x⌋)) + (⌊x⌋ : ℝ) + 1
    rw [Int.floor_add_one]; push_cast
    rw [show x + 1 - ((⌊x⌋ : ℝ) + 1) = x - ⌊x⌋ by ring]; ring
  have hH_add_int : ∀ (x : ℝ) (k : ℤ), Hfun (x + k) = Hfun x + (k : ℝ) := fun x k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      push_cast at ih ⊢
      rw [show x + ((m : ℝ) + 1) = (x + m) + 1 by ring, hH_add1, ih]; ring
    | pred m ih =>
      push_cast at ih ⊢
      have h := hH_add1 (x + (-(m : ℝ) - 1))
      rw [show x + (-(m : ℝ) - 1) + 1 = x + -(m : ℝ) by ring, ih] at h; linarith
  have hH0 : Hfun 0 = 0 := by
    change piNegTwo (lowerItinerary f c (0 - ⌊(0 : ℝ)⌋)) + (⌊(0 : ℝ)⌋ : ℝ) = 0
    rw [Int.floor_zero, Int.cast_zero, sub_zero, add_zero, hD.lowerItinerary_zero, piNegTwo_eZero]
  have hH_Icc : ∀ x ∈ Icc (0 : ℝ) 1, Hfun x = piNegTwo (lowerItinerary f c x) := fun x hx ↦ by
    rcases hx.2.eq_or_lt with rfl | hlt
    · have h := hH_add1 0; rw [zero_add, hH0, zero_add] at h
      rw [h, hD.lowerItinerary_one, piNegTwo_eOne]
    · have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, hlt⟩
      change piNegTwo (lowerItinerary f c (x - ⌊x⌋)) + (⌊x⌋ : ℝ) = piNegTwo (lowerItinerary f c x)
      rw [hfl, Int.cast_zero, sub_zero, add_zero]
  have hH_sm : StrictMono Hfun := by
    intro a b hab
    let ka : ℤ := ⌊a⌋
    let kb : ℤ := ⌊b⌋
    have ha_fr : a - ka ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le a), by linarith [Int.lt_floor_add_one a]⟩
    have hb_fr : b - kb ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le b), by linarith [Int.lt_floor_add_one b]⟩
    have ea : Hfun a = piNegTwo (lowerItinerary f c (a - ka)) + (ka : ℝ) := rfl
    have eb : Hfun b = piNegTwo (lowerItinerary f c (b - kb)) + (kb : ℝ) := rfl
    rcases eq_or_lt_of_le (Int.floor_mono hab.le) with hkeq | hklt
    · have hkb : kb = ka := hkeq.symm
      have hb_fr' : b - ka ∈ Icc (0 : ℝ) 1 := hkb ▸ hb_fr
      have eb' : Hfun b = piNegTwo (lowerItinerary f c (b - ka)) + (ka : ℝ) := hkb ▸ eb
      rw [ea, eb']
      linarith [hsm01 ha_fr hb_fr' (by linarith)]
    · have h1 : piNegTwo (lowerItinerary f c (a - ka)) < 1 := by
        have hlt1 : a - ka < 1 := by linarith [Int.lt_floor_add_one a]
        simpa [hD.lowerItinerary_one] using hsm01 ha_fr ⟨zero_le_one, le_rfl⟩ hlt1
      have h2 : 0 ≤ piNegTwo (lowerItinerary f c (b - kb)) := piNegTwo_nonneg _
      have hk_cast : (ka : ℝ) + 1 ≤ (kb : ℝ) := by exact_mod_cast (by omega : ka + 1 ≤ kb)
      linarith
  have hH_surj : Surjective Hfun := by
    intro y
    let ky : ℤ := ⌊y⌋
    let r : ℝ := y - ky
    have hr01 : r ∈ Icc 0 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le y), by linarith [Int.lt_floor_add_one y]⟩
    let ω := lowerItinerary negDoublingMap (1 / 2) r
    have hω_mem : ω ∈ kneadingSpace f c := by
      rw [hD.kneadingSpace_eq_omegaSpace, hkN, hkP, omegaSpace_ellZero_rZero_eq_univ]
      exact mem_univ ω
    obtain ⟨x, hx01, hωx⟩ := hω_mem
    have hHx : Hfun x = r := by
      rw [hH_Icc x hx01]
      rcases hωx with heq | heq
      · rw [← heq]; exact piNegTwo_lowerItinerary_negDoublingMap hr01
      · rw [hLU_eq x hx01, ← heq]; exact piNegTwo_lowerItinerary_negDoublingMap hr01
    exact ⟨x + ky, by rw [hH_add_int, hHx]; dsimp [r]; ring⟩
  let H : CircleDeg1Lift := ⟨⟨Hfun, hH_sm.monotone⟩, hH_add1⟩
  refine ⟨H, ⟨hH_sm.injective, hH_surj⟩, hH0,
    fun x hx ↦ ⟨hH_Icc x hx, (hH_Icc x hx).trans (hLU_eq x hx)⟩, fun x ↦ ?_⟩
  let k : ℤ := ⌊x⌋
  let u : ℝ := x - k
  have hu01 : u ∈ Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  have hx_eq : x = u + k := by dsimp [u]; ring
  have hstep_u : Hfun (blowUpCircleLift f c u) = 1 - 2 * Hfun u := by
    rw [hf.blowUpCircleLift_of_eq_full_mem_Icc hfull hu01]
    rcases hu01.1.eq_or_lt with h0u | hu_pos
    · rw [← h0u, ite_eq_left hD.c_pos, hD.map_zero, hH_Icc 1 ⟨zero_le_one, le_rfl⟩,
        hD.lowerItinerary_one, piNegTwo_eOne, hH0]; ring
    · rcases hu01.2.eq_or_lt with h1u | hu_lt1
      · rw [h1u, ite_eq_right (not_lt_of_ge hD.c_lt_one.le), ite_eq_right hD.c_lt_one.ne',
          hD.map_one, zero_sub]
        have hm1 := hH_add_int 0 (-1)
        rw [zero_add, hH0, Int.cast_neg, Int.cast_one, zero_add] at hm1
        have hp1 := hH_add1 0; rw [zero_add, hH0, zero_add] at hp1
        rw [hm1, hp1]; ring
      · rcases lt_trichotomy u c with huc | huc_eq | huc
        · rw [ite_eq_left huc, hH_Icc (f u) (hD.mapsTo hu01), hLU_eq (f u) (hD.mapsTo hu01),
            hD.upperItinerary_apply_eq_shift_lower ⟨hu_pos, hu_lt1⟩ huc.ne, hH_Icc u hu01]
          have hrec := piNegTwo_eq_head_shift (lowerItinerary f c u)
          rw [hD.lowerItinerary_zero_eq_one ⟨hu_pos, huc.le⟩, Sym.toReal_one] at hrec
          linarith
        · rw [huc_eq, ite_eq_right (lt_irrefl c), ite_eq_left rfl, hH0,
            hH_Icc c hD.c_mem_Icc, ← kneadingNeg_def, hkN, piNegTwo_ellZero]; ring
        · rw [ite_eq_right (not_lt_of_gt huc), ite_eq_right huc.ne']
          have hsub1 := hH_add_int (f u) (-1)
          rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at hsub1
          rw [hsub1, hH_Icc (f u) (hD.mapsTo hu01),
            hD.lowerItinerary_apply_eq_shift_upper ⟨hu_pos, hu_lt1⟩ huc.ne',
            hH_Icc u hu01, hLU_eq u hu01]
          have hrec := piNegTwo_eq_head_shift (upperItinerary f c u)
          rw [hD.upperItinerary_zero_eq_two ⟨huc.le, hu_lt1⟩, Sym.toReal_two] at hrec
          linarith
  change Hfun (blowUpCircleLift f c x) = 1 - 2 * Hfun x
  rw [hx_eq, blowUpCircleLift_add_int f c u k, show blowUpCircleLift f c u - 2 * (k : ℝ) =
    blowUpCircleLift f c u + ((-2 * k : ℤ) : ℝ) by push_cast; ring,
    hH_add_int (blowUpCircleLift f c u) (-2 * k), hH_add_int u k, hstep_u]
  push_cast; ring

/-- For every expansive decreasing Lorenz map, `blowUpCircleMap f c` is positively expansive on
`UnitAddCircle`. -/
theorem isPositivelyExpansive_blowUpCircleMap (hf : IsExpansiveDecreasingLorenzMap f c) :
    Dynamics.IsPositivelyExpansive (blowUpCircleMap f c) := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · obtain ⟨H, hbij, _, _, hsemi⟩ := hf.full_case_itinerary_conj hfull
    let e : UnitAddCircle ≃ₜ UnitAddCircle := H.toHomeomorphOfBijective hbij
    refine (Dynamics.isPositivelyExpansive_iff_of_homeomorph_compactSpace (h := e) ?_).mpr
      isPositivelyExpansive_mNegTwo
    intro z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [CircleDeg1Lift.coe_toHomeomorphOfBijective, blowUpCircleMap_coe,
      CircleDeg1Lift.toCircle_coe, CircleDeg1Lift.toCircle_coe, mNegTwo_coe, hsemi x,
      show (1 - 2 * H x : ℝ) = -2 * H x + (1 : ℤ) by push_cast; ring,
      UnitAddCircle.coe_add_int]
  · set L := blowUpLength f c
    set γ := blowUpGamma f c
    set s := 2 * L - γ * (L - 1)
    have hL_gt1 : 1 < L := hf.one_lt_blowUpLength hfull
    have hγ_gt1 : 1 < γ := one_lt_blowUpGamma f c
    have hγ_lt2 : γ < 2 := blowUpGamma_lt_two f c
    have hs_gt2 : 2 < s := by
      have : s - 2 = (2 - γ) * (L - 1) := by dsimp [s]; ring
      nlinarith
    have hs_pos : 0 < s := by linarith
    let ξ : ℝ := 1 / (8 * s)
    have hdist_exp : Dynamics.IsDistanceExpandingAtScale (blowUpCircleMap f c) ξ γ := by
      refine ⟨by dsimp [ξ]; positivity, hγ_gt1, fun z₁ z₂ hz ↦ ?_⟩
      let x₁ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z₁ : ℝ)
      have hx₁_coe : (x₁ : UnitAddCircle) = z₁ := AddCircle.coe_equivIco
      let x₂ : ℝ := Dynamics.circleNearestLift x₁ z₂
      have hx₂_coe : (x₂ : UnitAddCircle) = z₂ := Dynamics.coe_circleNearestLift x₁ z₂
      have hdist_eq : |x₂ - x₁| = dist z₁ z₂ := by
        rw [← Real.dist_eq, Dynamics.dist_circleNearestLift_self x₁ z₂, hx₁_coe, dist_comm]
      obtain ⟨hlo, hhi⟩ := hf.nonfull_lift_bounds_all hfull x₂ x₁
      have hle_half : |blowUpCircleLift f c x₂ - blowUpCircleLift f c x₁| ≤ 1 / 2 := by
        have hlt : s * |x₂ - x₁| < s * (2 * ξ) := by
          rw [hdist_eq]; exact mul_lt_mul_of_pos_left hz hs_pos
        have h2ξ : s * (2 * ξ) = 1 / 4 := by dsimp [ξ]; field_simp; ring
        linarith
      have hrhs : dist (blowUpCircleMap f c z₁) (blowUpCircleMap f c z₂) =
          |blowUpCircleLift f c x₂ - blowUpCircleLift f c x₁| := by
        rw [← hx₁_coe, ← hx₂_coe, blowUpCircleMap_coe, blowUpCircleMap_coe, dist_comm,
          UnitAddCircle.dist_coe_eq_abs_of_le_half hle_half]
      rw [hrhs, ← hdist_eq]
      exact hlo
    exact ⟨ξ, hdist_exp.isPositivelyExpansiveWith⟩

/-- Unified Hubbard–Sparrow blow-up completion theorem:
`blowUpCircleMap f c` is a positively expansive continuous orientation-reversing degree-`(-2)`
circle covering fixing `0`, and on `[0, L]` the collapse `blowUpCollapse f c` semiconjugates the
exterior branches `blowUpExtLeft` and `blowUpExtRight` to `f` with critical limits `limLeft f c`
and `limRight f c` while mapping nonfull precritical fibers `J_x` (`x ∈ C_k`, `k ≥ 1`) affinely and
orientation-reversingly onto `J_{f x}`. -/
theorem blowUp_completion (hf : IsExpansiveDecreasingLorenzMap f c) :
    IsOrientationReversingDegNegTwoCovering (blowUpCircleMap f c) ∧
    Dynamics.IsPositivelyExpansive (blowUpCircleMap f c) ∧
    blowUpCircleMap f c 0 = 0 ∧
    ((∀ t ∈ Ico 0 (blowUpLeft f c c),
        blowUpCollapse f c (blowUpExtLeft f c t) = f (blowUpCollapse f c t)) ∧
      blowUpCollapse f c (blowUpExtLeft f c (blowUpLeft f c c)) = limLeft f c ∧
      (∀ t ∈ Ioc (blowUpRight f c c) (blowUpLength f c),
        blowUpCollapse f c (blowUpExtRight f c t) = f (blowUpCollapse f c t)) ∧
      blowUpCollapse f c (blowUpExtRight f c (blowUpRight f c c)) = limRight f c) ∧
    ((kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero) →
      ∀ {k : ℕ}, 1 ≤ k → ∀ {x : ℝ}, x ∈ precriticalLevel f c k →
        (x < c → StrictAnti (blowUpExtLeft f c) ∧
          blowUpExtLeft f c '' Icc (blowUpLeft f c x) (blowUpRight f c x) =
            Icc (blowUpLeft f c (f x)) (blowUpRight f c (f x))) ∧
        (c < x → StrictAnti (blowUpExtRight f c) ∧
          blowUpExtRight f c '' Icc (blowUpLeft f c x) (blowUpRight f c x) =
            Icc (blowUpLeft f c (f x)) (blowUpRight f c (f x)))) :=
  ⟨hf.isOrientationReversingDegNegTwoCovering_blowUpCircleMap,
    hf.isPositivelyExpansive_blowUpCircleMap,
    hf.blowUpCircleMap_zero,
    hf.blowUpCollapse_comp_extBranches,
    fun hfull {_} hk {_} hx ↦
      let ⟨hL, hR⟩ := hf.image_blowUpExtBranch_precritical_fiber hfull hk hx
      ⟨fun hxc ↦ ⟨(hL hxc).1, (hL hxc).2.2.2⟩, fun hcx ↦ ⟨(hR hcx).1, (hR hcx).2.2.2⟩⟩⟩

end IsExpansiveDecreasingLorenzMap

end Papers.arxiv_2610_03327
