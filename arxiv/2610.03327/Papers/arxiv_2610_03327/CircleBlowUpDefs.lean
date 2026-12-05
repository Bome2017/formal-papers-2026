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

public import Papers.arxiv_2610_03327.NegDoublingOpen
public import Papers.arxiv_2610_03327.CantorMooreQuotient

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hubbard–Sparrow Interval Insertion Definitions, Growth Bounds, and Coordinate Sums

This module develops, in Lean with standard axioms, the foundational definitions and series
identities for the Hubbard–Sparrow interval-insertion blow-up of a topologically expansive
decreasing Lorenz map $f$ on $[0, 1]$: first-visit depths on the precritical set $C(f)$, the
sub-exponential bound on $\# C_k$ in the nonfull case, existence and canonical choice of the
insertion expansion parameter $\gamma \in (1, 2)$, total inserted length $L$, cumulative left and
right coordinates $e_-(x), e_+(x)$, the monotone collapse $\pi : [0, L] \to [0, 1]$ (with its
unit-rescaled version on $[0, 1]$), the exterior branches $\widetilde{f}_\pm$, and the basic
endpoint, jump, and tail-sum identities.

## Main declarations

* `Papers.arxiv_2610_03327.firstVisitTime`, `blowUpGamma`, `blowUpLength`: first-visit depth to
  the critical point on $C(f)$, sub-exponential bound on $\# C_k$ in the nonfull case, canonical
  insertion parameter $\gamma \in (1, 2)$, and total blow-up length $L$.
* `Papers.arxiv_2610_03327.blowUpLeft`, `blowUpRight`, `blowUpCollapse`, `blowUpUnitCollapse`,
  `blowUpExtLeft`, `blowUpExtRight`: cumulative left/right inserted coordinates on $[0, L]$,
  monotone collapse $\pi$, unit-rescaled collapse on $[0, 1]$, exterior branches, and algebraic
  jump/tail-sum identities.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 3.3: `firstVisitTime`,
    `IsDecreasingLorenzMap.exists_natCard_precriticalLevel_bound`,
    `IsExpansiveDecreasingLorenzMap.exists_blowUpGamma_summable`, `blowUpGamma`, `blowUpLength`,
    `blowUpLeft`, `blowUpRight`, `blowUpCollapse`, `blowUpUnitCollapse`, `blowUpExtLeft`,
    `blowUpExtRight`, and cumulative coordinate sum identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. First-visit depth, growth bound on `#C_k`, `blowUpGamma`, and `blowUpLength` -/

/-- Distinct first-visit precritical levels `precriticalLevel f c k` are pairwise disjoint. -/
theorem pairwiseDisjoint_precriticalLevel (f : ℝ → ℝ) (c : ℝ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (precriticalLevel f c) := by
  intro k₁ _ k₂ _ hne
  change Disjoint (precriticalLevel f c k₁) (precriticalLevel f c k₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hx₂.2.1 k₁ hlt hx₁.2.2
  · exact hx₁.2.1 k₂ hgt hx₂.2.2

/-- First-visit depth to the critical point `c` under iterates of `f` for `x ∈ precriticalSet f c`
(and `0` outside `precriticalSet f c`). -/
noncomputable def firstVisitTime (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℕ :=
  @dite _ (x ∈ precriticalSet f c) (Classical.propDecidable _)
    (fun hx ↦ @Nat.find _ (Classical.decPred _) (mem_precriticalSet_iff.mp hx))
    (fun _ ↦ 0)

theorem firstVisitTime_def (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    firstVisitTime f c x =
      @dite _ (x ∈ precriticalSet f c) (Classical.propDecidable _)
        (fun hx ↦ @Nat.find _ (Classical.decPred _) (mem_precriticalSet_iff.mp hx))
        (fun _ ↦ 0) := rfl

/-- Every `x ∈ precriticalSet f c` belongs to `precriticalLevel f c (firstVisitTime f c x)`. -/
theorem mem_precriticalLevel_firstVisitTime {f : ℝ → ℝ} {c x : ℝ}
    (hx : x ∈ precriticalSet f c) :
    x ∈ precriticalLevel f c (firstVisitTime f c x) := by
  classical
  rw [firstVisitTime_def, dite_eq_left_of_eq_true (eq_true hx)]
  exact @Nat.find_spec _ (Classical.decPred _) (mem_precriticalSet_iff.mp hx)

/-- On `precriticalLevel f c k`, `firstVisitTime f c x` equals `k`. -/
theorem firstVisitTime_eq_of_mem_precriticalLevel {f : ℝ → ℝ} {c x : ℝ} {k : ℕ}
    (hx : x ∈ precriticalLevel f c k) :
    firstVisitTime f c x = k := by
  have hxC : x ∈ precriticalSet f c := mem_precriticalSet_iff.mpr ⟨k, hx⟩
  have hm := mem_precriticalLevel_firstVisitTime hxC
  by_contra hne
  exact Set.disjoint_left.mp
    (pairwiseDisjoint_precriticalLevel f c trivial trivial hne) hm hx

/-- At `c ∈ [0, 1]`, `firstVisitTime f c c = 0`. -/
@[simp]
theorem firstVisitTime_self {f : ℝ → ℝ} {c : ℝ} (hc : c ∈ Icc 0 1) :
    firstVisitTime f c c = 0 :=
  firstVisitTime_eq_of_mem_precriticalLevel (by rw [precriticalLevel_zero hc]; exact rfl)

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Every point of `precriticalSet f c` lies strictly inside `(0, 1)`. -/
theorem mem_Ioo_of_mem_precriticalSet (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ precriticalSet f c) : x ∈ Ioo 0 1 := by
  obtain ⟨_ | k, hk⟩ := mem_precriticalSet_iff.mp hx
  · rw [hf.precriticalLevel_zero, mem_singleton_iff] at hk
    exact hk ▸ hf.c_mem_Ioo
  · exact (hf.mem_Ioo_of_mem_precriticalLevel_succ hk).1

/-- The critical point `c` belongs to `precriticalSet f c`. -/
theorem c_mem_precriticalSet (hf : IsDecreasingLorenzMap f c) : c ∈ precriticalSet f c :=
  mem_precriticalSet_iff.mpr ⟨0, by rw [hf.precriticalLevel_zero]; exact rfl⟩

/-- For `x ∈ precriticalSet f c` with `x ≠ c`, `firstVisitTime f c x = firstVisitTime f c (f x) + 1`
and `f x ∈ precriticalSet f c`. -/
theorem firstVisitTime_eq_succ_of_ne (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ precriticalSet f c) (hxc : x ≠ c) :
    f x ∈ precriticalSet f c ∧ firstVisitTime f c x = firstVisitTime f c (f x) + 1 := by
  have hx_mem := mem_precriticalLevel_firstVisitTime hx
  cases hk : firstVisitTime f c x with
  | zero =>
    rw [hk, hf.precriticalLevel_zero, mem_singleton_iff] at hx_mem
    exact (hxc hx_mem).elim
  | succ m =>
    rw [hk] at hx_mem
    have hfx : f x ∈ precriticalLevel f c m := (hf.mem_precriticalLevel_succ_iff.mp hx_mem).2.2
    exact ⟨mem_precriticalSet_iff.mpr ⟨m, hfx⟩,
      by rw [firstVisitTime_eq_of_mem_precriticalLevel hfx]⟩

/-- Each point of `precriticalLevel f c k` is uniquely determined by its length-`k` branch
itinerary `prefixWord (itinerary f c x) k`. -/
theorem injOn_prefixWord_itinerary_precriticalLevel (hf : IsDecreasingLorenzMap f c) :
    ∀ k : ℕ, InjOn (fun x ↦ prefixWord (itinerary f c x) k) (precriticalLevel f c k)
  | 0 => by
    rw [hf.precriticalLevel_zero]
    exact injOn_singleton _ _
  | k + 1 => fun x hx y hy hpref ↦ by
    obtain ⟨hxIcc, hxc, hfx⟩ := hf.mem_precriticalLevel_succ_iff.mp hx
    obtain ⟨hyIcc, hyc, hfy⟩ := hf.mem_precriticalLevel_succ_iff.mp hy
    have h0 : itinerary f c x 0 = itinerary f c y 0 :=
      prefixWord_eq_iff.mp hpref 0 (Nat.zero_lt_succ k)
    have htail : prefixWord (itinerary f c (f x)) k = prefixWord (itinerary f c (f y)) k := by
      refine prefixWord_eq_iff.mpr fun j hj ↦ ?_
      have hj' := prefixWord_eq_iff.mp hpref (j + 1) (Nat.succ_lt_succ hj)
      rw [← shift_one_itinerary f c x, ← shift_one_itinerary f c y, shift_apply, shift_apply,
        add_comm 1 j]
      exact hj'
    have hfxy : f x = f y := hf.injOn_prefixWord_itinerary_precriticalLevel k hfx hfy htail
    rcases Sym.eq_one_or_eq_two (itinerary f c x 0) with hx0 | hx0
    · have hy0 : itinerary f c y 0 = .one := h0 ▸ hx0
      exact hf.strictAntiOn_left.injOn ⟨hxIcc.1, itinerary_zero_eq_one_iff.mp hx0⟩
        ⟨hyIcc.1, itinerary_zero_eq_one_iff.mp hy0⟩ hfxy
    · have hy0 : itinerary f c y 0 = .two := h0 ▸ hx0
      exact hf.strictAntiOn_right.injOn
        ⟨lt_of_le_of_ne (itinerary_zero_eq_two_iff.mp hx0) hxc.symm, hxIcc.2⟩
        ⟨lt_of_le_of_ne (itinerary_zero_eq_two_iff.mp hy0) hyc.symm, hyIcc.2⟩ hfxy

private theorem exists_forbidden_word_of_ne_full (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    ∃ p : ℕ, 1 ≤ p ∧ ∃ v : Fin p → Sym, ∀ k : ℕ, ∀ x ∈ precriticalLevel f c k,
      ∀ m : ℕ, m + p ≤ k → (fun i : Fin p ↦ itinerary f c x (m + i.1)) ≠ v := by
  have hnot_both : ¬ (kneadingNeg f c = ellZero ∧ kneadingPos f c = rZero) :=
    fun ⟨h1, h2⟩ ↦ hfull (Prod.ext h1 h2)
  have hgap : ∃ u₀ : ℕ → Sym, inAltIoo (kneadingNeg f c) (kneadingPos f c) u₀ := by
    have ha_le := altLe_ellZero_of_head_one hf.kneadingNeg_zero
    have hb_le := altLe_rZero_of_head_two hf.kneadingPos_zero
    by_cases ha_eq : kneadingNeg f c = ellZero
    · refine ⟨rZero, altLt_of_altLe_of_altLt ha_le altLt_ellZero_rZero, ?_⟩
      exact altLt_iff_altLe_and_ne.mpr ⟨hb_le, fun h ↦ hnot_both ⟨ha_eq, h.symm⟩⟩
    · exact ⟨ellZero, altLt_iff_altLe_and_ne.mpr ⟨ha_le, ha_eq⟩,
        altLt_of_altLt_of_altLe altLt_ellZero_rZero hb_le⟩
  obtain ⟨u₀, hlt₁, hlt₂⟩ := hgap
  obtain ⟨M₁, hM₁⟩ := exists_prefix_of_altLt hlt₁
  obtain ⟨M₂, hM₂⟩ := exists_prefix_of_altLt hlt₂
  let p : ℕ := max M₁ (max M₂ 1)
  have hp1 : 1 ≤ p := (le_max_right M₂ 1).trans (le_max_right M₁ _)
  have hpM₁ : M₁ ≤ p := le_max_left M₁ _
  have hpM₂ : M₂ ≤ p := (le_max_left M₂ 1).trans (le_max_right M₁ _)
  refine ⟨p, hp1, prefixWord u₀ p, fun k x hx m hmp hblock ↦ ?_⟩
  let ω := lowerItinerary f c x
  have hω_mem : ω ∈ omegaSpace (kneadingNeg f c) (kneadingPos f c) :=
    hf.kneadingSpace_subset_omegaSpace (hf.lowerItinerary_mem_kneadingSpace hx.1)
  have hpref_k : prefixWord ω k = prefixWord (itinerary f c x) k := by
    have hLU := hf.lower_upper_itinerary_of_mem_precriticalLevel k hx
    rcases Nat.even_or_odd k with he | ho
    · dsimp [ω]; rw [(hLU.1 he).1, prefixWord_prependWord]
    · dsimp [ω]; rw [(hLU.2 ho).1, prefixWord_prependWord]
  have hshift_pref : prefixWord (shift m ω) p = prefixWord u₀ p := by
    ext i
    have hmi : m + i.1 < k := by omega
    have h1 : ω (m + i.1) = itinerary f c x (m + i.1) :=
      prefixWord_eq_iff.mp hpref_k (m + i.1) hmi
    rw [prefixWord_apply, shift_apply, h1]
    exact congr_fun hblock i
  have hsub₁ : prefixWord (shift m ω) M₁ = prefixWord u₀ M₁ :=
    prefixWord_eq_iff.mpr fun j hj ↦ prefixWord_eq_iff.mp hshift_pref j (hj.trans_le hpM₁)
  have hsub₂ : prefixWord (shift m ω) M₂ = prefixWord u₀ M₂ :=
    prefixWord_eq_iff.mpr fun j hj ↦ prefixWord_eq_iff.mp hshift_pref j (hj.trans_le hpM₂)
  exact hω_mem m ⟨hM₁ _ _ rfl hsub₁, hM₂ _ _ hsub₂ rfl⟩

/-- Sub-exponential block bound on `#C_k` when `(k_-(f), k_+(f)) ≠ (ellZero, rZero)`: there exists
`p ≥ 1` such that `Nat.card (precriticalLevel f c k) ≤ (2 ^ p - 1) ^ (k / p) * 2 ^ (k % p)` for all
`k : ℕ`. -/
theorem exists_natCard_precriticalLevel_bound (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ k : ℕ,
      Nat.card (precriticalLevel f c k) ≤ (2 ^ p - 1) ^ (k / p) * 2 ^ (k % p) := by
  obtain ⟨p, hp, v, hv⟩ := hf.exists_forbidden_word_of_ne_full hfull
  refine ⟨p, hp, fun k ↦ ?_⟩
  let q := k / p
  let r := k % p
  have hk_eq : p * q + r = k := Nat.div_add_mod k p
  let GoodBlock := {u : Fin p → Sym // u ≠ v}
  let Target := (Fin q → GoodBlock) × (Fin r → Sym)
  let enc : precriticalLevel f c k → Target := fun x ↦
    (fun j ↦ ⟨fun i ↦ itinerary f c x.1 (p * j.1 + i.1),
        hv k x.1 x.2 (p * j.1) (by
          have hj : p * j.1 + p ≤ p * q := by
            simpa [Nat.mul_succ] using Nat.mul_le_mul_left p j.2
          omega)⟩,
     fun i ↦ itinerary f c x.1 (p * q + i.1))
  have henc_inj : Injective enc := by
    intro x y hxy
    have h1 := congr_arg Prod.fst hxy
    have h2 := congr_arg Prod.snd hxy
    refine Subtype.ext (hf.injOn_prefixWord_itinerary_precriticalLevel k x.2 y.2 ?_)
    refine prefixWord_eq_iff.mpr fun t ht ↦ ?_
    by_cases htp : t < p * q
    · have hdiv_lt : t / p < q := (Nat.div_lt_iff_lt_mul hp).mpr (mul_comm p q ▸ htp)
      have hmod_lt : t % p < p := Nat.mod_lt t hp
      have hblk := congr_arg Subtype.val (congr_fun h1 ⟨t / p, hdiv_lt⟩)
      have hcoord : itinerary f c x.1 (p * (t / p) + t % p) =
          itinerary f c y.1 (p * (t / p) + t % p) := congr_fun hblk ⟨t % p, hmod_lt⟩
      rwa [Nat.div_add_mod t p] at hcoord
    · have hge : p * q ≤ t := not_lt.mp htp
      have hrem_lt : t - p * q < r := by omega
      have hcoord : itinerary f c x.1 (p * q + (t - p * q)) =
          itinerary f c y.1 (p * q + (t - p * q)) := congr_fun h2 ⟨t - p * q, hrem_lt⟩
      rwa [show p * q + (t - p * q) = t by omega] at hcoord
  have hcard_word : Fintype.card (Fin p → Sym) = 2 ^ p := by simp [card_sym]
  have hcard_good : Fintype.card GoodBlock = 2 ^ p - 1 := by
    have hcompl := Fintype.card_subtype_compl (α := Fin p → Sym) (· = v)
    simp [GoodBlock, hcompl, hcard_word]
  have hcard_target : Nat.card Target = (2 ^ p - 1) ^ q * 2 ^ r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      hcard_good, Fintype.card_fun, Fintype.card_fin, card_sym]
  calc
    Nat.card (precriticalLevel f c k) ≤ Nat.card Target :=
      Nat.card_le_card_of_injective enc henc_inj
    _ = (2 ^ p - 1) ^ (k / p) * 2 ^ (k % p) := hcard_target

private theorem summable_pow_div_of_lt_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {p : ℕ}
    (hp : 1 ≤ p) : Summable (fun k : ℕ ↦ θ ^ (k / p)) := by
  refine summable_of_sum_range_le (fun _ ↦ pow_nonneg hθ0 _)
    (c := (p : ℝ) * (1 - θ)⁻¹) fun N ↦ ?_
  let f_inj : ℕ → ℕ × ℕ := fun k ↦ (k / p, k % p)
  have hinj : InjOn f_inj (Finset.range N) := fun a _ b _ hab ↦ by
    have h1 : a / p = b / p := congr_arg Prod.fst hab
    have h2 : a % p = b % p := congr_arg Prod.snd hab
    rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
  have himg : Finset.image f_inj (Finset.range N) ⊆ Finset.range N ×ˢ Finset.range p := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_le_self k p).trans_lt (Finset.mem_range.mp hk)),
      Finset.mem_range.mpr (Nat.mod_lt k hp)⟩
  calc
    ∑ k ∈ Finset.range N, θ ^ (k / p)
      = ∑ z ∈ Finset.image f_inj (Finset.range N), θ ^ z.1 :=
        (Finset.sum_image (f := fun z : ℕ × ℕ ↦ θ ^ z.1) hinj).symm
    _ ≤ ∑ z ∈ Finset.range N ×ˢ Finset.range p, θ ^ z.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ pow_nonneg hθ0 _
    _ = (p : ℝ) * ∑ q ∈ Finset.range N, θ ^ q := by
        rw [Finset.sum_product]
        simp [Finset.mul_sum]
    _ ≤ (p : ℝ) * (∑' q : ℕ, θ ^ q) :=
        mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hθ0 hθ1).sum_le_tsum (Finset.range N)
            fun _ _ ↦ pow_nonneg hθ0 _)
          (Nat.cast_nonneg p)
    _ = (p : ℝ) * (1 - θ)⁻¹ := by rw [tsum_geometric_of_lt_one hθ0 hθ1]

private theorem pow_gamma_bound_step {c_k p k : ℕ} {γ : ℝ} (hp : 1 ≤ p) (hγ1 : 1 < γ)
    (hγ2 : γ < 2) (hcard : c_k ≤ (2 ^ p - 1) ^ (k / p) * 2 ^ (k % p)) :
    (c_k : ℝ) * γ⁻¹ ^ k ≤ (2 / γ) ^ p * (((2 : ℝ) ^ p - 1) / γ ^ p) ^ (k / p) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have h1_le : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  have h1_le_real : (1 : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast h1_le
  have hk_card : (c_k : ℝ) ≤ ((2 : ℝ) ^ p - 1) ^ (k / p) * (2 : ℝ) ^ (k % p) := by
    have h1 : ((2 ^ p - 1 : ℕ) : ℝ) = (2 : ℝ) ^ p - 1 := by
      rw [Nat.cast_sub h1_le]; push_cast; rfl
    have hle : (c_k : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) ^ (k / p) * (2 : ℝ) ^ (k % p) := by
      exact_mod_cast hcard
    simpa [h1] using hle
  have hk_split : γ⁻¹ ^ k = (γ ^ p)⁻¹ ^ (k / p) * γ⁻¹ ^ (k % p) := by
    conv_lhs => rw [← Nat.div_add_mod k p]
    rw [pow_add, pow_mul, inv_pow]
  have hr_le : (2 : ℝ) ^ (k % p) * γ⁻¹ ^ (k % p) ≤ (2 / γ) ^ p := by
    rw [← mul_pow, ← div_eq_mul_inv]
    exact pow_le_pow_right₀ (by rw [le_div_iff₀ hγ_pos]; linarith) (Nat.mod_lt k hp).le
  have hbase : 0 ≤ ((2 : ℝ) ^ p - 1) * (γ ^ p)⁻¹ :=
    mul_nonneg (by linarith) (by positivity)
  calc
    (c_k : ℝ) * γ⁻¹ ^ k
      ≤ (((2 : ℝ) ^ p - 1) ^ (k / p) * (2 : ℝ) ^ (k % p)) *
          ((γ ^ p)⁻¹ ^ (k / p) * γ⁻¹ ^ (k % p)) := by
        rw [← hk_split]; gcongr
    _ = (((2 : ℝ) ^ p - 1) * (γ ^ p)⁻¹) ^ (k / p) * ((2 : ℝ) ^ (k % p) * γ⁻¹ ^ (k % p)) := by
        rw [mul_pow]; ring
    _ ≤ (((2 : ℝ) ^ p - 1) / γ ^ p) ^ (k / p) * (2 / γ) ^ p := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hr_le (pow_nonneg hbase _)
    _ = (2 / γ) ^ p * (((2 : ℝ) ^ p - 1) / γ ^ p) ^ (k / p) := mul_comm _ _

/-- When `(k_-(f), k_+(f)) ≠ (ellZero, rZero)`, there exists `γ ∈ (1, 2)` such that
`∑' k, #C_k * γ⁻¹ ^ k` is summable. -/
theorem exists_gamma_mem_Ioo_summable (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    ∃ γ ∈ Ioo (1 : ℝ) 2,
      Summable (fun k : ℕ ↦ (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k) := by
  obtain ⟨p, hp, hcard⟩ := hf.exists_natCard_precriticalLevel_bound hfull
  have hpow_lt : (2 : ℝ) ^ p - 1 < (2 : ℝ) ^ p := by linarith
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ p) 2 := (continuous_pow p).continuousAt
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpow_lt))
  let γ : ℝ := 2 - min (δ / 2) (1 / 2)
  have hγ_mem : γ ∈ Ioo (1 : ℝ) 2 :=
    ⟨by dsimp [γ]; linarith [min_le_right (δ / 2) (1 / 2)],
     by dsimp [γ]; linarith [lt_min (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 2)]⟩
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_mem.1
  have hγ_pow : (2 : ℝ) ^ p - 1 < γ ^ p := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : 2 - γ = min (δ / 2) (1 / 2) := by dsimp [γ]; ring
    rw [abs_sub_comm, h1, abs_of_pos (lt_min (half_pos hδ_pos) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let θ : ℝ := ((2 : ℝ) ^ p - 1) / γ ^ p
  have h2p_ge : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
  have hθ_nonneg : 0 ≤ θ := div_nonneg (by linarith) (pow_nonneg hγ_pos.le p)
  have hθ_lt_one : θ < 1 := (div_lt_one (pow_pos hγ_pos p)).mpr hγ_pow
  have hdiv_sum : Summable (fun k : ℕ ↦ θ ^ (k / p)) :=
    summable_pow_div_of_lt_one hθ_nonneg hθ_lt_one hp
  exact ⟨γ, hγ_mem, Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ pow_gamma_bound_step hp hγ_mem.1 hγ_mem.2 (hcard k)) (hdiv_sum.mul_left _)⟩

end IsDecreasingLorenzMap

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- For a nonfull topologically expansive decreasing Lorenz map, there exists `γ ∈ (1, 2)` such
that `∑' k, #C_k * γ⁻¹ ^ k` is summable. -/
theorem exists_blowUpGamma_summable (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    ∃ γ ∈ Ioo (1 : ℝ) 2,
      Summable (fun k : ℕ ↦ (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k) :=
  hf.isDecreasingLorenzMap.exists_gamma_mem_Ioo_summable hfull

end IsExpansiveDecreasingLorenzMap

/-- Canonical interval-insertion expansion factor `γ ∈ (1, 2)` for `(f, c)`: chooses a summable
parameter in `(1, 2)` when `(k_-(f), k_+(f)) ≠ (ellZero, rZero)` and defaults to `3 / 2` otherwise.
-/
noncomputable def blowUpGamma (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  @dite _ ((kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero) ∧
      ∃ γ ∈ Ioo (1 : ℝ) 2,
        Summable (fun k : ℕ ↦ (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k))
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.2)
    (fun _ ↦ 3 / 2)

theorem blowUpGamma_def (f : ℝ → ℝ) (c : ℝ) :
    blowUpGamma f c =
      @dite _ ((kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero) ∧
          ∃ γ ∈ Ioo (1 : ℝ) 2,
            Summable (fun k : ℕ ↦ (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k))
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.2)
        (fun _ ↦ 3 / 2) := rfl

/-- `blowUpGamma f c` always belongs to `(1, 2)`. -/
theorem blowUpGamma_mem_Ioo (f : ℝ → ℝ) (c : ℝ) : blowUpGamma f c ∈ Ioo (1 : ℝ) 2 := by
  classical rw [blowUpGamma_def]; split_ifs with h
  · exact (Classical.choose_spec h.2).1
  · exact ⟨by norm_num, by norm_num⟩
theorem one_lt_blowUpGamma (f : ℝ → ℝ) (c : ℝ) : 1 < blowUpGamma f c := (blowUpGamma_mem_Ioo f c).1
theorem blowUpGamma_lt_two (f : ℝ → ℝ) (c : ℝ) : blowUpGamma f c < 2 := (blowUpGamma_mem_Ioo f c).2
theorem blowUpGamma_pos (f : ℝ → ℝ) (c : ℝ) : 0 < blowUpGamma f c :=
  zero_lt_one.trans (one_lt_blowUpGamma f c)

/-- Total length `L` of the Hubbard–Sparrow blow-up interval `[0, L]`: `1` in the full case
`(kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)` and
`∑' y : precriticalSet f c, (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1` otherwise. -/
noncomputable def blowUpLength (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _) 1
    (∑' y : precriticalSet f c, (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1)
theorem blowUpLength_def (f : ℝ → ℝ) (c : ℝ) :
    blowUpLength f c =
      @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _) 1
        (∑' y : precriticalSet f c, (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1) := rfl
@[simp] theorem blowUpLength_of_eq_full {f : ℝ → ℝ} {c : ℝ}
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) : blowUpLength f c = 1 := by
  classical rw [blowUpLength_def, ite_eq_left hfull]
theorem blowUpLength_of_ne_full {f : ℝ → ℝ} {c : ℝ}
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpLength f c =
      ∑' y : precriticalSet f c, (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1 := by
  classical rw [blowUpLength_def, ite_eq_right hfull]

private noncomputable def precriticalSigmaEquiv (f : ℝ → ℝ) (c : ℝ) :
    precriticalSet f c ≃ Σ k : ℕ, precriticalLevel f c k where
  toFun y := ⟨firstVisitTime f c y.1, ⟨y.1, mem_precriticalLevel_firstVisitTime y.2⟩⟩
  invFun p := ⟨p.2.1, mem_precriticalSet_iff.mpr ⟨p.1, p.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨k, z, hz⟩
    ext
    · exact firstVisitTime_eq_of_mem_precriticalLevel hz
    · rfl

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Levelwise summability of `(blowUpGamma f c)⁻¹ ^ k * #C_k` in the nonfull case. -/
theorem summable_precriticalLevel_blowUpGamma (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    Summable (fun k : ℕ ↦
      (Nat.card (precriticalLevel f c k) : ℝ) * (blowUpGamma f c)⁻¹ ^ k) := by
  classical
  have hex : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero) ∧
      ∃ γ ∈ Ioo (1 : ℝ) 2,
        Summable (fun k : ℕ ↦ (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k) :=
    ⟨hfull, hf.exists_gamma_mem_Ioo_summable hfull⟩
  have hγ : blowUpGamma f c = Classical.choose hex.2 := by
    rw [blowUpGamma_def, dite_eq_left_of_eq_true (eq_true hex)]
  rw [hγ]
  exact (Classical.choose_spec hex.2).2

/-- Pointwise summability of `(blowUpGamma f c)⁻¹ ^ firstVisitTime f c y` on `precriticalSet f c`
together with equality to the levelwise sum. -/
theorem summable_and_blowUpLength_eq_tsum_level (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    Summable (fun y : precriticalSet f c ↦ (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1) ∧
      blowUpLength f c =
        ∑' k : ℕ, (Nat.card (precriticalLevel f c k) : ℝ) * (blowUpGamma f c)⁻¹ ^ k := by
  classical
  set γ := blowUpGamma f c
  have hγ_pos : 0 < γ := blowUpGamma_pos f c
  have hlev_sum := hf.summable_precriticalLevel_blowUpGamma hfull
  have hfin_each : ∀ k : ℕ, Finite (precriticalLevel f c k) :=
    fun k ↦ (hf.finite_precriticalLevel k).to_subtype
  let instFin : ∀ k : ℕ, Fintype (precriticalLevel f c k) :=
    fun k ↦ @Fintype.ofFinite _ (hfin_each k)
  have hhas_each : ∀ k : ℕ, HasSum (fun _ : precriticalLevel f c k ↦ γ⁻¹ ^ k)
      ((Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k) := fun k ↦ by
    let _ := instFin k
    simpa [Nat.card_eq_fintype_card, nsmul_eq_mul] using
      hasSum_fintype (fun _ : precriticalLevel f c k ↦ γ⁻¹ ^ k)
  have hsum_sig : Summable (fun p : (Σ k : ℕ, precriticalLevel f c k) ↦ γ⁻¹ ^ p.1) := by
    refine summable_of_sum_le (fun _ ↦ by positivity)
      (c := ∑' k : ℕ, (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k) fun u ↦ ?_
    let K : Finset ℕ := u.image Sigma.fst
    let U : Finset (Σ k : ℕ, precriticalLevel f c k) := K.sigma fun k ↦ @Finset.univ _ (instFin k)
    have huU : u ⊆ U := fun p hp ↦
      Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hp, @Finset.mem_univ _ (instFin p.1) p.2⟩
    calc
      ∑ p ∈ u, γ⁻¹ ^ p.1 ≤ ∑ p ∈ U, γ⁻¹ ^ p.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg huU fun _ _ _ ↦ by positivity
      _ = ∑ k ∈ K, (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        let _ := instFin k
        simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
      _ ≤ ∑' k : ℕ, (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k :=
        hlev_sum.sum_le_tsum K fun _ _ ↦ by positivity
  have hsig : HasSum (fun p : (Σ k : ℕ, precriticalLevel f c k) ↦ γ⁻¹ ^ p.1)
      (∑' k : ℕ, (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k) :=
    HasSum.sigma_of_hasSum hlev_sum.hasSum hhas_each hsum_sig
  have heq_fun : (fun y : precriticalSet f c ↦ γ⁻¹ ^ firstVisitTime f c y.1) =
      (fun p : (Σ k : ℕ, precriticalLevel f c k) ↦ γ⁻¹ ^ p.1) ∘ precriticalSigmaEquiv f c := rfl
  have hhas : HasSum (fun y : precriticalSet f c ↦ γ⁻¹ ^ firstVisitTime f c y.1)
      (∑' k : ℕ, (Nat.card (precriticalLevel f c k) : ℝ) * γ⁻¹ ^ k) := by
    rw [heq_fun]
    exact (precriticalSigmaEquiv f c).hasSum_iff.mpr hsig
  exact ⟨hhas.summable, by rw [blowUpLength_of_ne_full hfull, hhas.tsum_eq]⟩

end IsDecreasingLorenzMap

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- In the nonfull case, `1 < blowUpLength f c`. -/
theorem one_lt_blowUpLength (hf : IsExpansiveDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    1 < blowUpLength f c := by
  classical
  have hD := hf.isDecreasingLorenzMap
  have hsum := (hD.summable_and_blowUpLength_eq_tsum_level hfull).1
  obtain ⟨y, hyIoo, hyC⟩ := hf.nonempty_Ioo_inter_precriticalSet le_rfl hD.c_pos hD.c_lt_one.le
  let z₀ : precriticalSet f c := ⟨c, hD.c_mem_precriticalSet⟩
  let z₁ : precriticalSet f c := ⟨y, hyC⟩
  have hne : z₀ ≠ z₁ := fun h ↦ hyIoo.2.ne (congr_arg Subtype.val h).symm
  have hle := hsum.sum_le_tsum ({z₀, z₁} : Finset (precriticalSet f c))
    (fun _ _ ↦ by have := blowUpGamma_pos f c; positivity)
  rw [Finset.sum_pair hne] at hle
  have hz₀ : (blowUpGamma f c)⁻¹ ^ firstVisitTime f c z₀.1 = 1 := by
    simp [z₀, firstVisitTime_self hD.c_mem_Icc]
  have hz₁ : 0 < (blowUpGamma f c)⁻¹ ^ firstVisitTime f c z₁.1 := by
    have := blowUpGamma_pos f c; positivity
  rw [blowUpLength_of_ne_full hfull]
  linarith

/-- For any expansive decreasing Lorenz map, `1 ≤ blowUpLength f c` (hence `0 < blowUpLength f c`).
-/
theorem one_le_blowUpLength (hf : IsExpansiveDecreasingLorenzMap f c) :
    1 ≤ blowUpLength f c := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · rw [blowUpLength_of_eq_full hfull]
  · exact (hf.one_lt_blowUpLength hfull).le

theorem blowUpLength_pos (hf : IsExpansiveDecreasingLorenzMap f c) : 0 < blowUpLength f c :=
  zero_lt_one.trans_le hf.one_le_blowUpLength

end IsExpansiveDecreasingLorenzMap

/-! ### 2. Hubbard–Sparrow interval insertion, coordinates `e_±`, and collapse `π` -/

private theorem tsum_subtype_empty {α : Type*} {g : α → ℝ} {P : α → Prop}
    (hempty : ∀ a, ¬ P a) : (∑' x : {a : α // P a}, g x.1) = 0 := by
  have : IsEmpty {a : α // P a} := ⟨fun x ↦ hempty x.1 x.2⟩
  exact tsum_empty

private theorem tsum_subtype_univ {α : Type*} {g : α → ℝ} {P : α → Prop}
    (huniv : ∀ a, P a) : (∑' x : {a : α // P a}, g x.1) = ∑' a : α, g a :=
  (Equiv.subtypeUnivEquiv huniv).tsum_eq g

private theorem tsum_subtype_singleton {α : Type*} {g : α → ℝ} {P : α → Prop} {a₀ : α}
    (hsing : ∀ a, P a ↔ a = a₀) : (∑' x : {a : α // P a}, g x.1) = g a₀ := by
  let e : Unit ≃ {a : α // P a} :=
    { toFun := fun _ ↦ ⟨a₀, (hsing a₀).mpr rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext ((hsing x.1).mp x.2).symm }
  rw [← e.tsum_eq, tsum_fintype]
  simp [e]

private theorem tsum_subtype_disjoint_add {α : Type*} {g : α → ℝ} (hg : Summable g)
    {P Q R : α → Prop} (hor : ∀ a, R a ↔ P a ∨ Q a) (hdisj : ∀ a, ¬ (P a ∧ Q a)) :
    (∑' x : {a : α // R a}, g x.1) =
      (∑' x : {a : α // P a}, g x.1) + (∑' x : {a : α // Q a}, g x.1) := by
  let sP : Set α := {a | P a}
  let sQ : Set α := {a | Q a}
  let sR : Set α := {a | R a}
  change (∑' x : sR, g x.1) = (∑' x : sP, g x.1) + (∑' x : sQ, g x.1)
  rw [tsum_subtype sR g, tsum_subtype sP g, tsum_subtype sQ g,
    ← (hg.indicator sP).tsum_add (hg.indicator sQ)]
  congr 1; ext a
  by_cases hp : a ∈ sP
  · have hq : a ∉ sQ := fun hq ↦ hdisj a ⟨hp, hq⟩
    have hr : a ∈ sR := (hor a).mpr (Or.inl hp)
    rw [indicator_of_mem hr, indicator_of_mem hp, indicator_of_notMem hq, add_zero]
  · by_cases hq : a ∈ sQ
    · have hr : a ∈ sR := (hor a).mpr (Or.inr hq)
      rw [indicator_of_mem hr, indicator_of_notMem hp, indicator_of_mem hq, zero_add]
    · have hr : a ∉ sR := fun hr ↦ ((hor a).mp hr).elim hp hq
      rw [indicator_of_notMem hr, indicator_of_notMem hp, indicator_of_notMem hq, add_zero]

/-- Cumulative left inserted coordinate `e_-(x) ∈ [0, L]`: `max 0 (min 1 x)` in the full case and
`∑' y : {y : precriticalSet f c // y.1 < x}, (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1`
in the nonfull case. -/
noncomputable def blowUpLeft (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
    (max 0 (min 1 x))
    (∑' y : {y : precriticalSet f c // y.1 < x},
      (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1)
theorem blowUpLeft_def (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    blowUpLeft f c x =
      @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
        (max 0 (min 1 x))
        (∑' y : {y : precriticalSet f c // y.1 < x},
          (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1) := rfl

/-- Cumulative right inserted coordinate `e_+(x) ∈ [0, L]`: `max 0 (min 1 x)` in the full case and
`∑' y : {y : precriticalSet f c // y.1 ≤ x}, (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1`
in the nonfull case. -/
noncomputable def blowUpRight (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
    (max 0 (min 1 x))
    (∑' y : {y : precriticalSet f c // y.1 ≤ x},
      (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1)
theorem blowUpRight_def (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    blowUpRight f c x =
      @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
        (max 0 (min 1 x))
        (∑' y : {y : precriticalSet f c // y.1 ≤ x},
          (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1) := rfl
theorem blowUpLeft_of_ne_full {f : ℝ → ℝ} {c x : ℝ}
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpLeft f c x =
      ∑' y : {y : precriticalSet f c // y.1 < x},
        (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1 := by
  classical rw [blowUpLeft_def, ite_eq_right hfull]
theorem blowUpRight_of_ne_full {f : ℝ → ℝ} {c x : ℝ}
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpRight f c x =
      ∑' y : {y : precriticalSet f c // y.1 ≤ x},
        (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1 := by
  classical rw [blowUpRight_def, ite_eq_right hfull]
theorem blowUpLeft_of_eq_full {f : ℝ → ℝ} {c x : ℝ}
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (hx : x ∈ Icc 0 1) :
    blowUpLeft f c x = x := by
  classical rw [blowUpLeft_def, ite_eq_left hfull, min_eq_right hx.2, max_eq_right hx.1]
theorem blowUpRight_of_eq_full {f : ℝ → ℝ} {c x : ℝ}
    (hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (hx : x ∈ Icc 0 1) :
    blowUpRight f c x = x := by
  classical rw [blowUpRight_def, ite_eq_left hfull, min_eq_right hx.2, max_eq_right hx.1]

/-- Monotone collapse `π : [0, L] → [0, 1]` inverting Hubbard–Sparrow interval insertion. -/
noncomputable def blowUpCollapse (f : ℝ → ℝ) (c : ℝ) (t : ℝ) : ℝ :=
  @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
    (max 0 (min 1 t))
    (sSup ({(0 : ℝ)} ∪ {x ∈ Icc 0 1 | blowUpLeft f c x ≤ t}))
theorem blowUpCollapse_def (f : ℝ → ℝ) (c : ℝ) (t : ℝ) :
    blowUpCollapse f c t =
      @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
        (max 0 (min 1 t))
        (sSup ({(0 : ℝ)} ∪ {x ∈ Icc 0 1 | blowUpLeft f c x ≤ t})) := rfl

/-- Unit-rescaled collapse `u ↦ blowUpCollapse f c (blowUpLength f c * u)` on `[0, 1]`. -/
noncomputable def blowUpUnitCollapse (f : ℝ → ℝ) (c : ℝ) (u : ℝ) : ℝ :=
  blowUpCollapse f c (blowUpLength f c * u)
theorem blowUpUnitCollapse_def (f : ℝ → ℝ) (c : ℝ) (u : ℝ) :
    blowUpUnitCollapse f c u = blowUpCollapse f c (blowUpLength f c * u) := rfl
@[simp, grind =] theorem blowUpUnitCollapse_apply (f : ℝ → ℝ) (c : ℝ) (u : ℝ) :
    blowUpUnitCollapse f c u = blowUpCollapse f c (blowUpLength f c * u) := rfl

/-- Exterior left branch `f̃_-` on `[0, e_-]`: `leftCompletedMap f c` in the full case and the
affine map `t ↦ L - γ * t` in the nonfull case. -/
noncomputable def blowUpExtLeft (f : ℝ → ℝ) (c : ℝ) (t : ℝ) : ℝ :=
  @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
    (leftCompletedMap f c t)
    (blowUpLength f c - blowUpGamma f c * t)
theorem blowUpExtLeft_def (f : ℝ → ℝ) (c : ℝ) (t : ℝ) :
    blowUpExtLeft f c t =
      @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
        (leftCompletedMap f c t)
        (blowUpLength f c - blowUpGamma f c * t) := rfl

/-- Exterior right branch `f̃_+` on `[e_+, L]`: `rightCompletedMap f c` in the full case and the
affine map `t ↦ γ * (L - t)` in the nonfull case. -/
noncomputable def blowUpExtRight (f : ℝ → ℝ) (c : ℝ) (t : ℝ) : ℝ :=
  @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
    (rightCompletedMap f c t)
    (blowUpGamma f c * (blowUpLength f c - t))
theorem blowUpExtRight_def (f : ℝ → ℝ) (c : ℝ) (t : ℝ) :
    blowUpExtRight f c t =
      @ite _ ((kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)) (Classical.propDecidable _)
        (rightCompletedMap f c t)
        (blowUpGamma f c * (blowUpLength f c - t)) := rfl
theorem blowUpExtLeft_of_ne_full {f : ℝ → ℝ} {c t : ℝ}
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpExtLeft f c t = blowUpLength f c - blowUpGamma f c * t := by
  classical rw [blowUpExtLeft_def, ite_eq_right hfull]
theorem blowUpExtRight_of_ne_full {f : ℝ → ℝ} {c t : ℝ}
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpExtRight f c t = blowUpGamma f c * (blowUpLength f c - t) := by
  classical rw [blowUpExtRight_def, ite_eq_right hfull]

/-- `blowUpCollapse f c` always takes values in `[0, 1]`. -/
theorem blowUpCollapse_mem_Icc (f : ℝ → ℝ) (c : ℝ) (t : ℝ) :
    blowUpCollapse f c t ∈ Icc (0 : ℝ) 1 := by
  classical rw [blowUpCollapse_def]; split_ifs
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · have hbdd : BddAbove ({(0 : ℝ)} ∪ {x ∈ Icc 0 1 | blowUpLeft f c x ≤ t}) := by
      refine ⟨1, ?_⟩; rintro r (rfl | ⟨hr, _⟩); exacts [zero_le_one, hr.2]
    refine ⟨le_csSup hbdd (Or.inl rfl), csSup_le ⟨0, Or.inl rfl⟩ ?_⟩
    rintro r (rfl | ⟨hr, _⟩); exacts [zero_le_one, hr.2]

/-- `blowUpCollapse f c` is globally monotone on `ℝ`. -/
theorem monotone_blowUpCollapse (f : ℝ → ℝ) (c : ℝ) : Monotone (blowUpCollapse f c) := by
  intro t₁ t₂ ht
  classical
  rw [blowUpCollapse_def, blowUpCollapse_def]; split_ifs
  · exact max_le_max_left 0 (min_le_min_left 1 ht)
  · have hbdd : BddAbove ({(0 : ℝ)} ∪ {x ∈ Icc 0 1 | blowUpLeft f c x ≤ t₂}) := by
      refine ⟨1, ?_⟩; rintro r (rfl | ⟨hr, _⟩); exacts [zero_le_one, hr.2]
    refine csSup_le_csSup hbdd ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨hr, hrt⟩)
    exacts [Or.inl rfl, Or.inr ⟨hr, hrt.trans ht⟩]

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

private noncomputable def blowUpWeight (f : ℝ → ℝ) (c : ℝ) (y : precriticalSet f c) : ℝ :=
  (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1

private theorem summable_blowUpWeight (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    Summable (blowUpWeight f c) :=
  (hf.summable_and_blowUpLength_eq_tsum_level hfull).1

@[simp]
theorem blowUpLeft_zero (hf : IsDecreasingLorenzMap f c) : blowUpLeft f c 0 = 0 := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · exact blowUpLeft_of_eq_full hfull ⟨le_rfl, zero_le_one⟩
  · rw [blowUpLeft_of_ne_full hfull]
    have hempty : IsEmpty {y : precriticalSet f c // y.1 < 0} :=
      ⟨fun y ↦ (hf.mem_Ioo_of_mem_precriticalSet y.1.2).1.not_ge y.2.le⟩
    exact tsum_empty

@[simp]
theorem blowUpRight_zero (hf : IsDecreasingLorenzMap f c) : blowUpRight f c 0 = 0 := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · exact blowUpRight_of_eq_full hfull ⟨le_rfl, zero_le_one⟩
  · rw [blowUpRight_of_ne_full hfull]
    have hempty : IsEmpty {y : precriticalSet f c // y.1 ≤ 0} :=
      ⟨fun y ↦ (hf.mem_Ioo_of_mem_precriticalSet y.1.2).1.not_ge y.2⟩
    exact tsum_empty

@[simp]
theorem blowUpLeft_one (hf : IsDecreasingLorenzMap f c) : blowUpLeft f c 1 = blowUpLength f c := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · rw [blowUpLeft_of_eq_full hfull ⟨zero_le_one, le_rfl⟩, blowUpLength_of_eq_full hfull]
  · rw [blowUpLeft_of_ne_full hfull, blowUpLength_of_ne_full hfull]
    exact (Equiv.subtypeUnivEquiv fun y : precriticalSet f c ↦
      (hf.mem_Ioo_of_mem_precriticalSet y.2).2).tsum_eq
      (fun y : precriticalSet f c ↦ (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1)

@[simp]
theorem blowUpRight_one (hf : IsDecreasingLorenzMap f c) :
    blowUpRight f c 1 = blowUpLength f c := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · rw [blowUpRight_of_eq_full hfull ⟨zero_le_one, le_rfl⟩, blowUpLength_of_eq_full hfull]
  · rw [blowUpRight_of_ne_full hfull, blowUpLength_of_ne_full hfull]
    exact (Equiv.subtypeUnivEquiv fun y : precriticalSet f c ↦
      (hf.mem_Ioo_of_mem_precriticalSet y.2).2.le).tsum_eq
      (fun y : precriticalSet f c ↦ (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1)

/-- Off `precriticalSet f c`, `blowUpLeft f c x` and `blowUpRight f c x` coincide. -/
theorem blowUpRight_sub_blowUpLeft_of_notMem (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∉ precriticalSet f c) :
    blowUpLeft f c x = blowUpRight f c x := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · classical rw [blowUpLeft_def, blowUpRight_def, ite_eq_left hfull, ite_eq_left hfull]
  · rw [blowUpLeft_of_ne_full hfull, blowUpRight_of_ne_full hfull]
    have hadd := tsum_subtype_disjoint_add (hf.summable_blowUpWeight hfull)
      (P := fun y : precriticalSet f c ↦ y.1 < x)
      (Q := fun y : precriticalSet f c ↦ y.1 = x)
      (R := fun y : precriticalSet f c ↦ y.1 ≤ x)
      (fun _ ↦ le_iff_lt_or_eq) (fun _ ⟨h1, h2⟩ ↦ h1.ne h2)
    have h0 : (∑' z : {y : precriticalSet f c // y.1 = x}, blowUpWeight f c z.1) = 0 :=
      tsum_subtype_empty fun y hy ↦ hx (hy ▸ y.2)
    dsimp [blowUpWeight] at hadd h0
    linarith

/-- In the nonfull case, on `precriticalLevel f c k` the jump `blowUpRight f c x - blowUpLeft f c x`
equals `(blowUpGamma f c)⁻¹ ^ k`. -/
theorem blowUpRight_sub_blowUpLeft_of_mem_precriticalLevel (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {k : ℕ} {x : ℝ}
    (hx : x ∈ precriticalLevel f c k) :
    blowUpRight f c x - blowUpLeft f c x = (blowUpGamma f c)⁻¹ ^ k := by
  rw [blowUpLeft_of_ne_full hfull, blowUpRight_of_ne_full hfull]
  let y₀ : precriticalSet f c := ⟨x, mem_precriticalSet_iff.mpr ⟨k, hx⟩⟩
  have hadd := tsum_subtype_disjoint_add (hf.summable_blowUpWeight hfull)
    (P := fun y : precriticalSet f c ↦ y.1 < x)
    (Q := fun y : precriticalSet f c ↦ y = y₀)
    (R := fun y : precriticalSet f c ↦ y.1 ≤ x)
    (fun y ↦ by simp [le_iff_lt_or_eq, Subtype.ext_iff, y₀])
    (fun y ⟨h1, h2⟩ ↦ h1.ne (congr_arg Subtype.val h2))
  have hsing : (∑' z : {y : precriticalSet f c // y = y₀}, blowUpWeight f c z.1) =
      (blowUpGamma f c)⁻¹ ^ k := by
    rw [tsum_subtype_singleton (fun _ ↦ Iff.rfl)]
    simp [blowUpWeight, y₀, firstVisitTime_eq_of_mem_precriticalLevel hx]
  dsimp [blowUpWeight] at hadd hsing
  linarith

/-- In the nonfull case, the critical fiber `[e_-, e_+]` has unit length `e_+ - e_- = 1`. -/
theorem blowUpRight_sub_blowUpLeft_self (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) :
    blowUpRight f c c - blowUpLeft f c c = 1 := by
  simpa using hf.blowUpRight_sub_blowUpLeft_of_mem_precriticalLevel hfull
    (k := 0) (by rw [hf.precriticalLevel_zero]; exact rfl)

theorem blowUpLeft_le_blowUpRight (hf : IsDecreasingLorenzMap f c) (x : ℝ) :
    blowUpLeft f c x ≤ blowUpRight f c x := by
  by_cases hfull : (kneadingNeg f c, kneadingPos f c) = (ellZero, rZero)
  · classical rw [blowUpLeft_def, blowUpRight_def, ite_eq_left hfull, ite_eq_left hfull]
  · by_cases hx : x ∈ precriticalSet f c
    · obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hx
      have hsub := hf.blowUpRight_sub_blowUpLeft_of_mem_precriticalLevel hfull hk
      have hpos : 0 < (blowUpGamma f c)⁻¹ ^ k := by have := blowUpGamma_pos f c; positivity
      linarith
    · exact (hf.blowUpRight_sub_blowUpLeft_of_notMem hx).le

theorem blowUpLength_sub_blowUpRight_eq (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) (x : ℝ) :
    blowUpLength f c - blowUpRight f c x =
      ∑' y : {y : precriticalSet f c // x < y.1},
        (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1 := by
  rw [blowUpLength_of_ne_full hfull, blowUpRight_of_ne_full hfull]
  have hadd := tsum_subtype_disjoint_add (hf.summable_blowUpWeight hfull)
    (P := fun y : precriticalSet f c ↦ y.1 ≤ x)
    (Q := fun y : precriticalSet f c ↦ x < y.1)
    (R := fun _ : precriticalSet f c ↦ True)
    (fun y ↦ iff_of_true trivial (le_or_gt y.1 x))
    (fun _ ⟨h1, h2⟩ ↦ h1.not_gt h2)
  rw [tsum_subtype_univ (fun _ ↦ trivial)] at hadd
  dsimp [blowUpWeight] at hadd
  linarith

theorem blowUpLength_sub_blowUpLeft_eq (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) (x : ℝ) :
    blowUpLength f c - blowUpLeft f c x =
      ∑' y : {y : precriticalSet f c // x ≤ y.1},
        (blowUpGamma f c)⁻¹ ^ firstVisitTime f c y.1 := by
  rw [blowUpLength_of_ne_full hfull, blowUpLeft_of_ne_full hfull]
  have hadd := tsum_subtype_disjoint_add (hf.summable_blowUpWeight hfull)
    (P := fun y : precriticalSet f c ↦ y.1 < x)
    (Q := fun y : precriticalSet f c ↦ x ≤ y.1)
    (R := fun _ : precriticalSet f c ↦ True)
    (fun y ↦ iff_of_true trivial (lt_or_ge y.1 x))
    (fun _ ⟨h1, h2⟩ ↦ h1.not_ge h2)
  rw [tsum_subtype_univ (fun _ ↦ trivial)] at hadd
  dsimp [blowUpWeight] at hadd
  linarith

/-- In the nonfull case, for `x < y`, `blowUpLeft f c y - blowUpRight f c x` is the series of
precritical weights strictly between `x` and `y`. -/
theorem blowUpLeft_sub_blowUpRight_eq (hf : IsDecreasingLorenzMap f c)
    (hfull : (kneadingNeg f c, kneadingPos f c) ≠ (ellZero, rZero)) {x y : ℝ} (hxy : x < y) :
    blowUpLeft f c y - blowUpRight f c x =
      ∑' z : {z : precriticalSet f c // x < z.1 ∧ z.1 < y},
        (blowUpGamma f c)⁻¹ ^ firstVisitTime f c z.1 := by
  rw [blowUpRight_of_ne_full hfull, blowUpLeft_of_ne_full hfull]
  have hadd := tsum_subtype_disjoint_add (hf.summable_blowUpWeight hfull)
    (P := fun z : precriticalSet f c ↦ z.1 ≤ x)
    (Q := fun z : precriticalSet f c ↦ x < z.1 ∧ z.1 < y)
    (R := fun z : precriticalSet f c ↦ z.1 < y)
    (fun z ↦ ⟨fun hzy ↦ (le_or_gt z.1 x).elim Or.inl fun hxz ↦ Or.inr ⟨hxz, hzy⟩,
      fun h ↦ h.elim (fun hzx ↦ hzx.trans_lt hxy) And.right⟩)
    (fun _ ⟨h1, h2, _⟩ ↦ h1.not_gt h2)
  dsimp [blowUpWeight] at hadd
  linarith

end IsDecreasingLorenzMap

end Papers.arxiv_2610_03327
