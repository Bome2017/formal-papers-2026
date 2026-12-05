module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_18145.DynamicProgram
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Complexity (`thm:DP`, Equations (3)–(5))

This file proves the combinatorial cardinality bounds on `r`-light boundary configurations
(Eq. (3), `main.tex:297`) and `r`-light lifts (Eq. (4), `main.tex:304`), defines the operational
time and space counts `dpTimeSteps` and `dpSpaceCells` mirroring every loop and table entry of
Algorithm 1 (`alg:DP`), and proves Theorem `thm:DP` (`main.tex:284-287`, Eq. (5) `main.tex:315`).

## Main definitions

* `dpTimeSteps`, `dpSpaceCells`: operational time and space counts of Algorithm 1.

## Main results

* `card_rLightBoundaryConfigs_le`, `card_rLightLifts_le`: Equations (3) and (4).
* `dpTimeSteps_le`, `dpSpaceCells_le`, `dp_theorem`: Theorem `thm:DP` (`L^2 (log L)^{O(1/ε)}`
  time and space complexity).
-/

public section

namespace Papers.arxiv_2606_18145

/-! ### 3. Combinatorial Bounds (Eq. (3)–(5)) and Asymptotic Complexity (`thm:DP`) -/

/-- Number of Pauli errors supported on a single set `U` of size `≤ m` (`m ≥ 1`) with weight `≤ r`
is at most `(r + 1) * 4^r * m^r` (`main.tex:297`). -/
private theorem card_bounded_weight_on_set {L q : ℕ} [NeZero L]
    (U : Finset (Qubit L q)) {m r : ℕ} (hU : U.card ≤ m) (hm : 1 ≤ m) :
    (Finset.univ.filter fun e : PauliError L q ↦
      errorSupport e ⊆ U ∧ (errorSupport e).card ≤ r).card ≤
    (r + 1) * 4 ^ r * m ^ r := by
  classical
  -- Partition by exact support `T ∈ U.powerset` with `T.card ≤ r`.
  let F := Finset.univ.filter fun e : PauliError L q ↦
    errorSupport e ⊆ U ∧ (errorSupport e).card ≤ r
  have hpart : F.card =
      ∑ T ∈ U.powerset.filter (fun T ↦ T.card ≤ r),
        (F.filter fun e ↦ errorSupport e = T).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro he
        have hspec := (Finset.mem_filter.mp he).2
        exact ⟨errorSupport e, hspec, he, rfl⟩
      · rintro ⟨T, _, he, _⟩; exact he
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfiber : ∀ T : Finset (Qubit L q),
      (F.filter fun e ↦ errorSupport e = T).card ≤ 4 ^ T.card := by
    intro T
    refine (Finset.card_le_card_of_injOn (fun e (i : T) ↦ e i.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun e₁ h1 e₂ h2 heq ↦ ?_)).trans ?_
    · have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      funext q
      by_cases hq : q ∈ T
      · exact congrFun heq ⟨q, hq⟩
      · have h1z : e₁ q = 0 := by by_contra h; exact hq (h1' ▸ (mem_errorSupport).mpr h)
        have h2z : e₂ q = 0 := by by_contra h; exact hq (h2' ▸ (mem_errorSupport).mpr h)
        rw [h1z, h2z]
    · simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_prod, ZMod.card,
        Finset.prod_const, Fintype.card_coe]
      norm_num
  have hpow_le : ∀ k ≤ r,
      (U.powersetCard k).card * 4 ^ k ≤ 4 ^ r * m ^ r := by
    intro k hk
    rw [Finset.card_powersetCard]
    have hch_nat : ∀ j : ℕ, U.card.choose j ≤ U.card ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        calc U.card.choose (j + 1)
            ≤ U.card.choose (j + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
          _ = U.card.choose j * (U.card - j) := Nat.choose_succ_right_eq U.card j
          _ ≤ U.card ^ j * U.card := Nat.mul_le_mul ih (Nat.sub_le _ _)
          _ = U.card ^ (j + 1) := (pow_succ U.card j).symm
    have hch : U.card.choose k ≤ m ^ k :=
      (hch_nat k).trans (Nat.pow_le_pow_left hU k)
    have h4 : 4 ^ k ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hk
    have hm' : m ^ k ≤ m ^ r := Nat.pow_le_pow_right hm hk
    calc U.card.choose k * 4 ^ k
        ≤ m ^ k * 4 ^ k := Nat.mul_le_mul_right _ hch
      _ ≤ m ^ r * 4 ^ r := Nat.mul_le_mul hm' h4
      _ = 4 ^ r * m ^ r := mul_comm _ _
  have hgroup : U.powerset.filter (fun T ↦ T.card ≤ r) =
      (Finset.range (r + 1)).biUnion (fun k ↦ U.powersetCard k) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hc⟩; exact ⟨T.card, by omega, hsub, rfl⟩
    · rintro ⟨k, hk, hsub, rfl⟩; exact ⟨hsub, by omega⟩
  have hpw : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint (fun k ↦ U.powersetCard k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hpart, hgroup, Finset.sum_biUnion hpw]
  calc ∑ k ∈ Finset.range (r + 1), ∑ T ∈ U.powersetCard k,
        (F.filter fun e ↦ errorSupport e = T).card
      ≤ ∑ k ∈ Finset.range (r + 1), ∑ _T ∈ U.powersetCard k, 4 ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun T hT ↦ ?_
        rw [← (Finset.mem_powersetCard.mp hT).2]
        exact hfiber T
    _ = ∑ k ∈ Finset.range (r + 1), (U.powersetCard k).card * 4 ^ k := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ _k ∈ Finset.range (r + 1), (4 ^ r * m ^ r) :=
        Finset.sum_le_sum fun k hk ↦ hpow_le k (by have := Finset.mem_range.mp hk; omega)
    _ = (r + 1) * 4 ^ r * m ^ r := by simp [mul_assoc]

/-- General product-counting lemma: errors supported on `C_set ∪ ⋃_{s < t} U_s` with weight `≤ r`
on each `U_s` (each `U_s.card ≤ m`, `C_set.card ≤ c`, `m ≥ 1`) have cardinality at most
`4 ^ (c + t * r) * (r + 1) ^ t * m ^ (t * r)`. -/
private theorem card_rLight_cover {L q : ℕ} [NeZero L]
    (C_set : Finset (Qubit L q)) {t c m r : ℕ} (U : Fin t → Finset (Qubit L q))
    (hC : C_set.card ≤ c) (hU : ∀ s, (U s).card ≤ m) (hm : 1 ≤ m)
    (A : Finset (PauliError L q))
    (hA : ∀ e ∈ A,
      errorSupport e ⊆ C_set ∪ Finset.univ.biUnion U ∧
      ∀ s : Fin t, (errorSupport e ∩ U s).card ≤ r) :
    A.card ≤ 4 ^ (c + t * r) * (r + 1) ^ t * m ^ (t * r) := by
  classical
  let FC : Finset (PauliError L q) := Finset.univ.filter fun e ↦ errorSupport e ⊆ C_set
  let FU : Fin t → Finset (PauliError L q) := fun s ↦
    Finset.univ.filter fun e ↦ errorSupport e ⊆ U s ∧ (errorSupport e).card ≤ r
  let target : Finset (PauliError L q × (Fin t → PauliError L q)) :=
    FC ×ˢ Fintype.piFinset FU
  have hFC : FC.card ≤ 4 ^ c := by
    have hinj : FC.card ≤ (Finset.univ : Finset (C_set → ZMod 2 × ZMod 2)).card := by
      refine Finset.card_le_card_of_injOn (fun e (i : C_set) ↦ e i.1)
        (fun _ _ ↦ Finset.mem_univ _) (fun e₁ h1 e₂ h2 heq ↦ ?_)
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      funext q
      by_cases hq : q ∈ C_set
      · exact congrFun heq ⟨q, hq⟩
      · have h1z : e₁ q = 0 := by by_contra h; exact hq (h1' ((mem_errorSupport).mpr h))
        have h2z : e₂ q = 0 := by by_contra h; exact hq (h2' ((mem_errorSupport).mpr h))
        rw [h1z, h2z]
    refine hinj.trans ?_
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_prod, ZMod.card, Finset.prod_const,
      Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) hC
  have hmap : A.card ≤ target.card := by
    refine Finset.card_le_card_of_injOn
      (fun e ↦ (restrictError C_set e, fun s ↦ restrictError (U s) e))
      (fun e he ↦ ?_) (fun e₁ h1 e₂ h2 heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, errorSupport_restrictError_subset _ _⟩,
        fun s ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, errorSupport_restrictError_subset _ _, ?_⟩⟩
      rw [errorSupport_restrictError]
      exact (hA e he).2 s
    · rcases Prod.mk.inj heq with ⟨hCeq, hUeq⟩
      funext q
      by_cases hqC : q ∈ C_set
      · have := congrFun hCeq q; simpa [hqC] using this
      · by_cases hqU : ∃ s : Fin t, q ∈ U s
        · obtain ⟨s, hqs⟩ := hqU
          have := congrFun (congrFun hUeq s) q; simpa [hqs] using this
        · push Not at hqU
          have h1z : e₁ q = 0 := by
            by_contra hne
            have hm1 := (hA e₁ h1).1 ((mem_errorSupport).mpr hne)
            rcases Finset.mem_union.mp hm1 with hc | hu
            · exact hqC hc
            · obtain ⟨s, _, hqs⟩ := Finset.mem_biUnion.mp hu; exact hqU s hqs
          have h2z : e₂ q = 0 := by
            by_contra hne
            have hm2 := (hA e₂ h2).1 ((mem_errorSupport).mpr hne)
            rcases Finset.mem_union.mp hm2 with hc | hu
            · exact hqC hc
            · obtain ⟨s, _, hqs⟩ := Finset.mem_biUnion.mp hu; exact hqU s hqs
          rw [h1z, h2z]
  calc A.card
      ≤ target.card := hmap
    _ = FC.card * ∏ s : Fin t, (FU s).card := by
        simp [target, Finset.card_product, Fintype.card_piFinset]
    _ ≤ 4 ^ c * ∏ _s : Fin t, ((r + 1) * 4 ^ r * m ^ r) :=
        Nat.mul_le_mul hFC (Finset.prod_le_prod
          fun s _ ↦ card_bounded_weight_on_set (U s) (hU s) hm)
    _ = 4 ^ c * ((r + 1) * 4 ^ r * m ^ r) ^ t := by simp
    _ = 4 ^ (c + t * r) * (r + 1) ^ t * m ^ (t * r) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring

/-- **Equation (3) (`main.tex:297`)**: every square `S` of level `i ≤ i₀` has at most
`4^{4q + 4r} * (r + 1)^4 * m^{4r}` `r`-light boundary configurations. -/
theorem card_rLightBoundaryConfigs_le (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (hi : i ≤ P.i₀) (S : Square P.toGridSpec i) :
    (rLightBoundaryConfigs P sh S).card ≤
      4 ^ (4 * P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r) := by
  by_cases hi0 : i = 0
  · subst hi0
    have hcard1 : (rLightBoundaryConfigs P sh S).card ≤ 1 := by
      have hsub : rLightBoundaryConfigs P sh S ⊆ {0} := by
        intro f hf
        rw [Finset.mem_singleton]
        have hfS : errorSupport f ⊆ P.squarePortals sh S :=
          ((mem_rLightBoundaryConfigs P sh S).mp hf).2
        have hemp : P.squarePortals sh S = ∅ := by
          ext ⟨v, b⟩; simp [PortalSpec.squarePortals_eq_siteQubits, mem_siteQubits]
        rw [hemp, Finset.subset_empty] at hfS
        funext q; by_contra hne
        have := (mem_errorSupport).mpr hne; rw [hfS] at this; exact Finset.notMem_empty q this
      exact (Finset.card_le_card hsub).trans (by simp)
    have h1 : 1 ≤ 4 ^ (4 * P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r) := by
      have hp1 : 0 < 4 ^ (4 * P.q + 4 * P.r) := Nat.pos_of_ne_zero (by positivity)
      have hp2 : 0 < (P.r + 1) ^ 4 := Nat.pow_pos (Nat.succ_pos _)
      have hp3 : 0 < P.portalBound ^ (4 * P.r) :=
        Nat.pow_pos (by have := P.four_le_portalBound; omega)
      exact Nat.mul_pos (Nat.mul_pos hp1 hp2) hp3
    exact hcard1.trans h1
  · refine card_rLight_cover (siteQubits P.q (squareCorners sh S))
      (fun k : Fin 4 ↦ P.segInteriorPortals sh (squareSides S k))
      (by rw [card_siteQubits]; exact Nat.mul_le_mul_right P.q (card_squareCorners_le sh S))
      (fun k ↦ P.card_segInteriorPortals_le sh hi (squareSides S k))
      (by have := P.four_le_portalBound; omega)
      (rLightBoundaryConfigs P sh S) ?_
    intro f hf
    have hfSpec : P.IsRLight sh f ∧ errorSupport f ⊆ P.squarePortals sh S :=
      (mem_rLightBoundaryConfigs P sh S).mp hf
    refine ⟨hfSpec.2.trans ?_, fun k ↦ ?_⟩
    · intro ⟨v, b⟩ hv
      simp only [PortalSpec.squarePortals_eq_siteQubits, mem_siteQubits,
        P.squarePortalSites_of_ne_zero sh hi0, Finset.mem_biUnion, Finset.mem_univ, true_and,
        PortalSpec.mem_segPortalSites] at hv
      obtain ⟨k, t, ht, hpo, rfl⟩ := hv
      by_cases hend : t = 0 ∨ t = P.sideLen i
      · refine Finset.mem_union_left _ ((mem_siteQubits (q := P.q)).mpr ?_)
        rw [squareCorners_of_ne_zero sh hi0 S]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hmodS : ∀ (u : Fin (2 ^ i)),
            (((u.val + 1) % 2 ^ i * P.sideLen i : ℕ) : ZMod P.L) =
            ((u.val * P.sideLen i + P.sideLen i : ℕ) : ZMod P.L) := by
          intro u
          have hmulL := P.two_pow_mul_sideLen hi
          by_cases hlast : u.val + 1 = 2 ^ i
          · rw [hlast, Nat.mod_self, zero_mul, Nat.cast_zero]
            have : u.val * P.sideLen i + P.sideLen i = P.L :=
              calc u.val * P.sideLen i + P.sideLen i = (u.val + 1) * P.sideLen i := by ring
                _ = 2 ^ i * P.sideLen i := by rw [hlast]
                _ = P.L := hmulL
            rw [this, ZMod.natCast_self]
          · rw [Nat.mod_eq_of_lt (by have := u.isLt; omega)]
            have : (u.val + 1) * P.sideLen i = u.val * P.sideLen i + P.sideLen i := by ring
            rw [this]
        fin_cases k <;> rcases hend with rfl | rfl
        · left
          simp [squareOrigin_eq]
        · right; left
          simp only [Fin.reduceFinMk, squareSides_zero, segPoint_horiz, squareOrigin_fst,
            squareOrigin_snd]
          refine Prod.ext (by push_cast; ring) rfl
        · right; right; left
          simp only [Fin.reduceFinMk, squareSides_one, segPoint_horiz, squareOrigin_fst,
            squareOrigin_snd, add_zero]
          refine Prod.ext rfl ?_
          dsimp only; rw [Nat.cast_add, hmodS S.uy]; push_cast; ring
        · right; right; right
          simp only [Fin.reduceFinMk, squareSides_one, segPoint_horiz, squareOrigin_fst,
            squareOrigin_snd]
          refine Prod.ext (by push_cast; ring) ?_
          dsimp only; rw [Nat.cast_add, hmodS S.uy]; push_cast; ring
        · left
          simp [squareOrigin_eq]
        · right; right; left
          simp only [Fin.reduceFinMk, squareSides_two, segPoint_vert, squareOrigin_fst,
            squareOrigin_snd]
          refine Prod.ext rfl (by push_cast; ring)
        · right; left
          simp only [Fin.reduceFinMk, squareSides_three, segPoint_vert, squareOrigin_fst,
            squareOrigin_snd, add_zero]
          refine Prod.ext ?_ rfl
          dsimp only; rw [Nat.cast_add, hmodS S.ux]; push_cast; ring
        · right; right; right
          simp only [Fin.reduceFinMk, squareSides_three, segPoint_vert, squareOrigin_fst,
            squareOrigin_snd]
          refine Prod.ext ?_ (by push_cast; ring)
          dsimp only; rw [Nat.cast_add, hmodS S.ux]; push_cast; ring
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩)
        rw [PortalSpec.mem_segInteriorPortals, PortalSpec.mem_segInteriorPortalSites]
        exact ⟨t, (P.mem_segInteriorPortalOffsets i t).mpr ⟨by omega, by omega, hpo⟩, rfl⟩
    · refine (Finset.card_le_card (Finset.inter_subset_inter_left fun ⟨v, b⟩ hv ↦ ?_)).trans
        (hfSpec.1 i (by omega) hi (squareSides S k)).2
      rw [PortalSpec.mem_segInteriorPortals, PortalSpec.mem_segInteriorPortalSites] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      obtain ⟨ht1, ht2, _⟩ := (P.mem_segInteriorPortalOffsets i t).mp ht
      exact (mem_siteQubits (q := P.q)).mpr ((mem_segInterior sh _).mpr ⟨t, ht1, ht2, rfl⟩)

/-- **Equation (4) (`main.tex:304`)**: for any level-`i` square `S` (`1 ≤ i < i₀`) and boundary
configuration `f`, there are at most `4^{q + 4r} * (r + 1)^4 * m^{4r}` `r`-light lifts; at level
`i = 0`, there are at most `4^{4q + 8r} * (r + 1)^8 * m^{8r}` lifts. -/
theorem card_rLightLifts_le (P : PortalSpec) (sh : Shift P.toGridSpec)
    {i : ℕ} (hi : i < P.i₀) (S : Square P.toGridSpec i) (f : PauliError P.L P.q) :
    (i ≥ 1 → (rLightLifts P sh S f).card ≤
      4 ^ (P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r)) ∧
    (i = 0 → (rLightLifts P sh S f).card ≤
      4 ^ (4 * P.q + 8 * P.r) * (P.r + 1) ^ 8 * P.portalBound ^ (8 * P.r)) := by
  classical
  let s1 := P.sideLen (i + 1)
  have hs2 := P.sideLen_eq_two_mul_succ hi
  have hsucc : i + 1 ≠ 0 := Nat.succ_ne_zero i
  -- Notice every `fPlus ∈ rLightLifts P sh S f` is uniquely determined by
  -- `g := restrictError (subPortals P sh S \ siteQubits P.q (squareBoundary sh S)) fPlus`!
  let midSet := subPortals P sh S \ siteQubits P.q (squareBoundary sh S)
  let proj : PauliError P.L P.q → PauliError P.L P.q := restrictError midSet
  have hcard_proj : (rLightLifts P sh S f).card ≤ ((rLightLifts P sh S f).image proj).card := by
    refine Finset.card_le_card_of_injOn proj (fun x hx ↦ Finset.mem_image_of_mem proj hx)
      (fun x₁ h1 x₂ h2 heq ↦ ?_)
    have h1S : errorSupport x₁ ⊆ subPortals P sh S ∧
        restrictError (siteQubits P.q (squareBoundary sh S)) x₁ = f :=
      ((mem_rLightLifts P sh S f).mp h1).2
    have h2S : errorSupport x₂ ⊆ subPortals P sh S ∧
        restrictError (siteQubits P.q (squareBoundary sh S)) x₂ = f :=
      ((mem_rLightLifts P sh S f).mp h2).2
    funext q
    by_cases hB : q ∈ siteQubits P.q (squareBoundary sh S)
    · have e1 := congrFun h1S.2 q; have e2 := congrFun h2S.2 q
      simpa [hB] using e1.trans e2.symm
    · by_cases hSP : q ∈ subPortals P sh S
      · have hmem : q ∈ midSet := Finset.mem_sdiff.mpr ⟨hSP, hB⟩
        have e := congrFun heq q; simpa [proj, hmem] using e
      · have z1 : x₁ q = 0 := by by_contra h; exact hSP (h1S.1 ((mem_errorSupport).mpr h))
        have z2 : x₂ q = 0 := by by_contra h; exact hSP (h2S.1 ((mem_errorSupport).mpr h))
        rw [z1, z2]
  constructor
  · -- Case `i ≥ 1`: `midSet` is covered by the single center corner + 4 internal subsquare sides!
    intro hi1
    let centerSite : Site P.L :=
      ((squareOrigin sh S).1 + (s1 : ZMod P.L), (squareOrigin sh S).2 + (s1 : ZMod P.L))
    let intSegs : Fin 4 → Segment P.toGridSpec (i + 1)
      | ⟨0, _⟩ => squareSides (subsquares S 0) 1
      | ⟨1, _⟩ => squareSides (subsquares S 1) 1
      | ⟨2, _⟩ => squareSides (subsquares S 0) 3
      | ⟨3, _⟩ => squareSides (subsquares S 2) 3
    refine hcard_proj.trans (card_rLight_cover (siteQubits P.q {centerSite})
      (fun k : Fin 4 ↦ P.segInteriorPortals sh (intSegs k))
      (by rw [card_siteQubits]; simp)
      (fun k ↦ P.card_segInteriorPortals_le sh hi (intSegs k))
      (by have := P.four_le_portalBound; omega) _ ?_)
    intro g hg
    obtain ⟨fPlus, hfP, rfl⟩ := Finset.mem_image.mp hg
    have hfPL : P.IsRLight sh fPlus := ((mem_rLightLifts P sh S f).mp hfP).1
    refine ⟨(errorSupport_restrictError_subset midSet fPlus).trans ?_, fun k ↦ ?_⟩
    · -- Show `midSet ⊆ siteQubits q {centerSite} ∪ ⋃ k : Fin 4, segInteriorPortals (intSegs k)`!
      intro ⟨v, b⟩ hv
      obtain ⟨hvSP, hnotB⟩ := Finset.mem_sdiff.mp hv
      simp only [mem_subPortals, PortalSpec.squarePortals_eq_siteQubits, mem_siteQubits,
        P.squarePortalSites_of_ne_zero sh hsucc, Finset.mem_biUnion, Finset.mem_univ, true_and,
        PortalSpec.mem_segPortalSites] at hvSP
      obtain ⟨j, side, t, ht, hpo, rfl⟩ := hvSP
      have hi0 : i ≠ 0 := by omega
      have hmod_i : ∀ (u : Fin (2 ^ i)),
          (((u.val + 1) % 2 ^ i * P.sideLen i : ℕ) : ZMod P.L) =
          ((u.val * P.sideLen i + P.sideLen i : ℕ) : ZMod P.L) := by
        intro u
        have hmulL := P.two_pow_mul_sideLen (Nat.le_of_lt hi)
        by_cases hlast : u.val + 1 = 2 ^ i
        · rw [hlast, Nat.mod_self, zero_mul, Nat.cast_zero]
          have : u.val * P.sideLen i + P.sideLen i = P.L :=
            calc u.val * P.sideLen i + P.sideLen i = (u.val + 1) * P.sideLen i := by ring
              _ = 2 ^ i * P.sideLen i := by rw [hlast]
              _ = P.L := hmulL
          rw [this, ZMod.natCast_self]
        · rw [Nat.mod_eq_of_lt (by have := u.isLt; omega)]
          have : (u.val + 1) * P.sideLen i = u.val * P.sideLen i + P.sideLen i := by ring
          rw [this]
      have hmod_succ : ∀ n : ℕ,
          (((n % 2 ^ (i + 1)) * P.sideLen (i + 1) : ℕ) : ZMod P.L) =
          ((n * P.sideLen (i + 1) : ℕ) : ZMod P.L) := by
        intro n
        have hmulL := P.two_pow_mul_sideLen hi
        have hdm : n = 2 ^ (i + 1) * (n / 2 ^ (i + 1)) + n % 2 ^ (i + 1) :=
          (Nat.div_add_mod n (2 ^ (i + 1))).symm
        have hcastL : ((2 ^ (i + 1) * P.sideLen (i + 1) : ℕ) : ZMod P.L) = 0 := by
          rw [hmulL, ZMod.natCast_self]
        symm
        conv_lhs => rw [hdm, add_mul]
        rw [Nat.cast_add]
        have hmul0 :
            ((2 ^ (i + 1) * (n / 2 ^ (i + 1)) * P.sideLen (i + 1) : ℕ) : ZMod P.L) = 0 := by
          have : 2 ^ (i + 1) * (n / 2 ^ (i + 1)) * P.sideLen (i + 1) =
              (2 ^ (i + 1) * P.sideLen (i + 1)) * (n / 2 ^ (i + 1)) := by ring
          rw [this, Nat.cast_mul, hcastL, zero_mul]
        rw [hmul0, zero_add]
      -- Helper: if a point lies on `∂S` (i.e. `dx ∈ {0, 2s1}` or `dy ∈ {0, 2s1}`), contradiction!
      have honBd : ∀ (dx dy : ℕ), dx ≤ P.sideLen i → dy ≤ P.sideLen i →
          (dx = 0 ∨ dx = P.sideLen i ∨ dy = 0 ∨ dy = P.sideLen i) →
          ((squareOrigin sh S).1 + (dx : ZMod P.L), (squareOrigin sh S).2 + (dy : ZMod P.L)) ∈
            squareBoundary sh S := by
        intro dx dy hdx hdy hcases
        rw [mem_squareBoundary]; refine ⟨hi0, ?_⟩
        rcases hcases with rfl | rfl | rfl | rfl
        · exact ⟨2, (mem_segSites sh (squareSides S 2)).mpr ⟨dy, hdy, by
            simp only [squareSides_two, segPoint_vert, squareOrigin_fst, squareOrigin_snd,
              Nat.cast_zero, add_zero]; congr 1; push_cast; ring⟩⟩
        · exact ⟨3, (mem_segSites sh (squareSides S 3)).mpr ⟨dy, hdy, by
            simp only [squareSides_three, segPoint_vert, squareOrigin_fst, squareOrigin_snd]
            refine Prod.ext ?_ (by push_cast; ring)
            dsimp only; rw [Nat.cast_add, hmod_i S.ux]; push_cast; ring⟩⟩
        · exact ⟨0, (mem_segSites sh (squareSides S 0)).mpr ⟨dx, hdx, by
            simp only [squareSides_zero, segPoint_horiz, squareOrigin_fst, squareOrigin_snd,
              Nat.cast_zero, add_zero]; congr 1; push_cast; ring⟩⟩
        · exact ⟨1, (mem_segSites sh (squareSides S 1)).mpr ⟨dx, hdx, by
            simp only [squareSides_one, segPoint_horiz, squareOrigin_fst, squareOrigin_snd]
            refine Prod.ext (by push_cast; ring) ?_
            dsimp only; rw [Nat.cast_add, hmod_i S.uy]; push_cast; ring⟩⟩
      -- Any side of `subsquares S j` lies either on `∂S` or in `intSegs 0..3`.
      have hmem_intSeg : ∀ (k : Fin 4),
          segPoint sh (squareSides (subsquares S j) side) t = segPoint sh (intSegs k) t →
          (segPoint sh (squareSides (subsquares S j) side) t, b) ∈
            siteQubits P.q {centerSite} ∪
              Finset.univ.biUnion fun k' : Fin 4 ↦ P.segInteriorPortals sh (intSegs k') := by
        intro k heq
        by_cases ht0 : t = 0 ∨ t = s1
        · -- Endpoints of `intSegs k` are EITHER `centerSite` OR on `∂S`!
          have hc_or_bd : segPoint sh (intSegs k) t = centerSite ∨
              segPoint sh (intSegs k) t ∈ squareBoundary sh S := by
            fin_cases k <;> rcases ht0 with rfl | rfl
            · right; convert honBd 0 s1 (by omega) (by omega) (Or.inl rfl) using 1
              simp only [intSegs, Fin.reduceFinMk, subsquares_zero, squareSides_one, segPoint_horiz,
                squareOrigin_fst, squareOrigin_snd, hs2, Nat.cast_zero, add_zero]
              refine Prod.ext (by push_cast; ring) ?_
              dsimp only; rw [Nat.cast_add, hmod_succ]; push_cast; ring
            · left
              simp only [intSegs, centerSite, Fin.reduceFinMk, subsquares_zero, squareSides_one,
                segPoint_horiz, squareOrigin_fst, squareOrigin_snd, hs2]
              refine Prod.ext (by push_cast; ring) ?_
              dsimp only; rw [Nat.cast_add, hmod_succ]; push_cast; ring
            · left
              simp only [intSegs, centerSite, Fin.reduceFinMk, subsquares_one, squareSides_one,
                segPoint_horiz, squareOrigin_fst, squareOrigin_snd, hs2, add_zero]
              refine Prod.ext (by push_cast; ring) ?_
              dsimp only; rw [Nat.cast_add, hmod_succ]; push_cast; ring
            · right; convert honBd (P.sideLen i) s1 le_rfl (by omega) (Or.inr (Or.inl rfl)) using 1
              simp only [intSegs, Fin.reduceFinMk, subsquares_one, squareSides_one, segPoint_horiz,
                squareOrigin_fst, squareOrigin_snd, hs2]
              refine Prod.ext (by push_cast; ring) ?_
              dsimp only; rw [Nat.cast_add, hmod_succ]; push_cast; ring
            · right; convert honBd s1 0 (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))) using 1
              simp only [intSegs, Fin.reduceFinMk, subsquares_zero, squareSides_three,
                segPoint_vert, squareOrigin_fst, squareOrigin_snd, hs2, Nat.cast_zero, add_zero]
              refine Prod.ext ?_ (by push_cast; ring)
              dsimp only; rw [Nat.cast_add, hmod_succ]; push_cast; ring
            · left
              simp only [intSegs, centerSite, Fin.reduceFinMk, subsquares_zero, squareSides_three,
                segPoint_vert, squareOrigin_fst, squareOrigin_snd, hs2]
              refine Prod.ext ?_ (by push_cast; ring)
              dsimp only; rw [Nat.cast_add, hmod_succ]; push_cast; ring
            · left
              simp only [intSegs, centerSite, Fin.reduceFinMk, subsquares_two, squareSides_three,
                segPoint_vert, squareOrigin_fst, squareOrigin_snd, hs2, add_zero]
              refine Prod.ext ?_ (by push_cast; ring)
              dsimp only; rw [Nat.cast_add, hmod_succ]; push_cast; ring
            · right
              convert honBd s1 (P.sideLen i) (by omega) le_rfl (Or.inr (Or.inr (Or.inr rfl)))
                using 1
              simp only [intSegs, Fin.reduceFinMk, subsquares_two, squareSides_three, segPoint_vert,
                squareOrigin_fst, squareOrigin_snd, hs2]
              refine Prod.ext ?_ (by push_cast; ring)
              dsimp only; rw [Nat.cast_add, hmod_succ]; push_cast; ring
          rcases hc_or_bd with hc | hbd
          · rw [heq, hc]; exact Finset.mem_union_left _ (by simp [mem_siteQubits])
          · exfalso; exact hnotB ((mem_siteQubits (q := P.q)).mpr (heq.symm ▸ hbd))
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩)
          rw [heq, PortalSpec.mem_segInteriorPortals, PortalSpec.mem_segInteriorPortalSites]
          exact ⟨t, (P.mem_segInteriorPortalOffsets (i + 1) t).mpr ⟨by omega, by omega, hpo⟩, rfl⟩
      have hcontra_bd : ∀ (dx dy : ℕ), dx ≤ P.sideLen i → dy ≤ P.sideLen i →
          (dx = 0 ∨ dx = P.sideLen i ∨ dy = 0 ∨ dy = P.sideLen i) →
          segPoint sh (squareSides (subsquares S j) side) t =
            ((squareOrigin sh S).1 + (dx : ZMod P.L), (squareOrigin sh S).2 + (dy : ZMod P.L)) →
          False := fun dx dy hdx hdy hc heq ↦
        hnotB ((mem_siteQubits (q := P.q)).mpr (heq.symm ▸ honBd dx dy hdx hdy hc))
      fin_cases j <;> fin_cases side
      · exfalso; refine hcontra_bd t 0 (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))) ?_
        simp only [Fin.reduceFinMk, subsquares_zero, squareSides_zero, segPoint_horiz,
          squareOrigin_fst, squareOrigin_snd, hs2, Nat.cast_zero, add_zero]
        congr 1 <;> (push_cast; ring)
      · exact hmem_intSeg 0 rfl
      · exfalso; refine hcontra_bd 0 t (by omega) (by omega) (Or.inl rfl) ?_
        simp only [Fin.reduceFinMk, subsquares_zero, squareSides_two, segPoint_vert,
          squareOrigin_fst, squareOrigin_snd, hs2, Nat.cast_zero, add_zero]
        congr 1 <;> (push_cast; ring)
      · exact hmem_intSeg 2 rfl
      · exfalso; refine hcontra_bd (s1 + t) 0 (by omega) (by omega)
          (Or.inr (Or.inr (Or.inl rfl))) ?_
        simp only [Fin.reduceFinMk, subsquares_one, squareSides_zero, segPoint_horiz,
          squareOrigin_fst, squareOrigin_snd, hs2, Nat.cast_zero, add_zero]
        congr 1 <;> (push_cast; ring)
      · exact hmem_intSeg 1 rfl
      · refine hmem_intSeg 2 ?_
        simp only [intSegs, Fin.reduceFinMk, subsquares_one, subsquares_zero, squareSides_two,
          squareSides_three, segPoint_vert]
        refine Prod.ext ?_ rfl
        dsimp only; simp only [Nat.cast_add, hmod_succ]
      · exfalso; refine hcontra_bd (P.sideLen i) t le_rfl (by omega) (Or.inr (Or.inl rfl)) ?_
        simp only [Fin.reduceFinMk, subsquares_one, squareSides_three, segPoint_vert,
          squareOrigin_fst, squareOrigin_snd, hs2]
        refine Prod.ext ?_ (by push_cast; ring)
        dsimp only; simp only [Nat.cast_add, hmod_succ]; push_cast; ring
      · refine hmem_intSeg 0 ?_
        simp only [intSegs, Fin.reduceFinMk, subsquares_two, subsquares_zero, squareSides_zero,
          squareSides_one, segPoint_horiz]
        refine Prod.ext rfl ?_
        dsimp only; simp only [Nat.cast_add, hmod_succ]
      · exfalso; refine hcontra_bd t (P.sideLen i) (by omega) le_rfl
          (Or.inr (Or.inr (Or.inr rfl))) ?_
        simp only [Fin.reduceFinMk, subsquares_two, squareSides_one, segPoint_horiz,
          squareOrigin_fst, squareOrigin_snd, hs2]
        refine Prod.ext (by push_cast; ring) ?_
        dsimp only; simp only [Nat.cast_add, hmod_succ]; push_cast; ring
      · exfalso; refine hcontra_bd 0 (s1 + t) (by omega) (by omega) (Or.inl rfl) ?_
        simp only [Fin.reduceFinMk, subsquares_two, squareSides_two, segPoint_vert,
          squareOrigin_fst, squareOrigin_snd, hs2, Nat.cast_zero, add_zero]
        congr 1 <;> (push_cast; ring)
      · exact hmem_intSeg 3 rfl
      · refine hmem_intSeg 1 ?_
        simp only [intSegs, Fin.reduceFinMk, subsquares_three, subsquares_one, squareSides_zero,
          squareSides_one, segPoint_horiz]
        refine Prod.ext rfl ?_
        dsimp only; simp only [Nat.cast_add, hmod_succ]
      · exfalso; refine hcontra_bd (s1 + t) (P.sideLen i) (by omega) le_rfl
          (Or.inr (Or.inr (Or.inr rfl))) ?_
        simp only [Fin.reduceFinMk, subsquares_three, squareSides_one, segPoint_horiz,
          squareOrigin_fst, squareOrigin_snd, hs2]
        refine Prod.ext (by push_cast; ring) ?_
        dsimp only; simp only [Nat.cast_add, hmod_succ]; push_cast; ring
      · refine hmem_intSeg 3 ?_
        simp only [intSegs, Fin.reduceFinMk, subsquares_three, subsquares_two, squareSides_two,
          squareSides_three, segPoint_vert]
        refine Prod.ext ?_ rfl
        dsimp only; simp only [Nat.cast_add, hmod_succ]
      · exfalso; refine hcontra_bd (P.sideLen i) (s1 + t) le_rfl (by omega) (Or.inr (Or.inl rfl)) ?_
        simp only [Fin.reduceFinMk, subsquares_three, squareSides_three, segPoint_vert,
          squareOrigin_fst, squareOrigin_snd, hs2]
        refine Prod.ext ?_ (by push_cast; ring)
        dsimp only; simp only [Nat.cast_add, hmod_succ]; push_cast; ring
    · rw [errorSupport_restrictError]
      refine (Finset.card_le_card
        (Finset.inter_subset_inter_right Finset.inter_subset_left)).trans ?_
      refine (Finset.card_le_card (Finset.inter_subset_inter_left fun ⟨v, b⟩ hv ↦ ?_)).trans
        (hfPL (i + 1) (by omega) hi (intSegs k)).2
      rw [PortalSpec.mem_segInteriorPortals, PortalSpec.mem_segInteriorPortalSites] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      obtain ⟨ht1, ht2, _⟩ := (P.mem_segInteriorPortalOffsets (i + 1) t).mp ht
      exact (mem_siteQubits (q := P.q)).mpr ((mem_segInterior sh _).mpr ⟨t, ht1, ht2, rfl⟩)
  · -- Case `i = 0`: `subPortals` is covered by the 4 level-1 corners + all 8 level-1 segments!
    intro hi0
    subst hi0
    let cSites : Finset (Site P.L) :=
      {squareOrigin sh (subsquares S 0), squareOrigin sh (subsquares S 1),
       squareOrigin sh (subsquares S 2), squareOrigin sh (subsquares S 3)}
    let seg8 : Fin 8 → Segment P.toGridSpec 1
      | ⟨0, _⟩ => ⟨.horiz, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
      | ⟨1, _⟩ => ⟨.horiz, ⟨0, by decide⟩, ⟨1, by decide⟩⟩
      | ⟨2, _⟩ => ⟨.horiz, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
      | ⟨3, _⟩ => ⟨.horiz, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
      | ⟨4, _⟩ => ⟨.vert, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
      | ⟨5, _⟩ => ⟨.vert, ⟨0, by decide⟩, ⟨1, by decide⟩⟩
      | ⟨6, _⟩ => ⟨.vert, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
      | ⟨7, _⟩ => ⟨.vert, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    have hc4 : (siteQubits P.q cSites).card ≤ 4 * P.q := by
      rw [card_siteQubits]
      refine Nat.mul_le_mul_right P.q ?_
      unfold cSites
      calc ({_, _, _, _} : Finset (Site P.L)).card
          ≤ ({_, _, _} : Finset (Site P.L)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({_, _} : Finset (Site P.L)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({_} : Finset (Site P.L)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    refine card_rLight_cover (siteQubits P.q cSites)
      (fun k : Fin 8 ↦ P.segInteriorPortals sh (seg8 k))
      hc4 (fun k ↦ P.card_segInteriorPortals_le sh hi (seg8 k))
      (by have := P.four_le_portalBound; omega) (rLightLifts P sh S f) ?_
    intro fPlus hfP
    have hfSpec : P.IsRLight sh fPlus ∧ errorSupport fPlus ⊆ subPortals P sh S :=
      let h := (mem_rLightLifts P sh S f).mp hfP
      ⟨h.1, h.2.1⟩
    refine ⟨hfSpec.2.trans ?_, fun k ↦ ?_⟩
    · intro ⟨v, b⟩ hv
      simp only [mem_subPortals, PortalSpec.squarePortals_eq_siteQubits, mem_siteQubits,
        P.squarePortalSites_of_ne_zero sh (Nat.succ_ne_zero 0), Finset.mem_biUnion,
        Finset.mem_univ, true_and, PortalSpec.mem_segPortalSites] at hv
      obtain ⟨j, side, t, ht, hpo, rfl⟩ := hv
      -- Every `squareSides (subsquares S j) side` is a `Segment 1`, hence equals some `seg8 k`!
      have hseg_eq : ∃ k : Fin 8, seg8 k = squareSides (subsquares S j) side := by
        rcases hT : squareSides (subsquares S j) side with ⟨o, ⟨lp, hlp⟩, ⟨sp, hsp⟩⟩
        cases o with
        | horiz =>
          interval_cases lp <;> interval_cases sp
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        | vert =>
          interval_cases lp <;> interval_cases sp
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
          · exact ⟨6, rfl⟩
          · exact ⟨7, rfl⟩
      obtain ⟨k, hk⟩ := hseg_eq
      by_cases hend : t = 0 ∨ t = P.sideLen 1
      · refine Finset.mem_union_left _ ((mem_siteQubits (q := P.q)).mpr ?_)
        have hS0 : S.ux.val = 0 ∧ S.uy.val = 0 :=
          ⟨by have := S.ux.isLt; omega, by have := S.uy.isLt; omega⟩
        have h2s : 2 * P.sideLen 1 = P.L := by simpa using P.two_pow_mul_sideLen hi
        have h2sZ : ((2 * P.sideLen 1 : ℕ) : ZMod P.L) = 0 := by rw [h2s, ZMod.natCast_self]
        have hpt_c : ∀ (a b' : ℕ),
            (((sh.xOriginNat + a * P.sideLen 1 : ℕ) : ZMod P.L),
             ((sh.yOriginNat + b' * P.sideLen 1 : ℕ) : ZMod P.L)) ∈ cSites := by
          intro a b'
          have hmod2 : ∀ n : ℕ, ((n * P.sideLen 1 : ℕ) : ZMod P.L) =
              (((n % 2) * P.sideLen 1 : ℕ) : ZMod P.L) := by
            intro n
            have h1 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
            conv_lhs => rw [h1, add_mul, mul_assoc, mul_comm (n / 2), ← mul_assoc]
            rw [Nat.cast_add, Nat.cast_mul, h2sZ, zero_mul, zero_add]
          have ha := hmod2 a; have hb := hmod2 b'
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b' % 2 = 0 ∨ b' % 2 = 1 := by omega
          simp only [cSites, squareOrigin_eq, subsquares_zero, subsquares_one, subsquares_two,
            subsquares_three, hS0.1, hS0.2, Finset.mem_insert, Finset.mem_singleton, Nat.cast_add,
            ha, hb]
          rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp [h1, h2]
        rw [← hk]
        cases ho : (seg8 k).orient with
        | horiz =>
          rcases hend with rfl | rfl
          · convert hpt_c (seg8 k).segPos.val (seg8 k).linePos.val using 1
            rw [segPoint_of_horiz sh ho, add_zero]
          · convert hpt_c ((seg8 k).segPos.val + 1) (seg8 k).linePos.val using 1
            rw [segPoint_of_horiz sh ho]
            refine Prod.ext ?_ rfl; push_cast; ring
        | vert =>
          rcases hend with rfl | rfl
          · convert hpt_c (seg8 k).linePos.val (seg8 k).segPos.val using 1
            rw [segPoint_of_vert sh ho, add_zero]
          · convert hpt_c (seg8 k).linePos.val ((seg8 k).segPos.val + 1) using 1
            rw [segPoint_of_vert sh ho]
            refine Prod.ext rfl ?_; push_cast; ring
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩)
        rw [← hk, PortalSpec.mem_segInteriorPortals, PortalSpec.mem_segInteriorPortalSites]
        change t ≤ P.sideLen 1 at ht
        exact ⟨t, (P.mem_segInteriorPortalOffsets 1 t).mpr ⟨by omega, by omega, hpo⟩, rfl⟩
    · refine (Finset.card_le_card (Finset.inter_subset_inter_left fun ⟨v, b⟩ hv ↦ ?_)).trans
        (hfSpec.1 1 le_rfl hi (seg8 k)).2
      rw [PortalSpec.mem_segInteriorPortals, PortalSpec.mem_segInteriorPortalSites] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      obtain ⟨ht1, ht2, _⟩ := (P.mem_segInteriorPortalOffsets 1 t).mp ht
      exact (mem_siteQubits (q := P.q)).mpr ((mem_segInterior sh _).mpr ⟨t, ht1, ht2, rfl⟩)

/-- Exact operational step count of Algorithm 1 (`alg:DP`, `main.tex:295-310`), counting every
base-case exhaustive-search iteration and every recursive `(S, f, f⁺)` lift evaluation (including
explicit `O(sideLen i ^ 2)` vector assembly). -/
noncomputable def dpTimeSteps (P : PortalSpec) (sh : Shift P.toGridSpec) : ℕ :=
  (∑ S : Square P.toGridSpec P.i₀,
    (rLightBoundaryConfigs P sh S).card * 4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) +
  ∑ i ∈ Finset.range P.i₀, ∑ S : Square P.toGridSpec i,
    ∑ f ∈ rLightBoundaryConfigs P sh S,
      (rLightLifts P sh S f).card * (P.sideLen i ^ 2 + 1)

/-- Exact lookup-table space usage of Algorithm 1 (`main.tex:313-317`, Eq. (5)), storing an
`O((L / 2^i)^2)`-size solution vector for every `(S, f)` across all levels `0..i₀`. -/
noncomputable def dpSpaceCells (P : PortalSpec) (sh : Shift P.toGridSpec) : ℕ :=
  ∑ i ∈ Finset.range (P.i₀ + 1), ∑ S : Square P.toGridSpec i,
    (rLightBoundaryConfigs P sh S).card * (P.sideLen i ^ 2 + 1)

/-- Explicit time complexity bound for Algorithm 1 (`main.tex:308`). -/
theorem dpTimeSteps_le (P : PortalSpec) (sh : Shift P.toGridSpec) :
    dpTimeSteps P sh ≤
      P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2) *
        (4 ^ (5 * P.q + 8 * P.r) * (P.r + 1) ^ 8 * P.portalBound ^ (8 * P.r)) := by
  let B := 4 ^ (4 * P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r)
  let M := 4 ^ (5 * P.q + 8 * P.r) * (P.r + 1) ^ 8 * P.portalBound ^ (8 * P.r)
  have hB_le_M : B ≤ M := by
    have h4 : 4 ^ (4 * P.q + 4 * P.r) ≤ 4 ^ (5 * P.q + 8 * P.r) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hr : (P.r + 1) ^ 4 ≤ (P.r + 1) ^ 8 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    have hm : P.portalBound ^ (4 * P.r) ≤ P.portalBound ^ (8 * P.r) :=
      Nat.pow_le_pow_right (by have := P.four_le_portalBound; omega) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul h4 hr) hm
  have h4i_L2 : ∀ i ≤ P.i₀, 4 ^ i * (P.sideLen i ^ 2 + 1) ≤ 2 * P.L ^ 2 := by
    intro i hi
    have hmul := P.two_pow_mul_sideLen hi
    have h1 : 4 ^ i * P.sideLen i ^ 2 = P.L ^ 2 := by
      have h4 : 4 ^ i = (2 ^ i) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4, ← mul_pow, hmul]
    have h2 : 4 ^ i ≤ P.L ^ 2 := by
      rw [← h1]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (P.sideLen_pos i))
    calc 4 ^ i * (P.sideLen i ^ 2 + 1) = 4 ^ i * P.sideLen i ^ 2 + 4 ^ i := by ring
      _ ≤ P.L ^ 2 + P.L ^ 2 := Nat.add_le_add (le_of_eq h1) h2
      _ = 2 * P.L ^ 2 := by ring
  have hbase : (∑ S : Square P.toGridSpec P.i₀,
      (rLightBoundaryConfigs P sh S).card * 4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) ≤
      P.L ^ 2 * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) * M := by
    calc _ ≤ ∑ _S : Square P.toGridSpec P.i₀,
          M * 4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) :=
          Finset.sum_le_sum fun S _ ↦
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              ((card_rLightBoundaryConfigs_le P sh le_rfl S).trans hB_le_M))
      _ = 4 ^ P.i₀ * (M * 4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) := by
          simp [card_square]
      _ ≤ P.L ^ 2 * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) * M := by
          have h4L : 4 ^ P.i₀ ≤ P.L ^ 2 := by
            have h1 := P.two_pow_mul_sideLen le_rfl
            have h4 : 4 ^ P.i₀ = (2 ^ P.i₀) ^ 2 := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
            rw [h4, ← h1, mul_pow]
            exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (P.sideLen_pos _))
          calc 4 ^ P.i₀ * (M * 4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1))
              = 4 ^ P.i₀ * ((4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) * M) := by ring
            _ ≤ P.L ^ 2 * ((4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) * M) :=
                Nat.mul_le_mul_right _ h4L
            _ = P.L ^ 2 * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) * M := by ring
  have hrec : (∑ i ∈ Finset.range P.i₀, ∑ S : Square P.toGridSpec i,
      ∑ f ∈ rLightBoundaryConfigs P sh S,
        (rLightLifts P sh S f).card * (P.sideLen i ^ 2 + 1)) ≤
      P.i₀ * (2 * P.L ^ 2) * M := by
    have hper_i : ∀ i ∈ Finset.range P.i₀,
        (∑ S : Square P.toGridSpec i, ∑ f ∈ rLightBoundaryConfigs P sh S,
          (rLightLifts P sh S f).card * (P.sideLen i ^ 2 + 1)) ≤ (2 * P.L ^ 2) * M := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hper_S : ∀ S : Square P.toGridSpec i,
          (∑ f ∈ rLightBoundaryConfigs P sh S, (rLightLifts P sh S f).card) ≤ M := by
        intro S
        by_cases hi0 : i = 0
        · subst hi0
          have hcard1 : (rLightBoundaryConfigs P sh S).card ≤ 1 := by
            have hsub : rLightBoundaryConfigs P sh S ⊆ {0} := by
              intro f hf; rw [Finset.mem_singleton]
              have hfS : errorSupport f ⊆ P.squarePortals sh S :=
                ((mem_rLightBoundaryConfigs P sh S).mp hf).2
              have hemp : P.squarePortals sh S = ∅ := by
                ext ⟨v, b⟩; simp [PortalSpec.squarePortals_eq_siteQubits, mem_siteQubits]
              rw [hemp, Finset.subset_empty] at hfS
              funext q; by_contra hne
              have := (mem_errorSupport).mpr hne; rw [hfS] at this; exact Finset.notMem_empty q this
            exact (Finset.card_le_card hsub).trans (by simp)
          have hL0 : ∀ f, (rLightLifts P sh S f).card ≤ M := fun f ↦ by
            have h := (card_rLightLifts_le P sh hi S f).2 rfl
            refine h.trans ?_
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by decide) (by omega)))
          calc ∑ f ∈ rLightBoundaryConfigs P sh S, (rLightLifts P sh S f).card
              ≤ ∑ _f ∈ rLightBoundaryConfigs P sh S, M := Finset.sum_le_sum fun f _ ↦ hL0 f
            _ = (rLightBoundaryConfigs P sh S).card * M := by simp
            _ ≤ 1 * M := Nat.mul_le_mul_right M hcard1
            _ = M := one_mul M
        · have hL1 : ∀ f, (rLightLifts P sh S f).card ≤
              4 ^ (P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r) :=
            fun f ↦ (card_rLightLifts_le P sh hi S f).1 (by omega)
          calc ∑ f ∈ rLightBoundaryConfigs P sh S, (rLightLifts P sh S f).card
              ≤ (rLightBoundaryConfigs P sh S).card *
                  (4 ^ (P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r)) := by
                simpa using Finset.sum_le_sum fun f _ ↦ hL1 f
            _ ≤ B * (4 ^ (P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r)) :=
                Nat.mul_le_mul_right _ (card_rLightBoundaryConfigs_le P sh (Nat.le_of_lt hi) S)
            _ = M := by
                dsimp only [B, M]
                have h4 : 4 ^ (4 * P.q + 4 * P.r) * 4 ^ (P.q + 4 * P.r) =
                    4 ^ (5 * P.q + 8 * P.r) := by rw [← pow_add]; congr 1; omega
                have hr : (P.r + 1) ^ 4 * (P.r + 1) ^ 4 = (P.r + 1) ^ 8 := by rw [← pow_add]
                have hm : P.portalBound ^ (4 * P.r) * P.portalBound ^ (4 * P.r) =
                    P.portalBound ^ (8 * P.r) := by rw [← pow_add]; congr 1; omega
                calc 4 ^ (4 * P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r) *
                      (4 ^ (P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r))
                    = (4 ^ (4 * P.q + 4 * P.r) * 4 ^ (P.q + 4 * P.r)) *
                      ((P.r + 1) ^ 4 * (P.r + 1) ^ 4) *
                      (P.portalBound ^ (4 * P.r) * P.portalBound ^ (4 * P.r)) := by ring
                  _ = _ := by rw [h4, hr, hm]
      calc ∑ S : Square P.toGridSpec i, ∑ f ∈ rLightBoundaryConfigs P sh S,
            (rLightLifts P sh S f).card * (P.sideLen i ^ 2 + 1)
          = ∑ S : Square P.toGridSpec i,
              (∑ f ∈ rLightBoundaryConfigs P sh S, (rLightLifts P sh S f).card) *
                (P.sideLen i ^ 2 + 1) := by
            refine Finset.sum_congr rfl fun S _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ _S : Square P.toGridSpec i, M * (P.sideLen i ^ 2 + 1) :=
            Finset.sum_le_sum fun S _ ↦ Nat.mul_le_mul_right _ (hper_S S)
        _ = (4 ^ i * (P.sideLen i ^ 2 + 1)) * M := by simp [card_square]; ring
        _ ≤ (2 * P.L ^ 2) * M := Nat.mul_le_mul_right M (h4i_L2 i (Nat.le_of_lt hi))
    calc _ ≤ ∑ _i ∈ Finset.range P.i₀, (2 * P.L ^ 2) * M := Finset.sum_le_sum hper_i
      _ = P.i₀ * (2 * P.L ^ 2) * M := by simp [mul_assoc]
  unfold dpTimeSteps
  calc _ ≤ P.L ^ 2 * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) * M +
            P.i₀ * (2 * P.L ^ 2) * M := Nat.add_le_add hbase hrec
    _ ≤ P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2) * M := by
        have h1 : P.L ^ 2 * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) ≤
            P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) := by
          calc P.L ^ 2 * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1))
              = (P.L ^ 2 * 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) := by ring
            _ ≤ (P.L ^ 2 * (P.i₀ + 1)) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_pos _))
        have h2 : P.i₀ * (2 * P.L ^ 2) ≤ P.L ^ 2 * (P.i₀ + 1) * 2 := by
          calc P.i₀ * (2 * P.L ^ 2) = (P.L ^ 2 * 2) * P.i₀ := by ring
            _ ≤ (P.L ^ 2 * 2) * (P.i₀ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
            _ = P.L ^ 2 * (P.i₀ + 1) * 2 := by ring
        calc P.L ^ 2 * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) * M + P.i₀ * (2 * P.L ^ 2) * M
            = (P.L ^ 2 * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) + P.i₀ * (2 * P.L ^ 2)) * M := by
              ring
          _ ≤ (P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1)) +
                P.L ^ 2 * (P.i₀ + 1) * 2) * M := Nat.mul_le_mul_right M (Nat.add_le_add h1 h2)
          _ = P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2) * M := by ring

/-- Explicit space complexity bound for Algorithm 1 (`main.tex:315`, Eq. (5)). -/
theorem dpSpaceCells_le (P : PortalSpec) (sh : Shift P.toGridSpec) :
    dpSpaceCells P sh ≤
      2 * P.L ^ 2 * (P.i₀ + 1) *
        (4 ^ (4 * P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r)) := by
  let B := 4 ^ (4 * P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r)
  have h4i_L2 : ∀ i ≤ P.i₀, 4 ^ i * (P.sideLen i ^ 2 + 1) ≤ 2 * P.L ^ 2 := by
    intro i hi
    have hmul := P.two_pow_mul_sideLen hi
    have h1 : 4 ^ i * P.sideLen i ^ 2 = P.L ^ 2 := by
      have h4 : 4 ^ i = (2 ^ i) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4, ← mul_pow, hmul]
    have h2 : 4 ^ i ≤ P.L ^ 2 := by
      rw [← h1]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (P.sideLen_pos i))
    calc 4 ^ i * (P.sideLen i ^ 2 + 1) = 4 ^ i * P.sideLen i ^ 2 + 4 ^ i := by ring
      _ ≤ P.L ^ 2 + P.L ^ 2 := Nat.add_le_add (le_of_eq h1) h2
      _ = 2 * P.L ^ 2 := by ring
  unfold dpSpaceCells
  calc ∑ i ∈ Finset.range (P.i₀ + 1), ∑ S : Square P.toGridSpec i,
        (rLightBoundaryConfigs P sh S).card * (P.sideLen i ^ 2 + 1)
      ≤ ∑ i ∈ Finset.range (P.i₀ + 1), ∑ _S : Square P.toGridSpec i, B * (P.sideLen i ^ 2 + 1) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun S _ ↦
          Nat.mul_le_mul_right _
            (card_rLightBoundaryConfigs_le P sh (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) S)
    _ = ∑ i ∈ Finset.range (P.i₀ + 1), (4 ^ i * (P.sideLen i ^ 2 + 1)) * B := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [card_square]; ring
    _ ≤ ∑ _i ∈ Finset.range (P.i₀ + 1), (2 * P.L ^ 2) * B :=
        Finset.sum_le_sum fun i hi ↦
          Nat.mul_le_mul_right B (h4i_L2 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = 2 * P.L ^ 2 * (P.i₀ + 1) * B := by simp; ring

/-- **Theorem `thm:DP` (`main.tex:284-287`, with space bound Eq. (5), `main.tex:315`)**:
Algorithm 1 (`dpSolve`) finds the exact minimum-weight `r`-light error for `σ`. Furthermore, for
fixed `q, s₀, c_m, c_r` and `ε > 0`, whenever `P.portalBound ≤ c_m * (log₂ L) / ε` and
`P.r ≤ c_r / ε`, both `dpTimeSteps` and `dpSpaceCells` are bounded by
`C * L^2 * (Real.logb 2 L) ^ D` with `C, D` independent of `L` and `D = O(1/ε)`. -/
theorem dp_theorem (q s₀ : ℕ) (c_m c_r ε : ℝ) (hc_m : 1 ≤ c_m) (hc_r : 0 ≤ c_r) (hε : 0 < ε) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ (D : ℝ) ≤ 8 * (c_r / ε) + 2 ∧
      ∀ (P : PortalSpec) {p₀ : ℕ} (Ccode : Code2DTTI P.L P.q p₀)
        (sh : Shift P.toGridSpec) (σ : Syndrome P.L p₀),
        P.q = q → P.s₀ = s₀ →
        (P.portalBound : ℝ) ≤ c_m * Real.logb 2 (P.L : ℝ) / ε →
        (P.r : ℝ) ≤ c_r / ε →
        ((∀ e, dpSolve P Ccode sh σ = some e →
            P.IsRLight sh e ∧ Ccode.syndrome e = σ ∧
            ∀ e', P.IsRLight sh e' → Ccode.syndrome e' = σ → errorWeight e ≤ errorWeight e') ∧
         (dpSolve P Ccode sh σ = none → ∀ e, P.IsRLight sh e → Ccode.syndrome e ≠ σ)) ∧
        (dpTimeSteps P sh : ℝ) ≤ C * (P.L : ℝ) ^ 2 * (Real.logb 2 (P.L : ℝ)) ^ D ∧
        (dpSpaceCells P sh : ℝ) ≤ C * (P.L : ℝ) ^ 2 * (Real.logb 2 (P.L : ℝ)) ^ D := by
  let R : ℕ := Nat.floor (c_r / ε)
  let D : ℕ := 8 * R + 1
  let Kconst : ℝ :=
    2 * ((4 ^ (q * s₀ ^ 2) * (s₀ ^ 2 + 1) + 2 : ℕ) : ℝ) *
      ((4 ^ (5 * q + 8 * R) * (R + 1) ^ 8 : ℕ) : ℝ) * (c_m / ε) ^ (8 * R)
  have hKpos : 0 < Kconst := by
    have hcm_pos : 0 < c_m / ε := by positivity
    positivity
  refine ⟨Kconst, D, hKpos, ?_, ?_⟩
  · have hfl : (R : ℝ) ≤ c_r / ε := Nat.floor_le (by positivity)
    push_cast [D]; linarith
  · intro P p₀ Ccode sh σ hq hs0 hm_le hr_le
    refine ⟨dpSolve_correct P Ccode sh σ, ?_, ?_⟩
    · have hL8 : (8 : ℝ) ≤ (P.L : ℝ) := by
        have hs4 : 4 ≤ P.s₀ := by
          rw [P.hs₀_pow]; have : 2 ^ 2 ≤ 2 ^ P.k₀ := Nat.pow_le_pow_right (by decide) P.hk₀
          simpa using this
        have h2 : 2 ≤ 2 ^ P.i₀ := by
          have : 2 ^ 1 ≤ 2 ^ P.i₀ := Nat.pow_le_pow_right (by decide) P.hi₀
          simpa using this
        have hL : P.L = P.s₀ * 2 ^ P.i₀ := P.toGridSpec.L_eq
        exact_mod_cast (by nlinarith : 8 ≤ P.L)
      have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (P.L : ℝ) := by
        have h2L : (2 : ℝ) ≤ (P.L : ℝ) := by linarith
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2L
        simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
      have hi0_le_log : (P.i₀ : ℝ) ≤ Real.logb 2 (P.L : ℝ) := by
        have hpow_le : (2 ^ P.i₀ : ℝ) ≤ (P.L : ℝ) := by
          have hL : P.L = P.s₀ * 2 ^ P.i₀ := P.toGridSpec.L_eq
          have hs1 : 1 ≤ P.s₀ := P.s₀_pos
          exact_mod_cast (by nlinarith : 2 ^ P.i₀ ≤ P.L)
        have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_le
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
      have hi0_plus : ((P.i₀ + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (P.L : ℝ) := by
        push_cast; linarith
      have hr_nat : P.r ≤ R := Nat.le_floor hr_le
      have hm_le' : (P.portalBound : ℝ) ≤ (c_m / ε) * Real.logb 2 (P.L : ℝ) := by
        linarith [show c_m * Real.logb 2 (P.L : ℝ) / ε = (c_m / ε) * Real.logb 2 (P.L : ℝ) by ring]
      have hcm_ge1 : (1 : ℝ) ≤ (c_m / ε) * Real.logb 2 (P.L : ℝ) := by
        have h4 : (4 : ℝ) ≤ (P.portalBound : ℝ) := by exact_mod_cast P.four_le_portalBound
        linarith
      have hm_pow : ((P.portalBound ^ (8 * P.r) : ℕ) : ℝ) ≤
          (c_m / ε) ^ (8 * R) * (Real.logb 2 (P.L : ℝ)) ^ (8 * R) := by
        push_cast
        calc (P.portalBound : ℝ) ^ (8 * P.r)
            ≤ ((c_m / ε) * Real.logb 2 (P.L : ℝ)) ^ (8 * P.r) := by gcongr
          _ ≤ ((c_m / ε) * Real.logb 2 (P.L : ℝ)) ^ (8 * R) :=
              pow_le_pow_right₀ hcm_ge1 (by omega)
          _ = (c_m / ε) ^ (8 * R) * (Real.logb 2 (P.L : ℝ)) ^ (8 * R) := mul_pow _ _ _
      have hbase_le : ((4 ^ (5 * q + 8 * P.r) * (P.r + 1) ^ 8 : ℕ) : ℝ) ≤
          ((4 ^ (5 * q + 8 * R) * (R + 1) ^ 8 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_left (by omega) 8)
      have hstep : (dpTimeSteps P sh : ℝ) ≤
          (P.L : ℝ) ^ 2 * ((P.i₀ + 1 : ℕ) : ℝ) *
            ((4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2 : ℕ) : ℝ) *
            (((4 ^ (5 * P.q + 8 * P.r) * (P.r + 1) ^ 8 : ℕ) : ℝ) *
              ((P.portalBound ^ (8 * P.r) : ℕ) : ℝ)) := by
        have h := dpTimeSteps_le P sh
        have hR : (dpTimeSteps P sh : ℝ) ≤
            ((P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2) *
              (4 ^ (5 * P.q + 8 * P.r) * (P.r + 1) ^ 8 * P.portalBound ^ (8 * P.r)) : ℕ) : ℝ) := by
          exact_mod_cast h
        simpa [Nat.cast_mul, Nat.cast_pow] using hR
      rw [hq, hs0] at hstep
      calc (dpTimeSteps P sh : ℝ)
          ≤ (P.L : ℝ) ^ 2 * (2 * Real.logb 2 (P.L : ℝ)) *
              ((4 ^ (q * s₀ ^ 2) * (s₀ ^ 2 + 1) + 2 : ℕ) : ℝ) *
              (((4 ^ (5 * q + 8 * R) * (R + 1) ^ 8 : ℕ) : ℝ) *
                ((c_m / ε) ^ (8 * R) * (Real.logb 2 (P.L : ℝ)) ^ (8 * R))) := by
            refine hstep.trans ?_
            have h1 := mul_le_mul_of_nonneg_left hi0_plus (by positivity : (0 : ℝ) ≤ (P.L : ℝ) ^ 2)
            have h2 := mul_le_mul_of_nonneg_right h1
              (by positivity : (0 : ℝ) ≤ ((4 ^ (q * s₀ ^ 2) * (s₀ ^ 2 + 1) + 2 : ℕ) : ℝ))
            have h3 := mul_le_mul hbase_le hm_pow (by positivity) (by positivity)
            exact mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = Kconst * (P.L : ℝ) ^ 2 * (Real.logb 2 (P.L : ℝ)) ^ D := by
            simp only [Kconst, D, pow_succ]; ring
    · -- Space complexity `dpSpaceCells ≤ dpTimeSteps` (or direct from `dpSpaceCells_le`)!
      have hsp_le_t : dpSpaceCells P sh ≤
          P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2) *
            (4 ^ (5 * P.q + 8 * P.r) * (P.r + 1) ^ 8 * P.portalBound ^ (8 * P.r)) := by
        refine (dpSpaceCells_le P sh).trans ?_
        have h1 : 4 ^ (4 * P.q + 4 * P.r) * (P.r + 1) ^ 4 * P.portalBound ^ (4 * P.r) ≤
            4 ^ (5 * P.q + 8 * P.r) * (P.r + 1) ^ 8 * P.portalBound ^ (8 * P.r) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
              (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
            (Nat.pow_le_pow_right (by have := P.four_le_portalBound; omega) (by omega))
        have h2 : 2 * P.L ^ 2 * (P.i₀ + 1) ≤
            P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2) := by
          have : 2 ≤ 4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2 := Nat.le_add_left _ _
          calc 2 * P.L ^ 2 * (P.i₀ + 1) = P.L ^ 2 * (P.i₀ + 1) * 2 := by ring
            _ ≤ P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2) :=
                Nat.mul_le_mul_left _ this
        exact Nat.mul_le_mul h2 h1
      have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (P.L : ℝ) := by
        have h2L : (2 : ℝ) ≤ (P.L : ℝ) := by have := P.six_le_L; exact_mod_cast (by omega : 2 ≤ P.L)
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2L
        simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
      have hi0_le_log : (P.i₀ : ℝ) ≤ Real.logb 2 (P.L : ℝ) := by
        have hpow_le : (2 ^ P.i₀ : ℝ) ≤ (P.L : ℝ) := by
          have hL : P.L = P.s₀ * 2 ^ P.i₀ := P.toGridSpec.L_eq
          have hs1 : 1 ≤ P.s₀ := P.s₀_pos
          exact_mod_cast (by nlinarith : 2 ^ P.i₀ ≤ P.L)
        have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_le
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
      have hi0_plus : ((P.i₀ + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (P.L : ℝ) := by
        push_cast; linarith
      have hr_nat : P.r ≤ R := Nat.le_floor hr_le
      have hm_le' : (P.portalBound : ℝ) ≤ (c_m / ε) * Real.logb 2 (P.L : ℝ) := by
        linarith [show c_m * Real.logb 2 (P.L : ℝ) / ε = (c_m / ε) * Real.logb 2 (P.L : ℝ) by ring]
      have hcm_ge1 : (1 : ℝ) ≤ (c_m / ε) * Real.logb 2 (P.L : ℝ) := by
        have h4 : (4 : ℝ) ≤ (P.portalBound : ℝ) := by exact_mod_cast P.four_le_portalBound
        linarith
      have hm_pow : ((P.portalBound ^ (8 * P.r) : ℕ) : ℝ) ≤
          (c_m / ε) ^ (8 * R) * (Real.logb 2 (P.L : ℝ)) ^ (8 * R) := by
        push_cast
        calc (P.portalBound : ℝ) ^ (8 * P.r)
            ≤ ((c_m / ε) * Real.logb 2 (P.L : ℝ)) ^ (8 * P.r) := by gcongr
          _ ≤ ((c_m / ε) * Real.logb 2 (P.L : ℝ)) ^ (8 * R) :=
              pow_le_pow_right₀ hcm_ge1 (by omega)
          _ = (c_m / ε) ^ (8 * R) * (Real.logb 2 (P.L : ℝ)) ^ (8 * R) := mul_pow _ _ _
      have hbase_le : ((4 ^ (5 * q + 8 * P.r) * (P.r + 1) ^ 8 : ℕ) : ℝ) ≤
          ((4 ^ (5 * q + 8 * R) * (R + 1) ^ 8 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_left (by omega) 8)
      have hstep : (dpSpaceCells P sh : ℝ) ≤
          (P.L : ℝ) ^ 2 * ((P.i₀ + 1 : ℕ) : ℝ) *
            ((4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2 : ℕ) : ℝ) *
            (((4 ^ (5 * P.q + 8 * P.r) * (P.r + 1) ^ 8 : ℕ) : ℝ) *
              ((P.portalBound ^ (8 * P.r) : ℕ) : ℝ)) := by
        have hR : (dpSpaceCells P sh : ℝ) ≤
            ((P.L ^ 2 * (P.i₀ + 1) * (4 ^ (P.q * P.s₀ ^ 2) * (P.s₀ ^ 2 + 1) + 2) *
              (4 ^ (5 * P.q + 8 * P.r) * (P.r + 1) ^ 8 * P.portalBound ^ (8 * P.r)) : ℕ) : ℝ) := by
          exact_mod_cast hsp_le_t
        simpa [Nat.cast_mul, Nat.cast_pow] using hR
      rw [hq, hs0] at hstep
      calc (dpSpaceCells P sh : ℝ)
          ≤ (P.L : ℝ) ^ 2 * (2 * Real.logb 2 (P.L : ℝ)) *
              ((4 ^ (q * s₀ ^ 2) * (s₀ ^ 2 + 1) + 2 : ℕ) : ℝ) *
              (((4 ^ (5 * q + 8 * R) * (R + 1) ^ 8 : ℕ) : ℝ) *
                ((c_m / ε) ^ (8 * R) * (Real.logb 2 (P.L : ℝ)) ^ (8 * R))) := by
            refine hstep.trans ?_
            have h1 := mul_le_mul_of_nonneg_left hi0_plus (by positivity : (0 : ℝ) ≤ (P.L : ℝ) ^ 2)
            have h2 := mul_le_mul_of_nonneg_right h1
              (by positivity : (0 : ℝ) ≤ ((4 ^ (q * s₀ ^ 2) * (s₀ ^ 2 + 1) + 2 : ℕ) : ℝ))
            have h3 := mul_le_mul hbase_le hm_pow (by positivity) (by positivity)
            exact mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = Kconst * (P.L : ℝ) ^ 2 * (Real.logb 2 (P.L : ℝ)) ^ D := by
            simp only [Kconst, D, pow_succ]; ring

end Papers.arxiv_2606_18145
