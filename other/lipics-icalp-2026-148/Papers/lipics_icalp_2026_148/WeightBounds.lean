module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_148.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weight Bounds and Decision List Containment (Section 3)

This module proves:

* **Muroga's weight bound** (`exists_muroga_weights`): every `LTF` on `ι → Bool` (with
  `n = Fintype.card ι`) is represented by integer weights of magnitude at most `(n + 1) * (n + 1)!`;
* **Bit-splitting reduction `LTF ⊆ OR ∘ ELTF`** (`isBoundedLTF_subset_eldl_one`,
  `isLTF_subset_eldl_one`): every `LTF` with weight bound `M` is computable by an all-true-trigger
  `ELDL_{1,1}` of size at most `(Nat.log 2 M + 1) * (n + 1)`;
* **Proposition 19** (`dl_subset_boundedLTF`): any `DL` of alternation depth `k` is a bounded-weight
  `LTF` with weight bound `2 * (2 * n + 1) ^ k`;
* **Proposition 20** (`dl_subset_boundedLDL_one`): any `DL` of size `s` is computable by a depth-1
  bounded-weight `LDL` of size at most `s + 1` and weight bound `s + 1`.
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Finset Matrix

/-! ### 1. Muroga's integer weight bound for LTFs -/

section Muroga

private def augInt {ι : Type*} (x : ι → Bool) : Option ι → ℤ
  | none => 1
  | some i => bitInt (x i)

private def augReal {ι : Type*} (x : ι → Bool) : Option ι → ℝ :=
  fun k => (augInt x k : ℝ)

private theorem abs_det_le_factorial {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℤ) (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ ((Fintype.card κ).factorial : ℤ) := by
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℤ) * ∏ i : κ, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm κ, |(Equiv.Perm.sign σ : ℤ) * ∏ i : κ, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm κ, (1 : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        have hprod : ∀ s : Finset κ,
            0 ≤ ∏ i ∈ s, |M (σ i) i| ∧ ∏ i ∈ s, |M (σ i) i| ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have ha0 : 0 ≤ |M (σ a) a| := abs_nonneg _
            have ha1 : |M (σ a) a| ≤ 1 := hM (σ a) a
            exact ⟨mul_nonneg ha0 ih.1, by nlinarith⟩
        exact (hprod Finset.univ).2
    _ = ((Fintype.card κ).factorial : ℤ) := by
        simp [Fintype.card_perm]

private theorem exists_nonzero_orth_of_lt_top {κ : Type*} [Fintype κ]
    (W : Submodule ℝ (κ → ℝ)) (hW : W < ⊤) :
    ∃ d : κ → ℝ, d ≠ 0 ∧ ∀ y ∈ W, ∑ k, d k * y k = 0 := by
  classical
  have hy₀_ex : ∃ y, y ∉ W := by
    by_contra h
    push Not at h
    exact hW.ne (eq_top_iff.mpr fun y _ => h y)
  obtain ⟨y₀, hy₀⟩ := hy₀_ex
  let q : (κ → ℝ) ⧸ W := Submodule.Quotient.mk y₀
  have hq : q ≠ 0 := fun h => hy₀ ((Submodule.Quotient.mk_eq_zero W).mp h)
  let b := Module.Basis.ofVectorSpace ℝ ((κ → ℝ) ⧸ W)
  have hex : ∃ i, b.repr q i ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : b.repr q = 0 := by
      ext i
      exact h i
    exact hq (b.repr.injective (by simpa using h0))
  obtain ⟨i, hi⟩ := hex
  let φ : (κ → ℝ) →ₗ[ℝ] ℝ := (b.coord i).comp W.mkQ
  let d : κ → ℝ := fun k => φ (Pi.single k 1)
  have hφ_eq : ∀ y : κ → ℝ, φ y = ∑ k, d k * y k := by
    intro y
    have hy : y = ∑ k : κ, y k • Pi.single k (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨d, ?_, ?_⟩
  · intro hd
    have h1 : φ y₀ = b.repr q i := by
      simp only [φ, LinearMap.comp_apply, Module.Basis.coord_apply]
      rfl
    rw [hφ_eq y₀, hd] at h1
    simp at h1
    exact hi h1.symm
  · intro y hy
    rw [← hφ_eq y]
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr hy, map_zero]

/-- **Muroga's weight bound**: Every `LTF` on `ι → Bool` (with `n = Fintype.card ι`) can be
represented with integer weights of absolute value at most `(n + 1) * (n + 1)!`. -/
theorem exists_muroga_weights {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} (hf : IsLTF f) :
    IsBoundedLTF ((Fintype.card ι + 1) * (Fintype.card ι + 1).factorial) f := by
  classical
  let s : (ι → Bool) → ℝ := fun x => if f x then 1 else -1
  let sInt : (ι → Bool) → ℤ := fun x => if f x then 1 else -1
  have hs_cast : ∀ x, (sInt x : ℝ) = s x := fun x => by cases f x <;> simp [s, sInt]
  let Feasible (v : Option ι → ℝ) : Prop :=
    ∀ x : ι → Bool, 1 ≤ s x * ∑ k : Option ι, v k * augReal x k
  let activeSet (v : Option ι → ℝ) : Set (Option ι → ℝ) :=
    {y | ∃ x : ι → Bool, y = augReal x ∧ s x * ∑ k : Option ι, v k * augReal x k = 1}
  let activeSub (v : Option ι → ℝ) : Submodule ℝ (Option ι → ℝ) :=
    Submodule.span ℝ (activeSet v)
  have hexFeas : ∃ v, Feasible v := by
    obtain ⟨w₀, w, hfw⟩ := hf
    let v₀ : Option ι → ℝ := fun k => match k with
      | none => (2 * w₀ - 1 : ℤ)
      | some i => (2 * w i : ℤ)
    refine ⟨v₀, fun x => ?_⟩
    have hsum : ∑ k : Option ι, v₀ k * augReal x k =
        ((2 * (w₀ + ∑ i : ι, w i * bitInt (x i)) - 1 : ℤ) : ℝ) := by
      rw [Fintype.sum_option]
      simp only [v₀, augReal, augInt, mul_one, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_add, Int.cast_sum, Int.cast_one]
      have hterm : ∑ i : ι, (2 : ℝ) * (w i : ℝ) * (bitInt (x i) : ℝ) =
          (2 : ℝ) * ∑ i : ι, (w i : ℝ) * (bitInt (x i) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hterm]
      ring
    rw [hsum]
    have hx := hfw x
    rw [sgnInt_def] at hx
    cases hfx : f x
    · rw [hfx] at hx
      have hle : w₀ + ∑ i : ι, w i * bitInt (x i) ≤ 0 := by
        have : ¬ (0 < w₀ + ∑ i : ι, w i * bitInt (x i)) := by simpa using hx.symm
        omega
      have hle' : ((2 * (w₀ + ∑ i : ι, w i * bitInt (x i)) - 1 : ℤ) : ℝ) ≤ -1 := by
        have : (2 * (w₀ + ∑ i : ι, w i * bitInt (x i)) - 1 : ℤ) ≤ -1 := by omega
        exact_mod_cast this
      simp only [s, hfx, Bool.false_eq_true, ↓reduceIte]
      linarith
    · rw [hfx] at hx
      have hge : 1 ≤ w₀ + ∑ i : ι, w i * bitInt (x i) := by
        have : 0 < w₀ + ∑ i : ι, w i * bitInt (x i) := by simpa using hx.symm
        omega
      have hge' : (1 : ℝ) ≤ ((2 * (w₀ + ∑ i : ι, w i * bitInt (x i)) - 1 : ℤ) : ℝ) := by
        have : (1 : ℤ) ≤ 2 * (w₀ + ∑ i : ι, w i * bitInt (x i)) - 1 := by omega
        exact_mod_cast this
      simp only [s, hfx, ↓reduceIte]
      linarith
  -- Choose a feasible `v` maximizing `finrank (activeSub v)`.
  let ranks : Set ℕ := {r | ∃ v, Feasible v ∧ Module.finrank ℝ (activeSub v) = r}
  have hranks_ne : ranks.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hexFeas
    exact ⟨Module.finrank ℝ (activeSub v₀), v₀, hv₀, rfl⟩
  have hranks_bdd : BddAbove ranks := by
    refine ⟨Module.finrank ℝ (Option ι → ℝ), ?_⟩
    rintro r ⟨v, _, rfl⟩
    exact Submodule.finrank_le (activeSub v)
  let rMax : ℕ := sSup ranks
  have hrMax_mem : rMax ∈ ranks := Nat.sSup_mem hranks_ne hranks_bdd
  have hrMax : ∀ r ∈ ranks, r ≤ rMax := fun r hr => le_csSup hranks_bdd hr
  obtain ⟨v, hvFeas, hvRank⟩ := hrMax_mem
  -- Prove `activeSub v = ⊤`.
  have htop : activeSub v = ⊤ := by
    by_contra hne
    have hlt : activeSub v < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨d0, hd0_ne, hd0_orth⟩ := exists_nonzero_orth_of_lt_top (activeSub v) hlt
    -- `d0` cannot vanish on all `augReal x`.
    have hex_nz : ∃ x : ι → Bool, ∑ k : Option ι, d0 k * augReal x k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hd0_ne
      ext k
      have hnone : d0 none = 0 := by
        have h := hall (fun _ => false)
        rw [Fintype.sum_option] at h
        simpa [augReal, augInt] using h
      cases k with
      | none => exact hnone
      | some i =>
        have h := hall (Function.update (fun _ => false) i true)
        rw [Fintype.sum_option] at h
        have hsum :
            ∑ j : ι, d0 (some j) * augReal (Function.update (fun _ => false) i true) (some j) =
            d0 (some i) := by
          rw [Finset.sum_eq_single i]
          · simp [augReal, augInt]
          · intro j _ hji
            simp [augReal, augInt, Function.update_of_ne hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hsum] at h
        simp only [augReal, augInt, Int.cast_one, mul_one, hnone, zero_add] at h
        exact h
    obtain ⟨x₀, hx₀⟩ := hex_nz
    -- Choose sign of `d ∈ {d0, -d0}` so `s x₀ * (d · aug x₀) < 0`.
    let d : Option ι → ℝ :=
      if s x₀ * ∑ k : Option ι, d0 k * augReal x₀ k < 0 then d0 else -d0
    have hd_orth : ∀ y ∈ activeSub v, ∑ k : Option ι, d k * y k = 0 := by
      intro y hy
      dsimp only [d]
      split_ifs
      · exact hd0_orth y hy
      · simp [hd0_orth y hy]
    have hx₀_neg : s x₀ * ∑ k : Option ι, d k * augReal x₀ k < 0 := by
      dsimp only [d]
      split_ifs with hlt0
      · exact hlt0
      · have hsne : s x₀ ≠ 0 := by cases hfx : f x₀ <;> simp [s, hfx]
        have hprod_ne : s x₀ * ∑ k : Option ι, d0 k * augReal x₀ k ≠ 0 := mul_ne_zero hsne hx₀
        have hpos0 : 0 < s x₀ * ∑ k : Option ι, d0 k * augReal x₀ k :=
          lt_of_le_of_ne (not_lt.mp hlt0) hprod_ne.symm
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
        linarith
    let bad : Finset (ι → Bool) :=
      Finset.univ.filter (fun x => s x * ∑ k : Option ι, d k * augReal x k < 0)
    have hbad_ne : bad.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_neg⟩⟩
    let ratio (x : ι → Bool) : ℝ :=
      (s x * ∑ k : Option ι, v k * augReal x k - 1) /
        (-(s x * ∑ k : Option ι, d k * augReal x k))
    obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := Finset.exists_min_image bad ratio hbad_ne
    have hxStar_neg : s xStar * ∑ k : Option ι, d k * augReal xStar k < 0 :=
      (Finset.mem_filter.mp hxStar_mem).2
    let t : ℝ := ratio xStar
    have ht_nonneg : 0 ≤ t := by
      apply div_nonneg
      · linarith [hvFeas xStar]
      · linarith
    let v' : Option ι → ℝ := fun k => v k + t * d k
    have hdot_v' : ∀ x : ι → Bool,
        s x * ∑ k : Option ι, v' k * augReal x k =
        s x * ∑ k : Option ι, v k * augReal x k +
          t * (s x * ∑ k : Option ι, d k * augReal x k) := by
      intro x
      have h1 : ∑ k : Option ι, v' k * augReal x k =
          (∑ k : Option ι, v k * augReal x k) + t * ∑ k : Option ι, d k * augReal x k := by
        simp only [v', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1]
      ring
    have hv'_feas : Feasible v' := by
      intro x
      rw [hdot_v' x]
      by_cases hneg : s x * ∑ k : Option ι, d k * augReal x k < 0
      · have hx_bad : x ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩
        have hle := hxStar_min x hx_bad
        have hden : 0 < -(s x * ∑ k : Option ι, d k * augReal x k) := by linarith
        have hmul := (le_div_iff₀ hden).mp hle
        linarith
      · have hge : 0 ≤ s x * ∑ k : Option ι, d k * augReal x k := not_lt.mp hneg
        have hprod : 0 ≤ t * (s x * ∑ k : Option ι, d k * augReal x k) :=
          mul_nonneg ht_nonneg hge
        linarith [hvFeas x]
    have hsub : activeSub v ≤ activeSub v' := by
      apply Submodule.span_mono
      rintro y ⟨x, rfl, hact⟩
      refine ⟨x, rfl, ?_⟩
      rw [hdot_v' x, hact]
      have horth := hd_orth (augReal x) (Submodule.subset_span ⟨x, rfl, hact⟩)
      rw [horth]
      ring
    have hxStar_act : augReal xStar ∈ activeSub v' := by
      apply Submodule.subset_span
      refine ⟨xStar, rfl, ?_⟩
      rw [hdot_v' xStar]
      have hden : -(s xStar * ∑ k : Option ι, d k * augReal xStar k) ≠ 0 := by linarith
      dsimp only [t, ratio]
      have hcancel :
          ((s xStar * ∑ k, v k * augReal xStar k - 1) /
            -(s xStar * ∑ k, d k * augReal xStar k)) *
            (s xStar * ∑ k, d k * augReal xStar k) =
          -(s xStar * ∑ k, v k * augReal xStar k - 1) := by
        have h1 := div_mul_cancel₀ (s xStar * ∑ k, v k * augReal xStar k - 1) hden
        linarith
      linarith
    have hxStar_not : augReal xStar ∉ activeSub v := by
      intro hmem
      have horth := hd_orth (augReal xStar) hmem
      rw [horth, mul_zero] at hxStar_neg
      exact lt_irrefl 0 hxStar_neg
    have hstrict : activeSub v < activeSub v' :=
      lt_of_le_of_ne hsub fun heq => hxStar_not (heq ▸ hxStar_act)
    have hrank_lt : Module.finrank ℝ (activeSub v) < Module.finrank ℝ (activeSub v') :=
      Submodule.finrank_lt_finrank_of_lt hstrict
    have hle_max : Module.finrank ℝ (activeSub v') ≤ rMax :=
      hrMax _ ⟨v', hv'_feas, rfl⟩
    omega
  -- Extract a basis of `Option ι → ℝ` from `activeSet v`.
  obtain ⟨tSet, ht_sub, ht_span, ht_lin⟩ := exists_linearIndependent ℝ (activeSet v)
  have ht_span_top : Submodule.span ℝ tSet = ⊤ := by
    rw [ht_span]
    exact htop
  let bAct : Module.Basis tSet ℝ (Option ι → ℝ) :=
    Module.Basis.mk ht_lin (by rw [Subtype.range_coe_subtype]; exact le_of_eq ht_span_top.symm)
  have : Finite tSet := Module.Finite.finite_basis bAct
  let _ : Fintype tSet := Fintype.ofFinite tSet
  have hcard_eq : Fintype.card (Option ι) = Fintype.card tSet := by
    have h1 := Module.finrank_eq_card_basis bAct
    rw [Module.finrank_pi] at h1
    exact h1
  let e : Option ι ≃ tSet := Fintype.equivOfCardEq hcard_eq
  have hpick : ∀ j : Option ι,
      ∃ x : ι → Bool, (e j).1 = augReal x ∧ s x * ∑ k : Option ι, v k * augReal x k = 1 :=
    fun j => ht_sub (e j).2
  choose xs hxs_eq hxs_act using hpick
  -- Construct the integer matrix `A` with rows `augInt (xs j)` and RHS `b j = sInt (xs j)`.
  let A : Matrix (Option ι) (Option ι) ℤ := Matrix.of fun j k => augInt (xs j) k
  let bVec : Option ι → ℤ := fun j => sInt (xs j)
  let A_R : Matrix (Option ι) (Option ι) ℝ := A.map Int.cast
  have hAv : A_R *ᵥ v = fun j => (bVec j : ℝ) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, A_R, A, Matrix.map_apply, Matrix.of_apply, bVec, hs_cast]
    have h1 : ∑ k : Option ι, (augInt (xs j) k : ℝ) * v k =
        ∑ k : Option ι, v k * augReal (xs j) k :=
      Finset.sum_congr rfl fun k _ => by simp [augReal, mul_comm]
    rw [h1]
    have hact := hxs_act j
    cases hfx : f (xs j) <;> simp [s, hfx] at hact ⊢ <;> linarith
  have hdet_ne : A.det ≠ 0 := by
    intro hdet0
    have hdetR : A_R.det = 0 := by
      have hmap : A_R.det = (A.det : ℝ) := by
        simpa [A_R] using ((Int.castRingHom ℝ).map_det A).symm
      rw [hmap, hdet0, Int.cast_zero]
    have hdetT : A_R.transpose.det = 0 := by rw [Matrix.det_transpose, hdetR]
    obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hcomb : ∑ j : Option ι, c j • (e j).1 = 0 := by
      ext k
      have hk := congrFun hc_zero k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, A_R, A,
        Matrix.map_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      calc ∑ j : Option ι, c j * (e j).1 k
          = ∑ j : Option ι, (augInt (xs j) k : ℝ) * c j :=
            Finset.sum_congr rfl fun j _ => by rw [hxs_eq j]; simp [augReal, mul_comm]
        _ = 0 := hk
    have hlin : LinearIndependent ℝ (fun j : Option ι => (e j).1) :=
      ht_lin.comp e e.injective
    have hc0 : c = 0 := by
      ext j
      exact Fintype.linearIndependent_iff.mp hlin c hcomb j
    exact hc_ne hc0
  -- By Cramer's rule: `A.det • v = A.adjugate *ᵥ bVec`.
  let adjb : Option ι → ℤ := A.adjugate *ᵥ bVec
  let signDet : ℤ := if 0 < A.det then 1 else -1
  let u : Option ι → ℤ := fun k => signDet * adjb k
  have hu_eq : ∀ k : Option ι, (u k : ℝ) = |(A.det : ℝ)| * v k := by
    have hmul : A_R.adjugate *ᵥ (A_R *ᵥ v) = A_R.det • v := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hAv] at hmul
    have hadj_map : A_R.adjugate = A.adjugate.map Int.cast := by
      simpa [A_R] using ((Int.castRingHom ℝ).map_adjugate A).symm
    have hdet_map : A_R.det = (A.det : ℝ) := by
      simpa [A_R] using ((Int.castRingHom ℝ).map_det A).symm
    intro k
    have hk := congrFun hmul k
    simp only [hadj_map, hdet_map, Pi.smul_apply, smul_eq_mul] at hk
    have hadjb_cast : (adjb k : ℝ) = (A.adjugate.map Int.cast *ᵥ fun j => (bVec j : ℝ)) k := by
      simp [adjb, Matrix.mulVec, dotProduct]
    rw [← hadjb_cast] at hk
    dsimp only [u, signDet]
    by_cases hpos : 0 < A.det
    · have hposR : (0 : ℝ) < (A.det : ℝ) := by exact_mod_cast hpos
      simp only [hpos, ↓reduceIte, one_mul, abs_of_pos hposR]
      exact hk
    · have hneg : A.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
      have hnegR : (A.det : ℝ) < 0 := by exact_mod_cast hneg
      simp only [hpos, ↓reduceIte, abs_of_neg hnegR, Int.cast_mul, Int.cast_neg, Int.cast_one]
      rw [hk]
      ring
  -- Bound `|u k| ≤ (n + 1) * (n + 1)!`.
  have hu_bdd : ∀ k : Option ι,
      |u k| ≤ (((Fintype.card ι + 1) * (Fintype.card ι + 1).factorial : ℕ) : ℤ) := by
    intro k
    have hsign : |signDet| = 1 := by dsimp only [signDet]; split_ifs <;> decide
    rw [show |u k| = |adjb k| by simp [u, abs_mul, hsign]]
    have hA_ent : ∀ i j, |A i j| ≤ 1 := by
      intro i j
      cases j with
      | none => simp [A, augInt]
      | some a => cases h : xs i a <;> simp [A, augInt, bitInt_eq_ite, h]
    have hadj_le : ∀ i j, |A.adjugate i j| ≤ ((Fintype.card ι + 1).factorial : ℤ) := by
      intro i j
      rw [Matrix.adjugate_apply]
      have hupd : ∀ r c, |(A.updateRow j (Pi.single i (1 : ℤ))) r c| ≤ 1 := by
        intro r c
        by_cases hr : r = j
        · subst hr
          rw [Matrix.updateRow_self]
          by_cases hc : c = i <;> simp [hc]
        · rw [Matrix.updateRow_ne hr]
          exact hA_ent r c
      have hle := abs_det_le_factorial (A.updateRow j (Pi.single i 1)) hupd
      simpa [Fintype.card_option] using hle
    calc |adjb k|
        = |∑ j : Option ι, A.adjugate k j * bVec j| := rfl
      _ ≤ ∑ j : Option ι, |A.adjugate k j * bVec j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Option ι, ((Fintype.card ι + 1).factorial : ℤ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hb1 : |bVec j| = 1 := by cases h : f (xs j) <;> simp [bVec, sInt, h]
          rw [hb1, mul_one]
          exact hadj_le k j
      _ = (((Fintype.card ι + 1) * (Fintype.card ι + 1).factorial : ℕ) : ℤ) := by
          simp [Fintype.card_option]
  refine ⟨u none, fun i => u (some i), hu_bdd none, fun i => hu_bdd (some i), fun x => ?_⟩
  have hdet_ge : (1 : ℝ) ≤ |(A.det : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |A.det| := Int.one_le_abs hdet_ne
    exact_mod_cast h1
  have hsum_real : ((u none + ∑ i : ι, u (some i) * bitInt (x i) : ℤ) : ℝ) =
      |(A.det : ℝ)| * ∑ k : Option ι, v k * augReal x k := by
    rw [Fintype.sum_option, mul_add, Finset.mul_sum]
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, hu_eq, augReal, augInt, Int.cast_one,
      mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfeas := hvFeas x
  rw [sgnInt_def]
  cases hfx : f x
  · have hneg : ∑ k : Option ι, v k * augReal x k ≤ -1 := by
      simp only [s, hfx, Bool.false_eq_true, ↓reduceIte] at hfeas
      linarith
    have hneg2 : ((u none + ∑ i : ι, u (some i) * bitInt (x i) : ℤ) : ℝ) ≤ -1 := by
      rw [hsum_real]
      nlinarith
    have hnegZ : u none + ∑ i : ι, u (some i) * bitInt (x i) ≤ -1 := by exact_mod_cast hneg2
    exact (decide_eq_false (by change ¬ (0 < u none + ∑ i, u (some i) * bitInt (x i)); omega)).symm
  · have hpos : 1 ≤ ∑ k : Option ι, v k * augReal x k := by
      simp only [s, hfx, ↓reduceIte] at hfeas
      linarith
    have hpos2 : (1 : ℝ) ≤ ((u none + ∑ i : ι, u (some i) * bitInt (x i) : ℤ) : ℝ) := by
      rw [hsum_real]
      nlinarith
    have hposZ : 1 ≤ u none + ∑ i : ι, u (some i) * bitInt (x i) := by exact_mod_cast hpos2
    exact (decide_eq_true (by change 0 < u none + ∑ i, u (some i) * bitInt (x i); omega)).symm

end Muroga

/-! ### 2. Bit-splitting reduction `LTF ⊆ OR ∘ ELTF` -/

private theorem ediv_two_pow_succ (a : ℤ) (k : ℕ) :
    a / (2 ^ (k + 1) : ℤ) = (a / (2 ^ k : ℤ)) / 2 := by
  rw [pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]

private theorem ediv_two_pow_nonpos_of_abs_lt {a : ℤ} {k : ℕ} (h : |a| < (2 ^ k : ℤ)) :
    a / (2 ^ k : ℤ) ≤ 0 := by
  have hpow : (0 : ℤ) < 2 ^ k := by positivity
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at h
    have : a / (2 ^ k : ℤ) = 0 := Int.ediv_eq_zero_of_lt ha h
    omega
  · have hlt : a < 0 := not_le.mp ha
    have hge : -(2 ^ k : ℤ) < a := by
      rw [abs_of_neg hlt] at h
      linarith
    have : a / (2 ^ k : ℤ) = -1 := by
      have h1 : a + 2 ^ k < 2 ^ k := by linarith
      have h2 : 0 ≤ a + 2 ^ k := by linarith
      have h3 : (a + 2 ^ k) / (2 ^ k : ℤ) = 0 := Int.ediv_eq_zero_of_lt h2 h1
      rw [Int.add_ediv_of_dvd_right (dvd_refl _)] at h3
      rw [Int.ediv_self hpow.ne'] at h3
      omega
    omega

/-- Bit-splitting reduction: every `IsBoundedLTF M` on `ι → Bool` is computable by an
all-true-trigger `ELDL` of alternation depth at most `1`, first output `true` (if non-empty),
default `false`, and size `(Nat.log 2 M + 1) * (Fintype.card ι + 1)`. -/
theorem isBoundedLTF_subset_eldl_one {ι : Type*} [Fintype ι] {M : ℕ}
    {f : (ι → Bool) → Bool} (hf : IsBoundedLTF M f) :
    ∃ L : DecisionList (ι → Bool),
      L.UsesClass IsELTF ∧ L.AllTriggersTrue ∧ L.Computes f ∧
      L.size = (Nat.log 2 M + 1) * (Fintype.card ι + 1) ∧
      L.altDepth ≤ 1 ∧ L.default = false ∧
      ∀ e ∈ L.entries, e.output = true := by
  obtain ⟨w₀, w, hw₀, hw, hfeq⟩ := hf
  let K : ℕ := Nat.log 2 M + 1
  let n : ℕ := Fintype.card ι
  let S (k : ℕ) (x : ι → Bool) : ℤ :=
    w₀ / (2 ^ k : ℤ) + ∑ i : ι, (w i / (2 ^ k : ℤ)) * bitInt (x i)
  have hM_lt : (M : ℤ) < (2 ^ K : ℤ) := by
    have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
    exact_mod_cast h1
  -- Key property 1: `S k x ≥ 1 → S 0 x > 0`.
  have hS_imp_pos : ∀ k x, 1 ≤ S k x → 0 < w₀ + ∑ i : ι, w i * bitInt (x i) := by
    intro k x hSk
    have hpow : (0 : ℤ) < 2 ^ k := by positivity
    have hrem0 : 0 ≤ w₀ % (2 ^ k : ℤ) := Int.emod_nonneg w₀ hpow.ne'
    have hrem : ∀ i : ι, 0 ≤ (w i % (2 ^ k : ℤ)) * bitInt (x i) := fun i =>
      mul_nonneg (Int.emod_nonneg (w i) hpow.ne') (bitInt_nonneg (x i))
    have hdecomp : w₀ + ∑ i : ι, w i * bitInt (x i) =
        (2 ^ k : ℤ) * S k x + (w₀ % (2 ^ k : ℤ) +
          ∑ i : ι, (w i % (2 ^ k : ℤ)) * bitInt (x i)) := by
      have h0 : w₀ = (2 ^ k : ℤ) * (w₀ / (2 ^ k : ℤ)) + w₀ % (2 ^ k : ℤ) :=
        (Int.mul_ediv_add_emod w₀ (2 ^ k : ℤ)).symm
      have hi : ∀ i : ι, w i * bitInt (x i) =
          (2 ^ k : ℤ) * ((w i / (2 ^ k : ℤ)) * bitInt (x i)) +
            (w i % (2 ^ k : ℤ)) * bitInt (x i) := by
        intro i
        have := (Int.mul_ediv_add_emod (w i) (2 ^ k : ℤ)).symm
        calc w i * bitInt (x i)
            = ((2 ^ k : ℤ) * (w i / (2 ^ k : ℤ)) + w i % (2 ^ k : ℤ)) * bitInt (x i) := by
              rw [← this]
          _ = (2 ^ k : ℤ) * ((w i / (2 ^ k : ℤ)) * bitInt (x i)) +
              (w i % (2 ^ k : ℤ)) * bitInt (x i) := by ring
      simp only [S, mul_add, Finset.mul_sum]
      calc w₀ + ∑ i : ι, w i * bitInt (x i)
          = ((2 ^ k : ℤ) * (w₀ / (2 ^ k : ℤ)) + w₀ % (2 ^ k : ℤ)) +
              ∑ i : ι, ((2 ^ k : ℤ) * ((w i / (2 ^ k : ℤ)) * bitInt (x i)) +
                (w i % (2 ^ k : ℤ)) * bitInt (x i)) := by
            rw [← h0]; congr 1; exact Finset.sum_congr rfl fun i _ => hi i
        _ = (2 ^ k : ℤ) * (w₀ / (2 ^ k : ℤ)) +
              (∑ i : ι, (2 ^ k : ℤ) * ((w i / (2 ^ k : ℤ)) * bitInt (x i))) +
              (w₀ % (2 ^ k : ℤ) + ∑ i : ι, (w i % (2 ^ k : ℤ)) * bitInt (x i)) := by
            rw [Finset.sum_add_distrib]; ring
    have hsum_rem : 0 ≤ ∑ i : ι, (w i % (2 ^ k : ℤ)) * bitInt (x i) :=
      Finset.sum_nonneg fun i _ => hrem i
    rw [hdecomp]
    nlinarith
  -- Key property 2: `S K x ≤ 0`.
  have hSK_nonpos : ∀ x, S K x ≤ 0 := by
    intro x
    have h0 : w₀ / (2 ^ K : ℤ) ≤ 0 := ediv_two_pow_nonpos_of_abs_lt (lt_of_le_of_lt hw₀ hM_lt)
    have hi : ∀ i : ι, (w i / (2 ^ K : ℤ)) * bitInt (x i) ≤ 0 := fun i =>
      mul_nonpos_of_nonpos_of_nonneg (ediv_two_pow_nonpos_of_abs_lt (lt_of_le_of_lt (hw i) hM_lt))
        (bitInt_nonneg (x i))
    have hsum : ∑ i : ι, (w i / (2 ^ K : ℤ)) * bitInt (x i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hi i
    linarith
  -- Key property 3: `S k x ≤ 2 * S (k + 1) x + (n + 1)`.
  have hS_step : ∀ k x, S k x ≤ 2 * S (k + 1) x + (n + 1 : ℤ) := by
    intro k x
    have h0 : w₀ / (2 ^ k : ℤ) ≤ 2 * (w₀ / (2 ^ (k + 1) : ℤ)) + 1 := by
      rw [ediv_two_pow_succ]
      have hmod := Int.emod_lt_of_pos (w₀ / (2 ^ k : ℤ)) (by decide : (0 : ℤ) < 2)
      have heq := Int.mul_ediv_add_emod (w₀ / (2 ^ k : ℤ)) 2
      omega
    have hi : ∀ i : ι, (w i / (2 ^ k : ℤ)) * bitInt (x i) ≤
        2 * ((w i / (2 ^ (k + 1) : ℤ)) * bitInt (x i)) + 1 := by
      intro i
      have hdiv : w i / (2 ^ k : ℤ) ≤ 2 * (w i / (2 ^ (k + 1) : ℤ)) + 1 := by
        rw [ediv_two_pow_succ]
        have hmod := Int.emod_lt_of_pos (w i / (2 ^ k : ℤ)) (by decide : (0 : ℤ) < 2)
        have heq := Int.mul_ediv_add_emod (w i / (2 ^ k : ℤ)) 2
        omega
      cases x i
      · simp
      · simp; omega
    have hsum : ∑ i : ι, (w i / (2 ^ k : ℤ)) * bitInt (x i) ≤
        ∑ i : ι, (2 * ((w i / (2 ^ (k + 1) : ℤ)) * bitInt (x i)) + 1) :=
      Finset.sum_le_sum fun i _ => hi i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hsum
    simp only [S, n]
    linarith
  -- Build the list of `K * (n + 1)` ELTF queries testing `S k x = c` for `k < K`, `1 ≤ c ≤ n + 1`.
  let mkQuery (k c : ℕ) : (ι → Bool) → Bool :=
    fun x => decide (-(c + 1 : ℤ) + w₀ / (2 ^ k : ℤ) +
      ∑ i : ι, (w i / (2 ^ k : ℤ)) * bitInt (x i) = 0)
  let entries : List (DecisionListEntry (ι → Bool)) :=
    (List.range K).flatMap fun k =>
      (List.range (n + 1)).map fun c => ⟨mkQuery k c, true, true⟩
  let L : DecisionList (ι → Bool) := ⟨entries, false⟩
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro e he
    simp only [L, entries, List.mem_flatMap, List.mem_map] at he
    obtain ⟨k, _, c, _, rfl⟩ := he
    refine ⟨-(c + 1 : ℤ) + w₀ / (2 ^ k : ℤ), fun i => w i / (2 ^ k : ℤ), fun x => ?_⟩
    simp only [mkQuery, add_assoc]
  · intro e he
    simp only [L, entries, List.mem_flatMap, List.mem_map] at he
    obtain ⟨_, _, _, _, rfl⟩ := he
    rfl
  · intro x
    rw [hfeq x, sgnInt_def]
    by_cases hpos : 0 < w₀ + ∑ i : ι, w i * bitInt (x i)
    · -- Find the largest `k < K` with `1 ≤ S k x`.
      have hexk : ∃ k, k < K ∧ 1 ≤ S k x ∧ S (k + 1) x ≤ 0 := by
        have h0 : 1 ≤ S 0 x := by simp only [S, pow_zero, Int.ediv_one]; omega
        suffices ∀ m, m ≤ K → 1 ≤ S 0 x → S m x ≤ 0 →
            ∃ k, k < m ∧ 1 ≤ S k x ∧ S (k + 1) x ≤ 0 by
          exact this K (le_refl K) h0 (hSK_nonpos x)
        intro m
        induction m with
        | zero => intro _ h1 h2; omega
        | succ m ih =>
          intro hm h0 hsm
          by_cases hcur : 1 ≤ S m x
          · exact ⟨m, Nat.lt_succ_self m, hcur, hsm⟩
          · obtain ⟨k, hkm, hk1, hk2⟩ := ih (Nat.le_of_succ_le hm) h0 (by omega)
            exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
      obtain ⟨k, hkK, hSk_ge, hSk1_le⟩ := hexk
      have hSk_le : S k x ≤ (n + 1 : ℤ) := by linarith [hS_step k x]
      let c : ℕ := (S k x - 1).toNat
      have hc_lt : c < n + 1 := by omega
      have hc_eq : (c + 1 : ℤ) = S k x := by omega
      have hfire : ∃ e ∈ L.entries, e.query x = e.trigger := by
        refine ⟨⟨mkQuery k c, true, true⟩, ?_, ?_⟩
        · simp only [L, entries, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨k, hkK, c, hc_lt, rfl⟩
        · simp only [mkQuery, decide_eq_true_eq]
          have : S k x = w₀ / (2 ^ k : ℤ) + ∑ i : ι, (w i / (2 ^ k : ℤ)) * bitInt (x i) := rfl
          linarith
      rw [DecisionList.eval_eq_evalList,
        DecisionList.evalList_eq_of_const_output (b := true) _ hfire, decide_eq_true hpos]
      intro e he
      simp only [L, entries, List.mem_flatMap, List.mem_map] at he
      obtain ⟨_, _, _, _, rfl⟩ := he
      rfl
    · have hnone : ∀ e ∈ L.entries, e.query x ≠ e.trigger := by
        intro e he
        simp only [L, entries, List.mem_flatMap, List.mem_map] at he
        obtain ⟨k, _, c, _, rfl⟩ := he
        simp only [mkQuery, ne_eq, decide_eq_true_eq]
        intro hzero
        have hSk : 1 ≤ S k x := by
          have : S k x = w₀ / (2 ^ k : ℤ) + ∑ i : ι, (w i / (2 ^ k : ℤ)) * bitInt (x i) := rfl
          omega
        exact hpos (hS_imp_pos k x hSk)
      rw [DecisionList.eval_eq_evalList, DecisionList.evalList_eq_default_of_not_firesAny hnone,
        decide_eq_false hpos]
  · simp [L, entries, DecisionList.size_eq_length, List.length_flatMap, List.map_const',
      List.sum_replicate, K, n]
  · have hmap : L.entries.map (·.output) = List.replicate L.entries.length true := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.length_map .., fun b hb => ?_⟩
      rw [List.mem_map] at hb
      obtain ⟨e, he, rfl⟩ := hb
      simp only [L, entries, List.mem_flatMap, List.mem_map] at he
      obtain ⟨_, _, _, _, rfl⟩ := he
      rfl
    rw [DecisionList.altDepth_eq, DecisionList.outputs_eq, hmap]
    cases hlen : L.entries.length with
    | zero => simp [L, DecisionList.countAlternations_singleton]
    | succ m =>
      rw [DecisionList.countAlternations_replicate_cons]
      simp [L, DecisionList.countAlternations_singleton]
  · intro e he
    simp only [L, entries, List.mem_flatMap, List.mem_map] at he
    obtain ⟨_, _, _, _, rfl⟩ := he
    rfl

/-- Explicit polynomial-size bound `ltfToEltfBound n` for converting any `LTF` on `n` bits
into an `OR ∘ ELTF`. -/
@[expose] def ltfToEltfBound (n : ℕ) : ℕ :=
  (Nat.log 2 ((n + 1) * (n + 1).factorial) + 1) * (n + 1)

theorem ltfToEltfBound_pos (n : ℕ) : 0 < ltfToEltfBound n := by
  unfold ltfToEltfBound
  positivity

/-- Every `LTF` on `ι → Bool` is computable by an all-true-trigger `ELDL_{1,1}` of size
`ltfToEltfBound (Fintype.card ι)` (which is `O(n^2 log n)`). -/
theorem isLTF_subset_eldl_one {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} (hf : IsLTF f) :
    ∃ L : DecisionList (ι → Bool),
      L.UsesClass IsELTF ∧ L.AllTriggersTrue ∧ L.Computes f ∧
      L.size = ltfToEltfBound (Fintype.card ι) ∧
      L.altDepth ≤ 1 ∧ L.default = false ∧
      ∀ e ∈ L.entries, e.output = true :=
  isBoundedLTF_subset_eldl_one (exists_muroga_weights hf)

/-! ### 3. Propositions 19 and 20 (`DL_k ⊆ LTF̂` and `DL ⊆ LDL̂₁`) -/

private def bitSign (b : Bool) : ℤ := if b then 1 else -1

/-- **Proposition 19**: Any `DL` of alternation depth `k` on `BitString n` is a bounded-weight
linear threshold function (`LTF̂`) with weight bound `2 * (2 * n + 1) ^ k`. -/
theorem dl_subset_boundedLTF {n : ℕ} (L : DecisionList (BitString n))
    (hDL : L.UsesClass IsSingleBit) :
    IsBoundedLTF (2 * (2 * n + 1) ^ L.altDepth) L.eval := by
  classical
  -- Work with the trimmed decision list `L.trim` and its `k = L.altDepth` layers.
  let k : ℕ := L.altDepth
  let B : ℕ := 2 * n + 1
  -- Deduplicate literals in each layer: for each layer `r < k`, collect the set of `(i, a)`
  -- pairs queried in layer `r`. There are at most `2 * n` such pairs!
  let layerLits (r : Fin L.layers.length) : Finset (Fin n × Bool) :=
    Finset.univ.filter (fun p : Fin n × Bool =>
      ∃ e ∈ (L.layers.get r).2, e.query = (fun x => x p.1) ∧ e.trigger = p.2)
  have hcard_lits : ∀ r : Fin L.layers.length, (layerLits r).card ≤ 2 * n := by
    intro r
    calc (layerLits r).card
        ≤ Fintype.card (Fin n × Bool) := Finset.card_le_univ _
      _ = 2 * n := by simp [Fintype.card_prod, mul_comm]
  -- Define linear expression for each layer `r`: `S_r(x) = ∑_{(i,a) ∈ layerLits r} [x_i = a]`.
  let litVal (p : Fin n × Bool) (x : BitString n) : ℤ :=
    if p.2 then bitInt (x p.1) else 1 - bitInt (x p.1)
  have hlit_eq : ∀ p x, litVal p x = if x p.1 = p.2 then 1 else 0 := by
    intro ⟨i, a⟩ x
    cases a <;> cases hx : x i <;> simp [litVal, hx]
  let layerSum (r : Fin L.layers.length) (x : BitString n) : ℤ :=
    ∑ p ∈ layerLits r, litVal p x
  have hlayerSum_nonneg : ∀ r x, 0 ≤ layerSum r x := fun r x =>
    Finset.sum_nonneg fun p _ => by rw [hlit_eq]; split_ifs <;> decide
  have hlayerSum_le : ∀ r x, layerSum r x ≤ (2 * n : ℤ) := by
    intro r x
    calc layerSum r x
        ≤ ∑ _p ∈ layerLits r, (1 : ℤ) :=
          Finset.sum_le_sum fun p _ => by rw [hlit_eq]; split_ifs <;> decide
      _ = ((layerLits r).card : ℤ) := by simp
      _ ≤ (2 * n : ℤ) := by exact_mod_cast hcard_lits r
  have hlayer_fires_iff : ∀ (r : Fin L.layers.length) (x : BitString n),
      (∃ e ∈ (L.layers.get r).2, e.query x = e.trigger) ↔ 1 ≤ layerSum r x := by
    intro r x
    constructor
    · rintro ⟨e, he, hfire⟩
      have hsb : IsSingleBit e.query :=
        L.layers_mem_usesClass hDL (List.get_mem _ r) e he
      obtain ⟨i, hi⟩ := hsb
      have hmem : (i, e.trigger) ∈ layerLits r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hi, rfl⟩
      have h1 : litVal (i, e.trigger) x = 1 := by
        rw [hlit_eq]
        have hx : x i = e.trigger := (congrFun hi x).symm.trans hfire
        simp [hx]
      calc (1 : ℤ) = litVal (i, e.trigger) x := h1.symm
        _ ≤ ∑ p ∈ layerLits r, litVal p x :=
          Finset.single_le_sum (f := fun p => litVal p x)
            (fun p _ => by rw [hlit_eq]; split_ifs <;> decide) hmem
    · intro hge
      by_contra hnone
      push Not at hnone
      have hzero : layerSum r x = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨e, he, hq, ht⟩ := (Finset.mem_filter.mp hp).2
        rw [hlit_eq]
        have hne : x p.1 ≠ p.2 := by
          intro hxp
          apply hnone e he
          rw [hq, ht]
          exact hxp
        simp [hne]
      omega
  -- Weights for the combined LTF:
  -- `W(x) = bitSign L.default + ∑ r, bitSign (layer r).1 * 2 * B^(k - 1 - r) * layerSum r x`.
  let coeff (r : Fin L.layers.length) : ℤ :=
    bitSign (L.layers.get r).1 * (2 * (B : ℤ) ^ (L.layers.length - 1 - r.1))
  let falseCard (r : Fin L.layers.length) : ℕ :=
    ((layerLits r).filter (fun p => p.2 = false)).card
  let w₀ : ℤ := bitSign L.default +
    ∑ r : Fin L.layers.length, coeff r * (falseCard r : ℤ)
  let w : Fin n → ℤ := fun i =>
    ∑ r : Fin L.layers.length, coeff r *
      ((if (i, true) ∈ layerLits r then (1 : ℤ) else 0) -
       (if (i, false) ∈ layerLits r then (1 : ℤ) else 0))
  have hW_eq : ∀ x : BitString n,
      w₀ + ∑ i : Fin n, w i * bitInt (x i) =
      bitSign L.default + ∑ r : Fin L.layers.length, coeff r * layerSum r x := by
    intro x
    have hlayer_expand : ∀ r : Fin L.layers.length,
        layerSum r x =
        (falseCard r : ℤ) +
        ∑ i : Fin n, ((if (i, true) ∈ layerLits r then (1 : ℤ) else 0) -
          (if (i, false) ∈ layerLits r then (1 : ℤ) else 0)) * bitInt (x i) := by
      intro r
      unfold layerSum
      have hsplit : ∑ p ∈ layerLits r, litVal p x =
          ∑ p : Fin n × Bool, if p ∈ layerLits r then litVal p x else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsplit, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, litVal, ↓reduceIte, Bool.false_eq_true]
      have hfalse_card : ∑ i : Fin n, (if (i, false) ∈ layerLits r then (1 : ℤ) else 0) =
          (falseCard r : ℤ) := by
        have h1 : falseCard r =
            (Finset.univ.filter (fun i : Fin n => (i, false) ∈ layerLits r)).card := by
          dsimp only [falseCard]
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_univ _, by rw [← hp.2]; exact hp.1⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact ⟨(i, false), Finset.mem_filter.mpr ⟨hi.2, rfl⟩, rfl⟩
        rw [h1]
        simp [Finset.sum_boole]
      rw [← hfalse_card, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    dsimp only [w₀, w]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hlayer_expand r, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  -- Bound weights `|w₀|` and `|w i|` by `2 * B ^ k`.
  have hB_ge : (1 : ℤ) ≤ B := by dsimp [B]; omega
  have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, (2 : ℤ) * (B : ℤ) ^ j) * (2 * n : ℤ) ≤
      2 * (B : ℤ) ^ m - 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, pow_succ]
      have hBdef : (B : ℤ) = (2 * n : ℤ) + 1 := by
        simp only [B, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hBm : (0 : ℤ) ≤ (B : ℤ) ^ m := pow_nonneg (by omega) m
      nlinarith
  have hsum_coeff : ∑ r : Fin L.layers.length, |coeff r| * (2 * n : ℤ) ≤
      2 * (B : ℤ) ^ k - 2 := by
    have habs : ∀ r : Fin L.layers.length,
        |coeff r| = 2 * (B : ℤ) ^ (L.layers.length - 1 - r.1) := by
      intro r
      dsimp only [coeff]
      rw [abs_mul]
      have hs : |bitSign (L.layers.get r).1| = 1 := by cases (L.layers.get r).1 <;> decide
      rw [hs, one_mul, abs_of_nonneg (by positivity)]
    simp_rw [habs, ← Finset.sum_mul]
    have hbij : ∑ r : Fin L.layers.length, (2 : ℤ) * (B : ℤ) ^ (L.layers.length - 1 - r.1) =
        ∑ j ∈ Finset.range L.layers.length, (2 : ℤ) * (B : ℤ) ^ j := by
      refine Finset.sum_bij (fun r _ => L.layers.length - 1 - r.1) ?_ ?_ ?_ ?_
      · intro r _; rw [Finset.mem_range]; omega
      · intro r₁ _ r₂ _ heq; ext; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨⟨L.layers.length - 1 - j, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro r _; rfl
    rw [hbij, L.layers_length]
    exact hgeom k
  have hw₀_bdd : |w₀| ≤ ((2 * (2 * n + 1) ^ L.altDepth : ℕ) : ℤ) := by
    have h1 : |w₀| ≤ |bitSign L.default| +
        ∑ r : Fin L.layers.length, |coeff r * (falseCard r : ℤ)| := by
      have ha : |bitSign L.default + ∑ r : Fin L.layers.length, coeff r * (falseCard r : ℤ)| ≤
          |bitSign L.default| + |∑ r : Fin L.layers.length, coeff r * (falseCard r : ℤ)| :=
        abs_add_le _ _
      have hb : |∑ r : Fin L.layers.length, coeff r * (falseCard r : ℤ)| ≤
          ∑ r : Fin L.layers.length, |coeff r * (falseCard r : ℤ)| :=
        Finset.abs_sum_le_sum_abs (fun r : Fin L.layers.length => coeff r * (falseCard r : ℤ))
          Finset.univ
      exact ha.trans (add_le_add (le_refl _) hb)
    have hsd : |bitSign L.default| = 1 := by cases L.default <;> decide
    have h2 : ∑ r : Fin L.layers.length, |coeff r * (falseCard r : ℤ)| ≤
        ∑ r : Fin L.layers.length, |coeff r| * (2 * n : ℤ) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [abs_mul, abs_of_nonneg (a := (falseCard r : ℤ)) (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hle : falseCard r ≤ 2 * n :=
        (Finset.card_filter_le _ _).trans (hcard_lits r)
      exact_mod_cast hle
    have hk_eq : ((2 * (2 * n + 1) ^ L.altDepth : ℕ) : ℤ) = 2 * (B : ℤ) ^ k := by
      simp [B, k]
    rw [hk_eq]
    calc |w₀|
        ≤ |bitSign L.default| + ∑ r : Fin L.layers.length, |coeff r * (falseCard r : ℤ)| := h1
      _ ≤ 1 + ∑ r : Fin L.layers.length, |coeff r| * (2 * n : ℤ) := by
          rw [hsd]; exact add_le_add (le_refl 1) h2
      _ ≤ 1 + (2 * (B : ℤ) ^ k - 2) := add_le_add (le_refl 1) hsum_coeff
      _ ≤ 2 * (B : ℤ) ^ k := by omega
  have hw_bdd : ∀ i : Fin n, |w i| ≤ ((2 * (2 * n + 1) ^ L.altDepth : ℕ) : ℤ) := by
    intro i
    have h1 : |w i| ≤ ∑ r : Fin L.layers.length, |coeff r| := by
      have ha : |w i| ≤ ∑ r : Fin L.layers.length,
          |coeff r * ((if (i, true) ∈ layerLits r then (1 : ℤ) else 0) -
            (if (i, false) ∈ layerLits r then (1 : ℤ) else 0))| :=
        Finset.abs_sum_le_sum_abs
          (fun r : Fin L.layers.length => coeff r *
            ((if (i, true) ∈ layerLits r then (1 : ℤ) else 0) -
             (if (i, false) ∈ layerLits r then (1 : ℤ) else 0)))
          Finset.univ
      refine ha.trans (Finset.sum_le_sum fun r _ => ?_)
      rw [abs_mul]
      have hdiff : |(if (i, true) ∈ layerLits r then (1 : ℤ) else 0) -
          (if (i, false) ∈ layerLits r then (1 : ℤ) else 0)| ≤ 1 := by
        split_ifs <;> decide
      nlinarith [abs_nonneg (coeff r)]
    have h2 : ∑ r : Fin L.layers.length, |coeff r| ≤ 2 * (B : ℤ) ^ k := by
      by_cases hn0 : n = 0
      · exact Fin.elim0 (hn0 ▸ i)
      · have hn1 : (1 : ℤ) ≤ 2 * n := by omega
        have hle : ∑ r : Fin L.layers.length, |coeff r| ≤
            ∑ r : Fin L.layers.length, |coeff r| * (2 * n : ℤ) :=
          Finset.sum_le_sum fun r _ => le_mul_of_one_le_right (abs_nonneg _) hn1
        calc ∑ r : Fin L.layers.length, |coeff r|
            ≤ ∑ r : Fin L.layers.length, |coeff r| * (2 * n : ℤ) := hle
          _ ≤ 2 * (B : ℤ) ^ k - 2 := hsum_coeff
          _ ≤ 2 * (B : ℤ) ^ k := by omega
    have hk_eq : ((2 * (2 * n + 1) ^ L.altDepth : ℕ) : ℤ) = 2 * (B : ℤ) ^ k := by
      simp [B, k]
    rw [hk_eq]
    exact h1.trans h2
  -- Verify semantic equality `L.eval x = sgnInt (w₀ + ∑ i, w i * bitInt (x i))`.
  refine ⟨w₀, w, hw₀_bdd, hw_bdd, fun x => ?_⟩
  rw [hW_eq x, ← L.trim_eval x]
  -- Evaluate `L.trim` by scanning `L.layers`.
  have heval_layers : ∀ (ls : List (Bool × List (DecisionListEntry (BitString n)))),
      (∀ p ∈ ls, ∀ e ∈ p.2, e.output = p.1) →
      DecisionList.evalList (ls.map Prod.snd).flatten L.default x =
      match ls.find? (fun p => p.2.any fun e => decide (e.query x = e.trigger)) with
      | none => L.default
      | some p => p.1 := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.flatten_cons, DecisionList.evalList_append, List.find?_cons]
      by_cases hfire : ∃ e ∈ p.2, e.query x = e.trigger
      · have hany : (p.2.any fun e => decide (e.query x = e.trigger)) = true := by
          rw [List.any_eq_true]
          obtain ⟨e, he, hf⟩ := hfire
          exact ⟨e, he, decide_eq_true hf⟩
        rw [hany]
        exact DecisionList.evalList_eq_of_const_output (hls p List.mem_cons_self) hfire
      · have hany : (p.2.any fun e => decide (e.query x = e.trigger)) = false := by
          rw [List.any_eq_false]
          intro e he
          simp only [decide_eq_true_eq]
          exact fun hf => hfire ⟨e, he, hf⟩
        rw [hany]
        rw [DecisionList.evalList_eq_default_of_not_firesAny]
        · exact ih fun q hq => hls q (List.mem_cons_of_mem p hq)
        · intro e he hf
          exact hfire ⟨e, he, hf⟩
  have htrim_eval : L.trim.eval x =
      match L.layers.find? (fun p => p.2.any fun e => decide (e.query x = e.trigger)) with
      | none => L.default
      | some p => p.1 := by
    change DecisionList.evalList L.trim.entries L.default x = _
    rw [← DecisionList.groupLayers_flatten L.trim.entries]
    exact heval_layers L.layers (fun p hp => (L.layers_mem_nonempty hp).2)
  rw [htrim_eval]
  cases hfind : L.layers.find? (fun p => p.2.any fun e => decide (e.query x = e.trigger)) with
  | none =>
    have hall0 : ∀ r : Fin L.layers.length, layerSum r x = 0 := by
      intro r
      have hnot : (L.layers.get r).2.any (fun e => decide (e.query x = e.trigger)) = false := by
        have := List.find?_eq_none.mp hfind (L.layers.get r) (List.get_mem _ r)
        simpa using this
      have hnf : ¬ ∃ e ∈ (L.layers.get r).2, e.query x = e.trigger := by
        rintro ⟨e, he, hf⟩
        have := List.any_eq_false.mp hnot e he
        exact this (decide_eq_true hf)
      have hle0 : layerSum r x ≤ 0 := by
        by_contra h
        exact hnf ((hlayer_fires_iff r x).mpr (by omega))
      linarith [hlayerSum_nonneg r x]
    have hsum0 : ∑ r : Fin L.layers.length, coeff r * layerSum r x = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hall0 r, mul_zero]
    rw [hsum0, add_zero]
    cases L.default <;> rfl
  | some p =>
    obtain ⟨hp_any, r_nat, hr_lt, hr_eq, hr_prev⟩ := List.find?_eq_some_iff_getElem.mp hfind
    let r0 : Fin L.layers.length := ⟨r_nat, hr_lt⟩
    have hr0_eq : L.layers.get r0 = p := by simpa [r0] using hr_eq
    have hr0_ge : 1 ≤ layerSum r0 x := by
      rw [← hlayer_fires_iff]
      rw [hr0_eq]
      obtain ⟨e, he, hf⟩ := List.any_eq_true.mp hp_any
      exact ⟨e, he, of_decide_eq_true hf⟩
    have hprev0 : ∀ r : Fin L.layers.length, r.1 < r0.1 → layerSum r x = 0 := by
      intro r hlt
      have hnot := hr_prev r.1 hlt
      have hnf : ¬ ∃ e ∈ (L.layers.get r).2, e.query x = e.trigger := by
        rintro ⟨e, he, hf⟩
        have htrue : (L.layers.get r).2.any (fun e => decide (e.query x = e.trigger)) = true :=
          List.any_eq_true.mpr ⟨e, he, decide_eq_true hf⟩
        simp only [List.get_eq_getElem] at htrue
        rw [htrue] at hnot
        simp at hnot
      have hle0 : layerSum r x ≤ 0 := by
        by_contra h
        exact hnf ((hlayer_fires_iff r x).mpr (by omega))
      linarith [hlayerSum_nonneg r x]
    -- Bound tail `|bitSign L.default + ∑ r > r0, coeff r * layerSum r x| < 2 * B ^ m`.
    let m : ℕ := L.layers.length - 1 - r0.1
    have htail : |bitSign L.default +
        ∑ r ∈ Finset.univ.filter (fun r : Fin L.layers.length => r0.1 < r.1),
          coeff r * layerSum r x| ≤ 2 * (B : ℤ) ^ m - 1 := by
      let S_gt := Finset.univ.filter (fun r : Fin L.layers.length => r0.1 < r.1)
      have h1 : |bitSign L.default + ∑ r ∈ S_gt, coeff r * layerSum r x| ≤
          |bitSign L.default| + ∑ r ∈ S_gt, |coeff r * layerSum r x| := by
        have ha := abs_add_le (bitSign L.default) (∑ r ∈ S_gt, coeff r * layerSum r x)
        have hb := Finset.abs_sum_le_sum_abs (fun r : Fin L.layers.length => coeff r * layerSum r x)
          S_gt
        exact ha.trans (add_le_add (le_refl _) hb)
      have hsd : |bitSign L.default| = 1 := by cases L.default <;> decide
      have h2 : ∑ r ∈ S_gt, |coeff r * layerSum r x| ≤
          (∑ j ∈ Finset.range m, (2 : ℤ) * (B : ℤ) ^ j) * (2 * n : ℤ) := by
        calc ∑ r ∈ S_gt, |coeff r * layerSum r x|
            ≤ ∑ r ∈ S_gt, (2 : ℤ) * (B : ℤ) ^ (L.layers.length - 1 - r.1) * (2 * n : ℤ) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul, abs_of_nonneg (hlayerSum_nonneg r x)]
              have hcabs : |coeff r| = 2 * (B : ℤ) ^ (L.layers.length - 1 - r.1) := by
                dsimp only [coeff]
                rw [abs_mul]
                have hs : |bitSign (L.layers.get r).1| = 1 := by
                  cases (L.layers.get r).1 <;> decide
                rw [hs, one_mul, abs_of_nonneg (by positivity)]
              rw [hcabs]
              exact mul_le_mul_of_nonneg_left (hlayerSum_le r x) (by positivity)
          _ = (∑ r ∈ S_gt, (2 : ℤ) * (B : ℤ) ^ (L.layers.length - 1 - r.1)) * (2 * n : ℤ) := by
              rw [Finset.sum_mul]
          _ = (∑ j ∈ Finset.range m, (2 : ℤ) * (B : ℤ) ^ j) * (2 * n : ℤ) := by
              congr 1
              refine Finset.sum_bij (fun r _ => L.layers.length - 1 - r.1) ?_ ?_ ?_ ?_
              · intro r hr
                rw [Finset.mem_filter] at hr
                rw [Finset.mem_range]; dsimp [m]; omega
              · intro r₁ _ r₂ _ heq; ext; omega
              · intro j hj
                rw [Finset.mem_range] at hj
                refine ⟨⟨L.layers.length - 1 - j, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [m] at hj ⊢; omega⟩,
                  by dsimp only; omega⟩
              · intro r _; rfl
      calc |bitSign L.default + ∑ r ∈ S_gt, coeff r * layerSum r x|
          ≤ |bitSign L.default| + ∑ r ∈ S_gt, |coeff r * layerSum r x| := h1
        _ ≤ 1 + (∑ j ∈ Finset.range m, (2 : ℤ) * (B : ℤ) ^ j) * (2 * n : ℤ) := by
            rw [hsd]; exact add_le_add (le_refl 1) h2
        _ ≤ 1 + (2 * (B : ℤ) ^ m - 2) := add_le_add (le_refl 1) (hgeom m)
        _ = 2 * (B : ℤ) ^ m - 1 := by omega
    have hsplit_sum : ∑ r : Fin L.layers.length, coeff r * layerSum r x =
        coeff r0 * layerSum r0 x +
        ∑ r ∈ Finset.univ.filter (fun r : Fin L.layers.length => r0.1 < r.1),
          coeff r * layerSum r x := by
      have hpart : (Finset.univ : Finset (Fin L.layers.length)) =
          insert r0 (Finset.univ.filter (fun r : Fin L.layers.length => r0.1 < r.1)) ∪
          Finset.univ.filter (fun r : Fin L.layers.length => r.1 < r0.1) := by
        ext r
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy r.1 r0.1 with h | h | h
        · exact Or.inr h
        · exact Or.inl (Or.inl (Fin.ext h))
        · exact Or.inl (Or.inr h)
      have hdisj : Disjoint
          (insert r0 (Finset.univ.filter (fun r : Fin L.layers.length => r0.1 < r.1)))
          (Finset.univ.filter (fun r : Fin L.layers.length => r.1 < r0.1)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        rcases hr1 with rfl | hgt <;> omega
      have hnotmem : r0 ∉ Finset.univ.filter (fun r : Fin L.layers.length => r0.1 < r.1) := by
        simp
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_insert hnotmem]
      have hpre_zero : ∑ r ∈ Finset.univ.filter (fun r : Fin L.layers.length => r.1 < r0.1),
          coeff r * layerSum r x = 0 :=
        Finset.sum_eq_zero fun r hr => by
          rw [hprev0 r (Finset.mem_filter.mp hr).2, mul_zero]
      rw [hpre_zero, add_zero]
    rw [hsplit_sum]
    have hrearr : bitSign L.default +
        (coeff r0 * layerSum r0 x +
          ∑ r ∈ Finset.univ.filter (fun r : Fin L.layers.length => r0.1 < r.1),
            coeff r * layerSum r x) =
        coeff r0 * layerSum r0 x +
        (bitSign L.default +
          ∑ r ∈ Finset.univ.filter (fun r : Fin L.layers.length => r0.1 < r.1),
            coeff r * layerSum r x) := by ring
    rw [hrearr]
    have hlead_mag : 2 * (B : ℤ) ^ m ≤ (2 * (B : ℤ) ^ m) * layerSum r0 x := by
      nlinarith [pow_nonneg (show (0 : ℤ) ≤ B by omega) m]
    have habs_tail := abs_le.mp htail
    have hcoeff_r0 : coeff r0 = bitSign p.1 * (2 * (B : ℤ) ^ m) := by
      dsimp only [coeff, m]
      rw [hr0_eq]
    dsimp only
    rw [hcoeff_r0, sgnInt_def]
    cases hp1 : p.1
    · rw [eq_comm]
      simp only [bitSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
        decide_eq_false_iff_not]
      dsimp only [bitSign] at habs_tail
      linarith
    · rw [eq_comm]
      simp only [bitSign, ↓reduceIte, one_mul, decide_eq_true_eq]
      dsimp only [bitSign] at habs_tail
      linarith

/-- **Proposition 20**: Every `DL` of size `s` on `BitString n` is computable by a depth-1
bounded-weight `LDL` (`LDL̂₁`) of size at most `s + 1` and weight bound `s + 1`. -/
theorem dl_subset_boundedLDL_one {n : ℕ} (L : DecisionList (BitString n))
    (hDL : L.UsesClass IsSingleBit) :
    ∃ L' : DecisionList (BitString n),
      L'.UsesClass (IsBoundedLTF (L.size + 1)) ∧ L'.AllTriggersTrue ∧
      L'.Computes L.eval ∧ L'.size ≤ L.size + 1 ∧ L'.altDepth ≤ 1 := by
  classical
  -- Helper: any conjunction of `m ≤ L.size` literals (each `x i = b`) is in `IsBoundedLTF (m + 1)`.
  have conj_ltf : ∀ (lits : List (Fin n × Bool)),
      IsBoundedLTF (lits.length + 1)
        (fun x : BitString n => decide (∀ p ∈ lits, x p.1 = p.2)) := by
    intro lits
    let posCount (i : Fin n) : ℕ := (lits.filter fun p => decide (p.1 = i ∧ p.2 = true)).length
    let negCount (i : Fin n) : ℕ := (lits.filter fun p => decide (p.1 = i ∧ p.2 = false)).length
    let totTrue : ℕ := (lits.filter fun p => decide (p.2 = true)).length
    let w₀ : ℤ := 1 - (totTrue : ℤ)
    let w : Fin n → ℤ := fun i => (posCount i : ℤ) - (negCount i : ℤ)
    have hsum_eq : ∀ x : BitString n,
        w₀ + ∑ i : Fin n, w i * bitInt (x i) =
        1 - ((lits.filter fun p => decide (x p.1 ≠ p.2)).length : ℤ) := by
      intro x
      have hlist : ∀ (ls : List (Fin n × Bool)),
          (∑ i : Fin n, (((ls.filter fun p => decide (p.1 = i ∧ p.2 = true)).length : ℤ) -
            ((ls.filter fun p => decide (p.1 = i ∧ p.2 = false)).length : ℤ)) * bitInt (x i)) =
          ((ls.filter fun p => decide (p.2 = true)).length : ℤ) -
          ((ls.filter fun p => decide (x p.1 ≠ p.2)).length : ℤ) := by
        intro ls
        induction ls with
        | nil => simp
        | cons p ps ih =>
          rcases p with ⟨j, b⟩
          simp only [List.filter_cons]
          have hstep : ∀ i : Fin n,
              (((if decide (j = i ∧ b = true) then
                    (j, b) :: ps.filter (fun p => decide (p.1 = i ∧ p.2 = true))
                  else ps.filter (fun p => decide (p.1 = i ∧ p.2 = true))).length : ℤ) -
               ((if decide (j = i ∧ b = false) then
                    (j, b) :: ps.filter (fun p => decide (p.1 = i ∧ p.2 = false))
                  else ps.filter (fun p => decide (p.1 = i ∧ p.2 = false))).length : ℤ)) *
                bitInt (x i) =
              (((ps.filter fun p => decide (p.1 = i ∧ p.2 = true)).length : ℤ) -
               ((ps.filter fun p => decide (p.1 = i ∧ p.2 = false)).length : ℤ)) * bitInt (x i) +
              (if i = j then (if b then bitInt (x j) else -bitInt (x j)) else 0) := by
            intro i
            by_cases hij : i = j
            · subst hij
              cases b <;> simp <;> ring
            · have hji : j ≠ i := Ne.symm hij
              simp [hij, hji]
          simp_rw [hstep, Finset.sum_add_distrib, ih, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          cases b <;> cases hxj : x j <;> simp [bitInt_eq_ite] <;> ring
      dsimp only [w₀, w, posCount, negCount, totTrue]
      linarith [hlist lits]
    refine ⟨w₀, w, ?_, ?_, fun x => ?_⟩
    · have hle : totTrue ≤ lits.length := List.length_filter_le _ _
      rw [abs_le]
      dsimp only [w₀]
      omega
    · intro i
      have h1 : posCount i ≤ lits.length := List.length_filter_le _ _
      have h2 : negCount i ≤ lits.length := List.length_filter_le _ _
      rw [abs_le]
      dsimp only [w]
      omega
    · dsimp only
      rw [hsum_eq x, sgnInt_def]
      by_cases hall : ∀ p ∈ lits, x p.1 = p.2
      · have hfilt : (lits.filter fun p => decide (x p.1 ≠ p.2)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          simp [hall p hp]
        rw [hfilt, List.length_nil, Nat.cast_zero, sub_zero, decide_eq_true hall,
          decide_eq_true (by decide)]
      · have hne : (lits.filter fun p => decide (x p.1 ≠ p.2)) ≠ [] := by
          intro hempty
          apply hall
          intro p hp
          have := List.filter_eq_nil_iff.mp hempty p hp
          simpa using this
        have hpos : 0 < (lits.filter fun p => decide (x p.1 ≠ p.2)).length :=
          List.length_pos_of_ne_nil hne
        rw [decide_eq_false hall, decide_eq_false (by omega)]
  -- Extract `(var, trigger)` for each entry of `L`.
  have hvar : ∀ i : Fin L.entries.length,
      ∃ j : Fin n, (L.entries.get i).query = fun x => x j :=
    fun i => hDL _ (List.get_mem _ i)
  choose varIdx hvarIdx using hvar
  -- For each index `i` with output `true`, build the conjunction:
  -- `(∀ j < i, x (varIdx j) ≠ trigger j) ∧ x (varIdx i) = trigger i`.
  let prefixLits (k : ℕ) (hk : k ≤ L.entries.length) : List (Fin n × Bool) :=
    (List.finRange k).map fun j =>
      let jf : Fin L.entries.length := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      (varIdx jf, !(L.entries.get jf).trigger)
  let entryConjs : List (DecisionListEntry (BitString n)) :=
    (List.finRange L.entries.length).filterMap fun i =>
      if (L.entries.get i).output = true then
        let lits := (varIdx i, (L.entries.get i).trigger) :: prefixLits i.1 (le_of_lt i.2)
        some ⟨fun x => decide (∀ p ∈ lits, x p.1 = p.2), true, true⟩
      else none
  let defaultConjs : List (DecisionListEntry (BitString n)) :=
    if L.default = true then
      let lits := prefixLits L.entries.length (le_refl _)
      [⟨fun x => decide (∀ p ∈ lits, x p.1 = p.2), true, true⟩]
    else []
  let L' : DecisionList (BitString n) := ⟨entryConjs ++ defaultConjs, false⟩
  have hpref_iff : ∀ (k : ℕ) (hk : k ≤ L.entries.length) (x : BitString n),
      (∀ p ∈ prefixLits k hk, x p.1 = p.2) ↔
      ∀ j : Fin L.entries.length, j.1 < k →
        (L.entries.get j).query x ≠ (L.entries.get j).trigger := by
    intro k hk x
    constructor
    · intro h j hj
      have hmem : (varIdx j, !(L.entries.get j).trigger) ∈ prefixLits k hk := by
        simp only [prefixLits, List.mem_map]
        exact ⟨⟨j.1, hj⟩, List.mem_finRange _, rfl⟩
      have heq := h _ hmem
      rw [hvarIdx j]
      cases htr : (L.entries.get j).trigger <;> rw [htr] at heq <;> simp_all
    · intro h p hp
      simp only [prefixLits, List.mem_map] at hp
      obtain ⟨j, _, rfl⟩ := hp
      let jf : Fin L.entries.length := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      have hj := h jf j.2
      rw [hvarIdx jf] at hj
      dsimp only at hj
      cases htr : (L.entries.get jf).trigger <;>
        cases hx : x (varIdx jf) <;>
        rw [htr, hx] at hj <;> simp_all
  have hout_true : ∀ e ∈ L'.entries, e.output = true := by
    intro e he
    simp only [L', List.mem_append] at he
    rcases he with he | he
    · simp only [entryConjs, List.mem_filterMap] at he
      obtain ⟨i, _, hi⟩ := he
      split_ifs at hi
      simp only [Option.some.injEq] at hi
      rw [← hi]
    · dsimp only [defaultConjs] at he
      split_ifs at he
      · simp only [List.mem_singleton] at he
        rw [he]
      · simp at he
  refine ⟨L', ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [L', List.mem_append] at he
    rcases he with he | he
    · simp only [entryConjs, List.mem_filterMap] at he
      obtain ⟨i, _, hi⟩ := he
      split_ifs at hi with hout
      simp only [Option.some.injEq] at hi
      subst hi
      have hlen :
          ((varIdx i, (L.entries.get i).trigger) :: prefixLits i.1 (le_of_lt i.2)).length + 1 ≤
          L.size + 1 := by
        simp only [List.length_cons, prefixLits, List.length_map, List.length_finRange,
          DecisionList.size_eq_length]
        omega
      exact (conj_ltf _).mono hlen
    · dsimp only [defaultConjs] at he
      split_ifs at he with hdef
      · simp only [List.mem_singleton] at he
        subst he
        have hlen : (prefixLits L.entries.length (le_refl _)).length + 1 ≤ L.size + 1 := by
          simp [prefixLits, DecisionList.size_eq_length]
        exact (conj_ltf _).mono hlen
      · simp at he
  · intro e he
    simp only [L', List.mem_append] at he
    rcases he with he | he
    · simp only [entryConjs, List.mem_filterMap] at he
      obtain ⟨i, _, hi⟩ := he
      split_ifs at hi
      simp only [Option.some.injEq] at hi
      rw [← hi]
    · dsimp only [defaultConjs] at he
      split_ifs at he
      · simp only [List.mem_singleton] at he
        rw [he]
      · simp at he
  · intro x
    by_cases hLx : L.eval x = true
    · have hfire : ∃ e ∈ L'.entries, e.query x = e.trigger := by
        rcases L.exists_coversAt_or_default x with ⟨i, hcov⟩ | ⟨hnone, hdef⟩
        · have hout : (L.entries.get i).output = true := by
            rw [← L.eval_eq_output_of_coversAt hcov, hLx]
          let lits := (varIdx i, (L.entries.get i).trigger) :: prefixLits i.1 (le_of_lt i.2)
          refine ⟨⟨fun y => decide (∀ p ∈ lits, y p.1 = p.2), true, true⟩, ?_, ?_⟩
          · apply List.mem_append_left
            simp only [entryConjs, List.mem_filterMap]
            refine ⟨i, List.mem_finRange i, ?_⟩
            simp only [hout, ↓reduceIte, lits]
          · simp only [decide_eq_true_eq]
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · rw [← show (L.entries.get i).query x = x (varIdx i) from congrFun (hvarIdx i) x]
              exact hcov.1
            · exact (hpref_iff i.1 (le_of_lt i.2) x).mpr hcov.2 p hp
        · have hdef_true : L.default = true := hdef.symm.trans hLx
          let lits := prefixLits L.entries.length (le_refl _)
          refine ⟨⟨fun y => decide (∀ p ∈ lits, y p.1 = p.2), true, true⟩, ?_, ?_⟩
          · apply List.mem_append_right
            simp [defaultConjs, hdef_true, lits]
          · simp only [decide_eq_true_eq]
            exact (hpref_iff L.entries.length (le_refl _) x).mpr
              (fun j _ => hnone _ (List.get_mem _ j))
      rw [DecisionList.eval_eq_evalList,
        DecisionList.evalList_eq_of_const_output hout_true hfire, hLx]
    · have hnone : ∀ e ∈ L'.entries, e.query x ≠ e.trigger := by
        intro e he htrig
        simp only [L', List.mem_append] at he
        rcases he with he | he
        · simp only [entryConjs, List.mem_filterMap] at he
          obtain ⟨i, _, hi⟩ := he
          split_ifs at hi with hout
          simp only [Option.some.injEq] at hi
          subst hi
          simp only [decide_eq_true_eq] at htrig
          have hcov : L.CoversAt i x := by
            refine ⟨?_, (hpref_iff i.1 (le_of_lt i.2) x).mp
              (fun p hp => htrig p (List.mem_cons_of_mem _ hp))⟩
            rw [hvarIdx i]
            exact htrig _ List.mem_cons_self
          exact hLx ((L.eval_eq_output_of_coversAt hcov).trans hout)
        · dsimp only [defaultConjs] at he
          split_ifs at he with hdef
          · simp only [List.mem_singleton] at he
            subst he
            simp only [decide_eq_true_eq] at htrig
            have hall := (hpref_iff L.entries.length (le_refl _) x).mp htrig
            have hne_all : ∀ e' ∈ L.entries, e'.query x ≠ e'.trigger := by
              intro e' he'
              obtain ⟨j, hj⟩ := List.mem_iff_get.mp he'
              rw [← hj]
              exact hall j j.2
            have hev : L.eval x = L.default :=
              DecisionList.evalList_eq_default_of_not_firesAny hne_all
            exact hLx (hev.trans hdef)
          · simp at he
      rw [DecisionList.eval_eq_evalList, DecisionList.evalList_eq_default_of_not_firesAny hnone]
      simpa [L'] using (Bool.eq_false_iff.mpr hLx).symm
  · have h1 : entryConjs.length ≤ L.entries.length :=
      (List.length_filterMap_le _ _).trans (by simp)
    have h2 : defaultConjs.length ≤ 1 := by dsimp only [defaultConjs]; split_ifs <;> simp
    simp only [L', DecisionList.size_eq_length, List.length_append]
    omega
  · have hmap : L'.entries.map (·.output) = List.replicate L'.entries.length true := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.length_map .., fun b hb => ?_⟩
      rw [List.mem_map] at hb
      obtain ⟨e, he, rfl⟩ := hb
      exact hout_true e he
    rw [DecisionList.altDepth_eq, DecisionList.outputs_eq, hmap]
    cases hlen : L'.entries.length with
    | zero => simp [L', DecisionList.countAlternations_singleton]
    | succ m =>
      rw [DecisionList.countAlternations_replicate_cons]
      simp [L', DecisionList.countAlternations_singleton]


end Papers.lipics_icalp_2026_148
