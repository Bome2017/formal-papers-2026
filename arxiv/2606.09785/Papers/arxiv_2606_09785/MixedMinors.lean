module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Minors, `J_K`-Grid Sparsity (Marcus–Tardos), and Distinct-Row Bounds

This helper module proves the elementary matrix-combinatorics engine used in
`Papers.«arxiv-2606.09785».TwinWidthLinear` to establish linear neighborhood complexity for
bounded twin-width graphs unconditionally under standard Lean axioms:

1. **Row-count bound from mixed adjacent column pairs (`card_rows_le_two_pow_mixedPairs`)**:
   any Boolean matrix with `s` mixed adjacent column pairs has at most `2 ^ (s + 1)` distinct rows.
2. **Marcus–Tardos `J_K`-grid sparsity (`card_true_le_of_not_hasGridTrue`)**:
   any `p × q` Boolean matrix avoiding a `K × K` grid of `true` entries contains at most
   `mtConst K * (p + q)` `true` entries.
3. **Linear distinct rows for mixed-minor-free matrices
   (`card_le_of_injective_rows_not_hasMixedMinor`)**:
   any `N × m` Boolean matrix (`m ≥ 1`) with pairwise distinct rows and no `k`-mixed minor
   (`k ≥ 1`) satisfies `N ≤ 2 * rowBlockConst k * m`.
-/

namespace Papers.arxiv_2606_09785

public section

/-! ### 1. Mixed Adjacent Column Pairs and Row-Count Bound -/

section MixedPairs

private def IsMixed2 {α : Type*} {m : ℕ} (M : α → Fin m → Bool) (j : Fin (m - 1)) : Prop :=
  (∃ r₁ r₂ : α, M r₁ ⟨j.1, by omega⟩ ≠ M r₂ ⟨j.1, by omega⟩ ∨
    M r₁ ⟨j.1 + 1, by omega⟩ ≠ M r₂ ⟨j.1 + 1, by omega⟩) ∧
  (∃ r : α, M r ⟨j.1, by omega⟩ ≠ M r ⟨j.1 + 1, by omega⟩)

private lemma card_rows_le_two_pow_mixedPairs {α : Type*} [Fintype α] :
    ∀ {m : ℕ} (M : α → Fin m → Bool),
      (Finset.univ.image M).card ≤
        2 ^ ((@Finset.filter _ (fun j : Fin (m - 1) ↦ IsMixed2 M j)
          (Classical.decPred _) Finset.univ).card + 1) := by
  intro m
  induction m with
  | zero =>
    intro M
    classical
    have hle : (Finset.univ.image M).card ≤ Fintype.card (Fin 0 → Bool) :=
      Finset.card_le_univ _
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_zero] at hle
    exact hle.trans (Nat.one_le_pow _ 2 (by norm_num))
  | succ m ih =>
    intro M
    classical
    cases m with
    | zero =>
      have hle : (Finset.univ.image M).card ≤ Fintype.card (Fin 1 → Bool) :=
        Finset.card_le_univ _
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one] at hle
      have hpow : 2 ^ 1 ≤
          2 ^ ((Finset.univ.filter fun j : Fin (0 + 1 - 1) ↦ IsMixed2 M j).card + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hle.trans (by simpa only [pow_one] using hpow)
    | succ m =>
      let M' : α → Fin (m + 1) → Bool := fun r j ↦ M r j.castSucc
      have hih := ih M'
      let jLast : Fin (m + 1) := ⟨m, by omega⟩
      let S := Finset.univ.filter fun j : Fin (m + 1) ↦ IsMixed2 M j
      let S' := Finset.univ.filter fun j : Fin m ↦ IsMixed2 M' j
      have hS_ge : S'.card ≤ S.card := by
        have hsub : S'.image Fin.castSucc ⊆ S := by
          intro j hj
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2⟩
        rw [← Finset.card_image_of_injective S' (Fin.castSucc_injective m)]
        exact Finset.card_le_card hsub
      by_cases hlast : IsMixed2 M jLast
      · have hS_succ : S'.card + 1 ≤ S.card := by
          have hsub : insert jLast (S'.image Fin.castSucc) ⊆ S := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
          have hnot : jLast ∉ S'.image Fin.castSucc := by
            intro hmem
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
            have : k.1 = m := congrArg Fin.val hk
            omega
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective S' (Fin.castSucc_injective m)] at hcard
          exact hcard
        have hdouble : (Finset.univ.image M).card ≤ (Finset.univ.image M').card * 2 := by
          let emb : (Fin (m + 2) → Bool) → (Fin (m + 1) → Bool) × Bool :=
            fun f ↦ (fun j ↦ f j.castSucc, f (Fin.last (m + 1)))
          have hemb_inj : Function.Injective emb := by
            intro f₁ f₂ hEq
            have h1 := congrArg Prod.fst hEq
            have h2 := congrArg Prod.snd hEq
            funext j
            refine Fin.lastCases ?_ (fun k ↦ congrFun h1 k) j
            exact h2
          rw [← Finset.card_image_of_injective _ hemb_inj]
          have hsub : (Finset.univ.image M).image emb ⊆
              (Finset.univ.image M') ×ˢ (Finset.univ : Finset Bool) := by
            intro p hp
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hf
            exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩,
              Finset.mem_univ _⟩
          calc ((Finset.univ.image M).image emb).card
              ≤ ((Finset.univ.image M') ×ˢ (Finset.univ : Finset Bool)).card :=
                Finset.card_le_card hsub
            _ = (Finset.univ.image M').card * 2 := by simp [Finset.card_product]
        have hpow_step : 2 ^ (S'.card + 1) * 2 ≤ 2 ^ (S.card + 1) := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        calc (Finset.univ.image M).card
            ≤ (Finset.univ.image M').card * 2 := hdouble
          _ ≤ 2 ^ (S'.card + 1) * 2 := Nat.mul_le_mul_right 2 hih
          _ ≤ 2 ^ (S.card + 1) := hpow_step
      · have hsame : (Finset.univ.image M).card ≤ (Finset.univ.image M').card := by
          have hdet : ∀ r₁ r₂ : α, M' r₁ = M' r₂ → M r₁ = M r₂ := by
            intro r₁ r₂ hEq
            funext j
            refine Fin.lastCases ?_ (fun k ↦ congrFun hEq k) j
            simp only [IsMixed2, jLast, not_and_or, not_exists, not_or, not_ne_iff] at hlast
            rcases hlast with hconst | heqCol
            · exact (hconst r₁ r₂).2
            · have h1 : M r₁ ⟨m, by omega⟩ = M r₁ (Fin.last (m + 1)) := heqCol r₁
              have h2 : M r₂ ⟨m, by omega⟩ = M r₂ (Fin.last (m + 1)) := heqCol r₂
              have hm : M r₁ ⟨m, by omega⟩ = M r₂ ⟨m, by omega⟩ :=
                congrFun hEq ⟨m, by omega⟩
              rw [← h1, ← h2, hm]
          have hinjOn : Set.InjOn (fun f : Fin (m + 2) → Bool ↦ fun j : Fin (m + 1) ↦ f j.castSucc)
              (Finset.univ.image M : Set (Fin (m + 2) → Bool)) := by
            intro f₁ hf₁ f₂ hf₂ hEq
            obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf₁)
            obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf₂)
            exact hdet r₁ r₂ hEq
          rw [← Finset.card_image_of_injOn hinjOn]
          refine Finset.card_le_card fun g hg ↦ ?_
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hf
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
        have hpow_le : 2 ^ (S'.card + 1) ≤ 2 ^ (S.card + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hS_ge 1)
        exact hsame.trans (hih.trans hpow_le)

end MixedPairs

/-! ### 2. Marcus–Tardos `J_K`-Grid Sparsity Bound -/

section MarcusTardosGrid

private def HasGridTrue {p q : ℕ} (A : Fin p → Fin q → Bool) (K : ℕ) : Prop :=
  ∃ (rl rr cl cr : Fin K → ℕ),
    (∀ a, rl a ≤ rr a ∧ rr a < p) ∧ (∀ a b, a < b → rr a < rl b) ∧
    (∀ a, cl a ≤ cr a ∧ cr a < q) ∧ (∀ a b, a < b → cr a < cl b) ∧
    (∀ a b : Fin K, ∃ (i : Fin p) (j : Fin q),
      rl a ≤ i.1 ∧ i.1 ≤ rr a ∧ cl b ≤ j.1 ∧ j.1 ≤ cr b ∧ A i j = true)

private def mtBlockSize (K : ℕ) : ℕ := 2 * K ^ 2

private def mtHalfConst (K : ℕ) : ℕ :=
  mtBlockSize K * (1 + (K - 1) * Nat.choose (mtBlockSize K) K)

/-- Marcus–Tardos `J_K`-grid linear sparsity constant. -/
def mtConst (K : ℕ) : ℕ := 2 * mtHalfConst K

private lemma card_true_le_of_not_hasGridTrue {K : ℕ} (hK : 1 ≤ K) :
    ∀ n : ℕ, ∀ {p q : ℕ}, p + q = n → ∀ (A : Fin p → Fin q → Bool),
      ¬ HasGridTrue A K →
      (Finset.univ.filter fun ij : Fin p × Fin q ↦ A ij.1 ij.2 = true).card ≤
        mtConst K * (p + q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hpq A hno
    classical
    let t := mtBlockSize K
    have ht_pos : 2 ≤ t := by
      have : 1 ≤ K ^ 2 := by nlinarith
      dsimp only [t, mtBlockSize]; omega
    have ht_le_C : t ≤ mtConst K := by
      have h1 : t ≤ mtHalfConst K := Nat.le_mul_of_pos_right t (by omega)
      dsimp only [mtConst]; omega
    by_cases hp_lt : p < t
    · calc (Finset.univ.filter fun ij : Fin p × Fin q ↦ A ij.1 ij.2 = true).card
          ≤ (Finset.univ : Finset (Fin p × Fin q)).card := Finset.card_filter_le _ _
        _ = p * q := by simp
        _ ≤ t * q := Nat.mul_le_mul_right q hp_lt.le
        _ ≤ mtConst K * q := Nat.mul_le_mul_right q ht_le_C
        _ ≤ mtConst K * (p + q) := Nat.mul_le_mul_left _ (by omega)
    · by_cases hq_lt : q < t
      · calc (Finset.univ.filter fun ij : Fin p × Fin q ↦ A ij.1 ij.2 = true).card
            ≤ (Finset.univ : Finset (Fin p × Fin q)).card := Finset.card_filter_le _ _
          _ = p * q := by simp
          _ ≤ p * t := Nat.mul_le_mul_left p hq_lt.le
          _ = t * p := Nat.mul_comm p t
          _ ≤ mtConst K * p := Nat.mul_le_mul_right p ht_le_C
          _ ≤ mtConst K * (p + q) := Nat.mul_le_mul_left _ (by omega)
      · have hp_ge : t ≤ p := by omega
        have hq_ge : t ≤ q := by omega
        let qp := p / t
        let qq := q / t
        have hqp_pos : 1 ≤ qp := Nat.div_pos hp_ge (by omega)
        have hqq_pos : 1 ≤ qq := Nat.div_pos hq_ge (by omega)
        have htqp : t * qp ≤ p := Nat.mul_div_le p t
        have htqq : t * qq ≤ q := Nat.mul_div_le q t
        have hrem_p : p - t * qp < t := by
          have hmod : p % t < t := Nat.mod_lt p (by omega)
          have hdiv : t * qp + p % t = p := Nat.div_add_mod p t
          omega
        have hrem_q : q - t * qq < t := by
          have hmod : q % t < t := Nat.mod_lt q (by omega)
          have hdiv : t * qq + q % t = q := Nat.div_add_mod q t
          omega
        have hsum_lt : qp + qq < n := by
          have h2p : 2 * qp ≤ p := (Nat.mul_le_mul_right qp ht_pos).trans htqp
          have h2q : 2 * qq ≤ q := (Nat.mul_le_mul_right qq ht_pos).trans htqq
          omega
        have ht1 : t - 1 + 1 = t := by omega
        have hx_le : ∀ x : Fin t, x.1 ≤ t - 1 := fun x ↦ by omega
        have hidx_p : ∀ (bi : Fin qp) (r : Fin t), t * bi.1 + r.1 < p := fun bi r ↦ by
          have h1 : t * (bi.1 + 1) ≤ t * qp := Nat.mul_le_mul_left t bi.2
          rw [Nat.mul_add, Nat.mul_one] at h1
          have hr : r.1 < t := r.2
          omega
        have hidx_q : ∀ (bj : Fin qq) (c : Fin t), t * bj.1 + c.1 < q := fun bj c ↦ by
          have h1 : t * (bj.1 + 1) ≤ t * qq := Nat.mul_le_mul_left t bj.2
          rw [Nat.mul_add, Nat.mul_one] at h1
          have hc : c.1 < t := c.2
          omega
        let A' : Fin qp → Fin qq → Bool := fun bi bj ↦
          decide (∃ (r c : Fin t),
            A ⟨t * bi.1 + r.1, hidx_p bi r⟩ ⟨t * bj.1 + c.1, hidx_q bj c⟩ = true)
        have hA'_no : ¬ HasGridTrue A' K := by
          rintro ⟨rl, rr, cl, cr, hrl, hro, hcl, hco, hcell⟩
          refine hno ⟨fun a ↦ t * rl a, fun a ↦ t * rr a + (t - 1),
            fun b ↦ t * cl b, fun b ↦ t * cr b + (t - 1), ?_, ?_, ?_, ?_, ?_⟩
          · intro a; dsimp only; obtain ⟨h1, h2⟩ := hrl a
            have hm1 : t * rl a ≤ t * rr a := Nat.mul_le_mul_left t h1
            have hm2 : t * (rr a + 1) ≤ t * qp := Nat.mul_le_mul_left t h2
            rw [Nat.mul_add, Nat.mul_one] at hm2
            omega
          · intro a b hab; dsimp only
            have h1 : t * (rr a + 1) ≤ t * rl b := Nat.mul_le_mul_left t (hro a b hab)
            rw [Nat.mul_add, Nat.mul_one] at h1
            omega
          · intro a; dsimp only; obtain ⟨h1, h2⟩ := hcl a
            have hm1 : t * cl a ≤ t * cr a := Nat.mul_le_mul_left t h1
            have hm2 : t * (cr a + 1) ≤ t * qq := Nat.mul_le_mul_left t h2
            rw [Nat.mul_add, Nat.mul_one] at hm2
            omega
          · intro a b hab; dsimp only
            have h1 : t * (cr a + 1) ≤ t * cl b := Nat.mul_le_mul_left t (hco a b hab)
            rw [Nat.mul_add, Nat.mul_one] at h1
            omega
          · intro a b
            dsimp only
            obtain ⟨bi, bj, hbi1, hbi2, hbj1, hbj2, htrue⟩ := hcell a b
            rw [decide_eq_true_eq] at htrue
            obtain ⟨r, c, hrc⟩ := htrue
            refine ⟨⟨t * bi.1 + r.1, hidx_p bi r⟩, ⟨t * bj.1 + c.1, hidx_q bj c⟩,
              ?_, ?_, ?_, ?_, hrc⟩
            · exact (Nat.mul_le_mul_left t hbi1).trans (Nat.le_add_right _ _)
            · exact Nat.add_le_add (Nat.mul_le_mul_left t hbi2) (hx_le r)
            · exact (Nat.mul_le_mul_left t hbj1).trans (Nat.le_add_right _ _)
            · exact Nat.add_le_add (Nat.mul_le_mul_left t hbj2) (hx_le c)
        have hA'_card :
            (Finset.univ.filter fun ij : Fin qp × Fin qq ↦ A' ij.1 ij.2 = true).card ≤
              mtConst K * (qp + qq) :=
          ih (qp + qq) hsum_lt rfl A' hA'_no
        let activeCols (bi : Fin qp) (bj : Fin qq) : Finset (Fin t) :=
          Finset.univ.filter fun c : Fin t ↦ ∃ r : Fin t,
            A ⟨t * bi.1 + r.1, hidx_p bi r⟩ ⟨t * bj.1 + c.1, hidx_q bj c⟩ = true
        let activeRows (bi : Fin qp) (bj : Fin qq) : Finset (Fin t) :=
          Finset.univ.filter fun r : Fin t ↦ ∃ c : Fin t,
            A ⟨t * bi.1 + r.1, hidx_p bi r⟩ ⟨t * bj.1 + c.1, hidx_q bj c⟩ = true
        let isWide (b : Fin qp × Fin qq) : Prop := K ≤ (activeCols b.1 b.2).card
        let isTall (b : Fin qp × Fin qq) : Prop := K ≤ (activeRows b.1 b.2).card
        have hwide_col : ∀ bj : Fin qq,
            (Finset.univ.filter fun bi : Fin qp ↦ isWide (bi, bj)).card ≤
              (K - 1) * Nat.choose t K := by
          intro bj
          let W := Finset.univ.filter fun bi : Fin qp ↦ isWide (bi, bj)
          let pick : Fin qp → Finset (Fin t) := fun bi ↦
            if h : isWide (bi, bj) then (Finset.exists_subset_card_eq h).choose else ∅
          have hpick_sub : ∀ bi ∈ W, pick bi ∈ (Finset.univ : Finset (Fin t)).powersetCard K := by
            intro bi hbi
            have hw : isWide (bi, bj) := (Finset.mem_filter.mp hbi).2
            simp only [pick, hw, ↓reduceDIte, Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, (Finset.exists_subset_card_eq hw).choose_spec.2⟩
          have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin t)).powersetCard K,
              (W.filter fun bi ↦ pick bi = S).card ≤ K - 1 := by
            intro S hS
            by_contra hgt
            have hge : K ≤ (W.filter fun bi ↦ pick bi = S).card := by omega
            obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hge
            have hScard : S.card = K := (Finset.mem_powersetCard.mp hS).2
            let eR : Fin K ≃o R := R.orderIsoOfFin hRcard
            let eS : Fin K ≃o S := S.orderIsoOfFin hScard
            refine hno ⟨fun a ↦ t * (eR a).1.1, fun a ↦ t * (eR a).1.1 + (t - 1),
              fun b ↦ t * bj.1 + (eS b).1.1, fun b ↦ t * bj.1 + (eS b).1.1, ?_, ?_, ?_, ?_, ?_⟩
            · intro a; dsimp only
              have hm : t * ((eR a).1.1 + 1) ≤ t * qp := Nat.mul_le_mul_left t (eR a).1.2
              rw [Nat.mul_add, Nat.mul_one] at hm
              omega
            · intro a b hab; dsimp only
              have hlt : (eR a).1.1 < (eR b).1.1 := eR.strictMono hab
              have hm : t * ((eR a).1.1 + 1) ≤ t * (eR b).1.1 := Nat.mul_le_mul_left t hlt
              rw [Nat.mul_add, Nat.mul_one] at hm
              omega
            · intro b; dsimp only; exact ⟨le_rfl, hidx_q bj (eS b).1⟩
            · intro a b hab; dsimp only
              have hlt : (eS a).1.1 < (eS b).1.1 := eS.strictMono hab; omega
            · intro a b
              dsimp only
              obtain ⟨hbiW, hpickEq⟩ := Finset.mem_filter.mp (hRsub (eR a).2)
              have hw : isWide ((eR a).1, bj) := (Finset.mem_filter.mp hbiW).2
              have hsub_act : S ⊆ activeCols (eR a).1 bj := by
                rw [← hpickEq]; simp only [pick, hw, ↓reduceDIte]
                exact (Finset.exists_subset_card_eq hw).choose_spec.1
              obtain ⟨r, hr⟩ := (Finset.mem_filter.mp (hsub_act (eS b).2)).2
              refine ⟨⟨t * (eR a).1.1 + r.1, hidx_p (eR a).1 r⟩,
                ⟨t * bj.1 + (eS b).1.1, hidx_q bj (eS b).1⟩,
                ?_, ?_, le_rfl, le_rfl, hr⟩ <;> (dsimp only; omega)
          calc W.card
              = ∑ S ∈ (Finset.univ : Finset (Fin t)).powersetCard K,
                  (W.filter fun bi ↦ pick bi = S).card :=
                Finset.card_eq_sum_card_fiberwise hpick_sub
            _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin t)).powersetCard K, (K - 1) :=
                Finset.sum_le_sum hfiber
            _ = ((Finset.univ : Finset (Fin t)).powersetCard K).card * (K - 1) := by simp
            _ = (K - 1) * Nat.choose t K := by
                rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
        have htall_row : ∀ bi : Fin qp,
            (Finset.univ.filter fun bj : Fin qq ↦ isTall (bi, bj)).card ≤
              (K - 1) * Nat.choose t K := by
          intro bi
          let Tset := Finset.univ.filter fun bj : Fin qq ↦ isTall (bi, bj)
          let pick : Fin qq → Finset (Fin t) := fun bj ↦
            if h : isTall (bi, bj) then (Finset.exists_subset_card_eq h).choose else ∅
          have hpick_sub : ∀ bj ∈ Tset,
              pick bj ∈ (Finset.univ : Finset (Fin t)).powersetCard K := by
            intro bj hbj
            have htall : isTall (bi, bj) := (Finset.mem_filter.mp hbj).2
            simp only [pick, htall, ↓reduceDIte, Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, (Finset.exists_subset_card_eq htall).choose_spec.2⟩
          have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin t)).powersetCard K,
              (Tset.filter fun bj ↦ pick bj = S).card ≤ K - 1 := by
            intro S hS
            by_contra hgt
            have hge : K ≤ (Tset.filter fun bj ↦ pick bj = S).card := by omega
            obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hge
            have hScard : S.card = K := (Finset.mem_powersetCard.mp hS).2
            let eS : Fin K ≃o S := S.orderIsoOfFin hScard
            let eC : Fin K ≃o C := C.orderIsoOfFin hCcard
            refine hno ⟨fun a ↦ t * bi.1 + (eS a).1.1, fun a ↦ t * bi.1 + (eS a).1.1,
              fun b ↦ t * (eC b).1.1, fun b ↦ t * (eC b).1.1 + (t - 1), ?_, ?_, ?_, ?_, ?_⟩
            · intro a; dsimp only; exact ⟨le_rfl, hidx_p bi (eS a).1⟩
            · intro a b hab; dsimp only
              have hlt : (eS a).1.1 < (eS b).1.1 := eS.strictMono hab; omega
            · intro b; dsimp only
              have hm : t * ((eC b).1.1 + 1) ≤ t * qq := Nat.mul_le_mul_left t (eC b).1.2
              rw [Nat.mul_add, Nat.mul_one] at hm
              omega
            · intro a b hab; dsimp only
              have hlt : (eC a).1.1 < (eC b).1.1 := eC.strictMono hab
              have hm : t * ((eC a).1.1 + 1) ≤ t * (eC b).1.1 := Nat.mul_le_mul_left t hlt
              rw [Nat.mul_add, Nat.mul_one] at hm
              omega
            · intro a b
              dsimp only
              obtain ⟨hbjT, hpickEq⟩ := Finset.mem_filter.mp (hCsub (eC b).2)
              have htall : isTall (bi, (eC b).1) := (Finset.mem_filter.mp hbjT).2
              have hsub_act : S ⊆ activeRows bi (eC b).1 := by
                rw [← hpickEq]; simp only [pick, htall, ↓reduceDIte]
                exact (Finset.exists_subset_card_eq htall).choose_spec.1
              obtain ⟨c, hc⟩ := (Finset.mem_filter.mp (hsub_act (eS a).2)).2
              refine ⟨⟨t * bi.1 + (eS a).1.1, hidx_p bi (eS a).1⟩,
                ⟨t * (eC b).1.1 + c.1, hidx_q (eC b).1 c⟩,
                le_rfl, le_rfl, ?_, ?_, hc⟩ <;> (dsimp only; omega)
          calc Tset.card
              = ∑ S ∈ (Finset.univ : Finset (Fin t)).powersetCard K,
                  (Tset.filter fun bj ↦ pick bj = S).card :=
                Finset.card_eq_sum_card_fiberwise hpick_sub
            _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin t)).powersetCard K, (K - 1) :=
                Finset.sum_le_sum hfiber
            _ = ((Finset.univ : Finset (Fin t)).powersetCard K).card * (K - 1) := by simp
            _ = (K - 1) * Nat.choose t K := by
                rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
        let blockCount (bi : Fin qp) (bj : Fin qq) : ℕ :=
          (Finset.univ.filter fun rc : Fin t × Fin t ↦
            A ⟨t * bi.1 + rc.1.1, hidx_p bi rc.1⟩ ⟨t * bj.1 + rc.2.1, hidx_q bj rc.2⟩ = true).card
        have hblock_le : ∀ bi bj, blockCount bi bj ≤
            (if A' bi bj = true then (K - 1) ^ 2 else 0) +
            (if isWide (bi, bj) then t ^ 2 else 0) +
            (if isTall (bi, bj) then t ^ 2 else 0) := by
          intro bi bj
          have htriv : blockCount bi bj ≤ t ^ 2 := by
            calc blockCount bi bj
                ≤ (Finset.univ : Finset (Fin t × Fin t)).card := Finset.card_filter_le _ _
              _ = t ^ 2 := by simp [sq]
          by_cases hw : isWide (bi, bj)
          · simp only [hw, ↓reduceIte]; omega
          · by_cases htall : isTall (bi, bj)
            · simp only [htall, ↓reduceIte]; omega
            · by_cases hA' : A' bi bj = true
              · simp only [hA', hw, htall, ↓reduceIte, add_zero]
                have hsub : (Finset.univ.filter fun rc : Fin t × Fin t ↦
                    A ⟨t * bi.1 + rc.1.1, hidx_p bi rc.1⟩
                      ⟨t * bj.1 + rc.2.1, hidx_q bj rc.2⟩ = true) ⊆
                    activeRows bi bj ×ˢ activeCols bi bj := by
                  intro ⟨r, c⟩ hrc
                  have htrue := (Finset.mem_filter.mp hrc).2
                  exact Finset.mem_product.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, htrue⟩⟩,
                     Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, htrue⟩⟩⟩
                have h1 : (activeRows bi bj).card ≤ K - 1 := by
                  dsimp only [isTall] at htall; omega
                have h2 : (activeCols bi bj).card ≤ K - 1 := by
                  dsimp only [isWide] at hw; omega
                calc blockCount bi bj
                    ≤ (activeRows bi bj ×ˢ activeCols bi bj).card := Finset.card_le_card hsub
                  _ = (activeRows bi bj).card * (activeCols bi bj).card := Finset.card_product _ _
                  _ ≤ (K - 1) * (K - 1) := Nat.mul_le_mul h1 h2
                  _ = (K - 1) ^ 2 := by rw [sq]
              · simp only [hA', hw, htall, ↓reduceIte, add_zero]
                have hemp : (Finset.univ.filter fun rc : Fin t × Fin t ↦
                    A ⟨t * bi.1 + rc.1.1, hidx_p bi rc.1⟩
                      ⟨t * bj.1 + rc.2.1, hidx_q bj rc.2⟩ = true) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro ⟨r, c⟩ _ htrue
                  exact hA' (decide_eq_true ⟨r, c, htrue⟩)
                simp [blockCount, hemp]
        let mainCells := (Finset.univ : Finset (Fin p × Fin q)).filter
          fun ij ↦ ij.1.1 < t * qp ∧ ij.2.1 < t * qq ∧ A ij.1 ij.2 = true
        let remRows := (Finset.univ : Finset (Fin p × Fin q)).filter fun ij ↦ t * qp ≤ ij.1.1
        let remCols := (Finset.univ : Finset (Fin p × Fin q)).filter fun ij ↦ t * qq ≤ ij.2.1
        have hcover : (Finset.univ.filter fun ij : Fin p × Fin q ↦ A ij.1 ij.2 = true) ⊆
            mainCells ∪ remRows ∪ remCols := by
          intro ij hij
          have htrue := (Finset.mem_filter.mp hij).2
          by_cases h1 : ij.1.1 < t * qp
          · by_cases h2 : ij.2.1 < t * qq
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, htrue⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
        have hremRows_le : remRows.card ≤ t * q := by
          have hEq : remRows = (Finset.univ.filter fun i : Fin p ↦ t * qp ≤ i.1) ×ˢ
              (Finset.univ : Finset (Fin q)) := by
            ext ⟨i, j⟩; simp [remRows]
          rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          have hsub : (Finset.univ.filter fun i : Fin p ↦ t * qp ≤ i.1).image
              (fun i : Fin p ↦ i.1 - t * qp) ⊆ Finset.range t := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            have hi' := (Finset.mem_filter.mp hi).2
            exact Finset.mem_range.mpr (by omega)
          have hinj : Set.InjOn (fun i : Fin p ↦ i.1 - t * qp)
              (Finset.univ.filter fun i : Fin p ↦ t * qp ≤ i.1 : Set (Fin p)) := by
            intro i₁ hi₁ i₂ hi₂ hEq
            dsimp only at hEq
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            exact Fin.ext (by omega)
          have hle : (Finset.univ.filter fun i : Fin p ↦ t * qp ≤ i.1).card ≤ t := by
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub).trans (by simp)
          exact Nat.mul_le_mul_right q hle
        have hremCols_le : remCols.card ≤ p * t := by
          have hEq : remCols = (Finset.univ : Finset (Fin p)) ×ˢ
              (Finset.univ.filter fun j : Fin q ↦ t * qq ≤ j.1) := by
            ext ⟨i, j⟩; simp [remCols]
          rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          have hsub : (Finset.univ.filter fun j : Fin q ↦ t * qq ≤ j.1).image
              (fun j : Fin q ↦ j.1 - t * qq) ⊆ Finset.range t := by
            intro x hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            have hj' := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega)
          have hinj : Set.InjOn (fun j : Fin q ↦ j.1 - t * qq)
              (Finset.univ.filter fun j : Fin q ↦ t * qq ≤ j.1 : Set (Fin q)) := by
            intro j₁ hj₁ j₂ hj₂ hEq
            dsimp only at hEq
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega)
          have hle : (Finset.univ.filter fun j : Fin q ↦ t * qq ≤ j.1).card ≤ t := by
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub).trans (by simp)
          exact Nat.mul_le_mul_left p hle
        have hmain_eq : mainCells.card = ∑ b : Fin qp × Fin qq, blockCount b.1 b.2 := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij
            (fun ij hij ↦
              have h1 := (Finset.mem_filter.mp hij).2.1
              have h2 := (Finset.mem_filter.mp hij).2.2.1
              ⟨(⟨ij.1.1 / t, Nat.div_lt_of_lt_mul h1⟩, ⟨ij.2.1 / t, Nat.div_lt_of_lt_mul h2⟩),
               (⟨ij.1.1 % t, Nat.mod_lt _ (by omega)⟩, ⟨ij.2.1 % t, Nat.mod_lt _ (by omega)⟩)⟩)
            ?_ ?_ ?_
          · intro ij hij
            obtain ⟨_, h1, h2, htrue⟩ := Finset.mem_filter.mp hij
            refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ?_⟩⟩
            have hi : t * (ij.1.1 / t) + ij.1.1 % t = ij.1.1 := Nat.div_add_mod ij.1.1 t
            have hj : t * (ij.2.1 / t) + ij.2.1 % t = ij.2.1 := Nat.div_add_mod ij.2.1 t
            convert htrue using 2 <;> exact Fin.ext (by assumption)
          · intro ij₁ hij₁ ij₂ hij₂ hEq
            have hfst := (Sigma.mk.inj_iff.mp hEq).1
            have hsnd : ((⟨ij₁.1.1 % t, Nat.mod_lt _ (by omega)⟩,
                ⟨ij₁.2.1 % t, Nat.mod_lt _ (by omega)⟩) : Fin t × Fin t) =
              (⟨ij₂.1.1 % t, Nat.mod_lt _ (by omega)⟩,
                ⟨ij₂.2.1 % t, Nat.mod_lt _ (by omega)⟩) :=
              eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
            have hbi : ij₁.1.1 / t = ij₂.1.1 / t :=
              congrArg (fun x : Fin qp × Fin qq ↦ x.1.1) hfst
            have hbj : ij₁.2.1 / t = ij₂.2.1 / t :=
              congrArg (fun x : Fin qp × Fin qq ↦ x.2.1) hfst
            have hri : ij₁.1.1 % t = ij₂.1.1 % t :=
              congrArg (fun x : Fin t × Fin t ↦ x.1.1) hsnd
            have hrj : ij₁.2.1 % t = ij₂.2.1 % t :=
              congrArg (fun x : Fin t × Fin t ↦ x.2.1) hsnd
            have h1 : ij₁.1.1 = ij₂.1.1 := by
              rw [← Nat.div_add_mod ij₁.1.1 t, ← Nat.div_add_mod ij₂.1.1 t, hbi, hri]
            have h2 : ij₁.2.1 = ij₂.2.1 := by
              rw [← Nat.div_add_mod ij₁.2.1 t, ← Nat.div_add_mod ij₂.2.1 t, hbj, hrj]
            exact Prod.ext (Fin.ext h1) (Fin.ext h2)
          · intro ⟨⟨bi, bj⟩, ⟨r, c⟩⟩ hmem
            have htrue := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
            have hlt1 : t * bi.1 + r.1 < t * qp := by
              have h1 : t * (bi.1 + 1) ≤ t * qp := Nat.mul_le_mul_left t bi.2
              rw [Nat.mul_add, Nat.mul_one] at h1
              have hr : r.1 < t := r.2
              omega
            have hlt2 : t * bj.1 + c.1 < t * qq := by
              have h1 : t * (bj.1 + 1) ≤ t * qq := Nat.mul_le_mul_left t bj.2
              rw [Nat.mul_add, Nat.mul_one] at h1
              have hc : c.1 < t := c.2
              omega
            refine ⟨(⟨t * bi.1 + r.1, hidx_p bi r⟩, ⟨t * bj.1 + c.1, hidx_q bj c⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hlt2, htrue⟩, ?_⟩
            have hdiv1 : (t * bi.1 + r.1) / t = bi.1 := by
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.2, add_zero]
            have hmod1 : (t * bi.1 + r.1) % t = r.1 := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
            have hdiv2 : (t * bj.1 + c.1) / t = bj.1 := by
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.2, add_zero]
            have hmod2 : (t * bj.1 + c.1) % t = c.1 := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
            ext <;> simp [hdiv1, hmod1, hdiv2, hmod2]
        have hsum_wide : (∑ b : Fin qp × Fin qq, if isWide b then t ^ 2 else 0) ≤
            t ^ 2 * (K - 1) * Nat.choose t K * qq := by
          have h1 : (∑ b : Fin qp × Fin qq, if isWide b then t ^ 2 else 0) =
              ∑ bj : Fin qq,
                (Finset.univ.filter fun bi : Fin qp ↦ isWide (bi, bj)).card * t ^ 2 := by
            rw [Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun bj _ ↦ ?_
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
              Nat.cast_id]
          rw [h1]
          calc ∑ bj : Fin qq, (Finset.univ.filter fun bi : Fin qp ↦ isWide (bi, bj)).card * t ^ 2
              ≤ ∑ _bj : Fin qq, ((K - 1) * Nat.choose t K) * t ^ 2 :=
                Finset.sum_le_sum fun bj _ ↦ Nat.mul_le_mul_right _ (hwide_col bj)
            _ = qq * (((K - 1) * Nat.choose t K) * t ^ 2) := by simp
            _ = t ^ 2 * (K - 1) * Nat.choose t K * qq := by ring
        have hsum_tall : (∑ b : Fin qp × Fin qq, if isTall b then t ^ 2 else 0) ≤
            t ^ 2 * (K - 1) * Nat.choose t K * qp := by
          have h1 : (∑ b : Fin qp × Fin qq, if isTall b then t ^ 2 else 0) =
              ∑ bi : Fin qp,
                (Finset.univ.filter fun bj : Fin qq ↦ isTall (bi, bj)).card * t ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun bi _ ↦ ?_
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
              Nat.cast_id]
          rw [h1]
          calc ∑ bi : Fin qp, (Finset.univ.filter fun bj : Fin qq ↦ isTall (bi, bj)).card * t ^ 2
              ≤ ∑ _bi : Fin qp, ((K - 1) * Nat.choose t K) * t ^ 2 :=
                Finset.sum_le_sum fun bi _ ↦ Nat.mul_le_mul_right _ (htall_row bi)
            _ = qp * (((K - 1) * Nat.choose t K) * t ^ 2) := by simp
            _ = t ^ 2 * (K - 1) * Nat.choose t K * qp := by ring
        have hsum_A' : (∑ b : Fin qp × Fin qq, if A' b.1 b.2 = true then (K - 1) ^ 2 else 0) ≤
            (K - 1) ^ 2 * (mtConst K * (qp + qq)) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
            Nat.cast_id, Nat.mul_comm]
          exact Nat.mul_le_mul_left _ hA'_card
        have hmain_le : mainCells.card ≤
            (K - 1) ^ 2 * (mtConst K * (qp + qq)) +
            t ^ 2 * (K - 1) * Nat.choose t K * (qp + qq) := by
          rw [hmain_eq]
          have hstep :=
            Finset.sum_le_sum fun (b : Fin qp × Fin qq) (_ : b ∈ Finset.univ) ↦ hblock_le b.1 b.2
          simp only [Finset.sum_add_distrib] at hstep
          have hw_eq : (∑ x : Fin qp × Fin qq, if isWide (x.1, x.2) then t ^ 2 else 0) =
              ∑ b : Fin qp × Fin qq, if isWide b then t ^ 2 else 0 := rfl
          have ht_eq : (∑ x : Fin qp × Fin qq, if isTall (x.1, x.2) then t ^ 2 else 0) =
              ∑ b : Fin qp × Fin qq, if isTall b then t ^ 2 else 0 := rfl
          rw [hw_eq, ht_eq] at hstep
          have hadd : t ^ 2 * (K - 1) * Nat.choose t K * qq +
              t ^ 2 * (K - 1) * Nat.choose t K * qp =
              t ^ 2 * (K - 1) * Nat.choose t K * (qp + qq) := by ring
          omega
        have htotal_le :
            (Finset.univ.filter fun ij : Fin p × Fin q ↦ A ij.1 ij.2 = true).card ≤
              mainCells.card + t * (p + q) := by
          have h1 := (Finset.card_le_card hcover).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have h2 : t * q + p * t = t * (p + q) := by ring
          omega
        have h2Km1 : 2 * (K - 1) ^ 2 ≤ t := by
          have hle : K - 1 ≤ K := Nat.sub_le K 1
          have hsq : (K - 1) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hle 2
          dsimp only [t, mtBlockSize]; omega
        have ht_qpqq : t * (qp + qq) ≤ p + q := by
          rw [Nat.mul_add]; exact Nat.add_le_add htqp htqq
        have hterm1 : (K - 1) ^ 2 * (mtConst K * (qp + qq)) ≤ mtHalfConst K * (p + q) := by
          have hEq : (K - 1) ^ 2 * (mtConst K * (qp + qq)) =
              (2 * (K - 1) ^ 2) * (qp + qq) * mtHalfConst K := by
            change (K - 1) ^ 2 * (2 * mtHalfConst K * (qp + qq)) = _
            ring
          calc (K - 1) ^ 2 * (mtConst K * (qp + qq))
              = (2 * (K - 1) ^ 2) * (qp + qq) * mtHalfConst K := hEq
            _ ≤ t * (qp + qq) * mtHalfConst K :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2Km1)
            _ ≤ (p + q) * mtHalfConst K :=
                Nat.mul_le_mul_right _ ht_qpqq
            _ = mtHalfConst K * (p + q) := Nat.mul_comm _ _
        have hterm2 : t ^ 2 * (K - 1) * Nat.choose t K * (qp + qq) + t * (p + q) ≤
            mtHalfConst K * (p + q) := by
          have hEq1 : t ^ 2 * (K - 1) * Nat.choose t K * (qp + qq) =
              (t * (K - 1) * Nat.choose t K) * (t * (qp + qq)) := by ring
          have hEq2 : (t * (K - 1) * Nat.choose t K) * (p + q) + t * (p + q) =
              mtHalfConst K * (p + q) := by
            change _ = (t * (1 + (K - 1) * Nat.choose t K)) * (p + q)
            ring
          calc t ^ 2 * (K - 1) * Nat.choose t K * (qp + qq) + t * (p + q)
              = (t * (K - 1) * Nat.choose t K) * (t * (qp + qq)) + t * (p + q) := by rw [hEq1]
            _ ≤ (t * (K - 1) * Nat.choose t K) * (p + q) + t * (p + q) :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ ht_qpqq) _
            _ = mtHalfConst K * (p + q) := hEq2
        have hCeq : mtConst K * (p + q) = mtHalfConst K * (p + q) + mtHalfConst K * (p + q) := by
          change (2 * mtHalfConst K) * (p + q) = _
          ring
        omega

end MarcusTardosGrid

/-! ### 3. Mixed-Minor-Free Matrices Have Linearly Many Distinct Rows -/

section MixedMinorFree

/-- A Boolean matrix `M : Fin N → Fin m → Bool` contains a *`k`-mixed minor* if there exist `k`
ordered disjoint row intervals and `k` ordered disjoint column intervals such that every cell
contains at least two distinct rows and at least two distinct columns. -/
@[expose] def HasMixedMinor {N m : ℕ} (M : Fin N → Fin m → Bool) (k : ℕ) : Prop :=
  ∃ (rl rr cl cr : Fin k → ℕ),
    (∀ a, rl a ≤ rr a ∧ rr a < N) ∧ (∀ a b, a < b → rr a < rl b) ∧
    (∀ a, cl a ≤ cr a ∧ cr a < m) ∧ (∀ a b, a < b → cr a < cl b) ∧
    (∀ a b : Fin k,
      (∃ (r₁ r₂ : Fin N) (c : Fin m),
        rl a ≤ r₁.1 ∧ r₁.1 ≤ rr a ∧ rl a ≤ r₂.1 ∧ r₂.1 ≤ rr a ∧
        cl b ≤ c.1 ∧ c.1 ≤ cr b ∧ M r₁ c ≠ M r₂ c) ∧
      (∃ (r : Fin N) (c₁ c₂ : Fin m),
        rl a ≤ r.1 ∧ r.1 ≤ rr a ∧
        cl b ≤ c₁.1 ∧ c₁.1 ≤ cr b ∧ cl b ≤ c₂.1 ∧ c₂.1 ≤ cr b ∧ M r c₁ ≠ M r c₂))

/-- Equivalence unfolding `HasMixedMinor`. -/
theorem hasMixedMinor_iff {N m : ℕ} (M : Fin N → Fin m → Bool) (k : ℕ) :
    HasMixedMinor M k ↔
      ∃ (rl rr cl cr : Fin k → ℕ),
        (∀ a, rl a ≤ rr a ∧ rr a < N) ∧ (∀ a b, a < b → rr a < rl b) ∧
        (∀ a, cl a ≤ cr a ∧ cr a < m) ∧ (∀ a b, a < b → cr a < cl b) ∧
        (∀ a b : Fin k,
          (∃ (r₁ r₂ : Fin N) (c : Fin m),
            rl a ≤ r₁.1 ∧ r₁.1 ≤ rr a ∧ rl a ≤ r₂.1 ∧ r₂.1 ≤ rr a ∧
            cl b ≤ c.1 ∧ c.1 ≤ cr b ∧ M r₁ c ≠ M r₂ c) ∧
          (∃ (r : Fin N) (c₁ c₂ : Fin m),
            rl a ≤ r.1 ∧ r.1 ≤ rr a ∧
            cl b ≤ c₁.1 ∧ c₁.1 ≤ cr b ∧ cl b ≤ c₂.1 ∧ c₂.1 ≤ cr b ∧ M r c₁ ≠ M r c₂)) := by
  rfl

/-- Row-block size constant for converting mixed-minor avoidance into linear row count. -/
def rowBlockConst (k : ℕ) : ℕ :=
  2 ^ (2 * mtConst (2 * k) + 1) + 1

/-- Lower bound `2 ≤ rowBlockConst k`. -/
theorem two_le_rowBlockConst (k : ℕ) : 2 ≤ rowBlockConst k := by
  dsimp only [rowBlockConst]
  have := Nat.one_le_pow (2 * mtConst (2 * k) + 1) 2 (by norm_num)
  omega

/-- Any `N × m` Boolean matrix (`m ≥ 1`) with pairwise distinct rows and no `k`-mixed minor
(`k ≥ 1`) has at most `2 * rowBlockConst k * m` rows. -/
theorem card_le_of_injective_rows_not_hasMixedMinor {N m k : ℕ}
    (M : Fin N → Fin m → Bool) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hinj : Function.Injective M) (hno : ¬ HasMixedMinor M k) :
    N ≤ 2 * rowBlockConst k * m := by
  classical
  let B := rowBlockConst k
  have hB_ge : 2 ≤ B := two_le_rowBlockConst k
  have hB1 : B - 1 + 1 = B := by omega
  by_cases hm1 : m = 1
  · have hN2 : N ≤ 2 := by
      have hcard := Fintype.card_le_of_injective M hinj
      simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, hm1, pow_one] at hcard
      exact hcard
    nlinarith
  · have hm2 : 2 ≤ m := by omega
    let K := 2 * k
    let C := mtConst K
    let p := N / B
    let A : Fin p → Fin (m - 1) → Bool := fun bi j ↦
      decide (IsMixed2 (fun r : Fin B ↦ M ⟨bi.1 * B + r.1, by
        have h1 : bi.1 * B + B ≤ p * B := by
          have : bi.1 + 1 ≤ p := bi.2
          nlinarith
        have h2 : p * B ≤ N := Nat.div_mul_le_self N B
        omega⟩) j)
    have hA_no : ¬ HasGridTrue A K := by
      rintro ⟨rl, rr, cl, cr, hrl, hro, hcl, hco, hcell⟩
      refine hno ⟨fun a ↦ B * rl ⟨a.1, by omega⟩, fun a ↦ B * rr ⟨a.1, by omega⟩ + (B - 1),
        fun b ↦ cl ⟨2 * b.1, by omega⟩, fun b ↦ cr ⟨2 * b.1, by omega⟩ + 1,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        dsimp only
        obtain ⟨h1, h2⟩ := hrl ⟨a.1, by omega⟩
        have h3 : p * B ≤ N := Nat.div_mul_le_self N B
        constructor <;> nlinarith
      · intro a b hab
        dsimp only
        have h := hro ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (Fin.mk_lt_mk.mpr hab)
        nlinarith
      · intro b
        dsimp only
        obtain ⟨h1, h2⟩ := hcl ⟨2 * b.1, by omega⟩
        omega
      · intro a b hab
        dsimp only
        have h1 : (⟨2 * a.1, by omega⟩ : Fin K) < ⟨2 * a.1 + 1, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have h2 : (⟨2 * a.1 + 1, by omega⟩ : Fin K) < ⟨2 * b.1, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have ho1 := hco _ _ h1
        have ho2 := hco _ _ h2
        have hle := (hcl ⟨2 * a.1 + 1, by omega⟩).1
        omega
      · intro a b
        dsimp only
        obtain ⟨bi, j, hbi1, hbi2, hj1, hj2, htrue⟩ :=
          hcell ⟨a.1, by omega⟩ ⟨2 * b.1, by omega⟩
        rw [decide_eq_true_eq] at htrue
        obtain ⟨⟨r₁, r₂, hrow⟩, ⟨r, hcol⟩⟩ := htrue
        have hbound : ∀ x : Fin B, bi.1 * B + x.1 < N := fun x ↦ by
          have : bi.1 + 1 ≤ p := bi.2
          have : p * B ≤ N := Nat.div_mul_le_self N B
          nlinarith [x.2]
        have hx_le : ∀ x : Fin B, x.1 ≤ B - 1 := fun x ↦ by omega
        constructor
        · rcases hrow with hne | hne
          · refine ⟨⟨bi.1 * B + r₁.1, hbound r₁⟩, ⟨bi.1 * B + r₂.1, hbound r₂⟩,
              ⟨j.1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, hne⟩ <;>
              (dsimp only; nlinarith [hx_le r₁, hx_le r₂])
          · refine ⟨⟨bi.1 * B + r₁.1, hbound r₁⟩, ⟨bi.1 * B + r₂.1, hbound r₂⟩,
              ⟨j.1 + 1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, hne⟩ <;>
              (dsimp only; nlinarith [hx_le r₁, hx_le r₂])
        · refine ⟨⟨bi.1 * B + r.1, hbound r⟩, ⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, hcol⟩ <;>
            (dsimp only; nlinarith [hx_le r])
    have hupper : (Finset.univ.filter fun ij : Fin p × Fin (m - 1) ↦ A ij.1 ij.2 = true).card ≤
        C * (p + (m - 1)) :=
      card_true_le_of_not_hasGridTrue (by omega) (p + (m - 1)) rfl A hA_no
    have hrow_lb : ∀ bi : Fin p,
        2 * C + 1 ≤ (Finset.univ.filter fun j : Fin (m - 1) ↦ A bi j = true).card := by
      intro bi
      let Mbi : Fin B → Fin m → Bool := fun r ↦ M ⟨bi.1 * B + r.1, by
        have : bi.1 + 1 ≤ p := bi.2
        have : p * B ≤ N := Nat.div_mul_le_self N B
        nlinarith [r.2]⟩
      have hMbi_inj : Function.Injective Mbi := fun r₁ r₂ hEq ↦ by
        have h := congrArg Fin.val (hinj hEq)
        exact Fin.ext (by nlinarith)
      have hcard_im : (Finset.univ.image Mbi).card = B := by
        rw [Finset.card_image_of_injective _ hMbi_inj, Finset.card_univ, Fintype.card_fin]
      have hbound := card_rows_le_two_pow_mixedPairs Mbi
      rw [hcard_im] at hbound
      have hfilt_eq : (Finset.univ.filter fun j : Fin (m - 1) ↦ A bi j = true) =
          Finset.univ.filter fun j : Fin (m - 1) ↦ IsMixed2 Mbi j := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Mbi, decide_eq_true_eq]
      rw [hfilt_eq]
      by_contra hlt
      have hle : (Finset.univ.filter fun j : Fin (m - 1) ↦ IsMixed2 Mbi j).card + 1 ≤
          2 * C + 1 := by omega
      have hpow : 2 ^ ((Finset.univ.filter fun j : Fin (m - 1) ↦ IsMixed2 Mbi j).card + 1) ≤
          2 ^ (2 * C + 1) := Nat.pow_le_pow_right (by norm_num) hle
      dsimp only [B, rowBlockConst, C, K] at hbound hpow
      omega
    have hlower : (2 * C + 1) * p ≤
        (Finset.univ.filter fun ij : Fin p × Fin (m - 1) ↦ A ij.1 ij.2 = true).card := by
      have hsum : (Finset.univ.filter fun ij : Fin p × Fin (m - 1) ↦ A ij.1 ij.2 = true).card =
          ∑ bi : Fin p, (Finset.univ.filter fun j : Fin (m - 1) ↦ A bi j = true).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun ij _ ↦ ⟨ij.1, ij.2⟩)
          (fun ij hij ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩⟩)
          ?_
          (fun ⟨bi, j⟩ h ↦ ⟨(bi, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩, rfl⟩)
        rintro ⟨bi₁, j₁⟩ _ ⟨bi₂, j₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      rw [hsum]
      calc (2 * C + 1) * p = ∑ _bi : Fin p, (2 * C + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ bi : Fin p, (Finset.univ.filter fun j : Fin (m - 1) ↦ A bi j = true).card :=
            Finset.sum_le_sum fun bi _ ↦ hrow_lb bi
    have hm_sub : m - 1 ≤ m := Nat.sub_le m 1
    have hC_pos : 1 ≤ C := by
      have hK1 : 1 ≤ K := by dsimp only [K]; omega
      have hKsq : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK1
      have hblk : 1 ≤ mtBlockSize K := by dsimp only [mtBlockSize]; omega
      have hhalf : 1 ≤ mtHalfConst K := Nat.mul_pos hblk (by omega)
      dsimp only [C, mtConst]; omega
    have hCp : C * p + p ≤ C * m := by
      have h1 : (2 * C + 1) * p ≤ C * (p + (m - 1)) := hlower.trans hupper
      have h2 : C * (p + (m - 1)) ≤ C * (p + m) := Nat.mul_le_mul_left C (by omega)
      have h3 : (2 * C + 1) * p = C * p + (C * p + p) := by ring
      have h4 : C * (p + m) = C * p + C * m := by ring
      omega
    have hp_le : p ≤ m := by
      by_contra hgt
      have h1 : m + 1 ≤ p := by omega
      have h2 : C * (m + 1) ≤ C * p := Nat.mul_le_mul_left C h1
      have h3 : C * (m + 1) = C * m + C := by ring
      omega
    have hN_lt : N < (p + 1) * B := by
      have hdiv : B * p + N % B = N := Nat.div_add_mod N B
      have hmod : N % B < B := Nat.mod_lt N (by omega)
      have hmul : (p + 1) * B = B * p + B := by ring
      omega
    have hmul_le : (p + 1) * B ≤ (m + 1) * B := Nat.mul_le_mul_right B (by omega)
    have h2m : (m + 1) * B ≤ 2 * m * B := by
      have hm1 : m + 1 ≤ 2 * m := by omega
      exact Nat.mul_le_mul_right B hm1
    have hcomm : 2 * m * B = 2 * B * m := by ring
    change N ≤ 2 * B * m
    omega

end MixedMinorFree

end

end Papers.arxiv_2606_09785
