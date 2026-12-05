module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sharp Bounds for
   Graph-Codes Avoiding Complete Bipartite Differences", arXiv:2610.35136 (v1),
   https://arxiv.org/abs/2610.35136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.FranklFuredi
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_35136.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for Complete Bipartite Graph-Codes

This module proves the translation-averaging lemma and all upper bounds from Sections 2.1 and 3
of `arXiv:2610.35136v1` under standard Lean axioms.

## Main declarations

* `graphCodeDensity_le_div_card_of_forall_inter`,
  `graphCodeDensity_le_div_card_of_forall_inter_nat`: translation-averaging lemma
  (Lemma 2.1).
* `graphCodeDensity_even_le`, `graphCodeDensity_even_isBigO_inv_pow`,
  `graphCodeDensity_even_isBigO`: exact and asymptotic upper bounds when at least one part size is
  even (Proposition 3.1).
* `edgeParityMap`, `evenEdgeCode`: the even-edge-count binary parity-check hyperplane.
* `graphCodeDensity_odd_odd_eq_half`, `linearGraphCodeDensity_odd_odd_eq_half`,
  `minLinearCodimension_odd_odd_eq_one`: exact `1 / 2` density and codimension `1` when both parts
  are odd (Proposition 3.2).

## Source correspondence

`paper.tex` (`arXiv:2610.35136v1`, Section 2.1 & Section 3):
* Lemma 2.1 (`paper.tex:438-462`)
* Proposition 3.1 (`paper.tex:569-611`)
* Proposition 3.2 (`paper.tex:626-667`)
-/

public section

namespace Papers.arxiv_2610_35136

open scoped symmDiff Filter

/-! ### 1. Translation Averaging (Lemma 2.1) -/

/-- **Translation-averaging lemma (Lemma 2.1)**: if `𝒯` is a nonempty family of graphs on
`Fin n` and every `K_{s,t}`-code `𝒟` satisfies `((𝒟 ∩ 𝒯).card : ℝ) ≤ M`, then
`graphCodeDensity s t n ≤ M / (𝒯.card : ℝ)`. -/
theorem graphCodeDensity_le_div_card_of_forall_inter {s t n : ℕ}
    [DecidableEq (SimpleGraph (Fin n))]
    {𝒯 : Finset (SimpleGraph (Fin n))} (h𝒯 : 𝒯.Nonempty) {M : ℝ}
    (hM : ∀ 𝒟 : Finset (SimpleGraph (Fin n)),
      IsCompleteBipartiteCode s t n 𝒟 → ((𝒟 ∩ 𝒯).card : ℝ) ≤ M) :
    graphCodeDensity s t n ≤ M / (𝒯.card : ℝ) := by
  have h𝒯pos : (0 : ℝ) < (𝒯.card : ℝ) := Nat.cast_pos.mpr h𝒯.card_pos
  have hbound : graphCodeDensity s t n ≤
      (M / (𝒯.card : ℝ) * (2 ^ (n.choose 2) : ℝ)) / (2 ^ (n.choose 2) : ℝ) := by
    refine graphCodeDensity_le_of_forall fun 𝒞 h𝒞 ↦ ?_
    have hsum_nat :
        ∑ X : SimpleGraph (Fin n), ((𝒞.image (· ∆ X)) ∩ 𝒯).card = 𝒯.card * 𝒞.card := by
      have hLHS :
          ∑ X : SimpleGraph (Fin n), ((𝒞.image (· ∆ X)) ∩ 𝒯).card =
            ∑ X : SimpleGraph (Fin n), ∑ T ∈ 𝒯, if T ∈ 𝒞.image (· ∆ X) then 1 else 0 := by
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [← Finset.card_filter]
        congr 1
        ext T
        simp [Finset.mem_inter, Finset.mem_filter, and_comm]
      rw [hLHS, Finset.sum_comm]
      have hinner : ∀ T ∈ 𝒯,
          (∑ X : SimpleGraph (Fin n), if T ∈ 𝒞.image (· ∆ X) then 1 else 0) = 𝒞.card := by
        intro T _
        have hiff : ∀ X : SimpleGraph (Fin n),
            (T ∈ 𝒞.image (· ∆ X)) ↔ (T ∆ X ∈ 𝒞) := by
          intro X
          rw [Finset.mem_image]
          constructor
          · rintro ⟨G, hG, hGX⟩
            have hTX : T ∆ X = G := by
              rw [← hGX, symmDiff_assoc, symmDiff_self, symmDiff_bot]
            rwa [hTX]
          · intro hTX
            refine ⟨T ∆ X, hTX, ?_⟩
            rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
        have hcongr :
            (∑ X : SimpleGraph (Fin n), if T ∈ 𝒞.image (· ∆ X) then 1 else 0) =
              ∑ X : SimpleGraph (Fin n), if T ∆ X ∈ 𝒞 then 1 else 0 :=
          Finset.sum_congr rfl fun X _ ↦ by simp [hiff X]
        rw [hcongr]
        let e : SimpleGraph (Fin n) ≃ SimpleGraph (Fin n) :=
          { toFun := fun X ↦ T ∆ X
            invFun := fun X ↦ T ∆ X
            left_inv := fun X ↦ by
              dsimp only
              rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
            right_inv := fun X ↦ by
              dsimp only
              rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff] }
        calc ∑ X : SimpleGraph (Fin n), (if T ∆ X ∈ 𝒞 then 1 else 0)
            = ∑ Y : SimpleGraph (Fin n), (if Y ∈ 𝒞 then 1 else 0) :=
                Fintype.sum_equiv e _ (fun Y ↦ if Y ∈ 𝒞 then 1 else 0) (fun _ ↦ rfl)
          _ = (Finset.univ.filter (· ∈ 𝒞)).card := (Finset.card_filter _ _).symm
          _ = 𝒞.card := by simp
      calc ∑ T ∈ 𝒯, ∑ X : SimpleGraph (Fin n), (if T ∈ 𝒞.image (· ∆ X) then 1 else 0)
          = ∑ _T ∈ 𝒯, 𝒞.card := Finset.sum_congr rfl hinner
        _ = 𝒯.card * 𝒞.card := by simp [Finset.sum_const, smul_eq_mul]
    have hsum_real :
        (𝒯.card : ℝ) * (𝒞.card : ℝ) ≤ (2 ^ (n.choose 2) : ℝ) * M := by
      have hcast : (𝒯.card : ℝ) * (𝒞.card : ℝ) =
          ∑ X : SimpleGraph (Fin n), (((𝒞.image (· ∆ X)) ∩ 𝒯).card : ℝ) := by
        exact_mod_cast hsum_nat.symm
      rw [hcast]
      calc ∑ X : SimpleGraph (Fin n), (((𝒞.image (· ∆ X)) ∩ 𝒯).card : ℝ)
          ≤ ∑ _X : SimpleGraph (Fin n), M :=
              Finset.sum_le_sum fun X _ ↦ hM (𝒞.image (· ∆ X)) (h𝒞.translate X)
        _ = (Fintype.card (SimpleGraph (Fin n)) : ℝ) * M := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = (2 ^ (n.choose 2) : ℝ) * M := by
              rw [card_simpleGraph_fin]
              push_cast
              rfl
    calc (𝒞.card : ℝ)
        = ((𝒯.card : ℝ) * (𝒞.card : ℝ)) / (𝒯.card : ℝ) := by
            field_simp [h𝒯pos.ne']
      _ ≤ ((2 ^ (n.choose 2) : ℝ) * M) / (𝒯.card : ℝ) :=
            div_le_div_of_nonneg_right hsum_real h𝒯pos.le
      _ = M / (𝒯.card : ℝ) * (2 ^ (n.choose 2) : ℝ) := by ring
  have h2pow : (2 ^ (n.choose 2) : ℝ) ≠ 0 := by positivity
  rwa [mul_div_cancel_right₀ _ h2pow] at hbound

/-- Natural-number specialization of `graphCodeDensity_le_div_card_of_forall_inter`. -/
theorem graphCodeDensity_le_div_card_of_forall_inter_nat {s t n : ℕ}
    [DecidableEq (SimpleGraph (Fin n))]
    {𝒯 : Finset (SimpleGraph (Fin n))} (h𝒯 : 𝒯.Nonempty) {M : ℕ}
    (hM : ∀ 𝒟 : Finset (SimpleGraph (Fin n)),
      IsCompleteBipartiteCode s t n 𝒟 → (𝒟 ∩ 𝒯).card ≤ M) :
    graphCodeDensity s t n ≤ (M : ℝ) / (𝒯.card : ℝ) :=
  graphCodeDensity_le_div_card_of_forall_inter h𝒯 fun 𝒟 h𝒟 ↦
    Nat.cast_le.mpr (hM 𝒟 h𝒟)

/-! ### 2. Upper Bound When At Least One Part Is Even (Proposition 3.1) -/

/-- **Exact upper bound when one part is even (Proposition 3.1)**: for `u ≥ 1`, `h ≥ 1`, and
`n ≥ u + 2h`,
`graphCodeDensity u (2 * h) n ≤ C_h * (n - u) ^ (h - 1) / (n - u).choose (2 * h - 1)`. -/
theorem graphCodeDensity_even_le {u h n : ℕ} (hu : 1 ≤ u) (hh : 1 ≤ h) (hn : u + 2 * h ≤ n) :
    graphCodeDensity u (2 * h) n ≤
      Finset.franklFurediConst h * ((n - u : ℕ) : ℝ) ^ (h - 1) /
        (((n - u).choose (2 * h - 1) : ℕ) : ℝ) := by
  classical
  have hun : u ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    omega
  obtain ⟨R, _, hRcard⟩ := Finset.exists_subset_card_eq hun
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  let U : Finset (Fin n) := Finset.univ \ R
  have hUcard : U.card = n - u := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_fin, hRcard]
  have hdisj_U : ∀ A ⊆ U, Disjoint R A := by
    intro A hAU
    exact Finset.disjoint_left.mpr fun x hxR hxA ↦ (Finset.mem_sdiff.mp (hAU hxA)).2 hxR
  let 𝒯 : Finset (SimpleGraph (Fin n)) :=
    (U.powersetCard (2 * h - 1)).image (completeBipartiteFinsetGraph R)
  have hinj : Set.InjOn (completeBipartiteFinsetGraph R)
      (↑(U.powersetCard (2 * h - 1)) : Set (Finset (Fin n))) := by
    intro A hA B hB heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
    exact completeBipartiteFinsetGraph_injective_right hRne
      (hdisj_U A hA.1) (hdisj_U B hB.1) heq
  have h𝒯card : 𝒯.card = (n - u).choose (2 * h - 1) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hUcard]
  have hle_U : 2 * h - 1 ≤ n - u := by omega
  have h𝒯ne : 𝒯.Nonempty := by
    rw [← Finset.card_pos, h𝒯card]
    exact Nat.choose_pos hle_U
  have hM : ∀ 𝒟 : Finset (SimpleGraph (Fin n)),
      IsCompleteBipartiteCode u (2 * h) n 𝒟 →
      ((𝒟 ∩ 𝒯).card : ℝ) ≤ Finset.franklFurediConst h * ((n - u : ℕ) : ℝ) ^ (h - 1) := by
    intro 𝒟 h𝒟
    let 𝒜 : Finset (Finset (Fin n)) :=
      (U.powersetCard (2 * h - 1)).filter (fun A ↦ completeBipartiteFinsetGraph R A ∈ 𝒟)
    have h𝒜_sub : ∀ A ∈ 𝒜, A ⊆ U :=
      fun A hA ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
    have h𝒜_unif : ∀ A ∈ 𝒜, A.card = 2 * h - 1 :=
      fun A hA ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    have h𝒜_img : 𝒜.image (completeBipartiteFinsetGraph R) = 𝒟 ∩ 𝒯 := by
      ext G
      simp only [Finset.mem_image, Finset.mem_inter, 𝒯, 𝒜, Finset.mem_filter]
      constructor
      · rintro ⟨A, ⟨hAU, hA𝒟⟩, rfl⟩
        exact ⟨hA𝒟, A, hAU, rfl⟩
      · rintro ⟨hG𝒟, A, hAU, rfl⟩
        exact ⟨A, ⟨hAU, hG𝒟⟩, rfl⟩
    have hinj_𝒜 : Set.InjOn (completeBipartiteFinsetGraph R) (↑𝒜 : Set (Finset (Fin n))) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hcard_eq : (𝒟 ∩ 𝒯).card = 𝒜.card := by
      rw [← h𝒜_img, Finset.card_image_of_injOn hinj_𝒜]
    have h𝒜_inter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card ≠ h - 1 := by
      intro A hA B hB hne hinter
      have hRA : Disjoint R A := hdisj_U A (h𝒜_sub A hA)
      have hRB : Disjoint R B := hdisj_U B (h𝒜_sub B hB)
      have hdiff_card : (A ∆ B).card = 2 * h := by
        have hsd : (A ∆ B).card = (A \ B).card + (B \ A).card := by
          rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
          exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
            (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
        have hAs : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
        have hBs : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
        rw [Finset.inter_comm] at hBs
        have hAc := h𝒜_unif A hA
        have hBc := h𝒜_unif B hB
        omega
      have hGA : completeBipartiteFinsetGraph R A ∈ 𝒟 := (Finset.mem_filter.mp hA).2
      have hGB : completeBipartiteFinsetGraph R B ∈ 𝒟 := (Finset.mem_filter.mp hB).2
      have hGne : completeBipartiteFinsetGraph R A ≠ completeBipartiteFinsetGraph R B :=
        fun h ↦ hne (hinj_𝒜 hA hB h)
      have hsymm := completeBipartiteFinsetGraph_symmDiff_right hRA hRB
      exact (isCompleteBipartiteCode_iff _ _ _ _).mp h𝒟
        _ hGA _ hGB hGne R (A ∆ B) (hRA.symmDiff_right hRB) hRcard hdiff_card hsymm
    have hFF := Finset.franklFuredi_card_le_of_sized_inter_ne hh (hUcard ▸ hle_U)
      h𝒜_sub h𝒜_unif h𝒜_inter
    rw [hUcard] at hFF
    rw [hcard_eq]
    exact hFF
  simpa [h𝒯card] using graphCodeDensity_le_div_card_of_forall_inter h𝒯ne hM

/-- **Asymptotic upper bound (Proposition 3.1, inverse power form)**: for fixed `u, h ≥ 1`,
`graphCodeDensity u (2 * h) n = O(n⁻ʰ)` as `n → ∞`. -/
theorem graphCodeDensity_even_isBigO_inv_pow {u h : ℕ} (hu : 1 ≤ u) (hh : 1 ≤ h) :
    (fun n : ℕ ↦ graphCodeDensity u (2 * h) n) =O[Filter.atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ h)⁻¹) := by
  let k : ℕ := 2 * h - 1
  let C : ℝ := Finset.franklFurediConst h * (k.factorial : ℝ) * (2 : ℝ) ^ k
  refine Asymptotics.IsBigO.of_bound C ?_
  refine Filter.eventually_atTop.mpr ⟨2 * (u + 2 * h), fun n hn ↦ ?_⟩
  have hnu : u + 2 * h ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℕ := n - u
  let a : ℕ := m + 1 - k
  have ha_pos : 1 ≤ a := by omega
  have hn_le_2a : n ≤ 2 * a := by omega
  have hm_choose_pos : (0 : ℝ) < ((m.choose k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchoose_lower :
      (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * ((m.choose k : ℕ) : ℝ) := by
    have h1 : ((a : ℝ) ^ k) / (k.factorial : ℝ) ≤ ((m.choose k : ℕ) : ℝ) := by
      simpa [a] using (Nat.pow_le_choose k m (α := ℝ))
    have h2 : (a : ℝ) ^ k ≤ (k.factorial : ℝ) * ((m.choose k : ℕ) : ℝ) := by
      have hkpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      exact ((div_le_iff₀ hkpos).mp h1).trans_eq (mul_comm _ _)
    have h3 : (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * (a : ℝ) ^ k := by
      calc (n : ℝ) ^ k ≤ (2 * (a : ℝ)) ^ k := by gcongr; exact_mod_cast hn_le_2a
        _ = (2 : ℝ) ^ k * (a : ℝ) ^ k := mul_pow _ _ _
    calc (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * (a : ℝ) ^ k := h3
      _ ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * ((m.choose k : ℕ) : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * ((m.choose k : ℕ) : ℝ) := by ring
  have hrecip : (((m.choose k : ℕ) : ℝ))⁻¹ ≤ (k.factorial : ℝ) * (2 : ℝ) ^ k / (n : ℝ) ^ k := by
    rw [inv_eq_one_div, div_le_div_iff₀ hm_choose_pos (by positivity)]
    linarith [hchoose_lower]
  have hexp : (h - 1) + h = k := by omega
  have hnpow : (n : ℝ) ^ k = (n : ℝ) ^ (h - 1) * (n : ℝ) ^ h := by
    rw [← hexp, pow_add]
  have hFF_nonneg : 0 ≤ Finset.franklFurediConst h := (Finset.franklFurediConst_pos h).le
  have hdensity_le : graphCodeDensity u (2 * h) n ≤ C * ((n : ℝ) ^ h)⁻¹ := by
    have hm_le_n : m ≤ n := Nat.sub_le n u
    calc graphCodeDensity u (2 * h) n
        ≤ Finset.franklFurediConst h * (m : ℝ) ^ (h - 1) * (((m.choose k : ℕ) : ℝ))⁻¹ := by
          rw [← div_eq_mul_inv]
          exact graphCodeDensity_even_le hu hh hnu
      _ ≤ Finset.franklFurediConst h * (n : ℝ) ^ (h - 1) *
            ((k.factorial : ℝ) * (2 : ℝ) ^ k / (n : ℝ) ^ k) := by
          gcongr
      _ = C * ((n : ℝ) ^ h)⁻¹ := by
          dsimp only [C]
          rw [hnpow]
          field_simp [hn_pos.ne']
  have hnonneg : 0 ≤ graphCodeDensity u (2 * h) n := graphCodeDensity_nonneg u (2 * h) n
  have hinv_nonneg : 0 ≤ ((n : ℝ) ^ h)⁻¹ := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hinv_nonneg]
  exact hdensity_le

/-- **Asymptotic upper bound (Proposition 3.1, real-exponent form)**: for fixed `u, h ≥ 1`,
`graphCodeDensity u (2 * h) n = O(n ^ (-h : ℝ))` as `n → ∞`. -/
theorem graphCodeDensity_even_isBigO {u h : ℕ} (hu : 1 ≤ u) (hh : 1 ≤ h) :
    (fun n : ℕ ↦ graphCodeDensity u (2 * h) n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(h : ℝ))) := by
  simpa only [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast] using
    graphCodeDensity_even_isBigO_inv_pow hu hh

/-! ### 3. Exact `1 / 2` Density When Both Parts Are Odd (Proposition 3.2) -/

/-- The binary parity-check functional summing all edge-indicator coordinates over `ZMod 2`. -/
noncomputable def edgeParityMap (n : ℕ) : (NonDiagEdge n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ e : NonDiagEdge n, v e
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

@[simp]
theorem edgeParityMap_apply (n : ℕ) (v : NonDiagEdge n → ZMod 2) :
    edgeParityMap n v = ∑ e : NonDiagEdge n, v e := by
  dsimp [edgeParityMap]

/-- The binary linear code of simple graphs on `Fin n` having an even number of edges, defined as
the kernel of `edgeParityMap n`. -/
noncomputable def evenEdgeCode (n : ℕ) : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n) :=
  LinearMap.ker (edgeParityMap n)

theorem evenEdgeCode_def (n : ℕ) :
    evenEdgeCode n = LinearMap.ker (edgeParityMap n) := by
  dsimp [evenEdgeCode]

@[simp]
theorem mem_evenEdgeCode_iff (n : ℕ) (v : NonDiagEdge n → ZMod 2) :
    v ∈ evenEdgeCode n ↔ edgeParityMap n v = 0 := by
  rw [evenEdgeCode_def]
  exact LinearMap.mem_ker

/-- The edge parity functional evaluates on a graph's indicator vector to its edge count modulo
`2`. -/
theorem edgeParityMap_edgeVecEquiv (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgeParityMap n (edgeVecEquiv n G) = (G.edgeFinset.card : ZMod 2) := by
  classical
  rw [edgeParityMap_apply]
  have hsum :
      ∑ e : NonDiagEdge n, edgeVecEquiv n G e =
        ∑ e : NonDiagEdge n, if e.1 ∈ G.edgeSet then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun e _ ↦ edgeVecEquiv_apply G e
  rw [hsum, Finset.sum_boole]
  congr 1
  have himg :
      (Finset.univ.filter (fun e : NonDiagEdge n ↦ e.1 ∈ G.edgeSet)).image Subtype.val =
        G.edgeFinset := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨⟨e', _⟩, he', rfl⟩
      exact he'
    · intro he
      have hnotdiag : ¬ e.IsDiag := by
        induction e using Sym2.ind with
        | _ u v =>
          rw [Sym2.mk_isDiag_iff]
          exact G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp he)
      exact ⟨⟨e, hnotdiag⟩, he, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

/-- A graph on `Fin n` belongs to `codeGraphs (evenEdgeCode n)` iff it has an even number of
edges. -/
theorem mem_codeGraphs_evenEdgeCode_iff (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G ∈ codeGraphs (evenEdgeCode n) ↔ Even G.edgeFinset.card := by
  rw [mem_codeGraphs_iff, mem_evenEdgeCode_iff, edgeParityMap_edgeVecEquiv,
    ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- For `n ≥ 2`, the even-edge parity-check hyperplane `evenEdgeCode n` has codimension `1`. -/
theorem linearCodeCodim_evenEdgeCode {n : ℕ} (hn : 2 ≤ n) :
    linearCodeCodim (evenEdgeCode n) = 1 := by
  classical
  have he₀ : ¬ (s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))).IsDiag := by
    rw [Sym2.mk_isDiag_iff]
    intro h
    have hv : (⟨0, by omega⟩ : Fin n).1 = (⟨1, by omega⟩ : Fin n).1 := congrArg Fin.val h
    dsimp at hv
    omega
  let e₀ : NonDiagEdge n := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), he₀⟩
  let v₀ : NonDiagEdge n → ZMod 2 := Pi.single e₀ 1
  have hv₀ : edgeParityMap n v₀ = 1 := by
    rw [edgeParityMap_apply]
    simp [v₀, Pi.single_apply]
  have hrange : LinearMap.range (edgeParityMap n) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨c • v₀, ?_⟩
    rw [map_smul, hv₀, smul_eq_mul, mul_one]
  have hrange_finrank : Module.finrank (ZMod 2) (LinearMap.range (edgeParityMap n)) = 1 := by
    rw [hrange, finrank_top, CommSemiring.finrank_self]
  have hrank := LinearMap.finrank_range_add_finrank_ker (edgeParityMap n)
  rw [hrange_finrank, finrank_edgeSpace] at hrank
  rw [linearCodeCodim_def, evenEdgeCode_def]
  omega

/-- When `s` and `t` are odd, `codeGraphs (evenEdgeCode n)` is a `K_{s,t}`-code. -/
theorem isCompleteBipartiteCode_evenEdgeCode {s t n : ℕ} (hs : Odd s) (ht : Odd t) :
    IsCompleteBipartiteCode s t n (codeGraphs (evenEdgeCode n)) := by
  classical
  rw [isCompleteBipartiteCode_codeGraphs_iff hs.pos ht.pos]
  intro A B hAB hA hB hmem
  rw [mem_codeGraphs_evenEdgeCode_iff] at hmem
  rw [card_edgeFinset_completeBipartiteFinsetGraph hAB, hA, hB] at hmem
  exact (Nat.not_even_iff_odd.mpr (hs.mul ht)) hmem

/-- General `1 / 2` upper bound by pairing `G` with `G ∆ K_{A,B}` whenever `s, t ≥ 1` and
`s + t ≤ n`. -/
theorem graphCodeDensity_le_half_of_pos {s t n : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : s + t ≤ n) :
    graphCodeDensity s t n ≤ 1 / 2 := by
  classical
  have hsn : s ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    omega
  obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq hsn
  have htn : t ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin, hAcard]
    omega
  obtain ⟨B, hBU, hBcard⟩ := Finset.exists_subset_card_eq htn
  have hAB : Disjoint A B :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦ (Finset.mem_sdiff.mp (hBU hxB)).2 hxA
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  let H : SimpleGraph (Fin n) := completeBipartiteFinsetGraph A B
  have hHne : H ≠ ⊥ := completeBipartiteFinsetGraph_ne_bot hAne hBne hAB
  have hbound : graphCodeDensity s t n ≤
      ((1 / 2 : ℝ) * (2 ^ (n.choose 2) : ℝ)) / (2 ^ (n.choose 2) : ℝ) := by
    refine graphCodeDensity_le_of_forall fun 𝒞 h𝒞 ↦ ?_
    have hinj : Function.Injective (fun G : SimpleGraph (Fin n) ↦ G ∆ H) := by
      intro G₁ G₂ heq
      have h1 := congrArg (· ∆ H) heq
      simpa [symmDiff_assoc, symmDiff_self, symmDiff_bot] using h1
    have hdisj : Disjoint 𝒞 (𝒞.image (· ∆ H)) := by
      rw [Finset.disjoint_left]
      intro G hG hGimg
      obtain ⟨G', hG', hG'eq⟩ := Finset.mem_image.mp hGimg
      have hdiff : G' ∆ G = H := by
        rw [← hG'eq, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
      by_cases hGG' : G' = G
      · rw [hGG', symmDiff_self] at hdiff
        exact hHne hdiff.symm
      · exact (isCompleteBipartiteCode_iff _ _ _ _).mp h𝒞
          G' hG' G hG hGG' A B hAB hAcard hBcard hdiff
    have hunion_le : (𝒞 ∪ 𝒞.image (· ∆ H)).card ≤ 2 ^ (n.choose 2) :=
      (Finset.card_le_univ _).trans_eq (card_simpleGraph_fin n)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj] at hunion_le
    have hreal : (2 : ℝ) * (𝒞.card : ℝ) ≤ (2 ^ (n.choose 2) : ℝ) := by
      exact_mod_cast (by omega : 2 * 𝒞.card ≤ 2 ^ (n.choose 2))
    linarith
  have h2pow : (2 ^ (n.choose 2) : ℝ) ≠ 0 := by positivity
  rwa [mul_div_cancel_right₀ _ h2pow] at hbound

/-- **Exact density for odd–odd parts (Proposition 3.2)**: for odd `s, t` and `n ≥ s + t`,
`graphCodeDensity s t n = 1 / 2`. -/
theorem graphCodeDensity_odd_odd_eq_half {s t n : ℕ} (hs : Odd s) (ht : Odd t) (hn : s + t ≤ n) :
    graphCodeDensity s t n = 1 / 2 := by
  have hn2 : 2 ≤ n := by have := hs.pos; have := ht.pos; omega
  have hupper : graphCodeDensity s t n ≤ 1 / 2 :=
    graphCodeDensity_le_half_of_pos hs.pos ht.pos hn
  have hcode : IsCompleteBipartiteCode s t n (codeGraphs (evenEdgeCode n)) :=
    isCompleteBipartiteCode_evenEdgeCode hs ht
  have hcodim : minLinearCodimension s t n ≤ 1 :=
    (minLinearCodimension_le_of_linearCode hcode).trans_eq (linearCodeCodim_evenEdgeCode hn2)
  have hlower : 1 / 2 ≤ linearGraphCodeDensity s t n := by
    have h := minLinearCodimension_le_iff_inv_pow_le.mp hcodim
    simpa using h
  exact le_antisymm hupper (hlower.trans (linearGraphCodeDensity_le_graphCodeDensity s t n))

/-- **Exact linear density for odd–odd parts (Proposition 3.2)**: for odd `s, t` and `n ≥ s + t`,
`linearGraphCodeDensity s t n = 1 / 2`. -/
theorem linearGraphCodeDensity_odd_odd_eq_half {s t n : ℕ} (hs : Odd s) (ht : Odd t)
    (hn : s + t ≤ n) :
    linearGraphCodeDensity s t n = 1 / 2 := by
  have hn2 : 2 ≤ n := by have := hs.pos; have := ht.pos; omega
  have hupper : linearGraphCodeDensity s t n ≤ 1 / 2 :=
    (linearGraphCodeDensity_le_graphCodeDensity s t n).trans_eq
      (graphCodeDensity_odd_odd_eq_half hs ht hn)
  have hcode : IsCompleteBipartiteCode s t n (codeGraphs (evenEdgeCode n)) :=
    isCompleteBipartiteCode_evenEdgeCode hs ht
  have hcodim : minLinearCodimension s t n ≤ 1 :=
    (minLinearCodimension_le_of_linearCode hcode).trans_eq (linearCodeCodim_evenEdgeCode hn2)
  have hlower : 1 / 2 ≤ linearGraphCodeDensity s t n := by
    have h := minLinearCodimension_le_iff_inv_pow_le.mp hcodim
    simpa using h
  exact le_antisymm hupper hlower

/-- **Minimum linear codimension for odd–odd parts (Proposition 3.2)**: for odd `s, t` and
`n ≥ s + t`, `minLinearCodimension s t n = 1`. -/
theorem minLinearCodimension_odd_odd_eq_one {s t n : ℕ} (hs : Odd s) (ht : Odd t)
    (hn : s + t ≤ n) :
    minLinearCodimension s t n = 1 := by
  have hn2 : 2 ≤ n := by have := hs.pos; have := ht.pos; omega
  have hle : minLinearCodimension s t n ≤ 1 :=
    (minLinearCodimension_le_of_linearCode (isCompleteBipartiteCode_evenEdgeCode hs ht)).trans_eq
      (linearCodeCodim_evenEdgeCode hn2)
  have hge : 1 ≤ minLinearCodimension s t n := by
    refine linearGraphCodeDensity_le_inv_pow_iff.mp ?_
    rw [linearGraphCodeDensity_odd_odd_eq_half hs ht hn]
    norm_num
  exact le_antisymm hle hge

end Papers.arxiv_2610_35136
