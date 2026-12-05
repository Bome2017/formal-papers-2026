module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, "Unrestricted Boolean
   Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places,
   Hasse Jets, and the Failure of Nonlinear Feedback", arXiv:2608.30238,
   https://arxiv.org/abs/2608.30238. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30238.RankTwoHankel
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Eight-Gate Flag Normalization, Quadratic Lower Bound, and Shared Exterior Tools

Formalizes Section 5 of the paper together with two foundational tools reused across Sections 6--8:

* **Quadratic eight-gate lower bound for `n = 4`** (`no_eight_decomposable_span_T4`): no eight
  decomposable `2`-forms span `T4` (proved unconditionally via the hyperplane weight-`≤ 2` counting
  obstruction `16, 18, 22, 28 > 15` against **Lemma `lem:ranktwo`**).
* **Lemma `lem:normalized`** (`exists_normalized_eight_flag`): normalizing any hypothetical
  eight-AND circuit for `Mul_4` to gates `0, 1, 2 = r_0, r_1, r_∞`, unique non-useful seed gate `3`,
  and useful suffix gates `4, 5, 6, 7`.
* **Lemma `lem:highnonzero`** (`seed_highPart_ne_zero`): the seed of a normalized eight-AND
  circuit has nonzero high part `π_{≥ 3}(g) ≠ 0`.
* Direct sum of rational-place cubic spaces `I_0 ⊕ I_1 ⊕ I_∞` (`cubic_rationalPlace_direct_sum`).
* The `(a_0, b_0)`-slice algebra homomorphism `slice0 : BoolANF (Fin 8) →ₐ[ZMod 2] BoolANF (Fin 6)`.
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF
open scoped Matrix

/-! ## Unconditional quadratic eight-gate lower bound for `n = 4` -/

section QuadraticLowerBound4

private theorem finrank_R4_le_three : Module.finrank (ZMod 2) R4 ≤ 3 := by
  classical
  rw [R4_eq_span]
  calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({r0, r1, rInf} : Set (BoolANF (Fin 8))))
      ≤ ({r0, r1, rInf} : Finset (BoolANF (Fin 8))).card := by
        simpa [Finset.coe_insert, Finset.coe_singleton] using
          finrank_span_le_card (R := ZMod 2) ({r0, r1, rInf} : Set (BoolANF (Fin 8)))
    _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)

private theorem finrank_T4 : Module.finrank (ZMod 2) T4 = 7 :=
  finrank_mulTargetSpace 4

private theorem a4_mem_affSpace (i : Fin 4) : a4 i ∈ affSpace (Fin 8) := by
  rw [a4_eq_var]; exact var_mem_affSpace _

private theorem b4_mem_affSpace (j : Fin 4) : b4 j ∈ affSpace (Fin 8) := by
  rw [b4_eq_var]; exact var_mem_affSpace _

/-- Every 7-dimensional subspace `C` of `Fin 8 → ZMod 2` is the orthogonal hyperplane
`{x | a ⬝ᵥ x = 0}` of a nonzero vector `a : Fin 8 → ZMod 2`. -/
private theorem exists_hyperplane_of_finrank_seven
    (C : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hC : Module.finrank (ZMod 2) C = 7) :
    ∃ a : Fin 8 → ZMod 2, a ≠ 0 ∧ ∀ x : Fin 8 → ZMod 2, x ∈ C ↔ a ⬝ᵥ x = 0 := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) C hC
  let ψ : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2) :=
    { toFun := fun a i ↦ a ⬝ᵥ (b i).1
      map_add' := fun a₁ a₂ ↦ by funext i; simp [add_dotProduct]
      map_smul' := fun c a ↦ by funext i; simp [smul_dotProduct] }
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker ψ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hdom : Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 := by simp
    have hcod : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ 7 := by
      calc Module.finrank (ZMod 2) (LinearMap.range ψ)
          ≤ Module.finrank (ZMod 2) (Fin 7 → ZMod 2) := Submodule.finrank_le _
        _ = 7 := by simp
    omega
  have hker_ne : LinearMap.ker ψ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨a, ha_ne, ?_⟩
  let φa : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ a ⬝ᵥ x
      map_add' := fun x y ↦ by simp [dotProduct_add]
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hC_le : C ≤ LinearMap.ker φa := by
    intro x hx
    change a ⬝ᵥ x = 0
    have hrepr := congr_arg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at hrepr
    dsimp only at hrepr
    rw [← hrepr, dotProduct_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Submodule.coe_smul_of_tower, dotProduct_smul, smul_eq_mul]
    have hi : a ⬝ᵥ (b i).1 = 0 := congr_fun (LinearMap.mem_ker.mp ha_mem) i
    rw [hi, mul_zero]
  have hsurj : LinearMap.range φa = ⊤ := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ha_ne
    simp only [Pi.zero_apply] at hk
    have hk1 : a k = 1 := by generalize a k = z at hk ⊢; revert hk; decide +revert
    rw [eq_top_iff]
    intro c _
    refine ⟨c • Pi.single k 1, ?_⟩
    change a ⬝ᵥ (c • Pi.single k 1) = c
    rw [dotProduct_smul, dotProduct_single, mul_one, hk1, smul_eq_mul, mul_one]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φa) = 7 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φa
    have hdom : Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 := by simp
    have htop : Module.finrank (ZMod 2) (LinearMap.range φa) = 1 := by
      rw [hsurj, finrank_top, Module.finrank_self]
    omega
  have hEq : C = LinearMap.ker φa :=
    Submodule.eq_of_le_of_finrank_le hC_le (by rw [hC, hker_dim])
  intro x
  rw [hEq, LinearMap.mem_ker]; rfl

/-- **Unconditional Quadratic 8-Gate Lower Bound for `n = 4`**:
no eight decomposable `2`-forms in `BoolANF (Fin 8)` span `T4`. -/
theorem no_eight_decomposable_span_T4 (ω : Fin 8 → BoolANF (Fin 8))
    (hdec : ∀ k : Fin 8, IsDecomposable (ω k)) :
    ¬ (T4 ≤ Submodule.span (ZMod 2) (Set.range ω)) := by
  classical
  intro hspan
  let φ : (Fin 8 → ZMod 2) →ₗ[ZMod 2] BoolANF (Fin 8) :=
    { toFun := fun x ↦ ∑ k : Fin 8, x k • ω k
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.smul_sum, smul_smul] }
  have hrange : LinearMap.range φ = Submodule.span (ZMod 2) (Set.range ω) := by
    ext f
    simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; rfl
  have hT_le : T4 ≤ LinearMap.range φ := hrange ▸ hspan
  by_cases hinj : Function.Injective φ
  · -- `φ` is injective: `C := T4.comap φ` is a 7-dimensional hyperplane `a ⬝ᵥ x = 0` in `𝔽₂⁸`.
    let C : Submodule (ZMod 2) (Fin 8 → ZMod 2) := T4.comap φ
    have hC_map : C.map φ = T4 := by
      rw [Submodule.map_comap_eq, inf_eq_right.mpr hT_le]
    have hC_dim : Module.finrank (ZMod 2) C = 7 := by
      have hfin := (LinearEquiv.ofInjective (φ.comp C.subtype)
        (hinj.comp (Submodule.injective_subtype C))).finrank_eq
      have hr : LinearMap.range (φ.comp C.subtype) = C.map φ := by
        ext y; simp [Submodule.mem_map]
      rw [hr, hC_map, finrank_T4] at hfin
      exact hfin
    obtain ⟨a, _, ha_iff⟩ := exists_hyperplane_of_finrank_seven C hC_dim
    let S0 : Finset (Fin 8) := Finset.univ.filter (fun k ↦ a k = 0)
    let S1 : Finset (Fin 8) := Finset.univ.filter (fun k ↦ a k = 1)
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro k hk0 hk1
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hk1
      rw [hk0] at hk1; exact absurd hk1 (by decide)
    have hunion01 : S0 ∪ S1 = Finset.univ := by
      ext k; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      generalize a k = z; decide +revert
    have hsum_card : S0.card + S1.card = 8 := by
      rw [← Finset.card_union_of_disjoint hdisj01, hunion01, Finset.card_univ, Fintype.card_fin]
    -- Weight-1 vectors in `S0` map injectively to nonzero decomposable forms in `T4` (`≤ 3`).
    have hS0_le : S0.card ≤ 3 := by
      have hmaps : S0.image (fun k ↦ ω k) ⊆ ({r0, r1, rInf} : Finset (BoolANF (Fin 8))) := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨k, hk, rfl⟩
        have hak : a k = 0 := (Finset.mem_filter.mp hk).2
        have hpk_C : Pi.single k (1 : ZMod 2) ∈ C := by
          rw [ha_iff, dotProduct_single, mul_one]; exact hak
        have hφk : φ (Pi.single k 1) = ω k := by
          change ∑ i : Fin 8, (Pi.single k (1 : ZMod 2) : Fin 8 → ZMod 2) i • ω i = ω k
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [hik]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        have hωT : ω k ∈ T4 := hφk ▸ hpk_C
        have hωne : ω k ≠ 0 := by
          intro hz
          have h0 : φ (Pi.single k 1) = φ 0 := by rw [hφk, hz, map_zero]
          have h1 := congr_fun (hinj h0) k
          simp at h1
        rcases rankOne_target_nonzero hωT hωne (hdec k) with h | h | h <;> simp [h]
      have hinj_k : Set.InjOn (fun k : Fin 8 ↦ ω k) (S0 : Set (Fin 8)) := by
        intro i _ j _ hij
        have hφij : φ (Pi.single i 1) = φ (Pi.single j 1) := by
          have hi : φ (Pi.single i 1) = ω i := by
            change ∑ k : Fin 8, (Pi.single i (1 : ZMod 2) : Fin 8 → ZMod 2) k • ω k = ω i
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [hki]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
          have hj : φ (Pi.single j 1) = ω j := by
            change ∑ k : Fin 8, (Pi.single j (1 : ZMod 2) : Fin 8 → ZMod 2) k • ω k = ω j
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj]
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
          dsimp only at hij; rw [hi, hj, hij]
        have hpi := congr_fun (hinj hφij) i
        by_contra hne
        simp [hne] at hpi
      calc S0.card = (S0.image (fun k ↦ ω k)).card := (Finset.card_image_of_injOn hinj_k).symm
        _ ≤ ({r0, r1, rInf} : Finset (BoolANF (Fin 8))).card := Finset.card_le_card hmaps
        _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    -- Every nonzero weight-`≤ 2` vector in `C` maps injectively to a nonzero rank-`≤ 2` target.
    let V1 : Finset (Fin 8 → ZMod 2) := S0.image (fun k ↦ Pi.single k 1)
    let V20 : Finset (Fin 8 → ZMod 2) :=
      (S0.powersetCard 2).image (fun P ↦ ∑ k ∈ P, Pi.single k (1 : ZMod 2))
    let V21 : Finset (Fin 8 → ZMod 2) :=
      (S1.powersetCard 2).image (fun P ↦ ∑ k ∈ P, Pi.single k (1 : ZMod 2))
    let W2 : Finset (Fin 8 → ZMod 2) := V1 ∪ (V20 ∪ V21)
    have hsupp_sum : ∀ (P : Finset (Fin 8)) (i : Fin 8),
        (∑ k ∈ P, Pi.single k (1 : ZMod 2)) i = if i ∈ P then 1 else 0 := by
      intro P i
      rw [Finset.sum_apply]
      by_cases hi : i ∈ P
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hnot; exact absurd hi hnot
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k hk
        have hne : i ≠ k := fun h ↦ hi (h ▸ hk)
        simp [hne]
    have hV1_card : V1.card = S0.card := by
      refine Finset.card_image_of_injOn fun i _ j _ hij ↦ ?_
      by_contra hne
      have := congr_fun hij i; simp [hne] at this
    have hV20_card : V20.card = S0.card.choose 2 := by
      rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
      intro P _ Q _ hPQ
      ext i
      have hi := congr_fun hPQ i
      dsimp only at hi
      rw [hsupp_sum, hsupp_sum] at hi
      by_cases hP : i ∈ P <;> by_cases hQ : i ∈ Q <;> simp [hP, hQ] at hi ⊢
    have hV21_card : V21.card = S1.card.choose 2 := by
      rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
      intro P _ Q _ hPQ
      ext i
      have hi := congr_fun hPQ i
      dsimp only at hi
      rw [hsupp_sum, hsupp_sum] at hi
      by_cases hP : i ∈ P <;> by_cases hQ : i ∈ Q <;> simp [hP, hQ] at hi ⊢
    have hwt : ∀ (P : Finset (Fin 8)),
        (Finset.univ.filter (fun i : Fin 8 ↦ (∑ k ∈ P, Pi.single k (1 : ZMod 2)) i ≠ 0)) = P := by
      intro P; ext i; simp [hsupp_sum]
    have hdisj_20_21 : Disjoint V20 V21 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨P, hP, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨Q, hQ, heq⟩
      have hPQ : Q = P := by rw [← hwt Q, ← hwt P, heq]
      rw [Finset.mem_powersetCard] at hP hQ
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
      exact Finset.disjoint_left.mp hdisj01 (hP.1 (hPQ ▸ hk)) (hQ.1 hk)
    have hdisj_1_2 : Disjoint V1 (V20 ∪ V21) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨k, _, rfl⟩
      have hcard1 : (Finset.univ.filter (fun i : Fin 8 ↦
          (Pi.single k (1 : ZMod 2) : Fin 8 → ZMod 2) i ≠ 0)).card = 1 := by
        have : Finset.univ.filter (fun i : Fin 8 ↦
            (Pi.single k (1 : ZMod 2) : Fin 8 → ZMod 2) i ≠ 0) = {k} := by
          ext i; simp [Pi.single_apply]
        rw [this, Finset.card_singleton]
      rcases Finset.mem_union.mp hx2 with h20 | h21
      · rcases Finset.mem_image.mp h20 with ⟨P, hP, heq⟩
        rw [← heq, hwt P, (Finset.mem_powersetCard.mp hP).2] at hcard1; omega
      · rcases Finset.mem_image.mp h21 with ⟨P, hP, heq⟩
        rw [← heq, hwt P, (Finset.mem_powersetCard.mp hP).2] at hcard1; omega
    have hW2_card : W2.card = S0.card + S0.card.choose 2 + S1.card.choose 2 := by
      dsimp only [W2]
      rw [Finset.card_union_of_disjoint hdisj_1_2, Finset.card_union_of_disjoint hdisj_20_21,
        hV1_card, hV20_card, hV21_card, add_assoc]
    have hW2_ge : 16 ≤ W2.card := by
      rw [hW2_card]
      have h0 : S0.card ≤ 3 := hS0_le
      have h1 : S1.card = 8 - S0.card := by omega
      rw [h1]
      generalize S0.card = m at h0 ⊢
      interval_cases m <;> decide
    -- Map `W2` injectively into `rankTwoWords.erase 0` (card 15).
    have hW2_le : W2.card ≤ (rankTwoWords.erase 0).card := by
      let cOf : (Fin 8 → ZMod 2) → (Fin 7 → ZMod 2) := fun x ↦
        if hx : x ∈ C then Classical.choose (mem_T4_iff.mp hx) else 0
      have hcOf_spec : ∀ x ∈ C, φ x = targetForm (cOf x) := fun x hx ↦ by
        simp only [cOf, hx, ↓reduceDIte]
        exact Classical.choose_spec (mem_T4_iff.mp hx)
      have hW2_in_C : ∀ x ∈ W2, x ∈ C ∧ x ≠ 0 ∧ altRank (φ x) ≤ 4 := by
        intro x hx
        have hdot_single : ∀ k : Fin 8, a ⬝ᵥ Pi.single k (1 : ZMod 2) = a k := fun k ↦ by
          rw [dotProduct_single, mul_one]
        have hφ_single : ∀ k : Fin 8, φ (Pi.single k 1) = ω k := fun k ↦ by
          change ∑ i : Fin 8, (Pi.single k (1 : ZMod 2) : Fin 8 → ZMod 2) i • ω i = ω k
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [hik]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        have hrk_ω : ∀ k : Fin 8, altRank (ω k) ≤ 2 := fun k ↦ by
          rcases isDecomposable_iff.mp (hdec k) with ⟨u, v, heq⟩
          exact heq ▸ altRank_wedge_linForm_le_two u v
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_image.mp hx1 with ⟨k, hk, rfl⟩
          have hak : a k = 0 := (Finset.mem_filter.mp hk).2
          refine ⟨(ha_iff _).mpr (by rw [hdot_single, hak]), ?_, ?_⟩
          · intro h0; have := congr_fun h0 k; simp at this
          · rw [hφ_single]; exact (hrk_ω k).trans (by omega)
        · rcases Finset.mem_union.mp hx2 with hx20 | hx21
          · rcases Finset.mem_image.mp hx20 with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPsub, hPcard⟩
            obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hPcard
            have hi : a i = 0 := (Finset.mem_filter.mp (hPsub (by simp))).2
            have hj : a j = 0 := (Finset.mem_filter.mp (hPsub (by simp))).2
            rw [Finset.sum_pair hij]
            refine ⟨(ha_iff _).mpr (by
                rw [dotProduct_add, hdot_single, hdot_single, hi, hj, add_zero]),
              ?_, ?_⟩
            · intro h0; have := congr_fun h0 i; simp [hij] at this
            · rw [map_add, hφ_single, hφ_single]
              exact (altRank_add_le _ _).trans (by have := hrk_ω i; have := hrk_ω j; omega)
          · rcases Finset.mem_image.mp hx21 with ⟨P, hP, rfl⟩
            rcases Finset.mem_powersetCard.mp hP with ⟨hPsub, hPcard⟩
            obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hPcard
            have hi : a i = 1 := (Finset.mem_filter.mp (hPsub (by simp))).2
            have hj : a j = 1 := (Finset.mem_filter.mp (hPsub (by simp))).2
            rw [Finset.sum_pair hij]
            refine ⟨(ha_iff _).mpr (by
                rw [dotProduct_add, hdot_single, hdot_single, hi, hj]; decide),
              ?_, ?_⟩
            · intro h0; have := congr_fun h0 i; simp [hij] at this
            · rw [map_add, hφ_single, hφ_single]
              exact (altRank_add_le _ _).trans (by have := hrk_ω i; have := hrk_ω j; omega)
      have hmaps : W2.image cOf ⊆ rankTwoWords.erase 0 := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨x, hxW, rfl⟩
        obtain ⟨hxC, hxne, hrk4⟩ := hW2_in_C x hxW
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hc0
          apply hxne
          apply hinj
          rw [hcOf_spec x hxC, hc0, targetForm_zero, map_zero]
        · rw [← hankel_rank_le_two_iff]
          rw [hcOf_spec x hxC, altRank_targetForm] at hrk4
          omega
      have hinj_c : Set.InjOn cOf (W2 : Set (Fin 8 → ZMod 2)) := by
        intro x hx y hy hxy
        apply hinj
        rw [hcOf_spec x (hW2_in_C x hx).1, hcOf_spec y (hW2_in_C y hy).1, hxy]
      calc W2.card = (W2.image cOf).card := (Finset.card_image_of_injOn hinj_c).symm
        _ ≤ (rankTwoWords.erase 0).card := Finset.card_le_card hmaps
    have h15 : (rankTwoWords.erase 0).card = 15 := card_rankTwoWords_erase_zero
    omega
  · -- `φ` is not injective: `dim (range φ) ≤ 7 = dim T4`, forcing `range φ = T4` and `T4 ≤ R4`.
    have hker_ne : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; exact hinj (LinearMap.ker_eq_bot.mp hbot)
    have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker φ) := by
      obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have h1 : 1 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {x}) := by
        rw [finrank_span_singleton hne]
      have hle : Submodule.span (ZMod 2) {x} ≤ LinearMap.ker φ :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
      exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (Submodule.finrank_mono hle))
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 7 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hdom : Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 := by simp
      omega
    have hEq : T4 = LinearMap.range φ :=
      Submodule.eq_of_le_of_finrank_le hT_le (by rw [finrank_T4]; exact hrange_le)
    have hT_le_R4 : T4 ≤ R4 := by
      rw [hEq, hrange, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hkT : ω k ∈ T4 := hEq ▸ hrange ▸ Submodule.subset_span ⟨k, rfl⟩
      rcases mem_T4_iff.mp hkT with ⟨c, hc⟩
      have hdec_c : IsDecomposable (targetForm c) := hc ▸ hdec k
      rw [hc]
      rcases rankOne_target_iff.mp hdec_c with rfl | rfl | rfl | rfl
      · rw [targetForm_zero]; exact Submodule.zero_mem R4
      · rw [← r0_eq_targetForm]; exact r0_mem_R4
      · rw [← rInf_eq_targetForm]; exact rInf_mem_R4
      · rw [← r1_eq_targetForm]; exact r1_mem_R4
    have h7le3 := (Submodule.finrank_mono hT_le_R4).trans finrank_R4_le_three
    rw [finrank_T4] at h7le3
    omega

end QuadraticLowerBound4

/-! ## Lemmas `lem:normalized` and `lem:highnonzero` -/

section EightGateNormalization

/-- Predicate characterizing a normalized eight-AND circuit flag computing `Mul_4`
(**Lemma `lem:normalized`**): gates `0, 1, 2` output `r_0, r_1, r_∞`, gate `3` is the unique
non-useful seed gate, and gates `4, 5, 6, 7` are all useful. -/
def IsNormalizedEightFlag (F : XorAndFlag 8 8) : Prop :=
  F.Computes (mulBool 4) ∧
  F.gateOut 0 = r0 ∧
  F.gateOut 1 = r1 ∧
  F.gateOut 2 = rInf ∧
  ¬ F.IsUsefulGate T4 3 ∧
  ∀ k : Fin 8, 4 ≤ k.1 → F.IsUsefulGate T4 k

/-- Definitional characterization of `IsNormalizedEightFlag` across module boundaries. -/
theorem isNormalizedEightFlag_iff {F : XorAndFlag 8 8} :
    IsNormalizedEightFlag F ↔
      F.Computes (mulBool 4) ∧
      F.gateOut 0 = r0 ∧
      F.gateOut 1 = r1 ∧
      F.gateOut 2 = rInf ∧
      ¬ F.IsUsefulGate T4 3 ∧
      ∀ k : Fin 8, 4 ≤ k.1 → F.IsUsefulGate T4 k := by
  rfl

/-- Wire space `V_3` of a normalized eight-gate flag equals `Aff + R4`. -/
theorem wireSpace_three_eq_of_normalized {F : XorAndFlag 8 8} (hF : IsNormalizedEightFlag F) :
    F.wireSpace 3 = affSpace (Fin 8) ⊔ R4 := by
  have h1 : F.wireSpace 1 = affSpace (Fin 8) ⊔ Submodule.span (ZMod 2) {r0} := by
    change F.wireSpace ((0 : Fin 8).1 + 1) = _
    rw [F.wireSpace_succ 0]; change F.wireSpace 0 ⊔ _ = _
    rw [F.wireSpace_zero, hF.2.1]
  have h2 : F.wireSpace 2 = affSpace (Fin 8) ⊔ Submodule.span (ZMod 2) {r0, r1} := by
    change F.wireSpace ((1 : Fin 8).1 + 1) = _
    rw [F.wireSpace_succ 1]; change F.wireSpace 1 ⊔ _ = _
    rw [h1, hF.2.2.1, sup_assoc, ← Submodule.span_union]
    congr 2
  have h3 : F.wireSpace 3 = affSpace (Fin 8) ⊔ R4 := by
    change F.wireSpace ((2 : Fin 8).1 + 1) = _
    rw [F.wireSpace_succ 2]; change F.wireSpace 2 ⊔ _ = _
    rw [h2, hF.2.2.2.1, sup_assoc, ← Submodule.span_union, R4_eq_span]
    congr 2; ext x; simp [or_comm, or_left_comm]
  exact h3

/-- **Lemma `lem:normalized`** (*normalized eight-gate form*):
if an eight-AND circuit computes `Mul_4`, there is a normalized eight-AND circuit computing `Mul_4`
whose first three gates are `r_0, r_1, r_∞`, whose fourth gate is the unique non-useful gate, and
whose gates five through eight are all useful. -/
theorem exists_normalized_eight_flag {F : XorAndFlag 8 8} (hF : F.Computes (mulBool 4)) :
    ∃ F' : XorAndFlag 8 8, IsNormalizedEightFlag F' := by
  have hT : T4 ≤ F.finalSpace := (computes_mulBool_iff (n := 4) F).mp hF
  -- Step 1: place `r_0` at gate 0.
  have hr0_not : r0 ∉ affSpace (Fin 8) := by
    intro h
    have hz : r0 = 0 := by
      have : r0 ∈ T4 ⊓ affSpace (Fin 8) := ⟨R4_le_T4 r0_mem_R4, h⟩
      rw [mulTargetSpace_inf_affSpace 4] at this; exact this
    have := targetForm_injective (r0_eq_targetForm.symm.trans (hz.trans targetForm_zero.symm))
    exact absurd (congr_fun this 0) (by decide)
  obtain ⟨j₀, hj₀_in, hj₀_not⟩ := exists_first_entry F (hT (R4_le_T4 r0_mem_R4)) hr0_not
  obtain ⟨F₀a, hL0, hR0, hG0, _, hW0⟩ := firstEntry_replacement F j₀ hj₀_in hj₀_not
    (F.affSpace_le_wireSpace j₀.1 (a4_mem_affSpace 0))
    (F.affSpace_le_wireSpace j₀.1 (b4_mem_affSpace 0)) r0_eq_mul.symm
  obtain ⟨F₁, hF₁_g0, _, hF₁_fin⟩ := commute_affine_gate_to_pos F₀a 0 j₀ (Nat.zero_le _)
    (hL0 ▸ a4_mem_affSpace 0) (hR0 ▸ b4_mem_affSpace 0)
  rw [hG0] at hF₁_g0
  have hF₁_fin' : F₁.finalSpace = F.finalSpace := by
    rw [hF₁_fin, F₀a.finalSpace_eq_wireSpace, F.finalSpace_eq_wireSpace, hW0 8]
  -- Step 2: place `r_1` at gate 1.
  have hV1 : F₁.wireSpace 1 = affSpace (Fin 8) ⊔ Submodule.span (ZMod 2) {r0} := by
    change F₁.wireSpace ((0 : Fin 8).1 + 1) = _
    rw [F₁.wireSpace_succ 0]; change F₁.wireSpace 0 ⊔ _ = _
    rw [F₁.wireSpace_zero, hF₁_g0]
  have hr1_not_V1 : r1 ∉ F₁.wireSpace 1 := by
    rw [hV1]
    intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, z, hz, heq⟩
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    have hdiff : r1 + c • r0 ∈ T4 ⊓ affSpace (Fin 8) := by
      refine ⟨Submodule.add_mem _ (R4_le_T4 r1_mem_R4)
        (Submodule.smul_mem _ _ (R4_le_T4 r0_mem_R4)),
        ?_⟩
      have : r1 + c • r0 = a := by
        rw [← heq, add_assoc, add_self, add_zero]
      rw [this]; exact ha
    rw [mulTargetSpace_inf_affSpace 4] at hdiff
    have hz : r1 + c • r0 = 0 := hdiff
    rw [r1_eq_targetForm, r0_eq_targetForm, ← targetForm_smul, ← targetForm_add] at hz
    have hc := congr_fun (targetForm_injective (hz.trans targetForm_zero.symm)) 1
    simp [r1Vec_apply, r0Vec_apply] at hc
  have hr1_not_aff : r1 ∉ affSpace (Fin 8) := fun h ↦
    hr1_not_V1 (F₁.affSpace_le_wireSpace 1 h)
  obtain ⟨j₁, hj₁_in, hj₁_not⟩ :=
    exists_first_entry F₁ (hF₁_fin' ▸ hT (R4_le_T4 r1_mem_R4)) hr1_not_aff
  have hj₁_ge1 : 1 ≤ j₁.1 := by
    by_contra hlt
    have hj0 : j₁.1 = 0 := by omega
    rw [hj0] at hj₁_in; exact hr1_not_V1 hj₁_in
  obtain ⟨F₁a, hL1, hR1, hG1, hother1, hW1⟩ := firstEntry_replacement F₁ j₁ hj₁_in hj₁_not
    (F₁.affSpace_le_wireSpace j₁.1 (linForm_mem_affSpace A1Vec))
    (F₁.affSpace_le_wireSpace j₁.1 (linForm_mem_affSpace B1Vec)) r1_eq_mul.symm
  obtain ⟨F₂, hF₂_g1, hF₂_lt1, hF₂_fin⟩ := commute_affine_gate_to_pos F₁a 1 j₁ hj₁_ge1
    (hL1 ▸ linForm_mem_affSpace A1Vec) (hR1 ▸ linForm_mem_affSpace B1Vec)
  rw [hG1] at hF₂_g1
  have hF₂_g0 : F₂.gateOut 0 = r0 := by
    have h0ne : (0 : Fin 8) ≠ j₁ := fun h ↦ by rw [← h] at hj₁_ge1; exact absurd hj₁_ge1 (by decide)
    rw [(hF₂_lt1 0 (by decide)).2.2]
    have ho := hother1 0 h0ne
    rw [F₁a.gateOut_eq, ho.1, ho.2, ← F₁.gateOut_eq]; exact hF₁_g0
  have hF₂_fin' : F₂.finalSpace = F.finalSpace := by
    rw [hF₂_fin, F₁a.finalSpace_eq_wireSpace, hW1 8, ← F₁.finalSpace_eq_wireSpace, hF₁_fin']
  -- Step 3: place `r_∞` at gate 2.
  have hV2 : F₂.wireSpace 2 = affSpace (Fin 8) ⊔ Submodule.span (ZMod 2) {r0, r1} := by
    have h21 : F₂.wireSpace 1 = affSpace (Fin 8) ⊔ Submodule.span (ZMod 2) {r0} := by
      change F₂.wireSpace ((0 : Fin 8).1 + 1) = _
      rw [F₂.wireSpace_succ 0]; change F₂.wireSpace 0 ⊔ _ = _
      rw [F₂.wireSpace_zero, hF₂_g0]
    change F₂.wireSpace ((1 : Fin 8).1 + 1) = _
    rw [F₂.wireSpace_succ 1]; change F₂.wireSpace 1 ⊔ _ = _
    rw [h21, hF₂_g1, sup_assoc, ← Submodule.span_union]
    congr 2
  have hrInf_not_V2 : rInf ∉ F₂.wireSpace 2 := by
    rw [hV2]
    intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, z, hz, heq⟩
    rw [Submodule.mem_span_pair] at hz
    obtain ⟨c₀, c₁, rfl⟩ := hz
    have hdiff : rInf + (c₀ • r0 + c₁ • r1) ∈ T4 ⊓ affSpace (Fin 8) := by
      refine ⟨Submodule.add_mem _ (R4_le_T4 rInf_mem_R4) (Submodule.add_mem _
        (Submodule.smul_mem _ _ (R4_le_T4 r0_mem_R4))
        (Submodule.smul_mem _ _ (R4_le_T4 r1_mem_R4))), ?_⟩
      have : rInf + (c₀ • r0 + c₁ • r1) = a := by
        rw [← heq, add_assoc, add_self, add_zero]
      rw [this]; exact ha
    rw [mulTargetSpace_inf_affSpace 4] at hdiff
    have hz : rInf + (c₀ • r0 + c₁ • r1) = 0 := hdiff
    rw [rInf_eq_targetForm, r0_eq_targetForm, r1_eq_targetForm, ← targetForm_smul,
      ← targetForm_smul, ← targetForm_add, ← targetForm_add] at hz
    have he := targetForm_injective (hz.trans targetForm_zero.symm)
    have h1 := congr_fun he 1
    have h6 := congr_fun he 6
    have h1' : c₁ = 0 := by simpa [rInfVec_apply, r0Vec_apply, r1Vec_apply] using h1
    have h6' : (1 : ZMod 2) + c₁ = 0 := by simpa [rInfVec_apply, r0Vec_apply, r1Vec_apply] using h6
    rw [h1'] at h6'; exact absurd h6' (by decide)
  have hrInf_not_aff : rInf ∉ affSpace (Fin 8) := fun h ↦
    hrInf_not_V2 (F₂.affSpace_le_wireSpace 2 h)
  obtain ⟨j₂, hj₂_in, hj₂_not⟩ :=
    exists_first_entry F₂ (hF₂_fin' ▸ hT (R4_le_T4 rInf_mem_R4)) hrInf_not_aff
  have hj₂_ge2 : 2 ≤ j₂.1 := by
    by_contra hlt
    have hle : j₂.1 + 1 ≤ 2 := by omega
    exact hrInf_not_V2 (F₂.wireSpace_mono hle hj₂_in)
  obtain ⟨F₂a, hL2, hR2, hG2, hother2, hW2⟩ := firstEntry_replacement F₂ j₂ hj₂_in hj₂_not
    (F₂.affSpace_le_wireSpace j₂.1 (a4_mem_affSpace 3))
    (F₂.affSpace_le_wireSpace j₂.1 (b4_mem_affSpace 3)) rInf_eq_mul.symm
  obtain ⟨F₃, hF₃_g2, hF₃_lt2, hF₃_fin⟩ := commute_affine_gate_to_pos F₂a 2 j₂ hj₂_ge2
    (hL2 ▸ a4_mem_affSpace 3) (hR2 ▸ b4_mem_affSpace 3)
  rw [hG2] at hF₃_g2
  have hF₃_g0 : F₃.gateOut 0 = r0 := by
    have h0ne : (0 : Fin 8) ≠ j₂ := fun h ↦ by rw [← h] at hj₂_ge2; exact absurd hj₂_ge2 (by decide)
    rw [(hF₃_lt2 0 (by decide)).2.2]
    have ho := hother2 0 h0ne
    rw [F₂a.gateOut_eq, ho.1, ho.2, ← F₂.gateOut_eq]; exact hF₂_g0
  have hF₃_g1 : F₃.gateOut 1 = r1 := by
    have h1ne : (1 : Fin 8) ≠ j₂ := fun h ↦ by rw [← h] at hj₂_ge2; exact absurd hj₂_ge2 (by decide)
    rw [(hF₃_lt2 1 (by decide)).2.2]
    have ho := hother2 1 h1ne
    rw [F₂a.gateOut_eq, ho.1, ho.2, ← F₂.gateOut_eq]; exact hF₂_g1
  have hF₃_fin' : F₃.finalSpace = F.finalSpace := by
    rw [hF₃_fin, F₂a.finalSpace_eq_wireSpace, hW2 8, ← F₂.finalSpace_eq_wireSpace, hF₂_fin']
  have hF₃_comp : F₃.Computes (mulBool 4) := (computes_mulBool_iff (n := 4) F₃).mpr (hF₃_fin' ▸ hT)
  -- Step 4: gate 3 is non-useful (`prop:prefix`), so the other 7 gates are all useful.
  have hV3 : F₃.wireSpace 3 = affSpace (Fin 8) ⊔ R4 := by
    have h31 : F₃.wireSpace 1 = affSpace (Fin 8) ⊔ Submodule.span (ZMod 2) {r0} := by
      change F₃.wireSpace ((0 : Fin 8).1 + 1) = _
      rw [F₃.wireSpace_succ 0]; change F₃.wireSpace 0 ⊔ _ = _
      rw [F₃.wireSpace_zero, hF₃_g0]
    have h32 : F₃.wireSpace 2 = affSpace (Fin 8) ⊔ Submodule.span (ZMod 2) {r0, r1} := by
      change F₃.wireSpace ((1 : Fin 8).1 + 1) = _
      rw [F₃.wireSpace_succ 1]; change F₃.wireSpace 1 ⊔ _ = _
      rw [h31, hF₃_g1, sup_assoc, ← Submodule.span_union]
      congr 2
    change F₃.wireSpace ((2 : Fin 8).1 + 1) = _
    rw [F₃.wireSpace_succ 2]; change F₃.wireSpace 2 ⊔ _ = _
    rw [h32, hF₃_g2, sup_assoc, ← Submodule.span_union, R4_eq_span]
    congr 2; ext x; simp [or_comm, or_left_comm]
  have hnot3 : ¬ F₃.IsUsefulGate T4 3 := by
    rw [XorAndFlag.isUsefulGate_iff, F₃.gateOut_eq]
    have hL3 : F₃.left 3 ∈ affSpace (Fin 8) ⊔ R4 := hV3 ▸ F₃.left_mem_wireSpace 3
    have hR3 : F₃.right 3 ∈ affSpace (Fin 8) ⊔ R4 := hV3 ▸ F₃.right_mem_wireSpace 3
    rw [show (3 : Fin 8).1 = 3 from rfl, hV3]
    exact no_useful_ext_from_R4 hL3 hR3
  have hall_other : ∀ k : Fin 8, 4 ≤ k.1 → F₃.IsUsefulGate T4 k := by
    classical
    let U := Finset.univ.filter (fun k : Fin 8 ↦ k.1 < 8 ∧ F₃.IsUsefulGate T4 k)
    have hU_card : U.card = 7 := by
      have hdim := targetDim_finalSpace_eq_finrank F₃ (hF₃_fin' ▸ hT)
        (mulTargetSpace_inf_affSpace 4)
      change targetDim T4 F₃.finalSpace = Module.finrank (ZMod 2) T4 at hdim
      rw [finrank_T4] at hdim
      have hcnt := targetDim_wireSpace_eq_card_useful T4 F₃ 8 le_rfl
      rw [← F₃.finalSpace_eq_wireSpace, hdim] at hcnt
      convert hcnt.symm
    have hU_sub : U ⊆ (Finset.univ : Finset (Fin 8)).erase 3 := by
      intro k hk
      rw [Finset.mem_erase]
      refine ⟨fun h3 ↦ hnot3 (h3 ▸ (Finset.mem_filter.mp hk).2.2), Finset.mem_univ k⟩
    have hcard_erase : ((Finset.univ : Finset (Fin 8)).erase 3).card = 7 := by decide
    have hEq := Finset.eq_of_subset_of_card_le hU_sub (by rw [hcard_erase, hU_card])
    intro k hk4
    have hkne3 : k ≠ 3 := fun h ↦ by rw [h] at hk4; exact absurd hk4 (by decide)
    have hkU : k ∈ U := hEq ▸ Finset.mem_erase.mpr ⟨hkne3, Finset.mem_univ k⟩
    exact (Finset.mem_filter.mp hkU).2.2
  exact ⟨F₃, hF₃_comp, hF₃_g0, hF₃_g1, hF₃_g2, hnot3, hall_other⟩

/-- **Lemma `lem:highnonzero`** (*the seed has nonzero high part*):
in any normalized eight-AND circuit computing `Mul_4`, the seed `g = F.gateOut 3` has
`highPart 3 g ≠ 0`. -/
theorem seed_highPart_ne_zero {F : XorAndFlag 8 8} (hF : IsNormalizedEightFlag F) :
    highPart 3 (F.gateOut 3) ≠ 0 := by
  intro hzero
  have hg_deg2 : F.gateOut 3 ∈ degLe (Fin 8) 2 := mem_degLe_iff_highPart_eq_zero.mpr hzero
  have hV3_deg : F.wireSpace 3 ≤ degLe (Fin 8) 2 := by
    rw [wireSpace_three_eq_of_normalized hF]
    exact sup_le (degLe_mono (by omega))
      ((R4_le_T4.trans (mulTargetSpace_le_homogSpace 4)).trans (homogSpace_le_degLe 2))
  have hV4_deg : F.wireSpace 4 ≤ degLe (Fin 8) 2 := by
    rw [show (4 : ℕ) = (3 : Fin 8).1 + 1 from rfl, F.wireSpace_succ 3]
    exact sup_le hV3_deg (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg_deg2))
  have hstep_deg : ∀ j : ℕ, 4 ≤ j → j ≤ 8 → F.wireSpace j ≤ degLe (Fin 8) 2 := by
    intro j hj4 hj8
    induction j with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m = 3
      · subst hm3; exact hV4_deg
      · have hm4 : 4 ≤ m := by omega
        have hVm := ih hm4 (by omega)
        let k : Fin 8 := ⟨m, by omega⟩
        have huse := (XorAndFlag.isUsefulGate_iff T4 F k).mp (hF.2.2.2.2.2 k hm4)
        obtain ⟨t, htT, _, v, hv, heq⟩ :=
          (isUsefulExt_iff_exists_target (F.affSpace_le_wireSpace m) (F.gateOut k)).mp huse
        have hgk : F.gateOut k = t + v := by
          rw [← heq, add_assoc, add_self, add_zero]
        have hgk_deg : F.gateOut k ∈ degLe (Fin 8) 2 := by
          rw [hgk]
          exact Submodule.add_mem _ (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 htT))
            (hVm hv)
        rw [show m + 1 = k.1 + 1 from rfl, F.wireSpace_succ k]
        exact sup_le hVm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hgk_deg))
  have hquad : IsQuadraticFlag F := isQuadraticFlag_iff.mpr fun k ↦
    hstep_deg 8 (by omega) le_rfl (F.finalSpace_eq_wireSpace ▸ F.gateOut_mem_finalSpace k)
  obtain ⟨ω, hdec, hspan⟩ := exists_decomposable_span_of_isQuadraticFlag hquad
  have hT_le : T4 ≤ Submodule.span (ZMod 2) (Set.range ω) := by
    intro t ht
    rw [← homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 ht)]
    exact hspan t ((computes_mulBool_iff (n := 4) F).mp hF.1 ht)
  exact no_eight_decomposable_span_T4 ω hdec hT_le

end EightGateNormalization

/-! ## Direct sum of rational-place cubic spaces `I_0 ⊕ I_1 ⊕ I_∞` and `(a_0, b_0)` slices -/

section SharedExteriorTools

/-- **Direct sum of rational-place cubic spaces `I_0 ⊕ I_1 ⊕ I_∞`** (used in Sections 6 and 7):
if `v₀ ∧ r_0 + v₁ ∧ r_1 + v_∞ ∧ r_∞ = 0`, then `v₀ ∈ P_0`, `v₁ ∈ P_1`, and `v_∞ ∈ P_∞`. -/
theorem cubic_rationalPlace_direct_sum {v₀ v₁ vInf : Fin 8 → ZMod 2}
    (h : wedge (linForm v₀) r0 + wedge (linForm v₁) r1 + wedge (linForm vInf) rInf = 0) :
    v₀ ∈ P0 ∧ v₁ ∈ P1 ∧ vInf ∈ PInf := by
  have hcoeff : ∀ (i j k : Fin 8), i ≠ j → i ≠ k → j ≠ k →
      (v₀ i * r0.coeff {j, k} + v₀ j * r0.coeff {i, k} + v₀ k * r0.coeff {i, j}) +
      (v₁ i * r1.coeff {j, k} + v₁ j * r1.coeff {i, k} + v₁ k * r1.coeff {i, j}) +
      (vInf i * rInf.coeff {j, k} + vInf j * rInf.coeff {i, k} + vInf k * rInf.coeff {i, j}) =
        0 := by
    intro i j k hij hik hjk
    have h3 := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff {i, j, k}) h
    rw [add_coeff, add_coeff, zero_coeff,
      wedge_linForm_quad_coeff v₀ hij hik hjk,
      wedge_linForm_quad_coeff v₁ hij hik hjk,
      wedge_linForm_quad_coeff vInf hij hik hjk] at h3
    exact h3
  have hr0_c : ∀ a b : Fin 8, a ≠ b →
      r0.coeff {a, b} = if (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) then 1 else 0 := fun a b _ ↦ by
    rw [r0_eq_mul, a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var, monomial_coeff]
    have hiff : ({a, b} : Finset (Fin 8)) = {0, 4} ↔ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) := by
      fin_cases a <;> fin_cases b <;> decide
    simp [hiff]
  have hrInf_c : ∀ a b : Fin 8, a ≠ b →
      rInf.coeff {a, b} = if (a = 3 ∧ b = 7) ∨ (a = 7 ∧ b = 3) then 1 else 0 := fun a b _ ↦ by
    rw [rInf_eq_mul, a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var, monomial_coeff]
    have hiff : ({a, b} : Finset (Fin 8)) = {3, 7} ↔ (a = 3 ∧ b = 7) ∨ (a = 7 ∧ b = 3) := by
      fin_cases a <;> fin_cases b <;> decide
    simp [hiff]
  have hr1_c : ∀ a b : Fin 8, a ≠ b →
      r1.coeff {a, b} = if (a.1 < 4 ∧ 4 ≤ b.1) ∨ (b.1 < 4 ∧ 4 ≤ a.1) then 1 else 0 := by
    intro a b hab
    have hM : altMatrix r1 a b = r1.coeff {a, b} := by simp [altMatrix_apply, hab]
    by_cases ha : a.1 < 4 <;> by_cases hb : b.1 < 4
    · have h0 := altMatrix_targetForm_aa r1Vec ⟨a.1, ha⟩ ⟨b.1, hb⟩
      rw [← r1_eq_targetForm, hM] at h0
      simp [ha, hb, show ¬ (4 ≤ a.1) by omega, show ¬ (4 ≤ b.1) by omega, h0]
    · have h1 := altMatrix_targetForm_ab r1Vec ⟨a.1, ha⟩ ⟨b.1 - 4, by omega⟩
      have hbeq : (⟨4 + (b.1 - 4), by omega⟩ : Fin 8) = b := Fin.ext (by dsimp; omega)
      rw [← r1_eq_targetForm, hbeq, hM] at h1
      have hval : hankelMatrix r1Vec ⟨a.1, ha⟩ ⟨b.1 - 4, by omega⟩ = 1 := by
        rw [hankelMatrix_apply, r1Vec_apply]
      simp [ha, show 4 ≤ b.1 by omega, h1, hval]
    · have h1 := altMatrix_targetForm_ba r1Vec ⟨b.1, hb⟩ ⟨a.1 - 4, by omega⟩
      have haeq : (⟨4 + (a.1 - 4), by omega⟩ : Fin 8) = a := Fin.ext (by dsimp; omega)
      rw [← r1_eq_targetForm, haeq, hM] at h1
      have hval : hankelMatrix r1Vec ⟨b.1, hb⟩ ⟨a.1 - 4, by omega⟩ = 1 := by
        rw [hankelMatrix_apply, r1Vec_apply]
      simp [hb, show 4 ≤ a.1 by omega, h1, hval]
    · have h0 := altMatrix_targetForm_bb r1Vec ⟨a.1 - 4, by omega⟩ ⟨b.1 - 4, by omega⟩
      have haeq : (⟨4 + (a.1 - 4), by omega⟩ : Fin 8) = a := Fin.ext (by dsimp; omega)
      have hbeq : (⟨4 + (b.1 - 4), by omega⟩ : Fin 8) = b := Fin.ext (by dsimp; omega)
      rw [← r1_eq_targetForm, haeq, hbeq, hM] at h0
      simp [ha, hb, h0]
  have heq_triple : ∀ (i j k : Fin 8), i ≠ j → i ≠ k → j ≠ k →
      (v₀ i * (if (j = 0 ∧ k = 4) ∨ (j = 4 ∧ k = 0) then 1 else 0) +
       v₀ j * (if (i = 0 ∧ k = 4) ∨ (i = 4 ∧ k = 0) then 1 else 0) +
       v₀ k * (if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 1 else 0)) +
      (v₁ i * (if (j.1 < 4 ∧ 4 ≤ k.1) ∨ (k.1 < 4 ∧ 4 ≤ j.1) then 1 else 0) +
       v₁ j * (if (i.1 < 4 ∧ 4 ≤ k.1) ∨ (k.1 < 4 ∧ 4 ≤ i.1) then 1 else 0) +
       v₁ k * (if (i.1 < 4 ∧ 4 ≤ j.1) ∨ (j.1 < 4 ∧ 4 ≤ i.1) then 1 else 0)) +
      (vInf i * (if (j = 3 ∧ k = 7) ∨ (j = 7 ∧ k = 3) then 1 else 0) +
       vInf j * (if (i = 3 ∧ k = 7) ∨ (i = 7 ∧ k = 3) then 1 else 0) +
       vInf k * (if (i = 3 ∧ j = 7) ∨ (i = 7 ∧ j = 3) then 1 else 0)) = 0 := by
    intro i j k hij hik hjk
    have hc := hcoeff i j k hij hik hjk
    rwa [hr0_c j k hjk, hr0_c i k hik, hr0_c i j hij,
      hr1_c j k hjk, hr1_c i k hik, hr1_c i j hij,
      hrInf_c j k hjk, hrInf_c i k hik, hrInf_c i j hij] at hc
  -- Extract linear relations on `v₁` first (triples avoiding `{0,4}` and `{3,7}`).
  have hv1_01 : v₁ 0 + v₁ 1 = 0 := by
    simpa using heq_triple 0 1 5 (by decide) (by decide) (by decide)
  have hv1_02 : v₁ 0 + v₁ 2 = 0 := by
    simpa using heq_triple 0 2 5 (by decide) (by decide) (by decide)
  have hv1_13 : v₁ 1 + v₁ 3 = 0 := by
    simpa using heq_triple 1 3 5 (by decide) (by decide) (by decide)
  have hv1_45 : v₁ 4 + v₁ 5 = 0 := by
    simpa using heq_triple 1 4 5 (by decide) (by decide) (by decide)
  have hv1_46 : v₁ 4 + v₁ 6 = 0 := by
    simpa using heq_triple 1 4 6 (by decide) (by decide) (by decide)
  have hv1_57 : v₁ 5 + v₁ 7 = 0 := by
    simpa using heq_triple 1 5 7 (by decide) (by decide) (by decide)
  have hsum3 : ∀ a b c : ZMod 2, a + b = 0 → b + c = 0 → a + c = 0 := by decide
  have hsum4 : ∀ a b c d : ZMod 2, a + b = 0 → a + c = 0 → b + d = 0 → c + d = 0 := by decide
  -- Now extract `v₀ k = 0` for `k ∈ {1, 2, 3, 5, 6, 7}` using `{0, 4, k}`!
  have hv0_1 : v₀ 1 = 0 := by
    have h1 : v₀ 1 + (v₁ 0 + v₁ 1) = 0 := by
      have := heq_triple 0 4 1 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hv1_01, add_zero] at h1; exact h1
  have hv0_2 : v₀ 2 = 0 := by
    have h1 : v₀ 2 + (v₁ 0 + v₁ 2) = 0 := by
      have := heq_triple 0 4 2 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hv1_02, add_zero] at h1; exact h1
  have hv0_3 : v₀ 3 = 0 := by
    have h1 : v₀ 3 + (v₁ 0 + v₁ 3) = 0 := by
      have := heq_triple 0 4 3 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hsum3 _ _ _ hv1_01 hv1_13, add_zero] at h1; exact h1
  have hv0_5 : v₀ 5 = 0 := by
    have h1 : v₀ 5 + (v₁ 4 + v₁ 5) = 0 := by
      have := heq_triple 0 4 5 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hv1_45, add_zero] at h1; exact h1
  have hv0_6 : v₀ 6 = 0 := by
    have h1 : v₀ 6 + (v₁ 4 + v₁ 6) = 0 := by
      have := heq_triple 0 4 6 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hv1_46, add_zero] at h1; exact h1
  have hv0_7 : v₀ 7 = 0 := by
    have h1 : v₀ 7 + (v₁ 4 + v₁ 7) = 0 := by
      have := heq_triple 0 4 7 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hsum3 _ _ _ hv1_45 hv1_57, add_zero] at h1; exact h1
  -- Extract `vInf k = 0` for `k ∈ {0, 1, 2, 4, 5, 6}` using `{3, 7, k}`!
  have hvI_0 : vInf 0 = 0 := by
    have h1 : vInf 0 + (v₁ 0 + v₁ 3) = 0 := by
      have := heq_triple 3 7 0 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hsum3 _ _ _ hv1_01 hv1_13, add_zero] at h1; exact h1
  have hvI_1 : vInf 1 = 0 := by
    have h1 : vInf 1 + (v₁ 1 + v₁ 3) = 0 := by
      have := heq_triple 3 7 1 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hv1_13, add_zero] at h1; exact h1
  have hvI_2 : vInf 2 = 0 := by
    have h1 : vInf 2 + (v₁ 2 + v₁ 3) = 0 := by
      have := heq_triple 3 7 2 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hsum4 _ _ _ _ hv1_01 hv1_02 hv1_13, add_zero] at h1; exact h1
  have hvI_4 : vInf 4 = 0 := by
    have h1 : vInf 4 + (v₁ 4 + v₁ 7) = 0 := by
      have := heq_triple 3 7 4 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hsum3 _ _ _ hv1_45 hv1_57, add_zero] at h1; exact h1
  have hvI_5 : vInf 5 = 0 := by
    have h1 : vInf 5 + (v₁ 5 + v₁ 7) = 0 := by
      have := heq_triple 3 7 5 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hv1_57, add_zero] at h1; exact h1
  have hvI_6 : vInf 6 = 0 := by
    have h1 : vInf 6 + (v₁ 6 + v₁ 7) = 0 := by
      have := heq_triple 3 7 6 (by decide) (by decide) (by decide)
      simpa [add_assoc, add_comm, add_left_comm] using this
    rw [hsum4 _ _ _ _ hv1_45 hv1_46 hv1_57, add_zero] at h1; exact h1
  have hadd_eq : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [P0_eq_span, Submodule.mem_span_pair]
    refine ⟨v₀ 0, v₀ 4, ?_⟩
    funext k
    fin_cases k <;> simp [aVec_apply, bVec_apply, hv0_1, hv0_2, hv0_3, hv0_5, hv0_6, hv0_7]
  · rw [P1_eq_span, Submodule.mem_span_pair]
    refine ⟨v₁ 0, v₁ 4, ?_⟩
    have h1 : v₁ 1 = v₁ 0 := hadd_eq _ _ hv1_01
    have h2 : v₁ 2 = v₁ 0 := hadd_eq _ _ hv1_02
    have h3 : v₁ 3 = v₁ 0 := hadd_eq _ _ (hsum3 _ _ _ hv1_01 hv1_13)
    have h5 : v₁ 5 = v₁ 4 := hadd_eq _ _ hv1_45
    have h6 : v₁ 6 = v₁ 4 := hadd_eq _ _ hv1_46
    have h7 : v₁ 7 = v₁ 4 := hadd_eq _ _ (hsum3 _ _ _ hv1_45 hv1_57)
    funext k
    fin_cases k <;>
      simp [A1Vec_apply, B1Vec_apply, h1, h2, h3, h5, h6, h7]
  · rw [PInf_eq_span, Submodule.mem_span_pair]
    refine ⟨vInf 3, vInf 7, ?_⟩
    funext k
    fin_cases k <;> simp [aVec_apply, bVec_apply, hvI_0, hvI_1, hvI_2, hvI_4, hvI_5, hvI_6]

/-- Embedding the 6 complementary variables `(a_1, a_2, a_3, b_1, b_2, b_3)` into `Fin 8`
(`0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 5, 4 ↦ 6, 5 ↦ 7`). -/
@[expose] def tailIdx (k : Fin 6) : Fin 8 :=
  if k.1 < 3 then ⟨k.1 + 1, by omega⟩ else ⟨k.1 + 2, by omega⟩

theorem tailIdx_apply (k : Fin 6) : tailIdx k = ![1, 2, 3, 5, 6, 7] k := by fin_cases k <;> decide

/-- Boolean point on `Fin 8` obtained by setting `a_0 := x₀`, `b_0 := y₀`, and the six
complementary variables to `z : Fin 6 → Bool`. -/
def slicePoint (x₀ y₀ : Bool) (z : Fin 6 → Bool) (k : Fin 8) : Bool :=
  if hk0 : k.1 = 0 then x₀
  else if hk4 : k.1 < 4 then z ⟨k.1 - 1, by omega⟩
  else if hk4' : k.1 = 4 then y₀
  else z ⟨k.1 - 2, by omega⟩

/-- The `(a_0, b_0)`-slice algebra homomorphism `slice0 x₀ y₀ : BoolANF (Fin 8) →ₐ[ZMod 2]
BoolANF (Fin 6)`, substituting `a_0 = x₀` and `b_0 = y₀` while keeping the six complementary
variables `(a_1, a_2, a_3, b_1, b_2, b_3)`. -/
noncomputable def slice0 (x₀ y₀ : Bool) : BoolANF (Fin 8) →ₐ[ZMod 2] BoolANF (Fin 6) :=
  evalAlgEquiv.symm.toAlgHom.comp
    (({ toFun := fun F z ↦ F (slicePoint x₀ y₀ z)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl } :
        ((Fin 8 → Bool) → ZMod 2) →ₐ[ZMod 2] ((Fin 6 → Bool) → ZMod 2)).comp
      evalAlgEquiv.toAlgHom)

@[simp] theorem eval_slice0 (x₀ y₀ : Bool) (f : BoolANF (Fin 8)) (z : Fin 6 → Bool) :
    eval (slice0 x₀ y₀ f) z = eval f (slicePoint x₀ y₀ z) := by
  rw [← evalAlgEquiv_apply, ← evalAlgEquiv_apply]
  simp only [slice0, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rfl

theorem slice0_var_a0 (x₀ y₀ : Bool) :
    slice0 x₀ y₀ (a4 0) = (if x₀ then 1 else 0) := by
  apply eval_injective; funext z
  rw [eval_slice0, a4_eq_var, eval_var]
  cases x₀ <;> simp [slicePoint]

theorem slice0_var_b0 (x₀ y₀ : Bool) :
    slice0 x₀ y₀ (b4 0) = (if y₀ then 1 else 0) := by
  apply eval_injective; funext z
  rw [eval_slice0, b4_eq_var, eval_var]
  cases y₀ <;> simp [slicePoint]

theorem slice0_var_tail (x₀ y₀ : Bool) (k : Fin 6) :
    slice0 x₀ y₀ (var (tailIdx k)) = var k := by
  apply eval_injective; funext z
  rw [eval_slice0, eval_var, eval_var]
  congr 1
  fin_cases k <;> rfl

end SharedExteriorTools

end Papers.arxiv_2608_30238
