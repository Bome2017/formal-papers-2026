module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.BinaryRM
public import Papers.arxiv_2603_25219.SemiClifford

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proposition 2: 2-Local Complementation Captures LU-Equivalence on Up to 31 Qubits

This module proves Proposition 2 (`prop:lulc_less_than_31_qubits`, `claudet2025deciding`,
`main.tex:363-366`) unconditionally under standard Lean axioms:

* `exists_rat_mulVec_of_real`: a finite rational linear system solvable over `ℝ` is solvable over
  `ℚ`.
* `mobius_parity_indicator`: exact Möbius inversion formula over subsets $T \subseteq A$ for the
  parity indicator $\mathbf{1}_{x \cdot 1_T = 1}$.
* `prop_lulc_less_than_31_qubits` (**Proposition 2**): if two graph states on at most 31 qubits
  are LU-equivalent, then their graphs are related by a sequence of local complementations
  containing at most one 2-local complementation (`LU2LCRelated G₁ G₂`).
-/

public section

noncomputable section

open Complex Matrix Finset Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2603_25219

private lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma z2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma val_one_z2 : (1 : ZMod 2).val = 1 := by decide

private lemma int_modEq_sum {α : Type*} (s : Finset α) (f g : α → ℤ) (m : ℤ)
    (h : ∀ a ∈ s, f a ≡ g a [ZMOD m]) :
    ∑ a ∈ s, f a ≡ ∑ a ∈ s, g a [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-! ### 1. Real-to-rational solvability for finite linear systems -/

private lemma exists_rat_mulVec_of_real {I J : Type*} [Finite I] [Fintype J]
    (A : Matrix I J ℚ) (b : I → ℚ)
    (hreal : ∃ x : J → ℝ, (A.map (Rat.cast : ℚ → ℝ)) *ᵥ x = fun i ↦ (b i : ℝ)) :
    ∃ x : J → ℚ, A *ᵥ x = b := by
  classical
  let : Fintype I := Fintype.ofFinite I
  by_contra hno
  let W : Submodule ℚ (I → ℚ) := LinearMap.range (Matrix.mulVecLin A)
  have hb_not : b ∉ W := fun ⟨x, hx⟩ ↦ hno ⟨x, hx⟩
  obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl W
  have hb_top : b ∈ W ⊔ U := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hb_top with ⟨w, hw, u, hu, hwu⟩
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, add_zero] at hwu; exact hb_not (hwu ▸ hw)
  obtain ⟨U₀, hcomplU⟩ := Submodule.exists_isCompl (Submodule.span ℚ {(⟨u, hu⟩ : U)})
  let projU : (I → ℚ) →ₗ[ℚ] U := Submodule.projectionOnto U W hcompl.symm
  let projSpan : U →ₗ[ℚ] Submodule.span ℚ {(⟨u, hu⟩ : U)} :=
    Submodule.projectionOnto (Submodule.span ℚ {(⟨u, hu⟩ : U)}) U₀ hcomplU
  have hu_ne_sub : (⟨u, hu⟩ : U) ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
  let coordU : Submodule.span ℚ {(⟨u, hu⟩ : U)} →ₗ[ℚ] ℚ :=
    (LinearEquiv.toSpanNonzeroSingleton ℚ U (⟨u, hu⟩ : U) hu_ne_sub).symm.toLinearMap
  let φ : (I → ℚ) →ₗ[ℚ] ℚ := coordU.comp (projSpan.comp projU)
  have hφ_W : ∀ y ∈ W, φ y = 0 := fun y hy ↦ by
    have h0 : projU y = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨y, hy⟩
    simp [φ, h0]
  have hφ_b : φ b = 1 := by
    rw [← hwu, map_add, hφ_W w hw, zero_add]
    have h1 : projU u = ⟨u, hu⟩ := Submodule.projectionOnto_apply_left hcompl.symm ⟨u, hu⟩
    have h2 : projSpan ⟨u, hu⟩ = ⟨⟨u, hu⟩, Submodule.subset_span rfl⟩ :=
      Submodule.projectionOnto_apply_left hcomplU ⟨⟨u, hu⟩, Submodule.subset_span rfl⟩
    have h3 : coordU ⟨⟨u, hu⟩, Submodule.subset_span rfl⟩ = 1 := by
      simp only [coordU, LinearEquiv.coe_toLinearMap]
      apply (LinearEquiv.toSpanNonzeroSingleton ℚ U (⟨u, hu⟩ : U) hu_ne_sub).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      simp [LinearEquiv.toSpanNonzeroSingleton_apply]
    simp only [φ, LinearMap.comp_apply, h1, h2, h3]
  let c : I → ℚ := fun i ↦ φ (Pi.single i 1)
  have hφ_eq : ∀ y : I → ℚ, φ y = ∑ i : I, c i * y i := fun y ↦ by
    have hy : y = ∑ i : I, y i • Pi.single i (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hc_col : ∀ j : J, ∑ i : I, c i * A i j = 0 := fun j ↦ by
    have hmem : A *ᵥ Pi.single j 1 ∈ W := ⟨Pi.single j 1, rfl⟩
    have h0 := hφ_W _ hmem
    rw [hφ_eq] at h0
    have hcol : ∀ i : I, (A *ᵥ Pi.single j 1) i = A i j := fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simpa [hcol] using h0
  have hc_b : ∑ i : I, c i * b i = 1 := by rw [← hφ_eq b, hφ_b]
  obtain ⟨x, hx⟩ := hreal
  have hreal_dot : ∑ i : I, (c i : ℝ) * (b i : ℝ) = 0 := by
    have h1 : ∀ i : I, (b i : ℝ) = ∑ j : J, (A i j : ℝ) * x j := fun i ↦ by
      have hi := congrFun hx.symm i
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hi
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpull : (∑ i : I, (c i : ℝ) * ((A i j : ℝ) * x j)) =
        (∑ i : I, (c i : ℝ) * (A i j : ℝ)) * x j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpull]
    have hcolR : (∑ i : I, (c i : ℝ) * (A i j : ℝ)) = 0 := by
      have : ((∑ i : I, c i * A i j : ℚ) : ℝ) = 0 := by rw [hc_col j]; simp
      simpa using this
    rw [hcolR, zero_mul]
  have hc_bR : (∑ i : I, (c i : ℝ) * (b i : ℝ)) = 1 := by
    have : ((∑ i : I, c i * b i : ℚ) : ℝ) = 1 := by rw [hc_b]; simp
    simpa using this
  linarith

/-! ### 2. Exact Möbius inversion on `Fin n → ZMod 2` -/

private def setIndicatorVec {n : ℕ} (T : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i ↦ if i ∈ T then 1 else 0

private lemma parity_indicator_int_identity {n : ℕ} (x : Fin n → ZMod 2) (T : Finset (Fin n)) :
    2 * (if (x ⬝ᵥ setIndicatorVec T) = 1 then (1 : ℤ) else 0) =
      1 - ∏ i ∈ T, (1 - 2 * ((x i).val : ℤ)) := by
  induction T using Finset.induction_on with
  | empty =>
    have h0 : x ⬝ᵥ setIndicatorVec (∅ : Finset (Fin n)) = 0 := by
      simp [dotProduct, setIndicatorVec]
    simp [h0]
  | @insert a s has ih =>
    have hdot : x ⬝ᵥ setIndicatorVec (insert a s) = x a + x ⬝ᵥ setIndicatorVec s := by
      simp only [dotProduct, setIndicatorVec]
      have hterm : ∀ i : Fin n,
          x i * (if i ∈ insert a s then (1 : ZMod 2) else 0) =
          (if i = a then x a else 0) + x i * (if i ∈ s then 1 else 0) := fun i ↦ by
        by_cases hia : i = a
        · subst hia; simp [has]
        · simp [hia]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.prod_insert has, hdot]
    rcases z2_cases (x a) with hxa | hxa <;>
      rcases z2_cases (x ⬝ᵥ setIndicatorVec s) with hds | hds
    · simp only [hxa, hds, zero_add, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero, one_mul,
        z2_zero_ne_one, ↓reduceIte] at ih ⊢
      linarith
    · simp only [hxa, hds, zero_add, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero, one_mul,
        ↓reduceIte] at ih ⊢
      linarith
    · simp only [hxa, hds, add_zero, val_one_z2, Nat.cast_one, mul_one, z2_zero_ne_one,
        ↓reduceIte] at ih ⊢
      linarith
    · simp only [hxa, hds, z2_add_self, val_one_z2, Nat.cast_one, mul_one,
        z2_zero_ne_one, ↓reduceIte] at ih ⊢
      linarith

private lemma mobius_prod_sub_one {n : ℕ} (f : Fin n → ℤ) (A : Finset (Fin n)) :
    ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) * ∏ i ∈ T, f i =
      ∏ i ∈ A, (f i - 1) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert has]
    · have h1 : ∑ T ∈ s.powerset, (-1 : ℤ) ^ ((insert a s).card - T.card) * ∏ i ∈ T, f i =
          - ∑ T ∈ s.powerset, (-1 : ℤ) ^ (s.card - T.card) * ∏ i ∈ T, f i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hle : T.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [Finset.card_insert_of_notMem has,
          show s.card + 1 - T.card = (s.card - T.card) + 1 by omega, pow_succ]
        ring
      have h2 : ∑ T ∈ s.powerset.image (insert a),
            (-1 : ℤ) ^ ((insert a s).card - T.card) * ∏ i ∈ T, f i =
          f a * ∑ T ∈ s.powerset, (-1 : ℤ) ^ (s.card - T.card) * ∏ i ∈ T, f i := by
        rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦ by
          have ha1 : a ∉ T₁ := fun h ↦ has (Finset.mem_powerset.mp hT₁ h)
          have ha2 : a ∉ T₂ := fun h ↦ has (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun X ↦ X.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have haT : a ∉ T := fun h ↦ has (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem has, Finset.card_insert_of_notMem haT,
          Nat.add_sub_add_right, Finset.prod_insert haT]
        ring
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact has (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))

private lemma mobius_parity_indicator {n : ℕ} (x : Fin n → ZMod 2) {A : Finset (Fin n)}
    (hA : A.Nonempty) :
    ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
        (if (x ⬝ᵥ setIndicatorVec T) = 1 then (1 : ℤ) else 0) =
      (-2 : ℤ) ^ (A.card - 1) * (if ∀ i ∈ A, x i = 1 then (1 : ℤ) else 0) := by
  have h2 : 2 * ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
        (if (x ⬝ᵥ setIndicatorVec T) = 1 then (1 : ℤ) else 0) =
      2 * ((-2 : ℤ) ^ (A.card - 1) * (if ∀ i ∈ A, x i = 1 then (1 : ℤ) else 0)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ T ∈ A.powerset,
        2 * ((-1 : ℤ) ^ (A.card - T.card) *
          (if (x ⬝ᵥ setIndicatorVec T) = 1 then (1 : ℤ) else 0)) =
        (-1 : ℤ) ^ (A.card - T.card) * (1 : ℤ) -
          (-1 : ℤ) ^ (A.card - T.card) * ∏ i ∈ T, (1 - 2 * ((x i).val : ℤ)) := fun T _ ↦ by
      have hid := parity_indicator_int_identity x T
      linear_combination (-1 : ℤ) ^ (A.card - T.card) * hid
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hconst : ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) * (1 : ℤ) = 0 := by
      have h := mobius_prod_sub_one (fun _ : Fin n ↦ (1 : ℤ)) A
      simp only [Finset.prod_const_one, sub_self] at h
      rw [h]
      obtain ⟨a, ha⟩ := hA
      exact Finset.prod_eq_zero ha rfl
    rw [hconst, zero_sub, mobius_prod_sub_one]
    have hprod_eq : ∏ i ∈ A, ((1 - 2 * ((x i).val : ℤ)) - 1) =
        (-2 : ℤ) ^ A.card * (if ∀ i ∈ A, x i = 1 then (1 : ℤ) else 0) := by
      have hfac : ∀ i ∈ A, ((1 - 2 * ((x i).val : ℤ)) - 1) = (-2 : ℤ) * ((x i).val : ℤ) :=
        fun i _ ↦ by ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      by_cases hall : ∀ i ∈ A, x i = 1
      · rw [ite_eq_left hall]
        exact Finset.prod_eq_one fun i hi ↦ by rw [hall i hi, val_one_z2]; rfl
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨i, hi, hne⟩ := hall
        have hx0 : x i = 0 := (z2_cases (x i)).resolve_right hne
        exact Finset.prod_eq_zero hi (by rw [hx0]; rfl)
    rw [hprod_eq]
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hpow : (-2 : ℤ) ^ A.card = (-2 : ℤ) * (-2 : ℤ) ^ (A.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hpow]; ring
  linarith

private lemma mobius_subset_indicator {n : ℕ} (E A : Finset (Fin n)) :
    ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) * (if E ⊆ T then (1 : ℤ) else 0) =
      if A = E then 1 else 0 := by
  by_cases hEA : E ⊆ A
  · by_cases hAE : A = E
    · subst hAE
      rw [ite_eq_left rfl, Finset.sum_eq_single A]
      · simp
      · intro T hT hne
        have hnot : ¬ A ⊆ T := fun hsub ↦
          hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hT) hsub)
        simp [hnot]
      · intro h; exact (h (Finset.mem_powerset.mpr le_rfl)).elim
    · rw [ite_eq_right hAE]
      have hssub : E ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hEA, Ne.symm hAE⟩
      obtain ⟨w, hwA, hwE⟩ := Finset.exists_of_ssubset hssub
      -- Pair `T` with `T Δ {w}`: every `T` containing `E` with `w ∉ T` cancels `insert w T`!
      let F₀ := A.powerset.filter fun T ↦ E ⊆ T ∧ w ∉ T
      let F₁ := A.powerset.filter fun T ↦ E ⊆ T ∧ w ∈ T
      have hdisj : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun T h0 h1 ↦
        (Finset.mem_filter.mp h0).2.2 (Finset.mem_filter.mp h1).2.2
      have hunion : F₀ ∪ F₁ = A.powerset.filter (fun T ↦ E ⊆ T) := by
        ext T; simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter]; tauto
      have hsum_filt :
          ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) * (if E ⊆ T then (1 : ℤ) else 0) =
          ∑ T ∈ A.powerset.filter (fun T ↦ E ⊆ T), (-1 : ℤ) ^ (A.card - T.card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp
      rw [hsum_filt, ← hunion, Finset.sum_union hdisj]
      have hbij : ∑ T ∈ F₁, (-1 : ℤ) ^ (A.card - T.card) =
          - ∑ T ∈ F₀, (-1 : ℤ) ^ (A.card - T.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (fun T ↦ T.erase w) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [F₀, F₁, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
          refine ⟨(Finset.erase_subset w T).trans hT.1, fun x hx ↦
            Finset.mem_erase.mpr ⟨fun hxw ↦ hwE (hxw ▸ hx), hT.2.1 hx⟩, Finset.notMem_erase w T⟩
        · intro T₁ hT₁ T₂ hT₂ heq
          have hw1 : w ∈ T₁ := (Finset.mem_filter.mp hT₁).2.2
          have hw2 : w ∈ T₂ := (Finset.mem_filter.mp hT₂).2.2
          have := congrArg (insert w) heq
          simpa [Finset.insert_erase hw1, Finset.insert_erase hw2] using this
        · intro T hT
          simp only [F₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
          refine ⟨insert w T, Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hwA, hT.1⟩),
              hT.2.1.trans (Finset.subset_insert w T), Finset.mem_insert_self w T⟩),
            Finset.erase_insert hT.2.2⟩
        · intro T hT
          simp only [F₁, Finset.mem_filter, Finset.mem_powerset] at hT
          have hle : T.card ≤ A.card := Finset.card_le_card hT.1
          have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨w, hT.2.2⟩
          rw [Finset.card_erase_of_mem hT.2.2,
            show A.card - (T.card - 1) = (A.card - T.card) + 1 by omega, pow_succ]
          ring
      rw [hbij, add_neg_cancel]
  · have hne : A ≠ E := fun h ↦ hEA (h ▸ le_rfl)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hnot : ¬ E ⊆ T := fun hsub ↦ hEA (hsub.trans (Finset.mem_powerset.mp hT))
    simp [hnot]

private lemma mobius_congr_mod {n : ℕ} (edgeDiff : Finset (Finset (Fin n)))
    (B : (Fin n → ZMod 2) → ℤ) (c m : ℤ)
    (hBcongr : ∀ y : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0) ≡
        c * ((edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1).card : ℤ) [ZMOD m])
    {A : Finset (Fin n)} (hA : A.Nonempty) :
    (-2 : ℤ) ^ (A.card - 1) * (∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0) ≡
      (if A ∈ edgeDiff then c else 0) [ZMOD m] := by
  have hsum_congr :
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
          (∑ x : Fin n → ZMod 2, if x ⬝ᵥ setIndicatorVec T = 1 then B x else 0) ≡
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
          (c * ((edgeDiff.filter fun E ↦ ∀ i ∈ E, setIndicatorVec T i = 1).card : ℤ)) [ZMOD m] :=
    int_modEq_sum _ _ _ _ fun T _ ↦ Int.ModEq.mul_left _ (hBcongr (setIndicatorVec T))
  have hlhs :
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
          (∑ x : Fin n → ZMod 2, if x ⬝ᵥ setIndicatorVec T = 1 then B x else 0) =
      (-2 : ℤ) ^ (A.card - 1) *
          (∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
          (if x ⬝ᵥ setIndicatorVec T = 1 then B x else 0) =
        B x * ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
          (if x ⬝ᵥ setIndicatorVec T = 1 then (1 : ℤ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> ring
    rw [h1, mobius_parity_indicator x hA]; split_ifs <;> ring
  have hrhs :
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
          (c * ((edgeDiff.filter fun E ↦ ∀ i ∈ E, setIndicatorVec T i = 1).card : ℤ)) =
      if A ∈ edgeDiff then c else 0 := by
    have hq_exp : ∀ T : Finset (Fin n),
        ((edgeDiff.filter fun E ↦ ∀ i ∈ E, setIndicatorVec T i = 1).card : ℤ) =
          ∑ E ∈ edgeDiff, if E ⊆ T then (1 : ℤ) else 0 := fun T ↦ by
      simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      have hiff : (∀ i ∈ E, setIndicatorVec T i = 1) ↔ E ⊆ T := by
        constructor
        · intro h i hi; by_contra hnot
          have h0 : setIndicatorVec T i = 0 := by simp [setIndicatorVec, hnot]
          exact z2_zero_ne_one (h0.symm.trans (h i hi))
        · intro h i hi; simp [setIndicatorVec, h hi]
      simp [hiff]
    simp_rw [hq_exp, Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ E ∈ edgeDiff,
        ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
          (c * (if E ⊆ T then (1 : ℤ) else 0)) =
        if A = E then c else 0 := fun E _ ↦ by
      have hpull :
          ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
            (c * (if E ⊆ T then (1 : ℤ) else 0)) =
          c * ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) *
            (if E ⊆ T then (1 : ℤ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ by ring
      rw [hpull, mobius_subset_indicator E A]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner]
    by_cases hA_in : A ∈ edgeDiff
    · rw [ite_eq_left hA_in, Finset.sum_eq_single A]
      · simp
      · intro E _ hne; rw [ite_eq_right (Ne.symm hne)]
      · intro h; exact (h hA_in).elim
    · rw [ite_eq_right hA_in]
      exact Finset.sum_eq_zero fun E hE ↦ ite_eq_right (fun h : A = E ↦ hA_in (h ▸ hE))
  rwa [hlhs, hrhs] at hsum_congr

/-! ### 3. Reed–Muller power-of-2 descent and mod-8 extraction helpers -/

private lemma rm_descent_to_mod8 {n : ℕ} (edgeDiff : Finset (Finset (Fin n)))
    (hEdge2 : ∀ E ∈ edgeDiff, E.card = 2)
    (allowedSupp : Finset (Fin n → ZMod 2)) (hallow_card : allowedSupp.card ≤ 31)
    (r₀ : ℕ) (B₀ : (Fin n → ZMod 2) → ℤ)
    (hB₀_zero : B₀ 0 = 0) (hB₀_supp : ∀ x, B₀ x ≠ 0 → x ∈ allowedSupp)
    (hB₀_congr : ∀ y : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B₀ x else 0) ≡
        (2 : ℤ) ^ r₀ * ((edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1).card : ℤ)
          [ZMOD (2 : ℤ) ^ (r₀ + 1)]) :
    ∃ B : (Fin n → ZMod 2) → ℤ,
      B 0 = 0 ∧ (∀ x, B x ≠ 0 → x ∈ allowedSupp) ∧
      (∀ y : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0) ≡
          4 * ((edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1).card : ℤ) [ZMOD 8]) := by
  classical
  let qInt : (Fin n → ZMod 2) → ℤ := fun y ↦ (edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1).card
  have hstep_down : ∀ (r : ℕ) (B : (Fin n → ZMod 2) → ℤ),
      3 ≤ r → B 0 = 0 → (∀ x, B x ≠ 0 → x ∈ allowedSupp) →
      (∀ y : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0) ≡
          (2 : ℤ) ^ r * qInt y [ZMOD (2 : ℤ) ^ (r + 1)]) →
      ∃ B' : (Fin n → ZMod 2) → ℤ,
        B' 0 = 0 ∧ (∀ x, B' x ≠ 0 → x ∈ allowedSupp) ∧
        (∀ y : Fin n → ZMod 2,
          (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B' x else 0) ≡
            (2 : ℤ) ^ (r - 1) * qInt y [ZMOD (2 : ℤ) ^ r]) := by
    intro r B hr3 hB0 hBsupp hBcongr
    have hmob : ∀ A : Finset (Fin n), A.Nonempty →
        (-2 : ℤ) ^ (A.card - 1) * (∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0) ≡
          (if A ∈ edgeDiff then (2 : ℤ) ^ r else 0) [ZMOD (2 : ℤ) ^ (r + 1)] :=
      fun _ hA ↦ mobius_congr_mod edgeDiff B ((2 : ℤ) ^ r) ((2 : ℤ) ^ (r + 1)) hBcongr hA
    let f : (Fin n → ZMod 2) → ZMod 2 := fun x ↦
      if x = 0 then ∑ y : Fin n → ZMod 2, (B y : ZMod 2) else (B x : ZMod 2)
    have hf_orth : f ∈ Submodule.euclideanDual (rmCode (r + 1 : ℤ) n) := by
      rw [rmCode_def, Submodule.mem_euclideanDual_span]
      rintro _ ⟨A, hA_card, rfl⟩
      by_cases hA_emp : A = ∅
      · subst hA_emp
        have hmon : rmMonomial (∅ : Finset (Fin n)) = fun _ ↦ 1 := by
          ext x; rw [rmMonomial_apply]; simp
        rw [hmon, dotProduct]
        simp only [one_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2))]
        have h0 : f 0 = ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (B y : ZMod 2) := by
          simp only [f, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2)), hB0]; simp
        have hrest : ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2), f y =
            ∑ y ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (B y : ZMod 2) :=
          Finset.sum_congr rfl fun y hy ↦ by simp [f, Finset.ne_of_mem_erase hy]
        rw [h0, hrest, z2_add_self]
      · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_emp
        have hmobA := hmob A hA_ne
        have hdvd2 : (2 : ℤ) ∣ ∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0 := by
          have hcard_le : A.card ≤ r + 1 := by omega
          have hpow_dvd : (2 : ℤ) ^ A.card ∣
              (-2 : ℤ) ^ (A.card - 1) *
                (∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0) := by
            have hd1 : (2 : ℤ) ^ A.card ∣ (2 : ℤ) ^ (r + 1) := pow_dvd_pow 2 hcard_le
            have hd2 : (2 : ℤ) ^ A.card ∣ (if A ∈ edgeDiff then (2 : ℤ) ^ r else 0) := by
              split_ifs with hE
              · rw [hEdge2 A hE]; exact pow_dvd_pow 2 (by omega)
              · exact dvd_zero _
            simpa using dvd_add (hd1.trans (Int.modEq_iff_dvd.mp hmobA.symm)) hd2
          have hsign : (-2 : ℤ) ^ (A.card - 1) =
              (-1 : ℤ) ^ (A.card - 1) * (2 : ℤ) ^ (A.card - 1) := by rw [← mul_pow]; ring
          rw [hsign, mul_assoc,
            show (2 : ℤ) ^ A.card = (2 : ℤ) ^ (A.card - 1) * 2 by
              rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr hA_ne)]] at hpow_dvd
          rcases hpow_dvd with ⟨t, ht⟩
          have h2ne : (2 : ℤ) ^ (A.card - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hcancel : (-1 : ℤ) ^ (A.card - 1) *
              (∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0) = 2 * t :=
            mul_left_cancel₀ h2ne (by linear_combination ht)
          refine ⟨(-1 : ℤ) ^ (A.card - 1) * t, ?_⟩
          have hsq1 : (-1 : ℤ) ^ (A.card - 1) * (-1 : ℤ) ^ (A.card - 1) = 1 := by
            rw [← mul_pow]; norm_num
          linear_combination (-1 : ℤ) ^ (A.card - 1) * hcancel -
            (∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0) * hsq1
        have hdot_eq : rmMonomial A ⬝ᵥ f =
            ((∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0 : ℤ) : ZMod 2) := by
          rw [dotProduct, Int.cast_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [rmMonomial_apply]
          by_cases hx0 : x = 0
          · subst hx0
            obtain ⟨i, hi⟩ := hA_ne
            have hprod0 : ∏ j ∈ A, (0 : Fin n → ZMod 2) j = 0 := Finset.prod_eq_zero hi rfl
            have hnot : ¬ ∀ j ∈ A, (0 : Fin n → ZMod 2) j = 1 := fun h ↦ z2_zero_ne_one (h i hi)
            rw [hprod0, zero_mul, ite_eq_right hnot, Int.cast_zero]
          · simp only [f, hx0, ↓reduceIte]
            by_cases hall : ∀ i ∈ A, x i = 1
            · rw [ite_eq_left hall, Finset.prod_eq_one hall, one_mul]
            · rw [ite_eq_right hall]
              push Not at hall; obtain ⟨i, hi, hne⟩ := hall
              rw [Finset.prod_eq_zero hi ((z2_cases (x i)).resolve_right hne), zero_mul,
                Int.cast_zero]
        rw [hdot_eq]
        rcases hdvd2 with ⟨t, ht⟩
        rw [ht, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    rw [euclideanDual_rmCode] at hf_orth
    have hf_wt_le : hammingNorm f ≤ 32 := by
      have hsupp_sub : (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x ≠ 0) ⊆
          insert 0 allowedSupp := by
        intro x hx
        have hfx := (Finset.mem_filter.mp hx).2
        by_cases hx0 : x = 0
        · exact hx0 ▸ Finset.mem_insert_self 0 allowedSupp
        · simp only [f, hx0, ↓reduceIte] at hfx
          exact Finset.mem_insert_of_mem (hBsupp x fun h ↦ hfx (by simp [h]))
      calc hammingNorm f
          = (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x ≠ 0).card := by simp [hammingNorm]
        _ ≤ (insert 0 allowedSupp).card := Finset.card_le_card hsupp_sub
        _ ≤ allowedSupp.card + 1 := Finset.card_insert_le _ _
        _ ≤ 32 := by omega
    by_cases hf0 : f = 0
    · have hBeven : ∀ x : Fin n → ZMod 2, (2 : ℤ) ∣ B x := fun x ↦ by
        by_cases hx0 : x = 0
        · rw [hx0, hB0]; exact dvd_zero 2
        · have hfx : (B x : ZMod 2) = 0 := by
            have := congrFun hf0 x; simpa [f, hx0] using this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (B x) 2).mp hfx
      refine ⟨fun x ↦ B x / 2, by simp [hB0], fun x hx ↦ hBsupp x fun h0 ↦ hx (by simp [h0]),
        fun y ↦ ?_⟩
      have h2 := hBcongr y
      have hmul : 2 * (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x / 2 else 0) =
          ∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by
          split_ifs
          · exact Int.mul_ediv_cancel' (hBeven x)
          · ring
      rw [← hmul, Int.modEq_iff_dvd] at h2; rw [Int.modEq_iff_dvd]
      rcases h2 with ⟨t, ht⟩
      refine ⟨t, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) ?_⟩
      have hpow1 : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpow2 : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by rw [pow_succ']
      rw [hpow1, hpow2] at ht; linear_combination ht
    · have hrn : (r + 2 : ℕ) ≤ n := by
        by_contra hlt
        have hneg : (n : ℤ) - 1 - ((r + 1 : ℤ)) < 0 := by omega
        rw [rmCode_of_neg hneg, Submodule.mem_bot] at hf_orth; exact hf0 hf_orth
      have hcast : ((n - (r + 2) : ℕ) : ℤ) = (n : ℤ) - 1 - (r + 1 : ℤ) := by omega
      rw [← hcast] at hf_orth
      have hlb := le_hammingNorm_of_mem_rmCode (r := n - (r + 2)) (m := n) (by omega) hf_orth hf0
      rw [show n - (n - (r + 2)) = r + 2 by omega] at hlb
      have hr_eq3 : r = 3 := by
        by_contra hne3
        have h64 : 64 ≤ 2 ^ (r + 2) :=
          (show (64 : ℕ) = 2 ^ 6 by norm_num).le.trans
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst hr_eq3
      have hwt32 : hammingNorm f = 2 ^ (n - (n - 5)) := by
        rw [show n - (n - 5) = 5 by omega]; omega
      obtain ⟨L, _, hLdim, hf_ind⟩ :=
        (mem_rmCode_and_hammingNorm_eq_iff (r := n - 5) (m := n) (by omega) f).mp ⟨hf_orth, hwt32⟩
      rw [show n - (n - 5) = 5 by omega] at hLdim
      have h0_mem_L : (0 : Fin n → ZMod 2) ∈ L := by
        by_contra h0L
        have hf0_val : f 0 = 0 := by rw [hf_ind, rmIndicator_of_notMem h0L]
        have hsub : (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x ≠ 0) ⊆ allowedSupp := by
          intro x hx
          have hfx := (Finset.mem_filter.mp hx).2
          have hx0 : x ≠ 0 := fun h ↦ hfx (h ▸ hf0_val)
          simp only [f, hx0, ↓reduceIte] at hfx
          exact hBsupp x fun h ↦ hfx (by simp [h])
        have hle31 : hammingNorm f ≤ 31 := by
          calc hammingNorm f
              = (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x ≠ 0).card := by simp [hammingNorm]
            _ ≤ allowedSupp.card := Finset.card_le_card hsub
            _ ≤ 31 := hallow_card
        omega
      let B₁ : (Fin n → ZMod 2) → ℤ := fun x ↦ if x ∈ L ∧ x ≠ 0 then B x - 1 else B x
      have hB₁_even : ∀ x : Fin n → ZMod 2, (2 : ℤ) ∣ B₁ x := fun x ↦ by
        by_cases hx0 : x = 0
        · subst hx0; simp [B₁, hB0]
        · by_cases hxL : x ∈ L
          · have hfx1 : (B x : ZMod 2) = 1 := by
              have h := congrFun hf_ind x; rw [rmIndicator_of_mem hxL] at h
              simpa [f, hx0] using h
            have hsub0 : ((B x - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [hfx1, sub_self]
            simpa [B₁, hxL, hx0] using (ZMod.intCast_zmod_eq_zero_iff_dvd (B x - 1) 2).mp hsub0
          · have hfx0 : (B x : ZMod 2) = 0 := by
              have h := congrFun hf_ind x; rw [rmIndicator_of_notMem hxL] at h
              simpa [f, hx0] using h
            simpa [B₁, hxL] using (ZMod.intCast_zmod_eq_zero_iff_dvd (B x) 2).mp hfx0
      have hB₁_supp : ∀ x, B₁ x ≠ 0 → x ∈ allowedSupp := fun x hx ↦ by
        by_cases hx0 : x = 0
        · subst hx0; simp [B₁, hB0] at hx
        · by_cases hxL : x ∈ L
          · have hfx1 : (B x : ZMod 2) = 1 := by
              have h := congrFun hf_ind x; rw [rmIndicator_of_mem hxL] at h
              simpa [f, hx0] using h
            exact hBsupp x fun h0 ↦ by simp [h0] at hfx1
          · exact hBsupp x (by simpa [B₁, hxL] using hx)
      have hL_half : ∀ y : Fin n → ZMod 2,
          (16 : ℤ) ∣ ∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 ∧ x ∈ L then (1 : ℤ) else 0 := by
        intro y
        let φ : L.direction →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun v ↦ v.1 ⬝ᵥ y
            map_add' := fun u v ↦ by simp [dotProduct, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c v ↦ by simp [dotProduct, smul_eq_mul, mul_assoc, Finset.mul_sum] }
        have hL_eq_dir : ∀ x : Fin n → ZMod 2, x ∈ L ↔ x ∈ L.direction := fun x ↦ by
          simpa using (AffineSubspace.vsub_right_mem_direction_iff_mem h0_mem_L x).symm
        have hsum_card :
            (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 ∧ x ∈ L then (1 : ℤ) else 0) =
            ((Finset.univ.filter fun v : L.direction ↦ φ v = 1).card : ℤ) := by
          rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
          refine Finset.card_bij (fun x hx ↦ ⟨x, (hL_eq_dir x).mp (Finset.mem_filter.mp hx).2.2⟩)
            ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro v hv
            exact ⟨v.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2, (hL_eq_dir v.1).mpr v.2⟩, rfl⟩
        rw [hsum_card]
        by_cases hker : LinearMap.ker φ = ⊤
        · have h0 : (Finset.univ.filter fun v : L.direction ↦ φ v = 1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
            have hφ0 : φ v = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top)
            exact z2_zero_ne_one (hφ0.symm.trans (Finset.mem_filter.mp hv).2)
          rw [h0, Finset.card_empty, Nat.cast_zero]; exact dvd_zero 16
        · have hex1 : ∃ v₀ : L.direction, φ v₀ = 1 := by
            by_contra hall; push Not at hall
            apply hker; rw [eq_top_iff]; intro v _
            exact LinearMap.mem_ker.mpr ((z2_cases (φ v)).resolve_right (hall v))
          obtain ⟨v₀, hv₀⟩ := hex1
          have hcard_eq : (Finset.univ.filter fun v : L.direction ↦ φ v = 1).card =
              (Finset.univ.filter fun v : L.direction ↦ φ v = 0).card := by
            refine Finset.card_bij (fun v _ ↦ v + v₀) ?_ ?_ ?_
            · intro v hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [map_add, (Finset.mem_filter.mp hv).2, hv₀, z2_add_self]⟩
            · intro _ _ _ _ h; exact add_right_cancel h
            · intro v hv
              refine ⟨v + v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [map_add, (Finset.mem_filter.mp hv).2, hv₀, zero_add]⟩, ?_⟩
              ext i; change v.1 i + v₀.1 i + v₀.1 i = v.1 i
              rw [add_assoc, z2_add_self, add_zero]
          have htot : (Finset.univ.filter fun v : L.direction ↦ φ v = 1).card +
              (Finset.univ.filter fun v : L.direction ↦ φ v = 0).card = 32 := by
            have hpart := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset L.direction)) (p := fun v ↦ φ v = 1)
            have hnot_eq : (Finset.univ.filter fun v : L.direction ↦ ¬ φ v = 1) =
                Finset.univ.filter fun v : L.direction ↦ φ v = 0 := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases z2_cases (φ v) with h | h <;> simp [h]
            rw [hnot_eq] at hpart
            let bL := Module.finBasisOfFinrankEq (ZMod 2) L.direction hLdim
            have hcardL : Fintype.card L.direction = 32 := by
              rw [Fintype.card_congr bL.equivFun.toEquiv]; simp [Fintype.card_pi, ZMod.card]
            simpa [hcardL] using hpart
          rw [show (Finset.univ.filter fun v : L.direction ↦ φ v = 1).card = 16 by omega]; norm_num
      have hB₁_congr : ∀ y : Fin n → ZMod 2,
          (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B₁ x else 0) ≡
            (2 : ℤ) ^ 3 * qInt y [ZMOD (2 : ℤ) ^ 4] := fun y ↦ by
        have hdiff_eq :
            (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0) -
              (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B₁ x else 0) =
            ∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 ∧ x ∈ L then (1 : ℤ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx0 : x = 0
          · subst hx0; simp [B₁]
          · simp only [B₁, hx0, ne_eq, not_false_eq_true, and_true]
            by_cases hxy : x ⬝ᵥ y = 1 <;> by_cases hxL : x ∈ L <;> simp [hxy, hxL]
        have hcongr1 : (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B₁ x else 0) ≡
            (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0) [ZMOD (2 : ℤ) ^ 4] := by
          rw [Int.modEq_iff_dvd, hdiff_eq]; simpa using hL_half y
        exact hcongr1.trans (hBcongr y)
      refine ⟨fun x ↦ B₁ x / 2, by simp [B₁, hB0],
        fun x hx ↦ hB₁_supp x fun h0 ↦ hx (by simp [h0]), fun y ↦ ?_⟩
      have h2 := hB₁_congr y
      have hmul : 2 * (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B₁ x / 2 else 0) =
          ∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B₁ x else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by
          split_ifs
          · exact Int.mul_ediv_cancel' (hB₁_even x)
          · ring
      rw [← hmul, Int.modEq_iff_dvd] at h2; rw [Int.modEq_iff_dvd]
      rcases h2 with ⟨t, ht⟩
      exact ⟨t, by norm_num at ht ⊢; linarith⟩
  have hscale : ∀ r ≤ 2, ∀ B : (Fin n → ZMod 2) → ℤ,
      B 0 = 0 → (∀ x, B x ≠ 0 → x ∈ allowedSupp) →
      (∀ y, (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0) ≡
        (2 : ℤ) ^ r * qInt y [ZMOD (2 : ℤ) ^ (r + 1)]) →
      ∃ B' : (Fin n → ZMod 2) → ℤ, B' 0 = 0 ∧ (∀ x, B' x ≠ 0 → x ∈ allowedSupp) ∧
        (∀ y, (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B' x else 0) ≡
          4 * qInt y [ZMOD 8]) := by
    intro r hr B h0 hsupp hcongr
    let c : ℤ := (2 : ℤ) ^ (2 - r)
    refine ⟨fun x ↦ c * B x, by simp [h0], fun x hx ↦ hsupp x fun h ↦ by simp [h] at hx,
      fun y ↦ ?_⟩
    have h1 := hcongr y
    have hmul : (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then c * B x else 0) =
        c * ∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    rw [hmul, Int.modEq_iff_dvd] at *; rcases h1 with ⟨t, ht⟩
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> exact ⟨t, by norm_num [c] at ht ⊢; linarith⟩
  have hdesc : ∀ r : ℕ,
      (∃ B : (Fin n → ZMod 2) → ℤ, B 0 = 0 ∧ (∀ x, B x ≠ 0 → x ∈ allowedSupp) ∧
        (∀ y, (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0) ≡
          (2 : ℤ) ^ r * qInt y [ZMOD (2 : ℤ) ^ (r + 1)])) →
      ∃ B : (Fin n → ZMod 2) → ℤ, B 0 = 0 ∧ (∀ x, B x ≠ 0 → x ∈ allowedSupp) ∧
        (∀ y, (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0) ≡
          4 * qInt y [ZMOD 8]) := by
    intro r; induction r with
    | zero => rintro ⟨B, h0, hsupp, hcongr⟩; exact hscale 0 (by omega) B h0 hsupp hcongr
    | succ r ih =>
      rintro ⟨B, h0, hsupp, hcongr⟩
      by_cases hr2 : r + 1 ≤ 2
      · exact hscale (r + 1) hr2 B h0 hsupp hcongr
      · exact ih (hstep_down (r + 1) B (by omega) h0 hsupp hcongr)
  exact hdesc r₀ ⟨B₀, hB₀_zero, hB₀_supp, hB₀_congr⟩

private lemma lu2lc_of_mod8_solution {V : Type*} [Fintype V] [DecidableEq V]
    (G₁' G₂' : SimpleGraph V) [DecidableRel G₁'.Adj] (S : Finset V) (n : ℕ)
    (hInd₁ : G₁'.IsIndepSet (S : Set V))
    (hAdjS : ∀ u ∈ S, ∀ v : V, G₁'.Adj u v ↔ G₂'.Adj u v)
    (eC : ↥(Sᶜ : Finset V) ≃ Fin n)
    (edgeDiff : Finset (Finset (Fin n)))
    (hEdgeDiff_pair : ∀ (i j : Fin n), i ≠ j →
      (({i, j} : Finset (Fin n)) ∈ edgeDiff ↔
        ¬ (G₁'.Adj (eC.symm i).1 (eC.symm j).1 ↔ G₂'.Adj (eC.symm i).1 (eC.symm j).1)))
    (hEdge2 : ∀ E ∈ edgeDiff, E.card = 2)
    (B : (Fin n → ZMod 2) → ℤ)
    (hBsupp : ∀ x, B x ≠ 0 →
      x ∈ (Finset.univ.image (fun i : Fin n ↦ Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2))) ∪
          (S.image fun u i ↦ if G₁'.Adj u (eC.symm i).1 then (1 : ZMod 2) else 0))
    (hBcongr : ∀ y : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, if x ⬝ᵥ y = 1 then B x else 0) ≡
        4 * ((edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1).card : ℤ) [ZMOD 8]) :
    ∃ S₂ : Finset V, IsTwoIncident G₁' (S₂ : Set V) ∧
      LCRelated (twoLocalComp G₁' (S₂ : Set V)) G₂' := by
  classical
  let nbrVec : V → (Fin n → ZMod 2) := fun u i ↦ if G₁'.Adj u (eC.symm i).1 then 1 else 0
  have hmob2 : ∀ A : Finset (Fin n), A.Nonempty →
      (-2 : ℤ) ^ (A.card - 1) * (∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0) ≡
        (if A ∈ edgeDiff then (4 : ℤ) else 0) [ZMOD 8] :=
    fun _ hA ↦ mobius_congr_mod edgeDiff B 4 8 hBcongr hA
  have hex_rep : ∀ x : Fin n → ZMod 2, 2 ≤ hammingNorm x → B x ≠ 0 → ∃ u ∈ S, nbrVec u = x := by
    intro x hwt hx
    rcases Finset.mem_union.mp (hBsupp x hx) with hunit | hS
    · rcases Finset.mem_image.mp hunit with ⟨i, _, rfl⟩
      have hwt1 : hammingNorm (Pi.single (M := fun _ : Fin n ↦ ZMod 2) i (1 : ZMod 2)) = 1 := by
        simp only [hammingNorm]
        have hfilt : (Finset.univ.filter fun j : Fin n ↦
            Pi.single (M := fun _ : Fin n ↦ ZMod 2) i (1 : ZMod 2) j ≠ 0) = {i} := by
          ext j; simp [Pi.single_apply]
        rw [hfilt, Finset.card_singleton]
      omega
    · rcases Finset.mem_image.mp hS with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  let X_ge2 : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x ↦ 2 ≤ hammingNorm x ∧ B x ≠ 0
  have hrep : ∀ x : X_ge2, ∃ u ∈ S, nbrVec u = x.1 := fun x ↦
    hex_rep x.1 (Finset.mem_filter.mp x.2).2.1 (Finset.mem_filter.mp x.2).2.2
  choose repU hrepU_mem hrepU_eq using hrep
  have hrepU_inj : Function.Injective repU := fun x₁ x₂ h ↦
    Subtype.ext ((hrepU_eq x₁).symm.trans (by rw [h, hrepU_eq x₂]))
  let S₂ : Finset V := (Finset.univ.filter fun x : X_ge2 ↦ Odd (B x.1)).image repU
  let cVal : X_ge2 → ℤ := fun x ↦ (B x.1 - if Odd (B x.1) then 1 else 0) / 2
  have hB_decomp : ∀ x : X_ge2,
      B x.1 = (if Odd (B x.1) then 1 else 0) + 2 * cVal x := fun x ↦ by
    have hev : (2 : ℤ) ∣ B x.1 - (if Odd (B x.1) then 1 else 0) := by
      by_cases hodd : Odd (B x.1)
      · rcases hodd with ⟨k, hk⟩; refine ⟨k, ?_⟩; simp [hk]
      · rcases Int.not_odd_iff_even.mp hodd with ⟨k, hk⟩
        refine ⟨k, ?_⟩; rw [ite_eq_right hodd, sub_zero, hk]; ring
    have hmul := Int.mul_ediv_cancel' hev
    simp only [cVal]; linarith
  let S₁ : Finset V := (Finset.univ.filter fun x : X_ge2 ↦ Odd (cVal x)).image repU
  have hS₂_sub : (S₂ : Set V) ⊆ (S : Set V) := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact hrepU_mem x
  have hS₁_sub : (S₁ : Set V) ⊆ (S : Set V) := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact hrepU_mem x
  have hcard_img : ∀ (P : X_ge2 → Prop) [DecidablePred P] (A : Finset (Fin n)),
      (((Finset.univ.filter P).image repU).filter fun a ↦ ∀ i ∈ A, G₁'.Adj a (eC.symm i).1).card =
      (Finset.univ.filter fun x : X_ge2 ↦ P x ∧ ∀ i ∈ A, x.1 i = 1).card := by
    intro P _ A
    refine Finset.card_bij
      (fun a ha ↦ Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ha).1)) ?_ ?_ ?_
    · intro a ha
      have hch := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp ha).1)
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hch.1).2, fun i hi ↦ ?_⟩
      rw [← hrepU_eq _, hch.2]; simp [nbrVec, (Finset.mem_filter.mp ha).2 i hi]
    · intro a₁ ha₁ a₂ ha₂ h
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1)).2
      rw [← h1, ← h2, h]
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      refine ⟨repU x, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1⟩, rfl⟩, fun i hi ↦ ?_⟩, ?_⟩
      · have h1 := hx'.2 i hi; rw [← hrepU_eq x] at h1
        by_contra hnot; simp [nbrVec, hnot] at h1
      · exact hrepU_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1⟩, rfl⟩))).2
  have hsum_Xge2 : ∀ A : Finset (Fin n), 2 ≤ A.card →
      (∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0) =
      ((S₂.filter fun a ↦ ∀ i ∈ A, G₁'.Adj a (eC.symm i).1).card : ℤ) +
      2 * ∑ x : X_ge2, if ∀ i ∈ A, x.1 i = 1 then cVal x else 0 := by
    intro A hA2
    have hrestrict : (∑ x : Fin n → ZMod 2, if ∀ i ∈ A, x i = 1 then B x else 0) =
        ∑ x : X_ge2, if ∀ i ∈ A, x.1 i = 1 then B x.1 else 0 := by
      symm
      rw [Finset.sum_coe_sort X_ge2 (fun x ↦ if ∀ i ∈ A, x i = 1 then B x else 0)]
      refine Finset.sum_subset (Finset.subset_univ X_ge2) fun x _ hx_not ↦ ?_
      by_cases hall : ∀ i ∈ A, x i = 1
      · rw [ite_eq_left hall]
        by_contra hBne
        have hwt : 2 ≤ hammingNorm x := by
          have hsub : A ⊆ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) := fun i hi ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hall i hi]; exact z2_zero_ne_one.symm⟩
          calc 2 ≤ A.card := hA2
            _ ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card := Finset.card_le_card hsub
            _ = hammingNorm x := by simp [hammingNorm]
        exact hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt, hBne⟩)
      · rw [ite_eq_right hall]
    rw [hrestrict, hcard_img (fun x ↦ Odd (B x.1)) A]
    have hsplit : ∀ x : X_ge2,
        (if ∀ i ∈ A, x.1 i = 1 then B x.1 else 0) =
        (if Odd (B x.1) ∧ ∀ i ∈ A, x.1 i = 1 then (1 : ℤ) else 0) +
        2 * (if ∀ i ∈ A, x.1 i = 1 then cVal x else 0) := fun x ↦ by
      by_cases hall : ∀ i ∈ A, x.1 i = 1
      · by_cases hodd : Odd (B x.1)
        · rw [ite_eq_left hall, ite_eq_left hall, ite_eq_left ⟨hodd, hall⟩, hB_decomp x,
            ite_eq_left hodd]
        · rw [ite_eq_left hall, ite_eq_left hall, ite_eq_right (fun h ↦ hodd h.1), hB_decomp x,
            ite_eq_right hodd]
      · simp [hall]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; simp
  have hemp_S : ∀ (T : Finset V), (T : Set V) ⊆ (S : Set V) →
      ∀ (P : V → Prop), (∃ u ∈ S, ∀ a, P a → G₁'.Adj a u) → {a ∈ (T : Set V) | P a} = ∅ := by
    intro T hT P ⟨u, hu, hP⟩
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ha, hPa⟩; exact hInd₁ (hT ha) hu (G₁'.ne_of_adj (hP a hPa)) (hP a hPa)
  have h2inc : IsTwoIncident G₁' (S₂ : Set V) := by
    rw [isTwoIncident_iff]
    refine ⟨hInd₁.mono hS₂_sub, ?_, ?_⟩
    · intro u _ v _ huv
      by_cases huS : u ∈ S
      · rw [hemp_S S₂ hS₂_sub _ ⟨u, huS, fun _ h ↦ h.1⟩, Set.ncard_empty]; exact Even.zero
      · by_cases hvS : v ∈ S
        · rw [hemp_S S₂ hS₂_sub _ ⟨v, hvS, fun _ h ↦ h.2⟩, Set.ncard_empty]; exact Even.zero
        · let i := eC ⟨u, Finset.mem_compl.mpr huS⟩
          let j := eC ⟨v, Finset.mem_compl.mpr hvS⟩
          have hij : i ≠ j := fun h ↦ huv (congrArg Subtype.val (eC.injective h))
          let A : Finset (Fin n) := {i, j}
          have hm := hmob2 A ⟨i, Finset.mem_insert_self i {j}⟩
          rw [Finset.card_pair hij, hsum_Xge2 A (by rw [Finset.card_pair hij])] at hm
          have hset_eq : Set.ncard {a ∈ (S₂ : Set V) | G₁'.Adj a u ∧ G₁'.Adj a v} =
              (S₂.filter fun a ↦ ∀ k ∈ A, G₁'.Adj a (eC.symm k).1).card := by
            rw [← Set.ncard_coe_finset]; congr 1; ext a
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, A,
              Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, i, j,
              Equiv.symm_apply_apply]
          rw [hset_eq]; rw [Int.modEq_iff_dvd] at hm; rcases hm with ⟨t, ht⟩
          simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one] at ht
          have hdvd2 : (2 : ℤ) ∣
              ((S₂.filter fun a ↦ ∀ k ∈ A, G₁'.Adj a (eC.symm k).1).card : ℤ) := by
            by_cases hE : A ∈ edgeDiff
            · rw [ite_eq_left hE] at ht
              exact ⟨2 * t - 1 - ∑ x : X_ge2, if ∀ k ∈ A, x.1 k = 1 then cVal x else 0, by linarith⟩
            · rw [ite_eq_right hE] at ht
              exact ⟨2 * t - ∑ x : X_ge2, if ∀ k ∈ A, x.1 k = 1 then cVal x else 0, by linarith⟩
          rcases hdvd2 with ⟨k, hk⟩; exact ⟨k.toNat, by omega⟩
    · intro u _ v _ w _ huv huw hvw
      by_cases huS : u ∈ S
      · rw [hemp_S S₂ hS₂_sub _ ⟨u, huS, fun _ h ↦ h.1⟩, Set.ncard_empty]; exact Even.zero
      · by_cases hvS : v ∈ S
        · rw [hemp_S S₂ hS₂_sub _ ⟨v, hvS, fun _ h ↦ h.2.1⟩, Set.ncard_empty]; exact Even.zero
        · by_cases hwS : w ∈ S
          · rw [hemp_S S₂ hS₂_sub _ ⟨w, hwS, fun _ h ↦ h.2.2⟩, Set.ncard_empty]; exact Even.zero
          · let i := eC ⟨u, Finset.mem_compl.mpr huS⟩
            let j := eC ⟨v, Finset.mem_compl.mpr hvS⟩
            let k := eC ⟨w, Finset.mem_compl.mpr hwS⟩
            have hij : i ≠ j := fun h ↦ huv (congrArg Subtype.val (eC.injective h))
            have hik : i ≠ k := fun h ↦ huw (congrArg Subtype.val (eC.injective h))
            have hjk : j ≠ k := fun h ↦ hvw (congrArg Subtype.val (eC.injective h))
            let A : Finset (Fin n) := {i, j, k}
            have hA3 : A.card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
            have hA_notE : A ∉ edgeDiff := fun hE ↦ by have := hEdge2 A hE; omega
            have hm := hmob2 A ⟨i, Finset.mem_insert_self i _⟩
            rw [hA3, ite_eq_right hA_notE, hsum_Xge2 A (by omega)] at hm
            have hset_eq : Set.ncard {a ∈ (S₂ : Set V) | G₁'.Adj a u ∧ G₁'.Adj a v ∧ G₁'.Adj a w} =
                (S₂.filter fun a ↦ ∀ l ∈ A, G₁'.Adj a (eC.symm l).1).card := by
              rw [← Set.ncard_coe_finset]; congr 1; ext a
              simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, A,
                Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, i, j, k,
                Equiv.symm_apply_apply]
            rw [hset_eq]; rw [Int.modEq_iff_dvd] at hm; rcases hm with ⟨t, ht⟩
            rw [show (-2 : ℤ) ^ (3 - 1) = 4 by norm_num] at ht
            have hdvd2 : (2 : ℤ) ∣
                ((S₂.filter fun a ↦ ∀ l ∈ A, G₁'.Adj a (eC.symm l).1).card : ℤ) :=
              ⟨-(t + ∑ x : X_ge2, if ∀ l ∈ A, x.1 l = 1 then cVal x else 0), by linarith⟩
            rcases hdvd2 with ⟨m, hm'⟩; exact ⟨m.toNat, by omega⟩
  let G₁'' := twoLocalComp G₁' (S₂ : Set V)
  have hG₁''_S : ∀ u ∈ S, ∀ v : V, G₁''.Adj u v ↔ G₁'.Adj u v := fun u hu v ↦ by
    rw [twoLocalComp_adj, hemp_S S₂ hS₂_sub _ ⟨u, hu, fun _ h ↦ h.1⟩, Set.ncard_empty]
    simp only [Nat.zero_mod, OfNat.zero_ne_ofNat, iff_false, not_not]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨G₁'.ne_of_adj h, h⟩⟩
  have hInd₁'' : G₁''.IsIndepSet (S₁ : Set V) := fun u hu v hv hne hadj ↦
    hInd₁ (hS₁_sub hu) (hS₁_sub hv) hne ((hG₁''_S u (hS₁_sub hu) v).mp hadj)
  have hfinal_eq : localCompSet G₁'' (S₁ : Set V) = G₂' := by
    ext u v
    rw [localCompSet_adj]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ne_eq, not_false_eq_true, true_and]
      by_cases huS : u ∈ S
      · have hemp : {a ∈ (S₁ : Set V) | G₁''.Adj a u ∧ G₁''.Adj a v} = ∅ := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨ha, hau, _⟩
          have hau' := (hG₁''_S a (hS₁_sub ha) u).mp hau
          exact hInd₁ (hS₁_sub ha) huS (G₁'.ne_of_adj hau') hau'
        rw [hemp, Set.ncard_empty, show Odd (0 : ℕ) ↔ False by decide, iff_false, not_not,
          hG₁''_S u huS v, hAdjS u huS v]
      · by_cases hvS : v ∈ S
        · have hemp : {a ∈ (S₁ : Set V) | G₁''.Adj a u ∧ G₁''.Adj a v} = ∅ := by
            ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨ha, _, hav⟩
            have hav' := (hG₁''_S a (hS₁_sub ha) v).mp hav
            exact hInd₁ (hS₁_sub ha) hvS (G₁'.ne_of_adj hav') hav'
          rw [hemp, Set.ncard_empty, show Odd (0 : ℕ) ↔ False by decide, iff_false, not_not,
            G₁''.adj_comm u v, hG₁''_S v hvS u, hAdjS v hvS u, G₂'.adj_comm]
        · let i := eC ⟨u, Finset.mem_compl.mpr huS⟩
          let j := eC ⟨v, Finset.mem_compl.mpr hvS⟩
          have hij : i ≠ j := fun h ↦ huv (congrArg Subtype.val (eC.injective h))
          let A : Finset (Fin n) := {i, j}
          have hA2 : A.card = 2 := Finset.card_pair hij
          have hm := hmob2 A ⟨i, Finset.mem_insert_self i {j}⟩
          rw [hA2, hsum_Xge2 A (by omega)] at hm
          set k₂ := (S₂.filter fun a ↦ ∀ l ∈ A, G₁'.Adj a (eC.symm l).1).card
          set k₁ := (S₁.filter fun a ↦ ∀ l ∈ A, G₁'.Adj a (eC.symm l).1).card
          have hk₂_eq : Set.ncard {a ∈ (S₂ : Set V) | G₁'.Adj a u ∧ G₁'.Adj a v} = k₂ := by
            dsimp only [k₂]; rw [← Set.ncard_coe_finset]; congr 1; ext a
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, A,
              Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, i, j,
              Equiv.symm_apply_apply]
          have hk₁_eq : Set.ncard {a ∈ (S₁ : Set V) | G₁''.Adj a u ∧ G₁''.Adj a v} = k₁ := by
            dsimp only [k₁]; rw [← Set.ncard_coe_finset]; congr 1; ext a
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, A,
              Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, i, j,
              Equiv.symm_apply_apply]
            exact and_congr_right fun ha ↦
              and_congr (hG₁''_S a (hS₁_sub ha) u) (hG₁''_S a (hS₁_sub ha) v)
          have hsum_c_mod2 :
              (∑ x : X_ge2, if ∀ l ∈ A, x.1 l = 1 then cVal x else 0) ≡ (k₁ : ℤ) [ZMOD 2] := by
            rw [show k₁ = (Finset.univ.filter fun x : X_ge2 ↦
                Odd (cVal x) ∧ ∀ l ∈ A, x.1 l = 1).card from hcard_img (fun x ↦ Odd (cVal x)) A]
            have h1 : ((Finset.univ.filter fun x : X_ge2 ↦
                  Odd (cVal x) ∧ ∀ l ∈ A, x.1 l = 1).card : ℤ) =
                ∑ x : X_ge2, if ∀ l ∈ A, x.1 l = 1 then
                  (if Odd (cVal x) then (1 : ℤ) else 0) else 0 := by
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ ↦ by
                by_cases h1 : Odd (cVal x) <;> by_cases h2 : ∀ l ∈ A, x.1 l = 1 <;> simp [h1, h2]
            rw [h1]
            refine int_modEq_sum _ _ _ _ fun x _ ↦ ?_
            split_ifs with hall hodd
            · rcases hodd with ⟨m, hm'⟩; rw [Int.modEq_iff_dvd]; exact ⟨-m, by linarith⟩
            · rcases Int.not_odd_iff_even.mp hodd with ⟨m, hm'⟩
              rw [Int.modEq_iff_dvd]; exact ⟨-m, by linarith⟩
            · rfl
          have hE_iff : A ∈ edgeDiff ↔ ¬ (G₁'.Adj u v ↔ G₂'.Adj u v) := by
            simpa [A, i, j] using hEdgeDiff_pair i j hij
          have hmod8 : (-2 : ℤ) * (k₂ : ℤ) - 4 * (k₁ : ℤ) ≡
              (if ¬ (G₁'.Adj u v ↔ G₂'.Adj u v) then (4 : ℤ) else 0) [ZMOD 8] := by
            have h4c : 4 * (∑ x : X_ge2, if ∀ l ∈ A, x.1 l = 1 then cVal x else 0) ≡
                4 * (k₁ : ℤ) [ZMOD 8] := by
              rw [Int.modEq_iff_dvd] at hsum_c_mod2 ⊢
              rcases hsum_c_mod2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
            have h1 : (-2 : ℤ) *
                ((k₂ : ℤ) + 2 * ∑ x : X_ge2, if ∀ l ∈ A, x.1 l = 1 then cVal x else 0) =
                (-2 : ℤ) * (k₂ : ℤ) - 4 *
                  ∑ x : X_ge2, if ∀ l ∈ A, x.1 l = 1 then cVal x else 0 := by ring
            rw [show (-2 : ℤ) ^ (2 - 1) = -2 by norm_num, h1] at hm
            rw [ite_congr (propext hE_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)] at hm
            exact (hm.symm.trans (Int.ModEq.sub_left ((-2 : ℤ) * (k₂ : ℤ)) h4c)).symm
          rw [hk₁_eq, show G₁''.Adj u v ↔ ¬ (G₁'.Adj u v ↔ k₂ % 4 = 2) by
            rw [twoLocalComp_adj, hk₂_eq]; simp [huv]]
          rw [Int.modEq_iff_dvd] at hmod8
          rcases hmod8 with ⟨t, ht⟩
          by_cases h1 : G₁'.Adj u v <;> by_cases h2 : G₂'.Adj u v <;>
            by_cases hk1 : Odd k₁
          all_goals
            simp only [h1, h2, hk1, iff_true, iff_false, true_iff, false_iff,
              not_true_eq_false, not_false_eq_true, ↓reduceIte, not_not] at ht ⊢
            first
              | (rcases hk1 with ⟨m, hm'⟩; omega)
              | (rcases Nat.not_odd_iff_even.mp hk1 with ⟨m, hm'⟩; omega)
  exact ⟨S₂, h2inc, hfinal_eq ▸ lcRelated_localCompSet G₁'' S₁ hInd₁''⟩

/-! ### 4. Core Proposition 2 (`prop_lulc_less_than_31_qubits`) -/

/-- **Proposition 2 (`prop:lulc_less_than_31_qubits`, `claudet2025deciding`, `main.tex:363-366`)**:
if two graph states on at most 31 qubits are LU-equivalent, then the corresponding graphs are
related by a sequence of local complementations containing at most one 2-local complementation. -/
theorem prop_lulc_less_than_31_qubits {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V ≤ 31) (G₁ G₂ : SimpleGraph V)
    (hLU : LUEquiv (graphState G₁) (graphState G₂)) :
    LU2LCRelated G₁ G₂ := by
  classical
  obtain ⟨G₁', G₂', S, α, β, hLC1, hLC2, hInd₁, hInd₂, hAdjS, hEq⟩ :=
    luEquiv_graphState_to_xRot_zRot G₁ G₂ hLU
  set Sc : Finset V := Sᶜ
  set n : ℕ := Sc.card
  let eC : ↥Sc ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe Sc)
  let liftY : (Fin n → ZMod 2) → (V → ZMod 2) := fun y v ↦
    if hv : v ∈ Sc then y (eC ⟨v, hv⟩) else 0
  let edgeDiff : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard 2 |>.filter fun E ↦
      ∃ i j : Fin n, i ≠ j ∧ E = {i, j} ∧
        ¬ (G₁'.Adj (eC.symm i).1 (eC.symm j).1 ↔ G₂'.Adj (eC.symm i).1 (eC.symm j).1)
  have hEdgeDiff_pair : ∀ (i j : Fin n), i ≠ j →
      (({i, j} : Finset (Fin n)) ∈ edgeDiff ↔
        ¬ (G₁'.Adj (eC.symm i).1 (eC.symm j).1 ↔ G₂'.Adj (eC.symm i).1 (eC.symm j).1)) := by
    intro i j hij
    simp only [edgeDiff, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      Finset.card_pair hij, true_and]
    constructor
    · rintro ⟨i', j', _, heq, hxor⟩
      have hi' : i' ∈ ({i, j} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i' {j'}
      have hj' : j' ∈ ({i, j} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j')
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact (by simp [SimpleGraph.irrefl] at hxor)
      · exact hxor
      · simpa [G₁'.adj_comm, G₂'.adj_comm] using hxor
      · exact (by simp [SimpleGraph.irrefl] at hxor)
    · intro hxor; exact ⟨i, j, hij, rfl, hxor⟩
  let qInt : (Fin n → ZMod 2) → ℤ := fun y ↦
    (edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1).card
  -- Step 1: Extract the real congruence for every `y : Fin n → ZMod 2`!
  have hreal_congr : ∀ y : Fin n → ZMod 2, ∃ k : ℤ,
      (∑ u ∈ S, (if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
          α u / Real.pi else 0)) +
      (∑ v ∈ Sc, if liftY y v = 1 then β v / Real.pi else 0) =
      (qInt y : ℝ) + 2 * (k : ℝ) := by
    intro y
    have hpt := congrFun (congrArg WithLp.ofLp hEq) (liftY y)
    rw [tensorLin_xRot_zRot_graphState G₁' S hInd₁, graphState_ofLp_eq_graphPhase,
      graphState_ofLp_eq_graphPhase] at hpt
    have hnorm_ne : ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))))
    have hph_eq :
        (∏ v ∈ Sc, if liftY y v = 0 then (1 : ℂ) else Complex.exp (Complex.I * β v)) *
        (∏ u ∈ S, if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
          Complex.exp (Complex.I * α u) else 1) *
        graphPhase G₁' (liftY y) = graphPhase G₂' (liftY y) :=
      mul_left_cancel₀ hnorm_ne (by linear_combination hpt)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hprodZ : (∏ v ∈ Sc, if liftY y v = 0 then (1 : ℂ) else Complex.exp (Complex.I * β v)) =
        Complex.exp (Complex.I * ((Real.pi : ℂ) *
          ((∑ v ∈ Sc, if liftY y v = 1 then β v / Real.pi else 0 : ℝ) : ℂ))) := by
      have hterm : ∀ v ∈ Sc,
          (if liftY y v = 0 then (1 : ℂ) else Complex.exp (Complex.I * β v)) =
          Complex.exp (Complex.I * ((Real.pi : ℂ) *
            ((if liftY y v = 1 then β v / Real.pi else 0 : ℝ) : ℂ))) := fun v _ ↦ by
        rcases z2_cases (liftY y v) with h0 | h1
        · simp [h0]
        · simp only [h1, z2_zero_ne_one.symm, ↓reduceIte]; congr 1; push_cast; field_simp [hpi]
      rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      push_cast; rfl
    have hprodX :
        (∏ u ∈ S, if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
          Complex.exp (Complex.I * α u) else 1) =
        Complex.exp (Complex.I * ((Real.pi : ℂ) * ((∑ u ∈ S,
          if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
            α u / Real.pi else 0 : ℝ) : ℂ))) := by
      have hterm : ∀ u ∈ S,
          (if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
            Complex.exp (Complex.I * α u) else 1) =
          Complex.exp (Complex.I * ((Real.pi : ℂ) *
            ((if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
              α u / Real.pi else 0 : ℝ) : ℂ))) := fun u _ ↦ by
        split_ifs
        · congr 1; push_cast; field_simp [hpi]
        · simp
      rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      push_cast; rfl
    -- Compute `graphPhase G₁' (liftY y) * graphPhase G₂' (liftY y) = (-1) ^ (qInt y)`!
    have hphase_ratio : graphPhase G₁' (liftY y) * graphPhase G₂' (liftY y) =
        Complex.exp (Complex.I * ((Real.pi : ℂ) * ((qInt y : ℝ) : ℂ))) := by
      have hpm1 : ∀ G : SimpleGraph V,
          graphPhase G (liftY y) =
            ∏ E ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
              if (∀ i ∈ E, y i = 1) ∧
                  ∃ i j : Fin n, i ≠ j ∧ E = {i, j} ∧ G.Adj (eC.symm i).1 (eC.symm j).1
              then (-1 : ℂ) else 1 := by
        intro G
        rw [graphPhase_eq]
        let P2 := (Finset.univ : Finset (Fin n)).powersetCard 2
        have hsplit_e : G.edgeFinset =
            (G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ Sc) ∪
            (G.edgeFinset.filter fun e ↦ ∃ w ∈ e, w ∉ Sc) := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h : ∀ w ∈ e, w ∈ Sc
          · exact ⟨fun he ↦ Or.inl ⟨he, h⟩, fun ho ↦ ho.elim And.left And.left⟩
          · have h' : ∃ w ∈ e, w ∉ Sc := by push Not at h; exact h
            exact ⟨fun he ↦ Or.inr ⟨he, h'⟩, fun ho ↦ ho.elim And.left And.left⟩
        have hdisj_e : Disjoint
            (G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ Sc)
            (G.edgeFinset.filter fun e ↦ ∃ w ∈ e, w ∉ Sc) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases (Finset.mem_filter.mp h2).2 with ⟨w, hwe, hw⟩
          exact hw ((Finset.mem_filter.mp h1).2 w hwe)
        rw [hsplit_e, Finset.prod_union hdisj_e]
        have hout1 : ∏ e ∈ G.edgeFinset.filter (fun e ↦ ∃ w ∈ e, w ∉ Sc),
            (if ∀ w ∈ e, liftY y w = 1 then (-1 : ℂ) else 1) = 1 :=
          Finset.prod_eq_one fun e he ↦ by
            rcases (Finset.mem_filter.mp he).2 with ⟨w, hwe, hw⟩
            have h0 : liftY y w = 0 := dite_eq_right hw
            rw [ite_eq_right (fun hall ↦ z2_zero_ne_one (h0.symm.trans (hall w hwe)))]
        rw [hout1, mul_one]
        have hrhs_filt :
            (∏ E ∈ P2, if (∀ i ∈ E, y i = 1) ∧
                ∃ i j : Fin n, i ≠ j ∧ E = {i, j} ∧ G.Adj (eC.symm i).1 (eC.symm j).1
              then (-1 : ℂ) else 1) =
            ∏ E ∈ P2.filter (fun E ↦
                ∃ i j : Fin n, i ≠ j ∧ E = {i, j} ∧ G.Adj (eC.symm i).1 (eC.symm j).1),
              if ∀ i ∈ E, y i = 1 then (-1 : ℂ) else 1 := by
          rw [← Finset.prod_filter, ← Finset.prod_filter, Finset.filter_filter]
          congr 1; ext E; simp only [Finset.mem_filter]; tauto
        rw [hrhs_filt]
        refine Finset.prod_nbij
          (fun e ↦ (Finset.univ : Finset (Fin n)).filter fun i ↦ (eC.symm i).1 ∈ e) ?_ ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ u v =>
            have huv : G.Adj u v := he.1
            have hu : u ∈ Sc := he.2 u (Sym2.mem_mk_left u v)
            have hv : v ∈ Sc := he.2 v (Sym2.mem_mk_right u v)
            let i := eC ⟨u, hu⟩
            let j := eC ⟨v, hv⟩
            have hij : i ≠ j := fun h ↦ G.ne_of_adj huv (congrArg Subtype.val (eC.injective h))
            have hset : (Finset.univ.filter fun k : Fin n ↦ (eC.symm k).1 ∈ s(u, v)) = {i, j} := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (h | h)
                · left; exact eC.symm_apply_eq.mp (Subtype.ext h : eC.symm k = ⟨u, hu⟩)
                · right; exact eC.symm_apply_eq.mp (Subtype.ext h : eC.symm k = ⟨v, hv⟩)
              · rintro (rfl | rfl)
                · left; simp [i]
                · right; simp [j]
            rw [hset]
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              Finset.card_pair hij⟩, i, j, hij, rfl, by simpa [i, j] using huv⟩
        · intro e₁ h₁ e₂ h₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at h₁ h₂
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              have hu₁ : u₁ ∈ Sc := h₁.2 u₁ (Sym2.mem_mk_left u₁ v₁)
              have hv₁ : v₁ ∈ Sc := h₁.2 v₁ (Sym2.mem_mk_right u₁ v₁)
              have h1u : eC ⟨u₁, hu₁⟩ ∈
                  Finset.univ.filter (fun k : Fin n ↦ (eC.symm k).1 ∈ s(u₂, v₂)) := by
                dsimp only at heq; rw [← heq]; simp
              have h1v : eC ⟨v₁, hv₁⟩ ∈
                  Finset.univ.filter (fun k : Fin n ↦ (eC.symm k).1 ∈ s(u₂, v₂)) := by
                dsimp only at heq; rw [← heq]; simp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
                Sym2.mem_iff] at h1u h1v
              have hne1 : u₁ ≠ v₁ := G.ne_of_adj h₁.1
              rcases h1u with rfl | rfl <;> rcases h1v with rfl | rfl
              · exact (hne1 rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hne1 rfl).elim
        · intro E hE
          simp only [Finset.mem_coe, Finset.mem_filter] at hE
          obtain ⟨_, i, j, hij, rfl, hadj⟩ := hE
          refine ⟨s((eC.symm i).1, (eC.symm j).1), ?_, ?_⟩
          · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun w hw ↦ ?_⟩)
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact (eC.symm i).2
            · exact (eC.symm j).2
          · ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (h | h)
              · left; exact eC.symm.injective (Subtype.ext h)
              · right; exact eC.symm.injective (Subtype.ext h)
            · rintro (rfl | rfl) <;> simp
        · intro e he
          simp only [Finset.mem_filter] at he
          have hiff : (∀ w ∈ e, liftY y w = 1) ↔
              (∀ i ∈ Finset.univ.filter (fun k : Fin n ↦ (eC.symm k).1 ∈ e), y i = 1) := by
            constructor
            · intro h i hi
              have hmem := (Finset.mem_filter.mp hi).2
              simpa [liftY, (eC.symm i).2] using h (eC.symm i).1 hmem
            · intro h w hw
              have hwC := he.2 w hw
              have hi := h (eC ⟨w, hwC⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw⟩)
              simpa [liftY, hwC] using hi
          simp [hiff]
      rw [hpm1 G₁', hpm1 G₂', ← Finset.prod_mul_distrib]
      have hterm_diff : ∀ E ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          (if (∀ i ∈ E, y i = 1) ∧
              ∃ i j : Fin n, i ≠ j ∧ E = {i, j} ∧ G₁'.Adj (eC.symm i).1 (eC.symm j).1
            then (-1 : ℂ) else 1) *
          (if (∀ i ∈ E, y i = 1) ∧
              ∃ i j : Fin n, i ≠ j ∧ E = {i, j} ∧ G₂'.Adj (eC.symm i).1 (eC.symm j).1
            then (-1 : ℂ) else 1) =
          if E ∈ edgeDiff.filter (fun E ↦ ∀ i ∈ E, y i = 1) then (-1 : ℂ) else 1 := by
        intro E hE
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hE).2
        have hadj_iff : ∀ G : SimpleGraph V,
            (∃ i' j' : Fin n, i' ≠ j' ∧ ({i, j} : Finset (Fin n)) = {i', j'} ∧
              G.Adj (eC.symm i').1 (eC.symm j').1) ↔ G.Adj (eC.symm i).1 (eC.symm j).1 := fun G ↦ by
          constructor
          · rintro ⟨i', j', _, heq, h⟩
            have hi' : i' ∈ ({i, j} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i' {j'}
            have hj' : j' ∈ ({i, j} : Finset (Fin n)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j')
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
            rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
            · exact (G.ne_of_adj h rfl).elim
            · exact h
            · exact h.symm
            · exact (G.ne_of_adj h rfl).elim
          · intro h; exact ⟨i, j, hij, rfl, h⟩
        have hmem_diff : ({i, j} : Finset (Fin n)) ∈ edgeDiff.filter (fun E ↦ ∀ k ∈ E, y k = 1) ↔
            (∀ k ∈ ({i, j} : Finset (Fin n)), y k = 1) ∧
              ¬ (G₁'.Adj (eC.symm i).1 (eC.symm j).1 ↔ G₂'.Adj (eC.symm i).1 (eC.symm j).1) := by
          rw [Finset.mem_filter, hEdgeDiff_pair i j hij]; tauto
        simp only [hadj_iff, hmem_diff, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq]
        by_cases hy : y i = 1 ∧ y j = 1 <;>
          by_cases h1 : G₁'.Adj (eC.symm i).1 (eC.symm j).1 <;>
          by_cases h2 : G₂'.Adj (eC.symm i).1 (eC.symm j).1 <;>
          simp [hy, h1, h2]
      rw [Finset.prod_congr rfl hterm_diff, ← Finset.prod_filter]
      have hsub : edgeDiff.filter (fun E ↦ ∀ i ∈ E, y i = 1) ⊆
          (Finset.univ : Finset (Fin n)).powersetCard 2 :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hfilt_eq : ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
          (fun E ↦ E ∈ edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1) =
          edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1 := by
        ext E; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub (Finset.mem_filter.mpr h), h⟩⟩
      rw [hfilt_eq, Finset.prod_const]
      have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) * ((qInt y : ℝ) : ℂ))) =
          (-1 : ℂ) ^ (edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1).card := by
        have h : Complex.I * ((Real.pi : ℂ) * ((qInt y : ℝ) : ℂ)) =
            ((edgeDiff.filter fun E ↦ ∀ i ∈ E, y i = 1).card : ℕ) * (Real.pi * Complex.I) := by
          simp only [qInt]; push_cast; ring
        rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      exact hexp.symm
    have hsq1 : graphPhase G₁' (liftY y) * graphPhase G₁' (liftY y) = 1 := by
      rw [graphPhase_eq, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun e _ ↦ by split_ifs <;> norm_num
    have hexp_eq :
        Complex.exp (Complex.I * ((Real.pi : ℂ) *
          (((∑ u ∈ S, if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
              α u / Real.pi else 0) +
            (∑ v ∈ Sc, if liftY y v = 1 then β v / Real.pi else 0) - (qInt y : ℝ) : ℝ) : ℂ))) =
        1 := by
      rw [hprodZ, hprodX] at hph_eq
      have hmul := congrArg (· * graphPhase G₁' (liftY y)) hph_eq
      rw [mul_comm (graphPhase G₂' _) (graphPhase G₁' _), hphase_ratio, mul_assoc, hsq1,
        mul_one, ← Complex.exp_add] at hmul
      have hdiv := congrArg (· * Complex.exp (-(Complex.I * ((Real.pi : ℂ) * ((qInt y : ℝ) : ℂ)))))
        hmul
      rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hdiv
      convert hdiv using 2; push_cast; ring
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    refine ⟨k, ?_⟩
    have hIpi : Complex.I * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hC : ((∑ u ∈ S, if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
          α u / Real.pi else 0) +
        (∑ v ∈ Sc, if liftY y v = 1 then β v / Real.pi else 0) - (qInt y : ℝ) : ℂ) =
        (2 * (k : ℝ) : ℂ) := by
      refine mul_left_cancel₀ hIpi ?_
      have hk' : Complex.I * Real.pi *
          ((∑ u ∈ S, if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
              α u / Real.pi else 0) +
            (∑ v ∈ Sc, if liftY y v = 1 then β v / Real.pi else 0) - (qInt y : ℝ) : ℂ) =
          k * (2 * Real.pi * Complex.I) := by
        convert hk using 1; push_cast; ring
      rw [hk']; push_cast; ring
    have hR : (∑ u ∈ S, if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
          α u / Real.pi else 0) +
        (∑ v ∈ Sc, if liftY y v = 1 then β v / Real.pi else 0) - (qInt y : ℝ) =
        2 * (k : ℝ) := by exact_mod_cast hC
    linarith
  choose kInt hkInt using hreal_congr
  -- Step 2: Obtain a rational solution via `exists_rat_mulVec_of_real` and clear odd denominator!
  let M_rat : Matrix (Fin n → ZMod 2) (↥S ⊕ ↥Sc) ℚ := Matrix.of fun y t ↦
    match t with
    | Sum.inl u => if Odd (Sc.filter fun v ↦ G₁'.Adj u.1 v ∧ liftY y v = 1).card then 1 else 0
    | Sum.inr v => if liftY y v.1 = 1 then 1 else 0
  let b_rat : (Fin n → ZMod 2) → ℚ := fun y ↦ (qInt y : ℚ) + 2 * (kInt y : ℚ)
  have hreal_sol : ∃ x : (↥S ⊕ ↥Sc) → ℝ,
      (M_rat.map (Rat.cast : ℚ → ℝ)) *ᵥ x = fun y ↦ (b_rat y : ℝ) := by
    refine ⟨fun t ↦ match t with | Sum.inl u => α u.1 / Real.pi | Sum.inr v => β v.1 / Real.pi, ?_⟩
    ext y
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_rat, b_rat, Matrix.of_apply,
      Fintype.sum_sum_type]
    have h1 : (∑ u : S,
        Rat.cast (if Odd (Sc.filter fun v ↦ G₁'.Adj u.1 v ∧ liftY y v = 1).card then (1 : ℚ)
          else 0) * (α u.1 / Real.pi)) =
        ∑ u ∈ S, if Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card then
          α u / Real.pi else 0 := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    have h2 : (∑ v : Sc,
        Rat.cast (if liftY y v.1 = 1 then (1 : ℚ) else 0) * (β v.1 / Real.pi)) =
        ∑ v ∈ Sc, if liftY y v = 1 then β v / Real.pi else 0 := by
      rw [← Finset.sum_coe_sort Sc]
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    rw [h1, h2, hkInt y]; push_cast; rfl
  obtain ⟨x_rat, hx_rat⟩ := exists_rat_mulVec_of_real M_rat b_rat hreal_sol
  let D : ℕ := ∏ t : ↥S ⊕ ↥Sc, (x_rat t).den
  have hD_pos : 0 < D := Finset.prod_pos fun t _ ↦ (x_rat t).pos
  let r₀ : ℕ := D.factorization 2
  let d_odd : ℕ := D / 2 ^ r₀
  have hD_fac : 2 ^ r₀ * d_odd = D := Nat.mul_div_cancel' (Nat.ordProj_dvd D 2)
  have hd_odd : Odd d_odd := by
    have hndvd : ¬ 2 ∣ d_odd := Nat.not_dvd_ordCompl Nat.prime_two hD_pos.ne'
    exact Nat.odd_iff.mpr (by omega)
  let intVal : (↥S ⊕ ↥Sc) → ℤ := fun t ↦ (x_rat t).num * ((D / (x_rat t).den : ℕ) : ℤ)
  have hintVal_eq : ∀ t : ↥S ⊕ ↥Sc, (intVal t : ℚ) = (D : ℚ) * x_rat t := fun t ↦ by
    have hdvd : (x_rat t).den ∣ D :=
      Finset.dvd_prod_of_mem (fun s ↦ (x_rat s).den) (Finset.mem_univ t)
    have hdiv : ((x_rat t).den : ℚ) * ((D / (x_rat t).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hnum : x_rat t * ((x_rat t).den : ℚ) = ((x_rat t).num : ℚ) := Rat.mul_den_eq_num (x_rat t)
    simp only [intVal, Int.cast_mul, Int.cast_natCast, ← hdiv]
    linear_combination -((D / (x_rat t).den : ℕ) : ℚ) * hnum
  -- Aggregate `intVal` onto `Fin n → ZMod 2` (with `B₀ 0 = 0`)!
  let nbrVec : V → (Fin n → ZMod 2) := fun u i ↦ if G₁'.Adj u (eC.symm i).1 then 1 else 0
  have hdot_nbr : ∀ (u : V) (y : Fin n → ZMod 2),
      (nbrVec u ⬝ᵥ y = 1) ↔ Odd (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card := by
    intro u y
    have hcard_eq : (Sc.filter fun v ↦ G₁'.Adj u v ∧ liftY y v = 1).card =
        (Finset.univ.filter fun i : Fin n ↦ G₁'.Adj u (eC.symm i).1 ∧ y i = 1).card := by
      refine Finset.card_bij (fun v hv ↦ eC ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        simpa [liftY, hv.1] using hv.2
      · intro v₁ hv₁ v₂ hv₂ h
        exact congrArg Subtype.val (eC.injective h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨(eC.symm i).1, Finset.mem_filter.mpr ⟨(eC.symm i).2, hi.1, by
          simpa [liftY, (eC.symm i).2] using hi.2⟩, by simp⟩
    rw [hcard_eq]
    have hsum : nbrVec u ⬝ᵥ y =
        ((Finset.univ.filter fun i : Fin n ↦ G₁'.Adj u (eC.symm i).1 ∧ y i = 1).card : ZMod 2) := by
      simp only [dotProduct, nbrVec, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : G₁'.Adj u (eC.symm i).1 <;> rcases z2_cases (y i) with h2 | h2 <;>
        simp [h1, h2]
    rw [hsum, ← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
    rcases z2_cases (((Finset.univ.filter fun i : Fin n ↦
      G₁'.Adj u (eC.symm i).1 ∧ y i = 1).card : ℕ) : ZMod 2) with h | h <;> simp [h]
  let allowedSupp : Finset (Fin n → ZMod 2) :=
    (Finset.univ.image (fun i : Fin n ↦ Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2))) ∪
      (S.image nbrVec)
  have hallow_card : allowedSupp.card ≤ 31 := by
    calc allowedSupp.card
        ≤ (Finset.univ.image
              (fun i : Fin n ↦ Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2))).card +
            (S.image nbrVec).card := Finset.card_union_le _ _
      _ ≤ Finset.univ.card + S.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = Sc.card + S.card := by simp [n]
      _ = Fintype.card V := by rw [add_comm, Finset.card_add_card_compl]
      _ ≤ 31 := hcard
  let B₀ : (Fin n → ZMod 2) → ℤ := fun x ↦
    if x = 0 then 0 else
      (∑ u ∈ S.attach.filter (fun u ↦ nbrVec u.1 = x), intVal (Sum.inl u)) +
      (∑ v ∈ Sc.attach.filter (fun v ↦ Pi.single (M := fun _ ↦ ZMod 2) (eC v) (1 : ZMod 2) = x),
        intVal (Sum.inr v))
  have hB₀_supp : ∀ x, B₀ x ≠ 0 → x ∈ allowedSupp := by
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ hx (by simp [B₀, h])
    simp only [B₀, hx0, ↓reduceIte] at hx
    by_contra hnot
    have h1 : S.attach.filter (fun u ↦ nbrVec u.1 = x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨u.1, u.2, (Finset.mem_filter.mp hu).2⟩))
    have h2 : Sc.attach.filter
        (fun v ↦ Pi.single (M := fun _ ↦ ZMod 2) (eC v) (1 : ZMod 2) = x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨eC v, Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩))
    rw [h1, h2] at hx; simp at hx
  have hB₀_congr : ∀ y : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, if (x ⬝ᵥ y) = 1 then B₀ x else 0) ≡
        (2 : ℤ) ^ r₀ * qInt y [ZMOD (2 : ℤ) ^ (r₀ + 1)] := by
    intro y
    have hsum_eq :
        (∑ x : Fin n → ZMod 2, if (x ⬝ᵥ y) = 1 then B₀ x else 0) =
        (∑ u : S, if nbrVec u.1 ⬝ᵥ y = 1 then intVal (Sum.inl u) else 0) +
        (∑ v : Sc, if liftY y v.1 = 1 then intVal (Sum.inr v) else 0) := by
      have hterm : ∀ x : Fin n → ZMod 2,
          (if x ⬝ᵥ y = 1 then B₀ x else 0) =
          (if x ⬝ᵥ y = 1 then
              ∑ u ∈ S.attach.filter (fun u ↦ nbrVec u.1 = x), intVal (Sum.inl u) else 0) +
          (if x ⬝ᵥ y = 1 then
              ∑ v ∈ Sc.attach.filter
                (fun v ↦ Pi.single (M := fun _ ↦ ZMod 2) (eC v) (1 : ZMod 2) = x),
                intVal (Sum.inr v) else 0) := fun x ↦ by
        by_cases hx0 : x = 0
        · subst hx0; simp [B₀]
        · simp only [B₀, hx0, ↓reduceIte]; split_ifs <;> simp
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset S))
          (g := fun u : S ↦ nbrVec u.1)
          (f := fun u : S ↦ if nbrVec u.1 ⬝ᵥ y = 1 then intVal (Sum.inl u) else 0)
        rw [← hfib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hfilt : S.attach.filter (fun u ↦ nbrVec u.1 = x) =
            Finset.univ.filter (fun u : S ↦ nbrVec u.1 = x) := by ext u; simp
        rw [hfilt]
        by_cases hxy : x ⬝ᵥ y = 1
        · rw [ite_eq_left hxy]
          refine Finset.sum_congr rfl fun u hu ↦ by
            rw [(Finset.mem_filter.mp hu).2, ite_eq_left hxy]
        · rw [ite_eq_right hxy]
          exact (Finset.sum_eq_zero fun u hu ↦ by
            rw [(Finset.mem_filter.mp hu).2, ite_eq_right hxy]).symm
      · have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset Sc))
          (g := fun v : Sc ↦ Pi.single (M := fun _ ↦ ZMod 2) (eC v) (1 : ZMod 2))
          (f := fun v : Sc ↦ if liftY y v.1 = 1 then intVal (Sum.inr v) else 0)
        rw [← hfib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hfilt : Sc.attach.filter
            (fun v ↦ Pi.single (M := fun _ ↦ ZMod 2) (eC v) (1 : ZMod 2) = x) =
            Finset.univ.filter
              (fun v : Sc ↦ Pi.single (M := fun _ ↦ ZMod 2) (eC v) (1 : ZMod 2) = x) := by
          ext v; simp
        rw [hfilt]
        have hlift_dot : ∀ v : Sc,
            liftY y v.1 = Pi.single (M := fun _ ↦ ZMod 2) (eC v) (1 : ZMod 2) ⬝ᵥ y := fun v ↦ by
          simp [liftY, v.2, dotProduct, Pi.single_apply]
        by_cases hxy : x ⬝ᵥ y = 1
        · rw [ite_eq_left hxy]
          refine Finset.sum_congr rfl fun v hv ↦ by
            rw [hlift_dot v, (Finset.mem_filter.mp hv).2, ite_eq_left hxy]
        · rw [ite_eq_right hxy]
          exact (Finset.sum_eq_zero fun v hv ↦ by
            rw [hlift_dot v, (Finset.mem_filter.mp hv).2, ite_eq_right hxy]).symm
    rw [hsum_eq]
    have hmul_D :
        ((∑ u : S, if nbrVec u.1 ⬝ᵥ y = 1 then intVal (Sum.inl u) else 0) +
          (∑ v : Sc, if liftY y v.1 = 1 then intVal (Sum.inr v) else 0) : ℚ) =
        (D : ℚ) * b_rat y := by
      have hy := congrFun hx_rat y
      rw [← hy]
      simp only [Matrix.mulVec, dotProduct, M_rat, Matrix.of_apply, Fintype.sum_sum_type,
        mul_add, Finset.mul_sum]
      push_cast
      congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        change ((if nbrVec u.1 ⬝ᵥ y = 1 then intVal (Sum.inl u) else 0 : ℤ) : ℚ) = _
        by_cases h : nbrVec u.1 ⬝ᵥ y = 1
        · rw [ite_eq_left h, ite_eq_left ((hdot_nbr u.1 y).mp h), one_mul, hintVal_eq]
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((hdot_nbr u.1 y).mpr h'))]; simp
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs
        · rw [one_mul, hintVal_eq]
        · simp
    have hmul_int :
        (∑ u : S, if nbrVec u.1 ⬝ᵥ y = 1 then intVal (Sum.inl u) else 0) +
          (∑ v : Sc, if liftY y v.1 = 1 then intVal (Sum.inr v) else 0) =
        (D : ℤ) * (qInt y + 2 * kInt y) := by
      dsimp only [b_rat] at hmul_D; exact_mod_cast hmul_D
    rw [hmul_int, ← hD_fac]
    rcases hd_odd with ⟨m_odd, hm_odd⟩
    rw [hm_odd, Int.modEq_iff_dvd]
    refine ⟨-(m_odd * qInt y + (2 * m_odd + 1) * kInt y), ?_⟩
    push_cast; rw [pow_succ]; ring
  have hEdge2 : ∀ E ∈ edgeDiff, E.card = 2 := fun E hE ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2
  obtain ⟨B, _, hBsupp, hBcongr⟩ :=
    rm_descent_to_mod8 edgeDiff hEdge2 allowedSupp hallow_card r₀ B₀ (by simp [B₀]) hB₀_supp
      hB₀_congr
  obtain ⟨S₂, h2inc, hLC12⟩ :=
    lu2lc_of_mod8_solution G₁' G₂' S n hInd₁ hAdjS eC edgeDiff hEdgeDiff_pair hEdge2 B hBsupp
      hBcongr
  exact (lu2lcRelated_iff G₁ G₂).mpr (Or.inr ⟨G₁', (S₂ : Set V), hLC1, h2inc, hLC12.trans hLC2⟩)

end Papers.arxiv_2603_25219

end
