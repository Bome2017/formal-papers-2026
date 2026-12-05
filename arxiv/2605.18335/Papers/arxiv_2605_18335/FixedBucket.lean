module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Second-Order
   Expected Maximum-Load Bounds for Binary Linear Hashing", arXiv:2605.18335,
   https://arxiv.org/abs/2605.18335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18335.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.LiminfLimsup

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Papers.arxiv_2605_18335.FiniteFieldCounting

/-!
# Fixed-Bucket Tail Bounds and Subspace Sharpness Constructions

This module formalizes Section 2 and Appendix B of `arXiv:2605.18335`:

- **Lemma 1 (`lem:independent-tuples`)**: `card_independent_tuples_ge` — lower bound on ordered
  linearly independent `a`-tuples inside a set of `q` nonzero vectors in `𝔽₂^n`.
- **Theorem 12 (`thm:fixed-bucket-m-n`)** & **Theorem 2 (`thm:fixed-bucket`)**:
  `fixed_bucket_tail_general` and `fixed_bucket_tail` — fixed-bucket tail upper bounds via
  Markov's inequality on independent tuples.
- **Corollary 13 (`cor:dyadic-fixed-bucket-m-n`)** & **Corollary 3 (`cor:dyadic-fixed-bucket`)**:
  `dyadic_fixed_bucket_tail_general` and `dyadic_fixed_bucket_tail` — dyadic threshold bounds
  `Pr[Z_y > 2^a - 2] ≤ γ⁻¹ λ^a 2^{-a^2}` and `γ⁻¹ 2^{-a^2}`.
- **Remarks 5 & 16**: `maxLoad_union_bound`, `fixed_bucket_tail_with_zero_ne`,
  `fixed_bucket_tail_with_zero_eq`.
- **Proposition 14 (`prop:fixed-bucket-m-n-lower`)**: `fixed_bucket_lower_bound_general` —
  subspace lower bound `Pr[Z_0 > 2^a - 2] ≥ γ² λ^a 2^{-a^2}` for `m = 2^d`, `n = 2^ℓ`.
- **Proposition 4 (`prop:fixed-bucket-sharpness`)**: `fixed_bucket_sharpness` — asymptotic
  tightness `liminf_{m→∞} Pr[Z_0 > 2^a - 2] ≥ γ⁻¹ 2^{-a^2} (1 - 2^{-a})²`.
-/

public section

namespace Papers.arxiv_2605_18335

open scoped BigOperators ENNReal

/-! ### Base-2 ceiling logarithm helpers -/

/-- If `a = ⌈log₂ m⌉₊` for `m ≥ 1`, then `2^j < m` for every `j < a`. -/
theorem two_pow_lt_of_lt_ceil_logb_two {m a j : ℕ} (hm : 1 ≤ m)
    (ha : a = ⌈Real.logb 2 (m : ℝ)⌉₊) (hj : j < a) :
    2 ^ j < m := by
  have hlt_ceil : j < ⌈Real.logb 2 (m : ℝ)⌉₊ := ha ▸ hj
  have hlt_real : (j : ℝ) < Real.logb 2 (m : ℝ) := Nat.lt_ceil.mp hlt_ceil
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_lt : (2 : ℝ) ^ (j : ℝ) < (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_real
  rw [Real.rpow_natCast, Real.rpow_logb two_pos one_lt_two.ne' hm_pos] at hpow_lt
  exact_mod_cast hpow_lt

/-- `⌈log₂(2^a)⌉₊ = a`. -/
theorem ceil_logb_two_pow (a : ℕ) : ⌈Real.logb 2 ((2 : ℝ) ^ a)⌉₊ = a := by
  rw [Real.logb_two_pow]
  exact Nat.ceil_natCast a

/-! ### Lemma 1: Independent tuples in a set of distinct nonzero vectors -/

private theorem card_independent_tuples_ge_aux {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (h0 : (0 : Fin n → ZMod 2) ∉ A) :
    ∀ k : ℕ, (∀ j < k, 2 ^ j < A.card + 1) →
      ∏ j ∈ Finset.range k, (A.card + 1 - 2 ^ j) ≤
        Nat.card {v : Fin k → (Fin n → ZMod 2) //
          (∀ i, v i ∈ A) ∧ LinearIndependent (ZMod 2) v} := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.prod_range_zero]
    let _ : Unique {v : Fin 0 → (Fin n → ZMod 2) //
        (∀ i, v i ∈ A) ∧ LinearIndependent (ZMod 2) v} :=
      { default := ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    rw [Nat.card_unique]
  | succ k ih =>
    intro hk
    rw [Finset.prod_range_succ]
    have ihk := ih (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj))
    let S_k := {u : Fin k → (Fin n → ZMod 2) // (∀ i, u i ∈ A) ∧ LinearIndependent (ZMod 2) u}
    let S_succ := {v : Fin (k + 1) → (Fin n → ZMod 2) //
      (∀ i, v i ∈ A) ∧ LinearIndependent (ZMod 2) v}
    let toF : S_succ →
        Σ u : S_k, {w : Fin n → ZMod 2 // w ∈ A ∧ w ∉ Submodule.span (ZMod 2) (Set.range u.val)} :=
      fun v ↦
        let u := Fin.init v.val
        let w := v.val (Fin.last k)
        have hsnoc : Fin.snoc u w = v.val := Fin.snoc_init_self v.val
        have hli := (linearIndependent_snoc_iff u w).mp (hsnoc.symm ▸ v.property.2)
        have huA : ∀ i : Fin k, u i ∈ A := fun i ↦ v.property.1 i.castSucc
        have hwA : w ∈ A := v.property.1 (Fin.last k)
        ⟨⟨u, huA, hli.1⟩, ⟨w, hwA, hli.2⟩⟩
    let invF : (Σ u : S_k,
          {w : Fin n → ZMod 2 // w ∈ A ∧ w ∉ Submodule.span (ZMod 2) (Set.range u.val)}) →
        S_succ :=
      fun ⟨u, w⟩ ↦
        ⟨Fin.snoc u.val w.val,
          fun j ↦ Fin.lastCases (by simpa using w.property.1)
            (fun i ↦ by simpa using u.property.1 i) j,
          (linearIndependent_snoc_iff u.val w.val).mpr ⟨u.property.2, w.property.2⟩⟩
    let e : S_succ ≃
        Σ u : S_k, {w : Fin n → ZMod 2 // w ∈ A ∧ w ∉ Submodule.span (ZMod 2) (Set.range u.val)} :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨⟨u, huA, hu⟩, ⟨w, hwA, hw⟩⟩ ↦ by
          dsimp only [toF, invF]
          have hinit := Fin.init_snoc (α := fun _ ↦ (Fin n → ZMod 2)) w u
          have hlast := Fin.snoc_last (α := fun _ ↦ (Fin n → ZMod 2)) w u
          have hsub : ∀ {u₁ u₂ : Fin k → (Fin n → ZMod 2)}
              {hu₁ : (∀ i, u₁ i ∈ A) ∧ LinearIndependent (ZMod 2) u₁}
              {hu₂ : (∀ i, u₂ i ∈ A) ∧ LinearIndependent (ZMod 2) u₂}
              {w₁ w₂ : Fin n → ZMod 2}
              {hw₁ : w₁ ∈ A ∧ w₁ ∉ Submodule.span (ZMod 2) (Set.range u₁)}
              {hw₂ : w₂ ∈ A ∧ w₂ ∉ Submodule.span (ZMod 2) (Set.range u₂)},
              u₁ = u₂ → w₁ = w₂ →
              (⟨⟨u₁, hu₁⟩, ⟨w₁, hw₁⟩⟩ :
                Σ u : S_k, {w : Fin n → ZMod 2 //
                  w ∈ A ∧ w ∉ Submodule.span (ZMod 2) (Set.range u.val)}) =
                ⟨⟨u₂, hu₂⟩, ⟨w₂, hw₂⟩⟩ := by
            intro u₁ u₂ hu₁ hu₂ w₁ w₂ hw₁ hw₂ h1 h2
            subst h1; subst h2; rfl
          exact hsub hinit hlast }
    have _ : Finite S_k := Finite.of_injective Subtype.val Subtype.val_injective
    have _ : ∀ u : S_k,
        Finite {w : Fin n → ZMod 2 // w ∈ A ∧ w ∉ Submodule.span (ZMod 2) (Set.range u.val)} :=
      fun _ ↦ Finite.of_injective Subtype.val Subtype.val_injective
    let _ : Fintype S_k := Fintype.ofFinite S_k
    have hfiber : ∀ u : S_k,
        A.card + 1 - 2 ^ k ≤
          Nat.card {w : Fin n → ZMod 2 //
            w ∈ A ∧ w ∉ Submodule.span (ZMod 2) (Set.range u.val)} := by
      intro u
      classical
      set W := Submodule.span (ZMod 2) (Set.range u.val)
      have hcardW : Nat.card W = 2 ^ k := by
        rw [natCard_eq_two_pow_finrank, finrank_span_eq_card u.property.2, Fintype.card_fin]
      have hcardW_fin : (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ W)).card = 2 ^ k := by
        rw [← hcardW, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hsub : A.filter (fun x ↦ x ∈ W) ⊆
          (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ W)).erase 0 := by
        intro x hx
        simp only [Finset.mem_filter] at hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2⟩⟩
        intro hx0
        exact h0 (hx0 ▸ hx.1)
      have hzero_mem : (0 : Fin n → ZMod 2) ∈
          Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ W) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, W.zero_mem⟩
      have hA_inter : (A.filter (fun x ↦ x ∈ W)).card ≤ 2 ^ k - 1 := by
        calc (A.filter (fun x ↦ x ∈ W)).card
            ≤ ((Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ W)).erase 0).card :=
              Finset.card_le_card hsub
          _ = (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ W)).card - 1 :=
              Finset.card_erase_of_mem hzero_mem
          _ = 2 ^ k - 1 := by rw [hcardW_fin]
      have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun x ↦ x ∈ W)
      have hcard_not : (A.filter (fun x ↦ x ∉ W)).card =
          Nat.card {w : Fin n → ZMod 2 // w ∈ A ∧ w ∉ W} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1
        ext x
        simp
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have h2k_lt : 2 ^ k < A.card + 1 := hk k (Nat.lt_succ_self k)
      rw [← hcard_not]
      omega
    rw [Nat.card_congr e, Nat.card_sigma]
    calc (∏ j ∈ Finset.range k, (A.card + 1 - 2 ^ j)) * (A.card + 1 - 2 ^ k)
        ≤ Nat.card S_k * (A.card + 1 - 2 ^ k) := Nat.mul_le_mul_right _ ihk
      _ = ∑ _u : S_k, (A.card + 1 - 2 ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ ∑ u : S_k,
            Nat.card {w : Fin n → ZMod 2 //
              w ∈ A ∧ w ∉ Submodule.span (ZMod 2) (Set.range u.val)} :=
          Finset.sum_le_sum fun u _ ↦ hfiber u

/-- **Lemma 1 (`lem:independent-tuples`)**: A set `A ⊆ 𝔽₂^n \ {0}` of size `q` contains at least
`∏_{j=0}^{a-1} (q + 1 - 2^j)` ordered linearly independent `a`-tuples, where
`a = ⌈log₂(q + 1)⌉`. -/
theorem card_independent_tuples_ge {n q a : ℕ} (A : Finset (Fin n → ZMod 2))
    (h0 : (0 : Fin n → ZMod 2) ∉ A) (hq : A.card = q)
    (ha : a = ⌈Real.logb 2 ((q : ℝ) + 1)⌉₊) :
    ∏ j ∈ Finset.range a, (q + 1 - 2 ^ j) ≤
      Nat.card {v : Fin a → (Fin n → ZMod 2) //
        (∀ i, v i ∈ A) ∧ LinearIndependent (ZMod 2) v} := by
  subst hq
  refine card_independent_tuples_ge_aux A h0 a fun j hj ↦ ?_
  have ha' : a = ⌈Real.logb 2 ((A.card + 1 : ℕ) : ℝ)⌉₊ := by
    simpa [Nat.cast_add, Nat.cast_one] using ha
  exact two_pow_lt_of_lt_ceil_logb_two (Nat.succ_le_succ (Nat.zero_le _)) ha' hj

/-! ### Theorems 12 & 2 and Corollaries 13 & 3: Fixed-bucket upper bounds -/

/-- **Theorem 12 (`thm:fixed-bucket-m-n`)**: Fixed-bucket tail bound for `m` nonzero keys in
`𝔽₂^d` hashed into `n = 2^ℓ` bins by a uniformly random linear map `h : 𝔽₂^d → 𝔽₂^ℓ`. With
`λ = m / 2^ℓ` and `a = ⌈log₂(r + 2)⌉`,
`Pr[Z_y > r] ≤ λ^a (∏_{j=0}^{a-1} (r + 2 - 2^j))⁻¹`. -/
theorem fixed_bucket_tail_general {d ℓ m r a : ℕ} (S : Finset (Fin d → ZMod 2))
    (h0 : (0 : Fin d → ZMod 2) ∉ S) (hm : S.card = m) (y : Fin ℓ → ZMod 2)
    (ha : a = ⌈Real.logb 2 ((r : ℝ) + 2)⌉₊) :
    ((uniformLinearMap d ℓ).toOuterMeasure {h | r < bucketLoad S h y}).toReal ≤
      ((m : ℝ) / (2 : ℝ) ^ ℓ) ^ a *
        (∏ j ∈ Finset.range a, ((r : ℝ) + 2 - (2 : ℝ) ^ j))⁻¹ := by
  classical
  have h2j_lt : ∀ j < a, 2 ^ j < r + 2 := by
    intro j hj
    have ha' : a = ⌈Real.logb 2 ((r + 2 : ℕ) : ℝ)⌉₊ := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using ha
    exact two_pow_lt_of_lt_ceil_logb_two (by omega) ha' hj
  let Mnat : ℕ := ∏ j ∈ Finset.range a, (r + 2 - 2 ^ j)
  have hMnat_pos : 0 < Mnat := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hlt := h2j_lt j (Finset.mem_range.mp hj)
    omega
  have hMreal : (Mnat : ℝ) = ∏ j ∈ Finset.range a, ((r : ℝ) + 2 - (2 : ℝ) ^ j) := by
    simp only [Mnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hle : 2 ^ j ≤ r + 2 := (h2j_lt j (Finset.mem_range.mp hj)).le
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  let I_a := {v : Fin a → (Fin d → ZMod 2) // (∀ i, v i ∈ S) ∧ LinearIndependent (ZMod 2) v}
  have _ : Finite I_a := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype I_a := Fintype.ofFinite I_a
  have _ : Finite ((Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
    Finite.of_equiv (Matrix (Fin ℓ) (Fin d) (ZMod 2)) Matrix.toLin'.toEquiv
  let _ : Fintype ((Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := Fintype.ofFinite _
  let T_a : ((Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) → ℕ :=
    fun h ↦ (Finset.univ.filter (fun v : I_a ↦ ∀ i : Fin a, h (v.val i) = y)).card
  have himp : ∀ h : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
      r < bucketLoad S h y → Mnat ≤ T_a h := by
    intro h hgt
    rw [bucketLoad_eq_card_filter] at hgt
    have hge : r + 1 ≤ (S.filter fun x ↦ h x = y).card := hgt
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hge
    have hA0 : (0 : Fin d → ZMod 2) ∉ A := fun hmem ↦ h0 (Finset.mem_filter.mp (hA_sub hmem)).1
    have haA : a = ⌈Real.logb 2 (((r + 1 : ℕ) : ℝ) + 1)⌉₊ := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using ha
    have hlem := card_independent_tuples_ge A hA0 hA_card haA
    have hM_eq : ∏ j ∈ Finset.range a, (r + 1 + 1 - 2 ^ j) = Mnat := rfl
    rw [hM_eq] at hlem
    refine hlem.trans ?_
    let f : {v : Fin a → (Fin d → ZMod 2) // (∀ i, v i ∈ A) ∧ LinearIndependent (ZMod 2) v} →
        {v : I_a // ∀ i : Fin a, h (v.val i) = y} :=
      fun v ↦
        ⟨⟨v.val, fun i ↦ (Finset.mem_filter.mp (hA_sub (v.property.1 i))).1, v.property.2⟩,
          fun i ↦ (Finset.mem_filter.mp (hA_sub (v.property.1 i))).2⟩
    have hf_inj : Function.Injective f := fun v₁ v₂ heq ↦
      Subtype.ext (congrArg (fun z ↦ z.val.val) heq)
    have _ : Finite {v : Fin a → (Fin d → ZMod 2) //
        (∀ i, v i ∈ A) ∧ LinearIndependent (ZMod 2) v} :=
      Finite.of_injective Subtype.val Subtype.val_injective
    have _ : Finite {v : I_a // ∀ i : Fin a, h (v.val i) = y} :=
      Finite.of_injective Subtype.val Subtype.val_injective
    calc Nat.card {v : Fin a → (Fin d → ZMod 2) //
            (∀ i, v i ∈ A) ∧ LinearIndependent (ZMod 2) v}
        ≤ Nat.card {v : I_a // ∀ i : Fin a, h (v.val i) = y} :=
          Nat.card_le_card_of_injective f hf_inj
      _ = T_a h := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmarkov : (Mnat : ℝ) *
      ((uniformLinearMap d ℓ).toOuterMeasure {h | r < bucketLoad S h y}).toReal ≤
      ∑ h : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
        (uniformLinearMap d ℓ h).toReal * (T_a h : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    by_cases hgt : r < bucketLoad S h y
    · have hmem : h ∈ {h | r < bucketLoad S h y} := hgt
      simp only [hmem, ↓reduceIte]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (himp h hgt)) ENNReal.toReal_nonneg
    · have hmem : h ∉ {h | r < bucketLoad S h y} := hgt
      simp only [hmem, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hexpect :
      (∑ h : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
        (uniformLinearMap d ℓ h).toReal * (T_a h : ℝ)) =
      (Fintype.card I_a : ℝ) * ((2 : ℝ) ^ (ℓ * a))⁻¹ := by
    have hT_eq : ∀ h : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
        (uniformLinearMap d ℓ h).toReal * (T_a h : ℝ) =
          ∑ v : I_a,
            if ∀ i : Fin a, h (v.val i) = y then (uniformLinearMap d ℓ h).toReal else 0 := by
      intro h
      simp only [T_a, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hT_eq]
    rw [Finset.sum_comm]
    have hinner : ∀ v : I_a,
        (∑ h : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
          if ∀ i : Fin a, h (v.val i) = y then (uniformLinearMap d ℓ h).toReal else 0) =
          ((2 : ℝ) ^ (ℓ * a))⁻¹ := by
      intro v
      have hprob := prob_eval_eq_of_linearIndependent (ℓ := ℓ) v.property.2 y
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hprob
      rw [← hprob]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hh : ∀ i : Fin a, h (v.val i) = y <;> simp [hh]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_I : Fintype.card I_a ≤ m ^ a := by
    let g : I_a → (Fin a → S) := fun v i ↦ ⟨v.val i, v.property.1 i⟩
    have hg_inj : Function.Injective g := fun v₁ v₂ heq ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congr_fun heq i))
    calc Fintype.card I_a ≤ Fintype.card (Fin a → S) := Fintype.card_le_of_injective g hg_inj
      _ = m ^ a := by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hm]
  have hexpect_le :
      (∑ h : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
        (uniformLinearMap d ℓ h).toReal * (T_a h : ℝ)) ≤
      ((m : ℝ) / (2 : ℝ) ^ ℓ) ^ a := by
    rw [hexpect]
    calc (Fintype.card I_a : ℝ) * ((2 : ℝ) ^ (ℓ * a))⁻¹
        ≤ ((m ^ a : ℕ) : ℝ) * ((2 : ℝ) ^ (ℓ * a))⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_I) (by positivity)
      _ = ((m : ℝ) / (2 : ℝ) ^ ℓ) ^ a := by
          rw [Nat.cast_pow, div_pow, div_eq_mul_inv, pow_mul]
  have hMpos_real : (0 : ℝ) < (Mnat : ℝ) := Nat.cast_pos.mpr hMnat_pos
  have hle := hmarkov.trans hexpect_le
  rw [← hMreal, ← div_eq_mul_inv, le_div_iff₀ hMpos_real, mul_comm]
  exact hle

/-- **Theorem 2 (`thm:fixed-bucket`)**: Balanced fixed-bucket tail bound (`|U| = 2^m` nonzero keys
in `𝔽₂^n` hashed to `𝔽₂^m`): for every `r : ℕ` with `a = ⌈log₂(r + 2)⌉`,
`Pr[Z_y > r] ≤ (∏_{j=0}^{a-1} (r + 2 - 2^j))⁻¹`. -/
theorem fixed_bucket_tail {n m r a : ℕ} (U : Finset (Fin n → ZMod 2))
    (h0 : (0 : Fin n → ZMod 2) ∉ U) (hcard : U.card = 2 ^ m) (y : Fin m → ZMod 2)
    (ha : a = ⌈Real.logb 2 ((r : ℝ) + 2)⌉₊) :
    ((uniformLinearMap n m).toOuterMeasure {B | r < bucketLoad U B y}).toReal ≤
      (∏ j ∈ Finset.range a, ((r : ℝ) + 2 - (2 : ℝ) ^ j))⁻¹ := by
  have h := fixed_bucket_tail_general U h0 hcard y ha
  have hdiv : (((2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  rw [hdiv, one_pow, one_mul] at h
  exact h

private lemma prod_two_pow_sub_ge_eulerProd (a : ℕ) :
    eulerProd * (2 : ℝ) ^ (a ^ 2) ≤ ∏ j ∈ Finset.range a, ((2 : ℝ) ^ a - (2 : ℝ) ^ j) := by
  have hfact : ∏ j ∈ Finset.range a, ((2 : ℝ) ^ a - (2 : ℝ) ^ j) =
      (2 : ℝ) ^ (a ^ 2) * ∏ s ∈ Finset.range a, (1 - (1 / 2 : ℝ) ^ (s + 1)) := by
    have hpow : (2 : ℝ) ^ (a ^ 2) = ∏ _j ∈ Finset.range a, (2 : ℝ) ^ a := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, sq]
    have hrev : ∏ j ∈ Finset.range a, (1 - (1 / 2 : ℝ) ^ (a - j)) =
        ∏ s ∈ Finset.range a, (1 - (1 / 2 : ℝ) ^ (s + 1)) := by
      rw [← Finset.prod_range_reflect (fun s ↦ 1 - (1 / 2 : ℝ) ^ (s + 1)) a]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hja : j < a := Finset.mem_range.mp hj
      have hsub : a - 1 - j + 1 = a - j := by omega
      rw [hsub]
    rw [hpow, ← hrev, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hja : j ≤ a := (Finset.mem_range.mp hj).le
    rw [mul_sub, mul_one, one_div, inv_pow, ← zpow_natCast (2 : ℝ) a,
      ← zpow_natCast (2 : ℝ) (a - j), ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hz : (a : ℤ) + -((a - j : ℕ) : ℤ) = (j : ℤ) := by omega
    rw [hz]
    simp only [zpow_natCast]
  rw [hfact, mul_comm]
  exact mul_le_mul_of_nonneg_left (eulerProd_le_prod_range a) (by positivity)

/-- **Corollary 13 (`cor:dyadic-fixed-bucket-m-n`)**: Dyadic fixed-bucket tail for `m` nonzero
keys and `n = 2^ℓ` bins: for every integer `a ≥ 1`,
`Pr[Z_y > 2^a - 2] ≤ γ⁻¹ (m / 2^ℓ)^a 2^{-a^2}`. -/
theorem dyadic_fixed_bucket_tail_general {d ℓ m a : ℕ} (S : Finset (Fin d → ZMod 2))
    (h0 : (0 : Fin d → ZMod 2) ∉ S) (hm : S.card = m) (y : Fin ℓ → ZMod 2) (ha : 1 ≤ a) :
    ((uniformLinearMap d ℓ).toOuterMeasure {h | 2 ^ a - 2 < bucketLoad S h y}).toReal ≤
      eulerProd⁻¹ * ((m : ℝ) / (2 : ℝ) ^ ℓ) ^ a * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hcast : (((2 ^ a - 2 : ℕ) : ℝ) + 2) = (2 : ℝ) ^ a := by
    rw [Nat.cast_sub h2a, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hceil : a = ⌈Real.logb 2 (((2 ^ a - 2 : ℕ) : ℝ) + 2)⌉₊ := by
    rw [hcast, ceil_logb_two_pow]
  have hthm := fixed_bucket_tail_general S h0 hm y hceil
  simp_rw [hcast] at hthm
  have hprod_ge := prod_two_pow_sub_ge_eulerProd a
  have hinv_le : (∏ j ∈ Finset.range a, ((2 : ℝ) ^ a - (2 : ℝ) ^ j))⁻¹ ≤
      (eulerProd * (2 : ℝ) ^ (a ^ 2))⁻¹ :=
    inv_anti₀ (mul_pos eulerProd_pos (by positivity)) hprod_ge
  calc ((uniformLinearMap d ℓ).toOuterMeasure {h | 2 ^ a - 2 < bucketLoad S h y}).toReal
      ≤ ((m : ℝ) / (2 : ℝ) ^ ℓ) ^ a *
          (∏ j ∈ Finset.range a, ((2 : ℝ) ^ a - (2 : ℝ) ^ j))⁻¹ := hthm
    _ ≤ ((m : ℝ) / (2 : ℝ) ^ ℓ) ^ a * (eulerProd * (2 : ℝ) ^ (a ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = eulerProd⁻¹ * ((m : ℝ) / (2 : ℝ) ^ ℓ) ^ a * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) := by
        rw [mul_inv, zpow_neg, ← Nat.cast_pow, zpow_natCast]
        ring

/-- **Corollary 3 (`cor:dyadic-fixed-bucket`)**: Balanced dyadic fixed-bucket tail (`|U| = 2^m`):
for every integer `a ≥ 1`, `Pr[Z_y > 2^a - 2] ≤ γ⁻¹ 2^{-a^2}`. -/
theorem dyadic_fixed_bucket_tail {n m a : ℕ} (U : Finset (Fin n → ZMod 2))
    (h0 : (0 : Fin n → ZMod 2) ∉ U) (hcard : U.card = 2 ^ m) (y : Fin m → ZMod 2) (ha : 1 ≤ a) :
    ((uniformLinearMap n m).toOuterMeasure {B | 2 ^ a - 2 < bucketLoad U B y}).toReal ≤
      eulerProd⁻¹ * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) := by
  have h := dyadic_fixed_bucket_tail_general U h0 hcard y ha
  have hdiv : (((2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  rw [hdiv, one_pow, mul_one] at h
  exact h

/-- **Remark 5 (union bound over all `2^ℓ` buckets)**: Applying Corollary 3 to each bin gives
`Pr[M(S, h) > 2^a - 2] ≤ γ⁻¹ 2^{ℓ - a^2}`. -/
theorem maxLoad_union_bound {u ℓ a : ℕ} (S : Finset (Fin u → ZMod 2))
    (h0 : (0 : Fin u → ZMod 2) ∉ S) (hcard : S.card = 2 ^ ℓ) (ha : 1 ≤ a) :
    ((uniformLinearMap u ℓ).toOuterMeasure {h | 2 ^ a - 2 < maxLoad S h}).toReal ≤
      eulerProd⁻¹ * (2 : ℝ) ^ ((ℓ : ℤ) - (a ^ 2 : ℤ)) := by
  classical
  have _ : Finite ((Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
    Finite.of_equiv (Matrix (Fin ℓ) (Fin u) (ZMod 2)) Matrix.toLin'.toEquiv
  let _ : Fintype ((Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := Fintype.ofFinite _
  have hunion :
      ((uniformLinearMap u ℓ).toOuterMeasure {h | 2 ^ a - 2 < maxLoad S h}).toReal ≤
        ∑ y : Fin ℓ → ZMod 2,
          ((uniformLinearMap u ℓ).toOuterMeasure {h | 2 ^ a - 2 < bucketLoad S h y}).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    by_cases hgt : 2 ^ a - 2 < maxLoad S h
    · obtain ⟨y₀, hy₀⟩ := exists_bucketLoad_eq_maxLoad S h
      have hmem : h ∈ {h | 2 ^ a - 2 < maxLoad S h} := hgt
      have hmem0 : h ∈ {h | 2 ^ a - 2 < bucketLoad S h y₀} := by simpa [hy₀] using hgt
      simp only [hmem, ↓reduceIte]
      refine le_trans ?_ (Finset.single_le_sum
        (fun y _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]) (Finset.mem_univ y₀))
      simp [hmem0]
    · have hmem : h ∉ {h | 2 ^ a - 2 < maxLoad S h} := hgt
      simp only [hmem, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]
  calc ((uniformLinearMap u ℓ).toOuterMeasure {h | 2 ^ a - 2 < maxLoad S h}).toReal
      ≤ ∑ y : Fin ℓ → ZMod 2,
          ((uniformLinearMap u ℓ).toOuterMeasure {h | 2 ^ a - 2 < bucketLoad S h y}).toReal :=
        hunion
    _ ≤ ∑ _y : Fin ℓ → ZMod 2, eulerProd⁻¹ * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) :=
        Finset.sum_le_sum fun y _ ↦ dyadic_fixed_bucket_tail S h0 hcard y ha
    _ = ((2 ^ ℓ : ℕ) : ℝ) * (eulerProd⁻¹ * (2 : ℝ) ^ (-(a ^ 2 : ℤ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
          Fintype.card_fin]
    _ = eulerProd⁻¹ * (2 : ℝ) ^ ((ℓ : ℤ) - (a ^ 2 : ℤ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) ℓ, mul_left_comm,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2

/-- **Remark 16 (nonzero bucket when `0 ∈ S`)**: For `y ≠ 0`, the zero vector never contributes to
`bucketLoad S h y`, so the fixed-bucket tail applies via `S.erase 0`. -/
theorem fixed_bucket_tail_with_zero_ne {d ℓ r a : ℕ} (S : Finset (Fin d → ZMod 2))
    {y : Fin ℓ → ZMod 2} (hy : y ≠ 0) (ha : a = ⌈Real.logb 2 ((r : ℝ) + 2)⌉₊) :
    ((uniformLinearMap d ℓ).toOuterMeasure {h | r < bucketLoad S h y}).toReal ≤
      (((S.erase 0).card : ℝ) / (2 : ℝ) ^ ℓ) ^ a *
        (∏ j ∈ Finset.range a, ((r : ℝ) + 2 - (2 : ℝ) ^ j))⁻¹ := by
  have heq : ∀ h : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
      bucketLoad S h y = bucketLoad (S.erase 0) h y := by
    intro h
    rw [bucketLoad_eq_card_filter, bucketLoad_eq_card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hxS, hxy⟩
      refine ⟨⟨?_, hxS⟩, hxy⟩
      intro hx0
      rw [hx0, map_zero] at hxy
      exact hy hxy.symm
    · rintro ⟨⟨_, hxS⟩, hxy⟩
      exact ⟨hxS, hxy⟩
  simp_rw [heq]
  exact fixed_bucket_tail_general (S.erase 0) (Finset.notMem_erase 0 S) rfl y ha

/-- **Remark 16 (zero bucket when `0 ∈ S`)**: When `0 ∈ S`, the zero vector contributes
deterministically `1` to `bucketLoad S h 0`, so the tail bound applies to `bucketLoad S h 0 - 1`. -/
theorem fixed_bucket_tail_with_zero_eq {d ℓ r a : ℕ} (S : Finset (Fin d → ZMod 2))
    (h0 : (0 : Fin d → ZMod 2) ∈ S) (ha : a = ⌈Real.logb 2 ((r : ℝ) + 2)⌉₊) :
    ((uniformLinearMap d ℓ).toOuterMeasure {h | r < bucketLoad S h 0 - 1}).toReal ≤
      (((S.erase 0).card : ℝ) / (2 : ℝ) ^ ℓ) ^ a *
        (∏ j ∈ Finset.range a, ((r : ℝ) + 2 - (2 : ℝ) ^ j))⁻¹ := by
  have heq : ∀ h : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
      bucketLoad S h 0 - 1 = bucketLoad (S.erase 0) h 0 := by
    intro h
    rw [bucketLoad_eq_card_filter, bucketLoad_eq_card_filter]
    have hfilt : (S.erase 0).filter (fun x ↦ h x = 0) = (S.filter (fun x ↦ h x = 0)).erase 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨h0, map_zero h⟩)]
  simp_rw [heq]
  exact fixed_bucket_tail_general (S.erase 0) (Finset.notMem_erase 0 S) rfl 0 ha

/-! ### Propositions 14 & 4: Matching subspace lower bounds -/

/-- The subspace lower-bound example `S = (coordSubspace N d \ {0}) ∪ {e_d}` inside `𝔽₂^N \ {0}`
for `d + 1 ≤ N`. -/
noncomputable def subspaceExample {N d : ℕ} (hN : d + 1 ≤ N) : Finset (Fin N → ZMod 2) := by
  classical
  exact insert (Pi.single ⟨d, by omega⟩ (1 : ZMod 2))
    (Finset.univ.filter fun x : Fin N → ZMod 2 ↦ x ∈ coordSubspace N d ∧ x ≠ 0)

private lemma zero_notMem_subspaceExample {N d : ℕ} (hN : d + 1 ≤ N) :
    (0 : Fin N → ZMod 2) ∉ subspaceExample hN := by
  classical
  simp only [subspaceExample, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, not_and, not_not]
  refine ⟨?_, fun _ ↦ trivial⟩
  intro h
  have hval := congr_fun h ⟨d, by omega⟩
  simp at hval

private lemma card_subspaceExample {N d : ℕ} (hN : d + 1 ≤ N) :
    (subspaceExample hN).card = 2 ^ d := by
  classical
  set v : Fin N → ZMod 2 := Pi.single ⟨d, by omega⟩ 1
  have hv_not : v ∉ coordSubspace N d := by
    intro hv
    have h0 := (mem_coordSubspace_iff.mp hv) ⟨d, by omega⟩ le_rfl
    simp [v] at h0
  have hv_notMem : v ∉ Finset.univ.filter (fun x : Fin N → ZMod 2 ↦
      x ∈ coordSubspace N d ∧ x ≠ 0) := by
    simp [hv_not]
  rw [subspaceExample, Finset.card_insert_of_notMem hv_notMem]
  have hW_card : (Finset.univ.filter (fun x : Fin N → ZMod 2 ↦ x ∈ coordSubspace N d)).card =
      2 ^ d := by
    have hnat : Nat.card (coordSubspace N d) = 2 ^ d := by
      rw [natCard_eq_two_pow_finrank, finrank_coordSubspace (by omega)]
    rw [← hnat, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have herase : Finset.univ.filter (fun x : Fin N → ZMod 2 ↦ x ∈ coordSubspace N d ∧ x ≠ 0) =
      (Finset.univ.filter (fun x : Fin N → ZMod 2 ↦ x ∈ coordSubspace N d)).erase 0 := by
    ext x
    simp [and_comm]
  have h0mem : (0 : Fin N → ZMod 2) ∈
      Finset.univ.filter (fun x : Fin N → ZMod 2 ↦ x ∈ coordSubspace N d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, (coordSubspace N d).zero_mem⟩
  rw [herase, Finset.card_erase_of_mem h0mem, hW_card]
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  omega

private lemma prob_subspaceExample_ge_rank_eq {N d ℓ a : ℕ} (hN : d + 1 ≤ N) (ha1 : 1 ≤ a)
    (had : a ≤ d) :
    ((uniformLinearMap d ℓ).toOuterMeasure
        {M | Module.finrank (ZMod 2) (LinearMap.range M) = d - a}).toReal ≤
      ((uniformLinearMap N ℓ).toOuterMeasure
        {h | 2 ^ a - 2 < bucketLoad (subspaceExample hN) h 0}).toReal := by
  classical
  have hdN : d ≤ N := by omega
  have hlaw := uniformLinearMap_map_comp_injective (ℓ := ℓ) (coordEmbed d N)
    (coordEmbed_injective hdN)
  have himp : ∀ h : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2),
      Module.finrank (ZMod 2) (LinearMap.range (h.comp (coordEmbed d N))) = d - a →
        2 ^ a - 2 < bucketLoad (subspaceExample hN) h 0 := by
    intro h hrk
    set M := h.comp (coordEmbed d N)
    have hnul : Module.finrank (ZMod 2) (LinearMap.ker M) = a := by
      have hsum := LinearMap.finrank_range_add_finrank_ker M
      rw [Module.finrank_fin_fun, hrk] at hsum
      omega
    have hker_card : (Finset.univ.filter (fun z : Fin d → ZMod 2 ↦ M z = 0)).card = 2 ^ a := by
      have hnat : Nat.card (LinearMap.ker M) = 2 ^ a := by
        rw [natCard_eq_two_pow_finrank, hnul]
      rw [← hnat, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext z
      simp [LinearMap.mem_ker]
    let K0 := (Finset.univ.filter (fun z : Fin d → ZMod 2 ↦ M z = 0)).erase 0
    have hK0_card : K0.card = 2 ^ a - 1 := by
      have h0mem : (0 : Fin d → ZMod 2) ∈ Finset.univ.filter (fun z : Fin d → ZMod 2 ↦ M z = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, map_zero M⟩
      dsimp only [K0]
      rw [Finset.card_erase_of_mem h0mem, hker_card]
    have hsub : K0.image (coordEmbed d N) ⊆
        (subspaceExample hN).filter (fun x ↦ h x = 0) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      rcases Finset.mem_erase.mp hz with ⟨hz0, hzM⟩
      have hMz : h (coordEmbed d N z) = 0 := (Finset.mem_filter.mp hzM).2
      refine Finset.mem_filter.mpr ⟨?_, hMz⟩
      simp only [subspaceExample, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      right
      refine ⟨mem_coordSubspace_iff.mpr fun j hj ↦ ?_, ?_⟩
      · rw [coordEmbed_apply]
        simp [Nat.not_lt.mpr hj]
      · intro heq0
        exact hz0 (coordEmbed_injective hdN (heq0.trans (map_zero (coordEmbed d N)).symm))
    have hcard_le : 2 ^ a - 1 ≤ bucketLoad (subspaceExample hN) h 0 := by
      calc 2 ^ a - 1 = K0.card := hK0_card.symm
        _ = (K0.image (coordEmbed d N)).card :=
            (Finset.card_image_of_injective K0 (coordEmbed_injective hdN)).symm
        _ ≤ bucketLoad (subspaceExample hN) h 0 := by
            rw [bucketLoad_eq_card_filter]
            exact Finset.card_le_card hsub
    have h2a : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
    omega
  rw [← hlaw, PMF.toOuterMeasure_map_apply]
  refine (ENNReal.toReal_le_toReal
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr ?_
  exact (uniformLinearMap N ℓ).toOuterMeasure.mono fun h hh ↦ himp h hh

private lemma prod_shift_ge_eulerProd {r n : ℕ} (hrn : r ≤ n) :
    eulerProd ≤ ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) := by
  have hsub : ∏ j ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (j + 1)) ≤
      ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) := by
    have hrewrite : ∏ i ∈ Finset.range r, (1 - (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) =
        ∏ s ∈ Finset.range r, (1 - (1 / 2 : ℝ) ^ ((n - r) + s + 1)) := by
      rw [← Finset.prod_range_reflect (fun s ↦ 1 - (1 / 2 : ℝ) ^ ((n - r) + s + 1)) r]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hexp : ((i : ℤ) - (n : ℤ)) = -(((n - r) + (r - 1 - i) + 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hrewrite]
    have hsplit : ∏ j ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (j + 1)) =
        (∏ j ∈ Finset.range (n - r), (1 - (1 / 2 : ℝ) ^ (j + 1))) *
          (∏ s ∈ Finset.range r, (1 - (1 / 2 : ℝ) ^ ((n - r) + s + 1))) := by
      have hadd : n = (n - r) + r := (Nat.sub_add_cancel hrn).symm
      conv_lhs => rw [hadd, Finset.prod_range_add]
    rw [hsplit]
    have hle1 : ∏ j ∈ Finset.range (n - r), (1 - (1 / 2 : ℝ) ^ (j + 1)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · have h1 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
      · have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
        linarith
    have hnonneg : 0 ≤ ∏ s ∈ Finset.range r, (1 - (1 / 2 : ℝ) ^ ((n - r) + s + 1)) := by
      refine Finset.prod_nonneg fun s _ ↦ ?_
      have h1 : (1 / 2 : ℝ) ^ ((n - r) + s + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    exact mul_le_of_le_one_left hnonneg hle1
  exact (eulerProd_le_prod_range n).trans hsub

/-- **Proposition 14 (`prop:fixed-bucket-m-n-lower`)**: Matching subspace lower bound for `m = 2^d`
keys and `n = 2^ℓ` bins (`λ = m / n = 2^{d - ℓ}`). Whenever `d ≥ a ≥ max(1, d - ℓ)` and
`N ≥ d + 1`, there exists `S ⊆ 𝔽₂^N \ {0}` of size `2^d` such that
`Pr[Z_0 > 2^a - 2] ≥ γ² λ^a 2^{-a^2}`. -/
theorem fixed_bucket_lower_bound_general {ℓ d a N : ℕ} (ha1 : 1 ≤ a) (had : a ≤ d)
    (ha_diff : d ≤ a + ℓ) (hN : d + 1 ≤ N) :
    ∃ S : Finset (Fin N → ZMod 2), (0 : Fin N → ZMod 2) ∉ S ∧ S.card = 2 ^ d ∧
      eulerProd ^ 2 * (((2 : ℝ) ^ d / (2 : ℝ) ^ ℓ) ^ a) * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) ≤
        ((uniformLinearMap N ℓ).toOuterMeasure {h | 2 ^ a - 2 < bucketLoad S h 0}).toReal := by
  refine ⟨subspaceExample hN, zero_notMem_subspaceExample hN, card_subspaceExample hN, ?_⟩
  refine le_trans ?_ (prob_subspaceExample_ge_rank_eq hN ha1 had)
  have hrℓ : d - a ≤ ℓ := by omega
  have hrd : d - a ≤ d := Nat.sub_le d a
  rw [prob_rank_eq_of_uniformLinearMap hrℓ hrd]
  have hnum1 : eulerProd ≤ ∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - (ℓ : ℤ))) :=
    prod_shift_ge_eulerProd hrℓ
  have hnum2 : eulerProd ≤ ∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ))) :=
    prod_shift_ge_eulerProd hrd
  have hden_pos :
      0 < ∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - ((d - a : ℕ) : ℤ))) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hlt : (i : ℤ) - ((d - a : ℕ) : ℤ) < 0 := by
      have := Finset.mem_range.mp hi
      omega
    have h2lt : (2 : ℝ) ^ ((i : ℤ) - ((d - a : ℕ) : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) hlt
    linarith
  have hden_le1 :
      ∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - ((d - a : ℕ) : ℤ))) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
    · have hlt : (i : ℤ) - ((d - a : ℕ) : ℤ) < 0 := by
        have := Finset.mem_range.mp hi
        omega
      have h2lt : (2 : ℝ) ^ ((i : ℤ) - ((d - a : ℕ) : ℤ)) < 1 :=
        zpow_lt_one_of_neg₀ (by norm_num) hlt
      linarith
    · have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((i : ℤ) - ((d - a : ℕ) : ℤ)) := by positivity
      linarith
  have hnum_ge : eulerProd ^ 2 ≤
      (∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - (ℓ : ℤ)))) *
        (∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)))) := by
    rw [sq]
    exact mul_le_mul hnum1 hnum2 eulerProd_pos.le (eulerProd_pos.le.trans hnum1)
  have hexp_eq :
      ((2 : ℝ) ^ d / (2 : ℝ) ^ ℓ) ^ a * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) =
        (2 : ℝ) ^ (-(((ℓ - (d - a)) * (d - (d - a)) : ℕ) : ℤ)) := by
    have hz : (((d : ℤ) - (ℓ : ℤ)) * (a : ℤ)) + (-(a ^ 2 : ℤ)) =
        -(((ℓ - (d - a)) * (d - (d - a)) : ℕ) : ℤ) := by
      have hsub1 : d - (d - a) = a := Nat.sub_sub_self had
      have hsub2 : ((ℓ - (d - a) : ℕ) : ℤ) = (ℓ : ℤ) - ((d : ℤ) - (a : ℤ)) := by
        rw [Nat.cast_sub hrℓ, Nat.cast_sub had]
      rw [hsub1, Nat.cast_mul, hsub2]
      ring
    rw [← zpow_natCast (2 : ℝ) d, ← zpow_natCast (2 : ℝ) ℓ,
      ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast (_ ^ _) a,
      ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hz]
  rw [mul_assoc, hexp_eq]
  have hstep1 :
      eulerProd ^ 2 * (2 : ℝ) ^ (-(((ℓ - (d - a)) * (d - (d - a)) : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-(((ℓ - (d - a)) * (d - (d - a)) : ℕ) : ℤ)) *
          ((∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - (ℓ : ℤ)))) *
           (∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ))))) := by
    rw [mul_comm (eulerProd ^ 2)]
    exact mul_le_mul_of_nonneg_left hnum_ge (by positivity)
  have hprod_nonneg :
      0 ≤ (2 : ℝ) ^ (-(((ℓ - (d - a)) * (d - (d - a)) : ℕ) : ℤ)) *
        ((∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - (ℓ : ℤ)))) *
         (∏ i ∈ Finset.range (d - a), (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ))))) :=
    mul_nonneg (by positivity)
      (mul_nonneg (eulerProd_pos.le.trans hnum1) (eulerProd_pos.le.trans hnum2))
  exact hstep1.trans ((le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right hprod_nonneg hden_le1))

/-- **Proposition 4 (`prop:fixed-bucket-sharpness`)**: Near-sharpness of the balanced dyadic
fixed-bucket bound. For every `a ≥ 1` and ambient dimensions `n m ≥ m + 1`, there is a sequence
`U m ⊆ 𝔽₂^{n m} \ {0}` of size `2^m` such that
`liminf_{m→∞} Pr[Z_0 > 2^a - 2] ≥ γ⁻¹ 2^{-a^2} (1 - 2^{-a})²`. -/
theorem fixed_bucket_sharpness {a : ℕ} (ha : 1 ≤ a) (n : ℕ → ℕ) (hn : ∀ m, m + 1 ≤ n m) :
    ∃ U : ∀ m, Finset (Fin (n m) → ZMod 2),
      (∀ m, (0 : Fin (n m) → ZMod 2) ∉ U m) ∧
      (∀ m, (U m).card = 2 ^ m) ∧
      eulerProd⁻¹ * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) * (1 - (2 : ℝ) ^ (-(a : ℤ))) ^ 2 ≤
        Filter.liminf (fun m ↦
          ((uniformLinearMap (n m) m).toOuterMeasure
            {B | 2 ^ a - 2 < bucketLoad (U m) B 0}).toReal) Filter.atTop := by
  refine ⟨fun m ↦ subspaceExample (hn m), fun m ↦ zero_notMem_subspaceExample (hn m),
    fun m ↦ card_subspaceExample (hn m), ?_⟩
  let g : ℕ → ℝ := fun m ↦
    (2 : ℝ) ^ (-(a ^ 2 : ℤ)) * (1 - (2 : ℝ) ^ (-(a : ℤ))) ^ 2 /
      (∏ j ∈ Finset.range (m - a), (1 - (1 / 2 : ℝ) ^ (j + 1)))
  have hg_tendsto : Filter.Tendsto g Filter.atTop
      (nhds (eulerProd⁻¹ * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) * (1 - (2 : ℝ) ^ (-(a : ℤ))) ^ 2)) := by
    have hshift : Filter.Tendsto (fun m : ℕ ↦ m - a) Filter.atTop Filter.atTop :=
      Filter.tendsto_sub_atTop_nat a
    have hden := tendsto_prod_eulerProd.comp hshift
    have hdiv : Filter.Tendsto g Filter.atTop
        (nhds ((2 : ℝ) ^ (-(a ^ 2 : ℤ)) * (1 - (2 : ℝ) ^ (-(a : ℤ))) ^ 2 / eulerProd)) :=
      tendsto_const_nhds.div hden eulerProd_pos.ne'
    have hlim : (2 : ℝ) ^ (-(a ^ 2 : ℤ)) * (1 - (2 : ℝ) ^ (-(a : ℤ))) ^ 2 / eulerProd =
        eulerProd⁻¹ * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) * (1 - (2 : ℝ) ^ (-(a : ℤ))) ^ 2 := by
      rw [div_eq_mul_inv]
      ring
    rw [hlim] at hdiv
    exact hdiv
  have hg_le : ∀ᶠ m in Filter.atTop,
      g m ≤ ((uniformLinearMap (n m) m).toOuterMeasure
        {B | 2 ^ a - 2 < bucketLoad (subspaceExample (hn m)) B 0}).toReal := by
    refine Filter.eventually_atTop.mpr ⟨a, fun m ham ↦ ?_⟩
    refine le_trans ?_ (prob_subspaceExample_ge_rank_eq (hn m) ha ham)
    have hrm : m - a ≤ m := Nat.sub_le m a
    rw [prob_rank_eq_of_uniformLinearMap hrm hrm]
    have hsub_eq : m - (m - a) = a := Nat.sub_sub_self ham
    have hexp : (-(((m - (m - a)) * (m - (m - a)) : ℕ) : ℤ)) = -(a ^ 2 : ℤ) := by
      rw [hsub_eq, sq]
      push_cast
      rfl
    have hden_eq :
        ∏ i ∈ Finset.range (m - a), (1 - (2 : ℝ) ^ ((i : ℤ) - ((m - a : ℕ) : ℤ))) =
          ∏ j ∈ Finset.range (m - a), (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
      rw [← Finset.prod_range_reflect (fun j ↦ 1 - (1 / 2 : ℝ) ^ (j + 1)) (m - a)]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi' : i < m - a := Finset.mem_range.mp hi
      have hze : (i : ℤ) - ((m - a : ℕ) : ℤ) = -(((m - a - 1 - i + 1 : ℕ) : ℤ)) := by omega
      rw [hze, zpow_neg, zpow_natCast, one_div, inv_pow]
    have hnum_ge : 1 - (2 : ℝ) ^ (-(a : ℤ)) ≤
        ∏ i ∈ Finset.range (m - a), (1 - (2 : ℝ) ^ ((i : ℤ) - (m : ℤ))) := by
      have hlb := one_sub_sum_le_prod_one_sub (Finset.range (m - a))
        (f := fun i ↦ (2 : ℝ) ^ ((i : ℤ) - (m : ℤ)))
        (fun _ _ ↦ by positivity)
        (fun i hi ↦ by
          have hi' : i < m - a := Finset.mem_range.mp hi
          exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
      have hsum_le : ∑ i ∈ Finset.range (m - a), (2 : ℝ) ^ ((i : ℤ) - (m : ℤ)) ≤
          (2 : ℝ) ^ (-(a : ℤ)) := by
        have hfact : ∑ i ∈ Finset.range (m - a), (2 : ℝ) ^ ((i : ℤ) - (m : ℤ)) =
            (2 : ℝ) ^ (-(m : ℤ)) * ∑ i ∈ Finset.range (m - a), (2 : ℝ) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← zpow_natCast (2 : ℝ) i, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          omega
        rw [hfact, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        have hgeom : ((2 : ℝ) ^ (m - a) - 1) / (2 - 1) = (2 : ℝ) ^ (m - a) - 1 := by ring
        rw [hgeom]
        calc (2 : ℝ) ^ (-(m : ℤ)) * ((2 : ℝ) ^ (m - a) - 1)
            ≤ (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (m - a) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (-(a : ℤ)) := by
              rw [← zpow_natCast (2 : ℝ) (m - a), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1
              omega
      linarith
    have hnonneg_base : 0 ≤ 1 - (2 : ℝ) ^ (-(a : ℤ)) := by
      have hle : (2 : ℝ) ^ (-(a : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      linarith
    have hden_pos : 0 < ∏ j ∈ Finset.range (m - a), (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
      linarith [quarter_le_prod_one_sub_half_pow (m - a)]
    rw [hexp, hden_eq]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sq]
    exact mul_le_mul hnum_ge hnum_ge hnonneg_base (hnonneg_base.trans hnum_ge)
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun m ↦
      ((uniformLinearMap (n m) m).toOuterMeasure
        {B | 2 ^ a - 2 < bucketLoad (subspaceExample (hn m)) B 0}).toReal) := by
    refine ⟨1, fun b hb ↦ ?_⟩
    obtain ⟨m, hm⟩ := (Filter.eventually_map.mp hb).exists
    have hle1 : ((uniformLinearMap (n m) m).toOuterMeasure
        {B | 2 ^ a - 2 < bucketLoad (subspaceExample (hn m)) B 0}).toReal ≤ 1 :=
      (ENNReal.toReal_le_toReal
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr
        (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
    exact hm.trans hle1
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop g :=
    hg_tendsto.isBoundedUnder_ge
  calc eulerProd⁻¹ * (2 : ℝ) ^ (-(a ^ 2 : ℤ)) * (1 - (2 : ℝ) ^ (-(a : ℤ))) ^ 2
      = Filter.liminf g Filter.atTop := hg_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf (fun m ↦
          ((uniformLinearMap (n m) m).toOuterMeasure
            {B | 2 ^ a - 2 < bucketLoad (subspaceExample (hn m)) B 0}).toReal) Filter.atTop :=
        Filter.liminf_le_liminf hg_le hbdd hcobdd

end Papers.arxiv_2605_18335
