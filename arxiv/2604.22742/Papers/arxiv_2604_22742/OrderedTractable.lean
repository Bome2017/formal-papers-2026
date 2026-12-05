module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.BiasedFriedgut
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Ordered Boolean PCSPs: Examples and Tractability (Section 5.1)

This module formalizes the Section 5.1 examples and tractability theorem
(`monotonicity/s.ordered.tex`) of arXiv:2604.22742:

* `relStructTLe`, `relStructH2Le`, `orderedExample_hasHom`, `orderedExample_isOrderedPCSP`,
  `thr_isPolymorphism_orderedExample`
* `projFun_biasedAverage`, `projFun_biasedTotalInfluence`, `majFun`, `majFun_monotone`,
  `majFun_biasedAverage_add_one_sub`
* `avg_minor_eq_bernoulliAverage`, `idempotent_of_monotone_not_containsConstant`
* `ordered_tractability` (**Theorem 5.2**): sharp thresholds for an ordered minion imply a
  constant function or containment of `MAX`, `MIN`, or `THR_t` (`t ∈ (0, 1)`)
-/

public section

open scoped BigOperators
open MeasureTheory Cslib.BitString

namespace Papers.arxiv_2604_22742

/-! ### Section 5.1 Examples: `(T^≤, H_2^≤)`, Projection, and Majority -/

/-- `T^≤ = (Bool; ≤, 1in3)` from Section 5 (`monotonicity/s.ordered.tex:6-9`). -/
@[expose] def relStructTLe : RelStruct Bool [2, 3] where
  rels
    | ⟨0, _⟩ => ({t : Fin 2 → Bool | t 0 ≤ t 1} : Set (Fin 2 → Bool))
    | ⟨1, _⟩ => ({t : Fin 3 → Bool | (t 0 = true ∧ t 1 = false ∧ t 2 = false) ∨
        (t 0 = false ∧ t 1 = true ∧ t 2 = false) ∨
        (t 0 = false ∧ t 1 = false ∧ t 2 = true)} : Set (Fin 3 → Bool))

/-- `H_2^≤ = (Bool; ≤, NAE_3)` from Section 5 (`monotonicity/s.ordered.tex:6-9`). -/
@[expose] def relStructH2Le : RelStruct Bool [2, 3] where
  rels
    | ⟨0, _⟩ => ({t : Fin 2 → Bool | t 0 ≤ t 1} : Set (Fin 2 → Bool))
    | ⟨1, _⟩ => ({t : Fin 3 → Bool | ¬ (t 0 = t 1 ∧ t 1 = t 2)} : Set (Fin 3 → Bool))

theorem orderedExample_hasHom : HasHom relStructTLe relStructH2Le := by
  refine ⟨id, fun i t ht => ?_⟩
  fin_cases i
  · exact ht
  · rcases ht with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [relStructH2Le, h0, h1, h2]

theorem orderedExample_isOrderedPCSP : IsOrderedPCSP relStructTLe relStructH2Le := by
  intro n hn f hf x y hxy
  have h := hf ⟨0, by decide⟩ (fun r j => (![x j, y j] r)) (fun j => by
    change x j ≤ y j; exact hxy j)
  exact h

/-- For every `n : ℕ`, `thr_{1/3}^{(3n + 1)}` is a polymorphism of `(T^≤, H_2^≤)`. -/
theorem thr_isPolymorphism_orderedExample (n : ℕ) :
    IsPolymorphism relStructTLe relStructH2Le (thrFun (1 / 3 : ℝ) (3 * n + 1)) := by
  intro i M hM
  rcases i with ⟨_ | _ | k, hk⟩
  · -- Preserves `≤`.
    dsimp only [List.get] at M hM ⊢
    change thrFun (1 / 3 : ℝ) (3 * n + 1) (M 0) ≤ thrFun (1 / 3 : ℝ) (3 * n + 1) (M 1)
    have hle : weight (M 0) ≤ weight (M 1) := by
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have h01 : M 0 j ≤ M 1 j := hM j
      rw [hj] at h01; exact Bool.eq_true_of_true_le h01
    have hleR : (weight (M 0) : ℝ) ≤ (weight (M 1) : ℝ) := by exact_mod_cast hle
    by_cases h0 : (1 / 3 : ℝ) * ((3 * n + 1 : ℕ) : ℝ) < (weight (M 0) : ℝ)
    · rw [(thrFun_eq_true_iff _ _ _).2 h0, (thrFun_eq_true_iff _ _ _).2 (lt_of_lt_of_le h0 hleR)]
    · rw [(thrFun_eq_false_iff _ _ _).2 (not_lt.1 h0)]; exact Bool.false_le _
  · -- Maps `1in3` into `NAE_3`.
    dsimp only [List.get] at M hM ⊢
    change ¬ (thrFun (1 / 3 : ℝ) (3 * n + 1) (M 0) = thrFun (1 / 3 : ℝ) (3 * n + 1) (M 1) ∧
      thrFun (1 / 3 : ℝ) (3 * n + 1) (M 1) = thrFun (1 / 3 : ℝ) (3 * n + 1) (M 2))
    have hsum : weight (M 0) + weight (M 1) + weight (M 2) = 3 * n + 1 := by
      have hpt (j : Fin (3 * n + 1)) :
          (if M 0 j = true then 1 else 0) + (if M 1 j = true then 1 else 0) +
            (if M 2 j = true then 1 else 0) = 1 := by
        rcases hM j with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2]
      simp only [weight, Finset.card_filter, ← Finset.sum_add_distrib, hpt,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have h13 : (1 / 3 : ℝ) * ((3 * n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 / 3 := by push_cast; ring
    rintro ⟨h01, h12⟩
    by_cases h0 : (n : ℝ) + 1 / 3 < (weight (M 0) : ℝ)
    · have h0t : thrFun (1 / 3 : ℝ) (3 * n + 1) (M 0) = true :=
        (thrFun_eq_true_iff _ _ _).2 (by linarith)
      have h1 : (n : ℝ) + 1 / 3 < (weight (M 1) : ℝ) := by
        by_contra hc
        have h1f : thrFun (1 / 3 : ℝ) (3 * n + 1) (M 1) = false :=
          (thrFun_eq_false_iff _ _ _).2 (by linarith [not_lt.1 hc])
        rw [h0t, h1f] at h01; exact Bool.false_ne_true h01.symm
      have h1t : thrFun (1 / 3 : ℝ) (3 * n + 1) (M 1) = true :=
        (thrFun_eq_true_iff _ _ _).2 (by linarith)
      have h2 : (n : ℝ) + 1 / 3 < (weight (M 2) : ℝ) := by
        by_contra hc
        have h2f : thrFun (1 / 3 : ℝ) (3 * n + 1) (M 2) = false :=
          (thrFun_eq_false_iff _ _ _).2 (by linarith [not_lt.1 hc])
        rw [h1t, h2f] at h12; exact Bool.false_ne_true h12.symm
      have hge (r : Fin 3) (hr : (n : ℝ) + 1 / 3 < (weight (M r) : ℝ)) : n + 1 ≤ weight (M r) := by
        have : ¬ (weight (M r) : ℝ) ≤ (n : ℝ) := by linarith
        have : ¬ weight (M r) ≤ n := fun h => this (by exact_mod_cast h)
        omega
      have := hge 0 h0; have := hge 1 h1; have := hge 2 h2; omega
    · have h0f : thrFun (1 / 3 : ℝ) (3 * n + 1) (M 0) = false :=
        (thrFun_eq_false_iff _ _ _).2 (by linarith [not_lt.1 h0])
      have h1 : ¬ (n : ℝ) + 1 / 3 < (weight (M 1) : ℝ) := by
        intro hc
        have h1t : thrFun (1 / 3 : ℝ) (3 * n + 1) (M 1) = true :=
          (thrFun_eq_true_iff _ _ _).2 (by linarith)
        rw [h0f, h1t] at h01; exact Bool.false_ne_true h01
      have h1f : thrFun (1 / 3 : ℝ) (3 * n + 1) (M 1) = false :=
        (thrFun_eq_false_iff _ _ _).2 (by linarith [not_lt.1 h1])
      have h2 : ¬ (n : ℝ) + 1 / 3 < (weight (M 2) : ℝ) := by
        intro hc
        have h2t : thrFun (1 / 3 : ℝ) (3 * n + 1) (M 2) = true :=
          (thrFun_eq_true_iff _ _ _).2 (by linarith)
        rw [h1f, h2t] at h12; exact Bool.false_ne_true h12
      have hle (r : Fin 3) (hr : ¬ (n : ℝ) + 1 / 3 < (weight (M r) : ℝ)) : weight (M r) ≤ n := by
        by_contra hgt
        have h1' : (n : ℝ) + 1 ≤ (weight (M r) : ℝ) := by
          exact_mod_cast (by omega : n + 1 ≤ weight (M r))
        linarith
      have := hle 0 h0; have := hle 1 h1; have := hle 2 h2; omega
  · simp at hk

/-- Section 5.1 Example: projection `x ↦ x i` has `E_p[proj_i] = p` and `I^{(p)}[proj_i] = 1`. -/
theorem projFun_biasedAverage {n : ℕ} (i : Fin n) (p : ℝ) :
    bernoulliAverage p (boolReal (fun x : Fin n → Bool => x i)) = p := by
  have h := prodAverage_prod (fun _ : Fin n => p)
    (fun j b => if j = i then bitVal ℝ b else 1)
  have hlhs : prodAverage (fun _ : Fin n => p)
      (fun x => ∏ j : Fin n, if j = i then bitVal ℝ (x j) else 1) =
      bernoulliAverage p (boolReal (fun x : Fin n → Bool => x i)) := by
    simp only [prodAverage_const, bernoulliAverage, boolReal_eq_bitVal]
    refine Finset.sum_congr rfl fun x _ => by simp
  rw [← hlhs, h, Finset.prod_eq_single i]
  · simp [bitVal]
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem projFun_biasedTotalInfluence {n : ℕ} (i : Fin n) (p : ℝ) :
    biasedTotalInfluence p (boolReal (fun x : Fin n → Bool => x i)) = 1 := by
  rw [biasedTotalInfluence_eq_sum, Finset.sum_eq_single i]
  · rw [biasedInfluence_eq_update]
    simp only [Function.update_self, boolReal_eq_bitVal, bitVal_true, bitVal_false, sub_zero,
      one_pow, bernoulliAverage, mul_one]
    simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
  · intro j _ hji
    rw [biasedInfluence_eq_update]
    simp [Function.update_of_ne hji.symm, bernoulliAverage]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Majority function `maj^(n) : {0, 1}^{2n+1} → {0, 1}` (`monotonicity/s.ordered.tex:41-54`). -/
@[expose] def majFun (n : ℕ) (x : Fin (2 * n + 1) → Bool) : Bool :=
  decide (n < weight x)

theorem majFun_monotone (n : ℕ) : Monotone (majFun n) := by
  intro x y hxy
  have hle : weight x ≤ weight y := Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := hxy i; rw [hi] at this; exact Bool.eq_true_of_true_le this
  simp only [majFun]
  by_cases hx : n < weight x
  · simp [hx, lt_of_lt_of_le hx hle]
  · simp [hx]

theorem majFun_biasedAverage_add_one_sub (n : ℕ) (p : ℝ) :
    bernoulliAverage p (boolReal (majFun n)) + bernoulliAverage (1 - p) (boolReal (majFun n)) =
      1 := by
  let neg : (Fin (2 * n + 1) → Bool) ≃ (Fin (2 * n + 1) → Bool) :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  have hneg_w (x : Fin (2 * n + 1) → Bool) :
      bernoulliWeight (1 - p) (neg x) = bernoulliWeight p x := by
    simp only [bernoulliWeight, neg]
    refine Finset.prod_congr rfl fun i _ => by cases hxi : x i <;> simp [hxi]
  have hneg_wt (x : Fin (2 * n + 1) → Bool) : weight x + weight (neg x) = 2 * n + 1 := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n + 1))))
      (fun i => x i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have heq : (Finset.univ.filter fun i => ¬ x i = true) =
        Finset.univ.filter fun i => neg x i = true := by
      ext i; simp [neg]
    rw [heq] at hsum; exact hsum
  have hneg_maj (x : Fin (2 * n + 1) → Bool) :
      boolReal (majFun n) x + boolReal (majFun n) (neg x) = 1 := by
    have hwt := hneg_wt x
    simp only [boolReal_eq_bitVal, majFun]
    by_cases hx : n < weight x
    · have hnx : ¬ n < weight (neg x) := by omega
      simp [hx, hnx, bitVal]
    · have hnx : n < weight (neg x) := by omega
      simp [hx, hnx, bitVal]
  simp only [bernoulliAverage]
  rw [← neg.sum_comp (fun x => bernoulliWeight (1 - p) x * boolReal (majFun n) x)]
  simp_rw [hneg_w, ← Finset.sum_add_distrib, ← mul_add, hneg_maj, mul_one]
  simpa [prodWeight_const] using sum_prodWeight (ι := Fin (2 * n + 1)) (fun _ => p)

/-! ### Theorem 5.2: Tractable Ordered PCSPs via Sharp Thresholds -/

/-- Uniform random minor expectation identity: for any `f : {0, 1}^n → {0, 1}` and `x : {0, 1}^m`,
the average of `f (x ∘ π)` over all `m^n` maps `π : Fin n → Fin m` equals
`E_{μ_{|x|/m}}[f]`. -/
theorem avg_minor_eq_bernoulliAverage {n m : ℕ} (hm : 0 < m) (f : (Fin n → Bool) → Bool)
    (x : Fin m → Bool) :
    ((m : ℝ)⁻¹ ^ n) * ∑ π : Fin n → Fin m, boolReal (minor f π) x =
      bernoulliAverage ((weight x : ℝ) / (m : ℝ)) (boolReal f) := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  -- Group `π : Fin n → Fin m` by the induced bitstring `y = x ∘ π : Fin n → Bool`.
  have hfiber (y : Fin n → Bool) :
      ((Finset.univ.filter fun π : Fin n → Fin m => x ∘ π = y).card : ℝ) * ((m : ℝ)⁻¹ ^ n) =
        bernoulliWeight ((weight x : ℝ) / (m : ℝ)) y := by
    have hcard : (Finset.univ.filter fun π : Fin n → Fin m => x ∘ π = y).card =
        ∏ i : Fin n, (Finset.univ.filter fun j : Fin m => x j = y i).card := by
      let S (i : Fin n) : Finset (Fin m) := Finset.univ.filter fun j => x j = y i
      have heq : (Finset.univ.filter fun π : Fin n → Fin m => x ∘ π = y) = Fintype.piFinset S := by
        ext π; simp [S, Fintype.mem_piFinset, funext_iff]
      rw [heq, Fintype.card_piFinset]
    have hpow : ((m : ℝ)⁻¹ ^ n) = ∏ _i : Fin n, (m : ℝ)⁻¹ := by simp
    rw [hcard, Nat.cast_prod, hpow, ← Finset.prod_mul_distrib]
    simp only [bernoulliWeight]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hy : y i
    · have hfalse : (Finset.univ.filter fun j : Fin m => x j = false).card = m - weight x := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (fun j => x j = true)
        simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hsum
        change weight x + (Finset.univ.filter fun j : Fin m => x j = false).card = m at hsum
        omega
      rw [hfalse, Nat.cast_sub (by simpa using weight_le x)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [hm_ne]
    · simp only [↓reduceIte, weight]
      rw [div_eq_mul_inv]
  calc ((m : ℝ)⁻¹ ^ n) * ∑ π : Fin n → Fin m, boolReal (minor f π) x
      = ((m : ℝ)⁻¹ ^ n) * ∑ y : Fin n → Bool,
          ∑ π with x ∘ π = y, boolReal f y := by
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun π : Fin n → Fin m => x ∘ π) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun π hπ => ?_
        have hEq : x ∘ π = y := (Finset.mem_filter.1 hπ).2
        change boolReal f (x ∘ π) = boolReal f y
        rw [hEq]
    _ = ∑ y : Fin n → Bool,
          ((Finset.univ.filter fun π : Fin n → Fin m => x ∘ π = y).card : ℝ) *
            ((m : ℝ)⁻¹ ^ n) * boolReal f y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = bernoulliAverage ((weight x : ℝ) / (m : ℝ)) (boolReal f) := by
        simp_rw [hfiber]; rfl

/-- Helper: every monotone function in a constant-free minion is idempotent. -/
theorem idempotent_of_monotone_not_containsConstant {M : Minion Bool Bool}
    (hord : IsOrderedMinion M) (hnc : ¬ ContainsConstant M) {n : ℕ} (hn : 0 < n)
    {f : (Fin n → Bool) → Bool} (hf : M.mem hn f) : IsIdempotent f := by
  have hmono : Monotone f := hord hn f hf
  intro a
  cases a
  · by_contra hne
    have h0 : f (fun _ => false) = true := Bool.eq_true_of_not_eq_false hne
    have hall : f = fun _ => true := funext fun x => by
      have hle : f (fun _ => false) ≤ f x := hmono (fun _ => Bool.false_le _)
      rw [h0] at hle; exact Bool.eq_true_of_true_le hle
    exact hnc ⟨true, n, hn, hall ▸ hf⟩
  · by_contra hne
    have h1 : f (fun _ => true) = false := Bool.eq_false_iff.2 hne
    have hall : f = fun _ => false := funext fun x => by
      have hle : f x ≤ f (fun _ => true) := hmono (fun _ => Bool.le_true _)
      rw [h1] at hle; exact Bool.eq_false_of_le_false hle
    exact hnc ⟨false, n, hn, hall ▸ hf⟩

/-- **Theorem 5.2** (*Tractable Ordered PCSPs*, `monotonicity/s.ordered.tex:102-141`):
if an ordered minion `M` exhibits sharp thresholds, i.e., for every `ε > 0` there is `f ∈ M`
whose transition set `{p ∈ [0, 1] | E_p[f] ∈ (ε, 1 - ε)}` has Lebesgue measure `< ε`, then `M`
contains a constant function or includes one of `MAX`, `MIN`, or `THR_t` for some `t ∈ (0, 1)`. -/
theorem ordered_tractability {M : Minion Bool Bool} (hord : IsOrderedMinion M)
    (hsharp : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      M.mem hn f ∧
        volume.real {p : ℝ | p ∈ Set.Icc 0 1 ∧
          bernoulliAverage p (boolReal f) ∈ Set.Ioo ε (1 - ε)} < ε) :
    ContainsConstant M ∨ maxMinion.Sub M ∨ minMinion.Sub M ∨
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (thrMinion t).Sub M := by
  by_cases hconst : ContainsConstant M
  · exact Or.inl hconst
  right
  -- For each `k : ℕ`, choose `f_k ∈ M` for `ε_k = 1 / (k + 3)` and its median `p_k ∈ [0, 1]`.
  have hstep (k : ℕ) : ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool) (p : ℝ),
      M.mem hn f ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧
        bernoulliAverage p (boolReal f) = 1 / 2 ∧
        (∀ q ∈ Set.Icc (0 : ℝ) 1, q < p - ((k + 3 : ℕ) : ℝ)⁻¹ →
          bernoulliAverage q (boolReal f) ≤ ((k + 3 : ℕ) : ℝ)⁻¹) ∧
        (∀ q ∈ Set.Icc (0 : ℝ) 1, p + ((k + 3 : ℕ) : ℝ)⁻¹ < q →
          1 - ((k + 3 : ℕ) : ℝ)⁻¹ ≤ bernoulliAverage q (boolReal f)) := by
    let ε : ℝ := ((k + 3 : ℕ) : ℝ)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε_lt : ε < 1 / 2 := by
      dsimp only [ε]
      have h2 : (2 : ℝ) < ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by positivity) (by norm_num)]
      exact h2
    obtain ⟨n, hn, f, hf, hvol⟩ := hsharp ε hε0
    have hmono : Monotone f := hord hn f hf
    have hid : IsIdempotent f := idempotent_of_monotone_not_containsConstant hord hconst hn hf
    have hE0 : bernoulliAverage 0 (boolReal f) = 0 := by
      have h0 := bernoulliAverage_zero (boolReal f)
      rw [h0, boolReal_eq_bitVal, hid false, bitVal_false]
    have hE1 : bernoulliAverage 1 (boolReal f) = 1 := by
      rw [bernoulliAverage, Finset.sum_eq_single (fun _ => true)]
      · simp [bernoulliWeight, hid true]
      · intro x _ hx
        have ⟨i, hi⟩ : ∃ i, x i = false := by
          by_contra h; push Not at h
          exact hx (funext fun i => Bool.eq_true_of_not_eq_false (h i))
        have h0 : bernoulliWeight (1 : ℝ) x = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hcont : Continuous (fun q : ℝ => bernoulliAverage q (boolReal f)) := by
      have hsum_cont : ∀ (s : Finset (Fin n → Bool)),
          Continuous (fun q : ℝ => ∑ x ∈ s, bernoulliWeight q x * boolReal f x) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          refine Continuous.add (Continuous.mul ?_ continuous_const) ih
          have hprod_cont : ∀ (t : Finset (Fin n)),
              Continuous (fun q : ℝ => ∏ i ∈ t, if a i = true then q else 1 - q) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert i t hi ih' =>
              simp_rw [Finset.prod_insert hi]
              exact Continuous.mul (by cases a i <;> continuity) ih'
          exact hprod_cont Finset.univ
      exact hsum_cont Finset.univ
    have hstrict : StrictMonoOn (fun q : ℝ => bernoulliAverage q (boolReal f)) (Set.Icc 0 1) :=
      strictMonoOn_bernoulliAverage_bitVal_of_monotone hmono
        ⟨fun _ => false, fun _ => true, by simp [hid false, hid true]⟩
    -- Find `p ∈ [0, 1]` with `E_p[f] = 1/2` via IVT.
    have hmem_half : (1 / 2 : ℝ) ∈ Set.Icc (bernoulliAverage 0 (boolReal f))
        (bernoulliAverage 1 (boolReal f)) := by rw [hE0, hE1]; norm_num
    obtain ⟨p, hpIcc, hp_half⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hcont.continuousOn hmem_half
    refine ⟨n, hn, f, p, hf, hpIcc, hp_half, ?_, ?_⟩
    · intro q hqIcc hqlt
      by_contra hgt; push Not at hgt
      let S_tr : Set ℝ := {r : ℝ | r ∈ Set.Icc 0 1 ∧ bernoulliAverage r (boolReal f) ∈
        Set.Ioo ε (1 - ε)}
      have hsub : Set.Ioo q p ⊆ S_tr := by
        intro r hr
        have hrIcc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hqIcc.1.trans hr.1.le, hr.2.le.trans hpIcc.2⟩
        refine ⟨hrIcc, lt_trans hgt (hstrict hqIcc hrIcc hr.1),
          lt_trans (hstrict hrIcc hpIcc hr.2) (by linarith)⟩
      have hmeas_le : volume.real (Set.Ioo q p) ≤ volume.real S_tr :=
        measureReal_mono hsub ((measure_mono (s := S_tr) (t := Set.Icc (0 : ℝ) 1)
          (fun _ h => h.1)).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
      have hIoo : volume.real (Set.Ioo q p) = p - q := by
        rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      linarith
    · intro q hqIcc hqgt
      by_contra hlt; push Not at hlt
      let S_tr : Set ℝ := {r : ℝ | r ∈ Set.Icc 0 1 ∧ bernoulliAverage r (boolReal f) ∈
        Set.Ioo ε (1 - ε)}
      have hsub : Set.Ioo p q ⊆ S_tr := by
        intro r hr
        have hrIcc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hpIcc.1.trans hr.1.le, hr.2.le.trans hqIcc.2⟩
        refine ⟨hrIcc, lt_trans (by linarith) (hstrict hpIcc hrIcc hr.1),
          lt_trans (hstrict hrIcc hqIcc hr.2) hlt⟩
      have hmeas_le : volume.real (Set.Ioo p q) ≤ volume.real S_tr :=
        measureReal_mono hsub ((measure_mono (s := S_tr) (t := Set.Icc (0 : ℝ) 1)
          (fun _ h => h.1)).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
      have hIoo : volume.real (Set.Ioo p q) = q - p := by
        rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      linarith
  choose nn hn_pos ff pp hff_mem hpp_Icc hpp_half hlo hhi using hstep
  obtain ⟨t, htIcc, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hpp_Icc
  -- Common probabilistic minor-extraction lemma: given target `g : (Fin m → Bool) → Bool`,
  -- if `g` is `false` on `0^m`, `true` on `1^m`, and separates `< t` from `> t` with gap `δ > 0`,
  -- then `g ∈ M`.
  have hextract {m : ℕ} (hm : 0 < m) (g : (Fin m → Bool) → Bool)
      (hg0 : g (fun _ => false) = false) (hg1 : g (fun _ => true) = true)
      {δ : ℝ} (hδ : 0 < δ)
      (hsep : ∀ x : Fin m → Bool, weight x ≠ 0 → weight x ≠ m →
        (g x = false → (weight x : ℝ) / (m : ℝ) ≤ t - δ) ∧
        (g x = true → t + δ ≤ (weight x : ℝ) / (m : ℝ))) :
      M.mem hm g := by
    have hev1 : ∀ᶠ k in Filter.atTop, |pp (φ k) - t| < δ / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hφ_tend).eventually (gt_mem_nhds (by positivity))
    let K₀ : ℕ := max (Nat.ceil (2 / δ)) (2 ^ m)
    obtain ⟨k, hk1, hk2⟩ :=
      (Filter.eventually_and.2 ⟨hev1, Filter.eventually_ge_atTop K₀⟩).exists
    have hφk_ge : K₀ ≤ φ k := le_trans hk2 (hφ_mono.id_le k)
    let ε : ℝ := ((φ k + 3 : ℕ) : ℝ)⁻¹
    have hε_lt_δ : ε < δ / 2 := by
      dsimp only [ε]
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have h1 : 2 / δ ≤ (K₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
      have h2 : (K₀ : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφk_ge
      have h3 : (2 / δ) = (δ / 2)⁻¹ := by field_simp [hδ.ne']
      push_cast; linarith
    have hε_lt_pow : (2 : ℝ) ^ m * ε < 1 := by
      dsimp only [ε]
      have h1 : (2 : ℝ) ^ m ≤ (K₀ : ℝ) := by exact_mod_cast le_max_right (Nat.ceil (2 / δ)) (2 ^ m)
      have h2 : (K₀ : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφk_ge
      rw [mul_inv_lt_iff₀ (by positivity), one_mul]
      push_cast; linarith
    let n := nn (φ k)
    let f := ff (φ k)
    have hf_mem : M.mem (hn_pos (φ k)) f := hff_mem (φ k)
    have hf_id : IsIdempotent f := idempotent_of_monotone_not_containsConstant hord hconst _ hf_mem
    -- Bound the average disagreement over all `π : Fin n → Fin m`.
    have hbad_x (x : Fin m → Bool) :
        ((m : ℝ)⁻¹ ^ n) * ∑ π : Fin n → Fin m, (if minor f π x ≠ g x then (1 : ℝ) else 0) ≤ ε := by
      by_cases hw0 : weight x = 0
      · have hx0 : x = fun _ => false := funext fun j => by
          by_contra h; have h1 : x j = true := Bool.eq_true_of_not_eq_false h
          have : 0 < weight x := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
          omega
        subst hx0
        have hzero : ∑ π : Fin n → Fin m, (if minor f π (fun _ => false) ≠ g (fun _ => false)
            then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun π _ => by
            have : minor f π (fun _ => false) = false := hf_id false
            simp [this, hg0]
        rw [hzero, mul_zero]; positivity
      · by_cases hwm : weight x = m
        · have hx1 : x = fun _ => true := funext fun j => by
            by_contra h
            have hlt : weight x < m := by
              have hss : (Finset.univ.filter fun r : Fin m => x r = true) ⊂ Finset.univ :=
                Finset.ssubset_univ_iff.2 fun heq => by
                  have : j ∈ Finset.univ.filter fun r : Fin m => x r = true := by rw [heq]; simp
                  exact h (Finset.mem_filter.1 this).2
              simpa [weight] using Finset.card_lt_card hss
            omega
          subst hx1
          have hzero : ∑ π : Fin n → Fin m, (if minor f π (fun _ => true) ≠ g (fun _ => true)
              then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun π _ => by
              have : minor f π (fun _ => true) = true := hf_id true
              simp [this, hg1]
          rw [hzero, mul_zero]; positivity
        · have hqIcc : (weight x : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (by positivity)).2
              (by exact_mod_cast (by simpa using weight_le x : weight x ≤ m))⟩
          have habs := abs_lt.1 hk1
          cases hgx : g x
          · have hqle := (hsep x hw0 hwm).1 hgx
            have hqlt : (weight x : ℝ) / (m : ℝ) < pp (φ k) - ε := by linarith
            have heq : ∑ π : Fin n → Fin m, (if minor f π x ≠ false then (1 : ℝ) else 0) =
                ∑ π : Fin n → Fin m, boolReal (minor f π) x :=
              Finset.sum_congr rfl fun π _ => by
                cases hmp : minor f π x <;> simp [hmp]
            rw [heq, avg_minor_eq_bernoulliAverage hm f x]
            exact hlo (φ k) _ hqIcc hqlt
          · have hqge := (hsep x hw0 hwm).2 hgx
            have hqgt : pp (φ k) + ε < (weight x : ℝ) / (m : ℝ) := by linarith
            have heq : ((m : ℝ)⁻¹ ^ n) *
                  ∑ π : Fin n → Fin m, (if minor f π x ≠ true then (1 : ℝ) else 0) =
                1 - ((m : ℝ)⁻¹ ^ n) * ∑ π : Fin n → Fin m, boolReal (minor f π) x := by
              have hpt (π : Fin n → Fin m) :
                  (if minor f π x ≠ true then (1 : ℝ) else 0) = 1 - boolReal (minor f π) x := by
                cases hmp : minor f π x <;> simp [hmp]
              simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub]
              have h1 : ((m : ℝ)⁻¹ ^ n) * ((m ^ n : ℕ) : ℝ) = 1 := by
                rw [Nat.cast_pow, inv_pow, inv_mul_cancel₀ (by positivity)]
              rw [h1]
            rw [heq, avg_minor_eq_bernoulliAverage hm f x]
            linarith [hhi (φ k) _ hqIcc hqgt]
    -- Average over `π` of `#{x | minor f π x ≠ g x}` is `< 1`, so some `π` has `minor f π = g`!
    have htot_lt : ((m : ℝ)⁻¹ ^ n) *
        ∑ π : Fin n → Fin m, ∑ x : Fin m → Bool,
          (if minor f π x ≠ g x then (1 : ℝ) else 0) < 1 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ x : Fin m → Bool,
              ((m : ℝ)⁻¹ ^ n) * ∑ π : Fin n → Fin m, (if minor f π x ≠ g x then (1 : ℝ) else 0)
          ≤ ∑ _x : Fin m → Bool, ε := Finset.sum_le_sum fun x _ => hbad_x x
        _ = (2 : ℝ) ^ m * ε := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
        _ < 1 := hε_lt_pow
    have hex_π : ∃ π : Fin n → Fin m,
        ∑ x : Fin m → Bool, (if minor f π x ≠ g x then (1 : ℝ) else 0) < 1 := by
      by_contra hall; push Not at hall
      have hge : 1 ≤ ((m : ℝ)⁻¹ ^ n) *
          ∑ π : Fin n → Fin m, ∑ x : Fin m → Bool, (if minor f π x ≠ g x then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = ((m : ℝ)⁻¹ ^ n) * ∑ _π : Fin n → Fin m, (1 : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, mul_one, Nat.cast_pow, inv_pow]
              exact (inv_mul_cancel₀ (by positivity)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hall π) (by positivity)
      linarith
    obtain ⟨π, hπ⟩ := hex_π
    have hπ_eq : minor f π = g := funext fun x => by
      by_contra hne
      have hle : (1 : ℝ) ≤ ∑ y : Fin m → Bool, (if minor f π y ≠ g y then (1 : ℝ) else 0) := by
        have h1 := Finset.single_le_sum
          (f := fun y : Fin m → Bool => if minor f π y ≠ g y then (1 : ℝ) else 0)
          (fun y _ => by split_ifs <;> norm_num) (Finset.mem_univ x)
        simpa [hne] using h1
      linarith
    exact hπ_eq ▸ M.minor_closed (hn_pos (φ k)) hm π hf_mem
  -- Split on `t = 0`, `t = 1`, or `t ∈ (0, 1)`.
  rcases eq_or_lt_of_le htIcc.1 with ht0 | ht0
  · left
    rw [maxMinion_sub_iff]
    intro m hm
    refine hextract hm (maxFun m) (by simp [maxFun_apply])
      (by simp only [maxFun_apply, decide_eq_true_eq]; exact ⟨⟨0, hm⟩, trivial⟩)
      (δ := (m : ℝ)⁻¹) (by positivity) ?_
    intro x hw0 _
    have hmax_true : maxFun m x = true := by
      simp only [maxFun_apply, decide_eq_true_eq]
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hw0)
      exact ⟨j, (Finset.mem_filter.1 hj).2⟩
    refine ⟨fun h => by simp [hmax_true] at h, fun _ => ?_⟩
    rw [← ht0, zero_add, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.pos_of_ne_zero hw0) (by positivity)
  · rcases eq_or_lt_of_le htIcc.2 with ht1 | ht1
    · right; left
      rw [minMinion_sub_iff]
      intro m hm
      refine hextract hm (minFun m)
        (by simp only [minFun_apply, decide_eq_false_iff_not, not_forall]; exact ⟨⟨0, hm⟩,
          by decide⟩)
        (by simp [minFun_apply])
        (δ := (m : ℝ)⁻¹) (by positivity) ?_
      intro x _ hwm
      have hmin_false : minFun m x = false := by
        simp only [minFun_apply, decide_eq_false_iff_not, not_forall]
        by_contra hall; push Not at hall
        have : weight x = m := by
          simp [weight, Finset.filter_true_of_mem (fun j _ => hall j)]
        exact hwm this
      refine ⟨fun _ => ?_, fun h => by simp [hmin_false] at h⟩
      rw [ht1]
      have hle' : weight x ≤ m := by simpa using weight_le x
      have hle : weight x + 1 ≤ m := by omega
      have hleR : (weight x : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hle
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      rw [div_le_iff₀ hm_pos, sub_mul, one_mul, inv_mul_cancel₀ hm_pos.ne']
      linarith
    · right; right
      refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
      rw [thrMinion_sub_iff]
      intro m hm hnt
      have h0 : thrFun t m (fun _ => false) = false := by
        rw [thrFun_eq_false_iff]
        have hw : weight (fun _ : Fin m => false) = 0 := by simp [weight]
        rw [hw, Nat.cast_zero]; exact mul_nonneg ht0.le (Nat.cast_nonneg _)
      have h1 : thrFun t m (fun _ => true) = true := by
        rw [thrFun_eq_true_iff]
        have hw : weight (fun _ : Fin m => true) = m := by simp [weight]
        rw [hw]; nlinarith [show (0 : ℝ) < (m : ℝ) by positivity]
      -- Pick gap `δ > 0` separating `t` from every `r / m` (`0 ≤ r ≤ m`).
      let S_gap : Finset ℝ := (Finset.range (m + 1)).image fun r : ℕ => |(r : ℝ) / (m : ℝ) - t|
      have hS_ne : S_gap.Nonempty := ⟨|(0 : ℝ) / (m : ℝ) - t|,
        Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩⟩
      let δ := S_gap.min' hS_ne
      have hδ_pos : 0 < δ := by
        have hmem := Finset.min'_mem S_gap hS_ne
        rcases Finset.mem_image.1 hmem with ⟨r, _, hr⟩
        dsimp only [δ]; rw [← hr, abs_pos, sub_ne_zero]
        intro heq
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        exact hnt r (by rw [← heq]; field_simp [hm_ne])
      refine hextract hm (thrFun t m) h0 h1 hδ_pos ?_
      intro x _ _
      have hmem : |(weight x : ℝ) / (m : ℝ) - t| ∈ S_gap :=
        Finset.mem_image.2 ⟨weight x,
          Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using weight_le x)), rfl⟩
      have hgap : δ ≤ |(weight x : ℝ) / (m : ℝ) - t| := Finset.min'_le S_gap _ hmem
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      constructor
      · intro hfx
        have hle : (weight x : ℝ) ≤ t * (m : ℝ) := (thrFun_eq_false_iff _ _ _).1 hfx
        have hdiv : (weight x : ℝ) / (m : ℝ) ≤ t := (div_le_iff₀ hm_pos).2 hle
        rw [abs_of_nonpos (sub_nonpos.2 hdiv)] at hgap; linarith
      · intro hfx
        have hlt : t * (m : ℝ) < (weight x : ℝ) := (thrFun_eq_true_iff _ _ _).1 hfx
        have hdiv : t < (weight x : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_pos).2 hlt
        rw [abs_of_pos (sub_pos.2 hdiv)] at hgap; linarith


end Papers.arxiv_2604_22742
