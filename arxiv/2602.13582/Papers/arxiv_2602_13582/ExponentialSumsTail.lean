module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard and Luca Sabatini,
"Expanding groups with large diameter", arXiv:2602.13582 (v1),
https://arxiv.org/abs/2602.13582. Original paper copyright (c) 2026 Sean Eberhard and
Luca Sabatini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2602_13582.Defs

import PaperLib.Analysis.BanachUniversality.Hoeffding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.QuotientRing

/-!
# Permutational Exponential Sums and Concentration Tail Bounds (`arXiv:2602.13582v1`)

Formalizes the coordinate equivalence `V₀ ≃ (ℤ/pℤ)^{n - 1}`, additive character orthogonality on
`ℤ/pℤ`, symmetry and norm bounds for permutational exponential sums `λ_{v, w}` and `λ_v(u)`, and
the Hoeffding concentration bound for support-one permutational exponential sums from Sean
Eberhard and Luca Sabatini,
*Expanding groups with large diameter* (`arXiv:2602.13582v1`).
-/

namespace Papers.arxiv_2602_13582

open scoped BigOperators Papers.arxiv_2602_13582

private lemma sum_fin_pred_add_last {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = (∑ k : Fin (n - 1), f ⟨k.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]; congr 1

private def deletedPermFromPred {n p : ℕ} (x : Fin (n - 1) → ZMod p) : Fin n → ZMod p :=
  fun i ↦ if h : i.1 < n - 1 then x ⟨i.1, h⟩ else -∑ k : Fin (n - 1), x k

private lemma deletedPermFromPred_mem {n p : ℕ} (hn : 1 ≤ n) (x : Fin (n - 1) → ZMod p) :
    deletedPermFromPred x ∈ deletedPermSubmodule n p := by
  rw [mem_deletedPermSubmodule_iff, sum_fin_pred_add_last hn]
  simp [deletedPermFromPred]

private lemma deletedPermFromPred_left_inv {n p : ℕ} (hn : 1 ≤ n)
    (v : deletedPermSubmodule n p) :
    (⟨deletedPermFromPred fun k : Fin (n - 1) ↦ v.1 ⟨k.1, by omega⟩,
      deletedPermFromPred_mem hn _⟩ : deletedPermSubmodule n p) = v := by
  ext i
  have hi_lt : i.1 < n := i.2
  by_cases hi : i.1 < n - 1
  · simp [deletedPermFromPred, hi]
  · let lastIdx : Fin n := ⟨n - 1, by omega⟩
    have hsum : ∑ j : Fin n, v.1 j = 0 := mem_deletedPermSubmodule_iff.mp v.2
    rw [sum_fin_pred_add_last hn] at hsum
    rw [show i = lastIdx from Fin.ext (show i.1 = n - 1 by omega)]
    simp [deletedPermFromPred, lastIdx, eq_neg_of_add_eq_zero_right hsum]

private lemma deletedPermFromPred_right_inv {n p : ℕ} (hn : 1 ≤ n)
    (x : Fin (n - 1) → ZMod p) :
    (fun k : Fin (n - 1) ↦
      (⟨deletedPermFromPred x, deletedPermFromPred_mem hn x⟩ :
        deletedPermSubmodule n p).1 ⟨k.1, by omega⟩) = x :=
  funext fun k ↦ by simp [deletedPermFromPred, k.2]

public section

/-! ### Coordinate Parametrization of `V₀` and Submodule Invariance -/

/-- Explicit bijection `V₀ ≃ (ℤ/pℤ)^{n - 1}` projecting onto the first `n - 1` coordinates
and recovering the final coordinate as `-∑_{k < n - 1} x_k`. -/
def deletedPermEquivFinPred {n p : ℕ} (hn : 1 ≤ n) :
    deletedPermSubmodule n p ≃ (Fin (n - 1) → ZMod p) where
  toFun v k := v.1 ⟨k.1, by omega⟩
  invFun x := ⟨deletedPermFromPred x, deletedPermFromPred_mem hn x⟩
  left_inv := deletedPermFromPred_left_inv hn
  right_inv := deletedPermFromPred_right_inv hn

@[simp]
lemma deletedPermEquivFinPred_apply {n p : ℕ} (hn : 1 ≤ n)
    (v : deletedPermSubmodule n p) (k : Fin (n - 1)) :
    deletedPermEquivFinPred hn v k = v.1 ⟨k.1, by omega⟩ := (rfl)

@[simp]
lemma deletedPermEquivFinPred_symm_apply {n p : ℕ} (hn : 1 ≤ n)
    (x : Fin (n - 1) → ZMod p) (i : Fin n) :
    ((deletedPermEquivFinPred hn).symm x).1 i =
      if h : i.1 < n - 1 then x ⟨i.1, h⟩ else -∑ k : Fin (n - 1), x k := (rfl)

/-- Cardinality of the deleted permutation submodule: `|V₀| = p^{n - 1}` for `1 ≤ n` and
`p ≠ 0`. -/
theorem card_deletedPermSubmodule {n p : ℕ} [NeZero p] (hn : 1 ≤ n) :
    Fintype.card (deletedPermSubmodule n p) = p ^ (n - 1) := by
  rw [Fintype.card_congr (deletedPermEquivFinPred hn), Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- The constant-vector submodule `⟨1⟩` is invariant under coordinate permutations. -/
lemma permActVec_mem_constSubmodule {n p : ℕ} (σ : Equiv.Perm (Fin n))
    {w : Fin n → ZMod p} (hw : w ∈ constSubmodule n p) :
    permActVec σ w ∈ constSubmodule n p := by
  rcases mem_constSubmodule_iff.mp hw with ⟨c, rfl⟩
  exact mem_constSubmodule_iff.mpr ⟨c, by ext i; simp⟩

/-! ### Additive Character Homomorphism and Orthogonality on `ℤ/pℤ` -/

/-- Multiplicativity of the canonical additive character: `e_p(x + y) = e_p(x) * e_p(y)`. -/
theorem expChar_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    expChar p (x + y) = expChar p x * expChar p y :=
  AddChar.map_add_eq_mul ZMod.stdAddChar x y

/-- Conjugation under negation: `e_p(-x) = star (e_p(x))`. -/
theorem expChar_neg {p : ℕ} [NeZero p] (x : ZMod p) : expChar p (-x) = star (expChar p x) := by
  rw [expChar_def, AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_expChar p x),
    ← Complex.star_def]

/-- Character difference identity: `e_p(x - y) = e_p(x) * star (e_p(y))`. -/
theorem expChar_sub {p : ℕ} [NeZero p] (x y : ZMod p) :
    expChar p (x - y) = expChar p x * star (expChar p y) := by
  rw [sub_eq_add_neg, expChar_add, expChar_neg]

/-- Orthogonality of nontrivial additive characters on `ℤ/pℤ`: for prime `p` and `u ≠ 0`,
`∑_{x ∈ ℤ/pℤ} e_p(u * x) = 0`. -/
theorem sum_expChar_mul_eq_zero {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0) :
    ∑ x : ZMod p, expChar p (u * x) = 0 :=
  AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hu)

/-! ### Symmetry, Norm Bounds, and Support-One Reduction for Permutational Sums -/

/-- Every normalized permutational exponential sum satisfies `‖λ_{v, w}‖ ≤ 1`. -/
theorem norm_permExpSum_le_one {n p : ℕ} [NeZero p] (v w : Fin n → ZMod p) :
    ‖permExpSum v w‖ ≤ 1 := by
  rw [permExpSum_def, norm_mul, norm_inv, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hfac_pos.le)).trans_eq <| by
    simp [Finset.sum_const, Fintype.card_perm, inv_mul_cancel₀ hfac_pos.ne']

/-- Right permutation invariance: `λ_{v, w^τ} = λ_{v, w}`. -/
theorem permExpSum_permActVec_right {n p : ℕ} [NeZero p] (v w : Fin n → ZMod p)
    (τ : Equiv.Perm (Fin n)) :
    permExpSum v (permActVec τ w) = permExpSum v w := by
  rw [permExpSum_def, permExpSum_def]; congr 1; simp_rw [← permActVec_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ expChar p (dotProduct v (permActVec σ w)))

/-- Left permutation invariance: `λ_{v^τ, w} = λ_{v, w}`. -/
theorem permExpSum_permActVec_left {n p : ℕ} [NeZero p] (τ : Equiv.Perm (Fin n))
    (v w : Fin n → ZMod p) :
    permExpSum (permActVec τ v) w = permExpSum v w := by
  rw [permExpSum_def, permExpSum_def]; congr 1
  have hdot : ∀ σ : Equiv.Perm (Fin n),
      dotProduct (permActVec τ v) (permActVec σ w) =
        dotProduct v (permActVec (σ * τ⁻¹) w) := fun σ ↦ by
    simp only [dotProduct, permActVec_apply]
    rw [← Equiv.sum_comp τ⁻¹ (fun i ↦ v (τ i) * w (σ i))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Equiv.Perm.mul_apply]
  simp_rw [hdot]
  exact Equiv.sum_comp (Equiv.mulRight τ⁻¹) (fun σ ↦ expChar p (dotProduct v (permActVec σ w)))

/-- Constant-shift invariance when `v ∈ V₀`: `λ_{v, w + c · 1} = λ_{v, w}`. -/
theorem permExpSum_add_const {n p : ℕ} [NeZero p] {v : Fin n → ZMod p}
    (hv : v ∈ deletedPermSubmodule n p) (w : Fin n → ZMod p) (c : ZMod p) :
    permExpSum v (w + Function.const (Fin n) c) = permExpSum v w := by
  have hv0 : ∑ i : Fin n, v i = 0 := mem_deletedPermSubmodule_iff.mp hv
  rw [permExpSum_def, permExpSum_def]; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg (expChar p) ?_
  simp only [dotProduct, Pi.add_apply, permActVec_apply, Function.const_apply, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hv0, zero_mul, add_zero]

/-- Every support-one permutational exponential sum satisfies `‖λ_v(u)‖ ≤ 1`. -/
theorem norm_singleExpSum_le_one {n p : ℕ} [NeZero p] (v : Fin n → ZMod p) (u : ZMod p) :
    ‖singleExpSum v u‖ ≤ 1 := by
  rw [singleExpSum_def]; exact norm_permExpSum_le_one v (singleCoordVec n p u)

/-- Reduction of the support-one permutational exponential sum to a coordinate average:
`λ_v(u) = n⁻¹ ∑_{i ∈ Fin n} e_p(u v_i)` for `0 < n`. -/
theorem singleExpSum_eq_sum {n p : ℕ} [NeZero p] (hn : 0 < n) (v : Fin n → ZMod p) (u : ZMod p) :
    singleExpSum v u = (n : ℂ)⁻¹ * ∑ i : Fin n, expChar p (u * v i) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let f : Equiv.Perm (Fin n) → Fin n := fun σ ↦ σ⁻¹ i₀
  let F : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun i ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ f σ = i
  have hcard_fib : ∀ i ∈ (Finset.univ : Finset (Fin n)), (F i).card = (F i₀).card := fun i _ ↦ by
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap i i₀)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hf : σ⁻¹ i₀ = i := (Finset.mem_filter.mp hσ).2
        change Equiv.swap i i₀ (σ⁻¹ i₀) = i₀; rw [hf]; exact Equiv.swap_apply_left i i₀⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun σ hσ ↦ ⟨σ * Equiv.swap i i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hf : σ⁻¹ i₀ = i₀ := (Finset.mem_filter.mp hσ).2
        change Equiv.swap i i₀ (σ⁻¹ i₀) = i; rw [hf]; exact Equiv.swap_apply_right i i₀⟩,
        by ext j; simp⟩)
  have hfac_eq : n * (F i₀).card = Nat.factorial n := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ i ∈ (Finset.univ : Finset (Fin n)), (F i).card := by
      simpa [F] using Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at huniv
    rw [huniv, Finset.sum_congr rfl hcard_fib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hdot : ∀ σ : Equiv.Perm (Fin n),
      dotProduct v (permActVec σ (singleCoordVec n p u)) = u * v (f σ) := fun σ ↦ by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (f σ))]
    have h0 : (σ (f σ) : ℕ) = 0 := congrArg Fin.val (Equiv.apply_symm_apply σ i₀)
    have hrest : ∑ j ∈ Finset.univ.erase (f σ), v j * permActVec σ (singleCoordVec n p u) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne0 : (σ j : ℕ) ≠ 0 :=
          fun h ↦ (Finset.mem_erase.mp hj).1 ((Equiv.eq_symm_apply σ).mpr (Fin.ext h))
        rw [permActVec_apply]
        simp only [singleCoordVec_apply, hne0, ↓reduceIte, mul_zero]
    rw [hrest, add_zero, permActVec_apply]
    simp only [singleCoordVec_apply, h0, ↓reduceIte, mul_comm]
  have hsum_fib : (∑ σ : Equiv.Perm (Fin n), expChar p (u * v (f σ))) =
      ((F i₀).card : ℂ) * ∑ i : Fin n, expChar p (u * v i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
    have hinner : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (∑ σ ∈ F i, expChar p (u * v (f σ))) = ((F i₀).card : ℂ) * expChar p (u * v i) :=
      fun i hi ↦ by
        have hc : (∑ σ ∈ F i, expChar p (u * v (f σ))) = ∑ _σ ∈ F i, expChar p (u * v i) :=
          Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
        rw [hc, Finset.sum_const, nsmul_eq_mul, hcard_fib i hi]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [singleExpSum_def, permExpSum_def]; simp_rw [hdot]; rw [hsum_fib]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfacC : (n : ℂ) * ((F i₀).card : ℂ) = (Nat.factorial n : ℂ) := by exact_mod_cast hfac_eq
  have hF_ne : ((F i₀).card : ℂ) ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hfacC; exact hfac_ne hfacC.symm
  rw [← hfacC]; field_simp [hn_ne, hF_ne]

/-! ### Nonemptiness and Counting Probability on `V₀` -/

/-- For prime `p`, the finset `nonzeroZModFinset p` of nonzero elements of `ℤ/pℤ` is nonempty. -/
theorem nonzeroZModFinset_nonempty {p : ℕ} [Fact p.Prime] :
    (nonzeroZModFinset p).Nonempty :=
  ⟨1, mem_nonzeroZModFinset_iff.mpr one_ne_zero⟩

/-- For prime `p` and `2 ≤ n`, the finset `nonconstVecFinset n p` of nonconstant vectors is
nonempty, witnessed by `(1, 0, …, 0)`. -/
theorem nonconstVecFinset_nonempty {n p : ℕ} [Fact p.Prime] (hn : 2 ≤ n) :
    (nonconstVecFinset n p).Nonempty := by
  refine ⟨singleCoordVec n p 1, mem_nonconstVecFinset_iff.mpr fun hconst ↦ ?_⟩
  rcases mem_constSubmodule_iff.mp hconst with ⟨c, hc⟩
  have h0 : singleCoordVec n p 1 ⟨0, by omega⟩ = c := congrFun hc ⟨0, by omega⟩
  have h1 : singleCoordVec n p 1 ⟨1, by omega⟩ = c := congrFun hc ⟨1, by omega⟩
  simp only [singleCoordVec_apply, ↓reduceIte] at h0 h1
  exact one_ne_zero (h0.trans h1.symm)

/-- Explicit counting formula for the uniform probability measure on `deletedPermSubmodule n p`. -/
theorem uniformDeletedPermProb_eq_card_div {n p : ℕ} [NeZero p]
    (E : Set (deletedPermSubmodule n p)) [DecidablePred (· ∈ E)] :
    uniformDeletedPermProb n p E =
      ((Finset.univ.filter (· ∈ E)).card : ℝ) /
        (Fintype.card (deletedPermSubmodule n p) : ℝ) := by
  let instFin : Fintype (deletedPermSubmodule n p) := inferInstance
  rw [uniformDeletedPermProb_def, Finset.coe_univ, MeasureTheory.measureReal_def,
    @ProbabilityTheory.uniformOn_univ (deletedPermSubmodule n p) ⊤ instFin E]
  have hE : E = (Finset.univ.filter (· ∈ E) : Set (deletedPermSubmodule n p)) := by ext v; simp
  conv_lhs => rw [hE]
  rw [@MeasureTheory.Measure.count_apply_finite (deletedPermSubmodule n p) ⊤ _ _
    (Finset.finite_toSet _), ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 3; ext v; simp

end

private lemma uniformDeletedPermProb_le_one {n p : ℕ} [NeZero p]
    (E : Set (deletedPermSubmodule n p)) : uniformDeletedPermProb n p E ≤ 1 := by
  classical
  rw [uniformDeletedPermProb_eq_card_div]
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le Finset.univ (· ∈ E))
    (Nat.cast_nonneg _)

private lemma uniformDeletedPermProb_empty {n p : ℕ} [NeZero p] :
    uniformDeletedPermProb n p ∅ = 0 := by
  rw [uniformDeletedPermProb_eq_card_div]
  simp only [Set.mem_empty_iff_false, Finset.filter_false, Finset.card_empty,
    CharP.cast_eq_zero, zero_div]

private lemma uniformDeletedPermProb_mono {n p : ℕ} [NeZero p]
    {E₁ E₂ : Set (deletedPermSubmodule n p)} (h : E₁ ⊆ E₂) :
    uniformDeletedPermProb n p E₁ ≤ uniformDeletedPermProb n p E₂ := by
  classical
  rw [uniformDeletedPermProb_eq_card_div, uniformDeletedPermProb_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, h (Finset.mem_filter.mp hv).2⟩

private lemma uniformDeletedPermProb_union_le {n p : ℕ} [NeZero p]
    (E₁ E₂ : Set (deletedPermSubmodule n p)) :
    uniformDeletedPermProb n p (E₁ ∪ E₂) ≤
      uniformDeletedPermProb n p E₁ + uniformDeletedPermProb n p E₂ := by
  classical
  rw [uniformDeletedPermProb_eq_card_div, uniformDeletedPermProb_eq_card_div,
    uniformDeletedPermProb_eq_card_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (· ∈ E₁ ∪ E₂) ⊆
      Finset.univ.filter (· ∈ E₁) ∪ Finset.univ.filter (· ∈ E₂) := fun v hv ↦ by
    rcases (Finset.mem_filter.mp hv).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma one_le_four_mul_exp_neg_eleven_eighths : (1 : ℝ) ≤ 4 * Real.exp (-(11 / 8 : ℝ)) := by
  have hpow : (Real.exp (11 / 8 : ℝ)) ^ 8 ≤ (4 : ℝ) ^ 8 := by
    calc (Real.exp (11 / 8 : ℝ)) ^ 8 = Real.exp ((8 : ℕ) * (11 / 8 : ℝ)) :=
          (Real.exp_nat_mul (11 / 8 : ℝ) 8).symm
      _ = (Real.exp 1) ^ 11 := by
          rw [show (8 : ℕ) * (11 / 8 : ℝ) = (11 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      _ ≤ (2.7182818286 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le 11
      _ ≤ (4 : ℝ) ^ 8 := by norm_num
  have hle4 : Real.exp (11 / 8 : ℝ) ≤ 4 := le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow
  rw [Real.exp_neg]
  calc (1 : ℝ) = 4 * (4 : ℝ)⁻¹ := by norm_num
    _ ≤ 4 * (Real.exp (11 / 8 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr hle4)
        (by norm_num)

private lemma hoeffding_coord_tail {n p : ℕ} (hn : 1 ≤ n) [Fact p.Prime]
    (f : ZMod p → ℝ) (hf0 : ∑ a : ZMod p, f a = 0) (hfb : ∀ a : ZMod p, |f a| ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) :
    uniformDeletedPermProb n p
        {v : deletedPermSubmodule n p | s ≤ ∑ k : Fin (n - 1), f (v.1 ⟨k.1, by omega⟩)} ≤
      Real.exp (-s ^ 2 / (2 * (n - 1 : ℝ))) := by
  classical
  by_cases hn1 : n = 1
  · subst hn1; simp only [Nat.cast_one, sub_self, mul_zero, div_zero, Real.exp_zero]
    exact uniformDeletedPermProb_le_one _
  · have hm_pos : (0 : ℝ) < (n - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    let W : ℝ := (Fintype.card (ZMod p) : ℝ) ^ (n - 1)
    have hW_pos : 0 < W := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (n - 1)
    have hprob_eq : uniformDeletedPermProb n p
          {v : deletedPermSubmodule n p | s ≤ ∑ k : Fin (n - 1), f (v.1 ⟨k.1, by omega⟩)} =
        W⁻¹ * ((Finset.univ.filter fun ω : Fin (n - 1) → ZMod p ↦
          s ≤ ∑ k : Fin (n - 1), f (ω k)).card : ℝ) := by
      rw [uniformDeletedPermProb_eq_card_div, card_deletedPermSubmodule hn, div_eq_mul_inv,
        mul_comm]
      refine congrArg₂ (· * ·) (by simp [W, ZMod.card]) (congrArg Nat.cast ?_)
      refine Finset.card_bij (fun v _ ↦ deletedPermEquivFinPred hn v)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h_eq ↦ (deletedPermEquivFinPred hn).injective h_eq)
        (fun ω hω ↦ ⟨(deletedPermEquivFinPred hn).symm ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by
          have heq : (∑ k : Fin (n -
            1), f (((deletedPermEquivFinPred hn).symm ω).1 ⟨k.1, by omega⟩)) =
              ∑ k : Fin (n - 1), f (ω k) := Finset.sum_congr rfl fun k _ ↦ by
            rw [← deletedPermEquivFinPred_apply hn, (deletedPermEquivFinPred hn).apply_symm_apply]
          rw [Set.mem_ofPred_eq, heq]; exact (Finset.mem_filter.mp hω).2⟩,
          (deletedPermEquivFinPred hn).apply_symm_apply ω⟩)
    let t : ℝ := s / (n - 1 : ℝ)
    have ht_nn : 0 ≤ t := div_nonneg hs hm_pos.le
    have hmarkov : ((Finset.univ.filter fun ω : Fin (n - 1) → ZMod p ↦
        s ≤ ∑ k : Fin (n - 1), f (ω k)).card : ℝ) ≤
          ∑ ω : Fin (n - 1) →
            ZMod p, Real.exp (-t * s) * Real.exp (t * ∑ k : Fin (n - 1), f (ω k)) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      split_ifs with hω
      · push_cast
        have h1 : (1 : ℝ) = Real.exp (-t * s) * Real.exp (t * s) := by rw [← Real.exp_add]; simp
        exact h1.trans_le (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht_nn)) (Real.exp_pos _).le)
      · push_cast; positivity
    have hhoeff := NormedSpace.JohnsonSzankowski.hoeffding_prod_exp
      (Fintype.card_pos : 0 < Fintype.card (ZMod p)) (n - 1) (fun _ ↦ f) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (fun _ ↦ hf0) (fun _ a ↦ hfb a) t
    have hsumC : ∑ _k : Fin (n - 1), (1 : ℝ) ^ 2 = (n - 1 : ℝ) := by simp [Nat.cast_sub hn]
    rw [hsumC] at hhoeff
    have hexp_simpl : -t * s + t ^ 2 * (n - 1 : ℝ) / 2 = -s ^ 2 / (2 * (n - 1 : ℝ)) := by
      dsimp only [t]; field_simp [hm_pos.ne']; ring
    rw [hprob_eq]
    have hstep1 : W⁻¹ * ((Finset.univ.filter fun ω : Fin (n - 1) → ZMod p ↦
        s ≤ ∑ k : Fin (n - 1), f (ω k)).card : ℝ) ≤
          Real.exp (-t * s) *
            (W⁻¹ * ∑ ω : Fin (n - 1) → ZMod p, Real.exp (t * ∑ k : Fin (n - 1), f (ω k))) := by
      have := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hW_pos.le)
      rw [← Finset.mul_sum] at this; linarith
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, hexp_simpl]))

public section

/-! ### Hoeffding Concentration Tail Bounds -/

/-- Support-one permutational exponential-sum tail bound (`\label{lem:tail-bound}`, part 1):
for `1 ≤ n`, prime `p`, `ε ≥ 2 / n`, and `u ≠ 0`,
`Pr_{v ∈ V₀}(‖λ_v(u)‖ ≥ ε) ≤ 4 exp(-ε² n / 8)`. -/
theorem prob_norm_singleExpSum_ge_le {n p : ℕ} (hn : 1 ≤ n) [Fact p.Prime]
    {ε : ℝ} (hε : 2 / (n : ℝ) ≤ ε) {u : ZMod p} (hu : u ≠ 0) :
    uniformDeletedPermProb n p {v | ε ≤ ‖singleExpSum v.1 u‖} ≤
      4 * Real.exp (-ε ^ 2 * (n : ℝ) / 8) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos two_pos hn_pos) hε
  by_cases hε_gt1 : 1 < ε
  · have hemp : {v : deletedPermSubmodule n p | ε ≤ ‖singleExpSum v.1 u‖} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (norm_singleExpSum_le_one v.1 u).trans_lt hε_gt1
    rw [hemp, uniformDeletedPermProb_empty]; positivity
  · push Not at hε_gt1
    by_cases hsmall : ε ^ 2 * (n : ℝ) ≤ 11
    · exact (uniformDeletedPermProb_le_one _).trans <|
        one_le_four_mul_exp_neg_eleven_eighths.trans <|
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    · push Not at hsmall
      have hεn_gt : 11 < ε * (n : ℝ) := by nlinarith
      have hn_gt11 : 11 < (n : ℝ) := by nlinarith
      have hn1_pos : (0 : ℝ) < (n - 1 : ℝ) := by linarith
      let B : ℝ := ε * (n : ℝ) - 1
      let s : ℝ := B / Real.sqrt 2
      have hB_ge : (10 / 11 : ℝ) * (ε * (n : ℝ)) ≤ B := by dsimp [B]; linarith
      have hs_nn : 0 ≤ s := div_nonneg (le_trans (by positivity) hB_ge) (Real.sqrt_nonneg 2)
      let S : deletedPermSubmodule n p → ℂ :=
        fun v ↦ ∑ k : Fin (n - 1), expChar p (u * v.1 ⟨k.1, by omega⟩)
      let E₁ : Set (deletedPermSubmodule n p) := {v | s ≤ (S v).re}
      let E₂ : Set (deletedPermSubmodule n p) := {v | s ≤ -(S v).re}
      let E₃ : Set (deletedPermSubmodule n p) := {v | s ≤ (S v).im}
      let E₄ : Set (deletedPermSubmodule n p) := {v | s ≤ -(S v).im}
      have hsub : {v : deletedPermSubmodule n p | ε ≤ ‖singleExpSum v.1 u‖} ⊆
          (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) := by
        intro v hv
        have hv_norm : ε ≤ ‖singleExpSum v.1 u‖ := hv
        rw [singleExpSum_eq_sum (by omega : 0 < n) v.1 u, norm_mul, norm_inv,
          Complex.norm_natCast, sum_fin_pred_add_last hn] at hv_norm
        have htri : ‖S v + expChar p (u * v.1 ⟨n - 1, by omega⟩)‖ ≤ ‖S v‖ + 1 :=
          (norm_add_le _ _).trans_eq (by rw [norm_expChar])
        have hB_le_S : B ≤ ‖S v‖ := by
          have := mul_le_mul_of_nonneg_left hv_norm hn_pos.le
          rw [mul_inv_cancel_left₀ hn_pos.ne'] at this; dsimp [B]; linarith
        have hsq : B ^ 2 ≤ (S v).re ^ 2 + (S v).im ^ 2 := by
          have h1 := pow_le_pow_left₀ (le_trans (by positivity) hB_ge) hB_le_S 2
          rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith [show (S v).re * (S v).re +
            (S v).im * (S v).im = (S v).re ^ 2 + (S v).im ^ 2 by ring]
        have hs_sq : s ^ 2 = B ^ 2 / 2 := by dsimp [s]; rw [div_pow, Real.sq_sqrt two_pos.le]
        by_contra hnot
        simp only [E₁, E₂, E₃, E₄, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        have hre : (S v).re ^ 2 < s ^ 2 := by
          have := abs_lt.mpr ⟨by linarith [hnot.1.2], hnot.1.1⟩; nlinarith [abs_nonneg (S v).re]
        have him : (S v).im ^ 2 < s ^ 2 := by
          have := abs_lt.mpr ⟨by linarith [hnot.2.2], hnot.2.1⟩; nlinarith [abs_nonneg (S v).im]
        linarith
      have horth_re : ∑ a : ZMod p, (expChar p (u * a)).re = 0 := by
        simpa [Complex.re_sum] using congrArg Complex.re (sum_expChar_mul_eq_zero hu)
      have horth_im : ∑ a : ZMod p, (expChar p (u * a)).im = 0 := by
        simpa [Complex.im_sum] using congrArg Complex.im (sum_expChar_mul_eq_zero hu)
      have hb_re : ∀ a : ZMod p, |(expChar p (u * a)).re| ≤ 1 :=
        fun a ↦ (Complex.abs_re_le_norm _).trans_eq (norm_expChar p _)
      have hb_im : ∀ a : ZMod p, |(expChar p (u * a)).im| ≤ 1 :=
        fun a ↦ (Complex.abs_im_le_norm _).trans_eq (norm_expChar p _)
      have htail_fn : ∀ (g : ZMod p → ℝ), (∑ a : ZMod p, g a = 0) → (∀ a : ZMod p, |g a| ≤ 1) →
          uniformDeletedPermProb n p
              {v : deletedPermSubmodule n p | s ≤ ∑ k : Fin (n - 1), g (v.1 ⟨k.1, by omega⟩)} ≤
            Real.exp (-s ^ 2 / (2 * (n - 1 : ℝ))) :=
        fun g hg0 hgb ↦ hoeffding_coord_tail hn g hg0 hgb hs_nn
      have hE₁ : uniformDeletedPermProb n p E₁ ≤ Real.exp (-s ^ 2 / (2 * (n - 1 : ℝ))) := by
        convert htail_fn (fun a ↦ (expChar p (u * a)).re) horth_re hb_re using 2
        ext v; simp [E₁, S, Complex.re_sum]
      have hE₂ : uniformDeletedPermProb n p E₂ ≤ Real.exp (-s ^ 2 / (2 * (n - 1 : ℝ))) := by
        convert htail_fn (fun a ↦ -(expChar p (u * a)).re)
          (by simp [Finset.sum_neg_distrib, horth_re])
          (fun a ↦ by simpa [abs_neg] using hb_re a) using 2
        ext v; simp [E₂, S, Complex.re_sum, Finset.sum_neg_distrib]
      have hE₃ : uniformDeletedPermProb n p E₃ ≤ Real.exp (-s ^ 2 / (2 * (n - 1 : ℝ))) := by
        convert htail_fn (fun a ↦ (expChar p (u * a)).im) horth_im hb_im using 2
        ext v; simp [E₃, S, Complex.im_sum]
      have hE₄ : uniformDeletedPermProb n p E₄ ≤ Real.exp (-s ^ 2 / (2 * (n - 1 : ℝ))) := by
        convert htail_fn (fun a ↦ -(expChar p (u * a)).im)
          (by simp [Finset.sum_neg_distrib, horth_im])
          (fun a ↦ by simpa [abs_neg] using hb_im a) using 2
        ext v; simp [E₄, S, Complex.im_sum, Finset.sum_neg_distrib]
      have hexp_cmp : -s ^ 2 / (2 * (n - 1 : ℝ)) ≤ -ε ^ 2 * (n : ℝ) / 8 := by
        have hs_sq : s ^ 2 = B ^ 2 / 2 := by dsimp [s]; rw [div_pow, Real.sq_sqrt two_pos.le]
        have hB_sq : (100 / 121 : ℝ) * ε ^ 2 * (n : ℝ) ^ 2 ≤ B ^ 2 :=
          (le_of_eq (by ring)).trans (pow_le_pow_left₀ (by positivity) hB_ge 2)
        have hdiv_ge : ε ^ 2 * (n : ℝ) / 8 ≤ s ^ 2 / (2 * (n - 1 : ℝ)) := by
          rw [le_div_iff₀ (by positivity), hs_sq]; nlinarith [sq_nonneg ε]
        linarith [show -s ^ 2 / (2 * (n - 1 : ℝ)) = -(s ^ 2 / (2 * (n - 1 : ℝ))) by ring,
          show -ε ^ 2 * (n : ℝ) / 8 = -(ε ^ 2 * (n : ℝ) / 8) by ring, neg_le_neg hdiv_ge]
      have hunion4 : uniformDeletedPermProb n p ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)) ≤
          4 * Real.exp (-s ^ 2 / (2 * (n - 1 : ℝ))) := by
        linarith [uniformDeletedPermProb_union_le E₁ E₂, uniformDeletedPermProb_union_le E₃ E₄,
          uniformDeletedPermProb_union_le (E₁ ∪ E₂) (E₃ ∪ E₄)]
      exact (uniformDeletedPermProb_mono hsub).trans <| hunion4.trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_cmp) (by norm_num)

/-- Union-bound concentration over all nonzero `u ∈ ℤ/pℤ` (`\label{lem:tail-bound}`, part 2):
`Pr_{v ∈ V₀}(∃ u ≠ 0, ‖λ_v(u)‖ ≥ ε) ≤ 4 p exp(-ε² n / 8)`. -/
theorem prob_max_norm_singleExpSum_ge_le {n p : ℕ} (hn : 1 ≤ n) [Fact p.Prime]
    {ε : ℝ} (hε : 2 / (n : ℝ) ≤ ε) :
    uniformDeletedPermProb n p
        {v | ∃ u ∈ nonzeroZModFinset p, ε ≤ ‖singleExpSum v.1 u‖} ≤
      4 * (p : ℝ) * Real.exp (-ε ^ 2 * (n : ℝ) / 8) := by
  let E : ZMod p → Set (deletedPermSubmodule n p) := fun u ↦ {v | ε ≤ ‖singleExpSum v.1 u‖}
  have hunion :
      {v : deletedPermSubmodule n p | ∃ u ∈ nonzeroZModFinset p, ε ≤ ‖singleExpSum v.1 u‖} =
        ⋃ u ∈ nonzeroZModFinset p, E u := by ext v; simp [E]
  have hsum_le : ∀ s : Finset (ZMod p),
      uniformDeletedPermProb n p (⋃ u ∈ s, E u) ≤ ∑ u ∈ s, uniformDeletedPermProb n p (E u) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        have hemp : (⋃ u ∈ (∅ : Finset (ZMod p)), E u) = ∅ := by simp
        rw [hemp, uniformDeletedPermProb_empty]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hins : (⋃ u ∈ insert a s, E u) = E a ∪ ⋃ u ∈ s, E u := by ext v; simp
        rw [hins]
        exact (uniformDeletedPermProb_union_le (E a) (⋃ u ∈ s, E u)).trans (add_le_add_right ih _)
  have hcard_le : ((nonzeroZModFinset p).card : ℝ) ≤ (p : ℝ) := by
    have hc : (nonzeroZModFinset p).card ≤ p := by
      rw [nonzeroZModFinset_def]; exact Finset.card_erase_le.trans_eq (by simp [ZMod.card])
    exact_mod_cast hc
  rw [hunion]
  have hbound_sum : ∑ u ∈ nonzeroZModFinset p, uniformDeletedPermProb n p (E u) ≤
      ((nonzeroZModFinset p).card : ℝ) * (4 * Real.exp (-ε ^ 2 * (n : ℝ) / 8)) := by
    calc ∑ u ∈ nonzeroZModFinset p, uniformDeletedPermProb n p (E u)
        ≤ ∑ _u ∈ nonzeroZModFinset p, 4 * Real.exp (-ε ^ 2 * (n : ℝ) / 8) :=
          Finset.sum_le_sum fun u hu ↦
            prob_norm_singleExpSum_ge_le hn hε (mem_nonzeroZModFinset_iff.mp hu)
      _ = ((nonzeroZModFinset p).card : ℝ) * (4 * Real.exp (-ε ^ 2 * (n : ℝ) / 8)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact (hsum_le _).trans <| hbound_sum.trans <|
    (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring)

end

end Papers.arxiv_2602_13582
