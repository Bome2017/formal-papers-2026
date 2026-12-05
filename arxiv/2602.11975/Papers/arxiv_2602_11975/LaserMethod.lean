module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.LaserEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Fixed-Marginal Laser Method on Tight Tensors

This module formalizes the probabilistic hashing and zeroing-out engine behind the fixed-marginal
Laser Method (Appendix C of Brand–Curticapean–Kaski–Li–Orzel–Seppelt–Wang, building on
Christandl–Vrana–Zuiddam Theorem 1.52):

1. `IsTightOn`, `coordWord`, `IsNonDiagRel`, `diffRank`, `one_le_diffRank_of_tight`.
2. `exists_zeroOut_subset_finite` & `exists_zeroOut_diag_of_tight_type` (Theorem C.3
   `thm:fixed-marginal-laser` and Remark C.4 `rem:fixed-marginal-implicit`).
3. `principalSubtensor` (Definition C.1 `def:principal-subtensor`), `blockSubtensor`,
   `principalSubtensor_isRestriction`, `blockZeroOut_isRestriction_principal`,
   `blockZeroOut_isRestriction`.
4. `exists_zeroOut_tight3_of_gibbs`: 3-mode specialization via Gibbs duality.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2602_11975

open scoped Matrix

public section

/-! ### Section 1: Tight supports and difference-vector rank -/

/-- A support `Φ ⊆ (Fin k → B)` is **tight** with respect to maps `α : Fin k → B → ℤ` if every
`α j` is injective and `∑ j, α j (x j) = 0` for all `x ∈ Φ`. -/
@[expose] def IsTightOn {k : ℕ} {B : Type*} (Φ : Finset (Fin k → B)) (α : Fin k → B → ℤ) : Prop :=
  (∀ j : Fin k, Function.Injective (α j)) ∧ ∀ x ∈ Φ, ∑ j : Fin k, α j (x j) = 0

/-- The coordinate word `j` of a word `u : Fin n → Φ`. -/
@[expose] def coordWord {k n : ℕ} {B : Type*} {Φ : Finset (Fin k → B)}
    (u : Fin n → Φ) (j : Fin k) : Fin n → B :=
  fun t => (u t).1 j

theorem coordWord_apply {k n : ℕ} {B : Type*} {Φ : Finset (Fin k → B)}
    (u : Fin n → Φ) (j : Fin k) (t : Fin n) : coordWord u j t = (u t).1 j := rfl

/-- A relation `R ⊆ Φ × Φ` belongs to `ℛ_Φ` if it is not contained in the diagonal `Δ_Φ` and
is contained in `R_i = {(x, y) | x_i = y_i}` for some mode `i : Fin k`. -/
@[expose] def IsNonDiagRel {k : ℕ} {B : Type*} (Φ : Finset (Fin k → B))
    (R : Finset (Φ × Φ)) : Prop :=
  (∃ p ∈ R, p.1 ≠ p.2) ∧ ∃ i : Fin k, ∀ p ∈ R, p.1.1 i = p.2.1 i

/-- The `ℚ`-rank `r_α(R)` of the matrix with rows `α(x) - α(y)` for `(x, y) ∈ R`. -/
@[expose] noncomputable def diffRank {k : ℕ} {B : Type*} {Φ : Finset (Fin k → B)}
    (α : Fin k → B → ℤ) (R : Finset (Φ × Φ)) : ℕ :=
  (Matrix.of fun (p : R) (j : Fin k) =>
    ((α j (p.1.1.1 j) - α j (p.1.2.1 j) : ℤ) : ℚ)).rank

lemma one_le_diffRank_of_tight {k : ℕ} {B : Type*} {Φ : Finset (Fin k → B)}
    {α : Fin k → B → ℤ} (hα : IsTightOn Φ α) {R : Finset (Φ × Φ)}
    (hR : ∃ p ∈ R, p.1 ≠ p.2) : 1 ≤ diffRank α R := by
  obtain ⟨p, hpR, hne⟩ := hR
  have hne_val : p.1.1 ≠ p.2.1 := fun h => hne (Subtype.ext h)
  have hex : ∃ j : Fin k, p.1.1 j ≠ p.2.1 j := by
    by_contra hall
    push Not at hall
    exact hne_val (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hdiff : ((α j (p.1.1 j) - α j (p.2.1 j) : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have hint : α j (p.1.1 j) = α j (p.2.1 j) := by
      have : α j (p.1.1 j) - α j (p.2.1 j) = 0 := by exact_mod_cast h0
      omega
    exact hj (hα.1 j hint)
  let M : Matrix R (Fin k) ℚ := Matrix.of fun q j' =>
    ((α j' (q.1.1.1 j') - α j' (q.1.2.1 j') : ℤ) : ℚ)
  have hrank_ne : M.rank ≠ 0 := by
    intro hr0
    have hlin0 : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0)
    have hv : M.mulVecLin (Pi.single j 1) = 0 := by rw [hlin0]; rfl
    have hval := congrFun hv ⟨p, hpR⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.zero_apply,
      Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      mul_one, Matrix.col_apply, M, Matrix.of_apply] at hval
    exact hdiff hval
  exact Nat.pos_of_ne_zero hrank_ne

private lemma rank_diffMatrix_eq_diffRank {k n : ℕ} {B : Type*} {Φ : Finset (Fin k → B)}
    [DecidableEq B] (α : Fin k → B → ℤ) (u v : Fin n → Φ) :
    let R : Finset (Φ × Φ) := Finset.univ.image fun t : Fin n => (u t, v t)
    ((Matrix.of fun (j : Fin k) (t : Fin n) =>
        α j ((u t).1 j) - α j ((v t).1 j)).map (Int.castRingHom ℚ)).rank = diffRank α R := by
  intro R
  let A : Matrix (Fin k) (Fin n) ℚ :=
    (Matrix.of fun (j : Fin k) (t : Fin n) =>
      α j ((u t).1 j) - α j ((v t).1 j)).map (Int.castRingHom ℚ)
  let M : Matrix R (Fin k) ℚ := Matrix.of fun (p : R) (j : Fin k) =>
    ((α j (p.1.1.1 j) - α j (p.1.2.1 j) : ℤ) : ℚ)
  change A.rank = M.rank
  rw [← Matrix.rank_transpose M, Matrix.rank_eq_finrank_span_cols A,
    Matrix.rank_eq_finrank_span_cols Mᵀ]
  have hrange : Set.range A.col = Set.range Mᵀ.col := by
    ext vec
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨(u t, v t), Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩, ?_⟩
      funext j
      rfl
    · rintro ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hp
      refine ⟨t, ?_⟩
      funext j
      simp only [A, M, Matrix.col_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
        Int.coe_castRingHom]
      have h1 : (u t, v t) = p := ht
      have hu : (u t).1 = p.1.1 := congrArg (fun q : Φ × Φ => q.1.1) h1
      have hv : (v t).1 = p.2.1 := congrArg (fun q : Φ × Φ => q.2.1) h1
      rw [hu, hv]
  rw [hrange]

/-! ### Section 2: Linear hashing and fixed-marginal zeroing-out -/

private def linHash {k n M : ℕ} {B : Type*} (α : Fin k → B → ℤ)
    (w : Fin n → ZMod M) (z : Fin (k - 1) → ZMod M) (j : Fin k) (y : Fin n → B) : ZMod M :=
  if hj : j.1 < k - 1 then
    z ⟨j.1, hj⟩ + ∑ t : Fin n, ((α j (y t) : ℤ) : ZMod M) * w t
  else
    (((k - 1 : ℕ) : ZMod M)⁻¹) *
      ((∑ i : Fin (k - 1), z i) - ∑ t : Fin n, ((α j (y t) : ℤ) : ZMod M) * w t)

private lemma linear_hash_sum_eq {k n M : ℕ} [Fact M.Prime] (hk : 3 ≤ k) (hMk : k < M)
    {B : Type*} {Φ : Finset (Fin k → B)} {α : Fin k → B → ℤ} (hα : IsTightOn Φ α)
    (w : Fin n → ZMod M) (z : Fin (k - 1) → ZMod M) (u : Fin n → Φ) :
    ∑ i : Fin (k - 1), linHash α w z ⟨i.1, by omega⟩ (coordWord u ⟨i.1, by omega⟩) =
      ((k - 1 : ℕ) : ZMod M) * linHash α w z ⟨k - 1, by omega⟩ (coordWord u ⟨k - 1, by omega⟩) := by
  have hc_ne : ((k - 1 : ℕ) : ZMod M) ≠ 0 := by
    intro h0
    have hdvd : M ∣ (k - 1) := (ZMod.natCast_eq_zero_iff (k - 1) M).mp h0
    have hle : M ≤ k - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hlhs : ∑ i : Fin (k - 1), linHash α w z ⟨i.1, by omega⟩ (coordWord u ⟨i.1, by omega⟩) =
      (∑ i : Fin (k - 1), z i) +
        ∑ t : Fin n,
          (∑ i : Fin (k - 1),
            ((α ⟨i.1, by omega⟩ ((u t).1 ⟨i.1, by omega⟩) : ℤ) : ZMod M)) * w t := by
    have hterm : ∀ i : Fin (k - 1),
        linHash α w z ⟨i.1, by omega⟩ (coordWord u ⟨i.1, by omega⟩) =
          z i + ∑ t : Fin n, ((α ⟨i.1, by omega⟩ ((u t).1 ⟨i.1, by omega⟩) : ℤ) : ZMod M) * w t :=
      fun i => by simp [linHash, coordWord]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
  have htight_t : ∀ t : Fin n,
      ∑ i : Fin (k - 1), ((α ⟨i.1, by omega⟩ ((u t).1 ⟨i.1, by omega⟩) : ℤ) : ZMod M) =
        -((α ⟨k - 1, by omega⟩ ((u t).1 ⟨k - 1, by omega⟩) : ℤ) : ZMod M) := fun t => by
    have hsum0 : ∑ j : Fin k, α j ((u t).1 j) = 0 := hα.2 (u t).1 (u t).2
    have hsplit : ∑ j : Fin k, α j ((u t).1 j) =
        (∑ i : Fin (k - 1), α ⟨i.1, by omega⟩ ((u t).1 ⟨i.1, by omega⟩)) +
          α ⟨k - 1, by omega⟩ ((u t).1 ⟨k - 1, by omega⟩) := by
      let fEmb : Fin (k - 1) ↪ Fin k :=
        ⟨fun i => ⟨i.1, by omega⟩, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
      have hsub : (Finset.univ : Finset (Fin k)) =
          insert ⟨k - 1, by omega⟩ (Finset.univ.map fEmb) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, fEmb, true_and, true_iff]
        by_cases hj : j.1 < k - 1
        · exact Or.inr ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
        · have hj_lt : j.1 < k := j.isLt
          exact Or.inl (Fin.ext (by dsimp only; omega))
      have hnotmem : (⟨k - 1, by omega⟩ : Fin k) ∉ Finset.univ.map fEmb := by
        simp only [Finset.mem_map, Finset.mem_univ, fEmb, true_and, not_exists]
        intro i hi
        have hi_lt : i.1 < k - 1 := i.isLt
        have hi_eq : i.1 = k - 1 := congrArg Fin.val hi
        omega
      rw [hsub, Finset.sum_insert hnotmem, Finset.sum_map, add_comm]
      rfl
    have hcast : (∑ i : Fin (k - 1), ((α ⟨i.1, by omega⟩ ((u t).1 ⟨i.1, by omega⟩) : ℤ) : ZMod M)) +
        ((α ⟨k - 1, by omega⟩ ((u t).1 ⟨k - 1, by omega⟩) : ℤ) : ZMod M) = 0 := by
      rw [← Int.cast_sum, ← Int.cast_add, ← hsplit, hsum0, Int.cast_zero]
    exact eq_neg_of_add_eq_zero_left hcast
  rw [hlhs]
  simp_rw [htight_t, neg_mul, Finset.sum_neg_distrib]
  have hrhs : ((k - 1 : ℕ) : ZMod M) *
      linHash α w z ⟨k - 1, by omega⟩ (coordWord u ⟨k - 1, by omega⟩) =
      (∑ i : Fin (k - 1), z i) -
        ∑ t : Fin n, ((α ⟨k - 1, by omega⟩ ((u t).1 ⟨k - 1, by omega⟩) : ℤ) : ZMod M) * w t := by
    simp only [linHash, lt_irrefl, ↓reduceDIte, coordWord]
    rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  rw [hrhs, sub_eq_add_neg]

private lemma card_good_z_for_fixed_w {k n M : ℕ} [Fact M.Prime] (hk : 3 ≤ k) (hMk : k < M)
    {B : Type*} {Φ : Finset (Fin k → B)} {α : Fin k → B → ℤ} (hα : IsTightOn Φ α)
    (S : Finset (ZMod M)) (w : Fin n → ZMod M) (u : Fin n → Φ) :
    (Finset.univ.filter fun z : Fin (k - 1) → ZMod M =>
      ∃ s ∈ S, ∀ j : Fin k, linHash α w z j (coordWord u j) = s).card = S.card := by
  classical
  have hc_ne : ((k - 1 : ℕ) : ZMod M) ≠ 0 := by
    intro h0
    have hdvd : M ∣ (k - 1) := (ZMod.natCast_eq_zero_iff (k - 1) M).mp h0
    have hle : M ≤ k - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  refine Finset.card_bij
    (fun z _ => z ⟨0, by omega⟩ + ∑ t : Fin n,
      ((α ⟨0, by omega⟩ ((u t).1 ⟨0, by omega⟩) : ℤ) : ZMod M) * w t)
    ?_ ?_ ?_
  · intro z hz
    obtain ⟨s, hsS, hs⟩ := (Finset.mem_filter.mp hz).2
    have h0 := hs ⟨0, by omega⟩
    simp only [linHash, coordWord, show (0 : ℕ) < k - 1 by omega, ↓reduceDIte] at h0
    rwa [h0]
  · intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨s₁, _, hs₁⟩ := (Finset.mem_filter.mp hz₁).2
    obtain ⟨s₂, _, hs₂⟩ := (Finset.mem_filter.mp hz₂).2
    have h0₁ := hs₁ ⟨0, by omega⟩
    have h0₂ := hs₂ ⟨0, by omega⟩
    simp only [linHash, coordWord, show (0 : ℕ) < k - 1 by omega, ↓reduceDIte] at h0₁ h0₂
    have hs_eq : s₁ = s₂ := by rw [← h0₁, ← h0₂, heq]
    funext i
    have hi₁ := hs₁ ⟨i.1, by omega⟩
    have hi₂ := hs₂ ⟨i.1, by omega⟩
    simp only [linHash, coordWord, i.2, ↓reduceDIte] at hi₁ hi₂
    have : z₁ i + ∑ t : Fin n, ((α ⟨i.1, by omega⟩ ((u t).1 ⟨i.1, by omega⟩) : ℤ) : ZMod M) * w t =
        z₂ i + ∑ t : Fin n, ((α ⟨i.1, by omega⟩ ((u t).1 ⟨i.1, by omega⟩) : ℤ) : ZMod M) * w t := by
      rw [hi₁, hi₂, hs_eq]
    exact add_right_cancel this
  · intro s hsS
    let z : Fin (k - 1) → ZMod M := fun i =>
      s - ∑ t : Fin n, ((α ⟨i.1, by omega⟩ ((u t).1 ⟨i.1, by omega⟩) : ℤ) : ZMod M) * w t
    refine ⟨z, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨s, hsS, fun j => ?_⟩
      by_cases hj : j.1 < k - 1
      · simp only [linHash, hj, ↓reduceDIte, z, coordWord, sub_add_cancel]
      · have hj_lt : j.1 < k := j.isLt
        have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq]
        have hlin := linear_hash_sum_eq hk hMk hα w z u
        have hlhs : ∑ i : Fin (k - 1),
            linHash α w z ⟨i.1, by omega⟩ (coordWord u ⟨i.1, by omega⟩) =
            ((k - 1 : ℕ) : ZMod M) * s := by
          have : ∀ i : Fin (k - 1),
              linHash α w z ⟨i.1, by omega⟩ (coordWord u ⟨i.1, by omega⟩) = s := fun i => by
            simp only [linHash, i.2, ↓reduceDIte, z, coordWord, sub_add_cancel]
          simp [this]
        rw [hlhs] at hlin
        exact mul_left_cancel₀ hc_ne hlin.symm
    · simp only [z, sub_add_cancel]

/-- **Core Fixed-Marginal Tight Hashing Theorem** (quantitative finite-`n` form of
Christandl–Vrana–Zuiddam Theorem 1.52 / Theorem C.3). -/
theorem exists_zeroOut_subset_finite {k n M : ℕ} [Fact M.Prime] (hk : 3 ≤ k) (hn : 0 < n)
    {B : Type*} [DecidableEq B]
    {Φ : Finset (Fin k → B)} {α : Fin k → B → ℤ} (hα : IsTightOn Φ α)
    (c₀ : Φ → ℕ) (hc₀ : ∑ x : Φ, c₀ x = n)
    {rate : ℝ}
    (hrate : ∀ (R : Finset (Φ × Φ)), IsNonDiagRel Φ R →
      ∀ Q : Φ × Φ → ℝ, IsProbDist Q → (∀ p ∉ R, Q p = 0) →
        (∀ j : Fin k, ∀ b : B,
          (∑ p : Φ × Φ with p.1.1 j = b, Q p) =
            ((∑ x : Φ with x.1 j = b, c₀ x : ℕ) : ℝ) / (n : ℝ)) →
        (∀ j : Fin k, ∀ b : B,
          (∑ p : Φ × Φ with p.2.1 j = b, Q p) =
            ((∑ x : Φ with x.1 j = b, c₀ x : ℕ) : ℝ) / (n : ℝ)) →
        (shannonEntropy Q - shannonEntropy (fun x : Φ => (c₀ x : ℝ) / (n : ℝ))) /
          (diffRank α R : ℝ) ≤ rate)
    {Bα : ℕ} (hBα : ∀ (j : Fin k) (x : Φ), |α j (x.1 j)| ≤ (Bα : ℤ))
    (hMk : k < M) (hMΔ : k.factorial * (2 * Bα) ^ k < M)
    (hM_thresh : 2 * ((n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) * (2 : ℝ) ^ ((n : ℝ) * rate) ≤ (M : ℝ))
    {S : Finset (ZMod M)} (hS : IsKBehrend k S) :
    ∃ U : Finset (Fin n → Φ),
      U ⊆ typeClass n c₀ ∧
      (∀ j : Fin k, Set.InjOn (fun u => coordWord u j) (U : Set (Fin n → Φ))) ∧
      (∀ v : Fin n → Φ,
        (∀ j : Fin k, coordWord v j ∈ U.image (fun u => coordWord u j)) → v ∈ U) ∧
      ((typeClass n c₀).card : ℝ) * (S.card : ℝ) / (2 * (M : ℝ) ^ (k - 1)) ≤ (U.card : ℝ) := by
  classical
  let c : ℕ := k - 1
  have hc_ne : ((k - 1 : ℕ) : ZMod M) ≠ 0 := by
    intro h0
    have hdvd : M ∣ (k - 1) := (ZMod.natCast_eq_zero_iff (k - 1) M).mp h0
    have hle : M ≤ k - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  let c_marg : Fin k → B → ℕ := fun j b => ∑ x : Φ with x.1 j = b, c₀ x
  let P₀ : Φ → ℝ := fun x => (c₀ x : ℝ) / (n : ℝ)
  let U₀ : Finset (Fin n → Φ) := typeClass n c₀
  let Ω_marg : Finset (Fin n → Φ) :=
    Finset.univ.filter fun v : Fin n → Φ => ∀ j : Fin k, empCount (coordWord v j) = c_marg j
  have hU₀_sub : U₀ ⊆ Ω_marg := by
    intro u hu
    have hcu : empCount u = c₀ := mem_typeClass.mp hu
    simp only [Ω_marg, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    funext b
    simp only [empCount_eq_card_filter, coordWord, c_marg]
    calc (Finset.univ.filter fun t : Fin n => (u t).1 j = b).card
        = ∑ x : Φ with x.1 j = b, (Finset.univ.filter fun t : Fin n => u t = x).card := by
          rw [Finset.card_eq_sum_ones,
            ← Finset.sum_fiberwise_of_maps_to (g := u) (fun t _ => Finset.mem_univ (u t))
              (fun _ => 1)]
          have h1 : ∀ x : Φ,
              (∑ t ∈ (Finset.univ.filter fun t : Fin n => (u t).1 j = b).filter
                  (fun t => u t = x), (1 : ℕ)) =
                if x.1 j = b then (Finset.univ.filter fun t : Fin n => u t = x).card else 0 := by
            intro x
            by_cases hx : x.1 j = b
            · simp only [hx, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
              intro h; rw [h]; exact hx
            · simp only [hx, ↓reduceIte]
              refine Finset.sum_eq_zero fun t ht => ?_
              simp only [Finset.mem_filter] at ht
              rw [ht.2] at ht
              exact absurd ht.1.2 hx
          simp_rw [h1]
          rw [← Finset.sum_filter]
      _ = ∑ x : Φ with x.1 j = b, c₀ x :=
          Finset.sum_congr rfl fun x _ => congrFun hcu x
  let E : (Fin n → ZMod M) → (Fin c → ZMod M) → (Fin n → Φ) → Prop :=
    fun w z u => ∃ s ∈ S, ∀ j : Fin k, linHash α w z j (coordWord u j) = s
  let Bad : Finset ((Fin n → Φ) × (Fin n → Φ)) :=
    (U₀ ×ˢ Ω_marg).filter fun p => p.2 ≠ p.1 ∧ ∃ i : Fin k, coordWord p.2 i = coordWord p.1 i
  -- Step 1: Exact count of `(w, z)` satisfying `E w z u`
  have hcount_E : ∀ u : Fin n → Φ,
      (Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) => E wz.1 wz.2 u).card =
        M ^ n * S.card := fun u => by
    have hsum : (Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
          E wz.1 wz.2 u).card =
        ∑ w : Fin n → ZMod M, (Finset.univ.filter fun z : Fin c → ZMod M => E w z u).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    rw [hsum]
    have hinner : ∀ w : Fin n → ZMod M,
        (Finset.univ.filter fun z : Fin c → ZMod M => E w z u).card = S.card := fun w =>
      card_good_z_for_fixed_w hk hMk hα S w u
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      smul_eq_mul]
  -- Step 2: Upper bound on `(w, z)` satisfying `E w z u ∧ E w z v` for `(u, v) ∈ Bad`
  have hcount_coll : ∀ p ∈ Bad,
      (Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
          E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card ≤
        M ^ (n - diffRank α (Finset.univ.image fun t : Fin n => (p.1 t, p.2 t))) * S.card := by
    intro ⟨u, v⟩ hp
    obtain ⟨_, hne, i₀, hi₀⟩ := Finset.mem_filter.mp hp
    let Auv : Matrix (Fin k) (Fin n) ℤ := Matrix.of fun j t =>
      α j ((u t).1 j) - α j ((v t).1 j)
    have hAuv_bd : ∀ j t, |Auv j t| ≤ ((2 * Bα : ℕ) : ℤ) := fun j t => by
      dsimp only [Auv]
      calc |α j ((u t).1 j) - α j ((v t).1 j)|
          ≤ |α j ((u t).1 j)| + |α j ((v t).1 j)| := abs_sub _ _
        _ ≤ (Bα : ℤ) + (Bα : ℤ) := add_le_add (hBα j (u t)) (hBα j (v t))
        _ = ((2 * Bα : ℕ) : ℤ) := by push_cast; ring
    have hker : ∀ w : Fin n → ZMod M, ∀ z : Fin c → ZMod M,
        E w z u → E w z v → Auv.map (Int.castRingHom (ZMod M)) *ᵥ w = 0 := by
      intro w z ⟨su, _, hsu⟩ ⟨sv, _, hsv⟩
      have hseq : su = sv := by rw [← hsu i₀, ← hsv i₀, hi₀]
      funext j
      have hjeq : linHash α w z j (coordWord u j) = linHash α w z j (coordWord v j) := by
        rw [hsu j, hsv j, hseq]
      simp only [Auv, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Int.coe_castRingHom, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
      apply sub_eq_zero.mpr
      by_cases hj : j.1 < k - 1
      · simp only [linHash, hj, ↓reduceDIte, coordWord] at hjeq
        exact add_left_cancel hjeq
      · simp only [linHash, hj, ↓reduceDIte, coordWord] at hjeq
        have h1 := mul_left_cancel₀ (inv_ne_zero hc_ne) hjeq
        exact neg_inj.mp (add_left_cancel (by simpa only [sub_eq_add_neg] using h1))
    let K : Finset (Fin n → ZMod M) := Finset.univ.filter fun w =>
      Auv.map (Int.castRingHom (ZMod M)) *ᵥ w = 0
    have hcard_prod : (Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
          E wz.1 wz.2 u ∧ E wz.1 wz.2 v).card ≤ K.card * S.card := by
      calc (Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
              E wz.1 wz.2 u ∧ E wz.1 wz.2 v).card
          = ∑ w : Fin n → ZMod M,
              (Finset.univ.filter fun z : Fin c → ZMod M => E w z u ∧ E w z v).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
        _ ≤ ∑ w ∈ K, (Finset.univ.filter fun z : Fin c → ZMod M => E w z u).card := by
            rw [← Finset.sum_subset (Finset.subset_univ K)]
            · refine Finset.sum_le_sum fun w _ => Finset.card_le_card fun z hz => ?_
              simp only [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, hz.2.1⟩
            · intro w _ hwK
              refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ hboth => ?_)
              exact hwK (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hker w z hboth.1 hboth.2⟩)
        _ = K.card * S.card := by
            have hinner : ∀ w ∈ K,
                (Finset.univ.filter fun z : Fin c → ZMod M => E w z u).card = S.card := fun w _ =>
              card_good_z_for_fixed_w hk hMk hα S w u
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hK_bd : K.card ≤ M ^ (n - diffRank α (Finset.univ.image fun t : Fin n => (u t, v t))) := by
      have h1 := card_kernel_zmod_le Auv hAuv_bd hMΔ
      rwa [rank_diffMatrix_eq_diffRank α u v] at h1
    exact hcard_prod.trans (Nat.mul_le_mul_right S.card hK_bd)
  -- Step 3: Sum collisions over all pair types `c_pair : Φ × Φ → ℕ`
  let pairWord : (Fin n → Φ) × (Fin n → Φ) → (Fin n → Φ × Φ) := fun p t => (p.1 t, p.2 t)
  let pairCount : (Fin n → Φ) × (Fin n → Φ) → (Φ × Φ → ℕ) := fun p => empCount (pairWord p)
  let pairTypes : Finset (Φ × Φ → ℕ) := Bad.image pairCount
  have hpairTypes_card : (pairTypes.card : ℝ) ≤ (n + 1 : ℝ) ^ (Φ.card ^ 2) := by
    have hsub : pairTypes ⊆ Fintype.piFinset fun _ : Φ × Φ => Finset.range (n + 1) := by
      intro cp hcp
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hcp
      rw [Fintype.mem_piFinset]
      intro q
      rw [Finset.mem_range]
      have hle : pairCount p q ≤ n :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
      omega
    have hnat : pairTypes.card ≤ (n + 1) ^ (Φ.card ^ 2) := by
      calc pairTypes.card
          ≤ (Fintype.piFinset fun _ : Φ × Φ => Finset.range (n + 1)).card :=
            Finset.card_le_card hsub
        _ = (n + 1) ^ Fintype.card (Φ × Φ) := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]
        _ = (n + 1) ^ (Φ.card ^ 2) := by
            rw [Fintype.card_prod, Fintype.card_coe, sq]
    exact_mod_cast hnat
  have hM_nat_pos : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hcoll_sum : (∑ p ∈ Bad,
      ((Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
          E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card : ℝ)) ≤
      (1 / 2) * (U₀.card : ℝ) * (M : ℝ) ^ n * (S.card : ℝ) := by
    have hgroup : ∑ p ∈ Bad,
        ((Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
            E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card : ℝ) =
        ∑ cp ∈ pairTypes, ∑ p ∈ Bad.filter (fun p => pairCount p = cp),
          ((Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
              E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to (g := pairCount)
        (fun p hp => Finset.mem_image_of_mem pairCount hp) _).symm
    rw [hgroup]
    have hper_type : ∀ cp ∈ pairTypes,
        ∑ p ∈ Bad.filter (fun p => pairCount p = cp),
          ((Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
              E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card : ℝ) ≤
        ((2 : ℝ) ^ ((n : ℝ) * shannonEntropy P₀) /
          (2 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card))) * (M : ℝ) ^ n * (S.card : ℝ) := by
      intro cp hcp
      obtain ⟨p₀, hp₀_bad, rfl⟩ := Finset.mem_image.mp hcp
      let R : Finset (Φ × Φ) := Finset.univ.filter fun q => 0 < pairCount p₀ q
      have hR_eq : ∀ p ∈ Bad.filter (fun p => pairCount p = pairCount p₀),
          (Finset.univ.image fun t : Fin n => (p.1 t, p.2 t)) = R := fun p hp => by
        have heq := (Finset.mem_filter.mp hp).2
        ext q
        simp only [R, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        rw [← heq]
        simp only [pairCount, empCount_eq_card_filter, pairWord, Finset.card_pos,
          Finset.filter_nonempty_iff,
          Finset.mem_univ, true_and]
      have hR_nondiag : IsNonDiagRel Φ R := by
        obtain ⟨_, hne, i₀, hi₀⟩ := Finset.mem_filter.mp hp₀_bad
        have hne_t : ∃ t : Fin n, p₀.1 t ≠ p₀.2 t := by
          by_contra hall; push Not at hall; exact hne (funext fun t => (hall t).symm)
        obtain ⟨t₀, ht₀⟩ := hne_t
        refine ⟨⟨(p₀.1 t₀, p₀.2 t₀), ?_, ht₀⟩, i₀, ?_⟩
        · rw [← hR_eq p₀ (Finset.mem_filter.mpr ⟨hp₀_bad, rfl⟩)]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ t₀)
        · intro q hq
          rw [← hR_eq p₀ (Finset.mem_filter.mpr ⟨hp₀_bad, rfl⟩)] at hq
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
          exact (congrFun hi₀ t).symm
      let r : ℕ := diffRank α R
      have hr_ge1 : 1 ≤ r := one_le_diffRank_of_tight hα hR_nondiag.1
      have hcp_sum : ∑ q : Φ × Φ, pairCount p₀ q = n := sum_empCount (pairWord p₀)
      let Q : Φ × Φ → ℝ := fun q => (pairCount p₀ q : ℝ) / (n : ℝ)
      have hQ_prob : IsProbDist Q := ⟨fun _ => by dsimp only [Q]; positivity, by
        dsimp only [Q]; rw [← Finset.sum_div]
        have : (∑ q : Φ × Φ, (pairCount p₀ q : ℝ)) = (n : ℝ) := by exact_mod_cast hcp_sum
        rw [this, div_self (by positivity)]⟩
      have hQ_supp : ∀ q ∉ R, Q q = 0 := fun q hq => by
        have h0 : pairCount p₀ q = 0 := by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_zero] at hq
          exact hq
        simp [Q, h0]
      have hQ_marg : ∀ (side : Bool) (j : Fin k) (b : B),
          (∑ q : Φ × Φ with (if side then q.2.1 j else q.1.1 j) = b, Q q) =
            ((c_marg j b : ℕ) : ℝ) / (n : ℝ) := fun side j b => by
        obtain ⟨hmem_prod, _, _, _⟩ := Finset.mem_filter.mp hp₀_bad
        have h1_mem : p₀.1 ∈ Ω_marg := hU₀_sub (Finset.mem_product.mp hmem_prod).1
        have h2_mem : p₀.2 ∈ Ω_marg := (Finset.mem_product.mp hmem_prod).2
        have hm : empCount (coordWord (if side then p₀.2 else p₀.1) j) b = c_marg j b := by
          cases side
          · exact congrFun ((Finset.mem_filter.mp h1_mem).2 j) b
          · exact congrFun ((Finset.mem_filter.mp h2_mem).2 j) b
        dsimp only [Q]
        rw [← Finset.sum_div]
        congr 1
        have hnat : (∑ q : Φ × Φ with (if side then q.2.1 j else q.1.1 j) = b, pairCount p₀ q) =
            empCount (coordWord (if side then p₀.2 else p₀.1) j) b := by
          simp only [pairCount, empCount_eq_card_filter, pairWord, coordWord]
          calc (∑ q : Φ × Φ with (if side then q.2.1 j else q.1.1 j) = b,
                  (Finset.univ.filter fun t : Fin n => (p₀.1 t, p₀.2 t) = q).card)
              = ∑ q : Φ × Φ,
                  (Finset.univ.filter fun t : Fin n =>
                    (if side then (p₀.2 t).1 j else (p₀.1 t).1 j) = b ∧
                      (p₀.1 t, p₀.2 t) = q).card := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun q _ => ?_
                by_cases hq : (if side then q.2.1 j else q.1.1 j) = b
                · simp only [hq, ↓reduceIte]
                  congr 1; ext t
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨fun heq => ⟨?_, heq⟩, fun h => h.2⟩
                  have h1 : p₀.1 t = q.1 := congrArg Prod.fst heq
                  have h2 : p₀.2 t = q.2 := congrArg Prod.snd heq
                  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
                  · rw [h1]; exact hq
                  · rw [h2]; exact hq
                · simp only [hq, ↓reduceIte]
                  symm
                  refine Finset.card_eq_zero.mpr
                    (Finset.filter_eq_empty_iff.mpr fun t _ ⟨ht1, ht2⟩ => ?_)
                  have h1 : p₀.1 t = q.1 := congrArg Prod.fst ht2
                  have h2 : p₀.2 t = q.2 := congrArg Prod.snd ht2
                  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ht1
                  · rw [h1] at ht1; exact hq ht1
                  · rw [h2] at ht1; exact hq ht1
            _ = (Finset.univ.filter fun t : Fin n =>
                  (if side then (p₀.2 t).1 j else (p₀.1 t).1 j) = b).card := by
                simp only [Finset.card_eq_sum_ones]
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => (p₀.1 t, p₀.2 t))
                  (fun t _ => Finset.mem_univ _) (fun _ => 1)]
                refine Finset.sum_congr rfl fun q _ => ?_
                congr 1; ext t; simp
            _ = (Finset.univ.filter fun t : Fin n =>
                  ((if side then p₀.2 else p₀.1) t).1 j = b).card := by
                cases side <;> simp
        rw [← hm, ← hnat]
        push_cast; rfl
      have hrate_bd := hrate R hR_nondiag Q hQ_prob hQ_supp (hQ_marg false) (hQ_marg true)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hHQ_le : shannonEntropy Q - shannonEntropy P₀ ≤ (r : ℝ) * rate := by
        have h1 := (div_le_iff₀ hr_pos).mp hrate_bd
        dsimp only [P₀]; linarith
      have hcard_fiber : ((Bad.filter fun p => pairCount p = pairCount p₀).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Q) := by
        have hnat : (Bad.filter fun p => pairCount p = pairCount p₀).card ≤
            (typeClass n (pairCount p₀)).card := by
          refine Finset.card_le_card_of_injOn pairWord ?_ ?_
          · intro p hp
            exact mem_typeClass.mpr (Finset.mem_filter.mp hp).2
          · intro p₁ _ p₂ _ heq
            exact Prod.ext (funext fun t => congrArg Prod.fst (congrFun heq t))
              (funext fun t => congrArg Prod.snd (congrFun heq t))
        calc ((Bad.filter fun p => pairCount p = pairCount p₀).card : ℝ)
            ≤ ((typeClass n (pairCount p₀)).card : ℝ) := by exact_mod_cast hnat
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Q) :=
              card_typeClass_le_two_pow_entropy hn hcp_sum
      have hr_le_n : r ≤ n := by
        let A₀ : Matrix (Fin k) (Fin n) ℤ := Matrix.of fun j t =>
          α j ((p₀.1 t).1 j) - α j ((p₀.2 t).1 j)
        have hr_eq : (A₀.map (Int.castRingHom ℚ)).rank = r := by
          have := rank_diffMatrix_eq_diffRank α p₀.1 p₀.2
          rwa [hR_eq p₀ (Finset.mem_filter.mpr ⟨hp₀_bad, rfl⟩)] at this
        rw [← hr_eq]
        simpa using Matrix.rank_le_card_width (A₀.map (Int.castRingHom ℚ))
      have hpow_div : ((M ^ (n - r) : ℕ) : ℝ) = (M : ℝ) ^ n / (M : ℝ) ^ r := by
        push_cast
        rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hr_le_n]
      have hratio_le : ((2 : ℝ) ^ ((n : ℝ) * rate) / (M : ℝ)) ^ r ≤
          1 / (2 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) := by
        have hbase : (2 : ℝ) ^ ((n : ℝ) * rate) / (M : ℝ) ≤
            1 / (2 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) := by
          rw [div_le_div_iff₀ hM_pos (by positivity)]
          linarith [hM_thresh]
        have hle1 : (2 : ℝ) ^ ((n : ℝ) * rate) / (M : ℝ) ≤ 1 := by
          refine hbase.trans ?_
          rw [div_le_one (by positivity)]
          have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card) :=
            one_le_pow₀ (by linarith)
          linarith
        calc ((2 : ℝ) ^ ((n : ℝ) * rate) / (M : ℝ)) ^ r
            ≤ ((2 : ℝ) ^ ((n : ℝ) * rate) / (M : ℝ)) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) hle1 hr_ge1
          _ = (2 : ℝ) ^ ((n : ℝ) * rate) / (M : ℝ) := pow_one _
          _ ≤ 1 / (2 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) := hbase
      calc ∑ p ∈ Bad.filter (fun p => pairCount p = pairCount p₀),
            ((Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
                E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card : ℝ)
          ≤ ∑ _p ∈ Bad.filter (fun p => pairCount p = pairCount p₀),
              (((M ^ (n - r) : ℕ) : ℝ) * (S.card : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_bad := (Finset.mem_filter.mp hp).1
            have h1 := hcount_coll p hp_bad
            rw [hR_eq p hp] at h1
            exact_mod_cast h1
        _ = ((Bad.filter fun p => pairCount p = pairCount p₀).card : ℝ) *
              (((M ^ (n - r) : ℕ) : ℝ) * (S.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Q) *
              (((M : ℝ) ^ n / (M : ℝ) ^ r) * (S.card : ℝ)) := by
            rw [hpow_div]
            exact mul_le_mul_of_nonneg_right hcard_fiber (by positivity)
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P₀ + (n : ℝ) * ((r : ℝ) * rate)) *
              (((M : ℝ) ^ n / (M : ℝ) ^ r) * (S.card : ℝ)) := by
            have hexp : (n : ℝ) * shannonEntropy Q ≤
                (n : ℝ) * shannonEntropy P₀ + (n : ℝ) * ((r : ℝ) * rate) := by nlinarith
            have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
            exact mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P₀) *
              (((2 : ℝ) ^ ((n : ℝ) * rate) / (M : ℝ)) ^ r) * (M : ℝ) ^ n * (S.card : ℝ) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), div_pow,
              ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have : (n : ℝ) * rate * (r : ℝ) = (n : ℝ) * ((r : ℝ) * rate) := by ring
            rw [this]; ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P₀) *
              (1 / (2 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card))) * (M : ℝ) ^ n * (S.card : ℝ) := by
            gcongr
        _ = ((2 : ℝ) ^ ((n : ℝ) * shannonEntropy P₀) /
              (2 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card))) * (M : ℝ) ^ n * (S.card : ℝ) := by
            ring
    have hU₀_ge := card_typeClass_ge_poly_inv_mul_two_pow_entropy hn hc₀
    rw [Fintype.card_coe] at hU₀_ge
    calc ∑ cp ∈ pairTypes, ∑ p ∈ Bad.filter (fun p => pairCount p = cp),
          ((Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
              E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card : ℝ)
        ≤ ∑ _cp ∈ pairTypes,
            (((2 : ℝ) ^ ((n : ℝ) * shannonEntropy P₀) /
              (2 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card))) * (M : ℝ) ^ n * (S.card : ℝ)) :=
          Finset.sum_le_sum hper_type
      _ = (pairTypes.card : ℝ) *
            (((2 : ℝ) ^ ((n : ℝ) * shannonEntropy P₀) /
              (2 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card))) * (M : ℝ) ^ n * (S.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n + 1 : ℝ) ^ (Φ.card ^ 2) *
            (((2 : ℝ) ^ ((n : ℝ) * shannonEntropy P₀) /
              (2 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card))) * (M : ℝ) ^ n * (S.card : ℝ)) := by
          gcongr
      _ = (1 / 2) * ((2 : ℝ) ^ ((n : ℝ) * shannonEntropy P₀) / ((n + 1 : ℝ) ^ Φ.card)) *
            (M : ℝ) ^ n * (S.card : ℝ) := by
          rw [pow_add]
          have hpos : (n + 1 : ℝ) ^ (Φ.card ^ 2) ≠ 0 := by positivity
          field_simp [hpos]
      _ ≤ (1 / 2) * (U₀.card : ℝ) * (M : ℝ) ^ n * (S.card : ℝ) := by
          gcongr
  -- Step 4: Probabilistic deletion & averaging over `(w, z)`
  let U_good : (Fin n → ZMod M) → (Fin c → ZMod M) → Finset (Fin n → Φ) := fun w z =>
    U₀.filter fun u =>
      E w z u ∧ ∀ v ∈ Ω_marg, v ≠ u → (∃ i : Fin k, coordWord v i = coordWord u i) → ¬ E w z v
  have hpoint : ∀ (w : Fin n → ZMod M) (z : Fin c → ZMod M),
      ((U_good w z).card : ℝ) ≥
        ((U₀.filter fun u => E w z u).card : ℝ) -
          ((Bad.filter fun p => E w z p.1 ∧ E w z p.2).card : ℝ) := fun w z => by
    have hnat : (U₀.filter fun u => E w z u).card ≤
        (U_good w z).card + (Bad.filter fun p => E w z p.1 ∧ E w z p.2).card := by
      have hsplit : (U₀.filter fun u => E w z u).card =
          (U_good w z).card +
            ((U₀.filter fun u => E w z u).filter fun u =>
              ∃ v ∈ Ω_marg, v ≠ u ∧ (∃ i : Fin k, coordWord v i = coordWord u i) ∧
                E w z v).card := by
        have hdisj : Disjoint (U_good w z)
            ((U₀.filter fun u => E w z u).filter fun u =>
              ∃ v ∈ Ω_marg, v ≠ u ∧ (∃ i : Fin k, coordWord v i = coordWord u i) ∧
                E w z v) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have h1 := (Finset.mem_filter.mp hu1).2.2
          obtain ⟨v, hv1, hv2, hv3, hv4⟩ := (Finset.mem_filter.mp hu2).2
          exact h1 v hv1 hv2 hv3 hv4
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext u
        simp only [U_good, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨huU, hEu⟩
          by_cases hbad : ∃ v ∈ Ω_marg, v ≠ u ∧
              (∃ i : Fin k, coordWord v i = coordWord u i) ∧ E w z v
          · exact Or.inr ⟨⟨huU, hEu⟩, hbad⟩
          · push Not at hbad; exact Or.inl ⟨huU, hEu, hbad⟩
        · rintro (⟨huU, hEu, _⟩ | ⟨⟨huU, hEu⟩, _⟩) <;> exact ⟨huU, hEu⟩
      rw [hsplit]
      refine Nat.add_le_add_left ?_ _
      have hsub : ((U₀.filter fun u => E w z u).filter fun u =>
            ∃ v ∈ Ω_marg, v ≠ u ∧ (∃ i : Fin k, coordWord v i = coordWord u i) ∧ E w z v) ⊆
          (Bad.filter fun p => E w z p.1 ∧ E w z p.2).image Prod.fst := by
        intro u hu
        simp only [Finset.mem_filter] at hu
        obtain ⟨⟨huU, hEu⟩, v, hvΩ, hvne, hvi, hEv⟩ := hu
        exact Finset.mem_image.mpr ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨huU, hvΩ⟩, hvne, hvi⟩, hEu, hEv⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hreal : ((U₀.filter fun u => E w z u).card : ℝ) ≤
        ((U_good w z).card : ℝ) + ((Bad.filter fun p => E w z p.1 ∧ E w z p.2).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsum_good : (1 / 2) * (U₀.card : ℝ) * (M : ℝ) ^ n * (S.card : ℝ) ≤
      ∑ wz : (Fin n → ZMod M) × (Fin c → ZMod M), ((U_good wz.1 wz.2).card : ℝ) := by
    have hswap1 : ∑ wz : (Fin n → ZMod M) × (Fin c → ZMod M),
          ((U₀.filter fun u => E wz.1 wz.2 u).card : ℝ) =
        (U₀.card : ℝ) * (M : ℝ) ^ n * (S.card : ℝ) := by
      have hnat : ∑ wz : (Fin n → ZMod M) × (Fin c → ZMod M),
            (U₀.filter fun u => E wz.1 wz.2 u).card =
          ∑ u ∈ U₀, (Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
            E wz.1 wz.2 u).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      have hreal : ∑ wz : (Fin n → ZMod M) × (Fin c → ZMod M),
            ((U₀.filter fun u => E wz.1 wz.2 u).card : ℝ) =
          ∑ u ∈ U₀, ((Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
            E wz.1 wz.2 u).card : ℝ) := by exact_mod_cast hnat
      rw [hreal]
      simp_rw [hcount_E]
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    have hswap2 : ∑ wz : (Fin n → ZMod M) × (Fin c → ZMod M),
          ((Bad.filter fun p => E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card : ℝ) =
        ∑ p ∈ Bad, ((Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
          E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card : ℝ) := by
      have hnat : ∑ wz : (Fin n → ZMod M) × (Fin c → ZMod M),
            (Bad.filter fun p => E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card =
          ∑ p ∈ Bad, (Finset.univ.filter fun wz : (Fin n → ZMod M) × (Fin c → ZMod M) =>
            E wz.1 wz.2 p.1 ∧ E wz.1 wz.2 p.2).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      exact_mod_cast hnat
    have hsum_pt := Finset.sum_le_sum (s := (Finset.univ :
        Finset ((Fin n → ZMod M) × (Fin c → ZMod M)))) fun wz _ => hpoint wz.1 wz.2
    rw [Finset.sum_sub_distrib, hswap1, hswap2] at hsum_pt
    linarith [hcoll_sum]
  have htot_card : (Fintype.card ((Fin n → ZMod M) × (Fin c → ZMod M)) : ℝ) =
      (M : ℝ) ^ n * (M : ℝ) ^ c := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin]
    push_cast; rfl
  have hex_wz : ∃ wz : (Fin n → ZMod M) × (Fin c → ZMod M),
      (U₀.card : ℝ) * (S.card : ℝ) / (2 * (M : ℝ) ^ c) ≤ ((U_good wz.1 wz.2).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ wz : (Fin n → ZMod M) × (Fin c → ZMod M), ((U_good wz.1 wz.2).card : ℝ) <
        ∑ _wz : (Fin n → ZMod M) × (Fin c → ZMod M),
          ((U₀.card : ℝ) * (S.card : ℝ) / (2 * (M : ℝ) ^ c)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun wz _ => hall wz
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, htot_card] at hlt
    have hrhs : (M : ℝ) ^ n * (M : ℝ) ^ c * ((U₀.card : ℝ) * (S.card : ℝ) / (2 * (M : ℝ) ^ c)) =
        (1 / 2) * (U₀.card : ℝ) * (M : ℝ) ^ n * (S.card : ℝ) := by
      have hMc : (M : ℝ) ^ c ≠ 0 := by positivity
      field_simp [hMc]
    linarith
  obtain ⟨⟨w, z⟩, hwz⟩ := hex_wz
  refine ⟨U_good w z, Finset.filter_subset _ _, ?_, ?_, hwz⟩
  · intro j u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := Finset.mem_filter.mp hu₂
    exact h1.2 u₂ (hU₀_sub h2.1) (Ne.symm hne) ⟨j, heq.symm⟩ h2.2.1
  · intro v hv
    have hmem_S : ∀ j : Fin k, linHash α w z j (coordWord v j) ∈ S := fun j => by
      obtain ⟨u, huU, hueq⟩ := Finset.mem_image.mp (hv j)
      obtain ⟨s, hsS, hs⟩ := (Finset.mem_filter.mp huU).2.1
      rw [← hueq, hs j]
      exact hsS
    have hlin := linear_hash_sum_eq hk hMk hα w z v
    have hall_eq := hS (fun i => linHash α w z ⟨i.1, by omega⟩ (coordWord v ⟨i.1, by omega⟩))
      (linHash α w z ⟨k - 1, by omega⟩ (coordWord v ⟨k - 1, by omega⟩))
      (fun i => hmem_S ⟨i.1, by omega⟩) (hmem_S ⟨k - 1, by omega⟩) hlin
    have hEv : E w z v := by
      refine ⟨linHash α w z ⟨k - 1, by omega⟩ (coordWord v ⟨k - 1, by omega⟩),
        hmem_S ⟨k - 1, by omega⟩, fun j => ?_⟩
      by_cases hj : j.1 < k - 1
      · exact hall_eq ⟨j.1, hj⟩
      · have hj_lt : j.1 < k := j.isLt
        have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq]
    have hvΩ : v ∈ Ω_marg := by
      simp only [Ω_marg, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      obtain ⟨u, huU, hueq⟩ := Finset.mem_image.mp (hv j)
      rw [← hueq]
      exact (Finset.mem_filter.mp (hU₀_sub (Finset.mem_filter.mp huU).1)).2 j
    obtain ⟨u₀, hu₀U, hu₀eq⟩ := Finset.mem_image.mp (hv ⟨0, by omega⟩)
    by_cases hveq : v = u₀
    · rwa [hveq]
    · exact absurd hEv
        ((Finset.mem_filter.mp hu₀U).2.2 v hvΩ hveq ⟨⟨0, by omega⟩, hu₀eq.symm⟩)

/-- **Asymptotic Fixed-Marginal Laser Method** (Theorem C.3 `thm:fixed-marginal-laser` /
Remark C.4 `rem:fixed-marginal-implicit`): for any tight support `Φ ⊆ B^k` (`k ≥ 3`), rational
distribution `P₀ = d₀ / D`, rate bound `rate ≥ 0`, and `ε > 0`, for all sufficiently large
multiples `n = m * D` there exists a zeroed-out subset `U ⊆ T_n(m · d₀)` of size at least
`2^{(H(P₀) - (k - 2) rate - ε) n}`. -/
theorem exists_zeroOut_diag_of_tight_type {k D : ℕ} (hk : 3 ≤ k) (hD : 0 < D)
    {B : Type*} [DecidableEq B]
    {Φ : Finset (Fin k → B)} (hΦne : Φ.Nonempty)
    {α : Fin k → B → ℤ} (hα : IsTightOn Φ α)
    (d₀ : Φ → ℕ) (hd₀ : ∑ x : Φ, d₀ x = D)
    {rate : ℝ} (hrate0 : 0 ≤ rate)
    (hrate : ∀ (R : Finset (Φ × Φ)), IsNonDiagRel Φ R →
      ∀ Q : Φ × Φ → ℝ, IsProbDist Q → (∀ p ∉ R, Q p = 0) →
        (∀ j : Fin k, ∀ b : B,
          (∑ p : Φ × Φ with p.1.1 j = b, Q p) =
            ((∑ x : Φ with x.1 j = b, d₀ x : ℕ) : ℝ) / (D : ℝ)) →
        (∀ j : Fin k, ∀ b : B,
          (∑ p : Φ × Φ with p.2.1 j = b, Q p) =
            ((∑ x : Φ with x.1 j = b, d₀ x : ℕ) : ℝ) / (D : ℝ)) →
        (shannonEntropy Q - shannonEntropy (fun x : Φ => (d₀ x : ℝ) / (D : ℝ))) /
          (diffRank α R : ℝ) ≤ rate)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ U : Finset (Fin (m * D) → Φ),
        U ⊆ typeClass (m * D) (fun x => m * d₀ x) ∧
        (∀ j : Fin k, Set.InjOn (fun u => coordWord u j) (U : Set (Fin (m * D) → Φ))) ∧
        (∀ v : Fin (m * D) → Φ,
          (∀ j : Fin k, coordWord v j ∈ U.image (fun u => coordWord u j)) → v ∈ U) ∧
        (2 : ℝ) ^ (((m * D : ℕ) : ℝ) *
          (shannonEntropy (fun x : Φ => (d₀ x : ℝ) / (D : ℝ)) - ((k - 2 : ℕ) : ℝ) * rate - ε)) ≤
          (U.card : ℝ) := by
  classical
  let Bα : ℕ := (Finset.univ ×ˢ Φ).sup fun p : Fin k × (Fin k → B) => (α p.1 (p.2 p.1)).natAbs
  have hBα_Phi : ∀ (j : Fin k) (x : Φ), |α j (x.1 j)| ≤ (Bα : ℤ) := fun j x => by
    rw [Int.abs_eq_natAbs]
    have hmem : (j, x.1) ∈ (Finset.univ : Finset (Fin k)) ×ˢ Φ :=
      Finset.mem_product.mpr ⟨Finset.mem_univ j, x.2⟩
    have hle : (α j (x.1 j)).natAbs ≤ Bα :=
      Finset.le_sup (f := fun p : Fin k × (Fin k → B) => (α p.1 (p.2 p.1)).natAbs) hmem
    exact_mod_cast hle
  let δ : ℝ := min (1 / 2) (ε / (2 * (rate + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ * rate ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (rate + 1)) := min_le_right _ _
    have h2 : δ * (rate + 1) ≤ ε / 2 := by
      calc δ * (rate + 1) ≤ (ε / (2 * (rate + 1))) * (rate + 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε / 2 := by field_simp [show rate + 1 ≠ 0 by linarith]
    nlinarith
  obtain ⟨M₀, hM₀⟩ := exists_k_behrend_set hk hδ_pos
  let Δ : ℕ := k.factorial * (2 * Bα) ^ k
  let C_const : ℕ := max M₀ (max Δ k) + 1
  let P_exp : ℕ := Φ.card + (k - 1) * (Φ.card ^ 2 + Φ.card)
  let A_const : ℝ := 2 * (6 : ℝ) ^ (k - 1)
  have htend : Filter.Tendsto
      (fun n : ℕ => (A_const * ((n + 1 : ℝ) ^ P_exp)) / (2 : ℝ) ^ ((ε / 2) * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => (x + 1) ^ P_exp / Real.exp (((ε / 2) * Real.log 2) * x))
        Filter.atTop (nhds 0) := by
      have hc_pos : 0 < (ε / 2) * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P_exp
      have hlin : Filter.Tendsto (fun x : ℝ => ((ε / 2) * Real.log 2) * (x + 1))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hc_pos (Filter.tendsto_id.atTop_add tendsto_const_nhds)
      have hcomp := h0.comp hlin
      have hscale : Filter.Tendsto
          (fun x : ℝ => (((ε / 2) * Real.log 2) ^ P_exp)⁻¹ * Real.exp ((ε / 2) * Real.log 2) *
            ((((ε / 2) * Real.log 2) * (x + 1)) ^ P_exp *
              Real.exp (-(((ε / 2) * Real.log 2) * (x + 1)))))
          Filter.atTop (nhds 0) := by
        simpa using hcomp.const_mul _
      refine hscale.congr fun x => ?_
      have hne : ((ε / 2) * Real.log 2) ^ P_exp ≠ 0 := pow_ne_zero _ hc_pos.ne'
      rw [mul_pow, Real.exp_neg, mul_add, mul_one, Real.exp_add, mul_inv]
      have hexp_ne : Real.exp ((ε / 2) * Real.log 2) ≠ 0 := Real.exp_ne_zero _
      have hexp_x : Real.exp ((ε / 2) * Real.log 2 * x) ≠ 0 := Real.exp_ne_zero _
      field_simp [hne, hexp_ne, hexp_x]
      rw [← mul_pow, ← mul_pow]
      congr 1; ring
    have hnat := h1.comp tendsto_natCast_atTop_atTop
    have hmul := hnat.const_mul A_const
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp_eq : Real.log 2 * (ε / 2 * (n : ℝ)) = ε / 2 * Real.log 2 * (n : ℝ) := by ring
    rw [hexp_eq]
    ring
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop,
      A_const * ((n + 1 : ℝ) ^ P_exp) ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
    filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn'
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := by positivity
    exact ((div_lt_one hpos).mp hn').le
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hev1
  let n₀ : ℕ := max 1 (max n₁ C_const)
  refine ⟨n₀, fun m hm => ?_⟩
  let n : ℕ := m * D
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := Nat.mul_pos hm_pos hD
  have hn_ge : n₀ ≤ n := by
    calc n₀ ≤ m := hm
      _ = m * 1 := (mul_one m).symm
      _ ≤ m * D := Nat.mul_le_mul_left m hD
  let c₀ : Φ → ℕ := fun x => m * d₀ x
  have hc₀_sum : ∑ x : Φ, c₀ x = n := by
    dsimp only [c₀, n]; rw [← Finset.mul_sum, hd₀]
  have hP₀_eq : (fun x : Φ => (c₀ x : ℝ) / (n : ℝ)) = fun x : Φ => (d₀ x : ℝ) / (D : ℝ) := by
    funext x
    dsimp only [c₀, n]
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
  let thresh_real : ℝ := 2 * ((n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) * (2 : ℝ) ^ ((n : ℝ) * rate)
  have hΦ_ge1 : 1 ≤ Φ.card := hΦne.card_pos
  have hthresh_ge_C : (C_const : ℝ) ≤ thresh_real := by
    have hn_ge_C : (C_const : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right n₁ C_const).trans ((le_max_right 1 _).trans hn_ge)
    have hpow_ge : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card) := by
      calc (n + 1 : ℝ) = (n + 1 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card) :=
          pow_le_pow_right₀ (by linarith) (by nlinarith)
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * rate) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    dsimp only [thresh_real]
    nlinarith
  let N_int : ℕ := ⌈thresh_real⌉₊
  have hN_pos : N_int ≠ 0 := by
      have h1 : (1 : ℝ) ≤ thresh_real := by
        have : (1 : ℝ) ≤ (C_const : ℝ) := by exact_mod_cast (by omega : 1 ≤ C_const)
        linarith
      have hle_ceil : thresh_real ≤ (N_int : ℝ) := Nat.le_ceil thresh_real
      have : 1 ≤ N_int := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        rw [h0, Nat.cast_zero] at hle_ceil
        linarith)
      omega
  obtain ⟨M, hM_prime, hM_gt, hM_le2⟩ := Nat.exists_prime_lt_and_le_two_mul N_int hN_pos
  have : Fact M.Prime := ⟨hM_prime⟩
  have hM_ge_thresh : thresh_real ≤ (M : ℝ) := by
    have h1 : thresh_real ≤ (N_int : ℝ) := Nat.le_ceil _
    have h2 : (N_int : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_gt.le
    linarith
  have hM_ge_C : C_const ≤ M := by
    have : (C_const : ℝ) ≤ (M : ℝ) := hthresh_ge_C.trans hM_ge_thresh
    exact_mod_cast this
  have hM_le_3thresh : (M : ℝ) ≤ 6 * ((n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) *
      (2 : ℝ) ^ ((n : ℝ) * rate) := by
    have h1 : (M : ℝ) ≤ 2 * (N_int : ℝ) := by exact_mod_cast hM_le2
    have h2 : (N_int : ℝ) < thresh_real + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (1 : ℝ) ≤ thresh_real / 2 := by
      have h1' : (2 : ℝ) ≤ thresh_real := by
        have h1'' : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card) := one_le_pow₀ (by linarith)
        have h2'' : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * rate) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        dsimp only [thresh_real]; nlinarith
      linarith
    dsimp only [thresh_real] at h2 h3 ⊢
    linarith
  obtain ⟨S, hS_beh, hS_card⟩ := hM₀ M (by omega)
  have hrate_scaled : ∀ (R : Finset (Φ × Φ)), IsNonDiagRel Φ R →
      ∀ Q : Φ × Φ → ℝ, IsProbDist Q → (∀ p ∉ R, Q p = 0) →
        (∀ j : Fin k, ∀ b : B,
          (∑ p : Φ × Φ with p.1.1 j = b, Q p) =
            ((∑ x : Φ with x.1 j = b, c₀ x : ℕ) : ℝ) / (n : ℝ)) →
        (∀ j : Fin k, ∀ b : B,
          (∑ p : Φ × Φ with p.2.1 j = b, Q p) =
            ((∑ x : Φ with x.1 j = b, c₀ x : ℕ) : ℝ) / (n : ℝ)) →
        (shannonEntropy Q - shannonEntropy (fun x : Φ => (c₀ x : ℝ) / (n : ℝ))) /
          (diffRank α R : ℝ) ≤ rate := by
    intro R hR Q hQ hQsupp hm1 hm2
    rw [hP₀_eq]
    refine hrate R hR Q hQ hQsupp ?_ ?_
    · intro j b
      have h1 := hm1 j b
      have h2 : ((∑ x : Φ with x.1 j = b, c₀ x : ℕ) : ℝ) / (n : ℝ) =
          ((∑ x : Φ with x.1 j = b, d₀ x : ℕ) : ℝ) / (D : ℝ) := by
        dsimp only [c₀, n]
        rw [← Finset.mul_sum]
        push_cast
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne]
      linarith
    · intro j b
      have h1 := hm2 j b
      have h2 : ((∑ x : Φ with x.1 j = b, c₀ x : ℕ) : ℝ) / (n : ℝ) =
          ((∑ x : Φ with x.1 j = b, d₀ x : ℕ) : ℝ) / (D : ℝ) := by
        dsimp only [c₀, n]
        rw [← Finset.mul_sum]
        push_cast
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne]
      linarith
  obtain ⟨U, hU_sub, hU_inj, hU_closed, hU_card⟩ :=
    exists_zeroOut_subset_finite hk hn_pos hα c₀ hc₀_sum hrate_scaled hBα_Phi
      (by omega) (by omega) hM_ge_thresh hS_beh
  refine ⟨U, hU_sub, hU_inj, hU_closed, ?_⟩
  have hT_ge := card_typeClass_ge_poly_inv_mul_two_pow_entropy hn_pos hc₀_sum
  rw [hP₀_eq, Fintype.card_coe] at hT_ge
  let H₀ : ℝ := shannonEntropy (fun x : Φ => (d₀ x : ℝ) / (D : ℝ))
  have hM_nat_pos : 0 < M := by omega
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hS_ratio : (M : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ)) ≤ (S.card : ℝ) / (M : ℝ) ^ (k - 1) := by
    calc (M : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ))
        = (M : ℝ) ^ (1 - δ) / (M : ℝ) ^ (k - 1) := by
          rw [← Real.rpow_natCast (M : ℝ) (k - 1), ← Real.rpow_sub hM_rpos]
          congr 1
          rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)]
          push_cast; ring
      _ ≤ (S.card : ℝ) / (M : ℝ) ^ (k - 1) := div_le_div_of_nonneg_right hS_card (by positivity)
  have hexp_bound : ((k - 2 : ℕ) : ℝ) + δ ≤ ((k - 1 : ℕ) : ℝ) := by
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast; linarith
  have hM_inv_ge :
      (((6 : ℝ) * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) ^ (k - 1))⁻¹ *
        (2 : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ) * ((n : ℝ) * rate)) ≤
      (M : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ)) := by
    have hM_pow : (M : ℝ) ^ (((k - 2 : ℕ) : ℝ) + δ) ≤
        ((6 : ℝ) * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) ^ (k - 1) *
          (2 : ℝ) ^ ((((k - 2 : ℕ) : ℝ) + δ) * ((n : ℝ) * rate)) := by
      have h1 : (M : ℝ) ^ (((k - 2 : ℕ) : ℝ) + δ) ≤
          (6 * ((n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) * (2 : ℝ) ^ ((n : ℝ) * rate)) ^
            (((k - 2 : ℕ) : ℝ) + δ) :=
        Real.rpow_le_rpow hM_rpos.le hM_le_3thresh (by positivity)
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm ((n : ℝ) * rate)] at h1
      have hge1 : (1 : ℝ) ≤ 6 * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card) := by
        have : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card) := one_le_pow₀ (by linarith)
        linarith
      have h2 := Real.rpow_le_rpow_of_exponent_le hge1 hexp_bound
      rw [Real.rpow_natCast] at h2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hneg_exp : -(((k - 2 : ℕ) : ℝ) + δ) * ((n : ℝ) * rate) =
        -((((k - 2 : ℕ) : ℝ) + δ) * ((n : ℝ) * rate)) := by ring
    rw [hneg_exp, Real.rpow_neg hM_rpos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← mul_inv]
    exact inv_anti₀ (by positivity) hM_pow
  have hpoly_le : A_const * ((n + 1 : ℝ) ^ P_exp) ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) :=
    hn₁ n ((le_max_left n₁ C_const).trans ((le_max_right 1 _).trans hn_ge))
  have hchain : (2 : ℝ) ^ ((n : ℝ) * (H₀ - ((k - 2 : ℕ) : ℝ) * rate - ε)) ≤
      ((typeClass n c₀).card : ℝ) * (S.card : ℝ) / (2 * (M : ℝ) ^ (k - 1)) := by
    have h1 : (2 : ℝ) ^ ((n : ℝ) * H₀) / ((n + 1 : ℝ) ^ Φ.card) *
          (M : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ)) / 2 ≤
        ((typeClass n c₀).card : ℝ) * (S.card : ℝ) / (2 * (M : ℝ) ^ (k - 1)) := by
      have hlhs : ((typeClass n c₀).card : ℝ) * (S.card : ℝ) / (2 * (M : ℝ) ^ (k - 1)) =
          ((typeClass n c₀).card : ℝ) * ((S.card : ℝ) / (M : ℝ) ^ (k - 1)) / 2 := by ring
      rw [hlhs]
      gcongr
    refine le_trans ?_ h1
    have h2 : (2 : ℝ) ^ ((n : ℝ) * H₀) *
          (2 : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ) * ((n : ℝ) * rate)) /
          (A_const * (n + 1 : ℝ) ^ P_exp) ≤
        (2 : ℝ) ^ ((n : ℝ) * H₀) / ((n + 1 : ℝ) ^ Φ.card) *
          (M : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ)) / 2 := by
      have hA_eq : A_const * (n + 1 : ℝ) ^ P_exp =
          2 * ((n + 1 : ℝ) ^ Φ.card) *
            ((6 : ℝ) * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) ^ (k - 1) := by
        dsimp only [A_const, P_exp]
        rw [mul_pow, ← pow_mul, mul_comm (Φ.card ^ 2 + Φ.card), pow_add]
        ring
      rw [hA_eq]
      calc (2 : ℝ) ^ ((n : ℝ) * H₀) *
            (2 : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ) * ((n : ℝ) * rate)) /
            (2 * ((n + 1 : ℝ) ^ Φ.card) *
              ((6 : ℝ) * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) ^ (k - 1))
          = (2 : ℝ) ^ ((n : ℝ) * H₀) / ((n + 1 : ℝ) ^ Φ.card) *
              ((((6 : ℝ) * (n + 1 : ℝ) ^ (Φ.card ^ 2 + Φ.card)) ^ (k - 1))⁻¹ *
                (2 : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ) * ((n : ℝ) * rate))) / 2 := by ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * H₀) / ((n + 1 : ℝ) ^ Φ.card) *
              (M : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) + δ)) / 2 := by gcongr
    refine le_trans ?_ h2
    rw [le_div_iff₀ (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc (2 : ℝ) ^ ((n : ℝ) * (H₀ - ((k - 2 : ℕ) : ℝ) * rate - ε)) *
            (A_const * (n + 1 : ℝ) ^ P_exp)
        ≤ (2 : ℝ) ^ ((n : ℝ) * (H₀ - ((k - 2 : ℕ) : ℝ) * rate - ε)) *
            (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hpoly_le (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) * (H₀ - ((k - 2 : ℕ) : ℝ) * rate - ε) + (ε / 2) * (n : ℝ)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * H₀ + -(((k - 2 : ℕ) : ℝ) + δ) * ((n : ℝ) * rate)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          have h3 : (n : ℝ) * (δ * rate) ≤ (n : ℝ) * (ε / 2) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
          linarith
  exact hchain.trans hU_card

/-! ### Section 3: Principal subtensors, block subtensors & zeroing-out restrictions -/

/-- Definition C.1 (`def:principal-subtensor`): the principal subtensor `T^{\otimes n}[W]` obtained
from a block-partitioned tensor `T` by restricting mode `j` to basis vectors whose block words lie
in `W j`. -/
@[expose] def principalSubtensor {F : Type*} [CommSemiring F] {k n : ℕ} {X : Fin k → Type*}
    {B : Type*} (T : Tensor F X) (blk : ∀ j : Fin k, X j → B)
    (W : Fin k → Finset (Fin n → B)) :
    Tensor F (fun j : Fin k => {f : Fin n → X j // (fun t => blk j (f t)) ∈ W j}) :=
  fun idx => T.kronPow n fun j => (idx j).1

/-- A single block subtensor `T_w` of `T^{\otimes n}` indexed by a word `w : Fin n → Φ`. -/
@[expose] def blockSubtensor {F : Type*} [CommSemiring F] {k n : ℕ} {X : Fin k → Type*}
    {B : Type*} {Φ : Finset (Fin k → B)} (T : Tensor F X) (blk : ∀ j : Fin k, X j → B)
    (w : Fin n → Φ) :
    Tensor F (fun j : Fin k => {f : Fin n → X j // ∀ t : Fin n, blk j (f t) = (w t).1 j}) :=
  fun idx => T.kronPow n fun j => (idx j).1

theorem blockSubtensor_apply {F : Type*} [CommSemiring F] {k n : ℕ} {X : Fin k → Type*}
    {B : Type*} {Φ : Finset (Fin k → B)} (T : Tensor F X) (blk : ∀ j : Fin k, X j → B)
    (w : Fin n → Φ) (idx : ∀ j : Fin k, {f : Fin n → X j // ∀ t : Fin n, blk j (f t) = (w t).1 j}) :
    blockSubtensor T blk w idx = T.kronPow n fun j => (idx j).1 := rfl

/-- The principal subtensor `T^{\otimes n}[W]` is a restriction of `T^{\otimes n}`. -/
theorem principalSubtensor_isRestriction {F : Type*} [CommSemiring F] {k n : ℕ}
    {X : Fin k → Type*} [∀ j, Fintype (X j)]
    {B : Type*} (T : Tensor F X) (blk : ∀ j : Fin k, X j → B)
    (W : Fin k → Finset (Fin n → B)) :
    IsRestriction (principalSubtensor T blk W) (T.kronPow n) := by
  classical
  refine ⟨fun j g f => if g = f.1 then 1 else 0, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply, principalSubtensor]
  rw [Finset.sum_eq_single (fun j => (idx j).1)]
  · simp
  · intro g _ hne
    have hex : ∃ j : Fin k, g j ≠ (idx j).1 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hprod0 : (∏ i : Fin k, if g i = (idx i).1 then (1 : F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hprod0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Block zeroing-out restriction**: if `U ⊆ Φ^n` is coordinatewise injective, closed under
coordinate products inside `Φ^n`, and maps into `W`, then the direct sum of block subtensors
`⨁_{u ∈ U} T_u` is a restriction of the principal subtensor `T^{\otimes n}[W]`. -/
theorem blockZeroOut_isRestriction_principal {F : Type*} [CommSemiring F]
    {k n : ℕ} (hk : 1 ≤ k) {X : Fin k → Type*} [∀ j, Fintype (X j)]
    {B : Type*} [DecidableEq B] {Φ : Finset (Fin k → B)}
    (T : Tensor F X) (blk : ∀ j : Fin k, X j → B)
    (hsupp : ∀ x : ∀ j, X j, T x ≠ 0 → (fun j => blk j (x j)) ∈ Φ)
    (W : Fin k → Finset (Fin n → B))
    (U : Finset (Fin n → Φ))
    (hUW : ∀ u ∈ U, ∀ j : Fin k, coordWord u j ∈ W j)
    (hU_inj : ∀ j : Fin k, Set.InjOn (fun u => coordWord u j) (U : Set (Fin n → Φ)))
    (hU_closed : ∀ v : Fin n → Φ,
      (∀ j : Fin k, coordWord v j ∈ U.image (fun u => coordWord u j)) → v ∈ U) :
    IsRestriction
      (Tensor.dsumSigma fun u : U => blockSubtensor T blk u.1)
      (principalSubtensor T blk W) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨fun j f ⟨u, g⟩ => if f.1 = g.1 then 1 else 0, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply]
  let f₀ : ∀ j : Fin k, {f : Fin n → X j // (fun t => blk j (f t)) ∈ W j} := fun j =>
    ⟨(idx j).2.1, by
      have heq : (fun t => blk j ((idx j).2.1 t)) = coordWord (idx j).1.1 j :=
        funext fun t => (idx j).2.2 t
      rw [heq]
      exact hUW (idx j).1.1 (idx j).1.2 j⟩
  rw [Finset.sum_eq_single f₀]
  · simp only [f₀, ↓reduceIte, Finset.prod_const_one, mul_one, principalSubtensor]
    by_cases hsame : ∀ j : Fin k, (idx j).1 = (idx ⟨0, hk⟩).1
    · let u₀ : U := (idx ⟨0, hk⟩).1
      have hidx_eq : idx = fun j => ⟨u₀, ⟨(idx j).2.1, fun t =>
          (idx j).2.2 t |>.trans (congrArg (fun u : U => (u.1 t).1 j) (hsame j))⟩⟩ := by
        funext j
        have hstep : ∀ (a : Σ u : U, {f : Fin n → X j // ∀ t : Fin n, blk j (f t) = (u.1 t).1 j})
            (ha : a.1 = u₀),
            a = ⟨u₀, ⟨a.2.1, fun t =>
              (a.2.2 t).trans (congrArg (fun u : U => (u.1 t).1 j) ha)⟩⟩ := by
          rintro ⟨u, f, hf⟩ ha
          dsimp only at ha
          cases ha
          rfl
        exact hstep (idx j) (hsame j)
      rw [hidx_eq, Tensor.dsumSigma_apply_same]
      rfl
    · push Not at hsame
      obtain ⟨j₁, hj₁⟩ := hsame
      rw [Tensor.dsumSigma_apply_ne _ idx j₁ ⟨0, hk⟩ hj₁]
      by_contra hne0
      have hT_ne : ∀ t : Fin n, T (fun j => (idx j).2.1 t) ≠ 0 := fun t ht => by
        apply hne0
        simp only [Tensor.kronPow_apply]
        exact (Finset.prod_eq_zero (f := fun t => T fun j => (idx j).2.1 t)
          (Finset.mem_univ t) ht).symm
      let v : Fin n → Φ := fun t => ⟨fun j => blk j ((idx j).2.1 t), hsupp _ (hT_ne t)⟩
      have hv_coord : ∀ j : Fin k, coordWord v j = coordWord (idx j).1.1 j := fun j => by
        funext t
        exact (idx j).2.2 t
      have hv_in : v ∈ U := hU_closed v fun j => by
        rw [hv_coord j]
        exact Finset.mem_image_of_mem _ (idx j).1.2
      have hall_v : ∀ j : Fin k, (idx j).1.1 = v := fun j =>
        hU_inj j (idx j).1.2 hv_in (hv_coord j).symm
      have heq0 : (idx j₁).1 = (idx ⟨0, hk⟩).1 :=
        Subtype.ext ((hall_v j₁).trans (hall_v ⟨0, hk⟩).symm)
      exact hj₁ heq0
  · intro f _ hne
    have hex : ∃ j : Fin k, (f j).1 ≠ (idx j).2.1 := by
      by_contra hall
      push Not at hall
      exact hne (funext fun j => Subtype.ext (hall j))
    obtain ⟨j, hj⟩ := hex
    have hprod0 : (∏ i : Fin k, if (f i).1 = (idx i).2.1 then (1 : F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hprod0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Direct restriction from `T^{\otimes n}` without passing explicitly through `W`. -/
theorem blockZeroOut_isRestriction {F : Type*} [CommSemiring F]
    {k n : ℕ} (hk : 1 ≤ k) {X : Fin k → Type*} [∀ j, Fintype (X j)]
    {B : Type*} [DecidableEq B] {Φ : Finset (Fin k → B)}
    (T : Tensor F X) (blk : ∀ j : Fin k, X j → B)
    (hsupp : ∀ x : ∀ j, X j, T x ≠ 0 → (fun j => blk j (x j)) ∈ Φ)
    (U : Finset (Fin n → Φ))
    (hU_inj : ∀ j : Fin k, Set.InjOn (fun u => coordWord u j) (U : Set (Fin n → Φ)))
    (hU_closed : ∀ v : Fin n → Φ,
      (∀ j : Fin k, coordWord v j ∈ U.image (fun u => coordWord u j)) → v ∈ U) :
    IsRestriction (Tensor.dsumSigma fun u : U => blockSubtensor T blk u.1) (T.kronPow n) := by
  let W : Fin k → Finset (Fin n → B) := fun j => U.image (fun u => coordWord u j)
  exact (blockZeroOut_isRestriction_principal hk T blk hsupp W U
    (fun u hu j => Finset.mem_image_of_mem _ hu) hU_inj hU_closed).trans
    (principalSubtensor_isRestriction T blk W)

/-! ### Section 4: Three-mode specialization via Gibbs duality (`k = 3`) -/

/-- **Three-mode Laser Method with Gibbs upper bound**: for any tight 3-mode support `Φ ⊆ B^3`,
rational distribution `P₀ = d₀ / D`, and positive Gibbs weights `u : Fin 3 → B → ℝ` satisfying
`∑_{x ∈ Φ} ∏_j u_j(x_j) ≤ 1`, every distribution `P'` on `Φ` with the same marginals `P_marg`
has `H(P') ≤ M_ent := -∑_j ∑_b P_marg j b * log_2(u_j(b))`. Consequently, for every `ε > 0` and
all sufficiently large `n = m * D`, there is a zeroed-out subset `U ⊆ T_n(m · d₀)` of size at least
`2^{(min_j H(P_marg j) - 2 (M_ent - H(P₀)) - ε) n}`. -/
theorem exists_zeroOut_tight3_of_gibbs {D : ℕ} (hD : 0 < D)
    {B : Type*} [Fintype B] [DecidableEq B]
    {Φ : Finset (Fin 3 → B)} (hΦne : Φ.Nonempty)
    {α : Fin 3 → B → ℤ} (hα : IsTightOn Φ α)
    (d₀ : Φ → ℕ) (hd₀ : ∑ x : Φ, d₀ x = D)
    (u : Fin 3 → B → ℝ) (hu_pos : ∀ j b, 0 < u j b)
    (hu_sum : ∑ x : Φ, ∏ j : Fin 3, u j (x.1 j) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    let P₀ : Φ → ℝ := fun x => (d₀ x : ℝ) / (D : ℝ)
    let P_marg : Fin 3 → B → ℝ := fun j b =>
      ((∑ x : Φ with x.1 j = b, d₀ x : ℕ) : ℝ) / (D : ℝ)
    let M_ent : ℝ := ∑ j : Fin 3, ∑ b : B, -(P_marg j b * Real.logb 2 (u j b))
    let μ_min : ℝ := min (shannonEntropy (P_marg 0))
      (min (shannonEntropy (P_marg 1)) (shannonEntropy (P_marg 2)))
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ U : Finset (Fin (m * D) → Φ),
        U ⊆ typeClass (m * D) (fun x => m * d₀ x) ∧
        (∀ j : Fin 3, Set.InjOn (fun u => coordWord u j) (U : Set (Fin (m * D) → Φ))) ∧
        (∀ v : Fin (m * D) → Φ,
          (∀ j : Fin 3, coordWord v j ∈ U.image (fun u => coordWord u j)) → v ∈ U) ∧
        (2 : ℝ) ^ (((m * D : ℕ) : ℝ) * (μ_min - 2 * (M_ent - shannonEntropy P₀) - ε)) ≤
          (U.card : ℝ) := by
  intro P₀ P_marg M_ent μ_min
  have hM_ent_ge : ∀ P' : Φ → ℝ, IsProbDist P' →
      (∀ j : Fin 3, ∀ b : B, (∑ x : Φ with x.1 j = b, P' x) = P_marg j b) →
      shannonEntropy P' ≤ M_ent := by
    intro P' hP' hmarg
    let Q_G : Φ → ℝ := fun x => ∏ j : Fin 3, u j (x.1 j)
    have hQG_pos : ∀ x : Φ, 0 < Q_G x := fun x => Finset.prod_pos fun j _ => hu_pos j (x.1 j)
    have hg := gibbs_ineq hP' (fun x => (hQG_pos x).le) hu_sum (fun x _ => hQG_pos x)
    have hrhs : ∑ x : Φ, -(P' x * Real.logb 2 (Q_G x)) = M_ent := by
      have hlog : ∀ x : Φ, Real.logb 2 (Q_G x) = ∑ j : Fin 3, Real.logb 2 (u j (x.1 j)) :=
        fun x => by
        dsimp only [Q_G]
        rw [Fin.prod_univ_three, Fin.sum_univ_three,
          Real.logb_mul (mul_pos (hu_pos 0 _) (hu_pos 1 _)).ne' (hu_pos 2 _).ne',
          Real.logb_mul (hu_pos 0 _).ne' (hu_pos 1 _).ne']
      have hterm_log : ∀ x : Φ, -(P' x * Real.logb 2 (Q_G x)) =
          ∑ j : Fin 3, -(P' x * Real.logb 2 (u j (x.1 j))) := fun x => by
        rw [hlog x, Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp_rw [hterm_log]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ x : Φ, -(P' x * Real.logb 2 (u j (x.1 j)))
          = ∑ b : B, ∑ x : Φ with x.1 j = b, -(P' x * Real.logb 2 (u j (x.1 j))) :=
            (Finset.sum_fiberwise_of_maps_to (g := fun x : Φ => x.1 j)
              (fun x _ => Finset.mem_univ _) (fun x => -(P' x * Real.logb 2 (u j (x.1 j))))).symm
        _ = ∑ b : B, -(P_marg j b * Real.logb 2 (u j b)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have : ∑ x : Φ with x.1 j = b, -(P' x * Real.logb 2 (u j (x.1 j))) =
                ∑ x : Φ with x.1 j = b, -(P' x * Real.logb 2 (u j b)) :=
              Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
            rw [this, Finset.sum_neg_distrib, ← Finset.sum_mul, hmarg j b]
    linarith
  have hP₀_prob : IsProbDist P₀ := ⟨fun _ => by dsimp only [P₀]; positivity, by
    dsimp only [P₀]; rw [← Finset.sum_div]
    have : (∑ x : Φ, (d₀ x : ℝ)) = (D : ℝ) := by exact_mod_cast hd₀
    rw [this, div_self (by positivity)]⟩
  have hP₀_marg : ∀ j : Fin 3, ∀ b : B, (∑ x : Φ with x.1 j = b, P₀ x) = P_marg j b := fun j b => by
    dsimp only [P₀, P_marg]; rw [← Finset.sum_div]; push_cast; rfl
  have hH₀_le_M : shannonEntropy P₀ ≤ M_ent := hM_ent_ge P₀ hP₀_prob hP₀_marg
  have hμ_le_H₀ : μ_min ≤ shannonEntropy P₀ := by
    have h0 : shannonEntropy (P_marg 0) ≤ shannonEntropy P₀ := by
      have := shannonEntropy_map_le hP₀_prob (fun x : Φ => x.1 0)
      have hfun : (fun b : B => ∑ x : Φ with x.1 0 = b, P₀ x) = P_marg 0 :=
        funext fun b => hP₀_marg 0 b
      rwa [hfun] at this
    exact (min_le_left _ _).trans h0
  let rate : ℝ := 2 * M_ent - shannonEntropy P₀ - μ_min
  have hrate0 : 0 ≤ rate := by dsimp only [rate]; linarith
  have hrate : ∀ (R : Finset (Φ × Φ)), IsNonDiagRel Φ R →
      ∀ Q : Φ × Φ → ℝ, IsProbDist Q → (∀ p ∉ R, Q p = 0) →
        (∀ j : Fin 3, ∀ b : B,
          (∑ p : Φ × Φ with p.1.1 j = b, Q p) = P_marg j b) →
        (∀ j : Fin 3, ∀ b : B,
          (∑ p : Φ × Φ with p.2.1 j = b, Q p) = P_marg j b) →
        (shannonEntropy Q - shannonEntropy P₀) / (diffRank α R : ℝ) ≤ rate := by
    intro R hR Q hQ hQsupp hm1 hm2
    obtain ⟨hRnondiag, i₀, hi₀⟩ := hR
    have hr1 : (1 : ℝ) ≤ (diffRank α R : ℝ) := by
      exact_mod_cast one_le_diffRank_of_tight hα hRnondiag
    have hsub := shannonEntropy_cond_subadd hQ (fun x : Φ => x.1 i₀) (fun y : Φ => y.1 i₀)
      fun x y hne => hi₀ (x, y) (by by_contra hnot; exact hne (hQsupp (x, y) hnot))
    let Q₁ : Φ → ℝ := fun x => ∑ y : Φ, Q (x, y)
    let Q₂ : Φ → ℝ := fun y => ∑ x : Φ, Q (x, y)
    have hQ₁_prob : IsProbDist Q₁ := ⟨fun x => Finset.sum_nonneg fun y _ => hQ.1 (x, y), by
      dsimp only [Q₁]; rw [← Fintype.sum_prod_type]; exact hQ.2⟩
    have hQ₂_prob : IsProbDist Q₂ := ⟨fun y => Finset.sum_nonneg fun x _ => hQ.1 (x, y), by
      dsimp only [Q₂]; rw [← Fintype.sum_prod_type_right]; exact hQ.2⟩
    have hQ₁_marg : ∀ j b, (∑ x : Φ with x.1 j = b, Q₁ x) = P_marg j b := fun j b => by
      dsimp only [Q₁]
      rw [← hm1 j b, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    have hQ₂_marg : ∀ j b, (∑ y : Φ with y.1 j = b, Q₂ y) = P_marg j b := fun j b => by
      dsimp only [Q₂]
      rw [← hm2 j b, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    have hZ_eq : (fun z : B => ∑ x : Φ with x.1 i₀ = z, Q₁ x) = P_marg i₀ :=
      funext fun b => hQ₁_marg i₀ b
    have hHQ_le : shannonEntropy Q ≤ 2 * M_ent - μ_min := by
      have h1 := hM_ent_ge Q₁ hQ₁_prob hQ₁_marg
      have h2 := hM_ent_ge Q₂ hQ₂_prob hQ₂_marg
      have h3 : μ_min ≤ shannonEntropy (P_marg i₀) := by
        fin_cases i₀
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      rw [hZ_eq] at hsub
      linarith
    have hnum_le : shannonEntropy Q - shannonEntropy P₀ ≤ rate := by dsimp only [rate]; linarith
    have hr_pos : (0 : ℝ) < (diffRank α R : ℝ) := by linarith
    rw [div_le_iff₀ hr_pos]
    calc shannonEntropy Q - shannonEntropy P₀
        ≤ rate := hnum_le
      _ = rate * 1 := (mul_one rate).symm
      _ ≤ rate * (diffRank α R : ℝ) := mul_le_mul_of_nonneg_left hr1 hrate0
  obtain ⟨m₀, hm₀⟩ :=
    exists_zeroOut_diag_of_tight_type (le_refl 3) hD hΦne hα d₀ hd₀ hrate0 hrate hε
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨U, h1, h2, h3, h4⟩ := hm₀ m hm
  refine ⟨U, h1, h2, h3, ?_⟩
  have hexp_eq : shannonEntropy P₀ - ((3 - 2 : ℕ) : ℝ) * rate - ε =
      μ_min - 2 * (M_ent - shannonEntropy P₀) - ε := by
    dsimp only [rate]; norm_num; ring
  rwa [← hexp_eq]

end

end Papers.arxiv_2602_11975
