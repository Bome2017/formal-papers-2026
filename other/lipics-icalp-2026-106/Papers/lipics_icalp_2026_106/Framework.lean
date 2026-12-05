module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianna Hambardzumyan, Konstantin Myasnikov,
   Artur Riazanov, Morgan Shirley, and Adi Shraibman, "Spiky Rank and Its Applications to Rigidity
   and Circuits", lipics-icalp-2026-106, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.106.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_icalp_2026_106.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General Lower Bound Framework for Spiky Rank (Section 6.1, Lemma 38, Theorem 37)

This module formalizes the general lower-bound framework of Section 6.1:

- **Lemma 38 (`exists_zero_principal_submatrix_of_diag_zero`)**: Every spiky `N × N` matrix over
  an arbitrary field `K` with an all-zero diagonal contains an all-zero principal submatrix of size
  at least `N / 4`.
- **Iterated Lemma 38 (`exists_zero_principal_submatrix_of_family`)**: For `t` spiky `N × N`
  matrices all vanishing on the diagonal, there is a principal submatrix of size at least
  `N / 4^t` on which all `t` matrices vanish simultaneously.
- **Theorem 37 (`spikyRank_ge_of_thin_and_matching`)**: If an `N × N` matrix `M` over a field `K`
  is `(s, k)`-thin (every `S × T` submatrix with `|S|, |T| ≤ s` has sparsity at most
  `k(|S| + |T|)`) and retains a `D × D` generalized permutation submatrix after zeroing any
  `≤ γ · sparsity(M)` entries, then
  `spr^K(M) ≥ min (γ · sparsity(M) / (2 k N), (1/3) log₂(D s / (2 N)))`.
-/

public section

namespace Papers.lipics_icalp_2026_106

open Matrix
open scoped BigOperators Matrix

section Lemma38

variable {n K : Type*}

/-- **Lemma 38**: Let `B` be a spiky `N × N` matrix over a field `K` whose diagonal entries are
all zero. Then there exists a subset `V` of indices with `N ≤ 4 * |V|` such that `B` vanishes
identically on `V × V`. -/
theorem exists_zero_principal_submatrix_of_diag_zero [Fintype n] [Field K]
    (B : Matrix n n K) (hB : IsSpiky B) (hdiag : ∀ i : n, B i i = 0) :
    ∃ V : Finset n, Fintype.card n ≤ 4 * V.card ∧ ∀ i ∈ V, ∀ j ∈ V, B i j = 0 := by
  classical
  rcases hB.exists_tight_blocky with ⟨k, S, T, u, v, hS, hT, hu, hv, hBeq⟩
  -- Because `B i i = 0` and `u i * v i ≠ 0` on `S l × T l`, we have `Disjoint (S l) (T l)`.
  have hST : ∀ l : Fin k, Disjoint (S l) (T l) := by
    intro l
    refine Set.disjoint_left.mpr fun i hiS hiT => ?_
    have h0 : B i i = 0 := hdiag i
    have h1 := hBeq i i
    have hex : ∃ l', i ∈ S l' ∧ i ∈ T l' := ⟨l, hiS, hiT⟩
    rw [h0] at h1
    simp only [hex, ↓reduceIte] at h1
    exact mul_ne_zero (hu l i hiS) (hv l i hiT) h1.symm
  -- For each sign pattern `ξ : Fin k → Bool`, collect all indices consistent with `ξ`.
  let V : (Fin k → Bool) → Finset n := fun ξ =>
    Finset.univ.filter fun i =>
      (∀ l : Fin k, i ∈ S l → ξ l = true) ∧ (∀ l : Fin k, i ∈ T l → ξ l = false)
  have hV_zero : ∀ ξ : Fin k → Bool, ∀ i ∈ V ξ, ∀ j ∈ V ξ, B i j = 0 := by
    intro ξ i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hnex : ¬ ∃ l, i ∈ S l ∧ j ∈ T l := by
      rintro ⟨l, hiS, hjT⟩
      have h1 : ξ l = true := hi'.1 l hiS
      have h2 : ξ l = false := hj'.2 l hjT
      rw [h1] at h2
      exact Bool.noConfusion h2
    rw [hBeq i j]
    simp only [hnex, ↓reduceIte]
  -- Each index `i : n` belongs to `V ξ` for at least `2^k / 4` choices of `ξ`.
  have hper_i : ∀ i : n,
      2 ^ k ≤ 4 * (Finset.univ.filter fun ξ : Fin k → Bool => i ∈ V ξ).card := by
    intro i
    let optS : Option (Fin k) :=
      if h : ∃ l, i ∈ S l then some h.choose else none
    let optT : Option (Fin k) :=
      if h : ∃ l, i ∈ T l then some h.choose else none
    let fix : (Fin k → Bool) → (Fin k → Bool) := fun ξ l =>
      if i ∈ S l then true else if i ∈ T l then false else ξ l
    let tag : (Fin k → Bool) → Bool × Bool := fun ξ =>
      (optS.elim false ξ, optT.elim false ξ)
    let f : (Fin k → Bool) →
        {ξ : Fin k → Bool // ξ ∈ Finset.univ.filter fun ξ => i ∈ V ξ} × (Bool × Bool) :=
      fun ξ =>
        (⟨fix ξ, by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · intro l hl
            simp [fix, hl]
          · intro l hl
            have hns : i ∉ S l := Set.disjoint_right.mp (hST l) hl
            simp [fix, hns, hl]⟩,
         tag ξ)
    have hf_inj : Function.Injective f := by
      intro ξ₁ ξ₂ hEq
      have hfix : fix ξ₁ = fix ξ₂ := congrArg (fun p => p.1.1) hEq
      have htag : tag ξ₁ = tag ξ₂ := congrArg Prod.snd hEq
      funext l
      by_cases hiS : i ∈ S l
      · have hex : ∃ l', i ∈ S l' := ⟨l, hiS⟩
        have hl : hex.choose = l := by
          by_contra hne
          exact Set.disjoint_left.mp (hS hne) hex.choose_spec hiS
        have h1 : (tag ξ₁).1 = (tag ξ₂).1 := congrArg Prod.fst htag
        simpa [tag, optS, hex, hl] using h1
      · by_cases hiT : i ∈ T l
        · have hex : ∃ l', i ∈ T l' := ⟨l, hiT⟩
          have hl : hex.choose = l := by
            by_contra hne
            exact Set.disjoint_left.mp (hT hne) hex.choose_spec hiT
          have h2 : (tag ξ₁).2 = (tag ξ₂).2 := congrArg Prod.snd htag
          simpa [tag, optT, hex, hl] using h2
        · have hl := congrFun hfix l
          simpa [fix, hiS, hiT] using hl
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] at hcard
    linarith
  -- Sum over `i : n` and apply pigeonhole over `ξ : Fin k → Bool`.
  have hsum : Fintype.card n * 2 ^ k ≤ 4 * ∑ ξ : Fin k → Bool, (V ξ).card := by
    calc Fintype.card n * 2 ^ k
        = ∑ _i : n, 2 ^ k := by simp
      _ ≤ ∑ i : n, 4 * (Finset.univ.filter fun ξ : Fin k → Bool => i ∈ V ξ).card :=
          Finset.sum_le_sum fun i _ => hper_i i
      _ = 4 * ∑ i : n, (Finset.univ.filter fun ξ : Fin k → Bool => i ∈ V ξ).card := by
          rw [Finset.mul_sum]
      _ = 4 * ∑ ξ : Fin k → Bool, (V ξ).card := by
          congr 1
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp
  by_contra hnot
  push Not at hnot
  have hlt : ∀ ξ : Fin k → Bool, 4 * (V ξ).card < Fintype.card n := fun ξ => by
    by_contra hle
    push Not at hle
    rcases hnot (V ξ) hle with ⟨i, hi, j, hj, hne⟩
    exact hne (hV_zero ξ i hi j hj)
  have hsum_lt : ∑ ξ : Fin k → Bool, 4 * (V ξ).card < ∑ _ξ : Fin k → Bool, Fintype.card n := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩) ?_
    intro ξ _
    exact hlt ξ
  rw [← Finset.mul_sum] at hsum_lt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, smul_eq_mul] at hsum_lt
  linarith

/-- **Iterated Lemma 38**: For any `t` spiky `N × N` matrices over a field `K` that all vanish on
the diagonal, there is a subset `V` with `N ≤ 4^t * |V|` on which all `t` matrices vanish
identically. -/
theorem exists_zero_principal_submatrix_of_family [Field K] :
    ∀ (t : ℕ) {α : Type*} [Fintype α] (B : Fin t → Matrix α α K),
      (∀ l, IsSpiky (B l)) → (∀ l i, B l i i = 0) →
      ∃ V : Finset α, Fintype.card α ≤ 4 ^ t * V.card ∧
        ∀ l, ∀ i ∈ V, ∀ j ∈ V, B l i j = 0 := by
  intro t
  induction t with
  | zero =>
    intro α _ B _ _
    exact ⟨Finset.univ, by simp, fun l => l.elim0⟩
  | succ t ih =>
    intro α _ B hspiky hdiag
    rcases exists_zero_principal_submatrix_of_diag_zero (B 0) (hspiky 0) (hdiag 0) with
      ⟨V₀, hV₀card, hV₀zero⟩
    let B' : Fin t → Matrix V₀ V₀ K := fun l =>
      (B l.succ).submatrix Subtype.val Subtype.val
    have hB'spiky : ∀ l, IsSpiky (B' l) := fun l => (hspiky l.succ).submatrix _ _
    have hB'diag : ∀ l i, B' l i i = 0 := fun l i => hdiag l.succ i.1
    rcases ih B' hB'spiky hB'diag with ⟨W, hWcard, hWzero⟩
    let V : Finset α := W.map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨V, ?_, ?_⟩
    · have hVcard : V.card = W.card := Finset.card_map _
      have hV₀_eq : Fintype.card V₀ = V₀.card := Fintype.card_coe V₀
      rw [hV₀_eq] at hWcard
      rw [hVcard, pow_succ']
      calc Fintype.card α ≤ 4 * V₀.card := hV₀card
        _ ≤ 4 * (4 ^ t * W.card) := Nat.mul_le_mul_left 4 hWcard
        _ = 4 * 4 ^ t * W.card := by ring
    · intro l i hi j hj
      rcases Finset.mem_map.mp hi with ⟨⟨i', hi'⟩, hiW, rfl⟩
      rcases Finset.mem_map.mp hj with ⟨⟨j', hj'⟩, hjW, rfl⟩
      refine Fin.cases ?_ (fun l' => ?_) l
      · exact hV₀zero i' hi' j' hj'
      · exact hWzero l' ⟨i', hi'⟩ hiW ⟨j', hj'⟩ hjW

end Lemma38

section Theorem37

variable {n K : Type*}

/-- Rank of a square diagonal matrix with all diagonal entries nonzero equals the dimension. -/
private theorem rank_eq_card_of_diag_ne_zero [Fintype n] [Field K]
    (P : Matrix n n K) (hdiag : ∀ i j, P i j ≠ 0 ↔ i = j) :
    P.rank = Fintype.card n := by
  classical
  have hPdiag : P = Matrix.diagonal (fun i => P i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.diagonal_apply_ne _ hij]
      by_contra hne
      exact hij ((hdiag i j).mp hne)
  have hdet : P.det ≠ 0 := by
    rw [hPdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hdiag i i).mpr rfl
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hdet
  have hsurj : Function.Surjective P.mulVecLin := by
    intro y
    refine ⟨P⁻¹.mulVec y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hunit,
      Matrix.one_mulVec]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi]

/-- Rank of a submatrix is at most the rank of the ambient matrix. -/
private theorem rank_submatrix_le [Fintype n] [Field K] {α β : Type*} [Finite α] [Fintype β]
    (M : Matrix n n K) (f : α → n) (g : β → n) :
    (M.submatrix f g).rank ≤ M.rank := by
  classical
  have := Fintype.ofFinite α
  let R : Matrix α n K := Matrix.of fun i j => if j = f i then 1 else 0
  let C : Matrix n β K := Matrix.of fun i j => if i = g j then 1 else 0
  have hfac : M.submatrix f g = (R * M) * C := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, R, C, Matrix.of_apply]
    rw [Finset.sum_eq_single (g j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (f i)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ (f i)) h
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ (g j)) h
  rw [hfac]
  exact (Matrix.rank_mul_le_left (R * M) C).trans (Matrix.rank_mul_le_right R M)

/-- Rank of a finite sum of matrices is at most the sum of their ranks. -/
private theorem rank_sum_le [Fintype n] [Field K] {ι : Type*} (s : Finset ι)
    (A : ι → Matrix n n K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le (A a) (∑ i ∈ s, A i)).trans (Nat.add_le_add_left ih _)

/-- A spiky matrix decomposed into blocks has rank at most the number of its blocks. -/
private theorem rank_le_of_blocks [Fintype n] [Field K] {k : ℕ}
    (S T : Fin k → Set n) (u v : n → K)
    (hS : Pairwise (fun a b => Disjoint (S a) (S b)))
    (_hT : Pairwise (fun a b => Disjoint (T a) (T b)))
    (H : Matrix n n K)
    (hH : ∀ i j, H i j =
      @ite K (∃ l, i ∈ S l ∧ j ∈ T l) (Classical.propDecidable _) (u i * v j) 0) :
    H.rank ≤ k := by
  classical
  let block : Fin k → Matrix n n K := fun l =>
    Matrix.vecMulVec (fun i => if i ∈ S l then u i else 0) (fun j => if j ∈ T l then v j else 0)
  have hsum : H = ∑ l : Fin k, block l := by
    ext i j
    rw [hH i j, Matrix.sum_apply]
    by_cases hex : ∃ l, i ∈ S l ∧ j ∈ T l
    · rcases hex with ⟨l₀, hi, hj⟩
      have hex' : ∃ l, i ∈ S l ∧ j ∈ T l := ⟨l₀, hi, hj⟩
      simp only [hex', ↓reduceIte]
      symm
      rw [Finset.sum_eq_single l₀]
      · simp [block, Matrix.vecMulVec_apply, hi, hj]
      · intro l _ hl
        have hni : i ∉ S l := Set.disjoint_left.mp (hS hl.symm) hi
        simp [block, Matrix.vecMulVec_apply, hni]
      · intro h; exact absurd (Finset.mem_univ l₀) h
    · simp only [hex, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      have hnot : ¬ (i ∈ S l ∧ j ∈ T l) := fun h => hex ⟨l, h⟩
      by_cases hi : i ∈ S l
      · have hj : j ∉ T l := fun hj => hnot ⟨hi, hj⟩
        simp [block, Matrix.vecMulVec_apply, hi, hj]
      · simp [block, Matrix.vecMulVec_apply, hi]
  rw [hsum]
  calc (∑ l : Fin k, block l).rank
      ≤ ∑ l : Fin k, (block l).rank := rank_sum_le Finset.univ block
    _ ≤ ∑ _l : Fin k, 1 := Finset.sum_le_sum fun l _ => Matrix.rank_vecMulVec_le _ _
    _ = k := by simp

/-- **Theorem 37**: General lower-bound framework for spiky rank over an arbitrary field `K`.
Let `M` be an `N × N` matrix over `K` (`N > 0`) and let `s, k, D, γ > 0` satisfy:
1. *(Thinness)* Every `S × T` submatrix with `|S|, |T| ≤ s` has sparsity at most
   `k * (|S| + |T|)`.
2. *(Robust induced matching)* Every matrix `M'` obtained by replacing at most
   `γ * sparsity(M)` entries of `M` by `0` contains a `D × D` generalized permutation submatrix
   (nonzeros exactly along a bijection `π : S ≃ T` with `|S| ≥ D`).

Then `spr^K(M) ≥ min (γ * sparsity(M) / (2 * k * N), (1 / 3) * log₂(D * s / (2 * N)))`. -/
theorem spikyRank_ge_of_thin_and_matching [Fintype n] [Field K]
    (M : Matrix n n K)
    (hN : 0 < Fintype.card n)
    {s k D γ : ℝ} (hs : 0 < s) (hk : 0 < k) (hD : 0 < D) (_hγ : 0 < γ)
    (hthin : ∀ (S T : Finset n), (S.card : ℝ) ≤ s → (T.card : ℝ) ≤ s →
      (sparsity (M.submatrix (Subtype.val : S → n) (Subtype.val : T → n)) : ℝ) ≤
        k * ((S.card : ℝ) + (T.card : ℝ)))
    (hmatch : ∀ M' : Matrix n n K,
      (∀ i j, M' i j = M i j ∨ M' i j = 0) →
      (sparsity (M - M') : ℝ) ≤ γ * (sparsity M : ℝ) →
      ∃ (S T : Finset n) (π : S ≃ T), D ≤ (S.card : ℝ) ∧
        ∀ x y : S, M' x.1 (π y).1 ≠ 0 ↔ x = y) :
    min (γ * (sparsity M : ℝ) / (2 * k * (Fintype.card n : ℝ)))
        (Real.logb 2 (D * s / (2 * (Fintype.card n : ℝ))) / 3) ≤
      (spikyRank M : ℝ) := by
  classical
  set N : ℕ := Fintype.card n with hN_def
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set t : ℕ := spikyRank M with ht_def
  by_contra hlt
  push Not at hlt
  have hlt1 : (t : ℝ) < γ * (sparsity M : ℝ) / (2 * k * (N : ℝ)) :=
    lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 : (t : ℝ) < Real.logb 2 (D * s / (2 * (N : ℝ))) / 3 :=
    lt_of_lt_of_le hlt (min_le_right _ _)
  rcases (spikyRank_le_iff (M := M) (r := t)).mp ht_def.le with ⟨A, hA_spiky, hM_sum⟩
  -- For each `l : Fin t`, decompose `A l` into small-block part `T l` and big-block part `H l`.
  have hdecomp : ∀ l : Fin t,
      ∃ (Tl Hl : Matrix n n K),
        A l = Tl + Hl ∧ IsSpiky Tl ∧
        ((Finset.univ.filter fun p : n × n => M p.1 p.2 ≠ 0 ∧ Tl p.1 p.2 ≠ 0).card : ℝ) ≤
          2 * k * (N : ℝ) ∧
        ((Hl.rank : ℕ) : ℝ) ≤ 2 * (N : ℝ) / s := by
    intro l
    rcases (hA_spiky l).exists_tight_blocky with ⟨m, S, R, u, v, hS, hR, _, _, hAeq⟩
    let isSmall : Fin m → Prop := fun a =>
      (((S a).toFinset.card : ℝ) + ((R a).toFinset.card : ℝ)) ≤ s
    let Tl : Matrix n n K := Matrix.of fun i j =>
      if ∃ a : {a : Fin m // isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1 then u i * v j else 0
    let Hl : Matrix n n K := Matrix.of fun i j =>
      if ∃ a : {a : Fin m // ¬ isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1 then u i * v j else 0
    refine ⟨Tl, Hl, ?_, ?_, ?_, ?_⟩
    · ext i j
      rw [hAeq i j, Matrix.add_apply]
      simp only [Tl, Hl, Matrix.of_apply]
      by_cases hex : ∃ a, i ∈ S a ∧ j ∈ R a
      · rcases hex with ⟨a₀, hi, hj⟩
        have hex' : ∃ a, i ∈ S a ∧ j ∈ R a := ⟨a₀, hi, hj⟩
        by_cases hsm : isSmall a₀
        · have h1 : ∃ a : {a : Fin m // isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1 := ⟨⟨a₀, hsm⟩, hi, hj⟩
          have h2 : ¬ ∃ a : {a : Fin m // ¬ isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1 := by
            rintro ⟨⟨a₁, hnsm⟩, hi₁, _⟩
            have ha : a₀ = a₁ := by
              by_contra hne
              exact Set.disjoint_left.mp (hS hne) hi hi₁
            subst ha; exact hnsm hsm
          simp only [hex', h1, h2, ↓reduceIte, add_zero]
        · have h1 : ¬ ∃ a : {a : Fin m // isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1 := by
            rintro ⟨⟨a₁, hsm₁⟩, hi₁, _⟩
            have ha : a₀ = a₁ := by
              by_contra hne
              exact Set.disjoint_left.mp (hS hne) hi hi₁
            subst ha; exact hsm hsm₁
          have h2 : ∃ a : {a : Fin m // ¬ isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1 := ⟨⟨a₀, hsm⟩, hi, hj⟩
          simp only [hex', h1, h2, ↓reduceIte, zero_add]
      · have h1 : ¬ ∃ a : {a : Fin m // isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1 := by
          rintro ⟨⟨a, _⟩, hi, hj⟩; exact hex ⟨a, hi, hj⟩
        have h2 : ¬ ∃ a : {a : Fin m // ¬ isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1 := by
          rintro ⟨⟨a, _⟩, hi, hj⟩; exact hex ⟨a, hi, hj⟩
        simp only [hex, h1, h2, ↓reduceIte, add_zero]
    · -- `Tl` is spiky via re-indexing `{a : Fin m // isSmall a}` by `Fintype.equivFin`.
      let e := Fintype.equivFin {a : Fin m // isSmall a}
      let B : Matrix n n K := Matrix.of fun i j =>
        @ite K (∃ b : Fin (Fintype.card {a : Fin m // isSmall a}),
          i ∈ S (e.symm b).1 ∧ j ∈ R (e.symm b).1) (Classical.propDecidable _) 1 0
      have hB : IsBlocky B := by
        refine ⟨Fintype.card {a : Fin m // isSmall a},
          fun b => S (e.symm b).1, fun b => R (e.symm b).1, ?_, ?_, fun i j => rfl⟩
        · intro a b hab
          exact hS (fun h => hab (e.symm.injective (Subtype.ext h)))
        · intro a b hab
          exact hR (fun h => hab (e.symm.injective (Subtype.ext h)))
      refine ⟨B, u, v, hB, ?_⟩
      ext i j
      simp only [Tl, B, Matrix.hadamard_apply, Matrix.of_apply, Matrix.vecMulVec_apply]
      have hiff : (∃ a : {a : Fin m // isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1) ↔
          (∃ b : Fin (Fintype.card {a : Fin m // isSmall a}),
            i ∈ S (e.symm b).1 ∧ j ∈ R (e.symm b).1) :=
        ⟨fun ⟨a, ha⟩ => ⟨e a, by simpa using ha⟩, fun ⟨b, hb⟩ => ⟨e.symm b, hb⟩⟩
      by_cases h1 : ∃ a : {a : Fin m // isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1
      · have h2 := hiff.mp h1
        simp only [h1, h2, ↓reduceIte, one_mul]
      · have h2 : ¬ ∃ b : Fin (Fintype.card {a : Fin m // isSmall a}),
            i ∈ S (e.symm b).1 ∧ j ∈ R (e.symm b).1 := fun h => h1 (hiff.mpr h)
        simp only [h1, h2, ↓reduceIte, zero_mul]
    · -- Bound `#{p | M p.1 p.2 ≠ 0 ∧ Tl p.1 p.2 ≠ 0} ≤ 2 k N` using thinness (P1).
      let smallSet : Finset (Fin m) := Finset.univ.filter isSmall
      have hsub :
          (Finset.univ.filter fun p : n × n => M p.1 p.2 ≠ 0 ∧ Tl p.1 p.2 ≠ 0) ⊆
          smallSet.biUnion fun a =>
            ((S a).toFinset ×ˢ (R a).toFinset).filter fun p : n × n => M p.1 p.2 ≠ 0 := by
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        have hTl : Tl p.1 p.2 ≠ 0 := hp'.2
        have hex : ∃ a : {a : Fin m // isSmall a}, p.1 ∈ S a.1 ∧ p.2 ∈ R a.1 := by
          by_contra hnex
          have h0 : Tl p.1 p.2 = 0 := by simp only [Tl, Matrix.of_apply, hnex, ↓reduceIte]
          exact hTl h0
        rcases hex with ⟨⟨a, hsm⟩, hi, hj⟩
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsm⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hp'.1⟩
        · exact Set.mem_toFinset.mpr hi
        · exact Set.mem_toFinset.mpr hj
      have hcard_nat :
          (Finset.univ.filter fun p : n × n => M p.1 p.2 ≠ 0 ∧ Tl p.1 p.2 ≠ 0).card ≤
          ∑ a ∈ smallSet,
            (((S a).toFinset ×ˢ (R a).toFinset).filter fun p : n × n => M p.1 p.2 ≠ 0).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hcard_real :
          ((Finset.univ.filter fun p : n × n => M p.1 p.2 ≠ 0 ∧ Tl p.1 p.2 ≠ 0).card : ℝ) ≤
          ∑ a ∈ smallSet,
            ((((S a).toFinset ×ˢ (R a).toFinset).filter
              fun p : n × n => M p.1 p.2 ≠ 0).card : ℝ) := by
        exact_mod_cast hcard_nat
      have hterm : ∀ a ∈ smallSet,
          ((((S a).toFinset ×ˢ (R a).toFinset).filter fun p : n × n => M p.1 p.2 ≠ 0).card : ℝ) ≤
            k * (((S a).toFinset.card : ℝ) + ((R a).toFinset.card : ℝ)) := by
        intro a ha
        have hsm : isSmall a := (Finset.mem_filter.mp ha).2
        have hSa : ((S a).toFinset.card : ℝ) ≤ s := by
          have : (0 : ℝ) ≤ ((R a).toFinset.card : ℝ) := Nat.cast_nonneg _
          linarith [hsm]
        have hRa : ((R a).toFinset.card : ℝ) ≤ s := by
          have : (0 : ℝ) ≤ ((S a).toFinset.card : ℝ) := Nat.cast_nonneg _
          linarith [hsm]
        have hth := hthin (S a).toFinset (R a).toFinset hSa hRa
        have hsp_eq :
            sparsity (M.submatrix (Subtype.val : (S a).toFinset → n)
              (Subtype.val : (R a).toFinset → n)) =
            (((S a).toFinset ×ˢ (R a).toFinset).filter fun p : n × n => M p.1 p.2 ≠ 0).card := by
          rw [sparsity_eq_card_filter]
          refine Finset.card_bij
            (fun (q : (S a).toFinset × (R a).toFinset) _ => (q.1.1, q.2.1))
            (fun q hq => ?_) (fun q₁ _ q₂ _ h => ?_) (fun p hp => ?_)
          · have hq' : M q.1.1 q.2.1 ≠ 0 := (Finset.mem_filter.mp hq).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩, hq'⟩
          · exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
          · have hp' := Finset.mem_filter.mp hp
            have hprod := Finset.mem_product.mp hp'.1
            exact ⟨(⟨p.1, hprod.1⟩, ⟨p.2, hprod.2⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩, rfl⟩
        rw [← hsp_eq]
        exact hth
      have hS_disj : (smallSet : Set (Fin m)).PairwiseDisjoint (fun a => (S a).toFinset) := by
        intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun x ha hb =>
          Set.disjoint_left.mp (hS hab) (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
      have hR_disj : (smallSet : Set (Fin m)).PairwiseDisjoint (fun a => (R a).toFinset) := by
        intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun x ha hb =>
          Set.disjoint_left.mp (hR hab) (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
      have hsumS : ∑ a ∈ smallSet, (S a).toFinset.card ≤ N := by
        rw [← Finset.card_biUnion hS_disj]
        exact Finset.card_le_univ _
      have hsumR : ∑ a ∈ smallSet, (R a).toFinset.card ≤ N := by
        rw [← Finset.card_biUnion hR_disj]
        exact Finset.card_le_univ _
      have hsumS_r : ∑ a ∈ smallSet, ((S a).toFinset.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hsumS
      have hsumR_r : ∑ a ∈ smallSet, ((R a).toFinset.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hsumR
      calc ((Finset.univ.filter fun p : n × n => M p.1 p.2 ≠ 0 ∧ Tl p.1 p.2 ≠ 0).card : ℝ)
          ≤ ∑ a ∈ smallSet,
              ((((S a).toFinset ×ˢ (R a).toFinset).filter
                fun p : n × n => M p.1 p.2 ≠ 0).card : ℝ) :=
            hcard_real
        _ ≤ ∑ a ∈ smallSet, k * (((S a).toFinset.card : ℝ) + ((R a).toFinset.card : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = k * ((∑ a ∈ smallSet, ((S a).toFinset.card : ℝ)) +
              (∑ a ∈ smallSet, ((R a).toFinset.card : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ k * ((N : ℝ) + (N : ℝ)) := by nlinarith
        _ = 2 * k * (N : ℝ) := by ring
    · -- Bound `Hl.rank ≤ #bigBlocks ≤ 2 N / s`.
      let bigSet : Finset (Fin m) := Finset.univ.filter (fun a => ¬ isSmall a)
      let e := Fintype.equivFin {a : Fin m // ¬ isSmall a}
      have hrank_le : Hl.rank ≤ Fintype.card {a : Fin m // ¬ isSmall a} := by
        refine rank_le_of_blocks (fun b => S (e.symm b).1) (fun b => R (e.symm b).1) u v ?_ ?_ Hl ?_
        · intro a b hab
          exact hS (fun h => hab (e.symm.injective (Subtype.ext h)))
        · intro a b hab
          exact hR (fun h => hab (e.symm.injective (Subtype.ext h)))
        · intro i j
          simp only [Hl, Matrix.of_apply]
          have hiff : (∃ a : {a : Fin m // ¬ isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1) ↔
              (∃ b : Fin (Fintype.card {a : Fin m // ¬ isSmall a}),
                i ∈ S (e.symm b).1 ∧ j ∈ R (e.symm b).1) :=
            ⟨fun ⟨a, ha⟩ => ⟨e a, by simpa using ha⟩, fun ⟨b, hb⟩ => ⟨e.symm b, hb⟩⟩
          by_cases h1 : ∃ a : {a : Fin m // ¬ isSmall a}, i ∈ S a.1 ∧ j ∈ R a.1
          · have h2 := hiff.mp h1
            simp only [h1, h2, ↓reduceIte]
          · have h2 : ¬ ∃ b : Fin (Fintype.card {a : Fin m // ¬ isSmall a}),
                i ∈ S (e.symm b).1 ∧ j ∈ R (e.symm b).1 := fun h => h1 (hiff.mpr h)
            simp only [h1, h2, ↓reduceIte]
      have hcard_eq : Fintype.card {a : Fin m // ¬ isSmall a} = bigSet.card := by
        rw [Fintype.card_subtype]
      have hS_disj : (bigSet : Set (Fin m)).PairwiseDisjoint (fun a => (S a).toFinset) := by
        intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun x ha hb =>
          Set.disjoint_left.mp (hS hab) (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
      have hR_disj : (bigSet : Set (Fin m)).PairwiseDisjoint (fun a => (R a).toFinset) := by
        intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun x ha hb =>
          Set.disjoint_left.mp (hR hab) (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
      have hsumS : ∑ a ∈ bigSet, (S a).toFinset.card ≤ N := by
        rw [← Finset.card_biUnion hS_disj]
        exact Finset.card_le_univ _
      have hsumR : ∑ a ∈ bigSet, (R a).toFinset.card ≤ N := by
        rw [← Finset.card_biUnion hR_disj]
        exact Finset.card_le_univ _
      have hbig_mul : (bigSet.card : ℝ) * s ≤ 2 * (N : ℝ) := by
        calc (bigSet.card : ℝ) * s
            = ∑ _a ∈ bigSet, s := by simp
          _ ≤ ∑ a ∈ bigSet, (((S a).toFinset.card : ℝ) + ((R a).toFinset.card : ℝ)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have hnsm : ¬ isSmall a := (Finset.mem_filter.mp ha).2
              exact le_of_lt (not_le.mp hnsm)
          _ = (∑ a ∈ bigSet, ((S a).toFinset.card : ℝ)) +
                (∑ a ∈ bigSet, ((R a).toFinset.card : ℝ)) := Finset.sum_add_distrib
          _ ≤ (N : ℝ) + (N : ℝ) := by
              have h1 : ∑ a ∈ bigSet, ((S a).toFinset.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsumS
              have h2 : ∑ a ∈ bigSet, ((R a).toFinset.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsumR
              linarith
          _ = 2 * (N : ℝ) := by ring
      have hrank_real : (Hl.rank : ℝ) ≤ (bigSet.card : ℝ) := by
        rw [← hcard_eq]
        exact_mod_cast hrank_le
      exact hrank_real.trans ((le_div_iff₀ hs).mpr hbig_mul)
  choose Tl Hl hA_eq hTl_spiky hTl_supp hHl_rank using hdecomp
  -- Zero out all entries of `M` touched by any `Tl`.
  let M' : Matrix n n K := Matrix.of fun i j =>
    if ∃ l : Fin t, Tl l i j ≠ 0 then 0 else M i j
  have hM'_sub : ∀ i j, M' i j = M i j ∨ M' i j = 0 := by
    intro i j
    simp only [M', Matrix.of_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hM'_diff : (sparsity (M - M') : ℝ) ≤ γ * (sparsity M : ℝ) := by
    have hsub :
        (Finset.univ.filter fun p : n × n => (M - M') p.1 p.2 ≠ 0) ⊆
        (Finset.univ : Finset (Fin t)).biUnion fun l =>
          Finset.univ.filter fun p : n × n => M p.1 p.2 ≠ 0 ∧ Tl l p.1 p.2 ≠ 0 := by
      intro p hp
      have hp' : M p.1 p.2 - M' p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      by_cases hex : ∃ l : Fin t, Tl l p.1 p.2 ≠ 0
      · rcases hex with ⟨l, hl⟩
        have hM'0 : M' p.1 p.2 = 0 := by
          have hex' : ∃ l : Fin t, Tl l p.1 p.2 ≠ 0 := ⟨l, hl⟩
          simp [M', hex']
        have hMne : M p.1 p.2 ≠ 0 := by simpa [hM'0] using hp'
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, hMne, hl⟩⟩
      · have hM'eq : M' p.1 p.2 = M p.1 p.2 := by simp [M', hex]
        exact absurd (by simp [hM'eq]) hp'
    have hcard_nat : sparsity (M - M') ≤
        ∑ l : Fin t,
          (Finset.univ.filter fun p : n × n => M p.1 p.2 ≠ 0 ∧ Tl l p.1 p.2 ≠ 0).card := by
      rw [sparsity_eq_card_filter]
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcard_real : (sparsity (M - M') : ℝ) ≤
        ∑ l : Fin t,
          ((Finset.univ.filter fun p : n × n => M p.1 p.2 ≠ 0 ∧ Tl l p.1 p.2 ≠ 0).card : ℝ) := by
      exact_mod_cast hcard_nat
    have h2kN_pos : (0 : ℝ) < 2 * k * (N : ℝ) := by positivity
    have hbound : (t : ℝ) * (2 * k * (N : ℝ)) < γ * (sparsity M : ℝ) :=
      (lt_div_iff₀ h2kN_pos).mp hlt1
    calc (sparsity (M - M') : ℝ)
        ≤ ∑ l : Fin t,
            ((Finset.univ.filter fun p : n × n => M p.1 p.2 ≠ 0 ∧ Tl l p.1 p.2 ≠ 0).card : ℝ) :=
          hcard_real
      _ ≤ ∑ _l : Fin t, (2 * k * (N : ℝ)) := Finset.sum_le_sum fun l _ => hTl_supp l
      _ = (t : ℝ) * (2 * k * (N : ℝ)) := by simp
      _ ≤ γ * (sparsity M : ℝ) := hbound.le
  -- Obtain the `D × D` generalized permutation submatrix of `M'`.
  rcases hmatch M' hM'_sub hM'_diff with ⟨S₀, T₀, π, hS₀card, hπ⟩
  -- Pull back each `Tl l` along `S₀` and `π`, where all diagonal entries vanish.
  let B : Fin t → Matrix S₀ S₀ K := fun l =>
    (Tl l).submatrix Subtype.val (fun x : S₀ => (π x).1)
  have hB_spiky : ∀ l, IsSpiky (B l) := fun l => (hTl_spiky l).submatrix _ _
  have hB_diag : ∀ l (x : S₀), B l x x = 0 := by
    intro l x
    have hM'ne : M' x.1 (π x).1 ≠ 0 := (hπ x x).mpr rfl
    by_contra hne
    have hex : ∃ l' : Fin t, Tl l' x.1 (π x).1 ≠ 0 := ⟨l, hne⟩
    have h0 : M' x.1 (π x).1 = 0 := by simp [M', hex]
    exact hM'ne h0
  rcases exists_zero_principal_submatrix_of_family t B hB_spiky hB_diag with
    ⟨V, hVcard, hVzero⟩
  -- On `V × π(V)`, `∑ Hl` equals `M'`, which is a diagonal matrix with nonzero diagonal!
  let P : Matrix V V K :=
    (∑ l : Fin t, Hl l).submatrix (fun x : V => x.1.1) (fun y : V => (π y.1).1)
  have hP_eq : ∀ x y : V, P x y = M' x.1.1 (π y.1).1 := by
    intro x y
    have hT0 : ∀ l : Fin t, Tl l x.1.1 (π y.1).1 = 0 := fun l => hVzero l x.1 x.2 y.1 y.2
    have hnex : ¬ ∃ l : Fin t, Tl l x.1.1 (π y.1).1 ≠ 0 := by
      rintro ⟨l, hl⟩; exact hl (hT0 l)
    have hM'eq : M' x.1.1 (π y.1).1 = M x.1.1 (π y.1).1 := by simp [M', hnex]
    rw [hM'eq, hM_sum]
    simp only [P, Matrix.submatrix_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hA_eq l, Matrix.add_apply, hT0 l, zero_add]
  have hP_rank : P.rank = V.card := by
    have hdiag : ∀ x y : V, P x y ≠ 0 ↔ x = y := by
      intro x y
      rw [hP_eq x y, hπ x.1 y.1]
      exact ⟨Subtype.ext, congrArg Subtype.val⟩
    rw [rank_eq_card_of_diag_ne_zero P hdiag, Fintype.card_coe]
  have hV_le_rank : (V.card : ℝ) ≤ (t : ℝ) * (2 * (N : ℝ) / s) := by
    have h1 : P.rank ≤ (∑ l : Fin t, Hl l).rank := rank_submatrix_le _ _ _
    have h2 : (∑ l : Fin t, Hl l).rank ≤ ∑ l : Fin t, (Hl l).rank :=
      rank_sum_le Finset.univ Hl
    have hnat : V.card ≤ ∑ l : Fin t, (Hl l).rank := by
      rw [← hP_rank]; exact h1.trans h2
    have hreal : (V.card : ℝ) ≤ ∑ l : Fin t, ((Hl l).rank : ℝ) := by exact_mod_cast hnat
    calc (V.card : ℝ) ≤ ∑ l : Fin t, ((Hl l).rank : ℝ) := hreal
      _ ≤ ∑ _l : Fin t, (2 * (N : ℝ) / s) := Finset.sum_le_sum fun l _ => hHl_rank l
      _ = (t : ℝ) * (2 * (N : ℝ) / s) := by simp
  -- Combine `D ≤ S₀.card ≤ 4^t * V.card ≤ 4^t * t * (2N / s) ≤ 2^(3t) * (2N / s)`.
  have hS₀_le : (S₀.card : ℝ) ≤ (4 : ℝ) ^ t * (V.card : ℝ) := by
    have h1 : S₀.card ≤ 4 ^ t * V.card := by simpa [Fintype.card_coe] using hVcard
    exact_mod_cast h1
  have ht_le_pow : (t : ℝ) ≤ (2 : ℝ) ^ t := by
    have : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
    exact_mod_cast this
  have hD_le : D ≤ (2 : ℝ) ^ (3 * t) * (2 * (N : ℝ) / s) := by
    have h4t : (4 : ℝ) ^ t * (2 : ℝ) ^ t = (2 : ℝ) ^ (3 * t) := by
      have : (4 : ℝ) ^ t = ((2 : ℝ) ^ 2) ^ t := by norm_num
      rw [this, ← pow_mul, ← pow_add]
      ring_nf
    calc D ≤ (S₀.card : ℝ) := hS₀card
      _ ≤ (4 : ℝ) ^ t * (V.card : ℝ) := hS₀_le
      _ ≤ (4 : ℝ) ^ t * ((t : ℝ) * (2 * (N : ℝ) / s)) := by
          gcongr
      _ ≤ (4 : ℝ) ^ t * ((2 : ℝ) ^ t * (2 * (N : ℝ) / s)) := by
          gcongr
      _ = ((4 : ℝ) ^ t * (2 : ℝ) ^ t) * (2 * (N : ℝ) / s) := by ring
      _ = (2 : ℝ) ^ (3 * t) * (2 * (N : ℝ) / s) := by rw [h4t]
  have hratio_le : D * s / (2 * (N : ℝ)) ≤ (2 : ℝ) ^ (3 * t) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    have hmul : D * s ≤ (2 : ℝ) ^ (3 * t) * (2 * (N : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hD_le hs.le
      have hsimp : (2 : ℝ) ^ (3 * t) * (2 * (N : ℝ) / s) * s =
          (2 : ℝ) ^ (3 * t) * (2 * (N : ℝ)) := by
        field_simp
      linarith
    exact hmul
  have hlog_le : Real.logb 2 (D * s / (2 * (N : ℝ))) ≤ (3 * t : ℝ) := by
    have hpos : (0 : ℝ) < D * s / (2 * (N : ℝ)) := by positivity
    calc Real.logb 2 (D * s / (2 * (N : ℝ)))
        ≤ Real.logb 2 ((2 : ℝ) ^ (3 * t)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hratio_le
      _ = ((3 * t : ℕ) : ℝ) := Real.logb_pow (b := 2) (x := 2) (k := 3 * t) |> fun h => by
          rw [h, Real.logb_self_eq_one (by norm_num), mul_one]
      _ = (3 * t : ℝ) := by push_cast; ring
  linarith

end Theorem37

end Papers.lipics_icalp_2026_106
