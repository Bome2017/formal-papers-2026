module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjan Cornelissen, Nikhil S. Mande, Nithish
   Raja, "Subcube Stifling", arXiv:2607.04850, https://arxiv.org/abs/2607.04850. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import Papers.arxiv_2607_04850.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Tactic
import Papers.arxiv_2607_04850.DualAndSpectral
import Papers.arxiv_2607_04850.LinearCodes

/-!
# Binary Covering Arrays and Orthogonal Arrays

This module formalizes Section 5.3 of Arjan Cornelissen, Nikhil S. Mande, and Nithish Raja,
*Subcube Stifling* (`arXiv:2607.04850`).

## Main results

* `Papers.arxiv_2607_04850.support_isBinaryCoveringArray`,
  `Papers.arxiv_2607_04850.support_isMatrixBinaryCoveringArray`: Claim 5.12 (`claim:supp_is_CA`).
* `Papers.arxiv_2607_04850.isBinaryOrthogonalArray_of_isBinaryCoveringArray_xorClosed`: Claim
  5.14 (`claim:linear_supp_is_OA`).
* `Papers.arxiv_2607_04850.linearCode_isBinaryOrthogonalArray`,
  `Papers.arxiv_2607_04850.linearCode_isMatrixBinaryOrthogonalArray`,
  `Papers.arxiv_2607_04850.linearCode_dualDist_of_isBinaryOrthogonalArray`: Theorem 5.15
  (`thm:linear_code_equals_OA`, Hedayat–Sloane–Stufken Theorem 4.6).
* `Papers.arxiv_2607_04850.approxDegree_ge_of_isBinaryOrthogonalArray`,
  `Papers.arxiv_2607_04850.subcubeStiflingNumber_le_approxDegree_of_linear_OA`: Corollary 5.16
  (`cor:adeg_lower_bound_OA`) in both general nonlinear and linear forms.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2607_04850

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ### Section 5.3: Binary covering arrays and binary orthogonal arrays -/

/-- **Claim 5.12 (`claim:supp_is_CA`)**: the support of any Boolean function `f` with `μ(f) ≥ k ≥ 1`
is a binary covering array of strength `k`. -/
theorem support_isBinaryCoveringArray {n k : ℕ} {f : BooleanFunction n}
    (hk : 1 ≤ k) (hmu : k ≤ subcubeStiflingNumber f) :
    IsBinaryCoveringArray (Finset.univ.filter fun x => f x = true) k := by
  have hstif := isSubcubeStifled_of_pos_le_subcubeStiflingNumber hk hmu
  intro S hS b
  obtain ⟨c, hc⟩ := hstif S hS.le b
  refine ⟨patchString S b c, ?_, fun i => patchString_of_mem i.2⟩
  simp only [mem_filter, mem_univ, true_and]
  have h1 := congrFun hc b
  simpa [restrictOutside_apply, pointIndicator_self] using h1

/-- Matrix form of **Claim 5.12 (`claim:supp_is_CA`)**. -/
theorem support_isMatrixBinaryCoveringArray {n k : ℕ} {f : BooleanFunction n}
    (hk : 1 ≤ k) (hmu : k ≤ subcubeStiflingNumber f) :
    let supp := Finset.univ.filter fun x => f x = true
    IsMatrixBinaryCoveringArray (fun (r : supp) (i : Fin n) => r.1 i) k := by
  intro supp S hS b
  obtain ⟨x, hx, hxb⟩ := support_isBinaryCoveringArray hk hmu S hS b
  exact ⟨⟨x, hx⟩, hxb⟩

/-- **Claim 5.14 (`claim:linear_supp_is_OA`)**: every XOR-closed binary covering array of
strength `k` is a binary orthogonal array of strength `k`. -/
theorem isBinaryOrthogonalArray_of_isBinaryCoveringArray_xorClosed {n k : ℕ}
    {R : Finset (BitString n)}
    (hxor : ∀ x ∈ R, ∀ y ∈ R, (fun i => x i ^^ y i) ∈ R)
    (hCA : IsBinaryCoveringArray R k) :
    ∃ lam : ℕ, IsBinaryOrthogonalArray R k lam := by
  have hsame : ∀ (S : Finset (Fin n)), #S = k → ∀ b : S → Bool,
      #(R.filter fun x => ∀ i : S, x i.1 = b i) =
      #(R.filter fun x => ∀ i : S, x i.1 = false) := by
    intro S hS b
    obtain ⟨x₀, hx₀R, hx₀b⟩ := hCA S hS b
    refine Finset.card_bij (fun x _ => fun i => x i ^^ x₀ i) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxR, hxb⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hxor x hxR x₀ hx₀R, fun i => ?_⟩
      dsimp only
      rw [hxb i, hx₀b i]; cases b i <;> decide
    · intro x₁ _ x₂ _ h
      funext i; have hi := congrFun h i
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> cases h0 : x₀ i <;> simp_all
    · intro y hy
      obtain ⟨hyR, hy0⟩ := mem_filter.mp hy
      refine ⟨fun i => y i ^^ x₀ i, ?_, funext fun i => by
        dsimp only; cases y i <;> cases x₀ i <;> rfl⟩
      refine mem_filter.mpr ⟨hxor y hyR x₀ hx₀R, fun i => ?_⟩
      dsimp only
      rw [hy0 i, hx₀b i]; simp
  have hsum_lam : ∀ (S : Finset (Fin n)), #S = k →
      #(R.filter fun x => ∀ i : S, x i.1 = false) * 2 ^ k = #R := by
    intro S hS
    have hpart : R = (Finset.univ : Finset (S → Bool)).biUnion
        fun b => R.filter fun x => ∀ i : S, x i.1 = b i := by
      ext x; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun hx => ⟨fun i => x i.1, hx, fun _ => rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
    have hdisj : ((Finset.univ : Finset (S → Bool)) : Set (S → Bool)).PairwiseDisjoint
        fun b => R.filter fun x => ∀ i : S, x i.1 = b i := by
      intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2
      exact hne (funext fun i => ((mem_filter.mp h1).2 i).symm.trans ((mem_filter.mp h2).2 i))
    have hcard := congrArg Finset.card hpart
    rw [card_biUnion hdisj] at hcard
    rw [hcard, sum_congr rfl fun b _ => hsame S hS b, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, hS, smul_eq_mul, mul_comm]
  refine ⟨#R / 2 ^ k, fun S hS b => ?_⟩
  rw [hsame S hS b, ← hsum_lam S hS, Nat.mul_div_cancel _ (by positivity)]

/-- **Theorem 5.15 (`thm:linear_code_equals_OA`, Hedayat–Sloane–Stufken Thm 4.6, forward)**:
the codewords of a binary linear code `S ≤ (Fin n → ZMod 2)` form a binary orthogonal array of
every strength `k < d(S^⊥)` (in particular `k = d(S^⊥) - 1` when `S ≠ ⊤`). -/
theorem linearCode_isBinaryOrthogonalArray {n k : ℕ}
    (S : TauCeti.LinearCode (ZMod 2) (Fin n)) (hk : (k : ℕ∞) < codeDist S.euclideanDual) :
    ∃ lam : ℕ, IsBinaryOrthogonalArray
      (Finset.univ.filter fun x : BitString n => codeIndicator S x = true) k lam := by
  let R := Finset.univ.filter fun x : BitString n => codeIndicator S x = true
  have hxor : ∀ x ∈ R, ∀ y ∈ R, (fun i => x i ^^ y i) ∈ R := by
    intro x hx y hy
    simp only [R, mem_filter, mem_univ, true_and, codeIndicator_eq_true_iff] at hx hy ⊢
    rw [bitStringEquivZMod2_add]
    exact S.add_mem hx hy
  have hCA : IsBinaryCoveringArray R k := by
    intro T hT b
    have hsurj := codeProj_surjective_of_card_lt_dualDist S T (hT.symm ▸ hk)
    obtain ⟨⟨v, hvS⟩, hvb⟩ := hsurj (fun i => if b i then 1 else 0)
    refine ⟨(bitStringEquivZMod2 n).symm v, ?_, fun i => ?_⟩
    · simp only [R, mem_filter, mem_univ, true_and, codeIndicator_eq_true_iff,
        Equiv.apply_symm_apply]
      exact hvS
    · have := congrFun hvb i
      simp only [codeProj_apply] at this
      rw [bitStringEquivZMod2_symm_apply, this]
      cases b i <;> decide
  exact isBinaryOrthogonalArray_of_isBinaryCoveringArray_xorClosed hxor hCA

/-- Matrix form of **Theorem 5.15 (`thm:linear_code_equals_OA`, forward)**. -/
theorem linearCode_isMatrixBinaryOrthogonalArray {n k : ℕ}
    (S : TauCeti.LinearCode (ZMod 2) (Fin n)) (hk : (k : ℕ∞) < codeDist S.euclideanDual) :
    let supp := Finset.univ.filter fun x : BitString n => codeIndicator S x = true
    ∃ lam : ℕ, IsMatrixBinaryOrthogonalArray (fun (r : supp) (i : Fin n) => r.1 i) k lam := by
  intro supp
  obtain ⟨lam, hOA⟩ := linearCode_isBinaryOrthogonalArray S hk
  refine ⟨lam, fun T hT u => ?_⟩
  rw [← hOA T hT u]
  refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
  · intro r hr
    exact mem_filter.mpr ⟨r.2, (mem_filter.mp hr).2⟩
  · intro r₁ _ r₂ _ h
    exact Subtype.ext h
  · intro x hx
    obtain ⟨hx_supp, hxu⟩ := mem_filter.mp hx
    exact ⟨⟨x, hx_supp⟩, mem_filter.mpr ⟨mem_univ _, hxu⟩, rfl⟩

/-- **Theorem 5.15 (`thm:linear_code_equals_OA`, Hedayat–Sloane–Stufken Thm 4.6, converse)**:
if the rows of a nonempty XOR-closed set `R` form a binary orthogonal array of strength `k ≤ n`
(corresponding to a binary linear code `S`), then `d(S^⊥) ≥ k + 1`; and if `k` is the maximum
strength (and `S ≠ ⊤`), then `d(S^⊥) = k + 1`. -/
theorem linearCode_dualDist_of_isBinaryOrthogonalArray {n k lam : ℕ} (hkn : k ≤ n)
    {R : Finset (BitString n)} (hR : R.Nonempty)
    (hxor : ∀ x ∈ R, ∀ y ∈ R, (fun i => x i ^^ y i) ∈ R)
    (hOA : IsBinaryOrthogonalArray R k lam) :
    ∃ S : TauCeti.LinearCode (ZMod 2) (Fin n),
      (∀ x : BitString n, x ∈ R ↔ bitStringEquivZMod2 n x ∈ S) ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ codeDist S.euclideanDual ∧
      (S ≠ ⊤ → (¬ ∃ lam', IsBinaryOrthogonalArray R (k + 1) lam') →
        codeDist S.euclideanDual = (k + 1 : ℕ)) := by
  let S : TauCeti.LinearCode (ZMod 2) (Fin n) :=
    { carrier := {v | (bitStringEquivZMod2 n).symm v ∈ R}
      add_mem' := fun {u v} hu hv => by
        change (bitStringEquivZMod2 n).symm (u + v) ∈ R
        rw [bitStringEquivZMod2_symm_add]
        exact hxor _ hu _ hv
      zero_mem' := by
        obtain ⟨x, hx⟩ := hR
        have h0 : (fun i => x i ^^ x i) = fun _ => false := funext fun i => by cases x i <;> decide
        have hmem : (fun _ => false) ∈ R := h0 ▸ hxor x hx x hx
        have hsymm : (bitStringEquivZMod2 n).symm 0 = fun _ => false := funext fun i => by
          simp [bitStringEquivZMod2_symm_apply]
        simpa [hsymm] using hmem
      smul_mem' := fun c {v} hv => by
        have hc : c = 0 ∨ c = 1 := by
          have h : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
          exact h c
        rcases hc with rfl | rfl
        · rw [zero_smul]
          obtain ⟨x, hx⟩ := hR
          have h0 : (fun i => x i ^^ x i) = fun _ => false := funext fun i => by
            cases x i <;> decide
          have hmem : (fun _ => false) ∈ R := h0 ▸ hxor x hx x hx
          have hsymm : (bitStringEquivZMod2 n).symm 0 = fun _ => false := funext fun i => by
            simp [bitStringEquivZMod2_symm_apply]
          simpa [hsymm] using hmem
        · simpa using hv }
  have hmem : ∀ x : BitString n, x ∈ R ↔ bitStringEquivZMod2 n x ∈ S := fun x => by
    change x ∈ R ↔ (bitStringEquivZMod2 n).symm (bitStringEquivZMod2 n x) ∈ R
    simp
  have hlam_pos : 0 < lam := by
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa using hkn)
    obtain ⟨x, hxR⟩ := hR
    have hc := hOA T hT (fun i => x i.1)
    have hpos : 0 < #(R.filter fun y => ∀ i : T, y i.1 = x i.1) :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hxR, fun _ => rfl⟩⟩
    omega
  have hge : ((k + 1 : ℕ) : ℕ∞) ≤ codeDist S.euclideanDual := by
    rw [le_codeDist_iff]
    intro y hyD hy0
    by_contra hlt
    have hle : hammingNorm y ≤ k := by omega
    let supp : Finset (Fin n) := Finset.univ.filter fun i => y i ≠ 0
    have hsupp_card : #supp ≤ k := hle
    obtain ⟨T, hsuppT, hTk⟩ : ∃ T : Finset (Fin n), supp ⊆ T ∧ #T = k := by
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (s := suppᶜ)
        (n := k - #supp) (by rw [card_compl, Fintype.card_fin]; omega)
      refine ⟨supp ∪ U, subset_union_left, ?_⟩
      have hdisj : Disjoint supp U := disjoint_compl_right.mono_right hUsub
      rw [card_union_of_disjoint hdisj, hUcard, Nat.add_sub_of_le hsupp_card]
    have hsurj : Function.Surjective (codeProj S T) := by
      intro z
      let b : T → Bool := fun i => decide (z i ≠ 0)
      have hpos : 0 < #(R.filter fun x => ∀ i : T, x i.1 = b i) := by
        rw [hOA T hTk b]; exact hlam_pos
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      obtain ⟨hxR, hxb⟩ := mem_filter.mp hx
      refine ⟨⟨bitStringEquivZMod2 n x, (hmem x).mp hxR⟩, funext fun i => ?_⟩
      rw [codeProj_apply]
      dsimp only
      rw [bitStringEquivZMod2_apply, hxb i]
      dsimp [b]
      have hz2 : ∀ a : ZMod 2, (if decide (a ≠ 0) then (1 : ZMod 2) else 0) = a := by decide
      exact hz2 (z i)
    have hy0' := (codeProj_surjective_iff S T).mp hsurj y hyD fun i hiT => by
      by_contra hne
      exact hiT (hsuppT (mem_filter.mpr ⟨mem_univ i, hne⟩))
    exact hy0 hy0'
  refine ⟨S, hmem, hge, fun hSne hmax => ?_⟩
  apply le_antisymm _ hge
  by_contra hgt
  have hlt : ((k + 1 : ℕ) : ℕ∞) < codeDist S.euclideanDual := lt_of_not_ge hgt
  obtain ⟨lam', hOA'⟩ := linearCode_isBinaryOrthogonalArray S hlt
  have hReq : (Finset.univ.filter fun x : BitString n => codeIndicator S x = true) = R := by
    ext x; simp [codeIndicator_eq_true_iff, hmem]
  rw [hReq] at hOA'
  exact hmax ⟨lam', hOA'⟩

/-- **Corollary 5.16 (`cor:adeg_lower_bound_OA`, general nonlinear binary OA)**:
for ANY (not necessarily linear) binary orthogonal array `R` of strength `k ≤ n` with
`R.Nonempty` and `R ≠ Finset.univ`, and any `ε < 1 / 2`, `k + 1 ≤ adeg_ε(I_R)`. -/
theorem approxDegree_ge_of_isBinaryOrthogonalArray {n k lam : ℕ} (hkn : k ≤ n)
    {R : Finset (BitString n)} (hR : R.Nonempty) (hRne : R ≠ Finset.univ)
    (hOA : IsBinaryOrthogonalArray R k lam) {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    k + 1 ≤ approxDegree ε (fun x => decide (x ∈ R)) := by
  let f : BooleanFunction n := fun x => decide (x ∈ R)
  have hR_pos : 0 < #R := card_pos.mpr hR
  have hR_lt : #R < 2 ^ n := by
    have hlt : #R < Fintype.card (BitString n) :=
      Finset.card_lt_card ⟨subset_univ R, fun h => hRne (subset_antisymm (subset_univ R) h)⟩
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hlt
  have hsub_ne : (2 : ℝ) ^ n - (#R : ℝ) ≠ 0 := by
    have : (#R : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hR_lt
    linarith
  let ρ : ℝ := (#R : ℝ) / (2 : ℝ) ^ n
  have hρ_lt : ρ < 1 := by
    dsimp [ρ]; rw [div_lt_one (by positivity)]; exact_mod_cast hR_lt
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  let ψ : BitString n → ℝ := fun x =>
    (1 / (2 * (1 - ρ))) * ((bitVal ℝ (f x)) / (#R : ℝ) - 1 / (2 : ℝ) ^ n)
  have hL1 : ∑ x : BitString n, |ψ x| = 1 := by
    rw [← sum_add_sum_compl R]
    have h1 : ∑ x ∈ R, |ψ x| = 1 / 2 := by
      have hterm : ∀ x ∈ R, |ψ x| = (1 / (2 * (1 - ρ))) * (1 / (#R : ℝ) - 1 / (2 : ℝ) ^ n) := by
        intro x hx
        have hfx : f x = true := by simp [f, hx]
        simp only [ψ, hfx, bitVal_true]
        rw [abs_of_nonneg]
        refine mul_nonneg (by positivity) ?_
        have hle : (#R : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hR_lt.le
        have : 1 / (2 : ℝ) ^ n ≤ 1 / (#R : ℝ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr hR_pos) hle
        linarith
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      have hR0 : (#R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
      have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
      dsimp [ρ] at h1ρ_pos ⊢
      field_simp [h1ρ_pos.ne', hR0, h20, hsub_ne]
    have h2 : ∑ x ∈ Rᶜ, |ψ x| = 1 / 2 := by
      have hterm : ∀ x ∈ Rᶜ, |ψ x| = (1 / (2 * (1 - ρ))) * (1 / (2 : ℝ) ^ n) := by
        intro x hx
        have hfx : f x = false := by simp [f, mem_compl.mp hx]
        simp only [ψ, hfx, bitVal_false, zero_div, zero_sub, mul_neg, abs_neg]
        rw [abs_of_nonneg (by positivity)]
      rw [sum_congr rfl hterm, sum_const, card_compl, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hR_lt.le]
      have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
      dsimp [ρ] at h1ρ_pos ⊢
      push_cast
      field_simp [h1ρ_pos.ne', h20, hsub_ne]
    linarith
  have hcorr : (ε : ℝ) < ∑ x : BitString n, ψ x * bitVal ℝ (f x) := by
    have heq : ∑ x : BitString n, ψ x * bitVal ℝ (f x) = 1 / 2 := by
      rw [← sum_add_sum_compl R]
      have h0 : ∑ x ∈ Rᶜ, ψ x * bitVal ℝ (f x) = 0 :=
        sum_eq_zero fun x hx => by simp [f, mem_compl.mp hx]
      rw [h0, add_zero]
      have hterm : ∀ x ∈ R, ψ x * bitVal ℝ (f x) =
          (1 / (2 * (1 - ρ))) * (1 / (#R : ℝ) - 1 / (2 : ℝ) ^ n) := fun x hx => by
        simp [ψ, f, hx]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      have hR0 : (#R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
      have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
      dsimp [ρ] at h1ρ_pos ⊢
      field_simp [h1ρ_pos.ne', hR0, h20, hsub_ne]
    linarith
  have hphd : ∀ T : Finset (Fin n), #T ≤ k → ∑ x : BitString n, ψ x * chi ℝ T x = 0 := by
    intro T hT
    have hsum_split : ∑ x : BitString n, ψ x * chi ℝ T x =
        (1 / (2 * (1 - ρ))) *
          ((1 / (#R : ℝ)) * ∑ x ∈ R, chi ℝ T x -
            (1 / (2 : ℝ) ^ n) * ∑ x : BitString n, chi ℝ T x) := by
      have hRsum : ∑ x : BitString n, bitVal ℝ (f x) * chi ℝ T x = ∑ x ∈ R, chi ℝ T x := by
        rw [← sum_add_sum_compl R]
        have h0 : ∑ x ∈ Rᶜ, bitVal ℝ (f x) * chi ℝ T x = 0 :=
          sum_eq_zero fun x hx => by simp [f, mem_compl.mp hx]
        rw [h0, add_zero]
        refine sum_congr rfl fun x hx => by simp [f, hx]
      calc ∑ x : BitString n, ψ x * chi ℝ T x
          = (1 / (2 * (1 - ρ))) *
              ((1 / (#R : ℝ)) * ∑ x, bitVal ℝ (f x) * chi ℝ T x -
                (1 / (2 : ℝ) ^ n) * ∑ x, chi ℝ T x) := by
            simp_rw [mul_sub, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun x _ => by dsimp [ψ]; ring
        _ = _ := by rw [hRsum]
    rw [hsum_split]
    rcases Finset.eq_empty_or_nonempty T with rfl | hTne
    · simp only [chi_empty, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      have hR0 : (#R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
      have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hR0, h20]; ring
    · have hchi_all : ∑ x : BitString n, chi ℝ T x = 0 := by
        have h := expect_chi_mul_chi (∅ : Finset (Fin n)) T
        simp only [chi_empty, one_mul, Finset.expect_eq_sum_div_card] at h
        have hne : (∅ : Finset (Fin n)) ≠ T := hTne.ne_empty.symm
        simp only [hne, ↓reduceIte] at h
        have hc : (Fintype.card (BitString n) : ℝ) ≠ 0 := by simp
        exact (div_eq_zero_iff.mp h).resolve_right hc
      have hchi_R : ∑ x ∈ R, chi ℝ T x = 0 := by
        obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (s := Tᶜ) (n := k - #T)
          (by rw [card_compl, Fintype.card_fin]; omega)
        let S : Finset (Fin n) := T ∪ U
        have hdisj : Disjoint T U := disjoint_compl_right.mono_right hUsub
        have hScard : #S = k := by
          rw [card_union_of_disjoint hdisj, hUcard, Nat.add_sub_of_le hT]
        have hTS : T ⊆ S := subset_union_left
        have hpart : R = (Finset.univ : Finset (S → Bool)).biUnion
            fun b => R.filter fun x => ∀ i : S, x i.1 = b i := by
          ext x; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨fun hx => ⟨fun i => x i.1, hx, fun _ => rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
        have hdisj_b : ((Finset.univ : Finset (S → Bool)) : Set (S → Bool)).PairwiseDisjoint
            fun b => R.filter fun x => ∀ i : S, x i.1 = b i := by
          intro b₁ _ b₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x h1 h2
          exact hne (funext fun i => ((mem_filter.mp h1).2 i).symm.trans ((mem_filter.mp h2).2 i))
        rw [hpart, sum_biUnion hdisj_b]
        have hfiber : ∀ b : S → Bool,
            ∑ x ∈ R.filter (fun x => ∀ i : S, x i.1 = b i), chi ℝ T x =
              (lam : ℝ) * ∏ i : T, signVal (b ⟨i.1, hTS i.2⟩) := by
          intro b
          have hconst : ∀ x ∈ R.filter (fun x => ∀ i : S, x i.1 = b i),
              chi ℝ T x = ∏ i : T, signVal (b ⟨i.1, hTS i.2⟩) := by
            intro x hx
            rw [chi_eq_prod_signVal, ← Finset.prod_coe_sort T]
            exact prod_congr rfl fun i _ => congrArg signVal ((mem_filter.mp hx).2 ⟨i.1, hTS i.2⟩)
          rw [sum_congr rfl hconst, sum_const, hOA S hScard b, nsmul_eq_mul]
        rw [sum_congr rfl fun b _ => hfiber b, ← mul_sum]
        have hprod0 : ∑ b : S → Bool, ∏ i : T, signVal (b ⟨i.1, hTS i.2⟩) = 0 := by
          have hrew : ∀ b : S → Bool,
              ∏ i : T, signVal (b ⟨i.1, hTS i.2⟩) =
              ∏ j : S, if j.1 ∈ T then signVal (b j) else 1 := by
            intro b
            rw [Finset.prod_ite, prod_const_one, mul_one]
            refine Finset.prod_bij (fun i _ => ⟨i.1, hTS i.2⟩) ?_ ?_ ?_ ?_
            · intro i _; exact mem_filter.mpr ⟨mem_univ _, i.2⟩
            · intro i₁ _ i₂ _ h; exact Subtype.ext (congrArg (fun u : S => u.1) h)
            · intro j hj; exact ⟨⟨j.1, (mem_filter.mp hj).2⟩, mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [sum_congr rfl fun b _ => hrew b,
            ← Fintype.prod_sum fun (j : S) (c : Bool) => if j.1 ∈ T then signVal c else (1 : ℝ)]
          obtain ⟨i₀, hi₀⟩ := hTne
          refine Finset.prod_eq_zero (i := (⟨i₀, hTS hi₀⟩ : S)) (mem_univ _) ?_
          simp [hi₀, signVal]
        rw [hprod0, mul_zero]
      rw [hchi_R, hchi_all]; ring
  have hgt := dual_witness_lower_bound (d := k) hL1 hcorr hphd
  omega

/-- **Corollary 5.16 (`cor:adeg_lower_bound_OA`, linear OA form)**:
for every nonempty XOR-closed binary orthogonal array `R`, `μ(I_R) ≤ adeg_{1/3}(I_R)`. -/
theorem subcubeStiflingNumber_le_approxDegree_of_linear_OA {n k lam : ℕ} (hkn : k ≤ n)
    {R : Finset (BitString n)} (hR : R.Nonempty)
    (hxor : ∀ x ∈ R, ∀ y ∈ R, (fun i => x i ^^ y i) ∈ R)
    (hOA : IsBinaryOrthogonalArray R k lam) :
    subcubeStiflingNumber (fun x => decide (x ∈ R)) ≤
      approxDegree (1 / 3) (fun x => decide (x ∈ R)) := by
  obtain ⟨S, hmem, -, -⟩ := linearCode_dualDist_of_isBinaryOrthogonalArray hkn hR hxor hOA
  have hf : (fun x : BitString n => decide (x ∈ R)) = affineCodeIndicator 0 S := by
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_iff, affineCodeIndicator_eq_true_iff, sub_zero]
    exact hmem x
  rw [hf]
  exact subcubeStiflingNumber_le_approxDegree_affineCodeIndicator 0 S

end Papers.arxiv_2607_04850
