module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Lower Bounds and Separations for Torus Polynomials", lipics-itcs-2026-88, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.88. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.lipics_itcs_2026_88.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_88.Duality

/-!
# Lower Bounds and Separations for Torus Polynomials — Nullspace Basis & $\mathrm{AND}_n$ Bounds

Formalization of Section 4 of Vaibhav Krishan and Sundar Vishwanathan, *Lower Bounds and
Separations for Torus Polynomials* (ITCS 2026, LIPIcs, doi:10.4230/LIPIcs.ITCS.2026.88),
together with Theorem 6, Lemma 17, and Theorem 18, built on the canonical torus-polynomial carriers
in `PaperLib.Computability.Circuit.{TorusPolynomial, ACC0TorusDegree}`.

## Main results

- `inclMatrix_mul_constr4Matrix`, `linearIndependent_col_constr4Matrix`,
  `mem_nullspace_inclMatrix_iff`, `claim_15`: Construction 4 matrix $B(n, d)$ forms a basis of
  $\mathrm{nullspace}(M(n, d))$ (Claim 15).
- `theorem_6_exact`, `theorem_6_min_bound`, `theorem_6`, `theorem_6_torusDeg`:
  $\Omega(\log(1/\varepsilon))$ degree lower bound for torus polynomials approximating
  $\mathrm{AND}_n$ (Theorem 6).
- `lemma_17_logb`, `lemma_17`, `lemma_17_inv_20n`: $O(\log^2(n/\varepsilon))$ upper bound on
  $\overline{\deg}_\varepsilon(\mathrm{AND}_n)$ instantiating
  `PaperLib.TorusPolynomial.torusDegree_andBool_le_logb_sq` (Lemma 17).
- `theorem_18_and`, `theorem_18_maj_two_pow`, `theorem_18_maj_infinitely_many`,
  `theorem_18_upper`, `theorem_18_upper_sym`: tight threshold at $\varepsilon = 2^{-(n+1)}$
  (Theorem 18).
-/

public section

namespace Papers.lipics_itcs_2026_88

open PaperLib PaperLib.TorusPolynomial Cslib Cslib.BitString
open scoped BigOperators Matrix

/-! ### Section 1: Claim 15 — Basis of $\mathrm{nullspace}(M(n, d))$ -/

private lemma tailAfter_eq {n : ℕ} (d : ℕ) (T : Finset (Fin n)) :
    tailAfter d T = ((T.sort (· ≤ ·)).drop (d + 1)).toFinset := rfl

private lemma constr4Matrix_eq (n d : ℕ) (S : Finset (Fin n))
    (T : {S : Finset (Fin n) // d < S.card}) :
    constr4Matrix n d S T =
      if S ⊆ T.1 ∧ tailAfter d T.1 ⊆ S then (-1 : ℝ) ^ (S.card + T.1.card) else 0 := rfl

private lemma targetVec_eq {n : ℕ} (f : BooleanFunction n) (Z : BitString n → ℤ)
    (T : Finset (Fin n)) :
    targetVec f Z T = (Z (setToBitString T) : ℝ) + bitVal ℝ (f (setToBitString T)) / 2 := rfl

private lemma symTargetVec_eq {n : ℕ} (f : Fin (n + 1) → Bool) (Z : Fin (n + 1) → ℤ)
    (i : Fin (n + 1)) :
    symTargetVec f Z i = (Z i : ℝ) + bitVal ℝ (f i) / 2 := rfl

private lemma l1Norm_eq {ι : Type*} [Fintype ι] (γ : ι → ℝ) :
    l1Norm γ = ∑ i : ι, |γ i| := rfl

private lemma majSym_eq (n : ℕ) (i : Fin (n + 1)) :
    majSym n i = decide (n ≤ 2 * i.val) := rfl

private lemma tailAfter_subset {n : ℕ} (d : ℕ) (T : Finset (Fin n)) : tailAfter d T ⊆ T := by
  intro x hx
  rw [tailAfter_eq, List.mem_toFinset] at hx
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx)

private lemma card_tailAfter {n : ℕ} (d : ℕ) (T : Finset (Fin n)) :
    (tailAfter d T).card = T.card - (d + 1) := by
  rw [tailAfter_eq, List.toFinset_card_of_nodup (T.sort_nodup (· ≤ ·)).drop,
    List.length_drop, Finset.length_sort]

private lemma card_sdiff_tailAfter {n : ℕ} {d : ℕ} {T : Finset (Fin n)} (hT : d < T.card) :
    (T \ tailAfter d T).card = d + 1 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (tailAfter_subset d T), card_tailAfter]
  omega

private lemma sum_powerset_neg_one_pow_card_real {α : Type*} [DecidableEq α] (D : Finset α) :
    ∑ U ∈ D.powerset, (-1 : ℝ) ^ U.card = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x s hx _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcancel : ∑ U ∈ s.powerset, (-1 : ℝ) ^ (insert x U).card =
            - ∑ U ∈ s.powerset, (-1 : ℝ) ^ U.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          rw [Finset.card_insert_of_notMem (fun h ↦ hx (Finset.mem_powerset.mp hU h)), pow_succ]
          ring
        rw [hcancel, add_neg_cancel,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty x s)]
      · intro U₁ hU₁ U₂ hU₂ heq
        have hx1 : x ∉ U₁ := fun h ↦ hx (Finset.mem_powerset.mp hU₁ h)
        have hx2 : x ∉ U₂ := fun h ↦ hx (Finset.mem_powerset.mp hU₂ h)
        simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using
          congrArg (fun V ↦ V.erase x) heq
    · rw [Finset.disjoint_left]
      intro U hU hUimg
      rcases Finset.mem_image.mp hUimg with ⟨V, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hU (Finset.mem_insert_self x V))

private lemma constr4Matrix_diag (n d : ℕ) (T : {S : Finset (Fin n) // d < S.card}) :
    constr4Matrix n d T.1 T = 1 := by
  rw [constr4Matrix_eq,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨Finset.Subset.rfl, tailAfter_subset d T.1⟩ h,
    ← two_mul, pow_mul]
  norm_num

/-- Product identity $M(n, d) B(n, d) = 0$ (Claim 15). -/
theorem inclMatrix_mul_constr4Matrix (n d : ℕ) :
    inclusionMatrix n d * constr4Matrix n d = 0 := by
  ext R T
  simp only [inclusionMatrix_mul_apply, constr4Matrix_eq, Matrix.zero_apply]
  by_cases hRT : R.1 ⊆ T.1
  · let A : Finset (Fin n) := R.1 ∪ tailAfter d T.1
    have hAT : A ⊆ T.1 := Finset.union_subset hRT (tailAfter_subset d T.1)
    let D : Finset (Fin n) := T.1 \ A
    have hD_ne : D ≠ ∅ := by
      intro hDe
      have hTA : T.1 ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hDe
      have hsub : T.1 \ tailAfter d T.1 ⊆ R.1 := fun x hx ↦ by
        rcases Finset.mem_sdiff.mp hx with ⟨hxT, hxnot⟩
        exact (Finset.mem_union.mp (hTA hxT)).resolve_right hxnot
      have hcard := Finset.card_le_card hsub
      rw [card_sdiff_tailAfter T.2] at hcard
      have := R.2; omega
    have hsum1 :
        ∑ S : Finset (Fin n),
            (if R.1 ⊆ S then (1 : ℝ) else 0) *
              (if S ⊆ T.1 ∧ tailAfter d T.1 ⊆ S then (-1 : ℝ) ^ (S.card + T.1.card) else 0) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ A ⊆ S ∧ S ⊆ T.1),
            (-1 : ℝ) ^ (S.card + T.1.card) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> simp_all [A, Finset.union_subset_iff]
    rw [hsum1]
    have hbij :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ A ⊆ S ∧ S ⊆ T.1),
            (-1 : ℝ) ^ (S.card + T.1.card) =
          ∑ U ∈ D.powerset, (-1 : ℝ) ^ (A.card + T.1.card) * (-1 : ℝ) ^ U.card := by
      refine (Finset.sum_bij (fun U _ ↦ A ∪ U) ?_ ?_ ?_ ?_).symm
      · intro U hU
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
          Finset.union_subset hAT ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)⟩
      · intro U₁ hU₁ U₂ hU₂ heq
        have hd1 : Disjoint A U₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
        have hd2 : Disjoint A U₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
        simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using
          congrArg (fun V ↦ V \ A) heq
      · intro S hS
        rcases (Finset.mem_filter.mp hS).2 with ⟨hAS, hST⟩
        exact ⟨S \ A, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hST Finset.Subset.rfl),
          Finset.union_sdiff_of_subset hAS⟩
      · intro U hU
        have hd : Disjoint A U := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU)
        rw [Finset.card_union_of_disjoint hd, ← pow_add]; congr 1; omega
    rw [hbij, ← Finset.mul_sum, sum_powerset_neg_one_pow_card_real,
      ite_eq_right_iff.mpr fun h ↦ absurd h hD_ne, mul_zero]
  · refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.1) hRT
    · simp
    · simp
    · simp

/-- The columns of $B(n, d)$ are linearly independent over $\mathbb{R}$ (Claim 15). -/
theorem linearIndependent_col_constr4Matrix (n d : ℕ) :
    LinearIndependent ℝ (constr4Matrix n d).col := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let s : Finset {S : Finset (Fin n) // d < S.card} := Finset.univ.filter fun T ↦ c T ≠ 0
  have hs : s.Nonempty := by
    rcases hne with ⟨T, hT⟩
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
  rcases Finset.exists_max_image s (fun T ↦ T.1.card) hs with ⟨T₀, hT₀s, hmax⟩
  have hrow := congrFun hc T₀.1
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col_apply, smul_eq_mul] at hrow
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T₀)] at hrow
  have hrest : ∑ T ∈ Finset.univ.erase T₀, c T * constr4Matrix n d T₀.1 T = 0 := by
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    by_cases hcT : c T = 0
    · simp [hcT]
    · have hcard : T.1.card ≤ T₀.1.card := hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcT⟩)
      have hnotSub : ¬ T₀.1 ⊆ T.1 := fun hsub ↦
        (Finset.mem_erase.mp hT).1 (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard).symm)
      rw [constr4Matrix_eq, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnotSub, mul_zero]
  rw [hrest, add_zero, constr4Matrix_diag, mul_one] at hrow
  exact (Finset.mem_filter.mp hT₀s).2 hrow

private lemma inclMatrix_mulVec_eq_zero_of_large_zero (n d : ℕ) {w : Finset (Fin n) → ℝ}
    (hw : inclusionMatrix n d *ᵥ w = 0) (hlarge : ∀ T : Finset (Fin n), d < T.card → w T = 0) :
    w = 0 := by
  have hsmall : ∀ k : ℕ, ∀ S : Finset (Fin n), S.card ≤ d → d - S.card = k → w S = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS hk
      have hrow := congrFun hw ⟨S, hS⟩
      rw [inclusionMatrix_mulVec_apply, Pi.zero_apply] at hrow
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S)] at hrow
      have hrest : ∑ T ∈ Finset.univ.erase S, (if S ⊆ T then (1 : ℝ) else 0) * w T = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        by_cases hST : S ⊆ T
        · have hlt : S.card < T.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hST,
              (Finset.mem_erase.mp hT).1.symm⟩)
          by_cases hTd : d < T.card
          · rw [hlarge T hTd, mul_zero]
          · rw [ih (d - T.card) (by omega) T (not_lt.mp hTd) rfl, mul_zero]
        · simp [hST]
      rw [hrest, add_zero] at hrow
      simpa using hrow
  funext S
  by_cases hS : d < S.card
  · exact hlarge S hS
  · exact hsmall (d - S.card) S (not_lt.mp hS) rfl

private lemma exists_constr4Matrix_mulVec_eq_on_large (n d : ℕ) (γ : Finset (Fin n) → ℝ) :
    ∃ c : {S : Finset (Fin n) // d < S.card} → ℝ,
      ∀ T : {S : Finset (Fin n) // d < S.card}, (constr4Matrix n d *ᵥ c) T.1 = γ T.1 := by
  have hstep : ∀ k : ℕ, k ≤ n + 1 →
      ∃ c : {S : Finset (Fin n) // d < S.card} → ℝ,
        ∀ T : {S : Finset (Fin n) // d < S.card},
          n + 1 - k ≤ T.1.card → (constr4Matrix n d *ᵥ c) T.1 = γ T.1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, fun T hT ↦ ?_⟩
      have : T.1.card ≤ n := by simpa using Finset.card_le_univ T.1
      omega
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨c, hc⟩
      let t : ℕ := n - k
      let δ : {S : Finset (Fin n) // d < S.card} → ℝ := fun T ↦
        if T.1.card = t then γ T.1 - (constr4Matrix n d *ᵥ c) T.1 else 0
      refine ⟨c + δ, fun T hT ↦ ?_⟩
      rw [Matrix.mulVec_add, Pi.add_apply]
      rcases eq_or_lt_of_le (show t ≤ T.1.card by omega) with hEq | hGt
      · have hδ : (constr4Matrix n d *ᵥ δ) T.1 = δ T := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T)]
          have hrest : ∑ T' ∈ Finset.univ.erase T, constr4Matrix n d T.1 T' * δ T' = 0 := by
            refine Finset.sum_eq_zero fun T' hT' ↦ ?_
            by_cases hcard : T'.1.card = t
            · have hnotSub : ¬ T.1 ⊆ T'.1 := fun hsub ↦
                (Finset.mem_erase.mp hT').1
                  (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
              rw [constr4Matrix_eq, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnotSub, zero_mul]
            · simp [δ, hcard]
          rw [hrest, add_zero, constr4Matrix_diag, one_mul]
        rw [hδ]; simp only [δ, ite_eq_left_iff.mpr fun h ↦ absurd hEq.symm h]; ring
      · have hδ : (constr4Matrix n d *ᵥ δ) T.1 = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun T' _ ↦ ?_
          by_cases hcard : T'.1.card = t
          · have hnotSub : ¬ T.1 ⊆ T'.1 := fun hsub ↦ by
              have := Finset.card_le_card hsub; omega
            rw [constr4Matrix_eq, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnotSub, zero_mul]
          · simp [δ, hcard]
        rw [hc T (by omega), hδ, add_zero]
  rcases hstep (n + 1) le_rfl with ⟨c, hc⟩
  exact ⟨c, fun T ↦ hc T (by omega)⟩

/-- Membership characterization of $\mathrm{nullspace}(M(n, d))$ via $B(n, d)$ (Claim 15). -/
theorem mem_nullspace_inclMatrix_iff (n d : ℕ) (γ : Finset (Fin n) → ℝ) :
    inclusionMatrix n d *ᵥ γ = 0 ↔
      ∃ c : {S : Finset (Fin n) // d < S.card} → ℝ, constr4Matrix n d *ᵥ c = γ := by
  constructor
  · intro hγ
    rcases exists_constr4Matrix_mulVec_eq_on_large n d γ with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    let w : Finset (Fin n) → ℝ := γ - constr4Matrix n d *ᵥ c
    have hw_mul : inclusionMatrix n d *ᵥ w = 0 := by
      simp only [w, Matrix.mulVec_sub, hγ, zero_sub, neg_eq_zero]
      rw [Matrix.mulVec_mulVec, inclMatrix_mul_constr4Matrix, Matrix.zero_mulVec]
    have hw0 := inclMatrix_mulVec_eq_zero_of_large_zero n d hw_mul
      (fun T hT ↦ by simp only [w, Pi.sub_apply, hc ⟨T, hT⟩, sub_self])
    funext S
    have hS := congrFun hw0 S
    simp only [w, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hS
    exact hS.symm
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_mulVec, inclMatrix_mul_constr4Matrix, Matrix.zero_mulVec]

/-- **Claim 15** (Krishan–Vishwanathan, ITCS 2026): The columns of $B(n, d)$ form a basis of
$\mathrm{nullspace}(M(n, d))$. -/
theorem claim_15 (n d : ℕ) :
    LinearIndependent ℝ (constr4Matrix n d).col ∧
      Submodule.span ℝ (Set.range (constr4Matrix n d).col) =
        LinearMap.ker (Matrix.mulVecLin (inclusionMatrix n d)) := by
  refine ⟨linearIndependent_col_constr4Matrix n d, ?_⟩
  ext γ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_nullspace_inclMatrix_iff n d γ,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, funext fun S ↦ by
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, funext fun S ↦ by
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]⟩

/-! ### Section 2: Theorem 6 — Lower Bound for $\mathrm{AND}_n$ -/

private def constr4UnivColInt (n d : ℕ) : Finset (Fin n) → ℤ :=
  fun S ↦ if tailAfter d Finset.univ ⊆ S then (-1 : ℤ) ^ (S.card + n) else 0

private lemma inclMatrix_mulVec_constr4UnivColInt {n d : ℕ} (hd : d < n) :
    inclusionMatrix n d *ᵥ (fun S ↦ (constr4UnivColInt n d S : ℝ)) = 0 := by
  have heq : (fun S ↦ (constr4UnivColInt n d S : ℝ)) =
      (constr4Matrix n d).col ⟨Finset.univ, by simpa using hd⟩ := by
    funext S
    rw [Matrix.col_apply, constr4Matrix_eq]
    simp only [constr4UnivColInt, Finset.subset_univ, true_and, Finset.card_univ, Fintype.card_fin]
    split_ifs <;> simp
  rw [heq]
  funext R
  have h := congrFun (congrFun (inclMatrix_mul_constr4Matrix n d) R)
    ⟨Finset.univ, by simpa using hd⟩
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using h

private lemma l1Norm_constr4UnivColInt {n d : ℕ} (hd : d < n) :
    l1Norm (fun S ↦ (constr4UnivColInt n d S : ℝ)) = (2 : ℝ) ^ (d + 1) := by
  rw [l1Norm_eq]
  let A : Finset (Fin n) := tailAfter d Finset.univ
  have h1 : ∑ S : Finset (Fin n), |(constr4UnivColInt n d S : ℝ)| =
      ((Finset.univ.filter fun S : Finset (Fin n) ↦ A ⊆ S).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [constr4UnivColInt, A]; split_ifs <;> simp
  rw [h1]
  have hcard : (Finset.univ.filter fun S : Finset (Fin n) ↦ A ⊆ S).card =
      ((Finset.univ \ A).powerset).card := by
    refine (Finset.card_bij (fun U _ ↦ A ∪ U) ?_ ?_ ?_).symm
    · intro U _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have hd1 : Disjoint A U₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
      have hd2 : Disjoint A U₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using
        congrArg (fun V ↦ V \ A) heq
    · intro S hS
      exact ⟨S \ A, Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl),
        Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2⟩
  rw [hcard, Finset.card_powerset, card_sdiff_tailAfter (by simpa using hd)]
  norm_cast

private lemma inner_andBool_constr4UnivColInt (n d : ℕ) :
    ∑ S : Finset (Fin n),
      ((andBool n (setToBitString S)).toNat : ℤ) * constr4UnivColInt n d S = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin n)))]
  have hrest : ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)),
      ((andBool n (setToBitString S)).toNat : ℤ) * constr4UnivColInt n d S = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      simp [andBool_setToBitString, (Finset.mem_erase.mp hS).1]
  rw [hrest, add_zero, andBool_setToBitString]
  simp only [decide_true, Bool.toNat_true, Nat.cast_one, one_mul, constr4UnivColInt,
    Finset.subset_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
  rw [← two_mul, pow_mul]; norm_num

/-- Exact form of Theorem 6: for $d < n$ and $\varepsilon < 2^{-(d+2)}$, any torus polynomial
$\varepsilon$-approximating $\mathrm{AND}_n$ has total degree strictly greater than $d$. -/
theorem theorem_6_exact {n d : ℕ} (hd : d < n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (2 * (2 : ℝ) ^ (d + 1))) (P : MvPolynomial (Fin n) ℝ)
    (hP : IsTorusApprox P ε (andBool n)) :
    d < P.totalDegree := by
  have hall : ∀ Z : BitString n → ℤ, IsGood d (andBool n) ε Z := fun Z ↦
    isGood_of_lemma_14 (inclMatrix_mulVec_constr4UnivColInt hd)
      (by rw [inner_andBool_constr4UnivColInt]; exact odd_one) Z
      (by rwa [l1Norm_constr4UnivColInt hd])
  exact (theorem_8 hε0 (andBool n)).mpr hall P hP

private lemma and_totalDegree_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε < 1 / 4)
    {P : MvPolynomial (Fin n) ℝ} (hP : IsTorusApprox P ε (andBool n)) :
    1 ≤ P.totalDegree := by
  by_contra hlt
  rcases hP with ⟨Z, hZ⟩
  have hPconst : P = MvPolynomial.C (P.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
  let c : ℝ := P.coeff 0
  have heval : ∀ a : BitString n, evalBool P a = c := fun a ↦ by
    rw [hPconst, evalBool_C]
  have htrue : andBool n (fun _ ↦ true) = true :=
    andBool_eq_true_iff.mpr fun _ ↦ rfl
  have hfalse : andBool n (fun _ ↦ false) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have h0 := (andBool_eq_true_iff.mp h) ⟨0, hn⟩
    simp at h0
  have h1 := hZ (fun _ ↦ true)
  have h0 := hZ (fun _ ↦ false)
  rw [heval, htrue] at h1
  rw [heval, hfalse] at h0
  simp only [bitVal, ↓reduceIte, Bool.false_eq_true, zero_div, sub_zero] at h1 h0
  let k : ℤ := Z (fun _ ↦ true) - Z (fun _ ↦ false)
  have hdiff : |(k : ℝ) + 1 / 2| ≤ 2 * ε := by
    have heq : (k : ℝ) + 1 / 2 =
        (c - (Z (fun _ ↦ false) : ℝ)) - (c - 1 / 2 - (Z (fun _ ↦ true) : ℝ)) := by
      simp only [k, Int.cast_sub]; ring
    rw [heq]
    calc |(c - (Z (fun _ ↦ false) : ℝ)) - (c - 1 / 2 - (Z (fun _ ↦ true) : ℝ))|
        ≤ |c - (Z (fun _ ↦ false) : ℝ)| + |c - 1 / 2 - (Z (fun _ ↦ true) : ℝ)| := abs_sub _ _
      _ ≤ ε + ε := add_le_add h0 h1
      _ = 2 * ε := by ring
  have hhalf : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
    by_cases hk : 0 ≤ k
    · have hkr : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]; linarith
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_log (by norm_num) (lt_trans (by norm_num : (2 : ℝ) < 2.71)
    (lt_trans (by norm_num) Real.exp_one_gt_d9))
  rwa [Real.log_exp] at h

private lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

/-- Explicit-constant form of Theorem 6: for $n \ge 1$ and $0 < \varepsilon < 1/4$, any torus
polynomial $\varepsilon$-approximating $\mathrm{AND}_n$ has total degree at least
$\min(n, \frac{1}{4}\log(1/\varepsilon))$. -/
theorem theorem_6_min_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (P : MvPolynomial (Fin n) ℝ) (hP : IsTorusApprox P ε (andBool n)) :
    min (n : ℝ) ((1 / 4 : ℝ) * Real.log (1 / ε)) ≤ (P.totalDegree : ℝ) := by
  by_cases h16 : 1 / 16 ≤ ε
  · have hinv : 1 / ε ≤ 16 := (div_le_iff₀ hε0).mpr (by linarith)
    have hlog : Real.log (1 / ε) ≤ 4 * Real.log 2 := by
      calc Real.log (1 / ε) ≤ Real.log ((2 : ℝ) ^ 4) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hdeg1 : (1 : ℝ) ≤ (P.totalDegree : ℝ) := by
      exact_mod_cast and_totalDegree_pos hn hε4 hP
    exact le_trans (min_le_right _ _) (by linarith [log_two_lt_one])
  · push Not at h16
    have hinv16 : (16 : ℝ) < 1 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
    let x : ℝ := Real.log (1 / ε) / Real.log 2
    let k : ℕ := Nat.floor x
    have hx4 : (4 : ℝ) < x := by
      dsimp [x]; rw [lt_div_iff₀ log_two_pos]
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 4) (by linarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hk4 : 4 ≤ k := Nat.le_floor (le_of_lt hx4)
    have hkx : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    let d : ℕ := min (n - 1) (k - 3)
    have hd_lt : d < n := by omega
    have h2k_le : (2 : ℝ) ^ k ≤ 1 / ε := by
      have hlog_le : Real.log ((2 : ℝ) ^ k) ≤ Real.log (1 / ε) := by
        rw [Real.log_pow]; exact (le_div_iff₀ log_two_pos).mp hkx
      have h := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h
    have hε_lt : ε < 1 / (2 * (2 : ℝ) ^ (d + 1)) := by
      have hpow_le : (2 : ℝ) ^ (d + 2) ≤ (2 : ℝ) ^ (k - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_lt : (2 : ℝ) ^ (k - 1) < (2 : ℝ) ^ k :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hmul : 2 * (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (d + 2) := by ring
      rw [lt_div_iff₀ (by positivity)]
      have h2 := mul_lt_mul_of_pos_left (show 2 * (2 : ℝ) ^ (d + 1) < 1 / ε by linarith) hε0
      have hsimp : ε * (1 / ε) = 1 := by field_simp [ne_of_gt hε0]
      linarith
    have hdeg_gt : d < P.totalDegree := theorem_6_exact hd_lt (le_of_lt hε0) hε_lt P hP
    by_cases hmin : n - 1 ≤ k - 3
    · have hd_eq : d = n - 1 := min_eq_left hmin
      exact le_trans (min_le_left _ _) (by exact_mod_cast (show n ≤ P.totalDegree by omega))
    · have hd_eq : d = k - 3 := min_eq_right (le_of_not_ge hmin)
      have hkdeg : (k : ℝ) - 2 ≤ (P.totalDegree : ℝ) := by
        have hcast : ((k - 2 : ℕ) : ℝ) ≤ (P.totalDegree : ℝ) := by
          exact_mod_cast (show k - 2 ≤ P.totalDegree by omega)
        rw [Nat.cast_sub (by omega)] at hcast; simpa using hcast
      have hlog_lt : Real.log (1 / ε) < ((k : ℝ) + 1) * Real.log 2 :=
        (div_lt_iff₀ log_two_pos).mp hx_lt
      have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have h1 : ((k : ℝ) + 1) * Real.log 2 < (k : ℝ) + 1 :=
        mul_lt_of_lt_one_right (by linarith) log_two_lt_one
      exact le_trans (min_le_right _ _) (by linarith)

/-- **Theorem 6** (Krishan–Vishwanathan, ITCS 2026): For $n \ge 1$ and
$2^{-(n+1)} \le \varepsilon < 1/4$, every torus polynomial $\varepsilon$-approximating
$\mathrm{AND}_n$ has total degree $\Omega(\log(1/\varepsilon))$. -/
theorem theorem_6 :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 1 / (2 : ℝ) ^ (n + 1) ≤ ε → ε < 1 / 4 →
        ∀ P : MvPolynomial (Fin n) ℝ, IsTorusApprox P ε (andBool n) →
          c * Real.log (1 / ε) ≤ (P.totalDegree : ℝ) := by
  refine ⟨1 / 4, by norm_num, fun n hn ε hε_lo hε_hi P hP ↦ ?_⟩
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hmin := theorem_6_min_bound hn hε0 hε_hi P hP
  have hinv_le : 1 / ε ≤ (2 : ℝ) ^ (n + 1) := by
    rw [div_le_iff₀ hε0]
    have hmul := mul_le_mul_of_nonneg_right hε_lo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
    have hsimp : 1 / (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by
      field_simp [show (2 : ℝ) ^ (n + 1) ≠ 0 by positivity]
    linarith
  have hlog_le : Real.log (1 / ε) ≤ ((n : ℝ) + 1) * Real.log 2 := by
    calc Real.log (1 / ε) ≤ Real.log ((2 : ℝ) ^ (n + 1)) :=
          Real.log_le_log (by positivity) hinv_le
      _ = ((n : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : ((n : ℝ) + 1) * Real.log 2 < (n : ℝ) + 1 :=
    mul_lt_of_lt_one_right (by linarith) log_two_lt_one
  rwa [min_eq_right (by linarith)] at hmin

/-- Degree-function form of Theorem 6: $\overline{\deg}_\varepsilon(\mathrm{AND}_n) =
\Omega(\log(1/\varepsilon))$ for $2^{-(n+1)} \le \varepsilon < 1/4$. -/
theorem theorem_6_torusDeg :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 1 / (2 : ℝ) ^ (n + 1) ≤ ε → ε < 1 / 4 →
        c * Real.log (1 / ε) ≤ (torusDegree ε (andBool n) : ℝ) := by
  rcases theorem_6 with ⟨c, hc, hthm⟩
  refine ⟨c, hc, fun n hn ε hε_lo hε_hi ↦ ?_⟩
  rcases exists_isTorusApprox_torusDegree (le_trans (by positivity) hε_lo) (andBool n) with
    ⟨P, hPdeg, hPapprox⟩
  exact le_trans (hthm n hn ε hε_lo hε_hi P hPapprox) (by exact_mod_cast hPdeg)

/-! ### Section 3: Lemma 17 — Upper Bound $\overline{\deg}_\varepsilon(\mathrm{AND}_n)
    \le O(\log^2(n/\varepsilon))$ -/

/-- Explicit-constant base-2 logarithm form of **Lemma 17** ([4, 23]; Krishan–Vishwanathan,
ITCS 2026), instantiating `PaperLib.TorusPolynomial.torusDegree_andBool_le_logb_sq`. -/
theorem lemma_17_logb {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (torusDegree ε (andBool n) : ℝ) ≤ 10 * (Real.logb 2 ((n : ℝ) / ε)) ^ 2 :=
  torusDegree_andBool_le_logb_sq hn hε0 hε4

/-- **Lemma 17** ([4, 23]; Krishan–Vishwanathan, ITCS 2026): For all $n \ge 1$ and
$0 < \varepsilon < 1/4$, $\overline{\deg}_\varepsilon(\mathrm{AND}_n) \le
O(\log^2(n/\varepsilon))$. -/
theorem lemma_17 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
        (torusDegree ε (andBool n) : ℝ) ≤ C * (Real.log ((n : ℝ) / ε)) ^ 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  refine ⟨10 / (Real.log 2) ^ 2, by positivity, fun n hn ε hε0 hε4 ↦ ?_⟩
  have h := lemma_17_logb hn hε0 hε4
  rw [Real.logb, div_pow] at h
  linarith [show 10 * ((Real.log ((n : ℝ) / ε)) ^ 2 / (Real.log 2) ^ 2) =
      10 / (Real.log 2) ^ 2 * (Real.log ((n : ℝ) / ε)) ^ 2 by ring]

/-- Corollary of Lemma 17 at $\varepsilon = \frac{1}{20n}$:
$\overline{\deg}_{1/(20n)}(\mathrm{AND}_n) \le O(\log^2 n)$. -/
theorem lemma_17_inv_20n :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
        (torusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 := by
  rcases lemma_17 with ⟨C, hC, hlem⟩
  refine ⟨49 * C, by positivity, fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε4 : 1 / (20 * (n : ℝ)) < 1 / 4 :=
    (one_div_lt_one_div (by positivity) (by norm_num)).mpr (by linarith)
  have h1 := hlem n (by omega) (1 / (20 * (n : ℝ))) (by positivity) hε4
  have hratio : (n : ℝ) / (1 / (20 * (n : ℝ))) = 20 * (n : ℝ) ^ 2 := by
    field_simp [show (n : ℝ) ≠ 0 by linarith]
  rw [hratio] at h1
  have hlog20_le : Real.log 20 ≤ 5 * Real.log (n : ℝ) := by
    calc Real.log 20 ≤ Real.log ((2 : ℝ) ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 5 * Real.log (n : ℝ) := by linarith [Real.log_le_log (by norm_num) hn2]
  have hlog_eq : Real.log (20 * (n : ℝ) ^ 2) = Real.log 20 + 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have hlog_nn : 0 ≤ Real.log (20 * (n : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have hsq : (Real.log (20 * (n : ℝ) ^ 2)) ^ 2 ≤ 49 * (Real.log (n : ℝ)) ^ 2 := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith); nlinarith
  calc (torusDegree (1 / (20 * (n : ℝ))) (andBool n) : ℝ)
      ≤ C * (Real.log (20 * (n : ℝ) ^ 2)) ^ 2 := h1
    _ ≤ C * (49 * (Real.log (n : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hsq (le_of_lt hC)
    _ = 49 * C * (Real.log (n : ℝ)) ^ 2 := by ring

/-! ### Section 4: Theorem 18 — Very Small Error Threshold at $\varepsilon = 2^{-(n+1)}$ -/

/-- **Theorem 18 (part 1 — $\mathrm{AND}_n$)**: for $n \ge 1$ and $0 \le \varepsilon < 2^{-(n+1)}$,
every torus polynomial $\varepsilon$-approximating $\mathrm{AND}_n$ has degree at least $n$, and
$\overline{\deg}_\varepsilon(\mathrm{AND}_n) = n$. -/
theorem theorem_18_and {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (2 : ℝ) ^ (n + 1)) :
    (∀ P : MvPolynomial (Fin n) ℝ, IsTorusApprox P ε (andBool n) → n ≤ P.totalDegree) ∧
      torusDegree ε (andBool n) = n := by
  have hε' : ε < 1 / (2 * (2 : ℝ) ^ ((n - 1) + 1)) := by
    rw [Nat.sub_add_cancel hn, show 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) by rw [pow_succ]; ring]
    exact hε
  have hlower : ∀ P : MvPolynomial (Fin n) ℝ, IsTorusApprox P ε (andBool n) →
      n ≤ P.totalDegree := fun P hP ↦ by
    have h := theorem_6_exact (by omega : n - 1 < n) hε0 hε' P hP; omega
  refine ⟨hlower, le_antisymm (torusDegree_le_card hε0 (andBool n)) ?_⟩
  rcases exists_isTorusApprox_torusDegree hε0 (andBool n) with ⟨P, hPdeg, hPapprox⟩
  exact le_trans (hlower P hPapprox) hPdeg

private lemma odd_choose_two_pow_sub_one (r k : ℕ) (hk : k < 2 ^ r) :
    Odd ((2 ^ r - 1).choose k) := by
  have hpow : ∀ m : ℕ, ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ m)) =
      Polynomial.X ^ (2 ^ m) + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, sq]
      have h2z : (2 : ZMod 2) = 0 := by decide
      have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
        rw [← Polynomial.C_ofNat, h2z, map_zero]
      have hcalc : (Polynomial.X ^ 2 ^ m + 1 : Polynomial (ZMod 2)) *
          (Polynomial.X ^ 2 ^ m + 1) =
          Polynomial.X ^ (2 ^ m * 2) + 2 * Polynomial.X ^ 2 ^ m + 1 := by
        rw [pow_mul, sq]; ring
      rw [hcalc, h2, zero_mul, add_zero]
  have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
    rw [← Polynomial.C_1, ← Polynomial.C_neg]; congr 1
  have hgeom : (Polynomial.X + 1 : Polynomial (ZMod 2)) *
      (∑ j ∈ Finset.range (2 ^ r), Polynomial.X ^ j) = Polynomial.X ^ (2 ^ r) + 1 := by
    have hsub : (Polynomial.X - 1 : Polynomial (ZMod 2)) = Polynomial.X + 1 := by
      rw [sub_eq_add_neg, hneg1]
    have hsub2 : (Polynomial.X ^ (2 ^ r) - 1 : Polynomial (ZMod 2)) =
        Polynomial.X ^ (2 ^ r) + 1 := by
      rw [sub_eq_add_neg, hneg1]
    rw [mul_comm, ← hsub, geom_sum_mul, hsub2]
  have hprod : (Polynomial.X + 1 : Polynomial (ZMod 2)) *
      ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ r - 1)) =
      (Polynomial.X + 1 : Polynomial (ZMod 2)) *
      (∑ j ∈ Finset.range (2 ^ r), Polynomial.X ^ j) := by
    rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, hpow r, hgeom]
  have heq : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ r - 1) =
      ∑ j ∈ Finset.range (2 ^ r), Polynomial.X ^ j :=
    (Polynomial.monic_X_add_C (1 : ZMod 2)).isRegular.left hprod
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff k) heq
  have hlhs : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ r - 1)).coeff k =
      (((2 ^ r - 1).choose k : ℕ) : ZMod 2) := by
    rw [add_pow]
    change Polynomial.lcoeff (ZMod 2) k _ = _
    rw [map_sum]
    have hmem : k ∈ Finset.range (2 ^ r - 1 + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ j ∈ (Finset.range (2 ^ r - 1 + 1)).erase k,
        Polynomial.lcoeff (ZMod 2) k
          (Polynomial.X ^ j * 1 ^ (2 ^ r - 1 - j) * ((2 ^ r - 1).choose j : Polynomial (ZMod 2))) =
        0 := Finset.sum_eq_zero fun j hj ↦ by
      simp only [Polynomial.lcoeff_apply, one_pow, mul_one, ← Polynomial.C_eq_natCast]
      rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hj).1, mul_zero]
    rw [hrest, add_zero]
    simp only [Polynomial.lcoeff_apply, one_pow, mul_one, ← Polynomial.C_eq_natCast]
    rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  have hrhs : (∑ j ∈ Finset.range (2 ^ r), (Polynomial.X ^ j : Polynomial (ZMod 2))).coeff k =
    1 := by
    change Polynomial.lcoeff (ZMod 2) k _ = _
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
    have hrest : ∑ j ∈ (Finset.range (2 ^ r)).erase k,
        Polynomial.lcoeff (ZMod 2) k (Polynomial.X ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hj).1
    rw [hrest, add_zero, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_self]
  rw [hlhs, hrhs] at hcoeff
  have hmod : (2 ^ r - 1).choose k % 2 = 1 := by
    have hval := congrArg ZMod.val hcoeff
    simpa [ZMod.val_natCast, ZMod.val_one] using hval
  exact Nat.odd_iff.mpr hmod

private lemma alt_sum_choose_Icc {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) :
    ∑ k ∈ Finset.Icc a m, (m.choose k : ℤ) * (-1 : ℤ) ^ k =
      (-1 : ℤ) ^ a * ((m - 1).choose (a - 1) : ℤ) := by
  let h : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ (j + 1) * ((m - 1).choose j : ℤ)
  have hterm : ∀ k ∈ Finset.Icc a m,
      (m.choose k : ℤ) * (-1 : ℤ) ^ k = h (k - 1) - h k := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hak, _⟩
    have hm1 : m = (m - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hm1, hk1]
    rw [Nat.choose_succ_succ (m - 1) (k - 1)]
    simp only [h, Nat.succ_eq_add_one, ← hk1]
    push_cast; rw [pow_succ (-1 : ℤ) k]; ring
  rw [Finset.sum_congr rfl hterm]
  have htel : ∑ k ∈ Finset.Icc a m, (h (k - 1) - h k) = h (a - 1) - h m := by
    have hrec : ∀ d : ℕ, ∑ k ∈ Finset.Icc a (a + d), (h (k - 1) - h k) =
        h (a - 1) - h (a + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hIcc : Finset.Icc a (a + (d + 1)) = insert (a + (d + 1)) (Finset.Icc a (a + d)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
          show a + (d + 1) - 1 = a + d by omega]; ring
    simpa [Nat.add_sub_of_le ham] using hrec (m - a)
  rw [htel]
  have hhm : h m = 0 := by dsimp [h]; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hhm, sub_zero]; simp only [h, Nat.sub_add_cancel ha1]

private lemma tailAfter_pred_univ_empty {n : ℕ} (hn : 1 ≤ n) :
    tailAfter (n - 1) (Finset.univ : Finset (Fin n)) = ∅ := by
  rw [← Finset.card_eq_zero, card_tailAfter, Finset.card_univ, Fintype.card_fin]; omega

/-- **Theorem 18 (part 2 — $\mathrm{MAJORITY}_{2^r}$)**: for $r \ge 1$ and
$0 \le \varepsilon < 2^{-(2^r + 1)}$, every torus polynomial $\varepsilon$-approximating
$\mathrm{MAJORITY}_{2^r}$ has degree at least $2^r$, and
$\overline{\deg}_\varepsilon(\mathrm{MAJORITY}_{2^r}) = 2^r$. -/
theorem theorem_18_maj_two_pow {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (2 : ℝ) ^ (2 ^ r + 1)) :
    (∀ P : MvPolynomial (Fin (2 ^ r)) ℝ, IsTorusApprox P ε (Cslib.majority (2 ^ r)) →
        2 ^ r ≤ P.totalDegree) ∧
      torusDegree ε (Cslib.majority (2 ^ r)) = 2 ^ r := by
  let n : ℕ := 2 ^ r
  have hn : 1 ≤ n := Nat.one_le_two_pow
  have hd : n - 1 < n := by omega
  let γ : Finset (Fin n) → ℤ := constr4UnivColInt n (n - 1)
  have hγ_eq : ∀ S : Finset (Fin n), γ S = (-1 : ℤ) ^ (S.card + n) := fun S ↦ by
    simp [γ, constr4UnivColInt, tailAfter_pred_univ_empty hn]
  have hnull : inclusionMatrix n (n - 1) *ᵥ (fun S ↦ (γ S : ℝ)) = 0 :=
    inclMatrix_mulVec_constr4UnivColInt hd
  have hl1 : l1Norm (fun S ↦ (γ S : ℝ)) = (2 : ℝ) ^ n := by
    have h := l1Norm_constr4UnivColInt hd; rwa [Nat.sub_add_cancel hn] at h
  have hodd : Odd (∑ S : Finset (Fin n),
      ((Cslib.majority n (setToBitString S)).toNat : ℤ) * γ S) := by
    let a : ℕ := 2 ^ (r - 1)
    have ha2 : 2 * a = n := by dsimp [a, n]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hr]
    have ha1 : 1 ≤ a := Nat.one_le_two_pow
    have han : a ≤ n := by omega
    have hsum_eq :
        ∑ S : Finset (Fin n), ((Cslib.majority n (setToBitString S)).toNat : ℤ) * γ S =
        (-1 : ℤ) ^ n * ∑ k ∈ Finset.Icc a n, (n.choose k : ℤ) * (-1 : ℤ) ^ k := by
      have h1 :
          ∑ S : Finset (Fin n), ((Cslib.majority n (setToBitString S)).toNat : ℤ) * γ S =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ a ≤ S.card),
            (-1 : ℤ) ^ (S.card + n) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [hγ_eq S]
        have hmaj : Cslib.majority n (setToBitString S) = true ↔ a ≤ S.card := by
          have hcard : S.card < n + 1 := Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)
          rw [← ofWeightProfile_majSym,
            ofWeightProfile_of_weight_eq (majSym n) ⟨S.card, hcard⟩ (weight_setToBitString S),
            majSym_eq, decide_eq_true_iff]
          dsimp only; omega
        by_cases h : a ≤ S.card
        · rw [hmaj.mpr h]; simp [h]
        · have hnot : Cslib.majority n (setToBitString S) = false :=
            Bool.eq_false_iff.mpr fun ht ↦ h (hmaj.mp ht)
          simp [h, hnot]
      rw [h1]
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun S : Finset (Fin n) ↦ a ≤ S.card))
        (t := Finset.Icc a n) (g := fun S : Finset (Fin n) ↦ S.card)
        (f := fun S : Finset (Fin n) ↦ (-1 : ℤ) ^ (S.card + n))
        (fun S hS ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2,
          by simpa using Finset.card_le_univ S⟩)).symm
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hcard_fib :
          ((Finset.univ.filter (fun S : Finset (Fin n) ↦ a ≤ S.card)).filter
            (fun S ↦ S.card = k)).card = n.choose k := by
        have hfilt : (Finset.univ.filter (fun S : Finset (Fin n) ↦ a ≤ S.card)).filter
            (fun S ↦ S.card = k) = (Finset.univ : Finset (Fin n)).powersetCard k := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact (Finset.mem_Icc.mp hk).1, h⟩⟩
        rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hconst : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) ↦ a ≤ S.card)).filter
            (fun S ↦ S.card = k), (-1 : ℤ) ^ (S.card + n) =
          ∑ _S ∈ (Finset.univ.filter (fun S : Finset (Fin n) ↦ a ≤ S.card)).filter
            (fun S ↦ S.card = k), (-1 : ℤ) ^ (k + n) :=
        Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
      rw [hconst, Finset.sum_const, hcard_fib, nsmul_eq_mul, pow_add]; ring
    rw [hsum_eq, alt_sum_choose_Icc ha1 han]
    have hch_odd : Odd (((n - 1).choose (a - 1) : ℕ) : ℤ) := by
      exact_mod_cast odd_choose_two_pow_sub_one r (a - 1) (by omega)
    have hsign_odd : ∀ m : ℕ, Odd ((-1 : ℤ) ^ m) := fun m ↦ by
      induction m with
      | zero => simp [odd_one]
      | succ m ih => rw [pow_succ]; exact ih.mul ⟨-1, by norm_num⟩
    exact (hsign_odd n).mul ((hsign_odd a).mul hch_odd)
  have hε' : ε < 1 / (2 * l1Norm (fun S ↦ (γ S : ℝ))) := by
    rw [hl1, show 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) by rw [pow_succ]; ring]; exact hε
  have hlower : ∀ P : MvPolynomial (Fin n) ℝ, IsTorusApprox P ε (Cslib.majority n) →
      n ≤ P.totalDegree := fun P hP ↦ by
    have h := (theorem_8 hε0 (Cslib.majority n)).mpr
      (fun Z ↦ isGood_of_lemma_14 hnull hodd Z hε') P hP
    omega
  refine ⟨hlower, le_antisymm (torusDegree_le_card hε0 (Cslib.majority n)) ?_⟩
  rcases exists_isTorusApprox_torusDegree hε0 (Cslib.majority n) with ⟨P, hPdeg, hPapprox⟩
  exact le_trans (hlower P hPapprox) hPdeg

/-- **Theorem 18 (part 3 — infinitely many $n$ for $\mathrm{MAJORITY}_n$)**: for every $N$, there
is $n \ge N$ such that $\overline{\deg}_\varepsilon(\mathrm{MAJORITY}_n) = n$ for all
$0 \le \varepsilon < 2^{-(n+1)}$. -/
theorem theorem_18_maj_infinitely_many :
    ∀ N : ℕ, ∃ n ≥ N, ∀ {ε : ℝ}, 0 ≤ ε → ε < 1 / (2 : ℝ) ^ (n + 1) →
      (∀ P : MvPolynomial (Fin n) ℝ, IsTorusApprox P ε (Cslib.majority n) → n ≤ P.totalDegree) ∧
        torusDegree ε (Cslib.majority n) = n := fun N ↦
  ⟨2 ^ max 1 N, le_trans (le_max_right 1 N) (le_of_lt Nat.lt_two_pow_self),
    fun hε0 hε ↦ theorem_18_maj_two_pow (le_max_left 1 N) hε0 hε⟩

/-- **Theorem 18 (part 4 — upper bound for all Boolean functions)**: for $n \ge 1$ and
$\varepsilon \ge 2^{-(n+1)}$, every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ admits a torus
polynomial $\varepsilon$-approximation of total degree at most $n - 1$. -/
theorem theorem_18_upper {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 1 / (2 : ℝ) ^ (n + 1) ≤ ε)
    (f : BooleanFunction n) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ n - 1 ∧ IsTorusApprox P ε f := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  let γ₀ : Finset (Fin n) → ℝ := fun S ↦ (-1 : ℝ) ^ (S.card + n)
  let K : ℤ := ∑ S : Finset (Fin n),
    ((f (setToBitString S)).toNat : ℤ) * (-1 : ℤ) ^ (S.card + n)
  let Z : BitString n → ℤ := fun a ↦
    if a = setToBitString ∅ then -((-1 : ℤ) ^ n) * (K / 2) else 0
  have hγ₀_l1 : l1Norm γ₀ = (2 : ℝ) ^ n := by
    rw [l1Norm_eq]
    have h1 : ∑ S : Finset (Fin n), |γ₀ S| = ∑ _S : Finset (Fin n), (1 : ℝ) :=
      Finset.sum_congr rfl fun S _ ↦ by simp [γ₀]
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hinner_γ₀ : |∑ S : Finset (Fin n), targetVec f Z S * γ₀ S| ≤ 1 / 2 := by
    have hZpart : ∑ S : Finset (Fin n), (Z (setToBitString S) : ℝ) * γ₀ S =
        -((K / 2 : ℤ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      have hrest : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          (Z (setToBitString S) : ℝ) * γ₀ S = 0 := Finset.sum_eq_zero fun S hS ↦ by
        have hne : setToBitString S ≠ setToBitString ∅ := fun h ↦ by
          have := congrArg bitStringToSet h
          simp only [bitStringToSet_setToBitString] at this
          exact (Finset.mem_erase.mp hS).1 this
        simp [Z, hne]
      rw [hrest, add_zero]
      simp only [Z, ↓reduceIte, γ₀, Finset.card_empty, zero_add]; push_cast
      have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination -((K / 2 : ℤ) : ℝ) * hsq
    have hfpart : ∑ S : Finset (Fin n),
        (bitVal ℝ (f (setToBitString S)) / 2) * γ₀ S = (K : ℝ) / 2 := by
      simp only [K, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      cases h : f (setToBitString S) <;> simp [bitVal, γ₀]; ring
    have hsplit : ∑ S : Finset (Fin n), targetVec f Z S * γ₀ S = ((K % 2 : ℤ) : ℝ) / 2 := by
      have hsum : ∑ S : Finset (Fin n), targetVec f Z S * γ₀ S =
          (∑ S : Finset (Fin n), (Z (setToBitString S) : ℝ) * γ₀ S) +
            ∑ S : Finset (Fin n), (bitVal ℝ (f (setToBitString S)) / 2) * γ₀ S := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ ↦ by rw [targetVec_eq]; ring
      rw [hsum, hZpart, hfpart]
      have hdivr : ((K % 2 : ℤ) : ℝ) + 2 * ((K / 2 : ℤ) : ℝ) = (K : ℝ) := by
        exact_mod_cast Int.emod_add_mul_ediv K 2
      linarith
    rw [hsplit]
    have hmod_lor : (0 : ℝ) ≤ ((K % 2 : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg K (by norm_num)
    have hmod_hir : ((K % 2 : ℤ) : ℝ) ≤ 1 := by
      have := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 2)
      exact_mod_cast (show K % 2 ≤ 1 by omega)
    rw [abs_of_nonneg (by linarith)]; linarith
  have hnotGood : ¬ IsGood (n - 1) f ε Z := by
    rintro ⟨γ, hγ, hlt⟩
    rcases (mem_nullspace_inclMatrix_iff n (n - 1) γ).mp hγ with ⟨c, rfl⟩
    let u : {S : Finset (Fin n) // n - 1 < S.card} := ⟨Finset.univ, by simp; omega⟩
    have hu_uniq : ∀ T : {S : Finset (Fin n) // n - 1 < S.card}, T = u := fun T ↦ Subtype.ext <|
      Finset.eq_univ_of_card T.1 (by
        have hle : T.1.card ≤ n := by simpa using Finset.card_le_univ T.1
        have := T.2; simp; omega)
    have hcol : constr4Matrix n (n - 1) *ᵥ c = fun S ↦ c u * γ₀ S := by
      funext S
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_eq_single u (fun T hT ↦ absurd (hu_uniq T) hT)]
      rw [constr4Matrix_eq]
      simp only [u, Finset.subset_univ, tailAfter_pred_univ_empty hn, Finset.empty_subset,
        and_self, ↓reduceIte, Finset.card_univ, Fintype.card_fin, γ₀]
      ring
    rw [hcol] at hlt
    have hsum_c : targetVec f Z ⬝ᵥ (fun S ↦ c u * γ₀ S) =
        c u * ∑ S : Finset (Fin n), targetVec f Z S * γ₀ S := by
      simp only [dotProduct]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
    have hl1_c : l1Norm (fun S ↦ c u * γ₀ S) = |c u| * (2 : ℝ) ^ n := by
      rw [l1Norm_const_mul, hγ₀_l1]
    have hhalf_le : (1 / 2 : ℝ) ≤ ε * (2 : ℝ) ^ n := by
      have hmul := mul_le_mul_of_nonneg_right hε (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      have hsimp : 1 / (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n = 1 / 2 := by
        rw [pow_succ]; field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
      linarith
    rw [hsum_c, abs_mul, hl1_c] at hlt
    have hle : |c u| * |∑ S : Finset (Fin n), targetVec f Z S * γ₀ S| ≤
        ε * (|c u| * (2 : ℝ) ^ n) :=
      calc |c u| * |∑ S : Finset (Fin n), targetVec f Z S * γ₀ S|
          ≤ |c u| * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hinner_γ₀ (abs_nonneg _)
        _ ≤ |c u| * (ε * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hhalf_le (abs_nonneg _)
        _ = ε * (|c u| * (2 : ℝ) ^ n) := by ring
    exact not_lt_of_ge hle hlt
  have hnotAll : ¬ ∀ P : MvPolynomial (Fin n) ℝ, IsTorusApprox P ε f → n - 1 < P.totalDegree :=
    fun hall ↦ hnotGood ((theorem_8 hε0 f).mp hall Z)
  push Not at hnotAll
  rcases hnotAll with ⟨P, hPapprox, hPdeg⟩
  exact ⟨P, hPdeg, hPapprox⟩

private lemma binomialMatrix_pred_mulVec_altChoose {n : ℕ} (hn : 1 ≤ n) :
    binomialMatrix n (n - 1) *ᵥ
        (fun i : Fin (n + 1) ↦ (-1 : ℝ) ^ i.val * (n.choose i.val : ℝ)) =
      0 := by
  funext j
  rw [binomialMatrix_mulVec_apply, Pi.zero_apply]
  have hj_lt : j.val < n := by omega
  have hrange :
      ∑ i : Fin (n + 1), (i.val.choose j.val : ℝ) * ((-1 : ℝ) ^ i.val * (n.choose i.val : ℝ)) =
      ∑ i ∈ Finset.range (n + 1),
        (i.choose j.val : ℝ) * ((-1 : ℝ) ^ i * (n.choose i : ℝ)) :=
    Fin.sum_univ_eq_sum_range
      (fun i ↦ (i.choose j.val : ℝ) * ((-1 : ℝ) ^ i * (n.choose i : ℝ))) (n + 1)
  rw [hrange]
  have hsplit : n + 1 = j.val + (n - j.val + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hlow : ∑ i ∈ Finset.range j.val,
      (i.choose j.val : ℝ) * ((-1 : ℝ) ^ i * (n.choose i : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]; simp
  rw [hlow, zero_add]
  have hterm : ∀ t ∈ Finset.range (n - j.val + 1),
      ((j.val + t).choose j.val : ℝ) * ((-1 : ℝ) ^ (j.val + t) * (n.choose (j.val + t) : ℝ)) =
      ((n.choose j.val : ℝ) * (-1 : ℝ) ^ j.val) *
        ((-1 : ℝ) ^ t * ((n - j.val).choose t : ℝ)) := fun t _ ↦ by
    have hch : (n.choose (j.val + t) : ℝ) * ((j.val + t).choose j.val : ℝ) =
        (n.choose j.val : ℝ) * ((n - j.val).choose t : ℝ) := by
      have hnat := Nat.choose_mul (n := n) (k := j.val + t) (s := j.val) (Nat.le_add_right _ _)
      rw [add_tsub_cancel_left] at hnat
      exact_mod_cast hnat
    rw [pow_add]
    linear_combination (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ t * hch
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have halt : ∑ t ∈ Finset.range (n - j.val + 1),
      (-1 : ℝ) ^ t * ((n - j.val).choose t : ℝ) = 0 := by
    have h := add_pow (-1 : ℝ) 1 (n - j.val)
    rw [neg_add_cancel, zero_pow (by omega : n - j.val ≠ 0)] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ ↦ by simp
  rw [halt, mul_zero]

private lemma ker_binomialMatrix_pred {n : ℕ} (hn : 1 ≤ n) {ψ : Fin (n + 1) → ℝ}
    (hψ : binomialMatrix n (n - 1) *ᵥ ψ = 0) :
    ψ = fun i ↦ ψ ⟨0, Nat.zero_lt_succ n⟩ * ((-1 : ℝ) ^ i.val * (n.choose i.val : ℝ)) := by
  let ψ₀ : Fin (n + 1) → ℝ := fun i ↦ (-1 : ℝ) ^ i.val * (n.choose i.val : ℝ)
  let c : ℝ := ψ ⟨0, Nat.zero_lt_succ n⟩
  let w : Fin (n + 1) → ℝ := fun i ↦ ψ i - c * ψ₀ i
  have hw0 : w 0 = 0 := by simp [w, ψ₀, c]
  have hwnull : binomialMatrix n (n - 1) *ᵥ w = 0 := by
    have hw_eq : w = ψ - c • ψ₀ := by
      funext i; simp [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hw_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hψ,
      binomialMatrix_pred_mulVec_altChoose hn, smul_zero, sub_zero]
  have hrow : ∀ j : ℕ, j < n →
      ∑ t : Fin n, ((t.val + 1).choose j : ℝ) * w t.succ = 0 := by
    intro j hj
    have h := congrFun hwnull ⟨j, by omega⟩
    rw [binomialMatrix_mulVec_apply, Pi.zero_apply, Fin.sum_univ_succ] at h
    simpa [hw0] using h
  let S : ℕ → ℝ := fun j ↦ ∑ t : Fin n, (t.val.choose j : ℝ) * w t.succ
  have hS : ∀ j : ℕ, j < n → S j = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa [S] using hrow 0 hj
    | succ j ih =>
      intro hj
      have hstep := hrow (j + 1) hj
      have hdecomp : ∑ t : Fin n, ((t.val + 1).choose (j + 1) : ℝ) * w t.succ =
          S j + S (j + 1) := by
        simp only [S, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Nat.choose_succ_succ t.val j]; push_cast; ring
      linarith [ih (by omega)]
  have hw_pos : ∀ k : ℕ, ∀ t : Fin n, n - 1 - t.val = k → w t.succ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t ht
      have hSt := hS t.val t.isLt
      simp only [S] at hSt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hSt
      have hrest : ∑ s ∈ Finset.univ.erase t, (s.val.choose t.val : ℝ) * w s.succ = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hs).1) with hlt | hgt
        · rw [Nat.choose_eq_zero_of_lt hlt]; simp
        · rw [ih (n - 1 - s.val) (by omega) s rfl, mul_zero]
      rw [hrest, add_zero, Nat.choose_self, Nat.cast_one, one_mul] at hSt
      exact hSt
  funext i
  have hwi : w i = 0 := by
    refine Fin.cases hw0 (fun t ↦ hw_pos (n - 1 - t.val) t rfl) i
  dsimp only [w, c, ψ₀] at hwi
  linarith

/-- **Theorem 18 (part 5 — symmetric upper bound)**: for $n \ge 1$ and
$\varepsilon \ge 2^{-(n+1)}$, every symmetric Boolean function on $\{0, 1\}^n$ admits a symmetric
torus polynomial $\varepsilon$-approximation of total degree at most $n - 1$. -/
theorem theorem_18_upper_sym {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 1 / (2 : ℝ) ^ (n + 1) ≤ ε)
    (f : Fin (n + 1) → Bool) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ n - 1 ∧ IsSymTorusApprox P ε (ofWeightProfile f) := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  let ψ₀ : Fin (n + 1) → ℝ := fun i ↦ (-1 : ℝ) ^ i.val * (n.choose i.val : ℝ)
  let K : ℤ := ∑ i : Fin (n + 1),
    ((f i).toNat : ℤ) * ((-1 : ℤ) ^ i.val * (n.choose i.val : ℤ))
  let i₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let Z : Fin (n + 1) → ℤ := fun i ↦ if i = i₀ then -(K / 2) else 0
  have hψ₀_l1 : l1Norm ψ₀ = (2 : ℝ) ^ n := by
    rw [l1Norm_eq]
    have h1 : ∑ i : Fin (n + 1), |ψ₀ i| = ∑ i : Fin (n + 1), (n.choose i.val : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [ψ₀, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_of_nonneg (Nat.cast_nonneg (n.choose i.val))
    rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℝ)) (n + 1)]
    exact_mod_cast Nat.sum_range_choose n
  have hinner_ψ₀ : |∑ i : Fin (n + 1), symTargetVec f Z i * ψ₀ i| ≤ 1 / 2 := by
    have hZpart : ∑ i : Fin (n + 1), (Z i : ℝ) * ψ₀ i = -((K / 2 : ℤ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (Z i : ℝ) * ψ₀ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [Z, (Finset.mem_erase.mp hi).1]
      rw [hrest, add_zero]; simp [Z, ψ₀, i₀]
    have hfpart : ∑ i : Fin (n + 1), (bitVal ℝ (f i) / 2) * ψ₀ i = (K : ℝ) / 2 := by
      simp only [K, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases h : f i <;> simp [bitVal, ψ₀]; ring
    have hsplit : ∑ i : Fin (n + 1), symTargetVec f Z i * ψ₀ i = ((K % 2 : ℤ) : ℝ) / 2 := by
      have hsum : ∑ i : Fin (n + 1), symTargetVec f Z i * ψ₀ i =
          (∑ i : Fin (n + 1), (Z i : ℝ) * ψ₀ i) +
            ∑ i : Fin (n + 1), (bitVal ℝ (f i) / 2) * ψ₀ i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [symTargetVec_eq]; ring
      rw [hsum, hZpart, hfpart]
      have hdivr : ((K % 2 : ℤ) : ℝ) + 2 * ((K / 2 : ℤ) : ℝ) = (K : ℝ) := by
        exact_mod_cast Int.emod_add_mul_ediv K 2
      linarith
    rw [hsplit]
    have hmod_lor : (0 : ℝ) ≤ ((K % 2 : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg K (by norm_num)
    have hmod_hir : ((K % 2 : ℤ) : ℝ) ≤ 1 := by
      have := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 2)
      exact_mod_cast (show K % 2 ≤ 1 by omega)
    rw [abs_of_nonneg (by linarith)]; linarith
  have hnotGood : ¬ IsGoodSym (n - 1) f ε Z := by
    rintro ⟨ψ, hψ, hlt⟩
    have hcol : ψ = fun i ↦ ψ i₀ * ψ₀ i := ker_binomialMatrix_pred hn hψ
    rw [hcol] at hlt
    have hsum_x : symTargetVec f Z ⬝ᵥ (fun i ↦ ψ i₀ * ψ₀ i) =
        ψ i₀ * ∑ i : Fin (n + 1), symTargetVec f Z i * ψ₀ i := by
      simp only [dotProduct]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hl1_x : l1Norm (fun i ↦ ψ i₀ * ψ₀ i) = |ψ i₀| * (2 : ℝ) ^ n := by
      rw [l1Norm_const_mul, hψ₀_l1]
    have hhalf_le : (1 / 2 : ℝ) ≤ ε * (2 : ℝ) ^ n := by
      have hmul := mul_le_mul_of_nonneg_right hε (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      have hsimp : 1 / (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n = 1 / 2 := by
        rw [pow_succ]; field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
      linarith
    rw [hsum_x, abs_mul, hl1_x] at hlt
    have hle : |ψ i₀| * |∑ i : Fin (n + 1), symTargetVec f Z i * ψ₀ i| ≤
        ε * (|ψ i₀| * (2 : ℝ) ^ n) :=
      calc |ψ i₀| * |∑ i : Fin (n + 1), symTargetVec f Z i * ψ₀ i|
          ≤ |ψ i₀| * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hinner_ψ₀ (abs_nonneg _)
        _ ≤ |ψ i₀| * (ε * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hhalf_le (abs_nonneg _)
        _ = ε * (|ψ i₀| * (2 : ℝ) ^ n) := by ring
    exact not_lt_of_ge hle hlt
  have hnotAll : ¬ ∀ P : MvPolynomial (Fin n) ℝ,
      IsSymTorusApprox P ε (ofWeightProfile f) → n - 1 < P.totalDegree :=
    fun hall ↦ hnotGood ((theorem_19 hε0 f).mp hall Z)
  push Not at hnotAll
  rcases hnotAll with ⟨P, hPapprox, hPdeg⟩
  exact ⟨P, hPdeg, hPapprox⟩

end Papers.lipics_itcs_2026_88

end
