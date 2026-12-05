module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.Varieties
public import Papers.arxiv_2609_25843.CommWords
public import PaperLib.Algebra.Semiring.TwoElementIdempotent
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs

import PaperLib.Optimization.IntegerProgramming.Farkas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order

/-!
# The Max-Plus Algebra, Finite Truncations, and the Limit Algebra `TR6`

This module re-exports `Varieties` and `CommWords`, constructs the max-plus semiring `MaxPlusNat`,
the max-plus variety `varM` and its subvarieties `varW k`, `varD`, `varP k`, establishes content
inclusion and the Farkas-based convex-hull characterization of max-plus absorption identities,
constructs the finite truncations `Truncation k` inside `varM`, and formalizes the six-element
limit algebra `TR6` together with the syntactic characterization of its absorption failures and its
membership in `varM` and `varW 2`, all proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.MaxPlusNat`, `Papers.arxiv_2609_25843.varM`,
  `Papers.arxiv_2609_25843.varW`, `Papers.arxiv_2609_25843.varD`,
  `Papers.arxiv_2609_25843.varP`,
  `Papers.arxiv_2609_25843.content_subset_of_satisfies_maxPlusNat`,
  `Papers.arxiv_2609_25843.satisfies_maxPlusNat_absorb_iff_convex`,
  `Papers.arxiv_2609_25843.Truncation`, `Papers.arxiv_2609_25843.bundled_truncation_mem_varM`.
- `Papers.arxiv_2609_25843.TR6`, `Papers.arxiv_2609_25843.not_satisfies_eqP_TR6`,
  `Papers.arxiv_2609_25843.not_satisfies_absorb_TR6_iff`,
  `Papers.arxiv_2609_25843.bundled_TR6_mem_varM`,
  `Papers.arxiv_2609_25843.bundled_TR6_mem_varW_two`.

## Source correspondence

- Source file: `SY.tex`:
  - Section 2: `TR6` and `\eqref{failed-id}`–`\eqref{partition}` (`not_satisfies_absorb_TR6_iff`).
  - `\eqref{content-N}` (lines 525–528): `content_subset_of_satisfies_maxPlusNat`.
  - `\eqref{truncations}` (lines 561–565): `Truncation`.
  - `\eqref{convex}` (lines 626–633): `satisfies_maxPlusNat_absorb_iff_convex`.
  - `\eqref{W-D}` (lines 740–745) and `\eqref{Pk}` (lines 889–892): `varW`, `varD`, `varP`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### `MaxPlusNat`, Subvarieties, and Convex-Hull Criterion -/

section MaxPlusAndTruncations

/-- The max-plus semiring `(ℕ, max, +)` on nonnegative integers. -/
@[ext] structure MaxPlusNat : Type where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

namespace MaxPlusNat

/-- `AddIdempSemiring` instance on `MaxPlusNat` with `max` as `+` and `+` as `*`. -/
instance instAddIdempSemiring : AddIdempSemiring MaxPlusNat where
  add a b := ⟨max a.val b.val⟩
  mul a b := ⟨a.val + b.val⟩
  add_assoc _ _ _ := MaxPlusNat.ext (max_assoc _ _ _)
  add_comm _ _ := MaxPlusNat.ext (max_comm _ _)
  add_self _ := MaxPlusNat.ext (max_self _)
  mul_assoc _ _ _ := MaxPlusNat.ext (add_assoc _ _ _)
  left_distrib a b c := MaxPlusNat.ext (Nat.add_max_add_left a.val b.val c.val).symm
  right_distrib a b c := MaxPlusNat.ext (Nat.add_max_add_right a.val b.val c.val).symm

/-- `CommSemigroup` instance on `MaxPlusNat`. -/
instance instCommSemigroup : CommSemigroup MaxPlusNat where
  toSemigroup := instAddIdempSemiring.toSemigroup
  mul_comm _ _ := MaxPlusNat.ext (add_comm _ _)

/-- Numerical value of addition in `MaxPlusNat` is `max`. -/
@[simp, grind =] theorem val_add (a b : MaxPlusNat) : (a + b).val = max a.val b.val := rfl

/-- Numerical value of multiplication in `MaxPlusNat` is numerical `+`. -/
@[simp, grind =] theorem val_mul (a b : MaxPlusNat) : (a * b).val = a.val + b.val := rfl

/-- Natural additive order `natLE` on `MaxPlusNat` coincides with `≤` on `ℕ`. -/
theorem natLE_iff {a b : MaxPlusNat} :
    AddIdempSemiring.natLE a b ↔ a.val ≤ b.val := by
  rw [AddIdempSemiring.natLE_iff, MaxPlusNat.ext_iff, val_add, max_eq_right_iff]

/-- Numerical value of `powPos x k` (`1 ≤ k`) is `k * x.val`. -/
@[simp, grind =] theorem val_powPos (x : MaxPlusNat) {k : ℕ} (hk : 1 ≤ k) :
    (powPos x k).val = k * x.val := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨m, rfl⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [powPos_succ x (Nat.succ_pos m), val_mul, ih (Nat.succ_pos m)]
    simp only [Nat.succ_eq_add_one]; ring

/-- Numerical value of `finsetSum` in `MaxPlusNat` is `Finset.sup'`. -/
theorem val_finsetSum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → MaxPlusNat) :
    (AddIdempSemiring.finsetSum s hs f).val = s.sup' hs (fun i ↦ (f i).val) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s' _ hs' ih =>
    simp_rw [Finset.cons_eq_insert]
    rw [AddIdempSemiring.finsetSum_insert hs', val_add, ih, Finset.sup'_insert hs']

/-- Evaluating `w` in `MaxPlusNat` yields `∑ x ∈ w.content, w.count x * (v x).val`. -/
theorem val_eval_commWord {α : Type*} [DecidableEq α] (v : α → MaxPlusNat) (w : CommWord α) :
    (w.eval v).val = ∑ x ∈ w.content, w.count x * (v x).val := by
  induction w using CommWord.recOnMul with
  | of a => simp
  | mul w₁ w₂ ih₁ ih₂ =>
    have hc : ∀ u : CommWord α, u.content ⊆ (w₁ * w₂).content →
        ∑ x ∈ u.content, u.count x * (v x).val =
          ∑ x ∈ (w₁ * w₂).content, u.count x * (v x).val := fun u hsub ↦
      Finset.sum_subset hsub fun x _ hnx ↦ by
        have h0 : u.count x = 0 := by
          by_contra hc; exact hnx (CommWord.mem_content_iff_count_pos.mpr (Nat.pos_of_ne_zero hc))
        simp [h0]
    rw [CommWord.eval_mul, val_mul, ih₁, ih₂, hc w₁ (by simp), hc w₂ (by simp),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [CommWord.count_mul, add_mul]

/-- Over a `Fintype α`, `(w.eval v).val = ∑ x : α, w.count x * (v x).val`. -/
theorem val_eval_commWord_fintype {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → MaxPlusNat) (w : CommWord α) :
    (w.eval v).val = ∑ x : α, w.count x * (v x).val := by
  rw [val_eval_commWord]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx ↦ ?_
  have h0 : w.count x = 0 := by
    by_contra hc; exact hnx (CommWord.mem_content_iff_count_pos.mpr (Nat.pos_of_ne_zero hc))
  simp [h0]

end MaxPlusNat

/-- `MaxPlusNat` satisfies `sigmaA` and belongs to `varA`. -/
theorem bundled_maxPlusNat_mem_varA : AddIdempSemiring.bundled MaxPlusNat ∈ varA := by
  rw [varA_def, mem_aiVarietyModels_iff, sigmaA_def]
  intro e he
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he1
  · change SatisfiesEquation MaxPlusNat eqA.2.1 eqA.2.2
    rw [satisfiesEquation_eqA_iff]; intro x y; apply MaxPlusNat.ext; simp
  · rcases Finset.mem_insert.mp he1 with rfl | hecomm
    · change SatisfiesEquation MaxPlusNat eqB.2.1 eqB.2.2
      rw [satisfiesEquation_eqB_iff]; intro x y; apply MaxPlusNat.ext; simp; omega
    · change SatisfiesEquation MaxPlusNat e.2.1 e.2.2
      exact satisfies_commAiAxioms e hecomm

/-- The max-plus variety `varM` generated by `MaxPlusNat`. -/
def varM : AiVariety := aiVarietyOf MaxPlusNat

/-- Definitional equality for `varM`. -/
theorem varM_def : varM = aiVarietyOf MaxPlusNat := rfl

/-- `MaxPlusNat` belongs to `varM`. -/
theorem bundled_maxPlusNat_mem_varM : AddIdempSemiring.bundled MaxPlusNat ∈ varM :=
  bundled_mem_aiVarietyOf MaxPlusNat

/-- `varM ≤ varA`. -/
theorem varM_le_varA : varM ≤ varA := by
  rw [AiVariety.le_iff, varM_def, coe_aiVarietyOf, AddIdempSemiring.variety_def]
  have hcl := isEquationalVariety_iff_closed.mp varA.isEquationalVariety
  exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr
    (Set.singleton_subset_iff.mpr bundled_maxPlusNat_mem_varA)

/-- Subvariety `varW k := varM ⊓ aiVarietyModels {greatestPowEq k}`. -/
def varW (k : ℕ) : AiVariety := varM ⊓ aiVarietyModels {greatestPowEq k}

/-- Definitional equality for `varW`. -/
theorem varW_def (k : ℕ) : varW k = varM ⊓ aiVarietyModels {greatestPowEq k} := rfl

/-- Subvariety `varD := varM ⊓ aiVarietyModels {greatestPowEq 3, prodSquaresGreatestEq}`. -/
def varD : AiVariety := varM ⊓ aiVarietyModels {greatestPowEq 3, prodSquaresGreatestEq}

/-- Definitional equality for `varD`. -/
theorem varD_def :
    varD = varM ⊓ aiVarietyModels {greatestPowEq 3, prodSquaresGreatestEq} := rfl

/-- Subvariety `varP k := varM ⊓ aiVarietyModels {powerStabEq k}`. -/
def varP (k : ℕ) : AiVariety := varM ⊓ aiVarietyModels {powerStabEq k}

/-- Definitional equality for `varP`. -/
theorem varP_def (k : ℕ) : varP k = varM ⊓ aiVarietyModels {powerStabEq k} := rfl

/-- Content inclusion in `MaxPlusNat`: if `u ≈ u + q` holds in `MaxPlusNat`, then
`q.content ⊆ u.varFinset`. -/
theorem content_subset_of_satisfies_maxPlusNat {α : Type*} [LinearOrder α]
    {u : addIdempSemiring.Term α} {q : CommWord α}
    (h : SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm)) :
    q.content ⊆ u.varFinset := by
  intro a ha
  by_contra hna
  let v : α → MaxPlusNat := fun x ↦ if x = a then ⟨1⟩ else ⟨0⟩
  have hv_u : (u.realize v).val = 0 := by
    rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum]
    have hzero : ∀ w ∈ commWordSupport u, (w.eval v).val = 0 := fun w hw ↦ by
      rw [MaxPlusNat.val_eval_commWord]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxa : x ≠ a := fun hEq ↦ hna
        ((varFinset_eq_biUnion_content u).symm ▸ Finset.mem_biUnion.mpr ⟨w, hw, hEq ▸ hx⟩)
      simp [v, hxa]
    exact Nat.le_zero.mp ((Finset.sup'_le_iff _ _).mpr fun w hw ↦ (hzero w hw).le)
  have hv_q : 1 ≤ (q.eval v).val := by
    rw [MaxPlusNat.val_eval_commWord]
    have hterm : q.count a * (v a).val ≤
        ∑ x ∈ q.content, q.count x * (v x).val :=
      Finset.single_le_sum (f := fun x ↦ q.count x * (v x).val) (fun _ _ ↦ Nat.zero_le _) ha
    have h1 : q.count a ≤ ∑ x ∈ q.content, q.count x * (v x).val := by
      simpa [v] using hterm
    exact (CommWord.mem_content_iff_count_pos.mp ha).trans_le h1
  have hle : AddIdempSemiring.natLE (q.eval v) (u.realize v) := by
    rw [AddIdempSemiring.natLE_iff, add_comm, ← CommWord.realize_toTerm,
      ← AddIdempSemiring.realize_addTerm]
    exact (h v).symm
  rw [MaxPlusNat.natLE_iff, hv_u] at hle
  omega

/-- Convex-hull characterization of single-word absorption in `MaxPlusNat`. -/
theorem satisfies_maxPlusNat_absorb_iff_convex {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (q : CommWord (Fin n)) :
    SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm) ↔
      ∃ lam : CommWord (Fin n) → ℚ,
        (∀ w ∈ commWordSupport u, 0 ≤ lam w) ∧
        (∑ w ∈ commWordSupport u, lam w = 1) ∧
        ∀ j : Fin n, (q.count j : ℚ) ≤ ∑ w ∈ commWordSupport u, lam w * (w.count j : ℚ) := by
  classical
  let S : Finset (CommWord (Fin n)) := commWordSupport u
  let A : Matrix (Fin n) S ℚ := Matrix.of fun j w ↦ -(w.1.count j : ℚ)
  let b : Fin n → ℚ := fun j ↦ -(q.count j : ℚ)
  let E : Matrix (Fin 1) S ℚ := Matrix.of fun _ _ ↦ 1
  let d : Fin 1 → ℚ := fun _ ↦ 1
  have hprimal :
      (∃ x : S → ℚ, 0 ≤ x ∧ A.mulVec x ≤ b ∧ E.mulVec x = d) ↔
      (∃ lam : CommWord (Fin n) → ℚ,
        (∀ w ∈ S, 0 ≤ lam w) ∧
        (∑ w ∈ S, lam w = 1) ∧
        ∀ j : Fin n, (q.count j : ℚ) ≤ ∑ w ∈ S, lam w * (w.count j : ℚ)) := by
    constructor
    · rintro ⟨x, hx0, hAx, hEx⟩
      refine ⟨fun w ↦ if hw : w ∈ S then x ⟨w, hw⟩ else 0, fun w hw ↦ by simpa [hw] using hx0 _,
        ?_, fun j ↦ ?_⟩
      · have h0 := congrFun hEx 0
        rw [← Finset.sum_attach S]
        simpa [E, d, Matrix.mulVec, dotProduct, Finset.sum_coe_sort_eq_attach] using h0
      · have hj := hAx j
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
          Finset.sum_neg_distrib, neg_le_neg_iff] at hj
        have hsum : (∑ w ∈ S, (if hw : w ∈ S then x ⟨w, hw⟩ else 0) * (w.count j : ℚ)) =
            ∑ w : S, (w.1.count j : ℚ) * x w := by
          rw [← Finset.sum_attach S]
          exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2, mul_comm]
        rwa [hsum]
    · rintro ⟨lam, h0, hsum, hle⟩
      refine ⟨fun w ↦ lam w.1, fun w ↦ h0 w.1 w.2, fun j ↦ ?_, funext fun _ ↦ ?_⟩
      · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
          Finset.sum_neg_distrib, neg_le_neg_iff]
        have hsumj : (∑ w : S, (w.1.count j : ℚ) * lam w.1) =
            ∑ w ∈ S, lam w * (w.count j : ℚ) := by
          rw [← Finset.sum_attach S (fun w ↦ lam w * (w.count j : ℚ))]
          exact Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
        rw [hsumj]; exact hle j
      · rw [← Finset.sum_attach S (fun w ↦ lam w)] at hsum
        simpa [E, d, Matrix.mulVec, dotProduct] using hsum
  constructor
  · intro hsat
    rw [← hprimal, Matrix.exists_nonneg_mulVec_le_and_eq_iff A b E d]
    intro y t hy hAt
    have ht : ∀ w ∈ S, ∑ j : Fin n, (w.count j : ℚ) * y j ≤ t 0 := fun w hw ↦ by
      have h0 := hAt ⟨w, hw⟩
      dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, E,
        Matrix.of_apply] at h0
      simp only [Pi.zero_apply, neg_mul, Finset.sum_neg_distrib, Fintype.sum_unique,
        Fin.default_eq_zero, one_mul] at h0
      linarith
    let D : ℕ := ∏ j : Fin n, (y j).den
    have hDpos : 0 < D := Finset.prod_pos fun j _ ↦ (y j).pos
    let v : Fin n → MaxPlusNat := fun j ↦ ⟨D / (y j).den * (y j).num.toNat⟩
    have hv_rat : ∀ j : Fin n, ((v j).val : ℚ) = (D : ℚ) * y j := fun j ↦ by
      have hy0 : 0 ≤ (y j).num := Rat.num_nonneg.mpr (hy j)
      have hdvd : (y j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hD_eq : D = (D / (y j).den) * (y j).den := (Nat.div_mul_cancel hdvd).symm
      have hden_ne : ((y j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y j).den_nz
      calc
        ((v j).val : ℚ) = ((D / (y j).den : ℕ) : ℚ) * ((y j).num.toNat : ℚ) := by
          simp [v]
        _ = ((D / (y j).den : ℕ) : ℚ) * ((y j).num : ℚ) := by
          congr 1; exact_mod_cast Int.toNat_of_nonneg hy0
        _ = ((D / (y j).den * (y j).den : ℕ) : ℚ) * (((y j).num : ℚ) / ((y j).den : ℚ)) := by
          push_cast; field_simp [hden_ne]
        _ = (D : ℚ) * y j := by rw [← hD_eq, Rat.num_div_den]
    have hle_u : AddIdempSemiring.natLE (q.eval v) (u.realize v) := by
      rw [AddIdempSemiring.natLE_iff, add_comm, ← CommWord.realize_toTerm,
        ← AddIdempSemiring.realize_addTerm]
      exact (hsat v).symm
    rw [MaxPlusNat.natLE_iff, realize_eq_finsetSum_commWordSupport,
      MaxPlusNat.val_finsetSum] at hle_u
    obtain ⟨w, hwS, hw_eq⟩ := Finset.exists_mem_eq_sup' (commWordSupport_nonempty u)
      (fun w ↦ (w.eval v).val)
    have hqwQ : ((q.eval v).val : ℚ) ≤ ((w.eval v).val : ℚ) := by exact_mod_cast hw_eq ▸ hle_u
    have hq_eq : ((q.eval v).val : ℚ) = (D : ℚ) * ∑ j : Fin n, (q.count j : ℚ) * y j := by
      rw [MaxPlusNat.val_eval_commWord_fintype]; push_cast
      simp_rw [hv_rat, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hw_eqQ : ((w.eval v).val : ℚ) = (D : ℚ) * ∑ j : Fin n, (w.count j : ℚ) * y j := by
      rw [MaxPlusNat.val_eval_commWord_fintype]; push_cast
      simp_rw [hv_rat, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hDposQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
    have hmain : ∑ j : Fin n, (q.count j : ℚ) * y j ≤ t 0 :=
      le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left (ht w hwS) hDposQ.le]) hDposQ
    simp only [b, d, dotProduct, neg_mul, Finset.sum_neg_distrib, Fintype.sum_unique,
      Fin.default_eq_zero]
    linarith
  · rintro ⟨lam, h0, hsum, hle⟩ v
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff, MaxPlusNat.natLE_iff]
    by_contra hlt
    push Not at hlt
    have hle_w : ∀ w ∈ S, ((w.eval v).val : ℚ) ≤ ((u.realize v).val : ℚ) := fun w hw ↦ by
      exact_mod_cast (by
        rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum]
        exact Finset.le_sup' (fun w' ↦ (w'.eval v).val) hw)
    have hq_rat : ((q.eval v).val : ℚ) ≤ ((u.realize v).val : ℚ) := by
      calc
        ((q.eval v).val : ℚ) = ∑ j : Fin n, (q.count j : ℚ) * ((v j).val : ℚ) := by
          rw [MaxPlusNat.val_eval_commWord_fintype]; push_cast; rfl
        _ ≤ ∑ j : Fin n, (∑ w ∈ S, lam w * (w.count j : ℚ)) * ((v j).val : ℚ) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle j) (Nat.cast_nonneg _)
        _ = ∑ w ∈ S, lam w * ((w.eval v).val : ℚ) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [MaxPlusNat.val_eval_commWord_fintype]; push_cast
          simp_rw [← Finset.mul_sum]
        _ ≤ ∑ w ∈ S, lam w * ((u.realize v).val : ℚ) :=
          Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (hle_w w hw) (h0 w hw)
        _ = ((u.realize v).val : ℚ) := by rw [← Finset.sum_mul, hsum, one_mul]
    have hq_nat : (q.eval v).val ≤ (u.realize v).val := by exact_mod_cast hq_rat
    omega

/-- Finite truncation `A_k` of `MaxPlusNat` on `{0, ..., k}`. -/
@[ext] structure Truncation (k : ℕ) : Type where
  /-- Element in `{0, ..., k}`. -/
  val : Fin (k + 1)
  deriving DecidableEq

namespace Truncation

/-- `Fintype` instance on `Truncation k`. -/
instance instFintype (k : ℕ) : Fintype (Truncation k) :=
  Fintype.ofEquiv (Fin (k + 1)) ⟨Truncation.mk, Truncation.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Cardinality of `Truncation k` is `k + 1`. -/
@[simp] theorem card_truncation (k : ℕ) : Fintype.card (Truncation k) = k + 1 :=
  (Fintype.card_congr ⟨Truncation.mk, Truncation.val, fun _ ↦ rfl, fun _ ↦ rfl⟩).symm.trans
    (Fintype.card_fin _)

/-- Multiplicative identity `0` in `Truncation k`. -/
def zero (k : ℕ) : Truncation k := ⟨⟨0, Nat.zero_lt_succ k⟩⟩

/-- Definitional equality for `Truncation.zero`. -/
theorem zero_def (k : ℕ) : zero k = ⟨⟨0, Nat.zero_lt_succ k⟩⟩ := rfl

/-- Numerical value of `Truncation.zero k` is `0`. -/
@[simp, grind =] theorem val_zero (k : ℕ) : (zero k).val.1 = 0 := rfl

/-- Absorbing top element `k` in `Truncation k`. -/
def top (k : ℕ) : Truncation k := ⟨⟨k, Nat.lt_succ_self k⟩⟩

/-- Definitional equality for `Truncation.top`. -/
theorem top_def (k : ℕ) : top k = ⟨⟨k, Nat.lt_succ_self k⟩⟩ := rfl

/-- Numerical value of `Truncation.top k` is `k`. -/
@[simp, grind =] theorem val_top (k : ℕ) : (top k).val.1 = k := rfl

/-- `AddIdempSemiring` instance on `Truncation k`. -/
instance instAddIdempSemiring (k : ℕ) : AddIdempSemiring (Truncation k) where
  add a b := ⟨⟨max a.val.1 b.val.1, max_lt a.val.2 b.val.2⟩⟩
  mul a b := ⟨⟨min (a.val.1 + b.val.1) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩
  add_assoc a b c := Truncation.ext (Fin.ext (by change max (max _ _) _ = max _ (max _ _); omega))
  add_comm a b := Truncation.ext (Fin.ext (by change max _ _ = max _ _; omega))
  add_self a := Truncation.ext (Fin.ext (by change max _ _ = _; omega))
  mul_assoc a b c := Truncation.ext (Fin.ext (by
    change min (min (a.val.1 + b.val.1) k + c.val.1) k =
      min (a.val.1 + min (b.val.1 + c.val.1) k) k; omega))
  left_distrib a b c := Truncation.ext (Fin.ext (by
    change min (a.val.1 + max b.val.1 c.val.1) k =
      max (min (a.val.1 + b.val.1) k) (min (a.val.1 + c.val.1) k); omega))
  right_distrib a b c := Truncation.ext (Fin.ext (by
    change min (max a.val.1 b.val.1 + c.val.1) k =
      max (min (a.val.1 + c.val.1) k) (min (b.val.1 + c.val.1) k); omega))

/-- `CommSemigroup` instance on `Truncation k`. -/
instance instCommSemigroup (k : ℕ) : CommSemigroup (Truncation k) where
  toSemigroup := (instAddIdempSemiring k).toSemigroup
  mul_comm a b := Truncation.ext (Fin.ext (by change min (_ + _) k = min (_ + _) k; omega))

/-- Addition value in `Truncation k`. -/
@[simp, grind =] theorem val_add {k : ℕ} (a b : Truncation k) :
    (a + b).val.1 = max a.val.1 b.val.1 := rfl

/-- Multiplication value in `Truncation k`. -/
@[simp, grind =] theorem val_mul {k : ℕ} (a b : Truncation k) :
    (a * b).val.1 = min (a.val.1 + b.val.1) k := rfl

/-- `Truncation.zero k` is a left multiplicative identity. -/
@[simp] theorem zero_mul (k : ℕ) (a : Truncation k) : zero k * a = a :=
  Truncation.ext (Fin.ext (by change min (0 + a.val.1) k = a.val.1; have := a.val.2; omega))

/-- `Truncation.zero k` is a right multiplicative identity. -/
@[simp] theorem mul_zero (k : ℕ) (a : Truncation k) : a * zero k = a := by
  rw [mul_comm, zero_mul]

/-- `Truncation.top k` is an absorbing top element. -/
theorem isAbsorbingTop_top (k : ℕ) : AddIdempSemiring.IsAbsorbingTop (top k) := by
  rw [AddIdempSemiring.isAbsorbingTop_iff]
  refine ⟨fun x ↦ Truncation.ext (Fin.ext (by
      change max x.val.1 k = k; have := x.val.2; omega)),
    fun x ↦ Truncation.ext (Fin.ext (by
      change min (x.val.1 + k) k = k; omega)),
    fun x ↦ Truncation.ext (Fin.ext (by
      change min (k + x.val.1) k = k; omega))⟩

/-- Canonical surjective homomorphism `MaxPlusNat →[addIdempSemiring] Truncation k`. -/
def ofMaxPlusHom (k : ℕ) : MaxPlusNat →[addIdempSemiring] Truncation k where
  toFun n := ⟨⟨min n.val k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩
  map_fun' f x := by
    cases f
    · simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add]
      apply Truncation.ext; apply Fin.ext
      change min (max (x 0).val (x 1).val) k = max (min (x 0).val k) (min (x 1).val k)
      omega
    · simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul]
      apply Truncation.ext; apply Fin.ext
      change min ((x 0).val + (x 1).val) k = min (min (x 0).val k + min (x 1).val k) k
      omega
  map_rel' r := r.elim

/-- Numerical value of `ofMaxPlusHom k n` is `min n.val k`. -/
@[simp, grind =] theorem val_ofMaxPlusHom (k : ℕ) (n : MaxPlusNat) :
    (ofMaxPlusHom k n).val.1 = min n.val k := rfl

/-- `ofMaxPlusHom k` is surjective. -/
theorem ofMaxPlusHom_surjective (k : ℕ) : Function.Surjective (ofMaxPlusHom k) := fun a ↦
  ⟨⟨a.val.1⟩, Truncation.ext (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ a.val.2)))⟩

end Truncation

/-- Every finite truncation `Truncation k` belongs to `varM`. -/
theorem bundled_truncation_mem_varM (k : ℕ) :
    AddIdempSemiring.bundled (Truncation k) ∈ varM := by
  have hcl := (isEquationalVariety_iff_closed.mp varM.isEquationalVariety).1
  exact hcl ⟨AddIdempSemiring.bundled MaxPlusNat, bundled_maxPlusNat_mem_varM,
    Truncation.ofMaxPlusHom k, Truncation.ofMaxPlusHom_surjective k⟩

end MaxPlusAndTruncations

/-! ### The Six-Element Limit Algebra `TR6` -/

section SixElementTR6

/-- Six-element additively idempotent semiring generating the unique limit subvariety of
`varM`. -/
inductive TR6 : Type
  /-- Absorbing top element. -/ | e1
  /-- Upper element of the left chain below `e3`. -/ | e2
  /-- Join of the two chains below `e1`. -/ | e3
  /-- Upper element of the right chain below `e3`. -/ | e4
  /-- Bottom element of the left chain. -/ | e5
  /-- Bottom element of the right chain. -/ | e6
  deriving DecidableEq

namespace TR6

/-- Explicit bijection between `TR6` and `Fin 6`. -/
def equivFin6 : TR6 ≃ Fin 6 where
  toFun | .e1 => 0 | .e2 => 1 | .e3 => 2 | .e4 => 3 | .e5 => 4 | .e6 => 5
  invFun | 0 => .e1 | 1 => .e2 | 2 => .e3 | 3 => .e4 | 4 => .e5 | 5 => .e6
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `TR6`. -/
instance instFintype : Fintype TR6 := Fintype.ofEquiv (Fin 6) equivFin6.symm

/-- Cardinality of `TR6` is `6`. -/
@[simp] theorem card_TR6 : Fintype.card TR6 = 6 :=
  (Fintype.card_congr equivFin6).trans (Fintype.card_fin 6)

/-- Join-semilattice addition on `TR6` (`e5 < e2 < e3 < e1` and `e6 < e4 < e3 < e1`). -/
def add : TR6 → TR6 → TR6
  | .e1, _ | _, .e1 => .e1
  | .e3, _ | _, .e3 => .e3
  | .e2, .e2 | .e2, .e5 | .e5, .e2 => .e2
  | .e5, .e5 => .e5
  | .e4, .e4 | .e4, .e6 | .e6, .e4 => .e4
  | .e6, .e6 => .e6
  | _, _ => .e3

/-- Multiplication on `TR6` (`e3` on `{e5, e2} × {e6}` and `{e5} × {e4}`, `e1` elsewhere). -/
def mul : TR6 → TR6 → TR6
  | .e5, .e6 | .e6, .e5 | .e5, .e4 | .e4, .e5 | .e2, .e6 | .e6, .e2 => .e3
  | _, _ => .e1

/-- `AddIdempSemiring` instance on `TR6`. -/
instance instAddIdempSemiring : AddIdempSemiring TR6 where
  add := add
  mul := mul
  add_assoc := by decide
  add_comm := by decide
  add_self := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- `CommSemigroup` instance on `TR6`. -/
instance instCommSemigroup : CommSemigroup TR6 where
  toSemigroup := instAddIdempSemiring.toSemigroup
  mul_comm := by decide

/-- `e1` is the top element of `TR6`. -/
theorem natLE_e1 (x : TR6) : AddIdempSemiring.natLE x .e1 := by
  rw [AddIdempSemiring.natLE_iff]; cases x <;> rfl

/-- `e1` is absorbing for multiplication in `TR6`. -/
@[simp] theorem e1_mul (x : TR6) : (e1 : TR6) * x = .e1 := by cases x <;> rfl

/-- Every square in `TR6` equals `e1`. -/
@[simp] theorem mul_self_eq_e1 (x : TR6) : x * x = .e1 := by cases x <;> rfl

/-- Every triple product in `TR6` equals `e1`. -/
@[simp] theorem mul_mul_eq_e1 (x y z : TR6) : x * y * z = .e1 := by
  revert x y z; decide

/-- `TR6` satisfies `eqA`. -/
theorem satisfies_eqA : SatisfiesEquation TR6 eqA.2.1 eqA.2.2 := by
  rw [satisfiesEquation_eqA_iff]; decide

/-- `TR6` satisfies `greatestPowEq 2`. -/
theorem satisfies_greatestPowEq_two :
    SatisfiesEquation TR6 (greatestPowEq 2).2.1 (greatestPowEq 2).2.2 := by
  rw [satisfiesEquation_greatestPowEq_iff]
  intro x z; simp only [powPos_two]
  rw [mul_self_eq_e1]; cases z <;> rfl

private lemma mul_eq_e3_imp (x y : TR6) (h : x * y = .e3) :
    ((x = .e5 ∨ x = .e2) ∧ (y = .e6 ∨ y = .e4)) ∨
      ((y = .e5 ∨ y = .e2) ∧ (x = .e6 ∨ x = .e4)) := by
  revert x y h; decide

private lemma mul_eq_e3_or_e1 (x y : TR6) : x * y = .e3 ∨ x * y = .e1 := by
  revert x y; decide

private lemma natLE_e3_of_ne_e1 {x : TR6} (hx : x ≠ .e1) : AddIdempSemiring.natLE x .e3 := by
  rw [AddIdempSemiring.natLE_iff]; cases x <;> simp_all <;> rfl

private lemma multiset_exists_cons_of_card_pos {α : Type*} (m : Multiset α) (h : 0 < m.card) :
    ∃ a s, m = a ::ₘ s :=
  let ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp h)
  let ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
  ⟨a, s, hs⟩

private lemma eval_eq_e1_of_three_le_length {α : Type*} (v : α → TR6) {w : CommWord α}
    (hw : 3 ≤ w.length) : w.eval v = .e1 := by
  obtain ⟨m, hm⟩ := w
  have hm3 : 3 ≤ m.card := hw
  obtain ⟨a, s₁, rfl⟩ := multiset_exists_cons_of_card_pos m (by omega)
  have hs₁ : 0 < s₁.card := by simp only [Multiset.card_cons] at hm3; omega
  obtain ⟨b, s₂, rfl⟩ := multiset_exists_cons_of_card_pos s₁ hs₁
  have hs₂ : 0 < s₂.card := by simp only [Multiset.card_cons] at hm3; omega
  obtain ⟨c, s₃, rfl⟩ := multiset_exists_cons_of_card_pos s₂ hs₂
  have hw_eq : (⟨a ::ₘ b ::ₘ c ::ₘ s₃, hm⟩ : CommWord α) =
      CommWord.of a * CommWord.of b *
        (⟨c ::ₘ s₃, Multiset.cons_ne_zero⟩ : CommWord α) := by
    apply CommWord.ext
    classical
    refine Multiset.ext.mpr fun z ↦ ?_
    simp only [CommWord.multiset_mul, CommWord.multiset_of, Multiset.count_add,
      Multiset.count_cons, Multiset.count_singleton]
    ring
  rw [hw_eq, CommWord.eval_mul, CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of,
    mul_mul_eq_e1]

private lemma eval_eq_e1_of_not_isLinear {α : Type*} (v : α → TR6)
    {w : CommWord α} (hw : ¬ w.IsLinear) : w.eval v = .e1 := by
  classical
  rw [CommWord.isLinear_iff_count_le_one] at hw
  push Not at hw
  obtain ⟨x, hx⟩ := hw
  have hfac : (CommWord.of x * CommWord.of x).IsFactorOf w := by
    rw [CommWord.isFactorOf_iff_forall_count_le]
    intro a; by_cases ha : a = x
    · subst ha; simp; omega
    · simp [Ne.symm ha]
  rcases CommWord.isFactorOf_iff_eq_or_exists_mul.mp hfac with rfl | ⟨p, rfl⟩
  · simp
  · rw [CommWord.eval_mul, CommWord.eval_mul, CommWord.eval_of, mul_self_eq_e1, e1_mul]

private lemma eval_eq_e1_of_mem_content_eq_e1 {α : Type*} [DecidableEq α] (v : α → TR6)
    {w : CommWord α} {t : α} (ht : t ∈ w.content) (hvt : v t = .e1) : w.eval v = .e1 := by
  have hfac : (CommWord.of t).IsFactorOf w := by
    rw [CommWord.isFactorOf_iff_forall_count_le]
    intro a; by_cases ha : a = t
    · subst ha; simpa using Nat.succ_le_of_lt (CommWord.mem_content_iff_count_pos.mp ht)
    · simp [Ne.symm ha]
  rcases CommWord.isFactorOf_iff_eq_or_exists_mul.mp hfac with rfl | ⟨p, rfl⟩
  · simpa using hvt
  · rw [CommWord.eval_mul, CommWord.eval_of, hvt, e1_mul]

end TR6

/-- `TR6` refutes `eqP` under the assignment `(x₁, x₂, x₃, x₄) = (e2, e6, e5, e4)`. -/
theorem not_satisfies_eqP_TR6 : ¬ SatisfiesEquation TR6 eqP.2.1 eqP.2.2 := by
  intro h
  have hval := h (![TR6.e2, TR6.e6, TR6.e5, TR6.e4] : Fin 4 → TR6)
  simp only [eqP_def, AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_mulTerm,
    Term.realize_var, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hval
  exact (by decide : TR6.e2 * TR6.e6 + TR6.e6 * TR6.e5 + TR6.e5 * TR6.e4 ≠
    TR6.e2 * TR6.e6 + TR6.e6 * TR6.e5 + TR6.e5 * TR6.e4 + TR6.e2 * TR6.e4) hval

private lemma commWord_len_one {α : Type*} {w : CommWord α} (h : w.length = 1) :
    ∃ x : α, w = CommWord.of x := by
  obtain ⟨m, hm⟩ := w
  change m.card = 1 at h
  obtain ⟨x, s, rfl⟩ := TR6.multiset_exists_cons_of_card_pos m (by omega)
  have hs : s = 0 := Multiset.card_eq_zero.mp (by simp only [Multiset.card_cons] at h; omega)
  subst hs
  exact ⟨x, CommWord.ext (by simp)⟩

private lemma commWord_len_two {α : Type*} {w : CommWord α} (h : w.length = 2) :
    ∃ x y : α, w = CommWord.of x * CommWord.of y := by
  obtain ⟨m, hm⟩ := w
  change m.card = 2 at h
  obtain ⟨x, s₁, rfl⟩ := TR6.multiset_exists_cons_of_card_pos m (by omega)
  have hs₁ : 0 < s₁.card := by simp only [Multiset.card_cons] at h; omega
  obtain ⟨y, s₂, rfl⟩ := TR6.multiset_exists_cons_of_card_pos s₁ hs₁
  have hs₂ : s₂ = 0 := Multiset.card_eq_zero.mp (by simp only [Multiset.card_cons] at h; omega)
  subst hs₂
  exact ⟨x, y, CommWord.ext (by simp [Multiset.singleton_add])⟩

/-- Characterization of single-word absorption failures in `TR6`. -/
theorem not_satisfies_absorb_TR6_iff {α : Type*} [LinearOrder α]
    (u : addIdempSemiring.Term α) (q : CommWord α) :
    ¬ SatisfiesEquation TR6 u (AddIdempSemiring.addTerm u q.toTerm) ↔
      q ∉ commWordSupport u ∧
      (∀ w ∈ commWordSupport u, w.IsLinear ∧ w.length ≤ 2) ∧
      (∃ A B : Finset α, Disjoint A B ∧ u.varFinset = A ∪ B ∧
        ∀ w ∈ commWordSupport u, w.length = 2 →
          ∃ a ∈ A, ∃ b ∈ B, w = CommWord.of a * CommWord.of b) ∧
      ¬ ∃ x ∈ u.varFinset, q = CommWord.of x := by
  constructor
  · intro hnot
    rw [satisfiesEquation_iff] at hnot
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    have hnot_le : ¬ AddIdempSemiring.natLE (q.eval v) (u.realize v) := fun hle ↦ by
      apply hv
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
        ← AddIdempSemiring.natLE_iff]
      exact hle
    have hu_ne : u.realize v ≠ TR6.e1 := fun heq ↦ hnot_le (heq ▸ TR6.natLE_e1 _)
    have hw_ne : ∀ w ∈ commWordSupport u, w.eval v ≠ TR6.e1 := fun w hw heq ↦ by
      apply hu_ne
      apply AddIdempSemiring.natLE_antisymm (TR6.natLE_e1 _)
      rw [← heq, realize_eq_finsetSum_commWordSupport]
      exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) (CommWord.eval v) hw
    have ha : q ∉ commWordSupport u := fun hq ↦ by
      apply hnot_le
      rw [realize_eq_finsetSum_commWordSupport]
      exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) (CommWord.eval v) hq
    have hb : ∀ w ∈ commWordSupport u, w.IsLinear ∧ w.length ≤ 2 := fun w hw ↦ by
      have hne := hw_ne w hw
      refine ⟨by by_contra hnl; exact hne (TR6.eval_eq_e1_of_not_isLinear v hnl), ?_⟩
      by_contra hlen
      exact hne (TR6.eval_eq_e1_of_three_le_length v (by omega))
    have hc : ∃ A B : Finset α, Disjoint A B ∧ u.varFinset = A ∪ B ∧
        ∀ w ∈ commWordSupport u, w.length = 2 →
          ∃ a ∈ A, ∃ b ∈ B, w = CommWord.of a * CommWord.of b := by
      let A := u.varFinset.filter (fun x ↦ v x = TR6.e5 ∨ v x = TR6.e2)
      let B := u.varFinset \ A
      refine ⟨A, B, disjoint_sdiff_self_right,
        (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm, ?_⟩
      intro w hw hlen2
      obtain ⟨x, y, hw_eq⟩ := commWord_len_two hlen2
      have hx_var : x ∈ u.varFinset :=
        (varFinset_eq_biUnion_content u).symm ▸ Finset.mem_biUnion.mpr
          ⟨w, hw, hw_eq ▸ by simp⟩
      have hy_var : y ∈ u.varFinset :=
        (varFinset_eq_biUnion_content u).symm ▸ Finset.mem_biUnion.mpr
          ⟨w, hw, hw_eq ▸ by simp⟩
      have hev_ne := hw_ne w hw
      rw [hw_eq, CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of] at hev_ne
      have hev3 : v x * v y = TR6.e3 := (TR6.mul_eq_e3_or_e1 _ _).resolve_right hev_ne
      rcases TR6.mul_eq_e3_imp (v x) (v y) hev3 with ⟨hx52, hy64⟩ | ⟨hy52, hx64⟩
      · have hyA : y ∉ A := fun h ↦ by
          rcases (Finset.mem_filter.mp h).2 with h5 | h2 <;> rcases hy64 with h6 | h4 <;>
            simp_all
        exact ⟨x, Finset.mem_filter.mpr ⟨hx_var, hx52⟩, y, Finset.mem_sdiff.mpr ⟨hy_var, hyA⟩,
          hw_eq⟩
      · have hxA : x ∉ A := fun h ↦ by
          rcases (Finset.mem_filter.mp h).2 with h5 | h2 <;> rcases hx64 with h6 | h4 <;>
            simp_all
        exact ⟨y, Finset.mem_filter.mpr ⟨hy_var, hy52⟩, x, Finset.mem_sdiff.mpr ⟨hx_var, hxA⟩,
          hw_eq.trans (mul_comm _ _)⟩
    have hd : ¬ ∃ x ∈ u.varFinset, q = CommWord.of x := by
      rintro ⟨x, hx, rfl⟩
      rw [varFinset_eq_biUnion_content, Finset.mem_biUnion] at hx
      obtain ⟨w, hw, hxw⟩ := hx
      have hfac : (CommWord.of x).IsFactorOf w := by
        rw [CommWord.isFactorOf_iff_forall_count_le]
        intro a; by_cases hax : a = x
        · subst hax; simpa using Nat.succ_le_of_lt (CommWord.mem_content_iff_count_pos.mp hxw)
        · simp [Ne.symm hax]
      have hle_w : AddIdempSemiring.natLE ((CommWord.of x).eval v) (w.eval v) := by
        have hsat := satisfiesEquation_factor_absorb TR6.satisfies_eqA hfac v
        rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.realize_toTerm,
          eq_comm, add_comm] at hsat
        exact AddIdempSemiring.natLE_iff.mpr hsat
      have hle_u : AddIdempSemiring.natLE (w.eval v) (u.realize v) := by
        rw [realize_eq_finsetSum_commWordSupport]
        exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) (CommWord.eval v) hw
      exact hnot_le (AddIdempSemiring.natLE_trans hle_w hle_u)
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, ⟨A, B, hdisj, hvar, hpart⟩, hd⟩ hsat
    have hle_e3 : ∀ v : α → TR6,
        (∀ x ∈ A, v x = .e5 ∨ v x = .e2) → (∀ y ∈ B, v y = .e6 ∨ v y = .e4) →
        (∀ w ∈ commWordSupport u, w.length = 2 → w.eval v = .e3) →
        AddIdempSemiring.natLE (u.realize v) .e3 := fun v hvA hvB hw2 ↦ by
      rw [realize_eq_finsetSum_commWordSupport, AddIdempSemiring.finsetSum_natLE_iff]
      intro w hw
      have hlen12 : w.length = 1 ∨ w.length = 2 := by
        have h1 := w.one_le_length; have h2 := (hb w hw).2; omega
      rcases hlen12 with hlen1 | hlen2
      · obtain ⟨z, hw_of⟩ := commWord_len_one hlen1
        have hz_var : z ∈ u.varFinset :=
          (varFinset_eq_biUnion_content u).symm ▸ Finset.mem_biUnion.mpr ⟨w, hw, hw_of ▸ by simp⟩
        rw [hvar, Finset.mem_union] at hz_var
        rw [hw_of, CommWord.eval_of]
        apply TR6.natLE_e3_of_ne_e1
        rcases hz_var with hzA | hzB
        · rcases hvA z hzA with h | h <;> simp [h]
        · rcases hvB z hzB with h | h <;> simp [h]
      · rw [hw2 w hw hlen2]
    have hnot_e1 : ∀ v : α → TR6,
        AddIdempSemiring.natLE (u.realize v) .e3 → q.eval v = .e1 → False := fun v hu hq ↦ by
      have hqu : AddIdempSemiring.natLE (q.eval v) (u.realize v) := by
        rw [AddIdempSemiring.natLE_iff, add_comm, ← CommWord.realize_toTerm,
          ← AddIdempSemiring.realize_addTerm]
        exact (hsat v).symm
      have h13 : AddIdempSemiring.natLE TR6.e1 TR6.e3 := hq ▸ AddIdempSemiring.natLE_trans hqu hu
      rw [AddIdempSemiring.natLE_iff] at h13
      exact (by decide : TR6.e1 + TR6.e3 ≠ TR6.e3) h13
    by_cases hsub : q.content ⊆ u.varFinset
    · have hq2 : 2 ≤ q.length := by
        by_contra hlt
        obtain ⟨x, hq_of⟩ := commWord_len_one (w := q) (by have := q.one_le_length; omega)
        exact hd ⟨x, hsub (hq_of ▸ by simp), hq_of⟩
      let v0 : α → TR6 := fun x ↦ if x ∈ A then .e5 else .e6
      have hv0_u : AddIdempSemiring.natLE (u.realize v0) .e3 :=
        hle_e3 v0 (fun x hx ↦ Or.inl (by simp [v0, hx]))
          (fun y hy ↦ Or.inl (by simp [v0, Finset.disjoint_right.mp hdisj hy]))
          fun w hw h2 ↦ by
            obtain ⟨a, haA, b, hbB, rfl⟩ := hpart w hw h2
            have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hbB
            simp only [CommWord.eval_mul, CommWord.eval_of, v0, haA, hbA, ↓reduceIte]
            decide
      by_cases hq_bad : 3 ≤ q.length ∨ ¬ q.IsLinear
      · rcases hq_bad with hq3 | hqnl
        · exact hnot_e1 v0 hv0_u (TR6.eval_eq_e1_of_three_le_length v0 hq3)
        · exact hnot_e1 v0 hv0_u (TR6.eval_eq_e1_of_not_isLinear v0 hqnl)
      · push Not at hq_bad
        have hq_len2 : q.length = 2 := by omega
        obtain ⟨x, y, hq_eq⟩ := commWord_len_two hq_len2
        have hx_var : x ∈ u.varFinset := hsub (hq_eq ▸ by simp)
        have hy_var : y ∈ u.varFinset := hsub (hq_eq ▸ by simp)
        rw [hvar, Finset.mem_union] at hx_var hy_var
        have hsame : ∀ a b : α, ((a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)) →
            (CommWord.of a * CommWord.of b).eval v0 = TR6.e1 := by
          rintro a b (⟨haA, hbA⟩ | ⟨haB, hbB⟩)
          · simp [v0, haA, hbA]
          · have haA : a ∉ A := Finset.disjoint_right.mp hdisj haB
            have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hbB
            simp [v0, haA, hbA]
        have hcross : ∀ a ∈ A, ∀ b ∈ B, q = CommWord.of a * CommWord.of b → False := by
          intro a haA b hbB hq_ab
          let v1 : α → TR6 := fun z ↦
            if z = a then .e2 else if z = b then .e4 else if z ∈ A then .e5 else .e6
          have hab_ne : a ≠ b := fun hEq ↦ Finset.disjoint_left.mp hdisj haA (hEq ▸ hbB)
          have hv1_u : AddIdempSemiring.natLE (u.realize v1) .e3 :=
            hle_e3 v1 (fun z hzA ↦ by
                by_cases hza : z = a
                · right; simp [v1, hza]
                · have hzb : z ≠ b := fun hEq ↦ Finset.disjoint_left.mp hdisj hzA (hEq ▸ hbB)
                  left; simp [v1, hza, hzb, hzA])
              (fun z hzB ↦ by
                have hza : z ≠ a := fun hEq ↦ Finset.disjoint_right.mp hdisj hzB (hEq ▸ haA)
                have hzA : z ∉ A := Finset.disjoint_right.mp hdisj hzB
                by_cases hzb : z = b
                · right; subst hzb; simp [v1, hza]
                · left; simp [v1, hza, hzb, hzA])
              fun w hw h2 ↦ by
                obtain ⟨a', ha'A, b', hb'B, rfl⟩ := hpart w hw h2
                have hne_q : CommWord.of a' * CommWord.of b' ≠ CommWord.of a * CommWord.of b := by
                  rw [← hq_ab]; intro heq; exact ha (heq ▸ hw)
                have ha'b : a' ≠ b := fun hEq ↦ Finset.disjoint_left.mp hdisj ha'A (hEq ▸ hbB)
                have hb'a : b' ≠ a := fun hEq ↦ Finset.disjoint_right.mp hdisj hb'B (hEq ▸ haA)
                have hb'A : b' ∉ A := Finset.disjoint_right.mp hdisj hb'B
                by_cases ha'a : a' = a
                · have hb'b : b' ≠ b := fun hb'b ↦ hne_q (by rw [ha'a, hb'b])
                  simp only [CommWord.eval_mul, CommWord.eval_of, v1, ha'a, hb'a, hb'b, hb'A,
                    ↓reduceIte]
                  decide
                · by_cases hb'b : b' = b
                  · subst hb'b
                    simp only [CommWord.eval_mul, CommWord.eval_of, v1, ha'a, ha'b, ha'A, hb'a,
                      ↓reduceIte]
                    decide
                  · simp only [CommWord.eval_mul, CommWord.eval_of, v1, ha'a, ha'b, ha'A, hb'a,
                      hb'b, hb'A, ↓reduceIte]
                    decide
          have hv1_q : q.eval v1 = .e1 := by
            rw [hq_ab, CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of]
            simp only [v1, hab_ne.symm, ↓reduceIte]
            decide
          exact hnot_e1 v1 hv1_u hv1_q
        rcases hx_var with hxA | hxB <;> rcases hy_var with hyA | hyB
        · exact hnot_e1 v0 hv0_u (hq_eq ▸ hsame x y (Or.inl ⟨hxA, hyA⟩))
        · exact hcross x hxA y hyB hq_eq
        · exact hcross y hyA x hxB (hq_eq.trans (mul_comm _ _))
        · exact hnot_e1 v0 hv0_u (hq_eq ▸ hsame x y (Or.inr ⟨hxB, hyB⟩))
    · rw [Finset.not_subset] at hsub
      obtain ⟨t, htq, htu⟩ := hsub
      let v2 : α → TR6 := fun z ↦ if z ∈ A then .e5 else if z ∈ B then .e6 else .e1
      have hv2_u : AddIdempSemiring.natLE (u.realize v2) .e3 :=
        hle_e3 v2 (fun x hx ↦ Or.inl (by simp [v2, hx]))
          (fun y hy ↦ Or.inl (by simp [v2, hy, Finset.disjoint_right.mp hdisj hy]))
          fun w hw h2 ↦ by
            obtain ⟨a, haA, b, hbB, rfl⟩ := hpart w hw h2
            have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hbB
            simp only [CommWord.eval_mul, CommWord.eval_of, v2, haA, hbA, hbB, ↓reduceIte]
            decide
      have htA : t ∉ A := fun h ↦ htu (hvar ▸ Finset.mem_union_left B h)
      have htB : t ∉ B := fun h ↦ htu (hvar ▸ Finset.mem_union_right A h)
      have hv2_q : q.eval v2 = .e1 :=
        TR6.eval_eq_e1_of_mem_content_eq_e1 v2 htq (by simp [v2, htA, htB])
      exact hnot_e1 v2 hv2_u hv2_q

/-- `TR6` belongs to the max-plus variety `varM`. -/
theorem bundled_TR6_mem_varM : AddIdempSemiring.bundled TR6 ∈ varM := by
  rw [varM_def, mem_aiVarietyOf_iff]
  rintro ⟨n, t₁, t₂⟩ hN
  change SatisfiesEquation TR6 t₁ t₂
  rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at hN ⊢
  have hstep : ∀ (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n)),
      SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm) →
      SatisfiesEquation TR6 u (AddIdempSemiring.addTerm u q.toTerm) := by
    intro u q hNu
    by_contra hnot
    obtain ⟨ha, hb, ⟨A, B, hdisj, hvar, hpart⟩, hd⟩ := (not_satisfies_absorb_TR6_iff u q).mp hnot
    have hfail : ∀ v : Fin n → MaxPlusNat, (u.realize v).val < (q.eval v).val → False :=
      fun v hlt ↦ by
        have hle : AddIdempSemiring.natLE (q.eval v) (u.realize v) := by
          rw [AddIdempSemiring.natLE_iff, add_comm, ← CommWord.realize_toTerm,
            ← AddIdempSemiring.realize_addTerm]
          exact (hNu v).symm
        rw [MaxPlusNat.natLE_iff] at hle
        omega
    by_cases hsub : q.content ⊆ u.varFinset
    · have hq2 : 2 ≤ q.length := by
        by_contra hlt
        obtain ⟨x, hq_of⟩ := commWord_len_one (w := q) (by have := q.one_le_length; omega)
        exact hd ⟨x, hsub (hq_of ▸ by simp), hq_of⟩
      by_cases hq3 : 3 ≤ q.length
      · let v : Fin n → MaxPlusNat := fun _ ↦ ⟨1⟩
        have hu_le : (u.realize v).val ≤ 2 := by
          rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum, Finset.sup'_le_iff]
          intro w hw
          rw [MaxPlusNat.val_eval_commWord]
          simpa [v, CommWord.sum_count_eq_length] using (hb w hw).2
        have hq_ge : 3 ≤ (q.eval v).val := by
          rw [MaxPlusNat.val_eval_commWord]
          simpa [v, CommWord.sum_count_eq_length] using hq3
        exact hfail v (by omega)
      · have hq_len2 : q.length = 2 := by omega
        by_cases hq_lin : q.IsLinear
        · obtain ⟨x, y, hq_eq⟩ := commWord_len_two hq_len2
          have hx_var : x ∈ u.varFinset := hsub (hq_eq ▸ by simp)
          have hy_var : y ∈ u.varFinset := hsub (hq_eq ▸ by simp)
          rw [hvar, Finset.mem_union] at hx_var hy_var
          have hsame_side : ∀ (S : Finset (Fin n)), (x ∈ S ∧ y ∈ S) →
              (∀ w ∈ commWordSupport u,
                (w.eval (fun z ↦ if z ∈ S then (⟨1⟩ : MaxPlusNat) else ⟨0⟩)).val ≤ 1) →
              False := fun S ⟨hxS, hyS⟩ hw1 ↦ by
            let v : Fin n → MaxPlusNat := fun z ↦ if z ∈ S then (⟨1⟩ : MaxPlusNat) else ⟨0⟩
            have hu_le : (u.realize v).val ≤ 1 := by
              rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum,
                Finset.sup'_le_iff]
              exact hw1
            have hq_eq2 : (q.eval v).val = 2 := by
              rw [hq_eq, CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of, MaxPlusNat.val_mul]
              simp [v, hxS, hyS]
            exact hfail v (by omega)
          have hcross : ∀ a ∈ A, ∀ b ∈ B,
              q = CommWord.of a * CommWord.of b → False := by
            intro a haA b hbB hq_ab
            let v : Fin n → MaxPlusNat := fun z ↦ if z = a ∨ z = b then ⟨2⟩ else ⟨1⟩
            have hv_le2 : ∀ z, (v z).val ≤ 2 := fun z ↦ by dsimp [v]; split_ifs <;> decide
            have hu_le : (u.realize v).val ≤ 3 := by
              rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum,
                Finset.sup'_le_iff]
              intro w hw
              have hlen12 : w.length = 1 ∨ w.length = 2 := by
                have h1 := w.one_le_length; have h2 := (hb w hw).2; omega
              rcases hlen12 with h1 | h2
              · obtain ⟨z, hz_eq⟩ := commWord_len_one h1
                rw [hz_eq, CommWord.eval_of]
                exact (hv_le2 z).trans (by decide)
              · obtain ⟨a', ha'A, b', hb'B, rfl⟩ := hpart w hw h2
                have hne_q : CommWord.of a' * CommWord.of b' ≠ CommWord.of a * CommWord.of b := by
                  rw [← hq_ab]; intro heq; exact ha (heq ▸ hw)
                have ha'b : a' ≠ b := fun hEq ↦ Finset.disjoint_left.mp hdisj ha'A (hEq ▸ hbB)
                have hb'a : b' ≠ a := fun hEq ↦ Finset.disjoint_right.mp hdisj hb'B (hEq ▸ haA)
                rw [CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of, MaxPlusNat.val_mul]
                dsimp only [v]
                split_ifs with h1 h2
                · exfalso
                  rcases h1 with rfl | h1'
                  · rcases h2 with h2' | rfl
                    · exact Finset.disjoint_left.mp hdisj ha'A (h2' ▸ hb'B)
                    · exact hne_q rfl
                  · exact ha'b h1'
                · simp
                · simp
                · simp
            have hq_val : (q.eval v).val = 4 := by
              rw [hq_ab, CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of, MaxPlusNat.val_mul]
              simp [v]
            exact hfail v (by omega)
          rcases hx_var with hxA | hxB <;> rcases hy_var with hyA | hyB
          · refine hsame_side A ⟨hxA, hyA⟩ fun w hw ↦ ?_
            have h12 : w.length = 1 ∨ w.length = 2 := by
              have h1 := w.one_le_length; have h2 := (hb w hw).2; omega
            rcases h12 with h1 | h2
            · rw [MaxPlusNat.val_eval_commWord]
              calc
                ∑ z ∈ w.content, w.count z * (if z ∈ A then (⟨1⟩ : MaxPlusNat) else ⟨0⟩).val ≤
                    ∑ z ∈ w.content, w.count z * 1 :=
                  Finset.sum_le_sum fun z _ ↦ Nat.mul_le_mul_left _ (by split_ifs <;> decide)
                _ = 1 := by simp [CommWord.sum_count_eq_length, h1]
            · obtain ⟨a, haA, b, hbB, rfl⟩ := hpart w hw h2
              have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hbB
              simp [haA, hbA]
          · exact hcross x hxA y hyB hq_eq
          · exact hcross y hyA x hxB (hq_eq.trans (mul_comm _ _))
          · refine hsame_side B ⟨hxB, hyB⟩ fun w hw ↦ ?_
            have h12 : w.length = 1 ∨ w.length = 2 := by
              have h1 := w.one_le_length; have h2 := (hb w hw).2; omega
            rcases h12 with h1 | h2
            · rw [MaxPlusNat.val_eval_commWord]
              calc
                ∑ z ∈ w.content, w.count z * (if z ∈ B then (⟨1⟩ : MaxPlusNat) else ⟨0⟩).val ≤
                    ∑ z ∈ w.content, w.count z * 1 :=
                  Finset.sum_le_sum fun z _ ↦ Nat.mul_le_mul_left _ (by split_ifs <;> decide)
                _ = 1 := by simp [CommWord.sum_count_eq_length, h1]
            · obtain ⟨a, haA, b, hbB, rfl⟩ := hpart w hw h2
              have haB : a ∉ B := Finset.disjoint_left.mp hdisj haA
              simp [haB, hbB]
        · rw [CommWord.isLinear_iff_count_le_one] at hq_lin
          push Not at hq_lin
          obtain ⟨x, hx⟩ := hq_lin
          let v : Fin n → MaxPlusNat := fun z ↦ if z = x then ⟨1⟩ else ⟨0⟩
          have hu_le : (u.realize v).val ≤ 1 := by
            rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum, Finset.sup'_le_iff]
            intro w hw
            rw [MaxPlusNat.val_eval_commWord]
            by_cases hxw : x ∈ w.content
            · have hlin := CommWord.isLinear_iff_count_le_one.mp (hb w hw).1 x
              have hsum : ∑ z ∈ w.content, w.count z * (v z).val = w.count x := by
                rw [Finset.sum_eq_single x]
                · simp [v]
                · intro z _ hzx; simp [v, hzx]
                · intro hnx; exact (hnx hxw).elim
              omega
            · have hzero : ∑ z ∈ w.content, w.count z * (v z).val = 0 :=
                Finset.sum_eq_zero fun z hz ↦ by
                  have hzx : z ≠ x := fun hEq ↦ hxw (hEq ▸ hz)
                  simp [v, hzx]
              omega
          have hq_ge : 2 ≤ (q.eval v).val := by
            rw [MaxPlusNat.val_eval_commWord]
            have hxq : x ∈ q.content := CommWord.mem_content_iff_count_pos.mpr (by omega)
            have hterm : q.count x * (v x).val ≤ ∑ z ∈ q.content, q.count z * (v z).val :=
              Finset.single_le_sum (f := fun z ↦ q.count z * (v z).val)
                (fun _ _ ↦ Nat.zero_le _) hxq
            have h1 : q.count x ≤ ∑ z ∈ q.content, q.count z * (v z).val := by
              simpa [v] using hterm
            exact hx.trans_le h1
          exact hfail v (by omega)
    · rw [Finset.not_subset] at hsub
      obtain ⟨t, htq, htu⟩ := hsub
      let v : Fin n → MaxPlusNat := fun z ↦ if z = t then ⟨3⟩ else ⟨0⟩
      have hu_0 : (u.realize v).val = 0 := by
        rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum]
        have hzero : ∀ w ∈ commWordSupport u, (w.eval v).val = 0 := fun w hw ↦ by
          rw [MaxPlusNat.val_eval_commWord]
          refine Finset.sum_eq_zero fun z hz ↦ ?_
          have hzt : z ≠ t := fun hEq ↦ htu
            ((varFinset_eq_biUnion_content u).symm ▸ Finset.mem_biUnion.mpr ⟨w, hw, hEq ▸ hz⟩)
          simp [v, hzt]
        exact Nat.le_zero.mp ((Finset.sup'_le_iff _ _).mpr fun w hw ↦ (hzero w hw).le)
      have hq_ge : 3 ≤ (q.eval v).val := by
        rw [MaxPlusNat.val_eval_commWord]
        have hterm : q.count t * (v t).val ≤ ∑ z ∈ q.content, q.count z * (v z).val :=
          Finset.single_le_sum (f := fun z ↦ q.count z * (v z).val)
            (fun _ _ ↦ Nat.zero_le _) htq
        have ht1 : 1 ≤ q.count t := CommWord.mem_content_iff_count_pos.mp htq
        simp only [v, ↓reduceIte] at hterm
        nlinarith
      exact hfail v (by omega)
  · exact ⟨fun w hw ↦ hstep t₁ w (hN.1 w hw), fun w hw ↦ hstep t₂ w (hN.2 w hw)⟩

/-- `TR6` belongs to `varW 2`. -/
theorem bundled_TR6_mem_varW_two : AddIdempSemiring.bundled TR6 ∈ varW 2 := by
  rw [varW_def, AiVariety.mem_iff, AiVariety.coe_inf]
  refine ⟨bundled_TR6_mem_varM, ?_⟩
  rw [coe_aiVarietyModels, mem_modelsFinEquations_iff]
  rintro e rfl
  exact TR6.satisfies_greatestPowEq_two

end SixElementTR6

end Papers.arxiv_2609_25843
