module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Tight Scale-Locality
   Bound for Partial Detection in Non-Adaptive Group Testing", arXiv:2608.11858,
   https://arxiv.org/abs/2608.11858. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2608_11858.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic and Combinatorial Helpers for the Literal `thm:upper` Refutation

Self-contained probabilistic and combinatorial infrastructure used in
`Papers.arxiv_2608_11858.UpperRefutation` to refute the literal constant-probability upper bound
`Theorem 2` of `arXiv:2608.11858`.

## Main definitions

- `Papers.arxiv_2608_11858.bernDist`: product `Bernoulli(p)` distribution on `Fin n → Bool`.
- `Papers.arxiv_2608_11858.vecToSet`: indicator vector to finite subset conversion.

## Main results

- `Papers.arxiv_2608_11858.harris_fkg_bernoulli`: Harris/FKG correlation inequality on
  `Fin n → Bool` under `bernDist n p`.
- `Papers.arxiv_2608_11858.harris_fkg_finset`: iterated Harris/FKG lower bound for finite
  intersections of increasing events.
- `Papers.arxiv_2608_11858.bernDist_sum_mul_of_disjoint` and
  `Papers.arxiv_2608_11858.bernDist_prob_forall_not_of_disjoint`: independence across disjoint
  coordinate neighborhoods.
- `Papers.arxiv_2608_11858.uniformSubset_prob_le_mul_bernDist`: mode conditioning transfer from
  `Bernoulli(d / n)` to `uniformSubset n d` with factor `n + 1`.
- `Papers.arxiv_2608_11858.det_success_le_fiber_bound`: fiber-size upper bound on deterministic
  exact-recovery probability via disguised defectives and disguised non-defectives.
-/

public section

noncomputable section

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11858

/-! ### Product Bernoulli distribution, Harris/FKG, and disjoint-support independence -/

/-- Product `Bernoulli(p)` distribution on `Fin n → Bool`. -/
def bernDist (n : ℕ) (p : unitInterval) : PMF (Fin n → Bool) :=
  pi (fun _ : Fin n ↦ coin p)

/-- Conversion from a Boolean indicator vector to the corresponding subset of `Fin n`. -/
def vecToSet {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ v i = true

/-- Membership characterization for `vecToSet`. -/
theorem mem_vecToSet {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    i ∈ vecToSet v ↔ v i = true := by
  simp [vecToSet]

/-- Real probability mass of `v` under `bernDist n p`. -/
theorem bernDist_apply_toReal {n : ℕ} (p : unitInterval) (v : Fin n → Bool) :
    (bernDist n p v).toReal = ∏ i : Fin n, (coin p (v i)).toReal := by
  unfold bernDist
  rw [pi_apply, ENNReal.toReal_prod]

/-- Real probability mass of `v` under `bernDist n p` in terms of `|vecToSet v|`. -/
theorem bernDist_apply_toReal_pow {n : ℕ} (p : unitInterval) (v : Fin n → Bool) :
    (bernDist n p v).toReal =
      (p : ℝ) ^ (vecToSet v).card * (1 - (p : ℝ)) ^ (n - (vecToSet v).card) := by
  rw [bernDist_apply_toReal]
  have hsplit :
      (∏ i : Fin n, (coin p (v i)).toReal) =
        (∏ i ∈ vecToSet v, (coin p (v i)).toReal) *
          (∏ i ∈ Finset.univ \ vecToSet v, (coin p (v i)).toReal) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [hsplit]
  have h1 : (∏ i ∈ vecToSet v, (coin p (v i)).toReal) = (p : ℝ) ^ (vecToSet v).card := by
    calc ∏ i ∈ vecToSet v, (coin p (v i)).toReal
        = ∏ _i ∈ vecToSet v, (p : ℝ) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [(mem_vecToSet v i).mp hi, coin_apply_toReal]; simp
      _ = (p : ℝ) ^ (vecToSet v).card := by simp
  have h2 : (∏ i ∈ Finset.univ \ vecToSet v, (coin p (v i)).toReal) =
      (1 - (p : ℝ)) ^ (n - (vecToSet v).card) := by
    calc ∏ i ∈ Finset.univ \ vecToSet v, (coin p (v i)).toReal
        = ∏ _i ∈ Finset.univ \ vecToSet v, (1 - (p : ℝ)) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hfalse : v i = false := by
              have hne : v i ≠ true := fun ht ↦
                (Finset.mem_sdiff.mp hi).2 ((mem_vecToSet v i).mpr ht)
              cases hv : v i <;> simp_all
            rw [hfalse, coin_apply_toReal]; simp
      _ = (1 - (p : ℝ)) ^ (Finset.univ \ vecToSet v).card := by simp
      _ = (1 - (p : ℝ)) ^ (n - (vecToSet v).card) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin]
  rw [h1, h2]

/-- Marginal probability `Pr[v i = true] = p` under `bernDist n p`. -/
theorem bernDist_prob_single_true {n : ℕ} (p : unitInterval) (i : Fin n) :
    ((bernDist n p).toOuterMeasure {v | v i = true}).toReal = (p : ℝ) := by
  have hmap : (bernDist n p).map (fun v ↦ v i) = coin p := by
    unfold bernDist
    exact pi_map_eval (fun _ : Fin n ↦ coin p) i
  have h1 : ((bernDist n p).toOuterMeasure {v | v i = true}).toReal =
      (((bernDist n p).map (fun v ↦ v i)) true).toReal := by
    congr 1
    rw [← PMF.toOuterMeasure_apply_singleton ((bernDist n p).map _) true,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [h1, hmap, coin_apply_toReal]; simp

/-- Marginal probability `Pr[v i = false] = 1 - p` under `bernDist n p`. -/
theorem bernDist_prob_single_false {n : ℕ} (p : unitInterval) (i : Fin n) :
    ((bernDist n p).toOuterMeasure {v | v i = false}).toReal = 1 - (p : ℝ) := by
  have hmap : (bernDist n p).map (fun v ↦ v i) = coin p := by
    unfold bernDist
    exact pi_map_eval (fun _ : Fin n ↦ coin p) i
  have h1 : ((bernDist n p).toOuterMeasure {v | v i = false}).toReal =
      (((bernDist n p).map (fun v ↦ v i)) false).toReal := by
    congr 1
    rw [← PMF.toOuterMeasure_apply_singleton ((bernDist n p).map _) false,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [h1, hmap, coin_apply_toReal]; simp

/-- **Harris / FKG inequality** on `Fin n → Bool` under i.i.d. `Bernoulli(p)`: monotone functions
are nonnegatively correlated. -/
theorem harris_fkg_bernoulli :
    ∀ {n : ℕ} (p : unitInterval) (f g : (Fin n → Bool) → ℝ),
      (∀ v w, (∀ i, v i = true → w i = true) → f v ≤ f w) →
      (∀ v w, (∀ i, v i = true → w i = true) → g v ≤ g w) →
      (∑ v : Fin n → Bool, (bernDist n p v).toReal * f v) *
          (∑ v : Fin n → Bool, (bernDist n p v).toReal * g v) ≤
        ∑ v : Fin n → Bool, (bernDist n p v).toReal * (f v * g v)
  | 0, p, f, g, _, _ => by
    have hv0 : ∀ v : Fin 0 → Bool, v = Fin.elim0 := fun v ↦ funext fun i ↦ i.elim0
    have hsum : ∀ h : (Fin 0 → Bool) → ℝ,
        (∑ v : Fin 0 → Bool, (bernDist 0 p v).toReal * h v) = h Fin.elim0 := by
      intro h
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [bernDist_apply_toReal]
      · intro v _ hne; exact (hne (hv0 v)).elim
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsum f, hsum g, hsum (fun v ↦ f v * g v)]
  | n + 1, p, f, g, hf, hg => by
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun bw ↦ Fin.cons bw.1 bw.2
        invFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        left_inv := fun ⟨b, w⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have hsplit_sum : ∀ h : (Fin (n + 1) → Bool) → ℝ,
        (∑ v : Fin (n + 1) → Bool, (bernDist (n + 1) p v).toReal * h v) =
          (p : ℝ) * (∑ w : Fin n → Bool, (bernDist n p w).toReal * h (Fin.cons true w)) +
            (1 - (p : ℝ)) *
              (∑ w : Fin n → Bool, (bernDist n p w).toReal * h (Fin.cons false w)) := by
      intro h
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
      have hmass : ∀ (b : Bool) (w : Fin n → Bool),
          (bernDist (n + 1) p (Fin.cons b w)).toReal =
            (coin p b).toReal * (bernDist n p w).toReal := by
        intro b w
        rw [bernDist_apply_toReal, bernDist_apply_toReal, Fin.prod_univ_succ]
        simp
      simp_rw [hmass, mul_assoc, ← Finset.mul_sum, coin_apply_toReal]
      simp
    let F : Bool → ℝ := fun b ↦
      ∑ w : Fin n → Bool, (bernDist n p w).toReal * f (Fin.cons b w)
    let G : Bool → ℝ := fun b ↦
      ∑ w : Fin n → Bool, (bernDist n p w).toReal * g (Fin.cons b w)
    have hmono_b : ∀ b : Bool,
        F b * G b ≤
          ∑ w : Fin n → Bool,
            (bernDist n p w).toReal * (f (Fin.cons b w) * g (Fin.cons b w)) := by
      intro b
      refine harris_fkg_bernoulli p (fun w ↦ f (Fin.cons b w)) (fun w ↦ g (Fin.cons b w)) ?_ ?_
      · intro w₁ w₂ hw
        refine hf _ _ fun i ↦ ?_
        refine Fin.cases (by simp) (fun j hj ↦ hw j (by simpa using hj)) i
      · intro w₁ w₂ hw
        refine hg _ _ fun i ↦ ?_
        refine Fin.cases (by simp) (fun j hj ↦ hw j (by simpa using hj)) i
    have hF_le : F false ≤ F true := by
      refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine hf _ _ fun i ↦ ?_
      refine Fin.cases (by simp) (fun j hj ↦ by simpa using hj) i
    have hG_le : G false ≤ G true := by
      refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine hg _ _ fun i ↦ ?_
      refine Fin.cases (by simp) (fun j hj ↦ by simpa using hj) i
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
    have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ) := by linarith [p.2.2]
    have hcheb :
        ((p : ℝ) * F true + (1 - (p : ℝ)) * F false) *
            ((p : ℝ) * G true + (1 - (p : ℝ)) * G false) ≤
          (p : ℝ) * (F true * G true) + (1 - (p : ℝ)) * (F false * G false) := by
      have hid :
          ((p : ℝ) * (F true * G true) + (1 - (p : ℝ)) * (F false * G false)) -
              ((p : ℝ) * F true + (1 - (p : ℝ)) * F false) *
                ((p : ℝ) * G true + (1 - (p : ℝ)) * G false) =
            (p : ℝ) * (1 - (p : ℝ)) * (F true - F false) * (G true - G false) := by ring
      have hnn : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) * (F true - F false) * (G true - G false) := by
        have h1 : 0 ≤ F true - F false := sub_nonneg.mpr hF_le
        have h2 : 0 ≤ G true - G false := sub_nonneg.mpr hG_le
        positivity
      linarith
    rw [hsplit_sum f, hsplit_sum g, hsplit_sum (fun v ↦ f v * g v)]
    have h1 := mul_le_mul_of_nonneg_left (hmono_b true) hp0
    have h2 := mul_le_mul_of_nonneg_left (hmono_b false) hp1
    linarith

/-- Iterated Harris/FKG lower bound for a finite intersection of increasing events under
`bernDist n p`. -/
theorem harris_fkg_finset {n : ℕ} (p : unitInterval) {ι : Type*}
    (T : Finset ι) (E : ι → (Fin n → Bool) → Prop)
    (hmono : ∀ t ∈ T, ∀ v w, (∀ i, v i = true → w i = true) → E t v → E t w) :
    ∏ t ∈ T, ((bernDist n p).toOuterMeasure {v | E t v}).toReal ≤
      ((bernDist n p).toOuterMeasure {v | ∀ t ∈ T, E t v}).toReal := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, toOuterMeasure_toReal_eq_sum_ite]
    simp [sum_toReal]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hmono_a : ∀ v w, (∀ i, v i = true → w i = true) →
        (if E a v then (1 : ℝ) else 0) ≤ (if E a w then (1 : ℝ) else 0) := by
      intro v w hvw
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (hmono a (Finset.mem_insert_self a s) v w hvw h1)).elim
      · norm_num
      · exact le_rfl
    have hmono_s : ∀ v w, (∀ i, v i = true → w i = true) →
        (if ∀ t ∈ s, E t v then (1 : ℝ) else 0) ≤ (if ∀ t ∈ s, E t w then (1 : ℝ) else 0) := by
      intro v w hvw
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 fun t ht ↦ hmono t (Finset.mem_insert_of_mem ht) v w hvw (h1 t ht)).elim
      · norm_num
      · exact le_rfl
    have hfkg := harris_fkg_bernoulli p _ _ hmono_a hmono_s
    have hih := ih fun t ht ↦ hmono t (Finset.mem_insert_of_mem ht)
    have hpa : ((bernDist n p).toOuterMeasure {v | E a v}).toReal =
        ∑ v : Fin n → Bool, (bernDist n p v).toReal * if E a v then (1 : ℝ) else 0 := by
      rw [toOuterMeasure_toReal_eq_sum_ite]; rfl
    have hps : ((bernDist n p).toOuterMeasure {v | ∀ t ∈ s, E t v}).toReal =
        ∑ v : Fin n → Bool, (bernDist n p v).toReal *
          if ∀ t ∈ s, E t v then (1 : ℝ) else 0 := by
      rw [toOuterMeasure_toReal_eq_sum_ite]; rfl
    have hpall : ((bernDist n p).toOuterMeasure {v | ∀ t ∈ insert a s, E t v}).toReal =
        ∑ v : Fin n → Bool, (bernDist n p v).toReal *
          ((if E a v then (1 : ℝ) else 0) * (if ∀ t ∈ s, E t v then (1 : ℝ) else 0)) := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1
      by_cases h1 : E a v <;> by_cases h2 : ∀ t ∈ s, E t v <;> simp [h1, h2]
    have hnn : 0 ≤ ((bernDist n p).toOuterMeasure {v | E a v}).toReal := ENNReal.toReal_nonneg
    calc ((bernDist n p).toOuterMeasure {v | E a v}).toReal *
            ∏ t ∈ s, ((bernDist n p).toOuterMeasure {v | E t v}).toReal
        ≤ ((bernDist n p).toOuterMeasure {v | E a v}).toReal *
            ((bernDist n p).toOuterMeasure {v | ∀ t ∈ s, E t v}).toReal :=
          mul_le_mul_of_nonneg_left hih hnn
      _ ≤ ((bernDist n p).toOuterMeasure {v | ∀ t ∈ insert a s, E t v}).toReal := by
          rw [hpa, hps, hpall]
          exact hfkg

/-- Factorization of expectations for two functions depending on disjoint coordinate sets under
`bernDist n p`. -/
theorem bernDist_sum_mul_of_disjoint {n : ℕ} (p : unitInterval) (A B : Finset (Fin n))
    (hdisj : Disjoint A B) (f g : (Fin n → Bool) → ℝ)
    (hf : ∀ v w, (∀ i ∈ A, v i = w i) → f v = f w)
    (hg : ∀ v w, (∀ i ∈ B, v i = w i) → g v = g w) :
    (∑ v : Fin n → Bool, (bernDist n p v).toReal * (f v * g v)) =
      (∑ v : Fin n → Bool, (bernDist n p v).toReal * f v) *
        (∑ v : Fin n → Bool, (bernDist n p v).toReal * g v) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n ↦ i ∈ A) (fun _ ↦ Bool)
  let extA : ({i : Fin n // i ∈ A} → Bool) → (Fin n → Bool) :=
    fun a i ↦ if hi : i ∈ A then a ⟨i, hi⟩ else false
  let extC : ({i : Fin n // i ∉ A} → Bool) → (Fin n → Bool) :=
    fun b i ↦ if hi : i ∉ A then b ⟨i, hi⟩ else false
  have hfactor : ∀ h1 h2 : (Fin n → Bool) → ℝ,
      (∀ v w, (∀ i ∈ A, v i = w i) → h1 v = h1 w) →
      (∀ v w, (∀ i ∈ B, v i = w i) → h2 v = h2 w) →
      (∑ v : Fin n → Bool, (bernDist n p v).toReal * (h1 v * h2 v)) =
        (∑ a : {i : Fin n // i ∈ A} → Bool,
            (∏ i : {i : Fin n // i ∈ A}, (coin p (a i)).toReal) * h1 (extA a)) *
          (∑ b : {i : Fin n // i ∉ A} → Bool,
            (∏ i : {i : Fin n // i ∉ A}, (coin p (b i)).toReal) * h2 (extC b)) := by
    intro h1 h2 hh1 hh2
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hmass :
        (bernDist n p (e.symm (a, b))).toReal =
          (∏ i : {i : Fin n // i ∈ A}, (coin p (a i)).toReal) *
            (∏ i : {i : Fin n // i ∉ A}, (coin p (b i)).toReal) := by
      rw [bernDist_apply_toReal]
      have hprod := Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n ↦ i ∈ A)
        (fun i ↦ (coin p (e.symm (a, b) i)).toReal)
      rw [← hprod]
      have h1 : (fun i : {i : Fin n // i ∈ A} ↦ (coin p (e.symm (a, b) i.1)).toReal) =
          fun i ↦ (coin p (a i)).toReal := funext fun i ↦ by simp [e, i.2]
      have h2 : (fun i : {i : Fin n // i ∉ A} ↦ (coin p (e.symm (a, b) i.1)).toReal) =
          fun i ↦ (coin p (b i)).toReal := funext fun i ↦ by simp [e, i.2]
      rw [h1, h2]
      convert rfl
    have heq1 : h1 (e.symm (a, b)) = h1 (extA a) :=
      hh1 _ _ fun i hi ↦ by simp [e, extA, hi]
    have heq2 : h2 (e.symm (a, b)) = h2 (extC b) := by
      refine hh2 _ _ fun i hi ↦ ?_
      have hiA : i ∉ A := Finset.disjoint_right.mp hdisj hi
      simp [e, extC, hiA]
    rw [hmass, heq1, heq2]
    ring
  have hfg := hfactor f g hf hg
  have hf1 := hfactor f (fun _ ↦ 1) hf (fun _ _ _ ↦ rfl)
  have h1g := hfactor (fun _ ↦ 1) g (fun _ _ _ ↦ rfl) hg
  have hsumA :
      (∑ a : {i : Fin n // i ∈ A} → Bool,
          ∏ i : {i : Fin n // i ∈ A}, (coin p (a i)).toReal) = 1 := by
    have h := sum_toReal (pi (fun _ : {i : Fin n // i ∈ A} ↦ coin p))
    simpa [pi_apply, ENNReal.toReal_prod] using h
  have hsumB :
      (∑ b : {i : Fin n // i ∉ A} → Bool,
          ∏ i : {i : Fin n // i ∉ A}, (coin p (b i)).toReal) = 1 := by
    have h := sum_toReal (pi (fun _ : {i : Fin n // i ∉ A} ↦ coin p))
    simpa [pi_apply, ENNReal.toReal_prod] using h
  simp only [mul_one, one_mul] at hf1 h1g
  rw [hsumB, mul_one] at hf1
  rw [hsumA, one_mul] at h1g
  rw [hfg, hf1, h1g]

/-- Product formula for the joint failure of mutually disjoint-support events under `bernDist`. -/
theorem bernDist_prob_forall_not_of_disjoint {n : ℕ} (p : unitInterval) {ι : Type*}
    (S : Finset ι) (N : ι → Finset (Fin n)) (P : ι → (Fin n → Bool) → Prop)
    (hdisj : (S : Set ι).PairwiseDisjoint N)
    (hloc : ∀ x ∈ S, ∀ v w, (∀ i ∈ N x, v i = w i) → (P x v ↔ P x w)) :
    ((bernDist n p).toOuterMeasure {v | ∀ x ∈ S, ¬ P x v}).toReal =
      ∏ x ∈ S, (1 - ((bernDist n p).toOuterMeasure {v | P x v}).toReal) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, toOuterMeasure_toReal_eq_sum_ite]
    simp [sum_toReal]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hdisj_as : Disjoint (N a) (s.biUnion N) := by
      rw [Finset.disjoint_biUnion_right]
      intro y hy
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hy)
        (fun h ↦ ha (h ▸ hy))
    have hdisj_s : (s : Set ι).PairwiseDisjoint N :=
      hdisj.subset (Finset.subset_insert a s)
    have hloc_s : ∀ x ∈ s, ∀ v w, (∀ i ∈ N x, v i = w i) → (P x v ↔ P x w) :=
      fun x hx ↦ hloc x (Finset.mem_insert_of_mem hx)
    have hfact := bernDist_sum_mul_of_disjoint p (N a) (s.biUnion N) hdisj_as
      (fun v ↦ if ¬ P a v then (1 : ℝ) else 0)
      (fun v ↦ if ∀ x ∈ s, ¬ P x v then (1 : ℝ) else 0)
      (fun v w hvw ↦ by simp [hloc a (Finset.mem_insert_self a s) v w hvw])
      (fun v w hvw ↦ by
        have : (∀ x ∈ s, ¬ P x v) ↔ (∀ x ∈ s, ¬ P x w) := by
          refine forall₂_congr fun x hx ↦ not_congr ?_
          exact hloc_s x hx v w fun i hi ↦ hvw i (Finset.mem_biUnion.mpr ⟨x, hx, hi⟩)
        simp [this])
    have hlhs : ((bernDist n p).toOuterMeasure {v | ∀ x ∈ insert a s, ¬ P x v}).toReal =
        ∑ v : Fin n → Bool, (bernDist n p v).toReal *
          ((if ¬ P a v then (1 : ℝ) else 0) * (if ∀ x ∈ s, ¬ P x v then (1 : ℝ) else 0)) := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1
      by_cases h1 : P a v <;> by_cases h2 : ∀ x ∈ s, ¬ P x v <;> simp [h1, h2]
    have hnota :
        (∑ v : Fin n → Bool, (bernDist n p v).toReal * if ¬ P a v then (1 : ℝ) else 0) =
          1 - ((bernDist n p).toOuterMeasure {v | P a v}).toReal := by
      have hc := toOuterMeasure_toReal_add_compl (bernDist n p) {v | P a v}
      rw [toOuterMeasure_toReal_eq_sum_ite] at hc
      have hcomp : ((bernDist n p).toOuterMeasure {v | P a v}ᶜ).toReal =
          ∑ v : Fin n → Bool, (bernDist n p v).toReal * if ¬ P a v then (1 : ℝ) else 0 := by
        rw [toOuterMeasure_toReal_eq_sum_ite]; rfl
      rw [hcomp] at hc
      rw [toOuterMeasure_toReal_eq_sum_ite]
      linarith
    have hs_eq : (∑ v : Fin n → Bool, (bernDist n p v).toReal *
        if ∀ x ∈ s, ¬ P x v then (1 : ℝ) else 0) =
        ((bernDist n p).toOuterMeasure {v | ∀ x ∈ s, ¬ P x v}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite]; rfl
    rw [hlhs, hfact, hnota, hs_eq, ih hdisj_s hloc_s]

/-- Probability of hitting an empty intersection on a subset `T ⊆ Fin n` under `bernDist n p`. -/
theorem bernDist_prob_disjoint {n : ℕ} (p : unitInterval) (T : Finset (Fin n)) :
    ((bernDist n p).toOuterMeasure {v | ∀ i ∈ T, v i = false}).toReal =
      (1 - (p : ℝ)) ^ T.card := by
  classical
  have h := bernDist_prob_forall_not_of_disjoint p T (fun i ↦ {i}) (fun i v ↦ v i = true)
    (fun i _ j _ hij ↦ Finset.disjoint_singleton.mpr hij)
    (fun i _ v w hvw ↦ by rw [hvw i (Finset.mem_singleton_self i)])
  have heq : {v : Fin n → Bool | ∀ i ∈ T, v i = false} =
      {v : Fin n → Bool | ∀ i ∈ T, ¬ v i = true} := by
    ext v; simp
  rw [heq, h]
  calc ∏ i ∈ T, (1 - ((bernDist n p).toOuterMeasure {v | v i = true}).toReal)
      = ∏ _i ∈ T, (1 - (p : ℝ)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [bernDist_prob_single_true]
    _ = (1 - (p : ℝ)) ^ T.card := by simp

/-! ### Binomial mode lower bound and conditioning on `|I| = d` -/

/-- At `p = d / n`, `k = d` maximizes `Pr[|vecToSet v| = k]`, hence
`Pr[|vecToSet v| = d] ≥ 1 / (n + 1)`. -/
theorem bernDist_card_mode_ge {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (p : unitInterval) (hp : (p : ℝ) = (d : ℝ) / (n : ℝ)) :
    ((n + 1 : ℝ))⁻¹ ≤ ((bernDist n p).toOuterMeasure {v | (vecToSet v).card = d}).toReal := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : (0 : ℝ) < (n - d : ℝ) := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by rw [hp]; positivity
  have h1p_eq : 1 - (p : ℝ) = ((n : ℝ) - (d : ℝ)) / (n : ℝ) := by
    rw [hp]; field_simp [hn_pos.ne']
  have h1p_pos : (0 : ℝ) < 1 - (p : ℝ) := by rw [h1p_eq]; positivity
  let prob : ℕ → ℝ := fun k ↦
    ((bernDist n p).toOuterMeasure {v | (vecToSet v).card = k}).toReal
  have hprob_eq : ∀ k ≤ n,
      prob k = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
    intro k hk
    simp only [prob, toOuterMeasure_toReal_eq_sum_ite]
    have hbij : (Finset.univ.filter fun v : Fin n → Bool ↦ (vecToSet v).card = k).card =
        n.choose k := by
      have hcard :
          (Finset.univ.filter fun v : Fin n → Bool ↦ (vecToSet v).card = k).card =
            ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
        refine Finset.card_bij (fun v _ ↦ vecToSet v) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
        · intro v₁ _ v₂ _ heq
          funext i
          apply Bool.eq_iff_iff.mpr
          rw [← mem_vecToSet, ← mem_vecToSet, heq]
        · intro s hs
          refine ⟨fun i ↦ decide (i ∈ s), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hvs : vecToSet (fun i ↦ decide (i ∈ s)) = s := by
              ext i; simp [vecToSet]
            rw [hvs]
            exact (Finset.mem_powersetCard.mp hs).2
          · ext i; simp [vecToSet]
      rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsum_filt :
        (∑ v : Fin n → Bool, (bernDist n p v).toReal *
            if v ∈ {v : Fin n → Bool | (vecToSet v).card = k} then (1 : ℝ) else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin n → Bool ↦ (vecToSet v).card = k),
            (bernDist n p v).toReal := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp
    rw [hsum_filt]
    have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin n → Bool ↦ (vecToSet v).card = k),
        (bernDist n p v).toReal = (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
      intro v hv
      have hc : (vecToSet v).card = k := (Finset.mem_filter.mp hv).2
      rw [bernDist_apply_toReal_pow, hc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hbij]
    ring
  have hstep_up : ∀ k < d, prob k ≤ prob (k + 1) := by
    intro k hkd
    have hkn : k + 1 ≤ n := by omega
    rw [hprob_eq k (by omega), hprob_eq (k + 1) hkn]
    have hch : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
        ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
      have h := Nat.choose_succ_right_eq n k
      exact_mod_cast (by linarith : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
    have hpow_sub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hpow_sub, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ hk1_pos]
    have h1 :
        ((k + 1 : ℕ) : ℝ) *
            ((n.choose k : ℝ) * (p : ℝ) ^ k * ((1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ)))) =
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            (((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) := by ring
    have h2 :
        ((k + 1 : ℕ) : ℝ) *
            ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (k + 1))) =
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            (((n - k : ℕ) : ℝ) * (p : ℝ)) := by
      calc ((k + 1 : ℕ) : ℝ) *
              ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (k + 1)))
          = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) *
              ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) * (p : ℝ)) := by ring
        _ = (((n - k : ℕ) : ℝ) * (n.choose k : ℝ)) *
              ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) * (p : ℝ)) := by rw [hch]
        _ = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
              (((n - k : ℕ) : ℝ) * (p : ℝ)) := by ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [h1p_eq, hp]
    have hsubR : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    rw [hsubR]
    have hkdR : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hkd
    have hdnR : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
    push_cast
    nlinarith
  have hstep_down : ∀ k, d ≤ k → k < n → prob (k + 1) ≤ prob k := by
    intro k hdk hkn
    rw [hprob_eq k (by omega), hprob_eq (k + 1) (by omega)]
    have hch : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
        ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
      have h := Nat.choose_succ_right_eq n k
      exact_mod_cast (by linarith : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
    have hpow_sub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hpow_sub, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ hk1_pos]
    have h1 :
        ((k + 1 : ℕ) : ℝ) *
            ((n.choose k : ℝ) * (p : ℝ) ^ k * ((1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ)))) =
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            (((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) := by ring
    have h2 :
        ((k + 1 : ℕ) : ℝ) *
            ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (k + 1))) =
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            (((n - k : ℕ) : ℝ) * (p : ℝ)) := by
      calc ((k + 1 : ℕ) : ℝ) *
              ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (k + 1)))
          = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) *
              ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) * (p : ℝ)) := by ring
        _ = (((n - k : ℕ) : ℝ) * (n.choose k : ℝ)) *
              ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) * (p : ℝ)) := by rw [hch]
        _ = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
              (((n - k : ℕ) : ℝ) * (p : ℝ)) := by ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [h1p_eq, hp]
    have hsubR : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    rw [hsubR]
    have hdkR : (d : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hdk
    have hdnR : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
    push_cast
    nlinarith
  have hmode : ∀ k ≤ n, prob k ≤ prob d := by
    intro k hkn
    by_cases hkd : k ≤ d
    · have hup : ∀ j, k + j ≤ d → prob k ≤ prob (k + j) := by
        intro j
        induction j with
        | zero => intro _; exact le_rfl
        | succ j ih =>
          intro hle
          exact (ih (by omega)).trans (hstep_up (k + j) (by omega))
      simpa [Nat.add_sub_of_le hkd] using hup (d - k) (by omega)
    · have hdk : d ≤ k := by omega
      have hdn' : ∀ j, d + j ≤ n → prob (d + j) ≤ prob d := by
        intro j
        induction j with
        | zero => intro _; exact le_rfl
        | succ j ih =>
          intro hle
          exact (hstep_down (d + j) (by omega) (by omega)).trans (ih (by omega))
      simpa [Nat.add_sub_of_le hdk] using hdn' (k - d) (by omega)
  have hsum1 : ∑ k ∈ Finset.range (n + 1), prob k = 1 := by
    simp only [prob, toOuterMeasure_toReal_eq_sum_ite]
    rw [Finset.sum_comm]
    calc ∑ v : Fin n → Bool, ∑ k ∈ Finset.range (n + 1),
            (bernDist n p v).toReal * (if (vecToSet v).card = k then (1 : ℝ) else 0)
        = ∑ v : Fin n → Bool, (bernDist n p v).toReal := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_eq_single (vecToSet v).card]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hnot
              have hle : (vecToSet v).card ≤ n := by
                simpa [Fintype.card_fin] using Finset.card_le_univ (vecToSet v)
              exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
      _ = 1 := sum_toReal (bernDist n p)
  have hle_sum : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * prob d := by
    calc (1 : ℝ) = ∑ k ∈ Finset.range (n + 1), prob k := hsum1.symm
      _ ≤ ∑ _k ∈ Finset.range (n + 1), prob d :=
          Finset.sum_le_sum fun k hk ↦ hmode k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = ((n + 1 : ℕ) : ℝ) * prob d := by simp
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [inv_le_iff_one_le_mul₀ hn1_pos]
  push_cast at hle_sum
  linarith

/-- Conditioning a `Bernoulli(d / n)` bad event on `|vecToSet v| = d` transfers to
`uniformSubset n d` with a factor of at most `n + 1`. -/
theorem uniformSubset_prob_le_mul_bernDist {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (p : unitInterval) (hp : (p : ℝ) = (d : ℝ) / (n : ℝ))
    (E : Finset (Fin n) → Prop) :
    ((uniformSubset n d (by omega)).toOuterMeasure {I | E I}).toReal ≤
      ((n + 1 : ℝ)) * ((bernDist n p).toOuterMeasure {v | E (vecToSet v)}).toReal := by
  classical
  let bad := ((Finset.univ : Finset (Fin n)).powersetCard d).filter E
  let mass : ℝ := (p : ℝ) ^ d * (1 - (p : ℝ)) ^ (n - d)
  have hmass_nonneg : 0 ≤ mass := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
    have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ) := by linarith [p.2.2]
    positivity
  have hbern_eq :
      ((bernDist n p).toOuterMeasure {v | (vecToSet v).card = d ∧ E (vecToSet v)}).toReal =
        (bad.card : ℝ) * mass := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    let filt := Finset.univ.filter fun v : Fin n → Bool ↦
      (vecToSet v).card = d ∧ E (vecToSet v)
    have hsum :
        (∑ v : Fin n → Bool, (bernDist n p v).toReal *
            if v ∈ {v : Fin n → Bool | (vecToSet v).card = d ∧ E (vecToSet v)}
            then (1 : ℝ) else 0) =
          ∑ v ∈ filt, (bernDist n p v).toReal := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp
    rw [hsum]
    have hconst : ∀ v ∈ filt, (bernDist n p v).toReal = mass := by
      intro v hv
      rw [bernDist_apply_toReal_pow, (Finset.mem_filter.mp hv).2.1]
    have hbij : filt.card = bad.card := by
      refine Finset.card_bij (fun v _ ↦ vecToSet v) ?_ ?_ ?_
      · intro v hv
        have h := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.1⟩, h.2⟩
      · intro v₁ _ v₂ _ heq
        funext i
        apply Bool.eq_iff_iff.mpr
        rw [← mem_vecToSet, ← mem_vecToSet, heq]
      · intro s hs
        have h := Finset.mem_filter.mp hs
        refine ⟨fun i ↦ decide (i ∈ s), ?_, ?_⟩
        · have hvs : vecToSet (fun i ↦ decide (i ∈ s)) = s := by ext i; simp [vecToSet]
          simp [filt, hvs, (Finset.mem_powersetCard.mp h.1).2, h.2]
        · ext i; simp [vecToSet]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hbij]
  have hmode_eq :
      ((bernDist n p).toOuterMeasure {v | (vecToSet v).card = d}).toReal =
        (n.choose d : ℝ) * mass := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    let filt := Finset.univ.filter fun v : Fin n → Bool ↦ (vecToSet v).card = d
    have hsum :
        (∑ v : Fin n → Bool, (bernDist n p v).toReal *
            if v ∈ {v : Fin n → Bool | (vecToSet v).card = d} then (1 : ℝ) else 0) =
          ∑ v ∈ filt, (bernDist n p v).toReal := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp
    rw [hsum]
    have hconst : ∀ v ∈ filt, (bernDist n p v).toReal = mass := by
      intro v hv
      rw [bernDist_apply_toReal_pow, (Finset.mem_filter.mp hv).2]
    have hbij : filt.card = n.choose d := by
      have h1 : filt.card = ((Finset.univ : Finset (Fin n)).powersetCard d).card := by
        refine Finset.card_bij (fun v _ ↦ vecToSet v) ?_ ?_ ?_
        · intro v hv
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro v₁ _ v₂ _ heq
          funext i
          apply Bool.eq_iff_iff.mpr
          rw [← mem_vecToSet, ← mem_vecToSet, heq]
        · intro s hs
          refine ⟨fun i ↦ decide (i ∈ s), ?_, ?_⟩
          · have hvs : vecToSet (fun i ↦ decide (i ∈ s)) = s := by ext i; simp [vecToSet]
            simp [filt, hvs, (Finset.mem_powersetCard.mp hs).2]
          · ext i; simp [vecToSet]
      rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hbij]
  have hmode_ge := bernDist_card_mode_ge hd1 hdn p hp
  rw [hmode_eq] at hmode_ge
  have hmode_pos : 0 < (n.choose d : ℝ) * mass :=
    lt_of_lt_of_le (by positivity) hmode_ge
  have hmono_ev :
      ((bernDist n p).toOuterMeasure {v | (vecToSet v).card = d ∧ E (vecToSet v)}).toReal ≤
        ((bernDist n p).toOuterMeasure {v | E (vecToSet v)}).toReal := by
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
    exact (bernDist n p).toOuterMeasure.mono fun v hv ↦ hv.2
  rw [hbern_eq] at hmono_ev
  rw [toOuterMeasure_uniformSubset_toReal]
  have hfilt_eq :
      (((Finset.univ : Finset (Fin n)).powersetCard d).filter
          (· ∈ {I : Finset (Fin n) | E I})) = bad := by
    ext I; simp [bad]
  rw [hfilt_eq]
  have hmass_pos : 0 < mass := by
    by_contra hle
    have : mass = 0 := le_antisymm (not_lt.mp hle) hmass_nonneg
    rw [this, mul_zero] at hmode_pos
    exact lt_irrefl _ hmode_pos
  have hchoose_pos : (0 : ℝ) < (n.choose d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  calc (bad.card : ℝ) / (n.choose d : ℝ)
      = ((bad.card : ℝ) * mass) / ((n.choose d : ℝ) * mass) := by
          field_simp [hmass_pos.ne', hchoose_pos.ne']
    _ ≤ ((bernDist n p).toOuterMeasure {v | E (vecToSet v)}).toReal /
          ((n.choose d : ℝ) * mass) :=
        div_le_div_of_nonneg_right hmono_ev hmode_pos.le
    _ ≤ ((bernDist n p).toOuterMeasure {v | E (vecToSet v)}).toReal / ((n + 1 : ℝ))⁻¹ :=
        div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity) hmode_ge
    _ = (n + 1 : ℝ) * ((bernDist n p).toOuterMeasure {v | E (vecToSet v)}).toReal := by
        rw [div_inv_eq_mul, mul_comm]

/-! ### Combinatorial helpers: greedy independent set, disjoint blocks, and fiber bound -/

/-- Greedy extraction of a subset `S ⊆ U` with pairwise disjoint neighborhoods `N x` and
`|U| ≤ B * |S|`. -/
theorem exists_pairwiseDisjoint_subset {α β : Type*} [DecidableEq β]
    (N : α → Finset β) (B : ℕ) (hB : 1 ≤ B) :
    ∀ (m : ℕ) (U : Finset α),
      U.card ≤ m →
      (∀ x ∈ U, (U.filter fun y ↦ ¬ Disjoint (N x) (N y)).card ≤ B) →
      ∃ S : Finset α, S ⊆ U ∧ (S : Set α).PairwiseDisjoint N ∧ U.card ≤ B * S.card
  | 0, U, hm, _ => by
    have hU : U = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨∅, hU ▸ Finset.Subset.refl _, by simp, by simp [hU]⟩
  | m + 1, U, hm, hdeg => by
    classical
    by_cases hU : U = ∅
    · exact ⟨∅, hU ▸ Finset.Subset.refl _, by simp, by simp [hU]⟩
    · obtain ⟨x, hxU⟩ := Finset.nonempty_iff_ne_empty.mpr hU
      let U' : Finset α := (U.erase x).filter fun y ↦ Disjoint (N x) (N y)
      have hU'_sub : U' ⊆ U := (Finset.filter_subset _ _).trans (Finset.erase_subset x U)
      have hx_not_U' : x ∉ U' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hU'_lt : U'.card < U.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hU'_sub, fun h ↦ hx_not_U' (h ▸ hxU)⟩)
      have hrem_sub : U \ U' ⊆ insert x (U.filter fun y ↦ ¬ Disjoint (N x) (N y)) := by
        intro y hy
        have hyU := (Finset.mem_sdiff.mp hy).1
        have hyNot := (Finset.mem_sdiff.mp hy).2
        by_cases hyx : y = x
        · exact hyx ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyU, ?_⟩)
          intro hdisj
          exact hyNot (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hyU⟩, hdisj⟩)
      have hrem_card : U.card - U'.card ≤ B := by
        have h1 : (U \ U').card = U.card - U'.card := Finset.card_sdiff_of_subset hU'_sub
        by_cases hNx : (N x).Nonempty
        · rw [← h1]
          have hx_in : x ∈ U.filter fun y ↦ ¬ Disjoint (N x) (N y) := by
            refine Finset.mem_filter.mpr ⟨hxU, ?_⟩
            rw [Finset.not_disjoint_iff]
            obtain ⟨z, hz⟩ := hNx
            exact ⟨z, hz, hz⟩
          have hsub2 : U \ U' ⊆ U.filter fun y ↦ ¬ Disjoint (N x) (N y) := by
            intro y hy
            have := hrem_sub hy
            simp only [Finset.mem_insert] at this
            rcases this with rfl | h
            · exact hx_in
            · exact h
          exact (Finset.card_le_card hsub2).trans (hdeg x hxU)
        · have hNxE : N x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNx
          have hU'eq : U' = U.erase x := by
            ext y; simp [U', hNxE]
          rw [hU'eq, Finset.card_erase_of_mem hxU]
          omega
      have hdeg' : ∀ y ∈ U', (U'.filter fun z ↦ ¬ Disjoint (N y) (N z)).card ≤ B := by
        intro y hy
        refine (Finset.card_le_card ?_).trans (hdeg y (hU'_sub hy))
        exact Finset.filter_subset_filter _ hU'_sub
      obtain ⟨S', hS'_sub, hS'_disj, hS'_card⟩ :=
        exists_pairwiseDisjoint_subset N B hB m U' (by omega) hdeg'
      have hx_not_S' : x ∉ S' := fun h ↦ hx_not_U' (hS'_sub h)
      refine ⟨insert x S', Finset.insert_subset_iff.mpr ⟨hxU, hS'_sub.trans hU'_sub⟩, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · exact (hab rfl).elim
        · exact (Finset.mem_filter.mp (hS'_sub hb')).2
        · exact (Finset.mem_filter.mp (hS'_sub ha')).2.symm
        · exact hS'_disj ha' hb' hab
      · rw [Finset.card_insert_of_notMem hx_not_S']
        have hU'_le : U'.card ≤ U.card := Finset.card_le_card hU'_sub
        have hadd : U.card ≤ U'.card + B := by omega
        nlinarith

/-- Partitioning at least `K * M` elements of `S` into `K` pairwise disjoint blocks of size `M`. -/
theorem exists_disjoint_blocks {α : Type*} :
    ∀ (K M : ℕ) (S : Finset α), K * M ≤ S.card →
      ∃ blk : Fin K → Finset α,
        (∀ j, blk j ⊆ S ∧ (blk j).card = M) ∧
        ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (blk j₁) (blk j₂)
  | 0, _, _, _ => ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | K + 1, M, S, hcard => by
    classical
    have hM_le : M ≤ S.card := by nlinarith
    obtain ⟨B0, hB0_sub, hB0_card⟩ := Finset.exists_subset_card_eq hM_le
    have hrem : K * M ≤ (S \ B0).card := by
      rw [Finset.card_sdiff_of_subset hB0_sub, hB0_card]
      have hsum : K * M + M ≤ S.card := by nlinarith
      omega
    obtain ⟨blk', hblk'_prop, hblk'_disj⟩ := exists_disjoint_blocks K M (S \ B0) hrem
    refine ⟨Fin.cons B0 blk', ?_, ?_⟩
    · intro j
      refine Fin.cases ⟨hB0_sub, hB0_card⟩ (fun i ↦ ?_) j
      exact ⟨(hblk'_prop i).1.trans Finset.sdiff_subset, (hblk'_prop i).2⟩
    · intro j₁ j₂
      refine Fin.cases ?_ (fun i₁ ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun i₂ ↦ ?_) j₂
      · intro hne; exact (hne rfl).elim
      · intro _; exact Finset.disjoint_of_subset_right (hblk'_prop i₂).1 Finset.disjoint_sdiff
      · intro _; exact Finset.disjoint_of_subset_left (hblk'_prop i₁).1 Finset.sdiff_disjoint
      · intro hne; exact hblk'_disj i₁ i₂ (fun h ↦ hne (congrArg Fin.succ h))

/-- Analytic cost inequality: for all `k ≥ 2` and `p ∈ (0, 1)`,
`k * log (1 / (1 - (1 - p)^(k - 1))) ≤ 2 / p`. -/
theorem mul_log_inv_one_sub_pow_le {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    (k : ℝ) * Real.log (1 / (1 - (1 - p) ^ (k - 1))) ≤ 2 / p := by
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_lt1 : 1 - p < 1 := by linarith
  have hk1_pos : 1 ≤ k - 1 := by omega
  have hpow_lt1 : (1 - p) ^ (k - 1) < 1 := pow_lt_one₀ h1p_pos.le h1p_lt1 (by omega)
  have hpow_pos : 0 < (1 - p) ^ (k - 1) := pow_pos h1p_pos (k - 1)
  have hdenom_pos : 0 < 1 - (1 - p) ^ (k - 1) := by linarith
  let β : ℝ := -((k - 1 : ℕ) : ℝ) * Real.log (1 - p)
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg h1p_pos h1p_lt1
  have hlog_le_negp : Real.log (1 - p) ≤ -p := by
    linarith [Real.log_le_sub_one_of_pos h1p_pos]
  have hβ_pos : 0 < β := by
    have hk1R : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1_pos
    nlinarith
  have hβ_ge : ((k - 1 : ℕ) : ℝ) * p ≤ β := by
    have hk1R : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [β]
    nlinarith
  have hexp_eq : Real.exp (-β) = (1 - p) ^ (k - 1) := by
    dsimp only [β]
    rw [neg_mul, neg_neg, Real.exp_nat_mul, Real.exp_log h1p_pos]
  have hcore : β * Real.log (1 / (1 - Real.exp (-β))) ≤ 1 := by
    by_cases hβ1 : β ≤ 1
    · have hexp_inv : Real.exp (-β) ≤ 1 / (1 + β) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp β])
      have h1sub : β / 2 ≤ 1 - Real.exp (-β) := by
        have h1 : β / (1 + β) ≤ 1 - Real.exp (-β) := by
          have : 1 - 1 / (1 + β) = β / (1 + β) := by
            field_simp [show (1 + β) ≠ 0 by linarith]; ring
          linarith
        have h2 : β / 2 ≤ β / (1 + β) :=
          div_le_div_of_nonneg_left hβ_pos.le (by linarith) (by linarith)
        linarith
      have hinv_le : 1 / (1 - Real.exp (-β)) ≤ 2 / β := by
        rw [div_le_div_iff₀ (by linarith) hβ_pos]
        linarith
      have hlog_le : Real.log (1 / (1 - Real.exp (-β))) ≤ Real.log (2 / β) :=
        Real.log_le_log (by rw [hexp_eq]; positivity) hinv_le
      have hlog_2β : Real.log (2 / β) ≤ 2 / (Real.exp 1 * β) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 2 / (Real.exp 1 * β) by positivity)
        have hrew : Real.log (2 / (Real.exp 1 * β)) = Real.log (2 / β) - 1 := by
          have h2 : 2 / (Real.exp 1 * β) = (2 / β) / Real.exp 1 := by ring
          rw [h2, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
        linarith
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc β * Real.log (1 / (1 - Real.exp (-β)))
          ≤ β * (2 / (Real.exp 1 * β)) :=
            mul_le_mul_of_nonneg_left (hlog_le.trans hlog_2β) hβ_pos.le
        _ = 2 / Real.exp 1 := by field_simp [hβ_pos.ne', (Real.exp_pos 1).ne']
        _ ≤ 1 := by rw [div_le_one (Real.exp_pos 1)]; exact h2e
    · have hβ_gt1 : 1 < β := lt_of_not_ge hβ1
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_le_half : Real.exp (-β) ≤ 1 / 2 := by
        have h1 : Real.exp (-β) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith
        linarith
      have hlog_le : Real.log (1 / (1 - Real.exp (-β))) ≤ 2 * Real.exp (-β) := by
        have hpos1 : 0 < 1 - Real.exp (-β) := by linarith
        have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - Real.exp (-β)) by positivity)
        have h2 : 1 / (1 - Real.exp (-β)) - 1 = Real.exp (-β) / (1 - Real.exp (-β)) := by
          field_simp [hpos1.ne']; ring
        have h3 : Real.exp (-β) / (1 - Real.exp (-β)) ≤ 2 * Real.exp (-β) := by
          rw [div_le_iff₀ hpos1]
          nlinarith [Real.exp_pos (-β)]
        linarith
      have hβe : β * Real.exp (-β) ≤ (Real.exp 1)⁻¹ := by
        have h1 : β ≤ Real.exp (β - 1) := by linarith [Real.add_one_le_exp (β - 1)]
        have h2 : β * Real.exp (-β) ≤ Real.exp (β - 1) * Real.exp (-β) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        rw [← Real.exp_add] at h2
        have h3 : (β - 1) + (-β) = -1 := by ring
        rw [h3] at h2
        exact h2.trans_eq (Real.exp_neg 1)
      have h2inv : 2 * (Real.exp 1)⁻¹ ≤ 1 := by
        have h : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        linarith
      calc β * Real.log (1 / (1 - Real.exp (-β)))
          ≤ β * (2 * Real.exp (-β)) := mul_le_mul_of_nonneg_left hlog_le hβ_pos.le
        _ = 2 * (β * Real.exp (-β)) := by ring
        _ ≤ 2 * (Real.exp 1)⁻¹ := by linarith
        _ ≤ 1 := h2inv
  rw [← hexp_eq]
  have hk_le : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    have : k ≤ 2 * (k - 1) := by omega
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-β))) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by linarith)]
    linarith [Real.exp_pos (-β)]
  have hk_le_β : (k : ℝ) ≤ 2 * β / p := by
    rw [le_div_iff₀ hp0]
    nlinarith
  calc (k : ℝ) * Real.log (1 / (1 - Real.exp (-β)))
      ≤ (2 * β / p) * Real.log (1 / (1 - Real.exp (-β))) :=
        mul_le_mul_of_nonneg_right hk_le_β hlog_nn
    _ = (2 / p) * (β * Real.log (1 / (1 - Real.exp (-β)))) := by ring
    _ ≤ (2 / p) * 1 := mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = 2 / p := mul_one _

/-- Fiber cardinality bound for a fixed deterministic test family `Q` and decoder `L`: if
`A(I)` is the set of disguised defectives and `Z(I)` is the set of disguised non-defectives, then
`Pr_{I ∼ binom([n], d)}[L(Y(I)) = I] ≤ 1 / (K_fib + 1) + Pr[|A(I)| = 0 ∨ |Z(I)| < K_fib]`. -/
theorem det_success_le_fiber_bound {n d q : ℕ} (hdn : d ≤ n)
    (Q : Fin q → Finset (Fin n)) (L : (Fin q → Bool) → Finset (Fin n)) (Kfib : ℕ) :
    let ans : Finset (Fin n) → (Fin q → Bool) := fun I t ↦ testResult I (Q t)
    let A : Finset (Fin n) → Finset (Fin n) := fun I ↦
      I.filter fun x ↦ ∀ t : Fin q, x ∈ Q t → ¬ Disjoint (Q t \ {x}) I
    let Z : Finset (Fin n) → Finset (Fin n) := fun I ↦
      (Finset.univ \ I).filter fun y ↦ ∀ t : Fin q, y ∈ Q t → ¬ Disjoint (Q t) I
    ((uniformSubset n d hdn).toOuterMeasure {I | L (ans I) = I}).toReal ≤
      1 / ((Kfib : ℝ) + 1) +
        ((uniformSubset n d hdn).toOuterMeasure
          {I | (A I).card = 0 ∨ (Z I).card < Kfib}).toReal := by
  classical
  intro ans A Z
  let fam : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard d
  let fiber : (Fin q → Bool) → Finset (Finset (Fin n)) := fun y ↦
    fam.filter fun I ↦ ans I = y
  have hfiber_ge : ∀ I ∈ fam, 1 ≤ (A I).card → Kfib ≤ (Z I).card →
      Kfib + 1 ≤ (fiber (ans I)).card := by
    intro I hI hA hZ
    have hI_card : I.card = d := (Finset.mem_powersetCard.mp hI).2
    obtain ⟨x, hxA⟩ := Finset.card_pos.mp hA
    have hxI : x ∈ I := (Finset.mem_filter.mp hxA).1
    have hxdisg : ∀ t : Fin q, x ∈ Q t → ¬ Disjoint (Q t \ {x}) I :=
      (Finset.mem_filter.mp hxA).2
    let swaps : Finset (Finset (Fin n)) := (Z I).image fun y ↦ insert y (I.erase x)
    have hswaps_sub : insert I swaps ⊆ fiber (ans I) := by
      intro J hJ
      simp only [Finset.mem_insert, swaps, Finset.mem_image] at hJ
      rcases hJ with rfl | ⟨y, hyZ, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hI, rfl⟩
      · have hyNotI : y ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyZ).1).2
        have hydisg : ∀ t : Fin q, y ∈ Q t → ¬ Disjoint (Q t) I :=
          (Finset.mem_filter.mp hyZ).2
        have hyNotEr : y ∉ I.erase x := fun h ↦ hyNotI (Finset.mem_of_mem_erase h)
        have hJ_card : (insert y (I.erase x)).card = d := by
          rw [Finset.card_insert_of_notMem hyNotEr, Finset.card_erase_of_mem hxI]
          have : 1 ≤ I.card := Finset.one_le_card.mpr ⟨x, hxI⟩
          omega
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ_card⟩, ?_⟩
        funext t
        apply Bool.eq_iff_iff.mpr
        simp only [ans, testResult_eq_true_iff_exists]
        constructor
        · rintro ⟨w, hwQ, hwJ⟩
          simp only [Finset.mem_insert, Finset.mem_erase] at hwJ
          rcases hwJ with rfl | ⟨_, hwI⟩
          · exact Finset.not_disjoint_iff.mp (hydisg t hwQ)
          · exact ⟨w, hwQ, hwI⟩
        · rintro ⟨w, hwQ, hwI⟩
          by_cases hwx : w = x
          · subst hwx
            obtain ⟨w', hw'sdiff, hw'I⟩ := Finset.not_disjoint_iff.mp (hxdisg t hwQ)
            have hw'Q := (Finset.mem_sdiff.mp hw'sdiff).1
            have hw'ne : w' ≠ w := by
              intro heq; exact (Finset.mem_sdiff.mp hw'sdiff).2 (by simp [heq])
            exact ⟨w', hw'Q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw'ne, hw'I⟩)⟩
          · exact ⟨w, hwQ, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwx, hwI⟩)⟩
    have hI_not_swaps : I ∉ swaps := by
      intro hmem
      obtain ⟨y, hyZ, heq⟩ := Finset.mem_image.mp hmem
      have hyNotI : y ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyZ).1).2
      exact hyNotI (heq ▸ Finset.mem_insert_self y _)
    have hinj_swap : Set.InjOn (fun y ↦ insert y (I.erase x)) (Z I : Set (Fin n)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      dsimp only at heq
      have hy₁_not : y₁ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₁).1).2
      have hmem : y₁ ∈ insert y₂ (I.erase x) := heq ▸ Finset.mem_insert_self y₁ _
      simp only [Finset.mem_insert, Finset.mem_erase] at hmem
      rcases hmem with h | ⟨_, h⟩
      · exact h
      · exact (hy₁_not h).elim
    calc Kfib + 1 ≤ (Z I).card + 1 := Nat.add_le_add_right hZ 1
      _ = swaps.card + 1 := by rw [Finset.card_image_of_injOn hinj_swap]
      _ = (insert I swaps).card := (Finset.card_insert_of_notMem hI_not_swaps).symm
      _ ≤ (fiber (ans I)).card := Finset.card_le_card hswaps_sub
  let succSet := fam.filter fun I ↦ L (ans I) = I
  let bigY := Finset.univ.filter fun y : Fin q → Bool ↦ Kfib + 1 ≤ (fiber y).card
  let bigSucc := succSet.filter fun I ↦ ans I ∈ bigY
  let smallSucc := succSet.filter fun I ↦ ans I ∉ bigY
  have hsucc_split : succSet.card = bigSucc.card + smallSucc.card :=
    (Finset.card_filter_add_card_filter_not (s := succSet) (fun I ↦ ans I ∈ bigY)).symm
  have hbig_le : (Kfib + 1) * bigSucc.card ≤ fam.card := by
    have hinj : Set.InjOn ans (bigSucc : Set (Finset (Fin n))) := by
      intro I₁ hI₁ I₂ hI₂ heq
      have h1 : L (ans I₁) = I₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hI₁).1).2
      have h2 : L (ans I₂) = I₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hI₂).1).2
      rw [← h1, ← h2, heq]
    have him_sub : bigSucc.image ans ⊆ bigY := by
      intro y hy
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hI).2
    calc (Kfib + 1) * bigSucc.card
        = (Kfib + 1) * (bigSucc.image ans).card := by
            rw [Finset.card_image_of_injOn hinj]
      _ ≤ (Kfib + 1) * bigY.card := Nat.mul_le_mul_left _ (Finset.card_le_card him_sub)
      _ = ∑ _y ∈ bigY, (Kfib + 1) := by simp [mul_comm]
      _ ≤ ∑ y ∈ bigY, (fiber y).card :=
          Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2
      _ = (bigY.biUnion fiber).card := by
          rw [Finset.card_biUnion]
          intro y₁ _ y₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro I h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ fam.card := Finset.card_le_card
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have hsmall_le :
      smallSucc.card ≤ (fam.filter fun I ↦ (A I).card = 0 ∨ (Z I).card < Kfib).card := by
    refine Finset.card_le_card fun I hI ↦ ?_
    have hI_fam : I ∈ fam := (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
    have hnotbig : ¬ (Kfib + 1 ≤ (fiber (ans I)).card) := by
      have h := (Finset.mem_filter.mp hI).2
      simpa [bigY] using h
    refine Finset.mem_filter.mpr ⟨hI_fam, ?_⟩
    by_contra hgood
    push Not at hgood
    exact hnotbig (hfiber_ge I hI_fam (by omega) hgood.2)
  rw [toOuterMeasure_uniformSubset_toReal, toOuterMeasure_uniformSubset_toReal]
  have hfam_card : fam.card = n.choose d := by
    simp [fam, Finset.card_powersetCard]
  have hpos_nd : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  have h1 : (fam.filter (· ∈ {I : Finset (Fin n) | L (ans I) = I})).card = succSet.card := rfl
  have h2 :
      (fam.filter (· ∈ {I : Finset (Fin n) | (A I).card = 0 ∨ (Z I).card < Kfib})).card =
        (fam.filter fun I ↦ (A I).card = 0 ∨ (Z I).card < Kfib).card := rfl
  rw [h1, h2]
  have hbig_div : (bigSucc.card : ℝ) / (n.choose d : ℝ) ≤ 1 / ((Kfib : ℝ) + 1) := by
    rw [div_le_div_iff₀ hpos_nd (by positivity)]
    have hR : ((Kfib : ℝ) + 1) * (bigSucc.card : ℝ) ≤ (n.choose d : ℝ) := by
      rw [← hfam_card]
      exact_mod_cast hbig_le
    linarith
  have hsmall_div :
      (smallSucc.card : ℝ) / (n.choose d : ℝ) ≤
        ((fam.filter fun I ↦ (A I).card = 0 ∨ (Z I).card < Kfib).card : ℝ) /
          (n.choose d : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hsmall_le) hpos_nd.le
  have hsplitR : (succSet.card : ℝ) / (n.choose d : ℝ) =
      (bigSucc.card : ℝ) / (n.choose d : ℝ) + (smallSucc.card : ℝ) / (n.choose d : ℝ) := by
    rw [hsucc_split, Nat.cast_add, add_div]
  linarith

/-- Growth helper: for every `B : ℕ`, there exists `r ≥ 4` such that `2 ^ (2 * r)` dominates
`B * (r + 1) ^ 2 + 100` and `2 ^ r` dominates `4 * B * r ^ 2`. -/
theorem exists_r_large (B : ℕ) :
    ∃ r : ℕ, 4 ≤ r ∧ B * (r + 1) ^ 2 + 100 ≤ 2 ^ (2 * r) ∧ 4 * B * r ^ 2 ≤ 2 ^ r := by
  have hpow2 : ∀ k : ℕ, 12 ≤ k → (k + 1) ^ 3 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hmul : (m + 2) ^ 3 ≤ 2 * (m + 1) ^ 3 := by
        have h1 : (m + 2) ^ 3 = (m + 1) ^ 3 + 3 * (m + 1) ^ 2 + 3 * (m + 1) + 1 := by ring
        have hm1 : 13 ≤ m + 1 := by omega
        have hsq : 13 * (m + 1) ≤ (m + 1) ^ 2 := by nlinarith
        have hcu : 13 * (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by nlinarith
        nlinarith
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have heq : (m + 1 + 1) ^ 3 = (m + 2) ^ 3 := rfl
      rw [heq, hpow]
      omega
  let r := max 16 (4 * B + 100)
  refine ⟨r, by omega, ?_, ?_⟩
  · have h12 : 12 ≤ r := by omega
    have h1 := hpow2 r h12
    have h2 : 2 ^ r ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hBr : B + 1 ≤ r + 1 := by omega
    have hsq : B * (r + 1) ^ 2 + 100 ≤ (r + 1) ^ 3 := by
      have : (r + 1) ^ 3 = (r + 1) * (r + 1) ^ 2 := by ring
      have hr16 : 16 ≤ r := le_max_left _ _
      nlinarith
    omega
  · have h12 : 12 ≤ r := by omega
    have h1 := hpow2 r h12
    have h4B : 4 * B ≤ r + 1 := by omega
    have hsq : 4 * B * r ^ 2 ≤ (r + 1) ^ 3 := by
      have : (r + 1) ^ 3 = (r + 1) * (r + 1) ^ 2 := by ring
      nlinarith
    omega

end Papers.arxiv_2608_11858
