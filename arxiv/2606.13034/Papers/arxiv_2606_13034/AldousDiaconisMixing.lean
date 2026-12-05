module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aastha Kataria, Devansh Desai, Ashwini
   Dalvi, Sagar Korde, Abhijeet Pasi, Irfan N A Siddavatam, Sudhir Ranjan Jain, "A Quantum
   Algorithm for Random Number Generation", arXiv:2606.13034, https://arxiv.org/abs/2606.13034.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13034.AldousDiaconis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm

/-!
# Mixing-Time Upper Bound for the Top-to-Random Shuffle

This module completes the proof of Theorem 1 (`thm:aldous`, `main.tex:304-321`) of Kataria et al.
(`arXiv:2606.13034`) by establishing the coupon-collector duality for `strongUniformTail`, the
union and three-term Bonferroni bounds, and the explicit mixing-time bound
$t_{\mathrm{mix}}(e^{-c}) \le n \ln n + c n$ for all $n \ge 1$ and $c > 0$.

## Main results

* `Papers.arxiv_2606_13034.strongUniformTail_eq_coupon_miss`:
  $\mathbb{P}(\tau > k)$ equals the coupon-collector miss probability for $k$ uniform draws
  from `Fin n`.
* `Papers.arxiv_2606_13034.strongUniformTail_le_union_bound`:
  $\mathbb{P}(\tau > k) \le n (1 - 1/n)^k$.
* `Papers.arxiv_2606_13034.aldous_diaconis_mixing_time_le`:
  $t_{\mathrm{mix}}(e^{-c}) \le \lfloor n \ln n + c n \rfloor$ for all $n \ge 1$ and $c > 0$.
* `Papers.arxiv_2606_13034.aldous_diaconis_mixing_time_toReal_le`:
  $t_{\mathrm{mix}}(e^{-c}) \le n \ln n + c n$ (`main.tex:319`).
-/

public section

open scoped ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2606_13034

open Cslib.Probability Cslib.Probability.PMF

/-- Survival probability after `k` steps of a pure-birth chain with success rates `rates`. -/
private def birthSurvive : List ℝ → ℕ → ℝ
  | [], _ => 0
  | _ :: _, 0 => 1
  | r :: rs, k + 1 => (1 - r) * birthSurvive (r :: rs) k + r * birthSurvive rs k

private lemma birthSurvive_swap (r₁ r₂ : ℝ) (rs : List ℝ) :
    ∀ k : ℕ, birthSurvive (r₁ :: r₂ :: rs) k = birthSurvive (r₂ :: r₁ :: rs) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => simp only [birthSurvive]; ring
    | k + 2 =>
      have hrec : ∀ a b : ℝ,
          birthSurvive (a :: b :: rs) (k + 2) =
            ((1 - a) + (1 - b)) * birthSurvive (a :: b :: rs) (k + 1) -
              (1 - a) * (1 - b) * birthSurvive (a :: b :: rs) k +
              a * b * birthSurvive rs k := by
        intro a b
        have e1 : birthSurvive (a :: b :: rs) (k + 2) =
            (1 - a) * birthSurvive (a :: b :: rs) (k + 1) + a * birthSurvive (b :: rs) (k + 1) :=
          rfl
        have e2 : birthSurvive (b :: rs) (k + 1) =
            (1 - b) * birthSurvive (b :: rs) k + b * birthSurvive rs k := rfl
        have e0 : birthSurvive (a :: b :: rs) (k + 1) =
            (1 - a) * birthSurvive (a :: b :: rs) k + a * birthSurvive (b :: rs) k := rfl
        have e3 : a * birthSurvive (b :: rs) k =
            birthSurvive (a :: b :: rs) (k + 1) - (1 - a) * birthSurvive (a :: b :: rs) k := by
          linarith [e0]
        calc
          birthSurvive (a :: b :: rs) (k + 2)
              = (1 - a) * birthSurvive (a :: b :: rs) (k + 1) +
                  (1 - b) * (a * birthSurvive (b :: rs) k) + a * b * birthSurvive rs k := by
            rw [e1, e2]; ring
          _ = ((1 - a) + (1 - b)) * birthSurvive (a :: b :: rs) (k + 1) -
                (1 - a) * (1 - b) * birthSurvive (a :: b :: rs) k +
                a * b * birthSurvive rs k := by
            rw [e3]; ring
      rw [hrec r₁ r₂, hrec r₂ r₁, ih (k + 1) (by omega), ih k (by omega)]
      ring

private lemma birthSurvive_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) :
    ∀ k : ℕ, birthSurvive l₁ k = birthSurvive l₂ k := by
  induction h with
  | nil => intro _; rfl
  | @cons x l₁ l₂ _ ih =>
    intro k
    induction k with
    | zero => rfl
    | succ k ihk => simp only [birthSurvive, ihk, ih k]
  | swap x y l => exact birthSurvive_swap y x l
  | trans _ _ ih₁ ih₂ => intro k; exact (ih₁ k).trans (ih₂ k)

private noncomputable def rateTail (n : ℕ) (s : ℕ) : List ℝ :=
  (List.range (n - s)).map fun i => ((s + i + 1 : ℕ) : ℝ) / n

private lemma rateTail_eq_cons {n s : ℕ} (hs : s < n) :
    rateTail n s = (((s + 1 : ℕ) : ℝ) / n) :: rateTail n (s + 1) := by
  unfold rateTail
  have hsub : n - s = (n - (s + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ List.cons (by simp) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_def]
  push_cast
  ring

private lemma stageChain_surviveFrom {n : ℕ} [NeZero n] :
    ∀ (k : ℕ) (s : Fin (n + 1)),
      1 - (((stageChain n ^ k) s) (Fin.last n)).toReal = birthSurvive (rateTail n s.1) k := by
  intro k
  induction k with
  | zero =>
    intro s
    simp only [pow_zero, MarkovChain.one_apply, PMF.pure_apply]
    by_cases hsn : s.1 < n
    · have hne : Fin.last n ≠ s := fun h => by
        have := congrArg Fin.val h; simp [Fin.last] at this; omega
      rw [rateTail_eq_cons hsn, ite_eq_right hne]
      simp [birthSurvive]
    · have heq : Fin.last n = s := Fin.ext (by simp [Fin.last]; omega)
      have hnil : rateTail n s.1 = [] := by simp [rateTail, show n - s.1 = 0 by omega]
      rw [heq, hnil]
      simp [birthSurvive]
  | succ k ih =>
    intro s
    rw [MarkovChain.pow_succ_apply']
    have hsum1 : ∑ t : Fin (n + 1), ((stageChain n s) t).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← (stageChain n s).tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun t _ => (stageChain n s).apply_ne_top t]
    have hbind :
        (((stageChain n s).bind (stageChain n ^ k)) (Fin.last n)).toReal =
          ∑ t : Fin (n + 1), ((stageChain n s) t).toReal *
            (((stageChain n ^ k) t) (Fin.last n)).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun t _ =>
          ENNReal.mul_ne_top ((stageChain n s).apply_ne_top t)
            (((stageChain n ^ k) t).apply_ne_top _)]
      simp_rw [ENNReal.toReal_mul]
    rw [hbind]
    have hone_sub :
        1 - ∑ t : Fin (n + 1), ((stageChain n s) t).toReal *
            (((stageChain n ^ k) t) (Fin.last n)).toReal =
          ∑ t : Fin (n + 1), ((stageChain n s) t).toReal *
            (1 - (((stageChain n ^ k) t) (Fin.last n)).toReal) := by
      have : ∑ t : Fin (n + 1), ((stageChain n s) t).toReal *
          (1 - (((stageChain n ^ k) t) (Fin.last n)).toReal) =
        ∑ t : Fin (n + 1), ((stageChain n s) t).toReal -
          ∑ t : Fin (n + 1), ((stageChain n s) t).toReal *
            (((stageChain n ^ k) t) (Fin.last n)).toReal := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    rw [hone_sub]
    simp_rw [ih, stageChain_step_apply]
    by_cases hsn : s.1 < n
    · rw [rateTail_eq_cons hsn, birthSurvive]
      let s1 : Fin (n + 1) := ⟨s.1 + 1, by omega⟩
      have hne : s ≠ s1 := fun h => by have := congrArg Fin.val h; simp [s1] at this
      rw [Finset.sum_eq_add s s1 hne]
      · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        have hsub : ((n : ℝ) - 1 - (s.1 : ℝ)) / n = 1 - ((s.1 + 1 : ℕ) : ℝ) / n := by
          push_cast; field_simp [hn]; ring
        have hne' : s1 ≠ s := hne.symm
        rw [ite_eq_left hsn, ite_eq_left rfl, ite_eq_left hsn, ite_eq_right hne',
          ite_eq_left (rfl : s1.1 = s.1 + 1), hsub, rateTail_eq_cons hsn]
        push_cast; rfl
      · intro t _ ht
        have ht_succ : t.1 ≠ s.1 + 1 := fun h => ht.2 (Fin.ext h)
        rw [ite_eq_left hsn, ite_eq_right ht.1, ite_eq_right ht_succ, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hnil : rateTail n s.1 = [] := by simp [rateTail, show n - s.1 = 0 by omega]
      rw [hnil, birthSurvive]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hts : t = s
      · subst hts; simp [hsn, hnil, birthSurvive]
      · simp [hsn, hts]

private noncomputable def couponRateTail (n : ℕ) (s : ℕ) : List ℝ :=
  (List.range (n - s)).map fun i => ((n - (s + i) : ℕ) : ℝ) / n

private lemma couponRateTail_eq_cons {n s : ℕ} (hs : s < n) :
    couponRateTail n s = (((n - s : ℕ) : ℝ) / n) :: couponRateTail n (s + 1) := by
  unfold couponRateTail
  have hsub : n - s = (n - (s + 1)) + 1 := by omega
  conv_lhs => rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ List.cons (by simp) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_def]
  congr 2; omega

private lemma rateTail_zero_perm_couponRateTail (n : ℕ) :
    (rateTail n 0).Perm (couponRateTail n 0) := by
  unfold rateTail couponRateTail
  simp only [Nat.sub_zero, Nat.zero_add]
  have hrev :
      ((List.range n).map fun i => ((i + 1 : ℕ) : ℝ) / n).reverse =
        (List.range n).map fun i => ((n - i : ℕ) : ℝ) / n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < n := by simpa using h2
      simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range]
      congr 2
      omega
  rw [← hrev]
  exact (List.reverse_perm _).symm

private lemma coupon_miss_card_eq_birthSurvive {n : ℕ} [NeZero n] :
    ∀ (k : ℕ) (A : Finset (Fin n)),
      ((Finset.univ.filter fun f : Fin k → Fin n =>
          ∃ i : Fin n, i ∉ A ∧ ∀ t : Fin k, f t ≠ i).card : ℝ) / (n : ℝ) ^ k =
        birthSurvive (couponRateTail n A.card) k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  intro k
  induction k with
  | zero =>
    intro A
    simp only [pow_zero, div_one]
    by_cases hfull : A.card < n
    · rw [couponRateTail_eq_cons hfull, birthSurvive]
      have hex : ∃ i : Fin n, i ∉ A := by
        by_contra hall
        push Not at hall
        have hA : A = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hA, Finset.card_univ, Fintype.card_fin] at hfull
        omega
      have hall : (Finset.univ.filter fun f : Fin 0 → Fin n =>
          ∃ i : Fin n, i ∉ A ∧ ∀ t : Fin 0, f t ≠ i) = Finset.univ := by
        ext f; simp [hex]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero,
        Nat.cast_one]
    · have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
      have hcard_eq : A.card = n := by omega
      have hA : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hcard_eq)
      have hnil : couponRateTail n A.card = [] := by
        simp [couponRateTail, hcard_eq]
      rw [hnil, birthSurvive]
      have hempty : (Finset.univ.filter fun f : Fin 0 → Fin n =>
          ∃ i : Fin n, i ∉ A ∧ ∀ t : Fin 0, f t ≠ i) = ∅ := by
        ext f; simp [hA]
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  | succ k ih =>
    intro A
    by_cases hfull : A.card < n
    · rw [couponRateTail_eq_cons hfull, birthSurvive]
      let e : (Fin (k + 1) → Fin n) ≃ Fin n × (Fin k → Fin n) :=
        { toFun := fun f => (f 0, fun t => f t.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
          right_inv := fun p => by ext <;> rfl }
      have hcard :
          (Finset.univ.filter fun f : Fin (k + 1) → Fin n =>
            ∃ i : Fin n, i ∉ A ∧ ∀ t : Fin (k + 1), f t ≠ i).card =
          ∑ x : Fin n,
            (Finset.univ.filter fun g : Fin k → Fin n =>
              ∃ i : Fin n, i ∉ insert x A ∧ ∀ t : Fin k, g t ≠ i).card := by
        have hbij :
            (Finset.univ.filter fun f : Fin (k + 1) → Fin n =>
              ∃ i : Fin n, i ∉ A ∧ ∀ t : Fin (k + 1), f t ≠ i).card =
            (Finset.univ.filter fun p : Fin n × (Fin k → Fin n) =>
              ∃ i : Fin n, i ∉ insert p.1 A ∧ ∀ t : Fin k, p.2 t ≠ i).card := by
          refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
            obtain ⟨i, hiA, hfi⟩ := hf
            refine ⟨i, ?_, fun t => hfi t.succ⟩
            simp only [Finset.mem_insert, not_or]
            exact ⟨(hfi 0).symm, hiA⟩
          · intro a _ b _ hab; exact e.injective hab
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            obtain ⟨i, hiA, hpi⟩ := hp
            simp only [Finset.mem_insert, not_or] at hiA
            refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨i, hiA.2, fun t => ?_⟩
            cases t using Fin.cases with
            | zero => exact Ne.symm hiA.1
            | succ t => exact hpi t
        rw [hbij, ← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => (⟨p.1, p.2⟩ : (_ : Fin n) × (Fin k → Fin n))) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_sigma]
          exact ⟨Finset.mem_univ p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hp.2⟩⟩
        · intro a _ b _ hab
          cases a; cases b; simpa using hab
        · intro q hq
          rw [Finset.mem_sigma] at hq
          have hq2 := (Finset.mem_filter.mp hq.2).2
          exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2⟩, rfl⟩
      rw [hcard, Nat.cast_sum, Finset.sum_div]
      have hterm : ∀ x : Fin n,
          ((Finset.univ.filter fun g : Fin k → Fin n =>
              ∃ i : Fin n, i ∉ insert x A ∧ ∀ t : Fin k, g t ≠ i).card : ℝ) / (n : ℝ) ^ (k + 1) =
            (n : ℝ)⁻¹ * birthSurvive (couponRateTail n (insert x A).card) k := by
        intro x
        rw [pow_succ, ← div_div, ih (insert x A), div_eq_inv_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      have hsplit :
          ∑ x : Fin n, birthSurvive (couponRateTail n (insert x A).card) k =
            (A.card : ℝ) * birthSurvive (couponRateTail n A.card) k +
              ((n - A.card : ℕ) : ℝ) * birthSurvive (couponRateTail n (A.card + 1)) k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x ∈ A)]
        have h1 :
            ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ∈ A),
              birthSurvive (couponRateTail n (insert x A).card) k =
            (A.card : ℝ) * birthSurvive (couponRateTail n A.card) k := by
          rw [Finset.filter_univ_mem]
          have hcongr :
              ∑ x ∈ A, birthSurvive (couponRateTail n (insert x A).card) k =
              ∑ _x ∈ A, birthSurvive (couponRateTail n A.card) k := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.insert_eq_of_mem hx]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have h2 :
            ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ∉ A),
              birthSurvive (couponRateTail n (insert x A).card) k =
            ((n - A.card : ℕ) : ℝ) * birthSurvive (couponRateTail n (A.card + 1)) k := by
          have hf : Finset.univ.filter (fun x : Fin n => x ∉ A) = Aᶜ := by
            ext x; simp
          rw [hf]
          have hcongr :
              ∑ x ∈ Aᶜ, birthSurvive (couponRateTail n (insert x A).card) k =
              ∑ _x ∈ Aᶜ, birthSurvive (couponRateTail n (A.card + 1)) k := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx)]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
        rw [h1, h2]
      rw [hsplit, ← couponRateTail_eq_cons hfull]
      have hcast : ((n - A.card : ℕ) : ℝ) = (n : ℝ) - (A.card : ℝ) :=
        Nat.cast_sub (by omega : A.card ≤ n)
      rw [hcast]
      field_simp [hn_pos.ne']
      ring
    · have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
      have hcard_eq : A.card = n := by omega
      have hA : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hcard_eq)
      have hnil : couponRateTail n A.card = [] := by
        simp [couponRateTail, hcard_eq]
      rw [hnil, birthSurvive]
      have hempty : (Finset.univ.filter fun f : Fin (k + 1) → Fin n =>
          ∃ i : Fin n, i ∉ A ∧ ∀ t : Fin (k + 1), f t ≠ i) = ∅ := by
        ext f; simp [hA]
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Exact coupon-collector representation of `strongUniformTail n k`. -/
theorem strongUniformTail_eq_coupon_miss (n : ℕ) [NeZero n] (k : ℕ) :
    strongUniformTail n k =
      ((Finset.univ.filter fun f : Fin k → Fin n =>
          ∃ i : Fin n, ∀ t : Fin k, f t ≠ i).card : ℝ) / (n : ℝ) ^ k := by
  have h1 : strongUniformTail n k = birthSurvive (rateTail n 0) k := by
    rw [strongUniformTail_eq_one_sub]
    exact stageChain_surviveFrom (n := n) k 0
  have h2 := birthSurvive_perm (rateTail_zero_perm_couponRateTail n) k
  have h3 := coupon_miss_card_eq_birthSurvive (n := n) k ∅
  have hfilt :
      (Finset.univ.filter fun f : Fin k → Fin n =>
        ∃ i : Fin n, i ∉ (∅ : Finset (Fin n)) ∧ ∀ t : Fin k, f t ≠ i) =
      Finset.univ.filter fun f : Fin k → Fin n => ∃ i : Fin n, ∀ t : Fin k, f t ≠ i := by
    ext f; simp
  rw [hfilt, Finset.card_empty] at h3
  exact h1.trans (h2.trans h3.symm)

private lemma card_avoid_finset {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin k → Fin n => ∀ i ∈ S, ∀ t : Fin k, f t ≠ i).card =
      (n - S.card) ^ k := by
  have hbi :
      (Finset.univ.filter fun f : Fin k → Fin n => ∀ i ∈ S, ∀ t : Fin k, f t ≠ i).card =
        Fintype.card (Fin k → {x : Fin n // x ∉ S}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f hf t => ⟨f t, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      intro hmem; exact hf (f t) hmem t rfl
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      funext t
      exact congrArg Subtype.val (congrFun hab t)
    · intro g _
      refine ⟨fun t => (g t).1, ?_, by funext t; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi t hEq
      exact (g t).2 (hEq ▸ hi)
  rw [hbi, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]

/-- Union bound: `P(τ > k) ≤ n * (1 - 1 / n) ^ k`. -/
theorem strongUniformTail_le_union_bound (n : ℕ) [NeZero n] (k : ℕ) :
    strongUniformTail n k ≤ (n : ℝ) * (1 - (n : ℝ)⁻¹) ^ k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [strongUniformTail_eq_coupon_miss]
  have hsub : (Finset.univ.filter fun f : Fin k → Fin n => ∃ i : Fin n, ∀ t : Fin k, f t ≠ i) ⊆
      Finset.univ.biUnion fun i : Fin n =>
        Finset.univ.filter fun f : Fin k → Fin n => ∀ t : Fin k, f t ≠ i := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hf ⊢
    exact hf
  have hcard_le :
      (Finset.univ.filter fun f : Fin k → Fin n => ∃ i : Fin n, ∀ t : Fin k, f t ≠ i).card ≤
        n * (n - 1) ^ k := by
    calc
      (Finset.univ.filter fun f : Fin k → Fin n => ∃ i : Fin n, ∀ t : Fin k, f t ≠ i).card
          ≤ (Finset.univ.biUnion fun i : Fin n =>
              Finset.univ.filter fun f : Fin k → Fin n => ∀ t : Fin k, f t ≠ i).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ i : Fin n,
            (Finset.univ.filter fun f : Fin k → Fin n => ∀ t : Fin k, f t ≠ i).card :=
        Finset.card_biUnion_le
      _ = ∑ _i : Fin n, (n - 1) ^ k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simpa using card_avoid_finset k ({i} : Finset (Fin n))
      _ = n * (n - 1) ^ k := by simp
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1 : 1 ≤ n := NeZero.pos n
    simpa using (Nat.cast_sub h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ))
  calc
    ((Finset.univ.filter fun f : Fin k → Fin n =>
        ∃ i : Fin n, ∀ t : Fin k, f t ≠ i).card : ℝ) / (n : ℝ) ^ k
        ≤ ((n * (n - 1) ^ k : ℕ) : ℝ) / (n : ℝ) ^ k := by
      gcongr
    _ = (n : ℝ) * (1 - (n : ℝ)⁻¹) ^ k := by
      rw [Nat.cast_mul, Nat.cast_pow, hcast, mul_div_assoc, ← div_pow]
      congr 2
      field_simp [hn_pos.ne']

/-- Three-term Bonferroni upper bound on `P(τ > k)` for `n ≥ 3`. -/
private lemma strongUniformTail_le_bonferroni3 {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (k : ℕ) :
    strongUniformTail n k ≤
      (n : ℝ) * (1 - 1 / (n : ℝ)) ^ k -
        ((n.choose 2 : ℕ) : ℝ) * (1 - 2 / (n : ℝ)) ^ k +
        ((n.choose 3 : ℕ) : ℝ) * (1 - 3 / (n : ℝ)) ^ k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [strongUniformTail_eq_coupon_miss]
  let miss : (Fin k → Fin n) → Finset (Fin n) := fun f =>
    Finset.univ.filter fun i : Fin n => ∀ t : Fin k, f t ≠ i
  have hpt_nat : ∀ m : ℕ,
      (if 0 < m then (1 : ℝ) else 0) ≤
        (m : ℝ) - ((m.choose 2 : ℕ) : ℝ) + ((m.choose 3 : ℕ) : ℝ) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · norm_num
    · simp only [hmpos, ↓reduceIte]
      have h2 : (2 : ℝ) * ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hnat : 2 * m.choose 2 = m * (m - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
        have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          simpa using (Nat.cast_sub (by omega : 1 ≤ m) : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ))
        have hreal := congrArg (Nat.cast (R := ℝ)) hnat
        simpa [hc1] using hreal
      have h3 : (6 : ℝ) * ((m.choose 3 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
        have hnat : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
          have := Nat.descFactorial_eq_factorial_mul_choose m 3
          simp [Nat.descFactorial_succ, Nat.factorial] at this
          linarith
        rcases le_or_gt 2 m with hm2 | hm2
        · have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            simpa using (Nat.cast_sub (by omega : 1 ≤ m) : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ))
          have hc2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
            simpa using (Nat.cast_sub hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - (2 : ℕ))
          have hreal := congrArg (Nat.cast (R := ℝ)) hnat
          simpa [hc1, hc2] using hreal
        · have hm1 : m = 1 := by omega
          subst hm1; norm_num [Nat.choose]
      have hnonneg : (0 : ℝ) ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
        rcases eq_or_ne m 1 with rfl | h1
        · norm_num
        rcases eq_or_ne m 2 with rfl | h2'
        · norm_num
        have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
        nlinarith
      linarith
  have hsum_le :
      ((Finset.univ.filter fun f : Fin k → Fin n => ∃ i : Fin n, ∀ t : Fin k, f t ≠ i).card : ℝ) ≤
        ∑ f : Fin k → Fin n,
          (((miss f).card : ℝ) - (((miss f).card.choose 2 : ℕ) : ℝ) +
            (((miss f).card.choose 3 : ℕ) : ℝ)) := by
    have hlhs :
        ((Finset.univ.filter fun f : Fin k → Fin n =>
            ∃ i : Fin n, ∀ t : Fin k, f t ≠ i).card : ℝ) =
          ∑ f : Fin k → Fin n, if 0 < (miss f).card then (1 : ℝ) else 0 := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hiff : 0 < (miss f).card ↔ ∃ i : Fin n, ∀ t : Fin k, f t ≠ i := by
        rw [Finset.card_pos]
        simp [miss, Finset.Nonempty]
      simp [hiff]
    rw [hlhs]
    exact Finset.sum_le_sum fun f _ => hpt_nat (miss f).card
  have hsum_pow : ∀ r : ℕ, r ≤ n →
      ∑ f : Fin k → Fin n, (((miss f).card.choose r : ℕ) : ℝ) =
        ((n.choose r : ℕ) : ℝ) * (((n - r : ℕ) : ℝ) ^ k) := by
    intro r hr
    have hnat :
        ∑ f : Fin k → Fin n, (miss f).card.choose r =
          n.choose r * (n - r) ^ k := by
      have hstep : ∀ f : Fin k → Fin n,
          (miss f).card.choose r =
            (Finset.powersetCard r (Finset.univ : Finset (Fin n))).sum fun S =>
              if S ⊆ miss f then 1 else 0 := by
        intro f
        rw [← Finset.card_powersetCard]
        have hsub_eq :
            Finset.powersetCard r (miss f) =
              (Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter
                (fun S => S ⊆ miss f) := by
          ext S
          simp [Finset.mem_powersetCard, and_comm]
        rw [hsub_eq, Finset.card_filter]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      have hinner : ∀ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          ∑ f : Fin k → Fin n, (if S ⊆ miss f then 1 else 0) = (n - r) ^ k := by
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        rw [← Finset.card_filter]
        have heq : (Finset.univ.filter fun f : Fin k → Fin n => S ⊆ miss f) =
            Finset.univ.filter fun f : Fin k → Fin n => ∀ i ∈ S, ∀ t : Fin k, f t ≠ i := by
          ext f
          simp [miss, Finset.subset_iff]
        rw [heq, card_avoid_finset, hS.2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hnat
  have h1 := hsum_pow 1 (by omega)
  have h2 := hsum_pow 2 (by omega)
  have h3 := hsum_pow 3 (by omega)
  simp only [Nat.choose_one_right] at h1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3] at hsum_le
  have hdiv : ∀ r : ℕ, r ≤ n →
      (((n - r : ℕ) : ℝ) ^ k) / (n : ℝ) ^ k = (1 - (r : ℝ) / (n : ℝ)) ^ k := by
    intro r hr
    rw [← div_pow, Nat.cast_sub hr]
    congr 1
    field_simp [hn_pos.ne']
  calc
    ((Finset.univ.filter fun f : Fin k → Fin n =>
        ∃ i : Fin n, ∀ t : Fin k, f t ≠ i).card : ℝ) / (n : ℝ) ^ k
        ≤ ((n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ k -
            ((n.choose 2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ k +
            ((n.choose 3 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) ^ k) / (n : ℝ) ^ k := by
      gcongr
    _ = (n : ℝ) * (1 - 1 / (n : ℝ)) ^ k -
          ((n.choose 2 : ℕ) : ℝ) * (1 - 2 / (n : ℝ)) ^ k +
          ((n.choose 3 : ℕ) : ℝ) * (1 - 3 / (n : ℝ)) ^ k := by
      rw [add_div, sub_div, mul_div_assoc, mul_div_assoc, mul_div_assoc,
        hdiv 1 (by omega), hdiv 2 (by omega), hdiv 3 (by omega)]
      norm_num

/-- Elementary logarithm inequality: `log (1 - x) ≤ -x - x ^ 2 / 2` for `0 ≤ x < 1`, proved via
monotonicity of `t ↦ (1 - t) * exp (t + t^2 / 2)`. -/
private lemma log_one_sub_le_neg_sub_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  rw [Real.log_le_iff_le_exp h1mx]
  let g : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (-(t ^ 2) * Real.exp (t + t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s + s ^ 2 / 2) (1 + t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact (hasDerivAt_id' t).add hsq
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (s + s ^ 2 / 2))
        (Real.exp (t + t ^ 2 / 2) * (1 + t)) t := h2.exp
    convert h1.mul h3 using 1
    ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t =>
        (hderiv t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      have : 0 ≤ t ^ 2 * Real.exp (t + t ^ 2 / 2) := by positivity
      linarith
  have hgx : g x ≤ g 0 := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hgx
  have hneg : -x - x ^ 2 / 2 = -(x + x ^ 2 / 2) := by ring
  rw [hneg, Real.exp_neg]
  have h1 : (1 - x) * Real.exp (x + x ^ 2 / 2) ≤ 1 := hgx
  rw [← le_div_iff₀ (Real.exp_pos _), one_div] at h1
  exact h1

/-- For `k ≥ 2 * n`, the 1-term union bound satisfies `n * (1 - 1/n)^k ≤ n * exp(-(k+1)/n)`. -/
private lemma union_bound_le_exp_of_two_mul_le {n k : ℕ} (hn : 2 ≤ n) (hk : 2 * n ≤ k) :
    (n : ℝ) * (1 - (n : ℝ)⁻¹) ^ k ≤ (n : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1m : 0 < 1 - (n : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]
    right; exact_mod_cast (by omega : 1 < n)
  gcongr
  rw [← Real.exp_log (pow_pos h1m k), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have hlog := log_one_sub_le_neg_sub_sq_div_two (x := (n : ℝ)⁻¹) (by positivity)
    (by rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < n))
  have hk_real : 2 * (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    (k : ℝ) * Real.log (1 - (n : ℝ)⁻¹)
        ≤ (k : ℝ) * (-(n : ℝ)⁻¹ - (n : ℝ)⁻¹ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    _ ≤ -((k + 1 : ℕ) : ℝ) / n := by
      push_cast
      field_simp [hn_pos.ne']
      nlinarith

private lemma le_mul_exp_neg_div_of_pow_le {n k : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (hpow : (b / (n : ℝ)) ^ n * (27182818286 / 10000000000 : ℝ) ^ (k + 1) ≤ 1) :
    b ≤ (n : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he_lt : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp_pow :
      (Real.exp (((k + 1 : ℕ) : ℝ) / n)) ^ n = (Real.exp 1) ^ (k + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    field_simp [hn_pos.ne']
  have hprod_le : ((b / (n : ℝ)) * Real.exp (((k + 1 : ℕ) : ℝ) / n)) ^ n ≤ 1 ^ n := by
    rw [mul_pow, hexp_pow, one_pow]
    calc
      (b / (n : ℝ)) ^ n * Real.exp 1 ^ (k + 1)
          ≤ (b / (n : ℝ)) ^ n * (27182818286 / 10000000000 : ℝ) ^ (k + 1) := by
        gcongr
      _ ≤ 1 := hpow
  have hle1 : (b / (n : ℝ)) * Real.exp (((k + 1 : ℕ) : ℝ) / n) ≤ 1 :=
    le_of_pow_le_pow_left₀ hn.ne' zero_le_one hprod_le
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left hle1 hn_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne', mul_one] at this
  exact this

private lemma le_mul_log_of_exp_pow_le {n m : ℕ}
    (hpow : (27182818286 / 10000000000 : ℝ) ^ m ≤ (n : ℝ) ^ n) :
    (m : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have he_lt : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have h1 : Real.exp (m : ℝ) ≤ (n : ℝ) ^ n := by
    calc
      Real.exp (m : ℝ) = Real.exp ((m : ℝ) * 1) := by rw [mul_one]
      _ = (Real.exp 1) ^ m := Real.exp_nat_mul 1 m
      _ ≤ (27182818286 / 10000000000 : ℝ) ^ m := by gcongr
      _ ≤ (n : ℝ) ^ n := hpow
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp, Real.log_pow] at h2
  exact h2

/-- **Theorem 1 (Aldous--Diaconis, part 3; `thm:aldous`, `main.tex:319`)**:
For all $n \ge 1$ and $c > 0$, the mixing time of the top-to-random shuffle on $S_n$ satisfies
$t_{\mathrm{mix}}(e^{-c}) \le \lfloor n \ln n + c n \rfloor \le n \ln n + c n$. -/
theorem aldous_diaconis_mixing_time_le (n : ℕ) [NeZero n] {c : ℝ} (hc : 0 < c) :
    (topToRandomChain n).mixingTime (PMF.uniformOfFintype (Equiv.Perm (Fin n))) (Real.exp (-c)) ≤
      (⌊(n : ℝ) * Real.log n + c * n⌋₊ : ℕ∞) := by
  set k : ℕ := ⌊(n : ℝ) * Real.log n + c * n⌋₊
  refine MarkovChain.mixingTime_le_of_distToStationary_le ?_
  rw [topToRandomChain_eq_groupWalk, groupWalk_distToStationary_eq]
  rcases eq_or_ne n 1 with rfl | hn1
  · have h0 : convPow (topToRandomPMF 1) k = PMF.uniformOfFintype (Equiv.Perm (Fin 1)) := by
      ext π
      have huniq : ∀ σ : Equiv.Perm (Fin 1), σ = π := fun σ => Subsingleton.elim σ π
      have h1 : (convPow (topToRandomPMF 1) k) π = 1 := by
        have hsum := (convPow (topToRandomPMF 1) k).tsum_coe
        rw [tsum_fintype, Fintype.sum_eq_single π (fun σ hne => (hne (huniq σ)).elim)] at hsum
        exact hsum
      have h2 : (PMF.uniformOfFintype (Equiv.Perm (Fin 1))) π = 1 := by
        simp [PMF.uniformOfFintype_apply]
      rw [h1, h2]
    rw [h0, dist_self]
    exact (Real.exp_pos _).le
  rcases eq_or_ne n 2 with rfl | hn2
  · have hk1 : 1 ≤ k := by
      have hlog : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) :=
        le_mul_log_of_exp_pow_le (n := 2) (m := 1) (by norm_num)
      exact Nat.le_floor (by push_cast at hlog ⊢; linarith)
    have hstep1 : convPow (topToRandomPMF 2) 1 = PMF.uniformOfFintype (Equiv.Perm (Fin 2)) := by
      rw [convPow_one]
      ext π
      have hsurj : Function.Surjective (topToRandomStep 2) := by
        have hcard : Fintype.card (Fin 2) = Fintype.card (Equiv.Perm (Fin 2)) := by decide
        exact (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨topToRandomStep_injective 2, hcard⟩ |>.2
      obtain ⟨j, rfl⟩ := hsurj π
      rw [topToRandomPMF_apply_step, PMF.uniformOfFintype_apply]
      have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
      rw [hcard]
    have hstat := groupWalk_isStationary_uniform (topToRandomPMF 2)
    have hanti := hstat.antitone_distToStationary hk1
    rw [groupWalk_distToStationary_eq, groupWalk_distToStationary_eq, hstep1, dist_self] at hanti
    exact hanti.trans (Real.exp_pos _).le
  have hn3 : 3 ≤ n := by have := NeZero.pos n; omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hexp_gt : (n : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) / n) ≤ Real.exp (-c) := by
    have hlt : (n : ℝ) * Real.log n + c * n < ((k + 1 : ℕ) : ℝ) := by
      simpa [k] using Nat.lt_floor_add_one ((n : ℝ) * Real.log n + c * n)
    have hlog_eq : (n : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) / n) =
        Real.exp (Real.log n - ((k + 1 : ℕ) : ℝ) / n) := by
      rw [Real.exp_sub, Real.exp_log hn_pos, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    rw [hlog_eq]
    apply Real.exp_le_exp.mpr
    have hdiv : Real.log n + c < ((k + 1 : ℕ) : ℝ) / n := by
      rw [lt_div_iff₀ hn_pos]; linarith
    linarith
  refine (aldous_diaconis_tv_le_tail n k).trans (le_trans ?_ hexp_gt)
  by_cases hk2n : 2 * n ≤ k
  · exact (strongUniformTail_le_union_bound n k).trans
      (union_bound_le_exp_of_two_mul_le (by omega) hk2n)
  · have hn_lt8 : n < 8 := by
      by_contra hge
      push Not at hge
      have hlog8 : ((16 : ℕ) : ℝ) ≤ ((8 : ℕ) : ℝ) * Real.log ((8 : ℕ) : ℝ) :=
        le_mul_log_of_exp_pow_le (n := 8) (m := 16) (by norm_num)
      have hlog_ge : (2 : ℝ) ≤ Real.log (n : ℝ) := by
        have h1 : (2 : ℝ) ≤ Real.log 8 := by push_cast at hlog8; linarith
        exact h1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hge))
      have hk_ge : 2 * n ≤ k :=
        Nat.le_floor (by push_cast; nlinarith)
      exact hk2n hk_ge
    refine (strongUniformTail_le_bonferroni3 hn3 k).trans ?_
    have hlow : ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) * Real.log n → m ≤ k := fun m hm =>
      Nat.le_floor (by linarith [mul_pos hc hn_pos])
    interval_cases n
    · have hk3 : 3 ≤ k := hlow 3 (le_mul_log_of_exp_pow_le (n := 3) (m := 3) (by norm_num))
      have hklt : k < 6 := by omega
      interval_cases k <;>
        exact le_mul_exp_neg_div_of_pow_le (by omega) (by norm_num [Nat.choose])
          (by norm_num [Nat.choose])
    · have hk5 : 5 ≤ k := hlow 5 (le_mul_log_of_exp_pow_le (n := 4) (m := 5) (by norm_num))
      have hklt : k < 8 := by omega
      interval_cases k <;>
        exact le_mul_exp_neg_div_of_pow_le (by omega) (by norm_num [Nat.choose])
          (by norm_num [Nat.choose])
    · have hk8 : 8 ≤ k := hlow 8 (le_mul_log_of_exp_pow_le (n := 5) (m := 8) (by norm_num))
      have hklt : k < 10 := by omega
      interval_cases k <;>
        exact le_mul_exp_neg_div_of_pow_le (by omega) (by norm_num [Nat.choose])
          (by norm_num [Nat.choose])
    · have hk10 : 10 ≤ k := hlow 10 (le_mul_log_of_exp_pow_le (n := 6) (m := 10) (by norm_num))
      have hklt : k < 12 := by omega
      interval_cases k <;>
        exact le_mul_exp_neg_div_of_pow_le (by omega) (by norm_num [Nat.choose])
          (by norm_num [Nat.choose])
    · have hk13 : 13 ≤ k := hlow 13 (le_mul_log_of_exp_pow_le (n := 7) (m := 13) (by norm_num))
      have hklt : k < 14 := by omega
      interval_cases k
      exact le_mul_exp_neg_div_of_pow_le (by omega) (by norm_num [Nat.choose])
        (by norm_num [Nat.choose])

/-- Real-valued corollary matching `t_mix(e^{-c}) ≤ n ln n + c n` (`main.tex:319`). -/
theorem aldous_diaconis_mixing_time_toReal_le (n : ℕ) [NeZero n] {c : ℝ} (hc : 0 < c) :
    ((topToRandomChain n).mixingTime (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
      (Real.exp (-c))).toNat ≤ (n : ℝ) * Real.log n + c * n := by
  have hle := aldous_diaconis_mixing_time_le n hc
  have hnat :
      ((topToRandomChain n).mixingTime (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
        (Real.exp (-c))).toNat ≤ ⌊(n : ℝ) * Real.log n + c * n⌋₊ :=
    ENat.toNat_le_of_le_natCast hle
  have hnonneg : 0 ≤ (n : ℝ) * Real.log n + c * n := by
    have h1 : 1 ≤ n := NeZero.pos n
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
    positivity
  exact le_trans (by exact_mod_cast hnat) (Nat.floor_le hnonneg)

end Papers.arxiv_2606_13034
