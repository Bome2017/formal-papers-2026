module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenlu Wang, "Refined sum formulas for
   finite multiple zeta values of level two", arXiv:2609.23562,
   https://arxiv.org/abs/2609.23562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23562.Defs
public import PaperLib.NumberTheory.MultipleZeta.FiniteLevelTwo
import PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra
import PaperLib.NumberTheory.MultipleZeta.LevelTwoBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positional Parity-Restricted Sum Formula for Level-Two Finite Multiple Zeta Values

This module proves the explicit positional parity-restricted sum formula for level-two finite
multiple zeta values in $\mathcal{A}$: for $r \ge 1$, odd $k \ge 2r - 1$, and $1 \le i \le r$,
$P_{k, r}^{(i)} = C_{k, r, i}\, \zeta_{\mathcal{A}}^{(2)}(k)$, where $s_i = \min(i, r - i)$ and
$C_{k, r, i} = \frac{(-1)^{r-1}}{4^{r-1}} \binom{k - r}{r - 1} \binom{r - 1}{i - 1}
\prod_{j=0}^{s_i - 1} \frac{k - 2j}{k - 2r + 2 + 2j}$.
All results in this module are proved under standard Lean axioms.

## Main declarations
- `paritySum_even_mul_sum_eq_zero`, `paritySum_pos_rec`, `paritySum_downward`: zero-product sum,
  three-term positional parity recurrence, and downward depth recurrence for $P_{k, r}^{(i)}$.
- `parityIndexSet_max_depth`, `paritySum_max_depth_eq_block`, `paritySum_max_depth_explicit`,
  `paritySum_max_depth`: singleton characterization and block evaluation at $R = (k + 1) / 2$.
- `parityCoeffRec_eq_parityCoeffClosed`, `paritySum_eq_rec`, `paritySum_eq_closed`,
  `sum_parityIndexSet_eq_closed`: closed product formula for $C_{k, r, i}$ and main sum formula.
- `paritySum_last_odd`, `paritySum_example_five_two`, `paritySum_example_seven_three`,
  `paritySum_nonvacuous_seven_three_two`: boundary case, examples, and non-vacuity check.

## Source correspondence
Corresponds to `Sum_FMZVLevTwo.tex` (`arXiv:2609.23562`):
Section 1 and Section
`\label{sec:parity-sum}` (`\label{lem:posrec}`, Corollary 2.3, and the examples at $(k, r) = (5,
2)$ and $(7, 3)$).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2609_23562
open MultipleZeta

/-! ### 1. Harmonic Stuffle Expansion and Positional Parity Recurrence -/

/-- Vanishing of $\sum_{l=1}^{(k - 2r + 3)/2} \zeta_{\mathcal{A}}^{(2)}(2l)\,
P_{k - 2l, r - 1}^{(i)} = 0$ in $\mathcal{A}$ from the vanishing of even depth-one values. -/
theorem paritySum_even_mul_sum_eq_zero (k r i : ℕ) :
    ∑ l ∈ Finset.Icc 1 ((k - 2 * r + 3) / 2),
      finiteMultipleZetaLevelTwo ![2 * l] * paritySum (k - 2 * l) (r - 1) i = 0 :=
  Finset.sum_eq_zero fun _ hl ↦ by
    rw [finiteMultipleZetaLevelTwo_two_mul (Finset.mem_Icc.mp hl).1, zero_mul]

private lemma finiteMultipleZetaLevelTwo_congr {r₁ r₂ : ℕ} (hr : r₁ = r₂) (k₁ : Fin r₁ → ℕ)
    (k₂ : Fin r₂ → ℕ) (hk : ∀ j : Fin r₁, k₁ j = k₂ (j.cast hr)) :
    finiteMultipleZetaLevelTwo k₁ = finiteMultipleZetaLevelTwo k₂ := by
  subst hr; congr 1; ext j; exact hk j
private lemma finiteMultipleZetaLevelTwoList_ofFn {m : ℕ} (v : Fin m → ℕ) :
    finiteMultipleZetaLevelTwoList (List.ofFn v) = finiteMultipleZetaLevelTwo v := by
  rw [finiteMultipleZetaLevelTwoList_def]
  exact finiteMultipleZetaLevelTwo_congr List.length_ofFn (List.ofFn v).get v fun _ ↦ by
    simp only [List.get_eq_getElem, List.getElem_ofFn]; rfl
private def mkPNat (n : ℕ) (hn : 1 ≤ n) : ℕ+ := ⟨n, hn⟩
@[simp] private lemma mkPNat_val (n : ℕ) (hn : 1 ≤ n) : (mkPNat n hn).val = n := rfl
private def tupleToPosList : {m : ℕ} → (v : Fin m → ℕ) → (∀ j : Fin m, 1 ≤ v j) → List ℕ+
  | 0, _, _ => []
  | _ + 1, v, hv => mkPNat (v 0) (hv 0) :: tupleToPosList (fun j ↦ v j.succ) (fun j ↦ hv j.succ)
private lemma tupleToPosList_zero (v : Fin 0 → ℕ) (hv : ∀ j : Fin 0, 1 ≤ v j) :
    tupleToPosList v hv = [] := rfl
private lemma tupleToPosList_succ {m : ℕ} (v : Fin (m + 1) → ℕ)
    (hv : ∀ j : Fin (m + 1), 1 ≤ v j) : tupleToPosList v hv =
      mkPNat (v 0) (hv 0) :: tupleToPosList (fun j ↦ v j.succ) (fun j ↦ hv j.succ) := rfl
private lemma map_val_tupleToPosList {m : ℕ} (v : Fin m → ℕ) (hv : ∀ j : Fin m, 1 ≤ v j) :
    (tupleToPosList v hv).map PNat.val = List.ofFn v := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [tupleToPosList_succ, List.map_cons, mkPNat_val, ih, List.ofFn_succ]
private lemma ofFn_insertNth_zero {m : ℕ} (a : ℕ) (v : Fin m → ℕ) :
    List.ofFn ((0 : Fin (m + 1)).insertNth a v) = a :: List.ofFn v := by
  (conv_lhs => rw [List.ofFn_succ]); simp
private lemma ofFn_insertNth_succ {m : ℕ} (p : Fin (m + 1)) (a : ℕ) (v : Fin (m + 1) → ℕ) :
    List.ofFn (p.succ.insertNth a v) = v 0 :: List.ofFn (p.insertNth a (fun j ↦ v j.succ)) := by
  conv_lhs => rw [List.ofFn_succ]
  have h0 : (0 : Fin (m + 2)) = p.succ.succAbove 0 := Fin.ext (by simp [Fin.succAbove])
  refine congrArg₂ List.cons (by rw [h0, Fin.insertNth_apply_succAbove])
    (congr_arg List.ofFn (funext fun j ↦ Fin.succAboveCases p (by simp) (fun k ↦ ?_) j))
  have hk : (p.succAbove k).succ = p.succ.succAbove k.succ :=
    Fin.ext (by by_cases h : k.castSucc < p <;> simp [Fin.succAbove, h, Fin.succ_lt_succ_iff])
  rw [hk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
private lemma ofFn_update_zero {m : ℕ} (v : Fin (m + 1) → ℕ) (y : ℕ) :
    List.ofFn (Function.update v 0 y) = y :: List.ofFn (fun j ↦ v j.succ) := by
  (conv_lhs => rw [List.ofFn_succ])
  exact congrArg₂ List.cons (by simp) (congr_arg List.ofFn (funext fun _ ↦ by simp))
private lemma ofFn_update_succ {m : ℕ} (v : Fin (m + 1) → ℕ) (q : Fin m) (y : ℕ) :
    List.ofFn (Function.update v q.succ y) =
      v 0 :: List.ofFn (Function.update (fun j ↦ v j.succ) q y) := by
  (conv_lhs => rw [List.ofFn_succ])
  exact congrArg₂ List.cons (Function.update_of_ne (Fin.succ_ne_zero q).symm _ _)
    (congr_arg List.ofFn (funext fun j ↦ by by_cases h : j = q <;> simp [h]))
private lemma sum_indexStuffle_singleton {M : Type*} [AddCommMonoid M] (g : List ℕ → M) (a : ℕ+)
    {m : ℕ} (v : Fin m → ℕ) (hv : ∀ j : Fin m, 1 ≤ v j) :
    ((indexStuffle [a] (tupleToPosList v hv)).map fun w ↦ g (w.map PNat.val)).sum =
      (∑ p : Fin (m + 1), g (List.ofFn (p.insertNth a.val v))) +
        ∑ q : Fin m, g (List.ofFn (Function.update v q (a.val + v q))) := by
  induction m generalizing g with
  | zero => rw [tupleToPosList_zero]; simp
  | succ m ih =>
    rw [tupleToPosList_succ, indexStuffle_cons_cons]
    simp only [indexStuffle_nil_left, List.map_append, List.map_cons, List.map_nil, List.map_map,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, PNat.add_coe, mkPNat_val,
      Function.comp_def, map_val_tupleToPosList]
    have hrec := ih (fun L ↦ g (v 0 :: L)) (fun j ↦ v j.succ) (fun j ↦ hv j.succ)
    rw [Fin.sum_univ_succ (f := fun p : Fin (m + 2) ↦ g (List.ofFn (p.insertNth a.val v))),
      Fin.sum_univ_succ (f := fun q : Fin (m + 1) ↦
        g (List.ofFn (Function.update v q (a.val + v q)))),
      ofFn_insertNth_zero, ofFn_update_zero]
    (conv_rhs => rw [List.ofFn_succ])
    simp only [ofFn_insertNth_succ, ofFn_update_succ] at hrec ⊢; rw [hrec]; abel
private lemma finiteMultipleZetaLevelTwo_singleton_mul {m a : ℕ} (ha : 1 ≤ a) {v : Fin m → ℕ}
    (hv : ∀ j : Fin m, 1 ≤ v j) :
    finiteMultipleZetaLevelTwo ![a] * finiteMultipleZetaLevelTwo v =
      (∑ p : Fin (m + 1), finiteMultipleZetaLevelTwo (p.insertNth a v)) +
        ∑ q : Fin m, finiteMultipleZetaLevelTwo (Function.update v q (a + v q)) := by
  let a' : ℕ+ := ⟨a, ha⟩
  have hst := finiteMultipleZetaLevelTwo_singleton_mul_list a' (tupleToPosList v hv)
  rw [map_val_tupleToPosList, finiteMultipleZetaLevelTwoList_ofFn] at hst
  rw [show a = a'.val from rfl, hst,
    sum_indexStuffle_singleton finiteMultipleZetaLevelTwoList a' v hv]
  simp only [finiteMultipleZetaLevelTwoList_ofFn]
private lemma succAbove_val_eq_iff {m i : ℕ} (p : Fin (m + 1)) (j : Fin m) :
    (p.succAbove j).1 + 1 = (if p.1 < i then i + 1 else i) ↔ j.1 + 1 = i := by
  by_cases hj : j.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p j hj, Fin.val_castSucc]
    have : j.1 < p.1 := hj; split_ifs <;> omega
  · rw [Fin.succAbove_of_le_castSucc p j (not_lt.mp hj), Fin.val_succ]
    have : p.1 ≤ j.1 := not_lt.mp hj; split_ifs <;> omega
private lemma sum_insertion_at_pos {k m i : ℕ} (hk : Odd k) (hm1 : 1 ≤ m)
    (hmk : m + 1 ≤ (k + 1) / 2) (hi1 : 1 ≤ i) (him : i ≤ m) (p : Fin (m + 1)) :
    (∑ l ∈ Finset.Icc 1 ((k - 2 * (m + 1) + 3) / 2),
      ∑ v ∈ parityIndexSet (k - 2 * l) m i,
        finiteMultipleZetaLevelTwo (p.insertNth (2 * l) v)) =
      paritySum k (m + 1) (if p.1 < i then i + 1 else i) := by
  set M := (k - 2 * (m + 1) + 3) / 2; set i' := if p.1 < i then i + 1 else i
  have hp_ne : p.1 + 1 ≠ i' := by dsimp [i']; split_ifs <;> omega
  rw [Finset.sum_sigma', paritySum_def]
  refine Finset.sum_nbij' (fun s ↦ p.insertNth (2 * s.1) s.2)
    (fun w ↦ ⟨w p / 2, fun j ↦ w (p.succAbove j)⟩) (fun s hs ↦ ?_) (fun w hw ↦ ?_)
    (fun _ _ ↦ Sigma.ext (by simp) (heq_of_eq (by ext; simp))) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_sigma.mp hs with ⟨hl, hv⟩; rcases Finset.mem_Icc.mp hl with ⟨hl1, hlM⟩
    rcases mem_parityIndexSet_iff.mp hv with ⟨hv_ge, hv_sum, hv_par⟩
    have h2l_le : 2 * s.1 ≤ k := by rcases hk with ⟨c, rfl⟩; omega
    rw [mem_parityIndexSet_iff]
    refine ⟨Fin.succAboveCases p (by simp; omega) fun j ↦ by simpa using hv_ge j, ?_, ?_⟩
    · rw [Fin.sum_univ_succAbove _ p, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove, hv_sum]; omega
    · refine Fin.succAboveCases p (by simp [hp_ne]) fun j ↦ ?_
      dsimp only [i']
      simpa only [Fin.insertNth_apply_succAbove, succAbove_val_eq_iff p j] using hv_par j
  · rcases mem_parityIndexSet_iff.mp hw with ⟨hw_ge, hw_sum, hw_par⟩
    rcases (by simpa [hp_ne] using hw_par p : Even (w p)) with ⟨l, hl_eq⟩
    have hl1 : 1 ≤ w p / 2 := by have := hw_ge p; omega
    have hw_split : w p + ∑ j : Fin m, w (p.succAbove j) = k := by
      rw [← Fin.sum_univ_succAbove w p, hw_sum]
    have hv_mem :
        (fun j : Fin m ↦ w (p.succAbove j)) ∈ parityIndexSet (k - 2 * (w p / 2)) m i := by
      rw [mem_parityIndexSet_iff]
      refine ⟨fun j ↦ hw_ge (p.succAbove j), by omega, fun j ↦ ?_⟩
      have hj := hw_par (p.succAbove j); dsimp only [i'] at hj
      simpa only [succAbove_val_eq_iff p j] using hj
    have hk_rest : 2 * m - 1 ≤ k - 2 * (w p / 2) := by
      by_contra hlt
      exact Finset.notMem_empty _
        (parityIndexSet_eq_empty_of_lt hi1 him (Nat.lt_of_not_ge hlt) ▸ hv_mem)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, by dsimp [M]; omega⟩, hv_mem⟩
  · rcases mem_parityIndexSet_iff.mp hw with ⟨_, _, hw_par⟩
    rcases (by simpa [hp_ne] using hw_par p : Even (w p)) with ⟨l, hl_eq⟩
    ext q; exact Fin.succAboveCases p (by simp; omega) (fun _ ↦ by simp) q
private lemma sum_insertion_all {k m i : ℕ} (hk : Odd k) (hm1 : 1 ≤ m)
    (hmk : m + 1 ≤ (k + 1) / 2) (hi1 : 1 ≤ i) (him : i ≤ m) :
    (∑ l ∈ Finset.Icc 1 ((k - 2 * (m + 1) + 3) / 2),
      ∑ v ∈ parityIndexSet (k - 2 * l) m i,
        ∑ p : Fin (m + 1), finiteMultipleZetaLevelTwo (p.insertNth (2 * l) v)) =
      ((m + 1 - i : ℕ) : KanekoZagierRing) * paritySum k (m + 1) i +
        (i : KanekoZagierRing) * paritySum k (m + 1) (i + 1) := by
  trans ∑ p : Fin (m + 1), ∑ l ∈ Finset.Icc 1 ((k - 2 * (m + 1) + 3) / 2),
      ∑ v ∈ parityIndexSet (k - 2 * l) m i, finiteMultipleZetaLevelTwo (p.insertNth (2 * l) v)
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · simp_rw [sum_insertion_at_pos hk hm1 hmk hi1 him]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (m + 1) ↦ p.1 < i)]
    have hcard_lt : (Finset.univ.filter (fun p : Fin (m + 1) ↦ p.1 < i)).card = i := by
      trans (Finset.range i).card
      · refine Finset.card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩
      · exact Finset.card_range i
    have htot := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (m + 1)))) (p := fun p ↦ p.1 < i) (f := fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin, hcard_lt] at htot
    have hc1 : ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) ↦ p.1 < i),
        paritySum k (m + 1) (if p.1 < i then i + 1 else i) =
        ∑ _p ∈ Finset.univ.filter (fun p : Fin (m + 1) ↦ p.1 < i), paritySum k (m + 1) (i + 1) :=
      Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
    have hc2 : ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) ↦ ¬p.1 < i),
        paritySum k (m + 1) (if p.1 < i then i + 1 else i) =
        ∑ _p ∈ Finset.univ.filter (fun p : Fin (m + 1) ↦ ¬p.1 < i), paritySum k (m + 1) i :=
      Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
    rw [hc1, hc2, Finset.sum_const, Finset.sum_const, hcard_lt,
      show (Finset.univ.filter (fun p : Fin (m + 1) ↦ ¬p.1 < i)).card = m + 1 - i by omega,
      nsmul_eq_mul, nsmul_eq_mul, add_comm]
private lemma sum_update_nat {m : ℕ} (v : Fin m → ℕ) (q : Fin m) (x : ℕ) :
    (∑ j : Fin m, Function.update v q x j) + v q = (∑ j : Fin m, v j) + x := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update v q x) (Finset.mem_univ q)
  have h2 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ q)
  have he : ∑ j ∈ Finset.univ.erase q, Function.update v q x j = ∑ j ∈ Finset.univ.erase q, v j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [Function.update_self, he] at h1; omega
private lemma update_mem_parityIndexSet {k₁ k₂ m i : ℕ} {v : Fin m → ℕ}
    (hv : v ∈ parityIndexSet k₁ m i) (q : Fin m) (y : ℕ) (hy1 : 1 ≤ y)
    (hsum : k₁ + y = k₂ + v q) (hmod : y % 2 = v q % 2) :
    Function.update v q y ∈ parityIndexSet k₂ m i := by
  rcases mem_parityIndexSet_iff.mp hv with ⟨hv_ge, hv_sum, hv_par⟩
  have hupd := sum_update_nat v q y; rw [mem_parityIndexSet_iff]
  refine ⟨fun j ↦ by by_cases hj : j = q <;> simp [hj, hy1, hv_ge j], by omega, fun j ↦ ?_⟩
  by_cases hj : j = q
  · subst hj; rw [Function.update_self]; have hqj := hv_par j; split_ifs at hqj ⊢
    · rw [Nat.odd_iff] at hqj ⊢; omega
    · rw [Nat.even_iff] at hqj ⊢; omega
  · simp [hj, hv_par j]
private lemma sum_merge_at_pos {k m i : ℕ} (hk : Odd k) (hm1 : 1 ≤ m)
    (hmk : m + 1 ≤ (k + 1) / 2) (hi1 : 1 ≤ i) (him : i ≤ m) (q : Fin m) :
    (∑ l ∈ Finset.Icc 1 ((k - 2 * (m + 1) + 3) / 2),
      ∑ v ∈ parityIndexSet (k - 2 * l) m i,
        finiteMultipleZetaLevelTwo (Function.update v q (2 * l + v q))) =
      ∑ w ∈ parityIndexSet k m i,
        (((w q - 1) / 2 : ℕ) : KanekoZagierRing) * finiteMultipleZetaLevelTwo w := by
  set M := (k - 2 * (m + 1) + 3) / 2
  have hbij :
      (∑ s ∈ (Finset.Icc 1 M).sigma (fun l ↦ parityIndexSet (k - 2 * l) m i),
        finiteMultipleZetaLevelTwo (Function.update s.2 q (2 * s.1 + s.2 q))) =
        ∑ t ∈ (parityIndexSet k m i).sigma (fun w ↦ Finset.Icc 1 ((w q - 1) / 2)),
          finiteMultipleZetaLevelTwo t.1 := by
    refine Finset.sum_nbij' (fun s ↦ ⟨Function.update s.2 q (2 * s.1 + s.2 q), s.1⟩)
      (fun t ↦ ⟨t.2, Function.update t.1 q (t.1 q - 2 * t.2)⟩) (fun s hs ↦ ?_) (fun t ht ↦ ?_)
      (fun _ _ ↦ Sigma.ext rfl (heq_of_eq (funext fun j ↦ by by_cases h : j = q <;> simp [h])))
      (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · rcases Finset.mem_sigma.mp hs with ⟨hl, hv⟩; rcases Finset.mem_Icc.mp hl with ⟨hl1, hlM⟩
      rcases mem_parityIndexSet_iff.mp hv with ⟨hv_ge, _, hv_par⟩
      have h2l_le : 2 * s.1 ≤ k := by rcases hk with ⟨c, rfl⟩; omega
      have hqg := hv_ge q; have hqp := hv_par q
      refine Finset.mem_sigma.mpr ⟨update_mem_parityIndexSet hv q (2 * s.1 + s.2 q)
        (by omega) (by omega) (by omega), Finset.mem_Icc.mpr ⟨hl1, ?_⟩⟩
      dsimp only; rw [Function.update_self]
      by_cases hqi : q.1 + 1 = i
      · rcases (by simpa [hqi] using hqp : Odd (s.2 q)) with ⟨c, hc⟩; omega
      · rcases (by simpa [hqi] using hqp : Even (s.2 q)) with ⟨c, hc⟩; omega
    · rcases Finset.mem_sigma.mp ht with ⟨hw, hl⟩; rcases Finset.mem_Icc.mp hl with ⟨hl1, hl_le⟩
      rcases mem_parityIndexSet_iff.mp hw with ⟨hw_ge, hw_sum, _⟩
      have hqg := hw_ge q
      have h2l_le : 2 * t.2 ≤ k := by
        have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q) (f := t.1)
        omega
      have hv_mem := update_mem_parityIndexSet (k₂ := k - 2 * t.2) hw q (t.1 q - 2 * t.2)
        (by omega) (by omega) (by omega)
      have hk_rest : 2 * m - 1 ≤ k - 2 * t.2 := by
        by_contra hlt
        exact Finset.notMem_empty _
          (parityIndexSet_eq_empty_of_lt hi1 him (Nat.lt_of_not_ge hlt) ▸ hv_mem)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, by dsimp [M]; omega⟩, hv_mem⟩
    · rcases Finset.mem_sigma.mp ht with ⟨hw, hl⟩
      have hq_ge : 2 * t.2 ≤ t.1 q := by
        have := (mem_parityIndexSet_iff.mp hw).1 q; have := (Finset.mem_Icc.mp hl).2; omega
      refine Sigma.ext (funext fun j ↦ ?_) HEq.rfl
      by_cases hjq : j = q
      · subst hjq; simp; omega
      · simp [hjq]
  rw [Finset.sum_sigma', hbij, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    dsimp only; rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
private lemma sum_pred_div_two_of_mem_parityIndexSet {k m i : ℕ} (hm1 : 1 ≤ m)
    (hmk : 2 * m + 1 ≤ k) (hi1 : 1 ≤ i) (him : i ≤ m) {w : Fin m → ℕ}
    (hw : w ∈ parityIndexSet k m i) :
    ∑ q : Fin m, (w q - 1) / 2 = (k - 2 * (m + 1) + 3) / 2 := by
  rcases mem_parityIndexSet_iff.mp hw with ⟨hw_ge, hw_sum, hw_par⟩
  let q₀ : Fin m := ⟨i - 1, by omega⟩
  have hq0_odd : Odd (w q₀) := by simpa [show q₀.1 + 1 = i by dsimp [q₀]; omega] using hw_par q₀
  have hrest_two : ∀ q ∈ Finset.univ.erase q₀, 2 * ((w q - 1) / 2) + 2 = w q := fun q hq ↦ by
    have hne : q.1 + 1 ≠ i := fun heq ↦
      (Finset.mem_erase.mp hq).1 (Fin.ext (by dsimp [q₀]; omega))
    rcases (by simpa [hne] using hw_par q : Even (w q)) with ⟨c, hc⟩
    have := hw_ge q; omega
  have hq0_two : 2 * ((w q₀ - 1) / 2) + 1 = w q₀ := by rcases hq0_odd with ⟨c, hc⟩; omega
  have hsum_two : 2 * (∑ q : Fin m, (w q - 1) / 2) + (2 * m - 1) = k := by
    have hmul := Finset.mul_sum Finset.univ (fun q : Fin m ↦ (w q - 1) / 2) 2
    have hsplit := Finset.add_sum_erase Finset.univ (fun q : Fin m ↦ 2 * ((w q - 1) / 2))
      (Finset.mem_univ q₀)
    have hw_split := Finset.add_sum_erase Finset.univ w (Finset.mem_univ q₀)
    rw [hw_sum] at hw_split
    have herase : (∑ q ∈ Finset.univ.erase q₀, 2 * ((w q - 1) / 2)) + 2 * (m - 1) =
        ∑ q ∈ Finset.univ.erase q₀, w q := by
      rw [show 2 * (m - 1) = ∑ _q ∈ Finset.univ.erase q₀, 2 by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_fin,
          smul_eq_mul, mul_comm], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hrest_two
    linarith [show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
  omega

/-- Three-term positional parity recurrence in $\mathcal{A}$: for odd $k$, $2 \le r \le
(k + 1) / 2$, and $1 \le i \le r - 1$,
$$(r - i)\, P_{k, r}^{(i)} + i\, P_{k, r}^{(i + 1)} +
  \frac{k - 2r + 3}{2}\, P_{k, r - 1}^{(i)} = 0.$$ -/
theorem paritySum_pos_rec {k r i : ℕ} (hk : Odd k) (hr2 : 2 ≤ r) (hrk : r ≤ (k + 1) / 2)
    (hi1 : 1 ≤ i) (hir : i ≤ r - 1) :
    ((r - i : ℕ) : KanekoZagierRing) * paritySum k r i +
      (i : KanekoZagierRing) * paritySum k r (i + 1) +
      algebraMap ℚ KanekoZagierRing (((k : ℚ) - 2 * (r : ℚ) + 3) / 2) *
        paritySum k (r - 1) i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have him : i ≤ m := by omega
  have hmk_odd : 2 * m + 1 ≤ k := by rcases hk with ⟨c, rfl⟩; omega
  have hzero := paritySum_even_mul_sum_eq_zero k (m + 1) i
  simp only [Nat.add_sub_cancel] at hzero ⊢
  have hexp : ∀ l ∈ Finset.Icc 1 ((k - 2 * (m + 1) + 3) / 2),
      finiteMultipleZetaLevelTwo ![2 * l] * paritySum (k - 2 * l) m i =
        (∑ v ∈ parityIndexSet (k - 2 * l) m i,
          ∑ p : Fin (m + 1), finiteMultipleZetaLevelTwo (p.insertNth (2 * l) v)) +
        ∑ v ∈ parityIndexSet (k - 2 * l) m i,
          ∑ q : Fin m, finiteMultipleZetaLevelTwo (Function.update v q (2 * l + v q)) :=
    fun l hl ↦ by
      rw [paritySum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ finiteMultipleZetaLevelTwo_singleton_mul
        (by have := (Finset.mem_Icc.mp hl).1; omega) (mem_parityIndexSet_iff.mp hv).1
  have hmerge :
      (∑ l ∈ Finset.Icc 1 ((k - 2 * (m + 1) + 3) / 2), ∑ v ∈ parityIndexSet (k - 2 * l) m i,
        ∑ q : Fin m, finiteMultipleZetaLevelTwo (Function.update v q (2 * l + v q))) =
        (((k - 2 * (m + 1) + 3) / 2 : ℕ) : KanekoZagierRing) * paritySum k m i := by
    trans ∑ q : Fin m, ∑ l ∈ Finset.Icc 1 ((k - 2 * (m + 1) + 3) / 2),
        ∑ v ∈ parityIndexSet (k - 2 * l) m i,
          finiteMultipleZetaLevelTwo (Function.update v q (2 * l + v q))
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · simp_rw [sum_merge_at_pos hk hm1 hrk hi1 him]
      rw [Finset.sum_comm, paritySum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w hw ↦ by
        rw [← Finset.sum_mul, ← Nat.cast_sum,
          sum_pred_div_two_of_mem_parityIndexSet hm1 hmk_odd hi1 him hw]
  have hrat_coeff : algebraMap ℚ KanekoZagierRing (((k : ℚ) - 2 * ((m + 1 : ℕ) : ℚ) + 3) / 2) =
      (((k - 2 * (m + 1) + 3) / 2 : ℕ) : KanekoZagierRing) := by
    rw [← map_natCast (algebraMap ℚ KanekoZagierRing)]
    refine congr_arg (algebraMap ℚ KanekoZagierRing) ?_; rcases hk with ⟨c, rfl⟩
    rw [show (2 * c + 1 - 2 * (m + 1) + 3) / 2 = c + 2 - (m + 1) by omega,
      Nat.cast_sub (by omega)]
    push_cast; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, sum_insertion_all hk hm1 hrk hi1 him,
    hmerge] at hzero
  rwa [hrat_coeff]

/-- Downward depth recurrence for $P_{k, r}^{(i)}$: for odd $k$, $1 \le r \le (k - 1) / 2$, and
$1 \le i \le r$, $P_{k, r}^{(i)} = -\frac{2}{k - 2r + 1}((r + 1 - i)\, P_{k, r + 1}^{(i)} +
i\, P_{k, r + 1}^{(i + 1)})$. -/
theorem paritySum_downward {k r i : ℕ} (hk : Odd k) (hr1 : 1 ≤ r) (hrk : r ≤ (k - 1) / 2)
    (hi1 : 1 ≤ i) (hir : i ≤ r) :
    paritySum k r i =
      algebraMap ℚ KanekoZagierRing (-((2 : ℚ) / ((k : ℚ) - 2 * (r : ℚ) + 1))) *
        (((r + 1 - i : ℕ) : KanekoZagierRing) * paritySum k (r + 1) i +
          (i : KanekoZagierRing) * paritySum k (r + 1) (i + 1)) := by
  have hr1_le : r + 1 ≤ (k + 1) / 2 := by rcases hk with ⟨c, rfl⟩; omega
  have hrec := paritySum_pos_rec hk (by omega) hr1_le hi1 (by omega)
  simp only [Nat.add_sub_cancel] at hrec
  have hkr : (2 : ℚ) * (r : ℚ) + 1 ≤ (k : ℚ) := by
    exact_mod_cast (show 2 * r + 1 ≤ k by rcases hk with ⟨c, rfl⟩; omega)
  have hden_ne : (k : ℚ) - 2 * (r : ℚ) + 1 ≠ 0 := by linarith
  rw [show (((k : ℚ) - 2 * ((r + 1 : ℕ) : ℚ) + 3) / 2) = (((k : ℚ) - 2 * (r : ℚ) + 1) / 2) by
    push_cast; ring] at hrec
  have hinv_mul : algebraMap ℚ KanekoZagierRing (-((2 : ℚ) / ((k : ℚ) - 2 * (r : ℚ) + 1))) *
      algebraMap ℚ KanekoZagierRing (((k : ℚ) - 2 * (r : ℚ) + 1) / 2) = -1 := by
    rw [← map_mul, show -((2 : ℚ) / ((k : ℚ) - 2 * (r : ℚ) + 1)) *
      (((k : ℚ) - 2 * (r : ℚ) + 1) / 2) = -1 by field_simp [hden_ne], map_neg, map_one]
  have hmul := congr_arg
    (fun x ↦ algebraMap ℚ KanekoZagierRing (-((2 : ℚ) / ((k : ℚ) - 2 * (r : ℚ) + 1))) * x) hrec
  rw [mul_zero, mul_add, ← mul_assoc, hinv_mul, neg_one_mul] at hmul; linear_combination -hmul

/-! ### 2. Maximal-Depth Singleton Characterization and Block Evaluation -/

/-- At maximal depth $R = (k + 1) / 2$ for odd $k$ and $1 \le i \le R$, `parityIndexSet k R i` is
the singleton consisting of the block index $(\{2\}^{i-1}, 1, \{2\}^{R-i})$. -/
theorem parityIndexSet_max_depth {k i : ℕ} (hk : Odd k) (hi1 : 1 ≤ i) (hiR : i ≤ (k + 1) / 2) :
    parityIndexSet k ((k + 1) / 2) i =
      {fun j : Fin ((k + 1) / 2) ↦ if j.1 = i - 1 then 1 else 2} := by
  set R := (k + 1) / 2; set v₀ : Fin R → ℕ := fun j ↦ if j.1 = i - 1 then 1 else 2
  have hkR : 2 * R - 1 = k := by dsimp [R]; rcases hk with ⟨c, rfl⟩; omega
  let j₀ : Fin R := ⟨i - 1, by omega⟩
  have hv0_sum : ∑ j : Fin R, v₀ j = k := by
    have hsplit := Finset.add_sum_erase Finset.univ v₀ (Finset.mem_univ j₀)
    have hrest : ∑ j ∈ Finset.univ.erase j₀, v₀ j = 2 * (R - 1) := by
      rw [Finset.sum_congr rfl fun j hj ↦ show v₀ j = 2 by
        have hne : j.1 ≠ i - 1 := fun heq ↦
          (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp [j₀]; omega))
        simp [v₀, hne], Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin, smul_eq_mul, mul_comm]
    rw [show v₀ j₀ = 1 by simp [v₀, j₀], hrest] at hsplit; omega
  ext v; simp only [mem_parityIndexSet_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hv_ge, hv_sum, hv_par⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle : ∀ j ∈ (Finset.univ : Finset (Fin R)), v₀ j ≤ v j := fun j _ ↦ by
      dsimp [v₀]; split_ifs with hj
      · exact hv_ge j
      · rcases (by simpa [show j.1 + 1 ≠ i by omega] using hv_par j : Even (v j)) with ⟨c, hc⟩
        have := hv_ge j; omega
    exact funext fun j ↦ ((Finset.sum_eq_sum_iff_of_le hle).mp
      (hv0_sum.trans hv_sum.symm) j (Finset.mem_univ j)).symm
  · subst h; refine ⟨fun j ↦ by dsimp [v₀]; split_ifs <;> omega, hv0_sum, fun j ↦ ?_⟩
    dsimp [v₀]; split_ifs <;> first | decide | omega

/-- At maximal depth $R = (k + 1) / 2$, $P_{k, R}^{(i)}$ equals the block level-two finite
multiple zeta value $\zeta_{\mathcal{A}}^{(2)}(\{2\}^{i-1}, 1, \{2\}^{R-i})$. -/
theorem paritySum_max_depth_eq_block {k i : ℕ} (hk : Odd k) (hi1 : 1 ≤ i)
    (hiR : i ≤ (k + 1) / 2) : paritySum k ((k + 1) / 2) i = finiteMultipleZetaLevelTwoList
      (List.replicate (i - 1) 2 ++ 1 :: List.replicate ((k + 1) / 2 - i) 2) := by
  rw [paritySum_def, parityIndexSet_max_depth hk hi1 hiR, Finset.sum_singleton,
    finiteMultipleZetaLevelTwoList_def]
  set L : List ℕ := List.replicate (i - 1) 2 ++ 1 :: List.replicate ((k + 1) / 2 - i) 2
  have hlen : (k + 1) / 2 = L.length := by
    simp only [L, List.length_append, List.length_cons, List.length_replicate]; omega
  refine finiteMultipleZetaLevelTwo_congr hlen _ _ fun j ↦ ?_
  simp only [L, List.get_eq_getElem, Fin.val_cast]; split_ifs with heq
  · rw [List.getElem_append_right (by simp [heq])]; simp [heq]
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
    · rw [List.getElem_append_right (by simp; omega)]
      have hidx : j.1 - (List.replicate (i - 1) 2).length = (j.1 - (i - 1) - 1) + 1 := by
        simp only [List.length_replicate]; omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_replicate]

/-- Explicit binomial evaluation $P_{k, R}^{(i)} = \frac{(-1)^{R-1}}{4^{R-1}} \binom{k}{2i - 1}
\zeta_{\mathcal{A}}^{(2)}(k)$ at maximal depth $R = (k + 1) / 2$. -/
theorem paritySum_max_depth_explicit {k i : ℕ} (hk : Odd k) (hi1 : 1 ≤ i)
    (hiR : i ≤ (k + 1) / 2) : paritySum k ((k + 1) / 2) i = algebraMap ℚ KanekoZagierRing
      (((-1 : ℚ) ^ ((k + 1) / 2 - 1) / (4 : ℚ) ^ ((k + 1) / 2 - 1)) *
        (k.choose (2 * i - 1) : ℚ)) * finiteMultipleZetaLevelTwo ![k] := by
  rw [paritySum_max_depth_eq_block hk hi1 hiR,
    finiteMultipleZetaLevelTwoList_replicate_two_one_replicate_two,
    show (i - 1) + ((k + 1) / 2 - i) = (k + 1) / 2 - 1 by omega,
    show 2 * (i - 1) + 2 * ((k + 1) / 2 - i) + 1 = k by rcases hk with ⟨c, rfl⟩; omega,
    show 2 * (i - 1) + 1 = 2 * i - 1 by omega]

/-- Evaluation of $P_{k, R}^{(i)}$ at maximal depth $R = (k + 1) / 2$ via `parityCoeffRec`. -/
theorem paritySum_max_depth {k i : ℕ} (hk : Odd k) (hi1 : 1 ≤ i) (hiR : i ≤ (k + 1) / 2) :
    paritySum k ((k + 1) / 2) i =
      algebraMap ℚ KanekoZagierRing (parityCoeffRec k ((k + 1) / 2) i) *
        finiteMultipleZetaLevelTwo ![k] := by
  rw [paritySum_max_depth_explicit hk hi1 hiR, parityCoeffRec_max_depth]

/-! ### 3. Closed Product Formula for the Rational Parity Coefficients -/

private def parityBase (k r : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (r - 1) / (4 : ℚ) ^ (r - 1)) * ((k - r).choose (r - 1) : ℚ)
private def parityPhi (k r s : ℕ) : ℚ :=
  ∏ j ∈ Finset.range s, ((k : ℚ) - 2 * (j : ℚ)) / ((k : ℚ) - 2 * (r : ℚ) + 2 + 2 * (j : ℚ))
private lemma parityPhi_zero (k r : ℕ) : parityPhi k r 0 = 1 := rfl
private lemma parityPhi_succ (k r s : ℕ) : parityPhi k r (s + 1) =
    parityPhi k r s * (((k : ℚ) - 2 * (s : ℚ)) / ((k : ℚ) - 2 * (r : ℚ) + 2 + 2 * (s : ℚ))) :=
  Finset.prod_range_succ _ s
private lemma parityCoeffClosed_eq_base_mul_phi (k r i : ℕ) :
    parityCoeffClosed k r i =
      parityBase k r * ((r - 1).choose (i - 1) : ℚ) * parityPhi k r (min i (r - i)) := by
  rw [parityCoeffClosed_def]; rfl
private lemma choose_succ_rat (n k : ℕ) (hk : k ≤ n) :
    (n.choose (k + 1) : ℚ) = (n.choose k : ℚ) * (((n : ℚ) - (k : ℚ)) / ((k : ℚ) + 1)) := by
  rw [mul_div_assoc', eq_div_iff (by positivity : (k : ℚ) + 1 ≠ 0), ← Nat.cast_sub hk]
  exact_mod_cast Nat.choose_succ_right_eq n k
private lemma choose_mul_odd_prod_even {R m : ℕ} (hR : 1 ≤ R) (hm : m ≤ R - 1) :
    ((R - 1).choose m : ℚ) *
      (∏ j ∈ Finset.range m, ((2 * (R : ℚ) - 1 - 2 * (j : ℚ)) / (2 * (j : ℚ) + 1))) =
      ((2 * R - 1).choose (2 * m) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, choose_succ_rat (R - 1) m (by omega),
      show 2 * (m + 1) = (2 * m + 1) + 1 from rfl,
      choose_succ_rat (2 * R - 1) (2 * m + 1) (by omega),
      choose_succ_rat (2 * R - 1) (2 * m) (by omega), ← ih (by omega),
      Nat.cast_sub hR, Nat.cast_sub (show 1 ≤ 2 * R by omega)]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h2m1 : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
    have h2m2 : (2 * (m : ℚ) + 1) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hm1, h2m1, h2m2]; ring
private lemma parityCoeffClosed_max_depth {k i : ℕ} (hk : Odd k) (hi1 : 1 ≤ i)
    (hiR : i ≤ (k + 1) / 2) :
    parityCoeffClosed k ((k + 1) / 2) i = parityCoeffRec k ((k + 1) / 2) i := by
  set R := (k + 1) / 2; have hR1 : 1 ≤ R := by omega
  have hkR : k = 2 * R - 1 := by dsimp [R]; rcases hk with ⟨c, rfl⟩; omega
  rw [parityCoeffClosed_def, parityCoeffRec_max_depth, show k - R = R - 1 by omega,
    Nat.choose_self, Nat.cast_one, mul_one]
  suffices hbinom : ((R - 1).choose (i - 1) : ℚ) *
      (∏ j ∈ Finset.range (min i (R - i)),
        ((k : ℚ) - 2 * (j : ℚ)) / ((k : ℚ) - 2 * (R : ℚ) + 2 + 2 * (j : ℚ))) =
      (k.choose (2 * i - 1) : ℚ) by rw [mul_assoc, hbinom]
  have hk_q : (k : ℚ) = 2 * (R : ℚ) - 1 := by rw [hkR, Nat.cast_sub (by omega)]; push_cast; ring
  have hprod : (∏ j ∈ Finset.range (min i (R - i)),
      ((k : ℚ) - 2 * (j : ℚ)) / ((k : ℚ) - 2 * (R : ℚ) + 2 + 2 * (j : ℚ))) =
      ∏ j ∈ Finset.range (min i (R - i)), ((2 * (R : ℚ) - 1 - 2 * (j : ℚ)) / (2 * (j : ℚ) + 1)) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [hk_q]; congr 1; ring
  rw [hprod]; by_cases hle : i ≤ R - i
  · rw [Nat.min_eq_left hle, hkR, congr_arg Finset.range (show i = (i - 1) + 1 by omega),
      Finset.prod_range_succ, ← mul_assoc, choose_mul_odd_prod_even hR1 (by omega),
      show 2 * i - 1 = 2 * (i - 1) + 1 by omega,
      choose_succ_rat (2 * R - 1) (2 * (i - 1)) (by omega),
      Nat.cast_sub (show 1 ≤ 2 * R by omega)]
    push_cast; rfl
  · rw [Nat.min_eq_right (by omega),
      show (R - 1).choose (i - 1) = (R - 1).choose (R - i) by
        rw [← show R - 1 - (R - i) = i - 1 by omega, Nat.choose_symm (by omega)],
      show k.choose (2 * i - 1) = (2 * R - 1).choose (2 * (R - i)) by
        rw [hkR, ← show 2 * R - 1 - 2 * (R - i) = 2 * i - 1 by omega, Nat.choose_symm (by omega)]]
    exact choose_mul_odd_prod_even hR1 (by omega)
private lemma parityPhi_shift_succ {k r : ℕ} (hk_ge : 2 * r + 1 ≤ k) (s : ℕ) :
    ((k : ℚ) - 2 * (r : ℚ) + 2 * (s : ℚ)) * parityPhi k r s =
      ((k : ℚ) - 2 * (r : ℚ)) * parityPhi k (r + 1) s := by
  induction s with
  | zero => rw [parityPhi_zero, parityPhi_zero]; ring
  | succ s ih =>
    rw [parityPhi_succ, parityPhi_succ]
    have hk_q : (2 : ℚ) * (r : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk_ge
    have hs_q : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
    have hd1 : (k : ℚ) - 2 * (r : ℚ) + 2 + 2 * (s : ℚ) ≠ 0 := by linarith
    have hd2 : (k : ℚ) - 2 * (r : ℚ) + 2 * (s : ℚ) ≠ 0 := by linarith
    rw [show (k : ℚ) - 2 * ((r + 1 : ℕ) : ℚ) + 2 + 2 * (s : ℚ) =
      (k : ℚ) - 2 * (r : ℚ) + 2 * (s : ℚ) by push_cast; ring]
    field_simp [hd1, hd2]; push_cast
    linear_combination ((k : ℚ) - 2 * (s : ℚ)) * ((k : ℚ) - 2 * (r : ℚ) + 2 + 2 * (s : ℚ)) * ih
private lemma parityPhi_add_succ_mul {k r : ℕ} (hk_ge : 2 * r + 1 ≤ k) (s : ℕ) :
    ((k : ℚ) - 2 * (r : ℚ)) * (parityPhi k (r + 1) s + parityPhi k (r + 1) (s + 1)) =
      2 * ((k : ℚ) - (r : ℚ)) * parityPhi k r s := by
  have hshift := parityPhi_shift_succ hk_ge s
  have hk_q : (2 : ℚ) * (r : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk_ge
  have hs_q : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
  have hden_ne : (k : ℚ) - 2 * ((r + 1 : ℕ) : ℚ) + 2 + 2 * (s : ℚ) ≠ 0 := by push_cast; linarith
  rw [parityPhi_succ]; field_simp [hden_ne]; push_cast
  linear_combination -2 * ((k : ℚ) - (r : ℚ)) * hshift
private lemma parityPhi_pos_rec_mul {k r i : ℕ} (hk_ge : 2 * r + 1 ≤ k) (hi1 : 1 ≤ i)
    (hir : i ≤ r) :
    ((k : ℚ) - 2 * (r : ℚ)) * (parityPhi k (r + 1) (min i (r + 1 - i)) +
        parityPhi k (r + 1) (min (i + 1) (r - i))) =
      2 * ((k : ℚ) - (r : ℚ)) * parityPhi k r (min i (r - i)) := by
  rcases lt_trichotomy (2 * i) r with hlt | heq | hgt
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    exact parityPhi_add_succ_mul hk_ge i
  · rw [Nat.min_eq_left (by omega), show r - i = i by omega, Nat.min_eq_right (by omega),
      Nat.min_self]
    have hshift := parityPhi_shift_succ hk_ge i
    have hr_q : (r : ℚ) = 2 * (i : ℚ) := by exact_mod_cast heq.symm
    rw [hr_q] at hshift ⊢; linear_combination -2 * hshift
  · rw [show min i (r + 1 - i) = (r - i) + 1 by rw [Nat.min_eq_right (by omega)]; omega,
      Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), add_comm]
    exact parityPhi_add_succ_mul hk_ge (r - i)
private lemma choose_pos_rec_identities {r i : ℕ} (hr1 : 1 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    (r + 1 - i) * r.choose (i - 1) = r * (r - 1).choose (i - 1) ∧
      i * r.choose i = r * (r - 1).choose (i - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  refine ⟨?_, by have h := Nat.add_one_mul_choose_eq m a; linarith⟩
  set b := m - a; rw [show m + 1 - a = b + 1 by dsimp [b]; omega,
    show (m + 1).choose a = (m + 1).choose (b + 1) by
      rw [← show (m + 1) - (b + 1) = a by dsimp [b]; omega, Nat.choose_symm (by omega)],
    show m.choose a = m.choose b by
      rw [← show m - b = a by dsimp [b]; omega, Nat.choose_symm (by omega)]]
  have h := Nat.add_one_mul_choose_eq m b; linarith
private lemma parityBase_relation_succ {k r : ℕ} (hr1 : 1 ≤ r) (hk_ge : 2 * r + 1 ≤ k) :
    ((k : ℚ) - 2 * (r : ℚ)) * ((k : ℚ) - 2 * (r : ℚ) + 1) * parityBase k r =
      -4 * ((k : ℚ) - (r : ℚ)) * (r : ℚ) * parityBase k (r + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  dsimp only [parityBase]; simp only [Nat.add_sub_cancel]; set N := k - (m + 2)
  rw [show k - (m + 1) = N + 1 by dsimp [N]; omega]
  have hstep1 := Nat.choose_succ_right_eq N m
  have hstep2 : (N + 1 - m) * (N + 1).choose m = (N + 1) * N.choose m := by
    simpa only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] using
      (choose_pos_rec_identities (r := N + 1) (i := m + 1) (by omega) (by omega)
        (by dsimp [N]; omega)).1
  have hrat_rel : ((N - m : ℕ) : ℚ) * ((N + 1 - m : ℕ) : ℚ) * (((N + 1).choose m : ℕ) : ℚ) =
      ((N + 1 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((N.choose (m + 1) : ℕ) : ℚ) := by
    exact_mod_cast (show (N - m) * (N + 1 - m) * (N + 1).choose m =
      (N + 1) * (m + 1) * N.choose (m + 1) by nlinarith)
  rw [show ((N - m : ℕ) : ℚ) = (k : ℚ) - 2 * ((m + 1 : ℕ) : ℚ) by
      rw [show N - m = k - 2 * (m + 1) by dsimp [N]; omega, Nat.cast_sub (by omega)]; push_cast
      ring,
    show ((N + 1 - m : ℕ) : ℚ) = (k : ℚ) - 2 * ((m + 1 : ℕ) : ℚ) + 1 by
      rw [show N + 1 - m = k + 1 - 2 * (m + 1) by dsimp [N]; omega, Nat.cast_sub (by omega)]
      push_cast; ring,
    show ((N + 1 : ℕ) : ℚ) = (k : ℚ) - ((m + 1 : ℕ) : ℚ) by
      rw [show N + 1 = k - (m + 1) by dsimp [N]; omega, Nat.cast_sub (by omega)]] at hrat_rel
  rw [show (-1 : ℚ) ^ (m + 1) / (4 : ℚ) ^ (m + 1) = -(1 / 4) * ((-1 : ℚ) ^ m / (4 : ℚ) ^ m) by
    rw [pow_succ', pow_succ']; field_simp [show (4 : ℚ) ^ m ≠ 0 by positivity]]
  linear_combination ((-1 : ℚ) ^ m / (4 : ℚ) ^ m) * hrat_rel
private lemma parityCoeffClosed_pos_rec_succ {k r i : ℕ} (hr1 : 1 ≤ r) (hk_ge : 2 * r + 1 ≤ k)
    (hi1 : 1 ≤ i) (hir : i ≤ r) :
    ((r : ℚ) + 1 - (i : ℚ)) * parityCoeffClosed k (r + 1) i +
      (i : ℚ) * parityCoeffClosed k (r + 1) (i + 1) +
      (((k : ℚ) - 2 * (r : ℚ) + 1) / 2) * parityCoeffClosed k r i = 0 := by
  simp_rw [parityCoeffClosed_eq_base_mul_phi]
  simp only [Nat.add_sub_cancel, show r + 1 - (i + 1) = r - i by omega]
  rcases choose_pos_rec_identities hr1 hi1 hir with ⟨hch1, hch2⟩
  have hch1_q : ((r : ℚ) + 1 - (i : ℚ)) * ((r.choose (i - 1) : ℕ) : ℚ) =
      (r : ℚ) * (((r - 1).choose (i - 1) : ℕ) : ℚ) := by
    rw [show (r : ℚ) + 1 - (i : ℚ) = ((r + 1 - i : ℕ) : ℚ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
    exact_mod_cast hch1
  have hch2_q : (i : ℚ) * ((r.choose i : ℕ) : ℚ) =
      (r : ℚ) * (((r - 1).choose (i - 1) : ℕ) : ℚ) := by exact_mod_cast hch2
  have hk_q : (2 : ℚ) * (r : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk_ge
  apply mul_left_cancel₀ (show 2 * ((k : ℚ) - 2 * (r : ℚ)) ≠ 0 by linarith); rw [mul_zero]
  linear_combination
    2 * ((k : ℚ) - 2 * (r : ℚ)) * parityBase k (r + 1) *
      parityPhi k (r + 1) (min i (r + 1 - i)) * hch1_q +
    2 * ((k : ℚ) - 2 * (r : ℚ)) * parityBase k (r + 1) *
      parityPhi k (r + 1) (min (i + 1) (r - i)) * hch2_q +
    2 * (r : ℚ) * (((r - 1).choose (i - 1) : ℕ) : ℚ) * parityBase k (r + 1) *
      parityPhi_pos_rec_mul hk_ge hi1 hir +
    (((r - 1).choose (i - 1) : ℕ) : ℚ) * parityPhi k r (min i (r - i)) *
      parityBase_relation_succ hr1 hk_ge
private lemma parityCoeffClosed_step {k r i : ℕ} (hk : Odd k) (hr1 : 1 ≤ r)
    (hr_lt : r < (k + 1) / 2) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    parityCoeffClosed k r i =
      -((2 : ℚ) / ((k : ℚ) - 2 * (r : ℚ) + 1)) *
        (((r : ℚ) + 1 - (i : ℚ)) * parityCoeffClosed k (r + 1) i +
          (i : ℚ) * parityCoeffClosed k (r + 1) (i + 1)) := by
  have hk_ge : 2 * r + 1 ≤ k := by rcases hk with ⟨c, rfl⟩; omega
  have hrec := parityCoeffClosed_pos_rec_succ hr1 hk_ge hi1 hir
  have hq : (2 : ℚ) * (r : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk_ge
  have hden_ne : (k : ℚ) - 2 * (r : ℚ) + 1 ≠ 0 := by linarith
  apply mul_left_cancel₀ hden_ne; field_simp [hden_ne]; linear_combination 2 * hrec

/-- Explicit closed-form evaluation of the downward-recursive rational coefficients $C_{k, r, i}$
for odd $k$, $r \ge 1$, $k \ge 2r - 1$, and $1 \le i \le r$. -/
theorem parityCoeffRec_eq_parityCoeffClosed {k r i : ℕ} (hk : Odd k) (hr1 : 1 ≤ r)
    (hk_ge : 2 * r - 1 ≤ k) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    parityCoeffRec k r i = parityCoeffClosed k r i := by
  suffices hind : ∀ (d r i : ℕ), (k + 1) / 2 - r = d → 1 ≤ r → 2 * r - 1 ≤ k → 1 ≤ i → i ≤ r →
      parityCoeffRec k r i = parityCoeffClosed k r i from
    hind ((k + 1) / 2 - r) r i rfl hr1 hk_ge hi1 hir
  intro d; induction d with
  | zero => intro r i hd _ _ hi1 hir
            obtain rfl : r = (k + 1) / 2 := by rcases hk with ⟨c, rfl⟩; omega
            exact (parityCoeffClosed_max_depth hk hi1 hir).symm
  | succ d ih => intro r i hd hr1 _ hi1 hir
                 have hr_lt : r < (k + 1) / 2 := by omega
                 have hk_ge_succ : 2 * (r + 1) - 1 ≤ k := by rcases hk with ⟨c, rfl⟩; omega
                 rw [parityCoeffRec_step hr_lt, parityCoeffClosed_step hk hr1 hr_lt hi1 hir,
                   ih (r + 1) i (by omega) (by omega) hk_ge_succ hi1 (by omega),
                   ih (r + 1) (i + 1) (by omega) (by omega) hk_ge_succ (by omega) (by omega)]

/-! ### 4. Main Positional Parity-Restricted Sum Formula -/

/-- Recursive-coefficient form of the positional parity-restricted sum formula: for $r \ge 1$,
odd $k \ge 2r - 1$, and $1 \le i \le r$,
$P_{k, r}^{(i)} = C_{k, r, i}\, \zeta_{\mathcal{A}}^{(2)}(k)$. -/
theorem paritySum_eq_rec {k r i : ℕ} (hr1 : 1 ≤ r) (hk_ge : 2 * r - 1 ≤ k) (hk : Odd k)
    (hi1 : 1 ≤ i) (hir : i ≤ r) :
    paritySum k r i =
      algebraMap ℚ KanekoZagierRing (parityCoeffRec k r i) * finiteMultipleZetaLevelTwo ![k] := by
  suffices hind : ∀ (d r i : ℕ), (k + 1) / 2 - r = d → 1 ≤ r → 2 * r - 1 ≤ k → 1 ≤ i → i ≤ r →
      paritySum k r i = algebraMap ℚ KanekoZagierRing (parityCoeffRec k r i) *
        finiteMultipleZetaLevelTwo ![k] from hind ((k + 1) / 2 - r) r i rfl hr1 hk_ge hi1 hir
  intro d; induction d with
  | zero => intro r i hd _ _ hi1 hir
            obtain rfl : r = (k + 1) / 2 := by rcases hk with ⟨c, rfl⟩; omega
            exact paritySum_max_depth hk hi1 hir
  | succ d ih =>
    intro r i hd hr1 _ hi1 hir
    have hr_lt : r < (k + 1) / 2 := by omega
    have hr_le_half : r ≤ (k - 1) / 2 := by rcases hk with ⟨c, rfl⟩; omega
    have hk_ge_succ : 2 * (r + 1) - 1 ≤ k := by rcases hk with ⟨c, rfl⟩; omega
    rw [paritySum_downward hk hr1 hr_le_half hi1 hir, parityCoeffRec_step hr_lt,
      ih (r + 1) i (by omega) (by omega) hk_ge_succ hi1 (by omega),
      ih (r + 1) (i + 1) (by omega) (by omega) hk_ge_succ (by omega) (by omega),
      show ((r + 1 - i : ℕ) : KanekoZagierRing) =
        algebraMap ℚ KanekoZagierRing ((r : ℚ) + 1 - (i : ℚ)) by
        rw [← show ((r + 1 - i : ℕ) : ℚ) = (r : ℚ) + 1 - (i : ℚ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring, map_natCast],
      ← map_natCast (algebraMap ℚ KanekoZagierRing) i]
    simp only [map_mul, map_add]; ring

/-- **Positional parity-restricted sum formula for level-two finite multiple zeta values**: for
$r \ge 1$, odd $k \ge 2r - 1$, and $1 \le i \le r$,
$P_{k, r}^{(i)} = C_{k, r, i}\, \zeta_{\mathcal{A}}^{(2)}(k)$. -/
theorem paritySum_eq_closed {k r i : ℕ} (hr1 : 1 ≤ r) (hk_ge : 2 * r - 1 ≤ k) (hk : Odd k)
    (hi1 : 1 ≤ i) (hir : i ≤ r) :
    paritySum k r i =
      algebraMap ℚ KanekoZagierRing (parityCoeffClosed k r i) *
        finiteMultipleZetaLevelTwo ![k] := by
  rw [paritySum_eq_rec hr1 hk_ge hk hi1 hir,
    parityCoeffRec_eq_parityCoeffClosed hk hr1 hk_ge hi1 hir]

/-- Explicit index-sum form of the positional parity-restricted sum formula in $\mathcal{A}$. -/
theorem sum_parityIndexSet_eq_closed {k r i : ℕ} (hr1 : 1 ≤ r) (hk_ge : 2 * r - 1 ≤ k)
    (hk : Odd k) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    ∑ v ∈ parityIndexSet k r i, finiteMultipleZetaLevelTwo v =
      algebraMap ℚ KanekoZagierRing
        (((-1 : ℚ) ^ (r - 1) / (4 : ℚ) ^ (r - 1)) *
          ((k - r).choose (r - 1) : ℚ) * ((r - 1).choose (i - 1) : ℚ) *
          ∏ j ∈ Finset.range (min i (r - i)),
            ((k : ℚ) - 2 * (j : ℚ)) / ((k : ℚ) - 2 * (r : ℚ) + 2 + 2 * (j : ℚ))) *
        finiteMultipleZetaLevelTwo ![k] := by
  rw [← paritySum_def, paritySum_eq_closed hr1 hk_ge hk hi1 hir, parityCoeffClosed_def]

/-! ### 5. Boundary Specialization, Concrete Examples, and Non-Vacuity -/

/-- Boundary specialization at $i = r$ (last component odd, preceding $r - 1$ components even):
$P_{k, r}^{(r)} = \frac{(-1)^{r-1}}{4^{r-1}} \binom{k - r}{r - 1}\zeta_{\mathcal{A}}^{(2)}(k)$. -/
theorem paritySum_last_odd {k r : ℕ} (hr1 : 1 ≤ r) (hk_ge : 2 * r - 1 ≤ k) (hk : Odd k) :
    paritySum k r r = algebraMap ℚ KanekoZagierRing
      (((-1 : ℚ) ^ (r - 1) / (4 : ℚ) ^ (r - 1)) * ((k - r).choose (r - 1) : ℚ)) *
      finiteMultipleZetaLevelTwo ![k] := by
  rw [paritySum_eq_closed hr1 hk_ge hk hr1 le_rfl, parityCoeffClosed_def, Nat.sub_self,
    Nat.min_zero, Finset.prod_range_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]

/-- Depth-$2$, weight-$5$ evaluation $\zeta_{\mathcal{A}}^{(2)}(2, 3) +
\zeta_{\mathcal{A}}^{(2)}(4, 1) = -\frac{3}{4}\, \zeta_{\mathcal{A}}^{(2)}(5)$. -/
theorem paritySum_example_five_two :
    finiteMultipleZetaLevelTwo ![2, 3] + finiteMultipleZetaLevelTwo ![4, 1] =
      algebraMap ℚ KanekoZagierRing (-3 / 4) * finiteMultipleZetaLevelTwo ![5] := by
  have hset : parityIndexSet 5 2 2 = {![2, 3], ![4, 1]} := by
    ext v; simp only [mem_parityIndexSet_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hv_ge, hv_sum, hv_par⟩ ↦ ?_, ?_⟩
    · have h0 := hv_ge 0; have h1 := hv_ge 1
      have hs : v 0 + v 1 = 5 := by simpa [Fin.sum_univ_two] using hv_sum
      rcases (by simpa using hv_par 0 : Even (v 0)), (by simpa using hv_par 1 : Odd (v 1)) with
        ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩⟩
      rcases (show v 0 = 2 ∧ v 1 = 3 ∨ v 0 = 4 ∧ v 1 = 1 by omega) with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · left; ext j; fin_cases j <;> simp [e0, e1]
      · right; ext j; fin_cases j <;> simp [e0, e1]
    · rintro (rfl | rfl) <;>
        exact ⟨fun j ↦ by fin_cases j <;> decide, by decide, fun j ↦ by fin_cases j <;> decide⟩
  have hsum := paritySum_last_odd (k := 5) (r := 2) (by decide) (by decide) (by decide)
  rw [paritySum_def, hset, Finset.sum_pair (fun h ↦ by simpa using congr_fun h 0)] at hsum
  convert hsum using 2; congr 1; norm_num [Nat.choose]

/-- Depth-$3$, weight-$7$ evaluation $\zeta_{\mathcal{A}}^{(2)}(2, 2, 3) +
\zeta_{\mathcal{A}}^{(2)}(2, 4, 1) + \zeta_{\mathcal{A}}^{(2)}(4, 2, 1) =
(3 / 8)\, \zeta_{\mathcal{A}}^{(2)}(7)$. -/
theorem paritySum_example_seven_three :
    finiteMultipleZetaLevelTwo ![2, 2, 3] + finiteMultipleZetaLevelTwo ![2, 4, 1] +
      finiteMultipleZetaLevelTwo ![4, 2, 1] =
      algebraMap ℚ KanekoZagierRing (3 / 8) * finiteMultipleZetaLevelTwo ![7] := by
  have hset : parityIndexSet 7 3 3 = {![2, 2, 3], ![2, 4, 1], ![4, 2, 1]} := by
    ext v; simp only [mem_parityIndexSet_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hv_ge, hv_sum, hv_par⟩ ↦ ?_, ?_⟩
    · have h0 := hv_ge 0; have h1 := hv_ge 1; have h2 := hv_ge 2
      have hs : v 0 + v 1 + v 2 = 7 := by simpa [Fin.sum_univ_three, add_assoc] using hv_sum
      rcases (by simpa using hv_par 0 : Even (v 0)), (by simpa using hv_par 1 : Even (v 1)),
        (by simpa using hv_par 2 : Odd (v 2)) with ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩⟩
      rcases (show (v 0 = 2 ∧ v 1 = 2 ∧ v 2 = 3) ∨ (v 0 = 2 ∧ v 1 = 4 ∧ v 2 = 1) ∨
          (v 0 = 4 ∧ v 1 = 2 ∧ v 2 = 1) by omega) with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
      · left; ext j; fin_cases j <;> simp [e0, e1, e2]
      · right; left; ext j; fin_cases j <;> simp [e0, e1, e2]
      · right; right; ext j; fin_cases j <;> simp [e0, e1, e2]
    · rintro (rfl | rfl | rfl) <;>
        exact ⟨fun j ↦ by fin_cases j <;> decide, by decide, fun j ↦ by fin_cases j <;> decide⟩
  have hne1 : (![2, 2, 3] : Fin 3 → ℕ) ∉ ({![2, 4, 1], ![4, 2, 1]} : Finset (Fin 3 → ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by simpa using congr_fun h 1, fun h ↦ by simpa using congr_fun h 0⟩
  have hsum := paritySum_last_odd (k := 7) (r := 3) (by decide) (by decide) (by decide)
  rw [paritySum_def, hset, Finset.sum_insert hne1,
    Finset.sum_pair (fun h ↦ by simpa using congr_fun h 0), ← add_assoc] at hsum
  convert hsum using 2; congr 1; norm_num [Nat.choose]

/-- Intended-domain non-vacuity check at $(k, r, i) = (7, 3, 2)$: all hypotheses of
`paritySum_eq_closed` hold, `parityIndexSet 7 3 2` is nonempty, and $C_{7,3,2} = 7/4 \ne 0$. -/
theorem paritySum_nonvacuous_seven_three_two :
    1 ≤ (3 : ℕ) ∧ 2 * 3 - 1 ≤ (7 : ℕ) ∧ Odd (7 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3 ∧
      (parityIndexSet 7 3 2).Nonempty ∧ parityCoeffClosed 7 3 2 = 7 / 4 ∧
      parityCoeffClosed 7 3 2 ≠ 0 ∧ paritySum 7 3 2 =
        algebraMap ℚ KanekoZagierRing (7 / 4) * finiteMultipleZetaLevelTwo ![7] := by
  have hmem : (![2, 3, 2] : Fin 3 → ℕ) ∈ parityIndexSet 7 3 2 :=
    mem_parityIndexSet_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> decide, by decide, fun j ↦ by fin_cases j <;> decide⟩
  have hcoeff : parityCoeffClosed 7 3 2 = 7 / 4 := by
    rw [parityCoeffClosed_def]; norm_num [Finset.prod_range_one, Nat.choose]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨![2, 3, 2], hmem⟩, hcoeff,
    by rw [hcoeff]; norm_num, ?_⟩
  rw [paritySum_eq_closed (by decide) (by decide) (by decide) (by decide) (by decide), hcoeff]
end Papers.arxiv_2609_23562
