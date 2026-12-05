module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.ExactSeamCore
import Mathlib.Tactic

/-!
# Kronecker Packing and Carry-Free Convolution Identities ($1 \le n \le 1200$)

This module proves the structural tree depth/zero lemmas, list descriptor lemmas, base-$B$
Kronecker polynomial packing/unpacking theorems, and carry-free self- and cross-convolution
identities used by `ExactSeamSound`, strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Tree invariants (`valTreeDepth_zeroVal`, `accTreeDepth_zeroAcc`, `getVal_zeroVal`,
  `getAcc_zeroAcc`, `allHiLe_getVal`)**.
* **Descriptor invariants (`mkBaseDesc_succ`, `mkTwoDesc_succ`, `mkBaseDesc_length`)**.
* **Base-$B$ packing and carry-free convolution (`packTVWS_eq`, `unpackAcc_eq`,
  `poly_mul_eq_sum_conv`, `selfConv_div_eq`, `crossConv_divMod_eq`, `conv2_eq_conv1_symm`)**.
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

theorem valTreeDepth_zeroVal (d : ℕ) : ValTreeDepth d (zeroVal d) := by
  induction d with
  | zero => simp [zeroVal_def]
  | succ d ih => rw [zeroVal_def]; dsimp only; rw [valTreeDepth_succ_node]; exact ⟨ih, ih⟩

theorem accTreeDepth_zeroAcc (d : ℕ) : AccTreeDepth d (zeroAcc d) := by
  induction d with
  | zero => simp [zeroAcc_def]
  | succ d ih => rw [zeroAcc_def]; dsimp only; rw [accTreeDepth_succ_node]; exact ⟨ih, ih⟩

theorem getVal_zeroVal (idx d i : ℕ) :
    (getVal idx d (zeroVal d) i).tl = 0 ∧ (getVal idx d (zeroVal d) i).th = 0 ∧
    (getVal idx d (zeroVal d) i).wl = 0 ∧ (getVal idx d (zeroVal d) i).wh = 0 ∧
    (getVal idx d (zeroVal d) i).vl = 0 ∧ (getVal idx d (zeroVal d) i).vh = 0 ∧
    (getVal idx d (zeroVal d) i).sl = 0 ∧ (getVal idx d (zeroVal d) i).sh = 0 ∧
    (getVal idx d (zeroVal d) i).fl = 0 ∧ (getVal idx d (zeroVal d) i).fh = 0 := by
  induction d generalizing idx i with
  | zero => simp [zeroVal_def, getVal_zero_leaf]
  | succ d ih =>
    rw [zeroVal_def, getVal_succ_node]
    split_ifs <;> exact ih _ _

theorem getAcc_zeroAcc (d i : ℕ) :
    getAcc d (zeroAcc d) i =
      { tl := 0, th := 0, vl := 0, vh := 0, sl := 0, sh := 0, fl := 0, fh := 0 } := by
  induction d generalizing i with
  | zero => rw [zeroAcc_def, getAcc_zero_leaf]
  | succ d ih =>
    rw [zeroAcc_def, getAcc_succ_node]
    split_ifs <;> exact ih _

theorem allHiLe_getVal {idx d : ℕ} {tr : ValTree} (hd : ValTreeDepth d tr)
    (h : AllHiLe tr = true) (i : ℕ) :
    let r := getVal idx d tr i
    r.th ≤ seamScaleM ∧ r.wh ≤ seamScaleM ∧ r.vh ≤ seamScaleM ∧
      r.sh ≤ seamScaleM ∧ r.fh ≤ seamScaleM := by
  induction d generalizing idx tr i with
  | zero =>
    cases tr with
    | leaf tl th wl wh vl vh sl sh fl fh =>
      simp only [allHiLe_leaf, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [getVal_zero_leaf]
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    | node l r => exact False.elim (by simp at hd)
  | succ d ih =>
    cases tr with
    | leaf => exact False.elim (by simp at hd)
    | node l r =>
      rw [valTreeDepth_succ_node] at hd
      simp only [allHiLe_node, Bool.and_eq_true] at h
      rw [getVal_succ_node]
      split_ifs
      · exact ih hd.1 h.1 i
      · exact ih hd.2 h.2 (i - 2 ^ d)

private theorem mkPowList_eq (b d : ℕ) :
    mkPowList b d = (List.range (d + 1)).reverse.map (fun j ↦ b ^ (2 ^ j)) := by
  induction d with
  | zero => simp [mkPowList_def]
  | succ d ih =>
    have hrev : (List.range (d + 1)).reverse = d :: (List.range d).reverse := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hcons : (List.range (d + 1)).reverse.map (fun j ↦ b ^ (2 ^ j)) =
        b ^ (2 ^ d) :: (List.range d).reverse.map (fun j ↦ b ^ (2 ^ j)) := by
      rw [hrev, List.map_cons]
    have hp2 : b ^ 2 ^ d * b ^ 2 ^ d = b ^ 2 ^ (d + 1) := by
      rw [← pow_add, ← two_mul, pow_succ']
    rw [mkPowList_def]; dsimp only
    rw [ih, hcons]; dsimp only
    rw [hp2, ← hcons, List.range_succ (n := d + 1), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons]

private theorem mkDoubleList_eq (d : ℕ) :
    mkDoubleList d = (List.range (d + 1)).reverse.map (fun j ↦ 2 ^ j) := by
  induction d with
  | zero => simp [mkDoubleList_def]
  | succ d ih =>
    have hrev : (List.range (d + 1)).reverse = d :: (List.range d).reverse := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hcons : (List.range (d + 1)).reverse.map (fun j ↦ 2 ^ j) =
        2 ^ d :: (List.range d).reverse.map (fun j ↦ 2 ^ j) := by
      rw [hrev, List.map_cons]
    have hp2 : 2 * 2 ^ d = 2 ^ (d + 1) := by ring
    rw [mkDoubleList_def]; dsimp only
    rw [ih, hcons]; dsimp only
    rw [hp2, ← hcons, List.range_succ (n := d + 1), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons]

theorem mkBaseDesc_succ (d : ℕ) :
    mkBaseDesc (d + 1) = seamBaseB ^ (2 ^ d) :: mkBaseDesc d := by
  cases d with
  | zero => simp [mkBaseDesc_def, mkPowList_def]
  | succ d =>
    simp only [mkBaseDesc_def, mkPowList_eq, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons]

theorem mkTwoDesc_succ (d : ℕ) :
    mkTwoDesc (d + 1) = (2 ^ d) :: mkTwoDesc d := by
  cases d with
  | zero => simp [mkTwoDesc_def, mkDoubleList_def]
  | succ d =>
    simp only [mkTwoDesc_def, mkDoubleList_eq, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons]

theorem mkBaseDesc_length (d : ℕ) : (mkBaseDesc d).length = d := by
  induction d with
  | zero => simp [mkBaseDesc_def]
  | succ d ih => rw [mkBaseDesc_succ, List.length_cons, ih]

private theorem sum_range_pow2_split (d : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (2 ^ (d + 1)), f i =
      ∑ i ∈ Finset.range (2 ^ d), f i + ∑ j ∈ Finset.range (2 ^ d), f (2 ^ d + j) := by
  rw [pow_succ', two_mul, Finset.sum_range_add]

theorem packTVWS_eq {idx d : ℕ} {tr : ValTree} (hd : ValTreeDepth d tr) :
    let pk := packTVWS (mkBaseDesc d) tr
    pk.tl = ∑ i ∈ Finset.range (2 ^ d), (getVal idx d tr i).tl * seamBaseB ^ i ∧
    pk.th = ∑ i ∈ Finset.range (2 ^ d), (getVal idx d tr i).th * seamBaseB ^ i ∧
    pk.wl = ∑ i ∈ Finset.range (2 ^ d), (getVal idx d tr i).wl * seamBaseB ^ i ∧
    pk.wh = ∑ i ∈ Finset.range (2 ^ d), (getVal idx d tr i).wh * seamBaseB ^ i ∧
    pk.vl = ∑ i ∈ Finset.range (2 ^ d), (getVal idx d tr i).vl * seamBaseB ^ i ∧
    pk.vh = ∑ i ∈ Finset.range (2 ^ d), (getVal idx d tr i).vh * seamBaseB ^ i ∧
    pk.sl = ∑ i ∈ Finset.range (2 ^ d), (getVal idx d tr i).sl * seamBaseB ^ i ∧
    pk.sh = ∑ i ∈ Finset.range (2 ^ d), (getVal idx d tr i).sh * seamBaseB ^ i := by
  induction d generalizing idx tr with
  | zero =>
    cases tr with
    | leaf tl th wl wh vl vh sl sh fl fh =>
      simp [mkBaseDesc_def, packTVWS_leaf, getVal_zero_leaf]
    | node _ _ => exact False.elim (by simp at hd)
  | succ d ih =>
    cases tr with
    | leaf => exact False.elim (by simp at hd)
    | node l r =>
      rw [valTreeDepth_succ_node] at hd
      rw [mkBaseDesc_succ, packTVWS_node]
      dsimp only
      have ihl := ih (idx := idx) hd.1
      have ihr := ih (idx := idx + 2 ^ d) hd.2
      have hsum : ∀ (g : ℕ → ValTree → ℕ → ℕ),
          (∑ i ∈ Finset.range (2 ^ d), g idx l i * seamBaseB ^ i) +
            seamBaseB ^ (2 ^ d) *
              (∑ j ∈ Finset.range (2 ^ d), g (idx + 2 ^ d) r j * seamBaseB ^ j) =
          ∑ i ∈ Finset.range (2 ^ (d + 1)),
            (if i < 2 ^ d then g idx l i else g (idx + 2 ^ d) r (i - 2 ^ d)) *
              seamBaseB ^ i := by
        intro g
        rw [sum_range_pow2_split]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_range.mp hi, ↓reduceIte]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : ¬ 2 ^ d + j < 2 ^ d := by omega
          simp only [hj', ↓reduceIte, Nat.add_sub_cancel_left, pow_add]; ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ihl.1, ihr.1, hsum (fun o t i ↦ (getVal o d t i).tl)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [getVal_succ_node]; split_ifs <;> rfl
      · rw [ihl.2.1, ihr.2.1, hsum (fun o t i ↦ (getVal o d t i).th)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [getVal_succ_node]; split_ifs <;> rfl
      · rw [ihl.2.2.1, ihr.2.2.1, hsum (fun o t i ↦ (getVal o d t i).wl)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [getVal_succ_node]; split_ifs <;> rfl
      · rw [ihl.2.2.2.1, ihr.2.2.2.1, hsum (fun o t i ↦ (getVal o d t i).wh)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [getVal_succ_node]; split_ifs <;> rfl
      · rw [ihl.2.2.2.2.1, ihr.2.2.2.2.1, hsum (fun o t i ↦ (getVal o d t i).vl)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [getVal_succ_node]; split_ifs <;> rfl
      · rw [ihl.2.2.2.2.2.1, ihr.2.2.2.2.2.1, hsum (fun o t i ↦ (getVal o d t i).vh)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [getVal_succ_node]; split_ifs <;> rfl
      · rw [ihl.2.2.2.2.2.2.1, ihr.2.2.2.2.2.2.1, hsum (fun o t i ↦ (getVal o d t i).sl)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [getVal_succ_node]; split_ifs <;> rfl
      · rw [ihl.2.2.2.2.2.2.2, ihr.2.2.2.2.2.2.2, hsum (fun o t i ↦ (getVal o d t i).sh)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [getVal_succ_node]; split_ifs <;> rfl

private theorem sum_base_lt_pow {B N : ℕ} (hB : 0 < B) (c : ℕ → ℕ) (hc : ∀ i < N, c i < B) :
    ∑ i ∈ Finset.range N, c i * B ^ i < B ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hlt1 := ih fun i hi ↦ hc i (by omega)
    have hlt2 : c N ≤ B - 1 := Nat.le_pred_of_lt (hc N (Nat.lt_succ_self N))
    have hmul : c N * B ^ N ≤ (B - 1) * B ^ N := Nat.mul_le_mul_right _ hlt2
    have hB1 : 1 ≤ B := hB
    calc (∑ i ∈ Finset.range N, c i * B ^ i) + c N * B ^ N
        < B ^ N + (B - 1) * B ^ N := by omega
      _ = (1 + (B - 1)) * B ^ N := by rw [add_mul, one_mul]
      _ = B * B ^ N := by rw [add_comm, Nat.sub_add_cancel hB1]
      _ = B ^ (N + 1) := (pow_succ' B N).symm

theorem unpackAcc_depth (ps : List ℕ) (a : AccTree) (d' : ℕ)
    (tl th vl vh sl sh fl fh : ℕ) (hlen : ps.length = d') (hda : AccTreeDepth d' a) :
    AccTreeDepth d' (unpackAcc ps a tl th vl vh sl sh fl fh) := by
  induction ps generalizing a d' tl th vl vh sl sh fl fh with
  | nil =>
    have hd0 : d' = 0 := by simpa using hlen.symm
    subst hd0
    cases a with
    | node _ _ => exact False.elim (by simp at hda)
    | leaf => simp [unpackAcc_leaf]
  | cons p ps ih =>
    obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + 1 := by
      cases d' with
      | zero => simp at hlen
      | succ k => exact ⟨k, rfl⟩
    have hlen' : ps.length = d'' := by simpa using hlen
    cases a with
    | leaf => exact False.elim (by simp at hda)
    | node al ar =>
      rw [accTreeDepth_succ_node] at hda
      rw [unpackAcc_node, accTreeDepth_succ_node]
      exact ⟨ih al d'' _ _ _ _ _ _ _ _ hlen' hda.1, ih ar d'' _ _ _ _ _ _ _ _ hlen' hda.2⟩

theorem unpackAcc_eq {d : ℕ} {acc : AccTree} (hd : AccTreeDepth d acc)
    (tl th vl vh sl sh fl fh : ℕ → ℕ)
    (htl : ∀ i < 2 ^ d, tl i < seamBaseB) (hth : ∀ i < 2 ^ d, th i < seamBaseB)
    (hvl : ∀ i < 2 ^ d, vl i < seamBaseB) (hvh : ∀ i < 2 ^ d, vh i < seamBaseB)
    (hsl : ∀ i < 2 ^ d, sl i < seamBaseB) (hsh : ∀ i < 2 ^ d, sh i < seamBaseB)
    (hfl : ∀ i < 2 ^ d, fl i < seamBaseB) (hfh : ∀ i < 2 ^ d, fh i < seamBaseB) :
    let res := unpackAcc (mkBaseDesc d) acc
      (∑ i ∈ Finset.range (2 ^ d), tl i * seamBaseB ^ i)
      (∑ i ∈ Finset.range (2 ^ d), th i * seamBaseB ^ i)
      (∑ i ∈ Finset.range (2 ^ d), vl i * seamBaseB ^ i)
      (∑ i ∈ Finset.range (2 ^ d), vh i * seamBaseB ^ i)
      (∑ i ∈ Finset.range (2 ^ d), sl i * seamBaseB ^ i)
      (∑ i ∈ Finset.range (2 ^ d), sh i * seamBaseB ^ i)
      (∑ i ∈ Finset.range (2 ^ d), fl i * seamBaseB ^ i)
      (∑ i ∈ Finset.range (2 ^ d), fh i * seamBaseB ^ i)
    AccTreeDepth d res ∧
      ∀ i < 2 ^ d,
        getAcc d res i =
          { tl := (getAcc d acc i).tl + tl i, th := (getAcc d acc i).th + th i,
            vl := (getAcc d acc i).vl + vl i, vh := (getAcc d acc i).vh + vh i,
            sl := (getAcc d acc i).sl + sl i, sh := (getAcc d acc i).sh + sh i,
            fl := (getAcc d acc i).fl + fl i, fh := (getAcc d acc i).fh + fh i } := by
  induction d generalizing acc tl th vl vh sl sh fl fh with
  | zero =>
    cases acc with
    | leaf atl ath avl avh asl ash afl afh =>
      simp [mkBaseDesc_def, unpackAcc_leaf, getAcc_zero_leaf]
    | node _ _ => exact False.elim (by simp at hd)
  | succ d ih =>
    cases acc with
    | leaf => exact False.elim (by simp at hd)
    | node l r =>
      rw [accTreeDepth_succ_node] at hd
      rw [mkBaseDesc_succ, unpackAcc_node]
      have hB_pos : 0 < seamBaseB := by rw [seamBaseB_def]; positivity
      have hdivmod : ∀ (c : ℕ → ℕ), (∀ i < 2 ^ (d + 1), c i < seamBaseB) →
          ((∑ i ∈ Finset.range (2 ^ (d + 1)), c i * seamBaseB ^ i) % seamBaseB ^ (2 ^ d) =
            ∑ i ∈ Finset.range (2 ^ d), c i * seamBaseB ^ i) ∧
          ((∑ i ∈ Finset.range (2 ^ (d + 1)), c i * seamBaseB ^ i) / seamBaseB ^ (2 ^ d) =
            ∑ j ∈ Finset.range (2 ^ d), c (2 ^ d + j) * seamBaseB ^ j) := by
        intro c hc
        have hsplit : ∑ i ∈ Finset.range (2 ^ (d + 1)), c i * seamBaseB ^ i =
            (∑ i ∈ Finset.range (2 ^ d), c i * seamBaseB ^ i) +
              seamBaseB ^ (2 ^ d) *
                (∑ j ∈ Finset.range (2 ^ d), c (2 ^ d + j) * seamBaseB ^ j) := by
          rw [sum_range_pow2_split]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
        have hlt : ∑ i ∈ Finset.range (2 ^ d), c i * seamBaseB ^ i < seamBaseB ^ (2 ^ d) :=
          sum_base_lt_pow hB_pos c fun i hi ↦ hc i (by
            have hltp : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
            omega)
        rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
          Nat.add_mul_div_left _ _ (pow_pos hB_pos _), Nat.div_eq_of_lt hlt, zero_add]
        exact ⟨rfl, rfl⟩
      have htl_dm := hdivmod tl htl; have hth_dm := hdivmod th hth
      have hvl_dm := hdivmod vl hvl; have hvh_dm := hdivmod vh hvh
      have hsl_dm := hdivmod sl hsl; have hsh_dm := hdivmod sh hsh
      have hfl_dm := hdivmod fl hfl; have hfh_dm := hdivmod fh hfh
      have ihl := ih hd.1 tl th vl vh sl sh fl fh
        (fun i hi ↦ htl i (by omega)) (fun i hi ↦ hth i (by omega))
        (fun i hi ↦ hvl i (by omega)) (fun i hi ↦ hvh i (by omega))
        (fun i hi ↦ hsl i (by omega)) (fun i hi ↦ hsh i (by omega))
        (fun i hi ↦ hfl i (by omega)) (fun i hi ↦ hfh i (by omega))
      have ihr := ih hd.2
        (fun j ↦ tl (2 ^ d + j)) (fun j ↦ th (2 ^ d + j))
        (fun j ↦ vl (2 ^ d + j)) (fun j ↦ vh (2 ^ d + j))
        (fun j ↦ sl (2 ^ d + j)) (fun j ↦ sh (2 ^ d + j))
        (fun j ↦ fl (2 ^ d + j)) (fun j ↦ fh (2 ^ d + j))
        (fun j hj ↦ htl _ (by rw [pow_succ', two_mul]; omega))
        (fun j hj ↦ hth _ (by rw [pow_succ', two_mul]; omega))
        (fun j hj ↦ hvl _ (by rw [pow_succ', two_mul]; omega))
        (fun j hj ↦ hvh _ (by rw [pow_succ', two_mul]; omega))
        (fun j hj ↦ hsl _ (by rw [pow_succ', two_mul]; omega))
        (fun j hj ↦ hsh _ (by rw [pow_succ', two_mul]; omega))
        (fun j hj ↦ hfl _ (by rw [pow_succ', two_mul]; omega))
        (fun j hj ↦ hfh _ (by rw [pow_succ', two_mul]; omega))
      rw [← htl_dm.1, ← hth_dm.1, ← hvl_dm.1, ← hvh_dm.1,
          ← hsl_dm.1, ← hsh_dm.1, ← hfl_dm.1, ← hfh_dm.1] at ihl
      rw [← htl_dm.2, ← hth_dm.2, ← hvl_dm.2, ← hvh_dm.2,
          ← hsl_dm.2, ← hsh_dm.2, ← hfl_dm.2, ← hfh_dm.2] at ihr
      refine ⟨by rw [accTreeDepth_succ_node]; exact ⟨ihl.1, ihr.1⟩, fun i hi ↦ ?_⟩
      rw [getAcc_succ_node, getAcc_succ_node]
      by_cases hlt : i < 2 ^ d
      · simp only [hlt, ↓reduceIte]; exact ihl.2 i hlt
      · simp only [hlt, ↓reduceIte]
        have hi_sub : i - 2 ^ d < 2 ^ d := by rw [pow_succ', two_mul] at hi; omega
        have heq := ihr.2 (i - 2 ^ d) hi_sub
        rw [Nat.add_sub_of_le (Nat.le_of_not_lt hlt)] at heq
        exact heq

private theorem poly_mul_eq_sum_conv (M₁ M₂ B : ℕ) (a b : ℕ → ℕ) :
    (∑ i ∈ Finset.range M₁, a i * B ^ i) * (∑ j ∈ Finset.range M₂, b j * B ^ j) =
      ∑ k ∈ Finset.range (M₁ + M₂),
        (∑ i ∈ Finset.range M₁, if i ≤ k ∧ k - i < M₂ then a i * b (k - i) else 0) * B ^ k := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range M₁,
      (∑ j ∈ Finset.range M₂, a i * B ^ i * (b j * B ^ j)) =
        ∑ k ∈ Finset.range (M₁ + M₂),
          (if i ≤ k ∧ k - i < M₂ then a i * b (k - i) else 0) * B ^ k := by
    intro i hi
    have hiM₁ : i < M₁ := Finset.mem_range.mp hi
    have hsplit : Finset.range (M₁ + M₂) =
        (Finset.range (M₁ + M₂)).filter (fun k ↦ i ≤ k ∧ k - i < M₂) ∪
        (Finset.range (M₁ + M₂)).filter (fun k ↦ ¬ (i ≤ k ∧ k - i < M₂)) :=
      (Finset.filter_union_filter_not_eq _ _).symm
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    have hzero : (∑ k ∈ (Finset.range (M₁ + M₂)).filter (fun k ↦ ¬ (i ≤ k ∧ k - i < M₂)),
        (if i ≤ k ∧ k - i < M₂ then a i * b (k - i) else 0) * B ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    rw [hzero, add_zero]
    refine Finset.sum_nbij (fun j ↦ i + j)
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · have hjM₂ : j < M₂ := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · obtain ⟨_, hik, hki⟩ := Finset.mem_filter.mp hk
      exact ⟨k - i, Finset.mem_coe.mpr (Finset.mem_range.mpr hki), by dsimp only; omega⟩
    · have hjM₂ : j < M₂ := Finset.mem_range.mp hj
      split_ifs with h
      · rw [Nat.add_sub_cancel_left, pow_add]; ring
      · exfalso; exact h ⟨by omega, by omega⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm

theorem selfConv_div_eq {d : ℕ} (hd : d ≤ 10) (a b : ℕ → ℕ)
    (ha : ∀ i < 2 ^ d, a i ≤ seamScaleM) (hb : ∀ j < 2 ^ d, b j ≤ seamScaleM) :
    let c : ℕ → ℕ := fun k ↦
      ∑ i ∈ Finset.range (2 ^ d), if i ≤ k ∧ k - i < 2 ^ d then a i * b (k - i) else 0
    (∀ k < 2 ^ (d + 1), c k < seamBaseB) ∧
    ((∑ i ∈ Finset.range (2 ^ d), a i * seamBaseB ^ i) *
      (∑ j ∈ Finset.range (2 ^ d), b j * seamBaseB ^ j)) / seamBaseB ^ (2 ^ d) =
      ∑ m ∈ Finset.range (2 ^ d), c (2 ^ d + m) * seamBaseB ^ m := by
  intro c
  have hB_pos : 0 < seamBaseB := by rw [seamBaseB_def]; positivity
  have hc_lt : ∀ k, c k < seamBaseB := fun k ↦ by
    have hle : c k ≤ ∑ _i ∈ Finset.range (2 ^ d), seamScaleM * seamScaleM := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      split_ifs with h
      · exact Nat.mul_le_mul (ha i (Finset.mem_range.mp hi)) (hb _ h.2)
      · exact Nat.zero_le _
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    have hp2 : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hd
    have hlt : 2 ^ 10 * (seamScaleM * seamScaleM) < seamBaseB := by
      rw [seamScaleM_def, seamBaseB_def]; norm_num
    exact lt_of_le_of_lt (hle.trans (Nat.mul_le_mul_right _ hp2)) hlt
  refine ⟨fun k _ ↦ hc_lt k, ?_⟩
  rw [poly_mul_eq_sum_conv (2 ^ d) (2 ^ d) seamBaseB a b, ← two_mul, ← pow_succ',
    sum_range_pow2_split]
  have hsplit2 :
      (∑ i ∈ Finset.range (2 ^ d), c i * seamBaseB ^ i) +
        ∑ j ∈ Finset.range (2 ^ d), c (2 ^ d + j) * seamBaseB ^ (2 ^ d + j) =
      (∑ i ∈ Finset.range (2 ^ d), c i * seamBaseB ^ i) +
        seamBaseB ^ (2 ^ d) * ∑ j ∈ Finset.range (2 ^ d), c (2 ^ d + j) * seamBaseB ^ j := by
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  rw [hsplit2, Nat.add_mul_div_left _ _ (pow_pos hB_pos _),
    Nat.div_eq_of_lt (sum_base_lt_pow hB_pos c fun k _ ↦ hc_lt k), zero_add]

theorem crossConv_divMod_eq {d : ℕ} (hd : d ≤ 10) (mult : ℕ)
    (a b c2 d2 : ℕ → ℕ)
    (ha : ∀ i < 2 ^ d, a i ≤ seamScaleM) (hb : ∀ j < 2 ^ (d + 1), b j ≤ seamScaleM)
    (hc2 : ∀ j < 2 ^ (d + 1), c2 j ≤ seamScaleM) (hd2 : ∀ i < 2 ^ d, d2 i ≤ seamScaleM) :
    let conv1 : ℕ → ℕ := fun k ↦
      ∑ i ∈ Finset.range (2 ^ d), if i ≤ k ∧ k - i < 2 ^ (d + 1) then a i * b (k - i) else 0
    let conv2 : ℕ → ℕ := fun k ↦
      ∑ j ∈ Finset.range (2 ^ (d + 1)), if j ≤ k ∧ k - j < 2 ^ d then c2 j * d2 (k - j) else 0
    let comb : ℕ → ℕ := fun k ↦
      if mult = 2 then 2 * conv1 k else conv1 k + conv2 k
    (∀ k < 2 ^ d, comb (2 ^ d + k) < seamBaseB) ∧
    (((if mult = 2 then 2 * ((∑ i ∈ Finset.range (2 ^ d), a i * seamBaseB ^ i) *
        (∑ j ∈ Finset.range (2 ^ (d + 1)), b j * seamBaseB ^ j))
      else (∑ i ∈ Finset.range (2 ^ d), a i * seamBaseB ^ i) *
          (∑ j ∈ Finset.range (2 ^ (d + 1)), b j * seamBaseB ^ j) +
        (∑ j ∈ Finset.range (2 ^ (d + 1)), c2 j * seamBaseB ^ j) *
          (∑ i ∈ Finset.range (2 ^ d), d2 i * seamBaseB ^ i)) / seamBaseB ^ (2 ^ d)) %
        seamBaseB ^ (2 ^ d)) =
      ∑ m ∈ Finset.range (2 ^ d), comb (2 ^ d + m) * seamBaseB ^ m := by
  intro conv1 conv2 comb
  have hB_pos : 0 < seamBaseB := by rw [seamBaseB_def]; positivity
  have hconv1_le : ∀ k, conv1 k ≤ 2 ^ d * (seamScaleM * seamScaleM) := fun k ↦ by
    have hle : conv1 k ≤ ∑ _i ∈ Finset.range (2 ^ d), seamScaleM * seamScaleM := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      split_ifs with h
      · exact Nat.mul_le_mul (ha i (Finset.mem_range.mp hi)) (hb _ h.2)
      · exact Nat.zero_le _
    simpa using hle
  have hconv2_le : ∀ k, conv2 k ≤ 2 ^ d * (seamScaleM * seamScaleM) := fun k ↦ by
    have hcard : ((Finset.range (2 ^ (d + 1))).filter
        (fun j ↦ j ≤ k ∧ k - j < 2 ^ d)).card ≤ 2 ^ d := by
      have hinj : ∀ x ∈ (Finset.range (2 ^ (d + 1))).filter (fun j ↦ j ≤ k ∧ k - j < 2 ^ d),
          k - x ∈ Finset.range (2 ^ d) := fun x hx ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2
      have hcard' := Finset.card_le_card_of_injOn (fun x ↦ k - x) hinj fun x₁ hx₁ x₂ hx₂ hEq ↦ by
        have h1 := (Finset.mem_filter.mp hx₁).2.1
        have h2 := (Finset.mem_filter.mp hx₂).2.1
        dsimp only at hEq; omega
      simpa using hcard'
    have hrew : conv2 k = ∑ j ∈ (Finset.range (2 ^ (d + 1))).filter
        (fun j ↦ j ≤ k ∧ k - j < 2 ^ d), c2 j * d2 (k - j) := by
      rw [Finset.sum_filter]
    rw [hrew]
    have hle_sum : (∑ j ∈ (Finset.range (2 ^ (d + 1))).filter (fun j ↦ j ≤ k ∧ k - j < 2 ^ d),
          c2 j * d2 (k - j)) ≤
        ∑ _j ∈ (Finset.range (2 ^ (d + 1))).filter (fun j ↦ j ≤ k ∧ k - j < 2 ^ d),
          seamScaleM * seamScaleM := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨hj1, _, hj2⟩ := Finset.mem_filter.mp hj
      exact Nat.mul_le_mul (hc2 j (Finset.mem_range.mp hj1)) (hd2 _ hj2)
    calc (∑ j ∈ (Finset.range (2 ^ (d + 1))).filter (fun j ↦ j ≤ k ∧ k - j < 2 ^ d),
            c2 j * d2 (k - j))
        ≤ ((Finset.range (2 ^ (d + 1))).filter (fun j ↦ j ≤ k ∧ k - j < 2 ^ d)).card *
            (seamScaleM * seamScaleM) := by
          simpa [Finset.sum_const, smul_eq_mul] using hle_sum
      _ ≤ 2 ^ d * (seamScaleM * seamScaleM) := Nat.mul_le_mul_right _ hcard
  have hcomb_lt : ∀ k, comb k < seamBaseB := fun k ↦ by
    have hp2 : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hd
    have hlt : 2 * 2 ^ 10 * (seamScaleM * seamScaleM) < seamBaseB := by
      rw [seamScaleM_def, seamBaseB_def]; norm_num
    refine lt_of_le_of_lt ?_ hlt
    simp only [comb]
    split_ifs
    · calc 2 * conv1 k
          ≤ 2 * (2 ^ d * (seamScaleM * seamScaleM)) := Nat.mul_le_mul_left 2 (hconv1_le k)
        _ ≤ 2 * (2 ^ 10 * (seamScaleM * seamScaleM)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hp2)
        _ = 2 * 2 ^ 10 * (seamScaleM * seamScaleM) := by ring
    · calc conv1 k + conv2 k
          ≤ 2 ^ d * (seamScaleM * seamScaleM) + 2 ^ d * (seamScaleM * seamScaleM) :=
            Nat.add_le_add (hconv1_le k) (hconv2_le k)
        _ = 2 * (2 ^ d * (seamScaleM * seamScaleM)) := by ring
        _ ≤ 2 * 2 ^ 10 * (seamScaleM * seamScaleM) := by nlinarith
  refine ⟨fun k _ ↦ hcomb_lt (2 ^ d + k), ?_⟩
  have hpoly :
      (if mult = 2 then 2 * ((∑ i ∈ Finset.range (2 ^ d), a i * seamBaseB ^ i) *
          (∑ j ∈ Finset.range (2 ^ (d + 1)), b j * seamBaseB ^ j))
        else (∑ i ∈ Finset.range (2 ^ d), a i * seamBaseB ^ i) *
            (∑ j ∈ Finset.range (2 ^ (d + 1)), b j * seamBaseB ^ j) +
          (∑ j ∈ Finset.range (2 ^ (d + 1)), c2 j * seamBaseB ^ j) *
            (∑ i ∈ Finset.range (2 ^ d), d2 i * seamBaseB ^ i)) =
      ∑ k ∈ Finset.range (2 ^ d + 2 ^ (d + 1)), comb k * seamBaseB ^ k := by
    rw [poly_mul_eq_sum_conv (2 ^ d) (2 ^ (d + 1)) seamBaseB a b,
      poly_mul_eq_sum_conv (2 ^ (d + 1)) (2 ^ d) seamBaseB c2 d2,
      add_comm (2 ^ (d + 1)) (2 ^ d)]
    split_ifs with hm2
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [comb, hm2, ↓reduceIte]; ring
    · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [comb, hm2, ↓reduceIte]; ring
  rw [hpoly]
  have hsplit3 :
      ∑ k ∈ Finset.range (2 ^ d + 2 ^ (d + 1)), comb k * seamBaseB ^ k =
        (∑ k ∈ Finset.range (2 ^ d), comb k * seamBaseB ^ k) +
          seamBaseB ^ (2 ^ d) *
            ((∑ m ∈ Finset.range (2 ^ d), comb (2 ^ d + m) * seamBaseB ^ m) +
              seamBaseB ^ (2 ^ d) *
                (∑ r ∈ Finset.range (2 ^ d), comb (2 ^ d + 2 ^ d + r) * seamBaseB ^ r)) := by
    rw [Finset.sum_range_add]
    congr 1
    rw [pow_succ', two_mul, Finset.sum_range_add, mul_add]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by
        rw [show 2 ^ d + (2 ^ d + r) = 2 ^ d + 2 ^ d + r by omega, pow_add, pow_add]; ring
  rw [hsplit3, Nat.add_mul_div_left _ _ (pow_pos hB_pos _),
    Nat.div_eq_of_lt (sum_base_lt_pow hB_pos comb fun k _ ↦ hcomb_lt k), zero_add,
    Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (sum_base_lt_pow hB_pos (fun m ↦ comb (2 ^ d + m)) fun m _ ↦ hcomb_lt _)]

theorem conv2_eq_conv1_symm (d : ℕ) (a b : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range (2 ^ (d + 1)), if j ≤ k ∧ k - j < 2 ^ d then b j * a (k - j) else 0) =
      ∑ i ∈ Finset.range (2 ^ d), if i ≤ k ∧ k - i < 2 ^ (d + 1) then a i * b (k - i) else 0 := by
  rw [← Finset.sum_filter (p := fun j ↦ j ≤ k ∧ k - j < 2 ^ d),
    ← Finset.sum_filter (p := fun i ↦ i ≤ k ∧ k - i < 2 ^ (d + 1))]
  refine Finset.sum_nbij (fun j ↦ k - j)
    (fun j hj ↦ by
      obtain ⟨hj1, hjk, hkj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj, by omega, by
        rw [Nat.sub_sub_self hjk]; exact Finset.mem_range.mp hj1⟩)
    (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2.1
      have h2 := (Finset.mem_filter.mp hj₂).2.1
      dsimp only at hEq; omega)
    (fun i hi ↦ by
      obtain ⟨hi1, hik, hki⟩ := Finset.mem_filter.mp hi
      exact ⟨k - i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki,
        by omega, by rw [Nat.sub_sub_self hik]; exact Finset.mem_range.mp hi1⟩),
        by dsimp only; omega⟩)
    (fun j hj ↦ by
      have hjk := (Finset.mem_filter.mp hj).2.1
      rw [Nat.sub_sub_self hjk]; ring)

end Papers.arxiv_2609_26134
