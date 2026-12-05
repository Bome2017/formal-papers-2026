module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22538.TwoCenterJacobi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Node–Edge and Parity-Model Decomposition of Two-Center Ball Intersections

This module proves the exact one-coordinate splitting identity
`c_t^{(Q)}(m + 1, s + 1) = 2 c_{t, t - 1}^{(Q)}(m, s) + (Q - 2) c_{t - 1}^{(Q)}(m, s)`,
the node–edge–interior decomposition into `nodeN11`, `edgeN10`, and `twoBallInter Q m (t - 1) s`,
and the elementary combinatorial shift inequalities used to bound `c_t(n, s + 1) / c_t(n, s)`.

## Main results

* `Papers.arxiv_2606_22538.twoBallInter_succ_s_eq`
* `Papers.arxiv_2606_22538.twoBallInter_node_edge_decomp`
* `Papers.arxiv_2606_22538.twoBallInter_ratio_of_gamma_delta`
-/

public section

namespace Papers.arxiv_2606_22538

open Finset

/-! ### 4. Node–Edge and Parity-Model Decomposition of `c_t(n, s + 1) / c_t(n, s)` -/

section NodeEdgeDecomposition

/-- One-coordinate splitting identity for `twoBallInter` at separation `s + 1`:
for `2 ≤ Q`, `1 ≤ t`, `s ≤ m`,
`c_t^{(Q)}(m + 1, s + 1) = 2 * c_{t, t - 1}^{(Q)}(m, s) + (Q - 2) * c_{t - 1}^{(Q)}(m, s)`. -/
theorem twoBallInter_succ_s_eq {Q m t s : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (hsm : s ≤ m) :
    twoBallInter Q (m + 1) t (s + 1) =
      2 * twoBallInterAsym Q m t (t - 1) s + (Q - 2) * twoBallInter Q m (t - 1) s := by
  classical
  have : NeZero Q := ⟨by omega⟩
  have h1ne0 : (1 : ZMod Q) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : Q ≠ 1)] at hval
    exact one_ne_zero hval
  let y : Fin (m + 1) → ZMod Q := fun i ↦ if i.val < s ∨ i = Fin.last m then 1 else 0
  let y' : Fin m → ZMod Q := fun i ↦ if i.val < s then 1 else 0
  have hy_dist : hammingDist (0 : Fin (m + 1) → ZMod Q) y = s + 1 := by
    rw [hammingDist_zero_left, hammingNorm]
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦ y i ≠ 0) =
        insert (Fin.last m) (Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < s) := by
      ext i
      by_cases h1 : i.val < s <;> by_cases h2 : i = Fin.last m <;> simp [y, h1ne0, h1, h2]
    rw [hfilt, Finset.card_insert_of_notMem (by simp; omega)]
    have hbij : (Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < s).card =
        (Finset.range s).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩, by
          rw [Finset.mem_range] at hk; simp [hk], rfl⟩)
    rw [hbij, Finset.card_range, add_comm]
  have hy'_dist : hammingDist (0 : Fin m → ZMod Q) y' = s := by
    rw [hammingDist_zero_left, hammingNorm]
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ y' i ≠ 0) =
        Finset.univ.filter fun i : Fin m ↦ i.val < s := by ext i; simp [y', h1ne0]
    rw [hfilt]
    have hbij : (Finset.univ.filter fun i : Fin m ↦ i.val < s).card = (Finset.range s).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩, by
          rw [Finset.mem_range] at hk; simp [hk], rfl⟩)
    rw [hbij, Finset.card_range]
  have hLHS : twoBallInter Q (m + 1) t (s + 1) =
      (TauCeti.hammingBall (0 : Fin (m + 1) → ZMod Q) t ∩ TauCeti.hammingBall y t).card := by
    rw [card_inter_hammingBall_eq_twoBallInter, Fintype.card_fin, ZMod.card, hy_dist]
  rw [hLHS]
  -- Partition `B(0, t) ∩ B(y, t)` by the last coordinate `c = z (Fin.last m)`
  let I := TauCeti.hammingBall (0 : Fin (m + 1) → ZMod Q) t ∩ TauCeti.hammingBall y t
  have hpart : I.card = ∑ c : ZMod Q, (I.filter fun z ↦ z (Fin.last m) = c).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext z; simp
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
      exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  rw [hpart]
  -- Compute the distance decomposition for `Fin.snoc z' c`
  have hdist_snoc : ∀ (z' : Fin m → ZMod Q) (c : ZMod Q),
      hammingDist (0 : Fin (m + 1) → ZMod Q) (Fin.snoc z' c) =
        hammingDist (0 : Fin m → ZMod Q) z' + (if c = 0 then 0 else 1) ∧
      hammingDist y (Fin.snoc z' c) =
        hammingDist y' z' + (if c = 1 then 0 else 1) := by
    intro z' c
    have hsplit : ∀ (u : Fin (m + 1) → ZMod Q),
        hammingDist u (Fin.snoc z' c) =
          hammingDist (Fin.init u) z' + (if u (Fin.last m) = c then 0 else 1) := by
      intro u
      simp only [hammingDist]
      have hcard_eq : (Finset.univ.filter fun i : Fin (m + 1) ↦
            u i ≠ (Fin.snoc z' c : Fin (m + 1) → ZMod Q) i).card =
          ((Finset.univ.filter fun i : Fin m ↦ Fin.init u i ≠ z' i).map
            Fin.castSuccEmb).card +
          (if u (Fin.last m) = c then 0 else 1) := by
        have hset : (Finset.univ.filter fun i : Fin (m + 1) ↦
              u i ≠ (Fin.snoc z' c : Fin (m + 1) → ZMod Q) i) =
            (if u (Fin.last m) = c then ∅ else {Fin.last m}) ∪
            (Finset.univ.filter fun i : Fin m ↦ Fin.init u i ≠ z' i).map
              Fin.castSuccEmb := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last,
              and_false, exists_false, or_false]
            split_ifs with h <;> simp [h]
          · intro j
            simp only [Fin.snoc_castSucc, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
              exists_eq_right]
            split_ifs <;> simp [Fin.castSucc_ne_last, Fin.init_def]
        rw [hset, Finset.card_union_of_disjoint]
        · split_ifs <;> simp [add_comm]
        · split_ifs
          · exact Finset.disjoint_empty_left _
          · simp [Fin.castSucc_ne_last]
      rw [hcard_eq, Finset.card_map]
    have h0_init : Fin.init (0 : Fin (m + 1) → ZMod Q) = 0 := by ext i; rfl
    have hy_init : Fin.init y = y' := by
      ext i
      simp [Fin.init_def, y, y', Fin.castSucc_ne_last]
    have hy_last : y (Fin.last m) = 1 := by simp [y]
    have h1 := hsplit 0
    have h2 := hsplit y
    rw [h0_init] at h1
    rw [hy_init, hy_last] at h2
    simp only [Pi.zero_apply, eq_comm (a := (0 : ZMod Q)), eq_comm (a := (1 : ZMod Q))] at h1 h2
    exact ⟨h1, h2⟩
  -- Fiber cardinality for each `c : ZMod Q`
  have hfiber : ∀ c : ZMod Q,
      (I.filter fun z ↦ z (Fin.last m) = c).card =
        if c = 0 then twoBallInterAsym Q m t (t - 1) s
        else if c = 1 then twoBallInterAsym Q m (t - 1) t s
        else twoBallInter Q m (t - 1) s := by
    intro c
    have hbij : ∀ (t₁ t₂ : ℕ),
        (∀ z' : Fin m → ZMod Q,
          (Fin.snoc z' c ∈ I ↔ z' ∈ TauCeti.hammingBall (0 : Fin m → ZMod Q) t₁ ∩
            TauCeti.hammingBall y' t₂)) →
        (I.filter fun z ↦ z (Fin.last m) = c).card = twoBallInterAsym Q m t₁ t₂ s := by
      intro t₁ t₂ hiff
      have hEq := card_inter_hammingBall_eq_twoBallInterAsym (0 : Fin m → ZMod Q) y' t₁ t₂
      rw [Fintype.card_fin, ZMod.card, hy'_dist] at hEq
      rw [← hEq]
      refine Finset.card_bij (fun z _ ↦ Fin.init z) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_)
        (fun z' hz' ↦ ?_)
      · rw [Finset.mem_filter] at hz
        have hsnoc : Fin.snoc (Fin.init z) c = z := by rw [← hz.2, Fin.snoc_init_self]
        exact (hiff (Fin.init z)).mp (hsnoc.symm ▸ hz.1)
      · rw [Finset.mem_filter] at hz₁ hz₂
        rw [← Fin.snoc_init_self z₁, ← Fin.snoc_init_self z₂, hz₁.2, hz₂.2, h]
      · refine ⟨Fin.snoc z' c, ?_, by simp⟩
        rw [Finset.mem_filter]
        exact ⟨(hiff z').mpr hz', by simp⟩
    split_ifs with hc0 hc1
    · subst hc0
      refine hbij t (t - 1) fun z' ↦ ?_
      have hd := hdist_snoc z' 0
      simp only [I, Finset.mem_inter, TauCeti.mem_hammingBall, hd.1, hd.2, ↓reduceIte,
        h1ne0.symm, add_zero]
      omega
    · subst hc1
      refine hbij (t - 1) t fun z' ↦ ?_
      have hd := hdist_snoc z' 1
      simp only [I, Finset.mem_inter, TauCeti.mem_hammingBall, hd.1, hd.2, hc0, ↓reduceIte,
        add_zero]
      omega
    · exact hbij (t - 1) (t - 1) fun z' ↦ by
        have hd := hdist_snoc z' c
        simp only [I, Finset.mem_inter, TauCeti.mem_hammingBall, hd.1, hd.2, hc0, hc1, ↓reduceIte]
        omega
  simp_rw [hfiber, twoBallInterAsym_comm Q m (t - 1) t s]
  -- Evaluate the sum over `c : ZMod Q`
  have hsum_0 := Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod Q)))
    (f := fun c ↦ if c = 0 then twoBallInterAsym Q m t (t - 1) s
      else if c = 1 then twoBallInterAsym Q m t (t - 1) s else twoBallInter Q m (t - 1) s)
    (a := (0 : ZMod Q)) (Finset.mem_univ 0)
  rw [← hsum_0]; simp only [↓reduceIte]
  have h1mem : (1 : ZMod Q) ∈ (Finset.univ : Finset (ZMod Q)).erase 0 :=
    Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ 1⟩
  have hsum_1 := Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod Q)).erase 0)
    (f := fun c ↦ if c = 0 then twoBallInterAsym Q m t (t - 1) s
      else if c = 1 then twoBallInterAsym Q m t (t - 1) s else twoBallInter Q m (t - 1) s)
    (a := (1 : ZMod Q)) h1mem
  rw [← hsum_1]; simp only [h1ne0, ↓reduceIte]
  have hrest : ∑ c ∈ ((Finset.univ : Finset (ZMod Q)).erase 0).erase 1,
      (if c = 0 then twoBallInterAsym Q m t (t - 1) s
       else if c = 1 then twoBallInterAsym Q m t (t - 1) s else twoBallInter Q m (t - 1) s) =
      (Q - 2) * twoBallInter Q m (t - 1) s := by
    have hconst : ∀ c ∈ ((Finset.univ : Finset (ZMod Q)).erase 0).erase 1,
        (if c = 0 then twoBallInterAsym Q m t (t - 1) s
         else if c = 1 then twoBallInterAsym Q m t (t - 1) s else twoBallInter Q m (t - 1) s) =
        twoBallInter Q m (t - 1) s := fun c hc ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hc
      simp only [hc.2.1, hc.1, ↓reduceIte]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem h1mem,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card, smul_eq_mul,
      Nat.sub_sub]
  rw [hrest]
  ring

/-- Weight of a `(a, b)` shell on the `s` differing coordinates. -/
@[expose] def shellW (Q s a b : ℕ) : ℕ :=
  s.choose a * (s - a).choose b * (Q - 2) ^ (s - a - b)

/-- Explicit multinomial product formula for `shellW`. -/
theorem shellW_eq_choose_mul (Q s a b : ℕ) :
    shellW Q s a b = s.choose a * (s - a).choose b * (Q - 2) ^ (s - a - b) :=
  rfl

private lemma choose_mul_eq {n a b : ℕ} (hab : a + b ≤ n) :
    n.choose a * (n - a).choose b = n.choose (a + b) * (a + b).choose a := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ n - a by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial hab
  have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h4
  rw [show n - a - b = n - (a + b) by omega] at h2
  have hpos : 0 < a.factorial * b.factorial * (n - (a + b)).factorial * (n - a).factorial *
      (a + b).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc n.choose a * (n - a).choose b *
          (a.factorial * b.factorial * (n - (a + b)).factorial * (n - a).factorial *
            (a + b).factorial)
      = (n.choose a * a.factorial * (n - a).factorial) *
          ((n - a).choose b * b.factorial * (n - (a + b)).factorial) * (a + b).factorial := by
        ring
    _ = n.factorial * (n - a).factorial * (a + b).factorial := by rw [h1, h2]
    _ = (n.choose (a + b) * (a + b).factorial * (n - (a + b)).factorial) *
          ((a + b).choose a * a.factorial * b.factorial) * (n - a).factorial := by
        rw [h3, h4]; ring
    _ = n.choose (a + b) * (a + b).choose a *
          (a.factorial * b.factorial * (n - (a + b)).factorial * (n - a).factorial *
            (a + b).factorial) := by ring

private lemma succ_mul_choose_eq' (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    rw [Nat.succ_sub_succ] at h2
    have hpos : 0 < k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (n + 1) * n.choose k * (k.factorial * (n - k).factorial)
        = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
      _ = (n + 1) * n.factorial := by rw [h1]
      _ = (n + 1).factorial := (Nat.factorial_succ n).symm
      _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
      _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by
          rw [Nat.factorial_succ]
      _ = (n + 1).choose (k + 1) * (k + 1) * (k.factorial * (n - k).factorial) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; ring

private lemma shellW_comm (Q s a b : ℕ) (hab : a + b ≤ s) :
    shellW Q s a b = shellW Q s b a := by
  unfold shellW
  have h1 := choose_mul_eq hab
  have h2 := choose_mul_eq (show b + a ≤ s by omega)
  rw [show b + a = a + b by omega] at h2
  have hsym : (a + b).choose a = (a + b).choose b := by
    conv_lhs => rw [← Nat.choose_symm (Nat.le_add_right a b), Nat.add_sub_cancel_left]
  rw [h1, h2, hsym, show s - a - b = s - b - a by omega]

/-- Diagonal-offset boundary term $T_d(a) = W(a, a + d) M_{t + a - s}$. -/
@[expose] def diagT (Q m t s d a : ℕ) : ℝ :=
  if 2 * a + d ≤ s ∧ s ≤ t + a then
    (shellW Q s a (a + d) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ)
  else 0

/-- Explicit piecewise formula for `diagT`. -/
theorem diagT_eq_ite (Q m t s d a : ℕ) :
    diagT Q m t s d a =
      if 2 * a + d ≤ s ∧ s ≤ t + a then
        (shellW Q s a (a + d) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ)
      else 0 :=
  rfl

/-- Nonnegativity of `diagT`. -/
theorem diagT_nonneg (Q m t s d a : ℕ) : 0 ≤ diagT Q m t s d a := by
  unfold diagT; split_ifs <;> positivity

/-- Diagonal node sum $N_{11} = \sum_a T_0(a)$. -/
@[expose] def nodeN11 (Q m t s : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (s + 1), diagT Q m t s 0 a

/-- Sum expansion of `nodeN11`. -/
theorem nodeN11_eq_sum (Q m t s : ℕ) :
    nodeN11 Q m t s = ∑ a ∈ Finset.range (s + 1), diagT Q m t s 0 a :=
  rfl

/-- Off-diagonal edge sum $N_{10} = \sum_{d \ge 1} \sum_a T_d(a)$. -/
@[expose] def edgeN10 (Q m t s : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico 1 (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a

/-- Double-sum expansion of `edgeN10`. -/
theorem edgeN10_eq_sum (Q m t s : ℕ) :
    edgeN10 Q m t s =
      ∑ d ∈ Finset.Ico 1 (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a :=
  rfl

/-- Nonnegativity of `nodeN11`. -/
theorem nodeN11_nonneg (Q m t s : ℕ) : 0 ≤ nodeN11 Q m t s :=
  Finset.sum_nonneg fun _ _ ↦ diagT_nonneg _ _ _ _ _ _

/-- Nonnegativity of `edgeN10`. -/
theorem edgeN10_nonneg (Q m t s : ℕ) : 0 ≤ edgeN10 Q m t s :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ diagT_nonneg _ _ _ _ _ _

/-- Exact node–edge–interior decomposition of `c_t(m+1, s)` and `c_t(m+1, s+1)`. -/
theorem twoBallInter_node_edge_decomp {Q m t s : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t)
    (hsm : s ≤ m) :
    (twoBallInter Q (m + 1) t s : ℝ) =
      nodeN11 Q m t s + 2 * edgeN10 Q m t s + (Q : ℝ) * (twoBallInter Q m (t - 1) s : ℝ) ∧
    (twoBallInter Q (m + 1) t (s + 1) : ℝ) =
      2 * edgeN10 Q m t s + (Q : ℝ) * (twoBallInter Q m (t - 1) s : ℝ) := by
  -- Express `c_{t, t-1}(m, s) - c_{t-1, t-1}(m, s) = edgeN10` and
  -- `c_{t, t}(m, s) - c_{t, t-1}(m, s) = nodeN11 + edgeN10`
  have hN10_eq : (twoBallInterAsym Q m t (t - 1) s : ℝ) -
      (twoBallInter Q m (t - 1) s : ℝ) = edgeN10 Q m t s := by
    have hdiff : (twoBallInterAsym Q m t (t - 1) s : ℝ) - (twoBallInter Q m (t - 1) s : ℝ) =
        ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
          if a < b ∧ s ≤ t + a then
            (shellW Q s a b : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ)
          else 0 := by
      simp only [twoBallInter_eq_asym, twoBallInterAsym_eq_sum, Nat.cast_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.mem_range] at ha hb
      by_cases hab : a < b
      · by_cases hta : s ≤ t + a
        · have h1 : s ≤ t + a ∧ s ≤ t - 1 + b := by omega
          by_cases h0 : s ≤ t - 1 + a ∧ s ≤ t - 1 + b
          · simp only [h1, h0, hab, and_self, ↓reduceIte, Nat.cast_mul, shellW]
            have hm1 : min (t + a - s) (t - 1 + b - s) = t + a - s := by omega
            have hm0 : min (t - 1 + a - s) (t - 1 + b - s) = t + a - s - 1 := by omega
            have hpos : 1 ≤ t + a - s := by omega
            rw [hm1, hm0]
            have hVs : TauCeti.hammingBallVolume Q (m - s) (t + a - s) =
                TauCeti.hammingBallVolume Q (m - s) (t + a - s - 1) +
                  TauCeti.hammingSphereVolume Q (m - s) (t + a - s) := by
              conv_lhs => rw [show t + a - s = (t + a - s - 1) + 1 by omega,
                TauCeti.hammingBallVolume_succ, show t + a - s - 1 + 1 = t + a - s by omega]
            rw [hVs, Nat.cast_add]; ring
          · have h0a : ¬ s ≤ t - 1 + a := by omega
            simp only [h1, h0a, false_and, hab, and_self, ↓reduceIte, Nat.cast_mul, Nat.cast_zero,
              sub_zero, shellW]
            have hm1 : min (t + a - s) (t - 1 + b - s) = 0 := by omega
            have h0eq : t + a - s = 0 := by omega
            rw [hm1, h0eq]; simp
        · have h0 : ¬ (s ≤ t - 1 + a ∧ s ≤ t - 1 + b) := by omega
          simp [h0, hta]
      · by_cases h0 : s ≤ t - 1 + a ∧ s ≤ t - 1 + b
        · have h1 : s ≤ t + a ∧ s ≤ t - 1 + b := by omega
          have hm : min (t + a - s) (t - 1 + b - s) = min (t - 1 + a - s) (t - 1 + b - s) := by
            omega
          simp [h1, h0, hm, hab]
        · have h1 : ¬ (s ≤ t + a ∧ s ≤ t - 1 + b) := by omega
          simp [h1, h0, hab]
    rw [hdiff, edgeN10, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    -- Reindex b > a as b = a + d with d ∈ Ico 1 (s + 1)
    unfold diagT
    simp_rw [ite_and]
    rw [← Finset.sum_filter (p := fun b ↦ a < b),
      ← Finset.sum_filter (p := fun d ↦ 2 * a + d ≤ s)]
    refine Finset.sum_bij (fun b _ ↦ b - a) (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
      (fun d hd ↦ ?_) (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_range] at hb₁ hb₂; omega
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hd
      exact ⟨a + d, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hb
      have h2 : a + (b - a) = b := by omega
      simp [h2]
  have hN11_eq : (twoBallInter Q m t s : ℝ) -
      (twoBallInterAsym Q m t (t - 1) s : ℝ) = nodeN11 Q m t s + edgeN10 Q m t s := by
    -- Termwise difference `c_{t, t} - c_{t, t-1}`: vanishes for `a < b`, gives `diagT 0` on
    -- `a = b`, and is symmetric to `edgeN10` on `b < a`.
    have hdiff : (twoBallInter Q m t s : ℝ) - (twoBallInterAsym Q m t (t - 1) s : ℝ) =
        (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
          if a = b ∧ s ≤ t + a then
            (shellW Q s a b : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ)
          else 0) +
        (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
          if b < a ∧ s ≤ t + b then
            (shellW Q s a b : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t + b - s) : ℝ)
          else 0) := by
      simp only [twoBallInter_eq_asym, twoBallInterAsym_eq_sum, Nat.cast_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.mem_range] at ha hb
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hiff : (s ≤ t + a ∧ s ≤ t + b) ↔ (s ≤ t + a ∧ s ≤ t - 1 + b) := by omega
        by_cases hc : s ≤ t + a ∧ s ≤ t + b
        · have hc' := hiff.mp hc
          have hm : min (t + a - s) (t + b - s) = min (t + a - s) (t - 1 + b - s) := by omega
          simp [hc, hc', hm, ne_of_lt hab, not_lt.mpr (le_of_lt hab)]
        · have hc' : ¬ (s ≤ t + a ∧ s ≤ t - 1 + b) := mt hiff.mpr hc
          simp [hc, hc', ne_of_lt hab, not_lt.mpr (le_of_lt hab)]
      · by_cases hta : s ≤ t + a
        · by_cases h0 : s ≤ t - 1 + a
          · simp only [hta, h0, and_self, lt_self_iff_false, false_and, ↓reduceIte, add_zero,
              min_self, Nat.cast_mul, shellW]
            have hm0 : min (t + a - s) (t - 1 + a - s) = t + a - s - 1 := by omega
            rw [hm0]
            have hVs : TauCeti.hammingBallVolume Q (m - s) (t + a - s) =
                TauCeti.hammingBallVolume Q (m - s) (t + a - s - 1) +
                  TauCeti.hammingSphereVolume Q (m - s) (t + a - s) := by
              conv_lhs => rw [show t + a - s = (t + a - s - 1) + 1 by omega,
                TauCeti.hammingBallVolume_succ, show t + a - s - 1 + 1 = t + a - s by omega]
            rw [hVs, Nat.cast_add]; ring
          · simp only [hta, h0, and_self, and_false, lt_self_iff_false, false_and, ↓reduceIte,
              add_zero, sub_zero, min_self, Nat.cast_mul, Nat.cast_zero, shellW]
            have h0eq : t + a - s = 0 := by omega
            rw [h0eq]; simp
        · simp [hta]
      · by_cases htb : s ≤ t + b
        · have h1 : s ≤ t + a ∧ s ≤ t + b := by omega
          by_cases h0 : s ≤ t - 1 + b
          · have h0' : s ≤ t + a ∧ s ≤ t - 1 + b := by omega
            simp only [h1, h0', hba, ne_of_gt hba, false_and, and_self, ↓reduceIte, zero_add,
              Nat.cast_mul, shellW]
            have hm1 : min (t + a - s) (t + b - s) = t + b - s := by omega
            have hm0 : min (t + a - s) (t - 1 + b - s) = t + b - s - 1 := by omega
            rw [hm1, hm0]
            have hVs : TauCeti.hammingBallVolume Q (m - s) (t + b - s) =
                TauCeti.hammingBallVolume Q (m - s) (t + b - s - 1) +
                  TauCeti.hammingSphereVolume Q (m - s) (t + b - s) := by
              conv_lhs => rw [show t + b - s = (t + b - s - 1) + 1 by omega,
                TauCeti.hammingBallVolume_succ, show t + b - s - 1 + 1 = t + b - s by omega]
            rw [hVs, Nat.cast_add]; ring
          · simp only [h1, h0, and_false, hba, ne_of_gt hba, false_and, and_self, ↓reduceIte,
              zero_add, sub_zero, Nat.cast_mul, Nat.cast_zero, shellW]
            have hm1 : min (t + a - s) (t + b - s) = 0 := by omega
            have h0eq : t + b - s = 0 := by omega
            rw [hm1, h0eq]; simp
        · have h0 : ¬ (s ≤ t + a ∧ s ≤ t - 1 + b) := by omega
          simp [h0, ne_of_gt hba, htb]
    rw [hdiff]
    congr 1
    · unfold nodeN11
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_range] at ha
      unfold diagT
      by_cases h2a : 2 * a ≤ s
      · rw [Finset.sum_eq_single a]
        · simp [h2a]
        · intro b _ hba; simp [hba.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [show ¬(2 * a + 0 ≤ s ∧ s ≤ t + a) by omega, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rw [Finset.mem_range] at hb
        simp only [show ¬(a = b ∧ s ≤ t + a) by omega, ↓reduceIte]
    · -- Swap `(a, b)` in the second sum to match `edgeN10`
      rw [Finset.sum_sigma', edgeN10, Finset.sum_comm]
      have hedge_sigma : (∑ a ∈ Finset.range (s + 1), ∑ d ∈ Finset.Ico 1 (s + 1),
          diagT Q m t s d a) =
          ∑ p ∈ (Finset.range (s + 1)).sigma (fun a ↦ Finset.range (s - a + 1)),
            if p.1 < p.2 ∧ s ≤ t + p.1 then
              (shellW Q s p.1 p.2 : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t + p.1 - s) : ℝ)
            else 0 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_range] at ha
        unfold diagT
        simp_rw [ite_and]
        rw [← Finset.sum_filter (p := fun d ↦ 2 * a + d ≤ s),
          ← Finset.sum_filter (p := fun b ↦ a < b)]
        refine Finset.sum_bij (fun d _ ↦ a + d) (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ by omega)
          (fun b hb ↦ ?_) (fun d hd ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hd ⊢; omega
        · simp only [Finset.mem_filter, Finset.mem_range] at hb
          exact ⟨b - a, by simp only [Finset.mem_filter, Finset.mem_Ico]; omega, by omega⟩
        · rfl
      rw [hedge_sigma]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun q hq ↦ ⟨⟨q.2, q.1⟩, ?_, rfl⟩) (fun p hp ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp
        rw [shellW_comm Q s p.1 p.2 (by omega)]
  have h1 : (twoBallInter Q (m + 1) t s : ℝ) =
      (twoBallInter Q m t s : ℝ) + ((Q : ℝ) - 1) * (twoBallInter Q m (t - 1) s : ℝ) := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [twoBallInter_succ_n hsm, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
    simp
  have h2 : (twoBallInter Q (m + 1) t (s + 1) : ℝ) =
      2 * (twoBallInterAsym Q m t (t - 1) s : ℝ) +
        ((Q : ℝ) - 2) * (twoBallInter Q m (t - 1) s : ℝ) := by
    rw [twoBallInter_succ_s_eq hQ ht hsm, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hQ]
    push_cast; ring
  constructor <;> linarith

/-- Ratio reduction from `(γ, δ)` bounds on `edgeN10` and `N00`. -/
theorem twoBallInter_ratio_of_gamma_delta {Q m t s : ℕ} {γ δ : ℝ}
    (hQ : 2 ≤ Q) (ht : 1 ≤ t) (hsm : s ≤ m) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hpos : 0 < (twoBallInter Q (m + 1) t s : ℝ))
    (h10 : 2 * edgeN10 Q m t s ≤ γ * nodeN11 Q m t s)
    (h00 : (Q : ℝ) * (twoBallInter Q m (t - 1) s : ℝ) ≤
      δ * (nodeN11 Q m t s + 2 * edgeN10 Q m t s)) :
    (twoBallInter Q (m + 1) t (s + 1) : ℝ) / (twoBallInter Q (m + 1) t s : ℝ) ≤
      1 - 1 / ((1 + γ) * (1 + δ)) := by
  obtain ⟨hden, hnum⟩ := twoBallInter_node_edge_decomp hQ ht hsm
  have h11_nn := nodeN11_nonneg Q m t s
  have h10_nn := edgeN10_nonneg Q m t s
  have htot : (twoBallInter Q (m + 1) t s : ℝ) ≤ (1 + γ) * (1 + δ) * nodeN11 Q m t s := by
    calc (twoBallInter Q (m + 1) t s : ℝ)
        = (nodeN11 Q m t s + 2 * edgeN10 Q m t s) +
            (Q : ℝ) * (twoBallInter Q m (t - 1) s : ℝ) := by linarith
      _ ≤ (1 + δ) * (nodeN11 Q m t s + 2 * edgeN10 Q m t s) := by linarith
      _ ≤ (1 + δ) * ((1 + γ) * nodeN11 Q m t s) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (1 + γ) * (1 + δ) * nodeN11 Q m t s := by ring
  have hgd_pos : 0 < (1 + γ) * (1 + δ) := mul_pos (by linarith) (by linarith)
  have h1_sub : (twoBallInter Q (m + 1) t (s + 1) : ℝ) / (twoBallInter Q (m + 1) t s : ℝ) =
      1 - nodeN11 Q m t s / (twoBallInter Q (m + 1) t s : ℝ) := by
    field_simp [hpos.ne']; linarith
  rw [h1_sub]
  have hfrac : 1 / ((1 + γ) * (1 + δ)) ≤ nodeN11 Q m t s / (twoBallInter Q (m + 1) t s : ℝ) := by
    rw [div_le_div_iff₀ hgd_pos hpos]; linarith
  linarith

-- Elementary ratio lemmas for `shellW` and `diagT`
/-- Monotonicity of `shellW` under `(a, a + d) ↦ (a + 1, a + d - 1)` for `d ≥ 2`. -/
theorem shellW_step_two {Q s a d : ℕ} (hd : 2 ≤ d) (h2ad : 2 * a + d ≤ s) :
    shellW Q s a (a + d) ≤ shellW Q s (a + 1) (a + d - 1) := by
  unfold shellW
  have hsub1 : s - a - (a + d) = s - (a + 1) - (a + d - 1) := by omega
  rw [hsub1]
  refine Nat.mul_le_mul_right _ ?_
  have h1 : s.choose a * (s - a).choose (a + d) * (a + d) =
      s.choose (a + 1) * (s - (a + 1)).choose (a + d - 1) * (a + 1) := by
    have hL := choose_mul_eq (show a + (a + d) ≤ s by omega)
    have hR := choose_mul_eq (show (a + 1) + (a + d - 1) ≤ s by omega)
    rw [show (a + 1) + (a + d - 1) = a + (a + d) by omega] at hR
    rw [hL, hR]
    have hch := Nat.choose_succ_right_eq (a + (a + d)) a
    rw [show a + (a + d) - a = a + d by omega] at hch
    calc s.choose (a + (a + d)) * (a + (a + d)).choose a * (a + d)
        = s.choose (a + (a + d)) * ((a + (a + d)).choose a * (a + d)) := by ring
      _ = s.choose (a + (a + d)) * ((a + (a + d)).choose (a + 1) * (a + 1)) := by rw [← hch]
      _ = s.choose (a + (a + d)) * (a + (a + d)).choose (a + 1) * (a + 1) := by ring
  by_contra hlt; push Not at hlt
  have h2 : s.choose (a + 1) * (s - (a + 1)).choose (a + d - 1) * (a + 1) <
      s.choose a * (s - a).choose (a + d) * (a + 1) :=
    Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have h3 : s.choose a * (s - a).choose (a + d) * (a + 1) ≤
      s.choose a * (s - a).choose (a + d) * (a + d) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private lemma shellW_step_one_sq {Q s a : ℕ} (h2a : 2 * a + 2 ≤ s) :
    (s - 2 * a - 1) * (shellW Q s a (a + 1)) ^ 2 =
      (s - 2 * a) * (shellW Q s a a * shellW Q s (a + 1) (a + 1)) := by
  unfold shellW
  have hpow : ((Q - 2) ^ (s - a - (a + 1))) ^ 2 =
      (Q - 2) ^ (s - a - a) * (Q - 2) ^ (s - (a + 1) - (a + 1)) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hch1 : (s - a).choose (a + 1) * (a + 1) = (s - a).choose a * (s - 2 * a) := by
    have h := Nat.choose_succ_right_eq (s - a) a
    rw [show s - a - a = s - 2 * a by omega] at h; exact h
  have hch2 : s.choose (a + 1) * (a + 1) = s.choose a * (s - a) := Nat.choose_succ_right_eq s a
  have hch3 : (s - a).choose (a + 1) * (s - 2 * a - 1) =
      (s - a - 1).choose (a + 1) * (s - a) := by
    have hsym1 := Nat.choose_symm (show a + 1 ≤ s - a by omega)
    have hsym2 := Nat.choose_symm (show a + 1 ≤ s - a - 1 by omega)
    rw [show s - a - (a + 1) = s - 2 * a - 1 by omega] at hsym1
    rw [show s - a - 1 - (a + 1) = s - 2 * a - 2 by omega] at hsym2
    have hsm := succ_mul_choose_eq' (s - a - 1) (s - 2 * a - 2)
    rw [show s - a - 1 + 1 = s - a by omega, show s - 2 * a - 2 + 1 = s - 2 * a - 1 by omega] at hsm
    rw [← hsym1, ← hsym2]; linarith
  have hch_main : (s - 2 * a - 1) * (s.choose a * (s - a).choose (a + 1)) ^ 2 =
      (s - 2 * a) * ((s.choose a * (s - a).choose a) *
        (s.choose (a + 1) * (s - (a + 1)).choose (a + 1))) := by
    have hpos : 0 < (a + 1) * (s - a) := Nat.mul_pos (by omega) (by omega)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hsub : s - (a + 1) = s - a - 1 := by omega
    rw [hsub]
    calc (s - 2 * a - 1) * (s.choose a * (s - a).choose (a + 1)) ^ 2 * ((a + 1) * (s - a))
        = (s.choose a * (s - a)) * ((s - a).choose (a + 1) * (a + 1)) *
            (s.choose a * ((s - a).choose (a + 1) * (s - 2 * a - 1))) := by ring
      _ = (s.choose (a + 1) * (a + 1)) * ((s - a).choose a * (s - 2 * a)) *
            (s.choose a * ((s - a - 1).choose (a + 1) * (s - a))) := by
          rw [← hch2, hch1, hch3]
      _ = (s - 2 * a) * ((s.choose a * (s - a).choose a) *
            (s.choose (a + 1) * (s - a - 1).choose (a + 1))) * ((a + 1) * (s - a)) := by ring
  calc (s - 2 * a - 1) * (s.choose a * (s - a).choose (a + 1) * (Q - 2) ^ (s - a - (a + 1))) ^ 2
      = ((s - 2 * a - 1) * (s.choose a * (s - a).choose (a + 1)) ^ 2) *
          ((Q - 2) ^ (s - a - (a + 1))) ^ 2 := by ring
    _ = ((s - 2 * a) * ((s.choose a * (s - a).choose a) *
          (s.choose (a + 1) * (s - (a + 1)).choose (a + 1)))) *
          ((Q - 2) ^ (s - a - a) * (Q - 2) ^ (s - (a + 1) - (a + 1))) := by rw [hch_main, hpow]
    _ = (s - 2 * a) * ((s.choose a * (s - a).choose a * (Q - 2) ^ (s - a - a)) *
          (s.choose (a + 1) * (s - (a + 1)).choose (a + 1) *
            (Q - 2) ^ (s - (a + 1) - (a + 1)))) := by ring

private lemma shellW_step_one_linear {Q s a : ℕ} (h2a : 2 * a + 1 ≤ s) :
    (a + 1) * (Q - 2) * shellW Q s a (a + 1) = (s - 2 * a) * shellW Q s a a := by
  unfold shellW
  have hch := Nat.choose_succ_right_eq (s - a) a
  rw [show s - a - a = s - 2 * a by omega] at hch
  have hpow : (Q - 2) * (Q - 2) ^ (s - a - (a + 1)) = (Q - 2) ^ (s - a - a) := by
    conv_rhs => rw [show s - a - a = (s - a - (a + 1)) + 1 by omega, pow_succ']
  calc (a + 1) * (Q - 2) * (s.choose a * (s - a).choose (a + 1) * (Q - 2) ^ (s - a - (a + 1)))
      = s.choose a * ((s - a).choose (a + 1) * (a + 1)) *
          ((Q - 2) * (Q - 2) ^ (s - a - (a + 1))) := by ring
    _ = s.choose a * ((s - a).choose a * (s - 2 * a)) * (Q - 2) ^ (s - a - a) := by
        rw [hch, hpow]
    _ = (s - 2 * a) * (s.choose a * (s - a).choose a * (Q - 2) ^ (s - a - a)) := by ring

/-- Exact backward-shift identity for `shellW` under `(a, b) ↦ (a - 1, b - 1)`. -/
theorem shellW_back_shift {Q s a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ s) :
    a * b * (Q - 2) ^ 2 * shellW Q s a b =
      (s - a - b + 2) * (s - a - b + 1) * shellW Q s (a - 1) (b - 1) := by
  unfold shellW
  have hpow : (Q - 2) ^ 2 * (Q - 2) ^ (s - a - b) = (Q - 2) ^ (s - (a - 1) - (b - 1)) := by
    rw [← pow_add]; congr 1; omega
  have h1 := choose_mul_eq hab
  have h2 : s.choose (a - 1) * (s - (a - 1)).choose (b - 1) =
      s.choose (a + b - 2) * (a + b - 2).choose (a - 1) := by
    have h := choose_mul_eq (show (a - 1) + (b - 1) ≤ s by omega)
    rwa [show (a - 1) + (b - 1) = a + b - 2 by omega] at h
  have hch1 : s.choose (a + b) * (a + b) * (a + b - 1) =
      s.choose (a + b - 2) * (s - a - b + 2) * (s - a - b + 1) := by
    have e1 := Nat.choose_succ_right_eq s (a + b - 1)
    have e2 := Nat.choose_succ_right_eq s (a + b - 2)
    rw [show a + b - 1 + 1 = a + b by omega, show s - (a + b - 1) = s - a - b + 1 by omega] at e1
    rw [show a + b - 2 + 1 = a + b - 1 by omega,
      show s - (a + b - 2) = s - a - b + 2 by omega] at e2
    calc s.choose (a + b) * (a + b) * (a + b - 1)
        = (s.choose (a + b - 1) * (a + b - 1)) * (s - a - b + 1) := by rw [e1]; ring
      _ = s.choose (a + b - 2) * (s - a - b + 2) * (s - a - b + 1) := by rw [e2]
  have hch2 : (a + b).choose a * a * b =
      (a + b - 2).choose (a - 1) * (a + b) * (a + b - 1) := by
    have e1 := succ_mul_choose_eq' (a + b - 1) (a - 1)
    rw [show a + b - 1 + 1 = a + b by omega, show a - 1 + 1 = a by omega] at e1
    have e2 := succ_mul_choose_eq' (a + b - 2) (b - 1)
    rw [show a + b - 2 + 1 = a + b - 1 by omega, show b - 1 + 1 = b by omega] at e2
    have hsym1 : (a + b - 1).choose (a - 1) = (a + b - 1).choose b := by
      rw [← Nat.choose_symm (show b ≤ a + b - 1 by omega), show a + b - 1 - b = a - 1 by omega]
    have hsym2 : (a + b - 2).choose (b - 1) = (a + b - 2).choose (a - 1) := by
      rw [← Nat.choose_symm (show a - 1 ≤ a + b - 2 by omega),
        show a + b - 2 - (a - 1) = b - 1 by omega]
    rw [hsym1] at e1; rw [hsym2] at e2
    calc (a + b).choose a * a * b
        = (a + b) * ((a + b - 1).choose b * b) := by rw [← e1]; ring
      _ = (a + b - 2).choose (a - 1) * (a + b) * (a + b - 1) := by rw [← e2]; ring
  have hpos : 0 < (a + b) * (a + b - 1) := Nat.mul_pos (by omega) (by omega)
  have hmain : a * b * (s.choose a * (s - a).choose b) =
      (s - a - b + 2) * (s - a - b + 1) * (s.choose (a - 1) * (s - (a - 1)).choose (b - 1)) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1, h2]
    calc a * b * (s.choose (a + b) * (a + b).choose a) * ((a + b) * (a + b - 1))
        = (s.choose (a + b) * (a + b) * (a + b - 1)) * ((a + b).choose a * a * b) := by ring
      _ = (s.choose (a + b - 2) * (s - a - b + 2) * (s - a - b + 1)) *
            ((a + b - 2).choose (a - 1) * (a + b) * (a + b - 1)) := by rw [hch1, hch2]
      _ = (s - a - b + 2) * (s - a - b + 1) *
            (s.choose (a + b - 2) * (a + b - 2).choose (a - 1)) *
            ((a + b) * (a + b - 1)) := by ring
  calc a * b * (Q - 2) ^ 2 * (s.choose a * (s - a).choose b * (Q - 2) ^ (s - a - b))
      = (a * b * (s.choose a * (s - a).choose b)) * ((Q - 2) ^ 2 * (Q - 2) ^ (s - a - b)) := by
        ring
    _ = ((s - a - b + 2) * (s - a - b + 1) *
          (s.choose (a - 1) * (s - (a - 1)).choose (b - 1))) *
          (Q - 2) ^ (s - (a - 1) - (b - 1)) := by rw [hmain, hpow]
    _ = (s - a - b + 2) * (s - a - b + 1) *
          (s.choose (a - 1) * (s - (a - 1)).choose (b - 1) *
            (Q - 2) ^ (s - (a - 1) - (b - 1))) := by ring

private lemma diagT_step_two {Q m t s d a : ℕ} (hQ : 2 ≤ Q) (hst : s < 2 * t) (hsm : s + t ≤ m) :
    let kmax := t - (s + 1) / 2
    let θmax := (kmax : ℝ) / (((m - s - kmax + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))
    diagT Q m t s (d + 2) a ≤ θmax * diagT Q m t s d (a + 1) := by
  intro kmax θmax
  unfold diagT
  by_cases h : 2 * a + (d + 2) ≤ s ∧ s ≤ t + a
  · have h' : 2 * (a + 1) + d ≤ s ∧ s ≤ t + (a + 1) := by omega
    simp only [h, h', and_self, ↓reduceIte]
    have hW : (shellW Q s a (a + (d + 2)) : ℝ) ≤ (shellW Q s (a + 1) (a + 1 + d) : ℝ) := by
      exact_mod_cast (by
        have := shellW_step_two (Q := Q) (s := s) (a := a) (d := d + 2) (by omega) h.1
        simpa [show a + (d + 2) - 1 = a + 1 + d by omega] using this)
    set k := t + (a + 1) - s
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hkkmax : k ≤ kmax := by dsimp [k, kmax]; omega
    have hkm : k ≤ m - s := by dsimp [k]; omega
    have hM := hammingSphereVolume_prev_eq (Q := Q) (m := m - s) (k := k) (by omega) hk1 hkm
    have hk_sub : k - 1 = t + a - s := by dsimp [k]; omega
    rw [hk_sub] at hM
    have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
    have hden_pos : (0 : ℝ) < ((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) := by positivity
    have hM_le : (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ) ≤
        θmax * (TauCeti.hammingSphereVolume Q (m - s) k : ℝ) := by
      have h1 : (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ) =
          ((k : ℝ) / (((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))) *
            (TauCeti.hammingSphereVolume Q (m - s) k : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']; linarith
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (sphereRatio_mono hQ hkkmax (by dsimp [kmax]; omega)) (Nat.cast_nonneg _)
    calc (shellW Q s a (a + (d + 2)) : ℝ) *
            (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ)
        ≤ (shellW Q s (a + 1) (a + 1 + d) : ℝ) *
            (θmax * (TauCeti.hammingSphereVolume Q (m - s) k : ℝ)) :=
          mul_le_mul hW hM_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = θmax * ((shellW Q s (a + 1) (a + 1 + d) : ℝ) *
            (TauCeti.hammingSphereVolume Q (m - s) k : ℝ)) := by ring
  · simp only [h, ↓reduceIte]
    have hθ_nn : 0 ≤ θmax := by
      dsimp [θmax]
      have : (0 : ℝ) < (Q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
      positivity
    split_ifs <;> positivity

/-- Parity-shift upper bound on `edgeN10` in terms of `T₁` and `nodeN11`. -/
theorem edgeN10_le_of_T1 {Q m t s : ℕ} (hQ : 2 ≤ Q) (hst : s < 2 * t) (hsm : s + t ≤ m)
    {θmax : ℝ} (hθ_eq : θmax = ((t - (s + 1) / 2 : ℕ) : ℝ) /
      (((m - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))) :
    (1 - θmax) * edgeN10 Q m t s ≤
      (∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a) + θmax * nodeN11 Q m t s := by
  have hsplit : edgeN10 Q m t s =
      (∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a) +
      ∑ d ∈ Finset.Ico 2 (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a := by
    unfold edgeN10
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [diagT]
    · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < s + 1)]
  have htail : ∑ d ∈ Finset.Ico 2 (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a ≤
      θmax * (nodeN11 Q m t s + edgeN10 Q m t s) := by
    have hθ_nn : 0 ≤ θmax := by
      rw [hθ_eq]
      have : (0 : ℝ) < (Q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
      positivity
    -- Shift d ↦ d' + 2
    have hshift : ∑ d ∈ Finset.Ico 2 (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a ≤
        ∑ d' ∈ Finset.range (s + 1),
          θmax * ∑ a ∈ Finset.range (s + 1), diagT Q m t s d' a := by
      calc ∑ d ∈ Finset.Ico 2 (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a
          = ∑ d' ∈ Finset.range (s - 1),
              ∑ a ∈ Finset.range (s + 1), diagT Q m t s (d' + 2) a := by
            refine Finset.sum_bij (fun d _ ↦ d - 2) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
              (fun d' hd' ↦ ⟨d' + 2, ?_, by omega⟩) (fun d hd ↦ ?_)
            · rw [Finset.mem_Ico] at hd; rw [Finset.mem_range]; omega
            · rw [Finset.mem_Ico] at hd₁ hd₂; omega
            · rw [Finset.mem_range] at hd'; rw [Finset.mem_Ico]; omega
            · rw [Finset.mem_Ico] at hd; rw [show d - 2 + 2 = d by omega]
        _ ≤ ∑ d' ∈ Finset.range (s - 1),
              θmax * ∑ a ∈ Finset.range (s + 1), diagT Q m t s d' a := by
            refine Finset.sum_le_sum fun d' _ ↦ ?_
            rw [Finset.mul_sum]
            have hstep : ∑ a ∈ Finset.range (s + 1), diagT Q m t s (d' + 2) a ≤
                ∑ a ∈ Finset.range (s + 1), θmax * diagT Q m t s d' (a + 1) :=
              Finset.sum_le_sum fun a _ ↦ hθ_eq ▸ diagT_step_two hQ hst hsm
            have hshift_a : ∑ a ∈ Finset.range (s + 1), θmax * diagT Q m t s d' (a + 1) ≤
                ∑ a ∈ Finset.range (s + 1), θmax * diagT Q m t s d' a := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ']
              have hzero : diagT Q m t s d' (s + 1) = 0 := by
                unfold diagT; simp only [show ¬(2 * (s + 1) + d' ≤ s ∧ s ≤ t + (s + 1)) by omega,
                  ↓reduceIte]
              rw [hzero, mul_zero, add_zero]
              linarith [mul_nonneg hθ_nn (diagT_nonneg Q m t s d' 0)]
            exact hstep.trans hshift_a
        _ ≤ ∑ d' ∈ Finset.range (s + 1),
              θmax * ∑ a ∈ Finset.range (s + 1), diagT Q m t s d' a :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ mul_nonneg hθ_nn (Finset.sum_nonneg fun _ _ ↦ diagT_nonneg _ _ _ _ _ _)
    rw [← Finset.mul_sum] at hshift
    have hsum0 : ∑ d' ∈ Finset.range (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d' a =
        nodeN11 Q m t s + edgeN10 Q m t s := by
      have hr : Finset.range (s + 1) = Finset.Ico 0 (s + 1) := Finset.range_eq_Ico _
      have hconv : ∑ d' ∈ Finset.range (s + 1), (∑ a ∈ Finset.range (s + 1), diagT Q m t s d' a) =
          ∑ d' ∈ Finset.Ico 0 (s + 1), (∑ a ∈ Finset.range (s + 1), diagT Q m t s d' a) :=
        Finset.sum_congr hr fun _ _ ↦ rfl
      rw [hconv, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos s)]
      rfl
    rw [hsum0] at hshift
    exact hshift
  linarith

/-- Parity-shift upper bound on `edgeN10` in terms of `T₁` and `T₂`. -/
theorem edgeN10_le_of_T1_T2 {Q m t s : ℕ} (hQ : 2 ≤ Q) (hst : s < 2 * t) (hsm : s + t ≤ m)
    {θmax : ℝ} (hθ_eq : θmax = ((t - (s + 1) / 2 : ℕ) : ℝ) /
      (((m - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))) :
    (1 - θmax) * edgeN10 Q m t s ≤
      (∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a) +
      (∑ a ∈ Finset.range (s + 1), diagT Q m t s 2 a) := by
  have hθ_nn : 0 ≤ θmax := by
    rw [hθ_eq]
    have : (0 : ℝ) < (Q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
    positivity
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · have hle : edgeN10 Q m t s ≤
        (∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a) +
        (∑ a ∈ Finset.range (s + 1), diagT Q m t s 2 a) := by
      unfold edgeN10
      rcases eq_or_ne s 0 with rfl | hs0
      · simp only [zero_add, le_refl, Finset.Ico_eq_empty_of_le, Finset.range_one,
          Finset.sum_singleton, Finset.sum_empty]
        exact add_nonneg (diagT_nonneg _ _ _ _ _ _) (diagT_nonneg _ _ _ _ _ _)
      · have hs1 : s = 1 := by omega
        subst hs1
        simp only [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
        linarith [Finset.sum_nonneg (s := Finset.range 2) fun a _ ↦ diagT_nonneg Q m t 1 2 a]
    nlinarith [edgeN10_nonneg Q m t s]
  · have hsplit : edgeN10 Q m t s =
        (∑ a ∈ Finset.range (s + 1), diagT Q m t s 1 a) +
        (∑ a ∈ Finset.range (s + 1), diagT Q m t s 2 a) +
        ∑ d ∈ Finset.Ico 3 (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a := by
      unfold edgeN10
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < s + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < s + 1), add_assoc]
    have htail : ∑ d ∈ Finset.Ico 3 (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a ≤
        θmax * edgeN10 Q m t s := by
      calc ∑ d ∈ Finset.Ico 3 (s + 1), ∑ a ∈ Finset.range (s + 1), diagT Q m t s d a
          = ∑ d' ∈ Finset.Ico 1 (s - 1),
              ∑ a ∈ Finset.range (s + 1), diagT Q m t s (d' + 2) a := by
            refine Finset.sum_bij (fun d _ ↦ d - 2) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
              (fun d' hd' ↦ ⟨d' + 2, ?_, by omega⟩) (fun d hd ↦ ?_)
            · rw [Finset.mem_Ico] at hd ⊢; omega
            · rw [Finset.mem_Ico] at hd₁ hd₂; omega
            · rw [Finset.mem_Ico] at hd' ⊢; omega
            · rw [Finset.mem_Ico] at hd; rw [show d - 2 + 2 = d by omega]
        _ ≤ ∑ d' ∈ Finset.Ico 1 (s - 1),
              θmax * ∑ a ∈ Finset.range (s + 1), diagT Q m t s d' a := by
            refine Finset.sum_le_sum fun d' _ ↦ ?_
            rw [Finset.mul_sum]
            have hstep : ∑ a ∈ Finset.range (s + 1), diagT Q m t s (d' + 2) a ≤
                ∑ a ∈ Finset.range (s + 1), θmax * diagT Q m t s d' (a + 1) :=
              Finset.sum_le_sum fun a _ ↦ hθ_eq ▸ diagT_step_two hQ hst hsm
            have hshift_a : ∑ a ∈ Finset.range (s + 1), θmax * diagT Q m t s d' (a + 1) ≤
                ∑ a ∈ Finset.range (s + 1), θmax * diagT Q m t s d' a := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ']
              have hzero : diagT Q m t s d' (s + 1) = 0 := by
                unfold diagT; simp only [show ¬(2 * (s + 1) + d' ≤ s ∧ s ≤ t + (s + 1)) by omega,
                  ↓reduceIte]
              rw [hzero, mul_zero, add_zero]
              linarith [mul_nonneg hθ_nn (diagT_nonneg Q m t s d' 0)]
            exact hstep.trans hshift_a
        _ ≤ ∑ d' ∈ Finset.Ico 1 (s + 1),
              θmax * ∑ a ∈ Finset.range (s + 1), diagT Q m t s d' a :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
              fun _ _ _ ↦ mul_nonneg hθ_nn (Finset.sum_nonneg fun _ _ ↦ diagT_nonneg _ _ _ _ _ _)
        _ = θmax * edgeN10 Q m t s := by rw [← Finset.mul_sum]; rfl
    linarith

/-- Geometric-series upper bound on `twoBallInter Q m (t - 1) s` by boundary shells. -/
theorem N00_le_geom_sum {Q m t s : ℕ} {θmax : ℝ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) (hst : s < 2 * t)
    (hsm : s + t ≤ m)
    (hθ_eq : θmax = ((t - (s + 1) / 2 : ℕ) : ℝ) /
      (((m - s - (t - (s + 1) / 2) + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))) :
    (1 - θmax) * (twoBallInter Q m (t - 1) s : ℝ) ≤
      (∑ a ∈ Finset.range (s + 1),
        if 2 * a ≤ s ∧ s ≤ t - 1 + a then
          (shellW Q s a a : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
        else 0) +
      2 * (∑ d ∈ Finset.Ico 1 (s + 1), ∑ a ∈ Finset.range (s + 1),
        if 2 * a + d ≤ s ∧ s ≤ t - 1 + a then
          (shellW Q s a (a + d) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
        else 0) := by
  -- Bound `V_k(m - s)` by `M_k(m - s) / (1 - θmax)` and split `(a, b)` into `a = b`, `a < b`,
  -- `b < a`.
  have h1 : (1 - θmax) * (twoBallInter Q m (t - 1) s : ℝ) ≤
      ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
        if s ≤ t - 1 + a ∧ s ≤ t - 1 + b then
          (shellW Q s a b : ℝ) *
            (TauCeti.hammingSphereVolume Q (m - s) (min (t - 1 + a - s) (t - 1 + b - s)) : ℝ)
        else 0 := by
    simp only [twoBallInter_eq_asym, twoBallInterAsym_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rw [Finset.mem_range] at ha hb
    split_ifs with hc
    · push_cast
      set k := min (t - 1 + a - s) (t - 1 + b - s)
      have hk_le : k ≤ t - (s + 1) / 2 := by dsimp [k]; omega
      have hθ_ge : (k : ℝ) / (((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤ θmax := by
        rw [hθ_eq]; exact sphereRatio_mono hQ hk_le (by omega)
      have hgeom := hammingBallVolume_le_geom hQ (by dsimp [k]; omega) hθ_ge
      have hW_nn : (0 : ℝ) ≤ (shellW Q s a b : ℝ) := Nat.cast_nonneg _
      have hW_eq : (shellW Q s a b : ℝ) =
          (s.choose a : ℝ) * ((s - a).choose b : ℝ) * ((Q - 2 : ℕ) : ℝ) ^ (s - a - b) := by
        unfold shellW; push_cast; ring
      rw [← hW_eq]
      nlinarith
    · simp
  refine h1.trans (le_of_eq ?_)
  -- Split double sum into `a = b`, `a < b`, and `b < a` (equal to `a < b` by symmetry)
  have hsplit_ab :
      (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
        if s ≤ t - 1 + a ∧ s ≤ t - 1 + b then
          (shellW Q s a b : ℝ) *
            (TauCeti.hammingSphereVolume Q (m - s) (min (t - 1 + a - s) (t - 1 + b - s)) : ℝ)
        else 0) =
      (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
        if a = b ∧ s ≤ t - 1 + a then
          (shellW Q s a a : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
        else 0) +
      (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
        if a < b ∧ s ≤ t - 1 + a then
          (shellW Q s a b : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
        else 0) +
      (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
        if b < a ∧ s ≤ t - 1 + b then
          (shellW Q s a b : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + b - s) : ℝ)
        else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with hab | rfl | hba
    · by_cases ha : s ≤ t - 1 + a
      · simp [hab, ha, show s ≤ t - 1 + b by omega, show min (t - 1 + a - s) (t - 1 + b - s) =
          t - 1 + a - s by omega, ne_of_lt hab, not_lt.mpr (le_of_lt hab)]
      · simp [hab, ha, ne_of_lt hab, not_lt.mpr (le_of_lt hab)]
    · by_cases ha : s ≤ t - 1 + a <;> simp [ha]
    · by_cases hb : s ≤ t - 1 + b
      · simp [hba, hb, show s ≤ t - 1 + a by omega, show min (t - 1 + a - s) (t - 1 + b - s) =
          t - 1 + b - s by omega, ne_of_gt hba, not_lt.mpr (le_of_lt hba)]
      · simp [hba, hb, ne_of_gt hba, not_lt.mpr (le_of_lt hba)]
  rw [hsplit_ab]
  have hdiag : (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
      if a = b ∧ s ≤ t - 1 + a then
        (shellW Q s a a : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
      else 0) =
      ∑ a ∈ Finset.range (s + 1),
        if 2 * a ≤ s ∧ s ≤ t - 1 + a then
          (shellW Q s a a : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
        else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    by_cases h2a : 2 * a ≤ s
    · rw [Finset.sum_eq_single a]
      · simp [h2a]
      · intro b _ hba; simp [hba.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [show ¬(2 * a ≤ s ∧ s ≤ t - 1 + a) by omega, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finset.mem_range] at hb
      simp only [show ¬(a = b ∧ s ≤ t - 1 + a) by omega, ↓reduceIte]
  have hoff_sym : (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
      if b < a ∧ s ≤ t - 1 + b then
        (shellW Q s a b : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + b - s) : ℝ)
      else 0) =
      ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
        if a < b ∧ s ≤ t - 1 + a then
          (shellW Q s a b : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
        else 0 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, ?_, rfl⟩) (fun p hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [shellW_comm Q s p.1 p.2 (by omega)]
  have hoff_d : (∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s - a + 1),
      if a < b ∧ s ≤ t - 1 + a then
        (shellW Q s a b : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
      else 0) =
      ∑ d ∈ Finset.Ico 1 (s + 1), ∑ a ∈ Finset.range (s + 1),
        if 2 * a + d ≤ s ∧ s ≤ t - 1 + a then
          (shellW Q s a (a + d) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t - 1 + a - s) : ℝ)
        else 0 := by
    rw [Finset.sum_comm (s := Finset.Ico 1 (s + 1))]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    simp_rw [ite_and]
    rw [← Finset.sum_filter (p := fun b ↦ a < b),
      ← Finset.sum_filter (p := fun d ↦ 2 * a + d ≤ s)]
    refine Finset.sum_bij (fun b _ ↦ b - a) (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
      (fun d hd ↦ ?_) (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_range] at hb₁ hb₂; omega
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hd
      exact ⟨a + d, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hb
      simp [show a + (b - a) = b by omega]
  rw [hdiag, hoff_sym, hoff_d]
  ring

/-- Exact quadratic edge inequality for `diagT 1 a` in terms of `diagT 0 a * diagT 0 (a + 1)`. -/
theorem diagT1_sq_le {Q m t s a : ℕ} (hQ : 2 ≤ Q) (hsm : s + t ≤ m)
    (h2a : 2 * a + 2 ≤ s) (hta : s ≤ t + a) :
    let k := t + (a + 1) - s
    let θ := (k : ℝ) / (((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1))
    (diagT Q m t s 1 a) ^ 2 ≤
      (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) * θ *
        (diagT Q m t s 0 a * diagT Q m t s 0 (a + 1)) := by
  intro k θ
  unfold diagT
  have h1 : 2 * a + 1 ≤ s := by omega
  have h2 : 2 * a ≤ s := by omega
  have h3 : 2 * (a + 1) ≤ s := by omega
  have hta' : s ≤ t + (a + 1) := by omega
  simp only [add_zero, h1, h2, h3, hta, hta', and_self, ↓reduceIte]
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
  have hden1 : (0 : ℝ) < ((s - 2 * a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden2 : (0 : ℝ) < ((m - s - k + 1 : ℕ) : ℝ) * ((Q : ℝ) - 1) := by
    have : 1 ≤ m - s - k + 1 := by dsimp [k]; omega
    positivity
  have hW_eq : ((s - 2 * a - 1 : ℕ) : ℝ) * (shellW Q s a (a + 1) : ℝ) ^ 2 =
      ((s - 2 * a : ℕ) : ℝ) * ((shellW Q s a a : ℝ) * (shellW Q s (a + 1) (a + 1) : ℝ)) := by
    exact_mod_cast shellW_step_one_sq (Q := Q) h2a
  have hM_eq := hammingSphereVolume_prev_eq (Q := Q) (m := m - s) (k := k) (by omega)
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  have hk_sub : k - 1 = t + a - s := by dsimp [k]; omega
  rw [hk_sub] at hM_eq
  have hW_div : (shellW Q s a (a + 1) : ℝ) ^ 2 =
      (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) *
        ((shellW Q s a a : ℝ) * (shellW Q s (a + 1) (a + 1) : ℝ)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hden1.ne']; linarith
  have hM_div : (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ) =
      θ * (TauCeti.hammingSphereVolume Q (m - s) k : ℝ) := by
    dsimp [θ]; rw [div_mul_eq_mul_div, eq_div_iff hden2.ne']; linarith
  have heq : ((shellW Q s a (a + 1) : ℝ) *
      (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ)) ^ 2 =
      (((s - 2 * a : ℕ) : ℝ) / ((s - 2 * a - 1 : ℕ) : ℝ)) * θ *
        (((shellW Q s a a : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) (t + a - s) : ℝ)) *
          ((shellW Q s (a + 1) (a + 1) : ℝ) * (TauCeti.hammingSphereVolume Q (m - s) k : ℝ))) := by
    rw [mul_pow, hW_div]
    conv_lhs => arg 2; rw [sq]; arg 1; rw [hM_div]
    ring
  exact le_of_eq heq

/-- Exact linear ratio bound on `diagT 1 a` in terms of `diagT 0 a`. -/
theorem diagT1_le_linear {Q m t s a : ℕ} (hQ : 3 ≤ Q) (h2a : 2 * a + 1 ≤ s) :
    diagT Q m t s 1 a ≤
      (((s - 2 * a : ℕ) : ℝ) / (((a + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2))) * diagT Q m t s 0 a := by
  unfold diagT
  by_cases hta : s ≤ t + a
  · have h2 : 2 * a ≤ s := by omega
    simp only [add_zero, h2a, h2, hta, and_self, ↓reduceIte]
    have hW : (((a + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2)) * (shellW Q s a (a + 1) : ℝ) =
        ((s - 2 * a : ℕ) : ℝ) * (shellW Q s a a : ℝ) := by
      have h := shellW_step_one_linear (Q := Q) h2a
      have hc : (((a + 1) * (Q - 2) * shellW Q s a (a + 1) : ℕ) : ℝ) =
          (((s - 2 * a) * shellW Q s a a : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 2 ≤ Q by omega),
        Nat.cast_ofNat] at hc
      linarith
    have hQ2 : (0 : ℝ) < (Q : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ; linarith
    have hden : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2) := by positivity
    have hW_div : (shellW Q s a (a + 1) : ℝ) =
        (((s - 2 * a : ℕ) : ℝ) / (((a + 1 : ℕ) : ℝ) * ((Q : ℝ) - 2))) * (shellW Q s a a : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden.ne']; linarith
    rw [hW_div]; ring_nf; exact le_rfl
  · have h1 : ¬(2 * a + 1 ≤ s ∧ s ≤ t + a) := by omega
    have h2 : ¬(2 * a + 0 ≤ s ∧ s ≤ t + a) := by omega
    simp only [h1, h2, ↓reduceIte, mul_zero]
    exact le_rfl

/-- Weighted AM–GM inequality `c ≤ α x + β y` from `c ^ 2 ≤ 4 α β x y`. -/
theorem amgm_weighted {x y c α β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsq : c ^ 2 ≤ 4 * α * β * (x * y)) :
    c ≤ α * x + β * y := by
  have h1 : (α * x - β * y) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : c ^ 2 ≤ (α * x + β * y) ^ 2 := by nlinarith
  nlinarith [add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)]

end NodeEdgeDecomposition

end Papers.arxiv_2606_22538
