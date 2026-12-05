module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22488.DenseBallSeparator

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terminal Reduction and Sparse Neighborhood Covers in $\ell_\infty^d$ (Section 2.1–2.2)

Formalization of Lemma 2.3 (`lem:terminal-reduction`, `main.tex:636-658`), the iterative terminal
reduction bound (`main.tex:670`, citing Awerbuch–Peleg 1990 Claim 3.3), and Theorem 2.2
(`thm:sparse-cover-ell-infty`, `main.tex:610-622`) under standard Lean axioms.

## Main definitions

- `CoverOutput`: output of `coverAlg`, containing the remaining terminals, the layered partition
  into pairwise-disjoint axis-aligned rectangle sub-collections, and recursion depth.
- `coverBeta`: explicit covering parameter $\beta(d, \rho) = 2(r(d, \rho) + 1) =
  O(\rho^{-1} \log\log d)$.
- `coverAlg`, `scaledCoverAlg`: recursive real-RAM terminal reduction algorithm
  $\mathrm{Cover}(D, X, T, \rho)$.
- `sparseCoverAlg`: deterministic sparse rectangle neighborhood cover algorithm in $\ell_\infty^d$.

## Main results

- `terminal_reduction_unit_margin_counterexample`: counterexample showing the literal unit-margin
  statement of Lemma 2.3 (`main.tex:637-650`) fails when $\Delta / \beta$ exceeds the boundary
  margin of $D$ (logged in `README.md` `## Formalization Notes`).
- `lem_terminal_reduction_unit_scale`, `lem_terminal_reduction`: full correctness and
  $O(n d^2 \log |T|)$ running-time guarantee for Lemma 2.3 (`lem:terminal-reduction`).
- `terminal_reduction_rounds_le`: concavity proof of the $O(n^\rho \rho^{-1})$ round bound.
- `thm_sparse_cover_ell_infty`: Theorem 2.2 (`thm:sparse-cover-ell-infty`, `main.tex:610-622`).
-/

public section

namespace Papers.arxiv_2608_22488

/-! ### Elementary real-analysis helpers for terminal reduction -/

/-- Subadditivity of $z \mapsto z^p$ on $[0, \infty)$ for $0 < p \le 1$ (`main.tex:915`). -/
theorem rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [Real.zero_rpow hp0.ne']
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
      by_cases haz : a = 0
      · subst haz; simp [Real.zero_rpow hp0.ne']
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
        have hpos : 0 < a / (a + b) := div_pos hap hab_pos
        have hle1 : a / (a + b) ≤ 1 := (div_le_one hab_pos).2 (by linarith)
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
      by_cases hbz : b = 0
      · subst hbz; simp [Real.zero_rpow hp0.ne']
      · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hbz)
        have hpos : 0 < b / (a + b) := div_pos hbp hab_pos
        have hle1 : b / (a + b) ≤ 1 := (div_le_one hab_pos).2 (by linarith)
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp1
    have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      have hfrac : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
      linarith
    rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hab_pos p)] at hsum
    exact hsum

/-- Single-step decrease of $t^\rho$ under $t' \le t - t^{1-\rho}$ for $t \ge 1$ and $0 < \rho < 1$
(concavity proof of Awerbuch–Peleg 1990 Claim 3.3, `main.tex:670`). -/
theorem rpow_sub_rpow_le {t ρ : ℝ} (ht : 1 ≤ t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (t - t ^ (1 - ρ)) ^ ρ ≤ t ^ ρ - ρ := by
  have ht_pos : 0 < t := by linarith
  have htr_le : t ^ (1 - ρ) ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht (by linarith : 1 - ρ ≤ 1)
  have hu_nn : 0 ≤ t - t ^ (1 - ρ) := by linarith
  set x : ℝ := t ^ (-ρ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos ht_pos (-ρ)
  have hx_le1 : x ≤ 1 := by
    simpa [x] using Real.rpow_le_rpow_of_exponent_le ht (by linarith : -ρ ≤ 0)
  have h1mx_nn : 0 ≤ 1 - x := by linarith
  have hbern : (1 - x) ^ ρ ≤ 1 - ρ * x := by
    by_cases hx1 : x = 1
    · rw [hx1, sub_self, Real.zero_rpow hρ0.ne']
      linarith
    · have h1mx_pos : 0 < 1 - x := lt_of_le_of_ne h1mx_nn (fun h => hx1 (by linarith))
      have hlog : Real.log (1 - x) ≤ -x := by
        have h := Real.log_le_sub_one_of_pos h1mx_pos
        linarith
      have hmul : ρ * Real.log (1 - x) ≤ -(ρ * x) := by nlinarith
      have hexp : Real.exp (ρ * Real.log (1 - x)) ≤ Real.exp (-(ρ * x)) :=
        Real.exp_le_exp.2 hmul
      rw [mul_comm, ← Real.rpow_def_of_pos h1mx_pos] at hexp
      have h1sub : 1 - ρ * x = 1 - ρ * x := rfl
      -- Use Bernoulli via weighted AM-GM: (1 - x)^ρ * 1^(1 - ρ) ≤ ρ(1 - x) + (1 - ρ)*1 = 1 - ρ*x.
      have hyoung := Real.geom_mean_le_arith_mean2_weighted hρ0.le (by linarith : 0 ≤ 1 - ρ)
        h1mx_nn (by norm_num : (0 : ℝ) ≤ 1) (by ring : ρ + (1 - ρ) = 1)
      simp only [Real.one_rpow, mul_one] at hyoung
      linarith
  have hfactor : t - t ^ (1 - ρ) = t * (1 - x) := by
    rw [mul_sub, mul_one]
    congr 1
    calc t ^ (1 - ρ) = t ^ ((1 : ℝ) + (-ρ)) := by ring_nf
      _ = t ^ (1 : ℝ) * t ^ (-ρ) := Real.rpow_add ht_pos 1 (-ρ)
      _ = t * x := by simp [x]
  rw [hfactor, Real.mul_rpow ht_pos.le h1mx_nn]
  have hprod : t ^ ρ * (1 - ρ * x) = t ^ ρ - ρ := by
    rw [mul_sub, mul_one, mul_comm ρ x, ← mul_assoc]
    have htx : t ^ ρ * x = 1 := by
      rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
    rw [htx, one_mul]
  calc t ^ ρ * (1 - x) ^ ρ ≤ t ^ ρ * (1 - ρ * x) :=
        mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg ht_pos.le _)
    _ = t ^ ρ - ρ := hprod

/-- Round bound (`main.tex:670`, Awerbuch–Peleg 1990 Claim 3.3): any sequence of natural numbers
satisfying $t_{k+1} \le t_k - t_k^{1-\rho}$ reaches $0$ in at most $\lceil t_0^\rho / \rho \rceil$
rounds. -/
theorem terminal_reduction_rounds_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t : ℕ → ℕ)
    (hstep : ∀ k, (t (k + 1) : ℝ) ≤ (t k : ℝ) - (t k : ℝ) ^ (1 - ρ)) :
    t (Nat.ceil ((t 0 : ℝ) ^ ρ / ρ)) = 0 := by
  have hinv : ∀ k, (∀ j < k, 0 < t j) →
      (t k : ℝ) ^ ρ ≤ (t 0 : ℝ) ^ ρ - (k : ℝ) * ρ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hpos
      have hm_pos : 0 < t m := hpos m (Nat.lt_succ_self m)
      have htm1 : (1 : ℝ) ≤ (t m : ℝ) := by exact_mod_cast hm_pos
      have hprev := ih (fun j hj => hpos j (hj.trans (Nat.lt_succ_self m)))
      have hle1 : (t (m + 1) : ℝ) ^ ρ ≤ ((t m : ℝ) - (t m : ℝ) ^ (1 - ρ)) ^ ρ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hstep m) hρ0.le
      have hle2 : ((t m : ℝ) - (t m : ℝ) ^ (1 - ρ)) ^ ρ ≤ (t m : ℝ) ^ ρ - ρ :=
        rpow_sub_rpow_le htm1 hρ0 hρ1
      push_cast
      linarith
  have hzero_stay : ∀ k, t k = 0 → ∀ m, k ≤ m → t m = 0 := by
    intro k hk m hkm
    induction hkm with
    | refl => exact hk
    | @step m _ ih =>
      have hs := hstep m
      rw [ih, Nat.cast_zero, Real.zero_rpow (by linarith), sub_zero] at hs
      have h0 : t (m + 1) ≤ 0 := by exact_mod_cast hs
      exact Nat.eq_zero_of_le_zero h0
  set K := Nat.ceil ((t 0 : ℝ) ^ ρ / ρ)
  by_contra hne
  have hall_pos : ∀ j < K, 0 < t j := by
    intro j hj
    by_contra hj0
    push Not at hj0
    exact hne (hzero_stay j (Nat.eq_zero_of_le_zero hj0) K hj.le)
  have hKpos : 0 < t K := Nat.pos_of_ne_zero hne
  have hK_rpow_pos : 0 < (t K : ℝ) ^ ρ := Real.rpow_pos_of_pos (by exact_mod_cast hKpos) ρ
  have hbound := hinv K hall_pos
  have hceil : (t 0 : ℝ) ^ ρ / ρ ≤ (K : ℝ) := Nat.le_ceil _
  have hKρ : (t 0 : ℝ) ^ ρ ≤ (K : ℝ) * ρ := (div_le_iff₀ hρ0).1 hceil
  linarith

/-! ### Layered rectangle collections and pairwise-disjoint merging -/

/-- Merge two layered collections of axis-aligned rectangles by concatenating corresponding
layers (`main.tex:869`). -/
def zipLayers {d : ℕ} : List (List (AxisRect d)) → List (List (AxisRect d)) →
    List (List (AxisRect d))
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a ++ b) :: zipLayers as bs

theorem zipLayers_length {d : ℕ} (as bs : List (List (AxisRect d))) :
    (zipLayers as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [zipLayers]
  | cons a as ih =>
    cases bs with
    | nil => simp [zipLayers]
    | cons b bs => simp [zipLayers, ih, Nat.succ_max_succ]

theorem mem_flatten_zipLayers {d : ℕ} {as bs : List (List (AxisRect d))} {R : AxisRect d} :
    R ∈ (zipLayers as bs).flatten ↔ R ∈ as.flatten ∨ R ∈ bs.flatten := by
  induction as generalizing bs with
  | nil => simp [zipLayers]
  | cons a as ih =>
    cases bs with
    | nil => simp [zipLayers]
    | cons b bs =>
      simp only [zipLayers, List.flatten_cons, List.mem_append, ih]
      tauto

theorem pairwise_disjoint_zipLayers {d : ℕ} {D₁ D₂ : Set (LInfty d)}
    (hD : Disjoint D₁ D₂) {as bs : List (List (AxisRect d))}
    (has_sub : ∀ R ∈ as.flatten, R.toSet ⊆ D₁)
    (hbs_sub : ∀ R ∈ bs.flatten, R.toSet ⊆ D₂)
    (has_pw : ∀ L ∈ as, L.Pairwise (fun R₁ R₂ => Disjoint R₁.toSet R₂.toSet))
    (hbs_pw : ∀ L ∈ bs, L.Pairwise (fun R₁ R₂ => Disjoint R₁.toSet R₂.toSet)) :
    ∀ L ∈ zipLayers as bs, L.Pairwise (fun R₁ R₂ => Disjoint R₁.toSet R₂.toSet) := by
  induction as generalizing bs with
  | nil => simpa [zipLayers] using hbs_pw
  | cons a as ih =>
    cases bs with
    | nil => simpa [zipLayers] using has_pw
    | cons b bs =>
      intro L hL
      simp only [zipLayers, List.mem_cons] at hL
      rcases hL with rfl | hL'
      · rw [List.pairwise_append]
        refine ⟨has_pw a List.mem_cons_self, hbs_pw b List.mem_cons_self, fun R₁ h₁ R₂ h₂ => ?_⟩
        exact hD.mono
          (has_sub R₁ (List.mem_flatten.2 ⟨a, List.mem_cons_self, h₁⟩))
          (hbs_sub R₂ (List.mem_flatten.2 ⟨b, List.mem_cons_self, h₂⟩))
      · exact ih
          (fun R hR => has_sub R (List.mem_flatten.2 (by
            obtain ⟨M, hM, hRM⟩ := List.mem_flatten.1 hR
            exact ⟨M, List.mem_cons_of_mem a hM, hRM⟩)))
          (fun R hR => hbs_sub R (List.mem_flatten.2 (by
            obtain ⟨M, hM, hRM⟩ := List.mem_flatten.1 hR
            exact ⟨M, List.mem_cons_of_mem b hM, hRM⟩)))
          (fun M hM => has_pw M (List.mem_cons_of_mem a hM))
          (fun M hM => hbs_pw M (List.mem_cons_of_mem b hM))
          L hL'

/-- Count of rectangles containing `x` in a pairwise-disjoint list is at most `1`. -/
theorem card_mem_le_one_of_pairwise_disjoint {d : ℕ} {L : List (AxisRect d)}
    (hpw : L.Pairwise (fun R₁ R₂ => Disjoint R₁.toSet R₂.toSet)) (x : LInfty d) :
    Nat.card {i : Fin L.length // x ∈ L[i].toSet} ≤ 1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hsub : Subsingleton {i : Fin L.length // x ∈ L[i].toSet} := by
    refine ⟨fun a b => ?_⟩
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hdisj := List.pairwise_iff_getElem.1 hpw a.1.1 b.1.1 a.1.2 b.1.2 hlt
      exact Set.disjoint_left.1 hdisj a.2 b.2
    · have hdisj := List.pairwise_iff_getElem.1 hpw b.1.1 a.1.1 b.1.2 a.1.2 hgt
      exact Set.disjoint_left.1 hdisj b.2 a.2
  exact Fintype.card_le_one_iff_subsingleton.2 hsub

/-- Count of rectangles containing `x` in a flattened layered collection is at most the number of
pairwise-disjoint layers. -/
theorem card_mem_flatten_le_length {d : ℕ} {layers : List (List (AxisRect d))}
    (hpw : ∀ L ∈ layers, L.Pairwise (fun R₁ R₂ => Disjoint R₁.toSet R₂.toSet)) (x : LInfty d) :
    Nat.card {i : Fin layers.flatten.length // x ∈ layers.flatten[i].toSet} ≤ layers.length := by
  classical
  induction layers with
  | nil => simp
  | cons L rest ih =>
    have hL : Nat.card {i : Fin L.length // x ∈ L[i].toSet} ≤ 1 :=
      card_mem_le_one_of_pairwise_disjoint (hpw L List.mem_cons_self) x
    have hrest : Nat.card {i : Fin rest.flatten.length // x ∈ rest.flatten[i].toSet} ≤
        rest.length := ih (fun M hM => hpw M (List.mem_cons_of_mem L hM))
    -- Bijection between indices in `L ++ rest.flatten` and the sum of component index sets.
    let e : {i : Fin (L ++ rest.flatten).length // x ∈ (L ++ rest.flatten)[i].toSet} ≃
        {i : Fin L.length // x ∈ L[i].toSet} ⊕
        {i : Fin rest.flatten.length // x ∈ rest.flatten[i].toSet} :=
      { toFun := fun ⟨i, hi⟩ =>
          if hlt : i.1 < L.length then
            Sum.inl ⟨⟨i.1, hlt⟩, by simpa [List.getElem_append_left hlt] using hi⟩
          else
            Sum.inr ⟨⟨i.1 - L.length, by
              have hlen : (L ++ rest.flatten).length = L.length + rest.flatten.length :=
                List.length_append
              have hi2 := i.2
              omega⟩, by
              have hge : L.length ≤ i.1 := Nat.le_of_not_lt hlt
              simpa [List.getElem_append_right hge] using hi⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨i, hi⟩ =>
            ⟨⟨i.1, by rw [List.length_append]; omega⟩, by
              simpa [List.getElem_append_left i.2] using hi⟩
          | Sum.inr ⟨i, hi⟩ =>
            ⟨⟨L.length + i.1, by rw [List.length_append]; omega⟩, by
              have hge : L.length ≤ L.length + i.1 := Nat.le_add_right _ _
              simpa [List.getElem_append_right hge, Nat.add_sub_cancel_left] using hi⟩
        left_inv := fun ⟨i, hi⟩ => by
          apply Subtype.ext; apply Fin.ext
          dsimp only
          split_ifs with hlt
          · rfl
          · dsimp only; omega
        right_inv := fun s => by
          cases s with
          | inl a =>
            rcases a with ⟨i, hi⟩
            simp [i.2]
          | inr b =>
            rcases b with ⟨i, hi⟩
            have hnot : ¬ L.length + i.1 < L.length := by omega
            simp [hnot] }
    have hcard_eq : Nat.card {i : Fin (L ++ rest.flatten).length //
          x ∈ (L ++ rest.flatten)[i].toSet} =
        Nat.card {i : Fin L.length // x ∈ L[i].toSet} +
        Nat.card {i : Fin rest.flatten.length // x ∈ rest.flatten[i].toSet} := by
      rw [Nat.card_congr e, Nat.card_sum]
    simp only [List.flatten_cons, List.length_cons]
    omega

/-! ### Recursive terminal-reduction algorithm `Cover(D, X, T, ρ)` -/

/-- Explicit covering ratio $\beta(d, \rho) = 2(r(d, \rho) + 1) = O(\rho^{-1} \log\log d)$
for Lemma 2.3 and Theorem 2.2 (`main.tex:650`, `663`). -/
noncomputable def coverBeta (d : ℕ) (ρ : ℝ) : ℝ :=
  2 * (indykRadius d ρ + 1)

theorem coverBeta_pos (d : ℕ) (ρ : ℝ) : 0 < coverBeta d ρ := by
  unfold coverBeta
  linarith [indykRadius_pos d ρ]

theorem two_le_coverBeta (d : ℕ) (ρ : ℝ) : 2 ≤ coverBeta d ρ := by
  unfold coverBeta
  linarith [indykRadius_pos d ρ]

/-- Asymptotic upper bound `coverBeta d ρ ≤ 650 * (log (log d) / ρ)` for $d \ge 3$ and
$0 < \rho \le 1$. -/
theorem coverBeta_le_asymptotic {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    coverBeta d ρ ≤ 650 * (Real.log (Real.log d) / ρ) := by
  have hr := indykRadius_le_asymptotic hd hρ0 hρ1
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog3 : (1.09 : ℝ) ≤ Real.log 3 := by
    have h1 : Real.exp 1.09 ≤ 3 := by
      have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h09 : Real.exp (0.09 : ℝ) ≤ 1.1 := by
        have h := Real.exp_bound (x := (0.09 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h
        have h2 := (abs_le.1 h).2
        norm_num at h2
        linarith
      have hmul : Real.exp (1.09 : ℝ) = Real.exp 1 * Real.exp 0.09 := by
        rw [← Real.exp_add]; norm_num
      rw [hmul]; nlinarith [Real.exp_pos (1 : ℝ)]
    calc (1.09 : ℝ) = Real.log (Real.exp 1.09) := (Real.log_exp _).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos _) h1
  have hll_ge : (0.08 : ℝ) ≤ Real.log (Real.log d) := by
    have hlogd : (1.09 : ℝ) ≤ Real.log d := hlog3.trans (Real.log_le_log (by norm_num) hd3)
    have h08 : Real.exp (0.08 : ℝ) ≤ 1.09 := by
      have h := Real.exp_bound (x := (0.08 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h
      have h2 := (abs_le.1 h).2
      norm_num at h2
      linarith
    calc (0.08 : ℝ) = Real.log (Real.exp 0.08) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log d) := Real.log_le_log (Real.exp_pos _) (h08.trans hlogd)
  have hratio_ge : (0.08 : ℝ) ≤ Real.log (Real.log d) / ρ := by
    rw [le_div_iff₀ hρ0]; nlinarith
  unfold coverBeta
  linarith

/-- Output of the recursive terminal reduction algorithm `Cover(D, X, T, ρ)`. -/
structure CoverOutput (d : ℕ) where
  /-- Remaining uncovered terminals $T^{\mathtt{new}} \subseteq T$. -/
  newTerminals : Finset (LInfty d)
  /-- Layered rectangle collection partitioned into pairwise-disjoint sub-collections. -/
  layers : List (List (AxisRect d))
  /-- Depth of the recursion tree invoked to compute this output. -/
  depth : ℕ

/-- The flattened list of all axis-aligned rectangles returned by `Cover`. -/
def CoverOutput.rects {d : ℕ} (out : CoverOutput d) : List (AxisRect d) :=
  out.layers.flatten

/-- Unit-scale recursive algorithm $\mathrm{Cover}(D, X, T, \rho)$ (`main.tex:739-780`). -/
noncomputable def coverAlg {d : ℕ} (hd : 0 < d) (D : AxisRect d)
    (X T : Finset (LInfty d)) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Timed (CoverOutput d) := by
  classical
  exact if hT : T.Nonempty then
    let sepRes := denseBallOrSeparator hd T hT ρ hρ0 hρ1.le
    match hmatch : sepRes.val with
    | .separator i t =>
      let T_L := sepLeft T i t
      let T_M := sepMid T i t
      let T_R := sepRight T i t
      have hspec := (lem_dense_ball_sep hd T hT hρ0 hρ1.le).2
      have hsep : ∃ α β γ : ℝ, IsSeparator T α β γ i t ∧
          1 / (4 * (d : ℝ)) ≤ α ∧ 1 / (4 * (d : ℝ)) ≤ γ ∧
          1 ≤ α ^ (1 - ρ) + γ ^ (1 - ρ) := by
        simpa [sepRes, hmatch] using hspec
      have hTL_lt : T_L.card < T.card := by
        rcases hsep with ⟨α, β, γ, his, _, hγ, _⟩
        have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
        have hRpos : 0 < (T_R.card : ℝ) := by
          rw [show (T_R.card : ℝ) = γ * (T.card : ℝ) from his.card_right]
          exact mul_pos (lt_of_lt_of_le (by positivity) hγ) hTpos
        have hR1 : 0 < T_R.card := by exact_mod_cast hRpos
        have hsum := card_sepLeft_add_sepMid_add_sepRight T i t
        dsimp only [T_L, T_R] at hR1 ⊢
        omega
      have hTR_lt : T_R.card < T.card := by
        rcases hsep with ⟨α, β, γ, his, hα, _, _⟩
        have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
        have hLpos : 0 < (T_L.card : ℝ) := by
          rw [show (T_L.card : ℝ) = α * (T.card : ℝ) from his.card_left]
          exact mul_pos (lt_of_lt_of_le (by positivity) hα) hTpos
        have hL1 : 0 < T_L.card := by exact_mod_cast hLpos
        have hsum := card_sepLeft_add_sepMid_add_sepRight T i t
        dsimp only [T_L, T_R] at hL1 ⊢
        omega
      let D_L := D.cutLeft i t
      let D_R := D.cutRight i t
      let X_L := X.filter (fun x => x i < t)
      let X_R := X.filter (fun x => t < x i)
      let resL := coverAlg hd D_L X_L T_L ρ hρ0 hρ1
      let resR := coverAlg hd D_R X_R T_R ρ hρ0 hρ1
      ⟨⟨resL.val.newTerminals ∪ T_M ∪ resR.val.newTerminals,
        zipLayers resL.val.layers resR.val.layers,
        max resL.val.depth resR.val.depth + 1⟩,
        sepRes.steps + d * X.card + d + resL.steps + resR.steps⟩
    | .denseBox xstar =>
      let r := indykRadius d ρ
      let B := ballFinset T xstar r
      let T' := T \ B
      have hspec := (lem_dense_ball_sep hd T hT hρ0 hρ1.le).2
      have hbox : xstar ∈ T ∧ (T.card : ℝ) / 2 ≤ (B.card : ℝ) := by
        simpa [sepRes, hmatch, r, B] using hspec
      have hT'_lt : T'.card < T.card := by
        have hxB : xstar ∈ B := mem_ballFinset.2 ⟨hbox.1, by
          simp [r, (indykRadius_pos d ρ).le]⟩
        have hBpos : 0 < B.card := Finset.card_pos.2 ⟨xstar, hxB⟩
        have hsub : B ⊆ T := ballFinset_subset T xstar r
        have hs := Finset.card_sdiff_add_card_eq_card hsub
        dsimp only [T']
        omega
      let res' := coverAlg hd D X T' ρ hρ0 hρ1
      let Rnew := (AxisRect.ball xstar (r + 1)).inter D
      ⟨⟨res'.val.newTerminals, [Rnew] :: res'.val.layers, res'.val.depth + 1⟩,
        sepRes.steps + 2 * d * X.card + d + res'.steps⟩
  else
    Timed.pure ⟨∅, [], 0⟩
termination_by T.card

/-- Helper bound on recursion-tree depth via $(1 - \frac{1}{4d})^{h - 1} |T| \ge 1$
(`main.tex:931-933`). -/
private theorem depth_le_of_decay {d h m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdecay : (1 : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) ^ (h - 1) * (m : ℝ)) :
    (h : ℝ) ≤ 4 * (d : ℝ) * Real.log m + 1 := by
  by_cases hh : h = 0
  · subst hh
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
    have : (0 : ℝ) ≤ 4 * (d : ℝ) * Real.log m := by positivity
    simp only [Nat.cast_zero]
    linarith
  · have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hh
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hbase_nn : 0 ≤ 1 - 1 / (4 * (d : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hbase_exp : 1 - 1 / (4 * (d : ℝ)) ≤ Real.exp (-(1 / (4 * (d : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(1 / (4 * (d : ℝ))))]
    have hpow : (1 - 1 / (4 * (d : ℝ))) ^ (h - 1) ≤
        Real.exp (-((h - 1 : ℕ) : ℝ) / (4 * (d : ℝ))) := by
      calc (1 - 1 / (4 * (d : ℝ))) ^ (h - 1)
          ≤ (Real.exp (-(1 / (4 * (d : ℝ))))) ^ (h - 1) :=
            pow_le_pow_left₀ hbase_nn hbase_exp _
        _ = Real.exp (((h - 1 : ℕ) : ℝ) * (-(1 / (4 * (d : ℝ))))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-((h - 1 : ℕ) : ℝ) / (4 * (d : ℝ))) := by ring_nf
    have h1 : (1 : ℝ) ≤ Real.exp (-((h - 1 : ℕ) : ℝ) / (4 * (d : ℝ))) * (m : ℝ) :=
      hdecay.trans (mul_le_mul_of_nonneg_right hpow hmpos.le)
    have h2 : Real.exp (((h - 1 : ℕ) : ℝ) / (4 * (d : ℝ))) ≤ (m : ℝ) := by
      have hpos := Real.exp_pos (((h - 1 : ℕ) : ℝ) / (4 * (d : ℝ)))
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [mul_one, ← mul_assoc, ← Real.exp_add] at hmul
      have hcancel : ((h - 1 : ℕ) : ℝ) / (4 * (d : ℝ)) +
          (-((h - 1 : ℕ) : ℝ) / (4 * (d : ℝ))) = 0 := by ring
      rw [hcancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    have h3 : ((h - 1 : ℕ) : ℝ) / (4 * (d : ℝ)) ≤ Real.log m := by
      rw [← Real.log_exp (((h - 1 : ℕ) : ℝ) / (4 * (d : ℝ)))]
      exact Real.log_le_log (Real.exp_pos _) h2
    have h4 : ((h - 1 : ℕ) : ℝ) ≤ 4 * (d : ℝ) * Real.log m := by
      rw [div_le_iff₀ (by positivity)] at h3; linarith
    have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      rw [Nat.cast_sub hh1, Nat.cast_one]
    linarith

private theorem coverAlg_depth_pos {d : ℕ} (hd : 0 < d) (D : AxisRect d)
    (X T : Finset (LInfty d)) (hT : T.Nonempty) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    1 ≤ (coverAlg hd D X T ρ hρ0 hρ1).val.depth := by
  rw [coverAlg]
  simp only [hT, ↓reduceDIte]
  split <;> simp

/-- Full inductive invariant of `coverAlg` (unit-scale Lemma 2.3, `main.tex:636-658`, `785-936`). -/
theorem lem_terminal_reduction_unit_scale {d : ℕ} (hd : 0 < d) (D : AxisRect d)
    (X T : Finset (LInfty d)) (hTX : T ⊆ X)
    (hmargin : ∀ x ∈ T, D.HasBoundaryMargin x 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let res := coverAlg hd D X T ρ hρ0 hρ1
    let out := res.val
    out.newTerminals ⊆ T ∧
    (out.newTerminals.card : ℝ) ≤ (T.card : ℝ) - (T.card : ℝ) ^ (1 - ρ) ∧
    (∀ R ∈ out.rects, R.toSet ⊆ D.toSet ∧ R.width ≤ coverBeta d ρ) ∧
    (∀ x ∈ T \ out.newTerminals, ∃ R ∈ out.rects, Metric.closedBall x 1 ⊆ R.toSet) ∧
    (∀ L ∈ out.layers, L.Pairwise (fun R₁ R₂ => Disjoint R₁.toSet R₂.toSet)) ∧
    out.layers.length ≤ (if T.card = 0 then 0 else Nat.log 2 T.card + 1) ∧
    (T.Nonempty → (1 : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) ^ (out.depth - 1) * (T.card : ℝ)) ∧
    res.steps ≤ 28 * d * X.card * out.depth := by
  classical
  -- Strong induction on `n = T.card`.
  suffices hmain : ∀ n : ℕ, ∀ (D : AxisRect d) (X T : Finset (LInfty d)),
      T.card = n → T ⊆ X → (∀ x ∈ T, D.HasBoundaryMargin x 1) →
      let res := coverAlg hd D X T ρ hρ0 hρ1
      let out := res.val
      out.newTerminals ⊆ T ∧
      (out.newTerminals.card : ℝ) ≤ (T.card : ℝ) - (T.card : ℝ) ^ (1 - ρ) ∧
      (∀ R ∈ out.rects, R.toSet ⊆ D.toSet ∧ R.width ≤ coverBeta d ρ) ∧
      (∀ x ∈ T \ out.newTerminals, ∃ R ∈ out.rects, Metric.closedBall x 1 ⊆ R.toSet) ∧
      (∀ L ∈ out.layers, L.Pairwise (fun R₁ R₂ => Disjoint R₁.toSet R₂.toSet)) ∧
      out.layers.length ≤ (if T.card = 0 then 0 else Nat.log 2 T.card + 1) ∧
      (T.Nonempty → (1 : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) ^ (out.depth - 1) * (T.card : ℝ)) ∧
      res.steps ≤ 28 * d * X.card * out.depth from
    hmain T.card D X T rfl hTX hmargin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D X T hcard hTX hmargin
    by_cases hT : T.Nonempty
    · have hTpos : 0 < T.card := hT.card_pos
      have hTposr : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
      have hXpos : 1 ≤ X.card := Finset.card_pos.2 (hT.mono hTX)
      have hsepAll := lem_dense_ball_sep hd T hT hρ0 hρ1.le
      set sepRes := denseBallOrSeparator hd T hT ρ hρ0 hρ1.le
      cases hval : sepRes.val with
      | separator i t =>
        dsimp only at hsepAll
        rw [hval] at hsepAll
        have hres_eq : coverAlg hd D X T ρ hρ0 hρ1 =
            let T_L := sepLeft T i t
            let T_M := sepMid T i t
            let T_R := sepRight T i t
            let D_L := D.cutLeft i t
            let D_R := D.cutRight i t
            let X_L := X.filter (fun x => x i < t)
            let X_R := X.filter (fun x => t < x i)
            let resL := coverAlg hd D_L X_L T_L ρ hρ0 hρ1
            let resR := coverAlg hd D_R X_R T_R ρ hρ0 hρ1
            ⟨⟨resL.val.newTerminals ∪ T_M ∪ resR.val.newTerminals,
              zipLayers resL.val.layers resR.val.layers,
              max resL.val.depth resR.val.depth + 1⟩,
              sepRes.steps + d * X.card + d + resL.steps + resR.steps⟩ := by
          rw [coverAlg]
          have hsep_eq : denseBallOrSeparator hd T hT ρ hρ0 hρ1.le = sepRes := rfl
          simp only [hT, ↓reduceDIte, hsep_eq]
          split <;> rename_i hmatch
          · rw [hval] at hmatch; cases hmatch; rfl
          · rw [hval] at hmatch; cases hmatch
        rw [hres_eq]
        dsimp only
        rcases hsepAll with ⟨hsep_steps, α, β, γ, his, hα, hγ, hsum_rpow⟩
        set T_L := sepLeft T i t
        set T_M := sepMid T i t
        set T_R := sepRight T i t
        set D_L := D.cutLeft i t
        set D_R := D.cutRight i t
        set X_L := X.filter (fun x => x i < t)
        set X_R := X.filter (fun x => t < x i)
        have hTL_pos : 0 < T_L.card := by
          have : 0 < (T_L.card : ℝ) := by
            rw [his.card_left]; exact mul_pos (lt_of_lt_of_le (by positivity) hα) hTposr
          exact_mod_cast this
        have hTR_pos : 0 < T_R.card := by
          have : 0 < (T_R.card : ℝ) := by
            rw [his.card_right]; exact mul_pos (lt_of_lt_of_le (by positivity) hγ) hTposr
          exact_mod_cast this
        have hsum_card : T_L.card + T_M.card + T_R.card = T.card :=
          card_sepLeft_add_sepMid_add_sepRight T i t
        have hTL_lt : T_L.card < n := by omega
        have hTR_lt : T_R.card < n := by omega
        have hTL_sub : T_L ⊆ X_L := fun x hx => Finset.mem_filter.2
          ⟨hTX (sepLeft_subset T i t hx), by linarith [(mem_sepLeft.1 hx).2]⟩
        have hTR_sub : T_R ⊆ X_R := fun x hx => Finset.mem_filter.2
          ⟨hTX (sepRight_subset T i t hx), by linarith [(mem_sepRight.1 hx).2]⟩
        have hmarginL : ∀ x ∈ T_L, D_L.HasBoundaryMargin x 1 := fun x hx =>
          AxisRect.hasBoundaryMargin_cutLeft (hmargin x (sepLeft_subset T i t hx))
            (mem_sepLeft.1 hx).2
        have hmarginR : ∀ x ∈ T_R, D_R.HasBoundaryMargin x 1 := fun x hx =>
          AxisRect.hasBoundaryMargin_cutRight (hmargin x (sepRight_subset T i t hx))
            (mem_sepRight.1 hx).2
        have ihL := ih T_L.card hTL_lt D_L X_L T_L rfl hTL_sub hmarginL
        have ihR := ih T_R.card hTR_lt D_R X_R T_R rfl hTR_sub hmarginR
        rcases ihL with ⟨hL_sub, hL_red, hL_rect, hL_cov, hL_pw, hL_len, hL_dep, hL_steps⟩
        rcases ihR with ⟨hR_sub, hR_red, hR_rect, hR_cov, hR_pw, hR_len, hR_dep, hR_steps⟩
        set resL := coverAlg hd D_L X_L T_L ρ hρ0 hρ1
        set resR := coverAlg hd D_R X_R T_R ρ hρ0 hρ1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- 1. newTerminals ⊆ T
          intro x hx
          simp only [Finset.mem_union] at hx
          rcases hx with (h1 | h2) | h3
          · exact sepLeft_subset T i t (hL_sub h1)
          · exact sepMid_subset T i t h2
          · exact sepRight_subset T i t (hR_sub h3)
        · -- 2. Terminal reduction: |T_new| ≤ |T| - |T|^{1-ρ}
          have hdLM : Disjoint resL.val.newTerminals T_M :=
            (disjoint_sepLeft_sepMid T i t).mono_left hL_sub
          have hdLR : Disjoint resL.val.newTerminals resR.val.newTerminals :=
            (disjoint_sepLeft_sepRight T i t).mono hL_sub hR_sub
          have hdMR : Disjoint T_M resR.val.newTerminals :=
            (disjoint_sepMid_sepRight T i t).mono_right hR_sub
          have hd1 : Disjoint (resL.val.newTerminals ∪ T_M) resR.val.newTerminals :=
            Finset.disjoint_union_left.2 ⟨hdLR, hdMR⟩
          have hcard_new : (resL.val.newTerminals ∪ T_M ∪ resR.val.newTerminals).card =
              resL.val.newTerminals.card + T_M.card + resR.val.newTerminals.card := by
            rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdLM]
          have hcard_new_r : ((resL.val.newTerminals ∪ T_M ∪ resR.val.newTerminals).card : ℝ) =
              (resL.val.newTerminals.card : ℝ) + (T_M.card : ℝ) +
                (resR.val.newTerminals.card : ℝ) := by exact_mod_cast hcard_new
          rw [hcard_new_r]
          have hTL_rpow : (T_L.card : ℝ) ^ (1 - ρ) = α ^ (1 - ρ) * (T.card : ℝ) ^ (1 - ρ) := by
            rw [his.card_left, Real.mul_rpow his.alpha_mem.1 hTposr.le]
          have hTR_rpow : (T_R.card : ℝ) ^ (1 - ρ) = γ ^ (1 - ρ) * (T.card : ℝ) ^ (1 - ρ) := by
            rw [his.card_right, Real.mul_rpow his.gamma_mem.1 hTposr.le]
          have hsum_T : (T_L.card : ℝ) + (T_M.card : ℝ) + (T_R.card : ℝ) = (T.card : ℝ) := by
            exact_mod_cast hsum_card
          have hmul_rpow : (T.card : ℝ) ^ (1 - ρ) ≤
              (α ^ (1 - ρ) + γ ^ (1 - ρ)) * (T.card : ℝ) ^ (1 - ρ) := by
            have := mul_le_mul_of_nonneg_right hsum_rpow (Real.rpow_nonneg hTposr.le (1 - ρ))
            simpa using this
          linarith
        · -- 3. Rectangles contained in D and width ≤ coverBeta d ρ
          intro R hR
          rw [CoverOutput.rects, mem_flatten_zipLayers] at hR
          rcases hR with hRL | hRR
          · obtain ⟨hsub, hw⟩ := hL_rect R hRL
            refine ⟨hsub.trans ?_, hw⟩
            intro y hy; rw [AxisRect.toSet_cutLeft] at hy; exact hy.1
          · obtain ⟨hsub, hw⟩ := hR_rect R hRR
            refine ⟨hsub.trans ?_, hw⟩
            intro y hy; rw [AxisRect.toSet_cutRight] at hy; exact hy.1
        · -- 4. Covering for x ∈ T \ T_new
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rcases hx with ⟨hxT, hxnot⟩
          have hx_part : x ∈ T_L ∪ T_M ∪ T_R := by
            rwa [sepLeft_union_sepMid_union_sepRight]
          simp only [Finset.mem_union] at hx_part hxnot
          push Not at hxnot
          rcases hx_part with (hxL | hxM) | hxR
          · obtain ⟨R, hR, hball⟩ := hL_cov x (Finset.mem_sdiff.2 ⟨hxL, hxnot.1.1⟩)
            exact ⟨R, (mem_flatten_zipLayers).2 (Or.inl hR), hball⟩
          · exact absurd hxM hxnot.1.2
          · obtain ⟨R, hR, hball⟩ := hR_cov x (Finset.mem_sdiff.2 ⟨hxR, hxnot.2⟩)
            exact ⟨R, (mem_flatten_zipLayers).2 (Or.inr hR), hball⟩
        · -- 5. Pairwise-disjoint layers
          exact pairwise_disjoint_zipLayers (AxisRect.disjoint_cutLeft_cutRight D i t)
            (fun R hR => (hL_rect R hR).1) (fun R hR => (hR_rect R hR).1) hL_pw hR_pw
        · -- 6. Number of layers ≤ log₂ |T| + 1
          rw [zipLayers_length, ite_eq_right_iff.2 (fun h => absurd h hTpos.ne')]
          have hL_bound : resL.val.layers.length ≤ Nat.log 2 T.card + 1 := by
            refine hL_len.trans ?_
            split_ifs
            · exact Nat.zero_le _
            · exact Nat.add_le_add_right (Nat.log_mono_right (Finset.card_le_card
                (sepLeft_subset T i t))) 1
          have hR_bound : resR.val.layers.length ≤ Nat.log 2 T.card + 1 := by
            refine hR_len.trans ?_
            split_ifs
            · exact Nat.zero_le _
            · exact Nat.add_le_add_right (Nat.log_mono_right (Finset.card_le_card
                (sepRight_subset T i t))) 1
          exact max_le hL_bound hR_bound
        · -- 7. Recursion-depth decay
          intro _
          have hbase_nn : 0 ≤ 1 - 1 / (4 * (d : ℝ)) := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            rw [sub_nonneg, div_le_one (by positivity)]; linarith
          have hTL_le : (T_L.card : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) * (T.card : ℝ) := by
            rw [his.card_left]
            have hαle : α ≤ 1 - 1 / (4 * (d : ℝ)) := by linarith [his.sum_eq_one, his.beta_mem.1]
            exact mul_le_mul_of_nonneg_right hαle hTposr.le
          have hTR_le : (T_R.card : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) * (T.card : ℝ) := by
            rw [his.card_right]
            have hγle : γ ≤ 1 - 1 / (4 * (d : ℝ)) := by linarith [his.sum_eq_one, his.beta_mem.1]
            exact mul_le_mul_of_nonneg_right hγle hTposr.le
          have hL_dec := hL_dep (Finset.card_pos.1 hTL_pos)
          have hR_dec := hR_dep (Finset.card_pos.1 hTR_pos)
          have hL_d1 : 1 ≤ resL.val.depth :=
            coverAlg_depth_pos hd D_L X_L T_L (Finset.card_pos.1 hTL_pos) hρ0 hρ1
          have hR_d1 : 1 ≤ resR.val.depth :=
            coverAlg_depth_pos hd D_R X_R T_R (Finset.card_pos.1 hTR_pos) hρ0 hρ1
          simp only [Nat.add_sub_cancel]
          rcases le_total resL.val.depth resR.val.depth with hle | hle
          · rw [max_eq_right hle]
            have hexp : resR.val.depth = (resR.val.depth - 1) + 1 := (Nat.sub_add_cancel hR_d1).symm
            calc (1 : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) ^ (resR.val.depth - 1) * (T_R.card : ℝ) :=
                  hR_dec
              _ ≤ (1 - 1 / (4 * (d : ℝ))) ^ (resR.val.depth - 1) *
                  ((1 - 1 / (4 * (d : ℝ))) * (T.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hTR_le (pow_nonneg hbase_nn _)
              _ = (1 - 1 / (4 * (d : ℝ))) ^ resR.val.depth * (T.card : ℝ) := by
                  conv_rhs => rw [hexp, pow_succ]
                  ring
          · rw [max_eq_left hle]
            have hexp : resL.val.depth = (resL.val.depth - 1) + 1 := (Nat.sub_add_cancel hL_d1).symm
            calc (1 : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) ^ (resL.val.depth - 1) * (T_L.card : ℝ) :=
                  hL_dec
              _ ≤ (1 - 1 / (4 * (d : ℝ))) ^ (resL.val.depth - 1) *
                  ((1 - 1 / (4 * (d : ℝ))) * (T.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hTL_le (pow_nonneg hbase_nn _)
              _ = (1 - 1 / (4 * (d : ℝ))) ^ resL.val.depth * (T.card : ℝ) := by
                  conv_rhs => rw [hexp, pow_succ]
                  ring
        · -- 8. Step count ≤ 28 * d * X.card * depth
          have hXdisj : Disjoint X_L X_R := by
            rw [Finset.disjoint_left]
            intro x hL hR
            linarith [(Finset.mem_filter.1 hL).2, (Finset.mem_filter.1 hR).2]
          have hXsum : X_L.card + X_R.card ≤ X.card := by
            rw [← Finset.card_union_of_disjoint hXdisj]
            exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))
          have hTXc : T.card ≤ X.card := Finset.card_le_card hTX
          have hsep_X : sepRes.steps ≤ 25 * d * X.card :=
            hsep_steps.trans (Nat.mul_le_mul_left (25 * d) hTXc)
          have hd_le : d ≤ d * X.card := Nat.le_mul_of_pos_right d hXpos
          have hdepthL : resL.val.depth ≤ max resL.val.depth resR.val.depth := le_max_left _ _
          have hdepthR : resR.val.depth ≤ max resL.val.depth resR.val.depth := le_max_right _ _
          set Dmax := max resL.val.depth resR.val.depth
          have hL_s : resL.steps ≤ 28 * d * X_L.card * Dmax :=
            hL_steps.trans (Nat.mul_le_mul_left _ hdepthL)
          have hR_s : resR.steps ≤ 28 * d * X_R.card * Dmax :=
            hR_steps.trans (Nat.mul_le_mul_left _ hdepthR)
          have hLR_s : resL.steps + resR.steps ≤ 28 * d * X.card * Dmax := by
            calc resL.steps + resR.steps
                ≤ 28 * d * X_L.card * Dmax + 28 * d * X_R.card * Dmax := Nat.add_le_add hL_s hR_s
              _ = 28 * d * (X_L.card + X_R.card) * Dmax := by ring
              _ ≤ 28 * d * X.card * Dmax := by gcongr
          calc sepRes.steps + d * X.card + d + resL.steps + resR.steps
              ≤ 25 * d * X.card + d * X.card + d * X.card + 28 * d * X.card * Dmax := by omega
            _ ≤ 28 * d * X.card + 28 * d * X.card * Dmax := by linarith
            _ = 28 * d * X.card * (Dmax + 1) := by ring
      | denseBox xstar =>
        dsimp only at hsepAll
        rw [hval] at hsepAll
        have hres_eq : coverAlg hd D X T ρ hρ0 hρ1 =
            let r := indykRadius d ρ
            let B := ballFinset T xstar r
            let T' := T \ B
            let res' := coverAlg hd D X T' ρ hρ0 hρ1
            let Rnew := (AxisRect.ball xstar (r + 1)).inter D
            ⟨⟨res'.val.newTerminals, [Rnew] :: res'.val.layers, res'.val.depth + 1⟩,
              sepRes.steps + 2 * d * X.card + d + res'.steps⟩ := by
          rw [coverAlg]
          have hsep_eq : denseBallOrSeparator hd T hT ρ hρ0 hρ1.le = sepRes := rfl
          simp only [hT, ↓reduceDIte, hsep_eq]
          split <;> rename_i hmatch
          · rw [hval] at hmatch; cases hmatch
          · rw [hval] at hmatch; cases hmatch; rfl
        rw [hres_eq]
        dsimp only
        rcases hsepAll with ⟨hsep_steps, hxstar_T, hBcard⟩
        set r := indykRadius d ρ
        set B := ballFinset T xstar r
        set T' := T \ B
        have hBsub : B ⊆ T := ballFinset_subset T xstar r
        have hxB : xstar ∈ B := mem_ballFinset.2 ⟨hxstar_T, by
          simp [r, (indykRadius_pos d ρ).le]⟩
        have hBpos : 0 < B.card := Finset.card_pos.2 ⟨xstar, hxB⟩
        have hsplit : T'.card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBsub
        have hT'_lt : T'.card < n := by omega
        have hT'_sub : T' ⊆ X := (Finset.sdiff_subset).trans hTX
        have hmargin' : ∀ x ∈ T', D.HasBoundaryMargin x 1 := fun x hx =>
          hmargin x (Finset.sdiff_subset hx)
        have ih' := ih T'.card hT'_lt D X T' rfl hT'_sub hmargin'
        rcases ih' with ⟨h'_sub, h'_red, h'_rect, h'_cov, h'_pw, h'_len, h'_dep, h'_steps⟩
        set res' := coverAlg hd D X T' ρ hρ0 hρ1
        set Rnew := (AxisRect.ball xstar (r + 1)).inter D
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- 1. newTerminals ⊆ T
          exact h'_sub.trans Finset.sdiff_subset
        · -- 2. Terminal reduction: |T_new| ≤ |T| - |T|^{1-ρ}
          have hB1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hBpos
          have hBrpow : (B.card : ℝ) ^ (1 - ρ) ≤ (B.card : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by linarith : 1 - ρ ≤ 1)
          have hsplit_r : (T'.card : ℝ) + (B.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hsplit
          have hsubadd : (T.card : ℝ) ^ (1 - ρ) ≤
              (T'.card : ℝ) ^ (1 - ρ) + (B.card : ℝ) ^ (1 - ρ) := by
            rw [← hsplit_r]
            exact rpow_add_le_add_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              (by linarith) (by linarith)
          linarith
        · -- 3. Rectangles contained in D and width ≤ coverBeta d ρ
          intro R hR
          simp only [CoverOutput.rects, List.flatten_cons, List.mem_append,
            List.mem_singleton] at hR
          rcases hR with rfl | hR'
          · refine ⟨?_, ?_⟩
            · rw [AxisRect.toSet_inter]; exact Set.inter_subset_right
            · refine (AxisRect.width_inter_le_left _ _).trans ?_
              exact (AxisRect.width_ball_le xstar (by linarith [indykRadius_pos d ρ])).trans le_rfl
          · exact h'_rect R hR'
        · -- 4. Covering for x ∈ T \ T_new
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rcases hx with ⟨hxT, hxnot⟩
          by_cases hxBm : x ∈ B
          · refine ⟨Rnew, ?_, ?_⟩
            · simp [CoverOutput.rects]
            · intro y hy
              rw [AxisRect.toSet_inter, Set.mem_inter_iff,
                AxisRect.toSet_ball xstar (by linarith [indykRadius_pos d ρ])]
              refine ⟨?_, AxisRect.closedBall_subset_of_hasBoundaryMargin (hmargin x hxT) hy⟩
              rw [Metric.mem_closedBall] at hy ⊢
              have hdx : dist xstar x ≤ r := (mem_ballFinset.1 hxBm).2
              calc dist y xstar ≤ dist y x + dist x xstar := dist_triangle y x xstar
                _ = dist y x + dist xstar x := by rw [dist_comm x xstar]
                _ ≤ 1 + r := add_le_add hy hdx
                _ = r + 1 := add_comm 1 r
          · have hxT' : x ∈ T' := Finset.mem_sdiff.2 ⟨hxT, hxBm⟩
            obtain ⟨R, hR, hball⟩ := h'_cov x (Finset.mem_sdiff.2 ⟨hxT', hxnot⟩)
            refine ⟨R, ?_, hball⟩
            simp only [CoverOutput.rects, List.flatten_cons, List.mem_append]
            exact Or.inr hR
        · -- 5. Pairwise-disjoint layers
          intro L hL
          simp only [List.mem_cons] at hL
          rcases hL with rfl | hL'
          · exact List.pairwise_singleton _ _
          · exact h'_pw L hL'
        · -- 6. Number of layers ≤ log₂ |T| + 1
          rw [List.length_cons, ite_eq_right_iff.2 (fun h => absurd h hTpos.ne')]
          by_cases hT'0 : T'.card = 0
          · rw [ite_eq_left_iff.2 (fun h => absurd hT'0 h)] at h'_len
            omega
          · rw [ite_eq_right_iff.2 (fun h => absurd h hT'0)] at h'_len
            have hT'pos : 0 < T'.card := Nat.pos_of_ne_zero hT'0
            have h2T' : 2 * T'.card ≤ T.card := by
              have hsplit_r : (T'.card : ℝ) + (B.card : ℝ) = (T.card : ℝ) := by
                exact_mod_cast hsplit
              have : 2 * (T'.card : ℝ) ≤ (T.card : ℝ) := by linarith
              exact_mod_cast this
            have hlog_step : Nat.log 2 T'.card + 1 ≤ Nat.log 2 T.card := by
              have h1 : Nat.log 2 (2 * T'.card) = Nat.log 2 T'.card + 1 := by
                rw [mul_comm, Nat.log_mul_base (by norm_num) hT'pos.ne']
              rw [← h1]
              exact Nat.log_mono_right h2T'
            omega
        · -- 7. Recursion-depth decay
          intro _
          simp only [Nat.add_sub_cancel]
          by_cases hT'ne : T'.Nonempty
          · have hbase_nn : 0 ≤ 1 - 1 / (4 * (d : ℝ)) := by
              have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              rw [sub_nonneg, div_le_one (by positivity)]; linarith
            have hT'_le : (T'.card : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) * (T.card : ℝ) := by
              have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              have hsplit_r : (T'.card : ℝ) + (B.card : ℝ) = (T.card : ℝ) := by
                exact_mod_cast hsplit
              have h4d : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (T.card : ℝ) / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
              have : (1 - 1 / (4 * (d : ℝ))) * (T.card : ℝ) =
                  (T.card : ℝ) - (T.card : ℝ) / (4 * (d : ℝ)) := by ring
              linarith
            have h'_d1 : 1 ≤ res'.val.depth := coverAlg_depth_pos hd D X T' hT'ne hρ0 hρ1
            have hexp : res'.val.depth = (res'.val.depth - 1) + 1 := (Nat.sub_add_cancel h'_d1).symm
            calc (1 : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) ^ (res'.val.depth - 1) * (T'.card : ℝ) :=
                  h'_dep hT'ne
              _ ≤ (1 - 1 / (4 * (d : ℝ))) ^ (res'.val.depth - 1) *
                  ((1 - 1 / (4 * (d : ℝ))) * (T.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hT'_le (pow_nonneg hbase_nn _)
              _ = (1 - 1 / (4 * (d : ℝ))) ^ res'.val.depth * (T.card : ℝ) := by
                  conv_rhs => rw [hexp, pow_succ]
                  ring
          · have hdep0 : res'.val.depth = 0 := by
              unfold res'; rw [coverAlg]; simp only [hT'ne, ↓reduceDIte]; rfl
            rw [hdep0, pow_zero, one_mul]
            exact_mod_cast hTpos
        · -- 8. Step count ≤ 28 * d * X.card * depth
          have hTXc : T.card ≤ X.card := Finset.card_le_card hTX
          have hsep_X : sepRes.steps ≤ 25 * d * X.card :=
            hsep_steps.trans (Nat.mul_le_mul_left (25 * d) hTXc)
          have hd_le : d ≤ d * X.card := Nat.le_mul_of_pos_right d hXpos
          calc sepRes.steps + 2 * d * X.card + d + res'.steps
              ≤ 25 * d * X.card + 2 * d * X.card + d * X.card +
                28 * d * X.card * res'.val.depth := by omega
            _ = 28 * d * X.card * (res'.val.depth + 1) := by ring
    · -- Base case: T = ∅
      have hres_eq : coverAlg hd D X T ρ hρ0 hρ1 = Timed.pure ⟨∅, [], 0⟩ := by
        rw [coverAlg, dite_eq_right_iff.2 (fun h => absurd h hT)]
      rw [hres_eq]
      dsimp only
      have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hT
      subst hT0
      refine ⟨Finset.Subset.refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Real.zero_rpow (by linarith : (1 : ℝ) - ρ ≠ 0)]
      · intro R hR; simp [CoverOutput.rects] at hR
      · intro x hx; simp at hx
      · intro L hL; simp at hL
      · simp
      · intro hne; exact absurd hne (by simp)
      · simp

/-! ### Case-1 formalization note counterexample and rescaled Lemma 2.3 -/

/-- Counterexample showing that the literal unit-margin hypothesis of Lemma 2.3
(`main.tex:637-650`, distance $> 1$ from $\partial D$ with arbitrary $\Delta > 0$) fails when
$\Delta / \beta$ exceeds the actual boundary margin of $D$ (see `README.md`
`## Formalization Notes`). -/
theorem terminal_reduction_unit_margin_counterexample {β : ℝ} (hβ : 0 < β) :
    let D : AxisRect 1 := AxisRect.cube 1 2
    let x0 : LInfty 1 := 0
    let Δ : ℝ := 10 * β
    D.HasBoundaryMargin x0 1 ∧ 0 < Δ ∧
    ¬ ∃ R : AxisRect 1, R.toSet ⊆ D.toSet ∧ Metric.closedBall x0 (Δ / β) ⊆ R.toSet := by
  dsimp only
  refine ⟨?_, by positivity, ?_⟩
  · rw [AxisRect.hasBoundaryMargin_cube_iff]
    intro i
    simp only [PiLp.zero_apply]
    constructor <;> norm_num
  · rintro ⟨R, hRD, hball⟩
    let y : LInfty 1 := WithLp.toLp ⊤ (fun _ => (5 : ℝ))
    have hy_ball : y ∈ Metric.closedBall (0 : LInfty 1) (10 * β / β) := by
      rw [Metric.mem_closedBall, mul_div_cancel_right₀ _ hβ.ne',
        dist_linfty_le_iff (by norm_num)]
      intro i
      simp only [y, PiLp.zero_apply, sub_zero]
      norm_num
    have hy_D : y ∈ (AxisRect.cube 1 2).toSet := hRD (hball hy_ball)
    have hle := ((AxisRect.mem_cube_iff.1 hy_D) ⟨0, by norm_num⟩).2
    simp only [y] at hle
    norm_num at hle

/-- Rescaled terminal-reduction algorithm for arbitrary $\Delta > 0$ (`lem:terminal-reduction`,
`main.tex:636-658`), scaling by $\beta / \Delta$ into `coverAlg` and rescaling output rectangles
by $\Delta / \beta$. -/
noncomputable def scaledCoverAlg {d : ℕ} (hd : 0 < d) (D : AxisRect d)
    (X T : Finset (LInfty d)) (Δ ρ : ℝ) (_hΔ : 0 < Δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Timed (CoverOutput d) := by
  classical
  let s : ℝ := coverBeta d ρ / Δ
  let D' := D.scale s
  let X' := X.image (fun x => s • x)
  let T' := T.image (fun x => s • x)
  let res := coverAlg hd D' X' T' ρ hρ0 hρ1
  let invs : ℝ := Δ / coverBeta d ρ
  let out : CoverOutput d :=
    { newTerminals := res.val.newTerminals.image (fun y => invs • y)
      layers := res.val.layers.map (fun L => L.map (fun R => R.scale invs))
      depth := res.val.depth }
  exact ⟨out, res.steps + d * X.card + d⟩

/-- Lemma 2.3 (`lem:terminal-reduction`, `main.tex:636-658`, with sharp boundary margin
$\Delta / \beta$): deterministic $O(n d^2 \log |T|)$-time terminal reduction for arbitrary
$\Delta > 0$ and $0 < \rho < 1$. -/
theorem lem_terminal_reduction {d : ℕ} (hd : 0 < d) (D : AxisRect d)
    (X T : Finset (LInfty d)) (hTX : T ⊆ X)
    {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hmargin : ∀ x ∈ T, D.HasBoundaryMargin x (Δ / coverBeta d ρ)) :
    let res := scaledCoverAlg hd D X T Δ ρ hΔ hρ0 hρ1
    let out := res.val
    let β := coverBeta d ρ
    out.newTerminals ⊆ T ∧
    (out.newTerminals.card : ℝ) ≤ (T.card : ℝ) - (T.card : ℝ) ^ (1 - ρ) ∧
    (∀ R ∈ out.rects, R.toSet ⊆ D.toSet ∧ R.width ≤ Δ) ∧
    (∀ x ∈ T \ out.newTerminals, ∃ R ∈ out.rects, Metric.closedBall x (Δ / β) ⊆ R.toSet) ∧
    (∀ L ∈ out.layers, L.Pairwise (fun R₁ R₂ => Disjoint R₁.toSet R₂.toSet)) ∧
    out.layers.length ≤ (if T.card = 0 then 0 else Nat.log 2 T.card + 1) ∧
    (T.Nonempty → (res.steps : ℝ) ≤
      112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log (T.card : ℝ) + 30 * (d : ℝ) * (X.card : ℝ)) := by
  classical
  set β := coverBeta d ρ
  have hβ : 0 < β := coverBeta_pos d ρ
  set s : ℝ := β / Δ
  set invs : ℝ := Δ / β
  have hs : 0 < s := div_pos hβ hΔ
  have hinvs : 0 < invs := div_pos hΔ hβ
  have hsinv : invs * s = 1 := by simp only [invs, s]; field_simp
  have hsinv' : s * invs = 1 := by simp only [invs, s]; field_simp
  have hsmul_inj : Function.Injective (fun x : LInfty d => s • x) :=
    fun x y h => by simpa [smul_smul, hsinv] using congrArg (fun z => invs • z) h
  have hinvs_inj : Function.Injective (fun x : LInfty d => invs • x) :=
    fun x y h => by simpa [smul_smul, hsinv'] using congrArg (fun z => s • z) h
  set D' := D.scale s
  set X' := X.image (fun x => s • x)
  set T' := T.image (fun x => s • x)
  have hT'X' : T' ⊆ X' := Finset.image_subset_image hTX
  have hcardT' : T'.card = T.card := Finset.card_image_of_injective T hsmul_inj
  have hcardX' : X'.card = X.card := Finset.card_image_of_injective X hsmul_inj
  have hmargin' : ∀ y ∈ T', D'.HasBoundaryMargin y 1 := by
    intro y hy
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.1 hy
    have h := AxisRect.hasBoundaryMargin_scale hs (hmargin x hxT)
    simpa only [D', hsinv'] using h
  have hbase := lem_terminal_reduction_unit_scale hd D' X' T' hT'X' hmargin' hρ0 hρ1
  rcases hbase with ⟨hsub', hred', hrect', hcov', hpw', hlen', hdep', hsteps'⟩
  set res' := coverAlg hd D' X' T' ρ hρ0 hρ1
  dsimp only [scaledCoverAlg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. newTerminals ⊆ T
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.1 (hsub' hy)
    have hinv_eq : Δ / coverBeta d ρ * s = 1 := hsinv
    simpa [smul_smul, hinv_eq] using hzT
  · -- 2. Terminal reduction
    rw [Finset.card_image_of_injective _ hinvs_inj, ← hcardT']
    exact hred'
  · -- 3. Rectangles in D and width ≤ Δ
    intro R hR
    rw [CoverOutput.rects, List.mem_flatten] at hR
    obtain ⟨L, hL, hRL⟩ := hR
    rw [List.mem_map] at hL
    obtain ⟨L0, hL0, rfl⟩ := hL
    rw [List.mem_map] at hRL
    obtain ⟨R0, hR0, rfl⟩ := hRL
    have hR0_mem : R0 ∈ res'.val.rects := List.mem_flatten.2 ⟨L0, hL0, hR0⟩
    obtain ⟨hsub0, hw0⟩ := hrect' R0 hR0_mem
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [AxisRect.toSet_scale hinvs] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hyD' : y ∈ D'.toSet := hsub0 hy
      rw [AxisRect.toSet_scale hs] at hyD'
      obtain ⟨z, hzD, rfl⟩ := hyD'
      simpa [smul_smul, hsinv] using hzD
    · rw [AxisRect.width_scale hinvs.le]
      calc invs * R0.width ≤ invs * β := mul_le_mul_of_nonneg_left hw0 hinvs.le
        _ = Δ := by simp only [invs]; field_simp
  · -- 4. Covering
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases hx with ⟨hxT, hxnot⟩
    have hsx_mem : s • x ∈ T' \ res'.val.newTerminals := by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hxT, fun hmem => hxnot ?_⟩
      refine Finset.mem_image.2 ⟨s • x, hmem, ?_⟩
      have hinv_eq : Δ / coverBeta d ρ * s = 1 := hsinv
      simp [smul_smul, hinv_eq]
    obtain ⟨R0, hR0, hball0⟩ := hcov' (s • x) hsx_mem
    obtain ⟨L0, hL0, hR0L⟩ := List.mem_flatten.1 hR0
    refine ⟨R0.scale invs, List.mem_flatten.2 ⟨L0.map (fun R => R.scale invs),
      List.mem_map.2 ⟨L0, hL0, rfl⟩, List.mem_map.2 ⟨R0, hR0L, rfl⟩⟩, ?_⟩
    intro y hy
    rw [AxisRect.toSet_scale hinvs]
    refine ⟨s • y, hball0 ?_, by simp [smul_smul, hsinv]⟩
    rw [Metric.mem_closedBall] at hy ⊢
    rw [dist_smul₀, Real.norm_of_nonneg hs.le]
    calc s * dist y x ≤ s * (Δ / β) := mul_le_mul_of_nonneg_left hy hs.le
      _ = 1 := by simp only [s]; field_simp
  · -- 5. Pairwise-disjoint layers
    intro L hL
    rw [List.mem_map] at hL
    obtain ⟨L0, hL0, rfl⟩ := hL
    rw [List.pairwise_map]
    refine (hpw' L0 hL0).imp (fun {R₁ R₂} hdisj => ?_)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [AxisRect.toSet_scale hinvs] at hx₁ hx₂
    obtain ⟨y₁, hy₁, h₁⟩ := hx₁
    obtain ⟨y₂, hy₂, h₂⟩ := hx₂
    have heq : y₁ = y₂ := hinvs_inj (h₁.trans h₂.symm)
    subst heq
    exact Set.disjoint_left.1 hdisj hy₁ hy₂
  · -- 6. Layer count
    rw [List.length_map, ← hcardT']
    exact hlen'
  · -- 7. Running time
    intro hTne
    have hT'ne : T'.Nonempty := hTne.image _
    have hT'pos : 0 < T'.card := hT'ne.card_pos
    have hXpos : 1 ≤ X.card := Finset.card_pos.2 (hTne.mono hTX)
    have hdep_bound := depth_le_of_decay hd hT'pos (hdep' hT'ne)
    rw [hcardT'] at hdep_bound
    rw [hcardX'] at hsteps'
    have hsteps_r : (res'.steps : ℝ) ≤ 28 * (d : ℝ) * (X.card : ℝ) * (res'.val.depth : ℝ) := by
      exact_mod_cast hsteps'
    have hd_le_dX : (d : ℝ) ≤ (d : ℝ) * (X.card : ℝ) := by
      have : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXpos
      nlinarith
    push_cast
    have hprod : 28 * (d : ℝ) * (X.card : ℝ) * (res'.val.depth : ℝ) ≤
        28 * (d : ℝ) * (X.card : ℝ) * (4 * (d : ℝ) * Real.log (T.card : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hdep_bound (by positivity)
    linarith

/-! ### Sparse neighborhood covers in $\ell_\infty^d$ (Theorem 2.2) -/

/-- Iterative loop of Theorem 2.2 (`thm:sparse-cover-ell-infty`, `main.tex:666-672`), running at
most `fuel` invocations of `scaledCoverAlg` until the terminal set becomes empty. -/
noncomputable def sparseCoverLoop {d : ℕ} (hd : 0 < d) (D : AxisRect d)
    (X : Finset (LInfty d)) (Δ ρ : ℝ) (hΔ : 0 < Δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ℕ → Finset (LInfty d) → Timed (Finset (LInfty d) × List (AxisRect d))
  | 0, T => Timed.pure (T, [])
  | fuel + 1, T =>
    if T.Nonempty then
      let res := scaledCoverAlg hd D X T Δ ρ hΔ hρ0 hρ1
      let rest := sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 fuel res.val.newTerminals
      ⟨(rest.val.1, res.val.rects ++ rest.val.2), res.steps + rest.steps⟩
    else
      Timed.pure (T, [])

/-- Bounding hypercube domain $D = [-(M + \Delta/\beta + 1), M + \Delta/\beta + 1]^d$ enclosing
all dataset points $X$ with boundary margin strictly greater than $\Delta / \beta$
(`main.tex:665`). -/
noncomputable def enclosingCube {d : ℕ} (X : Finset (LInfty d)) (margin : ℝ) : AxisRect d :=
  let M : ℝ := X.fold max 0 (fun x => ‖x‖)
  AxisRect.cube d (M + margin + 1)

theorem enclosingCube_hasBoundaryMargin {d : ℕ} {X : Finset (LInfty d)} {margin : ℝ}
    {x : LInfty d} (hx : x ∈ X) :
    (enclosingCube X margin).HasBoundaryMargin x margin := by
  unfold enclosingCube
  rw [AxisRect.hasBoundaryMargin_cube_iff]
  intro i
  set M : ℝ := X.fold max 0 (fun y => ‖y‖)
  have hM_ge : ‖x‖ ≤ M :=
    (Finset.le_fold_max (b := (0 : ℝ)) (c := ‖x‖)).2 (Or.inr ⟨x, hx, le_rfl⟩)
  have hxi : |x i| ≤ ‖x‖ := by
    have h := abs_sub_le_dist_linfty x 0 i
    simpa [dist_zero_right] using h
  have h1 := (abs_le.1 (hxi.trans hM_ge)).1
  have h2 := (abs_le.1 (hxi.trans hM_ge)).2
  constructor <;> linarith

/-- Deterministic sparse rectangle neighborhood cover algorithm in $\ell_\infty^d$
(Theorem 2.2, `thm:sparse-cover-ell-infty`, `main.tex:610-622`). -/
noncomputable def sparseCoverAlg {d : ℕ} (hd : 0 < d) (X : Finset (LInfty d))
    (Δ ρ : ℝ) (hΔ : 0 < Δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Timed (List (AxisRect d)) :=
  let D := enclosingCube X (Δ / coverBeta d ρ)
  let rounds := Nat.ceil ((X.card : ℝ) ^ ρ / ρ)
  let loopRes := sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 rounds X
  ⟨loopRes.val.2, loopRes.steps + d * X.card + d⟩

private theorem card_mem_append_le {d : ℕ} (L₁ L₂ : List (AxisRect d)) (x : LInfty d) :
    Nat.card {i : Fin (L₁ ++ L₂).length // x ∈ (L₁ ++ L₂)[i].toSet} ≤
      Nat.card {i : Fin L₁.length // x ∈ L₁[i].toSet} +
      Nat.card {i : Fin L₂.length // x ∈ L₂[i].toSet} := by
  classical
  let e : {i : Fin (L₁ ++ L₂).length // x ∈ (L₁ ++ L₂)[i].toSet} ≃
      {i : Fin L₁.length // x ∈ L₁[i].toSet} ⊕
      {i : Fin L₂.length // x ∈ L₂[i].toSet} :=
    { toFun := fun ⟨i, hi⟩ =>
        if hlt : i.1 < L₁.length then
          Sum.inl ⟨⟨i.1, hlt⟩, by simpa [List.getElem_append_left hlt] using hi⟩
        else
          Sum.inr ⟨⟨i.1 - L₁.length, by
            have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
            have hi2 := i.2
            omega⟩, by
            have hge : L₁.length ≤ i.1 := Nat.le_of_not_lt hlt
            simpa [List.getElem_append_right hge] using hi⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨i, hi⟩ =>
          ⟨⟨i.1, by rw [List.length_append]; omega⟩, by
            simpa [List.getElem_append_left i.2] using hi⟩
        | Sum.inr ⟨i, hi⟩ =>
          ⟨⟨L₁.length + i.1, by rw [List.length_append]; omega⟩, by
            have hge : L₁.length ≤ L₁.length + i.1 := Nat.le_add_right _ _
            simpa [List.getElem_append_right hge, Nat.add_sub_cancel_left] using hi⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Subtype.ext; apply Fin.ext
        dsimp only
        split_ifs with hlt
        · rfl
        · dsimp only; omega
      right_inv := fun s => by
        cases s with
        | inl a => rcases a with ⟨i, hi⟩; simp [i.2]
        | inr b =>
          rcases b with ⟨i, hi⟩
          have hnot : ¬ L₁.length + i.1 < L₁.length := by omega
          simp [hnot] }
  rw [Nat.card_congr e, Nat.card_sum]

private theorem card_mem_map_eq {α β : Type*} (L : List α) (f : α → Set β) (x : β) :
    Nat.card {i : Fin (L.map f).length // x ∈ (L.map f)[i]} =
      Nat.card {i : Fin L.length // x ∈ f L[i]} := by
  let e : {i : Fin (L.map f).length // x ∈ (L.map f)[i]} ≃
      {i : Fin L.length // x ∈ f L[i]} :=
    { toFun := fun ⟨i, hi⟩ =>
        ⟨⟨i.1, i.2.trans_eq (List.length_map _)⟩, by simpa using hi⟩
      invFun := fun ⟨i, hi⟩ =>
        ⟨⟨i.1, by rw [List.length_map]; exact i.2⟩, by simpa using hi⟩
      left_inv := fun ⟨i, _⟩ => by apply Subtype.ext; apply Fin.ext; rfl
      right_inv := fun ⟨i, _⟩ => by apply Subtype.ext; apply Fin.ext; rfl }
  exact Nat.card_congr e

/-- Iterative sequence of remaining terminal sets in Theorem 2.2. -/
private noncomputable def sparseCoverTermSeq {d : ℕ} (hd : 0 < d) (D : AxisRect d)
    (X : Finset (LInfty d)) (Δ ρ : ℝ) (hΔ : 0 < Δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ℕ → Finset (LInfty d)
  | 0 => X
  | k + 1 =>
    let T := sparseCoverTermSeq hd D X Δ ρ hΔ hρ0 hρ1 k
    if T.Nonempty then (scaledCoverAlg hd D X T Δ ρ hΔ hρ0 hρ1).val.newTerminals else ∅

/-- Theorem 2.2 (`thm:sparse-cover-ell-infty`, `main.tex:610-622`):
given a finite dataset $X \subseteq \ell_\infty^d$ ($d \ge 1$, $|X| = n$), diameter bound
$\Delta > 0$, and $0 < \rho < 1$, `sparseCoverAlg` deterministically outputs a collection
$\mathcal{R}$ of axis-aligned rectangles with associated cluster collection
$\mathcal{C}(\mathcal{R}) = \{X \cap R\}_{R \in \mathcal{R}}$ such that for
$\beta = \mathrm{coverBeta}(d, \rho) = O(\rho^{-1} \log\log d)$ and
$s = \lceil n^\rho / \rho \rceil \cdot (\lfloor \log_2 n \rfloor + 1) = O(n^\rho \rho^{-1} \log n)$:
- (Diameter) every $R \in \mathcal{R}$ has width at most $\Delta$,
- (Covering) for every $x \in X$, some $R \in \mathcal{R}$ contains $B_\infty(x, \Delta / \beta)$,
- (Sparsity) every $x \in \ell_\infty^d$ belongs to at most $s$ rectangles in $\mathcal{R}$,
- $\mathcal{C}(\mathcal{R})$ is a $(\beta, s, \Delta)$-neighborhood cover of $X$, and
- the algorithm runs in deterministic real-RAM time $O(n^{1+\rho} \rho^{-1} d^2 \log n)$. -/
theorem thm_sparse_cover_ell_infty {d : ℕ} (hd : 0 < d) (X : Finset (LInfty d))
    {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let res := sparseCoverAlg hd X Δ ρ hΔ hρ0 hρ1
    let rects := res.val
    let β := coverBeta d ρ
    let rounds := Nat.ceil ((X.card : ℝ) ^ ρ / ρ)
    let s := rounds * (Nat.log 2 X.card + 1)
    let clusters : List (Set ↥(X : Set (LInfty d))) :=
      rects.map (fun R => {x : ↥(X : Set (LInfty d)) | (x : LInfty d) ∈ R.toSet})
    (∀ R ∈ rects, R.width ≤ Δ) ∧
    (∀ x ∈ X, ∃ R ∈ rects, Metric.closedBall x (Δ / β) ⊆ R.toSet) ∧
    (∀ x : LInfty d, Nat.card {i : Fin rects.length // x ∈ rects[i].toSet} ≤ s) ∧
    IsNeighborhoodCover clusters β s Δ ∧
    (X.Nonempty → (res.steps : ℝ) ≤
      (rounds : ℝ) * (112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log (X.card : ℝ) +
        30 * (d : ℝ) * (X.card : ℝ)) + 2 * (d : ℝ) * (X.card : ℝ)) := by
  classical
  set β := coverBeta d ρ
  set D := enclosingCube X (Δ / β)
  set rounds := Nat.ceil ((X.card : ℝ) ^ ρ / ρ)
  have hmarginX : ∀ x ∈ X, D.HasBoundaryMargin x (Δ / β) :=
    fun x hx => enclosingCube_hasBoundaryMargin hx
  -- Define the exact terminal sequence `termSeq k` produced by iterating `scaledCoverAlg`.
  set termSeq := sparseCoverTermSeq hd D X Δ ρ hΔ hρ0 hρ1
  have hterm_sub : ∀ k, termSeq k ⊆ X := by
    intro k
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ m ih =>
      change sparseCoverTermSeq hd D X Δ ρ hΔ hρ0 hρ1 (m + 1) ⊆ X
      unfold sparseCoverTermSeq
      dsimp only
      split_ifs with hne
      · exact (lem_terminal_reduction hd D X (termSeq m) ih hΔ hρ0 hρ1
          (fun x hx => hmarginX x (ih hx))).1.trans ih
      · exact Finset.empty_subset _
  have hterm_step : ∀ k, ((termSeq (k + 1)).card : ℝ) ≤
      ((termSeq k).card : ℝ) - ((termSeq k).card : ℝ) ^ (1 - ρ) := by
    intro k
    by_cases hne : (termSeq k).Nonempty
    · have hstep_eq : termSeq (k + 1) =
          (scaledCoverAlg hd D X (termSeq k) Δ ρ hΔ hρ0 hρ1).val.newTerminals := by
        simp [termSeq, sparseCoverTermSeq, hne]
      rw [hstep_eq]
      exact (lem_terminal_reduction hd D X (termSeq k) (hterm_sub k) hΔ hρ0 hρ1
        (fun x hx => hmarginX x (hterm_sub k hx))).2.1
    · have h0 : termSeq k = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      have hstep_eq : termSeq (k + 1) = ∅ := by simp [termSeq, sparseCoverTermSeq, hne]
      rw [hstep_eq, h0, Finset.card_empty, Nat.cast_zero,
        Real.zero_rpow (by linarith : (1 : ℝ) - ρ ≠ 0), sub_zero]
  have hterm_zero : termSeq rounds = ∅ := by
    have h0 := terminal_reduction_rounds_le hρ0 hρ1 (fun k => (termSeq k).card) hterm_step
    exact Finset.card_eq_zero.1 h0
  -- Inductive properties of `sparseCoverLoop`.
  have hloop : ∀ k (T : Finset (LInfty d)), T ⊆ X →
      let loop := sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 k T
      loop.val.1 ⊆ T ∧
      (∀ R ∈ loop.val.2, R.width ≤ Δ) ∧
      (∀ x ∈ T \ loop.val.1, ∃ R ∈ loop.val.2, Metric.closedBall x (Δ / β) ⊆ R.toSet) ∧
      (∀ x : LInfty d,
        Nat.card {i : Fin loop.val.2.length // x ∈ loop.val.2[i].toSet} ≤
          k * (Nat.log 2 X.card + 1)) ∧
      (X.Nonempty → (loop.steps : ℝ) ≤
        (k : ℝ) * (112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log (X.card : ℝ) +
          30 * (d : ℝ) * (X.card : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro T _
      refine ⟨Finset.Subset.refl _, fun _ h => by simp [sparseCoverLoop] at h,
        fun _ h => by simp [sparseCoverLoop] at h, fun _ => by simp [sparseCoverLoop],
        fun _ => by simp [sparseCoverLoop]⟩
    | succ m ih =>
      intro T hTX
      by_cases hTne : T.Nonempty
      · have hloop_eq : sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 (m + 1) T =
            let res := scaledCoverAlg hd D X T Δ ρ hΔ hρ0 hρ1
            let rest := sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 m res.val.newTerminals
            ⟨(rest.val.1, res.val.rects ++ rest.val.2), res.steps + rest.steps⟩ := by
          simp [sparseCoverLoop, hTne]
        have hred := lem_terminal_reduction hd D X T hTX hΔ hρ0 hρ1
          (fun x hx => hmarginX x (hTX hx))
        rcases hred with ⟨hsub1, _, hrect1, hcov1, hpw1, hlen1, hsteps1⟩
        set res1 := scaledCoverAlg hd D X T Δ ρ hΔ hρ0 hρ1
        have hT1X : res1.val.newTerminals ⊆ X := hsub1.trans hTX
        have ih1 := ih res1.val.newTerminals hT1X
        rcases ih1 with ⟨hsub2, hrect2, hcov2, hsp2, hsteps2⟩
        set rest := sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 m res1.val.newTerminals
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hloop_eq]; exact hsub2.trans hsub1
        · rw [hloop_eq]
          intro R hR
          rcases List.mem_append.1 hR with h1 | h2
          · exact (hrect1 R h1).2
          · exact hrect2 R h2
        · rw [hloop_eq]
          intro x hx
          rw [Finset.mem_sdiff] at hx
          by_cases hx1 : x ∈ res1.val.newTerminals
          · obtain ⟨R, hR, hball⟩ := hcov2 x (Finset.mem_sdiff.2 ⟨hx1, hx.2⟩)
            exact ⟨R, List.mem_append_right _ hR, hball⟩
          · obtain ⟨R, hR, hball⟩ := hcov1 x (Finset.mem_sdiff.2 ⟨hx.1, hx1⟩)
            exact ⟨R, List.mem_append_left _ hR, hball⟩
        · intro x
          have hcongr : ∀ {L₁ L₂ : List (AxisRect d)}, L₁ = L₂ →
              Nat.card {i : Fin L₁.length // x ∈ L₁[i].toSet} =
              Nat.card {i : Fin L₂.length // x ∈ L₂[i].toSet} := by
            rintro _ _ rfl; rfl
          rw [hcongr (congrArg (fun z => z.val.2) hloop_eq)]
          have h1 : Nat.card {i : Fin res1.val.rects.length // x ∈ res1.val.rects[i].toSet} ≤
              Nat.log 2 X.card + 1 := by
            have hc := card_mem_flatten_le_length hpw1 x
            refine hc.trans (hlen1.trans ?_)
            split_ifs
            · exact Nat.zero_le _
            · exact Nat.add_le_add_right (Nat.log_mono_right (Finset.card_le_card hTX)) 1
          have h2 := hsp2 x
          have happ := card_mem_append_le res1.val.rects rest.val.2 x
          calc Nat.card {i : Fin (res1.val.rects ++ rest.val.2).length //
                x ∈ (res1.val.rects ++ rest.val.2)[i].toSet}
              ≤ Nat.card {i : Fin res1.val.rects.length // x ∈ res1.val.rects[i].toSet} +
                Nat.card {i : Fin rest.val.2.length // x ∈ rest.val.2[i].toSet} := happ
            _ ≤ (Nat.log 2 X.card + 1) + m * (Nat.log 2 X.card + 1) := Nat.add_le_add h1 h2
            _ = (m + 1) * (Nat.log 2 X.card + 1) := by ring
        · rw [hloop_eq]
          intro hXne
          have h1 := hsteps1 hTne
          have h2 := hsteps2 hXne
          have hlog_mono : Real.log (T.card : ℝ) ≤ Real.log (X.card : ℝ) :=
            Real.log_le_log (by exact_mod_cast hTne.card_pos)
              (by exact_mod_cast Finset.card_le_card hTX)
          have h1' : (res1.steps : ℝ) ≤
              112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log (X.card : ℝ) +
                30 * (d : ℝ) * (X.card : ℝ) := by
            have := mul_le_mul_of_nonneg_left hlog_mono
              (by positivity : 0 ≤ 112 * (d : ℝ) ^ 2 * (X.card : ℝ))
            linarith
          dsimp only
          push_cast
          linarith
      · have hloop_eq : sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 (m + 1) T = Timed.pure (T, []) := by
          simp [sparseCoverLoop, hTne]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hloop_eq]; exact Finset.Subset.refl _
        · rw [hloop_eq]; intro _ h; simp at h
        · rw [hloop_eq]; intro _ h; simp at h
        · intro x
          have hcongr : ∀ {L₁ L₂ : List (AxisRect d)}, L₁ = L₂ →
              Nat.card {i : Fin L₁.length // x ∈ L₁[i].toSet} =
              Nat.card {i : Fin L₂.length // x ∈ L₂[i].toSet} := by
            rintro _ _ rfl; rfl
          rw [hcongr (congrArg (fun z => z.val.2) hloop_eq)]
          simp only [Timed.pure_val]
          rw [Nat.card_eq_fintype_card]
          have : IsEmpty {i : Fin ([] : List (AxisRect d)).length //
              x ∈ ([] : List (AxisRect d))[i].toSet} :=
            ⟨fun ⟨i, _⟩ => Fin.elim0 i⟩
          simp
        · rw [hloop_eq]
          intro hXne
          simp only [Timed.pure_steps, Nat.cast_zero]
          have hX1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXne.card_pos
          have hlog : 0 ≤ Real.log (X.card : ℝ) := Real.log_nonneg hX1
          positivity
  -- Connect the final terminal set of `sparseCoverLoop` to `termSeq rounds = ∅`.
  have hloop_term : ∀ k m, (sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 k (termSeq m)).val.1 =
      termSeq (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp [sparseCoverLoop]
    | succ r ih =>
      intro m
      by_cases hne : (termSeq m).Nonempty
      · have hloop_eq : sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 (r + 1) (termSeq m) =
            let res := scaledCoverAlg hd D X (termSeq m) Δ ρ hΔ hρ0 hρ1
            let rest := sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 r res.val.newTerminals
            ⟨(rest.val.1, res.val.rects ++ rest.val.2), res.steps + rest.steps⟩ := by
          simp [sparseCoverLoop, hne]
        have hstep_eq : (scaledCoverAlg hd D X (termSeq m) Δ ρ hΔ hρ0 hρ1).val.newTerminals =
            termSeq (m + 1) := by
          simp [termSeq, sparseCoverTermSeq, hne]
        rw [hloop_eq]
        dsimp only
        rw [hstep_eq, ih (m + 1)]
        congr 1; omega
      · have hloop_eq : sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 (r + 1) (termSeq m) =
            Timed.pure (termSeq m, []) := by
          simp [sparseCoverLoop, hne]
        have h0 : termSeq m = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        have hstay : ∀ j, termSeq (m + j) = ∅ := by
          intro j
          induction j with
          | zero => simpa using h0
          | succ q ihq =>
            rw [show m + (q + 1) = (m + q) + 1 by omega]
            have hne_q : ¬ (termSeq (m + q)).Nonempty := by rw [ihq]; simp
            simp [termSeq, sparseCoverTermSeq, hne_q]
        rw [hloop_eq, Timed.pure_val, h0, hstay (r + 1)]
  have hfinal_empty :
      (sparseCoverLoop hd D X Δ ρ hΔ hρ0 hρ1 rounds X).val.1 = ∅ := by
    have h := hloop_term rounds 0
    simpa [termSeq, sparseCoverTermSeq, hterm_zero] using h
  rcases hloop rounds X (Finset.Subset.refl X) with ⟨_, hdiam, hcov, hsp, htime⟩
  rw [hfinal_empty, Finset.sdiff_empty] at hcov
  dsimp only [sparseCoverAlg]
  refine ⟨hdiam, hcov, hsp, ?_, ?_⟩
  · -- Neighborhood cover property on the subtype `↥(X : Set (LInfty d))`
    refine ⟨?_, ?_, ?_⟩
    · intro S hS x hx y hy
      rw [List.mem_map] at hS
      obtain ⟨R, hR, rfl⟩ := hS
      exact (AxisRect.dist_le_width hx hy).trans (hdiam R hR)
    · intro x
      obtain ⟨R, hR, hball⟩ := hcov x.1 x.2
      refine ⟨{y : ↥(X : Set (LInfty d)) | (y : LInfty d) ∈ R.toSet},
        List.mem_map.2 ⟨R, hR, rfl⟩, fun y hy => hball hy⟩
    · intro x
      rw [card_mem_map_eq]
      exact hsp x.1
  · intro hXne
    have hX1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXne.card_pos
    have hd_le : (d : ℝ) ≤ (d : ℝ) * (X.card : ℝ) := by nlinarith
    have ht := htime hXne
    push_cast
    linarith

end Papers.arxiv_2608_22488
