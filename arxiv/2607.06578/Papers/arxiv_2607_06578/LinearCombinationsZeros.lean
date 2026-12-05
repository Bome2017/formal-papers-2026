module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.LinearCombinationsAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Zeros in `(-1, 0)` and Inductive Sign Helpers for GKP Linear Combinations

Formalizes Theorem 1.3, Part (1) (`\label{th6.3i-1}`, `GKP-pol-para-arxiv.tex`, lines 235–240
and 1227–1236) of Durán, Pérez, and Varona, together with the intermediate-value, interlacing,
flip-count, and sign-at-`-1` lemmas used in the inductive proof of Theorem 1.3, Part (2).

## Main declarations

* `gkpLinComb_allRealSimpleZeros_Ioo_interlaces_of_roots_Ioo`: Theorem 1.3, Part (1)
  (`\label{th6.3i-1}`): if all roots of `P` lie in `(v + u, v - u)`, then for all `n ≥ K`,
  `q_n^{v, u}` has only simple real zeros in `(-1, 0)` and `q_{n+1}^{v, u}` interlaces `q_n^{v, u}`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

namespace Papers.arxiv_2607_06578

section AffineAndReflectionHelpers

private lemma comp_affineShift_unshift (q : ℝ[X]) :
    (q.comp (C (1 / 2 : ℝ) * (X - 1))).comp (C 2 * X + 1) = q := by
  rw [comp_assoc]; convert comp_X using 2
  simp only [mul_comp, sub_comp, C_comp, X_comp, one_comp]
  rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, C_1,
    one_mul]

private lemma comp_affineUnshift_shift (p : ℝ[X]) :
    (p.comp (C 2 * X + 1)).comp (C (1 / 2 : ℝ) * (X - 1)) = p := by
  rw [comp_assoc]; convert comp_X using 2
  simp only [add_comp, mul_comp, C_comp, X_comp, one_comp]
  rw [← mul_assoc, ← C_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, C_1, one_mul, sub_add_cancel]

private lemma comp_affineShift_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : p.comp (C 2 * X + 1) ≠ 0 :=
  fun h ↦ hp (by have h0 := congrArg (fun r ↦ r.comp (C (1 / 2 : ℝ) * (X - 1))) h
                 rwa [comp_affineUnshift_shift, zero_comp] at h0)

private lemma realZeroSet_comp_affineShift {p : ℝ[X]} (hp : p ≠ 0) :
    realZeroSet (p.comp (C 2 * X + 1)) = (realZeroSet p).image (fun y ↦ (y - 1) / 2) := by
  ext x; rw [mem_realZeroSet_iff (comp_affineShift_ne_zero hp), eval_comp, mem_image]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
  refine ⟨fun hx ↦ ⟨2 * x + 1, (mem_realZeroSet_iff hp).mpr hx, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  rw [mem_realZeroSet_iff hp] at hy; rw [← hyx, show 2 * ((y - 1) / 2) + 1 = y by ring]; exact hy

private lemma allRealSimpleZeros_comp_affineShift_iff (p : ℝ[X]) :
    AllRealSimpleZeros (p.comp (C 2 * X + 1)) ↔ AllRealSimpleZeros p := by
  have hdeg : (p.comp (C 2 * X + 1)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X 2 (by norm_num),
      mul_one]
    rw [natDegree_one, natDegree_C_mul_X 2 (by norm_num)]; exact zero_lt_one
  rw [allRealSimpleZeros_iff_card_eq_natDegree, allRealSimpleZeros_iff_card_eq_natDegree]
  refine ⟨fun ⟨hne, hcard⟩ ↦ ?_, fun ⟨hp, hcard⟩ ↦ ?_⟩
  · have hp : p ≠ 0 := fun h ↦ hne (by simp [h])
    rw [realZeroSet_comp_affineShift hp, card_image_of_injective _ (fun a b hab ↦ by linarith),
      hdeg] at hcard
    exact ⟨hp, hcard⟩
  · rw [realZeroSet_comp_affineShift hp, card_image_of_injective _ (fun a b hab ↦ by linarith),
      hdeg]
    exact ⟨comp_affineShift_ne_zero hp, hcard⟩

private lemma interlaces_image_strictMono {U V : Finset ℝ} {f : ℝ → ℝ} (hf : StrictMono f)
    (h : Interlaces U V) : Interlaces (U.image f) (V.image f) := by
  obtain ⟨hcard, hUV, hVU⟩ := h
  have hU := card_image_of_injective U hf.injective
  have hV := card_image_of_injective V hf.injective
  have hemb : ∀ (W : Finset ℝ) (hW : (W.image f).card = W.card) (i : Fin W.card),
      (W.image f).orderEmbOfFin rfl ⟨i.1, by omega⟩ = f (W.orderEmbOfFin rfl i) := fun W hW i ↦
    (congrFun (Finset.orderEmbOfFin_unique (s := W.image f) (h := rfl)
      (f := fun k : Fin (W.image f).card ↦ f (W.orderEmbOfFin rfl ⟨k.1, by omega⟩))
      (fun k ↦ mem_image_of_mem f (orderEmbOfFin_mem _ _ _))
      (fun a b hab ↦ hf ((W.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab))))
      ⟨i.1, by omega⟩).symm
  refine ⟨by omega, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hemb U hU ⟨i.1, by omega⟩, hemb V hV ⟨i.1, by omega⟩]; exact hf (hUV ⟨i.1, by omega⟩)
  · rw [hemb V hV ⟨i.1, by omega⟩, hemb U hU ⟨i.1 + 1, by omega⟩]; exact hf (hVU ⟨i.1, by omega⟩)

private lemma comp_neg_one_sub_involutive (p : ℝ[X]) : (p.comp (-1 - X)).comp (-1 - X) = p := by
  rw [comp_assoc]; convert comp_X using 2; ext; simp

/-- `p(-1 - X)` has all real simple zeros iff `p` does. -/
lemma allRealSimpleZeros_comp_neg_one_sub_iff (p : ℝ[X]) :
    AllRealSimpleZeros (p.comp (-1 - X)) ↔ AllRealSimpleZeros p := by
  have hlin : (-1 - X : ℝ[X]) = C (-1 : ℝ) * X + C (-1 : ℝ) := by
    simp only [map_neg, map_one]; ring
  have hdeg : (p.comp (-1 - X)).natDegree = p.natDegree := by
    rw [hlin, natDegree_comp, natDegree_add_eq_left_of_natDegree_lt,
      natDegree_C_mul_X (-1) (by norm_num), mul_one]
    rw [natDegree_C, natDegree_C_mul_X (-1) (by norm_num)]; exact zero_lt_one
  have hzero : ∀ {q : ℝ[X]} (hq : q ≠ 0),
      realZeroSet (q.comp (-1 - X)) = (realZeroSet q).image (fun y ↦ -1 - y) := by
    intro q hq
    have hq' : q.comp (-1 - X) ≠ 0 := fun hz ↦ hq (by
      have h0 := congrArg (fun r : ℝ[X] ↦ r.comp (-1 - X)) hz
      rwa [comp_neg_one_sub_involutive, zero_comp] at h0)
    ext x; rw [mem_realZeroSet_iff hq', eval_comp, mem_image]
    simp only [eval_sub, eval_neg, eval_one, eval_X]
    refine ⟨fun hx ↦ ⟨-1 - x, (mem_realZeroSet_iff hq).mpr hx, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    rw [mem_realZeroSet_iff hq] at hy; rw [← hyx, show -1 - (-1 - y) = y by ring]; exact hy
  rw [allRealSimpleZeros_iff_card_eq_natDegree, allRealSimpleZeros_iff_card_eq_natDegree]
  refine ⟨fun ⟨hne, hcard⟩ ↦ ?_, fun ⟨hp, hcard⟩ ↦ ?_⟩
  · have hp : p ≠ 0 := fun h ↦ hne (by simp [h])
    rw [hzero hp, card_image_of_injective _ (fun a b hab ↦ by linarith), hdeg] at hcard
    exact ⟨hp, hcard⟩
  · have hp' : p.comp (-1 - X) ≠ 0 := fun hz ↦ hp (by
      have h0 := congrArg (fun r : ℝ[X] ↦ r.comp (-1 - X)) hz
      rwa [comp_neg_one_sub_involutive, zero_comp] at h0)
    rw [hzero hp, card_image_of_injective _ (fun a b hab ↦ by linarith), hdeg]
    exact ⟨hp', hcard⟩

/-- Expansion of `\prod_{i=1}^K (X - C (\theta i))` in descending powers of `X` via elementary
symmetric polynomials of `truncNegSeq \theta K`. -/
lemma charPoly_eq_prod_elemSymmSeq (θ : ℕ → ℝ) (K : ℕ) :
    charPoly (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K =
      ∏ i ∈ Finset.Icc 1 K, (X - C (θ i)) := by
  have hprod : ∏ i ∈ Finset.Icc 1 K, (X - C (θ i)) =
      ∏ i ∈ Finset.Icc 1 K, (X + C (truncNegSeq θ K i)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hiK⟩ := Finset.mem_Icc.mp hi
    simp [truncNegSeq_def, hi1, hiK, sub_eq_add_neg]
  rw [hprod, prod_X_add_C_eq_sum_elemSymmSeq, ← Finset.sum_flip, charPoly_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

end AffineAndReflectionHelpers

section Theorem13Part1

/-- **Theorem 1.3, Part (1)** (`\label{th6.3i-1}`): assume `|v| + u < 0` and
`P(x) = \sum_{j=0}^K \gamma_j x^{K - j} = \prod_{i=1}^K (x - \theta_i)` has all its roots
`\theta_i` in `(v + u, v - u)`. Then for every `n ≥ K`, `q_n^{v, u}` has only simple real
zeros, all lying in `(-1, 0)`, and the zeros of `q_{n+1}^{v, u}` interlace those of `q_n^{v, u}`. -/
theorem gkpLinComb_allRealSimpleZeros_Ioo_interlaces_of_roots_Ioo {v u : ℝ} (h : |v| + u < 0)
    {γ θ : ℕ → ℝ} {K : ℕ}
    (hP : charPoly γ K = ∏ i ∈ Finset.Icc 1 K, (X - C (θ i)))
    (hθ : ∀ i ∈ Finset.Icc 1 K, θ i ∈ Set.Ioo (v + u) (v - u)) {n : ℕ} (hn : K ≤ n) :
    AllRealSimpleZeros (gkpLinComb v u γ K n) ∧
      (∀ x ∈ realZeroSet (gkpLinComb v u γ K n), x ∈ Set.Ioo (-1) 0) ∧
      Interlaces (realZeroSet (gkpLinComb v u γ K (n + 1)))
        (realZeroSet (gkpLinComb v u γ K n)) := by
  let φ : ℕ → ℝ := fun i ↦ truncNegSeq θ K i + v
  have hφ : ∀ j ≥ 1, |φ j| + u < 0 := fun j hj ↦ by
    dsimp only [φ, truncNegSeq_def]
    split_ifs with hjk
    · obtain ⟨hlo, hhi⟩ := hθ j (Finset.mem_Icc.mpr hjk)
      have habs : |-θ j + v| < -u := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · simpa using h
  have hmain := gkpSeq_allRealSimpleZeros_Ioo_interlaces (ψ := fun _ ↦ u) hφ
  have hqn := gkpLinComb_eq_comp_gkpSeq_add_const hP v u hn
  have hqn1 := gkpLinComb_eq_comp_gkpSeq_add_const hP v u (by omega : K ≤ n + 1)
  have hsimple_s : ∀ m : ℕ, AllRealSimpleZeros (gkpSeq φ (fun _ ↦ u) m) := fun m ↦ by
    rcases m with _ | m
    · rw [gkpSeq_zero]
      exact allRealSimpleZeros_iff_card_eq_natDegree.mpr
        ⟨one_ne_zero, by simp [realZeroSet_def, roots_one]⟩
    · exact (hmain.1 (m + 1) (by omega)).1
  have hne_s : ∀ m : ℕ, gkpSeq φ (fun _ ↦ u) m ≠ 0 :=
    fun m ↦ (allRealSimpleZeros_iff_card_eq_natDegree.mp (hsimple_s m)).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hqn, allRealSimpleZeros_comp_affineShift_iff]; exact hsimple_s n
  · intro x hx
    rw [hqn, realZeroSet_comp_affineShift (hne_s n), mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases n with _ | m
    · rw [gkpSeq_zero, realZeroSet_def, roots_one] at hy
      exact absurd hy (by simp)
    · obtain ⟨hy1, hy2⟩ := (hmain.1 (m + 1) (by omega)).2 y hy
      exact ⟨by linarith, by linarith⟩
  · rw [hqn1, hqn, realZeroSet_comp_affineShift (hne_s (n + 1)),
      realZeroSet_comp_affineShift (hne_s n)]
    exact interlaces_image_strictMono (fun a b hab ↦ by linarith) (hmain.2 n)

end Theorem13Part1

section Theorem13Part2Helpers

/-- Intermediate-value root existence on `(a, b)` when `P(a) * P(b) < 0`. -/
lemma exists_root_Ioo_of_eval_mul_lt {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : P.eval a * P.eval b < 0) : ∃ r ∈ Set.Ioo a b, P.eval r = 0 := by
  have ha : P.eval a ≠ 0 := fun h ↦ by simp [h] at hsign
  have hb : P.eval b ≠ 0 := fun h ↦ by simp [h] at hsign
  obtain ⟨r, hr, hreq⟩ : ∃ r ∈ Set.Icc a b, P.eval r = 0 := by
    rcases mul_neg_iff.mp hsign with ⟨_, _⟩ | ⟨_, _⟩
    · exact intermediate_value_Icc' hab.le (Polynomial.continuous P).continuousOn
        ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc hab.le (Polynomial.continuous P).continuousOn
        ⟨by linarith, by linarith⟩
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; exact ha hreq),
    lt_of_le_of_ne hr.2 (by rintro rfl; exact hb hreq)⟩, hreq⟩

private lemma sign_change_between_consecutive_zeros {f : ℝ[X]} (hf : AllRealSimpleZeros f)
    {a r b : ℝ} (har : a < r) (hrb : r < b) (hr0 : f.eval r = 0)
    (huniq : ∀ x ∈ Set.Icc a b, f.eval x = 0 → x = r) :
    f.eval a * f.eval b < 0 := by
  obtain ⟨hf_ne, _⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp hf
  obtain ⟨g, hfg⟩ := dvd_iff_isRoot.mpr hr0
  have hgr : g.eval r ≠ 0 := by
    intro hgr0
    obtain ⟨h, hgh⟩ := dvd_iff_isRoot.mpr hgr0
    have hdvd : (X - C r) ^ 2 ∣ f := ⟨h, by rw [hfg, hgh]; ring⟩
    have hrm := (le_rootMultiplicity_iff hf_ne).mpr hdvd
    have hrm1 : f.rootMultiplicity r ≤ 1 := by
      rw [← Polynomial.count_roots]
      exact Multiset.nodup_iff_count_le_one.mp hf.2.2 r
    omega
  have hg_ne : ∀ x ∈ Set.Icc a b, g.eval x ≠ 0 := fun x hx hgx ↦ by
    have hfx : f.eval x = 0 := by rw [hfg, eval_mul, hgx, mul_zero]
    exact hgr (huniq x hx hfx ▸ hgx)
  have hg_same : 0 < g.eval a * g.eval b := by
    by_contra hle; push Not at hle
    have hga := hg_ne a ⟨le_rfl, le_trans har.le hrb.le⟩
    have hgb := hg_ne b ⟨le_trans har.le hrb.le, le_rfl⟩
    have hlt : g.eval a * g.eval b < 0 := lt_of_le_of_ne hle (mul_ne_zero hga hgb)
    obtain ⟨x, hx, hgx⟩ := exists_root_Ioo_of_eval_mul_lt (lt_trans har hrb) hlt
    exact hg_ne x ⟨hx.1.le, hx.2.le⟩ hgx
  have hlin : (a - r) * (b - r) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [hfg, eval_mul, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C]
  nlinarith

/-- If `q = p_n + \phi_{K+1} p_{n-1}` with `\phi_{K+1} > 0` and the zeros of `p_n` in `(a, b)`
interlace those of `p_{n-1}` in `(a, b)`, then `q` alternates sign at consecutive zeros of `p_n`
and has at least `s - 1` simple/distinct zeros in `(a, E_{s-1})`. -/
lemma lower_bound_zeros_in_Ioo_of_interlaces {q p_n p_nm1 : ℝ[X]} (hq_ne : q ≠ 0)
    (hp_n : AllRealSimpleZeros p_n) (hp_nm1 : AllRealSimpleZeros p_nm1)
    {φ_last : ℝ} (hφ_pos : 0 < φ_last) (hrel : q = p_n + C φ_last * p_nm1)
    {a b : ℝ}
    (hint : Interlaces {x ∈ realZeroSet p_n | a < x ∧ x < b}
      {x ∈ realZeroSet p_nm1 | a < x ∧ x < b})
    {s : ℕ} (hs1 : 1 ≤ s)
    (hs_le : s ≤ ({x ∈ realZeroSet p_n | a < x ∧ x < b}).card) :
    let E := ({x ∈ realZeroSet p_n | a < x ∧ x < b}).orderEmbOfFin rfl
    (∀ k : ℕ, (hk : k + 1 < ({x ∈ realZeroSet p_n | a < x ∧ x < b}).card) →
      q.eval (E ⟨k, by omega⟩) * q.eval (E ⟨k + 1, hk⟩) < 0) ∧
    s - 1 ≤ ({z ∈ realZeroSet q | a < z ∧ z < E ⟨s - 1, by omega⟩}).card := by
  dsimp only
  obtain ⟨hcards, h1, h2⟩ := hint
  let S_n := {x ∈ realZeroSet p_n | a < x ∧ x < b}
  let S_nm1 := {x ∈ realZeroSet p_nm1 | a < x ∧ x < b}
  have hcards' : S_n.card = S_nm1.card ∨ S_n.card = S_nm1.card + 1 := hcards
  have hs_le' : s ≤ S_n.card := hs_le
  have hS_nm1_bounds : S_n.card - 1 ≤ S_nm1.card ∧ S_nm1.card ≤ S_n.card := by omega
  let E : Fin S_n.card ↪o ℝ := S_n.orderEmbOfFin rfl
  let E' : Fin S_nm1.card ↪o ℝ := S_nm1.orderEmbOfFin rfl
  have hsign : ∀ k : ℕ, (hk : k + 1 < S_n.card) →
      q.eval (E ⟨k, by omega⟩) * q.eval (E ⟨k + 1, hk⟩) < 0 := fun k hk ↦ by
    have hk_sub : k < S_n.card - 1 := by omega
    have hk_nm1 : k < S_nm1.card := lt_of_lt_of_le hk_sub hS_nm1_bounds.1
    have hEk_mem := Finset.mem_filter.mp (orderEmbOfFin_mem S_n rfl ⟨k, by omega⟩)
    have hEk1_mem := Finset.mem_filter.mp (orderEmbOfFin_mem S_n rfl ⟨k + 1, hk⟩)
    have hEk_zero : p_n.eval (E ⟨k, by omega⟩) = 0 :=
      (mem_realZeroSet_iff hp_n.1).mp hEk_mem.1
    have hEk1_zero : p_n.eval (E ⟨k + 1, hk⟩) = 0 :=
      (mem_realZeroSet_iff hp_n.1).mp hEk1_mem.1
    have hdk_mem := Finset.mem_filter.mp (orderEmbOfFin_mem S_nm1 rfl ⟨k, hk_nm1⟩)
    have hdk_zero : p_nm1.eval (E' ⟨k, hk_nm1⟩) = 0 :=
      (mem_realZeroSet_iff hp_nm1.1).mp hdk_mem.1
    have hlo_dk : E ⟨k, by omega⟩ < E' ⟨k, hk_nm1⟩ := by
      simpa [E, E'] using h1 ⟨k, hk_nm1⟩
    have hhi_dk : E' ⟨k, hk_nm1⟩ < E ⟨k + 1, hk⟩ := by
      simpa [E, E'] using h2 ⟨k, hk_sub⟩
    have huniq_dk : ∀ x ∈ Set.Icc (E ⟨k, by omega⟩) (E ⟨k + 1, hk⟩),
        p_nm1.eval x = 0 → x = E' ⟨k, hk_nm1⟩ := fun x hx hpx ↦ by
      have hx_ab : a < x ∧ x < b :=
        ⟨lt_of_lt_of_le hEk_mem.2.1 hx.1, lt_of_le_of_lt hx.2 hEk1_mem.2.2⟩
      have hx_S : x ∈ S_nm1 :=
        Finset.mem_filter.mpr ⟨(mem_realZeroSet_iff hp_nm1.1).mpr hpx, hx_ab⟩
      obtain ⟨j, rfl⟩ := (range_orderEmbOfFin S_nm1 rfl ▸ hx_S : x ∈ Set.range E')
      have hj_lt : j.1 < S_nm1.card := j.2
      have hj_eq : j.1 = k := by
        rcases lt_trichotomy j.1 k with hlt | rfl | hgt
        · have hkm1_sub : k - 1 < S_n.card - 1 := by omega
          have hkm1_nm1 : k - 1 < S_nm1.card := lt_of_lt_of_le hkm1_sub hS_nm1_bounds.1
          have hlt1 : E' j ≤ E' ⟨k - 1, hkm1_nm1⟩ :=
            E'.monotone (show j ≤ ⟨k - 1, hkm1_nm1⟩ from by change j.1 ≤ k - 1; omega)
          have hlt2 : E' ⟨k - 1, hkm1_nm1⟩ < E ⟨k, by omega⟩ := by
            have := h2 ⟨k - 1, hkm1_sub⟩
            simpa [E, E', show k - 1 + 1 = k by omega] using this
          linarith [hx.1]
        · rfl
        · have hkp1_nm1 : k + 1 < S_nm1.card :=
            lt_of_lt_of_le (by omega : k + 1 < j.1 + 1) (Nat.succ_le_of_lt hj_lt)
          have hgt1 : E ⟨k + 1, hk⟩ < E' ⟨k + 1, hkp1_nm1⟩ := by
            simpa [E, E'] using h1 ⟨k + 1, hkp1_nm1⟩
          have hgt2 : E' ⟨k + 1, hkp1_nm1⟩ ≤ E' j :=
            E'.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [hx.2]
      exact congrArg E' (Fin.ext hj_eq)
    have hpm1_sign := sign_change_between_consecutive_zeros hp_nm1 hlo_dk hhi_dk hdk_zero huniq_dk
    have hq_ek : q.eval (E ⟨k, by omega⟩) = φ_last * p_nm1.eval (E ⟨k, by omega⟩) := by
      rw [hrel, eval_add, eval_mul, eval_C, hEk_zero, zero_add]
    have hq_ek1 : q.eval (E ⟨k + 1, hk⟩) = φ_last * p_nm1.eval (E ⟨k + 1, hk⟩) := by
      rw [hrel, eval_add, eval_mul, eval_C, hEk1_zero, zero_add]
    rw [hq_ek, hq_ek1]
    have hsq : 0 < φ_last ^ 2 := sq_pos_of_pos hφ_pos
    nlinarith
  refine ⟨hsign, ?_⟩
  have hex : ∀ k : Fin (s - 1),
      ∃ z ∈ Set.Ioo (E ⟨k.1, by omega⟩) (E ⟨k.1 + 1, by omega⟩), q.eval z = 0 := fun k ↦
    exists_root_Ioo_of_eval_mul_lt
      (E.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))) (hsign k.1 (by omega))
  choose z hz_mem hz_zero using hex
  have hz_sm : StrictMono z := fun i j hij ↦ by
    have := E.monotone (show (⟨i.1 + 1, by omega⟩ : Fin S_n.card) ≤ ⟨j.1, by omega⟩ from
      Fin.mk_le_mk.mpr (by omega))
    linarith [(hz_mem i).2, (hz_mem j).1]
  have hsub : Finset.univ.image z ⊆ {z ∈ realZeroSet q | a < z ∧ z < E ⟨s - 1, by omega⟩} := by
    intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    have hE0 := (Finset.mem_filter.mp (orderEmbOfFin_mem S_n rfl ⟨0, by omega⟩)).2.1
    have hle1 : E ⟨0, by omega⟩ ≤ E ⟨k.1, by omega⟩ :=
      E.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
    have hle2 : E ⟨k.1 + 1, by omega⟩ ≤ E ⟨s - 1, by omega⟩ :=
      E.monotone (Fin.mk_le_mk.mpr (by omega))
    exact Finset.mem_filter.mpr ⟨(mem_realZeroSet_iff hq_ne).mpr (hz_zero k),
      by linarith [(hz_mem k).1], by linarith [(hz_mem k).2]⟩
  calc s - 1 = (Finset.univ.image z).card := by
        rw [Finset.card_image_of_injective _ hz_sm.injective, Finset.card_univ, Fintype.card_fin]
    _ ≤ ({z ∈ realZeroSet q | a < z ∧ z < E ⟨s - 1, by omega⟩}).card := Finset.card_le_card hsub

private lemma nth_eq_of_strictMono_range {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) :
    Nat.nth (· ∈ Set.range f) k = f k := by
  have hinf : (Set.ofPred (· ∈ Set.range f)).Infinite :=
    Set.infinite_range_of_injective hf.injective
  have hg_sm : StrictMono (Nat.nth (· ∈ Set.range f)) := Nat.nth_strictMono hinf
  have hg_range : Set.range (Nat.nth (· ∈ Set.range f)) = Set.range f :=
    Nat.range_nth_of_infinite hinf
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine le_antisymm ?_ ?_
    · have hmem : f k ∈ Set.range (Nat.nth (· ∈ Set.range f)) := by
        rw [hg_range]; exact ⟨k, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      have hkj : k ≤ j := by
        by_contra hlt; push Not at hlt
        have h1 := ih j hlt
        have h2 := hg_sm hlt
        have h3 := hf hlt
        omega
      calc Nat.nth (· ∈ Set.range f) k ≤ Nat.nth (· ∈ Set.range f) j := hg_sm.monotone hkj
        _ = f k := hj
    · have hmem : Nat.nth (· ∈ Set.range f) k ∈ Set.range f := by
        have h0 : Nat.nth (· ∈ Set.range f) k ∈ Set.range (Nat.nth (· ∈ Set.range f)) :=
          Set.mem_range_self k
        rwa [hg_range] at h0
      obtain ⟨j, hj⟩ := hmem
      have hkj : k ≤ j := by
        by_contra hlt; push Not at hlt
        have h1 := ih j hlt
        have h2 := hg_sm hlt
        have h3 := hf hlt
        omega
      calc f k ≤ f j := hf.monotone hkj
        _ = Nat.nth (· ∈ Set.range f) k := hj

/-- Flip-count and non-flip-enumeration comparison between `P` and `P_tilde = (X + C φ_last) * P`
when `φ_last > -u - v`. -/
lemma posFlip_changes_at_m0 {v u φ_last : ℝ} (h : |v| + u < 0) (hφ_gt : -u - v < φ_last)
    {P : ℝ[X]}
    (hP_tilde : ∀ l : ℕ, ((X + C φ_last) * P).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      ((X + C φ_last) * P).eval (-u + v + 2 * (l : ℝ)) ≠ 0) :
    let P_tilde := (X + C φ_last) * P
    let m₀ := Int.toNat ⌊(u + v + φ_last) / 2⌋
    0 < u + v - 2 * (m₀ : ℝ) + φ_last ∧
    u + v - 2 * (m₀ : ℝ) - 2 + φ_last < 0 ∧
    negFlipCount (-v) u P_tilde = negFlipCount (-v) u P ∧
    (¬ posFlipPred v u P m₀ → posFlipCount v u P_tilde = posFlipCount v u P + 1) ∧
    (posFlipPred v u P m₀ →
      let r := (Finset.Icc 0 m₀ \ posFlipFinset v u P).card + 1
      posFlipCount v u P_tilde = posFlipCount v u P - 1 ∧
      1 ≤ r ∧ r ≤ m₀ + 1 ∧
      posNonFlipEnum v u P_tilde r = m₀ ∧
      m₀ < posNonFlipEnum v u P r) := by
  classical
  dsimp only
  have hu : u < 0 := by have := abs_nonneg v; linarith
  set P_tilde : ℝ[X] := (X + C φ_last) * P
  set m₀ : ℕ := Int.toNat ⌊(u + v + φ_last) / 2⌋
  have hfl_nonneg : (0 : ℤ) ≤ ⌊(u + v + φ_last) / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  have hm₀_cast : (m₀ : ℝ) = (⌊(u + v + φ_last) / 2⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
  have hm₀_le : 2 * (m₀ : ℝ) ≤ u + v + φ_last := by
    have := Int.floor_le ((u + v + φ_last) / 2); linarith
  have hm₀_gt : u + v + φ_last < 2 * (m₀ : ℝ) + 2 := by
    have := Int.lt_floor_add_one ((u + v + φ_last) / 2); linarith
  have hm₀_ne : u + v - 2 * (m₀ : ℝ) + φ_last ≠ 0 := by
    intro hz; have h0 := (hP_tilde m₀).1
    dsimp only [P_tilde] at h0; rw [eval_mul, eval_add, eval_X, eval_C, hz, zero_mul] at h0
    exact h0 rfl
  have hpos_m₀ : 0 < u + v - 2 * (m₀ : ℝ) + φ_last := lt_of_le_of_ne (by linarith) hm₀_ne.symm
  have hneg_m₀ : u + v - 2 * (m₀ : ℝ) - 2 + φ_last < 0 := by linarith
  have hneg_eq : negFlipCount (-v) u P_tilde = negFlipCount (-v) u P := by
    have hfin : negFlipFinset (-v) u P_tilde = negFlipFinset (-v) u P := by
      ext l; simp only [mem_negFlipFinset_iff, negFlipPred_def, P_tilde, eval_mul, eval_add, eval_X,
        eval_C]
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hf1 : 0 < -u - -v + 2 * (l : ℝ) + φ_last := by linarith
      have hf2 : 0 < -u - -v + 2 * (l : ℝ) + 2 + φ_last := by linarith
      have hprod_pos : 0 < (-u - -v + 2 * (l : ℝ) + φ_last) *
          (-u - -v + 2 * (l : ℝ) + 2 + φ_last) := mul_pos hf1 hf2
      have hid : ((-u - -v + 2 * (l : ℝ) + φ_last) * P.eval (-u - -v + 2 * (l : ℝ))) *
          ((-u - -v + 2 * (l : ℝ) + 2 + φ_last) * P.eval (-u - -v + 2 * (l : ℝ) + 2)) =
          ((-u - -v + 2 * (l : ℝ) + φ_last) * (-u - -v + 2 * (l : ℝ) + 2 + φ_last)) *
          (P.eval (-u - -v + 2 * (l : ℝ)) * P.eval (-u - -v + 2 * (l : ℝ) + 2)) := by ring
      rw [hid]; exact ⟨fun hlt ↦ neg_of_mul_neg_right hlt hprod_pos.le,
        fun hlt ↦ mul_neg_of_pos_of_neg hprod_pos hlt⟩
    simp [negFlipCount_def, hfin]
  have hpos_iff_ne : ∀ l : ℕ, l ≠ m₀ → (posFlipPred v u P_tilde l ↔ posFlipPred v u P l) := by
    intro l hne
    simp only [posFlipPred_def, P_tilde, eval_mul, eval_add, eval_X, eval_C]
    have hfac_pos : 0 < (u + v - 2 * (l : ℝ) + φ_last) * (u + v - 2 * (l : ℝ) - 2 + φ_last) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (l : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hlt
        exact mul_pos (by linarith) (by linarith)
      · have hge : (m₀ : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hgt
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hid : ((u + v - 2 * (l : ℝ) + φ_last) * P.eval (u + v - 2 * (l : ℝ))) *
        ((u + v - 2 * (l : ℝ) - 2 + φ_last) * P.eval (u + v - 2 * (l : ℝ) - 2)) =
        ((u + v - 2 * (l : ℝ) + φ_last) * (u + v - 2 * (l : ℝ) - 2 + φ_last)) *
        (P.eval (u + v - 2 * (l : ℝ)) * P.eval (u + v - 2 * (l : ℝ) - 2)) := by ring
    rw [hid]; exact ⟨fun hlt ↦ neg_of_mul_neg_right hlt hfac_pos.le,
      fun hlt ↦ mul_neg_of_pos_of_neg hfac_pos hlt⟩
  have hpos_iff_m₀ : posFlipPred v u P_tilde m₀ ↔ ¬ posFlipPred v u P m₀ := by
    simp only [posFlipPred_def, P_tilde, eval_mul, eval_add, eval_X, eval_C]
    have hfac_neg : (u + v - 2 * (m₀ : ℝ) + φ_last) * (u + v - 2 * (m₀ : ℝ) - 2 + φ_last) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hid : ((u + v - 2 * (m₀ : ℝ) + φ_last) * P.eval (u + v - 2 * (m₀ : ℝ))) *
        ((u + v - 2 * (m₀ : ℝ) - 2 + φ_last) * P.eval (u + v - 2 * (m₀ : ℝ) - 2)) =
        ((u + v - 2 * (m₀ : ℝ) + φ_last) * (u + v - 2 * (m₀ : ℝ) - 2 + φ_last)) *
        (P.eval (u + v - 2 * (m₀ : ℝ)) * P.eval (u + v - 2 * (m₀ : ℝ) - 2)) := by ring
    have hP_ne0 : P.eval (u + v - 2 * (m₀ : ℝ)) * P.eval (u + v - 2 * (m₀ : ℝ) - 2) ≠ 0 := by
      have h1 := (hP_tilde m₀).1; have h2 := (hP_tilde (m₀ + 1)).1
      dsimp only [P_tilde] at h1 h2; rw [eval_mul] at h1 h2
      have harg : u + v - 2 * ((m₀ + 1 : ℕ) : ℝ) = u + v - 2 * (m₀ : ℝ) - 2 := by push_cast; ring
      rw [harg] at h2
      exact mul_ne_zero (by simpa using right_ne_zero_of_mul h1) (right_ne_zero_of_mul h2)
    rw [hid]
    refine ⟨fun hlt hpos ↦ by nlinarith, fun hnot ↦ ?_⟩
    have hgt : 0 < P.eval (u + v - 2 * (m₀ : ℝ)) * P.eval (u + v - 2 * (m₀ : ℝ) - 2) :=
      lt_of_le_of_ne (not_lt.mp hnot) hP_ne0.symm
    exact mul_neg_of_neg_of_pos hfac_neg hgt
  refine ⟨hpos_m₀, hneg_m₀, hneg_eq, ?_, ?_⟩
  · intro hnot
    have hfin : posFlipFinset v u P_tilde = insert m₀ (posFlipFinset v u P) := by
      ext l; simp only [mem_posFlipFinset_iff, Finset.mem_insert]
      by_cases hlm : l = m₀
      · subst hlm; simp [hpos_iff_m₀, hnot]
      · simp [hlm, hpos_iff_ne l hlm]
    have hnot_mem : m₀ ∉ posFlipFinset v u P := by simpa using hnot
    simp [posFlipCount_def, hfin, Finset.card_insert_of_notMem hnot_mem]
  · intro hmem_m₀
    have hfin : posFlipFinset v u P_tilde = (posFlipFinset v u P).erase m₀ := by
      ext l; simp only [mem_posFlipFinset_iff, Finset.mem_erase]
      by_cases hlm : l = m₀
      · subst hlm; simp [hpos_iff_m₀, hmem_m₀]
      · simp [hlm, hpos_iff_ne l hlm]
    have hmem_fin : m₀ ∈ posFlipFinset v u P := mem_posFlipFinset_iff.mpr hmem_m₀
    have hcard_eq : posFlipCount v u P_tilde = posFlipCount v u P - 1 := by
      simp [posFlipCount_def, hfin, Finset.card_erase_of_mem hmem_fin]
    let B : Finset ℕ := Finset.Icc 0 m₀ \ posFlipFinset v u P
    let r : ℕ := B.card + 1
    have hB_not : ∀ {x}, x ∈ B → ¬ posFlipPred v u P x :=
      fun hx hp ↦ (Finset.mem_sdiff.mp hx).2 (mem_posFlipFinset_iff.mpr hp)
    have hr1 : 1 ≤ r := by omega
    have hr_le : r ≤ m₀ + 1 := by
      have hsub : B ⊆ (Finset.Icc 0 m₀).erase m₀ := fun l hl ↦ by
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ hB_not hl (h ▸ hmem_m₀), (Finset.mem_sdiff.mp hl).1⟩
      have hle_er := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨Nat.zero_le m₀, le_rfl⟩)] at hle_er
      simp only [Nat.card_Icc, tsub_zero, add_tsub_cancel_right] at hle_er
      change B.card ≤ m₀ at hle_er; dsimp only [r]; omega
    let E_B : Fin B.card ↪o ℕ := B.orderEmbOfFin rfl
    have hB_lt : ∀ i : Fin B.card, E_B i < m₀ := fun i ↦ by
      have hmem_i := orderEmbOfFin_mem B rfl i
      have hle_m₀ := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hmem_i).1).2
      exact lt_of_le_of_ne hle_m₀ (fun h ↦ hB_not hmem_i (h ▸ hmem_m₀))
    have hinf_P : (Set.ofPred (fun l : ℕ ↦ ¬ posFlipPred v u P l)).Infinite := by
      have huniv : Set.ofPred (fun l : ℕ ↦ ¬ posFlipPred v u P l) =
          Set.univ \ {l : ℕ | posFlipPred v u P l} := by ext l; simp
      rw [huniv]; exact Set.infinite_univ.sdiff (finite_posFlipPred v u P)
    have hprefix : ∀ (k : ℕ) (hk : k < B.card),
        posNonFlipEnum v u P (k + 1) = E_B ⟨k, hk⟩ := by
      intro k hk
      simp only [posNonFlipEnum_def, Nat.le_add_left 1 k, ↓reduceIte, Nat.add_sub_cancel]
      induction k with
      | zero =>
        rw [Nat.nth_zero, csInf_eq_of_forall_ge_of_forall_gt_exists_lt]
        · exact ⟨E_B ⟨0, hk⟩, hB_not (orderEmbOfFin_mem B rfl ⟨0, hk⟩)⟩
        · intro l hl
          by_cases hlm : l ≤ m₀
          · have hlB : l ∈ B := Finset.mem_sdiff.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le l, hlm⟩, fun hm ↦ hl (mem_posFlipFinset_iff.mp hm)⟩
            obtain ⟨j, rfl⟩ := (range_orderEmbOfFin B rfl ▸ hlB : l ∈ Set.range E_B)
            exact E_B.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
          · exact le_trans (hB_lt ⟨0, hk⟩).le (by omega)
        · intro w hw
          exact ⟨E_B ⟨0, hk⟩, hB_not (orderEmbOfFin_mem B rfl ⟨0, hk⟩), hw⟩
      | succ k ih =>
        have hk' : k < B.card := by omega
        have hprev := ih hk'
        have hlt_step := E_B.strictMono (show (⟨k, hk'⟩ : Fin B.card) < ⟨k + 1, hk⟩ from
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        refine le_antisymm ?_ ?_
        · have hmem : E_B ⟨k + 1, hk⟩ ∈
              Set.range (Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l)) := by
            rw [Nat.range_nth_of_infinite hinf_P]
            exact hB_not (orderEmbOfFin_mem B rfl ⟨k + 1, hk⟩)
          obtain ⟨j, hj⟩ := hmem
          have hkj : k + 1 ≤ j := by
            by_contra hlt; push Not at hlt
            have hle := (Nat.nth_strictMono hinf_P).monotone (show j ≤ k by omega)
            omega
          calc Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l) (k + 1) ≤
                Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l) j :=
              (Nat.nth_strictMono hinf_P).monotone hkj
            _ = E_B ⟨k + 1, hk⟩ := hj
        · have hp_nth : ¬ posFlipPred v u P
              (Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l) (k + 1)) :=
            Nat.nth_mem_of_infinite hinf_P (k + 1)
          have hgt_k : E_B ⟨k, hk'⟩ < Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l) (k + 1) := by
            rw [← hprev]; exact (Nat.nth_strictMono hinf_P) (Nat.lt_succ_self k)
          by_contra hlt_e; push Not at hlt_e
          have hle_m₀ : Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l) (k + 1) ≤ m₀ :=
            le_trans hlt_e.le (hB_lt ⟨k + 1, hk⟩).le
          have hmem_B : Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l) (k + 1) ∈ B :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle_m₀⟩,
              fun hm ↦ hp_nth (mem_posFlipFinset_iff.mp hm)⟩
          have hmem_range : Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l) (k + 1) ∈ Set.range E_B :=
            range_orderEmbOfFin B rfl ▸ hmem_B
          obtain ⟨j, hj⟩ := hmem_range
          have hkj : k < j.1 := E_B.lt_iff_lt.mp (hj.symm ▸ hgt_k)
          have hle_j : E_B ⟨k + 1, hk⟩ ≤ E_B j :=
            E_B.monotone (Fin.mk_le_mk.mpr (by omega))
          omega
    have hm₀_lt_P : m₀ < posNonFlipEnum v u P r := by
      by_contra hle; push Not at hle
      have hnot_P := not_posFlipPred_posNonFlipEnum (v := v) (u := u) (P := P) hr1
      have hmem_B : posNonFlipEnum v u P r ∈ B :=
        Finset.mem_sdiff.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, fun hm ↦ hnot_P (mem_posFlipFinset_iff.mp hm)⟩
      have hmem_range : posNonFlipEnum v u P r ∈ Set.range E_B :=
        range_orderEmbOfFin B rfl ▸ hmem_B
      obtain ⟨j, hj⟩ := hmem_range
      have hpre := (hprefix j.1 j.2).trans hj
      have hinj := (strictMonoOn_posNonFlipEnum v u P).injOn
        (show (j.1 + 1 : ℕ) ∈ {x : ℕ | 1 ≤ x} by simp)
        (show r ∈ {x : ℕ | 1 ≤ x} by simp [hr1]) hpre
      dsimp only [r] at hinj; omega
    let f : ℕ → ℕ := fun k ↦
      if k < B.card then posNonFlipEnum v u P (k + 1)
      else if k = B.card then m₀
      else posNonFlipEnum v u P k
    have hf_sm : StrictMono f := fun a b hab ↦ by
      dsimp only [f]
      split_ifs with ha1 ha2 hb1 hb2 hb3 hb4
      · exact strictMonoOn_posNonFlipEnum v u P (by simp) (by simp) (by omega)
      · rw [hprefix a ha1]; exact hB_lt ⟨a, ha1⟩
      · exact lt_trans (by rw [hprefix a ha1]; exact hB_lt ⟨a, ha1⟩)
          (lt_of_lt_of_le hm₀_lt_P
            ((strictMonoOn_posNonFlipEnum v u P).monotoneOn (by simp [hr1]) (by simp; omega)
              (by dsimp only [r]; omega)))
      · omega
      · omega
      · exact lt_of_lt_of_le hm₀_lt_P
          ((strictMonoOn_posNonFlipEnum v u P).monotoneOn (by simp [hr1]) (by simp; omega)
            (by dsimp only [r]; omega))
      · omega
      · omega
      · exact strictMonoOn_posNonFlipEnum v u P (by simp; omega) (by simp; omega) hab
    have hf_range : (fun l : ℕ ↦ ¬ posFlipPred v u P_tilde l) = (· ∈ Set.range f) := by
      ext l; simp only [Set.mem_range]
      refine ⟨fun hl ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · by_cases hlm : l = m₀
        · subst hlm; refine ⟨B.card, ?_⟩; dsimp only [f]; simp
        · have hlP : ¬ posFlipPred v u P l := fun hp ↦ hl ((hpos_iff_ne l hlm).mpr hp)
          obtain ⟨j, hj1, rfl⟩ := exists_posNonFlipEnum_eq hlP
          by_cases hjB : j - 1 < B.card
          · refine ⟨j - 1, ?_⟩; dsimp only [f]
            simp only [hjB, ↓reduceIte, show j - 1 + 1 = j by omega]
          · refine ⟨j, ?_⟩; dsimp only [f]
            have hne_B : j ≠ B.card := by omega
            have hjB' : ¬ j < B.card := by omega
            simp only [hjB', hne_B, ↓reduceIte]
      · rw [← hk]; dsimp only [f]; split_ifs with hk1 hk2
        · have hne : posNonFlipEnum v u P (k + 1) ≠ m₀ := by
            rw [hprefix k hk1]; exact (hB_lt ⟨k, hk1⟩).ne
          rw [hpos_iff_ne _ hne]
          exact not_posFlipPred_posNonFlipEnum (by omega)
        · exact fun h ↦ (hpos_iff_m₀.mp h) hmem_m₀
        · have hne : posNonFlipEnum v u P k ≠ m₀ :=
            (lt_of_lt_of_le hm₀_lt_P
              ((strictMonoOn_posNonFlipEnum v u P).monotoneOn (by simp [hr1]) (by simp; omega)
                (by dsimp only [r]; omega))).ne'
          rw [hpos_iff_ne _ hne]
          exact not_posFlipPred_posNonFlipEnum (by omega)
    have htilde_r : posNonFlipEnum v u P_tilde r = m₀ := by
      simp only [posNonFlipEnum_def, hr1, ↓reduceIte]
      rw [hf_range, nth_eq_of_strictMono_range hf_sm]
      dsimp only [f, r]; simp
    exact ⟨hcard_eq, hr1, hr_le, htilde_r, hm₀_lt_P⟩

/-- Equality of elementary symmetric polynomials of `truncNegSeq` when root products agree. -/
lemma elemSymmSeq_truncNegSeq_eq_of_prod_eq {θ₁ θ₂ : ℕ → ℝ} {K : ℕ}
    (hprod : ∏ i ∈ Finset.Icc 1 K, (X - C (θ₁ i)) = ∏ i ∈ Finset.Icc 1 K, (X - C (θ₂ i)))
    {j : ℕ} (hj : j ≤ K) :
    elemSymmSeq (truncNegSeq θ₁ K) K j = elemSymmSeq (truncNegSeq θ₂ K) K j := by
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (K - j))
    ((charPoly_eq_prod_elemSymmSeq θ₁ K).trans
      (hprod.trans (charPoly_eq_prod_elemSymmSeq θ₂ K).symm))
  have hcoeff_sum : ∀ f : ℕ → ℝ,
      (charPoly f K).coeff (K - j) = f j := fun f ↦ by
    rw [charPoly_def, ← lcoeff_apply, map_sum]; simp only [lcoeff_apply, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r hr hrj; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : r = j) hrj)
    · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj_not
  simpa [hcoeff_sum] using hc

/-- Negating the roots multiplies the `j`-th elementary symmetric coefficient by `(-1)^j`. -/
lemma elemSymmSeq_truncNegSeq_neg (θ : ℕ → ℝ) (K : ℕ) {j : ℕ} (hj : j ≤ K) :
    elemSymmSeq (truncNegSeq (fun i ↦ -θ i) K) K j =
      (-1 : ℝ) ^ j * elemSymmSeq (truncNegSeq θ K) K j := by
  have hcomp : (charPoly (fun r ↦ elemSymmSeq (truncNegSeq θ K) K r) K).comp (-X) =
      (-1 : ℝ) ^ K • charPoly (fun r ↦ elemSymmSeq (truncNegSeq (fun i ↦ -θ i) K) K r) K := by
    rw [charPoly_eq_prod_elemSymmSeq θ K, charPoly_eq_prod_elemSymmSeq (fun i ↦ -θ i) K,
      Polynomial.prod_comp, Algebra.smul_def, ← C_eq_algebraMap]
    have hcard : (Finset.Icc 1 K).card = K := by simp
    have hconst : (∏ _i ∈ Finset.Icc 1 K, C (-1 : ℝ)) = C ((-1 : ℝ) ^ K) := by
      rw [Finset.prod_const, hcard, C_pow]
    rw [← hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [sub_comp, X_comp, C_comp, map_neg, map_one]; ring
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (K - j)) hcomp
  have hcoeff_l : ((charPoly (fun r ↦ elemSymmSeq (truncNegSeq θ K) K r) K).comp (-X)).coeff
      (K - j) = (-1 : ℝ) ^ (K - j) * elemSymmSeq (truncNegSeq θ K) K j := by
    rw [charPoly_def, Polynomial.sum_comp, ← lcoeff_apply, map_sum]
    have hterm : ∀ r ∈ range (K + 1),
        (lcoeff ℝ (K - j)) ((C (elemSymmSeq (truncNegSeq θ K) K r) * X ^ (K - r)).comp (-X)) =
        if K - j = K - r then elemSymmSeq (truncNegSeq θ K) K r * (-1 : ℝ) ^ (K - r) else 0 :=
      fun r _ ↦ by
        rw [mul_comp, C_comp, X_pow_comp, neg_pow, ← C_1, ← C_neg, ← C_pow, ← mul_assoc, ← C_mul,
          lcoeff_apply, coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro r hr hrj; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : r = j) hrj)
    · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj_not
  have hcoeff_r : ((-1 : ℝ) ^ K •
      charPoly (fun r ↦ elemSymmSeq (truncNegSeq (fun i ↦ -θ i) K) K r) K).coeff (K - j) =
      (-1 : ℝ) ^ K * elemSymmSeq (truncNegSeq (fun i ↦ -θ i) K) K j := by
    rw [Algebra.smul_def, ← C_eq_algebraMap, coeff_C_mul, charPoly_def, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r hr hrj; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : r = j) hrj)
    · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj_not
  rw [hcoeff_l, hcoeff_r] at hc
  have hpow : (-1 : ℝ) ^ K * (-1 : ℝ) ^ (K - j) = (-1 : ℝ) ^ j := by
    rw [← pow_add, show K + (K - j) = j + 2 * (K - j) by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  calc elemSymmSeq (truncNegSeq (fun i ↦ -θ i) K) K j
      = (-1 : ℝ) ^ K * ((-1 : ℝ) ^ K * elemSymmSeq (truncNegSeq (fun i ↦ -θ i) K) K j) := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : ℝ) ^ K * ((-1 : ℝ) ^ (K - j) * elemSymmSeq (truncNegSeq θ K) K j) := by rw [← hc]
    _ = (-1 : ℝ) ^ j * elemSymmSeq (truncNegSeq θ K) K j := by
          linear_combination elemSymmSeq (truncNegSeq θ K) K j * hpow

/-- Two-term decomposition `q_n^{(K+1)} = q_n^{(K)} - \theta_{K+1} q_{n-1}^{(K)}`
(`\eqref{desq}`) for general `(v, u)`. -/
lemma gkpLinComb_succ_eq_add_mul (θ : ℕ → ℝ) (K : ℕ) (v u : ℝ) (n : ℕ) :
    gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ (K + 1)) (K + 1) j) (K + 1) n =
      gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K n +
        C (-θ (K + 1)) *
          gkpLinComb v u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K (n - 1) := by
  let γK := fun j ↦ elemSymmSeq (truncNegSeq θ K) K j
  let γK1 := fun j ↦ elemSymmSeq (truncNegSeq θ (K + 1)) (K + 1) j
  have hP_rel : charPoly γK1 (K + 1) = (X + C (-θ (K + 1))) * charPoly γK K := by
    rw [charPoly_eq_prod_elemSymmSeq θ (K + 1), charPoly_eq_prod_elemSymmSeq θ K,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1), mul_comm, sub_eq_add_neg, map_neg]
  have hγ_rel : ∀ j ∈ Finset.range (K + 2),
      γK1 j = (if j ≤ K then γK j else 0) + (-θ (K + 1)) * (if 1 ≤ j then γK (j - 1) else 0) := by
    intro j hj
    have hjK1 : j ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (K + 1 - j)) hP_rel
    have hcoeff_l : (charPoly γK1 (K + 1)).coeff (K + 1 - j) = γK1 j := by
      rw [charPoly_def, ← lcoeff_apply, map_sum]; simp only [lcoeff_apply, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r hr hrj; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : r = j) hrj)
      · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjK1)) hj_not
    have hcoeff_r : ((X + C (-θ (K + 1))) * charPoly γK K).coeff (K + 1 - j) =
        (if j ≤ K then γK j else 0) + (-θ (K + 1)) * (if 1 ≤ j then γK (j - 1) else 0) := by
      rw [add_mul, coeff_add, coeff_C_mul]
      split_ifs with h1 h2 h3
      · have hX : (X * charPoly γK K).coeff (K + 1 - j) = γK j := by
          rw [show K + 1 - j = (K - j) + 1 by omega, coeff_X_mul, charPoly_def, ← lcoeff_apply,
            map_sum]
          simp only [lcoeff_apply, coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single j]
          · simp
          · intro r hr hrj; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : r = j) hrj)
          · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h1)) hj_not
        have hsum2 : (charPoly γK K).coeff (K + 1 - j) = γK (j - 1) := by
          rw [charPoly_def, ← lcoeff_apply, map_sum]
          simp only [lcoeff_apply, coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single (j - 1)]
          · simp [show K + 1 - j = K - (j - 1) by omega]
          · intro r hr hrj; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : r = j - 1) hrj)
          · intro hj_not; exact absurd (Finset.mem_range.mpr (by omega)) hj_not
        rw [hX, hsum2]
      · have hj0 : j = 0 := by omega
        subst hj0
        have hX : (X * charPoly γK K).coeff (K + 1 - 0) = γK 0 := by
          rw [tsub_zero, coeff_X_mul, charPoly_def, ← lcoeff_apply, map_sum]
          simp only [lcoeff_apply, coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro r hr hr0; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : r = 0) hr0)
          · intro h0_not; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h0_not
        have hsum2 : (charPoly γK K).coeff (K + 1 - 0) = 0 := by
          rw [charPoly_def, ← lcoeff_apply, map_sum]
          simp only [lcoeff_apply, coeff_C_mul_X_pow]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact ite_eq_right_iff.mpr (fun h ↦ by omega)
        rw [hX, hsum2, mul_zero, add_zero]
      · have hj_eq : j = K + 1 := by omega
        subst hj_eq
        have hX : (X * charPoly γK K).coeff (K + 1 - (K + 1)) = 0 := by
          rw [Nat.sub_self, coeff_X_mul_zero]
        have hsum2 : (charPoly γK K).coeff (K + 1 - (K + 1)) = γK K := by
          rw [charPoly_def, ← lcoeff_apply, map_sum]
          simp only [lcoeff_apply, coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single K]
          · simp
          · intro r hr hrK; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : r = K) hrK)
          · intro hK_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self K)) hK_not
        have hsum2' : (charPoly γK K).coeff 0 = γK K := by simpa using hsum2
        simp [hsum2']
      · omega
    rwa [hcoeff_l, hcoeff_r] at hc
  simp only [gkpLinComb_def]
  have hsum : (∑ j ∈ range (K + 2), C (γK1 j) * shiftedGkpSeq v u (n - j)) =
      (∑ j ∈ range (K + 2), C (if j ≤ K then γK j else 0) * shiftedGkpSeq v u (n - j)) +
        ∑ j ∈ range (K + 2),
          C ((-θ (K + 1)) * (if 1 ≤ j then γK (j - 1) else 0)) * shiftedGkpSeq v u (n - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hγ_rel j hj, map_add, add_mul]
  rw [hsum]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ by omega), map_zero, zero_mul,
      add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h)]
  · rw [Finset.sum_range_succ', Finset.mul_sum]; simp only [Nat.not_le.mpr Nat.zero_lt_one,
      ↓reduceIte, mul_zero, map_zero, zero_mul, add_zero, Nat.one_le_iff_ne_zero, ne_eq,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, mul_assoc, show n - (j + 1) = n - 1 - j by omega]

/-- Two-term decomposition `q_n^{(K+1)} = q_n^{(K)} - \theta_{K+1} q_{n-1}^{(K)}`
(`\eqref{desq}`) at `v = 0`. -/
lemma gkpLinComb_zero_succ_eq_add_mul (θ : ℕ → ℝ) (K : ℕ) (u : ℝ) (n : ℕ) :
    gkpLinComb 0 u (fun j ↦ elemSymmSeq (truncNegSeq θ (K + 1)) (K + 1) j) (K + 1) n =
      gkpLinComb 0 u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K n +
        C (-θ (K + 1)) *
          gkpLinComb 0 u (fun j ↦ elemSymmSeq (truncNegSeq θ K) K j) K (n - 1) :=
  gkpLinComb_succ_eq_add_mul θ K 0 u n

/-- For `|v| + u < 0`, `γ 0 = 1`, and `n ≥ K`,
`(-1)^n * (gkpLinComb v u γ K n).leadingCoeff > 0`. -/
lemma leadingCoeff_gkpLinComb_sign {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    {K n : ℕ} (hn : K ≤ n) :
    0 < (-1 : ℝ) ^ n * (gkpLinComb v u γ K n).leadingCoeff := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have hdeg_s : ∀ m : ℕ, (shiftedGkpSeq v u m).natDegree = m := fun m ↦ by
    rw [shiftedGkpSeq_eq_gkpPoly]
    exact natDegree_gkpPoly (fun j hj ↦ by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
      linarith)
  have hlead_s : (shiftedGkpSeq v u n).leadingCoeff =
      ∏ j ∈ Finset.Icc 1 n, (-2 * ((j : ℝ) - 1) + 2 * u) := by
    rw [shiftedGkpSeq_eq_gkpPoly]
    exact leadingCoeff_gkpPoly (fun j hj ↦ by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
      linarith)
  have hcoeff_n : (gkpLinComb v u γ K n).coeff n = (shiftedGkpSeq v u n).leadingCoeff := by
    rw [gkpLinComb_def, Finset.sum_range_succ', coeff_add, ← lcoeff_apply, map_sum]
    simp only [Nat.sub_zero, hγ0, map_one, one_mul, lcoeff_apply, coeff_C_mul, leadingCoeff,
      hdeg_s n]
    rw [Finset.sum_eq_zero, zero_add]
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg_s]; omega), mul_zero]
  have hdeg_q := natDegree_gkpLinComb_of_abs_add_lt (γ := γ) h
    (by rw [hγ0]; exact one_ne_zero) hn
  rw [leadingCoeff, hdeg_q, hcoeff_n, hlead_s]
  have hpow_neg : (-1 : ℝ) ^ n = ∏ _j ∈ Finset.Icc 1 n, (-1 : ℝ) := by simp
  rw [hpow_neg, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
  nlinarith

/-- For `u < 0`, `γ 0 = 1`, and `n ≥ K`, `(-1)^n * (gkpLinComb 0 u γ K n).leadingCoeff > 0`. -/
lemma leadingCoeff_gkpLinComb_zero_sign {u : ℝ} (hu : u < 0) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    {K n : ℕ} (hn : K ≤ n) :
    0 < (-1 : ℝ) ^ n * (gkpLinComb 0 u γ K n).leadingCoeff :=
  leadingCoeff_gkpLinComb_sign (v := 0) (by simpa using hu) hγ0 hn

/-- Sign of `p(x₀)` when `p` has all real simple zeros, `p(x₀) ≠ 0`, and
`0 < (-1)^p.natDegree * p.leadingCoeff`. -/
lemma eval_sign_at_point_of_allRealSimpleZeros {p : ℝ[X]} (hp : AllRealSimpleZeros p)
    (hlead : 0 < (-1 : ℝ) ^ p.natDegree * p.leadingCoeff) {x₀ : ℝ} (hx₀ : p.eval x₀ ≠ 0) :
    0 < (-1 : ℝ) ^ (p.natDegree - ((realZeroSet p).filter (fun x ↦ x₀ < x)).card) *
      p.eval x₀ := by
  obtain ⟨hp_ne, hcard⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp hp
  let M : ℝ[X] := ∏ r ∈ realZeroSet p, (X - C r)
  have hM_monic : M.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hM_deg : M.natDegree = p.natDegree := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp [hcard]
  have hM_dvd : M ∣ p := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) fun r hr ↦
      dvd_iff_isRoot.mpr ((mem_realZeroSet_iff hp_ne).mp hr)
    exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 (a - b) (sub_ne_zero.mpr hab))
  obtain ⟨L, hp_eq⟩ := hM_dvd
  have hL_ne : L ≠ 0 := right_ne_zero_of_mul (hp_eq ▸ hp_ne)
  have hL_deg : L.natDegree = 0 := by
    have hd := congrArg natDegree hp_eq
    rw [natDegree_mul hM_monic.ne_zero hL_ne, hM_deg] at hd; omega
  have hL_eq : L = C p.leadingCoeff := by
    rw [eq_C_of_natDegree_eq_zero hL_deg]
    congr 1; have hl := congrArg leadingCoeff hp_eq
    rw [leadingCoeff_mul, hM_monic.leadingCoeff, one_mul, eq_C_of_natDegree_eq_zero hL_deg,
      leadingCoeff_C] at hl
    exact hl.symm
  have hev : p.eval x₀ = p.leadingCoeff * ∏ r ∈ realZeroSet p, (x₀ - r) := by
    conv_lhs => rw [hp_eq, hL_eq]
    rw [eval_mul, eval_C, mul_comm]
    refine congrArg (p.leadingCoeff * ·) ?_
    rw [eval_prod]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [sub_eq_add_neg]
  let S_gt := (realZeroSet p).filter (fun x ↦ x₀ < x)
  let S_le := (realZeroSet p).filter (fun x ↦ ¬ x₀ < x)
  have hpart : (∏ r ∈ realZeroSet p, (x₀ - r)) =
      (∏ r ∈ S_gt, (x₀ - r)) * (∏ r ∈ S_le, (x₀ - r)) :=
    (Finset.prod_filter_mul_prod_filter_not (realZeroSet p) (fun x ↦ x₀ < x) _).symm
  have hS_gt_le : S_gt.card ≤ p.natDegree := by
    rw [← hcard]; exact Finset.card_filter_le _ _
  have hprod_gt : (-1 : ℝ) ^ S_gt.card * (∏ r ∈ S_gt, (x₀ - r)) =
      ∏ r ∈ S_gt, -(x₀ - r) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by ring
  have hpos_gt : 0 < ∏ r ∈ S_gt, -(x₀ - r) :=
    Finset.prod_pos fun r hr ↦ by linarith [(Finset.mem_filter.mp hr).2]
  have hpos_le : 0 < ∏ r ∈ S_le, (x₀ - r) := by
    refine Finset.prod_pos fun r hr ↦ ?_
    obtain ⟨hr_mem, hr_ngt⟩ := Finset.mem_filter.mp hr
    have hne : r ≠ x₀ := fun h ↦ hx₀ (h ▸ (mem_realZeroSet_iff hp_ne).mp hr_mem)
    linarith [lt_of_le_of_ne (not_lt.mp hr_ngt) hne]
  have hpow : (-1 : ℝ) ^ (p.natDegree - S_gt.card) * (-1 : ℝ) ^ S_gt.card =
      (-1 : ℝ) ^ p.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hS_gt_le]
  have h1_eq : (1 : ℝ) = (-1 : ℝ) ^ S_gt.card * (-1 : ℝ) ^ S_gt.card := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hev, hpart]
  have hid : (-1 : ℝ) ^ (p.natDegree - S_gt.card) *
      (p.leadingCoeff * ((∏ r ∈ S_gt, (x₀ - r)) * (∏ r ∈ S_le, (x₀ - r)))) =
      ((-1 : ℝ) ^ (p.natDegree - S_gt.card) * (-1 : ℝ) ^ S_gt.card * p.leadingCoeff) *
        ((-1 : ℝ) ^ S_gt.card * (∏ r ∈ S_gt, (x₀ - r))) * (∏ r ∈ S_le, (x₀ - r)) := by
    linear_combination (p.leadingCoeff * (∏ r ∈ S_gt, (x₀ - r)) * (∏ r ∈ S_le, (x₀ - r)) *
      (-1 : ℝ) ^ (p.natDegree - S_gt.card)) * h1_eq
  rw [hid, hpow, hprod_gt]; positivity

/-- Sign of `q(x₀)` when `q` has `natDegree - 1` distinct real roots, `q(x₀) ≠ 0`,
`0 < (-1)^q.natDegree * q.leadingCoeff`, and every root `r > x₀` is simple. -/
lemma eval_sign_at_point_of_card_sub_one_lt {q : ℝ[X]} (hq_deg : 1 ≤ q.natDegree)
    (hlead : 0 < (-1 : ℝ) ^ q.natDegree * q.leadingCoeff) {x₀ : ℝ} (hqx₀ : q.eval x₀ ≠ 0)
    (hcard_sub : (realZeroSet q).card = q.natDegree - 1)
    (hsimple_gt : ∀ x ∈ (realZeroSet q).filter (fun x ↦ x₀ < x), q.rootMultiplicity x = 1) :
    0 < (-1 : ℝ) ^ (q.natDegree - ((realZeroSet q).filter (fun x ↦ x₀ < x)).card) *
      q.eval x₀ := by
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hlead
  let M : ℝ[X] := ∏ r ∈ realZeroSet q, (X - C r)
  have hM_monic : M.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hM_deg : M.natDegree = q.natDegree - 1 := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp [hcard_sub]
  have hM_dvd : M ∣ q := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) fun r hr ↦
      dvd_iff_isRoot.mpr ((mem_realZeroSet_iff hq_ne).mp hr)
    exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 (a - b) (sub_ne_zero.mpr hab))
  obtain ⟨L, hq_eq⟩ := hM_dvd
  have hL_ne : L ≠ 0 := right_ne_zero_of_mul (hq_eq ▸ hq_ne)
  have hL_deg : L.natDegree = 1 := by
    have hd := congrArg natDegree hq_eq
    rw [natDegree_mul hM_monic.ne_zero hL_ne, hM_deg] at hd; omega
  have hL_lead : L.leadingCoeff = q.leadingCoeff := by
    have hl := congrArg leadingCoeff hq_eq
    rw [leadingCoeff_mul, hM_monic.leadingCoeff, one_mul] at hl; exact hl.symm
  have hL_c1 : L.coeff 1 ≠ 0 := fun hz ↦ by
    have : L.leadingCoeff = 0 := by rw [leadingCoeff, hL_deg, hz]
    exact leadingCoeff_ne_zero.mpr hL_ne this
  let r₀ : ℝ := -L.coeff 0 / L.coeff 1
  have hL_lin : L = C q.leadingCoeff * (X - C r₀) := by
    have h1 : L = C (L.coeff 1) * X + C (L.coeff 0) := by
      conv_lhs => rw [L.as_sum_range' 2 (by omega)]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [← C_mul_X_pow_eq_monomial, pow_zero, pow_one, mul_one, add_comm]
    have hlc1 : L.coeff 1 = q.leadingCoeff := by rw [← hL_lead, leadingCoeff, hL_deg]
    have hqc1 : q.leadingCoeff ≠ 0 := hlc1 ▸ hL_c1
    rw [h1, hlc1, mul_sub, ← C_mul, sub_eq_add_neg]
    congr 2; dsimp only [r₀]; rw [hlc1, ← map_neg]; congr 1
    field_simp [hqc1]
  have hr₀_eval : q.eval r₀ = 0 := by
    rw [hq_eq, hL_lin, eval_mul, eval_mul, eval_sub, eval_X, eval_C, eval_C, sub_self,
      mul_zero, mul_zero]
  have hr₀_mem : r₀ ∈ realZeroSet q := (mem_realZeroSet_iff hq_ne).mpr hr₀_eval
  have hr₀_dvd : (X - C r₀) ^ 2 ∣ q := by
    rw [hq_eq, hL_lin, sq]
    have h1 : (X - C r₀) ∣ M := Finset.dvd_prod_of_mem _ hr₀_mem
    obtain ⟨M', hM'⟩ := h1
    refine ⟨M' * C q.leadingCoeff, ?_⟩; rw [hM']; ring
  have hr₀_rm : 2 ≤ q.rootMultiplicity r₀ := (le_rootMultiplicity_iff hq_ne).mpr hr₀_dvd
  have hr₀_lt_x₀ : r₀ < x₀ := by
    by_contra hle; push Not at hle
    have hne : r₀ ≠ x₀ := fun h ↦ hqx₀ (h ▸ hr₀_eval)
    have hgt : x₀ < r₀ := lt_of_le_of_ne hle hne.symm
    have := hsimple_gt r₀ (Finset.mem_filter.mpr ⟨hr₀_mem, hgt⟩); omega
  let S_gt := (realZeroSet q).filter (fun x ↦ x₀ < x)
  let S_le := (realZeroSet q).filter (fun x ↦ ¬ x₀ < x)
  have hpart : (∏ r ∈ realZeroSet q, (x₀ - r)) =
      (∏ r ∈ S_gt, (x₀ - r)) * (∏ r ∈ S_le, (x₀ - r)) :=
    (Finset.prod_filter_mul_prod_filter_not (realZeroSet q) (fun x ↦ x₀ < x) _).symm
  have hS_gt_le : S_gt.card ≤ q.natDegree := by
    have : S_gt.card ≤ (realZeroSet q).card := Finset.card_filter_le _ _
    omega
  have hprod_gt : (-1 : ℝ) ^ S_gt.card * (∏ r ∈ S_gt, (x₀ - r)) =
      ∏ r ∈ S_gt, -(x₀ - r) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by ring
  have hpos_gt : 0 < ∏ r ∈ S_gt, -(x₀ - r) :=
    Finset.prod_pos fun r hr ↦ by linarith [(Finset.mem_filter.mp hr).2]
  have hpos_le : 0 < ∏ r ∈ S_le, (x₀ - r) := by
    refine Finset.prod_pos fun r hr ↦ ?_
    obtain ⟨hr_mem, hr_ngt⟩ := Finset.mem_filter.mp hr
    have hne : r ≠ x₀ := fun h ↦ hqx₀ (h ▸ (mem_realZeroSet_iff hq_ne).mp hr_mem)
    linarith [lt_of_le_of_ne (not_lt.mp hr_ngt) hne]
  have hev : q.eval x₀ = q.leadingCoeff * (x₀ - r₀) * (∏ r ∈ realZeroSet q, (x₀ - r)) := by
    have hM_eval : M.eval x₀ = ∏ r ∈ realZeroSet q, (x₀ - r) := by
      rw [eval_prod]
      exact Finset.prod_congr rfl fun r _ ↦ by simp [sub_eq_add_neg]
    conv_lhs => rw [hq_eq, hL_lin]
    rw [eval_mul, hM_eval, eval_mul, eval_C, eval_sub, eval_X, eval_C]
    ring
  have hpow : (-1 : ℝ) ^ (q.natDegree - S_gt.card) * (-1 : ℝ) ^ S_gt.card =
      (-1 : ℝ) ^ q.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hS_gt_le]
  have h1_eq : (1 : ℝ) = (-1 : ℝ) ^ S_gt.card * (-1 : ℝ) ^ S_gt.card := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hev, hpart]
  have hid : (-1 : ℝ) ^ (q.natDegree - S_gt.card) *
      (q.leadingCoeff * (x₀ - r₀) * ((∏ r ∈ S_gt, (x₀ - r)) * (∏ r ∈ S_le, (x₀ - r)))) =
      ((-1 : ℝ) ^ (q.natDegree - S_gt.card) * (-1 : ℝ) ^ S_gt.card * q.leadingCoeff) *
        (x₀ - r₀) * ((-1 : ℝ) ^ S_gt.card * (∏ r ∈ S_gt, (x₀ - r))) *
        (∏ r ∈ S_le, (x₀ - r)) := by
    linear_combination (q.leadingCoeff * (x₀ - r₀) * (∏ r ∈ S_gt, (x₀ - r)) *
      (∏ r ∈ S_le, (x₀ - r)) * (-1 : ℝ) ^ (q.natDegree - S_gt.card)) * h1_eq
  rw [hid, hpow, hprod_gt]
  have hr₀_pos : 0 < x₀ - r₀ := by linarith
  positivity

/-- Eventual decrease of `posFlipCount` and strict left shift of `posNonFlipEnum` when
multiplying `P` by `X + φ_last` whose flip index `m₀` already flips signs in `P`. -/
lemma posNonFlipEnum_mul_linear_lt {v u φ_last : ℝ} {P P_tilde : ℝ[X]}
    (h : |v| + u < 0) (hφ_gt : -u - v < φ_last)
    (hP_tilde_eq : P_tilde = (X + C φ_last) * P)
    (hP_tilde_ne : ∀ l : ℕ, ((X + C φ_last) * P).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      ((X + C φ_last) * P).eval (-u + v + 2 * (l : ℝ)) ≠ 0)
    (hm₀_flip : posFlipPred v u P (Int.toNat ⌊(u + v + φ_last) / 2⌋)) :
    posFlipCount v u P_tilde = posFlipCount v u P - 1 ∧
      posNonFlipEnum v u P_tilde (Int.toNat ⌊(u + v + φ_last) / 2⌋ + 1) <
        posNonFlipEnum v u P (Int.toNat ⌊(u + v + φ_last) / 2⌋ + 1) := by
  let m₀ := Int.toNat ⌊(u + v + φ_last) / 2⌋
  have huv_neg : u + v < 0 := by have := le_abs_self v; linarith
  have hflips := posFlip_changes_at_m0 (v := v) (u := u) (φ_last := φ_last) h hφ_gt hP_tilde_ne
  dsimp only at hflips
  obtain ⟨_, _, _, _, hcase2⟩ := hflips
  obtain ⟨hpos_cnt, hr1, hr_le, htilde_r, hm₀_lt_P⟩ := hcase2 hm₀_flip
  let r := (Finset.Icc 0 m₀ \ posFlipFinset v u P).card + 1
  have hr1' : 1 ≤ r := by dsimp only [r]; omega
  have hr_le' : r ≤ m₀ + 1 := hr_le
  have htilde_r' : posNonFlipEnum v u P_tilde r = m₀ := by
    dsimp only [r, m₀]; rw [hP_tilde_eq]; exact htilde_r
  have hm₀_lt_P' : m₀ < posNonFlipEnum v u P r := by
    dsimp only [r, m₀]; exact hm₀_lt_P
  have hagree_above : ∀ l : ℕ, m₀ < l →
      (posFlipPred v u P_tilde l ↔ posFlipPred v u P l) := fun l hl ↦ by
    rw [posFlipPred_def, posFlipPred_def, hP_tilde_eq, eval_mul, eval_mul, eval_add, eval_X,
      eval_C, eval_add, eval_X, eval_C]
    have hm₀_floor : (u + v + φ_last) / 2 < (m₀ : ℝ) + 1 := by
      have h1 : 0 ≤ (u + v + φ_last) / 2 := by linarith
      dsimp only [m₀]
      have h2 := Int.lt_floor_add_one ((u + v + φ_last) / 2)
      have h3 : (Int.toNat ⌊(u + v + φ_last) / 2⌋ : ℝ) = (⌊(u + v + φ_last) / 2⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr h1)
      linarith
    have hl1 : (m₀ : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hl
    have hfac1 : u + v - 2 * (l : ℝ) + φ_last < 0 := by linarith
    have hfac2 : u + v - 2 * (l : ℝ) - 2 + φ_last < 0 := by linarith
    have hpos : 0 < (u + v - 2 * (l : ℝ) + φ_last) *
        (u + v - 2 * (l : ℝ) - 2 + φ_last) := mul_pos_of_neg_of_neg hfac1 hfac2
    have hid : ((u + v - 2 * (l : ℝ) + φ_last) * P.eval (u + v - 2 * (l : ℝ))) *
        ((u + v - 2 * (l : ℝ) - 2 + φ_last) * P.eval (u + v - 2 * (l : ℝ) - 2)) =
        ((u + v - 2 * (l : ℝ) + φ_last) * (u + v - 2 * (l : ℝ) - 2 + φ_last)) *
        (P.eval (u + v - 2 * (l : ℝ)) * P.eval (u + v - 2 * (l : ℝ) - 2)) := by
      ring
    change ((u + v - 2 * (l : ℝ) + φ_last) * P.eval (u + v - 2 * (l : ℝ))) *
        ((u + v - 2 * (l : ℝ) - 2 + φ_last) * P.eval (u + v - 2 * (l : ℝ) - 2)) < 0 ↔
        P.eval (u + v - 2 * (l : ℝ)) * P.eval (u + v - 2 * (l : ℝ) - 2) < 0
    rw [hid, mul_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
      · exact hneg
      · linarith
    · intro hneg; exact Or.inl ⟨hpos, hneg⟩
  have htilde_le_prev : ∀ t : ℕ,
      posNonFlipEnum v u P_tilde (r + t + 1) ≤ posNonFlipEnum v u P (r + t) := by
    intro t; induction t with
    | zero =>
      simp only [add_zero]
      by_contra hlt; push Not at hlt
      have hnot_P := not_posFlipPred_posNonFlipEnum (v := v) (u := u) (P := P) hr1'
      have hnot_tilde : ¬ posFlipPred v u P_tilde (posNonFlipEnum v u P r) := by
        rw [hagree_above _ hm₀_lt_P']; exact hnot_P
      obtain ⟨k, hk1, hk_eq⟩ := exists_posNonFlipEnum_eq hnot_tilde
      have hlt_k : posNonFlipEnum v u P_tilde r < posNonFlipEnum v u P_tilde k := by
        rw [hk_eq, htilde_r']; exact hm₀_lt_P'
      have hr_lt_k : r < k := by
        by_contra hle; push Not at hle
        have hmon := (strictMonoOn_posNonFlipEnum v u P_tilde).monotoneOn
          (show k ∈ {x : ℕ | 1 ≤ x} by simp [hk1])
          (show r ∈ {x : ℕ | 1 ≤ x} by simp [hr1']) hle
        omega
      have hk_ge : r + 1 ≤ k := by omega
      have hmon2 := (strictMonoOn_posNonFlipEnum v u P_tilde).monotoneOn
        (show r + 1 ∈ {x : ℕ | 1 ≤ x} by simp)
        (show k ∈ {x : ℕ | 1 ≤ x} by simp [hk1]) hk_ge
      omega
    | succ t ih =>
      by_contra hlt; push Not at hlt
      have hnot_P := not_posFlipPred_posNonFlipEnum (v := v) (u := u) (P := P)
        (by omega : 1 ≤ r + (t + 1))
      have hgt_m₀ : m₀ < posNonFlipEnum v u P (r + (t + 1)) := by
        have hst := (strictMonoOn_posNonFlipEnum v u P)
          (show r ∈ {x : ℕ | 1 ≤ x} by simp [hr1'])
          (show r + (t + 1) ∈ {x : ℕ | 1 ≤ x} by simp only [Set.mem_ofPred_eq]; omega) (by omega)
        exact lt_trans hm₀_lt_P' hst
      have hnot_tilde : ¬ posFlipPred v u P_tilde (posNonFlipEnum v u P (r + (t + 1))) := by
        rw [hagree_above _ hgt_m₀]; exact hnot_P
      obtain ⟨k, hk1, hk_eq⟩ := exists_posNonFlipEnum_eq hnot_tilde
      have hstep_P := (strictMonoOn_posNonFlipEnum v u P)
        (show r + t ∈ {x : ℕ | 1 ≤ x} by simp only [Set.mem_ofPred_eq]; omega)
        (show r + (t + 1) ∈ {x : ℕ | 1 ≤ x} by simp only [Set.mem_ofPred_eq]; omega) (by omega)
      have hlt_k : posNonFlipEnum v u P_tilde (r + t + 1) < posNonFlipEnum v u P_tilde k := by
        rw [hk_eq]; exact lt_of_le_of_lt ih hstep_P
      have hr_lt_k : r + t + 1 < k := by
        by_contra hle; push Not at hle
        have hmon := (strictMonoOn_posNonFlipEnum v u P_tilde).monotoneOn
          (show k ∈ {x : ℕ | 1 ≤ x} by simp [hk1])
          (show r + t + 1 ∈ {x : ℕ | 1 ≤ x} by simp only [Set.mem_ofPred_eq]; omega) hle
        omega
      have hk_ge : r + (t + 1) + 1 ≤ k := by omega
      have hmon2 := (strictMonoOn_posNonFlipEnum v u P_tilde).monotoneOn
        (show r + (t + 1) + 1 ∈ {x : ℕ | 1 ≤ x} by simp only [Set.mem_ofPred_eq]; omega)
        (show k ∈ {x : ℕ | 1 ≤ x} by simp [hk1]) hk_ge
      omega
  have htilde_lt_all : ∀ t : ℕ,
      posNonFlipEnum v u P_tilde (r + t) < posNonFlipEnum v u P (r + t) := fun t ↦ by
    rcases t with _ | t
    · simp only [add_zero, htilde_r']; exact hm₀_lt_P'
    · have hstep_P := (strictMonoOn_posNonFlipEnum v u P)
        (show r + t ∈ {x : ℕ | 1 ≤ x} by simp only [Set.mem_ofPred_eq]; omega)
        (show r + (t + 1) ∈ {x : ℕ | 1 ≤ x} by simp only [Set.mem_ofPred_eq]; omega) (by omega)
      exact lt_of_le_of_lt (htilde_le_prev t) hstep_P
  refine ⟨by rw [hP_tilde_eq]; exact hpos_cnt, ?_⟩
  have hlt := htilde_lt_all (m₀ + 1 - r)
  rwa [show r + (m₀ + 1 - r) = m₀ + 1 by omega] at hlt

end Theorem13Part2Helpers

end Papers.arxiv_2607_06578
