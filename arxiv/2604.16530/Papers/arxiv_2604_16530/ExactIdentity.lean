module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "A Nonlinear Deficiency
   Identity for the Riemann Zeta Function with Optimal Approximation Rates", arXiv:2604.16530
   (v3), https://arxiv.org/abs/2604.16530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16530.Defs
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convexity, Incremental Structure, and Exact Deficiency Identity

This module establishes the convexity and superadditivity of power maps `x ↦ x ^ α` for
`1 ≤ α` and `1 < α`, the nonnegativity, incremental telescoping decomposition, and monotonicity
of the finite deficiency functional `D_n^{(p,q)}`, and the exact deficiency identity
`ζ(q) = ζ(p)^{q/p} - D_∞^{(p,q)}` for `1 < p < q`.

## Main declarations

- `Papers.«arxiv-2604.16530».convexOn_rpow_Ici`: convexity of `x ↦ x ^ α` on `[0, ∞)` for `1 ≤ α`.
- `Papers.«arxiv-2604.16530».rpow_add_ge_add_rpow`: superadditivity `a ^ α + b ^ α ≤ (a + b) ^ α`
  for `0 ≤ a, b` and `1 ≤ α`.
- `Papers.«arxiv-2604.16530».rpow_add_gt_add_rpow`: strict superadditivity
  `a ^ α + b ^ α < (a + b) ^ α` for `0 < a, b` and `1 < α`.
- `Papers.«arxiv-2604.16530».sum_rpow_le_rpow_sum`: finite-sum superadditivity
  `∑ i ∈ s, (f i) ^ α ≤ (∑ i ∈ s, f i) ^ α` for nonnegative `f` and `1 ≤ α`.
- `Papers.«arxiv-2604.16530».finiteDeficiency_nonneg`: nonnegativity `0 ≤ D_n^{(p,q)}`.
- `Papers.«arxiv-2604.16530».finiteDeficiency_pos`: strict positivity `0 < D_n^{(p,q)}` for
  `2 ≤ n` and `1 < p < q`.
- `Papers.«arxiv-2604.16530».finiteDeficiency_eq_sum_increments`: telescoping representation
  `D_n^{(p,q)} = ∑_{k=2}^n ((S_k^{(p)})^{q/p} - (S_{k-1}^{(p)})^{q/p} - k^{-q})`.
- `Papers.«arxiv-2604.16530».monotone_finiteDeficiency`: monotonicity of `n ↦ D_n^{(p,q)}`.
- `Papers.«arxiv-2604.16530».tendsto_finiteDeficiency_infDeficiency`: limit convergence
  `D_n^{(p,q)} → D_∞^{(p,q)}`.
- `Papers.«arxiv-2604.16530».exact_deficiency_identity`: exact deficiency identity
  `ζ(q) = ζ(p)^{q/p} - D_∞^{(p,q)}`.
- `Papers.«arxiv-2604.16530».finiteDeficiency_le_infDeficiency`: bound
  `D_n^{(p,q)} ≤ D_∞^{(p,q)}`.

## Source correspondence (`main.tex`, `arXiv:2604.16530v3`)

- Section 1, Section 2.6 (`background.tex`), and Appendix D (`\label{lem:convex}`):
  `convexOn_rpow_Ici`, `rpow_add_ge_add_rpow`, `rpow_add_gt_add_rpow`,
  `sum_rpow_le_rpow_sum`, `appendix_convex_increment`.
- Section 3.1 (`\label{thm:exact}`): `zetaPartialSum_rpow_ge`, `finiteDeficiency_nonneg`,
  `finiteDeficiency_pos`, `finiteDeficiency_succ_sub`, `finiteDeficiency_increment_nonneg`,
  `finiteDeficiency_eq_sum_increments`, `monotone_finiteDeficiency`,
  `tendsto_finiteDeficiency`, `infDeficiency_eq`, `tendsto_finiteDeficiency_infDeficiency`,
  `infDeficiency_pos`, `exact_deficiency_identity`, `finiteDeficiency_le_infDeficiency`,
  `zetaPartialSum_rpow_le_zetaReal_rpow`.
-/

public section

namespace Papers.arxiv_2604_16530

open Filter Topology

/-! ### Convexity and Superadditivity of Power Maps -/

/-- For `1 ≤ α`, `x ↦ x ^ α` is convex on `[0, ∞)`. -/
theorem convexOn_rpow_Ici {α : ℝ} (hα : 1 ≤ α) :
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ α) :=
  convexOn_rpow hα

/-- For `1 < α`, `x ↦ x ^ α` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_rpow_Ici {α : ℝ} (hα : 1 < α) :
    StrictConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ α) :=
  strictConvexOn_rpow hα

/-- Superadditivity `a ^ α + b ^ α ≤ (a + b) ^ α` for `0 ≤ a`, `0 ≤ b`, and `1 ≤ α`. -/
theorem rpow_add_ge_add_rpow {α a b : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ α + b ^ α ≤ (a + b) ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hα0.ne']
  · have hconv := (convexOn_rpow_Ici hα).2
    have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have habmem : a + b ∈ Set.Ici (0 : ℝ) := hab.le
    have ha_step := hconv h0mem habmem (show 0 ≤ 1 - a / (a + b) by
      rw [sub_nonneg, div_le_one hab]; linarith) (div_nonneg ha hab.le) (by ring)
    have hb_step := hconv h0mem habmem (show 0 ≤ 1 - b / (a + b) by
      rw [sub_nonneg, div_le_one hab]; linarith) (div_nonneg hb hab.le) (by ring)
    simp only [Real.zero_rpow hα0.ne', smul_eq_mul, mul_zero, zero_add,
      div_mul_cancel₀ _ hab.ne'] at ha_step hb_step
    calc a ^ α + b ^ α
        ≤ (a / (a + b)) * (a + b) ^ α + (b / (a + b)) * (a + b) ^ α := add_le_add ha_step hb_step
      _ = ((a + b) / (a + b)) * (a + b) ^ α := by ring
      _ = (a + b) ^ α := by rw [div_self hab.ne', one_mul]

/-- Strict superadditivity `a ^ α + b ^ α < (a + b) ^ α` for `0 < a`, `0 < b`, and `1 < α`. -/
theorem rpow_add_gt_add_rpow {α a b : ℝ} (hα : 1 < α) (ha : 0 < a) (hb : 0 < b) :
    a ^ α + b ^ α < (a + b) ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hab : 0 < a + b := add_pos ha hb
  have hconv := (strictConvexOn_rpow_Ici hα).2
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have habmem : a + b ∈ Set.Ici (0 : ℝ) := hab.le
  have ha_step := hconv h0mem habmem hab.ne (show 0 < 1 - a / (a + b) by
    rw [sub_pos, div_lt_one hab]; linarith) (div_pos ha hab) (by ring)
  have hb_step := hconv h0mem habmem hab.ne (show 0 < 1 - b / (a + b) by
    rw [sub_pos, div_lt_one hab]; linarith) (div_pos hb hab) (by ring)
  simp only [Real.zero_rpow hα0.ne', smul_eq_mul, mul_zero, zero_add,
    div_mul_cancel₀ _ hab.ne'] at ha_step hb_step
  calc a ^ α + b ^ α
      < (a / (a + b)) * (a + b) ^ α + (b / (a + b)) * (a + b) ^ α := add_lt_add ha_step hb_step
    _ = ((a + b) / (a + b)) * (a + b) ^ α := by ring
    _ = (a + b) ^ α := by rw [div_self hab.ne', one_mul]

/-- Finite-sum superadditivity `∑ i ∈ s, (f i) ^ α ≤ (∑ i ∈ s, f i) ^ α` for nonnegative `f`
and `1 ≤ α`. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {α : ℝ} (hα : 1 ≤ α) :
    ∑ i ∈ s, (f i) ^ α ≤ (∑ i ∈ s, f i) ^ α := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hα0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    calc (f a) ^ α + ∑ i ∈ s, (f i) ^ α
        ≤ (f a) ^ α + (∑ i ∈ s, f i) ^ α := add_le_add le_rfl (ih hfs)
      _ ≤ (f a + ∑ i ∈ s, f i) ^ α :=
          rpow_add_ge_add_rpow hα hfa (Finset.sum_nonneg hfs)

/-! ### Incremental Structure and Exact Deficiency Identity -/

/-- Superadditivity bound `T_n^{(q)} ≤ (S_n^{(p)})^{q/p}` for `0 < p ≤ q`. -/
theorem zetaPartialSum_rpow_ge {p q : ℝ} (hp : 0 < p) (hq : p ≤ q) (n : ℕ) :
    zetaPartialSum q n ≤ (zetaPartialSum p n) ^ (q / p) := by
  rw [zetaPartialSum_eq_sum_range, zetaPartialSum_eq_sum_range]
  have hα : 1 ≤ q / p := (one_le_div hp).mpr hq
  have hterm : ∑ k ∈ Finset.range n, ((k + 1 : ℝ)) ^ (-q) =
      ∑ k ∈ Finset.range n, (((k + 1 : ℝ)) ^ (-p)) ^ (q / p) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    field_simp [hp.ne']
  rw [hterm]
  exact sum_rpow_le_rpow_sum (Finset.range n) (fun _ _ ↦ by positivity) hα

/-- Nonnegativity `0 ≤ D_n^{(p,q)}` for `0 < p ≤ q`. -/
theorem finiteDeficiency_nonneg {p q : ℝ} (hp : 0 < p) (hq : p ≤ q) (n : ℕ) :
    0 ≤ finiteDeficiency p q n := by
  rw [finiteDeficiency_def]
  exact sub_nonneg.mpr (zetaPartialSum_rpow_ge hp hq n)

/-- Step difference `D_{n+1}^{(p,q)} - D_n^{(p,q)} = (S_{n+1}^{(p)})^{q/p} - (S_n^{(p)})^{q/p} -
(n + 1)^{-q}`. -/
theorem finiteDeficiency_succ_sub (p q : ℝ) (n : ℕ) :
    finiteDeficiency p q (n + 1) - finiteDeficiency p q n =
      (zetaPartialSum p (n + 1)) ^ (q / p) - (zetaPartialSum p n) ^ (q / p) -
        ((n + 1 : ℝ)) ^ (-q) := by
  rw [finiteDeficiency_def, finiteDeficiency_def, zetaPartialSum_succ q n]
  ring

/-- Nonnegativity of each incremental deficiency contribution for `0 < p ≤ q`. -/
theorem finiteDeficiency_increment_nonneg {p q : ℝ} (hp : 0 < p) (hq : p ≤ q) (n : ℕ) :
    0 ≤ (zetaPartialSum p (n + 1)) ^ (q / p) - (zetaPartialSum p n) ^ (q / p) -
      ((n + 1 : ℝ)) ^ (-q) := by
  have hα : 1 ≤ q / p := (one_le_div hp).mpr hq
  have hpow : (((n + 1 : ℝ)) ^ (-p)) ^ (q / p) = ((n + 1 : ℝ)) ^ (-q) := by
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    field_simp [hp.ne']
  have hadd := rpow_add_ge_add_rpow hα (zetaPartialSum_nonneg p n)
    (show 0 ≤ ((n + 1 : ℝ)) ^ (-p) by positivity)
  rw [← zetaPartialSum_succ p n, hpow] at hadd
  linarith

/-- Convexity inequality
`(S_k^{(p)})^{q/p} ≥ (S_{k-1}^{(p)})^{q/p} + (S_k^{(p)} - S_{k-1}^{(p)})^{q/p}`
for `1 < p < q` and `1 ≤ k`. -/
theorem appendix_convex_increment {p q : ℝ} (hp : 1 < p) (hqp : p < q)
    {k : ℕ} (hk : 1 ≤ k) :
    (zetaPartialSum p (k - 1)) ^ (q / p) +
        (zetaPartialSum p k - zetaPartialSum p (k - 1)) ^ (q / p) ≤
      (zetaPartialSum p k) ^ (q / p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα : 1 ≤ q / p := (one_le_div hp0).mpr hqp.le
  simp only [Nat.succ_sub_one, zetaPartialSum_succ, add_sub_cancel_left]
  exact rpow_add_ge_add_rpow hα (zetaPartialSum_nonneg p m) (by positivity)

/-- Incremental telescoping representation
`D_n^{(p,q)} = ∑_{k=2}^n ((S_k^{(p)})^{q/p} - (S_{k-1}^{(p)})^{q/p} - k^{-q})` for `1 ≤ n`. -/
theorem finiteDeficiency_eq_sum_increments (p q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    finiteDeficiency p q n =
      ∑ k ∈ Finset.Icc 2 n,
        ((zetaPartialSum p k) ^ (q / p) - (zetaPartialSum p (k - 1)) ^ (q / p) -
          (k : ℝ) ^ (-q)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h2 : 2 ≤ m + 1 := by omega
    rw [Finset.sum_Icc_succ_top h2, ← ih, add_comm,
      ← sub_eq_iff_eq_add', show 1 + m = m + 1 by omega, finiteDeficiency_succ_sub]
    simp

/-- `n ↦ D_n^{(p,q)}` is monotone nondecreasing for `0 < p ≤ q`. -/
theorem monotone_finiteDeficiency {p q : ℝ} (hp : 0 < p) (hq : p ≤ q) :
    Monotone (finiteDeficiency p q) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [← sub_nonneg, finiteDeficiency_succ_sub]
  exact finiteDeficiency_increment_nonneg hp hq n

/-- Strict positivity `0 < D_n^{(p,q)}` for `0 < p < q` and `2 ≤ n`. -/
theorem finiteDeficiency_pos {p q : ℝ} (hp : 0 < p) (hq : p < q) {n : ℕ} (hn : 2 ≤ n) :
    0 < finiteDeficiency p q n := by
  have hd2 : 0 < finiteDeficiency p q 2 := by
    have hα : 1 < q / p := (one_lt_div hp).mpr hq
    have hstrict := rpow_add_gt_add_rpow hα (zetaPartialSum_pos p (le_refl 1))
      (show 0 < ((2 : ℝ)) ^ (-p) by positivity)
    have hpow : ((2 : ℝ) ^ (-p)) ^ (q / p) = (2 : ℝ) ^ (-q) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      field_simp [hp.ne']
    have hsub := finiteDeficiency_succ_sub p q 1
    simp only [finiteDeficiency_one, sub_zero, Nat.cast_one, one_add_one_eq_two] at hsub
    have hs2 : zetaPartialSum p 2 = zetaPartialSum p 1 + (2 : ℝ) ^ (-p) := by
      simpa [one_add_one_eq_two] using zetaPartialSum_succ p 1
    rw [hsub, hs2]
    linarith [hpow]
  exact hd2.trans_le (monotone_finiteDeficiency hp hq.le hn)

/-- Convergence `D_n^{(p,q)} → ζ(p)^{q/p} - ζ(q)` as `n → ∞` for `1 < p < q`. -/
theorem tendsto_finiteDeficiency {p q : ℝ} (hp : 1 < p) (hq : p < q) :
    Tendsto (finiteDeficiency p q) atTop (𝓝 ((zetaReal p) ^ (q / p) - zetaReal q)) := by
  have hq1 : 1 < q := hp.trans hq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hqp0 : 0 < q / p := div_pos (zero_lt_one.trans hq1) hp0
  have hpow : Tendsto (fun n ↦ (zetaPartialSum p n) ^ (q / p)) atTop
      (𝓝 ((zetaReal p) ^ (q / p))) :=
    (tendsto_zetaPartialSum hp).rpow_const (Or.inr hqp0.le)
  convert hpow.sub (tendsto_zetaPartialSum hq1) using 1
  ext n
  exact finiteDeficiency_def p q n

/-- Closed-form value `D_∞^{(p,q)} = ζ(p)^{q/p} - ζ(q)` for `1 < p < q`. -/
theorem infDeficiency_eq {p q : ℝ} (hp : 1 < p) (hq : p < q) :
    infDeficiency p q = (zetaReal p) ^ (q / p) - zetaReal q := by
  rw [infDeficiency_def]
  exact (tendsto_finiteDeficiency hp hq).limUnder_eq

/-- For `1 < p < q`, `D_n^{(p,q)}` converges to `D_∞^{(p,q)}` as `n → ∞`. -/
theorem tendsto_finiteDeficiency_infDeficiency {p q : ℝ} (hp : 1 < p) (hq : p < q) :
    Tendsto (finiteDeficiency p q) atTop (𝓝 (infDeficiency p q)) := by
  rw [infDeficiency_eq hp hq]
  exact tendsto_finiteDeficiency hp hq

/-- **Exact Deficiency Identity**: for every `1 < p < q`,
`ζ(q) = ζ(p)^{q/p} - D_∞^{(p,q)}`. -/
theorem exact_deficiency_identity {p q : ℝ} (hp : 1 < p) (hq : p < q) :
    zetaReal q = (zetaReal p) ^ (q / p) - infDeficiency p q := by
  rw [infDeficiency_eq hp hq]
  ring

/-- Upper bound `D_n^{(p,q)} ≤ D_∞^{(p,q)}` for `1 < p < q`. -/
theorem finiteDeficiency_le_infDeficiency {p q : ℝ} (hp : 1 < p) (hq : p < q) (n : ℕ) :
    finiteDeficiency p q n ≤ infDeficiency p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [infDeficiency_eq hp hq]
  refine ge_of_tendsto (tendsto_finiteDeficiency hp hq) ?_
  filter_upwards [eventually_ge_atTop n] with m hnm
  exact monotone_finiteDeficiency hp0 hq.le hnm

/-- Strict positivity `0 < D_∞^{(p,q)}` for `1 < p < q`. -/
theorem infDeficiency_pos {p q : ℝ} (hp : 1 < p) (hq : p < q) :
    0 < infDeficiency p q :=
  (finiteDeficiency_pos (zero_lt_one.trans hp) hq (le_refl 2)).trans_le
    (finiteDeficiency_le_infDeficiency hp hq 2)

/-- Chain of inequalities `T_n^{(q)} ≤ (S_n^{(p)})^{q/p} ≤ ζ(p)^{q/p}` for `1 < p < q`. -/
theorem zetaPartialSum_rpow_le_zetaReal_rpow {p q : ℝ} (hp : 1 < p) (hq : p < q) (n : ℕ) :
    zetaPartialSum q n ≤ (zetaPartialSum p n) ^ (q / p) ∧
      (zetaPartialSum p n) ^ (q / p) ≤ (zetaReal p) ^ (q / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq1 : 1 < q := hp.trans hq
  refine ⟨zetaPartialSum_rpow_ge hp0 hq.le n, ?_⟩
  exact Real.rpow_le_rpow (zetaPartialSum_nonneg p n) (zetaPartialSum_le_zetaReal hp n)
    (div_nonneg (zero_lt_one.trans hq1).le hp0.le)

end Papers.arxiv_2604_16530
