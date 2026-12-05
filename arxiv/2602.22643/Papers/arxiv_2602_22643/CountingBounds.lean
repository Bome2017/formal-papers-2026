module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Counting Bounds for Weakly Equivalent Flows

This module formalizes Section 5.1 (`\label{counting}`) of Lei Jin and Yixiao Qiao,
*Topological entropy, mean dimension, and weakly equivalent flows* (`arXiv:2602.22643v1`),
establishing binomial cardinality bounds and factorial-logarithm asymptotics for monotone integer
tuples `countingSet L n N`, under standard Lean axioms:
$$\lim_{N \to \infty} \frac{1}{N} \lim_{n \to \infty} \frac{\log \#A_{n, N}}{n} = 0.$$

## Main declarations

* `Papers.«arxiv-2602.22643».countingSet`,
  `Papers.«arxiv-2602.22643».countingSet_def`,
  `Papers.«arxiv-2602.22643».mem_countingSet`:
  the finite set $A_{n, N}$ of monotone integer tuples in $[0, L N n]^n$.
* `Papers.«arxiv-2602.22643».card_countingSet_le`,
  `Papers.«arxiv-2602.22643».card_countingSet_ge`:
  binomial upper and lower bounds $\binom{(LN+1)n-1}{n-1} \le \#A_{n, N} \le \binom{(LN+1)n}{n}$.
* `Papers.«arxiv-2602.22643».countingLimit`,
  `Papers.«arxiv-2602.22643».countingLimit_def`,
  `Papers.«arxiv-2602.22643».tendsto_log_card_countingSet_div_atTop`,
  `Papers.«arxiv-2602.22643».tendsto_inv_mul_countingSet_limit_atTop`:
  exact exponential growth rate in $n$ and vanishing normalized limit as $N \to \infty$.

## Source correspondence

Corresponds to Section 5.1 (`\label{counting}`) of `arXiv:2602.22643v1`:
* `countingSet`, `card_countingSet_le`, `card_countingSet_ge`,
  `tendsto_log_card_countingSet_div_atTop`, `tendsto_inv_mul_countingSet_limit_atTop`.

-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2602_22643

/-! ### Section 5.1: Elementary counting lemma (`\label{counting}`) -/

section CountingLemma

/-- The finite set $A_{n, N} = \{(a_j)_{j=0}^{n-1} \in [0, L N n]^n \cap \mathbb{Z}^n :
a_0 \le \cdots \le a_{n-1}\}$ of monotone integer tuples. -/
def countingSet (L n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 0 (L * N * n)).filter Monotone

/-- Definitional formula for `countingSet`. -/
theorem countingSet_def (L n N : ℕ) :
    countingSet L n N =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 0 (L * N * n)).filter Monotone := by rfl

/-- Membership characterization for `countingSet`. -/
@[simp, grind =]
theorem mem_countingSet {L n N : ℕ} {a : Fin n → ℕ} :
    a ∈ countingSet L n N ↔ Monotone a ∧ ∀ j : Fin n, a j ≤ L * N * n := by
  simp [countingSet, and_comm]

private lemma strictMono_add_val {n : ℕ} {a : Fin n → ℕ} (ha : Monotone a) :
    StrictMono fun j : Fin n ↦ a j + j.1 := fun _ _ hij ↦
  Nat.add_lt_add_of_le_of_lt (ha hij.le) hij

/-- Upper bound $\#A_{n, N} \le \binom{(LN + 1)n}{n}$ via the strictly increasing shift
$a \mapsto \{a_j + j : j < n\}$. -/
theorem card_countingSet_le (L n N : ℕ) :
    (countingSet L n N).card ≤ Nat.choose ((L * N + 1) * n) n := by
  let B : ℕ := (L * N + 1) * n
  let Φ (a : Fin n → ℕ) : Finset (Fin B) := Finset.univ.image fun j : Fin n ↦
    ⟨min (a j + j.1) (B - 1), by
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j
      exact Nat.lt_of_le_of_lt (min_le_right _ _)
        (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) hn) Nat.one_pos)⟩
  have hbound_a : ∀ {a : Fin n → ℕ}, a ∈ countingSet L n N →
      ∀ j : Fin n, a j + j.1 ≤ B - 1 := fun ha j ↦ by
    have h1 := (mem_countingSet.mp ha).2 j; have h2 := j.2
    dsimp [B]; rw [add_mul, one_mul]; omega
  have hΦ_mem : ∀ a ∈ countingSet L n N,
      Φ a ∈ (Finset.univ : Finset (Fin B)).powersetCard n := fun a ha ↦ by
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    have hinj : Injective fun j : Fin n ↦
        (⟨min (a j + j.1) (B - 1), by
          have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j
          exact Nat.lt_of_le_of_lt (min_le_right _ _)
            (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) hn) Nat.one_pos)⟩ : Fin B) := by
      intro i j hij
      have hval := congrArg Fin.val hij
      dsimp only at hval
      rw [min_eq_left (hbound_a ha i), min_eq_left (hbound_a ha j)] at hval
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hval (strictMono_add_val (mem_countingSet.mp ha).1 hlt).ne
      · rfl
      · exact absurd hval.symm (strictMono_add_val (mem_countingSet.mp ha).1 hgt).ne
    exact (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_fin n)
  have hΦ_inj : Set.InjOn Φ ↑(countingSet L n N) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    let mkFn (c : Fin n → ℕ) (hc : c ∈ countingSet L n N) : Fin n → Fin B := fun j ↦
      ⟨c j + j.1, by
        have hle := hbound_a hc j
        have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j
        have hB : 0 < B := Nat.mul_pos (Nat.succ_pos _) hn
        omega⟩
    have himg_eq : ∀ {c : Fin n → ℕ} (hc : c ∈ countingSet L n N),
        Φ c = Finset.univ.image (mkFn c hc) := fun hc ↦
      Finset.image_congr fun j _ ↦ Fin.ext (min_eq_left (hbound_a hc j))
    have himg : Finset.univ.image (mkFn a ha) = Finset.univ.image (mkFn b hb) :=
      (himg_eq ha).symm.trans (hab.trans (himg_eq hb))
    have hcard_a : (Finset.univ.image (mkFn a ha)).card = n :=
      (Finset.card_image_of_injective Finset.univ fun _ _ hij ↦
        (strictMono_add_val (mem_countingSet.mp ha).1).injective (congrArg Fin.val hij)).trans
        (Finset.card_fin n)
    have hcard_b : (Finset.univ.image (mkFn b hb)).card = n :=
      (Finset.card_image_of_injective Finset.univ fun _ _ hij ↦
        (strictMono_add_val (mem_countingSet.mp hb).1).injective (congrArg Fin.val hij)).trans
        (Finset.card_fin n)
    have heqa := Finset.orderEmbOfFin_unique hcard_a
      (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (fun _ _ hij ↦ strictMono_add_val (mem_countingSet.mp ha).1 hij)
    have heqb := Finset.orderEmbOfFin_unique hcard_b
      (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (fun _ _ hij ↦ strictMono_add_val (mem_countingSet.mp hb).1 hij)
    have hord : (Finset.univ.image (mkFn a ha)).orderEmbOfFin hcard_a =
        (Finset.univ.image (mkFn b hb)).orderEmbOfFin hcard_b := by
      congr 1
    ext j
    have hv := congrArg Fin.val (congrFun (heqa.trans (congrArg DFunLike.coe hord) |>.trans
      heqb.symm) j)
    dsimp only [mkFn] at hv; omega
  calc (countingSet L n N).card
      = ((countingSet L n N).image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
    _ ≤ ((Finset.univ : Finset (Fin B)).powersetCard n).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hΦ_mem)
    _ = Nat.choose B n := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma strictMono_nat_diff_ge {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) :
    ∀ {a b : ℕ} (ha : a < k) (hb : b < k), a ≤ b →
      (f ⟨a, ha⟩) + (b - a) ≤ f ⟨b, hb⟩ := by
  intro a b ha hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a + m < k := by omega
    have hlt := hf (show (⟨a + m, h1⟩ : Fin k) < ⟨a + (m + 1), hb⟩ from by simp)
    have hih := ih h1; omega

/-- Lower bound $\binom{(LN + 1)n - 1}{n - 1} \le \#A_{n, N}$ for $0 < n$ via the maximal-tail
subset $A_{n, N}^{L N n}$. -/
theorem card_countingSet_ge (L : ℕ) {n : ℕ} (hn : 0 < n) (N : ℕ) :
    Nat.choose ((L * N + 1) * n - 1) (n - 1) ≤ (countingSet L n N).card := by
  let B : ℕ := (L * N + 1) * n - 1
  let M : ℕ := L * N * n
  have hB_eq : B + 1 = M + n := by
    have hpos : 1 ≤ (L * N + 1) * n := Nat.mul_pos (Nat.succ_pos _) hn
    dsimp [B, M]; rw [Nat.sub_add_cancel hpos]; ring
  let Ψ (s : Finset (Fin B)) : Fin n → ℕ := fun j ↦
    if hj : j.1 < n - 1 then
      if hs : s.card = n - 1 then (s.orderEmbOfFin hs ⟨j.1, hj⟩).1 - j.1 else 0
    else M
  have hge_idx : ∀ {s : Finset (Fin B)} (hs : s.card = n - 1) {i : ℕ} (hi : i < n - 1),
      i ≤ (Finset.orderEmbOfFin s hs ⟨i, hi⟩).1 := fun {s} hs {i} hi ↦ by
    have hd := strictMono_nat_diff_ge (Finset.orderEmbOfFin s hs).strictMono (by omega) hi
      (Nat.zero_le _)
    omega
  have hle_M : ∀ {s : Finset (Fin B)} (hs : s.card = n - 1) {i : ℕ} (hi : i < n - 1),
      (Finset.orderEmbOfFin s hs ⟨i, hi⟩).1 - i ≤ M := fun {s} hs {i} hi ↦ by
    have hlast : n - 2 < n - 1 := by omega
    have hd := strictMono_nat_diff_ge (Finset.orderEmbOfFin s hs).strictMono hi hlast (by omega)
    have hbound : (Finset.orderEmbOfFin s hs ⟨n - 2, hlast⟩).1 < B :=
      (Finset.orderEmbOfFin s hs ⟨n - 2, hlast⟩).2
    have _ := hB_eq; omega
  have hΨ_mem : ∀ s ∈ (Finset.univ : Finset (Fin B)).powersetCard (n - 1),
      Ψ s ∈ countingSet L n N := fun s hs ↦ by
    have hcard : s.card = n - 1 := (Finset.mem_powersetCard.mp hs).2
    rw [mem_countingSet]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [Ψ]
      by_cases hj : j.1 < n - 1
      · have hi : i.1 < n - 1 := lt_of_le_of_lt hij hj
        simp only [hi, hj, hcard, ↓reduceDIte]
        have hd := strictMono_nat_diff_ge (s.orderEmbOfFin hcard).strictMono hi hj hij
        have hi0 := hge_idx hcard hi; omega
      · simp only [hj, ↓reduceDIte]
        by_cases hi : i.1 < n - 1
        · simp only [hi, hcard, ↓reduceDIte]; exact hle_M hcard hi
        · simp only [hi, ↓reduceDIte]; exact le_rfl
    · dsimp only [Ψ]
      by_cases hj : j.1 < n - 1
      · simp only [hj, hcard, ↓reduceDIte]; exact hle_M hcard hj
      · simp only [hj, ↓reduceDIte]; exact le_rfl
  have hΨ_inj : Set.InjOn Ψ ↑((Finset.univ : Finset (Fin B)).powersetCard (n - 1)) := by
    intro s₁ hs₁ s₂ hs₂ hseq
    have hc₁ : s₁.card = n - 1 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs₁)).2
    have hc₂ : s₂.card = n - 1 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs₂)).2
    have hemb : ∀ i : Fin (n - 1), s₁.orderEmbOfFin hc₁ i = s₂.orderEmbOfFin hc₂ i :=
      fun ⟨i, hi⟩ ↦ by
        have hi₁ := hge_idx hc₁ hi
        have hi₂ := hge_idx hc₂ hi
        have hval := congrFun hseq ⟨i, by omega⟩
        dsimp only [Ψ] at hval
        simp only [hi, hc₁, hc₂, ↓reduceDIte] at hval
        exact Fin.ext (by omega)
    rw [← Finset.image_orderEmbOfFin_univ s₁ hc₁, ← Finset.image_orderEmbOfFin_univ s₂ hc₂]
    exact Finset.image_congr fun i _ ↦ hemb i
  calc Nat.choose B (n - 1)
      = ((Finset.univ : Finset (Fin B)).powersetCard (n - 1)).card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = (((Finset.univ : Finset (Fin B)).powersetCard (n - 1)).image Ψ).card :=
        (Finset.card_image_of_injOn hΨ_inj).symm
    _ ≤ (countingSet L n N).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hΨ_mem)

private lemma factorial_log_lower {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 ≤ Real.log (Nat.factorial m : ℝ) := by
  induction m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hlog_div : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
        have hsub : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp; ring
        linarith
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog_div
      have hstep : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hlog_div hk_pos.le).trans_eq (mul_one_div_cancel hk_pos.ne')
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast
      rw [Real.log_mul hk1_pos.ne' hfact_pos.ne']
      linarith [ih hk]

private lemma factorial_log_upper {m : ℕ} (hm : 0 < m) :
    Real.log (Nat.factorial m : ℝ) ≤ ((m : ℝ) + 1) * Real.log (m : ℝ) - (m : ℝ) + 1 := by
  induction m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hlog_div : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -(1 / ((k : ℝ) + 1)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
        linarith
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog_div
      have hm1 : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by linarith
      have hstep : 1 ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hm1 hk1_pos.le
        rwa [mul_one_div_cancel hk1_pos.ne'] at h
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast
      rw [Real.log_mul hk1_pos.ne' hfact_pos.ne']
      linarith [ih hk]

private lemma tendsto_log_natCast_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (4 / ε ^ 2) + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_gt : 4 / ε ^ 2 < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (4 / ε ^ 2) < n))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := Real.log_pow (Real.sqrt (n : ℝ)) 2
    rw [Real.sq_sqrt hn_pos.le] at h; push_cast at h
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hdiv_le : Real.log (n : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
    have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt hn_pos.le).symm
    calc Real.log (n : ℝ) / (n : ℝ)
        ≤ (2 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [← hsq]; exact div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = 2 / Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
  have hsqrt_gt : 2 / ε < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]; calc (2 / ε) ^ 2 = 4 / ε ^ 2 := by ring
      _ < (n : ℝ) := hn_gt
  rw [div_lt_iff₀ hε] at hsqrt_gt
  have hlt_eps : 2 / Real.sqrt (n : ℝ) < ε := (div_lt_iff₀ hsqrt_pos).mpr (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hn_pos.le)]
  exact hdiv_le.trans_lt hlt_eps

/-- Asymptotic growth rate $\lim_{n \to \infty} \frac{1}{n} \log \#A_{n, N} =
\log(L N + 1) + L N \log\bigl(1 + \frac{1}{L N}\bigr)$. -/
noncomputable def countingLimit (L N : ℕ) : ℝ :=
  Real.log ((L * N + 1 : ℕ) : ℝ) +
    ((L * N : ℕ) : ℝ) * Real.log (1 + 1 / ((L * N : ℕ) : ℝ))

/-- Definitional formula for `countingLimit`. -/
theorem countingLimit_def (L N : ℕ) :
    countingLimit L N =
      Real.log ((L * N + 1 : ℕ) : ℝ) +
        ((L * N : ℕ) : ℝ) * Real.log (1 + 1 / ((L * N : ℕ) : ℝ)) := by rfl

/-- Exact asymptotic growth limit in `\label{counting}`:
$\lim_{n \to \infty} \frac{\log \#A_{n, N}}{n} =
\log(LN + 1) + LN \cdot \log\bigl(1 + \frac{1}{LN}\bigr)$ for $L, N \ge 1$. -/
theorem tendsto_log_card_countingSet_div_atTop {L N : ℕ} (hL : 0 < L) (hN : 0 < N) :
    Tendsto (fun n : ℕ ↦ Real.log ((countingSet L n N).card : ℝ) / (n : ℝ)) atTop
      (𝓝 (countingLimit L N)) := by
  let K : ℕ := L * N
  have hK : 0 < K := Nat.mul_pos hL hN
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hlim_eq : countingLimit L N = ((K : ℝ) + 1) * Real.log ((K : ℝ) + 1) -
      (K : ℝ) * Real.log (K : ℝ) := by
    rw [countingLimit_def]; dsimp only [K]; push_cast
    have hdiv : 1 + 1 / ((L : ℝ) * (N : ℝ)) =
        ((L : ℝ) * (N : ℝ) + 1) / ((L : ℝ) * (N : ℝ)) := by field_simp [hK_pos.ne']
    rw [hdiv, Real.log_div (by positivity) (by positivity)]
    ring
  have hbound : ∀ {n : ℕ}, 0 < n →
      countingLimit L N - (Real.log ((K : ℝ) + 1) + Real.log (K : ℝ) + 2 * Real.log (n : ℝ) + 1) /
          (n : ℝ) ≤
        Real.log ((countingSet L n N).card : ℝ) / (n : ℝ) ∧
      Real.log ((countingSet L n N).card : ℝ) / (n : ℝ) ≤
        countingLimit L N + (Real.log ((K : ℝ) + 1) + Real.log (n : ℝ) - 1) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle_a : n ≤ (K + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos K)
    have hmul_fact : Nat.choose ((K + 1) * n) n * Nat.factorial n * Nat.factorial (K * n) =
        Nat.factorial ((K + 1) * n) := by
      have hsub : (K + 1) * n - n = K * n := by rw [add_mul, one_mul, Nat.add_sub_cancel]
      simpa [hsub] using Nat.choose_mul_factorial_mul_factorial hle_a
    have hch_pos : (0 : ℝ) < (Nat.choose ((K + 1) * n) n : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hle_a)
    have hfn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hfKn_pos : (0 : ℝ) < (Nat.factorial (K * n) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (K * n))
    have hlog_choose : Real.log (Nat.choose ((K + 1) * n) n : ℝ) =
        Real.log (Nat.factorial ((K + 1) * n) : ℝ) - Real.log (Nat.factorial n : ℝ) -
          Real.log (Nat.factorial (K * n) : ℝ) := by
      have hcast : ((Nat.choose ((K + 1) * n) n : ℝ) * (Nat.factorial n : ℝ)) *
          (Nat.factorial (K * n) : ℝ) = (Nat.factorial ((K + 1) * n) : ℝ) := by
        exact_mod_cast hmul_fact
      rw [← hcast, Real.log_mul (mul_pos hch_pos hfn_pos).ne' hfKn_pos.ne',
        Real.log_mul hch_pos.ne' hfn_pos.ne']
      ring
    have hK1n : 0 < (K + 1) * n := Nat.mul_pos (Nat.succ_pos K) hn
    have hKn : 0 < K * n := Nat.mul_pos hK hn
    have hlog_K1n : Real.log (((K + 1) * n : ℕ) : ℝ) =
        Real.log ((K : ℝ) + 1) + Real.log (n : ℝ) := by
      push_cast; exact Real.log_mul hK1_pos.ne' hn_pos.ne'
    have hlog_Kn : Real.log ((K * n : ℕ) : ℝ) = Real.log (K : ℝ) + Real.log (n : ℝ) := by
      push_cast; exact Real.log_mul hK_pos.ne' hn_pos.ne'
    have hch_up : Real.log (Nat.choose ((K + 1) * n) n : ℝ) ≤
        (n : ℝ) * countingLimit L N + Real.log ((K : ℝ) + 1) + Real.log (n : ℝ) - 1 := by
      have h1 := factorial_log_upper hK1n; have h2 := factorial_log_lower hn
      have h3 := factorial_log_lower hKn
      rw [hlog_K1n] at h1; rw [hlog_Kn] at h3; push_cast at h1 h2 h3
      rw [hlog_choose, hlim_eq]; nlinarith
    have hch_lo : (n : ℝ) * countingLimit L N - Real.log (K : ℝ) - 2 * Real.log (n : ℝ) - 1 ≤
        Real.log (Nat.choose ((K + 1) * n) n : ℝ) := by
      have h1 := factorial_log_lower hK1n; have h2 := factorial_log_upper hn
      have h3 := factorial_log_upper hKn
      rw [hlog_K1n] at h1; rw [hlog_Kn] at h3; push_cast at h1 h2 h3
      rw [hlog_choose, hlim_eq]; nlinarith
    have hcard_pos : (0 : ℝ) < ((countingSet L n N).card : ℝ) := by
      refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun _ ↦ 0, ?_⟩)
      rw [mem_countingSet]; exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ Nat.zero_le _⟩
    have hcard_ge : (Nat.choose ((K + 1) * n) n : ℝ) / ((K : ℝ) + 1) ≤
        ((countingSet L n N).card : ℝ) := by
      have h1 : (Nat.choose ((K + 1) * n - 1) (n - 1) : ℝ) ≤
          ((countingSet L n N).card : ℝ) := by exact_mod_cast card_countingSet_ge L hn N
      have hch_pred : ((K : ℝ) + 1) * (Nat.choose ((K + 1) * n - 1) (n - 1) : ℝ) =
          (Nat.choose ((K + 1) * n) n : ℝ) := by
        have h := Nat.add_one_mul_choose_eq ((K + 1) * n - 1) (n - 1)
        rw [Nat.sub_add_cancel hK1n, Nat.sub_add_cancel hn] at h
        have hc : ((K + 1) * n : ℝ) * (Nat.choose ((K + 1) * n - 1) (n - 1) : ℝ) =
            (Nat.choose ((K + 1) * n) n : ℝ) * (n : ℝ) := by exact_mod_cast h
        exact mul_right_cancel₀ hn_pos.ne' (by linarith)
      rw [div_le_iff₀ hK1_pos]; nlinarith
    have hlog_up : Real.log ((countingSet L n N).card : ℝ) ≤
        (n : ℝ) * countingLimit L N + Real.log ((K : ℝ) + 1) + Real.log (n : ℝ) - 1 :=
      (Real.log_le_log hcard_pos (by exact_mod_cast card_countingSet_le L n N)).trans hch_up
    have hlog_lo : Real.log (Nat.choose ((K + 1) * n) n : ℝ) - Real.log ((K : ℝ) + 1) ≤
        Real.log ((countingSet L n N).card : ℝ) := by
      rw [← Real.log_div hch_pos.ne' hK1_pos.ne']
      exact Real.log_le_log (div_pos hch_pos hK1_pos) hcard_ge
    constructor
    · rw [le_div_iff₀ hn_pos]
      have hdiv : (countingLimit L N - (Real.log ((K : ℝ) + 1) + Real.log (K : ℝ) +
          2 * Real.log (n : ℝ) + 1) / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) * countingLimit L N -
            (Real.log ((K : ℝ) + 1) + Real.log (K : ℝ) + 2 * Real.log (n : ℝ) + 1) := by
        field_simp [hn_pos.ne']
      linarith
    · rw [div_le_iff₀ hn_pos]
      have hdiv : (countingLimit L N +
          (Real.log ((K : ℝ) + 1) + Real.log (n : ℝ) - 1) / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) * countingLimit L N + Real.log ((K : ℝ) + 1) + Real.log (n : ℝ) - 1 := by
        field_simp [hn_pos.ne']; ring
      linarith
  have hlo_lim : Tendsto (fun n : ℕ ↦ countingLimit L N -
      (Real.log ((K : ℝ) + 1) + Real.log (K : ℝ) + 2 * Real.log (n : ℝ) + 1) / (n : ℝ))
      atTop (𝓝 (countingLimit L N)) := by
    have hterm : Tendsto (fun n : ℕ ↦
        (Real.log ((K : ℝ) + 1) + Real.log (K : ℝ) + 1) / (n : ℝ) +
          2 * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_log_natCast_div_atTop.const_mul 2)
    have hsub : Tendsto (fun n : ℕ ↦ countingLimit L N -
        ((Real.log ((K : ℝ) + 1) + Real.log (K : ℝ) + 1) / (n : ℝ) +
          2 * (Real.log (n : ℝ) / (n : ℝ)))) atTop (𝓝 (countingLimit L N)) := by
      simpa using tendsto_const_nhds.sub hterm
    refine hsub.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']; ring
  have hhi_lim : Tendsto (fun n : ℕ ↦
      countingLimit L N + (Real.log ((K : ℝ) + 1) + Real.log (n : ℝ) - 1) / (n : ℝ))
      atTop (𝓝 (countingLimit L N)) := by
    have hterm : Tendsto (fun n : ℕ ↦
        (Real.log ((K : ℝ) + 1) - 1) / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        tendsto_log_natCast_div_atTop
    have hadd : Tendsto (fun n : ℕ ↦ countingLimit L N +
        ((Real.log ((K : ℝ) + 1) - 1) / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 (countingLimit L N)) := by
      simpa using tendsto_const_nhds.add hterm
    refine hadd.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    ((eventually_gt_atTop 0).mono fun _ hn ↦ (hbound hn).1)
    ((eventually_gt_atTop 0).mono fun _ hn ↦ (hbound hn).2)

/-- Second limit of `\label{counting}`:
$\lim_{N \to \infty} \frac{1}{N} \bigl(\log(L N + 1) + L N \log(1 + \frac{1}{L N})\bigr) = 0$
for any $L \ge 1$. -/
theorem tendsto_inv_mul_countingSet_limit_atTop {L : ℕ} (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * countingLimit L N) atTop (𝓝 0) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hbound : ∀ {N : ℕ}, 0 < N →
      0 ≤ (1 / (N : ℝ)) * countingLimit L N ∧
      (1 / (N : ℝ)) * countingLimit L N ≤
        (Real.log ((L : ℝ) + 1) + 1) / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ) := fun {N} hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hLN_pos : (0 : ℝ) < (L : ℝ) * (N : ℝ) := mul_pos hL_pos hN_pos
    have h2_le : Real.log (1 + 1 / ((L * N : ℕ) : ℝ)) ≤ 1 / ((L : ℝ) * (N : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((L * N : ℕ) : ℝ) by positivity)
      push_cast at h ⊢; linarith
    have h1_le : Real.log ((L * N + 1 : ℕ) : ℝ) ≤ Real.log ((L : ℝ) + 1) + Real.log (N : ℝ) := by
      have hle_mul : ((L * N + 1 : ℕ) : ℝ) ≤ ((L : ℝ) + 1) * (N : ℝ) := by
        have hnat : L * N + 1 ≤ (L + 1) * N := by nlinarith
        exact_mod_cast hnat
      exact (Real.log_le_log (by positivity) hle_mul).trans_eq
        (Real.log_mul (by positivity) hN_pos.ne')
    refine ⟨?_, ?_⟩
    · have h1 : 0 ≤ Real.log ((L * N + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
      have h2 : 0 ≤ Real.log (1 + 1 / ((L * N : ℕ) : ℝ)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / ((L * N : ℕ) : ℝ) by positivity])
      rw [countingLimit_def]; positivity
    · rw [countingLimit_def, mul_add]
      have hterm1 : (1 / (N : ℝ)) * Real.log ((L * N + 1 : ℕ) : ℝ) ≤
          Real.log ((L : ℝ) + 1) / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ) :=
        (mul_le_mul_of_nonneg_left h1_le (by positivity)).trans_eq (by ring)
      have hterm2 : (1 / (N : ℝ)) * (((L * N : ℕ) : ℝ) * Real.log (1 + 1 / ((L * N : ℕ) : ℝ))) ≤
          1 / (N : ℝ) := by
        rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_left h2_le (by positivity)).trans_eq ?_
        push_cast; field_simp [hN_pos.ne', hL_pos.ne']
      linarith [show (Real.log ((L : ℝ) + 1) + 1) / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ) =
        Real.log ((L : ℝ) + 1) / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ) + 1 / (N : ℝ) by ring]
  have hhi_lim : Tendsto (fun N : ℕ ↦
      (Real.log ((L : ℝ) + 1) + 1) / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      tendsto_log_natCast_div_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim
    ((eventually_gt_atTop 0).mono fun _ hN ↦ (hbound hN).1)
    ((eventually_gt_atTop 0).mono fun _ hN ↦ (hbound hN).2)

end CountingLemma

end Papers.arxiv_2602_22643
