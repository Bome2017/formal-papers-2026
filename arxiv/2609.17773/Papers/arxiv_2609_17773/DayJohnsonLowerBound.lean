module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, Zixuan Xu, "Generalized short
   monochromatic odd cycles", arXiv:2609.17773, https://arxiv.org/abs/2609.17773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17773.RootedBraceletDecomp
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Day–Johnson Potential Argument and Asymptotic Lower Bound for $L_r(k)$

This module formalizes the bridge from rooted bracelet decompositions to diameter lower bounds,
the iterative Day–Johnson parameter sequence and potential decrease, and the asymptotic lower bound
$L_r(k) \ge 2^{\Omega(\sqrt{\log k})}$ from Sammy Luo and Zixuan Xu,
"Generalized Short Monochromatic Odd Cycles" (`arXiv:2609.17773`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_17773.le_chromaticDiamRamsey_of_hasRootedBraceletDecomp`:
  an $(r; n_1, \dots, n_k)$-RBD of $K_{r^k + 1}$ with all $n_i \ge d \ge 1$ witnesses
  $L_r(k) \ge d$.
- `Papers.arxiv_2609_17773.djStep`, `Papers.arxiv_2609_17773.djSeq`:
  the iterative Day–Johnson parameter step and sequence starting from $(1)$.
- `Papers.arxiv_2609_17773.hasRootedBraceletDecomp_djSeq`:
  $K_{r^k + 1}$ admits an $(r; \mathrm{djSeq}(k - 1))$-RBD for every $r \ge 2$ and $k \ge 1$.
- `Papers.arxiv_2609_17773.chromaticDiamRamsey_ge_two_pow_of_le`,
  `Papers.arxiv_2609_17773.chromaticDiamRamsey_lower_bound_explicit`,
  `Papers.arxiv_2609_17773.chromaticDiamRamsey_lower_bound_omega`:
  the explicit and asymptotic lower bounds $L_r(k) \ge 2^{\Omega(\sqrt{\log k})}$.
-/

public section

namespace Papers.arxiv_2609_17773

/-! ### 1. From Rooted Bracelet Decompositions to $L_r(k)$ -/

section Bridge

/-- If `K_{r^k + 1}` admits an `(r; n₁, ..., n_k)`-rooted bracelet decomposition with all
`n i ≥ d` and `1 ≤ d`, then `d ≤ L_r(k)`. -/
theorem le_chromaticDiamRamsey_of_hasRootedBraceletDecomp {r k d : ℕ}
    (hr : 2 ≤ r) (hd : 1 ≤ d) {n : Fin k → ℕ} (hn : ∀ i : Fin k, d ≤ n i)
    (h : HasRootedBraceletDecomp (⊤ : SimpleGraph (Fin (r ^ k + 1))) 0 r n) :
    d ≤ chromaticDiamRamsey r k := by
  rw [le_chromaticDiamRamsey_iff]
  intro m hm
  rw [hasRootedBraceletDecomp_def] at h
  obtain ⟨C, φ, _⟩ := h
  refine ⟨C, fun i hsub ↦ ?_⟩
  rw [hasSmallHighChromaticSubgraph_def] at hsub
  rcases hsub with ⟨H, _, hconn, hed, hdiam, hchi⟩
  have hnc : ¬ H.coe.Colorable r := fun hcol ↦ by
    have hle : ((r + 1 : ℕ) : ℕ∞) ≤ r := hchi.trans hcol.chromaticNumber_le
    norm_cast at hle
    omega
  have hle : n i ≤ H.coe.diam :=
    le_diam_of_hom_braceletGraph hr (hd.trans (hn i)) hconn hed hnc ((φ i).comp H.hom)
  have hni := hn i
  omega

end Bridge

/-! ### 2. Day–Johnson Iterative Parameter Sequence and Potential Bound -/

section DayJohnson

/-- Choice of a minimum-entry color index for a nonempty parameter tuple `n : Fin (m + 1) → ℕ`. -/
noncomputable def minColorIdx {m : ℕ} (n : Fin (m + 1) → ℕ) : Fin (m + 1) :=
  Classical.choose (Finset.exists_min_image Finset.univ n Finset.univ_nonempty)

private lemma minColorIdx_le {m : ℕ} (n : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    n (minColorIdx n) ≤ n j :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ n Finset.univ_nonempty)).2 j (Finset.mem_univ j)

/-- One step of the Day–Johnson parameter sequence: swaps a minimum entry of `n` to index `0`,
increments it by `1`, and appends `2 * min_i n i`. -/
noncomputable def djStep {m : ℕ} (n : Fin (m + 1) → ℕ) : Fin (m + 2) → ℕ :=
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 (minColorIdx n)
  Fin.snoc (α := fun _ ↦ ℕ) (Function.update (n ∘ e) 0 ((n ∘ e) 0 + 1)) (2 * (n ∘ e) 0)

/-- Definitional unfolding of `djStep`. -/
theorem djStep_def {m : ℕ} (n : Fin (m + 1) → ℕ) :
    djStep n =
      let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 (minColorIdx n)
      Fin.snoc (α := fun _ ↦ ℕ) (Function.update (n ∘ e) 0 ((n ∘ e) 0 + 1)) (2 * (n ∘ e) 0) := by
  rfl

/-- The `(m + 1)`-color Day–Johnson parameter sequence `djSeq m : Fin (m + 1) → ℕ`, starting with
`(1)` at `m = 0` (`k = 1`). -/
noncomputable def djSeq : (m : ℕ) → Fin (m + 1) → ℕ
  | 0 => fun _ ↦ 1
  | m + 1 => djStep (djSeq m)

/-- Base case of `djSeq`. -/
@[simp]
theorem djSeq_zero : djSeq 0 = fun _ ↦ 1 := by
  funext i; rfl

/-- Inductive step of `djSeq`. -/
@[simp]
theorem djSeq_succ (m : ℕ) : djSeq (m + 1) = djStep (djSeq m) := by
  funext i; rfl

private lemma djSeq_cast {a b : ℕ} (h : a = b) (i : Fin (a + 1)) :
    djSeq a i = djSeq b (i.cast (by rw [h])) := by
  subst h; rfl

private lemma djStep_apply_last {m : ℕ} (n : Fin (m + 1) → ℕ) :
    djStep n (Fin.last (m + 1)) = 2 * n (minColorIdx n) := by
  rw [djStep_def, Fin.snoc_last]
  simp [Equiv.swap_apply_left]

private lemma djStep_apply_zero {m : ℕ} (n : Fin (m + 1) → ℕ) :
    djStep n ((0 : Fin (m + 1)).castSucc) = n (minColorIdx n) + 1 := by
  rw [djStep_def, Fin.snoc_castSucc, Function.update_self]
  simp [Equiv.swap_apply_left]

private lemma djStep_apply_castSucc_ne {m : ℕ} (n : Fin (m + 1) → ℕ)
    {c : Fin (m + 1)} (hc : c ≠ 0) :
    djStep n c.castSucc = n (Equiv.swap 0 (minColorIdx n) c) := by
  rw [djStep_def, Fin.snoc_castSucc, Function.update_of_ne hc]
  rfl

private lemma djStep_lower_bound {m M : ℕ} {n : Fin (m + 1) → ℕ}
    (hn : ∀ i, M ≤ n i) : ∀ j : Fin (m + 2), M ≤ djStep n j := by
  intro j
  induction j using Fin.lastCases with
  | last =>
    rw [djStep_apply_last]
    have h0 := hn (minColorIdx n)
    omega
  | cast c =>
    by_cases hc : c = 0
    · subst hc
      rw [djStep_apply_zero]
      have h0 := hn (minColorIdx n)
      omega
    · rw [djStep_apply_castSucc_ne n hc]
      exact hn _

/-- Every entry of `djSeq m` is at least `1`. -/
theorem one_le_djSeq (m : ℕ) (i : Fin (m + 1)) : 1 ≤ djSeq m i := by
  induction m with
  | zero => simp
  | succ m ih => rw [djSeq_succ]; exact djStep_lower_bound ih i

private lemma djSeq_mono_lower {m M : ℕ} (hm : ∀ i, M ≤ djSeq m i) :
    ∀ s : ℕ, ∀ i : Fin (m + s + 1), M ≤ djSeq (m + s) i := by
  intro s
  induction s with
  | zero => simpa using hm
  | succ s ih =>
    intro i
    rw [djSeq_cast (show m + (s + 1) = (m + s) + 1 by ring), djSeq_succ]
    exact djStep_lower_bound ih _

/-- Existence of the Day–Johnson `(r; djSeq m)`-RBD on `K_{r^{m+1} + 1}` for all `r ≥ 2`. -/
theorem hasRootedBraceletDecomp_djSeq {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    HasRootedBraceletDecomp (⊤ : SimpleGraph (Fin (r ^ (m + 1) + 1))) 0 r (djSeq m) := by
  induction m with
  | zero =>
    let f : Fin (r + 1) ≃ Fin (r ^ 1 + 1) := finCongr (by rw [pow_one])
    let e : (⊤ : SimpleGraph (Fin (r + 1))) ≃g (⊤ : SimpleGraph (Fin (r ^ 1 + 1))) :=
      SimpleGraph.Iso.completeGraph f
    have he0 : e 0 = 0 := Fin.ext (by simp [e, f]; rfl)
    rw [djSeq_zero, ← he0]
    exact (hasRootedBraceletDecomp_one r).congr e
  | succ m ih =>
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 (minColorIdx (djSeq m))
    have hperm : HasRootedBraceletDecomp (⊤ : SimpleGraph (Fin (r ^ (m + 1) + 1))) 0 r
        (djSeq m ∘ e) := ih.perm e
    have hsucc := hasRootedBraceletDecomp_succ hr (Nat.succ_pos m)
      (fun i ↦ one_le_djSeq m (e i)) hperm
    rw [djSeq_succ, djStep_def]
    exact hsucc

private def djPotential (M : ℕ) {m : ℕ} (n : Fin (m + 1) → ℕ) : ℕ :=
  ∑ i : Fin (m + 1), (2 * M - n i)

private lemma djPotential_le {M m : ℕ} {n : Fin (m + 1) → ℕ} (hn : ∀ i, M ≤ n i) :
    djPotential M n ≤ (m + 1) * M := by
  calc djPotential M n
    _ = ∑ i : Fin (m + 1), (2 * M - n i) := rfl
    _ ≤ ∑ _ : Fin (m + 1), M := Finset.sum_le_sum fun i _ ↦ by
        have := hn i; omega
    _ = (m + 1) * M := by simp

private lemma djPotential_step_add_one {M m : ℕ} {n : Fin (m + 1) → ℕ}
    (hn : ∀ i, M ≤ n i) (hlt : n (minColorIdx n) < 2 * M) :
    djPotential M (djStep n) + 1 = djPotential M n := by
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 (minColorIdx n)
  have hsplit_next : djPotential M (djStep n) =
      (∑ c : Fin (m + 1), (2 * M - djStep n c.castSucc)) +
        (2 * M - djStep n (Fin.last (m + 1))) := by
    simpa [djPotential] using Fin.sum_univ_castSucc (fun j ↦ 2 * M - djStep n j)
  have hlast : 2 * M - djStep n (Fin.last (m + 1)) = 0 := by
    rw [djStep_apply_last]
    have := hn (minColorIdx n)
    omega
  have hsum_cast : (∑ c : Fin (m + 1), (2 * M - djStep n c.castSucc)) =
      (2 * M - (n (minColorIdx n) + 1)) +
        ∑ c ∈ Finset.univ.erase (0 : Fin (m + 1)), (2 * M - n (e c)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
      djStep_apply_zero]
    congr 1
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [djStep_apply_castSucc_ne n (Finset.mem_erase.mp hc).1]
  have hsum_cur : djPotential M n =
      (2 * M - n (minColorIdx n)) +
        ∑ c ∈ Finset.univ.erase (0 : Fin (m + 1)), (2 * M - n (e c)) := by
    rw [djPotential, ← e.sum_comp (fun i ↦ 2 * M - n i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    simp [e, Equiv.swap_apply_left]
  rw [hsplit_next, hlast, add_zero, hsum_cast, hsum_cur]
  omega

private lemma djSeq_potential_or_all_ge {M m : ℕ} (hm : ∀ i, M ≤ djSeq m i) :
    ∀ s : ℕ, djPotential M (djSeq (m + s)) + s ≤ djPotential M (djSeq m) ∨
      ∀ i : Fin (m + s + 1), 2 * M ≤ djSeq (m + s) i := by
  intro s
  induction s with
  | zero => left; simp
  | succ s ih =>
    rcases ih with hpot | hall
    · by_cases hlt : djSeq (m + s) (minColorIdx (djSeq (m + s))) < 2 * M
      · left
        have hstep := djPotential_step_add_one (djSeq_mono_lower hm s) hlt
        have hpot_eq : djPotential M (djSeq (m + (s + 1))) =
            djPotential M (djStep (djSeq (m + s))) := by
          simp only [djPotential]
          rw [← Fin.sum_congr' _ (show m + (s + 1) + 1 = (m + s) + 1 + 1 by ring)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [djSeq_cast (show m + (s + 1) = (m + s) + 1 by ring), djSeq_succ]
        rw [hpot_eq]
        omega
      · right
        have hall_s : ∀ i : Fin (m + s + 1), 2 * M ≤ djSeq (m + s) i := fun i ↦ by
          have := minColorIdx_le (djSeq (m + s)) i
          omega
        intro i
        rw [djSeq_cast (show m + (s + 1) = (m + s) + 1 by ring), djSeq_succ]
        exact djStep_lower_bound hall_s _
    · right
      intro i
      rw [djSeq_cast (show m + (s + 1) = (m + s) + 1 by ring), djSeq_succ]
      exact djStep_lower_bound hall _

private lemma djSeq_double_after {M m : ℕ} (hm : ∀ i, M ≤ djSeq m i) :
    ∀ i : Fin (m + (m + 1) * M + 1), 2 * M ≤ djSeq (m + (m + 1) * M) i := by
  rcases djSeq_potential_or_all_ge hm ((m + 1) * M) with hpot | hall
  · have hle : djPotential M (djSeq m) ≤ (m + 1) * M := djPotential_le hm
    have hzero : djPotential M (djSeq (m + (m + 1) * M)) = 0 := by omega
    intro i
    have hterm : 2 * M - djSeq (m + (m + 1) * M) i ≤ djPotential M (djSeq (m + (m + 1) * M)) :=
      Finset.single_le_sum (f := fun j ↦ 2 * M - djSeq (m + (m + 1) * M) j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · exact hall

private def djThreshold : ℕ → ℕ
  | 0 => 0
  | t + 1 => djThreshold t + (djThreshold t + 1) * 2 ^ t

private lemma djThreshold_all_ge (t : ℕ) :
    ∀ i : Fin (djThreshold t + 1), 2 ^ t ≤ djSeq (djThreshold t) i := by
  induction t with
  | zero => simp [djThreshold]
  | succ t ih =>
    rw [djThreshold, pow_succ']
    exact djSeq_double_after ih

private lemma djThreshold_succ_le (t : ℕ) :
    djThreshold t + 1 ≤ 2 ^ (t * (t + 1) / 2) := by
  induction t with
  | zero => simp [djThreshold]
  | succ t ih =>
    have h1 : djThreshold (t + 1) + 1 = (djThreshold t + 1) * (2 ^ t + 1) := by
      simp [djThreshold]; ring
    have h2 : 2 ^ t + 1 ≤ 2 ^ (t + 1) := by
      rw [pow_succ']
      have := Nat.one_le_pow t 2 (by decide)
      omega
    have h3 : t * (t + 1) / 2 + (t + 1) = (t + 1) * (t + 2) / 2 := by
      have hdiv : (t * (t + 1) + 2 * (t + 1)) / 2 = t * (t + 1) / 2 + (t + 1) :=
        Nat.add_mul_div_left (t * (t + 1)) (t + 1) (by decide)
      rw [← hdiv]
      congr 1
      ring
    calc djThreshold (t + 1) + 1
      _ = (djThreshold t + 1) * (2 ^ t + 1) := h1
      _ ≤ 2 ^ (t * (t + 1) / 2) * 2 ^ (t + 1) := Nat.mul_le_mul ih h2
      _ = 2 ^ (t * (t + 1) / 2 + (t + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ ((t + 1) * (t + 2) / 2) := by rw [h3]

end DayJohnson

/-! ### 3. Explicit and Asymptotic Lower Bounds on $L_r(k)$ -/

section LowerBounds

/-- Explicit threshold lower bound: if `2 ^ (t * (t + 1) / 2) ≤ k`, then
`2 ^ t ≤ L_r(k)` for every integer `r ≥ 2`. -/
theorem chromaticDiamRamsey_ge_two_pow_of_le {r k t : ℕ} (hr : 2 ≤ r)
    (hk : 2 ^ (t * (t + 1) / 2) ≤ k) :
    2 ^ t ≤ chromaticDiamRamsey r k := by
  have hk_pos : 1 ≤ k := (Nat.one_le_pow _ 2 (by decide)).trans hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk_pos)
  have hm : djThreshold t ≤ m := by
    have := djThreshold_succ_le t
    omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hm
  have hrbd := hasRootedBraceletDecomp_djSeq hr m
  have hall : ∀ i : Fin (m + 1), 2 ^ t ≤ djSeq m i := by
    intro i
    rw [djSeq_cast hs]
    exact djSeq_mono_lower (djThreshold_all_ge t) s _
  exact le_chromaticDiamRamsey_of_hasRootedBraceletDecomp hr (Nat.one_le_pow t 2 (by decide))
    hall hrbd

/-- Explicit lower bound with concrete exponent constant: for all `r ≥ 2` and `k ≥ 1`,
`2 ^ ((1 / √(3 log 2)) * √(log k)) ≤ L_r(k)`. -/
theorem chromaticDiamRamsey_lower_bound_explicit {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (2 : ℝ) ^ ((1 / Real.sqrt (3 * Real.log 2)) * Real.sqrt (Real.log k)) ≤
      (chromaticDiamRamsey r k : ℝ) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero, Real.rpow_zero]
    have h0 := chromaticDiamRamsey_ge_two_pow_of_le (k := 1) (t := 0) hr (by norm_num)
    exact_mod_cast h0
  · have hk2 : 2 ≤ k := by omega
    have hex : ∃ s : ℕ, k < 2 ^ (s * (s + 1) / 2) := by
      refine ⟨k + 1, ?_⟩
      have htri : k + 1 ≤ (k + 1) * (k + 2) / 2 := by
        refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_
        nlinarith
      exact (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_pow_self (by decide : 1 < 2))).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) htri)
    let s := Nat.find hex
    have hs_spec : k < 2 ^ (s * (s + 1) / 2) := Nat.find_spec hex
    have hs_ge2 : 2 ≤ s := by
      by_contra hlt
      rcases (show s = 0 ∨ s = 1 by omega) with hs0 | hs1
      · simp [hs0] at hs_spec; omega
      · simp [hs1] at hs_spec; omega
    let t := s - 1
    have ht_pos : 1 ≤ t := by omega
    have hts : t + 1 = s := by omega
    have hle : 2 ^ (t * (t + 1) / 2) ≤ k := by
      by_contra hgt
      exact Nat.find_min hex (by omega : t < s) (not_le.mp hgt)
    have hlt_pow : k < 2 ^ ((t + 1) * (t + 2) / 2) := by
      rwa [← hts] at hs_spec
    have htri_le : (t + 1) * (t + 2) / 2 ≤ 3 * t ^ 2 := by
      refine Nat.div_le_of_le_mul ?_
      nlinarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_le : Real.log (k : ℝ) ≤ (3 * Real.log 2) * (t : ℝ) ^ 2 := by
      have hk_real_lt : (k : ℝ) < (2 : ℝ) ^ (((t + 1) * (t + 2) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hlt_pow
      have hlog_lt := Real.log_lt_log hk_pos hk_real_lt
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_lt
      have htri_real : (((t + 1) * (t + 2) / 2 : ℕ) : ℝ) ≤ 3 * (t : ℝ) ^ 2 := by
        exact_mod_cast htri_le
      have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.log (k : ℝ)
        _ ≤ (((t + 1) * (t + 2) / 2 : ℕ) : ℝ) * Real.log 2 := hlog_lt.le
        _ ≤ 3 * (t : ℝ) ^ 2 * Real.log 2 := by gcongr
        _ = (3 * Real.log 2) * (t : ℝ) ^ 2 := by ring
    have h3log2_pos : 0 < 3 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    have hsqrt_le : Real.sqrt (Real.log k) ≤ Real.sqrt (3 * Real.log 2) * (t : ℝ) := by
      calc Real.sqrt (Real.log k)
        _ ≤ Real.sqrt ((3 * Real.log 2) * (t : ℝ) ^ 2) := Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt (3 * Real.log 2) * Real.sqrt ((t : ℝ) ^ 2) :=
          Real.sqrt_mul h3log2_pos.le _
        _ = Real.sqrt (3 * Real.log 2) * (t : ℝ) := by
          rw [Real.sqrt_sq (Nat.cast_nonneg t)]
    have hexp_le : (1 / Real.sqrt (3 * Real.log 2)) * Real.sqrt (Real.log k) ≤ (t : ℝ) := by
      rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr h3log2_pos)]
      exact hsqrt_le
    calc (2 : ℝ) ^ ((1 / Real.sqrt (3 * Real.log 2)) * Real.sqrt (Real.log k))
      _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 ^ t : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ ≤ (chromaticDiamRamsey r k : ℝ) :=
        by exact_mod_cast chromaticDiamRamsey_ge_two_pow_of_le hr hle

/-- Lower bound (`thm:lb`): there exists an absolute constant `c > 0` such that
`2 ^ (c * √(log k)) ≤ L_r(k)` for all integers `r ≥ 2` and `k ≥ 1`, and in particular
`2 ^ (c * √(log k)) = O(L_r(k))` as `k → ∞` for each fixed `r ≥ 2`. -/
theorem chromaticDiamRamsey_lower_bound_omega :
    ∃ c : ℝ, 0 < c ∧
      (∀ r : ℕ, 2 ≤ r → ∀ k : ℕ, 1 ≤ k →
        (2 : ℝ) ^ (c * Real.sqrt (Real.log k)) ≤ (chromaticDiamRamsey r k : ℝ)) ∧
      (∀ r : ℕ, 2 ≤ r →
        (fun k : ℕ ↦ (2 : ℝ) ^ (c * Real.sqrt (Real.log k))) =O[Filter.atTop]
          fun k : ℕ ↦ (chromaticDiamRamsey r k : ℝ)) := by
  have h3log2_pos : 0 < 3 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨1 / Real.sqrt (3 * Real.log 2), by positivity,
    fun r hr k hk ↦ chromaticDiamRamsey_lower_bound_explicit hr hk, fun r hr ↦ ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have h1 : ‖(2 : ℝ) ^ ((1 / Real.sqrt (3 * Real.log 2)) * Real.sqrt (Real.log k))‖ =
      (2 : ℝ) ^ ((1 / Real.sqrt (3 * Real.log 2)) * Real.sqrt (Real.log k)) :=
    Real.norm_of_nonneg (by positivity)
  have h2 : ‖(chromaticDiamRamsey r k : ℝ)‖ = (chromaticDiamRamsey r k : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  rw [h1, h2, one_mul]
  exact chromaticDiamRamsey_lower_bound_explicit hr hk

end LowerBounds

end Papers.arxiv_2609_17773
