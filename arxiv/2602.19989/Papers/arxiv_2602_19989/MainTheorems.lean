module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Papers.arxiv_2602_19989.OneShotControl
public import Papers.arxiv_2602_19989.Structure
public import Papers.arxiv_2602_19989.ZeroBlockOrdering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Sequenceability and Weak Sequenceability Bounds in $\mathbb{Z}_k$

Establishes the main quantitative theorems of Costa and Della Fiore (`arXiv:2602.19989v1`,
Sections 1, 2.4, and 3) by combining the structural decompositions (`Structure`), zero-block
ordering (`ZeroBlockOrdering`), and one-shot Lovász Local Lemma / union-bound control
(`OneShotControl`):

1. **Theorem 1.4 (`thm_main2`)**: there exists an absolute constant `c > 0`
   such that for every `k, t : ℕ` and every `A : Finset (ZMod k)` with `0 ∉ A` and
   `t ≤ exp (c * (log k.minFac) ^ (1 / 4))`, `A` is `t`-weak sequenceable under the
   proper-prefix convention (`Finset.IsWeakSequenceable`).
2. **Theorem 1.3 (`thm_mainClassic`)**: there exists an absolute constant
   `c > 0` such that for every `k : ℕ` and every `A : Finset (ZMod k)` with `0 ∉ A` and
   `#A ≤ exp (c * (log k.minFac) ^ (1 / 3))`, `A` is sequenceable (`Finset.IsSequenceable`).
3. **Theorem 1.2 (`thm_mainBK`) and Conjecture 1.1 partial bound
   (`partial_grahamConjecture_of_le_exp_cbrt`)**: deduces the Bedert–Kravitz
   `exp (c * (log p) ^ (1 / 4))` theorem for sufficiently large primes `p` and the partial
   `exp (c * (log p) ^ (1 / 3))` bound toward Graham's rearrangement conjecture in `ZMod p`.
4. **Concrete non-vacuity sanity check (`mainTheorems_nonempty_witnesses`)**: verifies
   non-degenerate small witnesses in `ZMod 7`.

## Main declarations

* `Papers.arxiv_2602_19989.thm_main2`: `t`-weak sequenceability for
  `t ≤ exp (c * (log p) ^ (1 / 4))`.
* `Papers.arxiv_2602_19989.thm_mainClassic`: full sequenceability for
  `#A ≤ exp (c * (log p) ^ (1 / 3))`.
* `Papers.arxiv_2602_19989.thm_mainBK`: Bedert–Kravitz prime-modulus corollary for every `c > 0`.
* `Papers.arxiv_2602_19989.partial_grahamConjecture_of_le_exp_cbrt`: partial bound for Graham's
  conjecture in `ZMod p`.
* `Papers.arxiv_2602_19989.mainTheorems_nonempty_witnesses`: concrete non-vacuity check in
  `ZMod 7`.

## Source correspondence

* Section 1, Section 2.4, and Section 3 of `new.tex`
  (`arXiv:2602.19989v1`).

## Formalization Notes

* Uses the proper-prefix convention `Finset.IsWeakSequenceable` in `thm_main2` (see item 1 of
  `Papers.arxiv_2602_19989.Errata`, where `literal_strict_weak_main_theorem_counterexample`
  refutes the literal strict version of `\label{thm:main2}`).
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Analytic Parameter and Dilation Utilities -/

private lemma units_smul_finset_eq_image {k : ℕ} (u : (ZMod k)ˣ) (A : Finset (ZMod k)) :
    u • A = A.image (fun x ↦ (u : ZMod k) * x) := by
  ext y
  simp only [Finset.mem_smul_finset, Finset.mem_image, Units.smul_def, smul_eq_mul]

private lemma zero_not_mem_units_smul {k : ℕ} (u : (ZMod k)ˣ) {A : Finset (ZMod k)}
    (hA0 : (0 : ZMod k) ∉ A) : (0 : ZMod k) ∉ u • A := by
  rw [Finset.mem_smul_finset]
  rintro ⟨x, hx, hx0⟩
  have hx' : x = 0 := by
    calc
      x = ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * (((u : (ZMod k)ˣ) : ZMod k) * x) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * 0 := by simpa [Units.smul_def, smul_eq_mul] using hx0
      _ = 0 := mul_zero _
  exact hA0 (hx' ▸ hx)

private lemma exists_p0_of_sqrt_log_ge {c₁ B : ℝ} (hc₁ : 0 < c₁) :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧ ∀ {p : ℕ}, p₀ ≤ p → B ≤ c₁ * (Real.log (p : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp ((B / c₁) ^ 2))
  refine ⟨max 3 N₀, le_max_left 3 N₀, fun {p} hp ↦ ?_⟩
  have hlog : (B / c₁) ^ 2 ≤ Real.log (p : ℝ) := by
    rw [← Real.log_exp ((B / c₁) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _)
      (hN₀.trans (by exact_mod_cast le_trans (le_max_right 3 N₀) hp))
  have hsqrt : B / c₁ ≤ (Real.log (p : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hlog
  calc
    B = c₁ * (B / c₁) := by field_simp
    _ ≤ c₁ * (Real.log (p : ℝ)) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hsqrt hc₁.le

private lemma floor_quarter_rpow_le {R : ℝ} {m : ℕ} (hR0 : 0 ≤ R) (hRm : R / 2 ≤ (m : ℝ)) :
    ((Nat.floor ((1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ)) : ℕ) : ℝ) ≤
      (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
  have hR_le : R ≤ 4 * (m : ℝ) := by linarith
  have hrpow_le : R ^ (1 / 2 : ℝ) ≤ (4 * (m : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hR0 hR_le (by norm_num)
  have h4_rpow : (4 * (m : ℝ)) ^ (1 / 2 : ℝ) = 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hfl : ((Nat.floor ((1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ)) : ℕ) : ℝ) ≤
      (1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ) :=
    Nat.floor_le (by positivity)
  linarith

private lemma two_le_floor_quarter_rpow {R : ℝ} (hR : 64000000 ≤ R) :
    2 ≤ Nat.floor ((1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ)) := by
  refine Nat.le_floor ?_
  have h1 : (64000000 : ℝ) ^ (1 / 2 : ℝ) = 8000 := by
    rw [show (64000000 : ℝ) = (8000 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (8000 : ℝ) ≤ R ^ (1 / 2 : ℝ) :=
    h1 ▸ Real.rpow_le_rpow (by norm_num) hR (by norm_num)
  linarith

private lemma rpow_le_thirty_mul_floor {R : ℝ} (hR : 64000000 ≤ R) :
    (1 / 240000 : ℝ) * R ^ (1 / 2 : ℝ) ≤
      (1 / 30 : ℝ) * ((Nat.floor ((1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ)) : ℕ) : ℝ) := by
  set K := Nat.floor ((1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ))
  have hK2 : 2 ≤ K := two_le_floor_quarter_rpow hR
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hlt : (1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ) < (K : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hle : (1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ) ≤ 2 * (K : ℝ) := by linarith
  linarith

private lemma exp_mul_log_minFac_rpow_lt_two {k p_bar : ℕ} {c r : ℝ} (hp : 3 ≤ p_bar)
    (hr : 0 < r) (hc : c ≤ Real.log (3 / 2 : ℝ) / (Real.log (p_bar : ℝ)) ^ r)
    (hk_lt : k.minFac < p_bar) :
    Real.exp (c * (Real.log (k.minFac : ℝ)) ^ r) < 2 := by
  by_cases hk1 : k = 1
  · subst hk1
    simp [Nat.minFac_one, Real.zero_rpow hr.ne']
  · have hmf_prime : Nat.Prime k.minFac := Nat.minFac_prime hk1
    have hmf2 : 2 ≤ k.minFac := hmf_prime.two_le
    have hlog_mf_pos : 0 < Real.log (k.minFac : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k.minFac))
    have hlog_pb_pos : 0 < Real.log (p_bar : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p_bar))
    have hlog_le : Real.log (k.minFac : ℝ) ≤ Real.log (p_bar : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k.minFac)) (by exact_mod_cast hk_lt.le)
    have hrpow_le : (Real.log (k.minFac : ℝ)) ^ r ≤ (Real.log (p_bar : ℝ)) ^ r :=
      Real.rpow_le_rpow hlog_mf_pos.le hlog_le hr.le
    have hrpow_pb_pos : 0 < (Real.log (p_bar : ℝ)) ^ r := Real.rpow_pos_of_pos hlog_pb_pos r
    have hmul : c * (Real.log (k.minFac : ℝ)) ^ r ≤ Real.log (3 / 2 : ℝ) := by
      calc
        c * (Real.log (k.minFac : ℝ)) ^ r
          ≤ (Real.log (3 / 2 : ℝ) / (Real.log (p_bar : ℝ)) ^ r) *
              (Real.log (p_bar : ℝ)) ^ r := mul_le_mul hc hrpow_le (by positivity) (by positivity)
        _ = Real.log (3 / 2 : ℝ) := div_mul_cancel₀ _ hrpow_pb_pos.ne'
    calc
      Real.exp (c * (Real.log (k.minFac : ℝ)) ^ r)
        ≤ Real.exp (Real.log (3 / 2 : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = 3 / 2 := Real.exp_log (by norm_num)
      _ < 2 := by norm_num

private lemma two_le_of_p_bar_le_minFac {k p_bar : ℕ} (hp : 3 ≤ p_bar) (hmin : p_bar ≤ k.minFac) :
    2 ≤ k := by
  by_contra hk2
  interval_cases k
  · simp [Nat.minFac_zero] at hmin; omega
  · simp [Nat.minFac_one] at hmin; omega

/-! ### 2. Weak Sequenceability Bound (`thm:main2`) -/

/-- **Theorem 1.4**: there exists an absolute constant `c > 0` such that
for all `k, t : ℕ` and every `A ⊆ ZMod k \ {0}` with `t ≤ exp (c * (log k.minFac) ^ (1 / 4))`,
`A` admits a `t`-weak sequencing (`A.IsWeakSequenceable t`). -/
theorem thm_main2 :
    ∃ c : ℝ, 0 < c ∧ ∀ {k t : ℕ} (A : Finset (ZMod k)), (0 : ZMod k) ∉ A →
      (t : ℝ) ≤ Real.exp (c * (Real.log (k.minFac : ℝ)) ^ (1 / 4 : ℝ)) →
      A.IsWeakSequenceable t := by
  obtain ⟨c₁, hc₁_pos, p₀, hp₀, hstruct⟩ := exists_structureDecomposition_sqrt_log
  obtain ⟨p₁, hp₁3, hp₁_spec⟩ := exists_p0_of_sqrt_log_ge hc₁_pos
  let p_bar : ℕ := max p₀ p₁
  have hp_bar3 : 3 ≤ p_bar := le_trans hp₁3 (le_max_right p₀ p₁)
  have hlog_pb_pos : 0 < Real.log (p_bar : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p_bar))
  let c_big : ℝ := (1 / 240000 : ℝ) * c₁ ^ (1 / 2 : ℝ)
  have hc_big_pos : 0 < c_big := by positivity
  let c_small : ℝ := Real.log (3 / 2 : ℝ) / (Real.log (p_bar : ℝ)) ^ (1 / 4 : ℝ)
  have hc_small_pos : 0 < c_small :=
    div_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos hlog_pb_pos _)
  let c : ℝ := min c_big c_small
  have hc_pos : 0 < c := lt_min hc_big_pos hc_small_pos
  refine ⟨c, hc_pos, fun {k t} A hA0 ht_exp ↦ ?_⟩
  by_cases hlt : k.minFac < p_bar
  · have hexp_lt : Real.exp (c * (Real.log (k.minFac : ℝ)) ^ (1 / 4 : ℝ)) < 2 :=
      exp_mul_log_minFac_rpow_lt_two hp_bar3 (by norm_num) (min_le_right _ _) hlt
    have ht_lt : (t : ℝ) < 2 := ht_exp.trans_lt hexp_lt
    have ht_le : t ≤ 1 := by
      by_contra ht2
      have h2t : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 ≤ t)
      linarith
    exact Finset.isWeakSequenceable_of_le_one hA0 ht_le
  · have hge : p_bar ≤ k.minFac := le_of_not_gt hlt
    have hk2 : 2 ≤ k := two_le_of_p_bar_le_minFac hp_bar3 hge
    by_cases hAne : A.Nonempty
    · have hp₀_k : p₀ ≤ k.minFac := (le_max_left p₀ p₁).trans hge
      have hp₁_k : p₁ ≤ k.minFac := (le_max_right p₀ p₁).trans hge
      obtain ⟨u, P, N, s, D, hPN_disj, hPD, hD_pair, hunion, hP, hN, hδ_abs, hs_spec, _⟩ :=
        hstruct hk2 hp₀_k A hAne hA0
      have hunion_smul : P ∪ N ∪ Finset.univ.biUnion D = u • A := by
        rw [hunion, units_smul_finset_eq_image]
      refine (ZMod.isWeakSequenceable_units_smul_iff t u A).mp ?_
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · have hPN_eq : P ∪ N = u • A := by simpa using hunion_smul
        rw [← hPN_eq]
        obtain ⟨a, ha_ord, ha_ps⟩ := ordering_P_N_zero hk2 P N hP hN
        exact ⟨a, ha_ord, isWeakPartialSumSequencing_of_isPartialSumSequencing t ha_ps⟩
      · obtain ⟨_, hD_prop, hD_eq, hδ_ne0, hδ_not_P, hδ_not_N, hδ_sum_P, hδ_sum_N,
            hD_aug⟩ := hs_spec hs_pos
        let R : ℝ := c₁ * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ)
        have hR64 : 64000000 ≤ R := hp₁_spec hp₁_k
        have hR0 : 0 ≤ R := by linarith
        let m : ℕ := #(D ⟨0, hs_pos⟩)
        have hD_card : ∀ ℓ : Fin s, #(D ℓ) = m := fun ℓ ↦ hD_eq ℓ ⟨0, hs_pos⟩
        have hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set (ZMod k)) :=
          fun ℓ ↦ (hD_prop ℓ).1
        have h4m : 4 ∣ m := (hD_prop ⟨0, hs_pos⟩).2.1
        obtain ⟨q, hq⟩ := h4m
        have hRm : R / 2 ≤ (m : ℝ) := (hD_prop ⟨0, hs_pos⟩).2.2.1
        let K : ℕ := Nat.floor ((1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ))
        have hK2 : 2 ≤ K := two_le_floor_quarter_rpow hR64
        have hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) :=
          floor_quarter_rpow_le hR0 hRm
        have hlog_nn : 0 ≤ Real.log (k.minFac : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.minFac))
        have hc_exp : c * (Real.log (k.minFac : ℝ)) ^ (1 / 4 : ℝ) ≤
            (1 / 30 : ℝ) * (K : ℝ) := by
          have hR_rpow : R ^ (1 / 2 : ℝ) =
              c₁ ^ (1 / 2 : ℝ) * (Real.log (k.minFac : ℝ)) ^ (1 / 4 : ℝ) := by
            dsimp [R]
            rw [Real.mul_rpow hc₁_pos.le (Real.rpow_nonneg hlog_nn _), ← Real.rpow_mul hlog_nn]
            norm_num
          have h1 : c * (Real.log (k.minFac : ℝ)) ^ (1 / 4 : ℝ) ≤
              c_big * (Real.log (k.minFac : ℝ)) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hlog_nn _)
          have h2 : c_big * (Real.log (k.minFac : ℝ)) ^ (1 / 4 : ℝ) =
              (1 / 240000 : ℝ) * R ^ (1 / 2 : ℝ) := by
            dsimp [c_big]
            rw [hR_rpow]
            ring
          exact h1.trans (h2.symm ▸ rpow_le_thirty_mul_floor hR64)
        have ht_K : (t : ℝ) ≤ Real.exp ((1 / 30 : ℝ) * (K : ℝ)) :=
          ht_exp.trans (Real.exp_le_exp.mpr hc_exp)
        exact oneShot_exists_weakSequencing hk2 hq hs_pos hK2 hK_sqrt ht_K hPN_disj hPD
          hD_pair hunion_smul hP hN hD_card hD_diss hδ_abs hδ_ne0 hδ_not_P hδ_not_N
          hδ_sum_P hδ_sum_N (fun _ ↦ hD_aug hs_pos)
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      obtain ⟨a, ha_ord, ha_ps⟩ :=
        Finset.isSequenceable_of_card_le_one (by simp : #(∅ : Finset (ZMod k)) ≤ 1)
      exact ⟨a, ha_ord, isWeakPartialSumSequencing_of_isPartialSumSequencing t ha_ps⟩

/-! ### 3. Improved Classical Bound (`thm:mainClassic`) and Corollaries -/

/-- **Theorem 1.3**: there exists an absolute constant `c > 0` such
that for every `k : ℕ` and every `A ⊆ ZMod k \ {0}` with `#A ≤ exp (c * (log k.minFac) ^ (1 / 3))`,
`A` is partial-sum sequenceable (`A.IsSequenceable`). -/
theorem thm_mainClassic :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ} (A : Finset (ZMod k)), (0 : ZMod k) ∉ A →
      (#A : ℝ) ≤ Real.exp (c * (Real.log (k.minFac : ℝ)) ^ (1 / 3 : ℝ)) →
      A.IsSequenceable := by
  obtain ⟨c₁, hc₁_pos, p₀, hp₀, hstruct⟩ := exists_structureDecomposition_max
  obtain ⟨p₁, hp₁3, hp₁_spec⟩ := exists_p0_of_sqrt_log_ge hc₁_pos
  let p_bar : ℕ := max p₀ p₁
  have hp_bar3 : 3 ≤ p_bar := le_trans hp₁3 (le_max_right p₀ p₁)
  have hlog_pb_pos : 0 < Real.log (p_bar : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p_bar))
  let c_big : ℝ := min 1 (c₁ / 240000 ^ 2)
  have hc_big_pos : 0 < c_big := lt_min one_pos (div_pos hc₁_pos (by norm_num))
  let c_small : ℝ := Real.log (3 / 2 : ℝ) / (Real.log (p_bar : ℝ)) ^ (1 / 3 : ℝ)
  have hc_small_pos : 0 < c_small :=
    div_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos hlog_pb_pos _)
  let c : ℝ := min c_big c_small
  have hc_pos : 0 < c := lt_min hc_big_pos hc_small_pos
  refine ⟨c, hc_pos, fun {k} A hA0 hA_exp ↦ ?_⟩
  by_cases hlt : k.minFac < p_bar
  · have hexp_lt : Real.exp (c * (Real.log (k.minFac : ℝ)) ^ (1 / 3 : ℝ)) < 2 :=
      exp_mul_log_minFac_rpow_lt_two hp_bar3 (by norm_num) (min_le_right _ _) hlt
    have hcard_lt : (#A : ℝ) < 2 := hA_exp.trans_lt hexp_lt
    exact Finset.isSequenceable_of_card_le_one (by
      by_contra hcard2
      have h2A : (2 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : 2 ≤ #A)
      linarith)
  · have hge : p_bar ≤ k.minFac := le_of_not_gt hlt
    have hk2 : 2 ≤ k := two_le_of_p_bar_le_minFac hp_bar3 hge
    rcases Nat.lt_or_ge (#A) 2 with hA1 | hA2
    · exact Finset.isSequenceable_of_card_le_one (by omega)
    · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hp₀_k : p₀ ≤ k.minFac := (le_max_left p₀ p₁).trans hge
      have hp₁_k : p₁ ≤ k.minFac := (le_max_right p₀ p₁).trans hge
      obtain ⟨u, P, N, s, D, hPN_disj, hPD, hD_pair, hunion, hP, hN, hδ_abs, hs_spec, _⟩ :=
        hstruct hk2 hp₀_k A hAne hA0
      have hunion_smul : P ∪ N ∪ Finset.univ.biUnion D = u • A := by
        rw [hunion, units_smul_finset_eq_image]
      refine (ZMod.isSequenceable_units_smul_iff u A).mp ?_
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · have hPN_eq : P ∪ N = u • A := by simpa using hunion_smul
        rw [← hPN_eq]
        exact ordering_P_N_zero hk2 P N hP hN
      · obtain ⟨_, hD_prop, hD_eq, hδ_ne0, hδ_not_P, hδ_not_N, hδ_sum_P, hδ_sum_N,
            hD_aug⟩ := hs_spec hs_pos
        let L : ℝ := Real.log (k.minFac : ℝ)
        let R : ℝ := c₁ * max (L ^ (1 / 2 : ℝ)) (L / Real.log (#A : ℝ))
        have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < k.minFac))
        have hR64 : 64000000 ≤ R :=
          (hp₁_spec hp₁_k).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc₁_pos.le)
        have hR0 : 0 ≤ R := by linarith
        let m : ℕ := #(D ⟨0, hs_pos⟩)
        have hD_card : ∀ ℓ : Fin s, #(D ℓ) = m := fun ℓ ↦ hD_eq ℓ ⟨0, hs_pos⟩
        have hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set (ZMod k)) :=
          fun ℓ ↦ (hD_prop ℓ).1
        have h4m : 4 ∣ m := (hD_prop ⟨0, hs_pos⟩).2.1
        obtain ⟨q, hq⟩ := h4m
        have hRm : R / 2 ≤ (m : ℝ) := (hD_prop ⟨0, hs_pos⟩).2.2.1
        let K : ℕ := Nat.floor ((1 / 4000 : ℝ) * R ^ (1 / 2 : ℝ))
        have hK2 : 2 ≤ K := two_le_floor_quarter_rpow hR64
        have hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) :=
          floor_quarter_rpow_le hR0 hRm
        have hlogA_pos : 0 < Real.log (#A : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < #A))
        have hlogA_le : Real.log (#A : ℝ) ≤ c * L ^ (1 / 3 : ℝ) := by
          rw [← Real.log_exp (c * L ^ (1 / 3 : ℝ))]
          exact Real.log_le_log (by exact_mod_cast hAne.card_pos) hA_exp
        have hdiv_ge : (c₁ / c) * L ^ (2 / 3 : ℝ) ≤ R := by
          have hL_split : L = L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hL_pos]
            norm_num
          have hquot : L ^ (2 / 3 : ℝ) / c ≤ L / Real.log (#A : ℝ) := by
            rw [div_le_div_iff₀ hc_pos hlogA_pos]
            calc
              L ^ (2 / 3 : ℝ) * Real.log (#A : ℝ)
                ≤ L ^ (2 / 3 : ℝ) * (c * L ^ (1 / 3 : ℝ)) := by gcongr
              _ = L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) * c := by ring
              _ = L * c := by rw [← hL_split]
          calc
            (c₁ / c) * L ^ (2 / 3 : ℝ) = c₁ * (L ^ (2 / 3 : ℝ) / c) := by ring
            _ ≤ c₁ * (L / Real.log (#A : ℝ)) := mul_le_mul_of_nonneg_left hquot hc₁_pos.le
            _ ≤ R := mul_le_mul_of_nonneg_left (le_max_right _ _) hc₁_pos.le
        have hc_le_1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
        have hc_le_c1 : c ≤ c₁ / 240000 ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hcoeff : 240000 * c ≤ (c₁ / c) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          refine Real.le_sqrt_of_sq_le ?_
          rw [le_div_iff₀ hc_pos]
          calc
            (240000 * c) ^ 2 * c = 240000 ^ 2 * (c * c * c) := by ring
            _ ≤ 240000 ^ 2 * (c * 1 * 1) := by gcongr
            _ = c * 240000 ^ 2 := by ring
            _ ≤ c₁ := (le_div_iff₀ (by norm_num : (0 : ℝ) < 240000 ^ 2)).mp hc_le_c1
        have hc_exp : c * L ^ (1 / 3 : ℝ) ≤ (1 / 30 : ℝ) * (K : ℝ) := by
          have h1 : c * L ^ (1 / 3 : ℝ) ≤ (1 / 240000 : ℝ) * R ^ (1 / 2 : ℝ) := by
            have hstep : 240000 * c * L ^ (1 / 3 : ℝ) ≤ R ^ (1 / 2 : ℝ) := by
              calc
                240000 * c * L ^ (1 / 3 : ℝ)
                  = (240000 * c) * (L ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
                      rw [← Real.rpow_mul hL_pos.le]
                      norm_num
                _ ≤ (c₁ / c) ^ (1 / 2 : ℝ) * (L ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
                _ = ((c₁ / c) * L ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
                      rw [← Real.mul_rpow (by positivity) (by positivity)]
                _ ≤ R ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hdiv_ge (by norm_num)
            linarith
          exact h1.trans (rpow_le_thirty_mul_floor hR64)
        have hA'_card : #(u • A) = #A := by
          rw [units_smul_finset_eq_image, Finset.card_image_of_injective _
            (fun x₁ x₂ (h : (u : ZMod k) * x₁ = (u : ZMod k) * x₂) ↦ by
              simpa [← mul_assoc] using congrArg (((u⁻¹ : (ZMod k)ˣ) : ZMod k) * ·) h)]
        have hA'_exp : (#(u • A) : ℝ) ≤ Real.exp ((1 / 30 : ℝ) * (K : ℝ)) := by
          rw [hA'_card]
          exact hA_exp.trans (Real.exp_le_exp.mpr hc_exp)
        exact oneShot_exists_sequencing hk2 hq hs_pos hK2 hK_sqrt hA'_exp hPN_disj hPD
          hD_pair hunion_smul hP hN hD_card hD_diss hδ_abs hδ_ne0 hδ_not_P hδ_not_N
          hδ_sum_P hδ_sum_N (fun _ ↦ hD_aug hs_pos)

/-- **Theorem 1.2**: Bedert–Kravitz prime-modulus sequenceability bound
for every constant `c > 0` and all sufficiently large primes `p`, deduced from `thm_mainClassic`. -/
theorem thm_mainBK :
    ∀ c : ℝ, 0 < c → ∃ p₀ : ℕ, ∀ {p : ℕ}, Nat.Prime p → p₀ ≤ p →
      ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
        (#A : ℝ) ≤ Real.exp (c * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ)) →
        A.IsSequenceable := by
  intro c hc
  obtain ⟨c₀, hc₀_pos, hclassic⟩ := thm_mainClassic
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp ((c / c₀) ^ 12))
  refine ⟨max 2 N₀, fun {p} hp hp_ge A hA0 hA_exp ↦ ?_⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlog_ge : (c / c₀) ^ 12 ≤ Real.log (p : ℝ) := by
    rw [← Real.log_exp ((c / c₀) ^ 12)]
    exact Real.log_le_log (Real.exp_pos _)
      (hN₀.trans (by exact_mod_cast (le_max_right 2 N₀).trans hp_ge))
  have hratio_le : c / c₀ ≤ (Real.log (p : ℝ)) ^ (1 / 12 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rwa [← Real.rpow_natCast (c / c₀) 12, ← Real.rpow_mul (by positivity),
      show ((12 : ℕ) : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have hc_exp : c * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ) ≤
      c₀ * (Real.log (p : ℝ)) ^ (1 / 3 : ℝ) := by
    calc
      c * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ)
        = c₀ * (c / c₀) * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ) := by field_simp
      _ ≤ c₀ * (Real.log (p : ℝ)) ^ (1 / 12 : ℝ) * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ) := by
          gcongr
      _ = c₀ * (Real.log (p : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hlog_pos]
          norm_num
  have hA_classic : (#A : ℝ) ≤ Real.exp (c₀ * (Real.log (p.minFac : ℝ)) ^ (1 / 3 : ℝ)) := by
    rw [hp.minFac_eq]
    exact hA_exp.trans (Real.exp_le_exp.mpr hc_exp)
  exact hclassic A hA0 hA_classic

/-- **Partial bound toward Graham's rearrangement conjecture**: there exists
an absolute constant `c > 0` such that for every prime `p` and every `A ⊆ ZMod p \ {0}` with
`#A ≤ exp (c * (log p) ^ (1 / 3))`, `A` admits a valid ordering with distinct partial sums. -/
theorem partial_grahamConjecture_of_le_exp_cbrt :
    ∃ c : ℝ, 0 < c ∧ ∀ {p : ℕ}, Nat.Prime p →
      ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A →
        (#A : ℝ) ≤ Real.exp (c * (Real.log (p : ℝ)) ^ (1 / 3 : ℝ)) →
        A.HasDistinctPartialSumOrdering := by
  obtain ⟨c, hc, hclassic⟩ := thm_mainClassic
  refine ⟨c, hc, fun {p} hp A hA0 hA_exp ↦ ?_⟩
  have hA_min : (#A : ℝ) ≤ Real.exp (c * (Real.log (p.minFac : ℝ)) ^ (1 / 3 : ℝ)) := by
    rwa [hp.minFac_eq]
  exact (hclassic A hA0 hA_min).hasDistinctPartialSumOrdering

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- **Non-vacuity sanity check**: verifies sequenceability, weak sequenceability, and valid partial
sums on concrete non-degenerate subsets of `ZMod 7`, including `{1, 2, 4}` whose total sum vanishes
(`1 + 2 + 4 = 0` in `ZMod 7`). -/
theorem mainTheorems_nonempty_witnesses :
    ({1, 2} : Finset (ZMod 7)).IsSequenceable ∧
    ({1, 2, 4} : Finset (ZMod 7)).IsSequenceable ∧
    ({1, 2, 4} : Finset (ZMod 7)).IsWeakSequenceable 2 ∧
    ({1, 2, 4} : Finset (ZMod 7)).HasDistinctPartialSumOrdering := by
  have h12 : ({1, 2} : Finset (ZMod 7)).IsSequenceable := by
    refine ⟨![1, 2], ⟨fun i j h ↦ ?_, fun i ↦ ?_⟩, fun i j h ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> revert h <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> fin_cases j <;> revert h <;> decide
    · fin_cases i <;> revert hi <;> decide
  have h124 : ({1, 2, 4} : Finset (ZMod 7)).IsSequenceable := by
    refine ⟨![1, 2, 4], ⟨fun i j h ↦ ?_, fun i ↦ ?_⟩, fun i j h ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> revert h <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> fin_cases j <;> revert h <;> decide
    · fin_cases i <;> revert hi <;> decide
  have ⟨a, ha_ord, ha_ps⟩ := h124
  exact ⟨h12, h124, ⟨a, ha_ord, isWeakPartialSumSequencing_of_isPartialSumSequencing 2 ha_ps⟩,
    h124.hasDistinctPartialSumOrdering⟩

end Papers.arxiv_2602_19989
