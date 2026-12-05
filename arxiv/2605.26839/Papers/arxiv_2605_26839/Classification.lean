module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maiken Gravgaard, Simon Kristensen,
   Jaroslav Hančl, "Lower bounds for the Hausdorff dimension of expressible sets",
   arXiv:2605.26839, https://arxiv.org/abs/2605.26839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.MahlerClassification
public import Papers.arxiv_2605_26839.Defs

import Papers.arxiv_2605_26839.GrowthBounds
import Papers.arxiv_2605_26839.KoksmaDimension

/-!
# Transcendence Classification Consequences for Expressible Sets

Applications of the doubly exponential Hausdorff dimension lower bound
(`ExpressibleSet.dimH_expressibleSet_Icc_two_pow_pow_ge`) and the zero Hausdorff dimension of Koksma
$U^*$-numbers (`ExpressibleSet.dimH_setOf_isKoksmaUNumber`) to full expressible sets
$\mathcal{K}(A)$ of positive integer sequences $A = (a_n)_{n = 1}^\infty$.

Whenever $a_n \in \mathbb{Z}_{\ge 1}$ satisfies $\limsup_{n \to \infty} a_n^{1 / t^n} < \infty$ for
some positive integer $t \ge 1$ (evaluated in $\mathbb{R}_{\ge 0}^\infty$ via `ENNReal.ofReal`), the
full expressible set $\mathcal{K}(A)$ has strictly positive Hausdorff dimension and therefore
contains real numbers that are neither Koksma $U^*$-numbers nor Liouville numbers. This establishes
the sharpness of Erdős's 1975 growth criterion for Liouville expressible sets.

## Main declarations

- `ExpressibleSet.pos_dimH_fullExpressibleSet_of_limsup_lt_top`: positive Hausdorff dimension of
  $\mathcal{K}(A)$ for any positive integer sequence $(a_n)_{n \ge 1}$ with
  $\limsup_{n \to \infty} a_n^{1 / t^n} < \infty$ ($t \ge 1$).
- `ExpressibleSet.exists_mem_fullExpressibleSet_not_isKoksmaUNumber`: $\mathcal{K}(A)$ contains real
  numbers that are not Koksma $U^*$-numbers (and `ℕ`-valued specialization
  `ExpressibleSet.exists_mem_fullExpressibleSet_natCast_not_isKoksmaUNumber`).
- `ExpressibleSet.exists_mem_fullExpressibleSet_not_liouville`: $\mathcal{K}(A)$ contains
  non-Liouville numbers (and `ℕ`-valued specialization
  `ExpressibleSet.exists_mem_fullExpressibleSet_natCast_not_liouville`).
- `ExpressibleSet.exists_mem_fullExpressibleSet_two_pow_three_pow_not_isKoksmaUNumber`: concrete
  non-degenerate doubly exponential witness $a_n = 2^{3^n}$ ($t = 3$).

## Source correspondence

- Section 1 (sharpness of Erdős's Liouville criterion):
  `ExpressibleSet.exists_mem_fullExpressibleSet_not_liouville`,
  `ExpressibleSet.exists_mem_fullExpressibleSet_natCast_not_liouville`.
- Section 3 (Corollary 5, `cor:classification`):
  `ExpressibleSet.pos_dimH_fullExpressibleSet_of_limsup_lt_top`,
  `ExpressibleSet.exists_mem_fullExpressibleSet_not_isKoksmaUNumber`,
  `ExpressibleSet.exists_mem_fullExpressibleSet_natCast_not_isKoksmaUNumber`,
  `ExpressibleSet.exists_mem_fullExpressibleSet_two_pow_three_pow_not_isKoksmaUNumber`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26839

namespace ExpressibleSet

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section Classification

/-- If $a : \mathbb{N} \to \mathbb{Z}$ satisfies $1 \le a_n$ for all $n \ge 1$ and
$\limsup_{n \to \infty} a_n^{1 / t^n} < \top$ in $\mathbb{R}_{\ge 0}^\infty$ for some integer
$t \ge 1$, then the full expressible set $\mathcal{K}((a_n)_{n = 1}^\infty)$ has strictly positive
Hausdorff dimension. -/
theorem pos_dimH_fullExpressibleSet_of_limsup_lt_top {a : ℕ → ℤ} {t : ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n) (ht : 1 ≤ t)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal ((a n : ℝ) ^ (1 / (t : ℝ) ^ n)))
      Filter.atTop < ⊤) :
    0 < dimH (fullExpressibleSet (fun n ↦ (a n : ℝ))) := by
  set L : ℝ≥0∞ := Filter.limsup
    (fun n : ℕ ↦ ENNReal.ofReal ((a n : ℝ) ^ (1 / (t : ℝ) ^ n))) Filter.atTop
  have hL_ne : L ≠ ⊤ := hlim.ne
  have hL1_ne : L + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hL_ne, ENNReal.one_ne_top⟩
  have hev := Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hL_ne one_ne_zero)
    (isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hev
  let B₀ : ℝ := (L + 1).toReal
  let S : Finset ℕ := insert 0 (Finset.Ico 1 (max n₁ 1))
  let initMax : ℝ := S.sup' (Finset.insert_nonempty 0 _) (fun k ↦ (a k : ℝ))
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (max B₀ initMax)
  let C : ℕ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  have htwo_pow_C : max B₀ initMax ≤ (2 : ℝ) ^ C := by
    have h1 : (C₀ : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_right 1 C₀
    have h2 : (C : ℝ) ≤ (2 : ℝ) ^ C := by exact_mod_cast C.lt_two_pow_self.le
    exact hC₀.le.trans (h1.trans h2)
  have hB₀_le : B₀ ≤ (2 : ℝ) ^ C := (le_max_left B₀ initMax).trans htwo_pow_C
  have hinit_le : initMax ≤ (2 : ℝ) ^ C := (le_max_right B₀ initMax).trans htwo_pow_C
  let N : ℕ := max 4 (C * t + 2)
  have hN4 : 4 ≤ N := le_max_left 4 (C * t + 2)
  have hN2 : 2 ≤ N := by omega
  have hN_ct : C * t + 1 ≤ N - 1 := by omega
  have ha_up : ∀ n, 1 ≤ n → (a n : ℝ) ≤ (2 : ℝ) ^ ((N - 1) ^ n) := fun n hn ↦ by
    rcases lt_or_ge n (max n₁ 1) with hlt | hge
    · have hmem : n ∈ S := Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hn, hlt⟩)
      have han_init : (a n : ℝ) ≤ initMax := Finset.le_sup' (fun k ↦ (a k : ℝ)) hmem
      have hC_le_pow : C ≤ (N - 1) ^ n := by
        have hC_le_N1 : C ≤ N - 1 := by
          calc
            C = C * 1 := (Nat.mul_one C).symm
            _ ≤ C * t := Nat.mul_le_mul_left C ht
            _ ≤ C * t + 1 := Nat.le_succ _
            _ ≤ N - 1 := hN_ct
        calc
          C ≤ N - 1 := hC_le_N1
          _ = (N - 1) ^ 1 := (pow_one _).symm
          _ ≤ (N - 1) ^ n := Nat.pow_le_pow_right (by omega) hn
      exact (han_init.trans hinit_le).trans (pow_le_pow_right₀ (by norm_num) hC_le_pow)
    · have hn_ge_n₁ : n₁ ≤ n := (le_max_left n₁ 1).trans hge
      have hlt_L1 := hn₁ n hn_ge_n₁
      have ha0 : (0 : ℝ) ≤ (a n : ℝ) := by
        have : (0 : ℤ) ≤ a n := by linarith [ha_pos n hn]
        exact_mod_cast this
      have hrpow_le_B₀ : (a n : ℝ) ^ (1 / (t : ℝ) ^ n) ≤ B₀ := by
        have hmono := ENNReal.toReal_mono hL1_ne hlt_L1.le
        rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ha0 _)] at hmono
      have ht_pos : (0 : ℝ) < (t : ℝ) ^ n := pow_pos (by exact_mod_cast ht) n
      have ha_le_B : (a n : ℝ) ≤ ((2 : ℝ) ^ C) ^ ((t : ℝ) ^ n) := by
        have heq : (a n : ℝ) = ((a n : ℝ) ^ (1 / (t : ℝ) ^ n)) ^ ((t : ℝ) ^ n) := by
          rw [← Real.rpow_mul ha0, one_div_mul_cancel ht_pos.ne', Real.rpow_one]
        rw [heq]
        exact Real.rpow_le_rpow (Real.rpow_nonneg ha0 _) (hrpow_le_B₀.trans hB₀_le) ht_pos.le
      have hCt_le : C * t ^ n ≤ (N - 1) ^ n := by
        have hC_pow : C ≤ C ^ n := by
          simpa only [pow_one] using Nat.pow_le_pow_right hC1 hn
        calc
          C * t ^ n ≤ C ^ n * t ^ n := Nat.mul_le_mul_right (t ^ n) hC_pow
          _ = (C * t) ^ n := (Nat.mul_pow C t n).symm
          _ ≤ (C * t + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ _) n
          _ ≤ (N - 1) ^ n := Nat.pow_le_pow_left hN_ct n
      calc
        (a n : ℝ) ≤ ((2 : ℝ) ^ C) ^ ((t : ℝ) ^ n) := ha_le_B
        _ = (2 : ℝ) ^ (C * t ^ n) := by
              rw [← Real.rpow_natCast (2 : ℝ) C, ← Real.rpow_mul (by norm_num),
                ← Nat.cast_pow, ← Nat.cast_mul, Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ ((N - 1) ^ n) := pow_le_pow_right₀ (by norm_num) hCt_le
  let f : ℕ → ℕ := fun n ↦ (a n).toNat
  have hf_eq : ∀ n, 1 ≤ n → (f n : ℝ) = (a n : ℝ) := fun n hn ↦ by
    have hnn : 0 ≤ a n := by linarith [ha_pos n hn]
    have hcast : ((f n : ℕ) : ℤ) = a n := Int.toNat_of_nonneg hnn
    exact_mod_cast hcast
  have hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n := fun n hn ↦ by
    have ha1 := ha_pos n hn
    have hcast : ((f n : ℕ) : ℤ) = a n := Int.toNat_of_nonneg (by omega)
    omega
  have hf_hi : ∀ n, 1 ≤ n → (f n : ℝ) ≤ (2 : ℝ) ^ ((N - 1) ^ n) := fun n hn ↦ by
    rw [hf_eq n hn]
    exact ha_up n hn
  have h1pow : ∀ n : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ ((N - 1) ^ n) := fun n ↦
    one_le_pow₀ (by norm_num)
  have hN_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  let D : ℕ → Set ℕ := fun n ↦ Set.Icc 1 ⌊(2 : ℝ) ^ ((1 / 2 : ℝ) * (N : ℝ) ^ n) * ((1 : ℕ) : ℝ)⌋₊
  have hdim := (dimH_expressibleSet_Icc_two_pow_pow_ge (N := N) (s := 1 / 2) (r := 1 / 2)
    (f := f) (g := fun _ ↦ 1) (h := fun _ ↦ 1)
    hN2 (by norm_num) le_rfl (by linarith)
    hf_lo hf_hi
    (fun _ _ ↦ by simp)
    (fun n _ ↦ by simpa using h1pow n)
    (fun n _ ↦ by simpa using h1pow n)
    (fun _ _ ↦ le_rfl)).2
  have hpos_bound : 0 < ENNReal.ofReal ((1 / 2 : ℝ) / (((N : ℝ) - 1) * ((N : ℝ) - 1 / 2))) :=
    ENNReal.ofReal_pos.mpr (div_pos (by norm_num) (mul_pos (by linarith) (by linarith)))
  have hcongr : expressibleSet (fun n ↦ (2 : ℝ) ^ (N ^ n) * (f n : ℝ)) D =
      expressibleSet (fun n ↦ ((2 ^ (N ^ n) : ℕ) : ℝ) * (a n : ℝ)) D := by
    refine expressibleSet_congr_one_le (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
    rw [hf_eq n hn, Nat.cast_pow, Nat.cast_ofNat]
  have hsub : expressibleSet (fun n ↦ ((2 ^ (N ^ n) : ℕ) : ℝ) * (a n : ℝ)) D ⊆
      fullExpressibleSet (fun n ↦ (a n : ℝ)) :=
    expressibleSet_mul_subset_fullExpressibleSet fun n _ ↦ Nat.one_le_two_pow
  rw [hcongr] at hdim
  exact hpos_bound.trans_le (hdim.trans (dimH_mono hsub))

/-- **Existence of non-$U^*$-numbers in full expressible sets**: if $a : \mathbb{N} \to \mathbb{Z}$
satisfies $1 \le a_n$ for all $n \ge 1$ and $\limsup_{n \to \infty} a_n^{1 / t^n} < \top$ in
$\mathbb{R}_{\ge 0}^\infty$ for some integer $t \ge 1$, then $\mathcal{K}((a_n)_{n = 1}^\infty)$
contains real numbers that are not Koksma $U^*$-numbers. -/
theorem exists_mem_fullExpressibleSet_not_isKoksmaUNumber {a : ℕ → ℤ} {t : ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n) (ht : 1 ≤ t)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal ((a n : ℝ) ^ (1 / (t : ℝ) ^ n)))
      Filter.atTop < ⊤) :
    ∃ x ∈ fullExpressibleSet (fun n ↦ (a n : ℝ)), ¬ TauCeti.IsKoksmaUNumber x := by
  by_contra! hall
  have hsub : fullExpressibleSet (fun n ↦ (a n : ℝ)) ⊆ {ξ : ℝ | TauCeti.IsKoksmaUNumber ξ} :=
    fun x hx ↦ hall x hx
  have hpos := pos_dimH_fullExpressibleSet_of_limsup_lt_top ha_pos ht hlim
  have hle : dimH (fullExpressibleSet (fun n ↦ (a n : ℝ))) ≤ 0 := by
    simpa only [dimH_setOf_isKoksmaUNumber] using dimH_mono hsub
  exact hpos.not_ge hle

/-- **Sharpness of Erdős's Liouville criterion**: if $a : \mathbb{N} \to \mathbb{Z}$ satisfies
$1 \le a_n$ for all $n \ge 1$ and $\limsup_{n \to \infty} a_n^{1 / t^n} < \top$ in
$\mathbb{R}_{\ge 0}^\infty$ for some integer $t \ge 1$, then $\mathcal{K}((a_n)_{n = 1}^\infty)$
contains non-Liouville numbers. -/
theorem exists_mem_fullExpressibleSet_not_liouville {a : ℕ → ℤ} {t : ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n) (ht : 1 ≤ t)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal ((a n : ℝ) ^ (1 / (t : ℝ) ^ n)))
      Filter.atTop < ⊤) :
    ∃ x ∈ fullExpressibleSet (fun n ↦ (a n : ℝ)), ¬ Liouville x := by
  obtain ⟨x, hx, hnotU⟩ := exists_mem_fullExpressibleSet_not_isKoksmaUNumber ha_pos ht hlim
  exact ⟨x, hx, fun hL ↦ hnotU hL.isKoksmaUNumber⟩

/-- Specialization of `ExpressibleSet.exists_mem_fullExpressibleSet_not_isKoksmaUNumber` to
`ℕ`-valued positive sequences. -/
theorem exists_mem_fullExpressibleSet_natCast_not_isKoksmaUNumber {a : ℕ → ℕ} {t : ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n) (ht : 1 ≤ t)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal ((a n : ℝ) ^ (1 / (t : ℝ) ^ n)))
      Filter.atTop < ⊤) :
    ∃ x ∈ fullExpressibleSet (fun n ↦ (a n : ℝ)), ¬ TauCeti.IsKoksmaUNumber x := by
  have ha_int : ∀ n, 1 ≤ n → (1 : ℤ) ≤ (a n : ℤ) := fun n hn ↦ by exact_mod_cast ha_pos n hn
  simpa only [Int.cast_natCast] using
    exists_mem_fullExpressibleSet_not_isKoksmaUNumber (a := fun n ↦ (a n : ℤ)) ha_int ht
      (by simpa only [Int.cast_natCast] using hlim)

/-- Specialization of `ExpressibleSet.exists_mem_fullExpressibleSet_not_liouville` to `ℕ`-valued
positive sequences. -/
theorem exists_mem_fullExpressibleSet_natCast_not_liouville {a : ℕ → ℕ} {t : ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n) (ht : 1 ≤ t)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal ((a n : ℝ) ^ (1 / (t : ℝ) ^ n)))
      Filter.atTop < ⊤) :
    ∃ x ∈ fullExpressibleSet (fun n ↦ (a n : ℝ)), ¬ Liouville x := by
  obtain ⟨x, hx, hnotU⟩ :=
    exists_mem_fullExpressibleSet_natCast_not_isKoksmaUNumber ha_pos ht hlim
  exact ⟨x, hx, fun hL ↦ hnotU hL.isKoksmaUNumber⟩

/-- Concrete non-degenerate intended-domain witness for
`ExpressibleSet.exists_mem_fullExpressibleSet_not_isKoksmaUNumber` ($a_n = 2^{3^n}$, $t = 3$): the
full expressible set $\mathcal{K}((2^{3^n})_{n = 1}^\infty)$ has positive Hausdorff dimension and
contains real numbers that are neither Koksma $U^*$-numbers nor Liouville numbers. -/
theorem exists_mem_fullExpressibleSet_two_pow_three_pow_not_isKoksmaUNumber :
    0 < dimH (fullExpressibleSet (fun n ↦ (2 : ℝ) ^ (3 ^ n))) ∧
    ∃ x ∈ fullExpressibleSet (fun n ↦ (2 : ℝ) ^ (3 ^ n)),
      ¬ TauCeti.IsKoksmaUNumber x ∧ ¬ Liouville x := by
  let a : ℕ → ℤ := fun n ↦ (2 : ℤ) ^ (3 ^ n)
  have ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n := fun n _ ↦ one_le_pow₀ (by norm_num)
  have hcast : (fun n : ℕ ↦ (a n : ℝ)) = fun n ↦ (2 : ℝ) ^ (3 ^ n) := by
    ext n; simp [a]
  have hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal ((a n : ℝ) ^ (1 / ((3 : ℕ) : ℝ) ^ n)))
      Filter.atTop < ⊤ := by
    have heq : (fun n : ℕ ↦ ENNReal.ofReal ((a n : ℝ) ^ (1 / ((3 : ℕ) : ℝ) ^ n))) =
        fun _ ↦ ENNReal.ofReal 2 := by
      ext n
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      simp only [a, Int.cast_pow, Int.cast_ofNat]
      rw [← Real.rpow_natCast (2 : ℝ) (3 ^ n), ← Real.rpow_mul (by norm_num),
        Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel h3_pos.ne', Real.rpow_one]
    rw [heq, Filter.limsup_const]
    exact ENNReal.ofReal_lt_top
  have hdim := pos_dimH_fullExpressibleSet_of_limsup_lt_top ha_pos (by norm_num) hlim
  obtain ⟨x, hx, hnotU⟩ :=
    exists_mem_fullExpressibleSet_not_isKoksmaUNumber ha_pos (by norm_num) hlim
  rw [hcast] at hdim hx
  exact ⟨hdim, x, hx, hnotU, fun hL ↦ hnotU hL.isKoksmaUNumber⟩

end Classification

end ExpressibleSet

end Papers.arxiv_2605_26839
