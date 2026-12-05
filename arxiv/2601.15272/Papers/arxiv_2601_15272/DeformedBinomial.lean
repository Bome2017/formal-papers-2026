module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Lucas-Pantograph
   Type Exponential, Trigonometric, and Hyperbolic Functions", arXiv:2601.15272,
   https://arxiv.org/abs/2601.15272. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15272.Calculus

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Sections 1 & 3: `(u, v)`-Deformed Lucasnomial Theorem & Multinomial Numbers (`arXiv:2601.15272`)

This file formalizes the quadratic binomial identities of Section 1 and Section 3 of Ronald
Orozco López, *Lucas-Pantograph Type Exponential,
Trigonometric, and Hyperbolic Functions* (`arXiv:2601.15272`, v1, 2026-01-21), together with
the Lucas-exponential generating function `lucasSeqExp` and its Cauchy-product convolution theorem.

We cover:
* quadratic binomial identities `\label{iden7}` (`choose_two_add`) and `\label{iden8}`
  (`choose_two_sub_int`);
* the `(u, v)`-deformed Lucas-binomial polynomial `lucasBinomAdd s t u v x y n` and difference
  `lucasBinomSub s t u v x y n`, including analytic
  limits as `u → 0` and/or `v → 0`, explicit small-`n` formulas (`n = 0, 1, 2, 3, 4`), and the
  `(φ, ϕ)`-product formula Eq. (25);
* Theorem 1 (`\label{theo_bin_neg}`, repairing the exponent typo `(n)` → `(2n + 1)` in item 2),
  Theorem 2 (`\label{theo_propi_uvFbinom}`, repairing item 3's scaling law via both the
  summand-weight scaling identity `lucasBinomAdd_scale_params` and the compensated
  `(a * s, a ^ 2 * t)` scaling law `lucasBinomAdd_scale_all`), and Theorem 3;
* Section 3.2: the `(u, v)`-deformed Lucasnomial zero `lucasBinomZero` (`\overline{0}_{u,v}^{(n)}`)
  and `u`-deformed multinomial numbers `lucasMultinom` (`\overline{m}_{\mathbf{u}}^{(n)}`,
  Eqs. (30)–(34)), including the `m = 1` power law `u_1 ^ (n.choose 2)`, pair, two-sided triple,
  and explicit multi-index multinomial sum formula;
* the general Lucas-exponential series `lucasSeqExp` and its Cauchy-product identity.

## Source correspondence

* `main.tex` (lines 146–150, 274–437):
  * Eqs. (7)–(8): `choose_two_add`, `choose_two_sub_int`
  * Definition `\label{def_lucas_theo}` & limits: `lucasBinomAdd`, `lucasBinomSub`,
    `tendsto_lucasBinomAdd_right_zero`, `tendsto_lucasBinomAdd_left_zero`,
    `tendsto_lucasBinomAdd_left_right_zero`
  * Example (`n = 0..4`): `lucasBinomAdd_zero`, `lucasBinomAdd_one`, `lucasBinomAdd_two`,
    `lucasBinomAdd_three`, `lucasBinomAdd_four`
  * Eq. (25): `lucasBinomAdd_roots_eq_prod`
  * Theorem 1: `lucasBinomAdd_neg_even`, `lucasBinomAdd_neg_odd`
  * Theorem 2: `lucasBinomAdd_succ_fst`,
    `lucasBinomAdd_succ_snd`, `lucasBinomAdd_scale_params`, `lucasBinomAdd_scale_all`,
    `lucasBinomAdd_swap`, `lucasBinomAdd_mul_left`, `lucasBinomAdd_zero_right`,
    `lucasBinomAdd_zero_left`
  * Theorem 3: `lucasDerivST_lucasBinomAdd_left`,
    `lucasDerivST_lucasBinomAdd_right`, `lucasDerivST_lucasBinomSub_right`
  * Section 3.2 (`\overline{0}_{u,v}^{(n)}`, `\overline{m}_{\mathbf{u}}^{(n)}`, Eqs. (29)–(34)):
    `lucasBinomZero`, `lucasMultinom`, `lucasMultinom_singleton`, `lucasMultinom_pair`,
    `lucasMultinom_triple`, `lucasMultinom_triple_eq`,
    `lucasMultinom_eq_sum_antidiagonalTuple`

## Formalization Notes

* Theorem 1 item 2 (`\label{theo_bin_neg}`, line 317) writes `(x ⊕_{u,v} y)_{s,t}^{(n)}` on the
  right-hand side instead of `(x ⊕_{u,v} y)_{s,t}^{(2n+1)}`; repaired in `lucasBinomAdd_neg_odd`.
* Theorem 2 item 3 (`\label{theo_propi_uvFbinom}`, line 336) claims uniform scaling
  `a ^ (n.choose 2)` without rescaling `(s, t)`, which fails at `n = 2, a = 2` (`7 ≠ 10`);
  repaired in `lucasBinomAdd_scale_params` and `lucasBinomAdd_scale_all`.
* Section 3.2, Eq. (30) (line 422) claims `\overline{1}_{(u_1,u_2)}^{(n)} = 1` for all `n ≥ 1`;
  the true value is `u_1 ^ (n.choose 2)` (`lucasMultinom_singleton`). See
  `README.md#formalization-notes` and
  `Errata.lean`.
-/

public section

namespace Papers.arxiv_2601_15272

open LinearRecurrence

/-! ### 1. Quadratic Binomial Identities -/

section ChooseTwo

/-- Sum identity for triangular binomial coefficients:
`(n + k).choose 2 = n.choose 2 + k.choose 2 + n * k`. -/
theorem choose_two_add (n k : ℕ) :
    (n + k).choose 2 = n.choose 2 + k.choose 2 + n * k := by
  apply Nat.mul_left_cancel two_pos
  simp only [Nat.choose_two_right, mul_add]
  rw [Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + k)).two_dvd,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  rcases n with _ | n <;> rcases k with _ | k
  · simp
  · simp
  · simp
  · have hsub : n + 1 + (k + 1) - 1 = n + k + 1 := by omega
    rw [hsub]
    simp only [Nat.add_sub_cancel]
    ring

/-- Subtraction identity for triangular binomial coefficients over `ℤ`: for `k ≤ n`,
`((n - k).choose 2 : ℤ) = (n.choose 2 : ℤ) + (k.choose 2 : ℤ) + (k : ℤ) * (1 - (n : ℤ))`. -/
theorem choose_two_sub_int {n k : ℕ} (h : k ≤ n) :
    ((n - k).choose 2 : ℤ) =
      (n.choose 2 : ℤ) + (k.choose 2 : ℤ) + (k : ℤ) * (1 - (n : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    have h1 :
        ((n - k).choose 2 : ℤ) =
          ((n - (k + 1)).choose 2 : ℤ) + ((n - (k + 1) : ℕ) : ℤ) := by
      have hnat : (n - k).choose 2 = (n - (k + 1)).choose 2 + (n - (k + 1)) := by
        rw [hnk, choose_two_add _ 1]
        norm_num
      exact_mod_cast hnat
    have h2 : ((k + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) + (k : ℤ) := by
      have hnat : (k + 1).choose 2 = k.choose 2 + k := by
        rw [choose_two_add k 1]
        norm_num
      exact_mod_cast hnat
    have hcast : ((n - (k + 1) : ℕ) : ℤ) = (n : ℤ) - ((k : ℤ) + 1) := by omega
    push_cast at ih' ⊢
    linarith

/-- Symmetric `choose 2` parity identity: `(n - k).choose 2 + k.choose 2` expressed via
`n.choose 2` over `ℤ`. -/
private theorem choose_two_sub_add_choose_two_int {n k : ℕ} (h : k ≤ n) :
    ((n - k).choose 2 : ℤ) + (k.choose 2 : ℤ) =
      (n.choose 2 : ℤ) + 2 * (k.choose 2 : ℤ) + (k : ℤ) * (1 - (n : ℤ)) := by
  linarith [choose_two_sub_int h]

end ChooseTwo

/-! ### 2. The `(u, v)`-Deformed Lucas-Binomial Polynomial -/

section DeformedBinomial

/-- The `(u, v)`-deformed Lucas-binomial polynomial `(x ⊕_{u,v} y)_{s,t}^{(n)}`: sum of
`lucasBinom s (-t) n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) * x ^ (n - k) * y ^ k`.
With Lean's `0 ^ 0 = 1`, evaluating at `u = 0` or `v = 0` coincides with the analytic limits
`u → 0` and `v → 0` since `0.choose 2 = 0` and `1.choose 2 = 0`. -/
noncomputable def lucasBinomAdd (s t u v x y : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    lucasBinom s (-t) n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) *
      x ^ (n - k) * y ^ k

/-- Definitional formula for `lucasBinomAdd`. -/
theorem lucasBinomAdd_def (s t u v x y : ℂ) (n : ℕ) :
    lucasBinomAdd s t u v x y n =
      ∑ k ∈ Finset.range (n + 1),
        lucasBinom s (-t) n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) *
          x ^ (n - k) * y ^ k := by
  unfold lucasBinomAdd
  rfl

/-- The `(u, v)`-deformed Lucas-binomial difference `(x ⊖_{u,v} y)_{s,t}^{(n)}`:
`lucasBinomSub s t u v x y n = lucasBinomAdd s t u v x (-y) n`. -/
noncomputable def lucasBinomSub (s t u v x y : ℂ) (n : ℕ) : ℂ :=
  lucasBinomAdd s t u v x (-y) n

/-- Definitional formula for `lucasBinomSub`. -/
theorem lucasBinomSub_def (s t u v x y : ℂ) (n : ℕ) :
    lucasBinomSub s t u v x y n = lucasBinomAdd s t u v x (-y) n := by
  unfold lucasBinomSub
  rfl

/-- Analytic limit `v → 0` of `lucasBinomAdd s t u v x y n` equals
`lucasBinomAdd s t u 0 x y n`. -/
theorem tendsto_lucasBinomAdd_right_zero (s t u x y : ℂ) (n : ℕ) :
    Filter.Tendsto (fun v : ℂ ↦ lucasBinomAdd s t u v x y n) (nhds 0)
      (nhds (lucasBinomAdd s t u 0 x y n)) := by
  have hcont : Continuous fun v : ℂ ↦ lucasBinomAdd s t u v x y n := by
    unfold lucasBinomAdd
    fun_prop
  exact hcont.continuousAt.tendsto

/-- Analytic limit `u → 0` of `lucasBinomAdd s t u v x y n` equals
`lucasBinomAdd s t 0 v x y n`. -/
theorem tendsto_lucasBinomAdd_left_zero (s t v x y : ℂ) (n : ℕ) :
    Filter.Tendsto (fun u : ℂ ↦ lucasBinomAdd s t u v x y n) (nhds 0)
      (nhds (lucasBinomAdd s t 0 v x y n)) := by
  have hcont : Continuous fun u : ℂ ↦ lucasBinomAdd s t u v x y n := by
    unfold lucasBinomAdd
    fun_prop
  exact hcont.continuousAt.tendsto

/-- Iterated analytic limit `u → 0` of `lim_{v → 0} lucasBinomAdd s t u v x y n` equals
`lucasBinomAdd s t 0 0 x y n`. -/
theorem tendsto_lucasBinomAdd_left_right_zero (s t x y : ℂ) (n : ℕ) :
    Filter.Tendsto
      (fun u : ℂ ↦ Filter.limUnder (nhds 0) fun v : ℂ ↦ lucasBinomAdd s t u v x y n)
      (nhds 0) (nhds (lucasBinomAdd s t 0 0 x y n)) := by
  have heq :
      (fun u : ℂ ↦ Filter.limUnder (nhds 0) fun v : ℂ ↦ lucasBinomAdd s t u v x y n) =
        fun u : ℂ ↦ lucasBinomAdd s t u 0 x y n := by
    funext u
    exact (tendsto_lucasBinomAdd_right_zero s t u x y n).limUnder_eq
  rw [heq]
  exact tendsto_lucasBinomAdd_left_zero s t 0 x y n

/-- Explicit closed form at `v = 0` for `n ≥ 1` under nonvanishing `{n}_{s,t}! ≠ 0`: only the
`k = 0` and `k = 1` terms survive because `k.choose 2 ≥ 1` for `k ≥ 2`. -/
theorem lucasBinomAdd_right_zero_of_pos (s t u x y : ℂ) {n : ℕ} (hn : 1 ≤ n)
    (hfac : lucasFactorial s (-t) n ≠ 0) :
    lucasBinomAdd s t u 0 x y n =
      u ^ (n.choose 2) * x ^ n +
        lucasU s (-t) n * u ^ ((n - 1).choose 2) * x ^ (n - 1) * y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [lucasBinomAdd_def, Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest :
      ∑ k ∈ Finset.range m,
          lucasBinom s (-t) (m + 1) (k + 2) * u ^ ((m + 1 - (k + 2)).choose 2) *
            (0 : ℂ) ^ ((k + 2).choose 2) * x ^ (m + 1 - (k + 2)) * y ^ (k + 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hc : 1 ≤ (k + 2).choose 2 := by
      rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
      exact Nat.div_pos (by nlinarith) two_pos
    rw [zero_pow (by omega : (k + 2).choose 2 ≠ 0)]
    ring
  rw [hrest, zero_add]
  have hfac_m : lucasFactorial s (-t) m ≠ 0 := fun hz ↦
    hfac (by rw [lucasFactorial_succ, hz, zero_mul])
  have hb0 : lucasBinom s (-t) (m + 1) 0 = 1 := lucasBinom_zero_right hfac
  have hb1 : lucasBinom s (-t) (m + 1) 1 = lucasU s (-t) (m + 1) :=
    lucasBinom_one_right (by omega) (by simpa [Nat.add_sub_cancel] using hfac_m)
  simp only [Nat.sub_zero, Nat.add_sub_cancel, hb0, hb1]
  norm_num
  ring

/-- Degree-`0` evaluation `(x ⊕_{u,v} y)_{s,t}^{(0)} = 1`. -/
@[simp]
theorem lucasBinomAdd_zero (s t u v x y : ℂ) : lucasBinomAdd s t u v x y 0 = 1 := by
  simp [lucasBinomAdd_def, lucasBinom_self]

/-- Degree-`1` evaluation `(x ⊕_{u,v} y)_{s,t}^{(1)} = x + y`. -/
@[simp]
theorem lucasBinomAdd_one (s t u v x y : ℂ) : lucasBinomAdd s t u v x y 1 = x + y := by
  rw [lucasBinomAdd_def, Finset.sum_range_succ, Finset.sum_range_one]
  have hf1 : lucasFactorial s (-t) 1 ≠ 0 := by simp [lucasFactorial_one]
  simp [lucasBinom_zero_right hf1, lucasBinom_self hf1]

/-- Degree-`2` evaluation: when `s ≠ 0`,
`(x ⊕_{u,v} y)_{s,t}^{(2)} = u * x ^ 2 + {2}_{s,t} * x * y + v * y ^ 2`. -/
theorem lucasBinomAdd_two {s : ℂ} (hs : s ≠ 0) (t u v x y : ℂ) :
    lucasBinomAdd s t u v x y 2 = u * x ^ 2 + lucasU s (-t) 2 * x * y + v * y ^ 2 := by
  rw [lucasBinomAdd_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hu2 : lucasU s (-t) 2 = s := by simp [lucasU_add_two, lucasU_zero, lucasU_one]
  have hf2 : lucasFactorial s (-t) 2 ≠ 0 := by
    rw [lucasFactorial_succ, lucasFactorial_one, one_mul, hu2]
    exact hs
  have hb0 : lucasBinom s (-t) 2 0 = 1 := lucasBinom_zero_right hf2
  have hb2 : lucasBinom s (-t) 2 2 = 1 := lucasBinom_self hf2
  have hb1 : lucasBinom s (-t) 2 1 = lucasU s (-t) 2 :=
    lucasBinom_one_right (by omega) (by simp [lucasFactorial_one])
  simp only [Nat.sub_zero, Nat.choose_two_right, hb0, hb1, hb2]
  norm_num

/-- Degree-`3` evaluation: when `lucasFactorial s (-t) 3 ≠ 0`,
`(x ⊕_{u,v} y)_{s,t}^{(3)} = u^3 x^3 + {3}_{s,t} u x^2 y + {3}_{s,t} v x y^2 + v^3 y^3`. -/
theorem lucasBinomAdd_three {s t : ℂ} (hf3 : lucasFactorial s (-t) 3 ≠ 0) (u v x y : ℂ) :
    lucasBinomAdd s t u v x y 3 =
      u ^ 3 * x ^ 3 + lucasU s (-t) 3 * u * x ^ 2 * y +
        lucasU s (-t) 3 * v * x * y ^ 2 + v ^ 3 * y ^ 3 := by
  rw [lucasBinomAdd_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hf2 : lucasFactorial s (-t) 2 ≠ 0 := fun hz ↦
    hf3 (by rw [lucasFactorial_succ, hz, zero_mul])
  have hb0 : lucasBinom s (-t) 3 0 = 1 := lucasBinom_zero_right hf3
  have hb3 : lucasBinom s (-t) 3 3 = 1 := lucasBinom_self hf3
  have hb1 : lucasBinom s (-t) 3 1 = lucasU s (-t) 3 := lucasBinom_one_right (by omega) hf2
  have hb2 : lucasBinom s (-t) 3 2 = lucasU s (-t) 3 := by
    have hsub := lucasBinom_sub_self s (-t) (by omega : 2 ≤ 3)
    simpa [hb1] using hsub.symm
  simp only [Nat.sub_zero, Nat.choose_two_right, hb0, hb1, hb2, hb3]
  norm_num

/-- Degree-`4` evaluation: when `lucasFactorial s (-t) 4 ≠ 0`, `(x ⊕_{u,v} y)_{s,t}^{(4)}` expands
as `u^6 x^4 + {4}_{s,t} u^3 x^3 y + {3}_{s,t} ⟨2⟩_{s,t} u v x^2 y^2 +`
`{4}_{s,t} v^3 x y^3 + v^6 y^4`. -/
theorem lucasBinomAdd_four {s t : ℂ} (hf4 : lucasFactorial s (-t) 4 ≠ 0) (u v x y : ℂ) :
    lucasBinomAdd s t u v x y 4 =
      u ^ 6 * x ^ 4 + lucasU s (-t) 4 * u ^ 3 * x ^ 3 * y +
        lucasU s (-t) 3 * lucasV s (-t) 2 * u * v * x ^ 2 * y ^ 2 +
        lucasU s (-t) 4 * v ^ 3 * x * y ^ 3 + v ^ 6 * y ^ 4 := by
  rw [lucasBinomAdd_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hf3 : lucasFactorial s (-t) 3 ≠ 0 := fun hz ↦
    hf4 (by rw [lucasFactorial_succ, hz, zero_mul])
  have hf2 : lucasFactorial s (-t) 2 ≠ 0 := fun hz ↦
    hf3 (by rw [lucasFactorial_succ, hz, zero_mul])
  have hu2 : lucasU s (-t) 2 ≠ 0 := fun hz ↦
    hf2 (by rw [lucasFactorial_succ, hz, mul_zero])
  have hb0 : lucasBinom s (-t) 4 0 = 1 := lucasBinom_zero_right hf4
  have hb4 : lucasBinom s (-t) 4 4 = 1 := lucasBinom_self hf4
  have hb1 : lucasBinom s (-t) 4 1 = lucasU s (-t) 4 := lucasBinom_one_right (by omega) hf3
  have hb3 : lucasBinom s (-t) 4 3 = lucasU s (-t) 4 := by
    have hsub := lucasBinom_sub_self s (-t) (by omega : 3 ≤ 4)
    simpa [hb1] using hsub.symm
  have hb2 : lucasBinom s (-t) 4 2 = lucasU s (-t) 3 * lucasV s (-t) 2 := by
    rw [lucasBinom_def]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    have hfac4 : lucasFactorial s (-t) 4 =
        lucasFactorial s (-t) 2 * lucasU s (-t) 3 * lucasU s (-t) 4 := by
      rw [lucasFactorial_succ, lucasFactorial_succ]
    have hfac2 : lucasFactorial s (-t) 2 = lucasU s (-t) 2 := by
      rw [lucasFactorial_succ, lucasFactorial_one, one_mul]
    have hu2_eq : lucasU s (-t) 2 = s := by
      rw [show (2 : ℕ) = 0 + 2 by rfl, lucasU_add_two, lucasU_zero, lucasU_one]
      ring
    have hv2_eq : lucasV s (-t) 2 = s ^ 2 + 2 * t := by
      rw [show (2 : ℕ) = 0 + 2 by rfl, lucasV_add_two, lucasV_zero, lucasV_one]
      ring
    have hu3_eq : lucasU s (-t) 3 = s ^ 2 + t := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, lucasU_add_two, lucasU_one, hu2_eq]
      ring
    have hu4_eq : lucasU s (-t) 4 = lucasU s (-t) 2 * lucasV s (-t) 2 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, lucasU_add_two, hu3_eq, hu2_eq, hv2_eq]
      ring
    rw [hfac4, hu4_eq, hfac2]
    field_simp [hu2]
  simp only [Nat.sub_zero, Nat.choose_two_right, hb0, hb1, hb2, hb3, hb4]
  norm_num

/-! ### 3. Properties of `(x ⊕_{u,v} y)_{s,t}^{(n)}` -/

/-- Commutativity of `(x ⊕_{u,v} y)_{s,t}^{(n)}` under swapping `(x, u) ↔ (y, v)`. -/
theorem lucasBinomAdd_swap (s t u v x y : ℂ) (n : ℕ) :
    lucasBinomAdd s t u v x y n = lucasBinomAdd s t v u y x n := by
  rw [lucasBinomAdd_def, lucasBinomAdd_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, Nat.sub_sub_self hkn, lucasBinom_sub_self s (-t) hkn]
  ring

/-- Homogeneity:
`z ^ n * (x ⊕_{u,v} y)_{s,t}^{(n)} = (z * x ⊕_{u,v} z * y)_{s,t}^{(n)}`. -/
theorem lucasBinomAdd_mul_left (s t u v x y z : ℂ) (n : ℕ) :
    z ^ n * lucasBinomAdd s t u v x y n = lucasBinomAdd s t u v (z * x) (z * y) n := by
  rw [lucasBinomAdd_def, lucasBinomAdd_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow, show z ^ n = z ^ (n - k) * z ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
  ring

/-- Right zero evaluation:
`(x ⊕_{u,v} 0)_{s,t}^{(n)} = u ^ (n.choose 2) * x ^ n` when `lucasFactorial s (-t) n ≠ 0`. -/
theorem lucasBinomAdd_zero_right {s t : ℂ} {n : ℕ} (hfac : lucasFactorial s (-t) n ≠ 0)
    (u v x : ℂ) :
    lucasBinomAdd s t u v x 0 n = u ^ (n.choose 2) * x ^ n := by
  rw [lucasBinomAdd_def, Finset.sum_range_succ']
  have hrest :
      ∑ k ∈ Finset.range n,
          lucasBinom s (-t) n (k + 1) * u ^ ((n - (k + 1)).choose 2) * v ^ ((k + 1).choose 2) *
            x ^ (n - (k + 1)) * (0 : ℂ) ^ (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [zero_pow (Nat.succ_ne_zero k)]
    ring
  rw [hrest, zero_add, Nat.sub_zero, lucasBinom_zero_right hfac]
  norm_num

/-- Left zero evaluation:
`(0 ⊕_{u,v} y)_{s,t}^{(n)} = v ^ (n.choose 2) * y ^ n` when `lucasFactorial s (-t) n ≠ 0`. -/
theorem lucasBinomAdd_zero_left {s t : ℂ} {n : ℕ} (hfac : lucasFactorial s (-t) n ≠ 0)
    (u v y : ℂ) :
    lucasBinomAdd s t u v 0 y n = v ^ (n.choose 2) * y ^ n := by
  rw [lucasBinomAdd_swap]
  exact lucasBinomAdd_zero_right hfac v u y

/-- Scaling `(u, v) ↦ (a * u, b * v)` multiplies the `k`-th summand by
`a ^ ((n - k).choose 2) * b ^ (k.choose 2)`. -/
theorem lucasBinomAdd_scale_params (s t a b u v x y : ℂ) (n : ℕ) :
    lucasBinomAdd s t (a * u) (b * v) x y n =
      ∑ k ∈ Finset.range (n + 1),
        a ^ ((n - k).choose 2) * b ^ (k.choose 2) *
          (lucasBinom s (-t) n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) *
            x ^ (n - k) * y ^ k) := by
  rw [lucasBinomAdd_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, mul_pow]
  ring

private lemma lucasU_scale_params (a s t : ℂ) (m : ℕ) :
    lucasU (a * s) (-(a ^ 2 * t)) m = a ^ (m - 1) * lucasU s (-t) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [lucasU_add_two, lucasU_add_two, ih0, ih1]
    rcases k with _ | m
    · simp
    · have hk1 : m + 1 - 1 = m := by omega
      have hk2 : m + 1 + 1 - 1 = m + 1 := by omega
      have hk3 : m + 1 + 2 - 1 = m + 2 := by omega
      rw [hk1, hk2, hk3, show m + 2 = (m + 1) + 1 by omega, pow_succ a m, pow_succ a (m + 1),
        pow_two a]
      ring

private lemma lucasFactorial_scale_params (a s t : ℂ) (m : ℕ) :
    lucasFactorial (a * s) (-(a ^ 2 * t)) m = a ^ (m.choose 2) * lucasFactorial s (-t) m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [lucasFactorial_succ, lucasFactorial_succ, ih, lucasU_scale_params,
      Nat.add_sub_cancel, show (k + 1).choose 2 = k.choose 2 + k by
        rw [choose_two_add k 1]; norm_num, pow_add]
    ring

private lemma lucasBinom_scale_params {a s t : ℂ} (ha : a ≠ 0) {n k : ℕ} (hkn : k ≤ n)
    (hfk : lucasFactorial s (-t) k ≠ 0) (hfnk : lucasFactorial s (-t) (n - k) ≠ 0) :
    lucasBinom (a * s) (-(a ^ 2 * t)) n k =
      a ^ (k * (n - k)) * lucasBinom s (-t) n k := by
  rw [lucasBinom_def, lucasBinom_def]
  simp only [hkn, ↓reduceIte]
  rw [lucasFactorial_scale_params, lucasFactorial_scale_params, lucasFactorial_scale_params]
  have hch : n.choose 2 = k.choose 2 + (n - k).choose 2 + k * (n - k) := by
    have h := choose_two_add k (n - k)
    rwa [Nat.add_sub_cancel' hkn] at h
  rw [hch, pow_add, pow_add]
  have h1 : a ^ (k.choose 2) ≠ 0 := pow_ne_zero _ ha
  have h2 : a ^ ((n - k).choose 2) ≠ 0 := pow_ne_zero _ ha
  field_simp [h1, h2, hfk, hfnk]

/-- Compensated parameter-scaling law: when `a ≠ 0` and `∀ m ≤ n, lucasFactorial s (-t) m ≠ 0`,
rescaling `(s, t, u, v) ↦ (a * s, a ^ 2 * t, a * u, a * v)` multiplies `(x ⊕_{u,v} y)_{s,t}^{(n)}`
uniformly by `a ^ (n.choose 2)`. -/
theorem lucasBinomAdd_scale_all {a s t : ℂ} (ha : a ≠ 0) {n : ℕ}
    (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) (u v x y : ℂ) :
    lucasBinomAdd (a * s) (a ^ 2 * t) (a * u) (a * v) x y n =
      a ^ (n.choose 2) * lucasBinomAdd s t u v x y n := by
  rw [lucasBinomAdd_def, lucasBinomAdd_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfk := hreg k hkn
  have hfnk := hreg (n - k) (by omega)
  rw [lucasBinom_scale_params ha hkn hfk hfnk, mul_pow, mul_pow]
  have hch : n.choose 2 = k * (n - k) + (n - k).choose 2 + k.choose 2 := by
    have h := choose_two_add k (n - k)
    rw [Nat.add_sub_cancel' hkn] at h
    omega
  rw [hch, pow_add, pow_add]
  ring

/-- Primary Pascal-type recurrence:
`(x ⊕_{u,v} y)_{s,t}^{(n+1)} =`
`x * (u * x ⊕_{u,v} φ * y)_{s,t}^{(n)} + y * (ϕ * x ⊕_{u,v} v * y)_{s,t}^{(n)}`. -/
theorem lucasBinomAdd_succ_fst {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    {n : ℕ} (hreg : ∀ m, m ≤ n + 1 → lucasFactorial s (-t) m ≠ 0) (u v x y : ℂ) :
    lucasBinomAdd s t u v x y (n + 1) =
      x * lucasBinomAdd s t u v (u * x) (φ * y) n +
        y * lucasBinomAdd s t u v (ϕ * x) (v * y) n := by
  rcases n with _ | m
  · simp [lucasBinomAdd_zero, lucasBinomAdd_one]
  · rw [lucasBinomAdd_def, Finset.sum_range_succ', Finset.sum_range_succ]
    have hb0 : lucasBinom s (-t) (m + 2) 0 = 1 :=
      lucasBinom_zero_right (hreg (m + 2) (le_refl _))
    have hbm2 : lucasBinom s (-t) (m + 2) (m + 2) = 1 :=
      lucasBinom_self (hreg (m + 2) (le_refl _))
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, hb0, hbm2]
    have hmid :
        ∑ k ∈ Finset.range (m + 1),
            lucasBinom s (-t) (m + 2) (k + 1) * u ^ ((m + 2 - (k + 1)).choose 2) *
              v ^ ((k + 1).choose 2) * x ^ (m + 2 - (k + 1)) * y ^ (k + 1) =
          (∑ k ∈ Finset.range (m + 1),
              φ ^ (k + 1) * lucasBinom s (-t) (m + 1) (k + 1) *
                u ^ ((m + 2 - (k + 1)).choose 2) * v ^ ((k + 1).choose 2) *
                x ^ (m + 2 - (k + 1)) * y ^ (k + 1)) +
            (∑ k ∈ Finset.range (m + 1),
              ϕ ^ (m + 2 - (k + 1)) * lucasBinom s (-t) (m + 1) k *
                u ^ ((m + 2 - (k + 1)).choose 2) * v ^ ((k + 1).choose 2) *
                x ^ (m + 2 - (k + 1)) * y ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m + 1 := Finset.mem_range.mp hk
      rw [lucasBinom_pascal_fst hsum hprod (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ m + 1) hreg]
      simp only [Nat.add_sub_cancel]
      ring
    rw [hmid]
    have hb0' : lucasBinom s (-t) (m + 1) 0 = 1 :=
      lucasBinom_zero_right (hreg (m + 1) (by omega))
    have hbm1 : lucasBinom s (-t) (m + 1) (m + 1) = 1 :=
      lucasBinom_self (hreg (m + 1) (by omega))
    have hrhs1 :
        x * lucasBinomAdd s t u v (u * x) (φ * y) (m + 1) =
          x * (1 * u ^ ((m + 1).choose 2) * 1 * (u * x) ^ (m + 1) * 1) +
            ∑ k ∈ Finset.range (m + 1),
              x * (lucasBinom s (-t) (m + 1) (k + 1) * u ^ ((m + 1 - (k + 1)).choose 2) *
                v ^ ((k + 1).choose 2) * (u * x) ^ (m + 1 - (k + 1)) * (φ * y) ^ (k + 1)) := by
      rw [lucasBinomAdd_def, Finset.sum_range_succ', mul_add, Finset.mul_sum]
      simp only [Nat.sub_zero, Nat.choose_zero_succ, pow_zero, hb0']
      ring
    have hrhs2 :
        y * lucasBinomAdd s t u v (ϕ * x) (v * y) (m + 1) =
          (∑ k ∈ Finset.range (m + 1),
              y * (lucasBinom s (-t) (m + 1) k * u ^ ((m + 1 - k).choose 2) *
                v ^ (k.choose 2) * (ϕ * x) ^ (m + 1 - k) * (v * y) ^ k)) +
            y * (1 * 1 * v ^ ((m + 1).choose 2) * 1 * (v * y) ^ (m + 1)) := by
      rw [lucasBinomAdd_def, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      simp only [Nat.sub_self, Nat.choose_zero_succ, pow_zero, hbm1]
    rw [hrhs1, hrhs2]
    have hsum1 :
        ∑ k ∈ Finset.range (m + 1),
            φ ^ (k + 1) * lucasBinom s (-t) (m + 1) (k + 1) *
              u ^ ((m + 2 - (k + 1)).choose 2) * v ^ ((k + 1).choose 2) *
              x ^ (m + 2 - (k + 1)) * y ^ (k + 1) =
          ∑ k ∈ Finset.range (m + 1),
            x * (lucasBinom s (-t) (m + 1) (k + 1) * u ^ ((m + 1 - (k + 1)).choose 2) *
              v ^ ((k + 1).choose 2) * (u * x) ^ (m + 1 - (k + 1)) * (φ * y) ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m + 1 := Finset.mem_range.mp hk
      have hsub1 : m + 2 - (k + 1) = (m + 1 - (k + 1)) + 1 := by omega
      have hch : (m + 2 - (k + 1)).choose 2 = (m + 1 - (k + 1)).choose 2 + (m + 1 - (k + 1)) := by
        rw [hsub1, choose_two_add _ 1]
        norm_num
      rw [hch, hsub1, pow_add u, pow_succ x, mul_pow, mul_pow]
      ring
    have hsum2 :
        ∑ k ∈ Finset.range (m + 1),
            ϕ ^ (m + 2 - (k + 1)) * lucasBinom s (-t) (m + 1) k *
              u ^ ((m + 2 - (k + 1)).choose 2) * v ^ ((k + 1).choose 2) *
              x ^ (m + 2 - (k + 1)) * y ^ (k + 1) =
          ∑ k ∈ Finset.range (m + 1),
            y * (lucasBinom s (-t) (m + 1) k * u ^ ((m + 1 - k).choose 2) *
              v ^ (k.choose 2) * (ϕ * x) ^ (m + 1 - k) * (v * y) ^ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub1 : m + 2 - (k + 1) = m + 1 - k := by omega
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [choose_two_add k 1]
        norm_num
      rw [hsub1, hch, pow_add v, pow_succ y, mul_pow, mul_pow]
      ring
    rw [hsum1, hsum2]
    have hleft :
        1 * u ^ ((m + 2).choose 2) * 1 * x ^ (m + 2) * 1 =
          x * (1 * u ^ ((m + 1).choose 2) * 1 * (u * x) ^ (m + 1) * 1) := by
      have hch : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
        rw [choose_two_add (m + 1) 1]
        norm_num
      rw [hch, pow_add u, pow_succ x, mul_pow]
      ring
    have hright :
        1 * 1 * v ^ ((m + 2).choose 2) * 1 * y ^ (m + 2) =
          y * (1 * 1 * v ^ ((m + 1).choose 2) * 1 * (v * y) ^ (m + 1)) := by
      have hch : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
        rw [choose_two_add (m + 1) 1]
        norm_num
      rw [hch, pow_add v, pow_succ y, mul_pow]
      ring
    simp only [Nat.choose_zero_succ, pow_zero]
    rw [hleft, hright]
    ring

/-- Dual Pascal-type recurrence:
`(x ⊕_{u,v} y)_{s,t}^{(n+1)} =`
`x * (u * x ⊕_{u,v} ϕ * y)_{s,t}^{(n)} + y * (φ * x ⊕_{u,v} v * y)_{s,t}^{(n)}`. -/
theorem lucasBinomAdd_succ_snd {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    {n : ℕ} (hreg : ∀ m, m ≤ n + 1 → lucasFactorial s (-t) m ≠ 0) (u v x y : ℂ) :
    lucasBinomAdd s t u v x y (n + 1) =
      x * lucasBinomAdd s t u v (u * x) (ϕ * y) n +
        y * lucasBinomAdd s t u v (φ * x) (v * y) n :=
  lucasBinomAdd_succ_fst (by rwa [add_comm]) (by rwa [mul_comm]) hreg u v x y

/-- Characteristic-root product factorization: when `(u, v) = (φ, ϕ)` are characteristic roots
(`φ + ϕ = s`, `φ * ϕ = -t`),
`(x ⊕_{φ,ϕ} y)_{s,t}^{(n)} = ∏ k ∈ range n, (φ ^ k * x + ϕ ^ k * y)`. -/
theorem lucasBinomAdd_roots_eq_prod {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    {n : ℕ} (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) (x y : ℂ) :
    lucasBinomAdd s t φ ϕ x y n = ∏ k ∈ Finset.range n, (φ ^ k * x + ϕ ^ k * y) := by
  induction n with
  | zero => simp [lucasBinomAdd_zero]
  | succ n ih =>
    have hreg' : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0 := fun m hm ↦ hreg m (by omega)
    rw [lucasBinomAdd_succ_fst hsum hprod hreg φ ϕ x y, ← lucasBinomAdd_mul_left,
      ← lucasBinomAdd_mul_left, ih hreg', Finset.prod_range_succ]
    ring

/-- Auxiliary `(-1)`-power identity for sign-reflected `(u, v)`-binomials: for `k ≤ n`,
`(-1 : ℂ) ^ ((n - k).choose 2 + k.choose 2)` equals
`(-1 : ℂ) ^ (n.choose 2) * ((-1 : ℂ) ^ (1 - (n : ℤ))) ^ k`. -/
private theorem neg_one_pow_choose_two_sub {n k : ℕ} (h : k ≤ n) :
    (-1 : ℂ) ^ ((n - k).choose 2 + k.choose 2) =
      (-1 : ℂ) ^ (n.choose 2) * ((-1 : ℂ) ^ (1 - (n : ℤ))) ^ k := by
  have hz : (((n - k).choose 2 + k.choose 2 : ℕ) : ℤ) =
      (n.choose 2 : ℤ) + 2 * (k.choose 2 : ℤ) + (k : ℤ) * (1 - (n : ℤ)) := by
    push_cast
    exact choose_two_sub_add_choose_two_int h
  rw [← zpow_natCast (-1 : ℂ), hz, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
    zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, mul_one,
    mul_comm (k : ℤ), zpow_mul, zpow_natCast, zpow_natCast]

/-- Even-order sign reflection:
`(x ⊕_{-u,-v} y)_{s,t}^{(2n)} = (-1)^n (x ⊖_{u,v} y)_{s,t}^{(2n)}`. -/
theorem lucasBinomAdd_neg_even (s t u v x y : ℂ) (n : ℕ) :
    lucasBinomAdd s t (-u) (-v) x y (2 * n) =
      (-1 : ℂ) ^ n * lucasBinomSub s t u v x y (2 * n) := by
  rw [lucasBinomAdd_def, lucasBinomSub_def, lucasBinomAdd_def, Finset.mul_sum]
  have hpar : (-1 : ℂ) ^ ((2 * n).choose 2) = (-1 : ℂ) ^ n := by
    have hch : (2 * n).choose 2 = n + 2 * (n * (n - 1)) := by
      apply Nat.mul_left_cancel two_pos
      simp only [Nat.choose_two_right, mul_add]
      rw [Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * n)).two_dvd]
      rcases n with _ | n
      · simp
      · have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [hsub, Nat.add_sub_cancel]
        ring
    rw [hch, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hneg1 : ((-u) ^ ((2 * n - k).choose 2)) * ((-v) ^ (k.choose 2)) =
      (-1 : ℂ) ^ ((2 * n - k).choose 2 + k.choose 2) *
        u ^ ((2 * n - k).choose 2) * v ^ (k.choose 2) := by
    rw [neg_eq_neg_one_mul u, neg_eq_neg_one_mul v, mul_pow, mul_pow, pow_add]
    ring
  rw [mul_assoc _ ((-u) ^ _), hneg1, neg_one_pow_choose_two_sub hkn, hpar]
  have hexp : ((-1 : ℂ) ^ (1 - ((2 * n : ℕ) : ℤ))) = -1 := by
    have hsplit : (1 - ((2 * n : ℕ) : ℤ)) = 1 + (-2 : ℤ) * (n : ℤ) := by push_cast; ring
    rw [hsplit, zpow_add₀ (by norm_num), zpow_mul,
      show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num, one_zpow]
    norm_num
  rw [hexp, neg_eq_neg_one_mul y, mul_pow]
  ring

/-- Odd-order sign reflection:
`(x ⊕_{-u,-v} y)_{s,t}^{(2n + 1)} = (-1)^n (x ⊕_{u,v} y)_{s,t}^{(2n + 1)}`. -/
theorem lucasBinomAdd_neg_odd (s t u v x y : ℂ) (n : ℕ) :
    lucasBinomAdd s t (-u) (-v) x y (2 * n + 1) =
      (-1 : ℂ) ^ n * lucasBinomAdd s t u v x y (2 * n + 1) := by
  rw [lucasBinomAdd_def, lucasBinomAdd_def, Finset.mul_sum]
  have hpar : (-1 : ℂ) ^ ((2 * n + 1).choose 2) = (-1 : ℂ) ^ n := by
    have hch : (2 * n + 1).choose 2 = n + 2 * (n * n) := by
      apply Nat.mul_left_cancel two_pos
      simp only [Nat.choose_two_right, mul_add]
      rw [Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * n + 1)).two_dvd]
      simp
      ring
    rw [hch, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ 2 * n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hneg1 : ((-u) ^ ((2 * n + 1 - k).choose 2)) * ((-v) ^ (k.choose 2)) =
      (-1 : ℂ) ^ ((2 * n + 1 - k).choose 2 + k.choose 2) *
        u ^ ((2 * n + 1 - k).choose 2) * v ^ (k.choose 2) := by
    rw [neg_eq_neg_one_mul u, neg_eq_neg_one_mul v, mul_pow, mul_pow, pow_add]
    ring
  rw [mul_assoc _ ((-u) ^ _), hneg1, neg_one_pow_choose_two_sub hkn, hpar]
  have hexp : ((-1 : ℂ) ^ (1 - ((2 * n + 1 : ℕ) : ℤ))) = 1 := by
    have hsplit : (1 - ((2 * n + 1 : ℕ) : ℤ)) = (-2 : ℤ) * (n : ℤ) := by push_cast; ring
    rw [hsplit, zpow_mul, show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num, one_zpow]
  rw [hexp, one_pow]
  ring

/-- Lucas derivative in the left variable:
`D_{s,t}(x ↦ (x ⊕_{u,v} a)_{s,t}^{(n)})(x) = {n}_{s,t} (u * x ⊕_{u,v} a)_{s,t}^{(n - 1)}`. -/
theorem lucasDerivST_lucasBinomAdd_left {s t : ℂ} (hΔ : s ^ 2 + 4 * t ≠ 0)
    {n : ℕ} (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) (u v a x : ℂ) :
    lucasDerivST s t (fun z ↦ lucasBinomAdd s t u v z a n) x =
      lucasU s (-t) n * lucasBinomAdd s t u v (u * x) a (n - 1) := by
  have hne : lucasRootPlus s t ≠ lucasRootMinus s t :=
    (lucasRootPlus_ne_lucasRootMinus_iff s t).mpr hΔ
  have hdiff : ∀ k ∈ Finset.range (n + 1),
      DifferentiableAt ℂ
        (fun z ↦ lucasBinom s (-t) n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) *
          z ^ (n - k) * a ^ k) 0 := by
    intro k _
    fun_prop
  rw [lucasDerivST_def]
  have hfun :
      (fun z ↦ lucasBinomAdd s t u v z a n) =
        fun z ↦ ∑ k ∈ Finset.range (n + 1),
          lucasBinom s (-t) n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) *
            z ^ (n - k) * a ^ k := rfl
  rw [hfun, lucasDeriv_sum (Finset.range (n + 1)) _ _ _ hdiff]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, lucasBinomAdd_def, Finset.mul_sum]
    have hlast :
        lucasDeriv (lucasRootPlus s t) (lucasRootMinus s t)
          (fun z ↦ lucasBinom s (-t) (m + 1) (m + 1) * u ^ ((m + 1 - (m + 1)).choose 2) *
            v ^ ((m + 1).choose 2) * z ^ (m + 1 - (m + 1)) * a ^ (m + 1)) x = 0 := by
      simp [lucasDeriv_const]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    have hrew :
        (fun z ↦ lucasBinom s (-t) (m + 1) k * u ^ ((m + 1 - k).choose 2) * v ^ (k.choose 2) *
          z ^ (m + 1 - k) * a ^ k) =
          fun z ↦ (lucasBinom s (-t) (m + 1) k * u ^ ((m + 1 - k).choose 2) * v ^ (k.choose 2) *
            a ^ k) * z ^ (m + 1 - k) := by
      funext z; ring
    rw [hrew, lucasDeriv_const_mul, lucasDeriv_pow hne]
    simp only [lucasRootPlus_add_lucasRootMinus, lucasRootPlus_mul_lucasRootMinus]
    have hsub1 : m + 1 - k - 1 = m - k := by omega
    have hsub2 : m + 1 - k = (m - k) + 1 := by omega
    have hch : (m + 1 - k).choose 2 = (m - k).choose 2 + (m - k) := by
      rw [hsub2, choose_two_add _ 1]
      norm_num
    have habs :
        lucasBinom s (-t) (m + 1) k * lucasU s (-t) (m + 1 - k) =
          lucasU s (-t) (m + 1) * lucasBinom s (-t) m k := by
      have hfac_mk : lucasFactorial s (-t) (m - k) ≠ 0 := hreg (m - k) (by omega)
      have hfac_k : lucasFactorial s (-t) k ≠ 0 := hreg k (by omega)
      have hfac_m1k : lucasFactorial s (-t) (m - k + 1) ≠ 0 := by
        rw [← hsub2]
        exact hreg (m + 1 - k) (by omega)
      have hu_m1k : lucasU s (-t) (m - k + 1) ≠ 0 := fun hz ↦
        hfac_m1k (by rw [lucasFactorial_succ, hz, mul_zero])
      rw [lucasBinom_def, lucasBinom_def]
      simp only [show k ≤ m + 1 by omega, show k ≤ m by omega, ↓reduceIte, hsub2,
        lucasFactorial_succ]
      field_simp [hfac_mk, hfac_k, hfac_m1k, hu_m1k]
    rw [hsub1, hch, pow_add u, mul_pow]
    calc
      lucasBinom s (-t) (m + 1) k * (u ^ ((m - k).choose 2) * u ^ (m - k)) * v ^ (k.choose 2) *
          a ^ k * (lucasU s (-t) (m + 1 - k) * x ^ (m - k))
        = (lucasBinom s (-t) (m + 1) k * lucasU s (-t) (m + 1 - k)) *
            u ^ ((m - k).choose 2) * v ^ (k.choose 2) * (u ^ (m - k) * x ^ (m - k)) * a ^ k := by
          ring
      _ = lucasU s (-t) (m + 1) *
            (lucasBinom s (-t) m k * u ^ ((m - k).choose 2) * v ^ (k.choose 2) *
              (u ^ (m - k) * x ^ (m - k)) * a ^ k) := by
          rw [habs]
          ring

/-- Lucas derivative in the right variable:
`D_{s,t}(x ↦ (a ⊕_{u,v} x)_{s,t}^{(n)})(x) = {n}_{s,t} (a ⊕_{u,v} v * x)_{s,t}^{(n - 1)}`. -/
theorem lucasDerivST_lucasBinomAdd_right {s t : ℂ} (hΔ : s ^ 2 + 4 * t ≠ 0)
    {n : ℕ} (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) (u v a x : ℂ) :
    lucasDerivST s t (fun z ↦ lucasBinomAdd s t u v a z n) x =
      lucasU s (-t) n * lucasBinomAdd s t u v a (v * x) (n - 1) := by
  have hcongr1 :
      (fun z ↦ lucasBinomAdd s t u v a z n) = fun z ↦ lucasBinomAdd s t v u z a n := by
    funext z
    exact lucasBinomAdd_swap s t u v a z n
  rw [hcongr1, lucasDerivST_lucasBinomAdd_left hΔ hreg v u a x,
    lucasBinomAdd_swap s t v u (v * x) a (n - 1)]

/-- Lucas derivative of `(a ⊖_{u,v} x)_{s,t}^{(n)}` in the right variable equals
`-{n}_{s,t} (a ⊖_{u,v} v * x)_{s,t}^{(n - 1)}`. -/
theorem lucasDerivST_lucasBinomSub_right {s t : ℂ} (hΔ : s ^ 2 + 4 * t ≠ 0)
    {n : ℕ} (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) (u v a x : ℂ) :
    lucasDerivST s t (fun z ↦ lucasBinomSub s t u v a z n) x =
      -lucasU s (-t) n * lucasBinomSub s t u v a (v * x) (n - 1) := by
  have hfun : (fun z ↦ lucasBinomSub s t u v a z n) =
      fun z ↦ lucasBinomAdd s t u v a ((-1 : ℂ) * z) n := by
    funext z
    simp [lucasBinomSub_def]
  have hdiff : DifferentiableAt ℂ (fun z ↦ lucasBinomAdd s t u v a z n) 0 := by
    unfold lucasBinomAdd
    fun_prop
  rw [hfun, lucasDerivST_def, lucasDeriv_comp_mul_left _ _ (-1) hdiff x,
    ← lucasDerivST_def, lucasDerivST_lucasBinomAdd_right hΔ hreg u v a ((-1) * x)]
  simp only [lucasBinomSub_def]
  have hmul : v * (-1 * x) = -(v * x) := by ring
  rw [hmul]
  ring

end DeformedBinomial

/-! ### 4. `(u, v)`-Deformed Lucasnomial Zero and `u`-Deformed Multinomial Numbers -/

section DeformedMultinomial

/-- The `(u, v)`-deformed Lucasnomial zero
`\overline{0}_{u,v}^{(n)} = (1 ⊖_{u,v} 1)_{s,t}^{(n)}`. -/
noncomputable def lucasBinomZero (s t u v : ℂ) (n : ℕ) : ℂ :=
  lucasBinomSub s t u v 1 1 n

/-- Definitional formula for `lucasBinomZero`. -/
theorem lucasBinomZero_def (s t u v : ℂ) (n : ℕ) :
    lucasBinomZero s t u v n = lucasBinomSub s t u v 1 1 n := by
  unfold lucasBinomZero
  rfl

/-- Explicit sum formula for `lucasBinomZero`. -/
theorem lucasBinomZero_eq_sum (s t u v : ℂ) (n : ℕ) :
    lucasBinomZero s t u v n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * lucasBinom s (-t) n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) := by
  rw [lucasBinomZero, lucasBinomSub_def, lucasBinomAdd_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [one_pow, mul_one]
  ring

/-- Base case `\overline{0}_{u,v}^{(0)} = 1`. -/
@[simp]
theorem lucasBinomZero_zero (s t u v : ℂ) : lucasBinomZero s t u v 0 = 1 := by
  simp [lucasBinomZero, lucasBinomSub_def, lucasBinomAdd_zero]

/-- Base case `\overline{0}_{u,v}^{(1)} = 0`. -/
@[simp]
theorem lucasBinomZero_one (s t u v : ℂ) : lucasBinomZero s t u v 1 = 0 := by
  simp [lucasBinomZero, lucasBinomSub_def, lucasBinomAdd_one]

/-- At the characteristic roots `(u, v) = (φ, ϕ)`, `\overline{0}_{φ,ϕ}^{(n)} = 0` for all `n ≥ 1`
(since the `k = 0` factor `φ ^ 0 * 1 + ϕ ^ 0 * (-1) = 0`). -/
theorem lucasBinomZero_roots_eq_zero {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    {n : ℕ} (hn : 1 ≤ n) (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) :
    lucasBinomZero s t φ ϕ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [lucasBinomZero, lucasBinomSub_def, lucasBinomAdd_roots_eq_prod hsum hprod hreg,
    Finset.prod_range_succ']
  simp

/-- Diagonal odd vanishing `\overline{0}_{u,u}^{(2n + 1)} = 0` for all `u : ℂ`. -/
theorem lucasBinomZero_diag_odd_eq_zero (s t u : ℂ) (n : ℕ) :
    lucasBinomZero s t u u (2 * n + 1) = 0 := by
  have hswap := lucasBinomAdd_swap s t u u (1 : ℂ) (-1 : ℂ) (2 * n + 1)
  have hmul := lucasBinomAdd_mul_left s t u u (1 : ℂ) (-1 : ℂ) (-1 : ℂ) (2 * n + 1)
  simp only [mul_one, one_mul, neg_mul, neg_neg] at hmul
  have hneg : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one]
  rw [hneg, hswap] at hmul
  have hzero : lucasBinomAdd s t u u 1 (-1) (2 * n + 1) = 0 := by
    rw [hswap]
    linear_combination -hmul / 2
  simpa [lucasBinomZero, lucasBinomSub_def] using hzero

/-- Inductively defined `u`-deformed Lucasnomial multinomial numbers
`\overline{m}_{\mathbf{u}}^{(n)}`, parameterized by `us : List ℂ` (in reverse order of
adjunction so
`lucasMultinom s t (u :: us) n = ∑ k ≤ n, {n}[k] u^{\binom{k}{2}} \overline{m}_{us}^{(n-k)}`). -/
noncomputable def lucasMultinom (s t : ℂ) : List ℂ → ℕ → ℂ
  | [], n => if n = 0 then 1 else 0
  | u :: us, n =>
      ∑ k ∈ Finset.range (n + 1),
        lucasBinom s (-t) n k * u ^ (k.choose 2) * lucasMultinom s t us (n - k)

/-- Definitional equation for `lucasMultinom` on the empty parameter list. -/
theorem lucasMultinom_nil (s t : ℂ) (n : ℕ) :
    lucasMultinom s t [] n = if n = 0 then 1 else 0 := by
  rw [lucasMultinom]

/-- Definitional recurrence for `lucasMultinom` on `u :: us`. -/
theorem lucasMultinom_cons (s t u : ℂ) (us : List ℂ) (n : ℕ) :
    lucasMultinom s t (u :: us) n =
      ∑ k ∈ Finset.range (n + 1),
        lucasBinom s (-t) n k * u ^ (k.choose 2) * lucasMultinom s t us (n - k) := by
  rw [lucasMultinom]

/-- Base case `n = 0`: `\overline{m}_{\mathbf{u}}^{(0)} = 1` for every parameter list `us`. -/
@[simp]
theorem lucasMultinom_zero (s t : ℂ) (us : List ℂ) : lucasMultinom s t us 0 = 1 := by
  induction us with
  | nil => simp [lucasMultinom]
  | cons u us ih =>
    have hf0 : lucasFactorial s (-t) 0 ≠ 0 := by simp
    rw [lucasMultinom]
    simp [ih, lucasBinom_self hf0]

/-- Formula for `m = 1`: when `lucasFactorial s (-t) n ≠ 0`,
`\overline{1}_{(u_1)}^{(n)} = u_1 ^ (n.choose 2)`. -/
theorem lucasMultinom_singleton {s t : ℂ} {n : ℕ} (hfac : lucasFactorial s (-t) n ≠ 0) (u : ℂ) :
    lucasMultinom s t [u] n = u ^ (n.choose 2) := by
  rw [lucasMultinom, Finset.sum_range_succ]
  have hrest :
      ∑ k ∈ Finset.range n,
          lucasBinom s (-t) n k * u ^ (k.choose 2) * lucasMultinom s t [] (n - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    simp only [lucasMultinom, show n - k ≠ 0 by omega, ↓reduceIte, mul_zero]
  rw [hrest, zero_add, Nat.sub_self, lucasMultinom_zero, lucasBinom_self hfac]
  ring

/-- Pair formula: for `∀ m ≤ n, lucasFactorial s (-t) m ≠ 0`,
`\overline{2}_{(u_1, u_2)}^{(n)} = (1 ⊕_{u_1, u_2} 1)_{s,t}^{(n)}`. -/
theorem lucasMultinom_pair {s t : ℂ} {n : ℕ}
    (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) (u₁ u₂ : ℂ) :
    lucasMultinom s t [u₂, u₁] n = lucasBinomAdd s t u₁ u₂ 1 1 n := by
  rw [lucasMultinom, lucasBinomAdd_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [lucasMultinom_singleton (hreg (n - k) (by omega)) u₁]
  simp only [one_pow, mul_one]
  ring

/-- Constant list `List.replicate m u` abbreviation for `\overline{m}_{(u, \dots, u)}^{(n)}`. -/
noncomputable def lucasMultinomConst (s t u : ℂ) (m n : ℕ) : ℂ :=
  lucasMultinom s t (List.replicate m u) n

/-- Definitional formula for `lucasMultinomConst`. -/
theorem lucasMultinomConst_def (s t u : ℂ) (m n : ℕ) :
    lucasMultinomConst s t u m n = lucasMultinom s t (List.replicate m u) n := by
  unfold lucasMultinomConst
  rfl

/-- Step recurrence for `lucasMultinomConst`:
`\overline{m+1}_{\mathbf{u}}^{(n)} =`
`\sum_{k=0}^n {n}_{s,t}[k] u^{\binom{k}{2}} \overline{m}_{\mathbf{u}}^{(n-k)}`. -/
theorem lucasMultinomConst_succ (s t u : ℂ) (m n : ℕ) :
    lucasMultinomConst s t u (m + 1) n =
      ∑ k ∈ Finset.range (n + 1),
        lucasBinom s (-t) n k * u ^ (k.choose 2) * lucasMultinomConst s t u m (n - k) := by
  simp [lucasMultinomConst, List.replicate_succ, lucasMultinom]

/-- Concatenation convolution identity for `lucasMultinom`: under nonvanishing Lucastorials up to
`n`, `lucasMultinom s t (us ++ vs) n` splits as the Lucasnomial convolution of `us` and `vs`. -/
theorem lucasMultinom_append {s t : ℂ} (us vs : List ℂ) {n : ℕ}
    (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) :
    lucasMultinom s t (us ++ vs) n =
      ∑ k ∈ Finset.range (n + 1),
        lucasBinom s (-t) n k * lucasMultinom s t us k * lucasMultinom s t vs (n - k) := by
  induction us generalizing n with
  | nil =>
    rw [List.nil_append, Finset.sum_range_succ']
    have hrest :
        ∑ k ∈ Finset.range n,
            lucasBinom s (-t) n (k + 1) * lucasMultinom s t [] (k + 1) *
              lucasMultinom s t vs (n - (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [lucasMultinom_nil]
      simp
    rw [hrest, zero_add, lucasMultinom_zero, lucasBinom_zero_right (hreg n le_rfl)]
    simp
  | cons u us ih =>
    rw [List.cons_append, lucasMultinom_cons]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
            lucasBinom s (-t) n k * u ^ k.choose 2 * lucasMultinom s t (us ++ vs) (n - k) =
          ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
            lucasBinom s (-t) n (k + j) *
              (lucasBinom s (-t) (k + j) k * u ^ k.choose 2 * lucasMultinom s t us j) *
              lucasMultinom s t vs (n - (k + j)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ih (fun m hm ↦ hreg m (by omega)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjnk : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hkj : k + j ≤ n := by omega
      have hsub : n - k - j = n - (k + j) := by omega
      have hbin :
          lucasBinom s (-t) n k * lucasBinom s (-t) (n - k) j =
            lucasBinom s (-t) n (k + j) * lucasBinom s (-t) (k + j) k := by
        rw [lucasBinom_def, lucasBinom_def, lucasBinom_def, lucasBinom_def]
        simp only [hkn, hjnk, hkj, Nat.le_add_right, ↓reduceIte, hsub, Nat.add_sub_cancel_left]
        have hfk := hreg k (by omega)
        have hfj := hreg j (by omega)
        have hfnk := hreg (n - k) (by omega)
        have hfkj := hreg (k + j) (by omega)
        have hfnkj := hreg (n - (k + j)) (by omega)
        field_simp [hfk, hfj, hfnk, hfkj, hfnkj]
      rw [hsub]
      calc
        lucasBinom s (-t) n k * u ^ k.choose 2 *
            (lucasBinom s (-t) (n - k) j * lucasMultinom s t us j *
              lucasMultinom s t vs (n - (k + j)))
          = (lucasBinom s (-t) n k * lucasBinom s (-t) (n - k) j) *
              u ^ k.choose 2 * lucasMultinom s t us j * lucasMultinom s t vs (n - (k + j)) := by
            ring
        _ = lucasBinom s (-t) n (k + j) *
              (lucasBinom s (-t) (k + j) k * u ^ k.choose 2 * lucasMultinom s t us j) *
              lucasMultinom s t vs (n - (k + j)) := by
            rw [hbin]
            ring
    rw [hstep]
    symm
    have hrhs :
        ∑ m ∈ Finset.range (n + 1),
            lucasBinom s (-t) n m * lucasMultinom s t (u :: us) m *
              lucasMultinom s t vs (n - m) =
          ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
            lucasBinom s (-t) n m *
              (lucasBinom s (-t) m k * u ^ k.choose 2 * lucasMultinom s t us (m - k)) *
              lucasMultinom s t vs (n - m) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [lucasMultinom_cons, Finset.mul_sum, Finset.sum_mul]
    rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ ↦ ⟨p.2, p.1 - p.2⟩)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun q hq ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · rcases p₁ with ⟨m₁, k₁⟩
      rcases p₂ with ⟨m₂, k₂⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Sigma.mk.inj_iff, heq_eq_eq] at hp₁ hp₂ heq ⊢
      rcases heq with ⟨rfl, hsub⟩
      omega
    · rcases q with ⟨k, j⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨k + j, k⟩, ?_, by simp⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
      simp [hadd]

/-- Explicit multinomial closed-form expansion for `lucasMultinom`: for `u : Fin m → ℂ` and
`∀ r ≤ n, lucasFactorial s (-t) r ≠ 0`, `lucasMultinom s t (List.ofFn u) n` equals the sum over
multi-indices `k ∈ Finset.Nat.antidiagonalTuple m n` (`∑ i, k i = n`) of
`({n}_{s,t}! / ∏ i, {k i}_{s,t}!) * ∏ i, u i ^ ((k i).choose 2)`. -/
theorem lucasMultinom_eq_sum_antidiagonalTuple {s t : ℂ} {m n : ℕ}
    (hreg : ∀ r, r ≤ n → lucasFactorial s (-t) r ≠ 0) (u : Fin m → ℂ) :
    lucasMultinom s t (List.ofFn u) n =
      ∑ k ∈ Finset.Nat.antidiagonalTuple m n,
        (lucasFactorial s (-t) n / ∏ i : Fin m, lucasFactorial s (-t) (k i)) *
          ∏ i : Fin m, u i ^ ((k i).choose 2) := by
  induction m generalizing n with
  | zero =>
    rw [List.ofFn_zero]
    rcases n with _ | d
    · simp [Finset.Nat.antidiagonalTuple_zero_zero]
    · simp [Finset.Nat.antidiagonalTuple_zero_succ, lucasMultinom_nil]
  | succ m ih =>
    rw [List.ofFn_succ, lucasMultinom_cons]
    have hstep :
        ∑ a ∈ Finset.range (n + 1),
            lucasBinom s (-t) n a * u 0 ^ (a.choose 2) *
              lucasMultinom s t (List.ofFn (fun i : Fin m ↦ u i.succ)) (n - a) =
          ∑ a ∈ Finset.range (n + 1),
            ∑ k' ∈ Finset.Nat.antidiagonalTuple m (n - a),
              (lucasFactorial s (-t) n /
                  (lucasFactorial s (-t) a * ∏ i : Fin m, lucasFactorial s (-t) (k' i))) *
                (u 0 ^ (a.choose 2) * ∏ i : Fin m, u i.succ ^ ((k' i).choose 2)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [ih (fun r hr ↦ hreg r (by omega)) (fun i ↦ u i.succ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      have hsum_k' : ∑ i : Fin m, k' i = n - a := Finset.Nat.mem_antidiagonalTuple.mp hk'
      rw [lucasBinom_def]
      simp only [han, ↓reduceIte]
      have hfa := hreg a han
      have hfna := hreg (n - a) (by omega)
      have hprod_ne : ∏ i : Fin m, lucasFactorial s (-t) (k' i) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        have hki : k' i ≤ n - a := by
          rw [← hsum_k']
          exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k' j)) (Finset.mem_univ i)
        exact hreg (k' i) (by omega)
      field_simp [hfa, hfna, hprod_ne]
    rw [hstep, Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun k _ ↦ ⟨k 0, Fin.tail k⟩)
      (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      (fun p hp ↦ ?_)
      (fun k hk ↦ ?_)
    · have hk_sum := Finset.Nat.mem_antidiagonalTuple.mp hk
      have hk0 : k 0 ≤ n := by
        rw [← hk_sum, Fin.sum_univ_succ]
        exact Nat.le_add_right _ _
      have htail : ∑ i : Fin m, Fin.tail k i = n - k 0 := by
        have h := hk_sum
        rw [Fin.sum_univ_succ] at h
        dsimp [Fin.tail]
        omega
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
      exact ⟨Nat.lt_succ_of_le hk0, htail⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨h0, htail⟩
      funext i
      induction i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun htail j
    · rcases p with ⟨a, k'⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hp
      refine ⟨Fin.cons a k', ?_, ?_⟩
      · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · ext
        · simp
        · simp [Fin.tail_cons]
    · rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      rfl

/-- Reversing the parameter list preserves `lucasMultinom`:
`lucasMultinom s t us.reverse n = lucasMultinom s t us n`. -/
theorem lucasMultinom_reverse {s t : ℂ} (us : List ℂ) {n : ℕ}
    (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) :
    lucasMultinom s t us.reverse n = lucasMultinom s t us n := by
  induction us generalizing n with
  | nil => simp
  | cons u us ih =>
    rw [List.reverse_cons, lucasMultinom_append _ _ hreg, lucasMultinom_cons]
    rw [← Finset.sum_range_reflect
      (fun k ↦ lucasBinom s (-t) n k * lucasMultinom s t us.reverse k *
        lucasMultinom s t [u] (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - 1 - k = n - k := by omega
    rw [hsub, Nat.sub_sub_self hkn, lucasBinom_sub_self s (-t) hkn,
      lucasMultinom_singleton (hreg k hkn) u, ih (fun m hm ↦ hreg m (by omega))]
    ring

/-- Left-associated triple decomposition for `\overline{3}_{(u₁, u₂, u₃)}^{(n)}`:
`lucasMultinom s t [u₃, u₂, u₁] n` equals
`(\overline{2}_{(u₁, u₂)} ⊕_{1, u₃} 1)_{s,t}^{(n)}`. -/
theorem lucasMultinom_triple_left (s t : ℂ) (n : ℕ) (u₁ u₂ u₃ : ℂ) :
    lucasMultinom s t [u₃, u₂, u₁] n =
      ∑ k ∈ Finset.range (n + 1),
        lucasBinom s (-t) n k * u₃ ^ (k.choose 2) * lucasMultinom s t [u₂, u₁] (n - k) := by
  rw [lucasMultinom_cons]

/-- Right-associated triple decomposition for `\overline{3}_{(u₁, u₂, u₃)}^{(n)}`:
`lucasMultinom s t [u₃, u₂, u₁] n` equals
`(1 ⊕_{u₁, 1} \overline{2}_{(u₂, u₃)})_{s,t}^{(n)}`. -/
theorem lucasMultinom_triple {s t : ℂ} {n : ℕ}
    (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) (u₁ u₂ u₃ : ℂ) :
    lucasMultinom s t [u₃, u₂, u₁] n =
      ∑ k ∈ Finset.range (n + 1),
        lucasBinom s (-t) n k * u₁ ^ (n - k).choose 2 * lucasMultinom s t [u₃, u₂] k := by
  have happ := lucasMultinom_append [u₃, u₂] [u₁] hreg
  simp only [List.cons_append, List.nil_append] at happ
  rw [happ]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [lucasMultinom_singleton (hreg (n - k) (by omega)) u₁]
  ring

/-- Two-sided triple identity: both `( \overline{2}_{(u₁, u₂)} ⊕_{1, u₃} 1 )_{s,t}^{(n)}`
and `( 1 ⊕_{u₁, 1} \overline{2}_{(u₂, u₃)} )_{s,t}^{(n)}` equal each other and equal
`lucasMultinom s t [u₃, u₂, u₁] n`. -/
theorem lucasMultinom_triple_eq {s t : ℂ} {n : ℕ}
    (hreg : ∀ m, m ≤ n → lucasFactorial s (-t) m ≠ 0) (u₁ u₂ u₃ : ℂ) :
    (∑ k ∈ Finset.range (n + 1),
        lucasBinom s (-t) n k * u₃ ^ (k.choose 2) * lucasMultinom s t [u₂, u₁] (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        lucasBinom s (-t) n k * u₁ ^ (n - k).choose 2 * lucasMultinom s t [u₃, u₂] k := by
  rw [← lucasMultinom_triple_left s t n u₁ u₂ u₃, lucasMultinom_triple hreg u₁ u₂ u₃]

end DeformedMultinomial

/-! ### 5. Lucas-Exponential Generating Function & Cauchy-Product Convolution -/

section LucasSeqExp

/-- General Lucas-exponential power series `∑' n : ℕ, a n * (z ^ n / lucasFactorial s (-t) n)`. -/
noncomputable def lucasSeqExp (s t : ℂ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, a n * (z ^ n / lucasFactorial s (-t) n)

/-- Definitional formula for `lucasSeqExp`. -/
theorem lucasSeqExp_def (s t : ℂ) (a : ℕ → ℂ) (z : ℂ) :
    lucasSeqExp s t a z = ∑' n : ℕ, a n * (z ^ n / lucasFactorial s (-t) n) := by
  unfold lucasSeqExp
  rfl

/-- Cauchy-product identity for `lucasSeqExp`: when both series are norm-summable and
`RegularLucasParams s t` holds, `lucasSeqExp s t a x * lucasSeqExp s t b y` equals the
binomial-convolved Lucas-exponential series at `1`. -/
theorem lucasSeqExp_mul_lucasSeqExp {s t : ℂ} (hreg : RegularLucasParams s t)
    {a b : ℕ → ℂ} {x y : ℂ}
    (ha : Summable fun n : ℕ ↦ ‖a n * (x ^ n / lucasFactorial s (-t) n)‖)
    (hb : Summable fun n : ℕ ↦ ‖b n * (y ^ n / lucasFactorial s (-t) n)‖) :
    lucasSeqExp s t a x * lucasSeqExp s t b y =
      lucasSeqExp s t
        (fun n ↦
          ∑ k ∈ Finset.range (n + 1),
            lucasBinom s (-t) n k * a (n - k) * b k * x ^ (n - k) * y ^ k) 1 := by
  have hfac : ∀ n : ℕ, lucasFactorial s (-t) n ≠ 0 :=
    (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp hreg
  rw [lucasSeqExp_def, lucasSeqExp_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hb, lucasSeqExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [← Finset.sum_range_reflect
    (fun k ↦ a k * (x ^ k / lucasFactorial s (-t) k) *
      (b (n - k) * (y ^ (n - k) / lucasFactorial s (-t) (n - k)))) (n + 1)]
  simp only [one_pow, one_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, Nat.sub_sub_self hkn, lucasBinom_def]
  simp only [hkn, ↓reduceIte]
  have hfk : lucasFactorial s (-t) k ≠ 0 := hfac k
  have hfnk : lucasFactorial s (-t) (n - k) ≠ 0 := hfac (n - k)
  have hfn : lucasFactorial s (-t) n ≠ 0 := hfac n
  field_simp [hfk, hfnk, hfn]

end LucasSeqExp

end Papers.arxiv_2601_15272
