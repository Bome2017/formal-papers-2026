module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Pratsiovytyi, O. P. Makarchuk, S. P.
   Ratushniak, "An analogue of the Gauss-Kuzmin problem for continued A2-fractions",
   arXiv:2606.03229 (v1), https://arxiv.org/abs/2606.03229. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03229.ShiftPreimage
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Differential Properties of $f_n(x) = 2\lambda(T^{-n}([1/2, x]))$

Formalization of Section 3 (through Lemma 12 / `lema6`) of Pratsiovytyi, Makarchuk, and Ratushniak
(`arXiv:2606.03229v1`):

- **Distribution function $f_n(x)$**: $f_n(x) = 2\lambda(T^{-n}([1/2, x])) = F_n(1/2, x)$
  (Remark 7 / `rem`), its explicit rational series representation, and its two-branch functional
  recurrence $f_{n+1}(x) = f_n(1) - f_n(\frac{1}{1/2 + x}) + f_n(2/3) - f_n(\frac{1}{1 + x})$
  (Lemma 8 / `lemma:basic`).
- **First and second derivatives on $I = [1/2, 1]$**: Exact series formulas for $f_n'(x)$ and
  $f_n''(x)$ via `derivWithin` on $I$, uniform density bounds
  $\frac{60/7}{(x+1)(x+2)} \le f_n'(x) \le \frac{21/2}{(x+1)(x+2)}$ for $n \ge 2$
  (Lemma 9 / `lema3`), and uniform second-derivative bound $|f_n''(x)| \le \frac{33}{8}$ for
  $n \ge 2$ (Lemma 10 / `lema4`).
- **Perron-Frobenius transfer operator**: General $n$-step iteration formula for sequences
  satisfying $w_{n+1}(x) = w_n(\frac{1}{1/2 + x})(1/2 + x)^{-2} + w_n(\frac{1}{1 + x})(1 + x)^{-2}$
  (Lemma 11 / `lema5`), and invariance of the envelope $\frac{t}{(1+x)(2+x)} \le f_k'(x) \le
  \frac{T}{(1+x)(2+x)}$ under $k \mapsto k + 1$ (Lemma 12 / `lema6`).

## Main declarations

- `a2DistFunc`, `a2DistFunc_eq_a2PreimageMeasure`: Remark 7 (`rem`).
- `a2DistFunc_eq_sum`, `a2DistFunc_half`, `a2DistFunc_one`.
- `a2DistFunc_succ`: Lemma 8 (`lemma:basic`).
- `derivWithin_a2DistFunc_eq_sum`, `derivWithin_a2DistFunc_bounds`: Lemma 9 (`lema3`) for $n \ge 2$.
- `secondDerivWithin_a2DistFunc_eq_sum`, `abs_secondDerivWithin_a2DistFunc_le`: Lemma 10 (`lema4`)
  for $n \ge 2$.
- `transfer_operator_iterate`: Lemma 11 (`lema5`).
- `derivWithin_a2DistFunc_invariant_bounds`: Lemma 12 (`lema6`).

## Source correspondence

- `PMR_2026.tex`, Section 3 (lines 331–460).

## Formalization Notes

- In `PMR_2026.tex`, Lemma 9 (`lema3`, line 354) and Lemma 10 (`lema4`, line 384) state bounds
  for all $n \in \mathbb{N}$ by invoking Theorem 6 (`lema2`) and $q_n / q_{n-1} \in [5/6, 3]$,
  both of which hold for $n \ge 2$. At $n = 0$, $f_0'(1/2) = 2 < \frac{60/7}{(3/2)(5/2)} = 16/7$;
  at $n = 1$, $f_1'(1) = 25/18 < \frac{60/7}{6} = 10/7$ and $|f_1''(1/2)| = 140/27 > 33/8$.
- Lemma 8 (`lemma:basic`, line 338) is stated in the source for $n > 1$ (`n ≥ 2`), and holds
  more generally for all $n \in \mathbb{N}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_03229

/-! ### Distribution Function $f_n(x)$ and Its Functional Recurrence -/

/-- Scaled distribution function $f_n(x) = 2\lambda(T^{-n}([1/2, x]))$ (line 332 of
`PMR_2026.tex`). -/
noncomputable def a2DistFunc (n : ℕ) (x : ℝ) : ℝ :=
  2 * volume.real (a2ShiftPreimage n (Icc (1 / 2) x))

/-- **Remark 7 (`rem`)** (lines 333–336 of `PMR_2026.tex`):
For all $x \in I$ and $n \in \mathbb{N}$, $f_n(x) = F_n(1/2, x)$. -/
theorem a2DistFunc_eq_a2PreimageMeasure (n : ℕ) (x : ℝ) :
    a2DistFunc n x = a2PreimageMeasure n (1 / 2) x := rfl

/-- Connection to the sublevel set $E_n(x)$: $f_n(x) = 2\lambda(E_n(x))$ for $x \in I$. -/
theorem a2DistFunc_eq_sublevel (n : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    a2DistFunc n x = 2 * volume.real (a2SublevelSet n x) := by
  rw [a2DistFunc, a2SublevelSet_eq_a2ShiftPreimage n hx]

/-- Boundary value $f_n(1/2) = 0$. -/
theorem a2DistFunc_half (n : ℕ) : a2DistFunc n (1 / 2) = 0 := by
  rw [a2DistFunc_eq_a2PreimageMeasure, a2PreimageMeasure_eq_sum n le_rfl (by norm_num) le_rfl]
  simp

/-- Boundary value $f_n(1) = 1$. -/
theorem a2DistFunc_one (n : ℕ) : a2DistFunc n 1 = 1 := by
  have hpre : a2ShiftPreimage n (Icc (1 / 2 : ℝ) 1) = a2UnitInterval := by
    ext u
    rw [a2ShiftPreimage_iff]
    exact ⟨fun ⟨hu, _⟩ ↦ hu, fun hu ↦ ⟨hu, iterate_a2Shift_mem_a2UnitInterval n hu⟩⟩
  rw [a2DistFunc, hpre, a2UnitInterval_def, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- Smooth rational representative of $f_n(x)$ defined on all of $\mathbb{R}$ (and matching
$f_n(x)$ on $I = [1/2, 1]$). -/
noncomputable def a2DistSmooth (n : ℕ) (x : ℝ) : ℝ :=
  ∑ u : Fin n → Bool,
    (2 * x - 1) / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
      (a2Den (a2Word u) + x * a2PrevDen (a2Word u)))

/-- Explicit rational series formula for $f_n(x)$ on $I = [1/2, 1]$ (line 359 of
`PMR_2026.tex`). -/
theorem a2DistFunc_eq_sum (n : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    a2DistFunc n x = a2DistSmooth n x := by
  rw [a2DistFunc_eq_a2PreimageMeasure, a2PreimageMeasure_eq_sum n le_rfl hx.2 hx.1, a2DistSmooth]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- `a2DistFunc n` and `a2DistSmooth n` agree on $I = [1/2, 1]$. -/
theorem eqOn_a2DistFunc_a2DistSmooth (n : ℕ) :
    EqOn (a2DistFunc n) (a2DistSmooth n) a2UnitInterval :=
  fun _ hx ↦ a2DistFunc_eq_sum n hx

/-- Auxiliary map $x \mapsto \frac{1}{1/2 + x}$ maps $I = [1/2, 1]$ into $I$. -/
theorem inv_half_add_mem_a2UnitInterval {x : ℝ} (hx : x ∈ a2UnitInterval) :
    1 / (1 / 2 + x) ∈ a2UnitInterval := by
  refine ⟨?_, ?_⟩
  · rw [one_div_le_one_div (by norm_num) (by linarith [hx.1])]
    linarith [hx.2]
  · rw [div_le_one (by linarith [hx.1])]
    linarith [hx.1]

/-- Auxiliary map $x \mapsto \frac{1}{1 + x}$ maps $I = [1/2, 1]$ into $I$. -/
theorem inv_one_add_mem_a2UnitInterval {x : ℝ} (hx : x ∈ a2UnitInterval) :
    1 / (1 + x) ∈ a2UnitInterval := by
  refine ⟨?_, ?_⟩
  · rw [one_div_le_one_div (by norm_num) (by linarith [hx.1])]
    linarith [hx.2]
  · rw [div_le_one (by linarith [hx.1])]
    linarith [hx.1]

/-- **Lemma 8 (`lemma:basic`)** (lines 337–342 of `PMR_2026.tex`):
For every $n \in \mathbb{N}$ and every $x \in I$,
$f_{n+1}(x) = f_n(1) - f_n\left(\frac{1}{1/2 + x}\right) + f_n\left(\frac{2}{3}\right) -
f_n\left(\frac{1}{1 + x}\right)$. -/
theorem a2DistFunc_succ (n : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    a2DistFunc (n + 1) x =
      a2DistFunc n 1 - a2DistFunc n (1 / (1 / 2 + x)) +
        a2DistFunc n (2 / 3) - a2DistFunc n (1 / (1 + x)) := by
  have h1 := inv_half_add_mem_a2UnitInterval hx
  have h2 := inv_one_add_mem_a2UnitInterval hx
  have h23_le : 1 / (1 + x) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)]
    linarith [hx.1]
  rw [a2DistFunc_eq_a2PreimageMeasure,
    a2PreimageMeasure_succ n le_rfl hx.2 hx.1,
    show (1 / (1 / 2 + 1 / 2 : ℝ)) = 1 by norm_num,
    show (1 / (1 + 1 / 2 : ℝ)) = 2 / 3 by norm_num,
    a2PreimageMeasure_eq_sub n h1.1 h1.2,
    a2PreimageMeasure_eq_sub n h2.1 h23_le]
  simp only [a2DistFunc_eq_a2PreimageMeasure]
  ring

/-! ### First and Second Derivatives of $f_n$ on $I = [1/2, 1]$ -/

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    {f f' : ι → ℝ → ℝ} {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun t : ℝ ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    have ha_deriv := h a (Finset.mem_insert_self a s)
    have hs_deriv := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hsum := ha_deriv.add hs_deriv
    convert hsum using 1
    · ext t
      exact Finset.sum_insert ha
    · exact Finset.sum_insert ha

/-- Derivative of the smooth rational representative `a2DistSmooth n` at any $x > 0$
(line 390 of `PMR_2026.tex`). -/
theorem hasDerivAt_a2DistSmooth (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (a2DistSmooth n)
      (∑ u : Fin n → Bool,
        2 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2) x := by
  unfold a2DistSmooth
  refine hasDerivAt_finset_sum (Finset.univ : Finset (Fin n → Bool))
    (f := fun (u : Fin n → Bool) (t : ℝ) ↦
      (2 * t - 1) / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
        (a2Den (a2Word u) + t * a2PrevDen (a2Word u))))
    (f' := fun (u : Fin n → Bool) (t : ℝ) ↦
      2 / (a2Den (a2Word u) + t * a2PrevDen (a2Word u)) ^ 2) fun u _ ↦ ?_
  have hw : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
  have hq : 0 < a2Den (a2Word u) := a2Den_pos hw
  have hqp : 0 ≤ a2PrevDen (a2Word u) := a2PrevDen_nonneg hw
  set q : ℝ := a2Den (a2Word u)
  set qp : ℝ := a2PrevDen (a2Word u)
  set c : ℝ := q + (1 / 2 : ℝ) * qp
  have hc : 0 < c := by dsimp [c]; linarith
  have hqx : 0 < q + x * qp := by linarith [mul_nonneg hx.le hqp]
  have hden_ne : c * (q + x * qp) ≠ 0 := (mul_pos hc hqx).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ c * (q + t * qp)) (c * qp) x := by
    simpa using (((hasDerivAt_id x).mul_const qp).const_add q).const_mul c
  have hquot := hnum.div hden hden_ne
  convert hquot using 1
  have hc_def : c = q + (1 / 2 : ℝ) * qp := rfl
  rw [hc_def]
  field_simp [hc.ne', hqx.ne']
  ring

/-- `deriv (a2DistSmooth n) x` for any $x > 0$. -/
theorem deriv_a2DistSmooth (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (a2DistSmooth n) x =
      ∑ u : Fin n → Bool,
        2 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2 :=
  (hasDerivAt_a2DistSmooth n hx).deriv

/-- Exact rational series formula for the within-$I$ derivative $f_n'(x)$ on $I = [1/2, 1]$
(line 390 of `PMR_2026.tex`). -/
theorem derivWithin_a2DistFunc_eq_sum (n : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    derivWithin (a2DistFunc n) a2UnitInterval x =
      ∑ u : Fin n → Bool,
        2 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2 := by
  have hud : UniqueDiffOn ℝ a2UnitInterval := uniqueDiffOn_Icc (by norm_num)
  have hx_pos : 0 < x := by linarith [hx.1]
  rw [derivWithin_congr (eqOn_a2DistFunc_a2DistSmooth n) (a2DistFunc_eq_sum n hx),
    (hasDerivAt_a2DistSmooth n hx_pos).differentiableAt.derivWithin (hud x hx),
    deriv_a2DistSmooth n hx_pos]

/-- **Lemma 9 (`lema3`)** (lines 351–356 of `PMR_2026.tex`):
For every $n \ge 2$ and every $x \in I$,
$\frac{\frac{60}{7}}{(x + 1)(x + 2)} \le f_n'(x) \le \frac{\frac{21}{2}}{(x + 1)(x + 2)}$.
(Note: $n \ge 2$ is required so that $q_n / q_{n-1} \in [5/6, 3]$ holds.) -/
theorem derivWithin_a2DistFunc_bounds {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    (60 / 7 : ℝ) / ((x + 1) * (x + 2)) ≤ derivWithin (a2DistFunc n) a2UnitInterval x ∧
      derivWithin (a2DistFunc n) a2UnitInterval x ≤ (21 / 2 : ℝ) / ((x + 1) * (x + 2)) := by
  rw [derivWithin_a2DistFunc_eq_sum n hx]
  have hx_pos : 0 < x := by linarith [hx.1]
  -- Intermediate bound: (32/3)/((x + 5/6)(x + 3)) ≤ f_n'(x) ≤ (77/6)/((x + 3)(x + 5/6))
  have hmid_lo : (32 / 3 : ℝ) / ((x + 5 / 6) * (x + 3)) ≤
      ∑ u : Fin n → Bool,
        2 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2 := by
    calc (32 / 3 : ℝ) / ((x + 5 / 6) * (x + 3))
        = ((32 / 3 : ℝ) / ((x + 5 / 6) * (x + 3))) *
            (∑ u : Fin n → Bool, 1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
              (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
          rw [sum_a2Cylinder_weight_eq_one n, mul_one]
      _ = ∑ u : Fin n → Bool,
            ((32 / 3 : ℝ) / ((x + 5 / 6) * (x + 3))) *
              (1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
                (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ u : Fin n → Bool,
            2 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hlen : 2 ≤ (a2Word u).length := by rwa [a2Word_length]
          have hne_nil : a2Word u ≠ [] := by
            intro hnil
            have := congr_arg List.length hnil
            simp at this
            omega
          have hw_a2 : ∀ a ∈ a2Word u, IsA2Digit a := fun a ha ↦ isA2Digit_mem_a2Word u ha
          have hw_pos : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
          obtain ⟨hz_lo, hz_hi⟩ := five_sixths_le_a2Den_div_a2PrevDen_and_le_three hlen hw_a2
          have hq : 0 < a2Den (a2Word u) := a2Den_pos hw_pos
          have hqp : 0 < a2PrevDen (a2Word u) := a2PrevDen_pos hne_nil hw_pos
          have hq_lo : (5 / 6 : ℝ) * a2PrevDen (a2Word u) ≤ a2Den (a2Word u) :=
            (le_div_iff₀ hqp).mp hz_lo
          have hq_hi : a2Den (a2Word u) ≤ 3 * a2PrevDen (a2Word u) :=
            (div_le_iff₀ hqp).mp hz_hi
          set q : ℝ := a2Den (a2Word u)
          set qp : ℝ := a2PrevDen (a2Word u)
          have hqx : 0 < q + x * qp := by linarith [mul_nonneg hx_pos.le hqp.le]
          have hW1 : 0 < q + (1 / 2 : ℝ) * qp := by linarith
          have hW2 : 0 < q + qp := by linarith
          have hd1 : 0 < (x + 5 / 6) * (x + 3) := by positivity
          have hd2 : 0 < (q + (1 / 2 : ℝ) * qp) * (q + qp) := mul_pos hW1 hW2
          have hd3 : 0 < (q + x * qp) ^ 2 := sq_pos_of_pos hqx
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
          have h1 : (4 / 3 : ℝ) * (q + x * qp) ≤ (x + 5 / 6) * (q + (1 / 2 : ℝ) * qp) := by
            nlinarith [hx.1, hx.2]
          have h2 : (4 : ℝ) * (q + x * qp) ≤ (x + 3) * (q + qp) := by
            nlinarith [hx.1, hx.2]
          have h1_nn : 0 ≤ (4 / 3 : ℝ) * (q + x * qp) := by positivity
          have h2_nn : 0 ≤ (4 : ℝ) * (q + x * qp) := by positivity
          have hprod := mul_le_mul h1 h2 h2_nn (by positivity)
          linarith
  have hmid_hi :
      (∑ u : Fin n → Bool,
        2 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2) ≤
      (77 / 6 : ℝ) / ((x + 3) * (x + 5 / 6)) := by
    calc (∑ u : Fin n → Bool,
          2 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2)
        ≤ ∑ u : Fin n → Bool,
            ((77 / 6 : ℝ) / ((x + 3) * (x + 5 / 6))) *
              (1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
                (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hlen : 2 ≤ (a2Word u).length := by rwa [a2Word_length]
          have hne_nil : a2Word u ≠ [] := by
            intro hnil
            have := congr_arg List.length hnil
            simp at this
            omega
          have hw_a2 : ∀ a ∈ a2Word u, IsA2Digit a := fun a ha ↦ isA2Digit_mem_a2Word u ha
          have hw_pos : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
          obtain ⟨hz_lo, hz_hi⟩ := five_sixths_le_a2Den_div_a2PrevDen_and_le_three hlen hw_a2
          have hq : 0 < a2Den (a2Word u) := a2Den_pos hw_pos
          have hqp : 0 < a2PrevDen (a2Word u) := a2PrevDen_pos hne_nil hw_pos
          have hq_lo : (5 / 6 : ℝ) * a2PrevDen (a2Word u) ≤ a2Den (a2Word u) :=
            (le_div_iff₀ hqp).mp hz_lo
          have hq_hi : a2Den (a2Word u) ≤ 3 * a2PrevDen (a2Word u) :=
            (div_le_iff₀ hqp).mp hz_hi
          set q : ℝ := a2Den (a2Word u)
          set qp : ℝ := a2PrevDen (a2Word u)
          have hqx : 0 < q + x * qp := by linarith [mul_nonneg hx_pos.le hqp.le]
          have hW1 : 0 < q + (1 / 2 : ℝ) * qp := by linarith
          have hW2 : 0 < q + qp := by linarith
          have hd1 : 0 < (x + 3) * (x + 5 / 6) := by positivity
          have hd2 : 0 < (q + (1 / 2 : ℝ) * qp) * (q + qp) := mul_pos hW1 hW2
          have hd3 : 0 < (q + x * qp) ^ 2 := sq_pos_of_pos hqx
          rw [div_mul_div_comm, div_le_div_iff₀ hd3 (mul_pos hd1 hd2)]
          have h1 : (x + 3) * (q + (1 / 2 : ℝ) * qp) ≤ (7 / 2 : ℝ) * (q + x * qp) := by
            nlinarith [hx.1, hx.2]
          have h2 : (x + 5 / 6) * (q + qp) ≤ (11 / 6 : ℝ) * (q + x * qp) := by
            nlinarith [hx.1, hx.2]
          have h1_nn : 0 ≤ (x + 3) * (q + (1 / 2 : ℝ) * qp) := by positivity
          have h2_nn : 0 ≤ (x + 5 / 6) * (q + qp) := by positivity
          have hprod := mul_le_mul h1 h2 h2_nn (by positivity)
          linarith
      _ = ((77 / 6 : ℝ) / ((x + 3) * (x + 5 / 6))) *
            (∑ u : Fin n → Bool, 1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
              (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
          rw [Finset.mul_sum]
      _ = (77 / 6 : ℝ) / ((x + 3) * (x + 5 / 6)) := by
          rw [sum_a2Cylinder_weight_eq_one n, mul_one]
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hmid_lo
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hx.1, hx.2]
  · refine le_trans hmid_hi ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hx.1, hx.2]

/-- Second derivative of the smooth rational representative `a2DistSmooth n` at any $x > 0$
(line 394 of `PMR_2026.tex`). -/
theorem hasDerivAt_deriv_a2DistSmooth (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (a2DistSmooth n))
      (∑ u : Fin n → Bool,
        -4 * a2PrevDen (a2Word u) /
          (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 3) x := by
  have heq : EqOn (deriv (a2DistSmooth n))
      (fun t : ℝ ↦ ∑ u ∈ (Finset.univ : Finset (Fin n → Bool)),
        2 / (a2Den (a2Word u) + t * a2PrevDen (a2Word u)) ^ 2) (Ioi 0) :=
    fun _ ht ↦ deriv_a2DistSmooth n ht
  have hnhds : Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ u ∈ (Finset.univ : Finset (Fin n → Bool)),
        2 / (a2Den (a2Word u) + t * a2PrevDen (a2Word u)) ^ 2)
      (∑ u ∈ (Finset.univ : Finset (Fin n → Bool)),
        -4 * a2PrevDen (a2Word u) /
          (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 3) x := by
    refine hasDerivAt_finset_sum (Finset.univ : Finset (Fin n → Bool))
      (f := fun (u : Fin n → Bool) (t : ℝ) ↦
        2 / (a2Den (a2Word u) + t * a2PrevDen (a2Word u)) ^ 2)
      (f' := fun (u : Fin n → Bool) (t : ℝ) ↦
        -4 * a2PrevDen (a2Word u) /
          (a2Den (a2Word u) + t * a2PrevDen (a2Word u)) ^ 3) fun u _ ↦ ?_
    have hw : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
    have hq : 0 < a2Den (a2Word u) := a2Den_pos hw
    have hqp : 0 ≤ a2PrevDen (a2Word u) := a2PrevDen_nonneg hw
    set q : ℝ := a2Den (a2Word u)
    set qp : ℝ := a2PrevDen (a2Word u)
    have hqx : 0 < q + x * qp := by linarith [mul_nonneg hx.le hqp]
    have hlin : HasDerivAt (fun t : ℝ ↦ q + t * qp) qp x := by
      simpa using ((hasDerivAt_id x).mul_const qp).const_add q
    have hsq : HasDerivAt (fun t : ℝ ↦ (q + t * qp) ^ 2) (2 * (q + x * qp) * qp) x := by
      convert hlin.pow 2 using 1
      norm_num
    have hquot := (hasDerivAt_const x (2 : ℝ)).div hsq (sq_pos_of_pos hqx).ne'
    convert hquot using 1
    field_simp [hqx.ne']
    ring
  exact hsum.congr_of_eventuallyEq
    (EventuallyEq.filter_mono (heq.eventuallyEq_of_mem hnhds) le_rfl)

/-- Exact rational series formula for the within-$I$ second derivative $f_n''(x)$ on $I = [1/2, 1]$
(line 394 of `PMR_2026.tex`). -/
theorem secondDerivWithin_a2DistFunc_eq_sum (n : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    derivWithin (derivWithin (a2DistFunc n) a2UnitInterval) a2UnitInterval x =
      ∑ u : Fin n → Bool,
        -4 * a2PrevDen (a2Word u) /
          (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 3 := by
  have hud : UniqueDiffOn ℝ a2UnitInterval := uniqueDiffOn_Icc (by norm_num)
  have hx_pos : 0 < x := by linarith [hx.1]
  have heqOn : EqOn (derivWithin (a2DistFunc n) a2UnitInterval) (deriv (a2DistSmooth n))
      a2UnitInterval := by
    intro y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    rw [derivWithin_congr (eqOn_a2DistFunc_a2DistSmooth n) (a2DistFunc_eq_sum n hy),
      (hasDerivAt_a2DistSmooth n hy_pos).differentiableAt.derivWithin (hud y hy)]
  rw [derivWithin_congr heqOn (heqOn hx),
    (hasDerivAt_deriv_a2DistSmooth n hx_pos).differentiableAt.derivWithin (hud x hx),
    (hasDerivAt_deriv_a2DistSmooth n hx_pos).deriv]

/-- **Lemma 10 (`lema4`)** (lines 382–385 of `PMR_2026.tex`):
For every $n \ge 2$ and every $x \in I$, $|f_n''(x)| \le \frac{33}{8}$.
(Note: $n \ge 2$ is required so that $q_n / q_{n-1} \in [5/6, 3]$ holds.) -/
theorem abs_secondDerivWithin_a2DistFunc_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ a2UnitInterval) :
    |derivWithin (derivWithin (a2DistFunc n) a2UnitInterval) a2UnitInterval x| ≤ 33 / 8 := by
  rw [secondDerivWithin_a2DistFunc_eq_sum n hx]
  have hx_pos : 0 < x := by linarith [hx.1]
  calc |∑ u : Fin n → Bool,
        -4 * a2PrevDen (a2Word u) /
          (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 3|
      ≤ ∑ u : Fin n → Bool,
          |-4 * a2PrevDen (a2Word u) /
            (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 3| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : Fin n → Bool,
          (33 / 8 : ℝ) *
            (1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
              (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hlen : 2 ≤ (a2Word u).length := by rwa [a2Word_length]
        have hne_nil : a2Word u ≠ [] := by
          intro hnil
          have := congr_arg List.length hnil
          simp at this
          omega
        have hw_a2 : ∀ a ∈ a2Word u, IsA2Digit a := fun a ha ↦ isA2Digit_mem_a2Word u ha
        have hw_pos : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
        obtain ⟨hz_lo, _⟩ := five_sixths_le_a2Den_div_a2PrevDen_and_le_three hlen hw_a2
        have hq : 0 < a2Den (a2Word u) := a2Den_pos hw_pos
        have hqp : 0 < a2PrevDen (a2Word u) := a2PrevDen_pos hne_nil hw_pos
        have hq_lo : (5 / 6 : ℝ) * a2PrevDen (a2Word u) ≤ a2Den (a2Word u) :=
          (le_div_iff₀ hqp).mp hz_lo
        set q : ℝ := a2Den (a2Word u)
        set qp : ℝ := a2PrevDen (a2Word u)
        have hqx : 0 < q + x * qp := by linarith [mul_nonneg hx_pos.le hqp.le]
        have hqhalf : 0 < q + (1 / 2 : ℝ) * qp := by linarith
        have hqone : 0 < q + qp := by linarith
        have habs : |-4 * qp / (q + x * qp) ^ 3| = 4 * qp / (q + x * qp) ^ 3 := by
          rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos hqp, abs_of_pos (pow_pos hqx 3)]
        rw [habs]
        have hstep1 : 4 * qp / (q + x * qp) ^ 3 ≤ 4 * qp / (q + (1 / 2 : ℝ) * qp) ^ 3 := by
          refine div_le_div_of_nonneg_left (by positivity) (pow_pos hqhalf 3) ?_
          exact pow_le_pow_left₀ hqhalf.le (by nlinarith [hx.1, hqp.le]) 3
        refine hstep1.trans ?_
        rw [div_mul_div_comm, mul_one,
          div_le_div_iff₀ (pow_pos hqhalf 3) (mul_pos (by norm_num) (mul_pos hqhalf hqone))]
        -- Equivalent to 33 * (q - (5/6) * qp)^2 + 56 * qp * (q - (5/6) * qp) ≥ 0
        have hsq : 0 ≤ (q - (5 / 6 : ℝ) * qp) ^ 2 := sq_nonneg _
        have hlin_nn : 0 ≤ qp * (q - (5 / 6 : ℝ) * qp) := mul_nonneg hqp.le (by linarith)
        nlinarith
    _ = (33 / 8 : ℝ) *
          (∑ u : Fin n → Bool, 1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
            (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
        rw [← Finset.mul_sum]
    _ = 33 / 8 := by
        rw [sum_a2Cylinder_weight_eq_one n, mul_one]

/-! ### Perron-Frobenius Transfer Operator Iteration and Invariant Envelope -/

/-- **Lemma 11 (`lema5`)** (lines 410–419 of `PMR_2026.tex`):
If a sequence of functions $(w_n)$ satisfies the transfer recurrence
$w_{n+1}(x) = w_n\left(\frac{1}{1/2 + x}\right)\frac{1}{(1/2 + x)^2} +
w_n\left(\frac{1}{1 + x}\right)\frac{1}{(1 + x)^2}$
for all $n \in \mathbb{N}$ and all $x \in I$, then for all $n, m \in \mathbb{N}$ and all $x \in I$,
$w_{n+m}(x) = \sum_{(\alpha_1, \dots, \alpha_n) \in A_2^n}
w_m\left(\frac{p_n + x p_{n-1}}{q_n + x q_{n-1}}\right)\frac{1}{(q_n + x q_{n-1})^2}$. -/
theorem transfer_operator_iterate {w : ℕ → ℝ → ℝ}
    (hrec : ∀ (n : ℕ) {x : ℝ}, x ∈ a2UnitInterval →
      w (n + 1) x =
        w n (1 / (1 / 2 + x)) * (1 / (1 / 2 + x) ^ 2) +
          w n (1 / (1 + x)) * (1 / (1 + x) ^ 2))
    (n m : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    w (n + m) x =
      ∑ u : Fin n → Bool,
        w m ((a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
          (a2Den (a2Word u) + x * a2PrevDen (a2Word u))) *
          (1 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2) := by
  induction n generalizing x with
  | zero =>
    simp [a2Word_zero]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega,
      hrec (k + m) hx,
      ih (inv_half_add_mem_a2UnitInterval hx),
      ih (inv_one_add_mem_a2UnitInterval hx)]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_bool]
    conv_rhs => rw [Finset.sum_add_distrib, add_comm, ← Finset.sum_add_distrib]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have hword : ∀ b : Bool, a2Word (Fin.snoc v b) = a2Word v ++ [a2Digit b] := by
      intro b
      rw [a2Word_succ_append]
      simp [Fin.init_snoc]
    rw [hword false, hword true]
    simp only [a2Digit_false, a2Digit_true, a2Num_append_singleton, a2PrevNum_append_singleton,
      a2Den_append_singleton, a2PrevDen_append_singleton]
    set p : ℝ := a2Num (a2Word v)
    set pp : ℝ := a2PrevNum (a2Word v)
    set q : ℝ := a2Den (a2Word v)
    set qp : ℝ := a2PrevDen (a2Word v)
    have hq : 0 < q := a2Den_pos fun a ha ↦ pos_mem_a2Word v ha
    have hqp : 0 ≤ qp := a2PrevDen_nonneg fun a ha ↦ pos_mem_a2Word v ha
    have hx_pos : 0 < x := by linarith [hx.1]
    have hstep : ∀ {d : ℝ}, 0 < d →
        w m ((p + (1 / (d + x)) * pp) / (q + (1 / (d + x)) * qp)) *
            (1 / (q + (1 / (d + x)) * qp) ^ 2) * (1 / (d + x) ^ 2) =
          w m ((p * d + pp + x * p) / (q * d + qp + x * q)) *
            (1 / (q * d + qp + x * q) ^ 2) := by
      intro d hd
      have hdx : d + x ≠ 0 := by linarith
      have hqd : 0 < q * d := mul_pos hq hd
      have hxq : 0 < x * q := mul_pos hx_pos hq
      have hbig : q * d + qp + x * q ≠ 0 := by linarith
      have hfrac : (p + (1 / (d + x)) * pp) / (q + (1 / (d + x)) * qp) =
          (p * d + pp + x * p) / (q * d + qp + x * q) := by
        field_simp [hdx, hbig]
        ring
      have hden : (1 / (q + (1 / (d + x)) * qp) ^ 2) * (1 / (d + x) ^ 2) =
          1 / (q * d + qp + x * q) ^ 2 := by
        field_simp [hdx, hbig]
        ring
      rw [hfrac, mul_assoc, hden]
    rw [hstep (by norm_num : (0 : ℝ) < 1 / 2), hstep (by norm_num : (0 : ℝ) < 1)]

/-- Transfer recurrence for $f_n'(x)$ on $I = [1/2, 1]$ (line 493 of `PMR_2026.tex`):
$f_{n+1}'(x) = f_n'\left(\frac{1}{1/2 + x}\right)\frac{1}{(1/2 + x)^2} +
f_n'\left(\frac{1}{1 + x}\right)\frac{1}{(1 + x)^2}$. -/
theorem derivWithin_a2DistFunc_succ (n : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    derivWithin (a2DistFunc (n + 1)) a2UnitInterval x =
      derivWithin (a2DistFunc n) a2UnitInterval (1 / (1 / 2 + x)) * (1 / (1 / 2 + x) ^ 2) +
        derivWithin (a2DistFunc n) a2UnitInterval (1 / (1 + x)) * (1 / (1 + x) ^ 2) := by
  rw [derivWithin_a2DistFunc_eq_sum (n + 1) hx,
    derivWithin_a2DistFunc_eq_sum n (inv_half_add_mem_a2UnitInterval hx),
    derivWithin_a2DistFunc_eq_sum n (inv_one_add_mem_a2UnitInterval hx)]
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_bool]
  conv_lhs => rw [Finset.sum_add_distrib, add_comm, ← Finset.sum_add_distrib]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hword : ∀ b : Bool, a2Word (Fin.snoc v b) = a2Word v ++ [a2Digit b] := by
    intro b
    rw [a2Word_succ_append]
    simp [Fin.init_snoc]
  rw [hword false, hword true]
  simp only [a2Digit_false, a2Digit_true, a2Den_append_singleton, a2PrevDen_append_singleton]
  set q : ℝ := a2Den (a2Word v)
  set qp : ℝ := a2PrevDen (a2Word v)
  have hq : 0 < q := a2Den_pos fun a ha ↦ pos_mem_a2Word v ha
  have hqp : 0 ≤ qp := a2PrevDen_nonneg fun a ha ↦ pos_mem_a2Word v ha
  have hx_pos : 0 < x := by linarith [hx.1]
  have hstep : ∀ {d : ℝ}, 0 < d →
      2 / (q * d + qp + x * q) ^ 2 =
        (2 / (q + (1 / (d + x)) * qp) ^ 2) * (1 / (d + x) ^ 2) := by
    intro d hd
    have hdx : d + x ≠ 0 := by linarith
    have hqd : 0 < q * d := mul_pos hq hd
    have hxq : 0 < x * q := mul_pos hx_pos hq
    have hbig : q * d + qp + x * q ≠ 0 := by linarith
    field_simp [hdx, hbig]
    ring
  rw [hstep (by norm_num : (0 : ℝ) < 1 / 2), hstep (by norm_num : (0 : ℝ) < 1)]

/-- Stationary density kernel identity under the $A_2$ transfer operator (lines 456–458 and
497–501 of `PMR_2026.tex`):
$\frac{C}{(x + 1)(x + 2)} =
\frac{C}{(\frac{1}{1/2 + x} + 1)(\frac{1}{1/2 + x} + 2)}\frac{1}{(1/2 + x)^2} +
\frac{C}{(\frac{1}{1 + x} + 1)(\frac{1}{1 + x} + 2)}\frac{1}{(1 + x)^2}$. -/
theorem stationary_kernel_transfer (C x : ℝ) (hx : x ∈ a2UnitInterval) :
    C / ((x + 1) * (x + 2)) =
      (C / ((1 / (1 / 2 + x) + 1) * (1 / (1 / 2 + x) + 2))) * (1 / (1 / 2 + x) ^ 2) +
        (C / ((1 / (1 + x) + 1) * (1 / (1 + x) + 2))) * (1 / (1 + x) ^ 2) := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx1 : 1 / 2 + x ≠ 0 := by linarith
  have hx1' : 1 + x * 2 ≠ 0 := by linarith
  have hx2 : 1 + x ≠ 0 := by linarith
  have ha : (1 / (1 / 2 + x) + 1) * (1 / (1 / 2 + x) + 2) * (1 / 2 + x) ^ 2 =
      2 * (x + 1) * (x + 3 / 2) := by
    field_simp [hx1, hx1']
    ring
  have hb : (1 / (1 + x) + 1) * (1 / (1 + x) + 2) * (1 + x) ^ 2 =
      2 * (x + 3 / 2) * (x + 2) := by
    field_simp [hx2]
    ring
  rw [div_mul_div_comm, mul_one, ha, div_mul_div_comm, mul_one, hb]
  have hd1 : 2 * (x + 1) * (x + 3 / 2) ≠ 0 := by positivity
  have hd2 : 2 * (x + 3 / 2) * (x + 2) ≠ 0 := by positivity
  have hd0 : (x + 1) * (x + 2) ≠ 0 := by positivity
  rw [div_add_div _ _ hd1 hd2, div_eq_div_iff hd0 (mul_ne_zero hd1 hd2)]
  ring

/-- **Lemma 12 (`lema6`)** (lines 440–447 of `PMR_2026.tex`):
If for some constants $t, T \in \mathbb{R}$ and $k \in \mathbb{N}$ one has
$\frac{t}{(1 + x)(2 + x)} \le f_k'(x) \le \frac{T}{(1 + x)(2 + x)}$ for all $x \in I$,
then the same bounds hold for $f_{k+1}'(x)$ for all $x \in I$.
(Holds for arbitrary real $t, T \in \mathbb{R}$, generalizing $t, T \ge 0$.) -/
theorem derivWithin_a2DistFunc_invariant_bounds {t T : ℝ} {k : ℕ}
    (hk : ∀ x ∈ a2UnitInterval,
      t / ((1 + x) * (2 + x)) ≤ derivWithin (a2DistFunc k) a2UnitInterval x ∧
        derivWithin (a2DistFunc k) a2UnitInterval x ≤ T / ((1 + x) * (2 + x)))
    {x : ℝ} (hx : x ∈ a2UnitInterval) :
    t / ((1 + x) * (2 + x)) ≤ derivWithin (a2DistFunc (k + 1)) a2UnitInterval x ∧
      derivWithin (a2DistFunc (k + 1)) a2UnitInterval x ≤ T / ((1 + x) * (2 + x)) := by
  have h1 := inv_half_add_mem_a2UnitInterval hx
  have h2 := inv_one_add_mem_a2UnitInterval hx
  obtain ⟨h1_lo, h1_hi⟩ := hk _ h1
  obtain ⟨h2_lo, h2_hi⟩ := hk _ h2
  have hw1 : 0 ≤ 1 / (1 / 2 + x) ^ 2 := by positivity
  have hw2 : 0 ≤ 1 / (1 + x) ^ 2 := by positivity
  rw [derivWithin_a2DistFunc_succ k hx]
  have hker_t : t / ((1 + x) * (2 + x)) =
      (t / ((1 + 1 / (1 / 2 + x)) * (2 + 1 / (1 / 2 + x)))) * (1 / (1 / 2 + x) ^ 2) +
        (t / ((1 + 1 / (1 + x)) * (2 + 1 / (1 + x)))) * (1 / (1 + x) ^ 2) := by
    convert stationary_kernel_transfer t x hx using 1 <;> ring_nf
  have hker_T : T / ((1 + x) * (2 + x)) =
      (T / ((1 + 1 / (1 / 2 + x)) * (2 + 1 / (1 / 2 + x)))) * (1 / (1 / 2 + x) ^ 2) +
        (T / ((1 + 1 / (1 + x)) * (2 + 1 / (1 + x)))) * (1 / (1 + x) ^ 2) := by
    convert stationary_kernel_transfer T x hx using 1 <;> ring_nf
  refine ⟨?_, ?_⟩
  · rw [hker_t]
    exact add_le_add (mul_le_mul_of_nonneg_right h1_lo hw1) (mul_le_mul_of_nonneg_right h2_lo hw2)
  · rw [hker_T]
    exact add_le_add (mul_le_mul_of_nonneg_right h1_hi hw1) (mul_le_mul_of_nonneg_right h2_hi hw2)

/-- Iterated invariance of the envelope $\frac{t}{(x + 1)(x + 2)} \le f_k'(x) \le
\frac{T}{(x + 1)(x + 2)}$ for all $n \ge k$ (iterated **Lemma 12**). -/
theorem derivWithin_a2DistFunc_invariant_bounds_add {t T : ℝ} {k : ℕ}
    (hk : ∀ x ∈ a2UnitInterval,
      t / ((x + 1) * (x + 2)) ≤ derivWithin (a2DistFunc k) a2UnitInterval x ∧
        derivWithin (a2DistFunc k) a2UnitInterval x ≤ T / ((x + 1) * (x + 2)))
    (m : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    t / ((x + 1) * (x + 2)) ≤ derivWithin (a2DistFunc (k + m)) a2UnitInterval x ∧
      derivWithin (a2DistFunc (k + m)) a2UnitInterval x ≤ T / ((x + 1) * (x + 2)) := by
  induction m generalizing x with
  | zero => simpa using hk x hx
  | succ r ih =>
    rw [show k + (r + 1) = (k + r) + 1 by omega]
    have hcomm : ∀ y : ℝ, (y + 1) * (y + 2) = (1 + y) * (2 + y) := fun y ↦ by ring
    have ih' : ∀ y ∈ a2UnitInterval,
        t / ((1 + y) * (2 + y)) ≤ derivWithin (a2DistFunc (k + r)) a2UnitInterval y ∧
          derivWithin (a2DistFunc (k + r)) a2UnitInterval y ≤ T / ((1 + y) * (2 + y)) := by
      intro y hy
      simpa only [hcomm] using ih hy
    have hstep := derivWithin_a2DistFunc_invariant_bounds ih' hx
    simpa only [hcomm] using hstep

end Papers.arxiv_2606_03229
