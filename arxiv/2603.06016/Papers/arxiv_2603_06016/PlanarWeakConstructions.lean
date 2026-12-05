module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06016.PlanarConstructions

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Construction B Coupled Continued-Fraction Sequences and Product Bounds

Formalizes the coupled continued-fraction sequences $a_k, b_k$ (Equation (6) of
`arXiv:2603.06016v1`), the interleaved denominator sequence $d_n$ satisfying $d_{2k} = q_k$ and
$d_{2k+1} = s_k$, the Pell-transition and super-exponential denominator bounds $d_{n-1}^\beta <
d_n < 2 d_{n-1}^\beta$, the sequence of candidate lattice vectors $(\mathbf{w}_n)_{n \in
\mathbb{N}}$, and the uniform product lower and upper bounds $\Pi(\mathbf{y}) \gtrsim
\|\mathbf{y}\|^{(1-\beta^2)/2}$ on $\Gamma_{\theta,\eta} \setminus \{\mathbf{0}\}$ and
$\Pi(\mathbf{w}_n) \lesssim \|\mathbf{w}_n\|^{(1-\beta^2)/2}$, under standard Lean axioms.
Successive hyperbolic minima classification and the two-dimensional spectra live in
`PlanarWeakSpectrum.lean`.

## Main declarations

* `Papers.arxiv_2603_06016.weakCFDigitsA`, `Papers.arxiv_2603_06016.weakCFDigitsB`,
  `Papers.arxiv_2603_06016.weakCFTheta`, `Papers.arxiv_2603_06016.weakCFEta`: coupled
  partial-quotient sequences $(a_k), (b_k)$ and continued-fraction reals $\theta, \eta$.
* `Papers.arxiv_2603_06016.weakCFCombinedDen`, `Papers.arxiv_2603_06016.cfDen_weakCFDigitsA`,
  `Papers.arxiv_2603_06016.cfDen_weakCFDigitsB`,
  `Papers.arxiv_2603_06016.weakCFCombinedDen_succ_rpow_bounds`: interleaved denominator sequence
  $d_n$ with $d_{2k} = q_k$, $d_{2k+1} = s_k$, and $d_{n-1}^\beta < d_n < 2 d_{n-1}^\beta$.
* `Papers.arxiv_2603_06016.weakCFVecA`, `Papers.arxiv_2603_06016.weakCFVecB`,
  `Papers.arxiv_2603_06016.weakCFSeqVec`: interleaved candidate lattice vectors in
  $\Gamma_{\theta,\eta}$.
* `Papers.arxiv_2603_06016.weakCF_product_lower_all`,
  `Papers.arxiv_2603_06016.weakCF_upper_on_seqVec`: coordinate geometric mean lower and upper
  bounds for $\beta > 1$.

## Source correspondence

* Section 7, Equation (6)
  and Construction B sequence estimates, lines 1118--1139 of Oleg N. German, *On the spectrum of
  Diophantine exponents of lattices*, `arXiv:2603.06016v1`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_06016

/-! ### Coupled continued-fraction sequences $a_k, b_k$ and interleaved state $d_n$ -/

/-- State `(d_{n-4}, d_{n-3}, d_{n-2}, d_{n-1}, d_n, c_n)` for the interleaved denominator
recurrence `d_{2k} = q_k`, `d_{2k+1} = s_k` of Equation (6). -/
noncomputable def weakCFSeqStep (β : ℝ) : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => (0, 0, 0, 1, 1, 1)
  | 1 => (0, 0, 1, 1, 1, 1)
  | 2 => (0, 1, 1, 1, 2, 2)
  | 3 =>
    let b1 : ℤ := ⌊(2 : ℝ) ^ β⌋ + 1
    (1, 1, 1, 2, b1, b1)
  | n + 4 =>
    let st := weakCFSeqStep β (n + 3)
    let dm4 := st.2.1
    let dm3 := st.2.2.1
    let dm2 := st.2.2.2.1
    let dm1 := st.2.2.2.2.1
    let cn : ℤ := ⌊(((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ))⌋ + 1
    let dn : ℤ := cn * dm2 + dm4
    (dm4, dm3, dm2, dm1, dn, cn)

/-- The interleaved denominator sequence $d_{2k} = q_k$, $d_{2k+1} = s_k$. -/
noncomputable def weakCFCombinedDen (β : ℝ) (n : ℕ) : ℤ :=
  (weakCFSeqStep β n).2.2.2.2.1

/-- The interleaved partial quotient sequence $c_0 = 1, c_1 = 1, c_2 = 2, c_3 = \lfloor 2^\beta
\rfloor + 1$, and $c_n = \lfloor (d_{n-1}^\beta - d_{n-4}) / d_{n-2} \rfloor + 1$ for $n \ge 4$. -/
noncomputable def weakCFCombinedDigit (β : ℝ) (n : ℕ) : ℤ :=
  (weakCFSeqStep β n).2.2.2.2.2

/-- Partial quotients $a_k$ for $\theta = [a_0; a_1, \ldots]$ in Construction B. -/
noncomputable def weakCFDigitsA (β : ℝ) (k : ℕ) : ℤ :=
  if k = 0 then 1 else if k = 1 then 2 else weakCFCombinedDigit β (2 * k)

/-- Partial quotients $b_k$ for $\eta = [b_0; b_1, \ldots]$ in Construction B. -/
noncomputable def weakCFDigitsB (β : ℝ) (k : ℕ) : ℤ :=
  if k = 0 then 1 else weakCFCombinedDigit β (2 * k + 1)

/-- The first parameter $\theta = [a_0; a_1, \ldots]$ in Construction B. -/
noncomputable def weakCFTheta (β : ℝ) : ℝ :=
  cfReal (weakCFDigitsA β)

/-- The second parameter $\eta = [b_0; b_1, \ldots]$ in Construction B. -/
noncomputable def weakCFEta (β : ℝ) : ℝ :=
  cfReal (weakCFDigitsB β)

theorem weakCFTheta_def (β : ℝ) : weakCFTheta β = cfReal (weakCFDigitsA β) := rfl

theorem weakCFEta_def (β : ℝ) : weakCFEta β = cfReal (weakCFDigitsB β) := rfl

@[simp, grind =]
theorem weakCFDigitsA_zero (β : ℝ) : weakCFDigitsA β 0 = 1 := rfl

@[simp, grind =]
theorem weakCFDigitsA_one (β : ℝ) : weakCFDigitsA β 1 = 2 := rfl

theorem weakCFDigitsA_add_two (β : ℝ) (k : ℕ) :
    weakCFDigitsA β (k + 2) = weakCFCombinedDigit β (2 * (k + 2)) := rfl

@[simp, grind =]
theorem weakCFDigitsB_zero (β : ℝ) : weakCFDigitsB β 0 = 1 := rfl

theorem weakCFDigitsB_succ (β : ℝ) (k : ℕ) :
    weakCFDigitsB β (k + 1) = weakCFCombinedDigit β (2 * (k + 1) + 1) := rfl

private theorem weakCFSeqStep_add_five (β : ℝ) (n : ℕ) :
    weakCFSeqStep β (n + 5) =
      let st := weakCFSeqStep β (n + 4)
      let dm4 := st.2.1
      let dm3 := st.2.2.1
      let dm2 := st.2.2.2.1
      let dm1 := st.2.2.2.2.1
      let cn : ℤ := ⌊(((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ))⌋ + 1
      let dn : ℤ := cn * dm2 + dm4
      (dm4, dm3, dm2, dm1, dn, cn) := rfl

private theorem weakCFSeqStep_shift (β : ℝ) : ∀ n : ℕ,
    (weakCFSeqStep β (n + 4)).1 = weakCFCombinedDen β n ∧
      (weakCFSeqStep β (n + 4)).2.1 = weakCFCombinedDen β (n + 1) ∧
      (weakCFSeqStep β (n + 4)).2.2.1 = weakCFCombinedDen β (n + 2) ∧
      (weakCFSeqStep β (n + 4)).2.2.2.1 = weakCFCombinedDen β (n + 3) := by
  intro n
  induction n with
  | zero =>
    dsimp [weakCFSeqStep, weakCFCombinedDen]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨_, h1, h2, h3⟩
    have hst := weakCFSeqStep_add_five β n
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hst]; exact h1
    · rw [hst]; exact h2
    · rw [hst]; exact h3
    · rw [hst]; rfl

private theorem weakCFCombinedDen_zero (β : ℝ) : weakCFCombinedDen β 0 = 1 := rfl
private theorem weakCFCombinedDen_one (β : ℝ) : weakCFCombinedDen β 1 = 1 := rfl
private theorem weakCFCombinedDen_two (β : ℝ) : weakCFCombinedDen β 2 = 2 := rfl

private theorem weakCFCombinedDen_three (β : ℝ) :
    weakCFCombinedDen β 3 = ⌊(2 : ℝ) ^ β⌋ + 1 := rfl

private theorem weakCFCombinedDigit_three (β : ℝ) :
    weakCFCombinedDigit β 3 = ⌊(2 : ℝ) ^ β⌋ + 1 := rfl

private theorem weakCFCombinedDigit_add_four (β : ℝ) (n : ℕ) :
    weakCFCombinedDigit β (n + 4) =
      ⌊(((weakCFCombinedDen β (n + 3) : ℝ) ^ β - (weakCFCombinedDen β n : ℝ)) /
        (weakCFCombinedDen β (n + 2) : ℝ))⌋ + 1 := by
  cases n with
  | zero => rfl
  | succ m =>
    obtain ⟨_, h1, _, h3⟩ := weakCFSeqStep_shift β m
    have hst := weakCFSeqStep_add_five β m
    dsimp [weakCFCombinedDigit]
    rw [hst]
    dsimp
    rw [h1, h3]
    rfl

private theorem weakCFCombinedDen_add_four (β : ℝ) (n : ℕ) :
    weakCFCombinedDen β (n + 4) =
      weakCFCombinedDigit β (n + 4) * weakCFCombinedDen β (n + 2) +
        weakCFCombinedDen β n := by
  cases n with
  | zero => rfl
  | succ m =>
    obtain ⟨_, h1, _, h3⟩ := weakCFSeqStep_shift β m
    have hst := weakCFSeqStep_add_five β m
    dsimp [weakCFCombinedDen]
    rw [hst]
    dsimp
    rw [h1, h3, weakCFCombinedDigit_add_four]
    rfl

private theorem cfDenStep_weakCFDigitsA (β : ℝ) (k : ℕ) :
    (cfDenStep (weakCFDigitsA β) k).2 = weakCFCombinedDen β (2 * k) ∧
      (k ≥ 1 → (cfDenStep (weakCFDigitsA β) k).1 = weakCFCombinedDen β (2 * k - 2)) := by
  induction k with
  | zero => exact ⟨rfl, fun h ↦ by omega⟩
  | succ k ih =>
    rcases k with _ | k
    · exact ⟨by
        change weakCFDigitsA β 1 * 1 + 0 = 2
        rw [weakCFDigitsA_one]; ring,
        fun _ ↦ rfl⟩
    · have hprev1 := ih.1
      have hprev0 := ih.2 (by omega)
      have hfst : (cfDenStep (weakCFDigitsA β) (k + 2)).1 = weakCFCombinedDen β (2 * k + 2) := by
        change (cfDenStep (weakCFDigitsA β) (k + 1)).2 = _
        simpa [Nat.mul_add] using hprev1
      have hsnd : (cfDenStep (weakCFDigitsA β) (k + 2)).2 = weakCFCombinedDen β (2 * k + 4) := by
        change weakCFDigitsA β (k + 2) * (cfDenStep (weakCFDigitsA β) (k + 1)).2 +
            (cfDenStep (weakCFDigitsA β) (k + 1)).1 = _
        rw [weakCFDigitsA_add_two, hprev1, hprev0]
        simpa [Nat.mul_add] using (weakCFCombinedDen_add_four β (2 * k)).symm
      exact ⟨by simpa [Nat.mul_add] using hsnd, fun _ ↦ by simpa [Nat.mul_add] using hfst⟩

private theorem cfDenStep_weakCFDigitsB (β : ℝ) (k : ℕ) :
    (cfDenStep (weakCFDigitsB β) k).2 = weakCFCombinedDen β (2 * k + 1) ∧
      (k ≥ 1 → (cfDenStep (weakCFDigitsB β) k).1 = weakCFCombinedDen β (2 * k - 1)) := by
  induction k with
  | zero => exact ⟨rfl, fun h ↦ by omega⟩
  | succ k ih =>
    rcases k with _ | k
    · exact ⟨by
        change weakCFDigitsB β 1 * 1 + 0 = weakCFCombinedDen β 3
        rw [weakCFDigitsB_succ, weakCFCombinedDigit_three, weakCFCombinedDen_three]
        ring,
        fun _ ↦ rfl⟩
    · have hprev1 := ih.1
      have hprev0 := ih.2 (by omega)
      have hfst : (cfDenStep (weakCFDigitsB β) (k + 2)).1 = weakCFCombinedDen β (2 * k + 3) := by
        change (cfDenStep (weakCFDigitsB β) (k + 1)).2 = _
        simpa [Nat.mul_add] using hprev1
      have hsnd : (cfDenStep (weakCFDigitsB β) (k + 2)).2 = weakCFCombinedDen β (2 * k + 5) := by
        change weakCFDigitsB β (k + 2) * (cfDenStep (weakCFDigitsB β) (k + 1)).2 +
            (cfDenStep (weakCFDigitsB β) (k + 1)).1 = _
        rw [weakCFDigitsB_succ, hprev1, hprev0]
        simpa [Nat.mul_add] using (weakCFCombinedDen_add_four β (2 * k + 1)).symm
      exact ⟨by simpa [Nat.mul_add] using hsnd, fun _ ↦ by simpa [Nat.mul_add] using hfst⟩

theorem cfDen_weakCFDigitsA (β : ℝ) (k : ℕ) :
    cfDen (weakCFDigitsA β) k = weakCFCombinedDen β (2 * k) :=
  (cfDenStep_weakCFDigitsA β k).1

theorem cfDen_weakCFDigitsB (β : ℝ) (k : ℕ) :
    cfDen (weakCFDigitsB β) k = weakCFCombinedDen β (2 * k + 1) :=
  (cfDenStep_weakCFDigitsB β k).1

/-! ### Pell-transition and rational ratio invariant $d_n \ge \frac{7}{5} d_{n-1}$ -/

/-- Exact Pell sequence with $p_0 = 1, p_1 = 1, p_2 = 2, p_3 = 3, p_n = 2 p_{n-2} + p_{n-4}$ for
$n \ge 4$. -/
private def pellInterleaved : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | n + 4 => 2 * pellInterleaved (n + 2) + pellInterleaved n

private theorem pellInterleaved_bounds : ∀ m : ℕ,
    7 * pellInterleaved (2 * m + 2) ≤ 5 * pellInterleaved (2 * m + 3) ∧
      2 * pellInterleaved (2 * m + 3) ≤ 3 * pellInterleaved (2 * m + 2) ∧
      pellInterleaved (2 * m + 4) = pellInterleaved (2 * m + 3) + pellInterleaved (2 * m + 2) ∧
      pellInterleaved (2 * m + 5) =
        pellInterleaved (2 * m + 3) + 2 * pellInterleaved (2 * m + 2) := by
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨h75, h23, hq, hp⟩
    have hq_next : pellInterleaved (2 * m + 6) =
        pellInterleaved (2 * m + 5) + pellInterleaved (2 * m + 4) := by
      rw [show (2 * m + 6 : ℕ) = (2 * m + 2) + 4 by omega, pellInterleaved,
        show (2 * m + 2) + 2 = 2 * m + 4 by omega]
      omega
    have hp_next : pellInterleaved (2 * m + 7) =
        pellInterleaved (2 * m + 5) + 2 * pellInterleaved (2 * m + 4) := by
      rw [show (2 * m + 7 : ℕ) = (2 * m + 3) + 4 by omega, pellInterleaved,
        show (2 * m + 3) + 2 = 2 * m + 5 by omega]
      omega
    have he1 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    have he2 : 2 * (m + 1) + 3 = 2 * m + 5 := by omega
    have he3 : 2 * (m + 1) + 4 = 2 * m + 6 := by omega
    have he4 : 2 * (m + 1) + 5 = 2 * m + 7 := by omega
    rw [he1, he2, he3, he4]
    refine ⟨?_, ?_, hq_next, hp_next⟩ <;> omega

private theorem pellInterleaved_ratio_ge (n : ℕ) (hn : 2 ≤ n) :
    7 * pellInterleaved (n - 1) ≤ 5 * pellInterleaved n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | _ | m
    · omega
    · decide
    · obtain ⟨h75, _, hq, _⟩ := pellInterleaved_bounds m
      rw [show 2 * (m + 2) = 2 * m + 4 by omega, show 2 * m + 4 - 1 = 2 * m + 3 by omega, hq]
      omega
  · rcases m with _ | m
    · omega
    · obtain ⟨h75, _, _, _⟩ := pellInterleaved_bounds m
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * m + 3 - 1 = 2 * m + 2 by omega]
      exact h75

private theorem pellInterleaved_sum_step (n : ℕ) (hn : 4 ≤ n) :
    pellInterleaved (n - 1) + pellInterleaved (n - 3) ≤ pellInterleaved n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | _ | m
    · omega
    · omega
    · obtain ⟨_, _, hq, _⟩ := pellInterleaved_bounds m
      rw [show 2 * (m + 2) = 2 * m + 4 by omega,
        show 2 * m + 4 - 1 = 2 * m + 3 by omega,
        show 2 * m + 4 - 3 = 2 * m + 1 by omega, hq]
      rcases m with _ | m
      · decide
      · obtain ⟨h75', _, hq', hp'⟩ := pellInterleaved_bounds m
        have h3 : pellInterleaved (2 * (m + 1) + 3) = pellInterleaved (2 * m + 5) :=
          congrArg pellInterleaved (by omega)
        have h2 : pellInterleaved (2 * (m + 1) + 2) = pellInterleaved (2 * m + 4) :=
          congrArg pellInterleaved (by omega)
        have h1 : pellInterleaved (2 * (m + 1) + 1) = pellInterleaved (2 * m + 3) :=
          congrArg pellInterleaved (by omega)
        omega
  · rcases m with _ | _ | m
    · omega
    · decide
    · obtain ⟨_, _, hq, hp⟩ := pellInterleaved_bounds m
      rw [show 2 * (m + 2) + 1 = 2 * m + 5 by omega,
        show 2 * m + 5 - 1 = 2 * m + 4 by omega,
        show 2 * m + 5 - 3 = 2 * m + 2 by omega, hp, hq]
      omega

private theorem weakCFCombinedDen_eq_pell_of_digits {β : ℝ}
    (hc3 : weakCFCombinedDigit β 3 = 3) (n : ℕ)
    (hc_rest : ∀ j, 4 ≤ j → j ≤ n → weakCFCombinedDigit β j = 2) :
    weakCFCombinedDen β n = pellInterleaved n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · rfl
    · rfl
    · rfl
    · rw [weakCFCombinedDen_three, ← weakCFCombinedDigit_three β, hc3]; rfl
    · rw [weakCFCombinedDen_add_four, hc_rest (m + 4) (by omega) le_rfl,
        ih (m + 2) (by omega) (fun j hj1 hj2 ↦ hc_rest j hj1 (by omega)),
        ih m (by omega) (fun j hj1 hj2 ↦ hc_rest j hj1 (by omega))]
      rfl

private theorem weakCF_step_bounds_core {β : ℝ} (hβ : 1 < β) {dm4 dm2 dm1 : ℤ}
    (hdm4 : 1 ≤ dm4) (hdm2 : 2 ≤ dm2) (hdm2_lt : dm2 < dm1)
    (hsum : (dm2 : ℝ) + (dm4 : ℝ) ≤ (dm1 : ℝ) ^ β) :
    let cn : ℤ := ⌊(((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ))⌋ + 1
    let dn : ℤ := cn * dm2 + dm4
    2 ≤ cn ∧ 1 ≤ dn ∧ (dm1 : ℝ) ^ β < (dn : ℝ) ∧
      (dn : ℝ) < 2 * (dm1 : ℝ) ^ β ∧ dm1 < dn := by
  intro cn dn
  have hdm2_pos : (0 : ℝ) < dm2 := by positivity
  have hdm1_gt1 : (1 : ℝ) < dm1 := by
    have : 1 < dm1 := by omega
    exact_mod_cast this
  have hdm1_rpow : (dm1 : ℝ) < (dm1 : ℝ) ^ β := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hdm1_gt1 hβ
  have hquot : (1 : ℝ) ≤ ((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ) := by
    rw [le_div_iff₀ hdm2_pos]; linarith
  have hfl1 : (1 : ℤ) ≤ ⌊(((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ))⌋ :=
    Int.le_floor.mpr (by simpa using hquot)
  have hcn2 : 2 ≤ cn := by dsimp [cn]; omega
  have hdn1 : 1 ≤ dn := by dsimp [dn]; nlinarith
  have hdn_gt : (dm1 : ℝ) ^ β < (dn : ℝ) := by
    have hlt_z : (((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ)) <
        ((⌊(((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ))⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      exact Int.lt_floor_add_one _
    have hlt : (((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ)) < (cn : ℝ) := hlt_z
    have hmul := (div_lt_iff₀ hdm2_pos).mp hlt
    dsimp [dn]; push_cast; linarith
  have hdn_lt : (dn : ℝ) < 2 * (dm1 : ℝ) ^ β := by
    have hle : ((cn : ℝ) - 1) ≤ ((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ) := by
      dsimp [cn]; push_cast; rw [add_sub_cancel_right]; exact Int.floor_le _
    have hmul := (le_div_iff₀ hdm2_pos).mp hle
    have hdm2_rpow : (dm2 : ℝ) < (dm1 : ℝ) ^ β :=
      (by exact_mod_cast hdm2_lt : (dm2 : ℝ) < dm1).trans hdm1_rpow
    dsimp [dn]; push_cast; linarith
  have hdm1_lt : dm1 < dn := by exact_mod_cast hdm1_rpow.trans hdn_gt
  exact ⟨hcn2, hdn1, hdn_gt, hdn_lt, hdm1_lt⟩

private theorem weakCF_nonpell_sum_le {β : ℝ} {dm4 dm3 dm2 dm1 : ℤ}
    (h43 : (dm4 : ℝ) ≤ dm3) (h32 : (dm3 : ℝ) ≤ (5 / 7 : ℝ) * dm2)
    (h21 : (dm2 : ℝ) ≤ (5 / 7 : ℝ) * dm1)
    (hpow : (7 / 5 : ℝ) ≤ (dm1 : ℝ) ^ (β - 1)) (hdm1_pos : (0 : ℝ) < dm1) :
    (dm2 : ℝ) + (dm4 : ℝ) ≤ (dm1 : ℝ) ^ β := by
  have hdm1_ge : (7 / 5 : ℝ) * dm1 ≤ (dm1 : ℝ) ^ β := by
    have hsplit : (dm1 : ℝ) ^ β = (dm1 : ℝ) ^ (β - 1) * dm1 := by
      rw [← Real.rpow_add_one hdm1_pos.ne']; ring_nf
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hpow hdm1_pos.le
  linarith

private theorem weakCF_nonpell_pow_step {β : ℝ} (hβ : 1 < β) {dm1 dn : ℤ}
    (hdm1 : (0 : ℝ) ≤ dm1) (hlt : dm1 < dn) (hpow : (7 / 5 : ℝ) ≤ (dm1 : ℝ) ^ (β - 1)) :
    (7 / 5 : ℝ) ≤ (dn : ℝ) ^ (β - 1) :=
  hpow.trans (Real.rpow_le_rpow hdm1 (by exact_mod_cast hlt.le) (sub_pos.mpr hβ).le)

private theorem weakCF_pell_exit_pow {β : ℝ} (hβ : 1 < β) (m : ℕ)
    (hc3 : weakCFCombinedDigit β 3 = 3)
    (hc_rest : ∀ j, 4 ≤ j → j ≤ m + 3 → weakCFCombinedDigit β j = 2)
    (hcn3 : 3 ≤ weakCFCombinedDigit β (m + 4))
    (hdm1_lt_dn : weakCFCombinedDen β (m + 3) < weakCFCombinedDen β (m + 4)) :
    (7 / 5 : ℝ) ≤ (weakCFCombinedDen β (m + 4) : ℝ) ^ (β - 1) := by
  let dm4 := weakCFCombinedDen β m
  let dm2 := weakCFCombinedDen β (m + 2)
  let dm1 := weakCFCombinedDen β (m + 3)
  have hdm2_pell : dm2 = pellInterleaved (m + 2) :=
    weakCFCombinedDen_eq_pell_of_digits hc3 (m + 2) fun j hj1 hj2 ↦ hc_rest j hj1 (by omega)
  have hdm4_pell : dm4 = pellInterleaved m :=
    weakCFCombinedDen_eq_pell_of_digits hc3 m fun j hj1 hj2 ↦ hc_rest j hj1 (by omega)
  have hdm1_pell : dm1 = pellInterleaved (m + 3) :=
    weakCFCombinedDen_eq_pell_of_digits hc3 (m + 3) hc_rest
  have hdm2_pos_i : 1 ≤ dm2 := by
    rw [hdm2_pell]; clear hdm2_pell hdm4_pell hdm1_pell
    induction (m + 2) using Nat.strong_induction_on with
    | ind k hk =>
      rcases k with _ | _ | _ | _ | r
      · decide
      · decide
      · decide
      · decide
      · rw [pellInterleaved]; linarith [hk (r + 2) (by omega), hk r (by omega)]
  have hdm1_pos_i : 1 ≤ dm1 := by
    rw [hdm1_pell]; clear hdm2_pell hdm4_pell hdm1_pell hdm2_pos_i
    induction (m + 3) using Nat.strong_induction_on with
    | ind k hk =>
      rcases k with _ | _ | _ | _ | r
      · decide
      · decide
      · decide
      · decide
      · rw [pellInterleaved]; linarith [hk (r + 2) (by omega), hk r (by omega)]
  have hdm2_pos : (0 : ℝ) < dm2 := by exact_mod_cast (by omega : 0 < dm2)
  have hdm1_pos : (0 : ℝ) < dm1 := by exact_mod_cast (by omega : 0 < dm1)
  have hfl_ge2 : (2 : ℝ) ≤ ((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ) := by
    by_contra! hlt
    have hfl : ⌊(((dm1 : ℝ) ^ β - (dm4 : ℝ)) / (dm2 : ℝ))⌋ < 2 :=
      Int.floor_lt.mpr (by push_cast; linarith)
    rw [weakCFCombinedDigit_add_four] at hcn3
    dsimp [dm1, dm4, dm2] at hfl
    omega
  have hdm1_beta_ge : 2 * (dm2 : ℝ) + (dm4 : ℝ) ≤ (dm1 : ℝ) ^ β := by
    have := (le_div_iff₀ hdm2_pos).mp hfl_ge2
    linarith
  have hp : 7 * dm1 ≤ 5 * (2 * dm2 + dm4) := by
    have hpr := pellInterleaved_ratio_ge (m + 4) (by omega)
    rw [pellInterleaved, show m + 4 - 1 = m + 3 by omega,
      ← hdm2_pell, ← hdm4_pell, ← hdm1_pell] at hpr
    exact hpr
  have hdm1_ge_75 : (7 / 5 : ℝ) * dm1 ≤ (dm1 : ℝ) ^ β := by
    have hp_r : (7 : ℝ) * dm1 ≤ 5 * (2 * (dm2 : ℝ) + dm4) := by exact_mod_cast hp
    linarith
  have hdm1_pow : (7 / 5 : ℝ) ≤ (dm1 : ℝ) ^ (β - 1) := by
    have hsplit : (dm1 : ℝ) ^ β = (dm1 : ℝ) ^ (β - 1) * dm1 := by
      rw [← Real.rpow_add_one hdm1_pos.ne']; ring_nf
    rw [hsplit] at hdm1_ge_75
    exact le_of_mul_le_mul_right hdm1_ge_75 hdm1_pos
  exact weakCF_nonpell_pow_step hβ hdm1_pos.le hdm1_lt_dn hdm1_pow

/-- Master inductive invariant for `weakCFCombinedDen` and `weakCFCombinedDigit` for $\beta > 1$:
every step $n \ge 3$ satisfies $d_{n-1}^\beta < d_n < 2 d_{n-1}^\beta$, $c_n \ge 2$, the ratio
$7 d_{n-1} \le 5 d_n$ (for $n \ge 2$), and either the sequence is in the Pell prefix or
$d_n^{\beta - 1} \ge 7/5$. -/
private theorem weakCF_master_invariant {β : ℝ} (hβ : 1 < β) : ∀ n : ℕ,
    1 ≤ weakCFCombinedDen β n ∧
      (2 ≤ n → 2 ≤ weakCFCombinedDigit β n) ∧
      (2 ≤ n → 7 * weakCFCombinedDen β (n - 1) ≤ 5 * weakCFCombinedDen β n) ∧
      (3 ≤ n → (weakCFCombinedDen β (n - 1) : ℝ) ^ β < weakCFCombinedDen β n ∧
        (weakCFCombinedDen β n : ℝ) < 2 * (weakCFCombinedDen β (n - 1) : ℝ) ^ β) ∧
      (((3 ≤ n → weakCFCombinedDigit β 3 = 3) ∧
          ∀ j, 4 ≤ j → j ≤ n → weakCFCombinedDigit β j = 2) ∨
        (3 ≤ n ∧ (7 / 5 : ℝ) ≤ (weakCFCombinedDen β n : ℝ) ^ (β - 1))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · refine ⟨by simp [weakCFCombinedDen_zero], fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, Or.inl ⟨fun h ↦ by omega, fun j hj1 hj2 ↦ by omega⟩⟩
    · refine ⟨by simp [weakCFCombinedDen_one], fun h ↦ by omega,
        fun h ↦ by omega, fun h ↦ by omega,
        Or.inl ⟨fun h ↦ by omega, fun j hj1 hj2 ↦ by omega⟩⟩
    · refine ⟨by simp [weakCFCombinedDen_two], fun _ ↦ by
          simp [weakCFCombinedDigit, weakCFSeqStep],
        fun _ ↦ by simp [weakCFCombinedDen_two, weakCFCombinedDen_one],
        fun h ↦ by omega,
        Or.inl ⟨fun h ↦ by omega, fun j hj1 hj2 ↦ by omega⟩⟩
    · have h2pow : (2 : ℝ) < (2 : ℝ) ^ β := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ
      have hc3_val : weakCFCombinedDigit β 3 = ⌊(2 : ℝ) ^ β⌋ + 1 := weakCFCombinedDigit_three β
      have hd3_val : weakCFCombinedDen β 3 = ⌊(2 : ℝ) ^ β⌋ + 1 := weakCFCombinedDen_three β
      have h2beta_lt : (2 : ℝ) ^ β < (weakCFCombinedDen β 3 : ℝ) := by
        rw [hd3_val]; exact_mod_cast Int.lt_floor_add_one ((2 : ℝ) ^ β)
      have hc3_ge3 : 3 ≤ weakCFCombinedDigit β 3 := by
        rw [hc3_val]
        have : 2 ≤ ⌊(2 : ℝ) ^ β⌋ := Int.le_floor.mpr (by simpa using h2pow.le)
        omega
      have hd3_ge3 : 3 ≤ weakCFCombinedDen β 3 := by
        rw [hd3_val, ← hc3_val]; exact hc3_ge3
      have hd3_lt : (weakCFCombinedDen β 3 : ℝ) < 2 * (2 : ℝ) ^ β := by
        rw [hd3_val, Int.cast_add, Int.cast_one]
        linarith [Int.floor_le ((2 : ℝ) ^ β)]
      have hd3_rpow : (weakCFCombinedDen β 2 : ℝ) ^ β < weakCFCombinedDen β 3 ∧
          (weakCFCombinedDen β 3 : ℝ) < 2 * (weakCFCombinedDen β 2 : ℝ) ^ β := by
        simpa [weakCFCombinedDen_two] using And.intro h2beta_lt hd3_lt
      have hratio : 7 * weakCFCombinedDen β 2 ≤ 5 * weakCFCombinedDen β 3 := by
        rw [weakCFCombinedDen_two]; omega
      refine ⟨by exact_mod_cast (by omega : 1 ≤ weakCFCombinedDen β 3),
        fun _ ↦ by exact_mod_cast (by omega : 2 ≤ weakCFCombinedDigit β 3),
        fun _ ↦ hratio, fun _ ↦ hd3_rpow, ?_⟩
      by_cases hc3_eq : weakCFCombinedDigit β 3 = 3
      · exact Or.inl ⟨fun _ ↦ hc3_eq, fun j hj1 hj2 ↦ by omega⟩
      · have hc3_ge4 : 4 ≤ weakCFCombinedDigit β 3 := by omega
        have h2beta_ge3 : (3 : ℝ) ≤ (2 : ℝ) ^ β := by
          by_contra! hlt
          have hfl : ⌊(2 : ℝ) ^ β⌋ < 3 := Int.floor_lt.mpr (by push_cast; linarith)
          rw [hc3_val] at hc3_ge4; omega
        have h2bm1 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (β - 1) := by
          have hsplit : (2 : ℝ) ^ β = (2 : ℝ) ^ (β - 1) * 2 := by
            rw [← Real.rpow_add_one two_ne_zero]; ring_nf
          linarith
        have hd3_ge2 : (2 : ℝ) ≤ weakCFCombinedDen β 3 := by
          have : (2 : ℤ) ≤ weakCFCombinedDen β 3 := by omega
          exact_mod_cast this
        have hd3_pow : (7 / 5 : ℝ) ≤ (weakCFCombinedDen β 3 : ℝ) ^ (β - 1) := by
          have h1 := Real.rpow_le_rpow zero_le_two hd3_ge2 (sub_pos.mpr hβ).le
          linarith
        exact Or.inr ⟨le_rfl, hd3_pow⟩
    · let dm4 := weakCFCombinedDen β m
      let dm3 := weakCFCombinedDen β (m + 1)
      let dm2 := weakCFCombinedDen β (m + 2)
      let dm1 := weakCFCombinedDen β (m + 3)
      have hdm4_pos : 1 ≤ dm4 := (ih m (by omega)).1
      have hdm3_pos : 1 ≤ dm3 := (ih (m + 1) (by omega)).1
      have hdm1_pos_i : 1 ≤ dm1 := (ih (m + 3) (by omega)).1
      have hdm3_rat := (ih (m + 1) (by omega)).2.2.1
      have hdm2_rat := (ih (m + 2) (by omega)).2.2.1
      have hdm1_rat := (ih (m + 3) (by omega)).2.2.1
      have hdm1_alt := (ih (m + 3) (by omega)).2.2.2.2
      have hdm2_ge2 : 2 ≤ dm2 := by
        rcases m with _ | m
        · simp [dm2, weakCFCombinedDen_two]
        · have h75 : 7 * weakCFCombinedDen β (m + 2) ≤ 5 * dm2 := by
            simpa [dm2] using hdm2_rat (by omega)
          have hge1 : 1 ≤ weakCFCombinedDen β (m + 2) := (ih (m + 2) (by omega)).1
          omega
      have hdm2_lt_dm1 : dm2 < dm1 := by
        have h75 : 7 * dm2 ≤ 5 * dm1 := by simpa [dm2, dm1] using hdm1_rat (by omega)
        omega
      have hdm1_pos_r : (0 : ℝ) < dm1 := by exact_mod_cast (by omega : 0 < dm1)
      have hdm1_beta_ge_sum : (dm2 : ℝ) + (dm4 : ℝ) ≤ (dm1 : ℝ) ^ β := by
        rcases hdm1_alt with ⟨hc3_eq, hc_rest⟩ | ⟨_, hdm1_pow⟩
        · have hc3' : weakCFCombinedDigit β 3 = 3 := hc3_eq (by omega)
          have hdm1_pell : dm1 = pellInterleaved (m + 3) :=
            weakCFCombinedDen_eq_pell_of_digits hc3' (m + 3) hc_rest
          have hdm2_pell : dm2 = pellInterleaved (m + 2) :=
            weakCFCombinedDen_eq_pell_of_digits hc3' (m + 2)
              fun j hj1 hj2 ↦ hc_rest j hj1 (by omega)
          have hdm4_pell : dm4 = pellInterleaved m :=
            weakCFCombinedDen_eq_pell_of_digits hc3' m fun j hj1 hj2 ↦ hc_rest j hj1 (by omega)
          have hsum_int : dm2 + dm4 ≤ dm1 := by
            rcases m with _ | m
            · rw [hdm1_pell, hdm2_pell, hdm4_pell]; decide
            · have hp := pellInterleaved_sum_step (m + 4) (by omega)
              rw [hdm1_pell, hdm2_pell, hdm4_pell]
              simpa using hp
          have hdm1_gt1 : (1 : ℝ) < dm1 := by
            have : 1 < dm1 := by omega
            exact_mod_cast this
          have hdm1_rpow : (dm1 : ℝ) < (dm1 : ℝ) ^ β := by
            simpa using Real.rpow_lt_rpow_of_exponent_lt hdm1_gt1 hβ
          exact (by exact_mod_cast hsum_int : (dm2 : ℝ) + dm4 ≤ dm1).trans hdm1_rpow.le
        · have hdm3_pos_r : (0 : ℝ) < dm3 := by exact_mod_cast (by omega : 0 < dm3)
          have h43 : (dm4 : ℝ) ≤ dm3 := by
            rcases m with _ | m
            · simp [dm4, dm3, weakCFCombinedDen_zero, weakCFCombinedDen_one]
            · have h75 : (7 : ℝ) * dm4 ≤ 5 * dm3 := by
                have := hdm3_rat (by omega)
                exact_mod_cast this
              linarith
          have h32 : (dm3 : ℝ) ≤ (5 / 7 : ℝ) * dm2 := by
            rcases m with _ | m
            · simp [dm3, dm2, weakCFCombinedDen_one, weakCFCombinedDen_two]; norm_num
            · have h75 : (7 : ℝ) * dm3 ≤ 5 * dm2 := by
                have := hdm2_rat (by omega)
                exact_mod_cast this
              linarith
          have h21 : (dm2 : ℝ) ≤ (5 / 7 : ℝ) * dm1 := by
            have h75 : (7 : ℝ) * dm2 ≤ 5 * dm1 := by
              have := hdm1_rat (by omega)
              exact_mod_cast this
            linarith
          exact weakCF_nonpell_sum_le h43 h32 h21 hdm1_pow hdm1_pos_r
      obtain ⟨hcn_ge2, hdn_pos, hdn_gt_rpow, hdn_lt_two_rpow, hdm1_lt_dn⟩ :=
        weakCF_step_bounds_core hβ hdm4_pos hdm2_ge2 hdm2_lt_dm1 hdm1_beta_ge_sum
      rw [← weakCFCombinedDigit_add_four β m]
        at hcn_ge2 hdn_pos hdn_gt_rpow hdn_lt_two_rpow hdm1_lt_dn
      rw [← weakCFCombinedDen_add_four β m]
        at hdn_pos hdn_gt_rpow hdn_lt_two_rpow hdm1_lt_dn
      have hratio : 7 * dm1 ≤ 5 * weakCFCombinedDen β (m + 4) := by
        rcases hdm1_alt with ⟨hc3_eq, hc_rest⟩ | ⟨_, hdm1_pow⟩
        · have hc3' : weakCFCombinedDigit β 3 = 3 := hc3_eq (by omega)
          have hdm2_pell : dm2 = pellInterleaved (m + 2) :=
            weakCFCombinedDen_eq_pell_of_digits hc3' (m + 2)
              fun j hj1 hj2 ↦ hc_rest j hj1 (by omega)
          have hdm4_pell : dm4 = pellInterleaved m :=
            weakCFCombinedDen_eq_pell_of_digits hc3' m fun j hj1 hj2 ↦ hc_rest j hj1 (by omega)
          have hdm1_pell : dm1 = pellInterleaved (m + 3) :=
            weakCFCombinedDen_eq_pell_of_digits hc3' (m + 3) hc_rest
          have hp := pellInterleaved_ratio_ge (m + 4) (by omega)
          rw [show m + 4 - 1 = m + 3 by omega] at hp
          have hdn_ge : pellInterleaved (m + 4) ≤ weakCFCombinedDen β (m + 4) := by
            rw [pellInterleaved, ← hdm2_pell, ← hdm4_pell, weakCFCombinedDen_add_four]
            nlinarith
          rw [hdm1_pell]; omega
        · have hdm1_split : (dm1 : ℝ) ^ β = (dm1 : ℝ) ^ (β - 1) * dm1 := by
            rw [← Real.rpow_add_one hdm1_pos_r.ne']; ring_nf
          have h75 : (7 / 5 : ℝ) * dm1 < weakCFCombinedDen β (m + 4) := by
            calc (7 / 5 : ℝ) * dm1
                ≤ (dm1 : ℝ) ^ (β - 1) * dm1 := mul_le_mul_of_nonneg_right hdm1_pow hdm1_pos_r.le
              _ = (dm1 : ℝ) ^ β := hdm1_split.symm
              _ < weakCFCombinedDen β (m + 4) := hdn_gt_rpow
          exact_mod_cast (show (7 : ℝ) * dm1 ≤ 5 * weakCFCombinedDen β (m + 4) by linarith)
      have halt : ((3 ≤ m + 4 → weakCFCombinedDigit β 3 = 3) ∧
            ∀ j, 4 ≤ j → j ≤ m + 4 → weakCFCombinedDigit β j = 2) ∨
          (3 ≤ m + 4 ∧ (7 / 5 : ℝ) ≤ (weakCFCombinedDen β (m + 4) : ℝ) ^ (β - 1)) := by
        rcases hdm1_alt with ⟨hc3_eq, hc_rest⟩ | ⟨_, hdm1_pow⟩
        · by_cases hcn_eq2 : weakCFCombinedDigit β (m + 4) = 2
          · refine Or.inl ⟨fun _ ↦ hc3_eq (by omega), fun j hj1 hj2 ↦ ?_⟩
            rcases eq_or_lt_of_le hj2 with rfl | hj_lt
            · exact hcn_eq2
            · exact hc_rest j hj1 (by omega)
          · exact Or.inr ⟨by omega, weakCF_pell_exit_pow hβ m (hc3_eq (by omega))
              hc_rest (by omega) hdm1_lt_dn⟩
        · exact Or.inr ⟨by omega, weakCF_nonpell_pow_step hβ hdm1_pos_r.le hdm1_lt_dn hdm1_pow⟩
      exact ⟨hdn_pos, fun _ ↦ hcn_ge2, fun _ ↦ hratio, fun _ ↦ ⟨hdn_gt_rpow, hdn_lt_two_rpow⟩, halt⟩

private theorem weakCFDigitsA_ge_two {β : ℝ} (hβ : 1 < β) (k : ℕ) (hk : 1 ≤ k) :
    2 ≤ weakCFDigitsA β k := by
  rcases k with _ | _ | k
  · omega
  · simp [weakCFDigitsA]
  · rw [weakCFDigitsA_add_two]
    exact (weakCF_master_invariant hβ (2 * (k + 2))).2.1 (by omega)

private theorem weakCFDigitsB_ge_two {β : ℝ} (hβ : 1 < β) (k : ℕ) (hk : 1 ≤ k) :
    2 ≤ weakCFDigitsB β k := by
  rcases k with _ | k
  · omega
  · rw [weakCFDigitsB_succ]
    exact (weakCF_master_invariant hβ (2 * (k + 1) + 1)).2.1 (by omega)

theorem one_lt_weakCFTheta {β : ℝ} (hβ : 1 < β) : 1 < weakCFTheta β :=
  (cfReal_bounds (weakCFDigitsA_zero β) (weakCFDigitsA_ge_two hβ)).1

theorem weakCFTheta_lt_two {β : ℝ} (hβ : 1 < β) : weakCFTheta β < 2 :=
  (cfReal_bounds (weakCFDigitsA_zero β) (weakCFDigitsA_ge_two hβ)).2.trans (by norm_num)

theorem one_lt_weakCFEta {β : ℝ} (hβ : 1 < β) : 1 < weakCFEta β :=
  (cfReal_bounds (weakCFDigitsB_zero β) (weakCFDigitsB_ge_two hβ)).1

theorem weakCFEta_lt_two {β : ℝ} (hβ : 1 < β) : weakCFEta β < 2 :=
  (cfReal_bounds (weakCFDigitsB_zero β) (weakCFDigitsB_ge_two hβ)).2.trans (by norm_num)

theorem weakCFCombinedDen_pos {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    1 ≤ weakCFCombinedDen β n :=
  (weakCF_master_invariant hβ n).1

theorem weakCFCombinedDen_succ_strictMono {β : ℝ} (hβ : 1 < β) :
    StrictMono (fun n : ℕ ↦ weakCFCombinedDen β (n + 1)) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rcases n with _ | n
    · simp [weakCFCombinedDen_one, weakCFCombinedDen_two]
    · have h75 := (weakCF_master_invariant hβ (n + 3)).2.2.1 (by omega)
      have hpos := weakCFCombinedDen_pos hβ (n + 2)
      change weakCFCombinedDen β (n + 2) < weakCFCombinedDen β (n + 3)
      rw [show (n + 3 - 1 : ℕ) = n + 2 by omega] at h75
      omega

theorem weakCFCombinedDen_succ_rpow_bounds {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 3 ≤ n) :
    (weakCFCombinedDen β (n - 1) : ℝ) ^ β < weakCFCombinedDen β n ∧
      (weakCFCombinedDen β n : ℝ) < 2 * (weakCFCombinedDen β (n - 1) : ℝ) ^ β :=
  (weakCF_master_invariant hβ n).2.2.2.1 hn

theorem weakCFCombinedDen_ratio_ge {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 2 ≤ n) :
    7 * weakCFCombinedDen β (n - 1) ≤ 5 * weakCFCombinedDen β n :=
  (weakCF_master_invariant hβ n).2.2.1 hn

/-! ### Convergent vectors $\mathbf{u}_k, \mathbf{w}_k$ of $\Gamma_{\theta,\eta}$ and their norms -/

/-- Even-stage convergent vector $\mathbf{u}_k = (q_k \theta - p_k, q_k + \eta p_k)$ in
$\Gamma_{\theta, \eta}$. -/
noncomputable def weakCFVecA (β : ℝ) (k : ℕ) : Fin 2 → ℝ :=
  let qk := cfDen (weakCFDigitsA β) k
  let pk := cfNum (weakCFDigitsA β) k
  ![(qk : ℝ) * weakCFTheta β - pk, (qk : ℝ) + weakCFEta β * pk]

theorem weakCFVecA_def (β : ℝ) (k : ℕ) :
    weakCFVecA β k =
      ![(cfDen (weakCFDigitsA β) k : ℝ) * weakCFTheta β - cfNum (weakCFDigitsA β) k,
        (cfDen (weakCFDigitsA β) k : ℝ) + weakCFEta β * cfNum (weakCFDigitsA β) k] := rfl

/-- Odd-stage convergent vector $\mathbf{w}_k = (-r_k \theta - s_k, -r_k + \eta s_k)$ in
$\Gamma_{\theta, \eta}$. -/
noncomputable def weakCFVecB (β : ℝ) (k : ℕ) : Fin 2 → ℝ :=
  let sk := cfDen (weakCFDigitsB β) k
  let rk := cfNum (weakCFDigitsB β) k
  ![(-rk : ℝ) * weakCFTheta β - sk, (-rk : ℝ) + weakCFEta β * sk]

theorem weakCFVecB_def (β : ℝ) (k : ℕ) :
    weakCFVecB β k =
      ![(-cfNum (weakCFDigitsB β) k : ℝ) * weakCFTheta β - cfDen (weakCFDigitsB β) k,
        (-cfNum (weakCFDigitsB β) k : ℝ) + weakCFEta β * cfDen (weakCFDigitsB β) k] := rfl

theorem weakCFVecA_mem {β : ℝ} (k : ℕ) :
    weakCFVecA β k ∈ planarLattice (weakCFTheta β) (weakCFEta β) :=
  mem_planarLattice_iff.mpr ⟨cfDen (weakCFDigitsA β) k, cfNum (weakCFDigitsA β) k, rfl⟩

theorem weakCFVecB_mem {β : ℝ} (k : ℕ) :
    weakCFVecB β k ∈ planarLattice (weakCFTheta β) (weakCFEta β) :=
  mem_planarLattice_iff.mpr ⟨-cfNum (weakCFDigitsB β) k, cfDen (weakCFDigitsB β) k, by
    dsimp [weakCFVecB]; ext i; fin_cases i <;> simp⟩

theorem weakCFVecA_bounds {β : ℝ} (hβ : 1 < β) (k : ℕ) :
    weakCFVecA β k ≠ 0 ∧
      2 * (weakCFCombinedDen β (2 * k) : ℝ) < ‖weakCFVecA β k‖ ∧
      ‖weakCFVecA β k‖ < 5 * (weakCFCombinedDen β (2 * k) : ℝ) ∧
      1 / (2 * (weakCFCombinedDen β (2 * k + 2) : ℝ)) < |(weakCFVecA β k) 0| ∧
      |(weakCFVecA β k) 0| < 1 / (weakCFCombinedDen β (2 * k + 2) : ℝ) := by
  have ha := weakCFDigitsA_ge_two hβ
  have hθ1 := one_lt_weakCFTheta hβ
  have hθ2 := weakCFTheta_lt_two hβ
  have hη1 := one_lt_weakCFEta hβ
  have hη2 := weakCFEta_lt_two hβ
  let qk := cfDen (weakCFDigitsA β) k
  let pk := cfNum (weakCFDigitsA β) k
  have hqk_pos : (0 : ℝ) < qk := cfDen_cast_pos ha k
  have hqk_ge1 : (1 : ℝ) ≤ qk := by exact_mod_cast cfDen_pos ha k
  have hqk_eq : qk = weakCFCombinedDen β (2 * k) := cfDen_weakCFDigitsA β k
  have hqk1_eq : cfDen (weakCFDigitsA β) (k + 1) = weakCFCombinedDen β (2 * k + 2) := by
    simpa [Nat.mul_add] using cfDen_weakCFDigitsA β (k + 1)
  obtain ⟨hp_lo, hp_hi⟩ := cfNum_bounds (weakCFDigitsA_zero β) ha k
  have hp_lo_r : (qk : ℝ) ≤ pk := by exact_mod_cast hp_lo
  have hp_hi_r : (pk : ℝ) < 2 * qk := by exact_mod_cast hp_hi
  obtain ⟨_, herr_lo, herr_hi⟩ := cfReal_error_sign_and_bounds ha k
  have herr_lt1 : |(weakCFVecA β k) 0| < 1 := by
    have h1 : 1 / (cfDen (weakCFDigitsA β) (k + 1) : ℝ) ≤ 1 := by
      rw [div_le_one (cfDen_cast_pos ha (k + 1))]
      exact_mod_cast cfDen_pos ha (k + 1)
    exact herr_hi.trans_le h1
  have h1_lo : 2 * (qk : ℝ) < (weakCFVecA β k) 1 := by
    change 2 * (qk : ℝ) < (qk : ℝ) + weakCFEta β * pk
    nlinarith
  have h1_hi : (weakCFVecA β k) 1 < 5 * (qk : ℝ) := by
    change (qk : ℝ) + weakCFEta β * pk < 5 * (qk : ℝ)
    nlinarith
  have h1_pos : 0 < (weakCFVecA β k) 1 := by linarith
  have hnorm_eq : ‖weakCFVecA β k‖ = (weakCFVecA β k) 1 := by
    rw [norm_fin_two, abs_of_pos h1_pos]
    exact max_eq_right (by linarith)
  have hne : weakCFVecA β k ≠ 0 := fun h0 ↦ by
    have h1 : (weakCFVecA β k) 1 = 0 := congrFun h0 1
    linarith
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · rwa [hnorm_eq, ← hqk_eq]
  · rwa [hnorm_eq, ← hqk_eq]
  · rw [← hqk1_eq]; exact herr_lo
  · rw [← hqk1_eq]; exact herr_hi

theorem weakCFVecB_bounds {β : ℝ} (hβ : 1 < β) (k : ℕ) :
    weakCFVecB β k ≠ 0 ∧
      2 * (weakCFCombinedDen β (2 * k + 1) : ℝ) < ‖weakCFVecB β k‖ ∧
      ‖weakCFVecB β k‖ < 5 * (weakCFCombinedDen β (2 * k + 1) : ℝ) ∧
      1 / (2 * (weakCFCombinedDen β (2 * k + 3) : ℝ)) < |(weakCFVecB β k) 1| ∧
      |(weakCFVecB β k) 1| < 1 / (weakCFCombinedDen β (2 * k + 3) : ℝ) := by
  have hb := weakCFDigitsB_ge_two hβ
  have hθ1 := one_lt_weakCFTheta hβ
  have hθ2 := weakCFTheta_lt_two hβ
  have hη1 := one_lt_weakCFEta hβ
  have hη2 := weakCFEta_lt_two hβ
  let sk := cfDen (weakCFDigitsB β) k
  let rk := cfNum (weakCFDigitsB β) k
  have hsk_pos : (0 : ℝ) < sk := cfDen_cast_pos hb k
  have hsk_ge1 : (1 : ℝ) ≤ sk := by exact_mod_cast cfDen_pos hb k
  have hsk_eq : sk = weakCFCombinedDen β (2 * k + 1) := cfDen_weakCFDigitsB β k
  have hsk1_eq : cfDen (weakCFDigitsB β) (k + 1) = weakCFCombinedDen β (2 * k + 3) := by
    simpa [Nat.mul_add] using cfDen_weakCFDigitsB β (k + 1)
  obtain ⟨hr_lo, hr_hi⟩ := cfNum_bounds (weakCFDigitsB_zero β) hb k
  have hr_lo_r : (sk : ℝ) ≤ rk := by exact_mod_cast hr_lo
  have hr_hi_r : (rk : ℝ) < 2 * sk := by exact_mod_cast hr_hi
  obtain ⟨_, herr_lo, herr_hi⟩ := cfReal_error_sign_and_bounds hb k
  have herr_eq1 : (weakCFVecB β k) 1 = (sk : ℝ) * weakCFEta β - rk := by
    change (-rk : ℝ) + weakCFEta β * sk = (sk : ℝ) * weakCFEta β - rk
    ring
  have herr_lt1 : |(weakCFVecB β k) 1| < 1 := by
    rw [herr_eq1]
    have h1 : 1 / (cfDen (weakCFDigitsB β) (k + 1) : ℝ) ≤ 1 := by
      rw [div_le_one (cfDen_cast_pos hb (k + 1))]
      exact_mod_cast cfDen_pos hb (k + 1)
    exact herr_hi.trans_le h1
  have h0_neg_lo : 2 * (sk : ℝ) < -((weakCFVecB β k) 0) := by
    change 2 * (sk : ℝ) < -((-rk : ℝ) * weakCFTheta β - sk)
    nlinarith
  have h0_neg_hi : -((weakCFVecB β k) 0) < 5 * (sk : ℝ) := by
    change -((-rk : ℝ) * weakCFTheta β - sk) < 5 * (sk : ℝ)
    nlinarith
  have h0_neg : (weakCFVecB β k) 0 < 0 := by linarith
  have h0_abs : |(weakCFVecB β k) 0| = -((weakCFVecB β k) 0) := abs_of_neg h0_neg
  have hnorm_eq : ‖weakCFVecB β k‖ = -((weakCFVecB β k) 0) := by
    rw [norm_fin_two, h0_abs]
    exact max_eq_left (by linarith)
  have hne : weakCFVecB β k ≠ 0 := fun h0 ↦ by
    have h0' : (weakCFVecB β k) 0 = 0 := congrFun h0 0
    linarith
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · rwa [hnorm_eq, ← hsk_eq]
  · rwa [hnorm_eq, ← hsk_eq]
  · rw [herr_eq1, ← hsk1_eq]; exact herr_lo
  · rw [herr_eq1, ← hsk1_eq]; exact herr_hi

/-- Interleaved sequence of candidate lattice vectors in $\Gamma_{\theta,\eta}$ alternating
between the convergents of $\theta$ and $\eta$. -/
noncomputable def weakCFSeqVec (β : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  if Even n then weakCFVecA β (n / 2) else weakCFVecB β (n / 2)

theorem weakCFSeqVec_even {β : ℝ} (k : ℕ) :
    weakCFSeqVec β (2 * k) = weakCFVecA β k := by
  simp [weakCFSeqVec]

theorem weakCFSeqVec_odd {β : ℝ} (k : ℕ) :
    weakCFSeqVec β (2 * k + 1) = weakCFVecB β k := by
  have hodd : ¬ Even (2 * k + 1) := by
    intro h; rcases h with ⟨m, hm⟩; omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [weakCFSeqVec, hodd, hdiv]

theorem weakCFSeqVec_mem {β : ℝ} (n : ℕ) :
    weakCFSeqVec β n ∈ planarLattice (weakCFTheta β) (weakCFEta β) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [weakCFSeqVec_even]; exact weakCFVecA_mem k
  · rw [weakCFSeqVec_odd]; exact weakCFVecB_mem k

theorem weakCFSeqVec_bounds {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    weakCFSeqVec β n ≠ 0 ∧
      2 * (weakCFCombinedDen β n : ℝ) < ‖weakCFSeqVec β n‖ ∧
      ‖weakCFSeqVec β n‖ < 5 * (weakCFCombinedDen β n : ℝ) ∧
      ((weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ)) <
        coordGeomMean (weakCFSeqVec β n) ^ 2 ∧
      coordGeomMean (weakCFSeqVec β n) ^ 2 <
        5 * (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) := by
  have hsq : ∀ v : Fin 2 → ℝ, coordGeomMean v ^ 2 = |v 0| * |v 1| := fun v ↦ by
    rw [coordGeomMean_fin_two, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, Real.rpow_one]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [weakCFSeqVec_even, hsq]
    obtain ⟨hne, hlo, hhi, h0_lo, h0_hi⟩ := weakCFVecA_bounds hβ k
    have ha := weakCFDigitsA_ge_two hβ
    have hη1 := one_lt_weakCFEta hβ
    have hη2 := weakCFEta_lt_two hβ
    let qk := cfDen (weakCFDigitsA β) k
    let pk := cfNum (weakCFDigitsA β) k
    obtain ⟨hp_lo, hp_hi⟩ := cfNum_bounds (weakCFDigitsA_zero β) ha k
    have hqk_eq : qk = weakCFCombinedDen β (2 * k) := cfDen_weakCFDigitsA β k
    have hqk_pos : (0 : ℝ) < weakCFCombinedDen β (2 * k) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (2 * k))
    have hqk2_pos : (0 : ℝ) < weakCFCombinedDen β (2 * k + 2) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (2 * k + 2))
    have h1_pos : (weakCFVecA β k) 1 = |(weakCFVecA β k) 1| := by
      have h1p : 0 < (weakCFVecA β k) 1 := by
        change 0 < (qk : ℝ) + weakCFEta β * pk
        have : (1 : ℝ) ≤ qk := by exact_mod_cast cfDen_pos ha k
        have : (qk : ℝ) ≤ pk := by exact_mod_cast hp_lo
        nlinarith
      exact (abs_of_pos h1p).symm
    have h1_lo' : 2 * (weakCFCombinedDen β (2 * k) : ℝ) < |(weakCFVecA β k) 1| := by
      rw [← h1_pos, ← hqk_eq]
      change 2 * (qk : ℝ) < (qk : ℝ) + weakCFEta β * pk
      have h1 : (1 : ℝ) ≤ qk := by exact_mod_cast cfDen_pos ha k
      have h2 : (qk : ℝ) ≤ pk := by exact_mod_cast hp_lo
      nlinarith
    have h1_hi' : |(weakCFVecA β k) 1| < 5 * (weakCFCombinedDen β (2 * k) : ℝ) := by
      rw [← h1_pos, ← hqk_eq]
      change (qk : ℝ) + weakCFEta β * pk < 5 * (qk : ℝ)
      have h1 : (1 : ℝ) ≤ qk := by exact_mod_cast cfDen_pos ha k
      have h2 : (pk : ℝ) < 2 * qk := by exact_mod_cast hp_hi
      nlinarith
    refine ⟨hne, hlo, hhi, ?_, ?_⟩
    · calc (weakCFCombinedDen β (2 * k) : ℝ) / (weakCFCombinedDen β (2 * k + 2) : ℝ)
          = (1 / (2 * (weakCFCombinedDen β (2 * k + 2) : ℝ))) *
              (2 * (weakCFCombinedDen β (2 * k) : ℝ)) := by ring
        _ < |(weakCFVecA β k) 0| * |(weakCFVecA β k) 1| :=
            mul_lt_mul'' h0_lo h1_lo' (by positivity) (by positivity)
    · calc |(weakCFVecA β k) 0| * |(weakCFVecA β k) 1|
          < (1 / (weakCFCombinedDen β (2 * k + 2) : ℝ)) *
              (5 * (weakCFCombinedDen β (2 * k) : ℝ)) :=
            mul_lt_mul'' h0_hi h1_hi' (abs_nonneg _) (by positivity)
        _ = 5 * (weakCFCombinedDen β (2 * k) : ℝ) /
              (weakCFCombinedDen β (2 * k + 2) : ℝ) := by ring
  · rw [weakCFSeqVec_odd, hsq]
    obtain ⟨hne, hlo, hhi, h1_lo, h1_hi⟩ := weakCFVecB_bounds hβ k
    have hb := weakCFDigitsB_ge_two hβ
    have hθ1 := one_lt_weakCFTheta hβ
    have hθ2 := weakCFTheta_lt_two hβ
    let sk := cfDen (weakCFDigitsB β) k
    let rk := cfNum (weakCFDigitsB β) k
    obtain ⟨hr_lo, hr_hi⟩ := cfNum_bounds (weakCFDigitsB_zero β) hb k
    have hsk_eq : sk = weakCFCombinedDen β (2 * k + 1) := cfDen_weakCFDigitsB β k
    have hsk_pos : (0 : ℝ) < weakCFCombinedDen β (2 * k + 1) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (2 * k + 1))
    have hsk2_pos : (0 : ℝ) < weakCFCombinedDen β (2 * k + 3) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (2 * k + 3))
    have h0_neg : (weakCFVecB β k) 0 < 0 := by
      change (-rk : ℝ) * weakCFTheta β - sk < 0
      have : (1 : ℝ) ≤ sk := by exact_mod_cast cfDen_pos hb k
      have : (sk : ℝ) ≤ rk := by exact_mod_cast hr_lo
      nlinarith
    have h0_abs : |(weakCFVecB β k) 0| = -((weakCFVecB β k) 0) := abs_of_neg h0_neg
    have h0_lo' : 2 * (weakCFCombinedDen β (2 * k + 1) : ℝ) < |(weakCFVecB β k) 0| := by
      rw [h0_abs, ← hsk_eq]
      change 2 * (sk : ℝ) < -((-rk : ℝ) * weakCFTheta β - sk)
      have h1 : (1 : ℝ) ≤ sk := by exact_mod_cast cfDen_pos hb k
      have h2 : (sk : ℝ) ≤ rk := by exact_mod_cast hr_lo
      nlinarith
    have h0_hi' : |(weakCFVecB β k) 0| < 5 * (weakCFCombinedDen β (2 * k + 1) : ℝ) := by
      rw [h0_abs, ← hsk_eq]
      change -((-rk : ℝ) * weakCFTheta β - sk) < 5 * (sk : ℝ)
      have h1 : (1 : ℝ) ≤ sk := by exact_mod_cast cfDen_pos hb k
      have h2 : (rk : ℝ) < 2 * sk := by exact_mod_cast hr_hi
      nlinarith
    refine ⟨hne, hlo, hhi, ?_, ?_⟩
    · calc (weakCFCombinedDen β (2 * k + 1) : ℝ) / (weakCFCombinedDen β (2 * k + 3) : ℝ)
          = (2 * (weakCFCombinedDen β (2 * k + 1) : ℝ)) *
              (1 / (2 * (weakCFCombinedDen β (2 * k + 3) : ℝ))) := by ring
        _ < |(weakCFVecB β k) 0| * |(weakCFVecB β k) 1| :=
            mul_lt_mul'' h0_lo' h1_lo (by positivity) (by positivity)
    · calc |(weakCFVecB β k) 0| * |(weakCFVecB β k) 1|
          < (5 * (weakCFCombinedDen β (2 * k + 1) : ℝ)) *
              (1 / (weakCFCombinedDen β (2 * k + 3) : ℝ)) :=
            mul_lt_mul'' h0_hi' h1_hi (abs_nonneg _) (by positivity)
        _ = 5 * (weakCFCombinedDen β (2 * k + 1) : ℝ) /
              (weakCFCombinedDen β (2 * k + 3) : ℝ) := by ring

theorem weakCFCombinedDen_zero' {β : ℝ} : weakCFCombinedDen β 0 = 1 :=
  weakCFCombinedDen_zero β

theorem weakCFDigitsA_ge_two_pub {β : ℝ} (hβ : 1 < β) (k : ℕ) (hk : 1 ≤ k) :
    2 ≤ weakCFDigitsA β k := weakCFDigitsA_ge_two hβ k hk

theorem weakCFDigitsB_ge_two_pub {β : ℝ} (hβ : 1 < β) (k : ℕ) (hk : 1 ≤ k) :
    2 ≤ weakCFDigitsB β k := weakCFDigitsB_ge_two hβ k hk

private theorem weakCF_all_lower_aux {β : ℝ} (hβ : 1 < β) {x : Fin 2 → ℝ}
    (hxΛ : x ∈ planarLattice (weakCFTheta β) (weakCFEta β)) (hx0 : x ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧
      2 * (weakCFCombinedDen β n : ℝ) ≤ 5 * ‖x‖ ∧
      coordGeomMean (weakCFSeqVec β n) ≤ 40 * coordGeomMean x := by
  let θ := weakCFTheta β
  let η := weakCFEta β
  have hθ1 := one_lt_weakCFTheta hβ
  have hθ2 := weakCFTheta_lt_two hβ
  have hη1 := one_lt_weakCFEta hβ
  have hη2 := weakCFEta_lt_two hβ
  have ha := weakCFDigitsA_ge_two hβ
  have hb := weakCFDigitsB_ge_two hβ
  rw [mem_planarLattice_iff] at hxΛ
  obtain ⟨u, v, rfl⟩ := hxΛ
  have huv : ¬ (u = 0 ∧ v = 0) := fun h ↦ hx0 ((vec_planarLattice_eq_zero_iff (by nlinarith)).mpr h)
  let x0 : ℝ := (u : ℝ) * θ - v
  let x1 : ℝ := (u : ℝ) + η * v
  have hsq : ∀ w : Fin 2 → ℝ, coordGeomMean w ^ 2 = |w 0| * |w 1| := fun w ↦ by
    rw [coordGeomMean_fin_two, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, Real.rpow_one]
  have hnorm_eq : ‖![x0, x1]‖ = max |x0| |x1| := norm_fin_two _
  change ∃ n : ℕ, 1 ≤ n ∧
    2 * (weakCFCombinedDen β n : ℝ) ≤ 5 * ‖![x0, x1]‖ ∧
    coordGeomMean (weakCFSeqVec β n) ≤ 40 * coordGeomMean ![x0, x1]
  by_cases hlt0 : |x0| < 1 / 2
  · have hge1 : 1 / 2 ≤ |x1| := by
      by_contra! hh; exact not_both_coords_lt_half hθ1 hθ2 hη1 hη2 huv ⟨hlt0, hh⟩
    have hu_ne : u ≠ 0 := by
      rintro rfl
      have : |(v : ℝ)| < 1 := by
        have : |(v : ℝ)| < 1 / 2 := by simpa [x0] using hlt0
        linarith
      exact huv ⟨rfl, int_eq_zero_of_abs_cast_lt_one this⟩
    let u' : ℤ := if 0 ≤ u then u else -u
    let v' : ℤ := if 0 ≤ u then v else -v
    have hu'_pos : 1 ≤ u' := by dsimp [u']; split_ifs <;> omega
    have hx0_eq : |(u' : ℝ) * θ - v'| = |x0| := by
      dsimp [u', v', x0]; split_ifs
      · rfl
      · rw [show ((-u : ℤ) : ℝ) * θ - (-v : ℤ) = -((u : ℝ) * θ - v) by push_cast; ring, abs_neg]
    have hx1_eq : |(u' : ℝ) + η * v'| = |x1| := by
      dsimp [u', v', x1]; split_ifs
      · rfl
      · rw [show ((-u : ℤ) : ℝ) + η * (-v : ℤ) = -((u : ℝ) + η * v) by push_cast; ring, abs_neg]
    have hv'_pos : 1 ≤ v' := by
      have hx0_lt : |(u' : ℝ) * θ - v'| < 1 / 2 := hx0_eq.symm ▸ hlt0
      have hx0_b := abs_lt.mp hx0_lt
      have : (1 / 2 : ℝ) < v' := by
        have hu'_r : (1 : ℝ) ≤ u' := by exact_mod_cast hu'_pos
        have hmul : (1 : ℝ) ≤ (u' : ℝ) * θ := by nlinarith
        linarith [hx0_b.1]
      exact Int.add_one_le_iff.mpr (by exact_mod_cast (show (0 : ℝ) < v' by linarith))
    have hex_k : ∃ m : ℕ, u' < cfDen (weakCFDigitsA β) m := by
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_cfDen_atTop ha)) ((u' : ℝ) + 1)
      refine ⟨m, ?_⟩
      have : (u' : ℝ) < cfDen (weakCFDigitsA β) m := by linarith [hm m le_rfl]
      exact_mod_cast this
    classical
    let m := Nat.find hex_k
    have hm_spec : u' < cfDen (weakCFDigitsA β) m := Nat.find_spec hex_k
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
      rw [hm_zero, cfDen_zero] at hm_spec
      omega
    let k := m - 1
    have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
    have hu'_ge_qk : cfDen (weakCFDigitsA β) k ≤ u' :=
      le_of_not_gt (Nat.find_min hex_k (by omega))
    have hu'_lt_qk1 : u' < cfDen (weakCFDigitsA β) (k + 1) := by rwa [hkm]
    have hlag : |(cfDen (weakCFDigitsA β) k : ℝ) * θ - cfNum (weakCFDigitsA β) k| ≤
        |(u' : ℝ) * θ - v'| := (cfReal_lagrange_optimality ha hu'_pos hu'_lt_qk1).1
    have herr_lo : 1 / (2 * (cfDen (weakCFDigitsA β) (k + 1) : ℝ)) <
        |(cfDen (weakCFDigitsA β) k : ℝ) * θ - cfNum (weakCFDigitsA β) k| :=
      (cfReal_error_sign_and_bounds ha k).2.1
    have hqk1_eq : cfDen (weakCFDigitsA β) (k + 1) = weakCFCombinedDen β (2 * k + 2) := by
      simpa [Nat.mul_add] using cfDen_weakCFDigitsA β (k + 1)
    have hqk_eq : cfDen (weakCFDigitsA β) k = weakCFCombinedDen β (2 * k) :=
      cfDen_weakCFDigitsA β k
    have hx0_lo : 1 / (2 * (weakCFCombinedDen β (2 * k + 2) : ℝ)) < |x0| := by
      rw [← hqk1_eq, ← hx0_eq]; exact herr_lo.trans_le hlag
    have hx1_gt : (u' : ℝ) < |x1| := by
      rw [← hx1_eq, abs_of_pos (by
        have : (1 : ℝ) ≤ u' := by exact_mod_cast hu'_pos
        have : (1 : ℝ) ≤ v' := by exact_mod_cast hv'_pos
        nlinarith)]
      have : (1 : ℝ) ≤ v' := by exact_mod_cast hv'_pos
      nlinarith
    have hnorm_ge : (weakCFCombinedDen β (2 * k) : ℝ) < ‖![x0, x1]‖ := by
      rw [hnorm_eq, ← hqk_eq]
      exact (by exact_mod_cast hu'_ge_qk : (cfDen (weakCFDigitsA β) k : ℝ) ≤ u').trans_lt
        (hx1_gt.trans_le (le_max_right _ _))
    have hprod_ge : (weakCFCombinedDen β (2 * k) : ℝ) /
        (2 * (weakCFCombinedDen β (2 * k + 2) : ℝ)) < |x0| * |x1| := by
      have h1 : (weakCFCombinedDen β (2 * k) : ℝ) < |x1| := by
        rw [← hqk_eq]
        exact (by exact_mod_cast hu'_ge_qk : (cfDen (weakCFDigitsA β) k : ℝ) ≤ u').trans_lt hx1_gt
      have hq_pos : (0 : ℝ) < weakCFCombinedDen β (2 * k) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (2 * k))
      have hq2_pos : (0 : ℝ) < weakCFCombinedDen β (2 * k + 2) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (2 * k + 2))
      calc (weakCFCombinedDen β (2 * k) : ℝ) / (2 * (weakCFCombinedDen β (2 * k + 2) : ℝ))
          = (1 / (2 * (weakCFCombinedDen β (2 * k + 2) : ℝ))) *
              (weakCFCombinedDen β (2 * k) : ℝ) := by ring
        _ < |x0| * |x1| := mul_lt_mul'' hx0_lo h1 (by positivity) hq_pos.le
    rcases k with _ | k
    · refine ⟨1, le_rfl, ?_, ?_⟩
      · have hnorm_gt1 : (1 : ℝ) < ‖![x0, x1]‖ := by
          simpa [weakCFCombinedDen_zero] using hnorm_ge
        rw [weakCFCombinedDen_one]; norm_num; linarith
      · have hub1 := (weakCFSeqVec_bounds hβ 1).2.2.2.2
        have hsq_le :
            coordGeomMean (weakCFSeqVec β 1) ^ 2 ≤ 1600 * coordGeomMean ![x0, x1] ^ 2 := by
          have h1 : (1 : ℝ) / 4 < |x0| * |x1| := by
            have h02 : (weakCFCombinedDen β 0 : ℝ) /
                (2 * (weakCFCombinedDen β 2 : ℝ)) < |x0| * |x1| := hprod_ge
            rw [weakCFCombinedDen_zero, weakCFCombinedDen_two] at h02
            norm_num at h02; linarith
          have h2 : coordGeomMean (weakCFSeqVec β 1) ^ 2 < 5 / 3 := by
            have hd3 : (3 : ℝ) ≤ weakCFCombinedDen β 3 := by
              have := (weakCF_master_invariant hβ 3).2.2.1 (by omega)
              rw [weakCFCombinedDen_two] at this
              exact_mod_cast (by omega : 3 ≤ weakCFCombinedDen β 3)
            have hdiv : 5 * (weakCFCombinedDen β 1 : ℝ) / (weakCFCombinedDen β 3 : ℝ) ≤ 5 / 3 := by
              rw [weakCFCombinedDen_one]
              push_cast
              rw [mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            have hub1' : coordGeomMean (weakCFSeqVec β 1) ^ 2 <
                5 * (weakCFCombinedDen β 1 : ℝ) / (weakCFCombinedDen β 3 : ℝ) := hub1
            linarith
          have hsq_x : coordGeomMean ![x0, x1] ^ 2 = |x0| * |x1| := by
            simpa using hsq ![x0, x1]
          rw [hsq_x]; nlinarith
        nlinarith [coordGeomMean_nonneg (weakCFSeqVec β 1), coordGeomMean_nonneg ![x0, x1]]
    · refine ⟨2 * (k + 1), by omega, ?_, ?_⟩
      · have hnorm_ge' : (weakCFCombinedDen β (2 * (k + 1)) : ℝ) < ‖![x0, x1]‖ := by
          simpa [Nat.mul_add] using hnorm_ge
        have hnorm_nn : (0 : ℝ) ≤ ‖![x0, x1]‖ := norm_nonneg _
        have hden_nn : (0 : ℝ) ≤ weakCFCombinedDen β (2 * (k + 1)) := by
          exact_mod_cast Int.le_trans zero_le_one (weakCFCombinedDen_pos hβ (2 * (k + 1)))
        linarith
      · have hub := (weakCFSeqVec_bounds hβ (2 * (k + 1))).2.2.2.2
        have hsq_le : coordGeomMean (weakCFSeqVec β (2 * (k + 1))) ^ 2 ≤
            10 * (|x0| * |x1|) := by
          have hprod_ge' : (weakCFCombinedDen β (2 * (k + 1)) : ℝ) /
              (2 * (weakCFCombinedDen β (2 * (k + 1) + 2) : ℝ)) < |x0| * |x1| := by
            simpa [Nat.mul_add] using hprod_ge
          have hmul10 : 5 * (weakCFCombinedDen β (2 * (k + 1)) : ℝ) /
              (weakCFCombinedDen β (2 * (k + 1) + 2) : ℝ) =
              10 * ((weakCFCombinedDen β (2 * (k + 1)) : ℝ) /
                (2 * (weakCFCombinedDen β (2 * (k + 1) + 2) : ℝ))) := by ring
          linarith
        have hsq_x : coordGeomMean ![x0, x1] ^ 2 = |x0| * |x1| := by
          simpa using hsq ![x0, x1]
        rw [← hsq_x] at hsq_le
        nlinarith [coordGeomMean_nonneg (weakCFSeqVec β (2 * (k + 1))),
          coordGeomMean_nonneg ![x0, x1]]
  · push Not at hlt0
    by_cases hlt1 : |x1| < 1 / 2
    · have hv_ne : v ≠ 0 := by
        rintro rfl
        have : |(u : ℝ)| < 1 := by
          have : |(u : ℝ)| < 1 / 2 := by simpa [x1] using hlt1
          linarith
        exact huv ⟨int_eq_zero_of_abs_cast_lt_one this, rfl⟩
      let v' : ℤ := if 0 ≤ v then v else -v
      let u' : ℤ := if 0 ≤ v then -u else u
      have hv'_pos : 1 ≤ v' := by dsimp [v']; split_ifs <;> omega
      have hx1_eq : |(v' : ℝ) * η - u'| = |x1| := by
        dsimp [v', u', x1]; split_ifs
        · rw [show (v : ℝ) * η - (-u : ℤ) = (u : ℝ) + η * v by push_cast; ring]
        · rw [show ((-v : ℤ) : ℝ) * η - (u : ℝ) = -((u : ℝ) + η * v) by push_cast; ring, abs_neg]
      have hx0_eq : |(v' : ℝ) + θ * u'| = |x0| := by
        dsimp [v', u', x0]; split_ifs
        · rw [show (v : ℝ) + θ * (-u : ℤ) = -((u : ℝ) * θ - v) by push_cast; ring, abs_neg]
        · rw [show ((-v : ℤ) : ℝ) + θ * (u : ℝ) = (u : ℝ) * θ - v by push_cast; ring]
      have hu'_pos : 1 ≤ u' := by
        have hx1_lt : |(v' : ℝ) * η - u'| < 1 / 2 := hx1_eq.symm ▸ hlt1
        have hx1_b := abs_lt.mp hx1_lt
        have : (1 / 2 : ℝ) < u' := by
          have hv'_r : (1 : ℝ) ≤ v' := by exact_mod_cast hv'_pos
          have hmul : (1 : ℝ) ≤ (v' : ℝ) * η := by nlinarith
          linarith [hx1_b.1]
        exact Int.add_one_le_iff.mpr (by exact_mod_cast (show (0 : ℝ) < u' by linarith))
      have hex_k : ∃ m : ℕ, v' < cfDen (weakCFDigitsB β) m := by
        obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_cfDen_atTop hb)) ((v' : ℝ) + 1)
        refine ⟨m, ?_⟩
        have : (v' : ℝ) < cfDen (weakCFDigitsB β) m := by linarith [hm m le_rfl]
        exact_mod_cast this
      classical
      let m := Nat.find hex_k
      have hm_spec : v' < cfDen (weakCFDigitsB β) m := Nat.find_spec hex_k
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm_zero, cfDen_zero] at hm_spec
        omega
      let k := m - 1
      have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
      have hv'_ge_sk : cfDen (weakCFDigitsB β) k ≤ v' :=
        le_of_not_gt (Nat.find_min hex_k (by omega))
      have hv'_lt_sk1 : v' < cfDen (weakCFDigitsB β) (k + 1) := by rwa [hkm]
      have hlag : |(cfDen (weakCFDigitsB β) k : ℝ) * η - cfNum (weakCFDigitsB β) k| ≤
          |(v' : ℝ) * η - u'| := (cfReal_lagrange_optimality hb hv'_pos hv'_lt_sk1).1
      have herr_lo : 1 / (2 * (cfDen (weakCFDigitsB β) (k + 1) : ℝ)) <
          |(cfDen (weakCFDigitsB β) k : ℝ) * η - cfNum (weakCFDigitsB β) k| :=
        (cfReal_error_sign_and_bounds hb k).2.1
      have hsk1_eq : cfDen (weakCFDigitsB β) (k + 1) = weakCFCombinedDen β (2 * k + 3) := by
        simpa [Nat.mul_add] using cfDen_weakCFDigitsB β (k + 1)
      have hsk_eq : cfDen (weakCFDigitsB β) k = weakCFCombinedDen β (2 * k + 1) :=
        cfDen_weakCFDigitsB β k
      have hx1_lo : 1 / (2 * (weakCFCombinedDen β (2 * k + 3) : ℝ)) < |x1| := by
        rw [← hsk1_eq, ← hx1_eq]; exact herr_lo.trans_le hlag
      have hx0_gt : (v' : ℝ) < |x0| := by
        rw [← hx0_eq, abs_of_pos (by
          have : (1 : ℝ) ≤ v' := by exact_mod_cast hv'_pos
          have : (1 : ℝ) ≤ u' := by exact_mod_cast hu'_pos
          nlinarith)]
        have : (1 : ℝ) ≤ u' := by exact_mod_cast hu'_pos
        nlinarith
      have hnorm_ge : (weakCFCombinedDen β (2 * k + 1) : ℝ) < ‖![x0, x1]‖ := by
        rw [hnorm_eq, ← hsk_eq]
        exact (by exact_mod_cast hv'_ge_sk : (cfDen (weakCFDigitsB β) k : ℝ) ≤ v').trans_lt
          (hx0_gt.trans_le (le_max_left _ _))
      have hprod_ge : (weakCFCombinedDen β (2 * k + 1) : ℝ) /
          (2 * (weakCFCombinedDen β (2 * k + 3) : ℝ)) < |x0| * |x1| := by
        have h0 : (weakCFCombinedDen β (2 * k + 1) : ℝ) < |x0| := by
          rw [← hsk_eq]
          exact (by exact_mod_cast hv'_ge_sk : (cfDen (weakCFDigitsB β) k : ℝ) ≤ v').trans_lt hx0_gt
        have hs_pos : (0 : ℝ) < weakCFCombinedDen β (2 * k + 1) := by
          exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (2 * k + 1))
        have hs3_pos : (0 : ℝ) < weakCFCombinedDen β (2 * k + 3) := by
          exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (2 * k + 3))
        calc (weakCFCombinedDen β (2 * k + 1) : ℝ) / (2 * (weakCFCombinedDen β (2 * k + 3) : ℝ))
            = (weakCFCombinedDen β (2 * k + 1) : ℝ) *
                (1 / (2 * (weakCFCombinedDen β (2 * k + 3) : ℝ))) := by ring
          _ < |x0| * |x1| := mul_lt_mul'' h0 hx1_lo hs_pos.le (by positivity)
      have hs_nn : (0 : ℝ) ≤ weakCFCombinedDen β (2 * k + 1) := by
        exact_mod_cast Int.le_trans zero_le_one (weakCFCombinedDen_pos hβ (2 * k + 1))
      refine ⟨2 * k + 1, by omega, by linarith, ?_⟩
      have hub := (weakCFSeqVec_bounds hβ (2 * k + 1)).2.2.2.2
      have hsq_le : coordGeomMean (weakCFSeqVec β (2 * k + 1)) ^ 2 ≤ 10 * (|x0| * |x1|) := by
        have hmul10 : 5 * (weakCFCombinedDen β (2 * k + 1) : ℝ) /
            (weakCFCombinedDen β (2 * k + 1 + 2) : ℝ) =
            10 * ((weakCFCombinedDen β (2 * k + 1) : ℝ) /
              (2 * (weakCFCombinedDen β (2 * k + 3) : ℝ))) := by
          rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega]; ring
        linarith
      have hsq_x : coordGeomMean ![x0, x1] ^ 2 = |x0| * |x1| := by
        simpa using hsq ![x0, x1]
      rw [← hsq_x] at hsq_le
      nlinarith [coordGeomMean_nonneg (weakCFSeqVec β (2 * k + 1)),
        coordGeomMean_nonneg ![x0, x1]]
    · push Not at hlt1
      have hnorm_ge : (1 : ℝ) / 2 ≤ ‖![x0, x1]‖ := by
        rw [hnorm_eq]; exact hlt0.trans (le_max_left _ _)
      have hprod_ge : (1 / 4 : ℝ) ≤ |x0| * |x1| := by nlinarith
      refine ⟨1, le_rfl, ?_, ?_⟩
      · rw [weakCFCombinedDen_one]; norm_num; linarith
      · have hub1 := (weakCFSeqVec_bounds hβ 1).2.2.2.2
        have hd3 : (3 : ℝ) ≤ weakCFCombinedDen β 3 := by
          have := (weakCF_master_invariant hβ 3).2.2.1 (by omega)
          rw [weakCFCombinedDen_two] at this
          exact_mod_cast (by omega : 3 ≤ weakCFCombinedDen β 3)
        have hsq_le :
            coordGeomMean (weakCFSeqVec β 1) ^ 2 ≤ 1600 * coordGeomMean ![x0, x1] ^ 2 := by
          have hdiv : 5 * (weakCFCombinedDen β 1 : ℝ) / (weakCFCombinedDen β 3 : ℝ) ≤ 5 / 3 := by
            rw [weakCFCombinedDen_one]
            push_cast
            rw [mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have hub1' : coordGeomMean (weakCFSeqVec β 1) ^ 2 < 5 / 3 := by
            have : (5 : ℝ) * (weakCFCombinedDen β 1 : ℝ) / (weakCFCombinedDen β (1 + 2) : ℝ) ≤
                5 / 3 := hdiv
            linarith
          have hsq_x : coordGeomMean ![x0, x1] ^ 2 = |x0| * |x1| := by
            simpa using hsq ![x0, x1]
          rw [hsq_x]; nlinarith
        nlinarith [coordGeomMean_nonneg (weakCFSeqVec β 1), coordGeomMean_nonneg ![x0, x1]]

theorem weakCF_product_lower_all {β : ℝ} (hβ : 1 < β) {x : Fin 2 → ℝ}
    (hxΛ : x ∈ planarLattice (weakCFTheta β) (weakCFEta β)) (hx0 : x ≠ 0) :
    ((1 / 2 ^ (β + 1)) * (5 / 2 : ℝ) ^ (1 - β ^ 2)) ^ ((1 : ℝ) / 2) / 40 *
      ‖x‖ ^ ((1 - β ^ 2) / 2) ≤ coordGeomMean x := by
  obtain ⟨n, hn1, hnorm_n, hmean_n⟩ := weakCF_all_lower_aux hβ hxΛ hx0
  have hlb := (weakCFSeqVec_bounds hβ n).2.2.2.1
  have hdn_pos : (0 : ℝ) < weakCFCombinedDen β n := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ n)
  have hdn1_pos : (0 : ℝ) < weakCFCombinedDen β (n + 1) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 1))
  have hdn2_pos : (0 : ℝ) < weakCFCombinedDen β (n + 2) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ (n + 2))
  have hdn1_ub : (weakCFCombinedDen β (n + 1) : ℝ) ≤ 2 * (weakCFCombinedDen β n : ℝ) ^ β := by
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · rw [weakCFCombinedDen_one, weakCFCombinedDen_two]; norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
      · have h3 := (weakCFCombinedDen_succ_rpow_bounds hβ (n := 3) (by omega)).2
        simpa using h3.le
      · exact (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 1) (by omega)).2.le
  have hdn2_ub : (weakCFCombinedDen β (n + 2) : ℝ) ≤
      2 * (weakCFCombinedDen β (n + 1) : ℝ) ^ β :=
    (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 2) (by omega)).2.le
  have hdn2_pow : (weakCFCombinedDen β (n + 2) : ℝ) ≤
      2 ^ (β + 1) * (weakCFCombinedDen β n : ℝ) ^ (β ^ 2) := by
    calc (weakCFCombinedDen β (n + 2) : ℝ)
        ≤ 2 * (weakCFCombinedDen β (n + 1) : ℝ) ^ β := hdn2_ub
      _ ≤ 2 * (2 * (weakCFCombinedDen β n : ℝ) ^ β) ^ β := by gcongr
      _ = 2 * (2 ^ β * ((weakCFCombinedDen β n : ℝ) ^ β) ^ β) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = 2 ^ (β + 1) * (weakCFCombinedDen β n : ℝ) ^ (β ^ 2) := by
          rw [← Real.rpow_mul hdn_pos.le, ← sq, Real.rpow_add zero_lt_two, Real.rpow_one]
          ring
  have hquot_lb : (1 / 2 ^ (β + 1)) * (weakCFCombinedDen β n : ℝ) ^ (1 - β ^ 2) ≤
      (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) := by
    rw [show (1 - β ^ 2 : ℝ) = 1 + (-(β ^ 2)) by ring, Real.rpow_add hdn_pos, Real.rpow_one,
      Real.rpow_neg hdn_pos.le]
    have hdiv : (weakCFCombinedDen β n : ℝ) /
        (2 ^ (β + 1) * (weakCFCombinedDen β n : ℝ) ^ (β ^ 2)) ≤
        (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) :=
      div_le_div_of_nonneg_left hdn_pos.le hdn2_pos hdn2_pow
    refine le_trans ?_ hdiv
    rw [one_div, div_eq_mul_inv, mul_inv]
    exact le_of_eq (by ring)
  have hdn_le_x : (weakCFCombinedDen β n : ℝ) ≤ (5 / 2 : ℝ) * ‖x‖ := by linarith
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hexp_neg : 1 - β ^ 2 < 0 := by nlinarith
  have hdn_rpow_ge :
      ((5 / 2 : ℝ) * ‖x‖) ^ (1 - β ^ 2) ≤ (weakCFCombinedDen β n : ℝ) ^ (1 - β ^ 2) :=
    Real.rpow_le_rpow_of_nonpos hdn_pos hdn_le_x hexp_neg.le
  have hsq_lb : (1 / 2 ^ (β + 1)) * (5 / 2 : ℝ) ^ (1 - β ^ 2) * ‖x‖ ^ (1 - β ^ 2) ≤
      coordGeomMean (weakCFSeqVec β n) ^ 2 := by
    calc (1 / 2 ^ (β + 1)) * (5 / 2 : ℝ) ^ (1 - β ^ 2) * ‖x‖ ^ (1 - β ^ 2)
        = (1 / 2 ^ (β + 1)) * ((5 / 2 : ℝ) * ‖x‖) ^ (1 - β ^ 2) := by
          rw [Real.mul_rpow (by positivity) hnorm_pos.le]; ring
      _ ≤ (1 / 2 ^ (β + 1)) * (weakCFCombinedDen β n : ℝ) ^ (1 - β ^ 2) := by gcongr
      _ ≤ (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) := hquot_lb
      _ ≤ coordGeomMean (weakCFSeqVec β n) ^ 2 := hlb.le
  have hsqrt : ((1 / 2 ^ (β + 1)) * (5 / 2 : ℝ) ^ (1 - β ^ 2)) ^ ((1 : ℝ) / 2) *
      ‖x‖ ^ ((1 - β ^ 2) / 2) ≤ coordGeomMean (weakCFSeqVec β n) := by
    have hpow := Real.rpow_le_rpow (by positivity) hsq_lb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h1 : (coordGeomMean (weakCFSeqVec β n) ^ 2) ^ ((1 : ℝ) / 2) =
        coordGeomMean (weakCFSeqVec β n) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (coordGeomMean_nonneg _), Nat.cast_ofNat,
        mul_one_div_cancel two_ne_zero, Real.rpow_one]
    rw [h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hnorm_pos.le _),
      ← Real.rpow_mul hnorm_pos.le] at hpow
    simpa [div_eq_mul_inv] using hpow
  linarith

theorem weakCF_upper_on_seqVec {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 3 ≤ n) :
    coordGeomMean (weakCFSeqVec β n) ≤
      (5 * 2 ^ (β + 1)) ^ ((1 : ℝ) / 2) * 5 ^ (-(1 - β ^ 2) / 2) *
        ‖weakCFSeqVec β n‖ ^ ((1 - β ^ 2) / 2) := by
  obtain ⟨hne, hlo, hhi, _, hub⟩ := weakCFSeqVec_bounds hβ n
  have hdn_pos : (0 : ℝ) < weakCFCombinedDen β n := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (weakCFCombinedDen_pos hβ n)
  have hdn1_lb : (weakCFCombinedDen β n : ℝ) ^ β ≤ weakCFCombinedDen β (n + 1) := by
    have := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 1) (by omega)).1.le
    simpa [show n + 1 - 1 = n by omega] using this
  have hdn2_lb : (weakCFCombinedDen β (n + 1) : ℝ) ^ β ≤ weakCFCombinedDen β (n + 2) := by
    have := (weakCFCombinedDen_succ_rpow_bounds hβ (n := n + 2) (by omega)).1.le
    simpa [show n + 2 - 1 = n + 1 by omega] using this
  have hdn2_pow : (weakCFCombinedDen β n : ℝ) ^ (β ^ 2) ≤ weakCFCombinedDen β (n + 2) := by
    calc (weakCFCombinedDen β n : ℝ) ^ (β ^ 2)
        = ((weakCFCombinedDen β n : ℝ) ^ β) ^ β := by
          rw [← Real.rpow_mul hdn_pos.le, ← sq]
      _ ≤ (weakCFCombinedDen β (n + 1) : ℝ) ^ β := by gcongr
      _ ≤ weakCFCombinedDen β (n + 2) := hdn2_lb
  have hsq_ub : coordGeomMean (weakCFSeqVec β n) ^ 2 ≤
      5 * (weakCFCombinedDen β n : ℝ) ^ (1 - β ^ 2) := by
    have hdiv : (weakCFCombinedDen β n : ℝ) / (weakCFCombinedDen β (n + 2) : ℝ) ≤
        (weakCFCombinedDen β n : ℝ) ^ (1 - β ^ 2) := by
      rw [show (1 - β ^ 2 : ℝ) = 1 + (-(β ^ 2)) by ring, Real.rpow_add hdn_pos, Real.rpow_one,
        Real.rpow_neg hdn_pos.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.rpow_pos_of_pos hdn_pos _) hdn2_pow) hdn_pos.le
    rw [mul_div_assoc] at hub
    exact hub.le.trans (mul_le_mul_of_nonneg_left hdiv (by norm_num))
  have hnorm_pos : 0 < ‖weakCFSeqVec β n‖ := norm_pos_iff.mpr hne
  have hexp_neg : 1 - β ^ 2 < 0 := by nlinarith
  have hdn_ge_norm : (‖weakCFSeqVec β n‖ / 5) ≤ (weakCFCombinedDen β n : ℝ) := by linarith
  have hrpow_le : (weakCFCombinedDen β n : ℝ) ^ (1 - β ^ 2) ≤
      (‖weakCFSeqVec β n‖ / 5) ^ (1 - β ^ 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hdn_ge_norm hexp_neg.le
  have hrpow_split : (‖weakCFSeqVec β n‖ / 5) ^ (1 - β ^ 2) =
      5 ^ (-(1 - β ^ 2)) * ‖weakCFSeqVec β n‖ ^ (1 - β ^ 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow hnorm_pos.le (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), mul_comm]
  have hsq_ub' : coordGeomMean (weakCFSeqVec β n) ^ 2 ≤
      (5 * 5 ^ (-(1 - β ^ 2))) * ‖weakCFSeqVec β n‖ ^ (1 - β ^ 2) := by
    calc coordGeomMean (weakCFSeqVec β n) ^ 2
        ≤ 5 * (weakCFCombinedDen β n : ℝ) ^ (1 - β ^ 2) := hsq_ub
      _ ≤ 5 * (‖weakCFSeqVec β n‖ / 5) ^ (1 - β ^ 2) := by gcongr
      _ = (5 * 5 ^ (-(1 - β ^ 2))) * ‖weakCFSeqVec β n‖ ^ (1 - β ^ 2) := by
          rw [hrpow_split]; ring
  have hsqrt := Real.rpow_le_rpow (sq_nonneg _) hsq_ub' (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h1 : (coordGeomMean (weakCFSeqVec β n) ^ 2) ^ ((1 : ℝ) / 2) =
      coordGeomMean (weakCFSeqVec β n) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (coordGeomMean_nonneg _), Nat.cast_ofNat,
      mul_one_div_cancel two_ne_zero, Real.rpow_one]
  rw [h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hnorm_pos.le _),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hnorm_pos.le] at hsqrt
  refine hsqrt.trans ?_
  have h5 : (5 : ℝ) ^ ((1 : ℝ) / 2) ≤ (5 * 2 ^ (β + 1)) ^ ((1 : ℝ) / 2) := by
    gcongr; nlinarith [Real.one_le_rpow one_le_two (by positivity : 0 ≤ β + 1)]
  have hexp1 : -(1 - β ^ 2) * (1 / 2) = -(1 - β ^ 2) / 2 := by ring
  have hexp2 : (1 - β ^ 2) * (1 / 2) = (1 - β ^ 2) / 2 := by ring
  rw [hexp1, hexp2]
  gcongr

end Papers.arxiv_2603_06016




