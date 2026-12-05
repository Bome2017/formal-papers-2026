module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson, Vladimir Podolskii, and
   Alexander Shekhovtsov, "Resolution Width Lifts to Near-Quadratic-Depth Res( ( ) Size",
   lipics-ccc-2026-13, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.13. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_13.Defs
public import Papers.lipics_ccc_2026_13.Gadgets
public import Papers.lipics_ccc_2026_13.Closure
public import Papers.lipics_ccc_2026_13.WinningStrategy
public import Papers.lipics_ccc_2026_13.Restriction
public import Papers.lipics_ccc_2026_13.PMFUtils
public import Papers.lipics_ccc_2026_13.RandomWalk
public import Papers.lipics_ccc_2026_13.RandomPath
public import Papers.lipics_ccc_2026_13.Lifting
public import Papers.lipics_ccc_2026_13.ExpanderMatrices
public import Papers.lipics_ccc_2026_13.MatClosure
public import Papers.lipics_ccc_2026_13.SupercriticalFormula
public import Papers.lipics_ccc_2026_13.Supercritical
public import Papers.lipics_ccc_2026_13.QuadraticSize

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Resolution Width Lifts to Near-Quadratic-Depth `Res(⊕)` Size (`lipics-ccc-2026-13`)

Complete Lean 4 formalization of the LIPIcs CCC 2026 paper
*"Resolution Width Lifts to Near-Quadratic-Depth `Res(⊕)` Size"* by Dmitry Itsykson,
Vladimir Podolskii, and Alexander Shekhovtsov, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Main results

- **Theorem 1.2 / Theorem 6.1** (`theorem_1_2`, `lifting_width_depth_to_resXor_size_depth`):
  resolution width–depth tradeoffs lift via any `1`-stifling gadget to `Res(⊕)` size–depth
  tradeoffs `depth ≥ Ω_ℓ(min {h, w^2 / log S})`.
- **Corollary 1.3** (`corollary_1_3`, `lifting_width_to_resXor_size_depth`):
  resolution width `w` lifts to `Res(⊕)` depth `Ω_ℓ(w^2 / log S)`.
- **Theorem 6.3** (`exists_supercritical_resolution_width_depth`):
  self-contained proof of the Buss–Thapen supercritical resolution width–depth tradeoff.
- **Theorem 1.4 / Theorem 6.4** (`exists_supercritical_resXor_size_depth`):
  polynomial-size formulas `ψ_n` with polynomial-size resolution refutations such that every
  `Res(⊕)` refutation of size at most `S` has depth `Ω(n^2 / (log^2 n * log S))`.
- **Corollary 1.5 / Corollary 6.5** (`depth_bounded_resXor_not_pSimulates_resolution`):
  for every `d(n) = o(n^2 / log^4 n)`, Depth-`d(n)` `Res(⊕)` does not polynomially simulate
  resolution.
- **Theorem 1.6 / Theorem 7.4** (`resXor_size_ge_quadratic_of_resolution_width`):
  pure quadratic lower bound `w * (w + 1) / 2` on the size of unrestricted `Res(⊕)` refutations.
-/

public section

namespace Papers.lipics_ccc_2026_13

open Cslib.Logic.PL

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate joint-hypothesis witness for Theorem 1.2, Corollary 1.3, and Theorem 1.6:
`φ = completeCNF 2` (on 2 variables, resolution width `2`), `g = maj3` (`ℓ = 3`, `1`-stifling),
and an explicit `Res(⊕)` refutation `R` of `φ ∘ MAJ₃` of size `S ≥ 2`. -/
theorem witness_lifting_and_quadratic_nonvacuous :
    ∃ (φ : CNF (Fin 2)) (R : ResXorRefutation (liftCNF maj3CNF φ)),
      ¬ φ.Satisfiable ∧
      (∀ w' < 2, ¬ φ.RefutableInWidth w') ∧
      (∀ R₀ : ResRefutation φ, 2 ≤ R₀.width) ∧
      2 ≤ R.size ∧
      (1 / (4 * liftDepthDenom 3)) * ((2 : ℝ) ^ 2 / Real.log (R.size : ℝ)) ≤ (R.depth : ℝ) ∧
      2 * (2 + 1) / 2 ≤ R.size := by
  let φ : CNF (Fin 2) := (completeCNF 2).map List.dedup
  obtain ⟨R_res, _, _⟩ := completeCNF_exists_refutation 2
  obtain ⟨R_lift, _⟩ := exists_resRefutation_liftCNF_maj3 R_res
  let R : ResXorRefutation (liftCNF maj3CNF φ) := R_lift.toResXor
  have hunsat : ¬ φ.Satisfiable := by
    rintro ⟨x, hx⟩
    refine completeCNF_unsat 2 ⟨x, (CNF.eval_eq_true_iff x _).2 fun c hc => ?_⟩
    have hev := (CNF.eval_eq_true_iff x φ).1 hx c.dedup (List.mem_map.2 ⟨c, hc, rfl⟩)
    obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff x c.dedup).1 hev
    exact (Clause.eval_eq_true_iff x c).2 ⟨l, List.mem_dedup.1 hl, hle⟩
  have hnot_wd : ∀ w' h, w' < 2 → ¬ RefutableInWidthDepth φ w' h := by
    intro w' h hw'
    have hnone : ∀ d c, ¬ ResDerivesWD φ w' d c := by
      intro d c hder
      induction hder with
      | mem hc hcw =>
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
        have hw2 : Clause.width c₀ = 2 := completeCNF_width_eq 2 c₀ hc₀
        have hweq : Clause.width c₀.dedup = Clause.width c₀ := by
          simp only [Clause.width]
          congr 1; ext l; simp
        omega
      | resolvent _ _ _ _ _ _ ih₁ _ => exact ih₁
    exact hnone h []
  have hno_w : ∀ w' < 2, ¬ φ.RefutableInWidth w' := by
    intro w' hw' href
    obtain ⟨h, hd⟩ := (refutableInWidth_iff_exists_refutableInWidthDepth φ w').1 href
    exact hnot_wd w' h hw' hd
  have hge2 : ∀ R₀ : ResRefutation φ, 2 ≤ R₀.width := by
    intro R₀
    by_contra hlt
    push Not at hlt
    exact hnot_wd R₀.width R₀.depth hlt R₀.refutableInWidthDepth
  have hquad : 2 * (2 + 1) / 2 ≤ R.size :=
    resXor_size_ge_quadratic_of_resolution_width maj3CNF isOneStifling_maj3 hno_w R
  have hRsize2 : 2 ≤ R.size := le_trans (by decide : 2 ≤ 2 * (2 + 1) / 2) hquad
  have hcor : (1 / (4 * liftDepthDenom 3)) * ((2 : ℝ) ^ 2 / Real.log (R.size : ℝ)) ≤
      (R.depth : ℝ) :=
    corollary_1_3 maj3CNF isOneStifling_maj3 hge2 R le_rfl hRsize2
  exact ⟨φ, R, hunsat, hno_w, hge2, hRsize2, hcor, hquad⟩

/-- Non-degenerate witness for Corollary 1.5 / 6.5: linear depth `d(n) = n` satisfies
`IsLittleODepth`, so linear-depth `Res(⊕)` does not polynomially simulate resolution. -/
theorem witness_linear_depth_isLittleO :
    IsLittleODepth (fun n => n) ∧ ¬ DepthBoundedResXorPSimulatesResRef (fun n => n) := by
  have hlo : IsLittleODepth (fun n => n) := by
    intro ε hε
    let B : ℝ := max 2 (120 / ε)
    refine ⟨Nat.ceil (Real.exp B) + 1, fun n hn => ?_⟩
    have hexp_lt : Real.exp B < (n : ℝ) := by
      have h1 := Nat.le_ceil (Real.exp B)
      have h2 : (Nat.ceil (Real.exp B) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlog_gt : B < Real.log (n : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos B) hexp_lt
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2)
      ((le_max_left _ _).trans hlog_gt.le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos B) hexp_lt
    -- Use `u^5 / 120 ≤ exp u` at `u = log n` to get `(log n)^5 ≤ 120 * n`.
    have hpow5 : (Real.log (n : ℝ)) ^ 5 / 120 ≤ (n : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hlog_pos.le 6
      have hterm : (Real.log (n : ℝ)) ^ 5 / (Nat.factorial 5 : ℝ) ≤
          ∑ i ∈ Finset.range 6, (Real.log (n : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum (f := fun i => (Real.log (n : ℝ)) ^ i / (Nat.factorial i : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.2 (by decide))
      have h5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [h5] at hterm
      exact hterm.trans (hsum.trans_eq (Real.exp_log hn_pos))
    have hlog_ge : 120 / ε ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlog_gt.le
    have h120 : 120 ≤ ε * Real.log (n : ℝ) := (div_le_iff₀ hε).1 hlog_ge |>.trans_eq (mul_comm _ _)
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h1 : (Real.log (n : ℝ)) ^ 4 * (Real.log (n : ℝ)) ≤ 120 * (n : ℝ) := by
      have : (Real.log (n : ℝ)) ^ 4 * (Real.log (n : ℝ)) = (Real.log (n : ℝ)) ^ 5 := by ring
      linarith
    have h2 : (n : ℝ) * (Real.log (n : ℝ)) ^ 4 * (Real.log (n : ℝ)) ≤
        ε * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_right h2 hlog_pos
  exact ⟨hlo, depth_bounded_resXor_not_pSimulates_resolution hlo⟩

end Papers.lipics_ccc_2026_13

end
