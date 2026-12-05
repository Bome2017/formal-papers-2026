module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Schönfelder, "The 1/3-phenomenon of
   placement probabilities of tilings in the semiregular hexagon", arXiv:2607.10449 (v2),
   https://arxiv.org/abs/2607.10449v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10449.HolonomicRecurrence

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Proper Hypergeometric Terms, Factored Shapes, and `sumI_top` WZ Recurrences

Formalizes proper hypergeometric bivariate specifications (`ProperHypergeomData`,
`IsProperHypergeometricOn`), their rational forward-shift ratios, and explicit positive and
negative witnesses (`isProperHypergeometricOn_intBinom`, `not_isProperHypergeometricOn_even_step`),
together with the top-index specializations `termI_top`, `sumI_top`, `termF_top`, `sumF_top`, the
factorial scaling sequences `scaleI` and `scaleF`, atomic shift identities, and parameter-shift
Wilf--Zeilberger recurrences in $a, b, c, x, y$ for `sumI_top` in Lean with standard axioms, along
with the explicit counterexample to the literal printed recurrence `\eqref{arec}`.

## Main declarations

- `Papers.arxiv_2607_10449.evalBivarPoly`, `Papers.arxiv_2607_10449.ProperHypergeomData`,
  `Papers.arxiv_2607_10449.IsProperHypergeometricOn`,
  `Papers.arxiv_2607_10449.ProperHypergeomData.ratio_succ_n`,
  `Papers.arxiv_2607_10449.ProperHypergeomData.ratio_succ_k`,
  `Papers.arxiv_2607_10449.IsProperHypergeometricOn.ratio_succ_n`,
  `Papers.arxiv_2607_10449.IsProperHypergeometricOn.ratio_succ_k`,
  `Papers.arxiv_2607_10449.isProperHypergeometricOn_intBinom`,
  `Papers.arxiv_2607_10449.not_isProperHypergeometricOn_even_step`: proper hypergeometric terms,
  rational consecutive-term ratios, and positive/negative witnesses.
- `Papers.arxiv_2607_10449.termI_top`, `Papers.arxiv_2607_10449.sumI_top`,
  `Papers.arxiv_2607_10449.termF_top`, `Papers.arxiv_2607_10449.sumF_top`,
  `Papers.arxiv_2607_10449.scaleI`, `Papers.arxiv_2607_10449.scaleF`: top-index
  hypergeometric terms, sums, and factorial scaling sequences.
- `Papers.arxiv_2607_10449.repaired_arec_sumI_top`,
  `Papers.arxiv_2607_10449.not_printed_arec_sumI_top`,
  `Papers.arxiv_2607_10449.recIb_sumI_top`, `Papers.arxiv_2607_10449.recIc_sumI_top`,
  `Papers.arxiv_2607_10449.recIx_sumI_top`, `Papers.arxiv_2607_10449.recIy_sumI_top`,
  `Papers.arxiv_2607_10449.recIx2_sumI_top`, `Papers.arxiv_2607_10449.recIy2_sumI_top`,
  `Papers.arxiv_2607_10449.sum_Icc_one_wz_eq_zero`:
  WZ recurrences, telescoping helper, and counterexample to the literal printed `\eqref{arec}`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`):

- Section 2 proper hypergeometric definition and remark (`main.tex` lines 261--269):
  `ProperHypergeomData`, `IsProperHypergeometricOn`, `ProperHypergeomData.ratio_succ_n`,
  `ProperHypergeomData.ratio_succ_k`, `IsProperHypergeometricOn.ratio_succ_n`,
  `IsProperHypergeometricOn.ratio_succ_k`, `isProperHypergeometricOn_intBinom`,
  `not_isProperHypergeometricOn_even_step`.
- Top-index specializations and `I`-sum WZ recurrences (`main.tex` lines 433--510):
  `repaired_arec_sumI_top`, `not_printed_arec_sumI_top`, `recIb_sumI_top`, `recIc_sumI_top`,
  `recIx_sumI_top`, `recIy_sumI_top`, `recIx2_sumI_top`, `recIy2_sumI_top`.

## Formalization notes

In `The_1_3-phenomenon_of_tilings_in_semiregular_hexagons.nb`
(lines 76 and 117), the Mathematica definitions `Ifunk` and `ISummand` write
$\binom{c + x - y - 1 + 2n + k}{x + 2n - 1}$ in place of
$\binom{c + x - y - 2 + 2n + k}{x + 2n - 1}$ (shifted by $y \mapsto y + 1$ relative to the
definition of $I_{a,b,c,x,y}(j; n)$ in `main.tex` lines 351 and 435). Consequently, the printed
`I`-recurrences in `main.tex` (`arXiv:2607.10449v2`, lines 448--509, including `\eqref{arec}` at
lines 448--452) correspond to `y ↦ y + 1`; `not_printed_arec_sumI_top` records the counterexample
`(0, 0, 0, 0, 0, 1)` where the literal printed `\eqref{arec}` evaluates to `3 ≠ 0`, while
`repaired_arec_sumI_top` and its companions formalize the exact identities with `y + 1` in the
coefficients.
-/

public section

namespace Papers.arxiv_2607_10449

open Finset Polynomial

/-! ### Proper Hypergeometric Terms and Rational Shift Ratios -/

/-- Evaluation of a bivariate polynomial $P \in \mathbb{Q}[X][Y]$ at $(n, k) \in \mathbb{Q}^2$. -/
noncomputable def evalBivarPoly (P : Polynomial (Polynomial ℚ)) (n k : ℚ) : ℚ :=
  (P.map (evalRingHom n)).eval k

private noncomputable def bivarLin (f : ℤ × ℤ × ℤ) (t : ℤ) : Polynomial (Polynomial ℚ) :=
  C (C (f.1 : ℚ) * X + C ((f.2.2 + t : ℤ) : ℚ)) + C (C (f.2.1 : ℚ)) * X

private noncomputable def stepRisePoly (f : ℤ × ℤ × ℤ) (s : ℤ) : Polynomial (Polynomial ℚ) :=
  if 0 ≤ s then ∏ t ∈ range s.toNat, bivarLin f (1 + t) else 1

private noncomputable def stepFallPoly (f : ℤ × ℤ × ℤ) (s : ℤ) : Polynomial (Polynomial ℚ) :=
  if s < 0 then ∏ t ∈ range (-s).toNat, bivarLin f (s + 1 + t) else 1

private theorem factorial_lin_shift {f : ℤ × ℤ × ℤ} {n k dn dk : ℤ}
    (h0 : 0 ≤ f.1 * n + f.2.1 * k + f.2.2) (h1 : 0 ≤ f.1 * (n + dn) + f.2.1 * (k + dk) + f.2.2) :
    let s := f.1 * dn + f.2.1 * dk
    (Nat.factorial (f.1 * (n + dn) + f.2.1 * (k + dk) + f.2.2).toNat : ℚ) *
        evalBivarPoly (stepFallPoly f s) n k =
      (Nat.factorial (f.1 * n + f.2.1 * k + f.2.2).toNat : ℚ) *
        evalBivarPoly (stepRisePoly f s) n k ∧
      0 < evalBivarPoly (stepFallPoly f s) n k ∧ 0 < evalBivarPoly (stepRisePoly f s) n k := by
  dsimp only; set m := f.1 * n + f.2.1 * k + f.2.2; set s := f.1 * dn + f.2.1 * dk
  have hms : f.1 * (n + dn) + f.2.1 * (k + dk) + f.2.2 = m + s := by ring
  rw [hms] at h1 ⊢
  have hlin (d0 : ℤ) : evalBivarPoly (bivarLin f d0) n k =
      (f.1 : ℚ) * n + (f.2.1 : ℚ) * k + ((f.2.2 + d0 : ℤ) : ℚ) := by
    simp [evalBivarPoly, bivarLin]; ring
  have hprod (r : ℕ) (u d0 : ℤ) (hu : 0 ≤ u) (hud : u = m + d0) :
      (Nat.factorial (u.toNat + r) : ℚ) = (Nat.factorial u.toNat : ℚ) *
        evalBivarPoly (∏ t ∈ range r, bivarLin f (d0 + 1 + t)) n k ∧
      0 < evalBivarPoly (∏ t ∈ range r, bivarLin f (d0 + 1 + t)) n k := by
    induction r with
    | zero => simp [evalBivarPoly]
    | succ r ih =>
      have hm : evalBivarPoly (∏ t ∈ range (r + 1), bivarLin f (d0 + 1 + t)) n k =
          evalBivarPoly (∏ t ∈ range r, bivarLin f (d0 + 1 + t)) n k *
            evalBivarPoly (bivarLin f (d0 + 1 + r)) n k := by
        simp [evalBivarPoly, prod_range_succ]
      have hv : evalBivarPoly (bivarLin f (d0 + 1 + r)) n k = (u.toNat + r + 1 : ℚ) := by
        have hut : (u.toNat : ℚ) = (u : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hu
        rw [hlin, hut, hud]; dsimp [m]; push_cast; ring
      rw [hm, hv, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, ih.1]
      exact ⟨by push_cast; ring, mul_pos ih.2 (by positivity)⟩
  by_cases hs : 0 ≤ s
  · obtain ⟨heq, hpos⟩ := hprod s.toNat m 0 h0 (by ring)
    simp only [zero_add] at heq hpos
    rw [stepRisePoly, ite_eq_left_iff.mpr (fun h ↦ absurd hs h), stepFallPoly,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs)),
      show (m + s).toNat = m.toNat + s.toNat by omega, heq]
    exact ⟨by simp [evalBivarPoly], by simp [evalBivarPoly], hpos⟩
  · obtain ⟨heq, hpos⟩ := hprod (-s).toNat (m + s) s h1 rfl
    rw [stepRisePoly, ite_eq_right_iff.mpr (fun h ↦ absurd h hs), stepFallPoly,
      ite_eq_left_iff.mpr (fun h ↦ absurd (lt_of_not_ge hs) h),
      show m.toNat = (m + s).toNat + (-s).toNat by omega, heq]
    exact ⟨by simp [evalBivarPoly], hpos, by simp [evalBivarPoly]⟩

/-- Specification of a proper hypergeometric term
$F(n, k) = p(n, k) \frac{\prod_{i < I} (a_i n + b_i k + c_i)!}{\prod_{j < J}
(u_j n + v_j k + w_j)!} x^k$ (`main.tex`, Section 2 Definition). -/
structure ProperHypergeomData where
  /-- Positive count $I > 0$ of numerator factorials. -/
  numCount : ℕ
  /-- Positive count $J > 0$ of denominator factorials. -/
  denCount : ℕ
  /-- Positivity $I > 0$. -/
  hNumPos : 0 < numCount
  /-- Positivity $J > 0$. -/
  hDenPos : 0 < denCount
  /-- Bivariate polynomial factor $p(n, k) \in \mathbb{Q}[n, k]$. -/
  poly : Polynomial (Polynomial ℚ)
  /-- Affine triples $(a_i, b_i, c_i)$ for numerator factorials $(a_i n + b_i k + c_i)!$. -/
  numForm : Fin numCount → ℤ × ℤ × ℤ
  /-- Affine triples $(u_j, v_j, w_j)$ for denominator factorials $(u_j n + v_j k + w_j)!$. -/
  denForm : Fin denCount → ℤ × ℤ × ℤ
  /-- Geometric ratio parameter $x \in \mathbb{Q}$. -/
  base : ℚ

/-- Non-negativity domain of all factorial arguments in `D`. -/
def ProperHypergeomData.InDomain (D : ProperHypergeomData) (n k : ℤ) : Prop :=
  (∀ i, 0 ≤ (D.numForm i).1 * n + (D.numForm i).2.1 * k + (D.numForm i).2.2) ∧
    (∀ j, 0 ≤ (D.denForm j).1 * n + (D.denForm j).2.1 * k + (D.denForm j).2.2)

/-- Pointwise evaluation of `ProperHypergeomData` on $\mathbb{Z}^2$. -/
noncomputable def ProperHypergeomData.eval (D : ProperHypergeomData) (n k : ℤ) : ℚ :=
  evalBivarPoly D.poly n k *
    ((∏ i, (Nat.factorial ((D.numForm i).1 * n + (D.numForm i).2.1 * k +
        (D.numForm i).2.2).toNat : ℚ)) /
      (∏ j, (Nat.factorial ((D.denForm j).1 * n + (D.denForm j).2.1 * k +
        (D.denForm j).2.2).toNat : ℚ))) * D.base ^ k

/-- Predicate asserting that $F : \mathbb{Z} \to \mathbb{Z} \to \mathbb{Q}$ is proper
hypergeometric on a region $S \subseteq \mathbb{Z}^2$, i.e. admits a `ProperHypergeomData`
specification whose factorial non-negativity domain contains $S$ and whose evaluation agrees
with $F$ on $S$. -/
def IsProperHypergeometricOn (S : Set (ℤ × ℤ)) (F : ℤ → ℤ → ℚ) : Prop :=
  ∃ D : ProperHypergeomData, ∀ n k, (n, k) ∈ S → D.InDomain n k ∧ F n k = D.eval n k

private theorem ProperHypergeomData.ratio_step (D : ProperHypergeomData) (dn dk : ℤ)
    (hbase : dk = 0 ∨ D.base ≠ 0) :
    ∃ P Q : Polynomial (Polynomial ℚ), ∀ n k : ℤ,
      D.InDomain n k → D.InDomain (n + dn) (k + dk) → D.eval n k ≠ 0 →
        evalBivarPoly Q n k ≠ 0 ∧
          D.eval (n + dn) (k + dk) / D.eval n k = evalBivarPoly P n k / evalBivarPoly Q n k := by
  let pS := (D.poly.map (compRingHom (X + C (dn : ℚ)))).comp (X + C (C (dk : ℚ)))
  let sn (i : Fin D.numCount) := (D.numForm i).1 * dn + (D.numForm i).2.1 * dk
  let sd (j : Fin D.denCount) := (D.denForm j).1 * dn + (D.denForm j).2.1 * dk
  let P := C (C (D.base ^ dk)) * pS * (∏ i, stepRisePoly (D.numForm i) (sn i)) *
    (∏ j, stepFallPoly (D.denForm j) (sd j))
  let Q := D.poly * (∏ i, stepFallPoly (D.numForm i) (sn i)) *
    (∏ j, stepRisePoly (D.denForm j) (sd j))
  refine ⟨P, Q, fun n k h0 h1 hne ↦ ?_⟩
  have hp_ne : evalBivarPoly D.poly n k ≠ 0 := fun hp0 ↦ hne (by simp [eval, hp0])
  have hemul (A B : Polynomial (Polynomial ℚ)) :
      evalBivarPoly (A * B) n k = evalBivarPoly A n k * evalBivarPoly B n k := by
    simp [evalBivarPoly]
  have heprod {m : ℕ} (g : Fin m → Polynomial (Polynomial ℚ)) :
      evalBivarPoly (∏ i, g i) n k = ∏ i, evalBivarPoly (g i) n k := by
    simp [evalBivarPoly, Polynomial.map_prod, eval_prod]
  have hp_s : evalBivarPoly pS n k =
      evalBivarPoly D.poly ((n + dn : ℤ) : ℚ) ((k + dk : ℤ) : ℚ) := by
    have hmap : Polynomial.map (evalRingHom ((n : ℚ) + (dn : ℚ))) D.poly =
        Polynomial.map (evalRingHom (n : ℚ)) (D.poly.map (compRingHom (X + C (dn : ℚ)))) := by
      rw [Polynomial.map_map]; congr 1
      apply Polynomial.ringHom_ext'
      · ext q; simp [compRingHom]
      · simp [compRingHom]
    simp only [pS, evalBivarPoly, Polynomial.map_comp, eval_comp, Int.cast_add, hmap]
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, coe_evalRingHom, eval_C,
      eval_add, eval_X]
  have hnum := fun i ↦ factorial_lin_shift (h0.1 i) (h1.1 i)
  have hden := fun j ↦ factorial_lin_shift (h0.2 j) (h1.2 j)
  have hAn := prod_congr (s₁ := univ) rfl fun i _ ↦ (hnum i).1
  have hBn := prod_congr (s₁ := univ) rfl fun j _ ↦ (hden j).1
  rw [prod_mul_distrib, prod_mul_distrib] at hAn hBn
  have hQ_ev : evalBivarPoly Q n k = evalBivarPoly D.poly n k *
      (∏ i, evalBivarPoly (stepFallPoly (D.numForm i) (sn i)) n k) *
      (∏ j, evalBivarPoly (stepRisePoly (D.denForm j) (sd j)) n k) := by
    dsimp only [Q]; rw [hemul, hemul, heprod, heprod]
  have hP_ev : evalBivarPoly P n k = D.base ^ dk *
      evalBivarPoly D.poly ((n + dn : ℤ) : ℚ) ((k + dk : ℤ) : ℚ) *
      (∏ i, evalBivarPoly (stepRisePoly (D.numForm i) (sn i)) n k) *
      (∏ j, evalBivarPoly (stepFallPoly (D.denForm j) (sd j)) n k) := by
    dsimp only [P]; rw [hemul, hemul, hemul, hp_s, heprod, heprod]
    congr 3; simp [evalBivarPoly]
  have hQ_ne : evalBivarPoly Q n k ≠ 0 := hQ_ev ▸ mul_ne_zero
    (mul_ne_zero hp_ne (prod_ne_zero_iff.mpr fun i _ ↦ ((hnum i).2.1).ne'))
    (prod_ne_zero_iff.mpr fun j _ ↦ ((hden j).2.2).ne')
  have hz : D.base ^ (k + dk) = D.base ^ k * D.base ^ dk := by
    rcases hbase with rfl | hb0 <;> [simp; exact zpow_add₀ hb0 k dk]
  have hd0 : (∏ j, (Nat.factorial ((D.denForm j).1 * n + (D.denForm j).2.1 * k +
      (D.denForm j).2.2).toNat : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd1 : (∏ j, (Nat.factorial ((D.denForm j).1 * (n + dn) + (D.denForm j).2.1 * (k + dk) +
      (D.denForm j).2.2).toNat : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine ⟨hQ_ne, (div_eq_div_iff hne hQ_ne).mpr ?_⟩
  dsimp only [sn, sd] at hP_ev hQ_ev
  rw [eval, eval, hP_ev, hQ_ev, hz]; field_simp [hd0, hd1]
  set fn0 := ∏ i, (Nat.factorial ((D.numForm i).1 * n + (D.numForm i).2.1 * k +
    (D.numForm i).2.2).toNat : ℚ)
  set fd0 := ∏ j, (Nat.factorial ((D.denForm j).1 * n + (D.denForm j).2.1 * k +
    (D.denForm j).2.2).toNat : ℚ)
  set rn := ∏ i, evalBivarPoly (stepRisePoly (D.numForm i)
    ((D.numForm i).1 * dn + (D.numForm i).2.1 * dk)) n k
  set rd := ∏ j, evalBivarPoly (stepRisePoly (D.denForm j)
    ((D.denForm j).1 * dn + (D.denForm j).2.1 * dk)) n k
  linear_combination D.base ^ dk * evalBivarPoly D.poly ((n + dn : ℤ) : ℚ) ((k + dk : ℤ) : ℚ) *
    D.base ^ k * (fd0 * rd * hAn - fn0 * rn * hBn)

/-- Forward $n$-shift ratio $F(n + 1, k) / F(n, k)$ of a proper hypergeometric term is a bivariate
rational function (`main.tex`, Section 2 Remark). -/
theorem ProperHypergeomData.ratio_succ_n (D : ProperHypergeomData) :
    ∃ P Q : Polynomial (Polynomial ℚ), ∀ n k : ℤ,
      D.InDomain n k → D.InDomain (n + 1) k → D.eval n k ≠ 0 →
        evalBivarPoly Q n k ≠ 0 ∧
          D.eval (n + 1) k / D.eval n k = evalBivarPoly P n k / evalBivarPoly Q n k := by
  simpa using D.ratio_step 1 0 (Or.inl rfl)

/-- Forward $k$-shift ratio $F(n, k + 1) / F(n, k)$ of a proper hypergeometric term with
$x \ne 0$ is a bivariate rational function (`main.tex`, Section 2 Remark). -/
theorem ProperHypergeomData.ratio_succ_k (D : ProperHypergeomData) (hx : D.base ≠ 0) :
    ∃ P Q : Polynomial (Polynomial ℚ), ∀ n k : ℤ,
      D.InDomain n k → D.InDomain n (k + 1) → D.eval n k ≠ 0 →
        evalBivarPoly Q n k ≠ 0 ∧
          D.eval n (k + 1) / D.eval n k = evalBivarPoly P n k / evalBivarPoly Q n k := by
  simpa using D.ratio_step 0 1 (Or.inr hx)

/-- Forward $n$-shift ratio $F(n + 1, k) / F(n, k)$ of a term satisfying
`IsProperHypergeometricOn S F` is a bivariate rational function on $S$. -/
theorem IsProperHypergeometricOn.ratio_succ_n {S : Set (ℤ × ℤ)} {F : ℤ → ℤ → ℚ}
    (hF : IsProperHypergeometricOn S F) :
    ∃ P Q : Polynomial (Polynomial ℚ), ∀ n k : ℤ,
      (n, k) ∈ S → (n + 1, k) ∈ S → F n k ≠ 0 →
        evalBivarPoly Q n k ≠ 0 ∧
          F (n + 1) k / F n k = evalBivarPoly P n k / evalBivarPoly Q n k := by
  obtain ⟨D, hD⟩ := hF
  obtain ⟨P, Q, hPQ⟩ := D.ratio_succ_n
  refine ⟨P, Q, fun n k h0 h1 hne ↦ ?_⟩
  obtain ⟨hd0, he0⟩ := hD n k h0
  obtain ⟨hd1, he1⟩ := hD (n + 1) k h1
  rw [he0] at hne
  rw [he0, he1]
  exact hPQ n k hd0 hd1 hne

/-- Forward $k$-shift ratio $F(n, k + 1) / F(n, k)$ of a term satisfying
`IsProperHypergeometricOn S F` is a bivariate rational function on $S$. -/
theorem IsProperHypergeometricOn.ratio_succ_k {S : Set (ℤ × ℤ)} {F : ℤ → ℤ → ℚ}
    (hF : IsProperHypergeometricOn S F) :
    ∃ P Q : Polynomial (Polynomial ℚ), ∀ n k : ℤ,
      (n, k) ∈ S → (n, k + 1) ∈ S → F n k ≠ 0 →
        evalBivarPoly Q n k ≠ 0 ∧
          F n (k + 1) / F n k = evalBivarPoly P n k / evalBivarPoly Q n k := by
  obtain ⟨D, hD⟩ := hF
  by_cases hb : D.base = 0
  · refine ⟨0, 1, fun n k h0 h1 hne ↦ ?_⟩
    obtain ⟨_, he0⟩ := hD n k h0
    obtain ⟨_, he1⟩ := hD n (k + 1) h1
    have hk0 : k = 0 := by
      by_contra hk
      apply hne
      rw [he0, ProperHypergeomData.eval, hb, zero_zpow k hk, mul_zero]
    subst hk0
    have he1_zero : F n (0 + 1) = 0 := by
      rw [he1, ProperHypergeomData.eval, hb, zero_zpow (0 + 1) (by decide), mul_zero]
    rw [he1_zero]
    simp [evalBivarPoly]
  · obtain ⟨P, Q, hPQ⟩ := D.ratio_succ_k hb
    refine ⟨P, Q, fun n k h0 h1 hne ↦ ?_⟩
    obtain ⟨hd0, he0⟩ := hD n k h0
    obtain ⟨hd1, he1⟩ := hD n (k + 1) h1
    rw [he0] at hne
    rw [he0, he1]
    exact hPQ n k hd0 hd1 hne

/-- Positive witness: `intBinom` is proper hypergeometric on
$\{(n, k) \in \mathbb{Z}^2 : 0 \le k \le n\}$. -/
theorem isProperHypergeometricOn_intBinom :
    IsProperHypergeometricOn {p : ℤ × ℤ | 0 ≤ p.2 ∧ p.2 ≤ p.1} intBinom := by
  refine ⟨{
    numCount := 1
    denCount := 2
    hNumPos := by decide
    hDenPos := by decide
    poly := 1
    numForm := fun _ ↦ (1, 0, 0)
    denForm := ![(0, 1, 0), (1, -1, 0)]
    base := 1
  }, fun n k ⟨hk, hkn⟩ ↦ ?_⟩
  have hk' : (0 : ℤ) ≤ k := hk
  have hkn' : k ≤ n := hkn
  refine ⟨⟨fun _ ↦ by dsimp only; omega, Fin.forall_fin_two.mpr
    ⟨by simp only [Matrix.cons_val_zero]; omega,
     by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega⟩⟩, ?_⟩
  lift k to ℕ using hk'
  lift n to ℕ using (by omega : 0 ≤ n)
  have hk_le : k ≤ n := by exact_mod_cast hkn'
  rw [intBinom_natCast, ProperHypergeomData.eval]
  simp only [evalBivarPoly, Polynomial.map_one, eval_one, one_mul, Fin.prod_univ_one,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_zpow, mul_one,
    zero_mul, zero_add, add_zero, Int.toNat_natCast]
  rw [show ((n : ℤ) + -1 * (k : ℤ)).toNat = n - k by omega]
  have hfac : (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hfac, ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le

/-- Negative witness: the parity-alternating sequence $(n, k) \mapsto 1$ ($n$ even) or $2$
($n$ odd) is not proper hypergeometric on $\{(n, k) \in \mathbb{Z}^2 : n \ge 0 \wedge k \ge 0\}$. -/
theorem not_isProperHypergeometricOn_even_step :
    ¬ IsProperHypergeometricOn {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (fun n _ ↦ if n % 2 = 0 then 1 else 2) := by
  intro hF
  obtain ⟨P, Q, hPQ⟩ := hF.ratio_succ_n
  have hev0 (R : Polynomial (Polynomial ℚ)) (x : ℚ) :
      evalBivarPoly R x 0 = (R.coeff 0).eval x := by
    rw [evalBivarPoly, ← coeff_zero_eq_eval_zero, coeff_map, coe_evalRingHom]
  have heven : ∀ m : ℕ, (P.coeff 0 - 2 * Q.coeff 0).eval ((2 * m : ℕ) : ℚ) = 0 := by
    intro m
    have hm0 : (2 * (m : ℤ)) % 2 = 0 := by omega
    have hm1 : (2 * (m : ℤ) + 1) % 2 ≠ 0 := by omega
    obtain ⟨hQne, hrat⟩ := hPQ (2 * (m : ℤ)) 0 ⟨by omega, le_rfl⟩ ⟨by omega, le_rfl⟩
      (by split_ifs; norm_num)
    simp only [hm0, hm1, ↓reduceIte, div_one, Int.cast_zero, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, hev0] at hQne hrat
    have hmul : (P.coeff 0).eval (2 * (m : ℚ)) = 2 * (Q.coeff 0).eval (2 * (m : ℚ)) := by
      rw [eq_div_iff hQne] at hrat; linear_combination -hrat
    simp [hmul]
  have hodd : ∀ m : ℕ, (2 * P.coeff 0 - Q.coeff 0).eval ((2 * m + 1 : ℕ) : ℚ) = 0 := by
    intro m
    have hm1 : (2 * (m : ℤ) + 1) % 2 ≠ 0 := by omega
    have hm2 : (2 * (m : ℤ) + 1 + 1) % 2 = 0 := by omega
    obtain ⟨hQne, hrat⟩ := hPQ (2 * (m : ℤ) + 1) 0 ⟨by omega, le_rfl⟩ ⟨by omega, le_rfl⟩
      (by split_ifs <;> norm_num)
    simp only [hm1, hm2, ↓reduceIte, Int.cast_zero, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one, Int.cast_natCast, hev0] at hQne hrat
    have hmul : 2 * (P.coeff 0).eval (2 * (m : ℚ) + 1) =
        (Q.coeff 0).eval (2 * (m : ℚ) + 1) := by
      rw [eq_div_iff hQne] at hrat; linear_combination -2 * hrat
    simp [hmul]
  have hP0 : P.coeff 0 = 2 * Q.coeff 0 := sub_eq_zero.mp <|
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P.coeff 0 - 2 * Q.coeff 0)
      (f := fun m : Fin ((P.coeff 0 - 2 * Q.coeff 0).natDegree + 1) ↦ ((2 * m.1 : ℕ) : ℚ))
      (fun a b hab ↦ Fin.ext (by have : 2 * a.1 = 2 * b.1 := Nat.cast_injective hab; omega))
      (fun m ↦ heven m.1) (by simp)
  have hQ0 : 2 * P.coeff 0 = Q.coeff 0 := sub_eq_zero.mp <|
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (2 * P.coeff 0 - Q.coeff 0)
      (f := fun m : Fin ((2 * P.coeff 0 - Q.coeff 0).natDegree + 1) ↦ ((2 * m.1 + 1 : ℕ) : ℚ))
      (fun a b hab ↦ Fin.ext (by have : 2 * a.1 + 1 = 2 * b.1 + 1 := Nat.cast_injective hab; omega))
      (fun m ↦ hodd m.1) (by simp)
  have hQ_coeff0 : Q.coeff 0 = 0 := by
    have h3 : C (3 : ℚ) * Q.coeff 0 = 0 := by
      rw [map_ofNat]
      linear_combination hQ0 - 2 * hP0
    exact (mul_eq_zero.mp h3).resolve_left (C_ne_zero.mpr (by norm_num))
  have hQ00 := (hPQ 0 0 ⟨le_rfl, le_rfl⟩ ⟨by decide, le_rfl⟩ (by simp)).1
  simp only [Int.cast_zero, hev0, hQ_coeff0, eval_zero] at hQ00
  exact hQ00 rfl

/-! ### Top-Index Hypergeometric Terms, Sums, and Factorial Scales -/

/-- Top-index summand $I$-term `termI b c x y (a + 2 * n) n i`. -/
noncomputable def termI_top (a b c x y : ℤ) (n : ℕ) (i : ℤ) : ℚ :=
  termI b c x y (a + 2 * (n : ℤ)) n i

/-- Definitional unfolding of `termI_top`. -/
theorem termI_top_def (a b c x y : ℤ) (n : ℕ) (i : ℤ) :
    termI_top a b c x y n i = termI b c x y (a + 2 * (n : ℤ)) n i := by rfl

/-- `termI_top` vanishes below $i = 1$. -/
@[simp]
theorem termI_top_of_lt_one {a b c x y : ℤ} {n : ℕ} {i : ℤ} (hi : i < 1) :
    termI_top a b c x y n i = 0 := termI_of_lt_one hi

/-- `termI_top` vanishes above $i = a + 2n$. -/
@[simp]
theorem termI_top_of_gt {a b c x y : ℤ} {n : ℕ} {i : ℤ} (hi : a + 2 * (n : ℤ) < i) :
    termI_top a b c x y n i = 0 := termI_of_gt hi

/-- Top-index specialization $I_{a,b,c,x,y}(a + 2n; n)$. -/
noncomputable def sumI_top (a b c x y : ℤ) (n : ℕ) : ℚ :=
  sumI a b c x y (a + 2 * (n : ℤ)) n

/-- Definitional unfolding of `sumI_top`. -/
theorem sumI_top_def (a b c x y : ℤ) (n : ℕ) :
    sumI_top a b c x y n = sumI a b c x y (a + 2 * (n : ℤ)) n := by rfl

/-- Interval-sum expansion of `sumI_top` in terms of `termI_top`. -/
theorem sumI_top_eq_sum_Icc (a b c x y : ℤ) (n : ℕ) :
    sumI_top a b c x y n = ∑ i ∈ Icc (1 : ℤ) (a + 2 * (n : ℤ)), termI_top a b c x y n i :=
  sumI_eq_sum_Icc a b c x y (a + 2 * (n : ℤ)) n

/-- Top-index summand $F$-term `termF b c x y (a + 2 * n) n s`. -/
noncomputable def termF_top (a b c x y : ℤ) (n : ℕ) (s : ℤ) : ℚ :=
  termF b c x y (a + 2 * (n : ℤ)) n s

/-- Definitional unfolding of `termF_top`. -/
theorem termF_top_def (a b c x y : ℤ) (n : ℕ) (s : ℤ) :
    termF_top a b c x y n s = termF b c x y (a + 2 * (n : ℤ)) n s := by rfl

/-- `termF_top` vanishes below $s = 1$. -/
@[simp]
theorem termF_top_of_lt_one {a b c x y : ℤ} {n : ℕ} {s : ℤ} (hs : s < 1) :
    termF_top a b c x y n s = 0 := termF_of_lt_one hs

/-- `termF_top` vanishes above $s = a + 2n$. -/
@[simp]
theorem termF_top_of_gt {a b c x y : ℤ} {n : ℕ} {s : ℤ} (hs : a + 2 * (n : ℤ) < s) :
    termF_top a b c x y n s = 0 := termF_of_gt hs

/-- Top-index specialization $F_{a,b,c,x,y}(a + 2n; n)$. -/
noncomputable def sumF_top (a b c x y : ℤ) (n : ℕ) : ℚ :=
  sumF b c x y (a + 2 * (n : ℤ)) n

/-- Definitional unfolding of `sumF_top`. -/
theorem sumF_top_def (a b c x y : ℤ) (n : ℕ) :
    sumF_top a b c x y n = sumF b c x y (a + 2 * (n : ℤ)) n := by rfl

/-- Interval-sum expansion of `sumF_top` in terms of `termF_top`. -/
theorem sumF_top_eq_sum_Icc (a b c x y : ℤ) (n : ℕ) :
    sumF_top a b c x y n = ∑ s ∈ Icc (1 : ℤ) (a + 2 * (n : ℤ)), termF_top a b c x y n s :=
  sumF_eq_sum_Icc b c x y (a + 2 * (n : ℤ)) n

/-- Factorial asymptotic scale $(-1)^n (3n+1)! / (n!)^3$ for `sumI_top`. -/
def scaleI (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * (Nat.factorial (3 * n + 1) : ℚ) / (Nat.factorial n : ℚ) ^ 3

/-- Definitional unfolding of `scaleI`. -/
theorem scaleI_def (n : ℕ) :
    scaleI n = (-1 : ℚ) ^ n * (Nat.factorial (3 * n + 1) : ℚ) / (Nat.factorial n : ℚ) ^ 3 := by rfl

/-- `scaleI n` is nonzero for every $n \in \mathbb{N}$. -/
theorem scaleI_ne_zero (n : ℕ) : scaleI n ≠ 0 := by
  rw [scaleI_def]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- Factorial asymptotic scale $(-1)^n (2n)!(3n+1)!(4n)! / ((n!)^3 (6n+2)!)$ for `sumF_top`. -/
def scaleF (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * ((Nat.factorial (2 * n) : ℚ) * (Nat.factorial (3 * n + 1) : ℚ) *
    (Nat.factorial (4 * n) : ℚ)) /
    ((Nat.factorial n : ℚ) ^ 3 * (Nat.factorial (6 * n + 2) : ℚ))

/-- Definitional unfolding of `scaleF`. -/
theorem scaleF_def (n : ℕ) :
    scaleF n = (-1 : ℚ) ^ n * ((Nat.factorial (2 * n) : ℚ) * (Nat.factorial (3 * n + 1) : ℚ) *
      (Nat.factorial (4 * n) : ℚ)) /
      ((Nat.factorial n : ℚ) ^ 3 * (Nat.factorial (6 * n + 2) : ℚ)) := by rfl

/-- `scaleF n` is nonzero for every $n \in \mathbb{N}$. -/
theorem scaleF_ne_zero (n : ℕ) : scaleF n ≠ 0 := by
  rw [scaleF_def]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero n (by norm_num))
      (mul_ne_zero
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
    (mul_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- Homogeneous WZ telescoping helper over $k \in [1, M]$ ($M \ge 0$). -/
theorem sum_Icc_one_wz_eq_zero {M : ℤ} (hM : 0 ≤ M) (G : ℤ → ℚ)
    (hG1 : G 1 = 0) (hGM : G (M + 1) = 0) :
    (∑ k ∈ Icc (1 : ℤ) M, (G (k + 1) - G k)) = 0 := by
  rw [sum_Icc_sub_eq G (by omega), hGM, hG1, sub_zero]

/-! ### Atomic Shift Identities for `termI` and `termF` -/

private theorem neg_one_toNat_succ {k : ℤ} (hk : 0 ≤ k) :
    (-1 : ℚ) ^ (k + 1).toNat = -((-1 : ℚ) ^ k.toNat) := by
  rw [show (k + 1).toNat = k.toNat + 1 by omega, pow_succ]; ring

private theorem cast_factorial_sub_succ {u : ℤ} (hu : 0 ≤ u) :
    (Nat.factorial (u + 1).toNat : ℚ) = ((u + 1 : ℤ) : ℚ) * (Nat.factorial u.toNat : ℚ) := by
  rw [show (u + 1).toNat = u.toNat + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
    show ((u.toNat + 1 : ℕ) : ℚ) = ((u + 1 : ℤ) : ℚ) by
      exact_mod_cast (show (u.toNat + 1 : ℤ) = u + 1 by omega)]

private theorem pochhammerQ_succ_left_cast (m : ℤ) (k : ℕ) :
    pochhammerQ (m : ℚ) (k + 1) = (m : ℚ) * pochhammerQ ((m + 1 : ℤ) : ℚ) k := by
  rw [pochhammerQ_succ_right, mul_comm, ← pochhammerQ_succ_left]; push_cast; rfl

private theorem pochhammerQ_succ_right_add (m k : ℤ) (hk : 0 ≤ k) :
    pochhammerQ (m : ℚ) (k + 1).toNat =
      pochhammerQ (m : ℚ) k.toNat * ((m + k : ℤ) : ℚ) := by
  rw [show (k + 1).toNat = k.toNat + 1 by omega, pochhammerQ_succ_right,
    show (k.toNat : ℚ) = (k : ℚ) by exact_mod_cast Int.toNat_of_nonneg hk]
  push_cast; rfl

private theorem mul_intBinom_succ_succ (n k : ℤ) :
    ((k + 1 : ℤ) : ℚ) * intBinom (n + 1) (k + 1) = ((n + 1 : ℤ) : ℚ) * intBinom n k := by
  have h := mul_intBinom_right (n + 1) (k + 1)
  rwa [show (n + 1) - (k + 1) + 1 = n + 1 - k by ring,
    show k + 1 - 1 = k by ring, mul_intBinom_add_one_left] at h

private theorem termI_denom_ne_zero {j i : ℤ} :
    ((Nat.factorial (j - i).toNat : ℚ) * (Nat.factorial (i - 1).toNat : ℚ)) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private theorem termI_step_i (b c x y j : ℤ) (n : ℕ) (i : ℤ) :
    (i : ℚ) * ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) * ((c + i - y : ℤ) : ℚ) *
        termI b c x y j n (i + 1) =
      -((j - i : ℤ) : ℚ) * ((c + 2 * (n : ℤ) + i : ℤ) : ℚ) *
        ((c + 2 * (n : ℤ) + i + x - y - 1 : ℤ) : ℚ) * termI b c x y j n i := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [termI_of_lt_one (by omega), termI_of_lt_one (by omega), mul_zero, mul_zero]
  rcases eq_or_lt_of_le hi with rfl | hi_pos
  · rw [termI_of_lt_one (i := 0) (by omega)]; simp
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
    have hpow := neg_one_toNat_succ (by omega : 0 ≤ i)
    have hfi : (Nat.factorial (i + 1 - 1).toNat : ℚ) =
        (i : ℚ) * (Nat.factorial (i - 1).toNat : ℚ) := by
      have h := cast_factorial_sub_succ (u := i - 1) (by omega)
      rw [show i - 1 + 1 = i by ring] at h
      simpa only [show i + 1 - 1 = i by ring] using h
    have hfj : (Nat.factorial (j - i).toNat : ℚ) =
        ((j - i : ℤ) : ℚ) * (Nat.factorial (j - (i + 1)).toNat : ℚ) := by
      have h := cast_factorial_sub_succ (u := j - (i + 1)) (by omega)
      rwa [show j - (i + 1) + 1 = j - i by ring] at h
    have hp1 : pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i + 1 - 1).toNat =
        pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
          ((c + 2 * (n : ℤ) + i : ℤ) : ℚ) := by
      have h := pochhammerQ_succ_right_add (c + 2 * (n : ℤ) + 1) (i - 1) (by omega)
      rw [show i - 1 + 1 = i by ring,
        show c + 2 * (n : ℤ) + 1 + (i - 1) = c + 2 * (n : ℤ) + i by ring] at h
      simpa only [show i + 1 - 1 = i by ring] using h
    have hp2 : pochhammerQ ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) (j - i).toNat =
        ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) *
          pochhammerQ ((b + c + 4 * (n : ℤ) + (i + 1) : ℤ) : ℚ) (j - (i + 1)).toNat := by
      rw [show (j - i).toNat = (j - (i + 1)).toNat + 1 by omega, pochhammerQ_succ_left_cast,
        show b + c + 4 * (n : ℤ) + i + 1 = b + c + 4 * (n : ℤ) + (i + 1) by ring]
    have hb' : ((c + i - y : ℤ) : ℚ) *
          intBinom (c + 2 * (n : ℤ) + (i + 1) + x - y - 2) (x + 2 * (n : ℤ) - 1) =
        ((c + 2 * (n : ℤ) + i + x - y - 1 : ℤ) : ℚ) *
          intBinom (c + 2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) := by
      have h := mul_intBinom_add_one_left (c + 2 * (n : ℤ) + i + x - y - 2)
        (k := x + 2 * (n : ℤ) - 1)
      rw [show c + 2 * (n : ℤ) + i + x - y - 2 + 1 - (x + 2 * (n : ℤ) - 1) = c + i - y by ring,
        show ((c + 2 * (n : ℤ) + i + x - y - 2 + 1 : ℤ) : ℚ) =
          ((c + 2 * (n : ℤ) + i + x - y - 1 : ℤ) : ℚ) by push_cast; ring,
        show c + 2 * (n : ℤ) + i + x - y - 2 + 1 =
          c + 2 * (n : ℤ) + (i + 1) + x - y - 2 by ring] at h
      exact h
    rw [hpow, hfi, hfj, hp1, hp2]
    have hd0 := termI_denom_ne_zero (j := j - 1) (i := i)
    rw [show j - 1 - i = j - (i + 1) by ring] at hd0
    have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
    have hji0 : ((j - i : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : j - i ≠ 0)
    field_simp [hd0, hi0, hji0]
    linear_combination
      -pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
        pochhammerQ ((b + c + 4 * (n : ℤ) + (i + 1) : ℤ) : ℚ) (j - (i + 1)).toNat *
        (((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) * ((c + 2 * (n : ℤ) + i : ℤ) : ℚ)) * hb'
  · rw [termI_of_gt (by omega)]; simp
  · rw [termI_of_gt (by omega), termI_of_gt (by omega), mul_zero, mul_zero]

private theorem termI_top_succ_a (a b c x y : ℤ) (n : ℕ) (i : ℤ) :
    ((a + 1 + 2 * (n : ℤ) - i : ℤ) : ℚ) * termI_top (a + 1) b c x y n i =
      ((a + b + c + 6 * (n : ℤ) : ℤ) : ℚ) * termI_top a b c x y n i := by
  by_cases hi1 : 1 ≤ i ∧ i ≤ a + 1 + 2 * (n : ℤ)
  · rcases eq_or_lt_of_le hi1.2 with rfl | hlt
    · rw [termI_top_of_gt (a := a) (by omega)]; simp
    · rw [termI_top_def, termI_top_def,
        termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h),
        termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi1.1, by omega⟩ h)]
      have hfj : (Nat.factorial (a + 1 + 2 * (n : ℤ) - i).toNat : ℚ) =
          ((a + 1 + 2 * (n : ℤ) - i : ℤ) : ℚ) *
            (Nat.factorial (a + 2 * (n : ℤ) - i).toNat : ℚ) := by
        have h := cast_factorial_sub_succ (u := a + 2 * (n : ℤ) - i) (by omega)
        rwa [show a + 2 * (n : ℤ) - i + 1 = a + 1 + 2 * (n : ℤ) - i by ring] at h
      have hp : pochhammerQ ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) (a + 1 + 2 * (n : ℤ) - i).toNat =
          pochhammerQ ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) (a + 2 * (n : ℤ) - i).toNat *
            ((a + b + c + 6 * (n : ℤ) : ℤ) : ℚ) := by
        have h := pochhammerQ_succ_right_add (b + c + 4 * (n : ℤ) + i) (a + 2 * (n : ℤ) - i)
          (by omega)
        rwa [show a + 2 * (n : ℤ) - i + 1 = a + 1 + 2 * (n : ℤ) - i by ring,
          show b + c + 4 * (n : ℤ) + i + (a + 2 * (n : ℤ) - i) = a + b + c + 6 * (n : ℤ) by ring]
          at h
      rw [hfj, hp]
      have hfac := termI_denom_ne_zero (j := a + 2 * (n : ℤ)) (i := i)
      have hna : ((a + 1 + 2 * (n : ℤ) - i : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast (by omega : a + 1 + 2 * (n : ℤ) - i ≠ 0)
      field_simp [hfac, hna]
  · rcases lt_or_ge i 1 with hlt | hge
    · rw [termI_top_of_lt_one hlt, termI_top_of_lt_one hlt, mul_zero, mul_zero]
    · rw [termI_top_of_gt (by omega), termI_top_of_gt (by omega), mul_zero, mul_zero]

private theorem termI_top_succ_b (a b c x y : ℤ) (n : ℕ) (i : ℤ) :
    ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) * termI_top a (b + 1) c x y n i =
      ((a + b + c + 6 * (n : ℤ) : ℤ) : ℚ) * termI_top a b c x y n i := by
  by_cases hi : 1 ≤ i ∧ i ≤ a + 2 * (n : ℤ)
  · rw [termI_top_def, termI_top_def,
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hl := pochhammerQ_succ_left ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ)
      (a + 2 * (n : ℤ) - i).toNat
    have he1 : ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) + 1 =
        ((b + 1 + c + 4 * (n : ℤ) + i : ℤ) : ℚ) := by push_cast; ring
    have he2 : ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) + ((a + 2 * (n : ℤ) - i).toNat : ℚ) =
        ((a + b + c + 6 * (n : ℤ) : ℤ) : ℚ) := by
      rw [show ((a + 2 * (n : ℤ) - i).toNat : ℚ) = ((a + 2 * (n : ℤ) - i : ℤ) : ℚ) by
        exact_mod_cast Int.toNat_of_nonneg (by omega)]
      push_cast; ring
    rw [he1, he2] at hl
    have hfac := termI_denom_ne_zero (j := a + 2 * (n : ℤ)) (i := i)
    field_simp [hfac]
    linear_combination
      intBinom (c + 2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) *
        pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat * hl
  · rcases lt_or_ge i 1 with hlt | hge
    · rw [termI_top_of_lt_one hlt, termI_top_of_lt_one hlt, mul_zero, mul_zero]
    · rw [termI_top_of_gt (by omega), termI_top_of_gt (by omega), mul_zero, mul_zero]

private theorem termI_top_succ_x (a b c x y : ℤ) (n : ℕ) (i : ℤ) :
    ((x + 2 * (n : ℤ) : ℤ) : ℚ) * termI_top a b c (x + 1) y n i =
      ((c + 2 * (n : ℤ) + i + x - y - 1 : ℤ) : ℚ) * termI_top a b c x y n i := by
  by_cases hi : 1 ≤ i ∧ i ≤ a + 2 * (n : ℤ)
  · rw [termI_top_def, termI_top_def,
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hb' : ((x + 2 * (n : ℤ) : ℤ) : ℚ) *
          intBinom (c + 2 * (n : ℤ) + i + (x + 1) - y - 2) (x + 1 + 2 * (n : ℤ) - 1) =
        ((c + 2 * (n : ℤ) + i + x - y - 1 : ℤ) : ℚ) *
          intBinom (c + 2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) := by
      have h := mul_intBinom_succ_succ (c + 2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1)
      rw [show ((x + 2 * (n : ℤ) - 1 + 1 : ℤ) : ℚ) = ((x + 2 * (n : ℤ) : ℤ) : ℚ) by
          push_cast; ring,
        show ((c + 2 * (n : ℤ) + i + x - y - 2 + 1 : ℤ) : ℚ) =
          ((c + 2 * (n : ℤ) + i + x - y - 1 : ℤ) : ℚ) by push_cast; ring,
        show x + 2 * (n : ℤ) - 1 + 1 = x + 1 + 2 * (n : ℤ) - 1 by ring,
        show c + 2 * (n : ℤ) + i + x - y - 2 + 1 =
          c + 2 * (n : ℤ) + i + (x + 1) - y - 2 by ring] at h
      exact h
    have hfac := termI_denom_ne_zero (j := a + 2 * (n : ℤ)) (i := i)
    field_simp [hfac]
    linear_combination
      pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
        pochhammerQ ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) (a + 2 * (n : ℤ) - i).toNat * hb'
  · rcases lt_or_ge i 1 with hlt | hge
    · rw [termI_top_of_lt_one hlt, termI_top_of_lt_one hlt, mul_zero, mul_zero]
    · rw [termI_top_of_gt (by omega), termI_top_of_gt (by omega), mul_zero, mul_zero]

private theorem termI_top_succ_y (a b c x y : ℤ) (n : ℕ) (i : ℤ) :
    ((c + 2 * (n : ℤ) + i + x - y - 2 : ℤ) : ℚ) * termI_top a b c x (y + 1) n i =
      ((c + i - y - 1 : ℤ) : ℚ) * termI_top a b c x y n i := by
  by_cases hi : 1 ≤ i ∧ i ≤ a + 2 * (n : ℤ)
  · rw [termI_top_def, termI_top_def,
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hb' : ((c + 2 * (n : ℤ) + i + x - y - 2 : ℤ) : ℚ) *
          intBinom (c + 2 * (n : ℤ) + i + x - (y + 1) - 2) (x + 2 * (n : ℤ) - 1) =
        ((c + i - y - 1 : ℤ) : ℚ) *
          intBinom (c + 2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) := by
      have h := (mul_intBinom_add_one_left (c + 2 * (n : ℤ) + i + x - (y + 1) - 2)
        (k := x + 2 * (n : ℤ) - 1)).symm
      rw [show c + 2 * (n : ℤ) + i + x - (y + 1) - 2 + 1 - (x + 2 * (n : ℤ) - 1) =
          c + i - y - 1 by ring,
        show c + 2 * (n : ℤ) + i + x - (y + 1) - 2 + 1 =
          c + 2 * (n : ℤ) + i + x - y - 2 by ring] at h
      exact h
    have hfac := termI_denom_ne_zero (j := a + 2 * (n : ℤ)) (i := i)
    field_simp [hfac]
    linear_combination
      pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
        pochhammerQ ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) (a + 2 * (n : ℤ) - i).toNat * hb'
  · rcases lt_or_ge i 1 with hlt | hge
    · rw [termI_top_of_lt_one hlt, termI_top_of_lt_one hlt, mul_zero, mul_zero]
    · rw [termI_top_of_gt (by omega), termI_top_of_gt (by omega), mul_zero, mul_zero]

private theorem termI_top_pascal (a b c x y : ℤ) (n : ℕ) (i : ℤ) :
    termI_top a b c (x + 1) y n i - termI_top a b c (x + 1) (y + 1) n i =
      termI_top a b c x y n i := by
  by_cases hi : 1 ≤ i ∧ i ≤ a + 2 * (n : ℤ)
  · rw [termI_top_def, termI_top_def, termI_top_def,
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hbin' : intBinom (c + 2 * (n : ℤ) + i + (x + 1) - y - 2) (x + 1 + 2 * (n : ℤ) - 1) -
        intBinom (c + 2 * (n : ℤ) + i + (x + 1) - (y + 1) - 2) (x + 1 + 2 * (n : ℤ) - 1) =
        intBinom (c + 2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) := by
      have h := intBinom_add_one_left (c + 2 * (n : ℤ) + i + x - y - 2) (x + 1 + 2 * (n : ℤ) - 1)
      rw [show c + 2 * (n : ℤ) + i + (x + 1) - y - 2 = c + 2 * (n : ℤ) + i + x - y - 2 + 1 by ring,
        show c + 2 * (n : ℤ) + i + (x + 1) - (y + 1) - 2 = c + 2 * (n : ℤ) + i + x - y - 2 by ring,
        show x + 2 * (n : ℤ) - 1 = x + 1 + 2 * (n : ℤ) - 1 - 1 by ring]
      linear_combination h
    have hd := termI_denom_ne_zero (j := a + 2 * (n : ℤ)) (i := i)
    field_simp [hd]
    linear_combination
      pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
        pochhammerQ ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) (a + 2 * (n : ℤ) - i).toNat * hbin'
  · rcases lt_or_ge i 1 with hlt | hge
    · rw [termI_top_of_lt_one hlt, termI_top_of_lt_one hlt, termI_top_of_lt_one hlt, sub_zero]
    · rw [termI_top_of_gt (by omega), termI_top_of_gt (by omega), termI_top_of_gt (by omega),
        sub_zero]

private theorem termI_top_succ_xy (a b c x y : ℤ) (n : ℕ) (i : ℤ) :
    ((x + 2 * (n : ℤ) - 1 : ℤ) : ℚ) * termI_top a b c x (y + 1) n i =
      ((c + i - y - 1 : ℤ) : ℚ) * termI_top a b c (x - 1) y n i := by
  by_cases hi : 1 ≤ i ∧ i ≤ a + 2 * (n : ℤ)
  · rw [termI_top_def, termI_top_def,
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hbr' : ((x + 2 * (n : ℤ) - 1 : ℤ) : ℚ) *
          intBinom (c + 2 * (n : ℤ) + i + x - (y + 1) - 2) (x + 2 * (n : ℤ) - 1) =
        ((c + i - y - 1 : ℤ) : ℚ) *
          intBinom (c + 2 * (n : ℤ) + i + (x - 1) - y - 2) (x - 1 + 2 * (n : ℤ) - 1) := by
      have h := mul_intBinom_right (c + 2 * (n : ℤ) + i + x - (y + 1) - 2) (x + 2 * (n : ℤ) - 1)
      rw [show c + 2 * (n : ℤ) + i + x - (y + 1) - 2 - (x + 2 * (n : ℤ) - 1) + 1 =
          c + i - y - 1 by ring,
        show x + 2 * (n : ℤ) - 1 - 1 = x - 1 + 2 * (n : ℤ) - 1 by ring] at h
      conv_rhs at h =>
        rw [show c + 2 * (n : ℤ) + i + x - (y + 1) - 2 =
            c + 2 * (n : ℤ) + i + (x - 1) - y - 2 by ring]
      exact h
    have hd := termI_denom_ne_zero (j := a + 2 * (n : ℤ)) (i := i)
    field_simp [hd]
    linear_combination
      pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
        pochhammerQ ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) (a + 2 * (n : ℤ) - i).toNat * hbr'
  · rcases lt_or_ge i 1 with hlt | hge
    · rw [termI_top_of_lt_one hlt, termI_top_of_lt_one hlt, mul_zero, mul_zero]
    · rw [termI_top_of_gt (by omega), termI_top_of_gt (by omega), mul_zero, mul_zero]

/-- Non-vanishing of the Pochhammer denominator of `termF`. -/
theorem termF_denom_ne_zero {b c : ℕ} {n : ℕ} {s : ℤ} :
    pochhammerQ (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat ≠ 0 :=
  pochhammerQ_ne_zero_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < b + c + 4 * n + 1)) _

/-- Consecutive-$s$ hypergeometric step identity for `termF`. -/
theorem termF_step_s {b c : ℕ} (x y j : ℤ) (n : ℕ) (s : ℤ) :
    (s : ℚ) * (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + s : ℤ) : ℚ) *
        (((b : ℤ) + s - x : ℤ) : ℚ) * termF b c x y j n (s + 1) =
      -((j - s : ℤ) : ℚ) * (((b : ℤ) + 2 * (n : ℤ) + s : ℤ) : ℚ) *
        (((b : ℤ) + 2 * (n : ℤ) + s - x + y : ℤ) : ℚ) * termF b c x y j n s := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [termF_of_lt_one (by omega), termF_of_lt_one (by omega), mul_zero, mul_zero]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [termF_of_lt_one (s := 0) (by omega)]; simp
  rcases lt_trichotomy s j with hsj | rfl | hsj
  · rw [termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
    have hpow := neg_one_toNat_succ (by omega : 0 ≤ s)
    have hp1 : pochhammerQ (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s + 1 - 1).toNat =
        pochhammerQ (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat *
          (((b : ℤ) + 2 * (n : ℤ) + s : ℤ) : ℚ) := by
      have h := pochhammerQ_succ_right_add ((b : ℤ) + 2 * (n : ℤ) + 1) (s - 1) (by omega)
      rw [show s - 1 + 1 = s by ring,
        show (b : ℤ) + 2 * (n : ℤ) + 1 + (s - 1) = b + 2 * n + s by ring] at h
      simpa only [show s + 1 - 1 = s by ring] using h
    have hp2 : pochhammerQ (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) (s + 1 - 1).toNat =
        pochhammerQ (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat *
          (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + s : ℤ) : ℚ) := by
      have h := pochhammerQ_succ_right_add ((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1) (s - 1) (by omega)
      rw [show s - 1 + 1 = s by ring,
        show (b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 + (s - 1) = b + c + 4 * n + s by ring] at h
      simpa only [show s + 1 - 1 = s by ring] using h
    have hb1' : (s : ℚ) * intBinom (j - 1) (s + 1 - 1) =
        ((j - s : ℤ) : ℚ) * intBinom (j - 1) (s - 1) := by
      have h := mul_intBinom_succ_right (j - 1) (k := s - 1) (by omega)
      rw [show s - 1 + 1 = s by ring, show j - 1 - (s - 1) = j - s by ring] at h
      simpa only [show s + 1 - 1 = s by ring] using h
    have hb2' : (((b : ℤ) + s - x : ℤ) : ℚ) *
          intBinom ((b : ℤ) + 2 * (n : ℤ) + (s + 1) - x + y - 1) ((b : ℤ) + (s + 1) - x - 1) =
        (((b : ℤ) + 2 * (n : ℤ) + s - x + y : ℤ) : ℚ) *
          intBinom ((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1) ((b : ℤ) + s - x - 1) := by
      have h := mul_intBinom_succ_succ ((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1)
        ((b : ℤ) + s - x - 1)
      rw [show (((b : ℤ) + s - x - 1 + 1 : ℤ) : ℚ) = (((b : ℤ) + s - x : ℤ) : ℚ) by
          push_cast; ring,
        show (((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1 + 1 : ℤ) : ℚ) =
          (((b : ℤ) + 2 * (n : ℤ) + s - x + y : ℤ) : ℚ) by push_cast; ring,
        show (b : ℤ) + 2 * (n : ℤ) + s - x + y - 1 + 1 =
          (b : ℤ) + 2 * (n : ℤ) + (s + 1) - x + y - 1 by ring,
        show (b : ℤ) + s - x - 1 + 1 = (b : ℤ) + (s + 1) - x - 1 by ring] at h
      exact h
    rw [hpow, hp1, hp2]
    have hd : pochhammerQ (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat ≠ 0 :=
      termF_denom_ne_zero (b := b) (c := c)
    have hbc0 : (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + s : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : (b : ℤ) + c + 4 * n + s ≠ 0)
    field_simp [hd, hbc0]
    push_cast at hb1' hb2' ⊢
    linear_combination
      -pochhammerQ ((b : ℚ) + 2 * n + 1) (s - 1).toNat *
        (((b : ℚ) + s - x) *
            intBinom ((b : ℤ) + 2 * (n : ℤ) + (s + 1) - x + y - 1) ((b : ℤ) + (s + 1) - x - 1) *
            hb1' +
          ((j : ℚ) - s) * intBinom (j - 1) (s - 1) * hb2')
  · rw [termF_of_gt (by omega)]; simp
  · rw [termF_of_gt (by omega), termF_of_gt (by omega), mul_zero, mul_zero]

/-- Parameter-$a$ shift identity for `termF_top`. -/
theorem termF_top_succ_a (a : ℤ) {b c : ℕ} (x y : ℤ) (n : ℕ) (s : ℤ) :
    ((a + 1 + 2 * (n : ℤ) - s : ℤ) : ℚ) * termF_top (a + 1) b c x y n s =
      ((a + 2 * (n : ℤ) : ℤ) : ℚ) * termF_top a b c x y n s := by
  by_cases hs : 1 ≤ s ∧ s ≤ a + 1 + 2 * (n : ℤ)
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [termF_top_of_gt (a := a) (by omega)]; simp
    · rw [termF_top_def, termF_top_def,
        termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
        termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hs.1, by omega⟩ h)]
      have hb' : ((a + 1 + 2 * (n : ℤ) - s : ℤ) : ℚ) * intBinom (a + 1 + 2 * (n : ℤ) - 1) (s - 1) =
          ((a + 2 * (n : ℤ) : ℤ) : ℚ) * intBinom (a + 2 * (n : ℤ) - 1) (s - 1) := by
        have h := mul_intBinom_add_one_left (a + 2 * (n : ℤ) - 1) (k := s - 1)
        rw [show a + 2 * (n : ℤ) - 1 + 1 - (s - 1) = a + 1 + 2 * (n : ℤ) - s by ring,
          show ((a + 2 * (n : ℤ) - 1 + 1 : ℤ) : ℚ) = ((a + 2 * (n : ℤ) : ℤ) : ℚ) by
            push_cast; ring,
          show a + 2 * (n : ℤ) - 1 + 1 = a + 1 + 2 * (n : ℤ) - 1 by ring] at h
        exact h
      have hd := termF_denom_ne_zero (b := b) (c := c) (n := n) (s := s)
      field_simp [hd]
      linear_combination
        intBinom ((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1) (b + s - x - 1) *
          pochhammerQ (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat * hb'
  · rcases lt_or_ge s 1 with hlt | hge
    · rw [termF_top_of_lt_one hlt, termF_top_of_lt_one hlt, mul_zero, mul_zero]
    · rw [termF_top_of_gt (by omega), termF_top_of_gt (by omega), mul_zero, mul_zero]

/-- Parameter-$c$ shift identity for `termF_top`. -/
theorem termF_top_succ_c (a : ℤ) {b c : ℕ} (x y : ℤ) (n : ℕ) (s : ℤ) :
    (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + s : ℤ) : ℚ) *
        termF_top a b ((c + 1 : ℕ) : ℤ) x y n s =
      (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) * termF_top a b c x y n s := by
  by_cases hs : 1 ≤ s ∧ s ≤ a + 2 * (n : ℤ)
  · rw [termF_top_def, termF_top_def,
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    have hl := pochhammerQ_succ_left (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat
    have he1 : (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) + 1 =
        (((b : ℤ) + ((c + 1 : ℕ) : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
    have he2 : (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) + ((s - 1).toNat : ℚ) =
        (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + s : ℤ) : ℚ) := by
      rw [show ((s - 1).toNat : ℚ) = ((s - 1 : ℤ) : ℚ) by
        exact_mod_cast Int.toNat_of_nonneg (by omega)]
      push_cast; ring
    rw [he1, he2] at hl
    have hd1 := termF_denom_ne_zero (b := b) (c := c) (n := n) (s := s)
    have hd2 := termF_denom_ne_zero (b := b) (c := c + 1) (n := n) (s := s)
    field_simp [hd1, hd2]
    linear_combination
      intBinom (a + 2 * (n : ℤ) - 1) (s - 1) *
        intBinom ((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1) (b + s - x - 1) *
        pochhammerQ (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat * (-hl)
  · rcases lt_or_ge s 1 with hlt | hge
    · rw [termF_top_of_lt_one hlt, termF_top_of_lt_one hlt, mul_zero, mul_zero]
    · rw [termF_top_of_gt (by omega), termF_top_of_gt (by omega), mul_zero, mul_zero]

/-- Combined $(a, c, s)$ step identity for `termF_top`. -/
theorem termF_top_step_s_c (a : ℤ) {b c : ℕ} (x y : ℤ) (n : ℕ) (s : ℤ) :
    (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) * (s : ℚ) *
        (((b : ℤ) + s - x : ℤ) : ℚ) * termF_top (a + 1) b c x y n (s + 1) =
      -((a + 2 * (n : ℤ) : ℤ) : ℚ) * (((b : ℤ) + 2 * (n : ℤ) + s : ℤ) : ℚ) *
        (((b : ℤ) + 2 * (n : ℤ) + s - x + y : ℤ) : ℚ) *
        termF_top a b ((c + 1 : ℕ) : ℤ) x y n s := by
  have h1 := termF_step_s (b := b) (c := c) x y (a + 1 + 2 * (n : ℤ)) n s
  have h2 := termF_top_succ_a a (b := b) (c := c) x y n s
  have h3 := termF_top_succ_c a (b := b) (c := c) x y n s
  rw [show termF b c x y (a + 1 + 2 * (n : ℤ)) n (s + 1) =
      termF_top (a + 1) b c x y n (s + 1) by rfl,
    show termF b c x y (a + 1 + 2 * (n : ℤ)) n s = termF_top (a + 1) b c x y n s by rfl] at h1
  by_cases hs : 0 < s
  · have hbc : (((b : ℤ) + (c : ℤ) + 4 * (n : ℤ) + s : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : (b : ℤ) + c + 4 * n + s ≠ 0)
    apply mul_left_cancel₀ hbc
    linear_combination
      ((b + c + 4 * (n : ℤ) + 1 : ℤ) : ℚ) * h1 -
      ((b + c + 4 * (n : ℤ) + 1 : ℤ) : ℚ) * ((b + 2 * (n : ℤ) + s : ℤ) : ℚ) *
        ((b + 2 * (n : ℤ) + s - x + y : ℤ) : ℚ) * h2 +
      ((a + 2 * (n : ℤ) : ℤ) : ℚ) * ((b + 2 * (n : ℤ) + s : ℤ) : ℚ) *
        ((b + 2 * (n : ℤ) + s - x + y : ℤ) : ℚ) * h3
  · rcases eq_or_lt_of_le (Int.not_lt.mp hs) with rfl | hlt
    · rw [termF_top_of_lt_one (s := 0) (by omega)]; simp
    · rw [termF_top_of_lt_one (s := s + 1) (by omega),
        termF_top_of_lt_one (s := s) (by omega), mul_zero, mul_zero]

/-- Parameter-$y$ shift identity for `termF_top`. -/
theorem termF_top_succ_y (a : ℤ) {b c : ℕ} (x y : ℤ) (n : ℕ) (s : ℤ) :
    ((2 * (n : ℤ) + y + 1 : ℤ) : ℚ) * termF_top a b c x (y + 1) n s =
      (((b : ℤ) + 2 * (n : ℤ) + s - x + y : ℤ) : ℚ) * termF_top a b c x y n s := by
  by_cases hs : 1 ≤ s ∧ s ≤ a + 2 * (n : ℤ)
  · rw [termF_top_def, termF_top_def,
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    have hb' : ((2 * (n : ℤ) + y + 1 : ℤ) : ℚ) *
          intBinom ((b : ℤ) + 2 * (n : ℤ) + s - x + (y + 1) - 1) ((b : ℤ) + s - x - 1) =
        (((b : ℤ) + 2 * (n : ℤ) + s - x + y : ℤ) : ℚ) *
          intBinom ((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1) ((b : ℤ) + s - x - 1) := by
      have h := mul_intBinom_add_one_left ((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1)
        (k := (b : ℤ) + s - x - 1)
      rw [show (b : ℤ) + 2 * (n : ℤ) + s - x + y - 1 + 1 - ((b : ℤ) + s - x - 1) =
          2 * (n : ℤ) + y + 1 by ring,
        show (((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1 + 1 : ℤ) : ℚ) =
          (((b : ℤ) + 2 * (n : ℤ) + s - x + y : ℤ) : ℚ) by push_cast; ring,
        show (b : ℤ) + 2 * (n : ℤ) + s - x + y - 1 + 1 =
          (b : ℤ) + 2 * (n : ℤ) + s - x + (y + 1) - 1 by ring] at h
      exact h
    have hd := termF_denom_ne_zero (b := b) (c := c) (n := n) (s := s)
    field_simp [hd]
    linear_combination
      intBinom (a + 2 * (n : ℤ) - 1) (s - 1) *
        pochhammerQ (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat * hb'
  · rcases lt_or_ge s 1 with hlt | hge
    · rw [termF_top_of_lt_one hlt, termF_top_of_lt_one hlt, mul_zero, mul_zero]
    · rw [termF_top_of_gt (by omega), termF_top_of_gt (by omega), mul_zero, mul_zero]

/-- Pointwise Pascal shift identity for `termF_top`. -/
theorem termF_top_pascal (a : ℤ) {b c : ℕ} (x y : ℤ) (n : ℕ) (s : ℤ) :
    termF_top a b c x (y + 1) n s =
      termF_top a b c x y n s + termF_top a b c (x + 1) (y + 1) n s := by
  by_cases hs : 1 ≤ s ∧ s ≤ a + 2 * (n : ℤ)
  · rw [termF_top_def, termF_top_def, termF_top_def,
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      termF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    have hbin' : intBinom ((b : ℤ) + 2 * (n : ℤ) + s - x + (y + 1) - 1) ((b : ℤ) + s - x - 1) =
        intBinom ((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1) ((b : ℤ) + s - x - 1) +
        intBinom ((b : ℤ) + 2 * (n : ℤ) + s - (x + 1) + (y + 1) - 1)
          ((b : ℤ) + s - (x + 1) - 1) := by
      have h := intBinom_add_one_left ((b : ℤ) + 2 * (n : ℤ) + s - x + y - 1) ((b : ℤ) + s - x - 1)
      rw [show (b : ℤ) + 2 * (n : ℤ) + s - x + (y + 1) - 1 =
          (b : ℤ) + 2 * (n : ℤ) + s - x + y - 1 + 1 by ring,
        show (b : ℤ) + 2 * (n : ℤ) + s - (x + 1) + (y + 1) - 1 =
          (b : ℤ) + 2 * (n : ℤ) + s - x + y - 1 by ring,
        show (b : ℤ) + s - (x + 1) - 1 = (b : ℤ) + s - x - 1 - 1 by ring]
      exact h
    have hd := termF_denom_ne_zero (b := b) (c := c) (n := n) (s := s)
    field_simp [hd]
    linear_combination
      intBinom (a + 2 * (n : ℤ) - 1) (s - 1) *
        pochhammerQ (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat * hbin'
  · rcases lt_or_ge s 1 with hlt | hge
    · rw [termF_top_of_lt_one hlt, termF_top_of_lt_one hlt, termF_top_of_lt_one hlt, add_zero]
    · rw [termF_top_of_gt (by omega), termF_top_of_gt (by omega), termF_top_of_gt (by omega),
        add_zero]

/-! ### WZ Certificates and Recurrences for `sumI_top` -/

private theorem sumI_top_eq_Icc_of_le {a b c M : ℤ} {n : ℕ} (hM : a + 2 * (n : ℤ) ≤ M) (x y : ℤ) :
    sumI_top a b c x y n = ∑ i ∈ Icc (1 : ℤ) M, termI_top a b c x y n i := by
  rw [sumI_top_eq_sum_Icc]
  exact sum_subset (Icc_subset_Icc_right hM) fun i hi hnot ↦ by
    rw [mem_Icc] at hi hnot; exact termI_top_of_gt (by omega)

private theorem arec_poly (aq bq cq nq xq yq iq I0 I1 I2 I2p : ℚ)
    (ha0 : (aq + 1 + 2 * nq - iq) * I1 = (aq + bq + cq + 6 * nq) * I0)
    (ha1 : (aq + 2 + 2 * nq - iq) * I2 = (aq + 1 + bq + cq + 6 * nq) * I1)
    (hstep : iq * (bq + cq + 4 * nq + iq) * (cq + iq - yq) * I2p =
      -(aq + 2 + 2 * nq - iq) * (cq + 2 * nq + iq) * (cq + 2 * nq + iq + xq - yq - 1) * I2) :
    (aq + bq + cq + 6 * nq + 1) *
      (((aq + bq + cq + 6 * nq) * (aq + bq + 2 * nq - xq)) * I0 +
       (-1 - 3 * aq - 2 * aq ^ 2 - 2 * bq - 2 * aq * bq - cq - 2 * aq * cq - bq * cq -
        10 * nq - 12 * aq * nq - 4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 +
        xq + aq * xq + cq * xq + 4 * nq * xq + aq * (yq + 1) + bq * (yq + 1) + 4 * nq * (yq + 1)) *
         I1 +
       ((1 + aq + 2 * nq) * (2 + aq + cq + 2 * nq - (yq + 1))) * I2) =
      (iq + 1 - 1) * (bq + cq + (iq + 1) + 4 * nq - 1) * (-cq - (iq + 1) + yq + 1) * I2p -
      (iq - 1) * (bq + cq + iq + 4 * nq - 1) * (-cq - iq + yq + 1) * I2 := by
  have h1 : (aq + bq + cq + 6 * nq) * I0 = (aq + 1 + 2 * nq - iq) * I1 := ha0.symm
  have h2 : (aq + 1 + bq + cq + 6 * nq) * I1 = (aq + 2 + 2 * nq - iq) * I2 := ha1.symm
  have hrem :
      ((aq + bq + 2 * nq - xq) * (aq + 1 + 2 * nq - iq) +
        (-1 - 3 * aq - 2 * aq ^ 2 - 2 * bq - 2 * aq * bq - cq - 2 * aq * cq - bq * cq -
         10 * nq - 12 * aq * nq - 4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 +
         xq + aq * xq + cq * xq + 4 * nq * xq + aq * (yq + 1) + bq * (yq + 1) +
         4 * nq * (yq + 1))) * (aq + 2 + 2 * nq - iq) +
      (aq + bq + cq + 6 * nq + 1) * ((1 + aq + 2 * nq) * (2 + aq + cq + 2 * nq - (yq + 1))) =
      (aq + 2 + 2 * nq - iq) * (cq + 2 * nq + iq) * (cq + 2 * nq + iq + xq - yq - 1) -
      (iq - 1) * (bq + cq + iq + 4 * nq - 1) * (-cq - iq + yq + 1) := by ring
  calc
    _ = (aq + bq + cq + 6 * nq + 1) * (aq + bq + 2 * nq - xq) * ((aq + bq + cq + 6 * nq) * I0) +
        (aq + bq + cq + 6 * nq + 1) *
          (-1 - 3 * aq - 2 * aq ^ 2 - 2 * bq - 2 * aq * bq - cq - 2 * aq * cq - bq * cq -
           10 * nq - 12 * aq * nq - 4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 +
           xq + aq * xq + cq * xq + 4 * nq * xq + aq * (yq + 1) + bq * (yq + 1) +
           4 * nq * (yq + 1)) * I1 +
        (aq + bq + cq + 6 * nq + 1) * ((1 + aq + 2 * nq) * (2 + aq + cq + 2 * nq - (yq + 1))) *
          I2 := by ring
    _ = ((aq + bq + 2 * nq - xq) * (aq + 1 + 2 * nq - iq) +
          (-1 - 3 * aq - 2 * aq ^ 2 - 2 * bq - 2 * aq * bq - cq - 2 * aq * cq - bq * cq -
           10 * nq - 12 * aq * nq - 4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 +
           xq + aq * xq + cq * xq + 4 * nq * xq + aq * (yq + 1) + bq * (yq + 1) +
           4 * nq * (yq + 1))) * ((aq + 1 + bq + cq + 6 * nq) * I1) +
        (aq + bq + cq + 6 * nq + 1) * ((1 + aq + 2 * nq) * (2 + aq + cq + 2 * nq - (yq + 1))) *
          I2 := by rw [h1]; ring
    _ = (((aq + bq + 2 * nq - xq) * (aq + 1 + 2 * nq - iq) +
          (-1 - 3 * aq - 2 * aq ^ 2 - 2 * bq - 2 * aq * bq - cq - 2 * aq * cq - bq * cq -
           10 * nq - 12 * aq * nq - 4 * bq * nq - 4 * cq * nq - 12 * nq ^ 2 +
           xq + aq * xq + cq * xq + 4 * nq * xq + aq * (yq + 1) + bq * (yq + 1) +
           4 * nq * (yq + 1))) * (aq + 2 + 2 * nq - iq) +
        (aq + bq + cq + 6 * nq + 1) * ((1 + aq + 2 * nq) * (2 + aq + cq + 2 * nq - (yq + 1)))) *
          I2 := by rw [h2]; ring
    _ = -(-(aq + 2 + 2 * nq - iq) * (cq + 2 * nq + iq) * (cq + 2 * nq + iq + xq - yq - 1) * I2) -
        (iq - 1) * (bq + cq + iq + 4 * nq - 1) * (-cq - iq + yq + 1) * I2 := by
      rw [hrem]; ring
    _ = (iq + 1 - 1) * (bq + cq + (iq + 1) + 4 * nq - 1) * (-cq - (iq + 1) + yq + 1) * I2p -
        (iq - 1) * (bq + cq + iq + 4 * nq - 1) * (-cq - iq + yq + 1) * I2 := by
      rw [← hstep]; ring

/-- Repaired `\eqref{arec}` (`main.tex` lines 448--452 with $y \mapsto y + 1$): three-term
recurrence in $a$ for `sumI_top` ($a, b, c \ge 0$). -/
theorem repaired_arec_sumI_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    ((((a : ℤ) + b + c + 6 * n) * (a + b + 2 * n - x) : ℤ) : ℚ) * sumI_top a b c x y n +
      ((-1 - 3 * (a : ℤ) - 2 * a ^ 2 - 2 * b - 2 * a * b - c - 2 * a * c - b * c -
        10 * n - 12 * a * n - 4 * b * n - 4 * c * n - 12 * n ^ 2 +
        x + a * x + c * x + 4 * n * x + a * (y + 1) + b * (y + 1) +
        4 * n * (y + 1) : ℤ) : ℚ) * sumI_top (a + 1) b c x y n +
      (((1 + (a : ℤ) + 2 * n) * (2 + a + c + 2 * n - (y + 1)) : ℤ) : ℚ) *
        sumI_top (a + 2) b c x y n = 0 := by
  let M : ℤ := (a : ℤ) + 2 + 2 * (n : ℤ)
  have hmult : (((a : ℤ) + b + c + 6 * n + 1 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : (a : ℤ) + b + c + 6 * n + 1 ≠ 0)
  apply mul_left_cancel₀ hmult
  rw [mul_zero, sumI_top_eq_Icc_of_le (a := a) (M := M) (by omega) x y,
    sumI_top_eq_Icc_of_le (a := a + 1) (M := M) (by omega) x y,
    sumI_top_eq_Icc_of_le (a := a + 2) (M := M) (by omega) x y]
  let G : ℤ → ℚ := fun i ↦ (i - 1 : ℚ) * (((b : ℤ) + c + i + 4 * n - 1 : ℤ) : ℚ) *
    ((-(c : ℤ) - i + y + 1 : ℤ) : ℚ) * termI_top (a + 2) b c x y n i
  have hcert : ∀ i ∈ Icc (1 : ℤ) M,
      (((a : ℤ) + b + c + 6 * n + 1 : ℤ) : ℚ) *
        (((((a : ℤ) + b + c + 6 * n) * (a + b + 2 * n - x) : ℤ) : ℚ) *
            termI_top a b c x y n i +
          ((-1 - 3 * (a : ℤ) - 2 * a ^ 2 - 2 * b - 2 * a * b - c - 2 * a * c - b * c -
            10 * n - 12 * a * n - 4 * b * n - 4 * c * n - 12 * n ^ 2 +
            x + a * x + c * x + 4 * n * x + a * (y + 1) + b * (y + 1) +
            4 * n * (y + 1) : ℤ) : ℚ) * termI_top (a + 1) b c x y n i +
          (((1 + (a : ℤ) + 2 * n) * (2 + a + c + 2 * n - (y + 1)) : ℤ) : ℚ) *
            termI_top (a + 2) b c x y n i) = G (i + 1) - G i := fun i _ ↦ by
    have ha0 := termI_top_succ_a a b c x y n i
    have ha1 := termI_top_succ_a ((a : ℤ) + 1) b c x y n i
    have hstep := termI_step_i b c x y ((a : ℤ) + 2 + 2 * (n : ℤ)) n i
    rw [show termI b c x y ((a : ℤ) + 2 + 2 * (n : ℤ)) n (i + 1) =
        termI_top ((a : ℤ) + 2) b c x y n (i + 1) by rfl,
      show termI b c x y ((a : ℤ) + 2 + 2 * (n : ℤ)) n i =
        termI_top ((a : ℤ) + 2) b c x y n i by rfl] at hstep
    rw [show (a : ℤ) + 1 + 1 = (a : ℤ) + 2 by ring] at ha1
    dsimp only [G]
    push_cast at ha0 ha1 hstep ⊢
    exact arec_poly a b c n x y i (termI_top a b c x y n i)
      (termI_top ((a : ℤ) + 1) b c x y n i) (termI_top ((a : ℤ) + 2) b c x y n i)
      (termI_top ((a : ℤ) + 2) b c x y n (i + 1)) ha0 ha1 hstep
  trans (∑ i ∈ Icc (1 : ℤ) M, (G (i + 1) - G i))
  · simp_rw [mul_sum, ← sum_add_distrib]
    rw [mul_sum]
    exact sum_congr rfl hcert
  · exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
      (by dsimp only [G]; rw [termI_top_of_gt (by omega), mul_zero])

/-- Counterexample showing that the literal printed recurrence `\eqref{arec}` (`main.tex`
lines 448--452, with $y$ in place of $y + 1$) fails at $(a, b, c, x, y, n) = (0, 0, 0, 0, 0, 1)$,
where the left-hand side evaluates to $3 \ne 0$. -/
theorem not_printed_arec_sumI_top :
    let a : ℕ := 0
    let b : ℕ := 0
    let c : ℕ := 0
    let x : ℤ := 0
    let y : ℤ := 0
    let n : ℕ := 1
    ((((a : ℤ) + b + c + 6 * n) * (a + b + 2 * n - x) : ℤ) : ℚ) * sumI_top a b c x y n +
      ((-1 - 3 * (a : ℤ) - 2 * a ^ 2 - 2 * b - 2 * a * b - c - 2 * a * c - b * c -
        10 * n - 12 * a * n - 4 * b * n - 4 * c * n - 12 * n ^ 2 +
        x + a * x + c * x + 4 * n * x + a * y + b * y + 4 * n * y : ℤ) : ℚ) *
        sumI_top (a + 1) b c x y n +
      (((1 + (a : ℤ) + 2 * n) * (2 + a + c + 2 * n - y) : ℤ) : ℚ) *
        sumI_top (a + 2) b c x y n ≠ 0 := by
  dsimp only
  have hrep := repaired_arec_sumI_top (a := 0) (b := 0) (c := 0) 0 0 1
  have hsum1 : sumI_top 1 0 0 0 0 1 = 3 := by
    rw [sumI_top_eq_sum_Icc,
      show Icc (1 : ℤ) ((1 : ℤ) + 2 * ((1 : ℕ) : ℤ)) = {1, 2, 3} by
        ext i; simp only [mem_Icc, mem_insert, mem_singleton]; omega,
      sum_insert (by decide), sum_pair (by decide)]
    simp only [termI_top_def, termI_def]
    norm_num [intBinom_one_right, pochhammerQ_def, prod_range_succ]
  have hsum2 : sumI_top 2 0 0 0 0 1 = 5 := by
    rw [sumI_top_eq_sum_Icc,
      show Icc (1 : ℤ) ((2 : ℤ) + 2 * ((1 : ℕ) : ℤ)) = {1, 2, 3, 4} by
        ext i; simp only [mem_Icc, mem_insert, mem_singleton]; omega,
      sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    simp only [termI_top_def, termI_def]
    norm_num [intBinom_one_right, pochhammerQ_def, prod_range_succ]
  intro hprint
  have hdiff : 4 * sumI_top 1 0 0 0 0 1 - 3 * sumI_top 2 0 0 0 0 1 = 0 := by
    push_cast at hrep hprint
    linear_combination hrep - hprint
  rw [hsum1, hsum2] at hdiff
  norm_num at hdiff

/-- One-step $(a, b) \mapsto (b + 1)$ recurrence for `sumI_top` ($a, b, c \ge 0$). -/
theorem recIb_sumI_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    ((((a : ℤ) + b + c + 6 * n) * (a + b + 2 * n - x) : ℤ) : ℚ) * sumI_top a b c x y n -
      ((((a : ℤ) + 2 * n) * (a + c + 2 * n - y) : ℤ) : ℚ) * sumI_top (a + 1) b c x y n -
      ((((b : ℤ) + 2 * n) * (b + 2 * n - x + y + 1) : ℤ) : ℚ) *
        sumI_top a (b + 1) c x y n = 0 := by
  let M : ℤ := (a : ℤ) + 1 + 2 * (n : ℤ)
  rw [sumI_top_eq_Icc_of_le (a := a) (M := M) (by omega) x y,
    sumI_top_eq_Icc_of_le (a := a + 1) (M := M) (by omega) x y,
    sumI_top_eq_Icc_of_le (a := a) (M := M) (by omega) x y]
  simp_rw [mul_sum, ← sum_sub_distrib]
  let G : ℤ → ℚ := fun i ↦ (i - 1 : ℚ) * (((c : ℤ) + i - y - 1 : ℤ) : ℚ) *
    termI_top (a + 1) b c x y n i
  have hcert : ∀ i ∈ Icc (1 : ℤ) M,
      ((((a : ℤ) + b + c + 6 * n) * (a + b + 2 * n - x) : ℤ) : ℚ) * termI_top a b c x y n i -
        ((((a : ℤ) + 2 * n) * (a + c + 2 * n - y) : ℤ) : ℚ) * termI_top (a + 1) b c x y n i -
        ((((b : ℤ) + 2 * n) * (b + 2 * n - x + y + 1) : ℤ) : ℚ) *
          termI_top a (b + 1) c x y n i = G (i + 1) - G i := fun i hi ↦ by
    rw [mem_Icc] at hi
    have hbc : (((b : ℤ) + c + 4 * n + i : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : (b : ℤ) + c + 4 * n + i ≠ 0)
    apply mul_left_cancel₀ hbc
    have ha := termI_top_succ_a a b c x y n i
    have hb := termI_top_succ_b a b c x y n i
    have hstep := termI_step_i b c x y ((a : ℤ) + 1 + 2 * (n : ℤ)) n i
    rw [show termI b c x y ((a : ℤ) + 1 + 2 * (n : ℤ)) n (i + 1) =
        termI_top ((a : ℤ) + 1) b c x y n (i + 1) by rfl,
      show termI b c x y ((a : ℤ) + 1 + 2 * (n : ℤ)) n i =
        termI_top ((a : ℤ) + 1) b c x y n i by rfl] at hstep
    dsimp only [G]
    push_cast at ha hb hstep ⊢
    linear_combination
      (((a : ℚ) + b + 2 * n - x) * ((b : ℚ) + c + 4 * n + i) -
        ((b : ℚ) + 2 * n) * ((b : ℚ) + 2 * n - x + y + 1)) * (-ha) -
      ((b : ℚ) + 2 * n) * ((b : ℚ) + 2 * n - x + y + 1) * hb - hstep
  rw [sum_congr rfl hcert]
  exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
    (by dsimp only [G]; rw [termI_top_of_gt (by omega), mul_zero])

private theorem recIc_termI_top {a b c : ℕ} (x y : ℤ) (n : ℕ) (i : ℤ) :
    ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) * termI_top (a + 1) b (c + 1) x (y + 1) n i =
      (((a : ℤ) + c + 4 * n + 1 : ℤ) : ℚ) * termI_top (a + 1) (b + 1) c x y n i -
        (((a : ℤ) + b + c + 6 * n + 1 : ℤ) : ℚ) * termI_top a (b + 1) c x y n i := by
  by_cases hi : 1 ≤ i ∧ i ≤ (a : ℤ) + 1 + 2 * (n : ℤ)
  · have ha := termI_top_succ_a (a : ℤ) ((b + 1 : ℕ) : ℤ) (c : ℤ) x y n i
    simp only [Nat.cast_add, Nat.cast_one] at ha ⊢
    have hrel : (((a : ℤ) + 1 + 2 * n - i : ℤ) : ℚ) *
          termI_top ((a : ℤ) + 1) ((b : ℤ) + 1) c x y n i =
        (((a : ℤ) + b + c + 6 * n + 1 : ℤ) : ℚ) *
          termI_top a ((b : ℤ) + 1) c x y n i := by
      push_cast at ha ⊢; linear_combination ha
    rw [← hrel, termI_top_def, termI_top_def,
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi.1, by omega⟩ h),
      termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi.1, by omega⟩ h)]
    have hp1 : ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) *
        pochhammerQ ((c : ℤ) + 1 + 2 * (n : ℤ) + 1 : ℚ) (i - 1).toNat =
        ((c + 2 * (n : ℤ) + i : ℤ) : ℚ) *
          pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat := by
      have h := pochhammerQ_succ_left ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat
      have he1 : ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) + 1 =
          ((c : ℤ) + 1 + 2 * (n : ℤ) + 1 : ℚ) := by push_cast; ring
      have he2 : ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) + ((i - 1).toNat : ℚ) =
          ((c + 2 * (n : ℤ) + i : ℤ) : ℚ) := by
        rw [show ((i - 1).toNat : ℚ) = ((i - 1 : ℤ) : ℚ) by
          exact_mod_cast Int.toNat_of_nonneg (by omega)]
        push_cast; ring
      rwa [he1, he2] at h
    have heq_bin : ((c : ℤ) + 1 + 2 * (n : ℤ) + i + x - (y + 1) - 2) =
        c + 2 * (n : ℤ) + i + x - y - 2 := by omega
    have heq_p2 : (((b : ℤ) + ((c : ℤ) + 1) + 4 * (n : ℤ) + i : ℤ) : ℚ) =
        (((b : ℤ) + 1 + c + 4 * (n : ℤ) + i : ℤ) : ℚ) := by push_cast; ring
    rw [heq_bin, heq_p2]
    have hd := termI_denom_ne_zero (j := (a : ℤ) + 1 + 2 * (n : ℤ)) (i := i)
    field_simp [hd]
    push_cast at hp1 ⊢
    linear_combination
      intBinom ((c : ℤ) + 2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) *
        pochhammerQ ((b : ℚ) + 1 + c + 4 * n + i) ((a : ℤ) + 1 + 2 * (n : ℤ) - i).toNat * hp1
  · rcases lt_or_ge i 1 with hlt | hge
    · rw [termI_top_of_lt_one hlt, termI_top_of_lt_one hlt, termI_top_of_lt_one hlt]; ring
    · rw [termI_top_of_gt (by omega), termI_top_of_gt (by omega), termI_top_of_gt (by omega)]; ring

/-- Pointwise shift relation `recIc` for `sumI_top`. -/
theorem recIc_sumI_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) * sumI_top (a + 1) b (c + 1) x (y + 1) n =
      (((a : ℤ) + c + 4 * n + 1 : ℤ) : ℚ) * sumI_top (a + 1) (b + 1) c x y n -
        (((a : ℤ) + b + c + 6 * n + 1 : ℤ) : ℚ) * sumI_top a (b + 1) c x y n := by
  let M : ℤ := (a : ℤ) + 1 + 2 * (n : ℤ)
  rw [sumI_top_eq_Icc_of_le (a := a + 1) (M := M) (by omega) x (y + 1),
    sumI_top_eq_Icc_of_le (a := a + 1) (M := M) (by omega) x y,
    sumI_top_eq_Icc_of_le (a := a) (M := M) (by omega) x y]
  simp_rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ recIc_termI_top x y n i

/-- One-step $(a, x) \mapsto (x + 1)$ recurrence for `sumI_top` ($a, b, c \ge 0$). -/
theorem recIx_sumI_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    let A : ℤ := a + 2 * n
    let B : ℤ := b + 2 * n
    let C : ℤ := c + 2 * n
    let S : ℤ := A + B + C
    let R : ℤ := A + c - y
    let M : ℤ := A + C + x - y
    let L : ℤ := A + C + 1
    let Ku : ℤ := -(a + b + 2 * n - x - 1)
    ((S * (-M * L + A * S + A * R + S * R + Ku * M) : ℤ) : ℚ) * sumI_top a b c x y n -
      ((A * S * R : ℤ) : ℚ) * sumI_top (a + 1) b c x y n +
      ((S * (a + b + 2 * n - x - 1) * (x + 2 * n) : ℤ) : ℚ) * sumI_top a b c (x + 1) y n = 0 := by
  dsimp only
  let N : ℤ := (a : ℤ) + 1 + 2 * (n : ℤ)
  rw [sumI_top_eq_Icc_of_le (a := a) (M := N) (by omega) x y,
    sumI_top_eq_Icc_of_le (a := a + 1) (M := N) (by omega) x y,
    sumI_top_eq_Icc_of_le (a := a) (M := N) (by omega) (x + 1) y]
  let G : ℤ → ℚ := fun i ↦ (i - 1 : ℚ) * (((b : ℤ) + c + 4 * n + i - 1 : ℤ) : ℚ) *
    (((c : ℤ) + i - y - 1 : ℤ) : ℚ) * termI_top (a + 1) b c x y n i
  have hcert : ∀ i ∈ Icc (1 : ℤ) N,
      ((((a : ℤ) + 2 * n + (b + 2 * n) + (c + 2 * n)) *
          (-((a + 2 * n + (c + 2 * n) + x - y) * (a + 2 * n + (c + 2 * n) + 1)) +
            (a + 2 * n) * (a + 2 * n + (b + 2 * n) + (c + 2 * n)) +
            (a + 2 * n) * (a + 2 * n + c - y) +
            (a + 2 * n + (b + 2 * n) + (c + 2 * n)) * (a + 2 * n + c - y) +
            -(a + b + 2 * n - x - 1) * (a + 2 * n + (c + 2 * n) + x - y)) : ℤ) : ℚ) *
          termI_top a b c x y n i -
        (((a + 2 * n) * (a + 2 * n + (b + 2 * n) + (c + 2 * n)) *
          (a + 2 * n + c - y) : ℤ) : ℚ) * termI_top (a + 1) b c x y n i +
        (((a + 2 * n + (b + 2 * n) + (c + 2 * n)) * (a + b + 2 * n - x - 1) *
          (x + 2 * n) : ℤ) : ℚ) * termI_top a b c (x + 1) y n i = G (i + 1) - G i := fun i _ ↦ by
    have ha := termI_top_succ_a a b c x y n i
    have hx := termI_top_succ_x a b c x y n i
    have hstep := termI_step_i b c x y ((a : ℤ) + 1 + 2 * (n : ℤ)) n i
    rw [show termI b c x y ((a : ℤ) + 1 + 2 * (n : ℤ)) n (i + 1) =
        termI_top ((a : ℤ) + 1) b c x y n (i + 1) by rfl,
      show termI b c x y ((a : ℤ) + 1 + 2 * (n : ℤ)) n i =
        termI_top ((a : ℤ) + 1) b c x y n i by rfl] at hstep
    dsimp only [G]
    push_cast at ha hx hstep ⊢
    linear_combination
      (-((a : ℚ) + 2 * n + (c + 2 * n) + x - y) * ((a : ℚ) + 2 * n + (c + 2 * n) + 1) +
        ((a : ℚ) + 2 * n) * ((a : ℚ) + 2 * n + (b + 2 * n) + (c + 2 * n)) +
        ((a : ℚ) + 2 * n) * ((a : ℚ) + 2 * n + c - y) +
        ((a : ℚ) + 2 * n + (b + 2 * n) + (c + 2 * n)) * ((a : ℚ) + 2 * n + c - y) +
        -((a : ℚ) + b + 2 * n - x - 1) * ((a : ℚ) + 2 * n + (c + 2 * n) + x - y) +
        ((a : ℚ) + b + 2 * n - x - 1) * ((c : ℚ) + 2 * n + i + x - y - 1)) * (-ha) +
      ((a : ℚ) + b + c + 6 * n) * ((a : ℚ) + b + 2 * n - x - 1) * hx - hstep
  trans (∑ i ∈ Icc (1 : ℤ) N, (G (i + 1) - G i))
  · simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ by
      have h := hcert i hi; push_cast at h ⊢; linear_combination h
  · exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
      (by dsimp only [G]; rw [termI_top_of_gt (by omega), mul_zero])

/-- Pointwise Pascal shift relation `recIy` for `sumI_top`. -/
theorem recIy_sumI_top (a b c x y : ℤ) (n : ℕ) :
    sumI_top a b c x (y - 1) n - sumI_top a b c x y n = sumI_top a b c (x - 1) (y - 1) n := by
  rw [sumI_top_eq_sum_Icc, sumI_top_eq_sum_Icc, sumI_top_eq_sum_Icc, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := termI_top_pascal a b c (x - 1) (y - 1) n i
  rwa [show x - 1 + 1 = x by ring, show y - 1 + 1 = y by ring] at h

/-- Second-order $x$-recurrence for `sumI_top` (`main.tex` lines 493--497 with
$y \mapsto y + 1$). -/
theorem recIx2_sumI_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    ((2 * (n : ℤ) + x : ℤ) : ℚ) *
      ((((1 + (c : ℤ) + 2 * n + x - (y + 1)) * (-1 + b + 2 * n - x + (y + 1)) : ℤ) : ℚ) *
          sumI_top a b c x y n +
        ((3 - (a : ℤ) - 2 * b + c - b * c + 2 * n - 4 * b * n - 4 * n ^ 2 + 5 * x -
          a * x - 2 * b * x + c * x + 2 * x ^ 2 - 2 * (y + 1) + a * (y + 1) +
          b * (y + 1) - 2 * x * (y + 1) : ℤ) : ℚ) * sumI_top a b c (x + 1) y n +
        (((-2 + (a : ℤ) + b + 2 * n - x) * (1 + 2 * n + x) : ℤ) : ℚ) *
          sumI_top a b c (x + 2) y n) = 0 := by
  let M : ℤ := (a : ℤ) + 2 * (n : ℤ)
  rw [sumI_top_eq_sum_Icc, sumI_top_eq_sum_Icc, sumI_top_eq_sum_Icc]
  let G : ℤ → ℚ := fun i ↦ (i - 1 : ℚ) * (((b : ℤ) + c + 4 * n + i - 1 : ℤ) : ℚ) *
    ((-(c : ℤ) - i + y + 1 : ℤ) : ℚ) * termI_top a b c x y n i
  have hcert : ∀ i ∈ Icc (1 : ℤ) M,
      ((2 * (n : ℤ) + x : ℤ) : ℚ) *
        ((((1 + (c : ℤ) + 2 * n + x - (y + 1)) * (-1 + b + 2 * n - x + (y + 1)) : ℤ) : ℚ) *
            termI_top a b c x y n i +
          ((3 - (a : ℤ) - 2 * b + c - b * c + 2 * n - 4 * b * n - 4 * n ^ 2 + 5 * x -
            a * x - 2 * b * x + c * x + 2 * x ^ 2 - 2 * (y + 1) + a * (y + 1) +
            b * (y + 1) - 2 * x * (y + 1) : ℤ) : ℚ) * termI_top a b c (x + 1) y n i +
          (((-2 + (a : ℤ) + b + 2 * n - x) * (1 + 2 * n + x) : ℤ) : ℚ) *
            termI_top a b c (x + 2) y n i) = G (i + 1) - G i := fun i _ ↦ by
    have hx0 := termI_top_succ_x a b c x y n i
    have hx1 := termI_top_succ_x a b c (x + 1) y n i
    have hstep := termI_step_i b c x y ((a : ℤ) + 2 * (n : ℤ)) n i
    rw [show termI b c x y ((a : ℤ) + 2 * (n : ℤ)) n (i + 1) =
        termI_top a b c x y n (i + 1) by rfl,
      show termI b c x y ((a : ℤ) + 2 * (n : ℤ)) n i =
        termI_top a b c x y n i by rfl] at hstep
    rw [show x + 1 + 1 = x + 2 by ring] at hx1
    dsimp only [G]
    push_cast at hx0 hx1 hstep ⊢
    linear_combination
      (3 - (a : ℚ) - 2 * b + c - b * c + 2 * n - 4 * b * n - 4 * n ^ 2 + 5 * x -
        a * x - 2 * b * x + c * x + 2 * x ^ 2 - 2 * (y + 1) + a * (y + 1) +
        b * (y + 1) - 2 * x * (y + 1) +
        (-2 + (a : ℚ) + b + 2 * n - x) * ((c : ℚ) + 2 * n + i + x - y)) * hx0 +
      (-2 + (a : ℚ) + b + 2 * n - x) * (2 * (n : ℚ) + x) * hx1 + hstep
  trans (∑ i ∈ Icc (1 : ℤ) M, (G (i + 1) - G i))
  · simp_rw [mul_sum, ← sum_add_distrib]
    rw [mul_sum]
    exact sum_congr rfl hcert
  · exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
      (by dsimp only [G]; rw [termI_top_of_gt (by omega), mul_zero])

/-- Second-order $y$-recurrence for `sumI_top` (`main.tex` lines 503--506 with
$y \mapsto y + 1$). -/
theorem recIy2_sumI_top {a b c : ℕ} (x y : ℤ) (n : ℕ) :
    ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) *
      ((((a : ℤ) + c + 2 * n - (y + 1)) * (2 * n + (y + 1)) : ℤ) : ℚ) *
          sumI_top a b c x y n +
        ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) *
          ((1 - (a : ℤ) - c - b * c - 2 * n - 4 * c * n - 4 * n ^ 2 - x + a * x + c * x +
            2 * (y + 1) - a * (y + 1) + b * (y + 1) - 2 * c * (y + 1) - 2 * x * (y + 1) +
            2 * (y + 1) ^ 2 : ℤ) : ℚ) * sumI_top a b c x (y + 1) n +
        ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) *
          (((-1 + (c : ℤ) + 2 * n + x - (y + 1)) *
            (1 + b + 2 * n - x + (y + 1)) : ℤ) : ℚ) * sumI_top a b c x (y + 2) n = 0 := by
  by_cases hx1 : x + 2 * (n : ℤ) - 1 = 0
  · have hind : ∀ y' : ℤ, sumI_top a b c x y' n = sumI_top a b c x y n := fun y' ↦ by
      rw [sumI_top_eq_sum_Icc, sumI_top_eq_sum_Icc]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mem_Icc] at hi
      rw [termI_top_def, termI_top_def,
        termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        termI_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), hx1]
      simp
    rw [hind (y + 1), hind (y + 2)]
    have hxq : (x : ℚ) = 1 - 2 * (n : ℚ) := by
      have : (x + 2 * (n : ℤ) - 1 : ℚ) = 0 := by exact_mod_cast hx1
      push_cast at this; linarith
    push_cast; rw [hxq]; ring
  · have hne : ((x + 2 * (n : ℤ) - 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hx1
    apply mul_left_cancel₀ hne
    rw [mul_zero, sumI_top_eq_sum_Icc, sumI_top_eq_sum_Icc, sumI_top_eq_sum_Icc]
    let M : ℤ := (a : ℤ) + 2 * (n : ℤ)
    let G : ℤ → ℚ := fun i ↦ ((x + 2 * (n : ℤ) - 1 : ℤ) : ℚ) * (i - 1 : ℚ) *
      (((b : ℤ) + c + i + 4 * n - 1 : ℤ) : ℚ) * ((-(c : ℤ) - i + y + 1 : ℤ) : ℚ) *
      termI_top a b c (x - 2) y n i
    have hcert : ∀ i ∈ Icc (1 : ℤ) M,
        ((x + 2 * (n : ℤ) - 1 : ℤ) : ℚ) *
          (((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) *
              ((((a : ℤ) + c + 2 * n - (y + 1)) * (2 * n + (y + 1)) : ℤ) : ℚ) *
              termI_top a b c x y n i +
            ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) *
              ((1 - (a : ℤ) - c - b * c - 2 * n - 4 * c * n - 4 * n ^ 2 - x + a * x + c * x +
                2 * (y + 1) - a * (y + 1) + b * (y + 1) - 2 * c * (y + 1) - 2 * x * (y + 1) +
                2 * (y + 1) ^ 2 : ℤ) : ℚ) * termI_top a b c x (y + 1) n i +
            ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) *
              (((-1 + (c : ℤ) + 2 * n + x - (y + 1)) *
                (1 + b + 2 * n - x + (y + 1)) : ℤ) : ℚ) * termI_top a b c x (y + 2) n i) =
          G (i + 1) - G i := fun i _ ↦ by
      have hpas0 := termI_top_pascal a b c (x - 1) y n i
      have hpas1 := termI_top_pascal a b c (x - 1) (y + 1) n i
      rw [show x - 1 + 1 = x by ring] at hpas0 hpas1
      rw [show y + 1 + 1 = y + 2 by ring] at hpas1
      have h_y2 := termI_top_succ_xy a b c x (y + 1) n i
      rw [show y + 1 + 1 = y + 2 by ring] at h_y2
      have h_y1 := termI_top_succ_xy a b c (x - 1) y n i
      rw [show x - 1 + 2 * (n : ℤ) - 1 = x + 2 * (n : ℤ) - 2 by ring,
        show x - 1 - 1 = x - 2 by ring] at h_y1
      have hstep := termI_step_i b c (x - 2) y ((a : ℤ) + 2 * (n : ℤ)) n i
      rw [show termI b c (x - 2) y ((a : ℤ) + 2 * (n : ℤ)) n (i + 1) =
          termI_top a b c (x - 2) y n (i + 1) by rfl,
        show termI b c (x - 2) y ((a : ℤ) + 2 * (n : ℤ)) n i =
          termI_top a b c (x - 2) y n i by rfl] at hstep
      have hxy2 : ((x + 2 * (n : ℤ) - 1 : ℤ) : ℚ) * ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) *
          termI_top a b c x (y + 2) n i =
          (((c : ℤ) + i - y - 2 : ℤ) : ℚ) * (((c : ℤ) + i - y - 1 : ℤ) : ℚ) *
          termI_top a b c (x - 2) y n i := by
        rw [show ((c : ℤ) + i - y - 2 : ℤ) = (c : ℤ) + i - (y + 1) - 1 by ring]
        linear_combination ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) * h_y2 +
          (((c : ℤ) + i - (y + 1) - 1 : ℤ) : ℚ) * h_y1
      have hxy1 : ((x + 2 * (n : ℤ) - 1 : ℤ) : ℚ) * ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) *
          termI_top a b c x (y + 1) n i =
          (((c : ℤ) + 2 * n + i + x - y - 3 : ℤ) : ℚ) * (((c : ℤ) + i - y - 1 : ℤ) : ℚ) *
          termI_top a b c (x - 2) y n i := by
        push_cast at hxy2 hpas1 h_y1 ⊢
        linear_combination hxy2 +
          ((x : ℚ) + 2 * n - 1) * ((x : ℚ) + 2 * n - 2) * hpas1 + ((x : ℚ) + 2 * n - 1) * h_y1
      have hxy0 : ((x + 2 * (n : ℤ) - 1 : ℤ) : ℚ) * ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) *
          termI_top a b c x y n i =
          (((c : ℤ) + 2 * n + i + x - y - 2 : ℤ) : ℚ) *
            (((c : ℤ) + 2 * n + i + x - y - 3 : ℤ) : ℚ) * termI_top a b c (x - 2) y n i := by
        have h_x1 := termI_top_succ_x a b c (x - 2) y n i
        rw [show x - 2 + 1 = x - 1 by ring,
          show ((x - 2 + 2 * (n : ℤ) : ℤ) : ℚ) = ((x + 2 * (n : ℤ) - 2 : ℤ) : ℚ) by
            push_cast; ring,
          show ((c + 2 * (n : ℤ) + i + (x - 2) - y - 1 : ℤ) : ℚ) =
            (((c : ℤ) + 2 * n + i + x - y - 3 : ℤ) : ℚ) by push_cast; ring] at h_x1
        push_cast at hxy1 hpas0 h_x1 ⊢
        linear_combination hxy1 +
          ((x : ℚ) + 2 * n - 1) * ((x : ℚ) + 2 * n - 2) * hpas0 + ((x : ℚ) + 2 * n - 1) * h_x1
      dsimp only [G]
      push_cast at hxy0 hxy1 hxy2 hstep ⊢
      linear_combination
        (((a : ℚ) + c + 2 * n - (y + 1)) * (2 * n + (y + 1))) * hxy0 +
        (1 - (a : ℚ) - c - b * c - 2 * n - 4 * c * n - 4 * n ^ 2 - x + a * x + c * x +
          2 * (y + 1) - a * (y + 1) + b * (y + 1) - 2 * c * (y + 1) - 2 * x * (y + 1) +
          2 * (y + 1) ^ 2) * hxy1 +
        ((-1 + (c : ℚ) + 2 * n + x - (y + 1)) * (1 + b + 2 * n - x + (y + 1))) * hxy2 +
        ((x : ℚ) + 2 * n - 1) * hstep
    trans (∑ i ∈ Icc (1 : ℤ) M, (G (i + 1) - G i))
    · simp_rw [mul_sum, ← sum_add_distrib]
      rw [mul_sum]
      exact sum_congr rfl hcert
    · exact sum_Icc_one_wz_eq_zero (by omega) G (by simp [G])
        (by dsimp only [G]; rw [termI_top_of_gt (by omega), mul_zero])

end Papers.arxiv_2607_10449
