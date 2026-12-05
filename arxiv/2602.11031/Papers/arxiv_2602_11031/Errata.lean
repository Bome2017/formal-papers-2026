module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallika Roy, "Endo-Twisted Conjugacy and
   Outer Fixed Points in Solvable Baumslag--Solitar Groups", arXiv:2602.11031,
   https://arxiv.org/abs/2602.11031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11031.OuterFixedPoints

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2602.11031`

This module formalizes concrete counterexamples on `BaumslagSolitar 1 2` (satisfying the standing
assumptions $n = 2 \neq 0, \pm 1$) for the verified compiled-source discrepancies in Mallika Roy,
*"Endo-Twisted Conjugacy and Outer Fixed Points in Solvable Baumslag--Solitar Groups"*
(`arXiv:2602.11031`, `main.tex`):

1. **Zero-exponent indeterminacy in the power and composition formulas**
   (`erratum_calculi_vi_zero_exponent_counterexample`,
   `erratum_composition_ii_zero_exponent_counterexample`):
   At $c = 0$ in `\label{lem: calculs}`(vi) and $c_2 = 0$ in `\label{lem: Composition}`(ii), the
   literal rational quotient $\frac{n^{rc} - 1}{n^c - 1}$ becomes $0/0$ (returning $0$ under
   totalized division in $\mathbb{Q}$), whereas the genuine normal-form power $(a^1 t^0)^2 = a^2
   \neq 1$ and the genuine composition
   $\psi^{II}_{0, 1, 0} \circ \psi^{II}_{0, 0, 1} = \psi^{II}_{0, 1, 0} \neq \psi^{II}_{0, 0, 0}$
   (mapping $t \mapsto a \neq 1$) are nontrivial.
2. **Unconstrained Type-II Diophantine reduction in Case-1 of `\label{thm: main TCP}`**
   (`erratum_case1_typeII_equation_counterexample`):
   In the Case-1 proof of `\label{thm: main TCP}`, substituting $z = pc + x$ as an independent
   integer variable drops the $t$-exponent divisibility constraint $(1 - c) \mid (d_2 - d_1)$
   (from $d = p - pc$), and writing $A = \beta n^r + m_1 n^r(n^c - 1)$ and
   $C = m_2(1 - n^c) - \beta n^r$ for $\beta = \ell / n^q \in \mathbb{Z}[1/n]$ omits clearing
   the denominator $n^q$ (and assumes $r = r_2 - r_1 \ge 0$). On `BaumslagSolitar 1 2`:
   - `ψ₁ = typeIIEnd hn0 0 1` ($c = 1$) with `u₁ = 1`, `v₁ = t 1 2` gives $(A, B, C) = (0, 1, 0)$
     and solution $(x, y, z) = (0, 0, 0)$ without twisted conjugacy;
   - `ψ₂ = typeIIEnd hn0 1 3` ($c = 3$) with `u₂ = 1`, `v₂ = t 1 2` solves
     $2^x + 7y - 2^z = 0$ at $(0, 0, 0)$ without twisted conjugacy;
   - $\beta_3 = 1/2$ and $r = 0$ yield $\beta_3 \cdot 2^r = 1/2 \notin \mathbb{Z}$.
3. **Dependence on $g_1$ and arbitrary right conjugators in `\label{prop: TCP WFP}` and its
   Corollary**
   (`erratum_prop_TCP_WFP_no_independent_conjugator`,
   `erratum_cor_WFOP_arbitrary_conjugator_counterexample`):
   In `BaumslagSolitar 1 2` with $u = 1$, $\beta = 1$, and $f = a \in \mathrm{Fix}(\psi^I)$, both
   $g_1 = 1$ and $g_1 = t$ witness $\psi^I(g_1^{-1} a g_1) = g_1^{-1} f g_1$, yet no single
   element $g'$ satisfies $u^{-1} = (g_1 \varphi_x)^{-1} g' g_1$ simultaneously for both $g_1 = 1$
   and $g_1 = t$; moreover, taking the right conjugator $g' = a^{1/2}$ of $a$ to $f$ yields an
   element for which no $g \in \mathrm{BS}(1, 2)$ satisfies $u^{-1} = (g \varphi_x)^{-1} g' g$.

## Main declarations

- `Papers.arxiv_2602_11031.erratum_calculi_vi_zero_exponent_counterexample`
- `Papers.arxiv_2602_11031.erratum_composition_ii_zero_exponent_counterexample`
- `Papers.arxiv_2602_11031.erratum_case1_typeII_equation_counterexample`
- `Papers.arxiv_2602_11031.erratum_prop_TCP_WFP_no_independent_conjugator`
- `Papers.arxiv_2602_11031.erratum_cor_WFOP_arbitrary_conjugator_counterexample`

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2602.11031v1`):
- Lemma 2.2, item (vi):
  `Papers.arxiv_2602_11031.erratum_calculi_vi_zero_exponent_counterexample`.
- Lemma 2.5, item (ii):
  `Papers.arxiv_2602_11031.erratum_composition_ii_zero_exponent_counterexample`.
- Theorem 3.2, Case-1 (Type-II) and `\eqref{equ: main endo II-2}`:
  `Papers.arxiv_2602_11031.erratum_case1_typeII_equation_counterexample`.
- Proposition 4.9:
  `Papers.arxiv_2602_11031.erratum_prop_TCP_WFP_no_independent_conjugator`.
- Corollary 4.10 (final Corollary after `\label{prop: TCP WFP}`):
  `Papers.arxiv_2602_11031.erratum_cor_WFOP_arbitrary_conjugator_counterexample`.

## Formalization notes

All five theorems above formalize verified counterexamples on `BaumslagSolitar 1 2` witnessing the
corresponding statement discrepancies in `main.tex`; the repaired
positive theory lives in `NormalForm`, `Endomorphisms`, `EndoTwistedConjReduction`,
`EndoTwistedConjAlgorithm`, and `OuterFixedPoints`.
-/

public section

namespace Papers.arxiv_2602_11031

open BaumslagSolitar

private lemma bsPowA_one_eq_a {n : ℤ} (hn0 : n ≠ 0) : bsPowA hn0 1 = a 1 n := by
  simpa only [Int.cast_one, zpow_one] using bsPowA_intCast hn0 1

private lemma bsNormalForm_ne_one_of_rat {n : ℤ} (hn0 : n ≠ 0) {α : Localization.Away n}
    {c : ℤ} (hα : localizationToRat hn0 α ≠ 0) :
    bsNormalForm hn0 α c ≠ 1 := by
  intro h
  rw [← bsNormalForm_one hn0, bsNormalForm_inj] at h
  apply hα
  rw [h.1, map_zero]

private lemma a_two_ne_one {hn0 : (2 : ℤ) ≠ 0} : a 1 2 ≠ 1 := by
  rw [← bsPowA_one_eq_a hn0, ← mul_one (bsPowA hn0 1), ← zpow_zero (t 1 2), ← bsNormalForm_def]
  exact bsNormalForm_ne_one_of_rat hn0 (by norm_num)

/-! ### Zero-Exponent Quotient Discrepancies -/

section ZeroExponentDiscrepancies

/-- Counterexample on `BaumslagSolitar 1 2` (`n = 2`) showing that the literal rational power
exponent `\frac{n^{rc} - 1}{n^c - 1} \alpha` fails at `c = 0`: for `α = 1`, `c = 0`, and
`r = 2`, `(bsNormalForm hn0 1 0) ^ (2 : ℤ)` equals `bsPowA hn0 2 ≠ 1`, while the denominator
`(2 : ℚ) ^ (0 : ℤ) - 1` vanishes (`0 / 0`). -/
theorem erratum_calculi_vi_zero_exponent_counterexample :
    let hn0 : (2 : ℤ) ≠ 0 := by decide
    (bsNormalForm hn0 1 0) ^ (2 : ℤ) = bsPowA hn0 2 ∧
      (bsNormalForm hn0 1 0) ^ (2 : ℤ) ≠ 1 ∧
      (2 : ℚ) ^ (0 : ℤ) - 1 = 0 := by
  intro hn0
  have hpow : (bsNormalForm hn0 1 0) ^ (2 : ℤ) = bsPowA hn0 2 := by
    rw [bsNormalForm_zpow_zero_exp]
    simp
  have hne : (bsNormalForm hn0 1 0) ^ (2 : ℤ) ≠ 1 := by
    rw [hpow, ← mul_one (bsPowA hn0 2), ← zpow_zero (t 1 2), ← bsNormalForm_def]
    exact bsNormalForm_ne_one_of_rat hn0 (by rw [map_ofNat]; norm_num)
  exact ⟨hpow, hne, by norm_num⟩

/-- Counterexample on `BaumslagSolitar 1 2` (`n = 2`) showing that the literal rational
composition coefficient `\frac{n^{c₁ c₂} - 1}{n^{c₂} - 1}` fails at `c₂ = 0`: for `c₁ = 1, β₁ = 0`
and `c₂ = 0, β₂ = 1`, `(typeIIEnd hn0 1 0).comp (typeIIEnd hn0 0 1)` equals `typeIIEnd hn0 1 0` and
sends `t 1 2` to `a 1 2 ≠ 1`, hence is distinct from `typeIIEnd hn0 0 0`, while
`(2 : ℚ) ^ (0 : ℤ) - 1 = 0`. -/
theorem erratum_composition_ii_zero_exponent_counterexample :
    let hn0 : (2 : ℤ) ≠ 0 := by decide
    (typeIIEnd hn0 1 0).comp (typeIIEnd hn0 0 1) = typeIIEnd hn0 1 0 ∧
      (typeIIEnd hn0 1 0).comp (typeIIEnd hn0 0 1) ≠ typeIIEnd hn0 0 0 ∧
      ((typeIIEnd hn0 1 0).comp (typeIIEnd hn0 0 1)) (t 1 2) = a 1 2 ∧
      typeIIEnd hn0 0 0 (t 1 2) = 1 ∧
      a 1 2 ≠ 1 ∧
      (2 : ℚ) ^ (0 : ℤ) - 1 = 0 := by
  intro hn0
  have hcomp : (typeIIEnd hn0 1 0).comp (typeIIEnd hn0 0 1) = typeIIEnd hn0 1 0 := by
    rw [typeIIEnd_comp_typeIIEnd_zero]
    simp
  have ha_ne : a 1 2 ≠ 1 := a_two_ne_one (hn0 := hn0)
  have hne : (typeIIEnd hn0 1 0).comp (typeIIEnd hn0 0 1) ≠ typeIIEnd hn0 0 0 := by
    intro h
    rw [hcomp, typeIIEnd_inj] at h
    have hrat := congrArg (localizationToRat hn0) h.1
    norm_num at hrat
  have ht_comp : ((typeIIEnd hn0 1 0).comp (typeIIEnd hn0 0 1)) (t 1 2) = a 1 2 := by
    rw [hcomp, typeIIEnd_t, zpow_zero, mul_one, bsPowA_one_eq_a hn0]
  have ht_zero : typeIIEnd hn0 0 0 (t 1 2) = 1 := by
    rw [typeIIEnd_t, bsPowA_zero, zpow_zero, mul_one]
  exact ⟨hcomp, hne, ht_comp, ht_zero, ha_ne, by norm_num⟩

end ZeroExponentDiscrepancies

/-! ### Case-1 Type-II Equation Discrepancy -/

section Case1TypeII

/-- Counterexample on `BaumslagSolitar 1 2` (`n = 2`) refuting the unconstrained Case-1 Type-II
Diophantine equation `A * 2^x + B * y + C * 2^z = 0` (`x ≥ 0`, `y, z ∈ ℤ`) and its integrality
claim:
1. For `ψ₁ = typeIIEnd hn0 0 1` (`c = 1`), `u₁ = 1`, `v₁ = t 1 2`, the Case-1 coefficients give
   `(A, B, C) = (0, 1, 0)` and `(0, 0, 0)` solves `A * 2^x + B * y + C * 2^z = 0`, yet
   `¬ RightTwistedConj ψ₁ u₁ v₁`.
2. For `ψ₂ = typeIIEnd hn0 1 3` (`c = 3`), `u₂ = 1`, `v₂ = t 1 2`, `(0, 0, 0)` solves
   `1 * 2^x + 7 * y + (-1) * 2^z = 0`, yet `¬ RightTwistedConj ψ₂ u₂ v₂`.
3. For `β₃ = 1/2` (`localizationScaleUnit 2 ^ (-1 : ℤ)`) and `r = 0`, `β₃ * 2^r` is not an
   integer in `ℚ`. -/
theorem erratum_case1_typeII_equation_counterexample :
    let hn0 : (2 : ℤ) ≠ 0 := by decide
    let ψ₁ := typeIIEnd hn0 0 1
    let u₁ : BaumslagSolitar 1 2 := 1
    let v₁ : BaumslagSolitar 1 2 := t 1 2
    let A₁ : ℤ := 0 * (2 : ℤ) ^ (0 : ℕ) + 0 * (2 : ℤ) ^ (0 : ℕ) * ((2 : ℤ) ^ (1 : ℕ) - 1)
    let B₁ : ℤ := (2 : ℤ) ^ (0 : ℕ) * ((2 : ℤ) ^ (1 : ℕ) - 1)
    let C₁ : ℤ := 0 * (1 - (2 : ℤ) ^ (1 : ℕ)) - 0 * (2 : ℤ) ^ (0 : ℕ)
    let ψ₂ := typeIIEnd hn0 1 3
    let u₂ : BaumslagSolitar 1 2 := 1
    let v₂ : BaumslagSolitar 1 2 := t 1 2
    let β₃ : Localization.Away (2 : ℤ) :=
      (((localizationScaleUnit 2 ^ (-1 : ℤ) : (Localization.Away (2 : ℤ))ˣ) :
        Localization.Away (2 : ℤ)))
    let r : ℕ := 0
    let x : ℕ := 0
    let y : ℤ := 0
    let z : ℤ := 0
    (A₁ = 0 ∧ B₁ = 1 ∧ C₁ = 0 ∧
        (A₁ : ℚ) * (2 : ℚ) ^ (x : ℤ) + (B₁ : ℚ) * (y : ℚ) + (C₁ : ℚ) * (2 : ℚ) ^ z = 0 ∧
        ¬ RightTwistedConj ψ₁ u₁ v₁) ∧
      ((1 : ℚ) * (2 : ℚ) ^ (x : ℤ) + 7 * (y : ℚ) + (-1 : ℚ) * (2 : ℚ) ^ z = 0 ∧
        ¬ RightTwistedConj ψ₂ u₂ v₂) ∧
      localizationToRat hn0 (β₃ * (2 : Localization.Away (2 : ℤ)) ^ r) ∉
        Set.range (Int.cast : ℤ → ℚ) := by
  intro hn0 ψ₁ u₁ v₁ A₁ B₁ C₁ ψ₂ u₂ v₂ β₃ r x y z
  have hu : (1 : BaumslagSolitar 1 2) = bsNormalForm hn0 0 0 := (bsNormalForm_one hn0).symm
  have hv : t 1 2 = bsNormalForm hn0 0 1 := by
    rw [bsNormalForm_def, bsPowA_zero, one_mul, zpow_one]
  have hnot1 : ¬ RightTwistedConj ψ₁ u₁ v₁ := by
    dsimp only [ψ₁, u₁, v₁]
    rw [hu, hv, rightTwistedConj_typeIIEnd_iff]
    decide
  have hnot2 : ¬ RightTwistedConj ψ₂ u₂ v₂ := by
    dsimp only [ψ₂, u₂, v₂]
    rw [hu, hv, rightTwistedConj_typeIIEnd_iff]
    decide
  have hnonint :
      localizationToRat hn0 (β₃ * (2 : Localization.Away (2 : ℤ)) ^ r) ∉
        Set.range (Int.cast : ℤ → ℚ) := by
    rintro ⟨k, hk⟩
    have hval :
        localizationToRat hn0 (β₃ * (2 : Localization.Away (2 : ℤ)) ^ r) = (1 / 2 : ℚ) := by
      simp only [β₃, r, pow_zero, mul_one, localizationToRat_scaleUnit_zpow]
      norm_num
    rw [hval] at hk
    have hk2 : ((2 * k : ℤ) : ℚ) = 1 := by
      push_cast
      linarith
    have hint : 2 * k = 1 := Int.cast_injective hk2
    omega
  exact ⟨⟨rfl, rfl, rfl, by norm_num, hnot1⟩, ⟨by norm_num, hnot2⟩, hnonint⟩

end Case1TypeII

/-! ### Weakly Outer Fixed Point and Conjugator-Dependence Discrepancies -/

section WeaklyOuterFixedPoints

/-- Counterexample on `BaumslagSolitar 1 2` (`n = 2`) showing that the weakly-fixed-point
conjugator relation admits no `g'` independent of `g₁`: taking `u = 1`, `β = 1`,
`ψI = conjFixedPsiI hn0 1 1`, `x = 1⁻¹ * bsNormalForm hn0 1 1 * 1`, and `f = a 1 2`
(`= bsNormalForm hn0 1 0`), we have `f ∈ TauCeti.fixedSubgroup ψI` and
`ψI (g₁⁻¹ * a 1 2 * g₁) = g₁⁻¹ * f * g₁` for both `g₁ = 1` and `g₁ = t 1 2`, yet no single
`g' : BaumslagSolitar 1 2` satisfies `u⁻¹ = (phiOfZ 2 x hx g₁)⁻¹ * g' * g₁` simultaneously for
`g₁ = 1` and `g₁ = t 1 2`. -/
theorem erratum_prop_TCP_WFP_no_independent_conjugator :
    let hn0 : (2 : ℤ) ≠ 0 := by decide
    let u : BaumslagSolitar 1 2 := 1
    let β : Localization.Away (2 : ℤ) := 1
    let ψI := conjFixedPsiI hn0 u β
    let x := u⁻¹ * bsNormalForm hn0 β 1 * u
    let hx := tcp_fp_conj_rel hn0 u β
    let f : BaumslagSolitar 1 2 := a 1 2
    f = bsNormalForm hn0 1 0 ∧
      f ∈ TauCeti.fixedSubgroup ψI ∧
      ψI ((1 : BaumslagSolitar 1 2)⁻¹ * a 1 2 * 1) = (1 : BaumslagSolitar 1 2)⁻¹ * f * 1 ∧
      ψI ((t 1 2)⁻¹ * a 1 2 * t 1 2) = (t 1 2)⁻¹ * f * t 1 2 ∧
      ¬ ∃ g' : BaumslagSolitar 1 2,
        (1 : BaumslagSolitar 1 2)⁻¹ = (phiOfZ 2 x hx 1)⁻¹ * g' * 1 ∧
        (1 : BaumslagSolitar 1 2)⁻¹ = (phiOfZ 2 x hx (t 1 2))⁻¹ * g' * t 1 2 := by
  intro hn0 u β ψI x hx f
  have hf_nf : f = bsNormalForm hn0 1 0 := by
    dsimp only [f]
    rw [bsNormalForm_def, zpow_zero, mul_one, bsPowA_one_eq_a hn0]
  have hfix : f ∈ TauCeti.fixedSubgroup ψI := by
    rw [TauCeti.mem_fixedSubgroup]
    dsimp only [ψI, u, f]
    rw [conjFixedPsiI_a]
    group
  have hg_one :
      ψI ((1 : BaumslagSolitar 1 2)⁻¹ * a 1 2 * 1) = (1 : BaumslagSolitar 1 2)⁻¹ * f * 1 := by
    simpa [f] using TauCeti.mem_fixedSubgroup.mp hfix
  have hg_t :
      ψI ((t 1 2)⁻¹ * a 1 2 * t 1 2) = (t 1 2)⁻¹ * f * t 1 2 := by
    rw [map_mul, map_mul, map_inv]
    dsimp only [ψI, u, β, f]
    rw [conjFixedPsiI_t, conjFixedPsiI_a, bsNormalForm_def, zpow_one, bsPowA_one_eq_a hn0]
    group
  have hno :
      ¬ ∃ g' : BaumslagSolitar 1 2,
        (1 : BaumslagSolitar 1 2)⁻¹ = (phiOfZ 2 x hx 1)⁻¹ * g' * 1 ∧
        (1 : BaumslagSolitar 1 2)⁻¹ = (phiOfZ 2 x hx (t 1 2))⁻¹ * g' * t 1 2 := by
    rintro ⟨g', h1, ht⟩
    have hg'1 : g' = 1 := by
      simpa using h1.symm
    rw [hg'1, inv_one, phiOfZ_t] at ht
    have hx_eq : x = a 1 2 * t 1 2 := by
      dsimp only [x, u, β]
      rw [inv_one, one_mul, mul_one, bsNormalForm_def, zpow_one, bsPowA_one_eq_a hn0]
    rw [hx_eq] at ht
    have ha1 : a 1 2 = 1 := by
      have hconj := congrArg (fun z : BaumslagSolitar 1 2 ↦ (t 1 2 * z * (t 1 2)⁻¹)⁻¹) ht
      exact (by simpa [mul_assoc] using hconj : 1 = a 1 2).symm
    exact a_two_ne_one (hn0 := hn0) ha1
  exact ⟨hf_nf, hfix, hg_one, hg_t, hno⟩

/-- Counterexample on `BaumslagSolitar 1 2` (`n = 2`) showing that an arbitrary right conjugator
`g'` fails the twisted-conjugacy equation for weakly outer fixed points: with `u = 1`, `β = 1`,
`ψI = conjFixedPsiI hn0 1 1`, `f = a 1 2`, and `w = a 1 2`, `w` is a weakly outer fixed point of
`ψI` relative to `f`, and `g' = bsPowA hn0 (localizationScaleUnit 2 ^ (-1 : ℤ))` satisfies
`(g')⁻¹ * bsNormalForm hn0 (1 + geomSumPow 2 1 0 * 1) 0 * g' = f`, yet there exists no
`g : BaumslagSolitar 1 2` such that `(1 : BaumslagSolitar 1 2)⁻¹ = (phiOfZ 2 x hx g)⁻¹ * g' * g`.
-/
theorem erratum_cor_WFOP_arbitrary_conjugator_counterexample :
    let hn0 : (2 : ℤ) ≠ 0 := by decide
    let u : BaumslagSolitar 1 2 := 1
    let β : Localization.Away (2 : ℤ) := 1
    let ψI := conjFixedPsiI hn0 u β
    let x := u⁻¹ * bsNormalForm hn0 β 1 * u
    let hx := tcp_fp_conj_rel hn0 u β
    let f : BaumslagSolitar 1 2 := a 1 2
    let w : BaumslagSolitar 1 2 := a 1 2
    let g' : BaumslagSolitar 1 2 :=
      bsPowA hn0
        (((localizationScaleUnit 2 ^ (-1 : ℤ) : (Localization.Away (2 : ℤ))ˣ) :
          Localization.Away (2 : ℤ)))
    IsWeaklyOuterFixedPointRel ψI f w ∧
      (g')⁻¹ * bsNormalForm hn0 (1 + geomSumPow 2 1 0 * 1) 0 * g' = f ∧
      ¬ ∃ g : BaumslagSolitar 1 2,
        (1 : BaumslagSolitar 1 2)⁻¹ = (phiOfZ 2 x hx g)⁻¹ * g' * g := by
  intro hn0 u β ψI x hx f w g'
  have hfix : f ∈ TauCeti.fixedSubgroup ψI := by
    rw [TauCeti.mem_fixedSubgroup]
    dsimp only [ψI, u, f]
    rw [conjFixedPsiI_a]
    group
  have hwo : IsWeaklyOuterFixedPointRel ψI f w := by
    rw [isWeaklyOuterFixedPointRel_iff]
    refine ⟨hfix, 1, ?_⟩
    simpa [w] using TauCeti.mem_fixedSubgroup.mp hfix
  let half : Localization.Away (2 : ℤ) :=
    (((localizationScaleUnit 2 ^ (-1 : ℤ) : (Localization.Away (2 : ℤ))ˣ) :
      Localization.Away (2 : ℤ)))
  have hg'_inv : (g')⁻¹ = bsPowA hn0 (-half) := by
    refine inv_eq_of_mul_eq_one_left ?_
    dsimp only [g']
    rw [bsPowA_mul_bsPowA, neg_add_cancel, bsPowA_zero]
  have hconj : (g')⁻¹ * bsNormalForm hn0 (1 + geomSumPow 2 1 0 * 1) 0 * g' = f := by
    rw [geomSumPow_zero_right, zero_mul, add_zero, bsNormalForm_def, zpow_zero, mul_one,
      bsPowA_one_eq_a hn0, hg'_inv]
    dsimp only [g', f]
    rw [← bsPowA_one_eq_a hn0, bsPowA_mul_bsPowA, bsPowA_mul_bsPowA]
    congr 1
    ring
  have hno :
      ¬ ∃ g : BaumslagSolitar 1 2,
        (1 : BaumslagSolitar 1 2)⁻¹ = (phiOfZ 2 x hx g)⁻¹ * g' * g := by
    rintro ⟨g, hg⟩
    obtain ⟨⟨α, c⟩, rfl, -⟩ := existsUnique_bsNormalForm hn0 g
    have hx_eq : x = bsNormalForm hn0 1 1 := by
      dsimp only [x, u, β]
      group
    have hphi_eq : phiOfZ 2 x hx = typeIEnd hn0 1 1 :=
      phiOfZ_eq_typeIEnd hn0 1 hx_eq hx
    have hmul : phiOfZ 2 x hx (bsNormalForm hn0 α c) = g' * bsNormalForm hn0 α c := by
      rw [inv_one] at hg
      calc
        phiOfZ 2 x hx (bsNormalForm hn0 α c)
            = phiOfZ 2 x hx (bsNormalForm hn0 α c) * 1 := by group
        _ = phiOfZ 2 x hx (bsNormalForm hn0 α c) *
              ((phiOfZ 2 x hx (bsNormalForm hn0 α c))⁻¹ * g' * bsNormalForm hn0 α c) := by
            rw [← hg]
        _ = g' * bsNormalForm hn0 α c := by group
    have hg'_nf : g' = bsNormalForm hn0 half 0 := by
      dsimp only [g', half]
      rw [bsNormalForm_def, zpow_zero, mul_one]
    rw [hphi_eq, typeIEnd_bsNormalForm, hg'_nf, bsNormalForm_mul] at hmul
    obtain ⟨hcoeff, -⟩ := (bsNormalForm_inj hn0).mp hmul
    simp only [mul_one, zpow_zero, Units.val_one, one_mul] at hcoeff
    have hgeom : geomSumPow 2 1 c = half := by
      have hsub := congrArg (· - α) hcoeff
      simpa [add_sub_cancel_left] using hsub
    have hrat := congrArg (localizationToRat hn0) hgeom
    have h21 : ((2 : ℤ) : ℚ) ^ (1 : ℤ) ≠ 1 := by norm_num
    rw [localizationToRat_geomSumPow hn0 h21 c] at hrat
    have hpow : (2 : ℚ) ^ c = (3 / 2 : ℚ) := by
      have hhalf : localizationToRat hn0 half = (1 / 2 : ℚ) := by
        rw [show half =
          (((localizationScaleUnit 2 ^ (-1 : ℤ) : (Localization.Away (2 : ℤ))ˣ) :
            Localization.Away (2 : ℤ))) from rfl, localizationToRat_scaleUnit_zpow]
        norm_num
      rw [hhalf] at hrat
      norm_num at hrat
      linarith
    rcases le_or_gt 0 c with hc | hc
    · let k : ℕ := c.toNat
      have hk : (k : ℤ) = c := Int.toNat_of_nonneg hc
      rw [← hk, zpow_natCast] at hpow
      have hmul2 : 2 * 2 ^ k = 3 := by
        have hq : ((2 * 2 ^ k : ℕ) : ℚ) = (3 : ℚ) := by
          push_cast
          linarith
        exact_mod_cast hq
      omega
    · let k : ℕ := (-c).toNat
      have hk_pos : 1 ≤ k := by omega
      have hk : c = -(k : ℤ) := by omega
      rw [hk, zpow_neg, zpow_natCast] at hpow
      have h2k_ne : (2 : ℚ) ^ k ≠ 0 := by positivity
      have hmul3 : 3 * 2 ^ k = 2 := by
        have hq : (3 : ℚ) * (2 : ℚ) ^ k = 2 := by
          field_simp [h2k_ne] at hpow
          linarith
        exact_mod_cast hq
      have h2le : 2 ≤ 2 ^ k := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_pos
      omega
  exact ⟨hwo, hconj, hno⟩

end WeaklyOuterFixedPoints

end Papers.arxiv_2602_11031

end
