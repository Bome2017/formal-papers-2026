module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joaquim Reizi Higuchi, "Three Fixed-Dimension Satisfiability Semantics for Quantum Logic:
Implications and an Explicit Separator", arXiv:2603.06736 (v1), https://arxiv.org/abs/2603.06736.
Original paper copyright (c) 2026 Joaquim Reizi Higuchi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2603_06736/README.md. -/

public import Papers.arxiv_2603_06736.Implications

/-!
# The Explicit Separator $\mathrm{SEP}\text{-}1$ and Separation Theorems (`arXiv:2603.06736v1`)

This module formalizes Sections 4, 5, and 6 of Joaquim Reizi Higuchi's paper
*Three Fixed-Dimension Satisfiability Semantics for Quantum Logic: Implications and an Explicit
Separator* (`arXiv:2603.06736v1`):

* **Section 4 (`The separator SEP-1`)**:
  * Definition of the explicit separator formula
    $$\mathrm{SEP}\text{-}1 :=
      (p \wedge (q \vee r)) \wedge \neg\bigl((p \wedge q) \vee (p \wedge r)\bigr)$$
    both for arbitrary atom indices `p, q, r : Var` (`Papers.arxiv_2603_06736.sep1Of`) and for
    the canonical atoms `pAtom = 0`, `qAtom = 1`, `rAtom = 2` (`Papers.arxiv_2603_06736.sep1`).
  * Global commuting unsatisfiability $\neg\mathrm{Sat}_{\mathrm{COM}}^d(\mathrm{SEP}\text{-}1)$
    for all $d$ (`semCom_sep1Of_eq_zero`, `semCom_sep1_eq_zero`, `not_satCom_sep1Of`,
    `not_satCom_sep1`).
  * Nodewise partial-Boolean definedness of $\mathrm{SEP}\text{-}1$ forcing pairwise commutativity
    of the atom projectors $A = v(p), B = v(q), C = v(r)$ (`sep1Of_definedness`,
    `sep1_definedness`, `isComAdmissible_sep1Of_of_semPba_isSome`,
    `isComAdmissible_sep1_of_semPba_isSome`).
  * Local partial-Boolean unsatisfiability
    $\neg\mathrm{Sat}_{\mathrm{PBA}}^d(\mathrm{SEP}\text{-}1)$ for all $d$
    (`not_satPba_sep1Of`, `not_satPba_sep1`).
  * Standard Hilbert-lattice satisfiability $\mathrm{Sat}_{\mathrm{STD}}^d(\mathrm{SEP}\text{-}1)$
    for every $d \ge 2$ via the explicit subspaces $P = \mathrm{span}(e_1 + e_2)$,
    $Q = \mathrm{span}(e_1)$, $R = \mathrm{span}(e_2)$ (`sep1WitnessP`, `sep1WitnessQ`,
    `sep1WitnessR`, `sep1StdWitnessValuation`, `semStd_sep1_witness_eq`, `satStd_sep1`,
    `satStd_sep1Of`), together with sharpness for $d \le 1$ (`not_satStd_sep1_of_le_one`) and a
    non-commeasurability benchmark for $d \ge 2$ (`not_commeasurable_sep1WitnessP_sep1WitnessQ`,
    `exists_semPba_eq_none`).
* **Section 5 (`Separation theorems`)**:
  * Explicit separation of $\mathrm{STD}$ from $\mathrm{COM}$ for every $d \ge 2$
    (`satStd_and_not_satCom_sep1`, `exists_satStd_and_not_satCom`).
  * Explicit separation of $\mathrm{STD}$ from $\mathrm{PBA}$ for every $d \ge 2$
    (`satStd_and_not_satPba_sep1`, `exists_satStd_and_not_satPba`).
  * Comparison of satisfiability classes
    $\mathsf{SAT}_{\mathrm{COM}}^d \subseteq \mathsf{SAT}_{\mathrm{PBA}}^d \subsetneq
    \mathsf{SAT}_{\mathrm{STD}}^d$ and
    $\mathsf{SAT}_{\mathrm{COM}}^d \subsetneq \mathsf{SAT}_{\mathrm{STD}}^d$ for every $d \ge 2$
    (`satClassCom`, `satClassPba`, `satClassStd`, `satClassCom_subset_satClassPba`,
    `satClassPba_subset_satClassStd`, `satClassPba_ssubset_satClassStd`,
    `satClassCom_ssubset_satClassStd`, `comparison_classes`).
* **Section 6 (`Discussion and open problem`)**:
  * Unconditional dichotomy
    $\mathsf{SAT}_{\mathrm{COM}}^d = \mathsf{SAT}_{\mathrm{PBA}}^d \lor
    \mathsf{SAT}_{\mathrm{COM}}^d \subsetneq \mathsf{SAT}_{\mathrm{PBA}}^d$ and equivalence of
    strict inclusion with the existence of a formula $\psi$ satisfying
    $\mathrm{Sat}_{\mathrm{PBA}}^d(\psi) \wedge \neg\mathrm{Sat}_{\mathrm{COM}}^d(\psi)$
    (`satClassCom_eq_or_ssubset_satClassPba`, `satClassCom_ssubset_satClassPba_iff`,
    `satClassCom_eq_satClassPba_iff`).

## Main declarations

* `Papers.arxiv_2603_06736.pAtom`, `Papers.arxiv_2603_06736.qAtom`,
  `Papers.arxiv_2603_06736.rAtom`
* `Papers.arxiv_2603_06736.sep1Of`, `Papers.arxiv_2603_06736.sep1`
* `Papers.arxiv_2603_06736.semCom_sep1Of_eq_zero`, `Papers.arxiv_2603_06736.semCom_sep1_eq_zero`
* `Papers.arxiv_2603_06736.not_satCom_sep1Of`, `Papers.arxiv_2603_06736.not_satCom_sep1`
* `Papers.arxiv_2603_06736.sep1Of_definedness`, `Papers.arxiv_2603_06736.sep1_definedness`
* `Papers.arxiv_2603_06736.not_satPba_sep1Of`, `Papers.arxiv_2603_06736.not_satPba_sep1`
* `Papers.arxiv_2603_06736.sep1WitnessE1`, `Papers.arxiv_2603_06736.sep1WitnessE2`
* `Papers.arxiv_2603_06736.sep1WitnessP`, `Papers.arxiv_2603_06736.sep1WitnessQ`,
  `Papers.arxiv_2603_06736.sep1WitnessR`
* `Papers.arxiv_2603_06736.sep1StdWitnessValuation`,
  `Papers.arxiv_2603_06736.semStd_sep1_witness_eq`
* `Papers.arxiv_2603_06736.satStd_sep1`, `Papers.arxiv_2603_06736.satStd_sep1Of`,
  `Papers.arxiv_2603_06736.not_satStd_sep1_of_le_one`
* `Papers.arxiv_2603_06736.not_commeasurable_sep1WitnessP_sep1WitnessQ`,
  `Papers.arxiv_2603_06736.exists_semPba_eq_none`
* `Papers.arxiv_2603_06736.satStd_and_not_satCom_sep1`,
  `Papers.arxiv_2603_06736.exists_satStd_and_not_satCom`
* `Papers.arxiv_2603_06736.satStd_and_not_satPba_sep1`,
  `Papers.arxiv_2603_06736.exists_satStd_and_not_satPba`
* `Papers.arxiv_2603_06736.satClassCom`, `Papers.arxiv_2603_06736.satClassPba`,
  `Papers.arxiv_2603_06736.satClassStd`
* `Papers.arxiv_2603_06736.satClassCom_subset_satClassPba`,
  `Papers.arxiv_2603_06736.satClassPba_subset_satClassStd`
* `Papers.arxiv_2603_06736.satClassPba_ssubset_satClassStd`,
  `Papers.arxiv_2603_06736.satClassCom_ssubset_satClassStd`
* `Papers.arxiv_2603_06736.comparison_classes`
* `Papers.arxiv_2603_06736.satClassCom_eq_or_ssubset_satClassPba`,
  `Papers.arxiv_2603_06736.satClassCom_ssubset_satClassPba_iff`,
  `Papers.arxiv_2603_06736.satClassCom_eq_satClassPba_iff`

## Source correspondence

* `P2.tex` (`arXiv:2603.06736v1`, Sections 4–6, lines 441–726):
  * Definition 4.1 (`The separator formula`): `pAtom`, `qAtom`, `rAtom`, `sep1Of`, `sep1`.
  * `\label{thm:sep1-com-unsat}`: `semCom_sep1Of_eq_zero`, `semCom_sep1_eq_zero`,
    `not_satCom_sep1Of`, `not_satCom_sep1`.
  * `\label{lem:sep1-definedness}`: `sep1Of_definedness`, `sep1_definedness`,
    `isComAdmissible_sep1Of_of_semPba_isSome`, `isComAdmissible_sep1_of_semPba_isSome`.
  * `\label{thm:sep1-pba-unsat}`: `not_satPba_sep1Of`, `not_satPba_sep1`.
  * `\label{thm:sep1-std-sat}`: `sep1WitnessP`, `sep1WitnessQ`, `sep1WitnessR`,
    `sep1StdWitnessValuation`, `semStd_sep1_witness_eq`, `satStd_sep1`, `satStd_sep1Of`,
    `not_satStd_sep1_of_le_one`.
  * `\label{thm:std-not-implies-com}`: `satStd_and_not_satCom_sep1`,
    `exists_satStd_and_not_satCom`.
  * `\label{thm:std-not-implies-pba}`: `satStd_and_not_satPba_sep1`,
    `exists_satStd_and_not_satPba`.
  * `\label{cor:comparison-classes}`: `satClassCom`, `satClassPba`, `satClassStd`,
    `satClassCom_subset_satClassPba`, `satClassPba_subset_satClassStd`,
    `satClassPba_ssubset_satClassStd`, `satClassCom_ssubset_satClassStd`, `comparison_classes`.
  * Problem 6.1 (lines 710–726): `satClassCom_eq_or_ssubset_satClassPba`,
    `satClassCom_ssubset_satClassPba_iff`, `satClassCom_eq_satClassPba_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_06736

/-! ### Section 4: The separator formula $\mathrm{SEP}\text{-}1$ -/

/-- Canonical first atom index $p := p_0$. -/
def pAtom : Var := 0

theorem pAtom_def : pAtom = 0 := by rfl

/-- Canonical second atom index $q := p_1$. -/
def qAtom : Var := 1

theorem qAtom_def : qAtom = 1 := by rfl

/-- Canonical third atom index $r := p_2$. -/
def rAtom : Var := 2

theorem rAtom_def : rAtom = 2 := by rfl

/-- The separator formula
$(p \wedge (q \vee r)) \wedge \neg\bigl((p \wedge q) \vee (p \wedge r)\bigr)$
parameterized by three atom indices `p, q, r : Var`. -/
def sep1Of (p q r : Var) : Formula :=
  .conj
    (.conj (.atom p) (.disj (.atom q) (.atom r)))
    (.neg (.disj (.conj (.atom p) (.atom q)) (.conj (.atom p) (.atom r))))

theorem sep1Of_def (p q r : Var) :
    sep1Of p q r =
      .conj
        (.conj (.atom p) (.disj (.atom q) (.atom r)))
        (.neg (.disj (.conj (.atom p) (.atom q)) (.conj (.atom p) (.atom r)))) := by
  rfl

/-- The explicit separator formula
$\mathrm{SEP}\text{-}1 := (p_0 \wedge (p_1 \vee p_2)) \wedge
\neg\bigl((p_0 \wedge p_1) \vee (p_0 \wedge p_2)\bigr)$. -/
def sep1 : Formula :=
  sep1Of pAtom qAtom rAtom

theorem sep1_def : sep1 = sep1Of pAtom qAtom rAtom := by rfl

@[simp, grind =]
theorem vars_sep1Of (p q r : Var) :
    (sep1Of p q r).vars = {p, q, r} := by
  ext x
  simp only [sep1Of, Formula.vars_conj, Formula.vars_disj, Formula.vars_neg, Formula.vars_atom,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

@[simp, grind =]
theorem vars_sep1 : sep1.vars = {pAtom, qAtom, rAtom} :=
  vars_sep1Of pAtom qAtom rAtom

/-! ### COM-unsatisfiability of $\mathrm{SEP}\text{-}1$ -/

section ComUnsat

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Inside any commuting family of idempotent operators, the distributive left-hand term
$A (B + C - B C)$ coincides with the right-hand term $A B + A C - (A B)(A C)$. -/
theorem semCom_lhs_eq_rhs_of_isComAdmissible (v : ProjectorValuation 𝕜 H) (p q r : Var)
    (hv : IsComAdmissible v (sep1Of p q r)) :
    semCom v (.conj (.atom p) (.disj (.atom q) (.atom r))) =
      semCom v (.disj (.conj (.atom p) (.atom q)) (.conj (.atom p) (.atom r))) := by
  have hp : p ∈ (sep1Of p q r).vars := by simp
  have hq : q ∈ (sep1Of p q r).vars := by simp
  have hAB : (v p : H →ₗ[𝕜] H) * (v q : H →ₗ[𝕜] H) = (v q : H →ₗ[𝕜] H) * (v p : H →ₗ[𝕜] H) :=
    hv.commute hp hq
  have hA2 : (v p : H →ₗ[𝕜] H) * (v p : H →ₗ[𝕜] H) = (v p : H →ₗ[𝕜] H) :=
    (v p).isIdempotentElem.eq
  simp only [semCom_conj, semCom_disj, semCom_atom]
  have hmul :
      ((v p : H →ₗ[𝕜] H) * (v q : H →ₗ[𝕜] H)) * ((v p : H →ₗ[𝕜] H) * (v r : H →ₗ[𝕜] H)) =
        (v p : H →ₗ[𝕜] H) * ((v q : H →ₗ[𝕜] H) * (v r : H →ₗ[𝕜] H)) := by
    calc
      ((v p : H →ₗ[𝕜] H) * (v q : H →ₗ[𝕜] H)) * ((v p : H →ₗ[𝕜] H) * (v r : H →ₗ[𝕜] H))
        = ((v q : H →ₗ[𝕜] H) * (v p : H →ₗ[𝕜] H)) * ((v p : H →ₗ[𝕜] H) * (v r : H →ₗ[𝕜] H)) := by
            rw [hAB]
      _ = (v q : H →ₗ[𝕜] H) * ((v p : H →ₗ[𝕜] H) * (v p : H →ₗ[𝕜] H)) * (v r : H →ₗ[𝕜] H) := by
            simp only [mul_assoc]
      _ = ((v q : H →ₗ[𝕜] H) * (v p : H →ₗ[𝕜] H)) * (v r : H →ₗ[𝕜] H) := by
            rw [hA2]
      _ = (v p : H →ₗ[𝕜] H) * ((v q : H →ₗ[𝕜] H) * (v r : H →ₗ[𝕜] H)) := by
            rw [← hAB, mul_assoc]
  rw [hmul, mul_sub, mul_add]

/-- Every COM-admissible projector valuation evaluates `sep1Of p q r` to `0`. -/
theorem semCom_sep1Of_eq_zero (v : ProjectorValuation 𝕜 H) (p q r : Var)
    (hv : IsComAdmissible v (sep1Of p q r)) :
    semCom v (sep1Of p q r) = 0 := by
  have hlhs_mem :
      Formula.conj (.atom p) (.disj (.atom q) (.atom r)) ∈ (sep1Of p q r).subformulas := by
    simp [sep1Of]
  have hX_idem :
      IsIdempotentElem (semCom v (.conj (.atom p) (.disj (.atom q) (.atom r)))) :=
    (isSymmetricProjection_semCom_of_mem_subformulas hv hlhs_mem).isIdempotentElem
  have hEq :
      semCom v (.conj (.atom p) (.disj (.atom q) (.atom r))) =
        semCom v (.disj (.conj (.atom p) (.atom q)) (.conj (.atom p) (.atom r))) :=
    semCom_lhs_eq_rhs_of_isComAdmissible v p q r hv
  rw [sep1Of_def, semCom_conj, semCom_neg, ← hEq, mul_sub, mul_one, hX_idem.eq, sub_self]

/-- Every COM-admissible projector valuation evaluates $\mathrm{SEP}\text{-}1$ to `0`. -/
theorem semCom_sep1_eq_zero (v : ProjectorValuation 𝕜 H) (hv : IsComAdmissible v sep1) :
    semCom v sep1 = 0 :=
  semCom_sep1Of_eq_zero v pAtom qAtom rAtom hv

end ComUnsat

/-- The separator formula `sep1Of p q r` is unsatisfiable in the global commuting-projector
semantics in every dimension $d$. -/
theorem not_satCom_sep1Of (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (p q r : Var) :
    ¬ SatCom 𝕜 d (sep1Of p q r) := by
  intro h
  rcases satCom_iff.mp h with ⟨v, hv, hne⟩
  exact hne (semCom_sep1Of_eq_zero v p q r hv)

/-- The separator formula $\mathrm{SEP}\text{-}1$ is unsatisfiable in the global
commuting-projector semantics in every dimension $d$. -/
theorem not_satCom_sep1 (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ¬ SatCom 𝕜 d sep1 :=
  not_satCom_sep1Of 𝕜 d pAtom qAtom rAtom

/-! ### PBA-definedness and PBA-unsatisfiability of $\mathrm{SEP}\text{-}1$ -/

section PbaUnsat

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If the local partial-Boolean evaluation of `sep1Of p q r` under a projector valuation `v` is
defined, then the atom projectors $A = v(p)$, $B = v(q)$, and $C = v(r)$ commute pairwise. -/
theorem sep1Of_definedness (v : ProjectorValuation 𝕜 H) (p q r : Var)
    (hdef : (semPba v (sep1Of p q r)).isSome) :
    Commeasurable (v p : H →ₗ[𝕜] H) (v q : H →ₗ[𝕜] H) ∧
      Commeasurable (v p : H →ₗ[𝕜] H) (v r : H →ₗ[𝕜] H) ∧
      Commeasurable (v q : H →ₗ[𝕜] H) (v r : H →ₗ[𝕜] H) := by
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp hdef
  rw [sep1Of_def] at hW
  obtain ⟨L, R, hL, hR, -, -⟩ := semPba_conj_eq_some_iff.mp hW
  obtain ⟨-, QR, -, hQR, -, -⟩ := semPba_conj_eq_some_iff.mp hL
  obtain ⟨B, C, hB, hC, hBC, -⟩ := semPba_disj_eq_some_iff.mp hQR
  rw [semPba_atom, Option.some.injEq] at hB hC
  subst hB hC
  obtain ⟨D, hD, -⟩ := semPba_neg_eq_some_iff.mp hR
  obtain ⟨PQ, PR, hPQ, hPR, -, -⟩ := semPba_disj_eq_some_iff.mp hD
  obtain ⟨A₁, B₁, hA₁, hB₁, hAB, -⟩ := semPba_conj_eq_some_iff.mp hPQ
  rw [semPba_atom, Option.some.injEq] at hA₁ hB₁
  subst hA₁ hB₁
  obtain ⟨A₂, C₂, hA₂, hC₂, hAC, -⟩ := semPba_conj_eq_some_iff.mp hPR
  rw [semPba_atom, Option.some.injEq] at hA₂ hC₂
  subst hA₂ hC₂
  exact ⟨hAB, hAC, hBC⟩

/-- If the local partial-Boolean evaluation of $\mathrm{SEP}\text{-}1$ under a projector valuation
`v` is defined, then the atom projectors $A = v(p_0)$, $B = v(p_1)$, and $C = v(p_2)$ commute
pairwise. -/
theorem sep1_definedness (v : ProjectorValuation 𝕜 H) (hdef : (semPba v sep1).isSome) :
    Commeasurable (v pAtom : H →ₗ[𝕜] H) (v qAtom : H →ₗ[𝕜] H) ∧
      Commeasurable (v pAtom : H →ₗ[𝕜] H) (v rAtom : H →ₗ[𝕜] H) ∧
      Commeasurable (v qAtom : H →ₗ[𝕜] H) (v rAtom : H →ₗ[𝕜] H) :=
  sep1Of_definedness v pAtom qAtom rAtom hdef

/-- Definedness of `sep1Of p q r` in the local partial-Boolean semantics forces `v` to be
COM-admissible for `sep1Of p q r`. -/
theorem isComAdmissible_sep1Of_of_semPba_isSome (v : ProjectorValuation 𝕜 H) (p q r : Var)
    (hdef : (semPba v (sep1Of p q r)).isSome) :
    IsComAdmissible v (sep1Of p q r) := by
  obtain ⟨hAB, hAC, hBC⟩ := sep1Of_definedness v p q r hdef
  rw [isComAdmissible_iff]
  intro i hi j hj
  rw [vars_sep1Of, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · rfl
  · exact commeasurable_iff_commute.mp hAB
  · exact commeasurable_iff_commute.mp hAC
  · exact commeasurable_iff_commute.mp hAB.symm
  · rfl
  · exact commeasurable_iff_commute.mp hBC
  · exact commeasurable_iff_commute.mp hAC.symm
  · exact commeasurable_iff_commute.mp hBC.symm
  · rfl

/-- Definedness of $\mathrm{SEP}\text{-}1$ in the local partial-Boolean semantics forces `v` to be
COM-admissible for $\mathrm{SEP}\text{-}1$. -/
theorem isComAdmissible_sep1_of_semPba_isSome (v : ProjectorValuation 𝕜 H)
    (hdef : (semPba v sep1).isSome) :
    IsComAdmissible v sep1 :=
  isComAdmissible_sep1Of_of_semPba_isSome v pAtom qAtom rAtom hdef

/-- Whenever the local partial-Boolean evaluation of `sep1Of p q r` is defined, its value is
`some 0`. -/
theorem semPba_sep1Of_eq_some_zero_of_isSome (v : ProjectorValuation 𝕜 H) (p q r : Var)
    (hdef : (semPba v (sep1Of p q r)).isSome) :
    semPba v (sep1Of p q r) = some 0 := by
  have hv : IsComAdmissible v (sep1Of p q r) :=
    isComAdmissible_sep1Of_of_semPba_isSome v p q r hdef
  rw [semPba_eq_some_semCom hv, semCom_sep1Of_eq_zero v p q r hv]

/-- Whenever the local partial-Boolean evaluation of $\mathrm{SEP}\text{-}1$ is defined, its value
is `some 0`. -/
theorem semPba_sep1_eq_some_zero_of_isSome (v : ProjectorValuation 𝕜 H)
    (hdef : (semPba v sep1).isSome) :
    semPba v sep1 = some 0 :=
  semPba_sep1Of_eq_some_zero_of_isSome v pAtom qAtom rAtom hdef

end PbaUnsat

/-- The separator formula `sep1Of p q r` is unsatisfiable in the local partial-Boolean semantics in
every dimension $d$. -/
theorem not_satPba_sep1Of (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (p q r : Var) :
    ¬ SatPba 𝕜 d (sep1Of p q r) := by
  intro h
  rcases satPba_iff.mp h with ⟨v, P, hP, hne⟩
  have hdef : (semPba v (sep1Of p q r)).isSome := by simp [hP]
  have hzero : semPba v (sep1Of p q r) = some 0 :=
    semPba_sep1Of_eq_some_zero_of_isSome v p q r hdef
  rw [hP] at hzero
  exact hne (Option.some.inj hzero)

/-- The separator formula $\mathrm{SEP}\text{-}1$ is unsatisfiable in the local partial-Boolean
semantics in every dimension $d$. -/
theorem not_satPba_sep1 (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    ¬ SatPba 𝕜 d sep1 :=
  not_satPba_sep1Of 𝕜 d pAtom qAtom rAtom

/-! ### STD-satisfiability of $\mathrm{SEP}\text{-}1$ for $d \ge 2$ and sharpness for $d \le 1$ -/

section StdSat

variable (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}

/-- First standard basis vector $e_1 \in \mathbb{F}^d$ for $d \ge 2$. -/
noncomputable def sep1WitnessE1 (hd : 2 ≤ d) : HilbertSpace 𝕜 d :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : 𝕜)

theorem sep1WitnessE1_def (hd : 2 ≤ d) :
    sep1WitnessE1 𝕜 hd = EuclideanSpace.single ⟨0, by omega⟩ (1 : 𝕜) := by
  rfl

/-- Second standard basis vector $e_2 \in \mathbb{F}^d$ for $d \ge 2$. -/
noncomputable def sep1WitnessE2 (hd : 2 ≤ d) : HilbertSpace 𝕜 d :=
  EuclideanSpace.single ⟨1, by omega⟩ (1 : 𝕜)

theorem sep1WitnessE2_def (hd : 2 ≤ d) :
    sep1WitnessE2 𝕜 hd = EuclideanSpace.single ⟨1, by omega⟩ (1 : 𝕜) := by
  rfl

/-- The diagonal line subspace $P := \mathrm{span}(e_1 + e_2) \subseteq \mathbb{F}^d$. -/
noncomputable def sep1WitnessP (hd : 2 ≤ d) : Submodule 𝕜 (HilbertSpace 𝕜 d) :=
  Submodule.span 𝕜 {sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd}

theorem sep1WitnessP_def (hd : 2 ≤ d) :
    sep1WitnessP 𝕜 hd = Submodule.span 𝕜 {sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd} := by
  rfl

/-- The first coordinate axis subspace $Q := \mathrm{span}(e_1) \subseteq \mathbb{F}^d$. -/
noncomputable def sep1WitnessQ (hd : 2 ≤ d) : Submodule 𝕜 (HilbertSpace 𝕜 d) :=
  Submodule.span 𝕜 {sep1WitnessE1 𝕜 hd}

theorem sep1WitnessQ_def (hd : 2 ≤ d) :
    sep1WitnessQ 𝕜 hd = Submodule.span 𝕜 {sep1WitnessE1 𝕜 hd} := by
  rfl

/-- The second coordinate axis subspace $R := \mathrm{span}(e_2) \subseteq \mathbb{F}^d$. -/
noncomputable def sep1WitnessR (hd : 2 ≤ d) : Submodule 𝕜 (HilbertSpace 𝕜 d) :=
  Submodule.span 𝕜 {sep1WitnessE2 𝕜 hd}

theorem sep1WitnessR_def (hd : 2 ≤ d) :
    sep1WitnessR 𝕜 hd = Submodule.span 𝕜 {sep1WitnessE2 𝕜 hd} := by
  rfl

/-- Explicit standard valuation witnessing $\mathrm{Sat}_{\mathrm{STD}}^d(\mathrm{SEP}\text{-}1)$
for $d \ge 2$: sends $p_0 \mapsto P$, $p_1 \mapsto Q$, $p_2 \mapsto R$, and all other atoms to
$\{0\}$. -/
noncomputable def sep1StdWitnessValuation (hd : 2 ≤ d) :
    StandardValuation 𝕜 (HilbertSpace 𝕜 d)
  | 0 => sep1WitnessP 𝕜 hd
  | 1 => sep1WitnessQ 𝕜 hd
  | 2 => sep1WitnessR 𝕜 hd
  | _ + 3 => ⊥

theorem sep1StdWitnessValuation_def (hd : 2 ≤ d) (i : Var) :
    sep1StdWitnessValuation 𝕜 hd i =
      match i with
      | 0 => sep1WitnessP 𝕜 hd
      | 1 => sep1WitnessQ 𝕜 hd
      | 2 => sep1WitnessR 𝕜 hd
      | _ + 3 => ⊥ := by
  rfl

@[simp, grind =]
theorem sep1StdWitnessValuation_pAtom (hd : 2 ≤ d) :
    sep1StdWitnessValuation 𝕜 hd pAtom = sep1WitnessP 𝕜 hd := by
  rfl

@[simp, grind =]
theorem sep1StdWitnessValuation_qAtom (hd : 2 ≤ d) :
    sep1StdWitnessValuation 𝕜 hd qAtom = sep1WitnessQ 𝕜 hd := by
  rfl

@[simp, grind =]
theorem sep1StdWitnessValuation_rAtom (hd : 2 ≤ d) :
    sep1StdWitnessValuation 𝕜 hd rAtom = sep1WitnessR 𝕜 hd := by
  rfl

private lemma sep1WitnessE1_apply_zero (hd : 2 ≤ d) :
    (sep1WitnessE1 𝕜 hd).ofLp ⟨0, by omega⟩ = 1 := by
  simp [sep1WitnessE1]

private lemma sep1WitnessE1_apply_one (hd : 2 ≤ d) :
    (sep1WitnessE1 𝕜 hd).ofLp ⟨1, by omega⟩ = 0 := by
  have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
    intro h
    exact Nat.one_ne_zero (Fin.ext_iff.mp h)
  simp [sep1WitnessE1, hne]

private lemma sep1WitnessE2_apply_zero (hd : 2 ≤ d) :
    (sep1WitnessE2 𝕜 hd).ofLp ⟨0, by omega⟩ = 0 := by
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
    intro h
    exact Nat.zero_ne_one (Fin.ext_iff.mp h)
  simp [sep1WitnessE2, hne]

private lemma sep1WitnessE2_apply_one (hd : 2 ≤ d) :
    (sep1WitnessE2 𝕜 hd).ofLp ⟨1, by omega⟩ = 1 := by
  simp [sep1WitnessE2]

/-- The diagonal line $P = \mathrm{span}(e_1 + e_2)$ is contained in $Q + R$. -/
theorem sep1WitnessP_le_add (hd : 2 ≤ d) :
    sep1WitnessP 𝕜 hd ≤ sep1WitnessQ 𝕜 hd + sep1WitnessR 𝕜 hd := by
  rw [sep1WitnessP, Submodule.span_singleton_le_iff_mem, Submodule.add_eq_sup]
  refine Submodule.add_mem_sup ?_ ?_
  · exact Submodule.mem_span_singleton_self (sep1WitnessE1 𝕜 hd)
  · exact Submodule.mem_span_singleton_self (sep1WitnessE2 𝕜 hd)

/-- In $\mathbb{F}^d$ ($d \ge 2$), $P \cap (Q + R) = P$. -/
theorem sep1WitnessP_inf_add (hd : 2 ≤ d) :
    sep1WitnessP 𝕜 hd ⊓ (sep1WitnessQ 𝕜 hd + sep1WitnessR 𝕜 hd) = sep1WitnessP 𝕜 hd :=
  inf_of_le_left (sep1WitnessP_le_add 𝕜 hd)

@[simp]
theorem sep1WitnessP_inf_sup (hd : 2 ≤ d) :
    sep1WitnessP 𝕜 hd ⊓ (sep1WitnessQ 𝕜 hd ⊔ sep1WitnessR 𝕜 hd) = sep1WitnessP 𝕜 hd := by
  rw [← Submodule.add_eq_sup]
  exact sep1WitnessP_inf_add 𝕜 hd

/-- In $\mathbb{F}^d$ ($d \ge 2$), $P \cap Q = \{0\}$. -/
@[simp]
theorem sep1WitnessP_inf_sep1WitnessQ (hd : 2 ≤ d) :
    sep1WitnessP 𝕜 hd ⊓ sep1WitnessQ 𝕜 hd = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  rcases hx with ⟨hxP, hxQ⟩
  rw [sep1WitnessP, Submodule.mem_span_singleton] at hxP
  rw [sep1WitnessQ, Submodule.mem_span_singleton] at hxQ
  rcases hxP with ⟨a, ha⟩
  rcases hxQ with ⟨b, hb⟩
  have h1 : x.ofLp ⟨1, by omega⟩ = a := by
    rw [← ha]
    simp [sep1WitnessE1_apply_one 𝕜 hd, sep1WitnessE2_apply_one 𝕜 hd]
  have h2 : x.ofLp ⟨1, by omega⟩ = 0 := by
    rw [← hb]
    simp [sep1WitnessE1_apply_one 𝕜 hd]
  have ha0 : a = 0 := h1.symm.trans h2
  rw [← ha, ha0, zero_smul]
  exact Submodule.zero_mem ⊥

/-- In $\mathbb{F}^d$ ($d \ge 2$), $P \cap R = \{0\}$. -/
@[simp]
theorem sep1WitnessP_inf_sep1WitnessR (hd : 2 ≤ d) :
    sep1WitnessP 𝕜 hd ⊓ sep1WitnessR 𝕜 hd = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  rcases hx with ⟨hxP, hxR⟩
  rw [sep1WitnessP, Submodule.mem_span_singleton] at hxP
  rw [sep1WitnessR, Submodule.mem_span_singleton] at hxR
  rcases hxP with ⟨a, ha⟩
  rcases hxR with ⟨c, hc⟩
  have h1 : x.ofLp ⟨0, by omega⟩ = a := by
    rw [← ha]
    simp [sep1WitnessE1_apply_zero 𝕜 hd, sep1WitnessE2_apply_zero 𝕜 hd]
  have h2 : x.ofLp ⟨0, by omega⟩ = 0 := by
    rw [← hc]
    simp [sep1WitnessE2_apply_zero 𝕜 hd]
  have ha0 : a = 0 := h1.symm.trans h2
  rw [← ha, ha0, zero_smul]
  exact Submodule.zero_mem ⊥

/-- Under `sep1StdWitnessValuation`, the standard evaluation of $\mathrm{SEP}\text{-}1$ equals
$P = \mathrm{span}(e_1 + e_2)$. -/
@[simp]
theorem semStd_sep1_witness_eq (hd : 2 ≤ d) :
    semStd (sep1StdWitnessValuation 𝕜 hd) sep1 = sep1WitnessP 𝕜 hd := by
  simp only [sep1, sep1Of, semStd_conj, semStd_disj, semStd_neg, semStd_atom,
    sep1StdWitnessValuation_pAtom, sep1StdWitnessValuation_qAtom, sep1StdWitnessValuation_rAtom,
    sep1WitnessP_inf_add, sep1WitnessP_inf_sep1WitnessQ, sep1WitnessP_inf_sep1WitnessR]
  simp [Submodule.add_eq_sup]

/-- The witness subspace $P = \mathrm{span}(e_1 + e_2)$ is nonzero for $d \ge 2$. -/
theorem sep1WitnessP_ne_bot (hd : 2 ≤ d) :
    sep1WitnessP 𝕜 hd ≠ ⊥ := by
  intro hbot
  have hmem : sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd ∈ sep1WitnessP 𝕜 hd :=
    Submodule.mem_span_singleton_self _
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 : (sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd).ofLp ⟨0, by omega⟩ = 0 := by
    rw [hmem]
    rfl
  simp [sep1WitnessE1_apply_zero 𝕜 hd, sep1WitnessE2_apply_zero 𝕜 hd] at h0

/-- For every $d \ge 2$, the separator formula $\mathrm{SEP}\text{-}1$ is satisfiable in the
standard Hilbert-lattice semantics. -/
theorem satStd_sep1 {d : ℕ} (hd : 2 ≤ d) :
    SatStd 𝕜 d sep1 :=
  satStd_iff.mpr ⟨sep1StdWitnessValuation 𝕜 hd, by
    rw [semStd_sep1_witness_eq 𝕜 hd]
    exact sep1WitnessP_ne_bot 𝕜 hd⟩

/-- For every $d \ge 2$ and any three pairwise distinct atoms `p, q, r : Var`, the separator
formula `sep1Of p q r` is satisfiable in the standard Hilbert-lattice semantics. -/
theorem satStd_sep1Of {p q r : Var} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {d : ℕ} (hd : 2 ≤ d) :
    SatStd 𝕜 d (sep1Of p q r) := by
  let v : StandardValuation 𝕜 (HilbertSpace 𝕜 d) := fun i ↦
    if i = p then sep1WitnessP 𝕜 hd
    else if i = q then sep1WitnessQ 𝕜 hd
    else if i = r then sep1WitnessR 𝕜 hd
    else ⊥
  refine satStd_iff.mpr ⟨v, ?_⟩
  have hvp : v p = sep1WitnessP 𝕜 hd := by simp [v]
  have hvq : v q = sep1WitnessQ 𝕜 hd := by simp [v, hpq.symm]
  have hvr : v r = sep1WitnessR 𝕜 hd := by simp [v, hpr.symm, hqr.symm]
  have heval : semStd v (sep1Of p q r) = sep1WitnessP 𝕜 hd := by
    simp only [sep1Of, semStd_conj, semStd_disj, semStd_neg, semStd_atom,
      hvp, hvq, hvr, sep1WitnessP_inf_add, sep1WitnessP_inf_sep1WitnessQ,
      sep1WitnessP_inf_sep1WitnessR]
    simp [Submodule.add_eq_sup]
  rw [heval]
  exact sep1WitnessP_ne_bot 𝕜 hd

/-- Sharpness of the dimension bound $d \ge 2$: for $d \le 1$, the subspace lattice
$L(\mathbb{F}^d)$ has height at most $1$ and is distributive, so
$\neg\mathrm{Sat}_{\mathrm{STD}}^d(\mathrm{SEP}\text{-}1)$. -/
theorem not_satStd_sep1_of_le_one {d : ℕ} (hd : d ≤ 1) :
    ¬ SatStd 𝕜 d sep1 := by
  intro h
  rcases satStd_iff.mp h with ⟨v, hne⟩
  apply hne
  have hfin : Module.finrank 𝕜 (HilbertSpace 𝕜 d) ≤ 1 := by
    simpa using hd
  have hsub : ∀ U : Submodule 𝕜 (HilbertSpace 𝕜 d), U = ⊥ ∨ U = ⊤ := by
    intro U
    have hU : Module.finrank 𝕜 U ≤ 1 := (Submodule.finrank_le U).trans hfin
    have hcases : Module.finrank 𝕜 U = 0 ∨ Module.finrank 𝕜 U = 1 := by omega
    rcases hcases with h0 | h1
    · left
      exact Submodule.finrank_eq_zero.mp h0
    · right
      apply Submodule.eq_top_of_finrank_eq
      have hle : Module.finrank 𝕜 U ≤ Module.finrank 𝕜 (HilbertSpace 𝕜 d) :=
        Submodule.finrank_le U
      omega
  simp only [sep1, sep1Of, semStd_conj, semStd_disj, semStd_neg, semStd_atom,
    Submodule.add_eq_sup]
  rcases hsub (v pAtom) with hp | hp <;>
    rcases hsub (v qAtom) with hq | hq <;>
    rcases hsub (v rAtom) with hr | hr <;>
    simp [hp, hq, hr]

/-- Negative benchmark check for commeasurability: in dimension $d \ge 2$, the orthogonal
projectors onto $P = \mathrm{span}(e_1 + e_2)$ and $Q = \mathrm{span}(e_1)$ do not commute. -/
theorem not_commeasurable_sep1WitnessP_sep1WitnessQ {d : ℕ} (hd : 2 ≤ d) :
    ¬ Commeasurable
        (Proj.ofSubmodule (sep1WitnessP 𝕜 hd) : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d)
        (Proj.ofSubmodule (sep1WitnessQ 𝕜 hd) : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) := by
  intro hcomm
  let P := Proj.ofSubmodule (sep1WitnessP 𝕜 hd)
  let Q := Proj.ofSubmodule (sep1WitnessQ 𝕜 hd)
  have hPQ : (P : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) *
      (Q : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) =
      (Q : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) *
      (P : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) :=
    commeasurable_iff_commute.mp hcomm
  have hrange :
      LinearMap.range ((P : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) *
        (Q : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d)) = ⊥ := by
    rw [range_mul_of_commute P.isSymmetricProjection Q.isSymmetricProjection hPQ,
      Proj.range_ofSubmodule, Proj.range_ofSubmodule, sep1WitnessP_inf_sep1WitnessQ 𝕜 hd]
  have hmul0 : (P : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) *
      (Q : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) = 0 :=
    LinearMap.range_eq_bot.mp hrange
  have he1Q : sep1WitnessE1 𝕜 hd ∈ sep1WitnessQ 𝕜 hd :=
    Submodule.mem_span_singleton_self (sep1WitnessE1 𝕜 hd)
  have hQe1 : (Q : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) (sep1WitnessE1 𝕜 hd) =
      sep1WitnessE1 𝕜 hd := by
    simpa [Q, Proj.coe_ofSubmodule] using
      Submodule.starProjection_eq_self_iff.mpr he1Q
  have hPe1 : (P : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) (sep1WitnessE1 𝕜 hd) = 0 := by
    have h0 := congr($hmul0 (sep1WitnessE1 𝕜 hd))
    change (P : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d)
      ((Q : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) (sep1WitnessE1 𝕜 hd)) = 0 at h0
    rwa [hQe1] at h0
  have hPmem : sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd ∈ sep1WitnessP 𝕜 hd := by
    rw [sep1WitnessP_def]
    exact Submodule.mem_span_singleton_self _
  have hPsum : (P : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d)
      (sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd) = sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd := by
    simpa [P, Proj.coe_ofSubmodule] using
      Submodule.starProjection_eq_self_iff.mpr hPmem
  have hinner :
      @inner 𝕜 (HilbertSpace 𝕜 d) _ (sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd)
        (sep1WitnessE1 𝕜 hd) = 0 := by
    calc
      @inner 𝕜 (HilbertSpace 𝕜 d) _ (sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd)
          (sep1WitnessE1 𝕜 hd)
        = @inner 𝕜 (HilbertSpace 𝕜 d) _
            ((P : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d)
              (sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd))
            (sep1WitnessE1 𝕜 hd) := by rw [hPsum]
      _ = @inner 𝕜 (HilbertSpace 𝕜 d) _ (sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd)
            ((P : HilbertSpace 𝕜 d →ₗ[𝕜] HilbertSpace 𝕜 d) (sep1WitnessE1 𝕜 hd)) :=
          P.isSymmetric _ _
      _ = 0 := by rw [hPe1, inner_zero_right]
  have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
    intro h
    exact Nat.one_ne_zero (Fin.ext_iff.mp h)
  have hinner1 :
      @inner 𝕜 (HilbertSpace 𝕜 d) _ (sep1WitnessE1 𝕜 hd + sep1WitnessE2 𝕜 hd)
        (sep1WitnessE1 𝕜 hd) = 1 := by
    rw [inner_add_left, sep1WitnessE1_def, sep1WitnessE2_def,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [hne]
  exact one_ne_zero (hinner1.symm.trans hinner)

/-- Negative benchmark check for local partial-Boolean evaluation: in dimension $d \ge 2$,
`semPba` is genuinely partial, returning `none` on $p_0 \wedge p_1$ under a valuation assigning
non-commuting orthogonal projectors. -/
theorem exists_semPba_eq_none {d : ℕ} (hd : 2 ≤ d) :
    ∃ v : ProjectorValuation 𝕜 (HilbertSpace 𝕜 d),
      semPba v (.conj (.atom pAtom) (.atom qAtom)) = none := by
  let v : ProjectorValuation 𝕜 (HilbertSpace 𝕜 d)
    | 0 => Proj.ofSubmodule (sep1WitnessP 𝕜 hd)
    | _ + 1 => Proj.ofSubmodule (sep1WitnessQ 𝕜 hd)
  refine ⟨v, ?_⟩
  cases h : semPba v (.conj (.atom pAtom) (.atom qAtom)) with
  | none => rfl
  | some R =>
    obtain ⟨P, Q, hP, hQ, hcomm, -⟩ := semPba_conj_eq_some_iff.mp h
    rw [semPba_atom, Option.some.injEq] at hP hQ
    subst hP hQ
    exact (not_commeasurable_sep1WitnessP_sep1WitnessQ 𝕜 hd hcomm).elim

end StdSat

/-! ### Section 5: Separation theorems and comparison of satisfiability classes -/

section Separation

variable (𝕜 : Type*) [RCLike 𝕜]

/-- For every $d \ge 2$, the explicit formula $\mathrm{SEP}\text{-}1$ is STD-satisfiable and
COM-unsatisfiable. -/
theorem satStd_and_not_satCom_sep1 {d : ℕ} (hd : 2 ≤ d) :
    SatStd 𝕜 d sep1 ∧ ¬ SatCom 𝕜 d sep1 :=
  ⟨satStd_sep1 𝕜 hd, not_satCom_sep1 𝕜 d⟩

/-- Explicit separation of $\mathrm{STD}$ from $\mathrm{COM}$: for every $d \ge 2$, there exists a
formula $\varphi$ (namely $\mathrm{SEP}\text{-}1$) such that
$\mathrm{Sat}_{\mathrm{STD}}^d(\varphi)$ and $\neg\mathrm{Sat}_{\mathrm{COM}}^d(\varphi)$. -/
theorem exists_satStd_and_not_satCom {d : ℕ} (hd : 2 ≤ d) :
    ∃ φ : Formula, SatStd 𝕜 d φ ∧ ¬ SatCom 𝕜 d φ :=
  ⟨sep1, satStd_and_not_satCom_sep1 𝕜 hd⟩

/-- For every $d \ge 2$, the explicit formula $\mathrm{SEP}\text{-}1$ is STD-satisfiable and
PBA-unsatisfiable. -/
theorem satStd_and_not_satPba_sep1 {d : ℕ} (hd : 2 ≤ d) :
    SatStd 𝕜 d sep1 ∧ ¬ SatPba 𝕜 d sep1 :=
  ⟨satStd_sep1 𝕜 hd, not_satPba_sep1 𝕜 d⟩

/-- Explicit separation of $\mathrm{STD}$ from $\mathrm{PBA}$: for every $d \ge 2$, there exists a
formula $\varphi$ (namely $\mathrm{SEP}\text{-}1$) such that
$\mathrm{Sat}_{\mathrm{STD}}^d(\varphi)$ and $\neg\mathrm{Sat}_{\mathrm{PBA}}^d(\varphi)$. -/
theorem exists_satStd_and_not_satPba {d : ℕ} (hd : 2 ≤ d) :
    ∃ φ : Formula, SatStd 𝕜 d φ ∧ ¬ SatPba 𝕜 d φ :=
  ⟨sep1, satStd_and_not_satPba_sep1 𝕜 hd⟩

/-- The global commuting-projector satisfiability class
$\mathsf{SAT}_{\mathrm{COM}}^d := \{\varphi : \mathrm{Sat}_{\mathrm{COM}}^d(\varphi)\}$. -/
def satClassCom (d : ℕ) : Set Formula :=
  {φ | SatCom 𝕜 d φ}

theorem satClassCom_def (d : ℕ) : satClassCom 𝕜 d = {φ | SatCom 𝕜 d φ} := by rfl

@[simp, grind =]
theorem mem_satClassCom_iff {d : ℕ} {φ : Formula} :
    φ ∈ satClassCom 𝕜 d ↔ SatCom 𝕜 d φ := by
  exact Iff.rfl

/-- The local partial-Boolean satisfiability class
$\mathsf{SAT}_{\mathrm{PBA}}^d := \{\varphi : \mathrm{Sat}_{\mathrm{PBA}}^d(\varphi)\}$. -/
def satClassPba (d : ℕ) : Set Formula :=
  {φ | SatPba 𝕜 d φ}

theorem satClassPba_def (d : ℕ) : satClassPba 𝕜 d = {φ | SatPba 𝕜 d φ} := by rfl

@[simp, grind =]
theorem mem_satClassPba_iff {d : ℕ} {φ : Formula} :
    φ ∈ satClassPba 𝕜 d ↔ SatPba 𝕜 d φ := by
  exact Iff.rfl

/-- The standard Hilbert-lattice satisfiability class
$\mathsf{SAT}_{\mathrm{STD}}^d := \{\varphi : \mathrm{Sat}_{\mathrm{STD}}^d(\varphi)\}$. -/
def satClassStd (d : ℕ) : Set Formula :=
  {φ | SatStd 𝕜 d φ}

theorem satClassStd_def (d : ℕ) : satClassStd 𝕜 d = {φ | SatStd 𝕜 d φ} := by rfl

@[simp, grind =]
theorem mem_satClassStd_iff {d : ℕ} {φ : Formula} :
    φ ∈ satClassStd 𝕜 d ↔ SatStd 𝕜 d φ := by
  exact Iff.rfl

/-- For every dimension $d$,
$\mathsf{SAT}_{\mathrm{COM}}^d \subseteq \mathsf{SAT}_{\mathrm{PBA}}^d$. -/
theorem satClassCom_subset_satClassPba (d : ℕ) :
    satClassCom 𝕜 d ⊆ satClassPba 𝕜 d := by
  intro _ h
  exact satCom_imp_satPba h

/-- For every dimension $d$,
$\mathsf{SAT}_{\mathrm{PBA}}^d \subseteq \mathsf{SAT}_{\mathrm{STD}}^d$. -/
theorem satClassPba_subset_satClassStd (d : ℕ) :
    satClassPba 𝕜 d ⊆ satClassStd 𝕜 d := by
  intro _ h
  exact satPba_imp_satStd h

/-- For every dimension $d$,
$\mathsf{SAT}_{\mathrm{COM}}^d \subseteq \mathsf{SAT}_{\mathrm{STD}}^d$. -/
theorem satClassCom_subset_satClassStd (d : ℕ) :
    satClassCom 𝕜 d ⊆ satClassStd 𝕜 d := by
  intro _ h
  exact satCom_imp_satStd h

/-- For every $d \ge 2$,
$\mathsf{SAT}_{\mathrm{PBA}}^d \subsetneq \mathsf{SAT}_{\mathrm{STD}}^d$. -/
theorem satClassPba_ssubset_satClassStd {d : ℕ} (hd : 2 ≤ d) :
    satClassPba 𝕜 d ⊂ satClassStd 𝕜 d := by
  refine ⟨satClassPba_subset_satClassStd 𝕜 d, ?_⟩
  intro hsub
  exact not_satPba_sep1 𝕜 d (hsub (satStd_sep1 𝕜 hd))

/-- For every $d \ge 2$,
$\mathsf{SAT}_{\mathrm{COM}}^d \subsetneq \mathsf{SAT}_{\mathrm{STD}}^d$. -/
theorem satClassCom_ssubset_satClassStd {d : ℕ} (hd : 2 ≤ d) :
    satClassCom 𝕜 d ⊂ satClassStd 𝕜 d := by
  refine ⟨satClassCom_subset_satClassStd 𝕜 d, ?_⟩
  intro hsub
  exact not_satCom_sep1 𝕜 d (hsub (satStd_sep1 𝕜 hd))

/-- Comparison of the three fixed-dimension satisfiability classes for $d \ge 2$:
$\mathsf{SAT}_{\mathrm{COM}}^d \subseteq \mathsf{SAT}_{\mathrm{PBA}}^d \subsetneq
\mathsf{SAT}_{\mathrm{STD}}^d$ and
$\mathsf{SAT}_{\mathrm{COM}}^d \subsetneq \mathsf{SAT}_{\mathrm{STD}}^d$. -/
theorem comparison_classes {d : ℕ} (hd : 2 ≤ d) :
    satClassCom 𝕜 d ⊆ satClassPba 𝕜 d ∧
      satClassPba 𝕜 d ⊂ satClassStd 𝕜 d ∧
      satClassCom 𝕜 d ⊂ satClassStd 𝕜 d :=
  ⟨satClassCom_subset_satClassPba 𝕜 d,
    satClassPba_ssubset_satClassStd 𝕜 hd,
    satClassCom_ssubset_satClassStd 𝕜 hd⟩

/-! ### Section 6: Discussion and open-problem equivalences -/

/-- Because $\mathsf{SAT}_{\mathrm{COM}}^d \subseteq \mathsf{SAT}_{\mathrm{PBA}}^d$, the two classes
either coincide or satisfy
$\mathsf{SAT}_{\mathrm{COM}}^d \subsetneq \mathsf{SAT}_{\mathrm{PBA}}^d$. -/
theorem satClassCom_eq_or_ssubset_satClassPba (d : ℕ) :
    satClassCom 𝕜 d = satClassPba 𝕜 d ∨ satClassCom 𝕜 d ⊂ satClassPba 𝕜 d := by
  simpa [eq_comm] using (satClassCom_subset_satClassPba 𝕜 d).eq_or_ssubset

/-- Strict inclusion $\mathsf{SAT}_{\mathrm{COM}}^d \subsetneq \mathsf{SAT}_{\mathrm{PBA}}^d$ holds
if and only if there exists a formula $\psi$ such that $\mathrm{Sat}_{\mathrm{PBA}}^d(\psi)$ and
$\neg\mathrm{Sat}_{\mathrm{COM}}^d(\psi)$. -/
theorem satClassCom_ssubset_satClassPba_iff (d : ℕ) :
    satClassCom 𝕜 d ⊂ satClassPba 𝕜 d ↔ ∃ ψ : Formula, SatPba 𝕜 d ψ ∧ ¬ SatCom 𝕜 d ψ := by
  rw [Set.ssubset_iff_of_subset (satClassCom_subset_satClassPba 𝕜 d)]
  rfl

/-- Equality $\mathsf{SAT}_{\mathrm{COM}}^d = \mathsf{SAT}_{\mathrm{PBA}}^d$ holds if and only if
no formula $\psi$ satisfies $\mathrm{Sat}_{\mathrm{PBA}}^d(\psi)$ and
$\neg\mathrm{Sat}_{\mathrm{COM}}^d(\psi)$. -/
theorem satClassCom_eq_satClassPba_iff (d : ℕ) :
    satClassCom 𝕜 d = satClassPba 𝕜 d ↔ ¬ ∃ ψ : Formula, SatPba 𝕜 d ψ ∧ ¬ SatCom 𝕜 d ψ := by
  rw [← satClassCom_ssubset_satClassPba_iff 𝕜 d, ssubset_iff_subset_ne]
  have hsub : satClassCom 𝕜 d ⊆ satClassPba 𝕜 d := satClassCom_subset_satClassPba 𝕜 d
  tauto

end Separation

end Papers.arxiv_2603_06736
