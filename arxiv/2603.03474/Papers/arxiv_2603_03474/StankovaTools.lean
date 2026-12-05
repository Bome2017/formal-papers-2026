module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiqi Cao, Huihua Gao, Sergey Kitaev,
   Yitian Li, "Counting permutations avoiding two flat partially ordered patterns",
   arXiv:2603.03474, https://arxiv.org/abs/2603.03474. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03474.FunctionalSystem
public import PaperLib.Combinatorics.PermutationPattern.SkewSum

import Mathlib.Tactic

/-!
# Skew-Sum Statistics, POP Avoidance, and Stankova Splits

Internal algebraic infrastructure on `PatternPerm` for Theorem 4.2 of
`main.tex`, proved under standard Lean axioms.

## Main declarations

- **Pattern conversions and statistic formulas**: `permOfPattern`, `ofPerm_permOfPattern`,
  `permOfPattern_injective`, `permOfPattern_ofPerm`, `statWeight_perm_directSum`,
  `statWeight_perm_skewSum`, `statWeight_perm_case1_noC`, `statWeight_perm_case1_withC`,
  `statWeight_perm_case2a_noD`, `statWeight_perm_case2a_withD`, `statWeight_perm_case2b_noD`,
  `statWeight_perm_case2b_withD`.
- **Flat POP avoidance under sums**: `avoidsPOP_perm_directSum_flatTopPOP_iff`,
  `avoidsPOP_perm_directSum_flatBotPOP_iff`, `avoidsPOP_perm_skewSum_flatTopPOP_iff`,
  `avoidsPOP_perm_skewSum_flatBotPOP_iff`.
- **Max / second-max tracking and deterministic splits**: `maxPos`, `rightOfMax`,
  `secondMaxLeft`, `secondMaxRight`, `sumLastComp`, `case1A`, `case1B`, `case2aR`,
  `case2bA`, `case2bB`, `case2bR`, `case1_irreducible_split`, `case1_irreducible_construct`,
  `case2_irreducible_split`, `case2a_construct`, `case2b_construct`, and `reducible_split_iff`.

## Source correspondence

Corresponds to the structural lemmas of Section 4 of
`main.tex` supporting `\eqref{eq:5.2}` and `\eqref{eq:5.3}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03474

/-! ### 1. Pattern Conversions, Skew-Sum Statistics, and POP Avoidance -/

section SkewSumTools

/-- Convert `π : PatternPerm` with `π.size = n` to `Equiv.Perm (Fin n)`. -/
def permOfPattern (π : PatternPerm) {n : ℕ} (h : π.size = n) : Equiv.Perm (Fin n) :=
  Equiv.permCongr (finCongr h) π.perm

/-- Round-trip of `PatternPerm.ofPerm` after `permOfPattern`. -/
theorem ofPerm_permOfPattern {n : ℕ} (hn : 0 < n) (π : PatternPerm) (h : π.size = n) :
    PatternPerm.ofPerm hn (permOfPattern π h) = π := by
  refine PatternPerm.eq_of_size_eq h.symm fun i ↦ ?_
  dsimp [permOfPattern]
  rfl

/-- Injectivity of `permOfPattern` on permutations of equal size `n`. -/
theorem permOfPattern_injective {n : ℕ} (hn : 0 < n) {π₁ π₂ : PatternPerm}
    (h₁ : π₁.size = n) (h₂ : π₂.size = n)
    (heq : permOfPattern π₁ h₁ = permOfPattern π₂ h₂) : π₁ = π₂ := by
  have h := congrArg (PatternPerm.ofPerm hn) heq
  rwa [ofPerm_permOfPattern hn π₁ h₁, ofPerm_permOfPattern hn π₂ h₂] at h

private lemma permCongr_finCongr_rfl {m : ℕ} (p : Equiv.Perm (Fin m)) :
    Equiv.permCongr (finCongr (rfl : m = m)) p = p := by
  ext i; rfl

/-- Eliminating `permOfPattern (PatternPerm.ofPerm hn σ) rfl`. -/
theorem permOfPattern_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    permOfPattern (PatternPerm.ofPerm hn σ) rfl = σ :=
  permCongr_finCongr_rfl σ

private lemma statWeight_permCongr {m n : ℕ} (h : m = n) (p : Equiv.Perm (Fin m)) :
    statWeight (Equiv.permCongr (finCongr h) p) = statWeight p := by
  subst h; rw [permCongr_finCongr_rfl]

/-- Statistic weight of `permOfPattern π h` equals `statWeight π.perm`. -/
theorem statWeight_permOfPattern {n : ℕ} (π : PatternPerm) (h : π.size = n) :
    statWeight (permOfPattern π h) = statWeight π.perm :=
  statWeight_permCongr h π.perm

private lemma isSeparablePerm_permCongr {m n : ℕ} (h : m = n) (p : Equiv.Perm (Fin m)) :
    (Equiv.permCongr (finCongr h) p).IsSeparablePerm ↔ p.IsSeparablePerm := by
  subst h; rw [permCongr_finCongr_rfl]

/-- Separability of `permOfPattern π h` in terms of `π.IsSeparablePerm`. -/
theorem isSeparablePerm_permOfPattern {n : ℕ} (π : PatternPerm) (h : π.size = n) :
    (permOfPattern π h).IsSeparablePerm ↔ π.IsSeparablePerm :=
  (isSeparablePerm_permCongr h π.perm).trans (PatternPerm.isSeparablePerm_iff_perm π).symm

private lemma avoidsPOP_permCongr {m n k : ℕ} (h : m = n) (p : Equiv.Perm (Fin m))
    (P : PartialOrder (Fin k)) :
    AvoidsPOP (Equiv.permCongr (finCongr h) p) P ↔ AvoidsPOP p P := by
  subst h; rw [permCongr_finCongr_rfl]

/-- POP avoidance of `permOfPattern π h` in terms of `π.perm`. -/
theorem avoidsPOP_permOfPattern {n k : ℕ} (π : PatternPerm) (h : π.size = n)
    (P : PartialOrder (Fin k)) :
    AvoidsPOP (permOfPattern π h) P ↔ AvoidsPOP π.perm P :=
  avoidsPOP_permCongr h π.perm P

private lemma evalV1_statWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evalV1 (statWeight σ) =
      monomial6 σ.ascentCount σ.descentCount σ.lmax 0 σ.lmin σ.rmin := by
  rw [statWeight_def, evalV1_monomial6]

private lemma evalVars_statWeight_u1st {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evalVars varP varQ varU 1 varS 1 (statWeight σ) =
      monomial6 σ.ascentCount σ.descentCount σ.lmax 0 σ.lmin 0 := by
  rw [statWeight_def, evalVars_monomial6, monomial6_def]; simp

private lemma evalVars_statWeight_u111 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evalVars varP varQ varU 1 1 1 (statWeight σ) =
      monomial6 σ.ascentCount σ.descentCount σ.lmax 0 0 0 := by
  rw [statWeight_def, evalVars_monomial6, monomial6_def]; simp

private lemma evalVars_statWeight_1vst {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evalVars varP varQ 1 varV varS varT (statWeight σ) =
      monomial6 σ.ascentCount σ.descentCount 0 σ.rmax σ.lmin σ.rmin := by
  rw [statWeight_def, evalVars_monomial6, monomial6_def]; simp

private lemma evalVars_statWeight_1v1t {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evalVars varP varQ 1 varV 1 varT (statWeight σ) =
      monomial6 σ.ascentCount σ.descentCount 0 σ.rmax 0 σ.rmin := by
  rw [statWeight_def, evalVars_monomial6, monomial6_def]; simp

private lemma evalVars_statWeight_1v11 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evalVars varP varQ 1 varV 1 1 (statWeight σ) =
      monomial6 σ.ascentCount σ.descentCount 0 σ.rmax 0 0 := by
  rw [statWeight_def, evalVars_monomial6, monomial6_def]; simp

private lemma asc_skewSum (α β : PatternPerm) : (α.skewSum β).asc = α.asc + β.asc := by
  have h := congrArg PatternPerm.des (PatternPerm.complement_skewSum α β)
  rwa [PatternPerm.des_complement_eq_asc, PatternPerm.des_directSum,
    PatternPerm.des_complement_eq_asc, PatternPerm.des_complement_eq_asc] at h

private lemma des_skewSum (α β : PatternPerm) : (α.skewSum β).des = α.des + β.des + 1 := by
  have h := congrArg PatternPerm.asc (PatternPerm.complement_skewSum α β)
  rwa [PatternPerm.asc_complement, PatternPerm.asc_directSum,
    PatternPerm.asc_complement, PatternPerm.asc_complement] at h

private lemma lmax_skewSum (α β : PatternPerm) : (α.skewSum β).lmax = α.lmax := by
  have h := congrArg PatternPerm.lmin (PatternPerm.complement_skewSum α β)
  rwa [PatternPerm.lmin_complement, PatternPerm.lmin_directSum, PatternPerm.lmin_complement] at h

private lemma rmax_skewSum (α β : PatternPerm) : (α.skewSum β).rmax = α.rmax + β.rmax := by
  have h := congrArg PatternPerm.rmin (PatternPerm.complement_skewSum α β)
  rwa [PatternPerm.rmin_complement, PatternPerm.rmin_directSum,
    PatternPerm.rmin_complement, PatternPerm.rmin_complement] at h

private lemma lmin_skewSum (α β : PatternPerm) : (α.skewSum β).lmin = α.lmin + β.lmin := by
  have h := congrArg PatternPerm.lmax (PatternPerm.complement_skewSum α β)
  rwa [PatternPerm.lmax_complement, PatternPerm.lmax_directSum,
    PatternPerm.lmax_complement, PatternPerm.lmax_complement] at h

private lemma rmin_skewSum (α β : PatternPerm) : (α.skewSum β).rmin = β.rmin := by
  have h := congrArg PatternPerm.rmax (PatternPerm.complement_skewSum α β)
  rwa [PatternPerm.rmax_complement, PatternPerm.rmax_directSum, PatternPerm.rmax_complement] at h

/-- Six-statistic weight formula for direct sum `α ⊕ β`. -/
theorem statWeight_perm_directSum (α β : PatternPerm) :
    statWeight (α.directSum β).perm =
      varP * evalV1 (statWeight α.perm) *
        evalVars varP varQ varU varV 1 varT (statWeight β.perm) := by
  rw [statWeight_def, evalV1_statWeight, statWeight_def, evalVars_monomial6]
  change monomial6 (α.directSum β).asc (α.directSum β).des (α.directSum β).lmax
      (α.directSum β).rmax (α.directSum β).lmin (α.directSum β).rmin = _
  rw [PatternPerm.asc_directSum, PatternPerm.des_directSum, PatternPerm.lmax_directSum,
    PatternPerm.rmax_directSum, PatternPerm.lmin_directSum, PatternPerm.rmin_directSum,
    monomial6_def]
  change varP ^ (α.asc + β.asc + 1) * varQ ^ (α.des + β.des) *
      varU ^ (α.lmax + β.lmax) * varV ^ β.rmax * varS ^ α.lmin * varT ^ (α.rmin + β.rmin) =
    varP * (varP ^ α.asc * varQ ^ α.des * varU ^ α.lmax * varV ^ 0 *
      varS ^ α.lmin * varT ^ α.rmin) *
      (varP ^ β.asc * varQ ^ β.des * varU ^ β.lmax * varV ^ β.rmax * 1 ^ β.lmin *
        varT ^ β.rmin)
  simp only [one_pow, pow_zero, mul_one, pow_add]; ring

/-- Six-statistic weight formula for appending a top maximum `α ⊕ 1`. -/
theorem statWeight_perm_appendTop (α : PatternPerm) :
    statWeight α.appendTop.perm =
      varP * varU * varV * varT * evalV1 (statWeight α.perm) := by
  rw [← PatternPerm.directSum_perm1_eq_appendTop, statWeight_perm_directSum]
  have hp1 : PatternPerm.perm1.perm = (1 : Equiv.Perm (Fin PatternPerm.perm1.size)) := by decide
  have h1 : statWeight PatternPerm.perm1.perm = varU * varV * varS * varT := by
    rw [hp1, statWeight_one_pos PatternPerm.perm1.size_pos]; simp [PatternPerm.size_perm1]
  rw [h1]
  simp only [map_mul, evalVars_varU, evalVars_varV, evalVars_varS, evalVars_varT]
  ring

/-- Six-statistic weight formula for skew sum `α ⊖ β`. -/
theorem statWeight_perm_skewSum (α β : PatternPerm) :
    statWeight (α.skewSum β).perm =
      varQ * evalVars varP varQ varU varV varS 1 (statWeight α.perm) *
        evalVars varP varQ 1 varV varS varT (statWeight β.perm) := by
  rw [statWeight_def, statWeight_def, statWeight_def, evalVars_monomial6, evalVars_monomial6]
  change monomial6 (α.skewSum β).asc (α.skewSum β).des (α.skewSum β).lmax
      (α.skewSum β).rmax (α.skewSum β).lmin (α.skewSum β).rmin = _
  rw [asc_skewSum, des_skewSum, lmax_skewSum, rmax_skewSum, lmin_skewSum, rmin_skewSum,
    monomial6_def]
  change varP ^ (α.asc + β.asc) * varQ ^ (α.des + β.des + 1) * varU ^ α.lmax *
      varV ^ (α.rmax + β.rmax) * varS ^ (α.lmin + β.lmin) * varT ^ β.rmin =
    varQ * (varP ^ α.asc * varQ ^ α.des * varU ^ α.lmax * varV ^ α.rmax *
      varS ^ α.lmin * 1 ^ α.rmin) *
      (varP ^ β.asc * varQ ^ β.des * 1 ^ β.lmax * varV ^ β.rmax * varS ^ β.lmin *
        varT ^ β.rmin)
  simp only [one_pow, pow_add]; ring

/-- Weight formula for Case 1 without prefix `D`: `(A ⊕ 1) ⊖ B`. -/
theorem statWeight_perm_case1_noC (A B : PatternPerm) :
    statWeight (A.appendTop.skewSum B).perm =
      varP * varQ * varU * varV *
        evalVars varP varQ varU 1 varS 1 (statWeight A.perm) *
        evalVars varP varQ 1 varV varS varT (statWeight B.perm) := by
  rw [statWeight_perm_skewSum, statWeight_perm_appendTop, evalVars_statWeight_u1st,
    evalVars_statWeight_1vst, evalV1_statWeight]
  simp only [monomial6_def, map_mul, map_pow, evalVars_varP, evalVars_varQ,
    evalVars_varU, evalVars_varV, evalVars_varS, evalVars_varT, one_pow, pow_zero, mul_one]
  ring

/-- Weight formula for Case 1 with prefix `D`: `D ⊕ ((A ⊕ 1) ⊖ B)`. -/
theorem statWeight_perm_case1_withC (D A B : PatternPerm) :
    statWeight (D.directSum (A.appendTop.skewSum B)).perm =
      varP ^ 2 * varQ * varU * varV *
        evalVars varP varQ varU 1 1 1 (statWeight A.perm) *
        evalVars varP varQ 1 varV 1 varT (statWeight B.perm) *
        evalV1 (statWeight D.perm) := by
  rw [statWeight_perm_directSum, statWeight_perm_case1_noC, evalVars_statWeight_u111,
    evalVars_statWeight_1v1t, evalV1_statWeight, evalVars_statWeight_u1st,
    evalVars_statWeight_1vst]
  simp only [monomial6_def, map_mul, map_pow, evalVars_varP, evalVars_varQ,
    evalVars_varU, evalVars_varV, evalVars_varS, evalVars_varT, pow_zero, mul_one]
  ring

/-- Weight formula for Case 2(a) without prefix `D`: `1 ⊖ R`. -/
theorem statWeight_perm_case2a_noD (R : PatternPerm) :
    statWeight (PatternPerm.perm1.skewSum R).perm =
      varQ * varU * varV * varS *
        evalVars varP varQ 1 varV varS varT (statWeight R.perm) := by
  rw [statWeight_perm_skewSum, evalVars_statWeight_1vst]
  have hp1 : PatternPerm.perm1.perm = (1 : Equiv.Perm (Fin PatternPerm.perm1.size)) := by decide
  have h1 : statWeight PatternPerm.perm1.perm = varU * varV * varS * varT := by
    rw [hp1, statWeight_one_pos PatternPerm.perm1.size_pos]; simp [PatternPerm.size_perm1]
  rw [h1]
  simp only [monomial6_def, map_mul, evalVars_varU, evalVars_varV, evalVars_varS, evalVars_varT,
    pow_zero, mul_one]
  ring

/-- Weight formula for Case 2(a) with prefix `D`: `D ⊕ (1 ⊖ R)`. -/
theorem statWeight_perm_case2a_withD (D R : PatternPerm) :
    statWeight (D.directSum (PatternPerm.perm1.skewSum R)).perm =
      varP * varQ * varU * varV *
        evalVars varP varQ 1 varV 1 varT (statWeight R.perm) *
        evalV1 (statWeight D.perm) := by
  rw [statWeight_perm_directSum, statWeight_perm_case2a_noD, evalVars_statWeight_1v1t,
    evalV1_statWeight, evalVars_statWeight_1vst]
  simp only [monomial6_def, map_mul, map_pow, evalVars_varP, evalVars_varQ,
    evalVars_varU, evalVars_varV, evalVars_varS, evalVars_varT, pow_zero, mul_one]
  ring

/-- Weight formula for Case 2(b) without prefix `D`: `(B ⊕ (1 ⊖ A)) ⊖ R`. -/
theorem statWeight_perm_case2b_noD (B A R : PatternPerm) :
    statWeight ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R).perm =
      varP * varQ ^ 2 * varU * varV *
        evalVars varP varQ 1 varV 1 1 (statWeight A.perm) *
        evalVars varP varQ varU 1 varS 1 (statWeight B.perm) *
        evalVars varP varQ 1 varV varS varT (statWeight R.perm) := by
  rw [statWeight_perm_skewSum, statWeight_perm_directSum, statWeight_perm_case2a_noD,
    evalVars_statWeight_1v11, evalVars_statWeight_u1st, evalVars_statWeight_1vst,
    evalV1_statWeight, evalVars_statWeight_1vst]
  simp only [monomial6_def, map_mul, map_pow, evalVars_varP, evalVars_varQ,
    evalVars_varU, evalVars_varV, evalVars_varS, evalVars_varT, one_pow, pow_zero, mul_one]
  ring

/-- Weight formula for Case 2(b) with prefix `D`: `D ⊕ ((B ⊕ (1 ⊖ A)) ⊖ R)`. -/
theorem statWeight_perm_case2b_withD (D B A R : PatternPerm) :
    statWeight (D.directSum ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R)).perm =
      varP ^ 2 * varQ ^ 2 * varU * varV *
        evalVars varP varQ 1 varV 1 1 (statWeight A.perm) *
        evalVars varP varQ varU 1 1 1 (statWeight B.perm) *
        evalVars varP varQ 1 varV 1 varT (statWeight R.perm) *
        evalV1 (statWeight D.perm) := by
  rw [statWeight_perm_directSum, statWeight_perm_case2b_noD,
    evalVars_statWeight_1v11, evalVars_statWeight_u111, evalVars_statWeight_1v1t,
    evalV1_statWeight, evalVars_statWeight_u1st, evalVars_statWeight_1vst]
  simp only [monomial6_def, map_mul, map_pow, evalVars_varP, evalVars_varQ,
    evalVars_varU, evalVars_varV, evalVars_varS, evalVars_varT, pow_zero, mul_one]
  ring

private lemma avoidsPOP_of_le {τ σ : PatternPerm} {k : ℕ} {P : PartialOrder (Fin k)}
    (hle : τ ≤ σ) (h : AvoidsPOP σ.perm P) : AvoidsPOP τ.perm P := by
  rw [avoidsPOP_iff] at h ⊢
  rintro ⟨g, hg⟩
  rcases hle with ⟨e⟩
  exact h ⟨g.trans e.toOrderEmbedding, fun a b hab ↦
    (e.perm_apply_lt_iff (g a) (g b)).mpr (hg a b hab)⟩

/-- Direct sum POP avoidance for `flatTopPOP j` (`2 ≤ j`). -/
theorem avoidsPOP_perm_directSum_flatTopPOP_iff (α β : PatternPerm) {j : ℕ} (hj : 2 ≤ j) :
    AvoidsPOP (α.directSum β).perm (flatTopPOP j) ↔
      AvoidsPOP α.perm (flatTopPOP j) ∧ AvoidsPOP β.perm (flatTopPOP j) := by
  rw [avoidsPOP_flatTopPOP_iff_sub_le hj, avoidsPOP_flatTopPOP_iff_sub_le hj,
    avoidsPOP_flatTopPOP_iff_sub_le hj]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · have hi := h (Fin.castAdd β.size i)
      have hv : ((α.directSum β).perm (Fin.castAdd β.size i)).val = (α.perm i).val :=
        congrArg Fin.val (PatternPerm.perm_directSum_castAdd α β i)
      simp only [Fin.val_castAdd] at hi
      omega
    · have hk := h (Fin.natAdd α.size k)
      have hv : ((α.directSum β).perm (Fin.natAdd α.size k)).val = α.size + (β.perm k).val :=
        congrArg Fin.val (PatternPerm.perm_directSum_natAdd α β k)
      simp only [Fin.val_natAdd] at hk
      omega
  · rintro ⟨hα, hβ⟩ x
    have hxlt : x.val < α.size + β.size := PatternPerm.size_directSum α β ▸ x.isLt
    rw [PatternPerm.val_perm_directSum]
    split_ifs with hx
    · exact hα ⟨x.val, hx⟩
    · have hk := hβ ⟨x.val - α.size, by omega⟩
      dsimp at hk
      omega

/-- Direct sum POP avoidance for `flatBotPOP l` (`2 ≤ l`). -/
theorem avoidsPOP_perm_directSum_flatBotPOP_iff (α β : PatternPerm) {l : ℕ} (hl : 2 ≤ l) :
    AvoidsPOP (α.directSum β).perm (flatBotPOP l) ↔
      AvoidsPOP α.perm (flatBotPOP l) ∧ AvoidsPOP β.perm (flatBotPOP l) := by
  rw [avoidsPOP_flatBotPOP_iff_le_sub hl, avoidsPOP_flatBotPOP_iff_le_sub hl,
    avoidsPOP_flatBotPOP_iff_le_sub hl]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · have hi := h (Fin.castAdd β.size i)
      have hv : ((α.directSum β).perm (Fin.castAdd β.size i)).val = (α.perm i).val :=
        congrArg Fin.val (PatternPerm.perm_directSum_castAdd α β i)
      simp only [Fin.val_castAdd] at hi
      omega
    · have hk := h (Fin.natAdd α.size k)
      have hv : ((α.directSum β).perm (Fin.natAdd α.size k)).val = α.size + (β.perm k).val :=
        congrArg Fin.val (PatternPerm.perm_directSum_natAdd α β k)
      simp only [Fin.val_natAdd] at hk
      omega
  · rintro ⟨hα, hβ⟩ x
    have hxlt : x.val < α.size + β.size := PatternPerm.size_directSum α β ▸ x.isLt
    rw [PatternPerm.val_perm_directSum]
    split_ifs with hx
    · exact hα ⟨x.val, hx⟩
    · have hk := hβ ⟨x.val - α.size, by omega⟩
      dsimp at hk
      omega

/-- Skew sum POP avoidance for `flatTopPOP j` (`2 ≤ j`). -/
theorem avoidsPOP_perm_skewSum_flatTopPOP_iff (α β : PatternPerm) {j : ℕ} (hj : 2 ≤ j) :
    AvoidsPOP (α.skewSum β).perm (flatTopPOP j) ↔
      β.size + 2 ≤ j ∧
        AvoidsPOP α.perm (flatTopPOP (j - β.size)) ∧
        AvoidsPOP β.perm (flatTopPOP j) := by
  constructor
  · intro h
    have hβ : AvoidsPOP β.perm (flatTopPOP j) :=
      avoidsPOP_of_le (PatternPerm.le_skewSum_right α β) h
    rw [avoidsPOP_flatTopPOP_iff_sub_le hj] at h
    let x₀ : Fin (α.skewSum β).size :=
      Fin.castAdd β.size (α.perm.symm ⟨α.size - 1, Nat.sub_lt α.size_pos Nat.one_pos⟩)
    have hx₀ := h x₀
    have hv₀ : ((α.skewSum β).perm x₀).val = α.size - 1 + β.size := by
      have hp : (α.skewSum β).perm x₀ =
          Fin.addNat (α.perm (α.perm.symm ⟨α.size - 1, Nat.sub_lt α.size_pos Nat.one_pos⟩))
            β.size := by
        simpa only [PatternPerm.size_skewSum] using
          PatternPerm.perm_skewSum_castAdd α β
            (α.perm.symm ⟨α.size - 1, Nat.sub_lt α.size_pos Nat.one_pos⟩)
      rw [hp, Fin.val_addNat, α.perm.apply_symm_apply]
    have hx₀_lt : x₀.val ≤ α.size - 1 := by
      change (α.perm.symm ⟨α.size - 1, Nat.sub_lt α.size_pos Nat.one_pos⟩).val ≤ α.size - 1
      have := (α.perm.symm ⟨α.size - 1, Nat.sub_lt α.size_pos Nat.one_pos⟩).isLt
      omega
    have hβj : β.size + 2 ≤ j := by omega
    refine ⟨hβj, (avoidsPOP_flatTopPOP_iff_sub_le (by omega) α.perm).mpr fun i ↦ ?_, hβ⟩
    have hi := h (Fin.castAdd β.size i)
    have hvi : ((α.skewSum β).perm (Fin.castAdd β.size i)).val = (α.perm i).val + β.size := by
      have hp := congrArg Fin.val (PatternPerm.perm_skewSum_castAdd α β i)
      simpa only [PatternPerm.size_skewSum, Fin.val_addNat] using hp
    simp only [Fin.val_castAdd] at hi
    omega
  · rintro ⟨hβj, hα, hβ⟩
    rw [avoidsPOP_flatTopPOP_iff_sub_le hj] at hβ ⊢
    rw [avoidsPOP_flatTopPOP_iff_sub_le (by omega)] at hα
    intro x
    have hxlt : x.val < α.size + β.size := PatternPerm.size_skewSum α β ▸ x.isLt
    rw [PatternPerm.val_perm_skewSum]
    split_ifs with hx
    · have hi := hα ⟨x.val, hx⟩
      dsimp at hi
      omega
    · have hk := hβ ⟨x.val - α.size, by omega⟩
      dsimp at hk
      omega

/-- Skew sum POP avoidance for `flatBotPOP l` (`2 ≤ l`). -/
theorem avoidsPOP_perm_skewSum_flatBotPOP_iff (α β : PatternPerm) {l : ℕ} (hl : 2 ≤ l) :
    AvoidsPOP (α.skewSum β).perm (flatBotPOP l) ↔
      α.size + 2 ≤ l ∧
        AvoidsPOP α.perm (flatBotPOP l) ∧
        AvoidsPOP β.perm (flatBotPOP (l - α.size)) := by
  have hrc : ∀ (π : PatternPerm) (k : ℕ),
      AvoidsPOP (Fin.revPerm * π.perm * Fin.revPerm) (flatTopPOP k) ↔
        AvoidsPOP π.revComplement.perm (flatTopPOP k) := fun _ _ ↦ Iff.rfl
  have hL : AvoidsPOP (α.skewSum β).perm (flatBotPOP l) ↔
      AvoidsPOP (β.revComplement.skewSum α.revComplement).perm (flatTopPOP l) := by
    rw [← avoidsPOP_revComplement_flatTopPOP_iff, hrc]
    exact (congrArg (fun x : PatternPerm ↦ AvoidsPOP x.perm (flatTopPOP l))
      (PatternPerm.revComplement_skewSum α β)).to_iff
  have hα : AvoidsPOP α.perm (flatBotPOP l) ↔ AvoidsPOP α.revComplement.perm (flatTopPOP l) := by
    rw [← avoidsPOP_revComplement_flatTopPOP_iff, hrc]
  have hβ : ∀ k, AvoidsPOP β.perm (flatBotPOP k) ↔
      AvoidsPOP β.revComplement.perm (flatTopPOP k) := fun k ↦ by
    rw [← avoidsPOP_revComplement_flatTopPOP_iff, hrc]
  rw [hL, avoidsPOP_perm_skewSum_flatTopPOP_iff β.revComplement α.revComplement hl, hα, hβ]
  change (α.size + 2 ≤ l ∧ AvoidsPOP β.revComplement.perm (flatTopPOP (l - α.size)) ∧
      AvoidsPOP α.revComplement.perm (flatTopPOP l)) ↔ _
  tauto

/-- Position of the maximum value `π.size - 1` in `π`. -/
def maxPos (π : PatternPerm) : Fin π.size :=
  π.perm.symm ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩

/-- Number of elements to the right of the maximum in `π`. -/
def rightOfMax (π : PatternPerm) : ℕ := π.size - 1 - (maxPos π).val

/-- Position of the second-largest value `π.size - 2` in `π` (`2 ≤ π.size`). -/
def secondMaxPos (π : PatternPerm) (h2 : 2 ≤ π.size) : Fin π.size :=
  π.perm.symm ⟨π.size - 2, by omega⟩

/-- Predicate asserting that `n - 1` lies to the left of `n` (vacuously true for size `1`). -/
def secondMaxLeft (π : PatternPerm) : Prop :=
  ∀ h2 : 2 ≤ π.size, secondMaxPos π h2 < maxPos π

/-- Predicate asserting that `2 ≤ π.size` and `n - 1` lies to the right of `n`. -/
def secondMaxRight (π : PatternPerm) : Prop :=
  ∃ h2 : 2 ≤ π.size, maxPos π < secondMaxPos π h2

private lemma val_maxPos_perm1 : (maxPos PatternPerm.perm1).val = 0 := by
  have hp : (maxPos PatternPerm.perm1).val < 1 :=
    PatternPerm.size_perm1 ▸ (maxPos PatternPerm.perm1).isLt
  omega

private lemma rightOfMax_perm1 : rightOfMax PatternPerm.perm1 = 0 := by
  dsimp only [rightOfMax]; rw [val_maxPos_perm1, PatternPerm.size_perm1]

private lemma val_maxPos_permCongr {m n : ℕ} (h : m = n) (hm : 0 < m) (p : Equiv.Perm (Fin m)) :
    ((Equiv.permCongr (finCongr h) p).symm ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).val =
      (p.symm ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val := by
  subst h; rw [permCongr_finCongr_rfl]

private lemma val_secondMaxPos_permCongr {m n : ℕ} (h : m = n) (hm : 2 ≤ m)
    (p : Equiv.Perm (Fin m)) :
    ((Equiv.permCongr (finCongr h) p).symm ⟨n - 2, by omega⟩).val =
      (p.symm ⟨m - 2, by omega⟩).val := by
  subst h; rw [permCongr_finCongr_rfl]

/-- Pattern characterization of `SepFlatLeftPred`. -/
theorem sepFlatLeftPred_iff_pattern {j l i n : ℕ} (hn : 0 < n) (π : PatternPerm)
    (hsz : π.size = n) :
    SepFlatLeftPred j l i n (permOfPattern π hsz) ↔
      π.IsSeparablePerm ∧ AvoidsPOP π.perm (flatTopPOP j) ∧
        AvoidsPOP π.perm (flatBotPOP l) ∧ rightOfMax π = i ∧ secondMaxLeft π := by
  rw [sepFlatLeftPred_def, sepFlatPred_def, isSeparablePerm_permOfPattern,
    avoidsPOP_permOfPattern, avoidsPOP_permOfPattern]
  have hmax : ((permOfPattern π hsz).symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val =
      (maxPos π).val :=
    val_maxPos_permCongr hsz π.size_pos π.perm
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, _, hpos, hleft⟩
    refine ⟨h1, h2, h3, ?_, fun h2π ↦ ?_⟩
    · have := (maxPos π).isLt; dsimp only [rightOfMax]; omega
    · have hl := Fin.lt_def.mp (hleft (by omega : 2 ≤ n))
      change ((Equiv.permCongr (finCongr hsz) π.perm).symm ⟨n - 2, _⟩).val < _ at hl
      rw [hmax, val_secondMaxPos_permCongr hsz h2π π.perm] at hl
      exact Fin.lt_def.mpr hl
  · rintro ⟨h1, h2, h3, hright, hleft⟩
    refine ⟨⟨h1, h2, h3⟩, hn, ?_, fun h2n ↦ ?_⟩
    · have := (maxPos π).isLt; dsimp only [rightOfMax] at hright; omega
    · have h2π : 2 ≤ π.size := by omega
      change ((Equiv.permCongr (finCongr hsz) π.perm).symm ⟨n - 2, _⟩).val < _
      rw [hmax, val_secondMaxPos_permCongr hsz h2π π.perm]
      exact Fin.lt_def.mp (hleft h2π)

/-- Pattern characterization of `SepFlatRightPred`. -/
theorem sepFlatRightPred_iff_pattern {j l i n : ℕ} (hn : 0 < n) (π : PatternPerm)
    (hsz : π.size = n) :
    SepFlatRightPred j l i n (permOfPattern π hsz) ↔
      π.IsSeparablePerm ∧ AvoidsPOP π.perm (flatTopPOP j) ∧
        AvoidsPOP π.perm (flatBotPOP l) ∧ rightOfMax π = i ∧ secondMaxRight π := by
  rw [sepFlatRightPred_def, sepFlatPred_def, isSeparablePerm_permOfPattern,
    avoidsPOP_permOfPattern, avoidsPOP_permOfPattern]
  have hmax : ((permOfPattern π hsz).symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val =
      (maxPos π).val :=
    val_maxPos_permCongr hsz π.size_pos π.perm
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h2n, hpos, hright⟩
    have h2π : 2 ≤ π.size := by omega
    refine ⟨h1, h2, h3, ?_, h2π, ?_⟩
    · have := (maxPos π).isLt; dsimp only [rightOfMax]; omega
    · have hr := Fin.lt_def.mp hright
      change _ < ((Equiv.permCongr (finCongr hsz) π.perm).symm ⟨n - 2, _⟩).val at hr
      rw [hmax, val_secondMaxPos_permCongr hsz h2π π.perm] at hr
      exact Fin.lt_def.mpr hr
  · rintro ⟨h1, h2, h3, hright, h2π, hsec⟩
    refine ⟨⟨h1, h2, h3⟩, by omega, ?_, ?_⟩
    · have := (maxPos π).isLt; dsimp only [rightOfMax] at hright; omega
    · change _ < ((Equiv.permCongr (finCongr hsz) π.perm).symm ⟨n - 2, _⟩).val
      rw [hmax, val_secondMaxPos_permCongr hsz h2π π.perm]
      exact Fin.lt_def.mp hsec

private lemma val_maxPos_directSum (α β : PatternPerm) :
    (maxPos (α.directSum β)).val = α.size + (maxPos β).val := by
  have heq : maxPos (α.directSum β) =
      (Fin.natAdd α.size (maxPos β)).cast (PatternPerm.size_directSum α β).symm := by
    refine Equiv.symm_apply_eq _ |>.mpr (Fin.ext ?_)
    have hcast : (Fin.natAdd α.size (maxPos β)).cast (PatternPerm.size_directSum α β).symm =
        Fin.natAdd α.size (maxPos β) := rfl
    rw [hcast, PatternPerm.perm_directSum_natAdd]
    have hβ : (β.perm (maxPos β)).val = β.size - 1 :=
      congrArg Fin.val (β.perm.apply_symm_apply _)
    simp only [Fin.val_natAdd, hβ, PatternPerm.size_directSum]
    have := β.size_pos; omega
  rw [heq]; rfl

private lemma rightOfMax_directSum (α β : PatternPerm) :
    rightOfMax (α.directSum β) = rightOfMax β := by
  dsimp only [rightOfMax]
  rw [val_maxPos_directSum, PatternPerm.size_directSum]
  have := (maxPos β).isLt; omega

private lemma val_secondMaxPos_directSum (α β : PatternPerm) (hβ : 2 ≤ β.size) :
    (secondMaxPos (α.directSum β) (by simp only [PatternPerm.size_directSum]; omega)).val =
      α.size + (secondMaxPos β hβ).val := by
  have heq : secondMaxPos (α.directSum β) (by simp only [PatternPerm.size_directSum]; omega) =
      (Fin.natAdd α.size (secondMaxPos β hβ)).cast (PatternPerm.size_directSum α β).symm := by
    refine Equiv.symm_apply_eq _ |>.mpr (Fin.ext ?_)
    have hcast : (Fin.natAdd α.size (secondMaxPos β hβ)).cast
        (PatternPerm.size_directSum α β).symm = Fin.natAdd α.size (secondMaxPos β hβ) := rfl
    rw [hcast, PatternPerm.perm_directSum_natAdd]
    have h2 : (β.perm (secondMaxPos β hβ)).val = β.size - 2 :=
      congrArg Fin.val (β.perm.apply_symm_apply _)
    simp only [Fin.val_natAdd, h2, PatternPerm.size_directSum]
    omega
  rw [heq]; rfl

/-- Characterization of `secondMaxLeft` on a direct sum `α ⊕ β` when `2 ≤ β.size`. -/
theorem secondMaxLeft_directSum_iff (α β : PatternPerm) (hβ : 2 ≤ β.size) :
    secondMaxLeft (α.directSum β) ↔ secondMaxLeft β := by
  dsimp only [secondMaxLeft]
  have htot : 2 ≤ (α.directSum β).size := by simp only [PatternPerm.size_directSum]; omega
  constructor
  · intro h _
    have hl := Fin.lt_def.mp (h htot)
    rw [val_maxPos_directSum, val_secondMaxPos_directSum α β hβ] at hl
    exact Fin.lt_def.mpr (by omega)
  · intro h _
    rw [Fin.lt_def, val_maxPos_directSum, val_secondMaxPos_directSum α β hβ]
    have := Fin.lt_def.mp (h hβ); omega

/-- Characterization of `secondMaxRight` on a direct sum `α ⊕ β` when `2 ≤ β.size`. -/
theorem secondMaxRight_directSum_iff (α β : PatternPerm) (hβ : 2 ≤ β.size) :
    secondMaxRight (α.directSum β) ↔ secondMaxRight β := by
  dsimp only [secondMaxRight]
  have htot : 2 ≤ (α.directSum β).size := by simp only [PatternPerm.size_directSum]; omega
  constructor
  · rintro ⟨_, h⟩
    have hr := Fin.lt_def.mp h
    rw [val_maxPos_directSum, val_secondMaxPos_directSum α β hβ] at hr
    exact ⟨hβ, Fin.lt_def.mpr (by omega)⟩
  · rintro ⟨_, h⟩
    refine ⟨htot, ?_⟩
    rw [Fin.lt_def, val_maxPos_directSum, val_secondMaxPos_directSum α β hβ]
    have := Fin.lt_def.mp h; omega

private lemma rightOfMax_appendTop (α : PatternPerm) : rightOfMax α.appendTop = 0 := by
  rw [← PatternPerm.directSum_perm1_eq_appendTop, rightOfMax_directSum, rightOfMax_perm1]

private lemma secondMaxLeft_appendTop (α : PatternPerm) : secondMaxLeft α.appendTop := by
  intro h2
  have hmax : (maxPos α.appendTop).val = α.size := by
    rw [← PatternPerm.directSum_perm1_eq_appendTop, val_maxPos_directSum, val_maxPos_perm1,
      add_zero]
  rw [Fin.lt_def, hmax]
  have hlt : (secondMaxPos α.appendTop h2).val < α.size + 1 :=
    PatternPerm.size_appendTop α ▸ (secondMaxPos α.appendTop h2).isLt
  refine lt_of_le_of_ne (by omega) fun heq ↦ ?_
  have heqFin : secondMaxPos α.appendTop h2 =
      (Fin.last α.size).cast (PatternPerm.size_appendTop α).symm :=
    Fin.ext (by simp [heq])
  have hv := congrArg (fun x ↦ (α.appendTop.perm x).val) heqFin
  have h1 : (α.appendTop.perm (secondMaxPos α.appendTop h2)).val = α.appendTop.size - 2 :=
    congrArg Fin.val (α.appendTop.perm.apply_symm_apply _)
  have hcast : (Fin.last α.size).cast (PatternPerm.size_appendTop α).symm = Fin.last α.size := rfl
  have hsz : α.appendTop.size = α.size + 1 := PatternPerm.size_appendTop α
  have hlast : (α.appendTop.perm (Fin.last α.size)).val = α.size :=
    congrArg Fin.val (PatternPerm.perm_appendTop_last α)
  rw [h1, hcast] at hv
  omega

private lemma val_maxPos_skewSum (α β : PatternPerm) :
    (maxPos (α.skewSum β)).val = (maxPos α).val := by
  have heq : maxPos (α.skewSum β) =
      (Fin.castAdd β.size (maxPos α)).cast (PatternPerm.size_skewSum α β).symm := by
    refine Equiv.symm_apply_eq _ |>.mpr (Fin.ext ?_)
    have hcast : (Fin.castAdd β.size (maxPos α)).cast (PatternPerm.size_skewSum α β).symm =
        Fin.castAdd β.size (maxPos α) := rfl
    rw [hcast, PatternPerm.perm_skewSum_castAdd]
    have hα : (α.perm (maxPos α)).val = α.size - 1 :=
      congrArg Fin.val (α.perm.apply_symm_apply _)
    simp only [Fin.val_addNat, hα, PatternPerm.size_skewSum]
    have := α.size_pos; omega
  rw [heq]; rfl

private lemma rightOfMax_skewSum (α β : PatternPerm) :
    rightOfMax (α.skewSum β) = rightOfMax α + β.size := by
  dsimp only [rightOfMax]
  rw [val_maxPos_skewSum, PatternPerm.size_skewSum]
  have := (maxPos α).isLt; omega

private lemma val_secondMaxPos_skewSum_of_two_le (α β : PatternPerm) (hα : 2 ≤ α.size) :
    (secondMaxPos (α.skewSum β) (by simp only [PatternPerm.size_skewSum]; omega)).val =
      (secondMaxPos α hα).val := by
  have heq : secondMaxPos (α.skewSum β) (by simp only [PatternPerm.size_skewSum]; omega) =
      (Fin.castAdd β.size (secondMaxPos α hα)).cast (PatternPerm.size_skewSum α β).symm := by
    refine Equiv.symm_apply_eq _ |>.mpr (Fin.ext ?_)
    have hcast : (Fin.castAdd β.size (secondMaxPos α hα)).cast
        (PatternPerm.size_skewSum α β).symm = Fin.castAdd β.size (secondMaxPos α hα) := rfl
    rw [hcast, PatternPerm.perm_skewSum_castAdd]
    have h2 : (α.perm (secondMaxPos α hα)).val = α.size - 2 :=
      congrArg Fin.val (α.perm.apply_symm_apply _)
    simp only [Fin.val_addNat, h2, PatternPerm.size_skewSum]
    omega
  rw [heq]; rfl

private lemma secondMaxLeft_skewSum_iff (α β : PatternPerm) (hα : 2 ≤ α.size) :
    secondMaxLeft (α.skewSum β) ↔ secondMaxLeft α := by
  dsimp only [secondMaxLeft]
  have htot : 2 ≤ (α.skewSum β).size := by simp only [PatternPerm.size_skewSum]; omega
  constructor
  · intro h _
    have hl := Fin.lt_def.mp (h htot)
    rw [val_maxPos_skewSum, val_secondMaxPos_skewSum_of_two_le α β hα] at hl
    exact Fin.lt_def.mpr hl
  · intro h _
    rw [Fin.lt_def, val_maxPos_skewSum, val_secondMaxPos_skewSum_of_two_le α β hα]
    exact Fin.lt_def.mp (h hα)

private lemma secondMaxRight_skewSum_iff (α β : PatternPerm) (hα : 2 ≤ α.size) :
    secondMaxRight (α.skewSum β) ↔ secondMaxRight α := by
  dsimp only [secondMaxRight]
  have htot : 2 ≤ (α.skewSum β).size := by simp only [PatternPerm.size_skewSum]; omega
  constructor
  · rintro ⟨_, h⟩
    have hr := Fin.lt_def.mp h
    rw [val_maxPos_skewSum, val_secondMaxPos_skewSum_of_two_le α β hα] at hr
    exact ⟨hα, Fin.lt_def.mpr hr⟩
  · rintro ⟨_, h⟩
    refine ⟨htot, ?_⟩
    rw [Fin.lt_def, val_maxPos_skewSum, val_secondMaxPos_skewSum_of_two_le α β hα]
    exact Fin.lt_def.mp h

private lemma secondMaxRight_perm1_skewSum (R : PatternPerm) :
    secondMaxRight (PatternPerm.perm1.skewSum R) := by
  have h2 : 2 ≤ (PatternPerm.perm1.skewSum R).size := by
    simp only [PatternPerm.size_skewSum, PatternPerm.size_perm1]; have := R.size_pos; omega
  refine ⟨h2, ?_⟩
  have hmax : (maxPos (PatternPerm.perm1.skewSum R)).val = 0 := by
    rw [val_maxPos_skewSum, val_maxPos_perm1]
  have hsec : (secondMaxPos (PatternPerm.perm1.skewSum R) h2).val = 1 + (maxPos R).val := by
    let idx : Fin (PatternPerm.perm1.skewSum R).size :=
      ⟨1 + (maxPos R).val, by
        rw [PatternPerm.size_skewSum, PatternPerm.size_perm1]
        have := (maxPos R).isLt; omega⟩
    have hv : ((PatternPerm.perm1.skewSum R).perm idx).val =
        (PatternPerm.perm1.skewSum R).size - 2 := by
      rw [PatternPerm.val_perm_skewSum]
      have hge : ¬ idx.val < PatternPerm.perm1.size := by
        change ¬ 1 + (maxPos R).val < PatternPerm.perm1.size
        rw [PatternPerm.size_perm1]; omega
      rw [dite_eq_right hge]
      have hidx_lt : idx.val < PatternPerm.perm1.size + R.size :=
        PatternPerm.size_skewSum PatternPerm.perm1 R ▸ idx.isLt
      have hsub : (⟨idx.val - PatternPerm.perm1.size, by omega⟩ : Fin R.size) = maxPos R :=
        Fin.ext (by
          change 1 + (maxPos R).val - PatternPerm.perm1.size = _
          rw [PatternPerm.size_perm1]; omega)
      rw [hsub, show (R.perm (maxPos R)).val = R.size - 1 from
        congrArg Fin.val (R.perm.apply_symm_apply _),
        PatternPerm.size_skewSum, PatternPerm.size_perm1]
      have := R.size_pos; omega
    have heq : secondMaxPos (PatternPerm.perm1.skewSum R) h2 = idx :=
      Equiv.symm_apply_eq _ |>.mpr (Fin.ext hv.symm)
    rw [heq]
  rw [Fin.lt_def, hmax, hsec]; omega

private lemma not_secondMaxLeft_of_secondMaxRight {π : PatternPerm} (h : secondMaxRight π) :
    ¬ secondMaxLeft π := by
  rcases h with ⟨h2, hlt⟩
  exact fun hl ↦ lt_asymm hlt (hl h2)

end SkewSumTools

/-! ### 2. Deterministic Stankova Splits (`sumLastComp` & `skewFirstSplitEquiv`) -/

section StankovaSplits

/-- Skew sum `1 ⊖ A` is sum-irreducible. -/
theorem isSumIrreducible_perm1_skewSum (A : PatternPerm) :
    (PatternPerm.perm1.skewSum A).IsSumIrreducible := by
  intro hred
  exact PatternPerm.not_isSumReducible_and_isSkewReducible _
    ⟨hred, PatternPerm.isSkewReducible_skewSum _ _⟩

private lemma isSumReducible_directSum_perm1_skewSum (B A : PatternPerm) :
    (B.directSum (PatternPerm.perm1.skewSum A)).IsSumReducible :=
  PatternPerm.isSumReducible_directSum _ _

private lemma isSkewIrreducible_directSum_perm1_skewSum (B A : PatternPerm) :
    (B.directSum (PatternPerm.perm1.skewSum A)).IsSkewIrreducible := by
  intro hskew
  exact PatternPerm.not_isSumReducible_and_isSkewReducible _
    ⟨isSumReducible_directSum_perm1_skewSum B A, hskew⟩

private lemma isSkewIrreducible_appendTop (A : PatternPerm) :
    A.appendTop.IsSkewIrreducible := by
  intro hskew
  rw [← PatternPerm.directSum_perm1_eq_appendTop] at hskew
  exact PatternPerm.not_isSumReducible_and_isSkewReducible _
    ⟨PatternPerm.isSumReducible_directSum _ _, hskew⟩

/-- Every skew sum `α ⊖ β` is sum-irreducible. -/
theorem isSumIrreducible_skewSum (α β : PatternPerm) :
    (α.skewSum β).IsSumIrreducible := by
  intro hred
  exact PatternPerm.not_isSumReducible_and_isSkewReducible _
    ⟨hred, PatternPerm.isSkewReducible_skewSum _ _⟩

/-- Deterministic extraction of the optional direct-sum prefix and final sum-irreducible block. -/
noncomputable def sumLastComp (π : PatternPerm) : Option PatternPerm × PatternPerm :=
  by
    classical
    exact if h : π.IsSumReducible then
      let p := PatternPerm.sumLastSplitEquiv ⟨π, h⟩
      (some p.1.1, p.1.2)
    else (none, π)

/-- Second component of `sumLastComp π` is always sum-irreducible. -/
theorem sumLastComp_snd_irr (π : PatternPerm) : (sumLastComp π).2.IsSumIrreducible := by
  classical
  dsimp only [sumLastComp]
  split_ifs with h
  · exact (PatternPerm.sumLastSplitEquiv ⟨π, h⟩).2
  · exact h

/-- Evaluating `sumLastComp` on a direct sum with a sum-irreducible right factor. -/
theorem sumLastComp_directSum {D M : PatternPerm} (hM : M.IsSumIrreducible) :
    sumLastComp (D.directSum M) = (some D, M) := by
  classical
  dsimp only [sumLastComp]
  rw [dite_eq_left (PatternPerm.isSumReducible_directSum D M),
    PatternPerm.sumLastSplitEquiv_directSum hM]

/-- Reconstructing `π` from `sumLastComp π` when `¬ π.IsSumIrreducible`. -/
theorem sumLastComp_of_not_irr {π : PatternPerm} (hnotirr : ¬ π.IsSumIrreducible) :
    ∃ D, (sumLastComp π).1 = some D ∧ D.directSum (sumLastComp π).2 = π := by
  classical
  have hred : π.IsSumReducible := by by_contra hcon; exact hnotirr hcon
  dsimp only [sumLastComp]
  rw [dite_eq_left hred]
  exact ⟨_, rfl, PatternPerm.directSum_sumLastSplitEquiv ⟨π, hred⟩⟩

/-- Left skew component via `skewFirstSplitEquiv`. -/
noncomputable def skewL (M : PatternPerm) : PatternPerm :=
  by
    classical
    exact if h : M.IsSkewReducible then (PatternPerm.skewFirstSplitEquiv ⟨M, h⟩).1.1 else M

/-- Right skew component via `skewFirstSplitEquiv`. -/
noncomputable def skewR (M : PatternPerm) : PatternPerm :=
  by
    classical
    exact if h : M.IsSkewReducible then (PatternPerm.skewFirstSplitEquiv ⟨M, h⟩).1.2 else M

private lemma skewL_skewSum {L R : PatternPerm} (hL : L.IsSkewIrreducible) :
    skewL (L.skewSum R) = L := by
  classical
  dsimp only [skewL]
  rw [dite_eq_left (PatternPerm.isSkewReducible_skewSum L R),
    PatternPerm.skewFirstSplitEquiv_skewSum hL]

private lemma skewR_skewSum {L R : PatternPerm} (hL : L.IsSkewIrreducible) :
    skewR (L.skewSum R) = R := by
  classical
  dsimp only [skewR]
  rw [dite_eq_left (PatternPerm.isSkewReducible_skewSum L R),
    PatternPerm.skewFirstSplitEquiv_skewSum hL]

/-- Left sum component via `sumLastSplitEquiv`. -/
noncomputable def sumLastFst (L : PatternPerm) : PatternPerm :=
  by
    classical
    exact if h : L.IsSumReducible then (PatternPerm.sumLastSplitEquiv ⟨L, h⟩).1.1 else L

/-- Right sum component via `sumLastSplitEquiv`. -/
noncomputable def sumLastSnd (L : PatternPerm) : PatternPerm :=
  by
    classical
    exact if h : L.IsSumReducible then (PatternPerm.sumLastSplitEquiv ⟨L, h⟩).1.2 else L

private lemma sumLastFst_directSum {B T : PatternPerm} (hT : T.IsSumIrreducible) :
    sumLastFst (B.directSum T) = B := by
  classical
  dsimp only [sumLastFst]
  rw [dite_eq_left (PatternPerm.isSumReducible_directSum B T),
    PatternPerm.sumLastSplitEquiv_directSum hT]

private lemma sumLastSnd_directSum {B T : PatternPerm} (hT : T.IsSumIrreducible) :
    sumLastSnd (B.directSum T) = T := by
  classical
  dsimp only [sumLastSnd]
  rw [dite_eq_left (PatternPerm.isSumReducible_directSum B T),
    PatternPerm.sumLastSplitEquiv_directSum hT]

/-- Deterministic extraction of `A` in Case 1 `(A ⊕ 1) ⊖ B`. -/
noncomputable def case1A (M : PatternPerm) : PatternPerm := sumLastFst (skewL M)
/-- Deterministic extraction of `B` in Case 1 `(A ⊕ 1) ⊖ B`. -/
noncomputable def case1B (M : PatternPerm) : PatternPerm := skewR M
/-- Deterministic extraction of `R` in Case 2(a) `1 ⊖ R`. -/
noncomputable def case2aR (M : PatternPerm) : PatternPerm := skewR M
/-- Deterministic extraction of `A` in Case 2(b) `(B ⊕ (1 ⊖ A)) ⊖ R`. -/
noncomputable def case2bA (M : PatternPerm) : PatternPerm := skewR (sumLastSnd (skewL M))
/-- Deterministic extraction of `B` in Case 2(b) `(B ⊕ (1 ⊖ A)) ⊖ R`. -/
noncomputable def case2bB (M : PatternPerm) : PatternPerm := sumLastFst (skewL M)
/-- Deterministic extraction of `R` in Case 2(b) `(B ⊕ (1 ⊖ A)) ⊖ R`. -/
noncomputable def case2bR (M : PatternPerm) : PatternPerm := skewR M

/-- Recovery of `A` from `(A ⊕ 1) ⊖ B`. -/
theorem case1A_recover (A B : PatternPerm) :
    case1A (A.appendTop.skewSum B) = A := by
  dsimp only [case1A]
  rw [skewL_skewSum (isSkewIrreducible_appendTop A), ← PatternPerm.directSum_perm1_eq_appendTop,
    sumLastFst_directSum PatternPerm.isSumIrreducible_perm1]

/-- Recovery of `B` from `(A ⊕ 1) ⊖ B`. -/
theorem case1B_recover (A B : PatternPerm) :
    case1B (A.appendTop.skewSum B) = B := by
  dsimp only [case1B]
  exact skewR_skewSum (isSkewIrreducible_appendTop A)

/-- Recovery of `R` from `1 ⊖ R`. -/
theorem case2aR_recover (R : PatternPerm) :
    case2aR (PatternPerm.perm1.skewSum R) = R := by
  dsimp only [case2aR]
  exact skewR_skewSum PatternPerm.isSkewIrreducible_perm1

/-- Recovery of `A` from `(B ⊕ (1 ⊖ A)) ⊖ R`. -/
theorem case2bA_recover (B A R : PatternPerm) :
    case2bA ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R) = A := by
  dsimp only [case2bA]
  rw [skewL_skewSum (isSkewIrreducible_directSum_perm1_skewSum B A),
    sumLastSnd_directSum (isSumIrreducible_perm1_skewSum A),
    skewR_skewSum PatternPerm.isSkewIrreducible_perm1]

/-- Recovery of `B` from `(B ⊕ (1 ⊖ A)) ⊖ R`. -/
theorem case2bB_recover (B A R : PatternPerm) :
    case2bB ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R) = B := by
  dsimp only [case2bB]
  rw [skewL_skewSum (isSkewIrreducible_directSum_perm1_skewSum B A),
    sumLastFst_directSum (isSumIrreducible_perm1_skewSum A)]

/-- Recovery of `R` from `(B ⊕ (1 ⊖ A)) ⊖ R`. -/
theorem case2bR_recover (B A R : PatternPerm) :
    case2bR ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R) = R := by
  dsimp only [case2bR]
  exact skewR_skewSum (isSkewIrreducible_directSum_perm1_skewSum B A)

private lemma val_maxPos_case2a (R : PatternPerm) :
    (maxPos (PatternPerm.perm1.skewSum R)).val = 0 := by
  rw [val_maxPos_skewSum, val_maxPos_perm1]

private lemma val_maxPos_case2b (B A R : PatternPerm) :
    (maxPos ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R)).val = B.size := by
  rw [val_maxPos_skewSum, val_maxPos_directSum, val_maxPos_skewSum, val_maxPos_perm1, add_zero]

/-- Case 1 structural decomposition of a sum-irreducible component `M`. -/
theorem case1_irreducible_split {j l i : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) {M : PatternPerm} (hsep : M.IsSeparablePerm)
    (hirr : M.IsSumIrreducible) (htop : AvoidsPOP M.perm (flatTopPOP j))
    (hbot : AvoidsPOP M.perm (flatBotPOP l)) (hright : rightOfMax M = i)
    (hleft : secondMaxLeft M) :
    let A := case1A M
    let B := case1B M
    M = A.appendTop.skewSum B ∧ B.size = i ∧ 1 ≤ A.size ∧ A.size ≤ l - 3 ∧
      A.IsSeparablePerm ∧ AvoidsPOP A.perm (flatTopPOP (j - i)) ∧
      B.IsSeparablePerm ∧ AvoidsPOP B.perm (flatBotPOP (l - A.size - 1)) := by
  classical
  have hMsz : 2 ≤ M.size := by
    have : M.size - 1 - (maxPos M).val = i := hright
    omega
  have hMskew : M.IsSkewReducible :=
    (PatternPerm.isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hsep hMsz).mp hirr
  let q := PatternPerm.skewFirstSplitEquiv ⟨M, hMskew⟩
  let L := q.1.1
  let R := q.1.2
  have hLR : L.skewSum R = M := PatternPerm.skewSum_skewFirstSplitEquiv ⟨M, hMskew⟩
  have hLskew : L.IsSkewIrreducible := q.2
  have hL_eq : skewL M = L := by dsimp only [skewL]; rw [dite_eq_left hMskew]
  have hR_eq : skewR M = R := by dsimp only [skewR]; rw [dite_eq_left hMskew]
  have hLRsep : L.IsSeparablePerm ∧ R.IsSeparablePerm :=
    (PatternPerm.isSeparablePerm_skewSum_iff L R).mp (hLR ▸ hsep)
  have hL_not_one : L.size ≠ 1 := by
    intro h1
    have hL1 : L = PatternPerm.perm1 := PatternPerm.eq_perm1_of_size_eq_one h1
    have hsec : secondMaxRight M := by rw [← hLR, hL1]; exact secondMaxRight_perm1_skewSum R
    exact not_secondMaxLeft_of_secondMaxRight hsec hleft
  have hLsz : 2 ≤ L.size := by have := L.size_pos; omega
  have hLsum : L.IsSumReducible :=
    ((PatternPerm.isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm
      hLRsep.1).mp hLskew).resolve_left (fun h ↦ hL_not_one (by simp [h]))
  let p := PatternPerm.sumLastSplitEquiv ⟨L, hLsum⟩
  let A := p.1.1
  let T := p.1.2
  have hAT : A.directSum T = L := PatternPerm.directSum_sumLastSplitEquiv ⟨L, hLsum⟩
  have hTirr : T.IsSumIrreducible := p.2
  have hATsep : A.IsSeparablePerm ∧ T.IsSeparablePerm :=
    (PatternPerm.isSeparablePerm_directSum_iff A T).mp (hAT ▸ hLRsep.1)
  have hLbot : L.size + 2 ≤ l :=
    ((avoidsPOP_perm_skewSum_flatBotPOP_iff L R (by omega)).mp (hLR ▸ hbot)).1
  have hT1 : T.size = 1 := by
    by_contra hTne
    have hT2 : 2 ≤ T.size := by have := T.size_pos; omega
    have hTskew : T.IsSkewReducible :=
      (PatternPerm.isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hATsep.2 hT2).mp hTirr
    let qt := PatternPerm.skewFirstSplitEquiv ⟨T, hTskew⟩
    have hqt : qt.1.1.skewSum qt.1.2 = T := PatternPerm.skewSum_skewFirstSplitEquiv ⟨T, hTskew⟩
    have hAsz := A.size_pos
    have hU := qt.1.1.size_pos
    have hV := qt.1.2.size_pos
    have hLsumsz : A.size + (qt.1.1.size + qt.1.2.size) = L.size := by
      rw [← PatternPerm.size_skewSum, hqt, ← PatternPerm.size_directSum, hAT]
    have hU1 : qt.1.1 = PatternPerm.perm1 := PatternPerm.eq_perm1_of_size_eq_one (by omega)
    have hsecT : secondMaxRight T := by rw [← hqt, hU1]; exact secondMaxRight_perm1_skewSum _
    have hsecL : secondMaxRight L := hAT ▸ (secondMaxRight_directSum_iff A T hT2).mpr hsecT
    have hsecM : secondMaxRight M := hLR ▸ (secondMaxRight_skewSum_iff L R hLsz).mpr hsecL
    exact not_secondMaxLeft_of_secondMaxRight hsecM hleft
  have hTperm1 : T = PatternPerm.perm1 := PatternPerm.eq_perm1_of_size_eq_one hT1
  have hLapp : A.appendTop = L := by
    rw [← PatternPerm.directSum_perm1_eq_appendTop, ← hTperm1, hAT]
  have hcA : case1A M = A := by dsimp only [case1A, sumLastFst]; rw [hL_eq, dite_eq_left hLsum]
  have hcB : case1B M = R := by dsimp only [case1B]; exact hR_eq
  have hMeq : A.appendTop.skewSum R = M := by rw [hLapp, hLR]
  have hRsz : R.size = i := by
    have hr := hright
    rw [← hMeq, rightOfMax_skewSum, rightOfMax_appendTop, zero_add] at hr
    exact hr
  have hAl : A.size ≤ l - 3 := by
    have : A.size + 1 = L.size := by rw [← hLapp, PatternPerm.size_appendTop]
    omega
  have hMtop := (avoidsPOP_perm_skewSum_flatTopPOP_iff A.appendTop R (by omega)).mp
    (hMeq ▸ htop)
  have hAtop : AvoidsPOP A.perm (flatTopPOP (j - i)) := by
    have h1 := hMtop.2.1
    rw [hRsz, ← PatternPerm.directSum_perm1_eq_appendTop,
      avoidsPOP_perm_directSum_flatTopPOP_iff A PatternPerm.perm1 (by omega)] at h1
    exact h1.1
  have hMbot := (avoidsPOP_perm_skewSum_flatBotPOP_iff A.appendTop R (by omega)).mp
    (hMeq ▸ hbot)
  have hRbot : AvoidsPOP R.perm (flatBotPOP (l - A.size - 1)) := by
    have h1 := hMbot.2.2
    rw [PatternPerm.size_appendTop] at h1
    rwa [show l - (A.size + 1) = l - A.size - 1 by omega] at h1
  rw [hcA, hcB]
  exact ⟨hMeq.symm, hRsz, A.size_pos, hAl, hATsep.1, hAtop, hLRsep.2, hRbot⟩

/-- Case 1 reconstruction validity for `(A ⊕ 1) ⊖ B`. -/
theorem case1_irreducible_construct {j l i a : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l)
    (hij : i ≤ j - 2) (ha1 : 1 ≤ a) (hal : a ≤ l - 3)
    {A B : PatternPerm} (hAsz : A.size = a) (hBsz : B.size = i)
    (hAsep : A.IsSeparablePerm) (hAtop : AvoidsPOP A.perm (flatTopPOP (j - i)))
    (hBsep : B.IsSeparablePerm) (hBbot : AvoidsPOP B.perm (flatBotPOP (l - a - 1))) :
    let M := A.appendTop.skewSum B
    M.IsSeparablePerm ∧ AvoidsPOP M.perm (flatTopPOP j) ∧
      AvoidsPOP M.perm (flatBotPOP l) ∧ rightOfMax M = i ∧ secondMaxLeft M ∧
      M.IsSumIrreducible := by
  have hsep : (A.appendTop.skewSum B).IsSeparablePerm := by
    rw [PatternPerm.isSeparablePerm_skewSum_iff, ← PatternPerm.directSum_perm1_eq_appendTop,
      PatternPerm.isSeparablePerm_directSum_iff]
    exact ⟨⟨hAsep, by decide⟩, hBsep⟩
  have htop : AvoidsPOP (A.appendTop.skewSum B).perm (flatTopPOP j) := by
    rw [avoidsPOP_perm_skewSum_flatTopPOP_iff _ _ (by omega)]
    refine ⟨by omega, ?_, avoidsPOP_of_lt _ _ (by omega)⟩
    rw [hBsz, ← PatternPerm.directSum_perm1_eq_appendTop,
      avoidsPOP_perm_directSum_flatTopPOP_iff _ _ (by omega)]
    exact ⟨hAtop, avoidsPOP_of_lt _ _ (by simp [PatternPerm.size_perm1]; omega)⟩
  have hbot : AvoidsPOP (A.appendTop.skewSum B).perm (flatBotPOP l) := by
    rw [avoidsPOP_perm_skewSum_flatBotPOP_iff _ _ (by omega)]
    refine ⟨by rw [PatternPerm.size_appendTop, hAsz]; omega,
      avoidsPOP_of_lt _ _ (by simp [PatternPerm.size_appendTop, hAsz]; omega), ?_⟩
    rw [PatternPerm.size_appendTop, hAsz, show l - (a + 1) = l - a - 1 by omega]
    exact hBbot
  have hright : rightOfMax (A.appendTop.skewSum B) = i := by
    rw [rightOfMax_skewSum, rightOfMax_appendTop, zero_add, hBsz]
  have hleft : secondMaxLeft (A.appendTop.skewSum B) := by
    have h2 : 2 ≤ A.appendTop.size := by simp [PatternPerm.size_appendTop]; omega
    exact (secondMaxLeft_skewSum_iff A.appendTop B h2).mpr (secondMaxLeft_appendTop A)
  exact ⟨hsep, htop, hbot, hright, hleft, isSumIrreducible_skewSum _ _⟩

/-- Case 2 structural decomposition of a sum-irreducible component `M`. -/
theorem case2_irreducible_split {j l i : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) {M : PatternPerm} (hsep : M.IsSeparablePerm)
    (hirr : M.IsSumIrreducible) (htop : AvoidsPOP M.perm (flatTopPOP j))
    (hbot : AvoidsPOP M.perm (flatBotPOP l)) (hright : rightOfMax M = i)
    (hsec : secondMaxRight M) :
    ((maxPos M).val = 0 ∧
      let R := case2aR M
      M = PatternPerm.perm1.skewSum R ∧ R.size = i ∧ R.IsSeparablePerm ∧
        AvoidsPOP R.perm (flatBotPOP (l - 1))) ∨
    (0 < (maxPos M).val ∧
      let A := case2bA M
      let B := case2bB M
      let R := case2bR M
      M = (B.directSum (PatternPerm.perm1.skewSum A)).skewSum R ∧
        1 ≤ A.size ∧ A.size ≤ min (i - 1) (l - 4) ∧
        1 ≤ B.size ∧ B.size ≤ l - A.size - 3 ∧
        R.size = i - A.size ∧
        A.IsSeparablePerm ∧
        B.IsSeparablePerm ∧ AvoidsPOP B.perm (flatTopPOP (j - (i - A.size))) ∧
        R.IsSeparablePerm ∧ AvoidsPOP R.perm (flatBotPOP (l - B.size - A.size - 1))) := by
  classical
  have hMsz : 2 ≤ M.size := hsec.1
  have hMskew : M.IsSkewReducible :=
    (PatternPerm.isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hsep hMsz).mp hirr
  let q := PatternPerm.skewFirstSplitEquiv ⟨M, hMskew⟩
  let L := q.1.1
  let R := q.1.2
  have hLR : L.skewSum R = M := PatternPerm.skewSum_skewFirstSplitEquiv ⟨M, hMskew⟩
  have hLskew : L.IsSkewIrreducible := q.2
  have hL_eq : skewL M = L := by dsimp only [skewL]; rw [dite_eq_left hMskew]
  have hR_eq : skewR M = R := by dsimp only [skewR]; rw [dite_eq_left hMskew]
  have hLRsep : L.IsSeparablePerm ∧ R.IsSeparablePerm :=
    (PatternPerm.isSeparablePerm_skewSum_iff L R).mp (hLR ▸ hsep)
  by_cases hL1 : L.size = 1
  · left
    have hLperm1 : L = PatternPerm.perm1 := PatternPerm.eq_perm1_of_size_eq_one hL1
    have hMeq : PatternPerm.perm1.skewSum R = M := hLperm1 ▸ hLR
    have hmax0 : (maxPos M).val = 0 := by rw [← hMeq]; exact val_maxPos_case2a R
    have hRsz : R.size = i := by
      have hr := hright
      rw [← hMeq, rightOfMax_skewSum, rightOfMax_perm1, zero_add] at hr
      exact hr
    have hRbot : AvoidsPOP R.perm (flatBotPOP (l - 1)) := by
      have hb := ((avoidsPOP_perm_skewSum_flatBotPOP_iff PatternPerm.perm1 R
        (by omega)).mp (hMeq ▸ hbot)).2.2
      simpa only [PatternPerm.size_perm1] using hb
    have hcR : case2aR M = R := by dsimp only [case2aR]; exact hR_eq
    rw [hcR]
    exact ⟨hmax0, hMeq.symm, hRsz, hLRsep.2, hRbot⟩
  · right
    have hLsz : 2 ≤ L.size := by have := L.size_pos; omega
    have hLsum : L.IsSumReducible :=
      ((PatternPerm.isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm
        hLRsep.1).mp hLskew).resolve_left (fun h ↦ hL1 (by simp [h]))
    let p := PatternPerm.sumLastSplitEquiv ⟨L, hLsum⟩
    let B := p.1.1
    let T := p.1.2
    have hBT : B.directSum T = L := PatternPerm.directSum_sumLastSplitEquiv ⟨L, hLsum⟩
    have hTirr : T.IsSumIrreducible := p.2
    have hBTsep : B.IsSeparablePerm ∧ T.IsSeparablePerm :=
      (PatternPerm.isSeparablePerm_directSum_iff B T).mp (hBT ▸ hLRsep.1)
    have hT_not_one : T.size ≠ 1 := by
      intro hT1
      have hTperm1 : T = PatternPerm.perm1 := PatternPerm.eq_perm1_of_size_eq_one hT1
      have hLapp : B.appendTop = L := by
        rw [← PatternPerm.directSum_perm1_eq_appendTop, ← hTperm1, hBT]
      have hsecL : secondMaxLeft L := hLapp ▸ secondMaxLeft_appendTop B
      have hsecM : secondMaxLeft M := hLR ▸ (secondMaxLeft_skewSum_iff L R hLsz).mpr hsecL
      exact not_secondMaxLeft_of_secondMaxRight hsec hsecM
    have hT2 : 2 ≤ T.size := by have := T.size_pos; omega
    have hTskew : T.IsSkewReducible :=
      (PatternPerm.isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hBTsep.2 hT2).mp hTirr
    let qt := PatternPerm.skewFirstSplitEquiv ⟨T, hTskew⟩
    let Top := qt.1.1
    let A := qt.1.2
    have hTopA : Top.skewSum A = T := PatternPerm.skewSum_skewFirstSplitEquiv ⟨T, hTskew⟩
    have hTopAsep : Top.IsSeparablePerm ∧ A.IsSeparablePerm :=
      (PatternPerm.isSeparablePerm_skewSum_iff Top A).mp (hTopA ▸ hBTsep.2)
    have hLbot : L.size + 2 ≤ l :=
      ((avoidsPOP_perm_skewSum_flatBotPOP_iff L R (by omega)).mp (hLR ▸ hbot)).1
    have hLsumsz : B.size + (Top.size + A.size) = L.size := by
      rw [← PatternPerm.size_skewSum, hTopA, ← PatternPerm.size_directSum, hBT]
    have hB1 := B.size_pos
    have hTop1 := Top.size_pos
    have hA1 := A.size_pos
    have hTop_eq1 : Top.size = 1 := by omega
    have hTopperm1 : Top = PatternPerm.perm1 := PatternPerm.eq_perm1_of_size_eq_one hTop_eq1
    have hTperm : PatternPerm.perm1.skewSum A = T := hTopperm1 ▸ hTopA
    have hMeq : (B.directSum (PatternPerm.perm1.skewSum A)).skewSum R = M := by
      rw [hTperm, hBT, hLR]
    have hcB : case2bB M = B := by dsimp only [case2bB, sumLastFst]; rw [hL_eq, dite_eq_left hLsum]
    have hcT : sumLastSnd (skewL M) = T := by
      dsimp only [sumLastSnd]; rw [hL_eq, dite_eq_left hLsum]
    have hcA : case2bA M = A := by
      dsimp only [case2bA]; rw [hcT]
      dsimp only [skewR]; rw [dite_eq_left hTskew]
    have hcR : case2bR M = R := by dsimp only [case2bR]; exact hR_eq
    have hmaxpos : 0 < (maxPos M).val := by
      rw [← hMeq, val_maxPos_case2b]; exact hB1
    have hRsz_eq : A.size + R.size = i := by
      have hr := hright
      rw [← hMeq, rightOfMax_skewSum, rightOfMax_directSum, rightOfMax_skewSum,
        rightOfMax_perm1, zero_add] at hr
      exact hr
    have hR1 := R.size_pos
    have hLsum1 : B.size + (1 + A.size) = L.size := hTop_eq1 ▸ hLsumsz
    have hAl : A.size ≤ min (i - 1) (l - 4) := by omega
    have hBm : B.size ≤ l - A.size - 3 := by omega
    have hRsz : R.size = i - A.size := by omega
    have hMtop := (avoidsPOP_perm_skewSum_flatTopPOP_iff _ R (by omega)).mp (hMeq ▸ htop)
    have hBtop : AvoidsPOP B.perm (flatTopPOP (j - (i - A.size))) := by
      have h1 := (avoidsPOP_perm_directSum_flatTopPOP_iff B (PatternPerm.perm1.skewSum A)
        (by omega)).mp (hRsz ▸ hMtop.2.1)
      exact h1.1
    have hMbot := (avoidsPOP_perm_skewSum_flatBotPOP_iff _ R (by omega)).mp (hMeq ▸ hbot)
    have hRbot : AvoidsPOP R.perm (flatBotPOP (l - B.size - A.size - 1)) := by
      have h1 := hMbot.2.2
      rw [PatternPerm.size_directSum, PatternPerm.size_skewSum, PatternPerm.size_perm1] at h1
      rwa [show l - (B.size + (1 + A.size)) = l - B.size - A.size - 1 by omega] at h1
    rw [hcA, hcB, hcR]
    exact ⟨hmaxpos, hMeq.symm, hA1, hAl, hB1, hBm, hRsz, hTopAsep.2, hBTsep.1, hBtop, hLRsep.2,
      hRbot⟩

/-- Case 2(a) reconstruction validity for `1 ⊖ R`. -/
theorem case2a_construct {j l i : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l)
    (hij : i ≤ j - 2) {R : PatternPerm} (hRsz : R.size = i) (hRsep : R.IsSeparablePerm)
    (hRbot : AvoidsPOP R.perm (flatBotPOP (l - 1))) :
    let M := PatternPerm.perm1.skewSum R
    M.IsSeparablePerm ∧ AvoidsPOP M.perm (flatTopPOP j) ∧
      AvoidsPOP M.perm (flatBotPOP l) ∧ rightOfMax M = i ∧ secondMaxRight M ∧
      M.IsSumIrreducible ∧ (maxPos M).val = 0 := by
  have hsep : (PatternPerm.perm1.skewSum R).IsSeparablePerm :=
    (PatternPerm.isSeparablePerm_skewSum_iff _ _).mpr ⟨by decide, hRsep⟩
  have htop : AvoidsPOP (PatternPerm.perm1.skewSum R).perm (flatTopPOP j) := by
    rw [avoidsPOP_perm_skewSum_flatTopPOP_iff _ _ (by omega)]
    refine ⟨by omega, ?_, avoidsPOP_of_lt _ _ (by omega)⟩
    rw [hRsz]
    exact avoidsPOP_of_lt _ _ (by simp [PatternPerm.size_perm1]; omega)
  have hbot : AvoidsPOP (PatternPerm.perm1.skewSum R).perm (flatBotPOP l) := by
    rw [avoidsPOP_perm_skewSum_flatBotPOP_iff _ _ (by omega)]
    refine ⟨by simp [PatternPerm.size_perm1]; omega,
      avoidsPOP_of_lt _ _ (by simp [PatternPerm.size_perm1]; omega), ?_⟩
    simpa only [PatternPerm.size_perm1] using hRbot
  have hright : rightOfMax (PatternPerm.perm1.skewSum R) = i := by
    rw [rightOfMax_skewSum, rightOfMax_perm1, zero_add, hRsz]
  exact ⟨hsep, htop, hbot, hright, secondMaxRight_perm1_skewSum R,
    isSumIrreducible_perm1_skewSum R, val_maxPos_case2a R⟩

/-- Case 2(b) reconstruction validity for `(B ⊕ (1 ⊖ A)) ⊖ R`. -/
theorem case2b_construct {j l i h m : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hi1 : 1 ≤ i)
    (hij : i ≤ j - 2) (hh1 : 1 ≤ h) (hh_min : h ≤ min (i - 1) (l - 4)) (hm1 : 1 ≤ m)
    (hml : m ≤ l - h - 3) {A B R : PatternPerm} (hAsz : A.size = h) (hBsz : B.size = m)
    (hRsz : R.size = i - h) (hAsep : A.IsSeparablePerm) (hBsep : B.IsSeparablePerm)
    (hBtop : AvoidsPOP B.perm (flatTopPOP (j - (i - h)))) (hRsep : R.IsSeparablePerm)
    (hRbot : AvoidsPOP R.perm (flatBotPOP (l - m - h - 1))) :
    let M := (B.directSum (PatternPerm.perm1.skewSum A)).skewSum R
    M.IsSeparablePerm ∧ AvoidsPOP M.perm (flatTopPOP j) ∧
      AvoidsPOP M.perm (flatBotPOP l) ∧ rightOfMax M = i ∧ secondMaxRight M ∧
      M.IsSumIrreducible ∧ 0 < (maxPos M).val := by
  have hsep : ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R).IsSeparablePerm := by
    rw [PatternPerm.isSeparablePerm_skewSum_iff, PatternPerm.isSeparablePerm_directSum_iff,
      PatternPerm.isSeparablePerm_skewSum_iff]
    exact ⟨⟨hBsep, ⟨by decide, hAsep⟩⟩, hRsep⟩
  have htop : AvoidsPOP ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R).perm
      (flatTopPOP j) := by
    rw [avoidsPOP_perm_skewSum_flatTopPOP_iff _ _ (by omega)]
    refine ⟨by omega, ?_, avoidsPOP_of_lt _ _ (by omega)⟩
    rw [hRsz, avoidsPOP_perm_directSum_flatTopPOP_iff _ _ (by omega)]
    refine ⟨hBtop, ?_⟩
    rw [avoidsPOP_perm_skewSum_flatTopPOP_iff _ _ (by omega)]
    exact ⟨by omega, avoidsPOP_of_lt _ _ (by simp [PatternPerm.size_perm1]; omega),
      avoidsPOP_of_lt _ _ (by omega)⟩
  have hbot : AvoidsPOP ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R).perm
      (flatBotPOP l) := by
    rw [avoidsPOP_perm_skewSum_flatBotPOP_iff _ _ (by omega)]
    refine ⟨by simp [PatternPerm.size_directSum, PatternPerm.size_skewSum, PatternPerm.size_perm1,
      hBsz, hAsz]; omega,
      avoidsPOP_of_lt _ _ (by
        simp [PatternPerm.size_directSum, PatternPerm.size_skewSum, PatternPerm.size_perm1,
          hBsz, hAsz]; omega), ?_⟩
    rw [PatternPerm.size_directSum, PatternPerm.size_skewSum, PatternPerm.size_perm1,
      hBsz, hAsz, show l - (m + (1 + h)) = l - m - h - 1 by omega]
    exact hRbot
  have hright : rightOfMax ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R) = i := by
    rw [rightOfMax_skewSum, rightOfMax_directSum, rightOfMax_skewSum, rightOfMax_perm1,
      zero_add, hAsz, hRsz]
    omega
  have hsec : secondMaxRight ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R) := by
    have hL2 : 2 ≤ (B.directSum (PatternPerm.perm1.skewSum A)).size := by
      simp only [PatternPerm.size_directSum, PatternPerm.size_skewSum, PatternPerm.size_perm1,
        hBsz, hAsz]; omega
    have hT2 : 2 ≤ (PatternPerm.perm1.skewSum A).size := by
      simp only [PatternPerm.size_skewSum, PatternPerm.size_perm1, hAsz]; omega
    rw [secondMaxRight_skewSum_iff _ _ hL2, secondMaxRight_directSum_iff _ _ hT2]
    exact secondMaxRight_perm1_skewSum A
  have hmaxpos : 0 < (maxPos ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R)).val := by
    rw [val_maxPos_case2b, hBsz]; exact hm1
  exact ⟨hsep, htop, hbot, hright, hsec, isSumIrreducible_skewSum _ _, hmaxpos⟩

/-- Splitting `SepFlatPred` and `rightOfMax` across a direct sum `D ⊕ M`. -/
theorem reducible_split_iff {j l i : ℕ} (hj2 : 2 ≤ j) (hl2 : 2 ≤ l) (D M : PatternPerm) :
    ((D.directSum M).IsSeparablePerm ∧ AvoidsPOP (D.directSum M).perm (flatTopPOP j) ∧
      AvoidsPOP (D.directSum M).perm (flatBotPOP l) ∧ rightOfMax (D.directSum M) = i) ↔
    ((D.IsSeparablePerm ∧ AvoidsPOP D.perm (flatTopPOP j) ∧ AvoidsPOP D.perm (flatBotPOP l)) ∧
      (M.IsSeparablePerm ∧ AvoidsPOP M.perm (flatTopPOP j) ∧ AvoidsPOP M.perm (flatBotPOP l) ∧
        rightOfMax M = i)) := by
  rw [PatternPerm.isSeparablePerm_directSum_iff, avoidsPOP_perm_directSum_flatTopPOP_iff _ _ hj2,
    avoidsPOP_perm_directSum_flatBotPOP_iff _ _ hl2, rightOfMax_directSum]
  tauto

end StankovaSplits

end Papers.arxiv_2603_03474
