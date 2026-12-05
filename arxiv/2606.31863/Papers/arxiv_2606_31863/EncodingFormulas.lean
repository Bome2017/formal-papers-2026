module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Chen, Tenyo Takahashi, "Most
   Properties are Undecidable for Transitive Tense Logics", arXiv:2606.31863,
   https://arxiv.org/abs/2606.31863, DOI: https://doi.org/10.4204/EPTCS.447.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31863.GeneralFrame

import Mathlib.Data.Nat.Find

/-!
# Point- and Region-Defining Tense Formulas for Chagrov's General Frame

This module defines the variable-free point- and chain-defining formulas
$\phi_{c_n}, \phi_{a_n}, \phi_{b_n}, \phi_A, \phi_B$, the shift/register formulas
$\psi_A, \psi_A^+, \psi_B, \psi_B^+$, and the configuration-encoding schema $\sigma(t, \pi, \kappa)$
(`main.tex`, Section 3), proves their variable-support and substitution properties, and proves
all ten parts of Lemma `lem:FMsnm-ch` characterizing their satisfaction in `chagrovFrame M c₀`.

## Main declarations

- `phiC0`, `phiC`, `phiA0`, `phiAReg`, `phiA`, `phiB0`, `phiBReg`, `phiB`:
  variable-free formulas isolating $c_n$, $a_n$, $b_n$, $\{a_i\}$, and $\{b_i\}$.
- `psiA`, `psiAPlus`, `psiB`, `psiBPlus`, `sigma`:
  step-simulation and configuration formulas (`main.tex`, Section 3).
- `lem_FMsnm_ch_1` through `lem_FMsnm_ch_10`: Lemma `lem:FMsnm-ch` (Section 3).
-/

public section

namespace Papers.arxiv_2606_31863

open MultiModal Minsky

section FormulaDefinitions

/-- Base spine formula $\phi_{c_0} \coloneqq \Box \bot \land \blacksquare \blacklozenge \top$. -/
def phiC0 : Formula (Fin 2) ℕ :=
  (Formula.futBox .bot).and (Formula.pastBox (Formula.pastDia .top))

lemma phiC0_def :
    phiC0 = (Formula.futBox .bot).and (Formula.pastBox (Formula.pastDia .top)) := by
  unfold phiC0; rfl

/-- Spine point-defining formulas $\phi_{c_n}$ (`main.tex`, Section 3). -/
def phiC : ℕ → Formula (Fin 2) ℕ
  | 0 => phiC0
  | k + 1 => (Formula.diaIter (k + 1) phiC0).and (Formula.diaIter (k + 2) phiC0).neg

lemma phiC_zero : phiC 0 = phiC0 := by rw [phiC]

lemma phiC_succ (k : ℕ) :
    phiC (k + 1) = (Formula.diaIter (k + 1) phiC0).and (Formula.diaIter (k + 2) phiC0).neg := by
  rw [phiC]

/-- Base first-register formula $\phi_{a_0} \coloneqq \Box \bot \land \blacklozenge(\blacksquare
\bot \land \Box \blacklozenge^2 \top)$. -/
def phiA0 : Formula (Fin 2) ℕ :=
  (Formula.futBox .bot).and
    (Formula.pastDia ((Formula.pastBox .bot).and (Formula.futBox (Formula.pastDiaIter 2 .top))))

lemma phiA0_def :
    phiA0 = (Formula.futBox .bot).and
      (Formula.pastDia ((Formula.pastBox .bot).and
        (Formula.futBox (Formula.pastDiaIter 2 .top)))) := by
  unfold phiA0; rfl

/-- First-register chain formula $\phi_A \coloneqq (\phi_{a_0} \lor \Diamond \phi_{a_0}) \land
\Box \neg \phi_{c_0} \land \blacklozenge \top$. -/
def phiAReg : Formula (Fin 2) ℕ :=
  (phiA0.or phiA0.futDia).and ((Formula.futBox phiC0.neg).and (Formula.pastDia .top))

lemma phiAReg_def :
    phiAReg =
      (phiA0.or phiA0.futDia).and ((Formula.futBox phiC0.neg).and (Formula.pastDia .top)) := by
  unfold phiAReg; rfl

/-- First-register point-defining formulas $\phi_{a_n}$ (`main.tex`, Section 3). -/
def phiA : ℕ → Formula (Fin 2) ℕ
  | 0 => phiA0
  | k + 1 => phiAReg.and ((Formula.diaIter (k + 1) phiA0).and (Formula.diaIter (k + 2) phiA0).neg)

lemma phiA_zero : phiA 0 = phiA0 := by rw [phiA]

lemma phiA_succ (k : ℕ) :
    phiA (k + 1) =
      phiAReg.and ((Formula.diaIter (k + 1) phiA0).and (Formula.diaIter (k + 2) phiA0).neg) := by
  rw [phiA]

/-- Base second-register formula $\phi_{b_0} \coloneqq \Box \bot \land \blacklozenge \blacklozenge
\top \land \blacklozenge \Diamond \blacksquare^2 \bot$. -/
def phiB0 : Formula (Fin 2) ℕ :=
  (Formula.futBox .bot).and
    ((Formula.pastDia (Formula.pastDia .top)).and
      (Formula.pastDia (Formula.futDia (Formula.pastBoxIter 2 .bot))))

lemma phiB0_def :
    phiB0 = (Formula.futBox .bot).and
      ((Formula.pastDia (Formula.pastDia .top)).and
        (Formula.pastDia (Formula.futDia (Formula.pastBoxIter 2 .bot)))) := by
  unfold phiB0; rfl

/-- Second-register chain formula $\phi_B \coloneqq (\phi_{b_0} \lor \Diamond \phi_{b_0}) \land
\Box \neg \phi_{c_0} \land \blacklozenge \top$. -/
def phiBReg : Formula (Fin 2) ℕ :=
  (phiB0.or phiB0.futDia).and ((Formula.futBox phiC0.neg).and (Formula.pastDia .top))

lemma phiBReg_def :
    phiBReg =
      (phiB0.or phiB0.futDia).and ((Formula.futBox phiC0.neg).and (Formula.pastDia .top)) := by
  unfold phiBReg; rfl

/-- Second-register point-defining formulas $\phi_{b_n}$ (`main.tex`, Section 3). -/
def phiB : ℕ → Formula (Fin 2) ℕ
  | 0 => phiB0
  | k + 1 => phiBReg.and ((Formula.diaIter (k + 1) phiB0).and (Formula.diaIter (k + 2) phiB0).neg)

lemma phiB_zero : phiB 0 = phiB0 := by rw [phiB]

lemma phiB_succ (k : ℕ) :
    phiB (k + 1) =
      phiBReg.and ((Formula.diaIter (k + 1) phiB0).and (Formula.diaIter (k + 2) phiB0).neg) := by
  rw [phiB]

/-- First-register current-position formula $\psi_A \coloneqq \phi_A \land p_A \land \neg
\Diamond p_A$. -/
def psiA (pA : ℕ) : Formula (Fin 2) ℕ :=
  phiAReg.and ((Formula.var pA).and (Formula.var pA).futDia.neg)

lemma psiA_def (pA : ℕ) :
    psiA pA = phiAReg.and ((Formula.var pA).and (Formula.var pA).futDia.neg) := by
  unfold psiA; rfl

/-- First-register shifted formula $\psi_A^+ \coloneqq \phi_A \land \Diamond p_A \land \neg
\Diamond \Diamond p_A$. -/
def psiAPlus (pA : ℕ) : Formula (Fin 2) ℕ :=
  phiAReg.and ((Formula.var pA).futDia.and (Formula.var pA).futDia.futDia.neg)

lemma psiAPlus_def (pA : ℕ) :
    psiAPlus pA =
      phiAReg.and ((Formula.var pA).futDia.and (Formula.var pA).futDia.futDia.neg) := by
  unfold psiAPlus; rfl

/-- Second-register current-position formula $\psi_B \coloneqq \phi_B \land p_B \land \neg
\Diamond p_B$. -/
def psiB (pB : ℕ) : Formula (Fin 2) ℕ :=
  phiBReg.and ((Formula.var pB).and (Formula.var pB).futDia.neg)

lemma psiB_def (pB : ℕ) :
    psiB pB = phiBReg.and ((Formula.var pB).and (Formula.var pB).futDia.neg) := by
  unfold psiB; rfl

/-- Second-register shifted formula $\psi_B^+ \coloneqq \phi_B \land \Diamond p_B \land \neg
\Diamond \Diamond p_B$. -/
def psiBPlus (pB : ℕ) : Formula (Fin 2) ℕ :=
  phiBReg.and ((Formula.var pB).futDia.and (Formula.var pB).futDia.futDia.neg)

lemma psiBPlus_def (pB : ℕ) :
    psiBPlus pB =
      phiBReg.and ((Formula.var pB).futDia.and (Formula.var pB).futDia.futDia.neg) := by
  unfold psiBPlus; rfl

/-- Configuration-defining formula schema $\sigma(t, \pi, \kappa)$ (`main.tex`, Section 3):
$\Diamond \phi_{c_t} \land \Box \neg \phi_{c_{t+1}} \land \Diamond \pi \land \Box \neg(\Diamond
\pi \land \Box \neg \phi_{c_0}) \land \Diamond \kappa \land \Box \neg(\Diamond \kappa \land
\Box \neg \phi_{c_0})$. -/
def sigma (t : ℕ) (π κ : Formula (Fin 2) ℕ) : Formula (Fin 2) ℕ :=
  ((phiC t).futDia).and <|
  ((Formula.futBox (phiC (t + 1)).neg).and <|
  (π.futDia.and <|
  ((Formula.futBox (π.futDia.and (Formula.futBox phiC0.neg)).neg).and <|
  (κ.futDia.and (Formula.futBox (κ.futDia.and (Formula.futBox phiC0.neg)).neg)))))

lemma sigma_def (t : ℕ) (π κ : Formula (Fin 2) ℕ) :
    sigma t π κ =
      ((phiC t).futDia).and
      ((Formula.futBox (phiC (t + 1)).neg).and
      (π.futDia.and
      ((Formula.futBox (π.futDia.and (Formula.futBox phiC0.neg)).neg).and
      (κ.futDia.and (Formula.futBox (κ.futDia.and (Formula.futBox phiC0.neg)).neg))))) := by
  unfold sigma; rfl

end FormulaDefinitions

section VariableSupportAndSubstitutions

private lemma varsOf_diaIter_eq {P : Type*} [DecidableEq P] :
    ∀ (n : ℕ) (φ : Formula (Fin 2) P), (Formula.diaIter n φ).varsOf = φ.varsOf
  | 0, _ => by simp
  | n + 1, φ => by simp [Formula.diaIter_succ, varsOf_diaIter_eq n φ]

@[simp] theorem varsOf_phiC0 : phiC0.varsOf = ∅ := by simp [phiC0_def]

@[simp] theorem varsOf_phiC (n : ℕ) : (phiC n).varsOf = ∅ := by
  cases n with
  | zero => simp [phiC_zero]
  | succ k => simp [phiC_succ, varsOf_diaIter_eq]

@[simp] theorem varsOf_phiA0 : phiA0.varsOf = ∅ := by
  simp [phiA0_def]

@[simp] theorem varsOf_phiAReg : phiAReg.varsOf = ∅ := by simp [phiAReg_def]

@[simp] theorem varsOf_phiA (n : ℕ) : (phiA n).varsOf = ∅ := by
  cases n with
  | zero => simp [phiA_zero]
  | succ k => simp [phiA_succ, varsOf_diaIter_eq]

@[simp] theorem varsOf_phiB0 : phiB0.varsOf = ∅ := by
  simp [phiB0_def]

@[simp] theorem varsOf_phiBReg : phiBReg.varsOf = ∅ := by simp [phiBReg_def]

@[simp] theorem varsOf_phiB (n : ℕ) : (phiB n).varsOf = ∅ := by
  cases n with
  | zero => simp [phiB_zero]
  | succ k => simp [phiB_succ, varsOf_diaIter_eq]

@[simp] theorem varsOf_psiA (pA : ℕ) : (psiA pA).varsOf = {pA} := by simp [psiA_def]

@[simp] theorem varsOf_psiAPlus (pA : ℕ) : (psiAPlus pA).varsOf = {pA} := by simp [psiAPlus_def]

@[simp] theorem varsOf_psiB (pB : ℕ) : (psiB pB).varsOf = {pB} := by simp [psiB_def]

@[simp] theorem varsOf_psiBPlus (pB : ℕ) : (psiBPlus pB).varsOf = {pB} := by simp [psiBPlus_def]

@[simp] theorem varsOf_sigma (t : ℕ) (π κ : Formula (Fin 2) ℕ) :
    (sigma t π κ).varsOf = π.varsOf ∪ κ.varsOf := by
  simp [sigma_def]

/-- Substitution fixes any formula with empty `varsOf`. -/
theorem subst_eq_self_of_varsOf_empty {I P : Type*} [DecidableEq P] {φ : Formula I P}
    (h : φ.varsOf = ∅) (σ : P → Formula I P) : φ.subst σ = φ := by
  induction φ with
  | bot => rfl
  | var p => simp at h
  | neg _ ih =>
    rw [Formula.varsOf_neg] at h
    simp [ih h]
  | and _ _ ih₁ ih₂ =>
    simp only [Formula.varsOf_and, Finset.union_eq_empty] at h
    simp [ih₁ h.1, ih₂ h.2]
  | box _ _ ih =>
    rw [Formula.varsOf_box] at h
    simp [ih h]

/-- Substitution leaves `φ` unchanged whenever `σ` fixes all variables occurring in `φ`. -/
theorem subst_eq_self_of_agree {I P : Type*} [DecidableEq P] {φ : Formula I P}
    {σ : P → Formula I P} (h : ∀ p ∈ φ.varsOf, σ p = .var p) : φ.subst σ = φ := by
  induction φ with
  | bot => rfl
  | var p =>
    rw [Formula.varsOf_var] at h
    exact h p (Finset.mem_singleton_self p)
  | neg _ ih =>
    rw [Formula.varsOf_neg] at h
    simp [ih h]
  | and _ _ ih₁ ih₂ =>
    rw [Formula.varsOf_and] at h
    simp [ih₁ fun p hp ↦ h p (Finset.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Finset.mem_union_right _ hp)]
  | box _ _ ih =>
    rw [Formula.varsOf_box] at h
    simp [ih h]

@[simp] theorem subst_phiC0 (σ : ℕ → Formula (Fin 2) ℕ) : phiC0.subst σ = phiC0 :=
  subst_eq_self_of_varsOf_empty varsOf_phiC0 σ

@[simp] theorem subst_phiC (n : ℕ) (σ : ℕ → Formula (Fin 2) ℕ) : (phiC n).subst σ = phiC n :=
  subst_eq_self_of_varsOf_empty (varsOf_phiC n) σ

@[simp] theorem subst_phiA0 (σ : ℕ → Formula (Fin 2) ℕ) : phiA0.subst σ = phiA0 :=
  subst_eq_self_of_varsOf_empty varsOf_phiA0 σ

@[simp] theorem subst_phiAReg (σ : ℕ → Formula (Fin 2) ℕ) : phiAReg.subst σ = phiAReg :=
  subst_eq_self_of_varsOf_empty varsOf_phiAReg σ

@[simp] theorem subst_phiA (n : ℕ) (σ : ℕ → Formula (Fin 2) ℕ) : (phiA n).subst σ = phiA n :=
  subst_eq_self_of_varsOf_empty (varsOf_phiA n) σ

@[simp] theorem subst_phiB0 (σ : ℕ → Formula (Fin 2) ℕ) : phiB0.subst σ = phiB0 :=
  subst_eq_self_of_varsOf_empty varsOf_phiB0 σ

@[simp] theorem subst_phiBReg (σ : ℕ → Formula (Fin 2) ℕ) : phiBReg.subst σ = phiBReg :=
  subst_eq_self_of_varsOf_empty varsOf_phiBReg σ

@[simp] theorem subst_phiB (n : ℕ) (σ : ℕ → Formula (Fin 2) ℕ) : (phiB n).subst σ = phiB n :=
  subst_eq_self_of_varsOf_empty (varsOf_phiB n) σ

@[simp] theorem subst_sigma (t : ℕ) (π κ : Formula (Fin 2) ℕ) (σ : ℕ → Formula (Fin 2) ℕ) :
    (sigma t π κ).subst σ = sigma t (π.subst σ) (κ.subst σ) := by
  simp [sigma_def]

/-- Syntactic identity for `psiA` under `σ pA = ◇^{k+1} φ_{a_0}` (`main.tex`, Section 3). -/
theorem subst_psiA_succ {pA : ℕ} {σ : ℕ → Formula (Fin 2) ℕ} (k : ℕ)
    (h : σ pA = Formula.diaIter (k + 1) phiA0) : (psiA pA).subst σ = phiA (k + 1) := by
  simp [psiA_def, phiA_succ, h, Formula.diaIter_succ]

/-- In $\mathbf{K}_t$, substituting `σ pA = φ_{a_0}` into `psiA` yields a formula provably
equivalent to `φ_{a_0}`. -/
theorem subst_psiA_zero_iff_mem_logicKt {pA : ℕ} {σ : ℕ → Formula (Fin 2) ℕ}
    (h : σ pA = phiA0) :
    ((psiA pA).subst σ).iff (phiA 0) ∈ (logicKt : Set (Formula (Fin 2) ℕ)) := by
  have hkt := isNormalLogic_logicKt (P := ℕ)
  rw [psiA_def]
  simp only [Formula.subst_and, subst_phiAReg, Formula.subst_var_apply, h, Formula.subst_neg,
    Formula.subst_futDia, phiA_zero]
  have h1 : (phiA0.imp phiAReg).imp ((phiA0.imp phiA0.futDia.neg).imp
      (phiA0.imp (phiAReg.and (phiA0.and phiA0.futDia.neg)))) ∈
      (logicKt : Set (Formula (Fin 2) ℕ)) :=
    hkt.taut _ fun _ ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_neg]
      exact fun ha hb hc ↦ ⟨ha hc, hc, hb hc⟩
  have ha0_reg : phiA0.imp phiAReg ∈ (logicKt : Set (Formula (Fin 2) ℕ)) := by
    have hc1 : (Formula.futBox (.bot : Formula (Fin 2) ℕ)).imp (Formula.futBox phiC0.neg) ∈
        (logicKt : Set (Formula (Fin 2) ℕ)) := by
      simp only [Formula.futBox_def]
      exact hkt.mem_box_mono 0 (hkt.taut _ fun _ ↦ by simp)
    have hc2 : (Formula.pastDia ((Formula.pastBox (.bot : Formula (Fin 2) ℕ)).and
        (Formula.futBox (Formula.pastDiaIter 2 .top)))).imp (Formula.pastDia .top) ∈
        (logicKt : Set (Formula (Fin 2) ℕ)) := by
      simp only [Formula.pastDia_def]
      exact hkt.mem_dia_mono 1 (hkt.taut _ fun _ ↦ by simp)
    have hleft : phiA0.imp (phiA0.or phiA0.futDia) ∈ (logicKt : Set (Formula (Fin 2) ℕ)) :=
      hkt.taut _ fun _ ↦ by simp only [Formula.propEval_imp, Formula.propEval_or]; exact Or.inl
    have hand1 : phiA0.imp (Formula.futBox phiC0.neg) ∈ (logicKt : Set (Formula (Fin 2) ℕ)) :=
      hkt.mem_imp_trans (hkt.taut _ fun _ ↦ by
        simp only [phiA0_def, Formula.propEval_imp, Formula.propEval_and]; exact And.left) hc1
    have hand2 : phiA0.imp (Formula.pastDia .top) ∈ (logicKt : Set (Formula (Fin 2) ℕ)) :=
      hkt.mem_imp_trans (hkt.taut _ fun _ ↦ by
        simp only [phiA0_def, Formula.propEval_imp, Formula.propEval_and]; exact And.right) hc2
    rw [phiAReg_def]
    exact hkt.mem_imp_and hleft (hkt.mem_imp_and hand1 hand2)
  have ha0_nd : phiA0.imp phiA0.futDia.neg ∈ (logicKt : Set (Formula (Fin 2) ℕ)) := by
    have hbox : (Formula.futBox (.bot : Formula (Fin 2) ℕ)).imp (Formula.futBox phiA0.neg) ∈
        (logicKt : Set (Formula (Fin 2) ℕ)) := by
      simp only [Formula.futBox_def]
      exact hkt.mem_box_mono 0 (hkt.taut _ fun _ ↦ by simp)
    have hd : (Formula.futBox phiA0.neg).imp phiA0.futDia.neg ∈
        (logicKt : Set (Formula (Fin 2) ℕ)) :=
      hkt.taut _ fun _ ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.futBox_def,
          Formula.futDia_def, Formula.propEval_dia, Formula.propEval_box]
        exact fun hx hy ↦ hy hx
    exact hkt.mem_imp_trans (hkt.taut _ fun _ ↦ by
      simp only [phiA0_def, Formula.propEval_imp, Formula.propEval_and]; exact And.left)
      (hkt.mem_imp_trans hbox hd)
  have hright : phiA0.imp (phiAReg.and (phiA0.and phiA0.futDia.neg)) ∈
      (logicKt : Set (Formula (Fin 2) ℕ)) :=
    hkt.mp ha0_nd (hkt.mp ha0_reg h1)
  exact hkt.mem_iff_intro
    (hkt.taut _ fun _ ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and]; exact fun x ↦ x.2.1)
    hright

/-- Syntactic identity for `psiAPlus` under `σ pA = ◇^k φ_{a_0}` (`main.tex`, Section 3). -/
theorem subst_psiAPlus {pA : ℕ} {σ : ℕ → Formula (Fin 2) ℕ} (k : ℕ)
    (h : σ pA = Formula.diaIter k phiA0) : (psiAPlus pA).subst σ = phiA (k + 1) := by
  simp [psiAPlus_def, phiA_succ, h, Formula.diaIter_succ]

/-- Syntactic identity for `psiB` under `σ pB = ◇^{l+1} φ_{b_0}` (`main.tex`, Section 3). -/
theorem subst_psiB_succ {pB : ℕ} {σ : ℕ → Formula (Fin 2) ℕ} (l : ℕ)
    (h : σ pB = Formula.diaIter (l + 1) phiB0) : (psiB pB).subst σ = phiB (l + 1) := by
  simp [psiB_def, phiB_succ, h, Formula.diaIter_succ]

/-- In $\mathbf{K}_t$, substituting `σ pB = φ_{b_0}` into `psiB` yields a formula provably
equivalent to `φ_{b_0}`. -/
theorem subst_psiB_zero_iff_mem_logicKt {pB : ℕ} {σ : ℕ → Formula (Fin 2) ℕ}
    (h : σ pB = phiB0) :
    ((psiB pB).subst σ).iff (phiB 0) ∈ (logicKt : Set (Formula (Fin 2) ℕ)) := by
  have hkt := isNormalLogic_logicKt (P := ℕ)
  rw [psiB_def]
  simp only [Formula.subst_and, subst_phiBReg, Formula.subst_var_apply, h, Formula.subst_neg,
    Formula.subst_futDia, phiB_zero]
  have hb0_reg : phiB0.imp phiBReg ∈ (logicKt : Set (Formula (Fin 2) ℕ)) := by
    have hc1 : (Formula.futBox (.bot : Formula (Fin 2) ℕ)).imp (Formula.futBox phiC0.neg) ∈
        (logicKt : Set (Formula (Fin 2) ℕ)) := by
      simp only [Formula.futBox_def]
      exact hkt.mem_box_mono 0 (hkt.taut _ fun _ ↦ by simp)
    have hc2 : (Formula.pastDia (Formula.pastDia (.top : Formula (Fin 2) ℕ))).imp
        (Formula.pastDia .top) ∈ (logicKt : Set (Formula (Fin 2) ℕ)) := by
      simp only [Formula.pastDia_def]
      exact hkt.mem_dia_mono 1 (hkt.taut _ fun _ ↦ by simp)
    have hleft : phiB0.imp (phiB0.or phiB0.futDia) ∈ (logicKt : Set (Formula (Fin 2) ℕ)) :=
      hkt.taut _ fun _ ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or]; exact Or.inl
    have hand1 : phiB0.imp (Formula.futBox phiC0.neg) ∈ (logicKt : Set (Formula (Fin 2) ℕ)) :=
      hkt.mem_imp_trans (hkt.taut _ fun _ ↦ by
        simp only [phiB0_def, Formula.propEval_imp, Formula.propEval_and]; exact And.left) hc1
    have hand2 : phiB0.imp (Formula.pastDia .top) ∈ (logicKt : Set (Formula (Fin 2) ℕ)) :=
      hkt.mem_imp_trans (hkt.taut _ fun _ ↦ by
        simp only [phiB0_def, Formula.propEval_imp, Formula.propEval_and]
        exact fun x ↦ x.2.1) hc2
    rw [phiBReg_def]
    exact hkt.mem_imp_and hleft (hkt.mem_imp_and hand1 hand2)
  have hb0_nd : phiB0.imp phiB0.futDia.neg ∈ (logicKt : Set (Formula (Fin 2) ℕ)) := by
    have hbox : (Formula.futBox (.bot : Formula (Fin 2) ℕ)).imp (Formula.futBox phiB0.neg) ∈
        (logicKt : Set (Formula (Fin 2) ℕ)) := by
      simp only [Formula.futBox_def]
      exact hkt.mem_box_mono 0 (hkt.taut _ fun _ ↦ by simp)
    have hd : (Formula.futBox phiB0.neg).imp phiB0.futDia.neg ∈
        (logicKt : Set (Formula (Fin 2) ℕ)) :=
      hkt.taut _ fun _ ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.futBox_def,
          Formula.futDia_def, Formula.propEval_dia, Formula.propEval_box]
        exact fun hx hy ↦ hy hx
    exact hkt.mem_imp_trans (hkt.taut _ fun _ ↦ by
      simp only [phiB0_def, Formula.propEval_imp, Formula.propEval_and]; exact And.left)
      (hkt.mem_imp_trans hbox hd)
  have h1 : (phiB0.imp phiBReg).imp ((phiB0.imp phiB0.futDia.neg).imp
      (phiB0.imp (phiBReg.and (phiB0.and phiB0.futDia.neg)))) ∈
      (logicKt : Set (Formula (Fin 2) ℕ)) :=
    hkt.taut _ fun _ ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_neg]
      exact fun ha hb hc ↦ ⟨ha hc, hc, hb hc⟩
  exact hkt.mem_iff_intro
    (hkt.taut _ fun _ ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and]; exact fun x ↦ x.2.1)
    (hkt.mp hb0_nd (hkt.mp hb0_reg h1))

/-- Syntactic identity for `psiBPlus` under `σ pB = ◇^l φ_{b_0}` (`main.tex`, Section 3). -/
theorem subst_psiBPlus {pB : ℕ} {σ : ℕ → Formula (Fin 2) ℕ} (l : ℕ)
    (h : σ pB = Formula.diaIter l phiB0) : (psiBPlus pB).subst σ = phiB (l + 1) := by
  simp [psiBPlus_def, phiB_succ, h, Formula.diaIter_succ]

/-- Congruence of `sigma t π κ` under logical equivalence in any normal logic `L`. -/
theorem IsNormalLogic.mem_iff_sigma {L : Set (Formula (Fin 2) ℕ)} (hL : IsNormalLogic L)
    (t : ℕ) {π₁ π₂ κ₁ κ₂ : Formula (Fin 2) ℕ}
    (hπ : π₁.iff π₂ ∈ L) (hκ : κ₁.iff κ₂ ∈ L) :
    (sigma t π₁ κ₁).iff (sigma t π₂ κ₂) ∈ L := by
  have hc1 := hL.mem_iff_refl (phiC t).futDia
  have hc2 := hL.mem_iff_refl (Formula.futBox (phiC (t + 1)).neg)
  have hπd := hL.mem_iff_futDia hπ
  have hκd := hL.mem_iff_futDia hκ
  have hπb := hL.mem_iff_futBox (hL.mem_iff_neg
    (hL.mem_iff_and hπd (hL.mem_iff_refl (Formula.futBox phiC0.neg))))
  have hκb := hL.mem_iff_futBox (hL.mem_iff_neg
    (hL.mem_iff_and hκd (hL.mem_iff_refl (Formula.futBox phiC0.neg))))
  rw [sigma_def, sigma_def]
  exact hL.mem_iff_and hc1 (hL.mem_iff_and hc2 (hL.mem_iff_and hπd (hL.mem_iff_and hπb
    (hL.mem_iff_and hκd hκb))))

end VariableSupportAndSubstitutions

section LemmaFMsnmCh

private lemma chagrov_satisfies_iff {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀} {φ : Formula (Fin 2) ℕ} :
    (chagrovFrame M c₀).Satisfies V w φ ↔
      φ.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V w :=
  TenseGeneralFrame.satisfies_iff

private lemma chagrov_mem_truthSet_iff {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀} {φ : Formula (Fin 2) ℕ} :
    w ∈ φ.kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V ↔
      φ.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V w :=
  Formula.mem_kripkeTruthSet_iff

private lemma mem_chagrovRel_iff {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {x y : ChagrovWorld M c₀} :
    (x, y) ∈ chagrovRel M c₀ ↔
      (∃ c hc c' hc', x = .cfg c hc ∧ y = .cfg c' hc' ∧ c = c') ∨
      (∃ c hc j, x = .cfg c hc ∧ y = .cNode j ∧ j ≤ c.state.1) ∨
      (∃ c hc j, x = .cfg c hc ∧ y = .aNode j ∧ j ≤ c.reg₁) ∨
      (∃ c hc j, x = .cfg c hc ∧ y = .bNode j ∧ j ≤ c.reg₂) ∨
      (∃ i j, x = .cNode i ∧ y = .cNode j ∧ j < i) ∨
      (∃ i j, x = .aNode i ∧ y = .aNode j ∧ j < i) ∨
      (∃ i j, x = .bNode i ∧ y = .bNode j ∧ j < i) ∨
      (x = .aPrime ∧ y = .aNode 0) ∨
      (x = .bPrime ∧ y = .bNode 0) ∨
      (x = .bPrime ∧ y = .bDoublePrime) :=
  mem_chagrovFrame_rel_iff

private lemma chain_relPow_succ_iff {W : Type*} {R : SetRel W W} (node : ℕ → W)
    (hstep : ∀ i j : ℕ, (node i, node j) ∈ R ↔ j < i)
    (hclosed : ∀ i y, (node i, y) ∈ R → ∃ j < i, y = node j) :
    ∀ (m : ℕ) (i : ℕ), (node i, node 0) ∈ (R.comp ·)^[m + 1] SetRel.id ↔ m + 1 ≤ i := by
  intro m
  induction m with
  | zero =>
    intro i
    simp [hstep]
    omega
  | succ m ih =>
    intro i
    rw [Function.iterate_succ_apply', SetRel.mem_comp]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hiz, hz⟩
      obtain ⟨j, hj_lt, rfl⟩ := hclosed i z hiz
      have hm : m + 1 ≤ j := (ih j).mp hz
      omega
    · intro hi
      refine ⟨node (i - 1), (hstep i (i - 1)).mpr (by omega), (ih (i - 1)).mpr (by omega)⟩

private lemma kripkeSatisfies_futBox_bot_chagrov {t₀ : ℕ} {M : Machine (Fin t₀)}
    {c₀ : Config (Fin t₀)} {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀} :
    (Formula.futBox .bot : Formula (Fin 2) ℕ).KripkeSatisfies
      (tenseRel (chagrovRel M c₀)) V w ↔
      w = .cNode 0 ∨ w = .aNode 0 ∨ w = .bNode 0 ∨ w = .bDoublePrime := by
  rw [Formula.kripkeSatisfies_futBox, tenseRel_zero]
  refine ⟨fun h ↦ ?_, fun h v hv ↦ ?_⟩
  · cases w with
    | cfg c hc => exact False.elim (h (.cfg c hc) (chagrovRel_cfg_cfg_iff.mpr rfl))
    | cNode i =>
      cases i with
      | zero => exact Or.inl rfl
      | succ k =>
        exact False.elim (h (.cNode k) (chagrovRel_cNode_cNode_iff.mpr (Nat.lt_succ_self k)))
    | aNode i =>
      cases i with
      | zero => exact Or.inr (Or.inl rfl)
      | succ k =>
        exact False.elim (h (.aNode k) (chagrovRel_aNode_aNode_iff.mpr (Nat.lt_succ_self k)))
    | bNode i =>
      cases i with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ k =>
        exact False.elim (h (.bNode k) (chagrovRel_bNode_bNode_iff.mpr (Nat.lt_succ_self k)))
    | aPrime => exact False.elim (h (.aNode 0) (chagrovRel_aPrime_aNode_iff.mpr rfl))
    | bPrime => exact False.elim (h (.bNode 0) (chagrovRel_bPrime_bNode_iff.mpr rfl))
    | bDoublePrime => exact Or.inr (Or.inr (Or.inr rfl))
  · rw [mem_chagrovRel_iff] at hv
    rcases h with rfl | rfl | rfl | rfl <;>
      rcases hv with ⟨c, hc, c', hc', hx, hy, _⟩ | ⟨c, hc, j, hx, hy, _⟩ |
        ⟨c, hc, j, hx, hy, _⟩ | ⟨c, hc, j, hx, hy, _⟩ | ⟨i, j, hx, hy, hlt⟩ |
        ⟨i, j, hx, hy, hlt⟩ | ⟨i, j, hx, hy, hlt⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
      cases hx <;> omega

private lemma chagrov_satisfies_phiC0 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) :
    (chagrovFrame M c₀).Satisfies V w phiC0 ↔ w = .cNode 0 := by
  rw [chagrov_satisfies_iff, phiC0_def, Formula.kripkeSatisfies_and,
    kripkeSatisfies_futBox_bot_chagrov]
  refine ⟨fun ⟨hdead, hpast⟩ ↦ ?_, ?_⟩
  · rcases hdead with rfl | rfl | rfl | rfl
    · rfl
    · simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv,
        Formula.kripkeSatisfies_pastDia, Formula.kripkeSatisfies_top, and_true] at hpast
      obtain ⟨z, hz⟩ := hpast .aPrime (chagrovRel_aPrime_aNode_iff.mpr rfl)
      rw [mem_chagrovRel_iff] at hz
      rcases hz with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv,
        Formula.kripkeSatisfies_pastDia, Formula.kripkeSatisfies_top, and_true] at hpast
      obtain ⟨z, hz⟩ := hpast .bPrime (chagrovRel_bPrime_bNode_iff.mpr rfl)
      rw [mem_chagrovRel_iff] at hz
      rcases hz with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv,
        Formula.kripkeSatisfies_pastDia, Formula.kripkeSatisfies_top, and_true] at hpast
      obtain ⟨z, hz⟩ := hpast .bPrime chagrovRel_bPrime_bDoublePrime
      rw [mem_chagrovRel_iff] at hz
      rcases hz with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv,
      Formula.kripkeSatisfies_pastDia, Formula.kripkeSatisfies_top, and_true]
    intro u hu
    cases u with
    | cfg c hc => exact ⟨.cfg c hc, chagrovRel_cfg_cfg_iff.mpr rfl⟩
    | cNode i => exact ⟨.cNode (i + 1), chagrovRel_cNode_cNode_iff.mpr (Nat.lt_succ_self i)⟩
    | aNode _ | bNode _ | aPrime | bPrime | bDoublePrime =>
      rw [mem_chagrovRel_iff] at hu
      rcases hu with ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
        ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ |
        ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        cases hx <;> cases hy

/-- Lemma `lem:FMsnm-ch` (1) (`main.tex`, Section 3):
$\mathfrak{F}, w \models \phi_{c_n} \iff w = c_n$. -/
theorem lem_FMsnm_ch_1 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) (n : ℕ) :
    (chagrovFrame M c₀).Satisfies V w (phiC n) ↔ w = .cNode n := by
  have hc0 : ∀ x, phiC0.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .cNode 0 :=
    fun x ↦ chagrov_satisfies_iff.symm.trans (chagrov_satisfies_phiC0 V x)
  have hstep : ∀ i j : ℕ, ((.cNode i : ChagrovWorld M c₀), .cNode j) ∈ chagrovRel M c₀ ↔ j < i :=
    fun _ _ ↦ chagrovRel_cNode_cNode_iff
  have hclosed : ∀ (i : ℕ) (y : ChagrovWorld M c₀),
      (.cNode i, y) ∈ chagrovRel M c₀ → ∃ j < i, y = .cNode j := by
    intro i y hy
    cases y with
    | cNode j => exact ⟨j, chagrovRel_cNode_cNode_iff.mp hy, rfl⟩
    | cfg | aNode | bNode | aPrime | bPrime | bDoublePrime =>
      rw [mem_chagrovRel_iff] at hy
      rcases hy with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hchain := chain_relPow_succ_iff (ChagrovWorld.cNode) hstep hclosed
  have hno : ∀ (x : ChagrovWorld M c₀),
      (∀ i, x ≠ .cNode i) → (∀ c hc, x ≠ .cfg c hc) → ∀ m y,
        (x, y) ∈ ((chagrovRel M c₀).comp ·)^[m + 1] SetRel.id → y ≠ .cNode 0 := by
    intro x hnc hncfg m y hm heq
    subst heq
    rw [Function.iterate_succ_apply', SetRel.mem_comp] at hm
    obtain ⟨z, hxz, hz⟩ := hm
    have hfrom_x : ∀ u, (x, u) ∈ chagrovRel M c₀ →
        (∃ j, u = .aNode j) ∨ (∃ j, u = .bNode j) ∨ u = .bDoublePrime := by
      intro u hu
      rw [mem_chagrovRel_iff] at hu
      rcases hu with ⟨c, hc, _, _, rfl, _⟩ | ⟨c, hc, _, rfl, _⟩ | ⟨c, hc, _, rfl, _⟩ |
        ⟨c, hc, _, rfl, _⟩ | ⟨i, _, rfl, _⟩ | ⟨_, j, _, rfl, _⟩ | ⟨_, j, _, rfl, _⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact absurd rfl (hncfg c hc)
      · exact absurd rfl (hncfg c hc)
      · exact absurd rfl (hncfg c hc)
      · exact absurd rfl (hncfg c hc)
      · exact absurd rfl (hnc i)
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
      · exact Or.inr (Or.inr rfl)
    have hkeep : ∀ k u w', ((∃ j, u = .aNode j) ∨ (∃ j, u = .bNode j) ∨ u = .bDoublePrime) →
        (u, w') ∈ ((chagrovRel M c₀).comp ·)^[k] SetRel.id →
        (∃ j, w' = .aNode j) ∨ (∃ j, w' = .bNode j) ∨ w' = .bDoublePrime := by
      intro k
      induction k with
      | zero =>
        intro u w' hu hw
        rw [Function.iterate_zero_apply, SetRel.mem_id] at hw
        exact hw ▸ hu
      | succ k ihk =>
        intro u w' hu hw
        rw [Function.iterate_succ_apply', SetRel.mem_comp] at hw
        obtain ⟨v, huv, hvw⟩ := hw
        have hv : (∃ j, v = .aNode j) ∨ (∃ j, v = .bNode j) ∨ v = .bDoublePrime := by
          rw [mem_chagrovRel_iff] at huv
          rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
            rcases huv with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
              ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, k', h, rfl, _⟩ | ⟨_, k', h, rfl, _⟩ |
              ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          · exact Or.inl ⟨k', rfl⟩
          · exact Or.inr (Or.inl ⟨k', rfl⟩)
        exact ihk v w' hv hvw
    rcases hkeep m z (.cNode 0) (hfrom_x z hxz) hz with ⟨j, h⟩ | ⟨j, h⟩ | h <;> cases h
  have hcfg : ∀ (c : Config (Fin t₀)) (hc : M.Reachable c₀ c) (m : ℕ),
      ((.cfg c hc : ChagrovWorld M c₀), .cNode 0) ∈
        ((chagrovRel M c₀).comp ·)^[m + 1] SetRel.id := by
    intro c hc m
    induction m with
    | zero =>
      rw [Function.iterate_one, SetRel.mem_comp]
      exact ⟨.cNode 0, chagrovRel_cfg_cNode_iff.mpr (Nat.zero_le _), SetRel.mem_id.mpr rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', SetRel.mem_comp]
      exact ⟨.cfg c hc, chagrovRel_cfg_cfg_iff.mpr rfl, ih⟩
  cases n with
  | zero => exact chagrov_satisfies_phiC0 V w
  | succ k =>
    rw [chagrov_satisfies_iff, phiC_succ, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_diaIter, Formula.kripkeSatisfies_diaIter]
    simp only [tenseRel_zero, hc0, exists_eq_right]
    cases w with
    | cfg c hc =>
      exact ⟨fun ⟨_, h2⟩ ↦ False.elim (h2 (hcfg c hc (k + 1))), fun h ↦ by cases h⟩
    | cNode i =>
      rw [hchain k i]
      rw [hchain (k + 1) i]
      constructor
      · intro ⟨h1, h2⟩; congr 1; omega
      · intro h; cases h; omega
    | aNode i =>
      exact ⟨fun ⟨h1, _⟩ ↦ False.elim (hno (.aNode i) (fun _ h ↦ by cases h)
        (fun _ _ h ↦ by cases h) k (.cNode 0) h1 rfl), fun h ↦ by cases h⟩
    | bNode i =>
      exact ⟨fun ⟨h1, _⟩ ↦ False.elim (hno (.bNode i) (fun _ h ↦ by cases h)
        (fun _ _ h ↦ by cases h) k (.cNode 0) h1 rfl), fun h ↦ by cases h⟩
    | aPrime =>
      exact ⟨fun ⟨h1, _⟩ ↦ False.elim (hno .aPrime (fun _ h ↦ by cases h)
        (fun _ _ h ↦ by cases h) k (.cNode 0) h1 rfl), fun h ↦ by cases h⟩
    | bPrime =>
      exact ⟨fun ⟨h1, _⟩ ↦ False.elim (hno .bPrime (fun _ h ↦ by cases h)
        (fun _ _ h ↦ by cases h) k (.cNode 0) h1 rfl), fun h ↦ by cases h⟩
    | bDoublePrime =>
      exact ⟨fun ⟨h1, _⟩ ↦ False.elim (hno .bDoublePrime (fun _ h ↦ by cases h)
        (fun _ _ h ↦ by cases h) k (.cNode 0) h1 rfl), fun h ↦ by cases h⟩

private lemma chagrov_pastDiaIter2_top {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀} :
    (Formula.pastDiaIter 2 (.top : Formula (Fin 2) ℕ)).KripkeSatisfies
      (tenseRel (chagrovRel M c₀)) V w ↔
      (∃ c hc, w = .cfg c hc) ∨ (∃ n, w = .cNode n) ∨ (∃ n, w = .aNode n) ∨
        (∃ n, w = .bNode n) := by
  rw [Formula.pastDiaIter_succ, Formula.pastDiaIter_succ, Formula.pastDiaIter_zero]
  simp only [Formula.kripkeSatisfies_pastDia, Formula.kripkeSatisfies_top,
    tenseRel_one, SetRel.mem_inv, and_true]
  refine ⟨fun ⟨y, hyw, z, hzy⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rw [mem_chagrovRel_iff] at hyw
    rcases hyw with ⟨c, hc, c', hc', _, rfl, _⟩ | ⟨_, _, n, _, rfl, _⟩ |
      ⟨_, _, n, _, rfl, _⟩ | ⟨_, _, n, _, rfl, _⟩ | ⟨_, n, _, rfl, _⟩ | ⟨_, n, _, rfl, _⟩ |
      ⟨_, n, _, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨c', hc', rfl⟩
    · exact Or.inr (Or.inl ⟨n, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))
    · exact Or.inr (Or.inl ⟨n, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))
    · rw [mem_chagrovRel_iff] at hzy
      rcases hzy with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · rcases hw with ⟨c, hc, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨.cfg c hc, chagrovRel_cfg_cfg_iff.mpr rfl, .cfg c hc, chagrovRel_cfg_cfg_iff.mpr rfl⟩
    · exact ⟨.cNode (n + 1), chagrovRel_cNode_cNode_iff.mpr (by omega),
        .cNode (n + 2), chagrovRel_cNode_cNode_iff.mpr (by omega)⟩
    · exact ⟨.aNode (n + 1), chagrovRel_aNode_aNode_iff.mpr (by omega),
        .aNode (n + 2), chagrovRel_aNode_aNode_iff.mpr (by omega)⟩
    · exact ⟨.bNode (n + 1), chagrovRel_bNode_bNode_iff.mpr (by omega),
        .bNode (n + 2), chagrovRel_bNode_bNode_iff.mpr (by omega)⟩

private lemma chagrov_pastBox_bot {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀} :
    (Formula.pastBox (.bot : Formula (Fin 2) ℕ)).KripkeSatisfies
      (tenseRel (chagrovRel M c₀)) V w ↔ w = .aPrime ∨ w = .bPrime := by
  rw [Formula.kripkeSatisfies_pastBox, tenseRel_one]
  refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
  · cases w with
    | cfg c hc =>
      exact False.elim (h (.cfg c hc) (SetRel.mem_inv.mpr (chagrovRel_cfg_cfg_iff.mpr rfl)))
    | cNode n => exact False.elim (h (.cNode (n + 1)) (SetRel.mem_inv.mpr
        (chagrovRel_cNode_cNode_iff.mpr (by omega))))
    | aNode n => exact False.elim (h (.aNode (n + 1)) (SetRel.mem_inv.mpr
        (chagrovRel_aNode_aNode_iff.mpr (by omega))))
    | bNode n => exact False.elim (h (.bNode (n + 1)) (SetRel.mem_inv.mpr
        (chagrovRel_bNode_bNode_iff.mpr (by omega))))
    | aPrime => exact Or.inl rfl
    | bPrime => exact Or.inr rfl
    | bDoublePrime =>
      exact False.elim (h .bPrime (SetRel.mem_inv.mpr chagrovRel_bPrime_bDoublePrime))
  · rw [SetRel.mem_inv, mem_chagrovRel_iff] at hu
    rcases h with rfl | rfl <;>
      rcases hu with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

private lemma chagrov_satisfies_phiA0 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) :
    (chagrovFrame M c₀).Satisfies V w phiA0 ↔ w = .aNode 0 := by
  rw [chagrov_satisfies_iff, phiA0_def, Formula.kripkeSatisfies_and,
    kripkeSatisfies_futBox_bot_chagrov, Formula.kripkeSatisfies_pastDia, tenseRel_one]
  refine ⟨fun ⟨hdead, u, hu, hand⟩ ↦ ?_, ?_⟩
  · rw [Formula.kripkeSatisfies_and, chagrov_pastBox_bot, Formula.kripkeSatisfies_futBox,
      tenseRel_zero] at hand
    rcases hand with ⟨hu_prime, hu_box⟩
    rcases hu_prime with rfl | rfl
    · rw [SetRel.mem_inv, mem_chagrovRel_iff] at hu
      rcases hdead with rfl | rfl | rfl | rfl
      · rcases hu with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · rfl
      · rcases hu with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · rcases hu with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · have hb2 := hu_box .bDoublePrime chagrovRel_bPrime_bDoublePrime
      rw [chagrov_pastDiaIter2_top] at hb2
      rcases hb2 with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · rintro rfl
    refine ⟨Or.inr (Or.inl rfl), .aPrime,
      SetRel.mem_inv.mpr (chagrovRel_aPrime_aNode_iff.mpr rfl), ?_⟩
    rw [Formula.kripkeSatisfies_and, chagrov_pastBox_bot, Formula.kripkeSatisfies_futBox,
      tenseRel_zero]
    refine ⟨Or.inl rfl, fun y hy ↦ ?_⟩
    rw [mem_chagrovRel_iff] at hy
    rcases hy with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
      ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
      ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    exact chagrov_pastDiaIter2_top.mpr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))

private lemma chagrov_pastBox2_bot {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀} :
    (Formula.pastBoxIter 2 (.bot : Formula (Fin 2) ℕ)).KripkeSatisfies
      (tenseRel (chagrovRel M c₀)) V w ↔ w = .bPrime ∨ w = .bDoublePrime ∨ w = .aPrime := by
  rw [Formula.pastBoxIter_succ, Formula.pastBoxIter_succ, Formula.pastBoxIter_zero]
  simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv]
  refine ⟨fun h ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · cases w with
    | cfg c hc => exact False.elim (h (.cfg c hc) (chagrovRel_cfg_cfg_iff.mpr rfl)
        (.cfg c hc) (chagrovRel_cfg_cfg_iff.mpr rfl))
    | cNode n => exact False.elim (h (.cNode (n + 1)) (chagrovRel_cNode_cNode_iff.mpr (by omega))
        (.cNode (n + 2)) (chagrovRel_cNode_cNode_iff.mpr (by omega)))
    | aNode n => exact False.elim (h (.aNode (n + 1)) (chagrovRel_aNode_aNode_iff.mpr (by omega))
        (.aNode (n + 2)) (chagrovRel_aNode_aNode_iff.mpr (by omega)))
    | bNode n => exact False.elim (h (.bNode (n + 1)) (chagrovRel_bNode_bNode_iff.mpr (by omega))
        (.bNode (n + 2)) (chagrovRel_bNode_bNode_iff.mpr (by omega)))
    | aPrime => exact Or.inr (Or.inr rfl)
    | bPrime => exact Or.inl rfl
    | bDoublePrime => exact Or.inr (Or.inl rfl)
  · rcases h with rfl | rfl | rfl
    · rw [mem_chagrovRel_iff] at hu
      rcases hu with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · rw [mem_chagrovRel_iff] at hu
      rcases hu with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ <;> try cases h
      rw [mem_chagrovRel_iff] at hv
      rcases hv with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · rw [mem_chagrovRel_iff] at hu
      rcases hu with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

private lemma chagrov_satisfies_phiB0 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) :
    (chagrovFrame M c₀).Satisfies V w phiB0 ↔ w = .bNode 0 := by
  have hp2_eq : Formula.pastDia (Formula.pastDia (.top : Formula (Fin 2) ℕ)) =
      Formula.pastDiaIter 2 .top := by
    rw [Formula.pastDiaIter_succ, Formula.pastDiaIter_succ, Formula.pastDiaIter_zero]
  rw [chagrov_satisfies_iff, phiB0_def, hp2_eq, Formula.kripkeSatisfies_and,
    Formula.kripkeSatisfies_and, kripkeSatisfies_futBox_bot_chagrov, chagrov_pastDiaIter2_top]
  simp only [Formula.kripkeSatisfies_pastDia, Formula.kripkeSatisfies_futDia, tenseRel_zero,
    tenseRel_one, SetRel.mem_inv, chagrov_pastBox2_bot]
  refine ⟨fun ⟨hdead, hp2, u, hu, v, huv, hv⟩ ↦ ?_, ?_⟩
  · rcases hdead with rfl | rfl | rfl | rfl
    · have huc : ∀ x, (x, (.cNode 0 : ChagrovWorld M c₀)) ∈ chagrovRel M c₀ →
          (∃ c hc, x = .cfg c hc) ∨ (∃ n, x = .cNode n) := by
        intro x hx; rw [mem_chagrovRel_iff] at hx
        rcases hx with ⟨c, hc, _, _, hx, hy, _⟩ | ⟨c, hc, _, hx, hy, _⟩ |
          ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ | ⟨n, _, hx, hy, _⟩ |
          ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          try (cases hy; done)
        · exact Or.inl ⟨c, hc, hx⟩
        · exact Or.inr ⟨n, hx⟩
      rcases huc u hu with ⟨c, hc, rfl⟩ | ⟨n, rfl⟩ <;>
        rcases hv with rfl | rfl | rfl <;>
        rw [mem_chagrovRel_iff] at huv <;>
        rcases huv with ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
          ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ |
          ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        cases hx <;> cases hy
    · have hua : ∀ x, (x, (.aNode 0 : ChagrovWorld M c₀)) ∈ chagrovRel M c₀ →
          (∃ c hc, x = .cfg c hc) ∨ (∃ n, x = .aNode n) ∨ x = .aPrime := by
        intro x hx; rw [mem_chagrovRel_iff] at hx
        rcases hx with ⟨c, hc, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
          ⟨c, hc, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ |
          ⟨n, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          try (cases hy; done)
        · exact Or.inl ⟨c, hc, hx⟩
        · exact Or.inr (Or.inl ⟨n, hx⟩)
        · exact Or.inr (Or.inr hx)
      rcases hua u hu with ⟨c, hc, rfl⟩ | ⟨n, rfl⟩ | rfl <;>
        rcases hv with rfl | rfl | rfl <;>
        rw [mem_chagrovRel_iff] at huv <;>
        rcases huv with ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
          ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ |
          ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        cases hx <;> cases hy
    · rfl
    · rcases hp2 with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · rintro rfl
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr ⟨0, rfl⟩)),
      .bPrime, chagrovRel_bPrime_bNode_iff.mpr rfl, .bDoublePrime,
      chagrovRel_bPrime_bDoublePrime, Or.inr (Or.inl rfl)⟩

/-- Lemma `lem:FMsnm-ch` (4) (`main.tex`, Section 3):
$\mathfrak{F}, w \models \phi_A \iff w \in \{a_i : i \in \omega\}$. -/
theorem lem_FMsnm_ch_4 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) :
    (chagrovFrame M c₀).Satisfies V w phiAReg ↔ ∃ i : ℕ, w = .aNode i := by
  have ha0 : ∀ x, phiA0.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .aNode 0 :=
    fun x ↦ chagrov_satisfies_iff.symm.trans (chagrov_satisfies_phiA0 V x)
  have hc0 : ∀ x, phiC0.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .cNode 0 :=
    fun x ↦ chagrov_satisfies_iff.symm.trans (chagrov_satisfies_phiC0 V x)
  rw [chagrov_satisfies_iff, phiAReg_def]
  simp only [Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_or,
    Formula.kripkeSatisfies_futDia, Formula.kripkeSatisfies_futBox,
    Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_pastDia,
    Formula.kripkeSatisfies_top, tenseRel_zero, tenseRel_one, SetRel.mem_inv, ha0, hc0,
    exists_eq_right, and_true]
  refine ⟨fun ⟨ha, hnc, hp⟩ ↦ ?_, ?_⟩
  · rcases ha with rfl | hwa
    · exact ⟨0, rfl⟩
    · rw [mem_chagrovRel_iff] at hwa
      rcases hwa with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨c, hc, _, rfl, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨i, _, rfl, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> try cases h
      · exact False.elim (hnc (.cNode 0) (chagrovRel_cfg_cNode_iff.mpr (Nat.zero_le _)) rfl)
      · exact ⟨i, rfl⟩
      · obtain ⟨z, hz⟩ := hp
        rw [mem_chagrovRel_iff] at hz
        rcases hz with ⟨_, _, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ |
          ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
          ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  · rintro ⟨i, rfl⟩
    refine ⟨?_, ?_, .aNode (i + 1), chagrovRel_aNode_aNode_iff.mpr (Nat.lt_succ_self i)⟩
    · cases i with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (chagrovRel_aNode_aNode_iff.mpr (Nat.zero_lt_succ k))
    · intro y hy heq
      subst heq
      rw [mem_chagrovRel_iff] at hy
      rcases hy with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

/-- Lemma `lem:FMsnm-ch` (5) (`main.tex`, Section 3):
$\mathfrak{F}, w \models \phi_B \iff w \in \{b_i : i \in \omega\}$. -/
theorem lem_FMsnm_ch_5 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) :
    (chagrovFrame M c₀).Satisfies V w phiBReg ↔ ∃ i : ℕ, w = .bNode i := by
  have hb0 : ∀ x, phiB0.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .bNode 0 :=
    fun x ↦ chagrov_satisfies_iff.symm.trans (chagrov_satisfies_phiB0 V x)
  have hc0 : ∀ x, phiC0.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .cNode 0 :=
    fun x ↦ chagrov_satisfies_iff.symm.trans (chagrov_satisfies_phiC0 V x)
  rw [chagrov_satisfies_iff, phiBReg_def]
  simp only [Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_or,
    Formula.kripkeSatisfies_futDia, Formula.kripkeSatisfies_futBox,
    Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_pastDia,
    Formula.kripkeSatisfies_top, tenseRel_zero, tenseRel_one, SetRel.mem_inv, hb0, hc0,
    exists_eq_right, and_true]
  refine ⟨fun ⟨hb, hnc, hp⟩ ↦ ?_, ?_⟩
  · rcases hb with rfl | hwb
    · exact ⟨0, rfl⟩
    · rw [mem_chagrovRel_iff] at hwb
      rcases hwb with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, h, _⟩ | ⟨c, hc, _, rfl, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨i, _, rfl, h, _⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ <;> try cases h
      · exact False.elim (hnc (.cNode 0) (chagrovRel_cfg_cNode_iff.mpr (Nat.zero_le _)) rfl)
      · exact ⟨i, rfl⟩
      · obtain ⟨z, hz⟩ := hp
        rw [mem_chagrovRel_iff] at hz
        rcases hz with ⟨_, _, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ |
          ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
          ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  · rintro ⟨i, rfl⟩
    refine ⟨?_, ?_, .bNode (i + 1), chagrovRel_bNode_bNode_iff.mpr (Nat.lt_succ_self i)⟩
    · cases i with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (chagrovRel_bNode_bNode_iff.mpr (Nat.zero_lt_succ k))
    · intro y hy heq
      subst heq
      rw [mem_chagrovRel_iff] at hy
      rcases hy with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

/-- Lemma `lem:FMsnm-ch` (2) (`main.tex`, Section 3):
$\mathfrak{F}, w \models \phi_{a_n} \iff w = a_n$. -/
theorem lem_FMsnm_ch_2 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) (n : ℕ) :
    (chagrovFrame M c₀).Satisfies V w (phiA n) ↔ w = .aNode n := by
  have ha0 : ∀ x, phiA0.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .aNode 0 :=
    fun x ↦ chagrov_satisfies_iff.symm.trans (chagrov_satisfies_phiA0 V x)
  have hstep : ∀ i j : ℕ, ((.aNode i : ChagrovWorld M c₀), .aNode j) ∈ chagrovRel M c₀ ↔ j < i :=
    fun _ _ ↦ chagrovRel_aNode_aNode_iff
  have hclosed : ∀ (i : ℕ) (y : ChagrovWorld M c₀),
      (.aNode i, y) ∈ chagrovRel M c₀ → ∃ j < i, y = .aNode j := by
    intro i y hy
    cases y with
    | aNode j => exact ⟨j, chagrovRel_aNode_aNode_iff.mp hy, rfl⟩
    | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime =>
      rw [mem_chagrovRel_iff] at hy
      rcases hy with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hchain := chain_relPow_succ_iff (ChagrovWorld.aNode) hstep hclosed
  cases n with
  | zero => exact chagrov_satisfies_phiA0 V w
  | succ k =>
    rw [chagrov_satisfies_iff, phiA_succ, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_neg,
      Formula.kripkeSatisfies_diaIter, Formula.kripkeSatisfies_diaIter]
    simp only [tenseRel_zero, ha0, exists_eq_right]
    have hreg : phiAReg.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V w ↔ ∃ i, w = .aNode i :=
      chagrov_satisfies_iff.symm.trans (lem_FMsnm_ch_4 V w)
    refine ⟨fun ⟨hw, h1, h2⟩ ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := hreg.mp hw
      rw [hchain k i] at h1
      rw [hchain (k + 1) i] at h2
      congr 1; omega
    · rintro rfl
      refine ⟨hreg.mpr ⟨k + 1, rfl⟩, (hchain k (k + 1)).mpr (le_refl _), ?_⟩
      rw [hchain (k + 1) (k + 1)]
      omega

/-- Lemma `lem:FMsnm-ch` (3) (`main.tex`, Section 3):
$\mathfrak{F}, w \models \phi_{b_n} \iff w = b_n$. -/
theorem lem_FMsnm_ch_3 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) (n : ℕ) :
    (chagrovFrame M c₀).Satisfies V w (phiB n) ↔ w = .bNode n := by
  have hb0 : ∀ x, phiB0.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .bNode 0 :=
    fun x ↦ chagrov_satisfies_iff.symm.trans (chagrov_satisfies_phiB0 V x)
  have hstep : ∀ i j : ℕ, ((.bNode i : ChagrovWorld M c₀), .bNode j) ∈ chagrovRel M c₀ ↔ j < i :=
    fun _ _ ↦ chagrovRel_bNode_bNode_iff
  have hclosed : ∀ (i : ℕ) (y : ChagrovWorld M c₀),
      (.bNode i, y) ∈ chagrovRel M c₀ → ∃ j < i, y = .bNode j := by
    intro i y hy
    cases y with
    | bNode j => exact ⟨j, chagrovRel_bNode_bNode_iff.mp hy, rfl⟩
    | cfg | cNode | aNode | aPrime | bPrime | bDoublePrime =>
      rw [mem_chagrovRel_iff] at hy
      rcases hy with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hchain := chain_relPow_succ_iff (ChagrovWorld.bNode) hstep hclosed
  cases n with
  | zero => exact chagrov_satisfies_phiB0 V w
  | succ k =>
    rw [chagrov_satisfies_iff, phiB_succ, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_neg,
      Formula.kripkeSatisfies_diaIter, Formula.kripkeSatisfies_diaIter]
    simp only [tenseRel_zero, hb0, exists_eq_right]
    have hreg : phiBReg.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V w ↔ ∃ i, w = .bNode i :=
      chagrov_satisfies_iff.symm.trans (lem_FMsnm_ch_5 V w)
    refine ⟨fun ⟨hw, h1, h2⟩ ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := hreg.mp hw
      rw [hchain k i] at h1
      rw [hchain (k + 1) i] at h2
      congr 1; omega
    · rintro rfl
      refine ⟨hreg.mpr ⟨k + 1, rfl⟩, (hchain k (k + 1)).mpr (le_refl _), ?_⟩
      rw [hchain (k + 1) (k + 1)]
      omega

private lemma aNode_psi_sets {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (pA i : ℕ)
    (hi : ChagrovWorld.aNode i ∈ V pA) (hmin : ∀ j < i, ChagrovWorld.aNode j ∉ V pA) :
    (psiA pA).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V = {.aNode i} ∧
      (psiAPlus pA).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V = {.aNode (i + 1)} := by
  have hrel_a : ∀ (m : ℕ) (v : ChagrovWorld M c₀),
      (.aNode m, v) ∈ chagrovRel M c₀ ↔ ∃ j < m, v = .aNode j := by
    intro m v
    refine ⟨fun h ↦ ?_, by rintro ⟨j, hj, rfl⟩; exact chagrovRel_aNode_aNode_iff.mpr hj⟩
    cases v with
    | aNode j => exact ⟨j, chagrovRel_aNode_aNode_iff.mp h, rfl⟩
    | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime =>
      rw [mem_chagrovRel_iff] at h
      rcases h with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
        ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
  have hreg : ∀ x, phiAReg.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔
      ∃ m, x = .aNode m := fun x ↦ chagrov_satisfies_iff.symm.trans (lem_FMsnm_ch_4 V x)
  constructor
  · ext x
    rw [Formula.mem_kripkeTruthSet_iff, Set.mem_singleton_iff, psiA_def,
      Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_neg,
      Formula.kripkeSatisfies_var, Formula.kripkeSatisfies_futDia, tenseRel_zero, hreg]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨m, rfl⟩, hm, hno⟩
      have hle : i ≤ m := by
        by_contra hlt
        exact hmin m (not_le.mp hlt) hm
      have hge : m ≤ i := by
        by_contra hlt
        exact hno ⟨.aNode i, chagrovRel_aNode_aNode_iff.mpr (not_le.mp hlt), hi⟩
      congr 1; omega
    · rintro rfl
      refine ⟨⟨i, rfl⟩, hi, fun ⟨v, hv_rel, hv⟩ ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := (hrel_a i v).mp hv_rel
      exact hmin j hj hv
  · ext x
    simp only [Formula.mem_kripkeTruthSet_iff, Set.mem_singleton_iff, psiAPlus_def,
      Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_futDia,
      Formula.kripkeSatisfies_var, tenseRel_zero, hreg]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨m, rfl⟩, ⟨v, hv_rel, hv⟩, hno⟩
      obtain ⟨j, hj, rfl⟩ := (hrel_a m v).mp hv_rel
      have hij : i ≤ j := by
        by_contra hlt
        exact hmin j (not_le.mp hlt) hv
      have hle : m ≤ i + 1 := by
        by_contra hgt
        apply hno
        refine ⟨.aNode (i + 1), chagrovRel_aNode_aNode_iff.mpr (not_le.mp hgt),
          .aNode i, chagrovRel_aNode_aNode_iff.mpr (Nat.lt_succ_self i), hi⟩
      congr 1; omega
    · rintro rfl
      refine ⟨⟨i + 1, rfl⟩, ⟨.aNode i, chagrovRel_aNode_aNode_iff.mpr (Nat.lt_succ_self i), hi⟩, ?_⟩
      rintro ⟨v, hv_rel, u, hu_rel, hu⟩
      obtain ⟨j, hj, rfl⟩ := (hrel_a (i + 1) v).mp hv_rel
      obtain ⟨k, hk, rfl⟩ := (hrel_a j u).mp hu_rel
      exact hmin k (by omega) hu

private lemma bNode_psi_sets {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (pB i : ℕ)
    (hi : ChagrovWorld.bNode i ∈ V pB) (hmin : ∀ j < i, ChagrovWorld.bNode j ∉ V pB) :
    (psiB pB).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V = {.bNode i} ∧
      (psiBPlus pB).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V = {.bNode (i + 1)} := by
  have hrel_b : ∀ (m : ℕ) (v : ChagrovWorld M c₀),
      (.bNode m, v) ∈ chagrovRel M c₀ ↔ ∃ j < m, v = .bNode j := by
    intro m v
    refine ⟨fun h ↦ ?_, by rintro ⟨j, hj, rfl⟩; exact chagrovRel_bNode_bNode_iff.mpr hj⟩
    cases v with
    | bNode j => exact ⟨j, chagrovRel_bNode_bNode_iff.mp h, rfl⟩
    | cfg | cNode | aNode | aPrime | bPrime | bDoublePrime =>
      rw [mem_chagrovRel_iff] at h
      rcases h with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
        ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
  have hreg : ∀ x, phiBReg.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔
      ∃ m, x = .bNode m := fun x ↦ chagrov_satisfies_iff.symm.trans (lem_FMsnm_ch_5 V x)
  constructor
  · ext x
    rw [Formula.mem_kripkeTruthSet_iff, Set.mem_singleton_iff, psiB_def,
      Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_neg,
      Formula.kripkeSatisfies_var, Formula.kripkeSatisfies_futDia, tenseRel_zero, hreg]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨m, rfl⟩, hm, hno⟩
      have hle : i ≤ m := by
        by_contra hlt
        exact hmin m (not_le.mp hlt) hm
      have hge : m ≤ i := by
        by_contra hlt
        exact hno ⟨.bNode i, chagrovRel_bNode_bNode_iff.mpr (not_le.mp hlt), hi⟩
      congr 1; omega
    · rintro rfl
      refine ⟨⟨i, rfl⟩, hi, fun ⟨v, hv_rel, hv⟩ ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := (hrel_b i v).mp hv_rel
      exact hmin j hj hv
  · ext x
    simp only [Formula.mem_kripkeTruthSet_iff, Set.mem_singleton_iff, psiBPlus_def,
      Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_futDia,
      Formula.kripkeSatisfies_var, tenseRel_zero, hreg]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨m, rfl⟩, ⟨v, hv_rel, hv⟩, hno⟩
      obtain ⟨j, hj, rfl⟩ := (hrel_b m v).mp hv_rel
      have hij : i ≤ j := by
        by_contra hlt
        exact hmin j (not_le.mp hlt) hv
      have hle : m ≤ i + 1 := by
        by_contra hgt
        apply hno
        refine ⟨.bNode (i + 1), chagrovRel_bNode_bNode_iff.mpr (not_le.mp hgt),
          .bNode i, chagrovRel_bNode_bNode_iff.mpr (Nat.lt_succ_self i), hi⟩
      congr 1; omega
    · rintro rfl
      refine ⟨⟨i + 1, rfl⟩, ⟨.bNode i, chagrovRel_bNode_bNode_iff.mpr (Nat.lt_succ_self i), hi⟩, ?_⟩
      rintro ⟨v, hv_rel, u, hu_rel, hu⟩
      obtain ⟨j, hj, rfl⟩ := (hrel_b (i + 1) v).mp hv_rel
      obtain ⟨k, hk, rfl⟩ := (hrel_b j u).mp hu_rel
      exact hmin k (by omega) hu

/-- Lemma `lem:FMsnm-ch` (6) (`main.tex`, Section 3):
$\mathfrak{F}, V, w \models \psi_A \iff \exists i \in \omega,\;
V(\psi_A) = \{a_i\} = \{w\} \land V(\psi_A^+) = \{a_{i+1}\}$. -/
theorem lem_FMsnm_ch_6 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) (pA : ℕ) :
    (chagrovFrame M c₀).Satisfies V w (psiA pA) ↔
      ∃ i : ℕ,
        (psiA pA).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.aNode i} ∧
        ({.aNode i} : Set (ChagrovWorld M c₀)) = {w} ∧
        (psiAPlus pA).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.aNode (i + 1)} := by
  refine ⟨fun hsat ↦ ?_, fun ⟨i, hs1, hsw, _⟩ ↦ ?_⟩
  · have hw' := chagrov_satisfies_iff.mp hsat
    rw [psiA_def, Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_var,
      Formula.kripkeSatisfies_futDia, tenseRel_zero] at hw'
    obtain ⟨i, rfl⟩ := (lem_FMsnm_ch_4 V w).mp (chagrov_satisfies_iff.mpr hw'.1)
    have hmin : ∀ j < i, ChagrovWorld.aNode j ∉ V pA := fun j hj hmem ↦
      hw'.2.2 ⟨.aNode j, chagrovRel_aNode_aNode_iff.mpr hj, hmem⟩
    obtain ⟨hs1, hs2⟩ := aNode_psi_sets V pA i hw'.2.1 hmin
    exact ⟨i, hs1, rfl, hs2⟩
  · have hs1' : (psiA pA).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V = {.aNode i} := hs1
    have hmem : w ∈ (psiA pA).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V := by
      rw [hs1', hsw]; exact Set.mem_singleton w
    exact chagrov_satisfies_iff.mpr (Formula.mem_kripkeTruthSet_iff.mp hmem)

/-- Lemma `lem:FMsnm-ch` (7) (`main.tex`, Section 3):
$\mathfrak{F}, V, w \models \psi_A^+ \iff \exists i \in \omega,\;
V(\psi_A) = \{a_i\} \land V(\psi_A^+) = \{a_{i+1}\} = \{w\}$. -/
theorem lem_FMsnm_ch_7 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) (pA : ℕ) :
    (chagrovFrame M c₀).Satisfies V w (psiAPlus pA) ↔
      ∃ i : ℕ,
        (psiA pA).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.aNode i} ∧
        (psiAPlus pA).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.aNode (i + 1)} ∧
        ({.aNode (i + 1)} : Set (ChagrovWorld M c₀)) = {w} := by
  classical
  refine ⟨fun hsat ↦ ?_, fun ⟨i, _, hs2, hsw⟩ ↦ ?_⟩
  · have hw' := chagrov_satisfies_iff.mp hsat
    rw [psiAPlus_def] at hw'
    simp only [Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_futDia,
      Formula.kripkeSatisfies_var, tenseRel_zero] at hw'
    obtain ⟨m, rfl⟩ := (lem_FMsnm_ch_4 V w).mp (chagrov_satisfies_iff.mpr hw'.1)
    obtain ⟨v, hv_rel, hv⟩ := hw'.2.1
    have hex : ∃ j : ℕ, ChagrovWorld.aNode j ∈ V pA := by
      cases v with
      | aNode j => exact ⟨j, hv⟩
      | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime =>
        rw [mem_chagrovRel_iff] at hv_rel
        rcases hv_rel with ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
          ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ |
          ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          cases hx; cases hy
    let i := Nat.find hex
    have hi : ChagrovWorld.aNode i ∈ V pA := Nat.find_spec hex
    have hmin : ∀ j < i, ChagrovWorld.aNode j ∉ V pA := fun j hj ↦ Nat.find_min hex hj
    obtain ⟨hs1, hs2⟩ := aNode_psi_sets V pA i hi hmin
    have hwm : ChagrovWorld.aNode m ∈
        (psiAPlus pA).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V :=
      Formula.mem_kripkeTruthSet_iff.mpr (chagrov_satisfies_iff.mp hsat)
    rw [hs2, Set.mem_singleton_iff] at hwm
    exact ⟨i, hs1, hs2, by rw [hwm]⟩
  · have hs2' : (psiAPlus pA).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V =
        {.aNode (i + 1)} := hs2
    have hmem : w ∈ (psiAPlus pA).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V := by
      rw [hs2', hsw]; exact Set.mem_singleton w
    exact chagrov_satisfies_iff.mpr (Formula.mem_kripkeTruthSet_iff.mp hmem)

/-- Lemma `lem:FMsnm-ch` (8) (`main.tex`, Section 3):
$\mathfrak{F}, V, w \models \psi_B \iff \exists i \in \omega,\;
V(\psi_B) = \{b_i\} = \{w\} \land V(\psi_B^+) = \{b_{i+1}\}$. -/
theorem lem_FMsnm_ch_8 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) (pB : ℕ) :
    (chagrovFrame M c₀).Satisfies V w (psiB pB) ↔
      ∃ i : ℕ,
        (psiB pB).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.bNode i} ∧
        ({.bNode i} : Set (ChagrovWorld M c₀)) = {w} ∧
        (psiBPlus pB).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.bNode (i + 1)} := by
  refine ⟨fun hsat ↦ ?_, fun ⟨i, hs1, hsw, _⟩ ↦ ?_⟩
  · have hw' := chagrov_satisfies_iff.mp hsat
    rw [psiB_def, Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_var,
      Formula.kripkeSatisfies_futDia, tenseRel_zero] at hw'
    obtain ⟨i, rfl⟩ := (lem_FMsnm_ch_5 V w).mp (chagrov_satisfies_iff.mpr hw'.1)
    have hmin : ∀ j < i, ChagrovWorld.bNode j ∉ V pB := fun j hj hmem ↦
      hw'.2.2 ⟨.bNode j, chagrovRel_bNode_bNode_iff.mpr hj, hmem⟩
    obtain ⟨hs1, hs2⟩ := bNode_psi_sets V pB i hw'.2.1 hmin
    exact ⟨i, hs1, rfl, hs2⟩
  · have hs1' : (psiB pB).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V = {.bNode i} := hs1
    have hmem : w ∈ (psiB pB).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V := by
      rw [hs1', hsw]; exact Set.mem_singleton w
    exact chagrov_satisfies_iff.mpr (Formula.mem_kripkeTruthSet_iff.mp hmem)

/-- Lemma `lem:FMsnm-ch` (9) (`main.tex`, Section 3):
$\mathfrak{F}, V, w \models \psi_B^+ \iff \exists i \in \omega,\;
V(\psi_B) = \{b_i\} \land V(\psi_B^+) = \{b_{i+1}\} = \{w\}$. -/
theorem lem_FMsnm_ch_9 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) (pB : ℕ) :
    (chagrovFrame M c₀).Satisfies V w (psiBPlus pB) ↔
      ∃ i : ℕ,
        (psiB pB).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.bNode i} ∧
        (psiBPlus pB).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.bNode (i + 1)} ∧
        ({.bNode (i + 1)} : Set (ChagrovWorld M c₀)) = {w} := by
  classical
  refine ⟨fun hsat ↦ ?_, fun ⟨i, _, hs2, hsw⟩ ↦ ?_⟩
  · have hw' := chagrov_satisfies_iff.mp hsat
    rw [psiBPlus_def] at hw'
    simp only [Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_futDia,
      Formula.kripkeSatisfies_var, tenseRel_zero] at hw'
    obtain ⟨m, rfl⟩ := (lem_FMsnm_ch_5 V w).mp (chagrov_satisfies_iff.mpr hw'.1)
    obtain ⟨v, hv_rel, hv⟩ := hw'.2.1
    have hex : ∃ j : ℕ, ChagrovWorld.bNode j ∈ V pB := by
      cases v with
      | bNode j => exact ⟨j, hv⟩
      | cfg | cNode | aNode | aPrime | bPrime | bDoublePrime =>
        rw [mem_chagrovRel_iff] at hv_rel
        rcases hv_rel with ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
          ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ |
          ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          cases hx; cases hy
    let i := Nat.find hex
    have hi : ChagrovWorld.bNode i ∈ V pB := Nat.find_spec hex
    have hmin : ∀ j < i, ChagrovWorld.bNode j ∉ V pB := fun j hj ↦ Nat.find_min hex hj
    obtain ⟨hs1, hs2⟩ := bNode_psi_sets V pB i hi hmin
    have hwm : ChagrovWorld.bNode m ∈
        (psiBPlus pB).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V :=
      Formula.mem_kripkeTruthSet_iff.mpr (chagrov_satisfies_iff.mp hsat)
    rw [hs2, Set.mem_singleton_iff] at hwm
    exact ⟨i, hs1, hs2, by rw [hwm]⟩
  · have hs2' : (psiBPlus pB).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V =
        {.bNode (i + 1)} := hs2
    have hmem : w ∈ (psiBPlus pB).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V := by
      rw [hs2', hsw]; exact Set.mem_singleton w
    exact chagrov_satisfies_iff.mpr (Formula.mem_kripkeTruthSet_iff.mp hmem)

/-- Lemma `lem:FMsnm-ch` (10) (`main.tex`, Section 3): if $V(\pi) = \{a_k\}$ and $V(\kappa) =
\{b_l\}$, then $\mathfrak{F}, V, w \models \sigma(t, \pi, \kappa)$ iff $w = \langle t, k, l
\rangle$ in $\mathfrak{F}$. -/
theorem lem_FMsnm_ch_10 {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) (t : Fin t₀) (k l : ℕ)
    {π κ : Formula (Fin 2) ℕ}
    (hπ : π.kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.aNode k})
    (hκ : κ.kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.bNode l}) :
    (chagrovFrame M c₀).Satisfies V w (sigma t.1 π κ) ↔
      ∃ hc : M.Reachable c₀ ⟨t, k, l⟩, w = .cfg ⟨t, k, l⟩ hc := by
  have hπ' : π.kripkeTruthSet (tenseRel (chagrovRel M c₀)) V = {.aNode k} := hπ
  have hκ' : κ.kripkeTruthSet (tenseRel (chagrovRel M c₀)) V = {.bNode l} := hκ
  have hpi : ∀ x, π.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .aNode k :=
    fun x ↦ by rw [← Formula.mem_kripkeTruthSet_iff, hπ', Set.mem_singleton_iff]
  have hkap : ∀ x, κ.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .bNode l :=
    fun x ↦ by rw [← Formula.mem_kripkeTruthSet_iff, hκ', Set.mem_singleton_iff]
  have hc : ∀ m x, (phiC m).KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .cNode m :=
    fun m x ↦ chagrov_satisfies_iff.symm.trans (lem_FMsnm_ch_1 V x m)
  have hc0 : ∀ x, phiC0.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V x ↔ x = .cNode 0 :=
    hc 0
  rw [chagrov_satisfies_iff, sigma_def]
  simp only [Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_futDia,
    Formula.kripkeSatisfies_futBox, Formula.kripkeSatisfies_neg, tenseRel_zero, hc, hc0, hpi, hkap,
    exists_eq_right]
  refine ⟨fun ⟨hct, hnct, hpak, hnpa, hpbl, hnpb⟩ ↦ ?_, ?_⟩
  · have hcfg : ∃ c hc, w = .cfg c hc := by
      cases w with
      | cfg c hc => exact ⟨c, hc, rfl⟩
      | cNode i =>
        rw [mem_chagrovRel_iff] at hpak
        rcases hpak with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      | aNode i =>
        rw [mem_chagrovRel_iff] at hct
        rcases hct with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      | bNode i =>
        rw [mem_chagrovRel_iff] at hct
        rcases hct with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      | aPrime =>
        rw [mem_chagrovRel_iff] at hct
        rcases hct with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      | bPrime =>
        rw [mem_chagrovRel_iff] at hct
        rcases hct with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      | bDoublePrime =>
        rw [mem_chagrovRel_iff] at hct
        rcases hct with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    obtain ⟨⟨st, r₁, r₂⟩, hc_reach, rfl⟩ := hcfg
    have hst1 : t.1 ≤ st.1 := chagrovRel_cfg_cNode_iff.mp hct
    have hst2 : ¬ (t.1 + 1 ≤ st.1) := fun h ↦
      hnct (.cNode (t.1 + 1)) (chagrovRel_cfg_cNode_iff.mpr h) rfl
    have hst : st = t := Fin.ext (by omega)
    have hr1_le : k ≤ r₁ := chagrovRel_cfg_aNode_iff.mp hpak
    have hr1_ge : ¬ (k + 1 ≤ r₁) := fun h ↦ by
      refine hnpa (.aNode (k + 1)) (chagrovRel_cfg_aNode_iff.mpr h)
        ⟨chagrovRel_aNode_aNode_iff.mpr (Nat.lt_succ_self k), fun u hu heq ↦ ?_⟩
      subst heq
      rw [mem_chagrovRel_iff] at hu
      rcases hu with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
        ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
    have hr₁ : r₁ = k := by omega
    have hr2_le : l ≤ r₂ := chagrovRel_cfg_bNode_iff.mp hpbl
    have hr2_ge : ¬ (l + 1 ≤ r₂) := fun h ↦ by
      refine hnpb (.bNode (l + 1)) (chagrovRel_cfg_bNode_iff.mpr h)
        ⟨chagrovRel_bNode_bNode_iff.mpr (Nat.lt_succ_self l), fun u hu heq ↦ ?_⟩
      subst heq
      rw [mem_chagrovRel_iff] at hu
      rcases hu with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
        ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
    have hr₂ : r₂ = l := by omega
    subst hst hr₁ hr₂
    exact ⟨hc_reach, rfl⟩
  · rintro ⟨hc_reach, rfl⟩
    refine ⟨chagrovRel_cfg_cNode_iff.mpr (le_refl _), fun y hy heq ↦ ?_,
      chagrovRel_cfg_aNode_iff.mpr (le_refl _), fun y hy ⟨hyak, hnotc⟩ ↦ ?_,
      chagrovRel_cfg_bNode_iff.mpr (le_refl _), fun y hy ⟨hybl, hnotc⟩ ↦ ?_⟩
    · subst heq
      have hlt : t.1 + 1 ≤ t.1 := chagrovRel_cfg_cNode_iff.mp hy
      omega
    · cases y with
      | cfg c hc => exact hnotc (.cNode 0) (chagrovRel_cfg_cNode_iff.mpr (Nat.zero_le _)) rfl
      | cNode j =>
        rw [mem_chagrovRel_iff] at hyak
        rcases hyak with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
          ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ |
          ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
      | aNode j =>
        have hj : j ≤ k := chagrovRel_cfg_aNode_iff.mp hy
        have hlt : k < j := chagrovRel_aNode_aNode_iff.mp hyak
        omega
      | bNode j =>
        rw [mem_chagrovRel_iff] at hyak
        rcases hyak with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
          ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
          ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
      | aPrime | bPrime | bDoublePrime =>
        rw [mem_chagrovRel_iff] at hy
        rcases hy with ⟨_, _, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ |
          ⟨_, _, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ |
          ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
    · cases y with
      | cfg c hc => exact hnotc (.cNode 0) (chagrovRel_cfg_cNode_iff.mpr (Nat.zero_le _)) rfl
      | cNode j =>
        rw [mem_chagrovRel_iff] at hybl
        rcases hybl with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
          ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ |
          ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
      | aNode j =>
        rw [mem_chagrovRel_iff] at hybl
        rcases hybl with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, _, h', _⟩ |
          ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, _, h', _⟩ | ⟨_, _, h', _⟩ |
          ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
      | bNode j =>
        have hj : j ≤ l := chagrovRel_cfg_bNode_iff.mp hy
        have hlt : l < j := chagrovRel_bNode_bNode_iff.mp hybl
        omega
      | aPrime | bPrime | bDoublePrime =>
        rw [mem_chagrovRel_iff] at hy
        rcases hy with ⟨_, _, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ |
          ⟨_, _, _, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ |
          ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'

end LemmaFMsnmCh

end Papers.arxiv_2606_31863
