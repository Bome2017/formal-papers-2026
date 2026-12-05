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

public import Papers.arxiv_2606_31863.EncodingFormulas

import Mathlib.Data.Finset.Max

/-!
# Encoding Two-Register Minsky Machine Computations in Tense Logics

This module formalizes the fresh variables `pA`, `pB` (and `p0`, `q0` reserved for $\phi_0$),
the instruction-encoding axioms $AxI$ (`axInstr`) and machine axiom $AxM$ (`axM`), Lemma
`lem:AxM-works` (reachability in $\mathcal{M}$ induces derivable implications in $\mathbf{K4}_t
\oplus AxM$), and Lemma `lem:FMsnm-validates-AxM` ($\mathfrak{F}(\mathcal{M}, c_0) \models AxM$).

## Main declarations

- `freshBase`, `pA`, `pB`, `p0`, `q0`: canonical fresh variable indices disjoint from $\alpha$.
- `cfgFormula`, `axInstr`, `axM`: configuration state formula $\neg\alpha \land \Delta^{\le 5}
  \sigma(\dots)$, instruction axioms $AxI$, and machine axiom $AxM$.
- `lem_AxM_works`: Lemma `lem:AxM-works` (`main.tex`, Section 3).
- `lem_FMsnm_validates_AxM`: Lemma `lem:FMsnm-validates-AxM` (`main.tex`, Section 3).
-/

public section

namespace Papers.arxiv_2606_31863

open MultiModal Minsky

section FreshVariables

/-- Strict upper bound above all propositional variable indices appearing in `α`. -/
def freshBase (α : Formula (Fin 2) ℕ) : ℕ :=
  α.varsOf.sup id + 1

lemma freshBase_def (α : Formula (Fin 2) ℕ) :
    freshBase α = α.varsOf.sup id + 1 := by
  unfold freshBase; rfl

/-- Fresh variable $p_A$ for simulating the first register relative to `α`. -/
def pA (α : Formula (Fin 2) ℕ) : ℕ := freshBase α

lemma pA_def (α : Formula (Fin 2) ℕ) : pA α = freshBase α := by unfold pA; rfl

/-- Fresh variable $p_B$ for simulating the second register relative to `α`. -/
def pB (α : Formula (Fin 2) ℕ) : ℕ := freshBase α + 1

lemma pB_def (α : Formula (Fin 2) ℕ) : pB α = freshBase α + 1 := by unfold pB; rfl

/-- Fresh variable $p$ for $\phi_0$, disjoint from `α` and `axM`. -/
def p0 (α : Formula (Fin 2) ℕ) : ℕ := freshBase α + 2

lemma p0_def (α : Formula (Fin 2) ℕ) : p0 α = freshBase α + 2 := by unfold p0; rfl

/-- Fresh variable $q$ for $\phi_0$, disjoint from `α`, `axM`, and `p0 α`. -/
def q0 (α : Formula (Fin 2) ℕ) : ℕ := freshBase α + 3

lemma q0_def (α : Formula (Fin 2) ℕ) : q0 α = freshBase α + 3 := by unfold q0; rfl

lemma lt_freshBase_of_mem_varsOf {α : Formula (Fin 2) ℕ} {v : ℕ} (hv : v ∈ α.varsOf) :
    v < freshBase α :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)

lemma pA_notMem_varsOf (α : Formula (Fin 2) ℕ) : pA α ∉ α.varsOf := fun h ↦
  by have := lt_freshBase_of_mem_varsOf h; rw [pA_def] at *; omega

lemma pB_notMem_varsOf (α : Formula (Fin 2) ℕ) : pB α ∉ α.varsOf := fun h ↦
  by have := lt_freshBase_of_mem_varsOf h; rw [pB_def] at *; omega

lemma p0_notMem_varsOf (α : Formula (Fin 2) ℕ) : p0 α ∉ α.varsOf := fun h ↦
  by have := lt_freshBase_of_mem_varsOf h; rw [p0_def] at *; omega

lemma q0_notMem_varsOf (α : Formula (Fin 2) ℕ) : q0 α ∉ α.varsOf := fun h ↦
  by have := lt_freshBase_of_mem_varsOf h; rw [q0_def] at *; omega

lemma pA_ne_pB (α : Formula (Fin 2) ℕ) : pA α ≠ pB α := by
  rw [pA_def, pB_def]; omega

lemma p0_ne_q0 (α : Formula (Fin 2) ℕ) : p0 α ≠ q0 α := by
  rw [p0_def, q0_def]; omega

end FreshVariables

section InstructionAxioms

/-- State-encoding formula $\neg\alpha \land \Delta^{\le 5}\sigma(t, \pi, \kappa)$. -/
def cfgFormula (α : Formula (Fin 2) ℕ) (t : ℕ) (π κ : Formula (Fin 2) ℕ) :
    Formula (Fin 2) ℕ :=
  α.neg.and (Formula.deltaIter 5 (sigma t π κ))

lemma cfgFormula_def (α : Formula (Fin 2) ℕ) (t : ℕ) (π κ : Formula (Fin 2) ℕ) :
    cfgFormula α t π κ = α.neg.and (Formula.deltaIter 5 (sigma t π κ)) := by
  unfold cfgFormula; rfl

/-- Instruction axiom $AxI$ associated with a Minsky instruction `I` at state `t`
(`main.tex`, Section 3). -/
def axInstr {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (t : ℕ) :
    Instruction (Fin t₀) → Formula (Fin 2) ℕ
  | .incLeft t' =>
      (cfgFormula α t (psiA (pA α)) (psiB (pB α))).imp
        (cfgFormula α t'.1 (psiAPlus (pA α)) (psiB (pB α)))
  | .incRight t' =>
      (cfgFormula α t (psiA (pA α)) (psiB (pB α))).imp
        (cfgFormula α t'.1 (psiA (pA α)) (psiBPlus (pB α)))
  | .decLeft p z =>
      ((cfgFormula α t (psiAPlus (pA α)) (psiB (pB α))).imp
        (cfgFormula α p.1 (psiA (pA α)) (psiB (pB α)))).and
      ((cfgFormula α t phiA0 (psiB (pB α))).imp
        (cfgFormula α z.1 phiA0 (psiB (pB α))))
  | .decRight p z =>
      ((cfgFormula α t (psiA (pA α)) (psiBPlus (pB α))).imp
        (cfgFormula α p.1 (psiA (pA α)) (psiB (pB α)))).and
      ((cfgFormula α t (psiA (pA α)) phiB0).imp
        (cfgFormula α z.1 (psiA (pA α)) phiB0))

lemma axInstr_incLeft {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (t : ℕ) (t' : Fin t₀) :
    axInstr α t (.incLeft t') =
      (cfgFormula α t (psiA (pA α)) (psiB (pB α))).imp
        (cfgFormula α t'.1 (psiAPlus (pA α)) (psiB (pB α))) := by
  rw [axInstr]

lemma axInstr_incRight {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (t : ℕ) (t' : Fin t₀) :
    axInstr α t (.incRight t') =
      (cfgFormula α t (psiA (pA α)) (psiB (pB α))).imp
        (cfgFormula α t'.1 (psiA (pA α)) (psiBPlus (pB α))) := by
  rw [axInstr]

lemma axInstr_decLeft {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (t : ℕ) (p z : Fin t₀) :
    axInstr α t (.decLeft p z) =
      ((cfgFormula α t (psiAPlus (pA α)) (psiB (pB α))).imp
        (cfgFormula α p.1 (psiA (pA α)) (psiB (pB α)))).and
      ((cfgFormula α t phiA0 (psiB (pB α))).imp
        (cfgFormula α z.1 phiA0 (psiB (pB α)))) := by
  rw [axInstr]

lemma axInstr_decRight {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (t : ℕ) (p z : Fin t₀) :
    axInstr α t (.decRight p z) =
      ((cfgFormula α t (psiA (pA α)) (psiBPlus (pB α))).imp
        (cfgFormula α p.1 (psiA (pA α)) (psiB (pB α)))).and
      ((cfgFormula α t (psiA (pA α)) phiB0).imp
        (cfgFormula α z.1 (psiA (pA α)) phiB0)) := by
  rw [axInstr]

/-- Finite conjunction $AxM \coloneqq \bigwedge_{I \in \mathcal{M}} AxI$ encoding the transition
function of `M` (`main.tex`, Section 3). -/
def axM {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀)) : Formula (Fin 2) ℕ :=
  Formula.conjList ((List.finRange t₀).filterMap fun t ↦ (M.trans t).map (axInstr α t.1))

lemma axM_def {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀)) :
    axM α M = Formula.conjList
      ((List.finRange t₀).filterMap fun t ↦ (M.trans t).map (axInstr α t.1)) := by
  unfold axM; rfl

private lemma varsOf_cfgFormula (α : Formula (Fin 2) ℕ) (t : ℕ) (π κ : Formula (Fin 2) ℕ) :
    (cfgFormula α t π κ).varsOf = α.varsOf ∪ (π.varsOf ∪ κ.varsOf) := by
  simp [cfgFormula_def]

private lemma lt_p0_of_mem_varsOf_axInstr {t₀ : ℕ} {α : Formula (Fin 2) ℕ} {t : ℕ}
    {I : Instruction (Fin t₀)} {v : ℕ} (hv : v ∈ (axInstr α t I).varsOf) :
    v < p0 α := by
  have hb : ∀ u ∈ α.varsOf, u < p0 α := fun u hu ↦
    Nat.lt_trans (lt_freshBase_of_mem_varsOf hu) (by rw [p0_def]; omega)
  have hpA : pA α < p0 α := by rw [pA_def, p0_def]; omega
  have hpB : pB α < p0 α := by rw [pB_def, p0_def]; omega
  cases I with
  | incLeft t' =>
    rw [axInstr_incLeft, Formula.varsOf_imp, varsOf_cfgFormula, varsOf_cfgFormula] at hv
    simp only [varsOf_psiA, varsOf_psiAPlus, varsOf_psiB, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with (h | rfl | rfl) | (h | rfl | rfl) <;>
      first | exact hb _ h | exact hpA | exact hpB
  | incRight t' =>
    rw [axInstr_incRight, Formula.varsOf_imp, varsOf_cfgFormula, varsOf_cfgFormula] at hv
    simp only [varsOf_psiA, varsOf_psiB, varsOf_psiBPlus, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with (h | rfl | rfl) | (h | rfl | rfl) <;>
      first | exact hb _ h | exact hpA | exact hpB
  | decLeft p z =>
    rw [axInstr_decLeft, Formula.varsOf_and, Formula.varsOf_imp, Formula.varsOf_imp,
      varsOf_cfgFormula, varsOf_cfgFormula, varsOf_cfgFormula, varsOf_cfgFormula] at hv
    simp only [varsOf_psiA, varsOf_psiAPlus, varsOf_psiB, varsOf_phiA0, Finset.empty_union,
      Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with ((h | rfl | rfl) | (h | rfl | rfl)) | ((h | rfl) | (h | rfl)) <;>
      first | exact hb _ h | exact hpA | exact hpB
  | decRight p z =>
    rw [axInstr_decRight, Formula.varsOf_and, Formula.varsOf_imp, Formula.varsOf_imp,
      varsOf_cfgFormula, varsOf_cfgFormula, varsOf_cfgFormula, varsOf_cfgFormula] at hv
    simp only [varsOf_psiA, varsOf_psiB, varsOf_psiBPlus, varsOf_phiB0, Finset.union_empty,
      Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with ((h | rfl | rfl) | (h | rfl | rfl)) | ((h | rfl) | (h | rfl)) <;>
      first | exact hb _ h | exact hpA | exact hpB

private lemma mem_varsOf_conjList_iff {I P : Type*} [DecidableEq P]
    {l : List (Formula I P)} {v : P} :
    v ∈ (Formula.conjList l).varsOf ↔ ∃ φ ∈ l, v ∈ φ.varsOf := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    simp only [Formula.conjList_cons, Formula.varsOf_and, Finset.mem_union, ih, List.mem_cons]
    exact ⟨by rintro (h | ⟨ψ, hψ, hv⟩); exacts [⟨φ, Or.inl rfl, h⟩, ⟨ψ, Or.inr hψ, hv⟩],
      by rintro ⟨ψ, rfl | hψ, hv⟩; exacts [Or.inl hv, Or.inr ⟨ψ, hψ, hv⟩]⟩

lemma p0_notMem_varsOf_axM {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀)) :
    p0 α ∉ (axM α M).varsOf := by
  rw [axM_def, mem_varsOf_conjList_iff]
  rintro ⟨φ, hφ, hv⟩
  rw [List.mem_filterMap] at hφ
  rcases hφ with ⟨t, _, hmap⟩
  cases ht : M.trans t with
  | none => simp [ht] at hmap
  | some I =>
    simp only [ht, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    exact Nat.lt_irrefl _ (lt_p0_of_mem_varsOf_axInstr hv)

lemma q0_notMem_varsOf_axM {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀)) :
    q0 α ∉ (axM α M).varsOf := by
  rw [axM_def, mem_varsOf_conjList_iff]
  rintro ⟨φ, hφ, hv⟩
  rw [List.mem_filterMap] at hφ
  rcases hφ with ⟨t, _, hmap⟩
  cases ht : M.trans t with
  | none => simp [ht] at hmap
  | some I =>
    simp only [ht, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    have hlt : q0 α < p0 α := lt_p0_of_mem_varsOf_axInstr hv
    rw [p0_def, q0_def] at hlt
    omega

end InstructionAxioms

section LemmaAxMWorks

private lemma mem_of_conjList_mem {I P : Type*} {L : Set (Formula I P)} (hL : IsNormalLogic L) :
    ∀ {l : List (Formula I P)}, Formula.conjList l ∈ L → ∀ φ ∈ l, φ ∈ L
  | [], _, _, h => by cases h
  | _ :: tl, hconj, φ, hmem => by
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hL.mem_and_left hconj
    · exact mem_of_conjList_mem hL (hL.mem_and_right hconj) φ htl

private lemma mem_logicAdd_axInstr {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    {t : Fin t₀} {I : Instruction (Fin t₀)} (ht : M.trans t = some I) :
    axInstr α t.1 I ∈ logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (axM α M) := by
  have hL := isNormalLogic_logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (axM α M)
  have hax : axM α M ∈ logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (axM α M) :=
    subset_normalLogicClosure _ (Set.mem_insert _ _)
  refine mem_of_conjList_mem hL (by simpa [axM_def] using hax) _ ?_
  rw [List.mem_filterMap]
  exact ⟨t, List.mem_finRange t, by simp [ht]⟩

private lemma subst_cfgFormula {α : Formula (Fin 2) ℕ} {t : ℕ} {π κ : Formula (Fin 2) ℕ}
    {σ : ℕ → Formula (Fin 2) ℕ} :
    (cfgFormula α t π κ).subst σ =
      cfgFormula (α.subst σ) t (π.subst σ) (κ.subst σ) := by
  simp [cfgFormula_def]

private lemma mem_iff_cfgFormula {L : Set (Formula (Fin 2) ℕ)} (hL : IsNormalLogic L)
    (α : Formula (Fin 2) ℕ) (t : ℕ) {π₁ π₂ κ₁ κ₂ : Formula (Fin 2) ℕ}
    (hπ : π₁.iff π₂ ∈ L) (hκ : κ₁.iff κ₂ ∈ L) :
    (cfgFormula α t π₁ κ₁).iff (cfgFormula α t π₂ κ₂) ∈ L := by
  rw [cfgFormula_def, cfgFormula_def]
  exact hL.mem_iff_and (hL.mem_iff_refl α.neg)
    (hL.mem_iff_deltaIter 5 (IsNormalLogic.mem_iff_sigma hL t hπ hκ))

private lemma mem_of_iff_imp_iff {I P : Type*} {L : Set (Formula I P)}
    (hL : IsNormalLogic L) {A₁ A₂ B₁ B₂ : Formula I P}
    (hA : A₁.iff A₂ ∈ L) (hB : B₁.iff B₂ ∈ L) (h : A₁.imp B₁ ∈ L) : A₂.imp B₂ ∈ L :=
  hL.mp h (hL.mem_iff_left (hL.mem_iff_imp hA hB))

private def regSubst (α : Formula (Fin 2) ℕ) (χA χB : Formula (Fin 2) ℕ) (q : ℕ) :
    Formula (Fin 2) ℕ :=
  if q = pA α then χA else if q = pB α then χB else .var q

private lemma subst_eq_self_regSubst (α χA χB : Formula (Fin 2) ℕ) :
    α.subst (regSubst α χA χB) = α := by
  refine subst_eq_self_of_agree fun q hq ↦ ?_
  have h1 : q ≠ pA α := fun h ↦ pA_notMem_varsOf α (h ▸ hq)
  have h2 : q ≠ pB α := fun h ↦ pB_notMem_varsOf α (h ▸ hq)
  simp [regSubst, h1, h2]

private lemma regSubst_pA (α χA χB : Formula (Fin 2) ℕ) :
    regSubst α χA χB (pA α) = χA := by
  simp [regSubst]

private lemma regSubst_pB (α χA χB : Formula (Fin 2) ℕ) :
    regSubst α χA χB (pB α) = χB := by
  simp [regSubst, (pA_ne_pB α).symm]

private lemma subst_psiA_iff_phiA {L : Set (Formula (Fin 2) ℕ)} (hL : IsNormalLogic L)
    (hKt : logicKt ⊆ L) (α χB : Formula (Fin 2) ℕ) (k : ℕ) :
    ((psiA (pA α)).subst (regSubst α (Formula.diaIter k phiA0) χB)).iff (phiA k) ∈ L := by
  cases k with
  | zero =>
    exact hKt (subst_psiA_zero_iff_mem_logicKt (by simpa using regSubst_pA α phiA0 χB))
  | succ k =>
    rw [subst_psiA_succ k (regSubst_pA α (Formula.diaIter (k + 1) phiA0) χB)]
    exact hL.mem_iff_refl _

private lemma subst_psiB_iff_phiB {L : Set (Formula (Fin 2) ℕ)} (hL : IsNormalLogic L)
    (hKt : logicKt ⊆ L) (α χA : Formula (Fin 2) ℕ) (l : ℕ) :
    ((psiB (pB α)).subst (regSubst α χA (Formula.diaIter l phiB0))).iff (phiB l) ∈ L := by
  cases l with
  | zero =>
    exact hKt (subst_psiB_zero_iff_mem_logicKt (by simpa using regSubst_pB α χA phiB0))
  | succ l =>
    rw [subst_psiB_succ l (regSubst_pB α χA (Formula.diaIter (l + 1) phiB0))]
    exact hL.mem_iff_refl _

private lemma mem_logicAdd_axM_step {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    {c₁ c₂ : Config (Fin t₀)} (hstep : M.step c₁ = some c₂) :
    (cfgFormula α c₁.state.1 (phiA c₁.reg₁) (phiB c₁.reg₂)).imp
      (cfgFormula α c₂.state.1 (phiA c₂.reg₁) (phiB c₂.reg₂)) ∈
      logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (axM α M) := by
  let L : Set (Formula (Fin 2) ℕ) := logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (axM α M)
  have hL : IsNormalLogic L := isNormalLogic_logicAdd _ _
  have hKt : logicKt ⊆ L :=
    logicKt_subset_logicK4t.trans
      (fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _ h))
  rcases c₁ with ⟨t, k, l⟩
  rw [Machine.step_def] at hstep
  cases ht : M.trans t with
  | none => simp [ht] at hstep
  | some I =>
    rw [ht] at hstep
    have hax := mem_logicAdd_axInstr α M ht
    cases I with
    | incLeft t' =>
      simp only [Option.some.injEq] at hstep
      subst hstep
      rw [axInstr_incLeft] at hax
      have hsub := hL.subst_closed hax
        (regSubst α (Formula.diaIter k phiA0) (Formula.diaIter l phiB0))
      rw [Formula.subst_imp, subst_cfgFormula, subst_cfgFormula, subst_eq_self_regSubst] at hsub
      exact mem_of_iff_imp_iff hL
        (mem_iff_cfgFormula hL α t.1 (subst_psiA_iff_phiA hL hKt α _ k)
          (subst_psiB_iff_phiB hL hKt α _ l))
        (mem_iff_cfgFormula hL α t'.1
          (by rw [subst_psiAPlus k (regSubst_pA _ _ _)]; exact hL.mem_iff_refl _)
          (subst_psiB_iff_phiB hL hKt α _ l))
        hsub
    | incRight t' =>
      simp only [Option.some.injEq] at hstep
      subst hstep
      rw [axInstr_incRight] at hax
      have hsub := hL.subst_closed hax
        (regSubst α (Formula.diaIter k phiA0) (Formula.diaIter l phiB0))
      rw [Formula.subst_imp, subst_cfgFormula, subst_cfgFormula, subst_eq_self_regSubst] at hsub
      exact mem_of_iff_imp_iff hL
        (mem_iff_cfgFormula hL α t.1 (subst_psiA_iff_phiA hL hKt α _ k)
          (subst_psiB_iff_phiB hL hKt α _ l))
        (mem_iff_cfgFormula hL α t'.1
          (subst_psiA_iff_phiA hL hKt α _ k)
          (by rw [subst_psiBPlus l (regSubst_pB _ _ _)]; exact hL.mem_iff_refl _))
        hsub
    | decLeft p z =>
      rw [axInstr_decLeft] at hax
      cases k with
      | zero =>
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hsub := hL.subst_closed (hL.mem_and_right hax)
          (regSubst α phiA0 (Formula.diaIter l phiB0))
        rw [Formula.subst_imp, subst_cfgFormula, subst_cfgFormula, subst_eq_self_regSubst,
          subst_phiA0] at hsub
        rw [phiA_zero]
        exact mem_of_iff_imp_iff hL
          (mem_iff_cfgFormula hL α t.1 (hL.mem_iff_refl _)
            (subst_psiB_iff_phiB hL hKt α _ l))
          (mem_iff_cfgFormula hL α z.1 (hL.mem_iff_refl _)
            (subst_psiB_iff_phiB hL hKt α _ l))
          hsub
      | succ k' =>
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hsub := hL.subst_closed (hL.mem_and_left hax)
          (regSubst α (Formula.diaIter k' phiA0) (Formula.diaIter l phiB0))
        rw [Formula.subst_imp, subst_cfgFormula, subst_cfgFormula, subst_eq_self_regSubst] at hsub
        exact mem_of_iff_imp_iff hL
          (mem_iff_cfgFormula hL α t.1
            (by rw [subst_psiAPlus k' (regSubst_pA _ _ _)]; exact hL.mem_iff_refl _)
            (subst_psiB_iff_phiB hL hKt α _ l))
          (mem_iff_cfgFormula hL α p.1 (subst_psiA_iff_phiA hL hKt α _ k')
            (subst_psiB_iff_phiB hL hKt α _ l))
          hsub
    | decRight p z =>
      rw [axInstr_decRight] at hax
      cases l with
      | zero =>
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hsub := hL.subst_closed (hL.mem_and_right hax)
          (regSubst α (Formula.diaIter k phiA0) phiB0)
        rw [Formula.subst_imp, subst_cfgFormula, subst_cfgFormula, subst_eq_self_regSubst,
          subst_phiB0] at hsub
        rw [phiB_zero]
        exact mem_of_iff_imp_iff hL
          (mem_iff_cfgFormula hL α t.1 (subst_psiA_iff_phiA hL hKt α _ k)
            (hL.mem_iff_refl _))
          (mem_iff_cfgFormula hL α z.1 (subst_psiA_iff_phiA hL hKt α _ k)
            (hL.mem_iff_refl _))
          hsub
      | succ l' =>
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hsub := hL.subst_closed (hL.mem_and_left hax)
          (regSubst α (Formula.diaIter k phiA0) (Formula.diaIter l' phiB0))
        rw [Formula.subst_imp, subst_cfgFormula, subst_cfgFormula, subst_eq_self_regSubst] at hsub
        exact mem_of_iff_imp_iff hL
          (mem_iff_cfgFormula hL α t.1 (subst_psiA_iff_phiA hL hKt α _ k)
            (by rw [subst_psiBPlus l' (regSubst_pB _ _ _)]; exact hL.mem_iff_refl _))
          (mem_iff_cfgFormula hL α p.1 (subst_psiA_iff_phiA hL hKt α _ k)
            (subst_psiB_iff_phiB hL hKt α _ l'))
          hsub

/-- Lemma `lem:AxM-works` (`main.tex`, Section 3): if $c_0 \rightsquigarrow c$ in $\mathcal{M}$,
then $(\neg\alpha \land \Delta^{\le 5}\sigma(c_0)) \to (\neg\alpha \land \Delta^{\le 5}\sigma(c))
\in \mathbf{K4}_t \oplus AxM$. -/
theorem lem_AxM_works {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    {c₀ c : Config (Fin t₀)} (hreach : M.Reachable c₀ c) :
    (cfgFormula α c₀.state.1 (phiA c₀.reg₁) (phiB c₀.reg₂)).imp
      (cfgFormula α c.state.1 (phiA c.reg₁) (phiB c.reg₂)) ∈
      logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (axM α M) := by
  let L : Set (Formula (Fin 2) ℕ) := logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (axM α M)
  have hL : IsNormalLogic L := isNormalLogic_logicAdd _ _
  have hrefl : (cfgFormula α c.state.1 (phiA c.reg₁) (phiB c.reg₂)).imp
      (cfgFormula α c.state.1 (phiA c.reg₁) (phiB c.reg₂)) ∈ L :=
    hL.taut _ fun _ ↦ by
      simp only [Formula.propEval_imp]
      exact id
  refine hreach.head_induction
    (P := fun c₁ ↦ (cfgFormula α c₁.state.1 (phiA c₁.reg₁) (phiB c₁.reg₂)).imp
      (cfgFormula α c.state.1 (phiA c.reg₁) (phiB c.reg₂)) ∈ L) hrefl ?_
  intro c₁ c' hstep _ ih
  exact hL.mem_imp_trans (mem_logicAdd_axM_step α M hstep) ih

end LemmaAxMWorks

section LemmaFMsnmValidatesAxM

private lemma chagrov_satisfies_iff {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀} {φ : Formula (Fin 2) ℕ} :
    (chagrovFrame M c₀).Satisfies V w φ ↔
      φ.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V w :=
  TenseGeneralFrame.satisfies_iff

private lemma chagrov_satisfies_deltaIter {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {x : ChagrovWorld M c₀} {k : ℕ} {φ : Formula (Fin 2) ℕ} :
    (chagrovFrame M c₀).Satisfies V x (Formula.deltaIter k φ) ↔
      ∃ y : ChagrovWorld M c₀,
        (x, y) ∈ relPow (tenseSharp (chagrovRel M c₀)) k ∧ (chagrovFrame M c₀).Satisfies V y φ := by
  simp only [chagrov_satisfies_iff]
  exact Formula.kripkeSatisfies_deltaIter k φ

private lemma phiA0_truthSet {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) :
    phiA0.kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.aNode 0} := by
  ext (x : ChagrovWorld M c₀)
  change x ∈ phiA0.kripkeTruthSet (tenseRel (chagrovRel M c₀)) V ↔ x ∈ ({.aNode 0} : Set _)
  rw [Formula.mem_kripkeTruthSet_iff, Set.mem_singleton_iff, ← chagrov_satisfies_iff, ← phiA_zero]
  exact lem_FMsnm_ch_2 V x 0

private lemma phiB0_truthSet {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) :
    phiB0.kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.bNode 0} := by
  ext (x : ChagrovWorld M c₀)
  change x ∈ phiB0.kripkeTruthSet (tenseRel (chagrovRel M c₀)) V ↔ x ∈ ({.bNode 0} : Set _)
  rw [Formula.mem_kripkeTruthSet_iff, Set.mem_singleton_iff, ← chagrov_satisfies_iff, ← phiB_zero]
  exact lem_FMsnm_ch_3 V x 0

private lemma sigma_extract_left_right {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {u : ChagrovWorld M c₀} {t : ℕ}
    {π κ : Formula (Fin 2) ℕ}
    (hsat : (chagrovFrame M c₀).Satisfies V u (sigma t π κ)) :
    (∃ x, (chagrovFrame M c₀).Satisfies V x π) ∧
      (∃ y, (chagrovFrame M c₀).Satisfies V y κ) := by
  rw [chagrov_satisfies_iff, sigma_def] at hsat
  simp only [Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_futDia, tenseRel_zero] at hsat
  rcases hsat with ⟨_, _, ⟨x, _, hx⟩, _, ⟨y, _, hy⟩, _⟩
  exact ⟨⟨x, chagrov_satisfies_iff.mpr hx⟩, ⟨y, chagrov_satisfies_iff.mpr hy⟩⟩

private lemma sat_cfgFormula_step {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {α : Formula (Fin 2) ℕ} {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀}
    {t : Fin t₀} {k l : ℕ} {c' : Config (Fin t₀)}
    {π₂ κ₂ : Formula (Fin 2) ℕ}
    (hnα : ¬ (chagrovFrame M c₀).Satisfies V w α)
    (hreach : M.Reachable c₀ ⟨t, k, l⟩)
    (hstep : M.step ⟨t, k, l⟩ = some c')
    (hπ₂ : π₂.kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.aNode c'.reg₁})
    (hκ₂ : κ₂.kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.bNode c'.reg₂}) :
    (chagrovFrame M c₀).Satisfies V w (cfgFormula α c'.state.1 π₂ κ₂) := by
  have hreach' : M.Reachable c₀ c' := hreach.trans (Machine.Reachable.step hstep)
  have hsig : (chagrovFrame M c₀).Satisfies V (.cfg c' hreach')
      (sigma c'.state.1 π₂ κ₂) :=
    (lem_FMsnm_ch_10 V (.cfg c' hreach') c'.state c'.reg₁ c'.reg₂ hπ₂ hκ₂).mpr ⟨hreach', rfl⟩
  rw [chagrov_satisfies_iff, cfgFormula_def, Formula.kripkeSatisfies_and,
    Formula.kripkeSatisfies_neg, ← chagrov_satisfies_iff]
  refine ⟨hnα, chagrov_satisfies_iff.mp (chagrov_satisfies_deltaIter.mpr ?_)⟩
  exact ⟨.cfg c' hreach', chagrovFrame_relPow_tenseSharp_five M c₀ w (.cfg c' hreach'), hsig⟩

private lemma sat_cfgFormula_elim {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {α : Formula (Fin 2) ℕ} {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀}
    {t : ℕ} {π κ : Formula (Fin 2) ℕ}
    (h : (chagrovFrame M c₀).Satisfies V w (cfgFormula α t π κ)) :
    ¬ (chagrovFrame M c₀).Satisfies V w α ∧
      ∃ u : ChagrovWorld M c₀, (chagrovFrame M c₀).Satisfies V u (sigma t π κ) := by
  rw [chagrov_satisfies_iff, cfgFormula_def, Formula.kripkeSatisfies_and,
    Formula.kripkeSatisfies_neg, ← chagrov_satisfies_iff] at h
  have hd : (chagrovFrame M c₀).Satisfies V w (Formula.deltaIter 5 (sigma t π κ)) :=
    chagrov_satisfies_iff.mpr h.2
  rw [chagrov_satisfies_deltaIter] at hd
  obtain ⟨u, _, hu⟩ := hd
  exact ⟨h.1, u, hu⟩

private lemma valid_axInstr_on_chagrovFrame {t₀ : ℕ} (α : Formula (Fin 2) ℕ)
    (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀))
    {t : Fin t₀} {I : Instruction (Fin t₀)} (ht : M.trans t = some I) :
    (chagrovFrame M c₀).ValidOnFrame (axInstr α t.1 I) := by
  rw [TenseGeneralFrame.validOnFrame_iff]
  intro (V : ℕ → Set (ChagrovWorld M c₀)) _ (w : ChagrovWorld M c₀)
  cases I with
  | incLeft t' =>
    rw [chagrov_satisfies_iff, axInstr_incLeft, Formula.kripkeSatisfies_imp]
    intro hprem
    obtain ⟨hnα, u, hu⟩ := sat_cfgFormula_elim (chagrov_satisfies_iff.mpr hprem)
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := sigma_extract_left_right hu
    obtain ⟨k, hkA, _, hkAp⟩ := (lem_FMsnm_ch_6 V x (pA α)).mp hx
    obtain ⟨l, hlB, _, _⟩ := (lem_FMsnm_ch_8 V y (pB α)).mp hy
    obtain ⟨hreach, _⟩ := (lem_FMsnm_ch_10 V u t k l hkA hlB).mp hu
    exact chagrov_satisfies_iff.mp
      (sat_cfgFormula_step hnα hreach (Machine.step_of_trans_incLeft ht) hkAp hlB)
  | incRight t' =>
    rw [chagrov_satisfies_iff, axInstr_incRight, Formula.kripkeSatisfies_imp]
    intro hprem
    obtain ⟨hnα, u, hu⟩ := sat_cfgFormula_elim (chagrov_satisfies_iff.mpr hprem)
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := sigma_extract_left_right hu
    obtain ⟨k, hkA, _, _⟩ := (lem_FMsnm_ch_6 V x (pA α)).mp hx
    obtain ⟨l, hlB, _, hlBp⟩ := (lem_FMsnm_ch_8 V y (pB α)).mp hy
    obtain ⟨hreach, _⟩ := (lem_FMsnm_ch_10 V u t k l hkA hlB).mp hu
    exact chagrov_satisfies_iff.mp
      (sat_cfgFormula_step hnα hreach (Machine.step_of_trans_incRight ht) hkA hlBp)
  | decLeft p z =>
    rw [chagrov_satisfies_iff, axInstr_decLeft, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_imp]
    constructor
    · intro hprem
      obtain ⟨hnα, u, hu⟩ := sat_cfgFormula_elim (chagrov_satisfies_iff.mpr hprem)
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := sigma_extract_left_right hu
      obtain ⟨k, hkA, hkAp, _⟩ := (lem_FMsnm_ch_7 V x (pA α)).mp hx
      obtain ⟨l, hlB, _, _⟩ := (lem_FMsnm_ch_8 V y (pB α)).mp hy
      obtain ⟨hreach, _⟩ := (lem_FMsnm_ch_10 V u t (k + 1) l hkAp hlB).mp hu
      exact chagrov_satisfies_iff.mp
        (sat_cfgFormula_step hnα hreach (Machine.step_of_trans_decLeft_succ ht rfl) hkA hlB)
    · intro hprem
      obtain ⟨hnα, u, hu⟩ := sat_cfgFormula_elim (chagrov_satisfies_iff.mpr hprem)
      obtain ⟨_, ⟨y, hy⟩⟩ := sigma_extract_left_right hu
      obtain ⟨l, hlB, _, _⟩ := (lem_FMsnm_ch_8 V y (pB α)).mp hy
      obtain ⟨hreach, _⟩ := (lem_FMsnm_ch_10 V u t 0 l (phiA0_truthSet V) hlB).mp hu
      exact chagrov_satisfies_iff.mp
        (sat_cfgFormula_step hnα hreach (Machine.step_of_trans_decLeft_zero ht rfl)
          (phiA0_truthSet V) hlB)
  | decRight p z =>
    rw [chagrov_satisfies_iff, axInstr_decRight, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_imp]
    constructor
    · intro hprem
      obtain ⟨hnα, u, hu⟩ := sat_cfgFormula_elim (chagrov_satisfies_iff.mpr hprem)
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := sigma_extract_left_right hu
      obtain ⟨k, hkA, _, _⟩ := (lem_FMsnm_ch_6 V x (pA α)).mp hx
      obtain ⟨l, hlB, hlBp, _⟩ := (lem_FMsnm_ch_9 V y (pB α)).mp hy
      obtain ⟨hreach, _⟩ := (lem_FMsnm_ch_10 V u t k (l + 1) hkA hlBp).mp hu
      exact chagrov_satisfies_iff.mp
        (sat_cfgFormula_step hnα hreach (Machine.step_of_trans_decRight_succ ht rfl) hkA hlB)
    · intro hprem
      obtain ⟨hnα, u, hu⟩ := sat_cfgFormula_elim (chagrov_satisfies_iff.mpr hprem)
      obtain ⟨⟨x, hx⟩, _⟩ := sigma_extract_left_right hu
      obtain ⟨k, hkA, _, _⟩ := (lem_FMsnm_ch_6 V x (pA α)).mp hx
      obtain ⟨hreach, _⟩ := (lem_FMsnm_ch_10 V u t k 0 hkA (phiB0_truthSet V)).mp hu
      exact chagrov_satisfies_iff.mp
        (sat_cfgFormula_step hnα hreach (Machine.step_of_trans_decRight_zero ht rfl)
          hkA (phiB0_truthSet V))

/-- Lemma `lem:FMsnm-validates-AxM` (`main.tex`, Section 3):
$\mathfrak{F}(\mathcal{M}, c_0) \models AxM$. -/
theorem lem_FMsnm_validates_AxM {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    (c₀ : Config (Fin t₀)) : (chagrovFrame M c₀).ValidOnFrame (axM α M) := by
  rw [TenseGeneralFrame.validOnFrame_iff, axM_def]
  intro (V : ℕ → Set (ChagrovWorld M c₀)) hV (w : ChagrovWorld M c₀)
  rw [chagrov_satisfies_iff, Formula.kripkeSatisfies_conjList]
  intro φ hφ
  rw [List.mem_filterMap] at hφ
  rcases hφ with ⟨t, _, hmap⟩
  cases ht : M.trans t with
  | none => simp [ht] at hmap
  | some I =>
    simp only [ht, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    exact chagrov_satisfies_iff.mp
      ((TenseGeneralFrame.validOnFrame_iff.mp (valid_axInstr_on_chagrovFrame α M c₀ ht)) V hV w)

end LemmaFMsnmValidatesAxM

end Papers.arxiv_2606_31863
