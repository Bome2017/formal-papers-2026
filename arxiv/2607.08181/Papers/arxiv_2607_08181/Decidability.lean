module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.RE
public import Papers.arxiv_2607_08181.FormulaEncoding
public import Papers.arxiv_2607_08181.MuCalculus
public import Papers.arxiv_2607_08181.TrivialAutomata
public import Papers.arxiv_2607_08181.Words

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Lattice.Order
import Papers.arxiv_2607_08181.BddStratEval
import Papers.arxiv_2607_08181.CertVerifier
import Papers.arxiv_2607_08181.NNF
import Papers.arxiv_2607_08181.ParityGames
import Papers.arxiv_2607_08181.UnfoldMu

/-!
# Decidability of the Modal μ-Calculus on Effectively Almost-Periodic Words

Proves Semenov's decidability proposition (`main.tex:595-598`): for any effectively almost-periodic
infinite word `w` over a finite `Primcodable` alphabet `α`, the truth problem for well-formed
closed `L_μ` formulas on `w` is computable (`ComputablePred`), and there exists a total computable
Boolean decision procedure for `L_μ` on `w`.

The completeness proof constructs a finite-window bounded-visit strategy table accepted by
`checkCert` using finite `μ`-unfolding convergence (`exists_nnf_unfoldMu_of_isAlmostPeriodic`) and
finite convergence of closed `NNF` evaluations (`hasFiniteConvergence_of_isAlmostPeriodic`), and
Post's theorem (`ComputablePred.computable_iff_re_compl_re'`) yields decidability.

The file concludes with unconditional non-degenerate joint-hypothesis witnesses on the alternating
word over `Bool`.

## Main results

* `muCalculus_decidable_of_effectivelyAlmostPeriodic`: Proposition (`main.tex:595-598`) —
  `ComputablePred (fun φ : Formula α ℕ ↦ φ.WellFormed ∧ φ.IsClosed ∧ 0 ∈ Formula.semClosed w φ)`.
* `exists_computable_decider_of_effectivelyAlmostPeriodic`: explicit total computable Boolean
  decider for well-formed closed `L_μ` formulas on `w`.
* `altWord_joint_witness`: unconditional non-degenerate joint witness instantiating
  `EffectivelyAlmostPeriodic`, `IsAlmostPeriodic`, `HasFiniteConvergence`, `WordHasBoundedRuns`,
  a 3-state `TrivialAutomaton` with `HasBoundedRuns`, and a well-formed closed `L_μ` fixpoint
  formula.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u

variable {α : Type u}

/-! ### `NNF` to `Formula` Translation and Modal Depth Congruence -/

private def nnfToFormula {Var : Type*} : NNF α Var → Formula α Var
  | .bot => .bot
  | .top => .top
  | .atom a => .atom a
  | .natom a => .neg (.atom a)
  | .or a b => .or (nnfToFormula a) (nnfToFormula b)
  | .and a b => .and (nnfToFormula a) (nnfToFormula b)
  | .next a => .next (nnfToFormula a)
  | .var X => .var X
  | .fp σ X a => .fp σ X (nnfToFormula a)

private lemma nnfToFormula_freeVars {Var : Type*} (φ : NNF α Var) :
    (nnfToFormula φ).freeVars = φ.freeVars := by
  induction φ with
  | bot | top | atom _ | natom _ | var _ => simp [nnfToFormula]
  | or a b iha ihb | and a b iha ihb => simp [nnfToFormula, iha, ihb]
  | next a iha => simp [nnfToFormula, iha]
  | fp σ X a iha => simp [nnfToFormula, iha]

private lemma nnfToFormula_not_signedOccurs_false {Var : Type*} (X : Var) (φ : NNF α Var) :
    ¬ Formula.SignedOccurs false X (nnfToFormula φ) := by
  induction φ with
  | bot | top | atom _ | natom _ => simp [nnfToFormula]
  | var Y => simp [nnfToFormula, Formula.signedOccurs_var_iff]
  | or a b iha ihb =>
    simp only [nnfToFormula, Formula.signedOccurs_or_iff, not_or]
    exact ⟨iha, ihb⟩
  | and a b iha ihb =>
    simp only [nnfToFormula, Formula.signedOccurs_and_iff, not_or]
    exact ⟨iha, ihb⟩
  | next a iha => simp [nnfToFormula, iha]
  | fp σ Y a iha =>
    simp only [nnfToFormula, Formula.signedOccurs_fp_iff, not_and]
    exact fun _ ↦ iha

private lemma nnfToFormula_wellFormed {Var : Type*} (φ : NNF α Var) :
    (nnfToFormula φ).WellFormed := by
  induction φ with
  | bot | top | atom _ | natom _ | var _ => simp [nnfToFormula]
  | or a b iha ihb => exact Formula.wellFormed_or_iff.mpr ⟨iha, ihb⟩
  | and a b iha ihb => exact Formula.wellFormed_and_iff.mpr ⟨iha, ihb⟩
  | next a iha => simp [nnfToFormula, iha]
  | fp σ X a iha =>
    exact Formula.wellFormed_fp_iff.mpr
      ⟨Formula.isPositiveIn_iff.mpr (nnfToFormula_not_signedOccurs_false X a), iha⟩

private lemma nnfToFormula_sem {Var : Type*} (w : ωSequence α) (env : Var → Set ℕ)
    (φ : NNF α Var) :
    Formula.sem w env (nnfToFormula φ) = NNF.sem w env φ := by
  induction φ generalizing env with
  | bot | top | atom _ | var _ => simp [nnfToFormula]
  | natom a => ext i; simp [nnfToFormula]
  | or a b iha ihb => simp [nnfToFormula, iha, ihb]
  | and a b iha ihb => simp [nnfToFormula, iha, ihb]
  | next a iha => ext i; simp [nnfToFormula, iha]
  | fp σ X a iha =>
    cases σ with
    | mu =>
      simp only [nnfToFormula, Formula.sem_fp_mu, NNF.sem_fp_mu]
      congr 1; ext S; simp only [Set.mem_ofPred_eq, iha]
    | nu =>
      simp only [nnfToFormula, Formula.sem_fp_nu, NNF.sem_fp_nu]
      congr 1; ext S; simp only [Set.mem_ofPred_eq, iha]

private def modalDepth {Var : Type*} : Formula α Var → ℕ
  | .bot => 0
  | .top => 0
  | .atom _ => 1
  | .or a b => max (modalDepth a) (modalDepth b)
  | .and a b => max (modalDepth a) (modalDepth b)
  | .neg a => modalDepth a
  | .next a => modalDepth a + 1
  | .var _ => 0
  | .fp _ _ _ => 0

private lemma extract_eq_of_le {w : ωSequence α} {i j d D : ℕ} (hd : d ≤ D)
    (h : w.extract i (i + D) = w.extract j (j + D)) :
    w.extract i (i + d) = w.extract j (j + d) := by
  apply List.ext_getElem (by simp)
  intro r hr _
  simp only [ωSequence.length_extract, Nat.add_sub_cancel_left] at hr
  rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
  have hget := congrArg (fun l ↦ l[r]?) h
  have hrD : r < (w.extract i (i + D)).length := by simp; omega
  have hrD' : r < (w.extract j (j + D)).length := by simp; omega
  rw [List.getElem?_eq_getElem hrD, List.getElem?_eq_getElem hrD',
    ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)] at hget
  exact Option.some.inj hget

private lemma extract_succ_eq {w : ωSequence α} {i j d : ℕ}
    (h : w.extract i (i + (d + 1)) = w.extract j (j + (d + 1))) :
    w.extract (i + 1) (i + 1 + d) = w.extract (j + 1) (j + 1 + d) := by
  apply List.ext_getElem (by simp)
  intro r hr _
  simp only [ωSequence.length_extract, Nat.add_sub_cancel_left] at hr
  rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
  have hget := congrArg (fun l ↦ l[r + 1]?) h
  have hr1 : r + 1 < (w.extract i (i + (d + 1))).length := by simp; omega
  have hr2 : r + 1 < (w.extract j (j + (d + 1))).length := by simp; omega
  rw [List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2,
    ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)] at hget
  simpa [Nat.add_assoc, Nat.add_comm 1 r] using Option.some.inj hget

private lemma mem_semClosed_congr_extract {Var : Type*} {w : ωSequence α} {θ : Formula α Var}
    (hff : θ.IsFixpointFree) (hcl : θ.freeVars = ∅) {D i j : ℕ}
    (hD : modalDepth θ ≤ D) (hex : w.extract i (i + D) = w.extract j (j + D)) :
    i ∈ Formula.semClosed w θ ↔ j ∈ Formula.semClosed w θ := by
  induction θ generalizing D i j with
  | bot => simp [Formula.semClosed_eq]
  | top => simp [Formula.semClosed_eq]
  | atom a =>
    have h1 : w.extract i (i + 1) = w.extract j (j + 1) :=
      extract_eq_of_le (by simpa [modalDepth] using hD) hex
    have h0 := congrArg (fun l ↦ l[0]?) h1
    have hi0 : 0 < (w.extract i (i + 1)).length := by simp
    have hj0 : 0 < (w.extract j (j + 1)).length := by simp
    rw [List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hj0,
      ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)] at h0
    have hw : w i = w j := by simpa using Option.some.inj h0
    simp [Formula.semClosed_eq, hw]
  | or a b iha ihb =>
    obtain ⟨ha, hb⟩ := Formula.isFixpointFree_or_iff.mp hff
    have hcl_a : a.freeVars = ∅ :=
      Set.subset_empty_iff.mp (Set.subset_union_left.trans (by simpa using hcl.subset))
    have hcl_b : b.freeVars = ∅ :=
      Set.subset_empty_iff.mp (Set.subset_union_right.trans (by simpa using hcl.subset))
    simp only [Formula.semClosed_eq, Formula.sem_or, Set.mem_union]
    rw [← Formula.semClosed_eq, ← Formula.semClosed_eq,
      iha ha hcl_a (le_trans (le_max_left _ _) hD) hex,
      ihb hb hcl_b (le_trans (le_max_right _ _) hD) hex]
  | and a b iha ihb =>
    obtain ⟨ha, hb⟩ := Formula.isFixpointFree_and_iff.mp hff
    have hcl_a : a.freeVars = ∅ :=
      Set.subset_empty_iff.mp (Set.subset_union_left.trans (by simpa using hcl.subset))
    have hcl_b : b.freeVars = ∅ :=
      Set.subset_empty_iff.mp (Set.subset_union_right.trans (by simpa using hcl.subset))
    simp only [Formula.semClosed_eq, Formula.sem_and, Set.mem_inter_iff]
    rw [← Formula.semClosed_eq, ← Formula.semClosed_eq,
      iha ha hcl_a (le_trans (le_max_left _ _) hD) hex,
      ihb hb hcl_b (le_trans (le_max_right _ _) hD) hex]
  | neg a iha =>
    have ha := (Formula.isFixpointFree_neg_iff a).mp hff
    have hcl' : a.freeVars = ∅ := by simpa using hcl
    simp only [Formula.semClosed_eq, Formula.sem_neg, Set.mem_compl_iff]
    rw [← Formula.semClosed_eq, iha ha hcl' hD hex]
  | next a iha =>
    have ha := (Formula.isFixpointFree_next_iff a).mp hff
    have hcl' : a.freeVars = ∅ := by simpa using hcl
    cases D with
    | zero => simp [modalDepth] at hD
    | succ d =>
      simp only [Formula.semClosed_eq, Formula.sem_next, Set.mem_ofPred_eq]
      rw [← Formula.semClosed_eq, iha ha hcl' (by simp [modalDepth] at hD; omega)
        (extract_succ_eq hex)]
  | var X =>
    simp [Formula.freeVars_var] at hcl
  | fp σ X a _ =>
    exact False.elim (Formula.not_isFixpointFree_fp σ X a hff)

private lemma exists_window_of_closed_nnf [Finite α] {w : ωSequence α} (hw : IsAlmostPeriodic w)
    {ψ : NNF α ℕ} (hcl : ψ.IsClosed) :
    ∃ D : ℕ, ∀ i j : ℕ, w.extract i (i + D) = w.extract j (j + D) →
      (i ∈ NNF.semClosed w ψ ↔ j ∈ NNF.semClosed w ψ) := by
  have hconv := hasFiniteConvergence_of_isAlmostPeriodic hw
  have hclF : (nnfToFormula ψ).IsClosed := by
    rw [Formula.isClosed_iff, nnfToFormula_freeVars, ← NNF.isClosed_iff]
    exact hcl
  obtain ⟨m, hm⟩ := (hasFiniteConvergence_iff.mp hconv) (nnfToFormula ψ)
    (nnfToFormula_wellFormed ψ) hclF
  let θ := (nnfToFormula ψ).unfold m
  have hsem : Formula.semClosed w θ = NNF.semClosed w ψ := by
    rw [equivToUnfolding_iff.mp hm m le_rfl, Formula.semClosed_eq, NNF.semClosed_eq,
      nnfToFormula_sem]
  have hθ_cl : θ.freeVars = ∅ := by
    refine Set.subset_empty_iff.mp ?_
    calc θ.freeVars ⊆ (nnfToFormula ψ).freeVars := Formula.freeVars_unfold_subset m _
      _ = ∅ := Formula.isClosed_iff.mp hclF
  refine ⟨modalDepth θ, fun i j hex ↦ ?_⟩
  rw [← hsem]
  exact mem_semClosed_congr_extract (Formula.isFixpointFree_unfold m _) hθ_cl le_rfl hex

/-! ### Completeness of `checkCert` via Finite `μ`-Unfolding -/

private noncomputable def binderForm {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) (cs : Fin k → Fin (N + 1)) (X : ℕ) : NNF α ℕ :=
  if hX : X < k then
    let bodyU := (binderBody hwn₀ X).1.unfoldMu (N + 1)
    let B := NNF.substEnv (fun Y ↦ if Y < X then binderForm hwn₀ N cs Y else .var Y) bodyU
    match binderOp hwn₀ X with
    | .nu => .fp .nu X B
    | .mu => NNF.iterSubst (cs ⟨X, hX⟩).1 X B .bot
  else .bot
termination_by X

private noncomputable def binderBodyForm {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) (cs : Fin k → Fin (N + 1)) (X : ℕ) : NNF α ℕ :=
  NNF.substEnv (fun Y ↦ if Y < X then binderForm hwn₀ N cs Y else .var Y)
    ((binderBody hwn₀ X).1.unfoldMu (N + 1))

private lemma binderForm_nu {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) (cs : Fin k → Fin (N + 1)) {X : ℕ} (hX : X < k) (hop : binderOp hwn₀ X = .nu) :
    binderForm hwn₀ N cs X = .fp .nu X (binderBodyForm hwn₀ N cs X) := by
  conv_lhs => unfold binderForm
  simp [hX, hop, binderBodyForm]

private lemma binderForm_mu {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) (cs : Fin k → Fin (N + 1)) {X : ℕ} (hX : X < k) (hop : binderOp hwn₀ X = .mu) :
    binderForm hwn₀ N cs X =
      NNF.iterSubst (cs ⟨X, hX⟩).1 X (binderBodyForm hwn₀ N cs X) .bot := by
  conv_lhs => unfold binderForm
  simp [hX, hop, binderBodyForm]

private lemma binderForm_freeVars {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) (cs : Fin k → Fin (N + 1)) (X : ℕ) :
    (binderForm hwn₀ N cs X).freeVars = ∅ := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    conv_lhs => unfold binderForm
    split_ifs with hX
    · have hB_fv : (binderBodyForm hwn₀ N cs X).freeVars ⊆ {X} := by
        intro Z hZ
        obtain ⟨Y, hY, hZY⟩ := Set.mem_iUnion₂.mp (NNF.freeVars_substEnv_subset hZ)
        have hYle : Y ≤ X := NNF.binder_body_freeVars_le hwn₀ (binder_fp_mem hwn₀ hX)
          (NNF.freeVars_unfoldMu_subset (N + 1) _ hY)
        by_cases hYlt : Y < X
        · simp only [hYlt, ↓reduceIte, ih Y hYlt] at hZY
          exact False.elim hZY
        · have hYX : Y = X := by omega
          subst hYX
          simpa [hYlt] using hZY
      have hdiff : (binderBodyForm hwn₀ N cs X).freeVars \ {X} = ∅ :=
        Set.subset_empty_iff.mp fun z ⟨hz1, hz2⟩ ↦ hz2 (hB_fv hz1)
      cases hop : binderOp hwn₀ X with
      | nu =>
        change (NNF.fp .nu X (binderBodyForm hwn₀ N cs X)).freeVars = ∅
        rw [NNF.freeVars_fp, hdiff]
      | mu =>
        change (NNF.iterSubst (cs ⟨X, hX⟩).1 X (binderBodyForm hwn₀ N cs X) .bot).freeVars = ∅
        refine Set.subset_empty_iff.mp (NNF.freeVars_iterSubst_subset.trans ?_)
        rw [NNF.freeVars_bot, Set.union_empty, hdiff]
    · simp

private lemma binderBodyForm_freeVars_subset {k : ℕ} {φ₀ : NNF α ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) (N : ℕ) (cs : Fin k → Fin (N + 1)) {X : ℕ} (hX : X < k) :
    (binderBodyForm hwn₀ N cs X).freeVars ⊆ {X} := by
  intro Z hZ
  obtain ⟨Y, hY, hZY⟩ := Set.mem_iUnion₂.mp (NNF.freeVars_substEnv_subset hZ)
  have hYle : Y ≤ X := NNF.binder_body_freeVars_le hwn₀ (binder_fp_mem hwn₀ hX)
    (NNF.freeVars_unfoldMu_subset (N + 1) _ hY)
  by_cases hYlt : Y < X
  · simp only [hYlt, ↓reduceIte, binderForm_freeVars hwn₀ N cs Y] at hZY
    exact False.elim hZY
  · have hYX : Y = X := by omega
    subst hYX
    simpa [hYlt] using hZY

private lemma binderForm_congr {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) {cs₁ cs₂ : Fin k → Fin (N + 1)} (X : ℕ)
    (hcs : ∀ j : Fin k, j.1 ≤ X → cs₁ j = cs₂ j) :
    binderForm hwn₀ N cs₁ X = binderForm hwn₀ N cs₂ X := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    unfold binderForm
    split_ifs with hX
    · have hfn : (fun Y ↦ if Y < X then binderForm hwn₀ N cs₁ Y else .var Y) =
          (fun Y ↦ if Y < X then binderForm hwn₀ N cs₂ Y else .var Y) := by
        funext Y
        split_ifs with hY
        · exact ih Y hY (fun j hj ↦ hcs j (le_trans hj (Nat.le_of_lt hY)))
        · rfl
      rw [hfn, hcs ⟨X, hX⟩ le_rfl]
    · rfl

private lemma binderBodyForm_congr {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) {cs₁ cs₂ : Fin k → Fin (N + 1)} {X : ℕ}
    (hcs : ∀ j : Fin k, j.1 < X → cs₁ j = cs₂ j) :
    binderBodyForm hwn₀ N cs₁ X = binderBodyForm hwn₀ N cs₂ X := by
  unfold binderBodyForm
  congr 1; funext Y
  split_ifs with hY
  · exact binderForm_congr hwn₀ N Y (fun j hj ↦ hcs j (lt_of_le_of_lt hj hY))
  · rfl

private noncomputable def targetForm {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) (cs : Fin k → Fin (N + 1)) (q : NNF α ℕ) : NNF α ℕ :=
  NNF.substEnv (fun Y ↦ if Y < k then binderForm hwn₀ N cs Y else .var Y) (q.unfoldMu (N + 1))

private noncomputable def semEnv {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (w : ωSequence α) (N : ℕ) (cs : Fin k → Fin (N + 1)) : ℕ → Set ℕ :=
  fun Y ↦ if Y < k then NNF.semClosed w (binderForm hwn₀ N cs Y) else ∅

private lemma targetForm_isClosed {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) (cs : Fin k → Fin (N + 1)) {q : NNF α ℕ} (hq : q ∈ φ₀.subformulas) :
    (targetForm hwn₀ N cs q).IsClosed := by
  rw [NNF.isClosed_iff]
  refine Set.subset_empty_iff.mp fun Z hZ ↦ ?_
  obtain ⟨Y, hY, hZY⟩ := Set.mem_iUnion₂.mp (NNF.freeVars_substEnv_subset hZ)
  obtain ⟨sc', lo', hi', hsc', _, hhi, hwn_q⟩ :=
    NNF.mem_subformulas_wellNamed (fun _ hy ↦ False.elim hy) hwn₀ hq
  have hYsc : Y ∈ sc' :=
    NNF.freeVars_subset_scope_of_wellNamed hwn_q (NNF.freeVars_unfoldMu_subset (N + 1) q hY)
  have hYlt : Y < k :=
    lt_of_lt_of_le (lt_of_lt_of_le (hsc' Y hYsc) (NNF.wellNamed_le hwn_q)) hhi
  simp only [hYlt, ↓reduceIte, binderForm_freeVars hwn₀ N cs Y] at hZY
  exact hZY

private lemma semClosed_targetForm {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (w : ωSequence α) (N : ℕ) (cs : Fin k → Fin (N + 1)) (q : NNF α ℕ) :
    NNF.semClosed w (targetForm hwn₀ N cs q) =
      NNF.sem w (semEnv hwn₀ w N cs) (q.unfoldMu (N + 1)) := by
  rw [NNF.semClosed_eq, targetForm, NNF.sem_substEnv_of_avoid]
  · congr 1; funext Y
    split_ifs with hY
    · simp [semEnv, hY, NNF.semClosed_eq]
    · simp [semEnv, hY]
  · intro Y _ hne
    by_cases hY : Y < k
    · simp [hY, binderForm_freeVars hwn₀ N cs Y]
    · simp [hY] at hne

private lemma semClosed_binderBodyForm {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (w : ωSequence α) (N : ℕ) (cs : Fin k → Fin (N + 1)) {X : ℕ} (hX : X < k) (S : Set ℕ) :
    NNF.sem w (updateEnv (fun _ ↦ ∅) X S) (binderBodyForm hwn₀ N cs X) =
      NNF.sem w (updateEnv (semEnv hwn₀ w N cs) X S) ((binderBody hwn₀ X).1.unfoldMu (N + 1)) := by
  rw [binderBodyForm, NNF.sem_substEnv_of_avoid]
  · apply NNF.sem_congr
    intro Y hY
    have hYle : Y ≤ X := NNF.binder_body_freeVars_le hwn₀ (binder_fp_mem hwn₀ hX)
      (NNF.freeVars_unfoldMu_subset (N + 1) _ hY)
    by_cases hYX : Y = X
    · subst hYX; simp
    · have hYlt : Y < X := by omega
      have hYk : Y < k := lt_trans hYlt hX
      simp only [hYlt, ↓reduceIte, updateEnv_of_ne _ _ hYX, semEnv, hYk, NNF.semClosed_eq]
      exact NNF.sem_congr w fun Z hZ ↦ by
        rw [binderForm_freeVars hwn₀ N cs Y] at hZ; exact False.elim hZ
  · intro Y _ hne
    by_cases hY : Y < X
    · simp [hY, binderForm_freeVars hwn₀ N cs Y]
    · simp [hY] at hne

private lemma binderBodyForm_avoid {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (N : ℕ) (cs : Fin k → Fin (N + 1)) {X : ℕ} (hX : X < k) :
    Disjoint ((binderBodyForm hwn₀ N cs X).freeVars \ {X})
      (binderBodyForm hwn₀ N cs X).boundVars := by
  have hempty : (binderBodyForm hwn₀ N cs X).freeVars \ {X} = ∅ :=
    Set.subset_empty_iff.mp fun z ⟨hz1, hz2⟩ ↦ hz2 (binderBodyForm_freeVars_subset hwn₀ N cs hX hz1)
  rw [hempty]
  exact Set.empty_disjoint _

private lemma semClosed_iterSubst_binderBodyForm {k : ℕ} {φ₀ : NNF α ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) (w : ωSequence α) (N : ℕ) (cs : Fin k → Fin (N + 1))
    {X : ℕ} (hX : X < k) (m : ℕ) :
    NNF.semClosed w (NNF.iterSubst m X (binderBodyForm hwn₀ N cs X) .bot) =
      NNF.sem w (semEnv hwn₀ w N cs)
        (NNF.iterSubst m X ((binderBody hwn₀ X).1.unfoldMu (N + 1)) .bot) := by
  have havoidB := binderBodyForm_avoid hwn₀ N cs hX
  have havoidU : Disjoint (((binderBody hwn₀ X).1.unfoldMu (N + 1)).freeVars \ {X})
      ((binderBody hwn₀ X).1.unfoldMu (N + 1)).boundVars := by
    obtain ⟨sc', lo', hi', _, _, _, hwn_fp⟩ :=
      NNF.mem_subformulas_wellNamed (fun _ hy ↦ False.elim hy) hwn₀ (binder_fp_mem hwn₀ hX)
    obtain ⟨hXlo, _, hwn_b⟩ := NNF.wellNamed_fp_iff.mp hwn_fp
    subst hXlo
    rw [Set.disjoint_left]
    intro Z ⟨hZf, _⟩ hZb
    have hZle : Z ≤ X := NNF.binder_body_freeVars_le hwn₀ (binder_fp_mem hwn₀ hX)
      (NNF.freeVars_unfoldMu_subset (N + 1) _ hZf)
    have hZge : X + 1 ≤ Z :=
      (NNF.boundVars_mem_Ico_of_wellNamed hwn_b
        (NNF.boundVars_unfoldMu_subset (N + 1) _ hZb)).1
    omega
  induction m with
  | zero => simp [NNF.semClosed_eq]
  | succ m ihm =>
    rw [NNF.semClosed_eq, NNF.sem_iterSubst_succ_of_avoid w _ m X havoidB,
      NNF.sem_iterSubst_succ_of_avoid w _ m X havoidU,
      semClosed_binderBodyForm hwn₀ w N cs hX, ← NNF.semClosed_eq, ihm]

private lemma semClosed_binderForm_nu_eq_body {k : ℕ} {φ₀ : NNF α ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) (w : ωSequence α) (N : ℕ) (cs : Fin k → Fin (N + 1))
    {X : ℕ} (hX : X < k) (hop : binderOp hwn₀ X = .nu) :
    NNF.semClosed w (binderForm hwn₀ N cs X) =
      NNF.semClosed w (targetForm hwn₀ N cs (binderBody hwn₀ X).1) := by
  rw [binderForm_nu hwn₀ N cs hX hop, NNF.semClosed_eq, NNF.sem_fp_unfold,
    ← NNF.semClosed_eq, ← binderForm_nu hwn₀ N cs hX hop,
    semClosed_binderBodyForm hwn₀ w N cs hX, semClosed_targetForm]
  congr 1; funext Y
  by_cases hYX : Y = X
  · subst hYX; simp [semEnv, hX]
  · simp [updateEnv_of_ne _ _ hYX]

private lemma semClosed_targetForm_fp_nu {k : ℕ} {φ₀ : NNF α ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) (w : ωSequence α) (N : ℕ) (cs : Fin k → Fin (N + 1))
    {X : ℕ} {body : NNF α ℕ} (hmem : .fp .nu X body ∈ φ₀.subformulas) :
    NNF.semClosed w (targetForm hwn₀ N cs (.fp .nu X body)) =
      NNF.semClosed w (targetForm hwn₀ N cs body) := by
  obtain ⟨hX, hop, hbe⟩ := binder_eq_of_mem hwn₀ hmem
  rw [semClosed_targetForm, NNF.unfoldMu_fp_nu, ← hbe]
  have hfp_eq :
      NNF.sem w (semEnv hwn₀ w N cs) (.fp .nu X ((binderBody hwn₀ X).1.unfoldMu (N + 1))) =
        NNF.semClosed w (binderForm hwn₀ N cs X) := by
    rw [binderForm_nu hwn₀ N cs hX hop, NNF.semClosed_eq, NNF.sem_fp_nu, NNF.sem_fp_nu]
    congr 1; ext S
    simp only [Set.mem_ofPred_eq, semClosed_binderBodyForm hwn₀ w N cs hX]
  rw [hfp_eq, semClosed_binderForm_nu_eq_body hwn₀ w N cs hX hop]

private lemma semClosed_targetForm_fp_mu {k : ℕ} {φ₀ : NNF α ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) (w : ωSequence α) (N : ℕ) (cs : Fin k → Fin (N + 1))
    {X : ℕ} {body : NNF α ℕ} (hmem : .fp .mu X body ∈ φ₀.subformulas)
    {hX : X < k} :
    NNF.semClosed w (targetForm hwn₀ N cs (.fp .mu X body)) =
      NNF.semClosed w (targetForm hwn₀ N
        (Function.update cs ⟨X, hX⟩ ⟨N, Nat.lt_succ_self N⟩) body) := by
  obtain ⟨_, hop, hbe⟩ := binder_eq_of_mem hwn₀ hmem
  let cs' := Function.update cs ⟨X, hX⟩ ⟨N, Nat.lt_succ_self N⟩
  have hB_eq : binderBodyForm hwn₀ N cs' X = binderBodyForm hwn₀ N cs X :=
    binderBodyForm_congr hwn₀ N fun j hj ↦ Function.update_of_ne (fun h ↦ by
      have hv : j.1 = X := congrArg Fin.val h; omega) _ _
  rw [semClosed_targetForm, NNF.unfoldMu_fp_mu, ← hbe,
    ← semClosed_iterSubst_binderBodyForm hwn₀ w N cs hX (N + 1),
    NNF.semClosed_eq, NNF.sem_iterSubst_succ_of_avoid w _ N X (binderBodyForm_avoid hwn₀ N cs hX),
    ← NNF.semClosed_eq, ← hB_eq, semClosed_binderBodyForm hwn₀ w N cs' hX,
    semClosed_targetForm]
  congr 1; funext Y
  by_cases hYX : Y = X
  · subst hYX
    simp only [updateEnv_self, semEnv, hX, ↓reduceIte, binderForm_mu hwn₀ N cs' hX hop, cs',
      Function.update_self]
  · simp [updateEnv_of_ne _ _ hYX, cs']

private lemma semClosed_targetForm_var_mu_succ {k : ℕ} {φ₀ : NNF α ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) (w : ωSequence α) (N : ℕ) (cs : Fin k → Fin (N + 1))
    {X m : ℕ} (hX : X < k) (hop : binderOp hwn₀ X = .mu) (hm : (cs ⟨X, hX⟩).1 = m + 1) :
    NNF.semClosed w (targetForm hwn₀ N cs (.var X)) =
      NNF.semClosed w (targetForm hwn₀ N
        (Function.update cs ⟨X, hX⟩ ⟨m, by have := (cs ⟨X, hX⟩).2; omega⟩)
        (binderBody hwn₀ X).1) := by
  let cs' := Function.update cs ⟨X, hX⟩ ⟨m, by have := (cs ⟨X, hX⟩).2; omega⟩
  have hB_eq : binderBodyForm hwn₀ N cs' X = binderBodyForm hwn₀ N cs X :=
    binderBodyForm_congr hwn₀ N fun j hj ↦ Function.update_of_ne (fun h ↦ by
      have hv : j.1 = X := congrArg Fin.val h; omega) _ _
  rw [semClosed_targetForm, NNF.unfoldMu_var, NNF.sem_var]
  simp only [semEnv, hX, ↓reduceIte]
  rw [binderForm_mu hwn₀ N cs hX hop]
  conv_lhs => rw [hm]
  rw [NNF.semClosed_eq, NNF.sem_iterSubst_succ_of_avoid w _ m X (binderBodyForm_avoid hwn₀ N cs hX),
    ← NNF.semClosed_eq, ← hB_eq, semClosed_binderBodyForm hwn₀ w N cs' hX, semClosed_targetForm]
  congr 1; funext Y
  by_cases hYX : Y = X
  · subst hYX
    simp only [updateEnv_self, semEnv, hX, ↓reduceIte, binderForm_mu hwn₀ N cs' hX hop, cs',
      Function.update_self]
  · simp [updateEnv_of_ne _ _ hYX, cs']

private lemma checkCert_complete [Finite α] [Encodable α] {w : ωSequence α}
    (hw : IsAlmostPeriodic w) (allA : List α) (hallA : ∀ a : α, a ∈ allA)
    {φ : Formula α ℕ} (hwf : φ.WellFormed) (hcl : φ.IsClosed)
    (h0 : 0 ∈ Formula.semClosed w φ) :
    ∃ c : ℕ, checkCert w allA φ c = true := by
  classical
  let ψ := φ.toNNF
  have hψ_cl : ψ.IsClosed := Formula.toNNF_isClosed hcl
  let φ₀ := ψ.renameUnique
  let k := ψ.binderCount
  have hwn₀ : NNF.WellNamed ∅ 0 k φ₀ := NNF.renameUnique_wellNamed hψ_cl
  have h0_φ₀ : 0 ∈ NNF.semClosed w φ₀ := by
    rw [← Formula.toNNF_sem w hwf hcl] at h0
    change 0 ∈ NNF.semClosed w ψ at h0
    rwa [← NNF.sem_renameUnique w hψ_cl] at h0
  obtain ⟨N, hN_conv⟩ := exists_nnf_unfoldMu_of_isAlmostPeriodic hw hwn₀
  have h0_unfold : 0 ∈ NNF.semClosed w (φ₀.unfoldMu (N + 1)) := by
    rw [hN_conv (N + 1) (Nat.le_succ N)]; exact h0_φ₀
  have hfin_subf : Finite (Subf φ₀) := finite_subf φ₀
  let : Fintype (Subf φ₀) := Fintype.ofFinite (Subf φ₀)
  have hwin_each : ∀ p : Subf φ₀ × (Fin k → Fin (N + 1)),
      ∃ D : ℕ, ∀ i j : ℕ, w.extract i (i + D) = w.extract j (j + D) →
        (i ∈ NNF.semClosed w (targetForm hwn₀ N p.2 p.1.1) ↔
         j ∈ NNF.semClosed w (targetForm hwn₀ N p.2 p.1.1)) :=
    fun p ↦ exists_window_of_closed_nnf hw (targetForm_isClosed hwn₀ N p.2 p.1.2)
  choose D_of hD_of using hwin_each
  let D : ℕ := 1 + Finset.univ.sup D_of
  have hD_pos : 1 ≤ D := Nat.le_add_right 1 _
  have hwin : ∀ (q : Subf φ₀) (cs : Fin k → Fin (N + 1)) (i j : ℕ),
      w.extract i (i + D) = w.extract j (j + D) →
      (i ∈ NNF.semClosed w (targetForm hwn₀ N cs q.1) ↔
       j ∈ NNF.semClosed w (targetForm hwn₀ N cs q.1)) := fun q cs i j hex ↦
    hD_of (q, cs) i j (extract_eq_of_le
      (le_trans (Finset.le_sup (Finset.mem_univ (q, cs))) (Nat.le_add_left _ 1)) hex)
  let csList (cs : Fin k → Fin (N + 1)) : List ℕ := List.ofFn fun j ↦ (cs j).1
  let allTriples : List (List α × Subf φ₀ × (Fin k → Fin (N + 1))) :=
    (factorsOfLen w allA D).flatMap fun u ↦
      (Finset.univ : Finset (Subf φ₀)).toList.flatMap fun q ↦
        (Finset.univ : Finset (Fin k → Fin (N + 1))).toList.map fun cs ↦ (u, q, cs)
  let validTriple : List α × Subf φ₀ × (Fin k → Fin (N + 1)) → Bool := fun t ↦
    decide (∃ i : ℕ, w.extract i (i + D) = t.1 ∧
      i ∈ NNF.semClosed w (targetForm hwn₀ N t.2.2 t.2.1.1))
  let cert : List (List ℕ × ℕ × List ℕ) :=
    (allTriples.filter validTriple).map fun t ↦
      (t.1.map Encodable.encode, Encodable.encode t.2.1.1, csList t.2.2)
  have hmem_cert : ∀ (i : ℕ) (q : Subf φ₀) (cs : Fin k → Fin (N + 1)),
      i ∈ NNF.semClosed w (targetForm hwn₀ N cs q.1) →
      ((w.extract i (i + D)).map Encodable.encode, Encodable.encode q.1, csList cs) ∈ cert := by
    intro i q cs hi
    refine List.mem_map.mpr ⟨(w.extract i (i + D), q, cs), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [allTriples, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and]
      exact ⟨w.extract i (i + D),
        (mem_factorsOfLen_iff hw allA hallA D _).mpr ⟨by simp, extract_mem_factors w i _⟩,
        q, cs, rfl⟩
    · simp only [validTriple, decide_eq_true_eq]
      exact ⟨i, rfl, hi⟩
  refine ⟨Encodable.encode (D, N, cert), checkCert_of_spec hw allA hallA hcl hD_pos ?_ ?_ ?_⟩
  · let cs0 : Fin k → Fin (N + 1) := fun _ ↦ ⟨0, Nat.zero_lt_succ N⟩
    have hcs0 : csList cs0 = replicateZero k := by rw [replicateZero_eq_ofFn]
    have h0_tgt : 0 ∈ NNF.semClosed w (targetForm hwn₀ N cs0 φ₀) := by
      rw [semClosed_targetForm]
      have hcl_u : (φ₀.unfoldMu (N + 1)).freeVars = ∅ :=
        Set.subset_empty_iff.mp ((NNF.freeVars_unfoldMu_subset (N + 1) φ₀).trans
          (NNF.isClosed_iff.mp (NNF.wellNamed_isClosed hwn₀)).subset)
      rw [NNF.sem_congr w (env₂ := fun _ ↦ ∅) fun Z hZ ↦ by rw [hcl_u] at hZ; exact False.elim hZ,
        ← NNF.semClosed_eq]
      exact h0_unfold
    simpa [hcs0] using hmem_cert 0 ⟨φ₀, NNF.self_mem_subformulas φ₀⟩ cs0 h0_tgt
  · intro e he
    obtain ⟨⟨u, q, cs⟩, _, rfl⟩ := List.mem_map.mp he
    refine ⟨by simp [csList, k, ψ], fun v hv ↦ ?_⟩
    simp only [csList, List.mem_ofFn] at hv
    obtain ⟨j, rfl⟩ := hv
    exact Nat.le_of_lt_succ (cs j).2
  · intro i e he he1
    obtain ⟨⟨u, q, cs⟩, hfilt, rfl⟩ := List.mem_map.mp he
    obtain ⟨_, hval⟩ := List.mem_filter.mp hfilt
    simp only [validTriple, decide_eq_true_eq] at hval
    obtain ⟨j, hj_eq, hj_sem⟩ := hval
    have hu_eq : u = w.extract i (i + D) :=
      List.map_injective_iff.mpr Encodable.encode_injective he1
    have hi_sem : i ∈ NNF.semClosed w (targetForm hwn₀ N cs q.1) :=
      (hwin q cs i j (hu_eq.symm.trans hj_eq.symm)).mpr hj_sem
    refine ⟨q, rfl, ?_⟩
    rcases q with ⟨q0, hq0⟩
    cases q0 with
    | bot =>
      rw [semClosed_targetForm, NNF.unfoldMu_bot, NNF.sem_bot] at hi_sem
      exact False.elim hi_sem
    | top => trivial
    | atom a =>
      rw [semClosed_targetForm, NNF.unfoldMu_atom, NNF.sem_atom] at hi_sem
      exact hi_sem
    | natom a =>
      rw [semClosed_targetForm, NNF.unfoldMu_natom, NNF.sem_natom] at hi_sem
      exact hi_sem
    | or q₁ q₂ =>
      dsimp only
      rw [semClosed_targetForm, NNF.unfoldMu_or, NNF.sem_or] at hi_sem
      rw [hu_eq]
      rcases hi_sem with h1 | h2
      · exact Or.inl (hmem_cert i ⟨q₁, NNF.subformulas_trans NNF.mem_subformulas_or_left hq0⟩ cs
          (by rw [semClosed_targetForm]; exact h1))
      · exact Or.inr (hmem_cert i ⟨q₂, NNF.subformulas_trans NNF.mem_subformulas_or_right hq0⟩ cs
          (by rw [semClosed_targetForm]; exact h2))
    | and q₁ q₂ =>
      dsimp only
      rw [semClosed_targetForm, NNF.unfoldMu_and, NNF.sem_and] at hi_sem
      rw [hu_eq]
      exact ⟨hmem_cert i ⟨q₁, NNF.subformulas_trans NNF.mem_subformulas_and_left hq0⟩ cs
          (by rw [semClosed_targetForm]; exact hi_sem.1),
        hmem_cert i ⟨q₂, NNF.subformulas_trans NNF.mem_subformulas_and_right hq0⟩ cs
          (by rw [semClosed_targetForm]; exact hi_sem.2)⟩
    | next q₁ =>
      dsimp only
      rw [semClosed_targetForm, NNF.unfoldMu_next, NNF.sem_next] at hi_sem
      exact hmem_cert (i + 1) ⟨q₁, NNF.subformulas_trans NNF.mem_subformulas_next hq0⟩ cs
        (by rw [semClosed_targetForm]; exact hi_sem)
    | fp σ X body =>
      have hbody_mem : body ∈ φ₀.subformulas := NNF.subformulas_trans NNF.mem_subformulas_fp hq0
      cases σ with
      | mu =>
        dsimp only
        rw [hu_eq]
        have hX := (binder_eq_of_mem hwn₀ hq0).1
        rw [semClosed_targetForm_fp_mu hwn₀ w N cs hq0 (hX := hX)] at hi_sem
        let cs' := Function.update cs ⟨X, hX⟩ ⟨N, Nat.lt_succ_self N⟩
        have hset : setNat (csList cs) X N = csList cs' := by
          dsimp only [csList]
          rw [setNat_ofFn (fun j : Fin k ↦ (cs j).1) hX N]
          congr 1; funext j
          by_cases hj : j = ⟨X, hX⟩ <;> simp [cs', hj]
        rw [hset]
        exact hmem_cert i ⟨body, hbody_mem⟩ cs' hi_sem
      | nu =>
        dsimp only
        rw [hu_eq]
        rw [semClosed_targetForm_fp_nu hwn₀ w N cs hq0] at hi_sem
        exact hmem_cert i ⟨body, hbody_mem⟩ cs hi_sem
    | var X =>
      dsimp only
      have hX : X < k := NNF.var_lt_of_mem_subformulas hwn₀ hq0
      rw [hu_eq]
      cases hop : binderOp hwn₀ X with
      | nu =>
        rw [semClosed_targetForm, NNF.unfoldMu_var, NNF.sem_var] at hi_sem
        simp only [semEnv, hX, ↓reduceIte] at hi_sem
        rw [semClosed_binderForm_nu_eq_body hwn₀ w N cs hX hop] at hi_sem
        exact hmem_cert i (binderBody hwn₀ X) cs hi_sem
      | mu =>
        cases hm : (cs ⟨X, hX⟩).1 with
        | zero =>
          rw [semClosed_targetForm, NNF.unfoldMu_var, NNF.sem_var] at hi_sem
          simp only [semEnv, hX, ↓reduceIte] at hi_sem
          rw [binderForm_mu hwn₀ N cs hX hop, hm, NNF.iterSubst_zero, NNF.semClosed_eq,
            NNF.sem_bot] at hi_sem
          exact False.elim hi_sem
        | succ m =>
          have hget : ((csList cs)[X]?).getD 0 = m + 1 := by
            simp [csList, hX, hm]
          let cs' := Function.update cs ⟨X, hX⟩ ⟨m, by have := (cs ⟨X, hX⟩).2; omega⟩
          have hset : setNat (csList cs) X (((csList cs)[X]?).getD 0 - 1) = csList cs' := by
            rw [hget, Nat.add_sub_cancel]
            dsimp only [csList]
            rw [setNat_ofFn (fun j : Fin k ↦ (cs j).1) hX m]
            congr 1; funext j
            by_cases hj : j = ⟨X, hX⟩ <;> simp [cs', hj]
          rw [semClosed_targetForm_var_mu_succ hwn₀ w N cs hX hop hm] at hi_sem
          exact ⟨by omega, hset ▸ hmem_cert i (binderBody hwn₀ X) cs' hi_sem⟩

/-! ### Semenov's Decidability Proposition (`main.tex:595-598`) -/

/-- **Proposition (`main.tex:595-598`)**: over any finite `Primcodable` alphabet `α`, if `w` is an
effectively almost-periodic infinite word (so `n ↦ w n` and `recurrenceDist w` are computable),
then the truth problem for well-formed closed `L_μ` formulas on `w` is computable. -/
theorem muCalculus_decidable_of_effectivelyAlmostPeriodic [Finite α] [Primcodable α]
    {w : ωSequence α} (hw : EffectivelyAlmostPeriodic w) :
    ComputablePred
      (fun φ : Formula α ℕ ↦ φ.WellFormed ∧ φ.IsClosed ∧ 0 ∈ Formula.semClosed w φ) := by
  classical
  have hAP : IsAlmostPeriodic w := (effectivelyAlmostPeriodic_iff.mp hw).2.1
  let : Fintype α := Fintype.ofFinite α
  let allA : List α := Finset.univ.toList
  have hallA : ∀ a : α, a ∈ allA := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  have hchk_comp : Computable₂ (checkCert w allA) := computable_checkCert hw allA
  have hre_pos : REPred (fun φ : Formula α ℕ ↦
      φ.WellFormed ∧ φ.IsClosed ∧ 0 ∈ Formula.semClosed w φ) := by
    let pPos : Formula α ℕ → ℕ → Bool := fun φ c ↦ formulaIsValidBool φ && checkCert w allA φ c
    have hpPos : Computable₂ pPos :=
      (Primrec.and.to_comp.comp
        (primrec_formulaIsValidBool.to_comp.comp Computable.fst) hchk_comp).to₂
    have hdom := (Partrec.rfind hpPos.partrec₂).dom_re
    refine hdom.of_eq fun φ ↦ ?_
    rw [Nat.rfind_dom]
    simp only [PFun.coe_val, Part.mem_some_iff, Part.some_dom, implies_true, and_true, pPos]
    simp only [eq_comm (a := true), Bool.and_eq_true, formulaIsValidBool_eq_true_iff]
    constructor
    · rintro ⟨c, ⟨hwf, hcl⟩, hchk⟩
      exact ⟨hwf, hcl, checkCert_sound hAP allA hallA hwf hcl hchk⟩
    · rintro ⟨hwf, hcl, h0⟩
      obtain ⟨c, hc⟩ := checkCert_complete hAP allA hallA hwf hcl h0
      exact ⟨c, ⟨hwf, hcl⟩, hc⟩
  have hre_neg : REPred (fun φ : Formula α ℕ ↦
      ¬ (φ.WellFormed ∧ φ.IsClosed ∧ 0 ∈ Formula.semClosed w φ)) := by
    let pNeg : Formula α ℕ → ℕ → Bool :=
      fun φ c ↦ !formulaIsValidBool φ || checkCert w allA (.neg φ) c
    have hpNeg : Computable₂ pNeg :=
      (Primrec.or.to_comp.comp
        (Primrec.not.to_comp.comp (primrec_formulaIsValidBool.to_comp.comp Computable.fst))
        (hchk_comp.comp (primrec_formula_neg.to_comp.comp Computable.fst) Computable.snd)).to₂
    have hdom := (Partrec.rfind hpNeg.partrec₂).dom_re
    refine hdom.of_eq fun φ ↦ ?_
    rw [Nat.rfind_dom]
    simp only [PFun.coe_val, Part.mem_some_iff, Part.some_dom, implies_true, and_true, pNeg]
    simp only [eq_comm (a := true), Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      formulaIsValidBool_eq_true_iff]
    constructor
    · rintro ⟨c, hnot | hchk⟩
      · exact fun h ↦ hnot ⟨h.1, h.2.1⟩
      · rintro ⟨hwf, hcl, h0⟩
        have hwf' : (Formula.neg φ).WellFormed := (Formula.wellFormed_neg_iff φ).mpr hwf
        have hcl' : (Formula.neg φ).IsClosed := by
          rw [Formula.isClosed_iff, Formula.freeVars_neg]; exact Formula.isClosed_iff.mp hcl
        have h0' := checkCert_sound hAP allA hallA hwf' hcl' hchk
        rw [Formula.semClosed_eq, Formula.sem_neg, Set.mem_compl_iff, ← Formula.semClosed_eq] at h0'
        exact h0' h0
    · intro hnot
      by_cases hval : φ.WellFormed ∧ φ.IsClosed
      · have h0not : 0 ∉ Formula.semClosed w φ := fun h0 ↦ hnot ⟨hval.1, hval.2, h0⟩
        have hwf' : (Formula.neg φ).WellFormed := (Formula.wellFormed_neg_iff φ).mpr hval.1
        have hcl' : (Formula.neg φ).IsClosed := by
          rw [Formula.isClosed_iff, Formula.freeVars_neg]; exact Formula.isClosed_iff.mp hval.2
        have h0' : 0 ∈ Formula.semClosed w (.neg φ) := by
          rw [Formula.semClosed_eq, Formula.sem_neg, Set.mem_compl_iff, ← Formula.semClosed_eq]
          exact h0not
        obtain ⟨c, hc⟩ := checkCert_complete hAP allA hallA hwf' hcl' h0'
        exact ⟨c, Or.inr hc⟩
      · exact ⟨0, Or.inl hval⟩
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨hre_pos, hre_neg⟩

/-- Explicit computable Boolean decision procedure corollary of
`muCalculus_decidable_of_effectivelyAlmostPeriodic`. -/
theorem exists_computable_decider_of_effectivelyAlmostPeriodic [Finite α] [Primcodable α]
    {w : ωSequence α} (hw : EffectivelyAlmostPeriodic w) :
    ∃ dec : Formula α ℕ → Bool, Computable dec ∧
      ∀ φ : Formula α ℕ, φ.WellFormed → φ.IsClosed →
        (dec φ = true ↔ 0 ∈ Formula.semClosed w φ) := by
  obtain ⟨dec, hcomp, hpred⟩ :=
    ComputablePred.computable_iff.mp (muCalculus_decidable_of_effectivelyAlmostPeriodic hw)
  refine ⟨dec, hcomp, fun φ hwf hcl ↦ ?_⟩
  have h := congrFun hpred φ
  simp only [eq_iff_iff] at h
  exact ⟨fun hd ↦ (h.mpr hd).2.2, fun h0 ↦ h.mp ⟨hwf, hcl, h0⟩⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- The alternating infinite word `false, true, false, true, ...` over `Bool`. -/
def altWord : ωSequence Bool :=
  ωSequence.mk fun n ↦ decide (n % 2 = 1)

theorem altWord_isUltimatelyPeriodic : IsUltimatelyPeriodic altWord := by
  rw [isUltimatelyPeriodic_iff_shift]
  refine ⟨2, by omega, 0, fun i _ ↦ ?_⟩
  simp [altWord]

theorem altWord_isAlmostPeriodic : IsAlmostPeriodic altWord :=
  isAlmostPeriodic_of_isUltimatelyPeriodic altWord_isUltimatelyPeriodic

private def isAlternatingBool (u : List Bool) : Bool :=
  (List.range u.length).all fun i ↦
    if i + 1 < u.length then u[i]? != u[i + 1]? else true

private lemma isAlternatingBool_eq_true_iff (u : List Bool) :
    isAlternatingBool u = true ↔ ∀ i (hi : i + 1 < u.length), u[i] ≠ u[i + 1] := by
  simp only [isAlternatingBool, List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have h1 := h i (by omega)
    simp only [hi, ↓reduceIte, List.getElem?_eq_getElem (show i < u.length by omega),
      List.getElem?_eq_getElem hi, bne_iff_ne, ne_eq, Option.some.injEq] at h1
    exact h1
  · intro h i hi
    split_ifs with h1
    · simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h1, bne_iff_ne, ne_eq,
        Option.some.injEq]
      exact h i h1
    · rfl

private lemma altWord_extract_eq_of_isAlternating {u : List Bool}
    (halt : isAlternatingBool u = true) {i : ℕ}
    (hhead : ∀ h0 : 0 < u.length, altWord i = u[0]) :
    altWord.extract i (i + u.length) = u := by
  have hall := (isAlternatingBool_eq_true_iff u).mp halt
  apply List.ext_getElem (by simp)
  intro r hr _
  simp only [ωSequence.length_extract, Nat.add_sub_cancel_left] at hr
  rw [ωSequence.get_extract (by omega)]
  induction r with
  | zero => exact hhead hr
  | succ r ih =>
    have hprev := ih (by simp; omega) (by omega) (by omega)
    have hne := hall r hr
    have hstep : altWord (i + (r + 1)) = !altWord (i + r) := by
      simp only [altWord, ωSequence.get_fun]
      have hmod : (i + r) % 2 = 0 ∨ (i + r) % 2 = 1 := Nat.mod_two_eq_zero_or_one (i + r)
      rcases hmod with h0 | h1
      · have : (i + (r + 1)) % 2 = 1 := by omega
        simp [h0, this]
      · have : (i + (r + 1)) % 2 = 0 := by omega
        simp [h1, this]
    rw [hstep, hprev]
    cases hu1 : u[r] <;> cases hu2 : u[r + 1] <;> simp_all

private lemma altWord_recurrenceDist_eq (u : List Bool) :
    recurrenceDist altWord u = if isAlternatingBool u && decide (0 < u.length) then u.length + 1
      else 0 := by
  classical
  cases halt : isAlternatingBool u with
  | false =>
    have habs : AbsentAfter altWord u 0 := by
      rw [absentAfter_iff]
      intro i _ heq
      have htrue : isAlternatingBool u = true := by
        rw [isAlternatingBool_eq_true_iff]
        intro r hr
        have h1 : altWord (i + r) = u[r] := by
          have := congrArg (fun l ↦ l[r]?) heq
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega),
            ωSequence.get_extract (by omega)] at this
          exact Option.some.inj this
        have h2 : altWord (i + (r + 1)) = u[r + 1] := by
          have := congrArg (fun l ↦ l[r + 1]?) heq
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hr,
            ωSequence.get_extract (by omega)] at this
          exact Option.some.inj this
        rw [← h1, ← h2]
        simp only [altWord, ωSequence.get_fun, ne_eq, decide_eq_decide]
        omega
      rw [halt] at htrue; cases htrue
    have hrec_zero : recurrenceDist altWord u = 0 :=
      Nat.eq_zero_of_le_zero (recurrenceDist_le_of_absentAfter habs)
    simp [hrec_zero]
  | true =>
    cases u with
    | nil =>
      have hrec0 : recurrenceDist altWord [] = 0 :=
        Nat.eq_zero_of_le_zero (recurrenceDist_le_of_uniformlyRecurrent fun _ ↦ List.nil_infix)
      simp [hrec0]
    | cons b bs =>
      have hUR_spec : ∀ i : ℕ, (b :: bs) <:+: altWord.extract i (i + ((b :: bs).length + 1)) := by
        intro i
        by_cases hb : altWord i = b
        · exact infix_extract_of_extract_eq le_rfl (by omega)
            (altWord_extract_eq_of_isAlternating halt fun _ ↦ hb)
        · have hb' : altWord (i + 1) = b := by
            simp only [altWord, ωSequence.get_fun] at hb ⊢
            cases b <;> simp at hb ⊢ <;> omega
          exact infix_extract_of_extract_eq (Nat.le_succ i) (by omega)
            (altWord_extract_eq_of_isAlternating halt fun _ ↦ hb')
      have hinf : (b :: bs) ∈ infFactors altWord :=
        isUniformlyRecurrentFactor_imp_mem_infFactors
          (isUniformlyRecurrentFactor_iff.mpr ⟨(b :: bs).length + 1, hUR_spec⟩)
      have hle : recurrenceDist altWord (b :: bs) ≤ (b :: bs).length + 1 :=
        recurrenceDist_le_of_uniformlyRecurrent hUR_spec
      have hge : (b :: bs).length + 1 ≤ recurrenceDist altWord (b :: bs) := by
        by_contra hlt
        let k0 := recurrenceDist altWord (b :: bs)
        have hk0 : ∀ i : ℕ, (b :: bs) <:+: altWord.extract i (i + k0) :=
          recurrenceDist_spec_of_infFactors altWord_isAlmostPeriodic hinf
        let i0 : ℕ := if b then 0 else 1
        have hi0 : altWord i0 ≠ b := by cases b <;> simp [altWord, i0]
        obtain ⟨j, hj1, hj2, hj_eq⟩ :=
          exists_extract_of_infix_extract (Nat.le_add_right i0 k0) (hk0 i0)
        have hji : j = i0 := by omega
        subst hji
        have h0 := congrArg (fun l ↦ l[0]?) hj_eq
        have hpos : 0 < (altWord.extract i0 (i0 + (b :: bs).length)).length := by simp
        rw [List.getElem?_eq_getElem hpos, ωSequence.get_extract (by simp), Nat.add_zero] at h0
        exact hi0 (Option.some.inj h0)
      have hEq : recurrenceDist altWord (b :: bs) = (b :: bs).length + 1 := le_antisymm hle hge
      simp [hEq]

theorem altWord_effectivelyAlmostPeriodic : EffectivelyAlmostPeriodic altWord := by
  rw [effectivelyAlmostPeriodic_iff]
  refine ⟨?_, altWord_isAlmostPeriodic, ?_⟩
  · rw [effectivelyConstructible_iff]
    have hp : Primrec (fun n : ℕ ↦ decide (n % 2 = 1)) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
          (Primrec.const 1)) (Primrec.const true) (Primrec.const false)).of_eq fun n ↦ by
        by_cases h : n % 2 = 1 <;> simp [h]
    exact hp.to_comp.of_eq fun _ ↦ rfl
  · have hpred : PrimrecPred (fun p : List Bool × ℕ ↦ p.1[p.2]? = p.1[p.2 + 1]?) :=
      Primrec.eq.comp
        (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
        (Primrec.list_getElem?.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
    have hneq : Primrec (fun p : List Bool × ℕ ↦ p.1[p.2]? != p.1[p.2 + 1]?) :=
      (Primrec.ite hpred (Primrec.const false) (Primrec.const true)).of_eq fun p ↦ by
        by_cases h : p.1[p.2]? = p.1[p.2 + 1]? <;> simp [h]
    have hisAlt : Primrec isAlternatingBool :=
      Primrec.list_all (Primrec.list_range.comp Primrec.list_length)
        (Primrec.ite
          (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.snd)
            (Primrec.list_length.comp Primrec.fst))
          hneq (Primrec.const true)).to₂
    have hcond : PrimrecPred (fun u : List Bool ↦
        (isAlternatingBool u && decide (0 < u.length)) = true) :=
      Primrec.eq.comp
        (Primrec.and.comp hisAlt
          ((Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) Primrec.list_length)
            (Primrec.const true) (Primrec.const false)).of_eq fun u ↦ by
            by_cases h : 0 < u.length <;> simp [h]))
        (Primrec.const true)
    have hrec : Primrec (fun u : List Bool ↦
        if isAlternatingBool u && decide (0 < u.length) then u.length + 1 else 0) :=
      Primrec.ite hcond (Primrec.succ.comp Primrec.list_length) (Primrec.const 0)
    exact hrec.to_comp.of_eq fun u ↦ (altWord_recurrenceDist_eq u).symm

/-- Non-trivial well-formed closed `L_μ` formula `μ X. (atom true ∨ ○ X)` ("eventually `true`"). -/
def evTrueFormula : Formula Bool ℕ :=
  .fp .mu 0 (.or (.atom true) (.next (.var 0)))

/-- Non-trivial 3-state trivial automaton over `Bool` stopping upon seeing `true`. -/
def stopOnTrueTrA : TrivialAutomaton (Fin 3) Bool where
  init := 0
  step q a :=
    if q = 1 then 1
    else if a then 1
    else 2
  final := {1}
  acceptBit := true

/-- Joint unconditional non-degenerate witness instantiating the main structures and predicates
of the paper on the non-constant alternating word `altWord` over `Bool`. -/
theorem altWord_joint_witness :
    EffectivelyAlmostPeriodic altWord ∧
    IsAlmostPeriodic altWord ∧
    HasFiniteConvergence altWord ∧
    WordHasBoundedRuns altWord ∧
    stopOnTrueTrA.HasBoundedRuns altWord ∧
    evTrueFormula.WellFormed ∧
    evTrueFormula.IsClosed ∧
    0 ∈ Formula.semClosed altWord evTrueFormula ∧
    EquivToUnfolding altWord evTrueFormula 2 := by
  have hEAP := altWord_effectivelyAlmostPeriodic
  have hAP := altWord_isAlmostPeriodic
  have hFC := hasFiniteConvergence_of_isAlmostPeriodic hAP
  have hBR := wordHasBoundedRuns_of_isAlmostPeriodic hAP
  have hTrA := trivialAutomaton_hasBoundedRuns_of_isAlmostPeriodic hAP stopOnTrueTrA
  have hwf : evTrueFormula.WellFormed := by
    simp [evTrueFormula, Formula.wellFormed_fp_iff, Formula.wellFormed_or_iff,
      Formula.isPositiveIn_iff, Formula.signedOccurs_or_iff, Formula.signedOccurs_var_iff]
  have hcl : evTrueFormula.IsClosed := by
    simp [evTrueFormula, Formula.isClosed_iff]
  have hsem_eq : Formula.semClosed altWord evTrueFormula = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    rw [Formula.semClosed_eq, evTrueFormula, Formula.sem_fp_mu, Set.sInf_eq_sInter, Set.mem_sInter]
    intro S hS
    simp only [Set.mem_ofPred_eq, Formula.sem_or, Formula.sem_atom, Formula.sem_next,
      Formula.sem_var, updateEnv_self] at hS
    by_cases hi : i % 2 = 1
    · exact hS (Or.inl (by simp [altWord, hi]))
    · have hi1 : (i + 1) % 2 = 1 := by omega
      have h1 : i + 1 ∈ S := hS (Or.inl (by simp [altWord, hi1]))
      exact hS (Or.inr h1)
  have h0 : 0 ∈ Formula.semClosed altWord evTrueFormula := by rw [hsem_eq]; trivial
  have heq2 : EquivToUnfolding altWord evTrueFormula 2 := by
    rw [equivToUnfolding_iff]
    intro m hm
    rw [hsem_eq]
    apply Set.eq_univ_of_forall
    intro i
    have hbody_unfold : (Formula.or (.atom true) (.next (.var 0))).unfold m =
        .or (.atom true) (.next (.var 0)) := by simp
    have hiter_ge2 : ∀ n ≥ 2,
        Formula.semClosed altWord
          (Formula.iterSubst n 0 (.or (.atom true) (.next (.var 0))) .bot) = Set.univ := by
      intro n hn
      obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
      apply Set.eq_univ_of_forall
      intro j
      simp only [Formula.iterSubst_succ, Formula.subst_eq_substEnv, Formula.substEnv_or,
        Formula.substEnv_atom, Formula.substEnv_next, Formula.substEnv_var_apply, updateEnv_self,
        Formula.semClosed_eq, Formula.sem_or, Formula.sem_atom, Formula.sem_next,
        Set.mem_union, Set.mem_ofPred_eq]
      by_cases hj : j % 2 = 1
      · exact Or.inl (by simp [altWord, hj])
      · right; left; simp [altWord]; omega
    simp only [evTrueFormula, Formula.unfold_fp, Formula.initFormula_mu, hbody_unfold]
    rw [hiter_ge2 m hm]
    trivial
  exact ⟨hEAP, hAP, hFC, hBR, hTrA, hwf, hcl, h0, heq2⟩

end Papers.arxiv_2607_08181
