module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Gorbunov, Mikhail Rybakov, "Semantics
   for the minimal well-determined logic", arXiv:2607.15664, https://arxiv.org/abs/2607.15664v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_15664/README.md.
-/

public import Papers.arxiv_2607_15664.Consequence

/-!
# Minimal Well-Determined Logic: Proof Calculi, Closure Operators, and Conjunction Laws

This module develops the structural properties of the proof calculi `DerivesW` and `DerivesW'`,
defines their associated `ClosureOperator`s `derivesWOp` and `derivesW'Op`, introduces adequate
(well-structured) sets `IsAdequate` and $\mathcal{R}''$-closed sets `IsClosedUnderR''`, and proves
derivability of the five conjunction schemata $\mathcal{B} = \{\varphi_1, \dots, \varphi_5\}$ from
$\mathcal{A} = \{\mathit{Ax}1, \mathit{Ax}2\}$ using only $(\mathit{TR})$, $(\mathit{CM})$, and
$(\mathit{EA})$.

## Main declarations

- `Papers.arxiv_2607_15664.derivesWOp`, `Papers.arxiv_2607_15664.derivesW'Op`,
  `Papers.arxiv_2607_15664.logicW_isC1C2C3`,
  `Papers.arxiv_2607_15664.logicW_subset_of_isC1C2C3`,
  `Papers.arxiv_2607_15664.logicW_subset_classicalTautologies`: closure operators for
  `DerivesW` / `DerivesW'` and minimality of `logicW` among `(C1)`–`(C3)` sets.
- `Papers.arxiv_2607_15664.IsClosedUnderR''`, `Papers.arxiv_2607_15664.IsAdequate`,
  `Papers.arxiv_2607_15664.IsClosedAxTRCMAndEA`: closure under
  $\mathcal{R}'' = \{(\mathit{AD}), (\mathit{SL}), (\mathit{SR})\}$, adequate sets, and closure
  under $\mathcal{A}$ with $\{(\mathit{TR}), (\mathit{CM}), (\mathit{EA})\}$.
- `Papers.arxiv_2607_15664.derives_varphi1`–`Papers.arxiv_2607_15664.derives_varphi5`,
  `Papers.arxiv_2607_15664.derives_B_of_c1_c2_c3`,
  `Papers.arxiv_2607_15664.derivesW'_varphi1`–`Papers.arxiv_2607_15664.derivesW'_varphi5`:
  derivations of the conjunction laws $\mathcal{B}$.

## Source correspondence

- `main-v9-eng-arXiv.tex`, `sec:3`, `sec:4`, `sec:before:5`:
  `derivesWOp`, `derivesW'Op`, `IsAdequate`, `IsClosedUnderR''`.
- `sec:A` / `1:IG`: `derives_varphi1`–`derives_varphi5`, `derives_B_of_c1_c2_c3`,
  `derivesW'_varphi1`–`derivesW'_varphi5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

universe u

section ProofSystems

variable {α : Type u}

/-- Cut / transitivity for `DerivesW`. -/
theorem DerivesW.bind {X Y : Set (WFormula α)} (hXY : ∀ ψ ∈ X, DerivesW Y ψ) {φ : WFormula α}
    (h : DerivesW X φ) : DerivesW Y φ := by
  induction h with
  | ax1 φ => exact DerivesW.ax1 φ
  | ax2 φ ψ => exact DerivesW.ax2 φ ψ
  | hyp hφ => exact hXY _ hφ
  | tr _ _ ih₁ ih₂ => exact DerivesW.tr ih₁ ih₂
  | cm _ _ ih₁ ih₂ => exact DerivesW.cm ih₁ ih₂
  | ad _ _ ih₁ ih₂ => exact DerivesW.ad ih₁ ih₂
  | cv _ _ ih₁ ih₂ => exact DerivesW.cv ih₁ ih₂
  | mp _ _ ih₁ ih₂ => exact DerivesW.mp ih₁ ih₂
  | ea _ ih => exact DerivesW.ea ih

/-- Monotonicity of `DerivesW` in the premise set. -/
theorem DerivesW.mono {X Y : Set (WFormula α)} (hXY : X ⊆ Y) {φ : WFormula α}
    (h : DerivesW X φ) : DerivesW Y φ :=
  h.bind (fun _ hφ ↦ DerivesW.hyp (hXY hφ))

/-- Cut / transitivity for `DerivesW'`. -/
theorem DerivesW'.bind {X Y : Set (WFormula α)} (hXY : ∀ ψ ∈ X, DerivesW' Y ψ) {φ : WFormula α}
    (h : DerivesW' X φ) : DerivesW' Y φ := by
  induction h with
  | ax1 φ => exact DerivesW'.ax1 φ
  | ax2 φ ψ => exact DerivesW'.ax2 φ ψ
  | hyp hφ => exact hXY _ hφ
  | tr _ _ ih₁ ih₂ => exact DerivesW'.tr ih₁ ih₂
  | cm _ _ ih₁ ih₂ => exact DerivesW'.cm ih₁ ih₂
  | ad _ _ ih₁ ih₂ => exact DerivesW'.ad ih₁ ih₂
  | cv _ _ ih₁ ih₂ => exact DerivesW'.cv ih₁ ih₂
  | ea _ ih => exact DerivesW'.ea ih

/-- Monotonicity of `DerivesW'` in the premise set. -/
theorem DerivesW'.mono {X Y : Set (WFormula α)} (hXY : X ⊆ Y) {φ : WFormula α}
    (h : DerivesW' X φ) : DerivesW' Y φ :=
  h.bind (fun _ hφ ↦ DerivesW'.hyp (hXY hφ))

/-- Every `DerivesW'`-derivation is a `DerivesW`-derivation. -/
theorem DerivesW'.toDerivesW {X : Set (WFormula α)} {φ : WFormula α} (h : DerivesW' X φ) :
    DerivesW X φ := by
  induction h with
  | ax1 φ => exact DerivesW.ax1 φ
  | ax2 φ ψ => exact DerivesW.ax2 φ ψ
  | hyp hφ => exact DerivesW.hyp hφ
  | tr _ _ ih₁ ih₂ => exact DerivesW.tr ih₁ ih₂
  | cm _ _ ih₁ ih₂ => exact DerivesW.cm ih₁ ih₂
  | ad _ _ ih₁ ih₂ => exact DerivesW.ad ih₁ ih₂
  | cv _ _ ih₁ ih₂ => exact DerivesW.cv ih₁ ih₂
  | ea _ ih => exact DerivesW.ea ih

/-- `logicW'` is contained in `logicW`. -/
theorem logicW'_subset_logicW : (logicW' : Set (WFormula α)) ⊆ logicW :=
  fun _ h ↦ h.toDerivesW

/-- Substitutions preserve `DerivesW`. -/
theorem DerivesW.subst (ε : WSubst α) {X : Set (WFormula α)} {φ : WFormula α}
    (h : DerivesW X φ) : DerivesW (WFormula.subst ε '' X) (φ.subst ε) := by
  induction h with
  | ax1 φ => simpa [WFormula.subst_imp, WFormula.subst_and] using DerivesW.ax1 (φ.subst ε)
  | ax2 φ ψ =>
    simpa [WFormula.subst_imp, WFormula.subst_and] using DerivesW.ax2 (φ.subst ε) (ψ.subst ε)
  | hyp hφ => exact DerivesW.hyp ⟨_, hφ, rfl⟩
  | tr _ _ ih₁ ih₂ => exact DerivesW.tr ih₁ ih₂
  | cm _ _ ih₁ ih₂ => exact DerivesW.cm ih₁ ih₂
  | ad _ _ ih₁ ih₂ => exact DerivesW.ad ih₁ ih₂
  | cv _ _ ih₁ ih₂ => exact DerivesW.cv ih₁ ih₂
  | mp _ _ ih₁ ih₂ => exact DerivesW.mp ih₁ ih₂
  | ea _ ih => exact DerivesW.ea ih

/-- Substitutions preserve `DerivesW'`. -/
theorem DerivesW'.subst (ε : WSubst α) {X : Set (WFormula α)} {φ : WFormula α}
    (h : DerivesW' X φ) : DerivesW' (WFormula.subst ε '' X) (φ.subst ε) := by
  induction h with
  | ax1 φ => simpa [WFormula.subst_imp, WFormula.subst_and] using DerivesW'.ax1 (φ.subst ε)
  | ax2 φ ψ =>
    simpa [WFormula.subst_imp, WFormula.subst_and] using DerivesW'.ax2 (φ.subst ε) (ψ.subst ε)
  | hyp hφ => exact DerivesW'.hyp ⟨_, hφ, rfl⟩
  | tr _ _ ih₁ ih₂ => exact DerivesW'.tr ih₁ ih₂
  | cm _ _ ih₁ ih₂ => exact DerivesW'.cm ih₁ ih₂
  | ad _ _ ih₁ ih₂ => exact DerivesW'.ad ih₁ ih₂
  | cv _ _ ih₁ ih₂ => exact DerivesW'.cv ih₁ ih₂
  | ea _ ih => exact DerivesW'.ea ih

/-- `logicW` is substitution-invariant. -/
theorem logicW_isInvariant : IsInvariant (logicW : Set (WFormula α)) := by
  rw [isInvariant_iff]
  intro ε φ hφ
  simpa using DerivesW.subst ε hφ

/-- `logicW'` is substitution-invariant. -/
theorem logicW'_isInvariant : IsInvariant (logicW' : Set (WFormula α)) := by
  rw [isInvariant_iff]
  intro ε φ hφ
  simpa using DerivesW'.subst ε hφ

/-- Closure operator associated with the full proof system `DerivesW`. -/
def derivesWOp : ClosureOperator (Set (WFormula α)) :=
  ClosureOperator.mk₂
    (fun X ↦ {φ | DerivesW X φ})
    (fun _ _ hφ ↦ DerivesW.hyp hφ)
    (fun _ _ hXY _ hφ ↦ hφ.bind hXY)

lemma derivesWOp_def (X : Set (WFormula α)) : derivesWOp X = {φ | DerivesW X φ} := rfl

@[simp, grind =]
lemma mem_derivesWOp_iff {X : Set (WFormula α)} {φ : WFormula α} :
    φ ∈ derivesWOp X ↔ DerivesW X φ := Iff.rfl

@[simp, grind =]
lemma derivesWOp_empty : (derivesWOp (∅ : Set (WFormula α))) = logicW := rfl

/-- Closure operator associated with the `MP`-free proof system `DerivesW'`. -/
def derivesW'Op : ClosureOperator (Set (WFormula α)) :=
  ClosureOperator.mk₂
    (fun X ↦ {φ | DerivesW' X φ})
    (fun _ _ hφ ↦ DerivesW'.hyp hφ)
    (fun _ _ hXY _ hφ ↦ hφ.bind hXY)

lemma derivesW'Op_def (X : Set (WFormula α)) : derivesW'Op X = {φ | DerivesW' X φ} := rfl

@[simp, grind =]
lemma mem_derivesW'Op_iff {X : Set (WFormula α)} {φ : WFormula α} :
    φ ∈ derivesW'Op X ↔ DerivesW' X φ := Iff.rfl

@[simp, grind =]
lemma derivesW'Op_empty : (derivesW'Op (∅ : Set (WFormula α))) = logicW' := rfl

/-- `logicW` satisfies conditions `(C1)`–`(C3)`. -/
theorem logicW_isC1C2C3 : IsC1C2C3 (logicW : Set (WFormula α)) :=
  ⟨logicW_isInvariant,
    fun φ ↦ DerivesW.ax1 φ,
    fun φ ψ ↦ DerivesW.ax2 φ ψ,
    fun h₁ h₂ ↦ DerivesW.tr h₁ h₂,
    fun h₁ h₂ ↦ DerivesW.cm h₁ h₂,
    fun h₁ h₂ ↦ DerivesW.ad h₁ h₂,
    fun h₁ h₂ ↦ DerivesW.cv h₁ h₂,
    fun h₁ h₂ ↦ DerivesW.mp h₁ h₂,
    fun h ↦ DerivesW.ea h⟩

/-- Any set containing `X` and `{Ax1, Ax2}` and closed under `R` contains `derivesWOp X`. -/
theorem derivesWOp_subset_of_closed {X L : Set (WFormula α)} (hXL : X ⊆ L) (hL : IsC1C2C3 L) :
    derivesWOp X ⊆ L := by
  intro φ hφ
  rcases hL with ⟨_, hAx1, hAx2, hTR, hCM, hAD, hCV, hMP, hEA⟩
  induction hφ with
  | ax1 ψ => exact hAx1 ψ
  | ax2 ψ χ => exact hAx2 ψ χ
  | hyp hMem => exact hXL hMem
  | tr _ _ ih₁ ih₂ => exact hTR ih₁ ih₂
  | cm _ _ ih₁ ih₂ => exact hCM ih₁ ih₂
  | ad _ _ ih₁ ih₂ => exact hAD ih₁ ih₂
  | cv _ _ ih₁ ih₂ => exact hCV ih₁ ih₂
  | mp _ _ ih₁ ih₂ => exact hMP ih₁ ih₂
  | ea _ ih => exact hEA ih

/-- Any set satisfying `(C1)`–`(C3)` contains `logicW`. -/
theorem logicW_subset_of_isC1C2C3 {L : Set (WFormula α)} (hL : IsC1C2C3 L) :
    (logicW : Set (WFormula α)) ⊆ L :=
  derivesWOp_subset_of_closed (Set.empty_subset L) hL

/-- Every formula in `logicW` is a classical tautology. -/
theorem logicW_subset_classicalTautologies :
    (logicW : Set (WFormula α)) ⊆ ClassicalTautologies α :=
  logicW_subset_of_isC1C2C3 classicalTautologies_isC1C2C3

/-- Every formula in `logicW'` is a classical tautology. -/
theorem logicW'_subset_classicalTautologies :
    (logicW' : Set (WFormula α)) ⊆ ClassicalTautologies α :=
  logicW'_subset_logicW.trans logicW_subset_classicalTautologies

/-- Closure of a set of formulas under the inference rules `R'' = {AD, SL, SR}`:
adjunction, left simplification (`φ ∧ ψ / ψ`), and right simplification (`φ ∧ ψ / φ`). -/
def IsClosedUnderR'' (T : Set (WFormula α)) : Prop :=
  (∀ {φ ψ : WFormula α}, φ ∈ T → ψ ∈ T → φ.and ψ ∈ T) ∧
  (∀ {φ ψ : WFormula α}, φ.and ψ ∈ T → ψ ∈ T) ∧
  (∀ {φ ψ : WFormula α}, φ.and ψ ∈ T → φ ∈ T)

lemma isClosedUnderR''_def (T : Set (WFormula α)) :
    IsClosedUnderR'' T =
      ((∀ {φ ψ : WFormula α}, φ ∈ T → ψ ∈ T → φ.and ψ ∈ T) ∧
        (∀ {φ ψ : WFormula α}, φ.and ψ ∈ T → ψ ∈ T) ∧
        (∀ {φ ψ : WFormula α}, φ.and ψ ∈ T → φ ∈ T)) := rfl

@[simp, grind =]
lemma isClosedUnderR''_iff {T : Set (WFormula α)} :
    IsClosedUnderR'' T ↔
      (∀ {φ ψ : WFormula α}, φ ∈ T → ψ ∈ T → φ.and ψ ∈ T) ∧
      (∀ {φ ψ : WFormula α}, φ.and ψ ∈ T → ψ ∈ T) ∧
      (∀ {φ ψ : WFormula α}, φ.and ψ ∈ T → φ ∈ T) := Iff.rfl

end ProofSystems

section AdequateDef

variable {α : Type u} [DecidableEq α]

/-- A set of formulas `U` is adequate (well-structured) if:
1. whenever `α₀ → β₀ ∈ U`, we have `K(β₀) \ U ⊆ K(α₀) \ U`;
2. `α₀ ∈ U ∧ β₀ ∈ U ↔ α₀ ∧ β₀ ∈ U`;
3. `U` is substitution-invariant. -/
def IsAdequate (U : Set (WFormula α)) : Prop :=
  (∀ {α₀ β₀ : WFormula α}, α₀.imp β₀ ∈ U →
    (β₀.elemConj : Set (WFormula α)) \ U ⊆ (α₀.elemConj : Set (WFormula α)) \ U) ∧
  (∀ {α₀ β₀ : WFormula α}, (α₀ ∈ U ∧ β₀ ∈ U) ↔ α₀.and β₀ ∈ U) ∧
  IsInvariant U

lemma isAdequate_def (U : Set (WFormula α)) :
    IsAdequate U =
      ((∀ {α₀ β₀ : WFormula α}, α₀.imp β₀ ∈ U →
          (β₀.elemConj : Set (WFormula α)) \ U ⊆ (α₀.elemConj : Set (WFormula α)) \ U) ∧
        (∀ {α₀ β₀ : WFormula α}, (α₀ ∈ U ∧ β₀ ∈ U) ↔ α₀.and β₀ ∈ U) ∧
        IsInvariant U) := rfl

@[simp, grind =]
lemma isAdequate_iff {U : Set (WFormula α)} :
    IsAdequate U ↔
      (∀ {α₀ β₀ : WFormula α}, α₀.imp β₀ ∈ U →
        (β₀.elemConj : Set (WFormula α)) \ U ⊆ (α₀.elemConj : Set (WFormula α)) \ U) ∧
      (∀ {α₀ β₀ : WFormula α}, (α₀ ∈ U ∧ β₀ ∈ U) ↔ α₀.and β₀ ∈ U) ∧
      IsInvariant U := Iff.rfl

end AdequateDef

section Lemma1IG

variable {α : Type u}

/-- Core closure assumption: a set `L` containing `Ax1` and `Ax2` and closed under `TR`, `CM`,
and `EA`. -/
def IsClosedAxTRCMAndEA (L : Set (WFormula α)) : Prop :=
  (∀ φ : WFormula α, φ.imp (φ.and φ) ∈ L) ∧
  (∀ φ ψ : WFormula α, (φ.and ψ).imp ψ ∈ L) ∧
  (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → ψ.imp χ ∈ L → φ.imp χ ∈ L) ∧
  (∀ {φ₁ ψ₁ φ₂ ψ₂ : WFormula α},
    φ₁.imp ψ₁ ∈ L → φ₂.imp ψ₂ ∈ L → (φ₁.and φ₂).imp (ψ₁.and ψ₂) ∈ L) ∧
  (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → (φ.and χ).imp ψ ∈ L)

lemma isClosedAxTRCMAndEA_def (L : Set (WFormula α)) :
    IsClosedAxTRCMAndEA L =
      ((∀ φ : WFormula α, φ.imp (φ.and φ) ∈ L) ∧
        (∀ φ ψ : WFormula α, (φ.and ψ).imp ψ ∈ L) ∧
        (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → ψ.imp χ ∈ L → φ.imp χ ∈ L) ∧
        (∀ {φ₁ ψ₁ φ₂ ψ₂ : WFormula α},
          φ₁.imp ψ₁ ∈ L → φ₂.imp ψ₂ ∈ L → (φ₁.and φ₂).imp (ψ₁.and ψ₂) ∈ L) ∧
        (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → (φ.and χ).imp ψ ∈ L)) := rfl

@[simp, grind =]
lemma isClosedAxTRCMAndEA_iff {L : Set (WFormula α)} :
    IsClosedAxTRCMAndEA L ↔
      (∀ φ : WFormula α, φ.imp (φ.and φ) ∈ L) ∧
      (∀ φ ψ : WFormula α, (φ.and ψ).imp ψ ∈ L) ∧
      (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → ψ.imp χ ∈ L → φ.imp χ ∈ L) ∧
      (∀ {φ₁ ψ₁ φ₂ ψ₂ : WFormula α},
        φ₁.imp ψ₁ ∈ L → φ₂.imp ψ₂ ∈ L → (φ₁.and φ₂).imp (ψ₁.and ψ₂) ∈ L) ∧
      (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → (φ.and χ).imp ψ ∈ L) := Iff.rfl

/-- Any set satisfying `(C1)`–`(C3)` satisfies `IsClosedAxTRCMAndEA`. -/
theorem IsC1C2C3.isClosedAxTRCMAndEA {L : Set (WFormula α)} (hL : IsC1C2C3 L) :
    IsClosedAxTRCMAndEA L :=
  ⟨hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.2.2.2⟩

/-- `{φ | DerivesW' X φ}` satisfies `IsClosedAxTRCMAndEA` for any premise set `X`. -/
theorem derivesW'_isClosedAxTRCMAndEA (X : Set (WFormula α)) :
    IsClosedAxTRCMAndEA {φ | DerivesW' X φ} :=
  ⟨fun φ ↦ DerivesW'.ax1 φ,
    fun φ ψ ↦ DerivesW'.ax2 φ ψ,
    fun h₁ h₂ ↦ DerivesW'.tr h₁ h₂,
    fun h₁ h₂ ↦ DerivesW'.cm h₁ h₂,
    fun h ↦ DerivesW'.ea h⟩

/-- `logicW'` satisfies `IsClosedAxTRCMAndEA`. -/
theorem logicW'_isClosedAxTRCMAndEA : IsClosedAxTRCMAndEA (logicW' : Set (WFormula α)) :=
  derivesW'_isClosedAxTRCMAndEA ∅

/-- Reflexivity schema ($\varphi_1$): `φ → φ ∈ L`. -/
theorem derives_varphi1 {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L) (φ : WFormula α) :
    φ.imp φ ∈ L :=
  hL.2.2.1 (hL.1 φ) (hL.2.1 φ φ)

/-- Left projection schema ($\varphi_2$): `φ ∧ ψ → φ ∈ L`. -/
theorem derives_varphi2 {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L) (φ ψ : WFormula α) :
    (φ.and ψ).imp φ ∈ L :=
  hL.2.2.2.2 (derives_varphi1 hL φ)

/-- Conjunction commutativity schema ($\varphi_3$): `φ ∧ ψ → ψ ∧ φ ∈ L`. -/
theorem derives_varphi3 {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L) (φ ψ : WFormula α) :
    (φ.and ψ).imp (ψ.and φ) ∈ L :=
  hL.2.2.1 (hL.1 (φ.and ψ)) (hL.2.2.2.1 (hL.2.1 φ ψ) (derives_varphi2 hL φ ψ))

/-- Conjunction introduction on implications: if `φ → ψ ∈ L` and `φ → χ ∈ L`, then
`φ → ψ ∧ χ ∈ L`. -/
theorem derives_imp_and {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L) {φ ψ χ : WFormula α}
    (h₁ : φ.imp ψ ∈ L) (h₂ : φ.imp χ ∈ L) : φ.imp (ψ.and χ) ∈ L :=
  hL.2.2.1 (hL.1 φ) (hL.2.2.2.1 h₁ h₂)

/-- Right weakening of the antecedent: if `ψ → χ ∈ L`, then `φ ∧ ψ → χ ∈ L`. -/
theorem derives_ea_left {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L) {φ ψ χ : WFormula α}
    (h : ψ.imp χ ∈ L) : (φ.and ψ).imp χ ∈ L :=
  hL.2.2.1 (hL.2.1 φ ψ) h

/-- Left-to-right conjunction associativity schema ($\varphi_4$):
`(φ ∧ ψ) ∧ χ → φ ∧ (ψ ∧ χ) ∈ L`. -/
theorem derives_varphi4 {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    (φ ψ χ : WFormula α) : ((φ.and ψ).and χ).imp (φ.and (ψ.and χ)) ∈ L :=
  let h2 := derives_varphi2 hL (φ.and ψ) χ
  derives_imp_and hL (hL.2.2.1 h2 (derives_varphi2 hL φ ψ))
    (derives_imp_and hL (hL.2.2.1 h2 (hL.2.1 φ ψ)) (hL.2.1 (φ.and ψ) χ))

/-- Right-to-left conjunction associativity schema ($\varphi_5$):
`φ ∧ (ψ ∧ χ) → (φ ∧ ψ) ∧ χ ∈ L`. -/
theorem derives_varphi5 {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    (φ ψ χ : WFormula α) : (φ.and (ψ.and χ)).imp ((φ.and ψ).and χ) ∈ L :=
  let h2 := hL.2.1 φ (ψ.and χ)
  derives_imp_and hL
    (derives_imp_and hL (derives_varphi2 hL φ (ψ.and χ)) (hL.2.2.1 h2 (derives_varphi2 hL ψ χ)))
    (hL.2.2.1 h2 (hL.2.1 ψ χ))

/-- Every set satisfying `(C1)`–`(C3)` contains all five conjunction schemata
$\mathcal{B} = \{\varphi_1, \varphi_2, \varphi_3, \varphi_4, \varphi_5\}$. -/
theorem derives_B_of_c1_c2_c3 {L : Set (WFormula α)} (hL : IsC1C2C3 L) (φ ψ χ : WFormula α) :
    φ.imp φ ∈ L ∧
    (φ.and ψ).imp φ ∈ L ∧
    (φ.and ψ).imp (ψ.and φ) ∈ L ∧
    ((φ.and ψ).and χ).imp (φ.and (ψ.and χ)) ∈ L ∧
    (φ.and (ψ.and χ)).imp ((φ.and ψ).and χ) ∈ L :=
  ⟨derives_varphi1 hL.isClosedAxTRCMAndEA φ,
    derives_varphi2 hL.isClosedAxTRCMAndEA φ ψ,
    derives_varphi3 hL.isClosedAxTRCMAndEA φ ψ,
    derives_varphi4 hL.isClosedAxTRCMAndEA φ ψ χ,
    derives_varphi5 hL.isClosedAxTRCMAndEA φ ψ χ⟩

/-- Conjunction law $\varphi_1$ in `DerivesW'`: `φ → φ`. -/
theorem derivesW'_varphi1 (X : Set (WFormula α)) (φ : WFormula α) : DerivesW' X (φ.imp φ) :=
  derives_varphi1 (derivesW'_isClosedAxTRCMAndEA X) φ

/-- Conjunction law $\varphi_2$ in `DerivesW'`: `φ ∧ ψ → φ`. -/
theorem derivesW'_varphi2 (X : Set (WFormula α)) (φ ψ : WFormula α) :
    DerivesW' X ((φ.and ψ).imp φ) :=
  derives_varphi2 (derivesW'_isClosedAxTRCMAndEA X) φ ψ

/-- Conjunction law $\varphi_3$ in `DerivesW'`: `φ ∧ ψ → ψ ∧ φ`. -/
theorem derivesW'_varphi3 (X : Set (WFormula α)) (φ ψ : WFormula α) :
    DerivesW' X ((φ.and ψ).imp (ψ.and φ)) :=
  derives_varphi3 (derivesW'_isClosedAxTRCMAndEA X) φ ψ

/-- Conjunction law $\varphi_4$ in `DerivesW'`: `(φ ∧ ψ) ∧ χ → φ ∧ (ψ ∧ χ)`. -/
theorem derivesW'_varphi4 (X : Set (WFormula α)) (φ ψ χ : WFormula α) :
    DerivesW' X (((φ.and ψ).and χ).imp (φ.and (ψ.and χ))) :=
  derives_varphi4 (derivesW'_isClosedAxTRCMAndEA X) φ ψ χ

/-- Conjunction law $\varphi_5$ in `DerivesW'`: `φ ∧ (ψ ∧ χ) → (φ ∧ ψ) ∧ χ`. -/
theorem derivesW'_varphi5 (X : Set (WFormula α)) (φ ψ χ : WFormula α) :
    DerivesW' X ((φ.and (ψ.and χ)).imp ((φ.and ψ).and χ)) :=
  derives_varphi5 (derivesW'_isClosedAxTRCMAndEA X) φ ψ χ

end Lemma1IG

end Papers.arxiv_2607_15664
