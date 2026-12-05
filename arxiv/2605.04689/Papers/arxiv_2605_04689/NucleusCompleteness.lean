module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, David Pym, Eike Ritter, Edmund
   Robinson, "Continuations and Completeness in Proof-theoretic Semantics", arXiv:2605.04689,
   https://arxiv.org/abs/2605.04689. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04689.SandqvistEncoding
public import Papers.arxiv_2605_04689.NucleiHeyting

/-!
# Sandqvist's Nucleus Semantics, Equivalence Theorem, and Completeness

This module formalizes Section 8 (`sec:Completeness2`) and the completeness direction of
Theorem `sec:s-and-c` from Section 2 (`sec:PtSbasics`) of
`main.tex` (`arXiv:2605.04689`) inside
`namespace Papers.«arxiv-2605.04689»`:
1. The Sandqvist nucleus $J(x) = \bigwedge_{b \in \At} (x \to \db{b}) \to \db{b}$ on
   $\worlds^\uparrow = \mathrm{OrderDual}\,(\mathrm{UpperSet}\,(\mathrm{Base}\,\At))$
   (`BaseExtension.sandqvistNucleus`), together with $J(\db{a}) = \db{a}$.
2. The Section 8 lemma identifying Sandqvist's base-extension support `B.Support φ` with the
   `sandqvistNucleus`-twisted interpretation
   `nucleusEval (sandqvistNucleus At) (baseHeytingVal At) φ` and standard Heyting evaluation in the
   sublocale `Set.range (sandqvistNucleus At)`.
3. Proposition `prop:prop-equiv-atom`: for every base `B ⊇ sandqvistBase At`, a formula is
   semantically equivalent to its oval atom (`B.Support (.var φ) ↔ B.Support (φ.map IntFormula.var)`
   and its `nucleusEval` form), together with the finite-subformula analogue for
   `sandqvistRestrictedBase F oval`.
4. Proposition `prop:completeness` (`sandqvistBase_completeness` and
   `sandqvistBase_completeness_list`) and the full soundness-and-completeness Theorem `sec:s-and-c`
   (`njProves_iff_validEntails` over `[Infinite At]`).

## Main declarations

- `BaseExtension.sandqvistNucleus`, `BaseExtension.sandqvistNucleus_apply`,
  `BaseExtension.sandqvistNucleus_apply_baseHeytingVal`: Sandqvist's nucleus $J$ on
  $\worlds^\uparrow$.
- `BaseExtension.mem_ofDual_nucleusEval_sandqvistNucleus_iff_support`,
  `BaseExtension.mem_ofDual_eval_sandqvistNucleus_range_iff_support`: Section 8 equivalence between
  $J$-twisted Heyting interpretation and Sandqvist base-extension support.
- `BaseExtension.support_oval_iff_support_map`,
  `BaseExtension.mem_ofDual_eval_oval_iff_nucleusEval`,
  `BaseExtension.sandqvistRestrictedBase_support_oval_iff_support`: Proposition
  `prop:prop-equiv-atom` and its subformula-restricted variant.
- `BaseExtension.sandqvistBase_completeness`, `BaseExtension.sandqvistBase_completeness_list`:
  Proposition `prop:completeness` via the 3-step reduction.
- `njProves_iff_validEntails`, `intProvable_finset_iff_validEntails`: soundness and completeness
  of intuitionistic natural deduction with respect to Sandqvist base-extension validity
  (`sec:s-and-c`).

## Source correspondence

- `main.tex` (`\label{sec:Completeness2}`):
  - Nucleus $J(x) = \bigwedge_{b \in \At} (x \to \db{b}) \to \db{b}$ and $J\db{a} = \db{a}$
    (lines 1163–1170): `BaseExtension.sandqvistNucleus`, `BaseExtension.sandqvistNucleus_apply`,
    `BaseExtension.sandqvistNucleus_apply_baseHeytingVal`.
  - Section 8 characterization lemma (lines 1173–1213):
    `BaseExtension.nucleusEval_sandqvistNucleus_bot`,
    `BaseExtension.nucleusEval_sandqvistNucleus_or`,
    `BaseExtension.mem_ofDual_nucleusEval_sandqvistNucleus_iff_support`.
  - `\label{prop:prop-equiv-atom}` (lines 1230–1279):
    `BaseExtension.support_oval_iff_support_map`,
    `BaseExtension.mem_ofDual_eval_oval_iff_nucleusEval`.
  - `\label{prop:completeness}` (lines 1285–1306):
    `BaseExtension.sandqvistBase_completeness`, `BaseExtension.sandqvistBase_completeness_list`.
- `main.tex` (`\label{sec:PtSbasics}`, `\label{sec:s-and-c}`,
  line 396): `njProves_iff_validEntails`, `intProvable_finset_iff_validEntails`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2605_04689

namespace BaseExtension

section DualUpperSetHelpers

variable {At : Type u}

private def baseIci (B : Base At) : OrderDual (UpperSet (Base At)) :=
  OrderDual.toDual ⟨{C : Base At | B ⊆ C}, fun _ _ h h' ↦ h'.trans h⟩

private lemma ofDual_le_ofDual_iff {X Y : OrderDual (UpperSet (Base At))} :
    X ≤ Y ↔ ∀ C : Base At,
      C ∈ (OrderDual.ofDual X : UpperSet (Base At)) →
      C ∈ (OrderDual.ofDual Y : UpperSet (Base At)) :=
  Iff.rfl

private lemma baseIci_le_iff {B : Base At} {X : OrderDual (UpperSet (Base At))} :
    baseIci B ≤ X ↔ B ∈ (OrderDual.ofDual X : UpperSet (Base At)) :=
  ⟨fun h ↦ h Set.Subset.rfl, fun h _ hBC ↦ (OrderDual.ofDual X).upper hBC h⟩

private lemma mem_ofDual_inf_iff {B : Base At} {X Y : OrderDual (UpperSet (Base At))} :
    B ∈ (OrderDual.ofDual (X ⊓ Y) : UpperSet (Base At)) ↔
      B ∈ (OrderDual.ofDual X : UpperSet (Base At)) ∧
      B ∈ (OrderDual.ofDual Y : UpperSet (Base At)) := by
  rw [← baseIci_le_iff, le_inf_iff, baseIci_le_iff, baseIci_le_iff]

private lemma mem_ofDual_iInf_iff {ι : Sort*} {B : Base At}
    {f : ι → OrderDual (UpperSet (Base At))} :
    B ∈ (OrderDual.ofDual (⨅ i, f i) : UpperSet (Base At)) ↔
      ∀ i, B ∈ (OrderDual.ofDual (f i) : UpperSet (Base At)) := by
  rw [← baseIci_le_iff, le_iInf_iff]
  exact forall_congr' fun _ ↦ baseIci_le_iff

private lemma mem_ofDual_himp_iff {B : Base At} {X Y : OrderDual (UpperSet (Base At))} :
    B ∈ (OrderDual.ofDual (X ⇨ Y) : UpperSet (Base At)) ↔
      ∀ C : Base At, B ⊆ C →
        C ∈ (OrderDual.ofDual X : UpperSet (Base At)) →
        C ∈ (OrderDual.ofDual Y : UpperSet (Base At)) := by
  rw [← baseIci_le_iff, le_himp_iff, ofDual_le_ofDual_iff]
  refine ⟨fun h C hBC hCX ↦ h C (mem_ofDual_inf_iff.mpr ⟨hBC, hCX⟩), fun h C hC ↦ ?_⟩
  rcases mem_ofDual_inf_iff.mp hC with ⟨hBC, hCX⟩
  exact h C hBC hCX

end DualUpperSetHelpers

section SandqvistNucleus

variable {At : Type u}

/-- Sandqvist's nucleus $J(x) = \bigwedge_{b \in \At} (x \to \db{b}) \to \db{b}$ on the complete
Heyting algebra $\worlds^\uparrow = \mathrm{OrderDual}\,(\mathrm{UpperSet}\,(\mathrm{Base}\,\At))$
(Section 8 of `main.tex`). -/
def sandqvistNucleus (At : Type u) : Nucleus (OrderDual (UpperSet (Base At))) :=
  ⨅ b : At, Nucleus.codenseNucleus (baseHeytingVal At b)

/-- Definitional unfolding of `sandqvistNucleus`. -/
lemma sandqvistNucleus_def (At : Type u) :
    sandqvistNucleus At = ⨅ b : At, Nucleus.codenseNucleus (baseHeytingVal At b) := rfl

/-- Pointwise evaluation formula for `sandqvistNucleus`. -/
theorem sandqvistNucleus_apply (x : OrderDual (UpperSet (Base At))) :
    sandqvistNucleus At x = ⨅ b : At, (x ⇨ baseHeytingVal At b) ⇨ baseHeytingVal At b := by
  rw [sandqvistNucleus_def, iInf_nuclei_apply]
  simp only [codenseNucleus_apply]

/-- Atoms are fixed by `sandqvistNucleus`: $J\db{a} = \db{a}$ (Section 8, lines 1168–1170 and
1183). -/
theorem sandqvistNucleus_apply_baseHeytingVal (a : At) :
    sandqvistNucleus At (baseHeytingVal At a) = baseHeytingVal At a := by
  refine le_antisymm ?_ (sandqvistNucleus At).le_apply
  rw [sandqvistNucleus_apply]
  calc (⨅ b : At, (baseHeytingVal At a ⇨ baseHeytingVal At b) ⇨ baseHeytingVal At b)
    _ ≤ (baseHeytingVal At a ⇨ baseHeytingVal At a) ⇨ baseHeytingVal At a := iInf_le _ a
    _ = ⊤ ⇨ baseHeytingVal At a := by rw [himp_self]
    _ = baseHeytingVal At a := top_himp

/-- Algebraic falsum identity in the `sandqvistNucleus`-twisted interpretation (Section 8, lines
1186–1193): $\db{\bot}_J = \bigwedge_{b \in \At} \db{b}$. -/
theorem nucleusEval_sandqvistNucleus_bot (At : Type u) :
    nucleusEval (sandqvistNucleus At) (baseHeytingVal At) .bot =
      ⨅ b : At, baseHeytingVal At b := by
  rw [nucleusEval_bot, sandqvistNucleus_apply]
  simp only [bot_himp, top_himp]

/-- Algebraic disjunction identity in the `sandqvistNucleus`-twisted interpretation (Section 8,
lines 1198–1202):
$\db{\phi \vee \psi}_J = \bigwedge_{b \in \At} ((\db{\phi}_J \to \db{b}) \sqcap (\db{\psi}_J \to
\db{b})) \to \db{b}$. -/
theorem nucleusEval_sandqvistNucleus_or (φ ψ : IntFormula At) :
    nucleusEval (sandqvistNucleus At) (baseHeytingVal At) (φ.or ψ) =
      ⨅ b : At,
        ((nucleusEval (sandqvistNucleus At) (baseHeytingVal At) φ ⇨ baseHeytingVal At b) ⊓
         (nucleusEval (sandqvistNucleus At) (baseHeytingVal At) ψ ⇨ baseHeytingVal At b)) ⇨
          baseHeytingVal At b := by
  rw [nucleusEval_or, sandqvistNucleus_apply]
  refine iInf_congr fun b ↦ ?_
  rw [sup_himp_distrib]

/-- **Section 8 Lemma (lines 1173–1213 of `main.tex`)**: Sandqvist's base-extension support relation
`B.Support φ` coincides with the `sandqvistNucleus`-twisted interpretation in
`OrderDual (UpperSet (Base At))`. -/
theorem mem_ofDual_nucleusEval_sandqvistNucleus_iff_support
    (B : Base At) (φ : IntFormula At) :
    B ∈ (OrderDual.ofDual (nucleusEval (sandqvistNucleus At) (baseHeytingVal At) φ) :
        UpperSet (Base At)) ↔ B.Support φ := by
  induction φ generalizing B with
  | var a =>
    rw [nucleusEval_var, sandqvistNucleus_apply_baseHeytingVal, mem_ofDual_baseHeytingVal_iff,
      Base.support_var]
  | bot =>
    rw [nucleusEval_sandqvistNucleus_bot, mem_ofDual_iInf_iff, Base.support_bot]
    exact forall_congr' fun b ↦ mem_ofDual_baseHeytingVal_iff B b
  | and φ₁ φ₂ ih₁ ih₂ =>
    rw [nucleusEval_and, mem_ofDual_inf_iff, Base.support_and, ih₁ B, ih₂ B]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [nucleusEval_imp, mem_ofDual_himp_iff, Base.support_imp]
    refine forall_congr' fun C ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ C) (ih₂ C)
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [nucleusEval_sandqvistNucleus_or, mem_ofDual_iInf_iff, Base.support_or]
    refine forall_congr' fun b ↦ ?_
    rw [mem_ofDual_himp_iff]
    refine forall_congr' fun C ↦ imp_congr_right fun _ ↦ ?_
    rw [mem_ofDual_inf_iff, mem_ofDual_himp_iff, mem_ofDual_himp_iff, and_imp,
      mem_ofDual_baseHeytingVal_iff, Base.support_var]
    refine imp_congr ?_ (imp_congr ?_ Iff.rfl)
    · rw [Base.supportInf_iff]
      refine ⟨fun h₁ D hCD hD₁ ↦ ?_, fun h₁ D hCD hD₁ ↦ ?_⟩
      · rw [Base.support_var, ← mem_ofDual_baseHeytingVal_iff]
        exact h₁ D hCD ((ih₁ D).mpr (hD₁ φ₁ (Set.mem_singleton φ₁)))
      · rw [mem_ofDual_baseHeytingVal_iff]
        exact (Base.support_var D b).mp (h₁ D hCD fun θ hθ ↦ by
          rcases Set.mem_singleton_iff.mp hθ with rfl
          exact (ih₁ D).mp hD₁)
    · rw [Base.supportInf_iff]
      refine ⟨fun h₂ D hCD hD₂ ↦ ?_, fun h₂ D hCD hD₂ ↦ ?_⟩
      · rw [Base.support_var, ← mem_ofDual_baseHeytingVal_iff]
        exact h₂ D hCD ((ih₂ D).mpr (hD₂ φ₂ (Set.mem_singleton φ₂)))
      · rw [mem_ofDual_baseHeytingVal_iff]
        exact (Base.support_var D b).mp (h₂ D hCD fun θ hθ ↦ by
          rcases Set.mem_singleton_iff.mp hθ with rfl
          exact (ih₂ D).mp hD₂)

/-- Equivalent formulation in `Set.range (sandqvistNucleus At)`: `B.Support φ` holds iff `B`
belongs to the canonical evaluation `φ.eval` in `Set.range (sandqvistNucleus At)`. -/
theorem mem_ofDual_eval_sandqvistNucleus_range_iff_support
    (B : Base At) (φ : IntFormula At) :
    B ∈ (OrderDual.ofDual
        ((φ.eval (fun a ↦ (sandqvistNucleus At).restrict (baseHeytingVal At a)) :
          Set.range (sandqvistNucleus At)) : OrderDual (UpperSet (Base At))) :
        UpperSet (Base At)) ↔ B.Support φ := by
  rw [← nucleusEval_eq_coe_eval_range]
  exact mem_ofDual_nucleusEval_sandqvistNucleus_iff_support B φ

end SandqvistNucleus

section PropEquivAtom

variable {At : Type u}

/-- **Sandqvist's condition $(\dagger)$ / Proposition `prop:prop-equiv-atom` (support form)**:
for every base `B ⊇ sandqvistBase At` and every proposition `φ : IntFormula At`,
`B.Support (.var φ) ↔ B.Support (φ.map IntFormula.var)`. -/
theorem support_oval_iff_support_map {B : Base (IntFormula At)}
    (hNB : sandqvistBase At ⊆ B) (φ : IntFormula At) :
    B.Support (.var φ) ↔ B.Support (φ.map IntFormula.var) := by
  induction φ generalizing B with
  | var a => rfl
  | bot =>
    rw [IntFormula.map_bot, Base.support_var, Base.support_bot]
    refine ⟨fun hbot c ↦ ?_, fun h ↦ h .bot⟩
    exact Base.Derives.app (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.botE c trivial)))
      fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using hbot
  | and φ₁ φ₂ ih₁ ih₂ =>
    rw [IntFormula.map_and, Base.support_and, Base.support_var, ← ih₁ hNB, ← ih₂ hNB,
      Base.support_var, Base.support_var]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    · exact Base.Derives.app
        (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.andEL (ψ := φ₂) trivial trivial)))
        fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using h
    · exact Base.Derives.app
        (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.andER (φ := φ₁) trivial trivial)))
        fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using h
    · refine Base.Derives.app
        (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.andI trivial trivial trivial)))
        fun p hp ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simpa using ‹_›
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [IntFormula.map_imp, Base.support_imp, Base.support_var]
    refine ⟨fun himp C hBC hC₁ ↦ ?_, fun h ↦ ?_⟩
    · have hNC : sandqvistBase At ⊆ C := hNB.trans hBC
      have hC₁' : C.Derives ∅ φ₁ := (Base.support_var C φ₁).mp ((ih₁ hNC).mpr hC₁)
      have himpC : C.Derives ∅ (φ₁.imp φ₂) := Base.derives_mono_base hBC himp
      have hC₂' : C.Derives ∅ φ₂ :=
        Base.Derives.app
          (hNC ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.impE trivial trivial trivial)))
          fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> simpa using ‹_›
      exact (ih₂ hNC).mp ((Base.support_var C φ₂).mpr hC₂')
    · refine Base.Derives.app
        (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.impI trivial trivial trivial)))
        fun p hp ↦ ?_
      rcases List.mem_singleton.mp hp with rfl
      have hpre : B.Derives ({φ₁} ∪ ∅) φ₂ := by
        rw [Base.derives_union_iff_forall_extension]
        intro C hBC hC₁
        have hNC : sandqvistBase At ⊆ C := hNB.trans hBC
        have hC₁' : C.Support (φ₁.map IntFormula.var) :=
          (ih₁ hNC).mp ((Base.support_var C φ₁).mpr (hC₁ φ₁ (Set.mem_singleton φ₁)))
        exact (Base.support_var C φ₂).mp ((ih₂ hNC).mpr (h C hBC hC₁'))
      simpa using hpre
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [IntFormula.map_or, Base.support_or, Base.support_var]
    refine ⟨fun hor a C hBC h₁ h₂ ↦ ?_, fun hor ↦ ?_⟩
    · have hNC : sandqvistBase At ⊆ C := hNB.trans hBC
      refine (Base.support_var C a).mp <| Base.Derives.app
        (hNC ((mem_sandqvistBase_iff).mpr
          (IsSandqvistRule.orE (φ := φ₁) (ψ := φ₂) a trivial trivial trivial)))
        fun p hp ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simpa using Base.derives_mono_base hBC hor
      · have hpre : C.Derives ({φ₁} ∪ ∅) a := by
          rw [Base.derives_union_iff_forall_extension]
          intro D hCD hD₁
          have hND : sandqvistBase At ⊆ D := hNC.trans hCD
          have hD₁' : D.Support (φ₁.map IntFormula.var) :=
            (ih₁ hND).mp ((Base.support_var D φ₁).mpr (hD₁ φ₁ (Set.mem_singleton φ₁)))
          exact (Base.support_var D a).mp (h₁ D hCD (by simpa using hD₁'))
        simpa using hpre
      · have hpre : C.Derives ({φ₂} ∪ ∅) a := by
          rw [Base.derives_union_iff_forall_extension]
          intro D hCD hD₂
          have hND : sandqvistBase At ⊆ D := hNC.trans hCD
          have hD₂' : D.Support (φ₂.map IntFormula.var) :=
            (ih₂ hND).mp ((Base.support_var D φ₂).mpr (hD₂ φ₂ (Set.mem_singleton φ₂)))
          exact (Base.support_var D a).mp (h₂ D hCD (by simpa using hD₂'))
        simpa using hpre
    · refine hor (φ₁.or φ₂) B Set.Subset.rfl ?_ ?_
      · intro D hBD hD₁
        have hND : sandqvistBase At ⊆ D := hNB.trans hBD
        have hD₁' : D.Derives ∅ φ₁ :=
          (Base.support_var D φ₁).mp ((ih₁ hND).mpr (by simpa using hD₁))
        exact Base.Derives.app
          (hND ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.orIL (ψ := φ₂) trivial trivial)))
          fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using hD₁'
      · intro D hBD hD₂
        have hND : sandqvistBase At ⊆ D := hNB.trans hBD
        have hD₂' : D.Derives ∅ φ₂ :=
          (Base.support_var D φ₂).mp ((ih₂ hND).mpr (by simpa using hD₂))
        exact Base.Derives.app
          (hND ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.orIR (φ := φ₁) trivial trivial)))
          fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using hD₂'

/-- **Proposition (`prop:prop-equiv-atom`, Section 8 of `main.tex`, lines 1230–1235)**:
for every base `B ⊇ sandqvistBase At` and every proposition `φ : IntFormula At`,
$\base{B} \in \db{\Oval{\phi}} = \db{\Oval{\phi}}_J$ iff $\base{B} \in \db{\phi}_J$. -/
theorem mem_ofDual_eval_oval_iff_nucleusEval
    {B : Base (IntFormula At)} (hNB : sandqvistBase At ⊆ B) (φ : IntFormula At) :
    (B ∈ (OrderDual.ofDual ((IntFormula.var φ).eval (baseHeytingVal (IntFormula At))) :
        UpperSet (Base (IntFormula At))) ↔
      B ∈ (OrderDual.ofDual
        (nucleusEval (sandqvistNucleus (IntFormula At)) (baseHeytingVal (IntFormula At))
          (.var φ)) : UpperSet (Base (IntFormula At)))) ∧
    (B ∈ (OrderDual.ofDual
        (nucleusEval (sandqvistNucleus (IntFormula At)) (baseHeytingVal (IntFormula At))
          (.var φ)) : UpperSet (Base (IntFormula At))) ↔
      B ∈ (OrderDual.ofDual
        (nucleusEval (sandqvistNucleus (IntFormula At)) (baseHeytingVal (IntFormula At))
          (φ.map IntFormula.var)) : UpperSet (Base (IntFormula At)))) := by
  refine ⟨?_, ?_⟩
  · rw [nucleusEval_var, sandqvistNucleus_apply_baseHeytingVal, eval_baseHeytingVal_var]
  · rw [mem_ofDual_nucleusEval_sandqvistNucleus_iff_support B (.var φ),
      mem_ofDual_nucleusEval_sandqvistNucleus_iff_support B (φ.map IntFormula.var)]
    exact support_oval_iff_support_map hNB φ

/-- Subformula-restricted version of Proposition `prop:prop-equiv-atom`:
if `F : Set (IntFormula At)` is subformula-closed, `oval : IntFormula At → At` agrees with the
identity on atoms occurring in `F`, `sandqvistRestrictedBase F oval ⊆ B`, and `φ ∈ F`, then
`B.Support (.var (oval φ)) ↔ B.Support φ`. -/
theorem sandqvistRestrictedBase_support_oval_iff_support
    {F : Set (IntFormula At)} {oval : IntFormula At → At}
    (hclosed : ∀ {α β : IntFormula At}, α ∈ F → IntFormula.IsSubformula β α → β ∈ F)
    (hvar : ∀ a : At, IntFormula.var a ∈ F → oval (.var a) = a)
    {B : Base At} (hFB : sandqvistRestrictedBase F oval ⊆ B)
    {φ : IntFormula At} (hφ : φ ∈ F) :
    B.Support (.var (oval φ)) ↔ B.Support φ := by
  induction φ generalizing B with
  | var a => rw [hvar a hφ]
  | bot =>
    rw [Base.support_var, Base.support_bot]
    refine ⟨fun hbot c ↦ ?_, fun h ↦ h (oval .bot)⟩
    exact Base.Derives.app
      (hFB ((mem_sandqvistRestrictedBase_iff).mpr (IsSandqvistRule.botE c hφ)))
      fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using hbot
  | and φ₁ φ₂ ih₁ ih₂ =>
    have h₁ : φ₁ ∈ F := hclosed hφ ((IntFormula.IsSubformula.refl φ₁).and_left φ₂)
    have h₂ : φ₂ ∈ F := hclosed hφ ((IntFormula.IsSubformula.refl φ₂).and_right φ₁)
    rw [Base.support_and, Base.support_var, ← ih₁ hFB h₁, ← ih₂ hFB h₂,
      Base.support_var, Base.support_var]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hd₁, hd₂⟩ ↦ ?_⟩
    · exact Base.Derives.app
        (hFB ((mem_sandqvistRestrictedBase_iff).mpr (IsSandqvistRule.andEL hφ h₁)))
        fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using h
    · exact Base.Derives.app
        (hFB ((mem_sandqvistRestrictedBase_iff).mpr (IsSandqvistRule.andER hφ h₂)))
        fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using h
    · refine Base.Derives.app
        (hFB ((mem_sandqvistRestrictedBase_iff).mpr (IsSandqvistRule.andI hφ h₁ h₂)))
        fun p hp ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simpa using ‹_›
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have h₁ : φ₁ ∈ F := hclosed hφ ((IntFormula.IsSubformula.refl φ₁).imp_left φ₂)
    have h₂ : φ₂ ∈ F := hclosed hφ ((IntFormula.IsSubformula.refl φ₂).imp_right φ₁)
    rw [Base.support_imp, Base.support_var]
    refine ⟨fun himp C hBC hC₁ ↦ ?_, fun h ↦ ?_⟩
    · have hFC : sandqvistRestrictedBase F oval ⊆ C := hFB.trans hBC
      have hC₁' : C.Derives ∅ (oval φ₁) := (Base.support_var C _).mp ((ih₁ hFC h₁).mpr hC₁)
      have himpC : C.Derives ∅ (oval (φ₁.imp φ₂)) := Base.derives_mono_base hBC himp
      have hC₂' : C.Derives ∅ (oval φ₂) :=
        Base.Derives.app
          (hFC ((mem_sandqvistRestrictedBase_iff).mpr (IsSandqvistRule.impE hφ h₁ h₂)))
          fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> simpa using ‹_›
      exact (ih₂ hFC h₂).mp ((Base.support_var C _).mpr hC₂')
    · refine Base.Derives.app
        (hFB ((mem_sandqvistRestrictedBase_iff).mpr (IsSandqvistRule.impI hφ h₁ h₂)))
        fun p hp ↦ ?_
      rcases List.mem_singleton.mp hp with rfl
      have hpre : B.Derives ({oval φ₁} ∪ ∅) (oval φ₂) := by
        rw [Base.derives_union_iff_forall_extension]
        intro C hBC hC₁
        have hFC : sandqvistRestrictedBase F oval ⊆ C := hFB.trans hBC
        have hC₁' : C.Support φ₁ :=
          (ih₁ hFC h₁).mp ((Base.support_var C _).mpr (hC₁ _ (Set.mem_singleton _)))
        exact (Base.support_var C _).mp ((ih₂ hFC h₂).mpr (h C hBC hC₁'))
      simpa using hpre
  | or φ₁ φ₂ ih₁ ih₂ =>
    have h₁ : φ₁ ∈ F := hclosed hφ ((IntFormula.IsSubformula.refl φ₁).or_left φ₂)
    have h₂ : φ₂ ∈ F := hclosed hφ ((IntFormula.IsSubformula.refl φ₂).or_right φ₁)
    rw [Base.support_or, Base.support_var]
    refine ⟨fun hor a C hBC ha₁ ha₂ ↦ ?_, fun hor ↦ ?_⟩
    · have hFC : sandqvistRestrictedBase F oval ⊆ C := hFB.trans hBC
      refine (Base.support_var C a).mp <| Base.Derives.app
        (hFC ((mem_sandqvistRestrictedBase_iff).mpr (IsSandqvistRule.orE a hφ h₁ h₂)))
        fun p hp ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simpa using Base.derives_mono_base hBC hor
      · have hpre : C.Derives ({oval φ₁} ∪ ∅) a := by
          rw [Base.derives_union_iff_forall_extension]
          intro D hCD hD₁
          have hFD : sandqvistRestrictedBase F oval ⊆ D := hFC.trans hCD
          have hD₁' : D.Support φ₁ :=
            (ih₁ hFD h₁).mp ((Base.support_var D _).mpr (hD₁ _ (Set.mem_singleton _)))
          exact (Base.support_var D a).mp (ha₁ D hCD (by simpa using hD₁'))
        simpa using hpre
      · have hpre : C.Derives ({oval φ₂} ∪ ∅) a := by
          rw [Base.derives_union_iff_forall_extension]
          intro D hCD hD₂
          have hFD : sandqvistRestrictedBase F oval ⊆ D := hFC.trans hCD
          have hD₂' : D.Support φ₂ :=
            (ih₂ hFD h₂).mp ((Base.support_var D _).mpr (hD₂ _ (Set.mem_singleton _)))
          exact (Base.support_var D a).mp (ha₂ D hCD (by simpa using hD₂'))
        simpa using hpre
    · refine hor (oval (φ₁.or φ₂)) B Set.Subset.rfl ?_ ?_
      · intro D hBD hD₁
        have hFD : sandqvistRestrictedBase F oval ⊆ D := hFB.trans hBD
        have hD₁' : D.Derives ∅ (oval φ₁) :=
          (Base.support_var D _).mp ((ih₁ hFD h₁).mpr (by simpa using hD₁))
        exact Base.Derives.app
          (hFD ((mem_sandqvistRestrictedBase_iff).mpr (IsSandqvistRule.orIL hφ h₁)))
          fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using hD₁'
      · intro D hBD hD₂
        have hFD : sandqvistRestrictedBase F oval ⊆ D := hFB.trans hBD
        have hD₂' : D.Derives ∅ (oval φ₂) :=
          (Base.support_var D _).mp ((ih₂ hFD h₂).mpr (by simpa using hD₂))
        exact Base.Derives.app
          (hFD ((mem_sandqvistRestrictedBase_iff).mpr (IsSandqvistRule.orIR hφ h₂)))
          fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using hD₂'

end PropEquivAtom

section Completeness

variable {At : Type u}

/-- **Proposition (`prop:completeness`, Section 8 of `main.tex`)**:
if `Φ ⊩_N ψ` over the oval encoding into `sandqvistBase At`, then `IntProvable Φ ψ`.
Proof follows the exact three-step reduction in Section 8:
1. `prop:prop-equiv-atom`: translate to atomic support inference over `IntFormula At`;
2. `lem:support-eq-derives-atoms`: reduce to atomic derivability in `sandqvistBase At`;
3. `prop:validity-reflection` (plus finite-context extraction): conclude `IntProvable Φ ψ`. -/
theorem sandqvistBase_completeness (Φ : Set (IntFormula At)) (ψ : IntFormula At)
    (h : (sandqvistBase At).SupportInf ((IntFormula.map IntFormula.var) '' Φ)
      (ψ.map IntFormula.var)) :
    IntProvable Φ ψ := by
  classical
  have hstep1 : (sandqvistBase At).SupportInf (IntFormula.var '' Φ) (.var ψ) := by
    intro C hNC hCΦ
    refine (support_oval_iff_support_map hNC ψ).mpr (h C hNC ?_)
    rintro _ ⟨φ, hφ, rfl⟩
    exact (support_oval_iff_support_map hNC φ).mp (hCΦ (.var φ) (Set.mem_image_of_mem _ hφ))
  have hstep2 : (sandqvistBase At).Derives Φ ψ :=
    (Base.supportInf_var_iff_derives (sandqvistBase At) Φ ψ).mp hstep1
  rcases Base.derives_iff_exists_finset_subset.mp hstep2 with ⟨Q₀, hQ₀sub, hQ₀fin⟩
  have hstep2' : (sandqvistBase At).Derives {θ | θ ∈ Q₀.toList} ψ := by
    have hset : ({θ | θ ∈ Q₀.toList} : Set (IntFormula At)) = (Q₀ : Set (IntFormula At)) := by
      ext θ; simp
    rw [hset]
    exact Base.derivesFin_iff_derives.mp hQ₀fin
  have hstep3 : NJProves Q₀.toList ψ :=
    (sandqvistBase_derives_iff_njProves Q₀.toList ψ).mp hstep2'
  have hprov : IntProvable {θ | θ ∈ Q₀.toList} ψ :=
    (njProves_iff_intProvable Q₀.toList ψ).mp hstep3
  exact hprov.mono fun θ hθ ↦ hQ₀sub (Finset.mem_coe.mpr (Finset.mem_toList.mp hθ))

/-- List-context specialization of `sandqvistBase_completeness`:
if `Γ ⊩_N ψ` over `sandqvistBase At`, then `NJProves Γ ψ`. -/
theorem sandqvistBase_completeness_list (Γ : List (IntFormula At)) (ψ : IntFormula At)
    (h : (sandqvistBase At).SupportInf ((IntFormula.map IntFormula.var) '' {θ | θ ∈ Γ})
      (ψ.map IntFormula.var)) :
    NJProves Γ ψ :=
  (njProves_iff_intProvable Γ ψ).mpr (sandqvistBase_completeness {θ | θ ∈ Γ} ψ h)

end Completeness

end BaseExtension

section MainSoundnessAndCompleteness

open BaseExtension

/-- **Theorem (`sec:s-and-c`, Section 2 of `main.tex`, line 396)**:
over any infinite atom type `At`, intuitionistic natural deduction `NJProves Γ ψ` is sound and
complete with respect to Sandqvist base-extension validity `Base.ValidEntails {θ | θ ∈ Γ} ψ`. -/
theorem njProves_iff_validEntails {At : Type u} [Infinite At]
    (Γ : List (IntFormula At)) (ψ : IntFormula At) :
    NJProves Γ ψ ↔ Base.ValidEntails {θ | θ ∈ Γ} ψ := by
  classical
  refine ⟨njProves_sound_valid, fun hval ↦ ?_⟩
  let F : Finset (IntFormula At) := ctxSubformulas Γ ψ
  obtain ⟨oval, hvar, hinj⟩ := exists_finset_oval_embedding F
  let NF : Base At := sandqvistRestrictedBase (F : Set (IntFormula At)) oval
  have hclosed : ∀ {α β : IntFormula At},
      α ∈ (F : Set (IntFormula At)) → IntFormula.IsSubformula β α →
      β ∈ (F : Set (IntFormula At)) := fun {α β} hα hβ ↦
    ctxSubformulas_closed hα (mem_intSubformulas_iff.mpr hβ)
  have hvar' : ∀ a : At, IntFormula.var a ∈ (F : Set (IntFormula At)) → oval (.var a) = a :=
    fun a ha ↦ hvar a ha
  have hsupp : NF.SupportInf {θ | θ ∈ Γ} ψ := hval NF
  have hstep1 : NF.SupportInf (IntFormula.var '' (oval '' {θ | θ ∈ Γ})) (.var (oval ψ)) := by
    intro C hNFC hCΓ
    refine (sandqvistRestrictedBase_support_oval_iff_support hclosed hvar' hNFC
      (mem_ctxSubformulas_goal Γ ψ)).mpr (hsupp C hNFC fun θ hθ ↦ ?_)
    exact (sandqvistRestrictedBase_support_oval_iff_support hclosed hvar' hNFC
      (mem_ctxSubformulas_of_mem hθ)).mp
        (hCΓ (.var (oval θ)) ⟨oval θ, ⟨θ, hθ, rfl⟩, rfl⟩)
  have hstep2 : NF.Derives (oval '' {θ | θ ∈ Γ}) (oval ψ) :=
    (Base.supportInf_var_iff_derives NF (oval '' {θ | θ ∈ Γ}) (oval ψ)).mp hstep1
  exact sandqvistRestrictedBase_derives_to_njProves hinj
    (fun θ hθ ↦ mem_ctxSubformulas_of_mem hθ) (mem_ctxSubformulas_goal Γ ψ) hstep2

/-- Finite-set formulation of `njProves_iff_validEntails` against `IntProvable`. -/
theorem intProvable_finset_iff_validEntails {At : Type u} [Infinite At]
    (Γ : Finset (IntFormula At)) (ψ : IntFormula At) :
    IntProvable (Γ : Set (IntFormula At)) ψ ↔ Base.ValidEntails (Γ : Set (IntFormula At)) ψ := by
  have hset : ({θ | θ ∈ Γ.toList} : Set (IntFormula At)) = (Γ : Set (IntFormula At)) := by
    ext θ; simp
  rw [← hset, ← njProves_iff_intProvable]
  exact njProves_iff_validEntails Γ.toList ψ

section Witnesses

/-- Non-vacuity witness on `At = ℕ`: disjunction commutativity is valid in Sandqvist
base-extension semantics. -/
theorem validEntails_or_comm_nat :
    Base.ValidEntails {((IntFormula.var (0 : ℕ)).or (.var 1))}
      ((IntFormula.var (1 : ℕ)).or (.var 0)) := by
  have hnj : NJProves [((IntFormula.var (0 : ℕ)).or (.var 1))]
      ((IntFormula.var (1 : ℕ)).or (.var 0)) :=
    ⟨.orE (.hyp List.mem_cons_self) (.orIR (.hyp List.mem_cons_self))
      (.orIL (.hyp List.mem_cons_self))⟩
  have hlist := (njProves_iff_validEntails [((IntFormula.var (0 : ℕ)).or (.var 1))]
    ((IntFormula.var (1 : ℕ)).or (.var 0))).mp hnj
  simpa using hlist

/-- Separation witness on `At = ℕ`: classical Peirce's law is not valid in Sandqvist
base-extension semantics, witnessing non-collapse of completeness. -/
theorem not_validEntails_peirce_nat :
    ¬ Base.ValidEntails (∅ : Set (IntFormula ℕ))
      ((((IntFormula.var (0 : ℕ)).imp (.var 1)).imp (.var 0)).imp (.var 0)) := by
  intro hval
  have hval' : Base.ValidEntails {θ | θ ∈ ([] : List (IntFormula ℕ))}
      ((((IntFormula.var (0 : ℕ)).imp (.var 1)).imp (.var 0)).imp (.var 0)) := by
    simpa using hval
  have hnj := (njProves_iff_validEntails ([] : List (IntFormula ℕ))
    ((((IntFormula.var (0 : ℕ)).imp (.var 1)).imp (.var 0)).imp (.var 0))).mpr hval'
  have hev := njProves_eval_eq_top (H := Fin 3)
    (v := fun n ↦ match n with | 0 => 1 | _ => 0) hnj (fun _ hmem ↦ by cases hmem)
  change ((((1 : Fin 3) ⇨ 0) ⇨ 1) ⇨ 1) = ⊤ at hev
  revert hev
  decide

/-- Concrete `sandqvistNucleus` witness on `At = ℕ`: the empty base does not belong to
`nucleusEval (sandqvistNucleus ℕ) (baseHeytingVal ℕ) .bot`. -/
theorem not_mem_ofDual_nucleusEval_sandqvistNucleus_bot_empty_nat :
    ¬ ((∅ : Base ℕ) ∈ (OrderDual.ofDual
      (nucleusEval (sandqvistNucleus ℕ) (baseHeytingVal ℕ) .bot) : UpperSet (Base ℕ))) := by
  rw [mem_ofDual_nucleusEval_sandqvistNucleus_iff_support, Base.support_bot]
  intro h
  have h0 : (∅ : Base ℕ).Derives ∅ 0 := h 0
  suffices key : ∀ {Q : Set ℕ} {a : ℕ}, (∅ : Base ℕ).Derives Q a → a ∈ Q from
    Set.notMem_empty 0 (key h0)
  intro Q a ha
  induction ha with
  | ref hmem => exact hmem
  | app hr _ _ => exact (Set.notMem_empty _ hr).elim

end Witnesses

end MainSoundnessAndCompleteness

end Papers.arxiv_2605_04689
