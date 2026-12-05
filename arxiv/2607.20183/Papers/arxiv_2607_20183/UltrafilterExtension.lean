module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Fervari, Santiago Figueira, Gabriel
   Goren-Roig, and Leonardo Torres, "Basic Model Theory for Path Predicate Modal Logic",
   arXiv:2607.20183 (v1), https://arxiv.org/abs/2607.20183 (published in EPTCS 449, 2026,
   pp. 89-105, doi:10.4204/EPTCS.449.6). Original paper copyright (c) 2026 Raul Fervari, Santiago
   Figueira, Gabriel Goren-Roig, and Leonardo Torres, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Papers.arxiv_2607_20183.Defs

import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Hennessy–Milner Classes and Ultrafilter Extensions for $\mathsf{PPML}$

Finitely branching structures, $\mathsf{PPML}$-saturated structures, Hennessy–Milner theorems,
completion operators $m_R$ and $l_R$, the valuation-based ultrafilter extension
$\mathfrak{A}^{\mathrm{ue}}$, the truth lemma, saturation of $\mathfrak{A}^{\mathrm{ue}}$ (proved
directly via finite subsets of $\Sigma$ for arbitrary, possibly uncountable signatures and formula
sets), and the characterization of $\mathsf{PPML}$-equivalence via bisimilarity in ultrafilter
extensions.

## Main declarations

- `PPML.IsFinitelyBranching`, `PPML.IsFinitelyBranching.of_finite`,
  `PPML.IsFinitelyBranching.edgeSucc_finite`, `PPML.IsFinitelyBranching.isPPMLSaturated`,
  `PPML.IsFinitelyBranching.bisimilar_of_equiv`, `PPML.IsFinitelyBranching.equiv_iff_bisimilar`.
- `PPML.relSucc`, `PPML.edgeSucc`, `PPML.SatisfiableIn`, `PPML.FinitelySatisfiableIn`,
  `PPML.IsPPMLSaturated`, `PPML.IsPPMLSaturated.isBisimulation_equiv`,
  `PPML.IsPPMLSaturated.bisimilar_of_equiv`, `PPML.IsPPMLSaturated.equiv_iff_bisimilar`.
- `PPML.mOp`, `PPML.lOp`, `PPML.extension_dia_eq_mOp`, `PPML.lOp_eq_compl_mOp_compl`,
  `PPML.lOp_iInter`, `PPML.lOp_inter`, `PPML.lOp_sInter`.
- `PPML.UltrafilterExt`, `PPML.UltrafilterExt.equivUltrafilter`,
  `PPML.UltrafilterExt.principal`, `PPML.instStructureUltrafilterExt`, `PPML.lPreimage`,
  `PPML.edge_ultrafilterExt_iff_lPreimage_subset`, `PPML.edge_ultrafilterExt_iff_forall_lOp`.
- `PPML.Formula.satisfies_ultrafilterExt_iff`, `PPML.exampleModel_lOp_empty_ne_empty`.
- `PPML.equiv_ultrafilterExt_principal`, `PPML.isPPMLSaturated_ultrafilterExt`,
  `PPML.equiv_iff_bisimilar_ultrafilterExt`.
- `PPML.exampleModel_isFinitelyBranching`, `PPML.exampleModel_isPPMLSaturated`,
  `PPML.exampleModel_bisimilar_ultrafilterExt_two_three`, `PPML.InfBranchState`,
  `PPML.infBranchEdge`, `PPML.infBranchStructure`, `PPML.infBranchStructure_equiv_roots`,
  `PPML.infBranchStructure_not_bisimilar_roots`, `PPML.infBranchStructure_not_isPPMLSaturated`,
  `PPML.infBranchStructure_not_isFinitelyBranching`,
  `PPML.infBranchStructure_bisimilar_ultrafilterExt_roots`.

## Source correspondence

- Source paper: `arXiv:2607.20183v1` (`ultrafilter.tex`, Section 3).
- Theorem 8 (`ultrafilter.tex:9-20`): `PPML.IsFinitelyBranching`,
  `PPML.IsFinitelyBranching.bisimilar_of_equiv`, `PPML.IsFinitelyBranching.equiv_iff_bisimilar`.
- Definition 9 (`ultrafilter.tex:31-41`): `PPML.relSucc`,
  `PPML.edgeSucc`, `PPML.SatisfiableIn`, `PPML.FinitelySatisfiableIn`, `PPML.IsPPMLSaturated`.
- Theorem 10 (`ultrafilter.tex:45-58`):
  `PPML.IsPPMLSaturated.isBisimulation_equiv`, `PPML.IsPPMLSaturated.bisimilar_of_equiv`,
  `PPML.IsPPMLSaturated.equiv_iff_bisimilar`.
- Definition 11 (`ultrafilter.tex:66-76`): `PPML.mOp`, `PPML.lOp`,
  `PPML.mOp_eq_nonempty_inter`, `PPML.lOp_eq_subset`.
- Proposition 12 (`ultrafilter.tex:90-110`):
  `PPML.extension_dia_eq_mOp`, `PPML.lOp_eq_compl_mOp_compl`, `PPML.lOp_iInter`,
  `PPML.lOp_inter`, `PPML.lOp_sInter`.
- Definition 13 (`ultrafilter.tex:116-123`): `PPML.UltrafilterExt`,
  `PPML.UltrafilterExt.principal`, `PPML.instStructureUltrafilterExt`.
- Lemma 14 (`ultrafilter.tex:128-166`): `PPML.lPreimage`,
  `PPML.edge_ultrafilterExt_iff_lPreimage_subset`, `PPML.edge_ultrafilterExt_iff_forall_lOp`.
- Proposition 15 (`ultrafilter.tex:188-221`):
  `PPML.Formula.satisfies_ultrafilterExt_iff`.
- Lemma 16 (`ultrafilter.tex:467-484`):
  `PPML.equiv_ultrafilterExt_principal`.
- Proposition 17 (`ultrafilter.tex:576-593`):
  `PPML.isPPMLSaturated_ultrafilterExt`.
- Theorem 18 (`ultrafilter.tex:597-632`):
  `PPML.equiv_iff_bisimilar_ultrafilterExt`.
-/

@[expose] public section

universe u w w₁ w₂

namespace Papers.arxiv_2607_20183

namespace PPML

/-! ### Finitely Branching and $\mathsf{PPML}$-Saturated Structures -/

section FinitelyBranchingAndSaturation

/-- A $\sigma$-structure $A$ is finitely branching if every point $a \in A$ has finitely many
$E$-successors. -/
def IsFinitelyBranching (σ : Signature.{u}) (A : Type w) [σ.toLanguage.Structure A] : Prop :=
  ∀ a : A, {b : A | Edge σ a b}.Finite

lemma isFinitelyBranching_def (σ : Signature.{u}) (A : Type w) [σ.toLanguage.Structure A] :
    IsFinitelyBranching σ A = ∀ a : A, {b : A | Edge σ a b}.Finite := rfl

@[simp, grind =] theorem isFinitelyBranching_iff {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] :
    IsFinitelyBranching σ A ↔ ∀ a : A, {b : A | Edge σ a b}.Finite := Iff.rfl

/-- Every $\sigma$-structure on a finite domain is finitely branching. -/
theorem IsFinitelyBranching.of_finite {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] [Finite A] : IsFinitelyBranching σ A :=
  fun _ ↦ Set.toFinite _

/-- The set $R(s) = \{sa \in A^+ \mid (\mathrm{last}(s), a) \in R\}$ of $R$-successor valuations
of $s \in A^+$. -/
def relSucc {A : Type w} (R : A → A → Prop) (s : Valuation A) : Set (Valuation A) :=
  {t | ∃ a : A, R (valLast s) a ∧ t = valSnoc s a}

lemma relSucc_def {A : Type w} (R : A → A → Prop) (s : Valuation A) :
    relSucc R s = {t | ∃ a : A, R (valLast s) a ∧ t = valSnoc s a} := rfl

@[simp, grind =] theorem mem_relSucc_iff {A : Type w} {R : A → A → Prop} {s t : Valuation A} :
    t ∈ relSucc R s ↔ ∃ a : A, R (valLast s) a ∧ t = valSnoc s a := Iff.rfl

/-- A snoc-extended valuation $sa$ belongs to $R(s)$ if and only if
$(\mathrm{last}(s), a) \in R$. -/
theorem valSnoc_mem_relSucc_iff {A : Type w} {R : A → A → Prop} {s : Valuation A} {a : A} :
    valSnoc s a ∈ relSucc R s ↔ R (valLast s) a := by
  simp [mem_relSucc_iff, valSnoc_inj]

/-- The set $E^A(s) = \{sa \in A^+ \mid \mathrm{last}(s) \prec a\}$ of $E$-successor valuations
of $s$ in a $\sigma$-structure $A$. -/
def edgeSucc (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A] (s : Valuation A) :
    Set (Valuation A) :=
  relSucc (Edge σ) s

lemma edgeSucc_def (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A] (s : Valuation A) :
    edgeSucc σ s = relSucc (Edge σ) s := rfl

@[simp, grind =] theorem mem_edgeSucc_iff {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] {s t : Valuation A} :
    t ∈ edgeSucc σ s ↔ ∃ a : A, Edge σ (valLast s) a ∧ t = valSnoc s a := Iff.rfl

/-- A snoc-extended valuation $sa$ belongs to $E^A(s)$ if and only if $\mathrm{last}(s) \prec a$. -/
theorem valSnoc_mem_edgeSucc_iff {σ : Signature.{u}} {A : Type w} [σ.toLanguage.Structure A]
    {s : Valuation A} {a : A} :
    valSnoc s a ∈ edgeSucc σ s ↔ Edge σ (valLast s) a :=
  valSnoc_mem_relSucc_iff

/-- In a finitely branching $\sigma$-structure, every valuation has finitely many
$E$-successor valuations. -/
theorem IsFinitelyBranching.edgeSucc_finite {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (hA : IsFinitelyBranching σ A) (s : Valuation A) :
    (edgeSucc σ s).Finite := by
  have hEq : edgeSucc σ s = valSnoc s '' {a : A | Edge σ (valLast s) a} := by
    ext t; simp [mem_edgeSucc_iff, eq_comm]
  rw [hEq]
  exact (hA (valLast s)).image (valSnoc s)

/-- A set of formulas $\Gamma$ is satisfiable in $X \subseteq A^+$ if some valuation $s \in X$
satisfies every formula in $\Gamma$. -/
def SatisfiableIn (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A]
    (X : Set (Valuation A)) (Γ : Set (Formula σ)) : Prop :=
  ∃ s ∈ X, ∀ φ ∈ Γ, φ.Satisfies s

lemma satisfiableIn_def (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A]
    (X : Set (Valuation A)) (Γ : Set (Formula σ)) :
    SatisfiableIn σ X Γ = (∃ s ∈ X, ∀ φ ∈ Γ, φ.Satisfies s) := rfl

@[simp, grind =] theorem satisfiableIn_iff {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] {X : Set (Valuation A)} {Γ : Set (Formula σ)} :
    SatisfiableIn σ X Γ ↔ ∃ s ∈ X, ∀ φ ∈ Γ, φ.Satisfies s := Iff.rfl

/-- A set of formulas $\Gamma$ is finitely satisfiable in $X \subseteq A^+$ if every finite subset
of $\Gamma$ is satisfiable in $X$. -/
def FinitelySatisfiableIn (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A]
    (X : Set (Valuation A)) (Γ : Set (Formula σ)) : Prop :=
  ∀ Δ : Finset (Formula σ), (Δ : Set (Formula σ)) ⊆ Γ → SatisfiableIn σ X (Δ : Set (Formula σ))

lemma finitelySatisfiableIn_def (σ : Signature.{u}) {A : Type w} [σ.toLanguage.Structure A]
    (X : Set (Valuation A)) (Γ : Set (Formula σ)) :
    FinitelySatisfiableIn σ X Γ =
      ∀ Δ : Finset (Formula σ), (Δ : Set (Formula σ)) ⊆ Γ →
        SatisfiableIn σ X (Δ : Set (Formula σ)) := rfl

@[simp, grind =] theorem finitelySatisfiableIn_iff {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] {X : Set (Valuation A)} {Γ : Set (Formula σ)} :
    FinitelySatisfiableIn σ X Γ ↔
      ∀ Δ : Finset (Formula σ), (Δ : Set (Formula σ)) ⊆ Γ →
        SatisfiableIn σ X (Δ : Set (Formula σ)) := Iff.rfl

/-- Characterization of finite satisfiability in terms of `Set.Finite` subsets. -/
theorem finitelySatisfiableIn_iff_forall_finite {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] {X : Set (Valuation A)} {Γ : Set (Formula σ)} :
    FinitelySatisfiableIn σ X Γ ↔
      ∀ Δ : Set (Formula σ), Δ ⊆ Γ → Δ.Finite → SatisfiableIn σ X Δ := by
  refine ⟨fun h Δ hsub hfin ↦ ?_, fun h Δ hsub ↦ h Δ hsub Δ.finite_toSet⟩
  simpa only [Set.Finite.coe_toFinset] using h hfin.toFinset (by simpa using hsub)

/-- A $\sigma$-structure $A$ is $\mathsf{PPML}$-saturated if for every valuation $s \in A^+$ and
every set of formulas $\Gamma$, finite satisfiability of $\Gamma$ in $E^A(s)$ implies
satisfiability of $\Gamma$ in $E^A(s)$. -/
def IsPPMLSaturated (σ : Signature.{u}) (A : Type w) [σ.toLanguage.Structure A] : Prop :=
  ∀ (s : Valuation A) (Γ : Set (Formula σ)),
    FinitelySatisfiableIn σ (edgeSucc σ s) Γ → SatisfiableIn σ (edgeSucc σ s) Γ

lemma isPPMLSaturated_def (σ : Signature.{u}) (A : Type w) [σ.toLanguage.Structure A] :
    IsPPMLSaturated σ A = ∀ (s : Valuation A) (Γ : Set (Formula σ)),
      FinitelySatisfiableIn σ (edgeSucc σ s) Γ → SatisfiableIn σ (edgeSucc σ s) Γ := rfl

@[simp, grind =] theorem isPPMLSaturated_iff {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] :
    IsPPMLSaturated σ A ↔ ∀ (s : Valuation A) (Γ : Set (Formula σ)),
      FinitelySatisfiableIn σ (edgeSucc σ s) Γ → SatisfiableIn σ (edgeSucc σ s) Γ := Iff.rfl

/-- Every finitely branching $\sigma$-structure is $\mathsf{PPML}$-saturated. -/
theorem IsFinitelyBranching.isPPMLSaturated {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (hA : IsFinitelyBranching σ A) : IsPPMLSaturated σ A := by
  classical
  intro s Γ hfin
  by_contra hnot
  simp only [satisfiableIn_iff] at hnot
  push Not at hnot
  choose f hf_mem hf_not using fun t : edgeSucc σ s ↦ hnot t.1 t.2
  let _ : Fintype (edgeSucc σ s) := (hA.edgeSucc_finite s).fintype
  let Δ : Finset (Formula σ) := Finset.univ.image f
  have hΔ : (Δ : Set (Formula σ)) ⊆ Γ := by
    intro φ hφ
    rcases Finset.mem_image.mp hφ with ⟨t, -, rfl⟩
    exact hf_mem t
  obtain ⟨t₀, ht₀, hsat⟩ := hfin Δ hΔ
  exact hf_not ⟨t₀, ht₀⟩ (hsat _ (Finset.mem_image.mpr ⟨⟨t₀, ht₀⟩, Finset.mem_univ _, rfl⟩))

private lemma equiv_zig_of_isPPMLSaturated {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (hB : IsPPMLSaturated σ B) {s : Valuation A} {t : Valuation B}
    (h : Equiv σ s t) {a : A} (ha : Edge σ (valLast s) a) :
    ∃ b : B, Edge σ (valLast t) b ∧ Equiv σ (valSnoc s a) (valSnoc t b) := by
  let Γ : Set (Formula σ) := {φ | φ.Satisfies (valSnoc s a)}
  have hfin : FinitelySatisfiableIn σ (edgeSucc σ t) Γ := by
    intro Δ hΔ
    have hsat_s : (Formula.dia (Formula.conjList Δ.toList)).Satisfies s := by
      refine ⟨a, ha, (Formula.satisfies_conjList Δ.toList (valSnoc s a)).mpr fun φ hφ ↦ ?_⟩
      exact hΔ (Finset.mem_toList.mp hφ)
    obtain ⟨b, hb, hsat_t⟩ := (h.satisfies_iff _).mp hsat_s
    refine ⟨valSnoc t b, valSnoc_mem_edgeSucc_iff.mpr hb, fun φ hφ ↦ ?_⟩
    exact (Formula.satisfies_conjList Δ.toList (valSnoc t b)).mp hsat_t φ
      (Finset.mem_toList.mpr hφ)
  obtain ⟨t', ht', hsat⟩ := hB t Γ hfin
  rcases mem_edgeSucc_iff.mp ht' with ⟨b, hb, rfl⟩
  refine ⟨b, hb, ?_, fun φ ↦ ⟨fun hφ ↦ hsat φ hφ, fun hφ ↦ ?_⟩⟩
  · simp [h.length_eq]
  · by_contra hnot
    exact hsat (.neg φ) hnot hφ

/-- Between $\mathsf{PPML}$-saturated $\sigma$-structures $A$ and $B$, the relation of
$\mathsf{PPML}$-equivalence is a $\mathsf{PPML}$-bisimulation whenever it is nonempty. -/
theorem IsPPMLSaturated.isBisimulation_equiv {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (hA : IsPPMLSaturated σ A) (hB : IsPPMLSaturated σ B)
    (hne : ({p : Valuation A × Valuation B | Equiv σ p.1 p.2}).Nonempty) :
    IsBisimulation σ {p : Valuation A × Valuation B | Equiv σ p.1 p.2} where
  nonempty := hne
  length_eq := fun h ↦ h.length_eq
  pred := fun h R ↦ h.satisfies_iff (.rel R)
  zig := fun h _ ha ↦ equiv_zig_of_isPPMLSaturated hB h ha
  zag := fun h _ hb ↦ by
    obtain ⟨a, ha, heq⟩ := equiv_zig_of_isPPMLSaturated hA h.symm hb
    exact ⟨a, ha, heq.symm⟩

/-- Hennessy–Milner theorem for $\mathsf{PPML}$-saturated structures: equivalent valuations in
$\mathsf{PPML}$-saturated $\sigma$-structures are $\mathsf{PPML}$-bisimilar. -/
theorem IsPPMLSaturated.bisimilar_of_equiv {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (hA : IsPPMLSaturated σ A) (hB : IsPPMLSaturated σ B)
    {s : Valuation A} {t : Valuation B} (h : Equiv σ s t) : Bisimilar σ s t :=
  ⟨_, hA.isBisimulation_equiv hB ⟨(s, t), h⟩, h⟩

/-- Between $\mathsf{PPML}$-saturated $\sigma$-structures, $\mathsf{PPML}$-equivalence coincides
with $\mathsf{PPML}$-bisimilarity. -/
theorem IsPPMLSaturated.equiv_iff_bisimilar {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (hA : IsPPMLSaturated σ A) (hB : IsPPMLSaturated σ B)
    {s : Valuation A} {t : Valuation B} : Equiv σ s t ↔ Bisimilar σ s t :=
  ⟨hA.bisimilar_of_equiv hB, Bisimilar.equiv⟩

/-- Hennessy–Milner theorem for finitely branching structures: equivalent valuations in finitely
branching $\sigma$-structures are $\mathsf{PPML}$-bisimilar. -/
theorem IsFinitelyBranching.bisimilar_of_equiv {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (hA : IsFinitelyBranching σ A) (hB : IsFinitelyBranching σ B)
    {s : Valuation A} {t : Valuation B} (h : Equiv σ s t) : Bisimilar σ s t :=
  hA.isPPMLSaturated.bisimilar_of_equiv hB.isPPMLSaturated h

/-- Between finitely branching $\sigma$-structures, $\mathsf{PPML}$-equivalence coincides with
$\mathsf{PPML}$-bisimilarity. -/
theorem IsFinitelyBranching.equiv_iff_bisimilar {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (hA : IsFinitelyBranching σ A) (hB : IsFinitelyBranching σ B)
    {s : Valuation A} {t : Valuation B} : Equiv σ s t ↔ Bisimilar σ s t :=
  ⟨hA.bisimilar_of_equiv hB, Bisimilar.equiv⟩

end FinitelyBranchingAndSaturation

/-! ### Completion Operations $m_R$ and $l_R$ -/

section CompletionOperators

/-- The existential completion operator
$m_R(X) = \{s \in A^+ \mid \exists a \in A,\; sa \in X \land (\mathrm{last}(s), a) \in R\}$. -/
def mOp {A : Type w} (R : A → A → Prop) (X : Set (Valuation A)) : Set (Valuation A) :=
  {s | ∃ a : A, valSnoc s a ∈ X ∧ R (valLast s) a}

lemma mOp_def {A : Type w} (R : A → A → Prop) (X : Set (Valuation A)) :
    mOp R X = {s | ∃ a : A, valSnoc s a ∈ X ∧ R (valLast s) a} := rfl

@[simp, grind =] theorem mem_mOp_iff {A : Type w} {R : A → A → Prop} {X : Set (Valuation A)}
    {s : Valuation A} :
    s ∈ mOp R X ↔ ∃ a : A, valSnoc s a ∈ X ∧ R (valLast s) a := Iff.rfl

/-- Characterization $m_R(X) = \{s \in A^+ \mid R(s) \cap X \neq \emptyset\}$. -/
theorem mOp_eq_nonempty_inter {A : Type w} (R : A → A → Prop) (X : Set (Valuation A)) :
    mOp R X = {s | (relSucc R s ∩ X).Nonempty} := by
  ext s
  simp only [mem_mOp_iff, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, mem_relSucc_iff]
  exact ⟨fun ⟨a, hX, hR⟩ ↦ ⟨valSnoc s a, ⟨a, hR, rfl⟩, hX⟩,
    fun ⟨_, ⟨a, hR, rfl⟩, hX⟩ ↦ ⟨a, hX, hR⟩⟩

/-- The universal completion operator
$l_R(X) = \{s \in A^+ \mid \forall a \in A,\; (\mathrm{last}(s), a) \in R \to sa \in X\}$. -/
def lOp {A : Type w} (R : A → A → Prop) (X : Set (Valuation A)) : Set (Valuation A) :=
  {s | ∀ a : A, R (valLast s) a → valSnoc s a ∈ X}

lemma lOp_def {A : Type w} (R : A → A → Prop) (X : Set (Valuation A)) :
    lOp R X = {s | ∀ a : A, R (valLast s) a → valSnoc s a ∈ X} := rfl

@[simp, grind =] theorem mem_lOp_iff {A : Type w} {R : A → A → Prop} {X : Set (Valuation A)}
    {s : Valuation A} :
    s ∈ lOp R X ↔ ∀ a : A, R (valLast s) a → valSnoc s a ∈ X := Iff.rfl

/-- Characterization $l_R(X) = \{s \in A^+ \mid R(s) \subseteq X\}$. -/
theorem lOp_eq_subset {A : Type w} (R : A → A → Prop) (X : Set (Valuation A)) :
    lOp R X = {s | relSucc R s ⊆ X} := by
  ext s
  simp only [mem_lOp_iff, Set.mem_ofPred_eq, Set.subset_def, mem_relSucc_iff]
  exact ⟨fun h _ ⟨a, hR, ht⟩ ↦ ht ▸ h a hR, fun h a hR ↦ h (valSnoc s a) ⟨a, hR, rfl⟩⟩

/-- For any formula $\varphi$,
$\llbracket \Diamond \varphi \rrbracket^A = m_{E^A}(\llbracket \varphi \rrbracket^A)$. -/
theorem extension_dia_eq_mOp {σ : Signature.{u}} (A : Type w) [σ.toLanguage.Structure A]
    (φ : Formula σ) :
    (Formula.dia φ).extension A = mOp (Edge σ) (φ.extension A) := by
  ext s; simp only [Formula.mem_extension_iff, Formula.satisfies_dia, mem_mOp_iff, and_comm]

/-- Duality between $l_R$ and $m_R$: $l_R(X) = (m_R(X^c))^c$. -/
theorem lOp_eq_compl_mOp_compl {A : Type w} (R : A → A → Prop) (X : Set (Valuation A)) :
    lOp R X = (mOp R Xᶜ)ᶜ := by
  ext s
  simp only [mem_lOp_iff, Set.mem_compl_iff, mem_mOp_iff]
  push Not
  exact forall_congr' fun _ ↦ not_imp_not.symm

/-- The universal completion operator preserves the full set $A^+$. -/
@[simp] theorem lOp_univ {A : Type w} (R : A → A → Prop) : lOp R Set.univ = Set.univ := by
  ext s; simp

/-- The operator $l_R$ distributes over arbitrary indexed intersections. -/
theorem lOp_iInter {A : Type w} {ι : Sort*} (R : A → A → Prop) (X : ι → Set (Valuation A)) :
    lOp R (⋂ i, X i) = ⋂ i, lOp R (X i) := by
  ext s; simp only [mem_lOp_iff, Set.mem_iInter]
  exact ⟨fun h i a ha ↦ h a ha i, fun h a ha i ↦ h i a ha⟩

/-- The operator $l_R$ distributes over binary intersections. -/
theorem lOp_inter {A : Type w} (R : A → A → Prop) (X Y : Set (Valuation A)) :
    lOp R (X ∩ Y) = lOp R X ∩ lOp R Y := by
  ext s; simp only [mem_lOp_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun a ha ↦ (h a ha).1, fun a ha ↦ (h a ha).2⟩,
    fun ⟨hX, hY⟩ a ha ↦ ⟨hX a ha, hY a ha⟩⟩

/-- The operator $l_R$ distributes over arbitrary family intersections. -/
theorem lOp_sInter {A : Type w} (R : A → A → Prop) (S : Set (Set (Valuation A))) :
    lOp R (⋂₀ S) = ⋂ X ∈ S, lOp R X := by
  ext s; simp only [mem_lOp_iff, Set.mem_sInter, Set.mem_iInter]
  exact ⟨fun h X hX a ha ↦ h a ha X hX, fun h a ha X hX ↦ h X hX a ha⟩

end CompletionOperators

/-! ### Ultrafilter Extension $\mathfrak{A}^{\mathrm{ue}}$ -/

/-- The carrier of the ultrafilter extension $\mathfrak{A}^{\mathrm{ue}}$ of a $\sigma$-structure
$A$, consisting of ultrafilters over the valuation space $A^+$. -/
def UltrafilterExt (A : Type w) : Type w := Ultrafilter (Valuation A)

namespace UltrafilterExt

/-- View an element of `UltrafilterExt A` as an `Ultrafilter (Valuation A)`. -/
def toUltrafilter {A : Type w} (u : UltrafilterExt A) : Ultrafilter (Valuation A) := u

/-- Package an `Ultrafilter (Valuation A)` as an element of `UltrafilterExt A`. -/
def ofUltrafilter {A : Type w} (u : Ultrafilter (Valuation A)) : UltrafilterExt A := u

/-- Canonical equivalence between `UltrafilterExt A` and `Ultrafilter (Valuation A)`. -/
def equivUltrafilter (A : Type w) : UltrafilterExt A ≃ Ultrafilter (Valuation A) where
  toFun := toUltrafilter
  invFun := ofUltrafilter
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem toUltrafilter_ofUltrafilter {A : Type w}
    (u : Ultrafilter (Valuation A)) : (ofUltrafilter u).toUltrafilter = u := rfl

@[simp, grind =] theorem ofUltrafilter_toUltrafilter {A : Type w}
    (u : UltrafilterExt A) : ofUltrafilter u.toUltrafilter = u := rfl

@[simp] theorem equivUltrafilter_apply {A : Type w} (u : UltrafilterExt A) :
    equivUltrafilter A u = u.toUltrafilter := rfl

@[simp] theorem equivUltrafilter_symm_apply {A : Type w} (u : Ultrafilter (Valuation A)) :
    (equivUltrafilter A).symm u = ofUltrafilter u := rfl

@[ext] theorem ext {A : Type w} {u v : UltrafilterExt A}
    (h : ∀ X : Set (Valuation A), X ∈ u.toUltrafilter ↔ X ∈ v.toUltrafilter) : u = v :=
  Ultrafilter.ext h

/-- The principal ultrafilter $\pi_s$ generated by a valuation $s \in A^+$. -/
def principal {A : Type w} (s : Valuation A) : UltrafilterExt A := ofUltrafilter (pure s)

lemma principal_def {A : Type w} (s : Valuation A) : principal s = ofUltrafilter (pure s) := rfl

/-- The underlying ultrafilter of `principal s` is `pure s`. -/
theorem toUltrafilter_principal {A : Type w} (s : Valuation A) :
    (principal s).toUltrafilter = pure s := rfl

@[simp, grind =] theorem mem_toUltrafilter_principal {A : Type w} (s : Valuation A)
    (X : Set (Valuation A)) :
    X ∈ (principal s).toUltrafilter ↔ s ∈ X := Iff.rfl

/-- Principal ultrafilters embed `Valuation A` injectively into `UltrafilterExt A`. -/
theorem principal_injective {A : Type w} : Function.Injective (@principal A) :=
  fun _ _ h ↦ Ultrafilter.pure_injective (congrArg toUltrafilter h)

/-- If $A$ is nonempty, its ultrafilter extension `UltrafilterExt A` is nonempty. -/
instance instNonempty {A : Type w} [Nonempty A] : Nonempty (UltrafilterExt A) :=
  Nonempty.map (fun a ↦ principal (valSingleton a)) ‹Nonempty A›

end UltrafilterExt

/-- The $\sigma$-structure on the ultrafilter extension $\mathfrak{A}^{\mathrm{ue}}$:
accessibility is defined by $(u, v) \in E^{\mathfrak{A}^{\mathrm{ue}}} \iff
\forall X \in v,\; m_{E^A}(X) \in u$, and each $n$-ary relation symbol $R \in \bar{\sigma}$ holds
on $(u_1, \dots, u_n)$ if and only if $\llbracket R \rrbracket^A \in u_n$. -/
instance instStructureUltrafilterExt {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] : σ.toLanguage.Structure (UltrafilterExt A) :=
  mkStructure σ
    (fun u v ↦ ∀ X : Set (Valuation A), X ∈ v.toUltrafilter → mOp (Edge σ) X ∈ u.toUltrafilter)
    (fun R t ↦ (Formula.rel R).extension A ∈
      (t ⟨σ.arity R - 1, Nat.sub_lt (σ.arity_pos R) Nat.zero_lt_one⟩).toUltrafilter)

/-- Accessibility characterization in `UltrafilterExt A` in terms of `mOp`. -/
theorem edge_ultrafilterExt_iff_mOp {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (u v : UltrafilterExt A) :
    Edge σ u v ↔ ∀ X : Set (Valuation A), X ∈ v.toUltrafilter → mOp (Edge σ) X ∈ u.toUltrafilter :=
  edge_mkStructure σ _ _ u v

/-- Non-modal relation interpretation in `UltrafilterExt A` depends only on the last ultrafilter. -/
theorem relInterp_ultrafilterExt_iff {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (R : σ.NonModal) (t : Fin (σ.arity R) → UltrafilterExt A) :
    RelInterp σ R t ↔
      (Formula.rel R).extension A ∈
        (t ⟨σ.arity R - 1, Nat.sub_lt (σ.arity_pos R) Nat.zero_lt_one⟩).toUltrafilter :=
  relInterp_mkStructure σ _ _ R t

/-- The preimage $l_R^{-1}[u] = \{Y \subseteq A^+ \mid l_R(Y) \in u\}$ of an ultrafilter $u$
under $l_R$. -/
def lPreimage {A : Type w} (R : A → A → Prop) (u : Ultrafilter (Valuation A)) :
    Set (Set (Valuation A)) :=
  {Y | lOp R Y ∈ u}

lemma lPreimage_def {A : Type w} (R : A → A → Prop) (u : Ultrafilter (Valuation A)) :
    lPreimage R u = {Y | lOp R Y ∈ u} := rfl

@[simp, grind =] theorem mem_lPreimage_iff {A : Type w} {R : A → A → Prop}
    {u : Ultrafilter (Valuation A)} {Y : Set (Valuation A)} :
    Y ∈ lPreimage R u ↔ lOp R Y ∈ u := Iff.rfl

/-- Characterization of accessibility in $\mathfrak{A}^{\mathrm{ue}}$ via $l_{E^A}^{-1}$:
$(u, v) \in E^{\mathfrak{A}^{\mathrm{ue}}} \iff l_{E^A}^{-1}[u] \subseteq v$. -/
theorem edge_ultrafilterExt_iff_lPreimage_subset {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (u v : UltrafilterExt A) :
    Edge σ u v ↔ lPreimage (Edge σ) u.toUltrafilter ⊆ {Y | Y ∈ v.toUltrafilter} := by
  rw [edge_ultrafilterExt_iff_mOp]
  refine ⟨fun h Y hY ↦ ?_, fun h X hX ↦ ?_⟩
  · rw [mem_lPreimage_iff, lOp_eq_compl_mOp_compl, Ultrafilter.compl_mem_iff_notMem] at hY
    exact Ultrafilter.compl_notMem_iff.mp fun hYc ↦ hY (h Yᶜ hYc)
  · by_contra hmX
    have hlXc : lOp (Edge σ) Xᶜ ∈ u.toUltrafilter := by
      rw [lOp_eq_compl_mOp_compl, compl_compl]
      exact Ultrafilter.compl_mem_iff_notMem.mpr hmX
    exact Ultrafilter.compl_notMem_iff.mpr hX (h hlXc)

/-- Pointwise form of the $l_{E^A}$-characterization of accessibility in
$\mathfrak{A}^{\mathrm{ue}}$. -/
theorem edge_ultrafilterExt_iff_forall_lOp {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (u v : UltrafilterExt A) :
    Edge σ u v ↔
      ∀ Y : Set (Valuation A), lOp (Edge σ) Y ∈ u.toUltrafilter → Y ∈ v.toUltrafilter :=
  edge_ultrafilterExt_iff_lPreimage_subset u v

/-! ### Truth Lemma and Dead-End Counterexample -/

private lemma exists_lOp_inter_subset_sInter {A : Type w} {R : A → A → Prop}
    {u : Ultrafilter (Valuation A)} {Z : Set (Valuation A)} (T : Finset (Set (Valuation A)))
    (hT : (T : Set (Set (Valuation A))) ⊆ lPreimage R u ∪ {Z}) :
    ∃ Y : Set (Valuation A), lOp R Y ∈ u ∧ Y ∩ Z ⊆ ⋂₀ (T : Set (Set (Valuation A))) := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨Set.univ, by rw [lOp_univ]; exact Filter.univ_mem, by simp⟩
  | @insert X T _ ih =>
    have hX : X ∈ lPreimage R u ∪ {Z} := hT (by simp)
    have hT' : (T : Set (Set (Valuation A))) ⊆ lPreimage R u ∪ {Z} :=
      fun S hS ↦ hT (by simp [hS])
    obtain ⟨Y, hY, hsub⟩ := ih hT'
    rcases hX with hXl | rfl
    · refine ⟨X ∩ Y, ?_, fun s ⟨⟨hsX, hsY⟩, hsZ⟩ ↦ ?_⟩
      · rw [lOp_inter]; exact Filter.inter_mem hXl hY
      · simp only [Finset.coe_insert, Set.sInter_insert, Set.mem_inter_iff]
        exact ⟨hsX, hsub ⟨hsY, hsZ⟩⟩
    · refine ⟨Y, hY, fun s ⟨hsY, hsZ⟩ ↦ ?_⟩
      simp only [Finset.coe_insert, Set.sInter_insert, Set.mem_inter_iff]
      exact ⟨hsZ, hsub ⟨hsY, hsZ⟩⟩

/-- Truth lemma for ultrafilter extensions: for every formula $\varphi$ and every valuation
$u \in (\mathfrak{A}^{\mathrm{ue}})^+$ with $\mathrm{debt}(\varphi) < |u|$,
$\mathfrak{A}^{\mathrm{ue}}, u \models \varphi \iff
\llbracket \varphi \rrbracket^A \in \mathrm{last}(u)$. -/
theorem Formula.satisfies_ultrafilterExt_iff {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (φ : Formula σ) (u : Valuation (UltrafilterExt A))
    (hdebt : φ.debt < u.1.length) :
    φ.Satisfies u ↔ φ.extension A ∈ (valLast u).toUltrafilter := by
  induction φ generalizing u with
  | top =>
    simp only [Formula.satisfies_top, Formula.extension_top, true_iff]
    exact Filter.univ_mem
  | rel R =>
    have hpos : 0 < σ.arity R := σ.arity_pos R
    have hle : σ.arity R ≤ u.1.length := by simp only [Formula.debt_rel] at hdebt; omega
    simp only [Formula.satisfies_rel, relInterp_ultrafilterExt_iff]
    constructor
    · rintro ⟨h, hmem⟩
      rwa [valLastTuple_last u hpos h] at hmem
    · intro hmem
      refine ⟨hle, ?_⟩
      rwa [valLastTuple_last u hpos hle]
  | neg φ ih =>
    simp only [Formula.satisfies_neg, Formula.extension_neg, Ultrafilter.compl_mem_iff_notMem]
    exact not_congr (ih u hdebt)
  | and φ ψ ih₁ ih₂ =>
    simp only [Formula.debt_and, max_lt_iff] at hdebt
    simp only [Formula.satisfies_and, Formula.extension_and]
    rw [← Ultrafilter.mem_coe, Filter.inter_mem_iff, Ultrafilter.mem_coe, Ultrafilter.mem_coe]
    exact and_congr (ih₁ u hdebt.1) (ih₂ u hdebt.2)
  | dia ψ ih =>
    have hdebt_snoc : ∀ v : UltrafilterExt A, ψ.debt < (valSnoc u v).1.length := by
      intro v; simp only [Formula.debt_dia] at hdebt; simp only [coe_valSnoc, List.length_append,
        List.length_singleton]; omega
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, hsat⟩
      have hψ : ψ.extension A ∈ v.toUltrafilter := by
        simpa only [valLast_valSnoc] using (ih (valSnoc u v) (hdebt_snoc v)).mp hsat
      rw [extension_dia_eq_mOp]
      exact (edge_ultrafilterExt_iff_mOp (valLast u) v).mp hv (ψ.extension A) hψ
    · intro hdia
      let S : Set (Set (Valuation A)) :=
        lPreimage (Edge σ) (valLast u).toUltrafilter ∪ {ψ.extension A}
      have hfip : ∀ T : Finset (Set (Valuation A)),
          (T : Set (Set (Valuation A))) ⊆ S → (⋂₀ (T : Set (Set (Valuation A)))).Nonempty := by
        intro T hT
        obtain ⟨Y, hY, hsub⟩ := exists_lOp_inter_subset_sInter T hT
        have hmem : lOp (Edge σ) Y ∩ (Formula.dia ψ).extension A ∈ (valLast u).toUltrafilter :=
          Filter.inter_mem hY hdia
        obtain ⟨s, hsY, hsdia⟩ := Ultrafilter.nonempty_of_mem hmem
        obtain ⟨a, ha, hsψ⟩ := (Formula.mem_extension_iff (.dia ψ) s).mp hsdia
        exact ⟨valSnoc s a, hsub ⟨hsY a ha, hsψ⟩⟩
      obtain ⟨w, hw⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hfip
      let v : UltrafilterExt A := UltrafilterExt.ofUltrafilter w
      have hedge : Edge σ (valLast u) v :=
        (edge_ultrafilterExt_iff_lPreimage_subset (valLast u) v).mpr
          fun Y hY ↦ hw (Or.inl hY)
      have hψv : ψ.extension A ∈ (valLast (valSnoc u v)).toUltrafilter := by
        rw [valLast_valSnoc]; exact hw (Or.inr rfl)
      exact ⟨v, hedge, (ih (valSnoc u v) (hdebt_snoc v)).mpr hψv⟩

/-- Counterexample showing that $l_{E^A}(\emptyset) \neq \emptyset$ in the presence of dead-end
states: in `PPML.exampleModel`, vertex `2 : Fin 4` has no outgoing $E$-edges, so
`valSingleton 2` belongs to $l_{E^A}(\emptyset)$. -/
theorem exampleModel_lOp_empty_ne_empty :
    @lOp (Fin 4) (@Edge exampleSignature (Fin 4) exampleModel) ∅ ≠ ∅ := by
  let := exampleModel
  intro h
  have hmem : valSingleton (2 : Fin 4) ∈
      lOp (Edge exampleSignature) (∅ : Set (Valuation (Fin 4))) := by
    intro a ha
    change ((2 : Fin 4) = 0 ∧ a = 1) ∨ ((2 : Fin 4) = 1 ∧ a = 2) ∨
      ((2 : Fin 4) = 1 ∧ a = 3) ∨ ((2 : Fin 4) = 0 ∧ a = 3) at ha
    omega
  rw [h] at hmem
  exact hmem

/-! ### Principal Ultrafilter Equivalence, Saturation of $\mathfrak{A}^{\mathrm{ue}}$, and
Bisimilarity Somewhere Else -/

/-- Principal ultrafilter equivalence: every valuation $s \in A^+$ is $\mathsf{PPML}$-equivalent
to $\bar{u}\pi_s$ in $\mathfrak{A}^{\mathrm{ue}}$ for every list $\bar{u}$ of ultrafilters with
$|\bar{u}| = |s| - 1$. -/
theorem equiv_ultrafilterExt_principal {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (s : Valuation A) (u : List (UltrafilterExt A))
    (hu : u.length = s.1.length - 1) :
    Equiv σ s (valOfListSnoc u (UltrafilterExt.principal s)) := by
  have hpos : 1 ≤ s.1.length := by simpa only [valLen_def] using one_le_valLen s
  have hlen : (valOfListSnoc u (UltrafilterExt.principal s)).1.length = s.1.length := by
    simp only [coe_valOfListSnoc, List.length_append, List.length_singleton]; omega
  rw [equiv_iff_equivAt σ rfl hlen, equivAt_def]
  refine ⟨hlen.symm, fun φ hφ ↦ ?_⟩
  have hdebt : φ.debt < (valOfListSnoc u (UltrafilterExt.principal s)).1.length := by omega
  rw [φ.satisfies_ultrafilterExt_iff _ hdebt, valLast_valOfListSnoc,
    UltrafilterExt.mem_toUltrafilter_principal, Formula.mem_extension_iff]

private lemma exists_finset_lOp_inter_subset_sInter {σ : Signature.{u}} {A : Type w}
    [σ.toLanguage.Structure A] (n : ℕ) (u : Ultrafilter (Valuation A)) (Γ : Set (Formula σ))
    (T : Finset (Set (Valuation A)))
    (hT : (T : Set (Set (Valuation A))) ⊆
      {Y | (∃ φ ∈ Γ, Y = (φ.normalize (n + 1)).extension A) ∨ Y ∈ lPreimage (Edge σ) u}) :
    ∃ (Δ : Finset (Formula σ)) (Y : Set (Valuation A)),
      (Δ : Set (Formula σ)) ⊆ Γ ∧ lOp (Edge σ) Y ∈ u ∧
      (⋂ φ ∈ Δ, (φ.normalize (n + 1)).extension A) ∩ Y ⊆ ⋂₀ (T : Set (Set (Valuation A))) := by
  classical
  induction T using Finset.induction with
  | empty =>
    exact ⟨∅, Set.univ, by simp, by rw [lOp_univ]; exact Filter.univ_mem, by simp⟩
  | @insert X T _ ih =>
    have hX : X ∈
        {Y | (∃ φ ∈ Γ, Y = (φ.normalize (n + 1)).extension A) ∨ Y ∈ lPreimage (Edge σ) u} :=
      hT (by simp)
    have hT' : (T : Set (Set (Valuation A))) ⊆
        {Y | (∃ φ ∈ Γ, Y = (φ.normalize (n + 1)).extension A) ∨ Y ∈ lPreimage (Edge σ) u} :=
      fun S hS ↦ hT (by simp [hS])
    obtain ⟨Δ, Y, hΔ, hY, hsub⟩ := ih hT'
    rcases hX with ⟨φ, hφΓ, rfl⟩ | hXl
    · refine ⟨insert φ Δ, Y, ?_, hY, fun s ⟨hsΔ, hsY⟩ ↦ ?_⟩
      · intro ψ hψ; rcases Finset.mem_insert.mp hψ with rfl | hψΔ
        · exact hφΓ
        · exact hΔ hψΔ
      · simp only [Finset.coe_insert, Set.sInter_insert, Set.mem_inter_iff]
        simp only [Set.mem_iInter] at hsΔ
        refine ⟨hsΔ φ (Finset.mem_insert_self φ Δ), hsub ⟨?_, hsY⟩⟩
        simp only [Set.mem_iInter]
        exact fun ψ hψ ↦ hsΔ ψ (Finset.mem_insert_of_mem hψ)
    · refine ⟨Δ, X ∩ Y, hΔ, ?_, fun s ⟨hsΔ, hsX, hsY⟩ ↦ ?_⟩
      · rw [lOp_inter]; exact Filter.inter_mem hXl hY
      · simp only [Finset.coe_insert, Set.sInter_insert, Set.mem_inter_iff]
        exact ⟨hsX, hsub ⟨hsΔ, hsY⟩⟩

/-- Every ultrafilter extension $\mathfrak{A}^{\mathrm{ue}}$ is $\mathsf{PPML}$-saturated. -/
theorem isPPMLSaturated_ultrafilterExt {σ : Signature.{u}} (A : Type w)
    [σ.toLanguage.Structure A] :
    IsPPMLSaturated σ (UltrafilterExt A) := by
  intro u Γ hfin
  let n := u.1.length
  let S : Set (Set (Valuation A)) :=
    {Y | (∃ φ ∈ Γ, Y = (φ.normalize (n + 1)).extension A) ∨
      Y ∈ lPreimage (Edge σ) (valLast u).toUltrafilter}
  have hfip : ∀ T : Finset (Set (Valuation A)),
      (T : Set (Set (Valuation A))) ⊆ S → (⋂₀ (T : Set (Set (Valuation A)))).Nonempty := by
    intro T hT
    obtain ⟨Δ, Y, hΔ, hY, hsub⟩ :=
      exists_finset_lOp_inter_subset_sInter n (valLast u).toUltrafilter Γ T hT
    obtain ⟨u', hu', hsat⟩ := hfin Δ hΔ
    rcases mem_edgeSucc_iff.mp hu' with ⟨v, hv, rfl⟩
    have hlen : (valSnoc u v).1.length = n + 1 := by simp [n]
    have hΔv : (⋂ φ ∈ Δ, (φ.normalize (n + 1)).extension A) ∈ v.toUltrafilter := by
      rw [← Ultrafilter.mem_coe]
      refine (Filter.biInter_finset_mem Δ).mpr fun φ hφ ↦ ?_
      rw [Ultrafilter.mem_coe]
      have hnorm : (φ.normalize (n + 1)).Satisfies (valSnoc u v) :=
        (φ.satisfies_normalize_iff (valSnoc u v) hlen).mpr (hsat φ hφ)
      have hdebt : (φ.normalize (n + 1)).debt < (valSnoc u v).1.length := by
        have := φ.debt_normalize_add_one_le (n := n + 1) (Nat.succ_pos n); omega
      simpa only [valLast_valSnoc] using
        ((φ.normalize (n + 1)).satisfies_ultrafilterExt_iff (valSnoc u v) hdebt).mp hnorm
    have hYv : Y ∈ v.toUltrafilter :=
      (edge_ultrafilterExt_iff_forall_lOp (valLast u) v).mp hv Y hY
    obtain ⟨s, hs⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hΔv hYv)
    exact ⟨s, hsub hs⟩
  obtain ⟨w, hw⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hfip
  let v : UltrafilterExt A := UltrafilterExt.ofUltrafilter w
  have hedge : Edge σ (valLast u) v :=
    (edge_ultrafilterExt_iff_forall_lOp (valLast u) v).mpr fun Y hY ↦ hw (Or.inr hY)
  refine ⟨valSnoc u v, valSnoc_mem_edgeSucc_iff.mpr hedge, fun φ hφ ↦ ?_⟩
  have hlen : (valSnoc u v).1.length = n + 1 := by simp [n]
  have hdebt : (φ.normalize (n + 1)).debt < (valSnoc u v).1.length := by
    have := φ.debt_normalize_add_one_le (n := n + 1) (Nat.succ_pos n); omega
  have hmem : (φ.normalize (n + 1)).extension A ∈ (valLast (valSnoc u v)).toUltrafilter := by
    rw [valLast_valSnoc]; exact hw (Or.inl ⟨φ, hφ, rfl⟩)
  exact (φ.satisfies_normalize_iff (valSnoc u v) hlen).mp
    (((φ.normalize (n + 1)).satisfies_ultrafilterExt_iff (valSnoc u v) hdebt).mpr hmem)

/-- Characterization of $\mathsf{PPML}$-equivalence via bisimilarity in ultrafilter extensions:
for valuations $s \in A^+$ and $t \in B^+$ and lists $\bar{u}, \bar{v}$ with
$|\bar{u}| = |s| - 1$ and $|\bar{v}| = |t| - 1$, $s \equiv t$ holds if and only if
$\bar{u}\pi_s$ and $\bar{v}\pi_t$ are bisimilar between $\mathfrak{A}^{\mathrm{ue}}$ and
$\mathfrak{B}^{\mathrm{ue}}$. -/
theorem equiv_iff_bisimilar_ultrafilterExt {σ : Signature.{u}} {A : Type w₁} {B : Type w₂}
    [σ.toLanguage.Structure A] [σ.toLanguage.Structure B]
    (s : Valuation A) (t : Valuation B)
    (u : List (UltrafilterExt A)) (v : List (UltrafilterExt B))
    (hu : u.length = s.1.length - 1) (hv : v.length = t.1.length - 1) :
    Equiv σ s t ↔
      Bisimilar σ (valOfListSnoc u (UltrafilterExt.principal s))
        (valOfListSnoc v (UltrafilterExt.principal t)) := by
  have hs := equiv_ultrafilterExt_principal (σ := σ) s u hu
  have ht := equiv_ultrafilterExt_principal (σ := σ) t v hv
  calc
    Equiv σ s t ↔
        Equiv σ (valOfListSnoc u (UltrafilterExt.principal s))
          (valOfListSnoc v (UltrafilterExt.principal t)) :=
      ⟨fun h ↦ hs.symm.trans (h.trans ht), fun h ↦ hs.trans (h.trans ht.symm)⟩
    _ ↔ Bisimilar σ (valOfListSnoc u (UltrafilterExt.principal s))
          (valOfListSnoc v (UltrafilterExt.principal t)) :=
      (isPPMLSaturated_ultrafilterExt (σ := σ) A).equiv_iff_bisimilar
        (isPPMLSaturated_ultrafilterExt (σ := σ) B)

/-! ### Non-Vacuity Witnesses and Infinite-Branching Hennessy–Milner Counterexample -/

/-- The four-element model `PPML.exampleModel` is finitely branching. -/
theorem exampleModel_isFinitelyBranching :
    @IsFinitelyBranching exampleSignature (Fin 4) exampleModel := by
  let := exampleModel; exact IsFinitelyBranching.of_finite

/-- The four-element model `PPML.exampleModel` is $\mathsf{PPML}$-saturated. -/
theorem exampleModel_isPPMLSaturated :
    @IsPPMLSaturated exampleSignature (Fin 4) exampleModel := by
  let := exampleModel; exact exampleModel_isFinitelyBranching.isPPMLSaturated

/-- Instantiation of ultrafilter-extension bisimilarity on `PPML.exampleModel`: the principal
ultrafilters of `valSingleton 2` and `valSingleton 3` are bisimilar. -/
theorem exampleModel_bisimilar_ultrafilterExt_two_three :
    @Bisimilar exampleSignature (UltrafilterExt (Fin 4)) (UltrafilterExt (Fin 4))
      (@instStructureUltrafilterExt exampleSignature (Fin 4) exampleModel)
      (@instStructureUltrafilterExt exampleSignature (Fin 4) exampleModel)
      (valSingleton (UltrafilterExt.principal (valSingleton 2)))
      (valSingleton (UltrafilterExt.principal (valSingleton 3))) := by
  let := exampleModel
  exact (equiv_iff_bisimilar_ultrafilterExt (valSingleton 2) (valSingleton 3) [] [] rfl rfl).mp
    exampleModel_bisimilar_two_three.equiv

/-- State space of an infinite-branching structure separating $\mathsf{PPML}$-equivalence from
$\mathsf{PPML}$-bisimilarity: `leftRoot` sees finite chains `finChain k` of every length $k$, while
`rightRoot` additionally sees a self-looping node `infLoop`. -/
inductive InfBranchState : Type
  /-- Root seeing only finite chains of every length $k \in \mathbb{N}$. -/
  | leftRoot : InfBranchState
  /-- Root seeing finite chains of every length $k \in \mathbb{N}$ plus `infLoop`. -/
  | rightRoot : InfBranchState
  /-- Node at height $k$ on a finite chain of length $k$. -/
  | finChain (k : ℕ) : InfBranchState
  /-- Node with a self-loop yielding an infinite path. -/
  | infLoop : InfBranchState

/-- Accessibility relation on `PPML.InfBranchState`. -/
def infBranchEdge : InfBranchState → InfBranchState → Prop
  | .leftRoot, .finChain _ => True
  | .rightRoot, .finChain _ => True
  | .rightRoot, .infLoop => True
  | .finChain (k + 1), .finChain k' => k' = k
  | .infLoop, .infLoop => True
  | _, _ => False

/-- Infinite-branching $\sigma$-structure on `PPML.InfBranchState` with accessibility
`PPML.infBranchEdge` and empty non-modal relations. -/
@[instance_reducible]
def infBranchStructure (σ : Signature.{u}) : σ.toLanguage.Structure InfBranchState :=
  mkStructure σ infBranchEdge (fun _ _ ↦ False)

private lemma infBranchStructure_rel_false {σ : Signature.{u}} (R : σ.NonModal)
    (s : Valuation InfBranchState) :
    ¬ @Formula.Satisfies σ InfBranchState (infBranchStructure σ) s (.rel R) := by
  let := infBranchStructure σ
  rintro ⟨h, hrel⟩
  exact (relInterp_mkStructure σ infBranchEdge (fun _ _ ↦ False) R _).mp hrel

private def modalDepth {σ : Signature.{u}} : Formula σ → ℕ
  | .top => 0
  | .rel _ => 0
  | .neg φ => modalDepth φ
  | .and φ ψ => max (modalDepth φ) (modalDepth ψ)
  | .dia φ => modalDepth φ + 1

private lemma infBranchStructure_satisfies_congr_valLast {σ : Signature.{u}} (φ : Formula σ)
    {s t : Valuation InfBranchState} (h : valLast s = valLast t) :
    @Formula.Satisfies σ InfBranchState (infBranchStructure σ) s φ ↔
      @Formula.Satisfies σ InfBranchState (infBranchStructure σ) t φ := by
  let := infBranchStructure σ
  induction φ generalizing s t with
  | top => exact Iff.rfl
  | rel R =>
    exact iff_of_false (infBranchStructure_rel_false R s) (infBranchStructure_rel_false R t)
  | neg φ ih => exact not_congr (ih h)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ h) (ih₂ h)
  | dia φ ih =>
    simp only [Formula.satisfies_dia, h]
    exact exists_congr fun a ↦ and_congr_right fun _ ↦ ih (by simp)

private lemma infBranchStructure_finChain_iff_infLoop {σ : Signature.{u}} (φ : Formula σ) :
    ∀ {k : ℕ} {s t : Valuation InfBranchState}, modalDepth φ ≤ k →
      valLast s = .finChain k → valLast t = .infLoop →
      (@Formula.Satisfies σ InfBranchState (infBranchStructure σ) s φ ↔
        @Formula.Satisfies σ InfBranchState (infBranchStructure σ) t φ) := by
  let := infBranchStructure σ
  induction φ with
  | top => intro _ _ _ _ _ _; exact Iff.rfl
  | rel R =>
    intro _ s t _ _ _
    exact iff_of_false (infBranchStructure_rel_false R s) (infBranchStructure_rel_false R t)
  | neg φ ih => intro k s t hk hs ht; exact not_congr (ih hk hs ht)
  | and φ ψ ih₁ ih₂ =>
    intro k s t hk hs ht
    simp only [modalDepth, max_le_iff] at hk
    exact and_congr (ih₁ hk.1 hs ht) (ih₂ hk.2 hs ht)
  | dia φ ih =>
    intro k s t hk hs ht
    rcases k with _ | k
    · simp only [modalDepth] at hk; omega
    · have hk' : modalDepth φ ≤ k := by simp only [modalDepth] at hk; omega
      simp only [Formula.satisfies_dia, hs, ht]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha, hsat⟩
        have ha' : infBranchEdge (.finChain (k + 1)) a := ha
        rcases a with _ | _ | k' | _ <;> try exact False.elim ha'
        cases ha'
        exact ⟨.infLoop, trivial, (ih hk' (valLast_valSnoc s _) (valLast_valSnoc t _)).mp hsat⟩
      · rintro ⟨b, hb, hsat⟩
        have hb' : infBranchEdge .infLoop b := hb
        rcases b with _ | _ | _ | _ <;> try exact False.elim hb'
        exact ⟨.finChain k, rfl, (ih hk' (valLast_valSnoc s _) (valLast_valSnoc t _)).mpr hsat⟩

/-- In `PPML.infBranchStructure σ`, `valSingleton .leftRoot` and `valSingleton .rightRoot` are
$\mathsf{PPML}$-equivalent. -/
theorem infBranchStructure_equiv_roots (σ : Signature.{u}) :
    @Equiv σ InfBranchState InfBranchState (infBranchStructure σ) (infBranchStructure σ)
      (valSingleton .leftRoot) (valSingleton .rightRoot) := by
  let := infBranchStructure σ
  refine ⟨rfl, fun φ ↦ ?_⟩
  have hgen : ∀ {s t : Valuation InfBranchState}, valLast s = .leftRoot → valLast t = .rightRoot →
      (φ.Satisfies s ↔ φ.Satisfies t) := by
    induction φ with
    | top => intro _ _ _ _; exact Iff.rfl
    | rel R =>
      intro s t _ _
      exact iff_of_false (infBranchStructure_rel_false R s) (infBranchStructure_rel_false R t)
    | neg φ ih => intro s t hs ht; exact not_congr (ih hs ht)
    | and φ ψ ih₁ ih₂ => intro s t hs ht; exact and_congr (ih₁ hs ht) (ih₂ hs ht)
    | dia φ _ =>
      intro s t hs ht
      simp only [Formula.satisfies_dia, hs, ht]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha, hsat⟩
        have ha' : infBranchEdge .leftRoot a := ha
        rcases a with _ | _ | k | _ <;> try exact False.elim ha'
        exact ⟨.finChain k, trivial,
          (infBranchStructure_satisfies_congr_valLast φ (by simp)).mp hsat⟩
      · rintro ⟨b, hb, hsat⟩
        have hb' : infBranchEdge .rightRoot b := hb
        rcases b with _ | _ | k | _
        · exact False.elim hb'
        · exact False.elim hb'
        · exact ⟨.finChain k, trivial,
            (infBranchStructure_satisfies_congr_valLast φ (by simp)).mpr hsat⟩
        · exact ⟨.finChain (modalDepth φ), trivial,
            (infBranchStructure_finChain_iff_infLoop φ le_rfl (valLast_valSnoc s _)
              (valLast_valSnoc t _)).mpr hsat⟩
  exact hgen rfl rfl

/-- In `PPML.infBranchStructure σ`, `valSingleton .leftRoot` and `valSingleton .rightRoot` are not
$\mathsf{PPML}$-bisimilar, witnessing that $\mathsf{PPML}$-equivalence does not imply
bisimilarity in general. -/
theorem infBranchStructure_not_bisimilar_roots (σ : Signature.{u}) :
    ¬ @Bisimilar σ InfBranchState InfBranchState (infBranchStructure σ) (infBranchStructure σ)
      (valSingleton .leftRoot) (valSingleton .rightRoot) := by
  let := infBranchStructure σ
  rintro ⟨Z, hZ, hroot⟩
  have hno : ∀ (k : ℕ) (s t : Valuation InfBranchState),
      valLast s = .finChain k → valLast t = .infLoop → (s, t) ∉ Z := by
    intro k
    induction k with
    | zero =>
      intro s t hs ht hmem
      obtain ⟨a, ha, -⟩ := hZ.zag hmem .infLoop (by rw [ht]; exact trivial)
      rw [hs] at ha
      rcases a with _ | _ | _ | _ <;> exact ha
    | succ k ih =>
      intro s t hs ht hmem
      obtain ⟨a, ha, hmem'⟩ := hZ.zag hmem .infLoop (by rw [ht]; exact trivial)
      rw [hs] at ha
      rcases a with _ | _ | k' | _ <;> try exact ha
      cases ha
      exact ih (valSnoc s (.finChain k)) (valSnoc t .infLoop) (valLast_valSnoc _ _)
        (valLast_valSnoc _ _) hmem'
  obtain ⟨a, ha, hmem⟩ := hZ.zag hroot .infLoop trivial
  rcases a with _ | _ | k | _ <;> try exact ha
  exact hno k (valSnoc (valSingleton .leftRoot) (.finChain k))
    (valSnoc (valSingleton .rightRoot) .infLoop) (valLast_valSnoc _ _) (valLast_valSnoc _ _) hmem

/-- The infinite-branching structure `PPML.infBranchStructure σ` is not
$\mathsf{PPML}$-saturated. -/
theorem infBranchStructure_not_isPPMLSaturated (σ : Signature.{u}) :
    ¬ @IsPPMLSaturated σ InfBranchState (infBranchStructure σ) := by
  let := infBranchStructure σ
  intro hsat
  exact infBranchStructure_not_bisimilar_roots σ
    (hsat.bisimilar_of_equiv hsat (infBranchStructure_equiv_roots σ))

/-- The infinite-branching structure `PPML.infBranchStructure σ` is not finitely branching. -/
theorem infBranchStructure_not_isFinitelyBranching (σ : Signature.{u}) :
    ¬ @IsFinitelyBranching σ InfBranchState (infBranchStructure σ) := by
  let := infBranchStructure σ
  intro hfin
  exact infBranchStructure_not_isPPMLSaturated σ hfin.isPPMLSaturated

/-- Even though `valSingleton .leftRoot` and `valSingleton .rightRoot` are not bisimilar in
`PPML.infBranchStructure σ`, their principal ultrafilters are bisimilar in its ultrafilter
extension. -/
theorem infBranchStructure_bisimilar_ultrafilterExt_roots (σ : Signature.{u}) :
    @Bisimilar σ (UltrafilterExt InfBranchState) (UltrafilterExt InfBranchState)
      (@instStructureUltrafilterExt σ InfBranchState (infBranchStructure σ))
      (@instStructureUltrafilterExt σ InfBranchState (infBranchStructure σ))
      (valSingleton (UltrafilterExt.principal (valSingleton .leftRoot)))
      (valSingleton (UltrafilterExt.principal (valSingleton .rightRoot))) := by
  let := infBranchStructure σ
  exact (equiv_iff_bisimilar_ultrafilterExt (valSingleton InfBranchState.leftRoot)
    (valSingleton InfBranchState.rightRoot) [] [] rfl rfl).mp (infBranchStructure_equiv_roots σ)

end PPML

end Papers.arxiv_2607_20183
end
