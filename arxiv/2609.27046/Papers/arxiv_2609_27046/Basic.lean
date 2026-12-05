module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Hitesh Kumar, Bojan Mohar,
   Shivaramakrishna Pragada, "The switching conjecture for main eigenvalues is asymptotically
   true", arXiv:2609.27046 (v1), https://arxiv.org/abs/2609.27046. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.MainEigenvalue
public import PaperLib.Probability.Combinatorics.LittlewoodOfford

import Mathlib.Analysis.Normed.Module.Basic

/-!
# Basic Definitions, Eigenvalue Counts, and Probabilistic Setup (`arXiv:2609.27046v1`)

Foundational definitions and expectation decompositions for main and non-main eigenvalues under
vertex switchings, supporting the asymptotic switching theorems of `arXiv:2609.27046v1`:

1. **Boolean cube to switching bijection**: `boolToUnits`, `boolEquivUnits`, and
   `boolCubeToSwitching`, translating between `V → Bool` (under `uniformBoolCubeMeasure V`) and
   Rademacher switchings `V → ℤˣ`.
2. **Main and non-main eigenvalue counts**: `mainEigenvalueCount` (`M(s)`),
   `distinctMainEigenvalueCount` (`M_*(s)`), `nonMainEigenvalueCount` (`N(s)`), and
   `distinctNonMainEigenvalueCount` (`N_*(s)`), with their sum identities `M(s) + N(s) = |V|` and
   `M_*(s) + N_*(s) = |spec(G)|`.
3. **Support-based eigenvalue partition and expectation split**: `eigenspaceOrthSwitchings`,
   `smallSupportSpec` (`Λ_L`), `largeSupportSpec` (`Λ_L^c`), exact expectation formulas for `N`
   and `N_*`, and first-moment extraction `exists_boolCubeToSwitching_le_of_integral_le`.

## Main declarations

- `Papers.arxiv_2609_27046.boolToUnits`, `Papers.arxiv_2609_27046.boolEquivUnits`,
  `Papers.arxiv_2609_27046.boolCubeToSwitching`,
  `Papers.arxiv_2609_27046.mainEigenvalueCount`,
  `Papers.arxiv_2609_27046.distinctMainEigenvalueCount`,
  `Papers.arxiv_2609_27046.nonMainEigenvalueCount`,
  `Papers.arxiv_2609_27046.distinctNonMainEigenvalueCount`,
  `Papers.arxiv_2609_27046.eigenspaceOrthSwitchings`,
  `Papers.arxiv_2609_27046.smallSupportSpec`,
  `Papers.arxiv_2609_27046.largeSupportSpec`,
  `Papers.arxiv_2609_27046.integral_nonMainEigenvalueCount_eq_sum`,
  `Papers.arxiv_2609_27046.integral_distinctNonMainEigenvalueCount_eq_sum`,
  `Papers.arxiv_2609_27046.exists_boolCubeToSwitching_le_of_integral_le`.

## Source correspondence

Corresponds to `Switching_v1.tex` (`arXiv:2609.27046v1`):
- Section 1.3 (`M(s)`, `M_*(s)`): `mainEigenvalueCount`, `distinctMainEigenvalueCount`,
  `mainEigenvalueCount_eq_card_iff`, `distinctMainEigenvalueCount_eq_card_iff`.
- Section 2 (`N(s)`, `N_*(s)`, `Λ_L`, `Λ_L^c`, expectation split): `nonMainEigenvalueCount`,
  `distinctNonMainEigenvalueCount`, `smallSupportSpec`, `largeSupportSpec`,
  `integral_nonMainEigenvalueCount_eq_sum`, `integral_distinctNonMainEigenvalueCount_eq_sum`,
  `exists_boolCubeToSwitching_le_of_integral_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27046

open MeasureTheory ProbabilityTheory
open SimpleGraph (SignedGraph)
open scoped Matrix

/-! ### 1. Boolean Cube to Rademacher Switching Equivalence -/

section BoolToSwitching

/-- Canonical map sending `Bool` to `{1, -1} = ℤˣ` (`true ↦ 1`, `false ↦ -1`). -/
def boolToUnits (b : Bool) : ℤˣ :=
  if b then 1 else -1

/-- Definitional expansion of `boolToUnits`. -/
theorem boolToUnits_def (b : Bool) :
    boolToUnits b = if b then 1 else -1 := by rfl

@[simp, grind =]
theorem boolToUnits_true : boolToUnits true = 1 := by rfl

@[simp, grind =]
theorem boolToUnits_false : boolToUnits false = -1 := by rfl

/-- `boolToUnits` is injective. -/
theorem boolToUnits_injective : Function.Injective boolToUnits := by
  intro a b hab
  cases a <;> cases b <;> simp_all [boolToUnits_def]

/-- `boolToUnits` is surjective onto `ℤˣ`. -/
theorem boolToUnits_surjective : Function.Surjective boolToUnits := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨true, by rfl⟩
  · exact ⟨false, by rfl⟩

/-- Equivalence between `Bool` and `ℤˣ`. -/
def boolEquivUnits : Bool ≃ ℤˣ where
  toFun := boolToUnits
  invFun u := decide (u = 1)
  left_inv b := by cases b <;> rfl
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

@[simp, grind =]
theorem boolEquivUnits_apply (b : Bool) :
    boolEquivUnits b = boolToUnits b := by rfl

@[simp, grind =]
theorem boolEquivUnits_symm_apply (u : ℤˣ) :
    boolEquivUnits.symm u = decide (u = 1) := by rfl

/-- Canonical equivalence between Boolean cube vectors `V → Bool` and Rademacher switchings
`V → ℤˣ`. -/
def boolCubeToSwitching (V : Type*) : (V → Bool) ≃ (V → ℤˣ) :=
  Equiv.piCongrRight fun _ ↦ boolEquivUnits

/-- Definitional expansion of `boolCubeToSwitching`. -/
theorem boolCubeToSwitching_def (V : Type*) :
    boolCubeToSwitching V = Equiv.piCongrRight fun _ ↦ boolEquivUnits := by rfl

@[simp, grind =]
theorem boolCubeToSwitching_apply {V : Type*} (ω : V → Bool) (v : V) :
    boolCubeToSwitching V ω v = boolToUnits (ω v) := by rfl

@[simp, grind =]
theorem boolCubeToSwitching_symm_apply {V : Type*} (s : V → ℤˣ) (v : V) :
    (boolCubeToSwitching V).symm s v = decide (s v = 1) := by rfl

/-- Rademacher real value of `boolCubeToSwitching V ω` expressed as a Boolean conditional. -/
theorem rademacherVec_boolCubeToSwitching_apply {V : Type*} (ω : V → Bool) (v : V) :
    SignedGraph.rademacherVec (boolCubeToSwitching V ω) v = if ω v then (1 : ℝ) else -1 := by
  cases h : ω v <;> simp [SignedGraph.rademacherVec_apply, h]

/-- Real dot product with `rademacherVec (boolCubeToSwitching V ω)` expressed via the Boolean sum
`∑ v, if ω v then 2 * x v else 0`. -/
theorem rademacherVec_boolCubeToSwitching_dotProduct {V : Type*} [Fintype V]
    (ω : V → Bool) (x : V → ℝ) :
    SignedGraph.rademacherVec (boolCubeToSwitching V ω) ⬝ᵥ x =
      (∑ v : V, if ω v then (2 : ℝ) * x v else 0) - ∑ v : V, x v := by
  simp only [dotProduct, rademacherVec_boolCubeToSwitching_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases ω v <;> simp; ring

/-- Orthogonality of `boolCubeToSwitching V ω` to `x` is equivalent to the Boolean subset sum
`∑ v, (if ω v then 2 * x v else 0)` equalling `∑ v, x v`. -/
theorem rademacherVec_boolCubeToSwitching_dotProduct_eq_zero_iff {V : Type*} [Fintype V]
    (ω : V → Bool) (x : V → ℝ) :
    SignedGraph.rademacherVec (boolCubeToSwitching V ω) ⬝ᵥ x = 0 ↔
      (∑ v : V, if ω v then (2 : ℝ) * x v else 0) = ∑ v : V, x v := by
  rw [rademacherVec_boolCubeToSwitching_dotProduct, sub_eq_zero]

end BoolToSwitching

/-! ### 2. Main and Non-Main Eigenvalue Counts -/

section EigenvalueCounts

variable {V : Type*} [Fintype V]

/-- Number `M(s)` of main eigenvalues of `G.signedSwitch s`, counted with multiplicity. -/
noncomputable def mainEigenvalueCount (G : SimpleGraph V) (s : V → ℤˣ) : ℕ :=
  ∑ lam ∈ G.toAllPos.spec,
    @ite ℕ ((G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _)
      (G.toAllPos.eigenvalueMultiplicity lam) 0

/-- Definitional expansion of `mainEigenvalueCount`. -/
theorem mainEigenvalueCount_def (G : SimpleGraph V) (s : V → ℤˣ) :
    mainEigenvalueCount G s =
      ∑ lam ∈ G.toAllPos.spec,
        @ite ℕ ((G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _)
          (G.toAllPos.eigenvalueMultiplicity lam) 0 := by rfl

/-- Number `M_*(s)` of distinct main eigenvalues of `G.signedSwitch s`. -/
noncomputable def distinctMainEigenvalueCount (G : SimpleGraph V) (s : V → ℤˣ) : ℕ :=
  ∑ lam ∈ G.toAllPos.spec,
    @ite ℕ ((G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `distinctMainEigenvalueCount`. -/
theorem distinctMainEigenvalueCount_def (G : SimpleGraph V) (s : V → ℤˣ) :
    distinctMainEigenvalueCount G s =
      ∑ lam ∈ G.toAllPos.spec,
        @ite ℕ ((G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Number `N(s)` of non-main eigenvalues of `G.signedSwitch s`, counted with multiplicity. -/
noncomputable def nonMainEigenvalueCount (G : SimpleGraph V) (s : V → ℤˣ) : ℕ :=
  ∑ lam ∈ G.toAllPos.spec,
    @ite ℕ (¬ (G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _)
      (G.toAllPos.eigenvalueMultiplicity lam) 0

/-- Definitional expansion of `nonMainEigenvalueCount`. -/
theorem nonMainEigenvalueCount_def (G : SimpleGraph V) (s : V → ℤˣ) :
    nonMainEigenvalueCount G s =
      ∑ lam ∈ G.toAllPos.spec,
        @ite ℕ (¬ (G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _)
          (G.toAllPos.eigenvalueMultiplicity lam) 0 := by rfl

/-- Number `N_*(s)` of distinct non-main eigenvalues of `G.signedSwitch s`. -/
noncomputable def distinctNonMainEigenvalueCount (G : SimpleGraph V) (s : V → ℤˣ) : ℕ :=
  ∑ lam ∈ G.toAllPos.spec,
    @ite ℕ (¬ (G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `distinctNonMainEigenvalueCount`. -/
theorem distinctNonMainEigenvalueCount_def (G : SimpleGraph V) (s : V → ℤˣ) :
    distinctNonMainEigenvalueCount G s =
      ∑ lam ∈ G.toAllPos.spec,
        @ite ℕ (¬ (G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Sum identity `M(s) + N(s) = |V|`. -/
theorem mainEigenvalueCount_add_nonMainEigenvalueCount (G : SimpleGraph V) (s : V → ℤˣ) :
    mainEigenvalueCount G s + nonMainEigenvalueCount G s = Fintype.card V := by
  classical
  rw [mainEigenvalueCount_def, nonMainEigenvalueCount_def, ← Finset.sum_add_distrib]
  have hsum : ∑ lam ∈ G.toAllPos.spec,
      (@ite ℕ ((G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _)
          (G.toAllPos.eigenvalueMultiplicity lam) 0 +
       @ite ℕ (¬ (G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _)
          (G.toAllPos.eigenvalueMultiplicity lam) 0) =
      ∑ lam ∈ G.toAllPos.spec, G.toAllPos.eigenvalueMultiplicity lam := by
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    by_cases h : (G.signedSwitch s).IsMainEigenvalue lam <;> simp [h]
  exact hsum.trans G.toAllPos.sum_eigenvalueMultiplicity_spec

/-- Identity `N(s) = |V| - M(s)`. -/
theorem nonMainEigenvalueCount_eq_card_sub (G : SimpleGraph V) (s : V → ℤˣ) :
    nonMainEigenvalueCount G s = Fintype.card V - mainEigenvalueCount G s := by
  have h := mainEigenvalueCount_add_nonMainEigenvalueCount G s
  omega

/-- Identity `M(s) = |V| - N(s)`. -/
theorem mainEigenvalueCount_eq_card_sub (G : SimpleGraph V) (s : V → ℤˣ) :
    mainEigenvalueCount G s = Fintype.card V - nonMainEigenvalueCount G s := by
  have h := mainEigenvalueCount_add_nonMainEigenvalueCount G s
  omega

/-- Sum identity `M_*(s) + N_*(s) = |spec(G)|`. -/
theorem distinctMainEigenvalueCount_add_distinctNonMainEigenvalueCount (G : SimpleGraph V)
    (s : V → ℤˣ) :
    distinctMainEigenvalueCount G s + distinctNonMainEigenvalueCount G s =
      G.toAllPos.spec.card := by
  classical
  rw [distinctMainEigenvalueCount_def, distinctNonMainEigenvalueCount_def,
    ← Finset.sum_add_distrib]
  have hsum : ∑ lam ∈ G.toAllPos.spec,
      (@ite ℕ ((G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _) 1 0 +
       @ite ℕ (¬ (G.signedSwitch s).IsMainEigenvalue lam) (Classical.propDecidable _) 1 0) =
      ∑ _lam ∈ G.toAllPos.spec, (1 : ℕ) := by
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    by_cases h : (G.signedSwitch s).IsMainEigenvalue lam <;> simp [h]
  simpa using hsum

/-- Identity `N_*(s) = |spec(G)| - M_*(s)`. -/
theorem distinctNonMainEigenvalueCount_eq_card_sub (G : SimpleGraph V) (s : V → ℤˣ) :
    distinctNonMainEigenvalueCount G s =
      G.toAllPos.spec.card - distinctMainEigenvalueCount G s := by
  have h := distinctMainEigenvalueCount_add_distinctNonMainEigenvalueCount G s
  omega

/-- Identity `M_*(s) = |spec(G)| - N_*(s)`. -/
theorem distinctMainEigenvalueCount_eq_card_sub (G : SimpleGraph V) (s : V → ℤˣ) :
    distinctMainEigenvalueCount G s =
      G.toAllPos.spec.card - distinctNonMainEigenvalueCount G s := by
  have h := distinctMainEigenvalueCount_add_distinctNonMainEigenvalueCount G s
  omega

/-- `M(s) = |V|` if and only if every distinct eigenvalue of `G.signedSwitch s` is main. -/
theorem mainEigenvalueCount_eq_card_iff (G : SimpleGraph V) (s : V → ℤˣ) :
    mainEigenvalueCount G s = Fintype.card V ↔
      ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam := by
  classical
  rw [← G.toAllPos.sum_eigenvalueMultiplicity_spec, mainEigenvalueCount_def]
  simp_rw [SimpleGraph.spec_signedSwitch]
  constructor
  · intro heq lam hlam
    by_contra hnot
    have hlt : ∑ μ ∈ G.toAllPos.spec,
        @ite ℕ ((G.signedSwitch s).IsMainEigenvalue μ) (Classical.propDecidable _)
          (G.toAllPos.eigenvalueMultiplicity μ) 0 <
        ∑ μ ∈ G.toAllPos.spec, G.toAllPos.eigenvalueMultiplicity μ := by
      refine Finset.sum_lt_sum ?_ ⟨lam, hlam, ?_⟩
      · intro μ _
        by_cases h : (G.signedSwitch s).IsMainEigenvalue μ <;> simp [h]
      · have hpos : 0 < G.toAllPos.eigenvalueMultiplicity lam := by
          rw [SignedGraph.eigenvalueMultiplicity_def, Multiset.count_pos]
          rw [SignedGraph.spec_def, Multiset.mem_toFinset] at hlam
          exact hlam
        rw [ite_eq_right hnot]
        exact hpos
    exact hlt.ne heq
  · intro hall
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    simp [hall lam hlam]

/-- `M_*(s) = |spec(G)|` if and only if every distinct eigenvalue of `G.signedSwitch s` is main. -/
theorem distinctMainEigenvalueCount_eq_card_iff (G : SimpleGraph V) (s : V → ℤˣ) :
    distinctMainEigenvalueCount G s = G.toAllPos.spec.card ↔
      ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam := by
  classical
  rw [distinctMainEigenvalueCount_def, Finset.card_eq_sum_ones]
  simp_rw [SimpleGraph.spec_signedSwitch]
  constructor
  · intro heq lam hlam
    by_contra hnot
    have hlt : ∑ μ ∈ G.toAllPos.spec,
        @ite ℕ ((G.signedSwitch s).IsMainEigenvalue μ) (Classical.propDecidable _) 1 0 <
        ∑ _μ ∈ G.toAllPos.spec, (1 : ℕ) := by
      refine Finset.sum_lt_sum ?_ ⟨lam, hlam, ?_⟩
      · intro μ _
        by_cases h : (G.signedSwitch s).IsMainEigenvalue μ <;> simp [h]
      · simp [hnot]
    exact hlt.ne (by simpa using heq)
  · intro hall
    have hsum : ∑ μ ∈ G.toAllPos.spec,
        @ite ℕ ((G.signedSwitch s).IsMainEigenvalue μ) (Classical.propDecidable _) 1 0 =
        ∑ _μ ∈ G.toAllPos.spec, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun lam hlam ↦ ?_
      simp [hall lam hlam]
    simpa using hsum

end EigenvalueCounts

/-! ### 3. Orthogonality Events and Support-Based Eigenvalue Partition -/

section OrthEvents

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Set of switchings `s : V → ℤˣ` orthogonal to the entire `lam`-eigenspace `G.eigenspace lam`. -/
def eigenspaceOrthSwitchings (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    Set (V → ℤˣ) :=
  {s : V → ℤˣ | ∀ x ∈ G.eigenspace lam, SignedGraph.rademacherVec s ⬝ᵥ x = 0}

/-- Definitional expansion of `eigenspaceOrthSwitchings`. -/
theorem eigenspaceOrthSwitchings_def (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    eigenspaceOrthSwitchings G lam =
      {s : V → ℤˣ | ∀ x ∈ G.eigenspace lam, SignedGraph.rademacherVec s ⬝ᵥ x = 0} := by rfl

@[simp, grind =]
theorem mem_eigenspaceOrthSwitchings_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (s : V → ℤˣ) :
    s ∈ eigenspaceOrthSwitchings G lam ↔
      ∀ x ∈ G.eigenspace lam, SignedGraph.rademacherVec s ⬝ᵥ x = 0 := by rfl

/-- `lam` is non-main for `G.signedSwitch s` if and only if `s ∈ eigenspaceOrthSwitchings G lam`.
-/
theorem not_isMainEigenvalue_signedSwitch_iff_mem_eigenspaceOrthSwitchings (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) (s : V → ℤˣ) :
    ¬ (G.signedSwitch s).IsMainEigenvalue lam ↔ s ∈ eigenspaceOrthSwitchings G lam := by
  rw [SignedGraph.isMainEigenvalue_signedSwitch_iff, mem_eigenspaceOrthSwitchings_iff]
  push Not
  rfl

end OrthEvents

section SupportPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Λ_L`: distinct eigenvalues of `G` admitting a nonzero eigenvector of support size `≤ L`. -/
noncomputable def smallSupportSpec (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) : Finset ℝ :=
  @Finset.filter ℝ
    (fun lam ↦ ∃ x ∈ G.eigenspace lam, x ≠ 0 ∧ (Function.support x).ncard ≤ L)
    (Classical.decPred _)
    G.toAllPos.spec

/-- Definitional expansion of `smallSupportSpec`. -/
theorem smallSupportSpec_def (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    smallSupportSpec G L =
      @Finset.filter ℝ
        (fun lam ↦ ∃ x ∈ G.eigenspace lam, x ≠ 0 ∧ (Function.support x).ncard ≤ L)
        (Classical.decPred _)
        G.toAllPos.spec := by rfl

/-- `Λ_L^c`: distinct eigenvalues of `G` whose nonzero eigenvectors all have support `> L`. -/
noncomputable def largeSupportSpec (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) : Finset ℝ :=
  G.toAllPos.spec \ smallSupportSpec G L

/-- Definitional expansion of `largeSupportSpec`. -/
theorem largeSupportSpec_def (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    largeSupportSpec G L = G.toAllPos.spec \ smallSupportSpec G L := by rfl

@[simp, grind =]
theorem mem_smallSupportSpec_iff (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (lam : ℝ) :
    lam ∈ smallSupportSpec G L ↔
      lam ∈ G.toAllPos.spec ∧
        ∃ x ∈ G.eigenspace lam, x ≠ 0 ∧ (Function.support x).ncard ≤ L := by
  rw [smallSupportSpec_def]
  exact @Finset.mem_filter ℝ
    (fun lam ↦ ∃ x ∈ G.eigenspace lam, x ≠ 0 ∧ (Function.support x).ncard ≤ L)
    (Classical.decPred _) _ _

@[simp, grind =]
theorem mem_largeSupportSpec_iff (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (lam : ℝ) :
    lam ∈ largeSupportSpec G L ↔
      lam ∈ G.toAllPos.spec ∧
        ∀ x ∈ G.eigenspace lam, x ≠ 0 → L + 1 ≤ (Function.support x).ncard := by
  rw [largeSupportSpec_def, Finset.mem_sdiff, mem_smallSupportSpec_iff]
  constructor
  · rintro ⟨hmem, hnot⟩
    refine ⟨hmem, fun x hx hne ↦ ?_⟩
    by_contra hlt
    exact hnot ⟨hmem, x, hx, hne, by omega⟩
  · rintro ⟨hmem, hall⟩
    refine ⟨hmem, fun ⟨_, x, hx, hne, hle⟩ ↦ ?_⟩
    have := hall x hx hne
    omega

/-- `smallSupportSpec G L ⊆ G.toAllPos.spec`. -/
theorem smallSupportSpec_subset (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    smallSupportSpec G L ⊆ G.toAllPos.spec := by
  intro lam hlam
  exact (mem_smallSupportSpec_iff G L lam).mp hlam |>.1

/-- `largeSupportSpec G L ⊆ G.toAllPos.spec`. -/
theorem largeSupportSpec_subset (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    largeSupportSpec G L ⊆ G.toAllPos.spec :=
  Finset.sdiff_subset

/-- `smallSupportSpec G L` and `largeSupportSpec G L` are disjoint. -/
theorem disjoint_smallSupportSpec_largeSupportSpec (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) :
    Disjoint (smallSupportSpec G L) (largeSupportSpec G L) :=
  disjoint_sdiff_self_right

/-- `smallSupportSpec G L ∪ largeSupportSpec G L = G.toAllPos.spec`. -/
theorem smallSupportSpec_union_largeSupportSpec (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) :
    smallSupportSpec G L ∪ largeSupportSpec G L = G.toAllPos.spec :=
  Finset.union_sdiff_of_subset (smallSupportSpec_subset G L)

/-- Equivalence with the infimum formulation `sInf {|supp(x)| : 0 ≠ x ∈ E_λ} ≤ L` for
`λ ∈ G.toAllPos.spec`. -/
theorem sInf_support_le_iff_mem_smallSupportSpec (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) {lam : ℝ} (hlam : lam ∈ G.toAllPos.spec) :
    sInf {k : ℕ | ∃ x ∈ G.eigenspace lam, x ≠ 0 ∧ (Function.support x).ncard = k} ≤ L ↔
      lam ∈ smallSupportSpec G L := by
  let S : Set ℕ := {k : ℕ | ∃ x ∈ G.eigenspace lam, x ≠ 0 ∧ (Function.support x).ncard = k}
  obtain ⟨x₀, hx₀, hx₀ne⟩ := G.toAllPos.exists_nonzero_eigenvector_of_mem_spec hlam
  rw [SignedGraph.eigenspace_toAllPos] at hx₀
  have hS_ne : S.Nonempty := ⟨(Function.support x₀).ncard, x₀, hx₀, hx₀ne, rfl⟩
  constructor
  · intro hinf
    have hmem : sInf S ∈ S := Nat.sInf_mem hS_ne
    rcases hmem with ⟨x, hx, hne, hcard⟩
    exact (mem_smallSupportSpec_iff G L lam).mpr ⟨hlam, x, hx, hne, hcard.symm ▸ hinf⟩
  · intro hmem
    obtain ⟨_, x, hx, hne, hle⟩ := (mem_smallSupportSpec_iff G L lam).mp hmem
    exact le_trans (Nat.sInf_le ⟨x, hx, hne, rfl⟩) hle

/-- Every eigenvalue in `largeSupportSpec G L` admits a nonzero eigenvector with support size at
least `L + 1`. -/
theorem exists_eigenvector_of_mem_largeSupportSpec (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) {lam : ℝ} (hlam : lam ∈ largeSupportSpec G L) :
    ∃ x ∈ G.eigenspace lam, x ≠ 0 ∧ L + 1 ≤ (Function.support x).ncard := by
  rw [mem_largeSupportSpec_iff] at hlam
  obtain ⟨x, hx, hne⟩ := G.toAllPos.exists_nonzero_eigenvector_of_mem_spec hlam.1
  rw [SignedGraph.eigenspace_toAllPos] at hx
  exact ⟨x, hx, hne, hlam.2 x hx hne⟩

end SupportPartition

/-! ### 4. Expectation Decomposition and First-Moment Extraction -/

section ExpectationSplit

private lemma ncard_preimage_boolCubeToSwitching {V : Type*} (S : Set (V → ℤˣ)) :
    ((boolCubeToSwitching V) ⁻¹' S).ncard = S.ncard := by
  classical
  rw [← Set.ncard_image_of_injective ((boolCubeToSwitching V) ⁻¹' S)
    (boolCubeToSwitching V).injective,
    (boolCubeToSwitching V).surjective.image_preimage]

/-- Real measure of `{ω : V → Bool | boolCubeToSwitching V ω ∈ S}` equals `ncard / 2 ^ |V|`. -/
theorem uniformBoolCubeMeasure_real_preimage_boolCubeToSwitching {V : Type*} [Fintype V]
    (S : Set (V → ℤˣ)) :
    (uniformBoolCubeMeasure V).real ((boolCubeToSwitching V) ⁻¹' S) =
      (S.ncard : ℝ) / (2 : ℝ) ^ Fintype.card V := by
  rw [uniformBoolCubeMeasure_real_apply, ncard_preimage_boolCubeToSwitching]

/-- Real probability that a uniform random switching lies in `S`. -/
theorem uniformBoolCubeMeasure_real_boolCubeToSwitching {V : Type*} [Fintype V]
    (S : Set (V → ℤˣ)) :
    (uniformBoolCubeMeasure V).real {ω | boolCubeToSwitching V ω ∈ S} =
      (S.ncard : ℝ) / (2 : ℝ) ^ Fintype.card V :=
  uniformBoolCubeMeasure_real_preimage_boolCubeToSwitching S

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma prob_boolCubeToSwitching_mem_eigenspaceOrthSwitchings (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    ((2 : ℝ) ^ Fintype.card V)⁻¹ *
        ∑ ω : V → Bool,
          (@ite ℝ (¬ (G.signedSwitch (boolCubeToSwitching V ω)).IsMainEigenvalue lam)
            (Classical.propDecidable _) 1 0) =
      (uniformBoolCubeMeasure V).real
        {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} := by
  classical
  have hsum :
      ∑ ω : V → Bool,
          (@ite ℝ (¬ (G.signedSwitch (boolCubeToSwitching V ω)).IsMainEigenvalue lam)
            (Classical.propDecidable _) 1 0) =
        ((Finset.univ.filter fun ω : V → Bool ↦
          boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp [not_isMainEigenvalue_signedSwitch_iff_mem_eigenspaceOrthSwitchings]
  rw [hsum, ← Set.ncard_coe_finset]
  have hcoe : ((Finset.univ.filter fun ω : V → Bool ↦
      boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam) : Set (V → Bool)) =
      {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} := by
    ext ω; simp
  rw [hcoe, uniformBoolCubeMeasure_real_apply, div_eq_inv_mul]

/-- **Expectation identity for `N(s)`**:
`E[N(s)] = ∑_{λ ∈ Λ_L} m_λ P(s ⊥ E_λ) + ∑_{λ ∈ Λ_L^c} m_λ P(s ⊥ E_λ)`. -/
theorem integral_nonMainEigenvalueCount_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) :
    (∫ ω : V → Bool,
      (nonMainEigenvalueCount G (boolCubeToSwitching V ω) : ℝ) ∂uniformBoolCubeMeasure V) =
      (∑ lam ∈ smallSupportSpec G L,
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          (uniformBoolCubeMeasure V).real
            {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam}) +
      (∑ lam ∈ largeSupportSpec G L,
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          (uniformBoolCubeMeasure V).real
            {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam}) := by
  classical
  rw [integral_uniformBoolCubeMeasure, smul_eq_mul]
  have hcast :
      ∑ ω : V → Bool, (nonMainEigenvalueCount G (boolCubeToSwitching V ω) : ℝ) =
        ∑ lam ∈ G.toAllPos.spec,
          (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
            ∑ ω : V → Bool,
              (@ite ℝ (¬ (G.signedSwitch (boolCubeToSwitching V ω)).IsMainEigenvalue lam)
                (Classical.propDecidable _) 1 0) := by
    simp_rw [nonMainEigenvalueCount_def, Nat.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : (G.signedSwitch (boolCubeToSwitching V ω)).IsMainEigenvalue lam <;> simp [h]
  rw [hcast, Finset.mul_sum]
  have hterm : ∀ lam ∈ G.toAllPos.spec,
      ((2 : ℝ) ^ Fintype.card V)⁻¹ *
        ((G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          ∑ ω : V → Bool,
            (@ite ℝ (¬ (G.signedSwitch (boolCubeToSwitching V ω)).IsMainEigenvalue lam)
              (Classical.propDecidable _) 1 0)) =
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          (uniformBoolCubeMeasure V).real
            {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} := by
    intro lam _
    rw [mul_left_comm, prob_boolCubeToSwitching_mem_eigenspaceOrthSwitchings]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_union (disjoint_smallSupportSpec_largeSupportSpec G L),
    smallSupportSpec_union_largeSupportSpec G L]

/-- **Expectation identity for `N_*(s)`**:
`E[N_*(s)] = ∑_{λ ∈ Λ_L} P(s ⊥ E_λ) + ∑_{λ ∈ Λ_L^c} P(s ⊥ E_λ)`. -/
theorem integral_distinctNonMainEigenvalueCount_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) :
    (∫ ω : V → Bool,
      (distinctNonMainEigenvalueCount G (boolCubeToSwitching V ω) : ℝ)
        ∂uniformBoolCubeMeasure V) =
      (∑ lam ∈ smallSupportSpec G L,
        (uniformBoolCubeMeasure V).real
          {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam}) +
      (∑ lam ∈ largeSupportSpec G L,
        (uniformBoolCubeMeasure V).real
          {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam}) := by
  classical
  rw [integral_uniformBoolCubeMeasure, smul_eq_mul]
  have hcast :
      ∑ ω : V → Bool, (distinctNonMainEigenvalueCount G (boolCubeToSwitching V ω) : ℝ) =
        ∑ lam ∈ G.toAllPos.spec,
          ∑ ω : V → Bool,
            (@ite ℝ (¬ (G.signedSwitch (boolCubeToSwitching V ω)).IsMainEigenvalue lam)
              (Classical.propDecidable _) 1 0) := by
    simp_rw [distinctNonMainEigenvalueCount_def, Nat.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : (G.signedSwitch (boolCubeToSwitching V ω)).IsMainEigenvalue lam <;> simp [h]
  rw [hcast, Finset.mul_sum]
  have hterm : ∀ lam ∈ G.toAllPos.spec,
      ((2 : ℝ) ^ Fintype.card V)⁻¹ *
        ∑ ω : V → Bool,
          (@ite ℝ (¬ (G.signedSwitch (boolCubeToSwitching V ω)).IsMainEigenvalue lam)
            (Classical.propDecidable _) 1 0) =
        (uniformBoolCubeMeasure V).real
          {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} := by
    intro lam _
    exact prob_boolCubeToSwitching_mem_eigenspaceOrthSwitchings G lam
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_union (disjoint_smallSupportSpec_largeSupportSpec G L),
    smallSupportSpec_union_largeSupportSpec G L]

/-- First-moment probabilistic method lemma: if the expectation of `f (boolCubeToSwitching V ω)`
under `uniformBoolCubeMeasure V` is at most `B`, then some switching `s : V → ℤˣ` satisfies
`f s ≤ B`. -/
theorem exists_boolCubeToSwitching_le_of_integral_le {W : Type*} [Fintype W]
    (f : (W → ℤˣ) → ℝ) {B : ℝ}
    (hB : (∫ ω : W → Bool, f (boolCubeToSwitching W ω) ∂uniformBoolCubeMeasure W) ≤ B) :
    ∃ s : W → ℤˣ, f s ≤ B := by
  classical
  rw [integral_uniformBoolCubeMeasure] at hB
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ Fintype.card W := by positivity
  have hsum : ∑ ω : W → Bool, f (boolCubeToSwitching W ω) ≤ (2 : ℝ) ^ Fintype.card W * B := by
    rw [smul_eq_mul] at hB
    exact (inv_mul_le_iff₀ h2pow).mp hB
  have hcard : ((Finset.univ : Finset (W → Bool)).card : ℝ) = (2 : ℝ) ^ Fintype.card W := by
    simp [Finset.card_univ, Fintype.card_bool]
  have hne : (Finset.univ : Finset (W → Bool)).Nonempty :=
    ⟨fun _ ↦ true, Finset.mem_univ _⟩
  by_contra hnone
  push Not at hnone
  have hlt : (2 : ℝ) ^ Fintype.card W * B < ∑ ω : W → Bool, f (boolCubeToSwitching W ω) := by
    calc (2 : ℝ) ^ Fintype.card W * B
      _ = ∑ _ω : W → Bool, B := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ < ∑ ω : W → Bool, f (boolCubeToSwitching W ω) :=
        Finset.sum_lt_sum_of_nonempty hne fun ω _ ↦ hnone (boolCubeToSwitching W ω)
  linarith

end ExpectationSplit

end Papers.arxiv_2609_27046
