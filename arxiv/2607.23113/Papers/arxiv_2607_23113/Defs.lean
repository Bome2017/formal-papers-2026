module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Topology.Baire.BanachCategory
import PaperLib.Topology.Baire.Pettis
import PaperLib.Topology.Instances.Real

/-!
# Linear Relations Modulo Meager Sets: Stabilizers, Relation Sets, and Topological Subgroups

Foundational definitions, algebraic identities, and topological-group preliminaries for Marek
Balcerzak and Paolo Leonetti, *Linear relations modulo meager sets* (`arXiv:2607.23113`,
`main8.tex`, Sections 2 and 3.1), formalized in Lean with standard
axioms.

Given subsets $A_1, \dots, A_k$ of an additive topological group $X$ and real weights
$\alpha_1, \dots, \alpha_k \in \mathbb{R}$, this module introduces the single-set translation
stabilizer modulo meager sets $\mathcal{D}(A) = \{x \in X : A + \{x\} =_b A\}$, the weighted and
unweighted multi-set relation sets $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$ and
$\mathcal{D}(A_1,\dots,A_k)$, the principal diagonal $\Delta_k \subseteq X^k$ and diagonal
stabilizer subgroup $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) \cap \Delta_k$,
partitions modulo meager sets, finite subset-sum sets $\mathrm{FS}(\alpha_1,\dots,\alpha_k)$, and
tail-projection / zero-prepending maps on $X^k$. Using Banach's category theorem, we prove
closedness of $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$ for Baire-measurable sets in
any topological group without sequentiality restrictions, together with the closed-subgroup
dichotomy on $\mathbb{R}$.

## Main declarations

- **Pointwise right translates, indicators, and translation invariance modulo meager sets**:
  - `TopologicalSpace.mem_add_singleton_iff`,
    `TopologicalSpace.add_singleton_zero`,
    `TopologicalSpace.add_singleton_indicator_one_apply`,
    `TopologicalSpace.compl_add_singleton`,
    `TopologicalSpace.add_singleton_add_singleton`,
    `TopologicalSpace.compl_indicator_one_apply`.
  - `TopologicalSpace.residualEq_iff_indicator_one_residualEq`,
    `TopologicalSpace.residualEq_iff_indicator_one_sub_residualEq_zero`,
    `TopologicalSpace.residualEq_add_singleton_iff`,
    `TopologicalSpace.residualEq_comp_sub_right_iff`,
    `TopologicalSpace.residualEq_comp_sub_right`.
- **Single-set stabilizer modulo meager sets $\mathcal{D}(A)$**:
  - `TopologicalSpace.meagreStabilizer`, `TopologicalSpace.meagreStabilizer_def`,
    `TopologicalSpace.mem_meagreStabilizer_iff`,
    `TopologicalSpace.mem_meagreStabilizer_iff_indicator`.
  - `TopologicalSpace.zero_mem_meagreStabilizer`,
    `TopologicalSpace.meagreStabilizer_compl`,
    `TopologicalSpace.meagreStabilizer_empty`,
    `TopologicalSpace.meagreStabilizer_univ`,
    `TopologicalSpace.neg_mem_meagreStabilizer`,
    `TopologicalSpace.neg_mem_meagreStabilizer_iff`,
    `TopologicalSpace.add_mem_meagreStabilizer`,
    `TopologicalSpace.sub_mem_meagreStabilizer`,
    `TopologicalSpace.meagreStabilizer_congr`,
    `TopologicalSpace.meagreStabilizer_eq_univ_of_isMeagre`,
    `TopologicalSpace.meagreStabilizer_eq_univ_of_mem_residual`.
  - `TopologicalSpace.meagreStabilizerAddSubgroup`,
    `TopologicalSpace.coe_meagreStabilizerAddSubgroup`,
    `TopologicalSpace.mem_meagreStabilizerAddSubgroup_iff`.
- **Weighted & unweighted multi-set relation sets $\mathcal{D}_{\alpha}(A)$ and $\mathcal{D}(A)$**:
  - `TopologicalSpace.meagreLinearRelSet`, `TopologicalSpace.meagreLinearRelSet_def`,
    `TopologicalSpace.mem_meagreLinearRelSet_iff`,
    `TopologicalSpace.mem_meagreLinearRelSet_iff_sum_eq`,
    `TopologicalSpace.zero_mem_meagreLinearRelSet`,
    `TopologicalSpace.meagreLinearRelSet_compl`,
    `TopologicalSpace.meagreLinearRelSet_congr`.
  - `TopologicalSpace.meagreRelSet`, `TopologicalSpace.meagreRelSet_def`,
    `TopologicalSpace.mem_meagreRelSet_iff`,
    `TopologicalSpace.mem_meagreRelSet_iff_sub_eq_zero`,
    `TopologicalSpace.meagreLinearRelSet_const_eq_meagreRelSet`,
    `TopologicalSpace.zero_mem_meagreRelSet`,
    `TopologicalSpace.meagreRelSet_compl`,
    `TopologicalSpace.meagreRelSet_congr`,
    `TopologicalSpace.mem_meagreLinearRelSet_fin_one_iff`,
    `TopologicalSpace.mem_meagreRelSet_fin_one_iff`.
  - `TopologicalSpace.indicator_add_singleton_sub_residualEq_zero_of_isMeagre_or_mem_residual`,
    `TopologicalSpace.mem_meagreLinearRelSet_succ_iff_init`,
    `TopologicalSpace.meagreLinearRelSet_succ_eq_preimage_init`,
    `TopologicalSpace.mem_meagreRelSet_succ_iff_init`,
    `TopologicalSpace.meagreRelSet_succ_eq_preimage_init`,
    `TopologicalSpace.mem_meagreLinearRelSet_iff_sum_mem_finset`,
    `TopologicalSpace.meagreLinearRelSet_eq_univ_of_forall_isMeagre_or_mem_residual`,
    `TopologicalSpace.meagreRelSet_eq_univ_of_forall_isMeagre_or_mem_residual`.
- **Principal diagonal $\Delta_k$ and diagonal stabilizer subgroup**:
  - `TopologicalSpace.principalDiag`, `TopologicalSpace.principalDiag_def`,
    `TopologicalSpace.mem_principalDiag_iff`, `TopologicalSpace.const_mem_principalDiag`.
  - `TopologicalSpace.meagreDiagStabilizer`, `TopologicalSpace.meagreDiagStabilizer_def`,
    `TopologicalSpace.mem_meagreDiagStabilizer_iff`,
    `TopologicalSpace.const_mem_meagreLinearRelSet_iff`,
    `TopologicalSpace.const_mem_meagreRelSet_iff`,
    `TopologicalSpace.meagreLinearRelSet_inter_principalDiag_eq`,
    `TopologicalSpace.principalDiag_subset_meagreLinearRelSet_iff`,
    `TopologicalSpace.principalDiag_subset_meagreRelSet_iff`.
  - `TopologicalSpace.zero_mem_meagreDiagStabilizer`,
    `TopologicalSpace.meagreDiagStabilizer_compl`,
    `TopologicalSpace.neg_mem_meagreDiagStabilizer`,
    `TopologicalSpace.neg_mem_meagreDiagStabilizer_iff`,
    `TopologicalSpace.add_mem_meagreDiagStabilizer`,
    `TopologicalSpace.sub_mem_meagreDiagStabilizer`,
    `TopologicalSpace.meagreDiagStabilizer_congr`,
    `TopologicalSpace.meagreDiagStabilizerAddSubgroup`,
    `TopologicalSpace.coe_meagreDiagStabilizerAddSubgroup`,
    `TopologicalSpace.mem_meagreDiagStabilizerAddSubgroup_iff`.
- **Closedness of relation sets and closed subgroups of $\mathbb{R}$**:
  - `TopologicalSpace.isClosed_setOf_sum_indicator_add_singleton_residualEq_zero`,
    `TopologicalSpace.isClosed_meagreLinearRelSet`,
    `TopologicalSpace.isClosed_meagreRelSet`,
    `TopologicalSpace.isClosed_meagreDiagStabilizer`,
    `TopologicalSpace.isClosed_meagreStabilizer`.
  - `Papers.arxiv_2607_23113.exists_eq_zmultiples_or_eq_top_of_isClosed`,
    `Papers.arxiv_2607_23113.exists_coe_eq_range_zsmul_or_eq_univ_of_isClosed`.
- **Partitions modulo meager sets, finite subset sums $\mathrm{FS}$, and tail helpers**:
  - `TopologicalSpace.IsModMeagrePartition`, `TopologicalSpace.isModMeagrePartition_def`,
    `TopologicalSpace.isModMeagrePartition_iff`, `TopologicalSpace.IsModMeagrePartition.congr`,
    `TopologicalSpace.isModMeagrePartition_congr`,
    `TopologicalSpace.isModMeagrePartition_fin_two_iff`,
    `TopologicalSpace.isModMeagrePartition_fin_two_iff_residualEq_compl`,
    `TopologicalSpace.IsModMeagrePartition.sum_indicator_one_residualEq`.
  - `TopologicalSpace.finiteSums`, `TopologicalSpace.finiteSums_def`,
    `TopologicalSpace.mem_finiteSums_iff`,
    `TopologicalSpace.HasDistinctFiniteSums`, `TopologicalSpace.hasDistinctFiniteSums_def`,
    `TopologicalSpace.hasDistinctFiniteSums_iff`,
    `TopologicalSpace.hasDistinctFiniteSums_iff_ncard_finiteSums`,
    `TopologicalSpace.HasDistinctFiniteSums.ne_zero`,
    `TopologicalSpace.HasDistinctFiniteSums.comp_emb`,
    `TopologicalSpace.HasDistinctFiniteSums.mem_meagreLinearRelSet_iff`,
    `TopologicalSpace.HasDistinctFiniteSums.meagreLinearRelSet_eq_pi`.
  - `TopologicalSpace.tailFamily`, `TopologicalSpace.tailFamily_def`,
    `TopologicalSpace.tailFamily_apply`,
    `TopologicalSpace.prependZero`, `TopologicalSpace.prependZero_def`,
    `TopologicalSpace.prependZero_apply`, `TopologicalSpace.prependZero_zero`,
    `TopologicalSpace.tailFamily_prependZero`, `TopologicalSpace.prependZero_injective`,
    `TopologicalSpace.mem_principalDiag_add_image_prependZero_iff`.

## Source correspondence

Coverage of `main8.tex`:
- Section 2 (`\label{sec:mainresults}`):
  - Right translates and single-set stabilizer $\mathcal{D}(A)$ (`lines 164–176, 282–285`):
    `TopologicalSpace.mem_add_singleton_iff`,
    `TopologicalSpace.add_singleton_indicator_one_apply`,
    `TopologicalSpace.compl_add_singleton`,
    `TopologicalSpace.add_singleton_add_singleton`,
    `TopologicalSpace.meagreStabilizer`,
    `TopologicalSpace.mem_meagreStabilizer_iff`,
    `TopologicalSpace.mem_meagreStabilizer_iff_indicator`.
  - Weighted & unweighted relation sets $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$ and
    $\mathcal{D}(A_1,\dots,A_k)$ (`lines 286–290`):
    `TopologicalSpace.meagreLinearRelSet`, `TopologicalSpace.meagreRelSet`,
    `TopologicalSpace.meagreLinearRelSet_const_eq_meagreRelSet`,
    `TopologicalSpace.mem_meagreLinearRelSet_fin_one_iff`,
    `TopologicalSpace.mem_meagreRelSet_fin_one_iff`.
  - Remark 2.6 (`\label{rmk:atleastonemeagercomeager}`, `lines 292–299`):
    `TopologicalSpace.indicator_add_singleton_sub_residualEq_zero_of_isMeagre_or_mem_residual`,
    `TopologicalSpace.mem_meagreLinearRelSet_succ_iff_init`,
    `TopologicalSpace.meagreLinearRelSet_succ_eq_preimage_init`,
    `TopologicalSpace.mem_meagreRelSet_succ_iff_init`,
    `TopologicalSpace.meagreRelSet_succ_eq_preimage_init`,
    `TopologicalSpace.mem_meagreLinearRelSet_iff_sum_mem_finset`,
    `TopologicalSpace.meagreLinearRelSet_eq_univ_of_forall_isMeagre_or_mem_residual`,
    `TopologicalSpace.meagreRelSet_eq_univ_of_forall_isMeagre_or_mem_residual`.
  - Partitions modulo $\mathscr{M}$, finite sums $\mathrm{FS}(\alpha_1,\dots,\alpha_k)$, principal
    diagonal $\Delta_k$, distinct finite sums, and tail shift (`lines 305–318, 425`):
    `TopologicalSpace.IsModMeagrePartition`,
    `TopologicalSpace.isModMeagrePartition_fin_two_iff`,
    `TopologicalSpace.isModMeagrePartition_fin_two_iff_residualEq_compl`,
    `TopologicalSpace.finiteSums`, `TopologicalSpace.HasDistinctFiniteSums`,
    `TopologicalSpace.hasDistinctFiniteSums_iff_ncard_finiteSums`,
    `TopologicalSpace.principalDiag`, `TopologicalSpace.tailFamily`,
    `TopologicalSpace.prependZero`,
    `TopologicalSpace.mem_principalDiag_add_image_prependZero_iff`.
- Section 3.1 (`\label{sec:preliminaries}`, `lines 509–619`):
  - Lemma 3.1 (`\label{lem:DAsubgroup}`, `lines 523–549`):
    `TopologicalSpace.meagreDiagStabilizer`,
    `TopologicalSpace.meagreLinearRelSet_inter_principalDiag_eq`,
    `TopologicalSpace.meagreDiagStabilizerAddSubgroup`,
    `TopologicalSpace.meagreStabilizerAddSubgroup`.
  - Lemma 3.2 (`\label{lem:DAclosed}`, `lines 564–612`, proved without sequentiality via Banach's
    category theorem):
    `TopologicalSpace.isClosed_setOf_sum_indicator_add_singleton_residualEq_zero`,
    `TopologicalSpace.isClosed_meagreLinearRelSet`,
    `TopologicalSpace.isClosed_meagreRelSet`,
    `TopologicalSpace.isClosed_meagreDiagStabilizer`,
    `TopologicalSpace.isClosed_meagreStabilizer`.
  - Lemma 3.3 (`\label{lem:closedadditivesubgroup}`, `lines 615–617`):
    `Papers.arxiv_2607_23113.exists_eq_zmultiples_or_eq_top_of_isClosed`,
    `Papers.arxiv_2607_23113.exists_coe_eq_range_zsmul_or_eq_univ_of_isClosed`.
-/

public section

open Filter Function Set
open scoped Pointwise Topology

namespace Papers.arxiv_2607_23113

open TopologicalSpace

/-! ### 1. Right-translate & indicator modulo-meager helpers -/

section PointwiseRightSingleton

variable {X : Type*} [AddGroup X]

/-- In an additive group $X$, an element $z$ belongs to the right translate $A + \{x\}$ if and only
if $z - x \in A$. -/
@[grind =]
theorem mem_add_singleton_iff {A : Set X} {x z : X} : z ∈ A + {x} ↔ z - x ∈ A := by
  rw [Set.add_singleton, Set.mem_image]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ by rwa [← eq_sub_iff_add_eq.mpr hax],
    fun hz ↦ ⟨z - x, hz, sub_add_cancel z x⟩⟩

/-- Evaluating the characteristic function of a right translate $A + \{x\}$ at $z$ shifts the
argument to $z - x$. -/
theorem add_singleton_indicator_one_apply (A : Set X) (x z : X) :
    (A + {x}).indicator (1 : X → ℝ) z = A.indicator (1 : X → ℝ) (z - x) := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply, mem_add_singleton_iff]

/-- Right translation by a singleton commutes with set complementation in an additive group. -/
theorem compl_add_singleton (A : Set X) (x : X) : Aᶜ + {x} = (A + {x})ᶜ := by
  ext z
  simp only [Set.mem_compl_iff, mem_add_singleton_iff]

/-- Right translation by the zero singleton leaves any subset $A \subseteq X$ unchanged. -/
theorem add_singleton_zero (A : Set X) : A + {(0 : X)} = A := by
  simp

/-- Iterated right translation by singletons composes additively:
$(A + \{x\}) + \{y\} = A + \{x + y\}$. -/
theorem add_singleton_add_singleton (A : Set X) (x y : X) :
    A + {x} + {y} = A + {x + y} := by
  rw [add_assoc, Set.singleton_add_singleton]

end PointwiseRightSingleton

section IndicatorPlain

/-- The real characteristic function of $A^c$ equals $1 - \mathbf{1}_A$ pointwise. -/
theorem compl_indicator_one_apply {X : Type*} (A : Set X) (z : X) :
    Aᶜ.indicator (1 : X → ℝ) z = 1 - A.indicator (1 : X → ℝ) z := by
  classical
  by_cases hz : z ∈ A <;> simp [hz]

end IndicatorPlain

section IndicatorResidualEq

variable {X : Type*} [TopologicalSpace X]

/-- Two subsets $A, B \subseteq X$ agree modulo meager sets if and only if their real
characteristic functions agree modulo meager sets. -/
theorem residualEq_iff_indicator_one_residualEq {A B : Set X} :
    (A =ᵇ B) ↔ A.indicator (1 : X → ℝ) =ᵇ B.indicator (1 : X → ℝ) := by
  classical
  rw [Filter.eventuallyEqSet_iff, Filter.EventuallyEq]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  by_cases hA : z ∈ A <;> by_cases hB : z ∈ B <;> simp [hA, hB]

/-- Two subsets $A, B \subseteq X$ agree modulo meager sets if and only if the difference
$\mathbf{1}_A - \mathbf{1}_B$ of their real characteristic functions vanishes modulo meager
sets. -/
theorem residualEq_iff_indicator_one_sub_residualEq_zero {A B : Set X} :
    (A =ᵇ B) ↔ (A.indicator (1 : X → ℝ) - B.indicator (1 : X → ℝ)) =ᵇ 0 := by
  rw [residualEq_iff_indicator_one_residualEq, Filter.EventuallyEq, Filter.EventuallyEq]
  exact eventually_congr (Eventually.of_forall fun z ↦ sub_eq_zero.symm)

end IndicatorResidualEq

section TranslationResidualEq

variable {X : Type*} [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X]

/-- Right translation by a singleton preserves residual eventual equality of sets in a topological
additive group. -/
theorem residualEq_add_singleton_iff {A B : Set X} (y : X) :
    (A + {y} =ᵇ B + {y}) ↔ (A =ᵇ B) := by
  rw [Set.add_singleton, Set.add_singleton]
  exact residualEq_image_add_right_iff y

/-- Precomposing functions $f, g : X \to \alpha$ with right subtraction $z \mapsto z - y$ preserves
agreement modulo meager sets in a topological additive group. -/
theorem residualEq_comp_sub_right_iff {α : Type*} {f g : X → α} (y : X) :
    ((fun z ↦ f (z - y)) =ᵇ fun z ↦ g (z - y)) ↔ f =ᵇ g := by
  have hmap : (residual X).map (fun z : X ↦ z - y) = residual X := by
    simpa only [sub_eq_add_neg] using Filter.map_add_right_residual (-y)
  change (∀ᶠ z in residual X, f (z - y) = g (z - y)) ↔ ∀ᶠ z in residual X, f z = g z
  rw [← Filter.eventually_map (P := fun w ↦ f w = g w), hmap]

/-- If $f =_b g$ modulo meager sets on a topological additive group $X$, then
$(z \mapsto f(z - y)) =_b (z \mapsto g(z - y))$ for every $y \in X$. -/
theorem residualEq_comp_sub_right {α : Type*} {f g : X → α} (h : f =ᵇ g) (y : X) :
    (fun z ↦ f (z - y)) =ᵇ fun z ↦ g (z - y) :=
  (residualEq_comp_sub_right_iff y).mpr h

end TranslationResidualEq

/-! ### 2. Single-set stabilizer modulo meager sets $\mathcal{D}(A)$ -/

section MeagreStabilizerDefs

variable {X : Type*} [TopologicalSpace X] [AddGroup X]

/-- The translation stabilizer $\mathcal{D}(A) = \{x \in X : A + \{x\} =_b A\}$ of a subset
$A \subseteq X$ modulo meager sets. -/
def meagreStabilizer (A : Set X) : Set X :=
  {x : X | A + {x} =ᵇ A}

/-- Explicit equational unfolding of `meagreStabilizer`. -/
lemma meagreStabilizer_def (A : Set X) :
    meagreStabilizer A = {x : X | A + {x} =ᵇ A} := by
  rfl

@[simp, grind =]
lemma mem_meagreStabilizer_iff {A : Set X} {x : X} :
    x ∈ meagreStabilizer A ↔ A + {x} =ᵇ A := by
  rfl

/-- Characterization of $\mathcal{D}(A)$ via vanishing of $\mathbf{1}_{A + \{x\}} - \mathbf{1}_A$
modulo meager sets. -/
theorem mem_meagreStabilizer_iff_indicator {A : Set X} {x : X} :
    x ∈ meagreStabilizer A ↔ ((A + {x}).indicator (1 : X → ℝ) - A.indicator (1 : X → ℝ)) =ᵇ 0 := by
  rw [mem_meagreStabilizer_iff, residualEq_iff_indicator_one_sub_residualEq_zero]

/-- Zero always belongs to $\mathcal{D}(A)$. -/
theorem zero_mem_meagreStabilizer (A : Set X) : (0 : X) ∈ meagreStabilizer A := by
  simp

/-- The stabilizer modulo meager sets is invariant under set complementation:
$\mathcal{D}(A^c) = \mathcal{D}(A)$. -/
@[simp]
theorem meagreStabilizer_compl (A : Set X) :
    meagreStabilizer Aᶜ = meagreStabilizer A := by
  ext x
  simp only [mem_meagreStabilizer_iff, compl_add_singleton]
  exact ⟨fun h ↦ by simpa only [compl_compl] using h.compl, EventuallyEqSet.compl⟩

/-- The stabilizer modulo meager sets of the empty set is the whole group. -/
@[simp]
theorem meagreStabilizer_empty : meagreStabilizer (∅ : Set X) = Set.univ := by
  ext x
  simp

/-- The stabilizer modulo meager sets of `Set.univ` is the whole group. -/
@[simp]
theorem meagreStabilizer_univ : meagreStabilizer (Set.univ : Set X) = Set.univ := by
  ext x
  have huniv : (Set.univ : Set X) + {x} = Set.univ := by
    ext z
    rw [mem_add_singleton_iff]
    simp
  simp [huniv]

end MeagreStabilizerDefs

section MeagreStabilizerTopologicalGroup

variable {X : Type*} [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X]

/-- In a topological additive group, $\mathcal{D}(A)$ is closed under negation. -/
theorem neg_mem_meagreStabilizer {A : Set X} {x : X} (hx : x ∈ meagreStabilizer A) :
    -x ∈ meagreStabilizer A := by
  rw [mem_meagreStabilizer_iff] at hx ⊢
  have hshift : A + {x} + {-x} =ᵇ A + {-x} := (residualEq_add_singleton_iff (-x)).mpr hx
  rw [add_singleton_add_singleton, add_neg_cancel, add_singleton_zero] at hshift
  exact hshift.symm

/-- Negation invariance of membership in $\mathcal{D}(A)$ in a topological additive group. -/
theorem neg_mem_meagreStabilizer_iff {A : Set X} {x : X} :
    -x ∈ meagreStabilizer A ↔ x ∈ meagreStabilizer A :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_meagreStabilizer h, neg_mem_meagreStabilizer⟩

/-- In a topological additive group, $\mathcal{D}(A)$ is closed under addition. -/
theorem add_mem_meagreStabilizer {A : Set X} {x y : X}
    (hx : x ∈ meagreStabilizer A) (hy : y ∈ meagreStabilizer A) :
    x + y ∈ meagreStabilizer A := by
  rw [mem_meagreStabilizer_iff] at hx hy ⊢
  rw [← add_singleton_add_singleton]
  exact ((residualEq_add_singleton_iff y).mpr hx).trans hy

/-- In a topological additive group, $\mathcal{D}(A)$ is closed under subtraction. -/
theorem sub_mem_meagreStabilizer {A : Set X} {x y : X}
    (hx : x ∈ meagreStabilizer A) (hy : y ∈ meagreStabilizer A) :
    x - y ∈ meagreStabilizer A := by
  rw [sub_eq_add_neg]
  exact add_mem_meagreStabilizer hx (neg_mem_meagreStabilizer hy)

/-- Invariance of $\mathcal{D}(A)$ under residual eventual equality $A =_b B$. -/
theorem meagreStabilizer_congr {A B : Set X} (h : A =ᵇ B) :
    meagreStabilizer A = meagreStabilizer B := by
  ext x
  simp only [mem_meagreStabilizer_iff]
  have hx : A + {x} =ᵇ B + {x} := (residualEq_add_singleton_iff x).mpr h
  exact ⟨fun hAx ↦ hx.symm.trans (hAx.trans h), fun hBx ↦ hx.trans (hBx.trans h.symm)⟩

/-- If $A \subseteq X$ is meager in a topological additive group, then $\mathcal{D}(A) = X$. -/
theorem meagreStabilizer_eq_univ_of_isMeagre {A : Set X} (hA : IsMeagre A) :
    meagreStabilizer A = Set.univ := by
  rw [meagreStabilizer_congr (Filter.eventuallyEqSet_empty.mpr hA), meagreStabilizer_empty]

/-- If $A \subseteq X$ is comeager (`A ∈ residual X`) in a topological additive group, then
$\mathcal{D}(A) = X$. -/
theorem meagreStabilizer_eq_univ_of_mem_residual {A : Set X} (hA : A ∈ residual X) :
    meagreStabilizer A = Set.univ := by
  rw [← meagreStabilizer_compl]
  exact meagreStabilizer_eq_univ_of_isMeagre (by rwa [IsMeagre, compl_compl])

/-- Bundled additive subgroup $\mathcal{D}(A) \le X$ of right-translation periods of $A$ modulo
meager sets in a topological additive group. -/
def meagreStabilizerAddSubgroup (A : Set X) : AddSubgroup X where
  carrier := meagreStabilizer A
  zero_mem' := zero_mem_meagreStabilizer A
  add_mem' hx hy := add_mem_meagreStabilizer hx hy
  neg_mem' hx := neg_mem_meagreStabilizer hx

@[simp, norm_cast, grind =]
theorem coe_meagreStabilizerAddSubgroup (A : Set X) :
    (meagreStabilizerAddSubgroup A : Set X) = meagreStabilizer A := by
  rfl

@[simp, grind =]
theorem mem_meagreStabilizerAddSubgroup_iff {A : Set X} {x : X} :
    x ∈ meagreStabilizerAddSubgroup A ↔ x ∈ meagreStabilizer A := by
  rfl

end MeagreStabilizerTopologicalGroup

/-! ### 3. Weighted & unweighted multi-set relation sets $\mathcal{D}_{\alpha}(A)$ and
$\mathcal{D}(A)$ -/

section MeagreLinearRelSetDefs

variable {X : Type*} [TopologicalSpace X] [AddGroup X]

/-- Weighted multi-set linear relation set
$\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) =
\{x \in X^k : \sum_{i=1}^k \alpha_i (\mathbf{1}_{A_i + \{x_i\}} - \mathbf{1}_{A_i}) =_b 0\}$
modulo meager sets. -/
def meagreLinearRelSet {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) : Set (Fin k → X) :=
  {x : Fin k → X |
    (fun z ↦ ∑ i, α i * ((A i + {x i}).indicator (1 : X → ℝ) z -
      (A i).indicator (1 : X → ℝ) z)) =ᵇ 0}

/-- Explicit equational unfolding of `meagreLinearRelSet`. -/
lemma meagreLinearRelSet_def {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) :
    meagreLinearRelSet α A =
      {x : Fin k → X |
        (fun z ↦ ∑ i, α i * ((A i + {x i}).indicator (1 : X → ℝ) z -
          (A i).indicator (1 : X → ℝ) z)) =ᵇ 0} := by
  rfl

@[simp, grind =]
lemma mem_meagreLinearRelSet_iff {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X} {x : Fin k → X} :
    x ∈ meagreLinearRelSet α A ↔
      (fun z ↦ ∑ i, α i * ((A i + {x i}).indicator (1 : X → ℝ) z -
        (A i).indicator (1 : X → ℝ) z)) =ᵇ 0 := by
  rfl

/-- Characterization of `meagreLinearRelSet α A` as agreement modulo meager sets of the weighted
indicator sums $\sum_i \alpha_i \mathbf{1}_{A_i + \{x_i\}}$ and
$\sum_i \alpha_i \mathbf{1}_{A_i}$. -/
theorem mem_meagreLinearRelSet_iff_sum_eq {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X}
    {x : Fin k → X} :
    x ∈ meagreLinearRelSet α A ↔
      (fun z ↦ ∑ i, α i * (A i + {x i}).indicator (1 : X → ℝ) z) =ᵇ
        (fun z ↦ ∑ i, α i * (A i).indicator (1 : X → ℝ) z) := by
  rw [mem_meagreLinearRelSet_iff, Filter.EventuallyEq, Filter.EventuallyEq]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.zero_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]

/-- The zero tuple always belongs to `meagreLinearRelSet α A`. -/
theorem zero_mem_meagreLinearRelSet {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) :
    (0 : Fin k → X) ∈ meagreLinearRelSet α A := by
  rw [mem_meagreLinearRelSet_iff]
  refine Eventually.of_forall fun z ↦ ?_
  simp

/-- Complementing every set $A_i$ preserves `meagreLinearRelSet α A`. -/
@[simp]
theorem meagreLinearRelSet_compl {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) :
    meagreLinearRelSet α (fun i ↦ (A i)ᶜ) = meagreLinearRelSet α A := by
  ext x
  simp only [mem_meagreLinearRelSet_iff, Filter.EventuallyEq, Pi.zero_apply]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  have hterm : ∀ i : Fin k,
      α i * (((A i)ᶜ + {x i}).indicator (1 : X → ℝ) z - (A i)ᶜ.indicator (1 : X → ℝ) z) =
        -(α i * ((A i + {x i}).indicator (1 : X → ℝ) z - (A i).indicator (1 : X → ℝ) z)) := by
    intro i
    rw [compl_add_singleton, compl_indicator_one_apply, compl_indicator_one_apply]
    ring
  simp only [hterm, Finset.sum_neg_distrib, neg_eq_zero]

/-- Unweighted multi-set relation set
$\mathcal{D}(A_1,\dots,A_k) = \mathcal{D}_{1,\dots,1}(A_1,\dots,A_k)$ modulo meager sets. -/
def meagreRelSet {k : ℕ} (A : Fin k → Set X) : Set (Fin k → X) :=
  meagreLinearRelSet (fun _ ↦ 1) A

/-- Explicit equational unfolding of `meagreRelSet`. -/
lemma meagreRelSet_def {k : ℕ} (A : Fin k → Set X) :
    meagreRelSet A = meagreLinearRelSet (fun _ ↦ 1) A := by
  rfl

/-- Membership characterization of `meagreRelSet A` via agreement modulo meager sets of
$\sum_i \mathbf{1}_{A_i + \{x_i\}}$ and $\sum_i \mathbf{1}_{A_i}$. -/
@[simp, grind =]
theorem mem_meagreRelSet_iff {k : ℕ} {A : Fin k → Set X} {x : Fin k → X} :
    x ∈ meagreRelSet A ↔
      (fun z ↦ ∑ i, (A i + {x i}).indicator (1 : X → ℝ) z) =ᵇ
        (fun z ↦ ∑ i, (A i).indicator (1 : X → ℝ) z) := by
  simpa only [meagreRelSet_def, one_mul] using
    (mem_meagreLinearRelSet_iff_sum_eq (α := fun _ ↦ 1) (A := A) (x := x))

/-- Difference-of-indicators characterization of `meagreRelSet A`. -/
theorem mem_meagreRelSet_iff_sub_eq_zero {k : ℕ} {A : Fin k → Set X} {x : Fin k → X} :
    x ∈ meagreRelSet A ↔
      (fun z ↦ ∑ i, ((A i + {x i}).indicator (1 : X → ℝ) z -
        (A i).indicator (1 : X → ℝ) z)) =ᵇ 0 := by
  simpa only [meagreRelSet_def, one_mul] using
    (mem_meagreLinearRelSet_iff (α := fun _ ↦ 1) (A := A) (x := x))

/-- For any nonzero constant weight $c \neq 0$, $\mathcal{D}_{c,\dots,c}(A_1,\dots,A_k)$ coincides
with the unweighted relation set $\mathcal{D}(A_1,\dots,A_k)$. -/
theorem meagreLinearRelSet_const_eq_meagreRelSet {k : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Fin k → Set X) :
    meagreLinearRelSet (fun _ ↦ c) A = meagreRelSet A := by
  ext x
  rw [mem_meagreLinearRelSet_iff, mem_meagreRelSet_iff_sub_eq_zero,
    Filter.EventuallyEq, Filter.EventuallyEq]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.zero_apply, ← Finset.mul_sum, mul_eq_zero, hc, false_or]

/-- The zero tuple always belongs to `meagreRelSet A`. -/
theorem zero_mem_meagreRelSet {k : ℕ} (A : Fin k → Set X) :
    (0 : Fin k → X) ∈ meagreRelSet A :=
  zero_mem_meagreLinearRelSet _ A

/-- Complementing every set $A_i$ preserves `meagreRelSet A`. -/
@[simp]
theorem meagreRelSet_compl {k : ℕ} (A : Fin k → Set X) :
    meagreRelSet (fun i ↦ (A i)ᶜ) = meagreRelSet A :=
  meagreLinearRelSet_compl _ A

/-- For $k = 1$ and $\alpha_0 \neq 0$, membership in `meagreLinearRelSet α A` reduces to membership
of the single coordinate $x_0$ in `meagreStabilizer (A 0)`. -/
theorem mem_meagreLinearRelSet_fin_one_iff {α : Fin 1 → ℝ} (hα : α 0 ≠ 0)
    {A : Fin 1 → Set X} {x : Fin 1 → X} :
    x ∈ meagreLinearRelSet α A ↔ x 0 ∈ meagreStabilizer (A 0) := by
  rw [mem_meagreLinearRelSet_iff, mem_meagreStabilizer_iff_indicator,
    Filter.EventuallyEq, Filter.EventuallyEq]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  simp only [Fin.sum_univ_one, Pi.zero_apply, Pi.sub_apply, mul_eq_zero, hα, false_or]

/-- For $k = 1$, membership in `meagreRelSet A` reduces to membership of $x_0$ in
`meagreStabilizer (A 0)`. -/
theorem mem_meagreRelSet_fin_one_iff {A : Fin 1 → Set X} {x : Fin 1 → X} :
    x ∈ meagreRelSet A ↔ x 0 ∈ meagreStabilizer (A 0) :=
  mem_meagreLinearRelSet_fin_one_iff one_ne_zero

end MeagreLinearRelSetDefs

/-! ### 4. Meager/comeager coordinate factorization and active-index reduction -/

section MeagreLinearRelSetTopologicalGroup

variable {X : Type*} [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X]

/-- Invariance of `meagreLinearRelSet α A` under coordinatewise residual eventual equality
$A_i =_b B_i$. -/
theorem meagreLinearRelSet_congr {k : ℕ} (α : Fin k → ℝ) {A B : Fin k → Set X}
    (h : ∀ i, A i =ᵇ B i) :
    meagreLinearRelSet α A = meagreLinearRelSet α B := by
  ext x
  simp only [mem_meagreLinearRelSet_iff, Filter.EventuallyEq, Pi.zero_apply]
  have h_ind : ∀ i : Fin k, (A i).indicator (1 : X → ℝ) =ᵇ (B i).indicator (1 : X → ℝ) :=
    fun i ↦ residualEq_iff_indicator_one_residualEq.mp (h i)
  have h_tr : ∀ i : Fin k,
      (A i + {x i}).indicator (1 : X → ℝ) =ᵇ (B i + {x i}).indicator (1 : X → ℝ) :=
    fun i ↦ residualEq_iff_indicator_one_residualEq.mp
      ((residualEq_add_singleton_iff (x i)).mpr (h i))
  have hall : ∀ᶠ z in residual X, ∀ i : Fin k,
      (A i).indicator (1 : X → ℝ) z = (B i).indicator (1 : X → ℝ) z ∧
        (A i + {x i}).indicator (1 : X → ℝ) z = (B i + {x i}).indicator (1 : X → ℝ) z :=
    eventually_all.mpr fun i ↦ (h_ind i).and (h_tr i)
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · filter_upwards [hA, hall] with z hz hAB
    simpa only [fun i ↦ (hAB i).1, fun i ↦ (hAB i).2] using hz
  · filter_upwards [hB, hall] with z hz hAB
    simpa only [← fun i ↦ (hAB i).1, ← fun i ↦ (hAB i).2] using hz

/-- Invariance of `meagreRelSet A` under coordinatewise residual eventual equality
$A_i =_b B_i$. -/
theorem meagreRelSet_congr {k : ℕ} {A B : Fin k → Set X} (h : ∀ i, A i =ᵇ B i) :
    meagreRelSet A = meagreRelSet B :=
  meagreLinearRelSet_congr _ h

/-- If $B \subseteq X$ is either meager or comeager in a topological additive group, then
$\mathbf{1}_{B + \{y\}} - \mathbf{1}_B =_b 0$ for every $y \in X$. -/
theorem indicator_add_singleton_sub_residualEq_zero_of_isMeagre_or_mem_residual
    {B : Set X} (hB : IsMeagre B ∨ B ∈ residual X) (y : X) :
    (fun z ↦ (B + {y}).indicator (1 : X → ℝ) z - B.indicator (1 : X → ℝ) z) =ᵇ 0 := by
  have hy : y ∈ meagreStabilizer B := by
    rcases hB with hm | hr
    · simp [meagreStabilizer_eq_univ_of_isMeagre hm]
    · simp [meagreStabilizer_eq_univ_of_mem_residual hr]
  exact mem_meagreStabilizer_iff_indicator.mp hy

/-- Product factorization along the last coordinate: if $A_k$ is meager or comeager, then
$x \in \mathcal{D}_{\alpha_1,\dots,\alpha_{k+1}}(A_1,\dots,A_{k+1})$ if and only if
$(x_1,\dots,x_k) \in \mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$. -/
theorem mem_meagreLinearRelSet_succ_iff_init {k : ℕ} {α : Fin (k + 1) → ℝ}
    {A : Fin (k + 1) → Set X}
    (hlast : IsMeagre (A (Fin.last k)) ∨ A (Fin.last k) ∈ residual X)
    {x : Fin (k + 1) → X} :
    x ∈ meagreLinearRelSet α A ↔ Fin.init x ∈ meagreLinearRelSet (Fin.init α) (Fin.init A) := by
  rw [mem_meagreLinearRelSet_iff, mem_meagreLinearRelSet_iff,
    Filter.EventuallyEq, Filter.EventuallyEq]
  have hvan : ∀ᶠ z in residual X,
      (A (Fin.last k) + {x (Fin.last k)}).indicator (1 : X → ℝ) z -
        (A (Fin.last k)).indicator (1 : X → ℝ) z = 0 :=
    indicator_add_singleton_sub_residualEq_zero_of_isMeagre_or_mem_residual hlast (x (Fin.last k))
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · filter_upwards [hx, hvan] with z hz hz_last
    rw [Fin.sum_univ_castSucc] at hz
    simpa only [Fin.init, Pi.zero_apply, hz_last, mul_zero, add_zero] using hz
  · filter_upwards [hx, hvan] with z hz hz_last
    rw [Fin.sum_univ_castSucc]
    simpa only [Fin.init, Pi.zero_apply, hz_last, mul_zero, add_zero] using hz

/-- Set-level product factorization of `meagreLinearRelSet` when the last set $A_k$ is meager or
comeager: $\mathcal{D}_{\alpha}(A) = \mathrm{init}^{-1}(\mathcal{D}_{\mathrm{init}\,\alpha}
(\mathrm{init}\,A))$. -/
theorem meagreLinearRelSet_succ_eq_preimage_init {k : ℕ} (α : Fin (k + 1) → ℝ)
    {A : Fin (k + 1) → Set X}
    (hlast : IsMeagre (A (Fin.last k)) ∨ A (Fin.last k) ∈ residual X) :
    meagreLinearRelSet α A = Fin.init ⁻¹' meagreLinearRelSet (Fin.init α) (Fin.init A) := by
  ext x
  exact mem_meagreLinearRelSet_succ_iff_init hlast

/-- Unweighted specialization of `mem_meagreLinearRelSet_succ_iff_init` when $A_k$ is meager or
comeager. -/
theorem mem_meagreRelSet_succ_iff_init {k : ℕ} {A : Fin (k + 1) → Set X}
    (hlast : IsMeagre (A (Fin.last k)) ∨ A (Fin.last k) ∈ residual X)
    {x : Fin (k + 1) → X} :
    x ∈ meagreRelSet A ↔ Fin.init x ∈ meagreRelSet (Fin.init A) := by
  rw [meagreRelSet_def, meagreRelSet_def]
  exact mem_meagreLinearRelSet_succ_iff_init hlast

/-- Set-level product factorization of `meagreRelSet` when the last set $A_k$ is meager or
comeager. -/
theorem meagreRelSet_succ_eq_preimage_init {k : ℕ} {A : Fin (k + 1) → Set X}
    (hlast : IsMeagre (A (Fin.last k)) ∨ A (Fin.last k) ∈ residual X) :
    meagreRelSet A = Fin.init ⁻¹' meagreRelSet (Fin.init A) := by
  ext x
  exact mem_meagreRelSet_succ_iff_init hlast

/-- Active-index reduction: if every set $A_i$ for $i \notin L$ is either meager or comeager, then
membership in `meagreLinearRelSet α A` depends only on the summands indexed by $i \in L$. -/
theorem mem_meagreLinearRelSet_iff_sum_mem_finset {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X}
    {L : Finset (Fin k)} (hL : ∀ i ∉ L, IsMeagre (A i) ∨ A i ∈ residual X) {x : Fin k → X} :
    x ∈ meagreLinearRelSet α A ↔
      (fun z ↦ ∑ i ∈ L, α i * ((A i + {x i}).indicator (1 : X → ℝ) z -
        (A i).indicator (1 : X → ℝ) z)) =ᵇ 0 := by
  rw [mem_meagreLinearRelSet_iff, Filter.EventuallyEq, Filter.EventuallyEq]
  have hoff : ∀ᶠ z in residual X, ∀ i : Fin k, i ∉ L →
      (A i + {x i}).indicator (1 : X → ℝ) z - (A i).indicator (1 : X → ℝ) z = 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ L
    · exact Eventually.of_forall fun _ hni ↦ (hni hi).elim
    · filter_upwards [indicator_add_singleton_sub_residualEq_zero_of_isMeagre_or_mem_residual
        (hL i hi) (x i)] with z hz _
      exact hz
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · filter_upwards [hx, hoff] with z hz hz_off
    rw [← Finset.sum_add_sum_compl L] at hz
    have hcompl : ∑ i ∈ Lᶜ, α i * ((A i + {x i}).indicator (1 : X → ℝ) z -
        (A i).indicator (1 : X → ℝ) z) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hz_off i (Finset.mem_compl.mp hi), mul_zero]
    simpa only [Pi.zero_apply, hcompl, add_zero] using hz
  · filter_upwards [hx, hoff] with z hz hz_off
    rw [← Finset.sum_add_sum_compl L]
    have hcompl : ∑ i ∈ Lᶜ, α i * ((A i + {x i}).indicator (1 : X → ℝ) z -
        (A i).indicator (1 : X → ℝ) z) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hz_off i (Finset.mem_compl.mp hi), mul_zero]
    simpa only [Pi.zero_apply, hcompl, add_zero] using hz

/-- If every set $A_i$ is either meager or comeager in a topological additive group, then
$\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) = X^k$. -/
theorem meagreLinearRelSet_eq_univ_of_forall_isMeagre_or_mem_residual {k : ℕ} (α : Fin k → ℝ)
    {A : Fin k → Set X} (hA : ∀ i, IsMeagre (A i) ∨ A i ∈ residual X) :
    meagreLinearRelSet α A = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [mem_meagreLinearRelSet_iff_sum_mem_finset (L := ∅) (fun i _ ↦ hA i)]
  refine Eventually.of_forall fun z ↦ ?_
  simp

/-- If every set $A_i$ is either meager or comeager in a topological additive group, then
$\mathcal{D}(A_1,\dots,A_k) = X^k$. -/
theorem meagreRelSet_eq_univ_of_forall_isMeagre_or_mem_residual {k : ℕ}
    {A : Fin k → Set X} (hA : ∀ i, IsMeagre (A i) ∨ A i ∈ residual X) :
    meagreRelSet A = Set.univ :=
  meagreLinearRelSet_eq_univ_of_forall_isMeagre_or_mem_residual _ hA

end MeagreLinearRelSetTopologicalGroup

/-! ### 5. Principal diagonal $\Delta_k$ & diagonal stabilizer subgroup -/

section PrincipalDiag

/-- The principal diagonal $\Delta_k = \{(x,\dots,x) \in X^k : x \in X\}$ of $X^k$. -/
def principalDiag (X : Type*) (k : ℕ) : Set (Fin k → X) :=
  Set.range (fun x : X ↦ fun _ : Fin k ↦ x)

/-- Explicit equational unfolding of `principalDiag`. -/
lemma principalDiag_def (X : Type*) (k : ℕ) :
    principalDiag X k = Set.range (fun x : X ↦ fun _ : Fin k ↦ x) := by
  rfl

@[simp, grind =]
lemma mem_principalDiag_iff {X : Type*} {k : ℕ} {v : Fin k → X} :
    v ∈ principalDiag X k ↔ ∃ x : X, (fun _ : Fin k ↦ x) = v := by
  rfl

/-- Every constant tuple $(x,\dots,x)$ belongs to `principalDiag X k`. -/
theorem const_mem_principalDiag {X : Type*} {k : ℕ} (x : X) :
    (fun _ : Fin k ↦ x) ∈ principalDiag X k :=
  ⟨x, rfl⟩

end PrincipalDiag

section MeagreDiagStabilizerDefs

variable {X : Type*} [TopologicalSpace X] [AddGroup X]

/-- The diagonal stabilizer
$\{x \in X : \sum_{i=1}^k \alpha_i (\mathbf{1}_{A_i + \{x\}} - \mathbf{1}_{A_i}) =_b 0\}$
consisting of uniform shifts $x \in X$ whose constant tuple $(x,\dots,x)$ lies in
`meagreLinearRelSet α A`. -/
def meagreDiagStabilizer {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) : Set X :=
  {x : X |
    (fun z ↦ ∑ i, α i * ((A i + {x}).indicator (1 : X → ℝ) z -
      (A i).indicator (1 : X → ℝ) z)) =ᵇ 0}

/-- Explicit equational unfolding of `meagreDiagStabilizer`. -/
lemma meagreDiagStabilizer_def {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) :
    meagreDiagStabilizer α A =
      {x : X |
        (fun z ↦ ∑ i, α i * ((A i + {x}).indicator (1 : X → ℝ) z -
          (A i).indicator (1 : X → ℝ) z)) =ᵇ 0} := by
  rfl

@[simp, grind =]
lemma mem_meagreDiagStabilizer_iff {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X} {x : X} :
    x ∈ meagreDiagStabilizer α A ↔
      (fun z ↦ ∑ i, α i * ((A i + {x}).indicator (1 : X → ℝ) z -
        (A i).indicator (1 : X → ℝ) z)) =ᵇ 0 := by
  rfl

/-- A constant tuple $(x,\dots,x)$ belongs to `meagreLinearRelSet α A` if and only if $x$ belongs
to `meagreDiagStabilizer α A`. -/
@[simp high]
theorem const_mem_meagreLinearRelSet_iff {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X} {x : X} :
    (fun _ : Fin k ↦ x) ∈ meagreLinearRelSet α A ↔ x ∈ meagreDiagStabilizer α A := by
  rfl

/-- A constant tuple $(x,\dots,x)$ belongs to `meagreRelSet A` if and only if $x$ belongs to
`meagreDiagStabilizer (fun _ ↦ 1) A`. -/
theorem const_mem_meagreRelSet_iff {k : ℕ} {A : Fin k → Set X} {x : X} :
    (fun _ : Fin k ↦ x) ∈ meagreRelSet A ↔ x ∈ meagreDiagStabilizer (fun _ ↦ 1) A := by
  rfl

/-- The intersection $\mathcal{D}_{\alpha}(A) \cap \Delta_k$ is the image of
`meagreDiagStabilizer α A` under the diagonal embedding $x \mapsto (x,\dots,x)$. -/
theorem meagreLinearRelSet_inter_principalDiag_eq {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) :
    meagreLinearRelSet α A ∩ principalDiag X k =
      (fun x : X ↦ fun _ : Fin k ↦ x) '' meagreDiagStabilizer α A := by
  ext v
  simp only [Set.mem_inter_iff, mem_principalDiag_iff, Set.mem_image]
  refine ⟨fun ⟨hv, x, hx⟩ ↦ ⟨x, ?_, hx⟩, fun ⟨x, hx, hxv⟩ ↦ ⟨?_, x, hxv⟩⟩
  · subst hx
    exact const_mem_meagreLinearRelSet_iff.mp hv
  · subst hxv
    exact const_mem_meagreLinearRelSet_iff.mpr hx

/-- The principal diagonal $\Delta_k$ is contained in `meagreLinearRelSet α A` if and only if
`meagreDiagStabilizer α A` equals the whole space $X$. -/
theorem principalDiag_subset_meagreLinearRelSet_iff {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X} :
    principalDiag X k ⊆ meagreLinearRelSet α A ↔ meagreDiagStabilizer α A = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦
    const_mem_meagreLinearRelSet_iff.mp (h (const_mem_principalDiag x)), fun h v hv ↦ ?_⟩
  rcases mem_principalDiag_iff.mp hv with ⟨x, rfl⟩
  rw [const_mem_meagreLinearRelSet_iff, h]
  exact Set.mem_univ x

/-- The principal diagonal $\Delta_k$ is contained in `meagreRelSet A` if and only if
`meagreDiagStabilizer (fun _ ↦ 1) A` equals the whole space $X$. -/
theorem principalDiag_subset_meagreRelSet_iff {k : ℕ} {A : Fin k → Set X} :
    principalDiag X k ⊆ meagreRelSet A ↔ meagreDiagStabilizer (fun _ ↦ 1) A = Set.univ :=
  principalDiag_subset_meagreLinearRelSet_iff

/-- Zero always belongs to `meagreDiagStabilizer α A`. -/
theorem zero_mem_meagreDiagStabilizer {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) :
    (0 : X) ∈ meagreDiagStabilizer α A := by
  rw [mem_meagreDiagStabilizer_iff]
  refine Eventually.of_forall fun z ↦ ?_
  simp

/-- Complementing every set $A_i$ preserves `meagreDiagStabilizer α A`. -/
@[simp]
theorem meagreDiagStabilizer_compl {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) :
    meagreDiagStabilizer α (fun i ↦ (A i)ᶜ) = meagreDiagStabilizer α A := by
  ext x
  rw [← const_mem_meagreLinearRelSet_iff, meagreLinearRelSet_compl,
    const_mem_meagreLinearRelSet_iff]

end MeagreDiagStabilizerDefs

section MeagreDiagStabilizerTopologicalGroup

variable {X : Type*} [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X]

private lemma sum_indicator_add_singleton_shift_of_mem_meagreDiagStabilizer
    {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X} {x : X}
    (hx : x ∈ meagreDiagStabilizer α A) (y : X) :
    (fun z ↦ ∑ i, α i * ((A i + {x + y}).indicator (1 : X → ℝ) z -
      (A i + {y}).indicator (1 : X → ℝ) z)) =ᵇ 0 := by
  have htr := residualEq_comp_sub_right (mem_meagreDiagStabilizer_iff.mp hx) y
  filter_upwards [htr] with z hz
  have hcongr : ∑ i, α i * ((A i + {x + y}).indicator (1 : X → ℝ) z -
      (A i + {y}).indicator (1 : X → ℝ) z) =
        ∑ i, α i * ((A i + {x}).indicator (1 : X → ℝ) (z - y) -
          (A i).indicator (1 : X → ℝ) (z - y)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← add_singleton_add_singleton, add_singleton_indicator_one_apply]
  simpa only [Pi.zero_apply, hcongr] using hz

/-- In a topological additive group, `meagreDiagStabilizer α A` is closed under negation. -/
theorem neg_mem_meagreDiagStabilizer {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X} {x : X}
    (hx : x ∈ meagreDiagStabilizer α A) :
    -x ∈ meagreDiagStabilizer α A := by
  have hshift := sum_indicator_add_singleton_shift_of_mem_meagreDiagStabilizer hx (-x)
  rw [mem_meagreDiagStabilizer_iff]
  filter_upwards [hshift] with z hz
  have hsum : ∑ i, α i * ((A i).indicator (1 : X → ℝ) z -
      (A i + {-x}).indicator (1 : X → ℝ) z) = 0 := by
    simpa only [add_neg_cancel, add_singleton_zero, Pi.zero_apply] using hz
  have hneg : ∑ i, α i * ((A i + {-x}).indicator (1 : X → ℝ) z -
      (A i).indicator (1 : X → ℝ) z) =
        -(∑ i, α i * ((A i).indicator (1 : X → ℝ) z -
          (A i + {-x}).indicator (1 : X → ℝ) z)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [Pi.zero_apply, hneg, hsum, neg_zero]

/-- Negation invariance of membership in `meagreDiagStabilizer α A`. -/
theorem neg_mem_meagreDiagStabilizer_iff {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X} {x : X} :
    -x ∈ meagreDiagStabilizer α A ↔ x ∈ meagreDiagStabilizer α A :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_meagreDiagStabilizer h, neg_mem_meagreDiagStabilizer⟩

/-- In a topological additive group, `meagreDiagStabilizer α A` is closed under addition. -/
theorem add_mem_meagreDiagStabilizer {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X} {x y : X}
    (hx : x ∈ meagreDiagStabilizer α A) (hy : y ∈ meagreDiagStabilizer α A) :
    x + y ∈ meagreDiagStabilizer α A := by
  have hshift := sum_indicator_add_singleton_shift_of_mem_meagreDiagStabilizer hx y
  rw [mem_meagreDiagStabilizer_iff] at hy ⊢
  filter_upwards [hshift, hy] with z hz_xy hz_y
  have htel : ∑ i, α i * ((A i + {x + y}).indicator (1 : X → ℝ) z -
      (A i).indicator (1 : X → ℝ) z) =
        (∑ i, α i * ((A i + {x + y}).indicator (1 : X → ℝ) z -
          (A i + {y}).indicator (1 : X → ℝ) z)) +
        (∑ i, α i * ((A i + {y}).indicator (1 : X → ℝ) z -
          (A i).indicator (1 : X → ℝ) z)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [Pi.zero_apply, htel, hz_xy, hz_y, Pi.zero_apply, add_zero]

/-- In a topological additive group, `meagreDiagStabilizer α A` is closed under subtraction. -/
theorem sub_mem_meagreDiagStabilizer {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X} {x y : X}
    (hx : x ∈ meagreDiagStabilizer α A) (hy : y ∈ meagreDiagStabilizer α A) :
    x - y ∈ meagreDiagStabilizer α A := by
  rw [sub_eq_add_neg]
  exact add_mem_meagreDiagStabilizer hx (neg_mem_meagreDiagStabilizer hy)

/-- Invariance of `meagreDiagStabilizer α A` under coordinatewise residual eventual equality
$A_i =_b B_i$. -/
theorem meagreDiagStabilizer_congr {k : ℕ} (α : Fin k → ℝ) {A B : Fin k → Set X}
    (h : ∀ i, A i =ᵇ B i) :
    meagreDiagStabilizer α A = meagreDiagStabilizer α B := by
  ext x
  rw [← const_mem_meagreLinearRelSet_iff, meagreLinearRelSet_congr α h,
    const_mem_meagreLinearRelSet_iff]

/-- Bundled additive subgroup
$\{x \in X : \sum_{i=1}^k \alpha_i (\mathbf{1}_{A_i + \{x\}} - \mathbf{1}_{A_i}) =_b 0\} \le X$
of uniform translation periods modulo meager sets in a topological additive group. -/
def meagreDiagStabilizerAddSubgroup {k : ℕ} (α : Fin k → ℝ)
    (A : Fin k → Set X) : AddSubgroup X where
  carrier := meagreDiagStabilizer α A
  zero_mem' := zero_mem_meagreDiagStabilizer α A
  add_mem' hx hy := add_mem_meagreDiagStabilizer hx hy
  neg_mem' hx := neg_mem_meagreDiagStabilizer hx

@[simp, norm_cast, grind =]
theorem coe_meagreDiagStabilizerAddSubgroup {k : ℕ} (α : Fin k → ℝ) (A : Fin k → Set X) :
    (meagreDiagStabilizerAddSubgroup α A : Set X) = meagreDiagStabilizer α A := by
  rfl

@[simp, grind =]
theorem mem_meagreDiagStabilizerAddSubgroup_iff {k : ℕ} {α : Fin k → ℝ} {A : Fin k → Set X}
    {x : X} :
    x ∈ meagreDiagStabilizerAddSubgroup α A ↔ x ∈ meagreDiagStabilizer α A := by
  rfl

end MeagreDiagStabilizerTopologicalGroup

/-! ### 6. Closedness of linear relation sets in topological groups -/

private lemma isNowhereDense_frontier_of_isOpen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) :
    IsNowhereDense (frontier U) := by
  rw [isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
  exact interior_frontier hU.isClosed_compl

section Closedness

variable {X : Type*} [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X]

/-- In any topological additive group $X$, if $A_1, \dots, A_k \subseteq X$ have the Baire property
and $\alpha_1, \dots, \alpha_k \in \mathbb{R}$, then the set of shift tuples
$\{x \in X^k : \sum_{i=1}^k \alpha_i \mathbf{1}_{A_i + \{x_i\}} =_b 0\}$ is closed in $X^k$. -/
theorem isClosed_setOf_sum_indicator_add_singleton_residualEq_zero
    {k : ℕ} (α : Fin k → ℝ) {A : Fin k → Set X}
    (hA : ∀ i, BaireMeasurableSet (A i)) :
    IsClosed {x : Fin k → X |
      (fun z ↦ ∑ i, α i * (A i + {x i}).indicator (1 : X → ℝ) z) =ᵇ 0} := by
  choose U hUo hAU using fun i ↦ (hA i).residualEq_isOpen
  have hset_eq : {x : Fin k → X |
      (fun z ↦ ∑ i, α i * (A i + {x i}).indicator (1 : X → ℝ) z) =ᵇ 0} =
    {x : Fin k → X |
      (fun z ↦ ∑ i, α i * (U i + {x i}).indicator (1 : X → ℝ) z) =ᵇ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Filter.EventuallyEq, Pi.zero_apply]
    have hall : ∀ᶠ z in residual X, ∀ i : Fin k,
        (A i + {x i}).indicator (1 : X → ℝ) z = (U i + {x i}).indicator (1 : X → ℝ) z :=
      eventually_all.mpr fun i ↦ residualEq_iff_indicator_one_residualEq.mp
        ((residualEq_add_singleton_iff (x i)).mpr (hAU i))
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · filter_upwards [hx, hall] with z hz hUeq
      simpa only [fun i ↦ hUeq i] using hz
    · filter_upwards [hx, hall] with z hz hUeq
      simpa only [← fun i ↦ hUeq i] using hz
  rw [hset_eq, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let E : (Fin k → X) → Set X := fun y ↦
    {z : X | ∑ i, α i * (U i + {y i}).indicator (1 : X → ℝ) z ≠ 0}
  have hx_not_meagre : ¬ IsMeagre (E x) := by
    intro hm
    apply hx
    change {z : X | ∑ i, α i * (U i + {x i}).indicator (1 : X → ℝ) z = 0} ∈ residual X
    filter_upwards [hm] with z hz
    exact not_not.mp hz
  let S : Set X := ⋃ i : Fin k, (fun z : X ↦ z + (-x i)) ⁻¹' frontier (U i)
  have hS_meagre : IsMeagre S := by
    refine isMeagre_iUnion fun i ↦ ?_
    exact ((isNowhereDense_preimage_add_right_iff (-x i)).mpr
      (isNowhereDense_frontier_of_isOpen (hUo i))).isMeagre
  have hex_z₀ : ∃ z₀ ∈ E x, z₀ ∈ meagreSupport (E x) ∧ z₀ ∉ S := by
    by_contra hnone
    push Not at hnone
    apply hx_not_meagre
    refine ((isMeagre_diff_meagreSupport (E x)).union hS_meagre).mono fun z hzE ↦ ?_
    by_cases hz_supp : z ∈ meagreSupport (E x)
    · exact Or.inr (hnone z hzE hz_supp)
    · exact Or.inl ⟨hzE, hz_supp⟩
  rcases hex_z₀ with ⟨z₀, hz₀E, hz₀_supp, hz₀_notS⟩
  classical
  let V : Fin k → Set X := fun i ↦ if z₀ - x i ∈ U i then U i else (closure (U i))ᶜ
  have hVo : ∀ i, IsOpen (V i) := fun i ↦ by
    dsimp only [V]
    split_ifs
    · exact hUo i
    · exact isClosed_closure.isOpen_compl
  have hz₀V : ∀ i, z₀ - x i ∈ V i := fun i ↦ by
    dsimp only [V]
    split_ifs with hmem
    · exact hmem
    · intro hcl
      apply hz₀_notS
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change z₀ + (-x i) ∈ frontier (U i)
      rw [← sub_eq_add_neg, (hUo i).frontier_eq]
      exact ⟨hcl, hmem⟩
  have hV_const : ∀ i, ∀ w ∈ V i,
      (U i).indicator (1 : X → ℝ) w = (U i).indicator (1 : X → ℝ) (z₀ - x i) := by
    intro i w hw
    dsimp only [V] at hw
    split_ifs at hw with hmem
    · simp [hmem, hw]
    · have hw_notU : w ∉ U i := fun hwU ↦ hw (subset_closure hwU)
      simp [hmem, hw_notU]
  have hnhds_pair : ∀ i : Fin k, ∃ O_i ∈ 𝓝 z₀, ∃ N_i ∈ 𝓝 (x i),
      ∀ z ∈ O_i, ∀ t ∈ N_i, z - t ∈ V i := by
    intro i
    have hcont : ContinuousAt (fun q : X × X ↦ q.1 - q.2) (z₀, x i) :=
      continuous_sub.continuousAt
    have hpre : {q : X × X | q.1 - q.2 ∈ V i} ∈ 𝓝 (z₀, x i) :=
      hcont.preimage_mem_nhds ((hVo i).mem_nhds (hz₀V i))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨O_i, hOi, N_i, hNi, hsub⟩
    exact ⟨O_i, hOi, N_i, hNi, fun z hz t ht ↦ Set.mem_ofPred.mp (hsub (Set.mk_mem_prod hz ht))⟩
  choose O_i hOi N_i hNi hON using hnhds_pair
  let O : Set X := ⋂ i : Fin k, O_i i
  have hO_nhds : O ∈ 𝓝 z₀ := Filter.iInter_mem.mpr hOi
  have hO_not_meagre : ¬ IsMeagre O := fun hOm ↦
    (mem_meagreSupport_iff.mp hz₀_supp) O hO_nhds (hOm.mono Set.inter_subset_left)
  have hpi_nhds : Set.pi Set.univ N_i ∈ 𝓝 x :=
    set_pi_mem_nhds Set.finite_univ fun i _ ↦ hNi i
  refine Filter.mem_of_superset hpi_nhds fun y hy hy_mem ↦ hO_not_meagre ?_
  have hy_meagre : IsMeagre (E y) := by
    change {z : X | ∑ i, α i * (U i + {y i}).indicator (1 : X → ℝ) z = 0} ∈ residual X at hy_mem
    rw [IsMeagre]
    filter_upwards [hy_mem] with z hz hne
    exact hne hz
  refine hy_meagre.mono fun z hzO ↦ ?_
  have hsum_eq : ∑ i, α i * (U i + {y i}).indicator (1 : X → ℝ) z =
      ∑ i, α i * (U i + {x i}).indicator (1 : X → ℝ) z₀ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_singleton_indicator_one_apply, add_singleton_indicator_one_apply,
      hV_const i (z - y i) (hON i z (Set.mem_iInter.mp hzO i) (y i) (hy i (Set.mem_univ i)))]
  change ∑ i, α i * (U i + {y i}).indicator (1 : X → ℝ) z ≠ 0
  rw [hsum_eq]
  exact hz₀E

/-- In any topological additive group $X$, if $A_1, \dots, A_k \subseteq X$ have the Baire property
and $\alpha_1, \dots, \alpha_k \in \mathbb{R}$, then the weighted linear relation set
`meagreLinearRelSet α A` is closed in $X^k$. -/
theorem isClosed_meagreLinearRelSet {k : ℕ} (α : Fin k → ℝ) {A : Fin k → Set X}
    (hA : ∀ i, BaireMeasurableSet (A i)) :
    IsClosed (meagreLinearRelSet α A) := by
  let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
  let β : Fin (k + k) → ℝ := fun j ↦
    match e.symm j with
    | Sum.inl i => α i
    | Sum.inr i => -α i
  let B : Fin (k + k) → Set X := fun j ↦
    match e.symm j with
    | Sum.inl i => A i
    | Sum.inr i => A i
  let ι : (Fin k → X) → (Fin (k + k) → X) := fun x j ↦
    match e.symm j with
    | Sum.inl i => x i
    | Sum.inr _ => 0
  have hB : ∀ j, BaireMeasurableSet (B j) := fun j ↦ by
    dsimp only [B]
    cases e.symm j with
    | inl i => exact hA i
    | inr i => exact hA i
  have hι_cont : Continuous ι := by
    refine continuous_pi fun j ↦ ?_
    dsimp only [ι]
    cases e.symm j with
    | inl i => exact continuous_apply i
    | inr _ => exact continuous_const
  have hpre : meagreLinearRelSet α A =
      ι ⁻¹' {y : Fin (k + k) → X |
        (fun z ↦ ∑ j, β j * (B j + {y j}).indicator (1 : X → ℝ) z) =ᵇ 0} := by
    ext x
    simp only [mem_meagreLinearRelSet_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Filter.EventuallyEq, Pi.zero_apply]
    refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
    have hsplit : ∑ j : Fin (k + k), β j * (B j + {ι x j}).indicator (1 : X → ℝ) z =
        ∑ i : Fin k, α i * ((A i + {x i}).indicator (1 : X → ℝ) z -
          (A i).indicator (1 : X → ℝ) z) := by
      rw [← e.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [β, B, ι]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      dsimp only
      rw [add_singleton_zero]
      ring
    rw [hsplit]
  rw [hpre]
  exact (isClosed_setOf_sum_indicator_add_singleton_residualEq_zero β hB).preimage hι_cont

/-- In any topological additive group $X$, if $A_1, \dots, A_k \subseteq X$ have the Baire
property, then the unweighted relation set `meagreRelSet A` is closed in $X^k$. -/
theorem isClosed_meagreRelSet {k : ℕ} {A : Fin k → Set X}
    (hA : ∀ i, BaireMeasurableSet (A i)) :
    IsClosed (meagreRelSet A) := by
  rw [meagreRelSet_def]
  exact isClosed_meagreLinearRelSet _ hA

/-- In any topological additive group $X$, if $A_1, \dots, A_k \subseteq X$ have the Baire property
and $\alpha_1, \dots, \alpha_k \in \mathbb{R}$, then `meagreDiagStabilizer α A` is closed in $X$. -/
theorem isClosed_meagreDiagStabilizer {k : ℕ} (α : Fin k → ℝ) {A : Fin k → Set X}
    (hA : ∀ i, BaireMeasurableSet (A i)) :
    IsClosed (meagreDiagStabilizer α A) :=
  (isClosed_meagreLinearRelSet α hA).preimage (continuous_pi fun _ ↦ continuous_id)

/-- In any topological additive group $X$, if $A \subseteq X$ has the Baire property, then the
single-set stabilizer `meagreStabilizer A` is closed in $X$. -/
theorem isClosed_meagreStabilizer {A : Set X} (hA : BaireMeasurableSet A) :
    IsClosed (meagreStabilizer A) := by
  have heq : meagreStabilizer A =
      (fun x : X ↦ fun _ : Fin 1 ↦ x) ⁻¹' meagreRelSet (fun _ : Fin 1 ↦ A) := by
    ext x
    exact (mem_meagreRelSet_fin_one_iff (A := fun _ : Fin 1 ↦ A) (x := fun _ ↦ x)).symm
  rw [heq]
  exact (isClosed_meagreRelSet (fun _ ↦ hA)).preimage (continuous_pi fun _ ↦ continuous_id)

end Closedness

/-! ### 8. Partitions modulo meager sets, finite subset sums $\mathrm{FS}$, and tail helpers -/

section ModMeagrePartition

variable {X : Type*} [TopologicalSpace X]

/-- An indexed family $(A_i)_{i \in \iota}$ of subsets of $X$ is a *partition modulo meager sets*
if $\bigcup_i A_i$ is comeager (`∈ residual X`) and $A_i \cap A_j$ is meager for all $i \neq j$. -/
def IsModMeagrePartition {ι : Type*} (A : ι → Set X) : Prop :=
  (⋃ i, A i) ∈ residual X ∧ Pairwise fun i j ↦ IsMeagre (A i ∩ A j)

/-- Explicit equational unfolding of `IsModMeagrePartition`. -/
lemma isModMeagrePartition_def {ι : Type*} (A : ι → Set X) :
    IsModMeagrePartition A =
      ((⋃ i, A i) ∈ residual X ∧ Pairwise fun i j ↦ IsMeagre (A i ∩ A j)) := by
  rfl

@[simp, grind =]
lemma isModMeagrePartition_iff {ι : Type*} {A : ι → Set X} :
    IsModMeagrePartition A ↔
      (⋃ i, A i) ∈ residual X ∧ Pairwise fun i j ↦ IsMeagre (A i ∩ A j) := by
  rfl

/-- For a countable index type $\iota$, `IsModMeagrePartition` is preserved under indexwise
residual eventual equality $A_i =_b B_i$. -/
theorem IsModMeagrePartition.congr {ι : Type*} [Countable ι] {A B : ι → Set X}
    (hAB : ∀ i, A i =ᵇ B i) (hA : IsModMeagrePartition A) :
    IsModMeagrePartition B := by
  rcases isModMeagrePartition_iff.mp hA with ⟨hcov, hdisj⟩
  refine isModMeagrePartition_iff.mpr ⟨?_, fun i j hij ↦ ?_⟩
  · have hu : (⋃ i, A i) =ᵇ ⋃ i, B i := EventuallyEqSet.countable_iUnion hAB
    exact (Filter.eventuallyEqSet_univ.mp
      (hu.symm.trans (Filter.eventuallyEqSet_univ.mpr hcov)))
  · have hint : A i ∩ A j =ᵇ B i ∩ B j := (hAB i).inter (hAB j)
    exact Filter.eventuallyEqSet_empty.mp
      (hint.symm.trans (Filter.eventuallyEqSet_empty.mpr (hdisj hij)))

/-- Equivalence form of `IsModMeagrePartition.congr` for countable index families. -/
theorem isModMeagrePartition_congr {ι : Type*} [Countable ι] {A B : ι → Set X}
    (hAB : ∀ i, A i =ᵇ B i) :
    IsModMeagrePartition A ↔ IsModMeagrePartition B :=
  ⟨IsModMeagrePartition.congr hAB, IsModMeagrePartition.congr fun i ↦ (hAB i).symm⟩

/-- Two subsets $A, B \subseteq X$ form a partition modulo meager sets if and only if $A \cup B$ is
comeager and $A \cap B$ is meager. -/
theorem isModMeagrePartition_fin_two_iff {A B : Set X} :
    IsModMeagrePartition ![A, B] ↔ A ∪ B ∈ residual X ∧ IsMeagre (A ∩ B) := by
  rw [isModMeagrePartition_iff]
  have hunion : (⋃ i : Fin 2, ![A, B] i) = A ∪ B := by
    ext x
    simp [Fin.exists_fin_two]
  rw [hunion]
  refine and_congr_right fun _ ↦ ⟨fun hp ↦ hp (by decide : (0 : Fin 2) ≠ 1), fun hm i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [Set.inter_comm]

/-- Two subsets $A, B \subseteq X$ form a partition modulo meager sets if and only if $A =_b B^c$
modulo meager sets. -/
theorem isModMeagrePartition_fin_two_iff_residualEq_compl {A B : Set X} :
    IsModMeagrePartition ![A, B] ↔ A =ᵇ Bᶜ := by
  rw [isModMeagrePartition_fin_two_iff, IsMeagre, Filter.eventuallyEqSet_iff]
  change (∀ᶠ x in residual X, x ∈ A ∨ x ∈ B) ∧ (∀ᶠ x in residual X, ¬ (x ∈ A ∧ x ∈ B)) ↔
    ∀ᶠ x in residual X, x ∈ A ↔ x ∉ B
  rw [← Filter.eventually_and]
  exact eventually_congr (Eventually.of_forall fun x ↦ by tauto)

/-- If a finite family $(A_i)_{i \in \iota}$ is a partition of $X$ modulo meager sets, then the sum
$\sum_i \mathbf{1}_{A_i}$ of its real characteristic functions agrees modulo meager sets with the
constant function $1$. -/
theorem IsModMeagrePartition.sum_indicator_one_residualEq {ι : Type*} [Fintype ι] {A : ι → Set X}
    (hA : IsModMeagrePartition A) :
    (fun z ↦ ∑ i, (A i).indicator (1 : X → ℝ) z) =ᵇ 1 := by
  classical
  rcases isModMeagrePartition_iff.mp hA with ⟨hcov, hdisj⟩
  have hno_pair : ∀ᶠ z in residual X, ∀ i j : ι, i ≠ j → ¬ (z ∈ A i ∧ z ∈ A j) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ (hne hij).elim
    · filter_upwards [hdisj hij] with z hz _
      exact hz
  filter_upwards [hcov, hno_pair] with z hz_cov hz_disj
  rcases Set.mem_iUnion.mp hz_cov with ⟨i₀, hi₀⟩
  rw [Pi.one_apply, Finset.sum_eq_single i₀]
  · simp [hi₀]
  · intro j _ hj
    have hnot : z ∉ A j := fun hzj ↦ hz_disj i₀ j hj.symm ⟨hi₀, hzj⟩
    simp [hnot]
  · intro hnotMem
    exact (hnotMem (Finset.mem_univ i₀)).elim

end ModMeagrePartition

section FiniteSumsAndTail

/-- The set $\mathrm{FS}(\alpha_1,\dots,\alpha_k) = \{\sum_{i \in I} \alpha_i : I \subseteq
\{1,\dots,k\}\}$ of all subset sums of a tuple $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$. -/
def finiteSums {k : ℕ} (α : Fin k → ℝ) : Set ℝ :=
  Set.range (fun I : Finset (Fin k) ↦ ∑ i ∈ I, α i)

/-- Explicit equational unfolding of `finiteSums`. -/
lemma finiteSums_def {k : ℕ} (α : Fin k → ℝ) :
    finiteSums α = Set.range (fun I : Finset (Fin k) ↦ ∑ i ∈ I, α i) := by
  rfl

@[simp, grind =]
lemma mem_finiteSums_iff {k : ℕ} {α : Fin k → ℝ} {r : ℝ} :
    r ∈ finiteSums α ↔ ∃ I : Finset (Fin k), ∑ i ∈ I, α i = r := by
  rfl

/-- A real weight tuple $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$ has *distinct finite sums* if the
subset-sum map $I \mapsto \sum_{i \in I} \alpha_i$ is injective on `Finset (Fin k)`. -/
def HasDistinctFiniteSums {k : ℕ} (α : Fin k → ℝ) : Prop :=
  Function.Injective (fun I : Finset (Fin k) ↦ ∑ i ∈ I, α i)

/-- Explicit equational unfolding of `HasDistinctFiniteSums`. -/
lemma hasDistinctFiniteSums_def {k : ℕ} (α : Fin k → ℝ) :
    HasDistinctFiniteSums α = Function.Injective (fun I : Finset (Fin k) ↦ ∑ i ∈ I, α i) := by
  rfl

@[simp, grind =]
lemma hasDistinctFiniteSums_iff {k : ℕ} {α : Fin k → ℝ} :
    HasDistinctFiniteSums α ↔ Function.Injective (fun I : Finset (Fin k) ↦ ∑ i ∈ I, α i) := by
  rfl

/-- All finite sums of $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$ are distinct if and only if
`finiteSums α` has maximal cardinality $2^k$. -/
theorem hasDistinctFiniteSums_iff_ncard_finiteSums {k : ℕ} {α : Fin k → ℝ} :
    HasDistinctFiniteSums α ↔ (finiteSums α).ncard = 2 ^ k := by
  classical
  let f : Finset (Fin k) → ℝ := fun I ↦ ∑ i ∈ I, α i
  have hrange : finiteSums α = ↑(Finset.univ.image f) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, finiteSums_def]
  rw [hasDistinctFiniteSums_iff, hrange, Set.ncard_coe_finset]
  have hcard_univ : (Finset.univ : Finset (Finset (Fin k))).card = 2 ^ k := by
    simp [Fintype.card_finset, Fintype.card_fin]
  rw [← hcard_univ, Finset.card_image_iff, Finset.coe_univ, Set.injOn_univ]

/-- Every weight $\alpha_i$ in a tuple with distinct finite sums is nonzero. -/
theorem HasDistinctFiniteSums.ne_zero {k : ℕ} {α : Fin k → ℝ}
    (hα : HasDistinctFiniteSums α) (i : Fin k) :
    α i ≠ 0 := by
  intro hzero
  have heq : ∑ j ∈ ({i} : Finset (Fin k)), α j = ∑ j ∈ (∅ : Finset (Fin k)), α j := by
    simp [hzero]
  exact Finset.singleton_ne_empty i (hα heq)

/-- Restricting a weight tuple with distinct finite sums along an injective index embedding
preserves `HasDistinctFiniteSums`. -/
theorem HasDistinctFiniteSums.comp_emb {k m : ℕ} {α : Fin k → ℝ}
    (hα : HasDistinctFiniteSums α) (e : Fin m ↪ Fin k) :
    HasDistinctFiniteSums (α ∘ e) := by
  intro I J hIJ
  have hmap : ∑ i ∈ I.map e, α i = ∑ i ∈ J.map e, α i := by
    simpa only [Finset.sum_map, Function.comp_apply] using hIJ
  exact Finset.map_inj.mp (hα hmap)

/-- When $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$ has distinct finite sums, a shift tuple
$x \in X^k$ belongs to `meagreLinearRelSet α A` if and only if each coordinate $x_i$ belongs to the
single-set stabilizer `meagreStabilizer (A i)`. -/
theorem HasDistinctFiniteSums.mem_meagreLinearRelSet_iff
    {X : Type*} [TopologicalSpace X] [AddGroup X] {k : ℕ} {α : Fin k → ℝ}
    (hα : HasDistinctFiniteSums α) {A : Fin k → Set X} {x : Fin k → X} :
    x ∈ meagreLinearRelSet α A ↔ ∀ i, x i ∈ meagreStabilizer (A i) := by
  classical
  rw [mem_meagreLinearRelSet_iff_sum_eq]
  simp only [mem_meagreStabilizer_iff, Filter.eventuallyEqSet_iff,
     ← eventually_all]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ z ∈ A i + {x i}
  let J : Finset (Fin k) := Finset.univ.filter fun i ↦ z ∈ A i
  have hsumL : ∑ i, α i * (A i + {x i}).indicator (1 : X → ℝ) z = ∑ i ∈ I, α i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hz : z ∈ A i + {x i}
    · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
      simp only [hz, ↓reduceIte]
    · rw [Set.indicator_of_notMem hz, mul_zero]
      simp only [hz, ↓reduceIte]
  have hsumR : ∑ i, α i * (A i).indicator (1 : X → ℝ) z = ∑ i ∈ J, α i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hz : z ∈ A i <;> simp [hz]
  dsimp only
  rw [hsumL, hsumR]
  refine ⟨fun hsum i ↦ ?_, fun hiff ↦ ?_⟩
  · have hIJ : I = J := hα hsum
    simpa [I, J, Finset.ext_iff] using congrArg (i ∈ ·) hIJ
  · congr 1
    ext i
    simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff i

/-- When $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$ has distinct finite sums, the relation set
`meagreLinearRelSet α A` decomposes as the Cartesian product $\prod_i \mathcal{D}(A_i)$. -/
theorem HasDistinctFiniteSums.meagreLinearRelSet_eq_pi
    {X : Type*} [TopologicalSpace X] [AddGroup X] {k : ℕ} {α : Fin k → ℝ}
    (hα : HasDistinctFiniteSums α) (A : Fin k → Set X) :
    meagreLinearRelSet α A = Set.pi Set.univ fun i ↦ meagreStabilizer (A i) := by
  ext x
  simp [hα.mem_meagreLinearRelSet_iff]

/-- Tail projection dropping the $0$-th entry of a tuple $f : \mathrm{Fin}\,k \to \alpha$, sending
$j \in \mathrm{Fin}\,(k - 1)$ to $f(j + 1)$. -/
def tailFamily {α : Type*} {k : ℕ} (f : Fin k → α) : Fin (k - 1) → α :=
  fun j ↦ f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩

/-- Explicit equational unfolding of `tailFamily`. -/
lemma tailFamily_def {α : Type*} {k : ℕ} (f : Fin k → α) :
    tailFamily f = fun j ↦ f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
  rfl

@[simp, grind =]
lemma tailFamily_apply {α : Type*} {k : ℕ} (f : Fin k → α) (j : Fin (k - 1)) :
    tailFamily f j = f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
  rfl

/-- Zero-prepending embedding $\{0\} \times X^{k-1} \to X^k$, placing $0$ at index $0$ and
$y(i - 1)$ at indices $i \ge 1$. -/
def prependZero {X : Type*} [Zero X] (k : ℕ) (y : Fin (k - 1) → X) : Fin k → X :=
  fun i ↦ if hi : i.1 = 0 then 0
    else y ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hi) i.2⟩

/-- Explicit equational unfolding of `prependZero`. -/
lemma prependZero_def {X : Type*} [Zero X] (k : ℕ) (y : Fin (k - 1) → X) :
    prependZero k y = fun i ↦ if hi : i.1 = 0 then 0
      else y ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hi) i.2⟩ := by
  rfl

@[simp, grind =]
lemma prependZero_apply {X : Type*} [Zero X] (k : ℕ) (y : Fin (k - 1) → X) (i : Fin k) :
    prependZero k y i = if hi : i.1 = 0 then 0
      else y ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hi) i.2⟩ := by
  rfl

/-- Prepending $0$ to the zero tuple produces the zero tuple in $X^k$. -/
theorem prependZero_zero {X : Type*} [Zero X] (k : ℕ) :
    prependZero k (0 : Fin (k - 1) → X) = 0 := by
  ext i
  by_cases hi : i.1 = 0 <;> simp [hi]

/-- Taking `tailFamily` of `prependZero k y` recovers $y$. -/
@[simp]
theorem tailFamily_prependZero {X : Type*} [Zero X] (k : ℕ) (y : Fin (k - 1) → X) :
    tailFamily (prependZero k y) = y := by
  ext j
  simp

/-- `prependZero k` is injective for every $k : \mathbb{N}$. -/
theorem prependZero_injective {X : Type*} [Zero X] (k : ℕ) :
    Function.Injective (prependZero k : (Fin (k - 1) → X) → Fin k → X) :=
  Function.LeftInverse.injective (tailFamily_prependZero k)

/-- For $k \ge 1$ in an additive commutative group $X$, a tuple $x \in X^k$ belongs to
$\Delta_k + (\{0\} \times S)$ if and only if $(x_2 - x_1, \dots, x_k - x_1) \in S$. -/
theorem mem_principalDiag_add_image_prependZero_iff {X : Type*} [AddCommGroup X] {k : ℕ}
    (hk : 1 ≤ k) {S : Set (Fin (k - 1) → X)} {x : Fin k → X} :
    x ∈ principalDiag X k + prependZero k '' S ↔
      (fun j ↦ tailFamily x j - x ⟨0, hk⟩) ∈ S := by
  rw [Set.mem_add]
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨d, hd, w, ⟨y, hyS, rfl⟩, rfl⟩
    rcases mem_principalDiag_iff.mp hd with ⟨c, rfl⟩
    have hdiff : (fun j ↦ tailFamily ((fun _ : Fin k ↦ c) + prependZero k y) j -
        ((fun _ : Fin k ↦ c) + prependZero k y) ⟨0, hk⟩) = y := by
      ext j
      simp
    rwa [hdiff]
  · refine ⟨fun _ ↦ x ⟨0, hk⟩, const_mem_principalDiag _,
      prependZero k (fun j ↦ tailFamily x j - x ⟨0, hk⟩),
      ⟨_, hmem, rfl⟩, ?_⟩
    ext i
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
      subst hi0
      simp
    · simp only [Pi.add_apply, prependZero_apply, hi, ↓reduceDIte, tailFamily_apply]
      have hidx : (⟨i.1 - 1 + 1,
          Nat.add_lt_of_lt_sub (Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hi) i.2)⟩ :
          Fin k) = i := by
        ext
        dsimp only
        omega
      rw [hidx, add_sub_cancel]

end FiniteSumsAndTail

/-! ### 7. Closed additive subgroups of $\mathbb{R}$ -/

/-- Every closed additive subgroup $Y \le \mathbb{R}$ is either cyclic of the form
$r\mathbb{Z} = \mathrm{zmultiples}\,r$ for some $r \in \mathbb{R}$ or equal to $\top$. -/
theorem exists_eq_zmultiples_or_eq_top_of_isClosed {Y : AddSubgroup ℝ}
    (hY : IsClosed (Y : Set ℝ)) :
    (∃ r : ℝ, Y = AddSubgroup.zmultiples r) ∨ Y = ⊤ := by
  rcases AddSubgroup.isClosed_iff_eq_bot_or_zmultiples_or_eq_top.mp hY with
    rfl | ⟨r, -, rfl⟩ | rfl
  · exact Or.inl ⟨0, AddSubgroup.zmultiples_zero_eq_bot.symm⟩
  · exact Or.inl ⟨r, rfl⟩
  · exact Or.inr rfl

/-- Carrier-set form of the closed-subgroup dichotomy on $\mathbb{R}$: for any closed additive
subgroup $Y \le \mathbb{R}$, either $(Y : \mathrm{Set}\,\mathbb{R}) = \{z \cdot r : z \in
\mathbb{Z}\}$ for some $r \in \mathbb{R}$ or $(Y : \mathrm{Set}\,\mathbb{R}) = \mathbb{R}$. -/
theorem exists_coe_eq_range_zsmul_or_eq_univ_of_isClosed {Y : AddSubgroup ℝ}
    (hY : IsClosed (Y : Set ℝ)) :
    (∃ r : ℝ, (Y : Set ℝ) = Set.range (fun z : ℤ ↦ z • r)) ∨ (Y : Set ℝ) = Set.univ := by
  rcases exists_eq_zmultiples_or_eq_top_of_isClosed hY with ⟨r, rfl⟩ | rfl
  · refine Or.inl ⟨r, ?_⟩
    ext x
    simp [AddSubgroup.mem_zmultiples_iff]
  · exact Or.inr AddSubgroup.coe_top

end Papers.arxiv_2607_23113

end
