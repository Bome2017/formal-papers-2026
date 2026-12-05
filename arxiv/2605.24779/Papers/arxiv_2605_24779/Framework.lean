module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Iyer, "Complement Submodular
   Information Measures for Balanced and Robust Data Selection", arXiv:2605.24779 (v1),
   https://arxiv.org/abs/2605.24779. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Complement Submodular Information (CSI) Framework

Core definitions and structural properties of Complement Submodular Information (CSI) measures
from Sections 2, 3.1, 3.2, and Appendix A.1 of Rishabh Iyer,
*Complement Submodular Information Measures for Balanced and Robust Data Selection*
(`arXiv:2605.24779v1`):

1. **Submodular Mutual Information and Conditional Submodular Gain (Section 2)**:
   $I_f(A; Q) = f(A) + f(Q) - f(A \cup Q)$ and $H_f(A \mid P) = f(A \cup P) - f(P)$.
2. **Complement Submodular Information (Section 3.1)**:
   $g(A) = I_f(A; V \setminus A) = f(A) + f(V \setminus A) - f(V)$.
3. **Symmetry (Section 3.2 Proposition 1 & Appendix A.1)**:
   $g(A) = g(V \setminus A)$.
4. **Submodularity and Symmetric Submodularity (Section 3.2 Proposition 2)**:
   `TauCeti.IsSubmodular (csi f)` and `TauCeti.IsSymmSubmodular (csi f)` whenever `f` is
   submodular.
5. **Marginal Gain Decomposition (Section 3.2, Section 5.1 & Appendix A.2--A.3)**:
   $g(e \mid A) = f(e \mid A) - f(e \mid V \setminus (A \cup \{e\}))$ for $e \notin A$.

## Main declarations

* `Papers.arxiv_2605_24779.submodularMutualInfo`: $I_f(A; Q)$.
* `Papers.arxiv_2605_24779.condSubmodularGain`: $H_f(A \mid P)$.
* `Papers.arxiv_2605_24779.csi`: $I_f(A; V \setminus A)$.
* `Papers.arxiv_2605_24779.csi_compl`, `Papers.arxiv_2605_24779.prop1_csi_symmetric`:
  complement symmetry of CSI.
* `Papers.arxiv_2605_24779.csi_isSubmodular`, `Papers.arxiv_2605_24779.prop2_csi_submodular`,
  `Papers.arxiv_2605_24779.csi_isSymmSubmodular`: submodularity and symmetric submodularity
  of CSI.
* `Papers.arxiv_2605_24779.csi_marginalReturn`: exact marginal return decomposition for CSI.
-/

public section

namespace Papers.arxiv_2605_24779

/-! ### Submodular mutual information and conditional submodular gain (Section 2) -/

section MutualInfo

variable {E : Type*} [DecidableEq E]

/-- Submodular mutual information $I_f(A; Q) = f(A) + f(Q) - f(A \cup Q)$ induced by a set
function `f : Finset E → ℝ` (Section 2). -/
@[expose] def submodularMutualInfo (f : Finset E → ℝ) (A Q : Finset E) : ℝ :=
  f A + f Q - f (A ∪ Q)

theorem submodularMutualInfo_def (f : Finset E → ℝ) (A Q : Finset E) :
    submodularMutualInfo f A Q = f A + f Q - f (A ∪ Q) := rfl

/-- Conditional submodular gain $H_f(A \mid P) = f(A \cup P) - f(P)$ induced by a set function
`f : Finset E → ℝ` (Section 2). -/
@[expose] def condSubmodularGain (f : Finset E → ℝ) (A P : Finset E) : ℝ :=
  f (A ∪ P) - f P

theorem condSubmodularGain_def (f : Finset E → ℝ) (A P : Finset E) :
    condSubmodularGain f A P = f (A ∪ P) - f P := rfl

theorem condSubmodularGain_eq_contractSetFn (f : Finset E → ℝ) (A P : Finset E) :
    condSubmodularGain f A P = contractSetFn f P A := rfl

theorem submodularMutualInfo_eq_sub_condSubmodularGain (f : Finset E → ℝ) (A Q : Finset E) :
    submodularMutualInfo f A Q = f A - condSubmodularGain f A Q := by
  rw [submodularMutualInfo_def, condSubmodularGain_def]
  abel

end MutualInfo

/-! ### Complement submodular information and structural properties (Section 3) -/

section CSI

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Complement Submodular Information (CSI) objective
$$g(A) = I_f(A; V \setminus A) = f(A) + f(V \setminus A) - f(V)$$
on a finite ground set $V = \text{Finset.univ}$ (Section 3.1). -/
@[expose] def csi (f : Finset E → ℝ) (A : Finset E) : ℝ :=
  submodularMutualInfo f A (Finset.univ \ A)

theorem csi_def (f : Finset E → ℝ) (A : Finset E) :
    csi f A = submodularMutualInfo f A (Finset.univ \ A) := rfl

theorem csi_eq_sub_univ (f : Finset E → ℝ) (A : Finset E) :
    csi f A = f A + f (Finset.univ \ A) - f Finset.univ := by
  rw [csi_def, submodularMutualInfo_def, Finset.union_sdiff_of_subset (Finset.subset_univ A)]

theorem csi_eq_compl (f : Finset E → ℝ) (A : Finset E) :
    csi f A = f A + f Aᶜ - f Finset.univ := by
  rw [csi_eq_sub_univ, Finset.compl_eq_univ_sdiff]

/-- Complement symmetry $I_f(V \setminus A; V \setminus (V \setminus A)) = I_f(A; V \setminus A)$
holds identically for every set function `f : Finset E → ℝ`. -/
theorem csi_compl (f : Finset E → ℝ) (A : Finset E) :
    csi f (Finset.univ \ A) = csi f A := by
  rw [csi_eq_sub_univ, csi_eq_sub_univ, Finset.sdiff_sdiff_eq_self (Finset.subset_univ A),
    add_comm (f (Finset.univ \ A)) (f A)]

theorem csi_compl' (f : Finset E → ℝ) (A : Finset E) :
    csi f Aᶜ = csi f A := by
  rw [Finset.compl_eq_univ_sdiff, csi_compl]

/-- **Proposition 1 (Section 3.2 & Appendix A.1)**: for any normalized submodular function `f`,
the CSI objective $g(A) = I_f(A; V \setminus A)$ is symmetric: $g(A) = g(V \setminus A)$. -/
theorem prop1_csi_symmetric {f : Finset E → ℝ} (_hf0 : f ∅ = 0) (_hf : TauCeti.IsSubmodular f)
    (A : Finset E) :
    csi f A = csi f (Finset.univ \ A) :=
  (csi_compl f A).symm

@[simp]
theorem csi_empty {f : Finset E → ℝ} (hf0 : f ∅ = 0) :
    csi f ∅ = 0 := by
  rw [csi_eq_sub_univ, hf0, Finset.sdiff_empty]
  ring

@[simp]
theorem csi_univ {f : Finset E → ℝ} (hf0 : f ∅ = 0) :
    csi f Finset.univ = 0 := by
  rw [csi_eq_sub_univ, Finset.sdiff_self, hf0]
  ring

/-- Nonnegativity of `csi f A` whenever `f` is normalized (`f ∅ = 0`) and submodular. -/
theorem csi_nonneg {f : Finset E → ℝ} (hf0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f)
    (A : Finset E) :
    0 ≤ csi f A := by
  have hsub := hf.apply A (Finset.univ \ A)
  have hunion : A ⊔ (Finset.univ \ A) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hinter : A ⊓ (Finset.univ \ A) = ∅ := Finset.inter_sdiff_self A Finset.univ
  rw [hunion, hinter, hf0, add_zero] at hsub
  rw [csi_eq_sub_univ]
  linarith

/-- Submodularity of `csi f` for any submodular set function `f : Finset E → ℝ`. -/
theorem csi_isSubmodular {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) :
    TauCeti.IsSubmodular (csi f) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have h1 := hf.apply A B
  have h2 := hf.apply (Finset.univ \ A) (Finset.univ \ B)
  have hunion_compl : (Finset.univ \ A) ⊔ (Finset.univ \ B) = Finset.univ \ (A ⊓ B) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
    tauto
  have hinter_compl : (Finset.univ \ A) ⊓ (Finset.univ \ B) = Finset.univ \ (A ⊔ B) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  rw [hunion_compl, hinter_compl] at h2
  rw [csi_eq_sub_univ, csi_eq_sub_univ, csi_eq_sub_univ, csi_eq_sub_univ]
  linarith

/-- **Proposition 2 (Section 3.2)**: if `f` is normalized and submodular, then the CSI objective
$g(A) = I_f(A; V \setminus A)$ is submodular. -/
theorem prop2_csi_submodular {f : Finset E → ℝ} (_hf0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    TauCeti.IsSubmodular (csi f) :=
  csi_isSubmodular hf

/-- Any submodular set function `f : Finset E → ℝ` induces a symmetric submodular CSI objective
`TauCeti.IsSymmSubmodular (csi f)`. -/
theorem csi_isSymmSubmodular {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) :
    TauCeti.IsSymmSubmodular (csi f) where
  submodular := csi_isSubmodular hf
  symm := csi_compl' f

/-- **Marginal Gain Formula (Section 3.2, Section 5.1 & Appendix A.2--A.3)**: for any $e \notin A$,
$$g(e \mid A) = f(e \mid A) - f(e \mid V \setminus (A \cup \{e\})).$$ -/
theorem csi_marginalReturn (f : Finset E → ℝ) {A : Finset E} {e : E} (he : e ∉ A) :
    marginalReturn (csi f) e A =
      marginalReturn f e A - marginalReturn f e (Finset.univ \ insert e A) := by
  have hins : insert e (Finset.univ \ insert e A) = Finset.univ \ A := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro (rfl | ⟨hne, hxA⟩)
      · exact he
      · exact hxA
    · intro hxA
      by_cases hxe : x = e
      · exact Or.inl hxe
      · exact Or.inr ⟨hxe, hxA⟩
  rw [marginalReturn_def, csi_eq_sub_univ, csi_eq_sub_univ,
    marginalReturn_def, marginalReturn_def, hins]
  ring

end CSI

end Papers.arxiv_2605_24779
