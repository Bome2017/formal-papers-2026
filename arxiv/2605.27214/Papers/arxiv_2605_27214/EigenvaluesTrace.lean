module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Caballero and Diego Villamizar, "On the cycle structure of the symmetric tensor power
of permutations", arXiv:2605.27214, https://arxiv.org/abs/2605.27214. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2605_27214.SymTensorPower

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.LinearAlgebra.Charpoly.Permutation
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Complete Homogeneous Symmetric Polynomials, Matrix Symmetric Power Trace, and Cycle Eigenvalues

Algebraic and spectral foundations from Sections 1–3 of Sebastian Caballero and Diego Villamizar,
*"On the cycle structure of the symmetric tensor power of permutations"* (`arXiv:2605.27214`):
Section 1 examples (`multiplicityVec_c32_examples`, `orbitFinset_fin3_pair_example`,
`cycleCount_fin9_example`), complete homogeneous symmetric polynomials $h_k$ and their
variable-deletion recursion, the trace identity $\mathrm{tr}(A^{\odot k}) = h_k(\lambda_1, \dots,
\lambda_n)$, eigenvalues and cycle eigenvectors of permutation matrices, roots-of-unity $h_k$
evaluations, and the $\mathfrak{S}_{10}$ eigenvalue-multiplicity benchmark.

## Main declarations

- `Papers.arxiv_2605_27214.multiplicityVec_c32_examples`,
  `Papers.arxiv_2605_27214.orbitFinset_fin3_pair_example`,
  `Papers.arxiv_2605_27214.cycleCount_fin9_example`
- `Papers.arxiv_2605_27214.eval_hsymm_eq_sum_piAntidiag`,
  `Papers.arxiv_2605_27214.eval_hsymm_fin_eq_sum_sym`,
  `Papers.arxiv_2605_27214.eval_hsymm_comp_perm`,
  `Papers.arxiv_2605_27214.eval_hsymm_succ_eq_succAbove_add_mul`,
  `Papers.arxiv_2605_27214.eval_hsymm_eq_succAbove_add_mul`
- `Papers.arxiv_2605_27214.trace_matrixSymTensorPower_eq_hsymm_roots_charpoly`,
  `Papers.arxiv_2605_27214.trace_matrixSymTensorPower_eq_eval_hsymm`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_eq_hsymm_roots_charpoly`
- `Papers.arxiv_2605_27214.cycleRootOfUnity`, `Papers.arxiv_2605_27214.cycleRootOfUnity_def`,
  `Papers.arxiv_2605_27214.cycleRootOfUnity_zero`,
  `Papers.arxiv_2605_27214.cycleRootOfUnity_eq_pow`,
  `Papers.arxiv_2605_27214.cycleRootOfUnity_ne_zero`,
  `Papers.arxiv_2605_27214.cycleRootOfUnity_pow_self`,
  `Papers.arxiv_2605_27214.cycleRootOfUnity_eq_one_iff`,
  `Papers.arxiv_2605_27214.cycleRootOfUnity_injOn`,
  `Papers.arxiv_2605_27214.cycleEigenvector`, `Papers.arxiv_2605_27214.cycleEigenvector_def`,
  `Papers.arxiv_2605_27214.cycleEigenvector_ne_zero`,
  `Papers.arxiv_2605_27214.permMatrix_mulVec_cycleEigenvector`,
  `Papers.arxiv_2605_27214.charpoly_permMatrix_eq_prod_fullCycleType`,
  `Papers.arxiv_2605_27214.charpoly_permMatrix_finRotate`,
  `Papers.arxiv_2605_27214.roots_charpoly_permMatrix_complex`,
  `Papers.arxiv_2605_27214.count_roots_charpoly_permMatrix_complex`,
  `Papers.arxiv_2605_27214.count_one_roots_charpoly_permMatrix`,
  `Papers.arxiv_2605_27214.count_neg_one_roots_charpoly_permMatrix`,
  `Papers.arxiv_2605_27214.hsymm_map_range_cycleRootOfUnity`,
  `Papers.arxiv_2605_27214.example_roots_charpoly_permMatrix_fin10`

## Source correspondence

- §1 (`main.tex`, lines 94, 96, 97–98): `multiplicityVec_c32_examples`,
  `orbitFinset_fin3_pair_example`, `cycleCount_fin9_example`.
- §2 Def. `\label{def:HomPolynomial}`, Eq. `\label{eq:defHomSymPol}`, and Lemma
  `\label{lemma:homoSymProp}` (`main.tex`, lines 196–220): `eval_hsymm_eq_sum_piAntidiag`,
  `eval_hsymm_fin_eq_sum_sym`, `eval_hsymm_comp_perm`, `eval_hsymm_succ_eq_succAbove_add_mul`,
  `eval_hsymm_eq_succAbove_add_mul`.
- §2 Prop. `\label{prop:trace}` (`main.tex`, lines 222–225):
  `trace_matrixSymTensorPower_eq_hsymm_roots_charpoly`, `trace_matrixSymTensorPower_eq_eval_hsymm`,
  `fixCount_permSymTensorPower_eq_hsymm_roots_charpoly`.
- §2 Lemma `\label{lemma:eigenvalues}`, $\mathfrak{S}_{10}$ example (`main.tex`, lines 229–249), and
  §3 Thm. `\label{theorem_recursion_fix}` base-case identity (`main.tex`, lines 320–324):
  `cycleRootOfUnity`, `cycleEigenvector`, `permMatrix_mulVec_cycleEigenvector`,
  `charpoly_permMatrix_eq_prod_fullCycleType`, `roots_charpoly_permMatrix_complex`,
  `count_roots_charpoly_permMatrix_complex`, `count_one_roots_charpoly_permMatrix`,
  `count_neg_one_roots_charpoly_permMatrix`, `hsymm_map_range_cycleRootOfUnity`,
  `example_roots_charpoly_permMatrix_fin10`.

## Formalization Notes

- Lemma `\label{lemma:eigenvalues}` (`main.tex`, lines 231, 235) writes $0 \le k < \ell - 1$ rather
  than $0 \le k < \ell$, whereas line 243 and the $\mathfrak{S}_{10}$ example (line 248) use all
  $\ell$ values $k \in \{0, \dots, \ell - 1\}$; the Lean statements use $0 \le k < \ell$.
- In the $\mathfrak{S}_{10}$ example (`main.tex`, line 248), the intermediate $4$-cycle formula
  omits $i$ in $e^{2\pi k / 4}$, while the simplified list immediately following gives
  $e^{\pi i / 2}$ and $e^{3\pi i / 2}$; `example_roots_charpoly_permMatrix_fin10` uses
  $e^{2\pi i k / 4}$.
-/

public section

namespace Multiset

/-- Compatibility alias for `PaperLib.Multiset.hsymm`. -/
noncomputable abbrev hsymm {R : Type*} [CommSemiring R] (s : Multiset R) (n : ℕ) : R :=
  PaperLib.Multiset.hsymm s n

end Multiset

namespace Papers.arxiv_2605_27214

open Polynomial
open scoped Matrix

section IntroExamples

private theorem multiplicityVec_fin3_eq (f : Fin 2 → Fin 3) (v : Fin 3 → ℕ)
    (h : ∀ a : Fin 3, (Finset.univ.filter fun i : Fin 2 ↦ f i = a).card = v a) :
    multiplicityVec (Sym.ofFn f) = v := funext fun a ↦ (multiplicityVec_ofFn f a).trans (h a)

/-- Multiplicity vectors $\mathbf{m}(\mathbf{i})$ on all six elements of $\mathcal{C}_{3,2}$. -/
theorem multiplicityVec_c32_examples :
    multiplicityVec (Sym.ofFn (![0, 0] : Fin 2 → Fin 3)) = ![2, 0, 0] ∧
    multiplicityVec (Sym.ofFn (![1, 1] : Fin 2 → Fin 3)) = ![0, 2, 0] ∧
    multiplicityVec (Sym.ofFn (![2, 2] : Fin 2 → Fin 3)) = ![0, 0, 2] ∧
    multiplicityVec (Sym.ofFn (![0, 1] : Fin 2 → Fin 3)) = ![1, 1, 0] ∧
    multiplicityVec (Sym.ofFn (![0, 2] : Fin 2 → Fin 3)) = ![1, 0, 1] ∧
    multiplicityVec (Sym.ofFn (![1, 2] : Fin 2 → Fin 3)) = ![0, 1, 1] :=
  ⟨multiplicityVec_fin3_eq _ _ (by decide), multiplicityVec_fin3_eq _ _ (by decide),
    multiplicityVec_fin3_eq _ _ (by decide), multiplicityVec_fin3_eq _ _ (by decide),
    multiplicityVec_fin3_eq _ _ (by decide), multiplicityVec_fin3_eq _ _ (by decide)⟩

/-- The permutation orbit $\mathrm{Orb}(01)$ in $(\mathrm{Fin}\,3)^2$ equals $\{01, 10\}$. -/
theorem orbitFinset_fin3_pair_example :
    orbitFinset (Sym.ofFn ![0, 1] : Sym (Fin 3) 2) = {![0, 1], ![1, 0]} := by
  symm; refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
  · rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact mem_orbitFinset.mpr rfl
    · rw [Finset.mem_singleton.mp hp', mem_orbitFinset,
        ← Sym.ofFn_comp_perm (Equiv.swap 0 1) ![1, 0]]; congr 1; ext i; fin_cases i <;> rfl
  · rw [Finset.card_pair (fun h ↦ by simpa using congrFun h 0), card_orbitFinset_eq_multinomial,
      multiplicityVec_c32_examples.2.2.2.1]; decide

/-- For $\sigma = 4\,6\,3\,5\,1\,2\,9\,8\,7 \in \mathfrak{S}_9$ ($0$-indexed on `Fin 9` as
`![3, 5, 2, 4, 0, 1, 8, 7, 6]`), $\sigma = (0\,3\,4)(1\,5)(6\,8)$ has cycle-type vector
$(C_1(\sigma), \dots, C_9(\sigma)) = (2, 2, 1, 0, 0, 0, 0, 0, 0)$. -/
theorem cycleCount_fin9_example :
    let σ : Equiv.Perm (Fin 9) :=
      List.formPerm ([0, 3, 4] : List (Fin 9)) * Equiv.swap 1 5 * Equiv.swap 6 8
    ⇑σ = ![3, 5, 2, 4, 0, 1, 8, 7, 6] ∧
      (fun i : Fin 9 ↦ cycleCount σ (i.val + 1)) = ![2, 2, 1, 0, 0, 0, 0, 0, 0] := by
  intro σ
  set c₁ : Equiv.Perm (Fin 9) := List.formPerm ([0, 3, 4] : List (Fin 9))
  set c₂₃ : Equiv.Perm (Fin 9) := Equiv.swap 1 5 * Equiv.swap 6 8
  have hval : ⇑σ = ![3, 5, 2, 4, 0, 1, 8, 7, 6] := by ext i; fin_cases i <;> decide
  have hc₁ : c₁.cycleType = {3} := by
    rw [(List.isCycle_formPerm (l := ([0, 3, 4] : List (Fin 9))) (by decide)
      (by decide)).cycleType]; decide
  have hc₂₃ : c₂₃.cycleType = {2, 2} := Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  have hd : Equiv.Perm.Disjoint c₁ c₂₃ := fun x ↦ by fin_cases x <;> decide
  have hct : σ.cycleType = {3, 2, 2} := by
    change (c₁ * Equiv.swap 1 5 * Equiv.swap 6 8).cycleType = {3, 2, 2}
    rw [mul_assoc, hd.cycleType_mul, hc₁, hc₂₃]; rfl
  refine ⟨hval, ?_⟩; ext i; fin_cases i
  · exact (cycleCount_one_eq_fixCount σ).trans (by rw [fixCount_def, hval]; decide)
  all_goals rw [cycleCount_of_ne_one σ (by decide), hct]; decide

end IntroExamples

section CompleteHomogeneousSymmetric

/-- Evaluation of `MvPolynomial.hsymm ι R k` at $x : \iota \to R$ as a sum over `piAntidiag`. -/
theorem eval_hsymm_eq_sum_piAntidiag {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (k : ℕ) : MvPolynomial.eval x (MvPolynomial.hsymm ι R k) =
      ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset ι) k, ∏ i : ι, x i ^ a i := by
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [map_prod]

/-- Evaluation of `MvPolynomial.hsymm (Fin n) R k` as a sum over `Sym (Fin n) k`. -/
theorem eval_hsymm_fin_eq_sum_sym {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.hsymm (Fin n) R k) =
      ∑ s : Sym (Fin n) k, ∏ j : Fin k, x ((monotoneTupleEquiv n k s).val j) := by
  rw [TauCeti.eval_hsymm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  conv_lhs => rw [← ofFn_monotoneTupleEquiv n k s]
  rw [Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_comp', List.prod_ofFn]

/-- Permuting variables by $\sigma \in \mathfrak{S}_\iota$ leaves $h_k(x)$ unchanged. -/
theorem eval_hsymm_comp_perm {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (σ : Equiv.Perm ι) (k : ℕ) :
    MvPolynomial.eval (x ∘ ⇑σ) (MvPolynomial.hsymm ι R k) =
      MvPolynomial.eval x (MvPolynomial.hsymm ι R k) := by
  rw [← MvPolynomial.eval_rename, MvPolynomial.rename_hsymm]

/-- Variable-deletion recursion for $h_k$ on `Fin (n + 1)` for $1 \le k$. -/
theorem eval_hsymm_succ_eq_succAbove_add_mul {R : Type*} [CommSemiring R] {n k : ℕ} (hk : 1 ≤ k)
    (x : Fin (n + 1) → R) (ℓ : Fin (n + 1)) :
    MvPolynomial.eval x (MvPolynomial.hsymm (Fin (n + 1)) R k) =
      MvPolynomial.eval (x ∘ ℓ.succAbove) (MvPolynomial.hsymm (Fin n) R k) +
        x ℓ * MvPolynomial.eval x (MvPolynomial.hsymm (Fin (n + 1)) R (k - 1)) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))).val.map x =
      x ℓ ::ₘ (Finset.univ : Finset (Fin n)).val.map (x ∘ ℓ.succAbove) := by
    rw [Fin.univ_succAbove n ℓ, Finset.cons_val, Multiset.map_cons, Finset.map_val,
      Multiset.map_map]; rfl
  rw [PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm,
    PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm,
    PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm, huniv]
  conv_lhs => rw [show k = (k - 1) + 1 by omega]
  simpa only [show (k - 1) + 1 = k by omega] using
    PaperLib.Multiset.hsymm_cons (x ℓ)
      ((Finset.univ : Finset (Fin n)).val.map (x ∘ ℓ.succAbove)) (k - 1)

/-- Variable-deletion recursion for $h_k$ on `Fin n` assuming $1 \le n$ and $1 \le k$. -/
theorem eval_hsymm_eq_succAbove_add_mul {R : Type*} [CommSemiring R] {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (x : Fin n → R) (ℓ : Fin n) :
    MvPolynomial.eval x (MvPolynomial.hsymm (Fin n) R k) =
      MvPolynomial.eval (fun j : Fin (n - 1) ↦
          x (((ℓ.cast (Nat.sub_add_cancel hn).symm).succAbove j).cast (Nat.sub_add_cancel hn)))
        (MvPolynomial.hsymm (Fin (n - 1)) R k) +
        x ℓ * MvPolynomial.eval x (MvPolynomial.hsymm (Fin n) R (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact eval_hsymm_succ_eq_succAbove_add_mul hk x ℓ

end CompleteHomogeneousSymmetric

section TraceSymTensorPower

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem trace_matrixSymPowerMonomial_reindex {β : Type*} {R : Type} [Fintype β]
    [DecidableEq β] [CommSemiring R] (e : α ≃ β) (A : Matrix α α R) (k : ℕ) :
    (matrixSymPowerMonomial (A.reindex e e) k).trace = (matrixSymPowerMonomial A k).trace := by
  rw [Matrix.trace, Matrix.trace, ← (Sym.equivCongr e).sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  obtain ⟨p₀, hp₀⟩ := orbitFinset_nonempty s
  have hp₀' : ⇑e ∘ p₀ ∈ orbitFinset (Sym.equivCongr e s) := by
    rw [mem_orbitFinset, Sym.equivCongr_apply, ← Sym.map_ofFn, mem_orbitFinset.mp hp₀]
  rw [Matrix.diag_apply, Matrix.diag_apply,
    matrixSymPowerMonomial_apply_of_mem_orbitFinset _ k hp₀' _,
    matrixSymPowerMonomial_apply_of_mem_orbitFinset A k hp₀ s]
  refine (Finset.sum_bij (fun q _ ↦ ⇑e ∘ q) ?_ ?_ ?_ ?_).symm
  · intro q hq; rw [mem_orbitFinset] at hq ⊢; rw [Sym.equivCongr_apply, ← Sym.map_ofFn, hq]
  · intro q₁ _ q₂ _ heq; exact funext fun r ↦ e.injective (congrFun heq r)
  · intro q' hq'; refine ⟨⇑e.symm ∘ q', ?_, funext fun r ↦ e.apply_symm_apply (q' r)⟩
    rw [mem_orbitFinset] at hq' ⊢; apply Sym.map_injective e.injective
    rw [Sym.map_ofFn, ← Sym.equivCongr_apply, ← hq']; congr 1; ext r; exact e.apply_symm_apply _
  · intro q _; exact Finset.prod_congr rfl fun r _ ↦ by simp [Matrix.reindex_apply]

private theorem sum_val_ofFn_eq_of_ofFn_eq {d k : ℕ} {p q : Fin k → Fin d}
    (hpq : Sym.ofFn p = Sym.ofFn q) : ∑ r : Fin k, (p r).val = ∑ r : Fin k, (q r).val := by
  have hcoe := congrArg (fun m : Sym (Fin d) k ↦ ((m : Multiset (Fin d)).map Fin.val).sum) hpq
  simpa only [Sym.coe_ofFn, Multiset.map_coe, Multiset.sum_coe, ← List.ofFn_comp', List.sum_ofFn,
    Function.comp_apply] using hcoe

private theorem prod_comp_eq_multiset_prod {d k : ℕ} (f : Fin d → ℂ) (s : Sym (Fin d) k)
    (p₀ : Fin k → Fin d) (hp₀ : Sym.ofFn p₀ = s) :
    (∏ ℓ : Fin k, f (p₀ ℓ)) = ((s : Multiset (Fin d)).map f).prod := by
  rw [← hp₀, Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_comp', List.prod_ofFn]

private theorem trace_matrixSymPowerMonomial_of_isUpperTriangular {d : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.IsUpperTriangular) (k : ℕ) :
    (matrixSymPowerMonomial T k).trace = (Finset.univ.val.map fun i ↦ T i i).hsymm k := by
  dsimp only [Multiset.hsymm]
  rw [PaperLib.Multiset.hsymm_map_univ_eq_sum_sym, Matrix.trace]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  obtain ⟨p₀, hp₀⟩ := orbitFinset_nonempty s
  rw [Matrix.diag_apply, matrixSymPowerMonomial_apply_of_mem_orbitFinset T k hp₀ s,
    Finset.sum_eq_single p₀]
  · exact prod_comp_eq_multiset_prod (fun i ↦ T i i) s p₀ (mem_orbitFinset.mp hp₀)
  · intro q hq hne; by_contra hprod_ne
    have hle : ∀ r : Fin k, (p₀ r).val ≤ (q r).val := fun r ↦ by
      by_contra hlt; push Not at hlt
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ r) (hT hlt))
    have hsum := sum_val_ofFn_eq_of_ofFn_eq ((mem_orbitFinset.mp hp₀).trans
      (mem_orbitFinset.mp hq).symm)
    have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun r _ ↦ hle r).mp hsum
    exact hne (funext fun r ↦ Fin.ext (heq r (Finset.mem_univ r)).symm)
  · intro habs; exact absurd hp₀ habs

/-- The trace of $A^{\odot k}$ equals `Multiset.hsymm` of degree $k$ on `A.charpoly.roots`. -/
theorem trace_matrixSymTensorPower_eq_hsymm_roots_charpoly (A : Matrix α α ℂ) (k : ℕ) :
    (matrixSymTensorPower A k).trace = A.charpoly.roots.hsymm k := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let A' := A.reindex e e
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A'
  have htrace_conj :
      (matrixSymPowerMonomial (star U * A' * U) k).trace = (matrixSymPowerMonomial A' k).trace := by
    rw [matrixSymPowerMonomial_mul, matrixSymPowerMonomial_mul, Matrix.trace_mul_cycle,
      ← matrixSymPowerMonomial_mul, Matrix.mem_unitaryGroup_iff.mp hU, matrixSymPowerMonomial_one,
      Matrix.one_mul]
  rw [trace_matrixSymTensorPower, ← trace_matrixSymPowerMonomial_reindex e A k, ← htrace_conj,
    trace_matrixSymPowerMonomial_of_isUpperTriangular hT, ← Matrix.charpoly_reindex e A,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]

/-- If `lam` enumerates the characteristic roots of $A$ with multiplicity, then
$\mathrm{tr}(A^{\odot k}) = h_k(\lambda)$. -/
theorem trace_matrixSymTensorPower_eq_eval_hsymm (A : Matrix α α ℂ) (lam : α → ℂ)
    (hlam : A.charpoly.roots = Finset.univ.val.map lam) (k : ℕ) :
    (matrixSymTensorPower A k).trace = MvPolynomial.eval lam (MvPolynomial.hsymm α ℂ k) := by
  rw [trace_matrixSymTensorPower_eq_hsymm_roots_charpoly, hlam,
    PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm]

/-- Cast to $\mathbb{C}$, $\mathrm{Fix}(\sigma^{\odot k})$ equals `Multiset.hsymm` of degree $k$ on
the characteristic roots of $A_\sigma$. -/
theorem fixCount_permSymTensorPower_eq_hsymm_roots_charpoly (σ : Equiv.Perm α) (k : ℕ) :
    (fixCount (permSymTensorPower σ k) : ℂ) = (σ.permMatrix ℂ).charpoly.roots.hsymm k := by
  rw [← trace_permMatrix_eq_fixCount (R := ℂ), ← symTensorPower_permMatrix_complex,
    trace_matrixSymTensorPower_eq_hsymm_roots_charpoly]

end TraceSymTensorPower

section CycleRootsAndEigenvalues

/-- Complex $\ell$-th root of unity $\exp(2 \pi i k / \ell)$ associated to exponent $k$. -/
noncomputable def cycleRootOfUnity (ℓ k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (ℓ : ℂ))

/-- Definitional exponential formula for `cycleRootOfUnity`. -/
theorem cycleRootOfUnity_def (ℓ k : ℕ) :
    cycleRootOfUnity ℓ k = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (ℓ : ℂ)) := by rfl

/-- At $k = 0$, `cycleRootOfUnity ℓ 0` equals $1$. -/
@[simp] theorem cycleRootOfUnity_zero (ℓ : ℕ) : cycleRootOfUnity ℓ 0 = 1 := by
  simp [cycleRootOfUnity_def]

/-- `cycleRootOfUnity ℓ k` is the $k$-th power of `cycleRootOfUnity ℓ 1`. -/
theorem cycleRootOfUnity_eq_pow (ℓ k : ℕ) : cycleRootOfUnity ℓ k = cycleRootOfUnity ℓ 1 ^ k := by
  rw [cycleRootOfUnity_def, cycleRootOfUnity_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private theorem cycleRootOfUnity_add (ℓ j k : ℕ) :
    cycleRootOfUnity ℓ (j + k) = cycleRootOfUnity ℓ j * cycleRootOfUnity ℓ k := by
  rw [cycleRootOfUnity_eq_pow ℓ (j + k), cycleRootOfUnity_eq_pow ℓ j,
    cycleRootOfUnity_eq_pow ℓ k, pow_add]

/-- Every `cycleRootOfUnity ℓ k` is nonzero. -/
theorem cycleRootOfUnity_ne_zero (ℓ k : ℕ) : cycleRootOfUnity ℓ k ≠ 0 := Complex.exp_ne_zero _

/-- For $1 \le \ell$, raising `cycleRootOfUnity ℓ k` to the $\ell$-th power gives $1$. -/
theorem cycleRootOfUnity_pow_self {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    cycleRootOfUnity ℓ k ^ ℓ = 1 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cycleRootOfUnity_def, ← Complex.exp_nat_mul, show (ℓ : ℂ) *
    (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (ℓ : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- For $1 \le \ell$, `cycleRootOfUnity ℓ k = 1` if and only if $\ell \mid k$. -/
theorem cycleRootOfUnity_eq_one_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {k : ℕ} :
    cycleRootOfUnity ℓ k = 1 ↔ ℓ ∣ k := Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)

/-- Injectivity of $k \mapsto \exp(2\pi i k / \ell)$ on $\{0, \dots, \ell - 1\}$. -/
theorem cycleRootOfUnity_injOn {ℓ j k : ℕ} (hj : j < ℓ) (hk : k < ℓ)
    (heq : cycleRootOfUnity ℓ j = cycleRootOfUnity ℓ k) : j = k := by
  have hℓ : 1 ≤ ℓ := by omega
  wlog hjk : j ≤ k generalizing j k
  · exact (this hk hj heq.symm (by omega)).symm
  have hmul : cycleRootOfUnity ℓ j * 1 = cycleRootOfUnity ℓ j * cycleRootOfUnity ℓ (k - j) := by
    rw [mul_one, ← cycleRootOfUnity_add, Nat.add_sub_of_le hjk, heq]
  have hdvd := (cycleRootOfUnity_eq_one_iff hℓ).mp
    (mul_left_cancel₀ (cycleRootOfUnity_ne_zero ℓ j) hmul.symm)
  have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega

private theorem nodup_map_range_cycleRootOfUnity (ℓ : ℕ) :
    ((Multiset.range ℓ).map (cycleRootOfUnity ℓ)).Nodup :=
  (Multiset.nodup_range ℓ).map_on fun _ hj _ hk heq ↦
    cycleRootOfUnity_injOn (Multiset.mem_range.mp hj) (Multiset.mem_range.mp hk) heq

/-- Explicit eigenvector $\mathbf{v} = \sum_{j=0}^{\ell-1} \lambda^j \mathbf{e}_{\sigma^j(a)}$ of
$A_\sigma$ associated to the cycle of $a \in \alpha$ of minimal period $\ell$ and frequency $k$. -/
noncomputable def cycleEigenvector {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (a : α)
    (k : ℕ) (x : α) : ℂ :=
  let ℓ := Function.minimalPeriod ⇑σ a
  ∑ j ∈ Finset.range ℓ, if (σ ^ j) a = x then cycleRootOfUnity ℓ k ^ j else 0

/-- Definitional expansion of `cycleEigenvector`. -/
theorem cycleEigenvector_def {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (a : α) (k : ℕ)
    (x : α) : cycleEigenvector σ a k x = ∑ j ∈ Finset.range (Function.minimalPeriod ⇑σ a),
      if (σ ^ j) a = x then cycleRootOfUnity (Function.minimalPeriod ⇑σ a) k ^ j else 0 := by rfl

private theorem minimalPeriod_perm_pos {γ : Type*} [Finite γ] (σ : Equiv.Perm γ) (a : γ) :
    0 < Function.minimalPeriod ⇑σ a := by
  cases nonempty_fintype γ
  have hper : Function.IsPeriodicPt (⇑σ) (orderOf σ) a := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  exact hper.minimalPeriod_pos (orderOf_pos σ)

private theorem pow_minimalPeriod_perm_apply {γ : Type*} (σ : Equiv.Perm γ) (a : γ) :
    (σ ^ Function.minimalPeriod ⇑σ a) a = a := by
  rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod (⇑σ) a

private theorem pow_perm_injOn_minimalPeriod {γ : Type*} (σ : Equiv.Perm γ) (a : γ) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < Function.minimalPeriod ⇑σ a) (hj₂ : j₂ < Function.minimalPeriod ⇑σ a)
    (heq : (σ ^ j₁) a = (σ ^ j₂) a) : j₁ = j₂ := by
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
  · exact (this hj₂ hj₁ heq.symm (by omega)).symm
  by_contra hne
  have hper : Function.IsPeriodicPt (⇑σ) (j₂ - j₁) a := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
    apply (σ ^ j₁).injective; rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, heq]
  have := hper.minimalPeriod_le (by omega : 0 < j₂ - j₁); omega

private theorem cycleEigenvector_pow_apply {γ : Type*} [DecidableEq γ] (σ : Equiv.Perm γ) (a : γ)
    (k : ℕ) {j : ℕ} (hj : j < Function.minimalPeriod ⇑σ a) :
    cycleEigenvector σ a k ((σ ^ j) a) = cycleRootOfUnity (Function.minimalPeriod ⇑σ a) k ^ j := by
  rw [cycleEigenvector_def, Finset.sum_eq_single j]
  · simp
  · intro i hi hij; rw [ite_eq_right_iff]; intro heq
    exact absurd (pow_perm_injOn_minimalPeriod σ a (Finset.mem_range.mp hi) hj heq) hij
  · intro habs; exact absurd (Finset.mem_range.mpr hj) habs

/-- Every `cycleEigenvector σ a k` on a finite carrier is nonzero (evaluating to $1$ at $a$). -/
theorem cycleEigenvector_ne_zero {α : Type*} [Finite α] [DecidableEq α] (σ : Equiv.Perm α) (a : α)
    (k : ℕ) : cycleEigenvector σ a k ≠ 0 := by
  intro h0; have ha : cycleEigenvector σ a k ((σ ^ 0) a) = 0 := congrFun h0 ((σ ^ 0) a)
  rw [cycleEigenvector_pow_apply σ a k (minimalPeriod_perm_pos σ a), pow_zero] at ha
  exact one_ne_zero ha

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Eigenvector equation $A_\sigma \mathbf{v} = \exp(2\pi i k / \ell) \mathbf{v}$ for
`cycleEigenvector σ a k`, where $\ell = \mathrm{minimalPeriod}(\sigma, a)$. -/
theorem permMatrix_mulVec_cycleEigenvector (σ : Equiv.Perm α) (a : α) (k : ℕ) :
    (σ.permMatrix ℂ) *ᵥ cycleEigenvector σ a k =
      cycleRootOfUnity (Function.minimalPeriod ⇑σ a) k • cycleEigenvector σ a k := by
  set ℓ := Function.minimalPeriod ⇑σ a
  have hℓ : 1 ≤ ℓ := minimalPeriod_perm_pos σ a
  have ha0 : cycleEigenvector σ a k a = 1 := by
    simpa using cycleEigenvector_pow_apply σ a k (j := 0) hℓ
  ext x; rw [permMatrix_mulVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : ∃ j < ℓ, (σ ^ j) a = x
  · obtain ⟨j, hj, rfl⟩ := hx
    rw [cycleEigenvector_pow_apply σ a k hj, ← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hj1 : j + 1 < ℓ
    · rw [cycleEigenvector_pow_apply σ a k hj1, pow_succ']
    · have hjeq : j + 1 = ℓ := by omega
      rw [hjeq, pow_minimalPeriod_perm_apply, ha0, ← pow_succ', hjeq, cycleRootOfUnity_pow_self hℓ]
  · push Not at hx
    have hx_next : ∀ j < ℓ, (σ ^ j) a ≠ σ x := fun j hj heq ↦ by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact hx (ℓ - 1) (by omega) <| σ.injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hℓ,
            pow_minimalPeriod_perm_apply, ← heq, pow_zero, Equiv.Perm.one_apply]
      · exact hx (j - 1) (by omega) <| σ.injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), heq]
    rw [cycleEigenvector_def, cycleEigenvector_def,
      Finset.sum_eq_zero fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ (hx_next j (Finset.mem_range.mp hj) h).elim,
      Finset.sum_eq_zero fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ (hx j (Finset.mem_range.mp hj) h).elim, mul_zero]

private theorem prod_X_sub_C_cycleRootOfUnity_dvd {ℓ : ℕ} {Q : ℂ[X]} {s : Finset ℕ}
    (hs : ∀ k ∈ s, k < ℓ) (hroot : ∀ k ∈ s, Q.IsRoot (cycleRootOfUnity ℓ k)) :
    (∏ k ∈ s, (X - C (cycleRootOfUnity ℓ k))) ∣ Q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hms ih =>
    have hm_lt : m < ℓ := hs m (Finset.mem_insert_self m s)
    obtain ⟨R, hR⟩ := ih (fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hroot k (Finset.mem_insert_of_mem hk))
    have heval : Q.eval (cycleRootOfUnity ℓ m) = 0 := hroot m (Finset.mem_insert_self m s)
    rw [hR, eval_mul, ← coe_evalRingHom, map_prod] at heval
    have hprod_ne :
        (∏ k ∈ s, evalRingHom (cycleRootOfUnity ℓ m) (X - C (cycleRootOfUnity ℓ k))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro k hk
      rw [coe_evalRingHom, eval_sub, eval_X, eval_C, sub_ne_zero]
      exact fun h ↦ hms (cycleRootOfUnity_injOn hm_lt (hs k (Finset.mem_insert_of_mem hk)) h ▸ hk)
    obtain ⟨S, hS⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp heval).resolve_left hprod_ne)
    exact ⟨S, by rw [Finset.prod_insert hms, hR, hS, mul_left_comm, mul_assoc]⟩

private theorem X_pow_sub_one_eq_prod_cycleRootOfUnity {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (X : ℂ[X]) ^ ℓ - 1 = ∏ k ∈ Finset.range ℓ, (X - C (cycleRootOfUnity ℓ k)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _)
    (by rw [← C_1]; exact monic_X_pow_sub_C 1 (by omega)) ?_ ?_
  · refine prod_X_sub_C_cycleRootOfUnity_dvd (fun _ hk ↦ Finset.mem_range.mp hk) fun k _ ↦ ?_
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, cycleRootOfUnity_pow_self hℓ k, sub_self]
  · rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _,
      Finset.sum_congr rfl fun k _ ↦ natDegree_X_sub_C _, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, ← C_1, natDegree_X_pow_sub_C]

private theorem roots_X_pow_sub_one_complex {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((X : ℂ[X]) ^ ℓ - 1).roots = (Multiset.range ℓ).map (cycleRootOfUnity ℓ) := by
  rw [X_pow_sub_one_eq_prod_cycleRootOfUnity hℓ, Finset.prod_eq_multiset_prod, Finset.range_val,
    show (Multiset.range ℓ).map (fun k ↦ X - C (cycleRootOfUnity ℓ k)) =
      ((Multiset.range ℓ).map (cycleRootOfUnity ℓ)).map (fun z : ℂ ↦ X - C z) by
        rw [Multiset.map_map]; rfl, Polynomial.roots_multiset_prod_X_sub_C]

/-- Characteristic polynomial of $A_\sigma$ over $\mathbb{C}$ factors as $\prod_\ell (X^\ell - 1)$
over $\ell \in \mathrm{fullCycleType}(\sigma)$. -/
theorem charpoly_permMatrix_eq_prod_fullCycleType (σ : Equiv.Perm α) :
    (σ.permMatrix ℂ).charpoly = (σ.fullCycleType.map fun ℓ ↦ (X : ℂ[X]) ^ ℓ - 1).prod := by
  have hmat : σ.permMatrix ℂ = LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
      (Finsupp.lmapDomain ℂ ℂ ⇑σ⁻¹) := by
    ext i j
    simp only [permMatrix_apply, LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.basisSingleOne_repr,
      LinearEquiv.refl_apply, Finsupp.single_apply]
    by_cases h : σ i = j
    · rw [ite_eq_left h, ite_eq_left (by rw [← h]; exact σ.symm_apply_apply i)]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (by rw [← h']; exact σ.apply_symm_apply j))]
  rw [hmat, LinearMap.charpoly_toMatrix, Equiv.Perm.charpoly_lmapDomain,
    Equiv.Perm.fullCycleType_inv]

/-- Characteristic polynomial of `(finRotate ℓ).permMatrix ℂ` for $1 \le \ell$ equals $X^\ell - 1$.
-/
theorem charpoly_permMatrix_finRotate {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((finRotate ℓ).permMatrix ℂ).charpoly = X ^ ℓ - 1 := by
  rw [charpoly_permMatrix_eq_prod_fullCycleType]
  rcases eq_or_lt_of_le hℓ with rfl | h2
  · rw [Equiv.Perm.fullCycleType_of_forall_sameCycle (finRotate 1) (x := (0 : Fin 1))
      fun y ↦ ⟨0, Subsingleton.elim _ _⟩]; simp
  · have hsupp : (finRotate ℓ).support = Finset.univ := Finset.eq_univ_of_card _
      (by rw [← Equiv.Perm.sum_cycleType, cycleType_finRotate_of_le h2]; simp)
    rw [Equiv.Perm.fullCycleType_eq_cycleType hsupp, cycleType_finRotate_of_le h2]; simp

/-- Multiset of eigenvalues of $A_\sigma$ over $\mathbb{C}$: each cycle of length $\ell$ in
$\sigma$ contributes $\exp(2\pi i k / \ell)$ for $0 \le k < \ell$. -/
theorem roots_charpoly_permMatrix_complex (σ : Equiv.Perm α) :
    (σ.permMatrix ℂ).charpoly.roots =
      σ.fullCycleType.bind fun ℓ ↦ (Multiset.range ℓ).map (cycleRootOfUnity ℓ) := by
  rw [charpoly_permMatrix_eq_prod_fullCycleType σ, Polynomial.roots_multiset_prod]
  · rw [Multiset.bind, Multiset.map_map]; exact congrArg Multiset.sum
      (Multiset.map_congr rfl fun ℓ hℓ ↦
        roots_X_pow_sub_one_complex (Equiv.Perm.pos_of_mem_fullCycleType hℓ))
  · intro h0; rcases Multiset.mem_map.mp h0 with ⟨ℓ, hℓ, h0eq⟩
    have hpos := Equiv.Perm.pos_of_mem_fullCycleType hℓ; rw [← C_1] at h0eq
    exact (monic_X_pow_sub_C (1 : ℂ) (by omega : ℓ ≠ 0)).ne_zero h0eq

private theorem multiset_card_filter {γ : Type*} (s : Multiset γ) (p : γ → Prop)
    [DecidablePred p] : (s.filter p).card = (s.map fun x ↦ if p x then 1 else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases ha : p a <;> simp [ha, ih, add_comm]

private theorem count_roots_charpoly_permMatrix_eq_card_filter (σ : Equiv.Perm α) (μ : ℂ) :
    (σ.permMatrix ℂ).charpoly.roots.count μ =
      (σ.fullCycleType.filter fun ℓ ↦ ∃ k < ℓ, cycleRootOfUnity ℓ k = μ).card := by
  classical
  rw [roots_charpoly_permMatrix_complex, Multiset.count_bind, multiset_card_filter]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ℓ _ ↦ ?_)
  by_cases hμ : ∃ k < ℓ, cycleRootOfUnity ℓ k = μ
  · rw [ite_eq_left hμ]; obtain ⟨k, hk, rfl⟩ := hμ
    exact Multiset.count_eq_one_of_mem (nodup_map_range_cycleRootOfUnity ℓ)
      (Multiset.mem_map.mpr ⟨k, Multiset.mem_range.mpr hk, rfl⟩)
  · rw [ite_eq_right hμ, Multiset.count_eq_zero]; rintro hmem
    rcases Multiset.mem_map.mp hmem with ⟨k, hk, rfl⟩; exact hμ ⟨k, Multiset.mem_range.mp hk, rfl⟩

/-- Algebraic multiplicity of $\mu \in \mathbb{C}$ as an eigenvalue of $A_\sigma$ summed over cycle
counts $C_\ell(\sigma)$. -/
theorem count_roots_charpoly_permMatrix_complex (σ : Equiv.Perm α) (μ : ℂ) :
    (σ.permMatrix ℂ).charpoly.roots.count μ =
      ∑ ℓ ∈ (Finset.Icc 1 (Fintype.card α)).filter
          (fun ℓ ↦ ∃ k < ℓ, cycleRootOfUnity ℓ k = μ), cycleCount σ ℓ := by
  classical
  rw [count_roots_charpoly_permMatrix_eq_card_filter, multiset_card_filter, Finset.sum_filter]
  have hsub : σ.fullCycleType.toFinset ⊆ Finset.Icc 1 (Fintype.card α) := fun ℓ hℓ ↦ by
    rw [Multiset.mem_toFinset] at hℓ
    exact Finset.mem_Icc.mpr ⟨Equiv.Perm.pos_of_mem_fullCycleType hℓ,
      by simpa [Equiv.Perm.sum_fullCycleType] using Multiset.le_sum_of_mem hℓ⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_multiset_map_count]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> simp [cycleCount_def]
  · intro ℓ _ hℓ; rw [Multiset.mem_toFinset] at hℓ
    simp [cycleCount_def, Multiset.count_eq_zero.mpr hℓ]

/-- Multiplicity of the eigenvalue $1$ of $A_\sigma$ equals `σ.fullCycleType.card`. -/
theorem count_one_roots_charpoly_permMatrix (σ : Equiv.Perm α) :
    (σ.permMatrix ℂ).charpoly.roots.count 1 = σ.fullCycleType.card := by
  rw [count_roots_charpoly_permMatrix_eq_card_filter]
  exact congrArg Multiset.card (Multiset.filter_eq_self.mpr fun ℓ hℓ ↦
    ⟨0, Equiv.Perm.pos_of_mem_fullCycleType hℓ, cycleRootOfUnity_zero ℓ⟩)

private theorem exists_cycleRootOfUnity_eq_neg_one_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∃ k < ℓ, cycleRootOfUnity ℓ k = -1) ↔ Even ℓ := by
  constructor
  · rintro ⟨k, hk, heq⟩
    have hndvd : ¬ ℓ ∣ k := mt (cycleRootOfUnity_eq_one_iff hℓ).mpr (by rw [heq]; norm_num)
    have hsq : cycleRootOfUnity ℓ (2 * k) = 1 := by
      rw [cycleRootOfUnity_eq_pow, mul_comm, pow_mul, ← cycleRootOfUnity_eq_pow, heq]; norm_num
    obtain ⟨q, hq⟩ := (cycleRootOfUnity_eq_one_iff hℓ).mp hsq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact absurd ((show k = 0 by omega) ▸ dvd_zero ℓ) hndvd
    · have hq1 : q = 1 := by
        by_contra hne1; have := Nat.mul_le_mul_left ℓ (by omega : 2 ≤ q); omega
      exact ⟨k, by rw [hq1, mul_one] at hq; omega⟩
  · rintro ⟨m, rfl⟩; refine ⟨m, by omega, ?_⟩
    have hsq : cycleRootOfUnity (m + m) m ^ 2 = 1 := by
      rw [cycleRootOfUnity_eq_pow, ← pow_mul, ← cycleRootOfUnity_eq_pow, show m * 2 = m + m by ring]
      exact (cycleRootOfUnity_eq_one_iff hℓ).mpr (dvd_refl _)
    exact (sq_eq_one_iff.mp hsq).resolve_left fun h1 ↦ by
      have := Nat.le_of_dvd (by omega : 0 < m) ((cycleRootOfUnity_eq_one_iff hℓ).mp h1); omega

/-- Multiplicity of the eigenvalue $-1$ of $A_\sigma$ equals the number of even-length cycles. -/
theorem count_neg_one_roots_charpoly_permMatrix (σ : Equiv.Perm α) :
    (σ.permMatrix ℂ).charpoly.roots.count (-1) = (σ.fullCycleType.filter Even).card := by
  rw [count_roots_charpoly_permMatrix_eq_card_filter]
  exact congrArg Multiset.card (Multiset.filter_congr fun ℓ hℓ ↦
    exists_cycleRootOfUnity_eq_neg_one_iff (Equiv.Perm.pos_of_mem_fullCycleType hℓ))

end CycleRootsAndEigenvalues

section RootsOfUnityHsymmAndBenchmark

private theorem multiset_range_succ_eq_zero_cons_map :
    ∀ m : ℕ, Multiset.range (m + 1) = 0 ::ₘ (Multiset.range m).map (· + 1)
  | 0 => rfl
  | m + 1 => by
    conv_lhs => rw [Multiset.range_succ, multiset_range_succ_eq_zero_cons_map m]
    conv_rhs => rw [Multiset.range_succ, Multiset.map_cons, Multiset.cons_swap]

private theorem map_mul_cycleRootOfUnity_range {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((Multiset.range ℓ).map (cycleRootOfUnity ℓ)).map (cycleRootOfUnity ℓ 1 • ·) =
      (Multiset.range ℓ).map (cycleRootOfUnity ℓ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  rw [Multiset.map_map, show ((cycleRootOfUnity (m + 1) 1 • ·) ∘ cycleRootOfUnity (m + 1)) =
    fun j ↦ cycleRootOfUnity (m + 1) (j + 1) from funext fun j ↦ by
      simp only [Function.comp_apply, smul_eq_mul, mul_comm (cycleRootOfUnity (m + 1) 1),
        ← cycleRootOfUnity_add]]
  conv_lhs => rw [Multiset.range_succ, Multiset.map_cons,
    (cycleRootOfUnity_eq_one_iff hℓ).mpr (dvd_refl (m + 1))]
  conv_rhs => rw [multiset_range_succ_eq_zero_cons_map, Multiset.map_cons, Multiset.map_map,
    cycleRootOfUnity_zero]
  rfl

private theorem hsymm_map_range_cycleRootOfUnity_eq_zero_of_not_dvd {ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (hk : ¬ ℓ ∣ k) : ((Multiset.range ℓ).map (cycleRootOfUnity ℓ)).hsymm k = 0 := by
  set Rℓ := (Multiset.range ℓ).map (cycleRootOfUnity ℓ)
  have hshift : Rℓ.hsymm k = cycleRootOfUnity ℓ k * Rℓ.hsymm k := by
    calc Rℓ.hsymm k = (Rℓ.map (cycleRootOfUnity ℓ 1 • ·)).hsymm k := by
          rw [map_mul_cycleRootOfUnity_range hℓ]
      _ = (cycleRootOfUnity ℓ 1 ^ k) • Rℓ.hsymm k := PaperLib.Multiset.pow_smul_hsymm _ _ k
      _ = cycleRootOfUnity ℓ k * Rℓ.hsymm k := by rw [← cycleRootOfUnity_eq_pow, smul_eq_mul]
  have hsub : (1 - cycleRootOfUnity ℓ k) * Rℓ.hsymm k = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left
    (sub_ne_zero.mpr (Ne.symm (mt (cycleRootOfUnity_eq_one_iff hℓ).mp hk)))

/-- Evaluating `Multiset.hsymm` of degree $k$ at the $\ell$-th roots of unity ($1 \le \ell$) yields
$1$ if $\ell \mid k$ and $0$ otherwise. -/
theorem hsymm_map_range_cycleRootOfUnity {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    ((Multiset.range ℓ).map (cycleRootOfUnity ℓ)).hsymm k = if ℓ ∣ k then 1 else 0 := by
  by_cases hdvd : ℓ ∣ k
  · rw [ite_eq_left hdvd]; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact PaperLib.Multiset.hsymm_zero_degree _
    · have hℓk : ℓ ≤ k := Nat.le_of_dvd hk_pos hdvd
      set Rℓ := (Multiset.range ℓ).map (cycleRootOfUnity ℓ)
      have hsub_zero : ∀ r : ℕ, 2 ≤ r → r ≤ ℓ →
          ((Multiset.range r).map (cycleRootOfUnity ℓ)).hsymm (k - 1) = 0 := fun r hr2 hrℓ ↦ by
        set Rr := (Multiset.range r).map (cycleRootOfUnity ℓ)
        have hle : Rr ≤ Rℓ := Multiset.map_le_map (Multiset.range_le.mpr hrℓ)
        dsimp only [Multiset.hsymm]
        rw [PaperLib.Multiset.hsymm_le_eq_sum hle (k - 1)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : ℓ - r < j
        · rw [Multiset.esymm_of_card_lt (by simpa [Rr, Rℓ, Multiset.card_sub hle] using hj),
            mul_zero, zero_mul]
        · push Not at hj
          have hndvd : ¬ ℓ ∣ (k - 1 - j) := fun h ↦ by
            have hdvd_sum : ℓ ∣ (k - 1 - j) + (j + 1) := by
              rwa [show (k - 1 - j) + (j + 1) = k by omega]
            have := Nat.le_of_dvd (Nat.succ_pos j) ((Nat.dvd_add_right h).mp hdvd_sum); omega
          have h0 := hsymm_map_range_cycleRootOfUnity_eq_zero_of_not_dvd hℓ hndvd
          dsimp only [Multiset.hsymm] at h0
          rw [h0, mul_zero]
      have hind : ∀ r : ℕ, 1 ≤ r → r ≤ ℓ →
          ((Multiset.range r).map (cycleRootOfUnity ℓ)).hsymm k = 1 := fun r hr1 hrℓ ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        induction m with
        | zero =>
          change ({cycleRootOfUnity ℓ 0} : Multiset ℂ).hsymm k = 1
          simp [PaperLib.Multiset.hsymm_singleton]
        | succ m ih =>
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs =>
            dsimp only [Multiset.hsymm]
            rw [Multiset.range_succ, Multiset.map_cons, hk_eq, PaperLib.Multiset.hsymm_cons]
          have hz := hsub_zero (m + 2) (by omega) hrℓ
          dsimp only [Multiset.hsymm] at hz
          rw [← hk_eq, ← Multiset.map_cons, ← Multiset.range_succ, hz, mul_zero, add_zero]
          exact ih (by omega) (by omega)
      exact hind ℓ hℓ le_rfl
  · rw [ite_eq_right hdvd]; exact hsymm_map_range_cycleRootOfUnity_eq_zero_of_not_dvd hℓ hdvd

private theorem count_map_range_cycleRootOfUnity_eq_zero_of_not_dvd {ℓ m j : ℕ} (hℓ : 1 ≤ ℓ)
    (hm : 1 ≤ m) (hndvd : ¬ ℓ ∣ (j * m)) :
    ((Multiset.range m).map (cycleRootOfUnity m)).count (cycleRootOfUnity ℓ j) = 0 := by
  rw [Multiset.count_eq_zero]; intro hmem; rcases Multiset.mem_map.mp hmem with ⟨k, _, hk⟩
  have hpow : cycleRootOfUnity ℓ (j * m) = 1 := by
    rw [cycleRootOfUnity_eq_pow, pow_mul, ← cycleRootOfUnity_eq_pow, ← hk,
      cycleRootOfUnity_pow_self hm k]
  exact hndvd ((cycleRootOfUnity_eq_one_iff hℓ).mp hpow)

/-- For $\sigma = (5\,1\,6\,2)(4\,3\,7\,8\,10\,9) \in \mathfrak{S}_{10}$ ($0$-indexed on `Fin 10`
as `(4 0 5 1)(3 2 6 7 9 8)`), the eigenvalues of $A_\sigma$ are $1$ and $-1$ with multiplicity $2$
each, and $\exp(\pi i / 2)$, $\exp(3\pi i / 2)$, $\exp(\pi i / 3)$, $\exp(2\pi i / 3)$,
$\exp(4\pi i / 3)$, $\exp(5\pi i / 3)$ with multiplicity $1$ each. -/
theorem example_roots_charpoly_permMatrix_fin10 :
    let σ : Equiv.Perm (Fin 10) :=
      List.formPerm ([4, 0, 5, 1] : List (Fin 10)) *
        List.formPerm ([3, 2, 6, 7, 9, 8] : List (Fin 10))
    let r := (σ.permMatrix ℂ).charpoly.roots
    σ.fullCycleType = {4, 6} ∧ r.count 1 = 2 ∧ r.count (-1) = 2 ∧
      r.count (Complex.exp ((Real.pi : ℂ) * Complex.I / 2)) = 1 ∧
      r.count (Complex.exp (3 * (Real.pi : ℂ) * Complex.I / 2)) = 1 ∧
      r.count (Complex.exp ((Real.pi : ℂ) * Complex.I / 3)) = 1 ∧
      r.count (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)) = 1 ∧
      r.count (Complex.exp (4 * (Real.pi : ℂ) * Complex.I / 3)) = 1 ∧
      r.count (Complex.exp (5 * (Real.pi : ℂ) * Complex.I / 3)) = 1 := by
  intro σ r
  set c₄ : Equiv.Perm (Fin 10) := List.formPerm ([4, 0, 5, 1] : List (Fin 10))
  set c₆ : Equiv.Perm (Fin 10) := List.formPerm ([3, 2, 6, 7, 9, 8] : List (Fin 10))
  have hc₄ : c₄.cycleType = {4} := by
    rw [(List.isCycle_formPerm (l := ([4, 0, 5, 1] : List (Fin 10))) (by decide)
      (by decide)).cycleType]; decide
  have hc₆ : c₆.cycleType = {6} := by
    rw [(List.isCycle_formPerm (l := ([3, 2, 6, 7, 9, 8] : List (Fin 10))) (by decide)
      (by decide)).cycleType]; decide
  have hdisj : Equiv.Perm.Disjoint c₄ c₆ := fun x ↦ by fin_cases x <;> decide
  have hfct : σ.fullCycleType = {4, 6} := by
    rw [Equiv.Perm.fullCycleType_eq_cycleType (by decide : σ.support = Finset.univ),
      hdisj.cycleType_mul, hc₄, hc₆]; rfl
  have hr : r = (Multiset.range 4).map (cycleRootOfUnity 4) +
      (Multiset.range 6).map (cycleRootOfUnity 6) := by
    dsimp only [r]; rw [roots_charpoly_permMatrix_complex, hfct,
      show ({4, 6} : Multiset ℕ) = 4 ::ₘ 6 ::ₘ 0 from rfl,
      Multiset.cons_bind, Multiset.cons_bind, Multiset.zero_bind, add_zero]
  have hc1 {ℓ : ℕ} {j : ℕ} (hj : j < ℓ) :
      ((Multiset.range ℓ).map (cycleRootOfUnity ℓ)).count (cycleRootOfUnity ℓ j) = 1 :=
    Multiset.count_eq_one_of_mem (nodup_map_range_cycleRootOfUnity ℓ)
      (Multiset.mem_map.mpr ⟨j, Multiset.mem_range.mpr hj, rfl⟩)
  have hc4 {z : ℂ} (j : ℕ) (hz : z = cycleRootOfUnity 4 j) (hj : j < 4) (hd : ¬ 4 ∣ j * 6) :
      r.count z = 1 := by
    rw [hr, hz, Multiset.count_add, hc1 hj,
      count_map_range_cycleRootOfUnity_eq_zero_of_not_dvd (by decide) (by decide) hd]
  have hc6 {z : ℂ} (j : ℕ) (hz : z = cycleRootOfUnity 6 j) (hj : j < 6) (hd : ¬ 6 ∣ j * 4) :
      r.count z = 1 := by
    rw [hr, hz, Multiset.count_add,
      count_map_range_cycleRootOfUnity_eq_zero_of_not_dvd (by decide) (by decide) hd, hc1 hj]
  exact ⟨hfct, by dsimp only [r]; rw [count_one_roots_charpoly_permMatrix, hfct]; decide,
    by dsimp only [r]; rw [count_neg_one_roots_charpoly_permMatrix, hfct]; decide,
    hc4 1 (congrArg Complex.exp (by push_cast; ring)) (by decide) (by decide),
    hc4 3 (congrArg Complex.exp (by push_cast; ring)) (by decide) (by decide),
    hc6 1 (congrArg Complex.exp (by push_cast; ring)) (by decide) (by decide),
    hc6 2 (congrArg Complex.exp (by push_cast; ring)) (by decide) (by decide),
    hc6 4 (congrArg Complex.exp (by push_cast; ring)) (by decide) (by decide),
    hc6 5 (congrArg Complex.exp (by push_cast; ring)) (by decide) (by decide)⟩

end RootsOfUnityHsymmAndBenchmark

end Papers.arxiv_2605_27214
