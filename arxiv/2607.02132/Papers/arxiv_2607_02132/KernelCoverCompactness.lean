module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.KernelCover

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Index

/-!
# Finite Kernel-Cover Reductions and Kernel-Cover Compactness

Formalizes Example 4.3, Proposition 4.4 (counterexamples for $0 \in \Psi$ and repaired
equivalence), Definition 4.5, Remark 4.6, and Proposition 4.8 from Section 4 of Guoqing Wang,
*The universal zero-sum invariant and weighted zero-sum for infinite abelian groups II*
(`arXiv:2607.02132v1`), under standard Lean axioms. All declarations live strictly inside
`Papers.arxiv_2607_02132`.

## Main declarations

* **Example 4.3 (infinite $\mathrm{End}(\mathbb{Z}) \setminus \{0\}$)**:
  `weightedDavenportConstant_int_end_ne_zero`, `not_exists_finite_kernelCover_int`.
* **Proposition 4.4 (counterexamples for $0 \in \Psi$ and repaired equivalence)**:
  `exists_finite_reduction_not_kernelCover_of_zero_mem`,
  `exists_finite_reduction_nonempty_not_kernelCover_of_zero_mem`,
  `exists_finite_subcover_kernelCover_iff_of_zero_not_mem`,
  `exists_finite_subcover_kernelCover_eq_iff_of_zero_not_mem`.
* **Kernel-cover compactness and effective kernel (Definitions 4.5--4.6, Proposition 4.8)**:
  `IsKernelCoverCompact`, `isKernelCoverCompact_def`, `isKernelCoverCompact_iff`,
  `IsUniformlyKernelCoverCompact`, `isUniformlyKernelCoverCompact_def`,
  `isUniformlyKernelCoverCompact_iff`, `IsUniformlyKernelCoverCompact.isKernelCoverCompact`,
  `effectiveKernel`, `effectiveKernel_def`, `mem_effectiveKernel`, `effectiveKernel_le`,
  `isUniformlyKernelCoverCompact_of_finite_quotient_effectiveKer`.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`):
* Section 4, Example 4.3 —
  `weightedDavenportConstant_int_end_ne_zero`, `not_exists_finite_kernelCover_int`.
* Section 4, Proposition 4.4 — repaired as
  `exists_finite_subcover_kernelCover_iff_of_zero_not_mem` and
  `exists_finite_subcover_kernelCover_eq_iff_of_zero_not_mem` (see erratum below).
* Section 4, Definition 4.5 and Remark 4.6 — `IsKernelCoverCompact`,
  `IsUniformlyKernelCoverCompact`, `IsUniformlyKernelCoverCompact.isKernelCoverCompact`.
* Section 4, Proposition 4.8 —
  `effectiveKernel`, `isUniformlyKernelCoverCompact_of_finite_quotient_effectiveKer`.

## Formalization Notes

* **Section 4, Proposition 4.4 (`arXiv:2607.02132v1`)**: The stated equivalence assumes only
  $\varnothing \neq \Psi \subseteq \mathrm{Hom}(F, G)$ without excluding $\mathbf{0} \in \Psi$,
  and its proof invokes Theorem 4.1, which requires
  $\mathbf{0} \notin \Psi$. When $\mathbf{0} \in \Psi$, the finite subset
  $\Psi_0 = \{\mathbf{0}\}$ satisfies $\mathrm{D}_{\Psi_0}(G) = 1 \le n$, yet the canonical
  kernel cover can fail to cover $F^n$ (both when $\mathcal{K}_n(\Psi) = \varnothing$, as for
  $F = G = \mathbb{Z}$, $\Psi = \{\mathbf{0}\}$, $n = 1$, and when
  $\mathcal{K}_n(\Psi) \neq \varnothing$, as for $F = G = \mathbb{Z}$,
  $\Psi = \{\mathbf{0}, \mathrm{id}_{\mathbb{Z}}\}$, $n = 1$). Counterexamples are proved in
  `exists_finite_reduction_not_kernelCover_of_zero_mem` and
  `exists_finite_reduction_nonempty_not_kernelCover_of_zero_mem`, and the sharp repaired
  statement adding $\mathbf{0} \notin \Psi$ is proved in
  `exists_finite_subcover_kernelCover_iff_of_zero_not_mem` and
  `exists_finite_subcover_kernelCover_eq_iff_of_zero_not_mem`.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

/-! ### 1. Example 4.3: infinite weight set $\mathrm{End}(\mathbb{Z}) \setminus \{0\}$ -/

section Example43

private lemma int_addMonoidHom_apply (f : ℤ →+ ℤ) (z : ℤ) : f z = f 1 * z := by
  conv_lhs => rw [show z = z • (1 : ℤ) from by simp]
  rw [map_zsmul]
  simp [mul_comm]

private lemma int_addMonoidHom_ne_zero_iff (f : ℤ →+ ℤ) : f ≠ 0 ↔ f 1 ≠ 0 :=
  ⟨fun hne h1 ↦ hne (AddMonoidHom.ext fun z ↦ by simp [int_addMonoidHom_apply f z, h1]),
    fun h1 h0 ↦ h1 (by simp [h0])⟩

/-- **Example 4.3 (Davenport constant evaluation)**: for $F = G = \mathbb{Z}$ and
$\Psi = \mathrm{End}(\mathbb{Z}) \setminus \{0\}$, we have $\mathrm{D}_{\Psi}(\mathbb{Z}) = 2$.
-/
theorem weightedDavenportConstant_int_end_ne_zero :
    weightedDavenportConstant ({f : ℤ →+ ℤ | f ≠ 0} : Set (ℤ →+ ℤ)) = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, weightedDavenportConstant_eq_natCast_iff_ofFn]
  refine ⟨by decide, fun x ↦ ?_, fun _ ↦ (1 : ℤ), ?_⟩
  · rw [not_isWeightedZeroSumFree_ofFn_iff]
    by_cases hx0 : x 0 = 0
    · exact ⟨{0}, Finset.singleton_nonempty 0, fun _ ↦ AddMonoidHom.id ℤ,
        fun _ _ h ↦ one_ne_zero (α := ℤ) (by simpa using DFunLike.congr_fun h (1 : ℤ)),
        by simp [hx0]⟩
    · by_cases hx1 : x 1 = 0
      · exact ⟨{1}, Finset.singleton_nonempty 1, fun _ ↦ AddMonoidHom.id ℤ,
          fun _ _ h ↦ one_ne_zero (α := ℤ) (by simpa using DFunLike.congr_fun h (1 : ℤ)),
          by simp [hx1]⟩
      · let ψ₀ : ℤ →+ ℤ := AddMonoidHom.mulLeft (x 1)
        let ψ₁ : ℤ →+ ℤ := AddMonoidHom.mulLeft (-x 0)
        let ψ : Fin 2 → ℤ →+ ℤ := ![ψ₀, ψ₁]
        refine ⟨Finset.univ, Finset.univ_nonempty, ψ, fun i _ ↦ ?_, ?_⟩
        · fin_cases i
          · intro h
            exact hx1 (by simpa [ψ, ψ₀] using DFunLike.congr_fun h (1 : ℤ))
          · intro h
            have hneg : -x 0 = 0 := by simpa [ψ, ψ₁] using DFunLike.congr_fun h (1 : ℤ)
            exact hx0 (neg_eq_zero.mp hneg)
        · simp only [Fin.sum_univ_two, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, ψ₀, ψ₁,
            AddMonoidHom.coe_mulLeft]
          ring
  · rw [← not_not (a := IsWeightedZeroSumFree _ _), not_isWeightedZeroSumFree_ofFn_iff]
    rintro ⟨I, ⟨i₀, hi₀⟩, ψ, hψ, hsum⟩
    have hI : I = {0} := by
      ext j
      simp only [Finset.mem_singleton, iff_true, Fin.eq_zero j]
      exact Fin.eq_zero i₀ ▸ hi₀
    subst hI
    have hne : ψ 0 ≠ 0 := hψ 0 (Finset.mem_singleton_self 0)
    have h1 : ψ 0 1 = 0 := by simpa using hsum
    exact (int_addMonoidHom_ne_zero_iff (ψ 0)).mp hne h1

/-- **Example 4.3 (`ex:no-finite-kernel-subcover`)**: for every $n \in \mathbb{N}$, $\mathbb{Z}^n$
cannot be covered by finitely many kernels from
$\mathcal{K}_n(\mathrm{End}(\mathbb{Z}) \setminus \{0\})$. -/
theorem not_exists_finite_kernelCover_int (n : ℕ) :
    ¬ ∃ ℱ ⊆ kernelCoverSet ({f : ℤ →+ ℤ | f ≠ 0} : Set (ℤ →+ ℤ)) n,
      ℱ.Finite ∧ ⋃ S ∈ ℱ, S = Set.univ := by
  classical
  rintro ⟨ℱ, hℱsub, hℱfin, hℱcov⟩
  have hℱ_finite : Finite ℱ := hℱfin.to_subtype
  let η : ℱ → Fin n → ℤ →+ ℤ := fun S ↦ Classical.choose (mem_kernelCoverSet.mp (hℱsub S.2))
  have hη_spec : ∀ S : ℱ, (∀ i, η S i ∈ insert 0 {f : ℤ →+ ℤ | f ≠ 0}) ∧ η S ≠ 0 ∧
      S.1 = ((indHom (η S)).ker : Set (Fin n → ℤ)) :=
    fun S ↦ Classical.choose_spec (mem_kernelCoverSet.mp (hℱsub S.2))
  let P : ℱ → Polynomial ℤ := fun S ↦
    ∑ i : Fin n, Polynomial.C (η S i 1) * Polynomial.X ^ (i : ℕ)
  have hP_ne : ∀ S : ℱ, P S ≠ 0 := by
    intro S hP0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hη_spec S).2.1
    have hi1 : η S i 1 ≠ 0 := (int_addMonoidHom_ne_zero_iff (η S i)).mp hi
    have hcoeff : (P S).coeff (i : ℕ) = η S i 1 := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun hij ↦ absurd (Fin.val_inj.mp hij).symm hj
      · simp
    have hcoeff0 : (P S).coeff (i : ℕ) = 0 := by simp [hP0]
    exact hi1 (hcoeff.symm.trans hcoeff0)
  let R : Set ℤ := ⋃ S : ℱ, {u : ℤ | (P S).IsRoot u}
  have hRfin : R.Finite :=
    Set.finite_iUnion fun S ↦ Polynomial.finite_setOfPred_isRoot (hP_ne S)
  obtain ⟨u, _, hu⟩ := Set.infinite_univ.exists_notMem_finite hRfin
  let x : Fin n → ℤ := fun i ↦ u ^ (i : ℕ)
  have hx_mem : x ∈ ⋃ S ∈ ℱ, S := by rw [hℱcov]; trivial
  obtain ⟨S, hSmem, hxS⟩ := Set.mem_iUnion₂.mp hx_mem
  let S' : ℱ := ⟨S, hSmem⟩
  have hx_ker : x ∈ ((indHom (η S')).ker : Set (Fin n → ℤ)) :=
    (hη_spec S').2.2 ▸ hxS
  have heval0 : (P S').eval u = 0 := by
    have hsum0 : ∑ i : Fin n, η S' i (x i) = 0 := by
      simpa [AddMonoidHom.mem_ker] using hx_ker
    have heval_eq : (P S').eval u = ∑ i : Fin n, η S' i (x i) := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, x]
      exact (int_addMonoidHom_apply (η S' i) (u ^ (i : ℕ))).symm
    exact heval_eq.trans hsum0
  exact hu (Set.mem_iUnion.mpr ⟨S', heval0⟩)

end Example43

/-! ### 2. Proposition 4.4: erratum counterexamples and repaired equivalence -/

section Prop44

/-- Erratum counterexample to Proposition 4.4 when $0 \in \Psi$ (empty kernel cover):
for $F = G = \mathbb{Z}$, $\Psi = \{0\}$, and $n = 1$, $\Psi$ is nonempty and admits a finite
subset $\Psi_0 \subseteq \Psi$ with $\mathrm{D}_{\Psi_0}(\mathbb{Z}) \le 1$, yet
$\mathcal{K}_1(\Psi)$ does not cover $\mathbb{Z}^1$ (and admits no finite covering subcollection).
-/
theorem exists_finite_reduction_not_kernelCover_of_zero_mem :
    ({(0 : ℤ →+ ℤ)} : Set (ℤ →+ ℤ)).Nonempty ∧
      (∃ Ψ₀ ⊆ ({(0 : ℤ →+ ℤ)} : Set (ℤ →+ ℤ)),
        Ψ₀.Finite ∧ weightedDavenportConstant Ψ₀ ≤ 1) ∧
      (⋃ S ∈ kernelCoverSet ({(0 : ℤ →+ ℤ)} : Set (ℤ →+ ℤ)) 1, S) ≠ Set.univ ∧
      ¬ ∃ ℱ ⊆ kernelCoverSet ({(0 : ℤ →+ ℤ)} : Set (ℤ →+ ℤ)) 1,
        ℱ.Finite ∧ ⋃ S ∈ ℱ, S = Set.univ := by
  have hne : ({(0 : ℤ →+ ℤ)} : Set (ℤ →+ ℤ)).Nonempty := Set.singleton_nonempty 0
  have hred : ∃ Ψ₀ ⊆ ({(0 : ℤ →+ ℤ)} : Set (ℤ →+ ℤ)),
      Ψ₀.Finite ∧ weightedDavenportConstant Ψ₀ ≤ 1 :=
    ⟨{0}, Set.Subset.rfl, Set.finite_singleton 0, by simp⟩
  have hK : kernelCoverSet ({(0 : ℤ →+ ℤ)} : Set (ℤ →+ ℤ)) 1 = ∅ := by
    ext S
    simp only [mem_kernelCoverSet, Set.insert_eq_of_mem (Set.mem_singleton (0 : ℤ →+ ℤ)),
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro η hη hηne _
    exact hηne (funext hη)
  have hnotcov : (⋃ S ∈ kernelCoverSet ({(0 : ℤ →+ ℤ)} : Set (ℤ →+ ℤ)) 1, S) ≠ Set.univ := by
    rw [hK, Set.biUnion_empty]
    exact Set.empty_ne_univ
  refine ⟨hne, hred, hnotcov, ?_⟩
  rintro ⟨ℱ, hℱsub, -, hℱcov⟩
  rw [hK, Set.subset_empty_iff] at hℱsub
  rw [hℱsub, Set.biUnion_empty] at hℱcov
  exact Set.empty_ne_univ hℱcov

/-- Erratum counterexample to Proposition 4.4 when $0 \in \Psi$ and $\mathcal{K}_n(\Psi) \neq
\varnothing$: for $F = G = \mathbb{Z}$, $\Psi = \{0, \mathrm{id}_{\mathbb{Z}}\}$, and $n = 1$,
$\mathcal{K}_1(\Psi)$ is nonempty (containing $\ker(\mathrm{id}_{\mathbb{Z}}) = \{0\}$) and
$\Psi_0 = \{0\} \subseteq \Psi$ satisfies $\mathrm{D}_{\Psi_0}(\mathbb{Z}) \le 1$, yet
$\mathcal{K}_1(\Psi)$ still fails to cover $\mathbb{Z}^1$. -/
theorem exists_finite_reduction_nonempty_not_kernelCover_of_zero_mem :
    ({0, AddMonoidHom.id ℤ} : Set (ℤ →+ ℤ)).Nonempty ∧
      (kernelCoverSet ({0, AddMonoidHom.id ℤ} : Set (ℤ →+ ℤ)) 1).Nonempty ∧
      (∃ Ψ₀ ⊆ ({0, AddMonoidHom.id ℤ} : Set (ℤ →+ ℤ)),
        Ψ₀.Finite ∧ weightedDavenportConstant Ψ₀ ≤ 1) ∧
      (⋃ S ∈ kernelCoverSet ({0, AddMonoidHom.id ℤ} : Set (ℤ →+ ℤ)) 1, S) ≠ Set.univ ∧
      ¬ ∃ ℱ ⊆ kernelCoverSet ({0, AddMonoidHom.id ℤ} : Set (ℤ →+ ℤ)) 1,
        ℱ.Finite ∧ ⋃ S ∈ ℱ, S = Set.univ := by
  let Ψ : Set (ℤ →+ ℤ) := {0, AddMonoidHom.id ℤ}
  have hid_ne : AddMonoidHom.id ℤ ≠ 0 := fun h ↦
    absurd (DFunLike.congr_fun h (1 : ℤ)) (by decide)
  have hK_ne : (kernelCoverSet Ψ 1).Nonempty := by
    refine ⟨((indHom (fun _ : Fin 1 ↦ AddMonoidHom.id ℤ)).ker : Set (Fin 1 → ℤ)),
      mem_kernelCoverSet.mpr ⟨fun _ : Fin 1 ↦ AddMonoidHom.id ℤ,
        fun _ ↦ by simp [Ψ], fun h0 ↦ hid_ne (congrFun h0 0), rfl⟩⟩
  have hnot_one : (fun _ : Fin 1 ↦ (1 : ℤ)) ∉ ⋃ S ∈ kernelCoverSet Ψ 1, S := by
    rintro hmem
    obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨η, hη, hηne, rfl⟩ := mem_kernelCoverSet.mp hS
    have hη0_ne : η 0 ≠ 0 := fun h0 ↦ hηne (funext fun i ↦ Fin.eq_zero i ▸ h0)
    have hη0_eq : η 0 = AddMonoidHom.id ℤ := by
      rcases hη 0 with h0 | h0 | hid
      · exact absurd h0 hη0_ne
      · exact absurd h0 hη0_ne
      · exact hid
    have hsum0 : η 0 (1 : ℤ) = 0 := by simpa [AddMonoidHom.mem_ker] using hxS
    rw [hη0_eq, AddMonoidHom.id_apply] at hsum0
    exact one_ne_zero hsum0
  have hnotcov : (⋃ S ∈ kernelCoverSet Ψ 1, S) ≠ Set.univ := fun hcov ↦
    hnot_one (hcov ▸ Set.mem_univ _)
  refine ⟨⟨0, Or.inl rfl⟩, hK_ne, ⟨{0}, Set.singleton_subset_iff.mpr (Or.inl rfl),
    Set.finite_singleton 0, by simp⟩, hnotcov, ?_⟩
  rintro ⟨ℱ, hℱsub, -, hℱcov⟩
  exact hnot_one (Set.biUnion_subset_biUnion_left hℱsub (hℱcov ▸ Set.mem_univ _))

/-- **Repaired Proposition 4.4**: when $0 \notin \Psi$ and $n > 0$, the canonical kernel cover
$\mathcal{K}_n(\Psi)$ admits a finite subcollection covering $F^n$ if and only if there exists a
finite subset $\Psi_0 \subseteq \Psi$ with $\mathrm{D}_{\Psi_0}(G) \le n$. -/
theorem exists_finite_subcover_kernelCover_iff_of_zero_not_mem {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} (h0 : (0 : F →+ G) ∉ Ψ)
    {n : ℕ} (hn : 0 < n) :
    (∃ ℱ ⊆ kernelCoverSet Ψ n, ℱ.Finite ∧ ⋃ S ∈ ℱ, S = Set.univ) ↔
      ∃ Ψ₀ ⊆ Ψ, Ψ₀.Finite ∧ weightedDavenportConstant Ψ₀ ≤ (n : ℕ∞) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨ℱ, hℱsub, hℱfin, hℱcov⟩
    have hℱ_finite : Finite ℱ := hℱfin.to_subtype
    let η : ℱ → Fin n → F →+ G := fun S ↦ Classical.choose (mem_kernelCoverSet.mp (hℱsub S.2))
    have hη_spec : ∀ S : ℱ, (∀ i, η S i ∈ insert 0 Ψ) ∧ η S ≠ 0 ∧
        S.1 = ((indHom (η S)).ker : Set (Fin n → F)) :=
      fun S ↦ Classical.choose_spec (mem_kernelCoverSet.mp (hℱsub S.2))
    let Ψ₀ : Set (F →+ G) := (Set.range fun p : ℱ × Fin n ↦ η p.1 p.2) ∩ Ψ
    have hΨ₀_sub : Ψ₀ ⊆ Ψ := Set.inter_subset_right
    have hΨ₀_fin : Ψ₀.Finite := (Set.finite_range _).inter_of_left Ψ
    have h0' : (0 : F →+ G) ∉ Ψ₀ := fun hmem ↦ h0 (hΨ₀_sub hmem)
    refine ⟨Ψ₀, hΨ₀_sub, hΨ₀_fin, (weightedDavenportConstant_le_iff_kernelCover h0' hn).mpr ?_⟩
    rw [Set.eq_univ_iff_forall]
    intro x
    have hx_mem : x ∈ ⋃ S ∈ ℱ, S := by rw [hℱcov]; trivial
    obtain ⟨S, hSmem, hxS⟩ := Set.mem_iUnion₂.mp hx_mem
    let S' : ℱ := ⟨S, hSmem⟩
    refine Set.mem_iUnion₂.mpr ⟨((indHom (η S')).ker : Set (Fin n → F)), ?_, ?_⟩
    · refine mem_kernelCoverSet.mpr ⟨η S', fun i ↦ ?_, (hη_spec S').2.1, rfl⟩
      by_cases hzero : η S' i = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hzero)
      · refine Or.inr ⟨⟨(S', i), rfl⟩, ?_⟩
        exact (Set.mem_insert_iff.mp ((hη_spec S').1 i)).resolve_left hzero
    · exact (hη_spec S').2.2 ▸ hxS
  · rintro ⟨Ψ₀, hΨ₀sub, hΨ₀fin, hle⟩
    have h0' : (0 : F →+ G) ∉ Ψ₀ := fun hmem ↦ h0 (hΨ₀sub hmem)
    have hcov : ⋃ S ∈ kernelCoverSet Ψ₀ n, S = Set.univ :=
      (weightedDavenportConstant_le_iff_kernelCover h0' hn).mp hle
    refine ⟨kernelCoverSet Ψ₀ n, kernelCoverSet_mono hΨ₀sub n, ?_, hcov⟩
    let E : Set (Fin n → F →+ G) := {η | ∀ i, η i ∈ insert 0 Ψ₀}
    have hEfin : E.Finite := Set.Finite.pi' fun _ ↦ hΨ₀fin.insert 0
    refine (hEfin.image (fun η ↦ ((indHom η).ker : Set (Fin n → F)))).subset ?_
    intro S hS
    obtain ⟨η, hη, -, rfl⟩ := mem_kernelCoverSet.mp hS
    exact ⟨η, hη, rfl⟩

/-- **Repaired Proposition 4.4 (equality specialization)**: when $0 \notin \Psi$ and
$\mathrm{D}_{\Psi}(G) = n < \infty$, $\mathcal{K}_n(\Psi)$ admits a finite covering subcollection
if and only if there exists a finite subset $\Psi_0 \subseteq \Psi$ attaining
$\mathrm{D}_{\Psi_0}(G) = \mathrm{D}_{\Psi}(G)$. -/
theorem exists_finite_subcover_kernelCover_eq_iff_of_zero_not_mem {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} (h0 : (0 : F →+ G) ∉ Ψ)
    {n : ℕ} (hd : weightedDavenportConstant Ψ = (n : ℕ∞)) :
    (∃ ℱ ⊆ kernelCoverSet Ψ n, ℱ.Finite ∧ ⋃ S ∈ ℱ, S = Set.univ) ↔
      ∃ Ψ₀ ⊆ Ψ, Ψ₀.Finite ∧ weightedDavenportConstant Ψ₀ = weightedDavenportConstant Ψ := by
  have hn : 0 < n := Nat.one_le_cast.mp (hd ▸ one_le_weightedDavenportConstant Ψ)
  rw [exists_finite_subcover_kernelCover_iff_of_zero_not_mem h0 hn]
  refine exists_congr fun Ψ₀ ↦ and_congr_right fun hΨ₀sub ↦ and_congr_right fun _ ↦ ?_
  have hge : weightedDavenportConstant Ψ ≤ weightedDavenportConstant Ψ₀ :=
    weightedDavenportConstant_anti hΨ₀sub
  exact ⟨fun hle ↦ le_antisymm (hle.trans hd.symm.le) hge, fun heq ↦ heq ▸ hd.le⟩

end Prop44

/-! ### 3. Definition 4.5, Remark 4.6, and Proposition 4.8 -/

section KernelCoverCompactness

/-- **Definition 4.5**: $F^n$ is *$\Psi$-kernel-cover compact* (at level $n$) if every cover of
$F^n$ by members of $\mathcal{K}_n(\Psi)$ admits a finite subcover. -/
def IsKernelCoverCompact {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (Ψ : Set (F →+ G)) (n : ℕ) : Prop :=
  ∀ ℱ ⊆ kernelCoverSet Ψ n, ⋃ S ∈ ℱ, S = Set.univ →
    ∃ ℱ' ⊆ ℱ, ℱ'.Finite ∧ ⋃ S ∈ ℱ', S = Set.univ

theorem isKernelCoverCompact_def {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (Ψ : Set (F →+ G)) (n : ℕ) :
    IsKernelCoverCompact Ψ n =
      (∀ ℱ ⊆ kernelCoverSet Ψ n, ⋃ S ∈ ℱ, S = Set.univ →
        ∃ ℱ' ⊆ ℱ, ℱ'.Finite ∧ ⋃ S ∈ ℱ', S = Set.univ) := by rfl

theorem isKernelCoverCompact_iff {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {Ψ : Set (F →+ G)} {n : ℕ} :
    IsKernelCoverCompact Ψ n ↔
      ∀ ℱ ⊆ kernelCoverSet Ψ n, ⋃ S ∈ ℱ, S = Set.univ →
        ∃ ℱ' ⊆ ℱ, ℱ'.Finite ∧ ⋃ S ∈ ℱ', S = Set.univ := by rfl

/-- **Definition 4.5**: $F^n$ is *uniformly $\Psi$-kernel-cover compact* if for every subset
$X \subseteq F^n$, every cover of $X$ by members of $\mathcal{K}_n(\Psi)$ admits a finite subcover.
-/
def IsUniformlyKernelCoverCompact {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (Ψ : Set (F →+ G)) (n : ℕ) : Prop :=
  ∀ X : Set (Fin n → F), ∀ ℱ ⊆ kernelCoverSet Ψ n, X ⊆ ⋃ S ∈ ℱ, S →
    ∃ ℱ' ⊆ ℱ, ℱ'.Finite ∧ X ⊆ ⋃ S ∈ ℱ', S

theorem isUniformlyKernelCoverCompact_def {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (Ψ : Set (F →+ G)) (n : ℕ) :
    IsUniformlyKernelCoverCompact Ψ n =
      (∀ X : Set (Fin n → F), ∀ ℱ ⊆ kernelCoverSet Ψ n, X ⊆ ⋃ S ∈ ℱ, S →
        ∃ ℱ' ⊆ ℱ, ℱ'.Finite ∧ X ⊆ ⋃ S ∈ ℱ', S) := by rfl

theorem isUniformlyKernelCoverCompact_iff {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {Ψ : Set (F →+ G)} {n : ℕ} :
    IsUniformlyKernelCoverCompact Ψ n ↔
      ∀ X : Set (Fin n → F), ∀ ℱ ⊆ kernelCoverSet Ψ n, X ⊆ ⋃ S ∈ ℱ, S →
        ∃ ℱ' ⊆ ℱ, ℱ'.Finite ∧ X ⊆ ⋃ S ∈ ℱ', S := by rfl

/-- **Remark 4.6**: uniform $\Psi$-kernel-cover compactness implies $\Psi$-kernel-cover compactness.
-/
theorem IsUniformlyKernelCoverCompact.isKernelCoverCompact {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)} {n : ℕ}
    (h : IsUniformlyKernelCoverCompact Ψ n) : IsKernelCoverCompact Ψ n := by
  intro ℱ hℱsub hℱcov
  obtain ⟨ℱ', hℱ'sub, hℱ'fin, hℱ'cov⟩ :=
    h Set.univ ℱ hℱsub (Set.univ_subset_iff.mpr hℱcov)
  exact ⟨ℱ', hℱ'sub, hℱ'fin, Set.univ_subset_iff.mp hℱ'cov⟩

/-- The effective kernel $N_{\Psi} = \bigcap_{\psi \in \Psi} \ker(\psi)$ as an additive subgroup
of $F$. -/
def effectiveKernel {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (Ψ : Set (F →+ G)) : AddSubgroup F :=
  ⨅ ψ ∈ Ψ, ψ.ker

theorem effectiveKernel_def {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (Ψ : Set (F →+ G)) : effectiveKernel Ψ = ⨅ ψ ∈ Ψ, ψ.ker := by rfl

@[simp, grind =]
theorem mem_effectiveKernel {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {Ψ : Set (F →+ G)} {x : F} :
    x ∈ effectiveKernel Ψ ↔ ∀ ψ ∈ Ψ, ψ x = 0 := by
  simp [effectiveKernel_def, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

theorem effectiveKernel_le {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {Ψ : Set (F →+ G)} {ψ : F →+ G} (hψ : ψ ∈ Ψ) :
    effectiveKernel Ψ ≤ ψ.ker :=
  iInf₂_le ψ hψ

private lemma isUniformlyKernelCoverCompact_of_finite_quotient_effectiveKer_all {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)}
    (hfin : Finite (F ⧸ effectiveKernel Ψ)) (n : ℕ) :
    IsUniformlyKernelCoverCompact Ψ n := by
  classical
  have hfi_eff : (effectiveKernel Ψ).FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  let K : AddSubgroup (Fin n → F) :=
    ⨅ i : Fin n, (effectiveKernel Ψ).comap (Pi.evalAddMonoidHom (fun _ : Fin n ↦ F) i)
  have hfi_K : K.FiniteIndex :=
    AddSubgroup.finiteIndex_iInf fun i ↦ inferInstance
  have hfin_quot_K : Finite ((Fin n → F) ⧸ K) := AddSubgroup.finite_quotient_of_finiteIndex
  have hK_le : ∀ {S : Set (Fin n → F)}, S ∈ kernelCoverSet Ψ n →
      ∀ y ∈ K, y ∈ S := by
    intro S hS y hy
    obtain ⟨η, hη, -, rfl⟩ := mem_kernelCoverSet.mp hS
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, indHom_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hyi : y i ∈ effectiveKernel Ψ := by
      have hi := AddSubgroup.mem_iInf.mp hy i
      simpa using hi
    rcases Set.mem_insert_iff.mp (hη i) with h0 | hmem
    · simp [h0]
    · exact mem_effectiveKernel.mp hyi (η i) hmem
  intro X ℱ hℱsub hXcov
  let π : (Fin n → F) →+ (Fin n → F) ⧸ K := QuotientAddGroup.mk' K
  have hfin_img : Finite (↥(π '' X)) := Subtype.finite
  let b : ↥(π '' X) → (Fin n → F) := fun q ↦ Classical.choose q.2
  have hb_spec : ∀ q : ↥(π '' X), b q ∈ X ∧ π (b q) = q.1 :=
    fun q ↦ Classical.choose_spec q.2
  have hS_ex : ∀ q : ↥(π '' X), ∃ S, S ∈ ℱ ∧ b q ∈ S := fun q ↦ by
    obtain ⟨S, hS, hbq⟩ := Set.mem_iUnion₂.mp (hXcov (hb_spec q).1)
    exact ⟨S, hS, hbq⟩
  choose Smap hSmap_mem hSmap_bq using hS_ex
  refine ⟨Set.range Smap, Set.range_subset_iff.mpr hSmap_mem,
    Set.finite_range Smap, fun x hx ↦ ?_⟩
  let q : ↥(π '' X) := ⟨π x, x, hx, rfl⟩
  have hdiff_ker : x - b q ∈ K := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change π (x - b q) = 0
    rw [map_sub, (hb_spec q).2]
    simp [q]
  have hdiff_mem : x - b q ∈ Smap q :=
    hK_le (hℱsub (hSmap_mem q)) (x - b q) hdiff_ker
  obtain ⟨η, _, _, hSeq⟩ := mem_kernelCoverSet.mp (hℱsub (hSmap_mem q))
  have hx_mem_S : x ∈ Smap q := by
    rw [hSeq, SetLike.mem_coe] at hdiff_mem ⊢
    have hbq_mem : b q ∈ (indHom η).ker := by
      rw [← SetLike.mem_coe, ← hSeq]; exact hSmap_bq q
    have hsum := (indHom η).ker.add_mem hdiff_mem hbq_mem
    simpa [sub_add_cancel] using hsum
  exact Set.mem_iUnion₂.mpr ⟨Smap q, ⟨q, rfl⟩, hx_mem_S⟩

/-- **Proposition 4.8 (`prop:finite-effective-quotient`)**: if $\Psi \neq \varnothing$ and
$F / N_{\Psi}$ is finite (where $N_{\Psi} = \bigcap_{\psi \in \Psi} \ker(\psi)$), then
$\mathrm{D}_{\Psi}(G) < \infty$ and $F^n$ is uniformly $\Psi$-kernel-cover compact for every
$n \ge \mathrm{D}_{\Psi}(G)$. -/
theorem isUniformlyKernelCoverCompact_of_finite_quotient_effectiveKer {F G : Type*}
    [AddCommGroup F] [AddCommGroup G] {Ψ : Set (F →+ G)}
    (hΨne : Ψ.Nonempty) (hfin : Finite (F ⧸ effectiveKernel Ψ)) :
    weightedDavenportConstant Ψ < ⊤ ∧
      ∀ n : ℕ, weightedDavenportConstant Ψ ≤ (n : ℕ∞) →
        IsUniformlyKernelCoverCompact Ψ n := by
  obtain ⟨τ, hτ⟩ := hΨne
  have hfi_eff : (effectiveKernel Ψ).FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  have hfi_tau : τ.ker.FiniteIndex :=
    AddSubgroup.finiteIndex_of_le (effectiveKernel_le hτ)
  have hfin_tau : Finite (F ⧸ τ.ker) := AddSubgroup.finite_quotient_of_finiteIndex
  exact ⟨weightedDavenportConstant_lt_top_of_finite_quotient_ker hτ,
    fun n _ ↦ isUniformlyKernelCoverCompact_of_finite_quotient_effectiveKer_all hfin n⟩

end KernelCoverCompactness

end Papers.arxiv_2607_02132
