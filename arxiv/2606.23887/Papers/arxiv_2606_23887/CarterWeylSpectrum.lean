module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.Weights.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2606_23887.CarterWeylCorrespondence
public import TauCeti.Algebra.Lie.Weights.InvariantForm

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The Carter--Weyl Spectral Theorem, Pairing Corollary, and Lie Algebra Specialization

This module formalizes Theorem `\ref{Carter-Weyl-theorem}` (i) (the eigenvalue multiset
correspondence between `\sigma` and the Carter matrix `K`), Corollary `\ref{main-corollary}` (the
explicit pairing `\Lambda \cdot \xi_j` and right-eigenvector absolute value identity), and the
specialization to finite-dimensional simple complex Lie algebras via
`LieAlgebra.IsKilling.rootSystem` and `TauCeti.rootInvariantForm` from Section 2 of Martin T. Luu,
*Weyl orbit particles* (`arXiv:2606.23887`, `JPA-Toda-mathematics-revised.tex`).

## Main declarations

* `Papers.arxiv_2606_23887.weylGroupRootRep_isDiagonalizable`: finite-order Weyl group
  elements act diagonalizably on `M`.
* `Papers.arxiv_2606_23887.CarterRoots.carterWeyl_spectrum`: Theorem
  `\ref{Carter-Weyl-theorem}` (i) identifying the characteristic-polynomial eigenvalue multisets
  `S_\sigma = \{e^{i\theta_j}\}` and `S_K = \{2 - 2\cos(\theta_j / 2)\}` with
  `\theta_j \in (0, 2\pi) \subseteq [0, 2\pi)`.
* `Papers.arxiv_2606_23887.CarterRoots.carterWeyl_pairing`,
  `Papers.arxiv_2606_23887.CarterRoots.carterWeyl_pairing_scaled`: pairing identity
  `\Lambda \cdot \xi_j = c_j e^{-c_j i \theta / 4} \xi_j^2 x_j` of Corollary `\ref{main-corollary}`.
* `Papers.arxiv_2606_23887.CarterRoots.carterWeyl_rightEigenvector`,
  `Papers.arxiv_2606_23887.CarterRoots.weylOrbitValue_carterWeyl_scaled`: `‖\Lambda \cdot \xi_j‖`
  equals `‖y_j‖` for a right eigenvector `y` of `K`.
* `Papers.arxiv_2606_23887.lieAlgebra_carterWeyl_spectrum`,
  `Papers.arxiv_2606_23887.lieAlgebra_carterWeyl_eigenspaceEquiv`,
  `Papers.arxiv_2606_23887.lieAlgebra_carterWeyl_pairing_scaled`: specializations to any
  finite-dimensional simple complex Lie algebra with a Cartan subalgebra `H`.

## Source correspondence

* Theorem `\ref{Carter-Weyl-theorem}` (i) (`JPA-Toda-mathematics-revised.tex:127-136,240-265`):
  `weylGroupRootRep_isDiagonalizable`, `CarterRoots.carterWeyl_spectrum`,
  `lieAlgebra_carterWeyl_spectrum`.
* Corollary `\ref{main-corollary}` (`JPA-Toda-mathematics-revised.tex:275-290`):
  `CarterRoots.carterWeyl_pairing`, `CarterRoots.carterWeyl_rightEigenvector`,
  `CarterRoots.carterWeyl_pairing_scaled`, `CarterRoots.weylOrbitValue_carterWeyl_scaled`,
  `lieAlgebra_carterWeyl_pairing_scaled`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open Complex Matrix Polynomial RootPairing Submodule
open scoped Matrix

/-! ### 1. Diagonalizability and Theorem 1(i) -/

section SpectralCorrespondence

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N}

private lemma multiset_count_eq_card_filter {α : Type*} [DecidableEq α]
    (m : Multiset α) (a : α) :
    (m.filter (fun b ↦ a = b)).card = m.count a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    by_cases h : a = x
    · subst h; simp [ih]
    · simp [h, ih]

/-- Any Weyl group element `\sigma` acts diagonalizably on `M` over `ℂ` because `P.weylGroup`
is finite and `X^k - 1` is separable over `ℂ` (`JPA-Toda-mathematics-revised.tex:240`). -/
theorem weylGroupRootRep_isDiagonalizable [Finite ι] [P.IsRootSystem]
    (σ : P.weylGroup) : Module.End.IsDiagonalizable (P.weylGroupRootRep σ) := by
  have : Finite P.weylGroup := RootPairing.finite_weylGroup (P := P)
  let k : ℕ := orderOf σ
  have hk0 : 0 < k := orderOf_pos σ
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hsep : Separable (X ^ k - C (1 : ℂ)) :=
    Polynomial.separable_X_pow_sub_C (1 : ℂ) hkC one_ne_zero
  have hsp : (X ^ k - C (1 : ℂ)).Splits := IsAlgClosed.splits _
  have haeval : Polynomial.aeval (P.weylGroupRootRep σ) (X ^ k - C (1 : ℂ)) = 0 := by
    rw [map_sub, map_pow, aeval_C, aeval_X, ← map_pow, pow_orderOf_eq_one, map_one,
      Algebra.algebraMap_eq_smul_one, one_smul, sub_self]
  exact Module.End.isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsep.squarefree hsp haeval

/-- Representative angle `\theta \in [0, 2\pi)` of a complex number `z`, returning `z.arg` when
nonnegative and `z.arg + 2\pi` when negative. -/
noncomputable def angleOfUnit (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

theorem angleOfUnit_mem_Ico (z : ℂ) : angleOfUnit z ∈ Set.Ico 0 (2 * Real.pi) := by
  unfold angleOfUnit
  have hlt := Complex.neg_pi_lt_arg z
  have hle := Complex.arg_le_pi z
  have hpi : 0 < Real.pi := Real.pi_pos
  split_ifs with h <;> constructor <;> linarith

theorem angleOfUnit_mem_Ioo {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    angleOfUnit z ∈ Set.Ioo 0 (2 * Real.pi) := by
  unfold angleOfUnit
  have hlt := Complex.neg_pi_lt_arg z
  have hle := Complex.arg_le_pi z
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg0 : z.arg ≠ 0 := by
    intro ha
    apply hz1
    have hmul := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, ha] at hmul
    simpa using hmul.symm
  split_ifs with h
  · constructor <;> [exact lt_of_le_of_ne h harg0.symm; linarith]
  · push Not at h
    constructor <;> linarith

theorem exp_angleOfUnit_mul_I {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((angleOfUnit z : ℂ) * Complex.I) = z := by
  have hmul := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at hmul
  unfold angleOfUnit
  split_ifs with h
  · exact hmul
  · have h2pi : Complex.exp ((2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
      have hexp : ((2 * (Real.pi : ℂ)) * Complex.I) =
          (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by ring
      rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
      norm_num
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul, Complex.exp_add,
      h2pi, mul_one]
    exact hmul

theorem angleOfUnit_cos_half_injOn :
    Set.InjOn (fun z : ℂ ↦ (2 - 2 * (Real.cos (angleOfUnit z / 2) : ℂ)))
      {z : ℂ | ‖z‖ = 1 ∧ z ≠ 1} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have ha₁ := angleOfUnit_mem_Ioo hz₁.1 hz₁.2
  have ha₂ := angleOfUnit_mem_Ioo hz₂.1 hz₂.2
  have hcos : Real.cos (angleOfUnit z₁ / 2) = Real.cos (angleOfUnit z₂ / 2) := by
    have hc : (Real.cos (angleOfUnit z₁ / 2) : ℂ) = (Real.cos (angleOfUnit z₂ / 2) : ℂ) := by
      linear_combination -(hEq / 2)
    exact Complex.ofReal_injective hc
  have hm₁ : angleOfUnit z₁ / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [ha₁.1], by linarith [ha₁.2]⟩
  have hm₂ : angleOfUnit z₂ / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [ha₂.1], by linarith [ha₂.2]⟩
  have hdiv : angleOfUnit z₁ / 2 = angleOfUnit z₂ / 2 :=
    Real.strictAntiOn_cos.injOn hm₁ hm₂ hcos
  have ha : angleOfUnit z₁ = angleOfUnit z₂ := by linarith
  rw [← exp_angleOfUnit_mul_I hz₁.1, ← exp_angleOfUnit_mul_I hz₂.1, ha]

namespace CarterRoots

/-- **Carter--Weyl correspondence (i)**: when `l(\sigma) = r`, there exist angles
`\theta_1, \dots, \theta_r \in [0, 2\pi)` such that the eigenvalue multisets (with algebraic
multiplicity) of `\sigma` and the Carter matrix `K` are
`S_\sigma = \{e^{i\theta_1}, \dots, e^{i\theta_r}\}` and
`S_K = \{2 - 2\cos(\theta_1/2), \dots, 2 - 2\cos(\theta_r/2)\}`
(`JPA-Toda-mathematics-revised.tex:127-136,240-265`). -/
theorem carterWeyl_spectrum [Finite ι] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] {σ : P.weylGroup} (cr : CarterRoots P σ)
    (hfull : weylReflectionLength P σ = Module.finrank ℂ M) :
    ∃ θ : Fin (Module.finrank ℂ M) → ℝ,
      (∀ j, θ j ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (@LinearMap.charpoly ℂ M _ _ _ _
        (have : Module.Finite ℂ (Submodule.span ℂ (Set.range P.root)) :=
          Module.Finite.span_of_finite ℂ (Set.finite_range P.root)
        LinearMap.finiteDimensional_of_surjective (Submodule.span ℂ (Set.range P.root)).subtype
          (by simp [RootPairing.IsRootSystem.span_root_eq_top]))
        (P.weylGroupRootRep σ)).roots =
        Finset.univ.val.map (fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)) ∧
      cr.carterMatrix.charpoly.roots =
        Finset.univ.val.map (fun j ↦ 2 - 2 * (Real.cos (θ j / 2) : ℂ)) := by
  classical
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range P.root)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range P.root)
  have : FiniteDimensional ℂ M :=
    LinearMap.finiteDimensional_of_surjective (Submodule.span ℂ (Set.range P.root)).subtype
      (by simp [RootPairing.IsRootSystem.span_root_eq_top])
  have : Finite P.weylGroup := RootPairing.finite_weylGroup (P := P)
  let f : Module.End ℂ M := P.weylGroupRootRep σ
  let g : Module.End ℂ (Fin (Module.finrank ℂ M) → ℂ) := cr.carterMatrixᵀ.toLin'
  have hf_diag : Module.End.IsDiagonalizable f := weylGroupRootRep_isDiagonalizable σ
  have hf_ss : f.IsFinitelySemisimple := hf_diag.isSemisimple.isFinitelySemisimple
  have hf_sp : f.charpoly.Splits := IsAlgClosed.splits _
  have hg_sp : g.charpoly.Splits := IsAlgClosed.splits _
  have hf_card : f.charpoly.roots.card = Module.finrank ℂ M := by
    rw [← hf_sp.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  have hg_card : g.charpoly.roots.card = Module.finrank ℂ M := by
    rw [← hg_sp.natDegree_eq_card_roots, LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hnorm_ne_one : ∀ μ ∈ f.charpoly.roots, ‖μ‖ = 1 ∧ μ ≠ 1 := by
    intro μ hμ
    have hmult : 0 < f.charpoly.rootMultiplicity μ := by
      rwa [← Polynomial.count_roots, Multiset.count_pos]
    rw [hf_ss.rootMultiplicity_charpoly μ] at hmult
    have hbot : f.eigenspace μ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hmult
      omega
    obtain ⟨v, hv_mem, hv0⟩ := (Submodule.ne_bot_iff _).mp hbot
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hk_pow : (f ^ orderOf σ) v = v := by
      have : f ^ orderOf σ = 1 := by
        dsimp [f]
        rw [← map_pow, pow_orderOf_eq_one, map_one]
      rw [this, one_apply_eq_self]
    have hpow_eig : ∀ m : ℕ, (f ^ m) v = μ ^ m • v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv_mem, smul_smul, pow_succ]
    rw [hpow_eig] at hk_pow
    have hμk : μ ^ orderOf σ = 1 := by
      have hsub : (μ ^ orderOf σ - 1) • v = 0 := by
        rw [sub_smul, one_smul, hk_pow, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)
    have hnorm : ‖μ‖ = 1 := by
      have h1 : ‖μ‖ ^ orderOf σ = 1 ^ orderOf σ := by
        rw [← norm_pow, hμk, norm_one, one_pow]
      have hpos : 0 < orderOf σ := orderOf_pos σ
      exact (pow_left_inj₀ (norm_nonneg μ) zero_le_one hpos.ne').mp h1
    have hne1 : μ ≠ 1 := by
      rintro rfl
      exact hbot (one_notMem_eigenspace_of_weylReflectionLength_eq P hfull)
    exact ⟨hnorm, hne1⟩
  let φ : ℂ → ℂ := fun μ ↦ 2 - 2 * (Real.cos (angleOfUnit μ / 2) : ℂ)
  have hle : f.charpoly.roots.map φ ≤ g.charpoly.roots := by
    rw [Multiset.le_iff_count]
    intro c
    by_cases hc : c ∈ f.charpoly.roots.map φ
    · rw [Multiset.mem_map] at hc
      obtain ⟨μ₀, hμ₀, rfl⟩ := hc
      have hμ₀_unit := hnorm_ne_one μ₀ hμ₀
      have hcount_eq : (f.charpoly.roots.map φ).count (φ μ₀) = f.charpoly.roots.count μ₀ := by
        rw [Multiset.count_map]
        have hfil : Multiset.filter (fun μ ↦ φ μ₀ = φ μ) f.charpoly.roots =
            Multiset.filter (fun μ ↦ μ₀ = μ) f.charpoly.roots := by
          refine Multiset.filter_congr fun μ hμ ↦ ?_
          have hμ_unit := hnorm_ne_one μ hμ
          exact ⟨fun hφ ↦ (angleOfUnit_cos_half_injOn hμ_unit hμ₀_unit hφ.symm).symm,
            fun h ↦ by subst h; rfl⟩
        rw [hfil, multiset_count_eq_card_filter]
      rw [hcount_eq, Polynomial.count_roots, hf_ss.rootMultiplicity_charpoly μ₀]
      have heq_dim : Module.finrank ℂ (f.eigenspace μ₀) =
          Module.finrank ℂ (g.eigenspace (φ μ₀)) := by
        have hμ₀_exp : Complex.exp ((angleOfUnit μ₀ : ℂ) * Complex.I) = μ₀ :=
          exp_angleOfUnit_mul_I hμ₀_unit.1
        have heq := (cr.carterWeyl_eigenspaceEquiv hfull (angleOfUnit μ₀)).symm.finrank_eq
        dsimp [φ, f, g] at heq ⊢
        rwa [hμ₀_exp] at heq
      rw [heq_dim, Polynomial.count_roots]
      exact LinearMap.finrank_eigenspace_le g (φ μ₀)
    · rw [Multiset.count_eq_zero.mpr hc]
      exact Nat.zero_le _
  have hmap_eq : f.charpoly.roots.map φ = g.charpoly.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [Multiset.card_map, hf_card, hg_card])
  have hlen : f.charpoly.roots.toList.length = Module.finrank ℂ M := by
    rw [Multiset.length_toList, hf_card]
  let θ : Fin (Module.finrank ℂ M) → ℝ := fun j ↦
    angleOfUnit (f.charpoly.roots.toList[j.1]'(hlen.symm ▸ j.2))
  have hθ_mem : ∀ j, θ j ∈ Set.Ico 0 (2 * Real.pi) := fun j ↦ angleOfUnit_mem_Ico _
  have hlist : List.ofFn (fun j : Fin (Module.finrank ℂ M) ↦
      f.charpoly.roots.toList[j.1]'(hlen.symm ▸ j.2)) = f.charpoly.roots.toList := by
    refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_
    simp
  have hmult : Finset.univ.val.map (fun j : Fin (Module.finrank ℂ M) ↦
      f.charpoly.roots.toList[j.1]'(hlen.symm ▸ j.2)) = f.charpoly.roots := by
    have hfin : (Finset.univ : Finset (Fin (Module.finrank ℂ M))).val =
        (List.finRange (Module.finrank ℂ M) : Multiset _) := rfl
    rw [hfin, Multiset.map_coe, ← List.ofFn_eq_map, hlist, Multiset.coe_toList]
  have hσ_eq : f.charpoly.roots =
      Finset.univ.val.map (fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)) := by
    rw [← hmult]
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    have hj_mem : f.charpoly.roots.toList[j.1]'(hlen.symm ▸ j.2) ∈ f.charpoly.roots := by
      rw [← Multiset.mem_toList]
      exact List.getElem_mem _
    exact (exp_angleOfUnit_mul_I (hnorm_ne_one _ hj_mem).1).symm
  have hK_charpoly : g.charpoly = cr.carterMatrix.charpoly := by
    dsimp [g]
    rw [Matrix.charpoly_toLin', Matrix.charpoly_transpose]
  have hK_eq : cr.carterMatrix.charpoly.roots =
      Finset.univ.val.map (fun j ↦ 2 - 2 * (Real.cos (θ j / 2) : ℂ)) := by
    rw [← hK_charpoly, ← hmap_eq, ← hmult, Multiset.map_map]
    rfl
  exact ⟨θ, hθ_mem, hσ_eq, hK_eq⟩

end CarterRoots

end SpectralCorrespondence

/-! ### 2. Corollary 1: Pairing and Right Eigenvectors -/

section PairingCorollary

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} {σ : P.weylGroup}

namespace CarterRoots

/-- Pairing identity from Corollary `\ref{main-corollary}` before scaling: for any left
`(2 - 2\cos(\theta/2))`-eigenvector `x` of `K` and `\Lambda = \mathrm{carterWeylFun}\,\theta\,x`,
`B(\Lambda, \xi_k) = i\sin(\theta/2) \cdot c_k e^{-c_k i \theta / 4} B(\xi_k, \xi_k) x_k`
(`JPA-Toda-mathematics-revised.tex:282-287`). -/
theorem carterWeyl_pairing (cr : CarterRoots P σ) (B : P.InvariantForm) (θ : ℝ)
    {x : Fin (Module.finrank ℂ M) → ℂ}
    (hx : x ᵥ* cr.carterMatrix = (2 - 2 * (Real.cos (θ / 2) : ℂ)) • x)
    (k : Fin (Module.finrank ℂ M)) :
    B.form (cr.carterWeylFun θ x) (P.root (cr.idx k)) =
      (Complex.I * (Real.sin (θ / 2) : ℂ)) * cr.sign k *
        Complex.exp (-(cr.sign k * ((θ : ℂ) / 4) * Complex.I)) *
        B.form (P.root (cr.idx k)) (P.root (cr.idx k)) * x k := by
  classical
  set t : ℂ := Complex.exp (((θ : ℂ) / 4) * Complex.I)
  have ht0 : t ≠ 0 := Complex.exp_ne_zero _
  have ht_inv : Complex.exp (-(((θ : ℂ) / 4) * Complex.I)) = t⁻¹ := Complex.exp_neg _
  have hcos : t ^ 2 + t⁻¹ ^ 2 = 2 * (Real.cos (θ / 2) : ℂ) := by
    have h2 : t ^ 2 = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hm2 : t⁻¹ ^ 2 = Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
      rw [← ht_inv, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, hm2, Complex.exp_mul_I, exp_neg_mul_I_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hisin : Complex.I * (Real.sin (θ / 2) : ℂ) = (t ^ 2 - t⁻¹ ^ 2) / 2 := by
    have h2 : t ^ 2 = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hm2 : t⁻¹ ^ 2 = Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
      rw [← ht_inv, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, hm2, Complex.exp_mul_I, exp_neg_mul_I_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [carterWeylFun_apply, map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (Module.finrank ℂ M) ↦ cr.isPlus j != cr.isPlus k)]
  have hsame : (∑ j : Fin (Module.finrank ℂ M) with ¬(cr.isPlus j != cr.isPlus k),
      x j * Complex.exp (cr.sign j * ((θ : ℂ) / 4) * Complex.I) *
        B.form (P.root (cr.idx j)) (P.root (cr.idx k))) =
      x k * Complex.exp (cr.sign k * ((θ : ℂ) / 4) * Complex.I) *
        B.form (P.root (cr.idx k)) (P.root (cr.idx k)) := by
    rw [Finset.sum_eq_single k]
    · intro j hj hjk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne, ne_eq, not_not] at hj
      have hpair0 : P.pairing (cr.idx j) (cr.idx k) = 0 := cr.ortho_of_eq hjk hj
      have htwo := B.two_mul_apply_root_root (cr.idx j) (cr.idx k)
      rw [hpair0, zero_mul] at htwo
      have hB0 : B.form (P.root (cr.idx j)) (P.root (cr.idx k)) = 0 := by
        exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
      rw [hB0, mul_zero]
    · intro hk'
      simp at hk'
  have hopp : (∑ j : Fin (Module.finrank ℂ M) with cr.isPlus j != cr.isPlus k,
      x j * Complex.exp (cr.sign j * ((θ : ℂ) / 4) * Complex.I) *
        B.form (P.root (cr.idx j)) (P.root (cr.idx k))) =
      Complex.exp (-(cr.sign k * ((θ : ℂ) / 4) * Complex.I)) *
        (B.form (P.root (cr.idx k)) (P.root (cr.idx k)) / 2) *
        (-(2 * (Real.cos (θ / 2) : ℂ)) * x k) := by
    have hopp_sum := cr.sum_mul_carterMatrix_of_ne_sign x k
    rw [hx, Pi.smul_apply, smul_eq_mul] at hopp_sum
    have hcos_sub : (2 - 2 * (Real.cos (θ / 2) : ℂ)) * x k - 2 * x k =
        -(2 * (Real.cos (θ / 2) : ℂ)) * x k := by ring
    rw [hcos_sub] at hopp_sum
    rw [← hopp_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne, ne_eq] at hj
    have hsign_opp : cr.sign j = -cr.sign k := by
      cases hjc : cr.isPlus j <;> cases hkc : cr.isPlus k <;> simp_all
    have htwo := B.two_mul_apply_root_root (cr.idx j) (cr.idx k)
    have hB : B.form (P.root (cr.idx j)) (P.root (cr.idx k)) =
        cr.carterMatrix j k * B.form (P.root (cr.idx k)) (P.root (cr.idx k)) / 2 := by
      rw [carterMatrix_apply, ← htwo]
      ring
    rw [hB, hsign_opp]
    simp only [neg_mul]
    ring
  rw [hsame, hopp, hisin]
  by_cases hk : cr.isPlus k = true
  · have hsp : cr.sign k = 1 := cr.sign_pos hk
    have hexp_pos : Complex.exp (cr.sign k * ((θ : ℂ) / 4) * Complex.I) = t := by
      rw [hsp, one_mul]
    have hexp_neg : Complex.exp (-(cr.sign k * ((θ : ℂ) / 4) * Complex.I)) = t⁻¹ := by
      rw [hsp, one_mul, ht_inv]
    rw [hexp_pos, hexp_neg, hsp, ← hcos]
    field_simp
    ring
  · have hkf : cr.isPlus k = false := Bool.eq_false_iff.mpr hk
    have hsn : cr.sign k = -1 := cr.sign_neg hkf
    have hexp_pos : Complex.exp (cr.sign k * ((θ : ℂ) / 4) * Complex.I) = t⁻¹ := by
      rw [hsn, neg_one_mul, neg_mul, ht_inv]
    have hexp_neg : Complex.exp (-(cr.sign k * ((θ : ℂ) / 4) * Complex.I)) = t := by
      rw [hsn, neg_one_mul, neg_mul, neg_neg]
    rw [hexp_pos, hexp_neg, hsn, ← hcos]
    field_simp
    ring

/-- Symmetrizability of the Carter matrix `K`: if `x` is a left `\mu`-eigenvector of `K`, then
`y_j = B(\xi_j, \xi_j) x_j` is a right `\mu`-eigenvector of `K`
(`JPA-Toda-mathematics-revised.tex:288-290`). -/
theorem carterWeyl_rightEigenvector (cr : CarterRoots P σ) (B : P.InvariantForm)
    {x : Fin (Module.finrank ℂ M) → ℂ} {μ : ℂ} (hx : x ᵥ* cr.carterMatrix = μ • x) :
    cr.carterMatrix *ᵥ (fun j ↦ B.form (P.root (cr.idx j)) (P.root (cr.idx j)) * x j) =
      μ • (fun j ↦ B.form (P.root (cr.idx j)) (P.root (cr.idx j)) * x j) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hcol := congrFun hx k
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
  have hsum : (∑ j : Fin (Module.finrank ℂ M),
      cr.carterMatrix k j * (B.form (P.root (cr.idx j)) (P.root (cr.idx j)) * x j)) =
      B.form (P.root (cr.idx k)) (P.root (cr.idx k)) *
        ∑ j : Fin (Module.finrank ℂ M), x j * cr.carterMatrix j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := B.two_mul_apply_root_root (cr.idx k) (cr.idx j)
    have h2 := B.two_mul_apply_root_root (cr.idx j) (cr.idx k)
    have hB_symm : B.form (P.root (cr.idx j)) (P.root (cr.idx k)) =
        B.form (P.root (cr.idx k)) (P.root (cr.idx j)) := by
      simpa using B.symm.eq (P.root (cr.idx j)) (P.root (cr.idx k))
    rw [hB_symm] at h2
    have hsymm : cr.carterMatrix k j * B.form (P.root (cr.idx j)) (P.root (cr.idx j)) =
        B.form (P.root (cr.idx k)) (P.root (cr.idx k)) * cr.carterMatrix j k := by
      simp only [carterMatrix_apply]
      rw [← h1, mul_comm (B.form (P.root (cr.idx k)) (P.root (cr.idx k))), ← h2]
    calc
      cr.carterMatrix k j * (B.form (P.root (cr.idx j)) (P.root (cr.idx j)) * x j)
          = (cr.carterMatrix k j * B.form (P.root (cr.idx j)) (P.root (cr.idx j))) * x j := by ring
      _ = (B.form (P.root (cr.idx k)) (P.root (cr.idx k)) * cr.carterMatrix j k) * x j := by
          rw [hsymm]
      _ = B.form (P.root (cr.idx k)) (P.root (cr.idx k)) * (x j * cr.carterMatrix j k) := by ring
  rw [hsum, hcol]
  ring

/-- Scaled **Corollary `\ref{main-corollary}`**: when `\sin(\theta/2) \ne 0`, scaling `\Lambda`
by `(i \sin(\theta/2))⁻¹` gives
`\Lambda \cdot \xi_k = c_k e^{-c_k i \theta / 4} \xi_k^2 x_k`
(`JPA-Toda-mathematics-revised.tex:278`). -/
theorem carterWeyl_pairing_scaled (cr : CarterRoots P σ) (B : P.InvariantForm) {θ : ℝ}
    (hsin : Real.sin (θ / 2) ≠ 0) {x : Fin (Module.finrank ℂ M) → ℂ}
    (hx : x ᵥ* cr.carterMatrix = (2 - 2 * (Real.cos (θ / 2) : ℂ)) • x)
    (k : Fin (Module.finrank ℂ M)) :
    B.form ((Complex.I * (Real.sin (θ / 2) : ℂ))⁻¹ • cr.carterWeylFun θ x)
        (P.root (cr.idx k)) =
      cr.sign k * Complex.exp (-(cr.sign k * ((θ : ℂ) / 4) * Complex.I)) *
        B.form (P.root (cr.idx k)) (P.root (cr.idx k)) * x k := by
  have hsinC : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [B.form.map_smul, LinearMap.smul_apply, smul_eq_mul, cr.carterWeyl_pairing B θ hx k]
  field_simp [hsinC]

/-- Corollary `\ref{main-corollary}` norm identity: the Weyl-orbit values of the scaled
eigenvector along Carter roots equal the absolute values `‖\xi_k^2 x_k‖` of the right
eigenvector of `K` (`JPA-Toda-mathematics-revised.tex:279-280,288-290`). -/
theorem weylOrbitValue_carterWeyl_scaled (cr : CarterRoots P σ) (B : P.InvariantForm) {θ : ℝ}
    (hsin : Real.sin (θ / 2) ≠ 0) {x : Fin (Module.finrank ℂ M) → ℂ}
    (hx : x ᵥ* cr.carterMatrix = (2 - 2 * (Real.cos (θ / 2) : ℂ)) • x)
    (k : Fin (Module.finrank ℂ M)) :
    weylOrbitValue B ((Complex.I * (Real.sin (θ / 2) : ℂ))⁻¹ • cr.carterWeylFun θ x)
        (cr.idx k) =
      ‖B.form (P.root (cr.idx k)) (P.root (cr.idx k)) * x k‖ := by
  rw [weylOrbitValue_def, cr.carterWeyl_pairing_scaled B hsin hx k]
  have hnorm_sign : ‖cr.sign k‖ = 1 := by
    cases hk : cr.isPlus k
    · rw [cr.sign_neg hk, norm_neg, norm_one]
    · rw [cr.sign_pos hk, norm_one]
  have hnorm_exp : ‖Complex.exp (-(cr.sign k * ((θ : ℂ) / 4) * Complex.I))‖ = 1 := by
    have hre : -(cr.sign k * ((θ : ℂ) / 4) * Complex.I) =
        (((-(if cr.isPlus k then (1 : ℝ) else -1) * (θ / 4)) : ℝ) : ℂ) * Complex.I := by
      rw [cr.sign_def]
      split_ifs <;> push_cast <;> ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]
  rw [mul_assoc (cr.sign k * Complex.exp _), Complex.norm_mul, Complex.norm_mul,
    hnorm_sign, hnorm_exp, mul_one, one_mul]

end CarterRoots

end PairingCorollary

/-! ### 3. Specialization to Simple Finite-Dimensional Complex Lie Algebras -/

section LieAlgebraSpecialization

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
  [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

/-- Theorem `\ref{Carter-Weyl-theorem}` (i) specialized to a Cartan subalgebra `H` of a simple
finite-dimensional complex Lie algebra `L` (`JPA-Toda-mathematics-revised.tex:127-136`). -/
theorem lieAlgebra_carterWeyl_spectrum
    {σ : (LieAlgebra.IsKilling.rootSystem H).weylGroup}
    (cr : CarterRoots (LieAlgebra.IsKilling.rootSystem H) σ)
    (hfull : weylReflectionLength (LieAlgebra.IsKilling.rootSystem H) σ =
      Module.finrank ℂ (Module.Dual ℂ H)) :
    ∃ θ : Fin (Module.finrank ℂ (Module.Dual ℂ H)) → ℝ,
      (∀ j, θ j ∈ Set.Ico 0 (2 * Real.pi)) ∧
      ((LieAlgebra.IsKilling.rootSystem H).weylGroupRootRep σ).charpoly.roots =
        Finset.univ.val.map (fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)) ∧
      cr.carterMatrix.charpoly.roots =
        Finset.univ.val.map (fun j ↦ 2 - 2 * (Real.cos (θ j / 2) : ℂ)) :=
  cr.carterWeyl_spectrum hfull

/-- Theorem `\ref{Carter-Weyl-theorem}` (ii) specialized to `LieAlgebra.IsKilling.rootSystem H`
(`JPA-Toda-mathematics-revised.tex:137-140`). -/
noncomputable def lieAlgebra_carterWeyl_eigenspaceEquiv
    {σ : (LieAlgebra.IsKilling.rootSystem H).weylGroup}
    (cr : CarterRoots (LieAlgebra.IsKilling.rootSystem H) σ)
    (hfull : weylReflectionLength (LieAlgebra.IsKilling.rootSystem H) σ =
      Module.finrank ℂ (Module.Dual ℂ H))
    (θ : ℝ) :
    Module.End.eigenspace (cr.carterMatrixᵀ.toLin') (2 - 2 * (Real.cos (θ / 2) : ℂ)) ≃ₗ[ℂ]
      Module.End.eigenspace ((LieAlgebra.IsKilling.rootSystem H).weylGroupRootRep σ)
        (Complex.exp ((θ : ℂ) * Complex.I)) :=
  cr.carterWeyl_eigenspaceEquiv hfull θ

/-- Weyl-orbit value via `TauCeti.rootInvariantForm` equals the norm of the restricted Killing
form `traceForm ℂ H L` on `H` under `cartanEquivDual H`
(`JPA-Toda-mathematics-revised.tex:105-110`). -/
theorem weylOrbitValue_lieAlgebra_eq_norm_traceForm
    (lam : Module.Dual ℂ H) (γ : H.root) :
    weylOrbitValue (TauCeti.rootInvariantForm (H := H)) lam γ =
      ‖LieModule.traceForm ℂ H L
        ((LieAlgebra.IsKilling.cartanEquivDual H).symm lam)
        ((LieAlgebra.IsKilling.cartanEquivDual H).symm (γ.1 : Module.Dual ℂ H))‖ := by
  rw [weylOrbitValue_def, TauCeti.rootInvariantForm_form,
    LieAlgebra.IsKilling.rootSystem_root_apply, TauCeti.invForm_apply_apply_eq_traceForm]

/-- Corollary `\ref{main-corollary}` specialized to `LieAlgebra.IsKilling.rootSystem H` and the
Killing form `TauCeti.rootInvariantForm` (`JPA-Toda-mathematics-revised.tex:275-280`). -/
theorem lieAlgebra_carterWeyl_pairing_scaled
    {σ : (LieAlgebra.IsKilling.rootSystem H).weylGroup}
    (cr : CarterRoots (LieAlgebra.IsKilling.rootSystem H) σ) {θ : ℝ}
    (hsin : Real.sin (θ / 2) ≠ 0)
    {x : Fin (Module.finrank ℂ (Module.Dual ℂ H)) → ℂ}
    (hx : x ᵥ* cr.carterMatrix = (2 - 2 * (Real.cos (θ / 2) : ℂ)) • x)
    (k : Fin (Module.finrank ℂ (Module.Dual ℂ H))) :
    weylOrbitValue (TauCeti.rootInvariantForm (H := H))
        ((Complex.I * (Real.sin (θ / 2) : ℂ))⁻¹ • cr.carterWeylFun θ x) (cr.idx k) =
      ‖TauCeti.invForm ((LieAlgebra.IsKilling.rootSystem H).root (cr.idx k))
          ((LieAlgebra.IsKilling.rootSystem H).root (cr.idx k)) * x k‖ := by
  simpa [TauCeti.rootInvariantForm_form] using
    cr.weylOrbitValue_carterWeyl_scaled (TauCeti.rootInvariantForm (H := H)) hsin hx k

end LieAlgebraSpecialization

end Papers.arxiv_2606_23887
