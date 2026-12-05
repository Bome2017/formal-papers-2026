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

public import PaperLib.GroupTheory.Coxeter.AbsoluteOrder
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.RootSystem.BaseChange
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.UniqueScale
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Weyl-Orbit Values and Carter's Reflection Length Identities

This module formalizes Question `\ref{main-question}` (Weyl-orbit value invariance) and the
reflection-length prerequisites (Carter's Lemmas 2 and 3,
`l(\sigma) = \dim \mathrm{im}(\sigma - 1)`, and `1 \notin \mathrm{Spec}(\sigma)` when
`l(\sigma) = r`) from Section 2 of Martin T. Luu,
*Weyl orbit particles* (`arXiv:2606.23887`, `JPA-Toda-mathematics-revised.tex`).

## Main declarations

* `Papers.arxiv_2606_23887.weylOrbitValue`: the Weyl-orbit value `‖B(\Lambda, \gamma)‖`.
* `Papers.arxiv_2606_23887.weylOrbitValue_weylGroupToPerm_smul`: invariance of Weyl-orbit
  values along cyclic `⟨\sigma⟩`-orbits when `‖\mu‖ = 1`.
* `Papers.arxiv_2606_23887.weylOrbitValue_conj`: invariance of Weyl-orbit values under Weyl
  conjugation `\sigma \mapsto u \sigma u^{-1}`.
* `Papers.arxiv_2606_23887.weylReflectionLength`: Carter's reflection length `l(\sigma)` on
  `P.weylGroup`.
* `Papers.arxiv_2606_23887.weylReflectionLength_eq_coxeter`: identification of
  `weylReflectionLength` with `CoxeterSystem.reflectionLength` for any base `b`.
* `Papers.arxiv_2606_23887.weylReflectionLength_eq_finrank_range`: Carter's Lemma 2 proving
  `l(\sigma) = \mathrm{finrank}(\mathrm{range}(\sigma - 1))`.
* `Papers.arxiv_2606_23887.one_notMem_eigenspace_of_weylReflectionLength_eq`: when
  `l(\sigma) = r`, `1` is not an eigenvalue of `\sigma`.
* `Papers.arxiv_2606_23887.linearIndependent_of_listProd_ofIdx_eq`: Carter's Lemma 3 proving
  that minimal-length reflection factors of a full-rank element are linearly independent.

## Source correspondence

* `\label{main-question}` (`JPA-Toda-mathematics-revised.tex:107-112`): `weylOrbitValue`,
  `weylOrbitValue_weylGroupToPerm_smul`, `weylOrbitValue_conj`.
* `l(\sigma) \le r` (`JPA-Toda-mathematics-revised.tex:117-118`):
  `weylReflectionLength_le_finrank`.
* Carter Lemma 2, Lemma 3, and `1 \notin \mathrm{Spec}(\sigma)`
  (`JPA-Toda-mathematics-revised.tex:124,264`):
  `weylReflectionLength_eq_finrank_range`, `linearIndependent_of_listProd_ofIdx_eq`,
  `one_notMem_eigenspace_of_weylReflectionLength_eq`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open RootPairing Submodule

/-! ### 1. Weyl-Orbit Values and Orbit / Conjugacy Invariance -/

section WeylOrbitValues

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N}

/-- The **Weyl-orbit value** `‖B(\Lambda, \alpha_i)‖` of a vector `\Lambda \in M` against a root
`\alpha_i` with respect to a Weyl-invariant bilinear form `B`. -/
noncomputable def weylOrbitValue (B : P.InvariantForm) (lam : M) (i : ι) : ℝ :=
  ‖B.form lam (P.root i)‖

theorem weylOrbitValue_def (B : P.InvariantForm) (lam : M) (i : ι) :
    weylOrbitValue B lam i = ‖B.form lam (P.root i)‖ := rfl

/-- If `\Lambda` is a `\mu`-eigenvector of `\sigma` with `‖\mu‖ = 1` (e.g. `\mu = e^{i\theta}`),
then the Weyl-orbit value `‖B(\Lambda, \sigma \cdot \alpha_i)‖` equals `‖B(\Lambda, \alpha_i)‖`,
so Weyl-orbit values are independent of the choice of orbit representative. -/
theorem weylOrbitValue_weylGroupToPerm_smul (B : P.InvariantForm) {σ : P.weylGroup} {μ : ℂ}
    (hμ : ‖μ‖ = 1) {lam : M} (hlam : P.weylGroupRootRep σ lam = μ • lam) (i : ι) :
    weylOrbitValue B lam (P.weylGroupToPerm σ i) = weylOrbitValue B lam i := by
  have hinv : B.form (σ • lam) (σ • P.root i) = B.form lam (P.root i) :=
    B.apply_weylGroup_smul P σ lam (P.root i)
  have hmul : B.form lam (σ • P.root i) = μ⁻¹ * B.form lam (P.root i) := by
    have h1 : B.form (σ • lam) (σ • P.root i) = μ * B.form lam (σ • P.root i) := by
      have hs : σ • lam = P.weylGroupRootRep σ lam := rfl
      rw [hs, hlam, B.form.map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [h1] at hinv
    have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hμ
    calc
      B.form lam (σ • P.root i) = μ⁻¹ * (μ * B.form lam (σ • P.root i)) := by field_simp
      _ = μ⁻¹ * B.form lam (P.root i) := by rw [hinv]
  have hμ_inv : ‖μ⁻¹‖ = 1 := by
    have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hμ
    have hmul_norm : ‖μ⁻¹‖ * ‖μ‖ = 1 := by
      rw [← Complex.norm_mul, inv_mul_cancel₀ hμ0]
      exact Complex.norm_of_nonneg zero_le_one
    simpa [hμ] using hmul_norm
  rw [weylOrbitValue_def, weylOrbitValue_def, ← P.weylGroup_apply_root σ i, hmul,
    Complex.norm_mul, hμ_inv, one_mul]

/-- Iterated orbit-representative invariance: `‖B(\Lambda, \sigma^k \cdot \alpha_i)‖` is constant
along the cyclic orbit `\langle \sigma \rangle \cdot \alpha_i`. -/
theorem weylOrbitValue_zpow_weylGroupToPerm (B : P.InvariantForm) {σ : P.weylGroup} {μ : ℂ}
    (hμ : ‖μ‖ = 1) {lam : M} (hlam : P.weylGroupRootRep σ lam = μ • lam) (k : ℤ) (i : ι) :
    weylOrbitValue B lam (P.weylGroupToPerm (σ ^ k) i) = weylOrbitValue B lam i := by
  have hpow : ∀ (n : ℕ) (i : ι),
      weylOrbitValue B lam (P.weylGroupToPerm (σ ^ n) i) = weylOrbitValue B lam i := by
    intro n i
    induction n generalizing i with
    | zero => simp [weylOrbitValue_def]
    | succ n ih =>
      rw [pow_succ, map_mul, Equiv.Perm.mul_apply, ih,
        weylOrbitValue_weylGroupToPerm_smul B hμ hlam]
  rcases k with n | n
  · exact hpow n i
  · have hneg := hpow (n + 1) (P.weylGroupToPerm (σ ^ (Int.negSucc n)) i)
    rw [← Equiv.Perm.mul_apply, ← map_mul, ← zpow_natCast, ← zpow_add, Int.negSucc_eq,
      Nat.cast_add, Nat.cast_one, add_neg_cancel, zpow_zero, map_one,
      Equiv.Perm.one_apply] at hneg
    exact hneg.symm

/-- Weyl-invariance under conjugation: acting by `u \in W` sends `u • \Lambda` and `u • \alpha_i`
to the exact same Weyl-orbit value. -/
theorem weylOrbitValue_conj (B : P.InvariantForm) (u : P.weylGroup) (lam : M) (i : ι) :
    weylOrbitValue B (u • lam) (P.weylGroupToPerm u i) = weylOrbitValue B lam i := by
  rw [weylOrbitValue_def, weylOrbitValue_def, ← P.weylGroup_apply_root u i,
    B.apply_weylGroup_smul P u lam (P.root i)]

end WeylOrbitValues

/-! ### 2. Reflection Length and Carter's Lemma 2 & Lemma 3 -/

section ReflectionLength

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- Every element of the Weyl group of `P` is a finite product of root reflections
`r_{\phi_1} \cdots r_{\phi_k}`. -/
theorem exists_rootTuple_prod_eq (σ : P.weylGroup) :
    ∃ (k : ℕ) (t : Fin k → ι), (List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (t j))).prod =
      σ := by
  classical
  rcases σ with ⟨σ, hσ⟩
  refine RootPairing.weylGroup.induction (P := P)
    (pred := fun g hg ↦ ∃ (k : ℕ) (t : Fin k → ι),
      (List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (t j))).prod = ⟨g, hg⟩)
    ?_ ?_ ?_ hσ
  · intro i
    exact ⟨1, fun _ ↦ i, by simp [List.ofFn_succ, List.ofFn_zero]; rfl⟩
  · exact ⟨0, Fin.elim0, by simp [List.ofFn_zero]; rfl⟩
  · rintro x y hx hy ⟨k₁, t₁, ht₁⟩ ⟨k₂, t₂, ht₂⟩
    refine ⟨k₁ + k₂, Fin.append t₁ t₂, ?_⟩
    have happ :
        List.ofFn (fun j : Fin (k₁ + k₂) ↦
          RootPairing.weylGroup.ofIdx P (Fin.append t₁ t₂ j)) =
        List.ofFn (fun j : Fin k₁ ↦ RootPairing.weylGroup.ofIdx P (t₁ j)) ++
          List.ofFn (fun j : Fin k₂ ↦ RootPairing.weylGroup.ofIdx P (t₂ j)) := by
      refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hlt
      · simp [Fin.append, Fin.addCases, hlt]
      · have hge : k₁ ≤ idx := by omega
        simp [Fin.append, Fin.addCases, hlt]
    rw [happ, List.prod_append, ht₁, ht₂]
    rfl

/-- **Carter's reflection length** `l(\sigma)` of a Weyl-group element `\sigma \in W`: the least
number `k` of root reflections `r_{\phi_1} \cdots r_{\phi_k}` whose product equals `\sigma`. -/
noncomputable def weylReflectionLength (σ : P.weylGroup) : ℕ := by
  classical
  exact Nat.find (exists_rootTuple_prod_eq P σ)

theorem weylReflectionLength_le_of_prod_eq {k : ℕ} {t : Fin k → ι} {σ : P.weylGroup}
    (ht : (List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (t j))).prod = σ) :
    weylReflectionLength P σ ≤ k := by
  classical
  exact Nat.find_min' (exists_rootTuple_prod_eq P σ) ⟨t, ht⟩

theorem exists_reduced_rootTuple (σ : P.weylGroup) :
    ∃ t : Fin (weylReflectionLength P σ) → ι,
      (List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (t j))).prod = σ := by
  classical
  exact Nat.find_spec (exists_rootTuple_prod_eq P σ)

@[simp]
theorem weylReflectionLength_one : weylReflectionLength P 1 = 0 :=
  Nat.eq_zero_of_le_zero
    (weylReflectionLength_le_of_prod_eq P (t := Fin.elim0) (by simp [List.ofFn_zero]))

@[simp]
theorem weylReflectionLength_eq_zero_iff {σ : P.weylGroup} :
    weylReflectionLength P σ = 0 ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weylReflectionLength_one P⟩
  obtain ⟨t, ht⟩ := exists_reduced_rootTuple P σ
  have he : List.ofFn (fun j : Fin (weylReflectionLength P σ) ↦
      RootPairing.weylGroup.ofIdx P (t j)) = [] := List.eq_nil_of_length_eq_zero (by simp [h])
  rw [he, List.prod_nil] at ht
  exact ht.symm

/-- Subadditivity of reflection length. -/
theorem weylReflectionLength_mul_le (σ τ : P.weylGroup) :
    weylReflectionLength P (σ * τ) ≤ weylReflectionLength P σ + weylReflectionLength P τ := by
  obtain ⟨t₁, ht₁⟩ := exists_reduced_rootTuple P σ
  obtain ⟨t₂, ht₂⟩ := exists_reduced_rootTuple P τ
  refine weylReflectionLength_le_of_prod_eq P (t := Fin.append t₁ t₂) ?_
  have happ :
      List.ofFn (fun j : Fin (weylReflectionLength P σ + weylReflectionLength P τ) ↦
        RootPairing.weylGroup.ofIdx P (Fin.append t₁ t₂ j)) =
      List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (t₁ j)) ++
        List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (t₂ j)) := by
    refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt <;> simp [Fin.append, Fin.addCases, hlt]
  rw [happ, List.prod_append, ht₁, ht₂]

/-- Each single root reflection has reflection length at most `1`. -/
theorem weylReflectionLength_ofIdx_le_one (i : ι) :
    weylReflectionLength P (RootPairing.weylGroup.ofIdx P i) ≤ 1 :=
  weylReflectionLength_le_of_prod_eq P (t := fun _ : Fin 1 ↦ i)
    (by simp [List.ofFn_succ, List.ofFn_zero])

/-- For any base `b`, `weylReflectionLength` agrees with `CoxeterSystem.reflectionLength` of the
Coxeter presentation `TauCeti.weylCoxeterSystem P b`. -/
theorem weylReflectionLength_eq_coxeter [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] (b : P.Base) (σ : P.weylGroup) :
    weylReflectionLength P σ = (TauCeti.weylCoxeterSystem P b).reflectionLength σ := by
  classical
  set cs := TauCeti.weylCoxeterSystem P b
  apply le_antisymm
  · obtain ⟨t, ht⟩ := cs.exists_isReducedReflectionTuple σ
    rw [cs.isReducedReflectionTuple_iff, cs.isReflectionTuple_iff] at ht
    obtain ⟨ht, hprod, -⟩ := ht
    have hidx : ∀ j : Fin (cs.reflectionLength σ),
        ∃ i : ι, RootPairing.weylGroup.ofIdx P i = t j := by
      intro j
      obtain ⟨u, s, hus⟩ := ht j
      refine ⟨P.weylGroupToPerm u (s : ι), ?_⟩
      rw [RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj, ← TauCeti.weylCoxeterSystem_simple,
        ← hus]
    choose f hf using hidx
    refine weylReflectionLength_le_of_prod_eq P (t := f) ?_
    have hlist : List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (f j)) = List.ofFn t := by
      refine List.ext_getElem (by simp) fun idx _ _ ↦ ?_
      simp [hf]
    rw [hlist, ← PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd_def]
    exact hprod
  · obtain ⟨t, ht⟩ := exists_reduced_rootTuple P σ
    refine cs.reflectionLength_le_of_monodromyProd_eq
      (t := fun j ↦ RootPairing.weylGroup.ofIdx P (t j))
      ((cs.isReflectionTuple_iff).mpr fun j ↦ P.weylCoxeterSystem_isReflection_ofIdx b (t j)) ?_
    rw [PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd_def]
    exact ht

end ReflectionLength

/-! ### 3. Carter's Lemma 2: `l(\sigma) = \mathrm{finrank}(\mathrm{range}(\sigma - 1))` -/

section CarterLemma2

private lemma listProd_ofIdx_sub_one_range_le {ι K M N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) {k : ℕ}
    (t : Fin k → ι) :
    LinearMap.range (P.weylGroupRootRep
      ((List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (t j))).prod) - 1) ≤
      Submodule.span K (Set.range (fun j ↦ P.root (t j))) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, map_one, sub_self, LinearMap.range_zero, bot_le]
  | succ k ih =>
    have hprod :
        List.ofFn (fun j : Fin (k + 1) ↦ RootPairing.weylGroup.ofIdx P (t j)) =
          RootPairing.weylGroup.ofIdx P (t 0) ::
            List.ofFn (fun j : Fin k ↦ RootPairing.weylGroup.ofIdx P (t j.succ)) :=
      List.ofFn_succ
    rw [hprod, List.prod_cons, map_mul]
    set s₀ := RootPairing.weylGroup.ofIdx P (t 0)
    set w := (List.ofFn (fun j : Fin k ↦ RootPairing.weylGroup.ofIdx P (t j.succ))).prod
    have ih' := ih (fun j ↦ t j.succ)
    have hmono : Submodule.span K (Set.range (fun j : Fin k ↦ P.root (t j.succ))) ≤
        Submodule.span K (Set.range (fun j : Fin (k + 1) ↦ P.root (t j))) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j.succ, rfl⟩
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
    have hdecomp : P.weylGroupRootRep s₀ (P.weylGroupRootRep w x) - x =
        (P.weylGroupRootRep s₀ (P.weylGroupRootRep w x) - P.weylGroupRootRep w x) +
          (P.weylGroupRootRep w x - x) := by abel
    rw [hdecomp]
    refine Submodule.add_mem _ ?_ (hmono (ih' ⟨x, rfl⟩))
    have hrefl : P.weylGroupRootRep s₀ (P.weylGroupRootRep w x) - P.weylGroupRootRep w x =
        (-P.coroot' (t 0) (P.weylGroupRootRep w x)) • P.root (t 0) := by
      change (RootPairing.weylGroup.ofIdx P (t 0)) • (P.weylGroupRootRep w x) -
          P.weylGroupRootRep w x = _
      rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        P.reflection_apply]
      module
    rw [hrefl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- Upper bound `finrank (range (\sigma - 1)) \le weylReflectionLength \sigma` over any field. -/
theorem finrank_range_sub_one_le_weylReflectionLength {ι K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N)
    (σ : P.weylGroup) :
    Module.finrank K (LinearMap.range (P.weylGroupRootRep σ - 1)) ≤
      weylReflectionLength P σ := by
  classical
  set k := weylReflectionLength P σ
  obtain ⟨t, ht⟩ := exists_reduced_rootTuple P σ
  have hle : LinearMap.range (P.weylGroupRootRep σ - 1) ≤
      Submodule.span K (Set.range (fun j ↦ P.root (t j))) := by
    conv_lhs => rw [← ht]
    exact listProd_ofIdx_sub_one_range_le P t
  have : Module.Finite K (Submodule.span K (Set.range (fun j ↦ P.root (t j)))) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  let φ : (Fin k → K) →ₗ[K] Submodule.span K (Set.range (fun j ↦ P.root (t j))) :=
    { toFun := fun c ↦
        ⟨∑ j : Fin k, c j • P.root (t j),
          Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      map_add' := fun c₁ c₂ ↦ by ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext; simp [Finset.smul_sum, smul_smul] }
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨v, hv⟩
    rw [Submodule.mem_span_range_iff_exists_fun K] at hv
    obtain ⟨c, hc⟩ := hv
    exact ⟨c, Subtype.ext hc⟩
  have hrk := φ.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrk
  have hspan_le : Module.finrank K (Submodule.span K (Set.range (fun j ↦ P.root (t j)))) ≤ k := by
    omega
  exact (Submodule.finrank_mono hle).trans hspan_le

private lemma finiteDimensional_of_isRootSystem {ι K M N : Type*} [Field K] [Finite ι]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N)
    [P.IsRootSystem] : FiniteDimensional K M :=
  have : Module.Finite K (Submodule.span K (Set.range P.root)) :=
    Module.Finite.span_of_finite K (Set.finite_range P.root)
  LinearMap.finiteDimensional_of_surjective (Submodule.span K (Set.range P.root)).subtype
    (by simp [RootPairing.IsRootSystem.span_root_eq_top])

/-- Over `ℚ`, any Weyl group element `\sigma` satisfies Carter's reflection-length formula:
`l(\sigma) = \mathrm{finrank}_\mathbb{Q}(\mathrm{range}(\sigma - 1))`. -/
private theorem rat_weylReflectionLength_le_finrank_range {ι M₀ N₀ : Type*} [Finite ι]
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι ℚ M₀ N₀) [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] :
    ∀ σ : P₀.weylGroup,
      weylReflectionLength P₀ σ ≤
        Module.finrank ℚ (LinearMap.range (P₀.weylGroupRootRep σ - 1)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℚ M₀ := finiteDimensional_of_isRootSystem P₀
  have : P₀.flip.IsReduced := RootPairing.flip_isReduced P₀
  obtain ⟨b₀⟩ := P₀.nonempty_base
  let B₀ : P₀.InvariantForm := P₀.toInvariantForm
  have hrec : ∀ d : ℕ, ∀ σ : P₀.weylGroup,
      Module.finrank ℚ (LinearMap.range (P₀.weylGroupRootRep σ - 1)) = d →
        weylReflectionLength P₀ σ ≤ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro σ hd
      rcases eq_or_ne σ 1 with rfl | hne
      · simp
      set f : M₀ →ₗ[ℚ] M₀ := P₀.weylGroupRootRep σ - 1
      set K : Submodule ℚ M₀ := LinearMap.ker f
      -- Choose x ∈ ker(σ - 1) avoiding all hyperplanes ker(coroot' i) that do not contain K.
      let J := {i : ι // ∃ y ∈ K, P₀.coroot' i y ≠ 0}
      have havoid : ∃ x ∈ K, ∀ i : J, P₀.coroot' i.1 x ≠ 0 :=
        Module.Dual.exists_forall_mem_ne_zero_of_forall_exists K
          (fun i : J ↦ P₀.coroot' i.1) (fun i ↦ i.2)
      obtain ⟨x, hxK, hxavoid⟩ := havoid
      have hfix_x : σ • x = x := by
        have hfx : f x = 0 := LinearMap.mem_ker.mp hxK
        exact sub_eq_zero.mp hfx
      -- Conjugate x into the dominant chamber of b₀.
      obtain ⟨u, hu⟩ := P₀.exists_mem_dominantChamber b₀ x
      have hstab : u * σ * u⁻¹ ∈ MulAction.stabilizer P₀.weylGroup (u • x) := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, hfix_x]
      rw [TauCeti.stabilizer_eq_closure_wallReflections P₀ b₀ hu] at hstab
      have hwall_ne : (TauCeti.wallReflections P₀ b₀ (u • x)).Nonempty := by
        by_contra hmt
        rw [Set.not_nonempty_iff_eq_empty] at hmt
        rw [hmt, Subgroup.closure_empty, Subgroup.mem_bot] at hstab
        apply hne
        calc
          σ = u⁻¹ * (u * σ * u⁻¹) * u := by group
          _ = u⁻¹ * 1 * u := by rw [hstab]
          _ = 1 := by group
      obtain ⟨w₀, hw₀⟩ := hwall_ne
      obtain ⟨j, -, hjzero, -⟩ := (TauCeti.mem_wallReflections).mp hw₀
      set i : ι := P₀.weylGroupToPerm u⁻¹ j
      have hix : P₀.coroot' i x = 0 := by
        have hp := P₀.coroot'_weylGroupToPerm_smul u⁻¹ j (u • x)
        rw [inv_smul_smul] at hp
        change P₀.coroot' (P₀.weylGroupToPerm u⁻¹ j) x = 0
        rw [hp, hjzero]
      have hiK : ∀ y ∈ K, P₀.coroot' i y = 0 := by
        intro y hy
        by_contra hne_y
        exact hxavoid ⟨i, y, hy, hne_y⟩ hix
      -- Because root i is orthogonal to ker(σ - 1) = ker(σ⁻¹ - 1), root i ∈ range(1 - σ⁻¹).
      set g : M₀ →ₗ[ℚ] M₀ := 1 - P₀.weylGroupRootRep σ⁻¹
      have hker_eq : LinearMap.ker g = K := by
        ext v
        simp only [LinearMap.mem_ker, g, f, K, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
        change v = σ⁻¹ • v ↔ σ • v = v
        constructor
        · intro hv
          have := congrArg (fun z : M₀ ↦ σ • z) hv
          rw [smul_inv_smul] at this
          exact this
        · intro hv
          calc
            v = σ⁻¹ • (σ • v) := (inv_smul_smul σ v).symm
            _ = σ⁻¹ • v := by rw [hv]
      have horth : ∀ y ∈ K, B₀.form y (P₀.root i) = 0 := by
        intro y hy
        have h2 := RootPairing.InvariantForm.two_mul_apply_root B₀ y i
        rw [hiK y hy, zero_mul] at h2
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      -- Compare dimensions of range g and B₀.form.orthogonal K.
      have hrange_le : LinearMap.range g ≤ B₀.form.orthogonal K := by
        rintro _ ⟨z, rfl⟩
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro y hy
        simp only [g, LinearMap.sub_apply, one_apply_eq_self, map_sub]
        have hyfix : σ⁻¹ • y = y := by
          have hyK : y ∈ LinearMap.ker g := hker_eq.symm ▸ hy
          exact (sub_eq_zero.mp (LinearMap.mem_ker.mp hyK)).symm
        have hiso : B₀.form y (σ⁻¹ • z) = B₀.form y z := by
          conv_lhs => rw [← hyfix]
          exact B₀.apply_weylGroup_smul P₀ σ⁻¹ y z
        change B₀.form y z - B₀.form y (σ⁻¹ • z) = 0
        rw [hiso, sub_self]
      have hfin_orth : Module.finrank ℚ (B₀.form.orthogonal K) ≤
          Module.finrank ℚ (LinearMap.range g) := by
        have h1 : Module.finrank ℚ (B₀.form.orthogonal K) =
            Module.finrank ℚ M₀ - Module.finrank ℚ K :=
          LinearMap.BilinForm.finrank_orthogonal P₀.rootForm_nondegenerate K
        have h2 : Module.finrank ℚ (LinearMap.range g) +
            Module.finrank ℚ (LinearMap.ker g) = Module.finrank ℚ M₀ :=
          g.finrank_range_add_finrank_ker
        rw [hker_eq] at h2
        omega
      have hrange_eq : LinearMap.range g = B₀.form.orthogonal K :=
        Submodule.eq_of_le_of_finrank_le hrange_le hfin_orth
      have hroot_mem_orth : P₀.root i ∈ B₀.form.orthogonal K :=
        LinearMap.BilinForm.mem_orthogonal_iff.mpr horth
      rw [← hrange_eq] at hroot_mem_orth
      obtain ⟨z, hz⟩ := hroot_mem_orth
      have hz' : z - σ⁻¹ • z = P₀.root i := hz
      have hinv_z : σ⁻¹ • z = z - P₀.root i := by
        rw [← hz']; abel
      -- From B₀(σ⁻¹ z, σ⁻¹ z) = B₀(z, z) we deduce 2 B₀(z, α_i) = B₀(α_i, α_i), so coroot' i z = 1.
      have hnorm : B₀.form (z - P₀.root i) (z - P₀.root i) = B₀.form z z := by
        rw [← hinv_z]
        exact B₀.apply_weylGroup_smul P₀ σ⁻¹ z z
      have hpair_z : 2 * B₀.form z (P₀.root i) = B₀.form (P₀.root i) (P₀.root i) := by
        have hexp : B₀.form (z - P₀.root i) (z - P₀.root i) =
            B₀.form z z - 2 * B₀.form z (P₀.root i) + B₀.form (P₀.root i) (P₀.root i) := by
          have hsym : B₀.form (P₀.root i) z = B₀.form z (P₀.root i) := by
            simpa only [RingHom.id_apply] using B₀.symm.eq (P₀.root i) z
          simp only [map_sub, LinearMap.sub_apply]
          rw [hsym]
          ring
        linarith
      have hcoroot_z : P₀.coroot' i z = 1 := by
        have h2 := RootPairing.InvariantForm.two_mul_apply_root B₀ z i
        rw [hpair_z] at h2
        have hne0 : B₀.form (P₀.root i) (P₀.root i) ≠ 0 := B₀.ne_zero i
        exact mul_right_cancel₀ hne0 (by linarith)
      set t := RootPairing.weylGroup.ofIdx P₀ i
      set σ' := σ * t
      have hK_le : K ≤ LinearMap.ker (P₀.weylGroupRootRep σ' - 1) := by
        intro y hy
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
        change (σ * t) • y = y
        have hty : t • y = y := by
          rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
            P₀.reflection_apply, hiK y hy, zero_smul, sub_zero]
        have hsy : σ • y = y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
        rw [mul_smul, hty, hsy]
      have hz_fix : (σ * t) • z = z := by
        have htz : t • z = z - P₀.root i := by
          rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
            P₀.reflection_apply, hcoroot_z, one_smul]
        rw [mul_smul, htz, ← hinv_z, smul_inv_smul]
      have hz_not_K : z ∉ K := by
        intro hzK
        have hsz : σ • z = z := sub_eq_zero.mp (LinearMap.mem_ker.mp hzK)
        have hiz : σ⁻¹ • z = z := by conv_lhs => rw [← hsz]; rw [inv_smul_smul]
        rw [hiz, sub_self] at hz'
        exact P₀.ne_zero i hz'.symm
      have hK_lt : Module.finrank ℚ K <
          Module.finrank ℚ (LinearMap.ker (P₀.weylGroupRootRep σ' - 1)) := by
        have hlt_sub : K < LinearMap.ker (P₀.weylGroupRootRep σ' - 1) :=
          lt_of_le_of_ne hK_le fun heq ↦
            hz_not_K (heq ▸ LinearMap.mem_ker.mpr (sub_eq_zero.mpr hz_fix))
        exact Submodule.finrank_lt_finrank_of_lt hlt_sub
      have hdim_σ' :
          Module.finrank ℚ (LinearMap.range (P₀.weylGroupRootRep σ' - 1)) < d := by
        have h1 := (P₀.weylGroupRootRep σ - 1).finrank_range_add_finrank_ker
        have h2 := (P₀.weylGroupRootRep σ' - 1).finrank_range_add_finrank_ker
        change Module.finrank ℚ f.range + Module.finrank ℚ K = Module.finrank ℚ M₀ at h1
        rw [hd] at h1
        omega
      have hlen_σ' :=
        ih (Module.finrank ℚ (LinearMap.range (P₀.weylGroupRootRep σ' - 1))) hdim_σ' σ' rfl
      have hmul_le := weylReflectionLength_mul_le P₀ σ' t
      have hsig_eq : σ' * t = σ := by
        rw [mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one]
      rw [hsig_eq] at hmul_le
      have ht_le : weylReflectionLength P₀ t ≤ 1 := weylReflectionLength_ofIdx_le_one P₀ i
      omega
  exact fun σ ↦ hrec _ σ rfl

/-- **Carter's Lemma 2** (`l(\sigma) = \dim \mathrm{im}(\sigma - 1)`): for any finite
crystallographic reduced root system over `ℂ`, the reflection length of `\sigma \in W` equals
`\mathrm{finrank}_\mathbb{C}(\mathrm{range}(\sigma - 1))`. -/
theorem weylReflectionLength_eq_finrank_range {ι M N : Type*} [Finite ι]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (σ : P.weylGroup) :
    weylReflectionLength P σ =
      Module.finrank ℂ (LinearMap.range (P.weylGroupRootRep σ - 1)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ ℂ)
  let _ : Module ℚ N := Module.compHom N (algebraMap ℚ ℂ)
  let P₀ := P.restrictScalars ℚ
  have : P₀.IsRootSystem := inferInstance
  have : P₀.IsCrystallographic := by
    refine ⟨fun i j ↦ ⟨P.pairingIn ℤ i j, ?_⟩⟩
    apply FaithfulSMul.algebraMap_injective ℚ ℂ
    rw [RootPairing.restrictScalars_pairing, ← RingHom.comp_apply,
      ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
    exact P.algebraMap_pairingIn ℤ i j
  have : P₀.IsReduced := by
    refine ⟨fun i j hli ↦ ?_⟩
    have hliC : ¬ LinearIndependent ℂ ![P.root i, P.root j] := by
      intro h
      apply hli
      rw [LinearIndependent.pair_iff] at h ⊢
      intro c d hcd
      have hcdC : (c : ℂ) • P.root i + (d : ℂ) • P.root j = 0 := by
        have h1 := congrArg Subtype.val hcd
        change (c : ℂ) • P.root i + (d : ℂ) • P.root j = 0 at h1
        exact h1
      obtain ⟨hc, hd⟩ := h (c : ℂ) (d : ℂ) hcdC
      exact ⟨Rat.cast_injective (hc.trans Rat.cast_zero.symm),
        Rat.cast_injective (hd.trans Rat.cast_zero.symm)⟩
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) i j hliC with h | h
    · left; ext1; exact h
    · right; ext1; exact h
  -- Identify `P₀.weylGroup` and `P.weylGroup` via their faithful permutation representations.
  have hperm_eq : P₀.reflectionPerm = P.reflectionPerm := rfl
  have hrange_perm : P₀.weylGroupToPerm.range = P.weylGroupToPerm.range := by
    rw [RootPairing.range_weylGroupToPerm, RootPairing.range_weylGroupToPerm, hperm_eq]
  let e₀ : P₀.weylGroup ≃* P₀.weylGroupToPerm.range :=
    MulEquiv.ofBijective P₀.weylGroupToPerm.rangeRestrict
      ⟨fun _ _ h ↦ RootPairing.weylGroupToPerm_injective P₀ (congrArg Subtype.val h),
        P₀.weylGroupToPerm.rangeRestrict_surjective⟩
  let e₁ : P.weylGroup ≃* P.weylGroupToPerm.range :=
    MulEquiv.ofBijective P.weylGroupToPerm.rangeRestrict
      ⟨fun _ _ h ↦ RootPairing.weylGroupToPerm_injective P (congrArg Subtype.val h),
        P.weylGroupToPerm.rangeRestrict_surjective⟩
  let eW : P₀.weylGroup ≃* P.weylGroup :=
    e₀.trans ((MulEquiv.subgroupCongr hrange_perm).trans e₁.symm)
  have heW_perm (w : P₀.weylGroup) : P.weylGroupToPerm (eW w) = P₀.weylGroupToPerm w := by
    have hsub : e₁ (eW w) = MulEquiv.subgroupCongr hrange_perm (e₀ w) := by
      simp [eW]
    exact congrArg Subtype.val hsub
  have heW_ofIdx (i : ι) : eW (RootPairing.weylGroup.ofIdx P₀ i) =
      RootPairing.weylGroup.ofIdx P i := by
    apply RootPairing.weylGroupToPerm_injective P
    rw [heW_perm]
    ext j
    rw [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply]
    rfl
  obtain ⟨σ₀, hσ₀⟩ := eW.surjective σ
  subst hσ₀
  have hlen_eq : weylReflectionLength P (eW σ₀) = weylReflectionLength P₀ σ₀ := by
    apply le_antisymm
    · obtain ⟨t, ht⟩ := exists_reduced_rootTuple P₀ σ₀
      refine weylReflectionLength_le_of_prod_eq P (t := t) ?_
      have hmap := congrArg eW ht
      rw [map_list_prod] at hmap
      simpa [List.map_ofFn, Function.comp_def, heW_ofIdx] using hmap
    · obtain ⟨t, ht⟩ := exists_reduced_rootTuple P (eW σ₀)
      refine weylReflectionLength_le_of_prod_eq P₀ (t := t) ?_
      apply eW.injective
      rw [map_list_prod]
      simpa [List.map_ofFn, Function.comp_def, heW_ofIdx] using ht
  -- Compare `finrank` over `ℚ` and `ℂ` via a basis of simple roots of a rational base `b₀`.
  obtain ⟨b₀⟩ := P₀.nonempty_base
  let bC_fun : b₀.support → M := fun i ↦ P.root (i : ι)
  have hbC_li : LinearIndependent ℂ bC_fun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let yi₀ : Submodule.span ℚ (Set.range P.coroot) :=
      P₀.flip.toPerfPair.symm (b₀.toWeightBasis.coord i)
    let yi : N := yi₀.1
    have hpair_apply := congrArg (fun m : M ↦ P.toLinearMap m yi) hc
    rw [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply] at hpair_apply
    have hterm (j : b₀.support) :
        P.toLinearMap (c j • bC_fun j) yi = if j = i then c j else 0 := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hj0 : P₀.toLinearMap (b₀.toWeightBasis j) yi₀ = if j = i then 1 else 0 := by
        have hfl := congrArg (fun f : Module.Dual ℚ _ ↦ f (b₀.toWeightBasis j))
          (P₀.flip.toPerfPair.apply_symm_apply (b₀.toWeightBasis.coord i))
        change P₀.toLinearMap (b₀.toWeightBasis j) yi₀ =
          b₀.toWeightBasis.coord i (b₀.toWeightBasis j) at hfl
        rw [hfl, b₀.toWeightBasis.coord_apply, b₀.toWeightBasis.repr_self, Finsupp.single_apply,
          eq_comm]
      have hj : P.toLinearMap (bC_fun j) yi =
          algebraMap ℚ ℂ (P₀.toLinearMap (P₀.root (j : ι)) yi₀) := by
        simpa [P₀, bC_fun, yi] using
          (P.restrictScalars_toLinearMap_apply_apply ℚ (P₀.root (j : ι)) yi₀).symm
      rw [hj, ← b₀.toWeightBasis_apply j, hj0]
      split_ifs <;> simp
    simp_rw [hterm] at hpair_apply
    simpa [Finset.sum_ite_eq'] using hpair_apply
  have hbC_sp : Submodule.span ℂ (Set.range bC_fun) = ⊤ := by
    rw [eq_top_iff, ← RootPairing.IsRootSystem.span_root_eq_top (P := P) (R := ℂ)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have hk_rat :
        P₀.root k ∈ Submodule.span ℚ (Set.range (fun i : b₀.support ↦ P₀.root (i : ι))) := by
      rw [show (fun i : b₀.support ↦ P₀.root (i : ι)) = ⇑b₀.toWeightBasis from
        funext fun i ↦ (b₀.toWeightBasis_apply i).symm, b₀.toWeightBasis.span_eq]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun ℚ] at hk_rat
    obtain ⟨c, hc⟩ := hk_rat
    have hsum : (∑ i : b₀.support, (c i : ℂ) • bC_fun i) = P.root k := by
      have hc' := congrArg Subtype.val hc
      have hleft : (∑ i : b₀.support, (c i : ℂ) • bC_fun i) =
          ((∑ i : b₀.support, c i • P₀.root (i : ι) :
            Submodule.span ℚ (Set.range P.root)) : M) := by
        simp only [Submodule.coe_sum, bC_fun, P₀]
        refine Finset.sum_congr rfl fun k _ ↦ rfl
      rw [hleft, hc']
      rfl
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bC : Module.Basis b₀.support ℂ M := Module.Basis.mk hbC_li (le_of_eq hbC_sp.symm)
  -- Compare matrices of `P₀.weylGroupRootRep σ₀ - 1` and `P.weylGroupRootRep (eW σ₀) - 1`.
  let A₀ : Matrix b₀.support b₀.support ℚ :=
    LinearMap.toMatrix b₀.toWeightBasis b₀.toWeightBasis (P₀.weylGroupRootRep σ₀ - 1)
  let A : Matrix b₀.support b₀.support ℂ :=
    LinearMap.toMatrix bC bC (P.weylGroupRootRep (eW σ₀) - 1)
  have hA_eq : A = A₀.map (algebraMap ℚ ℂ) := by
    ext i j
    simp only [A, A₀, Matrix.map_apply]
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.sub_apply,
      LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self, map_sub, map_sub,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_sub, Pi.sub_apply, map_sub]
    have hrootj : P.weylGroupRootRep (eW σ₀) (bC j) =
        ((P₀.weylGroupRootRep σ₀ (b₀.toWeightBasis j) :
          Submodule.span ℚ (Set.range P.root)) : M) := by
      simp only [bC, Module.Basis.coe_mk, bC_fun, b₀.toWeightBasis_apply]
      change (eW σ₀) • P.root (j : ι) = ((σ₀ • P₀.root (j : ι) :
        Submodule.span ℚ (Set.range P.root)) : M)
      rw [P.weylGroup_apply_root, P₀.weylGroup_apply_root, heW_perm]
      rfl
    have hcoeff (v : Submodule.span ℚ (Set.range P.root)) :
        bC.repr (v : M) i = algebraMap ℚ ℂ (b₀.toWeightBasis.repr v i) := by
      have hv : (v : M) = ∑ k : b₀.support, (b₀.toWeightBasis.repr v k : ℂ) • bC k := by
        have hv0 := (b₀.toWeightBasis.sum_repr v).symm
        have hv1 := congrArg Subtype.val hv0
        simp only [Submodule.coe_sum, Submodule.coe_smul, b₀.toWeightBasis_apply] at hv1
        rw [hv1]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [bC, Module.Basis.coe_mk, bC_fun, P₀]
        rfl
      rw [hv, bC.repr_sum_self]
      rfl
    have hbj : ((b₀.toWeightBasis j : Submodule.span ℚ (Set.range P.root)) : M) = bC j := by
      simp [bC, Module.Basis.coe_mk, bC_fun, P₀]
    rw [hrootj, hcoeff, ← hbj, hcoeff]
  have hrank₀ : Module.finrank ℚ (LinearMap.range (P₀.weylGroupRootRep σ₀ - 1)) = A₀.rank :=
    (LinearMap.rank_toMatrix (P₀.weylGroupRootRep σ₀ - 1) b₀.toWeightBasis
      b₀.toWeightBasis).symm
  have hrank : Module.finrank ℂ (LinearMap.range (P.weylGroupRootRep (eW σ₀) - 1)) = A.rank :=
    (LinearMap.rank_toMatrix (P.weylGroupRootRep (eW σ₀) - 1) bC bC).symm
  have hrank_eq : Module.finrank ℂ (LinearMap.range (P.weylGroupRootRep (eW σ₀) - 1)) =
      Module.finrank ℚ (LinearMap.range (P₀.weylGroupRootRep σ₀ - 1)) := by
    rw [hrank, hrank₀, hA_eq, Matrix.rank_map]
  have hupper := finrank_range_sub_one_le_weylReflectionLength P (eW σ₀)
  have hlower := rat_weylReflectionLength_le_finrank_range P₀ σ₀
  omega

/-- Every Weyl-group element `\sigma` has reflection length at most the rank `r`
(`JPA-Toda-mathematics-revised.tex:117-118`). -/
theorem weylReflectionLength_le_finrank {ι M N : Type*} [Finite ι]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (σ : P.weylGroup) :
    weylReflectionLength P σ ≤ Module.finrank ℂ M := by
  have : FiniteDimensional ℂ M := finiteDimensional_of_isRootSystem P
  rw [weylReflectionLength_eq_finrank_range P σ]
  exact Submodule.finrank_le _

/-- When `l(\sigma) = r = \mathrm{finrank}_\mathbb{C}(M)`, `1` is not an eigenvalue of `\sigma`
(`1 \notin S_\sigma`, `JPA-Toda-mathematics-revised.tex:264`). -/
theorem one_notMem_eigenspace_of_weylReflectionLength_eq {ι M N : Type*} [Finite ι]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    {σ : P.weylGroup} (hfull : weylReflectionLength P σ = Module.finrank ℂ M) :
    Module.End.eigenspace (P.weylGroupRootRep σ) 1 = ⊥ := by
  have : FiniteDimensional ℂ M := finiteDimensional_of_isRootSystem P
  have hrange : Module.finrank ℂ (LinearMap.range (P.weylGroupRootRep σ - 1)) =
      Module.finrank ℂ M := by
    rwa [← weylReflectionLength_eq_finrank_range P σ]
  have hrk := (P.weylGroupRootRep σ - 1).finrank_range_add_finrank_ker
  have hker0 : Module.finrank ℂ (LinearMap.ker (P.weylGroupRootRep σ - 1)) = 0 := by omega
  rw [Module.End.eigenspace_def, one_smul]
  exact Submodule.finrank_eq_zero.mp hker0

/-- **Carter's Lemma 3**: if `l(\sigma) = r` and `\sigma = r_{\xi_1} \cdots r_{\xi_r}` is a
length-`r` product of root reflections, then `\xi_1, \dots, \xi_r` form a linearly independent
basis of `M` (`JPA-Toda-mathematics-revised.tex:124`). -/
theorem linearIndependent_of_listProd_ofIdx_eq {ι M N : Type*} [Finite ι]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] {σ : P.weylGroup}
    (hfull : weylReflectionLength P σ = Module.finrank ℂ M)
    (ξ : Fin (Module.finrank ℂ M) → ι)
    (hprod : (List.ofFn (fun j ↦ RootPairing.weylGroup.ofIdx P (ξ j))).prod = σ) :
    LinearIndependent ℂ (fun j ↦ P.root (ξ j)) := by
  have : FiniteDimensional ℂ M := finiteDimensional_of_isRootSystem P
  have hle : LinearMap.range (P.weylGroupRootRep σ - 1) ≤
      Submodule.span ℂ (Set.range (fun j ↦ P.root (ξ j))) := by
    rw [← hprod]
    exact listProd_ofIdx_sub_one_range_le P ξ
  have hrange : Module.finrank ℂ (LinearMap.range (P.weylGroupRootRep σ - 1)) =
      Module.finrank ℂ M := by
    rwa [← weylReflectionLength_eq_finrank_range P σ]
  have hspan_top : Submodule.span ℂ (Set.range (fun j ↦ P.root (ξ j))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_le (Submodule.span ℂ (Set.range (fun j ↦ P.root (ξ j))))
    omega
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_top.symm)
    (Fintype.card_fin _)

end CarterLemma2

end Papers.arxiv_2606_23887
