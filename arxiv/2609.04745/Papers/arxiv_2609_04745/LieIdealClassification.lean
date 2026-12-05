module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thao Nhi Nguyen Huynh, Viet Khanh Huynh,
   "Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra", arXiv:2609.04745,
   https://arxiv.org/abs/2609.04745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04745.FinitaryLieIdeals
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.CharP.Defs

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Abel

/-!
# Classification of the Lie Ideals of the Algebraic Toeplitz Algebra

This module classifies all Lie ideals of `T_K^-`, where `T_K = ToeplitzAlgebra K`, by passing
to the Heisenberg-type quotient `T_K / s` with `s = [F, F]`, computing the quotient bracket and
center `Z(T_K / s) = rad(β) ⊕ K c`, classifying Lie ideals of Heisenberg-type Lie algebras, and
lifting back to `T_K` in both characteristic `0` and positive characteristic.
All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `cQuot`, `zQuot`, `laurentBar`, `quotBasis`, `VSubmodule`, `cSubmodule`, `VBasis`,
  `isCompl_VSubmodule_cSubmodule`: direct sum `T_K / s = V ⊕ K c` and induced Laurent map.
* `eGen_pow_mul_eStar_pow_eq`, `lie_eStar_pow_eGen_pow_eq_sum_of_le`,
  `lie_eStar_pow_eGen_pow_eq_sum_of_lt`, `lie_cQuot_eq_zero`, `lie_zQuot_zQuot`: bracket formulas.
* `betaForm`, `betaForm_isAlt`, `betaForm_isRefl`, `bracket_quot_VSubmodule`, `radBeta`,
  `radBeta_eq_span_zero_of_charZero`, `radBeta_eq_span_of_charP`, `center_quotient_eq`.
* `heisenberg_lieIdeal_iff`, `heisenberg_submodule_isLieIdeal`,
  `heisenberg_center_submodule_isLieIdeal`: Heisenberg-type Lie ideals (`lem:heisenberg-ideals`).
* `PKSubmodule`, `map_mkQ_PKSubmodule_eq_radBeta`, `quotMapCenterEquiv`, `LSubmodule`,
  `LLieIdeal`, `JSubmodule`, `JLieIdeal`, `lambdaLieIdeal`, `classification_lieIdeals`,
  `lieIdeals_not_containing_F_charZero`, `lieIdeals_containing_F_charZero`,
  `lieIdeals_not_containing_F_charPos`, `lieIdeals_containing_F_charPos`, and lattice inclusions.

## Source correspondence

Corresponds to `Lie_ideals_of_Toeplitz_algebra.tex.tex`
(`arXiv:2609.04745`), Section 4, L278-495 (`lem:bracket-quotient`, `lem:heisenberg-ideals`,
`thm:classification`, `cor:char0`, `cor:charpos`, and inclusion relations).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04745

open LaurentPolynomial

universe u v

/-! ### 1. Quotient `T / s`, elements `c`, `z_n`, and direct sum `T / s = V ⊕ K c` -/

section QuotientStructure

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

private theorem mkQ_eq_zero_iff {x : ToeplitzAlgebra K} :
    (sLieIdeal K).mkQ x = 0 ↔ x ∈ sSubmodule K := by
  rw [LieIdeal.mkQ_apply]
  change LieSubmodule.Quotient.mk (N := sLieIdeal K) x = 0 ↔ x ∈ sSubmodule K
  rw [LieSubmodule.Quotient.mk_eq_zero', mem_sLieIdeal_iff]

/-- The image `c = π(w)` of the sink idempotent `w` in the quotient `T_K / s`. -/
noncomputable def cQuot : ToeplitzAlgebra K ⧸ sLieIdeal K :=
  LieSubmodule.Quotient.mk (wIdem K)

theorem cQuot_def : cQuot K = LieSubmodule.Quotient.mk (wIdem K) := by rw [cQuot]

theorem mkQ_wIdem : (sLieIdeal K).mkQ (wIdem K) = cQuot K := by
  rw [LieIdeal.mkQ_apply, cQuot_def]

theorem smul_cQuot_eq_zero {α : K} : α • cQuot K = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  rw [← mkQ_wIdem, ← map_smul, mkQ_eq_zero_iff] at h
  have htr := traceF_eq_zero_of_mem_sSubmodule K h
  have hEq : (⟨α • wIdem K, sSubmodule_le_FSubmodule K h⟩ : FSubmodule K) =
      α • ⟨FMat K 0 0, FMat_mem_FSubmodule K 0 0⟩ := by ext; simp [FMat_zero_zero]
  rw [hEq, map_smul, traceF_FMat] at htr; simpa using htr

theorem cQuot_ne_zero [Nontrivial K] : cQuot K ≠ 0 := fun h ↦
  one_ne_zero ((smul_cQuot_eq_zero K (α := 1)).mp (by simpa using h))

/-- The canonical spanning elements `z_n` (`n : ℤ`) in `T_K / s`, defined by `z_0 = π(1)`,
`z_n = π(e^n)` for `n > 0`, and `z_{-n} = π((e^*)^n)` for `n > 0`. -/
noncomputable def zQuot (n : ℤ) : ToeplitzAlgebra K ⧸ sLieIdeal K :=
  LieSubmodule.Quotient.mk (unitalPathBasisElem K (.inl n))

theorem zQuot_def (n : ℤ) :
    zQuot K n = LieSubmodule.Quotient.mk (unitalPathBasisElem K (.inl n)) := by rw [zQuot]

private theorem mkQ_unitalPathBasisElem_inl (n : ℤ) :
    (sLieIdeal K).mkQ (unitalPathBasisElem K (.inl n)) = zQuot K n := by
  rw [LieIdeal.mkQ_apply, zQuot_def]

@[simp] theorem zQuot_zero :
    zQuot K 0 = LieSubmodule.Quotient.mk (1 : ToeplitzAlgebra K) := by
  rw [zQuot_def, unitalPathBasisElem_inl_zero]

theorem zQuot_natCast_succ (m : ℕ) :
    zQuot K ((m + 1 : ℕ) : ℤ) = LieSubmodule.Quotient.mk (eGen K ^ (m + 1)) := by
  rw [zQuot_def, unitalPathBasisElem_inl_succ]

@[simp] theorem zQuot_negSucc (n : ℕ) :
    zQuot K (Int.negSucc n) = LieSubmodule.Quotient.mk (eStar K ^ (n + 1)) := by
  rw [zQuot_def, unitalPathBasisElem_inl_negSucc]

theorem zQuot_natCast (m : ℕ) : zQuot K (m : ℤ) = LieSubmodule.Quotient.mk (eGen K ^ m) := by
  cases m with
  | zero => simp
  | succ k => exact zQuot_natCast_succ K k

theorem zQuot_neg_natCast (n : ℕ) :
    zQuot K (-(n : ℤ)) = LieSubmodule.Quotient.mk (eStar K ^ n) := by
  cases n with
  | zero => simp
  | succ k => rw [Int.neg_ofNat_succ, zQuot_negSucc]

theorem sLieIdeal_le_ker_laurentHom :
    (sLieIdeal K).toSubmodule ≤ LinearMap.ker (laurentHom K).toLinearMap := fun _ hx ↦ by
  rw [sLieIdeal_toSubmodule] at hx
  exact (mem_ker_laurentHom_iff K).mpr (sSubmodule_le_FSubmodule K hx)

/-- The `K`-linear map `ρ̄ : T_K / s →ₗ[K] K[t, t⁻¹]` induced by `laurentHom K` since
`s ⊆ F = ker ρ`. -/
noncomputable def laurentBar : (ToeplitzAlgebra K ⧸ sLieIdeal K) →ₗ[K] K[T;T⁻¹] :=
  (sLieIdeal K).toSubmodule.liftQ (laurentHom K).toLinearMap (sLieIdeal_le_ker_laurentHom K)

theorem laurentBar_def :
    laurentBar K = (sLieIdeal K).toSubmodule.liftQ (laurentHom K).toLinearMap
      (sLieIdeal_le_ker_laurentHom K) := by rw [laurentBar]

@[simp] theorem laurentBar_mk (x : ToeplitzAlgebra K) :
    laurentBar K (LieSubmodule.Quotient.mk x) = laurentHom K x := Submodule.liftQ_apply _ _ _

@[simp] theorem laurentBar_cQuot : laurentBar K (cQuot K) = 0 := by
  rw [cQuot_def, laurentBar_mk, laurentHom_wIdem]

@[simp] theorem laurentBar_zQuot (n : ℤ) : laurentBar K (zQuot K n) = T n := by
  rw [zQuot_def, laurentBar_mk, laurentHom_unitalPathBasisElem_inl]

private theorem coeff_eq_zero_of_sum_smul_T {ι : Type*} {s : Finset ι} {a : ι → K} {g : ι → ℤ}
    (h : ∑ y ∈ s, a y • (T (g y) : K[T;T⁻¹]) = 0)
    {x : ι} (hx : x ∈ s) (hg : ∀ y ∈ s, g y = g x → y = x) : a x = 0 := by
  classical
  have hc := congrArg (fun p : K[T;T⁻¹] ↦ p.coeff (g x)) h
  rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum] at hc
  change (Finsupp.applyAddHom (g x))
      (∑ y ∈ s, (a y • (T (g y) : K[T;T⁻¹])).coeff) = (Finsupp.applyAddHom (g x)) 0 at hc
  rw [map_sum, map_zero] at hc; simp only [Finsupp.applyAddHom_apply] at hc
  have hterm : ∀ y ∈ s, (a y • (T (g y) : K[T;T⁻¹])).coeff (g x) =
      if y = x then a x else 0 := fun y hy ↦ by
    rw [smul_eq_C_mul, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hneq : g y ≠ g x := fun heq ↦ hyx (hg y hy heq)
      simp [hyx, hneq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc; simpa [hx] using hc

private theorem coeff_zero_laurentHom_smul_one (lam : K) :
    (laurentHom K (lam • (1 : ToeplitzAlgebra K))).coeff 0 = lam := by
  rw [map_smul, map_one, ← T_zero, smul_eq_C_mul, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; simp

/-- The basis indexing family `none ↦ c`, `some n ↦ z_n` for `T_K / s`. -/
noncomputable def quotBasisElem : Option ℤ → ToeplitzAlgebra K ⧸ sLieIdeal K
  | none => cQuot K
  | some n => zQuot K n

@[simp] theorem quotBasisElem_none : quotBasisElem K none = cQuot K := by rw [quotBasisElem]
@[simp] theorem quotBasisElem_some (n : ℤ) : quotBasisElem K (some n) = zQuot K n := by
  rw [quotBasisElem]

theorem linearIndependent_quotBasisElem : LinearIndependent K (quotBasisElem K) := by
  classical
  rw [linearIndependent_iff']; intro s a ha i hi
  have hbar : ∑ x ∈ s.filter (· ≠ none), a x • (T (x.getD 0) : K[T;T⁻¹]) = 0 := by
    have h0 := congrArg (laurentBar K) ha
    rw [map_sum, map_zero] at h0
    rw [Finset.sum_filter]
    exact (Finset.sum_congr rfl fun x _ ↦ by rcases x with _ | k <;> simp).trans h0
  have hsome : ∀ n : ℤ, some n ∈ s → a (some n) = 0 := fun n hn ↦
    coeff_eq_zero_of_sum_smul_T K hbar (Finset.mem_filter.mpr ⟨hn, by simp⟩) fun y hy heq ↦ by
      rcases y with _ | m
      · simp at hy
      · simp only [Option.getD_some] at heq; rw [heq]
  rcases i with _ | n
  · have h0 : ∑ x ∈ s, a x • quotBasisElem K x = a none • cQuot K := by
      rw [Finset.sum_eq_single none (fun x hx hne ↦ by
        rcases x with _ | m
        · exact (hne rfl).elim
        · rw [quotBasisElem_some, hsome m hx, zero_smul]) (fun h ↦ (h hi).elim),
        quotBasisElem_none]
    exact (smul_cQuot_eq_zero K).mp (h0 ▸ ha)
  · exact hsome n hi

theorem span_quotBasisElem_eq_top : Submodule.span K (Set.range (quotBasisElem K)) = ⊤ := by
  rw [eq_top_iff]; intro q _; obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ (sLieIdeal K) q
  have hx : x ∈ Submodule.span K (Set.range (unitalPathBasisElem K)) :=
    (span_unitalPathBasisElem_eq_top K).symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ ↦
      (sLieIdeal K).mkQ y ∈ Submodule.span K (Set.range (quotBasisElem K)))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨p, rfl⟩; rcases p with k | ⟨i, j⟩
  · exact Submodule.subset_span ⟨some k, by rw [quotBasisElem_some, mkQ_unitalPathBasisElem_inl]⟩
  · rw [unitalPathBasisElem_inr]
    have hdiff : FMat K i j - (if i = j then (1 : K) else 0) • wIdem K ∈ sSubmodule K := by
      by_cases hij : i = j
      · subst hij; simpa [FMat_zero_zero] using FMat_diag_sub_mem_sSubmodule K i 0
      · simpa [hij] using FMat_of_ne_mem_sSubmodule K hij
    have hmk : (sLieIdeal K).mkQ (FMat K i j) = (if i = j then (1 : K) else 0) • cQuot K := by
      rw [← mkQ_wIdem, ← sub_eq_zero, ← map_smul, ← map_sub, mkQ_eq_zero_iff]; exact hdiff
    rw [hmk]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, quotBasisElem_none K⟩)

/-- The `K`-basis `{c} ∪ {z_n : n ∈ ℤ}` of the quotient `T_K / s`. -/
noncomputable def quotBasis : Module.Basis (Option ℤ) K (ToeplitzAlgebra K ⧸ sLieIdeal K) :=
  Module.Basis.mk (linearIndependent_quotBasisElem K) (span_quotBasisElem_eq_top K).ge

@[simp] theorem quotBasis_apply (x : Option ℤ) : quotBasis K x = quotBasisElem K x :=
  congrFun (Module.Basis.coe_mk _ _) x

/-- The subspace `V = span_K {z_n : n ∈ ℤ}` of `T_K / s`. -/
noncomputable def VSubmodule : Submodule K (ToeplitzAlgebra K ⧸ sLieIdeal K) :=
  Submodule.span K (Set.range (zQuot K))

theorem VSubmodule_def : VSubmodule K = Submodule.span K (Set.range (zQuot K)) := by
  rw [VSubmodule]

theorem zQuot_mem_VSubmodule (n : ℤ) : zQuot K n ∈ VSubmodule K := by
  rw [VSubmodule_def]; exact Submodule.subset_span ⟨n, rfl⟩

/-- The one-dimensional central subspace `K c` of `T_K / s`. -/
noncomputable def cSubmodule : Submodule K (ToeplitzAlgebra K ⧸ sLieIdeal K) :=
  Submodule.span K {cQuot K}

theorem cSubmodule_def : cSubmodule K = Submodule.span K {cQuot K} := by rw [cSubmodule]

theorem cQuot_mem_cSubmodule : cQuot K ∈ cSubmodule K := by
  rw [cSubmodule_def]; exact Submodule.subset_span rfl

/-- The `K`-basis `{z_n : n ∈ ℤ}` of `VSubmodule K`. -/
noncomputable def VBasis : Module.Basis ℤ K (VSubmodule K) :=
  Module.Basis.mk (v := fun n : ℤ ↦ ⟨zQuot K n, zQuot_mem_VSubmodule K n⟩)
    (LinearIndependent.of_comp (VSubmodule K).subtype
      ((linearIndependent_quotBasisElem K).comp some (@Option.some_injective ℤ)))
    (by
      rintro ⟨x, hx⟩ _; rw [VSubmodule_def] at hx
      refine Submodule.span_induction (p := fun y hy ↦ (⟨y, by rw [VSubmodule_def]; exact hy⟩ :
          VSubmodule K) ∈ Submodule.span K (Set.range fun n : ℤ ↦
          (⟨zQuot K n, zQuot_mem_VSubmodule K n⟩ : VSubmodule K)))
        (by rintro _ ⟨n, rfl⟩; exact Submodule.subset_span ⟨n, rfl⟩)
        (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun r _ _ ↦ Submodule.smul_mem _ r) hx)

@[simp] theorem VBasis_apply (n : ℤ) :
    (VBasis K n : ToeplitzAlgebra K ⧸ sLieIdeal K) = zQuot K n := by
  change ((Module.Basis.mk _ _ n : VSubmodule K) : ToeplitzAlgebra K ⧸ sLieIdeal K) = _
  exact congrArg Subtype.val (congrFun (Module.Basis.coe_mk _ _) n)

private theorem eq_sum_VBasis_repr (u : VSubmodule K) :
    u = ∑ m ∈ ((VBasis K).repr u).support, ((VBasis K).repr u) m • VBasis K m := by
  have hr := (VBasis K).linearCombination_repr u
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hr; exact hr.symm

private theorem eq_zero_of_mem_VSubmodule_of_laurentBar_eq_zero
    {v : ToeplitzAlgebra K ⧸ sLieIdeal K} (hv : v ∈ VSubmodule K) (hbar : laurentBar K v = 0) :
    v = 0 := by
  let c := (VBasis K).repr ⟨v, hv⟩
  have hsum : ∑ n ∈ c.support, c n • (T n : K[T;T⁻¹]) = 0 := by
    have hcoe := congrArg (VSubmodule K).subtype (eq_sum_VBasis_repr K ⟨v, hv⟩)
    simp only [Submodule.coe_subtype, map_sum, SetLike.val_smul, VBasis_apply] at hcoe
    have h1 := congrArg (laurentBar K) hcoe
    simp only [hbar, map_sum, map_smul, laurentBar_zQuot] at h1; exact h1.symm
  have hc0 : ∀ n ∈ c.support, c n = 0 := fun n hn ↦
    coeff_eq_zero_of_sum_smul_T K hsum hn fun _ _ h ↦ h
  exact congrArg Subtype.val (show (⟨v, hv⟩ : VSubmodule K) = 0 by
    rw [eq_sum_VBasis_repr K ⟨v, hv⟩]
    exact Finset.sum_eq_zero fun n hn ↦ by rw [hc0 n hn, zero_smul])

/-- Direct sum decomposition `T_K / s = V ⊕ K c`. -/
theorem isCompl_VSubmodule_cSubmodule : IsCompl (VSubmodule K) (cSubmodule K) := by
  refine isCompl_iff.mpr ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro y hyV hyc
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp (by rwa [cSubmodule_def] at hyc)
    exact eq_zero_of_mem_VSubmodule_of_laurentBar_eq_zero K hyV (by simp)
  · rw [codisjoint_iff, eq_top_iff, ← span_quotBasisElem_eq_top K, Submodule.span_le]
    rintro _ ⟨x, rfl⟩; rcases x with _ | n
    · exact Submodule.mem_sup_right (cQuot_mem_cSubmodule K)
    · exact Submodule.mem_sup_left (zQuot_mem_VSubmodule K n)

private theorem exists_add_smul_cQuot (x : ToeplitzAlgebra K ⧸ sLieIdeal K) :
    ∃ (u : VSubmodule K) (α : K), (u : ToeplitzAlgebra K ⧸ sLieIdeal K) + α • cQuot K = x := by
  obtain ⟨v, w, hv, hw, rfl⟩ :=
    (Submodule.codisjoint_iff_exists_add_eq.mp (isCompl_VSubmodule_cSubmodule K).codisjoint) x
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp (by rwa [cSubmodule_def] at hw)
  exact ⟨⟨v, hv⟩, α, rfl⟩

theorem cSubmodule_eq_ker_laurentBar : cSubmodule K = LinearMap.ker (laurentBar K) := by
  apply le_antisymm
  · rw [cSubmodule_def, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      LinearMap.mem_ker, laurentBar_cQuot]
  · intro x hx; obtain ⟨u, α, rfl⟩ := exists_add_smul_cQuot K x
    rw [LinearMap.mem_ker, map_add, map_smul, laurentBar_cQuot, smul_zero, add_zero] at hx
    rw [eq_zero_of_mem_VSubmodule_of_laurentBar_eq_zero K u.2 hx, zero_add]
    exact Submodule.smul_mem _ _ (cQuot_mem_cSubmodule K)

end QuotientStructure

/-! ### 2. Bracket formulas in `T / s` (`lem:bracket-quotient`) -/

section BracketQuotient

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

/-- For every `a > 0`, `e^a (e^*)^a = v - ∑_{r=0}^{a-1} e^r (f f^*) (e^*)^r`. -/
theorem eGen_pow_mul_eStar_pow_eq (a : ℕ) (ha : 0 < a) :
    eGen K ^ a * eStar K ^ a =
      vIdem K - ∑ r ∈ Finset.range a, eGen K ^ r * (fGen K * fStar K) * eStar K ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  induction k with
  | zero => simp [eGen_mul_eStar_eq]
  | succ k ih =>
    have hmul : eGen K ^ (k + 2) * eStar K ^ (k + 2) =
        eGen K * (eGen K ^ (k + 1) * eStar K ^ (k + 1)) * eStar K := by
      rw [pow_succ' (eGen K), pow_succ (eStar K)]; simp only [mul_assoc]
    rw [hmul, ih (Nat.succ_pos k), mul_sub, sub_mul, eGen_mul_vIdem, eGen_mul_eStar_eq,
      Finset.mul_sum, Finset.sum_mul]
    have hcongr : ∑ r ∈ Finset.range (k + 1),
        eGen K * (eGen K ^ r * (fGen K * fStar K) * eStar K ^ r) * eStar K =
        ∑ r ∈ Finset.range (k + 1),
          eGen K ^ (r + 1) * (fGen K * fStar K) * eStar K ^ (r + 1) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [pow_succ' (eGen K) r, pow_succ (eStar K) r]; simp only [mul_assoc]
    rw [hcongr, Finset.sum_range_succ'
      (fun r ↦ eGen K ^ r * (fGen K * fStar K) * eStar K ^ r) (k + 1)]
    simp only [pow_zero, one_mul, mul_one]; abel

theorem lie_eStar_pow_eGen_pow_eq_sum_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ⁅eStar K ^ a, eGen K ^ b⁆ = ∑ r ∈ Finset.range a, FMat K (b - a + r + 1) (r + 1) := by
  have hba : a + (b - a) = b := Nat.add_sub_cancel' hab
  have h1 : eStar K ^ a * eGen K ^ b = eGen K ^ (b - a) * vIdem K := by
    conv_lhs => rw [← hba, pow_add, ← mul_assoc, eStar_pow_mul_eGen_pow K ha]
    rw [eGen_pow_mul_vIdem]
  have h2 : eGen K ^ b * eStar K ^ a = eGen K ^ (b - a) * vIdem K -
      ∑ r ∈ Finset.range a, FMat K (b - a + r + 1) (r + 1) := by
    conv_lhs => rw [← hba, add_comm a (b - a), pow_add, mul_assoc,
      eGen_pow_mul_eStar_pow_eq K a ha, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, FMat_succ_succ]
  rw [LieRing.of_associative_ring_bracket, h1, h2]; abel

theorem lie_eStar_pow_eGen_pow_eq_sum_of_lt {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    ⁅eStar K ^ a, eGen K ^ b⁆ = ∑ r ∈ Finset.range b, FMat K (r + 1) (r + a - b + 1) := by
  have hab : (a - b) + b = a := Nat.sub_add_cancel hba.le
  have h1 : eStar K ^ a * eGen K ^ b = vIdem K * eStar K ^ (a - b) := by
    conv_lhs => rw [← hab, pow_add, mul_assoc, eStar_pow_mul_eGen_pow K hb, eStar_pow_mul_vIdem]
  have h2 : eGen K ^ b * eStar K ^ a = vIdem K * eStar K ^ (a - b) -
      ∑ r ∈ Finset.range b, FMat K (r + 1) (r + a - b + 1) := by
    conv_lhs => rw [← hab, add_comm (a - b) b, pow_add, ← mul_assoc,
      eGen_pow_mul_eStar_pow_eq K b hb, sub_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [mul_assoc (eGen K ^ r * (fGen K * fStar K)), ← pow_add,
        show r + (a - b) = r + a - b by omega, FMat_succ_succ]
  rw [LieRing.of_associative_ring_bracket, h1, h2]; abel

@[simp] theorem lie_cQuot_eq_zero (x : ToeplitzAlgebra K ⧸ sLieIdeal K) :
    ⁅cQuot K, x⁆ = 0 := by
  obtain ⟨a, rfl⟩ := LieIdeal.surjective_mkQ (sLieIdeal K) x
  rw [← mkQ_wIdem, ← LieHom.map_lie, mkQ_eq_zero_iff]
  have ha : a ∈ Submodule.span K (Set.range (unitalPathBasisElem K)) :=
    (span_unitalPathBasisElem_eq_top K).symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [lie_add]; exact Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by rw [lie_smul]; exact Submodule.smul_mem _ r hu) ha
  rintro _ ⟨p, rfl⟩; rcases p with ((_ | m) | n) | ⟨i, j⟩
  · simp [LieRing.of_associative_ring_bracket]
  · rw [Int.ofNat_eq_natCast, unitalPathBasisElem_inl_succ, LieRing.of_associative_ring_bracket]
    have h1 : wIdem K * eGen K ^ (m + 1) = 0 := by
      rw [pow_succ', ← mul_assoc, wIdem_mul_eGen, zero_mul]
    have h2 : eGen K ^ (m + 1) * wIdem K = 0 := by
      rw [pow_succ, mul_assoc, eGen_mul_wIdem, mul_zero]
    rw [h1, h2, sub_self]; exact Submodule.zero_mem _
  · rw [unitalPathBasisElem_inl_negSucc, LieRing.of_associative_ring_bracket]
    have h1 : wIdem K * eStar K ^ (n + 1) = 0 := by
      rw [pow_succ', ← mul_assoc, wIdem_mul_eStar, zero_mul]
    have h2 : eStar K ^ (n + 1) * wIdem K = 0 := by
      rw [pow_succ, mul_assoc, eStar_mul_wIdem, mul_zero]
    rw [h1, h2, sub_self]; exact Submodule.zero_mem _
  · rw [unitalPathBasisElem_inr, LieRing.of_associative_ring_bracket]
    exact mul_sub_mul_mem_sSubmodule K (wIdem_mem_FSubmodule K) (FMat_mem_FSubmodule K i j)

@[simp] theorem lie_eq_zero_cQuot (x : ToeplitzAlgebra K ⧸ sLieIdeal K) :
    ⁅x, cQuot K⁆ = 0 := by rw [← lie_skew, lie_cQuot_eq_zero, neg_zero]

theorem lie_cQuot_zQuot (n : ℤ) : ⁅cQuot K, zQuot K n⁆ = 0 :=
  lie_cQuot_eq_zero K (zQuot K n)

private theorem lie_zQuot_negSucc_natCast_succ (a b : ℕ) :
    ⁅zQuot K (Int.negSucc a), zQuot K ((b + 1 : ℕ) : ℤ)⁆ =
      if a = b then ((a + 1 : ℕ) : K) • cQuot K else 0 := by
  rw [← mkQ_unitalPathBasisElem_inl, ← mkQ_unitalPathBasisElem_inl,
    unitalPathBasisElem_inl_negSucc, unitalPathBasisElem_inl_succ, ← LieHom.map_lie]
  rcases Nat.lt_trichotomy a b with hab | rfl | hba
  · rw [lie_eStar_pow_eGen_pow_eq_sum_of_le K (Nat.succ_pos a) (Nat.succ_le_succ hab.le),
      ite_eq_right_iff.mpr fun h ↦ absurd h hab.ne, mkQ_eq_zero_iff]
    exact Submodule.sum_mem _ fun r _ ↦ FMat_of_ne_mem_sSubmodule K (by omega)
  · rw [lie_eStar_pow_eGen_pow_eq_sum_of_le K (Nat.succ_pos a) le_rfl,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [Nat.sub_self, zero_add, map_sum]
    have hterm : ∀ r ∈ Finset.range (a + 1), (sLieIdeal K).mkQ (FMat K (r + 1) (r + 1)) =
        cQuot K := fun r _ ↦ by
      rw [← mkQ_wIdem, ← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff, ← FMat_zero_zero K]
      exact FMat_diag_sub_mem_sSubmodule K (r + 1) 0
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul K]
  · rw [lie_eStar_pow_eGen_pow_eq_sum_of_lt K (Nat.succ_pos b) (Nat.succ_lt_succ hba),
      ite_eq_right_iff.mpr fun h ↦ absurd h hba.ne', mkQ_eq_zero_iff]
    exact Submodule.sum_mem _ fun r _ ↦ FMat_of_ne_mem_sSubmodule K (by omega)

private theorem lie_zQuot_of_comm {m n : ℤ}
    (hxy : unitalPathBasisElem K (.inl m) * unitalPathBasisElem K (.inl n) =
      unitalPathBasisElem K (.inl n) * unitalPathBasisElem K (.inl m)) (hmn : m + n ≠ 0) :
    ⁅zQuot K m, zQuot K n⁆ = if m + n = 0 then (-((m : ℤ) : K)) • cQuot K else 0 := by
  rw [← mkQ_unitalPathBasisElem_inl, ← mkQ_unitalPathBasisElem_inl, ← LieHom.map_lie,
    LieRing.of_associative_ring_bracket, hxy, sub_self, map_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h hmn]

private theorem lie_zQuot_zero (k : ℤ) : ⁅zQuot K 0, zQuot K k⁆ = 0 := by
  rw [← mkQ_unitalPathBasisElem_inl, ← mkQ_unitalPathBasisElem_inl, ← LieHom.map_lie,
    unitalPathBasisElem_inl_zero, LieRing.of_associative_ring_bracket, one_mul, mul_one,
    sub_self, map_zero]

/-- Bracket formula in `T_K / s` (`lem:bracket-quotient`): `[z_m, z_n] = -m δ_{m+n,0} c`. -/
theorem lie_zQuot_zQuot (m n : ℤ) :
    ⁅zQuot K m, zQuot K n⁆ = if m + n = 0 then (-((m : ℤ) : K)) • cQuot K else 0 := by
  by_cases hm : m = 0
  · subst hm; rw [lie_zQuot_zero]; simp
  by_cases hn : n = 0
  · subst hn; rw [← lie_skew, lie_zQuot_zero, neg_zero]; simp [add_zero, hm]
  rcases m with (_ | a) | a <;> rcases n with (_ | b) | b <;>
    try (first | exact (hm rfl).elim | exact (hn rfl).elim)
  · exact lie_zQuot_of_comm K (by
      simp only [Int.ofNat_eq_natCast, unitalPathBasisElem_inl_succ]
      exact ((Commute.refl (eGen K)).pow_pow (a + 1) (b + 1)).eq)
      (by simp only [Int.ofNat_eq_natCast]; omega)
  · rw [Int.ofNat_eq_natCast, ← lie_skew, lie_zQuot_negSucc_natCast_succ]
    by_cases hab : b = a
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, ← neg_smul]
      congr 1; push_cast; ring
    · have hne : ((a + 1 : ℕ) : ℤ) + Int.negSucc b ≠ 0 := by simp [Int.negSucc_eq]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, neg_zero]
  · rw [Int.ofNat_eq_natCast, lie_zQuot_negSucc_natCast_succ]
    by_cases hab : a = b
    · subst hab; simp [Int.negSucc_eq]
    · have hne : Int.negSucc a + ((b + 1 : ℕ) : ℤ) ≠ 0 := by simp [Int.negSucc_eq]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · exact lie_zQuot_of_comm K (by
      rw [unitalPathBasisElem_inl_negSucc, unitalPathBasisElem_inl_negSucc]
      exact ((Commute.refl (eStar K)).pow_pow (a + 1) (b + 1)).eq)
      (by simp only [Int.negSucc_eq]; omega)

end BracketQuotient

/-! ### 3. Alternating form `β`, radical, and center of `T / s` -/

section BilinearFormAndCenter

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRingBeta

variable (K : Type u) [CommRing K]

/-- The alternating bilinear form `β : V × V → K` defined on the basis `{z_n}` by
`β(z_m, z_n) = -m δ_{m+n,0}`. -/
noncomputable def betaForm : LinearMap.BilinForm K (VSubmodule K) :=
  (VBasis K).constr K fun m : ℤ ↦
    (VBasis K).constr K fun n : ℤ ↦ if m + n = 0 then -((m : ℤ) : K) else 0

theorem betaForm_def :
    betaForm K = (VBasis K).constr K fun m : ℤ ↦
      (VBasis K).constr K fun n : ℤ ↦ if m + n = 0 then -((m : ℤ) : K) else 0 := by
  rw [betaForm]

@[simp] theorem betaForm_VBasis (m n : ℤ) :
    betaForm K (VBasis K m) (VBasis K n) = if m + n = 0 then -((m : ℤ) : K) else 0 := by
  rw [betaForm_def, Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- Bracket on `VSubmodule K`: `[u, v] = β(u, v) c`. -/
theorem bracket_quot_VSubmodule (u v : VSubmodule K) :
    ⁅(u : ToeplitzAlgebra K ⧸ sLieIdeal K), (v : ToeplitzAlgebra K ⧸ sLieIdeal K)⁆ =
      betaForm K u v • cQuot K := by
  let f : VSubmodule K →ₗ[K] VSubmodule K →ₗ[K] ToeplitzAlgebra K ⧸ sLieIdeal K :=
    LinearMap.mk₂ K (fun u v ↦ ⁅(u : ToeplitzAlgebra K ⧸ sLieIdeal K),
        (v : ToeplitzAlgebra K ⧸ sLieIdeal K)⁆)
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
  let g : VSubmodule K →ₗ[K] VSubmodule K →ₗ[K] ToeplitzAlgebra K ⧸ sLieIdeal K :=
    LinearMap.mk₂ K (fun u v ↦ betaForm K u v • cQuot K)
      (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [smul_smul])
      (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [smul_smul])
  have h1 : f = g := (VBasis K).ext fun m ↦ (VBasis K).ext fun n ↦ by
    change ⁅(VBasis K m : ToeplitzAlgebra K ⧸ sLieIdeal K),
      (VBasis K n : ToeplitzAlgebra K ⧸ sLieIdeal K)⁆ =
      betaForm K (VBasis K m) (VBasis K n) • cQuot K
    rw [VBasis_apply, VBasis_apply, lie_zQuot_zQuot, betaForm_VBasis]; split_ifs <;> simp
  exact DFunLike.congr_fun (DFunLike.congr_fun h1 u) v

theorem betaForm_isAlt : (betaForm K).IsAlt := fun x ↦
  (smul_cQuot_eq_zero K).mp (by rw [← bracket_quot_VSubmodule, lie_self])

theorem betaForm_isRefl : (betaForm K).IsRefl := (betaForm_isAlt K).isRefl

/-- The radical `rad(β) = {u ∈ V : β(u, v) = 0 for all v ∈ V}`. -/
noncomputable def radBeta : Submodule K (VSubmodule K) := (betaForm K).orthogonal ⊤

theorem radBeta_def : radBeta K = (betaForm K).orthogonal ⊤ := by rw [radBeta]

theorem mem_radBeta_iff {u : VSubmodule K} :
    u ∈ radBeta K ↔ ∀ v : VSubmodule K, betaForm K u v = 0 := by
  rw [radBeta_def, LinearMap.BilinForm.mem_orthogonal_iff]
  exact ⟨fun h v ↦ (betaForm_isRefl K).eq_zero (h v Submodule.mem_top),
    fun h v _ ↦ (betaForm_isRefl K).eq_zero (h v)⟩

private theorem betaForm_apply_VBasis (u : VSubmodule K) (n : ℤ) :
    betaForm K u (VBasis K n) = (n : K) * (VBasis K).repr u (-n) := by
  conv_lhs => rw [eq_sum_VBasis_repr K u, map_sum, LinearMap.sum_apply]
  have hterm : ∀ m ∈ ((VBasis K).repr u).support,
      betaForm K (((VBasis K).repr u) m • VBasis K m) (VBasis K n) =
        if m = -n then (n : K) * ((VBasis K).repr u) (-n) else 0 := fun m _ ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, betaForm_VBasis]
    by_cases hmn : m = -n
    · subst hmn; simp [mul_comm]
    · simp [hmn, show m + n ≠ 0 from fun h ↦ hmn (eq_neg_of_add_eq_zero_left h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hn]

theorem mem_radBeta_iff_repr {u : VSubmodule K} :
    u ∈ radBeta K ↔ ∀ k : ℤ, (k : K) * (VBasis K).repr u k = 0 := by
  rw [mem_radBeta_iff]; refine ⟨fun h k ↦ ?_, fun h v ↦ ?_⟩
  · have hk := h (VBasis K (-k))
    rwa [betaForm_apply_VBasis, neg_neg, Int.cast_neg, neg_mul, neg_eq_zero] at hk
  · rw [eq_sum_VBasis_repr K v, map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hn := h (-n); rw [Int.cast_neg, neg_mul, neg_eq_zero] at hn
    rw [map_smul, smul_eq_mul, betaForm_apply_VBasis, hn, mul_zero]

/-- The center `Z(T_K / s)` equals `rad(β) ⊕ K c`. -/
theorem center_quotient_eq :
    (LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K)).toSubmodule =
      (radBeta K).map (VSubmodule K).subtype ⊔ cSubmodule K := by
  apply le_antisymm
  · intro x hx; obtain ⟨u, α, rfl⟩ := exists_add_smul_cQuot K x
    have huc : (u : ToeplitzAlgebra K ⧸ sLieIdeal K) ∈
        LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K) := by
      have hwc : α • cQuot K ∈ LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K) :=
        fun y ↦ by rw [lie_smul, lie_eq_zero_cQuot, smul_zero]
      simpa using (LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K)).sub_mem hx hwc
    have hu_rad : u ∈ radBeta K := (mem_radBeta_iff K).mpr fun v ↦ (smul_cQuot_eq_zero K).mp
      (by rw [← bracket_quot_VSubmodule, ← lie_skew, huc (v : _), neg_zero])
    exact Submodule.add_mem_sup ⟨u, hu_rad, rfl⟩ (Submodule.smul_mem _ _ (cQuot_mem_cSubmodule K))
  · refine sup_le ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩ y; obtain ⟨v, α, rfl⟩ := exists_add_smul_cQuot K y
      rw [Submodule.coe_subtype, add_lie, smul_lie, lie_cQuot_eq_zero, smul_zero, add_zero,
        bracket_quot_VSubmodule, (betaForm_isRefl K).eq_zero ((mem_radBeta_iff K).mp hu v),
        zero_smul]
    · rw [cSubmodule_def, Submodule.span_le, Set.singleton_subset_iff]
      exact fun y ↦ lie_eq_zero_cQuot K y

end CommRingBeta

section FieldBeta

variable (K : Type u) [Field K]

/-- In characteristic `0`, `rad(β) = K z_0`. -/
theorem radBeta_eq_span_zero_of_charZero [CharZero K] :
    radBeta K = Submodule.span K {VBasis K 0} := by
  apply le_antisymm
  · intro u hu; have hcoeff := (mem_radBeta_iff_repr K).mp hu
    rw [eq_sum_VBasis_repr K u]; refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    by_cases hk0 : k = 0
    · subst hk0; exact Submodule.subset_span rfl
    · have hkne : (k : K) ≠ 0 := by simpa [Int.cast_eq_zero] using hk0
      exact absurd ((mul_eq_zero.mp (hcoeff k)).resolve_left hkne)
        (Finsupp.mem_support_iff.mp hk)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_radBeta_iff_repr]
    intro k; rw [(VBasis K).repr_self, Finsupp.single_apply]; split_ifs with h <;> simp_all

/-- In characteristic `p > 0`, `rad(β) = span_K {z_{mp} : m ∈ ℤ}`. -/
theorem radBeta_eq_span_of_charP (p : ℕ) [CharP K p] (_hp : 0 < p) :
    radBeta K = Submodule.span K (Set.range fun m : ℤ ↦ VBasis K (m * p)) := by
  apply le_antisymm
  · intro u hu; have hcoeff := (mem_radBeta_iff_repr K).mp hu
    rw [eq_sum_VBasis_repr K u]; refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    have hcast : (k : K) = 0 :=
      (mul_eq_zero.mp (hcoeff k)).resolve_right (Finsupp.mem_support_iff.mp hk)
    obtain ⟨m, rfl⟩ := (CharP.intCast_eq_zero_iff K p k).mp hcast
    exact Submodule.subset_span ⟨m, by rw [mul_comm]⟩
  · rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, mem_radBeta_iff_repr]; intro k
    rw [(VBasis K).repr_self, Finsupp.single_apply]
    split_ifs with h
    · rw [← h, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, mul_zero, zero_mul]
    · rw [mul_zero]

end FieldBeta

end BilinearFormAndCenter

/-! ### 4. Lie ideals of Heisenberg-type Lie algebras (`lem:heisenberg-ideals`) -/

section HeisenbergIdeals

variable {K : Type u} [Field K] {H : Type v} [LieRing H] [LieAlgebra K H]
variable (V : Submodule K H) (c : H)
variable (hcompl : IsCompl V (Submodule.span K {c}))
variable (beta : LinearMap.BilinForm K V)
variable (hbracket : ∀ u v : V, ⁅(u : H), (v : H)⁆ = beta u v • c)
variable (hc_central : ∀ x : H, ⁅c, x⁆ = 0)

/-- Every subspace contained in `Z(H)` is a Lie ideal of `H` (`lem:heisenberg-ideals`). -/
theorem heisenberg_center_submodule_isLieIdeal {S : Submodule K H}
    (hS : S ≤ (LieAlgebra.center K H).toSubmodule) :
    ∃ J : LieIdeal K H, J.toSubmodule = S := by
  refine ⟨{ __ := S, lie_mem := fun {a x} hx ↦ ?_ }, rfl⟩
  change ⁅a, x⁆ ∈ S; rw [hS hx a]; exact S.zero_mem

include hcompl hbracket hc_central in
/-- Every subspace `K c ⊕ W` with `W ≤ V` is a Lie ideal of `H` (`lem:heisenberg-ideals`). -/
theorem heisenberg_submodule_isLieIdeal (W : Submodule K V) :
    ∃ J : LieIdeal K H, J.toSubmodule = Submodule.span K {c} ⊔ W.map V.subtype := by
  let S : Submodule K H := Submodule.span K {c} ⊔ W.map V.subtype
  refine ⟨{ __ := S, lie_mem := fun {a x} hx ↦ ?_ }, rfl⟩
  change ⁅a, x⁆ ∈ S
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨u, zc, hu, hzc, hua⟩ :=
    (Submodule.codisjoint_iff_exists_add_eq.mp hcompl.codisjoint) a
  obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hzc
  have h1 : ⁅a, α • c⁆ = 0 := by rw [lie_smul, ← lie_skew, hc_central a, neg_zero, smul_zero]
  have h2 : ⁅a, (w : H)⁆ = beta ⟨u, hu⟩ w • c := by
    rw [← hua, add_lie, smul_lie, hc_central, smul_zero, add_zero]; exact hbracket ⟨u, hu⟩ w
  rw [lie_add, Submodule.coe_subtype, h1, zero_add, h2]
  exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

include hcompl hbracket hc_central in
/-- Classification of Lie ideals of a Heisenberg-type Lie algebra `H = V ⊕ K c`
(`lem:heisenberg-ideals`). -/
theorem heisenberg_lieIdeal_iff (J : LieIdeal K H) :
    J.toSubmodule ≤ (LieAlgebra.center K H).toSubmodule ∨
      ∃ W : Submodule K V, J.toSubmodule = Submodule.span K {c} ⊔ W.map V.subtype := by
  by_cases hZ : J.toSubmodule ≤ (LieAlgebra.center K H).toSubmodule
  · exact Or.inl hZ
  · right
    obtain ⟨x, hxJ, hxZ⟩ : ∃ x ∈ J, x ∉ LieAlgebra.center K H := by
      by_contra h; exact hZ fun x hx ↦ by_contra fun hxZ ↦ h ⟨x, hx, hxZ⟩
    obtain ⟨u, w, hu, hw, hux⟩ := (Submodule.codisjoint_iff_exists_add_eq.mp hcompl.codisjoint) x
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hc_center : ∀ z : H, ⁅z, c⁆ = 0 := fun z ↦ by
      rw [← lie_skew, hc_central z, neg_zero]
    have huZ : u ∉ LieAlgebra.center K H := fun hu_mem ↦ hxZ <| by
      rw [← hux]; exact (LieAlgebra.center K H).add_mem hu_mem
        ((LieAlgebra.center K H).smul_mem α hc_center)
    rw [LieModule.mem_maxTrivSubmodule] at huZ
    obtain ⟨y, hyu⟩ : ∃ y : H, ⁅y, u⁆ ≠ 0 := by
      by_contra h; exact huZ fun y ↦ by_contra fun hy ↦ h ⟨y, hy⟩
    obtain ⟨v, z, hv, hz, hvy⟩ := (Submodule.codisjoint_iff_exists_add_eq.mp hcompl.codisjoint) y
    obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hvu : ⁅v, u⁆ = ⁅y, u⁆ := by
      rw [← hvy, add_lie, smul_lie, hc_central, smul_zero, add_zero]
    have hbeta_ne : beta ⟨v, hv⟩ ⟨u, hu⟩ ≠ 0 := fun h0 ↦
      (hvu.symm ▸ hyu) (by rw [hbracket ⟨v, hv⟩ ⟨u, hu⟩, h0, zero_smul])
    have hxv : ⁅v, x⁆ = beta ⟨v, hv⟩ ⟨u, hu⟩ • c := by
      rw [← hux, lie_add, lie_smul, hc_center, smul_zero, add_zero]
      exact hbracket ⟨v, hv⟩ ⟨u, hu⟩
    have hcJ : c ∈ J := by
      have hmem : ⁅v, x⁆ ∈ J := J.lie_mem hxJ; rw [hxv] at hmem
      simpa [smul_smul, inv_mul_cancel₀ hbeta_ne] using J.smul_mem (beta ⟨v, hv⟩ ⟨u, hu⟩)⁻¹ hmem
    refine ⟨J.toSubmodule.comap V.subtype, le_antisymm ?_ ?_⟩
    · intro z hzJ
      obtain ⟨uz, wz, huz, hwz, rfl⟩ :=
        (Submodule.codisjoint_iff_exists_add_eq.mp hcompl.codisjoint) z
      obtain ⟨δ, rfl⟩ := Submodule.mem_span_singleton.mp hwz
      have huzJ : uz ∈ J := by simpa using J.sub_mem hzJ (J.smul_mem δ hcJ)
      rw [add_comm uz _]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        ⟨⟨uz, huz⟩, huzJ, rfl⟩
    · exact sup_le (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hcJ)
        (by rintro _ ⟨u', hu', rfl⟩; exact hu')

include hcompl hbracket hc_central in
/-- Exact characterization of submodules of `H` that are Lie ideals (`lem:heisenberg-ideals`). -/
theorem heisenberg_submodule_iff_isLieIdeal (S : Submodule K H) :
    (∃ J : LieIdeal K H, J.toSubmodule = S) ↔
      S ≤ (LieAlgebra.center K H).toSubmodule ∨
        ∃ W : Submodule K V, S = Submodule.span K {c} ⊔ W.map V.subtype :=
  ⟨fun ⟨J, hJ⟩ ↦ hJ ▸ heisenberg_lieIdeal_iff V c hcompl beta hbracket hc_central J,
    by rintro (hZ | ⟨W, rfl⟩)
       · exact heisenberg_center_submodule_isLieIdeal hZ
       · exact heisenberg_submodule_isLieIdeal V c hcompl beta hbracket hc_central W⟩

end HeisenbergIdeals

/-! ### 5. Subspace `P_K`, Classification (`thm:classification`, `cor:char0`, `cor:charpos`),
and Inclusion Relations -/

section Classification

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRingDefs

variable (K : Type u) [CommRing K]

/-- The subspace `P_K ≤ T_K` controlling non-`F`-containing Lie ideals above `s`:
`P_K = K 1` if `char K = 0`, and `P_K = span_K {1, e^{mℓ}, (e^*)^{mℓ} : m ≥ 1}` if
`char K = ℓ > 0`. -/
noncomputable def PKSubmodule : Submodule K (ToeplitzAlgebra K) :=
  if ringChar K = 0 then Submodule.span K {(1 : ToeplitzAlgebra K)}
  else Submodule.span K ({(1 : ToeplitzAlgebra K)} ∪
    Set.range (fun m : ℕ ↦ eGen K ^ ((m + 1) * ringChar K)) ∪
    Set.range (fun m : ℕ ↦ eStar K ^ ((m + 1) * ringChar K)))

theorem PKSubmodule_def :
    PKSubmodule K = if ringChar K = 0 then Submodule.span K {(1 : ToeplitzAlgebra K)}
      else Submodule.span K ({(1 : ToeplitzAlgebra K)} ∪
        Set.range (fun m : ℕ ↦ eGen K ^ ((m + 1) * ringChar K)) ∪
        Set.range (fun m : ℕ ↦ eStar K ^ ((m + 1) * ringChar K))) := by
  rw [PKSubmodule]

theorem PKSubmodule_eq_of_charZero [CharZero K] :
    PKSubmodule K = Submodule.span K {(1 : ToeplitzAlgebra K)} := by
  rw [PKSubmodule_def, ite_eq_left_iff]; exact fun h ↦ (h ringChar.eq_zero).elim

theorem PKSubmodule_eq_of_charP (p : ℕ) [CharP K p] (hp : 0 < p) :
    PKSubmodule K = Submodule.span K ({(1 : ToeplitzAlgebra K)} ∪
      Set.range (fun m : ℕ ↦ eGen K ^ ((m + 1) * p)) ∪
      Set.range (fun m : ℕ ↦ eStar K ^ ((m + 1) * p))) := by
  rw [PKSubmodule_def, ringChar.eq K p, ite_eq_right_iff]; exact fun h ↦ (hp.ne' h).elim

theorem one_mem_PKSubmodule : (1 : ToeplitzAlgebra K) ∈ PKSubmodule K := by
  rw [PKSubmodule_def]; split_ifs
  · exact Submodule.subset_span (Set.mem_singleton _)
  · exact Submodule.subset_span (Or.inl (Or.inl (Set.mem_singleton _)))

private noncomputable def unitalPathInlSpan : Submodule K (ToeplitzAlgebra K) :=
  Submodule.span K (Set.range fun k : ℤ ↦ unitalPathBasisElem K (.inl k))

private theorem unitalPathInlSpan_disjoint_FSubmodule :
    Disjoint (unitalPathInlSpan K) (FSubmodule K) := by
  rw [Submodule.disjoint_def]; intro x hxInl hxF
  obtain ⟨c, hcx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxInl
  have hrho : laurentHom K x = 0 := (mem_ker_laurentHom_iff K).mpr hxF
  rw [← hcx, Finsupp.sum, map_sum] at hrho
  simp only [map_smul, laurentHom_unitalPathBasisElem_inl] at hrho
  have hc0 : ∀ k ∈ c.support, c k = 0 := fun k hk ↦
    coeff_eq_zero_of_sum_smul_T K hrho hk fun _ _ h ↦ h
  rw [← hcx, Finsupp.sum]; exact Finset.sum_eq_zero fun k hk ↦ by rw [hc0 k hk, zero_smul]

private theorem PKSubmodule_le_unitalPathInlSpan : PKSubmodule K ≤ unitalPathInlSpan K := by
  rw [PKSubmodule_def]; split_ifs with h0
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨0, unitalPathBasisElem_inl_zero K⟩
  · rw [Submodule.span_le]; rintro _ ((rfl | ⟨m, rfl⟩) | ⟨m, rfl⟩)
    · exact Submodule.subset_span ⟨0, unitalPathBasisElem_inl_zero K⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (Nat.succ_ne_zero m) h0)
      exact Submodule.subset_span ⟨((k + 1 : ℕ) : ℤ),
        by dsimp only; rw [unitalPathBasisElem_inl_succ, hk]⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (Nat.succ_ne_zero m) h0)
      exact Submodule.subset_span ⟨Int.negSucc k,
        by dsimp only; rw [unitalPathBasisElem_inl_negSucc, hk]⟩

theorem disjoint_PKSubmodule_span_wIdem :
    Disjoint (PKSubmodule K) (Submodule.span K {wIdem K}) := by
  refine (unitalPathInlSpan_disjoint_FSubmodule K).mono (PKSubmodule_le_unitalPathInlSpan K) ?_
  rw [Submodule.span_le, Set.singleton_subset_iff]; exact wIdem_mem_FSubmodule K

theorem disjoint_sSubmodule_PKSubmodule_sup_wIdem :
    Disjoint (sSubmodule K) (PKSubmodule K ⊔ Submodule.span K {wIdem K}) := by
  rw [Submodule.disjoint_def]; intro x hxs hxP
  obtain ⟨p, hp, w, hw, rfl⟩ := Submodule.mem_sup.mp hxP
  have hwF : w ∈ FSubmodule K :=
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (wIdem_mem_FSubmodule K))) hw
  have hpF : p ∈ FSubmodule K := by
    simpa using Submodule.sub_mem (FSubmodule K) (sSubmodule_le_FSubmodule K hxs) hwF
  have hp0 : p = 0 := (Submodule.disjoint_def.mp (unitalPathInlSpan_disjoint_FSubmodule K)) p
    (PKSubmodule_le_unitalPathInlSpan K hp) hpF
  rw [hp0, zero_add] at hxs ⊢
  exact (Submodule.disjoint_def.mp (disjoint_span_FMat00_sSubmodule K)) w
    (by rwa [FMat_zero_zero]) hxs

private theorem mkQ_zQuot_mem_center_of_cast_eq_zero {n : ℤ} (hn : (n : K) = 0) :
    (sLieIdeal K).mkQ (unitalPathBasisElem K (.inl n)) ∈
      LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K) := by
  rw [mkQ_unitalPathBasisElem_inl]; intro y
  obtain ⟨v, α, rfl⟩ := exists_add_smul_cQuot K y
  rw [add_lie, smul_lie, lie_cQuot_eq_zero, smul_zero, add_zero]
  have hbr : ⁅(v : ToeplitzAlgebra K ⧸ sLieIdeal K),
      (VBasis K n : ToeplitzAlgebra K ⧸ sLieIdeal K)⁆ = 0 := by
    rw [bracket_quot_VSubmodule, betaForm_apply_VBasis, hn, zero_mul, zero_smul]
  simpa [VBasis_apply] using hbr

private theorem mkQ_PKSubmodule_mem_center (x : ToeplitzAlgebra K)
    (hx : x ∈ PKSubmodule K ⊔ Submodule.span K {wIdem K}) :
    (sLieIdeal K).mkQ x ∈ LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K) := by
  have hle : PKSubmodule K ⊔ Submodule.span K {wIdem K} ≤
      (LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K)).toSubmodule.comap
        (sLieIdeal K).toSubmodule.mkQ := by
    refine sup_le ?_ (by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      change (sLieIdeal K).mkQ (wIdem K) ∈ LieAlgebra.center K _
      rw [mkQ_wIdem]; exact fun y ↦ lie_eq_zero_cQuot K y)
    rw [PKSubmodule_def]; split_ifs with h0
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      change (sLieIdeal K).mkQ (1 : ToeplitzAlgebra K) ∈ LieAlgebra.center K _
      rw [← unitalPathBasisElem_inl_zero]
      exact mkQ_zQuot_mem_center_of_cast_eq_zero K (n := 0) Int.cast_zero
    · rw [Submodule.span_le]
      have hrc : (ringChar K : K) = 0 := (ringChar.spec K (ringChar K)).mpr dvd_rfl
      rintro _ ((rfl | ⟨m, rfl⟩) | ⟨m, rfl⟩)
      · change (sLieIdeal K).mkQ (1 : ToeplitzAlgebra K) ∈ LieAlgebra.center K _
        rw [← unitalPathBasisElem_inl_zero]
        exact mkQ_zQuot_mem_center_of_cast_eq_zero K (n := 0) Int.cast_zero
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (Nat.succ_ne_zero m) h0)
        have hcast : ((k + 1 : ℕ) : K) = 0 := by
          rw [show k + 1 = (m + 1) * ringChar K from hk.symm, Nat.cast_mul, hrc, mul_zero]
        change (sLieIdeal K).mkQ (eGen K ^ ((m + 1) * ringChar K)) ∈ LieAlgebra.center K _
        rw [hk, ← unitalPathBasisElem_inl_succ]
        exact mkQ_zQuot_mem_center_of_cast_eq_zero K (n := ((k + 1 : ℕ) : ℤ))
          (by simpa using hcast)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (Nat.succ_ne_zero m) h0)
        have hcast : ((k + 1 : ℕ) : K) = 0 := by
          rw [show k + 1 = (m + 1) * ringChar K from hk.symm, Nat.cast_mul, hrc, mul_zero]
        change (sLieIdeal K).mkQ (eStar K ^ ((m + 1) * ringChar K)) ∈ LieAlgebra.center K _
        rw [hk, ← unitalPathBasisElem_inl_negSucc]
        exact mkQ_zQuot_mem_center_of_cast_eq_zero K (n := Int.negSucc k) (by
          rw [Int.negSucc_eq, Int.cast_neg, ← Int.natCast_add_one, Int.cast_natCast, hcast,
            neg_zero])
  exact hle hx

/-- The submodule `L(U) = s + U` inside `ToeplitzAlgebra K`. -/
noncomputable def LSubmodule (U : Submodule K (ToeplitzAlgebra K)) :
    Submodule K (ToeplitzAlgebra K) := sSubmodule K ⊔ U

theorem LSubmodule_def (U : Submodule K (ToeplitzAlgebra K)) :
    LSubmodule K U = sSubmodule K ⊔ U := by rw [LSubmodule]

@[simp] theorem mem_LSubmodule_iff {U : Submodule K (ToeplitzAlgebra K)}
    {x : ToeplitzAlgebra K} : x ∈ LSubmodule K U ↔ x ∈ sSubmodule K ⊔ U := Iff.rfl

/-- `L(U) = s + U` as a Lie ideal of `T_K^-` whenever `U ≤ P_K ⊕ K w`. -/
noncomputable def LLieIdeal {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) :
    LieIdeal K (ToeplitzAlgebra K) where
  __ := LSubmodule K U
  lie_mem := by
    intro a x hx; change ⁅a, x⁆ ∈ LSubmodule K U
    obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp hx; rw [lie_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left
      ((mem_sLieIdeal_iff K).mp ((sLieIdeal K).lie_mem ((mem_sLieIdeal_iff K).mpr hs)))) ?_
    have hcen := mkQ_PKSubmodule_mem_center K u (hU hu) ((sLieIdeal K).mkQ a)
    rw [← LieHom.map_lie, mkQ_eq_zero_iff] at hcen; exact Submodule.mem_sup_left hcen

@[simp] theorem LLieIdeal_toSubmodule {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) :
    (LLieIdeal K hU).toSubmodule = LSubmodule K U := by rw [LLieIdeal]

@[simp] theorem mem_LLieIdeal_iff {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) {x : ToeplitzAlgebra K} :
    x ∈ LLieIdeal K hU ↔ x ∈ LSubmodule K U := Iff.rfl

/-- The preimage submodule `J(W) = ρ⁻¹(W)` for `W ≤ K[t, t⁻¹]`. -/
noncomputable def JSubmodule (W : Submodule K K[T;T⁻¹]) : Submodule K (ToeplitzAlgebra K) :=
  W.comap (laurentHom K).toLinearMap

theorem JSubmodule_def (W : Submodule K K[T;T⁻¹]) :
    JSubmodule K W = W.comap (laurentHom K).toLinearMap := by rw [JSubmodule]

@[simp] theorem mem_JSubmodule_iff {W : Submodule K K[T;T⁻¹]} {x : ToeplitzAlgebra K} :
    x ∈ JSubmodule K W ↔ laurentHom K x ∈ W := Iff.rfl

/-- `J(W) = ρ⁻¹(W)` as a Lie ideal of `T_K^-`. -/
noncomputable def JLieIdeal (W : Submodule K K[T;T⁻¹]) : LieIdeal K (ToeplitzAlgebra K) where
  __ := JSubmodule K W
  lie_mem := fun {a x} _ ↦ by
    change laurentHom K ⁅a, x⁆ ∈ W
    rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, mul_comm (laurentHom K a),
      sub_self]; exact W.zero_mem

@[simp] theorem JLieIdeal_toSubmodule (W : Submodule K K[T;T⁻¹]) :
    (JLieIdeal K W).toSubmodule = JSubmodule K W := by rw [JLieIdeal]

@[simp] theorem mem_JLieIdeal_iff {W : Submodule K K[T;T⁻¹]} {x : ToeplitzAlgebra K} :
    x ∈ JLieIdeal K W ↔ laurentHom K x ∈ W := Iff.rfl

theorem FLieIdeal_le_JLieIdeal (W : Submodule K K[T;T⁻¹]) : FLieIdeal K ≤ JLieIdeal K W :=
  fun _ hx ↦ by
    rw [mem_JLieIdeal_iff, laurentHom_eq_zero_of_mem_FSubmodule K ((mem_FLieIdeal_iff K).mp hx)]
    exact W.zero_mem

theorem JLieIdeal_bot_eq_FLieIdeal : JLieIdeal K ⊥ = FLieIdeal K := by
  ext x; rw [mem_JLieIdeal_iff, Submodule.mem_bot, mem_ker_laurentHom_iff, mem_FLieIdeal_iff]

theorem inter_PKSubmodule_sup_wIdem_LSubmodule {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) :
    LSubmodule K U ⊓ (PKSubmodule K ⊔ Submodule.span K {wIdem K}) = U := by
  refine le_antisymm ?_ (le_inf le_sup_right hU)
  rintro x ⟨hxL, hxP⟩; obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp hxL
  have hsP : s ∈ PKSubmodule K ⊔ Submodule.span K {wIdem K} := by
    simpa using Submodule.sub_mem _ hxP (hU hu)
  rw [(Submodule.disjoint_def.mp (disjoint_sSubmodule_PKSubmodule_sup_wIdem K)) s hs hsP,
    zero_add]
  exact hu

theorem span_one_add_smul_wIdem_le (lam : K) :
    Submodule.span K {(1 : ToeplitzAlgebra K) + lam • wIdem K} ≤
      PKSubmodule K ⊔ Submodule.span K {wIdem K} := by
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.add_mem_sup (one_mem_PKSubmodule K)
    (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

/-- The Lie ideal `s + K(1 + λw)` for `λ ∈ K`. -/
noncomputable def lambdaLieIdeal (lam : K) : LieIdeal K (ToeplitzAlgebra K) :=
  LLieIdeal K (span_one_add_smul_wIdem_le K lam)

@[simp] theorem lambdaLieIdeal_toSubmodule (lam : K) :
    (lambdaLieIdeal K lam).toSubmodule =
      sSubmodule K ⊔ Submodule.span K {(1 : ToeplitzAlgebra K) + lam • wIdem K} := by
  rw [lambdaLieIdeal, LLieIdeal_toSubmodule, LSubmodule_def]

end CommRingDefs

section FieldClassification

variable (K : Type u) [Field K]

private theorem smul_eq_zero_of_notMem {M : Type*} [AddCommMonoid M] [Module K M]
    {S : Submodule K M} {x : M} (hx : x ∉ S) {a : K} (ha : a • x ∈ S) : a = 0 :=
  by_contra fun hne ↦ hx (by simpa [smul_smul, inv_mul_cancel₀ hne] using S.smul_mem a⁻¹ ha)

private theorem eq_span_of_le_span_ne_bot {M : Type*} [AddCommMonoid M] [Module K M]
    {S : Submodule K M} {x : M} (hle : S ≤ Submodule.span K {x}) (hne : S ≠ ⊥) :
    x ∈ S ∧ S = Submodule.span K {x} := by
  obtain ⟨y, hyS, hy0⟩ : ∃ y ∈ S, y ≠ 0 := by
    by_contra h; exact hne (eq_bot_iff.mpr fun z hz ↦ by_contra fun hz0 ↦ h ⟨z, hz, hz0⟩)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hle hyS)
  have hc : c ≠ 0 := fun h ↦ hy0 (by rw [h, zero_smul])
  have hxS : x ∈ S := by simpa [smul_smul, inv_mul_cancel₀ hc] using S.smul_mem c⁻¹ hyS
  exact ⟨hxS, le_antisymm hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS))⟩

/-- Over a field `K`, `π(P_K) = rad(β)`. -/
theorem map_mkQ_PKSubmodule_eq_radBeta :
    (PKSubmodule K).map (sLieIdeal K).toSubmodule.mkQ =
      (radBeta K).map (VSubmodule K).subtype := by
  by_cases h0 : ringChar K = 0
  · have hcp : CharP K 0 := h0 ▸ ringChar.charP K
    have _ : CharZero K := CharP.charP_to_charZero K
    rw [PKSubmodule_eq_of_charZero, radBeta_eq_span_zero_of_charZero, Submodule.map_span,
      Submodule.map_span, Set.image_singleton, Set.image_singleton]
    simp only [Submodule.mkQ_apply, Submodule.coe_subtype, VBasis_apply, zQuot_zero]
  · have hcp : CharP K (ringChar K) := ringChar.charP K
    have hp : 0 < ringChar K := Nat.pos_of_ne_zero h0
    rw [PKSubmodule_eq_of_charP K (ringChar K) hp,
      radBeta_eq_span_of_charP K (ringChar K) hp, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp]
    congr 1; ext q
    simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
      Submodule.mkQ_apply, Function.comp_def, Submodule.coe_subtype, VBasis_apply]
    constructor
    · rintro ⟨y, (rfl | ⟨m, rfl⟩) | ⟨m, rfl⟩, rfl⟩
      · exact ⟨0, by rw [zero_mul, zQuot_zero]⟩
      · refine ⟨((m + 1 : ℕ) : ℤ), ?_⟩
        rw [← Nat.cast_mul]; exact zQuot_natCast K ((m + 1) * ringChar K)
      · refine ⟨-((m + 1 : ℕ) : ℤ), ?_⟩
        rw [neg_mul, ← Nat.cast_mul]; exact zQuot_neg_natCast K ((m + 1) * ringChar K)
    · rintro ⟨k, rfl⟩; rcases k with (_ | m) | m
      · exact ⟨1, Or.inl (Or.inl rfl),
          by rw [Int.ofNat_eq_natCast, Nat.cast_zero, zero_mul, zQuot_zero]⟩
      · refine ⟨eGen K ^ ((m + 1) * ringChar K), Or.inl (Or.inr ⟨m, rfl⟩), ?_⟩
        rw [Int.ofNat_eq_natCast, ← Nat.cast_mul]
        exact (zQuot_natCast K ((m + 1) * ringChar K)).symm
      · refine ⟨eStar K ^ ((m + 1) * ringChar K), Or.inr ⟨m, rfl⟩, ?_⟩
        rw [Int.negSucc_eq, neg_mul, show ((m : ℤ) + 1) * ↑(ringChar K) =
          (((m + 1) * ringChar K : ℕ) : ℤ) by push_cast; rfl]
        exact (zQuot_neg_natCast K ((m + 1) * ringChar K)).symm

/-- The quotient map `π` restricts to a linear isomorphism `P_K ⊕ K w ≃ₗ[K] Z(T_K / s)`. -/
noncomputable def quotMapCenterEquiv :
    ↥(PKSubmodule K ⊔ Submodule.span K {wIdem K}) ≃ₗ[K]
      ↥(LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K)).toSubmodule := by
  have himg : (PKSubmodule K ⊔ Submodule.span K {wIdem K}).map (sLieIdeal K).toSubmodule.mkQ =
      (LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K)).toSubmodule := by
    rw [Submodule.map_sup, map_mkQ_PKSubmodule_eq_radBeta, center_quotient_eq, Submodule.map_span,
      Set.image_singleton, cSubmodule_def]; rfl
  let f : ↥(PKSubmodule K ⊔ Submodule.span K {wIdem K}) →ₗ[K]
      ↥(LieAlgebra.center K (ToeplitzAlgebra K ⧸ sLieIdeal K)).toSubmodule :=
    LinearMap.codRestrict _ ((sLieIdeal K).toSubmodule.mkQ.domRestrict _) fun x ↦ by
      rw [← himg]; exact Submodule.mem_map_of_mem x.2
  refine LinearEquiv.ofBijective f ⟨fun x y hxy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · ext1; have hmk : (sLieIdeal K).mkQ (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    rw [mkQ_eq_zero_iff] at hmk
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp
      (disjoint_sSubmodule_PKSubmodule_sup_wIdem K)) _ hmk (Submodule.sub_mem _ x.2 y.2))
  · rw [← himg] at hz; obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz; exact ⟨⟨x, hx⟩, rfl⟩

@[simp] theorem quotMapCenterEquiv_apply
    (x : ↥(PKSubmodule K ⊔ Submodule.span K {wIdem K})) :
    ((quotMapCenterEquiv K x : _) : ToeplitzAlgebra K ⧸ sLieIdeal K) =
      LieSubmodule.Quotient.mk x.1 := by
  rw [quotMapCenterEquiv]; rfl

private theorem wIdem_ne_zero : wIdem K ≠ 0 := fun h ↦ by
  have h00 : (⟨FMat K 0 0, FMat_mem_FSubmodule K 0 0⟩ : FSubmodule K) = 0 := by
    ext; change FMat K 0 0 = 0; rw [FMat_zero_zero, h]
  have htr := traceF_FMat K 0 0
  rw [h00, map_zero, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0] at htr
  exact one_ne_zero htr.symm

private theorem eq_zero_of_mem_center_inter_F {x : ToeplitzAlgebra K}
    (hc : x ∈ centerLieIdeal K) (hF : x ∈ FSubmodule K) : x = 0 := by
  obtain ⟨lam, rfl⟩ := (mem_centerLieIdeal_iff K).mp hc
  have hc0 := congrArg (fun p : K[T;T⁻¹] ↦ p.coeff 0) ((mem_ker_laurentHom_iff K).mpr hF)
  rw [coeff_zero_laurentHom_smul_one, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hc0
  rw [hc0, zero_smul]

private theorem not_FLieIdeal_le_of_eq_bot_or_center {L : LieIdeal K (ToeplitzAlgebra K)}
    (h : L = ⊥ ∨ L = centerLieIdeal K) : ¬ FLieIdeal K ≤ L := by
  rintro hFL; apply wIdem_ne_zero K
  have hw := hFL ((mem_FLieIdeal_iff K).mpr (wIdem_mem_FSubmodule K))
  rcases h with rfl | rfl
  · simpa using hw
  · exact eq_zero_of_mem_center_inter_F K hw (wIdem_mem_FSubmodule K)

private theorem FLieIdeal_le_of_sLieIdeal_le_of_wIdem_mem
    {L : LieIdeal K (ToeplitzAlgebra K)} (hsL : sLieIdeal K ≤ L) (hwL : wIdem K ∈ L) :
    FLieIdeal K ≤ L := by
  intro y hy; rw [mem_FLieIdeal_iff, FSubmodule_eq_span_FMat00_sup_s, FMat_zero_zero] at hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp ha
  exact L.add_mem (L.smul_mem α hwL) (hsL ((mem_sLieIdeal_iff K).mpr hb))

private theorem wIdem_mem_U_of_FLieIdeal_le_LLieIdeal {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K})
    (hFL : FLieIdeal K ≤ LLieIdeal K hU) : wIdem K ∈ U := by
  have hwL : wIdem K ∈ LSubmodule K U :=
    (mem_LLieIdeal_iff K hU).mp (hFL ((mem_FLieIdeal_iff K).mpr (wIdem_mem_FSubmodule K)))
  rw [← inter_PKSubmodule_sup_wIdem_LSubmodule K hU]
  exact ⟨hwL, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩

private theorem eq_JLieIdeal_of_FLieIdeal_le (L : LieIdeal K (ToeplitzAlgebra K))
    (hFL : FLieIdeal K ≤ L) :
    L = JLieIdeal K (L.toSubmodule.map (laurentHom K).toLinearMap) := by
  ext x; rw [mem_JLieIdeal_iff, Submodule.mem_map]
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hyL, hyx⟩ ↦ ?_⟩
  have hdiff : x - y ∈ FLieIdeal K := by
    rw [mem_FLieIdeal_iff, ← mem_ker_laurentHom_iff, map_sub]
    change laurentHom K x - (laurentHom K).toLinearMap y = 0; rw [hyx, sub_self]
  simpa using L.add_mem (hFL hdiff) hyL

private theorem wIdem_notMem_span_one_add_smul_wIdem (lam : K) :
    wIdem K ∉ Submodule.span K {(1 : ToeplitzAlgebra K) + lam • wIdem K} := by
  intro hw; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
  have hrho := congrArg (fun z ↦ (laurentHom K z).coeff 0) hc
  simp only [map_smul, map_add, laurentHom_wIdem, smul_zero, add_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hrho
  rw [← map_smul, coeff_zero_laurentHom_smul_one] at hrho
  rw [hrho, zero_smul] at hc; exact wIdem_ne_zero K hc.symm

/-- Classification of the Lie ideals of `T_K^-` (`thm:classification`). -/
theorem classification_lieIdeals (L : LieIdeal K (ToeplitzAlgebra K)) :
    L = ⊥ ∨ L = centerLieIdeal K ∨
      (∃ (U : Submodule K (ToeplitzAlgebra K))
        (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}),
        wIdem K ∉ U ∧ L = LLieIdeal K hU) ∨
      (∃ W : Submodule K K[T;T⁻¹], L = JLieIdeal K W) := by
  by_cases hcen : L ≤ LieAlgebra.center K (ToeplitzAlgebra K)
  · rw [center_toeplitz_eq] at hcen
    by_cases hbot : L = ⊥
    · exact Or.inl hbot
    · right; left; have hLsp : L.toSubmodule ≤ Submodule.span K {(1 : ToeplitzAlgebra K)} :=
        fun y hy ↦ by
          obtain ⟨lam, hlam⟩ := (mem_centerLieIdeal_iff K).mp (hcen hy)
          exact Submodule.mem_span_singleton.mpr ⟨lam, hlam.symm⟩
      have h1L : (1 : ToeplitzAlgebra K) ∈ L :=
        (eq_span_of_le_span_ne_bot K hLsp
          (fun h ↦ hbot ((LieSubmodule.toSubmodule_inj L ⊥).mp h))).1
      exact le_antisymm hcen fun y hy ↦ by
        obtain ⟨μ, rfl⟩ := (mem_centerLieIdeal_iff K).mp hy; exact L.smul_mem μ h1L
  · have hsL : sLieIdeal K ≤ L := sLieIdeal_le_of_not_le_center K L hcen
    let pi := (sLieIdeal K).mkQ
    let J : LieIdeal K (ToeplitzAlgebra K ⧸ sLieIdeal K) := LieIdeal.map pi L
    have hcomap : L = LieIdeal.comap pi J := by
      have himg : (J : Set (ToeplitzAlgebra K ⧸ sLieIdeal K)) = pi '' (L : Set _) :=
        congrArg SetLike.coe (LieIdeal.coe_map_of_surjective (I := L)
          (LieIdeal.surjective_mkQ (sLieIdeal K)))
      rw [LieIdeal.comap_map_eq (I := L) himg, LieIdeal.mkQ_ker]; exact (sup_of_le_left hsL).symm
    rcases heisenberg_lieIdeal_iff (VSubmodule K) (cQuot K) (isCompl_VSubmodule_cSubmodule K)
        (betaForm K) (bracket_quot_VSubmodule K) (lie_cQuot_eq_zero K) J with hJZ | ⟨W', hJW⟩
    · let U : Submodule K (ToeplitzAlgebra K) :=
        L.toSubmodule ⊓ (PKSubmodule K ⊔ Submodule.span K {wIdem K})
      have hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K} := inf_le_right
      have hLU : L = LLieIdeal K hU := by
        rw [← LieSubmodule.toSubmodule_inj, LLieIdeal_toSubmodule, LSubmodule_def]
        refine le_antisymm ?_ (sup_le (fun _ hx ↦ hsL ((mem_sLieIdeal_iff K).mpr hx)) inf_le_left)
        intro x hxL
        obtain ⟨u, hux⟩ := (quotMapCenterEquiv K).surjective ⟨pi x, hJZ (LieIdeal.mem_map hxL)⟩
        have hmk : pi u.1 = pi x := by
          simpa [quotMapCenterEquiv_apply, pi, LieIdeal.mkQ_apply] using congrArg Subtype.val hux
        have hdiff : x - u.1 ∈ sSubmodule K := by
          rw [← mkQ_eq_zero_iff, map_sub, sub_eq_zero]; exact hmk.symm
        have huL : u.1 ∈ L := by
          rw [show u.1 = x - (x - u.1) by abel]
          exact L.sub_mem hxL (hsL ((mem_sLieIdeal_iff K).mpr hdiff))
        rw [show x = (x - u.1) + u.1 by abel]; exact Submodule.add_mem_sup hdiff ⟨huL, u.2⟩
      by_cases hwU : wIdem K ∈ U
      · exact Or.inr <| Or.inr <| Or.inr ⟨_, eq_JLieIdeal_of_FLieIdeal_le K L
          (FLieIdeal_le_of_sLieIdeal_le_of_wIdem_mem K hsL hwU.1)⟩
      · exact Or.inr <| Or.inr <| Or.inl ⟨U, hU, hwU, hLU⟩
    · have hcJ : cQuot K ∈ J := by
        change cQuot K ∈ J.toSubmodule; rw [hJW]
        exact Submodule.mem_sup_left (Submodule.subset_span rfl)
      have hwL : wIdem K ∈ L := by rw [hcomap, LieIdeal.mem_comap, mkQ_wIdem]; exact hcJ
      exact Or.inr <| Or.inr <| Or.inr ⟨_, eq_JLieIdeal_of_FLieIdeal_le K L
        (FLieIdeal_le_of_sLieIdeal_le_of_wIdem_mem K hsL hwL)⟩

/-- Equivalence characterizing `K`-submodules that are Lie ideals of `T_K^-`
(`thm:classification`). -/
theorem isLieIdeal_iff_classification (S : Submodule K (ToeplitzAlgebra K)) :
    (∃ L : LieIdeal K (ToeplitzAlgebra K), L.toSubmodule = S) ↔
      S = ⊥ ∨ S = (centerLieIdeal K).toSubmodule ∨
        (∃ U : Submodule K (ToeplitzAlgebra K),
          U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K} ∧
          wIdem K ∉ U ∧ S = LSubmodule K U) ∨
        (∃ W : Submodule K K[T;T⁻¹], S = JSubmodule K W) :=
  ⟨fun ⟨L, hL⟩ ↦ hL ▸ by
      rcases classification_lieIdeals K L with rfl | rfl | ⟨U, hU, hw, rfl⟩ | ⟨W, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨U, hU, hw, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨W, rfl⟩)),
   by rintro (rfl | rfl | ⟨U, hU, _, rfl⟩ | ⟨W, rfl⟩)
      · exact ⟨⊥, rfl⟩
      · exact ⟨centerLieIdeal K, rfl⟩
      · exact ⟨LLieIdeal K hU, rfl⟩
      · exact ⟨JLieIdeal K W, rfl⟩⟩

/-- Lie ideals containing `F` are precisely the preimages `J(W) = ρ⁻¹(W)` (`cor:char0`,
`cor:charpos`). -/
theorem lieIdeals_containing_F (L : LieIdeal K (ToeplitzAlgebra K)) :
    FLieIdeal K ≤ L ↔ ∃ W : Submodule K K[T;T⁻¹], L = JLieIdeal K W := by
  refine ⟨fun hFL ↦ ?_, fun ⟨W, hW⟩ ↦ hW ▸ FLieIdeal_le_JLieIdeal K W⟩
  rcases classification_lieIdeals K L with rfl | rfl | ⟨U, hU, hwU, rfl⟩ | ⟨W, rfl⟩
  · exact absurd hFL (not_FLieIdeal_le_of_eq_bot_or_center K (Or.inl rfl))
  · exact absurd hFL (not_FLieIdeal_le_of_eq_bot_or_center K (Or.inr rfl))
  · exact absurd (wIdem_mem_U_of_FLieIdeal_le_LLieIdeal K hU hFL) hwU
  · exact ⟨W, rfl⟩

/-- In characteristic `0`, the Lie ideals containing `F` are precisely `ρ⁻¹(W)` (`cor:char0`). -/
theorem lieIdeals_containing_F_charZero [_hcz : CharZero K]
    (L : LieIdeal K (ToeplitzAlgebra K)) :
    FLieIdeal K ≤ L ↔ ∃ W : Submodule K K[T;T⁻¹], L = JLieIdeal K W :=
  lieIdeals_containing_F K L

/-- In characteristic `p > 0`, the Lie ideals containing `F` are precisely `ρ⁻¹(W)`
(`cor:charpos`). -/
theorem lieIdeals_containing_F_charPos (p : ℕ) [_hcp : CharP K p] (_hp : 0 < p)
    (L : LieIdeal K (ToeplitzAlgebra K)) :
    FLieIdeal K ≤ L ↔ ∃ W : Submodule K K[T;T⁻¹], L = JLieIdeal K W :=
  lieIdeals_containing_F K L

/-- In characteristic `0`, the Lie ideals not containing `F` are `0`, `K1`, `s`, and
`s + K(1 + λ w)` (`cor:char0`). -/
theorem lieIdeals_not_containing_F_charZero [CharZero K]
    (L : LieIdeal K (ToeplitzAlgebra K)) :
    ¬ FLieIdeal K ≤ L ↔
      L = ⊥ ∨ L = centerLieIdeal K ∨ L = sLieIdeal K ∨ ∃ lam : K, L = lambdaLieIdeal K lam := by
  constructor
  · intro hnot
    rcases classification_lieIdeals K L with rfl | rfl | ⟨U, hU, hwU, rfl⟩ | ⟨W, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right; rw [PKSubmodule_eq_of_charZero] at hU
      by_cases hU0 : U = ⊥
      · left; ext x; simp [hU0]
      · right
        obtain ⟨u, huU, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
          by_contra h; exact hU0 (eq_bot_iff.mpr fun x hx ↦ by_contra fun hx0 ↦ h ⟨x, hx, hx0⟩)
        obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hU huU)
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have ha0 : a ≠ 0 := fun ha ↦ by
          have hb0 : b ≠ 0 := fun hb ↦ hu0 (by simp [← hyz, ha, hb])
          exact hb0 (smul_eq_zero_of_notMem K hwU
            (by rwa [← hyz, ha, zero_smul, zero_add] at huU))
        let lam : K := a⁻¹ * b
        have hvU : (1 : ToeplitzAlgebra K) + lam • wIdem K ∈ U := by
          have hmem := U.smul_mem a⁻¹ (by rwa [hyz] : a • 1 + b • wIdem K ∈ U)
          rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha0, one_smul] at hmem
        refine ⟨lam, ?_⟩
        rw [← LieSubmodule.toSubmodule_inj, LLieIdeal_toSubmodule, LSubmodule_def,
          lambdaLieIdeal_toSubmodule]
        congr 1; refine le_antisymm (fun u' hu' ↦ ?_)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))
        obtain ⟨y', hy', z', hz', hyz'⟩ := Submodule.mem_sup.mp (hU hu')
        obtain ⟨a', rfl⟩ := Submodule.mem_span_singleton.mp hy'
        obtain ⟨b', rfl⟩ := Submodule.mem_span_singleton.mp hz'
        have hdiffU : (b' - a' * lam) • wIdem K ∈ U := by
          have hmem := U.sub_mem (by rwa [hyz'] : a' • 1 + b' • wIdem K ∈ U) (U.smul_mem a' hvU)
          rwa [smul_add, smul_smul, add_sub_add_left_eq_sub, ← sub_smul] at hmem
        have hb' : b' = a' * lam := sub_eq_zero.mp (smul_eq_zero_of_notMem K hwU hdiffU)
        rw [← hyz', hb', show a' • (1 : ToeplitzAlgebra K) + (a' * lam) • wIdem K =
          a' • ((1 : ToeplitzAlgebra K) + lam • wIdem K) by rw [smul_add, smul_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exact absurd (FLieIdeal_le_JLieIdeal K W) hnot
  · rintro (rfl | rfl | rfl | ⟨lam, rfl⟩)
    · exact not_FLieIdeal_le_of_eq_bot_or_center K (Or.inl rfl)
    · exact not_FLieIdeal_le_of_eq_bot_or_center K (Or.inr rfl)
    · intro hFL
      have hw : wIdem K ∈ sSubmodule K :=
        (mem_sLieIdeal_iff K).mp (hFL ((mem_FLieIdeal_iff K).mpr (wIdem_mem_FSubmodule K)))
      have h1 : traceF K ⟨wIdem K, sSubmodule_le_FSubmodule K hw⟩ = 1 := by
        simpa [FMat_zero_zero] using traceF_FMat K 0 0
      exact one_ne_zero (h1.symm.trans (traceF_eq_zero_of_mem_sSubmodule K hw))
    · intro hFL; exact wIdem_notMem_span_one_add_smul_wIdem K lam
        (wIdem_mem_U_of_FLieIdeal_le_LLieIdeal K (span_one_add_smul_wIdem_le K lam) hFL)

/-- In characteristic `p > 0`, the Lie ideals not containing `F` are `0`, `K1`, and `s + U`
with `U ≤ P_K ⊕ K w` and `w ∉ U` (`cor:charpos`). -/
theorem lieIdeals_not_containing_F_charPos (p : ℕ) [CharP K p] (hp : 0 < p)
    (L : LieIdeal K (ToeplitzAlgebra K)) :
    ¬ FLieIdeal K ≤ L ↔
      L = ⊥ ∨ L = centerLieIdeal K ∨
        ∃ U : Submodule K (ToeplitzAlgebra K),
          U ≤ Submodule.span K ({(1 : ToeplitzAlgebra K)} ∪
            Set.range (fun m : ℕ ↦ eGen K ^ ((m + 1) * p)) ∪
            Set.range (fun m : ℕ ↦ eStar K ^ ((m + 1) * p))) ⊔
            Submodule.span K {wIdem K} ∧
          wIdem K ∉ U ∧ L.toSubmodule = LSubmodule K U := by
  constructor
  · intro hnot
    rcases classification_lieIdeals K L with rfl | rfl | ⟨U, hU, hwU, rfl⟩ | ⟨W, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right; rw [PKSubmodule_eq_of_charP K p hp] at hU; exact ⟨U, hU, hwU, rfl⟩
    · exact absurd (FLieIdeal_le_JLieIdeal K W) hnot
  · rintro (rfl | rfl | ⟨U, hU, hwU, hLU⟩)
    · exact not_FLieIdeal_le_of_eq_bot_or_center K (Or.inl rfl)
    · exact not_FLieIdeal_le_of_eq_bot_or_center K (Or.inr rfl)
    · intro hFL
      have hU' : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K} := by
        rwa [PKSubmodule_eq_of_charP K p hp]
      have hwL : wIdem K ∈ LSubmodule K U := by
        rw [← hLU]; exact hFL ((mem_FLieIdeal_iff K).mpr (wIdem_mem_FSubmodule K))
      apply hwU; rw [← inter_PKSubmodule_sup_wIdem_LSubmodule K hU']
      exact ⟨hwL, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩

/-- `L(U₁) ≤ L(U₂) ↔ U₁ ≤ U₂` for `U₁, U₂ ≤ P_K ⊕ K w`. -/
theorem LLieIdeal_le_LLieIdeal_iff {U₁ U₂ : Submodule K (ToeplitzAlgebra K)}
    (hU₁ : U₁ ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K})
    (hU₂ : U₂ ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) :
    LLieIdeal K hU₁ ≤ LLieIdeal K hU₂ ↔ U₁ ≤ U₂ := by
  refine ⟨fun hle x hxU₁ ↦ ?_, fun hle _ hx ↦ (sup_le_sup_left hle (sSubmodule K)) hx⟩
  rw [← inter_PKSubmodule_sup_wIdem_LSubmodule K hU₂]
  exact ⟨hle (Submodule.mem_sup_right hxU₁), hU₁ hxU₁⟩

/-- `J(W₁) ≤ J(W₂) ↔ W₁ ≤ W₂` for `W₁, W₂ ≤ K[t, t⁻¹]`. -/
theorem JLieIdeal_le_JLieIdeal_iff (W₁ W₂ : Submodule K K[T;T⁻¹]) :
    JLieIdeal K W₁ ≤ JLieIdeal K W₂ ↔ W₁ ≤ W₂ := by
  refine ⟨fun hle p hp ↦ ?_, fun hle _ hx ↦ hle hx⟩
  obtain ⟨x, rfl⟩ := laurentHom_surjective K p
  exact (mem_JLieIdeal_iff K).mp (hle ((mem_JLieIdeal_iff K).mpr hp))

/-- `L(U) ≤ J(W) ↔ ρ(U) ≤ W`. -/
theorem LLieIdeal_le_JLieIdeal_iff {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) (W : Submodule K K[T;T⁻¹]) :
    LLieIdeal K hU ≤ JLieIdeal K W ↔ U.map (laurentHom K).toLinearMap ≤ W := by
  rw [Submodule.map_le_iff_le_comap]
  refine ⟨fun hle u huU ↦ hle (Submodule.mem_sup_right huU), fun hle x hx ↦ ?_⟩
  obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp ((mem_LLieIdeal_iff K hU).mp hx)
  rw [mem_JLieIdeal_iff, map_add,
    laurentHom_eq_zero_of_mem_FSubmodule K (sSubmodule_le_FSubmodule K hs), zero_add]
  exact hle hu

/-- `L(U) ∩ F = s` whenever `w ∉ U`. -/
theorem LLieIdeal_inf_FLieIdeal {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) (hw : wIdem K ∉ U) :
    LLieIdeal K hU ⊓ FLieIdeal K = sLieIdeal K := by
  apply le_antisymm
  · rintro x ⟨hxL, hxF⟩
    obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp ((mem_LLieIdeal_iff K hU).mp hxL)
    have huF : u ∈ FSubmodule K := by
      simpa using Submodule.sub_mem (FSubmodule K) ((mem_FLieIdeal_iff K).mp hxF)
        (sSubmodule_le_FSubmodule K hs)
    rw [FSubmodule_eq_span_FMat00_sup_s, FMat_zero_zero] at huF
    obtain ⟨a, ha, s', hs', hu_eq⟩ := Submodule.mem_sup.mp huF
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have hs'P : s' ∈ PKSubmodule K ⊔ Submodule.span K {wIdem K} := by
      rw [eq_sub_of_add_eq' hu_eq]
      exact Submodule.sub_mem _ (hU hu)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    have hs'0 : s' = 0 :=
      (Submodule.disjoint_def.mp (disjoint_sSubmodule_PKSubmodule_sup_wIdem K)) s' hs' hs'P
    have hu_w : u = α • wIdem K := by simpa [hs'0] using hu_eq.symm
    have hα0 : α = 0 := smul_eq_zero_of_notMem K hw (hu_w ▸ hu)
    simpa [hu_w, hα0] using hs
  · refine le_inf (fun _ hx ↦ Submodule.mem_sup_left ((mem_sLieIdeal_iff K).mp hx)) ?_
    exact fun _ hx ↦ (mem_FLieIdeal_iff K).mpr
      (sSubmodule_le_FSubmodule K ((mem_sLieIdeal_iff K).mp hx))

/-- `L(U) + F = J(ρ(U))`. -/
theorem LLieIdeal_sup_FLieIdeal {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) :
    LLieIdeal K hU ⊔ FLieIdeal K = JLieIdeal K (U.map (laurentHom K).toLinearMap) := by
  refine le_antisymm (sup_le ((LLieIdeal_le_JLieIdeal_iff K hU _).mpr le_rfl)
    (FLieIdeal_le_JLieIdeal K _)) fun x hx ↦ ?_
  obtain ⟨u, huU, hux⟩ := (mem_JLieIdeal_iff K).mp hx |> Submodule.mem_map.mp
  have hdiff : x - u ∈ FLieIdeal K := by
    rw [mem_FLieIdeal_iff, ← mem_ker_laurentHom_iff, map_sub]
    change laurentHom K x - (laurentHom K).toLinearMap u = 0; rw [hux, sub_self]
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, show x = u + (x - u) by abel]
  exact Submodule.add_mem_sup (Submodule.mem_sup_right huU) hdiff

/-- `K1 ≤ L(U) ↔ 1 ∈ U`. -/
theorem centerLieIdeal_le_LLieIdeal_iff {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) :
    centerLieIdeal K ≤ LLieIdeal K hU ↔ (1 : ToeplitzAlgebra K) ∈ U := by
  refine ⟨fun hle ↦ ?_, fun h1U _ hx ↦ ?_⟩
  · have h1L : (1 : ToeplitzAlgebra K) ∈ LSubmodule K U :=
      hle ((mem_centerLieIdeal_iff K).mpr ⟨1, (one_smul K _).symm⟩)
    rw [← inter_PKSubmodule_sup_wIdem_LSubmodule K hU]
    exact ⟨h1L, Submodule.mem_sup_left (one_mem_PKSubmodule K)⟩
  · obtain ⟨lam, rfl⟩ := (mem_centerLieIdeal_iff K).mp hx
    exact (LLieIdeal K hU).smul_mem lam (Submodule.mem_sup_right h1U)

/-- `K1 ≤ J(W) ↔ 1 ∈ W`. -/
theorem centerLieIdeal_le_JLieIdeal_iff (W : Submodule K K[T;T⁻¹]) :
    centerLieIdeal K ≤ JLieIdeal K W ↔ (1 : K[T;T⁻¹]) ∈ W := by
  refine ⟨fun hle ↦ ?_, fun h1W _ hx ↦ ?_⟩
  · simpa [mem_JLieIdeal_iff] using hle ((mem_centerLieIdeal_iff K).mpr ⟨1, (one_smul K _).symm⟩)
  · obtain ⟨lam, rfl⟩ := (mem_centerLieIdeal_iff K).mp hx
    rw [mem_JLieIdeal_iff, map_smul, map_one]; exact W.smul_mem lam h1W

/-- Whenever `0 ≠ U ≤ P_K ⊕ K w` and `w ∉ U`, `F` and `L(U)` are incomparable. -/
theorem incomparable_FLieIdeal_LLieIdeal {U : Submodule K (ToeplitzAlgebra K)}
    (hU : U ≤ PKSubmodule K ⊔ Submodule.span K {wIdem K}) (hw : wIdem K ∉ U) (hUne : U ≠ ⊥) :
    ¬ FLieIdeal K ≤ LLieIdeal K hU ∧ ¬ LLieIdeal K hU ≤ FLieIdeal K := by
  refine ⟨fun hFL ↦ hw (wIdem_mem_U_of_FLieIdeal_le_LLieIdeal K hU hFL), fun hLF ↦ hUne ?_⟩
  have hinf : LLieIdeal K hU = sLieIdeal K := by
    rw [← LLieIdeal_inf_FLieIdeal K hU hw]; exact (inf_of_le_left hLF).symm
  rw [eq_bot_iff]; intro u huU
  have hus : u ∈ sSubmodule K := by
    rw [← mem_sLieIdeal_iff, ← hinf]; exact Submodule.mem_sup_right huU
  exact (Submodule.disjoint_def.mp (disjoint_sSubmodule_PKSubmodule_sup_wIdem K)) u hus (hU huU)

/-- `F` and `s + K(1 + λ w)` are incomparable for every `λ ∈ K`. -/
theorem incomparable_FLieIdeal_lambdaLieIdeal (lam : K) :
    ¬ FLieIdeal K ≤ lambdaLieIdeal K lam ∧ ¬ lambdaLieIdeal K lam ≤ FLieIdeal K := by
  have hne : Submodule.span K {(1 : ToeplitzAlgebra K) + lam • wIdem K} ≠ ⊥ := fun hbot ↦ by
    have hmem : (1 : ToeplitzAlgebra K) + lam • wIdem K = 0 := by
      rw [← Submodule.mem_bot K, ← hbot]; exact Submodule.subset_span rfl
    have hrho := congrArg (laurentHom K) hmem
    rw [map_add, map_one, map_smul, laurentHom_wIdem, smul_zero, add_zero, map_zero] at hrho
    exact one_ne_zero hrho
  exact incomparable_FLieIdeal_LLieIdeal K (span_one_add_smul_wIdem_le K lam)
    (wIdem_notMem_span_one_add_smul_wIdem K lam) hne

/-- Pairwise incomparability of `s + K(1 + λ w)` for distinct `λ ≠ μ`. -/
theorem incomparable_LLieIdeal_lambda_charZero {lam mu : K} (hne : lam ≠ mu) :
    ¬ lambdaLieIdeal K lam ≤ lambdaLieIdeal K mu ∧
      ¬ lambdaLieIdeal K mu ≤ lambdaLieIdeal K lam := by
  have hnot : ∀ a b : K, a ≠ b → ¬ lambdaLieIdeal K a ≤ lambdaLieIdeal K b := by
    intro a b hab hle
    have hU := (LLieIdeal_le_LLieIdeal_iff K (span_one_add_smul_wIdem_le K a)
      (span_one_add_smul_wIdem_le K b)).mp hle
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hU (Submodule.subset_span rfl))
    have hrho := congrArg (fun z ↦ (laurentHom K z).coeff 0) hc
    simp only [map_smul, map_add, laurentHom_wIdem, smul_zero, add_zero] at hrho
    rw [← map_smul, coeff_zero_laurentHom_smul_one, ← one_smul K (1 : ToeplitzAlgebra K),
      coeff_zero_laurentHom_smul_one] at hrho
    rw [hrho, one_smul] at hc
    have hw : (b - a) • wIdem K = 0 := by simpa [sub_smul] using sub_eq_zero.mpr hc
    have hba : b - a = 0 := by_contra fun hnz ↦ wIdem_ne_zero K <| by
      simpa [smul_smul, inv_mul_cancel₀ hnz] using congrArg (fun z ↦ (b - a)⁻¹ • z) hw
    exact hab (sub_eq_zero.mp hba).symm
  exact ⟨hnot lam mu hne, hnot mu lam hne.symm⟩

private theorem FMat_zero_one_ne_zero : FMat K 0 1 ≠ 0 := fun h ↦ by
  have hsh := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry 0 1) (congrArg (shiftRep K) h)
  simp only [shiftRep_FMat, Matrix.RcfMatrix.entry_single, map_zero,
    Matrix.RcfMatrix.entry_zero] at hsh
  exact one_ne_zero hsh

/-- In characteristic `0`, the interval `[s, J(K)]` consists precisely of `s`, `F`,
`s + K(1 + λ w)` (`λ ∈ K`), and `J(K)`. -/
theorem interval_sLieIdeal_JLieIdeal_scalar_charZero [CharZero K]
    (L : LieIdeal K (ToeplitzAlgebra K)) (hbot : sLieIdeal K ≤ L)
    (htop : L ≤ JLieIdeal K (Submodule.span K {(1 : K[T;T⁻¹])})) :
    L = sLieIdeal K ∨ L = FLieIdeal K ∨ (∃ lam : K, L = lambdaLieIdeal K lam) ∨
      L = JLieIdeal K (Submodule.span K {(1 : K[T;T⁻¹])}) := by
  by_cases hFL : FLieIdeal K ≤ L
  · obtain ⟨W, rfl⟩ := (lieIdeals_containing_F K L).mp hFL
    have hW : W ≤ Submodule.span K {(1 : K[T;T⁻¹])} := (JLieIdeal_le_JLieIdeal_iff K W _).mp htop
    by_cases hW0 : W = ⊥
    · right; left; rw [hW0, JLieIdeal_bot_eq_FLieIdeal]
    · right; right; right
      rw [(eq_span_of_le_span_ne_bot K hW hW0).2]
  · rcases (lieIdeals_not_containing_F_charZero K L).mp hFL with rfl | rfl | rfl | ⟨lam, rfl⟩
    · have hmem := hbot ((mem_sLieIdeal_iff K).mpr
        (FMat_of_ne_mem_sSubmodule K (by decide : (0 : ℕ) ≠ 1)))
      rw [LieSubmodule.mem_bot] at hmem; exact absurd hmem (FMat_zero_one_ne_zero K)
    · have h01 : FMat K 0 1 ∈ sLieIdeal K :=
        (mem_sLieIdeal_iff K).mpr (FMat_of_ne_mem_sSubmodule K (by decide : (0 : ℕ) ≠ 1))
      exact absurd (eq_zero_of_mem_center_inter_F K (hbot h01) (FMat_mem_FSubmodule K 0 1))
        (FMat_zero_one_ne_zero K)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨lam, rfl⟩))

end FieldClassification

end Classification

end Papers.arxiv_2609_04745
