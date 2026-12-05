module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ComplexReflectionGroup.Monomial
public import Papers.arxiv_2601_17075.RealReflectionGroups

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Imprimitive Complex Reflection Groups $G(n, p, 2)$ and Their Systems of Imprimitivity

Formalizes the imprimitive complex reflection group portion of Section 4 (Eq. `Gnp2defn`,
Theorem `imprimiitivecomplexsys`, Example `G442conjexample`, Example `zjmechanics`, Eq. `j-iso`)
and the imprimitive rows of Table `ComplexSystems-table`:

* **Canonical `PaperLib` bridge**: Proves that `(ComplexReflectionGroup.imprimitiveGroupG ℂ
  (Fin 2) (n / p) p)` maps onto `complexImprimitiveGroupC n p` in $\mathrm{GL}_2(\mathbb{C})$ and
  `complexImprimitiveGroup n p` in $\mathrm{GL}_2(\mathbb{H})$ whenever $n \ge 1$ and $p \mid n$,
  establishing unitarity and irreducibility for $n \ge 3$.
* **Subgroup inclusion**: $G(n, n, 2) \le G(n, n/2, 2)$ for even $n$.
* **Theorem `imprimiitivecomplexsys` & Table `ComplexSystems-table` (imprimitive rows)**: Complete
  classification of all quaternionic and complex systems of imprimitivity of $G(n, p, 2)$
  ($n \ge 3$, $p \mid n$).
* **Example `G442conjexample`**: Explicit conjugation formulas for the generators of $G(4, 4, 2)$
  and $G(4, 2, 2)$ in the bases $\{(1, 1), (-1, 1)\}$ and $\{(1, i), (i, 1)\}$, recovering
  $G(4, 4, 2) \cong_{\mathbb{C}} G(2, 1, 2) = D_4$.
* **Example `zjmechanics` & Eq. `j-iso`**: Unitary change-of-basis matrix $U_{zj}$ (`zjBasisMat`,
  `zjBasisUnit`), conjugation of $M_1, M_{\omega_n}, D_{\omega_n^p}$ and $M_j$, and characterization
  of when $U_{zj}^{-1} M_j U_{zj}$ is monomial and real ($z = \pm 1$).

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Section 4: Eq. `\label{Gnp2defn}`, Theorem `\label{imprimiitivecomplexsys}`,
    Example `\label{G442conjexample}`, Example `\label{zjmechanics}`, Eq. `\label{j-iso}`.
  - Section 4 summary: Table `\label{ComplexSystems-table}` (imprimitive rows) and lines 1613–1616.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix ComplexReflectionGroup

namespace Papers.arxiv_2601_17075

/-! ### 1. Bridge to `PaperLib.GroupTheory.ComplexReflectionGroup.imprimitiveGroupG` -/

section PaperLibBridge

/-- Trigonometric helper: for $n \ge 3$, $\sin(2\pi/n) \neq 0$. -/
private lemma sin_two_pi_div_ne_zero' {n : ℕ} (hn : 3 ≤ n) :
    Real.sin (2 * Real.pi / n) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hgt : 0 < 2 * Real.pi / n := div_pos (by positivity) hn_pos
  have hlt : 2 * Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have hn3 : (3 : ℝ) ≤ n := mod_cast hn
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hgt hlt).ne'

/-- Trigonometric helper: for $n \ge 3$, $\cos(2\pi/n) = 0 \iff n = 4$. -/
private lemma cos_two_pi_div_eq_zero_iff' {n : ℕ} (hn : 3 ≤ n) :
    Real.cos (2 * Real.pi / n) = 0 ↔ n = 4 := by
  constructor
  · intro hcos
    by_contra hne4
    have hn_pos : (0 : ℝ) < n := by positivity
    rcases lt_or_gt_of_ne hne4 with hlt4 | hgt4
    · have hn3 : n = 3 := by omega
      subst hn3
      have hval : 2 * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 3 := by push_cast; ring
      rw [hval, Real.cos_pi_sub, Real.cos_pi_div_three] at hcos
      norm_num at hcos
    · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hgt4
      have hgt : 0 < 2 * Real.pi / n := div_pos (by positivity) hn_pos
      have hlt : 2 * Real.pi / n < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hn_pos (by norm_num)]
        nlinarith [Real.pi_pos]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne' hcos
  · rintro rfl
    have hval : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [hval, Real.cos_pi_div_two]

/-- For $n \ge 1$ and $p \mid n$, the canonical `PaperLib` imprimitive group
`ComplexReflectionGroup.imprimitiveGroupG ℂ (Fin 2) (n / p) p` maps onto
`complexImprimitiveGroupC n p` in $\mathrm{GL}_2(\mathbb{C})$. -/
theorem map_imprimitiveGroupG_eq_complexImprimitiveGroupC {n p : ℕ} (hn : 1 ≤ n) (hp : p ∣ n) :
    (ComplexReflectionGroup.imprimitiveGroupG ℂ (Fin 2) (n / p) p).map
      complexLinEquivToComplexGL = complexImprimitiveGroupC n p := by
  have hmul : n / p * p = n := Nat.div_mul_cancel hp
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have hprim : IsPrimitiveRoot (ComplexReflectionGroup.primRootUnits n) n :=
    ComplexReflectionGroup.isPrimitiveRoot_primRootUnits hn0
  let ωu : ℂˣ := ComplexReflectionGroup.primRootUnits n
  have hω_coe : (ωu : ℂ) = (rootOfUnityC n : ℂ) := (rootOfUnityC_eq_primRootComplex n).symm
  have hω_inv : ((ωu⁻¹ : ℂˣ) : ℂ) = star (rootOfUnityC n : ℂ) := by
    apply mul_left_cancel₀ (Units.ne_zero ωu)
    rw [Units.mul_inv, hω_coe, (rootOfUnityC n).2.2]
  have hω_mem : ωu ∈ rootsOfUnity n ℂ := (mem_rootsOfUnity n ωu).mpr hprim.pow_eq_one
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    rcases ComplexReflectionGroup.mem_imprimitiveGroupG_iff.mp hg with ⟨u, σ, hu_prod, rfl⟩
    let u0 : ℂˣ := u 0
    let u1 : ℂˣ := u 1
    have hu0 : u0 ∈ Subgroup.zpowers ωu := by
      rw [hprim.zpowers_eq, mem_rootsOfUnity, ← hmul]
      exact (mem_rootsOfUnity _ u0).mp (u 0).2
    have hu1 : u1 ∈ Subgroup.zpowers ωu := by
      rw [hprim.zpowers_eq, mem_rootsOfUnity, ← hmul]
      exact (mem_rootsOfUnity _ u1).mp (u 1).2
    have hM1_mem : swapReflC 1 ∈ complexImprimitiveGroupC n p :=
      Subgroup.subset_closure (by simp)
    have hMω_mem : swapReflC (rootOfUnityC n) ∈ complexImprimitiveGroupC n p :=
      Subgroup.subset_closure (by simp)
    have hDp_mem : diagReflC (rootOfUnityC n ^ p) ∈ complexImprimitiveGroupC n p :=
      Subgroup.subset_closure (by simp)
    let oppDiag (z : ℂˣ) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      { val := mat2 (z : ℂ) 0 0 ((z⁻¹ : ℂˣ) : ℂ)
        inv := mat2 ((z⁻¹ : ℂˣ) : ℂ) 0 0 (z : ℂ)
        val_inv := by simp [mat2_one]
        inv_val := by simp [mat2_one] }
    have hopp_mul (z₁ z₂ : ℂˣ) : oppDiag (z₁ * z₂) = oppDiag z₁ * oppDiag z₂ :=
      Units.ext (by simp [oppDiag, mul_comm])
    let oppHom : ℂˣ →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      { toFun := oppDiag
        map_one' := Units.ext (by simp [oppDiag, mat2_one])
        map_mul' := hopp_mul }
    have hopp_ω : oppHom ωu ∈ complexImprimitiveGroupC n p := by
      have hm : swapReflC (rootOfUnityC n) * swapReflC 1 ∈ complexImprimitiveGroupC n p :=
        Subgroup.mul_mem _ hMω_mem hM1_mem
      convert hm using 1
      apply Units.ext
      change mat2 (ωu : ℂ) 0 0 ((ωu⁻¹ : ℂˣ) : ℂ) = (swapReflC (rootOfUnityC n)).1 * (swapReflC 1).1
      rw [hω_coe, hω_inv, val_swapReflC, val_swapReflC, mat2_mul]
      simp
    have hopp_u1 : oppHom u1⁻¹ ∈ complexImprimitiveGroupC n p := by
      rcases Subgroup.mem_zpowers_iff.mp hu1 with ⟨k, hk⟩
      rw [← hk, ← zpow_neg, map_zpow]
      exact Subgroup.zpow_mem _ hopp_ω (-k)
    have hprod_pow : (u0 * u1) ^ (n / p) = 1 := by
      simpa [Fin.prod_univ_two, u0, u1] using hu_prod
    rcases Subgroup.mem_zpowers_iff.mp (Subgroup.mul_mem _ hu0 hu1) with ⟨m, hm_eq⟩
    have hex_nat : ∃ j : ℕ, ωu ^ (p * j) = u0 * u1 := by
      have hm_mod : ωu ^ (m % (n : ℤ)).toNat = u0 * u1 := by
        have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by positivity)
        have hdiv : (n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ) = m := Int.mul_ediv_add_emod m (n : ℤ)
        have hz : ωu ^ ((n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ)) = u0 * u1 := by
          rw [hdiv, hm_eq]
        rw [zpow_add, zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow, one_mul] at hz
        rwa [← zpow_natCast, Int.toNat_of_nonneg hnn]
      let r := (m % (n : ℤ)).toNat
      have hr_pow : (ωu ^ r) ^ (n / p) = 1 := by rw [hm_mod]; exact hprod_pow
      rw [← pow_mul] at hr_pow
      have hdvd : n ∣ r * (n / p) := hprim.dvd_of_pow_eq_one _ hr_pow
      have hdvd' : p * (n / p) ∣ r * (n / p) := by
        rwa [mul_comm p (n / p), hmul]
      have hp0 : 0 < n / p := by
        rcases Nat.eq_zero_or_pos (n / p) with hz | hpos
        · rw [hz, zero_mul] at hmul; omega
        · exact hpos
      rcases (Nat.mul_dvd_mul_iff_right hp0).mp hdvd' with ⟨j, hj⟩
      exact ⟨j, hj ▸ hm_mod⟩
    rcases hex_nat with ⟨j, hj⟩
    have hdiag_top : diagReflC ((rootOfUnityC n ^ p) ^ j) ∈ complexImprimitiveGroupC n p := by
      have hd_hom : ∀ k : ℕ, diagReflC ((rootOfUnityC n ^ p) ^ k) =
          (diagReflC (rootOfUnityC n ^ p)) ^ k := fun k ↦ by
        induction k with
        | zero => exact Units.ext (by simp [mat2_one])
        | succ k ih => rw [pow_succ, pow_succ, ← ih]; exact Units.ext (by simp)
      rw [hd_hom]
      exact Subgroup.pow_mem _ hDp_mem j
    have hdiag_full : complexLinEquivToComplexGL
        (ComplexReflectionGroup.diagLinearEquiv (fun i ↦ (u i : ℂˣ))) ∈
        complexImprimitiveGroupC n p := by
      have heq : complexLinEquivToComplexGL
          (ComplexReflectionGroup.diagLinearEquiv (fun i ↦ (u i : ℂˣ))) =
          diagReflC ((rootOfUnityC n ^ p) ^ j) * oppHom u1⁻¹ := by
        apply Units.ext
        have hpj : ((u0 : ℂˣ) : ℂ) =
            (((rootOfUnityC n ^ p) ^ j : unitary ℂ) : ℂ) * ((u1⁻¹ : ℂˣ) : ℂ) := by
          rw [← pow_mul, SubmonoidClass.coe_pow, ← hω_coe, ← Units.val_pow_eq_pow_val, hj]
          simp
        refine mat2_ext ?_ ?_ ?_ ?_
        · simpa [LinearMap.toMatrix'_apply, oppHom, oppDiag, u0] using hpj
        · simp [LinearMap.toMatrix'_apply, oppHom, oppDiag]
        · simp [LinearMap.toMatrix'_apply, oppHom, oppDiag]
        · simp [LinearMap.toMatrix'_apply, oppHom, oppDiag, u1]
      rw [heq]
      exact Subgroup.mul_mem _ hdiag_top hopp_u1
    have hperm_mem : complexLinEquivToComplexGL
        (ComplexReflectionGroup.permLinearEquiv (R := ℂ) σ) ∈ complexImprimitiveGroupC n p := by
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
      have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 := by
        rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1
        · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; ext i; fin_cases i <;> simp [h0, h1]
        · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      rcases hcases with rfl | rfl
      · rw [map_one, map_one]; exact Subgroup.one_mem _
      · convert hM1_mem using 1
        apply Units.ext
        refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [LinearMap.toMatrix'_apply]
    rw [← ComplexReflectionGroup.diagLinearEquiv_mul_permLinearEquiv, map_mul]
    exact Subgroup.mul_mem _ hdiag_full hperm_mem
  · rw [complexImprimitiveGroupC_def, Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · refine ⟨ComplexReflectionGroup.permLinearEquiv (Equiv.swap 0 1), ?_, ?_⟩
      · exact ComplexReflectionGroup.mem_imprimitiveGroupG_iff.mpr
          ⟨1, Equiv.swap 0 1, by simp, by ext; simp⟩
      · apply Units.ext; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [LinearMap.toMatrix'_apply]
    · refine ⟨ComplexReflectionGroup.monomialSwapLinearEquiv 0 1 ωu, ?_, ?_⟩
      · refine ComplexReflectionGroup.mem_imprimitiveGroupG_iff.mpr ?_
        let u : Fin 2 → rootsOfUnity (n / p * p) ℂ :=
          ![(⟨ωu, hmul.symm ▸ hω_mem⟩ : rootsOfUnity (n / p * p) ℂ),
            ⟨ωu⁻¹, Subgroup.inv_mem _ (hmul.symm ▸ hω_mem)⟩]
        refine ⟨u, Equiv.swap 0 1, ?_, ?_⟩
        · simp [u, Fin.prod_univ_two]
        · ext v k; fin_cases k <;> simp [u]
      · apply Units.ext
        refine mat2_ext ?_ ?_ ?_ ?_ <;>
          simp [LinearMap.toMatrix'_apply, hω_coe, hω_inv]
    · refine ⟨ComplexReflectionGroup.coordScaleLinearEquiv 0 (ωu ^ p), ?_, ?_⟩
      · refine ComplexReflectionGroup.mem_imprimitiveGroupG_iff.mpr ?_
        let u : Fin 2 → rootsOfUnity (n / p * p) ℂ :=
          ![(⟨ωu ^ p, Subgroup.pow_mem _ (hmul.symm ▸ hω_mem) p⟩ : rootsOfUnity (n / p * p) ℂ), 1]
        refine ⟨u, 1, ?_, ?_⟩
        · simp only [u, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            OneMemClass.coe_one, mul_one, ← pow_mul]
          rw [mul_comm, hmul]; exact hprim.pow_eq_one
        · ext v k; fin_cases k <;> simp [u]
      · apply Units.ext
        have hp_coe : ((ωu ^ p : ℂˣ) : ℂ) = ((rootOfUnityC n ^ p : unitary ℂ) : ℂ) := by
          simp [hω_coe]
        refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [LinearMap.toMatrix'_apply, hp_coe]

/-- Quaternionic bridge: for $n \ge 1$ and $p \mid n$,
`(ComplexReflectionGroup.imprimitiveGroupG ℂ (Fin 2) (n / p) p).map complexLinEquivToQuatUnit =
complexImprimitiveGroup n p`. -/
theorem map_imprimitiveGroupG_eq_complexImprimitiveGroup {n p : ℕ} (hn : 1 ≤ n) (hp : p ∣ n) :
    (ComplexReflectionGroup.imprimitiveGroupG ℂ (Fin 2) (n / p) p).map
      complexLinEquivToQuatUnit = complexImprimitiveGroup n p := by
  have hhom : complexLinEquivToQuatUnit = complexToQuatGL.comp complexLinEquivToComplexGL :=
    MonoidHom.ext fun g ↦ Units.ext (by simp)
  rw [hhom, ← Subgroup.map_map,
    map_imprimitiveGroupG_eq_complexImprimitiveGroupC hn hp,
    map_complexToQuatGL_complexImprimitiveGroupC]

/-- `complexImprimitiveGroupC n p` is a unitary subgroup of $\mathrm{GL}_2(\mathbb{C})$. -/
theorem isUnitarySubgroup_complexImprimitiveGroupC (n p : ℕ) :
    IsUnitarySubgroup (complexImprimitiveGroupC n p) := by
  rw [complexImprimitiveGroupC_def, isUnitarySubgroup_closure_iff]
  rintro g (rfl | rfl | rfl)
  · exact swapReflC_mem_unitary 1
  · exact swapReflC_mem_unitary (rootOfUnityC n)
  · exact diagReflC_mem_unitary (rootOfUnityC n ^ p)

/-- `complexImprimitiveGroup n p` is a unitary subgroup of $\mathrm{GL}_2(\mathbb{H})$. -/
theorem isUnitarySubgroup_complexImprimitiveGroup (n p : ℕ) :
    IsUnitarySubgroup (complexImprimitiveGroup n p) :=
  isUnitarySubgroup_imprimitiveReflGroup _ _

/-- For $n \ge 3$, `complexImprimitiveGroup n p` is irreducible over $\mathbb{H}$. -/
theorem isIrreducible_complexImprimitiveGroup {n p : ℕ} (hn : 3 ≤ n) :
    IsIrreducible (complexImprimitiveGroup n p) := by
  refine isIrreducible_imprimitiveReflGroup_of_mem (Set.mem_insert 1 _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton (rootOfUnity n))) ?_ ?_
  · intro h1
    have him := congrArg QuaternionAlgebra.imI h1
    simp only [coe_rootOfUnity, Quaternion.imI_one] at him
    exact sin_two_pi_div_ne_zero' hn him
  · intro hm1
    have him := congrArg QuaternionAlgebra.imI hm1
    simp only [coe_rootOfUnity, Quaternion.imI_neg, Quaternion.imI_one, neg_zero] at him
    exact sin_two_pi_div_ne_zero' hn him

/-- For $n \ge 3$, `complexImprimitiveGroupC n p` is irreducible over $\mathbb{C}$. -/
theorem isIrreducible_complexImprimitiveGroupC {n p : ℕ} (hn : 3 ≤ n) :
    IsIrreducible (complexImprimitiveGroupC n p) := by
  have hsub : complexImprimitiveGroupC n n ≤ complexImprimitiveGroupC n p := by
    rw [complexImprimitiveGroupC_def, rootOfUnityC_pow_self, Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · have hd1 : diagReflC 1 = 1 := Units.ext (by simp [mat2_one])
      rw [hd1]; exact Subgroup.one_mem _
  refine IsIrreducible.mono hsub ?_
  obtain ⟨U, hU⟩ := areConjugate_dihedralGroupComplex_complexImprimitiveGroupC n
  rw [← hU, isIrreducible_conj_iff]
  exact isIrreducible_dihedralGroupComplex hn

/-- **Inclusion $G(n, n, 2) \le G(n, n / 2, 2)$** (Theorem `imprimiitivecomplexsys`, Eq. (1050)):
For every $n$ (in particular when $n$ is even), `complexImprimitiveGroup n n ≤
complexImprimitiveGroup n (n / 2)`. -/
theorem complexImprimitiveGroup_nn_le_half (n : ℕ) :
    complexImprimitiveGroup n n ≤ complexImprimitiveGroup n (n / 2) := by
  have hw_n : rootOfUnity n ^ n = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, ← ofComplex_rootOfUnityC, ← map_pow, ← SubmonoidClass.coe_pow,
      rootOfUnityC_pow_self, Submonoid.coe_one, map_one, Submonoid.coe_one]
  rw [complexImprimitiveGroup_def, hw_n, imprimitiveReflGroup_def, Subgroup.closure_le]
  rintro g (⟨b, hb, rfl⟩ | ⟨h, hh, rfl⟩)
  · exact Subgroup.subset_closure (Or.inl ⟨b, hb, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hh, diagRefl_one]
    exact Subgroup.one_mem _

end PaperLibBridge

/-! ### 2. Theorem `imprimiitivecomplexsys` & Table `ComplexSystems-table` (Imprimitive Rows) -/

section ImprimitiveComplexSys

/-- Helper: $\omega_n^p = 1 \iff p = n$ when $n \ge 1$, $p \mid n$, and $p \ge 1$ (note $0 \mid n$
cannot occur for $n \ge 1$). -/
private lemma rootOfUnity_pow_eq_one_iff {n p : ℕ} (hn : 1 ≤ n) (hp : p ∣ n) :
    (rootOfUnity n ^ p : unitary ℍ[ℝ]) = 1 ↔ p = n := by
  have hn0 : n ≠ 0 := by omega
  have hp0 : p ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hp))
  have hprim := ComplexReflectionGroup.isPrimitiveRoot_primRootComplex hn0
  have hof : ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      Quaternion.ofComplex ((ComplexReflectionGroup.primRootComplex n) ^ p) := by
    rw [SubmonoidClass.coe_pow, ← ofComplex_rootOfUnityC, rootOfUnityC_eq_primRootComplex, map_pow]
  constructor
  · intro h1
    have hpow : (ComplexReflectionGroup.primRootComplex n) ^ p = 1 := by
      apply Quaternion.ofComplex.injective
      have hval : ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 := congrArg Subtype.val h1
      rw [hof] at hval
      exact hval.trans (map_one _).symm
    exact Nat.dvd_antisymm hp (hprim.dvd_of_pow_eq_one p hpow)
  · rintro rfl
    apply Subtype.ext
    rw [hof, hprim.pow_eq_one, map_one, Submonoid.coe_one]

/-- Helper: $(\omega_n^p : \mathbb{H}) = -1 \iff 2 * p = n$ when $n \ge 1$ and $p \mid n$. -/
private lemma rootOfUnity_pow_eq_neg_one_iff {n p : ℕ} (hn : 1 ≤ n) (hp : p ∣ n) :
    ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 ↔ 2 * p = n := by
  have hn0 : n ≠ 0 := by omega
  have hp0 : p ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hp))
  have hprim := ComplexReflectionGroup.isPrimitiveRoot_primRootComplex hn0
  have hof : ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      Quaternion.ofComplex ((ComplexReflectionGroup.primRootComplex n) ^ p) := by
    rw [SubmonoidClass.coe_pow, ← ofComplex_rootOfUnityC, rootOfUnityC_eq_primRootComplex, map_pow]
  constructor
  · intro hm1
    have hpow_m1 : (ComplexReflectionGroup.primRootComplex n) ^ p = -1 := by
      apply Quaternion.ofComplex.injective
      rw [hof] at hm1
      exact hm1.trans (by rw [map_neg, map_one])
    have hpow_2p : (ComplexReflectionGroup.primRootComplex n) ^ (2 * p) = 1 := by
      rw [mul_comm, pow_mul, hpow_m1]; norm_num
    have hdvd_2p : n ∣ 2 * p := hprim.dvd_of_pow_eq_one (2 * p) hpow_2p
    have hnot_dvd : ¬ (n ∣ p) := fun hnp ↦ by
      have hp1 : (ComplexReflectionGroup.primRootComplex n) ^ p = 1 := by
        rcases hnp with ⟨k, rfl⟩
        rw [pow_mul, hprim.pow_eq_one, one_pow]
      rw [hp1] at hpow_m1
      exact absurd hpow_m1 (by norm_num)
    rcases hp with ⟨d, hd⟩
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hd; omega
      · exact hpos
    have hd_dvd_2 : d ∣ 2 := by
      rcases hdvd_2p with ⟨k, hk⟩
      rw [hd, mul_right_comm] at hk
      exact ⟨k, mul_left_cancel₀ hp0 (by linarith)⟩
    have hd_le_2 : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd_dvd_2
    have hd_ne_1 : d ≠ 1 := fun hd1 ↦ hnot_dvd ⟨1, by rw [hd, hd1, mul_one, mul_one]⟩
    have hd2 : d = 2 := by omega
    rw [hd, hd2, mul_comm]
  · intro h2p
    rw [coe_rootOfUnity_pow]
    have harg : (p : ℝ) * (2 * Real.pi / (n : ℝ)) = Real.pi := by
      have hn_eq : (n : ℝ) = 2 * (p : ℝ) := by exact_mod_cast h2p.symm
      have hp_r : (p : ℝ) ≠ 0 := mod_cast hp0
      rw [hn_eq]; field_simp [hp_r]
    rw [harg, Real.cos_pi, Real.sin_pi]
    ext <;> simp

/-- Helper: parameterization $q = c j + d k \iff \exists z \in \mathbb{C},\, q = z j$. -/
private lemma eq_ofComplex_mul_unitJ_iff (q : ℍ[ℝ]) :
    (q.re = 0 ∧ q.imI = 0) ↔ ∃ z : ℂ, q = Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]) := by
  constructor
  · rintro ⟨hre, hi⟩
    refine ⟨⟨q.imJ, q.imK⟩, ?_⟩
    ext <;> simp [hre, hi, Quaternion.coe_ofComplex, Quaternion.coeComplex]
  · rintro ⟨z, rfl⟩
    simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]

/-- Helper: $|z j|^2 = |z|^2$. -/
private lemma normSq_ofComplex_mul_unitJ (z : ℂ) :
    Quaternion.normSq (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) = Complex.normSq z := by
  rw [map_mul, (Quaternion.mem_unitary_iff_normSq_eq_one _).mp Quaternion.unitJ.2, mul_one]
  simp [Quaternion.normSq_def', Complex.normSq_apply, sq]

/-- **Theorem (`imprimiitivecomplexsys`, parameterized `orthSystem q` form)**: For $n \ge 3$,
$p \mid n$, and $q \in \mathbb{H} \setminus \{0\}$, `orthSystem q` is an additional system of
imprimitivity for $G(n, p, 2)$ if and only if one of cases (a), (b), (c) holds. -/
theorem imprimiitivecomplexsys_orthSystem {n p : ℕ} (hn : 3 ≤ n) (hp : p ∣ n)
    {q : ℍ[ℝ]} (hq : q ≠ 0) :
    IsImprimitivitySystem (complexImprimitiveGroup n p) (orthSystem q) ↔
      (n = 4 ∧ (p = 4 ∨ p = 2) ∧
        (q = 1 ∨ q = -1 ∨ q = (Quaternion.unitI : ℍ[ℝ]) ∨ q = -(Quaternion.unitI : ℍ[ℝ]))) ∨
      (p = n ∧ ∃ z : ℂ, z ≠ 0 ∧ q = Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) ∨
      (2 * p = n ∧ ∃ z : ℂ, Complex.normSq z = 1 ∧
        q = Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) := by
  rw [complexImprimitiveGroup_def, isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _ hq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Submonoid.coe_one, one_mul, star_one]
  have hsn : Real.sin (2 * Real.pi / n) ≠ 0 := sin_two_pi_div_ne_zero' hn
  have hcos4' : Real.cos (2 * Real.pi / 4) = 0 := by
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsin4' : Real.sin (2 * Real.pi / 4) = 1 := by
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hw4_val : (rootOfUnity 4 : ℍ[ℝ]) = (Quaternion.unitI : ℍ[ℝ]) := by
    ext <;> simp [coe_rootOfUnity, hcos4', hsin4']
  constructor
  · rintro ⟨⟨h1_cond, hω_cond⟩, hH_cond⟩
    have hp_cases : p = n ∨ (2 * p = n ∧ Quaternion.normSq q = 1) := by
      by_cases hp1 : ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1
      · exact Or.inl ((rootOfUnity_pow_eq_one_iff (by omega) hp).mp (Subtype.ext hp1))
      · right
        have heq := hH_cond hp1
        have hnorm_h : Quaternion.normSq ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 :=
          (Quaternion.mem_unitary_iff_normSq_eq_one _).mp (rootOfUnity n ^ p).2
        rw [heq, Quaternion.normSq_neg, Quaternion.normSq_coe] at hnorm_h
        have hnq1 : Quaternion.normSq q = 1 := by
          have := Quaternion.normSq_nonneg (a := q)
          nlinarith
        rw [hnq1] at heq
        exact ⟨(rootOfUnity_pow_eq_neg_one_iff (by omega) hp).mp (by simpa using heq), hnq1⟩
    rcases h1_cond with hre0 | rfl | rfl
    · rcases hω_cond with hre_ω | hq_sω | hq_nsω
      · rw [re_mul_quat_eq, coe_rootOfUnity] at hre_ω
        simp only [hre0, mul_zero, zero_mul, sub_zero, zero_sub] at hre_ω
        have hi0 : q.imI = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hre_ω)).resolve_left hsn
        obtain ⟨z, rfl⟩ := (eq_ofComplex_mul_unitJ_iff q).mp ⟨hre0, hi0⟩
        have hz0 : z ≠ 0 := fun hz ↦ hq (by simp [hz])
        rcases hp_cases with rfl | ⟨h2p, hnq1⟩
        · exact Or.inr (Or.inl ⟨rfl, z, hz0, rfl⟩)
        · rw [normSq_ofComplex_mul_unitJ] at hnq1
          exact Or.inr (Or.inr ⟨h2p, z, hnq1, rfl⟩)
      · have hcos0 : Real.cos (2 * Real.pi / n) = 0 := by
          simpa [hq_sω, coe_rootOfUnity] using hre0
        have hn4 : n = 4 := (cos_two_pi_div_eq_zero_iff' hn).mp hcos0
        subst hn4
        have hq_mI : q = -(Quaternion.unitI : ℍ[ℝ]) := by
          rw [hq_sω, hw4_val]; ext <;> simp
        left; refine ⟨rfl, ?_, Or.inr (Or.inr (Or.inr hq_mI))⟩
        rcases hp_cases with rfl | ⟨h2p, _⟩
        · exact Or.inl rfl
        · exact Or.inr (by omega)
      · have hcos0 : Real.cos (2 * Real.pi / n) = 0 := by
          simpa [hq_nsω, coe_rootOfUnity] using hre0
        have hn4 : n = 4 := (cos_two_pi_div_eq_zero_iff' hn).mp hcos0
        subst hn4
        have hq_I : q = (Quaternion.unitI : ℍ[ℝ]) := by
          rw [hq_nsω, hw4_val]; ext <;> simp
        left; refine ⟨rfl, ?_, Or.inr (Or.inr (Or.inl hq_I))⟩
        rcases hp_cases with rfl | ⟨h2p, _⟩
        · exact Or.inl rfl
        · exact Or.inr (by omega)
    · rcases hω_cond with hre_ω | h1_sω | h1_nsω
      · have hcos0 : Real.cos (2 * Real.pi / n) = 0 := by simpa [coe_rootOfUnity] using hre_ω
        have hn4 : n = 4 := (cos_two_pi_div_eq_zero_iff' hn).mp hcos0
        subst hn4
        left; refine ⟨rfl, ?_, Or.inl rfl⟩
        rcases hp_cases with rfl | ⟨h2p, _⟩
        · exact Or.inl rfl
        · exact Or.inr (by omega)
      · exact (hsn (by simpa [coe_rootOfUnity] using congrArg QuaternionAlgebra.imI h1_sω)).elim
      · exact (hsn (by simpa [coe_rootOfUnity] using
          (congrArg QuaternionAlgebra.imI h1_nsω).symm)).elim
    · rcases hω_cond with hre_ω | hm1_sω | hm1_nsω
      · have hcos0 : Real.cos (2 * Real.pi / n) = 0 := by simpa [coe_rootOfUnity] using hre_ω
        have hn4 : n = 4 := (cos_two_pi_div_eq_zero_iff' hn).mp hcos0
        subst hn4
        left; refine ⟨rfl, ?_, Or.inr (Or.inl rfl)⟩
        rcases hp_cases with rfl | ⟨h2p, _⟩
        · exact Or.inl rfl
        · exact Or.inr (by omega)
      · exact (hsn (by simpa [coe_rootOfUnity] using congrArg QuaternionAlgebra.imI hm1_sω)).elim
      · exact (hsn (by simpa [coe_rootOfUnity] using
          (congrArg QuaternionAlgebra.imI hm1_nsω).symm)).elim
  · have hdiag_p42 : ∀ {p' : ℕ}, p' = 4 ∨ p' = 2 → ∀ {x : ℍ[ℝ]}, Quaternion.normSq x = 1 →
        (((rootOfUnity 4 ^ p' : unitary ℍ[ℝ]) : ℍ[ℝ]) ≠ 1 →
          ((rootOfUnity 4 ^ p' : unitary ℍ[ℝ]) : ℍ[ℝ]) = -(↑(Quaternion.normSq x) : ℍ[ℝ])) := by
      rintro p' (rfl | rfl) x hnx hne
      · exfalso; apply hne
        exact congrArg Subtype.val ((rootOfUnity_pow_eq_one_iff (by norm_num) (dvd_refl 4)).mpr rfl)
      · rw [hnx, (rootOfUnity_pow_eq_neg_one_iff (by norm_num) (by norm_num : 2 ∣ 4)).mpr rfl]
        simp
    rintro (⟨rfl, hp42, (rfl | rfl | rfl | rfl)⟩ | ⟨rfl, z, _, rfl⟩ | ⟨h2p, z, hnz1, rfl⟩)
    · refine ⟨⟨Or.inr (Or.inl rfl), Or.inl ?_⟩, hdiag_p42 hp42 (by simp)⟩
      rw [hw4_val]; simp
    · refine ⟨⟨Or.inr (Or.inr rfl), Or.inl ?_⟩, hdiag_p42 hp42 (by simp)⟩
      rw [hw4_val]; simp
    · refine ⟨⟨Or.inl (by simp), Or.inr (Or.inr ?_)⟩,
        hdiag_p42 hp42 (by simp [Quaternion.normSq_def'])⟩
      rw [hw4_val]; ext <;> simp
    · refine ⟨⟨Or.inl (by simp), Or.inr (Or.inl ?_)⟩,
        hdiag_p42 hp42 (by simp [Quaternion.normSq_def'])⟩
      rw [hw4_val]; ext <;> simp
    · refine ⟨⟨Or.inl ?_, Or.inl ?_⟩, fun hne ↦ absurd
        (congrArg Subtype.val ((rootOfUnity_pow_eq_one_iff (by omega) (dvd_refl p)).mpr rfl)) hne⟩
      · simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]
      · rw [re_mul_quat_eq, coe_rootOfUnity]
        simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]
    · have hnq1 : Quaternion.normSq (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) = 1 := by
        rwa [normSq_ofComplex_mul_unitJ]
      refine ⟨⟨Or.inl ?_, Or.inl ?_⟩, fun _ ↦ ?_⟩
      · simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]
      · rw [re_mul_quat_eq, coe_rootOfUnity]
        simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]
      · rw [hnq1, (rootOfUnity_pow_eq_neg_one_iff (by omega) hp).mpr h2p]; simp

/-- **Theorem (`imprimiitivecomplexsys`) & Table `ComplexSystems-table` (all decompositions over
$\mathbb{H}$)**: Complete classification of all quaternionic systems of imprimitivity of
$G(n, p, 2)$ ($n \ge 3$, $p \mid n$), normalized to $|z| \le 1$ as in Table
`ComplexSystems-table`. -/
theorem imprimiitivecomplexsys_quat {n p : ℕ} (hn : 3 ≤ n) (hp : p ∣ n)
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (complexImprimitiveGroup n p) S ↔
      S = orthSystem (0 : ℍ[ℝ]) ∨
      (n = 4 ∧ (p = 4 ∨ p = 2) ∧
        (S = orthSystem (1 : ℍ[ℝ]) ∨ S = orthSystem (Quaternion.unitI : ℍ[ℝ]))) ∨
      (p = n ∧ ∃ z : ℂ, z ≠ 0 ∧ Complex.normSq z ≤ 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) ∨
      (2 * p = n ∧ ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) := by
  have hstd : IsImprimitivitySystem (complexImprimitiveGroup n p) (orthSystem (0 : ℍ[ℝ])) := by
    rw [complexImprimitiveGroup_def, imprimitiveReflGroup_def,
      isImprimitivitySystem_orthSystem_iff_abcdq _ (by
        rintro g (⟨β, _, rfl⟩ | ⟨h, _, rfl⟩)
        · exact swapRefl_mem_unitary β
        · exact diagRefl_mem_unitary h)]
    rintro g (⟨β, _, rfl⟩ | ⟨h, _, rfl⟩)
    · left; simp [val_swapRefl]
    · right; simp [val_diagRefl]
  constructor
  · intro hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_quat
      (isUnitarySubgroup_complexImprimitiveGroup n p) (isIrreducible_complexImprimitiveGroup hn) hS
    obtain ⟨q, hnq, rfl⟩ := doublecountinprop_quat.1 S horth
    by_cases hq0 : q = 0
    · exact Or.inl (hq0 ▸ rfl)
    · rcases (imprimiitivecomplexsys_orthSystem hn hp hq0).mp hS with
        ⟨rfl, hp42, (rfl | rfl | rfl | rfl)⟩ |
        ⟨rfl, z, hz0, rfl⟩ | ⟨h2p, z, hnz1, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, hp42, Or.inl rfl⟩)
      · right; left; refine ⟨rfl, hp42, Or.inl ?_⟩
        exact (orthSystem_eq_iff_quat (-1) 1).mpr (Or.inr (by simp))
      · exact Or.inr (Or.inl ⟨rfl, hp42, Or.inr rfl⟩)
      · right; left; refine ⟨rfl, hp42, Or.inr ?_⟩
        exact (orthSystem_eq_iff_quat (-(Quaternion.unitI : ℍ[ℝ])) (Quaternion.unitI : ℍ[ℝ])).mpr
          (Or.inr (by ext <;> simp))
      · right; right; left
        rw [normSq_ofComplex_mul_unitJ] at hnq
        exact ⟨rfl, z, hz0, hnq, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h2p, z, hnz1, rfl⟩))
  · rintro (rfl | ⟨rfl, hp42, (rfl | rfl)⟩ | ⟨rfl, z, hz0, _, rfl⟩ | ⟨h2p, z, hnz1, rfl⟩)
    · exact hstd
    · exact (imprimiitivecomplexsys_orthSystem hn hp one_ne_zero).mpr
        (Or.inl ⟨rfl, hp42, Or.inl rfl⟩)
    · have hI_ne : (Quaternion.unitI : ℍ[ℝ]) ≠ 0 := fun h ↦
        (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg QuaternionAlgebra.imI h)
      exact (imprimiitivecomplexsys_orthSystem hn hp hI_ne).mpr
        (Or.inl ⟨rfl, hp42, Or.inr (Or.inr (Or.inl rfl))⟩)
    · have hzj_ne : Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]) ≠ 0 :=
        mul_ne_zero (fun h ↦ hz0 (Quaternion.ofComplex.injective (h.trans (map_zero _).symm)))
          (fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg QuaternionAlgebra.imJ h))
      exact (imprimiitivecomplexsys_orthSystem hn hp hzj_ne).mpr
        (Or.inr (Or.inl ⟨rfl, z, hz0, rfl⟩))
    · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hnz1
      have hzj_ne : Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]) ≠ 0 :=
        mul_ne_zero (fun h ↦ hz0 (Quaternion.ofComplex.injective (h.trans (map_zero _).symm)))
          (fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg QuaternionAlgebra.imJ h))
      exact (imprimiitivecomplexsys_orthSystem hn hp hzj_ne).mpr
        (Or.inr (Or.inr ⟨h2p, z, hnz1, rfl⟩))

/-- **Table `ComplexSystems-table` (complex column for $G(n, p, 2)$) & Remark (lines 1613–1616)**:
Over $\mathbb{C}$, the only $G(n, p, 2)$ ($n \ge 3$, $p \mid n$) admitting systems of imprimitivity
other than the standard basis `orthSystem 0` are $G(4, 4, 2)$ and $G(4, 2, 2)$, which additionally
admit `orthSystem 1` and `orthSystem Complex.I`. -/
theorem imprimiitivecomplexsys_complex {n p : ℕ} (hn : 3 ≤ n) (hp : p ∣ n)
    (S : Set (Submodule ℂᵐᵒᵖ (Fin 2 → ℂ))) :
    IsImprimitivitySystem (complexImprimitiveGroupC n p) S ↔
      S = orthSystem (0 : ℂ) ∨
      (n = 4 ∧ (p = 4 ∨ p = 2) ∧
        (S = orthSystem (1 : ℂ) ∨ S = orthSystem Complex.I)) := by
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  have hiff := fun z ↦ isImprimitivitySystem_map_complexToQuatGL_orthSystem_iff
    (isUnitarySubgroup_complexImprimitiveGroupC n p) z
  rw [map_complexToQuatGL_complexImprimitiveGroupC] at hiff
  constructor
  · intro hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_complex
      (isUnitarySubgroup_complexImprimitiveGroupC n p)
      (isIrreducible_complexImprimitiveGroupC hn) hS
    obtain ⟨w, _, rfl⟩ := doublecountinprop_complex.1 S horth
    by_cases hw0 : w = 0
    · exact Or.inl (hw0 ▸ rfl)
    · have hqw0 : Quaternion.ofComplex w ≠ 0 := fun h ↦
        hw0 (Quaternion.ofComplex.injective (h.trans (map_zero _).symm))
      have hquat := (hiff w).mpr hS
      rcases (imprimiitivecomplexsys_orthSystem hn hp hqw0).mp hquat with
        ⟨rfl, hp42, (h1 | hm1 | hI | hmI)⟩ |
        ⟨_, z, hz0, hzj⟩ | ⟨_, z, hnz1, hzj⟩
      · right; refine ⟨rfl, hp42, Or.inl ?_⟩
        have : w = 1 := Quaternion.ofComplex.injective (h1.trans (map_one _).symm)
        rw [this]
      · right; refine ⟨rfl, hp42, Or.inl ?_⟩
        have hneg1 : Quaternion.ofComplex (-1) = -1 := by rw [map_neg, map_one]
        have : w = -1 := Quaternion.ofComplex.injective (hm1.trans hneg1.symm)
        rw [this]
        exact (doublecountinprop_complex.2.1 (-1) 1).mpr (Or.inr (by simp))
      · right; refine ⟨rfl, hp42, Or.inr ?_⟩
        have : w = Complex.I := Quaternion.ofComplex.injective (hI.trans hofI.symm)
        rw [this]
      · right; refine ⟨rfl, hp42, Or.inr ?_⟩
        have hnegI : Quaternion.ofComplex (-Complex.I) = -(Quaternion.unitI : ℍ[ℝ]) := by
          rw [map_neg, hofI]
        have : w = -Complex.I := Quaternion.ofComplex.injective (hmI.trans hnegI.symm)
        rw [this]
        exact (doublecountinprop_complex.2.1 (-Complex.I) Complex.I).mpr (Or.inr (by simp))
      · exfalso
        have hj := congrArg QuaternionAlgebra.imJ hzj
        have hk := congrArg QuaternionAlgebra.imK hzj
        simp [Quaternion.coe_ofComplex, Quaternion.coeComplex] at hj hk
        exact hz0 (Complex.ext hj.symm hk.symm)
      · exfalso
        have hj := congrArg QuaternionAlgebra.imJ hzj
        have hk := congrArg QuaternionAlgebra.imK hzj
        simp [Quaternion.coe_ofComplex, Quaternion.coeComplex] at hj hk
        have hz0 : z = 0 := Complex.ext hj.symm hk.symm
        simp [hz0] at hnz1
  · rintro (rfl | ⟨rfl, hp42, (rfl | rfl)⟩)
    · rw [← hiff 0, map_zero]
      exact (imprimiitivecomplexsys_quat hn hp _).mpr (Or.inl rfl)
    · rw [← hiff 1, map_one]
      exact (imprimiitivecomplexsys_quat hn hp _).mpr (Or.inr (Or.inl ⟨rfl, hp42, Or.inl rfl⟩))
    · rw [← hiff Complex.I, hofI]
      exact (imprimiitivecomplexsys_quat hn hp _).mpr (Or.inr (Or.inl ⟨rfl, hp42, Or.inr rfl⟩))

end ImprimitiveComplexSys

/-! ### 3. Example `G442conjexample`: Explicit Conjugation of $G(4, 4, 2)$ and $G(4, 2, 2)$ -/

section G442ConjExample

/-- Unitary change-of-basis matrix $U_{(1,1)} = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -1 \\ 1 & 1
\end{pmatrix} \in \mathrm{GL}_2(\mathbb{C})$ corresponding to $\{(1, 1), (-1, 1)\}$ in Example
`G442conjexample`. -/
noncomputable def g442BasisOne : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  unitOfUnitary ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 (1 : ℂ) (-1) 1 1) (by
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_smul, mat2_conjTranspose]
    have hstar : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp
    have h1 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 (1 : ℂ) 1 (-1) 1) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 (1 : ℂ) (-1) 1 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, mat2_mul, mat2_one]
      exact mat2_ext (by simp; norm_num) (by simp) (by simp) (by simp; norm_num)
    have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 (1 : ℂ) (-1) 1 1) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 (1 : ℂ) 1 (-1) 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, mat2_mul, mat2_one]
      exact mat2_ext (by simp; norm_num) (by simp) (by simp) (by simp; norm_num)
    simpa [hstar, mat2_smul] using And.intro h1 h2)

@[simp] theorem val_g442BasisOne :
    (g442BasisOne : Matrix (Fin 2) (Fin 2) ℂ) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 (1 : ℂ) (-1) 1 1) := by rfl

theorem val_inv_g442BasisOne :
    (g442BasisOne⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).1 =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 (1 : ℂ) 1 (-1) 1) := by
  change ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 (1 : ℂ) (-1) 1 1)ᴴ = _
  rw [mat2_smul, mat2_conjTranspose, mat2_smul]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- **Example `G442conjexample` (system $\{(1, 1), (-1, 1)\}$)**: Conjugating the generators
$M_1, M_i, D_{-1}$ of $G(4, 4, 2)$ and $G(4, 2, 2)$ by `g442BasisOne` gives
$\mathrm{diag}(1, -1)$, $M_i$, and $M_1$ (line 1095). -/
theorem g442_conj_basisOne :
    (g442BasisOne⁻¹ * swapReflC 1 * g442BasisOne).1 = mat2 1 0 0 (-1) ∧
    (g442BasisOne⁻¹ * swapReflC (rootOfUnityC 4) * g442BasisOne).1 =
      mat2 0 Complex.I (-Complex.I) 0 ∧
    (g442BasisOne⁻¹ * diagReflC (rootOfUnityC 4 ^ 2) * g442BasisOne).1 = mat2 0 1 1 0 := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hw4 : (rootOfUnityC 4 : ℂ) = Complex.I := by
    have hc : Real.cos (2 * Real.pi / 4) = 0 := by
      rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hs : Real.sin (2 * Real.pi / 4) = 1 := by
      rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    apply Complex.ext <;> simp [coe_rootOfUnityC, hc, hs]
  have hw4_sq : ((rootOfUnityC 4 ^ 2 : unitary ℂ) : ℂ) = -1 := by
    rw [SubmonoidClass.coe_pow, hw4]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul, val_inv_g442BasisOne, val_swapReflC, val_g442BasisOne,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul, mat2_mul]
    refine mat2_ext ?_ (by simp) (by simp) ?_
    · apply Complex.ext
      · simp; norm_num
      · simp
    · apply Complex.ext
      · simp; norm_num
      · simp
  · rw [Units.val_mul, Units.val_mul, val_inv_g442BasisOne, val_swapReflC, hw4, val_g442BasisOne,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul, mat2_mul]
    refine mat2_ext (by simp) ?_ ?_ (by simp)
    · apply Complex.ext
      · simp
      · simp; norm_num
    · apply Complex.ext
      · simp
      · simp; norm_num
  · rw [Units.val_mul, Units.val_mul, val_inv_g442BasisOne, val_diagReflC, hw4_sq,
      val_g442BasisOne, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq,
      mat2_mul, mat2_mul]
    refine mat2_ext (by simp) ?_ ?_ (by simp)
    · apply Complex.ext
      · simp; norm_num
      · simp
    · apply Complex.ext
      · simp; norm_num
      · simp

/-- **Example `G442conjexample` (system $\{(1, i), (i, 1)\}$)**: Conjugating the generators
$M_1, M_i, D_{-1}$ of $G(4, 4, 2)$ and $G(4, 2, 2)$ by `symBasisI` gives
$M_1$, $\mathrm{diag}(-1, 1)$, and $M_{-i}$ (line 1097), directly mapping $G(4, 4, 2)$ onto
$G(2, 1, 2) = D_4$. -/
theorem g442_conj_symBasisI :
    (symBasisI⁻¹ * swapReflC 1 * symBasisI).1 = mat2 0 1 1 0 ∧
    (symBasisI⁻¹ * swapReflC (rootOfUnityC 4) * symBasisI).1 = mat2 (-1) 0 0 1 ∧
    (symBasisI⁻¹ * diagReflC (rootOfUnityC 4 ^ 2) * symBasisI).1 =
      mat2 0 (-Complex.I) Complex.I 0 ∧
    (dihedralBasisU⁻¹ * diagReflC (rootOfUnityC 4 ^ 2) * dihedralBasisU).1 =
      mat2 0 Complex.I (-Complex.I) 0 ∧
    (complexImprimitiveGroupC 4 4).map (MulAut.conj symBasisI⁻¹).toMonoidHom =
      complexImprimitiveGroupC 2 1 := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hw4 : (rootOfUnityC 4 : ℂ) = Complex.I := by
    have hc : Real.cos (2 * Real.pi / 4) = 0 := by
      rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hs : Real.sin (2 * Real.pi / 4) = 1 := by
      rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    apply Complex.ext <;> simp [coe_rootOfUnityC, hc, hs]
  have hw4_sq : ((rootOfUnityC 4 ^ 2 : unitary ℂ) : ℂ) = -1 := by
    rw [SubmonoidClass.coe_pow, hw4]; simp
  have h1 : (symBasisI⁻¹ * swapReflC 1 * symBasisI).1 = mat2 0 1 1 0 := by
    rw [Units.val_mul, Units.val_mul, val_inv_symBasisI, val_swapReflC, val_symBasisI,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul, mat2_mul]
    refine mat2_ext (by simp) ?_ ?_ (by simp)
    · apply Complex.ext
      · simp; norm_num
      · simp
    · apply Complex.ext
      · simp; norm_num
      · simp
  have h2 : (symBasisI⁻¹ * swapReflC (rootOfUnityC 4) * symBasisI).1 =
      mat2 (-1) 0 0 1 := by
    rw [Units.val_mul, Units.val_mul, val_inv_symBasisI, val_swapReflC, hw4, val_symBasisI,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul, mat2_mul]
    refine mat2_ext ?_ (by simp) (by simp) ?_
    · apply Complex.ext
      · simp; norm_num
      · simp
    · apply Complex.ext
      · simp; norm_num
      · simp
  have h3 : (symBasisI⁻¹ * diagReflC (rootOfUnityC 4 ^ 2) * symBasisI).1 =
      mat2 0 (-Complex.I) Complex.I 0 := by
    rw [Units.val_mul, Units.val_mul, val_inv_symBasisI, val_diagReflC, hw4_sq, val_symBasisI,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul, mat2_mul]
    refine mat2_ext (by simp) ?_ ?_ (by simp)
    · apply Complex.ext
      · simp
      · simp; norm_num
    · apply Complex.ext
      · simp
      · simp; norm_num
  have h3' : (dihedralBasisU⁻¹ * diagReflC (rootOfUnityC 4 ^ 2) * dihedralBasisU).1 =
      mat2 0 Complex.I (-Complex.I) 0 := by
    rw [Units.val_mul, Units.val_mul, dihedralBasisU_inv, val_dihedralBasisU, val_diagReflC, hw4_sq,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul, mat2_mul]
    refine mat2_ext (by simp) ?_ ?_ (by simp)
    · apply Complex.ext
      · simp
      · simp; norm_num
    · apply Complex.ext
      · simp
      · simp; norm_num
  refine ⟨h1, h2, h3, h3', ?_⟩
  have hcoe_neg1 : ((-1 : unitary ℂ) : ℂ) = -1 := rfl
  have hw2 : rootOfUnityC 2 = -1 := by
    apply Subtype.ext
    rw [coe_rootOfUnityC, hcoe_neg1]
    have h : 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
    rw [h, Real.cos_pi, Real.sin_pi]
    apply Complex.ext <;> simp
  rw [complexImprimitiveGroupC_def, rootOfUnityC_pow_self, MonoidHom.map_closure,
    complexImprimitiveGroupC_def, hw2, pow_one]
  have hu1 : symBasisI⁻¹ * swapReflC 1 * symBasisI = swapReflC 1 :=
    Units.ext (by rw [h1, val_swapReflC]; simp)
  have hu2 : symBasisI⁻¹ * swapReflC (rootOfUnityC 4) * symBasisI = diagReflC (-1) :=
    Units.ext h2
  have hd1 : diagReflC 1 = 1 := Units.ext (by simp [mat2_one])
  rw [hd1]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨g, (rfl | rfl | rfl), rfl⟩
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, hu1]
      exact Subgroup.subset_closure (by simp)
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, hu2]
      exact Subgroup.subset_closure (by simp)
    · simp
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · refine Subgroup.subset_closure ⟨swapReflC 1, by simp, ?_⟩
      simp [hu1]
    · have hm1 : swapReflC 1 ∈
          Subgroup.closure ((MulAut.conj symBasisI⁻¹).toMonoidHom ''
            {swapReflC 1, swapReflC (rootOfUnityC 4), 1}) :=
        Subgroup.subset_closure ⟨swapReflC 1, by simp, by simp [hu1]⟩
      have hd_m1 : diagReflC (-1) ∈
          Subgroup.closure ((MulAut.conj symBasisI⁻¹).toMonoidHom ''
            {swapReflC 1, swapReflC (rootOfUnityC 4), 1}) :=
        Subgroup.subset_closure ⟨swapReflC (rootOfUnityC 4), by simp, by simp [hu2]⟩
      have heq : diagReflC (-1) * swapReflC 1 * diagReflC (-1) = swapReflC (-1) :=
        Units.ext (by simp [Units.val_mul, val_diagReflC, val_swapReflC, hcoe_neg1])
      rw [← heq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hd_m1 hm1) hd_m1
    · refine Subgroup.subset_closure ⟨swapReflC (rootOfUnityC 4), by simp, ?_⟩
      simp [hu2]

end G442ConjExample

/-! ### 4. Example `zjmechanics` & Eq. `j-iso` -/

section ZjMechanics

/-- Algebraic helper: $(z j)^2 = -|z|^2$ in $\mathbb{H}$. -/
private lemma ofComplex_mul_unitJ_sq (z : ℂ) :
    (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) *
      (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) = -(↑(Complex.normSq z) : ℍ[ℝ]) := by
  ext <;> simp [Complex.normSq_apply] <;> ring

/-- Algebraic helper: $\overline{z j} = -z j$ in $\mathbb{H}$. -/
private lemma star_ofComplex_mul_unitJ (z : ℂ) :
    star (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) =
      -(Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) := by
  ext <;> simp

/-- Unitary change-of-basis matrix
$U_{zj} = \frac{1}{\sqrt{1 + |z|^2}} \begin{pmatrix} 1 & z j \\ z j & 1 \end{pmatrix}$ from
Eq. `zjmechanics`. -/
noncomputable def zjBasisMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  (Real.sqrt (1 + Complex.normSq z))⁻¹ •
    mat2 1 (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))
           (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) 1

theorem zjBasisMat_def (z : ℂ) :
    zjBasisMat z =
      (Real.sqrt (1 + Complex.normSq z))⁻¹ •
        mat2 1 (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))
               (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) 1 := by rfl

@[simp] theorem zjBasisMat_conjTranspose (z : ℂ) :
    (zjBasisMat z)ᴴ =
      (Real.sqrt (1 + Complex.normSq z))⁻¹ •
        mat2 1 (-(Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])))
               (-(Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) 1 := by
  rw [zjBasisMat_def, mat2_smul, mat2_conjTranspose, mat2_smul]
  refine mat2_ext (by simp) ?_ ?_ (by simp) <;> (ext <;> simp)

theorem zjBasisMat_mem_unitary (z : ℂ) :
    zjBasisMat z ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hpos : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  have hsq : (Real.sqrt (1 + Complex.normSq z))⁻¹ * (Real.sqrt (1 + Complex.normSq z))⁻¹ =
      (1 + Complex.normSq z)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have hmul : (1 + Complex.normSq z)⁻¹ * (1 + Complex.normSq z) = 1 :=
    inv_mul_cancel₀ hpos.ne'
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, zjBasisMat_conjTranspose, zjBasisMat_def]
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, mat2_mul, mat2_one]
    refine mat2_ext ?_ (by simp) (by simp) ?_ <;>
      (simp only [mat2_00, mat2_11, Matrix.smul_apply, mul_one, one_mul, neg_mul,
        ofComplex_mul_unitJ_sq, neg_neg]
       ext <;> simp; linarith)
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, mat2_mul, mat2_one]
    refine mat2_ext ?_ (by simp) (by simp) ?_ <;>
      (simp only [mat2_00, mat2_11, Matrix.smul_apply, mul_one, one_mul, mul_neg,
        ofComplex_mul_unitJ_sq, neg_neg]
       ext <;> simp; linarith)

/-- `zjBasisMat z` packaged as a unit $U_{zj} \in \mathrm{GL}_2(\mathbb{H})$ (Eq. `zjmechanics`). -/
noncomputable def zjBasisUnit (z : ℂ) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  unitOfUnitary (zjBasisMat z) (zjBasisMat_mem_unitary z)

@[simp] theorem val_zjBasisUnit (z : ℂ) :
    (zjBasisUnit z : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = zjBasisMat z := by rfl

/-- Explicit inverse formula $U_{zj}^{-1} = U_{zj}^*$ (Eq. `zjmechanics`). -/
theorem val_inv_zjBasisUnit (z : ℂ) :
    (zjBasisUnit z)⁻¹.1 =
      (Real.sqrt (1 + Complex.normSq z))⁻¹ •
        mat2 1 (-(Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])))
               (-(Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) 1 := by
  change (zjBasisMat z)ᴴ = _
  exact zjBasisMat_conjTranspose z

/-- `zjBasisUnit z` maps the standard system `orthSystem 0` onto `orthSystem (z j)`. -/
theorem image_zjBasisUnit_orthSystem_zero (z : ℂ) :
    (fun V ↦ V.map (mulVecRightLinear ℍ[ℝ] (zjBasisUnit z).1)) '' orthSystem (0 : ℍ[ℝ]) =
      orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) := by
  let c : ℝ := (Real.sqrt (1 + Complex.normSq z))⁻¹
  have hc_ne : c ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith [Complex.normSq_nonneg z]))
  have hsmul (x : ℍ[ℝ]) : c • x = x * (c : ℍ[ℝ]) := by ext <;> simp [mul_comm]
  have h0 : (ℍ[ℝ]ᵐᵒᵖ ∙ (![1, 0] : Fin 2 → ℍ[ℝ])).map
      (mulVecRightLinear ℍ[ℝ] (zjBasisUnit z).1) =
      ℍ[ℝ]ᵐᵒᵖ ∙ (![1, Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])] : Fin 2 → ℍ[ℝ]) := by
    rw [Submodule.map_span, Set.image_singleton]
    have hv : mulVecRightLinear ℍ[ℝ] (zjBasisUnit z).1 ![1, 0] =
        MulOpposite.op (c : ℍ[ℝ]) •
          (![1, Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])] : Fin 2 → ℍ[ℝ]) :=
      vec2_ext (by simp [zjBasisMat_def, c, hsmul]) (by simp [zjBasisMat_def, c, hsmul])
    rw [hv]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ fun h ↦
      hc_ne (by simpa using congrArg (fun x ↦ (MulOpposite.unop x).re) h)) _
  have h1 : (ℍ[ℝ]ᵐᵒᵖ ∙ (![0, 1] : Fin 2 → ℍ[ℝ])).map
      (mulVecRightLinear ℍ[ℝ] (zjBasisUnit z).1) =
      ℍ[ℝ]ᵐᵒᵖ ∙ (![-star (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])), 1] :
        Fin 2 → ℍ[ℝ]) := by
    rw [Submodule.map_span, Set.image_singleton]
    have hv : mulVecRightLinear ℍ[ℝ] (zjBasisUnit z).1 ![0, 1] =
        MulOpposite.op (c : ℍ[ℝ]) •
          (![-star (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])), 1] : Fin 2 → ℍ[ℝ]) := by
      rw [star_ofComplex_mul_unitJ, neg_neg]
      exact vec2_ext (by simp [zjBasisMat_def, c, hsmul]) (by simp [zjBasisMat_def, c, hsmul])
    rw [hv]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ fun h ↦
      hc_ne (by simpa using congrArg (fun x ↦ (MulOpposite.unop x).re) h)) _
  rw [orthSystem_zero, orthSystem_def, Set.image_pair, h0, h1]

/-- **Example `zjmechanics` (generator conjugations, lines 1112–1114)**: Under conjugation by
`zjBasisUnit z`, $M_1$ and $M_{\omega_n}$ are fixed pointwise, while $D_{\omega_n^p}$ transforms to
the explicit $2 \times 2$ matrix in lines 1113–1114. -/
theorem zjMechanics_conj_generators (z : ℂ) (n p : ℕ) :
    (zjBasisUnit z)⁻¹ * swapRefl 1 * zjBasisUnit z = swapRefl 1 ∧
    (zjBasisUnit z)⁻¹ * swapRefl (rootOfUnity n) * zjBasisUnit z = swapRefl (rootOfUnity n) ∧
    ((zjBasisUnit z)⁻¹ * diagRefl (rootOfUnity n ^ p) * zjBasisUnit z).1 =
      (1 + Complex.normSq z)⁻¹ •
        mat2 (((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) + (↑(Complex.normSq z) : ℍ[ℝ]))
             ((((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) - 1) *
                (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])))
             ((1 - star ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ])) *
                (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])))
             (star ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) *
                (↑(Complex.normSq z) : ℍ[ℝ]) + 1) := by
  have hpos : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  have hsq : (Real.sqrt (1 + Complex.normSq z))⁻¹ * (Real.sqrt (1 + Complex.normSq z))⁻¹ =
      (1 + Complex.normSq z)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have hmul : (1 + Complex.normSq z)⁻¹ * (1 + Complex.normSq z) = 1 :=
    inv_mul_cancel₀ hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_inv_zjBasisUnit, val_swapRefl, val_zjBasisUnit,
      zjBasisMat_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul,
      mat2_mul]
    refine mat2_ext (by simp) ?_ ?_ (by simp) <;>
      (simp only [mat2_01, mat2_10, Matrix.smul_apply, Submonoid.coe_one, star_one, mul_zero,
        mul_one, one_mul, neg_mul, ofComplex_mul_unitJ_sq, neg_neg, zero_add, add_zero]
       ext <;> simp; linarith)
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_inv_zjBasisUnit, val_swapRefl, val_zjBasisUnit,
      zjBasisMat_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul,
      mat2_mul]
    let w : ℂ := (rootOfUnityC n : ℂ)
    have hw : (rootOfUnity n : ℍ[ℝ]) = Quaternion.ofComplex w := (ofComplex_rootOfUnityC n).symm
    have hmul' : (1 + (z.re * z.re + z.im * z.im))⁻¹ * (1 + (z.re * z.re + z.im * z.im)) = 1 := by
      simpa [Complex.normSq_apply] using hmul
    generalize hr : (1 + (z.re * z.re + z.im * z.im))⁻¹ = r at hmul'
    have hns : (1 + Complex.normSq z)⁻¹ = r := by simpa [Complex.normSq_apply] using hr
    rw [hns]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [mat2_00, Matrix.smul_apply, hw]; ext <;> simp <;> ring
    · simp only [mat2_01, Matrix.smul_apply, hw]
      ext
      · simp; linear_combination w.re * hmul'
      · simp; linear_combination w.im * hmul'
      · simp
      · simp
    · simp only [mat2_10, Matrix.smul_apply, hw]
      ext
      · simp; linear_combination w.re * hmul'
      · simp; linear_combination -w.im * hmul'
      · simp
      · simp
    · simp only [mat2_11, Matrix.smul_apply, hw]; ext <;> simp <;> ring
  · rw [Units.val_mul, Units.val_mul, val_inv_zjBasisUnit, val_diagRefl, val_zjBasisUnit,
      zjBasisMat_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul,
      mat2_mul]
    let wp : ℂ := ((rootOfUnityC n ^ p : unitary ℂ) : ℂ)
    have hwp : ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) = Quaternion.ofComplex wp := by
      rw [SubmonoidClass.coe_pow, ← ofComplex_rootOfUnityC, ← map_pow, ← SubmonoidClass.coe_pow]
    congr 1
    refine mat2_ext ?_ ?_ ?_ ?_ <;>
      (simp only [mat2_00, mat2_01, mat2_10, mat2_11, hwp]
       ext <;> simp [Complex.normSq_apply] <;> ring)

/-- **Eq. `j-iso` (lines 1118–1124)**: Explicit conjugation of $M_j =
\begin{pmatrix} 0 & j \\ -j & 0 \end{pmatrix}$ by `zjBasisUnit z`, and proof that the resulting
matrix is monomial with real entries if and only if $z = 1 \lor z = -1$. -/
theorem zjMechanics_conj_swapRefl_unitJ (z : ℂ) :
    ((zjBasisUnit z)⁻¹ * swapRefl Quaternion.unitJ * zjBasisUnit z).1 =
      (1 + Complex.normSq z)⁻¹ •
        mat2 (-(↑(2 * z.re) : ℍ[ℝ]))
             (Quaternion.ofComplex (1 - z ^ 2) * (Quaternion.unitJ : ℍ[ℝ]))
             (Quaternion.ofComplex (z ^ 2 - 1) * (Quaternion.unitJ : ℍ[ℝ]))
             (↑(2 * z.re) : ℍ[ℝ]) ∧
    ((IsMonomialMatrix ((zjBasisUnit z)⁻¹ * swapRefl Quaternion.unitJ * zjBasisUnit z).1 ∧
      ∀ i k : Fin 2, ∃ r : ℝ,
        ((zjBasisUnit z)⁻¹ * swapRefl Quaternion.unitJ * zjBasisUnit z).1 i k = (r : ℍ[ℝ])) ↔
      z = 1 ∨ z = -1) := by
  have hpos : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  have hsq : (Real.sqrt (1 + Complex.normSq z))⁻¹ * (Real.sqrt (1 + Complex.normSq z))⁻¹ =
      (1 + Complex.normSq z)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have hform : ((zjBasisUnit z)⁻¹ * swapRefl Quaternion.unitJ * zjBasisUnit z).1 =
      (1 + Complex.normSq z)⁻¹ •
        mat2 (-(↑(2 * z.re) : ℍ[ℝ]))
             (Quaternion.ofComplex (1 - z ^ 2) * (Quaternion.unitJ : ℍ[ℝ]))
             (Quaternion.ofComplex (z ^ 2 - 1) * (Quaternion.unitJ : ℍ[ℝ]))
             (↑(2 * z.re) : ℍ[ℝ]) := by
    rw [Units.val_mul, Units.val_mul, val_inv_zjBasisUnit, val_swapRefl, val_zjBasisUnit,
      zjBasisMat_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul,
      mat2_mul]
    congr 1
    refine mat2_ext ?_ ?_ ?_ ?_ <;> (ext <;> simp [sq] <;> ring)
  refine ⟨hform, ?_⟩
  rw [hform]
  have hc_ne : ((1 + Complex.normSq z)⁻¹ : ℝ) ≠ 0 := inv_ne_zero hpos.ne'
  constructor
  · rintro ⟨_, hreal⟩
    obtain ⟨r, hr⟩ := hreal 0 1
    have hj := congrArg QuaternionAlgebra.imJ hr
    have hk := congrArg QuaternionAlgebra.imK hr
    simp only [Matrix.smul_apply, mat2_01, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul, Quaternion.imJ_coe, Quaternion.imK_coe] at hj hk
    have hj0 : (Quaternion.ofComplex (1 - z ^ 2) * (Quaternion.unitJ : ℍ[ℝ])).imJ = 0 :=
      (mul_eq_zero.mp hj).resolve_left hc_ne
    have hk0 : (Quaternion.ofComplex (1 - z ^ 2) * (Quaternion.unitJ : ℍ[ℝ])).imK = 0 :=
      (mul_eq_zero.mp hk).resolve_left hc_ne
    have hz2 : 1 - z ^ 2 = 0 := by
      apply Complex.ext
      · simpa using hj0
      · simpa using hk0
    have hfac : (z - 1) * (z + 1) = 0 := by linear_combination -hz2
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
  · rintro (rfl | rfl)
    · simp only [Complex.normSq_one, one_pow, sub_self, map_zero, zero_mul, Complex.one_re,
        mul_one]
      refine ⟨Or.inr ⟨by simp, by simp, ?_, ?_⟩, fun i k ↦ ?_⟩
      · intro h; have := congrArg QuaternionAlgebra.re h; norm_num at this
      · intro h; have := congrArg QuaternionAlgebra.re h; norm_num at this
      · fin_cases i <;> fin_cases k
        · exact ⟨-1, by ext <;> simp; norm_num⟩
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨1, by ext <;> simp; norm_num⟩
    · simp only [Complex.normSq_neg, Complex.normSq_one, even_two.neg_pow, one_pow, sub_self,
        map_zero, zero_mul, Complex.neg_re, Complex.one_re, mul_neg, mul_one, Quaternion.coe_neg,
        neg_neg]
      refine ⟨Or.inr ⟨by simp, by simp, ?_, ?_⟩, fun i k ↦ ?_⟩
      · intro h; have := congrArg QuaternionAlgebra.re h; norm_num at this
      · intro h; have := congrArg QuaternionAlgebra.re h; norm_num at this
      · fin_cases i <;> fin_cases k
        · exact ⟨1, by ext <;> simp; norm_num⟩
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨-1, by ext <;> simp; norm_num⟩

end ZjMechanics

end Papers.arxiv_2601_17075
end
