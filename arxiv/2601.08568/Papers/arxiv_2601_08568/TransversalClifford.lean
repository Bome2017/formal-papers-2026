module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Sai Mineesh Reddy, Navin Kashyap,
   "Asymptotically good CSS codes that realize the logical transversal Clifford group
   fault-tolerantly", arXiv:2601.08568 (v2), https://arxiv.org/abs/2601.08568. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08568.Preliminaries
public import Papers.arxiv_2601_08568.SignedCSS
public import Papers.arxiv_2601_08568.DivisibleCSS
public import Papers.arxiv_2601_08568.DivisibleRepetition
public import Papers.arxiv_2601_08568.CliffordGenerators
public import Papers.arxiv_2601_08568.AsymptoticCSS

import Mathlib.Tactic.FinCases

/-!
# Transversal Clifford Gates on Self-Dual Divisible CSS Codes (`arXiv:2601.08568v2`, §3.3 & App. B)

This module formalizes the transversal Clifford gate realizations on self-dual divisible CSS
codes from Section 3.3 and Appendix B of Reddy–Kashyap (`arXiv:2601.08568v2`):

1. **Logical realization closure properties (`RealizesLogicalUnitary.inv`,
   `RealizesLogicalUnitary.smul_log`, `RealizesLogicalTwoBlockUnitary.inv`,
   `RealizesLogicalTwoBlockUnitary.smul_log`)**: inversion and global phase absorption for
   single-block and two-block logical unitary realizations.
2. **Self-dual CSS transversal Hadamard (`selfDualCSS_transversal_hadamard`,
   `step1CosetBasis_dotProduct`, `step1_selfDualCSS_transversal_hadamard`)**: on any self-dual CSS
   code $C_2 = C_1^{\perp}$ with an orthonormal coset basis, physical transversal $H^{\otimes n}$
   realizes logical transversal $H^{\otimes k}$; in particular, this holds for every self-dual
   Step 1 CSS code (`main.tex:360`).
3. **Logical transversal $Z$ and $S = S^{\dagger} Z$ (`css_logical_transversal_Z`,
   `step1_selfDualCSS_transversal_S_via_Z`, `step1_selfDualCSS_transversal_S_dag_gate`)**:
   explicit logical transversal $Z$ via $E(0, z_{\mathrm{all}})$ ($z_{\mathrm{all}} = \sum_i y_i
   \in C_1 = C_2^{\perp}$) and realization of logical transversal $S$ both via $S = S^{\dagger} Z$
   (`main.tex:358-359`) and via uniform transversal $S^{\dagger}$.
4. **Appendix B two-block transversal $\mathrm{CZ}$ (`step1_transversal_cz`)**: across two
   identical blocks of a Step 1 divisible CSS code ($m \ge 2$), physical transversal
   $\mathrm{CZ}^{\otimes 2(n-t)}$ realizes logical transversal $\mathrm{CZ}^{\otimes 2t}$
   (`main.tex:690-717`).
5. **Full single- and two-qubit Clifford group realization
   (`step1_selfDualCSS_realizes_oneQubitClifford`,
   `step1_selfDualCSS_realizes_twoQubitClifford`)**: every single-qubit Clifford gate $U \in
   \mathcal{C}_1$ and every two-qubit Clifford gate $U \in \mathcal{C}_2$ is realized logically
   across the code block(s) via transversal physical Clifford gates.
-/

public section

namespace Papers.arxiv_2601_08568

open scoped Matrix MatrixGroups InnerProductSpace
open QuantumInformation TauCeti

section LogicalClosureHelpers

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma neg_one_pow_zmod2_add (u v : ZMod 2) :
    (-1 : ℂ) ^ (u + v).val = (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · have hval1 : (1 : ZMod 2).val = 1 := rfl
    rw [show (1 + 1 : ZMod 2) = 0 from rfl, hval1]
    norm_num

private lemma applyUnitary_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (U : Matrix.unitaryGroup (Fin m → Bool) ℂ) (f : ι → QubitSpace m) :
    applyUnitary U (∑ x ∈ s, f x) = ∑ x ∈ s, applyUnitary U (f x) :=
  map_sum (applyUnitary U).toLinearMap f s

private lemma neg_one_pow_dotProduct_eq_hammingNorm {m : ℕ} (u v : Fin m → ZMod 2) :
    (-1 : ℂ) ^ (u ⬝ᵥ v).val = (-1 : ℂ) ^ hammingNorm (u * v) := by
  rw [dotProduct_eq_hammingNorm_mul]
  rcases Nat.even_or_odd (hammingNorm (u * v)) with h | h
  · rw [ZMod.natCast_eq_zero_iff_even.mpr h, ZMod.val_zero, pow_zero, h.neg_one_pow]
  · have h1 : ((hammingNorm (u * v) : ℕ) : ZMod 2) = 1 :=
      (zmod2_cases _).resolve_left
        (mt ZMod.natCast_eq_zero_iff_even.mp (Nat.not_even_iff_odd.mpr h))
    rw [h1, show (1 : ZMod 2).val = 1 from rfl, pow_one, h.neg_one_pow]

/-- Inversion of a single-block logical unitary realization. -/
theorem RealizesLogicalUnitary.inv {n k : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    {sX sZ : Fin n → ZMod 2} {y : Fin k → (Fin n → ZMod 2)}
    {U_phys : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    {U_log : Matrix.unitaryGroup (Fin k → Bool) ℂ}
    (h : RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys U_log) :
    RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys⁻¹ U_log⁻¹ := by
  obtain ⟨hlog, γ, hγ⟩ := (realizesLogicalUnitary_iff _ _ _ _ _ _ _).mp h
  have hlog_inv : IsLogicalOperator C₁ C₂ sX sZ U_phys⁻¹ := by
    rw [isLogicalOperator_iff]
    intro ψ hψ
    have hsurj : Submodule.map (applyUnitary U_phys).toLinearMap
        (signedCSSCodeSpace C₁ C₂ sX sZ) = signedCSSCodeSpace C₁ C₂ sX sZ :=
      Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨φ, hφ, rfl⟩; exact (isLogicalOperator_iff _ _ _ _ _).mp hlog φ hφ)
        (LinearEquiv.finrank_map_eq _ _)
    obtain ⟨φ, hφ, hUφ⟩ := Submodule.mem_map.mp (hsurj ▸ hψ)
    have heq : applyUnitary U_phys⁻¹ ψ = φ := by
      rw [← hUφ]
      change applyUnitary U_phys⁻¹ (applyUnitary U_phys φ) = φ
      rw [← applyUnitary_mul_apply, inv_mul_cancel, applyUnitary_one]
      rfl
    exact heq ▸ hφ
  have hγ_one : (γ : ℂ) * ((γ⁻¹ : unitary ℂ) : ℂ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  refine (realizesLogicalUnitary_iff _ _ _ _ _ _ _).mpr ⟨hlog_inv, γ⁻¹, fun ψ ↦ ?_⟩
  have h1 := hγ (((γ⁻¹ : unitary ℂ) : ℂ) • applyUnitary U_log⁻¹ ψ)
  simp only [map_smul] at h1
  rw [← applyUnitary_mul_apply, mul_inv_cancel, applyUnitary_one,
    LinearIsometryEquiv.coe_refl, id_eq, smul_smul, hγ_one, one_smul] at h1
  have h2 := congrArg (applyUnitary U_phys⁻¹) h1
  rw [map_smul, ← applyUnitary_mul_apply, inv_mul_cancel, applyUnitary_one,
    LinearIsometryEquiv.coe_refl, id_eq] at h2
  exact h2.symm

/-- Global $U(1)$ phase absorption on the logical unitary in `RealizesLogicalUnitary`. -/
lemma RealizesLogicalUnitary.smul_log {n k : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    {sX sZ : Fin n → ZMod 2} {y : Fin k → (Fin n → ZMod 2)}
    {U_phys : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    {U_log U_log' : Matrix.unitaryGroup (Fin k → Bool) ℂ} (c : unitary ℂ)
    (hc : (U_log' : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) =
      (c : ℂ) • (U_log : Matrix (Fin k → Bool) (Fin k → Bool) ℂ))
    (h : RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys U_log) :
    RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys U_log' := by
  obtain ⟨hlog, γ, hγ⟩ := (realizesLogicalUnitary_iff _ _ _ _ _ _ _).mp h
  refine (realizesLogicalUnitary_iff _ _ _ _ _ _ _).mpr ⟨hlog, γ * c⁻¹, fun ψ ↦ ?_⟩
  have happ : applyUnitary U_log' ψ = (c : ℂ) • applyUnitary U_log ψ := by
    ext a
    simp only [applyUnitary_apply, PiLp.smul_apply, smul_eq_mul]
    change (U_log'.1 *ᵥ ψ.ofLp) a = (c : ℂ) * (U_log.1 *ᵥ ψ.ofLp) a
    rw [hc, Matrix.smul_mulVec]
    rfl
  simp only [happ, map_smul, hγ ψ, smul_smul]
  congr 1
  rw [← Submonoid.coe_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- Inversion of a two-block logical unitary realization. -/
theorem RealizesLogicalTwoBlockUnitary.inv {n k : ℕ} {C₂ : LinearCode (ZMod 2) (Fin n)}
    {sX sZ : Fin n → ZMod 2} {y : Fin k → (Fin n → ZMod 2)}
    {U_phys : Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ}
    {U_log : Matrix.unitaryGroup (Fin (2 * k) → Bool) ℂ}
    (h : RealizesLogicalTwoBlockUnitary C₂ sX sZ y U_phys U_log) :
    RealizesLogicalTwoBlockUnitary C₂ sX sZ y U_phys⁻¹ U_log⁻¹ := by
  obtain ⟨γ, hγ⟩ := (realizesLogicalTwoBlockUnitary_iff _ _ _ _ _ _).mp h
  have hγ_one : (γ : ℂ) * ((γ⁻¹ : unitary ℂ) : ℂ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  refine (realizesLogicalTwoBlockUnitary_iff _ _ _ _ _ _).mpr ⟨γ⁻¹, fun ψ ↦ ?_⟩
  have h1 := hγ (((γ⁻¹ : unitary ℂ) : ℂ) • applyUnitary U_log⁻¹ ψ)
  simp only [map_smul] at h1
  rw [← applyUnitary_mul_apply, mul_inv_cancel, applyUnitary_one,
    LinearIsometryEquiv.coe_refl, id_eq, smul_smul, hγ_one, one_smul] at h1
  have h2 := congrArg (applyUnitary U_phys⁻¹) h1
  rw [map_smul, ← applyUnitary_mul_apply, inv_mul_cancel, applyUnitary_one,
    LinearIsometryEquiv.coe_refl, id_eq] at h2
  exact h2.symm

/-- Global $U(1)$ phase absorption on the logical unitary in `RealizesLogicalTwoBlockUnitary`. -/
lemma RealizesLogicalTwoBlockUnitary.smul_log {n k : ℕ} {C₂ : LinearCode (ZMod 2) (Fin n)}
    {sX sZ : Fin n → ZMod 2} {y : Fin k → (Fin n → ZMod 2)}
    {U_phys : Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ}
    {U_log U_log' : Matrix.unitaryGroup (Fin (2 * k) → Bool) ℂ} (c : unitary ℂ)
    (hc : (U_log' : Matrix (Fin (2 * k) → Bool) (Fin (2 * k) → Bool) ℂ) =
      (c : ℂ) • (U_log : Matrix (Fin (2 * k) → Bool) (Fin (2 * k) → Bool) ℂ))
    (h : RealizesLogicalTwoBlockUnitary C₂ sX sZ y U_phys U_log) :
    RealizesLogicalTwoBlockUnitary C₂ sX sZ y U_phys U_log' := by
  obtain ⟨γ, hγ⟩ := (realizesLogicalTwoBlockUnitary_iff _ _ _ _ _ _).mp h
  refine (realizesLogicalTwoBlockUnitary_iff _ _ _ _ _ _).mpr ⟨γ * c⁻¹, fun ψ ↦ ?_⟩
  have happ : applyUnitary U_log' ψ = (c : ℂ) • applyUnitary U_log ψ := by
    ext a
    simp only [applyUnitary_apply, PiLp.smul_apply, smul_eq_mul]
    change (U_log'.1 *ᵥ ψ.ofLp) a = (c : ℂ) * (U_log.1 *ᵥ ψ.ofLp) a
    rw [hc, Matrix.smul_mulVec]
    rfl
  simp only [happ, map_smul, hγ ψ, smul_smul]
  congr 1
  rw [← Submonoid.coe_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- Any two-block logical unitary realization preserves the two-block code subspace. -/
theorem isLogicalTwoBlockOperator_of_realizesLogicalTwoBlockUnitary {n k : ℕ}
    {C₂ : LinearCode (ZMod 2) (Fin n)} {sX sZ : Fin n → ZMod 2} {y : Fin k → (Fin n → ZMod 2)}
    {U_phys : Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ}
    {U_log : Matrix.unitaryGroup (Fin (2 * k) → Bool) ℂ}
    (h : RealizesLogicalTwoBlockUnitary C₂ sX sZ y U_phys U_log) :
    ∀ φ ∈ LinearMap.range (twoBlockEncodeLinearMap C₂ sX sZ y),
      applyUnitary U_phys φ ∈ LinearMap.range (twoBlockEncodeLinearMap C₂ sX sZ y) := by
  obtain ⟨γ, hγ⟩ := (realizesLogicalTwoBlockUnitary_iff _ _ _ _ _ _).mp h
  rintro _ ⟨ψ, rfl⟩
  rw [hγ ψ, ← map_smul]
  exact ⟨(γ : ℂ) • applyUnitary U_log ψ, rfl⟩

end LogicalClosureHelpers

section TransversalHadamard

private lemma applyUnitary_transversalU_hadamardU_ket {m : ℕ} (w : Fin m → ZMod 2) :
    applyUnitary (transversalU (n := m) hadamardU) (ket (fun i ↦ decide (w i = 1))) =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ m) • ∑ v : Fin m → ZMod 2,
        ((-1 : ℂ) ^ (w ⬝ᵥ v).val) • ket (fun i ↦ decide (v i = 1)) := by
  ext c
  rw [applyUnitary_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  change ((transversalU (n := m) hadamardU).1 *ᵥ (ket (fun i ↦ decide (w i = 1))).ofLp) c = _
  rw [Matrix.mulVec, dotProduct]
  have hL : (∑ b : Fin m → Bool, (transversalU (n := m) hadamardU).1 c b *
      (ket (fun i ↦ decide (w i = 1))).ofLp b) =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ m) *
        ∏ i : Fin m, (if c i && decide (w i = 1) then (-1 : ℂ) else 1) := by
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, coe_transversalU_apply, coe_hadamardU_apply]
    have hfac : ∀ i : Fin m,
        (if c i && decide (w i = 1) then (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) else (Real.sqrt 2 : ℂ)⁻¹) =
          (Real.sqrt 2 : ℂ)⁻¹ * (if c i && decide (w i = 1) then (-1 : ℂ) else 1) := fun i ↦ by
      cases c i <;> cases decide (w i = 1) <;> simp
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let v₀ : Fin m → ZMod 2 := fun i ↦ if c i then 1 else 0
  have hv₀_bool : (fun i ↦ decide (v₀ i = 1)) = c := by
    ext i
    cases hci : c i <;> simp [v₀, hci]
  have hinj : ∀ v : Fin m → ZMod 2, ((fun i ↦ decide (v i = 1)) = c) ↔ v = v₀ := by
    intro v
    constructor
    · intro hv
      ext i
      have hi := congrFun hv i
      rcases zmod2_cases (v i) with h | h <;> simp [v₀, ← hi, h]
    · rintro rfl
      exact hv₀_bool
  have hR : (∑ v : Fin m → ZMod 2,
      (((-1 : ℂ) ^ (w ⬝ᵥ v).val) • ket (fun i ↦ decide (v i = 1))).ofLp c) =
      (-1 : ℂ) ^ (w ⬝ᵥ v₀).val := by
    simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single v₀
      (fun v _ hne ↦ ite_eq_right_iff.mpr fun hc' ↦ absurd ((hinj v).mp hc'.symm) hne)
      (fun hm ↦ absurd (Finset.mem_univ _) hm),
      ite_eq_left_iff.mpr fun hc' ↦ absurd hv₀_bool.symm hc']
  rw [hL, hR]
  congr 1
  rw [neg_one_pow_dotProduct_eq_hammingNorm]
  have hfac : ∀ i : Fin m,
      (if c i && decide (w i = 1) then (-1 : ℂ) else 1) =
        if (w * v₀) i ≠ 0 then (-1 : ℂ) else 1 := fun i ↦ by
    rcases zmod2_cases (w i) with hwi | hwi <;> cases hci : c i <;>
      simp [v₀, hwi, hci]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, hammingNorm]

private lemma sum_neg_one_dotProduct_code {m : ℕ} (C : LinearCode (ZMod 2) (Fin m)) [Fintype C]
    (v : Fin m → ZMod 2) [Decidable (v ∈ C.euclideanDual)] :
    (∑ x : C, ((-1 : ℂ) ^ (x.1 ⬝ᵥ v).val)) =
      if v ∈ C.euclideanDual then (Nat.card C : ℂ) else 0 := by
  by_cases hv : v ∈ C.euclideanDual
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hv hc]
    have h1 : ∀ x : C, ((-1 : ℂ) ^ (x.1 ⬝ᵥ v).val) = 1 := fun x ↦ by
      rw [Submodule.mem_euclideanDual.mp hv x.1 x.2, ZMod.val_zero, pow_zero]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      mul_one]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hv]
    rw [Submodule.mem_euclideanDual] at hv
    push Not at hv
    obtain ⟨x₀, hx₀, hx₀v⟩ := hv
    have hx₀_one : x₀ ⬝ᵥ v = 1 := (zmod2_cases (x₀ ⬝ᵥ v)).resolve_left hx₀v
    have hshift : (∑ x : C, ((-1 : ℂ) ^ (x.1 ⬝ᵥ v).val)) =
        -(∑ x : C, ((-1 : ℂ) ^ (x.1 ⬝ᵥ v).val)) := by
      conv_lhs =>
        rw [(Fintype.sum_equiv (Equiv.addLeft (⟨x₀, hx₀⟩ : C))
          (fun x : C ↦ (-1 : ℂ) ^ ((x₀ + x.1) ⬝ᵥ v).val)
          (fun x : C ↦ (-1 : ℂ) ^ (x.1 ⬝ᵥ v).val)
          fun _ ↦ rfl).symm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [add_dotProduct, neg_one_pow_zmod2_add, hx₀_one, show (1 : ZMod 2).val = 1 from rfl,
        pow_one, neg_one_mul]
    have h2 : (2 : ℂ) * (∑ x : C, ((-1 : ℂ) ^ (x.1 ⬝ᵥ v).val)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma natCard_linearCode_eq_pow {m : ℕ} (C : LinearCode (ZMod 2) (Fin m)) :
    Nat.card C = 2 ^ Module.finrank (ZMod 2) C := by
  classical
  let b := Module.finBasis (ZMod 2) C
  rw [Nat.card_eq_fintype_card, Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- On any self-dual CSS code $\mathrm{CSS}(C_1, C_2)$ ($C_2 = C_1^{\perp}$) with an orthonormal
coset basis $\{y_1, \dots, y_k\}$ ($y_i \cdot y_j = \delta_{ij}$), physical transversal
$H^{\otimes n}$ realizes logical transversal $H^{\otimes k}$. -/
theorem selfDualCSS_transversal_hadamard {n k : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n))
    (hOrth : C₁.euclideanDual ≤ C₁) {y : Fin k → (Fin n → ZMod 2)}
    (hy : IsCosetBasis C₁ C₁.euclideanDual y)
    (horth : ∀ i j : Fin k, y i ⬝ᵥ y j = if i = j then 1 else 0) :
    RealizesLogicalUnitary C₁ C₁.euclideanDual 0 0 y
      (transversalU (n := n) hadamardU) (transversalU (n := k) hadamardU) := by
  classical
  let C₂ := C₁.euclideanDual
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  have hcoset_dot : ∀ a b : Fin k → ZMod 2, cosetRep y a ⬝ᵥ cosetRep y b = a ⬝ᵥ b := by
    intro a b
    rw [cosetRep_def, cosetRep_def, sum_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
    simp_rw [dotProduct_smul, smul_eq_mul, horth i, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i b]
    simp
  let decompEquiv : (Fin k → ZMod 2) × C₂ ≃ C₁ :=
    { toFun := fun p ↦ ⟨cosetRep y p.1 + p.2.1, C₁.add_mem (hy.cosetRep_mem p.1) (hOrth p.2.2)⟩
      invFun := fun w ↦
        ((hy.existsUnique_decomp w.2).choose.1, (hy.existsUnique_decomp w.2).choose.2)
      left_inv := fun p ↦ by
        have hw := (hy.existsUnique_decomp
          (C₁.add_mem (hy.cosetRep_mem p.1) (hOrth p.2.2))).choose_spec.1
        have hp := (hy.cosetRep_add_eq_iff p.2.2
          (hy.existsUnique_decomp (C₁.add_mem (hy.cosetRep_mem p.1) (hOrth p.2.2))).choose.2.2).mp
          hw
        exact Prod.ext hp.1.symm (Subtype.ext hp.2.symm)
      right_inv := fun w ↦ Subtype.ext
        ((hy.existsUnique_decomp w.2).choose_spec.1).symm }
  have hk_dim : k = Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂ :=
    hy.finrank_sub_finrank hOrth
  have hsum_dim : Module.finrank (ZMod 2) C₁ + Module.finrank (ZMod 2) C₂ = n := by
    simpa [C₂, Fintype.card_fin] using Submodule.finrank_add_finrank_euclideanDual C₁
  have hle_dim : Module.finrank (ZMod 2) C₂ ≤ Module.finrank (ZMod 2) C₁ :=
    Submodule.finrank_mono hOrth
  have hn_eq : n = k + 2 * Module.finrank (ZMod 2) C₂ := by omega
  have hcard_C₂ : Nat.card C₂ = 2 ^ Module.finrank (ZMod 2) C₂ := natCard_linearCode_eq_pow C₂
  have hscale : (Real.sqrt (Nat.card C₂) : ℂ)⁻¹ *
      ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (Nat.card C₂ : ℂ)) =
      (Real.sqrt 2 : ℂ)⁻¹ ^ k * (Real.sqrt (Nat.card C₂) : ℂ)⁻¹ := by
    have hpow_n : (Real.sqrt 2 : ℂ)⁻¹ ^ n =
        (Real.sqrt 2 : ℂ)⁻¹ ^ k * ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) ^ Module.finrank (ZMod 2) C₂ := by
      conv_lhs => rw [hn_eq]
      rw [pow_add, pow_mul]
    rw [hpow_n, hcard_C₂]
    push_cast
    have hinv2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * (2 : ℂ) = 1 := by
      rw [inv_pow, sqrt2_sq]
      norm_num
    calc (Real.sqrt (2 ^ Module.finrank (ZMod 2) C₂) : ℂ)⁻¹ *
          ((Real.sqrt 2 : ℂ)⁻¹ ^ k * ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) ^ Module.finrank (ZMod 2) C₂ *
            (2 : ℂ) ^ Module.finrank (ZMod 2) C₂)
        = (Real.sqrt 2 : ℂ)⁻¹ ^ k *
            (Real.sqrt (2 ^ Module.finrank (ZMod 2) C₂) : ℂ)⁻¹ *
            (((Real.sqrt 2 : ℂ)⁻¹ ^ 2) ^ Module.finrank (ZMod 2) C₂ *
              (2 : ℂ) ^ Module.finrank (ZMod 2) C₂) := by ring
      _ = (Real.sqrt 2 : ℂ)⁻¹ ^ k *
            (Real.sqrt (2 ^ Module.finrank (ZMod 2) C₂) : ℂ)⁻¹ *
            ((Real.sqrt 2 : ℂ)⁻¹ ^ 2 * 2) ^ Module.finrank (ZMod 2) C₂ := by
          rw [← mul_pow]
      _ = (Real.sqrt 2 : ℂ)⁻¹ ^ k *
            (Real.sqrt (2 ^ Module.finrank (ZMod 2) C₂) : ℂ)⁻¹ := by
          rw [hinv2, one_pow, mul_one]
  refine realizesLogicalUnitary_of_basis hOrth 0 0 hy 1 fun a ↦ ?_
  simp only [Submonoid.coe_one, one_smul]
  change applyUnitary (transversalU (n := n) hadamardU) (encodedKet C₂ 0 0 y a) =
    encodeLinearMap C₂ 0 0 y (applyUnitary (transversalU (n := k) hadamardU)
      (ket (fun i ↦ decide (a i = 1))))
  have hRHS : encodeLinearMap C₂ 0 0 y
      (((Real.sqrt 2 : ℂ)⁻¹ ^ k) • ∑ b : Fin k → ZMod 2,
        ((-1 : ℂ) ^ (a ⬝ᵥ b).val) • ket (fun i ↦ decide (b i = 1))) =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ k * (Real.sqrt (Nat.card C₂) : ℂ)⁻¹) •
        ∑ b : Fin k → ZMod 2, ∑ x' : C₂,
          ((-1 : ℂ) ^ (a ⬝ᵥ b).val) • ket (fun i ↦ decide ((cosetRep y b + x'.1) i = 1)) := by
    rw [map_smul, map_sum, Finset.smul_sum]
    simp_rw [map_smul, encodeLinearMap_ket, encodedKet_eq_sum C₂ 0 0 y, zero_mul, hammingNorm_zero,
      pow_zero, one_smul, add_zero, smul_comm ((-1 : ℂ) ^ _), Finset.smul_sum, smul_smul,
      ← mul_assoc]
  rw [applyUnitary_transversalU_hadamardU_ket a, hRHS, encodedKet_eq_sum C₂ 0 0 y a]
  simp only [zero_mul, hammingNorm_zero, pow_zero, one_smul, add_zero, map_smul]
  rw [applyUnitary_sum]
  simp_rw [applyUnitary_transversalU_hadamardU_ket, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ v : Fin n → ZMod 2,
      (∑ x : C₂, ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (-1 : ℂ) ^ ((cosetRep y a + x.1) ⬝ᵥ v).val) •
        ket (fun i ↦ decide (v i = 1))) =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (if v ∈ C₁ then (Nat.card C₂ : ℂ) else 0) *
        (-1 : ℂ) ^ (cosetRep y a ⬝ᵥ v).val) • ket (fun i ↦ decide (v i = 1)) := by
    intro v
    rw [← Finset.sum_smul]
    congr 1
    have hterm : ∀ x : C₂,
        (Real.sqrt 2 : ℂ)⁻¹ ^ n * (-1 : ℂ) ^ ((cosetRep y a + x.1) ⬝ᵥ v).val =
          ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (-1 : ℂ) ^ (cosetRep y a ⬝ᵥ v).val) *
            (-1 : ℂ) ^ (x.1 ⬝ᵥ v).val := fun x ↦ by
      rw [add_dotProduct, neg_one_pow_zmod2_add, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, sum_neg_one_dotProduct_code C₂ v]
    have hdual : v ∈ C₂.euclideanDual ↔ v ∈ C₁ := by
      rw [Submodule.euclideanDual_euclideanDual]
    rw [hdual]
    ring
  have hLHS : (∑ v : Fin n → ZMod 2, ∑ x : C₂,
      ((Real.sqrt (Nat.card C₂) : ℂ)⁻¹ *
        ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (-1 : ℂ) ^ ((cosetRep y a + x.1) ⬝ᵥ v).val)) •
        ket (fun i ↦ decide (v i = 1))) =
      ((Real.sqrt (Nat.card C₂) : ℂ)⁻¹) •
        ∑ v : Fin n → ZMod 2,
          ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (if v ∈ C₁ then (Nat.card C₂ : ℂ) else 0) *
            (-1 : ℂ) ^ (cosetRep y a ⬝ᵥ v).val) • ket (fun i ↦ decide (v i = 1)) := by
    simp_rw [← smul_smul, ← Finset.smul_sum]
    congr 1
    simp_rw [Finset.smul_sum, smul_smul, ← mul_assoc]
    exact Finset.sum_congr rfl fun v _ ↦ hinner v
  rw [hLHS]
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ C₁)
    (fun v : Fin n → ZMod 2 ↦
      ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (if v ∈ C₁ then (Nat.card C₂ : ℂ) else 0) *
        (-1 : ℂ) ^ (cosetRep y a ⬝ᵥ v).val) • ket (fun i ↦ decide (v i = 1)))]
  have hzero_out : (∑ v : {v : Fin n → ZMod 2 // v ∉ C₁},
      ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (if v.1 ∈ C₁ then (Nat.card C₂ : ℂ) else 0) *
        (-1 : ℂ) ^ (cosetRep y a ⬝ᵥ v.1).val) • ket (fun i ↦ decide (v.1 i = 1))) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp [v.2]
  rw [hzero_out, add_zero]
  have hin_eq : (∑ v : {v : Fin n → ZMod 2 // v ∈ C₁},
      ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (if v.1 ∈ C₁ then (Nat.card C₂ : ℂ) else 0) *
        (-1 : ℂ) ^ (cosetRep y a ⬝ᵥ v.1).val) • ket (fun i ↦ decide (v.1 i = 1))) =
      ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (Nat.card C₂ : ℂ)) •
        ∑ b : Fin k → ZMod 2, ∑ x' : C₂,
          ((-1 : ℂ) ^ (a ⬝ᵥ b).val) • ket (fun i ↦ decide ((cosetRep y b + x'.1) i = 1)) := by
    rw [← Fintype.sum_equiv decompEquiv
      (fun p : (Fin k → ZMod 2) × C₂ ↦
        ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (if (decompEquiv p).1 ∈ C₁ then (Nat.card C₂ : ℂ) else 0) *
          (-1 : ℂ) ^ (cosetRep y a ⬝ᵥ (decompEquiv p).1).val) •
          ket (fun i ↦ decide ((decompEquiv p).1 i = 1)))
      (fun v : {v : Fin n → ZMod 2 // v ∈ C₁} ↦
        ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (if v.1 ∈ C₁ then (Nat.card C₂ : ℂ) else 0) *
          (-1 : ℂ) ^ (cosetRep y a ⬝ᵥ v.1).val) • ket (fun i ↦ decide (v.1 i = 1)))
      fun _ ↦ rfl]
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    have hmem1 : (decompEquiv (b, x')).1 ∈ C₁ := (decompEquiv (b, x')).2
    have hdot : cosetRep y a ⬝ᵥ (decompEquiv (b, x')).1 = a ⬝ᵥ b := by
      change cosetRep y a ⬝ᵥ (cosetRep y b + x'.1) = a ⬝ᵥ b
      rw [dotProduct_add, hcoset_dot, Submodule.mem_euclideanDual.mp x'.2 _ (hy.cosetRep_mem a),
        add_zero]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmem1 hc, hdot, smul_smul]
    rfl
  rw [hin_eq, smul_smul, hscale]
  simp_rw [Finset.smul_sum, smul_smul]

/-- Orthonormality of the Step 1 coset basis $\{y_1, \dots, y_t\}$ when $C$ is $2^m$-divisible
($m \ge 2$): $y_i \cdot y_j = \delta_{ij}$ (`main.tex:707`). -/
theorem step1CosetBasis_dotProduct {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) (i j : Fin t) :
    step1CosetBasis htk hkn A i ⬝ᵥ step1CosetBasis htk hkn A j = if i = j then 1 else 0 := by
  have hdot_eq : step1CosetBasis htk hkn A i ⬝ᵥ step1CosetBasis htk hkn A j =
      A.row ⟨i.1, by omega⟩ ⬝ᵥ A.row ⟨j.1, by omega⟩ := by
    let e := finCongr (by omega : (k - t) + (n - k) = n - t)
    rw [dotProduct, (Fintype.sum_equiv e
      (fun r ↦ step1CosetBasis htk hkn A i (e r) * step1CosetBasis htk hkn A j (e r))
      (fun x ↦ step1CosetBasis htk hkn A i x * step1CosetBasis htk hkn A j x)
      fun _ ↦ rfl).symm, Fin.sum_univ_add]
    have hzero : (∑ q : Fin (k - t),
        step1CosetBasis htk hkn A i (e (Fin.castAdd (n - k) q)) *
          step1CosetBasis htk hkn A j (e (Fin.castAdd (n - k) q))) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        rw [step1CosetBasis_apply_lt htk hkn A i (by simp [e]), zero_mul]
    rw [hzero, zero_add, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hle : k - t ≤ (e (Fin.natAdd (k - t) q)).1 := by simp [e]
    rw [step1CosetBasis_apply_le htk hkn A i hle, step1CosetBasis_apply_le htk hkn A j hle]
    have hidx : (⟨(e (Fin.natAdd (k - t) q)).1 - (k - t), by omega⟩ : Fin (n - k)) = q :=
      Fin.ext (by simp [e])
    rw [hidx]
    rfl
  rw [hdot_eq, dotProduct_eq_hammingNorm_mul]
  by_cases hij : i = j
  · subst hij
    have hmul : A.row ⟨i.1, by omega⟩ * A.row ⟨i.1, by omega⟩ = A.row ⟨i.1, by omega⟩ := by
      ext r
      rcases zmod2_cases (A ⟨i.1, by omega⟩ r) with h | h <;> simp [h]
    rw [hmul, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
    exact ZMod.natCast_eq_one_iff_odd.mpr
      (proposition_6_part2_odd hkn (by omega) hdiv ⟨i.1, by omega⟩)
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hij]
    have hk2 : 2 ≤ k := by
      by_contra hk
      have : Subsingleton (Fin t) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      exact hij (Subsingleton.elim i j)
    let ι : Fin 2 → Fin k := ![⟨i.1, by omega⟩, ⟨j.1, by omega⟩]
    have hι : Function.Injective ι := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd (Fin.ext (by simpa [ι, Fin.ext_iff] using hab)) hij
      · exact absurd (Fin.ext (by simpa [ι, Fin.ext_iff] using hab.symm)) hij
      · rfl
    have hdvd := proposition_6_part1 hkn hdiv le_rfl (by omega : 2 ≤ min m k) hι
    have hprod : (∏ r : Fin 2, A.row (ι r)) =
        A.row ⟨i.1, by omega⟩ * A.row ⟨j.1, by omega⟩ := by
      rw [Fin.prod_univ_two]
      rfl
    rw [hprod] at hdvd
    have h2 : 2 ∣ hammingNorm (A.row ⟨i.1, by omega⟩ * A.row ⟨j.1, by omega⟩) :=
      dvd_trans (dvd_pow_self 2 (by omega : m - 2 + 1 ≠ 0)) hdvd
    exact ZMod.natCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr h2)

/-- On any self-dual Step 1 CSS code ($C$ self-dual and $2^m$-divisible, $m \ge 2$), physical
transversal $H^{\otimes (n - t)}$ realizes logical transversal $H^{\otimes t}$. -/
theorem step1_selfDualCSS_transversal_hadamard {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (hm : 2 ≤ m) {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (hsd : (systematicCode hkn A).IsSelfDual) :
    RealizesLogicalUnitary (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) 0 0
      (step1CosetBasis htk hkn A)
      (transversalU (n := n - t) hadamardU) (transversalU (n := t) hadamardU) := by
  have hC₂ : step1Code₂ htk hkn A = (step1Code₁ htk hkn A).euclideanDual :=
    lemma_7_selfDual htk hkn hm hdiv hsd
  rw [hC₂]
  refine selfDualCSS_transversal_hadamard (step1Code₁ htk hkn A)
    (hC₂ ▸ step1Code₂_le_step1Code₁ htk hkn A)
    (hC₂ ▸ isCosetBasis_step1 htk hkn hm hdiv)
    (step1CosetBasis_dotProduct htk hkn hm hdiv)

end TransversalHadamard

section TransversalSAndZ

private lemma phaseSU_mul_rzPowTwoU_zero : phaseSU * rzPowTwoU 0 = phaseSU⁻¹ := by
  ext a b
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, coe_phaseSU_apply]
  simp only [Matrix.mul_apply, coe_phaseSU_apply, coe_rzPowTwoU_apply]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ) / 2 ^ 0) = -1 := by
    simpa [mul_comm] using Complex.exp_pi_mul_I
  rw [hpi]
  by_cases hab : a = b
  · subst hab
    cases ha : a 0 <;> simp [ha]
  · simp [hab, Ne.symm hab]

private lemma pauliE_zero_eq_tensorUnitary {m : ℕ} (z : Fin m → ZMod 2) :
    pauliE 0 z = tensorUnitary (fun r : Fin m ↦ if z r = 1 then rzPowTwoU 0 else 1) := by
  ext a b
  rw [pauliE_zero_left, pauliZ_def, coe_pauliNUnitary, pauliNMat_def, pauliPhase_zero, one_mul,
    coe_tensorUnitary_apply]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ) / 2 ^ 0) = -1 := by
    simpa [mul_comm] using Complex.exp_pi_mul_I
  have hfn_ne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) :=
    fun h ↦ Bool.false_ne_true (congrFun h 0)
  rcases zmod2_cases (z r) with hzr | hzr
  · simp only [hzr, zero_ne_one, ↓reduceIte, decide_false, Matrix.UnitaryGroup.one_val,
      Matrix.one_apply]
    cases ha : a r <;> cases hb : b r
    · simp [finTwoEquiv]
    · simp [finTwoEquiv, hfn_ne]
    · simp [finTwoEquiv, hfn_ne.symm]
    · simp [finTwoEquiv]
  · simp only [hzr, ↓reduceIte, decide_true, coe_rzPowTwoU_apply, hpi]
    cases ha : a r <;> cases hb : b r
    · simp [finTwoEquiv]
    · simp [finTwoEquiv, hfn_ne]
    · simp [finTwoEquiv, hfn_ne.symm]
    · simp [finTwoEquiv]

private lemma step1_css_setup {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    step1Code₂ htk hkn A ≤ step1Code₁ htk hkn A ∧
      IsCosetBasis (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) (step1CosetBasis htk hkn A) :=
  ⟨step1Code₂_le_step1Code₁ htk hkn A, isCosetBasis_step1 htk hkn hm hdiv⟩

private lemma step1_realizes_zero_basis {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    {U_phys : Matrix.unitaryGroup (Fin (n - t) → Bool) ℂ}
    {U_log : Matrix.unitaryGroup (Fin t → Bool) ℂ}
    (h : IsCosetBasis (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) (step1CosetBasis htk hkn A) →
      ∀ a : Fin t → ZMod 2,
        applyUnitary U_phys (encodedKet (step1Code₂ htk hkn A) 0 0 (step1CosetBasis htk hkn A) a) =
          encodeLinearMap (step1Code₂ htk hkn A) 0 0 (step1CosetBasis htk hkn A)
            (applyUnitary U_log (ket fun i ↦ decide (a i = 1)))) :
    RealizesLogicalUnitary (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) 0 0
      (step1CosetBasis htk hkn A) U_phys U_log := by
  obtain ⟨hOrth, hbasis⟩ := step1_css_setup htk hkn hm hdiv
  refine realizesLogicalUnitary_of_basis hOrth 0 0 hbasis 1 fun a ↦ ?_
  simpa only [Submonoid.coe_one, one_smul] using h hbasis a

private lemma step1_twoBlock_realizes_zero_basis {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (hm : 2 ≤ m) {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    {U_phys : Matrix.unitaryGroup (Fin (2 * (n - t)) → Bool) ℂ}
    {U_log : Matrix.unitaryGroup (Fin (2 * t) → Bool) ℂ}
    (h : step1Code₂ htk hkn A ≤ step1Code₁ htk hkn A →
      IsCosetBasis (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) (step1CosetBasis htk hkn A) →
      ∀ a b : Fin t → ZMod 2,
        applyUnitary U_phys (tensorProductQubit
          (encodedKet (step1Code₂ htk hkn A) 0 0 (step1CosetBasis htk hkn A) a)
          (encodedKet (step1Code₂ htk hkn A) 0 0 (step1CosetBasis htk hkn A) b)) =
          twoBlockEncodeLinearMap (step1Code₂ htk hkn A) 0 0 (step1CosetBasis htk hkn A)
            (applyUnitary U_log (tensorProductQubit
              (ket fun i ↦ decide (a i = 1)) (ket fun i ↦ decide (b i = 1))))) :
    RealizesLogicalTwoBlockUnitary (step1Code₂ htk hkn A) 0 0 (step1CosetBasis htk hkn A)
      U_phys U_log := by
  obtain ⟨hOrth, hbasis⟩ := step1_css_setup htk hkn hm hdiv
  refine realizesLogicalTwoBlockUnitary_of_basis 0 0 1 fun a b ↦ ?_
  simpa only [Submonoid.coe_one, one_smul] using h hOrth hbasis a b

/-- Logical transversal $Z^{\otimes t}$ on a self-dual Step 1 CSS code via physical
$E(0, z_{\mathrm{all}})$ where $z_{\mathrm{all}} = \sum_{i=1}^t y_i \in C_1 = C_2^{\perp}$
(§3.3). -/
theorem step1_selfDualCSS_logical_transversal_Z {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (hm : 2 ≤ m) {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (hsd : (systematicCode hkn A).IsSelfDual) :
    let zAll : Fin (n - t) → ZMod 2 := ∑ i : Fin t, step1CosetBasis htk hkn A i
    RealizesLogicalUnitary (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) 0 0
      (step1CosetBasis htk hkn A)
      (pauliE 0 zAll) (transversalU (n := t) (rzPowTwoU 0)) := by
  classical
  intro zAll
  obtain ⟨hOrth, hbasis⟩ := step1_css_setup htk hkn hm hdiv
  let C₁ := step1Code₁ htk hkn A
  let C₂ := step1Code₂ htk hkn A
  let y := step1CosetBasis htk hkn A
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  have hz_mem_C₁ : zAll ∈ C₁ := C₁.sum_mem fun i _ ↦ hbasis.mem i
  have hC₂_dual : C₂ = C₁.euclideanDual := lemma_7_selfDual htk hkn hm hdiv hsd
  have hz_dual : zAll ∈ C₂.euclideanDual := by
    rw [hC₂_dual, Submodule.euclideanDual_euclideanDual]
    exact hz_mem_C₁
  have hz_dot_y : ∀ j : Fin t, zAll ⬝ᵥ y j = 1 := fun j ↦ by
    dsimp only [zAll, y]
    rw [sum_dotProduct]
    simp_rw [step1CosetBasis_dotProduct htk hkn hm hdiv _ j]
    rw [Finset.sum_ite_eq' Finset.univ j (fun _ ↦ (1 : ZMod 2))]
    simp
  have hz_dot_coset : ∀ a : Fin t → ZMod 2, zAll ⬝ᵥ cosetRep y a = ∑ i : Fin t, a i := by
    intro a
    rw [cosetRep_def, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, hz_dot_y i, mul_one]
  refine realizesLogicalUnitary_of_basis hOrth 0 0 hbasis 1 fun a ↦ ?_
  simp only [Submonoid.coe_one, one_smul]
  rw [applyUnitary_transversalU_rzPowTwoU_ket 0 a, map_smul, encodeLinearMap_ket,
    encodedKet_eq_sum C₂ 0 0 y a]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ) * (hammingNorm a : ℂ) / 2 ^ 0) =
      (-1 : ℂ) ^ (∑ i : Fin t, a i).val := by
    have hexp : Complex.I * (Real.pi : ℂ) * (hammingNorm a : ℂ) / 2 ^ 0 =
        (hammingNorm a : ℂ) * (Real.pi * Complex.I) := by
      ring
    rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rcases Nat.even_or_odd (hammingNorm a) with h | h
    · have ha0 : (∑ i : Fin t, a i) = 0 := by
        rw [← sum_val_eq_hammingNorm] at h
        have hcast : ((∑ i : Fin t, (a i).val : ℕ) : ZMod 2) = 0 :=
          ZMod.natCast_eq_zero_iff_even.mpr h
        simpa using hcast
      simp [h.neg_one_pow, ha0]
    · have ha1 : (∑ i : Fin t, a i) = 1 := by
        rw [← sum_val_eq_hammingNorm] at h
        have hcast : ((∑ i : Fin t, (a i).val : ℕ) : ZMod 2) = 1 :=
          ZMod.natCast_eq_one_iff_odd.mpr h
        simpa using hcast
      simp [h.neg_one_pow, ha1, show (1 : ZMod 2).val = 1 from rfl]
  rw [hpi]
  simp only [zero_mul, hammingNorm_zero, pow_zero, one_smul, add_zero, map_smul]
  rw [applyUnitary_sum, smul_comm ((-1 : ℂ) ^ (∑ i : Fin t, a i).val)]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [applyUnitary_pauliE_ket]
  have h01 : decide ((0 : ZMod 2) = 1) = false := rfl
  have hdec : (fun i ↦ if decide ((cosetRep y a + x.1) i = 1) = true then (1 : ZMod 2) else 0) =
      cosetRep y a + x.1 := by
    ext i
    rcases zmod2_cases ((cosetRep y a + x.1) i) with h | h <;> simp [h]
  simp only [Pi.zero_apply, ZMod.val_zero, zero_mul, Finset.sum_const_zero, pow_zero, one_mul,
    h01, Bool.false_xor]
  rw [hdec, dotProduct_add, hz_dot_coset a, dotProduct_comm zAll x.1,
    Submodule.mem_euclideanDual.mp hz_dual x.1 x.2, add_zero]

private lemma zmod2_val_add_int_step1 (a b : ZMod 2) :
    ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - 2 * ((a * b).val : ℤ) := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma hammingNorm_add_int_step1 {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    (hammingNorm (u + v) : ℤ) =
      (hammingNorm u : ℤ) + (hammingNorm v : ℤ) - 2 * (hammingNorm (u * v) : ℤ) := by
  rw [← sum_val_eq_hammingNorm (u + v), ← sum_val_eq_hammingNorm u,
    ← sum_val_eq_hammingNorm v, ← sum_val_eq_hammingNorm (u * v)]
  push_cast
  simp only [Pi.add_apply, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ zmod2_val_add_int_step1 (u i) (v i)

/-- On any Step 1 divisible CSS code ($m \ge 2$), physical transversal $S^{\otimes (n - t)}$
realizes logical transversal $(S^{\dagger})^{\otimes t}$. -/
theorem step1_transversal_S_dag {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    RealizesLogicalUnitary (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) 0 0
      (step1CosetBasis htk hkn A)
      (transversalU (n := n - t) phaseSU) (transversalU (n := t) phaseSU)⁻¹ := by
  classical
  rw [← rzPowTwo_one_eq_phaseS]
  refine step1_realizes_zero_basis htk hkn hm hdiv fun hbasis a ↦ ?_
  let C₂ := step1Code₂ htk hkn A
  let y := step1CosetBasis htk hkn A
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  rw [applyUnitary_transversalU_rzPowTwoU_inv_ket 1 a, map_smul, encodeLinearMap_ket,
    encodedKet_eq_sum C₂ 0 0 y a]
  simp only [zero_mul, hammingNorm_zero, pow_zero, one_smul, add_zero, map_smul]
  rw [applyUnitary_sum,
    smul_comm (Complex.exp (-Complex.I * Real.pi * (hammingNorm a : ℂ) / 2 ^ 1))]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [applyUnitary_transversalU_rzPowTwoU_ket 1 (cosetRep y a + x.1)]
  have h1 : (2 : ℤ) ^ m ∣ (hammingNorm x.1 : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((LinearCode.isDivisible_iff.mp
      (proposition_22_part1 htk hkn hdiv)) x.1 x.2)
  have h2 : (2 : ℤ) ^ m ∣ 2 * (hammingNorm (cosetRep y a * x.1) : ℤ) := by
    have hd := Int.natCast_dvd_natCast.mpr
      (proposition_22_part2 htk hkn hm hdiv x.2 (hbasis.cosetRep_mem a))
    rw [mul_comm x.1 (cosetRep y a)] at hd
    have hmul := mul_dvd_mul_left (2 : ℤ) hd
    push_cast at hmul
    rwa [← pow_succ', show m - 1 + 1 = m by omega] at hmul
  have h3 : (2 : ℤ) ^ m ∣ (hammingNorm (cosetRep y a) : ℤ) + (hammingNorm a : ℤ) := by
    simpa [Nat.cast_add] using Int.natCast_dvd_natCast.mpr
      (proposition_22_part3_dvd htk hkn hdiv a)
  have hsum_dvd : (2 : ℤ) ^ m ∣
      (hammingNorm (cosetRep y a + x.1) : ℤ) + (hammingNorm a : ℤ) := by
    have heq : (hammingNorm (cosetRep y a + x.1) : ℤ) + (hammingNorm a : ℤ) =
        ((hammingNorm (cosetRep y a) : ℤ) + (hammingNorm a : ℤ)) +
          (hammingNorm x.1 : ℤ) - 2 * (hammingNorm (cosetRep y a * x.1) : ℤ) := by
      rw [hammingNorm_add_int_step1]; ring
    rw [heq]
    exact dvd_sub (dvd_add h3 h1) h2
  have h4_dvd : (4 : ℤ) ∣ (hammingNorm (cosetRep y a + x.1) : ℤ) + (hammingNorm a : ℤ) :=
    dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ m from
      ⟨(2 : ℤ) ^ (m - 2), by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add,
        Nat.add_sub_cancel' hm]⟩) hsum_dvd
  obtain ⟨q, hq⟩ := h4_dvd
  have hwtC : (hammingNorm (cosetRep y a + x.1) : ℂ) =
      -(hammingNorm a : ℂ) + 4 * (q : ℂ) := by
    have hwtZ : (hammingNorm (cosetRep y a + x.1) : ℤ) = -(hammingNorm a : ℤ) + 4 * q := by
      linarith
    exact_mod_cast hwtZ
  have hexp : Complex.I * Real.pi * (hammingNorm (cosetRep y a + x.1) : ℂ) / 2 ^ 1 =
      (-Complex.I * Real.pi * (hammingNorm a : ℂ) / 2 ^ 1) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hwtC]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Realization of logical transversal $S^{\otimes t}$ via $S = S^{\dagger} Z$
(`main.tex:358-359`): physical transversal $S^{\otimes (n - t)}$ composed with physical logical-$Z$
$E(0, z_{\mathrm{all}})$ (a transversal single-qubit gate with $S$ or $S Z = S^{\dagger} \in
\mathcal{C}_1$ on each qubit) realizes logical transversal $S^{\otimes t}$. -/
theorem step1_selfDualCSS_transversal_S_via_Z {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (hm : 2 ≤ m) {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (hsd : (systematicCode hkn A).IsSelfDual) :
    let zAll : Fin (n - t) → ZMod 2 := ∑ i : Fin t, step1CosetBasis htk hkn A i
    let uPhys : Fin (n - t) → Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
      fun r ↦ if zAll r = 1 then phaseSU * rzPowTwoU 0 else phaseSU
    (∀ r, uPhys r ∈ oneQubitCliffordGen ∧ uPhys r ∈ cliffordGroup 1) ∧
    tensorUnitary uPhys = transversalU (n := n - t) phaseSU * pauliE 0 zAll ∧
    RealizesLogicalUnitary (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) 0 0
      (step1CosetBasis htk hkn A)
      (tensorUnitary uPhys) (transversalU (n := t) phaseSU) := by
  intro zAll uPhys
  have hZ1_mem : rzPowTwoU 0 ∈ oneQubitCliffordGen := by
    rw [← rzPowTwoU_mul_self 0, rzPowTwo_one_eq_phaseS]
    exact oneQubitCliffordGen.mul_mem phaseSU_mem_oneQubitCliffordGen
      phaseSU_mem_oneQubitCliffordGen
  have hu_mem : ∀ r, uPhys r ∈ oneQubitCliffordGen ∧ uPhys r ∈ cliffordGroup 1 := by
    intro r
    have h1 : uPhys r ∈ oneQubitCliffordGen := by
      dsimp only [uPhys]
      split_ifs
      · exact oneQubitCliffordGen.mul_mem phaseSU_mem_oneQubitCliffordGen hZ1_mem
      · exact phaseSU_mem_oneQubitCliffordGen
    exact ⟨h1, oneQubitCliffordGen_le_cliffordGroup h1⟩
  have hu_eq : tensorUnitary uPhys = transversalU (n := n - t) phaseSU * pauliE 0 zAll := by
    rw [pauliE_zero_eq_tensorUnitary zAll, transversalU_def, tensorUnitary_mul]
    congr 1
    funext r
    dsimp only [uPhys]
    split_ifs <;> simp
  have hSdag := step1_transversal_S_dag htk hkn hm hdiv
  have hZ := step1_selfDualCSS_logical_transversal_Z htk hkn hm hdiv hsd
  have hmul := hSdag.mul hZ
  have hlog_eq : (transversalU (n := t) phaseSU)⁻¹ * transversalU (n := t) (rzPowTwoU 0) =
      transversalU (n := t) phaseSU := by
    have hz2 : rzPowTwoU 0 * rzPowTwoU 0 = 1 := by
      rw [rzPowTwo_zero_eq_pauliZ, ← pauliE_zero_left, pauliE_mul_self]
    rw [transversalU_inv, transversalU_mul, ← phaseSU_mul_rzPowTwoU_zero, mul_assoc, hz2, mul_one]
  rw [← hu_eq, hlog_eq] at hmul
  exact ⟨hu_mem, hu_eq, hmul⟩

/-- Uniform transversal realization of logical transversal $S^{\otimes t}$: physical transversal
$(S^{\dagger})^{\otimes (n - t)}$ realizes logical transversal $S^{\otimes t}$. -/
theorem step1_selfDualCSS_transversal_S_dag_gate {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (hm : 2 ≤ m) {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    RealizesLogicalUnitary (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) 0 0
      (step1CosetBasis htk hkn A)
      (transversalU (n := n - t) phaseSU⁻¹) (transversalU (n := t) phaseSU) := by
  have hinv := (step1_transversal_S_dag htk hkn hm hdiv).inv
  simpa [transversalU_inv] using hinv

end TransversalSAndZ

section AppendixBTransversalCZ

/-- **Appendix B**: across two identical blocks of a Step 1 divisible CSS code ($m \ge 2$),
physical transversal $\mathrm{CZ}^{\otimes 2(n - t)}$ realizes logical transversal
$\mathrm{CZ}^{\otimes 2t}$. -/
theorem step1_transversal_cz {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    RealizesLogicalTwoBlockUnitary (step1Code₂ htk hkn A) 0 0 (step1CosetBasis htk hkn A)
      (blockTransversalTwoQubitGate (n - t) czU) (blockTransversalTwoQubitGate t czU) := by
  classical
  rw [blockTransversalTwoQubitGate_czU, blockTransversalTwoQubitGate_czU]
  refine step1_twoBlock_realizes_zero_basis htk hkn hm hdiv fun hOrth hbasis a b ↦ ?_
  let C₁ := step1Code₁ htk hkn A
  let C₂ := step1Code₂ htk hkn A
  let y := step1CosetBasis htk hkn A
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  have hC₂_orth_C₁ : ∀ x ∈ C₂, ∀ w ∈ C₁, x ⬝ᵥ w = 0 := by
    intro x hx w hw
    have hdvd := proposition_22_part2 htk hkn hm hdiv hx hw
    have h2 : 2 ∣ hammingNorm (x * w) :=
      dvd_trans (dvd_pow_self 2 (by omega : m - 1 ≠ 0)) hdvd
    rw [dotProduct_eq_hammingNorm_mul]
    exact ZMod.natCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr h2)
  have hcoset_dot : ∀ a b : Fin t → ZMod 2, cosetRep y a ⬝ᵥ cosetRep y b = a ⬝ᵥ b := by
    intro a b
    have hdot : ∀ i j : Fin t, y i ⬝ᵥ y j = if i = j then 1 else 0 :=
      step1CosetBasis_dotProduct htk hkn hm hdiv
    rw [cosetRep_def, cosetRep_def, sum_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
    simp_rw [dotProduct_smul, smul_eq_mul, hdot i, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i b]
    simp
  rw [applyUnitary_blockTransversalCZ_tensorProductQubit, map_smul,
    twoBlockEncodeLinearMap_tensorProductQubit, encodeLinearMap_ket, encodeLinearMap_ket]
  have hL : applyUnitary (blockTransversalCZ (n - t))
      (tensorProductQubit (encodedKet C₂ 0 0 y a) (encodedKet C₂ 0 0 y b)) =
      ((Real.sqrt (Nat.card C₂) : ℂ)⁻¹ * (Real.sqrt (Nat.card C₂) : ℂ)⁻¹) •
        ∑ x₁ : C₂, ∑ x₂ : C₂,
          ((-1 : ℂ) ^ hammingNorm ((cosetRep y a + x₁.1) * (cosetRep y b + x₂.1))) •
            tensorProductQubit
              (ket (fun i ↦ decide ((cosetRep y a + x₁.1) i = 1)))
              (ket (fun i ↦ decide ((cosetRep y b + x₂.1) i = 1))) := by
    rw [encodedKet_eq_sum C₂ 0 0 y a, encodedKet_eq_sum C₂ 0 0 y b]
    simp only [zero_mul, hammingNorm_zero, pow_zero, one_smul, add_zero]
    have htp : ∀ (c₁ c₂ : ℂ) (ψ₁ ψ₂ : QubitSpace (n - t)),
        tensorProductQubit (c₁ • ψ₁) (c₂ • ψ₂) = (c₁ * c₂) • tensorProductQubit ψ₁ ψ₂ := by
      intro c₁ c₂ ψ₁ ψ₂
      ext q
      simp only [tensorProductQubit_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have htp_sum : ∀ (f g : C₂ → QubitSpace (n - t)),
        tensorProductQubit (∑ x₁ : C₂, f x₁) (∑ x₂ : C₂, g x₂) =
          ∑ x₁ : C₂, ∑ x₂ : C₂, tensorProductQubit (f x₁) (g x₂) := by
      intro f g
      ext q
      simp only [tensorProductQubit_apply, WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [htp, htp_sum, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [applyUnitary_blockTransversalCZ_tensorProductQubit]
  have hR : ((-1 : ℂ) ^ hammingNorm (a * b)) •
      tensorProductQubit (encodedKet C₂ 0 0 y a) (encodedKet C₂ 0 0 y b) =
      ((Real.sqrt (Nat.card C₂) : ℂ)⁻¹ * (Real.sqrt (Nat.card C₂) : ℂ)⁻¹) •
        ∑ x₁ : C₂, ∑ x₂ : C₂,
          ((-1 : ℂ) ^ hammingNorm (a * b)) •
            tensorProductQubit
              (ket (fun i ↦ decide ((cosetRep y a + x₁.1) i = 1)))
              (ket (fun i ↦ decide ((cosetRep y b + x₂.1) i = 1))) := by
    rw [encodedKet_eq_sum C₂ 0 0 y a, encodedKet_eq_sum C₂ 0 0 y b]
    simp only [zero_mul, hammingNorm_zero, pow_zero, one_smul, add_zero]
    have htp : ∀ (c₁ c₂ : ℂ) (ψ₁ ψ₂ : QubitSpace (n - t)),
        tensorProductQubit (c₁ • ψ₁) (c₂ • ψ₂) = (c₁ * c₂) • tensorProductQubit ψ₁ ψ₂ := by
      intro c₁ c₂ ψ₁ ψ₂
      ext q
      simp only [tensorProductQubit_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have htp_sum : ∀ (f g : C₂ → QubitSpace (n - t)),
        tensorProductQubit (∑ x₁ : C₂, f x₁) (∑ x₂ : C₂, g x₂) =
          ∑ x₁ : C₂, ∑ x₂ : C₂, tensorProductQubit (f x₁) (g x₂) := by
      intro f g
      ext q
      simp only [tensorProductQubit_apply, WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [htp, htp_sum, smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.smul_sum]
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  congr 1
  rw [← neg_one_pow_dotProduct_eq_hammingNorm, ← neg_one_pow_dotProduct_eq_hammingNorm]
  congr 1
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hcoset_dot a b,
    hC₂_orth_C₁ x₂.1 x₂.2 (cosetRep y a) (hbasis.cosetRep_mem a) |> (dotProduct_comm _ _).trans,
    hC₂_orth_C₁ x₁.1 x₁.2 (cosetRep y b) (hbasis.cosetRep_mem b),
    hC₂_orth_C₁ x₁.1 x₁.2 x₂.1 (hOrth x₂.2), add_zero, add_zero, add_zero]

end AppendixBTransversalCZ

section CliffordGroupRealization

/-- Every single-qubit Clifford gate $U \in \mathcal{C}_1$ is realized logically as transversal
$U^{\otimes t}$ within a single block of any self-dual Step 1 CSS code ($C$ self-dual and
$2^m$-divisible, $m \ge 2$) via a uniform transversal single-qubit Clifford gate
$V^{\otimes (n - t)}$ ($V \in \mathcal{C}_1$). -/
theorem step1_selfDualCSS_realizes_oneQubitClifford {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (hm : 2 ≤ m) {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (hsd : (systematicCode hkn A).IsSelfDual)
    {U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ} (hU : U ∈ cliffordGroup 1) :
    ∃ V ∈ cliffordGroup 1,
      RealizesLogicalUnitary (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) 0 0
        (step1CosetBasis htk hkn A)
        (transversalU (n := n - t) V) (transversalU (n := t) U) := by
  let C₁ := step1Code₁ htk hkn A
  let C₂ := step1Code₂ htk hkn A
  let y := step1CosetBasis htk hkn A
  have hgen : ∀ g ∈ oneQubitCliffordGen, ∃ v ∈ oneQubitCliffordGen,
      RealizesLogicalUnitary C₁ C₂ 0 0 y
        (transversalU (n := n - t) v) (transversalU (n := t) g) := by
    intro g hg
    rw [oneQubitCliffordGen_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨hadamardU, hadamardU_mem_oneQubitCliffordGen,
          step1_selfDualCSS_transversal_hadamard htk hkn hm hdiv hsd⟩
      · exact ⟨phaseSU⁻¹, oneQubitCliffordGen.inv_mem phaseSU_mem_oneQubitCliffordGen,
          step1_selfDualCSS_transversal_S_dag_gate htk hkn hm hdiv⟩
    | one =>
      refine ⟨1, oneQubitCliffordGen.one_mem, ?_⟩
      simpa only [transversalU_one] using RealizesLogicalUnitary.one C₁ C₂ 0 0 y
    | mul a b _ _ iha ihb =>
      obtain ⟨va, hva, ha⟩ := iha
      obtain ⟨vb, hvb, hb⟩ := ihb
      refine ⟨va * vb, oneQubitCliffordGen.mul_mem hva hvb, ?_⟩
      rw [← transversalU_mul, ← transversalU_mul]
      exact ha.mul hb
    | inv a _ iha =>
      obtain ⟨va, hva, ha⟩ := iha
      refine ⟨va⁻¹, oneQubitCliffordGen.inv_mem hva, ?_⟩
      rw [← transversalU_inv, ← transversalU_inv]
      exact ha.inv
  obtain ⟨g, hg, γ, hU_eq⟩ := exists_oneQubitCliffordGen_smul hU
  obtain ⟨v, hv, hv_real⟩ := hgen g hg
  refine ⟨v, oneQubitCliffordGen_le_cliffordGroup hv, ?_⟩
  have hmat : (transversalU (n := t) U : Matrix (Fin t → Bool) (Fin t → Bool) ℂ) =
      ((γ ^ t : unitary ℂ) : ℂ) •
        (transversalU (n := t) g : Matrix (Fin t → Bool) (Fin t → Bool) ℂ) := by
    ext a b
    rw [coe_transversalU_apply, Matrix.smul_apply, smul_eq_mul, coe_transversalU_apply]
    simp_rw [hU_eq, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin, SubmonoidClass.coe_pow]
  exact hv_real.smul_log (γ ^ t) hmat

/-- Every two-qubit Clifford gate $U \in \mathcal{C}_2$ is realized logically across two identical
blocks of any self-dual Step 1 CSS code ($C$ self-dual and $2^m$-divisible, $m \ge 2$) via a
uniform two-block transversal two-qubit Clifford gate `blockTransversalTwoQubitGate (n - t) V`
($V \in \mathcal{C}_2$). -/
theorem step1_selfDualCSS_realizes_twoQubitClifford {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (hm : 2 ≤ m) {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (hsd : (systematicCode hkn A).IsSelfDual)
    {U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ} (hU : U ∈ cliffordGroup 2) :
    ∃ V ∈ cliffordGroup 2,
      RealizesLogicalTwoBlockUnitary (step1Code₂ htk hkn A) 0 0 (step1CosetBasis htk hkn A)
        (blockTransversalTwoQubitGate (n - t) V) (blockTransversalTwoQubitGate t U) := by
  let C₁ := step1Code₁ htk hkn A
  let C₂ := step1Code₂ htk hkn A
  let y := step1CosetBasis htk hkn A
  have hH := step1_selfDualCSS_transversal_hadamard htk hkn hm hdiv hsd
  have hS := step1_selfDualCSS_transversal_S_dag_gate htk hkn hm hdiv
  have hCZ := step1_transversal_cz htk hkn hm hdiv
  have hgen : ∀ g ∈ twoQubitCliffordGen, ∃ v ∈ twoQubitCliffordGen,
      RealizesLogicalTwoBlockUnitary C₂ 0 0 y
        (blockTransversalTwoQubitGate (n - t) v) (blockTransversalTwoQubitGate t g) := by
    intro g hg
    rw [twoQubitCliffordGen_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · refine ⟨tensorTwoU hadamardU 1, hadamardU_left_mem_twoQubitCliffordGen, ?_⟩
        simpa [blockTransversalTwoQubitGate_tensorTwoU, transversalU_one] using hH.left
      · refine ⟨tensorTwoU 1 hadamardU, hadamardU_right_mem_twoQubitCliffordGen, ?_⟩
        simpa [blockTransversalTwoQubitGate_tensorTwoU, transversalU_one] using hH.right
      · refine ⟨tensorTwoU phaseSU⁻¹ 1,
          tensorTwoU_left_mem_twoQubitCliffordGen
            (oneQubitCliffordGen.inv_mem phaseSU_mem_oneQubitCliffordGen), ?_⟩
        simpa [blockTransversalTwoQubitGate_tensorTwoU, transversalU_one] using hS.left
      · refine ⟨tensorTwoU 1 phaseSU⁻¹,
          tensorTwoU_right_mem_twoQubitCliffordGen
            (oneQubitCliffordGen.inv_mem phaseSU_mem_oneQubitCliffordGen), ?_⟩
        simpa [blockTransversalTwoQubitGate_tensorTwoU, transversalU_one] using hS.right
      · exact ⟨czU, czU_mem_twoQubitCliffordGen, hCZ⟩
    | one =>
      refine ⟨1, twoQubitCliffordGen.one_mem, ?_⟩
      simpa only [map_one] using RealizesLogicalTwoBlockUnitary.one C₂ 0 0 y
    | mul a b _ _ iha ihb =>
      obtain ⟨va, hva, ha⟩ := iha
      obtain ⟨vb, hvb, hb⟩ := ihb
      refine ⟨va * vb, twoQubitCliffordGen.mul_mem hva hvb, ?_⟩
      rw [map_mul, map_mul]
      exact ha.mul hb
    | inv a _ iha =>
      obtain ⟨va, hva, ha⟩ := iha
      refine ⟨va⁻¹, twoQubitCliffordGen.inv_mem hva, ?_⟩
      rw [map_inv, map_inv]
      exact ha.inv
  obtain ⟨g, hg, γ, hU_eq⟩ := exists_twoQubitCliffordGen_smul hU
  obtain ⟨v, hv, hv_real⟩ := hgen g hg
  refine ⟨v, twoQubitCliffordGen_le_cliffordGroup hv, ?_⟩
  have hmat : (blockTransversalTwoQubitGate t U :
      Matrix (Fin (2 * t) → Bool) (Fin (2 * t) → Bool) ℂ) =
      ((γ ^ t : unitary ℂ) : ℂ) •
        (blockTransversalTwoQubitGate t g :
          Matrix (Fin (2 * t) → Bool) (Fin (2 * t) → Bool) ℂ) := by
    simpa [SubmonoidClass.coe_pow] using blockTransversalTwoQubitGate_smul t hU_eq
  exact hv_real.smul_log (γ ^ t) hmat

end CliffordGroupRealization

end Papers.arxiv_2601_08568
