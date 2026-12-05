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
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# CSS-T Characterization, Basis Criterion, Dual Inclusion, and Counterexample (`arXiv:2601.08568v2`)

This module formalizes the CSS-T code characterization theory of Section 4, Appendix C, and
Example 16 of Reddy–Kashyap (`arXiv:2601.08568v2`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers using standard Lean axioms:

1. **CSS-T definition (`IsCSST`)**: transversal $T^{\otimes n}$ preserves the signed CSS code
   subspace `signedCSSCodeSpace C₁ C₂ sX sZ`.
2. **Theorem 12 (`theorem_3_cssT_iff`, Hu et al.) & Remark 13 ($s_X$-independence)**:
   equivalence with $w_H(x) - 2 w_H(x * (y + s_Z)) \equiv 0 \pmod{8}$ for all
   $x \in C_2, y \in C_1$ (Eq. (8)), and `isCSST_sX_independent`.
3. **Appendix C Corollary 23 (`corollary_4_cssT_cosetRep_iff`, `corollary_4_cssT_cosetSet_iff`)**:
   reduction to coset representatives of $C_1 / C_2$.
4. **Lemma 14 (`lemma_21_basis_iff`, `lemma_21_span_iff`)**: finite basis-level conditions modulo
   $8, 4, 2$ (Eqs. (9)–(14)).
5. **Corollary 15 (`corollary_22_schurCode_le_euclideanDual`, Moreno et al.)**: every CSS-T pair
   satisfies $C_2 * C_1 \le C_1^{\perp}$.
6. **Example 16 (`ex_counterexample_not_cssT`)**: explicit $[36, 6] / [36, 5]$ CSS pair (`ceC₁`,
   `ceC₂`, `ceC₁_def`, `ceC₂_def`, generators `ceY₁`, `ceX₁`–`ceX₅` with `ceY₁_def`,
   `ceX₁_def`, `ceX₂_def`, `ceX₃_def`, `ceX₄_def`, `ceX₅_def`) satisfying `ceC₂_le_ceC₁`,
   `schurCode_ceC₂_ceC₁_le_euclideanDual`, `ce_x5_mul_y1_eq`, and `hammingNorm_ce_prod_eq_five`,
   yet admitting no $Z$-signature making it CSS-T, resolving the open question of Jain–Albert in
   the negative.
-/

public section

namespace Papers.arxiv_2601_08568

open scoped Matrix MatrixGroups InnerProductSpace
open QuantumInformation TauCeti

variable {n k k₂ : ℕ}

section Helpers

private lemma decide_eq_one_add (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma decide_vec_inj :
    Function.Injective (fun (v : Fin n → ZMod 2) i ↦ decide (v i = 1)) := by
  intro u v h; funext i
  have hi := congrFun h i
  have hinj : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  exact hinj (u i) (v i) hi

private lemma mul_self_zmod2_vec {ι : Type*} (x : ι → ZMod 2) : x * x = x :=
  funext fun i ↦ (by decide : ∀ a : ZMod 2, a * a = a) (x i)

private lemma zmod4_sub_two_of_zmod8 {a b : ℕ}
    (h : 2 * ((a : ZMod 8) - 2 * (b : ZMod 8)) = 0) :
    (a : ZMod 4) - 2 * (b : ZMod 4) = 0 := by
  have hz : (((2 : ℤ) * ((a : ℤ) - 2 * (b : ℤ)) : ℤ) : ZMod 8) = 0 := by
    push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hd : ((4 : ℕ) : ℤ) ∣ (a : ℤ) - 2 * (b : ℤ) := by omega
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
  push_cast at h4; exact h4

private lemma two_mul_zmod8_sub_of_zmod4 {a b : ℕ}
    (h : (a : ZMod 4) - 2 * (b : ZMod 4) = 0) :
    2 * (a : ZMod 8) - 4 * (b : ZMod 8) = 0 := by
  have hz : (((a : ℤ) - 2 * (b : ℤ) : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hd : ((8 : ℕ) : ℤ) ∣ 2 * (a : ℤ) - 4 * (b : ℤ) := by omega
  have h8 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
  push_cast at h8; exact h8

private lemma zmod2_of_four_mul_zmod8 {a : ℕ} (h : 4 * (a : ZMod 8) = 0) : (a : ZMod 2) = 0 := by
  have hz : ((4 * (a : ℤ) : ℤ) : ZMod 8) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hd : ((2 : ℕ) : ℤ) ∣ (a : ℤ) := by omega
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
  push_cast at h2; exact h2

private lemma four_mul_zmod8_of_zmod2 {a : ℕ} (h : (a : ZMod 2) = 0) : 4 * (a : ZMod 8) = 0 := by
  have hz : ((a : ℤ) : ZMod 2) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hd : ((8 : ℕ) : ℤ) ∣ 4 * (a : ℤ) := by omega
  have h8 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hd
  push_cast at h8; exact h8

private lemma two_mul_zmod4_of_zmod2 {a : ℕ} (h : (a : ZMod 2) = 0) : 2 * (a : ZMod 4) = 0 := by
  have hz : ((a : ℤ) : ZMod 2) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hd : ((4 : ℕ) : ℤ) ∣ 2 * (a : ℤ) := by omega
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
  push_cast at h4; exact h4

private lemma zmod8_hammingNorm_add {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    (hammingNorm (u + v) : ZMod 8) =
      (hammingNorm u : ZMod 8) + (hammingNorm v : ZMod 8) -
        2 * (hammingNorm (u * v) : ZMod 8) := by
  have hz : (hammingNorm (u + v) : ℤ) =
      (hammingNorm u : ℤ) + (hammingNorm v : ℤ) - 2 * (hammingNorm (u * v) : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (hammingNorm_add_add_two_mul_hammingNorm_mul u v)
    push_cast at h; omega
  have h8 := congrArg (Int.cast (R := ZMod 8)) hz
  simpa using h8

private lemma zmod4_hammingNorm_add {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    (hammingNorm (u + v) : ZMod 4) =
      (hammingNorm u : ZMod 4) + (hammingNorm v : ZMod 4) -
        2 * (hammingNorm (u * v) : ZMod 4) := by
  have hz : (hammingNorm (u + v) : ℤ) =
      (hammingNorm u : ℤ) + (hammingNorm v : ℤ) - 2 * (hammingNorm (u * v) : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (hammingNorm_add_add_two_mul_hammingNorm_mul u v)
    push_cast at h; omega
  have h4 := congrArg (Int.cast (R := ZMod 4)) hz
  simpa using h4

private lemma zmod8_hammingNorm_add3 {ι : Type*} [Fintype ι] (a b c : ι → ZMod 2) :
    (hammingNorm (a + b + c) : ZMod 8) =
      (hammingNorm a : ZMod 8) + (hammingNorm b : ZMod 8) + (hammingNorm c : ZMod 8) -
        2 * (hammingNorm (a * b) : ZMod 8) - 2 * (hammingNorm (a * c) : ZMod 8) -
        2 * (hammingNorm (b * c) : ZMod 8) + 4 * (hammingNorm (a * b * c) : ZMod 8) := by
  rw [zmod8_hammingNorm_add (a + b) c, zmod8_hammingNorm_add a b, add_mul,
    zmod8_hammingNorm_add (a * c) (b * c),
    show (a * c) * (b * c) = a * b * c by
      calc (a * c) * (b * c) = a * b * (c * c) := by ring
        _ = a * b * c := by rw [mul_self_zmod2_vec]]
  ring

end Helpers

section CSSTDefinition

/-- A signed CSS code $\mathrm{CSS}(C_1, C_2, s_X, s_Z)$ is a CSS-T code if the physical
transversal $T$-gate $T^{\otimes n}$ is a logical operator preserving the code subspace. -/
def IsCSST (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) : Prop :=
  IsLogicalOperator C₁ C₂ sX sZ (transversalU (n := n) tGateU)

/-- Definitional equality for `IsCSST`. -/
lemma isCSST_def (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    IsCSST C₁ C₂ sX sZ = IsLogicalOperator C₁ C₂ sX sZ (transversalU (n := n) tGateU) := by
  rfl

/-- Equivalence characterization for `IsCSST`. -/
lemma isCSST_iff (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    IsCSST C₁ C₂ sX sZ ↔ IsLogicalOperator C₁ C₂ sX sZ (transversalU (n := n) tGateU) := by
  exact Iff.rfl

/-- Action of transversal $T^{\otimes n}$ on a computational basis ket $|v\rangle$. -/
lemma applyUnitary_transversalU_tGateU_ket (v : Fin n → ZMod 2) :
    applyUnitary (transversalU (n := n) tGateU) (ket (fun i ↦ decide (v i = 1))) =
      Complex.exp (Complex.I * Real.pi * (hammingNorm v : ℂ) / 4) •
        ket (fun i ↦ decide (v i = 1)) := by
  rw [tGateU_def, applyUnitary_transversalU_rzPowTwoU_ket]
  norm_num

/-- Characterization of $e^{i \pi k / 4} = 1$ for $k \in \mathbb{Z}$ as $k \equiv 0 \pmod{8}$. -/
lemma cexp_I_pi_div_four_mul_eq_one_iff (k : ℤ) :
    Complex.exp (Complex.I * Real.pi * (k : ℂ) / 4) = 1 ↔ (k : ZMod 8) = 0 := by
  rw [Complex.exp_eq_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨m, hm⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : Complex.I * Real.pi * (k : ℂ) = Complex.I * Real.pi * (8 * (m : ℂ)) := by
      calc Complex.I * Real.pi * (k : ℂ)
          = (Complex.I * Real.pi * (k : ℂ) / 4) * 4 := by ring
        _ = ((m : ℂ) * (2 * Real.pi * Complex.I)) * 4 := by rw [hm]
        _ = Complex.I * Real.pi * (8 * (m : ℂ)) := by ring
    have hk : (k : ℂ) = ((8 * m : ℤ) : ℂ) := by
      push_cast; exact mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hpi) hmul
    exact ⟨m, Int.cast_injective hk⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast; ring

end CSSTDefinition

section Theorem3AndCorollary4

private lemma cexp_hammingNorm_add_eq_of_zmod8 {u v : Fin n → ZMod 2}
    (h : (hammingNorm u : ZMod 8) - 2 * (hammingNorm (u * v) : ZMod 8) = 0) :
    Complex.exp (Complex.I * Real.pi * (hammingNorm (u + v) : ℂ) / 4) =
      Complex.exp (Complex.I * Real.pi * (hammingNorm v : ℂ) / 4) := by
  have hd : (((hammingNorm u : ℤ) - 2 * (hammingNorm (u * v) : ℤ) : ℤ) : ZMod 8) = 0 := by
    push_cast; exact h
  have hexp1 := (cexp_I_pi_div_four_mul_eq_one_iff
    ((hammingNorm u : ℤ) - 2 * (hammingNorm (u * v) : ℤ))).mpr hd
  have hwt : (hammingNorm (u + v) : ℂ) =
      (hammingNorm v : ℂ) +
        (((hammingNorm u : ℤ) - 2 * (hammingNorm (u * v) : ℤ) : ℤ) : ℂ) := by
    have hz := congrArg (Nat.cast (R := ℤ)) (hammingNorm_add_add_two_mul_hammingNorm_mul u v)
    have hc : (hammingNorm (u + v) : ℤ) =
        (hammingNorm v : ℤ) + ((hammingNorm u : ℤ) - 2 * (hammingNorm (u * v) : ℤ)) := by
      push_cast at hz; linarith
    exact_mod_cast hc
  rw [hwt, mul_add, add_div, Complex.exp_add, hexp1, mul_one]

/-- Action of transversal $T^{\otimes n}$ on $|a\rangle_L$ when the Theorem 3 congruence holds. -/
theorem applyUnitary_transversalU_tGateU_encodedKet {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    {y : Fin k → (Fin n → ZMod 2)} (hy : ∀ i, y i ∈ C₁) (sX sZ : Fin n → ZMod 2)
    (hcond : ∀ x ∈ C₂, ∀ w ∈ C₁,
      (hammingNorm x : ZMod 8) - 2 * (hammingNorm (x * (w + sZ)) : ZMod 8) = 0)
    (a : Fin k → ZMod 2) :
    applyUnitary (transversalU (n := n) tGateU) (encodedKet C₂ sX sZ y a) =
      Complex.exp (Complex.I * Real.pi * (hammingNorm (cosetRep y a + sZ) : ℂ) / 4) •
        encodedKet C₂ sX sZ y a := by
  classical
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  have hy_mem : cosetRep y a ∈ C₁ := by
    rw [cosetRep_def]; exact C₁.sum_mem fun i _ ↦ C₁.smul_mem (a i) (hy i)
  rw [encodedKet_eq_sum, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, show cosetRep y a + x.1 + sZ = x.1 + (cosetRep y a + sZ) by abel,
    applyUnitary_transversalU_tGateU_ket,
    cexp_hammingNorm_add_eq_of_zmod8 (hcond x.1 x.2 _ hy_mem), smul_smul, mul_comm, ← smul_smul]

/-- **Theorem 12** (Hu et al., §4, Eq. (8)): a CSS code $\mathrm{CSS}(C_1, C_2, s_X, s_Z)$
is a CSS-T code if and only if $w_H(x) - 2 w_H(x * (y + s_Z)) \equiv 0 \pmod{8}$ for all
$x \in C_2$ and $y \in C_1$. -/
theorem theorem_3_cssT_iff {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    (sX sZ : Fin n → ZMod 2) :
    IsCSST C₁ C₂ sX sZ ↔
      ∀ x ∈ C₂, ∀ y ∈ C₁,
        (hammingNorm x : ZMod 8) - 2 * (hammingNorm (x * (y + sZ)) : ZMod 8) = 0 := by
  constructor
  · intro hT x hx y hy
    classical
    let _ : Fintype C₂ := Fintype.ofFinite C₂
    let ketSZ : QubitSpace n := ket (fun i ↦ decide (sZ i = 1))
    let UT := transversalU (n := n) tGateU
    let Uy := pauliE y 0
    have hlogT : IsLogicalOperator C₁ C₂ sX sZ UT := (isCSST_iff C₁ C₂ sX sZ).mp hT
    have hlogy : IsLogicalOperator C₁ C₂ sX sZ Uy := isLogicalOperator_pauliE_of_mem C₂ sX sZ hy
    have hcommT := congrArg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ f (applyUnitary Uy ketSZ))
      (signedCSSMap_commute_of_isLogicalOperator hOrth hlogT)
    have hcommy := congrArg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ f ketSZ)
      (signedCSSMap_commute_of_isLogicalOperator hOrth hlogy)
    change applyUnitary UT (signedCSSMap C₁ C₂ sX sZ (applyUnitary Uy ketSZ)) =
      signedCSSMap C₁ C₂ sX sZ (applyUnitary UT (applyUnitary Uy ketSZ)) at hcommT
    change applyUnitary Uy (signedCSSMap C₁ C₂ sX sZ ketSZ) =
      signedCSSMap C₁ C₂ sX sZ (applyUnitary Uy ketSZ) at hcommy
    rw [signedCSSMap_ket_sZ] at hcommy
    have hUyk : applyUnitary Uy ketSZ = ket (fun i ↦ decide ((y + sZ) i = 1)) := by
      dsimp only [Uy, ketSZ]
      rw [applyUnitary_pauliE_ket]
      simp only [Pi.zero_apply, ZMod.val_zero, mul_zero, Finset.sum_const_zero, pow_zero,
        zero_dotProduct, one_mul, one_smul]
      congr 1; funext i; rw [Pi.add_apply, decide_eq_one_add]
    have hTyk : applyUnitary UT (applyUnitary Uy ketSZ) =
        Complex.exp (Complex.I * Real.pi * (hammingNorm (y + sZ) : ℂ) / 4) •
          applyUnitary Uy ketSZ := by
      rw [hUyk, applyUnitary_transversalU_tGateU_ket]
    rw [← hcommy, hTyk, map_smul, ← hcommy] at hcommT
    have hUyez : applyUnitary Uy (encodedZeroKet C₂ sX sZ) =
        ((Real.sqrt (Nat.card C₂) : ℂ)⁻¹) • ∑ x' : C₂,
          ((-1 : ℂ) ^ hammingNorm (sX * x'.1)) •
            ket (fun i ↦ decide ((y + x'.1 + sZ) i = 1)) := by
      rw [encodedZeroKet_eq_sum, map_smul, map_sum]; congr 1
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      dsimp only [Uy]
      rw [map_smul, pauliE_zero_right, applyUnitary_apply, toEuclideanLin_pauliX_ket]
      congr 2; funext i; simp only [Pi.add_apply, add_assoc, decide_eq_one_add]
    have hTUyez : applyUnitary UT (applyUnitary Uy (encodedZeroKet C₂ sX sZ)) =
        ((Real.sqrt (Nat.card C₂) : ℂ)⁻¹) • ∑ x' : C₂,
          ((-1 : ℂ) ^ hammingNorm (sX * x'.1) *
            Complex.exp (Complex.I * Real.pi * (hammingNorm (y + x'.1 + sZ) : ℂ) / 4)) •
            ket (fun i ↦ decide ((y + x'.1 + sZ) i = 1)) := by
      rw [hUyez, map_smul, map_sum]; congr 1
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [map_smul, applyUnitary_transversalU_tGateU_ket, smul_smul]
    let b : Fin n → Bool := fun i ↦ decide ((y + x + sZ) i = 1)
    have hcoord := congrArg (fun ψ : QubitSpace n ↦ ψ.ofLp b) hcommT
    rw [hTUyez, PiLp.smul_apply, hUyez, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply] at hcoord
    have hinj : ∀ x' : C₂, ((fun i ↦ decide ((y + x'.1 + sZ) i = 1)) = b) ↔ x'.1 = x := by
      intro x'
      constructor
      · intro h
        have hv := decide_vec_inj h
        calc x'.1 = (y + x'.1 + sZ) - y - sZ := by abel
          _ = (y + x + sZ) - y - sZ := by rw [hv]
          _ = x := by abel
      · intro hx'; rw [hx']
    have hsum1 : (∑ x' : C₂,
        (((-1 : ℂ) ^ hammingNorm (sX * x'.1) *
            Complex.exp (Complex.I * Real.pi * (hammingNorm (y + x'.1 + sZ) : ℂ) / 4)) •
          ket (fun i ↦ decide ((y + x'.1 + sZ) i = 1))).ofLp b) =
        (-1 : ℂ) ^ hammingNorm (sX * x) *
          Complex.exp (Complex.I * Real.pi * (hammingNorm (y + x + sZ) : ℂ) / 4) := by
      simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨x, hx⟩
        (fun x' _ hne ↦ ite_eq_right_iff.mpr fun hc ↦
          absurd ((hinj x').mp hc.symm) (Subtype.coe_ne_coe.mpr hne))
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
    have hsum2 : (∑ x' : C₂,
        (((-1 : ℂ) ^ hammingNorm (sX * x'.1)) •
          ket (fun i ↦ decide ((y + x'.1 + sZ) i = 1))).ofLp b) =
        (-1 : ℂ) ^ hammingNorm (sX * x) := by
      simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨x, hx⟩
        (fun x' _ hne ↦ ite_eq_right_iff.mpr fun hc ↦
          absurd ((hinj x').mp hc.symm) (Subtype.coe_ne_coe.mpr hne))
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
    rw [hsum1, hsum2] at hcoord
    have hsqrt : (Real.sqrt (Nat.card C₂) : ℂ)⁻¹ ≠ 0 := by
      let _ : Finite C₂ := Module.finite_of_finite (ZMod 2)
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        (Nat.cast_pos.mpr Nat.card_pos)))
    have hsign : (-1 : ℂ) ^ hammingNorm (sX * x) ≠ 0 := by simp
    have hcexp : Complex.exp (Complex.I * Real.pi * (hammingNorm (y + x + sZ) : ℂ) / 4) =
        Complex.exp (Complex.I * Real.pi * (hammingNorm (y + sZ) : ℂ) / 4) := by
      apply mul_left_cancel₀ hsign
      apply mul_left_cancel₀ hsqrt
      linear_combination hcoord
    have hquot := congrArg
      (· * Complex.exp (-(Complex.I * Real.pi * (hammingNorm (y + sZ) : ℂ) / 4))) hcexp
    simp_rw [← Complex.exp_add] at hquot
    rw [add_neg_cancel, Complex.exp_zero] at hquot
    have hdiff : Complex.I * Real.pi * (hammingNorm (y + x + sZ) : ℂ) / 4 +
        -(Complex.I * Real.pi * (hammingNorm (y + sZ) : ℂ) / 4) =
        Complex.I * Real.pi *
          ((((hammingNorm x : ℤ) - 2 * (hammingNorm (x * (y + sZ)) : ℤ) : ℤ) : ℂ)) / 4 := by
      have hz := congrArg (Nat.cast (R := ℤ))
        (hammingNorm_add_add_two_mul_hammingNorm_mul x (y + sZ))
      rw [show y + x + sZ = x + (y + sZ) by abel]
      push_cast at hz ⊢
      have hc : (hammingNorm (x + (y + sZ)) : ℂ) =
          (hammingNorm (y + sZ) : ℂ) + (hammingNorm x : ℂ) -
            2 * (hammingNorm (x * (y + sZ)) : ℂ) := by
        exact_mod_cast (by linarith : (hammingNorm (x + (y + sZ)) : ℤ) =
          (hammingNorm (y + sZ) : ℤ) + (hammingNorm x : ℤ) - 2 * (hammingNorm (x * (y + sZ)) : ℤ))
      rw [hc]; ring
    rw [hdiff] at hquot
    have hzmod := (cexp_I_pi_div_four_mul_eq_one_iff _).mp hquot
    push_cast at hzmod
    exact hzmod
  · intro hcond
    rw [isCSST_iff, isLogicalOperator_iff]
    obtain ⟨y, hy⟩ := exists_isCosetBasis hOrth
    intro ψ hψ
    rw [← span_range_encodedKet hOrth sX sZ hy] at hψ ⊢
    induction hψ using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨a, rfl⟩ := hmem
      rw [applyUnitary_transversalU_tGateU_encodedKet hy.mem sX sZ hcond a]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Integer-divisibility formulation of Theorem 12. -/
theorem theorem_3_cssT_dvd_iff {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    (sX sZ : Fin n → ZMod 2) :
    IsCSST C₁ C₂ sX sZ ↔
      ∀ x ∈ C₂, ∀ y ∈ C₁,
        (8 : ℤ) ∣ (hammingNorm x : ℤ) - 2 * (hammingNorm (x * (y + sZ)) : ℤ) := by
  rw [theorem_3_cssT_iff hOrth sX sZ]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rfl

/-- **Remark 13** (§4): the CSS-T property does not depend on the $X$-signature $s_X$. -/
theorem isCSST_sX_independent {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    (sX sX' sZ : Fin n → ZMod 2) :
    IsCSST C₁ C₂ sX sZ ↔ IsCSST C₁ C₂ sX' sZ := by
  rw [theorem_3_cssT_iff hOrth sX sZ, theorem_3_cssT_iff hOrth sX' sZ]

/-- **Corollary 23** (quotient-set form, App. C): it suffices to check the Theorem 12 congruence
over any set `S ⊆ C₁` meeting every coset of $C_2$ in $C_1$. -/
theorem corollary_4_cssT_cosetSet_iff {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    {S : Set (Fin n → ZMod 2)} (hS_sub : S ⊆ C₁) (hS_cover : ∀ z ∈ C₁, ∃ y ∈ S, z - y ∈ C₂)
    (sX sZ : Fin n → ZMod 2) :
    IsCSST C₁ C₂ sX sZ ↔
      ∀ x ∈ C₂, ∀ y ∈ S,
        (hammingNorm x : ZMod 8) - 2 * (hammingNorm (x * (y + sZ)) : ZMod 8) = 0 := by
  rw [theorem_3_cssT_iff hOrth sX sZ]
  refine ⟨fun h x hx y hy ↦ h x hx y (hS_sub hy), fun h x hx y' hy' ↦ ?_⟩
  obtain ⟨y, hyS, hx'mem⟩ := hS_cover y' hy'
  set x' : Fin n → ZMod 2 := y' - y
  have hy'_eq : y' = x' + y := by dsimp only [x']; abel
  have h1 : (hammingNorm x : ZMod 8) - 2 * (hammingNorm (x * (y' + sZ)) : ZMod 8) =
      (hammingNorm x : ZMod 8) - 2 * (hammingNorm (x * (y + sZ)) : ZMod 8) -
        2 * (hammingNorm (x * x') : ZMod 8) + 4 * (hammingNorm (x * x' * (y + sZ)) : ZMod 8) := by
    rw [hy'_eq, show x * (x' + y + sZ) = x * x' + x * (y + sZ) by ring,
      zmod8_hammingNorm_add (x * x') (x * (y + sZ)),
      show (x * x') * (x * (y + sZ)) = x * x' * (y + sZ) by
        calc (x * x') * (x * (y + sZ)) = (x * x) * x' * (y + sZ) := by ring
          _ = x * x' * (y + sZ) := by rw [mul_self_zmod2_vec]]
    ring
  have h2 := h (x + x') (C₂.add_mem hx hx'mem) y hyS
  rw [zmod8_hammingNorm_add x x', show (x + x') * (y + sZ) = x * (y + sZ) + x' * (y + sZ) by ring,
    zmod8_hammingNorm_add (x * (y + sZ)) (x' * (y + sZ)),
    show (x * (y + sZ)) * (x' * (y + sZ)) = x * x' * (y + sZ) by
      calc (x * (y + sZ)) * (x' * (y + sZ)) = x * x' * ((y + sZ) * (y + sZ)) := by ring
        _ = x * x' * (y + sZ) := by rw [mul_self_zmod2_vec]] at h2
  have hx0 := h x hx y hyS
  have hx'0 := h x' hx'mem y hyS
  rw [h1, hx0]
  linear_combination h2 - hx0 - hx'0

/-- **Corollary 23** (coset-basis form, App. C): a CSS code is CSS-T iff
$w_H(x) - 2 w_H(x * (y_a + s_Z)) \equiv 0 \pmod{8}$ for all $x \in C_2$ and
$a \in \mathbb{F}_2^k$. -/
theorem corollary_4_cssT_cosetRep_iff {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    {y : Fin k → (Fin n → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y) (sX sZ : Fin n → ZMod 2) :
    IsCSST C₁ C₂ sX sZ ↔
      ∀ x ∈ C₂, ∀ a : Fin k → ZMod 2,
        (hammingNorm x : ZMod 8) - 2 * (hammingNorm (x * (cosetRep y a + sZ)) : ZMod 8) = 0 := by
  have hsub : Set.range (cosetRep y) ⊆ (C₁ : Set (Fin n → ZMod 2)) := by
    rintro _ ⟨a, rfl⟩; exact hy.cosetRep_mem a
  have hcov : ∀ z ∈ C₁, ∃ w ∈ Set.range (cosetRep y), z - w ∈ C₂ := by
    intro z hz
    obtain ⟨⟨a, x⟩, hzx, _⟩ := hy.existsUnique_decomp hz
    exact ⟨cosetRep y a, ⟨a, rfl⟩, by rw [hzx, add_sub_cancel_left]; exact x.2⟩
  rw [corollary_4_cssT_cosetSet_iff hOrth hsub hcov sX sZ]
  constructor
  · intro h x hx a; exact h x hx (cosetRep y a) ⟨a, rfl⟩
  · rintro h x hx _ ⟨a, rfl⟩; exact h x hx a

end Theorem3AndCorollary4

section Lemma21AndCorollary22

private lemma cssT_necessity_conditions {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    {sX sZ : Fin n → ZMod 2} (hT : IsCSST C₁ C₂ sX sZ) :
    (∀ u ∈ C₂, (hammingNorm u : ZMod 8) - 2 * (hammingNorm (u * sZ) : ZMod 8) = 0) ∧
    (∀ u ∈ C₂, ∀ v ∈ C₂,
      (hammingNorm (u * v) : ZMod 4) - 2 * (hammingNorm (u * v * sZ) : ZMod 4) = 0) ∧
    (∀ u ∈ C₂, ∀ v ∈ C₂, ∀ w ∈ C₂, (hammingNorm (u * v * w) : ZMod 2) = 0) ∧
    (∀ u ∈ C₂, ∀ q ∈ C₁,
      (hammingNorm (u * q) : ZMod 4) - 2 * (hammingNorm (u * q * sZ) : ZMod 4) = 0) ∧
    (∀ u ∈ C₂, ∀ v ∈ C₂, ∀ q ∈ C₁, (hammingNorm (u * v * q) : ZMod 2) = 0) ∧
    (∀ u ∈ C₂, ∀ q ∈ C₁, ∀ r ∈ C₁, (hammingNorm (u * q * r) : ZMod 2) = 0) := by
  have hthm := (theorem_3_cssT_iff hOrth sX sZ).mp hT
  have h1 : ∀ u ∈ C₂, (hammingNorm u : ZMod 8) - 2 * (hammingNorm (u * sZ) : ZMod 8) = 0 :=
    fun u hu ↦ by simpa only [zero_add] using hthm u hu 0 C₁.zero_mem
  have h2 : ∀ u ∈ C₂, ∀ v ∈ C₂,
      (hammingNorm (u * v) : ZMod 4) - 2 * (hammingNorm (u * v * sZ) : ZMod 4) = 0 := by
    intro u hu v hv
    have huv := h1 (u + v) (C₂.add_mem hu hv)
    rw [zmod8_hammingNorm_add u v, add_mul, zmod8_hammingNorm_add (u * sZ) (v * sZ),
      show (u * sZ) * (v * sZ) = u * v * sZ by
        calc (u * sZ) * (v * sZ) = u * v * (sZ * sZ) := by ring
          _ = u * v * sZ := by rw [mul_self_zmod2_vec]] at huv
    have hu0 := h1 u hu
    have hv0 := h1 v hv
    have h8 : 2 * ((hammingNorm (u * v) : ZMod 8) - 2 * (hammingNorm (u * v * sZ) : ZMod 8)) =
        0 := by
      linear_combination -(huv - hu0 - hv0)
    exact zmod4_sub_two_of_zmod8 h8
  have h2' : ∀ u ∈ C₂, ∀ v ∈ C₂,
      2 * (hammingNorm (u * v) : ZMod 8) - 4 * (hammingNorm (u * v * sZ) : ZMod 8) = 0 :=
    fun u hu v hv ↦ two_mul_zmod8_sub_of_zmod4 (h2 u hu v hv)
  have h3 : ∀ u ∈ C₂, ∀ v ∈ C₂, ∀ w ∈ C₂, (hammingNorm (u * v * w) : ZMod 2) = 0 := by
    intro u hu v hv w hw
    have huvw := h1 (u + v + w) (C₂.add_mem (C₂.add_mem hu hv) hw)
    rw [zmod8_hammingNorm_add3 u v w, add_mul, add_mul,
      zmod8_hammingNorm_add3 (u * sZ) (v * sZ) (w * sZ),
      show (u * sZ) * (v * sZ) = u * v * sZ by
        calc (u * sZ) * (v * sZ) = u * v * (sZ * sZ) := by ring
          _ = u * v * sZ := by rw [mul_self_zmod2_vec],
      show (u * sZ) * (w * sZ) = u * w * sZ by
        calc (u * sZ) * (w * sZ) = u * w * (sZ * sZ) := by ring
          _ = u * w * sZ := by rw [mul_self_zmod2_vec],
      show (v * sZ) * (w * sZ) = v * w * sZ by
        calc (v * sZ) * (w * sZ) = v * w * (sZ * sZ) := by ring
          _ = v * w * sZ := by rw [mul_self_zmod2_vec]] at huvw
    have hu0 := h1 u hu; have hv0 := h1 v hv; have hw0 := h1 w hw
    have huv0 := h2' u hu v hv; have huw0 := h2' u hu w hw; have hvw0 := h2' v hv w hw
    have h24 : 2 * (4 * (hammingNorm (u * v * sZ * (w * sZ)) : ZMod 8)) = 0 := by
      rw [← mul_assoc, show (2 * 4 : ZMod 8) = 0 by decide, zero_mul]
    have h8 : 4 * (hammingNorm (u * v * w) : ZMod 8) = 0 := by
      linear_combination huvw - hu0 - hv0 - hw0 + huv0 + huw0 + hvw0 + h24
    exact zmod2_of_four_mul_zmod8 h8
  have h4 : ∀ u ∈ C₂, ∀ q ∈ C₁,
      (hammingNorm (u * q) : ZMod 4) - 2 * (hammingNorm (u * q * sZ) : ZMod 4) = 0 := by
    intro u hu q hq
    have huq := hthm u hu q hq
    rw [mul_add, zmod8_hammingNorm_add (u * q) (u * sZ),
      show (u * q) * (u * sZ) = u * q * sZ by
        calc (u * q) * (u * sZ) = (u * u) * q * sZ := by ring
          _ = u * q * sZ := by rw [mul_self_zmod2_vec]] at huq
    have hu0 := h1 u hu
    have h8 : 2 * ((hammingNorm (u * q) : ZMod 8) - 2 * (hammingNorm (u * q * sZ) : ZMod 8)) =
        0 := by
      linear_combination -(huq - hu0)
    exact zmod4_sub_two_of_zmod8 h8
  have h5 : ∀ u ∈ C₂, ∀ v ∈ C₂, ∀ q ∈ C₁, (hammingNorm (u * v * q) : ZMod 2) = 0 := by
    intro u hu v hv q hq
    have huvq := hthm (u + v) (C₂.add_mem hu hv) q hq
    rw [zmod8_hammingNorm_add u v, add_mul, zmod8_hammingNorm_add (u * (q + sZ)) (v * (q + sZ)),
      show (u * (q + sZ)) * (v * (q + sZ)) = u * v * (q + sZ) by
        calc (u * (q + sZ)) * (v * (q + sZ)) = u * v * ((q + sZ) * (q + sZ)) := by ring
          _ = u * v * (q + sZ) := by rw [mul_self_zmod2_vec],
      mul_add (u * v) q sZ, zmod8_hammingNorm_add (u * v * q) (u * v * sZ)] at huvq
    have huq := hthm u hu q hq; have hvq := hthm v hv q hq
    have huv0 := h2' u hu v hv
    have h24 : 2 * (2 * (2 * (hammingNorm (u * v * q * (u * v * sZ)) : ZMod 8))) = 0 := by
      rw [← mul_assoc, ← mul_assoc, show (2 * 2 * 2 : ZMod 8) = 0 by decide, zero_mul]
    have h8 : 4 * (hammingNorm (u * v * q) : ZMod 8) = 0 := by
      linear_combination huvq - huq - hvq + huv0 + h24
    exact zmod2_of_four_mul_zmod8 h8
  have h6 : ∀ u ∈ C₂, ∀ q ∈ C₁, ∀ r ∈ C₁, (hammingNorm (u * q * r) : ZMod 2) = 0 := by
    intro u hu q hq r hr
    have huqr := hthm u hu (q + r) (C₁.add_mem hq hr)
    rw [show u * (q + r + sZ) = u * q + u * r + u * sZ by ring,
      zmod8_hammingNorm_add3 (u * q) (u * r) (u * sZ),
      show (u * q) * (u * r) = u * q * r by
        calc (u * q) * (u * r) = (u * u) * q * r := by ring
          _ = u * q * r := by rw [mul_self_zmod2_vec],
      show (u * q) * (u * sZ) = u * q * sZ by
        calc (u * q) * (u * sZ) = (u * u) * q * sZ := by ring
          _ = u * q * sZ := by rw [mul_self_zmod2_vec],
      show (u * r) * (u * sZ) = u * r * sZ by
        calc (u * r) * (u * sZ) = (u * u) * r * sZ := by ring
          _ = u * r * sZ := by rw [mul_self_zmod2_vec]] at huqr
    have hu0 := h1 u hu
    have hq4 := two_mul_zmod8_sub_of_zmod4 (h4 u hu q hq)
    have hr4 := two_mul_zmod8_sub_of_zmod4 (h4 u hu r hr)
    have h24 : 2 * (4 * (hammingNorm (u * q * r * (u * sZ)) : ZMod 8)) = 0 := by
      rw [← mul_assoc, show (2 * 4 : ZMod 8) = 0 by decide, zero_mul]
    have h8 : 4 * (hammingNorm (u * q * r) : ZMod 8) = 0 := by
      linear_combination huqr - hu0 + hq4 + hr4 + h24
    exact zmod2_of_four_mul_zmod8 h8
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma zmod8_sub_two_sZ_of_span {x : Fin k₂ → (Fin n → ZMod 2)} (sZ : Fin n → ZMod 2)
    (h1 : ∀ i, (hammingNorm (x i) : ZMod 8) - 2 * (hammingNorm (x i * sZ) : ZMod 8) = 0)
    (h2 : ∀ i j, i ≠ j →
      (hammingNorm (x i * x j) : ZMod 4) - 2 * (hammingNorm (x i * x j * sZ) : ZMod 4) = 0)
    (h3 : ∀ i j p, i ≠ j → i ≠ p → j ≠ p → (hammingNorm (x i * x j * x p) : ZMod 2) = 0)
    (a : Fin k₂ → ZMod 2) :
    (hammingNorm (∑ i, a i • x i) : ZMod 8) -
      2 * (hammingNorm ((∑ i, a i • x i) * sZ) : ZMod 8) = 0 := by
  have hmul_sum : (∑ i, a i • x i) * sZ = ∑ i, a i • (x i * sZ) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_mul_assoc]
  rw [hmul_sum, zmod8_hammingNorm_sum a x, zmod8_hammingNorm_sum a (fun i ↦ x i * sZ)]
  have hs1 : ∑ i : Fin k₂, ((a i).val : ZMod 8) * (hammingNorm (x i) : ZMod 8) -
      2 * ∑ i : Fin k₂, ((a i).val : ZMod 8) * (hammingNorm (x i * sZ) : ZMod 8) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    linear_combination ((a i).val : ZMod 8) * h1 i
  have hs2 :
      -2 * ∑ s ∈ (Finset.univ : Finset (Fin k₂)).powersetCard 2,
          ((∏ i ∈ s, (a i).val : ℕ) : ZMod 8) * (hammingNorm (∏ i ∈ s, x i) : ZMod 8) -
        2 * (-2 * ∑ s ∈ (Finset.univ : Finset (Fin k₂)).powersetCard 2,
          ((∏ i ∈ s, (a i).val : ℕ) : ZMod 8) * (hammingNorm (∏ i ∈ s, x i * sZ) : ZMod 8)) =
        0 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨i, j, hij, rfl⟩ := Finset.mem_powersetCard.mp hs |>.2 |> Finset.card_eq_two.mp
    have hp1 : ∏ t ∈ ({i, j} : Finset (Fin k₂)), x t = x i * x j := by
      rw [Finset.prod_pair hij]
    have hp2 : ∏ t ∈ ({i, j} : Finset (Fin k₂)), (x t * sZ) = x i * x j * sZ := by
      rw [Finset.prod_pair hij]
      calc (x i * sZ) * (x j * sZ) = x i * x j * (sZ * sZ) := by ring
        _ = x i * x j * sZ := by rw [mul_self_zmod2_vec]
    rw [hp1, hp2]
    have h8 := two_mul_zmod8_sub_of_zmod4 (h2 i j hij)
    linear_combination -(((∏ t ∈ ({i, j} : Finset (Fin k₂)), (a t).val : ℕ) : ZMod 8) * h8)
  have hs3 :
      4 * ∑ s ∈ (Finset.univ : Finset (Fin k₂)).powersetCard 3,
        ((∏ i ∈ s, (a i).val : ℕ) : ZMod 8) * (hammingNorm (∏ i ∈ s, x i) : ZMod 8) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨i, j, p, hij, hip, hjp, rfl⟩ :=
      Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hs).2
    have hp : ∏ t ∈ ({i, j, p} : Finset (Fin k₂)), x t = x i * x j * x p := by
      rw [Finset.prod_insert (by simp [hij, hip]), Finset.prod_pair hjp]; ring
    rw [hp]
    have hz8 := four_mul_zmod8_of_zmod2 (h3 i j p hij hip hjp)
    linear_combination ((∏ t ∈ ({i, j, p} : Finset (Fin k₂)), (a t).val : ℕ) : ZMod 8) * hz8
  have hs4 :
      2 * (4 * ∑ s ∈ (Finset.univ : Finset (Fin k₂)).powersetCard 3,
        ((∏ i ∈ s, (a i).val : ℕ) : ZMod 8) * (hammingNorm (∏ i ∈ s, x i * sZ) : ZMod 8)) = 0 := by
    rw [← mul_assoc, show (2 * 4 : ZMod 8) = 0 by decide, zero_mul]
  linear_combination hs1 + hs2 + hs3 - hs4

private lemma zmod4_sub_two_sZ_of_span_right (u sZ : Fin n → ZMod 2)
    {y : Fin k → (Fin n → ZMod 2)}
    (h4 : ∀ q, (hammingNorm (u * y q) : ZMod 4) - 2 * (hammingNorm (u * y q * sZ) : ZMod 4) = 0)
    (h6 : ∀ q r, q ≠ r → (hammingNorm (u * y q * y r) : ZMod 2) = 0) (b : Fin k → ZMod 2) :
    (hammingNorm (u * ∑ q, b q • y q) : ZMod 4) -
      2 * (hammingNorm (u * (∑ q, b q • y q) * sZ) : ZMod 4) = 0 := by
  have h1 : u * ∑ q, b q • y q = ∑ q, b q • (u * y q) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [mul_smul_comm]
  have h2 : u * (∑ q, b q • y q) * sZ = ∑ q, b q • (u * y q * sZ) := by
    rw [h1, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [smul_mul_assoc]
  rw [h2, h1, zmod4_hammingNorm_sum b (fun q ↦ u * y q),
    zmod4_hammingNorm_sum b (fun q ↦ u * y q * sZ)]
  have hs1 : ∑ q : Fin k, ((b q).val : ZMod 4) * (hammingNorm (u * y q) : ZMod 4) -
      2 * ∑ q : Fin k, ((b q).val : ZMod 4) * (hammingNorm (u * y q * sZ) : ZMod 4) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    linear_combination ((b q).val : ZMod 4) * h4 q
  have hs2 : 2 * ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
      ((∏ q ∈ t, (b q).val : ℕ) : ZMod 4) * (hammingNorm (∏ q ∈ t, u * y q) : ZMod 4) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    obtain ⟨q, r, hqr, rfl⟩ := Finset.mem_powersetCard.mp ht |>.2 |> Finset.card_eq_two.mp
    have hp : ∏ p ∈ ({q, r} : Finset (Fin k)), (u * y p) = u * y q * y r := by
      rw [Finset.prod_pair hqr]
      calc (u * y q) * (u * y r) = (u * u) * y q * y r := by ring
        _ = u * y q * y r := by rw [mul_self_zmod2_vec]
    rw [hp]
    have hz4 := two_mul_zmod4_of_zmod2 (h6 q r hqr)
    linear_combination ((∏ p ∈ ({q, r} : Finset (Fin k)), (b p).val : ℕ) : ZMod 4) * hz4
  have hs3 : 2 * (2 * ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
      ((∏ q ∈ t, (b q).val : ℕ) : ZMod 4) * (hammingNorm (∏ q ∈ t, u * y q * sZ) : ZMod 4)) =
      0 := by
    rw [← mul_assoc, show (2 * 2 : ZMod 4) = 0 by decide, zero_mul]
  linear_combination hs1 + hs2 - hs3

private lemma zmod2_hammingNorm_mul_sum_eq_zero {ι : Type*} [Fintype ι] (w : ι → ZMod 2)
    {y : Fin k → (ι → ZMod 2)} (h : ∀ q, (hammingNorm (w * y q) : ZMod 2) = 0)
    (b : Fin k → ZMod 2) :
    (hammingNorm (w * ∑ q, b q • y q) : ZMod 2) = 0 := by
  have h1 : w * ∑ q, b q • y q = ∑ q, b q • (w * y q) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [mul_smul_comm]
  rw [h1]
  have h4 := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
    (zmod4_hammingNorm_sum b (fun q ↦ w * y q))
  simp only [map_natCast, map_add, map_mul, map_sum, map_ofNat] at h4
  rw [h4, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
  exact Finset.sum_eq_zero fun q _ ↦ by rw [h q, mul_zero]

/-- **Lemma 14** (spanning-set form, §4): basis-level characterization of CSS-T
codes modulo $8, 4, 2$ for any spanning family of $C_2$ and coset basis of $C_1 / C_2$. -/
theorem lemma_21_span_iff {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    {x : Fin k₂ → (Fin n → ZMod 2)} (hx_mem : ∀ i, x i ∈ C₂)
    (hx_span : Submodule.span (ZMod 2) (Set.range x) = C₂)
    {y : Fin k → (Fin n → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y) (sX sZ : Fin n → ZMod 2) :
    IsCSST C₁ C₂ sX sZ ↔
      (∀ i : Fin k₂, (hammingNorm (x i) : ZMod 8) - 2 * (hammingNorm (x i * sZ) : ZMod 8) = 0) ∧
      (∀ i j : Fin k₂, i ≠ j →
        (hammingNorm (x i * x j) : ZMod 4) - 2 * (hammingNorm (x i * x j * sZ) : ZMod 4) = 0) ∧
      (∀ i j p : Fin k₂, i ≠ j → i ≠ p → j ≠ p →
        (hammingNorm (x i * x j * x p) : ZMod 2) = 0) ∧
      (∀ (i : Fin k₂) (q : Fin k),
        (hammingNorm (x i * y q) : ZMod 4) - 2 * (hammingNorm (x i * y q * sZ) : ZMod 4) = 0) ∧
      (∀ (i j : Fin k₂) (q : Fin k), i ≠ j → (hammingNorm (x i * x j * y q) : ZMod 2) = 0) ∧
      (∀ (i : Fin k₂) (q r : Fin k), q ≠ r → (hammingNorm (x i * y q * y r) : ZMod 2) = 0) := by
  constructor
  · intro hT
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cssT_necessity_conditions hOrth hT
    exact ⟨fun i ↦ h1 _ (hx_mem i), fun i j _ ↦ h2 _ (hx_mem i) _ (hx_mem j),
      fun i j p _ _ _ ↦ h3 _ (hx_mem i) _ (hx_mem j) _ (hx_mem p),
      fun i q ↦ h4 _ (hx_mem i) _ (hy.mem q),
      fun i j q _ ↦ h5 _ (hx_mem i) _ (hx_mem j) _ (hy.mem q),
      fun i q r _ ↦ h6 _ (hx_mem i) _ (hy.mem q) _ (hy.mem r)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [corollary_4_cssT_cosetRep_iff hOrth hy sX sZ]
    intro x' hx' b
    rw [← hx_span, Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨a, rfl⟩ := hx'
    set yb : Fin n → ZMod 2 := cosetRep y b
    have hyb_def : yb = ∑ q, b q • y q := cosetRep_def y b
    have hsplit : (hammingNorm (∑ i, a i • x i) : ZMod 8) -
        2 * (hammingNorm ((∑ i, a i • x i) * (yb + sZ)) : ZMod 8) =
        ((hammingNorm (∑ i, a i • x i) : ZMod 8) -
          2 * (hammingNorm ((∑ i, a i • x i) * sZ) : ZMod 8)) -
        (2 * (hammingNorm ((∑ i, a i • x i) * yb) : ZMod 8) -
          4 * (hammingNorm ((∑ i, a i • x i) * yb * sZ) : ZMod 8)) := by
      rw [mul_add, zmod8_hammingNorm_add ((∑ i, a i • x i) * yb) ((∑ i, a i • x i) * sZ),
        show ((∑ i, a i • x i) * yb) * ((∑ i, a i • x i) * sZ) =
            (∑ i, a i • x i) * yb * sZ by
          calc ((∑ i, a i • x i) * yb) * ((∑ i, a i • x i) * sZ)
              = ((∑ i, a i • x i) * (∑ i, a i • x i)) * yb * sZ := by ring
            _ = (∑ i, a i • x i) * yb * sZ := by rw [mul_self_zmod2_vec]]
      ring
    have hpart1 := zmod8_sub_two_sZ_of_span sZ h1 h2 h3 a
    have hrow : ∀ i, (hammingNorm (x i * yb) : ZMod 4) -
        2 * (hammingNorm (x i * yb * sZ) : ZMod 4) = 0 := fun i ↦ by
      rw [hyb_def]; exact zmod4_sub_two_sZ_of_span_right (x i) sZ (h4 i) (h6 i) b
    have hpair : ∀ i j, i ≠ j → (hammingNorm (x i * x j * yb) : ZMod 2) = 0 := fun i j hij ↦ by
      rw [hyb_def]; exact zmod2_hammingNorm_mul_sum_eq_zero (x i * x j) (fun q ↦ h5 i j q hij) b
    have hmul_sum1 : (∑ i, a i • x i) * yb = ∑ i, a i • (x i * yb) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_mul_assoc]
    have hmul_sum2 : (∑ i, a i • x i) * yb * sZ = ∑ i, a i • (x i * yb * sZ) := by
      rw [hmul_sum1, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_mul_assoc]
    have hpart2_mod4 : (hammingNorm ((∑ i, a i • x i) * yb) : ZMod 4) -
        2 * (hammingNorm ((∑ i, a i • x i) * yb * sZ) : ZMod 4) = 0 := by
      rw [hmul_sum2, hmul_sum1, zmod4_hammingNorm_sum a (fun i ↦ x i * yb),
        zmod4_hammingNorm_sum a (fun i ↦ x i * yb * sZ)]
      have hs1 : ∑ i : Fin k₂, ((a i).val : ZMod 4) * (hammingNorm (x i * yb) : ZMod 4) -
          2 * ∑ i : Fin k₂, ((a i).val : ZMod 4) * (hammingNorm (x i * yb * sZ) : ZMod 4) = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_; linear_combination ((a i).val : ZMod 4) * hrow i
      have hs2 : 2 * ∑ s ∈ (Finset.univ : Finset (Fin k₂)).powersetCard 2,
          ((∏ i ∈ s, (a i).val : ℕ) : ZMod 4) * (hammingNorm (∏ i ∈ s, x i * yb) : ZMod 4) =
          0 := by
        rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
        obtain ⟨i, j, hij, rfl⟩ := Finset.mem_powersetCard.mp hs |>.2 |> Finset.card_eq_two.mp
        have hp : ∏ t ∈ ({i, j} : Finset (Fin k₂)), (x t * yb) = x i * x j * yb := by
          rw [Finset.prod_pair hij]
          calc (x i * yb) * (x j * yb) = x i * x j * (yb * yb) := by ring
            _ = x i * x j * yb := by rw [mul_self_zmod2_vec]
        rw [hp]
        have hz4 := two_mul_zmod4_of_zmod2 (hpair i j hij)
        linear_combination ((∏ t ∈ ({i, j} : Finset (Fin k₂)), (a t).val : ℕ) : ZMod 4) * hz4
      have hs3 : 2 * (2 * ∑ s ∈ (Finset.univ : Finset (Fin k₂)).powersetCard 2,
          ((∏ i ∈ s, (a i).val : ℕ) : ZMod 4) * (hammingNorm (∏ i ∈ s, x i * yb * sZ) : ZMod 4)) =
          0 := by
        rw [← mul_assoc, show (2 * 2 : ZMod 4) = 0 by decide, zero_mul]
      linear_combination hs1 + hs2 - hs3
    have hpart2 := two_mul_zmod8_sub_of_zmod4 hpart2_mod4
    rw [hsplit, hpart1, hpart2, sub_zero]

/-- **Lemma 14** (§4): given a basis `bx` of $C_2$ and a coset basis `y` of
$C_1 / C_2$, $\mathrm{CSS}(C_1, C_2, s_X, s_Z)$ is a CSS-T code iff Eqs. (9)–(14) hold. -/
theorem lemma_21_basis_iff {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    (bx : Module.Basis (Fin k₂) (ZMod 2) C₂) {y : Fin k → (Fin n → ZMod 2)}
    (hy : IsCosetBasis C₁ C₂ y) (sX sZ : Fin n → ZMod 2) :
    IsCSST C₁ C₂ sX sZ ↔
      (∀ i : Fin k₂,
        (hammingNorm (bx i).1 : ZMod 8) - 2 * (hammingNorm ((bx i).1 * sZ) : ZMod 8) = 0) ∧
      (∀ i j : Fin k₂, i ≠ j →
        (hammingNorm ((bx i).1 * (bx j).1) : ZMod 4) -
          2 * (hammingNorm ((bx i).1 * (bx j).1 * sZ) : ZMod 4) = 0) ∧
      (∀ i j p : Fin k₂, i ≠ j → i ≠ p → j ≠ p →
        (hammingNorm ((bx i).1 * (bx j).1 * (bx p).1) : ZMod 2) = 0) ∧
      (∀ (i : Fin k₂) (q : Fin k),
        (hammingNorm ((bx i).1 * y q) : ZMod 4) -
          2 * (hammingNorm ((bx i).1 * y q * sZ) : ZMod 4) = 0) ∧
      (∀ (i j : Fin k₂) (q : Fin k), i ≠ j →
        (hammingNorm ((bx i).1 * (bx j).1 * y q) : ZMod 2) = 0) ∧
      (∀ (i : Fin k₂) (q r : Fin k), q ≠ r →
        (hammingNorm ((bx i).1 * y q * y r) : ZMod 2) = 0) := by
  have hx_span : Submodule.span (ZMod 2) (Set.range fun i : Fin k₂ ↦ (bx i).1) = C₂ := by
    apply le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact (bx i).2
    · intro w hw
      have hrep := bx.sum_repr ⟨w, hw⟩
      have hcoe := congrArg Subtype.val hrep
      simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
      rw [← hcoe]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact lemma_21_span_iff hOrth (fun i ↦ (bx i).2) hx_span hy sX sZ

/-- **Corollary 15** (Moreno et al., §4): if $\mathrm{CSS}(C_1, C_2, s_X, s_Z)$
is a CSS-T code for some $s_X, s_Z \in \mathbb{F}_2^n$, then $C_2 * C_1 \le C_1^{\perp}$. -/
theorem corollary_22_schurCode_le_euclideanDual {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    (hOrth : C₂ ≤ C₁) (hCSST : ∃ sX sZ : Fin n → ZMod 2, IsCSST C₁ C₂ sX sZ) :
    schurCode C₂ C₁ ≤ C₁.euclideanDual := by
  obtain ⟨sX, sZ, hT⟩ := hCSST
  let bx := Module.finBasis (ZMod 2) C₂
  let x : Fin (Module.finrank (ZMod 2) C₂) → (Fin n → ZMod 2) := fun i ↦ (bx i).1
  obtain ⟨y, hy⟩ := exists_isCosetBasis hOrth
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (lemma_21_basis_iff hOrth bx hy sX sZ).mp hT
  have hm1 : ∀ i, (hammingNorm (x i) : ZMod 2) = 0 := fun i ↦ by
    have h := congrArg (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) (h1 i)
    simp only [map_sub, map_mul, map_natCast, map_ofNat, map_zero,
      show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero] at h
    exact h
  have hm2 : ∀ i j, i ≠ j → (hammingNorm (x i * x j) : ZMod 2) = 0 := fun i j hij ↦ by
    have h := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (h2 i j hij)
    simp only [map_sub, map_mul, map_natCast, map_ofNat, map_zero,
      show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero] at h
    exact h
  have hm4 : ∀ i q, (hammingNorm (x i * y q) : ZMod 2) = 0 := fun i q ↦ by
    have h := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (h4 i q)
    simp only [map_sub, map_mul, map_natCast, map_ofNat, map_zero,
      show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero] at h
    exact h
  have htrilin : ∀ (i : Fin (Module.finrank (ZMod 2) C₂)) (v w : Fin n → ZMod 2),
      v ∈ C₁ → w ∈ C₁ → (x i * v) ⬝ᵥ w = 0 := by
    intro i v w hv hw
    obtain ⟨⟨bv, v2⟩, hbv, _⟩ := hy.existsUnique_decomp hv
    obtain ⟨⟨bw, w2⟩, hbw, _⟩ := hy.existsUnique_decomp hw
    have hv2_rep := congrArg Subtype.val (bx.sum_repr v2)
    have hw2_rep := congrArg Subtype.val (bx.sum_repr w2)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hv2_rep hw2_rep
    have hxxq : ∀ (j : Fin _) (q : Fin _), (x i * y q) ⬝ᵥ x j = 0 := fun j q ↦ by
      rw [dotProduct_eq_hammingNorm_mul]
      by_cases hij : i = j
      · subst hij; rw [show x i * y q * x i = x i * y q by
          calc x i * y q * x i = (x i * x i) * y q := by ring
            _ = x i * y q := by rw [mul_self_zmod2_vec]]
        exact hm4 i q
      · rw [show x i * y q * x j = x i * x j * y q by ring]; exact h5 i j q hij
    have hxxx : ∀ (j p : Fin _), (x i * x j) ⬝ᵥ x p = 0 := fun j p ↦ by
      rw [dotProduct_eq_hammingNorm_mul]
      by_cases hij : i = j
      · subst hij; rw [mul_self_zmod2_vec]
        by_cases hip : i = p
        · subst hip; rw [mul_self_zmod2_vec]; exact hm1 i
        · exact hm2 i p hip
      · by_cases hip : i = p
        · subst hip; rw [show x i * x j * x i = x i * x j by
            calc x i * x j * x i = (x i * x i) * x j := by ring
              _ = x i * x j := by rw [mul_self_zmod2_vec]]
          exact hm2 i j hij
        · by_cases hjp : j = p
          · subst hjp; rw [mul_assoc, mul_self_zmod2_vec]; exact hm2 i j hij
          · exact h3 i j p hij hip hjp
    have hxqr : ∀ (q r : Fin _), (x i * y q) ⬝ᵥ y r = 0 := fun q r ↦ by
      rw [dotProduct_eq_hammingNorm_mul]
      by_cases hqr : q = r
      · subst hqr; rw [mul_assoc, mul_self_zmod2_vec]; exact hm4 i q
      · exact h6 i q r hqr
    have hxqxp : ∀ (j : Fin _) (r : Fin _), (x i * x j) ⬝ᵥ y r = 0 := fun j r ↦ by
      rw [dotProduct_comm, dotProduct_eq_hammingNorm_mul]
      rw [show y r * (x i * x j) = x i * x j * y r by ring]
      by_cases hij : i = j
      · subst hij; rw [mul_self_zmod2_vec]; exact hm4 i r
      · exact h5 i j r hij
    have hsum_yy : (x i * ∑ q, bv q • y q) ⬝ᵥ ∑ r, bw r • y r = 0 := by
      rw [Finset.mul_sum, sum_dotProduct]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [mul_smul_comm, smul_dotProduct, dotProduct_sum, smul_eq_mul,
        Finset.sum_eq_zero fun r _ ↦ by rw [dotProduct_smul, smul_eq_mul, hxqr q r, mul_zero],
        mul_zero]
    have hsum_yx : (x i * ∑ q, bv q • y q) ⬝ᵥ ∑ p, bx.repr w2 p • x p = 0 := by
      rw [Finset.mul_sum, sum_dotProduct]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [mul_smul_comm, smul_dotProduct, dotProduct_sum, smul_eq_mul,
        Finset.sum_eq_zero fun p _ ↦ by rw [dotProduct_smul, smul_eq_mul, hxxq p q, mul_zero],
        mul_zero]
    have hsum_xy : (x i * ∑ j, bx.repr v2 j • x j) ⬝ᵥ ∑ r, bw r • y r = 0 := by
      rw [Finset.mul_sum, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_smul_comm, smul_dotProduct, dotProduct_sum, smul_eq_mul,
        Finset.sum_eq_zero fun r _ ↦ by rw [dotProduct_smul, smul_eq_mul, hxqxp j r, mul_zero],
        mul_zero]
    have hsum_xx : (x i * ∑ j, bx.repr v2 j • x j) ⬝ᵥ ∑ p, bx.repr w2 p • x p = 0 := by
      rw [Finset.mul_sum, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_smul_comm, smul_dotProduct, dotProduct_sum, smul_eq_mul,
        Finset.sum_eq_zero fun p _ ↦ by rw [dotProduct_smul, smul_eq_mul, hxxx j p, mul_zero],
        mul_zero]
    rw [hbv, hbw, cosetRep_def, cosetRep_def, ← hv2_rep, ← hw2_rep, mul_add, add_dotProduct,
      dotProduct_add, dotProduct_add, hsum_yy, hsum_yx, hsum_xy, hsum_xx, add_zero, add_zero]
  rw [schurCode_le_iff]
  intro u hu v hv
  rw [Submodule.mem_euclideanDual]
  intro w hw
  have hu_rep := congrArg Subtype.val (bx.sum_repr ⟨u, hu⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul] at hu_rep
  rw [dotProduct_comm, ← hu_rep, Finset.sum_mul, sum_dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_mul_assoc, smul_dotProduct, smul_eq_mul, htrilin i v w hv hw, mul_zero]

end Lemma21AndCorollary22

section Counterexample

/-- Vector $y_1 \in \mathbb{F}_2^{36}$ from Example 16. -/
def ceY₁ : Fin 36 → ZMod 2 :=
  ![0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0,
    1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0,
    1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- Generator $x_1 \in \mathbb{F}_2^{36}$ from Example 16. -/
def ceX₁ : Fin 36 → ZMod 2 :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
    0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]

/-- Generator $x_2 \in \mathbb{F}_2^{36}$ from Example 16. -/
def ceX₂ : Fin 36 → ZMod 2 :=
  ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1,
    1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0,
    1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]

/-- Generator $x_3 \in \mathbb{F}_2^{36}$ from Example 16. -/
def ceX₃ : Fin 36 → ZMod 2 :=
  ![1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1,
    0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0,
    1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0]

/-- Generator $x_4 \in \mathbb{F}_2^{36}$ from Example 16. -/
def ceX₄ : Fin 36 → ZMod 2 :=
  ![1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
    1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1,
    0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]

/-- Generator $x_5 \in \mathbb{F}_2^{36}$ from Example 16. -/
def ceX₅ : Fin 36 → ZMod 2 :=
  ![1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma ceY₁_def : ceY₁ =
    ![0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0,
      1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0,
      1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] := by rfl

lemma ceX₁_def : ceX₁ =
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
      0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
      0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] := by rfl

lemma ceX₂_def : ceX₂ =
    ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1,
      1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0,
      1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] := by rfl

lemma ceX₃_def : ceX₃ =
    ![1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1,
      0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0,
      1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0] := by rfl

lemma ceX₄_def : ceX₄ =
    ![1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
      1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1,
      0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1] := by rfl

lemma ceX₅_def : ceX₅ =
    ![1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl

/-- Code $C_2 = \langle x_1, x_2, x_3, x_4, x_5 \rangle$ of Example 16. -/
def ceC₂ : LinearCode (ZMod 2) (Fin 36) :=
  Submodule.span (ZMod 2) {ceX₁, ceX₂, ceX₃, ceX₄, ceX₅}

/-- Code $C_1 = \langle x_1, x_2, x_3, x_4, x_5, y_1 \rangle$ of Example 16. -/
def ceC₁ : LinearCode (ZMod 2) (Fin 36) :=
  Submodule.span (ZMod 2) {ceX₁, ceX₂, ceX₃, ceX₄, ceX₅, ceY₁}

lemma ceC₂_def : ceC₂ = Submodule.span (ZMod 2) {ceX₁, ceX₂, ceX₃, ceX₄, ceX₅} := by rfl

lemma ceC₁_def : ceC₁ = Submodule.span (ZMod 2) {ceX₁, ceX₂, ceX₃, ceX₄, ceX₅, ceY₁} := by rfl

/-- Inclusion $C_2 \le C_1$ for the counterexample pair. -/
theorem ceC₂_le_ceC₁ : ceC₂ ≤ ceC₁ :=
  Submodule.span_mono (by simp [Set.subset_def])

private def ceGen : Fin 6 → (Fin 36 → ZMod 2) := ![ceX₁, ceX₂, ceX₃, ceX₄, ceX₅, ceY₁]

private def ceMask : Fin 6 → ℕ :=
  ![0x030fc03ff, 0x0c33c3c3f, 0x30f0ccccf, 0xc0ccd5557, 0x00003fff9, 0x5555414d8]

private def ceVecOfMask (m : ℕ) : Fin 36 → ZMod 2 :=
  fun i ↦ if m.testBit i.1 then 1 else 0

private lemma ceGen_eq_mask (a : Fin 6) : ceGen a = ceVecOfMask (ceMask a) := by
  fin_cases a <;> funext i <;> fin_cases i <;> rfl

private lemma ceVecOfMask_mul (m₁ m₂ : ℕ) :
    ceVecOfMask m₁ * ceVecOfMask m₂ = ceVecOfMask (m₁ &&& m₂) := by
  funext i
  simp only [Pi.mul_apply, ceVecOfMask, Nat.testBit_and]
  cases m₁.testBit i.1 <;> cases m₂.testBit i.1 <;> decide

private lemma ceVecOfMask_add (m₁ m₂ : ℕ) :
    ceVecOfMask m₁ + ceVecOfMask m₂ = ceVecOfMask (m₁ ^^^ m₂) := by
  funext i
  simp only [Pi.add_apply, ceVecOfMask, Nat.testBit_xor]
  cases m₁.testBit i.1 <;> cases m₂.testBit i.1 <;> decide

private def maskWeight36 (m : ℕ) : ℕ :=
  (List.range 36).countP (fun k ↦ m.testBit k)

private lemma hammingNorm_ceVecOfMask (m : ℕ) :
    hammingNorm (ceVecOfMask m) = maskWeight36 m := by
  rw [hammingNorm, maskWeight36]
  have h1 : (Finset.univ.filter fun i : Fin 36 ↦ ceVecOfMask m i ≠ 0) =
      Finset.univ.filter fun i : Fin 36 ↦ m.testBit i.1 = true := by
    ext i; cases h : m.testBit i.1 <;> simp [ceVecOfMask, h]
  rw [h1, ← Finset.card_map Fin.valEmbedding]
  have h2 : (Finset.univ.filter fun i : Fin 36 ↦ m.testBit i.1 = true).map Fin.valEmbedding =
      (Finset.range 36).filter (fun k ↦ m.testBit k = true) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
    · rintro ⟨hk, hbit⟩; exact ⟨⟨k, hk⟩, hbit, rfl⟩
  rw [h2, ← List.toFinset_range, ← List.toFinset_filter,
    List.toFinset_card_of_nodup (List.nodup_range.filter _), List.countP_eq_length_filter]

private lemma ceGen_triple_dot (i : Fin 5) (j k : Fin 6) :
    (ceGen i.castSucc * ceGen j) ⬝ᵥ ceGen k = 0 := by
  rw [dotProduct_eq_hammingNorm_mul, ceGen_eq_mask, ceGen_eq_mask, ceGen_eq_mask,
    ceVecOfMask_mul, ceVecOfMask_mul, hammingNorm_ceVecOfMask]
  have h : ∀ (a : Fin 5) (b c : Fin 6),
      (maskWeight36 (ceMask a.castSucc &&& ceMask b &&& ceMask c) : ZMod 2) = 0 := by
    decide
  exact h i j k

/-- Verification that $C_2 * C_1 \le C_1^{\perp}$ for the counterexample pair. -/
theorem schurCode_ceC₂_ceC₁_le_euclideanDual : schurCode ceC₂ ceC₁ ≤ ceC₁.euclideanDual := by
  have hS2 : ({ceX₁, ceX₂, ceX₃, ceX₄, ceX₅} : Set (Fin 36 → ZMod 2)) =
      Set.range (fun i : Fin 5 ↦ ceGen i.castSucc) := by
    ext v
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [ceGen]
  have hS1 : ({ceX₁, ceX₂, ceX₃, ceX₄, ceX₅, ceY₁} : Set (Fin 36 → ZMod 2)) =
      Set.range ceGen := by
    ext v
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [ceGen]
  have hC₂ : ceC₂ = Submodule.span (ZMod 2) (Set.range fun i : Fin 5 ↦ ceGen i.castSucc) := by
    rw [ceC₂_def, hS2]
  have hC₁ : ceC₁ = Submodule.span (ZMod 2) (Set.range ceGen) := by
    rw [ceC₁_def, hS1]
  have h1 : ∀ u ∈ ceC₂, ∀ (j k : Fin 6), (u * ceGen j) ⬝ᵥ ceGen k = 0 := by
    intro u hu; rw [hC₂] at hu
    induction hu using Submodule.span_induction with
    | mem _ h => rcases h with ⟨i, rfl⟩; exact fun j k ↦ ceGen_triple_dot i j k
    | zero => intro _ _; simp
    | add a b _ _ ha hb =>
      intro j k; rw [add_mul, add_dotProduct, ha j k, hb j k, add_zero]
    | smul c a _ ha =>
      intro j k; rw [smul_mul_assoc, smul_dotProduct, smul_eq_mul, ha j k, mul_zero]
  have h2 : ∀ u ∈ ceC₂, ∀ v ∈ ceC₁, ∀ k : Fin 6, (u * v) ⬝ᵥ ceGen k = 0 := by
    intro u hu v hv; rw [hC₁] at hv
    induction hv using Submodule.span_induction with
    | mem _ h => rcases h with ⟨j, rfl⟩; exact fun k ↦ h1 u hu j k
    | zero => intro _; simp
    | add a b _ _ ha hb => intro k; rw [mul_add, add_dotProduct, ha k, hb k, add_zero]
    | smul c a _ ha => intro k; rw [mul_smul_comm, smul_dotProduct, smul_eq_mul, ha k, mul_zero]
  rw [schurCode_le_iff]
  intro u hu v hv
  rw [Submodule.mem_euclideanDual]
  intro w hw
  rw [dotProduct_comm]
  rw [hC₁] at hw
  induction hw using Submodule.span_induction with
  | mem _ h => rcases h with ⟨k, rfl⟩; exact h2 u hu v hv k
  | zero => simp
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul c a _ ha => rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]

/-- Structural identity $x_5 * y_1 = (x_1 * x_3) \oplus (x_2 * x_4)$
in Example 16. -/
theorem ce_x5_mul_y1_eq : ceX₅ * ceY₁ = ceX₁ * ceX₃ + ceX₂ * ceX₄ := by
  change ceGen 4 * ceGen 5 = ceGen 0 * ceGen 2 + ceGen 1 * ceGen 3
  rw [ceGen_eq_mask, ceGen_eq_mask, ceGen_eq_mask, ceGen_eq_mask, ceGen_eq_mask, ceGen_eq_mask,
    ceVecOfMask_mul, ceVecOfMask_mul, ceVecOfMask_mul, ceVecOfMask_add]
  congr 1

/-- Hamming weight identity $w_H(x_1 * x_2 * x_3 * x_4) = 5$ (Eq. (15)). -/
theorem hammingNorm_ce_prod_eq_five : hammingNorm (ceX₁ * ceX₂ * ceX₃ * ceX₄) = 5 := by
  change hammingNorm (ceGen 0 * ceGen 1 * ceGen 2 * ceGen 3) = 5
  rw [ceGen_eq_mask, ceGen_eq_mask, ceGen_eq_mask, ceGen_eq_mask,
    ceVecOfMask_mul, ceVecOfMask_mul, ceVecOfMask_mul, hammingNorm_ceVecOfMask]
  decide

/-- Negative resolution of Jain–Albert's open question (Example 16): despite
satisfying $C_2 \le C_1$ and $C_2 * C_1 \le C_1^{\perp}$, no pair $(s_X, s_Z)$ makes
$\mathrm{CSS}(C_1, C_2, s_X, s_Z)$ a CSS-T code. -/
theorem ex_counterexample_not_cssT :
    ∀ sX sZ : Fin 36 → ZMod 2, ¬ IsCSST ceC₁ ceC₂ sX sZ := by
  intro sX sZ hT
  obtain ⟨_, h2, _, h4, _, _⟩ := cssT_necessity_conditions ceC₂_le_ceC₁ hT
  have hx1 : ceX₁ ∈ ceC₂ := Submodule.subset_span (by simp)
  have hx2 : ceX₂ ∈ ceC₂ := Submodule.subset_span (by simp)
  have hx3 : ceX₃ ∈ ceC₂ := Submodule.subset_span (by simp)
  have hx4 : ceX₄ ∈ ceC₂ := Submodule.subset_span (by simp)
  have hx5 : ceX₅ ∈ ceC₂ := Submodule.subset_span (by simp)
  have hy1 : ceY₁ ∈ ceC₁ := Submodule.subset_span (by simp)
  have h5y := h4 ceX₅ hx5 ceY₁ hy1
  have h13 := h2 ceX₁ hx1 ceX₃ hx3
  have h24 := h2 ceX₂ hx2 ceX₄ hx4
  have hmul : (ceX₁ * ceX₃) * (ceX₂ * ceX₄) = ceX₁ * ceX₂ * ceX₃ * ceX₄ := by ring
  have hw1 : (hammingNorm (ceX₅ * ceY₁) : ZMod 4) =
      (hammingNorm (ceX₁ * ceX₃) : ZMod 4) + (hammingNorm (ceX₂ * ceX₄) : ZMod 4) -
        2 * (hammingNorm (ceX₁ * ceX₂ * ceX₃ * ceX₄) : ZMod 4) := by
    rw [ce_x5_mul_y1_eq, zmod4_hammingNorm_add, hmul]
  have hw2 : 2 * (hammingNorm (ceX₅ * ceY₁ * sZ) : ZMod 4) =
      2 * (hammingNorm (ceX₁ * ceX₃ * sZ) : ZMod 4) +
        2 * (hammingNorm (ceX₂ * ceX₄ * sZ) : ZMod 4) := by
    rw [ce_x5_mul_y1_eq, add_mul, zmod4_hammingNorm_add (ceX₁ * ceX₃ * sZ) (ceX₂ * ceX₄ * sZ)]
    have h40 : (2 * (2 * (hammingNorm ((ceX₁ * ceX₃ * sZ) * (ceX₂ * ceX₄ * sZ)) : ZMod 4))) =
        0 := by
      rw [← mul_assoc, show (2 * 2 : ZMod 4) = 0 by decide, zero_mul]
    linear_combination -h40
  have hcontra : -(2 : ZMod 4) * (hammingNorm (ceX₁ * ceX₂ * ceX₃ * ceX₄) : ZMod 4) = 0 := by
    linear_combination h5y - hw1 + hw2 - h13 - h24
  rw [hammingNorm_ce_prod_eq_five] at hcontra
  exact (by decide : -(2 : ZMod 4) * (5 : ZMod 4) ≠ 0) hcontra

end Counterexample

end Papers.arxiv_2601_08568

