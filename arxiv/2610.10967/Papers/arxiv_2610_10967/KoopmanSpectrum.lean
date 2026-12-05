module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingying Zhu, Serge Richard, "Elementary
   cellular automata: spectral properties of Koopman operator for finite periodic realizations",
   arXiv:2610.10967, https://arxiv.org/abs/2610.10967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2610_10967.Basic
public import Papers.arxiv_2610_10967.KoopmanOperator
public import Papers.arxiv_2610_10967.TransitionNetwork
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Koopman Spectral Characterization, Polar Angles, and Unitarity Equivalence

Formalizes Section 2.3 (spectral consequences), Section 3 (Remark 3.1), Section 4.1 (prime-size
root multiplicities), and Section 4.2 (unitarity/isometry equivalence) of Zhu and Richard
(`arXiv:2610.10967`).

## Main declarations

- `Papers.«arxiv-2610.10967».hasEigenvalue_exp_two_pi_I_div_of_mem_cycleLengthSpectrum`,
  `Papers.«arxiv-2610.10967».hasEigenvalue_zero_of_gardenOfEden_or_transient`:
  Proposition 2.2 (`\label{prop_spectrum}`).
- `Papers.«arxiv-2610.10967».natDegree_charpoly_koopmanOp`,
  `Papers.«arxiv-2610.10967».rootMultiplicity_zero_charpoly_koopmanOp`,
  `Papers.«arxiv-2610.10967».rootMultiplicity_one_charpoly_koopmanOp`,
  `Papers.«arxiv-2610.10967».finrank_eigenspace_one`,
  `Papers.«arxiv-2610.10967».spectrum_koopmanCLM_subset_unitCircle_or_zero`:
  Algebraic and geometric multiplicities (`0`, `1`, total `2^n`), and unit-circle-or-zero
  eigenvalue characterization.
- `Papers.«arxiv-2610.10967».charpoly_koopmanRealization_of_ruleEquiv`,
  `Papers.«arxiv-2610.10967».spectrum_koopmanRealization_of_ruleEquiv`: Invariance of the
  Koopman spectrum across ECA symmetry clusters.
- `Papers.«arxiv-2610.10967».eca74_n4_charpoly`, `Papers.«arxiv-2610.10967».eca74_n4_spectrum`:
  Complete spectral verification of Example 2.3 (`\label{Ex_2}`, ECA 74 for `n = 4`).
- `Papers.«arxiv-2610.10967».existsUnique_angle_Ioc_two_pi`: Unique polar angle `θ ∈ (0, 2π]`
  for unimodular eigenvalues (Remark 3.1).
- `Papers.«arxiv-2610.10967».rootMultiplicity_exp_two_pi_I_div_prime_of_dvd`,
  `Papers.«arxiv-2610.10967».pow_prime_eq_one_of_mem_spectrum_of_dvd`: Uniform multiplicity
  of nontrivial `p`-th roots of unity when every cycle length divides prime `p` (Section 4.1).
- `Papers.«arxiv-2610.10967».isometry_koopmanCLM_iff_bijective`,
  `Papers.«arxiv-2610.10967».koopmanCLM_mem_unitary_iff_bijective`,
  `Papers.«arxiv-2610.10967».unitary_koopmanRealization_iff_bijective`,
  `Papers.«arxiv-2610.10967».zero_notMem_spectrum_iff_bijective`,
  `Papers.«arxiv-2610.10967».mem_unitary_iff_zero_notMem_spectrum`: Equivalence of isometry,
  unitarity, absence of `0` from the spectrum, and bijectivity (Section 4.2).

## Source correspondence

- `ECA.tex`, Section 2.3 (`\label{prop_spectrum}`, `\label{Ex_2}`),
  Section 3 (Remark 3.1), Section 4.1, and Section 4.2 (`\label{sec_unitary}`).
-/

public section

namespace Papers.arxiv_2610_10967

open Function Dynamics Polynomial

/-! ### Proposition 2.2 and Spectral Multiplicities -/

theorem hasEigenvalue_koopmanOp_iff_mem_spectrum {α : Type*} [Fintype α] (T : α → α) (z : ℂ) :
    Module.End.HasEigenvalue (koopmanOp T) z ↔ z ∈ spectrum ℂ (koopmanCLM T) := by
  have hclm : koopmanCLM T = Module.End.toContinuousLinearMap (EuclideanSpace ℂ α) (koopmanOp T) :=
    rfl
  rw [hclm, AlgEquiv.spectrum_eq, Module.End.hasEigenvalue_iff_mem_spectrum]

theorem mem_spectrum_koopmanCLM_iff_isRoot_charpoly {α : Type*} [Fintype α]
    (T : α → α) (z : ℂ) :
    z ∈ spectrum ℂ (koopmanCLM T) ↔ (koopmanOp T).charpoly.IsRoot z := by
  rw [← hasEigenvalue_koopmanOp_iff_mem_spectrum, Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.mem_spectrum_iff_isRoot_charpoly]

/-- The characteristic polynomial of `K_T` has degree `Fintype.card α` (hence `2^n` eigenvalues
counted with algebraic multiplicity for `K_{R_n}`). -/
theorem natDegree_charpoly_koopmanOp {α : Type*} [Fintype α] (T : α → α) :
    (koopmanOp T).charpoly.natDegree = Fintype.card α := by
  classical
  rw [← LinearMap.charpoly_toMatrix (koopmanOp T) (EuclideanSpace.basisFun α ℂ).toBasis,
    Matrix.charpoly_natDegree_eq_dim]

/-- Proposition 2.2 (1): For any cycle length `m ∈ Γ_T` and any `k : ℤ`, `e^{2π i k / m}` is an
eigenvalue of `K_T`. -/
theorem hasEigenvalue_exp_two_pi_I_div_of_mem_cycleLengthSpectrum {α : Type*} [Fintype α]
    (T : α → α) {m : ℕ} (hm : m ∈ cycleLengthSpectrum T) (k : ℤ) :
    Module.End.HasEigenvalue (koopmanOp T)
      (Complex.exp (2 * Real.pi * Complex.I * k / m)) ∧
    Complex.exp (2 * Real.pi * Complex.I * k / m) ∈ spectrum ℂ (koopmanCLM T) := by
  rw [hasEigenvalue_koopmanOp_iff_mem_spectrum, and_self,
    mem_spectrum_koopmanCLM_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_koopmanOp]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero]
  right
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hm
  rw [hs, Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, mul_eq_zero]
  left
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    sub_eq_zero]
  have hm_pos : 1 ≤ m := mem_cycleLengthSpectrum_pos T hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_nat_mul]
  have harg : (m : ℂ) * (2 * Real.pi * Complex.I * k / m) = k * (2 * Real.pi * Complex.I) := by
    field_simp [hm_ne]
  rw [harg]
  exact Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩

/-- Proposition 2.2 (2): Any Garden of Eden or transient state yields the eigenvalue `0` of
`K_T`. -/
theorem hasEigenvalue_zero_of_gardenOfEden_or_transient {α : Type*} [Fintype α]
    (T : α → α) {u : α} (hu : IsGardenOfEden T u ∨ IsTransientVertex T u) :
    Module.End.HasEigenvalue (koopmanOp T) 0 ∧ (0 : ℂ) ∈ spectrum ℂ (koopmanCLM T) := by
  rw [hasEigenvalue_koopmanOp_iff_mem_spectrum, and_self,
    mem_spectrum_koopmanCLM_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_koopmanOp]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero]
  left
  have hnotper : u ∉ Function.periodicPts T :=
    (notMem_periodicPts_iff_gardenOfEden_or_transient T u).mpr hu
  have hpos : 0 < (@Finset.filter _ (fun x : α ↦ x ∉ Function.periodicPts T)
      (Classical.decPred _) Finset.univ).card :=
    Finset.card_pos.mpr ⟨u, by simp [hnotper]⟩
  exact zero_pow (Nat.ne_of_gt hpos)

/-- The algebraic multiplicity of `0` as an eigenvalue of `K_T` equals the number of non-periodic
(Garden of Eden and transient) states. -/
theorem rootMultiplicity_zero_charpoly_koopmanOp {α : Type*} [Fintype α] (T : α → α) :
    (koopmanOp T).charpoly.rootMultiplicity 0 =
      (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
        (Classical.decPred _) Finset.univ).card := by
  rw [charpoly_koopmanOp]
  set c := (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
    (Classical.decPred _) Finset.univ).card
  set Q := ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod
  have hQ0 : Q.eval 0 ≠ 0 := by
    intro h0
    have hprod : ((cycleLengthSpectrum T).map fun m : ℕ ↦ (0 : ℂ) ^ m - 1).prod = 0 := by
      simpa [Q, Polynomial.eval_multiset_prod, Multiset.map_map] using h0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨m, hm, hm0⟩ := hprod
    have hm_pos : 1 ≤ m := mem_cycleLengthSpectrum_pos T hm
    rw [zero_pow (by omega), zero_sub, neg_eq_zero] at hm0
    exact one_ne_zero hm0
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ0 (by simp [h])
  have hX_ne : (Polynomial.X : Polynomial ℂ) ^ c ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hX_mult : ((Polynomial.X : Polynomial ℂ) ^ c).rootMultiplicity 0 = c := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) c
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hX_ne hQ_ne), hX_mult,
    Polynomial.rootMultiplicity_eq_zero hQ0, add_zero]

private lemma rootMultiplicity_one_X_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X : Polynomial ℂ) ^ m - 1).rootMultiplicity 1 = 1 := by
  have hfac : (Polynomial.X : Polynomial ℂ) ^ m - 1 =
      (Polynomial.X - Polynomial.C 1) * ∑ i ∈ Finset.range m, Polynomial.X ^ i := by
    rw [Polynomial.C_1, mul_comm]
    simpa using (geom_sum₂_mul (Polynomial.X : Polynomial ℂ) 1 m).symm
  have hsum_eval : (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℂ) ^ i).eval 1 ≠ 0 := by
    change Polynomial.evalRingHom (1 : ℂ) (∑ i ∈ Finset.range m, Polynomial.X ^ i) ≠ 0
    rw [map_sum]
    simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hsum_ne : (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℂ) ^ i) ≠ 0 :=
    fun h ↦ hsum_eval (by simp [h])
  rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hsum_ne),
    Polynomial.rootMultiplicity_X_sub_C_self (x := (1 : ℂ)),
    Polynomial.rootMultiplicity_eq_zero hsum_eval, add_zero]

/-- The algebraic multiplicity of `1` as an eigenvalue of `K_T` equals the number of connected
components `|Γ_T|` of the state transition network. -/
theorem rootMultiplicity_one_charpoly_koopmanOp {α : Type*} [Finite α] (T : α → α) :
    (koopmanOp T).charpoly.rootMultiplicity 1 = (cycleLengthSpectrum T).card := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [charpoly_koopmanOp]
  set c := (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
    (Classical.decPred _) Finset.univ).card
  set Q := ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hprod :
        ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod =
          0 := h0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨m, hm, hm0⟩ := hprod
    have hm_pos : 1 ≤ m := mem_cycleLengthSpectrum_pos T hm
    have hev := congrArg (Polynomial.eval (0 : ℂ)) hm0
    simp [zero_pow (by omega : m ≠ 0)] at hev
  have hXc_ne : (Polynomial.X : Polynomial ℂ) ^ c ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hXc_mult : ((Polynomial.X : Polynomial ℂ) ^ c).rootMultiplicity 1 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hXc_ne hQ_ne), hXc_mult, zero_add]
  have hgen : ∀ s : Multiset ℕ, (∀ m ∈ s, 1 ≤ m) →
      ((s.map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod).rootMultiplicity 1 =
      s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons m s ih =>
      intro hs
      have hm1 : 1 ≤ m := hs m (Multiset.mem_cons_self m s)
      have hs1 : ∀ k ∈ s, 1 ≤ k := fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk)
      have hpm_ne : ((Polynomial.X : Polynomial ℂ) ^ m - 1) ≠ 0 := by
        intro h; have hev := congrArg (Polynomial.eval (0 : ℂ)) h
        simp [zero_pow (by omega : m ≠ 0)] at hev
      have hps_ne : ((s.map fun k : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ k - 1).prod) ≠ 0 := by
        intro h; rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
        obtain ⟨k, hk, hk0⟩ := h; have hk1 := hs1 k hk
        have hev := congrArg (Polynomial.eval (0 : ℂ)) hk0
        simp [zero_pow (by omega : k ≠ 0)] at hev
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hpm_ne hps_ne),
        rootMultiplicity_one_X_pow_sub_one hm1, ih hs1, add_comm]
  exact hgen (cycleLengthSpectrum T) fun m hm ↦ mem_cycleLengthSpectrum_pos T hm

/-- The geometric multiplicity of eigenvalue `1` for `K_T` also equals the number of connected
components `|Γ_T|` of the state transition network (functions invariant under `T` are precisely
those constant on each component). -/
theorem finrank_eigenspace_one {α : Type*} [Finite α] (T : α → α) :
    Module.finrank ℂ (Module.End.eigenspace (koopmanOp T) 1) = (cycleLengthSpectrum T).card := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  have hinv_iff : ∀ f : EuclideanSpace ℂ α,
      f ∈ Module.End.eigenspace (koopmanOp T) 1 ↔ ∀ u : α, f.ofLp (T u) = f.ofLp u := by
    intro f
    rw [Module.End.mem_eigenspace_iff, one_smul]
    constructor
    · intro hf u
      have hu := congrArg (fun g : EuclideanSpace ℂ α ↦ g.ofLp u) hf
      simpa using hu
    · intro hf
      ext u
      exact hf u
  have hrel_eq : ∀ f : EuclideanSpace ℂ α, (∀ u : α, f.ofLp (T u) = f.ofLp u) →
      ∀ u v : α, FuncGraphRel T u v → f.ofLp u = f.ofLp v := by
    intro f hf u v ⟨m, n, hmn⟩
    have hiter : ∀ (k : ℕ) (x : α), f.ofLp ((T^[k]) x) = f.ofLp x := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro x; rw [Function.iterate_succ_apply', hf, ih]
    rw [← hiter m u, hmn, hiter n v]
  let e : Module.End.eigenspace (koopmanOp T) 1 ≃ₗ[ℂ] (Quotient (funcGraphSetoid T) → ℂ) :=
    { toFun := fun f ↦ Quotient.lift (fun u ↦ f.1.ofLp u) (hrel_eq f.1 ((hinv_iff f.1).mp f.2))
      map_add' := fun f g ↦ by ext q; refine Quotient.inductionOn q fun u ↦ rfl
      map_smul' := fun c f ↦ by ext q; refine Quotient.inductionOn q fun u ↦ rfl
      invFun := fun g ↦
        ⟨WithLp.toLp 2 fun u ↦ g (Quotient.mk (funcGraphSetoid T) u),
         (hinv_iff _).mpr fun u ↦ congrArg g (Quotient.sound ⟨0, 1, rfl⟩)⟩
      left_inv := fun f ↦ Subtype.ext (by ext u; rfl)
      right_inv := fun g ↦ by ext q; refine Quotient.inductionOn q fun u ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, card_cycleLengthSpectrum]

/-- Every eigenvalue of `K_T` is either `0` or lies on the unit circle `{z ∈ ℂ | ‖z‖ = 1}`. -/
theorem spectrum_koopmanCLM_subset_unitCircle_or_zero {α : Type*} [Fintype α]
    (T : α → α) {z : ℂ} (hz : z ∈ spectrum ℂ (koopmanCLM T)) :
    z = 0 ∨ ‖z‖ = 1 := by
  rw [mem_spectrum_koopmanCLM_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_koopmanOp] at hz
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero] at hz
  rcases hz with h0 | hprod
  · exact Or.inl (eq_zero_of_pow_eq_zero h0)
  · right
    have hprod' : ((cycleLengthSpectrum T).map fun m : ℕ ↦ z ^ m - 1).prod = 0 := by
      simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using hprod
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod'
    obtain ⟨m, hm, hzm⟩ := hprod'
    have hm_pos : 1 ≤ m := mem_cycleLengthSpectrum_pos T hm
    rw [sub_eq_zero] at hzm
    have hnorm_pow : ‖z‖ ^ m = 1 := by rw [← norm_pow, hzm, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hnorm_pow

private lemma card_notMem_periodicPts_eq {α : Type*} [Fintype α] (T : α → α) :
    (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
      (Classical.decPred _) Finset.univ).card =
    Fintype.card α - (cycleLengthSpectrum T).sum := by
  classical
  have hsum := sum_cycleLengthSpectrum T
  simp only [Fintype.card_subtype] at hsum
  have hcompl :
      (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
        (Classical.decPred _) Finset.univ) =
      (Finset.univ.filter fun u : α ↦ u ∈ Function.periodicPts T)ᶜ := by
    ext u; simp
  rw [hcompl, Finset.card_compl, hsum]

/-- Equivalent ECA rules in the same symmetry cluster have identical Koopman characteristic
polynomials. -/
theorem charpoly_koopmanRealization_of_ruleEquiv {n : ℕ} [NeZero n] {w₁ w₂ : Fin 256}
    (h : RuleEquiv w₁ w₂) :
    (koopmanRealization (wolframRule w₂) (n := n)).toLinearMap.charpoly =
      (koopmanRealization (wolframRule w₁) (n := n)).toLinearMap.charpoly := by
  simp only [koopmanRealization_def, toLinearMap_koopmanCLM, charpoly_koopmanOp,
    card_notMem_periodicPts_eq]
  rw [cycleLengthSpectrum_globalRule_of_ruleEquiv (n := n) h]

/-- Equivalent ECA rules in the same symmetry cluster have identical Koopman spectra. -/
theorem spectrum_koopmanRealization_of_ruleEquiv {n : ℕ} [NeZero n] {w₁ w₂ : Fin 256}
    (h : RuleEquiv w₁ w₂) :
    spectrum ℂ (koopmanRealization (wolframRule w₂) (n := n)) =
      spectrum ℂ (koopmanRealization (wolframRule w₁) (n := n)) := by
  ext z
  simp only [koopmanRealization_def, mem_spectrum_koopmanCLM_iff_isRoot_charpoly,
    Polynomial.IsRoot]
  have hcp := charpoly_koopmanRealization_of_ruleEquiv (n := n) h
  simp only [koopmanRealization_def, toLinearMap_koopmanCLM] at hcp
  rw [hcp]

/-! ### Example 2.3: Spectrum of `K_{74_4}` -/

/-- Characteristic polynomial of `K_{74_4}`: `X^11 (X - 1) (X^4 - 1)`. -/
theorem eca74_n4_charpoly :
    (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly =
      Polynomial.X ^ 11 * (Polynomial.X - 1) * (Polynomial.X ^ 4 - 1) := by
  simp only [koopmanRealization_def, toLinearMap_koopmanCLM, charpoly_koopmanOp,
    card_notMem_periodicPts_eq, eca74_n4_cycleLengthSpectrum, card_state]
  norm_num [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, mul_assoc]

private lemma eca74_n4_charpoly_factored :
    (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly =
      Polynomial.X ^ 11 * (Polynomial.X - 1) ^ 2 *
        (Polynomial.X - Polynomial.C (-1)) *
        (Polynomial.X - Polynomial.C Complex.I) *
        (Polynomial.X - Polynomial.C (-Complex.I)) := by
  rw [eca74_n4_charpoly]
  have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  calc Polynomial.X ^ 11 * (Polynomial.X - 1) * (Polynomial.X ^ 4 - 1)
      = Polynomial.X ^ 11 * (Polynomial.X - 1) *
          ((Polynomial.X - 1) * (Polynomial.X + 1) *
            (Polynomial.X ^ 2 - Polynomial.C Complex.I ^ 2)) := by rw [hI2]; ring
    _ = Polynomial.X ^ 11 * (Polynomial.X - 1) ^ 2 *
          (Polynomial.X - Polynomial.C (-1)) *
          (Polynomial.X - Polynomial.C Complex.I) *
          (Polynomial.X - Polynomial.C (-Complex.I)) := by simp only [map_neg, map_one]; ring

private lemma eca74_n4_rootMultiplicity_of_ne {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly.rootMultiplicity z =
      (if z = -1 then 1 else 0) + (if z = Complex.I then 1 else 0) +
        (if z = -Complex.I then 1 else 0) := by
  have hfac := eca74_n4_charpoly_factored
  have hcp_ne : (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)))
      (Polynomial.X_sub_C_ne_zero (-1)))
      (Polynomial.X_sub_C_ne_zero Complex.I))
      (Polynomial.X_sub_C_ne_zero (-Complex.I))
  rw [hfac] at hcp_ne ⊢
  simp only [Polynomial.rootMultiplicity_mul hcp_ne,
    Polynomial.rootMultiplicity_mul (left_ne_zero_of_mul hcp_ne),
    Polynomial.rootMultiplicity_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hcp_ne)),
    Polynomial.rootMultiplicity_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hcp_ne))),
    Polynomial.rootMultiplicity_X_sub_C]
  have h0 : ((Polynomial.X : Polynomial ℂ) ^ 11).rootMultiplicity z = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [hz0])
  have h1 : ((Polynomial.X - 1 : Polynomial ℂ) ^ 2).rootMultiplicity z = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [sub_eq_zero, hz1])
  rw [h0, h1, zero_add, zero_add]

/-- Spectrum and algebraic multiplicities of `K_{74_4}` (Example 2.3):
`σ(K_{74_4}) = {0, 1, i, -1, -i}` with multiplicities `11, 2, 1, 1, 1`. -/
theorem eca74_n4_spectrum :
    spectrum ℂ (koopmanRealization (wolframRule 74) (n := 4)) =
      {0, 1, Complex.I, -1, -Complex.I} ∧
    (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly.rootMultiplicity 0 = 11 ∧
    (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly.rootMultiplicity 1 = 2 ∧
    (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly.rootMultiplicity
      Complex.I = 1 ∧
    (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly.rootMultiplicity (-1) = 1 ∧
    (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly.rootMultiplicity
      (-Complex.I) = 1 := by
  have hfac := eca74_n4_charpoly_factored
  have hspec_set : spectrum ℂ (koopmanRealization (wolframRule 74) (n := 4)) =
      {0, 1, Complex.I, -1, -Complex.I} := by
    ext z
    rw [koopmanRealization_def, mem_spectrum_koopmanCLM_iff_isRoot_charpoly, Polynomial.IsRoot]
    change (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly.eval z = 0 ↔ _
    rw [hfac]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff', ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, and_true, sub_eq_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hm0 :
      (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly.rootMultiplicity 0 =
        11 := by
    have hrm := congrArg (Polynomial.rootMultiplicity (0 : ℂ)) eca74_n4_charpoly
    have hne1 : ((Polynomial.X - 1) * (Polynomial.X ^ 4 - 1 : Polynomial ℂ)).eval 0 ≠ 0 := by simp
    have hne2 : ((Polynomial.X - 1) * (Polynomial.X ^ 4 - 1 : Polynomial ℂ)) ≠ 0 :=
      fun h0 ↦ hne1 (by simp [h0])
    have hx11 : ((Polynomial.X : Polynomial ℂ) ^ 11).rootMultiplicity 0 = 11 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) 11
    rw [mul_assoc,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hne2),
      hx11, Polynomial.rootMultiplicity_eq_zero hne1, add_zero] at hrm
    exact hrm
  have hm1 :
      (koopmanRealization (wolframRule 74) (n := 4)).toLinearMap.charpoly.rootMultiplicity 1 =
        2 := by
    have h := rootMultiplicity_one_charpoly_koopmanOp (globalRule (wolframRule 74) (n := 4))
    rw [eca74_n4_cycleLengthSpectrum] at h
    simpa [koopmanRealization_def, toLinearMap_koopmanCLM] using h
  have hI_ne_0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI_ne_1 : Complex.I ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this
  have hI_ne_m1 : Complex.I ≠ (-1 : ℂ) := fun h ↦ by have := congrArg Complex.re h; simp at this
  have hI_ne_nI : Complex.I ≠ -Complex.I := fun h ↦ by
    have := congrArg Complex.im h; simp at this; norm_num at this
  have hm1_ne_0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hm1_ne_1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hm1_ne_nI : (-1 : ℂ) ≠ -Complex.I := fun h ↦ by have := congrArg Complex.re h; simp at this
  have hnI_ne_0 : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hnI_ne_1 : -Complex.I ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this
  have hmI := eca74_n4_rootMultiplicity_of_ne hI_ne_0 hI_ne_1
  have hmm1 := eca74_n4_rootMultiplicity_of_ne hm1_ne_0 hm1_ne_1
  have hmnI := eca74_n4_rootMultiplicity_of_ne hnI_ne_0 hnI_ne_1
  simp only [hI_ne_m1, hI_ne_nI, hm1_ne_nI, hI_ne_m1.symm, hm1_ne_nI.symm, hI_ne_nI.symm,
    ↓reduceIte, add_zero, zero_add] at hmI hmm1 hmnI
  exact ⟨hspec_set, hm0, hm1, hmI, hmm1, hmnI⟩

/-! ### Remark 3.1: Unique Polar Angle in `(0, 2π]` -/

/-- Remark 3.1: Every complex number `z` on the unit circle (`‖z‖ = 1`) admits a unique argument
`θ ∈ (0, 2π]` such that `z = e^{i θ}`, with `z = 1 ↔ θ = 2π` and `z = -1 ↔ θ = π`. -/
theorem existsUnique_angle_Ioc_two_pi {z : ℂ} (hz : ‖z‖ = 1) :
    (∃! θ : ℝ, θ ∈ Set.Ioc 0 (2 * Real.pi) ∧ Complex.exp (θ * Complex.I) = z) ∧
    (∀ θ : ℝ, θ ∈ Set.Ioc 0 (2 * Real.pi) → Complex.exp (θ * Complex.I) = z →
      (z = 1 ↔ θ = 2 * Real.pi) ∧ (z = -1 ↔ θ = Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hunique : ∀ θ₁ θ₂ : ℝ,
      θ₁ ∈ Set.Ioc 0 (2 * Real.pi) → Complex.exp (θ₁ * Complex.I) = z →
      θ₂ ∈ Set.Ioc 0 (2 * Real.pi) → Complex.exp (θ₂ * Complex.I) = z →
      θ₁ = θ₂ := by
    intro θ₁ θ₂ h1 he1 h2 he2
    have hz_ne : z ≠ 0 := by rw [← he1]; exact Complex.exp_ne_zero _
    have hexp1 : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, he1, he2, div_self hz_ne]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hre : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by
      have hdiv := congrArg (fun w : ℂ ↦ (w / Complex.I).re) hk
      rw [mul_div_cancel_right₀ _ Complex.I_ne_zero, ← mul_assoc, ← mul_assoc,
        mul_div_cancel_right₀ _ Complex.I_ne_zero] at hdiv
      have hre2 : ((k : ℂ) * 2 * (Real.pi : ℂ)).re = (k : ℝ) * (2 * Real.pi) := by
        simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
          Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact hdiv.trans hre2
    have hlt1 : -(2 * Real.pi) < θ₁ - θ₂ := by linarith [h1.1, h2.2]
    have hlt2 : θ₁ - θ₂ < 2 * Real.pi := by linarith [h1.2, h2.1]
    have hk_gt : (-1 : ℝ) < k := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk_int : -1 < k ∧ k < 1 := ⟨by exact_mod_cast hk_gt, by exact_mod_cast hk_lt⟩
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hre
    exact hre
  have hex : ∃! θ : ℝ, θ ∈ Set.Ioc 0 (2 * Real.pi) ∧ Complex.exp (θ * Complex.I) = z := by
    set φ := Complex.arg z
    have hφ_mem := Complex.arg_mem_Ioc z
    have hφ_exp : Complex.exp (φ * Complex.I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at h
      exact h
    by_cases hpos : 0 < φ
    · refine ⟨φ, ⟨⟨hpos, by linarith [hφ_mem.2]⟩, hφ_exp⟩, ?_⟩
      rintro θ ⟨hθ, heθ⟩
      exact hunique θ φ hθ heθ ⟨hpos, by linarith [hφ_mem.2]⟩ hφ_exp
    · push Not at hpos
      refine ⟨φ + 2 * Real.pi, ⟨⟨by linarith [hφ_mem.1], by linarith⟩, ?_⟩, ?_⟩
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one, hφ_exp]
      · rintro θ ⟨hθ, heθ⟩
        refine hunique θ (φ + 2 * Real.pi) hθ heθ ⟨by linarith [hφ_mem.1], by linarith⟩ ?_
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one, hφ_exp]
  refine ⟨hex, fun θ hθ heθ ↦ ⟨?_, ?_⟩⟩
  · constructor
    · rintro rfl
      refine hunique θ (2 * Real.pi) hθ heθ ⟨by linarith, le_rfl⟩ ?_
      simp [Complex.exp_two_pi_mul_I]
    · rintro rfl; rw [← heθ]; simp [Complex.exp_two_pi_mul_I]
  · constructor
    · rintro rfl
      refine hunique θ Real.pi hθ heθ ⟨hpi, by linarith⟩ ?_
      exact Complex.exp_pi_mul_I
    · rintro rfl; rw [← heθ]; exact Complex.exp_pi_mul_I

/-! ### Section 4.1: Nontrivial `p`-th Roots of Unity for Prime Cycle Divisors -/

private lemma exp_two_pi_I_div_prime_ne_one {p k : ℕ} (hp : Nat.Prime p) (hk1 : 1 ≤ k)
    (hkp : k < p) :
    Complex.exp (2 * Real.pi * Complex.I * k / p) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) =
      (2 * Real.pi * Complex.I : ℂ) * ((n : ℂ) * (p : ℂ)) := by
    have h1 : (2 * Real.pi * Complex.I * k / p : ℂ) * p =
        (n * (2 * Real.pi * Complex.I)) * p := congrArg (· * (p : ℂ)) hn
    rw [div_mul_cancel₀ _ hp_ne] at h1
    linear_combination h1
  have hknp : (k : ℂ) = (n : ℂ) * (p : ℂ) := mul_left_cancel₀ h2pi_ne hmul
  have hknp_int : (k : ℤ) = n * (p : ℤ) := by exact_mod_cast hknp
  have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
  have hn_pos : 0 < n := by nlinarith
  nlinarith

private lemma rootMultiplicity_exp_two_pi_I_div_prime_X_pow_sub_one {p k : ℕ} (hp : Nat.Prime p) :
    ((Polynomial.X : Polynomial ℂ) ^ p - 1).rootMultiplicity
      (Complex.exp (2 * Real.pi * Complex.I * k / p)) = 1 := by
  set z := Complex.exp (2 * Real.pi * Complex.I * k / p)
  set P : Polynomial ℂ := Polynomial.X ^ p - 1
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [P, zero_pow hp.ne_zero] at hev
  have hroot : P.IsRoot z := by
    simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero, z]
    rw [← Complex.exp_nat_mul]
    have harg : (p : ℂ) * (2 * Real.pi * Complex.I * k / p) =
        ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Int.cast_natCast]
      field_simp [hp_ne]
    rw [harg]
    exact Complex.exp_eq_one_iff.mpr ⟨(k : ℤ), rfl⟩
  have hderiv : Polynomial.derivative P = Polynomial.C (p : ℂ) * Polynomial.X ^ (p - 1) := by
    simp [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
  have hderiv_ne : (Polynomial.derivative P).eval z ≠ 0 := by
    rw [hderiv]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_eq_zero, pow_eq_zero_iff', ne_eq, not_or]
    exact ⟨hp_ne, fun ⟨hz0, _⟩ ↦ Complex.exp_ne_zero _ hz0⟩
  have hder_mult := Polynomial.derivative_rootMultiplicity_of_root hroot
  rw [Polynomial.rootMultiplicity_eq_zero hderiv_ne] at hder_mult
  have hpos : 0 < P.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hP_ne).mpr hroot
  omega

/-- Section 4.1: If `p` is prime and every cycle length in `Γ_T` divides `p`, then every
nontrivial `p`-th root of unity `e^{2π i k / p}` (`1 ≤ k < p`) has identical algebraic
multiplicity equal to the count of `p`-cycles in `Γ_T`. -/
theorem rootMultiplicity_exp_two_pi_I_div_prime_of_dvd {α : Type*} [Finite α]
    (T : α → α) {p k : ℕ} (hp : Nat.Prime p) (hdvd : ∀ m ∈ cycleLengthSpectrum T, m ∣ p)
    (hk1 : 1 ≤ k) (hkp : k < p) :
    (koopmanOp T).charpoly.rootMultiplicity (Complex.exp (2 * Real.pi * Complex.I * k / p)) =
      Multiset.count p (cycleLengthSpectrum T) := by
  let _ : Fintype α := Fintype.ofFinite α
  set z := Complex.exp (2 * Real.pi * Complex.I * k / p)
  have hz_ne0 : z ≠ 0 := Complex.exp_ne_zero _
  have hz_ne1 : z ≠ 1 := exp_two_pi_I_div_prime_ne_one hp hk1 hkp
  rw [charpoly_koopmanOp]
  set c := (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
    (Classical.decPred _) Finset.univ).card
  set Q := ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hprod :
        ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod =
          0 := h0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨m, hm, hm0⟩ := hprod
    have hm_pos : 1 ≤ m := mem_cycleLengthSpectrum_pos T hm
    have hev := congrArg (Polynomial.eval (0 : ℂ)) hm0
    simp [zero_pow (by omega : m ≠ 0)] at hev
  have hXc_ne : (Polynomial.X : Polynomial ℂ) ^ c ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hXc_mult : ((Polynomial.X : Polynomial ℂ) ^ c).rootMultiplicity z = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [hz_ne0])
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hXc_ne hQ_ne), hXc_mult, zero_add]
  have hgen : ∀ s : Multiset ℕ, (∀ m ∈ s, m ∣ p) → (∀ m ∈ s, 1 ≤ m) →
      ((s.map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod).rootMultiplicity z =
      Multiset.count p s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _ _; simp
    | cons m s ih =>
      intro hs_dvd hs_pos
      have hm_dvd : m ∣ p := hs_dvd m (Multiset.mem_cons_self m s)
      have hm1 : 1 ≤ m := hs_pos m (Multiset.mem_cons_self m s)
      have hs_dvd' : ∀ j ∈ s, j ∣ p := fun j hj ↦ hs_dvd j (Multiset.mem_cons_of_mem hj)
      have hs_pos' : ∀ j ∈ s, 1 ≤ j := fun j hj ↦ hs_pos j (Multiset.mem_cons_of_mem hj)
      have hpm_ne : ((Polynomial.X : Polynomial ℂ) ^ m - 1) ≠ 0 := by
        intro h; have hev := congrArg (Polynomial.eval (0 : ℂ)) h
        simp [zero_pow (by omega : m ≠ 0)] at hev
      have hps_ne : ((s.map fun j : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ j - 1).prod) ≠ 0 := by
        intro h; rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
        obtain ⟨j, hj, hj0⟩ := h; have hj1 := hs_pos' j hj
        have hev := congrArg (Polynomial.eval (0 : ℂ)) hj0
        simp [zero_pow (by omega : j ≠ 0)] at hev
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hpm_ne hps_ne), ih hs_dvd' hs_pos']
      rcases hp.eq_one_or_self_of_dvd m hm_dvd with rfl | rfl
      · have h1_eval : ((Polynomial.X : Polynomial ℂ) ^ 1 - 1).eval z ≠ 0 := by
          simp [sub_eq_zero, hz_ne1]
        rw [Polynomial.rootMultiplicity_eq_zero h1_eval,
          Multiset.count_cons_of_ne hp.ne_one, zero_add]
      · rw [rootMultiplicity_exp_two_pi_I_div_prime_X_pow_sub_one hp,
          Multiset.count_cons_self, add_comm]
  exact hgen (cycleLengthSpectrum T) hdvd fun m hm ↦ mem_cycleLengthSpectrum_pos T hm

/-- Section 4.1: If every cycle length in `Γ_T` divides `p`, then every nonzero eigenvalue of
`K_T` is a `p`-th root of unity (`z ^ p = 1`). -/
theorem pow_prime_eq_one_of_mem_spectrum_of_dvd {α : Type*} [Fintype α]
    (T : α → α) {p : ℕ} (hdvd : ∀ m ∈ cycleLengthSpectrum T, m ∣ p) {z : ℂ}
    (hz : z ∈ spectrum ℂ (koopmanCLM T)) (hz0 : z ≠ 0) :
    z ^ p = 1 := by
  rw [mem_spectrum_koopmanCLM_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_koopmanOp] at hz
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero] at hz
  rcases hz with h0 | hprod
  · exact absurd (eq_zero_of_pow_eq_zero h0) hz0
  · have hprod' : ((cycleLengthSpectrum T).map fun m : ℕ ↦ z ^ m - 1).prod = 0 := by
      simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using hprod
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod'
    obtain ⟨m, hm, hzm⟩ := hprod'
    rw [sub_eq_zero] at hzm
    obtain ⟨k, rfl⟩ := hdvd m hm
    rw [pow_mul, hzm, one_pow]

/-! ### Section 4.2: Unitarity and Isometry Criterion -/

/-- Section 4.2: The Koopman operator `K_T` on `EuclideanSpace ℂ α` is an isometry if and only if
the transition map `T : α → α` is bijective. -/
theorem isometry_koopmanCLM_iff_bijective {α : Type*} [Fintype α] (T : α → α) :
    Isometry (koopmanCLM T) ↔ Function.Bijective T := by
  classical
  constructor
  · intro hiso
    have hsurj : Function.Surjective T := by
      intro y
      by_contra hy
      have hzero : koopmanCLM T (deltaBasis y) = 0 := by
        ext u
        change (Pi.single y (1 : ℂ) : α → ℂ) (T u) = 0
        simp only [Pi.single_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun hTu ↦ hy ⟨u, hTu⟩
      rw [← map_zero (koopmanCLM T)] at hzero
      have hdy := hiso.injective hzero
      have h1 := congrArg (fun f : EuclideanSpace ℂ α ↦ f.ofLp y) hdy
      simp [deltaBasis_def] at h1
    exact (Fintype.bijective_iff_surjective_and_card T).mpr ⟨hsurj, rfl⟩
  · intro hbij
    let e : α ≃ α := Equiv.ofBijective T hbij
    rw [AddMonoidHomClass.isometry_iff_norm]
    intro f
    have hsq : ‖koopmanCLM T f‖ ^ 2 = ‖f‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, koopmanCLM_apply, koopmanOp_apply]
      exact Equiv.sum_comp e fun u ↦ ‖f.ofLp u‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Section 4.2: The Koopman operator `K_T` on `EuclideanSpace ℂ α` is unitary if and only if
the transition map `T : α → α` is bijective. -/
theorem koopmanCLM_mem_unitary_iff_bijective {α : Type*} [Fintype α] (T : α → α) :
    koopmanCLM T ∈ unitary (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) ↔
      Function.Bijective T := by
  constructor
  · intro hu
    have hiso : Isometry (koopmanCLM T) :=
      (AddMonoidHomClass.isometry_iff_norm (koopmanCLM T)).mpr
        (ContinuousLinearMap.norm_map_of_mem_unitary hu)
    exact (isometry_koopmanCLM_iff_bijective T).mp hiso
  · intro hbij
    let e : α ≃ α := Equiv.ofBijective T hbij
    let Uinv : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α := koopmanCLM e.symm
    have hmul1 : koopmanCLM T * Uinv = 1 := by
      ext f u
      simp only [mul_apply_eq_comp, koopmanCLM_apply, koopmanOp_apply, one_apply_eq_self, Uinv]
      have h := e.symm_apply_apply u
      rw [Equiv.ofBijective_apply] at h
      rw [h]
    have hmul2 : Uinv * koopmanCLM T = 1 := by
      ext f u
      simp only [mul_apply_eq_comp, koopmanCLM_apply, koopmanOp_apply, one_apply_eq_self, Uinv]
      have h := e.apply_symm_apply u
      rw [Equiv.ofBijective_apply] at h
      rw [h]
    have hunit : IsUnit (koopmanCLM T) := ⟨⟨koopmanCLM T, Uinv, hmul1, hmul2⟩, rfl⟩
    have hnorm : ∀ f, ‖koopmanCLM T f‖ = ‖f‖ :=
      (AddMonoidHomClass.isometry_iff_norm (koopmanCLM T)).mp
        ((isometry_koopmanCLM_iff_bijective T).mpr hbij)
    exact IsUnit.mem_unitary_of_star_mul_self hunit
      ((koopmanCLM T).norm_map_iff_adjoint_comp_self.mp hnorm)

/-- Section 4.2: The Koopman operator `K_{R_n}` of a finite periodic ECA realization is unitary
if and only if the global rule `R_n` is bijective on `State n`. -/
theorem unitary_koopmanRealization_iff_bijective {n : ℕ} [NeZero n] (R : LocalRule) :
    koopmanRealization R (n := n) ∈ unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n) ↔
      Function.Bijective (globalRule (n := n) R) :=
  koopmanCLM_mem_unitary_iff_bijective (globalRule (n := n) R)

/-- Section 4.2: `0` is absent from the spectrum of `K_T` if and only if `T` is bijective. -/
theorem zero_notMem_spectrum_iff_bijective {α : Type*} [Fintype α] (T : α → α) :
    (0 : ℂ) ∉ spectrum ℂ (koopmanCLM T) ↔ Function.Bijective T := by
  constructor
  · intro h0
    by_contra hnb
    have hns : ¬ Function.Surjective T := fun hs ↦
      hnb ((Fintype.bijective_iff_surjective_and_card T).mpr ⟨hs, rfl⟩)
    have hu_range : ∃ u : α, u ∉ Set.range T := by
      by_contra h
      push Not at h
      exact hns fun y ↦ h y
    obtain ⟨u, hu⟩ := hu_range
    exact h0 (hasEigenvalue_zero_of_gardenOfEden_or_transient T (Or.inl hu)).2
  · intro hbij h0
    have hiso := (isometry_koopmanCLM_iff_bijective T).mpr hbij
    have heig := (hasEigenvalue_koopmanOp_iff_mem_spectrum T 0).mpr h0
    obtain ⟨f, hf_mem, hf_ne⟩ := heig.exists_hasEigenvector
    have hkf : koopmanCLM T f = 0 := by
      change koopmanOp T f = 0
      rw [(Module.End.mem_eigenspace_iff).mp hf_mem, zero_smul]
    rw [← map_zero (koopmanCLM T)] at hkf
    exact hf_ne (hiso.injective hkf)

/-- Section 4.2: `K_T` is unitary if and only if `0 ∉ σ(K_T)` (equivalently, `σ(K_T) ⊆ S¹`). -/
theorem mem_unitary_iff_zero_notMem_spectrum {α : Type*} [Fintype α] (T : α → α) :
    koopmanCLM T ∈ unitary (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) ↔
      (0 : ℂ) ∉ spectrum ℂ (koopmanCLM T) :=
  (koopmanCLM_mem_unitary_iff_bijective T).trans (zero_notMem_spectrum_iff_bijective T).symm

/-- Section 4.2: `K_T` is unitary if and only if every eigenvalue of `K_T` lies on the unit
circle `{z ∈ ℂ | ‖z‖ = 1}`. -/
theorem mem_unitary_iff_spectrum_subset_unitCircle {α : Type*} [Fintype α] (T : α → α) :
    koopmanCLM T ∈ unitary (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) ↔
      ∀ z ∈ spectrum ℂ (koopmanCLM T), ‖z‖ = 1 := by
  rw [mem_unitary_iff_zero_notMem_spectrum]
  refine ⟨fun h0 z hz ↦ ?_, fun h1 h0 ↦ ?_⟩
  · rcases spectrum_koopmanCLM_subset_unitCircle_or_zero T hz with rfl | hnorm
    · exact absurd hz h0
    · exact hnorm
  · have := h1 0 h0
    norm_num at this

end Papers.arxiv_2610_10967
