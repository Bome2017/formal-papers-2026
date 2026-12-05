module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John TM Campbell, "Patterned Numbers: A
   Novel Number Classification with Structural and Quantum Algebraic Perspectives",
   arXiv:2601.07846 (v1), https://arxiv.org/abs/2601.07846. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2601_07846.Defs
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Coupled Quantum Oscillators, Fock Space CCR, and Prime DAG Examples

This module formalizes Section 9.1 and the four Prime DAG examples of Section 9.2 (excluding the
prime characterization in `CountingAndPrimes`) of Campbell (2026), *Patterned Numbers: A Novel
Number Classification with Structural and Quantum Algebraic Perspectives* (`arXiv:2601.07846v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Coupled quantum oscillators (`main.tex:608-703`)**: `OscillatorFockSpace`, `oscCreate`,
  `oscAnnihilate`, `osc_ccr_comm`, `osc_annihilate_comm`, `osc_create_comm`, `monomialWeight`,
  `fockInner`, `fockInner_monomial`, `fockInner_conj_symm`, `fockInner_self_re_nonneg`,
  `fockInner_self_eq_zero_iff`, `fockInner_oscAnnihilate_left`, `singleMode_hermite_ccr`,
  `singleMode_osc_and_hermite_ccr`, `oscNumber_X_pow`, `turnCoupling`, `oscH0`, `oscHint`,
  `oscAdiabaticH`, `oscAdiabaticH_zero`, `oscAdiabaticH_one`, `fockInner_oscAdiabaticH_symm`.
* **Prime DAG Examples 1–4 (`main.tex:727-895`)**: `primeDagVertices`,
  `primeDagVertices_prime_and_isPatterned`, `primeDag1`, `primeDag2`, `primeDag3`, `primeDag4`,
  `primeDag1_isAcyclic`–`primeDag4_isAcyclic`.

## Source correspondence

* `main.tex:608-703` (Section 9.1): `OscillatorFockSpace`, `oscCreate`, `oscAnnihilate`,
  `osc_ccr_comm`, `osc_annihilate_comm`, `osc_create_comm`, `fockInner`,
  `fockInner_oscAnnihilate_left`, `singleMode_hermite_ccr`, `singleMode_osc_and_hermite_ccr`,
  `turnCoupling`, `oscH0`, `oscHint`, `oscAdiabaticH`, `oscAdiabaticH_zero`,
  `oscAdiabaticH_one`, `fockInner_oscAdiabaticH_symm`.
* `main.tex:727-895` (Section 9.2): `primeDagVertices`,
  `primeDagVertices_prime_and_isPatterned`, `primeDag1`–`primeDag4`,
  `primeDag1_isAcyclic`–`primeDag4_isAcyclic`.
-/

public section

namespace Papers.arxiv_2601_07846

open scoped ComplexConjugate SchwartzMap

/-! ### 1. Coupled Quantum Oscillators and Fock Space -/

/-- Multi-mode bosonic Fock space `ℂ[x₀, x₁, ...]` modeled as `MvPolynomial ℕ ℂ`. -/
abbrev OscillatorFockSpace : Type := MvPolynomial ℕ ℂ

/-- Creation operator `aₙ†` acting by left multiplication by `X n`. -/
noncomputable def oscCreate (n : ℕ) : Module.End ℂ OscillatorFockSpace :=
  LinearMap.mulLeft ℂ (MvPolynomial.X n)

/-- Definitional unfolding of `oscCreate`. -/
theorem oscCreate_def (n : ℕ) : oscCreate n = LinearMap.mulLeft ℂ (MvPolynomial.X n) := by rfl

/-- Pointwise evaluation `oscCreate n f = X n * f`. -/
@[simp]
theorem oscCreate_apply (n : ℕ) (f : OscillatorFockSpace) :
    oscCreate n f = MvPolynomial.X n * f := by rfl

/-- Annihilation operator `aₙ` acting by formal partial differentiation `pderiv n`. -/
noncomputable def oscAnnihilate (n : ℕ) : Module.End ℂ OscillatorFockSpace :=
  (MvPolynomial.pderiv n).toLinearMap

/-- Definitional unfolding of `oscAnnihilate`. -/
theorem oscAnnihilate_def (n : ℕ) :
    oscAnnihilate n = (MvPolynomial.pderiv n).toLinearMap := by rfl

/-- Pointwise evaluation `oscAnnihilate n f = pderiv n f`. -/
@[simp]
theorem oscAnnihilate_apply (n : ℕ) (f : OscillatorFockSpace) :
    oscAnnihilate n f = MvPolynomial.pderiv n f := by rfl

/-- Bosonic canonical commutation relation `[aₙ, aₘ†] = δₙₘ` on `OscillatorFockSpace`. -/
theorem osc_ccr_comm (n m : ℕ) :
    oscAnnihilate n * oscCreate m - oscCreate m * oscAnnihilate n =
      if n = m then 1 else 0 := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, oscAnnihilate_apply,
    oscCreate_apply, MvPolynomial.pderiv_mul]
  split_ifs with h
  · subst h; simp
  · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

/-- All annihilation operators commute: `aₙ aₘ = aₘ aₙ`. -/
theorem osc_annihilate_comm (n m : ℕ) :
    oscAnnihilate n * oscAnnihilate m = oscAnnihilate m * oscAnnihilate n := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp, oscAnnihilate_apply]
  exact MvPolynomial.pderiv_comm n m f

/-- All creation operators commute: `aₙ† aₘ† = aₘ† aₙ†`. -/
theorem osc_create_comm (n m : ℕ) :
    oscCreate n * oscCreate m = oscCreate m * oscCreate n := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp, oscCreate_apply]
  exact mul_left_comm (MvPolynomial.X n) (MvPolynomial.X m) f

/-- Factorial weight `∏ i ∈ α.support, (α i)!` of a multi-index `α : ℕ →₀ ℕ`. -/
def monomialWeight (α : ℕ →₀ ℕ) : ℕ :=
  ∏ i ∈ α.support, Nat.factorial (α i)

/-- Definitional unfolding of `monomialWeight`. -/
theorem monomialWeight_def (α : ℕ →₀ ℕ) :
    monomialWeight α = ∏ i ∈ α.support, Nat.factorial (α i) := by rfl

private lemma monomialWeight_pos (α : ℕ →₀ ℕ) : 0 < monomialWeight α := by
  rw [monomialWeight_def]
  exact Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

private lemma monomialWeight_eq_prod_subset (α : ℕ →₀ ℕ) {S : Finset ℕ}
    (hS : α.support ⊆ S) :
    monomialWeight α = ∏ i ∈ S, Nat.factorial (α i) := by
  rw [monomialWeight_def]
  refine Finset.prod_subset hS fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero]

private lemma monomialWeight_add_single (β : ℕ →₀ ℕ) (n : ℕ) :
    monomialWeight (β + Finsupp.single n 1) = (β n + 1) * monomialWeight β := by
  let γ : ℕ →₀ ℕ := β + Finsupp.single n 1
  let S : Finset ℕ := insert n β.support
  have hS1 : γ.support ⊆ S := fun i hi ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hβ | hs
    · exact Finset.mem_insert_of_mem hβ
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]
      exact Finset.mem_insert_self _ _
  have hnS : n ∈ S := Finset.mem_insert_self n β.support
  change monomialWeight γ = _
  rw [monomialWeight_eq_prod_subset _ hS1,
    monomialWeight_eq_prod_subset _ (Finset.subset_insert n β.support),
    ← Finset.mul_prod_erase S (fun i : ℕ ↦ (γ i).factorial) hnS,
    ← Finset.mul_prod_erase S (fun i : ℕ ↦ (β i).factorial) hnS]
  have hhead : (γ n).factorial = (β n + 1) * (β n).factorial := by
    simp [γ, Nat.factorial_succ]
  have htail :
      ∏ i ∈ S.erase n, (γ i).factorial = ∏ i ∈ S.erase n, (β i).factorial := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [γ, (Finset.mem_erase.mp hi).1.symm]
  rw [hhead, htail, mul_assoc]

private lemma fockInner_sum_eq_subset (u v : OscillatorFockSpace) {S : Finset (ℕ →₀ ℕ)}
    (hu : u.support ⊆ S) :
    Finsupp.sum u.coeff (fun α a ↦ conj a * v.coeff α * (monomialWeight α : ℂ)) =
      ∑ α ∈ S, conj (u.coeff α) * v.coeff α * (monomialWeight α : ℂ) := by
  refine Finset.sum_subset hu fun α _ hna ↦ ?_
  simp [Finsupp.notMem_support_iff.mp hna]

/-- Canonical Bargmann–Fock sesquilinear inner product on `OscillatorFockSpace`, conjugate-linear
in the first argument and linear in the second, satisfying `⟨x^α, x^β⟩ = δ_{αβ} ∏ (αᵢ)!`. -/
noncomputable def fockInner :
    OscillatorFockSpace →ₗ⋆[ℂ] OscillatorFockSpace →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦
        Finsupp.sum u.coeff fun α a ↦ conj a * v.coeff α * (monomialWeight α : ℂ)
      map_add' := fun v₁ v₂ ↦ by
        rw [fockInner_sum_eq_subset u (v₁ + v₂) Finset.Subset.rfl,
          fockInner_sum_eq_subset u v₁ Finset.Subset.rfl,
          fockInner_sum_eq_subset u v₂ Finset.Subset.rfl, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring
      map_smul' := fun c v ↦ by
        rw [fockInner_sum_eq_subset u (c • v) Finset.Subset.rfl,
          fockInner_sum_eq_subset u v Finset.Subset.rfl, Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun (v : OscillatorFockSpace) ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [fockInner_sum_eq_subset (u₁ + u₂) v (MvPolynomial.support_add (p := u₁) (q := u₂)),
      fockInner_sum_eq_subset u₁ v Finset.subset_union_left,
      fockInner_sum_eq_subset u₂ v Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]; ring
  map_smul' c u := by
    refine LinearMap.ext fun (v : OscillatorFockSpace) ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [fockInner_sum_eq_subset (c • u) v (by exact MvPolynomial.support_smul),
      fockInner_sum_eq_subset u v Finset.Subset.rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, map_mul]; ring

private lemma fockInner_eq_sum_subset (u v : OscillatorFockSpace) {S : Finset (ℕ →₀ ℕ)}
    (hu : u.support ⊆ S) :
    fockInner u v =
      ∑ α ∈ S, conj (u.coeff α) * v.coeff α * (monomialWeight α : ℂ) :=
  fockInner_sum_eq_subset u v hu

/-- Evaluation of `fockInner` on monomials `⟨a x^α, b x^β⟩`. -/
@[simp]
theorem fockInner_monomial (α β : ℕ →₀ ℕ) (a b : ℂ) :
    fockInner (MvPolynomial.monomial α a) (MvPolynomial.monomial β b) =
      if α = β then conj a * b * (monomialWeight α : ℂ) else 0 := by
  rw [fockInner_eq_sum_subset _ _ MvPolynomial.support_monomial_subset]
  simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial]
  by_cases h : α = β
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Conjugate symmetry `conj (fockInner v u) = fockInner u v`. -/
theorem fockInner_conj_symm (u v : OscillatorFockSpace) :
    conj (fockInner v u) = fockInner u v := by
  rw [fockInner_eq_sum_subset v u Finset.subset_union_right,
    fockInner_eq_sum_subset u v Finset.subset_union_left, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_natCast]
  ring

private lemma fockInner_self_term (f : OscillatorFockSpace) (α : ℕ →₀ ℕ) :
    conj (f.coeff α) * f.coeff α * (monomialWeight α : ℂ) =
      ((‖f.coeff α‖ ^ 2 * (monomialWeight α : ℝ) : ℝ) : ℂ) := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]

/-- Nonnegativity of `(fockInner f f).re`. -/
theorem fockInner_self_re_nonneg (f : OscillatorFockSpace) :
    0 ≤ (fockInner f f).re := by
  rw [fockInner_eq_sum_subset f f Finset.Subset.rfl, Complex.re_sum]
  refine Finset.sum_nonneg fun α _ ↦ ?_
  rw [fockInner_self_term, Complex.ofReal_re]
  exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Imaginary part of `fockInner f f` vanishes. -/
theorem fockInner_self_im (f : OscillatorFockSpace) :
    (fockInner f f).im = 0 := by
  rw [fockInner_eq_sum_subset f f Finset.Subset.rfl, Complex.im_sum]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [fockInner_self_term, Complex.ofReal_im]

/-- Positive definiteness: `fockInner f f = 0 ↔ f = 0`. -/
theorem fockInner_self_eq_zero_iff (f : OscillatorFockSpace) :
    fockInner f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hre : ∑ α ∈ f.support, ‖f.coeff α‖ ^ 2 * (monomialWeight α : ℝ) = 0 := by
    have h0 : (fockInner f f).re = 0 := by rw [h, Complex.zero_re]
    rw [fockInner_eq_sum_subset f f Finset.Subset.rfl, Complex.re_sum] at h0
    simpa only [fockInner_self_term, Complex.ofReal_re] using h0
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)).mp hre
  ext α
  by_cases hα : α ∈ f.support
  · have hw : (0 : ℝ) < (monomialWeight α : ℝ) := Nat.cast_pos.mpr (monomialWeight_pos α)
    have hc : f.coeff α = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero α hα)).resolve_right hw.ne'))
    exact ((Finsupp.mem_support_iff.mp hα) hc).elim
  · exact Finsupp.notMem_support_iff.mp hα

/-- Exact Bargmann–Fock adjoint identity `⟨aₙ u, v⟩ = ⟨u, aₙ† v⟩`. -/
theorem fockInner_oscAnnihilate_left (n : ℕ) (u v : OscillatorFockSpace) :
    fockInner (oscAnnihilate n u) v = fockInner u (oscCreate n v) := by
  induction u using MvPolynomial.induction_on' with
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply]; rw [hu₁, hu₂]
  | monomial α a =>
    induction v using MvPolynomial.induction_on' with
    | add v₁ v₂ hv₁ hv₂ => simp only [map_add]; rw [hv₁, hv₂]
    | monomial β b =>
      rw [oscAnnihilate_apply, MvPolynomial.pderiv_monomial, fockInner_monomial,
        oscCreate_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        add_comm (Finsupp.single n 1) β, fockInner_monomial]
      by_cases hα : α n = 0
      · have hne : α ≠ β + Finsupp.single n 1 := fun h ↦ by
          have hn := congrArg (fun f : ℕ →₀ ℕ ↦ f n) h
          simp [hα] at hn
        simp [hα, hne]
      · have hle : Finsupp.single n 1 ≤ α := fun i ↦ by
          by_cases hi : i = n
          · subst hi; simpa using Nat.one_le_iff_ne_zero.mpr hα
          · simp [hi]
        have hiff := tsub_eq_iff_eq_add_of_le (c := β) hle
        by_cases heq : α = β + Finsupp.single n 1
        · rw [hiff.mpr heq, heq]
          simp only [↓reduceIte, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Nat.cast_add, Nat.cast_one, map_mul, map_add, Complex.conj_natCast, map_one,
            monomialWeight_add_single, Nat.cast_mul]
          ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ (mt hiff.mp heq h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]

/-- Symmetric adjoint identity `⟨aₙ† u, v⟩ = ⟨u, aₙ v⟩`. -/
theorem fockInner_oscCreate_left (n : ℕ) (u v : OscillatorFockSpace) :
    fockInner (oscCreate n u) v = fockInner u (oscAnnihilate n v) := by
  rw [← fockInner_conj_symm, ← fockInner_oscAnnihilate_left n v u, fockInner_conj_symm]

/-- Single-mode Schwartz-space Hermite CCR `[a, a†] = id` from `TauCeti`. -/
theorem singleMode_hermite_ccr :
    TauCeti.hermiteAnnihilationCLM.comp TauCeti.hermiteCreationCLM -
        TauCeti.hermiteCreationCLM.comp TauCeti.hermiteAnnihilationCLM =
      ContinuousLinearMap.id ℝ 𝓢(ℝ, ℝ) := by
  open TauCeti in exact
hermiteAnnihilationCLM_comp_hermiteCreationCLM_sub_hermiteCreationCLM_comp_hermiteAnnihilationCLM

/-- Joint single-mode CCR theorem linking algebraic Fock mode `n` and `TauCeti`'s Hermite
oscillator on Schwartz space. -/
theorem singleMode_osc_and_hermite_ccr (n : ℕ) :
    (oscAnnihilate n * oscCreate n - oscCreate n * oscAnnihilate n = 1) ∧
      (TauCeti.hermiteAnnihilationCLM.comp TauCeti.hermiteCreationCLM -
          TauCeti.hermiteCreationCLM.comp TauCeti.hermiteAnnihilationCLM =
        ContinuousLinearMap.id ℝ 𝓢(ℝ, ℝ)) :=
  ⟨by simpa using osc_ccr_comm n n, singleMode_hermite_ccr⟩

/-- Number operator action `aₙ† aₙ (X n ^ k) = k • X n ^ k` on single-mode Fock states. -/
theorem oscNumber_X_pow (n k : ℕ) :
    (oscCreate n * oscAnnihilate n) (MvPolynomial.X n ^ k) =
      (k : ℂ) • MvPolynomial.X n ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [mul_apply_eq_comp, oscCreate_apply, oscAnnihilate_apply,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, Nat.add_sub_cancel, mul_one]
    rw [mul_left_comm, ← pow_succ', ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul']

/-- Turn-dependent coupling weight `g_{τ(pₙ)}` taking `gL` on left turns and `gR` on right
turns. -/
noncomputable def turnCoupling (gL gR : ℝ) (n : ℕ) : ℝ :=
  match turnOp (patternedSeq n) with
  | Turn.L => gL
  | Turn.R => gR

/-- Definitional unfolding of `turnCoupling`. -/
theorem turnCoupling_def (gL gR : ℝ) (n : ℕ) :
    turnCoupling gL gR n =
      match turnOp (patternedSeq n) with | Turn.L => gL | Turn.R => gR := by rfl

/-- When `turnOp (patternedSeq n) = Turn.L`, `turnCoupling gL gR n = gL`. -/
@[simp]
theorem turnCoupling_of_turnOp_eq_L (gL gR : ℝ) {n : ℕ}
    (h : turnOp (patternedSeq n) = Turn.L) : turnCoupling gL gR n = gL := by
  rw [turnCoupling_def, h]

/-- When `turnOp (patternedSeq n) = Turn.R`, `turnCoupling gL gR n = gR`. -/
@[simp]
theorem turnCoupling_of_turnOp_eq_R (gL gR : ℝ) {n : ℕ}
    (h : turnOp (patternedSeq n) = Turn.R) : turnCoupling gL gR n = gR := by
  rw [turnCoupling_def, h]

private lemma oscH0_sum_eq_of_subset (ω : ℕ → ℝ) (f : OscillatorFockSpace) {S : Finset ℕ}
    (hf : f.vars ⊆ S) :
    ∑ n ∈ f.vars, (ω n : ℂ) • oscCreate n (oscAnnihilate n f) =
      ∑ n ∈ S, (ω n : ℂ) • oscCreate n (oscAnnihilate n f) := by
  refine Finset.sum_subset hf fun n _ hnf ↦ ?_
  rw [oscAnnihilate_apply, MvPolynomial.pderiv_eq_zero_of_notMem_vars hnf, map_zero, smul_zero]

/-- Free oscillator Hamiltonian `H₀ = ∑ₙ ωₙ aₙ† aₙ` on `OscillatorFockSpace`. -/
noncomputable def oscH0 (ω : ℕ → ℝ) : Module.End ℂ OscillatorFockSpace where
  toFun f := ∑ n ∈ f.vars, (ω n : ℂ) • oscCreate n (oscAnnihilate n f)
  map_add' f g := by
    rw [oscH0_sum_eq_of_subset ω (f + g) (MvPolynomial.vars_add_subset f g),
      oscH0_sum_eq_of_subset ω f Finset.subset_union_left,
      oscH0_sum_eq_of_subset ω g Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [map_add, smul_add]
  map_smul' c f := by
    have hcf : (c • f).vars ⊆ f.vars := by
      rw [← MvPolynomial.C_mul']; exact (MvPolynomial.vars_mul _ _).trans (by simp)
    rw [oscH0_sum_eq_of_subset ω (c • f) hcf, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [map_smul, smul_comm c]

/-- Definitional formula for `oscH0`. -/
@[simp]
theorem oscH0_apply (ω : ℕ → ℝ) (f : OscillatorFockSpace) :
    oscH0 ω f = ∑ n ∈ f.vars, (ω n : ℂ) • oscCreate n (oscAnnihilate n f) := by rfl

/-- Evaluation of `oscH0 ω` on any finite mode set `S` containing `f.vars`. -/
theorem oscH0_apply_of_subset (ω : ℕ → ℝ) (f : OscillatorFockSpace) {S : Finset ℕ}
    (hf : f.vars ⊆ S) :
    oscH0 ω f = ∑ n ∈ S, (ω n : ℂ) • oscCreate n (oscAnnihilate n f) := by
  rw [oscH0_apply]; exact oscH0_sum_eq_of_subset ω f hf

private noncomputable def hintSupport (f : OscillatorFockSpace) : Finset ℕ :=
  f.vars ∪ f.vars.image (· - 1)

private lemma mem_hintSupport_iff (f : OscillatorFockSpace) (n : ℕ) :
    n ∈ hintSupport f ↔ n ∈ f.vars ∨ n + 1 ∈ f.vars := by
  constructor
  · intro hn
    rcases Finset.mem_union.mp hn with h1 | h2
    · exact Or.inl h1
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
      rcases k with _ | m
      · exact Or.inl (by simpa using hk)
      · exact Or.inr hk
  · rintro (h1 | h2)
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨n + 1, h2, Nat.add_sub_cancel n 1⟩)

private lemma oscHint_sum_eq_of_subset (gL gR : ℝ) (f : OscillatorFockSpace) {S : Finset ℕ}
    (hf : hintSupport f ⊆ S) :
    ∑ n ∈ hintSupport f, (turnCoupling gL gR n : ℂ) •
        (oscCreate n (oscAnnihilate (n + 1) f) + oscCreate (n + 1) (oscAnnihilate n f)) =
      ∑ n ∈ S, (turnCoupling gL gR n : ℂ) •
        (oscCreate n (oscAnnihilate (n + 1) f) + oscCreate (n + 1) (oscAnnihilate n f)) := by
  refine Finset.sum_subset hf fun n _ hn ↦ ?_
  have hnot := (mem_hintSupport_iff f n).not.mp hn
  push Not at hnot
  rw [oscAnnihilate_apply, oscAnnihilate_apply,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot.1,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot.2, map_zero, map_zero, add_zero, smul_zero]

/-- Turn-dependent nearest-neighbor coupling Hamiltonian
`H_int = ∑ₙ g_{τ(pₙ)} (aₙ† aₙ₊₁ + aₙ₊₁† aₙ)` on `OscillatorFockSpace`. -/
noncomputable def oscHint (gL gR : ℝ) : Module.End ℂ OscillatorFockSpace where
  toFun f :=
    ∑ n ∈ hintSupport f, (turnCoupling gL gR n : ℂ) •
      (oscCreate n (oscAnnihilate (n + 1) f) + oscCreate (n + 1) (oscAnnihilate n f))
  map_add' f g := by
    have hfg : hintSupport (f + g) ⊆ hintSupport f ∪ hintSupport g := fun n hn ↦ by
      rcases (mem_hintSupport_iff (f + g) n).mp hn with h | h <;>
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset f g h) with hf | hg
      · exact Finset.mem_union_left _ ((mem_hintSupport_iff f n).mpr (Or.inl hf))
      · exact Finset.mem_union_right _ ((mem_hintSupport_iff g n).mpr (Or.inl hg))
      · exact Finset.mem_union_left _ ((mem_hintSupport_iff f n).mpr (Or.inr hf))
      · exact Finset.mem_union_right _ ((mem_hintSupport_iff g n).mpr (Or.inr hg))
    rw [oscHint_sum_eq_of_subset gL gR (f + g) hfg,
      oscHint_sum_eq_of_subset gL gR f Finset.subset_union_left,
      oscHint_sum_eq_of_subset gL gR g Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [map_add, smul_add]; abel
  map_smul' c f := by
    have hv : (c • f).vars ⊆ f.vars := by
      rw [← MvPolynomial.C_mul']; exact (MvPolynomial.vars_mul _ _).trans (by simp)
    have hcf : hintSupport (c • f) ⊆ hintSupport f := fun n hn ↦ by
      rw [mem_hintSupport_iff] at hn ⊢
      exact hn.imp (fun h ↦ hv h) (fun h ↦ hv h)
    rw [oscHint_sum_eq_of_subset gL gR (c • f) hcf, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [map_smul, smul_add, smul_comm c]

/-- Definitional formula for `oscHint`. -/
theorem oscHint_apply (gL gR : ℝ) (f : OscillatorFockSpace) :
    oscHint gL gR f =
      ∑ n ∈ f.vars ∪ f.vars.image (· - 1),
        (turnCoupling gL gR n : ℂ) •
          (oscCreate n (oscAnnihilate (n + 1) f) +
            oscCreate (n + 1) (oscAnnihilate n f)) := by rfl

/-- Evaluation of `oscHint gL gR` over any `Finset ℕ` containing all active modes `n` with
`n ∈ f.vars` or `n + 1 ∈ f.vars`. -/
theorem oscHint_apply_of_subset (gL gR : ℝ) (f : OscillatorFockSpace) {S : Finset ℕ}
    (hS : ∀ n, n ∈ f.vars ∨ n + 1 ∈ f.vars → n ∈ S) :
    oscHint gL gR f =
      ∑ n ∈ S,
        (turnCoupling gL gR n : ℂ) •
          (oscCreate n (oscAnnihilate (n + 1) f) +
            oscCreate (n + 1) (oscAnnihilate n f)) := by
  rw [oscHint_apply]
  exact oscHint_sum_eq_of_subset gL gR f fun n hn ↦ hS n ((mem_hintSupport_iff f n).mp hn)

/-- Adiabatic oscillator Hamiltonian `H(s) = (1 - s) H₀ + s H_int` on `OscillatorFockSpace`. -/
noncomputable def oscAdiabaticH (ω : ℕ → ℝ) (gL gR s : ℝ) :
    Module.End ℂ OscillatorFockSpace :=
  ((1 - s : ℝ) : ℂ) • oscH0 ω + (s : ℂ) • oscHint gL gR

/-- Definitional unfolding of `oscAdiabaticH`. -/
theorem oscAdiabaticH_def (ω : ℕ → ℝ) (gL gR s : ℝ) :
    oscAdiabaticH ω gL gR s = ((1 - s : ℝ) : ℂ) • oscH0 ω + (s : ℂ) • oscHint gL gR := by rfl

/-- At `s = 0`, `oscAdiabaticH` reduces to the uncoupled Hamiltonian `oscH0 ω`. -/
@[simp]
theorem oscAdiabaticH_zero (ω : ℕ → ℝ) (gL gR : ℝ) :
    oscAdiabaticH ω gL gR 0 = oscH0 ω := by
  simp [oscAdiabaticH_def]

/-- At `s = 1`, `oscAdiabaticH` reduces to the turn-coupled interaction `oscHint gL gR`. -/
@[simp]
theorem oscAdiabaticH_one (ω : ℕ → ℝ) (gL gR : ℝ) :
    oscAdiabaticH ω gL gR 1 = oscHint gL gR := by
  simp [oscAdiabaticH_def]

/-- Additivity of `oscAdiabaticH ω gL gR s` on Fock vectors. -/
theorem oscAdiabaticH_add (ω : ℕ → ℝ) (gL gR s : ℝ) (u v : OscillatorFockSpace) :
    oscAdiabaticH ω gL gR s (u + v) =
      oscAdiabaticH ω gL gR s u + oscAdiabaticH ω gL gR s v := map_add _ u v

/-- `ℂ`-linearity of `oscAdiabaticH ω gL gR s` on Fock vectors. -/
theorem oscAdiabaticH_smul (ω : ℕ → ℝ) (gL gR s : ℝ) (c : ℂ) (u : OscillatorFockSpace) :
    oscAdiabaticH ω gL gR s (c • u) = c • oscAdiabaticH ω gL gR s u := map_smul _ c u

/-- Formal self-adjointness of `oscH0 ω` with respect to `fockInner`. -/
theorem fockInner_oscH0_symm (ω : ℕ → ℝ) (u v : OscillatorFockSpace) :
    fockInner (oscH0 ω u) v = fockInner u (oscH0 ω v) := by
  rw [oscH0_apply_of_subset ω u Finset.subset_union_left,
    oscH0_apply_of_subset ω v Finset.subset_union_right,
    map_sum fockInner, LinearMap.sum_apply, map_sum (fockInner u)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal,
    map_smul]
  rw [fockInner_oscCreate_left, fockInner_oscAnnihilate_left]

/-- Formal self-adjointness of `oscHint gL gR` with respect to `fockInner`. -/
theorem fockInner_oscHint_symm (gL gR : ℝ) (u v : OscillatorFockSpace) :
    fockInner (oscHint gL gR u) v = fockInner u (oscHint gL gR v) := by
  have hSu : ∀ n, n ∈ u.vars ∨ n + 1 ∈ u.vars → n ∈ hintSupport u ∪ hintSupport v :=
    fun n hn ↦ Finset.mem_union_left _ ((mem_hintSupport_iff u n).mpr hn)
  have hSv : ∀ n, n ∈ v.vars ∨ n + 1 ∈ v.vars → n ∈ hintSupport u ∪ hintSupport v :=
    fun n hn ↦ Finset.mem_union_right _ ((mem_hintSupport_iff v n).mpr hn)
  rw [oscHint_apply_of_subset gL gR u hSu, oscHint_apply_of_subset gL gR v hSv,
    map_sum fockInner, LinearMap.sum_apply, map_sum (fockInner u)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal,
    map_smul, map_add, LinearMap.add_apply]
  rw [fockInner_oscCreate_left, fockInner_oscAnnihilate_left,
    fockInner_oscCreate_left, fockInner_oscAnnihilate_left, add_comm]

/-- Formal self-adjointness of `oscAdiabaticH ω gL gR s` with respect to `fockInner`. -/
theorem fockInner_oscAdiabaticH_symm (ω : ℕ → ℝ) (gL gR s : ℝ)
    (u v : OscillatorFockSpace) :
    fockInner (oscAdiabaticH ω gL gR s u) v =
      fockInner u (oscAdiabaticH ω gL gR s v) := by
  rw [oscAdiabaticH_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, LinearMap.map_smulₛₗ,
    Complex.conj_ofReal, map_smul, smul_eq_mul]
  rw [fockInner_oscH0_symm, fockInner_oscHint_symm]

/-- Nonnegativity of `oscH0 ω` expectation values for nonnegative mode frequencies `ω n ≥ 0`. -/
theorem fockInner_oscH0_nonneg {ω : ℕ → ℝ} (hω : ∀ n, 0 ≤ ω n) (f : OscillatorFockSpace) :
    0 ≤ (fockInner f (oscH0 ω f)).re := by
  rw [oscH0_apply, map_sum (fockInner f), Complex.re_sum]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  simp only [map_smul, smul_eq_mul, ← fockInner_oscAnnihilate_left]
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hω n) (fockInner_self_re_nonneg _)

/-! ### 2. Prime DAG Examples 1–4 -/

/-- The eight prime vertices `{2, 3, 5, 7, 11, 13, 17, 19}` appearing in the four prime DAGs. -/
def primeDagVertices : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}

/-- Definitional unfolding of `primeDagVertices`. -/
theorem primeDagVertices_def : primeDagVertices = {2, 3, 5, 7, 11, 13, 17, 19} := by rfl

/-- All eight vertices `{2, 3, 5, 7, 11, 13, 17, 19}` are prime and patterned. -/
theorem primeDagVertices_prime_and_isPatterned :
    ∀ p ∈ primeDagVertices, Nat.Prime p ∧ IsPatterned p := by
  intro p hp
  rw [primeDagVertices_def] at hp
  fin_cases hp <;> exact ⟨by norm_num, by decide⟩

private lemma edgeList_lt {edges : List (ℕ × ℕ)} (h : ∀ e ∈ edges, e.1 < e.2)
    {u v : ℕ} (huv : (u, v) ∈ edges) : u < v := h (u, v) huv

private lemma edgeList_vertices {edges : List (ℕ × ℕ)}
    (h : ∀ e ∈ edges,
      e.1 ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) ∧
        e.2 ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ))
    {u v : ℕ} (huv : (u, v) ∈ edges) :
    u ∈ primeDagVertices ∧ v ∈ primeDagVertices := by
  rw [primeDagVertices_def]
  exact h (u, v) huv

/-- Simple sequential prime directed graph on `{2, 3, 5, 7, 11, 13, 17}`. -/
def primeDag1 : Digraph ℕ where
  Adj u v := (u, v) ∈ ([(2, 3), (3, 5), (5, 7), (3, 11), (11, 13), (13, 17)] : List (ℕ × ℕ))

/-- Definitional unfolding of `primeDag1`. -/
theorem primeDag1_def :
    primeDag1 =
      ⟨fun u v ↦ (u, v) ∈
        ([(2, 3), (3, 5), (5, 7), (3, 11), (11, 13), (13, 17)] : List (ℕ × ℕ))⟩ := by rfl

/-- Adjacency characterization for `primeDag1`. -/
@[simp, grind =]
theorem primeDag1_adj (u v : ℕ) :
    primeDag1.Adj u v ↔
      (u, v) ∈ ([(2, 3), (3, 5), (5, 7), (3, 11), (11, 13), (13, 17)] : List (ℕ × ℕ)) := by rfl

/-- Every edge of `primeDag1` increases along `ℕ`. -/
theorem primeDag1_adj_lt {u v : ℕ} (h : primeDag1.Adj u v) : u < v :=
  edgeList_lt (by decide) ((primeDag1_adj u v).mp h)

/-- Every edge endpoint of `primeDag1` lies in `primeDagVertices`. -/
theorem primeDag1_adj_mem_vertices {u v : ℕ} (h : primeDag1.Adj u v) :
    u ∈ primeDagVertices ∧ v ∈ primeDagVertices :=
  edgeList_vertices (by decide) ((primeDag1_adj u v).mp h)

/-- `primeDag1` is acyclic. -/
theorem primeDag1_isAcyclic : primeDag1.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ primeDag1_adj_lt h⟩

/-- Clustered prime directed graph with gaps on `{2, 3, 5, 7, 11, 13, 17, 19}`. -/
def primeDag2 : Digraph ℕ where
  Adj u v :=
    (u, v) ∈ ([(2, 3), (3, 5), (5, 7), (7, 19), (3, 11), (11, 13), (13, 17)] : List (ℕ × ℕ))

/-- Definitional unfolding of `primeDag2`. -/
theorem primeDag2_def :
    primeDag2 =
      ⟨fun u v ↦ (u, v) ∈
        ([(2, 3), (3, 5), (5, 7), (7, 19), (3, 11), (11, 13), (13, 17)] :
          List (ℕ × ℕ))⟩ := by rfl

/-- Adjacency characterization for `primeDag2`. -/
@[simp, grind =]
theorem primeDag2_adj (u v : ℕ) :
    primeDag2.Adj u v ↔
      (u, v) ∈ ([(2, 3), (3, 5), (5, 7), (7, 19), (3, 11), (11, 13), (13, 17)] :
        List (ℕ × ℕ)) := by rfl

/-- Every edge of `primeDag2` increases along `ℕ`. -/
theorem primeDag2_adj_lt {u v : ℕ} (h : primeDag2.Adj u v) : u < v :=
  edgeList_lt (by decide) ((primeDag2_adj u v).mp h)

/-- Every edge endpoint of `primeDag2` lies in `primeDagVertices`. -/
theorem primeDag2_adj_mem_vertices {u v : ℕ} (h : primeDag2.Adj u v) :
    u ∈ primeDagVertices ∧ v ∈ primeDagVertices :=
  edgeList_vertices (by decide) ((primeDag2_adj u v).mp h)

/-- `primeDag2` is acyclic. -/
theorem primeDag2_isAcyclic : primeDag2.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ primeDag2_adj_lt h⟩

/-- Two-cluster prime directed graph with gaps on `{2, 3, 5, 7, 11, 13, 17, 19}`. -/
def primeDag3 : Digraph ℕ where
  Adj u v :=
    (u, v) ∈ ([(2, 3), (3, 5), (5, 7), (7, 13), (13, 19), (2, 5), (11, 17)] : List (ℕ × ℕ))

/-- Definitional unfolding of `primeDag3`. -/
theorem primeDag3_def :
    primeDag3 =
      ⟨fun u v ↦ (u, v) ∈
        ([(2, 3), (3, 5), (5, 7), (7, 13), (13, 19), (2, 5), (11, 17)] :
          List (ℕ × ℕ))⟩ := by rfl

/-- Adjacency characterization for `primeDag3`. -/
@[simp, grind =]
theorem primeDag3_adj (u v : ℕ) :
    primeDag3.Adj u v ↔
      (u, v) ∈ ([(2, 3), (3, 5), (5, 7), (7, 13), (13, 19), (2, 5), (11, 17)] :
        List (ℕ × ℕ)) := by rfl

/-- Every edge of `primeDag3` increases along `ℕ`. -/
theorem primeDag3_adj_lt {u v : ℕ} (h : primeDag3.Adj u v) : u < v :=
  edgeList_lt (by decide) ((primeDag3_adj u v).mp h)

/-- Every edge endpoint of `primeDag3` lies in `primeDagVertices`. -/
theorem primeDag3_adj_mem_vertices {u v : ℕ} (h : primeDag3.Adj u v) :
    u ∈ primeDagVertices ∧ v ∈ primeDagVertices :=
  edgeList_vertices (by decide) ((primeDag3_adj u v).mp h)

/-- `primeDag3` is acyclic. -/
theorem primeDag3_isAcyclic : primeDag3.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ primeDag3_adj_lt h⟩

/-- Multi-level branching prime directed graph on `{2, 3, 5, 7, 11, 13, 17, 19}`. -/
def primeDag4 : Digraph ℕ where
  Adj u v :=
    (u, v) ∈
      ([(2, 3), (3, 5), (5, 7), (7, 19), (2, 11), (3, 11), (11, 17), (13, 17)] : List (ℕ × ℕ))

/-- Definitional unfolding of `primeDag4`. -/
theorem primeDag4_def :
    primeDag4 =
      ⟨fun u v ↦ (u, v) ∈
        ([(2, 3), (3, 5), (5, 7), (7, 19), (2, 11), (3, 11), (11, 17),
          (13, 17)] : List (ℕ × ℕ))⟩ := by rfl

/-- Adjacency characterization for `primeDag4`. -/
@[simp, grind =]
theorem primeDag4_adj (u v : ℕ) :
    primeDag4.Adj u v ↔
      (u, v) ∈
        ([(2, 3), (3, 5), (5, 7), (7, 19), (2, 11), (3, 11), (11, 17),
          (13, 17)] : List (ℕ × ℕ)) := by rfl

/-- Every edge of `primeDag4` increases along `ℕ`. -/
theorem primeDag4_adj_lt {u v : ℕ} (h : primeDag4.Adj u v) : u < v :=
  edgeList_lt (by decide) ((primeDag4_adj u v).mp h)

/-- Every edge endpoint of `primeDag4` lies in `primeDagVertices`. -/
theorem primeDag4_adj_mem_vertices {u v : ℕ} (h : primeDag4.Adj u v) :
    u ∈ primeDagVertices ∧ v ∈ primeDagVertices :=
  edgeList_vertices (by decide) ((primeDag4_adj u v).mp h)

/-- `primeDag4` is acyclic. -/
theorem primeDag4_isAcyclic : primeDag4.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ primeDag4_adj_lt h⟩

end Papers.arxiv_2601_07846
