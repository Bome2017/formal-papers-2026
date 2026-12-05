module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Y. Chitov, "Unwithered Majorana
   fermions in the bulk of a quantum chain", arXiv:2607.29615 (v1),
   https://arxiv.org/abs/2607.29615v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29615.MajoranaCorrelations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dirac Observables, Ordered Majorana Products, BZ Distribution, and Bulk 4-Point Correlators

Formalizes Section "Observables (Dirac fermions)", ordered Majorana product overlaps, the
Brillouin-zone edge distribution, Ising/critical/polarized limits, superconductivity and
magnetization-filling identities, and Erratum 2 on bulk 4-point Dirac correlators of
`arXiv:2607.29615v1`, proved under standard Lean axioms.

## Source correspondence (`Bulk-Majorana-DL.tex`)
- `\label{ccdagAv}`, `\label{4DCorr}`
- `\label{ADLGS}`, `\label{mzUni}`
- `\label{ProbABq}`, `\ref{MBZ}`

## Formalization Notes
- `\eqref{4DCorr}` (`Bulk-Majorana-DL.tex:354-361`) claims $\frac{1}{4}\mathfrak{G}_{ij}$ for
  $i + 1 < j$; exact value is $\frac{1}{16}\mathfrak{G}_{ij} = \frac{1}{16}\sin^4(2\theta)$,
  refuted when $\sin(2\theta) \neq 0$.
-/

public section
namespace Papers.arxiv_2607_29615
open scoped InnerProductSpace
open QuantumInformation

section PrivateHelpers
private noncomputable def siteAmp (s : Bool) (θ : ℝ) (b : Bool) : ℂ :=
  if b then (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ) else (Real.cos θ : ℂ)
private noncomputable def factorKet {N : ℕ} (f : Fin N → Bool → ℂ) : QubitSpace N :=
  WithLp.toLp 2 (fun x : Fin N → Bool ↦ ∏ j : Fin N, f j (x j))
private lemma disorderLineSpinState_eq_factorKet {N : ℕ} (s : Bool) (θ : ℝ) :
    disorderLineSpinState N s θ = factorKet (fun _ b ↦ siteAmp s θ b) := by
  ext x; simp [disorderLineSpinState_apply, factorKet, siteAmp]
private lemma inner_factorKet {N : ℕ} (f g : Fin N → Bool → ℂ) : ⟪factorKet f, factorKet g⟫_ℂ =
    ∏ j : Fin N, (starRingEnd ℂ (f j false) * g j false + starRingEnd ℂ (f j true) * g j true) := by
  rw [PiLp.inner_apply, Finset.sum_congr rfl fun x _ ↦ by
    simp only [factorKet, RCLike.inner_apply, map_prod]; rw [mul_comm, ← Finset.prod_mul_distrib]]
  simpa [Fintype.sum_bool, add_comm] using
    (Fintype.prod_sum (fun j b ↦ starRingEnd ℂ (f j b) * g j b)).symm
private lemma factorKet_update {N : ℕ} (f : Fin N → Bool → ℂ) (i : Fin N) (g : Bool → ℂ)
    (x : Fin N → Bool) : (factorKet (Function.update f i g)).ofLp x =
      g (x i) * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
  dsimp only [factorKet]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg (g (x i) * ·)
    (Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
private noncomputable def pauliAct (b : Bool) (g : Bool → ℂ) (x : Bool) : ℂ :=
  if b then -Complex.I * (bitSpin x : ℂ) * g (!x) else g (!x)
private lemma localPauli_factorKet {N : ℕ} (b : Bool) (f : Fin N → Bool → ℂ) (i : Fin N) :
    (if b then pauliYOp i else pauliXOp i) (factorKet f) =
      factorKet (Function.update f i (pauliAct b (f i))) := by
  cases b <;> ext x <;> simp only [Bool.false_eq_true, ↓reduceIte, pauliXOp_apply, pauliYOp_apply,
      factorKet_update, pauliAct] <;> dsimp only [factorKet] <;>
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), bitFlip_same] <;>
    [skip; rw [← mul_assoc]] <;> exact congrArg (_ * ·)
      (Finset.prod_congr rfl fun j hj ↦ by rw [bitFlip_ne _ (Finset.mem_erase.mp hj).1])
private lemma siteAmp_pair (s : Bool) (θ : ℝ) (b : Bool) :
    starRingEnd ℂ (siteAmp s θ false) * pauliAct b (siteAmp s θ) false +
      starRingEnd ℂ (siteAmp s θ true) * pauliAct b (siteAmp s θ) true =
      if b then 0 else (if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) := by
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  cases b <;> cases s <;> simp only [siteAmp, pauliAct, bitSpin_false, bitSpin_true,
    Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, map_mul, map_neg, map_one,
    Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_one] <;>
    first | (rw [hsin]; ring) | ring
private lemma siteAmp_self (s : Bool) (θ : ℝ) :
    starRingEnd ℂ (siteAmp s θ false) * siteAmp s θ false +
      starRingEnd ℂ (siteAmp s θ true) * siteAmp s θ true = 1 := by
  have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  cases s <;> simp only [siteAmp, Bool.false_eq_true, ↓reduceIte, map_mul, map_neg, map_one,
    Complex.conj_ofReal] <;> linear_combination h1
private lemma prod_ite_update {α : Type*} [Fintype α] [DecidableEq α] (a : α) (c : ℂ)
    (f : α → ℂ) (hf : f a = 1) : (∏ k : α, if k = a then c else f k) = c * ∏ k : α, f k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), hf, one_mul]; simp only [↓reduceIte]
  exact congrArg (c * ·) (Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1])
private lemma sum_comp_lm {N : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → QubitSpace N →ₗ[ℂ] QubitSpace N) (g : QubitSpace N →ₗ[ℂ] QubitSpace N) :
    (∑ k ∈ S, f k) ∘ₗ g = ∑ k ∈ S, f k ∘ₗ g := by ext ψ x; simp
private lemma comp_sum_lm {N : ℕ} {ι : Type*} (S : Finset ι)
    (g : QubitSpace N →ₗ[ℂ] QubitSpace N) (f : ι → QubitSpace N →ₗ[ℂ] QubitSpace N) :
    g ∘ₗ ∑ k ∈ S, f k = ∑ k ∈ S, g ∘ₗ f k := by ext ψ x; simp [map_sum]
private lemma lm_ext_eval {N : ℕ} {A B : QubitSpace N →ₗ[ℂ] QubitSpace N} (h : A = B)
    (ψ : QubitSpace N) (x : Fin N → Bool) : (A ψ).ofLp x = (B ψ).ofLp x :=
  congr_arg (fun φ : QubitSpace N ↦ φ.ofLp x) (DFunLike.congr_fun h ψ)
end PrivateHelpers

section SingleDiracObservables
/-- 1-point Dirac annihilation average (`\eqref{ccdagAv}`). -/
theorem inner_diracAnnihilateOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N s θ, diracAnnihilateOp i (disorderLineSpinState N s θ)⟫_ℂ =
      (1 / 2 : ℂ) * ⟪disorderLineSpinState N s θ, majoranaAOp i (disorderLineSpinState N s θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N s θ, diracAnnihilateOp i (disorderLineSpinState N s θ)⟫_ℂ =
      (majoranaAExpect s θ i.1 / 2 : ℂ) := by
  refine ⟨?_, ?_⟩ <;> rw [diracAnnihilateOp_apply, inner_smul_right, inner_sub_right,
    inner_smul_right, inner_majoranaBOp_disorderLineSpinState, mul_zero, sub_zero]
  rw [inner_majoranaAOp_disorderLineSpinState]; ring
/-- 1-point Dirac creation average (`\eqref{ccdagAv}`). -/
theorem inner_diracCreateOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N s θ, diracCreateOp i (disorderLineSpinState N s θ)⟫_ℂ =
      ⟪disorderLineSpinState N s θ, diracAnnihilateOp i (disorderLineSpinState N s θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N s θ, diracCreateOp i (disorderLineSpinState N s θ)⟫_ℂ =
      (1 / 2 : ℂ) * ⟪disorderLineSpinState N s θ, majoranaAOp i (disorderLineSpinState N s θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N s θ, diracCreateOp i (disorderLineSpinState N s θ)⟫_ℂ =
      (majoranaAExpect s θ i.1 / 2 : ℂ) := by
  have ha := inner_diracAnnihilateOp_disorderLineSpinState s θ i
  have h : ⟪disorderLineSpinState N s θ, diracCreateOp i (disorderLineSpinState N s θ)⟫_ℂ =
      (1 / 2 : ℂ) * ⟪disorderLineSpinState N s θ, majoranaAOp i (disorderLineSpinState N s θ)⟫_ℂ :=
    by rw [diracCreateOp_apply, inner_smul_right, inner_add_right, inner_smul_right,
      inner_majoranaBOp_disorderLineSpinState, mul_zero, add_zero]
  exact ⟨h.trans ha.1.symm, h, h.trans (ha.1.symm.trans ha.2)⟩
/-- 1-point Dirac annihilation overlap (`\eqref{ccdagOver}`). -/
theorem inner_diracAnnihilateOp_disorderLineSpinState_neg_pos {N : ℕ} (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N false θ, diracAnnihilateOp i (disorderLineSpinState N true θ)⟫_ℂ =
      -(1 / 2 : ℂ) * ⟪disorderLineSpinState N false θ,
        (Complex.I • majoranaBOp i) (disorderLineSpinState N true θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N false θ, diracAnnihilateOp i (disorderLineSpinState N true θ)⟫_ℂ =
      -(majoranaBOverlap N θ i.1 / 2 : ℂ) := by
  have ha := inner_majoranaAOp_disorderLineSpinState_neg_pos true θ i; rw [Bool.not_true] at ha
  refine ⟨?_, ?_⟩ <;> [skip; rw [← inner_I_smul_majoranaBOp_disorderLineSpinState_neg_pos θ i]]
  all_goals rw [diracAnnihilateOp_apply, inner_smul_right, inner_sub_right, ha, zero_sub, mul_neg,
    ← LinearMap.smul_apply Complex.I (majoranaBOp i)]; ring
/-- 1-point Dirac creation overlap (`\eqref{ccdagOver}`). -/
theorem inner_diracCreateOp_disorderLineSpinState_neg_pos {N : ℕ} (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N false θ, diracCreateOp i (disorderLineSpinState N true θ)⟫_ℂ =
      -⟪disorderLineSpinState N false θ, diracAnnihilateOp i (disorderLineSpinState N true θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N false θ, diracCreateOp i (disorderLineSpinState N true θ)⟫_ℂ =
      (1 / 2 : ℂ) * ⟪disorderLineSpinState N false θ,
        (Complex.I • majoranaBOp i) (disorderLineSpinState N true θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N false θ, diracCreateOp i (disorderLineSpinState N true θ)⟫_ℂ =
      (majoranaBOverlap N θ i.1 / 2 : ℂ) := by
  have ha := inner_majoranaAOp_disorderLineSpinState_neg_pos true θ i; rw [Bool.not_true] at ha
  have h : ⟪disorderLineSpinState N false θ, diracCreateOp i (disorderLineSpinState N true θ)⟫_ℂ =
      (1 / 2 : ℂ) * ⟪disorderLineSpinState N false θ,
        (Complex.I • majoranaBOp i) (disorderLineSpinState N true θ)⟫_ℂ :=
    by rw [diracCreateOp_apply, inner_smul_right, inner_add_right,
      ← LinearMap.smul_apply Complex.I (majoranaBOp i), ha, zero_add]
  exact ⟨by rw [h, (inner_diracAnnihilateOp_disorderLineSpinState_neg_pos θ i).1]; ring, h,
    by rw [h, inner_I_smul_majoranaBOp_disorderLineSpinState_neg_pos]; ring⟩
end SingleDiracObservables

section TwoPointDiracObservables
/-- Exact Majorana expansion of $c_i^\dagger c_j$ for all $i, j \in \mathrm{Fin}\,N$. -/
theorem diracCreateOp_comp_diracAnnihilateOp_eq_majorana {N : ℕ} (i j : Fin N) :
    diracCreateOp i ∘ₗ diracAnnihilateOp j = (1 / 4 : ℂ) • (majoranaAOp i ∘ₗ majoranaAOp j +
      majoranaBOp i ∘ₗ majoranaBOp j + Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j) -
      Complex.I • (majoranaAOp i ∘ₗ majoranaBOp j)) := by
  ext ψ x; simp only [diracCreateOp_def, diracAnnihilateOp_def, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.add_comp, LinearMap.comp_sub, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring
/-- Exact Majorana expansion of $c_i^\dagger c_j^\dagger$ for all $i, j \in \mathrm{Fin}\,N$. -/
theorem diracCreateOp_comp_diracCreateOp_eq_majorana {N : ℕ} (i j : Fin N) :
    diracCreateOp i ∘ₗ diracCreateOp j = (1 / 4 : ℂ) • (majoranaAOp i ∘ₗ majoranaAOp j -
      majoranaBOp i ∘ₗ majoranaBOp j + Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j) +
      Complex.I • (majoranaAOp i ∘ₗ majoranaBOp j)) := by
  ext ψ x; simp only [diracCreateOp_def, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring
private lemma inner_dirac2_expand {N : ℕ} (ψ₁ ψ₂ : QubitSpace N) (anom : Bool) (i j : Fin N)
    {cBA cAB : ℂ} (hAA : ⟪ψ₁, (majoranaAOp i ∘ₗ majoranaAOp j) ψ₂⟫_ℂ = 0)
    (hBB : ⟪ψ₁, (majoranaBOp i ∘ₗ majoranaBOp j) ψ₂⟫_ℂ = 0)
    (hBA : ⟪ψ₁, (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j)) ψ₂⟫_ℂ = cBA)
    (hAB : ⟪ψ₁, (Complex.I • (majoranaAOp i ∘ₗ majoranaBOp j)) ψ₂⟫_ℂ = cAB) :
    ⟪ψ₁, (diracCreateOp i ∘ₗ (if anom then diracCreateOp j else diracAnnihilateOp j)) ψ₂⟫_ℂ =
      (1 / 4 : ℂ) * (cBA + (if anom then cAB else -cAB)) := by
  have hBA' : Complex.I * ⟪ψ₁, (majoranaBOp i ∘ₗ majoranaAOp j) ψ₂⟫_ℂ = cBA := by
    simpa only [LinearMap.smul_apply, inner_smul_right] using hBA
  have hAB' : Complex.I * ⟪ψ₁, (majoranaAOp i ∘ₗ majoranaBOp j) ψ₂⟫_ℂ = cAB := by
    simpa only [LinearMap.smul_apply, inner_smul_right] using hAB
  cases anom <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    [rw [diracCreateOp_comp_diracAnnihilateOp_eq_majorana];
     rw [diracCreateOp_comp_diracCreateOp_eq_majorana]] <;>
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, inner_smul_right,
      inner_add_right, inner_sub_right, hAA, hBB] <;>
    [rw [← hBA', ← hAB']; rw [← hBA', ← hAB']] <;> ring
/-- 2-point normal Dirac average (`\eqref{2DAv}`). -/
theorem inner_diracCreateOp_comp_diracAnnihilateOp_of_lt {N : ℕ} (s : Bool) (θ : ℝ)
    {i j : Fin N} (hij : i < j) : ⟪disorderLineSpinState N s θ, (diracCreateOp i ∘ₗ
        diracAnnihilateOp j) (disorderLineSpinState N s θ)⟫_ℂ = (1 / 4 : ℂ) *
      ⟪disorderLineSpinState N s θ, (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j))
        (disorderLineSpinState N s θ)⟫_ℂ ∧ ⟪disorderLineSpinState N s θ, (diracCreateOp i ∘ₗ
        diracAnnihilateOp j) (disorderLineSpinState N s θ)⟫_ℂ = (1 / 4 : ℂ) *
      ((-1 : ℂ) ^ (j.1 - i.1 - 1) * (Real.sin (2 * θ) : ℂ) ^ 2 *
        (Real.cos (2 * θ) : ℂ) ^ (j.1 - i.1 - 1)) := by
  have h1 := inner_dirac2_expand _ _ false i j (inner_majoranaAOp_comp_majoranaAOp_of_ne s θ hij.ne)
    (inner_majoranaBOp_comp_majoranaBOp_of_ne s θ hij.ne) rfl
    (inner_I_smul_majoranaAOp_comp_majoranaBOp_of_lt s θ hij)
  simp only [Bool.false_eq_true, ↓reduceIte, neg_zero, add_zero] at h1
  exact ⟨h1, h1.trans (by rw [inner_I_smul_majoranaBOp_comp_majoranaAOp_of_lt s θ hij])⟩
/-- 2-point anomalous Dirac average (`\eqref{2DAv}`). -/
theorem inner_diracCreateOp_comp_diracCreateOp_of_lt {N : ℕ} (s : Bool) (θ : ℝ)
    {i j : Fin N} (hij : i < j) :
    ⟪disorderLineSpinState N s θ, (diracCreateOp i ∘ₗ diracCreateOp j)
        (disorderLineSpinState N s θ)⟫_ℂ = ⟪disorderLineSpinState N s θ,
        (diracCreateOp i ∘ₗ diracAnnihilateOp j) (disorderLineSpinState N s θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N s θ, (diracCreateOp i ∘ₗ diracCreateOp j)
        (disorderLineSpinState N s θ)⟫_ℂ = (1 / 4 : ℂ) * ⟪disorderLineSpinState N s θ,
        (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j)) (disorderLineSpinState N s θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N s θ, (diracCreateOp i ∘ₗ diracCreateOp j)
        (disorderLineSpinState N s θ)⟫_ℂ = (1 / 4 : ℂ) * ((-1 : ℂ) ^ (j.1 - i.1 - 1) *
        (Real.sin (2 * θ) : ℂ) ^ 2 * (Real.cos (2 * θ) : ℂ) ^ (j.1 - i.1 - 1)) := by
  have h1 := inner_dirac2_expand _ _ true i j (inner_majoranaAOp_comp_majoranaAOp_of_ne s θ hij.ne)
    (inner_majoranaBOp_comp_majoranaBOp_of_ne s θ hij.ne) rfl
    (inner_I_smul_majoranaAOp_comp_majoranaBOp_of_lt s θ hij)
  simp only [↓reduceIte, add_zero] at h1
  have hn := inner_diracCreateOp_comp_diracAnnihilateOp_of_lt s θ hij
  exact ⟨h1.trans hn.1.symm, h1, h1.trans (hn.1.symm.trans hn.2)⟩
/-- 2-point normal Dirac overlap (`\eqref{2DOver}`). -/
theorem inner_diracCreateOp_comp_diracAnnihilateOp_neg_pos_of_lt {N : ℕ} (θ : ℝ)
    {i j : Fin N} (hij : i < j) :
    ⟪disorderLineSpinState N false θ, (diracCreateOp i ∘ₗ diracAnnihilateOp j)
        (disorderLineSpinState N true θ)⟫_ℂ = -(1 / 4 : ℂ) * ⟪disorderLineSpinState N false θ,
        (Complex.I • (majoranaAOp i ∘ₗ majoranaBOp j)) (disorderLineSpinState N true θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N false θ, (diracCreateOp i ∘ₗ diracAnnihilateOp j)
        (disorderLineSpinState N true θ)⟫_ℂ = -(1 / 4 : ℂ) * ((-1 : ℂ) ^ (j.1 - i.1 - 1) *
        (Real.sin (2 * θ) : ℂ) ^ 2 * (Real.cos (2 * θ) : ℂ) ^ (N - j.1 + i.1 - 1)) := by
  have ha := inner_majoranaAOp_comp_majoranaAOp_neg_pos_of_ne true θ hij.ne
  have hb := inner_majoranaBOp_comp_majoranaBOp_neg_pos_of_ne true θ hij.ne
  rw [Bool.not_true] at ha hb
  have h1 := inner_dirac2_expand _ _ false i j ha hb
    (inner_I_smul_majoranaBOp_comp_majoranaAOp_neg_pos_of_lt θ hij) rfl
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, mul_neg] at h1
  exact ⟨by rw [h1]; ring,
    by rw [h1, inner_I_smul_majoranaAOp_comp_majoranaBOp_neg_pos_of_lt θ hij]; ring⟩
/-- 2-point anomalous Dirac overlap (`\eqref{2DOver}`). -/
theorem inner_diracCreateOp_comp_diracCreateOp_neg_pos_of_lt {N : ℕ} (θ : ℝ)
    {i j : Fin N} (hij : i < j) :
    ⟪disorderLineSpinState N false θ, (diracCreateOp i ∘ₗ diracCreateOp j)
        (disorderLineSpinState N true θ)⟫_ℂ = -⟪disorderLineSpinState N false θ,
        (diracCreateOp i ∘ₗ diracAnnihilateOp j) (disorderLineSpinState N true θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N false θ, (diracCreateOp i ∘ₗ diracCreateOp j)
        (disorderLineSpinState N true θ)⟫_ℂ = (1 / 4 : ℂ) * ⟪disorderLineSpinState N false θ,
        (Complex.I • (majoranaAOp i ∘ₗ majoranaBOp j)) (disorderLineSpinState N true θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N false θ, (diracCreateOp i ∘ₗ diracCreateOp j)
        (disorderLineSpinState N true θ)⟫_ℂ = (1 / 4 : ℂ) * ((-1 : ℂ) ^ (j.1 - i.1 - 1) *
        (Real.sin (2 * θ) : ℂ) ^ 2 * (Real.cos (2 * θ) : ℂ) ^ (N - j.1 + i.1 - 1)) := by
  have ha := inner_majoranaAOp_comp_majoranaAOp_neg_pos_of_ne true θ hij.ne
  have hb := inner_majoranaBOp_comp_majoranaBOp_neg_pos_of_ne true θ hij.ne
  rw [Bool.not_true] at ha hb
  have h1 := inner_dirac2_expand _ _ true i j ha hb
    (inner_I_smul_majoranaBOp_comp_majoranaAOp_neg_pos_of_lt θ hij) rfl
  simp only [↓reduceIte, zero_add] at h1
  exact ⟨by rw [h1, (inner_diracCreateOp_comp_diracAnnihilateOp_neg_pos_of_lt θ hij).1]; ring, h1,
    by rw [h1, inner_I_smul_majoranaAOp_comp_majoranaBOp_neg_pos_of_lt θ hij]⟩
end TwoPointDiracObservables

section Erratum2FourPointDirac
/-- Nearest-neighbor $a$-Majorana bilinear identity: $a_i \circ a_j = i (Y_i \circ X_j)$. -/
theorem majoranaAOp_comp_majoranaAOp_of_succ {N : ℕ} {i j : Fin N} (hj : j.1 = i.1 + 1) :
    majoranaAOp i ∘ₗ majoranaAOp j = Complex.I • (pauliYOp i ∘ₗ pauliXOp j) := by
  have hl : pauliZOp i ∘ₗ (pauliXOp i ∘ₗ pauliXOp j) = Complex.I • (pauliYOp i ∘ₗ pauliXOp j) :=
    by rw [← LinearMap.comp_assoc, pauliZOp_comp_pauliXOp_same, LinearMap.smul_comp]
  have hr : pauliZOp i ∘ₗ (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j)) =
      majoranaAOp i ∘ₗ majoranaAOp j := by
    rw [pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul]; refine LinearMap.ext fun ψ ↦ ?_
    simp only [LinearMap.neg_apply, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (majoranaAOp i), majoranaAOp_comp_majoranaBOp]
    simp only [LinearMap.neg_apply, map_neg, LinearMap.comp_apply, neg_neg,
      ← LinearMap.comp_apply (majoranaBOp i) (majoranaBOp i), majoranaBOp_comp_self,
      LinearMap.id_apply]
  rw [← hl, pauliXOp_comp_pauliXOp_of_succ hj, hr]
/-- Nearest-neighbor $b$-Majorana bilinear identity: $b_i \circ b_j = -i (X_i \circ Y_j)$. -/
theorem majoranaBOp_comp_majoranaBOp_of_succ {N : ℕ} {i j : Fin N} (hj : j.1 = i.1 + 1) :
    majoranaBOp i ∘ₗ majoranaBOp j = (-Complex.I) • (pauliXOp i ∘ₗ pauliYOp j) := by
  have hl : pauliZOp i ∘ₗ (pauliYOp i ∘ₗ pauliYOp j) = (-Complex.I) • (pauliXOp i ∘ₗ pauliYOp j) :=
    by rw [← LinearMap.comp_assoc, eq_neg_of_add_eq_zero_right
      (anticommutatorOp_pauliYOp_pauliZOp_same i), pauliYOp_comp_pauliZOp_same, neg_smul,
      LinearMap.neg_comp, LinearMap.smul_comp]
  have hr : pauliZOp i ∘ₗ ((-Complex.I) • (majoranaAOp i ∘ₗ majoranaBOp j)) =
      majoranaBOp i ∘ₗ majoranaBOp j := by
    rw [pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]; refine LinearMap.ext fun ψ ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (majoranaAOp i) (majoranaAOp i), majoranaAOp_comp_self,
      LinearMap.id_apply]
  rw [← hl, pauliYOp_comp_pauliYOp_of_succ hj, hr]
/-- Spin dimer-dimer form of $\mathfrak{G}_{ij}$ via $X_i X_{i+1} X_j X_{j+1}$. -/
theorem fourPointMajoranaCorrelator_eq_pauliXOp {N : ℕ} (s : Bool) (θ : ℝ) (i j : Fin N)
    (hi : i.1 + 1 < N) (hj : j.1 + 1 < N) : fourPointMajoranaCorrelator s θ i j hi hj =
      ⟪disorderLineSpinState N s θ, ((pauliXOp i ∘ₗ pauliXOp ⟨i.1 + 1, hi⟩) ∘ₗ
        (pauliXOp j ∘ₗ pauliXOp ⟨j.1 + 1, hj⟩)) (disorderLineSpinState N s θ)⟫_ℂ := by
  rw [fourPointMajoranaCorrelator_apply, ← pauliXOp_comp_pauliXOp_of_succ (i := i)
    (j := ⟨i.1 + 1, hi⟩) rfl, ← pauliXOp_comp_pauliXOp_of_succ (i := j) (j := ⟨j.1 + 1, hj⟩) rfl]
private lemma inner_four_localPauli {N : ℕ} (s : Bool) (θ : ℝ) {i i1 j j1 : Fin N}
    (h : i ≠ i1 ∧ i ≠ j ∧ i ≠ j1 ∧ i1 ≠ j ∧ i1 ≠ j1 ∧ j ≠ j1) (b1 b2 b3 b4 : Bool) :
    ⟪disorderLineSpinState N s θ, (((if b1 then pauliYOp i else pauliXOp i) ∘ₗ
        (if b2 then pauliYOp i1 else pauliXOp i1)) ∘ₗ ((if b3 then pauliYOp j else pauliXOp j) ∘ₗ
        (if b4 then pauliYOp j1 else pauliXOp j1))) (disorderLineSpinState N s θ)⟫_ℂ =
      if b1 || b2 || b3 || b4 then 0 else (Real.sin (2 * θ) : ℂ) ^ 4 := by
  rcases h with ⟨hi1, hij, hij1, hi1j, hi1j1, hjj1⟩
  rw [disorderLineSpinState_eq_factorKet, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, localPauli_factorKet, localPauli_factorKet, localPauli_factorKet,
    localPauli_factorKet, inner_factorKet]
  let val (b : Bool) : ℂ := if b then 0 else (if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ)
  trans ∏ k : Fin N, (if k = i then val b1 else if k = i1 then val b2 else
      if k = j then val b3 else if k = j1 then val b4 else 1)
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases h1 : k = i; · subst h1; simp [hi1, hij, hij1, val, siteAmp_pair]
    by_cases h2 : k = i1; · subst h2; simp [h1, hi1j, hi1j1, val, siteAmp_pair]
    by_cases h3 : k = j; · subst h3; simp [h1, h2, hjj1, val, siteAmp_pair]
    by_cases h4 : k = j1; · subst h4; simp [h1, h2, h3, val, siteAmp_pair]
    simp [h1, h2, h3, h4, siteAmp_self]
  · rw [prod_ite_update i _ _ (by simp [hi1, hij, hij1]), prod_ite_update i1 _ _
      (by simp [hi1j, hi1j1]), prod_ite_update j _ _ (by simp [hjj1]), prod_ite_update j1 _ _ rfl,
      Finset.prod_const_one, mul_one]
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases s <;> simp [val] <;> ring
private lemma dirac_succ_pauli {N : ℕ} (anom : Bool) {u v : Fin N} (hv : v.1 = u.1 + 1) :
    diracCreateOp u ∘ₗ (if anom then diracCreateOp v else diracAnnihilateOp v) =
      (1 / 4 : ℂ) • ∑ b1 : Bool, ∑ b2 : Bool,
        (if b1 then if b2 then (if anom then (-1 : ℂ) else 1) else Complex.I
          else if b2 then (if anom then Complex.I else -Complex.I) else 1) •
        ((if b1 then pauliYOp u else pauliXOp u) ∘ₗ (if b2 then pauliYOp v else pauliXOp v)) := by
  have hIAB : Complex.I • (majoranaAOp u ∘ₗ majoranaBOp v) = -(pauliYOp u ∘ₗ pauliYOp v) :=
    by rw [pauliYOp_comp_pauliYOp_of_succ hv, neg_smul, neg_neg]
  cases anom <;> simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_smul] <;>
    [rw [diracCreateOp_comp_diracAnnihilateOp_eq_majorana];
     rw [diracCreateOp_comp_diracCreateOp_eq_majorana]] <;>
    rw [majoranaAOp_comp_majoranaAOp_of_succ hv, majoranaBOp_comp_majoranaBOp_of_succ hv,
      ← pauliXOp_comp_pauliXOp_of_succ hv, hIAB] <;> (ext ψ x; simp; ring)
private lemma inner_fourPointDirac_val {N : ℕ} (s : Bool) (θ : ℝ) (anom : Bool)
    {i i1 j j1 : Fin N} (hi1 : i1.1 = i.1 + 1) (hj1 : j1.1 = j.1 + 1) (hij : i1.1 < j.1) :
    ⟪disorderLineSpinState N s θ,
      ((diracCreateOp i ∘ₗ (if anom then diracCreateOp i1 else diracAnnihilateOp i1)) ∘ₗ
      (diracCreateOp j ∘ₗ (if anom then diracCreateOp j1 else diracAnnihilateOp j1)))
      (disorderLineSpinState N s θ)⟫_ℂ = (1 / 16 : ℂ) * (Real.sin (2 * θ) : ℂ) ^ 4 := by
  have h4p := inner_four_localPauli s θ (i := i) (i1 := i1) (j := j) (j1 := j1)
    ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
     Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
  rw [dirac_succ_pauli anom hi1, dirac_succ_pauli anom hj1, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_right,
    inner_smul_right]; simp_rw [sum_comp_lm, LinearMap.smul_comp, comp_sum_lm, LinearMap.comp_smul]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right, h4p]
  cases anom <;> simp <;> ring
/-- Erratum 2 repaired 4-point normal Dirac correlator (`\eqref{4DCorr}`). -/
theorem inner_diracFourPointNormal_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hi : i.1 + 1 < N) (hj : j.1 + 1 < N) (hij : i.1 + 1 < j.1) :
    let i1 : Fin N := ⟨i.1 + 1, hi⟩; let j1 : Fin N := ⟨j.1 + 1, hj⟩
    ⟪disorderLineSpinState N s θ, ((diracCreateOp i ∘ₗ diracAnnihilateOp i1) ∘ₗ (diracCreateOp j ∘ₗ
      diracAnnihilateOp j1)) (disorderLineSpinState N s θ)⟫_ℂ = ⟪disorderLineSpinState N s θ,
        (diracCreateOp i ∘ₗ diracAnnihilateOp i1) (disorderLineSpinState N s θ)⟫_ℂ *
      ⟪disorderLineSpinState N s θ, (diracCreateOp j ∘ₗ diracAnnihilateOp j1)
        (disorderLineSpinState N s θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N s θ, ((diracCreateOp i ∘ₗ diracAnnihilateOp i1) ∘ₗ (diracCreateOp j ∘ₗ
      diracAnnihilateOp j1)) (disorderLineSpinState N s θ)⟫_ℂ =
      (1 / 16 : ℂ) * fourPointMajoranaCorrelator s θ i j hi hj ∧
    ⟪disorderLineSpinState N s θ, ((diracCreateOp i ∘ₗ diracAnnihilateOp i1) ∘ₗ (diracCreateOp j ∘ₗ
      diracAnnihilateOp j1)) (disorderLineSpinState N s θ)⟫_ℂ =
      (1 / 16 : ℂ) * (Real.sin (2 * θ) : ℂ) ^ 4 := by
  intro i1 j1; have hv := inner_fourPointDirac_val s θ false (i := i) (i1 := i1) (j := j)
    (j1 := j1) rfl rfl hij; simp only [Bool.false_eq_true, ↓reduceIte] at hv
  refine ⟨?_, by rw [hv, (fourPointMajoranaCorrelator_eq s θ hi hj hij).2], hv⟩
  rw [hv, (inner_diracCreateOp_comp_diracAnnihilateOp_of_lt s θ (Nat.lt_succ_self i.1)).2,
    (inner_diracCreateOp_comp_diracAnnihilateOp_of_lt s θ (Nat.lt_succ_self j.1)).2]
  simp [i1, j1]; ring
/-- Erratum 2 repaired 4-point anomalous Dirac correlator (`\eqref{4DCorr}`). -/
theorem inner_diracFourPointAnomalous_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ)
    {i j : Fin N} (hi : i.1 + 1 < N) (hj : j.1 + 1 < N) (hij : i.1 + 1 < j.1) :
    let i1 : Fin N := ⟨i.1 + 1, hi⟩; let j1 : Fin N := ⟨j.1 + 1, hj⟩
    ⟪disorderLineSpinState N s θ, ((diracCreateOp i ∘ₗ diracCreateOp i1) ∘ₗ (diracCreateOp j ∘ₗ
      diracCreateOp j1)) (disorderLineSpinState N s θ)⟫_ℂ = ⟪disorderLineSpinState N s θ,
        (diracCreateOp i ∘ₗ diracCreateOp i1) (disorderLineSpinState N s θ)⟫_ℂ *
      ⟪disorderLineSpinState N s θ, (diracCreateOp j ∘ₗ diracCreateOp j1)
        (disorderLineSpinState N s θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N s θ, ((diracCreateOp i ∘ₗ diracCreateOp i1) ∘ₗ (diracCreateOp j ∘ₗ
      diracCreateOp j1)) (disorderLineSpinState N s θ)⟫_ℂ =
      (1 / 16 : ℂ) * fourPointMajoranaCorrelator s θ i j hi hj ∧
    ⟪disorderLineSpinState N s θ, ((diracCreateOp i ∘ₗ diracCreateOp i1) ∘ₗ (diracCreateOp j ∘ₗ
      diracCreateOp j1)) (disorderLineSpinState N s θ)⟫_ℂ =
      (1 / 16 : ℂ) * (Real.sin (2 * θ) : ℂ) ^ 4 := by
  intro i1 j1; have hv := inner_fourPointDirac_val s θ true (i := i) (i1 := i1) (j := j)
    (j1 := j1) rfl rfl hij; simp only [↓reduceIte] at hv
  refine ⟨?_, by rw [hv, (fourPointMajoranaCorrelator_eq s θ hi hj hij).2], hv⟩
  rw [hv, (inner_diracCreateOp_comp_diracCreateOp_of_lt s θ (Nat.lt_succ_self i.1)).2.2,
    (inner_diracCreateOp_comp_diracCreateOp_of_lt s θ (Nat.lt_succ_self j.1)).2.2]
  simp [i1, j1]; ring
private lemma ne_quarter_fourPointMajorana {N : ℕ} (s : Bool) {θ : ℝ} (hθ : Real.sin (2 * θ) ≠ 0)
    {i j : Fin N} (hi : i.1 + 1 < N) (hj : j.1 + 1 < N) (hij : i.1 + 1 < j.1) (x : ℂ)
    (hx : x = (1 / 16 : ℂ) * fourPointMajoranaCorrelator s θ i j hi hj) :
    x ≠ (1 / 4 : ℂ) * fourPointMajoranaCorrelator s θ i j hi hj := fun hEq ↦ by
  rw [hx] at hEq; have hGne : fourPointMajoranaCorrelator s θ i j hi hj ≠ 0 := by
    rw [(fourPointMajoranaCorrelator_eq s θ hi hj hij).2]
    exact pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hθ)
  have hcoeff : (1 / 16 : ℂ) = 1 / 4 := mul_right_cancel₀ hGne hEq; norm_num at hcoeff
/-- Erratum 2 refutation of `\eqref{4DCorr}` for the 4-point normal correlator. -/
theorem inner_diracFourPointNormal_ne_quarter_fourPointMajorana {N : ℕ} (s : Bool) {θ : ℝ}
    (hθ : Real.sin (2 * θ) ≠ 0) {i j : Fin N} (hi : i.1 + 1 < N) (hj : j.1 + 1 < N)
    (hij : i.1 + 1 < j.1) :
    let i1 : Fin N := ⟨i.1 + 1, hi⟩; let j1 : Fin N := ⟨j.1 + 1, hj⟩
    ⟪disorderLineSpinState N s θ, ((diracCreateOp i ∘ₗ diracAnnihilateOp i1) ∘ₗ (diracCreateOp j ∘ₗ
      diracAnnihilateOp j1)) (disorderLineSpinState N s θ)⟫_ℂ ≠
      (1 / 4 : ℂ) * fourPointMajoranaCorrelator s θ i j hi hj :=
  ne_quarter_fourPointMajorana s hθ hi hj hij _
    (inner_diracFourPointNormal_disorderLineSpinState s θ hi hj hij).2.1
/-- Erratum 2 refutation of `\eqref{4DCorr}` for the 4-point anomalous correlator. -/
theorem inner_diracFourPointAnomalous_ne_quarter_fourPointMajorana {N : ℕ} (s : Bool) {θ : ℝ}
    (hθ : Real.sin (2 * θ) ≠ 0) {i j : Fin N} (hi : i.1 + 1 < N) (hj : j.1 + 1 < N)
    (hij : i.1 + 1 < j.1) :
    let i1 : Fin N := ⟨i.1 + 1, hi⟩; let j1 : Fin N := ⟨j.1 + 1, hj⟩
    ⟪disorderLineSpinState N s θ, ((diracCreateOp i ∘ₗ diracCreateOp i1) ∘ₗ (diracCreateOp j ∘ₗ
      diracCreateOp j1)) (disorderLineSpinState N s θ)⟫_ℂ ≠
      (1 / 4 : ℂ) * fourPointMajoranaCorrelator s θ i j hi hj :=
  ne_quarter_fourPointMajorana s hθ hi hj hij _
    (inner_diracFourPointAnomalous_disorderLineSpinState s θ hi hj hij).2.1
/-- Explicit numerical witness for Erratum 2 at $N = 4$, $\theta = \pi/4$, $i = 0$, $j = 2$. -/
theorem fourPointDirac_erratum2_witness :
    ⟪disorderLineSpinState 4 true (Real.pi / 4), ((diracCreateOp (0 : Fin 4) ∘ₗ
        diracAnnihilateOp 1) ∘ₗ (diracCreateOp 2 ∘ₗ diracAnnihilateOp 3))
        (disorderLineSpinState 4 true (Real.pi / 4))⟫_ℂ = (1 / 16 : ℂ) ∧
    ⟪disorderLineSpinState 4 true (Real.pi / 4), ((diracCreateOp (0 : Fin 4) ∘ₗ
        diracCreateOp 1) ∘ₗ (diracCreateOp 2 ∘ₗ diracCreateOp 3))
        (disorderLineSpinState 4 true (Real.pi / 4))⟫_ℂ = (1 / 16 : ℂ) ∧
    fourPointMajoranaCorrelator true (Real.pi / 4) (0 : Fin 4) 2 (by decide) (by decide) = 1 ∧
    ⟪disorderLineSpinState 4 true (Real.pi / 4), ((diracCreateOp (0 : Fin 4) ∘ₗ
        diracAnnihilateOp 1) ∘ₗ (diracCreateOp 2 ∘ₗ diracAnnihilateOp 3))
        (disorderLineSpinState 4 true (Real.pi / 4))⟫_ℂ ≠ (1 / 4 : ℂ) *
        fourPointMajoranaCorrelator true (Real.pi / 4) (0 : Fin 4) 2 (by decide) (by decide) := by
  have hsin : Real.sin (2 * (Real.pi / 4)) = 1 :=
    by rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hn := (inner_diracFourPointNormal_disorderLineSpinState (N := 4) true (Real.pi / 4)
    (i := 0) (j := 2) (by decide) (by decide) (by decide)).2.2
  have ha := (inner_diracFourPointAnomalous_disorderLineSpinState (N := 4) true (Real.pi / 4)
    (i := 0) (j := 2) (by decide) (by decide) (by decide)).2.2
  have hG := (fourPointMajoranaCorrelator_eq (N := 4) true (Real.pi / 4) (i := 0) (j := 2)
    (by decide) (by decide) (by decide)).2
  rw [hsin, Complex.ofReal_one, one_pow, mul_one] at hn ha; rw [hsin, Complex.ofReal_one,
    one_pow] at hG
  exact ⟨hn, ha, hG, inner_diracFourPointNormal_ne_quarter_fourPointMajorana true
    (by rw [hsin]; exact one_ne_zero) (by decide) (by decide) (by decide)⟩
/-- Joint non-vacuity of the Erratum 2 refutation hypotheses. -/
theorem erratum2_hypotheses_nonvacuous : ∃ (N : ℕ) (_ : Bool) (θ : ℝ) (i j : Fin N),
    i.1 + 1 < N ∧ j.1 + 1 < N ∧ Real.sin (2 * θ) ≠ 0 ∧ i.1 + 1 < j.1 :=
  ⟨4, true, Real.pi / 4, 0, 2, by decide, by decide,
    by rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]; exact one_ne_zero,
    by decide⟩
end Erratum2FourPointDirac

section OrderedMajoranaProducts
/-- Local operator $\hat A_i = c_0 I + c_1 a_i + c_2 b_i + c_3 (i b_i a_i)$ (`\eqref{AB}`). -/
noncomputable def localMajoranaOp {N : ℕ} (c₀ c₁ c₂ c₃ : ℝ) (i : Fin N) :
    QubitSpace N →ₗ[ℂ] QubitSpace N := (c₀ : ℂ) • LinearMap.id + (c₁ : ℂ) • majoranaAOp i +
  (c₂ : ℂ) • majoranaBOp i + (c₃ : ℂ) • (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i))
/-- Definitional expansion of `localMajoranaOp`. -/
lemma localMajoranaOp_def {N : ℕ} (c₀ c₁ c₂ c₃ : ℝ) (i : Fin N) :
    localMajoranaOp c₀ c₁ c₂ c₃ i = (c₀ : ℂ) • LinearMap.id + (c₁ : ℂ) • majoranaAOp i +
      (c₂ : ℂ) • majoranaBOp i + (c₃ : ℂ) • (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i)) := by
  dsimp only [localMajoranaOp]
/-- Evaluation of `localMajoranaOp c₀ c₁ c₂ c₃ i` on a state vector. -/
@[simp, grind =]
lemma localMajoranaOp_apply {N : ℕ} (c₀ c₁ c₂ c₃ : ℝ) (i : Fin N) (ψ : QubitSpace N) :
    localMajoranaOp c₀ c₁ c₂ c₃ i ψ = (c₀ : ℂ) • ψ + (c₁ : ℂ) • majoranaAOp i ψ +
      (c₂ : ℂ) • majoranaBOp i ψ + (c₃ : ℂ) • (Complex.I • (majoranaBOp i (majoranaAOp i ψ))) := by
  rw [localMajoranaOp_def]; rfl
/-- Every `localMajoranaOp c₀ c₁ c₂ c₃ i` with real coefficients is self-adjoint (`\eqref{AB}`). -/
theorem isSymmetric_localMajoranaOp {N : ℕ} (c₀ c₁ c₂ c₃ : ℝ) (i : Fin N) :
    (localMajoranaOp c₀ c₁ c₂ c₃ i).IsSymmetric := by
  have rsm (r : ℝ) {T : QubitSpace N →ₗ[ℂ] QubitSpace N} (hT : T.IsSymmetric) :
      ((r : ℂ) • T).IsSymmetric := fun ψ φ ↦ by
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT ψ φ]
  rw [localMajoranaOp_def, ← pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp]
  exact (((rsm c₀ fun _ _ ↦ rfl).add (rsm c₁ (isSymmetric_majoranaAOp i))).add
    (rsm c₂ (isSymmetric_majoranaBOp i))).add (rsm c₃ (isSymmetric_pauliZOp i))
/-- Ordered Majorana state $|A\rangle = \hat A_0 \cdots \hat A_{N-1} |0\rangle$
(`\eqref{ADLGS}`). -/
noncomputable def orderedMajoranaProductState {N : ℕ} (c₀ c₁ c₂ c₃ : Fin N → ℝ) : QubitSpace N :=
  (List.ofFn (fun i : Fin N ↦ localMajoranaOp (c₀ i) (c₁ i) (c₂ i) (c₃ i) i)).foldr
    (· ∘ₗ ·) LinearMap.id (fockVacuumState N)
/-- Definitional expansion of `orderedMajoranaProductState`. -/
lemma orderedMajoranaProductState_def {N : ℕ} (c₀ c₁ c₂ c₃ : Fin N → ℝ) :
    orderedMajoranaProductState c₀ c₁ c₂ c₃ = (List.ofFn (fun i : Fin N ↦
      localMajoranaOp (c₀ i) (c₁ i) (c₂ i) (c₃ i) i)).foldr (· ∘ₗ ·) LinearMap.id
      (fockVacuumState N) := by dsimp only [orderedMajoranaProductState]
private lemma fockVacuumState_eq_factorKet (N : ℕ) :
    fockVacuumState N = factorKet (fun _ b ↦ if b then 1 else 0) := by
  ext x; simp only [fockVacuumState_apply, factorKet]; split_ifs with hx
  · subst hx; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx; exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Bool.eq_false_iff.mpr (by simpa using hi)])).symm
private lemma jw_factorKet_of_vac {N : ℕ} (i : Fin N) (f : Fin N → Bool → ℂ)
    (hf : ∀ j : Fin N, j.1 < i.1 → f j false = 0) :
    jordanWignerStringOp i.1 (factorKet f) = ((-1 : ℂ) ^ i.1) • factorKet f := by
  ext x; simp only [jordanWignerStringOp_apply, PiLp.smul_apply, smul_eq_mul, factorKet]
  by_cases hx : ∀ j : Fin N, j.1 < i.1 → x j = true
  · have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1) = Finset.Iio i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]; rfl
    rw [hfilt]; trans (∏ _j ∈ Finset.Iio i, (-1 : ℂ)) * ∏ j, f j (x j)
    · exact congrArg (· * _) (Finset.prod_congr rfl fun j hj ↦ by
        have hji : j < i := Finset.mem_Iio.mp hj
        rw [hx j hji, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one])
    · simp [Fin.card_Iio]
  · push Not at hx; rcases hx with ⟨j, hji, hxf⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Bool.eq_false_iff.mpr hxf, hf j hji]),
      mul_zero, mul_zero]
private lemma localMajoranaOp_factorKet {N : ℕ} (c₀ c₁ c₂ c₃ : ℝ) (i : Fin N)
    (f : Fin N → Bool → ℂ) (hfi : f i = fun b ↦ if b then 1 else 0)
    (hf : ∀ j : Fin N, j.1 < i.1 → f j false = 0) :
    localMajoranaOp c₀ c₁ c₂ c₃ i (factorKet f) = factorKet (Function.update f i
      (fun b ↦ if b then (c₀ - c₃ : ℂ) else (c₁ : ℂ) - Complex.I * (c₂ : ℂ))) := by
  have jw_cancel (b : Bool) : (if b then majoranaBOp i else majoranaAOp i) (factorKet f) =
      (if b then pauliYOp i else pauliXOp i) (factorKet f) := by
    have hp := localPauli_factorKet b f i
    have hup : ∀ j : Fin N, j.1 < i.1 → Function.update f i (pauliAct b (f i)) j false = 0 :=
      fun j hj ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega))]; exact hf j hj
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> [rw [majoranaAOp_apply];
      rw [majoranaBOp_apply]] <;> rw [hp, jw_factorKet_of_vac i _ hup, smul_smul, ← mul_pow] <;>
      simp
  have ha := jw_cancel false; have hb := jw_cancel true
  simp only [Bool.false_eq_true, ↓reduceIte] at ha hb
  have hz : pauliZOp i (factorKet f) =
      factorKet (Function.update f i (fun b ↦ if b then -1 else 0)) := by
    ext x; simp only [pauliZOp_apply, factorKet_update]; dsimp only [factorKet]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hfi, ← mul_assoc]
    cases x i <;> simp [bitSpin_false, bitSpin_true]
  rw [localMajoranaOp_def, ← pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, ha, hb, hz]
  rw [show pauliXOp i (factorKet f) = (if false then pauliYOp i else pauliXOp i) (factorKet f)
      from rfl, localPauli_factorKet, show pauliYOp i (factorKet f) =
      (if true then pauliYOp i else pauliXOp i) (factorKet f) from rfl, localPauli_factorKet]
  ext x; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, factorKet_update]
  dsimp only [factorKet]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [pauliAct, hfi]; cases x i <;> simp [bitSpin_false] <;> ring
private lemma localMajoranaOp_single_apply (c₀ c₁ c₂ c₃ : ℝ) (b : Bool) :
    (localMajoranaOp c₀ c₁ c₂ c₃ (0 : Fin 1) (fockVacuumState 1)).ofLp (fun _ ↦ b) =
      if b then (c₀ - c₃ : ℂ) else (c₁ : ℂ) - Complex.I * (c₂ : ℂ) := by
  rw [fockVacuumState_eq_factorKet, localMajoranaOp_factorKet c₀ c₁ c₂ c₃ 0 _ rfl
    (fun j hj ↦ by omega)]; simp [factorKet]
/-- Product factorization of ordered Majorana states (`\eqref{ADLGS}`). -/
theorem orderedMajoranaProductState_eq_product {N : ℕ} (c₀ c₁ c₂ c₃ : Fin N → ℝ) :
    orderedMajoranaProductState c₀ c₁ c₂ c₃ = WithLp.toLp 2 (fun x : Fin N → Bool ↦
      ∏ i : Fin N, (localMajoranaOp (c₀ i) (c₁ i) (c₂ i) (c₃ i) (0 : Fin 1)
        (fockVacuumState 1)).ofLp (fun _ ↦ x i)) := by
  let site (i : Fin N) (b : Bool) : ℂ :=
    if b then (c₀ i - c₃ i : ℂ) else (c₁ i : ℂ) - Complex.I * (c₂ i : ℂ)
  have hfold (L : List (Fin N)) (hL : L.Pairwise (· < ·)) :
      (L.map (fun i ↦ localMajoranaOp (c₀ i) (c₁ i) (c₂ i) (c₃ i) i)).foldr (· ∘ₗ ·)
        LinearMap.id (fockVacuumState N) =
      factorKet (fun m b ↦ if m ∈ L then site m b else if b then 1 else 0) := by
    induction L with
    | nil => simp [fockVacuumState_eq_factorKet]
    | cons i t ih =>
      rw [List.pairwise_cons] at hL; rw [List.map_cons, List.foldr_cons, LinearMap.comp_apply,
        ih hL.2, localMajoranaOp_factorKet (c₀ i) (c₁ i) (c₂ i) (c₃ i) i _
          (funext fun b ↦ ite_eq_right_iff.mpr fun hi ↦ absurd hi (fun h ↦ (hL.1 i h).ne rfl))
          (fun j hj ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (hL.1 j h) (not_lt.mpr hj.le)]; rfl)]
      congr 1; funext m b; by_cases hm : m = i <;> simp [hm, site]
  rw [orderedMajoranaProductState_def, List.ofFn_eq_map,
    hfold (List.finRange N) (List.sortedLT_finRange N).pairwise]
  ext x; simp only [factorKet, List.mem_finRange, ↓reduceIte]
  exact Finset.prod_congr rfl fun i _ ↦ (localMajoranaOp_single_apply _ _ _ _ (x i)).symm
/-- Coordinate evaluation of `orderedMajoranaProductState`. -/
@[simp, grind =]
lemma orderedMajoranaProductState_apply {N : ℕ} (c₀ c₁ c₂ c₃ : Fin N → ℝ) (x : Fin N → Bool) :
    (orderedMajoranaProductState c₀ c₁ c₂ c₃).ofLp x =
      ∏ i : Fin N, if x i then (c₀ i - c₃ i : ℂ) else (c₁ i : ℂ) - Complex.I * (c₂ i : ℂ) := by
  simp only [orderedMajoranaProductState_eq_product]
  exact Finset.prod_congr rfl fun i _ ↦ localMajoranaOp_single_apply _ _ _ _ (x i)
/-- Product inner-product formula (`\eqref{AB}`). -/
theorem inner_orderedMajoranaProductState {N : ℕ} (b₀ b₁ b₂ b₃ a₀ a₁ a₂ a₃ : Fin N → ℝ) :
    ⟪orderedMajoranaProductState b₀ b₁ b₂ b₃, orderedMajoranaProductState a₀ a₁ a₂ a₃⟫_ℂ =
      ∏ n : Fin N, ⟪fockVacuumState 1, (localMajoranaOp (b₀ n) (b₁ n) (b₂ n) (b₃ n) (0 : Fin 1) ∘ₗ
        localMajoranaOp (a₀ n) (a₁ n) (a₂ n) (a₃ n) (0 : Fin 1)) (fockVacuumState 1)⟫_ℂ := by
  rw [orderedMajoranaProductState_eq_product, orderedMajoranaProductState_eq_product,
    PiLp.inner_apply, Finset.sum_congr rfl fun x _ ↦ by
      simp only [RCLike.inner_apply, map_prod]; rw [mul_comm, ← Finset.prod_mul_distrib],
    (Fintype.prod_sum (fun n b ↦ starRingEnd ℂ ((localMajoranaOp (b₀ n) (b₁ n) (b₂ n) (b₃ n)
      (0 : Fin 1) (fockVacuumState 1)).ofLp (fun _ ↦ b)) * ((localMajoranaOp (a₀ n) (a₁ n) (a₂ n)
      (a₃ n) (0 : Fin 1) (fockVacuumState 1)).ofLp (fun _ ↦ b)))).symm]
  have hbij : Function.Bijective (fun b : Bool ↦ fun _ : Fin 1 ↦ b) :=
    ⟨fun _ _ h ↦ congr_fun h 0, fun f ↦ ⟨f 0, funext fun i ↦ by rw [Fin.eq_zero i]⟩⟩
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [LinearMap.comp_apply, ← isSymmetric_localMajoranaOp (b₀ n) (b₁ n) (b₂ n) (b₃ n) (0 : Fin 1)
      (fockVacuumState 1) (localMajoranaOp (a₀ n) (a₁ n) (a₂ n) (a₃ n) (0 : Fin 1)
        (fockVacuumState 1)),
    PiLp.inner_apply, ← Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl)]
  simp only [Fintype.sum_bool, RCLike.inner_apply]; ring
/-- Local flip rule: $i b_i |\Psi^s\rangle = -a_i (Z_i |\Psi^s\rangle)$. -/
theorem I_smul_majoranaBOp_disorderLineSpinState_site {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    (Complex.I • majoranaBOp i) (disorderLineSpinState N s θ) =
      -majoranaAOp i (pauliZOp i (disorderLineSpinState N s θ)) := by
  have h : Complex.I • majoranaBOp i = -(majoranaAOp i ∘ₗ pauliZOp i) := by
    rw [pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp, LinearMap.comp_smul,
      ← LinearMap.comp_assoc, majoranaAOp_comp_majoranaBOp, LinearMap.neg_comp,
      LinearMap.comp_assoc, majoranaAOp_comp_self, LinearMap.comp_id, smul_neg, neg_neg]
  exact DFunLike.congr_fun h _
/-- Single-site specialization: $i b_0 |\Psi^\pm_0\rangle = -a_0 |\Psi^\mp_0\rangle$. -/
theorem I_smul_majoranaBOp_disorderLineSpinState_single (s : Bool) (θ : ℝ) :
    (Complex.I • majoranaBOp (0 : Fin 1)) (disorderLineSpinState 1 s θ) =
      -majoranaAOp (0 : Fin 1) (disorderLineSpinState 1 (!s) θ) := by
  have hz : pauliZOp (0 : Fin 1) (disorderLineSpinState 1 s θ) =
      disorderLineSpinState 1 (!s) θ := by
    rw [pauliZOp_disorderLineSpinState]; ext x
    simp [disorderLineSpinState_apply, Subsingleton.elim _ (0 : Fin 1)]
  rw [I_smul_majoranaBOp_disorderLineSpinState_site, hz]
end OrderedMajoranaProducts

section SuperconductivityAndFilling
/-- Superconductivity operator $c_i^\dagger c_j^\dagger + \mathrm{h.c.}$ (`\eqref{Osc}`). -/
noncomputable def diracSuperconductivityOp {N : ℕ} (i j : Fin N) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  diracCreateOp i ∘ₗ diracCreateOp j + LinearMap.adjoint (diracCreateOp i ∘ₗ diracCreateOp j)
/-- Definitional expansion of `diracSuperconductivityOp`. -/
lemma diracSuperconductivityOp_def {N : ℕ} (i j : Fin N) : diracSuperconductivityOp i j =
    diracCreateOp i ∘ₗ diracCreateOp j + LinearMap.adjoint (diracCreateOp i ∘ₗ diracCreateOp j) :=
  by dsimp only [diracSuperconductivityOp]
/-- Evaluation of `diracSuperconductivityOp` on a state vector. -/
@[simp, grind =]
lemma diracSuperconductivityOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    diracSuperconductivityOp i j ψ =
      diracCreateOp i (diracCreateOp j ψ) + diracAnnihilateOp j (diracAnnihilateOp i ψ) := by
  rw [diracSuperconductivityOp_def, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.adjoint_comp, adjoint_diracCreateOp, adjoint_diracCreateOp, LinearMap.comp_apply]
/-- Majorana form of superconductivity operator (`\eqref{Osc}`). -/
theorem diracSuperconductivityOp_eq_majorana {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    diracSuperconductivityOp i j =
      (Complex.I / 2) • (majoranaBOp i ∘ₗ majoranaAOp j + majoranaAOp i ∘ₗ majoranaBOp j) := by
  rw [diracSuperconductivityOp_def, LinearMap.adjoint_comp, adjoint_diracCreateOp,
    adjoint_diracCreateOp, diracCreateOp_comp_diracCreateOp_eq_majorana]
  have h2 : diracAnnihilateOp j ∘ₗ diracAnnihilateOp i = (1 / 4 : ℂ) •
      (majoranaAOp j ∘ₗ majoranaAOp i - majoranaBOp j ∘ₗ majoranaBOp i -
        Complex.I • (majoranaBOp j ∘ₗ majoranaAOp i) -
        Complex.I • (majoranaAOp j ∘ₗ majoranaBOp i)) := by
    ext ψ x; simp only [diracAnnihilateOp_def, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring_nf
    rw [Complex.I_sq]; ring
  rw [h2, majoranaAOp_comp_majoranaAOp_of_ne hij.symm, majoranaBOp_comp_majoranaBOp_of_ne hij.symm,
    majoranaBOp_comp_majoranaAOp j i, majoranaAOp_comp_majoranaBOp j i]; ext ψ x; simp; ring
/-- Superconductivity parameter on the disorder line (`\eqref{OscDL}`). -/
theorem inner_diracSuperconductivityOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ)
    (i : Fin N) (hi : i.1 + 1 < N) :
    let i1 : Fin N := ⟨i.1 + 1, hi⟩
    ⟪disorderLineSpinState N s θ, diracSuperconductivityOp i i1 (disorderLineSpinState N s θ)⟫_ℂ =
      (1 / 2 : ℂ) * ⟪disorderLineSpinState N s θ,
        (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i1)) (disorderLineSpinState N s θ)⟫_ℂ ∧
    ⟪disorderLineSpinState N s θ, diracSuperconductivityOp i i1 (disorderLineSpinState N s θ)⟫_ℂ =
      ((Real.sin (2 * θ) ^ 2 / 2 : ℝ) : ℂ) ∧
    ⟪disorderLineSpinState N s θ, diracSuperconductivityOp i i1 (disorderLineSpinState N s θ)⟫_ℂ =
      ((majoranaAExpect s θ 0 ^ 2 / 2 : ℝ) : ℂ) ∧
    ⟪disorderLineSpinState N s θ, diracSuperconductivityOp i i1 (disorderLineSpinState N s θ)⟫_ℂ =
      ((disorderLineGamma θ / (1 + disorderLineGamma θ) : ℝ) : ℂ) := by
  intro i1
  have h1 : ⟪disorderLineSpinState N s θ, diracSuperconductivityOp i i1
      (disorderLineSpinState N s θ)⟫_ℂ = (1 / 2 : ℂ) * ⟪disorderLineSpinState N s θ,
      (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i1)) (disorderLineSpinState N s θ)⟫_ℂ := by
    rw [diracSuperconductivityOp_eq_majorana (Fin.ne_of_val_ne (by dsimp [i1]; omega)),
      show (Complex.I / 2) • (majoranaBOp i ∘ₗ majoranaAOp i1 + majoranaAOp i ∘ₗ majoranaBOp i1) =
        (1 / 2 : ℂ) • (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp i1) +
          Complex.I • (majoranaAOp i ∘ₗ majoranaBOp i1)) by ext ψ x; simp; ring,
      LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right, inner_add_right,
      inner_I_smul_majoranaAOp_comp_majoranaBOp_of_lt s θ (Nat.lt_succ_self i.1), add_zero]
  have h2 : ⟪disorderLineSpinState N s θ, diracSuperconductivityOp i i1
      (disorderLineSpinState N s θ)⟫_ℂ = ((Real.sin (2 * θ) ^ 2 / 2 : ℝ) : ℂ) := by
    rw [h1, inner_I_smul_majoranaBOp_comp_majoranaAOp_succ s θ i hi]; push_cast; ring
  refine ⟨h1, h2, h2.trans (by rw [majoranaAExpect_apply]; cases s <;> simp), h2.trans ?_⟩
  have hden : 1 + Real.cos (2 * θ) ^ 2 ≠ 0 := by positivity
  rw [one_add_disorderLineGamma, disorderLineGamma_apply]; congr 1; field_simp [hden]
/-- Local spin-filling relation $Z_i = 2 c_i^\dagger c_i - I$ (`\eqref{mzUni}`). -/
theorem pauliZOp_eq_two_diracNumber_sub_id {N : ℕ} (i : Fin N) :
    pauliZOp i = (2 : ℂ) • (diracCreateOp i ∘ₗ diracAnnihilateOp i) - LinearMap.id := by
  rw [diracCreateOp_comp_diracAnnihilateOp i]; ext ψ x; simp
/-- Total $z$-magnetization identity $\sum_i Z_i = 2 \hat N_F - N I$ (`\eqref{mzUni}`). -/
theorem sum_pauliZOp_eq_two_totalFermionNumber_sub (N : ℕ) :
    ∑ i : Fin N, pauliZOp i = (2 : ℂ) • totalFermionNumberOp N - (N : ℂ) • LinearMap.id := by
  rw [totalFermionNumberOp_def, Finset.smul_sum]; simp_rw [pauliZOp_eq_two_diracNumber_sub_id,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
/-- Magnetization-filling relation (`\eqref{mzUni}`): for $N > 0$, $m_z = 2\bar n - 1$. -/
theorem inner_sum_pauliZOp_div_eq_two_filling_sub_one {N : ℕ} (hN : 0 < N) {ψ : QubitSpace N}
    (hψ : IsNormalizedState ψ) : ⟪ψ, (∑ i : Fin N, pauliZOp i) ψ⟫_ℂ / (N : ℂ) =
      2 * (⟪ψ, totalFermionNumberOp N ψ⟫_ℂ / (N : ℂ)) - 1 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hself : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [sum_pauliZOp_eq_two_totalFermionNumber_sub, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    hself, mul_one]; field_simp [hNc]
end SuperconductivityAndFilling

section BrillouinZoneDistribution
/-- Brillouin-zone power spectrum $|\bar a(k)|^2 = |\tilde b(k)|^2$ (`\eqref{ProbABq}`). -/
noncomputable def disorderLinePowerSpectrum (θ k : ℝ) : ℝ := (1 / (2 * Real.pi)) *
  Real.sin (2 * θ) ^ 2 / (1 + Real.cos (2 * θ) ^ 2 + 2 * Real.cos (2 * θ) * Real.cos k)
/-- Definitional expansion of `disorderLinePowerSpectrum`. -/
lemma disorderLinePowerSpectrum_def (θ k : ℝ) :
    disorderLinePowerSpectrum θ k = (1 / (2 * Real.pi)) * Real.sin (2 * θ) ^ 2 /
      (1 + Real.cos (2 * θ) ^ 2 + 2 * Real.cos (2 * θ) * Real.cos k) := by
  dsimp only [disorderLinePowerSpectrum]
/-- Evaluation lemma for `disorderLinePowerSpectrum`. -/
@[simp, grind =]
lemma disorderLinePowerSpectrum_apply (θ k : ℝ) : disorderLinePowerSpectrum θ k = (2 * Real.pi)⁻¹ *
    Real.sin (2 * θ) ^ 2 / (1 + Real.cos (2 * θ) ^ 2 + 2 * Real.cos (2 * θ) * Real.cos k) := by
  simp only [disorderLinePowerSpectrum_def, one_div]
private lemma bz_denom_pos {θ : ℝ} (hθ : |Real.cos (2 * θ)| < 1) (k : ℝ) :
    0 < 1 + Real.cos (2 * θ) ^ 2 + 2 * Real.cos (2 * θ) * Real.cos k := by
  have h1 : 0 < (1 - |Real.cos (2 * θ)|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hθ)
  have h2 : |Real.cos (2 * θ) * Real.cos k| ≤ |Real.cos (2 * θ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one k)
  nlinarith [neg_abs_le (Real.cos (2 * θ) * Real.cos k), sq_abs (Real.cos (2 * θ))]
private lemma bz_normSq_denom {θ : ℝ} (k : ℝ) :
    Complex.normSq (1 + (Real.cos (2 * θ) : ℂ) * Complex.exp (Complex.I * (k : ℂ))) =
      1 + Real.cos (2 * θ) ^ 2 + 2 * Real.cos (2 * θ) * Real.cos k := by
  rw [show Complex.exp (Complex.I * (k : ℂ)) = (Real.cos k : ℂ) + (Real.sin k : ℂ) * Complex.I
      by rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin],
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  nlinarith [Real.sin_sq_add_cos_sq k]
/-- Brillouin-zone Fourier convergence and power spectrum (`\eqref{ProbABq}`). -/
theorem hasSum_majoranaAExpect_fourier (s : Bool) {θ : ℝ} (hθ : |Real.cos (2 * θ)| < 1) (k : ℝ) :
    let amp : ℂ := ((if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ)) /
      (1 + (Real.cos (2 * θ) : ℂ) * Complex.exp (Complex.I * (k : ℂ)))
    HasSum (fun n : ℕ ↦ (majoranaAExpect s θ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * n))
        amp ∧ ‖amp‖ ^ 2 / (2 * Real.pi) = disorderLinePowerSpectrum θ k := by
  intro amp; set r : ℂ := (-1 : ℂ) * (Real.cos (2 * θ) : ℂ) * Complex.exp (Complex.I * (k : ℂ))
  have hr : ‖r‖ < 1 := by
    rw [norm_mul, norm_mul, norm_neg, norm_one, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one]; exact hθ
  have hgeom := (hasSum_geometric_of_norm_lt_one hr).mul_left
    ((if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ))
  have hcongr : (fun n : ℕ ↦ ((if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ)) * r ^ n) =
      fun n : ℕ ↦ (majoranaAExpect s θ n : ℂ) * Complex.exp (Complex.I * (k : ℂ) * n) := by
    funext n; rw [majoranaAExpect_apply, mul_pow, mul_pow, ← Complex.exp_nat_mul, mul_comm (n : ℂ)]
    cases s <;> simp <;> ring
  rw [hcongr, show ((if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ)) * (1 - r)⁻¹ = amp by
    rw [show 1 - r = 1 + (Real.cos (2 * θ) : ℂ) * Complex.exp (Complex.I * (k : ℂ)) by simp [r],
      ← div_eq_mul_inv]] at hgeom
  refine ⟨hgeom, ?_⟩
  have hs : Complex.normSq (if s then (1 : ℂ) else -1) = 1 := by cases s <;> simp
  rw [← Complex.normSq_eq_norm_sq, show amp = _ from rfl, map_div₀, map_mul,
    Complex.normSq_ofReal, bz_normSq_denom, disorderLinePowerSpectrum_apply, hs, one_mul]; ring
/-- Brillouin-zone normalization (`\eqref{ProbABq}`): $\int_{-\pi}^{\pi} |\bar a(k)|^2\,dk = 1$. -/
theorem integral_disorderLinePowerSpectrum {θ : ℝ} (hθ : |Real.cos (2 * θ)| < 1) :
    ∫ k in (-Real.pi)..Real.pi, disorderLinePowerSpectrum θ k = 1 := by
  set c : ℝ := Real.cos (2 * θ)
  let F : ℕ → ℝ → ℂ := fun n k ↦ 2 * (-(c : ℂ) * Complex.exp (Complex.I * (k : ℂ))) ^ (n + 1)
  have hnorm_F (n : ℕ) (k : ℝ) : ‖F n k‖ = 2 * |c| ^ (n + 1) := by
    dsimp only [F]; rw [norm_mul, Complex.norm_ofNat, norm_pow, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hgeom_c : Summable fun n : ℕ ↦ 2 * |c| ^ (n + 1) :=
    ((summable_geometric_of_lt_one (abs_nonneg c) hθ).comp_injective Nat.succ_injective).mul_left 2
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi))
    (fun n ↦ (by fun_prop : Continuous fun k ↦ F n k).integrableOn_Ioc)
    (by simp_rw [hnorm_F, MeasureTheory.setIntegral_const, smul_eq_mul]; exact hgeom_c.mul_left _)
  have hpoint (k : ℝ) : (1 - c ^ 2) / (1 + c ^ 2 + 2 * c * Real.cos k) = (1 + ∑' n, F n k).re := by
    set z : ℂ := Complex.exp (Complex.I * (k : ℂ))
    have hrz : ‖(-(c : ℂ) * z)‖ < 1 := by rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hθ
    have hne : 1 + (c : ℂ) * z ≠ 0 := fun h0 ↦ by
      have hn := bz_normSq_denom (θ := θ) k
      rw [show (Real.cos (2 * θ) : ℂ) = (c : ℂ) from rfl, h0, map_zero] at hn
      linarith [bz_denom_pos hθ k]
    have hgeom : 1 + ∑' n : ℕ, F n k = (1 - (c : ℂ) * z) / (1 + (c : ℂ) * z) := by
      have h1 : (∑' n : ℕ, F n k) = 2 * (-(c : ℂ) * z) * (1 - (-(c : ℂ) * z))⁻¹ := by
        rw [← tsum_geometric_of_norm_lt_one hrz, ← tsum_mul_left]
        exact tsum_congr fun n ↦ by simp only [F, z, pow_succ']; ring
      rw [h1, show 1 - (-(c : ℂ) * z) = 1 + (c : ℂ) * z by ring]; field_simp [hne]; ring
    have hz : z = (Real.cos k : ℂ) + (Real.sin k : ℂ) * Complex.I := by
      dsimp only [z]; rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hgeom, Complex.div_re, bz_normSq_denom, hz]; simp only [Complex.add_re, Complex.sub_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    dsimp only [c]; ring_nf
    rw [show Real.sin k ^ 2 = 1 - Real.cos k ^ 2 by linarith [Real.sin_sq_add_cos_sq k]]; ring
  have hcont : Continuous fun k : ℝ ↦ ∑' n : ℕ, F n k :=
    continuous_tsum (fun n ↦ by fun_prop) hgeom_c fun n k ↦ le_of_eq (hnorm_F n k)
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    (((continuous_const (y := (1 : ℂ))).add hcont).intervalIntegrable (-Real.pi) Real.pi)
  have hint_c : ∫ k in (-Real.pi)..Real.pi, (1 + ∑' n : ℕ, F n k) = (2 * Real.pi : ℂ) := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_of_le hpi_le, ← htsum_int]
    have hzero (n : ℕ) : ∫ k in Set.Ioc (-Real.pi) Real.pi, F n k = 0 := by
      let m : ℂ := ((n + 1 : ℕ) : ℂ); have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hF : F n = fun k : ℝ ↦ (2 * (-(c : ℂ)) ^ (n + 1)) * Complex.exp (Complex.I * m * k) :=
        funext fun k ↦ by
          simp only [F, mul_pow, ← Complex.exp_nat_mul]; dsimp [m]; push_cast; ring_nf
      have hd : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt (fun x : ℝ ↦
          Complex.exp (Complex.I * m * x) / (Complex.I * m)) (Complex.exp (Complex.I * m * k)) k :=
        fun k _ ↦ by simpa [Complex.ofRealCLM_apply, Complex.I_ne_zero, hm] using
          ((Complex.hasDerivAt_exp _).comp k
            ((Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * m))).div_const (Complex.I * m)
      rw [← intervalIntegral.integral_of_le hpi_le, hF, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
          (by fun_prop) _ _), show Complex.I * m * (Real.pi : ℂ) = m * (Real.pi * Complex.I) by
          ring, show Complex.I * m * ((-Real.pi : ℝ) : ℂ) = -(m * (Real.pi * Complex.I)) by
          push_cast; ring, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_nat_mul,
        Complex.exp_pi_mul_I, ← inv_pow, inv_neg_one, sub_self, mul_zero]
    simp_rw [hzero, tsum_zero, add_zero, Complex.real_smul]; push_cast; ring
  have hint_real : ∫ k in (-Real.pi)..Real.pi, (1 - c ^ 2) / (1 + c ^ 2 + 2 * c * Real.cos k) =
      2 * Real.pi := by
    simp_rw [hpoint]; simp only [Complex.reCLM_apply, Pi.add_apply] at hcomm
    rw [hcomm, hint_c]; simp [Complex.mul_re]
  rw [show ∫ k in (-Real.pi)..Real.pi, disorderLinePowerSpectrum θ k = ∫ k in (-Real.pi)..Real.pi,
      (2 * Real.pi)⁻¹ * ((1 - c ^ 2) / (1 + c ^ 2 + 2 * c * Real.cos k)) from
      intervalIntegral.integral_congr fun k _ ↦ by rw [disorderLinePowerSpectrum_apply,
        eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (2 * θ))]; ring,
    intervalIntegral.integral_const_mul, hint_real]; field_simp [Real.pi_ne_zero]
/-- Brillouin-zone delocalization (`\eqref{ProbABq}`). -/
theorem disorderLinePowerSpectrum_pos {θ : ℝ} (hθ : |Real.cos (2 * θ)| < 1) (k : ℝ) :
    0 < disorderLinePowerSpectrum θ k := by
  rw [disorderLinePowerSpectrum_apply]
  have hsin : 0 < Real.sin (2 * θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * θ), abs_lt.mp hθ]
  exact div_pos (mul_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos)) hsin) (bz_denom_pos hθ k)
private lemma bz_peak_div_le {a θ d : ℝ} (hd : (1 - Real.cos (2 * θ)) ^ 2 ≤ d) (ha : 0 ≤ a) :
    a * Real.sin (2 * θ) ^ 2 / d ≤ a * Real.sin (2 * θ) ^ 2 / (1 - Real.cos (2 * θ)) ^ 2 := by
  rcases eq_or_ne (Real.sin (2 * θ)) 0 with hs | hs
  · simp [hs]
  · have hc : Real.cos (2 * θ) ≠ 1 := fun h1 ↦ hs (sq_eq_zero_iff.mp (by
      have := Real.sin_sq_add_cos_sq (2 * θ); rwa [h1, one_pow, add_eq_right] at this))
    exact div_le_div_of_nonneg_left (mul_nonneg ha (sq_nonneg _))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hc.symm)) hd
/-- Edge maximum of the Brillouin-zone distribution (`\eqref{ProbABq}`). -/
theorem disorderLinePowerSpectrum_le_edge {θ : ℝ} (hθ : 0 < Real.cos (2 * θ)) (k : ℝ) :
    disorderLinePowerSpectrum θ k ≤ disorderLinePowerSpectrum θ Real.pi := by
  rw [disorderLinePowerSpectrum_apply, disorderLinePowerSpectrum_apply, Real.cos_pi,
    show 1 + Real.cos (2 * θ) ^ 2 + 2 * Real.cos (2 * θ) * (-1) = (1 - Real.cos (2 * θ)) ^ 2 by
      ring]
  exact bz_peak_div_le (by nlinarith [Real.neg_one_le_cos k])
    (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le)
/-- Brillouin-zone peak shift under proper inversion (`\ref{MBZ}`). -/
theorem disorderLinePowerSpectrum_reflect_le_zero {θ : ℝ} (hθ : 0 < Real.cos (2 * θ)) (k : ℝ) :
    disorderLinePowerSpectrum (Real.pi / 2 - θ) k ≤
      disorderLinePowerSpectrum (Real.pi / 2 - θ) 0 := by
  rw [disorderLinePowerSpectrum_apply, disorderLinePowerSpectrum_apply,
    show 2 * (Real.pi / 2 - θ) = Real.pi - 2 * θ by ring, Real.sin_pi_sub, Real.cos_pi_sub,
    Real.cos_zero, show 1 + (-Real.cos (2 * θ)) ^ 2 + 2 * (-Real.cos (2 * θ)) * 1 =
      (1 - Real.cos (2 * θ)) ^ 2 by ring]
  exact bz_peak_div_le (by nlinarith [Real.cos_le_one k])
    (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le)
end BrillouinZoneDistribution

section EndpointsAndPolarizedGroundState
/-- Site occupation $\langle \Psi^\pm | c_i^\dagger c_i | \Psi^\pm \rangle = \cos^2\theta$. -/
theorem inner_diracNumber_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinState N s θ, (diracCreateOp i ∘ₗ diracAnnihilateOp i)
        (disorderLineSpinState N s θ)⟫_ℂ = (Real.cos θ : ℂ) ^ 2 := by
  rw [diracCreateOp_comp_diracAnnihilateOp i, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, inner_smul_right, inner_add_right, inner_disorderLineSpinState_self,
    inner_pauliZOp_disorderLineSpinState, show (Real.cos (2 * θ) : ℂ) =
      2 * (Real.cos θ : ℂ) ^ 2 - 1 by exact_mod_cast Real.cos_two_mul θ]; ring
/-- Indefinite parity on the disorder line for $N \ge 1$ and $|\cos(2\theta)| < 1$. -/
theorem not_eigenstate_xyParityOp_disorderLineSpinState {N : ℕ} (hN : 1 ≤ N) (s : Bool)
    {θ : ℝ} (hθ : |Real.cos (2 * θ)| < 1) (c : ℂ) :
    xyParityOp N (disorderLineSpinState N s θ) ≠ c • disorderLineSpinState N s θ := by
  intro heig; have hsq := congr_arg (xyParityOp N) heig
  rw [← LinearMap.comp_apply, xyParityOp_comp_self, LinearMap.id_apply, LinearMap.map_smul,
    heig, smul_smul] at hsq
  have hin2 := congr_arg (⟪disorderLineSpinState N s θ, ·⟫_ℂ) hsq
  rw [inner_smul_right, inner_disorderLineSpinState_self, mul_one, ← sq] at hin2
  have hnorm1 : ‖c‖ = 1 :=
    by nlinarith [norm_nonneg c, show ‖c‖ ^ 2 = 1 by rw [← norm_pow, ← hin2, norm_one]]
  have hin := congr_arg (⟪disorderLineSpinState N s θ, ·⟫_ℂ) heig
  rw [inner_smul_right, inner_disorderLineSpinState_self, mul_one,
    xyParityOp_disorderLineSpinState] at hin
  have hover : ‖c‖ = |Real.cos (2 * θ)| ^ N := by
    cases s <;> [rw [Bool.not_false, inner_disorderLineSpinState_neg_pos] at hin;
      rw [Bool.not_true, ← inner_conj_symm, inner_disorderLineSpinState_neg_pos, map_pow,
        Complex.conj_ofReal] at hin] <;> rw [← hin, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  linarith [pow_lt_one₀ (abs_nonneg _) hθ (by omega : N ≠ 0)]
/-- Ising point on the disorder line ($\theta = \pi/4$). -/
theorem isingPoint_disorderLine (s : Bool) :
    disorderLineGamma (Real.pi / 4) = 1 ∧ disorderLineField (Real.pi / 4) = 0 ∧
    |majoranaAExpect s (Real.pi / 4) 0| = 1 ∧ ∀ (N : ℕ) (i : Fin N),
      ⟪disorderLineSpinState N s (Real.pi / 4), (diracCreateOp i ∘ₗ diracAnnihilateOp i)
        (disorderLineSpinState N s (Real.pi / 4))⟫_ℂ = (1 / 2 : ℂ) := by
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  refine ⟨by rw [disorderLineGamma_apply, h2, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num,
    by rw [disorderLineField_apply, h2, Real.cos_pi_div_two]; norm_num,
    by rw [majoranaAExpect_apply, h2, Real.sin_pi_div_two]; cases s <;> norm_num,
    fun N i ↦ by rw [inner_diracNumber_disorderLineSpinState, Real.cos_pi_div_four,
      ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
/-- Critical endpoint of the disorder line ($\theta = 0$). -/
theorem criticalEndpoint_disorderLine (s : Bool) :
    disorderLineGamma 0 = 0 ∧ disorderLineField 0 = 1 ∧ majoranaAExpect s 0 0 = 0 ∧
    (∀ N : ℕ, disorderLineSpinState N s 0 = ket (fun _ ↦ false)) ∧
    ∀ N : ℕ, xyParityOp N (disorderLineSpinState N s 0) = disorderLineSpinState N s 0 := by
  refine ⟨by simp, by simp; norm_num, by simp [majoranaAExpect_apply], fun N ↦ ?_,
    fun N ↦ by rw [xyParityOp_disorderLineSpinState]; ext x; simp [disorderLineSpinState_apply]⟩
  ext x; simp only [disorderLineSpinState_apply, Real.sin_zero, Complex.ofReal_zero, mul_zero,
    Real.cos_zero, Complex.ofReal_one, ket_apply]; split_ifs with hx
  · subst hx; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx; exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Bool.eq_true_of_not_eq_false (by simpa using hi)])
/-- Fully polarized state $|\mathbf{0}\rangle = \bigotimes_{i=0}^{N-1} |\uparrow_i\rangle$. -/
noncomputable def fullyPolarizedState (N : ℕ) : QubitSpace N := ket (fun _ : Fin N ↦ false)
/-- Definitional representation of `fullyPolarizedState`. -/
lemma fullyPolarizedState_def (N : ℕ) :
    fullyPolarizedState N = ket (fun _ : Fin N ↦ false) := by dsimp only [fullyPolarizedState]
/-- Coordinate evaluation of `fullyPolarizedState`. -/
@[simp, grind =]
lemma fullyPolarizedState_apply (N : ℕ) (x : Fin N → Bool) :
    (fullyPolarizedState N).ofLp x = if x = fun _ ↦ false then 1 else 0 := by
  simp [fullyPolarizedState_def]
private noncomputable def polarizedLowerOp {N : ℕ} (i : Fin N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (1 / 2 : ℂ) • (pauliXOp i + Complex.I • pauliYOp i)
private noncomputable def polarizedRaiseOp {N : ℕ} (i : Fin N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (1 / 2 : ℂ) • (pauliXOp i - Complex.I • pauliYOp i)
private noncomputable def isoXYHam {N K : ℕ} (u v : Fin K → Fin N) (h : ℝ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N := -(∑ k : Fin K, (1 / 4 : ℂ) • (pauliXOp (u k) ∘ₗ
  pauliXOp (v k) + pauliYOp (u k) ∘ₗ pauliYOp (v k))) - ∑ i : Fin N, ((h / 2 : ℂ) • pauliZOp i)
private lemma polarizedLowerOp_ket {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    polarizedLowerOp i (ket x) = if x i then ket (bitFlip i x) else 0 := by
  rw [polarizedLowerOp, LinearMap.smul_apply, LinearMap.add_apply, pauliXOp_ket,
    LinearMap.smul_apply, pauliYOp_ket, smul_smul, ← mul_assoc, Complex.I_mul_I]
  cases hx : x i <;> simp [bitSpin_false, bitSpin_true]; module
private lemma polarizedBondQuad_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ((1 / 2 : ℝ) : ℂ) • ((polarizedRaiseOp i - polarizedRaiseOp j) ∘ₗ (polarizedLowerOp i -
      polarizedLowerOp j)) = ((1 / 2 : ℝ) : ℂ) • (polarizedRaiseOp i ∘ₗ polarizedLowerOp i +
      polarizedRaiseOp j ∘ₗ polarizedLowerOp j) - (1 / 4 : ℂ) • (pauliXOp i ∘ₗ pauliXOp j +
      pauliYOp i ∘ₗ pauliYOp j) := by
  ext ψ x; simp only [polarizedRaiseOp, polarizedLowerOp, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add, LinearMap.map_smul,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; simp_rw [← LinearMap.comp_apply]
  rw [lm_ext_eval (sub_eq_zero.mp (commutatorOp_pauliXOp i j)).symm ψ x,
    lm_ext_eval (sub_eq_zero.mp (commutatorOp_pauliYOp i j)).symm ψ x,
    lm_ext_eval (sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij)) ψ x,
    lm_ext_eval (sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij.symm)).symm ψ x]
  push_cast; ring_nf; rw [Complex.I_sq]; ring
private lemma isoXYHam_eq {N K : ℕ} {u v : Fin K → Fin N} (huv : ∀ k, u k ≠ v k) (h : ℝ) :
    isoXYHam u v h = (((-(N : ℝ) * h / 2 : ℝ) : ℂ) • LinearMap.id) + ∑ k : Fin K, ((1 / 2 : ℝ) :
      ℂ) • ((polarizedRaiseOp (u k) - polarizedRaiseOp (v k)) ∘ₗ (polarizedLowerOp (u k) -
      polarizedLowerOp (v k))) + ((h : ℂ) • ∑ i : Fin N, polarizedRaiseOp i ∘ₗ polarizedLowerOp i -
      ∑ k : Fin K, ((1 / 2 : ℝ) : ℂ) • (polarizedRaiseOp (u k) ∘ₗ polarizedLowerOp (u k) +
      polarizedRaiseOp (v k) ∘ₗ polarizedLowerOp (v k))) := by
  have hz (i : Fin N) : ((h / 2 : ℂ) • pauliZOp i) = ((h / 2 : ℂ) • LinearMap.id) -
      (h : ℂ) • (polarizedRaiseOp i ∘ₗ polarizedLowerOp i) := by
    have hYX := eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliXOp_pauliYOp_same i)
    ext ψ x; simp only [polarizedRaiseOp, polarizedLowerOp, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.sub_comp, LinearMap.comp_add, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    rw [lm_ext_eval (pauliXOp_comp_self i) ψ x, lm_ext_eval (pauliYOp_comp_self i) ψ x,
      lm_ext_eval hYX ψ x]; simp only [LinearMap.neg_apply, PiLp.neg_apply]
    rw [lm_ext_eval (pauliXOp_comp_pauliYOp_same i) ψ x]; simp only [LinearMap.id_apply,
      LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring
  have hzsum : ∑ i : Fin N, ((h / 2 : ℂ) • pauliZOp i) = (((N : ℂ) * (h : ℂ) / 2) •
      LinearMap.id) - (h : ℂ) • ∑ i : Fin N, polarizedRaiseOp i ∘ₗ polarizedLowerOp i := by
    simp_rw [hz, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Finset.smul_sum]; congr 1; congr 1; ring
  rw [isoXYHam, hzsum]; symm; simp_rw [fun k ↦ polarizedBondQuad_eq (huv k),
    Finset.sum_sub_distrib, show ((-(N : ℝ) * h / 2 : ℝ) : ℂ) = -((N : ℂ) * (h : ℂ) / 2) by
      push_cast; ring, neg_smul]; abel_nf
private lemma re_inner_isoXYHam_ge {N K : ℕ} {u v : Fin K → Fin N} (huv : ∀ k, u k ≠ v k)
    (hdeg : ∀ g : Fin N → ℝ, (∀ i, 0 ≤ g i) →
      (1 / 2 : ℝ) * ∑ k : Fin K, (g (u k) + g (v k)) ≤ ∑ i : Fin N, g i)
    (h : ℝ) (ψ : QubitSpace N) : -(N : ℝ) * h / 2 * ‖ψ‖ ^ 2 +
      (h - 1) * ∑ i : Fin N, ‖polarizedLowerOp i ψ‖ ^ 2 ≤ (⟪ψ, isoXYHam u v h ψ⟫_ℂ).re := by
  have hadj (i : Fin N) (φ : QubitSpace N) :
      ⟪polarizedLowerOp i ψ, φ⟫_ℂ = ⟪ψ, polarizedRaiseOp i φ⟫_ℂ := by
    simp only [polarizedLowerOp, polarizedRaiseOp, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      Complex.conj_I, map_div₀, map_one, map_ofNat]
    rw [isSymmetric_pauliXOp i ψ φ, isSymmetric_pauliYOp i ψ φ]; ring
  have hn1 (i : Fin N) : ⟪ψ, (polarizedRaiseOp i ∘ₗ polarizedLowerOp i) ψ⟫_ℂ =
      ((‖polarizedLowerOp i ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [LinearMap.comp_apply, ← hadj, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have hn2 (i j : Fin N) : ⟪ψ, ((polarizedRaiseOp i - polarizedRaiseOp j) ∘ₗ (polarizedLowerOp i -
      polarizedLowerOp j)) ψ⟫_ℂ = ((‖polarizedLowerOp i ψ - polarizedLowerOp j ψ‖ ^ 2 : ℝ) : ℂ) :=
    by rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_right,
      ← hadj, ← hadj, ← inner_sub_left, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have hself : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [isoXYHam_eq huv]; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.sum_apply, inner_add_right, inner_sub_right, inner_smul_right,
    inner_sum, hn1, hn2, hself, ← Complex.ofReal_add, ← Complex.ofReal_sum, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← Finset.mul_sum]
  linarith [hdeg (fun i ↦ ‖polarizedLowerOp i ψ‖ ^ 2) (fun _ ↦ sq_nonneg _),
    show 0 ≤ ∑ k : Fin K, ‖polarizedLowerOp (u k) ψ - polarizedLowerOp (v k) ψ‖ ^ 2 from
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
private lemma xySpinHamiltonianOpen_eq_isoXYHam (N : ℕ) (h : ℝ) :
    xySpinHamiltonianOpen (N := N) 0 h = isoXYHam (fun k : Fin (N - 1) ↦ ⟨k.1, by omega⟩)
      (fun k : Fin (N - 1) ↦ ⟨k.1 + 1, by omega⟩) h := by
  rw [xySpinHamiltonianOpen_def, isoXYHam]; congr 1; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.ofReal_zero, ← smul_add]
private lemma xySpinHamiltonianPeriodic_eq_isoXYHam (M : ℕ) (h : ℝ) :
    xySpinHamiltonianPeriodic (N := M + 2) 0 h =
      isoXYHam (fun i : Fin (M + 2) ↦ i) (fun i : Fin (M + 2) ↦ i + 1) h := by
  have hsucc (k : Fin (M + 1)) : (⟨k.1 + 1, by omega⟩ : Fin (M + 2)) = k.castSucc + 1 :=
    Fin.ext (by
      rw [Fin.val_add, Fin.val_one']; simp [Nat.mod_eq_of_lt (by omega : k.1 + 1 < M + 2)])
  have hlast : (Fin.last (M + 1) + 1 : Fin (M + 2)) = 0 :=
    Fin.ext (by rw [Fin.val_add, Fin.val_one']; simp)
  rw [xySpinHamiltonianPeriodic_eq_xyMajoranaHamiltonianOpen_add_boundary,
    ← xySpinHamiltonianOpen_eq_xyMajoranaHamiltonianOpen, xySpinHamiltonianOpen_def, isoXYHam,
    sub_right_comm]; congr 1; rw [Fin.sum_univ_castSucc, neg_add, ← Finset.sum_neg_distrib]; congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show (⟨k.1, _⟩ : Fin (M + 2)) = k.castSucc from rfl, hsucc k]
      simp [Complex.ofReal_zero, ← smul_add]
  · simp [hlast, Complex.ofReal_zero, ← smul_add]
private lemma periodic_succ_ne {M : ℕ} (i : Fin (M + 2)) : i ≠ i + 1 := fun hEq ↦ by
  have h1 := congr_arg Fin.val (add_eq_left.mp hEq.symm)
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h1; omega
private lemma periodic_deg (M : ℕ) (g : Fin (M + 2) → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin (M + 2), (g i + g (i + 1)) = ∑ i : Fin (M + 2), g i := by
  rw [Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.addRight (1 : Fin (M + 2)))
    (fun i ↦ g (i + 1)) g fun _ ↦ rfl]; ring
private lemma open_deg (N : ℕ) (g : Fin N → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (1 / 2 : ℝ) * ∑ k : Fin (N - 1), (g ⟨k.1, by omega⟩ + g ⟨k.1 + 1, by omega⟩) ≤
      ∑ i : Fin N, g i := by
  cases N with | zero => simp | succ M =>
    have h1 : ∑ k : Fin M, g ⟨k.1, by omega⟩ ≤ ∑ i : Fin (M + 1), g i :=
      by rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (hg _)
    have h2 : ∑ k : Fin M, g ⟨k.1 + 1, by omega⟩ ≤ ∑ i : Fin (M + 1), g i :=
      by rw [Fin.sum_univ_succ]; exact le_add_of_nonneg_left (hg _)
    exact (show (1 / 2 : ℝ) * ∑ k : Fin (M + 1 - 1), (g ⟨k.1, by omega⟩ + g ⟨k.1 + 1, by omega⟩) =
      (1 / 2 : ℝ) * (∑ k : Fin M, g ⟨k.1, by omega⟩ + ∑ k : Fin M, g ⟨k.1 + 1, by omega⟩) by
        rw [Finset.sum_add_distrib]; rfl).trans_le (by linarith)
private lemma re_inner_isoXYHam_ge_polarized {N K : ℕ} {u v : Fin K → Fin N} (huv : ∀ k, u k ≠ v k)
    (hdeg : ∀ g : Fin N → ℝ, (∀ i, 0 ≤ g i) →
      (1 / 2 : ℝ) * ∑ k : Fin K, (g (u k) + g (v k)) ≤ ∑ i : Fin N, g i)
    {h : ℝ} (hh : 1 ≤ h) (ψ : QubitSpace N) :
    -(N : ℝ) * h / 2 * ‖ψ‖ ^ 2 ≤ (⟪ψ, isoXYHam u v h ψ⟫_ℂ).re := by
  linarith [re_inner_isoXYHam_ge huv hdeg h ψ, mul_nonneg (sub_nonneg.mpr hh)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖polarizedLowerOp i ψ‖)]
private lemma eq_smul_fullyPolarizedState_of_isoXYHam_eq {N K : ℕ} {u v : Fin K → Fin N}
    (huv : ∀ k, u k ≠ v k) (hdeg : ∀ g : Fin N → ℝ, (∀ i, 0 ≤ g i) →
      (1 / 2 : ℝ) * ∑ k : Fin K, (g (u k) + g (v k)) ≤ ∑ i : Fin N, g i) {h : ℝ} (hh : 1 < h)
    {ψ : QubitSpace N} (hψ : IsNormalizedState ψ)
    (heq : (⟪ψ, isoXYHam u v h ψ⟫_ℂ).re = -(N : ℝ) * h / 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • fullyPolarizedState N := by
  have hge := re_inner_isoXYHam_ge huv hdeg h ψ; rw [heq, hψ, one_pow, mul_one] at hge
  have hnn : 0 ≤ ∑ i : Fin N, ‖polarizedLowerOp i ψ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum0 : ∑ i : Fin N, ‖polarizedLowerOp i ψ‖ ^ 2 = 0 := by nlinarith [sub_pos.mpr hh]
  have hzero (i : Fin N) : polarizedLowerOp i ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)))
  have hc : ψ = (ψ.ofLp fun _ ↦ false) • fullyPolarizedState N := by
    ext x; simp only [PiLp.smul_apply, smul_eq_mul, fullyPolarizedState_apply]; split_ifs with hx
    · subst hx; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have hxi := congr_arg (fun φ : QubitSpace N ↦ φ.ofLp (Function.update x i false)) (hzero i)
      have hflip : bitFlip i (Function.update x i false) = x := funext fun j ↦ by
        by_cases hj : j = i; · subst hj; simp [Bool.eq_true_of_not_eq_false (by simpa using hi)]
        · rw [bitFlip_ne _ hj, Function.update_of_ne hj]
      simp only [polarizedLowerOp, LinearMap.smul_apply, LinearMap.add_apply, pauliXOp_apply,
        pauliYOp_apply, PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_zero, Pi.zero_apply,
        smul_eq_mul, Function.update_self, bitSpin_false, Complex.ofReal_one, hflip] at hxi
      rw [mul_zero]; rwa [show (1 / 2 : ℂ) * (ψ.ofLp x + Complex.I * (-Complex.I * 1 * ψ.ofLp x)) =
        ψ.ofLp x by rw [show Complex.I * (-Complex.I * 1 * ψ.ofLp x) =
          -(Complex.I * Complex.I) * ψ.ofLp x by ring, Complex.I_mul_I]; ring] at hxi
  have hnorm : ‖ψ‖ = ‖ψ.ofLp fun _ ↦ false‖ * ‖fullyPolarizedState N‖ := by
    conv_lhs => rw [hc, norm_smul]
  rw [hψ, fullyPolarizedState_def, norm_ket, mul_one] at hnorm; exact ⟨_, hnorm.symm, hc⟩
private lemma span_of_norm_uniq {N : ℕ} (H : QubitSpace N →ₗ[ℂ] QubitSpace N) (h : ℝ)
    (huniq : ∀ {φ : QubitSpace N}, IsNormalizedState φ →
      (⟪φ, H φ⟫_ℂ).re = -(N : ℝ) * h / 2 → ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • fullyPolarizedState N)
    {ψ : QubitSpace N} (heig : H ψ = (-(N : ℂ) * (h : ℂ) / 2) • ψ) :
    ∃ c : ℂ, ψ = c • fullyPolarizedState N := by
  by_cases h0 : ψ = 0; · exact ⟨0, by simp [h0]⟩
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr h0; set φ : QubitSpace N := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
  have hφ : IsNormalizedState φ := by rw [isNormalizedState_iff, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have heq : (⟪φ, H φ⟫_ℂ).re = -(N : ℝ) * h / 2 := by
    have hself : ⟪φ, φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hφ]; simp
    rw [show H φ = (-(N : ℂ) * (h : ℂ) / 2) • φ by rw [LinearMap.map_smul, heig, smul_comm],
      inner_smul_right, hself, mul_one]; norm_cast
  obtain ⟨c, _, hc⟩ := huniq hφ heq; refine ⟨((‖ψ‖ : ℝ) : ℂ) * c, ?_⟩
  rw [mul_smul, ← hc, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
    Complex.ofReal_one, one_smul]
/-- Polarized isotropic periodic eigenstate for $N \ge 2$. -/
theorem xySpinHamiltonianPeriodic_fullyPolarizedState {N : ℕ} (hN : 2 ≤ N) (h : ℝ) :
    xySpinHamiltonianPeriodic (N := N) 0 h (fullyPolarizedState N) =
      (-(N : ℂ) * (h : ℂ) / 2) • fullyPolarizedState N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  rw [xySpinHamiltonianPeriodic_eq_isoXYHam, isoXYHam_eq (fun i ↦ periodic_succ_ne i)]
  simp [fullyPolarizedState_def, polarizedLowerOp_ket]
/-- Polarized isotropic open-chain eigenstate for all $N$. -/
theorem xySpinHamiltonianOpen_fullyPolarizedState (N : ℕ) (h : ℝ) :
    xySpinHamiltonianOpen (N := N) 0 h (fullyPolarizedState N) =
      (-(N : ℂ) * (h : ℂ) / 2) • fullyPolarizedState N := by
  rw [xySpinHamiltonianOpen_eq_isoXYHam, isoXYHam_eq (fun k ↦ Fin.ne_of_val_ne (by simp))]
  simp [fullyPolarizedState_def, polarizedLowerOp_ket]
/-- Polarized periodic ground-state lower bound for $N \ge 2$ and $h \ge 1$. -/
theorem re_inner_xySpinHamiltonianPeriodic_ge_of_polarized {N : ℕ} (hN : 2 ≤ N) {h : ℝ}
    (hh : 1 ≤ h) (ψ : QubitSpace N) :
    -(N : ℝ) * h / 2 * ‖ψ‖ ^ 2 ≤ (⟪ψ, xySpinHamiltonianPeriodic (N := N) 0 h ψ⟫_ℂ).re := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩; rw [xySpinHamiltonianPeriodic_eq_isoXYHam]
  exact re_inner_isoXYHam_ge_polarized (fun i ↦ periodic_succ_ne i)
    (fun g _ ↦ (periodic_deg M g).le) hh ψ
/-- Polarized open ground-state lower bound for $h \ge 1$. -/
theorem re_inner_xySpinHamiltonianOpen_ge_of_polarized (N : ℕ) {h : ℝ} (hh : 1 ≤ h)
    (ψ : QubitSpace N) :
    -(N : ℝ) * h / 2 * ‖ψ‖ ^ 2 ≤ (⟪ψ, xySpinHamiltonianOpen (N := N) 0 h ψ⟫_ℂ).re := by
  rw [xySpinHamiltonianOpen_eq_isoXYHam]
  exact re_inner_isoXYHam_ge_polarized (fun k ↦ Fin.ne_of_val_ne (by simp)) (open_deg N) hh ψ
/-- Periodic ground-state variational uniqueness for $N \ge 2$ and $h > 1$. -/
theorem eq_smul_fullyPolarizedState_of_inner_xySpinHamiltonianPeriodic_eq {N : ℕ} (hN : 2 ≤ N)
    {h : ℝ} (hh : 1 < h) {ψ : QubitSpace N} (hψ : IsNormalizedState ψ)
    (heq : (⟪ψ, xySpinHamiltonianPeriodic (N := N) 0 h ψ⟫_ℂ).re = -(N : ℝ) * h / 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • fullyPolarizedState N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  rw [xySpinHamiltonianPeriodic_eq_isoXYHam] at heq
  exact eq_smul_fullyPolarizedState_of_isoXYHam_eq (fun i ↦ periodic_succ_ne i)
    (fun g _ ↦ (periodic_deg M g).le) hh hψ heq
/-- Periodic ground-state eigenspace uniqueness for $N \ge 2$ and $h > 1$. -/
theorem eq_smul_fullyPolarizedState_of_xySpinHamiltonianPeriodic_eigen {N : ℕ} (hN : 2 ≤ N)
    {h : ℝ} (hh : 1 < h) {ψ : QubitSpace N}
    (heig : xySpinHamiltonianPeriodic (N := N) 0 h ψ = (-(N : ℂ) * (h : ℂ) / 2) • ψ) :
    ∃ c : ℂ, ψ = c • fullyPolarizedState N := span_of_norm_uniq _ h (fun hφ heq ↦
  eq_smul_fullyPolarizedState_of_inner_xySpinHamiltonianPeriodic_eq hN hh hφ heq) heig
/-- Open-chain ground-state variational uniqueness for $h > 1$. -/
theorem eq_smul_fullyPolarizedState_of_inner_xySpinHamiltonianOpen_eq (N : ℕ) {h : ℝ} (hh : 1 < h)
    {ψ : QubitSpace N} (hψ : IsNormalizedState ψ)
    (heq : (⟪ψ, xySpinHamiltonianOpen (N := N) 0 h ψ⟫_ℂ).re = -(N : ℝ) * h / 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • fullyPolarizedState N := by
  rw [xySpinHamiltonianOpen_eq_isoXYHam] at heq
  exact eq_smul_fullyPolarizedState_of_isoXYHam_eq (fun k ↦ Fin.ne_of_val_ne (by simp))
    (open_deg N) hh hψ heq
/-- Open-chain ground-state eigenspace uniqueness for $h > 1$. -/
theorem eq_smul_fullyPolarizedState_of_xySpinHamiltonianOpen_eigen (N : ℕ) {h : ℝ} (hh : 1 < h)
    {ψ : QubitSpace N}
    (heig : xySpinHamiltonianOpen (N := N) 0 h ψ = (-(N : ℂ) * (h : ℂ) / 2) • ψ) :
    ∃ c : ℂ, ψ = c • fullyPolarizedState N := span_of_norm_uniq _ h (fun hφ heq ↦
  eq_smul_fullyPolarizedState_of_inner_xySpinHamiltonianOpen_eq N hh hφ heq) heig
/-- Critical-point ground-state degeneracy at $\gamma = 0$, $h = 1$, $N \ge 2$. -/
theorem xySpinHamiltonianPeriodic_critical_magnon_degenerate {N : ℕ} (hN : 2 ≤ N) :
    let ψmag : QubitSpace N := ∑ i : Fin N, pauliXOp i (fullyPolarizedState N)
    ψmag ≠ 0 ∧ ⟪fullyPolarizedState N, ψmag⟫_ℂ = 0 ∧
    xySpinHamiltonianPeriodic (N := N) 0 1 ψmag = (-(N : ℂ) / 2) • ψmag := by
  intro ψmag
  have hortho : ⟪fullyPolarizedState N, ψmag⟫_ℂ = 0 := by
    dsimp [ψmag]; rw [inner_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [fullyPolarizedState_def, pauliXOp_ket, inner_ket_of_ne (bitFlip_ne_self i _).symm]
  have hne : ψmag ≠ 0 := fun h0 ↦ by
    let i0 : Fin N := ⟨0, by omega⟩
    have hx := congr_arg (fun φ : QubitSpace N ↦ φ.ofLp (bitFlip i0 fun _ ↦ false)) h0
    simp only [ψmag, WithLp.ofLp_sum, Finset.sum_apply, fullyPolarizedState_def, pauliXOp_ket,
      ket_apply, WithLp.ofLp_zero, Pi.zero_apply] at hx
    rw [Finset.sum_eq_single i0 (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd
      (by simpa [bitFlip_same, bitFlip_ne _ hi] using congr_fun h i) hi)
      (fun h ↦ False.elim (h (Finset.mem_univ i0)))] at hx; simp at hx
  refine ⟨hne, hortho, ?_⟩; obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hlow (k : Fin (M + 2)) : polarizedLowerOp k ψmag = fullyPolarizedState (M + 2) := by
    dsimp [ψmag]; rw [map_sum, Finset.sum_eq_single k (fun i _ hik ↦ by
        simp [fullyPolarizedState_def, pauliXOp_ket, polarizedLowerOp_ket, bitFlip_ne _ hik.symm])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
      fullyPolarizedState_def, pauliXOp_ket, polarizedLowerOp_ket, bitFlip_same]
    simp [bitFlip_bitFlip]
  have hshift : (∑ i : Fin (M + 2), polarizedRaiseOp (i + 1) ∘ₗ polarizedLowerOp (i + 1)) =
      ∑ i : Fin (M + 2), polarizedRaiseOp i ∘ₗ polarizedLowerOp i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (M + 2))) (fun i ↦ _) _ fun _ ↦ rfl
  have hsum0 : (∑ i : Fin (M + 2), ((1 / 2 : ℝ) : ℂ) • ((polarizedRaiseOp i -
      polarizedRaiseOp (i + 1)) ∘ₗ (polarizedLowerOp i - polarizedLowerOp (i + 1))) ψmag) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [LinearMap.comp_apply, LinearMap.sub_apply (polarizedLowerOp i), hlow, hlow, sub_self,
        map_zero, smul_zero]
  have hbal : (1 : ℂ) • (∑ i : Fin (M + 2), polarizedRaiseOp i ∘ₗ polarizedLowerOp i) -
      ∑ i : Fin (M + 2), ((1 / 2 : ℝ) : ℂ) • (polarizedRaiseOp i ∘ₗ polarizedLowerOp i +
        polarizedRaiseOp (i + 1) ∘ₗ polarizedLowerOp (i + 1)) = 0 := by
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.smul_sum, hshift]; ext φ x; simp; ring
  rw [xySpinHamiltonianPeriodic_eq_isoXYHam, isoXYHam_eq (fun i ↦ periodic_succ_ne i)]
  simp only [Complex.ofReal_one, hbal, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.sum_apply, hsum0, add_zero]; push_cast; ring_nf
end EndpointsAndPolarizedGroundState

end Papers.arxiv_2607_29615
