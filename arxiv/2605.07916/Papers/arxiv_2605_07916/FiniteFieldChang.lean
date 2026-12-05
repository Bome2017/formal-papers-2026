module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Carenini, Leonardo Franchi, "A
   strengthening of Chang's lemma", arXiv:2605.07916, https://arxiv.org/abs/2605.07916. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07916.FiniteFieldSetup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Strengthened Chang's Lemma over Finite-Field Vector Spaces

This module formalizes under standard Lean axioms the iterative Kullback–Leibler potential
proof, the cosetwise $\ell^1$ strengthening of Chang's lemma (in conditional-expectation,
coset-fiber, and normalized coset-weight forms), the classical and coset-form Chang's lemmas, the
subspace $L^1$-stability generalization for coset-averaged densities, and a concrete 3-dimensional
witness over $\mathbb{F}_3^3$ from Carenini and Franchi (*A strengthening of Chang's lemma*,
`arXiv:2605.07916`).

Given a prime $p$, a non-empty subset $A \subseteq \mathbb{F}_p^n$ of density $\alpha = |A|/p^n$,
and $\varepsilon \in (0, 1)$, the classical Chang's lemma places the $\varepsilon$-large Fourier
spectrum $\mathrm{Spec}_\varepsilon(A) = \{\xi \in \mathbb{F}_p^n :
|\widehat{\mathbf{1}_A}(\xi)| > \varepsilon \alpha\}$ inside a subspace $V \le \mathbb{F}_p^n$ of
dimension at most $2\varepsilon^{-2}\log(1/\alpha)$. Carenini and Franchi strengthen global
cancellation outside $V$ to cosetwise $\ell^1$ cancellation: there exists $V \le \mathbb{F}_p^n$
with $\dim(V) \le 2\varepsilon^{-2}\log(1/\alpha)$ such that for every $\xi \notin V$,
$$\mathbb{E}_{y \in \mathbb{F}_p^n / V^\perp}
  \left|\mathbb{E}_{x \in y + V^\perp} \mathbf{1}_A(x)\,\overline{\chi_\xi(x)}\right|
  \le \varepsilon \alpha.$$

## Main declarations

* `Papers.arxiv_2605_07916.chang_strengthened_restated`,
  `Papers.arxiv_2605_07916.chang_strengthened`,
  `Papers.arxiv_2605_07916.chang_strengthened_cosetWeight`,
  `Papers.arxiv_2605_07916.chang_coset_form`,
  `Papers.arxiv_2605_07916.chang_original`:
  conditional-expectation form proved via iterative relative-entropy descent, main cosetwise
  $\ell^1$ strengthened Chang's lemma, normalized coset-weight partition-of-unity reformulation,
  coset-form Chang's lemma, and classical Chang's lemma.
* `Papers.arxiv_2605_07916.cosetDensityAvg`,
  `Papers.arxiv_2605_07916.exists_subspace_expect_abs_cosetDensityAvg_sub_le`,
  `Papers.arxiv_2605_07916.expect_mul_log_normalizedIndicator`,
  `Papers.arxiv_2605_07916.sum_subsetProb_norm_condExpectMu_le_expect_abs_cosetDensityAvg_sub`,
  `Papers.arxiv_2605_07916.chang_strengthened_restated_of_cosetDensityAvg`:
  coset-averaged density $h_V$, subspace $L^1$-stability under bounded-codimension refinements,
  entropy evaluation on $\alpha^{-1}\mathbf{1}_A$, and recovery of the fiberwise character bound.
* `Papers.arxiv_2605_07916.f3Hyperplane`, `Papers.arxiv_2605_07916.f3Freq100`,
  `Papers.arxiv_2605_07916.chang_strengthened_f3Hyperplane`:
  concrete non-degenerate 3-dimensional witness over $\mathbb{F}_3^3$.

## Source correspondence

* `main.tex`:
  - Section 1 (lines 262–269): `chang_original`.
  - Section 1.1 (lines 293–329): `chang_coset_form`,
    `chang_strengthened`.
  - Section 2 (lines 447–574): `chang_strengthened_restated` (`\label{theo:main-restated}`, proved
    via the iterative Kullback–Leibler potential argument of lines 469–574).
  - Section 2, Remark (lines 575–616): `cosetDensityAvg`,
    `exists_subspace_expect_abs_cosetDensityAvg_sub_le` (lines 590–606),
    `expect_mul_log_normalizedIndicator`,
    `sum_subsetProb_norm_condExpectMu_le_expect_abs_cosetDensityAvg_sub`,
    `chang_strengthened_restated_of_cosetDensityAvg` (lines 608–615).
  - Section 4 (lines 1025–1036): `chang_strengthened_cosetWeight`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2605_07916

/-! ### Iterative Kullback–Leibler Potential Argument and Strengthened Chang's Lemma -/

private noncomputable def discreteKL {G : Type*} [Fintype G] (μ ν : G → ℝ) : ℝ :=
  ∑ x : G, μ x * Real.log (μ x / ν x)

private theorem discreteKL_nonneg {G : Type*} [Fintype G]
    {μ ν : G → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : (∑ x : G, μ x) = 1)
    (hν_pos : ∀ x, 0 < ν x) (hν_sum : (∑ x : G, ν x) = 1) :
    0 ≤ discreteKL μ ν := by
  have hrel : (∑ x : G, ν x * InformationTheory.klFun (μ x / ν x)) = discreteKL μ ν := by
    have hpt : ∀ x : G, ν x * InformationTheory.klFun (μ x / ν x) =
        μ x * Real.log (μ x / ν x) + ν x - μ x := fun x ↦ by
      rw [InformationTheory.klFun_apply]
      have hmul : ν x * (μ x / ν x) = μ x := mul_div_cancel₀ (μ x) (hν_pos x).ne'
      linear_combination (Real.log (μ x / ν x) - 1) * hmul
    rw [discreteKL]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hν_sum, hμ_sum]
    ring
  rw [← hrel]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_pos x).le
    (InformationTheory.klFun_nonneg (div_nonneg (hμ_nn x) (hν_pos x).le))

private theorem discreteKL_uniformMass_univ {p n : ℕ} [Fact p.Prime]
    {A : Finset (Fin n → ZMod p)} (hA : A.Nonempty) :
    discreteKL (uniformMass A) (uniformMass Finset.univ) = Real.log (1 / (A.dens : ℝ)) := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hGpos : (0 : ℝ) < (Fintype.card (Fin n → ZMod p) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ x : Fin n → ZMod p,
      uniformMass A x * Real.log (uniformMass A x / uniformMass Finset.univ x) =
        if x ∈ A then (#A : ℝ)⁻¹ * Real.log (1 / (A.dens : ℝ)) else 0 := fun x ↦ by
    by_cases hx : x ∈ A
    · simp only [uniformMass_apply, hx, ↓reduceIte, Finset.mem_univ, Finset.card_univ,
        Finset.nnratCast_dens]
      congr 2
      field_simp [hApos.ne', hGpos.ne']
    · simp [uniformMass_apply, hx]
  rw [discreteKL]
  simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul]

private theorem log_one_add_mul_ge_chord {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ht : |t| ≤ 1) :
    (1 + t) / 2 * Real.log (1 + ε) + (1 - t) / 2 * Real.log (1 - ε) ≤
      Real.log (1 + ε * t) := by
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  have hx : (1 + ε : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hy : (1 - ε : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have ha : 0 ≤ (1 + t) / 2 := by linarith
  have hb : 0 ≤ (1 - t) / 2 := by linarith
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb (by ring)
  simp only [smul_eq_mul] at hconc
  have hcomb : (1 + t) / 2 * (1 + ε) + (1 - t) / 2 * (1 - ε) = 1 + ε * t := by ring
  rwa [hcomb] at hconc

private theorem half_log_add_sub_log_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ≤ (Real.log (1 + t) - Real.log (1 - t)) / 2 := by
  let k : ℝ → ℝ := fun s ↦ (Real.log (1 + s) - Real.log (1 - s)) / 2 - s
  have hk_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt k (s ^ 2 / ((1 + s) * (1 - s))) s := by
    intro s ⟨hs0, hst⟩
    have hs1 : 1 + s ≠ 0 := by linarith
    have hs2 : 1 - s ≠ 0 := by linarith
    have hadd := (hasDerivAt_id' s).const_add (1 : ℝ)
    have hsub := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
    have hd := (((hadd.log hs1).fun_sub (hsub.log hs2)).div_const 2).fun_sub (hasDerivAt_id' s)
    refine hd.congr_deriv ?_
    field_simp [hs1, hs2]
    ring
  have hk_mono : MonotoneOn k (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hk_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hk_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(hk_deriv s hs').deriv]
    exact div_nonneg (sq_nonneg s) (mul_nonneg (by linarith [hs'.1]) (by linarith [hs'.2]))
  have h0 : k 0 ≤ k t := hk_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hk0 : k 0 = 0 := by simp [k]
  rw [hk0] at h0
  dsimp only [k] at h0
  linarith

private theorem half_sq_le_binary_kl_symm {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε ^ 2 / 2 ≤ (1 + ε) / 2 * Real.log (1 + ε) + (1 - ε) / 2 * Real.log (1 - ε) := by
  let g : ℝ → ℝ := fun s ↦
    ((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)) / 2 - s ^ 2 / 2
  have hg_deriv : ∀ s ∈ Set.Icc 0 ε,
      HasDerivAt g ((Real.log (1 + s) - Real.log (1 - s)) / 2 - s) s := by
    intro s ⟨hs0, hsε⟩
    have hs1 : 1 + s ≠ 0 := by linarith
    have hs2 : 1 - s ≠ 0 := by linarith
    have hadd := (hasDerivAt_id' s).const_add (1 : ℝ)
    have hsub := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
    have hd1 := hadd.fun_mul (hadd.log hs1)
    have hd2 := hsub.fun_mul (hsub.log hs2)
    have hd3 := ((hasDerivAt_id' s).pow 2).div_const 2
    refine (((hd1.fun_add hd2).div_const 2).fun_sub hd3).congr_deriv ?_
    field_simp [hs1, hs2]
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 ε) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(hg_deriv s hs').deriv]
    linarith [half_log_add_sub_log_sub_ge hs'.1 (hs'.2.trans_lt hε1)]
  have h0 : g 0 ≤ g ε := hg_mono ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩ hε0.le
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0
  have hsplit : ((1 + ε) * Real.log (1 + ε) + (1 - ε) * Real.log (1 - ε)) / 2 =
      (1 + ε) / 2 * Real.log (1 + ε) + (1 - ε) / 2 * Real.log (1 - ε) := by ring
  linarith

private noncomputable def alignPhase (w : ℂ) : ℂ :=
  if w = 0 then 1 else star w / (‖w‖ : ℂ)

private theorem norm_alignPhase (w : ℂ) : ‖alignPhase w‖ = 1 := by
  dsimp only [alignPhase]
  split_ifs with hw
  · simp
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

private theorem re_alignPhase_mul (w : ℂ) : (alignPhase w * w).re = ‖w‖ := by
  dsimp only [alignPhase]
  split_ifs with hw
  · simp [hw]
  · have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have hmul : star w / (‖w‖ : ℂ) * w = (‖w‖ : ℂ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hne, RCLike.star_def, Complex.conj_mul', sq]
    rw [hmul, Complex.ofReal_re]

private theorem re_ofReal_mul (r : ℝ) (w : ℂ) : ((r : ℂ) * w).re = r * w.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem sum_mul_log_one_add_ge_half_sq {G : Type*} [Fintype G]
    {μ d : G → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : (∑ x : G, μ x) = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hd_abs : ∀ x, |d x| ≤ 1) (hd_mean : ε < ∑ x : G, μ x * d x) :
    ε ^ 2 / 2 ≤ ∑ x : G, μ x * Real.log (1 + ε * d x) := by
  let m := ∑ x : G, μ x * d x
  have hchord_sum :
      (1 + m) / 2 * Real.log (1 + ε) + (1 - m) / 2 * Real.log (1 - ε) ≤
        ∑ x : G, μ x * Real.log (1 + ε * d x) := by
    have hpt : ∀ x : G,
        μ x * ((1 + d x) / 2 * Real.log (1 + ε) + (1 - d x) / 2 * Real.log (1 - ε)) ≤
          μ x * Real.log (1 + ε * d x) := fun x ↦
      mul_le_mul_of_nonneg_left (log_one_add_mul_ge_chord hε0 hε1 (hd_abs x)) (hμ_nn x)
    refine le_trans ?_ (Finset.sum_le_sum fun x _ ↦ hpt x)
    have hlin : (∑ x : G, μ x *
          ((1 + d x) / 2 * Real.log (1 + ε) + (1 - d x) / 2 * Real.log (1 - ε))) =
        ((∑ x, μ x) + (∑ x, μ x * d x)) / 2 * Real.log (1 + ε) +
          ((∑ x, μ x) - (∑ x, μ x * d x)) / 2 * Real.log (1 - ε) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, hμ_sum]
  have hslope_pos : 0 < (Real.log (1 + ε) - Real.log (1 - ε)) / 2 := by
    have hlt : Real.log (1 - ε) < Real.log (1 + ε) :=
      Real.log_lt_log (by linarith) (by linarith)
    linarith
  have hmono :
      (1 + ε) / 2 * Real.log (1 + ε) + (1 - ε) / 2 * Real.log (1 - ε) ≤
        (1 + m) / 2 * Real.log (1 + ε) + (1 - m) / 2 * Real.log (1 - ε) := by
    have hpos : 0 < (m - ε) * ((Real.log (1 + ε) - Real.log (1 - ε)) / 2) :=
      mul_pos (sub_pos.mpr hd_mean) hslope_pos
    nlinarith
  exact (half_sq_le_binary_kl_symm hε0 hε1).trans (hmono.trans hchord_sum)

private theorem chang_kl_step {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (ν : (Fin n → ZMod p) → ℝ)
    (hν_pos : ∀ x, 0 < ν x)
    (hν_sum : (∑ x : Fin n → ZMod p, ν x) = 1)
    (hν_const : ∀ x₁ x₂,
      (orthogonalSubspace V).mkQ x₁ = (orthogonalSubspace V).mkQ x₂ → ν x₁ = ν x₂)
    {ξ : Fin n → ZMod p} (hξ : ξ ∉ V)
    (hviol : ε < ∑ y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
      subsetProb A (cosetFiber (orthogonalSubspace V) y) *
        ‖condExpectMu A (cosetFiber (orthogonalSubspace V) y)
          (fun x ↦ star (fpChar ξ x))‖) :
    ∃ ν' : (Fin n → ZMod p) → ℝ,
      (∀ x, 0 < ν' x) ∧
      (∑ x : Fin n → ZMod p, ν' x) = 1 ∧
      (∀ x₁ x₂,
        (orthogonalSubspace (V ⊔ Submodule.span (ZMod p) {ξ})).mkQ x₁ =
          (orthogonalSubspace (V ⊔ Submodule.span (ZMod p) {ξ})).mkQ x₂ →
          ν' x₁ = ν' x₂) ∧
      discreteKL (uniformMass A) ν' ≤ discreteKL (uniformMass A) ν - ε ^ 2 / 2 := by
  let W := orthogonalSubspace V
  let z : (Fin n → ZMod p) ⧸ W → ℂ := fun y ↦
    condExpectMu A (cosetFiber W y) (fun x ↦ star (fpChar ξ x))
  let ϕ : (Fin n → ZMod p) ⧸ W → ℂ := fun y ↦ alignPhase (z y)
  let d : (Fin n → ZMod p) → ℝ := fun x ↦ (ϕ (W.mkQ x) * star (fpChar ξ x)).re
  have hd_abs : ∀ x, |d x| ≤ 1 := fun x ↦ by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_alignPhase, norm_star, AddChar.norm_apply, mul_one]
  have hd_pos_factor : ∀ x, 0 < 1 + ε * d x := fun x ↦ by
    nlinarith [(abs_le.mp (hd_abs x)).1]
  have hd_mu : ε < ∑ x : Fin n → ZMod p, uniformMass A x * d x := by
    have hsum : (∑ x : Fin n → ZMod p, uniformMass A x * d x) =
        ∑ y : (Fin n → ZMod p) ⧸ W, subsetProb A (cosetFiber W y) * ‖z y‖ := by
      rw [← sum_quotient_sum_cosetFiber W]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hfib : (∑ x ∈ cosetFiber W y, uniformMass A x * d x) =
          (ϕ y * ∑ x ∈ cosetFiber W y, uniformMass A x • star (fpChar ξ x)).re := by
        have h1 : ∀ x ∈ cosetFiber W y,
            uniformMass A x * d x = (ϕ y * (uniformMass A x • star (fpChar ξ x))).re := by
          intro x hx
          have hmk : W.mkQ x = y := mem_cosetFiber_iff.mp hx
          have hrhs : ϕ y * (uniformMass A x • star (fpChar ξ x)) =
              (uniformMass A x : ℂ) * (ϕ y * star (fpChar ξ x)) := by
            rw [Complex.real_smul]; ring
          dsimp only [d]
          rw [hmk, hrhs, re_ofReal_mul]
        rw [Finset.sum_congr rfl h1, ← Complex.re_sum, Finset.mul_sum]
      have hmul_z : ϕ y * (subsetProb A (cosetFiber W y) • z y) =
          (subsetProb A (cosetFiber W y) : ℂ) * (ϕ y * z y) := by
        rw [Complex.real_smul]; ring
      rw [hfib, ← subsetProb_smul_condExpectMu, hmul_z, re_ofReal_mul, re_alignPhase_mul]
    rwa [hsum]
  let V' := V ⊔ Submodule.span (ZMod p) {ξ}
  have hd_const : ∀ x₁ x₂,
      (orthogonalSubspace V').mkQ x₁ = (orthogonalSubspace V').mkQ x₂ → d x₁ = d x₂ := by
    intro x₁ x₂ hmk
    have hmem : x₁ - x₂ ∈ orthogonalSubspace V' :=
      (mem_cosetFiber_mkQ_iff (orthogonalSubspace V') x₂ x₁).mp (mem_cosetFiber_iff.mpr hmk)
    rw [orthogonalSubspace_sup, Submodule.mem_inf] at hmem
    have hmkW : W.mkQ x₁ = W.mkQ x₂ :=
      mem_cosetFiber_iff.mp ((mem_cosetFiber_mkQ_iff W x₂ x₁).mpr hmem.1)
    have hξ_mem : ξ ∈ orthogonalSubspace (orthogonalSubspace (Submodule.span (ZMod p) {ξ})) := by
      rw [orthogonalSubspace_orthogonalSubspace]
      exact Submodule.mem_span_singleton_self ξ
    have hmkξ : (orthogonalSubspace (Submodule.span (ZMod p) {ξ})).mkQ x₁ =
        (orthogonalSubspace (Submodule.span (ZMod p) {ξ})).mkQ x₂ :=
      mem_cosetFiber_iff.mp ((mem_cosetFiber_mkQ_iff _ x₂ x₁).mpr hmem.2)
    have hchar := fpChar_eq_of_mem_orthogonalSubspace hξ_mem hmkξ
    dsimp only [d]
    rw [hmkW, hchar]
  let ν' : (Fin n → ZMod p) → ℝ := fun x ↦ (1 + ε * d x) * ν x
  have hν'_pos : ∀ x, 0 < ν' x := fun x ↦ mul_pos (hd_pos_factor x) (hν_pos x)
  have hd_nu_zero : (∑ x : Fin n → ZMod p, ν x * d x) = 0 := by
    rw [← sum_quotient_sum_cosetFiber W]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W y
    rw [← Submodule.mkQ_apply W x₀]
    have hconst : ∀ x ∈ cosetFiber W (W.mkQ x₀),
        ν x * d x = ν x₀ * (ϕ (W.mkQ x₀) * star (fpChar ξ x)).re := fun x hx ↦ by
      have hmk : W.mkQ x = W.mkQ x₀ := mem_cosetFiber_iff.mp hx
      have hd_eq : d x = (ϕ (W.mkQ x₀) * star (fpChar ξ x)).re := by dsimp only [d]; rw [hmk]
      rw [hν_const x x₀ hmk, hd_eq]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    have hξW : ξ ∉ orthogonalSubspace W := by rwa [orthogonalSubspace_orthogonalSubspace]
    have hexp0 := expect_cosetFiber_star_fpChar_eq_zero hξW (W.mkQ x₀)
    rw [Finset.expect_eq_sum_div_card, div_eq_zero_iff] at hexp0
    have hcard_ne : ((#(cosetFiber W (W.mkQ x₀)) : ℕ) : ℂ) ≠ 0 := by
      rw [card_cosetFiber]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hexp0.resolve_right hcard_ne, mul_zero, Complex.zero_re, mul_zero]
  have hν'_sum : (∑ x : Fin n → ZMod p, ν' x) = 1 := by
    have hexp : ∀ x, ν' x = ν x + ε * (ν x * d x) := fun x ↦ by dsimp only [ν']; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hν_sum, hd_nu_zero, mul_zero,
      add_zero]
  have hν'_const : ∀ x₁ x₂,
      (orthogonalSubspace V').mkQ x₁ = (orthogonalSubspace V').mkQ x₂ → ν' x₁ = ν' x₂ := by
    intro x₁ x₂ hmk
    have hmem : x₁ - x₂ ∈ orthogonalSubspace V' :=
      (mem_cosetFiber_mkQ_iff (orthogonalSubspace V') x₂ x₁).mp (mem_cosetFiber_iff.mpr hmk)
    have hmkW : W.mkQ x₁ = W.mkQ x₂ := mem_cosetFiber_iff.mp
      ((mem_cosetFiber_mkQ_iff W x₂ x₁).mpr (orthogonalSubspace_antitone le_sup_left hmem))
    dsimp only [ν']
    rw [hd_const x₁ x₂ hmk, hν_const x₁ x₂ hmkW]
  have hkl_eq : discreteKL (uniformMass A) ν' =
      discreteKL (uniformMass A) ν -
        ∑ x : Fin n → ZMod p, uniformMass A x * Real.log (1 + ε * d x) := by
    rw [discreteKL, discreteKL, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hμ0 : uniformMass A x = 0
    · rw [hμ0, zero_mul, zero_mul, zero_mul, sub_zero]
    · have h1 : uniformMass A x / ν' x = (uniformMass A x / ν x) / (1 + ε * d x) := by
        dsimp only [ν']
        rw [div_div, mul_comm (ν x)]
      rw [h1, Real.log_div (div_ne_zero hμ0 (hν_pos x).ne') (hd_pos_factor x).ne']
      ring
  have hlog_lb := sum_mul_log_one_add_ge_half_sq (uniformMass_nonneg A)
    (sum_uniformMass_eq_one hA) hε0 hε1 hd_abs hd_mu
  exact ⟨ν', hν'_pos, hν'_sum, hν'_const, by linarith [hkl_eq, hlog_lb]⟩

private theorem chang_kl_induction {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ k : ℕ, ∀ (V₀ : Submodule (ZMod p) (Fin n → ZMod p))
      (ν₀ : (Fin n → ZMod p) → ℝ),
      n - Module.finrank (ZMod p) V₀ ≤ k →
      (∀ x, 0 < ν₀ x) →
      (∑ x : Fin n → ZMod p, ν₀ x) = 1 →
      (∀ x₁ x₂,
        (orthogonalSubspace V₀).mkQ x₁ = (orthogonalSubspace V₀).mkQ x₂ → ν₀ x₁ = ν₀ x₂) →
      ∃ V : Submodule (ZMod p) (Fin n → ZMod p),
        V₀ ≤ V ∧
        ((Module.finrank (ZMod p) V : ℝ) - (Module.finrank (ZMod p) V₀ : ℝ)) ≤
          2 / ε ^ 2 * discreteKL (uniformMass A) ν₀ ∧
        ∀ ξ ∉ V,
          (∑ y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
            subsetProb A (cosetFiber (orthogonalSubspace V) y) *
              ‖condExpectMu A (cosetFiber (orthogonalSubspace V) y)
                (fun x ↦ star (fpChar ξ x))‖) ≤ ε
  | 0, V₀, ν₀, hk, hν_pos, hν_sum, _ => by
    have hle_n : Module.finrank (ZMod p) V₀ ≤ n := by
      simpa [Module.finrank_fin_fun] using V₀.finrank_le
    have htop : V₀ = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [Module.finrank_fin_fun]; omega)
    refine ⟨V₀, le_rfl, ?_, fun ξ hξ ↦ absurd (htop ▸ Submodule.mem_top) hξ⟩
    rw [sub_self]
    exact mul_nonneg (by positivity)
      (discreteKL_nonneg (uniformMass_nonneg A) (sum_uniformMass_eq_one hA) hν_pos hν_sum)
  | k + 1, V₀, ν₀, hk, hν_pos, hν_sum, hν_const => by
    classical
    by_cases hgood : ∀ ξ ∉ V₀,
        (∑ y : (Fin n → ZMod p) ⧸ orthogonalSubspace V₀,
          subsetProb A (cosetFiber (orthogonalSubspace V₀) y) *
            ‖condExpectMu A (cosetFiber (orthogonalSubspace V₀) y)
              (fun x ↦ star (fpChar ξ x))‖) ≤ ε
    · refine ⟨V₀, le_rfl, ?_, hgood⟩
      rw [sub_self]
      exact mul_nonneg (by positivity)
        (discreteKL_nonneg (uniformMass_nonneg A) (sum_uniformMass_eq_one hA) hν_pos hν_sum)
    · push Not at hgood
      obtain ⟨ξ, hξ, hviol⟩ := hgood
      obtain ⟨ν₁, hν₁_pos, hν₁_sum, hν₁_const, hkl_drop⟩ :=
        chang_kl_step A hA hε0 hε1 V₀ ν₀ hν_pos hν_sum hν_const hξ hviol
      let V₁ := V₀ ⊔ Submodule.span (ZMod p) {ξ}
      have hdim₁ : Module.finrank (ZMod p) V₁ = Module.finrank (ZMod p) V₀ + 1 :=
        finrank_sup_span_singleton_of_notMem hξ
      have hle_n₁ : Module.finrank (ZMod p) V₁ ≤ n := by
        simpa [Module.finrank_fin_fun] using V₁.finrank_le
      obtain ⟨V, hV₁V, hdimV, hVgood⟩ :=
        chang_kl_induction A hA hε0 hε1 k V₁ ν₁ (by omega) hν₁_pos hν₁_sum hν₁_const
      refine ⟨V, le_sup_left.trans hV₁V, ?_, hVgood⟩
      have hdim₁R : (Module.finrank (ZMod p) V₁ : ℝ) = (Module.finrank (ZMod p) V₀ : ℝ) + 1 := by
        exact_mod_cast hdim₁
      have hm := mul_le_mul_of_nonneg_left hkl_drop (by positivity : (0 : ℝ) ≤ 2 / ε ^ 2)
      have hc : 2 / ε ^ 2 * (discreteKL (uniformMass A) ν₀ - ε ^ 2 / 2) =
          2 / ε ^ 2 * discreteKL (uniformMass A) ν₀ - 1 := by field_simp [hε0.ne']
      linarith

private theorem norm_expect_le_expect_norm {α : Type*} [Fintype α] (g : α → ℂ) :
    ‖𝔼 y : α, g y‖ ≤ 𝔼 y : α, ‖g y‖ := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

/-- **Strengthened Chang's lemma (conditional-expectation form).** For any non-empty subset
$A \subseteq \mathbb{F}_p^n$ of density $\alpha > 0$ and $\varepsilon \in (0, 1)$, there exists a
subspace $V \le \mathbb{F}_p^n$ with $\dim(V) \le 2\varepsilon^{-2}\log(1/\alpha)$ such that
$\sum_{y \in \mathbb{F}_p^n / V^\perp} \mu_A(F_{V, y})
\|\mathbb{E}_{x \sim \mu_A \mid F_{V, y}} \overline{\chi_\xi(x)}\| \le \varepsilon$ for every
$\xi \notin V$. -/
theorem chang_strengthened_restated {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ V : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) V : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ ξ ∉ V,
        (∑ y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
          subsetProb A (cosetFiber (orthogonalSubspace V) y) *
            ‖condExpectMu A (cosetFiber (orthogonalSubspace V) y)
              (fun x ↦ star (fpChar ξ x))‖) ≤ ε := by
  have huniv_pos : ∀ x : Fin n → ZMod p, 0 < uniformMass Finset.univ x := fun x ↦ by
    simp only [uniformMass_apply, Finset.mem_univ, ↓reduceIte, Finset.card_univ, inv_pos]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have huniv_const : ∀ x₁ x₂ : Fin n → ZMod p,
      (orthogonalSubspace (⊥ : Submodule (ZMod p) (Fin n → ZMod p))).mkQ x₁ =
        (orthogonalSubspace (⊥ : Submodule (ZMod p) (Fin n → ZMod p))).mkQ x₂ →
        uniformMass Finset.univ x₁ = uniformMass Finset.univ x₂ :=
    fun _ _ _ ↦ by simp only [uniformMass_apply, Finset.mem_univ, ↓reduceIte]
  obtain ⟨V, _, hdim, hgood⟩ := chang_kl_induction A hA hε0 hε1 n ⊥ (uniformMass Finset.univ)
    (by simp) huniv_pos (sum_uniformMass_eq_one Finset.univ_nonempty) huniv_const
  rw [finrank_bot, Nat.cast_zero, sub_zero, discreteKL_uniformMass_univ hA] at hdim
  exact ⟨V, hdim, hgood⟩

/-- **Strengthened Chang's lemma.** For any non-empty subset $A \subseteq \mathbb{F}_p^n$ of
density $\alpha$ and $\varepsilon \in (0, 1)$, there exists a subspace $V \le \mathbb{F}_p^n$ with
$\dim(V) \le 2\varepsilon^{-2}\log(1/\alpha)$ such that for every $\xi \notin V$,
$\mathbb{E}_{y \in \mathbb{F}_p^n / V^\perp}
\|\mathbb{E}_{x \in y + V^\perp} \mathbf{1}_A(x)\,\overline{\chi_\xi(x)}\| \le \varepsilon\alpha$.
-/
theorem chang_strengthened {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ V : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) V : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ ξ ∉ V,
        (𝔼 y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
          ‖𝔼 x ∈ cosetFiber (orthogonalSubspace V) y,
            fpIndicator A x * star (fpChar ξ x)‖) ≤ ε * (A.dens : ℝ) := by
  obtain ⟨V, hdim, hbound⟩ := chang_strengthened_restated A hA hε0 hε1
  have hα : 0 < (A.dens : ℝ) := by exact_mod_cast hA.dens_pos
  refine ⟨V, hdim, fun ξ hξ ↦ ?_⟩
  have h := hbound ξ hξ
  rw [sum_subsetProb_norm_condExpectMu_eq A hA V ξ] at h
  have hmul := mul_le_mul_of_nonneg_right h hα.le
  rwa [inv_mul_eq_div, div_mul_cancel₀ _ hα.ne'] at hmul

/-- **Strengthened Chang's lemma (normalized coset-weight form).** For any non-empty subset
$A \subseteq \mathbb{F}_p^n$ of density $\alpha > 0$ and $\varepsilon \in (0, 1)$, there exists a
subspace $V \le \mathbb{F}_p^n$ with $\dim(V) \le 2\varepsilon^{-2}\log(1/\alpha)$ such that for
every $\xi \notin V$,
$\mathbb{E}_{y \in \mathbb{F}_p^n / V^\perp}
\|\mathbb{E}_{x \in A} w_{V, y}(x)\,\overline{\chi_\xi(x)}\| \le \varepsilon$, where
$w_{V, y}(x) = |\mathbb{F}_p^n / V^\perp|\,\mathbf{1}_{y + V^\perp}(x)$. -/
theorem chang_strengthened_cosetWeight {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ V : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) V : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ ξ ∉ V,
        (𝔼 y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
          ‖𝔼 x ∈ A, (cosetWeight V y x : ℂ) * star (fpChar ξ x)‖) ≤ ε := by
  obtain ⟨V, hdim, hbound⟩ := chang_strengthened A hA hε0 hε1
  have hα : 0 < (A.dens : ℝ) := by exact_mod_cast hA.dens_pos
  refine ⟨V, hdim, fun ξ hξ ↦ ?_⟩
  rw [expect_norm_expect_subset_cosetWeight_eq A hA V ξ, inv_mul_eq_div, div_le_iff₀ hα]
  exact hbound ξ hξ

/-- **Chang's lemma (coset form).** For any non-empty subset $A \subseteq \mathbb{F}_p^n$ of
density $\alpha$ and $\varepsilon \in (0, 1)$, there exists a subspace $V \le \mathbb{F}_p^n$ with
$\dim(V) \le 2\varepsilon^{-2}\log(1/\alpha)$ such that for every $\xi \notin V$,
$\|\mathbb{E}_{y \in \mathbb{F}_p^n / V^\perp} \mathbb{E}_{x \in y + V^\perp}
\mathbf{1}_A(x)\,\overline{\chi_\xi(x)}\| \le \varepsilon\alpha$. -/
theorem chang_coset_form {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ V : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) V : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ ξ ∉ V,
        ‖𝔼 y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
          𝔼 x ∈ cosetFiber (orthogonalSubspace V) y,
            fpIndicator A x * star (fpChar ξ x)‖ ≤ ε * (A.dens : ℝ) := by
  obtain ⟨V, hdim, hbound⟩ := chang_strengthened A hA hε0 hε1
  exact ⟨V, hdim, fun ξ hξ ↦ (norm_expect_le_expect_norm _).trans (hbound ξ hξ)⟩

/-- **Chang's lemma.** For any non-empty subset $A \subseteq \mathbb{F}_p^n$ of density $\alpha$
and $\varepsilon \in (0, 1)$, there exists a subspace $V \le \mathbb{F}_p^n$ with
$\dim(V) \le 2\varepsilon^{-2}\log(1/\alpha)$ such that $\mathrm{Spec}_\varepsilon(A) \subseteq V$.
-/
theorem chang_original {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ V : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) V : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      (fpLargeSpectrum A ε : Set (Fin n → ZMod p)) ⊆ (V : Set (Fin n → ZMod p)) := by
  obtain ⟨V, hdim, hcoset⟩ := chang_coset_form A hA hε0 hε1
  exact ⟨V, hdim, (forall_notMem_coset_bound_iff_subset A V ε).mp hcoset⟩

/-! ### Subspace $L^1$-Stability of Coset Density Averages and Recovery -/

/-- Coset-averaged density $h_V(x) = \mathbb{E}_{y \in x + V^\perp} h(y)$ of a real-valued function
$h \colon \mathbb{F}_p^n \to \mathbb{R}$ along cosets of $V^\perp$. -/
noncomputable def cosetDensityAvg {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (h : (Fin n → ZMod p) → ℝ) (x : Fin n → ZMod p) : ℝ :=
  𝔼 y ∈ cosetFiber (orthogonalSubspace V) ((orthogonalSubspace V).mkQ x), h y

/-- Function-level definitional unfolding of `cosetDensityAvg`. -/
theorem cosetDensityAvg_def {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (h : (Fin n → ZMod p) → ℝ) :
    cosetDensityAvg V h = fun x ↦
      𝔼 y ∈ cosetFiber (orthogonalSubspace V) ((orthogonalSubspace V).mkQ x), h y := rfl

/-- Pointwise evaluation of `cosetDensityAvg`. -/
@[simp, grind =]
theorem cosetDensityAvg_apply {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (h : (Fin n → ZMod p) → ℝ) (x : Fin n → ZMod p) :
    cosetDensityAvg V h x =
      𝔼 y ∈ cosetFiber (orthogonalSubspace V) ((orthogonalSubspace V).mkQ x), h y := rfl

/-- `cosetDensityAvg V h` preserves pointwise nonnegativity. -/
theorem cosetDensityAvg_nonneg {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    {h : (Fin n → ZMod p) → ℝ} (hh : ∀ x, 0 ≤ h x) (x : Fin n → ZMod p) :
    0 ≤ cosetDensityAvg V h x := by
  rw [cosetDensityAvg_apply, Finset.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun y _ ↦ hh y) (Nat.cast_nonneg _)

/-- `cosetDensityAvg V h` is constant on cosets of `orthogonalSubspace V`. -/
theorem cosetDensityAvg_eq_of_mkQ_eq {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (h : (Fin n → ZMod p) → ℝ) {x₁ x₂ : Fin n → ZMod p}
    (hmk : (orthogonalSubspace V).mkQ x₁ = (orthogonalSubspace V).mkQ x₂) :
    cosetDensityAvg V h x₁ = cosetDensityAvg V h x₂ := by
  simp [cosetDensityAvg_apply, hmk]

/-- At `V = ⊥`, `cosetDensityAvg ⊥ h` equals the uniform expectation of `h` on $\mathbb{F}_p^n$. -/
theorem cosetDensityAvg_bot {p n : ℕ} [Fact p.Prime]
    (h : (Fin n → ZMod p) → ℝ) (x : Fin n → ZMod p) :
    cosetDensityAvg ⊥ h x = 𝔼 y : Fin n → ZMod p, h y := by
  rw [cosetDensityAvg_apply]
  have hfib : cosetFiber (orthogonalSubspace (⊥ : Submodule (ZMod p) (Fin n → ZMod p)))
      ((orthogonalSubspace (⊥ : Submodule (ZMod p) (Fin n → ZMod p))).mkQ x) = Finset.univ := by
    ext y
    rw [mem_cosetFiber_mkQ_iff]
    simp only [mem_orthogonalSubspace_iff, Submodule.mem_bot, forall_eq, dotProduct_zero,
      Finset.mem_univ]
  rw [hfib]

/-- At `V = ⊤`, `cosetDensityAvg ⊤ h` recovers `h` pointwise. -/
theorem cosetDensityAvg_top {p n : ℕ} [Fact p.Prime]
    (h : (Fin n → ZMod p) → ℝ) (x : Fin n → ZMod p) :
    cosetDensityAvg ⊤ h x = h x := by
  rw [cosetDensityAvg_apply]
  have hfib : cosetFiber (orthogonalSubspace (⊤ : Submodule (ZMod p) (Fin n → ZMod p)))
      ((orthogonalSubspace (⊤ : Submodule (ZMod p) (Fin n → ZMod p))).mkQ x) = {x} := by
    ext y
    rw [mem_cosetFiber_mkQ_iff, mem_orthogonalSubspace_iff, Finset.mem_singleton]
    refine ⟨fun hy ↦ sub_eq_zero.mp (funext fun i ↦ ?_),
      fun hy ξ _ ↦ by rw [hy, sub_self, zero_dotProduct]⟩
    simpa using hy (Pi.single i 1) Submodule.mem_top
  rw [hfib, Finset.expect_singleton]

private theorem expect_submodule_shift {p n : ℕ} [Fact p.Prime]
    {E : Type*} [AddCommGroup E] [Module ℚ≥0 E]
    {W' W : Submodule (ZMod p) (Fin n → ZMod p)} (hW'W : W' ≤ W)
    (g : (Fin n → ZMod p) → E) (x : Fin n → ZMod p) (u : W') :
    (𝔼 w : W, g (x + w.1 + u.1)) = 𝔼 w : W, g (x + w.1) := by
  let uW : W := ⟨u.1, hW'W u.2⟩
  simp only [Finset.expect, Finset.card_univ]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight uW) _ _ fun w ↦ ?_
  simp [uW, add_assoc]

/-- Tower property for `cosetDensityAvg`: if $V \le V'$, averaging $h_{V'}$ along cosets of
$V^\perp$ recovers $h_V$. -/
theorem cosetDensityAvg_cosetDensityAvg_of_le {p n : ℕ} [Fact p.Prime]
    {V V' : Submodule (ZMod p) (Fin n → ZMod p)} (hle : V ≤ V')
    (h : (Fin n → ZMod p) → ℝ) (x : Fin n → ZMod p) :
    cosetDensityAvg V (cosetDensityAvg V' h) x = cosetDensityAvg V h x := by
  have hW'W : orthogonalSubspace V' ≤ orthogonalSubspace V := orthogonalSubspace_antitone hle
  rw [cosetDensityAvg_apply, expect_cosetFiber_mkQ, cosetDensityAvg_apply, expect_cosetFiber_mkQ]
  have hinner : ∀ w : orthogonalSubspace V,
      cosetDensityAvg V' h (x + w.1) = 𝔼 u : orthogonalSubspace V', h (x + w.1 + u.1) :=
    fun w ↦ by rw [cosetDensityAvg_apply, expect_cosetFiber_mkQ]
  simp_rw [hinner]
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl fun u _ ↦ expect_submodule_shift hW'W h x u).trans ?_
  exact Finset.expect_const Finset.univ_nonempty _

/-- Expectation invariance of `cosetDensityAvg`: $\mathbb{E}_x h_V(x) = \mathbb{E}_x h(x)$. -/
theorem expect_cosetDensityAvg {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (h : (Fin n → ZMod p) → ℝ) :
    (𝔼 x : Fin n → ZMod p, cosetDensityAvg V h x) = 𝔼 x : Fin n → ZMod p, h x := by
  have h := cosetDensityAvg_cosetDensityAvg_of_le (bot_le : ⊥ ≤ V) h 0
  rwa [cosetDensityAvg_bot, cosetDensityAvg_bot] at h

private theorem three_mul_sq_sub_one_le_klFun {t : ℝ} (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * InformationTheory.klFun t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [InformationTheory.klFun_zero]
    norm_num
  · let g : ℝ → ℝ := fun s ↦ (s + 1) * Real.log s - 2 * (s - 1)
    have hg_deriv : ∀ s > 0, HasDerivAt g (Real.log s + s⁻¹ - 1) s := fun s hs ↦ by
      have hd1 := ((hasDerivAt_id' s).add_const (1 : ℝ)).fun_mul (Real.hasDerivAt_log hs.ne')
      have hd2 := ((hasDerivAt_id' s).sub_const (1 : ℝ)).const_mul (2 : ℝ)
      refine (hd1.fun_sub hd2).congr_deriv ?_
      field_simp [hs.ne']
      ring
    have hg_mono : MonotoneOn g (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
        (by rw [interior_Ioi]; exact fun s hs ↦
          (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Ioi] at hs
      rw [(hg_deriv s hs).deriv]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
      rw [Real.log_inv] at hlog
      linarith
    have hg1 : g 1 = 0 := by simp [g]
    let φ : ℝ → ℝ := fun s ↦ (2 * s + 4) * InformationTheory.klFun s - 3 * (s - 1) ^ 2
    have hφ_deriv : ∀ s > 0, HasDerivAt φ (4 * g s) s := fun s hs ↦ by
      have hd1 := (((hasDerivAt_id' s).const_mul (2 : ℝ)).add_const (4 : ℝ)).fun_mul
        (InformationTheory.hasDerivAt_klFun hs.ne')
      have hd2 := (((hasDerivAt_id' s).sub_const (1 : ℝ)).pow 2).const_mul (3 : ℝ)
      refine (hd1.fun_sub hd2).congr_deriv ?_
      dsimp only [g]
      rw [InformationTheory.klFun_apply]
      ring
    have hφ1 : φ 1 = 0 := by simp [φ, InformationTheory.klFun_one]
    have hφ_nn : 0 ≤ φ t := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have hanti : AntitoneOn φ (Set.Icc t 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t 1)
            (fun s hs ↦ (hφ_deriv s (ht_pos.trans_le hs.1)).continuousAt.continuousWithinAt)
            (fun s hs ↦ (hφ_deriv s
              (ht_pos.trans_le (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
            fun s hs ↦ ?_
          have hs' := interior_subset hs
          have hs_pos : 0 < s := ht_pos.trans_le hs'.1
          rw [(hφ_deriv s hs_pos).deriv]
          have hg_le : g s ≤ 0 := hg1 ▸ hg_mono hs_pos (zero_lt_one' ℝ) hs'.2
          linarith
        rw [← hφ1]
        exact hanti ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
      · have hmono : MonotoneOn φ (Set.Icc 1 t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 1 t)
            (fun s hs ↦ (hφ_deriv s (zero_lt_one.trans_le hs.1)).continuousAt.continuousWithinAt)
            (fun s hs ↦ (hφ_deriv s (zero_lt_one.trans_le
              (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
            fun s hs ↦ ?_
          have hs' := interior_subset hs
          have hs_pos : 0 < s := zero_lt_one.trans_le hs'.1
          rw [(hφ_deriv s hs_pos).deriv]
          have hg_ge : 0 ≤ g s := hg1 ▸ hg_mono (zero_lt_one' ℝ) hs_pos hs'.1
          linarith
        rw [← hφ1]
        exact hmono ⟨le_rfl, ht1.le⟩ ⟨ht1.le, le_rfl⟩ ht1.le
    dsimp only [φ] at hφ_nn
    linarith

private theorem expect_pinsker_density {G : Type*} [Fintype G] [Nonempty G]
    {f g : G → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_mean : (𝔼 x : G, f x) = 1) (hg_mean : (𝔼 x : G, g x) = 1)
    (hac : ∀ x, g x = 0 → f x = 0) :
    (𝔼 x : G, |f x - g x|) ^ 2 / 2 ≤ 𝔼 x : G, f x * Real.log (f x / g x) := by
  classical
  let u : G → ℝ := fun x ↦ Real.sqrt (2 * f x + 4 * g x)
  let v : G → ℝ := fun x ↦ if g x = 0 then 0 else |f x - g x| / u x
  have huv : ∀ x, |f x - g x| = u x * v x := fun x ↦ by
    dsimp only [v]
    split_ifs with hg0
    · simp [hg0, hac x hg0]
    · have hg_pos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hg0)
      have hu_pos : 0 < u x := Real.sqrt_pos.mpr (by linarith [hf_nn x])
      exact (mul_div_cancel₀ _ hu_pos.ne').symm
  have hu_sq : ∀ x, u x ^ 2 = 2 * f x + 4 * g x := fun x ↦
    Real.sq_sqrt (by linarith [hf_nn x, hg_nn x])
  have hv_sq : ∀ x, 3 * v x ^ 2 ≤ f x * Real.log (f x / g x) + g x - f x := fun x ↦ by
    dsimp only [v]
    split_ifs with hg0
    · simp [hg0, hac x hg0]
    · have hg_pos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hg0)
      have hden_pos : 0 < 2 * f x + 4 * g x := by linarith [hf_nn x]
      rw [div_pow, sq_abs, hu_sq x, mul_div_assoc', div_le_iff₀ hden_pos]
      have hkl := three_mul_sq_sub_one_le_klFun (div_nonneg (hf_nn x) hg_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hkl (sq_nonneg (g x))
      have hlhs : g x ^ 2 * (3 * (f x / g x - 1) ^ 2) = 3 * (f x - g x) ^ 2 := by
        field_simp [hg_pos.ne']
      have hrhs : g x ^ 2 * ((2 * (f x / g x) + 4) * InformationTheory.klFun (f x / g x)) =
          (f x * Real.log (f x / g x) + g x - f x) * (2 * f x + 4 * g x) := by
        rw [InformationTheory.klFun_apply]
        field_simp [hg_pos.ne']
      rwa [hlhs, hrhs] at hmul
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_sum : (∑ x : G, f x) = Fintype.card G := by
    rwa [Fintype.expect_eq_sum_div_card, div_eq_one_iff_eq hGpos.ne'] at hf_mean
  have hg_sum : (∑ x : G, g x) = Fintype.card G := by
    rwa [Fintype.expect_eq_sum_div_card, div_eq_one_iff_eq hGpos.ne'] at hg_mean
  have hexp_u : (𝔼 x : G, u x ^ 2) = 6 := by
    simp_rw [hu_sq, Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf_sum, hg_sum]
    field_simp [hGpos.ne']
    ring
  have hexp_v : 3 * (𝔼 x : G, v x ^ 2) ≤ 𝔼 x : G, f x * Real.log (f x / g x) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, mul_div_assoc',
      div_le_div_iff_of_pos_right hGpos, Finset.mul_sum]
    refine (Finset.sum_le_sum fun x _ ↦ hv_sq x).trans_eq ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hg_sum, hf_sum]
    ring
  have hexp_cs : (𝔼 x : G, |f x - g x|) ^ 2 ≤ (𝔼 x : G, u x ^ 2) * (𝔼 x : G, v x ^ 2) := by
    simp_rw [huv, Fintype.expect_eq_sum_div_card]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
  rw [hexp_u] at hexp_cs
  linarith

private noncomputable def densityEnt {p n : ℕ} [NeZero p] (g : (Fin n → ZMod p) → ℝ) : ℝ :=
  𝔼 x : Fin n → ZMod p, g x * Real.log (g x)

private theorem cosetDensityAvg_eq_zero_of_le {p n : ℕ} [Fact p.Prime]
    {V V' : Submodule (ZMod p) (Fin n → ZMod p)} (hle : V ≤ V')
    {h : (Fin n → ZMod p) → ℝ} (hh_nn : ∀ x, 0 ≤ h x)
    {x : Fin n → ZMod p} (hz : cosetDensityAvg V h x = 0) :
    cosetDensityAvg V' h x = 0 := by
  have havg := cosetDensityAvg_cosetDensityAvg_of_le hle h x
  rw [hz, cosetDensityAvg_apply, Finset.expect_eq_sum_div_card, div_eq_zero_iff] at havg
  have hcard_ne :
      ((#(cosetFiber (orthogonalSubspace V) ((orthogonalSubspace V).mkQ x)) : ℕ) : ℝ) ≠ 0 := by
    rw [card_cosetFiber]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ cosetDensityAvg_nonneg V' hh_nn y).mp
    (havg.resolve_right hcard_ne) x (by simp)

private theorem densityEnt_sub_eq_expect_log_div {p n : ℕ} [Fact p.Prime]
    {V V' : Submodule (ZMod p) (Fin n → ZMod p)} (hle : V ≤ V')
    {h : (Fin n → ZMod p) → ℝ} (hh_nn : ∀ x, 0 ≤ h x) :
    densityEnt (cosetDensityAvg V' h) - densityEnt (cosetDensityAvg V h) =
      𝔼 x : Fin n → ZMod p,
        cosetDensityAvg V' h x * Real.log (cosetDensityAvg V' h x / cosetDensityAvg V h x) := by
  have hcross :
      (𝔼 x : Fin n → ZMod p, cosetDensityAvg V' h x * Real.log (cosetDensityAvg V h x)) =
        densityEnt (cosetDensityAvg V h) := by
    let W := orthogonalSubspace V
    rw [← expect_quotient_expect_cosetFiber W, densityEnt, ← expect_quotient_expect_cosetFiber W]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W y
    rw [← Submodule.mkQ_apply W x₀]
    have hconst₁ : ∀ x ∈ cosetFiber W (W.mkQ x₀),
        cosetDensityAvg V' h x * Real.log (cosetDensityAvg V h x) =
          cosetDensityAvg V' h x * Real.log (cosetDensityAvg V h x₀) := fun x hx ↦ by
      rw [cosetDensityAvg_eq_of_mkQ_eq V h (mem_cosetFiber_iff.mp hx)]
    have hconst₂ : ∀ x ∈ cosetFiber W (W.mkQ x₀),
        cosetDensityAvg V h x * Real.log (cosetDensityAvg V h x) =
          cosetDensityAvg V h x₀ * Real.log (cosetDensityAvg V h x₀) := fun x hx ↦ by
      rw [cosetDensityAvg_eq_of_mkQ_eq V h (mem_cosetFiber_iff.mp hx)]
    rw [Finset.expect_congr rfl hconst₁, Finset.expect_congr rfl hconst₂]
    simp only [Finset.expect_eq_sum_div_card, ← Finset.sum_mul, mul_div_right_comm]
    congr 1
    have htower := cosetDensityAvg_cosetDensityAvg_of_le hle h x₀
    rw [cosetDensityAvg_apply, Finset.expect_eq_sum_div_card] at htower
    have hcard_ne : ((#(cosetFiber W (W.mkQ x₀)) : ℕ) : ℝ) ≠ 0 := by
      rw [card_cosetFiber]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [htower, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_ne]
  have hpt : ∀ x : Fin n → ZMod p,
      cosetDensityAvg V' h x * Real.log (cosetDensityAvg V' h x / cosetDensityAvg V h x) =
        cosetDensityAvg V' h x * Real.log (cosetDensityAvg V' h x) -
          cosetDensityAvg V' h x * Real.log (cosetDensityAvg V h x) := fun x ↦ by
    by_cases h0 : cosetDensityAvg V' h x = 0
    · rw [h0, zero_mul, zero_mul, zero_mul, sub_zero]
    · have hV0 : cosetDensityAvg V h x ≠ 0 := fun hz ↦
        h0 (cosetDensityAvg_eq_zero_of_le hle hh_nn hz)
      rw [Real.log_div h0 hV0]
      ring
  simp_rw [hpt, Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib, sub_div]
  rw [← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card, hcross]
  rfl

private theorem expect_abs_cosetDensityAvg_sub_sq_le {p n : ℕ} [Fact p.Prime]
    {V V' : Submodule (ZMod p) (Fin n → ZMod p)} (hle : V ≤ V')
    {h : (Fin n → ZMod p) → ℝ} (hh_nn : ∀ x, 0 ≤ h x)
    (hh_mean : (𝔼 x : Fin n → ZMod p, h x) = 1) :
    (𝔼 x : Fin n → ZMod p, |cosetDensityAvg V' h x - cosetDensityAvg V h x|) ^ 2 / 2 ≤
      densityEnt (cosetDensityAvg V' h) - densityEnt (cosetDensityAvg V h) := by
  rw [densityEnt_sub_eq_expect_log_div hle hh_nn]
  exact expect_pinsker_density
    (cosetDensityAvg_nonneg V' hh_nn)
    (cosetDensityAvg_nonneg V hh_nn)
    ((expect_cosetDensityAvg V' h).trans hh_mean)
    ((expect_cosetDensityAvg V h).trans hh_mean)
    fun _ hz ↦ cosetDensityAvg_eq_zero_of_le hle hh_nn hz

private theorem cosetDensityAvg_stability_induction {p n : ℕ} [Fact p.Prime]
    {h : (Fin n → ZMod p) → ℝ} (hh_nn : ∀ x, 0 ≤ h x)
    (hh_mean : (𝔼 x : Fin n → ZMod p, h x) = 1)
    {ε : ℝ} (hε0 : 0 < ε) {r : ℕ} (hr : 1 ≤ r) :
    ∀ k : ℕ, ∀ V₀ : Submodule (ZMod p) (Fin n → ZMod p),
      n - Module.finrank (ZMod p) V₀ ≤ k →
      ∃ V : Submodule (ZMod p) (Fin n → ZMod p),
        V₀ ≤ V ∧
        ((Module.finrank (ZMod p) V : ℝ) - (Module.finrank (ZMod p) V₀ : ℝ)) ≤
          (2 * (r : ℝ) / ε ^ 2) * (densityEnt h - densityEnt (cosetDensityAvg V₀ h)) ∧
        ∀ V' : Submodule (ZMod p) (Fin n → ZMod p),
          V ≤ V' → Module.finrank (ZMod p) V' - Module.finrank (ZMod p) V ≤ r →
            (𝔼 x : Fin n → ZMod p,
              |cosetDensityAvg V' h x - cosetDensityAvg V h x|) ≤ ε
  | 0, V₀, hk => by
    have hle_n : Module.finrank (ZMod p) V₀ ≤ n := by
      simpa [Module.finrank_fin_fun] using V₀.finrank_le
    have htop : V₀ = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    refine ⟨V₀, le_rfl, ?_, fun V' hVV' _ ↦ ?_⟩
    · subst htop
      have hent_top : densityEnt (cosetDensityAvg ⊤ h) = densityEnt h := by
        simp only [densityEnt, cosetDensityAvg_top]
      rw [sub_self, hent_top, sub_self, mul_zero]
    · have hV' : V' = V₀ := le_antisymm (htop ▸ le_top) hVV'
      subst hV'
      simp [hε0.le]
  | k + 1, V₀, hk => by
    classical
    by_cases hgood : ∀ V' : Submodule (ZMod p) (Fin n → ZMod p),
        V₀ ≤ V' → Module.finrank (ZMod p) V' - Module.finrank (ZMod p) V₀ ≤ r →
          (𝔼 x : Fin n → ZMod p, |cosetDensityAvg V' h x - cosetDensityAvg V₀ h x|) ≤ ε
    · refine ⟨V₀, le_rfl, ?_, hgood⟩
      rw [sub_self]
      have hpin := expect_abs_cosetDensityAvg_sub_sq_le (le_top : V₀ ≤ ⊤) hh_nn hh_mean
      have hent_top : densityEnt (cosetDensityAvg ⊤ h) = densityEnt h := by
        simp only [densityEnt, cosetDensityAvg_top]
      rw [hent_top] at hpin
      have hsq_nn : 0 ≤ (𝔼 x : Fin n → ZMod p,
          |cosetDensityAvg ⊤ h x - cosetDensityAvg V₀ h x|) ^ 2 / 2 := by positivity
      exact mul_nonneg (by positivity) (by linarith)
    · push Not at hgood
      obtain ⟨V₁, hV₀V₁, hdim_le_r, hviol⟩ := hgood
      have hne_V : V₀ ≠ V₁ := fun heq ↦ by
        subst heq; simp only [sub_self, abs_zero, Finset.expect_const_zero] at hviol; linarith
      have hlt_dim : Module.finrank (ZMod p) V₀ < Module.finrank (ZMod p) V₁ :=
        lt_of_le_of_ne (Submodule.finrank_mono hV₀V₁) fun heq ↦
          hne_V (Submodule.eq_of_le_of_finrank_eq hV₀V₁ heq)
      have hle_n₁ : Module.finrank (ZMod p) V₁ ≤ n := by
        simpa [Module.finrank_fin_fun] using V₁.finrank_le
      have hpin := expect_abs_cosetDensityAvg_sub_sq_le hV₀V₁ hh_nn hh_mean
      have hdrop :
          ε ^ 2 / 2 < densityEnt (cosetDensityAvg V₁ h) - densityEnt (cosetDensityAvg V₀ h) := by
        linarith [pow_lt_pow_left₀ hviol hε0.le two_ne_zero]
      obtain ⟨V, hV₁V, hdimV, hVgood⟩ :=
        cosetDensityAvg_stability_induction hh_nn hh_mean hε0 hr k V₁ (by omega)
      refine ⟨V, hV₀V₁.trans hV₁V, ?_, hVgood⟩
      have hstep_dim :
          ((Module.finrank (ZMod p) V₁ : ℝ) - (Module.finrank (ZMod p) V₀ : ℝ)) ≤ (r : ℝ) := by
        have hcast : ((Module.finrank (ZMod p) V₁ - Module.finrank (ZMod p) V₀ : ℕ) : ℝ) ≤
            (r : ℝ) := by exact_mod_cast hdim_le_r
        rwa [Nat.cast_sub hlt_dim.le] at hcast
      have hm := mul_le_mul_of_nonneg_left hdrop.le (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) / ε ^ 2)
      have hc : (2 * (r : ℝ) / ε ^ 2) * (ε ^ 2 / 2) = (r : ℝ) := by field_simp [hε0.ne']
      linarith

/-- **Subspace $L^1$-stability of coset density averages.** Let $h \colon \mathbb{F}_p^n \to
[0, \infty)$ have uniform mean $1$. For every $\varepsilon > 0$ (in particular for
$\varepsilon \in (0, 1)$) and every integer $r \ge 1$, there exists a subspace
$V \le \mathbb{F}_p^n$ with $\dim(V) \le (2r/\varepsilon^2)\,\mathbb{E}_x[h(x)\log h(x)]$ such
that for every $V' \ge V$ satisfying $\dim(V') - \dim(V) \le r$,
$\mathbb{E}_x |h_{V'}(x) - h_V(x)| \le \varepsilon$. -/
theorem exists_subspace_expect_abs_cosetDensityAvg_sub_le {p n : ℕ} [Fact p.Prime]
    (h : (Fin n → ZMod p) → ℝ) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_mean : (𝔼 x : Fin n → ZMod p, h x) = 1)
    {ε : ℝ} (hε0 : 0 < ε) {r : ℕ} (hr : 1 ≤ r) :
    ∃ V : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) V : ℝ) ≤
        (2 * (r : ℝ) / ε ^ 2) * (𝔼 x : Fin n → ZMod p, h x * Real.log (h x)) ∧
      ∀ V' : Submodule (ZMod p) (Fin n → ZMod p),
        V ≤ V' → Module.finrank (ZMod p) V' - Module.finrank (ZMod p) V ≤ r →
          (𝔼 x : Fin n → ZMod p, |cosetDensityAvg V' h x - cosetDensityAvg V h x|) ≤ ε := by
  obtain ⟨V, _, hdim, hgood⟩ :=
    cosetDensityAvg_stability_induction hh_nonneg hh_mean hε0 hr n ⊥ (by simp)
  have hent_bot : densityEnt (cosetDensityAvg ⊥ h) = 0 := by
    simp only [densityEnt, cosetDensityAvg_bot, hh_mean, Real.log_one, mul_zero,
      Finset.expect_const_zero]
  rw [finrank_bot, Nat.cast_zero, sub_zero, hent_bot, sub_zero] at hdim
  exact ⟨V, hdim, hgood⟩

/-- For the normalized subset density $h = \alpha^{-1}\mathbf{1}_A$, the entropy functional
$\mathbb{E}_x[h(x)\log h(x)]$ equals $\log(1/\alpha)$. -/
theorem expect_mul_log_normalizedIndicator {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty) :
    (𝔼 x : Fin n → ZMod p,
      ((A.dens : ℝ)⁻¹ * if x ∈ A then (1 : ℝ) else 0) *
        Real.log ((A.dens : ℝ)⁻¹ * if x ∈ A then (1 : ℝ) else 0)) =
      Real.log (1 / (A.dens : ℝ)) := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hGpos : (0 : ℝ) < (Fintype.card (Fin n → ZMod p) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ x : Fin n → ZMod p,
      ((A.dens : ℝ)⁻¹ * if x ∈ A then (1 : ℝ) else 0) *
          Real.log ((A.dens : ℝ)⁻¹ * if x ∈ A then (1 : ℝ) else 0) =
        if x ∈ A then (A.dens : ℝ)⁻¹ * Real.log (1 / (A.dens : ℝ)) else 0 := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [hx, one_div]
  simp_rw [hpt]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, Finset.nnratCast_dens]
  field_simp [hApos.ne', hGpos.ne']

private theorem sum_cosetFiber_cosetDensityAvg_sup_span_mul_star_fpChar {p n : ℕ} [Fact p.Prime]
    (h : (Fin n → ZMod p) → ℝ) {V : Submodule (ZMod p) (Fin n → ZMod p)}
    {ξ : Fin n → ZMod p} (hξ : ξ ∉ V) (x₀ : Fin n → ZMod p) :
    (∑ x ∈ cosetFiber (orthogonalSubspace V) ((orthogonalSubspace V).mkQ x₀),
      (h x : ℂ) * star (fpChar ξ x)) =
      ∑ x ∈ cosetFiber (orthogonalSubspace V) ((orthogonalSubspace V).mkQ x₀),
        ((cosetDensityAvg (V ⊔ Submodule.span (ZMod p) {ξ}) h x -
          cosetDensityAvg V h x : ℝ) : ℂ) * star (fpChar ξ x) := by
  let W := orthogonalSubspace V
  let V' := V ⊔ Submodule.span (ZMod p) {ξ}
  let W' := orthogonalSubspace V'
  have hW'W : W' ≤ W := orthogonalSubspace_antitone le_sup_left
  have hξ_const_W' : ∀ x : Fin n → ZMod p, ∀ u : W',
      star (fpChar ξ (x + u.1)) = star (fpChar ξ x) := fun x u ↦ by
    congr 1
    have hu' : u.1 ∈ orthogonalSubspace (V ⊔ Submodule.span (ZMod p) {ξ}) := u.2
    rw [orthogonalSubspace_sup] at hu'
    have hξ_mem : ξ ∈ orthogonalSubspace (orthogonalSubspace (Submodule.span (ZMod p) {ξ})) := by
      rw [orthogonalSubspace_orthogonalSubspace]; exact Submodule.mem_span_singleton_self ξ
    have hmk : (orthogonalSubspace (Submodule.span (ZMod p) {ξ})).mkQ (x + u.1) =
        (orthogonalSubspace (Submodule.span (ZMod p) {ξ})).mkQ x :=
      mem_cosetFiber_iff.mp ((mem_cosetFiber_mkQ_iff _ x (x + u.1)).mpr (by simpa using hu'.2))
    exact fpChar_eq_of_mem_orthogonalSubspace hξ_mem hmk
  have hcard_ne : ((#(cosetFiber W (W.mkQ x₀)) : ℕ) : ℂ) ≠ 0 := by
    rw [card_cosetFiber]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hproj_V' : (∑ x ∈ cosetFiber W (W.mkQ x₀), (h x : ℂ) * star (fpChar ξ x)) =
      ∑ x ∈ cosetFiber W (W.mkQ x₀), (cosetDensityAvg V' h x : ℂ) * star (fpChar ξ x) := by
    have hexp_eq :
        (𝔼 x ∈ cosetFiber W (W.mkQ x₀), (cosetDensityAvg V' h x : ℂ) * star (fpChar ξ x)) =
          𝔼 x ∈ cosetFiber W (W.mkQ x₀), (h x : ℂ) * star (fpChar ξ x) := by
      rw [expect_cosetFiber_mkQ, expect_cosetFiber_mkQ]
      have hinner : ∀ w : W, (cosetDensityAvg V' h (x₀ + w.1) : ℂ) * star (fpChar ξ (x₀ + w.1)) =
          𝔼 u : W', (h (x₀ + w.1 + u.1) : ℂ) * star (fpChar ξ (x₀ + w.1 + u.1)) := fun w ↦ by
        rw [cosetDensityAvg_apply, expect_cosetFiber_mkQ, Fintype.expect_eq_sum_div_card,
          Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
          Complex.ofReal_natCast, div_mul_eq_mul_div, Finset.sum_mul]
        exact congrArg (· / _) (Finset.sum_congr rfl fun u _ ↦ by rw [hξ_const_W' (x₀ + w.1) u])
      simp_rw [hinner]
      rw [Finset.expect_comm]
      exact (Finset.expect_congr rfl fun u _ ↦ expect_submodule_shift hW'W
        (fun z ↦ (h z : ℂ) * star (fpChar ξ z)) x₀ u).trans
        (Finset.expect_const Finset.univ_nonempty _)
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card] at hexp_eq
    exact ((div_left_inj₀ hcard_ne).mp hexp_eq).symm
  have hzero_V :
      (∑ x ∈ cosetFiber W (W.mkQ x₀), (cosetDensityAvg V h x : ℂ) * star (fpChar ξ x)) = 0 := by
    have hconst : ∀ x ∈ cosetFiber W (W.mkQ x₀),
        (cosetDensityAvg V h x : ℂ) * star (fpChar ξ x) =
          (cosetDensityAvg V h x₀ : ℂ) * star (fpChar ξ x) := fun x hx ↦ by
      rw [cosetDensityAvg_eq_of_mkQ_eq V h (mem_cosetFiber_iff.mp hx)]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
    have hξW : ξ ∉ orthogonalSubspace W := by rwa [orthogonalSubspace_orthogonalSubspace]
    have hexp0 := expect_cosetFiber_star_fpChar_eq_zero hξW (W.mkQ x₀)
    rw [Finset.expect_eq_sum_div_card, div_eq_zero_iff] at hexp0
    rw [hexp0.resolve_right hcard_ne, mul_zero]
  rw [hproj_V', ← sub_zero (∑ x ∈ cosetFiber W (W.mkQ x₀), _), ← hzero_V,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- **Recovery bound from coset density $L^1$-stability.** For $h = \alpha^{-1}\mathbf{1}_A$,
$\xi \notin V$, and $V' = V \sqcup \mathrm{span}\{\xi\}$, the fiberwise conditional-expectation
character sum $\sum_{y \in \mathbb{F}_p^n / V^\perp} \mu_A(F_{V, y})
\|\mathbb{E}_{x \sim \mu_A \mid F_{V, y}} \overline{\chi_\xi(x)}\|$ is bounded above by
$\mathbb{E}_x |h_{V'}(x) - h_V(x)|$. -/
theorem sum_subsetProb_norm_condExpectMu_le_expect_abs_cosetDensityAvg_sub
    {p n : ℕ} [Fact p.Prime] (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    {V : Submodule (ZMod p) (Fin n → ZMod p)} {ξ : Fin n → ZMod p} (hξ : ξ ∉ V) :
    let h : (Fin n → ZMod p) → ℝ := fun x ↦ (A.dens : ℝ)⁻¹ * if x ∈ A then 1 else 0
    let V' : Submodule (ZMod p) (Fin n → ZMod p) := V ⊔ Submodule.span (ZMod p) {ξ}
    (∑ y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
      subsetProb A (cosetFiber (orthogonalSubspace V) y) *
        ‖condExpectMu A (cosetFiber (orthogonalSubspace V) y) (fun x ↦ star (fpChar ξ x))‖) ≤
      𝔼 x : Fin n → ZMod p, |cosetDensityAvg V' h x - cosetDensityAvg V h x| := by
  intro h V'
  let W := orthogonalSubspace V
  have hGpos : (0 : ℝ) < (Fintype.card (Fin n → ZMod p) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hμ_eq_h : ∀ x : Fin n → ZMod p,
      uniformMass A x = (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ * h x := fun x ↦ by
    dsimp only [h]; rw [uniformMass_apply, Finset.nnratCast_dens]
    split_ifs
    · field_simp [hApos.ne', hGpos.ne']
    · simp
  have hfib_bound : ∀ y : (Fin n → ZMod p) ⧸ W,
      subsetProb A (cosetFiber W y) *
        ‖condExpectMu A (cosetFiber W y) (fun x ↦ star (fpChar ξ x))‖ ≤
      (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
        ∑ x ∈ cosetFiber W y, |cosetDensityAvg V' h x - cosetDensityAvg V h x| := by
    intro y
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W y
    rw [← Submodule.mkQ_apply W x₀]
    have hnn := subsetProb_nonneg A (cosetFiber W (W.mkQ x₀))
    have hlhs : subsetProb A (cosetFiber W (W.mkQ x₀)) *
        ‖condExpectMu A (cosetFiber W (W.mkQ x₀)) (fun x ↦ star (fpChar ξ x))‖ =
        (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
          ‖∑ x ∈ cosetFiber W (W.mkQ x₀), (h x : ℂ) * star (fpChar ξ x)‖ := by
      rw [← Real.norm_of_nonneg hnn, ← norm_smul, subsetProb_smul_condExpectMu]
      have h2 : (∑ x ∈ cosetFiber W (W.mkQ x₀), uniformMass A x • star (fpChar ξ x)) =
          (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ •
            ∑ x ∈ cosetFiber W (W.mkQ x₀), (h x : ℂ) * star (fpChar ξ x) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hμ_eq_h x, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGpos.le)]
    rw [hlhs]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hGpos.le)
    rw [sum_cosetFiber_cosetDensityAvg_sup_span_mul_star_fpChar h hξ x₀]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, AddChar.norm_apply, mul_one]
  calc (∑ y : (Fin n → ZMod p) ⧸ W,
        subsetProb A (cosetFiber W y) *
          ‖condExpectMu A (cosetFiber W y) (fun x ↦ star (fpChar ξ x))‖)
      ≤ ∑ y : (Fin n → ZMod p) ⧸ W, (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
          ∑ x ∈ cosetFiber W y, |cosetDensityAvg V' h x - cosetDensityAvg V h x| :=
        Finset.sum_le_sum fun y _ ↦ hfib_bound y
    _ = (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
          ∑ x : Fin n → ZMod p, |cosetDensityAvg V' h x - cosetDensityAvg V h x| := by
        rw [← Finset.mul_sum, sum_quotient_sum_cosetFiber]
    _ = 𝔼 x : Fin n → ZMod p, |cosetDensityAvg V' h x - cosetDensityAvg V h x| := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

/-- **Strengthened Chang's lemma (recovered from coset density $L^1$-stability).** Specializing
subspace $L^1$-stability of coset density averages to $h = \alpha^{-1}\mathbf{1}_A$ and $r = 1$
produces for any non-empty subset $A \subseteq \mathbb{F}_p^n$ of density $\alpha > 0$ and any
$\varepsilon > 0$ a subspace $V \le \mathbb{F}_p^n$ with
$\dim(V) \le 2\varepsilon^{-2}\log(1/\alpha)$ such that
$\sum_{y \in \mathbb{F}_p^n / V^\perp} \mu_A(F_{V, y})
\|\mathbb{E}_{x \sim \mu_A \mid F_{V, y}} \overline{\chi_\xi(x)}\| \le \varepsilon$ for every
$\xi \notin V$. -/
theorem chang_strengthened_restated_of_cosetDensityAvg {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ V : Submodule (ZMod p) (Fin n → ZMod p),
      (Module.finrank (ZMod p) V : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ ξ ∉ V,
        (∑ y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
          subsetProb A (cosetFiber (orthogonalSubspace V) y) *
            ‖condExpectMu A (cosetFiber (orthogonalSubspace V) y)
              (fun x ↦ star (fpChar ξ x))‖) ≤ ε := by
  let h : (Fin n → ZMod p) → ℝ := fun x ↦ (A.dens : ℝ)⁻¹ * if x ∈ A then 1 else 0
  have hα : 0 < (A.dens : ℝ) := by exact_mod_cast hA.dens_pos
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ by dsimp only [h]; split_ifs <;> positivity
  have hh_mean : (𝔼 x : Fin n → ZMod p, h x) = 1 := by
    have hGpos : (0 : ℝ) < (Fintype.card (Fin n → ZMod p) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    dsimp only [h]
    rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.nnratCast_dens]
    field_simp [hα.ne', hGpos.ne']
  obtain ⟨V, hdim, hstab⟩ :=
    exists_subspace_expect_abs_cosetDensityAvg_sub_le h hh_nn hh_mean hε0 (r := 1) le_rfl
  rw [Nat.cast_one, mul_one, expect_mul_log_normalizedIndicator A hA] at hdim
  refine ⟨V, hdim, fun ξ hξ ↦ ?_⟩
  have hrec := sum_subsetProb_norm_condExpectMu_le_expect_abs_cosetDensityAvg_sub A hA hξ
  exact hrec.trans (hstab (V ⊔ Submodule.span (ZMod p) {ξ}) le_sup_left
    (finrank_sup_span_singleton_sub_of_notMem hξ).le)

/-! ### Concrete Non-Degenerate Intended-Domain Witness on `Fin 3 → ZMod 3` -/

/-- Coordinate hyperplane $\{x \in \mathbb{F}_3^3 : x_0 = 0\}$ in 3-dimensional space over the odd
prime $p = 3$. -/
def f3Hyperplane : Finset (Fin 3 → ZMod 3) := Finset.univ.filter fun x ↦ x 0 = 0

/-- Definitional unfolding of `f3Hyperplane`. -/
theorem f3Hyperplane_def : f3Hyperplane = Finset.univ.filter fun x ↦ x 0 = 0 := rfl

/-- Membership characterization for `f3Hyperplane`. -/
@[simp, grind =]
theorem mem_f3Hyperplane_iff {x : Fin 3 → ZMod 3} : x ∈ f3Hyperplane ↔ x 0 = 0 := by
  simp [f3Hyperplane_def]

/-- Non-zero frequency vector $(1, 0, 0) \in \mathbb{F}_3^3$. -/
def f3Freq100 : Fin 3 → ZMod 3 := Pi.single 0 1

/-- Definitional unfolding of `f3Freq100`. -/
theorem f3Freq100_def : f3Freq100 = Pi.single 0 1 := rfl

/-- Coordinate evaluation of `f3Freq100`. -/
@[simp, grind =]
theorem f3Freq100_apply (i : Fin 3) :
    f3Freq100 i = (Pi.single 0 1 : Fin 3 → ZMod 3) i := rfl

/-- `f3Hyperplane` is non-empty. -/
theorem f3Hyperplane_nonempty : f3Hyperplane.Nonempty := ⟨0, by simp⟩

/-- `f3Hyperplane` has density $1/3 \in (0, 1)$ in $\mathbb{F}_3^3$. -/
theorem f3Hyperplane_dens : f3Hyperplane.dens = 1 / 3 := by
  have hcard : #f3Hyperplane = 9 := by decide
  have huniv : Fintype.card (Fin 3 → ZMod 3) = 27 := by decide
  rw [Finset.dens_eq_card_div_card, hcard, huniv]; norm_num

/-- `f3Hyperplane` has strictly positive density strictly less than $1$. -/
theorem f3Hyperplane_dens_pos_and_lt_one :
    0 < f3Hyperplane.dens ∧ f3Hyperplane.dens < 1 := by
  rw [f3Hyperplane_dens]; constructor <;> norm_num

/-- `f3Freq100` is a non-zero element of the $(1/2)$-large spectrum of `f3Hyperplane`. -/
theorem f3Freq100_ne_zero_and_mem_fpLargeSpectrum :
    f3Freq100 ≠ 0 ∧ f3Freq100 ∈ fpLargeSpectrum f3Hyperplane (1 / 2) := by
  refine ⟨fun h ↦ by simpa [f3Freq100_def] using congrFun h 0, ?_⟩
  rw [mem_fpLargeSpectrum_iff, f3Hyperplane_dens]
  have hfour : fpFourier (fpIndicator f3Hyperplane) f3Freq100 = 1 / 3 := by
    rw [fpFourier_apply]
    have hterm : ∀ x : Fin 3 → ZMod 3,
        fpIndicator f3Hyperplane x * star (fpChar f3Freq100 x) = fpIndicator f3Hyperplane x := by
      intro x
      by_cases hx : x ∈ f3Hyperplane
      · have hdot : dotProduct f3Freq100 x = 0 := by
          simp [f3Freq100_def, mem_f3Hyperplane_iff.mp hx]
        rw [fpIndicator_of_mem hx, fpChar_apply, hdot, AddChar.map_zero_eq_one, star_one, mul_one]
      · simp [fpIndicator_of_notMem hx]
    simp_rw [hterm]
    rw [expect_fpIndicator_eq_dens, f3Hyperplane_dens]; norm_num
  rw [hfour]; norm_num

/-- Concrete intended-domain instantiation of `chang_strengthened` on `f3Hyperplane` in
$\mathbb{F}_3^3$ at $\varepsilon = 1/2$, producing a non-trivial subspace $V \le \mathbb{F}_3^3$
($1 \le \dim(V) \le 8\log 3$) satisfying cosetwise $\ell^1$ cancellation outside $V$. -/
theorem chang_strengthened_f3Hyperplane :
    ∃ V : Submodule (ZMod 3) (Fin 3 → ZMod 3),
      1 ≤ Module.finrank (ZMod 3) V ∧
      (Module.finrank (ZMod 3) V : ℝ) ≤ 8 * Real.log 3 ∧
      f3Freq100 ∈ V ∧
      ∀ ξ ∉ V,
        (𝔼 y : (Fin 3 → ZMod 3) ⧸ orthogonalSubspace V,
          ‖𝔼 x ∈ cosetFiber (orthogonalSubspace V) y,
            fpIndicator f3Hyperplane x * star (fpChar ξ x)‖) ≤ 1 / 6 := by
  obtain ⟨V, hdim, hbound⟩ := chang_strengthened f3Hyperplane f3Hyperplane_nonempty
    (ε := 1 / 2) (by norm_num) (by norm_num)
  have hcoset : ∀ ξ ∉ V,
      ‖𝔼 y : (Fin 3 → ZMod 3) ⧸ orthogonalSubspace V,
        𝔼 x ∈ cosetFiber (orthogonalSubspace V) y,
          fpIndicator f3Hyperplane x * star (fpChar ξ x)‖ ≤ (1 / 2) * (f3Hyperplane.dens : ℝ) :=
    fun ξ hξ ↦ (norm_expect_le_expect_norm _).trans (hbound ξ hξ)
  have hsub := (forall_notMem_coset_bound_iff_subset f3Hyperplane V (1 / 2)).mp hcoset
  obtain ⟨hne0, hmem_spec⟩ := f3Freq100_ne_zero_and_mem_fpLargeSpectrum
  have hmemV : f3Freq100 ∈ V := hsub (Finset.mem_coe.mpr hmem_spec)
  have h1le : 1 ≤ Module.finrank (ZMod 3) V := by
    have hle : Submodule.span (ZMod 3) {f3Freq100} ≤ V :=
      (Submodule.span_singleton_le_iff_mem f3Freq100 V).mpr hmemV
    simpa [finrank_span_singleton hne0] using Submodule.finrank_mono hle
  have hdim' : (Module.finrank (ZMod 3) V : ℝ) ≤ 8 * Real.log 3 := by
    rw [f3Hyperplane_dens] at hdim; exact hdim.trans_eq (by norm_num)
  refine ⟨V, h1le, hdim', hmemV, fun ξ hξ ↦ ?_⟩
  have hb := hbound ξ hξ
  rw [f3Hyperplane_dens] at hb; exact hb.trans_eq (by norm_num)

end Papers.arxiv_2605_07916
