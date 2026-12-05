module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.Setup

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spectral Gibbs-State Convergence and Ground-State Local Indistinguishability

This module proves the spectral `β → ∞` convergence estimates of Appendix A
and the ground-state extension of uniform local indistinguishability in Section 4.3 of
Henheik–Lemm–Wessel (`arXiv:2610.25249v1`) under standard Lean axioms:

- **Eigenbasis trace formulas & Lemma A.1 (`\label{lem:betaconv}`, `\eqref{eq:convbetainf}`)**:
  `trace_groundStateProj_mul_eq`, `norm_gibbsDensity_sub_groundStateProj_le_shifted`,
  `norm_gibbsDensity_sub_groundStateProj_le`, and `norm_gibbsDensity_sub_groundStateProj_le_card`.
- **Ground-state local indistinguishability (Section 4.3, lines 1201–1205)**:
  `localIndistinguishability_groundState` and infimum rate properties `zeCONV_sInf_properties`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

section DefinitionalAPIs

/-- For a Hermitian operator `K`, `gibbsDensityMatrix K β` agrees with
`(Tr (exp (-β K)))⁻¹ • exp (-β K)`. -/
theorem gibbsDensityMatrix_eq_trace_inv_smul_exp {Λ S : Type*} [DecidableEq Λ] [Fintype S]
    [DecidableEq S] {Y : Finset Λ} {K : LocalAlg S Y} (hK : K.IsHermitian) (β : ℝ) :
    gibbsDensityMatrix K β =
      (NormedSpace.exp (-(β • K))).trace⁻¹ • NormedSpace.exp (-(β • K)) := by
  have hnegK : (-(β • K)).IsHermitian := (hK.smul (IsSelfAdjoint.all β)).neg
  change Matrix.gibbsDensity K β⁻¹ = _
  rw [Matrix.gibbsDensity_def, inv_inv]
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
  conv_rhs => rw [hnegK.trace_exp_eq_ofReal_re]
  rfl

/-- Definitional unfolding of `localEmbed`. -/
theorem localEmbed_def {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {X Y : Finset Λ} (h : X ⊆ Y) (A : LocalAlg S X) :
    localEmbed h A = TauCeti.QuantumSpin.inclusion h A :=
  rfl

@[simp]
theorem localEmbed_apply {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {X Y : Finset Λ} (h : X ⊆ Y) (A : LocalAlg S X) (σ τ : Y → S) :
    localEmbed h A σ τ =
      if ∀ i : Y, (i : Λ) ∉ X → σ i = τ i then
        A (Finset.restrict₂ (π := fun _ => S) h σ) (Finset.restrict₂ (π := fun _ => S) h τ)
      else 0 :=
  TauCeti.QuantumSpin.inclusion_apply h A σ τ

end DefinitionalAPIs

/-! ### 1. Spectral Expansion and General `β`-Convergence -/

section SpectralConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal entries in the eigenbasis of a Hermitian matrix are bounded by its `L²`-operator
norm. -/
private lemma norm_eigenvectorUnitary_conj_diag_le {K : Matrix ι ι ℂ} (hK : K.IsHermitian)
    (A : Matrix ι ι ℂ) (i : ι) :
    ‖(((hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * A *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ)) i i)‖ ≤ ‖A‖ := by
  let U : Matrix ι ι ℂ := hK.eigenvectorUnitary
  let v : EuclideanSpace ℂ ι := hK.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := (hK.eigenvectorBasis.orthonormal).1 i
  have hinner : ((Uᴴ * A * U) i i) = inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) A v) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, v, U, Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change star ((hK.eigenvectorBasis i).ofLp a) * A a b * (hK.eigenvectorBasis i).ofLp b =
      A a b * (hK.eigenvectorBasis i).ofLp b * star ((hK.eigenvectorBasis i).ofLp a)
    ring
  rw [hinner]
  calc ‖inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) A v)‖
      ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ := norm_inner_le_norm _ _
    _ ≤ ‖A‖ := by
        have h1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) v
        rw [hv_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at h1
        rw [hv_norm, one_mul]
        exact h1

/-- Trace of a matrix conjugated by `hK.eigenvectorUnitary` against a diagonal matrix. -/
private lemma trace_eigenvectorUnitary_diagonal_mul {K : Matrix ι ι ℂ} (hK : K.IsHermitian)
    (d : ι → ℂ) (A : Matrix ι ι ℂ) :
    (((hK.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal d *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) * A).trace =
      ∑ i : ι, (((hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * A *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ)) i i) * d i := by
  let U : Matrix ι ι ℂ := hK.eigenvectorUnitary
  calc ((U * Matrix.diagonal d * Uᴴ) * A).trace
      = ((U * Matrix.diagonal d) * (Uᴴ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Uᴴ * A) * (U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᴴ * A * U) * Matrix.diagonal d).trace := by simp only [Matrix.mul_assoc]
    _ = ∑ i : ι, ((Uᴴ * A * U) i i) * d i := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Spectral expansion of `NormedSpace.exp (-(β • K))` in the eigenbasis of `K`. -/
private lemma exp_neg_smul_eq_eigenvectorUnitary {K : Matrix ι ι ℂ} (hK : K.IsHermitian)
    (β : ℝ) :
    NormedSpace.exp (-(β • K)) =
      (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i : ι => (Real.exp (-β * hK.eigenvalues i) : ℂ)) *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U := hK.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hK_diag : -(β • K) =
      e (Matrix.diagonal (fun i : ι => ((-β * hK.eigenvalues i : ℝ) : ℂ))) := by
    conv_lhs => rw [hK.spectral_theorem]
    ext i j
    simp only [e, Unitary.conjStarAlgAut_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Function.comp_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [Complex.real_smul, ← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : b = a
    · subst ha
      simp only [↓reduceIte]
      change -(β : ℂ) * ((U : Matrix ι ι ℂ) i b * (hK.eigenvalues b : ℂ)) =
        (U : Matrix ι ι ℂ) i b * (-(β : ℂ) * (hK.eigenvalues b : ℂ))
      ring
    · simp only [ha, ↓reduceIte, mul_zero]
  have he_cont : Continuous e := by
    change Continuous fun M : Matrix ι ι ℂ =>
      (U : Matrix ι ι ℂ) * M * star (U : Matrix ι ι ℂ)
    fun_prop
  have hexp : NormedSpace.exp (-(β • K)) =
      e (NormedSpace.exp (Matrix.diagonal (fun i : ι => ((-β * hK.eigenvalues i : ℝ) : ℂ)))) := by
    rw [hK_diag]
    exact (map_exp_of_mem_ball (𝕂 := ℂ) e he_cont _ (by simp [expSeries_radius_eq_top])).symm
  rw [hexp, Matrix.exp_diagonal]
  simp only [e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U]
  congr 2
  ext k j
  simp [Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- Trace of `exp (-(β • K))` as the partition function `∑ i, exp (-β * λ_i)`. -/
private lemma trace_exp_neg_smul_eq {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (-(β • K))).trace =
      ((∑ i : ι, Real.exp (-β * hK.eigenvalues i) : ℝ) : ℂ) := by
  have h1 := trace_eigenvectorUnitary_diagonal_mul hK
    (fun i : ι => (Real.exp (-β * hK.eigenvalues i) : ℂ)) 1
  rw [← exp_neg_smul_eq_eigenvectorUnitary hK β, Matrix.mul_one, Matrix.mul_one] at h1
  have hunit : (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
      (hK.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self hK.eigenvectorUnitary
  rw [hunit] at h1
  simpa [Matrix.one_apply] using h1

/-- Trace of `gibbsDensityMatrix K β * A` in the eigenbasis of `K`. -/
private lemma trace_gibbsDensityMatrix_mul_spectral {Λ S : Type*} [DecidableEq Λ] [Fintype S]
    [DecidableEq S] {Y : Finset Λ} {K : LocalAlg S Y} (hK : K.IsHermitian)
    (β : ℝ) (A : LocalAlg S Y) :
    (gibbsDensityMatrix K β * A).trace =
      ∑ i : Y → S,
        (((hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ)ᴴ * A *
          (hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ)) i i) *
        (((Real.exp (-β * hK.eigenvalues i) /
          ∑ j : Y → S, Real.exp (-β * hK.eigenvalues j) : ℝ) : ℂ)) := by
  rw [gibbsDensityMatrix_eq_trace_inv_smul_exp hK β, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, trace_exp_neg_smul_eq hK β]
  conv_lhs =>
    rw [exp_neg_smul_eq_eigenvectorUnitary hK β, trace_eigenvectorUnitary_diagonal_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- When `K` has a unique gapped ground state (`2 ≤ N` and `g > 0`), the ground-state projection
`groundStateProj hK` has rank 1 onto the unique minimum-eigenvalue eigenvector `i₀`, so
`Tr (ρ_∞[K] A) = ⟨φ₀, A φ₀⟩`. -/
theorem trace_groundStateProj_mul_eq {Λ S : Type*} [DecidableEq Λ] [Fintype S]
    [DecidableEq S] [Nonempty S] {Y : Finset Λ} {K : LocalAlg S Y} (hK : K.IsHermitian)
    {g : ℝ} (hg : 0 < g)
    (hN : 2 ≤ Fintype.card (↥Y → S))
    (hgap : g ≤ hK.eigenvalues₀ ⟨Fintype.card (↥Y → S) - 2, by omega⟩ -
      hK.eigenvalues₀ ⟨Fintype.card (↥Y → S) - 1, by omega⟩)
    (A : LocalAlg S Y) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (↥Y → S)))
    let i₀ : Y → S := e ⟨Fintype.card (↥Y → S) - 1, by omega⟩
    (groundStateProj hK * A).trace =
      ((hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ)ᴴ * A *
        (hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ)) i₀ i₀ := by
  intro e i₀
  let N : ℕ := Fintype.card (↥Y → S)
  let emin : ℝ := hK.eigenvalues₀ ⟨N - 1, by omega⟩
  have heig_i₀ : hK.eigenvalues i₀ = emin := by
    dsimp [i₀, e, emin]
    rw [hK.eigenvalues_apply_equivOfCardEq]
  have heig_ne : ∀ i : Y → S, i ≠ i₀ → emin + g ≤ hK.eigenvalues i := by
    intro i hi
    let k : Fin N := e.symm i
    have hk_ne : k ≠ ⟨N - 1, by omega⟩ := by
      intro hk
      apply hi
      calc i = e (e.symm i) := (e.apply_symm_apply i).symm
        _ = e k := rfl
        _ = i₀ := by rw [hk]
    have hk_le : (k : ℕ) ≤ N - 2 := by
      have hk_lt : (k : ℕ) < N := k.isLt
      have hk_val : (k : ℕ) ≠ N - 1 := fun h => hk_ne (Fin.ext h)
      omega
    have hanti : hK.eigenvalues₀ ⟨N - 2, by omega⟩ ≤ hK.eigenvalues₀ k :=
      hK.eigenvalues₀_antitone hk_le
    have hk_eq : hK.eigenvalues i = hK.eigenvalues₀ k := rfl
    linarith
  have hfilter : (Finset.univ.filter fun j : Fin N => hK.eigenvalues₀ j = emin) =
      {⟨N - 1, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hj => ?_, fun hj => by rw [hj]⟩
    by_contra hne
    have hge := heig_ne (e j) (fun h => hne (e.injective h))
    rw [hK.eigenvalues_apply_equivOfCardEq] at hge
    linarith
  have hmult : (Finset.univ.filter fun j : Fin N => hK.eigenvalues₀ j = emin).card = 1 := by
    rw [hfilter, Finset.card_singleton]
  change (QuantumSpin.groundStateProj hK * A).trace = _
  rw [QuantumSpin.groundStateProj_def, trace_eigenvectorUnitary_diagonal_mul]
  change ∑ i : Y → S,
    (((hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ)ᴴ * A *
      (hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ)) i i) *
    (if hK.eigenvalues i = emin then
      (((Finset.univ.filter fun j : Fin N => hK.eigenvalues₀ j = emin).card : ℂ))⁻¹ else 0) = _
  rw [hmult]
  rw [Finset.sum_eq_single i₀]
  · simp [heig_i₀]
  · intro i _ hi
    have hne : hK.eigenvalues i ≠ emin := by
      have := heig_ne i hi
      linarith
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Shifted partition-function bound (`\eqref{eq:cledosest1}`): if `emin` is the unique
ground-state eigenvalue of `K` separated by gap `g > 0`, then
`|Tr (ρ_β[K] A) - Tr (ρ_∞[K] A)| ≤ 2 ‖A‖ (Z_shift - 1) / Z_shift` where
`Z_shift = ∑ j, exp (-β (λ_j - emin))`. -/
theorem norm_gibbsDensity_sub_groundStateProj_le_shifted {Λ S : Type*} [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S] {Y : Finset Λ} {K : LocalAlg S Y}
    (hK : K.IsHermitian) {g : ℝ} (hg : 0 < g)
    (hN : 2 ≤ Fintype.card (↥Y → S))
    (hgap : g ≤ hK.eigenvalues₀ ⟨Fintype.card (↥Y → S) - 2, by omega⟩ -
      hK.eigenvalues₀ ⟨Fintype.card (↥Y → S) - 1, by omega⟩)
    (β : ℝ) (A : LocalAlg S Y) :
    let emin : ℝ := hK.eigenvalues₀ ⟨Fintype.card (↥Y → S) - 1, by omega⟩
    let Zs : ℝ := ∑ j : Y → S, Real.exp (-β * (hK.eigenvalues j - emin))
    ‖(gibbsDensityMatrix K β * A).trace - (groundStateProj hK * A).trace‖ ≤
      ‖A‖ * (2 * (Zs - 1) / Zs) := by
  intro emin Zs
  let N : ℕ := Fintype.card (↥Y → S)
  let e := Fintype.equivOfCardEq (Fintype.card_fin N)
  let i₀ : Y → S := e ⟨N - 1, by omega⟩
  have heig_i₀ : hK.eigenvalues i₀ = emin := by
    dsimp [i₀, e, emin]
    rw [hK.eigenvalues_apply_equivOfCardEq]
  have hZs_pos : 0 < Zs :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hZs_split : Zs = 1 + ∑ i ∈ Finset.univ.erase i₀,
      Real.exp (-β * (hK.eigenvalues i - emin)) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun j : Y → S => Real.exp (-β * (hK.eigenvalues j - emin))) (Finset.mem_univ i₀)
    rw [heig_i₀, sub_self, mul_zero, Real.exp_zero] at h
    exact h.symm
  have hZs_ge_one : 1 ≤ Zs := by
    rw [hZs_split]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase i₀)
      (fun j _ => (Real.exp_pos (-β * (hK.eigenvalues j - emin))).le)]
  rw [trace_gibbsDensityMatrix_mul_spectral hK β A,
    trace_groundStateProj_mul_eq hK hg hN hgap A]
  let c : (Y → S) → ℂ := fun i =>
    ((hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ)ᴴ * A *
      (hK.eigenvectorUnitary : Matrix (Y → S) (Y → S) ℂ)) i i
  let p : (Y → S) → ℝ := fun i => Real.exp (-β * (hK.eigenvalues i - emin)) / Zs
  have hp_eq : ∀ i : Y → S,
      Real.exp (-β * hK.eigenvalues i) / (∑ j : Y → S, Real.exp (-β * hK.eigenvalues j)) =
        p i := by
    intro i
    have hfac : (∑ j : Y → S, Real.exp (-β * hK.eigenvalues j)) =
        Real.exp (-β * emin) * Zs := by
      simp only [Zs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfac]
    have hnum : Real.exp (-β * hK.eigenvalues i) =
        Real.exp (-β * emin) * Real.exp (-β * (hK.eigenvalues i - emin)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hnum, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  simp_rw [hp_eq]
  have hsum_eq : (∑ i : Y → S, c i * ((p i : ℂ))) - c i₀ =
      ∑ i : Y → S, c i * (((p i - if i = i₀ then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => c i * (p i : ℂ)) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ
        (fun i => c i * (((p i - if i = i₀ then (1 : ℝ) else 0 : ℝ) : ℂ))) (Finset.mem_univ i₀)]
    have herase : (∑ x ∈ Finset.univ.erase i₀,
          c x * (((p x - if x = i₀ then (1 : ℝ) else 0 : ℝ) : ℂ))) =
        ∑ x ∈ Finset.univ.erase i₀, c x * (p x : ℂ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
      simp [hxne]
    rw [herase]
    simp only [↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hsum_eq]
  have hL1 : (∑ i : Y → S, |p i - if i = i₀ then (1 : ℝ) else 0|) = 2 * (Zs - 1) / Zs := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hp_i₀ : p i₀ = 1 / Zs := by
      simp [p, heig_i₀]
    have hp_le_one : p i₀ ≤ 1 := by
      rw [hp_i₀, div_le_one hZs_pos]
      exact hZs_ge_one
    have herase : (∑ x ∈ Finset.univ.erase i₀, |p x - if x = i₀ then (1 : ℝ) else 0|) =
        ∑ x ∈ Finset.univ.erase i₀, p x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
      simp only [hxne, ↓reduceIte, sub_zero]
      exact abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZs_pos.le)
    rw [herase, abs_of_nonpos (sub_nonpos.mpr hp_le_one), neg_sub]
    have hsum_erase : (∑ x ∈ Finset.univ.erase i₀, p x) = (Zs - 1) / Zs := by
      simp only [p, ← Finset.sum_div]
      congr 1
      linarith [hZs_split]
    rw [hsum_erase, hp_i₀]
    field_simp [hZs_pos.ne']
    ring
  calc ‖∑ i : Y → S, c i * (((p i - if i = i₀ then (1 : ℝ) else 0 : ℝ) : ℂ))‖
      ≤ ∑ i : Y → S, ‖c i * (((p i - if i = i₀ then (1 : ℝ) else 0 : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ i : Y → S, ‖c i‖ * |p i - if i = i₀ then (1 : ℝ) else 0| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : Y → S, ‖A‖ * |p i - if i = i₀ then (1 : ℝ) else 0| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right
          (norm_eigenvectorUnitary_conj_diag_le hK A i) (abs_nonneg _)
    _ = ‖A‖ * ∑ i : Y → S, |p i - if i = i₀ then (1 : ℝ) else 0| := by
        rw [← Finset.mul_sum]
    _ = ‖A‖ * (2 * (Zs - 1) / Zs) := by rw [hL1]

/-- If a Hermitian operator `K` on `Y` has a unique ground state separated by spectral gap `g > 0`
from the rest of the spectrum, then for all `β > 0` and `A ∈ \mathcal{A}_Y`,
`|\mathrm{tr}(\rho_\beta[K] A) - \mathrm{tr}(\rho_\infty[K] A)|` is at most
`2 \|A\| (n - 1) e^{-g \beta}` where `n = \dim \mathcal{H}_Y = |S|^{|Y|}`. -/
theorem norm_gibbsDensity_sub_groundStateProj_le {Λ S : Type*} [DecidableEq Λ] [Fintype S]
    [DecidableEq S] [Nonempty S] {Y : Finset Λ} {K : LocalAlg S Y} (hK : K.IsHermitian)
    {g : ℝ} (hg : 0 < g)
    (hN : 2 ≤ Fintype.card (↥Y → S))
    (hgap : g ≤ hK.eigenvalues₀ ⟨Fintype.card (↥Y → S) - 2, by omega⟩ -
      hK.eigenvalues₀ ⟨Fintype.card (↥Y → S) - 1, by omega⟩)
    {β : ℝ} (hβ : 0 < β) (A : LocalAlg S Y) :
    ‖(gibbsDensityMatrix K β * A).trace - (groundStateProj hK * A).trace‖ ≤
      ‖A‖ * (2 * ((Fintype.card (↥Y → S) : ℝ) - 1) * Real.exp (-g * β)) := by
  let N : ℕ := Fintype.card (↥Y → S)
  let e := Fintype.equivOfCardEq (Fintype.card_fin N)
  let i₀ : Y → S := e ⟨N - 1, by omega⟩
  let emin : ℝ := hK.eigenvalues₀ ⟨N - 1, by omega⟩
  let Zs : ℝ := ∑ j : Y → S, Real.exp (-β * (hK.eigenvalues j - emin))
  have heig_i₀ : hK.eigenvalues i₀ = emin := by
    dsimp [i₀, e, emin]
    rw [hK.eigenvalues_apply_equivOfCardEq]
  have heig_ne : ∀ i : Y → S, i ≠ i₀ → emin + g ≤ hK.eigenvalues i := by
    intro i hi
    let k : Fin N := e.symm i
    have hk_ne : k ≠ ⟨N - 1, by omega⟩ := by
      intro hk
      apply hi
      calc i = e (e.symm i) := (e.apply_symm_apply i).symm
        _ = e k := rfl
        _ = i₀ := by rw [hk]
    have hk_le : (k : ℕ) ≤ N - 2 := by
      have hk_lt : (k : ℕ) < N := k.isLt
      have hk_val : (k : ℕ) ≠ N - 1 := fun h => hk_ne (Fin.ext h)
      omega
    have hanti : hK.eigenvalues₀ ⟨N - 2, by omega⟩ ≤ hK.eigenvalues₀ k :=
      hK.eigenvalues₀_antitone hk_le
    have hk_eq : hK.eigenvalues i = hK.eigenvalues₀ k := rfl
    linarith
  have hZs_split : Zs = 1 + ∑ i ∈ Finset.univ.erase i₀,
      Real.exp (-β * (hK.eigenvalues i - emin)) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun j : Y → S => Real.exp (-β * (hK.eigenvalues j - emin))) (Finset.mem_univ i₀)
    rw [heig_i₀, sub_self, mul_zero, Real.exp_zero] at h
    exact h.symm
  have hZs_ge_one : 1 ≤ Zs := by
    rw [hZs_split]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase i₀)
      (fun j _ => (Real.exp_pos (-β * (hK.eigenvalues j - emin))).le)]
  have hZs_sub_le : Zs - 1 ≤ ((N : ℝ) - 1) * Real.exp (-g * β) := by
    have hsub : Zs - 1 = ∑ i ∈ Finset.univ.erase i₀,
        Real.exp (-β * (hK.eigenvalues i - emin)) := by
      linarith [hZs_split]
    rw [hsub]
    calc ∑ i ∈ Finset.univ.erase i₀, Real.exp (-β * (hK.eigenvalues i - emin))
        ≤ ∑ _i ∈ Finset.univ.erase i₀, Real.exp (-g * β) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Real.exp_le_exp]
          have hge := heig_ne i (Finset.mem_erase.mp hi).1
          nlinarith
      _ = (((Finset.univ.erase i₀).card : ℝ)) * Real.exp (-g * β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N : ℝ) - 1) * Real.exp (-g * β) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
          have h1 : 1 ≤ N := by omega
          rw [Nat.cast_sub h1, Nat.cast_one]
  have hdiv_le : 2 * (Zs - 1) / Zs ≤ 2 * ((N : ℝ) - 1) * Real.exp (-g * β) := by
    calc 2 * (Zs - 1) / Zs
        ≤ 2 * (Zs - 1) / 1 := by
          gcongr
      _ = 2 * (Zs - 1) := div_one _
      _ ≤ 2 * (((N : ℝ) - 1) * Real.exp (-g * β)) := by linarith
      _ = 2 * ((N : ℝ) - 1) * Real.exp (-g * β) := by ring
  exact (norm_gibbsDensity_sub_groundStateProj_le_shifted hK hg hN hgap β A).trans
    (mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg A))

/-- Dimension-upper-bound form of the exponential-convergence estimate
(`2 (n - 1) e^{-g \beta} \le 2 n e^{-g \beta}`). -/
theorem norm_gibbsDensity_sub_groundStateProj_le_card {Λ S : Type*} [DecidableEq Λ] [Fintype S]
    [DecidableEq S] [Nonempty S] {Y : Finset Λ} {K : LocalAlg S Y} (hK : K.IsHermitian)
    {g : ℝ} (hg : 0 < g)
    (hN : 2 ≤ Fintype.card (↥Y → S))
    (hgap : g ≤ hK.eigenvalues₀ ⟨Fintype.card (↥Y → S) - 2, by omega⟩ -
      hK.eigenvalues₀ ⟨Fintype.card (↥Y → S) - 1, by omega⟩)
    {β : ℝ} (hβ : 0 < β) (A : LocalAlg S Y) :
    ‖(gibbsDensityMatrix K β * A).trace - (groundStateProj hK * A).trace‖ ≤
      ‖A‖ * (2 * (Fintype.card (↥Y → S) : ℝ) * Real.exp (-g * β)) := by
  refine (norm_gibbsDensity_sub_groundStateProj_le hK hg hN hgap hβ A).trans ?_
  gcongr
  linarith

end SpectralConvergence

/-! ### 2. Ground-State Local Indistinguishability and Infimum Rate Helpers -/

section GroundStateLI

/-- Operator norm bound for `localEmbed h A : LocalAlg S Y` (`‖A ⊗ 1‖ ≤ ‖A‖`). -/
theorem norm_localEmbed_le {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {X Y : Finset Λ} (h : X ⊆ Y) (A : LocalAlg S X) :
    ‖localEmbed h A‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff (norm_nonneg A)]
  intro v
  let e := TauCeti.QuantumSpin.configurationEquiv (S := S) h
  let K := {i : Y // (i : Λ) ∉ X}
  have hsq_lhs : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h A) v‖ ^ 2 =
      ∑ p : (X → S) × (K → S),
        ‖((localEmbed h A) *ᵥ v.ofLp) (e.symm p)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Equiv.sum_comp e.symm fun τ => ‖((localEmbed h A) *ᵥ v.ofLp) τ‖ ^ 2).symm
  have hsq_rhs : (‖A‖ * ‖v‖) ^ 2 =
      ‖A‖ ^ 2 * ∑ p : (X → S) × (K → S), ‖v.ofLp (e.symm p)‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    congr 1
    exact (Equiv.sum_comp e.symm fun τ => ‖v.ofLp τ‖ ^ 2).symm
  suffices hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h A) v‖ ^ 2 ≤
      (‖A‖ * ‖v‖) ^ 2 by
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mp hsq
  rw [hsq_lhs, hsq_rhs, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hmul_p : ∀ (σ : X → S) (ζ : K → S),
      ((localEmbed h A) *ᵥ v.ofLp) (e.symm (σ, ζ)) =
        ∑ σ' : X → S, A σ σ' * v.ofLp (e.symm (σ', ζ)) := by
    intro σ ζ
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [Finset.sum_eq_single ζ]
    · have hsub :=
        congrFun (congrFun (TauCeti.QuantumSpin.submatrix_inclusion h A) (σ, ζ)) (σ', ζ)
      simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte,
        mul_one] at hsub
      dsimp [e]
      rw [localEmbed_def, hsub]
    · intro ζ' _ hζ'
      have hsub :=
        congrFun (congrFun (TauCeti.QuantumSpin.submatrix_inclusion h A) (σ, ζ)) (σ', ζ')
      simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hζ',
        ↓reduceIte, mul_zero] at hsub
      dsimp [e]
      rw [localEmbed_def, hsub, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  calc ∑ σ : X → S, ∑ ζ : K → S, ‖((localEmbed h A) *ᵥ v.ofLp) (e.symm (σ, ζ))‖ ^ 2
      = ∑ ζ : K → S, ∑ σ : X → S,
          ‖∑ σ' : X → S, A σ σ' * v.ofLp (e.symm (σ', ζ))‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [hmul_p]
    _ ≤ ∑ ζ : K → S, (‖A‖ ^ 2 * ∑ σ' : X → S, ‖v.ofLp (e.symm (σ', ζ))‖ ^ 2) := by
        refine Finset.sum_le_sum fun ζ _ => ?_
        let w : EuclideanSpace ℂ (X → S) := WithLp.toLp 2 fun σ' => v.ofLp (e.symm (σ', ζ))
        have hAw : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ ≤ ‖A‖ * ‖w‖ := by
          simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
            ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) w
        have hAw_sq := pow_le_pow_left₀ (norm_nonneg _) hAw 2
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hAw_sq
        exact hAw_sq
    _ = ‖A‖ ^ 2 * ∑ σ' : X → S, ∑ ζ : K → S, ‖v.ofLp (e.symm (σ', ζ))‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- A connected graph `G` induces a connected subgraph on `Finset.univ`. -/
theorem isConnectedSubgraph_univ {Λ : Type*} [Fintype Λ] (G : SimpleGraph Λ)
    (hG : G.Connected) :
    IsConnectedSubgraph G (Finset.univ : Finset Λ) := by
  let e : G ≃g G.induce ((Finset.univ : Finset Λ) : Set Λ) :=
    { toFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.connected_iff.mp hG

/-- If `Φ` satisfies uniform local indistinguishability for `β > β₀` and every connected subregion
`Λ' ⊆ Λ` containing a ball `B_{R_0}(x)` has a unique gapped ground state with uniform gap
`g_loc > 0`, then local indistinguishability extends to the `β → ∞` ground states `ρ_∞`. -/
theorem localIndistinguishability_groundState {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : SimpleGraph Λ) (hG : G.Connected)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S)
    {R₀ β₀ g_loc : ℝ} {fLI zeLI : ℝ → ℝ}
    (hLI : HasUniformLocalIndistinguishability G Φ R₀ β₀ fLI zeLI)
    (hg_loc : 0 < g_loc)
    (hgap_loc : ∀ (Λ' : Finset Λ), IsConnectedSubgraph G Λ' →
      (∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ') →
      2 ≤ Fintype.card (↥Λ' → S) ∧
      ∀ (hN : 2 ≤ Fintype.card (↥Λ' → S)),
        g_loc ≤ (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
              ⟨Fintype.card (↥Λ' → S) - 2, by omega⟩ -
            (Φ.isHermitian_localHamiltonian Λ').eigenvalues₀
              ⟨Fintype.card (↥Λ' → S) - 1, by omega⟩)
    {Λ' : Finset Λ} (hΛ' : Λ' ⊆ Finset.univ) (hΛ'conn : IsConnectedSubgraph G Λ')
    (hΛ'ball : ∃ x ∈ Λ', graphBall G R₀ x ⊆ Λ')
    {X : Finset Λ} (hXΛ' : X ⊆ Λ') (hXconn : IsConnectedSubgraph G X)
    (A : LocalAlg S X) :
    ‖(groundStateProj (Φ.isHermitian_localHamiltonian Finset.univ) *
        localEmbed (hXΛ'.trans hΛ') A).trace -
      (groundStateProj (Φ.isHermitian_localHamiltonian Λ') *
        localEmbed hXΛ' A).trace‖ ≤
      ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ')) := by
  rcases hΛ'ball with ⟨x₀, hx₀, hx₀_ball⟩
  have huniv_ball : ∃ x ∈ (Finset.univ : Finset Λ), graphBall G R₀ x ⊆ Finset.univ :=
    ⟨x₀, Finset.mem_univ x₀, Finset.subset_univ _⟩
  obtain ⟨hNuniv, hgap_univ⟩ := hgap_loc Finset.univ (isConnectedSubgraph_univ G hG) huniv_ball
  obtain ⟨hNΛ', hgap_Λ'⟩ := hgap_loc Λ' hΛ'conn ⟨x₀, hx₀, hx₀_ball⟩
  let hH_univ := Φ.isHermitian_localHamiltonian Finset.univ
  let hH_Λ' := Φ.isHermitian_localHamiltonian Λ'
  let L_univ_inf : ℂ := (groundStateProj hH_univ * localEmbed (hXΛ'.trans hΛ') A).trace
  let L_Λ'_inf : ℂ := (groundStateProj hH_Λ' * localEmbed hXΛ' A).trace
  let rhs : ℝ := ‖A‖ * fLI (X.card : ℝ) * zeLI (setDist G X (Finset.univ \ Λ'))
  let err : ℝ → ℝ := fun β =>
    ‖A‖ * (2 * (Fintype.card (↥(Finset.univ : Finset Λ) → S) : ℝ) * Real.exp (-g_loc * β)) +
      ‖A‖ * (2 * (Fintype.card (↥Λ' → S) : ℝ) * Real.exp (-g_loc * β)) + rhs
  have hev : ∀ᶠ β : ℝ in Filter.atTop, ‖L_univ_inf - L_Λ'_inf‖ ≤ err β := by
    rw [Filter.eventually_atTop]
    refine ⟨max β₀ 0 + 1, fun β hβ => ?_⟩
    have hβ_gt_β₀ : β₀ < β := lt_of_le_of_lt (le_max_left _ _) (by linarith)
    have hβ_pos : 0 < β := lt_of_le_of_lt (le_max_right _ _) (by linarith)
    let L_univ_β : ℂ :=
      (gibbsDensityMatrix (Φ.localHamiltonian Finset.univ) β *
        localEmbed (hXΛ'.trans hΛ') A).trace
    let L_Λ'_β : ℂ :=
      (gibbsDensityMatrix (Φ.localHamiltonian Λ') β * localEmbed hXΛ' A).trace
    have h1 : ‖L_univ_inf - L_univ_β‖ ≤
        ‖A‖ * (2 * (Fintype.card (↥(Finset.univ : Finset Λ) → S) : ℝ) * Real.exp (-g_loc * β)) := by
      rw [norm_sub_rev]
      calc ‖L_univ_β - L_univ_inf‖
          ≤ ‖localEmbed (hXΛ'.trans hΛ') A‖ *
              (2 * (Fintype.card (↥(Finset.univ : Finset Λ) → S) : ℝ) * Real.exp (-g_loc * β)) :=
            norm_gibbsDensity_sub_groundStateProj_le_card hH_univ hg_loc hNuniv
              (hgap_univ hNuniv) hβ_pos _
        _ ≤ ‖A‖ *
              (2 * (Fintype.card (↥(Finset.univ : Finset Λ) → S) : ℝ) * Real.exp (-g_loc * β)) :=
            mul_le_mul_of_nonneg_right (norm_localEmbed_le _ A) (by positivity)
    have h2 : ‖L_univ_β - L_Λ'_β‖ ≤ rhs :=
      hLI.2.2.2.2.2 β hβ_gt_β₀ Λ' hΛ' hΛ'conn ⟨x₀, hx₀, hx₀_ball⟩ X hXΛ' hXconn A
    have h3 : ‖L_Λ'_β - L_Λ'_inf‖ ≤
        ‖A‖ * (2 * (Fintype.card (↥Λ' → S) : ℝ) * Real.exp (-g_loc * β)) := by
      calc ‖L_Λ'_β - L_Λ'_inf‖
          ≤ ‖localEmbed hXΛ' A‖ *
              (2 * (Fintype.card (↥Λ' → S) : ℝ) * Real.exp (-g_loc * β)) :=
            norm_gibbsDensity_sub_groundStateProj_le_card hH_Λ' hg_loc hNΛ'
              (hgap_Λ' hNΛ') hβ_pos _
        _ ≤ ‖A‖ * (2 * (Fintype.card (↥Λ' → S) : ℝ) * Real.exp (-g_loc * β)) :=
            mul_le_mul_of_nonneg_right (norm_localEmbed_le _ A) (by positivity)
    have htri : ‖L_univ_inf - L_Λ'_inf‖ ≤
        ‖L_univ_inf - L_univ_β‖ + ‖L_univ_β - L_Λ'_β‖ + ‖L_Λ'_β - L_Λ'_inf‖ := by
      calc ‖L_univ_inf - L_Λ'_inf‖
          = ‖(L_univ_inf - L_univ_β) + (L_univ_β - L_Λ'_β) + (L_Λ'_β - L_Λ'_inf)‖ := by
            congr 1; ring
        _ ≤ ‖(L_univ_inf - L_univ_β) + (L_univ_β - L_Λ'_β)‖ + ‖L_Λ'_β - L_Λ'_inf‖ :=
            norm_add_le _ _
        _ ≤ ‖L_univ_inf - L_univ_β‖ + ‖L_univ_β - L_Λ'_β‖ + ‖L_Λ'_β - L_Λ'_inf‖ := by
            gcongr
            exact norm_add_le _ _
    linarith
  have htend_exp : Filter.Tendsto (fun β : ℝ => Real.exp (-g_loc * β)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun β : ℝ => (-g_loc) * β) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin
  have htend_err : Filter.Tendsto err Filter.atTop (nhds rhs) := by
    have h1 : Filter.Tendsto
        (fun β : ℝ => ‖A‖ * (2 * (Fintype.card (↥(Finset.univ : Finset Λ) → S) : ℝ) *
          Real.exp (-g_loc * β))) Filter.atTop (nhds 0) := by
      simpa using (htend_exp.const_mul _).const_mul ‖A‖
    have h2 : Filter.Tendsto
        (fun β : ℝ => ‖A‖ * (2 * (Fintype.card (↥Λ' → S) : ℝ) *
          Real.exp (-g_loc * β))) Filter.atTop (nhds 0) := by
      simpa using (htend_exp.const_mul _).const_mul ‖A‖
    simpa [err] using (h1.add h2).add_const rhs
  exact ge_of_tendsto htend_err hev

/-- An antitone function on `[0, ∞)` converging to `0` at `+∞` is nonnegative on `[0, ∞)`. -/
theorem nonneg_of_antitoneOn_tendsto_zero {f : ℝ → ℝ} (hanti : AntitoneOn f (Set.Ici 0))
    (htend : Filter.Tendsto f Filter.atTop (nhds 0)) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ f r := by
  refine le_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  exact ⟨r, fun s hs => hanti hr (hr.trans hs) hs⟩

/-- Analytical properties of `zeCONV β := sInf {zeLI r + B r * exp (-rate * β) | r > R₀}`:
nonnegativity, pointwise upper bound, antitonicity on `[0, ∞)`, and convergence to `0`. -/
theorem zeCONV_sInf_properties {R₀ rate : ℝ} (hR₀ : 0 ≤ R₀) (hrate : 0 < rate)
    {zeLI B : ℝ → ℝ} (hze_anti : AntitoneOn zeLI (Set.Ici 0))
    (hze_tend : Filter.Tendsto zeLI Filter.atTop (nhds 0))
    (hB_nonneg : ∀ r : ℝ, R₀ < r → 0 ≤ B r) :
    let zeCONV : ℝ → ℝ := fun β =>
      sInf {y : ℝ | ∃ r : ℝ, R₀ < r ∧ y = zeLI r + B r * Real.exp (-rate * β)}
    (∀ β : ℝ, 0 ≤ zeCONV β) ∧
    (∀ β r : ℝ, R₀ < r → zeCONV β ≤ zeLI r + B r * Real.exp (-rate * β)) ∧
    AntitoneOn zeCONV (Set.Ici 0) ∧
    Filter.Tendsto zeCONV Filter.atTop (nhds 0) := by
  intro zeCONV
  have hnonempty : ∀ β : ℝ,
      {y : ℝ | ∃ r : ℝ, R₀ < r ∧ y = zeLI r + B r * Real.exp (-rate * β)}.Nonempty :=
    fun β => ⟨zeLI (R₀ + 1) + B (R₀ + 1) * Real.exp (-rate * β), R₀ + 1, by linarith, rfl⟩
  have hbdd : ∀ β : ℝ,
      BddBelow {y : ℝ | ∃ r : ℝ, R₀ < r ∧ y = zeLI r + B r * Real.exp (-rate * β)} := by
    intro β
    refine ⟨0, ?_⟩
    rintro y ⟨r, hr, rfl⟩
    have h1 : 0 ≤ zeLI r :=
      nonneg_of_antitoneOn_tendsto_zero hze_anti hze_tend (by linarith)
    have h2 : 0 ≤ B r * Real.exp (-rate * β) :=
      mul_nonneg (hB_nonneg r hr) (Real.exp_pos _).le
    linarith
  have hnonneg : ∀ β : ℝ, 0 ≤ zeCONV β := by
    intro β
    refine Real.sInf_nonneg ?_
    rintro y ⟨r, hr, rfl⟩
    have h1 : 0 ≤ zeLI r :=
      nonneg_of_antitoneOn_tendsto_zero hze_anti hze_tend (by linarith)
    have h2 : 0 ≤ B r * Real.exp (-rate * β) :=
      mul_nonneg (hB_nonneg r hr) (Real.exp_pos _).le
    linarith
  have hle : ∀ β r : ℝ, R₀ < r → zeCONV β ≤ zeLI r + B r * Real.exp (-rate * β) :=
    fun β r hr => csInf_le (hbdd β) ⟨r, hr, rfl⟩
  have hanti : AntitoneOn zeCONV (Set.Ici 0) := by
    intro β₁ _ β₂ _ hβ₁₂
    refine le_csInf (hnonempty β₁) ?_
    rintro y ⟨r, hr, rfl⟩
    refine (hle β₂ r hr).trans ?_
    have hexp_le : Real.exp (-rate * β₂) ≤ Real.exp (-rate * β₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hβ₁₂ (by linarith))
    have hmul_le : B r * Real.exp (-rate * β₂) ≤ B r * Real.exp (-rate * β₁) :=
      mul_le_mul_of_nonneg_left hexp_le (hB_nonneg r hr)
    linarith
  have htend : Filter.Tendsto zeCONV Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hze_tend' := hze_tend
    rw [Metric.tendsto_atTop] at hze_tend'
    obtain ⟨R₁, hR₁⟩ := hze_tend' (ε / 2) (half_pos hε)
    let r₀ : ℝ := max (R₀ + 1) R₁
    have hr₀_gt : R₀ < r₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr₀_ge : R₁ ≤ r₀ := le_max_right _ _
    have hze_r₀_nonneg : 0 ≤ zeLI r₀ :=
      nonneg_of_antitoneOn_tendsto_zero hze_anti hze_tend (by linarith)
    have hze_r₀ : zeLI r₀ < ε / 2 := by
      have h := hR₁ r₀ hr₀_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hze_r₀_nonneg] at h
      exact h
    have hB_tend : Filter.Tendsto (fun β : ℝ => B r₀ * Real.exp (-rate * β))
        Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun β : ℝ => (-rate) * β) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (B r₀)
    rw [Metric.tendsto_atTop] at hB_tend
    obtain ⟨B₀, hB₀⟩ := hB_tend (ε / 2) (half_pos hε)
    refine ⟨B₀, fun β hβ => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg β)]
    have hB_β : B r₀ * Real.exp (-rate * β) < ε / 2 := by
      have h := hB₀ β hβ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (hB_nonneg r₀ hr₀_gt) (Real.exp_pos _).le)] at h
      exact h
    linarith [hle β r₀ hr₀_gt]
  exact ⟨hnonneg, hle, hanti, htend⟩

end GroundStateLI

end Papers.arxiv_2610_25249
