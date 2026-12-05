module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Min Roh, Chao Yang, Jonathan Engel,
   Matthew L. Dai, "Lanczos Method for QRPA Strength Functions in Atomic Nuclei",
   arXiv:2607.01114 (v1), https://arxiv.org/abs/2607.01114v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01114.ComplexSpectralStrength

/-!
# Real-to-Complex Amplitude Bridge, Full-Dimension Lanczos Recovery, and `Fin 3` Witnesses

Formalization under standard Lean axioms of the real-to-complex transition amplitude bridge,
full-dimension $K$-metric Lanczos recovery of the exact linear-response strength function and
zero discrete KL divergence, and concrete non-commuting `Fin 3` full and truncated Lanczos
witnesses from `arXiv:2607.01114v1`.

## Main declarations

- `Papers.arxiv_2607_01114.qrpaAmplitudes_ofReal_eq_reducedAmplitudes`,
  `Papers.arxiv_2607_01114.complexStrength_ofReal_eq_smearedStrength`.
- `Papers.arxiv_2607_01114.fullLanczosStrength`,
  `Papers.arxiv_2607_01114.fullLanczosStrength_def`,
  `Papers.arxiv_2607_01114.fullLanczos_eq_complexStrength`,
  `Papers.arxiv_2607_01114.fullLanczos_klDivergence_eq_zero`,
  `Papers.arxiv_2607_01114.fullLanczos_klDivergence_posGrid_eq_zero`,
  `Papers.arxiv_2607_01114.exists_fullLanczos_eq_complexStrength`.
- `Papers.arxiv_2607_01114.quasiparticlePairFinThreeEquiv`,
  `Papers.arxiv_2607_01114.end_to_end_qrpa_pipeline_witness_fin_three`,
  `Papers.arxiv_2607_01114.truncated_lanczos_witness_fin_three`.

## Source correspondence

`main.tex` (`arXiv:2607.01114v1`): Section 2.4
(`\label{eq:Ri}`--`\label{eq:strength_Lanczos}`), Section 3.2, and Section 4.2.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open PaperLib
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2607_01114

/-! ### 4. Real-to-Complex Amplitude Bridge -/

section RealToComplexBridge

/-- **Real-to-complex transition amplitude bridge**: embedding real eigenvector blocks `X, Y` and
real external fields `F20, F02` into `ℂ` identifies `qrpaPosTransitionAmplitudes` and
`qrpaNegTransitionAmplitudes` entrywise with `reducedPosAmplitudes` and `reducedNegAmplitudes`. -/
theorem qrpaAmplitudes_ofReal_eq_reducedAmplitudes {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) (F20 F02 : n → ℝ) :
    (∀ i : n, qrpaPosTransitionAmplitudes (X.map Complex.ofReal) (Y.map Complex.ofReal)
      (fun j => (F20 j : ℂ)) (fun j => (F02 j : ℂ)) i =
        (reducedPosAmplitudes X Y F20 F02 i : ℂ)) ∧
    (∀ i : n, qrpaNegTransitionAmplitudes (X.map Complex.ofReal) (Y.map Complex.ofReal)
      (fun j => (F20 j : ℂ)) (fun j => (F02 j : ℂ)) i =
        (reducedNegAmplitudes X Y F20 F02 i : ℂ)) := by
  obtain ⟨_, hpos_eq, hneg_eq⟩ := reducedAmplitudes_eq_blockTranspose_mulVec X Y F20 F02
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [qrpaPosTransitionAmplitudes_apply, hpos_eq]
    simp only [Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Pi.add_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [Finset.sum_add_distrib]
  · rw [qrpaNegTransitionAmplitudes_apply, hneg_eq]
    simp only [Matrix.map_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_add_distrib]

/-- **Real-to-complex smeared strength bridge**: for any real Casida eigendecomposition `(X, Y, Ω)`
of `(A, B)`, the complex linear-response smeared strength function of the embedded system equals
`smearedStrengthFunction (reducedPosAmplitudes X Y F20 F02) (reducedNegAmplitudes X Y F20 F02)
Ω γ ω` for every `ω` and `γ ≠ 0`. -/
theorem complexStrength_ofReal_eq_smearedStrength {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {Ω : n → ℝ}
    (hEig : Matrix.realParticleHoleMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℝ * Matrix.realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim Ω (-Ω)))
    (hU : (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.signatureMatrix n ℝ *
      Matrix.realParticleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℝ)
    (F20 F02 : n → ℝ) (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    complexStrength (A.map Complex.ofReal) (B.map Complex.ofReal)
        (fun i => (F20 i : ℂ)) (fun i => (F02 i : ℂ)) ω γ =
      smearedStrengthFunction (reducedPosAmplitudes X Y F20 F02)
        (reducedNegAmplitudes X Y F20 F02) Ω γ ω := by
  rw [smearedStrengthFunction_eq_neg_im_resolvent hEig hU F20 F02 ω hγ, complexStrength_def,
    complexResponse_def, Complex.neg_im, neg_mul_neg]; rfl

end RealToComplexBridge

/-! ### 5. End-to-End Full-Dimension Lanczos Strength and KL-Divergence Recovery -/

section EndToEndLanczosRecovery

/-- Full-dimension `K`-metric Lanczos smeared strength function constructed from a symmetric
tridiagonal matrix `T` (`hT : T.IsHermitian`), Lanczos basis `Q`, and external fields `F20, F02`. -/
def fullLanczosStrength {N : ℕ}
    (K Q T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (F20 F02 : Fin N → ℝ) (γ ω : ℝ) : ℝ :=
  let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let θ : Fin N → ℝ := hT.eigenvalues; let Z := mkLanczosRitzVectors Q U
  smearedStrengthFunction (lanczosPosAmplitudes K Z θ F20 F02)
    (lanczosNegAmplitudes K Z θ F20 F02) (mkLanczosApproxFreqs θ) γ ω

/-- Definitional expansion of `fullLanczosStrength`. -/
theorem fullLanczosStrength_def {N : ℕ}
    (K Q T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsHermitian)
    (F20 F02 : Fin N → ℝ) (γ ω : ℝ) :
    fullLanczosStrength K Q T hT F20 F02 γ ω =
      let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
      let θ : Fin N → ℝ := hT.eigenvalues; let Z := mkLanczosRitzVectors Q U
      smearedStrengthFunction (lanczosPosAmplitudes K Z θ F20 F02)
        (lanczosNegAmplitudes K Z θ F20 F02) (mkLanczosApproxFreqs θ) γ ω := rfl

/-- **End-to-end full-dimension Lanczos strength recovery**: for any positive-definite real QRPA
system on `Fin N`, a full-dimension `N`-step `K`-metric Lanczos decomposition on `MK` recovers the
exact complex linear-response smeared strength function for every `ω` and `γ ≠ 0`. -/
theorem fullLanczos_eq_complexStrength {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef)
    {Q T : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f)
    (F20 F02 : Fin N → ℝ) (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    let K := qrpaMassInvMatrix A B
    let hT : T.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiag_of_mkLanczos hH hLanczos)
    let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    let θ : Fin N → ℝ := hT.eigenvalues; let Z := mkLanczosRitzVectors Q U
    smearedStrengthFunction (lanczosPosAmplitudes K Z θ F20 F02)
        (lanczosNegAmplitudes K Z θ F20 F02) (mkLanczosApproxFreqs θ) γ ω =
      complexStrength (A.map Complex.ofReal) (B.map Complex.ofReal)
        (fun i => (F20 i : ℂ)) (fun i => (F02 i : ℂ)) ω γ := by
  intro K hT U θ Z
  obtain ⟨_, hEig, hSymp, _⟩ :=
    (isCasidaLanczosEigendecomp_iff _ _ _ _ _).mp (casidaEigendecomp_of_full_mkLanczos hH hLanczos)
  obtain ⟨hS_pos, hS_neg⟩ := lanczosAmplitudes_eq_reducedAmplitudes_of_full hH hLanczos F20 F02
  rw [hS_pos, hS_neg, ← complexStrength_ofReal_eq_smearedStrength hEig hSymp F20 F02 ω hγ]

/-- **End-to-end full-dimension KL-divergence recovery**: on any discrete frequency grid
`ω_grid : ι → ℝ` and smearing width `γ ≠ 0` whose exact strength profile has nonzero total sum,
both normalized grid strength profiles sum to `1` and the KL divergence between the
grid-normalized exact complex linear-response strength profile and the full-dimension `K`-metric
Lanczos strength profile vanishes identically. -/
theorem fullLanczos_klDivergence_eq_zero {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef)
    {Q T : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f)
    (F20 F02 : Fin N → ℝ) {ι : Type*} [Fintype ι] (ω_grid : ι → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (hsum : ∑ l : ι, complexStrength (A.map Complex.ofReal) (B.map Complex.ofReal)
      (fun i => (F20 i : ℂ)) (fun i => (F02 i : ℂ)) (ω_grid l) γ ≠ 0) :
    let hT : T.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiag_of_mkLanczos hH hLanczos)
    let S_exact : ι → ℝ := fun j => complexStrength (A.map Complex.ofReal)
      (B.map Complex.ofReal) (fun i => (F20 i : ℂ)) (fun i => (F02 i : ℂ)) (ω_grid j) γ
    let S_lanczos : ι → ℝ := fun j =>
      fullLanczosStrength (qrpaMassInvMatrix A B) Q T hT F20 F02 γ (ω_grid j)
    (∑ j : ι, normalizeGridStrength S_exact j = 1) ∧
    (∑ j : ι, normalizeGridStrength S_lanczos j = 1) ∧
    klDivergence (normalizeGridStrength S_exact) (normalizeGridStrength S_lanczos) = 0 := by
  intro hT
  exact klDivergence_normalizeGridStrength_eq_zero_of_eq hsum
    (funext fun j => fullLanczos_eq_complexStrength hH hLanczos F20 F02 (ω_grid j) hγ)

/-- Probability-simplex and KL-divergence recovery on any nonempty positive discrete frequency grid
where the exact linear-response strength profile is strictly positive. -/
theorem fullLanczos_klDivergence_posGrid_eq_zero {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef)
    {Q T : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f)
    (F20 F02 : Fin N → ℝ) {ι : Type*} [Fintype ι] [Nonempty ι]
    (ω_grid : ι → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (hS_pos : ∀ j : ι, 0 < complexStrength (A.map Complex.ofReal) (B.map Complex.ofReal)
      (fun i => (F20 i : ℂ)) (fun i => (F02 i : ℂ)) (ω_grid j) γ) :
    let hT : T.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiag_of_mkLanczos hH hLanczos)
    let S_exact : ι → ℝ := fun j => complexStrength (A.map Complex.ofReal)
      (B.map Complex.ofReal) (fun i => (F20 i : ℂ)) (fun i => (F02 i : ℂ)) (ω_grid j) γ
    let S_lanczos : ι → ℝ := fun j =>
      fullLanczosStrength (qrpaMassInvMatrix A B) Q T hT F20 F02 γ (ω_grid j)
    (∑ j : ι, normalizeGridStrength S_exact j = 1) ∧
    (∑ j : ι, normalizeGridStrength S_lanczos j = 1) ∧
    klDivergence (normalizeGridStrength S_exact) (normalizeGridStrength S_lanczos) = 0 := by
  have hsum : ∑ l : ι, complexStrength (A.map Complex.ofReal) (B.map Complex.ofReal)
      (fun i => (F20 i : ℂ)) (fun i => (F02 i : ℂ)) (ω_grid l) γ ≠ 0 :=
    (Finset.sum_pos (fun l _ => hS_pos l) Finset.univ_nonempty).ne'
  exact fullLanczos_klDivergence_eq_zero hH hLanczos F20 F02 ω_grid hγ hsum

/-- Unconditional existence of an `f_+`-initialized full-dimension `K`-metric Lanczos run on
`Fin N` recovering the exact complex linear-response strength at every frequency. -/
theorem exists_fullLanczos_eq_complexStrength {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef)
    (F20 F02 : Fin N → ℝ) :
    let M := qrpaStiffnessMatrix A B; let K := qrpaMassInvMatrix A B
    ∃ (Q T : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ),
      ∃ hLanczos : Matrix.IsMetricLanczosDecomp K (M * K) Q T f,
        (∀ (hm0 : 0 < N), fieldSum F20 F02 ≠ 0 →
          (fun i => Q i ⟨0, hm0⟩) = normalizedFieldSum K F20 F02) ∧
        (∀ (ω : ℝ) {γ : ℝ}, γ ≠ 0 →
          let hT : T.IsHermitian :=
            Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiag_of_mkLanczos hH hLanczos)
          fullLanczosStrength K Q T hT F20 F02 γ ω =
            complexStrength (A.map Complex.ofReal) (B.map Complex.ofReal)
              (fun i => (F20 i : ℂ)) (fun i => (F02 i : ℂ)) ω γ) := by
  intro M K
  obtain ⟨Q, T, f, hLanczos, _, hInit⟩ :=
    exists_mkLanczos_from_fieldSum hH (by simp : N ≤ Fintype.card (Fin N)) F20 F02
  exact ⟨Q, T, f, hLanczos, fun hm0 hf => (hInit hm0 hf).1, fun ω {γ} hγ =>
    fullLanczos_eq_complexStrength hH hLanczos F20 F02 ω hγ⟩

end EndToEndLanczosRecovery

/-! ### 6. Concrete Non-Commuting `Fin 3` QRPA Pipeline and Truncated Lanczos Witnesses -/

section ConcreteFinThreeWitnesses

/-- Explicit equivalence between ordered two-quasiparticle pairs `QuasiparticlePair (Fin 3)` and
`Fin 3`. -/
def quasiparticlePairFinThreeEquiv : QuasiparticlePair (Fin 3) ≃ Fin 3 where
  toFun p := if p.1.1 = 0 then (if p.1.2 = 1 then 0 else 1) else 2
  invFun k := match k with
    | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(1, 2), by decide⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  right_inv k := by fin_cases k <;> rfl

@[simp, grind =]
theorem quasiparticlePairFinThreeEquiv_symm_zero :
    quasiparticlePairFinThreeEquiv.symm 0 = ⟨(0, 1), by decide⟩ := rfl

@[simp, grind =]
theorem quasiparticlePairFinThreeEquiv_symm_one :
    quasiparticlePairFinThreeEquiv.symm 1 = ⟨(0, 2), by decide⟩ := rfl

@[simp, grind =]
theorem quasiparticlePairFinThreeEquiv_symm_two :
    quasiparticlePairFinThreeEquiv.symm 2 = ⟨(1, 2), by decide⟩ := rfl

private lemma fin_three_posDef_of_sum_sq {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hquad : ∀ x : Fin 3 → ℝ,
      123 * (x ⬝ᵥ M *ᵥ x) = 3 * (121 * x 0 + 40 * x 1) ^ 2 +
        41 * (4 * x 0 + 8 * x 1 + 3 * x 2) ^ 2 + 79 * (2 * x 0 + x 1) ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hM) fun x hx => ?_
  simp only [star_trivial]; by_contra! hle; have hq := hquad x
  have h1 : 0 ≤ 3 * (121 * x 0 + 40 * x 1) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have h2 : 0 ≤ 41 * (4 * x 0 + 8 * x 1 + 3 * x 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have h3 : 0 ≤ 79 * (2 * x 0 + x 1) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hs1 : 121 * x 0 + 40 * x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hs2 : 4 * x 0 + 8 * x 1 + 3 * x 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hs3 : 2 * x 0 + x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  exact hx (funext fun i => by fin_cases i <;> assumption)

private lemma fin_three_k_posDef {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm)
    (hquad : ∀ x : Fin 3 → ℝ,
      x ⬝ᵥ K *ᵥ x = (x 0 - 2 * x 1 + 4 * x 2) ^ 2 + (x 1 - 2 * x 2) ^ 2 + x 2 ^ 2) :
    K.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hK) fun x hx => ?_
  simp only [star_trivial]; by_contra! hle; have hq := hquad x
  have hs1 : x 0 - 2 * x 1 + 4 * x 2 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1 - 2 * x 2), sq_nonneg (x 2)])
  have hs2 : x 1 - 2 * x 2 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 - 2 * x 1 + 4 * x 2), sq_nonneg (x 2)])
  have hs3 : x 2 = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (x 0 - 2 * x 1 + 4 * x 2), sq_nonneg (x 1 - 2 * x 2)])
  have hx1 : x 1 = 0 := by linarith
  have hx0 : x 0 = 0 := by linarith
  exact hx (funext fun i => by fin_cases i <;> assumption)

private lemma fin_two_posDef_of_quad_witness {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2)
    (hquad : ∀ x : Fin 2 → ℝ,
      a * (x ⬝ᵥ M *ᵥ x) = (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hM) fun x hx => ?_
  simp only [star_trivial]; have hq := hquad x
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 => hx (funext fun i => by fin_cases i <;> assumption)
    simp only [hx1, mul_zero, add_zero, zero_pow two_ne_zero] at hq
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)]
  · nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_pos hdet (sq_pos_of_ne_zero hx1)]

private lemma realParticleHole_posDef_ofReal {n : Type*} [Finite n]
    {A B : Matrix n n ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef) :
    (Matrix.particleHoleMatrix (A.map Complex.ofReal) (B.map Complex.ofReal)).PosDef := by
  classical
  have := Fintype.ofFinite n
  let H_C := Matrix.particleHoleMatrix (A.map Complex.ofReal) (B.map Complex.ofReal)
  have hH_map : H_C = (Matrix.realParticleHoleMatrix A B).map Complex.ofReal := by
    ext (i | i) (j | j) <;> simp [H_C]
  have hsymm := hH.isHermitian.isSymm
  rw [Matrix.realParticleHoleMatrix_def, Matrix.isSymm_fromBlocks_iff] at hsymm
  have hH_herm : H_C.IsHermitian := by
    refine Matrix.isHermitian_particleHoleMatrix ?_ ?_
    · ext i j; simp [Matrix.conjTranspose_apply, (congr_fun (congr_fun hsymm.1 j) i).symm]
    · ext i j; simp [(congr_fun (congr_fun hsymm.2.1 j) i).symm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_herm fun v hv => ?_
  let vr : n ⊕ n → ℝ := fun p => (v p).re; let vi : n ⊕ n → ℝ := fun p => (v p).im
  have hv_decomp : v = (fun p => (vr p : ℂ)) + Complex.I • (fun p => (vi p : ℂ)) := by
    ext p; simp [vr, vi, Complex.re_add_im, mul_comm Complex.I]
  have hv_star : star v = (fun p => (vr p : ℂ)) - Complex.I • (fun p => (vi p : ℂ)) := by
    ext p; apply Complex.ext <;> simp [vr, vi, mul_comm Complex.I]
  have hmv : ∀ w : n ⊕ n → ℝ,
      H_C *ᵥ (fun p => (w p : ℂ)) = fun p => ((Matrix.realParticleHoleMatrix A B *ᵥ w) p : ℂ) := by
    intro w; ext p; rw [hH_map]; simp [Matrix.mulVec, dotProduct]
  have hdp : ∀ u w : n ⊕ n → ℝ,
      (fun p => (u p : ℂ)) ⬝ᵥ (fun p => (w p : ℂ)) = ((u ⬝ᵥ w : ℝ) : ℂ) := by
    intro u w; simp [dotProduct]
  have hre : (star v ⬝ᵥ (H_C *ᵥ v)).re =
      vr ⬝ᵥ (Matrix.realParticleHoleMatrix A B *ᵥ vr) +
        vi ⬝ᵥ (Matrix.realParticleHoleMatrix A B *ᵥ vi) := by
    rw [hv_star, hv_decomp, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [sub_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hmv vr, hmv vi, hdp vr _, hdp vr _, hdp vi _, hdp vi _]
    have hsym_quad : vr ⬝ᵥ (Matrix.realParticleHoleMatrix A B *ᵥ vi) =
        vi ⬝ᵥ (Matrix.realParticleHoleMatrix A B *ᵥ vr) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.isHermitian.isSymm.eq,
        dotProduct_comm]
    rw [hsym_quad]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hpos_re : 0 < (star v ⬝ᵥ (H_C *ᵥ v)).re := by
    rw [hre]; by_cases hvr : vr = 0
    · have hvi : vi ≠ 0 := fun hvi0 => hv (by
        ext p; exact Complex.ext (congr_fun hvr p) (congr_fun hvi0 p))
      linarith [show 0 ≤ vr ⬝ᵥ (Matrix.realParticleHoleMatrix A B *ᵥ vr) by
          simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg vr,
        show 0 < vi ⬝ᵥ (Matrix.realParticleHoleMatrix A B *ᵥ vi) by
          simpa only [star_trivial] using hH.dotProduct_mulVec_pos hvi]
    · linarith [show 0 < vr ⬝ᵥ (Matrix.realParticleHoleMatrix A B *ᵥ vr) by
          simpa only [star_trivial] using hH.dotProduct_mulVec_pos hvr,
        show 0 ≤ vi ⬝ᵥ (Matrix.realParticleHoleMatrix A B *ᵥ vi) by
          simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg vi]
  rw [Complex.pos_iff]; exact ⟨hpos_re, (hH_herm.im_star_dotProduct_mulVec_self v).symm⟩

private lemma fin3_qrpa_isSymm :
    (Matrix.of ![![(183 : ℝ), 64, 4], ![64, 33, -1], ![4, -1, 12]] :
      Matrix (Fin 3) (Fin 3) ℝ).IsSymm ∧
    (Matrix.of ![![(182 : ℝ), 66, 0], ![66, 28, 9], ![0, 9, -9]] :
      Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl)

private lemma fin3_qrpa_posDef :
    (Matrix.realParticleHoleMatrix
      (Matrix.of ![![(183 : ℝ), 64, 4], ![64, 33, -1], ![4, -1, 12]] :
        Matrix (Fin 3) (Fin 3) ℝ)
      (Matrix.of ![![(182 : ℝ), 66, 0], ![66, 28, 9], ![0, 9, -9]] :
        Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  rw [Matrix.realParticleHole_posDef_iff]; refine ⟨?_, ?_⟩
  · refine fin_three_posDef_of_sum_sq (fin3_qrpa_isSymm.1.add fin3_qrpa_isSymm.2) fun x => ?_
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.add_apply, Matrix.of_apply]
    norm_num; ring
  · refine fin_three_k_posDef (fin3_qrpa_isSymm.1.sub fin3_qrpa_isSymm.2) fun x => ?_
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.sub_apply, Matrix.of_apply]
    norm_num; ring

private lemma fin3_qrpa_lanczos3 :
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![183, 64, 4], ![64, 33, -1], ![4, -1, 12]]
    let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![182, 66, 0], ![66, 28, 9], ![0, 9, -9]]
    let Q3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 2, 0], ![0, 1, 2], ![0, 0, 1]]
    let T3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![41, 40, 0], ![40, 41, 2], ![0, 2, 3]]
    Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A3 B3)
      (qrpaStiffnessMatrix A3 B3 * qrpaMassInvMatrix A3 B3) Q3 T3 0 := by
  intro A3 B3 Q3 T3; rw [Matrix.isMetricLanczosDecomp_iff]
  refine ⟨?_, ?_, fun j => by simp, ?_⟩
  · rw [Matrix.isQOrthonormal_def]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A3, B3, Q3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.isTridiagonal_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> rcases hij with hij | hij <;> simp at hij <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A3, B3, Q3, T3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma fin3_resolvent_complexStrength_eq {w γ : ℝ} (hγ : γ ≠ 0)
    (hd : -complexFreq w γ ^ 6 + 85 * complexFreq w γ ^ 4 -
      323 * complexFreq w γ ^ 2 + 79 ≠ 0) :
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![183, 64, 4], ![64, 33, -1], ![4, -1, 12]]
    let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![182, 66, 0], ![66, 28, 9], ![0, 9, -9]]
    let F20_3 : Fin 3 → ℝ := ![1, 1, 0]; let F02_3 : Fin 3 → ℝ := ![0, -1, 0]
    let z := complexFreq w γ
    let d : ℂ := -z ^ 6 + 85 * z ^ 4 - 323 * z ^ 2 + 79
    let s : ℂ := -2 * z ^ 5 - 1130 * z ^ 4 - 232 * z ^ 3 + 10264 * z ^ 2 + 82 * z - 2726
    complexStrength (A3.map Complex.ofReal) (B3.map Complex.ofReal)
      (fun i => (F20_3 i : ℂ)) (fun i => (F02_3 i : ℂ)) w γ =
      -(s * star d).im / (2 * Real.pi * Complex.normSq d) := by
  intro A3 B3 F20_3 F02_3 z d s
  let H := Matrix.particleHoleMatrix (A3.map Complex.ofReal) (B3.map Complex.ofReal)
  let sigMat := Matrix.signatureMatrix (Fin 3) ℂ
  let F : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim (fun i => (F20_3 i : ℂ)) (fun i => (F02_3 i : ℂ))
  have hH_C : H.PosDef := realParticleHole_posDef_ofReal fin3_qrpa_posDef
  obtain ⟨X_e, Y_e, Ω_e, _, hEig_e, hSymp_e, _, _⟩ := thm_eigen hH_C
  obtain ⟨hUnit, _⟩ := linearResponseResolvent_inv_eq hEig_e hSymp_e w hγ
  let v2 : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim
    ![-2 * z ^ 5 - 626 * z ^ 4 - 152 * z ^ 3 + 2904 * z ^ 2 + 162 * z - 830,
      -2 * z ^ 5 - 250 * z ^ 4 + 320 * z ^ 3 + 3552 * z ^ 2 - 166 * z - 590,
      -24 * z ^ 4 - 400 * z ^ 3 + 1472 * z ^ 2 + 96 * z - 1112]
    ![624 * z ^ 4 - 80 * z ^ 3 - 2816 * z ^ 2 - 80 * z + 592,
      -2 * z ^ 5 + 254 * z ^ 4 + 400 * z ^ 3 - 3808 * z ^ 2 - 86 * z + 1306,
      16 * z ^ 4 - 400 * z ^ 3 - 960 * z ^ 2 + 256 * z - 480]
  have hv2_eq : (H - z • sigMat) *ᵥ v2 = -(2 * d) • F := by
    ext (i | i) <;> fin_cases i <;>
    · simp only [H, sigMat, F, v2, d, A3, B3, F20_3, F02_3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.sub_apply, Matrix.smul_apply,
        Matrix.particleHoleMatrix_apply_inl_inl, Matrix.particleHoleMatrix_apply_inl_inr,
        Matrix.particleHoleMatrix_apply_inr_inl, Matrix.particleHoleMatrix_apply_inr_inr,
        Matrix.signatureMatrix_apply_inl_inl, Matrix.signatureMatrix_apply_inl_inr,
        Matrix.signatureMatrix_apply_inr_inl, Matrix.signatureMatrix_apply_inr_inr,
        Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
      norm_num; ring
  have h2d : (2 * d) ≠ 0 := mul_ne_zero two_ne_zero hd
  let v := (2 * d)⁻¹ • v2
  have hv_eq : (H - z • sigMat) *ᵥ v = -F := by
    dsimp [v]
    rw [Matrix.mulVec_smul, hv2_eq, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ h2d, one_smul]
  have hM_det : IsUnit (H - z • sigMat).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hv_inv : v = -((H - z • sigMat)⁻¹ *ᵥ F) := by
    calc
      v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((H - z • sigMat)⁻¹ * (H - z • sigMat)) *ᵥ v := by
        rw [Matrix.nonsing_inv_mul _ hM_det]
      _ = (H - z • sigMat)⁻¹ *ᵥ ((H - z • sigMat) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (H - z • sigMat)⁻¹ *ᵥ (-F) := by rw [hv_eq]
      _ = -((H - z • sigMat)⁻¹ *ᵥ F) := Matrix.mulVec_neg _ _
  have hresp_eq : complexResponse (A3.map Complex.ofReal) (B3.map Complex.ofReal)
      (fun i => (F20_3 i : ℂ)) (fun i => (F02_3 i : ℂ)) w γ =
      star F ⬝ᵥ v := by
    rw [complexResponse_def, show -(star F ⬝ᵥ ((H - z • sigMat)⁻¹ *ᵥ F)) =
      star F ⬝ᵥ -((H - z • sigMat)⁻¹ *ᵥ F) from (dotProduct_neg _ _).symm, hv_inv]
  have hFs : star F ⬝ᵥ v2 = s := by
    simp only [F, v2, s, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Pi.star_apply,
      Sum.elim_inl, Sum.elim_inr, Complex.star_def, Complex.conj_ofReal, F20_3, F02_3,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  have hresp : complexResponse (A3.map Complex.ofReal) (B3.map Complex.ofReal)
      (fun i => (F20_3 i : ℂ)) (fun i => (F02_3 i : ℂ)) w γ = s / (2 * d) := by
    rw [hresp_eq]; dsimp [v]; rw [dotProduct_smul, smul_eq_mul, hFs, mul_comm, ← div_eq_mul_inv]
  rw [complexStrength_def, hresp]
  have hc2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hdiv : (s / (2 * d)).im = (s * star d).im / (2 * Complex.normSq d) := by
    have hn : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
      have hp : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd
      rw [Complex.normSq_apply] at hp; nlinarith
    rw [hc2, mul_comm ((2 : ℝ) : ℂ) d, ← div_div, Complex.div_ofReal_im, Complex.div_im]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    field_simp [hn]
    ring
  rw [hdiv]; ring

private lemma fin3_complexStrength_pos_of_poly {w γ : ℝ} (hγ : 0 < γ)
    (hd_pos : 0 < Complex.normSq (-complexFreq w γ ^ 6 + 85 * complexFreq w γ ^ 4 -
      323 * complexFreq w γ ^ 2 + 79))
    (hnum_pos : 0 < -((-2 * complexFreq w γ ^ 5 - 1130 * complexFreq w γ ^ 4 -
      232 * complexFreq w γ ^ 3 + 10264 * complexFreq w γ ^ 2 + 82 * complexFreq w γ - 2726) *
      star (-complexFreq w γ ^ 6 + 85 * complexFreq w γ ^ 4 -
        323 * complexFreq w γ ^ 2 + 79)).im) :
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![183, 64, 4], ![64, 33, -1], ![4, -1, 12]]
    let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![182, 66, 0], ![66, 28, 9], ![0, 9, -9]]
    0 < complexStrength (A3.map Complex.ofReal) (B3.map Complex.ofReal)
      (fun i => ((![1, 1, 0] : Fin 3 → ℝ) i : ℂ))
      (fun i => ((![0, -1, 0] : Fin 3 → ℝ) i : ℂ)) w γ := by
  intro A3 B3
  have hd_ne : -complexFreq w γ ^ 6 + 85 * complexFreq w γ ^ 4 -
      323 * complexFreq w γ ^ 2 + 79 ≠ 0 := by
    intro h; rw [h, map_zero] at hd_pos; exact lt_irrefl 0 hd_pos
  have hformula := fin3_resolvent_complexStrength_eq hγ.ne' hd_ne
  dsimp only at hformula
  rw [hformula]
  exact div_pos hnum_pos (mul_pos (mul_pos two_pos Real.pi_pos) hd_pos)

private lemma complexFreq_pow_re_im (w γ : ℝ) :
    let z := complexFreq w γ
    z.re = w ∧ z.im = γ ∧
    (z ^ 2).re = w ^ 2 - γ ^ 2 ∧ (z ^ 2).im = 2 * w * γ ∧
    (z ^ 3).re = w ^ 3 - 3 * w * γ ^ 2 ∧ (z ^ 3).im = 3 * w ^ 2 * γ - γ ^ 3 ∧
    (z ^ 4).re = w ^ 4 - 6 * w ^ 2 * γ ^ 2 + γ ^ 4 ∧
      (z ^ 4).im = 4 * w ^ 3 * γ - 4 * w * γ ^ 3 ∧
    (z ^ 5).re = w ^ 5 - 10 * w ^ 3 * γ ^ 2 + 5 * w * γ ^ 4 ∧
      (z ^ 5).im = 5 * w ^ 4 * γ - 10 * w ^ 2 * γ ^ 3 + γ ^ 5 ∧
    (z ^ 6).re = w ^ 6 - 15 * w ^ 4 * γ ^ 2 + 15 * w ^ 2 * γ ^ 4 - γ ^ 6 ∧
      (z ^ 6).im = 6 * w ^ 5 * γ - 20 * w ^ 3 * γ ^ 3 + 6 * w * γ ^ 5 := by
  intro z
  have hz1r : z.re = w := complexFreq_re w γ
  have hz1i : z.im = γ := complexFreq_im w γ
  have h2r : (z ^ 2).re = w ^ 2 - γ ^ 2 := by
    rw [sq, Complex.mul_re, hz1r, hz1i]; ring
  have h2i : (z ^ 2).im = 2 * w * γ := by
    rw [sq, Complex.mul_im, hz1r, hz1i]; ring
  have h3r : (z ^ 3).re = w ^ 3 - 3 * w * γ ^ 2 := by
    rw [pow_succ, Complex.mul_re, h2r, h2i, hz1r, hz1i]; ring
  have h3i : (z ^ 3).im = 3 * w ^ 2 * γ - γ ^ 3 := by
    rw [pow_succ, Complex.mul_im, h2r, h2i, hz1r, hz1i]; ring
  have h4r : (z ^ 4).re = w ^ 4 - 6 * w ^ 2 * γ ^ 2 + γ ^ 4 := by
    rw [pow_succ, Complex.mul_re, h3r, h3i, hz1r, hz1i]; ring
  have h4i : (z ^ 4).im = 4 * w ^ 3 * γ - 4 * w * γ ^ 3 := by
    rw [pow_succ, Complex.mul_im, h3r, h3i, hz1r, hz1i]; ring
  have h5r : (z ^ 5).re = w ^ 5 - 10 * w ^ 3 * γ ^ 2 + 5 * w * γ ^ 4 := by
    rw [pow_succ, Complex.mul_re, h4r, h4i, hz1r, hz1i]; ring
  have h5i : (z ^ 5).im = 5 * w ^ 4 * γ - 10 * w ^ 2 * γ ^ 3 + γ ^ 5 := by
    rw [pow_succ, Complex.mul_im, h4r, h4i, hz1r, hz1i]; ring
  have h6r : (z ^ 6).re = w ^ 6 - 15 * w ^ 4 * γ ^ 2 + 15 * w ^ 2 * γ ^ 4 - γ ^ 6 := by
    rw [pow_succ, Complex.mul_re, h5r, h5i, hz1r, hz1i]; ring
  have h6i : (z ^ 6).im = 6 * w ^ 5 * γ - 20 * w ^ 3 * γ ^ 3 + 6 * w * γ ^ 5 := by
    rw [pow_succ, Complex.mul_im, h5r, h5i, hz1r, hz1i]; ring
  exact ⟨hz1r, hz1i, h2r, h2i, h3r, h3i, h4r, h4i, h5r, h5i, h6r, h6i⟩

private lemma fin3_d_re_im (w γ : ℝ) :
    let z := complexFreq w γ
    let d := -z ^ 6 + 85 * z ^ 4 - 323 * z ^ 2 + 79
    d.re = -(w ^ 6 - 15 * w ^ 4 * γ ^ 2 + 15 * w ^ 2 * γ ^ 4 - γ ^ 6) +
      85 * (w ^ 4 - 6 * w ^ 2 * γ ^ 2 + γ ^ 4) - 323 * (w ^ 2 - γ ^ 2) + 79 ∧
    d.im = -(6 * w ^ 5 * γ - 20 * w ^ 3 * γ ^ 3 + 6 * w * γ ^ 5) +
      85 * (4 * w ^ 3 * γ - 4 * w * γ ^ 3) - 323 * (2 * w * γ) := by
  intro z d
  obtain ⟨_, _, h2r, h2i, _, _, h4r, h4i, _, _, h6r, h6i⟩ := complexFreq_pow_re_im w γ
  have h85r : (85 : ℂ).re = 85 := by norm_num
  have h85i : (85 : ℂ).im = 0 := by norm_num
  have h323r : (323 : ℂ).re = 323 := by norm_num
  have h323i : (323 : ℂ).im = 0 := by norm_num
  have h79r : (79 : ℂ).re = 79 := by norm_num
  have h79i : (79 : ℂ).im = 0 := by norm_num
  constructor
  · dsimp only [d]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      h85r, h85i, h323r, h323i, h79r]
    rw [show (z ^ 6).re = _ from h6r, show (z ^ 4).re = _ from h4r, show (z ^ 2).re = _ from h2r]
    ring
  · dsimp only [d]
    simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      h85r, h85i, h323r, h323i, h79i]
    rw [show (z ^ 6).im = _ from h6i, show (z ^ 4).im = _ from h4i, show (z ^ 2).im = _ from h2i]
    ring

private lemma fin3_d_normSq_eq (w γ : ℝ) :
    let z := complexFreq w γ
    let dr := -(w ^ 6 - 15 * w ^ 4 * γ ^ 2 + 15 * w ^ 2 * γ ^ 4 - γ ^ 6) +
      85 * (w ^ 4 - 6 * w ^ 2 * γ ^ 2 + γ ^ 4) - 323 * (w ^ 2 - γ ^ 2) + 79
    let di := -(6 * w ^ 5 * γ - 20 * w ^ 3 * γ ^ 3 + 6 * w * γ ^ 5) +
      85 * (4 * w ^ 3 * γ - 4 * w * γ ^ 3) - 323 * (2 * w * γ)
    Complex.normSq (-z ^ 6 + 85 * z ^ 4 - 323 * z ^ 2 + 79) = dr ^ 2 + di ^ 2 := by
  intro z dr di
  obtain ⟨hdr, hdi⟩ := fin3_d_re_im w γ
  rw [Complex.normSq_apply, hdr, hdi]; ring

private lemma fin3_num_eq (w γ : ℝ) :
    let z := complexFreq w γ
    let sr := -2 * (w ^ 5 - 10 * w ^ 3 * γ ^ 2 + 5 * w * γ ^ 4) -
      1130 * (w ^ 4 - 6 * w ^ 2 * γ ^ 2 + γ ^ 4) -
      232 * (w ^ 3 - 3 * w * γ ^ 2) + 10264 * (w ^ 2 - γ ^ 2) + 82 * w - 2726
    let si := -2 * (5 * w ^ 4 * γ - 10 * w ^ 2 * γ ^ 3 + γ ^ 5) -
      1130 * (4 * w ^ 3 * γ - 4 * w * γ ^ 3) -
      232 * (3 * w ^ 2 * γ - γ ^ 3) + 10264 * (2 * w * γ) + 82 * γ
    let dr := -(w ^ 6 - 15 * w ^ 4 * γ ^ 2 + 15 * w ^ 2 * γ ^ 4 - γ ^ 6) +
      85 * (w ^ 4 - 6 * w ^ 2 * γ ^ 2 + γ ^ 4) - 323 * (w ^ 2 - γ ^ 2) + 79
    let di := -(6 * w ^ 5 * γ - 20 * w ^ 3 * γ ^ 3 + 6 * w * γ ^ 5) +
      85 * (4 * w ^ 3 * γ - 4 * w * γ ^ 3) - 323 * (2 * w * γ)
    Complex.im (-((-2 * z ^ 5 - 1130 * z ^ 4 - 232 * z ^ 3 + 10264 * z ^ 2 + 82 * z - 2726) *
      star (-z ^ 6 + 85 * z ^ 4 - 323 * z ^ 2 + 79))) = sr * di - si * dr := by
  intro z sr si dr di
  obtain ⟨h1r, h1i, h2r, h2i, h3r, h3i, h4r, h4i, h5r, h5i, _, _⟩ := complexFreq_pow_re_im w γ
  obtain ⟨hdr, hdi⟩ := fin3_d_re_im w γ
  have h2r' : (-2 : ℂ).re = -2 := by norm_num
  have h2i' : (-2 : ℂ).im = 0 := by norm_num
  have h1r' : (1130 : ℂ).re = 1130 := by norm_num
  have h1i' : (1130 : ℂ).im = 0 := by norm_num
  have h3r' : (232 : ℂ).re = 232 := by norm_num
  have h3i' : (232 : ℂ).im = 0 := by norm_num
  have h4r' : (10264 : ℂ).re = 10264 := by norm_num
  have h4i' : (10264 : ℂ).im = 0 := by norm_num
  have h5r' : (82 : ℂ).re = 82 := by norm_num
  have h5i' : (82 : ℂ).im = 0 := by norm_num
  have h6r' : (2726 : ℂ).re = 2726 := by norm_num
  have h6i' : (2726 : ℂ).im = 0 := by norm_num
  have hsr : (-2 * z ^ 5 - 1130 * z ^ 4 - 232 * z ^ 3 + 10264 * z ^ 2 + 82 * z - 2726).re =
      sr := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      h2r', h2i', h1r', h1i', h3r', h3i', h4r', h4i', h5r', h5i', h6r']
    rw [show (z ^ 5).re = _ from h5r, show (z ^ 5).im = _ from h5i,
      show (z ^ 4).re = _ from h4r, show (z ^ 4).im = _ from h4i,
      show (z ^ 3).re = _ from h3r, show (z ^ 3).im = _ from h3i,
      show (z ^ 2).re = _ from h2r, show (z ^ 2).im = _ from h2i,
      show z.re = _ from h1r, show z.im = _ from h1i]
    ring
  have hsi : (-2 * z ^ 5 - 1130 * z ^ 4 - 232 * z ^ 3 + 10264 * z ^ 2 + 82 * z - 2726).im =
      si := by
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im,
      h2r', h2i', h1r', h1i', h3r', h3i', h4r', h4i', h5r', h5i', h6i']
    rw [show (z ^ 5).re = _ from h5r, show (z ^ 5).im = _ from h5i,
      show (z ^ 4).re = _ from h4r, show (z ^ 4).im = _ from h4i,
      show (z ^ 3).re = _ from h3r, show (z ^ 3).im = _ from h3i,
      show (z ^ 2).re = _ from h2r, show (z ^ 2).im = _ from h2i,
      show z.re = _ from h1r, show z.im = _ from h1i]
    ring
  rw [Complex.neg_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hsr, hsi, hdr, hdi]
  ring

private lemma fin3_complexStrength_pos_at_grid {w γ : ℝ} (hγ : 0 < γ)
    (c0 c2 c4 c6 c8 c10 c12 : ℝ)
    (hc0 : 0 < c0) (hc2 : 0 ≤ c2) (hc4 : 0 ≤ c4) (hc6 : 0 ≤ c6) (hc8 : 0 ≤ c8) (hc10 : 0 ≤ c10)
    (hc12 : 0 ≤ c12)
    (hden :
      let dr := -(w ^ 6 - 15 * w ^ 4 * γ ^ 2 + 15 * w ^ 2 * γ ^ 4 - γ ^ 6) +
        85 * (w ^ 4 - 6 * w ^ 2 * γ ^ 2 + γ ^ 4) - 323 * (w ^ 2 - γ ^ 2) + 79
      let di := -(6 * w ^ 5 * γ - 20 * w ^ 3 * γ ^ 3 + 6 * w * γ ^ 5) +
        85 * (4 * w ^ 3 * γ - 4 * w * γ ^ 3) - 323 * (2 * w * γ)
      dr ^ 2 + di ^ 2 =
      c12 * γ ^ 12 + c10 * γ ^ 10 + c8 * γ ^ 8 + c6 * γ ^ 6 + c4 * γ ^ 4 + c2 * γ ^ 2 + c0)
    (n1 n3 n5 n7 n9 n11 : ℝ)
    (hn1 : 0 < n1) (hn3 : 0 ≤ n3) (hn5 : 0 ≤ n5) (hn7 : 0 ≤ n7) (hn9 : 0 ≤ n9) (hn11 : 0 ≤ n11)
    (hnum :
      let sr := -2 * (w ^ 5 - 10 * w ^ 3 * γ ^ 2 + 5 * w * γ ^ 4) -
        1130 * (w ^ 4 - 6 * w ^ 2 * γ ^ 2 + γ ^ 4) -
        232 * (w ^ 3 - 3 * w * γ ^ 2) + 10264 * (w ^ 2 - γ ^ 2) + 82 * w - 2726
      let si := -2 * (5 * w ^ 4 * γ - 10 * w ^ 2 * γ ^ 3 + γ ^ 5) -
        1130 * (4 * w ^ 3 * γ - 4 * w * γ ^ 3) -
        232 * (3 * w ^ 2 * γ - γ ^ 3) + 10264 * (2 * w * γ) + 82 * γ
      let dr := -(w ^ 6 - 15 * w ^ 4 * γ ^ 2 + 15 * w ^ 2 * γ ^ 4 - γ ^ 6) +
        85 * (w ^ 4 - 6 * w ^ 2 * γ ^ 2 + γ ^ 4) - 323 * (w ^ 2 - γ ^ 2) + 79
      let di := -(6 * w ^ 5 * γ - 20 * w ^ 3 * γ ^ 3 + 6 * w * γ ^ 5) +
        85 * (4 * w ^ 3 * γ - 4 * w * γ ^ 3) - 323 * (2 * w * γ)
      sr * di - si * dr =
      n11 * γ ^ 11 + n9 * γ ^ 9 + n7 * γ ^ 7 + n5 * γ ^ 5 + n3 * γ ^ 3 + n1 * γ) :
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![183, 64, 4], ![64, 33, -1], ![4, -1, 12]]
    let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![182, 66, 0], ![66, 28, 9], ![0, 9, -9]]
    0 < complexStrength (A3.map Complex.ofReal) (B3.map Complex.ofReal)
      (fun i => ((![1, 1, 0] : Fin 3 → ℝ) i : ℂ))
      (fun i => ((![0, -1, 0] : Fin 3 → ℝ) i : ℂ)) w γ := by
  refine fin3_complexStrength_pos_of_poly hγ ?_ ?_
  · rw [fin3_d_normSq_eq, hden]; positivity
  · rw [← Complex.neg_im, fin3_num_eq, hnum]; positivity

private lemma fin3_complexStrength_grid_pos {γ : ℝ} (hγ : 0 < γ) (j : Fin 4) :
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![183, 64, 4], ![64, 33, -1], ![4, -1, 12]]
    let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![182, 66, 0], ![66, 28, 9], ![0, 9, -9]]
    let ω_grid : Fin 4 → ℝ := ![1, 2, 5, 10]
    0 < complexStrength (A3.map Complex.ofReal) (B3.map Complex.ofReal)
      (fun i => ((![1, 1, 0] : Fin 3 → ℝ) i : ℂ))
      (fun i => ((![0, -1, 0] : Fin 3 → ℝ) i : ℂ)) (ω_grid j) γ := by
  intro A3 B3 ω_grid
  fin_cases j <;> dsimp [ω_grid]
  · exact fin3_complexStrength_pos_at_grid hγ
      25600 152384 206864 81744 8396 176 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ring)
      509568 2271264 947488 31640 2208 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · exact fin3_complexStrength_pos_at_grid hγ
      6889 1282514 900239 167052 10151 194 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ring)
      22689762 15363410 2546732 138316 4498 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · exact fin3_complexStrength_pos_at_grid hγ
      870486016 240977984 25034384 1237968 29996 320 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ring)
      4339147392 829019936 52924832 1345624 11488 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · exact fin3_complexStrength_pos_at_grid hγ
      33204492841 34803458834 1534271759 26086668 208871 770 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ring)
      2035999716162 91177781586 1445500012 9699404 23538 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)

/-- **End-to-end non-commuting QRPA pipeline witness on `QuasiparticlePair (Fin 3)` and `Fin 3`**:
exhibits a dense, non-diagonal, non-commuting positive-definite QRPA system (`B ≠ 0`,
`M * K ≠ K * M`, asymmetric external fields `F20 ≠ F02`) on `QuasiparticlePair (Fin 3)` (of
cardinality `3`) and `Fin 3`, verifying solvability of the FAM equations, iterative FAM
fixed-point scheme, linear-response equation, and preconditioned GMRES system at every complex
frequency `ω_γ = ω + i γ` (`γ ≠ 0`), `thm_eigen`, real Casida reduction, an explicit
full-dimension `K`-metric Lanczos decomposition initialized at `normalizedFieldSum`, exact
strength recovery, strict positivity on the discrete frequency grid for all `γ > 0`, unit-sum
probability normalization, and vanishing `klDivergence = 0`. -/
theorem end_to_end_qrpa_pipeline_witness_fin_three :
    let e := quasiparticlePairFinThreeEquiv
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![183, 64, 4], ![64, 33, -1], ![4, -1, 12]]
    let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![182, 66, 0], ![66, 28, 9], ![0, 9, -9]]
    let Q3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 2, 0], ![0, 1, 2], ![0, 0, 1]]
    let T3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![41, 40, 0], ![40, 41, 2], ![0, 2, 3]]
    let F20_3 : Fin 3 → ℝ := ![1, 1, 0]; let F02_3 : Fin 3 → ℝ := ![0, -1, 0]
    let A : Matrix (QuasiparticlePair (Fin 3)) (QuasiparticlePair (Fin 3)) ℝ :=
      Matrix.of fun p q => A3 (e p) (e q)
    let B : Matrix (QuasiparticlePair (Fin 3)) (QuasiparticlePair (Fin 3)) ℝ :=
      Matrix.of fun p q => B3 (e p) (e q)
    let F20 : QuasiparticlePair (Fin 3) → ℝ := fun p => F20_3 (e p)
    let F02 : QuasiparticlePair (Fin 3) → ℝ := fun p => F02_3 (e p)
    let E : Fin 3 → ℝ := ![1, 2, 3]
    let A_C := A.map Complex.ofReal; let B_C := B.map Complex.ofReal
    let F20_C : QuasiparticlePair (Fin 3) → ℂ := fun p => (F20 p : ℂ)
    let F02_C : QuasiparticlePair (Fin 3) → ℂ := fun p => (F02 p : ℂ)
    let M3 := qrpaStiffnessMatrix A3 B3; let K3 := qrpaMassInvMatrix A3 B3
    let ω_grid : Fin 4 → ℝ := ![1, 2, 5, 10]
    Fintype.card (QuasiparticlePair (Fin 3)) = 3 ∧ B ≠ 0 ∧ M3 * K3 ≠ K3 * M3 ∧ F20 ≠ F02 ∧
    (Matrix.realParticleHoleMatrix A B).PosDef ∧ (Matrix.particleHoleMatrix A_C B_C).PosDef ∧
    (∃ (X_eig Y_eig : Matrix (QuasiparticlePair (Fin 3)) (QuasiparticlePair (Fin 3)) ℂ)
        (Ω_C : QuasiparticlePair (Fin 3) → ℝ), (∀ p, 0 < Ω_C p) ∧
      Matrix.particleHoleMatrix A_C B_C * Matrix.particleHoleEigenvectorMatrix X_eig Y_eig =
        Matrix.signatureMatrix (QuasiparticlePair (Fin 3)) ℂ *
          Matrix.particleHoleEigenvectorMatrix X_eig Y_eig *
          Matrix.diagonal (Sum.elim (fun p => (Ω_C p : ℂ)) (fun p => -(Ω_C p : ℂ))) ∧
      (Matrix.particleHoleEigenvectorMatrix X_eig Y_eig)ᴴ *
        Matrix.signatureMatrix (QuasiparticlePair (Fin 3)) ℂ *
        Matrix.particleHoleEigenvectorMatrix X_eig Y_eig =
          Matrix.signatureMatrix (QuasiparticlePair (Fin 3)) ℂ) ∧
    (∀ (ω : ℝ) {γ : ℝ}, γ ≠ 0 →
      ∃ X_sol Y_sol : QuasiparticlePair (Fin 3) → ℂ,
        (∀ p : QuasiparticlePair (Fin 3),
          (((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - complexFreq ω γ) * X_sol p +
            inducedH20 E A_C B_C X_sol Y_sol p = -F20_C p) ∧
          (((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + complexFreq ω γ) * Y_sol p +
            inducedH02 E A_C B_C X_sol Y_sol p = -F02_C p)) ∧
        famUpdateX E A_C B_C (complexFreq ω γ) F20_C X_sol Y_sol = X_sol ∧
        famUpdateY E A_C B_C (complexFreq ω γ) F02_C X_sol Y_sol = Y_sol ∧
        linearResponseMatvec A_C B_C (complexFreq ω γ) (Sum.elim X_sol Y_sol) =
          -(Sum.elim F20_C F02_C) ∧
        gmresPreconditionedMatvec E A_C B_C (complexFreq ω γ) (Sum.elim X_sol Y_sol) =
          -(gmresPreconditioner E (complexFreq ω γ) *ᵥ Sum.elim F20_C F02_C) ∧
        strengthFunction F20_C F02_C X_sol Y_sol = complexStrength A_C B_C F20_C F02_C ω γ) ∧
    (∃ (X_R Y_R : Matrix (QuasiparticlePair (Fin 3)) (QuasiparticlePair (Fin 3)) ℝ)
        (Ω_R : QuasiparticlePair (Fin 3) → ℝ), (∀ p, 0 < Ω_R p) ∧
      ∀ (ω : ℝ) {γ : ℝ}, γ ≠ 0 →
        complexStrength A_C B_C F20_C F02_C ω γ =
          smearedStrengthFunction (reducedPosAmplitudes X_R Y_R F20 F02)
            (reducedNegAmplitudes X_R Y_R F20 F02) Ω_R γ ω) ∧
    Matrix.IsMetricLanczosDecomp K3 (M3 * K3) Q3 T3 0 ∧
    (fun i => Q3 i 0) = normalizedFieldSum K3 F20_3 F02_3 ∧ T3.PosDef ∧
    (∀ (ω : ℝ) {γ : ℝ}, γ ≠ 0 →
      let hT3 : T3.IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      fullLanczosStrength K3 Q3 T3 hT3 F20_3 F02_3 γ ω =
        complexStrength (A3.map Complex.ofReal) (B3.map Complex.ofReal)
          (fun i => (F20_3 i : ℂ)) (fun i => (F02_3 i : ℂ)) ω γ) ∧
    (∀ {γ : ℝ}, 0 < γ →
      let hT3 : T3.IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      let S_exact : Fin 4 → ℝ := fun j => complexStrength (A3.map Complex.ofReal)
        (B3.map Complex.ofReal) (fun i => (F20_3 i : ℂ)) (fun i => (F02_3 i : ℂ)) (ω_grid j) γ
      let S_lanczos : Fin 4 → ℝ := fun j =>
        fullLanczosStrength K3 Q3 T3 hT3 F20_3 F02_3 γ (ω_grid j)
      (∀ j : Fin 4, 0 < S_exact j) ∧
      (∑ j : Fin 4, normalizeGridStrength S_exact j = 1) ∧
      (∑ j : Fin 4, normalizeGridStrength S_lanczos j = 1) ∧
      klDivergence (normalizeGridStrength S_exact) (normalizeGridStrength S_lanczos) = 0) := by
  intro e A3 B3 Q3 T3 F20_3 F02_3 A B F20 F02 E A_C B_C F20_C F02_C M3 K3 ω_grid
  have hcard : Fintype.card (QuasiparticlePair (Fin 3)) = 3 := by
    rw [card_quasiparticlePair, Fintype.card_fin]; decide
  have hB_ne : B ≠ 0 := by
    intro h; have h00 := congr_fun (congr_fun h ⟨(0, 1), by decide⟩) ⟨(0, 1), by decide⟩
    change B3 0 0 = 0 at h00; norm_num [B3] at h00
  have hMK_ne : M3 * K3 ≠ K3 * M3 := by
    intro h; have h20 := congr_fun (congr_fun h 2) 0
    simp [M3, K3, A3, B3, Matrix.mul_apply, Fin.sum_univ_three] at h20; norm_num at h20
  have hF_ne : F20 ≠ F02 := by
    intro h; have h0 := congr_fun h ⟨(0, 1), by decide⟩
    change F20_3 0 = F02_3 0 at h0; norm_num [F20_3, F02_3] at h0
  have hH_R : (Matrix.realParticleHoleMatrix A B).PosDef := by
    have hA_symm : A.IsSymm := funext fun p => funext fun q => by
      change A3 (e q) (e p) = A3 (e p) (e q); exact fin3_qrpa_isSymm.1.apply (e p) (e q)
    have hB_symm : B.IsSymm := funext fun p => funext fun q => by
      change B3 (e q) (e p) = B3 (e p) (e q); exact fin3_qrpa_isSymm.2.apply (e p) (e q)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_realParticleHoleMatrix hA_symm hB_symm))
      fun v hv => ?_
    simp only [star_trivial]
    let w : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (fun i => v (Sum.inl (e.symm i)))
      (fun i => v (Sum.inr (e.symm i)))
    have hw_ne : w ≠ 0 := by
      intro hw0; apply hv; ext (p | p)
      · simpa [w] using congr_fun hw0 (Sum.inl (e p))
      · simpa [w] using congr_fun hw0 (Sum.inr (e p))
    have hpos := fin3_qrpa_posDef.dotProduct_mulVec_pos hw_ne; simp only [star_trivial] at hpos
    have hsum_pair : ∀ g : QuasiparticlePair (Fin 3) → ℝ,
        (∑ p : QuasiparticlePair (Fin 3), g p) = ∑ i : Fin 3, g (e.symm i) :=
      fun g => (e.symm.sum_comp g).symm
    have hquad_eq : v ⬝ᵥ (Matrix.realParticleHoleMatrix A B *ᵥ v) =
        w ⬝ᵥ (Matrix.realParticleHoleMatrix A3 B3 *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.realParticleHoleMatrix_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, A, B, Matrix.of_apply, w, Sum.elim_inl, Sum.elim_inr]
      simp_rw [hsum_pair]; simp only [Equiv.apply_symm_apply]
    rwa [hquad_eq]
  have hH_C : (Matrix.particleHoleMatrix A_C B_C).PosDef := realParticleHole_posDef_ofReal hH_R
  have hAB_C := Matrix.isHermitian_particleHoleMatrix_iff.mp hH_C.isHermitian
  obtain ⟨X_eig, Y_eig, Ω_C, hΩ_C, hEig_C, hSymp_C, _, _⟩ := thm_eigen hH_C
  have hSol_exists : ∀ (ω : ℝ) {γ : ℝ}, γ ≠ 0 →
      ∃ X_sol Y_sol : QuasiparticlePair (Fin 3) → ℂ,
        (∀ p : QuasiparticlePair (Fin 3),
          (((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - complexFreq ω γ) * X_sol p +
            inducedH20 E A_C B_C X_sol Y_sol p = -F20_C p) ∧
          (((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + complexFreq ω γ) * Y_sol p +
            inducedH02 E A_C B_C X_sol Y_sol p = -F02_C p)) ∧
        famUpdateX E A_C B_C (complexFreq ω γ) F20_C X_sol Y_sol = X_sol ∧
        famUpdateY E A_C B_C (complexFreq ω γ) F02_C X_sol Y_sol = Y_sol ∧
        linearResponseMatvec A_C B_C (complexFreq ω γ) (Sum.elim X_sol Y_sol) =
          -(Sum.elim F20_C F02_C) ∧
        gmresPreconditionedMatvec E A_C B_C (complexFreq ω γ) (Sum.elim X_sol Y_sol) =
          -(gmresPreconditioner E (complexFreq ω γ) *ᵥ Sum.elim F20_C F02_C) ∧
        strengthFunction F20_C F02_C X_sol Y_sol = complexStrength A_C B_C F20_C F02_C ω γ := by
    intro ω γ hγ; obtain ⟨hUnit, _⟩ := linearResponseResolvent_inv_eq hEig_C hSymp_C ω hγ
    let M := Matrix.particleHoleMatrix A_C B_C -
      complexFreq ω γ • Matrix.signatureMatrix (QuasiparticlePair (Fin 3)) ℂ
    have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hUnit
    let v := -(M⁻¹ *ᵥ Sum.elim F20_C F02_C)
    let X_sol : QuasiparticlePair (Fin 3) → ℂ := fun p => v (Sum.inl p)
    let Y_sol : QuasiparticlePair (Fin 3) → ℂ := fun p => v (Sum.inr p)
    have hv_eq : Sum.elim X_sol Y_sol = v := by ext (p | p) <;> rfl
    have hlre : linearResponseMatvec A_C B_C (complexFreq ω γ) (Sum.elim X_sol Y_sol) =
        -(Sum.elim F20_C F02_C) := by
      rw [linearResponseMatvec_def, hv_eq]
      change M *ᵥ -(M⁻¹ *ᵥ Sum.elim F20_C F02_C) = -(Sum.elim F20_C F02_C)
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det,
        Matrix.one_mulVec]
    have hfp := (famUpdate_fixedPoint_complexFreq_iff
      E A_C B_C ω hγ F20_C F02_C X_sol Y_sol).mpr hlre
    exact ⟨X_sol, Y_sol, (famEquations_iff_linearResponseEq E A_C B_C (complexFreq ω γ)
      F20_C F02_C X_sol Y_sol).mpr hlre, hfp.1, hfp.2, hlre,
      by rw [gmresPreconditionedMatvec_def, ← Matrix.mulVec_neg, hlre],
      (complexResponse_and_strength_eq_fam A_C B_C ω γ hUnit F20_C F02_C X_sol Y_sol hlre).2.symm⟩
  obtain ⟨X_R, Y_R, Ω_R, hΩ_R, hEig_R, hU_R, _⟩ := real_casida_eigendecomp_and_reduction hH_R
  have hq0 : (fun i => Q3 i 0) = normalizedFieldSum K3 F20_3 F02_3 := by
    rw [normalizedFieldSum_def]
    have h1 : (fieldSum F20_3 F02_3) ⬝ᵥ (K3 *ᵥ fieldSum F20_3 F02_3) = 1 := by
      simp [K3, A3, B3, F20_3, F02_3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
    rw [Matrix.qNorm_def, Matrix.qNormSq_def, Matrix.qInner_def, h1, Real.sqrt_one,
      inv_one, one_smul]
    ext i; fin_cases i <;> simp [Q3, F20_3, F02_3]
  refine ⟨hcard, hB_ne, hMK_ne, hF_ne, hH_R, hH_C,
    ⟨X_eig, Y_eig, Ω_C, hΩ_C, hEig_C, hSymp_C⟩, hSol_exists,
    ⟨X_R, Y_R, Ω_R, hΩ_R, fun ω {γ} hγ =>
      complexStrength_ofReal_eq_smearedStrength hEig_R hU_R F20 F02 ω hγ⟩,
    fin3_qrpa_lanczos3, hq0, posDef_tridiag_of_mkLanczos fin3_qrpa_posDef fin3_qrpa_lanczos3,
    fun ω {γ} hγ => by simpa only [fullLanczosStrength_def] using
      fullLanczos_eq_complexStrength fin3_qrpa_posDef fin3_qrpa_lanczos3 F20_3 F02_3 ω hγ,
    fun {γ} hγ => by
      have hpos : ∀ j : Fin 4, 0 < complexStrength (A3.map Complex.ofReal) (B3.map Complex.ofReal)
          (fun i => (F20_3 i : ℂ)) (fun i => (F02_3 i : ℂ)) (ω_grid j) γ :=
        fin3_complexStrength_grid_pos hγ
      exact ⟨hpos, fullLanczos_klDivergence_posGrid_eq_zero fin3_qrpa_posDef fin3_qrpa_lanczos3
        F20_3 F02_3 ω_grid hγ.ne' hpos⟩⟩

/-- **Truncated `m = 2 < 3` non-commuting QRPA Lanczos witness**: exhibits an explicit 2-step
`K`-metric Lanczos decomposition `(Q₂, T₂, f₂)` on the non-commuting `3 × 3` QRPA system `(A, B)`
(`B ≠ 0`, `M * K ≠ K * M`, `F20 ≠ F02`) with nonzero residual `f₂ = ![0, 4, 2] ≠ 0`, first column
`normalizedFieldSum K F20 F02`, positive-definite tridiagonal
`T₂ = Matrix.of ![![41, 40], ![40, 41]]` with positive Ritz values `θ = ![81, 1]`, `K`-orthonormal
Ritz vectors `Z₂ = Q₂ * Y₂`, and distinct nonzero Lanczos transition amplitudes `S` and `S̃`. -/
theorem truncated_lanczos_witness_fin_three :
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![183, 64, 4], ![64, 33, -1], ![4, -1, 12]]
    let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![182, 66, 0], ![66, 28, 9], ![0, 9, -9]]
    let F20_3 : Fin 3 → ℝ := ![1, 1, 0]; let F02_3 : Fin 3 → ℝ := ![0, -1, 0]
    let M := qrpaStiffnessMatrix A3 B3; let K := qrpaMassInvMatrix A3 B3
    let Q2 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1], ![0, 0]]
    let T2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![41, 40], ![40, 41]]
    let f2 : Fin 3 → ℝ := ![0, 4, 2]
    let Y2 : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2)⁻¹ • Matrix.of ![![(1 : ℝ), 1], ![1, -1]]
    let θ : Fin 2 → ℝ := ![81, 1]; let Z2 := mkLanczosRitzVectors Q2 Y2
    let S := lanczosPosAmplitudes K Z2 θ F20_3 F02_3
    let Stilde := lanczosNegAmplitudes K Z2 θ F20_3 F02_3
    (Matrix.realParticleHoleMatrix A3 B3).PosDef ∧ M * K ≠ K * M ∧
    Matrix.IsMetricLanczosDecomp K (M * K) Q2 T2 f2 ∧ f2 ≠ 0 ∧ Matrix.qNorm K f2 = 2 ∧
    (fun i => Q2 i 0) = normalizedFieldSum K F20_3 F02_3 ∧
    T2.PosDef ∧ Y2ᵀ * Y2 = 1 ∧ T2 * Y2 = Y2 * Matrix.diagonal θ ∧
    (∀ j : Fin 2, 0 < θ j) ∧ mkLanczosApproxFreqs θ = ![9, 1] ∧
    Matrix.IsQOrthonormal K Z2 ∧
    S 0 = 23 / (3 * Real.sqrt 2) ∧ Stilde 0 = -22 / (3 * Real.sqrt 2) ∧ S ≠ Stilde := by
  intro A3 B3 F20_3 F02_3 M K Q2 T2 f2 Y2 θ Z2 S Stilde
  have hMK_ne : M * K ≠ K * M := by
    intro h; have h20 := congr_fun (congr_fun h 2) 0
    simp [M, K, A3, B3, Matrix.mul_apply, Fin.sum_univ_three] at h20; norm_num at h20
  have hLanczos : Matrix.IsMetricLanczosDecomp K (M * K) Q2 T2 f2 := by
    rw [Matrix.isMetricLanczosDecomp_iff]; refine ⟨?_, ?_, fun j => ?_, ?_⟩
    · rw [Matrix.isQOrthonormal_def]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [K, A3, B3, Q2, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · rw [Matrix.isTridiagonal_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> rcases hij with hij | hij <;> simp at hij
    · fin_cases j <;>
        (simp [Matrix.qInner_def, K, A3, B3, Q2, f2, dotProduct, Matrix.mulVec,
          Fin.sum_univ_three]; norm_num)
    · rw [dite_eq_left_of_eq_true (eq_true (by norm_num : 0 < 2))]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [M, K, A3, B3, Q2, T2, f2, Matrix.mul_apply, Matrix.add_apply,
          Matrix.vecMulVec_apply, Pi.single_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;>
        norm_num
  have hf2_ne : f2 ≠ 0 := by intro h; have h2 := congr_fun h 2; simp [f2] at h2
  have hf2_norm : Matrix.qNorm K f2 = 2 := by
    rw [Matrix.qNorm_def, Matrix.qNormSq_def, Matrix.qInner_def]
    have h1 : f2 ⬝ᵥ (K *ᵥ f2) = 4 := by
      simp [K, A3, B3, f2, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
    rw [h1, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq0 : (fun i => Q2 i 0) = normalizedFieldSum K F20_3 F02_3 := by
    rw [normalizedFieldSum_def]
    have h1 : (fieldSum F20_3 F02_3) ⬝ᵥ (K *ᵥ fieldSum F20_3 F02_3) = 1 := by
      simp [K, A3, B3, F20_3, F02_3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
    rw [Matrix.qNorm_def, Matrix.qNormSq_def, Matrix.qInner_def, h1, Real.sqrt_one,
      inv_one, one_smul]
    ext i; fin_cases i <;> simp [Q2, F20_3, F02_3]
  have hT2_symm : T2.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hT2_pos : T2.PosDef :=
    fin_two_posDef_of_quad_witness hT2_symm 41 40 41 (by norm_num) (by norm_num) fun x => by
      simp only [T2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hY2_orth : Y2ᵀ * Y2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> rw [inv_pow, Real.sq_sqrt (by norm_num)] <;> norm_num
  have hT2Y2 : T2 * Y2 = Y2 * Matrix.diagonal θ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T2, Y2, θ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hθ_pos : ∀ j : Fin 2, 0 < θ j := fun j => by fin_cases j <;> simp [θ]
  have hfreq : mkLanczosApproxFreqs θ = ![9, 1] := by
    ext j; fin_cases j
    · simp [mkLanczosApproxFreqs_apply, θ, show (81 : ℝ) = 9 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    · simp [mkLanczosApproxFreqs_apply, θ]
  have h81_q : Real.sqrt (Real.sqrt 81) = 3 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hS0 : S 0 = 23 / (3 * Real.sqrt 2) := by
    simp only [S, lanczosPosAmplitudes_apply, lanczosApproxAdd_def, lanczosApproxSub_def, Z2,
      mkLanczosRitzVectors_eq_mul, qrpaMassInvMatrix_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.isValue,
      Fin.sum_univ_three, Fin.sum_univ_two, K, A3, B3, Q2, Y2, θ, F20_3, F02_3,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte, h81_q]
    norm_num; ring
  have hStilde0 : Stilde 0 = -22 / (3 * Real.sqrt 2) := by
    simp only [Stilde, lanczosNegAmplitudes_apply, lanczosApproxAdd_def, lanczosApproxSub_def, Z2,
      mkLanczosRitzVectors_eq_mul, qrpaMassInvMatrix_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.isValue,
      Fin.sum_univ_three, Fin.sum_univ_two, K, A3, B3, Q2, Y2, θ, F20_3, F02_3,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte, h81_q]
    norm_num; ring
  have hS_ne : S ≠ Stilde := by
    intro h; have h0 := congr_fun h 0; rw [hS0, hStilde0] at h0
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hnum : (23 : ℝ) = -22 := by
      have hmul := congrArg (· * (3 * Real.sqrt 2)) h0; field_simp at hmul; linarith
    norm_num at hnum
  exact ⟨fin3_qrpa_posDef, hMK_ne, hLanczos, hf2_ne, hf2_norm, hq0, hT2_pos, hY2_orth,
    hT2Y2, hθ_pos, hfreq, isQOrthonormal_mkLanczosRitzVectors hLanczos hY2_orth,
    hS0, hStilde0, hS_ne⟩

end ConcreteFinThreeWitnesses


end Papers.arxiv_2607_01114

end
