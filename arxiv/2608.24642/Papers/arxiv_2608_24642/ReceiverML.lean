module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Zhang, Jian Dang, Zaichen Zhang,
   "Code-Domain Grouped Index Modulation for Spectrally Efficient Spread-Spectrum
   Communications", arXiv:2608.24642 (v1), https://arxiv.org/abs/2608.24642. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24642.SystemModel

/-!
# Group-Wise Despreading and Maximum-Likelihood Detection for CGIM

Formalization of Section III (group-wise despreading, group-wise maximum-likelihood detection,
and expanded separable I/Q metric) and Appendix A (Proposition 1: equivalence between independent
group-wise ML detection and joint block-wise ML detection) from
`CGIM.tex` (`arXiv:2608.24642v1`) under standard Lean axioms:

* Group-wise despreading `R_g = Y C_gᵀ`, removal of inter-group interference under orthonormal
  codebooks, and preservation of the centered proper complex Gaussian noise law
  `𝒞𝒩(0, N₀ I)` across all `(g, r, p)` despread coordinates.
* Code-subspace orthogonal projectors `P_g = C_gᵀ C_g` and unused-subspace projector
  `P_⊥ = I_L - ∑_g P_g`, orthogonal Frobenius norm decomposition of the joint ML objective,
  and Frobenius norm preservation `‖Y P_g - h x_g(u_g)‖_F² = ‖R_g - \overline{R}_g(u_g)‖_F²`.
* Proposition 1: exact equivalence (including uniqueness) between independent group-wise ML
  detection and joint block-wise ML detection over arbitrary candidate sets.
* Matched-filter outputs `z_{g,p} = hᴴ r_{g,p}` and reduction of the group ML objective to the
  separable in-phase and quadrature PAM branch metrics.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_24642

/-! ### Group-Wise Despreading and Noise Statistics -/

/-- Group-wise despreading `R_g = Y * C_gᵀ ∈ ℂ^{N_r × P}` projecting the received block `Y`
onto the `P` spreading codes of group `g`. -/
def despreadGroup {Nr P L : ℕ} (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (Cg : Matrix (Fin P) (Fin L) ℝ) : Matrix (Fin Nr) (Fin P) ℂ :=
  Y * (Cg.map Complex.ofReal)ᵀ

/-- Definitional formula for `despreadGroup`. -/
theorem despreadGroup_def {Nr P L : ℕ} (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (Cg : Matrix (Fin P) (Fin L) ℝ) :
    despreadGroup Y Cg = Y * (Cg.map Complex.ofReal)ᵀ := by rfl

/-- Entrywise correlation formula `R_g(r, p) = ∑_l Y(r, l) C_g(p, l)` for `despreadGroup`. -/
@[simp]
theorem despreadGroup_apply {Nr P L : ℕ} (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (Cg : Matrix (Fin P) (Fin L) ℝ) (r : Fin Nr) (p : Fin P) :
    despreadGroup Y Cg r p = ∑ l : Fin L, Y r l * (Cg p l : ℂ) := by
  simp [despreadGroup_def, Matrix.mul_apply]

/-- Additivity of `despreadGroup` in the received matrix. -/
theorem despreadGroup_add {Nr P L : ℕ} (Y₁ Y₂ : Matrix (Fin Nr) (Fin L) ℂ)
    (Cg : Matrix (Fin P) (Fin L) ℝ) :
    despreadGroup (Y₁ + Y₂) Cg = despreadGroup Y₁ Cg + despreadGroup Y₂ Cg := by
  simp [despreadGroup_def, Matrix.add_mul]

/-- Standard basis vector `e_p ∈ ℂ^P` with `1` at index `p` and `0` elsewhere. -/
def stdBasisVec (P : ℕ) (p : Fin P) : Fin P → ℂ :=
  fun i ↦ if i = p then 1 else 0

/-- Definitional formula for `stdBasisVec`. -/
theorem stdBasisVec_def (P : ℕ) (p : Fin P) :
    stdBasisVec P p = fun i ↦ if i = p then 1 else 0 := by rfl

/-- Coordinate evaluation of `stdBasisVec`. -/
@[simp]
theorem stdBasisVec_apply (P : ℕ) (p i : Fin P) :
    stdBasisVec P p i = if i = p then 1 else 0 := by rfl

/-- Noiseless SIMO received block `h x = Matrix.vecMulVec h x ∈ ℂ^{N_r × L}`. -/
def noiselessBlockResponse {Nr L : ℕ} (h : Fin Nr → ℂ) (x : Fin L → ℂ) :
    Matrix (Fin Nr) (Fin L) ℂ :=
  Matrix.of fun r l ↦ h r * x l

/-- Definitional formula for `noiselessBlockResponse`. -/
theorem noiselessBlockResponse_def {Nr L : ℕ} (h : Fin Nr → ℂ) (x : Fin L → ℂ) :
    noiselessBlockResponse h x = Matrix.of fun r l ↦ h r * x l := by rfl

/-- Entrywise evaluation of `noiselessBlockResponse`. -/
@[simp]
theorem noiselessBlockResponse_apply {Nr L : ℕ} (h : Fin Nr → ℂ) (x : Fin L → ℂ)
    (r : Fin Nr) (l : Fin L) :
    noiselessBlockResponse h x r l = h r * x l := by rfl

/-- Outer-product matrix form of `noiselessBlockResponse`. -/
theorem noiselessBlockResponse_eq_vecMulVec {Nr L : ℕ} (h : Fin Nr → ℂ) (x : Fin L → ℂ) :
    noiselessBlockResponse h x = Matrix.vecMulVec h x := by
  ext r l; simp [Matrix.vecMulVec_apply]

/-- Decomposition of `cgimReceivedBlock` into noiseless block response plus noise. -/
theorem cgimReceivedBlock_eq_noiseless_add {Nr L : ℕ} (h : Fin Nr → ℂ) (x : Fin L → ℂ)
    (N : Matrix (Fin Nr) (Fin L) ℂ) :
    cgimReceivedBlock h x N = noiselessBlockResponse h x + N := by
  ext r l; simp

/-- Decomposition of the noiseless composite transmit response into group responses. -/
theorem noiselessBlockResponse_cgimTransmitSignal {G Nr P L : ℕ}
    (h : Fin Nr → ℂ) (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (u : Fin G → CgimGroupState P) :
    noiselessBlockResponse h (cgimTransmitSignal C u) =
      ∑ g : Fin G, noiselessBlockResponse h (cgimGroupSignal C g (u g)) := by
  ext r l; simp [cgimTransmitSignal_apply, Finset.mul_sum, Matrix.sum_apply]

/-- Noiseless group-wise despread response
`\overline{R}_g(u) = (h / √G) (a_I e_{p_I}ᵀ + j a_Q e_{p_Q}ᵀ)`. -/
def noiselessDespreadResponse (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (pI pQ : Fin P) (aI aQ : ℝ) : Matrix (Fin Nr) (Fin P) ℂ :=
  Matrix.of fun r p ↦
    (h r / (Real.sqrt G : ℂ)) *
      ((aI : ℂ) * stdBasisVec P pI p + Complex.I * (aQ : ℂ) * stdBasisVec P pQ p)

/-- Definitional formula for `noiselessDespreadResponse`. -/
theorem noiselessDespreadResponse_def (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (pI pQ : Fin P) (aI aQ : ℝ) :
    noiselessDespreadResponse G h pI pQ aI aQ =
      Matrix.of fun r p ↦
        (h r / (Real.sqrt G : ℂ)) *
          ((aI : ℂ) * stdBasisVec P pI p + Complex.I * (aQ : ℂ) * stdBasisVec P pQ p) := by
  rfl

/-- Entrywise evaluation of `noiselessDespreadResponse`. -/
@[simp]
theorem noiselessDespreadResponse_apply (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (pI pQ : Fin P) (aI aQ : ℝ) (r : Fin Nr) (p : Fin P) :
    noiselessDespreadResponse G h pI pQ aI aQ r p =
      (h r / (Real.sqrt G : ℂ)) *
        ((aI : ℂ) * stdBasisVec P pI p + Complex.I * (aQ : ℂ) * stdBasisVec P pQ p) := by
  rfl

private theorem sum_code_mul_complex {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (g g' : Fin G) (p p' : Fin P) :
    (∑ l : Fin L, (C g p l : ℂ) * (C g' p' l : ℂ)) =
      if g = g' ∧ p = p' then 1 else 0 := by
  have hreal : ∑ l : Fin L, C g p l * C g' p' l = if g = g' ∧ p = p' then 1 else 0 := by
    simpa [dotProduct] using hC.dotProduct_eq g g' p p'
  have hcast := congrArg Complex.ofReal hreal
  rw [Complex.ofReal_sum] at hcast
  by_cases h : g = g' ∧ p = p' <;> simpa [h] using hcast

/-- Despreading a single noiseless group signal isolates group `g` and annihilates `g' ≠ g`. -/
theorem despreadGroup_noiselessGroupSignal {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (g g' : Fin G) (u' : CgimGroupState P) :
    despreadGroup (noiselessBlockResponse h (cgimGroupSignal C g' u')) (C g) =
      if g' = g then noiselessDespreadResponse G h u'.pI u'.pQ u'.aI u'.aQ else 0 := by
  ext r p
  have hterm : ∀ l : Fin L,
      noiselessBlockResponse h (cgimGroupSignal C g' u') r l * (C g p l : ℂ) =
        (h r / (Real.sqrt G : ℂ)) *
          ((u'.aI : ℂ) * ((C g' u'.pI l : ℂ) * (C g p l : ℂ)) +
            Complex.I * (u'.aQ : ℂ) * ((C g' u'.pQ l : ℂ) * (C g p l : ℂ))) := fun l ↦ by
    simp only [noiselessBlockResponse_apply, cgimGroupSignal_apply]; ring
  simp only [despreadGroup_apply, hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_code_mul_complex hC]
  by_cases hgg' : g' = g
  · subst hgg'; simp [stdBasisVec_apply, eq_comm]
  · simp [hgg']

/-- Despreading the noiseless composite CGIM signal yields the group's noiseless despread
response. -/
theorem despreadGroup_noiselessTransmitSignal {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (u : Fin G → CgimGroupState P) (g : Fin G) :
    despreadGroup (noiselessBlockResponse h (cgimTransmitSignal C u)) (C g) =
      noiselessDespreadResponse G h (u g).pI (u g).pQ (u g).aI (u g).aQ := by
  rw [noiselessBlockResponse_cgimTransmitSignal]
  have hsum : ∀ s : Finset (Fin G),
      despreadGroup (∑ g' ∈ s, noiselessBlockResponse h (cgimGroupSignal C g' (u g'))) (C g) =
        ∑ g' ∈ s,
          despreadGroup (noiselessBlockResponse h (cgimGroupSignal C g' (u g'))) (C g) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [despreadGroup_def]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, despreadGroup_add, ih]
  rw [hsum, Finset.sum_congr rfl fun g' _ ↦ despreadGroup_noiselessGroupSignal hC h g g' (u g')]
  simp

/-- Despreading the SIMO received block `Y = h x + N` at group `g` removes all inter-group
interference and yields `R_g = \overline{R}_g(u_g) + \widetilde{N}_g`. -/
theorem despreadGroup_cgimReceivedBlock {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (u : Fin G → CgimGroupState P)
    (N : Matrix (Fin Nr) (Fin L) ℂ) (g : Fin G) :
    despreadGroup (cgimReceivedBlock h (cgimTransmitSignal C u) N) (C g) =
      noiselessDespreadResponse G h (u g).pI (u g).pQ (u g).aI (u g).aQ +
        despreadGroup N (C g) := by
  rw [cgimReceivedBlock_eq_noiseless_add, despreadGroup_add,
    despreadGroup_noiselessTransmitSignal hC h u g]

private def despreadLinearOp {G Nr P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) :
    Matrix (Fin G × Fin Nr × Fin P) (Fin Nr × Fin L) ℂ :=
  Matrix.of fun grp rl ↦ if grp.2.1 = rl.1 then (C grp.1 grp.2.2 rl.2 : ℂ) else 0

private theorem despreadLinearOp_mulVec {G Nr P L : ℕ}
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (z : (Fin Nr × Fin L) → ℂ)
    (g : Fin G) (r : Fin Nr) (p : Fin P) :
    (despreadLinearOp C *ᵥ z) (g, r, p) =
      despreadGroup (Matrix.of fun r' l' ↦ z (r', l')) (C g) r p := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [despreadLinearOp, Matrix.of_apply, despreadGroup_apply]
  rw [Finset.sum_eq_single r]
  · simp [mul_comm]
  · intro r' _ hrr'; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hrr']
  · intro hr; exact absurd (Finset.mem_univ r) hr

private theorem despreadLinearOp_mul_conjTranspose {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C) :
    despreadLinearOp C * (despreadLinearOp C)ᴴ = (1 : Matrix (Fin G × Fin Nr × Fin P) _ ℂ) := by
  ext ⟨g, r, p⟩ ⟨g', r', p'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, despreadLinearOp, Matrix.of_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hrr' : r = r'
  · subst hrr'
    have hinner :
        ∑ r'' : Fin Nr, ∑ l : Fin L,
          (if r = r'' then (C g p l : ℂ) else 0) *
            star (if r = r'' then (C g' p' l : ℂ) else 0) =
        ∑ l : Fin L, (C g p l : ℂ) * (C g' p' l : ℂ) := by
      rw [Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun l _ ↦ by simp
      · intro r'' _ hr''; simp [Ne.symm hr'']
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hinner, sum_code_mul_complex hC g g' p p']
    split_ifs <;> simp_all
  · have hzero :
        ∑ r'' : Fin Nr, ∑ l : Fin L,
          (if r = r'' then (C g p l : ℂ) else 0) *
            star (if r' = r'' then (C g' p' l : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun r'' _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        by_cases hr : r = r''
        · subst hr; simp [Ne.symm hrr']
        · simp [hr]
    rw [hzero]; simp [hrr']

/-- Under an orthonormal spreading-code bank, group-wise despreading transforms i.i.d.
`𝒞𝒩(0, N₀)` block noise into independent `𝒞𝒩(0, N₀ I)` despread noise across all groups,
receive antennas, and code indices. -/
theorem hasLaw_despreadNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G Nr P L : ℕ} {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    {N₀ : ℝ} (hN₀ : 0 ≤ N₀) {N : Ω → (Fin Nr × Fin L) → ℂ}
    (hN : ProbabilityTheory.HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N₀ : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ))) μ) :
    ProbabilityTheory.HasLaw
      (fun ω (grp : Fin G × Fin Nr × Fin P) ↦
        despreadGroup (Matrix.of fun r' l' ↦ N ω (r', l')) (C grp.1) grp.2.1 grp.2.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N₀ : ℂ) • (1 : Matrix (Fin G × Fin Nr × Fin P) (Fin G × Fin Nr × Fin P) ℂ))) μ := by
  have hCov :
      ((N₀ : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ)).PosSemidef := by
    have hsmul :
        ((N₀ : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ)) =
          N₀ • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosSemidef.one.smul hN₀
  have haff := hN.affine_properComplexGaussianMeasure hCov (despreadLinearOp C) 0
  have hcov_out :
      despreadLinearOp C *
          ((N₀ : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ)) *
          (despreadLinearOp C)ᴴ =
        (N₀ : ℂ) • (1 : Matrix (Fin G × Fin Nr × Fin P) (Fin G × Fin Nr × Fin P) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, despreadLinearOp_mul_conjTranspose hC]
  rw [Matrix.mulVec_zero, add_zero, hcov_out] at haff
  have hfun :
      (fun ω ↦ despreadLinearOp C *ᵥ N ω + 0) =
        fun ω (grp : Fin G × Fin Nr × Fin P) ↦
          despreadGroup (Matrix.of fun r' l' ↦ N ω (r', l')) (C grp.1) grp.2.1 grp.2.2 := by
    ext ω ⟨g, r, p⟩; simp [despreadLinearOp_mulVec]
  rwa [hfun] at haff

/-! ### Orthogonal Subspace Projectors and Proposition 1 -/

/-- Orthogonal projector `P_g = C_gᵀ * C_g ∈ ℝ^{L × L}` onto the `g`-th code subspace. -/
def codeGroupProjector {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (g : Fin G) :
    Matrix (Fin L) (Fin L) ℝ :=
  (C g)ᵀ * C g

/-- Definitional formula for `codeGroupProjector`. -/
theorem codeGroupProjector_def {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (g : Fin G) :
    codeGroupProjector C g = (C g)ᵀ * C g := by rfl

/-- Entrywise evaluation of `codeGroupProjector`. -/
@[simp]
theorem codeGroupProjector_apply {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (g : Fin G) (i j : Fin L) :
    codeGroupProjector C g i j = ∑ p : Fin P, C g p i * C g p j := by
  simp [codeGroupProjector_def, Matrix.mul_apply]

/-- Orthogonal projector `P_⊥ = I_L - ∑_{g} P_g ∈ ℝ^{L × L}` onto the unused code subspace. -/
def unusedSubspaceProjector {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  1 - ∑ g : Fin G, codeGroupProjector C g

/-- Definitional formula for `unusedSubspaceProjector`. -/
theorem unusedSubspaceProjector_def {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) :
    unusedSubspaceProjector C = 1 - ∑ g : Fin G, codeGroupProjector C g := by rfl

/-- Symmetry `(P_g)ᵀ = P_g` of each group code projector. -/
@[simp]
theorem codeGroupProjector_transpose {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (g : Fin G) :
    (codeGroupProjector C g)ᵀ = codeGroupProjector C g := by
  simp [codeGroupProjector_def, Matrix.transpose_mul]

/-- Symmetry `(P_⊥)ᵀ = P_⊥` of the unused-subspace projector. -/
@[simp]
theorem unusedSubspaceProjector_transpose {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) :
    (unusedSubspaceProjector C)ᵀ = unusedSubspaceProjector C := by
  simp [unusedSubspaceProjector_def, Matrix.transpose_sub, Matrix.transpose_sum]

/-- Idempotence `P_g * P_g = P_g` for an orthonormal code bank. -/
@[simp]
theorem codeGroupProjector_mul_self {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C) (g : Fin G) :
    codeGroupProjector C g * codeGroupProjector C g = codeGroupProjector C g := by
  simp only [codeGroupProjector_def, Matrix.mul_assoc, ← Matrix.mul_assoc (C g) (C g)ᵀ,
    hC.mul_transpose_self g, Matrix.one_mul]

/-- Mutual orthogonality `P_g * P_{g'} = 0` for distinct groups `g ≠ g'`. -/
theorem codeGroupProjector_mul_of_ne {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    {g g' : Fin G} (hgg' : g ≠ g') :
    codeGroupProjector C g * codeGroupProjector C g' = 0 := by
  simp only [codeGroupProjector_def, Matrix.mul_assoc, ← Matrix.mul_assoc (C g) (C g')ᵀ,
    hC.mul_transpose_of_ne hgg', Matrix.zero_mul, Matrix.mul_zero]

/-- Product formula `P_g * P_{g'} = δ_{g,g'} P_g`. -/
theorem codeGroupProjector_mul {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C) (g g' : Fin G) :
    codeGroupProjector C g * codeGroupProjector C g' =
      if g = g' then codeGroupProjector C g else 0 := by
  by_cases hgg' : g = g'
  · subst hgg'; simp [codeGroupProjector_mul_self hC]
  · simp [hgg', codeGroupProjector_mul_of_ne hC hgg']

/-- Orthogonality `P_g * P_⊥ = 0` between each group projector and the unused subspace. -/
@[simp]
theorem codeGroupProjector_mul_unusedSubspaceProjector {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C) (g : Fin G) :
    codeGroupProjector C g * unusedSubspaceProjector C = 0 := by
  rw [unusedSubspaceProjector_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum]
  simp_rw [codeGroupProjector_mul hC g]; simp

/-- Orthogonality `P_⊥ * P_g = 0` between the unused subspace and each group projector. -/
@[simp]
theorem unusedSubspaceProjector_mul_codeGroupProjector {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C) (g : Fin G) :
    unusedSubspaceProjector C * codeGroupProjector C g = 0 := by
  rw [unusedSubspaceProjector_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]
  simp_rw [codeGroupProjector_mul hC _ g]; simp

/-- Idempotence `P_⊥ * P_⊥ = P_⊥` of the unused-subspace projector. -/
@[simp]
theorem unusedSubspaceProjector_mul_self {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C) :
    unusedSubspaceProjector C * unusedSubspaceProjector C = unusedSubspaceProjector C := by
  nth_rw 2 [unusedSubspaceProjector_def]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum]
  simp_rw [unusedSubspaceProjector_mul_codeGroupProjector hC]; simp

/-- Projecting the `g`-th noiseless group response onto group `g'` preserves it for `g' = g`
and annihilates it for `g' ≠ g`. -/
theorem noiselessBlockResponse_cgimGroupSignal_mul_codeGroupProjector {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (g g' : Fin G) (u : CgimGroupState P) :
    noiselessBlockResponse h (cgimGroupSignal C g u) *
        (codeGroupProjector C g').map Complex.ofReal =
      if g = g' then noiselessBlockResponse h (cgimGroupSignal C g u) else 0 := by
  have hcode : ∀ (p : Fin P) (l' : Fin L),
      (∑ l : Fin L, (C g p l : ℂ) * ((codeGroupProjector C g' l l' : ℝ) : ℂ)) =
        if g = g' then (C g p l' : ℂ) else 0 := by
    intro p l'
    simp only [codeGroupProjector_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ p' : Fin P,
        (∑ l : Fin L, (C g p l : ℂ) * ((C g' p' l : ℂ) * (C g' p' l' : ℂ))) =
          (if g = g' ∧ p = p' then 1 else 0) * (C g' p' l' : ℂ) := fun p' ↦ by
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul, sum_code_mul_complex hC g g' p p']
    simp_rw [hinner]
    by_cases hgg' : g = g'
    · subst hgg'; simp
    · simp [hgg']
  ext r l'
  have hterm : ∀ l : Fin L,
      noiselessBlockResponse h (cgimGroupSignal C g u) r l *
          ((codeGroupProjector C g' l l' : ℝ) : ℂ) =
        (h r / (Real.sqrt G : ℂ)) *
          ((u.aI : ℂ) * ((C g u.pI l : ℂ) * ((codeGroupProjector C g' l l' : ℝ) : ℂ)) +
            Complex.I * (u.aQ : ℂ) *
              ((C g u.pQ l : ℂ) * ((codeGroupProjector C g' l l' : ℝ) : ℂ))) := fun l ↦ by
    simp only [noiselessBlockResponse_apply, cgimGroupSignal_apply]; ring
  simp only [Matrix.mul_apply, Matrix.map_apply, hterm, ← Finset.mul_sum,
    Finset.sum_add_distrib, hcode]
  by_cases hgg' : g = g'
  · subst hgg'; simp only [↓reduceIte, noiselessBlockResponse_apply, cgimGroupSignal_apply]; ring
  · simp [hgg']

/-- Each noiseless group response is orthogonal to the unused code subspace. -/
theorem noiselessBlockResponse_cgimGroupSignal_mul_unusedSubspaceProjector {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (g : Fin G) (u : CgimGroupState P) :
    noiselessBlockResponse h (cgimGroupSignal C g u) *
        (unusedSubspaceProjector C).map Complex.ofReal = 0 := by
  have hmap :
      (unusedSubspaceProjector C).map Complex.ofReal =
        1 - ∑ g' : Fin G, (codeGroupProjector C g').map Complex.ofReal := by
    ext i j
    simp [unusedSubspaceProjector_def, Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply,
      Complex.ofReal_sum]
    split_ifs <;> simp
  rw [hmap, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum]
  simp_rw [noiselessBlockResponse_cgimGroupSignal_mul_codeGroupProjector hC h g _ u]; simp

private theorem frobenius_inner_eq_zero_of_proj {Nr L : ℕ}
    (A B : Matrix (Fin Nr) (Fin L) ℂ) (PA PB : Matrix (Fin L) (Fin L) ℝ)
    (hA : A * PA.map Complex.ofReal = A) (hB : B * PB.map Complex.ofReal = B)
    (hPA : PAᵀ = PA) (hAB : PB * PA = 0) :
    ⟪A, B⟫_ℂ = 0 := by
  have hPA_H : (PA.map Complex.ofReal)ᴴ = PA.map Complex.ofReal := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    have hij : PA j i = PA i j := congrFun (congrFun hPA i) j
    exact congrArg Complex.ofReal hij
  have hAB_C : PB.map Complex.ofReal * PA.map Complex.ofReal = 0 := by
    ext i j
    have h0 : (PB * PA) i j = 0 := by rw [hAB]; rfl
    simpa [Matrix.mul_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using
      congrArg Complex.ofReal h0
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← hA, ← hB, Matrix.conjTranspose_mul,
    hPA_H]
  calc
    (PA.map Complex.ofReal * Aᴴ * (B * PB.map Complex.ofReal)).trace
      = (PA.map Complex.ofReal * (Aᴴ * (B * PB.map Complex.ofReal))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((Aᴴ * (B * PB.map Complex.ofReal)) * PA.map Complex.ofReal).trace := by
          rw [Matrix.trace_mul_comm]
    _ = (Aᴴ * B * (PB.map Complex.ofReal * PA.map Complex.ofReal)).trace := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hAB_C, Matrix.mul_zero, Matrix.trace_zero]

private theorem norm_sq_add_of_inner_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hxy : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), hxy]; simp

private theorem norm_sq_sum_of_pairwise_inner_eq_zero {ι E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] (s : Finset ι) (f : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hinner : ⟪f a, ∑ i ∈ s, f i⟫_ℂ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s) i
          (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
      rw [norm_sq_add_of_inner_eq_zero hinner, ih]
      exact fun i hi j hj hij ↦
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

/-- Orthogonal Frobenius-norm decomposition (`eq:joint_ml_decomposition`) of the joint ML
objective across the unused code subspace and the `G` code-group subspaces. -/
theorem frobenius_norm_sq_joint_ml_decomp {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (Y : Matrix (Fin Nr) (Fin L) ℂ) (u : Fin G → CgimGroupState P) :
    ‖Y - noiselessBlockResponse h (cgimTransmitSignal C u)‖ ^ 2 =
      ‖Y * (unusedSubspaceProjector C).map Complex.ofReal‖ ^ 2 +
        ∑ g : Fin G,
          ‖Y * (codeGroupProjector C g).map Complex.ofReal -
            noiselessBlockResponse h (cgimGroupSignal C g (u g))‖ ^ 2 := by
  let P_perp : Matrix (Fin L) (Fin L) ℂ := (unusedSubspaceProjector C).map Complex.ofReal
  let Pg : Fin G → Matrix (Fin L) (Fin L) ℂ :=
    fun g ↦ (codeGroupProjector C g).map Complex.ofReal
  let A_perp : Matrix (Fin Nr) (Fin L) ℂ := Y * P_perp
  let Ag : Fin G → Matrix (Fin Nr) (Fin L) ℂ :=
    fun g ↦ Y * Pg g - noiselessBlockResponse h (cgimGroupSignal C g (u g))
  have hP_sum : P_perp + ∑ g : Fin G, Pg g = 1 := by
    ext i j
    simp [P_perp, Pg, unusedSubspaceProjector_def, Matrix.sub_apply, Matrix.one_apply,
      Matrix.sum_apply, Complex.ofReal_sum]
    split_ifs <;> simp
  have hdecomp :
      Y - noiselessBlockResponse h (cgimTransmitSignal C u) = A_perp + ∑ g : Fin G, Ag g := by
    have hY : Y = A_perp + ∑ g : Fin G, Y * Pg g := by
      calc
        Y = Y * (P_perp + ∑ g : Fin G, Pg g) := by rw [hP_sum, Matrix.mul_one]
        _ = A_perp + ∑ g : Fin G, Y * Pg g := by rw [Matrix.mul_add, Matrix.mul_sum]
    rw [hY, noiselessBlockResponse_cgimTransmitSignal]
    simp only [Ag, Finset.sum_sub_distrib]; abel
  have hmap_mul : ∀ A B : Matrix (Fin L) (Fin L) ℝ,
      A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := fun A B ↦ by
    ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]
  have hA_perp_proj : A_perp * P_perp = A_perp := by
    rw [show A_perp * P_perp = Y * (P_perp * P_perp) by simp only [A_perp, Matrix.mul_assoc],
      hmap_mul, unusedSubspaceProjector_mul_self hC]
  have hAg_proj : ∀ g : Fin G, Ag g * Pg g = Ag g := fun g ↦ by
    rw [show Ag g * Pg g =
        Y * (Pg g * Pg g) - noiselessBlockResponse h (cgimGroupSignal C g (u g)) * Pg g by
          simp only [Ag, Matrix.sub_mul, Matrix.mul_assoc],
      hmap_mul, codeGroupProjector_mul_self hC g,
      noiselessBlockResponse_cgimGroupSignal_mul_codeGroupProjector hC h g g]
    simp [Ag, Pg]
  have horth_perp : ⟪A_perp, ∑ g : Fin G, Ag g⟫_ℂ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun g _ ↦ frobenius_inner_eq_zero_of_proj A_perp (Ag g)
      (unusedSubspaceProjector C) (codeGroupProjector C g)
      hA_perp_proj (hAg_proj g) (unusedSubspaceProjector_transpose C)
      (codeGroupProjector_mul_unusedSubspaceProjector hC g)
  have horth_gg' : ∀ g ∈ (Finset.univ : Finset (Fin G)),
      ∀ g' ∈ (Finset.univ : Finset (Fin G)), g ≠ g' → ⟪Ag g, Ag g'⟫_ℂ = 0 :=
    fun g _ g' _ hgg' ↦ frobenius_inner_eq_zero_of_proj (Ag g) (Ag g')
      (codeGroupProjector C g) (codeGroupProjector C g')
      (hAg_proj g) (hAg_proj g') (codeGroupProjector_transpose C g)
      (codeGroupProjector_mul_of_ne hC hgg'.symm)
  rw [hdecomp, norm_sq_add_of_inner_eq_zero horth_perp,
    norm_sq_sum_of_pairwise_inner_eq_zero Finset.univ Ag horth_gg']

/-- Despreading preserves the Frobenius norm of the `g`-th projected residual because
`C_g C_gᵀ = I_P`. -/
theorem frobenius_norm_sq_proj_eq_despread {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (Y : Matrix (Fin Nr) (Fin L) ℂ) (ug : CgimGroupState P) (g : Fin G) :
    ‖Y * (codeGroupProjector C g).map Complex.ofReal -
        noiselessBlockResponse h (cgimGroupSignal C g ug)‖ ^ 2 =
      ‖despreadGroup Y (C g) -
        noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ‖ ^ 2 := by
  let CgC : Matrix (Fin P) (Fin L) ℂ := (C g).map Complex.ofReal
  let D : Matrix (Fin Nr) (Fin P) ℂ :=
    despreadGroup Y (C g) - noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ
  have hright : CgC * CgCᴴ = 1 := by
    ext i j
    have h0 : (C g * (C g)ᵀ) i j = (1 : Matrix (Fin P) (Fin P) ℝ) i j := by
      rw [hC.mul_transpose_self g]
    have h1 := congrArg Complex.ofReal h0
    rw [Matrix.mul_apply, Complex.ofReal_sum] at h1
    simp only [CgC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.transpose_apply, Matrix.one_apply] at h1 ⊢
    by_cases hij : i = j <;> simpa [hij] using h1
  have hlift :
      D * CgC =
        Y * (codeGroupProjector C g).map Complex.ofReal -
          noiselessBlockResponse h (cgimGroupSignal C g ug) := by
    have h1 : despreadGroup Y (C g) * CgC = Y * (codeGroupProjector C g).map Complex.ofReal := by
      rw [despreadGroup_def, Matrix.mul_assoc]
      congr 1; ext i j
      simp [CgC, codeGroupProjector_apply, Matrix.mul_apply, Complex.ofReal_sum]
    have h2 :
        noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ * CgC =
          noiselessBlockResponse h (cgimGroupSignal C g ug) := by
      ext r l
      simp only [Matrix.mul_apply, noiselessDespreadResponse_apply, stdBasisVec_apply, CgC,
        Matrix.map_apply, noiselessBlockResponse_apply, cgimGroupSignal_apply, mul_add,
        add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [Matrix.sub_mul, h1, h2]
  have hnorm (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℂ) :
      ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  apply Complex.ofReal_injective
  rw [← hlift, hnorm, hnorm, Matrix.conjTranspose_mul]
  calc
    (CgCᴴ * Dᴴ * (D * CgC)).trace
      = (CgCᴴ * (Dᴴ * (D * CgC))).trace := by simp only [Matrix.mul_assoc]
    _ = ((Dᴴ * (D * CgC)) * CgCᴴ).trace := by rw [Matrix.trace_mul_comm]
    _ = (Dᴴ * D * (CgC * CgCᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (Dᴴ * D).trace := by rw [hright, Matrix.mul_one]

/-- Joint block-wise ML objective `‖Y - h x(u)‖_F²`. -/
def jointMLObjective {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (u : Fin G → CgimGroupState P) : ℝ :=
  ‖Y - noiselessBlockResponse h (cgimTransmitSignal C u)‖ ^ 2

/-- Definitional formula for `jointMLObjective`. -/
theorem jointMLObjective_def {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (u : Fin G → CgimGroupState P) :
    jointMLObjective h C Y u =
      ‖Y - noiselessBlockResponse h (cgimTransmitSignal C u)‖ ^ 2 := by rfl

/-- Group-wise ML objective `‖R_g - \overline{R}_g(u_g)‖_F²`. -/
def groupMLObjective (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (Rg : Matrix (Fin Nr) (Fin P) ℂ) (ug : CgimGroupState P) : ℝ :=
  ‖Rg - noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ‖ ^ 2

/-- Definitional formula for `groupMLObjective`. -/
theorem groupMLObjective_def (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (Rg : Matrix (Fin Nr) (Fin P) ℂ) (ug : CgimGroupState P) :
    groupMLObjective G h Rg ug =
      ‖Rg - noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ‖ ^ 2 := by rfl

/-- Exact decomposition of the joint ML objective into the candidate-independent unused-subspace
energy plus the sum of the `G` despread group ML objectives. -/
theorem jointMLObjective_eq_unused_add_sum_groupMLObjective {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (Y : Matrix (Fin Nr) (Fin L) ℂ) (u : Fin G → CgimGroupState P) :
    jointMLObjective h C Y u =
      ‖Y * (unusedSubspaceProjector C).map Complex.ofReal‖ ^ 2 +
        ∑ g : Fin G, groupMLObjective G h (despreadGroup Y (C g)) (u g) := by
  rw [jointMLObjective_def, frobenius_norm_sq_joint_ml_decomp hC h Y u]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [groupMLObjective_def, frobenius_norm_sq_proj_eq_despread hC h Y (u g) g]

/-- Joint block-wise ML minimizer over per-group candidate sets
`S : Fin G → Set (CgimGroupState P)`. -/
def IsJointMLMinimizer {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (S : Fin G → Set (CgimGroupState P)) (u : Fin G → CgimGroupState P) : Prop :=
  (∀ g : Fin G, u g ∈ S g) ∧
    ∀ u' : Fin G → CgimGroupState P, (∀ g : Fin G, u' g ∈ S g) →
      jointMLObjective h C Y u ≤ jointMLObjective h C Y u'

/-- Definitional unfolding of `IsJointMLMinimizer`. -/
theorem isJointMLMinimizer_def {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (S : Fin G → Set (CgimGroupState P)) (u : Fin G → CgimGroupState P) :
    IsJointMLMinimizer h C Y S u ↔
      (∀ g : Fin G, u g ∈ S g) ∧
        ∀ u' : Fin G → CgimGroupState P, (∀ g : Fin G, u' g ∈ S g) →
          jointMLObjective h C Y u ≤ jointMLObjective h C Y u' :=
  Iff.rfl

/-- Group-wise ML minimizer over a candidate set `Sg : Set (CgimGroupState P)`. -/
def IsGroupMLMinimizer (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (Rg : Matrix (Fin Nr) (Fin P) ℂ) (Sg : Set (CgimGroupState P))
    (ug : CgimGroupState P) : Prop :=
  ug ∈ Sg ∧ ∀ ug' ∈ Sg, groupMLObjective G h Rg ug ≤ groupMLObjective G h Rg ug'

/-- Definitional unfolding of `IsGroupMLMinimizer`. -/
theorem isGroupMLMinimizer_def (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (Rg : Matrix (Fin Nr) (Fin P) ℂ) (Sg : Set (CgimGroupState P))
    (ug : CgimGroupState P) :
    IsGroupMLMinimizer G h Rg Sg ug ↔
      ug ∈ Sg ∧ ∀ ug' ∈ Sg, groupMLObjective G h Rg ug ≤ groupMLObjective G h Rg ug' := by rfl

/-- Unique joint block-wise ML minimizer over `S : Fin G → Set (CgimGroupState P)`. -/
def IsUniqueJointMLMinimizer {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (S : Fin G → Set (CgimGroupState P)) (u : Fin G → CgimGroupState P) : Prop :=
  (∀ g : Fin G, u g ∈ S g) ∧
    ∀ u' : Fin G → CgimGroupState P, (∀ g : Fin G, u' g ∈ S g) → u' ≠ u →
      jointMLObjective h C Y u < jointMLObjective h C Y u'

/-- Definitional unfolding of `IsUniqueJointMLMinimizer`. -/
theorem isUniqueJointMLMinimizer_def {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (S : Fin G → Set (CgimGroupState P)) (u : Fin G → CgimGroupState P) :
    IsUniqueJointMLMinimizer h C Y S u ↔
      (∀ g : Fin G, u g ∈ S g) ∧
        ∀ u' : Fin G → CgimGroupState P, (∀ g : Fin G, u' g ∈ S g) → u' ≠ u →
          jointMLObjective h C Y u < jointMLObjective h C Y u' :=
  Iff.rfl

/-- Unique group-wise ML minimizer over `Sg : Set (CgimGroupState P)`. -/
def IsUniqueGroupMLMinimizer (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (Rg : Matrix (Fin Nr) (Fin P) ℂ) (Sg : Set (CgimGroupState P))
    (ug : CgimGroupState P) : Prop :=
  ug ∈ Sg ∧ ∀ ug' ∈ Sg, ug' ≠ ug → groupMLObjective G h Rg ug < groupMLObjective G h Rg ug'

/-- Definitional unfolding of `IsUniqueGroupMLMinimizer`. -/
theorem isUniqueGroupMLMinimizer_def (G : ℕ) {Nr P : ℕ} (h : Fin Nr → ℂ)
    (Rg : Matrix (Fin Nr) (Fin P) ℂ) (Sg : Set (CgimGroupState P))
    (ug : CgimGroupState P) :
    IsUniqueGroupMLMinimizer G h Rg Sg ug ↔
      ug ∈ Sg ∧ ∀ ug' ∈ Sg, ug' ≠ ug → groupMLObjective G h Rg ug < groupMLObjective G h Rg ug' :=
  by rfl

private theorem jointMLObjective_sub_update_eq {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (Y : Matrix (Fin Nr) (Fin L) ℂ) (u : Fin G → CgimGroupState P)
    (g : Fin G) (ug' : CgimGroupState P) :
    jointMLObjective h C Y u - jointMLObjective h C Y (Function.update u g ug') =
      groupMLObjective G h (despreadGroup Y (C g)) (u g) -
        groupMLObjective G h (despreadGroup Y (C g)) ug' := by
  simp only [jointMLObjective_eq_unused_add_sum_groupMLObjective hC]
  have hsub :
      (∑ g' : Fin G, groupMLObjective G h (despreadGroup Y (C g')) (u g')) -
        (∑ g' : Fin G,
          groupMLObjective G h (despreadGroup Y (C g')) (Function.update u g ug' g')) =
      ∑ g' : Fin G,
        (groupMLObjective G h (despreadGroup Y (C g')) (u g') -
          groupMLObjective G h (despreadGroup Y (C g')) (Function.update u g ug' g')) := by
    rw [Finset.sum_sub_distrib]
  have hsingle :
      (∑ g' : Fin G,
        (groupMLObjective G h (despreadGroup Y (C g')) (u g') -
          groupMLObjective G h (despreadGroup Y (C g')) (Function.update u g ug' g'))) =
      groupMLObjective G h (despreadGroup Y (C g)) (u g) -
        groupMLObjective G h (despreadGroup Y (C g)) ug' := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hgg'; simp [hgg']
    · intro hg; exact absurd (Finset.mem_univ g) hg
  linarith

/-- **Proposition 1 (`eq:joint_group_ml_equivalence`)**: under an orthonormal spreading-code bank,
a tuple `u` minimizes the joint block-wise ML objective if and only if each `u g` minimizes the
corresponding group-wise ML objective after despreading. -/
theorem isJointMLMinimizer_iff_forall_isGroupMLMinimizer {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (S : Fin G → Set (CgimGroupState P)) (u : Fin G → CgimGroupState P) :
    IsJointMLMinimizer h C Y S u ↔
      ∀ g : Fin G, IsGroupMLMinimizer G h (despreadGroup Y (C g)) (S g) (u g) := by
  constructor
  · rintro ⟨hu, hmin⟩ g
    refine ⟨hu g, fun ug' hug' ↦ ?_⟩
    have hu' : ∀ g' : Fin G, Function.update u g ug' g' ∈ S g' := fun g' ↦ by
      by_cases hgg' : g' = g
      · subst hgg'; simpa using hug'
      · simpa [hgg'] using hu g'
    have hle := hmin (Function.update u g ug') hu'
    have hdiff := jointMLObjective_sub_update_eq hC h Y u g ug'
    linarith
  · intro hall
    refine ⟨fun g ↦ (hall g).1, fun u' hu' ↦ ?_⟩
    simp only [jointMLObjective_eq_unused_add_sum_groupMLObjective hC, add_le_add_iff_left]
    exact Finset.sum_le_sum fun g _ ↦ (hall g).2 (u' g) (hu' g)

/-- **Proposition 1 (uniqueness)**: `u` is the unique joint block-wise ML minimizer if and only
if each `u g` is the unique group-wise ML minimizer. -/
theorem isUniqueJointMLMinimizer_iff_forall_isUniqueGroupMLMinimizer {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (S : Fin G → Set (CgimGroupState P)) (u : Fin G → CgimGroupState P) :
    IsUniqueJointMLMinimizer h C Y S u ↔
      ∀ g : Fin G, IsUniqueGroupMLMinimizer G h (despreadGroup Y (C g)) (S g) (u g) := by
  constructor
  · rintro ⟨hu, huniq⟩ g
    refine ⟨hu g, fun ug' hug' hne ↦ ?_⟩
    have hu' : ∀ g' : Fin G, Function.update u g ug' g' ∈ S g' := fun g' ↦ by
      by_cases hgg' : g' = g
      · subst hgg'; simpa using hug'
      · simpa [hgg'] using hu g'
    have hne_u : Function.update u g ug' ≠ u := fun heq ↦ hne (by simpa using congrFun heq g)
    have hlt := huniq (Function.update u g ug') hu' hne_u
    have hdiff := jointMLObjective_sub_update_eq hC h Y u g ug'
    linarith
  · intro hall
    refine ⟨fun g ↦ (hall g).1, fun u' hu' hne ↦ ?_⟩
    simp only [jointMLObjective_eq_unused_add_sum_groupMLObjective hC, add_lt_add_iff_left]
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hne
    refine Finset.sum_lt_sum (fun g _ ↦ ?_)
      ⟨g₀, Finset.mem_univ g₀, (hall g₀).2 (u' g₀) (hu' g₀) hg₀⟩
    by_cases hgg₀ : u' g = u g
    · rw [hgg₀]
    · exact le_of_lt ((hall g).2 (u' g) (hu' g) hgg₀)

/-! ### Expanded Separable Group ML Metric -/

/-- Matched-filter output `z_{g,p} = hᴴ r_{g,p} = ∑_r h_r^* R_g(r, p)` for code index `p`. -/
def matchedFilterOutput {Nr P : ℕ} (h : Fin Nr → ℂ) (Rg : Matrix (Fin Nr) (Fin P) ℂ)
    (p : Fin P) : ℂ :=
  ∑ r : Fin Nr, star (h r) * Rg r p

/-- Definitional formula for `matchedFilterOutput`. -/
theorem matchedFilterOutput_def {Nr P : ℕ} (h : Fin Nr → ℂ) (Rg : Matrix (Fin Nr) (Fin P) ℂ)
    (p : Fin P) :
    matchedFilterOutput h Rg p = ∑ r : Fin Nr, star (h r) * Rg r p := by rfl

/-- Entrywise evaluation of `matchedFilterOutput`. -/
@[simp]
theorem matchedFilterOutput_apply {Nr P : ℕ} (h : Fin Nr → ℂ) (Rg : Matrix (Fin Nr) (Fin P) ℂ)
    (p : Fin P) :
    matchedFilterOutput h Rg p = ∑ r : Fin Nr, star (h r) * Rg r p := by rfl

/-- Single-branch ML decision metric `-(2 / √G) a y_p + (H / G) a^2`. -/
def branchMLMetric {P : ℕ} (H : ℝ) (G : ℕ) (y : Fin P → ℝ) (p : Fin P) (a : ℝ) : ℝ :=
  -(2 / Real.sqrt G) * a * y p + (H / G) * a ^ 2

/-- Definitional formula for `branchMLMetric`. -/
theorem branchMLMetric_def {P : ℕ} (H : ℝ) (G : ℕ) (y : Fin P → ℝ) (p : Fin P) (a : ℝ) :
    branchMLMetric H G y p a = -(2 / Real.sqrt G) * a * y p + (H / G) * a ^ 2 := by rfl

/-- Evaluation of `branchMLMetric`. -/
@[simp]
theorem branchMLMetric_apply {P : ℕ} (H : ℝ) (G : ℕ) (y : Fin P → ℝ) (p : Fin P) (a : ℝ) :
    branchMLMetric H G y p a = -(2 / Real.sqrt G) * a * y p + (H / G) * a ^ 2 := by rfl

/-- Expanded group-wise ML metric `D_g(u)` decomposed into independent in-phase and quadrature
branch metrics. -/
def expandedGroupMetric {P : ℕ} (H : ℝ) (G : ℕ) (z : Fin P → ℂ) (u : CgimGroupState P) : ℝ :=
  branchMLMetric H G (fun p ↦ (z p).re) u.pI u.aI +
    branchMLMetric H G (fun p ↦ (z p).im) u.pQ u.aQ

/-- Definitional formula for `expandedGroupMetric`. -/
theorem expandedGroupMetric_def {P : ℕ} (H : ℝ) (G : ℕ) (z : Fin P → ℂ)
    (u : CgimGroupState P) :
    expandedGroupMetric H G z u =
      branchMLMetric H G (fun p ↦ (z p).re) u.pI u.aI +
        branchMLMetric H G (fun p ↦ (z p).im) u.pQ u.aQ := by rfl

/-- Evaluation of `expandedGroupMetric`. -/
@[simp]
theorem expandedGroupMetric_apply {P : ℕ} (H : ℝ) (G : ℕ) (z : Fin P → ℂ)
    (u : CgimGroupState P) :
    expandedGroupMetric H G z u =
      branchMLMetric H G (fun p ↦ (z p).re) u.pI u.aI +
        branchMLMetric H G (fun p ↦ (z p).im) u.pQ u.aQ := by rfl

/-- Combined form `-(2 / √G) (a_I Re(z_{p_I}) + a_Q Im(z_{p_Q})) + H |s|^2 / G` of
`expandedGroupMetric`. -/
theorem expandedGroupMetric_eq_combined {P : ℕ} (H : ℝ) (G : ℕ) (z : Fin P → ℂ)
    (u : CgimGroupState P) :
    expandedGroupMetric H G z u =
      -(2 / Real.sqrt G) * (u.aI * (z u.pI).re + u.aQ * (z u.pQ).im) +
        H * Complex.normSq (qamSymbol u) / G := by
  simp only [expandedGroupMetric_apply, branchMLMetric_apply, normSq_qamSymbol u]; ring

private theorem sum_normSq_stdBasis_combo {P : ℕ} (pI pQ : Fin P) (aI aQ : ℝ) :
    (∑ p : Fin P,
      Complex.normSq
        ((aI : ℂ) * stdBasisVec P pI p + Complex.I * (aQ : ℂ) * stdBasisVec P pQ p)) =
      aI ^ 2 + aQ ^ 2 := by
  by_cases hp : pI = pQ
  · subst hp
    rw [Finset.sum_eq_single pI]
    · simp [Complex.normSq_apply, sq]
    · intro p _ hpp; simp [hpp]
    · intro hpI; exact absurd (Finset.mem_univ pI) hpI
  · have hpair :
        (∑ p : Fin P,
          Complex.normSq
            ((aI : ℂ) * stdBasisVec P pI p + Complex.I * (aQ : ℂ) * stdBasisVec P pQ p)) =
          Complex.normSq
              ((aI : ℂ) * stdBasisVec P pI pI + Complex.I * (aQ : ℂ) * stdBasisVec P pQ pI) +
            Complex.normSq
              ((aI : ℂ) * stdBasisVec P pI pQ + Complex.I * (aQ : ℂ) * stdBasisVec P pQ pQ) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({pI, pQ} : Finset (Fin P)))]
      · rw [Finset.sum_pair hp]
      · intro p _ hpnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
        simp [hpnot.1, hpnot.2]
    rw [hpair]; simp [hp, Ne.symm hp, Complex.normSq_apply, sq]

/-- **Expanded group ML metric (`eq:expanded_metric`)**: separating the candidate-independent
energy `‖R_g‖_F²` reduces `‖R_g - \overline{R}_g(u)‖_F²` to `expandedGroupMetric`. -/
theorem groupMLObjective_eq_norm_sq_add_expandedGroupMetric (G : ℕ) {Nr P : ℕ} (hG : 0 < G)
    (h : Fin Nr → ℂ) (Rg : Matrix (Fin Nr) (Fin P) ℂ) (u : CgimGroupState P) :
    groupMLObjective G h Rg u =
      ‖Rg‖ ^ 2 +
        expandedGroupMetric (∑ r : Fin Nr, ‖h r‖ ^ 2) G (matchedFilterOutput h Rg) u := by
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hsqrt_pos : 0 < Real.sqrt G := Real.sqrt_pos.mpr hGpos
  have hcross_term : ∀ (r : Fin Nr) (p : Fin P),
      (2 : ℝ) * (Rg r p * star (noiselessDespreadResponse G h u.pI u.pQ u.aI u.aQ r p)).re =
        (2 / Real.sqrt G) *
          (u.aI * (if p = u.pI then (1 : ℝ) else 0) * (star (h r) * Rg r p).re +
            u.aQ * (if p = u.pQ then (1 : ℝ) else 0) * (star (h r) * Rg r p).im) := by
    intro r p
    have h1 :
        Rg r p * star (noiselessDespreadResponse G h u.pI u.pQ u.aI u.aQ r p) =
          ((star (h r) * Rg r p) *
            ((u.aI : ℂ) * (if p = u.pI then (1 : ℂ) else 0) -
              Complex.I * (u.aQ : ℂ) * (if p = u.pQ then (1 : ℂ) else 0))) /
            (Real.sqrt G : ℂ) := by
      simp only [noiselessDespreadResponse_apply, stdBasisVec_apply, star_div₀, star_mul,
        star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      split_ifs <;> simp <;> ring
    rw [h1, Complex.div_ofReal_re]
    split_ifs <;> simp <;> ring
  have hcross :
      (∑ r : Fin Nr, ∑ p : Fin P,
        (2 : ℝ) * (Rg r p * star (noiselessDespreadResponse G h u.pI u.pQ u.aI u.aQ r p)).re) =
      (2 / Real.sqrt G) *
        (u.aI * (matchedFilterOutput h Rg u.pI).re +
          u.aQ * (matchedFilterOutput h Rg u.pQ).im) := by
    rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ hcross_term r p]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← mul_add]
    have hI :
        (∑ r : Fin Nr, ∑ p : Fin P,
          u.aI * (if p = u.pI then (1 : ℝ) else 0) * (star (h r) * Rg r p).re) =
          u.aI * (matchedFilterOutput h Rg u.pI).re := by
      rw [Finset.sum_comm, Finset.sum_eq_single u.pI]
      · simp [matchedFilterOutput_apply, Complex.re_sum, Finset.mul_sum]
      · intro p _ hpp; simp [hpp]
      · intro hpI; exact absurd (Finset.mem_univ u.pI) hpI
    have hQ :
        (∑ r : Fin Nr, ∑ p : Fin P,
          u.aQ * (if p = u.pQ then (1 : ℝ) else 0) * (star (h r) * Rg r p).im) =
          u.aQ * (matchedFilterOutput h Rg u.pQ).im := by
      rw [Finset.sum_comm, Finset.sum_eq_single u.pQ]
      · simp [matchedFilterOutput_apply, Complex.im_sum, Finset.mul_sum]
      · intro p _ hpp; simp [hpp]
      · intro hpQ; exact absurd (Finset.mem_univ u.pQ) hpQ
    rw [hI, hQ]; ring
  have hquad :
      (∑ r : Fin Nr, ∑ p : Fin P,
        Complex.normSq (noiselessDespreadResponse G h u.pI u.pQ u.aI u.aQ r p)) =
      (∑ r : Fin Nr, ‖h r‖ ^ 2) * Complex.normSq (qamSymbol u) / G := by
    have hterm : ∀ (r : Fin Nr) (p : Fin P),
        Complex.normSq (noiselessDespreadResponse G h u.pI u.pQ u.aI u.aQ r p) =
          (‖h r‖ ^ 2 / G) *
            Complex.normSq
              ((u.aI : ℂ) * stdBasisVec P u.pI p +
                Complex.I * (u.aQ : ℂ) * stdBasisVec P u.pQ p) := by
      intro r p
      simp only [noiselessDespreadResponse_apply, map_mul, map_div₀, Complex.normSq_eq_norm_sq,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos, Real.sq_sqrt hGpos.le]
    simp_rw [hterm, ← Finset.mul_sum, sum_normSq_stdBasis_combo]
    rw [← Finset.sum_mul, ← normSq_qamSymbol u]
    have hdiv : (∑ r : Fin Nr, ‖h r‖ ^ 2 / (G : ℝ)) = (∑ r : Fin Nr, ‖h r‖ ^ 2) / G := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv]; ring
  rw [groupMLObjective_def, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq, expandedGroupMetric_eq_combined]
  have hnorm_sub :
      (∑ r : Fin Nr, ∑ p : Fin P,
        Complex.normSq ((Rg - noiselessDespreadResponse G h u.pI u.pQ u.aI u.aQ) r p)) =
      (∑ r : Fin Nr, ∑ p : Fin P, Complex.normSq (Rg r p)) +
        (∑ r : Fin Nr, ∑ p : Fin P,
          Complex.normSq (noiselessDespreadResponse G h u.pI u.pQ u.aI u.aQ r p)) -
        (∑ r : Fin Nr, ∑ p : Fin P,
          2 * (Rg r p * star (noiselessDespreadResponse G h u.pI u.pQ u.aI u.aQ r p)).re) := by
    simp_rw [Matrix.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rfl
  rw [hnorm_sub, hcross, hquad]; ring

/-- Inequality comparison for `groupMLObjective` reduces directly to `expandedGroupMetric`. -/
theorem groupMLObjective_le_iff_expandedGroupMetric_le (G : ℕ) {Nr P : ℕ} (hG : 0 < G)
    (h : Fin Nr → ℂ) (Rg : Matrix (Fin Nr) (Fin P) ℂ) (u u' : CgimGroupState P) :
    groupMLObjective G h Rg u ≤ groupMLObjective G h Rg u' ↔
      expandedGroupMetric (∑ r : Fin Nr, ‖h r‖ ^ 2) G (matchedFilterOutput h Rg) u ≤
        expandedGroupMetric (∑ r : Fin Nr, ‖h r‖ ^ 2) G (matchedFilterOutput h Rg) u' := by
  simp only [groupMLObjective_eq_norm_sq_add_expandedGroupMetric G hG h Rg,
    add_le_add_iff_left]

/-- Strict inequality comparison for `groupMLObjective` reduces directly to
`expandedGroupMetric`. -/
theorem groupMLObjective_lt_iff_expandedGroupMetric_lt (G : ℕ) {Nr P : ℕ} (hG : 0 < G)
    (h : Fin Nr → ℂ) (Rg : Matrix (Fin Nr) (Fin P) ℂ) (u u' : CgimGroupState P) :
    groupMLObjective G h Rg u < groupMLObjective G h Rg u' ↔
      expandedGroupMetric (∑ r : Fin Nr, ‖h r‖ ^ 2) G (matchedFilterOutput h Rg) u <
        expandedGroupMetric (∑ r : Fin Nr, ‖h r‖ ^ 2) G (matchedFilterOutput h Rg) u' := by
  simp only [groupMLObjective_eq_norm_sq_add_expandedGroupMetric G hG h Rg,
    add_lt_add_iff_left]

end Papers.arxiv_2608_24642

attribute [nolint defsWithUnderscore]
  Papers.arxiv_2608_24642.despreadGroup Papers.arxiv_2608_24642.stdBasisVec
  Papers.arxiv_2608_24642.noiselessBlockResponse Papers.arxiv_2608_24642.noiselessDespreadResponse
  Papers.arxiv_2608_24642.codeGroupProjector Papers.arxiv_2608_24642.unusedSubspaceProjector
  Papers.arxiv_2608_24642.groupMLObjective Papers.arxiv_2608_24642.jointMLObjective
  Papers.arxiv_2608_24642.IsGroupMLMinimizer Papers.arxiv_2608_24642.IsUniqueGroupMLMinimizer
  Papers.arxiv_2608_24642.IsJointMLMinimizer Papers.arxiv_2608_24642.IsUniqueJointMLMinimizer
  Papers.arxiv_2608_24642.matchedFilterOutput Papers.arxiv_2608_24642.branchMLMetric
  Papers.arxiv_2608_24642.expandedGroupMetric
