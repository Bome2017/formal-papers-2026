module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Marta Reboiro, "Bounded
   Dyson maps and cavity-driven transitions in a time-dependent non-Hermitian spin-boson model",
   arXiv:2605.20019 (v2), https://arxiv.org/abs/2605.20019v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20019.Defs
public import Papers.arxiv_2605_20019.NonSqueezeSpectrum
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Cavity-Driven Perturbation Theory and Conserved $\mathbb{Z}_2$ Parity

Formalizes Sections 5.1 and 6.1--6.2 of `MovingBoundRev.tex` under standard Lean axioms:
conserved $\mathbb{Z}_2$ parity $\Pi = e^{i\pi(Q + 1/2)} = (-1)^N 2S_0$ and invariant parity
chains for the cavity Hamiltonian $h_{\mathrm{cav}}(t) = h_0(t) + V_\chi(t)$ with
$V_\chi(t) = i\frac{\chi(t)}{2}(b^{\dagger 2} - b^2)$, $Q$-symmetry breaking
$[Q, h_{\mathrm{cav}}(t)] = i\chi(t)(b^{\dagger 2} + b^2)$, the dressed-state phase convention,
real dressed coefficients $u_n^\sigma, v_n^\sigma$, transition amplitudes $B_n^{\tau\sigma},
C_n^{\tau\sigma}$, exact matrix elements of $V_\chi$, vanishing first-order shifts, and the
second-order instantaneous energy shift including the $n = 1$ vacuum channel.
-/

public section

namespace Papers.arxiv_2605_20019

open MeasureTheory
open scoped InnerProductSpace SchwartzMap TensorProduct Matrix

/-! ## 1. Conserved $\mathbb{Z}_2$ Parity Operator, Cavity Hamiltonian, and $Q$-Breaking -/

section ParityAndCavity

private noncomputable def bosonParityCLM : BosonSchwartz →L[ℂ] BosonSchwartz :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

private lemma bosonParityCLM_inv (f : BosonSchwartz) : bosonParityCLM (bosonParityCLM f) = f := by
  ext x; simp [bosonParityCLM]

/-- Bosonic spatial parity $\Pi_b f(x) = f(-x)$ on `BosonSchwartz`. -/
noncomputable def bosonParitySchwartz : BosonSchwartz ≃L[ℂ] BosonSchwartz where
  toLinearEquiv :=
    { toFun := bosonParityCLM, invFun := bosonParityCLM,
      map_add' := map_add bosonParityCLM, map_smul' := map_smul bosonParityCLM,
      left_inv := bosonParityCLM_inv, right_inv := bosonParityCLM_inv }
  continuous_toFun := bosonParityCLM.continuous
  continuous_invFun := bosonParityCLM.continuous

theorem bosonParitySchwartz_toContinuousLinearMap :
    (bosonParitySchwartz : BosonSchwartz →L[ℂ] BosonSchwartz) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) := by rfl

@[simp] theorem bosonParitySchwartz_apply (f : BosonSchwartz) (x : ℝ) :
    bosonParitySchwartz f x = f (-x) := by simp [bosonParitySchwartz, bosonParityCLM]

@[simp] theorem bosonParitySchwartz_involutive (f : BosonSchwartz) :
    bosonParitySchwartz (bosonParitySchwartz f) = f := bosonParityCLM_inv f

theorem bosonParitySchwartz_symm : bosonParitySchwartz.symm = bosonParitySchwartz := by
  ext f x; rfl

/-- Unitary bosonic spatial parity on `BosonSpace`. -/
noncomputable def bosonParityLp : BosonSpace ≃ₗᵢ[ℂ] BosonSpace :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Filter.Eventually.of_forall neg_neg)

theorem bosonParityLp_def : bosonParityLp =
    Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure ℝ))
      (Measure.measurePreserving_neg (volume : Measure ℝ))
      (Filter.Eventually.of_forall neg_neg) := by rfl

theorem bosonParityLp_apply (f : BosonSpace) : bosonParityLp f =
    Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure ℝ))
      (Measure.measurePreserving_neg (volume : Measure ℝ))
      (Filter.Eventually.of_forall neg_neg) f := by rfl

/-- Compatibility of `bosonParitySchwartz` with the $L^2$ embedding. -/
@[simp] theorem bosonParitySchwartz_toLp (f : BosonSchwartz) :
    (bosonParitySchwartz f).toLp 2 volume = bosonParityLp (f.toLp 2 volume) := by
  apply Lp.ext
  have hq := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hlp := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Filter.Eventually.of_forall neg_neg) (f.toLp 2 volume)
  filter_upwards [(bosonParitySchwartz f).coeFn_toLp 2 volume, hlp,
    hq.ae_eq_comp (f.coeFn_toLp 2 volume)] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h2 h3
  rw [h1, bosonParityLp_apply, h2, bosonParitySchwartz_apply, h3]

/-- Parity of complex Hermite Schwartz functions: `Π_b ψ_n = (-1)^n ψ_n`. -/
@[simp] theorem bosonParitySchwartz_hermiteSchwartzComplex (n : ℕ) :
    bosonParitySchwartz (hermiteSchwartzComplex n) = (-1 : ℂ) ^ n • hermiteSchwartzComplex n := by
  ext x; simp only [bosonParitySchwartz_apply, smul_apply, hermiteSchwartzComplex_apply,
    TauCeti.hermiteFunction_neg, smul_eq_mul]; push_cast; rfl

/-- Spin-$1/2$ parity operator `2 S_0` mapping `|↑⟩ ↦ |↑⟩` and `|↓⟩ ↦ -|↓⟩`. -/
noncomputable def spinParityOp : SpinHalf →L[ℂ] SpinHalf := (2 : ℂ) • spinHalfS0

theorem spinParityOp_def : spinParityOp = (2 : ℂ) • spinHalfS0 := by rfl

@[simp] theorem spinParityOp_spinUp : spinParityOp spinUp = spinUp := by
  rw [spinParityOp_def, smul_apply, spinHalfS0_spinUp, smul_smul]; norm_num

@[simp] theorem spinParityOp_spinDown : spinParityOp spinDown = -spinDown := by
  rw [spinParityOp_def, smul_apply, spinHalfS0_spinDown, smul_neg, smul_smul]; norm_num

private lemma spinHalf_clm_ext {A B : SpinHalf →L[ℂ] SpinHalf}
    (h0 : A spinUp = B spinUp) (h1 : A spinDown = B spinDown) : A = B := by
  ext x i; rw [spinHalf_eq_add x]; simp [h0, h1]

theorem spinParityOp_comp_spinParityOp :
    spinParityOp ∘L spinParityOp = ContinuousLinearMap.id ℂ SpinHalf := by
  apply spinHalf_clm_ext <;> simp

/-- Conserved $\mathbb{Z}_2$ parity $\Pi = e^{i\pi (Q + 1/2)} = (-1)^N 2 S_0$ on
`SpinBosonSchwartz SpinHalf`. -/
noncomputable def parityOp : SpinBosonSchwartz SpinHalf →ₗ[ℂ] SpinBosonSchwartz SpinHalf :=
  sbOp spinParityOp bosonParitySchwartz.toContinuousLinearMap

theorem parityOp_def :
    parityOp = sbOp spinParityOp bosonParitySchwartz.toContinuousLinearMap := by rfl

@[simp] theorem parityOp_tmul (s : SpinHalf) (f : BosonSchwartz) :
    parityOp (s ⊗ₜ[ℂ] f) = spinParityOp s ⊗ₜ[ℂ] bosonParitySchwartz f := by
  rw [parityOp_def, sbOp_tmul]; rfl

@[simp] theorem parityOp_ketUpSchwartz (n : ℕ) :
    parityOp (ketUpSchwartz n) = (-1 : ℂ) ^ n • ketUpSchwartz n := by
  rw [ketUpSchwartz_def, parityOp_tmul, spinParityOp_spinUp,
    bosonParitySchwartz_hermiteSchwartzComplex, TensorProduct.tmul_smul]

/-- The isolated vacuum state `|↑, 0⟩` has positive parity `+1`. -/
theorem parityOp_ketUpSchwartz_zero :
    parityOp (ketUpSchwartz 0) = ketUpSchwartz 0 := by
  rw [parityOp_ketUpSchwartz, pow_zero, one_smul]

@[simp] theorem parityOp_ketDownSchwartz (n : ℕ) :
    parityOp (ketDownSchwartz n) = (-1 : ℂ) ^ (n + 1) • ketDownSchwartz n := by
  rw [ketDownSchwartz_def, parityOp_tmul, spinParityOp_spinDown,
    bosonParitySchwartz_hermiteSchwartzComplex, TensorProduct.neg_tmul, TensorProduct.tmul_smul,
    ← neg_smul, pow_succ', neg_one_mul]

/-- Parity eigenvalue of every dressed state `|ψ_n^σ⟩`: `Π |ψ_n^σ⟩ = (-1)^{n + 1} |ψ_n^σ⟩`. -/
@[simp] theorem parityOp_dressedKetSchwartz (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    parityOp (dressedKetSchwartz n σ af ab g) =
      (-1 : ℂ) ^ (n + 1) • dressedKetSchwartz n σ af ab g := by
  cases σ <;>
    simp only [dressedKetSchwartz_true, dressedKetSchwartz_false, map_add, map_smul,
      parityOp_ketDownSchwartz, parityOp_ketUpSchwartz, smul_add, smul_comm _ ((-1 : ℂ) ^ (n + 1))]

theorem parityOp_comp_parityOp : parityOp.comp parityOp = LinearMap.id := by
  apply TensorProduct.ext'; intro s f
  have hs : spinParityOp (spinParityOp s) = s :=
    DFunLike.congr_fun spinParityOp_comp_spinParityOp s
  simp only [LinearMap.comp_apply, LinearMap.id_apply, parityOp_tmul, hs,
    bosonParitySchwartz_involutive]

private lemma bosonParity_comp_posOp : bosonParitySchwartz.toContinuousLinearMap ∘L bosonPosOp =
    -(bosonPosOp ∘L bosonParitySchwartz.toContinuousLinearMap) := by
  ext f x; simp [bosonPosOp_apply_apply]

private lemma bosonParity_comp_deriv :
    bosonParitySchwartz.toContinuousLinearMap ∘L SchwartzMap.derivCLM ℂ ℂ =
      -(SchwartzMap.derivCLM ℂ ℂ ∘L bosonParitySchwartz.toContinuousLinearMap) := by
  ext f x
  have hd : HasDerivAt (fun y : ℝ ↦ f (-y)) (-deriv f (-x)) x := by
    simpa [Function.comp_def] using (f.hasDerivAt (-x)).scomp x (hasDerivAt_id x).neg
  simp [show ⇑(bosonParitySchwartz f) = fun y : ℝ ↦ f (-y) from
    funext (bosonParitySchwartz_apply f), hd.deriv]

private lemma bosonParity_comp_annihilOp :
    bosonParitySchwartz.toContinuousLinearMap ∘L bosonAnnihilOp =
      -(bosonAnnihilOp ∘L bosonParitySchwartz.toContinuousLinearMap) := by
  rw [bosonAnnihilOp_def]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, bosonParity_comp_posOp,
    bosonParity_comp_deriv]; module

private lemma bosonParity_comp_createOp :
    bosonParitySchwartz.toContinuousLinearMap ∘L bosonCreateOp =
      -(bosonCreateOp ∘L bosonParitySchwartz.toContinuousLinearMap) := by
  rw [bosonCreateOp_def]; simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, bosonParity_comp_posOp,
    bosonParity_comp_deriv]; module

private lemma bosonParity_comp_numberSchwartz :
    bosonParitySchwartz.toContinuousLinearMap ∘L bosonNumberSchwartz =
      bosonNumberSchwartz ∘L bosonParitySchwartz.toContinuousLinearMap := by
  ext f x
  have h1 := DFunLike.congr_fun bosonParity_comp_createOp (bosonAnnihilOp f)
  have h2 := DFunLike.congr_fun bosonParity_comp_annihilOp f
  simp only [bosonNumberSchwartz_def, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearEquiv.coe_coe] at h1 h2 ⊢
  rw [h1, h2, map_neg]; simp

private lemma bosonParity_comp_sq {T : BosonSchwartz →L[ℂ] BosonSchwartz}
    (hT : bosonParitySchwartz.toContinuousLinearMap ∘L T =
      -(T ∘L bosonParitySchwartz.toContinuousLinearMap)) :
    bosonParitySchwartz.toContinuousLinearMap ∘L (T ∘L T) =
      (T ∘L T) ∘L bosonParitySchwartz.toContinuousLinearMap := by
  ext f x; have h1 := DFunLike.congr_fun hT (T f); have h2 := DFunLike.congr_fun hT f
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearEquiv.coe_coe] at h1 h2 ⊢
  rw [h1, h2, map_neg]; simp

private lemma parityOp_comm_even (A : SpinHalf →L[ℂ] SpinHalf)
    (B : BosonSchwartz →L[ℂ] BosonSchwartz) (hA : spinParityOp ∘L A = A ∘L spinParityOp)
    (hB : bosonParitySchwartz.toContinuousLinearMap ∘L B =
      B ∘L bosonParitySchwartz.toContinuousLinearMap) :
    parityOp.comp (sbOp A B) = (sbOp A B).comp parityOp := by
  rw [parityOp_def, ← sbOp_comp, hA, hB, sbOp_comp]

private lemma parityOp_comm_odd (A : SpinHalf →L[ℂ] SpinHalf)
    (B : BosonSchwartz →L[ℂ] BosonSchwartz) (hA : spinParityOp ∘L A = -(A ∘L spinParityOp))
    (hB : bosonParitySchwartz.toContinuousLinearMap ∘L B =
      -(B ∘L bosonParitySchwartz.toContinuousLinearMap)) :
    parityOp.comp (sbOp A B) = (sbOp A B).comp parityOp := by
  rw [parityOp_def]; apply TensorProduct.ext'; intro s f
  have hs := DFunLike.congr_fun hA s; have hf := DFunLike.congr_fun hB f
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearEquiv.coe_coe] at hs hf
  simp only [LinearMap.comp_apply, sbOp_tmul, ContinuousLinearEquiv.coe_coe, hs, hf,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

private lemma parityOp_comm_bSqSub :
    parityOp.comp (sbOp (.id ℂ SpinHalf)
        (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp)) =
      (sbOp (.id ℂ SpinHalf) (bosonCreateOp.comp bosonCreateOp -
        bosonAnnihilOp.comp bosonAnnihilOp)).comp parityOp :=
  parityOp_comm_even (.id ℂ SpinHalf) _ rfl (by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      bosonParity_comp_sq bosonParity_comp_createOp,
      bosonParity_comp_sq bosonParity_comp_annihilOp])

/-- Parametric cavity driving perturbation $V_\chi(t) = i\frac{\chi}{2}(b^{\dagger 2} - b^2)$
on `SpinBosonSchwartz SpinHalf`. -/
noncomputable def perturbationVchi (χ : ℝ) :
    SpinBosonSchwartz SpinHalf →ₗ[ℂ] SpinBosonSchwartz SpinHalf :=
  sbOp (.id ℂ SpinHalf) ((Complex.I * ((χ / 2 : ℝ) : ℂ)) •
    (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp))

theorem perturbationVchi_def (χ : ℝ) : perturbationVchi χ =
    sbOp (.id ℂ SpinHalf) ((Complex.I * ((χ / 2 : ℝ) : ℂ)) •
      (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp)) := by rfl

theorem perturbationVchi_eq_smul_sbOp (χ : ℝ) : perturbationVchi χ =
    (Complex.I * ((χ / 2 : ℝ) : ℂ)) • sbOp (.id ℂ SpinHalf)
      (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) := by
  rw [perturbationVchi_def, sbOp_smul_right]

@[simp] theorem perturbationVchi_tmul (χ : ℝ) (s : SpinHalf) (f : BosonSchwartz) :
    perturbationVchi χ (s ⊗ₜ[ℂ] f) = (Complex.I * ((χ / 2 : ℝ) : ℂ)) •
      (s ⊗ₜ[ℂ] (bosonCreateOp (bosonCreateOp f) - bosonAnnihilOp (bosonAnnihilOp f))) := by
  rw [perturbationVchi_def, sbOp_tmul, ContinuousLinearMap.id_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, TensorProduct.tmul_smul]

/-- Spin-$1/2$ cavity-driven Hermitian Hamiltonian $h_{\mathrm{cav}}(t) = h_0(t) + V_\chi(t)$. -/
noncomputable def cavityHamHalf (af ab : ℝ) (g : ℂ) (χ : ℝ) :
    SpinBosonSchwartz SpinHalf →ₗ[ℂ] SpinBosonSchwartz SpinHalf :=
  nonSqueezeHamHalf af ab g + perturbationVchi χ

theorem cavityHamHalf_def (af ab : ℝ) (g : ℂ) (χ : ℝ) :
    cavityHamHalf af ab g χ = nonSqueezeHamHalf af ab g + perturbationVchi χ := by rfl

theorem cavityHamHalf_apply (af ab : ℝ) (g : ℂ) (χ : ℝ) (x : SpinBosonSchwartz SpinHalf) :
    cavityHamHalf af ab g χ x = nonSqueezeHamHalf af ab g x + perturbationVchi χ x := by rfl

/-- Formal symmetry of `perturbationVchi χ` inside `SpinHalfBoson`. -/
theorem inner_sbToSpinHalfBoson_perturbationVchi (χ : ℝ) (x y : SpinBosonSchwartz SpinHalf) :
    ⟪sbToSpinHalfBoson x, sbToSpinHalfBoson (perturbationVchi χ y)⟫_ℂ =
      ⟪sbToSpinHalfBoson (perturbationVchi χ x), sbToSpinHalfBoson y⟫_ℂ := by
  have hc2 : ∀ f₁ f₂ : BosonSchwartz,
      ⟪f₁.toLp 2 volume, (bosonCreateOp (bosonCreateOp f₂)).toLp 2 volume⟫_ℂ =
        ⟪(bosonAnnihilOp (bosonAnnihilOp f₁)).toLp 2 volume, f₂.toLp 2 volume⟫_ℂ := fun f₁ f₂ ↦ by
    rw [inner_toLp_bosonCreateOp_eq_annihilOp, inner_toLp_bosonCreateOp_eq_annihilOp]
  have ha2 : ∀ f₁ f₂ : BosonSchwartz,
      ⟪f₁.toLp 2 volume, (bosonAnnihilOp (bosonAnnihilOp f₂)).toLp 2 volume⟫_ℂ =
        ⟪(bosonCreateOp (bosonCreateOp f₁)).toLp 2 volume, f₂.toLp 2 volume⟫_ℂ := fun f₁ f₂ ↦ by
    rw [inner_toLp_bosonAnnihilOp_eq_createOp, inner_toLp_bosonAnnihilOp_eq_createOp]
  have h1 := inner_sbToSpinHalfBoson_sbOp (.id ℂ SpinHalf)
    (bosonAnnihilOp.comp bosonAnnihilOp) (bosonCreateOp.comp bosonCreateOp) hc2 x y
  have h2 := inner_sbToSpinHalfBoson_sbOp (.id ℂ SpinHalf)
    (bosonCreateOp.comp bosonCreateOp) (bosonAnnihilOp.comp bosonAnnihilOp) ha2 x y
  simp only [ContinuousLinearMap.adjoint_id] at h1 h2
  have hsub : sbOp (.id ℂ SpinHalf)
      (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) =
      sbOp (.id ℂ SpinHalf) (bosonCreateOp.comp bosonCreateOp) -
        sbOp (.id ℂ SpinHalf) (bosonAnnihilOp.comp bosonAnnihilOp) := by
    ext s f; simp [TensorProduct.tmul_sub]
  rw [perturbationVchi_eq_smul_sbOp, hsub]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, inner_smul_right,
    inner_smul_left, inner_sub_right, inner_sub_left, h1, h2, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  ring

/-- Formal symmetry of `cavityHamHalf` inside `SpinHalfBoson`. -/
theorem inner_sbToSpinHalfBoson_cavityHamHalf (af ab : ℝ) (g : ℂ) (χ : ℝ)
    (x y : SpinBosonSchwartz SpinHalf) :
    ⟪sbToSpinHalfBoson x, sbToSpinHalfBoson (cavityHamHalf af ab g χ y)⟫_ℂ =
      ⟪sbToSpinHalfBoson (cavityHamHalf af ab g χ x), sbToSpinHalfBoson y⟫_ℂ := by
  rw [cavityHamHalf_apply, cavityHamHalf_apply, map_add, map_add, inner_add_right, inner_add_left,
    inner_sbToSpinHalfBoson_nonSqueezeHamHalf, inner_sbToSpinHalfBoson_perturbationVchi]

/-- Conservation of $\mathbb{Z}_2$ parity for the undriven Hamiltonian `h_0`. -/
theorem parityOp_comp_nonSqueezeHamHalf (af ab : ℝ) (g : ℂ) :
    parityOp.comp (nonSqueezeHamHalf af ab g) = (nonSqueezeHamHalf af ab g).comp parityOp := by
  have hc0 := parityOp_comm_even spinHalfS0 (.id ℂ BosonSchwartz)
    (by apply spinHalf_clm_ext <;> simp) rfl
  have hcN := parityOp_comm_even (.id ℂ SpinHalf) bosonNumberSchwartz rfl
    bosonParity_comp_numberSchwartz
  have hcSp := parityOp_comm_odd spinHalfSp bosonCreateOp
    (by apply spinHalf_clm_ext <;> simp) bosonParity_comp_createOp
  have hcSm := parityOp_comm_odd spinHalfSm bosonAnnihilOp
    (by apply spinHalf_clm_ext <;> simp) bosonParity_comp_annihilOp
  rw [nonSqueezeHamHalf_def, nonSqueezeHam_def]
  simp only [spinHalfSu2_s0, spinHalfSu2_sp, spinHalfSu2_sm, LinearMap.comp_add,
    LinearMap.comp_smul, LinearMap.add_comp, LinearMap.smul_comp, hc0, hcN, hcSp, hcSm]

/-- Conservation of $\mathbb{Z}_2$ parity for the parametric cavity drive `V_χ`. -/
theorem parityOp_comp_perturbationVchi (χ : ℝ) :
    parityOp.comp (perturbationVchi χ) = (perturbationVchi χ).comp parityOp := by
  rw [perturbationVchi_eq_smul_sbOp]
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, parityOp_comm_bSqSub]

/-- Conservation of $\mathbb{Z}_2$ parity for the cavity Hamiltonian `h_cav`: `[Π, h_cav] = 0`. -/
theorem parityOp_comp_cavityHamHalf (af ab : ℝ) (g : ℂ) (χ : ℝ) :
    parityOp.comp (cavityHamHalf af ab g χ) = (cavityHamHalf af ab g χ).comp parityOp := by
  rw [cavityHamHalf_def, LinearMap.comp_add, LinearMap.add_comp,
    parityOp_comp_nonSqueezeHamHalf, parityOp_comp_perturbationVchi]

/-- General parity eigenspace invariance under `h_cav`: if `Π x = c • x`, then
`Π (h_cav x) = c • (h_cav x)`. -/
theorem cavityHamHalf_parity_invariant (af ab : ℝ) (g : ℂ) (χ : ℝ) (c : ℂ)
    {x : SpinBosonSchwartz SpinHalf} (hx : parityOp x = c • x) :
    parityOp (cavityHamHalf af ab g χ x) = c • cavityHamHalf af ab g χ x := by
  have h := DFunLike.congr_fun (parityOp_comp_cavityHamHalf af ab g χ) x
  simp only [LinearMap.comp_apply] at h
  rw [h, hx, map_smul]

/-- Invariance of the positive (`+1`) parity chain `span{|↑, 0⟩} ⊕ H_1 ⊕ H_3 ⊕ ⋯` under
`h_cav`. -/
theorem cavityHamHalf_even_parity_invariant (af ab : ℝ) (g : ℂ) (χ : ℝ)
    {x : SpinBosonSchwartz SpinHalf} (hx : parityOp x = x) :
    parityOp (cavityHamHalf af ab g χ x) = cavityHamHalf af ab g χ x := by
  simpa using cavityHamHalf_parity_invariant af ab g χ 1 (by simpa using hx)

/-- Invariance of the negative (`-1`) parity chain `H_0 ⊕ H_2 ⊕ H_4 ⊕ ⋯` under `h_cav`. -/
theorem cavityHamHalf_odd_parity_invariant (af ab : ℝ) (g : ℂ) (χ : ℝ)
    {x : SpinBosonSchwartz SpinHalf} (hx : parityOp x = -x) :
    parityOp (cavityHamHalf af ab g χ x) = -cavityHamHalf af ab g χ x := by
  simpa using cavityHamHalf_parity_invariant af ab g χ (-1) (by simpa using hx)

/-- Even-indexed dressed sectors `H_{2k}` belong to the `-1` parity chain and are preserved by
`h_cav`. -/
theorem parityOp_cavityHamHalf_dressedKet_even (k : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) (χ : ℝ) :
    parityOp (cavityHamHalf af ab g χ (dressedKetSchwartz (2 * k) σ af ab g)) =
      -cavityHamHalf af ab g χ (dressedKetSchwartz (2 * k) σ af ab g) := by
  apply cavityHamHalf_odd_parity_invariant
  rw [parityOp_dressedKetSchwartz, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul]

/-- Odd-indexed dressed sectors `H_{2k+1}` and `|↑, 0⟩` belong to the `+1` parity chain and are
preserved by `h_cav`. -/
theorem parityOp_cavityHamHalf_dressedKet_odd_and_vac (k : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ)
    (χ : ℝ) :
    parityOp (cavityHamHalf af ab g χ (dressedKetSchwartz (2 * k + 1) σ af ab g)) =
        cavityHamHalf af ab g χ (dressedKetSchwartz (2 * k + 1) σ af ab g) ∧
      parityOp (cavityHamHalf af ab g χ (ketUpSchwartz 0)) =
        cavityHamHalf af ab g χ (ketUpSchwartz 0) := by
  refine ⟨cavityHamHalf_even_parity_invariant af ab g χ ?_,
    cavityHamHalf_even_parity_invariant af ab g χ parityOp_ketUpSchwartz_zero⟩
  rw [parityOp_dressedKetSchwartz, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul,
    neg_one_sq, one_pow, one_smul]

private lemma bosonNumber_comp_createSq (f : BosonSchwartz) :
    bosonNumberSchwartz (bosonCreateOp (bosonCreateOp f)) =
      bosonCreateOp (bosonCreateOp (bosonNumberSchwartz f)) +
        (2 : ℂ) • bosonCreateOp (bosonCreateOp f) := by
  have hNc : ∀ u : BosonSchwartz, bosonNumberSchwartz (bosonCreateOp u) =
      bosonCreateOp (bosonNumberSchwartz u) + bosonCreateOp u := fun u ↦
    sub_eq_iff_eq_add'.mp (DFunLike.congr_fun bosonNumberSchwartz_comm_bosonCreateOp u)
  rw [hNc, hNc, map_add, add_assoc, ← two_smul ℂ]

private lemma bosonNumber_comp_annihilSq (f : BosonSchwartz) :
    bosonNumberSchwartz (bosonAnnihilOp (bosonAnnihilOp f)) =
      bosonAnnihilOp (bosonAnnihilOp (bosonNumberSchwartz f)) -
        (2 : ℂ) • bosonAnnihilOp (bosonAnnihilOp f) := by
  have hNa : ∀ u : BosonSchwartz, bosonNumberSchwartz (bosonAnnihilOp u) =
      bosonAnnihilOp (bosonNumberSchwartz u) - bosonAnnihilOp u := fun u ↦
    (sub_eq_iff_eq_add'.mp (DFunLike.congr_fun bosonNumberSchwartz_comm_bosonAnnihilOp u)).trans
      (sub_eq_add_neg _ _).symm
  rw [hNa, hNa, map_sub]; module

/-- Exact commutator `[Q, V_χ] = i χ (b†² + b²)` on `SpinBosonSchwartz SpinHalf`. -/
theorem chargeHalf_comm_perturbationVchi (χ : ℝ) :
    chargeHalf.comp (perturbationVchi χ) - (perturbationVchi χ).comp chargeHalf =
      (Complex.I * (χ : ℂ)) • sbOp (.id ℂ SpinHalf)
        (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) := by
  apply TensorProduct.ext'; intro s f
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, chargeHalf_apply,
    chargeOp_tmul, perturbationVchi_tmul, sbOp_tmul, ContinuousLinearMap.id_apply, add_apply,
    ContinuousLinearMap.comp_apply, map_smul, map_sub, bosonNumber_comp_createSq,
    bosonNumber_comp_annihilSq, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, smul_add, smul_sub, smul_smul]
  have h2 : Complex.I * ((χ / 2 : ℝ) : ℂ) * 2 = Complex.I * (χ : ℂ) := by push_cast; ring
  rw [← h2]; module

/-- Exact commutator `[Q, h_cav] = i χ (b†² + b²)` on `SpinBosonSchwartz SpinHalf`. -/
theorem chargeHalf_comm_cavityHamHalf (af ab : ℝ) (g : ℂ) (χ : ℝ) :
    chargeHalf.comp (cavityHamHalf af ab g χ) - (cavityHamHalf af ab g χ).comp chargeHalf =
      (Complex.I * (χ : ℂ)) • sbOp (.id ℂ SpinHalf)
        (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) := by
  have h0 : chargeHalf.comp (nonSqueezeHamHalf af ab g) =
      (nonSqueezeHamHalf af ab g).comp chargeHalf := by
    rw [chargeHalf_def, nonSqueezeHamHalf_def]
    exact chargeOp_comp_nonSqueezeHam spinHalfSu2 af ab g
  rw [cavityHamHalf_def, LinearMap.comp_add, LinearMap.add_comp, h0, add_sub_add_left_eq_sub,
    chargeHalf_comm_perturbationVchi]

private lemma bosonCreateSq_hermite (n : ℕ) :
    bosonCreateOp (bosonCreateOp (hermiteSchwartzComplex n)) =
      (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℂ) • hermiteSchwartzComplex (n + 2) := by
  rw [bosonCreateOp_hermiteSchwartzComplex, map_smul, bosonCreateOp_hermiteSchwartzComplex,
    smul_smul, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]; push_cast; ring_nf

private lemma bosonAnnihilSq_hermite (n : ℕ) :
    bosonAnnihilOp (bosonAnnihilOp (hermiteSchwartzComplex n)) =
      (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) : ℂ) • hermiteSchwartzComplex (n - 2) := by
  rcases n with _ | _ | k <;> [simp; simp;
    (rw [bosonAnnihilOp_hermiteSchwartzComplex, map_smul, bosonAnnihilOp_hermiteSchwartzComplex,
      smul_smul, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]; simp [mul_comm])]

/-- Continuous $Q$-symmetry breaking: whenever `χ ≠ 0`, `[Q, h_cav] ≠ 0` (witnessed on
`|↑, 0⟩`). -/
theorem chargeHalf_not_comm_cavityHamHalf (af ab : ℝ) (g : ℂ) {χ : ℝ} (hχ : χ ≠ 0) :
    chargeHalf.comp (cavityHamHalf af ab g χ) ≠ (cavityHamHalf af ab g χ).comp chargeHalf := by
  intro hcomm
  have hsub := DFunLike.congr_fun (chargeHalf_comm_cavityHamHalf af ab g χ) (ketUpSchwartz 0)
  rw [hcomm, sub_self, LinearMap.zero_apply] at hsub
  have hvec := congrArg (fun v ↦ ⟪ketUp 2, sbToSpinHalfBoson v⟫_ℂ) hsub
  rw [map_zero, inner_zero_right, LinearMap.smul_apply, ketUpSchwartz_def, sbOp_tmul,
    ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, bosonCreateSq_hermite, bosonAnnihilSq_hermite] at hvec
  simp only [Nat.cast_zero, zero_add, zero_mul, Real.sqrt_zero, Complex.ofReal_zero, zero_smul,
    add_zero, one_mul, TensorProduct.tmul_smul, ← ketUpSchwartz_def, map_smul,
    sbToSpinHalfBoson_ketUpSchwartz, inner_smul_right, inner_ketUp_ketUp, ↓reduceIte,
    mul_one] at hvec
  have hne : Complex.I * (χ : ℂ) * (Real.sqrt 2 : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hχ))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  exact hne (by simpa [mul_assoc] using hvec.symm)

end ParityAndCavity

/-! ## 2. Dressed-State Phase, Real Coefficients, and Exact `V_χ` Matrix Elements -/

section DressedPhaseAndMatrixElements

/-- The literal dressed eigenstate formula written in the paper (`MovingBoundRev.tex:666-672`),
with `exp(-i φ)` (`star (phaseFactor g)`) in place of `exp(+i φ)` (`phaseFactor g`). -/
noncomputable def paperLiteralDressedKetSchwartz (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    SpinBosonSchwartz SpinHalf :=
  let θ := mixingAngle n af ab g
  if σ then (Real.cos θ : ℂ) • ketDownSchwartz n +
      (star (phaseFactor g) * (Real.sin θ : ℂ)) • ketUpSchwartz (n + 1)
  else (-(Real.sin θ : ℂ)) • ketDownSchwartz n +
      (star (phaseFactor g) * (Real.cos θ : ℂ)) • ketUpSchwartz (n + 1)

theorem paperLiteralDressedKetSchwartz_def (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    paperLiteralDressedKetSchwartz n σ af ab g = let θ := mixingAngle n af ab g
      if σ then (Real.cos θ : ℂ) • ketDownSchwartz n +
          (star (phaseFactor g) * (Real.sin θ : ℂ)) • ketUpSchwartz (n + 1)
      else (-(Real.sin θ : ℂ)) • ketDownSchwartz n +
          (star (phaseFactor g) * (Real.cos θ : ℂ)) • ketUpSchwartz (n + 1) := by rfl

/-- **Dressed-State Phase Disproof (`MovingBoundRev.tex:666-672`)**:
`paperLiteralDressedKetSchwartz` with `e^{-iφ}` fails to be an `E_0^+`-eigenstate of `h_0` at
`n = 0, af = 0, ab = 1, g = i`. -/
theorem dressedState_phase_false :
    nonSqueezeHamHalf 0 1 Complex.I (paperLiteralDressedKetSchwartz 0 true 0 1 Complex.I) ≠
      (instEnergy 0 true 0 1 Complex.I : ℂ) •
        paperLiteralDressedKetSchwartz 0 true 0 1 Complex.I := by
  set θ := mixingAngle 0 0 1 Complex.I
  have hθ_pos : 0 < θ := mixingAngle_pos_of_ne_zero 0 0 1 Complex.I_ne_zero
  have hθ_lt : θ < Real.pi / 2 := mixingAngle_lt_pi_div_two_of_ne_zero 0 0 1 Complex.I_ne_zero
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hE_pos : 0 < instEnergy 0 true 0 1 Complex.I := by
    rw [instEnergy_true, omegaGap_def]; positivity
  have hph : phaseFactor Complex.I = Complex.I := by
    rw [phaseFactor_of_ne_zero Complex.I_ne_zero, Complex.norm_I, Complex.ofReal_one, div_one]
  intro heq; have hcomp := congrArg (fun v ↦ ⟪ketDown 0, sbToSpinHalfBoson v⟫_ℂ) heq
  have hlit : paperLiteralDressedKetSchwartz 0 true 0 1 Complex.I =
      (Real.cos θ : ℂ) • ketDownSchwartz 0 +
        (-Complex.I * (Real.sin θ : ℂ)) • ketUpSchwartz 1 := by
    rw [paperLiteralDressedKetSchwartz_def]; simp [hph, θ]
  rw [hlit, map_add, map_smul, map_smul, nonSqueezeHamHalf_ketDownSchwartz,
    nonSqueezeHamHalf_ketUpSchwartz_succ] at hcomp
  simp only [map_add, map_smul, sbToSpinHalfBoson_ketDownSchwartz,
    sbToSpinHalfBoson_ketUpSchwartz, inner_add_right, inner_smul_right, inner_ketDown_ketDown,
    inner_ketDown_ketUp, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Nat.cast_zero,
    Complex.ofReal_zero, Complex.ofReal_one, Real.sqrt_one, Complex.star_def, Complex.conj_I]
    at hcomp
  have hre := congrArg Complex.re hcomp
  have hLHS : ((Real.cos θ : ℂ) * (0 - 0 / 2) +
      (-Complex.I * (Real.sin θ : ℂ)) * (-Complex.I)).re = -Real.sin θ := by
    have : (Real.cos θ : ℂ) * (0 - 0 / 2) + (-Complex.I * (Real.sin θ : ℂ)) * (-Complex.I) =
        -(Real.sin θ : ℂ) := by
      calc _ = (Real.sin θ : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -(Real.sin θ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [this, Complex.neg_re, Complex.ofReal_re]
  rw [hLHS, show ((instEnergy 0 true 0 1 Complex.I : ℂ) * (Real.cos θ : ℂ)).re =
      instEnergy 0 true 0 1 Complex.I * Real.cos θ by norm_cast] at hre
  nlinarith [mul_pos hE_pos hcos_pos, Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)]

/-- Unitary spin-$1/2$ phase-absorption map `|↑⟩ ↦ (phaseFactor g)|↑⟩, |↓⟩ ↦ |↓⟩`. -/
noncomputable def phaseAbsorbSpin (g : ℂ) : SpinHalf →L[ℂ] SpinHalf :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![phaseFactor g * x 0, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

theorem phaseAbsorbSpin_def (g : ℂ) (x : SpinHalf) :
    phaseAbsorbSpin g x = WithLp.toLp 2 ![phaseFactor g * x 0, x 1] := by rfl

@[simp] theorem phaseAbsorbSpin_spinUp (g : ℂ) :
    phaseAbsorbSpin g spinUp = phaseFactor g • spinUp := by
  ext i; fin_cases i <;> simp [phaseAbsorbSpin_def]

@[simp] theorem phaseAbsorbSpin_spinDown (g : ℂ) : phaseAbsorbSpin g spinDown = spinDown := by
  ext i; fin_cases i <;> simp [phaseAbsorbSpin_def]

private lemma phaseFactor_star (g : ℂ) : phaseFactor (star g) = star (phaseFactor g) := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [phaseFactor_of_ne_zero hg, phaseFactor_of_ne_zero (star_ne_zero.mpr hg), norm_star]
    simp [Complex.conj_ofReal]

@[simp] theorem phaseAbsorbSpin_adjoint (g : ℂ) :
    (phaseAbsorbSpin g).adjoint = phaseAbsorbSpin (star g) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [spinHalf_eq_add x, spinHalf_eq_add y]
  simp only [map_add, map_smul, phaseAbsorbSpin_spinUp, phaseAbsorbSpin_spinDown, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, inner_spinUp_spinUp,
    inner_spinUp_spinDown, inner_spinDown_spinUp, inner_spinDown_spinDown, phaseFactor_star]
  simp only [Complex.star_def, starRingEnd_self_apply]; ring

/-- Spin-boson phase-absorption transformation `U_φ ⊗ I` on `SpinBosonSchwartz SpinHalf`. -/
noncomputable def phaseAbsorbSchwartz (g : ℂ) :
    SpinBosonSchwartz SpinHalf →ₗ[ℂ] SpinBosonSchwartz SpinHalf :=
  sbOp (phaseAbsorbSpin g) (.id ℂ BosonSchwartz)

theorem phaseAbsorbSchwartz_def (g : ℂ) :
    phaseAbsorbSchwartz g = sbOp (phaseAbsorbSpin g) (.id ℂ BosonSchwartz) := by rfl

@[simp] theorem phaseAbsorbSchwartz_tmul (g : ℂ) (s : SpinHalf) (f : BosonSchwartz) :
    phaseAbsorbSchwartz g (s ⊗ₜ[ℂ] f) = phaseAbsorbSpin g s ⊗ₜ[ℂ] f := by
  rw [phaseAbsorbSchwartz_def, sbOp_tmul, ContinuousLinearMap.id_apply]

/-- Real dressed spin-down coefficient `u_n^σ` (`cos θ_n` for `+`, `-sin θ_n` for `-`). -/
noncomputable def uCoeff (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) : ℝ :=
  if σ then Real.cos (mixingAngle n af ab g) else -Real.sin (mixingAngle n af ab g)

/-- Real dressed spin-up coefficient `v_n^σ` (`sin θ_n` for `+`, `cos θ_n` for `-`). -/
noncomputable def vCoeff (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) : ℝ :=
  if σ then Real.sin (mixingAngle n af ab g) else Real.cos (mixingAngle n af ab g)

theorem uCoeff_def (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) : uCoeff n σ af ab g =
    if σ then Real.cos (mixingAngle n af ab g) else -Real.sin (mixingAngle n af ab g) := by rfl

theorem vCoeff_def (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) : vCoeff n σ af ab g =
    if σ then Real.sin (mixingAngle n af ab g) else Real.cos (mixingAngle n af ab g) := by rfl

@[simp] theorem uCoeff_true (n : ℕ) (af ab : ℝ) (g : ℂ) :
    uCoeff n true af ab g = Real.cos (mixingAngle n af ab g) := by rfl

@[simp] theorem uCoeff_false (n : ℕ) (af ab : ℝ) (g : ℂ) :
    uCoeff n false af ab g = -Real.sin (mixingAngle n af ab g) := by rfl

@[simp] theorem vCoeff_true (n : ℕ) (af ab : ℝ) (g : ℂ) :
    vCoeff n true af ab g = Real.sin (mixingAngle n af ab g) := by rfl

@[simp] theorem vCoeff_false (n : ℕ) (af ab : ℝ) (g : ℂ) :
    vCoeff n false af ab g = Real.cos (mixingAngle n af ab g) := by rfl

/-- Complexified dressed spin-down coefficient (`u_n^σ` cast to `ℂ`). -/
noncomputable def dressedCoeffDown (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) : ℂ :=
  (uCoeff n σ af ab g : ℂ)

/-- Complexified dressed spin-up coefficient (`v_n^σ` cast to `ℂ`). -/
noncomputable def dressedCoeffUp (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) : ℂ :=
  (vCoeff n σ af ab g : ℂ)

@[simp] theorem dressedCoeffDown_eq_uCoeff (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    dressedCoeffDown n σ af ab g = (uCoeff n σ af ab g : ℂ) := by rfl

@[simp] theorem dressedCoeffUp_eq_vCoeff (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    dressedCoeffUp n σ af ab g = (vCoeff n σ af ab g : ℂ) := by rfl

theorem dressedCoeffDown_true (n : ℕ) (af ab : ℝ) (g : ℂ) :
    dressedCoeffDown n true af ab g = (Real.cos (mixingAngle n af ab g) : ℂ) := by rfl

theorem dressedCoeffDown_false (n : ℕ) (af ab : ℝ) (g : ℂ) :
    dressedCoeffDown n false af ab g = -(Real.sin (mixingAngle n af ab g) : ℂ) := by
  simp [dressedCoeffDown]

theorem dressedCoeffUp_true (n : ℕ) (af ab : ℝ) (g : ℂ) :
    dressedCoeffUp n true af ab g = (Real.sin (mixingAngle n af ab g) : ℂ) := by rfl

theorem dressedCoeffUp_false (n : ℕ) (af ab : ℝ) (g : ℂ) :
    dressedCoeffUp n false af ab g = (Real.cos (mixingAngle n af ab g) : ℂ) := by rfl

/-- Upward two-photon transition coefficient `B_n^{τσ}` (`MovingBoundRev.tex:693-699`). -/
noncomputable def coeffB (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) : ℝ :=
  uCoeff (n + 2) τ af ab g * uCoeff n σ af ab g *
      Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) +
    vCoeff (n + 2) τ af ab g * vCoeff n σ af ab g *
      Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3))

theorem coeffB_def (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) : coeffB n τ σ af ab g =
    uCoeff (n + 2) τ af ab g * uCoeff n σ af ab g *
        Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) +
      vCoeff (n + 2) τ af ab g * vCoeff n σ af ab g *
        Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by rfl

/-- Explicit `++` upward transition coefficient `B_n^{++}` (`MovingBoundRev.tex:702-708`). -/
theorem coeffB_true_true (n : ℕ) (af ab : ℝ) (g : ℂ) : coeffB n true true af ab g =
    Real.cos (mixingAngle (n + 2) af ab g) * Real.cos (mixingAngle n af ab g) *
        Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) +
      Real.sin (mixingAngle (n + 2) af ab g) * Real.sin (mixingAngle n af ab g) *
        Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by rfl

/-- Unconditional strict positivity `B_n^{++} > 0` for all `n, A_f, A_b, g`. -/
theorem coeffB_pos (n : ℕ) (af ab : ℝ) (g : ℂ) : 0 < coeffB n true true af ab g := by
  rw [coeffB_true_true]
  have hr1 : 0 < Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hr2 : 0 < Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) :=
    Real.sqrt_pos.mpr (by positivity)
  by_cases hg : g = 0
  · subst hg
    have hθ : mixingAngle (n + 2) af ab 0 = mixingAngle n af ab 0 := by
      simp [mixingAngle_def, omegaGap_def]
    rw [hθ]
    have hle : Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
        Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hcs := Real.cos_sq_add_sin_sq (mixingAngle n af ab 0)
    nlinarith [sq_nonneg (Real.sin (mixingAngle n af ab 0)),
      sq_nonneg (Real.cos (mixingAngle n af ab 0))]
  · have hc0 : 0 < Real.cos (mixingAngle n af ab g) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, mixingAngle_nonneg n af ab g],
         mixingAngle_lt_pi_div_two_of_ne_zero n af ab hg⟩
    have hc2 : 0 < Real.cos (mixingAngle (n + 2) af ab g) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, mixingAngle_nonneg (n + 2) af ab g],
         mixingAngle_lt_pi_div_two_of_ne_zero (n + 2) af ab hg⟩
    have hs0 : 0 < Real.sin (mixingAngle n af ab g) :=
      Real.sin_pos_of_pos_of_lt_pi (mixingAngle_pos_of_ne_zero n af ab hg)
        (by linarith [Real.pi_pos, mixingAngle_le_pi_div_two n af ab g])
    have hs2 : 0 < Real.sin (mixingAngle (n + 2) af ab g) :=
      Real.sin_pos_of_pos_of_lt_pi (mixingAngle_pos_of_ne_zero (n + 2) af ab hg)
        (by linarith [Real.pi_pos, mixingAngle_le_pi_div_two (n + 2) af ab g])
    positivity

/-- Downward two-photon transition coefficient `C_n^{τσ}` for `n ≥ 2`
(`MovingBoundRev.tex:711-717`). -/
noncomputable def coeffC (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) : ℝ :=
  uCoeff (n - 2) τ af ab g * uCoeff n σ af ab g * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) +
    vCoeff (n - 2) τ af ab g * vCoeff n σ af ab g * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))

theorem coeffC_def (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) : coeffC n τ σ af ab g =
    uCoeff (n - 2) τ af ab g * uCoeff n σ af ab g * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) +
      vCoeff (n - 2) τ af ab g * vCoeff n σ af ab g * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by rfl

/-- Adjoint symmetry between upward and downward coefficients: `C_n^{τσ} = B_{n-2}^{στ}` for
`2 ≤ n`. -/
theorem coeffC_eq_coeffB (n : ℕ) (τ σ : Bool) (af ab : ℝ) (g : ℂ) (hn : 2 ≤ n) :
    coeffC n τ σ af ab g = coeffB (n - 2) σ τ af ab g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeffC_def, coeffB_def, Nat.add_sub_cancel]
  push_cast
  have h1 : ((m : ℝ) + 2) * ((m : ℝ) + 2 - 1) = ((m : ℝ) + 1) * ((m : ℝ) + 2) := by ring
  have h2 : ((m : ℝ) + 2) * ((m : ℝ) + 2 + 1) = ((m : ℝ) + 2) * ((m : ℝ) + 3) := by ring
  rw [h1, h2]; ring

/-- Vacuum matrix element `⟨↑, 0 | V_χ | ψ_1^σ⟩ = -i (χ / √2) e^{iφ} v_1^σ` (matching the
corrected `e^{+iφ}` dressed-state convention; `MovingBoundRev.tex:722` writes `e^{-iφ}`
consistently with its `e^{-iφ}` convention at `668-670`). -/
noncomputable def vacMatrixElemChi (σ : Bool) (af ab χ : ℝ) (g : ℂ) : ℂ :=
  -(Complex.I * (χ : ℂ) / (Real.sqrt 2 : ℂ)) * phaseFactor g * (vCoeff 1 σ af ab g : ℂ)

theorem vacMatrixElemChi_def (σ : Bool) (af ab χ : ℝ) (g : ℂ) : vacMatrixElemChi σ af ab χ g =
    -(Complex.I * (χ : ℂ) / (Real.sqrt 2 : ℂ)) * phaseFactor g *
      (vCoeff 1 σ af ab g : ℂ) := by rfl

private lemma sbOp_createSq_down (n : ℕ) :
    sbOp (.id ℂ SpinHalf) (bosonCreateOp.comp bosonCreateOp) (ketDownSchwartz n) =
      (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℂ) • ketDownSchwartz (n + 2) := by
  rw [ketDownSchwartz_def, sbOp_tmul, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, bosonCreateSq_hermite, TensorProduct.tmul_smul,
    ← ketDownSchwartz_def]

private lemma sbOp_createSq_up (n : ℕ) :
    sbOp (.id ℂ SpinHalf) (bosonCreateOp.comp bosonCreateOp) (ketUpSchwartz (n + 1)) =
      (Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) : ℂ) • ketUpSchwartz (n + 3) := by
  rw [ketUpSchwartz_def, sbOp_tmul, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    bosonCreateSq_hermite, show n + 1 + 2 = n + 3 by omega, TensorProduct.tmul_smul,
    ← ketUpSchwartz_def]; push_cast; ring_nf

private lemma sbOp_annihilSq_down (n : ℕ) :
    sbOp (.id ℂ SpinHalf) (bosonAnnihilOp.comp bosonAnnihilOp) (ketDownSchwartz n) =
      (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) : ℂ) • ketDownSchwartz (n - 2) := by
  rw [ketDownSchwartz_def, sbOp_tmul, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, bosonAnnihilSq_hermite, TensorProduct.tmul_smul,
    ← ketDownSchwartz_def]

private lemma sbOp_annihilSq_up (n : ℕ) :
    sbOp (.id ℂ SpinHalf) (bosonAnnihilOp.comp bosonAnnihilOp) (ketUpSchwartz (n + 1)) =
      (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) : ℂ) • ketUpSchwartz (n - 1) := by
  rw [ketUpSchwartz_def, sbOp_tmul, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    bosonAnnihilSq_hermite, show n + 1 - 2 = n - 1 by omega, TensorProduct.tmul_smul,
    ← ketUpSchwartz_def]; push_cast; simp [mul_comm]

private lemma phaseFactor_of_phaseFactor (g : ℂ) :
    phaseFactor (phaseFactor g) = phaseFactor g := by
  have hne : phaseFactor g ≠ 0 := fun h ↦ by
    have hn := norm_phaseFactor g; rw [h, norm_zero] at hn; norm_num at hn
  rw [phaseFactor_of_ne_zero hne, norm_phaseFactor, Complex.ofReal_one, div_one]

private noncomputable def realDressedKetSchwartz (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    SpinBosonSchwartz SpinHalf :=
  (uCoeff n σ af ab g : ℂ) • ketDownSchwartz n + (vCoeff n σ af ab g : ℂ) • ketUpSchwartz (n + 1)

private lemma phaseAbsorb_realDressedKetSchwartz (n : ℕ) (σ : Bool) (af ab : ℝ) (g : ℂ) :
    phaseAbsorbSchwartz (phaseFactor g) (realDressedKetSchwartz n σ af ab g) =
      dressedKetSchwartz n σ af ab g := by
  rw [realDressedKetSchwartz, map_add, map_smul, map_smul, ketDownSchwartz_def, ketUpSchwartz_def,
    phaseAbsorbSchwartz_tmul, phaseAbsorbSchwartz_tmul, phaseAbsorbSpin_spinDown,
    phaseAbsorbSpin_spinUp, phaseFactor_of_phaseFactor, ← TensorProduct.smul_tmul', smul_smul,
    mul_comm _ (phaseFactor g), ← ketDownSchwartz_def, ← ketUpSchwartz_def]
  cases σ <;> simp [dressedKetSchwartz_true, dressedKetSchwartz_false]

private lemma inner_sbToSpinHalfBoson_phaseAbsorb (g : ℂ) (x y : SpinBosonSchwartz SpinHalf) :
    ⟪sbToSpinHalfBoson (phaseAbsorbSchwartz (phaseFactor g) x), sbToSpinHalfBoson y⟫_ℂ =
      ⟪sbToSpinHalfBoson x,
        sbToSpinHalfBoson (phaseAbsorbSchwartz (star (phaseFactor g)) y)⟫_ℂ := by
  have h := inner_sbToSpinHalfBoson_sbOp (phaseAbsorbSpin (star (phaseFactor g)))
    (.id ℂ BosonSchwartz) (.id ℂ BosonSchwartz) (fun _ _ ↦ rfl) x y
  rw [phaseAbsorbSpin_adjoint, star_star, ← phaseAbsorbSchwartz_def,
    ← phaseAbsorbSchwartz_def] at h
  exact h.symm

/-- `V_χ` commutes with the spin phase-absorption transformation `U_φ ⊗ I`. -/
theorem phaseAbsorb_conj_Vchi (χ : ℝ) (g : ℂ) :
    (phaseAbsorbSchwartz (star (phaseFactor g))).comp
        ((perturbationVchi χ).comp (phaseAbsorbSchwartz (phaseFactor g))) =
      perturbationVchi χ := by
  have hpu : phaseFactor (star (phaseFactor g)) = starRingEnd ℂ (phaseFactor g) := by
    rw [phaseFactor_star, phaseFactor_of_phaseFactor, Complex.star_def]
  have hpp : phaseFactor (phaseFactor g) = phaseFactor g := phaseFactor_of_phaseFactor g
  have hcomp_id (s : SpinHalf) :
      phaseAbsorbSpin (star (phaseFactor g)) (phaseAbsorbSpin (phaseFactor g) s) = s := by
    rw [spinHalf_eq_add s]; simp only [map_add, map_smul, phaseAbsorbSpin_spinUp,
      phaseAbsorbSpin_spinDown, hpp, hpu, smul_smul]
    rw [mul_assoc, phaseFactor_mul_star, mul_one]
  apply TensorProduct.ext'; intro s f
  simp only [LinearMap.comp_apply, phaseAbsorbSchwartz_tmul, perturbationVchi_tmul, map_smul,
    hcomp_id]

private lemma realDressed_Vchi_expand (n : ℕ) (σ : Bool) (af ab χ : ℝ) (g : ℂ) :
    perturbationVchi χ (realDressedKetSchwartz n σ af ab g) =
      (Complex.I * ((χ / 2 : ℝ) : ℂ)) •
        (((uCoeff n σ af ab g : ℂ) * (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℂ)) •
            ketDownSchwartz (n + 2) +
          ((vCoeff n σ af ab g : ℂ) * (Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) : ℂ)) •
            ketUpSchwartz (n + 3) -
          ((uCoeff n σ af ab g : ℂ) * (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) : ℂ)) •
            ketDownSchwartz (n - 2) -
          ((vCoeff n σ af ab g : ℂ) * (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) : ℂ)) •
            ketUpSchwartz (n - 1)) := by
  have hsub : sbOp (.id ℂ SpinHalf)
      (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) =
      sbOp (.id ℂ SpinHalf) (bosonCreateOp.comp bosonCreateOp) -
        sbOp (.id ℂ SpinHalf) (bosonAnnihilOp.comp bosonAnnihilOp) := by
    ext s f; simp [TensorProduct.tmul_sub]
  rw [perturbationVchi_eq_smul_sbOp, hsub, realDressedKetSchwartz]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_smul, sbOp_createSq_down,
    sbOp_createSq_up, sbOp_annihilSq_down, sbOp_annihilSq_up, smul_smul]
  module

private lemma inner_dressedKet_Vchi_general (m n : ℕ) (τ σ : Bool) (af ab χ : ℝ) (g : ℂ) :
    ⟪dressedKet m τ af ab g,
        sbToSpinHalfBoson (perturbationVchi χ (dressedKetSchwartz n σ af ab g))⟫_ℂ =
      (if m = n + 2 then (Complex.I * ((χ / 2 : ℝ) : ℂ)) * (coeffB n τ σ af ab g : ℂ) else 0) +
        if 2 ≤ n ∧ m = n - 2 then
          -(Complex.I * ((χ / 2 : ℝ) : ℂ)) * (coeffC n τ σ af ab g : ℂ)
        else 0 := by
  rw [dressedKet_def, ← phaseAbsorb_realDressedKetSchwartz m τ af ab g,
    ← phaseAbsorb_realDressedKetSchwartz n σ af ab g, inner_sbToSpinHalfBoson_phaseAbsorb]
  have hc := DFunLike.congr_fun (phaseAbsorb_conj_Vchi χ g) (realDressedKetSchwartz n σ af ab g)
  simp only [LinearMap.comp_apply] at hc
  rw [hc, realDressed_Vchi_expand, realDressedKetSchwartz]
  simp only [map_add, map_sub, map_smul, sbToSpinHalfBoson_ketDownSchwartz,
    sbToSpinHalfBoson_ketUpSchwartz, inner_add_left, inner_add_right, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_ketDown_ketDown,
    inner_ketDown_ketUp, inner_ketUp_ketDown, inner_ketUp_ketUp, mul_zero, add_zero, zero_add]
  by_cases hup : m = n + 2
  · subst hup
    have h1 : n + 2 ≠ n - 2 := by omega
    have h2 : n + 2 + 1 ≠ n - 1 := by omega
    simp only [↓reduceIte, h1, h2, mul_one, mul_zero, sub_zero, coeffB_def,
      Complex.ofReal_add, Complex.ofReal_mul]
    split_ifs with h
    · exact h.2.elim
    · ring
  · by_cases hd : 2 ≤ n ∧ m = n - 2
    · obtain ⟨hn2, rfl⟩ := hd
      have h3 : n - 2 + 1 = n - 1 := by omega
      simp only [hup, ↓reduceIte, h3, hn2, and_self, mul_one, mul_zero, zero_add,
        coeffC_def, Complex.ofReal_add, Complex.ofReal_mul]
      split_ifs with h
      · omega
      · ring
    · have h3 : m + 1 ≠ n + 3 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hup), ite_eq_right_iff.mpr (fun h ↦ absurd h hd),
        add_zero]
      cases n with
      | zero => simp [hup, h3]
      | succ p => cases p with
        | zero => simp [hup, h3]
        | succ k =>
          have hmk : m ≠ k := fun heq ↦ hd ⟨by omega, heq⟩
          simp [hup, hmk]

/-- Exact upward matrix element `⟨ψ_{n+2}^τ | V_χ | ψ_n^σ⟩ = i (χ/2) B_n^{τσ}`
(`MovingBoundRev.tex:720`). -/
theorem inner_dressedKet_Vchi_up (n : ℕ) (τ σ : Bool) (af ab χ : ℝ) (g : ℂ) :
    ⟪dressedKet (n + 2) τ af ab g,
        sbToSpinHalfBoson (perturbationVchi χ (dressedKetSchwartz n σ af ab g))⟫_ℂ =
      (Complex.I * ((χ / 2 : ℝ) : ℂ)) * (coeffB n τ σ af ab g : ℂ) := by
  rw [inner_dressedKet_Vchi_general, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun _ ↦ by omega), add_zero]

/-- Exact downward matrix element `⟨ψ_{n-2}^τ | V_χ | ψ_n^σ⟩ = -i (χ/2) C_n^{τσ}` for `2 ≤ n`
(`MovingBoundRev.tex:721`). -/
theorem inner_dressedKet_Vchi_down (n : ℕ) (τ σ : Bool) (af ab χ : ℝ) (g : ℂ) (hn : 2 ≤ n) :
    ⟪dressedKet (n - 2) τ af ab g,
        sbToSpinHalfBoson (perturbationVchi χ (dressedKetSchwartz n σ af ab g))⟫_ℂ =
      -(Complex.I * ((χ / 2 : ℝ) : ℂ)) * (coeffC n τ σ af ab g : ℂ) := by
  rw [inner_dressedKet_Vchi_general, ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hn, rfl⟩ h), zero_add]

/-- Selection rule: `⟨ψ_m^τ | V_χ | ψ_n^σ⟩ = 0` outside `m = n + 2` and `m = n - 2` (`2 ≤ n`). -/
theorem inner_dressedKet_Vchi_eq_zero (m n : ℕ) (τ σ : Bool) (af ab χ : ℝ) (g : ℂ)
    (hup : m ≠ n + 2) (hdown : n < 2 ∨ m ≠ n - 2) :
    ⟪dressedKet m τ af ab g,
        sbToSpinHalfBoson (perturbationVchi χ (dressedKetSchwartz n σ af ab g))⟫_ℂ = 0 := by
  rw [inner_dressedKet_Vchi_general, ite_eq_right_iff.mpr (fun h ↦ absurd h hup),
    ite_eq_right_iff.mpr (by rintro ⟨h1, h2⟩; rcases hdown with hlt | hne <;> omega), add_zero]

/-- Vacuum matrix-element selection rule: `⟨↑, 0 | V_χ | ψ_n^σ⟩` equals `vacMatrixElemChi` when
`n = 1` and `0` otherwise (`MovingBoundRev.tex:722`). -/
theorem inner_ketUp_zero_Vchi_dressedKet (n : ℕ) (σ : Bool) (af ab χ : ℝ) (g : ℂ) :
    ⟪ketUp 0, sbToSpinHalfBoson (perturbationVchi χ (dressedKetSchwartz n σ af ab g))⟫_ℂ =
      if n = 1 then vacMatrixElemChi σ af ab χ g else 0 := by
  have hket0 : ketUp 0 = sbToSpinHalfBoson (phaseAbsorbSchwartz (phaseFactor g)
      (starRingEnd ℂ (phaseFactor g) • ketUpSchwartz 0)) := by
    rw [map_smul, ketUpSchwartz_def, phaseAbsorbSchwartz_tmul, phaseAbsorbSpin_spinUp,
      phaseFactor_of_phaseFactor, ← TensorProduct.smul_tmul', smul_smul, star_phaseFactor_mul,
      one_smul, ← ketUpSchwartz_def, sbToSpinHalfBoson_ketUpSchwartz]
  rw [hket0, ← phaseAbsorb_realDressedKetSchwartz n σ af ab g,
    inner_sbToSpinHalfBoson_phaseAbsorb]
  have hc := DFunLike.congr_fun (phaseAbsorb_conj_Vchi χ g) (realDressedKetSchwartz n σ af ab g)
  simp only [LinearMap.comp_apply] at hc
  rw [hc, realDressed_Vchi_expand, map_smul, sbToSpinHalfBoson_ketUpSchwartz, inner_smul_left,
    starRingEnd_self_apply]
  simp only [map_add, map_sub, map_smul, sbToSpinHalfBoson_ketDownSchwartz,
    sbToSpinHalfBoson_ketUpSchwartz, inner_add_right, inner_sub_right, inner_smul_right,
    inner_ketUp_ketDown, inner_ketUp_ketUp, show (0 : ℕ) ≠ n + 3 by omega, ↓reduceIte, mul_zero,
    add_zero, sub_zero, zero_sub]
  rcases n with _ | _ | k
  · simp
  · simp only [zero_add, ↓reduceIte, Nat.cast_one, one_mul,
      show (1 : ℝ) + 1 = 2 by norm_num, vacMatrixElemChi_def]
    have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hdiv : ((χ / 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = (χ : ℂ) / (Real.sqrt 2 : ℂ) := by
      rw [eq_div_iff hrt2, show ((χ / 2 : ℝ) : ℂ) = (χ : ℂ) / 2 by push_cast; rfl, mul_assoc, hsq2]
      ring
    linear_combination -phaseFactor g * Complex.I * (vCoeff 1 σ af ab g : ℂ) * hdiv
  · simp

end DressedPhaseAndMatrixElements

/-! ## 3. Instantaneous Energy Corrections (`MovingBoundRev.tex` §6.2) -/

section EnergyCorrections

/-- Vanishing of the first-order instantaneous energy shift `Δ E_{n,σ}^{(1)} = 0`
(`MovingBoundRev.tex:730-735`). -/
theorem firstOrderShift_Vchi_eq_zero (n : ℕ) (σ : Bool) (af ab χ : ℝ) (g : ℂ) :
    ⟪dressedKet n σ af ab g,
        sbToSpinHalfBoson (perturbationVchi χ (dressedKetSchwartz n σ af ab g))⟫_ℂ = 0 :=
  inner_dressedKet_Vchi_eq_zero n n σ σ af ab χ g (by omega) (by omega)

/-- Vanishing of the first-order shift on the isolated vacuum state `|↑, 0⟩`. -/
theorem firstOrderShift_Vchi_vac_eq_zero (χ : ℝ) :
    ⟪ketUp 0, sbToSpinHalfBoson (perturbationVchi χ (ketUpSchwartz 0))⟫_ℂ = 0 := by
  rw [ketUpSchwartz_def, perturbationVchi_tmul, bosonCreateSq_hermite, bosonAnnihilSq_hermite]
  simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, Real.sqrt_zero, Complex.ofReal_zero,
    zero_smul, sub_zero, TensorProduct.tmul_smul, ← ketUpSchwartz_def, map_smul,
    sbToSpinHalfBoson_ketUpSchwartz, inner_smul_right, inner_ketUp_ketUp]
  norm_num

/-- Eigenvalue map of the non-squeezing Hamiltonian `h_0` on the complete dressed basis. -/
noncomputable def dressedEigenvalue (af ab : ℝ) (g : ℂ) : Option (ℕ × Bool) → ℝ
  | none => vacEnergy af
  | some (n, σ) => instEnergy n σ af ab g

@[simp] theorem dressedEigenvalue_none (af ab : ℝ) (g : ℂ) :
    dressedEigenvalue af ab g none = vacEnergy af := by rfl

@[simp] theorem dressedEigenvalue_some (af ab : ℝ) (g : ℂ) (n : ℕ) (σ : Bool) :
    dressedEigenvalue af ab g (some (n, σ)) = instEnergy n σ af ab g := by rfl

/-- Closed-form second-order instantaneous energy correction `Δ E_{n,σ}^{(2)}` of
`MovingBoundRev.tex:738-746`, including the `n = 1` vacuum channel. -/
noncomputable def cavitySecondOrderShift (n : ℕ) (σ : Bool) (af ab χ : ℝ) (g : ℂ) : ℝ :=
  (χ ^ 2 / 4) * (∑ τ : Bool, coeffB n τ σ af ab g ^ 2 /
      (instEnergy n σ af ab g - instEnergy (n + 2) τ af ab g)) +
    (if 2 ≤ n then (χ ^ 2 / 4) * (∑ τ : Bool, coeffC n τ σ af ab g ^ 2 /
        (instEnergy n σ af ab g - instEnergy (n - 2) τ af ab g)) else 0) +
    if n = 1 then (χ ^ 2 / 2) * (vCoeff 1 σ af ab g ^ 2 /
      (instEnergy 1 σ af ab g - vacEnergy af)) else 0

theorem cavitySecondOrderShift_def (n : ℕ) (σ : Bool) (af ab χ : ℝ) (g : ℂ) :
    cavitySecondOrderShift n σ af ab χ g =
      (χ ^ 2 / 4) * (∑ τ : Bool, coeffB n τ σ af ab g ^ 2 /
          (instEnergy n σ af ab g - instEnergy (n + 2) τ af ab g)) +
        (if 2 ≤ n then (χ ^ 2 / 4) * (∑ τ : Bool, coeffC n τ σ af ab g ^ 2 /
            (instEnergy n σ af ab g - instEnergy (n - 2) τ af ab g)) else 0) +
        if n = 1 then (χ ^ 2 / 2) * (vCoeff 1 σ af ab g ^ 2 /
          (instEnergy 1 σ af ab g - vacEnergy af)) else 0 := by rfl

/-- Exact Rayleigh–Schrödinger second-order shift for `V_χ` summed over the entire complete
dressed basis `{|↑, 0⟩} ∪ {|ψ_m^τ⟩}` (`k ≠ some (n, σ)`). -/
noncomputable def secondOrderShiftTrueVchi (n : ℕ) (σ : Bool) (af ab χ : ℝ) (g : ℂ) : ℝ :=
  ∑' k : Option (ℕ × Bool),
    if k = some (n, σ) then 0
    else ‖⟪dressedHilbertBasis af ab g k,
        sbToSpinHalfBoson (perturbationVchi χ (dressedKetSchwartz n σ af ab g))⟫_ℂ‖ ^ 2 /
      (instEnergy n σ af ab g - dressedEigenvalue af ab g k)

theorem secondOrderShiftTrueVchi_def (n : ℕ) (σ : Bool) (af ab χ : ℝ) (g : ℂ) :
    secondOrderShiftTrueVchi n σ af ab χ g = ∑' k : Option (ℕ × Bool),
      if k = some (n, σ) then 0
      else ‖⟪dressedHilbertBasis af ab g k,
          sbToSpinHalfBoson (perturbationVchi χ (dressedKetSchwartz n σ af ab g))⟫_ℂ‖ ^ 2 /
        (instEnergy n σ af ab g - dressedEigenvalue af ab g k) := by rfl

private lemma norm_sq_I_mul_half_mul_real (χ r : ℝ) :
    ‖(Complex.I * ((χ / 2 : ℝ) : ℂ)) * (r : ℂ)‖ ^ 2 = (χ ^ 2 / 4) * r ^ 2 := by
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

private lemma norm_sq_vacMatrixElemChi (σ : Bool) (af ab χ : ℝ) (g : ℂ) :
    ‖vacMatrixElemChi σ af ab χ g‖ ^ 2 = (χ ^ 2 / 2) * vCoeff 1 σ af ab g ^ 2 := by
  rw [vacMatrixElemChi_def]
  simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_phaseFactor, mul_one, mul_pow, div_pow, sq_abs,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact identity between the full Rayleigh–Schrödinger sum over the complete dressed basis and
the closed-form formula `cavitySecondOrderShift` (`MovingBoundRev.tex:738-746`). -/
theorem secondOrderShiftTrueVchi_eq_cavitySecondOrderShift (n : ℕ) (σ : Bool) (af ab χ : ℝ)
    (g : ℂ) :
    secondOrderShiftTrueVchi n σ af ab χ g = cavitySecondOrderShift n σ af ab χ g := by
  let S : Finset (Option (ℕ × Bool)) := {none, some (n + 2, true), some (n + 2, false)} ∪
      if 2 ≤ n then {some (n - 2, true), some (n - 2, false)} else ∅
  let f : Option (ℕ × Bool) → ℝ := fun k ↦ if k = some (n, σ) then 0
    else ‖⟪dressedHilbertBasis af ab g k,
        sbToSpinHalfBoson (perturbationVchi χ (dressedKetSchwartz n σ af ab g))⟫_ℂ‖ ^ 2 /
      (instEnergy n σ af ab g - dressedEigenvalue af ab g k)
  have hf_zero : ∀ k ∉ S, f k = 0 := fun k hk ↦ by
    rcases k with _ | ⟨m, τ⟩
    · exact False.elim (hk (Finset.mem_union_left _ (by simp)))
    · have hm_up : m ≠ n + 2 := fun h ↦ by
        subst h; cases τ <;> exact hk (Finset.mem_union_left _ (by simp))
      have hm_down : n < 2 ∨ m ≠ n - 2 := by
        by_cases hn2 : 2 ≤ n
        · right; intro h; subst h; cases τ <;> exact hk (Finset.mem_union_right _ (by simp [hn2]))
        · left; omega
      simp [f, inner_dressedKet_Vchi_eq_zero m n τ σ af ab χ g hm_up hm_down]
  rw [secondOrderShiftTrueVchi_def]; change ∑' k, f k = _; rw [tsum_eq_sum hf_zero]
  have hdisj : Disjoint ({none, some (n + 2, true), some (n + 2, false)} :
      Finset (Option (ℕ × Bool)))
      (if 2 ≤ n then {some (n - 2, true), some (n - 2, false)} else ∅) := by
    split_ifs with hn2
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with hx | hx <;> simp at hx <;> omega
    · exact Finset.disjoint_empty_right _
  have hsum_up : ∑ x ∈ ({none, some (n + 2, true), some (n + 2, false)} :
      Finset (Option (ℕ × Bool))), f x = f none +
        (χ ^ 2 / 4) * (∑ τ : Bool, coeffB n τ σ af ab g ^ 2 /
          (instEnergy n σ af ab g - instEnergy (n + 2) τ af ab g)) := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), Fintype.sum_bool]
    simp only [f, Option.some.injEq, Prod.mk.injEq, show n + 2 ≠ n by omega, false_and,
      ↓reduceIte, dressedHilbertBasis_some, inner_dressedKet_Vchi_up, dressedEigenvalue_some,
      norm_sq_I_mul_half_mul_real]
    ring
  have hsum_down : ∑ x ∈ (if 2 ≤ n then ({some (n - 2, true), some (n - 2, false)} :
      Finset (Option (ℕ × Bool))) else ∅), f x =
      if 2 ≤ n then (χ ^ 2 / 4) * (∑ τ : Bool, coeffC n τ σ af ab g ^ 2 /
        (instEnergy n σ af ab g - instEnergy (n - 2) τ af ab g)) else 0 := by
    split_ifs with hn2
    · rw [Finset.sum_pair (by simp), Fintype.sum_bool]
      simp only [f, Option.some.injEq, Prod.mk.injEq, show n - 2 ≠ n by omega, false_and,
        ↓reduceIte, dressedHilbertBasis_some, inner_dressedKet_Vchi_down n _ σ af ab χ g hn2,
        dressedEigenvalue_some, neg_mul, norm_neg, norm_sq_I_mul_half_mul_real]
      ring
    · simp
  have hnone : f none = if n = 1 then (χ ^ 2 / 2) * (vCoeff 1 σ af ab g ^ 2 /
      (instEnergy 1 σ af ab g - vacEnergy af)) else 0 := by
    simp only [f, reduceCtorEq, ↓reduceIte, dressedHilbertBasis_none,
      inner_ketUp_zero_Vchi_dressedKet, dressedEigenvalue_none]
    split_ifs with hn1
    · subst hn1; rw [norm_sq_vacMatrixElemChi]; ring
    · simp
  rw [Finset.sum_union hdisj, hsum_up, hsum_down, hnone, cavitySecondOrderShift_def]; ring

private lemma omegaGap_one_zero_one : omegaGap 1 0 1 1 = 3 := by
  simp only [omegaGap_def, Nat.cast_one, norm_one, one_pow, mul_one]
  rw [show (1 + 0 : ℝ) ^ 2 + 4 * ((1 : ℝ) + 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Nonvanishing of all coupled energy denominators at the non-degenerate witness parameters
`n = 1, σ = true, af = 0, ab = 1, g = 1`. -/
theorem secondOrderShift_Vchi_denominators_ne_zero :
    instEnergy 1 true 0 1 1 - vacEnergy 0 ≠ 0 ∧
      ∀ τ : Bool, instEnergy 1 true 0 1 1 - instEnergy 3 τ 0 1 1 ≠ 0 := by
  have hE1 : instEnergy 1 true 0 1 1 = 3 := by
    rw [instEnergy_true, omegaGap_one_zero_one]; norm_num
  have hΩ3_gt : 4 < omegaGap 3 0 1 1 := by
    rw [omegaGap_def]; exact Real.lt_sqrt_of_sq_lt
      (by norm_num : (4 : ℝ) ^ 2 < (1 + 0) ^ 2 + 4 * ‖(1 : ℂ)‖ ^ 2 * ((3 : ℕ) + 1))
  refine ⟨by rw [hE1, vacEnergy_apply]; norm_num, fun τ ↦ ?_⟩
  cases τ <;> simp only [hE1, instEnergy_false, instEnergy_true] <;>
    linarith [omegaGap_nonneg 3 0 1 1]

/-- Non-triviality of the `n = 1` vacuum-channel contribution to `cavitySecondOrderShift` at
`n = 1, σ = true, af = 0, ab = 1, g = 1, χ = 0.3`. -/
theorem cavitySecondOrderShift_n1_vac_nonzero :
    ((0.3 : ℝ) ^ 2 / 2) * (vCoeff 1 true 0 1 1 ^ 2 /
        (instEnergy 1 true 0 1 1 - vacEnergy 0)) ≠ 0 ∧
      cavitySecondOrderShift 1 true 0 1 (0.3 : ℝ) 1 ≠
        ((0.3 : ℝ) ^ 2 / 4) * (∑ τ : Bool, coeffB 1 τ true 0 1 1 ^ 2 /
          (instEnergy 1 true 0 1 1 - instEnergy 3 τ 0 1 1)) := by
  have hθ_pos : 0 < mixingAngle 1 0 1 1 := mixingAngle_pos_of_ne_zero 1 0 1 one_ne_zero
  have hθ_lt : mixingAngle 1 0 1 1 < Real.pi / 2 :=
    mixingAngle_lt_pi_div_two_of_ne_zero 1 0 1 one_ne_zero
  have hsin_pos : 0 < vCoeff 1 true 0 1 1 := by
    rw [vCoeff_true]
    exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  have hden_pos : 0 < instEnergy 1 true 0 1 1 - vacEnergy 0 := by
    rw [instEnergy_true, omegaGap_one_zero_one, vacEnergy_apply]; norm_num
  have hterm_pos : 0 < ((0.3 : ℝ) ^ 2 / 2) * (vCoeff 1 true 0 1 1 ^ 2 /
      (instEnergy 1 true 0 1 1 - vacEnergy 0)) := by positivity
  refine ⟨hterm_pos.ne', ?_⟩
  rw [cavitySecondOrderShift_def]
  simp only [show ¬(2 ≤ (1 : ℕ)) by omega, ↓reduceIte, add_zero]
  linarith

end EnergyCorrections

end Papers.arxiv_2605_20019
