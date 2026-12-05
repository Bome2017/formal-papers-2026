module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Herz, Daniel Durstewitz, Georgia
   Koppe, "Teacher Forcing as Generalized Bayes: Optimization Geometry Mismatch in Switching
   Surrogates for Chaotic Dynamics", arXiv:2604.25904 (v1), https://arxiv.org/abs/2604.25904v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Core Surrogate Dynamics, Identity Teacher Forcing, and Generalized Bayes Posterior

Foundational dynamical systems reconstruction (DSR) objects, the almost-linear recurrent neural
network (AL-RNN) surrogate architecture, its piecewise-affine switching representation, identity
teacher forcing (ITF) interventions and 1-indexed rollouts, and the induced generalized Bayes
(Gibbs) posterior for `arXiv:2604.25904v1` under standard Lean axioms.

## Main declarations

* `autonomousRollout`, `invariant_measure_preimage_eq`, `integral_autonomousRollout_eq`:
  discrete-time rollouts and stationarity of observable expectations under invariant measures.
* `ALRNNParams`, `partialReLU`, `alrnnStep`, `SwitchingCode`, `switchingCodeOf`, `gateMatrix`,
  `regimeMatrix`, `regimeStep`, `gateMatrix_mulVec_eq_partialReLU`,
  `alrnnStep_eq_piecewiseAffine`: AL-RNN architecture, `2^P` symbolic codes, gate projectors, and
  piecewise-affine equivalence.
* `obsProj`, `unobsProj`, `itfOverwrite`, `initEmbed`, `gtfMix`, `forcingTimes`, `itfIntervene`,
  `itfRollout`, `itfLoss`, `itfGibbsPosterior`, `isProbabilityMeasure_itfGibbsPosterior`:
  projections, ITF overwrite and 1-indexed rollout, MSE loss, and generalized Bayes posterior.

## Source correspondence

* `sec:a:primer`, `eq:a0:ds_map`, `eq:a0:inv_expect` (`paper_appendix.tex`):
  `autonomousRollout`, `invariant_measure_preimage_eq`, `integral_autonomousRollout_eq`.
* `sec:twoposteriors`, `eq:alrnn`, `eq:Dc`, `eq:pwa` (`paper_main.tex`) and `eq:a:alrnn`,
  `eq:alrnnswitching` (`paper_appendix.tex`): `ALRNNParams`, `partialReLU`, `alrnnStep`,
  `SwitchingCode`, `card_switchingCode`, `switchingCodeOf`, `gateDiagEntry`, `gateMatrix`,
  `regimeMatrix`, `regimeStep`, `gateMatrix_mulVec_eq_partialReLU`,
  `alrnnStep_eq_piecewiseAffine`.
* `eq:itf_rollout`, `eq:tf_loss`, `eq:gibbs` (`paper_main.tex`) and `eq:a0:obs_linear_B`,
  `eq:a0:itf_overwrite`, `eq:a0:gtf_mix`, `eq:alrnn_init_embed`, `sec:s:tf_fim`, `eq:a:tf_loss`
  (`paper_appendix.tex`): `obsProj`, `unobsProj`, `itfOverwrite`, `initEmbed`, `gtfMix`,
  `forcingTimes`, `itfIntervene`, `itfRollout`, `itfLoss`, `itfGibbsPosterior`,
  `isProbabilityMeasure_itfGibbsPosterior`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25904

open MeasureTheory Matrix

/-! ### 1. Discrete-time dynamical systems and invariant measures -/

/-- Autonomous discrete-time rollout mapping step offset `t : ℕ` to `Fstar^[t] z₁`. -/
def autonomousRollout {Z : Type*} (Fstar : Z → Z) (z₁ : Z) : ℕ → Z := fun t ↦ Fstar^[t] z₁
theorem autonomousRollout_def {Z : Type*} (Fstar : Z → Z) (z₁ : Z) :
    autonomousRollout Fstar z₁ = fun t ↦ Fstar^[t] z₁ := by rfl
theorem autonomousRollout_eq_iterate {Z : Type*} (Fstar : Z → Z) (z₁ : Z) (t : ℕ) :
    autonomousRollout Fstar z₁ t = Fstar^[t] z₁ := by rfl
@[simp, grind =] theorem autonomousRollout_zero {Z : Type*} (Fstar : Z → Z) (z₁ : Z) :
    autonomousRollout Fstar z₁ 0 = z₁ := by rfl
@[simp, grind =] theorem autonomousRollout_succ {Z : Type*} (Fstar : Z → Z) (z₁ : Z) (t : ℕ) :
    autonomousRollout Fstar z₁ (t + 1) = Fstar (autonomousRollout Fstar z₁ t) :=
  Function.iterate_succ_apply' Fstar t z₁

/-- Under an invariant measure `μ`, the preimage of every measurable set `S` has measure `μ S`. -/
theorem invariant_measure_preimage_eq {Z : Type*} [MeasurableSpace Z] {Fstar : Z → Z}
    {μ : Measure Z} (hμ : MeasurePreserving Fstar μ μ) ⦃S : Set Z⦄ (hS : MeasurableSet S) :
    μ (Fstar ⁻¹' S) = μ S := hμ.measure_preimage hS.nullMeasurableSet

/-- If `μ` is invariant under `Fstar`, then `μ` is preserved by the `t`-step rollout map. -/
theorem measurePreserving_autonomousRollout {Z : Type*} [MeasurableSpace Z] {Fstar : Z → Z}
    {μ : Measure Z} (hμ : MeasurePreserving Fstar μ μ) (t : ℕ) :
    MeasurePreserving (fun z ↦ autonomousRollout Fstar z t) μ μ := hμ.iterate t

/-- Stationarity of observable expectations along free-running rollouts under an invariant `μ`. -/
theorem integral_autonomousRollout_eq {Z : Type*} [MeasurableSpace Z] {Fstar : Z → Z}
    {μ : Measure Z} (hμ : MeasurePreserving Fstar μ μ) (t : ℕ) {ψ : Z → ℝ}
    (hψ : AEStronglyMeasurable ψ μ) :
    ∫ z, ψ (autonomousRollout Fstar z t) ∂μ = ∫ z, ψ z ∂μ := by
  have ht := hμ.iterate t
  have hψ' : AEStronglyMeasurable ψ (Measure.map (Fstar^[t]) μ) := by rwa [ht.map_eq]
  simp only [autonomousRollout_eq_iterate]; rw [← integral_map ht.aemeasurable hψ', ht.map_eq]

/-! ### 2. AL-RNN architecture and piecewise-affine switching representation -/

/-- Parameters `θ = (a, W, h)` of an almost-linear RNN with `M` states and `P` gated units. -/
@[ext]
structure ALRNNParams (M P : ℕ) where
  /-- Diagonal entries of the linear recurrent matrix `A = \mathrm{diag}(a)`. -/
  a : Fin M → ℝ
  /-- Full recurrent weight matrix `W` acting on the partially ReLU-gated latent state. -/
  W : Matrix (Fin M) (Fin M) ℝ
  /-- Affine bias vector `h`. -/
  h : Fin M → ℝ

section ALRNN
variable {M P : ℕ}

/-- Diagonal linear recurrent matrix `A = \mathrm{diag}(a)` associated with `θ`. -/
def ALRNNParams.diagA (θ : ALRNNParams M P) : Matrix (Fin M) (Fin M) ℝ := diagonal θ.a
theorem ALRNNParams.diagA_def (θ : ALRNNParams M P) : θ.diagA = diagonal θ.a := by rfl
@[simp, grind =] theorem ALRNNParams.diagA_apply (θ : ALRNNParams M P) (i j : Fin M) :
    θ.diagA i j = if i = j then θ.a i else 0 := by rw [ALRNNParams.diagA_def, diagonal_apply]
@[simp, grind =] theorem ALRNNParams.diagA_mulVec_apply (θ : ALRNNParams M P) (z : Fin M → ℝ)
    (i : Fin M) : (θ.diagA *ᵥ z) i = θ.a i * z i := by rw [ALRNNParams.diagA_def, mulVec_diagonal]
/-- Symmetry of the diagonal recurrent matrix `A = \mathrm{diag}(a)`. -/
theorem ALRNNParams.isSymm_diagA (θ : ALRNNParams M P) : θ.diagA.IsSymm := isSymm_diagonal θ.a
@[simp] theorem ALRNNParams.transpose_diagA (θ : ALRNNParams M P) : (θ.diagA)ᵀ = θ.diagA :=
  θ.isSymm_diagA

/-- Partial ReLU `φ*` acting as identity on the first `M - P` coordinates and ReLU on the last
`P` coordinates. -/
def partialReLU (M P : ℕ) (z : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦ if i.val < M - P then z i else max (z i) 0
theorem partialReLU_def (M P : ℕ) (z : Fin M → ℝ) :
    partialReLU M P z = fun i ↦ if i.val < M - P then z i else max (z i) 0 := by rfl
@[simp, grind =] theorem partialReLU_apply (M P : ℕ) (z : Fin M → ℝ) (i : Fin M) :
    partialReLU M P z i = if i.val < M - P then z i else max (z i) 0 := by rfl
theorem partialReLU_of_lt (z : Fin M → ℝ) {i : Fin M} (hi : i.val < M - P) :
    partialReLU M P z i = z i := by simp [hi]
theorem partialReLU_of_ge (z : Fin M → ℝ) {i : Fin M} (hi : M - P ≤ i.val) :
    partialReLU M P z i = max (z i) 0 := by
  rw [partialReLU_apply]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr hi)

/-- One-step autonomous AL-RNN transition map `F_θ(z) = A z + W φ*(z) + h`. -/
def alrnnStep (θ : ALRNNParams M P) (z : Fin M → ℝ) : Fin M → ℝ :=
  θ.diagA *ᵥ z + θ.W *ᵥ partialReLU M P z + θ.h
theorem alrnnStep_def (θ : ALRNNParams M P) (z : Fin M → ℝ) :
    alrnnStep θ z = θ.diagA *ᵥ z + θ.W *ᵥ partialReLU M P z + θ.h := by rfl
@[simp, grind =] theorem alrnnStep_apply (θ : ALRNNParams M P) (z : Fin M → ℝ) (i : Fin M) :
    alrnnStep θ z i = θ.a i * z i + (θ.W *ᵥ partialReLU M P z) i + θ.h i := by
  simp [alrnnStep_def]

/-- Symbolic binary switching code `c ∈ {0, 1}^P` indexing the `2^P` linear regimes. -/
abbrev SwitchingCode (P : ℕ) : Type := Fin P → Bool
/-- An AL-RNN with `P` ReLU-gated coordinates has `2^P` symbolic switching codes. -/
theorem card_switchingCode (P : ℕ) : Fintype.card (SwitchingCode P) = 2 ^ P := by simp

/-- Induced binary switching code `c_j = 1{z_{M - P + j} > 0}` of a latent state `z ∈ ℝ^M`. -/
noncomputable def switchingCodeOf (hPM : P ≤ M) (z : Fin M → ℝ) : SwitchingCode P :=
  fun j ↦ @decide (0 < z ⟨M - P + j.val, by omega⟩) (Classical.propDecidable _)
theorem switchingCodeOf_def (hPM : P ≤ M) (z : Fin M → ℝ) :
    switchingCodeOf hPM z =
      fun j ↦ @decide (0 < z ⟨M - P + j.val, by omega⟩) (Classical.propDecidable _) := by rfl
@[simp, grind =] theorem switchingCodeOf_apply_eq_true_iff (hPM : P ≤ M) (z : Fin M → ℝ)
    (j : Fin P) : switchingCodeOf hPM z j = true ↔ 0 < z ⟨M - P + j.val, by omega⟩ := by
  rw [switchingCodeOf_def]; exact @decide_eq_true_iff _ (Classical.propDecidable _)
@[simp, grind =] theorem switchingCodeOf_apply_eq_false_iff (hPM : P ≤ M) (z : Fin M → ℝ)
    (j : Fin P) : switchingCodeOf hPM z j = false ↔ z ⟨M - P + j.val, by omega⟩ ≤ 0 := by
  rw [switchingCodeOf_def, @decide_eq_false_iff_not _ (Classical.propDecidable _), not_lt]

/-- Diagonal entries `(1, ..., 1, c_1, ..., c_P)` of the gate matrix `D(c)`. -/
def gateDiagEntry (hPM : P ≤ M) (c : SwitchingCode P) (i : Fin M) : ℝ :=
  if h : i.val < M - P then 1 else if c ⟨i.val - (M - P), by omega⟩ then 1 else 0
theorem gateDiagEntry_def (hPM : P ≤ M) (c : SwitchingCode P) (i : Fin M) :
    gateDiagEntry hPM c i =
      if h : i.val < M - P then 1 else if c ⟨i.val - (M - P), by omega⟩ then 1 else 0 := by rfl
theorem gateDiagEntry_of_lt (hPM : P ≤ M) (c : SwitchingCode P) {i : Fin M}
    (hi : i.val < M - P) : gateDiagEntry hPM c i = 1 := by simp [gateDiagEntry_def, hi]
theorem gateDiagEntry_of_ge (hPM : P ≤ M) (c : SwitchingCode P) {i : Fin M}
    (hi : M - P ≤ i.val) :
    gateDiagEntry hPM c i = if c ⟨i.val - (M - P), by omega⟩ then 1 else 0 := by
  have hnot : ¬ i.val < M - P := Nat.not_lt.mpr hi; simp [gateDiagEntry_def, hnot]
@[simp, grind =] theorem gateDiagEntry_mul_self (hPM : P ≤ M) (c : SwitchingCode P) (i : Fin M) :
    gateDiagEntry hPM c i * gateDiagEntry hPM c i = gateDiagEntry hPM c i := by
  rw [gateDiagEntry_def]; split_ifs <;> ring

/-- Diagonal gate matrix `D(c) = \mathrm{diag}(1, ..., 1, c_1, ..., c_P) ∈ ℝ^{M × M}`. -/
def gateMatrix (hPM : P ≤ M) (c : SwitchingCode P) : Matrix (Fin M) (Fin M) ℝ :=
  diagonal (gateDiagEntry hPM c)
theorem gateMatrix_def (hPM : P ≤ M) (c : SwitchingCode P) :
    gateMatrix hPM c = diagonal (gateDiagEntry hPM c) := by rfl
@[simp, grind =] theorem gateMatrix_apply (hPM : P ≤ M) (c : SwitchingCode P) (i j : Fin M) :
    gateMatrix hPM c i j = if i = j then gateDiagEntry hPM c i else 0 := by
  rw [gateMatrix_def, diagonal_apply]
@[simp, grind =] theorem gateMatrix_mulVec_apply (hPM : P ≤ M) (c : SwitchingCode P)
    (z : Fin M → ℝ) (i : Fin M) : (gateMatrix hPM c *ᵥ z) i = gateDiagEntry hPM c i * z i := by
  rw [gateMatrix_def, mulVec_diagonal]
/-- Every gate matrix `D(c)` is symmetric. -/
theorem isSymm_gateMatrix (hPM : P ≤ M) (c : SwitchingCode P) : (gateMatrix hPM c).IsSymm :=
  isSymm_diagonal (gateDiagEntry hPM c)
@[simp] theorem transpose_gateMatrix (hPM : P ≤ M) (c : SwitchingCode P) :
    (gateMatrix hPM c)ᵀ = gateMatrix hPM c := isSymm_gateMatrix hPM c
/-- Every gate matrix `D(c)` is an idempotent coordinate projector (`D(c)^2 = D(c)`). -/
@[simp, grind =] theorem gateMatrix_mul_self (hPM : P ≤ M) (c : SwitchingCode P) :
    gateMatrix hPM c * gateMatrix hPM c = gateMatrix hPM c := by
  rw [gateMatrix_def, diagonal_mul_diagonal]; ext i j; simp [diagonal_apply]

/-- Regime-specific linear Jacobian matrix `A + W D(c)` of an AL-RNN in regime `c`. -/
def regimeMatrix (θ : ALRNNParams M P) (hPM : P ≤ M) (c : SwitchingCode P) :
    Matrix (Fin M) (Fin M) ℝ := θ.diagA + θ.W * gateMatrix hPM c
theorem regimeMatrix_def (θ : ALRNNParams M P) (hPM : P ≤ M) (c : SwitchingCode P) :
    regimeMatrix θ hPM c = θ.diagA + θ.W * gateMatrix hPM c := by rfl
@[simp, grind =] theorem regimeMatrix_apply (θ : ALRNNParams M P) (hPM : P ≤ M)
    (c : SwitchingCode P) (i j : Fin M) :
    regimeMatrix θ hPM c i j =
      (if i = j then θ.a i else 0) + θ.W i j * gateDiagEntry hPM c j := by
  simp [regimeMatrix_def, gateMatrix_def]

/-- Affine transition map `(A + W D(c)) z + h` associated with fixed switching code `c`. -/
def regimeStep (θ : ALRNNParams M P) (hPM : P ≤ M) (c : SwitchingCode P) (z : Fin M → ℝ) :
    Fin M → ℝ := regimeMatrix θ hPM c *ᵥ z + θ.h
theorem regimeStep_def (θ : ALRNNParams M P) (hPM : P ≤ M) (c : SwitchingCode P)
    (z : Fin M → ℝ) : regimeStep θ hPM c z = regimeMatrix θ hPM c *ᵥ z + θ.h := by rfl
@[simp, grind =] theorem regimeStep_apply (θ : ALRNNParams M P) (hPM : P ≤ M)
    (c : SwitchingCode P) (z : Fin M → ℝ) (i : Fin M) :
    regimeStep θ hPM c z i = (regimeMatrix θ hPM c *ᵥ z) i + θ.h i := by rfl

/-- Applying the state-induced gate matrix `D(c(z))` to `z` reproduces `φ*(z)` at every `z ∈ ℝ^M`,
including points on the ReLU switching hyperplanes `z_i = 0`. -/
theorem gateMatrix_mulVec_eq_partialReLU (hPM : P ≤ M) (z : Fin M → ℝ) :
    gateMatrix hPM (switchingCodeOf hPM z) *ᵥ z = partialReLU M P z := by
  ext i; rw [gateMatrix_mulVec_apply, partialReLU_apply]
  by_cases hi : i.val < M - P
  · simp [gateDiagEntry_of_lt hPM _ hi, hi]
  · have hge : M - P ≤ i.val := Nat.le_of_not_lt hi
    rw [gateDiagEntry_of_ge hPM _ hge, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hi]
    have hfin : (⟨M - P + (i.val - (M - P)), by omega⟩ : Fin M) = i := Fin.ext (by dsimp; omega)
    by_cases hpos : 0 < z i
    · have hcode : switchingCodeOf hPM z ⟨i.val - (M - P), by omega⟩ = true := by
        rw [switchingCodeOf_apply_eq_true_iff, hfin]; exact hpos
      rw [hcode, max_eq_left (le_of_lt hpos)]; simp
    · have hle : z i ≤ 0 := le_of_not_gt hpos
      have hcode : switchingCodeOf hPM z ⟨i.val - (M - P), by omega⟩ = false := by
        rw [switchingCodeOf_apply_eq_false_iff, hfin]; exact hle
      rw [hcode, max_eq_right hle]; simp

/-- Exact piecewise-affine switching representation `F_θ(z) = (A + W D(c(z))) z + h`. -/
theorem alrnnStep_eq_piecewiseAffine (θ : ALRNNParams M P) (hPM : P ≤ M) (z : Fin M → ℝ) :
    alrnnStep θ z = (θ.diagA + θ.W * gateMatrix hPM (switchingCodeOf hPM z)) *ᵥ z + θ.h := by
  rw [alrnnStep_def, add_mulVec, ← mulVec_mulVec, gateMatrix_mulVec_eq_partialReLU]

/-- Equivalence between `alrnnStep` and `regimeStep` at the state-induced switching code. -/
theorem alrnnStep_eq_regimeStep (θ : ALRNNParams M P) (hPM : P ≤ M) (z : Fin M → ℝ) :
    alrnnStep θ z = regimeStep θ hPM (switchingCodeOf hPM z) z := by
  rw [regimeStep_def, regimeMatrix_def, alrnnStep_eq_piecewiseAffine]

end ALRNN

/-! ### 3. Observation projection, initialization embedding, GTF, and ITF rollouts -/

section ObservationAndForcing
variable {N M : ℕ}

/-- Linear observation projection `B = [I_N  0] ∈ ℝ^{N × M}` onto the first `N` coordinates. -/
def obsProj (hNM : N ≤ M) : Matrix (Fin N) (Fin M) ℝ :=
  of fun i j ↦ if Fin.castLE hNM i = j then 1 else 0
theorem obsProj_def (hNM : N ≤ M) :
    obsProj hNM = of fun i j ↦ if Fin.castLE hNM i = j then 1 else 0 := by rfl
@[simp, grind =] theorem obsProj_apply (hNM : N ≤ M) (i : Fin N) (j : Fin M) :
    obsProj hNM i j = if i.val = j.val then 1 else 0 := by simp [obsProj_def, Fin.ext_iff]
@[simp, grind =] theorem obsProj_mulVec_apply (hNM : N ≤ M) (z : Fin M → ℝ) (i : Fin N) :
    (obsProj hNM *ᵥ z) i = z ⟨i.val, by omega⟩ := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single (Fin.castLE hNM i)]
  · simp only [obsProj_apply, Fin.val_castLE, ↓reduceIte, one_mul]; exact congrArg z (Fin.ext rfl)
  · intro j hj; have hval : i.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm); simp [hval]
@[simp, grind =] theorem obsProj_transpose_mulVec_apply (hNM : N ≤ M) (x : Fin N → ℝ)
    (j : Fin M) : ((obsProj hNM)ᵀ *ᵥ x) j = if h : j.val < N then x ⟨j.val, h⟩ else 0 := by
  rw [mulVec, dotProduct]; split_ifs with hj
  · rw [Fintype.sum_eq_single ⟨j.val, hj⟩]
    · simp
    · intro i hi; have hval : i.val ≠ j.val := fun h ↦ hi (Fin.ext h); simp [hval]
  · apply Finset.sum_eq_zero; intro i _
    have hval : i.val ≠ j.val := by omega
    simp [hval]
/-- Right-inverse identity `B Bᵀ = I_N` for the observation projection. -/
@[simp, grind =] theorem obsProj_mul_transpose (hNM : N ≤ M) :
    obsProj hNM * (obsProj hNM)ᵀ = 1 := by
  ext i k; rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_eq_single (Fin.castLE hNM i)]
  · simp [Fin.ext_iff, eq_comm]
  · intro j hj; have hij : i.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm); simp [hij]

/-- Complementary unobserved projector `M = I_M - Bᵀ B ∈ ℝ^{M × M}` zeroing the first `N` rows. -/
def unobsProj (hNM : N ≤ M) : Matrix (Fin M) (Fin M) ℝ := 1 - (obsProj hNM)ᵀ * obsProj hNM
theorem unobsProj_def (hNM : N ≤ M) : unobsProj hNM = 1 - (obsProj hNM)ᵀ * obsProj hNM := by rfl
/-- Explicit diagonal representation `M = \mathrm{diag}(0, ..., 0, 1, ..., 1)`. -/
theorem unobsProj_eq_diagonal (hNM : N ≤ M) :
    unobsProj hNM = diagonal fun i : Fin M ↦ if i.val < N then 0 else 1 := by
  ext i j
  rw [unobsProj_def, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, diagonal_apply]
  split_ifs with hij hi
  · subst hij; rw [Fintype.sum_eq_single ⟨i.val, hi⟩]
    · simp
    · intro k hk; have hval : k.val ≠ i.val := fun h ↦ hk (Fin.ext h); simp [hval]
  · subst hij
    have hsum : (∑ k : Fin N, (obsProj hNM)ᵀ i k * obsProj hNM k i) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hval : k.val ≠ i.val := by omega
        simp [hval]
    rw [hsum, sub_zero]
  · have hsum : (∑ k : Fin N, (obsProj hNM)ᵀ i k * obsProj hNM k j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : k.val = i.val
        · have hkj : k.val ≠ j.val := fun h ↦ hij (Fin.ext (hki.symm.trans h)); simp [hkj]
        · simp [hki]
    rw [hsum, sub_zero]
@[simp, grind =] theorem unobsProj_apply (hNM : N ≤ M) (i j : Fin M) :
    unobsProj hNM i j = if i = j then (if i.val < N then 0 else 1) else 0 := by
  rw [unobsProj_eq_diagonal, diagonal_apply]
@[simp, grind =] theorem unobsProj_mulVec_apply (hNM : N ≤ M) (z : Fin M → ℝ) (i : Fin M) :
    (unobsProj hNM *ᵥ z) i = if i.val < N then 0 else z i := by
  rw [unobsProj_eq_diagonal, mulVec_diagonal]; split_ifs <;> ring
/-- Symmetry of the unobserved projector `M`. -/
theorem isSymm_unobsProj (hNM : N ≤ M) : (unobsProj hNM).IsSymm := by
  rw [unobsProj_eq_diagonal]; exact isSymm_diagonal _
@[simp] theorem transpose_unobsProj (hNM : N ≤ M) : (unobsProj hNM)ᵀ = unobsProj hNM :=
  isSymm_unobsProj hNM
/-- Idempotence `M^2 = M` of the unobserved projector. -/
@[simp, grind =] theorem unobsProj_mul_self (hNM : N ≤ M) :
    unobsProj hNM * unobsProj hNM = unobsProj hNM := by
  rw [unobsProj_eq_diagonal, diagonal_mul_diagonal]
  ext i j; rw [diagonal_apply, diagonal_apply]; split_ifs <;> ring
/-- Orthogonality `B M = 0` between the observation projection and unobserved projector. -/
@[simp, grind =] theorem obsProj_mul_unobsProj (hNM : N ≤ M) :
    obsProj hNM * unobsProj hNM = 0 := by
  rw [unobsProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    obsProj_mul_transpose, Matrix.one_mul, sub_self]
@[simp, grind =] theorem unobsProj_mul_transpose_obsProj (hNM : N ≤ M) :
    unobsProj hNM * (obsProj hNM)ᵀ = 0 := by
  rw [← transpose_unobsProj, ← transpose_mul, obsProj_mul_unobsProj, transpose_zero]

/-- Identity teacher forcing overwrite `z̃ = z + Bᵀ (x - B z)`. -/
def itfOverwrite (hNM : N ≤ M) (z : Fin M → ℝ) (x : Fin N → ℝ) : Fin M → ℝ :=
  z + (obsProj hNM)ᵀ *ᵥ (x - obsProj hNM *ᵥ z)
theorem itfOverwrite_def (hNM : N ≤ M) (z : Fin M → ℝ) (x : Fin N → ℝ) :
    itfOverwrite hNM z x = z + (obsProj hNM)ᵀ *ᵥ (x - obsProj hNM *ᵥ z) := by rfl
/-- Projector decomposition `z̃ = M z + Bᵀ x` of the ITF state overwrite. -/
theorem itfOverwrite_eq_unobsProj_add (hNM : N ≤ M) (z : Fin M → ℝ) (x : Fin N → ℝ) :
    itfOverwrite hNM z x = unobsProj hNM *ᵥ z + (obsProj hNM)ᵀ *ᵥ x := by
  rw [itfOverwrite_def, unobsProj_def, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec]; abel
@[simp, grind =] theorem itfOverwrite_apply (hNM : N ≤ M) (z : Fin M → ℝ) (x : Fin N → ℝ)
    (i : Fin M) : itfOverwrite hNM z x i = if h : i.val < N then x ⟨i.val, h⟩ else z i := by
  rw [itfOverwrite_eq_unobsProj_add, Pi.add_apply, unobsProj_mulVec_apply,
    obsProj_transpose_mulVec_apply]
  by_cases hi : i.val < N <;> simp [hi]
/-- Overwriting observed coordinates ensures `B z̃ = x`. -/
@[simp, grind =] theorem obsProj_mulVec_itfOverwrite (hNM : N ≤ M) (z : Fin M → ℝ)
    (x : Fin N → ℝ) : obsProj hNM *ᵥ itfOverwrite hNM z x = x := by ext i; simp [i.isLt]
/-- Unobserved coordinates `i ≥ N` are preserved under `itfOverwrite`. -/
theorem itfOverwrite_unobs_eq (hNM : N ≤ M) (z : Fin M → ℝ) (x : Fin N → ℝ) {i : Fin M}
    (hi : N ≤ i.val) : itfOverwrite hNM z x i = z i := by
  have hnot : ¬ i.val < N := Nat.not_lt.mpr hi; simp [hnot]

/-- Learned linear initialization embedding `z₁ = \mathrm{itfOverwrite}(E x₁, x₁)`. -/
def initEmbed (hNM : N ≤ M) (E : Matrix (Fin M) (Fin N) ℝ) (x₁ : Fin N → ℝ) : Fin M → ℝ :=
  itfOverwrite hNM (E *ᵥ x₁) x₁
theorem initEmbed_def (hNM : N ≤ M) (E : Matrix (Fin M) (Fin N) ℝ) (x₁ : Fin N → ℝ) :
    initEmbed hNM E x₁ = itfOverwrite hNM (E *ᵥ x₁) x₁ := by rfl
@[simp, grind =] theorem initEmbed_apply (hNM : N ≤ M) (E : Matrix (Fin M) (Fin N) ℝ)
    (x₁ : Fin N → ℝ) (i : Fin M) :
    initEmbed hNM E x₁ i = if h : i.val < N then x₁ ⟨i.val, h⟩ else (E *ᵥ x₁) i := by
  simp [initEmbed_def]
/-- The learned initialization embedding matches the initial observation (`B z₁ = x₁`). -/
@[simp, grind =] theorem obsProj_mulVec_initEmbed (hNM : N ≤ M) (E : Matrix (Fin M) (Fin N) ℝ)
    (x₁ : Fin N → ℝ) : obsProj hNM *ᵥ initEmbed hNM E x₁ = x₁ := by
  rw [initEmbed_def, obsProj_mulVec_itfOverwrite]
/-- On unobserved coordinates `i ≥ N`, `initEmbed` agrees with the linear map `E x₁`. -/
theorem initEmbed_unobs_eq (hNM : N ≤ M) (E : Matrix (Fin M) (Fin N) ℝ) (x₁ : Fin N → ℝ)
    {i : Fin M} (hi : N ≤ i.val) : initEmbed hNM E x₁ i = (E *ᵥ x₁) i :=
  itfOverwrite_unobs_eq hNM (E *ᵥ x₁) x₁ hi

/-- Generalized teacher forcing linear interpolation `(1 - α) z + α z̃`. -/
def gtfMix (α : ℝ) (z zTilde : Fin M → ℝ) : Fin M → ℝ := (1 - α) • z + α • zTilde
theorem gtfMix_def (α : ℝ) (z zTilde : Fin M → ℝ) :
    gtfMix α z zTilde = (1 - α) • z + α • zTilde := by rfl
@[simp, grind =] theorem gtfMix_apply (α : ℝ) (z zTilde : Fin M → ℝ) (i : Fin M) :
    gtfMix α z zTilde i = (1 - α) * z i + α * zTilde i := by rfl
@[simp, grind =] theorem gtfMix_zero (z zTilde : Fin M → ℝ) : gtfMix 0 z zTilde = z := by
  simp [gtfMix_def]
@[simp, grind =] theorem gtfMix_one (z zTilde : Fin M → ℝ) : gtfMix 1 z zTilde = zTilde := by
  simp [gtfMix_def]

/-- Sparse teacher-forcing intervention schedule `𝒯_τ = {t ∈ ℕ | 0 < t ∧ τ ∣ t}`. -/
def forcingTimes (τ : ℕ) : Set ℕ := {t : ℕ | 0 < t ∧ τ ∣ t}
theorem forcingTimes_def (τ : ℕ) : forcingTimes τ = {t : ℕ | 0 < t ∧ τ ∣ t} := by rfl
@[simp, grind =] theorem mem_forcingTimes_iff {τ t : ℕ} :
    t ∈ forcingTimes τ ↔ 0 < t ∧ τ ∣ t := by rfl
@[simp] theorem forcingTimes_zero : forcingTimes 0 = ∅ := by ext t; simp; omega

/-- Post-intervention latent state `z̄_t` applying `itfOverwrite` when `t ∈ 𝒯_τ`. -/
def itfIntervene (hNM : N ≤ M) (τ : ℕ) (t : ℕ) (z : Fin M → ℝ) (x : Fin N → ℝ) : Fin M → ℝ :=
  if 0 < t ∧ τ ∣ t then itfOverwrite hNM z x else z
theorem itfIntervene_def (hNM : N ≤ M) (τ : ℕ) (t : ℕ) (z : Fin M → ℝ) (x : Fin N → ℝ) :
    itfIntervene hNM τ t z x = if 0 < t ∧ τ ∣ t then itfOverwrite hNM z x else z := by rfl
@[simp, grind =] theorem itfIntervene_apply (hNM : N ≤ M) (τ : ℕ) (t : ℕ) (z : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin M) :
    itfIntervene hNM τ t z x i = if 0 < t ∧ τ ∣ t then itfOverwrite hNM z x i else z i := by
  rw [itfIntervene_def]; split_ifs <;> rfl
theorem itfIntervene_of_mem (hNM : N ≤ M) {τ t : ℕ} (ht : t ∈ forcingTimes τ) (z : Fin M → ℝ)
    (x : Fin N → ℝ) : itfIntervene hNM τ t z x = itfOverwrite hNM z x := by
  rw [itfIntervene_def, mem_forcingTimes_iff] at *
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
theorem itfIntervene_of_notMem (hNM : N ≤ M) {τ t : ℕ} (ht : t ∉ forcingTimes τ) (z : Fin M → ℝ)
    (x : Fin N → ℝ) : itfIntervene hNM τ t z x = z := by
  rw [itfIntervene_def, mem_forcingTimes_iff] at *
  exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem ht
@[simp, grind =] theorem itfIntervene_zero_period (hNM : N ≤ M) (t : ℕ) (z : Fin M → ℝ)
    (x : Fin N → ℝ) : itfIntervene hNM 0 t z x = z := by apply itfIntervene_of_notMem; simp

end ObservationAndForcing

/-! ### 4. 1-indexed ITF rollout, MSE loss, and generalized Bayes (Gibbs) posterior -/

section Rollout
variable {N M P : ℕ}

/-- 1-indexed identity teacher-forced AL-RNN trajectory `z_t` initialized at `z_1 = z₁` and
evolving via `z_{t+1} = F_θ(z̄_t)` for `t ≥ 1` (with `t = 0` anchored at `z₁`). -/
def itfRollout (hNM : N ≤ M) (θ : ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ)
    (x : ℕ → Fin N → ℝ) : ℕ → Fin M → ℝ
  | 0 => z₁
  | 1 => z₁
  | k + 2 =>
      alrnnStep θ (itfIntervene hNM τ (k + 1) (itfRollout hNM θ τ z₁ x (k + 1)) (x (k + 1)))
@[simp, grind =] theorem itfRollout_zero (hNM : N ≤ M) (θ : ALRNNParams M P) (τ : ℕ)
    (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) : itfRollout hNM θ τ z₁ x 0 = z₁ := by rfl
@[simp, grind =] theorem itfRollout_one (hNM : N ≤ M) (θ : ALRNNParams M P) (τ : ℕ)
    (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) : itfRollout hNM θ τ z₁ x 1 = z₁ := by rfl
@[simp, grind =] theorem itfRollout_succ_of_one_le (hNM : N ≤ M) (θ : ALRNNParams M P) (τ : ℕ)
    (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    itfRollout hNM θ τ z₁ x (t + 1) =
      alrnnStep θ (itfIntervene hNM τ t (itfRollout hNM θ τ z₁ x t) (x t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

/-- When `τ = 0` (`𝒯_0 = ∅`), `itfRollout` reduces to the unforced autonomous AL-RNN rollout. -/
theorem itfRollout_zero_period (hNM : N ≤ M) (θ : ALRNNParams M P) (z₁ : Fin M → ℝ)
    (x : ℕ → Fin N → ℝ) (t : ℕ) :
    itfRollout hNM θ 0 z₁ x t = autonomousRollout (alrnnStep θ) z₁ (t - 1) := by
  match t with
  | 0 | 1 => simp
  | k + 2 =>
    have hk : 1 ≤ k + 1 := by omega
    rw [itfRollout_succ_of_one_le hNM θ 0 z₁ x hk, itfIntervene_zero_period,
      itfRollout_zero_period hNM θ z₁ x (k + 1)]
    have hsub : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
    rw [hsub, autonomousRollout_succ]

/-- Empirical mean-squared one-step observation prediction loss `ℒ_ITF(θ; x_{1:T})`. -/
noncomputable def itfLoss (hNM : N ≤ M) (θ : ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ)
    (x : ℕ → Fin N → ℝ) (T : ℕ) : ℝ :=
  ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
    ‖WithLp.toLp 2 (obsProj hNM *ᵥ itfRollout hNM θ τ z₁ x (t + 1) - x (t + 1))‖ ^ 2
theorem itfLoss_def (hNM : N ≤ M) (θ : ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ)
    (x : ℕ → Fin N → ℝ) (T : ℕ) :
    itfLoss hNM θ τ z₁ x T = ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
      ‖WithLp.toLp 2 (obsProj hNM *ᵥ itfRollout hNM θ τ z₁ x (t + 1) - x (t + 1))‖ ^ 2 := by rfl

/-- Coordinatewise sum-of-squares expansion of the ITF empirical MSE loss. -/
theorem itfLoss_eq_sum_sq (hNM : N ≤ M) (θ : ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ)
    (x : ℕ → Fin N → ℝ) (T : ℕ) :
    itfLoss hNM θ τ z₁ x T = ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
      ∑ i : Fin N, ((obsProj hNM *ᵥ itfRollout hNM θ τ z₁ x (t + 1)) i - x (t + 1) i) ^ 2 := by
  rw [itfLoss_def]; congr 1; apply Finset.sum_congr rfl fun t _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of the ITF empirical MSE loss. -/
theorem itfLoss_nonneg (hNM : N ≤ M) (θ : ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ)
    (x : ℕ → Fin N → ℝ) (T : ℕ) : 0 ≤ itfLoss hNM θ τ z₁ x T := by
  rw [itfLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end Rollout

section Gibbs
variable {Θ : Type*} [MeasurableSpace Θ] {N M P : ℕ}

/-- Generalized Bayes (Gibbs) posterior `π_ITF(dθ | x) ∝ exp(-β ℒ_ITF(θ; x)) π₀(dθ)`. -/
noncomputable def itfGibbsPosterior (hNM : N ≤ M) (π₀ : Measure Θ) (β : ℝ)
    (paramMap : Θ → ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) (T : ℕ) :
    Measure Θ :=
  ProbabilityTheory.gibbsPosterior π₀ (fun θ ↦ β * itfLoss hNM (paramMap θ) τ z₁ x T)
theorem itfGibbsPosterior_def (hNM : N ≤ M) (π₀ : Measure Θ) (β : ℝ)
    (paramMap : Θ → ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) (T : ℕ) :
    itfGibbsPosterior hNM π₀ β paramMap τ z₁ x T =
      ProbabilityTheory.gibbsPosterior π₀ (fun θ ↦ β * itfLoss hNM (paramMap θ) τ z₁ x T) := by
  rfl

/-- Radon–Nikodym integral representation of `itfGibbsPosterior`. -/
theorem itfGibbsPosterior_apply (hNM : N ≤ M) (π₀ : Measure Θ) (β : ℝ)
    (paramMap : Θ → ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) (T : ℕ)
    {s : Set Θ} (hs : MeasurableSet s) :
    itfGibbsPosterior hNM π₀ β paramMap τ z₁ x T s =
      ∫⁻ θ in s, ENNReal.ofReal
        (ProbabilityTheory.gibbsDensity π₀
          (fun θ' ↦ β * itfLoss hNM (paramMap θ') τ z₁ x T) θ) ∂π₀ :=
  ProbabilityTheory.gibbsPosterior_apply π₀ _ hs

private lemma integrable_exp_neg_beta_itfLoss (hNM : N ≤ M) (π₀ : Measure Θ)
    [IsFiniteMeasure π₀] {β : ℝ} (hβ : 0 ≤ β) {paramMap : Θ → ALRNNParams M P} {τ : ℕ}
    {z₁ : Fin M → ℝ} {x : ℕ → Fin N → ℝ} {T : ℕ}
    (hmeas : Measurable (fun θ ↦ itfLoss hNM (paramMap θ) τ z₁ x T)) :
    Integrable (fun θ ↦ Real.exp (-(β * itfLoss hNM (paramMap θ) τ z₁ x T))) π₀ := by
  have hL := ProbabilityTheory.integrable_weightedGibbsLikelihood (ψ₀ := π₀)
    (A := fun _ : Θ ↦ (1 : ℝ)) (Φ := fun θ ↦ β * itfLoss hNM (paramMap θ) τ z₁ x T)
    (integrable_const (1 : ℝ)) (hmeas.const_mul β).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ ↦ mul_nonneg hβ (itfLoss_nonneg hNM _ τ z₁ x T))
  simpa [ProbabilityTheory.weightedGibbsLikelihood_def] using hL

/-- Positivity of the Gibbs normalizing partition function for the ITF loss (`β ≥ 0`). -/
theorem gibbsPartition_itfLoss_pos (hNM : N ≤ M) (π₀ : Measure Θ) [IsFiniteMeasure π₀]
    [NeZero π₀] {β : ℝ} (hβ : 0 ≤ β) {paramMap : Θ → ALRNNParams M P} {τ : ℕ}
    {z₁ : Fin M → ℝ} {x : ℕ → Fin N → ℝ} {T : ℕ}
    (hmeas : Measurable (fun θ ↦ itfLoss hNM (paramMap θ) τ z₁ x T)) :
    0 < ProbabilityTheory.gibbsPartition π₀ (fun θ ↦ β * itfLoss hNM (paramMap θ) τ z₁ x T) :=
  ProbabilityTheory.gibbsPartition_pos (integrable_exp_neg_beta_itfLoss hNM π₀ hβ hmeas)

/-- Well-definedness of `itfGibbsPosterior` as a probability measure under a probability prior
`π₀`, `β ≥ 0`, and measurable ITF loss. -/
theorem isProbabilityMeasure_itfGibbsPosterior (hNM : N ≤ M) (π₀ : Measure Θ)
    [IsProbabilityMeasure π₀] {β : ℝ} (hβ : 0 ≤ β) {paramMap : Θ → ALRNNParams M P} {τ : ℕ}
    {z₁ : Fin M → ℝ} {x : ℕ → Fin N → ℝ} {T : ℕ}
    (hmeas : Measurable (fun θ ↦ itfLoss hNM (paramMap θ) τ z₁ x T)) :
    IsProbabilityMeasure (itfGibbsPosterior hNM π₀ β paramMap τ z₁ x T) :=
  ProbabilityTheory.isProbabilityMeasure_gibbsPosterior
    (integrable_exp_neg_beta_itfLoss hNM π₀ hβ hmeas)

end Gibbs

end Papers.arxiv_2604_25904
