module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Depen Morwani, Alexandru Meterez, Pranav
   Nair, Sham Kakade, "Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum
   Methods", arXiv:2606.19179 (v1), https://arxiv.org/abs/2606.19179. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Papers.arxiv_2606_19179.BlockSpectrum
public import Papers.arxiv_2606_19179.GaussianFourthMoment
public import Papers.arxiv_2606_19179.SpectralSetup

/-!
# Heavy Ball Momentum Covariance Operators, Deterministic Band, and Secular Equation

Stochastic Heavy Ball (HB) state-space updates, bridge to `Optimization.heavyBallStep` and
`Optimization.heavyBallCompanion`, minibatch Gaussian covariance operators, Krein–Rutman
eigenpairs, symmetric reduction, eigenbasis diagonalization, deterministic stability band, and
secular equation bounds (`arXiv:2606.19179v1`), proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2606.19179».hbBufferStep`, `Papers.«arxiv-2606.19179».hbStochMat_mulVec`,
  `Papers.«arxiv-2606.19179».hbStochOp`, `Papers.«arxiv-2606.19179».expected_hbStochMat_congr_eq`.
- `Papers.«arxiv-2606.19179».hb_kreinRutman`, `Papers.«arxiv-2606.19179».hb_full_eq_symm`,
  `Papers.«arxiv-2606.19179».lem_HB_det_band_gelfand`,
  `Papers.«arxiv-2606.19179».hb_secular_le_one_of_stable`,
  `Papers.«arxiv-2606.19179».hbSpectralRadius`, `Papers.«arxiv-2606.19179».hbOptimalSpectralRadius`.

## Source correspondence
`main.tex` (`arXiv:2606.19179v1`): Section 3 (lines 394–398),
Section 4.1 (lines 410–483), and Appendix A.2–A.6 (lines 687–1182).

## Formalization notes
- Equations `\eqref{eq:secular-exact}` (line 753) and `\eqref{eq:sec-function}` (line 940) write
  `1 - c \lambda_i^2 \phi_i(s)` (`hbSecularFnPaper`), omitting `/ B` in `hbSecularFnExact`.
-/
@[expose] public section
namespace Papers.arxiv_2606_19179
open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Matrix MatrixOrder BigOperators
/-- One step of the momentum-buffer Heavy Ball update `(μ_{t-1}, w_t) ↦ (μ_t, w_{t+1})`. -/
def hbBufferStep {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (η β : ℝ) (p : E × E) :
    E × E := let μ' := β • p.1 + (1 - β) • g p.2; (μ', p.2 - η • μ')
lemma hbBufferStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (η β : ℝ) (p) :
    hbBufferStep g η β p =
      (β • p.1 + (1 - β) • g p.2, p.2 - η • (β • p.1 + (1 - β) • g p.2)) := rfl
@[simp] lemma hbBufferStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (η β : ℝ)
    (μ w : E) : hbBufferStep g η β (μ, w) =
      (β • μ + (1 - β) • g w, w - η • (β • μ + (1 - β) • g w)) := rfl
/-- Equivalence of `hbBufferStep` and `Optimization.heavyBallStep` when `w - wPrev = -(η • μ)`. -/
theorem hbBufferStep_eq_heavyBallStep {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E)
    (η β : ℝ) (μ w wPrev : E) (hinv : w - wPrev = -(η • μ)) :
    (hbBufferStep g η β (μ, w)).2 = (Optimization.heavyBallStep g (η * (1 - β)) β (w, wPrev)).1 ∧
      (hbBufferStep g η β (μ, w)).2 - w = -(η • (hbBufferStep g η β (μ, w)).1) := by
  have hβμ : η • (β • μ) = -(β • (w - wPrev)) := by
    rw [smul_comm η β μ, ← neg_neg (η • μ), ← hinv, smul_neg]
  exact ⟨by simp only [hbBufferStep_apply, Optimization.heavyBallStep_fst, smul_add, hβμ,
    smul_smul]; abel, by simp only [hbBufferStep_apply]; abel⟩
variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
/-- Stacked state vector `[u; v] : Fin 2 × Fin d → ℝ`. -/
def hbPairVec (u v : EuclideanSpace ℝ (Fin d)) : Fin 2 × Fin d → ℝ :=
  fun p ↦ match p.1 with | 0 => u.ofLp p.2 | 1 => v.ofLp p.2
lemma hbPairVec_def (u v : EuclideanSpace ℝ (Fin d)) :
    hbPairVec u v = fun p ↦ match p.1 with | 0 => u.ofLp p.2 | 1 => v.ofLp p.2 := rfl
@[simp] lemma hbPairVec_apply (u v : EuclideanSpace ℝ (Fin d)) (p : Fin 2 × Fin d) :
    hbPairVec u v p = match p.1 with | 0 => u.ofLp p.2 | 1 => v.ofLp p.2 := rfl
/-- Block `2 × 2` matrix on `Fin 2 × Fin d` assembled from four `d × d` blocks. -/
def hbTwoBlockMat (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => M₀₀ p.2 q.2 | 0, 1 => M₀₁ p.2 q.2 | 1, 0 => M₁₀ p.2 q.2 | 1, 1 => M₁₁ p.2 q.2
lemma hbTwoBlockMat_def (M₀₀ : Matrix (Fin d) (Fin d) ℝ) (M₀₁ M₁₀ M₁₁) :
    hbTwoBlockMat M₀₀ M₀₁ M₁₀ M₁₁ = Matrix.of fun p q ↦ match p.1, q.1 with
      | 0, 0 => M₀₀ p.2 q.2 | 0, 1 => M₀₁ p.2 q.2 | 1, 0 => M₁₀ p.2 q.2 | 1, 1 => M₁₁ p.2 q.2 := rfl
@[simp] lemma hbTwoBlockMat_apply (M₀₀ : Matrix (Fin d) (Fin d) ℝ) (M₀₁ M₁₀ M₁₁ p q) :
    hbTwoBlockMat M₀₀ M₀₁ M₁₀ M₁₁ p q = match p.1, q.1 with
      | 0, 0 => M₀₀ p.2 q.2 | 0, 1 => M₀₁ p.2 q.2 | 1, 0 => M₁₀ p.2 q.2 | 1, 1 => M₁₁ p.2 q.2 := rfl
@[simp] theorem hbTwoBlockMat_transpose (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix (Fin d) (Fin d) ℝ) :
    (hbTwoBlockMat M₀₀ M₀₁ M₁₀ M₁₁)ᵀ = hbTwoBlockMat M₀₀ᵀ M₁₀ᵀ M₀₁ᵀ M₁₁ᵀ := by
  ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;> rfl
theorem hbTwoBlockMat_mul (A₀₀ A₀₁ A₁₀ A₁₁ B₀₀ B₀₁ B₁₀ B₁₁ : Matrix (Fin d) (Fin d) ℝ) :
    hbTwoBlockMat A₀₀ A₀₁ A₁₀ A₁₁ * hbTwoBlockMat B₀₀ B₀₁ B₁₀ B₁₁ =
      hbTwoBlockMat (A₀₀ * B₀₀ + A₀₁ * B₁₀) (A₀₀ * B₀₁ + A₀₁ * B₁₁)
        (A₁₀ * B₀₀ + A₁₁ * B₁₀) (A₁₀ * B₀₁ + A₁₁ * B₁₁) := by
  ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
@[simp] theorem hbTwoBlockMat_one_zero_zero_one :
    hbTwoBlockMat (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 1 = 1 := by
  ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;> simp [Matrix.one_apply]
/-- Stochastic Heavy Ball transition matrix on `Fin 2 × Fin d`. -/
noncomputable def hbStochMat (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (η β : ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := hbTwoBlockMat
  ((1 + β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (η * (1 - β)) • minibatchCovMatrix B ω) ((-β) • 1) 1 0
lemma hbStochMat_def (B) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (η β) : hbStochMat B ω η β =
    hbTwoBlockMat ((1 + β) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (η * (1 - β)) • minibatchCovMatrix B ω) ((-β) • 1) 1 0 := rfl
@[simp] lemma hbStochMat_apply (B) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (η β p q) :
    hbStochMat B ω η β p q = hbTwoBlockMat ((1 + β) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (η * (1 - β)) • minibatchCovMatrix B ω) ((-β) • 1) 1 0 p q := rfl
/-- Deterministic Heavy Ball transition matrix on `Fin 2 × Fin d`. -/
def hbDetMat (H : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  hbTwoBlockMat ((1 + β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (η * (1 - β)) • H) ((-β) • 1) 1 0
lemma hbDetMat_def (H : Matrix (Fin d) (Fin d) ℝ) (η β) : hbDetMat H η β = hbTwoBlockMat
    ((1 + β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (η * (1 - β)) • H) ((-β) • 1) 1 0 := rfl
@[simp] lemma hbDetMat_apply (H : Matrix (Fin d) (Fin d) ℝ) (η β p q) : hbDetMat H η β p q =
    hbTwoBlockMat ((1 + β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (η * (1 - β)) • H)
      ((-β) • 1) 1 0 p q := rfl
/-- Zero-mean minibatch noise transition matrix `hbStochMat B ω η β - hbDetMat H η β`. -/
noncomputable def hbNoiseMat (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  hbTwoBlockMat ((-(η * (1 - β))) • (minibatchCovMatrix B ω - H)) 0 0 0
lemma hbNoiseMat_def (B) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (H η β) : hbNoiseMat B ω H η β =
    hbTwoBlockMat ((-(η * (1 - β))) • (minibatchCovMatrix B ω - H)) 0 0 0 := rfl
@[simp] lemma hbNoiseMat_apply (B) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (H η β p q) :
    hbNoiseMat B ω H η β p q =
      hbTwoBlockMat ((-(η * (1 - β))) • (minibatchCovMatrix B ω - H)) 0 0 0 p q := rfl
theorem hbStochMat_eq_add (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ) :
    hbStochMat B ω η β = hbDetMat H η β + hbNoiseMat B ω H η β := by
  ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;> simp [Matrix.one_apply]; ring
/-- State-pair matrix-vector recursion for stochastic Heavy Ball on minibatch gradients. -/
theorem hbStochMat_mulVec (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (η β : ℝ)
    (w wPrev wStar : EuclideanSpace ℝ (Fin d)) :
    let g := fun v ↦ (minibatchCovMatrix B ω).toEuclideanLin (v - wStar)
    hbStochMat B ω η β *ᵥ hbPairVec (w - wStar) (wPrev - wStar) =
      hbPairVec ((Optimization.heavyBallStep g (η * (1 - β)) β (w, wPrev)).1 - wStar)
        (w - wStar) := by
  intro g; ext ⟨r, i⟩; fin_cases r
  · have hg : (g w).ofLp i = ∑ x, minibatchCovMatrix B ω i x * (w.ofLp x - wStar.ofLp x) := by
      simp [g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hbStochMat_apply,
      hbTwoBlockMat_apply, hbPairVec_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Optimization.heavyBallStep_fst, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul]; simp [hg]; ring
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
/-- Top-left `d × d` block `S (0, ·) (0, ·)` of a `2d × 2d` block matrix. -/
def hbTopLeft (S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ S (0, i) (0, j)
lemma hbTopLeft_def (S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) :
    hbTopLeft S = Matrix.of fun i j ↦ S (0, i) (0, j) := rfl
@[simp] lemma hbTopLeft_apply (S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (i j) :
    hbTopLeft S i j = S (0, i) (0, j) := rfl
theorem hbTopLeft_isSymm {S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ} (hS : S.IsSymm) :
    (hbTopLeft S).IsSymm := by ext i j; exact congrFun (congrFun hS (0, i)) (0, j)
theorem hbTopLeft_posSemidef {S : Matrix.SymmFrobenius (Fin 2 × Fin d)}
    (hS : S ∈ (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d)))) :
    (hbTopLeft S.toMatrix).PosSemidef := by
  rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff] at hS
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hbTopLeft_isSymm S.isSymm_toMatrix)) fun v ↦ ?_
  let v2 : Fin 2 × Fin d → ℝ := fun p ↦ if p.1 = 0 then v p.2 else 0
  exact (show star v2 ⬝ᵥ (S.toMatrix *ᵥ v2) = star v ⬝ᵥ (hbTopLeft S.toMatrix *ᵥ v) by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, v2]) ▸ hS.dotProduct_mulVec_nonneg v2
theorem isSymm_hbTwoBlockMat_zero {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    (hbTwoBlockMat M 0 0 0).IsSymm := by
  rw [Matrix.IsSymm, hbTwoBlockMat_transpose, hM.eq, Matrix.transpose_zero]
theorem posSemidef_hbTwoBlockMat_zero {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    (hbTwoBlockMat M 0 0 0).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hbTwoBlockMat_zero hM.1.isSymm)) fun w ↦ ?_
  exact (show star w ⬝ᵥ (hbTwoBlockMat M 0 0 0 *ᵥ w) = star (fun i ↦ w (0, i)) ⬝ᵥ
      (M *ᵥ fun i ↦ w (0, i)) by simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Fin.sum_univ_two]) ▸ hM.dotProduct_mulVec_nonneg (fun i ↦ w (0, i))
/-- Continuous linear functional `S ↦ Tr(H * hbTopLeft S.toMatrix)`. -/
noncomputable def hbTraceTopLeftCLM (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun S ↦ (H * hbTopLeft S.toMatrix).trace
    map_add' := fun S₁ S₂ ↦ by rw [show hbTopLeft (S₁ + S₂).toMatrix = hbTopLeft S₁.toMatrix +
      hbTopLeft S₂.toMatrix by ext i j; simp, Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun c S ↦ by rw [show hbTopLeft (c • S).toMatrix = c • hbTopLeft S.toMatrix by
      ext i j; simp, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul] }
lemma hbTraceTopLeftCLM_def (H : Matrix (Fin d) (Fin d) ℝ) (S) :
    hbTraceTopLeftCLM H S = (H * hbTopLeft S.toMatrix).trace := rfl
@[simp] lemma hbTraceTopLeftCLM_apply (H : Matrix (Fin d) (Fin d) ℝ) (S) :
    hbTraceTopLeftCLM H S = (H * hbTopLeft S.toMatrix).trace := rfl
/-- Deterministic (`B = ∞`) Heavy Ball covariance congruence operator. -/
noncomputable def hbDetSymmOp (H : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  congrSymmCLM (hbDetMat H η β)
lemma hbDetSymmOp_def (H : Matrix (Fin d) (Fin d) ℝ) (η β) :
    hbDetSymmOp H η β = congrSymmCLM (hbDetMat H η β) := rfl
@[simp] lemma hbDetSymmOp_apply (H : Matrix (Fin d) (Fin d) ℝ) (η β S) :
    hbDetSymmOp H η β S = congrSymmCLM (hbDetMat H η β) S := rfl
/-- Stochastic Heavy Ball trace-covariance operator on symmetric `2d × 2d` matrices. -/
noncomputable def hbStochOp (hH : H.IsHermitian) (η β : ℝ) (B : ℕ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  hbDetSymmOp H η β + ((η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) • hbTraceTopLeftCLM H).smulRight
    (Matrix.SymmFrobenius.ofIsSymm (hbTwoBlockMat H 0 0 0) (isSymm_hbTwoBlockMat_zero hH.isSymm))
lemma hbStochOp_def (hH : H.IsHermitian) (η β B) : hbStochOp hH η β B = hbDetSymmOp H η β +
    ((η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) • hbTraceTopLeftCLM H).smulRight
      (Matrix.SymmFrobenius.ofIsSymm (hbTwoBlockMat H 0 0 0)
        (isSymm_hbTwoBlockMat_zero hH.isSymm)) := rfl
@[simp] lemma hbStochOp_apply (hH : H.IsHermitian) (η β B S) : (hbStochOp hH η β B S).toMatrix =
    hbDetMat H η β * S.toMatrix * (hbDetMat H η β)ᵀ + ((η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) *
      (H * hbTopLeft S.toMatrix).trace) • hbTwoBlockMat H 0 0 0 := rfl
/-- Exact fourth-moment Heavy Ball covariance operator retaining `H S₁₁ H + Tr(H S₁₁) H`. -/
noncomputable def hbStochOpExact (hH : H.IsHermitian) (η β : ℝ) (B : ℕ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  hbStochOp hH η β B + (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) • congrSymmCLM (hbTwoBlockMat H 0 0 0)
lemma hbStochOpExact_def (hH : H.IsHermitian) (η β B) : hbStochOpExact hH η β B = hbStochOp hH η β
    B + (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) • congrSymmCLM (hbTwoBlockMat H 0 0 0) := rfl
private lemma hbTwoBlockMat_zero_congr {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.IsSymm)
    (M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) : hbTwoBlockMat X 0 0 0 * M *
      (hbTwoBlockMat X 0 0 0)ᵀ = hbTwoBlockMat (X * hbTopLeft M * X) 0 0 0 := by
  ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hX.eq]
@[simp] lemma hbStochOpExact_apply (hH : H.IsHermitian) (η β B S) :
    (hbStochOpExact hH η β B S).toMatrix = hbDetMat H η β * S.toMatrix * (hbDetMat H η β)ᵀ +
      (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) • hbTwoBlockMat
        (H * hbTopLeft S.toMatrix * H + (H * hbTopLeft S.toMatrix).trace • H) 0 0 0 := by
  rw [hbStochOpExact_def, add_apply, smul_apply, map_add, map_smul, hbStochOp_apply,
    toMatrix_congrSymmCLM, hbTwoBlockMat_zero_congr hH.isSymm]
  ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;> simp; ring
/-- Loewner upper-bound Heavy Ball covariance operator with `2 / B` trace noise factor. -/
noncomputable def hbStochOpTwoB (hH : H.IsHermitian) (η β : ℝ) (B : ℕ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  hbDetSymmOp H η β + ((2 * η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) • hbTraceTopLeftCLM H).smulRight
    (Matrix.SymmFrobenius.ofIsSymm (hbTwoBlockMat H 0 0 0) (isSymm_hbTwoBlockMat_zero hH.isSymm))
lemma hbStochOpTwoB_def (hH : H.IsHermitian) (η β B) : hbStochOpTwoB hH η β B = hbDetSymmOp H η β +
    ((2 * η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) • hbTraceTopLeftCLM H).smulRight
      (Matrix.SymmFrobenius.ofIsSymm (hbTwoBlockMat H 0 0 0)
        (isSymm_hbTwoBlockMat_zero hH.isSymm)) := rfl
@[simp] lemma hbStochOpTwoB_apply (hH : H.IsHermitian) (η β B S) :
    (hbStochOpTwoB hH η β B S).toMatrix = hbDetMat H η β * S.toMatrix * (hbDetMat H η β)ᵀ +
      ((2 * η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * (H * hbTopLeft S.toMatrix).trace) •
        hbTwoBlockMat H 0 0 0 := rfl
open scoped Matrix.Norms.L2Operator in
/-- Extension of `hbStochOp` to the full `2d × 2d` matrix space. -/
noncomputable def hbStochOpFull (H : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ) (B : ℕ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ →L[ℝ] Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ hbDetMat H η β * M * (hbDetMat H η β)ᵀ +
        ((η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * (H * hbTopLeft M).trace) • hbTwoBlockMat H 0 0 0
      map_add' := fun M₁ M₂ ↦ by
        rw [show hbTopLeft (M₁ + M₂) = hbTopLeft M₁ + hbTopLeft M₂ by ext i j; rfl,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, mul_add, add_smul]
        abel
      map_smul' := fun c M ↦ by
        ext p q; rw [show hbTopLeft (c • M) = c • hbTopLeft M by ext i j; rfl,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]
        simp only [RingHom.id_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring }
open scoped Matrix.Norms.L2Operator in
lemma hbStochOpFull_def (H : Matrix (Fin d) (Fin d) ℝ) (η β B M) : hbStochOpFull H η β B M =
    hbDetMat H η β * M * (hbDetMat H η β)ᵀ + ((η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) *
      (H * hbTopLeft M).trace) • hbTwoBlockMat H 0 0 0 := rfl
open scoped Matrix.Norms.L2Operator in
@[simp] lemma hbStochOpFull_apply (H : Matrix (Fin d) (Fin d) ℝ) (η β B M) :
    hbStochOpFull H η β B M = hbDetMat H η β * M * (hbDetMat H η β)ᵀ +
      ((η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * (H * hbTopLeft M).trace) • hbTwoBlockMat H 0 0 0 := rfl
/-- Entrywise Gaussian minibatch expectation of stochastic Heavy Ball congruence equals
`hbStochOpExact`. -/
theorem expected_hbStochMat_congr_eq {B : ℕ} (hB : 0 < B) (hH : H.PosSemidef) (η β : ℝ)
    (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) (p q : Fin 2 × Fin d) :
    (∫ ω : Fin B → EuclideanSpace ℝ (Fin d),
        (hbStochMat B ω η β * S.toMatrix * (hbStochMat B ω η β)ᵀ) p q
        ∂(Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H)) =
      (hbStochOpExact hH.1 η β B S).toMatrix p q := by
  classical
  set ν := Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H
  set A := hbDetMat H η β with hA_def; let N := fun ω ↦ hbNoiseMat B ω H η β
  have hΔ : ∀ ω, (minibatchCovMatrix B ω - H).IsSymm := fun ω ↦ by
    ext i j; simp [minibatchCovMatrix_apply, mul_comm, hH.1.isSymm.apply]
  have hM : ∀ ω, (N ω)ᵀ = N ω := fun ω ↦ isSymm_hbTwoBlockMat_zero ((hΔ ω).smul _)
  set f₀ : ℝ := (A * S.toMatrix * Aᵀ) p q with hf₀_def
  let f₀_fn : (Fin B → EuclideanSpace ℝ (Fin d)) → ℝ := fun _ ↦ f₀
  set f₁ := fun ω ↦ (A * S.toMatrix * N ω) p q with hf₁_def
  set f₂ := fun ω ↦ (A * S.toMatrix * N ω) q p
  set f₃ := fun ω ↦ (N ω * S.toMatrix * N ω) p q with hf₃_def
  have hexp : ∀ ω, (hbStochMat B ω η β * S.toMatrix * (hbStochMat B ω η β)ᵀ) p q =
      ((f₀_fn + f₁ + f₂) ω + f₃ ω) := fun ω ↦ by
    have htr : (N ω * S.toMatrix * Aᵀ) p q = f₂ ω := (congrFun (congrFun (show
      (A * S.toMatrix * N ω)ᵀ = N ω * S.toMatrix * Aᵀ by rw [Matrix.transpose_mul,
        Matrix.transpose_mul, S.transpose_toMatrix, hM ω, Matrix.mul_assoc]) p) q).symm
    have hmat : hbStochMat B ω η β * S.toMatrix * (hbStochMat B ω η β)ᵀ =
        (A * S.toMatrix * Aᵀ + N ω * S.toMatrix * Aᵀ) +
        (A * S.toMatrix * N ω + N ω * S.toMatrix * N ω) := by
      rw [hbStochMat_eq_add B ω H η β, ← hA_def, show hbNoiseMat B ω H η β = N ω from rfl,
        Matrix.transpose_add, hM ω, Matrix.add_mul, Matrix.mul_add]
      congr 1 <;> exact Matrix.add_mul _ _ _
    have hpq := congrFun (congrFun hmat p) q; simp only [Matrix.add_apply, htr] at hpq
    simp only [Pi.add_apply, f₀_fn, hf₀_def, hf₁_def, hf₃_def]; linarith
  have hint_d : ∀ i j : Fin d, Integrable (fun ω ↦ minibatchCovMatrix B ω i j - H i j) ν :=
    fun i j ↦ (integrable_minibatchCovMatrix B H i j).sub (integrable_const _)
  have hint_0 : ∀ i j : Fin d, (∫ ω, (minibatchCovMatrix B ω i j - H i j) ∂ν) = 0 := fun i j ↦ by
    rw [integral_sub (integrable_minibatchCovMatrix B H i j) (integrable_const _),
      integral_minibatchCovMatrix hB hH i j, integral_const]; simp
  have hlin : ∀ r s : Fin 2 × Fin d, Integrable (fun ω ↦ (A * S.toMatrix * N ω) r s) ν ∧
      (∫ ω, (A * S.toMatrix * N ω) r s ∂ν) = 0 := by
    intro r ⟨s₁, s₂⟩; set C := A * S.toMatrix
    rcases (by fin_cases s₁ <;> simp : s₁ = 0 ∨ s₁ = 1) with rfl | rfl
    · have hpt : ∀ ω, (C * N ω) r (0, s₂) = ∑ k : Fin d,
          (-(C r (0, k) * (η * (1 - β)))) * (minibatchCovMatrix B ω k s₂ - H k s₂) := fun ω ↦ by
        simp only [N, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hbNoiseMat_apply,
          hbTwoBlockMat_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
          mul_zero, Finset.sum_const_zero, add_zero]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      refine ⟨(integrable_finsetSum Finset.univ fun k _ ↦ (hint_d k s₂).const_mul _).congr
        (Eventually.of_forall fun ω ↦ (hpt ω).symm), ?_⟩
      rw [integral_congr_ae (Eventually.of_forall hpt),
        integral_finsetSum _ fun k _ ↦ (hint_d k s₂).const_mul _]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hint_0 k s₂, mul_zero]
    · have hpt : ∀ ω, (C * N ω) r (1, s₂) = 0 := fun ω ↦ by
        simp [N, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      exact ⟨(integrable_const 0).congr (Eventually.of_forall fun ω ↦ (hpt ω).symm),
        (integral_congr_ae (Eventually.of_forall hpt)).trans (integral_zero _ _)⟩
  have hf₁ : Integrable f₁ ν ∧ (∫ ω, f₁ ω ∂ν) = 0 := hlin p q
  have hf₂ : Integrable f₂ ν ∧ (∫ ω, f₂ ω ∂ν) = 0 := hlin q p
  have hi0 : Integrable f₀_fn ν := integrable_const f₀
  have hf₃ : Integrable f₃ ν ∧ (∫ ω, f₃ ω ∂ν) = ((η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) • hbTwoBlockMat
      (H * hbTopLeft S.toMatrix * H + (H * hbTopLeft S.toMatrix).trace • H) 0 0 0) p q := by
    have hprod : ∀ ω, N ω * S.toMatrix * N ω = (η ^ 2 * (1 - β) ^ 2) • hbTwoBlockMat
        ((minibatchCovMatrix B ω - H) * hbTopLeft S.toMatrix *
          (minibatchCovMatrix B ω - H)) 0 0 0 := fun ω ↦ by
      (conv_lhs => arg 2; rw [← hM ω])
      rw [show N ω = hbNoiseMat B ω H η β from rfl, hbNoiseMat_def,
        hbTwoBlockMat_zero_congr ((hΔ ω).smul _), Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, smul_smul]; ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;>
        simp only [hbTwoBlockMat_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] <;> ring
    rw [hf₃_def]; simp_rw [hprod]; rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    fin_cases p₁ <;> fin_cases q₁
    · simp only [Matrix.smul_apply, smul_eq_mul, hbTwoBlockMat_apply]
      refine ⟨(integrable_minibatchCenteredFourthMoment_entry B H
          (hbTopLeft S.toMatrix) p₂ q₂).const_mul _, ?_⟩; rw [integral_const_mul]
      have h4 := congrFun (congrFun
        (minibatch_centered_fourth_eq hB hH (hbTopLeft S.toMatrix)) p₂) q₂
      change (η ^ 2 * (1 - β) ^ 2) *
        minibatchCenteredFourthMoment B H (hbTopLeft S.toMatrix) p₂ q₂ = _
      rw [h4, (hbTopLeft_isSymm S.isSymm_toMatrix).eq]; simp; ring
    all_goals simp
  have hisum : (∫ ω, ((f₀_fn + f₁ + f₂) ω + f₃ ω) ∂ν) =
      (((∫ ω, f₀_fn ω ∂ν) + ∫ ω, f₁ ω ∂ν) + ∫ ω, f₂ ω ∂ν) + ∫ ω, f₃ ω ∂ν :=
    (integral_add ((hi0.add hf₁.1).add hf₂.1) hf₃.1).trans
      (congrArg (· + ∫ ω, f₃ ω ∂ν) ((integral_add (hi0.add hf₁.1) hf₂.1).trans
        (congrArg (· + ∫ ω, f₂ ω ∂ν) (integral_add hi0 hf₁.1))))
  rw [(integral_congr_ae (Eventually.of_forall hexp)).trans hisum,
    show (∫ ω, f₀_fn ω ∂ν) = f₀ by simp [f₀_fn], hf₁.2, hf₂.2, hf₃.2,
    hbStochOpExact_apply, ← hA_def, hf₀_def]; simp
/-- Positive-semidefinite cone invariance of the trace-noise Heavy Ball operator `hbStochOp`. -/
theorem hbStochOp_mapsTo_psdCone (hH : H.PosSemidef) (η β : ℝ) (B : ℕ) :
    MapsTo (hbStochOp hH.1 η β B)
      (ProperCone.psdCone (Fin 2 × Fin d)) (ProperCone.psdCone (Fin 2 × Fin d)) := fun S hS ↦ by
  rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff, hbStochOp_apply]
  exact (congrSymmCLM_mapsTo_psdCone (hbDetMat H η β) hS).add ((posSemidef_hbTwoBlockMat_zero
    hH).smul (mul_nonneg (by positivity) (hH.trace_mul_nonneg (hbTopLeft_posSemidef hS))))
/-- Positive-semidefinite cone invariance of the exact fourth-moment Heavy Ball operator
`hbStochOpExact`. -/
theorem hbStochOpExact_mapsTo_psdCone (hH : H.PosSemidef) (η β : ℝ) (B : ℕ) :
    MapsTo (hbStochOpExact hH.1 η β B)
      (ProperCone.psdCone (Fin 2 × Fin d)) (ProperCone.psdCone (Fin 2 × Fin d)) := fun S hS ↦ by
  rw [hbStochOpExact_def, add_apply, smul_apply]
  exact (ProperCone.psdCone (Fin 2 × Fin d)).add_mem (hbStochOp_mapsTo_psdCone hH η β B hS)
    ((ProperCone.psdCone (Fin 2 × Fin d)).smul_mem (congrSymmCLM_mapsTo_psdCone _ hS)
      (by positivity))
/-- Positive-semidefinite cone invariance of the `2 / B` Loewner upper-bound Heavy Ball operator
`hbStochOpTwoB`. -/
theorem hbStochOpTwoB_mapsTo_psdCone (hH : H.PosSemidef) (η β : ℝ) (B : ℕ) :
    MapsTo (hbStochOpTwoB hH.1 η β B)
      (ProperCone.psdCone (Fin 2 × Fin d)) (ProperCone.psdCone (Fin 2 × Fin d)) := fun S hS ↦ by
  rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff, hbStochOpTwoB_apply]
  exact (congrSymmCLM_mapsTo_psdCone (hbDetMat H η β) hS).add ((posSemidef_hbTwoBlockMat_zero
    hH).smul (mul_nonneg (by positivity) (hH.trace_mul_nonneg (hbTopLeft_posSemidef hS))))
/-- Deterministic covariance spectral-radius lower bound `ρ(hbDetSymmOp) ≤ ρ(hbStochOp)`. -/
theorem hb_det_upper_bound [NeZero d] (hH : H.PosSemidef) (η β : ℝ) (B : ℕ) :
    gelfandRadius (hbDetSymmOp H η β) ≤ gelfandRadius (hbStochOp hH.1 η β B) := by
  refine gelfandRadius_le_of_psdCone_le (congrSymmCLM_mapsTo_psdCone _)
    (hbStochOp_mapsTo_psdCone hH η β B) fun S hS ↦ ?_
  rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff, map_sub, hbStochOp_apply, hbDetSymmOp_apply,
    toMatrix_congrSymmCLM, add_sub_cancel_left]
  exact (posSemidef_hbTwoBlockMat_zero hH).smul
    (mul_nonneg (by positivity) (hH.trace_mul_nonneg (hbTopLeft_posSemidef hS)))
/-- Spectral-radius monotonicity `ρ(hbStochOp) ≤ ρ(hbStochOpExact)` on the PSD cone. -/
theorem hb_stochOp_le_exact_radius [NeZero d] (hH : H.PosSemidef) (η β : ℝ) (B : ℕ) :
    gelfandRadius (hbStochOp hH.1 η β B) ≤ gelfandRadius (hbStochOpExact hH.1 η β B) := by
  refine gelfandRadius_le_of_psdCone_le (hbStochOp_mapsTo_psdCone hH η β B)
    (hbStochOpExact_mapsTo_psdCone hH η β B) fun S hS ↦ ?_
  rw [hbStochOpExact_def, add_apply, add_sub_cancel_left, smul_apply]
  exact (ProperCone.psdCone (Fin 2 × Fin d)).smul_mem (congrSymmCLM_mapsTo_psdCone _ hS)
    (by positivity)
/-- Spectral-radius monotonicity `ρ(hbStochOpExact) ≤ ρ(hbStochOpTwoB)` on the PSD cone. -/
theorem hb_exact_le_twoB_radius [NeZero d] (hH : H.PosSemidef) (η β : ℝ) (B : ℕ) :
    gelfandRadius (hbStochOpExact hH.1 η β B) ≤ gelfandRadius (hbStochOpTwoB hH.1 η β B) := by
  refine gelfandRadius_le_of_psdCone_le (hbStochOpExact_mapsTo_psdCone hH η β B)
    (hbStochOpTwoB_mapsTo_psdCone hH η β B) fun S hS ↦ ?_
  rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff,
    show (hbStochOpTwoB hH.1 η β B S - hbStochOpExact hH.1 η β B S).toMatrix =
      (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) • hbTwoBlockMat
        ((H * hbTopLeft S.toMatrix).trace • H - H * hbTopLeft S.toMatrix * H) 0 0 0 by
      ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;> simp [map_sub]; ring]
  exact (posSemidef_hbTwoBlockMat_zero (Matrix.le_iff.mp
    (posSemidef_mul_mul_le_trace_mul hH (hbTopLeft_posSemidef hS)))).smul (by positivity)
/-- Existence of a nonzero PSD eigenmatrix for `hbStochOp` attaining its Gelfand spectral radius. -/
theorem hb_kreinRutman [NeZero d] (hH : H.PosSemidef) (η β : ℝ) (B : ℕ) :
    ∃ Sstar ∈ (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d))),
      Sstar ≠ 0 ∧ hbStochOp hH.1 η β B Sstar = gelfandRadius (hbStochOp hH.1 η β B) • Sstar :=
  kreinRutman_psdCone (hbStochOp hH.1 η β B) (hbStochOp_mapsTo_psdCone hH η β B)
open scoped Matrix.Norms.L2Operator in
/-- Symmetric reduction: `hbStochOpFull` and `hbStochOp` have equal Gelfand spectral radii. -/
theorem hb_full_eq_symm [NeZero d] (hH : H.PosSemidef) (η β : ℝ) (B : ℕ) :
    gelfandRadius (hbStochOpFull H η β B) = gelfandRadius (hbStochOp hH.1 η β B) := by
  have : Nonempty (Fin 2 × Fin d) := ⟨(0, ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)⟩
  refine gelfandRadius_full_eq_symm_of_skew_dom (hbDetMat H η β)
    (hbStochOpFull H η β B) (hbStochOp hH.1 η β B) (fun _ ↦ rfl) (fun K hK ↦ ?_) ?_
  · have hK0 : (hbTopLeft K)ᵀ = -hbTopLeft K := by ext i j; exact congrFun (congrFun hK (0, i)) _
    have h1 : (H * hbTopLeft K).trace = -(H * hbTopLeft K).trace :=
      ((Matrix.trace_transpose _).symm.trans (by rw [Matrix.transpose_mul, hK0, hH.1.isSymm.eq,
        Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]))
    simp [hbStochOpFull_apply, show (H * hbTopLeft K).trace = 0 by linarith]
  · rw [← gelfandRadius_congrSymmCLM_eq_sq (hbDetMat H η β)]; exact hb_det_upper_bound hH η β B
/-- Per-eigenmode `2 × 2` Heavy Ball companion matrix `Optimization.heavyBallCompanion`. -/
def hbBlock (lam η β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Optimization.heavyBallCompanion (η * (1 - β)) β lam
lemma hbBlock_def (lam η β : ℝ) : hbBlock lam η β =
    Optimization.heavyBallCompanion (η * (1 - β)) β lam := rfl
@[simp] lemma hbBlock_apply (lam η β : ℝ) (r s : Fin 2) : hbBlock lam η β r s =
    Optimization.heavyBallCompanion (η * (1 - β)) β lam r s := rfl
/-- Block-diagonal deterministic transition matrix in the eigenbasis of `H`. -/
def hbDetDiagMat (lam : Fin d → ℝ) (η β : ℝ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.blockDiagonal (fun i ↦ hbBlock (lam i) η β)
lemma hbDetDiagMat_def (lam : Fin d → ℝ) (η β) : hbDetDiagMat lam η β =
    Matrix.blockDiagonal (fun i ↦ hbBlock (lam i) η β) := rfl
@[simp] lemma hbDetDiagMat_apply (lam : Fin d → ℝ) (η β p q) : hbDetDiagMat lam η β p q =
    Matrix.blockDiagonal (fun i ↦ hbBlock (lam i) η β) p q := rfl
theorem hbDetDiagMat_eq_hbDetMat_diagonal (lam : Fin d → ℝ) (η β : ℝ) :
    hbDetDiagMat lam η β = hbDetMat (Matrix.diagonal lam) η β := by
  ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;>
    simp only [hbDetDiagMat_apply, Matrix.blockDiagonal_apply, hbBlock_apply,
      Optimization.heavyBallCompanion_def, Matrix.of_apply, hbDetMat_apply, hbTwoBlockMat_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.zero_apply, smul_eq_mul] <;> split_ifs <;> ring
/-- Eigenbasis stochastic Heavy Ball covariance operator with diagonal covariance `diagonal lam`. -/
noncomputable def hbStochOpDiag (lam : Fin d → ℝ) (η β : ℝ) (B : ℕ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  hbStochOp (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal lam)) η β B
lemma hbStochOpDiag_def (lam : Fin d → ℝ) (η β B) : hbStochOpDiag lam η β B =
    hbStochOp (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal lam)) η β B := rfl
@[simp] lemma hbStochOpDiag_apply (lam : Fin d → ℝ) (η β B S) :
    (hbStochOpDiag lam η β B S).toMatrix = hbDetDiagMat lam η β * S.toMatrix *
      (hbDetDiagMat lam η β)ᵀ + ((η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) *
        (Matrix.diagonal lam * hbTopLeft S.toMatrix).trace) •
          hbTwoBlockMat (Matrix.diagonal lam) 0 0 0 := by
  rw [hbStochOpDiag_def, hbStochOp_apply, hbDetDiagMat_eq_hbDetMat_diagonal]
private lemma hbEigenBasis2d_props (hH : H.IsHermitian) (η β : ℝ) :
    let Q2d := hbTwoBlockMat (sortedEigenUnitary hH) 0 0 (sortedEigenUnitary hH)
    Q2dᵀ * Q2d = 1 ∧ Q2d * Q2dᵀ = 1 ∧ ∀ S : Matrix.SymmFrobenius (Fin 2 × Fin d),
      Q2dᵀ * (hbDetMat H η β * S.toMatrix * (hbDetMat H η β)ᵀ) * Q2d =
        hbDetDiagMat (sortedEigenvalues hH) η β * (Q2dᵀ * S.toMatrix * Q2d) *
          (hbDetDiagMat (sortedEigenvalues hH) η β)ᵀ := by
  let Q := sortedEigenUnitary hH; let Q2d := hbTwoBlockMat Q 0 0 Q
  have ⟨hQtQ, hQQt⟩ : Q2dᵀ * Q2d = 1 ∧ Q2d * Q2dᵀ = 1 :=
    ⟨by simp [Q2d, hbTwoBlockMat_mul, Q, sortedEigenUnitary_transpose_mul],
     by simp [Q2d, hbTwoBlockMat_mul, Q, sortedEigenUnitary_mul_transpose]⟩
  have hconjA : Q2dᵀ * hbDetMat H η β * Q2d = hbDetDiagMat (sortedEigenvalues hH) η β := by
    rw [hbDetDiagMat_eq_hbDetMat_diagonal]; simp [Q2d, hbDetMat_def, hbTwoBlockMat_mul,
      Matrix.mul_sub, Matrix.sub_mul, Q, sortedEigenUnitary_transpose_mul hH,
      sortedEigenUnitary_conj_eq_diagonal hH]
  refine ⟨hQtQ, hQQt, fun S ↦ ?_⟩
  have hAt : Q2dᵀ * (hbDetMat H η β)ᵀ * Q2d = (hbDetDiagMat (sortedEigenvalues hH) η β)ᵀ := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hconjA
  calc Q2dᵀ * (hbDetMat H η β * S.toMatrix * (hbDetMat H η β)ᵀ) * Q2d
      = (Q2dᵀ * hbDetMat H η β * (Q2d * Q2dᵀ)) * S.toMatrix *
          ((Q2d * Q2dᵀ) * (hbDetMat H η β)ᵀ * Q2d) := by
        rw [hQQt, Matrix.mul_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = (Q2dᵀ * hbDetMat H η β * Q2d) * (Q2dᵀ * S.toMatrix * Q2d) *
          (Q2dᵀ * (hbDetMat H η β)ᵀ * Q2d) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hconjA, hAt]
/-- Orthogonal conjugation to the sorted `H`-eigenbasis preserves `gelfandRadius` of `hbStochOp`. -/
theorem gelfandRadius_hbStochOp_eq_diag (hH : H.IsHermitian) (η β : ℝ) (B : ℕ) :
    gelfandRadius (hbStochOp hH η β B) =
      gelfandRadius (hbStochOpDiag (sortedEigenvalues hH) η β B) := by
  let Q := sortedEigenUnitary hH; let Q2d := hbTwoBlockMat Q 0 0 Q
  obtain ⟨hQtQ, hQQt, hdet_conj⟩ := hbEigenBasis2d_props hH η β
  refine gelfandRadius_congr_orthogonal hQtQ hQQt fun S ↦ Matrix.SymmFrobenius.toMatrix_injective ?_
  rw [toMatrix_congrSymmCLM, hbStochOp_apply, hbStochOpDiag_apply, toMatrix_congrSymmCLM,
    Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, hdet_conj S,
    show (Matrix.diagonal (sortedEigenvalues hH) * hbTopLeft (Q2dᵀ * S.toMatrix * Q2d)).trace =
        (H * hbTopLeft S.toMatrix).trace by
      rw [show hbTopLeft (Q2dᵀ * S.toMatrix * Q2d) = Qᵀ * hbTopLeft S.toMatrix * Q by
        ext i j; simp [Q2d, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two],
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc Q,
        ← Matrix.mul_assoc (Q * _), ← eq_sortedEigenUnitary_mul_diagonal hH],
    Matrix.mul_smul, Matrix.smul_mul]
  simp [hbTwoBlockMat_mul, sortedEigenUnitary_conj_eq_diagonal hH]
/-- Gelfand spectral-radius identity `ρ(hbDetSymmOp) = ρ(hbDetDiagMat)^2 = (max_i ρ(hbBlock))^2`. -/
theorem gelfandRadius_hbDetSymmOp_eq [NeZero d] (hH : H.IsHermitian) (η β : ℝ) :
    gelfandRadius (hbDetSymmOp H η β) = gelfandRadius
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbDetDiagMat (sortedEigenvalues hH) η β)) ^ 2 ∧
      gelfandRadius (hbDetSymmOp H η β) = (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦
        gelfandRadius
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbBlock (sortedEigenvalues hH i) η β))) ^ 2 := by
  obtain ⟨hQtQ, hQQt, hdet_conj⟩ := hbEigenBasis2d_props hH η β
  have h1 : gelfandRadius (hbDetSymmOp H η β) = gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (hbDetDiagMat (sortedEigenvalues hH) η β)) ^ 2 := by
    rw [gelfandRadius_congr_orthogonal (T₂ := congrSymmCLM (hbDetDiagMat (sortedEigenvalues hH)
      η β)) hQtQ hQQt fun S ↦ Matrix.SymmFrobenius.toMatrix_injective
        (by simpa [hbDetSymmOp_apply, toMatrix_congrSymmCLM, Matrix.transpose_transpose]
          using hdet_conj S), gelfandRadius_congrSymmCLM_eq_sq]
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne d))
  exact ⟨h1, by rw [h1, hbDetDiagMat_def, gelfandRadius_blockDiagonal_toEuclideanCLM]⟩
/-- Characteristic-polynomial root equation `z^2 - (1 + β - η(1 - β)λ)z + β = 0` for `hbBlock`. -/
theorem hbBlock_charpoly_isRoot_iff (lam η β : ℝ) (z : ℂ) :
    ((hbBlock lam η β).map Complex.ofReal).charpoly.IsRoot z ↔
      z ^ 2 + ((-(1 + β - η * (1 - β) * lam) : ℝ) : ℂ) * z + (β : ℂ) = 0 := by
  rw [show ((hbBlock lam η β).map Complex.ofReal).charpoly.IsRoot z ↔
    z ^ 2 - ((1 + β - η * (1 - β) * lam : ℝ) : ℂ) * z - (((-β) * 1 : ℝ) : ℂ) = 0 from
      charpoly_fin_two_companion (1 + β - (η * (1 - β)) * lam) (-β) 1 z]
  constructor <;> intro h <;> (push_cast at h ⊢; linear_combination h)
/-- Deterministic Heavy Ball stability band (eigenvalue form). -/
theorem lem_HB_det_band [NeZero d] (hH : H.PosDef) {η β : ℝ} (hβ0 : 0 ≤ β) (hη : 0 < η) :
    (∀ i : Fin d, ∀ z : ℂ,
        ((hbBlock (sortedEigenvalues hH.1 i) η β).map Complex.ofReal).charpoly.IsRoot z → ‖z‖ < 1) ↔
      β < 1 ∧ η < 2 * (1 + β) / ((1 - β) * eigMax hH.1) := by
  simp_rw [hbBlock_charpoly_isRoot_iff, schur_quadratic_lt_one_iff]; constructor
  · intro hall; let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    obtain ⟨hβ_abs, _, hhi⟩ := hall i₀; have hβ1 : β < 1 := (abs_lt.mp hβ_abs).2
    rw [show sortedEigenvalues hH.1 i₀ = eigMax hH.1 from rfl] at hhi
    exact ⟨hβ1, (lt_div_iff₀ (mul_pos (by linarith) (eigMax_pos hH))).mpr (by linarith)⟩
  · rintro ⟨hβ1, hη_lt⟩ i; have hmul : η * ((1 - β) * eigMax hH.1) < 2 * (1 + β) :=
      (lt_div_iff₀ (mul_pos (by linarith) (eigMax_pos hH))).mp hη_lt
    have hle_i : η * (1 - β) * sortedEigenvalues hH.1 i ≤ η * (1 - β) * eigMax hH.1 :=
      mul_le_mul_of_nonneg_left (sortedEigenvalues_le_eigMax hH.1 i) (mul_pos hη (by linarith)).le
    have hpos := mul_pos (mul_pos hη (by linarith : 0 < 1 - β)) (pos_sortedEigenvalues hH i)
    exact ⟨by rwa [abs_of_nonneg hβ0], by linarith, by linarith⟩
/-- Deterministic Heavy Ball stability band (Gelfand form). -/
theorem lem_HB_det_band_gelfand [NeZero d] (hH : H.PosDef) {η β : ℝ} (hβ0 : 0 ≤ β) (hη : 0 < η) :
    gelfandRadius (hbDetSymmOp H η β) < 1 ↔ β < 1 ∧ η < 2 * (1 + β) / ((1 - β) * eigMax hH.1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [(gelfandRadius_hbDetSymmOp_eq hH.1 η β).2]; let f := fun i : Fin d ↦
    gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbBlock (sortedEigenvalues hH.1 i) η β))
  let S := Finset.univ.sup' Finset.univ_nonempty f
  have hS_nn : 0 ≤ S := le_trans (gelfandRadius_nonneg _)
    (Finset.le_sup' f (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩))
  change S ^ 2 < 1 ↔ _; rw [show (S ^ 2 < 1 ↔ S < 1) from ⟨fun h ↦ by nlinarith,
    fun h ↦ by nlinarith⟩, Finset.sup'_lt_iff]
  simp_rw [Finset.mem_univ, forall_true_left, f, gelfandRadius_toEuclideanCLM_lt_one_iff_charpoly]
  exact lem_HB_det_band hH hβ0 hη
/-- Per-eigenmode resolvent response function `\phi_i(s)`. -/
noncomputable def hbPhi (lam η β s : ℝ) : ℝ :=
  s * (s + β) / ((s - β) * ((s + β) ^ 2 - (1 + β - η * (1 - β) * lam) ^ 2 * s))
lemma hbPhi_def (lam η β s : ℝ) : hbPhi lam η β s =
    s * (s + β) / ((s - β) * ((s + β) ^ 2 - (1 + β - η * (1 - β) * lam) ^ 2 * s)) := rfl
/-- Secular function `F(s) = (η^2 (1 - β)^2 / B) ∑_i λ_i^2 \phi_i(s)` for `hbStochOp`. -/
noncomputable def hbSecularFn (lam : Fin d → ℝ) (η β : ℝ) (B : ℕ) (s : ℝ) : ℝ :=
  (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * ∑ i : Fin d, (lam i) ^ 2 * hbPhi (lam i) η β s
lemma hbSecularFn_def (lam : Fin d → ℝ) (η β B s) : hbSecularFn lam η β B s =
    (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * ∑ i : Fin d, (lam i) ^ 2 * hbPhi (lam i) η β s := rfl
/-- Exact secular function for `hbStochOpExact` with denominator `1 - (c / B) λ_i^2 \phi_i(s)`. -/
noncomputable def hbSecularFnExact (lam : Fin d → ℝ) (η β : ℝ) (B : ℕ) (s : ℝ) : ℝ :=
  (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * ∑ i : Fin d, ((lam i) ^ 2 * hbPhi (lam i) η β s) /
    (1 - (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * (lam i) ^ 2 * hbPhi (lam i) η β s)
lemma hbSecularFnExact_def (lam : Fin d → ℝ) (η β B s) : hbSecularFnExact lam η β B s =
    (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * ∑ i : Fin d, ((lam i) ^ 2 * hbPhi (lam i) η β s) /
      (1 - (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * (lam i) ^ 2 * hbPhi (lam i) η β s) := rfl
/-- Unnormalized secular formula omitting `/ B` in the denominator `1 - c λ_i^2 \phi_i(s)`. -/
noncomputable def hbSecularFnPaper (lam : Fin d → ℝ) (η β : ℝ) (B : ℕ) (s : ℝ) : ℝ :=
  (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * ∑ i : Fin d, ((lam i) ^ 2 * hbPhi (lam i) η β s) /
    (1 - (η ^ 2 * (1 - β) ^ 2) * (lam i) ^ 2 * hbPhi (lam i) η β s)
lemma hbSecularFnPaper_def (lam : Fin d → ℝ) (η β B s) : hbSecularFnPaper lam η β B s =
    (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * ∑ i : Fin d, ((lam i) ^ 2 * hbPhi (lam i) η β s) /
      (1 - (η ^ 2 * (1 - β) ^ 2) * (lam i) ^ 2 * hbPhi (lam i) η β s) := rfl
/-- Agreement between `hbSecularFnPaper` and `hbSecularFnExact` at unit batch size `B = 1`. -/
theorem hbSecularFnPaper_one_eq_exact (lam : Fin d → ℝ) (η β s) : hbSecularFnPaper lam η β 1 s =
    hbSecularFnExact lam η β 1 s := by simp [hbSecularFnPaper_def, hbSecularFnExact_def]
/-- Pointwise domination `hbSecularFn ≤ hbSecularFnExact` when all block resolvent factors are
nonnegative and all `1 / B`-scaled denominators are strictly positive. -/
theorem hbSecularFn_le_exact {lam : Fin d → ℝ} {η β : ℝ} {B : ℕ} {s : ℝ}
    (hphi : ∀ i : Fin d, 0 ≤ hbPhi (lam i) η β s) (hden : ∀ i : Fin d,
      0 < 1 - (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * (lam i) ^ 2 * hbPhi (lam i) η β s) :
    hbSecularFn lam η β B s ≤ hbSecularFnExact lam η β B s := by
  rw [hbSecularFn_def, hbSecularFnExact_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have hnum : 0 ≤ (lam i) ^ 2 * hbPhi (lam i) η β s := mul_nonneg (sq_nonneg _) (hphi i)
  have hd_le : 1 - (η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) * (lam i) ^ 2 * hbPhi (lam i) η β s ≤ 1 := by
    linarith [mul_nonneg (by positivity : 0 ≤ η ^ 2 * (1 - β) ^ 2 / (B : ℝ)) hnum]
  exact (le_div_iff₀ (hden i)).mpr ((mul_le_mul_of_nonneg_left hd_le hnum).trans_eq (mul_one _))
/-- Closed-form evaluation of the per-eigenvalue Heavy Ball resolvent factor `hbPhi` at `s = 1`. -/
theorem hbPhi_one (lam η β : ℝ) : hbPhi lam η β 1 =
    (1 + β) / (η * (1 - β) ^ 2 * lam * (2 * (1 + β) - η * (1 - β) * lam)) := by
  rw [hbPhi_def]; congr 1 <;> ring
/-- Simplified evaluation of `hbSecularFn` at `s = 1`. -/
theorem hbSecularFn_one_eq {lam : Fin d → ℝ} {η β : ℝ} (B : ℕ)
    (hη : η ≠ 0) (hβ : β ≠ 1) (hlam : ∀ i : Fin d, lam i ≠ 0) : hbSecularFn lam η β B 1 =
      (η * (1 + β) / (B : ℝ)) * ∑ i : Fin d, lam i / (2 * (1 + β) - η * (1 - β) * lam i) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [hbSecularFn_def, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbPhi_one]; by_cases hden : 2 * (1 + β) - η * (1 - β) * lam i = 0
  · simp [hden]
  · have hli := hlam i; field_simp [hη, h1β, hli, hden]
private lemma abs_hb_trace_le_of_det_le_one [NeZero d] (hH : H.IsHermitian) {η β : ℝ} (hβ0 : 0 ≤ β)
    (hdet : gelfandRadius (hbDetSymmOp H η β) ≤ 1) (i : Fin d) :
    |1 + β - η * (1 - β) * sortedEigenvalues hH i| ≤ 1 + β := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne d))
  set a := 1 + β - η * (1 - β) * sortedEigenvalues hH i with ha_def; let f := fun j : Fin d ↦
    gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbBlock (sortedEigenvalues hH j) η β))
  have hgi_le : f i ≤ 1 := by
    have hle := Finset.le_sup' f (Finset.mem_univ i)
    nlinarith [gelfandRadius_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (hbBlock (sortedEigenvalues hH i) η β)), (gelfandRadius_hbDetSymmOp_eq hH η β).2 ▸ hdet]
  have hroot_le : ∀ z : ℂ, z ^ 2 - (a : ℂ) * z + (β : ℂ) = 0 → ‖z‖ ≤ 1 := fun z hz ↦ by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hchar : ((hbBlock (sortedEigenvalues hH i) η β).map Complex.ofReal).charpoly.IsRoot z := by
      rw [hbBlock_charpoly_isRoot_iff, ← ha_def]; push_cast; linear_combination hz
    exact (gelfandRadius_toEuclideanCLM_lt_iff_charpoly (hbBlock (sortedEigenvalues hH i) η β)
      (by linarith : 0 < 1 + ε)).mp (by linarith [hgi_le]) z hchar
  by_cases hdisc : a ^ 2 ≤ 4 * β
  · exact (sq_le_sq₀ (abs_nonneg a) (by linarith)).mp (by nlinarith [sq_abs a, sq_nonneg (1 - β)])
  · let r := Real.sqrt (a ^ 2 - 4 * β); have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = a ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
    have hz₁ : |(a + r) / 2| ≤ 1 := ((Complex.norm_real _).trans (Real.norm_eq_abs _)) ▸
      hroot_le (((a + r) / 2 : ℝ) : ℂ) (by norm_cast; ring_nf; rw [hr2]; ring)
    have hz₂ : |(a - r) / 2| ≤ 1 := ((Complex.norm_real _).trans (Real.norm_eq_abs _)) ▸
      hroot_le (((a - r) / 2 : ℝ) : ℂ) (by norm_cast; ring_nf; rw [hr2]; ring)
    exact abs_le.mpr ⟨by nlinarith [(abs_le.mp hz₂).1], by nlinarith [(abs_le.mp hz₁).2]⟩
/-- Resolvent secular inequality (`s > 1`): when `ρ(hbStochOp) ≤ 1` and `s > 1`, every mode
denominator of `hbPhi` is positive, `hbPhi ≥ 0`, and `hbSecularFn < 1`. -/
theorem hb_secular_lt_one_of_gt_one [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B)
    {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hstab : gelfandRadius (hbStochOp hH.1 η β B) ≤ 1) {s : ℝ} (hs : 1 < s) :
    (∀ i : Fin d, 0 < (s - β) * ((s + β) ^ 2 -
        (1 + β - η * (1 - β) * sortedEigenvalues hH.1 i) ^ 2 * s)) ∧
      (∀ i : Fin d, 0 ≤ hbPhi (sortedEigenvalues hH.1 i) η β s) ∧
      hbSecularFn (sortedEigenvalues hH.1) η β B s < 1 := by
  set lam := sortedEigenvalues hH.1
  have hdet := (hb_det_upper_bound hH.posSemidef η β B).trans hstab
  have hden : ∀ i, 0 < (s - β) * ((s + β) ^ 2 - (1 + β - η * (1 - β) * lam i) ^ 2 * s) := fun i ↦ by
    have habs := abs_hb_trace_le_of_det_le_one hH.1 hβ0 hdet i
    have ha_sq : (1 + β - η * (1 - β) * lam i) ^ 2 ≤ (1 + β) ^ 2 := by
      rw [← sq_abs (1 + β - η * (1 - β) * lam i)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hmul := mul_le_mul_of_nonneg_right ha_sq (by linarith : 0 ≤ s)
    have hid : (s + β) ^ 2 - (1 + β) ^ 2 * s = (s - 1) * (s - β ^ 2) := by ring
    exact mul_pos (by linarith)
      (by linarith [mul_pos (by linarith : 0 < s - 1) (by nlinarith : 0 < s - β ^ 2)])
  have hphi_nn : ∀ i : Fin d, 0 ≤ hbPhi (lam i) η β s := fun i ↦ by
    rw [hbPhi_def]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (hden i).le
  refine ⟨hden, hphi_nn, ?_⟩; have hDiag : (Matrix.diagonal lam).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ (pos_sortedEigenvalues hH i).le
  have hT_maps : MapsTo (hbStochOpDiag lam η β B) (ProperCone.psdCone (Fin 2 × Fin d))
      (ProperCone.psdCone (Fin 2 × Fin d)) := by
    rw [hbStochOpDiag_def]; exact hbStochOp_mapsTo_psdCone hDiag η β B
  have hT_lt := (gelfandRadius_hbStochOp_eq_diag hH.1 η β B).symm ▸ hstab.trans_lt hs
  let P := Matrix.SymmFrobenius.ofIsSymm (hbTwoBlockMat (Matrix.diagonal lam) 0 0 0)
    (isSymm_hbTwoBlockMat_zero (Matrix.isSymm_diagonal lam))
  obtain ⟨X, hX_mem, hX_eq⟩ := neumann_psdCone_solve (P := P) hT_maps (by linarith : 0 < s) hT_lt
    (ProperCone.mem_psdCone_iff.mpr (posSemidef_hbTwoBlockMat_zero hDiag)); dsimp [P] at hX_eq
  set γ : ℝ := (Matrix.diagonal lam * hbTopLeft X.toMatrix).trace with hγ_def
  set c : ℝ := η ^ 2 * (1 - β) ^ 2 / (B : ℝ) with hc_def
  have hc_pos : 0 < c :=
    div_pos (mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos (by linarith))) (Nat.cast_pos.mpr hB)
  have hcγ_nn := mul_nonneg hc_pos.le (hDiag.trace_mul_nonneg (hbTopLeft_posSemidef hX_mem))
  have hXi_00 : ∀ i, X.toMatrix (0, i) (0, i) = (1 + c * γ) * lam i * hbPhi (lam i) η β s := by
    intro i; let Xi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r₁ r₂ ↦ X.toMatrix (r₁, i) (r₂, i)
    have hXi_symm : Xi.IsSymm := by ext r₁ r₂; exact X.toMatrix_apply_comm (r₂, i) (r₁, i)
    let p0 := Real.sqrt ((1 + c * γ) * lam i); have hp0_sq : p0 ^ 2 = (1 + c * γ) * lam i :=
      Real.sq_sqrt (mul_nonneg (by linarith) (pos_sortedEigenvalues hH i).le)
    let Pi := Matrix.of fun r s : Fin 2 ↦ match r, s with | 0, 0 => (1 + c * γ) * lam i | _, _ => 0
    have hsolve_i : s • Xi - hbBlock (lam i) η β * Xi * (hbBlock (lam i) η β)ᵀ = Pi := by
      ext r₁ r₂; have hentry :=
        congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hX_eq) (r₁, i)) (r₂, i)
      rw [map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, hbStochOpDiag_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_ofIsSymm, ← hγ_def,
        ← hc_def, show (hbDetDiagMat lam η β * X.toMatrix * (hbDetDiagMat lam η β)ᵀ) (r₁, i) (r₂, i)
          = (hbBlock (lam i) η β * Xi * (hbBlock (lam i) η β)ᵀ) r₁ r₂ by
          simp [Matrix.mul_apply, Matrix.transpose_apply, hbDetDiagMat_apply,
            Matrix.blockDiagonal_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Xi]] at hentry
      rw [Matrix.sub_apply, Matrix.smul_apply]; fin_cases r₁ <;> fin_cases r₂ <;>
        (simp only [Xi, Matrix.of_apply, Pi, Fin.zero_eta, Fin.mk_one, smul_eq_mul, ↓reduceIte,
          hbTwoBlockMat_apply, Matrix.diagonal_apply, Matrix.zero_apply] at hentry ⊢;
         linear_combination hentry)
    have hres := symmTwoBlock_resolvent_00 (p0 := p0) (p1 := 0) hXi_symm
      (by simp [Pi, hp0_sq]) (by simp [Pi]) (by simp [Pi]) hsolve_i
    have hres' : (s - β) * ((s + β) ^ 2 - (1 + β - η * (1 - β) * lam i) ^ 2 * s) *
        Xi 0 0 = (1 + c * γ) * lam i * (s * (s + β)) := by
      change (s + -β * 1) * ((s - -β * 1) ^ 2 - (1 + β - (η * (1 - β)) * lam i) ^ 2 * s) *
        Xi 0 0 = _ at hres; rw [hp0_sq] at hres; linarith
    rw [show X.toMatrix (0, i) (0, i) = Xi 0 0 from rfl, hbPhi_def, ← mul_div_assoc,
      eq_div_iff (hden i).ne']; linear_combination hres'
  have hγ_eq : γ = (1 + c * γ) * ∑ i : Fin d, (lam i) ^ 2 * hbPhi (lam i) η β s := by
    conv_lhs => rw [show γ = ∑ i : Fin d, lam i * X.toMatrix (0, i) (0, i) by
      simp [hγ_def, Matrix.trace, Matrix.diag_apply]]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hXi_00 i]; ring
  have hcγ_eq : c * γ = (1 + c * γ) * hbSecularFn lam η β B s := by
    (conv_lhs => rw [hγ_eq]); rw [hbSecularFn_def, ← hc_def]; ring
  have h1cγ : 0 < 1 + c * γ := by linarith
  rw [show hbSecularFn lam η β B s = (c * γ) / (1 + c * γ) by rw [eq_div_iff h1cγ.ne']; linarith,
    div_lt_one h1cγ]; linarith
/-- Stochastic stability forces `η < 2 * (1 + β) / ((1 - β) * eigMax hH.1)`. -/
theorem hb_det_strict_of_stoch_stable [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B)
    {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hstab : gelfandRadius (hbStochOp hH.1 η β B) ≤ 1) :
    η < 2 * (1 + β) / ((1 - β) * eigMax hH.1) := by
  set L := eigMax hH.1; have hL_pos : 0 < L := eigMax_pos hH
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩; have habs₀ :=
    abs_hb_trace_le_of_det_le_one hH.1 hβ0 ((hb_det_upper_bound hH.posSemidef η β B).trans hstab) i₀
  rw [show sortedEigenvalues hH.1 i₀ = L from rfl] at habs₀
  have hden_pos : 0 < (1 - β) * L := mul_pos (by linarith) hL_pos
  have hη_le : η ≤ 2 * (1 + β) / ((1 - β) * L) :=
    (le_div_iff₀ hden_pos).mpr (by linarith [(abs_le.mp habs₀).1])
  rcases hη_le.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso; have hmul_eq : η * (1 - β) * L = 2 * (1 + β) := by
      have h := (div_eq_iff hden_pos.ne').mp heq.symm; linarith
    set c := η ^ 2 * (1 - β) ^ 2 / (B : ℝ); set N := c * L ^ 2 * (1 + β)
    have hc_pos : 0 < c :=
      div_pos (mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos (by linarith))) (Nat.cast_pos.mpr hB)
    have hN_pos : 0 < N := mul_pos (mul_pos hc_pos (sq_pos_of_pos hL_pos)) (by linarith)
    set δ := min (1 : ℝ) (N / 8); set s := 1 + δ; have hδ_pos : 0 < δ :=
      lt_min zero_lt_one (div_pos hN_pos (by norm_num))
    obtain ⟨hden_s, hphi_nn, hF_lt⟩ :=
      hb_secular_lt_one_of_gt_one hH hB hβ0 hβ1 hη hstab (by dsimp [s]; linarith : 1 < s)
    have hsingle : c * (L ^ 2 * hbPhi L η β s) ≤ hbSecularFn (sortedEigenvalues hH.1) η β B s := by
      rw [hbSecularFn_def]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i : Fin d ↦
        (sortedEigenvalues hH.1 i) ^ 2 * hbPhi (sortedEigenvalues hH.1 i) η β s)
        (fun i _ ↦ mul_nonneg (sq_nonneg _) (hphi_nn i)) (Finset.mem_univ i₀)) hc_pos.le
    have hden₀_eq : (s - β) * ((s + β) ^ 2 - (1 + β - η * (1 - β) * L) ^ 2 * s) =
        (s - β) * δ * (s - β ^ 2) := by
      rw [show (1 + β - η * (1 - β) * L) ^ 2 = (1 + β) ^ 2 by rw [hmul_eq]; ring]; dsimp [s]; ring
    have hden₀_pos : 0 < (s - β) * δ * (s - β ^ 2) := by
      have h0 := hden_s i₀; rwa [show sortedEigenvalues hH.1 i₀ = L from rfl, hden₀_eq] at h0
    have hden₀_le : (s - β) * δ * (s - β ^ 2) ≤ N / 2 := by
      have h12 : (s - β) * δ ≤ 2 * δ :=
        mul_le_mul_of_nonneg_right (by dsimp [s]; linarith [min_le_left (1 : ℝ) (N / 8)]) hδ_pos.le
      have h123 : (s - β) * δ * (s - β ^ 2) ≤ 2 * δ * 2 := mul_le_mul h12
        (by dsimp [s]; nlinarith [min_le_left (1 : ℝ) (N / 8)]) (by nlinarith) (by positivity)
      linarith [min_le_right (1 : ℝ) (N / 8)]
    have hnum_ge : N ≤ c * L ^ 2 * (s * (s + β)) :=
      mul_le_mul_of_nonneg_left (by dsimp [s]; nlinarith) (mul_pos hc_pos (sq_pos_of_pos hL_pos)).le
    linarith [show 2 ≤ c * (L ^ 2 * hbPhi L η β s) by
      rw [hbPhi_def, hden₀_eq, ← mul_assoc, ← mul_div_assoc, le_div_iff₀ hden₀_pos]; linarith]
/-- Secular stability bound `F(1) ≤ 1` under `gelfandRadius (hbStochOp hH.1 η β B) ≤ 1`. -/
theorem hb_secular_le_one_of_stable [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B)
    {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hstab : gelfandRadius (hbStochOp hH.1 η β B) ≤ 1) :
    hbSecularFn (sortedEigenvalues hH.1) η β B 1 ≤ 1 := by
  let lam := sortedEigenvalues hH.1
  have hmul_lt := (lt_div_iff₀ (mul_pos (by linarith) (eigMax_pos hH))).mp
    (hb_det_strict_of_stoch_stable hH hB hβ0 hβ1 hη hstab)
  have hden1_ne : ∀ i, (1 - β) * ((1 + β) ^ 2 - (1 + β - η * (1 - β) * lam i) ^ 2 * 1) ≠ 0 := by
    intro i; have hle_i : η * (1 - β) * lam i ≤ η * (1 - β) * eigMax hH.1 :=
      mul_le_mul_of_nonneg_left (sortedEigenvalues_le_eigMax hH.1 i) (mul_pos hη (by linarith)).le
    have hpos_i := mul_pos (mul_pos hη (by linarith : 0 < 1 - β)) (pos_sortedEigenvalues hH i)
    rw [show (1 + β) ^ 2 - (1 + β - η * (1 - β) * lam i) ^ 2 * 1 =
      (η * (1 - β) * lam i) * (2 * (1 + β) - η * (1 - β) * lam i) by ring]
    exact (mul_pos (by linarith) (mul_pos hpos_i (by linarith))).ne'
  let seq : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hseq_gt : ∀ n : ℕ, 1 < seq n := fun n ↦ lt_add_of_pos_right 1 (by positivity)
  have hseq_lim : Tendsto seq atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h
  have hlim_F : Tendsto (fun n ↦ hbSecularFn lam η β B (seq n)) atTop
      (𝓝 (hbSecularFn lam η β B 1)) := by
    simp only [hbSecularFn_def, hbPhi_def]
    refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
    exact tendsto_const_nhds.mul (Tendsto.div (hseq_lim.mul (hseq_lim.add tendsto_const_nhds))
      ((hseq_lim.sub tendsto_const_nhds).mul (((hseq_lim.add tendsto_const_nhds).pow 2).sub
        (tendsto_const_nhds.mul hseq_lim))) (hden1_ne i))
  exact le_of_tendsto hlim_F (Eventually.of_forall fun n ↦
    (hb_secular_lt_one_of_gt_one hH hB hβ0 hβ1 hη hstab (hseq_gt n)).2.2.le)
/-- Stochastic Heavy Ball covariance spectral radius `gelfandRadius (hbStochOp hH η β B)`. -/
noncomputable def hbSpectralRadius (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (η β : ℝ) (B : ℕ) : ℝ := gelfandRadius (hbStochOp hH η β B)
lemma hbSpectralRadius_def (H : Matrix (Fin d) (Fin d) ℝ) (hH η β B) :
    hbSpectralRadius H hH η β B = gelfandRadius (hbStochOp hH η β B) := rfl
theorem hbSpectralRadius_nonneg (H : Matrix (Fin d) (Fin d) ℝ) (hH η β B) :
    0 ≤ hbSpectralRadius H hH η β B := gelfandRadius_nonneg _
/-- Optimal stochastic Heavy Ball covariance spectral radius over `η > 0` and `β ∈ [0, 1)`. -/
noncomputable def hbOptimalSpectralRadius (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (B : ℕ) : ℝ := sInf {r : ℝ | ∃ η > 0, ∃ β ∈ Set.Ico (0 : ℝ) 1, r = hbSpectralRadius H hH η β B}
lemma hbOptimalSpectralRadius_def (H : Matrix (Fin d) (Fin d) ℝ) (hH B) : hbOptimalSpectralRadius H
    hH B = sInf {r : ℝ | ∃ η > 0, ∃ β ∈ Set.Ico (0 : ℝ) 1, r = hbSpectralRadius H hH η β B} := rfl
theorem hbOptimalSpectralRadius_nonneg (H : Matrix (Fin d) (Fin d) ℝ) (hH B) :
    0 ≤ hbOptimalSpectralRadius H hH B := Real.sInf_nonneg fun _ ⟨η, _, β, _, h⟩ ↦
  h ▸ hbSpectralRadius_nonneg H hH η β B
theorem hbOptimalSpectralRadius_le_of_mem (H : Matrix (Fin d) (Fin d) ℝ) (hH B) {η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    hbOptimalSpectralRadius H hH B ≤ hbSpectralRadius H hH η β B := csInf_le
  ⟨0, fun _ ⟨η', _, β', _, h⟩ ↦ h ▸ hbSpectralRadius_nonneg H hH η' β' B⟩ ⟨η, hη, β, hβ, rfl⟩
theorem le_hbOptimalSpectralRadius (H : Matrix (Fin d) (Fin d) ℝ) (hH B) {c : ℝ}
    (hc : ∀ η > 0, ∀ β ∈ Set.Ico (0 : ℝ) 1, c ≤ hbSpectralRadius H hH η β B) :
    c ≤ hbOptimalSpectralRadius H hH B := le_csInf ⟨_, 1, zero_lt_one, 0, ⟨le_rfl, zero_lt_one⟩,
  rfl⟩ fun _ ⟨η, hη, β, hβ, h⟩ ↦ h ▸ hc η hη β hβ
/-- Exact fourth-moment Heavy Ball covariance spectral radius `ρ(hbStochOpExact hH η β B)`. -/
noncomputable def hbSpectralRadiusExact (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (η β : ℝ) (B : ℕ) : ℝ := gelfandRadius (hbStochOpExact hH η β B)
lemma hbSpectralRadiusExact_def (H : Matrix (Fin d) (Fin d) ℝ) (hH η β B) :
    hbSpectralRadiusExact H hH η β B = gelfandRadius (hbStochOpExact hH η β B) := rfl
theorem hbSpectralRadiusExact_nonneg (H : Matrix (Fin d) (Fin d) ℝ) (hH η β B) :
    0 ≤ hbSpectralRadiusExact H hH η β B := gelfandRadius_nonneg _
/-- Optimal exact fourth-moment Heavy Ball covariance spectral radius. -/
noncomputable def hbOptimalSpectralRadiusExact (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (B : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ η > 0, ∃ β ∈ Set.Ico (0 : ℝ) 1, r = hbSpectralRadiusExact H hH η β B}
lemma hbOptimalSpectralRadiusExact_def (H : Matrix (Fin d) (Fin d) ℝ) (hH B) :
    hbOptimalSpectralRadiusExact H hH B =
      sInf {r : ℝ | ∃ η > 0, ∃ β ∈ Set.Ico (0 : ℝ) 1, r = hbSpectralRadiusExact H hH η β B} := rfl
theorem hbOptimalSpectralRadiusExact_nonneg (H : Matrix (Fin d) (Fin d) ℝ) (hH B) :
    0 ≤ hbOptimalSpectralRadiusExact H hH B := Real.sInf_nonneg fun _ ⟨η, _, β, _, h⟩ ↦
  h ▸ hbSpectralRadiusExact_nonneg H hH η β B
theorem hbOptimalSpectralRadiusExact_le_of_mem (H : Matrix (Fin d) (Fin d) ℝ) (hH B) {η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    hbOptimalSpectralRadiusExact H hH B ≤ hbSpectralRadiusExact H hH η β B := csInf_le
  ⟨0, fun _ ⟨η', _, β', _, h⟩ ↦ h ▸ hbSpectralRadiusExact_nonneg H hH η' β' B⟩ ⟨η, hη, β, hβ, rfl⟩
/-- Monotonicity `hbOptimalSpectralRadius H hH.1 B ≤ hbOptimalSpectralRadiusExact H hH.1 B`. -/
theorem hbOptimalSpectralRadius_le_exact [NeZero d] (hH : H.PosSemidef) (B : ℕ) :
    hbOptimalSpectralRadius H hH.1 B ≤ hbOptimalSpectralRadiusExact H hH.1 B :=
  le_csInf ⟨_, 1, zero_lt_one, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩ fun _ ⟨η, hη, β, hβ, h⟩ ↦
    h ▸ (hbOptimalSpectralRadius_le_of_mem H hH.1 B hη hβ).trans
      (hb_stochOp_le_exact_radius hH η β B)
end Papers.arxiv_2606_19179
