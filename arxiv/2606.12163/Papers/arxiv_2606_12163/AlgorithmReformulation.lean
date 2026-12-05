module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Kernel-based identification of nonlinear port-Hamiltonian systems", arXiv:2606.12163,
   https://arxiv.org/abs/2606.12163. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12163.AlgorithmDefs
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Basic.Real.Basic

/-!
# Biaffine LMI Reformulation, PSD-Convexity, and Subproblem Solvability

Formalization of Sections 5.1 and 5.2 of Shali and van Waarde (`arXiv:2606.12163`), proved under
standard Lean axioms: Schur-complement and biaffine LMI reformulations (including the unguarded
Schur disproof without `0 ≤ p_i` and exact `finCost`/`objF` minimizer equivalence), PSD-convexity
and Fréchet derivatives of `lmiA`, `blockA`, `blockB`, `blockD · θ`, and `objF`, convexity and
`rhoF`-strong convexity of `objF`, strict feasibility and minimizer attainment/uniqueness for each
convexified subproblem, the unguarded strict-feasibility disproof without squaring `p_i` together
with strict feasibility of `initTheta`, and output-augmented biaffine/affine LMI reformulations.
-/

public noncomputable section

namespace Papers.arxiv_2606_12163

open scoped InnerProductSpace Matrix MatrixOrder Topology Kronecker

/-! ### Private Matrix, Block, Derivative, and Spectral Helpers -/

section PrivateHelpers
private lemma dotProduct_self_nonneg {κ : Type*} [Fintype κ] (x : κ → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
private lemma dotProduct_self_pos {κ : Type*} [Fintype κ] {x : κ → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
private lemma fromBlocks_sub {ι₁ ι₂ κ₁ κ₂ R : Type*} [AddCommGroup R]
    (A₁ A₂ : Matrix ι₁ κ₁ R) (B₁ B₂ : Matrix ι₁ κ₂ R)
    (C₁ C₂ : Matrix ι₂ κ₁ R) (D₁ D₂ : Matrix ι₂ κ₂ R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  simp only [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
private lemma posDef_fromBlocks_diag_iff {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₂ ℝ) :
    (Matrix.fromBlocks A 0 0 B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  have _ := Fintype.ofFinite ι₁; have _ := Fintype.ofFinite ι₂
  have hH : (Matrix.fromBlocks A 0 0 B).IsHermitian ↔ A.IsHermitian ∧ B.IsHermitian := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ ↦ ?_⟩
    · ext i j; simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h (.inl i)) (.inl j)
    · ext i j; simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h (.inr i)) (.inr j)
    · ext (i | i) (j | j) <;> first
        | exact congr_fun (congr_fun hA i) j
        | exact congr_fun (congr_fun hB i) j
        | simp [Matrix.conjTranspose_apply]
  have hQ : ∀ v : ι₁ ⊕ ι₂ → ℝ, star v ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) + star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) :=
    fun v ↦ by simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, star_trivial,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, Function.comp_apply]
  simp_rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hM, hq⟩ ↦ ?_, fun ⟨⟨hA, hqA⟩, ⟨hB, hqB⟩⟩ ↦ ⟨hH.mpr ⟨hA, hB⟩, fun {v} hv ↦ ?_⟩⟩
  · have ⟨hA, hB⟩ := hH.mp hM
    refine ⟨⟨hA, fun {x} hx ↦ ?_⟩, ⟨hB, fun {y} hy ↦ ?_⟩⟩
    · have h := hq (x := Sum.elim x 0) fun h0 ↦ hx (funext fun i ↦ congr_fun h0 (.inl i))
      rw [hQ] at h; simpa [Function.comp_def] using h
    · have h := hq (x := Sum.elim 0 y) fun h0 ↦ hy (funext fun i ↦ congr_fun h0 (.inr i))
      rw [hQ] at h; simpa [Function.comp_def] using h
  · rw [hQ]; by_cases h1 : v ∘ Sum.inl = 0
    · have h2 : v ∘ Sum.inr ≠ 0 := fun h2 ↦ hv <| funext fun x ↦ by
        cases x with | inl i => exact congr_fun h1 i | inr i => exact congr_fun h2 i
      rw [h1]; simpa using hqB h2
    · by_cases h2 : v ∘ Sum.inr = 0
      · rw [h2]; simpa using hqA h1
      · exact add_pos (hqA h1) (hqB h2)
private lemma isHermitian_blockDiagonal_iff {ι κ : Type*} [DecidableEq ι] (f : ι → Matrix κ κ ℝ) :
    (Matrix.blockDiagonal f).IsHermitian ↔ ∀ i, (f i).IsHermitian := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · ext a b; simpa [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply] using
      congr_fun (congr_fun h (a, i)) (b, i)
  · ext ⟨a, i⟩ ⟨b, j⟩; by_cases hij : i = j
    · subst hij; simpa [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply] using
        congr_fun (congr_fun (h i) a) b
    · simp [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply, hij, Ne.symm hij]
private lemma quad_blockDiagonal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : ι → Matrix κ κ ℝ) (v : κ × ι → ℝ) :
    star v ⬝ᵥ (Matrix.blockDiagonal f *ᵥ v) =
      ∑ i : ι, star (fun a ↦ v (a, i)) ⬝ᵥ (f i *ᵥ fun a ↦ v (a, i)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply, star_trivial,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
private lemma quad_blockDiagonal_single {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : ι → Matrix κ κ ℝ) (i : ι) (x : κ → ℝ) :
    let v : κ × ι → ℝ := fun p ↦ if p.2 = i then x p.1 else 0
    star v ⬝ᵥ (Matrix.blockDiagonal f *ᵥ v) = star x ⬝ᵥ (f i *ᵥ x) := by
  intro v; rw [quad_blockDiagonal f v, Finset.sum_eq_single i]
  · simp [v]
  · intro j _ hji; simp [v, hji, dotProduct, Matrix.mulVec]
  · intro hi; exact absurd (Finset.mem_univ i) hi
private lemma posSemidef_blockDiagonal_iff {ι κ : Type*} [Finite ι] [DecidableEq ι] [Finite κ]
    (f : ι → Matrix κ κ ℝ) : (Matrix.blockDiagonal f).PosSemidef ↔ ∀ i, (f i).PosSemidef := by
  have _ := Fintype.ofFinite ι; have _ := Fintype.ofFinite κ
  simp_rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, hq⟩ i ↦ ⟨(isHermitian_blockDiagonal_iff f).mp hH i, fun x ↦ by
      rw [← quad_blockDiagonal_single f i x]; exact hq _⟩,
    fun h ↦ ⟨(isHermitian_blockDiagonal_iff f).mpr fun i ↦ (h i).1, fun v ↦ by
      rw [quad_blockDiagonal f v]; exact Finset.sum_nonneg fun i _ ↦ (h i).2 _⟩⟩
private lemma posDef_blockDiagonal_iff {ι κ : Type*} [Finite ι] [DecidableEq ι] [Finite κ]
    (f : ι → Matrix κ κ ℝ) : (Matrix.blockDiagonal f).PosDef ↔ ∀ i, (f i).PosDef := by
  have _ := Fintype.ofFinite ι; have _ := Fintype.ofFinite κ
  simp_rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, hq⟩ i ↦ ⟨(isHermitian_blockDiagonal_iff f).mp hH i, fun {x} hx ↦ by
      rw [← quad_blockDiagonal_single f i x]
      exact hq fun hv0 ↦ hx <| funext fun a ↦ by simpa using congr_fun hv0 (a, i)⟩,
    fun h ↦ ⟨(isHermitian_blockDiagonal_iff f).mpr fun i ↦ (h i).1, fun {v} hv ↦ ?_⟩⟩
  rw [quad_blockDiagonal f v]; obtain ⟨⟨a₀, i₀⟩, hne⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun i _ ↦ ?_)
    ⟨i₀, Finset.mem_univ i₀, (h i₀).2 (fun h0 ↦ hne (congr_fun h0 a₀))⟩
  by_cases hi : (fun a ↦ v (a, i)) = 0
  · simp [hi]
  · exact ((h i).2 hi).le
private lemma isClosed_posSemidef_set {ι : Type*} [Finite ι] :
    IsClosed {X : Matrix ι ι ℝ | X.PosSemidef} := by
  have _ := Fintype.ofFinite ι
  have hset : {X : Matrix ι ι ℝ | X.PosSemidef} =
      (⋂ i : ι, ⋂ j : ι, {X : Matrix ι ι ℝ | X j i = X i j}) ∩
        ⋂ v : ι → ℝ, {X : Matrix ι ι ℝ | 0 ≤ v ⬝ᵥ (X *ᵥ v)} := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm,
      star_trivial]
    exact and_congr_left fun _ ↦
      ⟨fun h i j ↦ by simpa [Matrix.transpose_apply] using congr_fun (congr_fun h i) j,
       fun h ↦ Matrix.ext fun i j ↦ by simpa [Matrix.transpose_apply] using h i j⟩
  have hentry : ∀ i j : ι, Continuous (fun X : Matrix ι ι ℝ ↦ X i j) := fun i j ↦
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      ({ toFun := fun X : Matrix ι ι ℝ ↦ X i j, map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ)).continuous
  rw [hset]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (hentry j i) (hentry i j)).inter (isClosed_iInter fun v ↦
      isClosed_le continuous_const (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
        ({ toFun := fun X : Matrix ι ι ℝ ↦ v ⬝ᵥ (X *ᵥ v)
           map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
           map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] } :
          Matrix ι ι ℝ →ₗ[ℝ] ℝ)).continuous)
private lemma isSymm_lmiA {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c : Fin N × Fin n → ℝ) :
    (lmiA F H i M c).IsSymm := by
  rw [Matrix.IsSymm, lmiA_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose]
private lemma isSymm_lmiB {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c : Fin N × Fin n → ℝ) :
    (lmiB F H i M c).IsSymm := by
  rw [Matrix.IsSymm, lmiB_def, Matrix.transpose_mul, Matrix.transpose_transpose]
private lemma isSymm_lmiZ {N n : ℕ} (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (i : Fin N) (v : Fin N × Fin n → ℝ) :
    (lmiZ G xDot u i v).IsSymm := by
  rw [Matrix.IsSymm, lmiZ_def, Matrix.fromBlocks_transpose]; simp
private lemma isSymm_lmiAk {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (M₀ M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c₀ c : Fin N × Fin n → ℝ) :
    (lmiAk F H i M₀ c₀ M c).IsSymm := by
  rw [lmiAk_def]; exact (isSymm_lmiA F H i M₀ c₀).neg.add (by
    rw [Matrix.IsSymm, lmiA_fderiv_def]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]; abel)
private lemma mul_replicateCol_fin1 {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (v : n → ℝ) :
    A * Matrix.replicateCol (Fin 1) v = Matrix.replicateCol (Fin 1) (A *ᵥ v) := by
  ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
private lemma dotProduct_mulVec_symm {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ} (hA : A.IsSymm)
    (x y : κ → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hA]
private lemma quad_proj_eq {κ : Type*} [Fintype κ] {A P : Matrix κ κ ℝ}
    (hPs : P.IsSymm) (hAP : A * P = A) (hPA : P * A = A) (x : κ → ℝ) :
    (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) = x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, hAP, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose, hPs.eq, Matrix.mulVec_mulVec, hPA]
private lemma exists_posDef_add_smul_one {κ : Type*} [Finite κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.IsSymm) : ∃ p : ℝ, (S + p • (1 : Matrix κ κ ℝ)).PosDef := by
  have _ := Fintype.ofFinite κ
  obtain ⟨ω, _, hω⟩ := Matrix.PosDef.exists_nonneg_posSemidef_add_smul
    (Matrix.isHermitian_iff_isSymm.mpr hS) Matrix.PosDef.one
  refine ⟨ω + 1, Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (hS.add (Matrix.isSymm_one.smul (ω + 1)))) fun x hx ↦ ?_⟩
  rw [add_smul, one_smul, ← add_assoc, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
  exact add_pos_of_nonneg_of_pos (hω.dotProduct_mulVec_nonneg x)
    (by simpa [star_trivial] using dotProduct_self_pos hx)
private lemma quad_combo_sub_eq {κ : Type*} [Fintype κ] {Q : Matrix κ κ ℝ} (hQ : Q.IsSymm)
    (x y : κ → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * (x ⬝ᵥ (Q *ᵥ x)) + b * (y ⬝ᵥ (Q *ᵥ y)) - (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y)) =
      a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_sub, dotProduct_smul, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_mulVec_symm hQ y x]
  rw [show b = 1 - a by linarith]; ring
private lemma convexOn_quadratic_of_posSemidef {κ : Type*} [Fintype κ]
    {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (fun x : κ → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff := quad_combo_sub_eq (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian) x y hab
  have hnn : 0 ≤ (x - y) ⬝ᵥ (Q *ᵥ (x - y)) := by
    simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (x - y)
  have hprod := mul_nonneg (mul_nonneg ha hb) hnn
  simp only [smul_eq_mul]; linarith
private def entryCLM {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] Matrix ι κ ℝ) (a : ι) (b : κ) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    ({ toFun := fun d ↦ L d a b
       map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp } : E →ₗ[ℝ] ℝ)
private lemma hasFDerivAt_toMatrix {E ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι] [Finite κ]
    {f : E → Matrix ι κ ℝ} {f' : E →L[ℝ] Matrix ι κ ℝ} {x : E}
    (h : ∀ a b, HasFDerivAt (fun y ↦ f y a b) (entryCLM f' a b) x) : HasFDerivAt f f' x := by
  have _ := Fintype.ofFinite ι; have _ := Fintype.ofFinite κ
  let toMat : (ι → κ → ℝ) →L[ℝ] Matrix ι κ ℝ := LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    ({ toFun := fun M ↦ Matrix.of M, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (ι → κ → ℝ) →ₗ[ℝ] Matrix ι κ ℝ)
  exact (toMat.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun a ↦
    hasFDerivAt_pi.mpr fun b ↦ h a b)).congr_fderiv (by ext d a b; rfl)
private lemma hasFDerivAt_zero_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : ∀ y, f y = 0) (hf' : ∀ d, f' d = 0) :
    HasFDerivAt f f' x := by
  have hc := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  rw [show (fun _ : E ↦ (0 : ℝ)) = f from funext fun y ↦ (hf y).symm] at hc
  exact hc.congr_fderiv (by ext d; simp [hf' d])
private lemma hasFDerivAt_clm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E →L[ℝ] ℝ) (x : E) : HasFDerivAt (fun y ↦ f y * g y) (f x • g + g x • f) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,
    show (fun h ↦ f (x + h) * g (x + h) - f x * g x - (f x • g + g x • f) h) =
      fun h ↦ f h * g h from funext fun h ↦ by
        simp only [map_add, add_apply, smul_apply, smul_eq_mul]; ring, Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨c / (‖f‖ * ‖g‖ + 1), div_pos hc (by positivity), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have h1 : ‖f h * g h‖ ≤ (‖f‖ * ‖g‖) * ‖h‖ * ‖h‖ := by
    rw [norm_mul]
    calc ‖f h‖ * ‖g h‖ ≤ (‖f‖ * ‖h‖) * (‖g‖ * ‖h‖) :=
          mul_le_mul (f.le_opNorm h) (g.le_opNorm h) (norm_nonneg _) (by positivity)
      _ = (‖f‖ * ‖g‖) * ‖h‖ * ‖h‖ := by ring
  have h2 : (‖f‖ * ‖g‖) * ‖h‖ ≤ c := by
    nlinarith [norm_nonneg h, (le_div_iff₀ (by positivity : (0 : ℝ) < ‖f‖ * ‖g‖ + 1)).mp hh.le]
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))
private lemma hasFDerivAt_mat_entry_quad {E m n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (L : E →L[ℝ] Matrix m n ℝ) (x : E) (a b : n) :
    HasFDerivAt (fun y : E ↦ ((L y)ᵀ * L y) a b)
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
        ({ toFun := fun d ↦ ((L d)ᵀ * L x + (L x)ᵀ * L d) a b
           map_add' := fun _ _ ↦ by
             simp only [map_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
               Matrix.add_apply]; ring
           map_smul' := fun _ _ ↦ by
             simp only [map_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
               Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
          E →ₗ[ℝ] ℝ)) x := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) ↦
    hasFDerivAt_clm_mul (entryCLM L k a) (entryCLM L k b) x
  rw [show (fun y : E ↦ ∑ k : m, entryCLM L k a y * entryCLM L k b y) =
      fun y ↦ ((L y)ᵀ * L y) a b from funext fun y ↦ by simp [Matrix.mul_apply, entryCLM]] at hsum
  refine hsum.congr_fderiv ?_; ext d
  simp only [sum_apply, add_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, entryCLM, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
end PrivateHelpers

/-! ### 1. Schur Complement and Biaffine LMI Reformulations -/

section SchurAndEquivalence
variable {N n : ℕ}
/-- Disproof of the unguarded Schur-complement equivalence when nonnegativity `0 ≤ p` is omitted
(counterexample `n = 1`, `p = -1`, `r = 0`). -/
theorem disproof_lmi_schur_without_p_nonneg :
    ¬ (∀ (n : ℕ) [NeZero n] (p : ℝ) (r : Fin n → ℝ), r ⬝ᵥ r ≤ p ^ 2 ↔
      (0 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) ≤ Matrix.fromBlocks (p • 1)
        (Matrix.replicateCol (Fin 1) r) (Matrix.replicateRow (Fin 1) r)
        (Matrix.of fun _ _ ↦ p)) := by
  intro h; have h1 := (h 1 (-1 : ℝ) (0 : Fin 1 → ℝ)).mp (by simp)
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_fromBlocks_scalar_one_iff] at h1
  linarith [h1.1]
/-- Exact block identity expressing the biaffine Schur matrix in terms of `lmiX`, `lmiY`, `lmiZ`,
and `lmiResidual`. -/
theorem lmiX_transpose_mul_lmiY_add (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (i : Fin N)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ) (p : Fin N → ℝ) :
    (lmiX F i M)ᵀ * lmiY H i c + (lmiY H i c)ᵀ * lmiX F i M + lmiZ G xDot u i v + p i • 1 =
      Matrix.fromBlocks (p i • 1)
        (Matrix.replicateCol (Fin 1) (lmiResidual F H G xDot u i M c v))
        (Matrix.replicateRow (Fin 1) (lmiResidual F H G xDot u i M c v))
        (Matrix.of fun _ _ : Fin 1 ↦ p i) := by
  have hXY : (lmiX F i M)ᵀ * lmiY H i c = Matrix.fromBlocks 0
      (Matrix.replicateCol (Fin 1)
        ((blockRow F i * M * (blockRow F i)ᵀ) *ᵥ (blockRow H i *ᵥ c))) 0 0 := by
    rw [lmiX_def, Matrix.fromBlocks_transpose, lmiY_def, Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_mul, Matrix.mul_assoc, mul_replicateCol_fin1]
  have hYX : (lmiY H i c)ᵀ * lmiX F i M = Matrix.fromBlocks 0 0
      (Matrix.replicateRow (Fin 1)
        ((blockRow F i * M * (blockRow F i)ᵀ) *ᵥ (blockRow H i *ᵥ c))) 0 := by
    rw [show (lmiY H i c)ᵀ * lmiX F i M = ((lmiX F i M)ᵀ * lmiY H i c)ᵀ by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      hXY, Matrix.fromBlocks_transpose]; simp
  have h1 : (p i : ℝ) • (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) =
      Matrix.fromBlocks (p i • 1) 0 0 (Matrix.of fun _ _ : Fin 1 ↦ p i) := by
    ext (a | a) (b | b)
    · simp [Matrix.one_apply]
    · simp
    · simp
    · fin_cases a; fin_cases b; simp
  rw [hXY, hYX, lmiZ_def, h1]
  simp only [Matrix.fromBlocks_add, zero_add, add_zero, lmiResidual_def]
  congr 1 <;> (ext a b; simp [Pi.add_apply, Pi.sub_apply]; ring)
/-- Polarization identity `A_i(M, c) - B_i(M, c) = X_i(M)ᵀ Y_i(c) + Y_i(c)ᵀ X_i(M)`. -/
theorem lmiA_sub_lmiB (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c : Fin N × Fin n → ℝ) :
    lmiA F H i M c - lmiB F H i M c = (lmiX F i M)ᵀ * lmiY H i c + (lmiY H i c)ᵀ * lmiX F i M := by
  rw [lmiA_def, lmiB_def, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  abel
/-- Repaired per-sample LMI constraint equivalence incorporating `0 ≤ p_i`. -/
theorem lmi_constraint_iff (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (i : Fin N)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ) (p : Fin N → ℝ) :
    lmiB F H i M c - lmiA F H i M c - lmiZ G xDot u i v - p i • 1 ≤ 0 ↔
      0 ≤ p i ∧
        lmiResidual F H G xDot u i M c v ⬝ᵥ lmiResidual F H G xDot u i M c v ≤ (p i) ^ 2 := by
  rw [Matrix.le_iff, zero_sub,
    show -(lmiB F H i M c - lmiA F H i M c - lmiZ G xDot u i v - p i • 1) =
        (lmiX F i M)ᵀ * lmiY H i c + (lmiY H i c)ᵀ * lmiX F i M +
          lmiZ G xDot u i v + p i • 1 by rw [← lmiA_sub_lmiB F H i M c]; abel,
    lmiX_transpose_mul_lmiY_add, Matrix.posSemidef_fromBlocks_scalar_one_iff]
/-- Complete characterization of membership in the compact feasible set `feasibleSet`. -/
theorem mem_feasibleSet_iff_nonneg_residual {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ : Theta N n} :
    θ ∈ feasibleSet F H G xDot u ↔
      IsNonnegMat (thetaM θ) ∧ ∀ i : Fin N, 0 ≤ thetaP θ i ∧
        lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ) ⬝ᵥ
          lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ) ≤ (thetaP θ i) ^ 2 := by
  rw [mem_feasibleSet_iff, Matrix.le_iff, zero_sub, blockB_def, blockA_def, fromBlocks_sub,
    Matrix.fromBlocks_neg, ← Matrix.blockDiagonal_sub, ← Matrix.blockDiagonal_neg]
  simp only [sub_zero, zero_sub, neg_zero, neg_neg]
  rw [Matrix.posSemidef_fromBlocks_zero_iff, posSemidef_blockDiagonal_iff,
    ← isNonnegMat_iff_add_transpose_posSemidef, and_comm]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← lmi_constraint_iff F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ) (thetaP θ),
    Matrix.le_iff, zero_sub]; simp only [Pi.neg_apply, Pi.sub_apply]
  rw [show -(lmiB F H i (thetaM θ) (thetaC θ) -
        (lmiA F H i (thetaM θ) (thetaC θ) + lmiZ G xDot u i (thetaV θ) + thetaP θ i • 1)) =
      -(lmiB F H i (thetaM θ) (thetaC θ) - lmiA F H i (thetaM θ) (thetaC θ) -
        lmiZ G xDot u i (thetaV θ) - thetaP θ i • 1) by abel]
/-- Lifting `(M, c, v)` by choosing `p_i = ‖r_i‖` preserves the objective value exactly. -/
theorem finCost_eq_objF_of_p (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (α β γ : ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ) :
    finCost xDot u F H G α β γ M c v = objF α β γ F H G (mkTheta
      (fun i ↦ √(lmiResidual F H G xDot u i M c v ⬝ᵥ lmiResidual F H G xDot u i M c v)) M c v) := by
  rw [finCost_def, finMisfit_def, objF_def, thetaP_mkTheta, thetaM_mkTheta, thetaC_mkTheta,
    thetaV_mkTheta]
  congr 3; simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (Real.mul_self_sqrt (dotProduct_self_nonneg _)).symm
/-- For any nonnegative matrix `M`, lifting `(M, c, v)` with `p_i = ‖r_i‖` yields a feasible
point in `feasibleSet`. -/
theorem mkTheta_sqrt_mem_feasibleSet {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ}
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hM : IsNonnegMat M) (c v : Fin N × Fin n → ℝ) :
    mkTheta (fun i ↦ √(lmiResidual F H G xDot u i M c v ⬝ᵥ lmiResidual F H G xDot u i M c v))
      M c v ∈ feasibleSet F H G xDot u := by
  rw [mem_feasibleSet_iff_nonneg_residual]
  simp only [thetaM_mkTheta, thetaP_mkTheta, thetaC_mkTheta, thetaV_mkTheta]
  exact ⟨hM, fun i ↦ ⟨Real.sqrt_nonneg _, by rw [Real.sq_sqrt (dotProduct_self_nonneg _)]⟩⟩
/-- On any feasible point `θ ∈ feasibleSet`, the lifted objective `objF` upper-bounds `finCost`. -/
theorem finCost_le_objF_of_feasible {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ}
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} {α β γ : ℝ} {θ : Theta N n}
    (hθ : θ ∈ feasibleSet F H G xDot u) :
    finCost xDot u F H G α β γ (thetaM θ) (thetaC θ) (thetaV θ) ≤ objF α β γ F H G θ := by
  have ⟨_, hres⟩ := mem_feasibleSet_iff_nonneg_residual.mp hθ
  rw [finCost_def, finMisfit_def, objF_def]
  have hp : thetaP θ ⬝ᵥ thetaP θ = ∑ i : Fin N, (thetaP θ i) ^ 2 := by simp [dotProduct, sq]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hres i).2; linarith
/-- Exact minimizer equivalence between `finCost` and `objF` on `feasibleSet`. -/
theorem isMinOn_finCost_iff_feasibleSet (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (α β γ : ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c v : Fin N × Fin n → ℝ) :
    IsMinOn (fun t : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
        (Fin N × Fin n → ℝ) × (Fin N × Fin n → ℝ) ↦ finCost xDot u F H G α β γ t.1 t.2.1 t.2.2)
      ({M' | IsNonnegMat M'} ×ˢ Set.univ ×ˢ Set.univ) (M, c, v) ↔
    IsMinOn (objF α β γ F H G) (feasibleSet F H G xDot u)
      (mkTheta (fun i ↦ √(lmiResidual F H G xDot u i M c v ⬝ᵥ lmiResidual F H G xDot u i M c v))
        M c v) := by
  refine ⟨fun hmin θ hθ ↦ ?_, fun hmin t ht ↦ ?_⟩
  · have hmem : (thetaM θ, thetaC θ, thetaV θ) ∈ ({M' | IsNonnegMat M'} ×ˢ Set.univ ×ˢ Set.univ) :=
      ⟨(mem_feasibleSet_iff_nonneg_residual.mp hθ).1, trivial, trivial⟩
    change objF α β γ F H G _ ≤ objF α β γ F H G θ; rw [← finCost_eq_objF_of_p]
    exact le_trans (hmin hmem) (finCost_le_objF_of_feasible hθ)
  · change finCost xDot u F H G α β γ M c v ≤ finCost xDot u F H G α β γ t.1 t.2.1 t.2.2
    rw [finCost_eq_objF_of_p, finCost_eq_objF_of_p]
    exact hmin (mkTheta_sqrt_mem_feasibleSet ht.1 t.2.1 t.2.2)
/-- Any minimizer `θ` of `objF` on `feasibleSet` projects to a minimizer `(M, c, v)` of `finCost`
and achieves equality `(p_i)^2 = ‖r_i‖^2` for every sample `i`. -/
theorem isMinOn_finCost_of_isMinOn_feasibleSet {xDot : Fin N → EuclideanSpace ℝ (Fin n)}
    {u : Fin N → ℝ} {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} {α β γ : ℝ} {θ : Theta N n}
    (hθ_mem : θ ∈ feasibleSet F H G xDot u)
    (hθ_min : IsMinOn (objF α β γ F H G) (feasibleSet F H G xDot u) θ) :
    IsMinOn (fun t : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
        (Fin N × Fin n → ℝ) × (Fin N × Fin n → ℝ) ↦ finCost xDot u F H G α β γ t.1 t.2.1 t.2.2)
      ({M' | IsNonnegMat M'} ×ˢ Set.univ ×ˢ Set.univ) (thetaM θ, thetaC θ, thetaV θ) ∧
    ∀ i : Fin N, (thetaP θ i) ^ 2 =
      lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ) ⬝ᵥ
        lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ) := by
  have ⟨hM, hres⟩ := mem_feasibleSet_iff_nonneg_residual.mp hθ_mem
  let θ' := mkTheta (fun i ↦ √(lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ) ⬝ᵥ
      lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ))) (thetaM θ) (thetaC θ) (thetaV θ)
  have heq : objF α β γ F H G θ = objF α β γ F H G θ' :=
    le_antisymm (hθ_min (mkTheta_sqrt_mem_feasibleSet hM (thetaC θ) (thetaV θ)))
      (by rw [← finCost_eq_objF_of_p]; exact finCost_le_objF_of_feasible hθ_mem)
  refine ⟨(isMinOn_finCost_iff_feasibleSet xDot u F H G α β γ
      (thetaM θ) (thetaC θ) (thetaV θ)).mpr (fun ϑ hϑ ↦ by rw [← heq]; exact hθ_min hϑ), ?_⟩
  have hsum_eq : ∑ i : Fin N, ((thetaP θ i) ^ 2 -
      lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ) ⬝ᵥ
        lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 := (finCost_eq_objF_of_p xDot u F H G α β γ (thetaM θ) (thetaC θ) (thetaV θ)).symm
    rw [h1, objF_def, finCost_def, finMisfit_def] at heq
    have hdot : thetaP θ ⬝ᵥ thetaP θ = ∑ i : Fin N, (thetaP θ i) ^ 2 := by simp [dotProduct, sq]
    linarith
  intro i
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hres j).2).mp
    hsum_eq i (Finset.mem_univ i)]
end SchurAndEquivalence

/-! ### 2. PSD-Convexity, Fréchet Derivatives, Linearized LMIs, and Strong Convexity -/

section ConvexityAndDerivatives
variable {N n : ℕ}
/-- Block-diagonal composition preserves PSD-convexity. -/
theorem isPsdConvexOn_blockDiagonal {E ι κ : Type*} [AddCommMonoid E] [Module ℝ E]
    [Finite ι] [DecidableEq ι] [Finite κ] {s : Set E}
    {A : ι → E → Matrix κ κ ℝ} (hA : ∀ i, Matrix.IsPsdConvexOn s (A i)) :
    Matrix.IsPsdConvexOn s (fun x ↦ Matrix.blockDiagonal fun i ↦ A i x) := by
  have _ := Fintype.ofFinite ι; have _ := Fintype.ofFinite κ
  rw [Matrix.isPsdConvexOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · rw [← Matrix.isHermitian_iff_isSymm, isHermitian_blockDiagonal_iff]
    exact fun i ↦ Matrix.isHermitian_iff_isSymm.mpr ((hA i).isSymm hx)
  · rw [Matrix.le_iff, ← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_smul,
      ← Matrix.blockDiagonal_add, ← Matrix.blockDiagonal_sub, posSemidef_blockDiagonal_iff]
    exact fun i ↦ Matrix.le_iff.mp ((hA i).le_combo hx hy ha hb hab)
private def lmiX_lin (F : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N) :
    (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ × (Fin N × Fin n → ℝ)) →ₗ[ℝ]
      Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ where
  toFun p := lmiX F i p.1; map_add' _ _ := lmiX_add F i _ _; map_smul' _ _ := lmiX_smul F i _ _
private def lmiY_lin (H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N) :
    (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ × (Fin N × Fin n → ℝ)) →ₗ[ℝ]
      Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ where
  toFun p := lmiY H i p.2; map_add' _ _ := lmiY_add H i _ _; map_smul' _ _ := lmiY_smul H i _ _
/-- The map `(M, c) ↦ A_i(M, c)` is PSD-convex on the entire parameter space. -/
theorem isPsdConvexOn_lmiA (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N) :
    Matrix.IsPsdConvexOn (Set.univ : Set (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
        (Fin N × Fin n → ℝ))) (fun p ↦ lmiA F H i p.1 p.2) := by
  simpa only [Pi.add_def, Function.comp_def, LinearMap.coe_toAffineMap, Set.preimage_univ,
    lmiX_lin, lmiY_lin, LinearMap.coe_mk, AddHom.coe_mk, lmiA_def] using
    (Matrix.isPsdConvexOn_transpose_mul_self.comp_affineMap (lmiX_lin F i).toAffineMap).add
      (Matrix.isPsdConvexOn_transpose_mul_self.comp_affineMap (lmiY_lin H i).toAffineMap)
/-- The map `(M, c) ↦ B_i(M, c)` is PSD-convex on the entire parameter space. -/
theorem isPsdConvexOn_lmiB (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N) :
    Matrix.IsPsdConvexOn (Set.univ : Set (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ×
        (Fin N × Fin n → ℝ))) (fun p ↦ lmiB F H i p.1 p.2) := by
  simpa only [Function.comp_def, LinearMap.coe_toAffineMap, Set.preimage_univ,
    LinearMap.prod_apply, Function.prod_apply, lmiX_lin, lmiY_lin, LinearMap.coe_mk,
    AddHom.coe_mk, lmiB_def] using
    Matrix.isPsdConvexOn_sub_transpose_mul_sub.comp_affineMap
      ((lmiX_lin F i).prod (lmiY_lin H i)).toAffineMap
private def thetaMC_lin (N n : ℕ) :
    Theta N n →ₗ[ℝ] (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ × (Fin N × Fin n → ℝ)) where
  toFun θ := (thetaM θ, thetaC θ); map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]
private def lmiZ_const (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) (xDot i).ofLp)
    (Matrix.replicateRow (Fin 1) (xDot i).ofLp) 0
private def lmiZ_p_lin (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (u : Fin N → ℝ) (i : Fin N) :
    Theta N n →ₗ[ℝ] Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ where
  toFun θ := Matrix.fromBlocks 0
    (Matrix.replicateCol (Fin 1) (-(u i • (blockRow G i *ᵥ thetaV θ))))
    (Matrix.replicateRow (Fin 1) (-(u i • (blockRow G i *ᵥ thetaV θ)))) 0 + thetaP θ i • 1
  map_add' _ _ := by
    ext (a | a) (b | b)
    · by_cases h : a = b <;> simp [thetaP_add, h]
    · simp [thetaV_add, Matrix.mulVec_add]; ring
    · simp [thetaV_add, Matrix.mulVec_add]; ring
    · by_cases h : a = b <;> simp [thetaP_add, h]
  map_smul' _ _ := by
    ext (a | a) (b | b)
    · by_cases h : a = b <;> simp [thetaP_smul, h]
    · simp [thetaV_smul, Matrix.mulVec_smul]; ring
    · simp [thetaV_smul, Matrix.mulVec_smul]; ring
    · by_cases h : a = b <;> simp [thetaP_smul, h]
private lemma lmiZ_add_p_eq_affine (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (i : Fin N) (θ : Theta N n) :
    lmiZ G xDot u i (thetaV θ) + thetaP θ i • 1 = lmiZ_const xDot i + lmiZ_p_lin G u i θ := by
  rw [lmiZ_def, lmiZ_const, lmiZ_p_lin, LinearMap.coe_mk, AddHom.coe_mk, ← add_assoc,
    Matrix.fromBlocks_add]; ext (a | a) (b | b) <;> simp [sub_eq_add_neg]
private def addTranspose_lin (N n : ℕ) :
    Theta N n →ₗ[ℝ] Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ where
  toFun θ := thetaM θ + (thetaM θ)ᵀ
  map_add' _ _ := by simp only [thetaM_add, Matrix.transpose_add]; abel
  map_smul' _ _ := by simp only [thetaM_smul, Matrix.transpose_smul, smul_add, RingHom.id_apply]
/-- The compact block-diagonal concave constraint map `blockA` is PSD-convex on `Set.univ`. -/
theorem isPsdConvexOn_blockA (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) :
    Matrix.IsPsdConvexOn (Set.univ : Set (Theta N n)) (blockA F H G xDot u) := by
  have hdiag : ∀ i : Fin N, Matrix.IsPsdConvexOn (Set.univ : Set (Theta N n))
      (fun θ ↦ lmiA F H i (thetaM θ) (thetaC θ) + lmiZ G xDot u i (thetaV θ) + thetaP θ i • 1) :=
    fun i ↦ (((isPsdConvexOn_lmiA F H i).comp_affineMap (thetaMC_lin N n).toAffineMap).add
      (Matrix.isPsdConvexOn_affine Set.univ (C := lmiZ_const xDot i) (L := lmiZ_p_lin G u i)
        (by rw [Matrix.IsSymm, lmiZ_const, Matrix.fromBlocks_transpose]; simp)
        fun θ _ ↦ by
          rw [Matrix.IsSymm, lmiZ_p_lin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_add,
            Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_one]; simp)).congr
      (fun θ _ ↦ by simp only [Pi.add_apply, Function.comp_apply, LinearMap.coe_toAffineMap,
        thetaMC_lin, LinearMap.coe_mk, AddHom.coe_mk, ← lmiZ_add_p_eq_affine, add_assoc])
      convex_univ
  have hM : Matrix.IsPsdConvexOn (Set.univ : Set (Theta N n)) (fun θ ↦ thetaM θ + (thetaM θ)ᵀ) := by
    simpa only [zero_add, addTranspose_lin, LinearMap.coe_mk, AddHom.coe_mk] using
      Matrix.isPsdConvexOn_affine Set.univ (C := 0) Matrix.isSymm_zero (L := addTranspose_lin N n)
        fun θ _ ↦ by
          rw [Matrix.IsSymm, addTranspose_lin, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  rw [show blockA F H G xDot u = fun θ ↦ Matrix.fromBlocks (Matrix.blockDiagonal fun i : Fin N ↦
        lmiA F H i (thetaM θ) (thetaC θ) + lmiZ G xDot u i (thetaV θ) + thetaP θ i • 1)
      0 0 (thetaM θ + (thetaM θ)ᵀ) from funext fun θ ↦ blockA_def F H G xDot u θ]
  exact Matrix.isPsdConvexOn_fromBlocks_diag (isPsdConvexOn_blockDiagonal hdiag) hM
/-- The compact block-diagonal convex constraint map `blockB` is PSD-convex on `Set.univ`. -/
theorem isPsdConvexOn_blockB (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    Matrix.IsPsdConvexOn (Set.univ : Set (Theta N n)) (blockB F H) := by
  rw [show blockB F H = fun θ ↦ Matrix.fromBlocks
      (Matrix.blockDiagonal fun i : Fin N ↦ lmiB F H i (thetaM θ) (thetaC θ)) 0 0 0 from
    funext fun θ ↦ blockB_def F H θ]
  exact Matrix.isPsdConvexOn_fromBlocks_diag
    (isPsdConvexOn_blockDiagonal fun i ↦
      (isPsdConvexOn_lmiB F H i).comp_affineMap (thetaMC_lin N n).toAffineMap)
    (Matrix.isPsdConvexOn_const Matrix.isSymm_zero Set.univ)
/-- Continuous linear map realizing the Fréchet derivative of `θ ↦ A_i(thetaM θ, thetaC θ)`. -/
def lmiA_fderiv_clm (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N) (θ : Theta N n) :
    Theta N n →L[ℝ] Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d) (thetaC d)
      map_add' := fun _ _ ↦ by
        simp only [thetaM_add, thetaC_add, lmiA_fderiv_def, lmiX_add, lmiY_add,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [thetaM_smul, thetaC_smul, lmiA_fderiv_def, lmiX_smul, lmiY_smul,
          Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, RingHom.id_apply] }
/-- Evaluation formula for `lmiA_fderiv_clm`. -/
@[simp] theorem lmiA_fderiv_clm_apply (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (θ d : Theta N n) : lmiA_fderiv_clm F H i θ d =
      lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d) (thetaC d) := by rfl
/-- Explicit Fréchet derivative of `θ ↦ A_i(thetaM θ, thetaC θ)`. -/
theorem hasFDerivAt_lmiA (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (θ : Theta N n) :
    HasFDerivAt (fun ϑ : Theta N n ↦ lmiA F H i (thetaM ϑ) (thetaC ϑ))
      (lmiA_fderiv_clm F H i θ) θ := by
  let Lx := ((lmiX_lin F i).comp (thetaMC_lin N n)).toContinuousLinearMap
  let Ly := ((lmiY_lin H i).comp (thetaMC_lin N n)).toContinuousLinearMap
  refine hasFDerivAt_toMatrix fun a b ↦ ?_
  have hsum := (hasFDerivAt_mat_entry_quad Lx θ a b).fun_add (hasFDerivAt_mat_entry_quad Ly θ a b)
  rw [show (fun ϑ : Theta N n ↦ ((Lx ϑ)ᵀ * Lx ϑ) a b + ((Ly ϑ)ᵀ * Ly ϑ) a b) =
      fun ϑ ↦ lmiA F H i (thetaM ϑ) (thetaC ϑ) a b from funext fun _ ↦ by
        simp only [lmiA_def, Matrix.add_apply, Lx, Ly, LinearMap.coe_toContinuousLinearMap',
          LinearMap.comp_apply, lmiX_lin, lmiY_lin, thetaMC_lin, LinearMap.coe_mk,
          AddHom.coe_mk]] at hsum
  refine hsum.congr_fderiv ?_; ext d
  simp only [add_apply, entryCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, lmiA_fderiv_clm_apply, lmiA_fderiv_def, Lx, Ly, LinearMap.comp_apply, lmiX_lin,
    lmiY_lin, thetaMC_lin, Matrix.add_apply]; ring
/-- Explicit Fréchet derivative of the compact block-diagonal map `blockA`. -/
theorem hasFDerivAt_blockA (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    HasFDerivAt (blockA F H G xDot u) (blockA_fderiv F H G u θ) θ := by
  let Lx : Fin N → Theta N n →L[ℝ] Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
    fun i ↦ ((lmiX_lin F i).comp (thetaMC_lin N n)).toContinuousLinearMap
  let Ly : Fin N → Theta N n →L[ℝ] Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
    fun i ↦ ((lmiY_lin H i).comp (thetaMC_lin N n)).toContinuousLinearMap
  refine hasFDerivAt_toMatrix fun r s ↦ ?_
  rcases r with ⟨a, i⟩ | a <;> rcases s with ⟨b, j⟩ | b
  · by_cases hij : i = j
    · subst hij
      let zp := entryCLM (lmiZ_p_lin G u i).toContinuousLinearMap a b
      have htot := ((hasFDerivAt_mat_entry_quad (Lx i) θ a b).fun_add
        (hasFDerivAt_mat_entry_quad (Ly i) θ a b)).fun_add
        ((hasFDerivAt_const (lmiZ_const xDot i a b) θ).fun_add zp.hasFDerivAt)
      rw [show (fun ϑ : Theta N n ↦ (((Lx i ϑ)ᵀ * Lx i ϑ) a b + ((Ly i ϑ)ᵀ * Ly i ϑ) a b) +
            (lmiZ_const xDot i a b + zp ϑ)) =
          fun ϑ ↦ blockA F H G xDot u ϑ (.inl (a, i)) (.inl (b, i)) from funext fun ϑ ↦ by
        rw [show blockA F H G xDot u ϑ (.inl (a, i)) (.inl (b, i)) =
            (lmiA F H i (thetaM ϑ) (thetaC ϑ) + (lmiZ_const xDot i + lmiZ_p_lin G u i ϑ)) a b by
          rw [blockA_def, Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply_eq, add_assoc,
            lmiZ_add_p_eq_affine], lmiA_def]
        simp only [Matrix.add_apply, Lx, Ly, zp, entryCLM, LinearMap.coe_toContinuousLinearMap',
          LinearMap.comp_apply, lmiX_lin, lmiY_lin, thetaMC_lin, LinearMap.coe_mk,
          AddHom.coe_mk]] at htot
      refine htot.congr_fderiv ?_; ext d
      simp only [add_apply, zero_add, entryCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, blockA_fderiv_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.blockDiagonal_apply_eq, Matrix.add_apply, lmiA_fderiv_def, Lx, Ly, zp,
        LinearMap.comp_apply, lmiX_lin, lmiY_lin, thetaMC_lin, lmiZ_p_lin]; ring
    · exact hasFDerivAt_zero_entry (fun _ ↦ by simp [blockA_def, Matrix.blockDiagonal_apply, hij])
        (fun _ ↦ by simp [entryCLM, blockA_fderiv_apply, Matrix.blockDiagonal_apply, hij])
  · exact hasFDerivAt_zero_entry (fun _ ↦ by simp [blockA_def])
      (fun _ ↦ by simp [entryCLM, blockA_fderiv_apply])
  · exact hasFDerivAt_zero_entry (fun _ ↦ by simp [blockA_def])
      (fun _ ↦ by simp [entryCLM, blockA_fderiv_apply])
  · let Mclm := entryCLM (addTranspose_lin N n).toContinuousLinearMap a b
    have hM := Mclm.hasFDerivAt (x := θ)
    rw [show (⇑Mclm) = fun ϑ ↦ blockA F H G xDot u ϑ (.inr a) (.inr b) from
      funext fun _ ↦ by simp [blockA_def, Mclm, entryCLM, addTranspose_lin]] at hM
    exact hM.congr_fderiv (by ext d; simp [blockA_fderiv_apply, Mclm, entryCLM, addTranspose_lin])
/-- Directional derivative `∂B(θ)(d)` of the block-diagonal map `blockB` as a continuous linear
map. -/
def blockB_fderiv (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (θ : Theta N n) :
    Theta N n →L[ℝ] Matrix (BlockIdx N n) (BlockIdx N n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ Matrix.fromBlocks (Matrix.blockDiagonal fun i : Fin N ↦
        (lmiX F i (thetaM d) - lmiY H i (thetaC d))ᵀ * (lmiX F i (thetaM θ) - lmiY H i (thetaC θ)) +
        (lmiX F i (thetaM θ) - lmiY H i (thetaC θ))ᵀ * (lmiX F i (thetaM d) - lmiY H i (thetaC d)))
        0 0 0
      map_add' := fun d₁ d₂ ↦ by
        simp only [thetaM_add, thetaC_add, lmiX_add, lmiY_add, Matrix.fromBlocks_add, add_zero]
        congr 1; rw [← Matrix.blockDiagonal_add]; congr 1; funext i; simp only [Pi.add_apply]
        rw [show lmiX F i (thetaM d₁) + lmiX F i (thetaM d₂) -
            (lmiY H i (thetaC d₁) + lmiY H i (thetaC d₂)) =
            (lmiX F i (thetaM d₁) - lmiY H i (thetaC d₁)) +
            (lmiX F i (thetaM d₂) - lmiY H i (thetaC d₂)) by abel,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun r d ↦ by
        simp only [thetaM_smul, thetaC_smul, lmiX_smul, lmiY_smul, ← smul_sub,
          Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
          RingHom.id_apply, Matrix.fromBlocks_smul, smul_zero]
        congr 1; exact Matrix.blockDiagonal_smul r _ }
/-- Explicit evaluation of `blockB_fderiv`. -/
theorem blockB_fderiv_apply (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (θ d : Theta N n) :
    blockB_fderiv F H θ d = Matrix.fromBlocks (Matrix.blockDiagonal fun i : Fin N ↦
      (lmiX F i (thetaM d) - lmiY H i (thetaC d))ᵀ * (lmiX F i (thetaM θ) - lmiY H i (thetaC θ)) +
      (lmiX F i (thetaM θ) - lmiY H i (thetaC θ))ᵀ * (lmiX F i (thetaM d) - lmiY H i (thetaC d)))
      0 0 0 := by rfl
private lemma hasFDerivAt_blockB_entry (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (θ : Theta N n) (r s : BlockIdx N n) :
    HasFDerivAt (fun x ↦ blockB F H x r s) (entryCLM (blockB_fderiv F H θ) r s) θ := by
  let Ldiff : Fin N → Theta N n →L[ℝ] Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
    fun i ↦ ((lmiX_lin F i - lmiY_lin H i).comp (thetaMC_lin N n)).toContinuousLinearMap
  rcases r with ⟨a, i⟩ | a <;> rcases s with ⟨b, j⟩ | b
  · by_cases hij : i = j
    · subst hij
      have hq := hasFDerivAt_mat_entry_quad (Ldiff i) θ a b
      rw [show (fun ϑ : Theta N n ↦ ((Ldiff i ϑ)ᵀ * Ldiff i ϑ) a b) =
          fun ϑ ↦ blockB F H ϑ (.inl (a, i)) (.inl (b, i)) from funext fun _ ↦ by
            simp only [blockB_def, Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply_eq,
              lmiB_def, Ldiff, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
              LinearMap.sub_apply, lmiX_lin, lmiY_lin, thetaMC_lin, LinearMap.coe_mk,
              AddHom.coe_mk]] at hq
      exact hq.congr_fderiv (by
        ext d; simp only [entryCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, blockB_fderiv_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.blockDiagonal_apply_eq, Ldiff, LinearMap.comp_apply, LinearMap.sub_apply,
          lmiX_lin, lmiY_lin, thetaMC_lin])
    · exact hasFDerivAt_zero_entry (fun _ ↦ by simp [blockB_def, Matrix.blockDiagonal_apply, hij])
        (fun _ ↦ by simp [entryCLM, blockB_fderiv_apply, Matrix.blockDiagonal_apply, hij])
  all_goals
    exact hasFDerivAt_zero_entry (fun _ ↦ by simp [blockB_def])
      (fun _ ↦ by simp [entryCLM, blockB_fderiv_apply])
/-- Explicit Fréchet derivative of the compact block-diagonal map `blockB`. -/
theorem hasFDerivAt_blockB (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (θ : Theta N n) :
    HasFDerivAt (blockB F H) (blockB_fderiv F H θ) θ :=
  hasFDerivAt_toMatrix fun r s ↦ hasFDerivAt_blockB_entry F H θ r s
/-- For fixed `θ`, the linearized residual map `ϑ ↦ D(ϑ, θ)` is PSD-convex on `Set.univ`. -/
theorem isPsdConvexOn_blockD_fst (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    Matrix.IsPsdConvexOn (Set.univ : Set (Theta N n)) (fun ϑ ↦ blockD F H G xDot u ϑ θ) := by
  have hA := isPsdConvexOn_blockA F H G xDot u
  have hDA := hasFDerivAt_blockA F H G xDot u θ
  refine ((isPsdConvexOn_blockB F H).add (Matrix.isPsdConvexOn_affine Set.univ
    ((hA.isSymm (Set.mem_univ θ)).neg.add (hA.isSymm_fderiv hDA θ))
    (L := (-blockA_fderiv F H G u θ).toLinearMap) fun ϑ _ ↦ (hA.isSymm_fderiv hDA ϑ).neg)).congr
    (fun ϑ _ ↦ by
      simp only [Pi.add_apply, ContinuousLinearMap.coe_coe, neg_apply, blockD_def, map_sub]; abel)
    convex_univ
/-- Explicit Fréchet derivative of `ϑ ↦ D(ϑ, θ)` at `ϑ`. -/
theorem hasFDerivAt_blockD_fst (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (ϑ θ : Theta N n) :
    HasFDerivAt (fun x ↦ blockD F H G xDot u x θ)
      (blockB_fderiv F H ϑ - blockA_fderiv F H G u θ) ϑ := by
  refine hasFDerivAt_toMatrix fun a b ↦ ?_
  let eA := entryCLM (blockA_fderiv F H G u θ) a b
  have hLin : HasFDerivAt (fun x ↦ blockA_fderiv F H G u θ (x - θ) a b) eA ϑ := by
    simpa [show (fun x : Theta N n ↦ eA x - blockA_fderiv F H G u θ θ a b) =
        fun x ↦ blockA_fderiv F H G u θ (x - θ) a b from
      funext fun _ ↦ by simp [eA, entryCLM, map_sub]] using
      (eA.hasFDerivAt (x := ϑ)).fun_sub (hasFDerivAt_const (blockA_fderiv F H G u θ θ a b) ϑ)
  have htot := ((hasFDerivAt_blockB_entry F H ϑ a b).fun_sub
    (hasFDerivAt_const (blockA F H G xDot u θ a b) ϑ)).fun_sub hLin
  rw [show (fun x : Theta N n ↦
      blockB F H x a b - blockA F H G xDot u θ a b - blockA_fderiv F H G u θ (x - θ) a b) =
      fun x ↦ blockD F H G xDot u x θ a b from funext fun _ ↦ by simp [blockD_def]] at htot
  exact htot.congr_fderiv (by ext d; simp [eA, entryCLM])
/-- Euler homogeneity identity `∂A_i(M₀, c₀)(M₀, c₀) = 2 • A_i(M₀, c₀)`. -/
theorem lmiA_fderiv_self (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (M₀ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c₀ : Fin N × Fin n → ℝ) :
    lmiA_fderiv F H i M₀ c₀ M₀ c₀ = (2 : ℝ) • lmiA F H i M₀ c₀ := by
  rw [lmiA_fderiv_def, lmiA_def, two_smul]; abel
/-- Equivalent first-order Taylor expansion of the linearization `lmiAk`. -/
theorem lmiAk_eq_add_fderiv_sub (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (M₀ M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c₀ c : Fin N × Fin n → ℝ) :
    lmiAk F H i M₀ c₀ M c = lmiA F H i M₀ c₀ + lmiA_fderiv F H i M₀ c₀ (M - M₀) (c - c₀) := by
  have hsub : lmiA_fderiv F H i M₀ c₀ (M - M₀) (c - c₀) =
      lmiA_fderiv F H i M₀ c₀ M c - lmiA_fderiv F H i M₀ c₀ M₀ c₀ := by
    simpa [lmiA_fderiv_clm_apply] using map_sub (lmiA_fderiv_clm F H i (mkTheta 0 M₀ c₀ 0))
      (mkTheta 0 M c 0) (mkTheta 0 M₀ c₀ 0)
  rw [lmiAk_def, hsub, lmiA_fderiv_self, two_smul]; abel
/-- Explicit block-diagonal expansion of `blockD F H G xDot u ϑ θ` in terms of `lmiAk`. -/
theorem lmiAk_eq_subproblem_block (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (ϑ θ : Theta N n) :
    blockD F H G xDot u ϑ θ = Matrix.fromBlocks (Matrix.blockDiagonal fun i : Fin N ↦
      lmiB F H i (thetaM ϑ) (thetaC ϑ) - lmiAk F H i (thetaM θ) (thetaC θ) (thetaM ϑ) (thetaC ϑ) -
        lmiZ G xDot u i (thetaV ϑ) - thetaP ϑ i • 1) 0 0 (-(thetaM ϑ + (thetaM ϑ)ᵀ)) := by
  rw [blockD_def, blockB_def, blockA_def, blockA_fderiv_apply, fromBlocks_sub, fromBlocks_sub,
    ← Matrix.blockDiagonal_sub, ← Matrix.blockDiagonal_sub]; simp only [sub_zero, zero_sub]
  congr 1
  · congr 1; funext i; simp only [Pi.sub_apply]
    have hZ : lmiZ G xDot u i (thetaV θ) + Matrix.fromBlocks 0
          (Matrix.replicateCol (Fin 1) (-(u i • (blockRow G i *ᵥ thetaV (ϑ - θ)))))
          (Matrix.replicateRow (Fin 1) (-(u i • (blockRow G i *ᵥ thetaV (ϑ - θ))))) 0 =
        lmiZ G xDot u i (thetaV ϑ) := by
      rw [lmiZ_def, lmiZ_def, Matrix.fromBlocks_add]
      simp only [add_zero, thetaV_sub, Matrix.mulVec_sub, smul_sub]
      ext (a | a) (b | b) <;> simp [sub_eq_add_neg]
    have hP : thetaP θ i • (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) +
        thetaP (ϑ - θ) i • 1 = thetaP ϑ i • 1 := by
      rw [← add_smul, thetaP_sub, Pi.sub_apply, add_sub_cancel]
    rw [thetaM_sub, thetaC_sub, ← hZ, ← hP,
      lmiAk_eq_add_fderiv_sub F H i (thetaM θ) (thetaM ϑ) (thetaC θ) (thetaC ϑ)]; abel
  · simp only [thetaM_sub, Matrix.transpose_sub]; abel
/-- Schur-complement equivalence between the convex quadratic subproblem constraint and the affine
matrix inequality in each subproblem. -/
theorem subproblem_lmi_equivalence (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (i : Fin N)
    (M₀ M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c₀ c v : Fin N × Fin n → ℝ)
    (p : Fin N → ℝ) :
    lmiB F H i M c - lmiAk F H i M₀ c₀ M c - lmiZ G xDot u i v - p i • 1 ≤ 0 ↔
      (0 : Matrix ((Fin n ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 1)) ((Fin n ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 1)) ℝ) ≤
        Matrix.fromBlocks (lmiAk F H i M₀ c₀ M c + lmiZ G xDot u i v + p i • 1)
          (lmiX F i M - lmiY H i c)ᵀ (lmiX F i M - lmiY H i c) 1 := by
  have hsym : (lmiAk F H i M₀ c₀ M c + lmiZ G xDot u i v + p i • 1).IsSymm :=
    ((isSymm_lmiAk F H i M₀ M c₀ c).add (isSymm_lmiZ G xDot u i v)).add
      (Matrix.isSymm_one.smul (p i))
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_fromBlocks_sub_quad_iff, and_iff_right hsym,
    ← lmiB_def, Matrix.le_iff, Matrix.le_iff, zero_sub,
    show -(lmiB F H i M c - lmiAk F H i M₀ c₀ M c - lmiZ G xDot u i v - p i • 1) =
      lmiAk F H i M₀ c₀ M c + lmiZ G xDot u i v + p i • 1 - lmiB F H i M c by abel]
/-- Block-by-block characterization of membership in `subproblemSet`. -/
theorem mem_subproblemSet_iff_lmi {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ ϑ : Theta N n} :
    ϑ ∈ subproblemSet F H G xDot u θ ↔
      IsNonnegMat (thetaM ϑ) ∧ ∀ i : Fin N, lmiB F H i (thetaM ϑ) (thetaC ϑ) -
        lmiAk F H i (thetaM θ) (thetaC θ) (thetaM ϑ) (thetaC ϑ) -
        lmiZ G xDot u i (thetaV ϑ) - thetaP ϑ i • 1 ≤ 0 := by
  rw [mem_subproblemSet_iff, lmiAk_eq_subproblem_block, Matrix.le_iff, zero_sub,
    Matrix.fromBlocks_neg, ← Matrix.blockDiagonal_neg]; simp only [neg_zero, neg_neg]
  rw [Matrix.posSemidef_fromBlocks_zero_iff, posSemidef_blockDiagonal_iff,
    ← isNonnegMat_iff_add_transpose_posSemidef, and_comm]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by rw [Matrix.le_iff, zero_sub]; rfl
/-- The convexified subproblem feasible set `subproblemSet` is convex for every `θ`. -/
theorem convex_subproblemSet (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    Convex ℝ (subproblemSet F H G xDot u θ) := by
  intro ϑ₁ h₁ ϑ₂ h₂ a b ha hb hab; rw [mem_subproblemSet_iff] at h₁ h₂ ⊢
  rw [Matrix.le_iff, zero_sub] at h₁ h₂
  refine le_trans ((isPsdConvexOn_blockD_fst F H G xDot u θ).le_combo
    (Set.mem_univ ϑ₁) (Set.mem_univ ϑ₂) ha hb hab) ?_
  rw [Matrix.le_iff, zero_sub,
    show -(a • blockD F H G xDot u ϑ₁ θ + b • blockD F H G xDot u ϑ₂ θ) =
      a • -blockD F H G xDot u ϑ₁ θ + b • -blockD F H G xDot u ϑ₂ θ by simp [smul_neg]; abel]
  exact (h₁.smul ha).add (h₂.smul hb)
/-- Continuity of `blockA`. -/
theorem continuous_blockA (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) :
    Continuous (blockA F H G xDot u) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_blockA F H G xDot u θ).continuousAt
/-- Continuity of `blockB`. -/
theorem continuous_blockB (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    Continuous (blockB F H) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_blockB F H θ).continuousAt
/-- The feasible set `feasibleSet` is closed. -/
theorem isClosed_feasibleSet (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) :
    IsClosed (feasibleSet F H G xDot u) := by
  rw [show feasibleSet F H G xDot u =
      (fun θ ↦ blockA F H G xDot u θ - blockB F H θ) ⁻¹' {X | X.PosSemidef} by
    ext θ; change θ ∈ feasibleSet F H G xDot u ↔ (blockA F H G xDot u θ - blockB F H θ).PosSemidef
    rw [mem_feasibleSet_iff, Matrix.le_iff, zero_sub, neg_sub]]
  exact isClosed_posSemidef_set.preimage
    ((continuous_blockA F H G xDot u).sub (continuous_blockB F H))
/-- The convexified subproblem feasible set `subproblemSet` is closed for every `θ`. -/
theorem isClosed_subproblemSet (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    IsClosed (subproblemSet F H G xDot u θ) := by
  rw [show subproblemSet F H G xDot u θ =
      (fun ϑ ↦ -blockD F H G xDot u ϑ θ) ⁻¹' {X | X.PosSemidef} by
    ext ϑ; change ϑ ∈ subproblemSet F H G xDot u θ ↔ (-blockD F H G xDot u ϑ θ).PosSemidef
    rw [mem_subproblemSet_iff, Matrix.le_iff, zero_sub]]
  exact isClosed_posSemidef_set.preimage (continuous_iff_continuousAt.mpr fun ϑ ↦
    (hasFDerivAt_blockD_fst F H G xDot u ϑ θ).continuousAt).neg
/-- Convexity of the lifted objective `objF` when `F, H, G` are positive semidefinite and
`α, β, γ ≥ 0`. -/
theorem convexOn_objF {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosSemidef) (hH : H.PosSemidef) (hG : G.PosSemidef) :
    ConvexOn ℝ Set.univ (objF α β γ F H G) := by
  have hp : ConvexOn ℝ Set.univ (fun θ : Theta N n ↦ thetaP θ ⬝ᵥ thetaP θ) := by
    simpa only [Function.comp_def, Set.preimage_univ, ContinuousLinearMap.coe_coe, thetaP_clm_apply,
      Matrix.one_mulVec] using (convexOn_quadratic_of_posSemidef
        (Matrix.PosSemidef.one (n := Fin N))).comp_linearMap (thetaP_clm N n).toLinearMap
  have hFF_psd : (F ⊗ₖ F).PosSemidef := by
    simpa [Matrix.zero_kronecker, Matrix.nonneg_iff_posSemidef] using
      Matrix.kronecker_le_kronecker (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.zero)
        (Matrix.nonneg_iff_posSemidef.mpr hF)
        (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.zero)
        (Matrix.nonneg_iff_posSemidef.mpr hF)
  let vecLin : Theta N n →ₗ[ℝ] ((Fin N × Fin n) × (Fin N × Fin n) → ℝ) :=
    { toFun := fun θ ↦ (thetaM θ).vec, map_add' := fun _ _ ↦ by simp [Matrix.vec_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.vec_smul] }
  have hM : ConvexOn ℝ Set.univ
      (fun θ : Theta N n ↦ α * (F * thetaM θ * F * (thetaM θ)ᵀ).trace) := by
    simpa only [Function.comp_def, Set.preimage_univ, Pi.smul_apply, smul_eq_mul, vecLin,
      LinearMap.coe_mk, AddHom.coe_mk,
      ← Matrix.trace_mul_kronecker_vec (Matrix.isHermitian_iff_isSymm.mp hF.isHermitian)] using
      ((convexOn_quadratic_of_posSemidef hFF_psd).comp_linearMap vecLin).smul hα
  have hC : ConvexOn ℝ Set.univ (fun θ : Theta N n ↦ β * (thetaC θ ⬝ᵥ (H *ᵥ thetaC θ))) := by
    simpa only [Function.comp_def, Set.preimage_univ, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_coe, thetaC_clm_apply] using
      ((convexOn_quadratic_of_posSemidef hH).comp_linearMap (thetaC_clm N n).toLinearMap).smul hβ
  have hV : ConvexOn ℝ Set.univ (fun θ : Theta N n ↦ γ * (thetaV θ ⬝ᵥ (G *ᵥ thetaV θ))) := by
    simpa only [Function.comp_def, Set.preimage_univ, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_coe, thetaV_clm_apply] using
      ((convexOn_quadratic_of_posSemidef hG).comp_linearMap (thetaV_clm N n).toLinearMap).smul hγ
  rw [show objF α β γ F H G = fun θ ↦ thetaP θ ⬝ᵥ thetaP θ +
      α * (F * thetaM θ * F * (thetaM θ)ᵀ).trace + β * (thetaC θ ⬝ᵥ (H *ᵥ thetaC θ)) +
      γ * (thetaV θ ⬝ᵥ (G *ᵥ thetaV θ)) from funext fun θ ↦ objF_def α β γ F H G θ]
  exact ((hp.add hM).add hC).add hV
private lemma lambdaMin_smul_one_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) : lambdaMin A hA • (1 : Matrix κ κ ℝ) ≤ A := by
  let U : Matrix κ κ ℝ := hA.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  have h1 : lambdaMin A hA • (1 : Matrix κ κ ℝ) =
      U * Matrix.diagonal (fun _ : κ ↦ lambdaMin A hA) * Uᴴ := by
    rw [show Matrix.diagonal (fun _ : κ ↦ lambdaMin A hA) = lambdaMin A hA • (1 : Matrix κ κ ℝ) by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij],
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
  have hsub : A - lambdaMin A hA • 1 =
      U * Matrix.diagonal (fun k : κ ↦ hA.eigenvalues k - lambdaMin A hA) * Uᴴ := by
    rw [congrArg₂ (· - ·) hspec h1, ← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [Matrix.le_iff, hsub]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun k ↦
    sub_nonneg.mpr (lambdaMin_le_eigenvalue hA k)).mul_mul_conjTranspose_same U
/-- Rayleigh quotient lower bound `λ_min(A) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)`. -/
theorem lambdaMin_mul_dotProduct_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (v : κ → ℝ) :
    lambdaMin A hA * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] using
    (Matrix.le_iff.mp (lambdaMin_smul_one_le hA)).dotProduct_mulVec_nonneg v
/-- Coercive quadratic lower bound `ρ_f * ‖θ‖² ≤ objF θ` when `F, H, G` are positive definite. -/
theorem rhoF_mul_norm_sq_le_objF [NeZero N] [NeZero n] {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hF : F.PosDef)
    (hH : H.PosDef) (hG : G.PosDef) (θ : Theta N n) :
    rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian * ‖θ‖ ^ 2 ≤
      objF α β γ F H G θ := by
  have hρeq := rhoF_def α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian
  set ρ := rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian
  have hF_tr := Matrix.smul_sq_trace_mul_le_trace_mul_kronecker (lambdaMin_pos_of_posDef hF).le
    (lambdaMin_smul_one_le hF.isHermitian) (thetaM θ)
  have hM_nn : 0 ≤ ((thetaM θ)ᵀ * thetaM θ).trace := by
    rw [← Matrix.vec_dotProduct_vec]; exact dotProduct_self_nonneg _
  rw [norm_sq_theta, objF_def]
  nlinarith [mul_le_mul_of_nonneg_right (show ρ ≤ 1 by rw [hρeq]; exact min_le_left _ _)
      (dotProduct_self_nonneg (thetaP θ)),
    mul_le_mul_of_nonneg_right (show ρ ≤ α * lambdaMin F hF.isHermitian ^ 2 by
      rw [hρeq]; exact le_trans (min_le_right _ _) (min_le_left _ _)) hM_nn,
    mul_le_mul_of_nonneg_left hF_tr hα.le,
    mul_le_mul_of_nonneg_right (show ρ ≤ β * lambdaMin H hH.isHermitian by
      rw [hρeq]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      (dotProduct_self_nonneg (thetaC θ)),
    mul_le_mul_of_nonneg_left (lambdaMin_mul_dotProduct_le hH.isHermitian (thetaC θ)) hβ.le,
    mul_le_mul_of_nonneg_right (show ρ ≤ γ * lambdaMin G hG.isHermitian by
      rw [hρeq]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      (dotProduct_self_nonneg (thetaV θ)),
    mul_le_mul_of_nonneg_left (lambdaMin_mul_dotProduct_le hG.isHermitian (thetaV θ)) hγ.le]
/-- Explicit `rhoF`-strong convexity inequality for convex combinations of `objF`. -/
theorem objF_le_convex_combo_sub_rhoF [NeZero N] [NeZero n] {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hF : F.PosDef)
    (hH : H.PosDef) (hG : G.PosDef) (θ₁ θ₂ : Theta N n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    objF α β γ F H G (a • θ₁ + b • θ₂) ≤ a * objF α β γ F H G θ₁ + b * objF α β γ F H G θ₂ -
      (1 / 2 : ℝ) * rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian *
        a * b * ‖θ₁ - θ₂‖ ^ 2 := by
  have hFs : F.IsSymm := Matrix.isHermitian_iff_isSymm.mp hF.isHermitian
  have hp := quad_combo_sub_eq Matrix.isSymm_one (thetaP θ₁) (thetaP θ₂) hab
  simp only [Matrix.one_mulVec] at hp
  have hM := quad_combo_sub_eq
    (show (F ⊗ₖ F).IsSymm by rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, hFs.eq])
    (thetaM θ₁).vec (thetaM θ₂).vec hab
  have hC := quad_combo_sub_eq (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian)
    (thetaC θ₁) (thetaC θ₂) hab
  have hV := quad_combo_sub_eq (Matrix.isHermitian_iff_isSymm.mp hG.isHermitian)
    (thetaV θ₁) (thetaV θ₂) hab
  have hident : a * objF α β γ F H G θ₁ + b * objF α β γ F H G θ₂ -
      objF α β γ F H G (a • θ₁ + b • θ₂) = a * b * objF α β γ F H G (θ₁ - θ₂) := by
    simp only [objF_def, thetaP_add, thetaP_smul, thetaP_sub, thetaM_add, thetaM_smul, thetaM_sub,
      thetaC_add, thetaC_smul, thetaC_sub, thetaV_add, thetaV_smul, thetaV_sub,
      Matrix.trace_mul_kronecker_vec hFs, Matrix.vec_add, Matrix.vec_smul, Matrix.vec_sub]
    linear_combination hp + α * hM + β * hC + γ * hV
  have hlb := rhoF_mul_norm_sq_le_objF hα hβ hγ hF hH hG (θ₁ - θ₂)
  have hρpos := rhoF_pos hα hβ hγ hF hH hG
  have hhalf : (1 / 2 : ℝ) * rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian *
      ‖θ₁ - θ₂‖ ^ 2 ≤ objF α β γ F H G (θ₁ - θ₂) := by nlinarith [sq_nonneg ‖θ₁ - θ₂‖]
  have hmul := mul_le_mul_of_nonneg_left hhalf (mul_nonneg ha hb); linarith
/-- Strong convexity of `objF` with modulus `rhoF`: `θ ↦ objF θ - (ρ_f / 2) ‖θ‖²` is convex. -/
theorem strongConvexOn_objF [NeZero N] [NeZero n] {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hF : F.PosDef)
    (hH : H.PosDef) (hG : G.PosDef) :
    ConvexOn ℝ Set.univ (fun θ : Theta N n ↦ objF α β γ F H G θ -
      (1 / 2 : ℝ) * rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian * ‖θ‖ ^ 2) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have h1 := objF_le_convex_combo_sub_rhoF hα hβ hγ hF hH hG θ₁ θ₂ ha hb hab
  have hnorm : a * ‖θ₁‖ ^ 2 + b * ‖θ₂‖ ^ 2 - ‖a • θ₁ + b • θ₂‖ ^ 2 = a * b * ‖θ₁ - θ₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, norm_sub_sq_real θ₁ θ₂,
      show b = 1 - a by linarith]; simp only [conj_trivial]; ring
  set ρ := rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian
  simp only [smul_eq_mul]
  have hmul : (1 / 2 : ℝ) * ρ * (a * ‖θ₁‖ ^ 2 + b * ‖θ₂‖ ^ 2 - ‖a • θ₁ + b • θ₂‖ ^ 2) =
      (1 / 2 : ℝ) * ρ * a * b * ‖θ₁ - θ₂‖ ^ 2 := by rw [hnorm]; ring
  linarith
/-- Explicit Fréchet derivative of `objF` at `θ` as a continuous linear functional. -/
def objF_fderiv (α β γ : ℝ) (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (θ : Theta N n) :
    StrongDual ℝ (Theta N n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ 2 * (thetaP θ ⬝ᵥ thetaP d) +
        α * ((F * thetaM d * F * (thetaM θ)ᵀ).trace + (F * thetaM θ * F * (thetaM d)ᵀ).trace) +
        β * (thetaC d ⬝ᵥ (H *ᵥ thetaC θ) + thetaC θ ⬝ᵥ (H *ᵥ thetaC d)) +
        γ * (thetaV d ⬝ᵥ (G *ᵥ thetaV θ) + thetaV θ ⬝ᵥ (G *ᵥ thetaV d))
      map_add' := fun _ _ ↦ by
        simp only [thetaP_add, thetaM_add, thetaC_add, thetaV_add, dotProduct_add, add_dotProduct,
          Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, Matrix.trace_add,
          Matrix.mulVec_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [thetaP_smul, thetaM_smul, thetaC_smul, thetaV_smul, dotProduct_smul,
          smul_dotProduct, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul,
          Matrix.trace_smul, Matrix.mulVec_smul, smul_eq_mul, RingHom.id_apply]; ring }
/-- Evaluation formula for `objF_fderiv`. -/
theorem objF_fderiv_apply (α β γ : ℝ) (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (θ d : Theta N n) :
    objF_fderiv α β γ F H G θ d = 2 * (thetaP θ ⬝ᵥ thetaP d) +
      α * ((F * thetaM d * F * (thetaM θ)ᵀ).trace + (F * thetaM θ * F * (thetaM d)ᵀ).trace) +
      β * (thetaC d ⬝ᵥ (H *ᵥ thetaC θ) + thetaC θ ⬝ᵥ (H *ᵥ thetaC d)) +
      γ * (thetaV d ⬝ᵥ (G *ᵥ thetaV θ) + thetaV θ ⬝ᵥ (G *ᵥ thetaV d)) := by rfl
/-- Simplified evaluation formula for `objF_fderiv` when `F, H, G` are symmetric. -/
theorem objF_fderiv_apply_of_isSymm (α β γ : ℝ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hF : F.IsSymm) (hH : H.IsSymm)
    (hG : G.IsSymm) (θ d : Theta N n) :
    objF_fderiv α β γ F H G θ d = 2 * (thetaP θ ⬝ᵥ thetaP d) +
      2 * α * (F * thetaM θ * F * (thetaM d)ᵀ).trace +
      2 * β * (thetaC θ ⬝ᵥ (H *ᵥ thetaC d)) + 2 * γ * (thetaV θ ⬝ᵥ (G *ᵥ thetaV d)) := by
  have htr : (F * thetaM d * F * (thetaM θ)ᵀ).trace = (F * thetaM θ * F * (thetaM d)ᵀ).trace := calc
    (F * thetaM d * F * (thetaM θ)ᵀ).trace
        = ((F * thetaM d * F * (thetaM θ)ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (thetaM θ * Fᵀ * (thetaM d)ᵀ * Fᵀ).trace := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (F * thetaM θ * F * (thetaM d)ᵀ).trace := by
      rw [hF]; simpa only [Matrix.mul_assoc] using
        Matrix.trace_mul_cycle (thetaM θ) (F * (thetaM d)ᵀ) F
  rw [objF_fderiv_apply, htr, dotProduct_mulVec_symm hH (thetaC d) (thetaC θ),
    dotProduct_mulVec_symm hG (thetaV d) (thetaV θ)]; ring
/-- Explicit Fréchet derivative of `objF` at any point `θ`. -/
theorem hasFDerivAt_objF (α β γ : ℝ) (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (θ : Theta N n) : HasFDerivAt (objF α β γ F H G) (objF_fderiv α β γ F H G θ) θ := by
  let L : Theta N n →L[ℝ] StrongDual ℝ (Theta N n) := LinearMap.toContinuousLinearMap
    { toFun := objF_fderiv α β γ F H G
      map_add' := fun _ _ ↦ by
        ext d; simp only [add_apply, objF_fderiv_apply, thetaP_add, thetaM_add, thetaC_add,
          thetaV_add, dotProduct_add, add_dotProduct, Matrix.mul_add, Matrix.add_mul,
          Matrix.transpose_add, Matrix.trace_add, Matrix.mulVec_add]; ring
      map_smul' := fun _ _ ↦ by
        ext d; simp only [smul_apply, objF_fderiv_apply, thetaP_smul, thetaM_smul, thetaC_smul,
          thetaV_smul, dotProduct_smul, smul_dotProduct, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.transpose_smul, Matrix.trace_smul, Matrix.mulVec_smul, smul_eq_mul,
          RingHom.id_apply]; ring }
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [show (fun h ↦ objF α β γ F H G (θ + h) - objF α β γ F H G θ -
      objF_fderiv α β γ F H G θ h) = fun h ↦ objF α β γ F H G h from funext fun h ↦ by
    simp only [objF_def, objF_fderiv_apply, thetaP_add, thetaM_add, thetaC_add, thetaV_add,
      dotProduct_add, add_dotProduct, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add,
      Matrix.trace_add, Matrix.mulVec_add, dotProduct_comm (thetaP h) (thetaP θ)]; ring,
    Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨c / (‖L‖ + 1), div_pos hc (by positivity), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have h1 : ‖objF α β γ F H G h‖ ≤ ‖L‖ * ‖h‖ * ‖h‖ := by
    rw [show objF α β γ F H G h = (1 / 2 : ℝ) * (L h h) by
      change objF α β γ F H G h = (1 / 2 : ℝ) * objF_fderiv α β γ F H G h h
      simp only [objF_def, objF_fderiv_apply]; ring,
      norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hL := le_trans ((L h).le_opNorm h)
      (mul_le_mul_of_nonneg_right (L.le_opNorm h) (norm_nonneg h))
    nlinarith [norm_nonneg (L h h)]
  have h2 : ‖L‖ * ‖h‖ ≤ c := by
    nlinarith [norm_nonneg h, (le_div_iff₀ (by positivity : (0 : ℝ) < ‖L‖ + 1)).mp hh.le]
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))
/-- Continuity of `objF`. -/
theorem continuous_objF (α β γ : ℝ) (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    Continuous (objF α β γ F H G) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_objF α β γ F H G θ).continuousAt

end ConvexityAndDerivatives

/-! ### 3. Strict Feasibility, Subproblem Minimizers, Initial Point, and Output Data -/

section SubproblemAndOutput
variable {N n : ℕ}
/-- Strict feasibility of the convexified subproblem for every iterate `θ`: there exists `ϑ`
such that `-(blockD ϑ θ)` is positive definite. -/
theorem exists_strictly_feasible_subproblemSet (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    ∃ ϑ : Theta N n, (-(blockD F H G xDot u ϑ θ)).PosDef ∧ ϑ ∈ subproblemSet F H G xDot u θ := by
  let S : Fin N → Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := fun i ↦
    lmiAk F H i (thetaM θ) (thetaC θ) 1 0 + lmiZ G xDot u i 0 - lmiB F H i 1 0
  choose p hp using fun i : Fin N ↦ exists_posDef_add_smul_one
    (((isSymm_lmiAk F H i (thetaM θ) 1 (thetaC θ) 0).add (isSymm_lmiZ G xDot u i 0)).sub
      (isSymm_lmiB F H i 1 0))
  let ϑ : Theta N n := mkTheta p 1 0 0
  have hpd : (-(blockD F H G xDot u ϑ θ)).PosDef := by
    rw [lmiAk_eq_subproblem_block, Matrix.fromBlocks_neg, ← Matrix.blockDiagonal_neg]
    simp only [neg_zero, neg_neg]; rw [posDef_fromBlocks_diag_iff, posDef_blockDiagonal_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [Pi.neg_apply]
      rw [show -(lmiB F H i (thetaM ϑ) (thetaC ϑ) -
          lmiAk F H i (thetaM θ) (thetaC θ) (thetaM ϑ) (thetaC ϑ) -
          lmiZ G xDot u i (thetaV ϑ) - thetaP ϑ i • 1) = S i + p i • 1 by
        simp only [ϑ, thetaM_mkTheta, thetaC_mkTheta, thetaV_mkTheta, thetaP_mkTheta, S]; abel]
      exact hp i
    · rw [show thetaM ϑ + (thetaM ϑ)ᵀ = (2 : ℝ) • 1 by
        simp only [ϑ, thetaM_mkTheta, Matrix.transpose_one, two_smul]]
      exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  exact ⟨ϑ, hpd, by rw [mem_subproblemSet_iff, Matrix.le_iff, zero_sub]; exact hpd.posSemidef⟩
private lemma exists_psd_range_proj {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ}
    (hA : A.PosSemidef) :
    ∃ (P : Matrix κ κ ℝ) (μ : ℝ),
      0 < μ ∧ P.IsSymm ∧ P * P = P ∧ A * P = A ∧ P * A = A ∧ μ • P ≤ A := by
  classical
  let hH := hA.isHermitian; let U : Matrix κ κ ℝ := hH.eigenvectorUnitary
  let ev : κ → ℝ := hH.eigenvalues; let ind : κ → ℝ := fun k ↦ if ev k = 0 then 0 else 1
  let P : Matrix κ κ ℝ := U * Matrix.diagonal ind * Uᴴ
  have hUt_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal ev * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  let posSet : Finset κ := Finset.univ.filter fun k ↦ 0 < ev k
  let μ : ℝ := if hne : posSet.Nonempty then posSet.inf' hne ev else 1
  have hμ_pos : 0 < μ := by
    dsimp only [μ]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; exact fun k hk ↦ (Finset.mem_filter.mp hk).2
    · exact zero_lt_one
  have hμ_le : ∀ k : κ, μ * ind k ≤ ev k := fun k ↦ by
    by_cases hk : ev k = 0
    · simp [ind, hk]
    · have hmem : k ∈ posSet := Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, lt_of_le_of_ne (hA.eigenvalues_nonneg k) (Ne.symm hk)⟩
      dsimp only [ind, μ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_one]
      split_ifs with hne
      · exact Finset.inf'_le ev hmem
      · exact absurd ⟨k, hmem⟩ hne
  have hPsym : P.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, star_trivial, Matrix.mul_assoc]
  have hmul_ind : ∀ f : κ → ℝ, (∀ k, f k * ind k = f k) →
      (U * Matrix.diagonal f * Uᴴ) * P = U * Matrix.diagonal f * Uᴴ := fun f hf ↦ by
    calc (U * Matrix.diagonal f * Uᴴ) * P = U * (Matrix.diagonal f * Matrix.diagonal ind) * Uᴴ := by
          simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUt_mul, Matrix.one_mul]
      _ = U * Matrix.diagonal f * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i j
          by_cases h : i = j <;> simp [Matrix.diagonal, h, hf]
  have hPsq : P * P = P := hmul_ind ind fun k ↦ by by_cases h : ev k = 0 <;> simp [ind, h]
  have hAP : A * P = A := by
    rw [hspec]; exact hmul_ind ev fun k ↦ by by_cases h : ev k = 0 <;> simp [ind, h]
  have hPA : P * A = A := by
    have hAs : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    rw [show P * A = (Aᵀ * Pᵀ)ᵀ by simp [Matrix.transpose_mul], hAs, hPsym, hAP, hAs]
  have hle : μ • P ≤ A := by
    have hμP : μ • P = U * Matrix.diagonal (fun k : κ ↦ μ * ind k) * Uᴴ := by
      have hd : μ • Matrix.diagonal ind = Matrix.diagonal (fun k : κ ↦ μ * ind k) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      simp only [P, Matrix.smul_mul, Matrix.mul_smul, ← hd]
    rw [Matrix.le_iff, congrArg₂ (· - ·) hspec hμP, ← Matrix.sub_mul, ← Matrix.mul_sub,
      show Matrix.diagonal ev - Matrix.diagonal (fun k ↦ μ * ind k) =
          Matrix.diagonal (fun k : κ ↦ ev k - μ * ind k) by
        ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun k ↦
      sub_nonneg.mpr (hμ_le k)).mul_mul_conjTranspose_same U
  exact ⟨P, μ, hμ_pos, hPsym, hPsq, hAP, hPA, hle⟩
private lemma blockRow_mul_eq_self {A P : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hAP : A * P = A) (i : Fin N) : blockRow A i * P = blockRow A i := by
  ext a jb; simpa [Matrix.mul_apply, blockRow_apply] using congr_fun (congr_fun hAP (i, a)) jb
private lemma isClosed_mulVec_fixed (P : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Theta N n →L[ℝ] (Fin N × Fin n → ℝ)) : IsClosed {ϑ : Theta N n | P *ᵥ L ϑ = L ϑ} := by
  have hc : Continuous (fun ϑ : Theta N n ↦ P *ᵥ L ϑ - L ϑ) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      ({ toFun := fun ϑ ↦ P *ᵥ L ϑ - L ϑ
         map_add' := fun _ _ ↦ by simp only [map_add, Matrix.mulVec_add]; abel
         map_smul' := fun _ _ ↦ by simp [map_smul, Matrix.mulVec_smul, smul_sub] } :
        Theta N n →ₗ[ℝ] (Fin N × Fin n → ℝ))).continuous
  simpa [Set.preimage, sub_eq_zero] using (isClosed_singleton (x := 0)).preimage hc
/-- Existence of a global minimizer on `subproblemSet` for general positive semidefinite Gram
matrices `F, H, G` and positive regularization weights `α, β, γ > 0`. -/
theorem exists_isMinOn_subproblemSet_of_posSemidef {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hF : F.PosSemidef)
    (hH : H.PosSemidef) (hG : G.PosSemidef) (xDot : Fin N → EuclideanSpace ℝ (Fin n))
    (u : Fin N → ℝ) (θ : Theta N n) :
    ∃ ϑStar ∈ subproblemSet F H G xDot u θ,
      IsMinOn (objF α β γ F H G) (subproblemSet F H G xDot u θ) ϑStar := by
  obtain ⟨PF, μF, hμF, hPFsym, hPFsq, hFPF, hPFF, hPFle⟩ := exists_psd_range_proj hF
  obtain ⟨PH, μH, hμH, hPHsym, hPHsq, hHPH, hPHH, hPHle⟩ := exists_psd_range_proj hH
  obtain ⟨PG, μG, hμG, hPGsym, hPGsq, hGPG, hPGG, hPGle⟩ := exists_psd_range_proj hG
  let proj : Theta N n → Theta N n := fun ϑ ↦
    mkTheta (thetaP ϑ) (PF * thetaM ϑ * PF) (PH *ᵥ thetaC ϑ) (PG *ᵥ thetaV ϑ)
  let V : Set (Theta N n) := {ϑ |
    PF * thetaM ϑ * PF = thetaM ϑ ∧ PH *ᵥ thetaC ϑ = thetaC ϑ ∧ PG *ᵥ thetaV ϑ = thetaV ϑ}
  have hproj_V : ∀ ϑ, proj ϑ ∈ V := fun ϑ ↦ ⟨by
      simp only [proj, thetaM_mkTheta, Matrix.mul_assoc, hPFsq]
      rw [← Matrix.mul_assoc PF PF, hPFsq],
    by simp only [proj, thetaC_mkTheta, Matrix.mulVec_mulVec, hPHsq],
    by simp only [proj, thetaV_mkTheta, Matrix.mulVec_mulVec, hPGsq]⟩
  have hproj_X : ∀ i M, lmiX F i (PF * M * PF) = lmiX F i M := fun i M ↦ by
    rw [lmiX_def, lmiX_def]; congr 1
    have hFPi := blockRow_mul_eq_self hFPF i
    have hPFi : PF * (blockRow F i)ᵀ = (blockRow F i)ᵀ := by
      rw [show PF * (blockRow F i)ᵀ = (blockRow F i * PFᵀ)ᵀ by simp [Matrix.transpose_mul],
        hPFsym.eq, hFPi]
    simp only [Matrix.transpose_mul, hPFsym.eq, Matrix.mul_assoc, hPFi]
    rw [← Matrix.mul_assoc (blockRow F i) PF, hFPi]
  have hproj_Y : ∀ i c, lmiY H i (PH *ᵥ c) = lmiY H i c := fun i c ↦ by
    rw [lmiY_def, lmiY_def, Matrix.mulVec_mulVec, blockRow_mul_eq_self hHPH i]
  have hproj_Z : ∀ i v, lmiZ G xDot u i (PG *ᵥ v) = lmiZ G xDot u i v := fun i v ↦ by
    rw [lmiZ_def, lmiZ_def, Matrix.mulVec_mulVec, blockRow_mul_eq_self hGPG i]
  have hproj_mem : ∀ ϑ ∈ subproblemSet F H G xDot u θ, proj ϑ ∈ subproblemSet F H G xDot u θ := by
    intro ϑ hϑ; rw [mem_subproblemSet_iff_lmi] at hϑ ⊢
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [isNonnegMat_iff_add_transpose_posSemidef] at hϑ ⊢; simp only [proj, thetaM_mkTheta]
      rw [show PF * thetaM ϑ * PF + (PF * thetaM ϑ * PF)ᵀ =
          PF * (thetaM ϑ + (thetaM ϑ)ᵀ) * PFᴴ by
        simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hPFsym.eq,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
      exact hϑ.1.mul_mul_conjTranspose_same PF
    · simp only [proj, thetaP_mkTheta, thetaM_mkTheta, thetaC_mkTheta, thetaV_mkTheta]
      rw [show lmiB F H i (PF * thetaM ϑ * PF) (PH *ᵥ thetaC ϑ) = lmiB F H i (thetaM ϑ) (thetaC ϑ)
            by rw [lmiB_def, lmiB_def, hproj_X, hproj_Y],
        show lmiAk F H i (thetaM θ) (thetaC θ) (PF * thetaM ϑ * PF) (PH *ᵥ thetaC ϑ) =
          lmiAk F H i (thetaM θ) (thetaC θ) (thetaM ϑ) (thetaC ϑ) by
            rw [lmiAk_def, lmiAk_def, lmiA_fderiv_def, lmiA_fderiv_def, hproj_X, hproj_Y], hproj_Z]
      exact hϑ.2 i
  have hproj_objF : ∀ ϑ, objF α β γ F H G (proj ϑ) = objF α β γ F H G ϑ := fun ϑ ↦ by
    simp only [objF_def, proj, thetaP_mkTheta, thetaM_mkTheta, thetaC_mkTheta, thetaV_mkTheta]
    have htr : (F * (PF * thetaM ϑ * PF) * F * (PF * thetaM ϑ * PF)ᵀ).trace =
        (F * thetaM ϑ * F * (thetaM ϑ)ᵀ).trace := by
      have h1 : F * (PF * thetaM ϑ * PF) * F * (PF * thetaM ϑ * PF)ᵀ =
          (F * thetaM ϑ * F * (thetaM ϑ)ᵀ) * PF := calc
        F * (PF * thetaM ϑ * PF) * F * (PF * thetaM ϑ * PF)ᵀ
            = (F * PF) * thetaM ϑ * (PF * F) * PF * (thetaM ϑ)ᵀ * PF := by
              simp only [Matrix.transpose_mul, hPFsym.eq, Matrix.mul_assoc]
        _ = (F * thetaM ϑ * F * (thetaM ϑ)ᵀ) * PF := by
              rw [hFPF, hPFF, Matrix.mul_assoc (F * thetaM ϑ) F PF, hFPF]
      rw [h1, Matrix.trace_mul_comm]; simp only [← Matrix.mul_assoc, hPFF]
    rw [htr, quad_proj_eq hPHsym hHPH hPHH (thetaC ϑ), quad_proj_eq hPGsym hGPG hPGG (thetaV ϑ)]
  set μ : ℝ := min 1 (min (α * μF ^ 2) (min (β * μH) (γ * μG)))
  have hμ_pos : 0 < μ := by positivity
  have hPF_psd : PF.PosSemidef := by
    rw [show PF = PF * 1 * PFᴴ by
      rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hPFsym.eq, hPFsq]]
    exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same PF
  have hcoerc : ∀ ϑ ∈ V, μ * ‖ϑ‖ ^ 2 ≤ objF α β γ F H G ϑ := by
    intro ϑ ⟨hMV, hCV, hVV⟩
    have hμPF_nn : 0 ≤ μF • PF := Matrix.nonneg_iff_posSemidef.mpr (hPF_psd.smul hμF.le)
    have hkron := Matrix.kronecker_le_kronecker hμPF_nn hPFle hμPF_nn hPFle
    rw [show (μF • PF) ⊗ₖ (μF • PF) = μF ^ 2 • (PF ⊗ₖ PF) by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]; ring] at hkron
    have hF_tr : μF ^ 2 * ((thetaM ϑ)ᵀ * thetaM ϑ).trace ≤
        (F * thetaM ϑ * F * (thetaM ϑ)ᵀ).trace := by
      have hq := (Matrix.le_iff.mp hkron).dotProduct_mulVec_nonneg (thetaM ϑ).vec
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, sub_nonneg,
        ← Matrix.trace_mul_kronecker_vec (Matrix.isHermitian_iff_isSymm.mp hF.isHermitian),
        ← Matrix.trace_mul_kronecker_vec hPFsym] at hq
      rwa [hMV, Matrix.trace_mul_comm] at hq
    have hH_q : μH * (thetaC ϑ ⬝ᵥ thetaC ϑ) ≤ thetaC ϑ ⬝ᵥ (H *ᵥ thetaC ϑ) := by
      simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, sub_nonneg, hCV] using
        (Matrix.le_iff.mp hPHle).dotProduct_mulVec_nonneg (thetaC ϑ)
    have hG_q : μG * (thetaV ϑ ⬝ᵥ thetaV ϑ) ≤ thetaV ϑ ⬝ᵥ (G *ᵥ thetaV ϑ) := by
      simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, sub_nonneg, hVV] using
        (Matrix.le_iff.mp hPGle).dotProduct_mulVec_nonneg (thetaV ϑ)
    have hM_nn : 0 ≤ ((thetaM ϑ)ᵀ * thetaM ϑ).trace := by
      rw [← Matrix.vec_dotProduct_vec]; exact dotProduct_self_nonneg _
    rw [norm_sq_theta, objF_def]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left _ _ : μ ≤ 1)
        (dotProduct_self_nonneg (thetaP ϑ)),
      mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _) : μ ≤ α * μF ^ 2)
        hM_nn, mul_le_mul_of_nonneg_left hF_tr hα.le,
      mul_le_mul_of_nonneg_right
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)) : μ ≤ β * μH)
        (dotProduct_self_nonneg (thetaC ϑ)), mul_le_mul_of_nonneg_left hH_q hβ.le,
      mul_le_mul_of_nonneg_right
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)) : μ ≤ γ * μG)
        (dotProduct_self_nonneg (thetaV ϑ)), mul_le_mul_of_nonneg_left hG_q hγ.le]
  obtain ⟨ϑ₀, _, hϑ₀_mem⟩ := exists_strictly_feasible_subproblemSet F H G xDot u θ
  let K : Set (Theta N n) :=
    subproblemSet F H G xDot u θ ∩ V ∩ {ϑ | objF α β γ F H G ϑ ≤ objF α β γ F H G ϑ₀}
  have hK_ne : K.Nonempty := ⟨proj ϑ₀, ⟨hproj_mem ϑ₀ hϑ₀_mem, hproj_V ϑ₀⟩, by simp [hproj_objF]⟩
  have hV_closed : IsClosed V := by
    have hM_c : IsClosed {ϑ : Theta N n | PF * thetaM ϑ * PF = thetaM ϑ} := by
      simpa [Set.preimage, sub_eq_zero] using (isClosed_singleton (x := 0)).preimage
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
          ({ toFun := fun ϑ : Theta N n ↦ PF * thetaM ϑ * PF - thetaM ϑ
             map_add' := fun _ _ ↦ by simp only [thetaM_add, Matrix.mul_add, Matrix.add_mul]; abel
             map_smul' := fun _ _ ↦ by simp [smul_sub] } :
            Theta N n →ₗ[ℝ] Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)).continuous
    rw [show V = {ϑ | PF * thetaM ϑ * PF = thetaM ϑ} ∩
        ({ϑ | PH *ᵥ thetaC_clm N n ϑ = thetaC_clm N n ϑ} ∩
          {ϑ | PG *ᵥ thetaV_clm N n ϑ = thetaV_clm N n ϑ}) by
      ext ϑ; simp [V, thetaC_clm_apply, thetaV_clm_apply]]
    exact hM_c.inter ((isClosed_mulVec_fixed PH (thetaC_clm N n)).inter
      (isClosed_mulVec_fixed PG (thetaV_clm N n)))
  have hK_closed : IsClosed K := ((isClosed_subproblemSet F H G xDot u θ).inter hV_closed).inter
    (isClosed_le (continuous_objF α β γ F H G) continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Theta N n)]
    refine ⟨√(max 0 (objF α β γ F H G ϑ₀) / μ), fun ϑ hϑ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := le_trans (hcoerc ϑ hϑ.1.2) (le_trans hϑ.2 (le_max_right 0 _))
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hμ_pos).mpr (by linarith))
  obtain ⟨ϑStar, hϑStar_K, hϑStar_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).exists_isMinOn
      hK_ne (continuous_objF α β γ F H G).continuousOn
  refine ⟨ϑStar, hϑStar_K.1.1, fun ϑ hϑ ↦ ?_⟩
  change objF α β γ F H G ϑStar ≤ objF α β γ F H G ϑ
  by_cases hle : objF α β γ F H G ϑ ≤ objF α β γ F H G ϑ₀
  · simpa [hproj_objF] using
      hϑStar_min ⟨⟨hproj_mem ϑ hϑ, hproj_V ϑ⟩, by simpa [hproj_objF] using hle⟩
  · have h0 := hϑStar_min ⟨⟨hproj_mem ϑ₀ hϑ₀_mem, hproj_V ϑ₀⟩, by simp [hproj_objF]⟩
    change objF α β γ F H G ϑStar ≤ objF α β γ F H G (proj ϑ₀) at h0
    rw [hproj_objF] at h0; linarith
/-- Uniqueness of the global minimizer on `subproblemSet` when `F, H, G` are positive definite
and `α, β, γ > 0`. -/
theorem existsUnique_isMinOn_subproblemSet_of_posDef [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef) (xDot : Fin N → EuclideanSpace ℝ (Fin n))
    (u : Fin N → ℝ) (θ : Theta N n) :
    ∃! ϑStar : Theta N n, ϑStar ∈ subproblemSet F H G xDot u θ ∧
      IsMinOn (objF α β γ F H G) (subproblemSet F H G xDot u θ) ϑStar := by
  obtain ⟨ϑStar, hmem, hmin⟩ := exists_isMinOn_subproblemSet_of_posSemidef
    hα hβ hγ hF.posSemidef hH.posSemidef hG.posSemidef xDot u θ
  refine ⟨ϑStar, ⟨hmem, hmin⟩, fun ϑ ⟨hϑ_mem, hϑ_min⟩ ↦ ?_⟩
  have hle_mid :
      objF α β γ F H G ϑStar ≤ objF α β γ F H G ((1 / 2 : ℝ) • ϑ + (1 / 2 : ℝ) • ϑStar) :=
    hmin (convex_subproblemSet F H G xDot u θ hϑ_mem hmem (by norm_num) (by norm_num) (by norm_num))
  have hsc := objF_le_convex_combo_sub_rhoF hα hβ hγ hF hH hG ϑ ϑStar
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : objF α β γ F H G ϑ = objF α β γ F H G ϑStar := le_antisymm (hϑ_min hmem) (hmin hϑ_mem)
  have hρpos := rhoF_pos hα hβ hγ hF hH hG
  have hnorm0 : ‖ϑ - ϑStar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ϑ - ϑStar)]))
/-- Disproof of the strict Schur-complement equivalence without squaring the slack `p`
(counterexample `n = 1`, `p = 3/8`, `r = 1/2`). -/
theorem disproof_strict_feasibility_without_sq :
    ¬ (∀ (n : ℕ) [NeZero n] (p : ℝ) (r : Fin n → ℝ), r ⬝ᵥ r < p ↔
      (Matrix.fromBlocks (p • 1) (Matrix.replicateCol (Fin 1) r)
        (Matrix.replicateRow (Fin 1) r) (Matrix.of fun _ _ : Fin 1 ↦ p)).PosDef) := by
  intro h; have h1 := (h 1 (3 / 8 : ℝ) (fun _ : Fin 1 ↦ (1 / 2 : ℝ))).mp (by norm_num [dotProduct])
  rw [Matrix.posDef_fromBlocks_scalar_one_iff] at h1; norm_num [dotProduct] at h1
/-- Repaired strict feasibility characterization for the original problem: `-(B(θ) - A(θ))` is
positive definite iff `M + Mᵀ > 0` and `0 < p_i`, `‖r_i‖² < p_i²` for all `i`. -/
theorem strict_feasible_iff_posDef {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ : Theta N n} :
    (-(blockB F H θ - blockA F H G xDot u θ)).PosDef ↔
      (thetaM θ + (thetaM θ)ᵀ).PosDef ∧ ∀ i : Fin N, 0 < thetaP θ i ∧
        lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ) ⬝ᵥ
          lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ) < (thetaP θ i) ^ 2 := by
  rw [blockB_def, blockA_def, fromBlocks_sub, Matrix.fromBlocks_neg, ← Matrix.blockDiagonal_sub,
    ← Matrix.blockDiagonal_neg]; simp only [sub_zero, zero_sub, neg_zero, neg_neg]
  rw [posDef_fromBlocks_diag_iff, posDef_blockDiagonal_iff, and_comm]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_; simp only [Pi.neg_apply, Pi.sub_apply]
  rw [show -(lmiB F H i (thetaM θ) (thetaC θ) -
      (lmiA F H i (thetaM θ) (thetaC θ) + lmiZ G xDot u i (thetaV θ) + thetaP θ i • 1)) =
      Matrix.fromBlocks (thetaP θ i • 1)
        (Matrix.replicateCol (Fin 1) (lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ)))
        (Matrix.replicateRow (Fin 1) (lmiResidual F H G xDot u i (thetaM θ) (thetaC θ) (thetaV θ)))
        (Matrix.of fun _ _ : Fin 1 ↦ thetaP θ i) by
      rw [← lmiX_transpose_mul_lmiY_add, ← lmiA_sub_lmiB]; abel]
  exact Matrix.posDef_fromBlocks_scalar_one_iff _ _
/-- Explicit strictly feasible initial iterate `θ⁰ = (‖ẋ_i‖² + 1, I, 0, 0)`. -/
def initTheta (xDot : Fin N → EuclideanSpace ℝ (Fin n)) : Theta N n :=
  mkTheta (fun i ↦ (xDot i).ofLp ⬝ᵥ (xDot i).ofLp + 1) 1 0 0
/-- Definitional unfolding of `initTheta`. -/
theorem initTheta_def (xDot : Fin N → EuclideanSpace ℝ (Fin n)) :
    initTheta xDot = mkTheta (fun i ↦ (xDot i).ofLp ⬝ᵥ (xDot i).ofLp + 1) 1 0 0 := by rfl
/-- The explicit initial point `initTheta xDot` is strictly feasible for the original problem. -/
theorem strictly_feasible_initTheta (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) :
    (-(blockB F H (initTheta xDot) - blockA F H G xDot u (initTheta xDot))).PosDef := by
  rw [strict_feasible_iff_posDef, initTheta_def]
  simp only [thetaM_mkTheta, thetaP_mkTheta, thetaC_mkTheta, thetaV_mkTheta]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Matrix.transpose_one, ← two_smul ℝ]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  · rw [show lmiResidual F H G xDot u i 1 0 0 = (xDot i).ofLp by simp [lmiResidual_def]]
    have ha : 0 ≤ (xDot i).ofLp ⬝ᵥ (xDot i).ofLp := dotProduct_self_nonneg _
    exact ⟨by linarith, by nlinarith⟩
/-- In particular, `initTheta xDot` belongs to `feasibleSet`. -/
theorem initTheta_mem_feasibleSet (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) :
    initTheta xDot ∈ feasibleSet F H G xDot u := by
  rw [mem_feasibleSet_iff, Matrix.le_iff, zero_sub]
  exact (strictly_feasible_initTheta F H G xDot u).posSemidef

/-! #### Output-Augmented Biaffine and Affine LMI Reformulations -/
/-- Output-data linear matrix map `X̂_i(v)` with first column `[G_i v; 0]`. -/
def outLmiX (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N) (v : Fin N × Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.replicateCol (Fin 1) (blockRow G i *ᵥ v)) 0 0 0
/-- Definitional unfolding of `outLmiX`. -/
theorem outLmiX_def (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (v : Fin N × Fin n → ℝ) : outLmiX G i v =
      Matrix.fromBlocks (Matrix.replicateCol (Fin 1) (blockRow G i *ᵥ v)) 0 0 0 := by rfl
/-- Output-data linear matrix map `Ŷ_i(c)` with second column `[H_i c; 0]` (using `H_i c`). -/
def outLmiY (H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N) (c : Fin N × Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) (blockRow H i *ᵥ c)) 0 0
/-- Definitional unfolding of `outLmiY`. -/
theorem outLmiY_def (H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (c : Fin N × Fin n → ℝ) : outLmiY H i c =
      Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) (blockRow H i *ᵥ c)) 0 0 := by rfl
/-- Constant symmetric output-data matrix `Ẑ_i = [[0, -y_i], [-y_i, 0]]`. -/
def outLmiZ (y : Fin N → ℝ) (i : Fin N) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ -y i) (Matrix.of fun _ _ ↦ -y i) 0
/-- Definitional unfolding of `outLmiZ`. -/
theorem outLmiZ_def (y : Fin N → ℝ) (i : Fin N) : outLmiZ y i =
    Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ -y i) (Matrix.of fun _ _ ↦ -y i) 0 := by rfl
/-- Output-data concave block `Â_i(v, c) = X̂_i(v)ᵀ X̂_i(v) + Ŷ_i(c)ᵀ Ŷ_i(c)`. -/
def outLmiA (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (v c : Fin N × Fin n → ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (outLmiX G i v)ᵀ * outLmiX G i v + (outLmiY H i c)ᵀ * outLmiY H i c
/-- Definitional unfolding of `outLmiA`. -/
theorem outLmiA_def (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (v c : Fin N × Fin n → ℝ) : outLmiA G H i v c =
      (outLmiX G i v)ᵀ * outLmiX G i v + (outLmiY H i c)ᵀ * outLmiY H i c := by rfl
/-- Output-data convex block `B̂_i(v, c) = (X̂_i(v) - Ŷ_i(c))ᵀ (X̂_i(v) - Ŷ_i(c))`. -/
def outLmiB (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (v c : Fin N × Fin n → ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (outLmiX G i v - outLmiY H i c)ᵀ * (outLmiX G i v - outLmiY H i c)
/-- Definitional unfolding of `outLmiB`. -/
theorem outLmiB_def (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (v c : Fin N × Fin n → ℝ) : outLmiB G H i v c =
      (outLmiX G i v - outLmiY H i c)ᵀ * (outLmiX G i v - outLmiY H i c) := by rfl
/-- Directional derivative `∂Â_i(v₀, c₀)(dv, dc)` of `outLmiA`. -/
def outLmiA_fderiv (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (v₀ c₀ dv dc : Fin N × Fin n → ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (outLmiX G i dv)ᵀ * outLmiX G i v₀ + (outLmiX G i v₀)ᵀ * outLmiX G i dv +
    (outLmiY H i dc)ᵀ * outLmiY H i c₀ + (outLmiY H i c₀)ᵀ * outLmiY H i dc
/-- Definitional unfolding of `outLmiA_fderiv`. -/
theorem outLmiA_fderiv_def (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (v₀ c₀ dv dc : Fin N × Fin n → ℝ) : outLmiA_fderiv G H i v₀ c₀ dv dc =
      (outLmiX G i dv)ᵀ * outLmiX G i v₀ + (outLmiX G i v₀)ᵀ * outLmiX G i dv +
        (outLmiY H i dc)ᵀ * outLmiY H i c₀ + (outLmiY H i c₀)ᵀ * outLmiY H i dc := by rfl
/-- Linearization `Â_i^k(v, c) = -Â_i(v₀, c₀) + ∂Â_i(v₀, c₀)(v, c)` of `outLmiA`. -/
def outLmiAk (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (v₀ c₀ v c : Fin N × Fin n → ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  -outLmiA G H i v₀ c₀ + outLmiA_fderiv G H i v₀ c₀ v c
/-- Definitional unfolding of `outLmiAk`. -/
theorem outLmiAk_def (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (v₀ c₀ v c : Fin N × Fin n → ℝ) :
    outLmiAk G H i v₀ c₀ v c = -outLmiA G H i v₀ c₀ + outLmiA_fderiv G H i v₀ c₀ v c := by rfl
/-- Exact `2 × 2` block identity for the output-data biaffine matrix expression. -/
theorem outLmiX_transpose_mul_outLmiY_add (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (y : Fin N → ℝ) (i : Fin N) (v c : Fin N × Fin n → ℝ) (pHat : Fin N → ℝ) :
    (outLmiX G i v)ᵀ * outLmiY H i c + (outLmiY H i c)ᵀ * outLmiX G i v +
        outLmiZ y i + pHat i • 1 =
      Matrix.fromBlocks (pHat i • 1)
        (Matrix.replicateCol (Fin 1)
          (fun _ : Fin 1 ↦ v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c)) - y i))
        (Matrix.replicateRow (Fin 1)
          (fun _ : Fin 1 ↦ v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c)) - y i))
        (Matrix.of fun _ _ : Fin 1 ↦ pHat i) := by
  have hXY : (outLmiX G i v)ᵀ * outLmiY H i c = Matrix.fromBlocks 0
      (Matrix.of fun _ _ : Fin 1 ↦ v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c))) 0 0 := by
    rw [outLmiX_def, outLmiY_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      Matrix.transpose_replicateCol]
    congr 1; ext a b; simpa [Matrix.mul_apply, dotProduct] using
      (show (blockRow G i *ᵥ v) ⬝ᵥ (blockRow H i *ᵥ c) =
          v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c)) by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose])
  have hYX : (outLmiY H i c)ᵀ * outLmiX G i v = Matrix.fromBlocks 0 0
      (Matrix.of fun _ _ : Fin 1 ↦ v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c))) 0 := by
    rw [show (outLmiY H i c)ᵀ * outLmiX G i v = ((outLmiX G i v)ᵀ * outLmiY H i c)ᵀ by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      hXY, Matrix.fromBlocks_transpose]; ext (a | a) (b | b) <;> simp
  have h1 : (pHat i : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      Matrix.fromBlocks (pHat i • 1) 0 0 (Matrix.of fun _ _ : Fin 1 ↦ pHat i) := by
    ext (a | a) (b | b) <;> (fin_cases a; fin_cases b; simp)
  rw [hXY, hYX, outLmiZ_def, h1]; ext (a | a) (b | b) <;> simp [sub_eq_add_neg]
/-- Output-data Schur-complement equivalence for the `2 × 2` matrix inequality. -/
theorem outLmi_constraint_iff (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (y : Fin N → ℝ)
    (i : Fin N) (v c : Fin N × Fin n → ℝ) (pHat : Fin N → ℝ) :
    0 ≤ pHat i ∧ (y i - v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c))) ^ 2 ≤ (pHat i) ^ 2 ↔
      (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ≤
        (outLmiX G i v)ᵀ * outLmiY H i c + (outLmiY H i c)ᵀ * outLmiX G i v +
          outLmiZ y i + pHat i • 1 := by
  rw [outLmiX_transpose_mul_outLmiY_add, Matrix.nonneg_iff_posSemidef,
    Matrix.posSemidef_fromBlocks_scalar_one_iff]
  rw [show (fun _ : Fin 1 ↦ v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c)) - y i) ⬝ᵥ
      (fun _ : Fin 1 ↦ v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c)) - y i) =
      (y i - v ⬝ᵥ ((blockRow G i)ᵀ *ᵥ (blockRow H i *ᵥ c))) ^ 2 by
    simp only [dotProduct, Fin.sum_univ_one]; ring]
/-- Affine subproblem LMI equivalence for the linearized output-data constraint. -/
theorem outLmi_subproblem_lmi_equivalence (G H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (y : Fin N → ℝ) (i : Fin N) (v₀ c₀ v c : Fin N × Fin n → ℝ) (pHat : Fin N → ℝ) :
    outLmiB G H i v c - outLmiAk G H i v₀ c₀ v c - outLmiZ y i - pHat i • 1 ≤ 0 ↔
      (0 : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 1)) ((Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 1)) ℝ) ≤
        Matrix.fromBlocks (outLmiAk G H i v₀ c₀ v c + outLmiZ y i + pHat i • 1)
          (outLmiX G i v - outLmiY H i c)ᵀ (outLmiX G i v - outLmiY H i c) 1 := by
  have hsym : (outLmiAk G H i v₀ c₀ v c + outLmiZ y i + pHat i • 1).IsSymm := by
    rw [outLmiAk_def]
    exact (((show (outLmiA G H i v₀ c₀).IsSymm by
        rw [Matrix.IsSymm, outLmiA_def, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]).neg.add
      (show (outLmiA_fderiv G H i v₀ c₀ v c).IsSymm by
        rw [Matrix.IsSymm, outLmiA_fderiv_def]
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
        abel)).add
      (show (outLmiZ y i).IsSymm by
        rw [Matrix.IsSymm, outLmiZ_def, Matrix.fromBlocks_transpose]
        ext (a | a) (b | b) <;> simp)).add (Matrix.isSymm_one.smul (pHat i))
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_fromBlocks_sub_quad_iff, and_iff_right hsym,
    ← outLmiB_def, Matrix.le_iff, Matrix.le_iff, zero_sub,
    show -(outLmiB G H i v c - outLmiAk G H i v₀ c₀ v c - outLmiZ y i - pHat i • 1) =
      outLmiAk G H i v₀ c₀ v c + outLmiZ y i + pHat i • 1 - outLmiB G H i v c by abel]

end SubproblemAndOutput

end Papers.arxiv_2606_12163
