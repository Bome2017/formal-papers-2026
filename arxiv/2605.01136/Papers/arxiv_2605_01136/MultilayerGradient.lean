module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjukta Krishnagopal, "Spectral Graph
   Sparsification Preserves Representation Geometry in Graph Neural Networks", arXiv:2605.01136
   (v2), https://arxiv.org/abs/2605.01136. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01136.MultilayerParams

/-!
# Exact Calculus Gradient Derivation for Multilayer Polynomial-Filter GNNs

This module formalizes the exact Fréchet/Frobenius-inner-product gradient derivation of the
multilayer backpropagation gradient (`hasGradientAt_multilayerLossFin`,
`gradient_multilayerLossFin`, `hasDerivAt_multilayerLoss`) from Sanjukta Krishnagopal, *Spectral
Graph Sparsification Preserves Representation Geometry in Graph Neural Networks*
(`arXiv:2605.01136v2`), under standard Lean axioms.

## Main declarations

* `hasGradientAt_multilayerLossFin`: `multilayerGradFin d p σ K L X Y Θ` is the Frobenius
  gradient of `multilayerLossFin d p σ K L X Y` at `Θ` whenever every activation `σ k` (`k < K`)
  is differentiable.
* `gradient_multilayerLossFin`: equality of `gradient (multilayerLossFin d p σ K L X Y) Θ` and
  `multilayerGradFin d p σ K L X Y Θ`.
* `hasDerivAt_multilayerLoss`: directional derivative of `multilayerLoss d p σ K L X Y` at `Θ`
  along any perturbation `H` equals `paramFrobInner K (multilayerGrad d p σ K L X Y Θ) H`.

## Source correspondence

* Appendix A.7 (`\label{app:multilayer_training_stability}`, Equations (16)–(17),
  `\label{eq:app_delta_recursion}`, `\label{eq:app_multilayer_weight_gradient}`):
  `hasGradientAt_multilayerLossFin`, `gradient_multilayerLossFin`, `hasDerivAt_multilayerLoss`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01136

open Matrix WithLp
open scoped BigOperators Matrix InnerProductSpace

/-! ### Exact Calculus Gradient Derivation via Backpropagation Adjoint Identity -/

section MultilayerCalculus

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem frobInner_add_right {m n : Type*} [Fintype m] [Fintype n]
    (A B C : Matrix m n ℝ) : frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner_eq_sum, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem frobInner_hadamard_right {m n : Type*} [Fintype m] [Fintype n]
    (A B C : Matrix m n ℝ) : frobInner A (B ⊙ C) = frobInner (A ⊙ C) B := by
  simp only [frobInner_eq_sum, Matrix.hadamard_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem frobInner_mul_left {k l m : Type*} [Fintype k] [Fintype l] [Fintype m]
    (A : Matrix k m ℝ) (B : Matrix k l ℝ) (C : Matrix l m ℝ) :
    frobInner A (B * C) = frobInner (Bᵀ * A) C := by
  simp only [frobInner_eq_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset k)) (t := (Finset.univ : Finset m))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset l)) (t := (Finset.univ : Finset m))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset k)) (t := (Finset.univ : Finset l))]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem frobInner_mul_right {k l m : Type*} [Fintype k] [Fintype l] [Fintype m]
    (A : Matrix k m ℝ) (B : Matrix k l ℝ) (C : Matrix l m ℝ) :
    frobInner A (B * C) = frobInner (A * Cᵀ) B := by
  simp only [frobInner_eq_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset l))]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem finset_sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) : ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hih := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private theorem frobNorm_le_sum_abs {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A ≤ ∑ i : m, ∑ j : n, |A i j| := by
  refine (sq_le_sq₀ (frobNorm_nonneg A)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum]
  have hprod : ∑ p : m × n, |A p.1 p.2| ^ 2 ≤ (∑ p : m × n, |A p.1 p.2|) ^ 2 :=
    finset_sum_sq_le_sq_sum Finset.univ (fun p : m × n ↦ |A p.1 p.2|) (fun _ _ ↦ abs_nonneg _)
  simpa only [Fintype.sum_prod_type, sq_abs] using hprod

private theorem unique_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {D₁ D₂ : E →L[ℝ] F} {x₀ : E}
    (h₁ : HasFDerivAt f D₁ x₀) (h₂ : HasFDerivAt f D₂ x₀) : D₁ = D₂ := by
  ext v
  have hdiff : (fun h' : E ↦ (D₁ - D₂) h') =o[nhds 0] fun h' : E ↦ h' := by
    have hsub := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h₂).sub
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp h₁)
    refine hsub.congr_left fun h' ↦ ?_
    simp only [sub_apply]
    abel
  by_contra hne
  have hpos : 0 < ‖D₁ v - D₂ v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hvpos : 0 < ‖v‖ := by
    by_contra hv0
    have hvz : v = 0 := norm_le_zero_iff.mp (not_lt.mp hv0)
    subst hvz
    simp at hpos
  have hbound := hdiff.bound (div_pos hpos (mul_pos two_pos hvpos))
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδpos, hδ⟩ := hbound
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / δ)
  have hcpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hhn : ‖((n : ℝ) + 1)⁻¹ • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcpos.le), inv_mul_lt_iff₀ hcpos,
      mul_comm]
    have hlt : ‖v‖ < δ * (n : ℝ) := (div_lt_iff₀' hδpos).mp hn
    nlinarith
  have hle := hδ (mem_ball_zero_iff.mpr hhn)
  rw [sub_apply, map_smul, map_smul, ← smul_sub, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hcpos.le)] at hle
  have hle' : ((n : ℝ) + 1)⁻¹ * ‖D₁ v - D₂ v‖ ≤
      ((n : ℝ) + 1)⁻¹ * (‖D₁ v - D₂ v‖ / (2 * ‖v‖) * ‖v‖) := by
    calc ((n : ℝ) + 1)⁻¹ * ‖D₁ v - D₂ v‖
        ≤ ‖D₁ v - D₂ v‖ / (2 * ‖v‖) * (((n : ℝ) + 1)⁻¹ * ‖v‖) := hle
      _ = ((n : ℝ) + 1)⁻¹ * (‖D₁ v - D₂ v‖ / (2 * ‖v‖) * ‖v‖) := by ring
  have hle2 : ‖D₁ v - D₂ v‖ ≤ ‖D₁ v - D₂ v‖ / (2 * ‖v‖) * ‖v‖ :=
    (mul_le_mul_iff_right₀ (inv_pos.mpr hcpos)).mp hle'
  have hhalf : ‖D₁ v - D₂ v‖ / (2 * ‖v‖) * ‖v‖ = ‖D₁ v - D₂ v‖ / 2 := by
    field_simp
  linarith

private def mkNormedCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (toFun : E → F) (map_add : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul : ∀ (c : ℝ) x, toFun (c • x) = c • toFun x)
    (C : ℝ) (bound : ∀ x, ‖toFun x‖ ≤ C * ‖x‖) : E →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := map_add
      map_smul' := map_smul }
    C bound

private theorem le_mkNormedCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (toFun : E → F) (map_add : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul : ∀ (c : ℝ) x, toFun (c • x) = c • toFun x)
    (C : ℝ) (bound : ∀ x, ‖toFun x‖ ≤ C * ‖x‖) (x : E) :
    ‖mkNormedCLM toFun map_add map_smul C bound x‖ ≤ C * ‖x‖ :=
  bound x

section FrobeniusScope

open scoped Matrix.Norms.Frobenius

private def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  mkNormedCLM (fun A : Matrix m n ℝ ↦ A i j) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1 fun A ↦ by
    simpa only [one_mul, Real.norm_eq_abs, ← frobNorm_def] using abs_apply_le_frobNorm A i j

@[simp]
private theorem matrixEntryCLM_apply {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n)
    (A : Matrix m n ℝ) : matrixEntryCLM i j A = A i j :=
  rfl

private def matrixCLMOfEntries {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] (L : m → n → E →L[ℝ] ℝ) (C : m → n → ℝ)
    (hC : ∀ i j x, |L i j x| ≤ C i j * ‖x‖) : E →L[ℝ] Matrix m n ℝ :=
  mkNormedCLM
    (fun x ↦ Matrix.of fun i j ↦ L i j x)
    (fun x y ↦ by ext i j; simp)
    (fun c x ↦ by ext i j; simp)
    (∑ i : m, ∑ j : n, C i j) fun x ↦ by
      rw [← frobNorm_def]
      refine (frobNorm_le_sum_abs _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa only [Matrix.of_apply] using hC i j x

@[simp]
private theorem matrixCLMOfEntries_apply {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [Fintype n] (L : m → n → E →L[ℝ] ℝ) (C : m → n → ℝ)
    (hC : ∀ i j x, |L i j x| ≤ C i j * ‖x‖) (x : E) :
    matrixCLMOfEntries L C hC x = Matrix.of fun i j ↦ L i j x :=
  rfl

private theorem le_matrixCLMOfEntries {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] (L : m → n → E →L[ℝ] ℝ) (C : m → n → ℝ)
    (hC : ∀ i j x, |L i j x| ≤ C i j * ‖x‖) (x : E) :
    frobNorm (matrixCLMOfEntries L C hC x) ≤ (∑ i : m, ∑ j : n, C i j) * ‖x‖ := by
  rw [frobNorm_def]
  exact le_mkNormedCLM _ _ _ _ _ x

private theorem hasFDerivAt_matrix_of_entries {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [Fintype n] {f : E → Matrix m n ℝ}
    {L : E →L[ℝ] Matrix m n ℝ} {x₀ : E}
    (h : ∀ i j, HasFDerivAt (fun x ↦ f x i j) ((matrixEntryCLM i j).comp L) x₀) :
    HasFDerivAt f L x₀ := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hentry : ∀ i j, (fun h' : E ↦ ‖f (x₀ + h') i j - f x₀ i j - L h' i j‖)
      =o[nhds 0] fun h' : E ↦ h' := fun i j ↦
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp (h i j)).norm_left
  have hi : ∀ i : m, (fun h' : E ↦ ∑ j : n, ‖f (x₀ + h') i j - f x₀ i j - L h' i j‖)
      =o[nhds 0] fun h' : E ↦ h' := fun i ↦ by
    have hs := Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset n)) fun j _ ↦ hentry i j
    exact hs.congr_left fun h' ↦ by simp only [Finset.sum_apply]
  have hsum : (fun h' : E ↦ ∑ i : m, ∑ j : n, ‖f (x₀ + h') i j - f x₀ i j - L h' i j‖)
      =o[nhds 0] fun h' : E ↦ h' := by
    have hs := Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset m)) fun i _ ↦ hi i
    exact hs.congr_left fun h' ↦ by simp only [Finset.sum_apply]
  have hbig : (fun h' : E ↦ f (x₀ + h') - f x₀ - L h') =O[nhds 0]
      fun h' : E ↦ ∑ i : m, ∑ j : n, ‖f (x₀ + h') i j - f x₀ i j - L h' i j‖ := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h' ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), ← frobNorm_def]
    refine (frobNorm_le_sum_abs _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simp [Real.norm_eq_abs]
  exact hbig.trans_isLittleO hsum

private def paramTupleFinProjCLM {d : ℕ → ℕ} {K : ℕ} (k : Fin K) :
    ParamTupleFin d K →L[ℝ] Matrix (Fin (d k.1)) (Fin (d (k.1 + 1))) ℝ :=
  mkNormedCLM (fun Θ : ParamTupleFin d K ↦ Θ.ofLp k)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1 fun Θ ↦ by
      simpa only [one_mul] using PiLp.norm_apply_le (p := 2) Θ k

@[simp]
private theorem paramTupleFinProjCLM_apply {d : ℕ → ℕ} {K : ℕ} (k : Fin K)
    (Θ : ParamTupleFin d K) : paramTupleFinProjCLM k Θ = Θ.ofLp k :=
  rfl

private theorem congr_fderiv_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D₁ D₂ : E →L[ℝ] ℝ} {x₀ : E}
    (h : HasFDerivAt f D₁ x₀) (heq : ∀ v, D₁ v = D₂ v) : HasFDerivAt f D₂ x₀ := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  refine (hasFDerivAt_iff_isLittleO_nhds_zero.mp h).congr_left fun v ↦ ?_
  rw [heq v]

private def mkEntryPreCLM {d : ℕ → ℕ} {K : ℕ} (ι : Type*) [Fintype ι] (d0 d1 : ℕ)
    (Dk : ParamTupleFin d K →L[ℝ] Matrix ι (Fin d0) ℝ)
    (Pk : ParamTupleFin d K →L[ℝ] Matrix (Fin d0) (Fin d1) ℝ)
    (CDk CPk : ℝ)
    (hDk : ∀ x : ParamTupleFin d K, frobNorm (Dk x) ≤ CDk * ‖x‖)
    (hPk : ∀ x : ParamTupleFin d K, frobNorm (Pk x) ≤ CPk * ‖x‖)
    (S : Matrix ι ι ℝ) (Hk : Matrix ι (Fin d0) ℝ) (Wk : Matrix (Fin d0) (Fin d1) ℝ)
    (i : ι) (j : Fin d1) : ParamTupleFin d K →L[ℝ] ℝ :=
  mkNormedCLM
    (fun δΘ ↦ (∑ a : Fin d0, ∑ r : ι, (S i r * Wk a j) * Dk δΘ r a) +
      ∑ a : Fin d0, (∑ r : ι, S i r * Hk r a) * Pk δΘ a j)
    (fun x y ↦ by
      simp only [map_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c x ↦ by
      simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      · exact Finset.sum_congr rfl fun a _ ↦ by ring)
    ((∑ a : Fin d0, ∑ r : ι, |S i r * Wk a j|) * CDk +
      (∑ a : Fin d0, |∑ r : ι, S i r * Hk r a|) * CPk)
    fun x ↦ by
      have h1 : |∑ a : Fin d0, ∑ r : ι, (S i r * Wk a j) * Dk x r a| ≤
          (∑ a : Fin d0, ∑ r : ι, |S i r * Wk a j|) * CDk * ‖x‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((abs_apply_le_frobNorm (Dk x) r a).trans (hDk x)) (abs_nonneg _)
      have h2 : |∑ a : Fin d0, (∑ r : ι, S i r * Hk r a) * Pk x a j| ≤
          (∑ a : Fin d0, |∑ r : ι, S i r * Hk r a|) * CPk * ‖x‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((abs_apply_le_frobNorm (Pk x) a j).trans (hPk x)) (abs_nonneg _)
      rw [Real.norm_eq_abs, add_mul]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)

@[simp]
private theorem mkEntryPreCLM_apply {d : ℕ → ℕ} {K : ℕ} (ι : Type*) [Fintype ι] (d0 d1 : ℕ)
    (Dk : ParamTupleFin d K →L[ℝ] Matrix ι (Fin d0) ℝ)
    (Pk : ParamTupleFin d K →L[ℝ] Matrix (Fin d0) (Fin d1) ℝ)
    (CDk CPk : ℝ)
    (hDk : ∀ x : ParamTupleFin d K, frobNorm (Dk x) ≤ CDk * ‖x‖)
    (hPk : ∀ x : ParamTupleFin d K, frobNorm (Pk x) ≤ CPk * ‖x‖)
    (S : Matrix ι ι ℝ) (Hk : Matrix ι (Fin d0) ℝ) (Wk : Matrix (Fin d0) (Fin d1) ℝ)
    (i : ι) (j : Fin d1) (δΘ : ParamTupleFin d K) :
    mkEntryPreCLM ι d0 d1 Dk Pk CDk CPk hDk hPk S Hk Wk i j δΘ =
      (∑ a : Fin d0, ∑ r : ι, (S i r * Wk a j) * Dk δΘ r a) +
        ∑ a : Fin d0, (∑ r : ι, S i r * Hk r a) * Pk δΘ a j :=
  rfl

private theorem le_mkEntryPreCLM {d : ℕ → ℕ} {K : ℕ} (ι : Type*) [Fintype ι] (d0 d1 : ℕ)
    (Dk : ParamTupleFin d K →L[ℝ] Matrix ι (Fin d0) ℝ)
    (Pk : ParamTupleFin d K →L[ℝ] Matrix (Fin d0) (Fin d1) ℝ)
    (CDk CPk : ℝ)
    (hDk : ∀ x : ParamTupleFin d K, frobNorm (Dk x) ≤ CDk * ‖x‖)
    (hPk : ∀ x : ParamTupleFin d K, frobNorm (Pk x) ≤ CPk * ‖x‖)
    (S : Matrix ι ι ℝ) (Hk : Matrix ι (Fin d0) ℝ) (Wk : Matrix (Fin d0) (Fin d1) ℝ)
    (i : ι) (j : Fin d1) (x : ParamTupleFin d K) :
    |mkEntryPreCLM ι d0 d1 Dk Pk CDk CPk hDk hPk S Hk Wk i j x| ≤
      ((∑ a : Fin d0, ∑ r : ι, |S i r * Wk a j|) * CDk +
        (∑ a : Fin d0, |∑ r : ι, S i r * Hk r a|) * CPk) * ‖x‖ := by
  have h1 : |∑ a : Fin d0, ∑ r : ι, (S i r * Wk a j) * Dk x r a| ≤
      (∑ a : Fin d0, ∑ r : ι, |S i r * Wk a j|) * CDk * ‖x‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_apply_le_frobNorm (Dk x) r a).trans (hDk x)) (abs_nonneg _)
  have h2 : |∑ a : Fin d0, (∑ r : ι, S i r * Hk r a) * Pk x a j| ≤
      (∑ a : Fin d0, |∑ r : ι, S i r * Hk r a|) * CPk * ‖x‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_apply_le_frobNorm (Pk x) a j).trans (hPk x)) (abs_nonneg _)
  rw [mkEntryPreCLM_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem hasFDerivAt_gnnHiddenFin (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} (K : ℕ) (hσ : ∀ k < K, Differentiable ℝ (σ k))
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Θ : ParamTupleFin d K) :
    ∀ k ≤ K, ∃ (D : ParamTupleFin d K →L[ℝ] Matrix V (Fin (d k)) ℝ) (C : ℝ),
      (∀ x : ParamTupleFin d K, frobNorm (D x) ≤ C * ‖x‖) ∧
      HasFDerivAt
        (fun Φ : ParamTupleFin d K ↦ gnnHidden d p σ (paramTupleOfFin Φ) L X k) D Θ ∧
      (k = 0 → ∀ δΘ, D δΘ = 0) ∧
      (∀ (j : ℕ) (hj : j + 1 = k) (hjK : j < K)
        (Dj : ParamTupleFin d K →L[ℝ] Matrix V (Fin (d j)) ℝ),
        HasFDerivAt
          (fun Φ : ParamTupleFin d K ↦ gnnHidden d p σ (paramTupleOfFin Φ) L X j) Dj Θ →
        ∀ δΘ, hj ▸ D δΘ =
          (polyFilter (p j) L * Dj δΘ * Θ.ofLp ⟨j, hjK⟩ +
            polyFilter (p j) L * gnnHidden d p σ (paramTupleOfFin Θ) L X j *
              δΘ.ofLp ⟨j, hjK⟩) ⊙
            (gnnPreactivation d p σ (paramTupleOfFin Θ) L X j).map (deriv (σ j))) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, 0, fun x ↦ by simp, ?_, fun _ _ ↦ rfl, fun _ hj ↦ by omega⟩
    rw [show (fun Φ : ParamTupleFin d K ↦ gnnHidden d p σ (paramTupleOfFin Φ) L X 0) =
        fun _ ↦ X from funext fun _ ↦ gnnHidden_zero _ _ _ _ _ _]
    exact hasFDerivAt_const X Θ
  | succ k ih =>
    intro hk
    have hkK : k < K := Nat.lt_of_succ_le hk
    obtain ⟨Dk, CDk, hDk_bound, hDk, _, _⟩ := ih (Nat.le_of_lt hkK)
    let S : Matrix V V ℝ := polyFilter (p k) L
    let Hk : Matrix V (Fin (d k)) ℝ := gnnHidden d p σ (paramTupleOfFin Θ) L X k
    let Wk : Matrix (Fin (d k)) (Fin (d (k + 1))) ℝ := Θ.ofLp ⟨k, hkK⟩
    let Uk : Matrix V (Fin (d (k + 1))) ℝ := gnnPreactivation d p σ (paramTupleOfFin Θ) L X k
    let P_k := paramTupleFinProjCLM (d := d) (K := K) ⟨k, hkK⟩
    have hPk_bound : ∀ x : ParamTupleFin d K, frobNorm (P_k x) ≤ 1 * ‖x‖ := fun x ↦ by
      rw [one_mul, frobNorm_def]
      exact PiLp.norm_apply_le (p := 2) x ⟨k, hkK⟩
    let preEntry := mkEntryPreCLM V (d k) (d (k + 1)) Dk P_k CDk 1 hDk_bound hPk_bound S Hk Wk
    have hpre_entry : ∀ (i : V) (j : Fin (d (k + 1))),
        HasFDerivAt
          (fun Φ : ParamTupleFin d K ↦ (S * gnnHidden d p σ (paramTupleOfFin Φ) L X k *
            Φ.ofLp ⟨k, hkK⟩) i j)
          (preEntry i j) Θ := by
      intro i j
      have hfun : (fun Φ : ParamTupleFin d K ↦
            (S * gnnHidden d p σ (paramTupleOfFin Φ) L X k * Φ.ofLp ⟨k, hkK⟩) i j) =
          fun Φ ↦ ∑ a : Fin (d k),
            (∑ r : V, S i r * gnnHidden d p σ (paramTupleOfFin Φ) L X k r a) *
              Φ.ofLp ⟨k, hkK⟩ a j := by
        funext Φ
        simp [Matrix.mul_apply]
      rw [hfun]
      have hterm : ∀ a : Fin (d k),
          HasFDerivAt
            (fun Φ : ParamTupleFin d K ↦
              (∑ r : V, S i r * gnnHidden d p σ (paramTupleOfFin Φ) L X k r a) *
                Φ.ofLp ⟨k, hkK⟩ a j)
            (Wk a j • (∑ r : V, S i r • ((matrixEntryCLM r a).comp Dk)) +
              (∑ r : V, S i r * Hk r a) • ((matrixEntryCLM a j).comp P_k)) Θ := by
        intro a
        have hleft : HasFDerivAt
            (fun Φ : ParamTupleFin d K ↦
              ∑ r : V, S i r * gnnHidden d p σ (paramTupleOfFin Φ) L X k r a)
            (∑ r : V, S i r • ((matrixEntryCLM r a).comp Dk)) Θ := by
          refine HasFDerivAt.fun_sum fun r _ ↦ ?_
          exact ((matrixEntryCLM r a).hasFDerivAt.comp Θ hDk).const_mul (S i r)
        have hright : HasFDerivAt (fun Φ : ParamTupleFin d K ↦ Φ.ofLp ⟨k, hkK⟩ a j)
            ((matrixEntryCLM a j).comp P_k) Θ :=
          (matrixEntryCLM a j).hasFDerivAt.comp Θ P_k.hasFDerivAt
        have hmul := hleft.mul hright
        refine congr_fderiv_real hmul fun δΘ ↦ ?_
        exact add_comm _ _
      have hsum := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
      refine congr_fderiv_real hsum fun δΘ ↦ ?_
      have hsum_apply :
          (∑ i_1 : Fin (d k),
            (Wk i_1 j • ∑ r : V, S i r • ((matrixEntryCLM r i_1).comp Dk) +
              (∑ r : V, S i r * Hk r i_1) • ((matrixEntryCLM i_1 j).comp P_k))) δΘ =
          ∑ i_1 : Fin (d k),
            (Wk i_1 j * ∑ r : V, S i r * Dk δΘ r i_1 +
              (∑ r : V, S i r * Hk r i_1) * P_k δΘ i_1 j) := by
        simp only [sum_apply, add_apply, smul_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, matrixEntryCLM_apply]
      have hpre_eq : preEntry i j δΘ =
          (∑ a : Fin (d k), ∑ r : V, (S i r * Wk a j) * Dk δΘ r a) +
            ∑ a : Fin (d k), (∑ r : V, S i r * Hk r a) * P_k δΘ a j := rfl
      refine hsum_apply.trans (Eq.trans ?_ hpre_eq.symm)
      rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
        (Finset.sum_congr rfl fun a _ ↦ rfl)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    let dNextEntry : V → Fin (d (k + 1)) → ParamTupleFin d K →L[ℝ] ℝ :=
      fun i j ↦ deriv (σ k) (Uk i j) • preEntry i j
    let cPre : V → Fin (d (k + 1)) → ℝ := fun i j ↦
      (∑ a : Fin (d k), ∑ r : V, |S i r * Wk a j|) * CDk +
        (∑ a : Fin (d k), |∑ r : V, S i r * Hk r a|) * 1
    let cNext : V → Fin (d (k + 1)) → ℝ := fun i j ↦ |deriv (σ k) (Uk i j)| * cPre i j
    have hcNext : ∀ i j (x : ParamTupleFin d K), |dNextEntry i j x| ≤ cNext i j * ‖x‖ := by
      intro i j x
      have hsmul_r : (deriv (σ k) (Uk i j) • preEntry i j) x =
          deriv (σ k) (Uk i j) * preEntry i j x := rfl
      rw [hsmul_r, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_mkEntryPreCLM V (d k) (d (k + 1)) Dk P_k CDk 1
          hDk_bound hPk_bound S Hk Wk i j x)
        (abs_nonneg _)
    let Dnext : ParamTupleFin d K →L[ℝ] Matrix V (Fin (d (k + 1))) ℝ :=
      matrixCLMOfEntries dNextEntry cNext hcNext
    have hDnext_bound : ∀ x : ParamTupleFin d K,
        frobNorm (Dnext x) ≤ (∑ i : V, ∑ j : Fin (d (k + 1)), cNext i j) * ‖x‖ :=
      le_matrixCLMOfEntries dNextEntry cNext hcNext
    have hDnext_eval : ∀ δΘ, Dnext δΘ =
        (S * Dk δΘ * Wk + S * Hk * δΘ.ofLp ⟨k, hkK⟩) ⊙ Uk.map (deriv (σ k)) := by
      intro δΘ
      ext i j
      have h1 : Dnext δΘ i j = deriv (σ k) (Uk i j) *
          ((∑ a : Fin (d k), ∑ r : V, (S i r * Wk a j) * Dk δΘ r a) +
            ∑ a : Fin (d k), (∑ r : V, S i r * Hk r a) * δΘ.ofLp ⟨k, hkK⟩ a j) := by
        rfl
      have h2 : ((S * Dk δΘ * Wk + S * Hk * δΘ.ofLp ⟨k, hkK⟩) ⊙ Uk.map (deriv (σ k))) i j =
          ((∑ a : Fin (d k), (∑ r : V, S i r * Dk δΘ r a) * Wk a j) +
            ∑ a : Fin (d k), (∑ r : V, S i r * Hk r a) * δΘ.ofLp ⟨k, hkK⟩ a j) *
            deriv (σ k) (Uk i j) := by
        simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
      rw [h1, h2, mul_add, add_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      · rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hDnext : HasFDerivAt
        (fun Φ : ParamTupleFin d K ↦ gnnHidden d p σ (paramTupleOfFin Φ) L X (k + 1)) Dnext Θ := by
      refine hasFDerivAt_matrix_of_entries fun i j ↦ ?_
      have hfun : (fun Φ : ParamTupleFin d K ↦
            gnnHidden d p σ (paramTupleOfFin Φ) L X (k + 1) i j) =
          fun Φ ↦ σ k ((S * gnnHidden d p σ (paramTupleOfFin Φ) L X k *
            Φ.ofLp ⟨k, hkK⟩) i j) := by
        funext Φ
        simp [gnnHidden_succ, S, paramTupleOfFin_of_lt Φ hkK]
      rw [hfun]
      have hσk : HasDerivAt (σ k) (deriv (σ k) (Uk i j))
          ((S * gnnHidden d p σ (paramTupleOfFin Θ) L X k * Θ.ofLp ⟨k, hkK⟩) i j) := by
        have hUk :
            (S * gnnHidden d p σ (paramTupleOfFin Θ) L X k * Θ.ofLp ⟨k, hkK⟩) i j = Uk i j := by
          simp [Uk, gnnPreactivation_def, S, paramTupleOfFin_of_lt Θ hkK]
        rw [hUk]
        exact (hσ k hkK (Uk i j)).hasDerivAt
      have hcomp := hσk.comp_hasFDerivAt Θ (hpre_entry i j)
      exact congr_fderiv_real hcomp fun _ ↦ rfl
    refine ⟨Dnext, _, hDnext_bound, hDnext, fun h ↦ by omega, ?_⟩
    intro j hj hjK Dj hDj δΘ
    obtain rfl : j = k := Nat.succ.inj hj
    have hEq : Dj = Dk := unique_hasFDerivAt hDj hDk
    subst hEq
    exact hDnext_eval δΘ

/-- The Frobenius-product gradient of `multilayerLossFin d p σ K L X Y` at `Θ` equals the
backpropagation gradient `multilayerGradFin d p σ K L X Y Θ` whenever every activation `σ k`
(`k < K`) is differentiable (Appendix A.7, Equations (16)–(17)). -/
theorem hasGradientAt_multilayerLossFin (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} (K : ℕ) (hσ : ∀ k < K, Differentiable ℝ (σ k))
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTupleFin d K) :
    HasGradientAt (multilayerLossFin d p σ K L X Y)
      (multilayerGradFin d p σ K L X Y Θ) Θ := by
  have hall := hasFDerivAt_gnnHiddenFin d p K hσ L X Θ
  choose D _ _ hD hD0 hDstep using hall
  let DK := D K le_rfl
  have hDK : HasFDerivAt (fun Φ : ParamTupleFin d K ↦ gnnFinal d p σ (paramTupleOfFin Φ) K L X)
      DK Θ := by
    simpa only [gnnFinal_def] using hD K le_rfl
  let ΔK : Matrix V (Fin (d K)) ℝ := gnnFinal d p σ (paramTupleOfFin Θ) K L X - Y
  let dLoss : ParamTupleFin d K →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • ∑ i : V, ∑ j : Fin (d K),
      (2 * ΔK i j) • ((matrixEntryCLM i j).comp DK)
  have hLossFDeriv : HasFDerivAt (multilayerLossFin d p σ K L X Y) dLoss Θ := by
    have hfun : multilayerLossFin d p σ K L X Y =
        fun Φ ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j : Fin (d K),
          (gnnFinal d p σ (paramTupleOfFin Φ) K L X i j - Y i j) ^ 2 := by
      funext Φ
      rw [multilayerLossFin_def, multilayerLoss_def, frobNorm_sq_eq_sum]
      simp [Matrix.sub_apply]
    rw [hfun]
    have hentry : ∀ (i : V) (j : Fin (d K)),
        HasFDerivAt
          (fun Φ : ParamTupleFin d K ↦
            (gnnFinal d p σ (paramTupleOfFin Φ) K L X i j - Y i j) ^ 2)
          ((2 * ΔK i j) • ((matrixEntryCLM i j).comp DK)) Θ := fun i j ↦ by
      have h1 : HasFDerivAt
          (fun Φ : ParamTupleFin d K ↦ gnnFinal d p σ (paramTupleOfFin Φ) K L X i j - Y i j)
          ((matrixEntryCLM i j).comp DK) Θ :=
        ((matrixEntryCLM i j).hasFDerivAt.comp Θ hDK).sub_const (Y i j)
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * ΔK i j)
          (gnnFinal d p σ (paramTupleOfFin Θ) K L X i j - Y i j) := by
        simpa only [ΔK, Matrix.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
          hasDerivAt_pow 2 (gnnFinal d p σ (paramTupleOfFin Θ) K L X i j - Y i j)
      exact hsq.comp_hasFDerivAt Θ h1
    exact (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hentry i j).const_mul (1 / 2)
  have hdLoss_eval : ∀ δΘ, dLoss δΘ = frobInner ΔK (DK δΘ) := fun δΘ ↦ by
    rw [frobInner_eq_sum]
    dsimp only [dLoss]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, matrixEntryCLM_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hadjoint : ∀ k (hk : k ≤ K) (δΘ : ParamTupleFin d K),
      frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y k) (D k hk δΘ) +
        ∑ j ∈ Finset.Ico k K,
          frobInner (multilayerGrad d p σ K L X Y (paramTupleOfFin Θ) j)
            (paramTupleOfFin δΘ j) =
        frobInner ΔK (DK δΘ) := by
    intro k hk δΘ
    have hrec : ∀ m (hm : m ≤ K),
        frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y (K - m))
            (D (K - m) (Nat.sub_le K m) δΘ) +
          ∑ j ∈ Finset.Ico (K - m) K,
            frobInner (multilayerGrad d p σ K L X Y (paramTupleOfFin Θ) j)
              (paramTupleOfFin δΘ j) =
          frobInner ΔK (DK δΘ) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [ΔK, DK]
      | succ m ih =>
        intro hm
        set k' := K - (m + 1)
        have hk'_lt : k' < K := by omega
        have hk'_succ : k' + 1 = K - m := by omega
        have hstep := hDstep (K - m) (Nat.sub_le K m) k' hk'_succ hk'_lt
          (D k' (Nat.le_of_lt hk'_lt)) (hD k' (Nat.le_of_lt hk'_lt)) δΘ
        have hIco : Finset.Ico k' K = insert k' (Finset.Ico (k' + 1) K) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hIco' : Finset.Ico k' K = insert k' (Finset.Ico (K - m) K) := by
          rw [← hk'_succ]; exact hIco
        have hnotmem : k' ∉ Finset.Ico (K - m) K := by simp [← hk'_succ]
        have hstep_inner :
            frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y (k' + 1))
                (hk'_succ ▸ D (K - m) (Nat.sub_le K m) δΘ) =
              frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y k')
                (D k' (Nat.le_of_lt hk'_lt) δΘ) +
              frobInner (multilayerGrad d p σ K L X Y (paramTupleOfFin Θ) k')
                (paramTupleOfFin δΘ k') := by
          rw [hstep, frobInner_hadamard_right, frobInner_add_right]
          set G := gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y (k' + 1) ⊙
            (gnnPreactivation d p σ (paramTupleOfFin Θ) L X k').map (deriv (σ k'))
          have hterm1 : frobInner G (polyFilter (p k') L * D k' (Nat.le_of_lt hk'_lt) δΘ *
              Θ.ofLp ⟨k', hk'_lt⟩) =
              frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y k')
                (D k' (Nat.le_of_lt hk'_lt) δΘ) := by
            rw [gnnBackpropDelta_of_lt d p σ (paramTupleOfFin Θ) K L X Y hk'_lt,
              paramTupleOfFin_of_lt Θ hk'_lt, frobInner_mul_right, frobInner_mul_left]
          have hterm2 : frobInner G (polyFilter (p k') L *
              gnnHidden d p σ (paramTupleOfFin Θ) L X k' * δΘ.ofLp ⟨k', hk'_lt⟩) =
              frobInner (multilayerGrad d p σ K L X Y (paramTupleOfFin Θ) k')
                (paramTupleOfFin δΘ k') := by
            rw [multilayerGrad_apply_of_lt d p σ K L X Y (paramTupleOfFin Θ) hk'_lt,
              paramTupleOfFin_of_lt δΘ hk'_lt, frobInner_mul_left, Matrix.transpose_mul]
          rw [hterm1, hterm2]
        have hcast :
            frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y (K - m))
                (D (K - m) (Nat.sub_le K m) δΘ) =
              frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y (k' + 1))
                (hk'_succ ▸ D (K - m) (Nat.sub_le K m) δΘ) := by
          have hgen : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ K) (hb : b ≤ K),
              frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y a) (D a ha δΘ) =
                frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y b)
                  (hab ▸ D a ha δΘ) := by
            rintro a _ rfl ha hb; rfl
          exact hgen (K - m) (k' + 1) hk'_succ.symm (Nat.sub_le K m)
            (hk'_succ ▸ Nat.sub_le K m)
        have hih := ih (Nat.le_of_succ_le hm)
        rw [hIco', Finset.sum_insert hnotmem]
        rw [hcast, hstep_inner] at hih
        linarith
    have hkm : K - (K - k) = k := Nat.sub_sub_self hk
    have hres := hrec (K - k) (Nat.sub_le K k)
    revert hk
    rw [← hkm]
    intro _
    exact hres
  have hdLoss_eq_inner : ∀ δΘ : ParamTupleFin d K,
      dLoss δΘ = inner ℝ (multilayerGradFin d p σ K L X Y Θ) δΘ := by
    intro δΘ
    rw [hdLoss_eval]
    have h0 := hadjoint 0 (Nat.zero_le K) δΘ
    rw [hD0 0 (Nat.zero_le K) rfl δΘ] at h0
    have hfrob0 : frobInner (gnnBackpropDelta d p σ (paramTupleOfFin Θ) K L X Y 0) 0 = 0 := by
      simp [frobInner_eq_sum]
    rw [hfrob0, zero_add, Nat.Ico_zero_eq_range] at h0
    rw [← h0, PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← frobInner_def, paramTupleOfFin_of_lt δΘ k.2, multilayerGradFin_def, paramTupleToFin_apply]
  rw [hasGradientAt_iff_isLittleO]
  refine (hasFDerivAt_iff_isLittleO.mp hLossFDeriv).congr_left fun Φ ↦ ?_
  exact congrArg (fun z ↦ multilayerLossFin d p σ K L X Y Φ -
    multilayerLossFin d p σ K L X Y Θ - z) (hdLoss_eq_inner (Φ - Θ))

/-- The Frobenius-product gradient `gradient (multilayerLossFin d p σ K L X Y) Θ` equals
`multilayerGradFin d p σ K L X Y Θ` whenever every activation `σ k` (`k < K`) is
differentiable. -/
theorem gradient_multilayerLossFin (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} (K : ℕ) (hσ : ∀ k < K, Differentiable ℝ (σ k))
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTupleFin d K) :
    gradient (multilayerLossFin d p σ K L X Y) Θ = multilayerGradFin d p σ K L X Y Θ :=
  (hasGradientAt_multilayerLossFin d p K hσ L X Y Θ).gradient

/-- Directional derivative of `multilayerLoss d p σ K L X Y` at `Θ` along any perturbation `H`
equals the product Frobenius inner product `paramFrobInner K (multilayerGrad d p σ K L X Y Θ) H`
whenever every activation `σ k` (`k < K`) is differentiable. -/
theorem hasDerivAt_multilayerLoss (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    {σ : ℕ → ℝ → ℝ} (K : ℕ) (hσ : ∀ k < K, Differentiable ℝ (σ k))
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ H : ParamTuple d) :
    HasDerivAt (fun t : ℝ ↦ multilayerLoss d p σ K L X Y (Θ + t • H))
      (paramFrobInner K (multilayerGrad d p σ K L X Y Θ) H) 0 := by
  let Θf : ParamTupleFin d K := paramTupleToFin K Θ
  let Hf : ParamTupleFin d K := paramTupleToFin K H
  have hfun : (fun t : ℝ ↦ multilayerLoss d p σ K L X Y (Θ + t • H)) =
      fun t : ℝ ↦ multilayerLossFin d p σ K L X Y (Θf + t • Hf) := by
    funext t
    simp only [multilayerLossFin_def, multilayerLoss_def, gnnFinal_def]
    rw [gnnHidden_congr_lt d p σ L X (Θ := Θ + t • H)
      (Φ := paramTupleOfFin (Θf + t • Hf)) fun j hj ↦ ?_]
    simp [Θf, Hf, paramTupleOfFin_of_lt _ hj]
  rw [hfun]
  have hgrad := hasGradientAt_multilayerLossFin d p K hσ L X Y Θf
  have hcomp : HasDerivAt (fun t : ℝ ↦ multilayerLossFin d p σ K L X Y (Θf + t • Hf))
      (inner ℝ (multilayerGradFin d p σ K L X Y Θf) Hf) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 := hasGradientAt_iff_isLittleO.mp hgrad
    have ht : @Filter.Tendsto ℝ (ParamTupleFin d K) (fun t : ℝ ↦ Θf + t • Hf) (nhds 0)
        (@nhds (ParamTupleFin d K) PseudoMetricSpace.toUniformSpace.toTopologicalSpace Θf) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      refine Metric.eventually_nhds_iff.mpr ⟨ε / (‖Hf‖ + 1), by positivity, fun {t} ht' ↦ ?_⟩
      simp only [Real.dist_eq, sub_zero] at ht'
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |t| * ‖Hf‖
          ≤ (ε / (‖Hf‖ + 1)) * ‖Hf‖ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg Hf]
    have hcomp0 := h1.comp_tendsto ht
    have hcomp1 : (fun x : ℝ ↦
        multilayerLossFin d p σ K L X Y (Θf + (0 + x) • Hf) -
          multilayerLossFin d p σ K L X Y (Θf + (0 : ℝ) • Hf) -
          x • inner ℝ (multilayerGradFin d p σ K L X Y Θf) Hf) =o[nhds 0]
        fun x : ℝ ↦ x • Hf := by
      refine Asymptotics.IsLittleO.congr' hcomp0 (Filter.Eventually.of_forall fun x ↦ ?_)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · simp only [Function.comp_apply, zero_add, zero_smul, add_zero, add_sub_cancel_left,
          smul_eq_mul]
        have hinner_smul : inner ℝ (multilayerGradFin d p σ K L X Y Θf) (x • Hf) =
            x * inner ℝ (multilayerGradFin d p σ K L X Y Θf) Hf := by
          rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PiLp.smul_apply, ← frobInner_def, ← frobInner_def, frobInner_eq_sum,
            frobInner_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change multilayerGradFin d p σ K L X Y Θf k i j * (x * Hf k i j) =
            x * (multilayerGradFin d p σ K L X Y Θf k i j * Hf k i j)
          ring
        rw [hinner_smul]
      · simp only [Function.comp_apply, add_sub_cancel_left]
    have hO : (fun x : ℝ ↦ x • Hf) =O[nhds 0] fun x : ℝ ↦ x := by
      refine Asymptotics.IsBigO.of_bound ‖Hf‖ (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact hcomp1.trans_isBigO hO
  have hgrad_congr : ∀ k < K,
      multilayerGrad d p σ K L X Y (paramTupleOfFin Θf) k =
        multilayerGrad d p σ K L X Y Θ k := by
    have hdelta : ∀ k ≤ K,
        gnnBackpropDelta d p σ (paramTupleOfFin Θf) K L X Y k =
          gnnBackpropDelta d p σ Θ K L X Y k := by
      intro k hk
      have hrec : ∀ m ≤ K,
          gnnBackpropDelta d p σ (paramTupleOfFin Θf) K L X Y (K - m) =
            gnnBackpropDelta d p σ Θ K L X Y (K - m) := by
        intro m
        induction m with
        | zero =>
          intro _
          simp only [Nat.sub_zero, gnnBackpropDelta_self, gnnFinal_def]
          congr 1
          exact gnnHidden_congr_lt d p σ L X fun j hj ↦ by simp [Θf, paramTupleOfFin_of_lt _ hj]
        | succ m ih =>
          intro hm
          set k' := K - (m + 1)
          have hk'_lt : k' < K := by omega
          have hk'_succ : k' + 1 = K - m := by omega
          have hih : gnnBackpropDelta d p σ (paramTupleOfFin Θf) K L X Y (k' + 1) =
              gnnBackpropDelta d p σ Θ K L X Y (k' + 1) := by
            rw [hk'_succ]
            exact ih (Nat.le_of_succ_le hm)
          rw [gnnBackpropDelta_of_lt _ _ _ _ _ _ _ _ hk'_lt,
            gnnBackpropDelta_of_lt _ _ _ _ _ _ _ _ hk'_lt, hih]
          congr 2
          · congr 2
            simp only [gnnPreactivation_def]
            have hH : gnnHidden d p σ (paramTupleOfFin Θf) L X k' =
                gnnHidden d p σ Θ L X k' :=
              gnnHidden_congr_lt d p σ L X fun j hj ↦ by
                simp [Θf, paramTupleOfFin_of_lt _ (hj.trans hk'_lt)]
            have hW : paramTupleOfFin Θf k' = Θ k' :=
              (paramTupleOfFin_of_lt Θf hk'_lt).trans (paramTupleToFin_apply K Θ ⟨k', hk'_lt⟩)
            rw [hH, hW]
          · exact congrArg Matrix.transpose
              ((paramTupleOfFin_of_lt Θf hk'_lt).trans (paramTupleToFin_apply K Θ ⟨k', hk'_lt⟩))
      have hkm : K - (K - k) = k := Nat.sub_sub_self hk
      have hres := hrec (K - k) (Nat.sub_le K k)
      revert hk
      rw [← hkm]
      intro _
      exact hres
    intro k hk
    rw [multilayerGrad_apply_of_lt _ _ _ _ _ _ _ _ hk,
      multilayerGrad_apply_of_lt _ _ _ _ _ _ _ _ hk, hdelta (k + 1) hk]
    congr 2
    · congr 1
      exact gnnHidden_congr_lt d p σ L X fun j hj ↦ by
        simp [Θf, paramTupleOfFin_of_lt _ (hj.trans hk)]
    · congr 1
      simp only [gnnPreactivation_def]
      have hH : gnnHidden d p σ (paramTupleOfFin Θf) L X k =
          gnnHidden d p σ Θ L X k :=
        gnnHidden_congr_lt d p σ L X fun j hj ↦ by
          simp [Θf, paramTupleOfFin_of_lt _ (hj.trans hk)]
      have hW : paramTupleOfFin Θf k = Θ k :=
        (paramTupleOfFin_of_lt Θf hk).trans (paramTupleToFin_apply K Θ ⟨k, hk⟩)
      rw [hH, hW]
  have hinner_eq : inner ℝ (multilayerGradFin d p σ K L X Y Θf) Hf =
      paramFrobInner K (multilayerGrad d p σ K L X Y Θ) H := by
    rw [PiLp.inner_apply, paramFrobInner_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← frobInner_def, multilayerGradFin_def, paramTupleToFin_apply, hgrad_congr k.1 k.2]
    exact congrArg (frobInner (multilayerGrad d p σ K L X Y Θ k.1))
      (paramTupleToFin_apply K H k)
  exact hcomp.congr_deriv hinner_eq

end FrobeniusScope

end MultilayerCalculus

end Papers.arxiv_2605_01136
