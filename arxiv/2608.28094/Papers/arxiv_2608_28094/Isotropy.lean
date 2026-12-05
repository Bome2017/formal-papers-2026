module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Beretta, Cameron Musco, "A Tight
   Analysis of Khatri-Rao Oblivious Subspace Embeddings", arXiv:2608.28094,
   https://arxiv.org/abs/2608.28094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2608_28094.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Isotropy and Independence of Khatri-Rao Sketch Columns

This module formalizes Section 2.1 (`main.tex:793-825`) of Beretta–Musco (`arXiv:2608.28094`):

* **Lemma 2.1 (`lem: isotropy`, `main.tex:798`)**: `isIsotropicVec_kronecker` and
  `isIsotropicVec_piKronecker` prove that the Kronecker product `g₁ ⊗ ⋯ ⊗ g_d` of mutually
  independent isotropic random vectors is isotropic.
* **Observation 2.2 (`main.tex:822`)**: `iIndepFun_khatriRao_cols` proves that the columns of
  `Φ = A₁ ⊙ ⋯ ⊙ A_d` are mutually independent when the columns of `A₁, ..., A_d` are jointly
  independent, and `isIsotropicVec_khatriRao_col` shows each column is isotropic.
* **Projected second moments (`main.tex:829`, `main.tex:1036`)**:
  `expectedMatrix_proj_outerProd_eq_one` and `integral_norm_sq_proj_eq_card` establish
  `𝔼[(Uᵀ φ)(Uᵀ φ)ᵀ] = I_k` and `𝔼[‖Uᵀ φ‖₂²] = k` for any `U` with orthonormal columns.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_28094

/-- **Two-factor isotropy (`main.tex:805-817`)**: if `g : Ω → α → ℝ` and `h : Ω → β → ℝ` are
independent isotropic random vectors, then their Kronecker product `(i, j) ↦ g_i * h_j` is
isotropic. -/
theorem isIsotropicVec_kronecker {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → α → ℝ} {h : Ω → β → ℝ}
    (hindep : IndepFun g h μ) (hg : IsIsotropicVec g μ) (hh : IsIsotropicVec h μ) :
    IsIsotropicVec (fun ω (p : α × β) ↦ g ω p.1 * h ω p.2) μ := by
  classical
  have hmem : ∀ p : α × β, MemLp (fun ω ↦ g ω p.1 * h ω p.2) 2 μ := by
    intro ⟨i, j⟩
    have hgi := hg.memLp i
    have hhj := hh.memLp j
    have hind_sq : IndepFun (fun ω ↦ (g ω i) ^ 2) (fun ω ↦ (h ω j) ^ 2) μ :=
      hindep.comp ((measurable_pi_apply i).pow_const 2) ((measurable_pi_apply j).pow_const 2)
    have hint_sq : Integrable (fun ω ↦ (g ω i * h ω j) ^ 2) μ := by
      have heq : (fun ω ↦ (g ω i * h ω j) ^ 2) = fun ω ↦ (g ω i) ^ 2 * (h ω j) ^ 2 :=
        funext fun ω ↦ by ring
      rw [heq]
      exact hind_sq.integrable_mul hgi.integrable_sq hhj.integrable_sq
    exact (memLp_two_iff_integrable_sq
      (hgi.aestronglyMeasurable.mul hhj.aestronglyMeasurable)).mpr hint_sq
  refine ⟨hmem, fun ⟨i, j⟩ ↦ ?_, fun ⟨i, j⟩ ⟨i', j'⟩ hne ↦ ?_⟩
  · have hind_prod :
        IndepFun (fun ω ↦ g ω i * g ω i) (fun ω ↦ h ω j * h ω j) μ :=
      hindep.comp ((measurable_pi_apply i).mul (measurable_pi_apply i))
        ((measurable_pi_apply j).mul (measurable_pi_apply j))
    have hfac :
        ∫ ω, (g ω i * h ω j) * (g ω i * h ω j) ∂μ =
          (∫ ω, g ω i * g ω i ∂μ) * (∫ ω, h ω j * h ω j ∂μ) := by
      have heq : (fun ω ↦ (g ω i * h ω j) * (g ω i * h ω j)) =
          fun ω ↦ (g ω i * g ω i) * (h ω j * h ω j) := funext fun ω ↦ by ring
      rw [heq]
      exact hind_prod.integral_fun_mul_eq_mul_integral
        ((hg.memLp i).aestronglyMeasurable.mul (hg.memLp i).aestronglyMeasurable)
        ((hh.memLp j).aestronglyMeasurable.mul (hh.memLp j).aestronglyMeasurable)
    rw [hfac, hg.integral_diag i, hh.integral_diag j, mul_one]
  · have hind_prod :
        IndepFun (fun ω ↦ g ω i * g ω i') (fun ω ↦ h ω j * h ω j') μ :=
      hindep.comp ((measurable_pi_apply i).mul (measurable_pi_apply i'))
        ((measurable_pi_apply j).mul (measurable_pi_apply j'))
    have hfac :
        ∫ ω, (g ω i * h ω j) * (g ω i' * h ω j') ∂μ =
          (∫ ω, g ω i * g ω i' ∂μ) * (∫ ω, h ω j * h ω j' ∂μ) := by
      have heq : (fun ω ↦ (g ω i * h ω j) * (g ω i' * h ω j')) =
          fun ω ↦ (g ω i * g ω i') * (h ω j * h ω j') := funext fun ω ↦ by ring
      rw [heq]
      exact hind_prod.integral_fun_mul_eq_mul_integral
        ((hg.memLp i).aestronglyMeasurable.mul (hg.memLp i').aestronglyMeasurable)
        ((hh.memLp j).aestronglyMeasurable.mul (hh.memLp j').aestronglyMeasurable)
    rw [hfac]
    by_cases hi : i = i'
    · have hj : j ≠ j' := fun hj ↦ hne (Prod.ext hi hj)
      rw [hh.integral_offDiag j j' hj, mul_zero]
    · rw [hg.integral_offDiag i i' hi, zero_mul]

/-- **Lemma 2.1 (`lem: isotropy`, `main.tex:798`)**: if `g₁, ..., g_d` are mutually independent
isotropic random vectors, then their `d`-fold Kronecker product `φ = g₁ ⊗ ⋯ ⊗ g_d` is isotropic.
-/
theorem isIsotropicVec_piKronecker {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    ∀ {d : ℕ} {α : Fin d → Type*} (g : (r : Fin d) → Ω → α r → ℝ),
      (∀ r, Measurable (g r)) →
      iIndepFun g μ →
      (∀ r, IsIsotropicVec (g r) μ) →
      IsIsotropicVec (fun ω ↦ piKroneckerVec (fun r ↦ g r ω)) μ
  | 0, α, g, _, _, _ => by
    refine ⟨fun idx ↦ by simpa [piKroneckerVec_apply] using memLp_const (1 : ℝ),
      fun idx ↦ by simp [piKroneckerVec_apply],
      fun idx idx' hne ↦ absurd (funext fun r ↦ r.elim0) hne⟩
  | d + 1, α, g, hmeas, hindep, hiso => by
    classical
    let gTail : (r : Fin d) → Ω → α r.succ → ℝ := fun r ↦ g r.succ
    have hindepTail : iIndepFun gTail μ :=
      hindep.precomp (Fin.succ_injective d)
    have htail_iso : IsIsotropicVec (fun ω ↦ piKroneckerVec (fun r ↦ gTail r ω)) μ :=
      isIsotropicVec_piKronecker gTail (fun r ↦ hmeas r.succ) hindepTail (fun r ↦ hiso r.succ)
    -- `g 0` and the tail Kronecker product depend on disjoint index sets in `Fin (d + 1)`.
    let s₀ : Finset (Fin (d + 1)) := {0}
    let s₁ : Finset (Fin (d + 1)) := Finset.univ.image Fin.succ
    have hdisj : Disjoint s₀ s₁ := by
      rw [Finset.disjoint_singleton_left]
      simp [s₁]
    have hind_finset :
        IndepFun (fun ω (r : s₀) ↦ g r.1 ω) (fun ω (r : s₁) ↦ g r.1 ω) μ :=
      hindep.indepFun_finset s₀ s₁ hdisj hmeas
    let proj₀ : ((r : s₀) → α r.1 → ℝ) → (α 0 → ℝ) :=
      fun f ↦ f ⟨0, Finset.mem_singleton_self 0⟩
    let proj₁ : ((r : s₁) → α r.1 → ℝ) → (((r : Fin d) → α r.succ) → ℝ) :=
      fun f idx ↦ ∏ r : Fin d, f ⟨r.succ, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ (idx r)
    have hproj₀_meas : Measurable proj₀ := measurable_pi_apply _
    have hproj₁_meas : Measurable proj₁ := by
      refine Measurable.of_eval fun idx ↦ ?_
      refine Finset.measurable_prod _ fun r _ ↦ ?_
      exact (measurable_pi_apply (idx r)).comp (measurable_pi_apply _)
    have hind_split :
        IndepFun (g 0) (fun ω ↦ piKroneckerVec (fun r ↦ gTail r ω)) μ := by
      have hcomp := hind_finset.comp hproj₀_meas hproj₁_meas
      have h1 : proj₀ ∘ (fun ω (r : s₀) ↦ g r.1 ω) = g 0 := rfl
      have h2 : proj₁ ∘ (fun ω (r : s₁) ↦ g r.1 ω) =
          fun ω ↦ piKroneckerVec (fun r ↦ gTail r ω) := by
        funext ω idx
        simp [proj₁, piKroneckerVec_apply, gTail]
      rwa [h1, h2] at hcomp
    have hprod_iso := isIsotropicVec_kronecker hind_split (hiso 0) htail_iso
    -- Reindex from `α 0 × ((r : Fin d) → α r.succ)` to `(r : Fin (d + 1)) → α r`.
    have hreidx (ω : Ω) (idx : (r : Fin (d + 1)) → α r) :
        piKroneckerVec (fun r ↦ g r ω) idx =
          g 0 ω (idx 0) * piKroneckerVec (fun r ↦ gTail r ω) (fun r ↦ idx r.succ) := by
      simp [piKroneckerVec_apply, gTail, Fin.prod_univ_succ]
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_, fun idx idx' hne ↦ ?_⟩
    · simp_rw [hreidx]
      exact hprod_iso.memLp (idx 0, fun r ↦ idx r.succ)
    · simp_rw [hreidx]
      exact hprod_iso.integral_diag (idx 0, fun r ↦ idx r.succ)
    · simp_rw [hreidx]
      have hpne : (idx 0, fun r : Fin d ↦ idx r.succ) ≠ (idx' 0, fun r : Fin d ↦ idx' r.succ) := by
        intro hp
        apply hne
        funext r
        refine Fin.cases ?_ ?_ r
        · exact congrArg Prod.fst hp
        · intro j
          exact congrFun (congrArg Prod.snd hp) j
      exact hprod_iso.integral_offDiag _ _ hpne

/-- **Observation 2.2 (`main.tex:822`)**: when the columns `(A_r)_{*, c}` are jointly independent
across all modes `r : Fin d` and columns `c : κ`, the columns of the Khatri-Rao product
`Φ = A₁ ⊙ ⋯ ⊙ A_d` are mutually independent. -/
theorem iIndepFun_khatriRao_cols {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {α : Fin d → Type*}
    (A : (r : Fin d) → Ω → Matrix (α r) κ ℝ)
    (hmeas : ∀ (r : Fin d) (c : κ), Measurable (fun ω (i : α r) ↦ A r ω i c))
    (hindep : iIndepFun (fun p : Fin d × κ ↦ fun ω (i : α p.1) ↦ A p.1 ω i p.2) μ) :
    iIndepFun (fun c : κ ↦ fun ω ↦ piKroneckerVec (fun r i ↦ A r ω i c)) μ := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let col : κ → Ω → ((r : Fin d) → α r) → ℝ :=
    fun c ω ↦ piKroneckerVec (fun r i ↦ A r ω i c)
  rw [iIndepFun_iff]
  intro S
  induction S using Finset.induction with
  | empty =>
    intro f _
    simp
  | insert c₀ S hc₀ ih =>
    intro f hf
    let T₀ : Finset (Fin d × κ) := Finset.univ.image (fun r : Fin d ↦ (r, c₀))
    let T₁ : Finset (Fin d × κ) := S.biUnion (fun c ↦ Finset.univ.image (fun r : Fin d ↦ (r, c)))
    have hdisj : Disjoint T₀ T₁ := by
      rw [Finset.disjoint_left]
      intro p hp₀ hp₁
      rcases Finset.mem_image.mp hp₀ with ⟨r₀, _, rfl⟩
      rcases Finset.mem_biUnion.mp hp₁ with ⟨c, hcS, hc_mem⟩
      rcases Finset.mem_image.mp hc_mem with ⟨r, _, h⟩
      have : c = c₀ := congrArg Prod.snd h
      exact hc₀ (this ▸ hcS)
    have hind_fs := hindep.indepFun_finset T₀ T₁ hdisj (fun p ↦ hmeas p.1 p.2)
    let mk₀ : ((p : T₀) → α p.1.1 → ℝ) → (((r : Fin d) → α r) → ℝ) :=
      fun g idx ↦ ∏ r : Fin d, g ⟨(r, c₀), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ (idx r)
    let mk₁ : ((p : T₁) → α p.1.1 → ℝ) → ((c : S) → ((r : Fin d) → α r) → ℝ) :=
      fun g c idx ↦ ∏ r : Fin d,
        g ⟨(r, c.1),
          Finset.mem_biUnion.mpr ⟨c.1, c.2, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩⟩
          (idx r)
    have hmk₀_meas : Measurable mk₀ := by
      refine Measurable.of_eval fun idx ↦ Finset.measurable_prod _ fun r _ ↦ ?_
      exact (measurable_pi_apply (idx r)).comp (measurable_pi_apply _)
    have hmk₁_meas : Measurable mk₁ := by
      refine Measurable.of_eval fun c ↦ Measurable.of_eval fun idx ↦
        Finset.measurable_prod _ fun r _ ↦ ?_
      exact (measurable_pi_apply (idx r)).comp (measurable_pi_apply _)
    have hind_pair : IndepFun (col c₀) (fun ω (c : S) ↦ col c.1 ω) μ := by
      have hcomp := hind_fs.comp hmk₀_meas hmk₁_meas
      have h1 : mk₀ ∘ (fun ω (p : T₀) (i : α p.1.1) ↦ A p.1.1 ω i p.1.2) = col c₀ := by
        funext ω idx; simp [mk₀, col, piKroneckerVec_apply]
      have h2 : mk₁ ∘ (fun ω (p : T₁) (i : α p.1.1) ↦ A p.1.1 ω i p.1.2) =
          fun ω (c : S) ↦ col c.1 ω := by
        funext ω c idx; simp [mk₁, col, piKroneckerVec_apply]
      rwa [h1, h2] at hcomp
    have hf₀ : MeasurableSet[MeasurableSpace.comap (col c₀) inferInstance] (f c₀) :=
      hf c₀ (Finset.mem_insert_self c₀ S)
    have hfS : MeasurableSet[MeasurableSpace.comap (fun ω (c : S) ↦ col c.1 ω) inferInstance]
        (⋂ c ∈ S, f c) := by
      have hbi : ⋂ c ∈ S, f c = ⋂ c : S, f c.1 := by ext; simp
      rw [hbi]
      refine MeasurableSet.iInter fun c ↦ ?_
      rcases hf c.1 (Finset.mem_insert_of_mem c.2) with ⟨s, hs, hfc⟩
      exact ⟨(fun g : (c' : S) → ((r : Fin d) → α r) → ℝ ↦ g c) ⁻¹' s,
        measurable_pi_apply c hs, hfc⟩
    rw [Finset.set_biInter_insert, Finset.prod_insert hc₀,
      (Indep_iff _ _ _).mp hind_pair _ _ hf₀ hfS,
      ih (fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))]

/-- Each column `c` of the Khatri-Rao product `Φ = A₁ ⊙ ⋯ ⊙ A_d` is isotropic when the factor
columns are jointly independent and isotropic. -/
theorem isIsotropicVec_khatriRao_col {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {α : Fin d → Type*}
    (A : (r : Fin d) → Ω → Matrix (α r) κ ℝ)
    (hmeas : ∀ (r : Fin d) (c : κ), Measurable (fun ω (i : α r) ↦ A r ω i c))
    (hindep : iIndepFun (fun p : Fin d × κ ↦ fun ω (i : α p.1) ↦ A p.1 ω i p.2) μ)
    (hiso : ∀ (r : Fin d) (c : κ), IsIsotropicVec (fun ω (i : α r) ↦ A r ω i c) μ)
    (c : κ) :
    IsIsotropicVec (fun ω ↦ piKroneckerVec (fun r i ↦ A r ω i c)) μ := by
  have hind_c : iIndepFun (fun r : Fin d ↦ fun ω (i : α r) ↦ A r ω i c) μ :=
    hindep.precomp (fun r₁ r₂ (h : (r₁, c) = (r₂, c)) ↦ congrArg Prod.fst h)
  exact isIsotropicVec_piKronecker (fun r ω i ↦ A r ω i c)
    (fun r ↦ hmeas r c) hind_c (fun r ↦ hiso r c)

/-- If `φ : Ω → ι → ℝ` is isotropic and `U : Matrix ι γ ℝ` has orthonormal columns, then
`Uᵀ *ᵥ φ` is isotropic, so `𝔼[(Uᵀ φ)(Uᵀ φ)ᵀ] = I_γ` (`main.tex:1036`). -/
theorem isIsotropicVec_transpose_mulVec {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq γ] {μ : Measure Ω} {φ : Ω → ι → ℝ} (hφ : IsIsotropicVec φ μ)
    {U : Matrix ι γ ℝ} (hU : HasOrthonormalCols U) :
    IsIsotropicVec (fun ω ↦ Uᵀ *ᵥ φ ω) μ := by
  classical
  have hmem : ∀ a : γ, MemLp (fun ω ↦ (Uᵀ *ᵥ φ ω) a) 2 μ := by
    intro a
    have hfun : (fun ω ↦ (Uᵀ *ᵥ φ ω) a) = fun ω ↦ ∑ i : ι, U i a * φ ω i := by
      funext ω
      simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (hφ.memLp i).const_mul (U i a)
  have hcov (a b : γ) : ∫ ω, (Uᵀ *ᵥ φ ω) a * (Uᵀ *ᵥ φ ω) b ∂μ = (Uᵀ * U) a b := by
    have hexpand : (fun ω ↦ (Uᵀ *ᵥ φ ω) a * (Uᵀ *ᵥ φ ω) b) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, (U i a * U j b) * (φ ω i * φ ω j) := by
      funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexpand, integral_finsetSum]
    · calc
        ∑ i : ι, ∫ ω, ∑ j : ι, (U i a * U j b) * (φ ω i * φ ω j) ∂μ
            = ∑ i : ι, ∑ j : ι, (U i a * U j b) * ∫ ω, φ ω i * φ ω j ∂μ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [integral_finsetSum]
              · refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
              · intro j _
                exact (hφ.integrable_mul i j).const_mul _
        _ = ∑ i : ι, U i a * U i b := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [hφ.integral_mul_eq_ite i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]
        _ = (Uᵀ * U) a b := by simp [Matrix.mul_apply]
    · intro i _
      exact integrable_finsetSum _ fun j _ ↦ (hφ.integrable_mul i j).const_mul _
  refine ⟨hmem, fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [hcov a a, hU.transpose_mul_self, Matrix.one_apply_eq]
  · rw [hcov a b, hU.transpose_mul_self, Matrix.one_apply_ne hab]

/-- For an isotropic vector `φ` and an orthonormal-column matrix `U`,
`𝔼[(Uᵀ φ)(Uᵀ φ)ᵀ] = 1` (`main.tex:1036`). -/
theorem expectedMatrix_proj_outerProd_eq_one {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq γ] {μ : Measure Ω} {φ : Ω → ι → ℝ} (hφ : IsIsotropicVec φ μ)
    {U : Matrix ι γ ℝ} (hU : HasOrthonormalCols U) :
    expectedMatrix μ (fun ω ↦ Matrix.vecMulVec (Uᵀ *ᵥ φ ω) (Uᵀ *ᵥ φ ω)) = 1 :=
  (isIsotropicVec_iff_expectedMatrix_eq_one.mp (isIsotropicVec_transpose_mulVec hφ hU)).2

/-- For an isotropic vector `φ` and an orthonormal-column matrix `U`,
`𝔼[‖Uᵀ φ‖₂²] = k` (`main.tex:829`). -/
theorem integral_norm_sq_proj_eq_card {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype γ] [DecidableEq γ] {μ : Measure Ω} {φ : Ω → ι → ℝ} (hφ : IsIsotropicVec φ μ)
    {U : Matrix ι γ ℝ} (hU : HasOrthonormalCols U) :
    ∫ ω, ‖WithLp.toLp 2 (Uᵀ *ᵥ φ ω)‖ ^ 2 ∂μ = Fintype.card γ := by
  have hz := isIsotropicVec_transpose_mulVec hφ hU
  have hfun : (fun ω ↦ ‖WithLp.toLp 2 (Uᵀ *ᵥ φ ω)‖ ^ 2) =
      fun ω ↦ ∑ a : γ, ((Uᵀ *ᵥ φ ω) a) ^ 2 := by
    funext ω
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfun, integral_finsetSum _ fun a _ ↦ (hz.memLp a).integrable_sq]
  simp only [hz.integral_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Papers.arxiv_2608_28094
