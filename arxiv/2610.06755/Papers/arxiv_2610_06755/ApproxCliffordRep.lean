module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06755.CliffordRelations
public import Papers.arxiv_2610_06755.CliffordGroupRep

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Approximate Clifford Group Representations for the Grothendieck Game

This module formalizes the approximate representations
$f_A^Q, f_B^Q : C_n \to \mathrm{U}(\mathcal{H})$ of the finite Clifford group constructed from
an orthonormal basis $Q \in \mathrm{O}(n)$ and Lemma 5.6 from
Section 5.2 of Kulpe, Malavolta, Schmidt, and Walter, *The Grothendieck Game and Self-Testing
Continuous Groups* (`arXiv:2610.06755v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_06755.approxCliffordA`, `Papers.arxiv_2610_06755.approxCliffordB`:
  the unitary-valued maps $f_A^Q, f_B^Q : C_n \to \mathrm{U}(\mathcal{H})$ defined on normal forms.
* `Papers.arxiv_2610_06755.approxCliffordA_mem_unitaryGroup`,
  `Papers.arxiv_2610_06755.approxCliffordB_mem_unitaryGroup`,
  `Papers.arxiv_2610_06755.approxCliffordA_mul_cliffordJ`,
  `Papers.arxiv_2610_06755.approxCliffordB_mul_cliffordJ`,
  `Papers.arxiv_2610_06755.approxCliffordA_cliffordGen`,
  `Papers.arxiv_2610_06755.approxCliffordB_cliffordGen`.
* `Papers.arxiv_2610_06755.integrable_approxClifford_gen_defect`:
  Haar integrability of the Clifford-group-averaged generator defect over $Q \in \mathrm{O}(n)$.
* `Papers.arxiv_2610_06755.approx_mul_generator_bound`:
  averaged approximate multiplicativity bound $4656 n \varepsilon$ on generators.

## Source correspondence

* `self-testing.tex`:
  - Lines 245–250: `approxCliffordA`, `approxCliffordB`.
  - Lines 289–337: `approx_mul_generator_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace Kronecker ComplexOrder

namespace Papers.arxiv_2610_06755

attribute [local instance] ClassicalStrategy.isProb
private abbrev EucC (ι : Type*) := EuclideanSpace ℂ ι
private abbrev OrthG (n : ℕ) := orthogonalGroup (Fin n) ℝ
private abbrev Mat (d : Type*) := Matrix d d ℂ
private abbrev CG (n : ℕ) := CliffordGroupFin n
private abbrev Sph (n : ℕ) := Sphere n
private noncomputable abbrev haarO (n : ℕ) := TauCeti.haarProb (OrthG n)
private noncomputable abbrev σM (n : ℕ) := sigmaMeasure n

section PrivateHelpers

private lemma isoU {d : Type*} [Fintype d] [DecidableEq d] {U : Mat d}
    (h : U ∈ unitaryGroup d ℂ) : IsComplexIsometry U := isComplexIsometry_of_mem_unitaryGroup h

private lemma u_conjT {d : Type*} [Fintype d] [DecidableEq d] {U : Mat d}
    (h : U ∈ unitaryGroup d ℂ) : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h

private lemma neg_mem_u {d : Type*} [Fintype d] [DecidableEq d] {U : Mat d} :
    (-U) ∈ unitaryGroup d ℂ ↔ U ∈ unitaryGroup d ℂ := by simp [mem_unitaryGroup_iff]

private lemma herm_sq_u {d : Type*} [Fintype d] [DecidableEq d] {M : Mat d}
    (hH : M.IsHermitian) (hsq : M * M = 1) : M ∈ unitaryGroup d ℂ :=
  ((mem_unitaryGroup_and_sq_eq_one_iff_isHermitian_and_sq_eq_one _).mpr ⟨hH, hsq⟩).1

private lemma sAu {X Y dA dB : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (S : QuantumStrategy X Y dA dB) (x : X) :
    S.A x ∈ unitaryGroup dA ℂ := herm_sq_u (S.isHermitian_A x) (S.sq_A x)

private lemma sBu {X Y dA dB : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (S : QuantumStrategy X Y dA dB) (y : Y) :
    S.B y ∈ unitaryGroup dB ℂ := herm_sq_u (S.isHermitian_B y) (S.sq_B y)

private lemma u_kron {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    {U : Mat d₁} {V : Mat d₂} (hU : U ∈ unitaryGroup d₁ ℂ) (hV : V ∈ unitaryGroup d₂ ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (d₁ × d₂) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    u_conjT hU, u_conjT hV, one_kronecker_one]

private lemma iso_kl {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    {U : Mat d₁} (hU : U ∈ unitaryGroup d₁ ℂ) : IsComplexIsometry (U ⊗ₖ (1 : Mat d₂)) :=
  isComplexIsometry_kronecker (isoU hU) isComplexIsometry_one

private lemma iso_kr {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    {U : Mat d₂} (hU : U ∈ unitaryGroup d₂ ℂ) : IsComplexIsometry ((1 : Mat d₁) ⊗ₖ U) :=
  isComplexIsometry_kronecker isComplexIsometry_one (isoU hU)

private lemma sub_kron' {l m p q : Type*} (A₁ A₂ : Matrix l m ℂ) (B : Matrix p q ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by ext; simp [sub_mul]

private lemma kron_sub' {l m p q : Type*} (A : Matrix l m ℂ) (B₁ B₂ : Matrix p q ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by ext; simp [mul_sub]

private lemma eLin_mul' {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₂]
    [DecidableEq ι₃] (M : Matrix ι₁ ι₂ ℂ) (N : Matrix ι₂ ι₃ ℂ) (v : EucC ι₃) :
    toEuclideanLin (M * N) v = toEuclideanLin M (toEuclideanLin N v) := by
  ext j; simp [toLpLin_apply, mulVec_mulVec]

private lemma eLin_smul' {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] (c : ℂ)
    (M : Matrix ι₁ ι₂ ℂ) (v : EucC ι₂) : toEuclideanLin (c • M) v = c • toEuclideanLin M v := by
  ext j; simp [toLpLin_apply, mulVec, dotProduct, Finset.mul_sum]

private lemma norm_eLin_isom' {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    {W : Matrix ι₂ ι₁ ℂ} (hW : IsComplexIsometry W) (v : EucC ι₁) :
    ‖toEuclideanLin W v‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  have hi : ⟪toEuclideanLin W v, toEuclideanLin W v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm, dotProduct_comm v.ofLp]
    simp [toLpLin_apply, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
      isComplexIsometry_iff.mp hW]
  exact_mod_cast (by simpa using hi : (‖toEuclideanLin W v‖ : ℂ) ^ 2 = (‖v‖ : ℂ) ^ 2)

private lemma norm_sub_sq_le' {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  linarith [norm_sub_sq (𝕜 := ℂ) x y, norm_add_sq (𝕜 := ℂ) x y, sq_nonneg ‖x + y‖]

private lemma ss_isom_eq_one {dH dK : Type*} [Fintype dH] [DecidableEq dH] [Fintype dK]
    {ρ : Mat dH} (hρ : IsDensityMatrix ρ) {W : Matrix dK dH ℂ} (hW : IsComplexIsometry W) :
    stateSeminormSq ρ W = 1 := by
  rw [stateSeminormSq_def, isComplexIsometry_iff.mp hW, Matrix.one_mul,
    (isDensityMatrix_iff.mp hρ).2, Complex.one_re]

private lemma ss_sub_isom_le {dH dK : Type*} [Fintype dH] [DecidableEq dH] [Fintype dK]
    {ρ : Mat dH} (hρ : IsDensityMatrix ρ) {W₁ W₂ : Matrix dK dH ℂ} (h₁ : IsComplexIsometry W₁)
    (h₂ : IsComplexIsometry W₂) : stateSeminormSq ρ (W₁ - W₂) ≤ 4 := by
  have h := stateSeminormSq_sub_le (isDensityMatrix_iff.mp hρ).1 W₁ W₂
  rw [ss_isom_eq_one hρ h₁, ss_isom_eq_one hρ h₂] at h; linarith

private lemma meas_kron' {Ω m p q r : Type*} [MeasurableSpace Ω] {A : Ω → Matrix m p ℂ}
    {B : Ω → Matrix q r ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω ⊗ₖ B ω) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ hA.eval_matrix.mul hB.eval_matrix

private lemma meas_mat_add' {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] {A B : Ω → Matrix d₁ d₂ ℂ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω ↦ A ω + B ω) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ hA.eval_matrix.add hB.eval_matrix

private lemma meas_mat_sub' {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] {A B : Ω → Matrix d₁ d₂ ℂ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω ↦ A ω - B ω) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ hA.eval_matrix.sub hB.eval_matrix

private lemma meas_mat_mul' {Ω d₁ d₂ d₃ : Type*} [MeasurableSpace Ω] [Fintype d₂]
    {A : Ω → Matrix d₁ d₂ ℂ} {B : Ω → Matrix d₂ d₃ ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω * B ω) := Matrix.measurable_iff.mpr fun i j ↦ by
  simp_rw [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦ (hA.eval_matrix (j := k)).mul (hB.eval_matrix (i := k))

private lemma meas_ss' {Ω dH dK : Type*} [MeasurableSpace Ω] [Fintype dH] [Fintype dK]
    (ρ : Mat dH) {M : Ω → Matrix dK dH ℂ} (hM : Measurable M) :
    Measurable (fun ω ↦ stateSeminormSq ρ (M ω)) := by
  simp_rw [stateSeminormSq_def, Matrix.trace, Matrix.diag_apply]
  have hMH : Measurable (fun ω ↦ (M ω)ᴴ) := Matrix.measurable_iff.mpr fun i j ↦
    Complex.continuous_conj.measurable.comp (hM.eval_matrix (i := j) (j := i))
  exact Complex.continuous_re.measurable.comp <| Finset.measurable_sum _ fun i _ ↦
    (meas_mat_mul' (meas_mat_mul' hMH hM) (measurable_const (a := ρ))).eval_matrix (i := i)

private lemma int_bdd_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))

private lemma int_map_eq' {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} {f : Ω → Ω'} (hf : Measurable f) (hmap : μ.map f = ν) {g : Ω' → ℝ}
    (hg : Integrable g ν) : Integrable (fun ω ↦ g (f ω)) μ ∧ (∫ ω, g (f ω) ∂μ) = ∫ y, g y ∂ν :=
  have hg' : Integrable g (μ.map f) := hmap.symm ▸ hg
  ⟨(integrable_map_measure hg'.aestronglyMeasurable hf.aemeasurable).mp hg',
    (integral_map hf.aemeasurable hg'.aestronglyMeasurable).symm.trans (by rw [hmap])⟩

private lemma integrable_consFun {n : ℕ} (hn : 1 ≤ n) {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sph n) (Sph n) dA dB) :
    Integrable (fun x : Sph n ↦ ‖toEuclideanLin (S.A x ⊗ₖ (1 : Mat dB) -
      (1 : Mat dA) ⊗ₖ S.B x) S.ψ‖ ^ 2) (σM n) := by
  have := isProbabilityMeasure_sigmaMeasure hn
  have hL : Measurable fun x ↦ toEuclideanCLM (𝕜 := ℂ)
      (S.A x ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B x) S.ψ :=
    ((ContinuousLinearMap.apply ℂ _ S.ψ).continuous.comp continuous_toEuclideanCLM).measurable.comp
      (meas_mat_sub' (meas_kron' S.measurable_A measurable_const)
        (meas_kron' measurable_const S.measurable_B))
  refine int_bdd_prob ((continuous_norm.measurable.comp
    (by simpa [toEuclideanCLM_apply] using hL)).pow_const 2) 4 fun x ↦ ?_
  rw [map_sub, LinearMap.sub_apply, ← S.aliceVec_def, ← S.bobVec_def, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖S.aliceVec x - S.bobVec x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [S.norm_aliceVec, S.norm_bobVec]; norm_num)
  nlinarith [norm_nonneg (S.aliceVec x - S.bobVec x)]

private noncomputable def tailProd {d : Type*} [Fintype d] [DecidableEq d] {k : ℕ}
    (M : Fin k → Mat d) (b : Fin k → Bool) : Mat d :=
  (List.ofFn fun j : Fin k ↦ if b j then M j else 1).prod

private lemma tailProd_mem_u {d : Type*} [Fintype d] [DecidableEq d] {k : ℕ}
    {M : Fin k → Mat d} (hM : ∀ j, M j ∈ unitaryGroup d ℂ) (b : Fin k → Bool) :
    tailProd M b ∈ unitaryGroup d ℂ := Submonoid.list_prod_mem _ fun X hX ↦ by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hX; cases b j <;> simp [OneMemClass.one_mem, hM]

end PrivateHelpers

/-! ### 1. Approximate Clifford Group Representations -/

section ApproxClifford

variable {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

private noncomputable def approxCliffordMap {d : Type*} [Fintype d] [DecidableEq d]
    (P : Sph n → Mat d) (Q : OrthG n) (g : CG n) : Mat d :=
  let p := (cliffordNormalFormEquiv n).symm g
  (if p.1 then (-1 : ℂ) else 1) • tailProd (fun i : Fin n ↦ P (orthBasisVec Q i)) p.2

private lemma approxCliffordMap_mem_u {d : Type*} [Fintype d] [DecidableEq d]
    {P : Sph n → Mat d} (hPu : ∀ x, P x ∈ unitaryGroup d ℂ) (Q : OrthG n) (g : CG n) :
    approxCliffordMap P Q g ∈ unitaryGroup d ℂ := by
  have hp := tailProd_mem_u (M := fun i : Fin n ↦ P (orthBasisVec Q i)) (fun _ ↦ hPu _)
    ((cliffordNormalFormEquiv n).symm g).2
  cases h1 : ((cliffordNormalFormEquiv n).symm g).1 <;>
    simpa [approxCliffordMap, h1, mem_unitaryGroup_iff] using hp

private lemma approxCliffordMap_mul_J {d : Type*} [Fintype d] [DecidableEq d]
    (P : Sph n → Mat d) (Q : OrthG n) (g : CG n) :
    approxCliffordMap P Q (g * cliffordJ n) = -approxCliffordMap P Q g := by
  dsimp only [approxCliffordMap]; rw [cliffordNormalFormEquiv_symm_mul_cliffordJ]
  cases ((cliffordNormalFormEquiv n).symm g).1 <;> simp

private lemma list_ofFn_prod_ite_eq_single {M : Type*} [Monoid M] :
    ∀ {k : ℕ} (i : Fin k) (f : Fin k → M),
      (List.ofFn fun j : Fin k ↦ if j = i then f j else 1).prod = f i
  | 0, i, _ => Fin.elim0 i
  | _ + 1, i, f => by
      rw [List.ofFn_succ, List.prod_cons]; cases i using Fin.cases with
      | zero => simp [Fin.succ_ne_zero]
      | succ i' => simpa [(Fin.succ_ne_zero i').symm] using list_ofFn_prod_ite_eq_single i' _

private lemma approxCliffordMap_gen {d : Type*} [Fintype d] [DecidableEq d]
    (P : Sph n → Mat d) (Q : OrthG n) (i : Fin n) :
    approxCliffordMap P Q (cliffordGen n i) = P (orthBasisVec Q i) := by
  dsimp only [approxCliffordMap, tailProd]
  rw [← cliffordNormalFormEquiv_gen n i, Equiv.symm_apply_apply]
  simpa using list_ofFn_prod_ite_eq_single i (fun j ↦ P (orthBasisVec Q j))

private lemma measurable_matrix_list_prod' {α d : Type*} [MeasurableSpace α] [Fintype d]
    [DecidableEq d] : ∀ {k : ℕ} {f : Fin k → α → Mat d},
      (∀ j, Measurable (f j)) → Measurable (fun a ↦ (List.ofFn fun j ↦ f j a).prod)
  | 0, _, _ => by simp [measurable_const]
  | _ + 1, f, hf => by
      simp only [List.ofFn_succ, List.prod_cons]
      exact (hf 0).mul (measurable_matrix_list_prod' (fun j ↦ hf j.succ))

private lemma measurable_approxCliffordMap {d : Type*} [Fintype d] [DecidableEq d]
    {P : Sph n → Mat d} (hP : Measurable P) (g : CG n) :
    Measurable (fun Q : OrthG n ↦ approxCliffordMap P Q g) := by
  have hm : ∀ i : Fin n, Measurable (fun Q : OrthG n ↦
      if ((cliffordNormalFormEquiv n).symm g).2 i then P (orthBasisVec Q i) else 1) := fun i ↦ by
    cases ((cliffordNormalFormEquiv n).symm g).2 i <;>
      [exact measurable_const; exact hP.comp (measurable_orthBasisVec i)]
  refine Matrix.measurable_iff.mpr fun r s ↦ ?_
  simpa only [approxCliffordMap, tailProd, Matrix.smul_apply, smul_eq_mul] using
    ((measurable_matrix_list_prod' hm).eval_matrix (i := r) (j := s)).const_mul
      (if ((cliffordNormalFormEquiv n).symm g).1 then (-1 : ℂ) else 1)

/-- Alice's approximate representation $f_A^Q : C_n \to \mathrm{U}(\mathcal{H}_A)$ along
$Q \in \mathrm{O}(n)$. -/
noncomputable def approxCliffordA (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (g : CliffordGroupFin n) : Matrix dA dA ℂ :=
  approxCliffordMap S.A Q g

/-- Definitional expansion of `approxCliffordA`. -/
theorem approxCliffordA_def (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (g : CliffordGroupFin n) :
    approxCliffordA S Q g = let p := (cliffordNormalFormEquiv n).symm g
      (if p.1 then (-1 : ℂ) else 1) •
        (List.ofFn fun i : Fin n ↦ if p.2 i then S.A (orthBasisVec Q i) else 1).prod := by
  rw [approxCliffordA, approxCliffordMap, tailProd]

/-- Bob's approximate representation $f_B^Q : C_n \to \mathrm{U}(\mathcal{H}_B)$ along
$Q \in \mathrm{O}(n)$. -/
noncomputable def approxCliffordB (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (g : CliffordGroupFin n) : Matrix dB dB ℂ :=
  approxCliffordMap S.B Q g

/-- Definitional expansion of `approxCliffordB`. -/
theorem approxCliffordB_def (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (g : CliffordGroupFin n) :
    approxCliffordB S Q g = let p := (cliffordNormalFormEquiv n).symm g
      (if p.1 then (-1 : ℂ) else 1) •
        (List.ofFn fun i : Fin n ↦ if p.2 i then S.B (orthBasisVec Q i) else 1).prod := by
  rw [approxCliffordB, approxCliffordMap, tailProd]

/-- Evaluation of `approxCliffordA` on normal-form elements of $C_n$. -/
theorem approxCliffordA_cliffordNormalFormEquiv (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (a₀ : Bool) (a : Fin n → Bool) :
    approxCliffordA S Q (cliffordNormalFormEquiv n (a₀, a)) = (if a₀ then (-1 : ℂ) else 1) •
      (List.ofFn fun i : Fin n ↦ if a i then S.A (orthBasisVec Q i) else 1).prod := by
  rw [approxCliffordA_def, Equiv.symm_apply_apply]

/-- Evaluation of `approxCliffordB` on normal-form elements of $C_n$. -/
theorem approxCliffordB_cliffordNormalFormEquiv (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (a₀ : Bool) (a : Fin n → Bool) :
    approxCliffordB S Q (cliffordNormalFormEquiv n (a₀, a)) = (if a₀ then (-1 : ℂ) else 1) •
      (List.ofFn fun i : Fin n ↦ if a i then S.B (orthBasisVec Q i) else 1).prod := by
  rw [approxCliffordB_def, Equiv.symm_apply_apply]

/-- Every matrix value of `approxCliffordA S Q` is unitary. -/
theorem approxCliffordA_mem_unitaryGroup (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (g : CliffordGroupFin n) :
    approxCliffordA S Q g ∈ Matrix.unitaryGroup dA ℂ := approxCliffordMap_mem_u (sAu S) Q g

/-- Every matrix value of `approxCliffordB S Q` is unitary. -/
theorem approxCliffordB_mem_unitaryGroup (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (g : CliffordGroupFin n) :
    approxCliffordB S Q g ∈ Matrix.unitaryGroup dB ℂ := approxCliffordMap_mem_u (sBu S) Q g

/-- Right-multiplying by $J$ negates `approxCliffordA`. -/
@[simp, grind =] theorem approxCliffordA_mul_cliffordJ
    (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) (Q : orthogonalGroup (Fin n) ℝ)
    (g : CliffordGroupFin n) : approxCliffordA S Q (g * cliffordJ n) = -approxCliffordA S Q g :=
  approxCliffordMap_mul_J S.A Q g

/-- Right-multiplying by $J$ negates `approxCliffordB`. -/
@[simp, grind =] theorem approxCliffordB_mul_cliffordJ
    (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) (Q : orthogonalGroup (Fin n) ℝ)
    (g : CliffordGroupFin n) : approxCliffordB S Q (g * cliffordJ n) = -approxCliffordB S Q g :=
  approxCliffordMap_mul_J S.B Q g

/-- Evaluating `approxCliffordA` on $c_i$ yields $A(q_i)$. -/
@[simp, grind =] theorem approxCliffordA_cliffordGen
    (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) (Q : orthogonalGroup (Fin n) ℝ)
    (i : Fin n) : approxCliffordA S Q (cliffordGen n i) = S.A (orthBasisVec Q i) :=
  approxCliffordMap_gen S.A Q i

/-- Evaluating `approxCliffordB` on $c_i$ yields $B(q_i)$. -/
@[simp, grind =] theorem approxCliffordB_cliffordGen
    (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) (Q : orthogonalGroup (Fin n) ℝ)
    (i : Fin n) : approxCliffordB S Q (cliffordGen n i) = S.B (orthBasisVec Q i) :=
  approxCliffordMap_gen S.B Q i

end ApproxClifford

/-! ### 2. Approximate Multiplicativity on Generators -/

section ApproxMulGenerator

private lemma list_ofFn_prod_split {M : Type*} [Monoid M] {n : ℕ} (i : Fin n) (F : Fin n → M) :
    (List.ofFn F).prod = (List.ofFn fun j : Fin i.val ↦ F ⟨j.val, by omega⟩).prod * F i *
      (List.ofFn fun j : Fin (n - 1 - i.val) ↦ F ⟨i.val + 1 + j.val, by omega⟩).prod := by
  have ht : (List.ofFn F).take i.val = List.ofFn fun j : Fin i.val ↦ F ⟨j.val, by omega⟩ :=
    List.ext_getElem (by simp [i.isLt.le]) fun t h _ ↦ by
      have : t < i.val := by rw [List.length_take, List.length_ofFn] at h; omega
      simp [List.getElem_take]
  have hd : (List.ofFn F).drop (i.val + 1) =
      List.ofFn fun j : Fin (n - 1 - i.val) ↦ F ⟨i.val + 1 + j.val, by omega⟩ :=
    List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [List.getElem_drop]
  conv_lhs =>
    rw [show List.ofFn F = (List.ofFn F).take i.val ++ (List.ofFn F)[i.val] ::
        (List.ofFn F).drop (i.val + 1) from by
        rw [← List.drop_eq_getElem_cons (by simp), List.take_append_drop],
      List.prod_append, List.prod_cons, ht, hd]
  rw [List.getElem_ofFn, ← mul_assoc]

private lemma card_filter_gt_eq {n : ℕ} (i : Fin n) (a : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin n ↦ i < j ∧ a j = true).card = (Finset.univ.filter fun
      j : Fin (n - 1 - i.val) ↦ a ⟨i.val + 1 + j.val, by omega⟩ = true).card :=
  Finset.card_bij (fun j hj ↦ ⟨j.val - (i.val + 1), by
      have := (Finset.mem_filter.mp hj).2.1; omega⟩)
    (fun j hj ↦ by
      have h := (Finset.mem_filter.mp hj).2
      simpa [show (⟨i.val + 1 + (j.val - (i.val + 1)), by omega⟩ : Fin n) = j from by
        ext; dsimp; have := h.1; omega] using h.2)
    (fun _ hj₁ _ hj₂ h ↦ by
      have := (Finset.mem_filter.mp hj₁).2.1; have := (Finset.mem_filter.mp hj₂).2.1
      ext; have := congrArg Fin.val h; dsimp at this; omega)
    (fun k hk ↦ ⟨⟨i.val + 1 + k.val, by omega⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨Fin.mk_lt_mk.mpr (by omega), hk⟩, by ext; simp⟩)

private lemma neg_one_pow_card_smul_prod {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {k : ℕ} (R : Fin k → Mat d) (b : Fin k → Bool),
      ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin k ↦ b j = true).card) •
        tailProd R b = tailProd (fun j ↦ -R j) b
  | 0, _, _ => by simp [tailProd]
  | k + 1, R, b => by
      have hc : (Finset.univ.filter fun j : Fin (k + 1) ↦ b j = true).card =
          (if b 0 then 1 else 0) + (Finset.univ.filter fun j : Fin k ↦ b j.succ = true).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      have ih := neg_one_pow_card_smul_prod (fun j ↦ R j.succ) (fun j ↦ b j.succ)
      simp only [tailProd, List.ofFn_succ, List.prod_cons] at ih ⊢
      rw [hc, pow_add, mul_smul, ← mul_smul_comm, ih, ← smul_mul_assoc]; cases b 0 <;> simp

private lemma list_ofFn_prod_kronecker {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] : ∀ {k : ℕ} (A : Fin k → Mat dA) (B : Fin k → Mat dB),
      (List.ofFn fun j : Fin k ↦ A j ⊗ₖ B j).prod = (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod
  | 0, _, _ => by simp
  | _ + 1, A, B => by
      simp only [List.ofFn_succ, List.prod_cons]
      rw [list_ofFn_prod_kronecker (fun j ↦ A j.succ) (fun j ↦ B j.succ), ← mul_kronecker_mul]

private noncomputable def cliffordSplitEquiv (n : ℕ) (i : Fin n) :
    (Bool × (Fin i.val → Bool) × Bool) × (Fin (n - 1 - i.val) → Bool) ≃
      Bool × (Fin n → Bool) where
  toFun p := (p.1.1, fun j ↦ if hj : j.val < i.val then p.1.2.1 ⟨j.val, hj⟩
    else if _ : j.val = i.val then p.1.2.2 else p.2 ⟨j.val - (i.val + 1), by omega⟩)
  invFun q := ((q.1, (fun j ↦ q.2 ⟨j.val, by omega⟩), q.2 i),
    fun j ↦ q.2 ⟨i.val + 1 + j.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨a₀, a_lt, a_i⟩, b⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp))) ?_
    ext j; dsimp; simp [show ¬ i.val + 1 + j.val < i.val by omega,
      show i.val + 1 + j.val ≠ i.val by omega]
  right_inv q := by
    rcases q with ⟨a₀, a⟩; refine Prod.ext rfl (funext fun j ↦ ?_); dsimp
    by_cases hj1 : j.val < i.val; · simp [hj1]
    · by_cases hj2 : j.val = i.val; · obtain rfl : j = i := Fin.ext hj2; simp
      · simp only [hj1, ↓reduceDIte, hj2]; congr 1; ext; dsimp; omega

private lemma avg_cliffordGroupFin_dep_tail {n : ℕ} (i : Fin n)
    (G : (Fin (n - 1 - i.val) → Bool) → ℝ) :
    (Fintype.card (CG n) : ℝ)⁻¹ * ∑ h : CG n, G (fun j ↦
        ((cliffordNormalFormEquiv n).symm h).2 ⟨i.val + 1 + j.val, by omega⟩) =
      (2 ^ (n - 1 - i.val) : ℝ)⁻¹ * ∑ b : Fin (n - 1 - i.val) → Bool, G b := by
  let k := n - 1 - i.val; let e := (cliffordSplitEquiv n i).trans (cliffordNormalFormEquiv n)
  have he_sum : (∑ h : CG n, G fun j : Fin k ↦ ((cliffordNormalFormEquiv n).symm h).2
      ⟨i.val + 1 + j.val, by omega⟩) =
      (Fintype.card (Bool × (Fin i.val → Bool) × Bool) : ℝ) * ∑ b : Fin k → Bool, G b := by
    rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type]
    have hpt (x) (b : Fin k → Bool) : (fun j : Fin k ↦ ((cliffordNormalFormEquiv n).symm
        (e (x, b))).2 ⟨i.val + 1 + j.val, by omega⟩) = b := by
      dsimp only [e, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]; ext j
      dsimp [cliffordSplitEquiv]; simp [show ¬ i.val + 1 + j.val < i.val by omega,
        show i.val + 1 + j.val ≠ i.val by omega]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool]; push_cast; ring
  have hcard : (Fintype.card (CG n) : ℝ) =
      (Fintype.card (Bool × (Fin i.val → Bool) × Bool) : ℝ) * (2 ^ k : ℝ) := by
    rw [Fintype.card_congr e.symm, Fintype.card_prod]; push_cast; simp [k]
  rw [he_sum, hcard]; dsimp only [k]; field_simp

private lemma ss_approxMap_mul_gen {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {P : Sph n → Mat d} (hPH : ∀ x, (P x).IsHermitian) (hPsq : ∀ x, P x * P x = 1)
    (ρ : Mat d) (Q : OrthG n) (a₀ : Bool) (a : Fin n → Bool) (i : Fin n) :
    let h := cliffordNormalFormEquiv n (a₀, a); let k := n - 1 - i.val
    let b : Fin k → Bool := fun j ↦ a ⟨i.val + 1 + j.val, by omega⟩
    let U := tailProd (fun j : Fin k ↦ P (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩)) b
    let sgn : ℂ := (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin k ↦ b j = true).card
    stateSeminormSq ρ (approxCliffordMap P Q h * P (orthBasisVec Q i) -
        approxCliffordMap P Q (h * cliffordGen n i)) =
      stateSeminormSq ρ (U * P (orthBasisVec Q i) - sgn • (P (orthBasisVec Q i) * U)) := by
  intro h k b U sgn; let Pi := P (orthBasisVec Q i)
  have hmem (j : Fin n) := herm_sq_u (hPH (orthBasisVec Q j)) (hPsq (orthBasisVec Q j))
  let L_lt := tailProd (fun j : Fin i.val ↦ P (orthBasisVec Q ⟨j.val, by omega⟩))
    (fun j ↦ a ⟨j.val, by omega⟩)
  let c₀ : ℂ := if a₀ then (-1 : ℂ) else 1
  have hc₀ : IsComplexIsometry (c₀ • L_lt) := by
    have hLu := tailProd_mem_u (M := fun j : Fin i.val ↦ P (orthBasisVec Q ⟨j.val, by omega⟩))
      (fun _ ↦ hmem _) (fun j ↦ a ⟨j.val, by omega⟩)
    rw [isComplexIsometry_iff, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      u_conjT hLu]; cases a₀ <;> simp [c₀]
  have h1 : approxCliffordMap P Q h * Pi = (c₀ • L_lt) * ((if a i then Pi else 1) * U * Pi) := by
    dsimp only [approxCliffordMap, tailProd, h]; rw [Equiv.symm_apply_apply,
      list_ofFn_prod_split i (fun j ↦ if a j then P (orthBasisVec Q j) else 1)]
    simp only [c₀, L_lt, Pi, U, tailProd, b, k, Matrix.smul_mul, Matrix.mul_assoc]
  have h2 : approxCliffordMap P Q (h * cliffordGen n i) =
      (c₀ • L_lt) * (sgn • ((if !a i then Pi else 1) * U)) := by
    dsimp only [approxCliffordMap, tailProd, h]
    rw [cliffordNormalFormEquiv_mul_cliffordGen, Equiv.symm_apply_apply, list_ofFn_prod_split i
      (fun j ↦ if Function.update a i (!a i) j then P (orthBasisVec Q j) else 1)]
    have hlt : (List.ofFn fun j : Fin i.val ↦ if Function.update a i (!a i) ⟨j.val, by omega⟩
        then P (orthBasisVec Q ⟨j.val, by omega⟩) else 1).prod = L_lt := congrArg List.prod <|
      congrArg List.ofFn <| funext fun j ↦ by
        simp [Function.update_of_ne (Fin.ne_of_lt (Fin.mk_lt_mk.mpr j.isLt))]
    have hgt : (List.ofFn fun j : Fin k ↦ if Function.update a i (!a i)
        ⟨i.val + 1 + j.val, by omega⟩ then P (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩)
        else 1).prod = U := congrArg List.prod <| congrArg List.ofFn <| funext fun j ↦ by
      simp [Function.update_of_ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega)) :
        (⟨i.val + 1 + j.val, by omega⟩ : Fin n) ≠ i), b]
    have hcard : (if Bool.xor a₀ (decide (Odd (Finset.univ.filter fun j : Fin n ↦
        i < j ∧ a j = true).card)) then (-1 : ℂ) else 1) = c₀ * sgn := by
      rw [card_filter_gt_eq i a]; dsimp only [sgn]
      rcases Nat.even_or_odd (Finset.univ.filter fun j : Fin k ↦ b j = true).card with he | ho <;>
        [rw [he.neg_one_pow, decide_eq_false (Nat.not_odd_iff_even.mpr he)];
         rw [ho.neg_one_pow, decide_eq_true ho]] <;> cases a₀ <;> simp [c₀]
    rw [hlt, hgt, hcard, Function.update_self, mul_comm c₀ sgn]
    simp only [Pi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm sgn c₀, Matrix.mul_assoc]
  rw [h1, h2, ← Matrix.mul_sub, stateSeminormSq_isometry_mul _ _ hc₀]; cases a i
  · simp [Pi]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Matrix.one_mul]
    rw [show Pi * U * Pi - sgn • U = Pi * (U * Pi - sgn • (Pi * U)) by
      rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc Pi Pi U, hPsq _, Matrix.one_mul,
        Matrix.mul_assoc], stateSeminormSq_isometry_mul _ _ (isoU (hmem i))]

private lemma ss_approxClifford_pt_sum {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sph n) (Sph n) dA dB) (Q : OrthG n)
    (a₀ : Bool) (a : Fin n → Bool) (i : Fin n) :
    let h := cliffordNormalFormEquiv n (a₀, a); let k := n - 1 - i.val
    let b : Fin k → Bool := fun j ↦ a ⟨i.val + 1 + j.val, by omega⟩
    let UA := tailProd (fun j : Fin k ↦ S.A (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩)) b
    let UB := tailProd (fun j : Fin k ↦ S.B (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩)) b
    let sgn : ℂ := (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin k ↦ b j = true).card
    stateSeminormSq (reducedStateA S.ψ) (approxCliffordA S Q h * S.A (orthBasisVec Q i) -
          approxCliffordA S Q (h * cliffordGen n i)) +
        stateSeminormSq (reducedStateB S.ψ) (approxCliffordB S Q h * S.B (orthBasisVec Q i) -
          approxCliffordB S Q (h * cliffordGen n i)) ≤
      2 * ‖toEuclideanLin (UA ⊗ₖ UB - sgn • 1) (S.aliceVec (orthBasisVec Q i))‖ ^ 2 +
        2 * ‖toEuclideanLin (UA ⊗ₖ UB - sgn • 1) (S.bobVec (orthBasisVec Q i))‖ ^ 2 +
        4 * ‖toEuclideanLin (UA ⊗ₖ UB - 1) S.ψ‖ ^ 2 := by
  intro h k b UA UB sgn; let Ai := S.A (orthBasisVec Q i); let Bi := S.B (orthBasisVec Q i)
  have hUA := tailProd_mem_u (M := fun j : Fin k ↦
    S.A (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩)) (fun _ ↦ sAu S _) b
  have hUB := tailProd_mem_u (M := fun j : Fin k ↦
    S.B (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩)) (fun _ ↦ sBu S _) b
  have hsgn : ‖sgn‖ = 1 := by simp [sgn]
  have hA : stateSeminormSq (reducedStateA S.ψ) (approxCliffordMap S.A Q h * Ai -
        approxCliffordMap S.A Q (h * cliffordGen n i)) ≤
      2 * ‖toEuclideanLin (UA ⊗ₖ UB - sgn • 1) (S.aliceVec (orthBasisVec Q i))‖ ^ 2 +
        2 * ‖toEuclideanLin (UA ⊗ₖ UB - 1) S.ψ‖ ^ 2 := by
    rw [ss_approxMap_mul_gen S.isHermitian_A S.sq_A _ Q a₀ a i, stateSeminormSq_reducedStateA,
      ← norm_eLin_isom' (iso_kr (d₁ := dA) hUB), ← eLin_mul',
      show ((1 : Mat dA) ⊗ₖ UB) * ((UA * Ai - sgn • (Ai * UA)) ⊗ₖ 1) =
        (UA ⊗ₖ UB - sgn • 1) * (Ai ⊗ₖ (1 : Mat dB)) -
          sgn • ((Ai ⊗ₖ (1 : Mat dB)) * (UA ⊗ₖ UB - 1)) by
        simp only [sub_kron', smul_kronecker, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_sub, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, smul_sub]
        rw [sub_sub_sub_cancel_right],
      map_sub, LinearMap.sub_apply, eLin_mul', eLin_smul', eLin_mul', ← S.aliceVec_def]
    exact (norm_sub_sq_le' _ _).trans_eq <| by
      rw [norm_smul, hsgn, one_mul, norm_eLin_isom' (iso_kl (sAu S _))]
  have hB : stateSeminormSq (reducedStateB S.ψ) (approxCliffordMap S.B Q h * Bi -
        approxCliffordMap S.B Q (h * cliffordGen n i)) ≤
      2 * ‖toEuclideanLin (UA ⊗ₖ UB - sgn • 1) (S.bobVec (orthBasisVec Q i))‖ ^ 2 +
        2 * ‖toEuclideanLin (UA ⊗ₖ UB - 1) S.ψ‖ ^ 2 := by
    rw [ss_approxMap_mul_gen S.isHermitian_B S.sq_B _ Q a₀ a i, stateSeminormSq_reducedStateB,
      ← norm_eLin_isom' (iso_kl (d₂ := dB) hUA), ← eLin_mul',
      show (UA ⊗ₖ (1 : Mat dB)) * ((1 : Mat dA) ⊗ₖ (UB * Bi - sgn • (Bi * UB))) =
        (UA ⊗ₖ UB - sgn • 1) * ((1 : Mat dA) ⊗ₖ Bi) -
          sgn • (((1 : Mat dA) ⊗ₖ Bi) * (UA ⊗ₖ UB - 1)) by
        simp only [kron_sub', kronecker_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_sub, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, smul_sub]
        rw [sub_sub_sub_cancel_right],
      map_sub, LinearMap.sub_apply, eLin_mul', eLin_smul', eLin_mul', ← S.bobVec_def]
    exact (norm_sub_sq_le' _ _).trans_eq <| by
      rw [norm_smul, hsgn, one_mul, norm_eLin_isom' (iso_kr (sBu S _))]
  exact (add_le_add hA hB).trans_eq (by ring)

private lemma neg_kron_sub_one_le {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] {X : Type*} [MeasurableSpace X] (S : QuantumStrategy X X dA dB) (xi xj : X) :
    ‖toEuclideanLin (-(S.A xj ⊗ₖ S.B xj) - 1) (S.aliceVec xi)‖ ^ 2 ≤
        2 * stateSeminormSq (reducedStateA S.ψ) (anticomm (S.A xi) (S.A xj)) +
          2 * ‖toEuclideanLin (S.A xj ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B xj) S.ψ‖ ^ 2 ∧
      ‖toEuclideanLin (-(S.A xj ⊗ₖ S.B xj) - 1) (S.bobVec xi)‖ ^ 2 ≤
        2 * stateSeminormSq (reducedStateB S.ψ) (anticomm (S.B xi) (S.B xj)) +
          2 * ‖toEuclideanLin (S.A xj ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B xj) S.ψ‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [S.aliceVec_def, ← eLin_mul', show (-(S.A xj ⊗ₖ S.B xj) - 1) * (S.A xi ⊗ₖ (1 : Mat dB)) =
        -((1 : Mat dA) ⊗ₖ S.B xj) * (anticomm (S.A xi) (S.A xj) ⊗ₖ (1 : Mat dB) -
          (S.A xi ⊗ₖ (1 : Mat dB)) * (S.A xj ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B xj)) by
        rw [anticomm_comm, anticomm_def]
        simp only [add_kronecker, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.neg_mul,
          ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, S.sq_B xj, sub_neg_eq_add]; abel,
      eLin_mul', norm_eLin_isom' (isoU (neg_mem_u.mpr (u_kron (OneMemClass.one_mem _) (sBu S xj)))),
      map_sub, LinearMap.sub_apply, eLin_mul']
    exact (norm_sub_sq_le' _ _).trans_eq <| by
      rw [stateSeminormSq_reducedStateA, norm_eLin_isom' (iso_kl (sAu S xi))]
  · rw [S.bobVec_def, ← eLin_mul', show (-(S.A xj ⊗ₖ S.B xj) - 1) * ((1 : Mat dA) ⊗ₖ S.B xi) =
        -(S.A xj ⊗ₖ (1 : Mat dB)) * ((1 : Mat dA) ⊗ₖ anticomm (S.B xi) (S.B xj) +
          ((1 : Mat dA) ⊗ₖ S.B xi) * (S.A xj ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B xj)) by
        rw [anticomm_comm, anticomm_def]
        simp only [kronecker_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.neg_mul,
          ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, S.sq_A xj]; abel,
      eLin_mul', norm_eLin_isom' (isoU (neg_mem_u.mpr (u_kron (sAu S xj) (OneMemClass.one_mem _)))),
      map_add, LinearMap.add_apply, eLin_mul',
      ← sub_neg_eq_add (toEuclideanLin ((1 : Mat dA) ⊗ₖ anticomm (S.B xi) (S.B xj)) S.ψ)]
    exact (norm_sub_sq_le' _ _).trans_eq <| by
      rw [norm_neg, stateSeminormSq_reducedStateB, norm_eLin_isom' (iso_kr (sBu S xi))]

private lemma approx_mul_generator_pointwise {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sph n) (Sph n) dA dB)
    (Q : OrthG n) (i : Fin n) :
    (Fintype.card (CG n) : ℝ)⁻¹ * ∑ h : CG n, (stateSeminormSq (reducedStateA S.ψ)
          (approxCliffordA S Q h * S.A (orthBasisVec Q i) -
            approxCliffordA S Q (h * cliffordGen n i)) +
        stateSeminormSq (reducedStateB S.ψ) (approxCliffordB S Q h * S.B (orthBasisVec Q i) -
          approxCliffordB S Q (h * cliffordGen n i))) ≤
      ∑ j : Fin (n - 1 - i.val), (4 * (stateSeminormSq (reducedStateA S.ψ)
            (anticomm (S.A (orthBasisVec Q i))
              (S.A (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩))) +
          stateSeminormSq (reducedStateB S.ψ) (anticomm (S.B (orthBasisVec Q i))
            (S.B (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩)))) +
        12 * ‖toEuclideanLin (S.A (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩) ⊗ₖ
          (1 : Mat dB) - (1 : Mat dA) ⊗ₖ
          S.B (orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩)) S.ψ‖ ^ 2) := by
  let k := n - 1 - i.val; let q (j : Fin k) := orthBasisVec Q ⟨i.val + 1 + j.val, by omega⟩
  let R (j : Fin k) := S.A (q j) ⊗ₖ S.B (q j)
  have hRH (j : Fin k) : (R j).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, (S.isHermitian_A _).eq, (S.isHermitian_B _).eq]
  have hRsq (j : Fin k) : R j * R j = 1 := by
    dsimp only [R]; rw [← mul_kronecker_mul, S.sq_A, S.sq_B, one_kronecker_one]
  let sgn (b : Fin k → Bool) : ℂ :=
    (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin k ↦ b j = true).card
  let G (b : Fin k → Bool) : ℝ :=
    2 * ‖toEuclideanLin (tailProd (fun j ↦ -R j) b - 1) (S.aliceVec (orthBasisVec Q i))‖ ^ 2 +
      2 * ‖toEuclideanLin (tailProd (fun j ↦ -R j) b - 1) (S.bobVec (orthBasisVec Q i))‖ ^ 2 +
      4 * ‖toEuclideanLin (tailProd R b - 1) S.ψ‖ ^ 2
  have hkron (b : Fin k → Bool) :
      tailProd (fun j ↦ S.A (q j)) b ⊗ₖ tailProd (fun j ↦ S.B (q j)) b = tailProd R b := by
    dsimp only [tailProd]; rw [← list_ofFn_prod_kronecker]
    exact congrArg List.prod (List.ext_getElem (by simp) fun t ht _ ↦ by
      simp only [List.length_ofFn, List.getElem_ofFn] at ht ⊢; cases b ⟨t, ht⟩ <;> simp [R])
  have hnorm_sgn (b : Fin k → Bool) (v : EucC (dA × dB)) : ‖toEuclideanLin (tailProd (fun j ↦
      S.A (q j)) b ⊗ₖ tailProd (fun j ↦ S.B (q j)) b - sgn b • 1) v‖ =
      ‖toEuclideanLin (tailProd (fun j ↦ -R j) b - 1) v‖ := by
    have hsgn_sq : sgn b * sgn b = 1 := by
      dsimp only [sgn]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← show sgn b • (tailProd (fun j ↦ S.A (q j)) b ⊗ₖ tailProd (fun j ↦ S.B (q j)) b -
        sgn b • 1) = tailProd (fun j ↦ -R j) b - 1 by
      rw [smul_sub, hkron, neg_one_pow_card_smul_prod R b, smul_smul, hsgn_sq, one_smul],
      eLin_smul', norm_smul, show ‖sgn b‖ = 1 by simp [sgn], one_mul]
  have hnegRH (j : Fin k) : (-R j).IsHermitian := by
    rw [IsHermitian, conjTranspose_neg, (hRH j).eq]
  have hnegRsq (j : Fin k) : (-R j) * (-R j) = 1 := by rw [neg_mul_neg, hRsq j]
  have hleA := unitary_prod_error_le hnegRH hnegRsq (S.norm_aliceVec (orthBasisVec Q i))
  have hleB := unitary_prod_error_le hnegRH hnegRsq (S.norm_bobVec (orthBasisVec Q i))
  have hleψ := unitary_prod_error_le hRH hRsq S.norm_ψ
  have hR_norm (j : Fin k) : ‖toEuclideanLin (R j - 1) S.ψ‖ ^ 2 = ‖toEuclideanLin
      (S.A (q j) ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B (q j)) S.ψ‖ ^ 2 := by
    rw [show R j - 1 = -(S.A (q j) ⊗ₖ (1 : Mat dB)) *
        (S.A (q j) ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B (q j)) by
      simp only [R, Matrix.neg_mul, Matrix.mul_sub, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul, S.sq_A, one_kronecker_one]; abel, eLin_mul',
      norm_eLin_isom' (isoU (neg_mem_u.mpr (u_kron (sAu S (q j)) (OneMemClass.one_mem _))))]
  calc _ ≤ (2 ^ k : ℝ)⁻¹ * ∑ b : Fin k → Bool, G b := by
        rw [← avg_cliffordGroupFin_dep_tail i G]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_) (by positivity)
        obtain ⟨⟨a₀, a⟩, rfl⟩ := (cliffordNormalFormEquiv n).surjective h
        have hpt := ss_approxClifford_pt_sum S Q a₀ a i
        simp only [Equiv.symm_apply_apply] at hpt ⊢
        dsimp only [G]; rwa [← hnorm_sgn _ (S.aliceVec _), ← hnorm_sgn _ (S.bobVec _), ← hkron]
    _ ≤ 2 * (∑ j : Fin k, ‖toEuclideanLin (-R j - 1) (S.aliceVec (orthBasisVec Q i))‖ ^ 2) +
        2 * (∑ j : Fin k, ‖toEuclideanLin (-R j - 1) (S.bobVec (orthBasisVec Q i))‖ ^ 2) +
        4 * (∑ j : Fin k, ‖toEuclideanLin (R j - 1) S.ψ‖ ^ 2) := by
          rw [show (2 ^ k : ℝ)⁻¹ * ∑ b : Fin k → Bool, G b =
            2 * ((2 ^ k : ℝ)⁻¹ * ∑ b, ‖toEuclideanLin (tailProd (fun j ↦ -R j) b - 1)
              (S.aliceVec (orthBasisVec Q i))‖ ^ 2) +
            2 * ((2 ^ k : ℝ)⁻¹ * ∑ b, ‖toEuclideanLin (tailProd (fun j ↦ -R j) b - 1)
              (S.bobVec (orthBasisVec Q i))‖ ^ 2) +
            4 * ((2 ^ k : ℝ)⁻¹ * ∑ b, ‖toEuclideanLin (tailProd R b - 1) S.ψ‖ ^ 2) by
            simp_rw [G, Finset.sum_add_distrib, ← Finset.mul_sum]; ring]
          dsimp only [tailProd] at hleA hleB hleψ ⊢; gcongr
    _ ≤ _ := by
          simp_rw [hR_norm, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ ↦ by
            have h12 := neg_kron_sub_one_le S (orthBasisVec Q i) (q j); linarith [h12.1, h12.2]

/-- Haar integrability over `Q ∈ O(n)` of the Clifford-group-averaged generator-multiplication
defect for `approxCliffordA S Q` and `approxCliffordB S Q` at generator `i`. -/
theorem integrable_approxClifford_gen_defect {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) (i : Fin n) :
    Integrable (fun Q : orthogonalGroup (Fin n) ℝ ↦
      (Fintype.card (CliffordGroupFin n) : ℝ)⁻¹ * ∑ h : CliffordGroupFin n,
        (stateSeminormSq (reducedStateA S.ψ)
            (approxCliffordA S Q h * S.A (orthBasisVec Q i) -
              approxCliffordA S Q (h * cliffordGen n i)) +
          stateSeminormSq (reducedStateB S.ψ)
            (approxCliffordB S Q h * S.B (orthBasisVec Q i) -
              approxCliffordB S Q (h * cliffordGen n i))))
      (TauCeti.haarProb (orthogonalGroup (Fin n) ℝ)) := by
  have hρA := isDensityMatrix_reducedStateA S.norm_ψ
  have hρB := isDensityMatrix_reducedStateB S.norm_ψ
  refine int_bdd_prob (measurable_const.mul (Finset.measurable_sum Finset.univ fun h _ ↦
    (meas_ss' _ (meas_mat_sub' (meas_mat_mul' (measurable_approxCliffordMap S.measurable_A h)
      (S.measurable_A.comp (measurable_orthBasisVec i)))
      (measurable_approxCliffordMap S.measurable_A (h * cliffordGen n i)))).add
    (meas_ss' _ (meas_mat_sub' (meas_mat_mul' (measurable_approxCliffordMap S.measurable_B h)
      (S.measurable_B.comp (measurable_orthBasisVec i)))
      (measurable_approxCliffordMap S.measurable_B (h * cliffordGen n i)))))) 8 fun Q ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ add_nonneg
    (stateSeminormSq_nonneg hρA.1 _) (stateSeminormSq_nonneg hρB.1 _)))]
  have ht (h : CG n) : stateSeminormSq (reducedStateA S.ψ) (approxCliffordA S Q h *
      S.A (orthBasisVec Q i) - approxCliffordA S Q (h * cliffordGen n i)) +
      stateSeminormSq (reducedStateB S.ψ) (approxCliffordB S Q h * S.B (orthBasisVec Q i) -
        approxCliffordB S Q (h * cliffordGen n i)) ≤ 8 :=
    (add_le_add (ss_sub_isom_le hρA (isComplexIsometry_mul (isoU
        (approxCliffordA_mem_unitaryGroup S Q h)) (isoU (sAu S _)))
        (isoU (approxCliffordA_mem_unitaryGroup S Q _)))
      (ss_sub_isom_le hρB (isComplexIsometry_mul (isoU
        (approxCliffordB_mem_unitaryGroup S Q h)) (isoU (sBu S _)))
        (isoU (approxCliffordB_mem_unitaryGroup S Q _)))).trans_eq (by norm_num)
  have hc : (0 : ℝ) < Fintype.card (CG n) := by rw [card_cliffordGroupFin]; positivity
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ht h) (by positivity)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hc.ne'])

private lemma meas_anticomm_pair {n : ℕ} {d : Type*} [Fintype d] {P : Sph n → Mat d}
    (hP : Measurable P) : Measurable (fun p : OrthoPair n ↦ anticomm (P p.1.1) (P p.1.2)) := by
  have hp1 : Measurable (fun p : OrthoPair n ↦ P p.1.1) :=
    hP.comp (continuous_fst.comp (continuous_subtype_val :
      Continuous (Subtype.val : OrthoPair n → Sph n × Sph n))).measurable
  have hp2 : Measurable (fun p : OrthoPair n ↦ P p.1.2) :=
    hP.comp (continuous_snd.comp (continuous_subtype_val :
      Continuous (Subtype.val : OrthoPair n → Sph n × Sph n))).measurable
  simpa only [anticomm_def] using meas_mat_add' (meas_mat_mul' hp1 hp2) (meas_mat_mul' hp2 hp1)

private lemma anticomm_ss_le {d : Type*} [Fintype d] [DecidableEq d] {ρ : Mat d}
    (hρ : IsDensityMatrix ρ) {U₁ U₂ : Mat d} (h₁ : U₁ ∈ unitaryGroup d ℂ)
    (h₂ : U₂ ∈ unitaryGroup d ℂ) : stateSeminormSq ρ (anticomm U₁ U₂) ≤ 4 := by
  rw [anticomm_def, ← sub_neg_eq_add]
  exact ss_sub_isom_le hρ (isoU (Submonoid.mul_mem _ h₁ h₂))
    (isoU (neg_mem_u.mpr (Submonoid.mul_mem _ h₂ h₁)))

/-- **Lemma 5.6**: for $n \ge 2$, $0 \le \varepsilon < 1$, an
$\varepsilon$-optimal quantum strategy $S$ for $G_n$, and any $i \in \mathrm{Fin}\,n$, averaging
over $Q \sim \mathrm{Haar}(\mathrm{O}(n))$ and $h \in C_n$ yields
$\mathbb{E}_{Q, h}[\|f_A^Q(h) A(q_i) - f_A^Q(h c_i)\|_{\rho_A}^2 +
\|f_B^Q(h) B(q_i) - f_B^Q(h c_i)\|_{\rho_B}^2] \le 4656 n \varepsilon$. -/
theorem approx_mul_generator_bound {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε < 1)
    {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (hopt : (grothendieckGame n (by omega)).IsEpsOptimalQuantum ε S) (i : Fin n) :
    (∫ Q : orthogonalGroup (Fin n) ℝ,
      ((Fintype.card (CliffordGroupFin n) : ℝ)⁻¹ *
        ∑ h : CliffordGroupFin n,
          (stateSeminormSq (reducedStateA S.ψ)
              (approxCliffordA S Q h * S.A (orthBasisVec Q i) -
                approxCliffordA S Q (h * cliffordGen n i)) +
            stateSeminormSq (reducedStateB S.ψ)
              (approxCliffordB S Q h * S.B (orthBasisVec Q i) -
                approxCliffordB S Q (h * cliffordGen n i))))
      ∂TauCeti.haarProb (orthogonalGroup (Fin n) ℝ)) ≤ 4656 * (n : ℝ) * ε := by
  let k := n - 1 - i.val; let idx (j : Fin k) : Fin n := ⟨i.val + 1 + j.val, by omega⟩
  have hne (j : Fin k) : i ≠ idx j := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idx] at this; omega
  let pair (Q : OrthG n) (j : Fin k) : OrthoPair n :=
    ⟨(orthBasisVec Q i, orthBasisVec Q (idx j)), by rw [orthBasisVec_inner]; simp [hne j]⟩
  have hρA := isDensityMatrix_reducedStateA S.norm_ψ
  have hρB := isDensityMatrix_reducedStateB S.norm_ψ
  let acFun : OrthoPair n → ℝ := fun p ↦
    stateSeminormSq (reducedStateA S.ψ) (anticomm (S.A p.1.1) (S.A p.1.2)) +
      stateSeminormSq (reducedStateB S.ψ) (anticomm (S.B p.1.1) (S.B p.1.2))
  let consFun : Sph n → ℝ := fun x ↦
    ‖toEuclideanLin (S.A x ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B x) S.ψ‖ ^ 2
  have hac_int : Integrable acFun (orthoPairMeasure n hn) := int_bdd_prob
    ((meas_ss' _ (meas_anticomm_pair S.measurable_A)).add
      (meas_ss' _ (meas_anticomm_pair S.measurable_B))) 8 fun p ↦ by
    rw [abs_of_nonneg (add_nonneg (stateSeminormSq_nonneg hρA.1 _)
      (stateSeminormSq_nonneg hρB.1 _))]
    linarith [anticomm_ss_le hρA (sAu S p.1.1) (sAu S p.1.2),
      anticomm_ss_le hρB (sBu S p.1.1) (sBu S p.1.2)]
  have hterm (j : Fin k) : Integrable (fun Q : OrthG n ↦ 4 * acFun (pair Q j) +
      12 * consFun (orthBasisVec Q (idx j))) (haarO n) ∧
      (∫ Q : OrthG n, 4 * acFun (pair Q j) + 12 * consFun (orthBasisVec Q (idx j)) ∂haarO n) ≤
      4656 * ε := by
    have hp := int_map_eq' ((measurable_orthBasisVec i).prodMk
      (measurable_orthBasisVec (idx j))).subtype_mk (haarProb_map_orthoPair hn (hne j)) hac_int
    have hs := int_map_eq' (measurable_orthBasisVec (idx j))
      (haarProb_map_orthBasisVec (idx j)) (integrable_consFun (by omega) S)
    refine ⟨(hp.1.const_mul 4).add (hs.1.const_mul 12), ?_⟩
    rw [integral_add (hp.1.const_mul 4) (hs.1.const_mul 12), integral_const_mul,
      integral_const_mul, hp.2, hs.2]
    linarith [average_anticommutation_bound hn hopt (S := S),
      average_consistency_bound (by omega) hopt (S := S)]
  calc (∫ Q : OrthG n, _ ∂haarO n)
      ≤ ∫ Q : OrthG n, (∑ j : Fin k, (4 * acFun (pair Q j) +
          12 * consFun (orthBasisVec Q (idx j)))) ∂haarO n :=
        integral_mono (integrable_approxClifford_gen_defect S i)
          (integrable_finsetSum Finset.univ fun j _ ↦ (hterm j).1)
          fun Q ↦ approx_mul_generator_pointwise S Q i
    _ = ∑ j : Fin k, ∫ Q : OrthG n, (4 * acFun (pair Q j) +
          12 * consFun (orthBasisVec Q (idx j))) ∂haarO n :=
        integral_finsetSum Finset.univ fun j _ ↦ (hterm j).1
    _ ≤ ∑ _j : Fin k, (4656 * ε) := Finset.sum_le_sum fun j _ ↦ (hterm j).2
    _ = 4656 * (k : ℝ) * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 4656 * (n : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4656 * k ≤ 4656 * n)) hε0

end ApproxMulGenerator

end Papers.arxiv_2610_06755
