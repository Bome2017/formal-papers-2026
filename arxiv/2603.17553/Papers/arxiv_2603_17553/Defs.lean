module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On dynamical
   semigroup for damped driven Jaynes-Cummings equations", arXiv:2603.17553 (v1),
   https://arxiv.org/abs/2603.17553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Papers.arxiv_2603_17553.FockSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Hermitian Hilbert–Schmidt Space, Finite-Rank Core, and Jaynes–Cummings Generator

This module formalizes the real Hilbert space $\mathrm{HS}$ of Hermitian Hilbert–Schmidt operators
on $X = F \mathbin{\widehat{\otimes}} \mathbb{C}^2$ with trace inner product
$\langle \rho_1, \rho_2 \rangle_{\mathrm{HS}} = \mathrm{tr}[\rho_1 \rho_2]$, the matrix entries
$\rho_{n,s;n',s'}$ and Parseval identity, the dense finite-rank Hermitian core $\mathcal{D}$,
two-sided bosonic polynomial actions, Hypotheses **H1–H3** on $A^e$ and $D$ with formal adjoint
$D^\dagger$, concrete dissipation operators $D_1$, $D_1 - c I$, and $D_{\mathrm{sym}}$, the
Jaynes–Cummings Hamiltonian $H = H_0 + p V$, Liouvillian $K\rho = -i[H, \rho]$, generator
$\mathbb{A}\rho = K\rho + \gamma D\rho$, continuous entrywise extension
$[\mathbb{A}\rho]_{n,s;n',s'}$, and generalised solutions. All results rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2603_17553
noncomputable section
open Filter Topology
open scoped InnerProductSpace ENNReal
universe u

private lemma dense_eq_of_eqOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (hs : Dense s) {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ s, f x = g x) : f = g :=
  funext fun x ↦ closure_minimal (fun z hz ↦ h z hz) (isClosed_eq hf hg)
    (hs.closure_eq ▸ Set.mem_univ x)

/-! ### Real Hilbert space `HermitianHS` of Hermitian Hilbert–Schmidt operators -/

/-- Complex Hilbert–Schmidt operator space on `JCStateSpace F`. -/
abbrev ComplexHSOp (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F] : Type u :=
  TauCeti.HilbertSchmidtOp ℂ (JCStateSpace F) (JCStateSpace F)

/-- Real Hilbert space $\mathrm{HS}$ of Hermitian Hilbert–Schmidt operators on `JCStateSpace F`. -/
@[ext] structure HermitianHS (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    Type u where
  /-- Underlying complex Hilbert–Schmidt operator on `JCStateSpace F`. -/
  toHilbertSchmidtOp : ComplexHSOp F
  /-- Self-adjointness of the underlying bounded linear operator. -/
  isSelfAdjoint : IsSelfAdjoint toHilbertSchmidtOp.toContinuousLinearMap

section HermitianHS
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Underlying bounded linear operator on `JCStateSpace F` of `ρ : HermitianHS F`. -/
def HermitianHS.toCLM (ρ : HermitianHS F) : JCStateSpace F →L[ℂ] JCStateSpace F :=
  ρ.toHilbertSchmidtOp.toContinuousLinearMap
theorem HermitianHS.toCLM_def (ρ : HermitianHS F) :
    ρ.toCLM = ρ.toHilbertSchmidtOp.toContinuousLinearMap := by rfl
@[simp] theorem HermitianHS.isSelfAdjoint_toCLM (ρ : HermitianHS F) : IsSelfAdjoint ρ.toCLM := by
  exact ρ.isSelfAdjoint
@[simp, grind =] theorem HermitianHS.adjoint_toCLM (ρ : HermitianHS F) :
    ContinuousLinearMap.adjoint ρ.toCLM = ρ.toCLM := isSelfAdjoint_iff.mp ρ.isSelfAdjoint_toCLM
theorem HermitianHS.isHilbertSchmidt_toCLM (ρ : HermitianHS F) : ρ.toCLM.IsHilbertSchmidt := by
  exact ρ.toHilbertSchmidtOp.isHilbertSchmidt_toContinuousLinearMap
theorem HermitianHS.ext_toCLM {ρ₁ ρ₂ : HermitianHS F} (h : ρ₁.toCLM = ρ₂.toCLM) : ρ₁ = ρ₂ := by
  rw [HermitianHS.toCLM_def, HermitianHS.toCLM_def] at h
  exact HermitianHS.ext (TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_inj.mp h)
theorem HermitianHS.inner_toCLM_left (ρ : HermitianHS F) (x y : JCStateSpace F) :
    ⟪ρ.toCLM x, y⟫_ℂ = ⟪x, ρ.toCLM y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ρ.adjoint_toCLM]
instance instZeroHermitianHS : Zero (HermitianHS F) where zero := ⟨0, by simp [IsSelfAdjoint]⟩
instance instAddHermitianHS : Add (HermitianHS F) where
  add ρ₁ ρ₂ := ⟨ρ₁.toHilbertSchmidtOp + ρ₂.toHilbertSchmidtOp, by
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
    exact ρ₁.isSelfAdjoint.add ρ₂.isSelfAdjoint⟩
instance instNegHermitianHS : Neg (HermitianHS F) where
  neg ρ := ⟨-ρ.toHilbertSchmidtOp, by
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_neg]; exact ρ.isSelfAdjoint.neg⟩
instance instSubHermitianHS : Sub (HermitianHS F) where
  sub ρ₁ ρ₂ := ⟨ρ₁.toHilbertSchmidtOp - ρ₂.toHilbertSchmidtOp, by
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub]
    exact ρ₁.isSelfAdjoint.sub ρ₂.isSelfAdjoint⟩
instance instSMulRealHermitianHS : SMul ℝ (HermitianHS F) where
  smul r ρ := ⟨(r : ℂ) • ρ.toHilbertSchmidtOp, by
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, IsSelfAdjoint, star_smul,
      RCLike.star_def, Complex.conj_ofReal, ρ.isSelfAdjoint.star_eq]⟩
instance instSMulNatHermitianHS : SMul ℕ (HermitianHS F) where
  smul n ρ := ⟨n • ρ.toHilbertSchmidtOp, by
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, IsSelfAdjoint, star_nsmul,
      ρ.isSelfAdjoint.star_eq]⟩
instance instSMulIntHermitianHS : SMul ℤ (HermitianHS F) where
  smul z ρ := ⟨z • ρ.toHilbertSchmidtOp, by
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, IsSelfAdjoint, star_zsmul,
      ρ.isSelfAdjoint.star_eq]⟩
@[simp, grind =] theorem HermitianHS.toHilbertSchmidtOp_zero :
    (0 : HermitianHS F).toHilbertSchmidtOp = 0 := by rfl
@[simp, grind =] theorem HermitianHS.toHilbertSchmidtOp_add (ρ₁ ρ₂ : HermitianHS F) :
    (ρ₁ + ρ₂).toHilbertSchmidtOp = ρ₁.toHilbertSchmidtOp + ρ₂.toHilbertSchmidtOp := by rfl
@[simp, grind =] theorem HermitianHS.toHilbertSchmidtOp_neg (ρ : HermitianHS F) :
    (-ρ).toHilbertSchmidtOp = -ρ.toHilbertSchmidtOp := by rfl
@[simp, grind =] theorem HermitianHS.toHilbertSchmidtOp_sub (ρ₁ ρ₂ : HermitianHS F) :
    (ρ₁ - ρ₂).toHilbertSchmidtOp = ρ₁.toHilbertSchmidtOp - ρ₂.toHilbertSchmidtOp := by rfl
@[simp, grind =] theorem HermitianHS.toHilbertSchmidtOp_smul (r : ℝ) (ρ : HermitianHS F) :
    (r • ρ).toHilbertSchmidtOp = (r : ℂ) • ρ.toHilbertSchmidtOp := by rfl
@[simp, grind =] theorem HermitianHS.toCLM_zero : (0 : HermitianHS F).toCLM = 0 := by
  simp [HermitianHS.toCLM_def]
@[simp, grind =] theorem HermitianHS.toCLM_add (ρ₁ ρ₂ : HermitianHS F) :
    (ρ₁ + ρ₂).toCLM = ρ₁.toCLM + ρ₂.toCLM := by simp [HermitianHS.toCLM_def]
@[simp, grind =] theorem HermitianHS.toCLM_neg (ρ : HermitianHS F) :
    (-ρ).toCLM = -ρ.toCLM := by simp [HermitianHS.toCLM_def]
@[simp, grind =] theorem HermitianHS.toCLM_sub (ρ₁ ρ₂ : HermitianHS F) :
    (ρ₁ - ρ₂).toCLM = ρ₁.toCLM - ρ₂.toCLM := by simp [HermitianHS.toCLM_def]
@[simp, grind =] theorem HermitianHS.toCLM_smul (r : ℝ) (ρ : HermitianHS F) :
    (r • ρ).toCLM = (r : ℂ) • ρ.toCLM := by simp [HermitianHS.toCLM_def]
instance instAddCommGroupHermitianHS : AddCommGroup (HermitianHS F) :=
  Function.Injective.addCommGroup HermitianHS.toHilbertSchmidtOp (fun _ _ ↦ HermitianHS.ext)
    (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)
instance instModuleRealHermitianHS : Module ℝ (HermitianHS F) where
  one_smul _ := HermitianHS.ext (by simp)
  mul_smul _ _ _ := HermitianHS.ext (by simp [mul_smul])
  smul_zero _ := HermitianHS.ext (by simp)
  smul_add _ _ _ := HermitianHS.ext (by simp [smul_add])
  add_smul _ _ _ := HermitianHS.ext (by simp [Complex.ofReal_add, add_smul])
  zero_smul _ := HermitianHS.ext (by simp)
@[simp, grind =] theorem HermitianHS.toHilbertSchmidtOp_sum {ι : Type*} (s : Finset ι)
    (f : ι → HermitianHS F) :
    (∑ i ∈ s, f i).toHilbertSchmidtOp = ∑ i ∈ s, (f i).toHilbertSchmidtOp := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
@[simp, grind =] theorem HermitianHS.toCLM_sum {ι : Type*} (s : Finset ι) (f : ι → HermitianHS F) :
    (∑ i ∈ s, f i).toCLM = ∑ i ∈ s, (f i).toCLM := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
instance instNormHermitianHS : Norm (HermitianHS F) where norm ρ := ‖ρ.toHilbertSchmidtOp‖
instance instMetricSpaceHermitianHS : MetricSpace (HermitianHS F) :=
  MetricSpace.induced HermitianHS.toHilbertSchmidtOp (fun _ _ ↦ HermitianHS.ext) inferInstance
theorem HermitianHS.norm_def (ρ : HermitianHS F) : ‖ρ‖ = ‖ρ.toHilbertSchmidtOp‖ := by rfl
theorem HermitianHS.norm_eq_hilbertSchmidtNorm (ρ : HermitianHS F) :
    ‖ρ‖ = ρ.toCLM.hilbertSchmidtNorm := by
  rw [HermitianHS.norm_def, HermitianHS.toCLM_def]
  exact TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm ρ.toHilbertSchmidtOp
theorem HermitianHS.norm_toCLM_le (ρ : HermitianHS F) : ‖ρ.toCLM‖ ≤ ‖ρ‖ := by
  rw [HermitianHS.norm_def, HermitianHS.toCLM_def]
  exact TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le ρ.toHilbertSchmidtOp
instance instNormedAddCommGroupHermitianHS : NormedAddCommGroup (HermitianHS F) where
  dist_eq ρ₁ ρ₂ := by
    change dist ρ₁.toHilbertSchmidtOp ρ₂.toHilbertSchmidtOp = ‖-ρ₁ + ρ₂‖
    rw [HermitianHS.norm_def, HermitianHS.toHilbertSchmidtOp_add,
      HermitianHS.toHilbertSchmidtOp_neg]
    exact dist_eq_norm_neg_add ρ₁.toHilbertSchmidtOp ρ₂.toHilbertSchmidtOp
instance instInnerRealHermitianHS : Inner ℝ (HermitianHS F) where
  inner ρ₁ ρ₂ := (⟪ρ₁.toHilbertSchmidtOp, ρ₂.toHilbertSchmidtOp⟫_ℂ).re
theorem HermitianHS.inner_def (ρ₁ ρ₂ : HermitianHS F) :
    ⟪ρ₁, ρ₂⟫_ℝ = (⟪ρ₁.toHilbertSchmidtOp, ρ₂.toHilbertSchmidtOp⟫_ℂ).re := by rfl
instance instNormedSpaceRealHermitianHS : NormedSpace ℝ (HermitianHS F) where
  norm_smul_le r ρ := by
    rw [HermitianHS.norm_def, HermitianHS.norm_def, HermitianHS.toHilbertSchmidtOp_smul,
      norm_smul, Complex.norm_real]
instance instInnerProductSpaceRealHermitianHS : InnerProductSpace ℝ (HermitianHS F) where
  norm_sq_eq_re_inner ρ := by
    rw [RCLike.re_to_real, HermitianHS.inner_def, HermitianHS.norm_def,
      norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
  conj_inner_symm ρ₁ ρ₂ := by
    rw [RCLike.conj_to_real, HermitianHS.inner_def, HermitianHS.inner_def,
      ← Complex.conj_re, inner_conj_symm]
  add_left _ _ _ := by simp [HermitianHS.inner_def, inner_add_left]
  smul_left _ _ _ := by
    rw [RCLike.conj_to_real, HermitianHS.inner_def, HermitianHS.inner_def,
      HermitianHS.toHilbertSchmidtOp_smul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
/-- Isometric `ℝ`-linear embedding of `HermitianHS F` into `ComplexHSOp F`. -/
def HermitianHS.toHilbertSchmidtOpLI : HermitianHS F →ₗᵢ[ℝ] ComplexHSOp F where
  toFun := HermitianHS.toHilbertSchmidtOp
  map_add' := HermitianHS.toHilbertSchmidtOp_add
  map_smul' r ρ := by rw [HermitianHS.toHilbertSchmidtOp_smul]; rfl
  norm_map' := HermitianHS.norm_def
@[simp, grind =] theorem HermitianHS.toHilbertSchmidtOpLI_apply (ρ : HermitianHS F) :
    HermitianHS.toHilbertSchmidtOpLI ρ = ρ.toHilbertSchmidtOp := by rfl
instance instCompleteSpaceHermitianHS : CompleteSpace (HermitianHS F) := by
  let L := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge (JCStateSpace F) (JCStateSpace F))
  let e : HermitianHS F →ₗᵢ[ℝ] ComplexHSOp F := HermitianHS.toHilbertSchmidtOpLI
  have hclosed : IsClosed {T : ComplexHSOp F | IsSelfAdjoint T.toContinuousLinearMap} := by
    convert isClosed_eq (ContinuousLinearMap.adjoint.continuous.comp L.continuous) L.continuous
      using 1
    ext T; simp [L, isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  have hrange : Set.range e = {T : ComplexHSOp F | IsSelfAdjoint T.toContinuousLinearMap} := by
    ext T; exact ⟨fun ⟨ρ, hρ⟩ ↦ hρ ▸ ρ.isSelfAdjoint, fun hT ↦ ⟨⟨T, hT⟩, rfl⟩⟩
  rw [completeSpace_iff_isComplete_range e.isometry.isUniformInducing, hrange]
  exact hclosed.isComplete
/-- Composition `ρ₁.toCLM ∘L ρ₂.toCLM` of two Hermitian Hilbert–Schmidt operators is trace-class. -/
theorem comp_mem_traceClass (ρ₁ ρ₂ : HermitianHS F) :
    ρ₁.toCLM ∘L ρ₂.toCLM ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (JCStateSpace F) (JCStateSpace F)).finiteSubmodule :=
  ρ₁.isHilbertSchmidt_toCLM.comp_mem_traceClass ρ₂.isHilbertSchmidt_toCLM
theorem inner_toHilbertSchmidtOp_eq_operatorTrace (ρ₁ ρ₂ : HermitianHS F) :
    ⟪ρ₁.toHilbertSchmidtOp, ρ₂.toHilbertSchmidtOp⟫_ℂ = (ρ₁.toCLM ∘L ρ₂.toCLM).operatorTrace := by
  rw [TauCeti.HilbertSchmidtOp.inner_def, ← ContinuousLinearMap.operatorTrace_adjoint_comp,
    ← HermitianHS.toCLM_def, ← HermitianHS.toCLM_def, ρ₁.adjoint_toCLM]
theorem inner_eq_re_operatorTrace (ρ₁ ρ₂ : HermitianHS F) :
    ⟪ρ₁, ρ₂⟫_ℝ = (ρ₁.toCLM ∘L ρ₂.toCLM).operatorTrace.re := by
  rw [HermitianHS.inner_def, inner_toHilbertSchmidtOp_eq_operatorTrace]
/-- Exact trace inner-product formula
$\mathrm{tr}[\rho_1 \rho_2] = \langle \rho_1, \rho_2 \rangle_{\mathrm{HS}}$ in $\mathbb{C}$. -/
theorem operatorTrace_comp_eq_inner (ρ₁ ρ₂ : HermitianHS F) :
    (ρ₁.toCLM ∘L ρ₂.toCLM).operatorTrace = ((⟪ρ₁, ρ₂⟫_ℝ : ℝ) : ℂ) := by
  have hconj : star (ρ₁.toCLM ∘L ρ₂.toCLM).operatorTrace =
      (ρ₁.toCLM ∘L ρ₂.toCLM).operatorTrace := by
    rw [← ContinuousLinearMap.operatorTrace_adjoint, ContinuousLinearMap.adjoint_comp,
      ρ₁.adjoint_toCLM, ρ₂.adjoint_toCLM]
    exact ρ₂.isHilbertSchmidt_toCLM.operatorTrace_comp_comm ρ₁.isHilbertSchmidt_toCLM
  rw [inner_eq_re_operatorTrace]; exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj)
theorem inner_toHilbertSchmidtOp_eq_inner (ρ₁ ρ₂ : HermitianHS F) :
    ⟪ρ₁.toHilbertSchmidtOp, ρ₂.toHilbertSchmidtOp⟫_ℂ = ((⟪ρ₁, ρ₂⟫_ℝ : ℝ) : ℂ) := by
  rw [inner_toHilbertSchmidtOp_eq_operatorTrace, operatorTrace_comp_eq_inner]
theorem norm_sq_eq_operatorTrace_sq (ρ : HermitianHS F) :
    ((‖ρ‖ ^ 2 : ℝ) : ℂ) = (ρ.toCLM ∘L ρ.toCLM).operatorTrace := by
  rw [operatorTrace_comp_eq_inner, real_inner_self_eq_norm_sq]

/-! ### Matrix entries, ket-bra Hilbert basis, and Parseval identity -/
/-- Continuous `ℝ`-linear functional `ρ ↦ ⟪u, ρ.toCLM v⟫_ℂ` on `HermitianHS F`. -/
def innerKetCLM (u v : JCStateSpace F) : HermitianHS F →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ρ : HermitianHS F ↦ ⟪u, ρ.toCLM v⟫_ℂ
      map_add' := fun ρ₁ ρ₂ ↦ by rw [HermitianHS.toCLM_add, add_apply, inner_add_right]
      map_smul' := fun r ρ ↦ by
        rw [HermitianHS.toCLM_smul, smul_apply, inner_smul_right, RingHom.id_apply]; rfl }
    (‖u‖ * ‖v‖) fun ρ ↦ by
      calc ‖⟪u, ρ.toCLM v⟫_ℂ‖ ≤ ‖u‖ * ‖ρ.toCLM v‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖ρ.toCLM‖ * ‖v‖) := by gcongr; exact ρ.toCLM.le_opNorm v
        _ ≤ ‖u‖ * (‖ρ‖ * ‖v‖) := by gcongr; exact ρ.norm_toCLM_le
        _ = ‖u‖ * ‖v‖ * ‖ρ‖ := by ring
@[simp, grind =] theorem innerKetCLM_apply (u v : JCStateSpace F) (ρ : HermitianHS F) :
    innerKetCLM u v ρ = ⟪u, ρ.toCLM v⟫_ℂ := by rfl
theorem norm_innerKetCLM_le (u v : JCStateSpace F) : ‖innerKetCLM u v‖ ≤ ‖u‖ * ‖v‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg u) (norm_nonneg v)) _
private def hsAdjointAux (T : ComplexHSOp F) : ComplexHSOp F :=
  TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt
    (ContinuousLinearMap.adjoint T.toContinuousLinearMap)
    T.isHilbertSchmidt_toContinuousLinearMap.adjoint
/-- Conjugate-linear isometric adjoint involution on `ComplexHSOp F`. -/
def hsAdjoint : ComplexHSOp F →ₗᵢ⋆[ℂ] ComplexHSOp F where
  toFun := hsAdjointAux
  map_add' S T := TauCeti.OperatorGauge.Carrier.ext
    (ContinuousLinearMap.adjoint.map_add S.toContinuousLinearMap T.toContinuousLinearMap)
  map_smul' c T := TauCeti.OperatorGauge.Carrier.ext
    (ContinuousLinearMap.adjoint.map_smulₛₗ c T.toContinuousLinearMap)
  norm_map' T := by
    change ‖hsAdjointAux T‖ = ‖T‖
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
    exact ContinuousLinearMap.hilbertSchmidtNorm_adjoint T.toContinuousLinearMap
@[simp, grind =] theorem toContinuousLinearMap_hsAdjoint (T : ComplexHSOp F) :
    (hsAdjoint T).toContinuousLinearMap =
      ContinuousLinearMap.adjoint T.toContinuousLinearMap := by rfl
@[simp, grind =] theorem hsAdjoint_hsAdjoint (T : ComplexHSOp F) :
    hsAdjoint (hsAdjoint T) = T := by apply TauCeti.OperatorGauge.Carrier.ext; simp
theorem inner_hsAdjoint_left (S T : ComplexHSOp F) :
    ⟪hsAdjoint S, T⟫_ℂ = ⟪hsAdjoint T, S⟫_ℂ := by
  rw [TauCeti.HilbertSchmidtOp.inner_def, TauCeti.HilbertSchmidtOp.inner_def,
    ← ContinuousLinearMap.operatorTrace_adjoint_comp,
    ← ContinuousLinearMap.operatorTrace_adjoint_comp, toContinuousLinearMap_hsAdjoint,
    toContinuousLinearMap_hsAdjoint, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_adjoint]
  exact S.isHilbertSchmidt_toContinuousLinearMap.operatorTrace_comp_comm
    T.isHilbertSchmidt_toContinuousLinearMap
private def symmetrizeHS (T : ComplexHSOp F) : HermitianHS F where
  toHilbertSchmidtOp := (2⁻¹ : ℂ) • (T + hsAdjoint T)
  isSelfAdjoint := by
    have h2 : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, toContinuousLinearMap_hsAdjoint,
      map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, h2, add_comm]

section KetCore
variable (ket : HilbertBasis ℕ ℂ F)
/-- Continuous `ℝ`-linear functional evaluating $\rho_{n,s;n',s'}$ on `HermitianHS F`. -/
def matrixEntryCLM (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) : HermitianHS F →L[ℝ] ℂ :=
  innerKetCLM (basisKet ket n s) (basisKet ket n' s')
theorem matrixEntryCLM_def (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    matrixEntryCLM ket n s n' s' = innerKetCLM (basisKet ket n s) (basisKet ket n' s') := by rfl
theorem norm_matrixEntryCLM_le (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    ‖matrixEntryCLM ket n s n' s'‖ ≤ 1 := by
  simpa [matrixEntryCLM_def] using norm_innerKetCLM_le (basisKet ket n s) (basisKet ket n' s')
/-- Matrix entry $\rho_{n,s;n',s'} = \langle n, s \mid \rho \mid n', s' \rangle$ of `ρ`. -/
def matrixEntry (ρ : HermitianHS F) (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) : ℂ :=
  matrixEntryCLM ket n s n' s' ρ
theorem matrixEntry_def (ρ : HermitianHS F) (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    matrixEntry ket ρ n s n' s' = matrixEntryCLM ket n s n' s' ρ := by rfl
@[simp, grind =] theorem matrixEntryCLM_apply (ρ : HermitianHS F) (n : ℕ) (s : SpinSign)
    (n' : ℕ) (s' : SpinSign) :
    matrixEntryCLM ket n s n' s' ρ = matrixEntry ket ρ n s n' s' := by rfl
theorem matrixEntry_eq_inner (ρ : HermitianHS F) (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    matrixEntry ket ρ n s n' s' = ⟪basisKet ket n s, ρ.toCLM (basisKet ket n' s')⟫_ℂ := by rfl
theorem norm_matrixEntry_le (ρ : HermitianHS F) (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    ‖matrixEntry ket ρ n s n' s'‖ ≤ ‖ρ‖ := by
  rw [matrixEntry_def]
  exact le_trans ((matrixEntryCLM ket n s n' s').le_opNorm ρ)
    (mul_le_of_le_one_left (norm_nonneg ρ) (norm_matrixEntryCLM_le ket n s n' s'))
@[simp, grind =] theorem matrixEntry_zero (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    matrixEntry ket 0 n s n' s' = 0 := map_zero (matrixEntryCLM ket n s n' s')
@[simp, grind =] theorem matrixEntry_add (ρ₁ ρ₂ : HermitianHS F) (n : ℕ) (s : SpinSign)
    (n' : ℕ) (s' : SpinSign) : matrixEntry ket (ρ₁ + ρ₂) n s n' s' =
      matrixEntry ket ρ₁ n s n' s' + matrixEntry ket ρ₂ n s n' s' :=
  map_add (matrixEntryCLM ket n s n' s') ρ₁ ρ₂
@[simp, grind =] theorem matrixEntry_neg (ρ : HermitianHS F) (n : ℕ) (s : SpinSign)
    (n' : ℕ) (s' : SpinSign) : matrixEntry ket (-ρ) n s n' s' = -matrixEntry ket ρ n s n' s' :=
  map_neg (matrixEntryCLM ket n s n' s') ρ
@[simp, grind =] theorem matrixEntry_sub (ρ₁ ρ₂ : HermitianHS F) (n : ℕ) (s : SpinSign)
    (n' : ℕ) (s' : SpinSign) : matrixEntry ket (ρ₁ - ρ₂) n s n' s' =
      matrixEntry ket ρ₁ n s n' s' - matrixEntry ket ρ₂ n s n' s' :=
  map_sub (matrixEntryCLM ket n s n' s') ρ₁ ρ₂
@[simp, grind =] theorem matrixEntry_smul (r : ℝ) (ρ : HermitianHS F) (n : ℕ) (s : SpinSign)
    (n' : ℕ) (s' : SpinSign) :
    matrixEntry ket (r • ρ) n s n' s' = (r : ℂ) * matrixEntry ket ρ n s n' s' := by
  rw [matrixEntry_def, matrixEntry_def, map_smul]; rfl
@[simp, grind =] theorem matrixEntry_sum {ι : Type*} (s₀ : Finset ι) (f : ι → HermitianHS F)
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    matrixEntry ket (∑ i ∈ s₀, f i) n s n' s' = ∑ i ∈ s₀, matrixEntry ket (f i) n s n' s' :=
  map_sum (matrixEntryCLM ket n s n' s') f s₀
@[simp, grind =] theorem star_matrixEntry (ρ : HermitianHS F) (n : ℕ) (s : SpinSign)
    (n' : ℕ) (s' : SpinSign) :
    starRingEnd ℂ (matrixEntry ket ρ n s n' s') = matrixEntry ket ρ n' s' n s := by
  rw [matrixEntry_eq_inner, matrixEntry_eq_inner, inner_conj_symm, ρ.inner_toCLM_left]
theorem matrixEntry_symm (ρ : HermitianHS F) (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    matrixEntry ket ρ n' s' n s = starRingEnd ℂ (matrixEntry ket ρ n s n' s') :=
  (star_matrixEntry ket ρ n s n' s').symm
theorem eq_zero_of_inner_basisKet_eq_zero {A : JCStateSpace F →L[ℂ] JCStateSpace F}
    (hA : ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
      ⟪basisKet ket n s, A (basisKet ket n' s')⟫_ℂ = 0) : A = 0 := by
  have hcol (q : ℕ × SpinSign) : A (jcHilbertBasis ket q) = 0 :=
    (jcHilbertBasis ket).repr.injective <| lp.ext <| funext fun p ↦ by
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
        jcHilbertBasis_apply, jcHilbertBasis_apply, hA p.1 p.2 q.1 q.2]
  have hker : Submodule.span ℂ (Set.range (jcHilbertBasis ket)) ≤ LinearMap.ker A.toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩; exact LinearMap.mem_ker.mpr (hcol q)
  have hcl := Submodule.topologicalClosure_minimal _ hker A.isClosed_ker
  rw [(jcHilbertBasis ket).dense_span] at hcl
  ext x; exact LinearMap.mem_ker.mp (hcl (Submodule.mem_top (x := x)))
/-- A Hermitian Hilbert–Schmidt operator is uniquely determined by its matrix entries. -/
theorem HermitianHS.ext_matrixEntry {ρ₁ ρ₂ : HermitianHS F}
    (h : ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
      matrixEntry ket ρ₁ n s n' s' = matrixEntry ket ρ₂ n s n' s') : ρ₁ = ρ₂ := by
  apply HermitianHS.ext_toCLM; rw [← sub_eq_zero]
  refine eq_zero_of_inner_basisKet_eq_zero ket fun n s n' s' ↦ ?_
  rw [sub_apply, inner_sub_right, ← matrixEntry_eq_inner, ← matrixEntry_eq_inner,
    h n s n' s', sub_self]
/-- Rank-one ket-bra Hilbert–Schmidt operator $|n, s\rangle\langle n', s'|$. -/
def ketBraOp (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) : ComplexHSOp F :=
  TauCeti.HilbertSchmidtOp.rankOne (basisKet ket n' s') (basisKet ket n s)
theorem ketBraOp_def (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    ketBraOp ket n s n' s' =
      TauCeti.HilbertSchmidtOp.rankOne (basisKet ket n' s') (basisKet ket n s) := by rfl
@[simp, grind =] theorem toContinuousLinearMap_ketBraOp_apply (n : ℕ) (s : SpinSign)
    (n' : ℕ) (s' : SpinSign) (x : JCStateSpace F) :
    (ketBraOp ket n s n' s').toContinuousLinearMap x =
      ⟪basisKet ket n' s', x⟫_ℂ • basisKet ket n s := by
  rw [ketBraOp_def, TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
@[simp, grind =] theorem norm_ketBraOp (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    ‖ketBraOp ket n s n' s'‖ = 1 := by
  rw [ketBraOp_def, TauCeti.HilbertSchmidtOp.norm_rankOne, norm_basisKet, norm_basisKet, mul_one]
@[simp, grind =] theorem inner_ketBraOp (m : ℕ) (r : SpinSign) (m' : ℕ) (r' : SpinSign)
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    ⟪ketBraOp ket m r m' r', ketBraOp ket n s n' s'⟫_ℂ =
      if (m = n ∧ r = s) ∧ (m' = n' ∧ r' = s') then 1 else 0 := by
  rw [ketBraOp_def, ketBraOp_def, TauCeti.HilbertSchmidtOp.inner_rankOne,
    inner_basisKet, inner_basisKet]
  by_cases h1 : m = n ∧ r = s <;> by_cases h2 : m' = n' ∧ r' = s'
  · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; simp
  · simp [h1, h2, show ¬(n' = m' ∧ s' = r') from fun ⟨a, b⟩ ↦ h2 ⟨a.symm, b.symm⟩]
  · simp [h1, h2]
  · simp [h1, h2]
@[grind =] theorem inner_ketBraOp_left (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign)
    (T : ComplexHSOp F) : ⟪ketBraOp ket n s n' s', T⟫_ℂ =
      ⟪basisKet ket n s, T.toContinuousLinearMap (basisKet ket n' s')⟫_ℂ := by
  rw [(ketBraOp ket n s n' s').inner_eq_tsum T (jcHilbertBasis ket), tsum_eq_single (n', s')]
  · rw [jcHilbertBasis_apply, toContinuousLinearMap_ketBraOp_apply, inner_basisKet]; simp
  · intro q hq; rw [jcHilbertBasis_apply, toContinuousLinearMap_ketBraOp_apply, inner_basisKet]
    simp [show ¬(n' = q.1 ∧ s' = q.2) from fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1.symm h2.symm)]
theorem orthonormal_ketBraOp : Orthonormal ℂ (fun q : (ℕ × SpinSign) × (ℕ × SpinSign) ↦
    ketBraOp ket q.1.1 q.1.2 q.2.1 q.2.2) := by
  rw [orthonormal_iff_ite]; intro p q; rw [inner_ketBraOp]; simp [Prod.ext_iff]
/-- Orthonormal Hilbert basis of `ComplexHSOp F` formed by `|n, s⟩⟨n', s'|`. -/
def ketBraHilbertBasis : HilbertBasis ((ℕ × SpinSign) × (ℕ × SpinSign)) ℂ (ComplexHSOp F) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_ketBraOp ket) <| le_antisymm
    (fun T hT ↦ (Submodule.mem_bot ℂ).mpr <| TauCeti.OperatorGauge.Carrier.ext <| by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero]
      refine eq_zero_of_inner_basisKet_eq_zero ket fun n s n' s' ↦ ?_
      rw [← inner_ketBraOp_left]
      simpa [inner_conj_symm] using congrArg (starRingEnd ℂ)
        ((Submodule.mem_orthogonal' _ T).mp hT _
          (Submodule.subset_span ⟨((n, s), (n', s')), rfl⟩))) bot_le
@[simp, grind =] theorem ketBraHilbertBasis_apply (q : (ℕ × SpinSign) × (ℕ × SpinSign)) :
    ketBraHilbertBasis ket q = ketBraOp ket q.1.1 q.1.2 q.2.1 q.2.2 := by
  rw [ketBraHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
theorem summable_matrixEntry_norm_sq (ρ : HermitianHS F) :
    Summable (fun q : (ℕ × SpinSign) × (ℕ × SpinSign) ↦
      ‖matrixEntry ket ρ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2) := by
  simpa [matrixEntry_eq_inner, HermitianHS.toCLM_def, inner_ketBraOp_left] using
    (ketBraHilbertBasis ket).summable_norm_sq_inner ρ.toHilbertSchmidtOp
/-- Parseval identity $\|\rho\|_{\mathrm{HS}}^2 =
\sum_{n=0}^\infty \sum_{n'=0}^\infty \sum_{s,s'} |\rho_{n,s;n',s'}|^2$. -/
theorem norm_sq_eq_tsum_matrixEntry (ρ : HermitianHS F) :
    ‖ρ‖ ^ 2 = ∑' n : ℕ, ∑' n' : ℕ, ∑ s : SpinSign, ∑ s' : SpinSign,
      ‖matrixEntry ket ρ n s n' s'‖ ^ 2 := by
  have hesum : Summable (fun r : (ℕ × ℕ) × (SpinSign × SpinSign) ↦
      ‖matrixEntry ket ρ r.1.1 r.2.1 r.1.2 r.2.2‖ ^ 2) :=
    (Equiv.prodProdProdComm ℕ SpinSign ℕ SpinSign).symm.summable_iff.mpr
      (summable_matrixEntry_norm_sq ket ρ)
  rw [HermitianHS.norm_def, ← (ketBraHilbertBasis ket).tsum_norm_sq_inner ρ.toHilbertSchmidtOp,
    show (∑' q, ‖⟪ketBraHilbertBasis ket q, ρ.toHilbertSchmidtOp⟫_ℂ‖ ^ 2) =
      ∑' q : (ℕ × SpinSign) × (ℕ × SpinSign), ‖matrixEntry ket ρ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2 from
        tsum_congr fun _ ↦ by
          simp [matrixEntry_eq_inner, HermitianHS.toCLM_def, inner_ketBraOp_left],
    ← (Equiv.prodProdProdComm ℕ SpinSign ℕ SpinSign).symm.tsum_eq]
  change (∑' r : (ℕ × ℕ) × (SpinSign × SpinSign),
    ‖matrixEntry ket ρ r.1.1 r.2.1 r.1.2 r.2.2‖ ^ 2) = _
  rw [Summable.tsum_prod hesum]
  have hinner (nn : ℕ × ℕ) :
      (∑' ss : SpinSign × SpinSign, ‖matrixEntry ket ρ nn.1 ss.1 nn.2 ss.2‖ ^ 2) =
        ∑ s : SpinSign, ∑ s' : SpinSign, ‖matrixEntry ket ρ nn.1 s nn.2 s'‖ ^ 2 := by
    rw [tsum_fintype, Fintype.sum_prod_type]
  simp_rw [hinner]; refine Summable.tsum_prod ?_; simp_rw [← hinner]
  exact (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hesum |>.2

/-! ### Finite-rank complex and Hermitian cores and two-sided `BosonPoly` action -/
/-- Complex finite-rank core spanned by all basis ket-bra operators `|n, s⟩⟨n', s'|`. -/
def finiteRankComplexCore : Submodule ℂ (ComplexHSOp F) :=
  Submodule.span ℂ (Set.range fun q : (ℕ × SpinSign) × (ℕ × SpinSign) ↦
    ketBraOp ket q.1.1 q.1.2 q.2.1 q.2.2)
theorem finiteRankComplexCore_def : finiteRankComplexCore ket = Submodule.span ℂ
    (Set.range fun q : (ℕ × SpinSign) × (ℕ × SpinSign) ↦ ketBraOp ket q.1.1 q.1.2 q.2.1 q.2.2) := by
  rfl
theorem ketBraOp_mem_finiteRankComplexCore (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    ketBraOp ket n s n' s' ∈ finiteRankComplexCore ket := by
  exact Submodule.subset_span ⟨((n, s), (n', s')), rfl⟩
/-- Basis ket-bra operator `|n, s⟩⟨n', s'|` as an element of `finiteRankComplexCore ket`. -/
def ketBraOpMem (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) : finiteRankComplexCore ket :=
  ⟨ketBraOp ket n s n' s', ketBraOp_mem_finiteRankComplexCore ket n s n' s'⟩
theorem ketBraOpMem_def (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    ketBraOpMem ket n s n' s' =
      ⟨ketBraOp ket n s n' s', ketBraOp_mem_finiteRankComplexCore ket n s n' s'⟩ := by rfl
@[simp, grind =] theorem coe_ketBraOpMem (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    (ketBraOpMem ket n s n' s' : ComplexHSOp F) = ketBraOp ket n s n' s' := by rfl
theorem dense_finiteRankComplexCore : Dense (finiteRankComplexCore ket : Set (ComplexHSOp F)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, finiteRankComplexCore_def,
    show (Set.range fun q : (ℕ × SpinSign) × (ℕ × SpinSign) ↦ ketBraOp ket q.1.1 q.1.2 q.2.1 q.2.2)
      = Set.range (ketBraHilbertBasis ket) by ext T; simp]
  exact (ketBraHilbertBasis ket).dense_span
private lemma linearIndependent_ketBraOpMem : LinearIndependent ℂ
    (fun q : (ℕ × SpinSign) × (ℕ × SpinSign) ↦ ketBraOpMem ket q.1.1 q.1.2 q.2.1 q.2.2) :=
  LinearIndependent.of_comp (finiteRankComplexCore ket).subtype
    (orthonormal_ketBraOp ket).linearIndependent
private lemma top_le_span_ketBraOpMem : ⊤ ≤ Submodule.span ℂ
    (Set.range fun q : (ℕ × SpinSign) × (ℕ × SpinSign) ↦ ketBraOpMem ket q.1.1 q.1.2 q.2.1 q.2.2) :=
  fun T _ ↦ by
    obtain ⟨S, hS, hST⟩ : (T : ComplexHSOp F) ∈ Submodule.map (finiteRankComplexCore ket).subtype
        (Submodule.span ℂ (Set.range fun q : (ℕ × SpinSign) × (ℕ × SpinSign) ↦
          ketBraOpMem ket q.1.1 q.1.2 q.2.1 q.2.2)) :=
      Submodule.span_induction (fun _ ⟨q, hq⟩ ↦ hq ▸ ⟨_, Submodule.subset_span ⟨q, rfl⟩, rfl⟩)
        (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun c _ _ ↦ Submodule.smul_mem _ c) T.2
    exact Subtype.ext hST ▸ hS
/-- Algebraic `ℂ`-basis of `finiteRankComplexCore ket` indexed by pairs of basis kets. -/
def ketBraCoreBasis :
    Module.Basis ((ℕ × SpinSign) × (ℕ × SpinSign)) ℂ ↥(finiteRankComplexCore ket) :=
  Module.Basis.mk (linearIndependent_ketBraOpMem ket) (top_le_span_ketBraOpMem ket)
@[simp, grind =] theorem ketBraCoreBasis_apply (q : (ℕ × SpinSign) × (ℕ × SpinSign)) :
    ketBraCoreBasis ket q = ketBraOpMem ket q.1.1 q.1.2 q.2.1 q.2.2 := by
  rw [ketBraCoreBasis, Module.Basis.coe_mk]
@[simp, grind =] theorem ketBraCoreBasis_repr_eq_inner (T : finiteRankComplexCore ket)
    (q : (ℕ × SpinSign) × (ℕ × SpinSign)) : (ketBraCoreBasis ket).repr T q =
      ⟪basisKet ket q.1.1 q.1.2,
        (T : ComplexHSOp F).toContinuousLinearMap (basisKet ket q.2.1 q.2.2)⟫_ℂ := by
  rw [← inner_ketBraOp_left]; conv_rhs => rw [← (ketBraCoreBasis ket).linearCombination_repr T]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, inner_sum]
  simp only [Submodule.coe_smul_of_tower, ketBraCoreBasis_apply, coe_ketBraOpMem,
    inner_smul_right, inner_ketBraOp, ← Prod.ext_iff]
  by_cases hq : q ∈ ((ketBraCoreBasis ket).repr T).support
  · rw [Finset.sum_eq_single q (fun _ _ hrq ↦ by simp [Ne.symm hrq]) (fun hq' ↦ absurd hq hq')]
    simp
  · rw [Finsupp.notMem_support_iff.mp hq, Finset.sum_eq_zero]
    intro r hr; simp [show q ≠ r from fun h ↦ hq (h ▸ hr)]
theorem eq_sum_ketBraOp_of_bound {T : ComplexHSOp F} {M : ℕ}
    (hT : ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
      M < max n n' → ⟪basisKet ket n s, T.toContinuousLinearMap (basisKet ket n' s')⟫_ℂ = 0) :
    T = ∑ n ∈ Finset.Iic M, ∑ n' ∈ Finset.Iic M, ∑ s : SpinSign, ∑ s' : SpinSign,
      ⟪basisKet ket n s, T.toContinuousLinearMap (basisKet ket n' s')⟫_ℂ •
        ketBraOp ket n s n' s' := by
  let box : Finset ((ℕ × SpinSign) × (ℕ × SpinSign)) :=
    (Finset.Iic M ×ˢ Finset.univ) ×ˢ (Finset.Iic M ×ˢ Finset.univ)
  have hsupp : Function.support
      (fun q ↦ (ketBraHilbertBasis ket).repr T q • ketBraHilbertBasis ket q) ⊆ ↑box := fun q hq ↦ by
    rw [Function.mem_support, HilbertBasis.repr_apply_apply, ketBraHilbertBasis_apply,
      inner_ketBraOp_left] at hq
    simp only [box, Finset.coe_product, Finset.coe_Iic, Finset.coe_univ, Set.mem_prod,
      Set.mem_Iic, Set.mem_univ, and_true, ← max_le_iff]
    by_contra hlt; exact hq (by rw [hT q.1.1 q.1.2 q.2.1 q.2.2 (not_le.mp hlt), zero_smul])
  conv_lhs => rw [← ((ketBraHilbertBasis ket).hasSum_repr T).tsum_eq]
  rw [tsum_eq_sum fun q hq ↦ Function.notMem_support.mp (fun h ↦ hq (hsupp h))]
  simp only [box, HilbertBasis.repr_apply_apply, ketBraHilbertBasis_apply, inner_ketBraOp_left,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
/-- Characterization of `finiteRankComplexCore ket` by bounded photon-number support. -/
theorem mem_finiteRankComplexCore_iff_exists_bound (T : ComplexHSOp F) :
    T ∈ finiteRankComplexCore ket ↔ ∃ M : ℕ, ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
      M < max n n' → ⟪basisKet ket n s, T.toContinuousLinearMap (basisKet ket n' s')⟫_ℂ = 0 := by
  refine ⟨fun hT ↦ ⟨(((ketBraCoreBasis ket).repr ⟨T, hT⟩).support.sup fun q ↦ max q.1.1 q.2.1),
    fun n s n' s' hM ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · rw [← ketBraCoreBasis_repr_eq_inner ket ⟨T, hT⟩ ((n, s), (n', s'))]
    exact Finsupp.notMem_support_iff.mp fun hmem ↦ not_le_of_gt hM
      (Finset.le_sup (f := fun q : (ℕ × SpinSign) × (ℕ × SpinSign) ↦ max q.1.1 q.2.1) hmem)
  · rw [eq_sum_ketBraOp_of_bound ket hM]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.sum_mem _ fun n' _ ↦ Submodule.sum_mem _ fun s _ ↦
      Submodule.sum_mem _ fun s' _ ↦ Submodule.smul_mem _ _
        (ketBraOp_mem_finiteRankComplexCore ket n s n' s')
@[simp, grind =] theorem hsAdjoint_ketBraOp (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    hsAdjoint (ketBraOp ket n s n' s') = ketBraOp ket n' s' n s := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext x; apply ext_inner_right ℂ; intro y
  rw [toContinuousLinearMap_hsAdjoint, ContinuousLinearMap.adjoint_inner_left,
    toContinuousLinearMap_ketBraOp_apply, toContinuousLinearMap_ketBraOp_apply,
    inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]
theorem adjoint_mem_finiteRankComplexCore {T : ComplexHSOp F}
    (hT : T ∈ finiteRankComplexCore ket) : hsAdjoint T ∈ finiteRankComplexCore ket := by
  refine Submodule.span_induction
    (fun _ ⟨q, hq⟩ ↦ hq ▸ (hsAdjoint_ketBraOp ket q.1.1 q.1.2 q.2.1 q.2.2).symm ▸
      ketBraOp_mem_finiteRankComplexCore ket q.2.1 q.2.2 q.1.1 q.1.2)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c _ _ hx ↦ by rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx) hT
/-- Conjugate-linear star/adjoint involution on `finiteRankComplexCore ket`. -/
def complexCoreStar : finiteRankComplexCore ket →ₗ⋆[ℂ] finiteRankComplexCore ket where
  toFun T := ⟨hsAdjoint (T : ComplexHSOp F), adjoint_mem_finiteRankComplexCore ket T.2⟩
  map_add' _ _ := Subtype.ext (map_add hsAdjoint _ _)
  map_smul' c _ := Subtype.ext (map_smulₛₗ hsAdjoint c _)
@[simp, grind =] theorem coe_complexCoreStar (T : finiteRankComplexCore ket) :
    (complexCoreStar ket T : ComplexHSOp F) = hsAdjoint (T : ComplexHSOp F) := by rfl
@[simp, grind =] theorem complexCoreStar_complexCoreStar (T : finiteRankComplexCore ket) :
    complexCoreStar ket (complexCoreStar ket T) = T := Subtype.ext (hsAdjoint_hsAdjoint _)
@[simp, grind =] theorem complexCoreStar_ketBraOpMem (n : ℕ) (s : SpinSign)
    (n' : ℕ) (s' : SpinSign) :
    complexCoreStar ket (ketBraOpMem ket n s n' s') = ketBraOpMem ket n' s' n s :=
  Subtype.ext (hsAdjoint_ketBraOp ket n s n' s')
/-- Dense finite-rank Hermitian core $\mathcal{D} \subset \mathrm{HS}$ in `HermitianHS F`. -/
def finiteRankCore : Submodule ℝ (HermitianHS F) :=
  ((finiteRankComplexCore ket).restrictScalars ℝ).comap HermitianHS.toHilbertSchmidtOpLI.toLinearMap
theorem finiteRankCore_def : finiteRankCore ket =
    ((finiteRankComplexCore ket).restrictScalars ℝ).comap
      HermitianHS.toHilbertSchmidtOpLI.toLinearMap := by rfl
@[simp] theorem mem_finiteRankCore_iff (ρ : HermitianHS F) :
    ρ ∈ finiteRankCore ket ↔ ρ.toHilbertSchmidtOp ∈ finiteRankComplexCore ket := by rfl
theorem mem_finiteRankCore_iff_exists_bound (ρ : HermitianHS F) :
    ρ ∈ finiteRankCore ket ↔ ∃ M : ℕ, ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
      M < max n n' → matrixEntry ket ρ n s n' s' = 0 := by
  rw [mem_finiteRankCore_iff, mem_finiteRankComplexCore_iff_exists_bound]
  simp_rw [← HermitianHS.toCLM_def, ← matrixEntry_eq_inner]
/-- Diagonal rank-one Hermitian operator $|n, s\rangle\langle n, s|$ in `HermitianHS F`. -/
def ketBraDiag (n : ℕ) (s : SpinSign) : HermitianHS F where
  toHilbertSchmidtOp := ketBraOp ket n s n s
  isSelfAdjoint := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
      ← toContinuousLinearMap_hsAdjoint, hsAdjoint_ketBraOp]
@[simp, grind =] theorem toHilbertSchmidtOp_ketBraDiag (n : ℕ) (s : SpinSign) :
    (ketBraDiag ket n s).toHilbertSchmidtOp = ketBraOp ket n s n s := by rfl
theorem ketBraDiag_mem_finiteRankCore (n : ℕ) (s : SpinSign) :
    ketBraDiag ket n s ∈ finiteRankCore ket := by
  exact ketBraOp_mem_finiteRankComplexCore ket n s n s
@[simp, grind =] theorem matrixEntry_ketBraDiag (n : ℕ) (s : SpinSign)
    (m : ℕ) (r : SpinSign) (m' : ℕ) (r' : SpinSign) :
    matrixEntry ket (ketBraDiag ket n s) m r m' r' =
      if (m = n ∧ r = s) ∧ (m' = n ∧ r' = s) then 1 else 0 := by
  rw [matrixEntry_eq_inner, HermitianHS.toCLM_def, toHilbertSchmidtOp_ketBraDiag,
    ← inner_ketBraOp_left, inner_ketBraOp]
/-- The finite-rank Hermitian core $\mathcal{D}$ is dense in `HermitianHS F`. -/
theorem dense_finiteRankCore : Dense (finiteRankCore ket : Set (HermitianHS F)) := by
  rw [Metric.dense_iff]; intro ρ ε hε
  obtain ⟨T, hdist, hT⟩ := Metric.dense_iff.mp (dense_finiteRankComplexCore ket)
    ρ.toHilbertSchmidtOp ε hε
  refine ⟨symmetrizeHS T, ?_, (mem_finiteRankCore_iff ket _).mpr
    (Submodule.smul_mem _ _ (Submodule.add_mem _ hT (adjoint_mem_finiteRankComplexCore ket hT)))⟩
  rw [Metric.mem_ball, dist_eq_norm, HermitianHS.norm_def, HermitianHS.toHilbertSchmidtOp_sub]
  have hρ : hsAdjoint ρ.toHilbertSchmidtOp = ρ.toHilbertSchmidtOp :=
    TauCeti.OperatorGauge.Carrier.ext <| by
      rw [toContinuousLinearMap_hsAdjoint, ← HermitianHS.toCLM_def, ρ.adjoint_toCLM]
  have hdiff : (symmetrizeHS T).toHilbertSchmidtOp - ρ.toHilbertSchmidtOp =
      (2⁻¹ : ℂ) • (T - ρ.toHilbertSchmidtOp) +
        (2⁻¹ : ℂ) • hsAdjoint (T - ρ.toHilbertSchmidtOp) := by
    change (2⁻¹ : ℂ) • (T + hsAdjoint T) - ρ.toHilbertSchmidtOp = _
    rw [map_sub, hρ, smul_add, smul_sub, smul_sub]
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      add_apply, sub_apply, smul_apply]; module
  rw [hdiff]
  have hnorm2 : ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) := by norm_num
  calc ‖(2⁻¹ : ℂ) • (T - ρ.toHilbertSchmidtOp) + (2⁻¹ : ℂ) • hsAdjoint (T - ρ.toHilbertSchmidtOp)‖
    _ ≤ ‖(2⁻¹ : ℂ) • (T - ρ.toHilbertSchmidtOp)‖ +
          ‖(2⁻¹ : ℂ) • hsAdjoint (T - ρ.toHilbertSchmidtOp)‖ := norm_add_le _ _
    _ = ‖T - ρ.toHilbertSchmidtOp‖ := by rw [norm_smul, norm_smul, hnorm2, hsAdjoint.norm_map]; ring
    _ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hdist
theorem ext_on_finiteRankCore {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ₁ Φ₂ : HermitianHS F →L[ℝ] E}
    (h : ∀ ρ : finiteRankCore ket, Φ₁ (ρ : HermitianHS F) = Φ₂ (ρ : HermitianHS F)) : Φ₁ = Φ₂ :=
  DFunLike.coe_injective <| dense_eq_of_eqOn (dense_finiteRankCore ket)
    Φ₁.continuous Φ₂.continuous fun ρ hρ ↦ h ⟨ρ, hρ⟩
theorem isSelfAdjoint_iff_inner_finiteKetSubmodule (A : JCStateSpace F →L[ℂ] JCStateSpace F) :
    IsSelfAdjoint A ↔ ∀ u v : finiteKetSubmodule ket,
      ⟪A (u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
        ⟪(u : JCStateSpace F), A (v : JCStateSpace F)⟫_ℂ := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ⟨fun hA u v ↦ by rw [← ContinuousLinearMap.adjoint_inner_right, hA], fun hsym ↦ ?_⟩
  have step1 (u : finiteKetSubmodule ket) (y : JCStateSpace F) :
      ⟪A (u : JCStateSpace F), y⟫_ℂ = ⟪(u : JCStateSpace F), A y⟫_ℂ :=
    congrFun (dense_eq_of_eqOn (dense_finiteKetSubmodule ket)
      (innerSL ℂ (A (u : JCStateSpace F))).continuous
      ((innerSL ℂ (u : JCStateSpace F)).comp A).continuous fun v hv ↦ hsym u ⟨v, hv⟩) y
  ext x; apply ext_inner_right ℂ; intro y; rw [ContinuousLinearMap.adjoint_inner_left]
  have hgx := congrFun (dense_eq_of_eqOn (dense_finiteKetSubmodule ket)
    (innerSL ℂ (A y)).continuous ((innerSL ℂ y).comp A).continuous fun u hu ↦ by
      change ⟪A y, u⟫_ℂ = ⟪y, A u⟫_ℂ
      simpa [inner_conj_symm] using congrArg (starRingEnd ℂ) (step1 ⟨u, hu⟩ y).symm) x
  change ⟪A y, x⟫_ℂ = ⟪y, A x⟫_ℂ at hgx
  simpa [inner_conj_symm] using congrArg (starRingEnd ℂ) hgx
/-- Canonical `ℝ`-linear embedding of `finiteRankCore ket` into `finiteRankComplexCore ket`. -/
def toComplexCore : finiteRankCore ket →ₗ[ℝ] finiteRankComplexCore ket where
  toFun ρ := ⟨(ρ : HermitianHS F).toHilbertSchmidtOp, (mem_finiteRankCore_iff ket ρ.1).mp ρ.2⟩
  map_add' ρ₁ ρ₂ := Subtype.ext (HermitianHS.toHilbertSchmidtOp_add ρ₁.1 ρ₂.1)
  map_smul' r ρ := Subtype.ext (HermitianHS.toHilbertSchmidtOp_smul r ρ.1)
@[simp, grind =] theorem coe_toComplexCore (ρ : finiteRankCore ket) :
    (toComplexCore ket ρ : ComplexHSOp F) = (ρ : HermitianHS F).toHilbertSchmidtOp := by rfl
@[simp, grind =] theorem complexCoreStar_toComplexCore (ρ : finiteRankCore ket) :
    complexCoreStar ket (toComplexCore ket ρ) = toComplexCore ket ρ :=
  Subtype.ext <| TauCeti.OperatorGauge.Carrier.ext <| by
    rw [coe_complexCoreStar, coe_toComplexCore, toContinuousLinearMap_hsAdjoint,
      ← HermitianHS.toCLM_def, (ρ : HermitianHS F).adjoint_toCLM]
/-- Construct `HermitianHS F` from `T : finiteRankComplexCore ket` symmetric on $X_\infty$. -/
def ofComplexCoreHermitian (T : finiteRankComplexCore ket)
    (hT : ∀ u v : finiteKetSubmodule ket,
      ⟪(T : ComplexHSOp F).toContinuousLinearMap (u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
        ⟪(u : JCStateSpace F),
          (T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ) : HermitianHS F where
  toHilbertSchmidtOp := (T : ComplexHSOp F)
  isSelfAdjoint := (isSelfAdjoint_iff_inner_finiteKetSubmodule ket _).mpr hT
@[simp, grind =] theorem toHilbertSchmidtOp_ofComplexCoreHermitian
    (T : finiteRankComplexCore ket) (hT) :
    (ofComplexCoreHermitian ket T hT).toHilbertSchmidtOp = (T : ComplexHSOp F) := by rfl
@[simp, grind =] theorem toCLM_ofComplexCoreHermitian (T : finiteRankComplexCore ket) (hT) :
    (ofComplexCoreHermitian ket T hT).toCLM = (T : ComplexHSOp F).toContinuousLinearMap := by rfl
theorem ofComplexCoreHermitian_mem_finiteRankCore (T : finiteRankComplexCore ket) (hT) :
    ofComplexCoreHermitian ket T hT ∈ finiteRankCore ket := by exact T.2
theorem rankOne_mem_finiteRankComplexCore (h w : finiteKetSubmodule ket) :
    TauCeti.HilbertSchmidtOp.rankOne (h : JCStateSpace F) (w : JCStateSpace F) ∈
      finiteRankComplexCore ket := by
  rcases h with ⟨h, hh⟩; rcases w with ⟨w, hw⟩; rw [finiteKetSubmodule_def] at hh hw
  change TauCeti.HilbertSchmidtOp.rankOne h w ∈ finiteRankComplexCore ket
  refine Submodule.span_induction (fun _ ⟨⟨n, s⟩, hns⟩ ↦ hns ▸ ?_)
    (by rw [TauCeti.HilbertSchmidtOp.rankOne_zero_right]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_add_right]; exact Submodule.add_mem _ hx hy)
    (fun c _ _ hx ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_smul_right]; exact Submodule.smul_mem _ c hx) hw
  exact Submodule.span_induction
    (fun _ ⟨⟨n', s'⟩, hn's'⟩ ↦ hn's' ▸ ketBraOp_mem_finiteRankComplexCore ket n s n' s')
    (by rw [TauCeti.HilbertSchmidtOp.rankOne_zero_left]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_add_left]; exact Submodule.add_mem _ hx hy)
    (fun _ _ _ hx ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_smul_left]; exact Submodule.smul_mem _ _ hx) hh
/-- Rank-one operator `x ↦ ⟪h, x⟫_ℂ • w` as an element of `finiteRankComplexCore ket`. -/
def rankOneCore (h w : finiteKetSubmodule ket) : finiteRankComplexCore ket :=
  ⟨TauCeti.HilbertSchmidtOp.rankOne (h : JCStateSpace F) (w : JCStateSpace F),
    rankOne_mem_finiteRankComplexCore ket h w⟩
@[simp, grind =] theorem coe_rankOneCore (h w : finiteKetSubmodule ket) :
    (rankOneCore ket h w : ComplexHSOp F) =
      TauCeti.HilbertSchmidtOp.rankOne (h : JCStateSpace F) (w : JCStateSpace F) := by rfl
theorem complexCore_apply_mem_finiteKetSubmodule (T : finiteRankComplexCore ket)
    (x : JCStateSpace F) :
    (T : ComplexHSOp F).toContinuousLinearMap x ∈ finiteKetSubmodule ket := by
  refine Submodule.span_induction (fun _ ⟨⟨⟨n, s⟩, ⟨n', s'⟩⟩, hq⟩ ↦ hq ▸ ?_)
    (by simp)
    (fun _ _ _ _ hA hB ↦ by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply]
      exact Submodule.add_mem _ hA hB)
    (fun c _ _ hA ↦ by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply]
      exact Submodule.smul_mem _ c hA) T.2
  rw [toContinuousLinearMap_ketBraOp_apply]
  exact Submodule.smul_mem _ _ (basisKet_mem_finiteKetSubmodule ket n s)
/-- Restriction of an operator in `finiteRankComplexCore ket` to $X_\infty$. -/
def applyComplexCore : finiteRankComplexCore ket →ₗ[ℂ] Module.End ℂ ↥(finiteKetSubmodule ket) where
  toFun T :=
    { toFun v := ⟨(T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F),
        complexCore_apply_mem_finiteKetSubmodule ket T (v : JCStateSpace F)⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_smul' c _ := Subtype.ext (map_smul _ c _) }
  map_add' _ _ := by ext v : 1; exact Subtype.ext (by simp)
  map_smul' _ _ := by ext v : 1; exact Subtype.ext (by simp)
@[simp, grind =] theorem coe_applyComplexCore (T : finiteRankComplexCore ket)
    (v : finiteKetSubmodule ket) : (applyComplexCore ket T v : JCStateSpace F) =
      (T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F) := by rfl
/-- Two-sided action $T \mapsto Q T R$ of `Q, R : BosonPoly` on `finiteRankComplexCore ket`. -/
def sandwichBosonPoly (Q R : BosonPoly) :
    finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  (ketBraCoreBasis ket).constr ℂ fun q ↦ rankOneCore ket
    (evalBosonPoly ket (bosonPolyStar R) (basisKetMem ket q.2.1 q.2.2))
    (evalBosonPoly ket Q (basisKetMem ket q.1.1 q.1.2))
theorem sandwichBosonPoly_def (Q R : BosonPoly) :
    sandwichBosonPoly ket Q R = (ketBraCoreBasis ket).constr ℂ fun q ↦ rankOneCore ket
      (evalBosonPoly ket (bosonPolyStar R) (basisKetMem ket q.2.1 q.2.2))
      (evalBosonPoly ket Q (basisKetMem ket q.1.1 q.1.2)) := by rfl
@[simp, grind =] theorem sandwichBosonPoly_ketBraOpMem (Q R : BosonPoly)
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    sandwichBosonPoly ket Q R (ketBraOpMem ket n s n' s') = rankOneCore ket
      (evalBosonPoly ket (bosonPolyStar R) (basisKetMem ket n' s'))
      (evalBosonPoly ket Q (basisKetMem ket n s)) := by
  rw [sandwichBosonPoly_def, ← ketBraCoreBasis_apply ket ((n, s), (n', s')),
    Module.Basis.constr_basis]
private lemma eq_of_ketBraCoreBasis_linear (f g : ↥(finiteRankComplexCore ket) → ℂ)
    (hf1 : ∀ x y, f (x + y) = f x + f y) (hf2 : ∀ (c : ℂ) x, f (c • x) = c * f x)
    (hg1 : ∀ x y, g (x + y) = g x + g y) (hg2 : ∀ (c : ℂ) x, g (c • x) = c * g x)
    (hb : ∀ q, f (ketBraCoreBasis ket q) = g (ketBraCoreBasis ket q))
    (T : finiteRankComplexCore ket) : f T = g T :=
  LinearMap.congr_fun
    ((ketBraCoreBasis ket).ext hb : (⟨⟨f, hf1⟩, hf2⟩ : _ →ₗ[ℂ] ℂ) = ⟨⟨g, hg1⟩, hg2⟩) T
/-- Fundamental identity $\langle u, (Q T R) v \rangle = \langle Q^* u, T (R v) \rangle$. -/
theorem inner_sandwichBosonPoly_apply (Q R : BosonPoly) (T : finiteRankComplexCore ket)
    (u v : finiteKetSubmodule ket) :
    ⟪(u : JCStateSpace F),
      (sandwichBosonPoly ket Q R T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ =
      ⟪(evalBosonPoly ket (bosonPolyStar Q) u : JCStateSpace F),
        (T : ComplexHSOp F).toContinuousLinearMap (evalBosonPoly ket R v : JCStateSpace F)⟫_ℂ := by
  refine eq_of_ketBraCoreBasis_linear ket
    (fun T' ↦ ⟪(u : JCStateSpace F),
      (sandwichBosonPoly ket Q R T' : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ)
    (fun T' ↦ ⟪(evalBosonPoly ket (bosonPolyStar Q) u : JCStateSpace F),
      (T' : ComplexHSOp F).toContinuousLinearMap (evalBosonPoly ket R v : JCStateSpace F)⟫_ℂ)
    (fun _ _ ↦ by simp [inner_add_right]) (fun _ _ ↦ by simp [inner_smul_right])
    (fun _ _ ↦ by simp [inner_add_right]) (fun _ _ ↦ by simp [inner_smul_right]) (fun q ↦ ?_) T
  have hQ := inner_evalBosonPoly_eq_star ket (bosonPolyStar Q) u (basisKetMem ket q.1.1 q.1.2)
  rw [bosonPolyStar_bosonPolyStar, coe_basisKetMem] at hQ
  rw [ketBraCoreBasis_apply, sandwichBosonPoly_ketBraOpMem, coe_rankOneCore, coe_ketBraOpMem,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne, toContinuousLinearMap_ketBraOp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, inner_smul_right,
    inner_evalBosonPoly_eq_star, bosonPolyStar_bosonPolyStar, coe_basisKetMem, hQ]
theorem ext_finiteRankComplexCore_of_inner {S T : finiteRankComplexCore ket}
    (h : ∀ u v : finiteKetSubmodule ket,
      ⟪(u : JCStateSpace F), (S : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ =
        ⟪(u : JCStateSpace F),
          (T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ) : S = T :=
  (ketBraCoreBasis ket).repr.injective <| by
    ext q; simpa [ketBraCoreBasis_repr_eq_inner] using
      h (basisKetMem ket q.1.1 q.1.2) (basisKetMem ket q.2.1 q.2.2)
@[simp, grind =] theorem applyComplexCore_sandwichBosonPoly (Q R : BosonPoly)
    (T : finiteRankComplexCore ket) : applyComplexCore ket (sandwichBosonPoly ket Q R T) =
      evalBosonPoly ket Q * applyComplexCore ket T * evalBosonPoly ket R := by
  ext v : 1; apply (finiteKetBasis ket).repr.injective; ext p
  have hQ := inner_evalBosonPoly_eq_star ket (bosonPolyStar Q)
    (basisKetMem ket p.1 p.2) (applyComplexCore ket T (evalBosonPoly ket R v))
  rw [bosonPolyStar_bosonPolyStar, coe_basisKetMem] at hQ
  rw [finiteKetBasis_repr_eq_inner, finiteKetBasis_repr_eq_inner, coe_applyComplexCore,
    ← coe_basisKetMem ket p.1 p.2, inner_sandwichBosonPoly_apply, coe_basisKetMem,
    ← coe_applyComplexCore, hQ, mul_apply_eq_comp, mul_apply_eq_comp]
@[simp, grind =] theorem sandwichBosonPoly_one_one : sandwichBosonPoly ket 1 1 = LinearMap.id :=
  LinearMap.ext fun _ ↦ ext_finiteRankComplexCore_of_inner ket fun _ _ ↦ by
    simp [inner_sandwichBosonPoly_apply]
@[simp, grind =] theorem sandwichBosonPoly_zero_left (R : BosonPoly) :
    sandwichBosonPoly ket 0 R = 0 := LinearMap.ext fun _ ↦ ext_finiteRankComplexCore_of_inner ket
      fun _ _ ↦ by simp [inner_sandwichBosonPoly_apply]
@[simp, grind =] theorem sandwichBosonPoly_zero_right (Q : BosonPoly) :
    sandwichBosonPoly ket Q 0 = 0 := LinearMap.ext fun _ ↦ ext_finiteRankComplexCore_of_inner ket
      fun _ _ ↦ by simp [inner_sandwichBosonPoly_apply]
theorem sandwichBosonPoly_add_left (Q₁ Q₂ R : BosonPoly) :
    sandwichBosonPoly ket (Q₁ + Q₂) R = sandwichBosonPoly ket Q₁ R + sandwichBosonPoly ket Q₂ R :=
  LinearMap.ext fun _ ↦ ext_finiteRankComplexCore_of_inner ket fun _ _ ↦ by
    simp [inner_sandwichBosonPoly_apply, inner_add_left, inner_add_right]
theorem sandwichBosonPoly_add_right (Q R₁ R₂ : BosonPoly) :
    sandwichBosonPoly ket Q (R₁ + R₂) = sandwichBosonPoly ket Q R₁ + sandwichBosonPoly ket Q R₂ :=
  LinearMap.ext fun _ ↦ ext_finiteRankComplexCore_of_inner ket fun _ _ ↦ by
    simp [inner_sandwichBosonPoly_apply, inner_add_right]
theorem sandwichBosonPoly_smul_left (c : ℂ) (Q R : BosonPoly) :
    sandwichBosonPoly ket (c • Q) R = c • sandwichBosonPoly ket Q R :=
  LinearMap.ext fun _ ↦ ext_finiteRankComplexCore_of_inner ket fun _ _ ↦ by
    simp [inner_sandwichBosonPoly_apply, inner_smul_left, inner_smul_right]
theorem sandwichBosonPoly_smul_right (c : ℂ) (Q R : BosonPoly) :
    sandwichBosonPoly ket Q (c • R) = c • sandwichBosonPoly ket Q R :=
  LinearMap.ext fun _ ↦ ext_finiteRankComplexCore_of_inner ket fun _ _ ↦ by
    simp [inner_sandwichBosonPoly_apply, inner_smul_right]
@[simp, grind =] theorem sandwichBosonPoly_sandwichBosonPoly (Q₁ R₁ Q₂ R₂ : BosonPoly)
    (T : finiteRankComplexCore ket) :
    sandwichBosonPoly ket Q₁ R₁ (sandwichBosonPoly ket Q₂ R₂ T) =
      sandwichBosonPoly ket (Q₁ * Q₂) (R₂ * R₁) T :=
  ext_finiteRankComplexCore_of_inner ket fun _ _ ↦ by
    rw [inner_sandwichBosonPoly_apply, inner_sandwichBosonPoly_apply, inner_sandwichBosonPoly_apply,
      bosonPolyStar_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
@[simp, grind =] theorem complexCoreStar_sandwichBosonPoly (Q R : BosonPoly)
    (T : finiteRankComplexCore ket) : complexCoreStar ket (sandwichBosonPoly ket Q R T) =
      sandwichBosonPoly ket (bosonPolyStar R) (bosonPolyStar Q) (complexCoreStar ket T) :=
  ext_finiteRankComplexCore_of_inner ket fun _ _ ↦ by
    rw [coe_complexCoreStar, toContinuousLinearMap_hsAdjoint,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_sandwichBosonPoly_apply,
      inner_sandwichBosonPoly_apply, bosonPolyStar_bosonPolyStar, inner_conj_symm,
      coe_complexCoreStar, toContinuousLinearMap_hsAdjoint, ContinuousLinearMap.adjoint_inner_right]
/-- Formal Hilbert–Schmidt adjoint $\langle S, Q T R \rangle = \langle Q^* S R^*, T \rangle$. -/
theorem inner_sandwichBosonPoly_right (Q R : BosonPoly) (S T : finiteRankComplexCore ket) :
    ⟪(S : ComplexHSOp F), (sandwichBosonPoly ket Q R T : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket (bosonPolyStar Q) (bosonPolyStar R) S : ComplexHSOp F),
        (T : ComplexHSOp F)⟫_ℂ := by
  have hstep1 (q₁ : (ℕ × SpinSign) × (ℕ × SpinSign)) (T' : finiteRankComplexCore ket) :
      ⟪(ketBraCoreBasis ket q₁ : ComplexHSOp F),
        (sandwichBosonPoly ket Q R T' : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket (bosonPolyStar Q) (bosonPolyStar R) (ketBraCoreBasis ket q₁) :
          ComplexHSOp F), (T' : ComplexHSOp F)⟫_ℂ := by
    refine eq_of_ketBraCoreBasis_linear ket
      (fun T'' ↦ ⟪(ketBraCoreBasis ket q₁ : ComplexHSOp F),
        (sandwichBosonPoly ket Q R T'' : ComplexHSOp F)⟫_ℂ)
      (fun T'' ↦ ⟪(sandwichBosonPoly ket (bosonPolyStar Q) (bosonPolyStar R)
        (ketBraCoreBasis ket q₁) : ComplexHSOp F), (T'' : ComplexHSOp F)⟫_ℂ)
      (fun _ _ ↦ by simp [inner_add_right]) (fun _ _ ↦ by simp [inner_smul_right])
      (fun _ _ ↦ by simp [inner_add_right]) (fun _ _ ↦ by simp [inner_smul_right]) (fun q₂ ↦ ?_) T'
    have hf1 := inner_evalBosonPoly_eq_star ket (bosonPolyStar R)
      (basisKetMem ket q₂.2.1 q₂.2.2) (basisKetMem ket q₁.2.1 q₁.2.2)
    have hf2 := (inner_evalBosonPoly_eq_star ket (bosonPolyStar Q)
      (basisKetMem ket q₁.1.1 q₁.1.2) (basisKetMem ket q₂.1.1 q₂.1.2)).symm
    rw [coe_basisKetMem, coe_basisKetMem] at hf1
    rw [bosonPolyStar_bosonPolyStar, coe_basisKetMem, coe_basisKetMem] at hf2
    rw [ketBraCoreBasis_apply, ketBraCoreBasis_apply, sandwichBosonPoly_ketBraOpMem,
      sandwichBosonPoly_ketBraOpMem, coe_ketBraOpMem, coe_ketBraOpMem, coe_rankOneCore,
      coe_rankOneCore, ketBraOp_def, ketBraOp_def, TauCeti.HilbertSchmidtOp.inner_rankOne,
      TauCeti.HilbertSchmidtOp.inner_rankOne, hf1, hf2]
  have hS := eq_of_ketBraCoreBasis_linear ket
    (fun S' ↦ ⟪(sandwichBosonPoly ket Q R T : ComplexHSOp F), (S' : ComplexHSOp F)⟫_ℂ)
    (fun S' ↦ ⟪(T : ComplexHSOp F),
      (sandwichBosonPoly ket (bosonPolyStar Q) (bosonPolyStar R) S' : ComplexHSOp F)⟫_ℂ)
    (fun _ _ ↦ by simp [inner_add_right]) (fun _ _ ↦ by simp [inner_smul_right])
    (fun _ _ ↦ by simp [inner_add_right]) (fun _ _ ↦ by simp [inner_smul_right])
    (fun q₁ ↦ by rw [← inner_conj_symm, hstep1 q₁ T, inner_conj_symm]) S
  rw [← inner_conj_symm, hS, inner_conj_symm]
end KetCore

/-! ### Hypotheses H1–H3, formal adjoint $D^\dagger$, and concrete dissipation operators -/
private lemma linearMap_list_sum_apply {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [Module R M₁] [Module R M₂] (L : List (M₁ →ₗ[R] M₂)) (x : M₁) :
    L.sum x = (L.map fun f ↦ f x).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]
private lemma clm_list_sum_apply {R M₁ M₂ : Type*} [Semiring R] [TopologicalSpace M₁]
    [TopologicalSpace M₂] [AddCommMonoid M₁] [AddCommMonoid M₂] [ContinuousAdd M₂]
    [Module R M₁] [Module R M₂] (L : List (M₁ →L[R] M₂)) (x : M₁) :
    L.sum x = (L.map fun f ↦ f x).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]
private lemma cartesian_decomp_complex {M : Type*} [AddCommGroup M] [Module ℂ M] (x y : M) :
    x = (2⁻¹ : ℂ) • (x + y) + Complex.I • ((2⁻¹ : ℂ) • ((-Complex.I) • x + Complex.I • y)) := by
  have hI1 : Complex.I * 2⁻¹ * -Complex.I = (2⁻¹ : ℂ) := by norm_num [Complex.ext_iff]
  have hI2 : Complex.I * 2⁻¹ * Complex.I = -(2⁻¹ : ℂ) := by norm_num [Complex.ext_iff]
  rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hI1, hI2]; module

section DissipatorAPI
variable (ket : HilbertBasis ℕ ℂ F)
theorem ext_finiteRankComplexCore_of_hsInner {S₁ S₂ : finiteRankComplexCore ket}
    (h : ∀ T : finiteRankComplexCore ket,
      ⟪(S₁ : ComplexHSOp F), (T : ComplexHSOp F)⟫_ℂ =
        ⟪(S₂ : ComplexHSOp F), (T : ComplexHSOp F)⟫_ℂ) : S₁ = S₂ :=
  (ketBraCoreBasis ket).repr.injective <| by
    ext q; rw [ketBraCoreBasis_repr_eq_inner, ketBraCoreBasis_repr_eq_inner,
      ← inner_ketBraOp_left, ← inner_ketBraOp_left]
    simpa [inner_conj_symm (𝕜 := ℂ)] using
      congrArg (starRingEnd ℂ) (h (ketBraOpMem ket q.1.1 q.1.2 q.2.1 q.2.2))
theorem complexCoreStar_eq_self_iff (S : finiteRankComplexCore ket) :
    complexCoreStar ket S = S ↔ ∀ u v : finiteKetSubmodule ket,
      ⟪(S : ComplexHSOp F).toContinuousLinearMap (u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
        ⟪(u : JCStateSpace F),
          (S : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ := by
  rw [← isSelfAdjoint_iff_inner_finiteKetSubmodule ket, isSelfAdjoint_iff,
    ContinuousLinearMap.star_eq_adjoint]
  exact ⟨fun h ↦ by rw [← toContinuousLinearMap_hsAdjoint, ← coe_complexCoreStar, h],
    fun h ↦ Subtype.ext <| TauCeti.OperatorGauge.Carrier.ext <| by
      rw [coe_complexCoreStar, toContinuousLinearMap_hsAdjoint, h]⟩

/-- Hypothesis **H1** (pumping part): $A^e = P(a, a^\dagger)$ for some `P : BosonPoly`. -/
def IsPolynomialPumping (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) : Prop :=
  ∃ P : BosonPoly, evalBosonPoly ket P = Ae
theorem isPolynomialPumping_def (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) :
    IsPolynomialPumping ket Ae = ∃ P : BosonPoly, evalBosonPoly ket P = Ae := by rfl
@[simp] theorem isPolynomialPumping_iff (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) :
    IsPolynomialPumping ket Ae ↔ ∃ P : BosonPoly, evalBosonPoly ket P = Ae := by rfl
theorem isPolynomialPumping_evalBosonPoly (P : BosonPoly) :
    IsPolynomialPumping ket (evalBosonPoly ket P) := by exact ⟨P, rfl⟩
theorem isPolynomialPumping_zero : IsPolynomialPumping ket 0 := by exact ⟨0, map_zero _⟩
/-- Hypothesis **H1** (dissipator part): $D T = \sum_j Q_j T R_j$ on `finiteRankComplexCore ket`. -/
def IsPolynomialDissipator (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket) : Prop :=
  ∃ L : List (BosonPoly × BosonPoly),
    ∀ T, D T = (L.map fun qr ↦ sandwichBosonPoly ket qr.1 qr.2 T).sum
theorem isPolynomialDissipator_def (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket) :
    IsPolynomialDissipator ket D = ∃ L : List (BosonPoly × BosonPoly),
      ∀ T, D T = (L.map fun qr ↦ sandwichBosonPoly ket qr.1 qr.2 T).sum := by rfl
@[simp] theorem isPolynomialDissipator_iff
    (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket) :
    IsPolynomialDissipator ket D ↔ ∃ L : List (BosonPoly × BosonPoly),
      ∀ T, D T = (L.map fun qr ↦ sandwichBosonPoly ket qr.1 qr.2 T).sum := by rfl
theorem isPolynomialDissipator_zero : IsPolynomialDissipator ket 0 := by exact ⟨[], fun _ ↦ by simp⟩
theorem isPolynomialDissipator_sandwichBosonPoly (Q R : BosonPoly) :
    IsPolynomialDissipator ket (sandwichBosonPoly ket Q R) := by exact ⟨[(Q, R)], fun _ ↦ by simp⟩
theorem isPolynomialDissipator_id : IsPolynomialDissipator ket LinearMap.id := by
  exact sandwichBosonPoly_one_one ket ▸ isPolynomialDissipator_sandwichBosonPoly ket 1 1
end DissipatorAPI

theorem IsPolynomialDissipator.add {ket : HilbertBasis ℕ ℂ F}
    {D₁ D₂ : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h₁ : IsPolynomialDissipator ket D₁) (h₂ : IsPolynomialDissipator ket D₂) :
    IsPolynomialDissipator ket (D₁ + D₂) := by
  rcases h₁ with ⟨L₁, hL₁⟩; rcases h₂ with ⟨L₂, hL₂⟩
  exact ⟨L₁ ++ L₂, fun T ↦ by simp [hL₁ T, hL₂ T]⟩
theorem IsPolynomialDissipator.smul {ket : HilbertBasis ℕ ℂ F}
    {D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h : IsPolynomialDissipator ket D) (c : ℂ) : IsPolynomialDissipator ket (c • D) := by
  rcases h with ⟨L, hL⟩; refine ⟨L.map fun qr ↦ (c • qr.1, qr.2), fun T ↦ ?_⟩
  rw [LinearMap.smul_apply, hL T, List.map_map]; clear hL
  induction L with | nil => simp | cons qr L' ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Function.comp_apply,
      sandwichBosonPoly_smul_left, LinearMap.smul_apply, smul_add, ih]
theorem IsPolynomialDissipator.neg {ket : HilbertBasis ℕ ℂ F}
    {D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h : IsPolynomialDissipator ket D) : IsPolynomialDissipator ket (-D) := by
  simpa using h.smul (-1 : ℂ)
theorem IsPolynomialDissipator.sub {ket : HilbertBasis ℕ ℂ F}
    {D₁ D₂ : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h₁ : IsPolynomialDissipator ket D₁) (h₂ : IsPolynomialDissipator ket D₂) :
    IsPolynomialDissipator ket (D₁ - D₂) := sub_eq_add_neg D₁ D₂ ▸ h₁.add h₂.neg

section DissipatorCore
variable (ket : HilbertBasis ℕ ℂ F)
/-- Hypothesis **H2** (pumping part): $A^e$ is symmetric on $X_\infty$. -/
def IsSymmetricPumping (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) : Prop :=
  ∀ u v : finiteKetSubmodule ket,
    ⟪(Ae u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
      ⟪(u : JCStateSpace F), (Ae v : JCStateSpace F)⟫_ℂ
theorem isSymmetricPumping_def (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) :
    IsSymmetricPumping ket Ae = ∀ u v : finiteKetSubmodule ket,
      ⟪(Ae u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
        ⟪(u : JCStateSpace F), (Ae v : JCStateSpace F)⟫_ℂ := by rfl
@[simp] theorem isSymmetricPumping_iff (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) :
    IsSymmetricPumping ket Ae ↔ ∀ u v : finiteKetSubmodule ket,
      ⟪(Ae u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
        ⟪(u : JCStateSpace F), (Ae v : JCStateSpace F)⟫_ℂ := by rfl
theorem isSymmetricPumping_zero : IsSymmetricPumping ket 0 := by intro _ _; simp
theorem isSymmetricPumping_evalBosonPoly_of_star_eq {P : BosonPoly} (hP : bosonPolyStar P = P) :
    IsSymmetricPumping ket (evalBosonPoly ket P) := by
  intro u v; rw [inner_evalBosonPoly_eq_star, hP]
private lemma inner_list_sum_sandwich (L : List (BosonPoly × BosonPoly))
    (S T : finiteRankComplexCore ket) :
    ⟪(S : ComplexHSOp F),
      ((L.map fun qr ↦ sandwichBosonPoly ket qr.1 qr.2 T).sum : ComplexHSOp F)⟫_ℂ =
      ⟪(((L.map fun qr ↦ sandwichBosonPoly ket (bosonPolyStar qr.1) (bosonPolyStar qr.2)).sum S) :
        ComplexHSOp F), (T : ComplexHSOp F)⟫_ℂ := by
  rw [linearMap_list_sum_apply, List.map_map]
  induction L with | nil => simp | cons qr L' ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Function.comp_apply,
      Submodule.coe_add, Submodule.coe_add, inner_add_right, inner_add_left,
      inner_sandwichBosonPoly_right, ih]

section WithExplicitD
variable (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket)
/-- Hypothesis **H2** (dissipator part): for every $\rho \in \mathcal{D}$, $D\rho$ is symmetric. -/
def IsSymmetricDissipator : Prop :=
  ∀ ρ : finiteRankCore ket, ∀ u v : finiteKetSubmodule ket,
    ⟪(D (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap (u : JCStateSpace F),
      (v : JCStateSpace F)⟫_ℂ =
      ⟪(u : JCStateSpace F),
        (D (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ
theorem isSymmetricDissipator_def : IsSymmetricDissipator ket D =
    ∀ ρ : finiteRankCore ket, ∀ u v : finiteKetSubmodule ket,
      ⟪(D (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap (u : JCStateSpace F),
        (v : JCStateSpace F)⟫_ℂ = ⟪(u : JCStateSpace F),
          (D (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap
            (v : JCStateSpace F)⟫_ℂ := by rfl
@[simp] theorem isSymmetricDissipator_iff : IsSymmetricDissipator ket D ↔
    ∀ ρ : finiteRankCore ket, ∀ u v : finiteKetSubmodule ket,
      ⟪(D (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap (u : JCStateSpace F),
        (v : JCStateSpace F)⟫_ℂ = ⟪(u : JCStateSpace F),
          (D (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap
            (v : JCStateSpace F)⟫_ℂ := by rfl
theorem isSymmetricDissipator_iff_complexCoreStar : IsSymmetricDissipator ket D ↔
    ∀ T : finiteRankComplexCore ket, complexCoreStar ket (D T) = D (complexCoreStar ket T) := by
  simp_rw [isSymmetricDissipator_iff, ← complexCoreStar_eq_self_iff]
  refine ⟨fun hD T ↦ ?_, fun hD ρ ↦ by rw [hD, complexCoreStar_toComplexCore]⟩
  have hself (S : finiteRankComplexCore ket) (hS : complexCoreStar ket S = S) :
      complexCoreStar ket (D S) = D S := by
    have hS' := (complexCoreStar_eq_self_iff ket S).mp hS
    let ρ : finiteRankCore ket :=
      ⟨ofComplexCoreHermitian ket S hS', ofComplexCoreHermitian_mem_finiteRankCore ket S hS'⟩
    have hρeq : toComplexCore ket ρ = S := Subtype.ext rfl
    simpa [hρeq] using hD ρ
  have h2 : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  let S₁ : finiteRankComplexCore ket := (2⁻¹ : ℂ) • (T + complexCoreStar ket T)
  let S₂ : finiteRankComplexCore ket :=
    (2⁻¹ : ℂ) • ((-Complex.I) • T + Complex.I • complexCoreStar ket T)
  have hS₁ : complexCoreStar ket S₁ = S₁ := by
    simp only [S₁, map_smulₛₗ, map_add, complexCoreStar_complexCoreStar, h2, add_comm]
  have hS₂ : complexCoreStar ket S₂ = S₂ := by
    simp only [S₂, map_smulₛₗ, map_add, complexCoreStar_complexCoreStar, h2, map_neg,
      Complex.conj_I, neg_neg, add_comm]
  have hT : T = S₁ + Complex.I • S₂ := cartesian_decomp_complex T (complexCoreStar ket T)
  have hTstar : complexCoreStar ket T = S₁ - Complex.I • S₂ := by
    conv_lhs => rw [hT]
    rw [map_add, hS₁, map_smulₛₗ, Complex.conj_I, neg_smul, hS₂, sub_eq_add_neg]
  conv_lhs => rw [hT]
  rw [D.map_add, map_add, hself S₁ hS₁, D.map_smul Complex.I S₂, (complexCoreStar ket).map_smulₛₗ,
    Complex.conj_I, neg_smul, hself S₂ hS₂, hTstar, D.map_sub, D.map_smul Complex.I S₂,
    sub_eq_add_neg]
/-- Action of a symmetric dissipator `D` on the Hermitian finite-rank core $\mathcal{D}$. -/
def dissipatorOnCore (hD2 : IsSymmetricDissipator ket D) :
    finiteRankCore ket →ₗ[ℝ] HermitianHS F where
  toFun ρ := ofComplexCoreHermitian ket (D (toComplexCore ket ρ)) (hD2 ρ)
  map_add' _ _ := HermitianHS.ext (by simp)
  map_smul' r ρ := HermitianHS.ext <| by
    change (D (toComplexCore ket (r • ρ)) : ComplexHSOp F) =
      (r : ℂ) • (D (toComplexCore ket ρ) : ComplexHSOp F)
    rw [(toComplexCore ket).map_smul, show ∀ x : finiteRankComplexCore ket, r • x = (r : ℂ) • x
      from fun _ ↦ rfl, D.map_smul, Submodule.coe_smul_of_tower]
@[simp, grind =] theorem toHilbertSchmidtOp_dissipatorOnCore (hD2 : IsSymmetricDissipator ket D)
    (ρ : finiteRankCore ket) : (dissipatorOnCore ket D hD2 ρ).toHilbertSchmidtOp =
      (D (toComplexCore ket ρ) : ComplexHSOp F) := by rfl
@[simp, grind =] theorem toCLM_dissipatorOnCore (hD2 : IsSymmetricDissipator ket D)
    (ρ : finiteRankCore ket) : (dissipatorOnCore ket D hD2 ρ).toCLM =
      (D (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap := by rfl
theorem dissipatorOnCore_mem_finiteRankCore (hD2 : IsSymmetricDissipator ket D)
    (ρ : finiteRankCore ket) : dissipatorOnCore ket D hD2 ρ ∈ finiteRankCore ket := by
  exact (D (toComplexCore ket ρ)).2
/-- Formal Hilbert–Schmidt adjoint $D^\dagger$ on `finiteRankComplexCore ket`. -/
def formalAdjointComplexDissipator :
    finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket := by
  classical exact if h : IsPolynomialDissipator ket D then
    (h.choose.map fun qr ↦ sandwichBosonPoly ket (bosonPolyStar qr.1) (bosonPolyStar qr.2)).sum
  else 0
theorem inner_formalAdjointComplexDissipator (hD1 : IsPolynomialDissipator ket D)
    (S T : finiteRankComplexCore ket) : ⟪(S : ComplexHSOp F), (D T : ComplexHSOp F)⟫_ℂ =
      ⟪(formalAdjointComplexDissipator ket D S : ComplexHSOp F), (T : ComplexHSOp F)⟫_ℂ := by
  have hd : formalAdjointComplexDissipator ket D = (hD1.choose.map fun qr ↦
      sandwichBosonPoly ket (bosonPolyStar qr.1) (bosonPolyStar qr.2)).sum := by
    unfold formalAdjointComplexDissipator; split_ifs; rfl
  rw [hd, hD1.choose_spec T, inner_list_sum_sandwich]
theorem formalAdjointComplexDissipator_eq_of_inner
    (D' : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket)
    (hD1 : IsPolynomialDissipator ket D)
    (hD' : ∀ S T : finiteRankComplexCore ket, ⟪(S : ComplexHSOp F), (D T : ComplexHSOp F)⟫_ℂ =
      ⟪(D' S : ComplexHSOp F), (T : ComplexHSOp F)⟫_ℂ) :
    formalAdjointComplexDissipator ket D = D' :=
  LinearMap.ext fun _ ↦ ext_finiteRankComplexCore_of_hsInner ket fun _ ↦ by
    rw [← inner_formalAdjointComplexDissipator ket D hD1, hD']
theorem formalAdjointComplexDissipator_eq_sum_of_list (L : List (BosonPoly × BosonPoly))
    (hL : ∀ T, D T = (L.map fun qr ↦ sandwichBosonPoly ket qr.1 qr.2 T).sum) :
    formalAdjointComplexDissipator ket D =
      (L.map fun qr ↦ sandwichBosonPoly ket (bosonPolyStar qr.1) (bosonPolyStar qr.2)).sum :=
  formalAdjointComplexDissipator_eq_of_inner ket D _ ⟨L, hL⟩ fun _ T ↦ by
    rw [hL T, inner_list_sum_sandwich]
theorem isSymmetricDissipator_formalAdjointComplexDissipator (hD1 : IsPolynomialDissipator ket D)
    (hD2 : IsSymmetricDissipator ket D) :
    IsSymmetricDissipator ket (formalAdjointComplexDissipator ket D) := by
  rw [isSymmetricDissipator_iff_complexCoreStar] at hD2 ⊢
  intro S; refine ext_finiteRankComplexCore_of_hsInner ket fun T ↦ ?_
  have h1 := congrArg (starRingEnd ℂ)
    (inner_formalAdjointComplexDissipator ket D hD1 S (complexCoreStar ket T))
  simp only [inner_conj_symm (𝕜 := ℂ)] at h1
  rw [coe_complexCoreStar, inner_hsAdjoint_left, ← coe_complexCoreStar, ← h1, ← hD2 T,
    coe_complexCoreStar, inner_hsAdjoint_left, ← coe_complexCoreStar,
    inner_formalAdjointComplexDissipator ket D hD1]
section WithH1H2
variable (hD1 : IsPolynomialDissipator ket D) (hD2 : IsSymmetricDissipator ket D)
/-- Action of the formal adjoint $D^\dagger$ on the Hermitian finite-rank core $\mathcal{D}$. -/
def formalAdjointOnCore : finiteRankCore ket →ₗ[ℝ] HermitianHS F :=
  dissipatorOnCore ket (formalAdjointComplexDissipator ket D)
    (isSymmetricDissipator_formalAdjointComplexDissipator ket D hD1 hD2)
theorem formalAdjointOnCore_def : formalAdjointOnCore ket D hD1 hD2 =
    dissipatorOnCore ket (formalAdjointComplexDissipator ket D)
      (isSymmetricDissipator_formalAdjointComplexDissipator ket D hD1 hD2) := by rfl
@[simp, grind =] theorem toHilbertSchmidtOp_formalAdjointOnCore (ρ : finiteRankCore ket) :
    (formalAdjointOnCore ket D hD1 hD2 ρ).toHilbertSchmidtOp =
      (formalAdjointComplexDissipator ket D (toComplexCore ket ρ) : ComplexHSOp F) := by rfl
@[simp, grind =] theorem toCLM_formalAdjointOnCore (ρ : finiteRankCore ket) :
    (formalAdjointOnCore ket D hD1 hD2 ρ).toCLM =
      (formalAdjointComplexDissipator ket D (toComplexCore ket ρ) :
        ComplexHSOp F).toContinuousLinearMap := by rfl
theorem formalAdjointOnCore_mem_finiteRankCore (ρ : finiteRankCore ket) :
    formalAdjointOnCore ket D hD1 hD2 ρ ∈ finiteRankCore ket :=
  dissipatorOnCore_mem_finiteRankCore ket _ _ ρ
theorem inner_dissipatorOnCore_eq_formalAdjointOnCore (ρ₁ ρ₂ : finiteRankCore ket) :
    ⟪(ρ₁ : HermitianHS F), dissipatorOnCore ket D hD2 ρ₂⟫_ℝ =
      ⟪formalAdjointOnCore ket D hD1 hD2 ρ₁, (ρ₂ : HermitianHS F)⟫_ℝ := by
  rw [HermitianHS.inner_def, HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore,
    toHilbertSchmidtOp_formalAdjointOnCore, ← coe_toComplexCore, ← coe_toComplexCore,
    inner_formalAdjointComplexDissipator ket D hD1]
/-- Hypothesis **H3**: both $D$ and $D^\dagger$ are nonpositive on the Hermitian core. -/
def IsNonposDissipator : Prop :=
  ∀ ρ : finiteRankCore ket, ⟪(ρ : HermitianHS F), dissipatorOnCore ket D hD2 ρ⟫_ℝ ≤ 0 ∧
    ⟪(ρ : HermitianHS F), formalAdjointOnCore ket D hD1 hD2 ρ⟫_ℝ ≤ 0
theorem isNonposDissipator_def : IsNonposDissipator ket D hD1 hD2 =
    ∀ ρ : finiteRankCore ket, ⟪(ρ : HermitianHS F), dissipatorOnCore ket D hD2 ρ⟫_ℝ ≤ 0 ∧
      ⟪(ρ : HermitianHS F), formalAdjointOnCore ket D hD1 hD2 ρ⟫_ℝ ≤ 0 := by rfl
@[simp] theorem isNonposDissipator_iff : IsNonposDissipator ket D hD1 hD2 ↔
    ∀ ρ : finiteRankCore ket, ⟪(ρ : HermitianHS F), dissipatorOnCore ket D hD2 ρ⟫_ℝ ≤ 0 ∧
      ⟪(ρ : HermitianHS F), formalAdjointOnCore ket D hD1 hD2 ρ⟫_ℝ ≤ 0 := by rfl
end WithH1H2
end WithExplicitD
@[simp, grind =] theorem formalAdjointComplexDissipator_zero :
    formalAdjointComplexDissipator ket 0 = 0 :=
  formalAdjointComplexDissipator_eq_of_inner ket 0 0 (isPolynomialDissipator_zero ket)
    fun _ _ ↦ by simp
@[simp, grind =] theorem formalAdjointComplexDissipator_sandwichBosonPoly (Q R : BosonPoly) :
    formalAdjointComplexDissipator ket (sandwichBosonPoly ket Q R) =
      sandwichBosonPoly ket (bosonPolyStar Q) (bosonPolyStar R) :=
  formalAdjointComplexDissipator_eq_of_inner ket _ _
    (isPolynomialDissipator_sandwichBosonPoly ket Q R) (inner_sandwichBosonPoly_right ket Q R)
@[simp, grind =] theorem formalAdjointComplexDissipator_id :
    formalAdjointComplexDissipator ket LinearMap.id = LinearMap.id := by
  rw [← sandwichBosonPoly_one_one ket, formalAdjointComplexDissipator_sandwichBosonPoly,
    bosonPolyStar_one, sandwichBosonPoly_one_one]
theorem formalAdjointComplexDissipator_add
    {D₁ D₂ : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h₁ : IsPolynomialDissipator ket D₁) (h₂ : IsPolynomialDissipator ket D₂) :
    formalAdjointComplexDissipator ket (D₁ + D₂) =
      formalAdjointComplexDissipator ket D₁ + formalAdjointComplexDissipator ket D₂ :=
  formalAdjointComplexDissipator_eq_of_inner ket _ _ (h₁.add h₂) fun _ _ ↦ by
    simp [inner_add_right, inner_add_left, inner_formalAdjointComplexDissipator ket D₁ h₁,
      inner_formalAdjointComplexDissipator ket D₂ h₂]
theorem formalAdjointComplexDissipator_smul
    {D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h : IsPolynomialDissipator ket D) (c : ℂ) :
    formalAdjointComplexDissipator ket (c • D) = star c • formalAdjointComplexDissipator ket D :=
  formalAdjointComplexDissipator_eq_of_inner ket _ _ (h.smul c) fun _ _ ↦ by
    simp [inner_smul_right, inner_smul_left, inner_formalAdjointComplexDissipator ket D h]
theorem formalAdjointComplexDissipator_sub
    {D₁ D₂ : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h₁ : IsPolynomialDissipator ket D₁) (h₂ : IsPolynomialDissipator ket D₂) :
    formalAdjointComplexDissipator ket (D₁ - D₂) =
      formalAdjointComplexDissipator ket D₁ - formalAdjointComplexDissipator ket D₂ :=
  formalAdjointComplexDissipator_eq_of_inner ket _ _ (h₁.sub h₂) fun _ _ ↦ by
    simp [inner_sub_right, inner_sub_left, inner_formalAdjointComplexDissipator ket D₁ h₁,
      inner_formalAdjointComplexDissipator ket D₂ h₂]
theorem isPolynomialDissipator_formalAdjointComplexDissipator
    {D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (hD1 : IsPolynomialDissipator ket D) :
    IsPolynomialDissipator ket (formalAdjointComplexDissipator ket D) := by
  rcases hD1 with ⟨L, hL⟩
  refine ⟨L.map fun qr ↦ (bosonPolyStar qr.1, bosonPolyStar qr.2), fun T ↦ ?_⟩
  rw [formalAdjointComplexDissipator_eq_sum_of_list ket D L hL, linearMap_list_sum_apply,
    List.map_map, List.map_map]; rfl
/-- Dissipation operator $D_1 T = a T a^\dagger - \frac{1}{2}\{a^\dagger a, T\}$. -/
def basicDissipator : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  sandwichBosonPoly ket bpAnnihil bpCreate - (1 / 2 : ℂ) • sandwichBosonPoly ket bpNumber 1 -
    (1 / 2 : ℂ) • sandwichBosonPoly ket 1 bpNumber
theorem basicDissipator_def : basicDissipator ket = sandwichBosonPoly ket bpAnnihil bpCreate -
    (1 / 2 : ℂ) • sandwichBosonPoly ket bpNumber 1 -
    (1 / 2 : ℂ) • sandwichBosonPoly ket 1 bpNumber := by rfl
@[simp, grind =] theorem basicDissipator_apply (T : finiteRankComplexCore ket) :
    basicDissipator ket T = sandwichBosonPoly ket bpAnnihil bpCreate T -
      (1 / 2 : ℂ) • sandwichBosonPoly ket bpNumber 1 T -
      (1 / 2 : ℂ) • sandwichBosonPoly ket 1 bpNumber T := by rfl
/-- Scalar-shifted dissipation operator $D_1 - c I$ on `finiteRankComplexCore ket`. -/
def shiftedBasicDissipator (c : ℝ) : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  basicDissipator ket - (c : ℂ) • LinearMap.id
theorem shiftedBasicDissipator_def (c : ℝ) :
    shiftedBasicDissipator ket c = basicDissipator ket - (c : ℂ) • LinearMap.id := by rfl
@[simp, grind =] theorem shiftedBasicDissipator_apply (c : ℝ) (T : finiteRankComplexCore ket) :
    shiftedBasicDissipator ket c T = basicDissipator ket T - (c : ℂ) • T := by rfl
/-- Dual-channel bosonic dissipation operator $a^\dagger T a - \frac{1}{2}\{a a^\dagger, T\}$. -/
def adjointSwapDissipator : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  sandwichBosonPoly ket bpCreate bpAnnihil -
    (1 / 2 : ℂ) • sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 -
    (1 / 2 : ℂ) • sandwichBosonPoly ket 1 (bpAnnihil * bpCreate)
theorem adjointSwapDissipator_def : adjointSwapDissipator ket =
    sandwichBosonPoly ket bpCreate bpAnnihil -
      (1 / 2 : ℂ) • sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 -
      (1 / 2 : ℂ) • sandwichBosonPoly ket 1 (bpAnnihil * bpCreate) := by rfl
@[simp, grind =] theorem adjointSwapDissipator_apply (T : finiteRankComplexCore ket) :
    adjointSwapDissipator ket T = sandwichBosonPoly ket bpCreate bpAnnihil T -
      (1 / 2 : ℂ) • sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 T -
      (1 / 2 : ℂ) • sandwichBosonPoly ket 1 (bpAnnihil * bpCreate) T := by rfl
/-- Symmetric Lindblad dissipation operator $D_{\mathrm{sym}} = D_1 + D_{a^\dagger}$. -/
def symmetricDissipator : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  basicDissipator ket + adjointSwapDissipator ket
theorem symmetricDissipator_def :
    symmetricDissipator ket = basicDissipator ket + adjointSwapDissipator ket := by rfl
@[simp, grind =] theorem symmetricDissipator_apply (T : finiteRankComplexCore ket) :
    symmetricDissipator ket T = basicDissipator ket T + adjointSwapDissipator ket T := by rfl
end DissipatorCore
end HermitianHS

/-! ### Jaynes–Cummings Hamiltonian, Liouvillian, generator, and generalised solutions -/
/-- Free Hamiltonian polynomial $H_0 = \omega_c a^\dagger a + \frac{1}{2}\omega_a \sigma_3$. -/
def freeHamiltonianPoly (ωc ωa : ℝ) : BosonPoly :=
  (ωc : ℂ) • bpNumber + ((ωa / 2 : ℝ) : ℂ) • bpMat pauliSigma3Mat
theorem freeHamiltonianPoly_def (ωc ωa : ℝ) : freeHamiltonianPoly ωc ωa =
    (ωc : ℂ) • bpNumber + ((ωa / 2 : ℝ) : ℂ) • bpMat pauliSigma3Mat := by rfl
@[simp, grind =] theorem bosonPolyStar_freeHamiltonianPoly (ωc ωa : ℝ) :
    bosonPolyStar (freeHamiltonianPoly ωc ωa) = freeHamiltonianPoly ωc ωa := by
  simp [freeHamiltonianPoly_def]
theorem bosonPolyDeg_freeHamiltonianPoly_le (ωc ωa : ℝ) :
    bosonPolyDeg (freeHamiltonianPoly ωc ωa) ≤ 2 :=
  le_trans (bosonPolyDeg_add_le _ _) (max_le (le_trans (bosonPolyDeg_smul_le _ _) (by simp))
    (le_trans (bosonPolyDeg_smul_le _ _) (by simp)))
/-- Full Jaynes–Cummings Hamiltonian polynomial $H_0 + p ((a + a^\dagger)\sigma_1 + P)$. -/
def jcHamiltonianPoly (ωc ωa p : ℝ) (P : BosonPoly) : BosonPoly :=
  freeHamiltonianPoly ωc ωa + (p : ℂ) • ((bpAnnihil + bpCreate) * bpMat pauliSigma1Mat + P)
theorem jcHamiltonianPoly_def (ωc ωa p : ℝ) (P : BosonPoly) : jcHamiltonianPoly ωc ωa p P =
    freeHamiltonianPoly ωc ωa + (p : ℂ) • ((bpAnnihil + bpCreate) * bpMat pauliSigma1Mat + P) :=
  by rfl
theorem bosonPolyDeg_jcHamiltonianPoly_le (ωc ωa p : ℝ) (P : BosonPoly) :
    bosonPolyDeg (jcHamiltonianPoly ωc ωa p P) ≤ max 2 (bosonPolyDeg P) := by
  rw [jcHamiltonianPoly_def]
  refine le_trans (bosonPolyDeg_add_le _ _) (max_le (le_max_of_le_left
    (bosonPolyDeg_freeHamiltonianPoly_le ωc ωa)) (le_trans (bosonPolyDeg_smul_le _ _)
    (le_trans (bosonPolyDeg_add_le _ _) (max_le ?_ (le_max_right _ _)))))
  have hmul := bosonPolyDeg_mul_le (bpAnnihil + bpCreate) (bpMat pauliSigma1Mat)
  have h1 : bosonPolyDeg (bpAnnihil + bpCreate) ≤ 1 := le_trans (bosonPolyDeg_add_le _ _) (by simp)
  have h2 := bosonPolyDeg_bpMat pauliSigma1Mat; omega
section JCGenerator
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
/-- Free field-molecule Hamiltonian $H_0$ on $X_\infty$. -/
def freeHamiltonianOp (ωc ωa : ℝ) : Module.End ℂ ↥(finiteKetSubmodule ket) :=
  evalBosonPoly ket (freeHamiltonianPoly ωc ωa)
theorem freeHamiltonianOp_def (ωc ωa : ℝ) :
    freeHamiltonianOp ket ωc ωa = evalBosonPoly ket (freeHamiltonianPoly ωc ωa) := by rfl
/-- Interaction operator $V = (a + a^\dagger) \otimes \sigma_1 + A^e$ on $X_\infty$. -/
def interactionOp (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) :
    Module.End ℂ ↥(finiteKetSubmodule ket) :=
  evalBosonPoly ket ((bpAnnihil + bpCreate) * bpMat pauliSigma1Mat) + Ae
theorem interactionOp_def (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) : interactionOp ket Ae =
    evalBosonPoly ket ((bpAnnihil + bpCreate) * bpMat pauliSigma1Mat) + Ae := by rfl
@[simp, grind =] theorem interactionOp_apply (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (u : finiteKetSubmodule ket) : interactionOp ket Ae u =
      evalBosonPoly ket ((bpAnnihil + bpCreate) * bpMat pauliSigma1Mat) u + Ae u := by rfl
/-- Full Jaynes–Cummings Hamiltonian $H = H_0 + p V$ on $X_\infty$. -/
def jcHamiltonianOp (ωc ωa p : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) :
    Module.End ℂ ↥(finiteKetSubmodule ket) :=
  freeHamiltonianOp ket ωc ωa + (p : ℂ) • interactionOp ket Ae
theorem jcHamiltonianOp_def (ωc ωa p : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) :
    jcHamiltonianOp ket ωc ωa p Ae =
      freeHamiltonianOp ket ωc ωa + (p : ℂ) • interactionOp ket Ae := by rfl
@[simp, grind =] theorem jcHamiltonianOp_apply (ωc ωa p : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) (u : finiteKetSubmodule ket) :
    jcHamiltonianOp ket ωc ωa p Ae u =
      freeHamiltonianOp ket ωc ωa u + (p : ℂ) • interactionOp ket Ae u := by rfl
theorem evalBosonPoly_jcHamiltonianPoly (ωc ωa p : ℝ)
    {Ae : Module.End ℂ ↥(finiteKetSubmodule ket)} {P : BosonPoly} (hP : evalBosonPoly ket P = Ae) :
    evalBosonPoly ket (jcHamiltonianPoly ωc ωa p P) = jcHamiltonianOp ket ωc ωa p Ae := by
  rw [jcHamiltonianPoly_def, map_add, evalBosonPoly_smul, map_add, hP, ← freeHamiltonianOp_def,
    ← interactionOp_def, ← jcHamiltonianOp_def]
theorem isSymmetric_jcHamiltonianOp (ωc ωa p : ℝ)
    {Ae : Module.End ℂ ↥(finiteKetSubmodule ket)} (hAe2 : IsSymmetricPumping ket Ae) :
    IsSymmetricPumping ket (jcHamiltonianOp ket ωc ωa p Ae) := by
  have hH0 := isSymmetricPumping_evalBosonPoly_of_star_eq ket
    (bosonPolyStar_freeHamiltonianPoly ωc ωa)
  have hV0 : IsSymmetricPumping ket
      (evalBosonPoly ket ((bpAnnihil + bpCreate) * bpMat pauliSigma1Mat)) :=
    isSymmetricPumping_evalBosonPoly_of_star_eq ket <| by
      rw [bosonPolyStar_mul, bosonPolyStar_bpMat, conjTranspose_pauliSigma1Mat, bosonPolyStar_add,
        bosonPolyStar_bpAnnihil, bosonPolyStar_bpCreate, add_comm,
        (commute_bpMat_bpAnnihil pauliSigma1Mat).add_right (commute_bpMat_bpCreate pauliSigma1Mat)]
  intro u v; simp only [jcHamiltonianOp_apply, interactionOp_apply, freeHamiltonianOp_def,
    Submodule.coe_add, Submodule.coe_smul_of_tower, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [hH0 u v, hV0 u v, hAe2 u v]
/-- Complex commutator $-i[H_P, T]$ on `finiteRankComplexCore ket` for a polynomial witness `P`. -/
def liouvillianComplexOfPoly (ωc ωa p : ℝ) (P : BosonPoly) :
    finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  (-Complex.I) • (sandwichBosonPoly ket (jcHamiltonianPoly ωc ωa p P) 1 -
    sandwichBosonPoly ket 1 (jcHamiltonianPoly ωc ωa p P))
theorem inner_liouvillianComplexOfPoly_apply (ωc ωa p : ℝ)
    {Ae : Module.End ℂ ↥(finiteKetSubmodule ket)} {P : BosonPoly}
    (hP : evalBosonPoly ket P = Ae) (hAe2 : IsSymmetricPumping ket Ae)
    (T : finiteRankComplexCore ket) (u v : finiteKetSubmodule ket) :
    ⟪(u : JCStateSpace F),
      (liouvillianComplexOfPoly ket ωc ωa p P T : ComplexHSOp F).toContinuousLinearMap
        (v : JCStateSpace F)⟫_ℂ = (-Complex.I) *
      (⟪(jcHamiltonianOp ket ωc ωa p Ae u : JCStateSpace F),
          (T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ -
        ⟪(u : JCStateSpace F),
          (T : ComplexHSOp F).toContinuousLinearMap
            (jcHamiltonianOp ket ωc ωa p Ae v : JCStateSpace F)⟫_ℂ) := by
  let HP := jcHamiltonianPoly ωc ωa p P
  have hHP := evalBosonPoly_jcHamiltonianPoly ket ωc ωa p hP
  have hsym := isSymmetric_jcHamiltonianOp ket ωc ωa p hAe2
  change ⟪(u : JCStateSpace F),
    ((-Complex.I) • ((sandwichBosonPoly ket HP 1 T : ComplexHSOp F) -
      (sandwichBosonPoly ket 1 HP T : ComplexHSOp F))).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ
    = _
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, smul_apply, sub_apply,
    inner_smul_right, inner_sub_right]
  have h1 : ⟪(evalBosonPoly ket (bosonPolyStar HP) u : JCStateSpace F),
      (T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ =
      ⟪(jcHamiltonianOp ket ωc ωa p Ae u : JCStateSpace F),
        (T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ := by
    rw [← coe_applyComplexCore ket T v, inner_evalBosonPoly_eq_star, bosonPolyStar_bosonPolyStar,
      hHP, ← hsym u (applyComplexCore ket T v)]
  rw [inner_sandwichBosonPoly_apply, inner_sandwichBosonPoly_apply, map_one, one_apply_eq_self,
    bosonPolyStar_one, map_one, one_apply_eq_self, hHP, h1]
private lemma isSymmetricDissipator_liouvillianComplexOfPoly (ωc ωa p : ℝ)
    {Ae : Module.End ℂ ↥(finiteKetSubmodule ket)} {P : BosonPoly}
    (hP : evalBosonPoly ket P = Ae) (hAe2 : IsSymmetricPumping ket Ae) :
    IsSymmetricDissipator ket (liouvillianComplexOfPoly ket ωc ωa p P) := fun ρ u v ↦ by
  rw [← inner_conj_symm (𝕜 := ℂ), inner_liouvillianComplexOfPoly_apply ket ωc ωa p hP hAe2,
    inner_liouvillianComplexOfPoly_apply ket ωc ωa p hP hAe2, coe_toComplexCore,
    ← HermitianHS.toCLM_def, map_mul, map_sub, map_neg, Complex.conj_I, neg_neg,
    inner_conj_symm (𝕜 := ℂ), inner_conj_symm (𝕜 := ℂ), (ρ : HermitianHS F).inner_toCLM_left,
    ← (ρ : HermitianHS F).inner_toCLM_left (jcHamiltonianOp ket ωc ωa p Ae u)]; ring

section GeneratorCore
variable (ωc ωa p γ : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
  (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket)
  (hAe1 : IsPolynomialPumping ket Ae) (hAe2 : IsSymmetricPumping ket Ae)
  (hD1 : IsPolynomialDissipator ket D) (hD2 : IsSymmetricDissipator ket D)
/-- Liouvillian $K\rho = -i[H, \rho]$ on the Hermitian finite-rank core $\mathcal{D}$. -/
def liouvillianOnCore : finiteRankCore ket →ₗ[ℝ] HermitianHS F :=
  dissipatorOnCore ket (liouvillianComplexOfPoly ket ωc ωa p hAe1.choose)
    (isSymmetricDissipator_liouvillianComplexOfPoly ket ωc ωa p hAe1.choose_spec hAe2)
theorem liouvillianOnCore_mem_finiteRankCore (ρ : finiteRankCore ket) :
    liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 ρ ∈ finiteRankCore ket :=
  dissipatorOnCore_mem_finiteRankCore ket _ _ ρ
theorem inner_liouvillianOnCore_apply (ρ : finiteRankCore ket) (u v : finiteKetSubmodule ket) :
    ⟪(u : JCStateSpace F),
      (liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 ρ).toCLM (v : JCStateSpace F)⟫_ℂ =
      (-Complex.I) *
        (⟪(jcHamiltonianOp ket ωc ωa p Ae u : JCStateSpace F),
            (ρ : HermitianHS F).toCLM (v : JCStateSpace F)⟫_ℂ -
          ⟪(u : JCStateSpace F),
            (ρ : HermitianHS F).toCLM (jcHamiltonianOp ket ωc ωa p Ae v : JCStateSpace F)⟫_ℂ) := by
  change ⟪(u : JCStateSpace F), (liouvillianComplexOfPoly ket ωc ωa p hAe1.choose
    (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ = _
  rw [inner_liouvillianComplexOfPoly_apply ket ωc ωa p hAe1.choose_spec hAe2, coe_toComplexCore,
    ← HermitianHS.toCLM_def]
theorem toHilbertSchmidtOp_liouvillianOnCore_eq_of_poly {P : BosonPoly}
    (hP : evalBosonPoly ket P = Ae) (ρ : finiteRankCore ket) :
    (liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 ρ).toHilbertSchmidtOp =
      (liouvillianComplexOfPoly ket ωc ωa p P (toComplexCore ket ρ) : ComplexHSOp F) :=
  congrArg Subtype.val <| ext_finiteRankComplexCore_of_inner ket fun _ _ ↦ by
    rw [inner_liouvillianComplexOfPoly_apply ket ωc ωa p hAe1.choose_spec hAe2,
      inner_liouvillianComplexOfPoly_apply ket ωc ωa p hP hAe2]
/-- Unbounded Liouvillian operator $K$ as a `LinearPMap` on `HermitianHS F` with domain. -/
@[expose] def liouvillianPMap : HermitianHS F →ₗ.[ℝ] HermitianHS F :=
  ⟨finiteRankCore ket, liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2⟩
@[simp, grind =] theorem liouvillianPMap_domain :
    (liouvillianPMap ket ωc ωa p Ae hAe1 hAe2).domain = finiteRankCore ket := by rfl
@[simp, grind =] theorem liouvillianPMap_apply (ρ : finiteRankCore ket) :
    liouvillianPMap ket ωc ωa p Ae hAe1 hAe2 ρ =
      liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 ρ := by rfl
/-- Unbounded Jaynes–Cummings generator $\mathbb{A}\rho = K\rho + \gamma D\rho$ on $\mathcal{D}$. -/
@[expose] def jcGeneratorPMap : HermitianHS F →ₗ.[ℝ] HermitianHS F :=
  ⟨finiteRankCore ket, liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 + γ • dissipatorOnCore ket D hD2⟩
theorem jcGeneratorPMap_def : jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 =
    ⟨finiteRankCore ket,
      liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 + γ • dissipatorOnCore ket D hD2⟩ := by rfl
@[simp, grind =] theorem jcGeneratorPMap_domain :
    (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2).domain = finiteRankCore ket := by rfl
@[simp, grind =] theorem jcGeneratorPMap_apply (ρ : finiteRankCore ket) :
    jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 ρ =
      liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 ρ + γ • dissipatorOnCore ket D hD2 ρ := by rfl
theorem jcGeneratorPMap_mem_finiteRankCore (ρ : finiteRankCore ket) :
    jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 ρ ∈ finiteRankCore ket :=
  Submodule.add_mem _ (liouvillianOnCore_mem_finiteRankCore ket ωc ωa p Ae hAe1 hAe2 ρ)
    (Submodule.smul_mem _ γ (dissipatorOnCore_mem_finiteRankCore ket D hD2 ρ))
private def generatorEntryExplicitCLM (L : List (BosonPoly × BosonPoly))
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) : HermitianHS F →L[ℝ] ℂ :=
  (-Complex.I) • (innerKetCLM
      (jcHamiltonianOp ket ωc ωa p Ae (basisKetMem ket n s) : JCStateSpace F)
      (basisKet ket n' s') - innerKetCLM (basisKet ket n s)
      (jcHamiltonianOp ket ωc ωa p Ae (basisKetMem ket n' s') : JCStateSpace F)) +
    γ • (L.map fun qr ↦ innerKetCLM
      (evalBosonPoly ket (bosonPolyStar qr.1) (basisKetMem ket n s) : JCStateSpace F)
      (evalBosonPoly ket qr.2 (basisKetMem ket n' s') : JCStateSpace F)).sum
private lemma matrixEntry_jcGeneratorPMap_eq_explicit {L : List (BosonPoly × BosonPoly)}
    (hL : ∀ T, D T = (L.map fun qr ↦ sandwichBosonPoly ket qr.1 qr.2 T).sum)
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) (ρ : finiteRankCore ket) :
    matrixEntry ket (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 ρ) n s n' s' =
      generatorEntryExplicitCLM ket ωc ωa p γ Ae L n s n' s' (ρ : HermitianHS F) := by
  rw [jcGeneratorPMap_apply, matrixEntry_add, matrixEntry_smul, matrixEntry_eq_inner,
    matrixEntry_eq_inner, ← coe_basisKetMem ket n s, ← coe_basisKetMem ket n' s',
    inner_liouvillianOnCore_apply, toCLM_dissipatorOnCore, hL (toComplexCore ket ρ)]; clear hL
  simp only [generatorEntryExplicitCLM, add_apply, smul_apply, sub_apply, clm_list_sum_apply,
    List.map_map, innerKetCLM_apply, coe_basisKetMem, smul_eq_mul, Complex.real_smul]
  congr 2; induction L with | nil => simp | cons qr L' ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Function.comp_apply,
      innerKetCLM_apply, Submodule.coe_add, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      add_apply, inner_add_right, ← coe_basisKetMem ket n s, ← coe_basisKetMem ket n' s',
      inner_sandwichBosonPoly_apply, coe_toComplexCore, ← HermitianHS.toCLM_def, coe_basisKetMem,
      coe_basisKetMem, ih]
private def generatorEntryCoreCLM (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    ↥(finiteRankCore ket) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ((matrixEntryCLM ket n s n' s').toLinearMap.comp
      (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2).toFun)
    ‖generatorEntryExplicitCLM ket ωc ωa p γ Ae hD1.choose n s n' s'‖ fun ρ ↦ by
      change ‖matrixEntry ket (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 ρ) n s n' s'‖ ≤ _
      rw [matrixEntry_jcGeneratorPMap_eq_explicit ket ωc ωa p γ Ae D hAe1 hAe2 hD2
        hD1.choose_spec n s n' s' ρ]
      exact (generatorEntryExplicitCLM ket ωc ωa p γ Ae hD1.choose n s n' s').le_opNorm
        (ρ : HermitianHS F)
/-- Continuous extension of $\rho \mapsto [\mathbb{A}\rho]_{n,s;n',s'}$ to `HermitianHS F`. -/
def generatorEntryCLM (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) : HermitianHS F →L[ℝ] ℂ :=
  (generatorEntryCoreCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s').extend
    (finiteRankCore ket).subtypeL
@[simp, grind =] theorem generatorEntryCLM_coe_core (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign)
    (ρ : finiteRankCore ket) :
    generatorEntryCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s' (ρ : HermitianHS F) =
      matrixEntry ket (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 ρ) n s n' s' := by
  have hd : DenseRange ⇑(finiteRankCore ket).subtypeL := by
    change Dense (Set.range (Subtype.val : ↥(finiteRankCore ket) → HermitianHS F))
    rw [Subtype.range_coe_subtype]; exact dense_finiteRankCore ket
  exact (generatorEntryCoreCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s').extend_eq hd
    (Isometry.of_dist_eq (f := ⇑(finiteRankCore ket).subtypeL) fun _ _ ↦ rfl).isUniformInducing ρ
theorem generatorEntryCLM_unique (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign)
    {Φ : HermitianHS F →L[ℝ] ℂ}
    (hΦ : ∀ ρ : finiteRankCore ket, Φ (ρ : HermitianHS F) =
      matrixEntry ket (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 ρ) n s n' s') :
    Φ = generatorEntryCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s' :=
  ext_on_finiteRankCore ket fun ρ ↦ by rw [hΦ ρ, generatorEntryCLM_coe_core]
theorem generatorEntryCLM_apply_of_list {L : List (BosonPoly × BosonPoly)}
    (hL : ∀ T, D T = (L.map fun qr ↦ sandwichBosonPoly ket qr.1 qr.2 T).sum)
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) (ρ : HermitianHS F) :
    generatorEntryCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s' ρ = (-Complex.I) *
        (⟪(jcHamiltonianOp ket ωc ωa p Ae (basisKetMem ket n s) : JCStateSpace F),
            ρ.toCLM (basisKet ket n' s')⟫_ℂ -
          ⟪basisKet ket n s,
            ρ.toCLM (jcHamiltonianOp ket ωc ωa p Ae (basisKetMem ket n' s') : JCStateSpace F)⟫_ℂ) +
      (γ : ℂ) * (L.map fun qr ↦
        ⟪(evalBosonPoly ket (bosonPolyStar qr.1) (basisKetMem ket n s) : JCStateSpace F),
          ρ.toCLM (evalBosonPoly ket qr.2 (basisKetMem ket n' s') : JCStateSpace F)⟫_ℂ).sum := by
  have heq : generatorEntryCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s' =
      generatorEntryExplicitCLM ket ωc ωa p γ Ae L n s n' s' :=
    (generatorEntryCLM_unique ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s' fun σ ↦
      (matrixEntry_jcGeneratorPMap_eq_explicit ket ωc ωa p γ Ae D hAe1 hAe2 hD2 hL
        n s n' s' σ).symm).symm
  rw [heq]; simp [generatorEntryExplicitCLM, clm_list_sum_apply, Function.comp_def,
    Complex.real_smul]
/-- Generalised solution to the damped driven Jaynes–Cummings master equation on `[0, ∞)`. -/
def IsGeneralisedSolution (ρ : ℝ → HermitianHS F) : Prop :=
  ContinuousOn ρ (Set.Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
    matrixEntry ket (ρ t) n s n' s' - matrixEntry ket (ρ 0) n s n' s' =
      ∫ τ in (0 : ℝ)..t, generatorEntryCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s' (ρ τ)
theorem isGeneralisedSolution_def (ρ : ℝ → HermitianHS F) :
    IsGeneralisedSolution ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 ρ = (ContinuousOn ρ (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
        matrixEntry ket (ρ t) n s n' s' - matrixEntry ket (ρ 0) n s n' s' =
          ∫ τ in (0 : ℝ)..t,
            generatorEntryCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s' (ρ τ)) := by rfl
@[simp] theorem isGeneralisedSolution_iff (ρ : ℝ → HermitianHS F) :
    IsGeneralisedSolution ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 ρ ↔ ContinuousOn ρ (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
        matrixEntry ket (ρ t) n s n' s' - matrixEntry ket (ρ 0) n s n' s' =
          ∫ τ in (0 : ℝ)..t,
            generatorEntryCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s' (ρ τ) := by rfl
end GeneratorCore
theorem intervalIntegrable_generatorEntryCLM {ket : HilbertBasis ℕ ℂ F} {ωc ωa p γ : ℝ}
    {Ae : Module.End ℂ ↥(finiteKetSubmodule ket)}
    {D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    {hAe1 : IsPolynomialPumping ket Ae} {hAe2 : IsSymmetricPumping ket Ae}
    {hD1 : IsPolynomialDissipator ket D} {hD2 : IsSymmetricDissipator ket D}
    {ρ : ℝ → HermitianHS F} (hcont : ContinuousOn ρ (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    IntervalIntegrable
      (fun τ ↦ generatorEntryCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s' (ρ τ))
      MeasureTheory.volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ht]
  exact (generatorEntryCLM ket ωc ωa p γ Ae D hAe1 hAe2 hD1 hD2 n s n' s').continuous
    |>.comp_continuousOn (hcont.mono fun _ hx ↦ hx.1)
end JCGenerator
end
end Papers.arxiv_2603_17553
